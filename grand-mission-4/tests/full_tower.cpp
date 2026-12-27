// Independent simulation of all polygon sizes in the explicit witness, in long double arithmetic.
// Taken from the independent audit of version 0.1 (unchanged original: ../audit/numerical-audit/full_tower.cpp). Added for version 0.2:
// a mode that prints single gradients for validate_oracle.py, 17-digit output, the ratio just before a hit, and explicit "no hit".
// The solver and the dynamics are the auditor's and were not changed.
// usage: full_tower kappa beta gamma nesterov(0|1) maxsteps      or      full_tower grad < lines "K mu x y z"
// Uses an implicit support oracle, avoiding materializing K vertices.
#include <iostream>
#include <complex>
#include <vector>
#include <array>
#include <cmath>
#include <algorithm>
#include <iomanip>
#include <limits>
#include <cstdlib>
#include <string>
using R=long double;using C=std::complex<R>;
const R pi=acosl(-1);
struct V {R a,b,c; V operator+(V x)const{return {a+x.a,b+x.b,c+x.c};} V operator-(V x)const{return{a-x.a,b-x.b,c-x.c};} V operator*(R s)const{return{a*s,b*s,c*s};}};
R dot(V a,V b){return a.a*b.a+a.b*b.b+a.c*b.c;}
R mag(V a){return sqrtl(dot(a,a));}
struct Atom{ long long idx; V p; R A;};
struct Answer{V p;R h;R gap; std::vector<Atom> active;};
struct Block {
 long long K; R mu,Rc,H,Ab,Aa,weight; Atom a,b;
 R max_rel=0; unsigned long long generic=0,calls=0,bad=0;
 Block(long long KK,R m):K(KK),mu(m) {
  Rc=1/(4*powl(sinl(pi/K),2));H=200*Rc*Rc/mu; weight=mu/(21000*powl(Rc,4));
  C w=std::polar(1.L,2*pi/K),p1=-Rc*w,p2=Rc*(2.L-w)*w;
  Ab=-8120*Rc*Rc/(1-mu)+12.1L*Rc;
  Aa=Ab-2800*Rc*Rc/(1-mu)+28*Rc*Rc;
  a={-1,{p1.real(),p1.imag(),20*Rc},Aa};b={-2,{p2.real(),p2.imag(),10*Rc},Ab};
 }
 Atom corner(long long i){i%=K;if(i<0)i+=K;R theta=2*pi*i/K;return {i,{cosl(theta),sinl(theta),0},0};}
 Atom max_atom(V v){
  long long i=llroundl(atan2l(v.b,v.a)*K/(2*pi));Atom best=corner(i);R score=dot(best.p,v);
  R s=dot(a.p,v)-a.A;if(s>score){best=a;score=s;}s=dot(b.p,v)-b.A;if(s>score)best=b;
  return best;
 }
 V project_polygon(V z){
  if(dot(z,z)<powl(cosl(pi/K),2))return z;
  long long j=(long long)floorl(atan2l(z.b,z.a)*K/(2*pi));V u=corner(j).p,v=corner(j+1).p,n=u+v;
  if(dot(n,z)<=dot(n,u))return z;
  V d=v-u; R t=std::clamp(dot(z-u,d)/dot(d,d),0.L,1.L);return u+d*t;
 }
 // Solve maximum dual objective over simplex of <=5 atoms, enumerate supports <=4.
 Answer best_subset(const std::vector<Atom>& cand,V x){
  Answer best{{0,0,0},-1e4000L,0,{}};
  int M=cand.size();
  for(int mask=1;mask<(1<<M);mask++){
   int N=__builtin_popcount(unsigned(mask)); if(N>4)continue;
   int inds[4],cnt=0;for(int i=0;i<M;i++)if(mask&(1<<i))inds[cnt++]=i;
   Atom a0=cand[inds[0]]; V p=a0.p;R off=a0.A;R weights[4]={1,0,0,0};
   int d=N-1;V dif[3];R sc[3];R L[3][4]={};
   if(d){
    for(int i=0;i<d;i++){dif[i]=cand[inds[i+1]].p-a0.p;sc[i]=mag(dif[i]);if(sc[i]==0)goto nextmask;dif[i]=dif[i]*(1/sc[i]);}
    for(int i=0;i<d;i++){
      for(int j=0;j<d;j++)L[i][j]=dot(dif[i],dif[j]);
      L[i][d]=dot(dif[i],x-a0.p)-(cand[inds[i+1]].A-a0.A)/sc[i];
    }
    for(int i=0;i<d;i++){
      int j=i;for(int r=i+1;r<d;r++)if(fabsl(L[r][i])>fabsl(L[j][i]))j=r;
      if(fabsl(L[j][i])<1e-26L)goto nextmask;
      for(int r=i;r<=d;r++)std::swap(L[i][r],L[j][r]);
      R diag=L[i][i];for(int j=i;j<=d;j++)L[i][j]/=diag;
      for(int r=0;r<d;r++)if(r!=i){R f=L[r][i];for(int j=i;j<=d;j++)L[r][j]-=f*L[i][j];}
    }
    for(int i=0;i<d;i++){weights[i+1]=L[i][d]/sc[i];weights[0]-=weights[i+1];}
    for(int i=0;i<N;i++)if(weights[i]<-1e-14L)goto nextmask;
    {R sum=0;for(int i=0;i<N;i++){weights[i]=std::max(0.L,weights[i]);sum+=weights[i];}for(int i=0;i<N;i++)weights[i]/=sum;}
    p={0,0,0};off=0;
    for(int i=0;i<N;i++){p=p+cand[inds[i]].p*weights[i];off+=cand[inds[i]].A*weights[i];}
   }
   {
    R h=dot(p,x)-off-dot(p,p)/2;
    if(h>best.h){best={p,h,0,{}};for(int i=0;i<N;i++)if(weights[i]>1e-18L)best.active.push_back(cand[inds[i]]);}
   }
   nextmask:;
  }
  return best;
 }
 Answer qp(V x,std::vector<Atom>& last){
  ++calls; V z={x.a,x.b,0};V p=project_polygon(z);V u=x-p;Atom q=max_atom(u);R score=dot(q.p,u)-q.A;R top=dot(p,u);
  // If the projection is on interior/edge and the two additional launch facets do not exceed it,
  // no other gradient is possible. Polygon support has already been maximized by implicit oracle.
  if(q.idx>=0 || score<=top+1e-14L*(1+fabsl(top))){
      return {p,dot(p,z)-dot(p,p)/2,std::max(0.L,score-top),{}};
  }
  ++generic;std::vector<Atom> cand=last;
  if(cand.empty())cand.push_back(max_atom(x));
  Answer best;
  for(int it=0;it<100;it++){
    best=best_subset(cand,x); V r=x-best.p;Atom q=max_atom(r);R v=dot(q.p,r)-q.A;
    // derivative at active mixture is h - 0.5||p||².
    R top=best.h-dot(best.p,best.p)/2;R gap=v-top;
    best.gap=gap;
    R rel=std::max(0.L,gap)/(1+std::max(fabsl(top),fabsl(v)));
    if(rel<=2e-12L){max_rel=std::max(max_rel,rel);last=best.active;return best;}
    cand=best.active;
    if(std::any_of(cand.begin(),cand.end(),[&](const Atom& x){return x.idx==q.idx;}))break;
    cand.push_back(q);
  }
  ++bad;last=best.active;
  return best;
 }
};
void simulate(R k,R beta,R gamma,bool nes,int maxsteps){
 R mu=1/k; int m=ceil(log2l(k));int quad=4*m+10;
 std::vector<R> full(maxsteps+1,0),kept(maxsteps+1,0);
 for(int j=0;j<quad;j++){
   R l=j==0?mu:j==1?16*mu:j==2?1:j==3?1.L/8:(1+3*powl(2.L,-(j-4)))/8;
   R x=1,prev=1;for(int t=0;t<=maxsteps;t++){
      full[t]+=x*x;kept[t]+=x*x;R v=x+beta*(x-prev);R xn=nes?v*(1-l):v-gamma*l*x;prev=x;x=xn;
   }
 }
 unsigned long long calls=0,generic=0,bad=0;R maxrel=0;
 for(int j=0;j<=2*m;j++){
   long long K=(j%2?6LL:4LL)*(1LL<<(j/2));Block B(K,mu);
   V x={0,0,0},prev=x;R Y=B.H,Yprev=Y; std::vector<Atom> last,last2;
   R final_value=0;
   for(int t=0;t<=maxsteps;t++){
     Answer a=B.qp(x,last);R value=B.weight*(mu/2*(x.a*x.a+x.b*x.b+Y*Y)+(1-mu)*a.h);
     if(value<0 && value>-1e-70L)value=0;
     full[t]+=value;if(K<=100)kept[t]+=value;if(t==maxsteps)final_value=value;
     V q=x+(x-prev)*beta;R Q=Y+beta*(Y-Yprev);
     if(nes)a=B.qp(q,last2);
     V grad=nes?V{mu*q.a+(1-mu)*a.p.a,mu*q.b+(1-mu)*a.p.b,mu*Q+(1-mu)*a.p.c}:V{mu*x.a+(1-mu)*a.p.a,mu*x.b+(1-mu)*a.p.b,mu*Y+(1-mu)*a.p.c};
     V xn=q-grad*gamma;R Yn=Q-gamma*grad.c;
     prev=x;x=xn;Yprev=Y;Y=Yn;
   }
   calls+=B.calls;generic+=B.generic;bad+=B.bad;maxrel=std::max(maxrel,B.max_rel);
   std::cout<<"block "<<K<<" completed; numerical fallback unresolved "<<B.bad<<"; generic "<<B.generic<<"; final block contribution "<<(double)final_value<<std::endl;
 }
 std::cout<<std::setprecision(17)<<"FINAL kappa "<<(double)k<<" beta "<<(double)beta<<" gamma "<<(double)gamma<<" Nesterov "<<nes<<" calls "<<calls<<" generic "<<generic<<" unresolved "<<bad<<" max relative KKT gap "<<(double)maxrel<<" full start "<<(double)full[0]<<" trunc start "<<(double)kept[0]<<std::endl;
 R eps=powl(k,-12);auto hit=[&](const std::vector<R>& f){for(int t=0;t<=maxsteps;t++)if(f[t]<=eps*f[0])return t;return -1;};
 auto show=[&](const char* n,const std::vector<R>& f){int h=hit(f);std::cout<<n;if(h<0)std::cout<<" no hit within "<<maxsteps<<" steps";else{std::cout<<" first hit "<<h;if(h>0)std::cout<<" (gap/level "<<(double)(f[h-1]/f[0]/eps)<<" one step before, "<<(double)(f[h]/f[0]/eps)<<" at the hit)";}std::cout<<"; at the last step "<<(double)(f[maxsteps]/f[0]/eps)<<std::endl;};
 show("full function:",full);show("version 0.1 function (corners <= 100 only):",kept);
}
int gradmode(){
 long long K;R mu;V x;std::cout<<std::setprecision(17);
 while(std::cin>>K>>mu>>x.a>>x.b>>x.c){Block B(K,mu);std::vector<Atom> last;Answer a=B.qp(x,last);std::cout<<(double)a.p.a<<" "<<(double)a.p.b<<" "<<(double)a.p.c<<" "<<(double)a.h<<" "<<(double)a.gap<<" "<<B.generic<<" "<<B.bad<<"\n";}
 return 0;
}
int main(int argc,char**argv){if(argc>1&&std::string(argv[1])=="grad")return gradmode();if(argc<6)return 1;R k=strtold(argv[1],0),b=strtold(argv[2],0),g=strtold(argv[3],0);bool n=atoi(argv[4]);int T=atoi(argv[5]);simulate(k,b,g,n,T);}
