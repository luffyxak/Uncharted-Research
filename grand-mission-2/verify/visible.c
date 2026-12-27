// End-to-end run of heavy ball on the explicit kappa=1000 function, with the TRUE gradient of every piece.
// piece file: "Q lam" | "P K x y" (plane K-gon) | "Y K hx hy c x y e" (pyramid). gradient of P,Y pieces: mu x+(1-mu)Proj(x).
// All pieces are scaled so that each start has the same norm 1/sqrt(N); total start norm 1, at rest.
// usage: visible pieces.txt T mode   (stdin: beta gamma per line)  mode 3: matrix of which piece holds which setting; mode 0: stop at the first piece whose own error is >= 1e-4 (a lower bound); 1: full sum; 2: Nesterov
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
typedef struct{int k,K;double lam,h[3],x[3],w;double v[64][2];double b,g;}piece; piece P[4000];int N=0; static const double mu=1e-3;
static double seg(const double*p,const double*a,const double*b,double*o){double d[3],t=0,n=0;for(int i=0;i<3;i++){d[i]=b[i]-a[i];t+=(p[i]-a[i])*d[i];n+=d[i]*d[i];}t/=n;t=t<0?0:t>1?1:t;double s=0;for(int i=0;i<3;i++){o[i]=a[i]+t*d[i];s+=(p[i]-o[i])*(p[i]-o[i]);}return s;}
static void base2(int K,double x,double y,double*o){double th=2*M_PI/K,a=(floor(atan2(y,x)/th)+.5)*th,c=cos(a),s=sin(a),u=x*c+y*s,v=-x*s+y*c,r=cos(th/2),q=sin(th/2);if(u>r){u=r;v=v>q?q:v<-q?-q:v;}o[0]=u*c-v*s;o[1]=u*s+v*c;}
static void proj(piece*q,const double*p,double*o){ if(q->k==1){base2(q->K,p[0],p[1],o);o[2]=0;return;}
  int K=q->K; double best; int inside=p[2]>=0; base2(K,p[0],p[1],o);o[2]=0; double b2=(p[0]-o[0])*(p[0]-o[0])+(p[1]-o[1])*(p[1]-o[1])+p[2]*p[2]; best=b2;
  const double*A=q->h;
  for(int i=0;i<K;i++){int j=(i+1)%K;double a[3]={q->v[i][0],q->v[i][1],0},b[3]={q->v[j][0],q->v[j][1],0},n[3],e1[3],e2[3];
    for(int m=0;m<3;m++){e1[m]=b[m]-a[m];e2[m]=A[m]-a[m];}
    n[0]=e1[1]*e2[2]-e1[2]*e2[1];n[1]=e1[2]*e2[0]-e1[0]*e2[2];n[2]=e1[0]*e2[1]-e1[1]*e2[0];   // outward
    double nn=n[0]*n[0]+n[1]*n[1]+n[2]*n[2],d=(p[0]-a[0])*n[0]+(p[1]-a[1])*n[1]+(p[2])*n[2]; if(d<=0)continue; inside=0;
    double r[3],f[3];for(int m=0;m<3;m++)f[m]=p[m]-d/nn*n[m];
    // is the foot inside the triangle
    double *T[3];double B[3]={A[0],A[1],A[2]};T[0]=a;T[1]=b;T[2]=B;int in=1;for(int m=0;m<3;m++){double*s=T[m],*t=T[(m+1)%3];double ex=t[0]-s[0],ey=t[1]-s[1],ez=t[2]-s[2],fx=f[0]-s[0],fy=f[1]-s[1],fz=f[2]-s[2];
      double cx=ey*fz-ez*fy,cy=ez*fx-ex*fz,cz=ex*fy-ey*fx;if(cx*n[0]+cy*n[1]+cz*n[2]<0)in=0;}
    double s2; if(in){s2=d*d/nn;if(s2<best){best=s2;memcpy(o,f,24);}}
    else for(int m=0;m<3;m++){s2=seg(p,T[m],T[(m+1)%3],r);if(s2<best){best=s2;memcpy(o,r,24);}}}
  if(inside){memcpy(o,p,24);} }
static void grad(piece*q,const double*x,double*g){if(q->k==0){g[0]=q->lam*x[0];g[1]=g[2]=0;return;}double o[3];proj(q,x,o);for(int i=0;i<3;i++)g[i]=mu*x[i]+(1-mu)*o[i];}
static double run(piece*q,double b,double g,int T,int nes){double x[3],y[3],n[3],G[3],l0=0,l1=0;memcpy(x,q->x,24);memcpy(y,x,24);
  for(int t=0;t<T;t++){ if(nes){double be=(1-sqrt(mu))/(1+sqrt(mu)),z[3];for(int i=0;i<3;i++)z[i]=x[i]+be*(x[i]-y[i]);grad(q,z,G);for(int i=0;i<3;i++)n[i]=z[i]-G[i];}
    else{grad(q,x,G);for(int i=0;i<3;i++)n[i]=x[i]+b*(x[i]-y[i])-g*G[i];} memcpy(y,x,24);memcpy(x,n,24);double m=fabs(x[0])+fabs(x[1])+fabs(x[2]);if(!(m<1e12))return 1e12;if(m+fabs(y[0])+fabs(y[1])+fabs(y[2])<1e-14)return 0;}
  for(int i=0;i<3;i++){l0+=x[i]*x[i];l1+=y[i]*y[i];}return sqrt(l0>l1?l0:l1)*q->w;}
int main(int c,char**a){FILE*f=fopen(a[1],"r");char t[4];int T=atoi(a[2]),mode=atoi(a[3]);while(fscanf(f,"%3s",t)==1){piece*q=&P[N++];memset(q,0,sizeof*q);
    if(t[0]=='Q'){q->k=0;fscanf(f,"%lf",&q->lam);q->x[0]=1;}
    else if(t[0]=='P'){q->k=1;fscanf(f,"%d %lf %lf %lf %lf",&q->K,q->x,q->x+1,&q->b,&q->g);}
    else{q->k=2;fscanf(f,"%d %lf %lf %lf %lf %lf %lf %lf %lf",&q->K,q->h,q->h+1,q->h+2,q->x,q->x+1,q->x+2,&q->b,&q->g);}
    for(int i=0;i<q->K&&i<64;i++){q->v[i][0]=cos(2*M_PI*i/q->K);q->v[i][1]=sin(2*M_PI*i/q->K);}}
  for(int i=0;i<N;i++)P[i].w=1/(sqrt(N)*sqrt(P[i].x[0]*P[i].x[0]+P[i].x[1]*P[i].x[1]+P[i].x[2]*P[i].x[2]));
  double b,g;static double key[4000];static int id[4000]; if(mode==2){double s=0;for(int i=0;i<N;i++){double r=run(P+i,0,0,T,1);s+=r*r;}printf("%.4e\n",sqrt(s));return 0;}
  if(mode==3){while(scanf("%lf %lf",&b,&g)==2){for(int i=0;i<N;i++){double r=run(P+i,b,g,T,0)/P[i].w;putchar(r>.5&&r<1e6?'1':'0');}putchar(10);}return 0;}
  while(scanf("%lf %lf",&b,&g)==2){ for(int i=0;i<N;i++){id[i]=i;key[i]=P[i].k==0?-1:fabs(log(fabs(1-P[i].b)/fabs(1-b+1e-9)))+fabs(log(P[i].g/fabs(g+1e-12)));}
    for(int i=1;i<N;i++){int j=i,z=id[i];double k=key[z];while(j>0&&key[id[j-1]]>k){id[j]=id[j-1];j--;}id[j]=z;}
    double s=0;for(int i=0;i<N;i++){double r=run(P+id[i],b,g,T,0);if(mode==0&&r>=1e-4){s=r*r;break;}s+=r*r;if(s>1e12)break;}
    printf("%.17g %.17g %.4e\n",b,g,sqrt(s));}
}
