"""The complete tower function of theorem `universal` and a floating-point stress test of the theorem, written independently of the Lean proof.
Every polygon block is included, also those with millions of corners. A block's gradient is found by projecting on the regular polygon in O(1)
(function `project`); only when one of the two launch planes matters, a small quadratic programme is solved with a support oracle for the corners
(function `grad`). Nothing about the claimed path is assumed. `grad_explicit` is the older solver that lists all corners; `validate_oracle.py`
compares the two, and also the C++ program `full_tower.cpp`. (Version 0.1 of this file silently left out all blocks with more than 100 corners.)
A finite sample proves nothing.  usage: tower_full.py kappa settings seed [horizon]"""
import numpy as np, sys, time
from numba import njit
def Ks(i): return 4*2**(i//2) if i%2==0 else 6*2**(i//2)
def block(K,mu):
    """vertices p (3 real coordinates), offsets A' = A - H q (heights measured from the start height H), H, start value"""
    th=2*np.pi/K; w=np.exp(1j*th); R=1/(4*np.sin(np.pi/K)**2); H=200*R*R/mu
    p=np.zeros((K+3,3)); A=np.zeros(K+3)
    for j in range(K): p[j]=[(w**j).real,(w**j).imag,0]
    z=-R*w; p[K]=[z.real,z.imag,20*R]; z=R*(2-w)*w; p[K+1]=[z.real,z.imag,10*R]
    A[K+1]=10*R*(-812*R/(1-mu))+12.1*R; A[K]=A[K+1]+10*R*(-280*R/(1-mu))+28*R*R   # after subtracting H q
    A[K+2]=0.
    return p,A+.5*(p**2).sum(1),H,R
@njit(cache=True)
def grad_explicit(P,A,x,act,lam,na):
    """maximise <p,x>-|p|^2/2-a(p) over the hull; A here already contains |p|^2/2 at the corners, a = A-|p|^2/2 interpolated"""
    N,d=P.shape
    # fast exact path: x inside the polygon and both launch corners inactive, then p is the planar part of x
    r2=x[0]**2+x[1]**2
    if r2<=(P[0,0]*P[1,0]+P[0,1]*P[1,1]+1)/2*(1-1e-9):
        ok=True
        for i in (N-3,N-2):
            if P[i,2]*x[2]-(A[i]-.5*(P[i,0]**2+P[i,1]**2+P[i,2]**2))>0: ok=False
        if ok:
            p=np.zeros(d); p[0]=x[0]; p[1]=x[1]; act[0]=N-1; lam[0]=1.; return p,.5*r2,1,0.
    y=np.empty(N)
    for i in range(N): y[i]=P[i,0]*x[0]+P[i,1]*x[1]+P[i,2]*x[2]-(A[i]-.5*(P[i,0]**2+P[i,1]**2+P[i,2]**2))
    # objective: sum lam y - |sum lam P|^2/2
    p=np.zeros(d)
    for it in range(400):
        if na==1: s0=1.; ok=True
        n=na
        if n>1:
            KK=np.zeros((n+1,n+1)); r=np.zeros(n+1)
            for i in range(n):
                for k in range(n):
                    KK[i,k]=P[act[i],0]*P[act[k],0]+P[act[i],1]*P[act[k],1]+P[act[i],2]*P[act[k],2]
                KK[i,i]+=1e-13*(1+KK[i,i]); KK[i,n]=1.;KK[n,i]=1.;r[i]=y[act[i]]
            r[n]=1.; s=np.linalg.solve(KK,r); im=-1; al=1.
            for i in range(n):
                if s[i]<-1e-13:
                    q=lam[i]/(lam[i]-s[i])
                    if q<al or im<0: al=min(al,q);im=i
            if im>=0:
                for i in range(n): lam[i]+=al*(s[i]-lam[i])
                for i in range(im,n-1): act[i]=act[i+1];lam[i]=lam[i+1]
                na-=1; continue
            for i in range(n): lam[i]=s[i]
        else: lam[0]=1.
        p[:]=0.; v=0.
        for i in range(na):
            v+=lam[i]*y[act[i]]
            for k in range(3): p[k]+=lam[i]*P[act[i],k]
        pp=p[0]**2+p[1]**2+p[2]**2; best=-1e300; j=0
        for i in range(N):
            o=y[i]-(P[i,0]*p[0]+P[i,1]*p[1]+P[i,2]*p[2])
            if o>best: best=o;j=i
        res=best-(v-pp)
        if res<1e-9*(1+abs(best)) or na>=6: return p,v-.5*pp,na,res
        for i in range(na):
            if act[i]==j: return p,v-.5*pp,na,res
        act[na]=j; lam[na]=0.; na+=1
    return p,v-.5*pp,-1,res
def launch(K,mu):
    """the two launch planes (3 coordinates, offset with heights measured from the start height), start height, R, weight w^2 of the block"""
    th=2*np.pi/K; R=1/(4*np.sin(np.pi/K)**2); w=complex(np.cos(th),np.sin(th)); Q=np.zeros((2,4)); z=-R*w; Q[0]=[z.real,z.imag,20*R,0]; z=R*(2-w)*w; Q[1]=[z.real,z.imag,10*R,0]
    Q[1,3]=-8120*R*R/(1-mu)+12.1*R; Q[0,3]=Q[1,3]-2800*R*R/(1-mu)+28*R*R
    return Q,200*R*R/mu,R,mu/(21000*R**4)
@njit(cache=True)
def project(K,x,y):
    """nearest point of the regular K-gon with corners exp(2 pi i j/K): turn the sector of (x,y) to the right, clip, turn back"""
    h=np.pi/K; c=np.cos(h); s=np.sin(h)
    if x*x+y*y<=c*c: return x,y
    th=(np.floor(np.arctan2(y,x)/(2*h))+.5)*2*h; C=np.cos(th); S=np.sin(th); u=x*C+y*S; v=y*C-x*S
    if u<=c: return x,y
    v=min(s,max(-s,v)); return c*C-v*S,c*S+v*C
@njit(cache=True)
def grad(K,Q,x,at,lam,na):
    """gradient p of the envelope at x (height measured from the start), its value, new number of active atoms (0: projection), dual residual
    relative to the size of the terms it is computed from.
    at, lam: up to 6 atoms (three coordinates, offset) and their weights, kept from the last programme as a warm start"""
    p=np.zeros(3); p[0],p[1]=project(K,x[0],x[1]); u0=x[0]-p[0]; u1=x[1]-p[1]; top=p[0]*u0+p[1]*u1; ok=True
    for i in range(2):
        if Q[i,0]*u0+Q[i,1]*u1+Q[i,2]*x[2]-Q[i,3]>top: ok=False
    if ok: return p,p[0]*x[0]+p[1]*x[1]-.5*(p[0]**2+p[1]**2),0,0.
    cand=np.zeros((3,4)); cand[1]=Q[0]; cand[2]=Q[1]
    if na==0:
        j=np.round(np.arctan2(x[1],x[0])*K/(2*np.pi)); cand[0,0]=np.cos(2*np.pi*j/K); cand[0,1]=np.sin(2*np.pi*j/K); b=-1e300
        for i in range(3):
            v=cand[i,0]*x[0]+cand[i,1]*x[1]+cand[i,2]*x[2]-cand[i,3]-.5*(cand[i,0]**2+cand[i,1]**2+cand[i,2]**2)
            if v>b: b=v; at[0]=cand[i]
        lam[0]=1.; na=1
    rel=1e9; val=0.
    for it in range(200):
        n=na
        if n>1:
            s=np.zeros(n); y=np.zeros(n)
            for i in range(n):
                s[i]=max(1.,np.sqrt(at[i,0]**2+at[i,1]**2+at[i,2]**2)); y[i]=at[i,0]*x[0]+at[i,1]*x[1]+at[i,2]*x[2]-at[i,3]
            M=np.zeros((n+1,n+1)); r=np.zeros(n+1)
            for i in range(n):
                for k in range(n): M[i,k]=(at[i,0]*at[k,0]+at[i,1]*at[k,1]+at[i,2]*at[k,2])/(s[i]*s[k])
                M[i,i]+=1e-14; M[i,n]=1/s[i]; M[n,i]=1/s[i]; r[i]=y[i]/s[i]
            r[n]=1.; z=np.linalg.solve(M,r); al=1.; im=-1
            if n==2:   # two atoms: direct formula in the difference of the atoms, no cancellation between huge numbers
                num=at[0,3]-at[1,3]; den=0.
                for k in range(3): e=at[1,k]-at[0,k]; num+=e*(x[k]-at[0,k]); den+=e*e
                z[1]=num/den*s[1]; z[0]=(1-num/den)*s[0]
            for i in range(n):
                z[i]/=s[i]
                if z[i]<-1e-13:
                    q=lam[i]/(lam[i]-z[i])
                    if im<0 or q<al: al=min(al,q); im=i
            if im>=0:
                for i in range(n): lam[i]+=al*(z[i]-lam[i])
                for i in range(im,n-1): at[i]=at[i+1]; lam[i]=lam[i+1]
                na-=1; continue
            t=0.
            for i in range(n): lam[i]=max(0.,z[i]); t+=lam[i]
            for i in range(n): lam[i]/=t
        else: lam[0]=1.
        p[:]=0.; off=0.
        for i in range(na):
            off+=lam[i]*at[i,3]
            for k in range(3): p[k]+=lam[i]*at[i,k]
        u0=x[0]-p[0]; u1=x[1]-p[1]; u2=x[2]-p[2]; top=p[0]*u0+p[1]*u1+p[2]*u2-off; val=top+.5*(p[0]**2+p[1]**2+p[2]**2)
        j=np.round(np.arctan2(u1,u0)*K/(2*np.pi)); cand[0,0]=np.cos(2*np.pi*j/K); cand[0,1]=np.sin(2*np.pi*j/K); b=-1e300; ib=0
        for i in range(3):
            v=cand[i,0]*u0+cand[i,1]*u1+cand[i,2]*u2-cand[i,3]
            if v>b: b=v; ib=i
        rel=max(0.,b-top)/(1+np.sqrt((p[0]**2+p[1]**2+p[2]**2)*(u0**2+u1**2+u2**2))+abs(off))   # relative to the size of the terms that cancel
        if rel<1e-13 or na>=6: return p,val,na,rel
        for i in range(na):
            if at[i,0]==cand[ib,0] and at[i,1]==cand[ib,1] and at[i,2]==cand[ib,2]: return p,val,na,rel
        at[na]=cand[ib]; lam[na]=0.; na+=1
    return p,val,na,rel
@njit(cache=True)
def runblock(K,Q,H,mu,b,g,T,out,wt,nes):
    """adds wt * f_block(x_t) to out[t], t=0..T, for heavy ball (nes False) or Nesterov (nes True; then g=1); returns largest solver residual and number of programmes solved"""
    x=np.zeros(3); xo=np.zeros(3); Y=H; Yo=H; at=np.zeros((7,4)); lam=np.zeros(7); na=0; at2=np.zeros((7,4)); lam2=np.zeros(7); n2=0; mr=0.; cnt=0; y=np.zeros(3)
    for t in range(T+1):
        p,h,na,res=grad(K,Q,x,at,lam,na); mr=max(mr,res); cnt+=na>0
        out[t]+=wt*(mu/2*(x[0]**2+x[1]**2+Y*Y)+(1-mu)*h)
        for k in range(3): y[k]=x[k]+b*(x[k]-xo[k])
        V=Y+b*(Y-Yo); c0,c1,c2=x[0],x[1],Y
        if nes: p,h,n2,res=grad(K,Q,y,at2,lam2,n2); mr=max(mr,res); cnt+=n2>0; c0,c1,c2=y[0],y[1],V
        gz=mu*c2+(1-mu)*p[2]
        for k in range(3): xo[k]=x[k]
        x[0]=y[0]-g*(mu*c0+(1-mu)*p[0]); x[1]=y[1]-g*(mu*c1+(1-mu)*p[1]); x[2]=y[2]-g*gz; Yo=Y; Y=V-g*gz
        if abs(Y)>1e140 or abs(x[0])>1e140: out[t+1:]=1e300; return mr,cnt
    return mr,cnt
@njit(cache=True)
def quads(l,b,g,T,out,nes):
    for c in l:
        a=1.;ao=1.
        for t in range(T+1):
            if abs(a)>1e140: out[t:]=1e300; break
            out[t]+=a*a; v=a+b*(a-ao); z=v*(1-c) if nes else v-g*c*a; ao=a;a=z
def crossing(f,level):
    """first index with f <= level, or None when there is none (never 0 or the cap by accident)"""
    k=np.flatnonzero(f<=level); return int(k[0]) if len(k) else None
class Tower:
    """all 6m+11 pieces for condition number kappa; Kmax only for comparisons with version 0.1"""
    def __init__(s,kappa,Kmax=None):
        s.k=kappa; s.mu=mu=1/kappa; s.m=int(np.ceil(np.log2(kappa))); m=s.m; s.pieces=6*m+11
        assert 1<=2**m*mu<=2
        s.l=np.array([mu,16*mu,1,1/8]+[(1+3/2**j)/8 for j in range(4*m+6)])
        s.K=[Ks(i) for i in range(2*m+1) if Kmax is None or Ks(i)<=Kmax]; s.B=[launch(K,mu) for K in s.K]
        f,_,_=s.path(.5,1.,0); s.start=float(f[0]); assert s.start<=s.pieces
    def path(s,b,g,T,nes=False,below=None):
        """gap F(x_t), t=0..T; largest relative residual; programmes solved. With `below`, stops early and returns None once no t can satisfy F<=below"""
        out=np.zeros(T+1); quads(s.l,b,g,T,out,nes); mr=0.; cnt=0
        for K,(Q,H,R,w) in zip(s.K,s.B):
            if below is not None and not (out<=below).any(): return None,mr,cnt
            r,c=runblock(K,Q,H,s.mu,b,g,T,out,w,nes); mr=max(mr,r); cnt+=c
        return out,mr,cnt
if __name__=="__main__":
    kap=float(sys.argv[1]); N=int(sys.argv[2]); seed=int(sys.argv[3]); T=int(sys.argv[4]) if len(sys.argv)>4 else 20000; rng=np.random.default_rng(seed); S=Tower(kap); mu=S.mu; worst=(1e18,); mres=0; fails=0
    for n in range(N):
        g=np.exp(rng.uniform(np.log(1000*mu),np.log(4.05))); a=np.exp(rng.uniform(np.log(20*mu),np.log(min(2,max(g/20,40*mu)))))
        z=rng.random()
        if z<.15: a=399*mu*(1+1e-3*rng.normal())
        elif z<.3: a=g/100*(1+1e-3*rng.normal())
        elif z<.35: a=-rng.random()*mu*100
        elif z<.4: g=-g
        b=1-a; f,mr,_=S.path(b,g,T); mres=max(mres,mr)
        t=np.arange(T+1); lo=6*np.log(mu)+2*t*np.log1p(-200*mu)+np.log(S.start)
        sl=float((np.log(np.maximum(f,1e-300))-lo).min()); fails+=sl<0
        worst=min(worst,(sl,float(b),float(g)))
    print("kappa %g seed %d settings %d horizon %d pieces %d (all) start %.12g failures %d smallest log margin over the bound %.3f at beta=%r gamma=%r largest relative residual %.1e"%(kap,seed,N,T,S.pieces,S.start,fails,*worst,mres))
