"""Adversarial floating-point test of the tower function (theorem `universal`), written independently of the Lean proof.
The gradient of every block is computed by solving its small quadratic programme (active-set method), for arbitrary paths, so nothing
about the claimed path (the lock) is assumed.  Blocks with very many corners are left out: they can only make F(x_t) larger, and the
start value is over-counted by the number of pieces, so a pass here is a pass for the full function (up to rounding).
A finite sample proves nothing.  usage: tower_full.py kappa seconds seed"""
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
def grad(P,A,x,act,lam,na):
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
@njit(cache=True)
def runblock(P,A,H,mu,b,g,T,out,wt):
    """adds wt * f_block(x_t) to out[t]; returns largest solver residual"""
    x=np.zeros(3); xo=np.zeros(3); Y=H; Yo=H; act=np.zeros(10,np.int64); lam=np.zeros(10); act[0]=len(A)-3; lam[0]=1.; na=1; mr=0.
    for t in range(T+1):
        p,h,na,res=grad(P,A,x,act,lam,na)
        if na<0: na=1; act[0]=len(A)-1; lam[0]=1.; mr=1e9
        mr=max(mr,res/(1+abs(h)))
        out[t]+=wt*(mu/2*(x[0]**2+x[1]**2+Y*Y)+(1-mu)*h)
        gz=(1-mu)*p[2]+mu*Y
        Yn=Y+b*(Y-Yo)-g*gz; yn=x[2]+b*(x[2]-xo[2])-g*gz
        for k in range(2):
            z=x[k]+b*(x[k]-xo[k])-g*(mu*x[k]+(1-mu)*p[k]); xo[k]=x[k]; x[k]=z
        xo[2]=x[2]; x[2]=yn; Yo=Y; Y=Yn
        if Y>1e140 or Y<-1e140 or abs(x[0])>1e140: out[t+1:]=1e300; return mr
    return mr
@njit(cache=True)
def quads(l,b,g,T,out):
    for c in l:
        a=1.;ao=1.
        for t in range(T+1):
            if abs(a)>1e140: out[t:]=1e300; break
            out[t]+=a*a; z=a+b*(a-ao)-g*c*a; ao=a;a=z
class Tower:
    def __init__(s,kappa,Kmax=100):
        s.k=kappa; s.mu=mu=1/kappa; s.m=int(np.floor(np.log2(2*kappa))); m=s.m; s.pieces=6*m+11
        assert 1<=2**m*mu<=2
        s.l=np.array([mu,16*mu,1,1/8]+[(1+3/2**j)/8 for j in range(4*m+6)])
        s.B=[block(Ks(i),mu)+(mu/(21000*(1/(4*np.sin(np.pi/Ks(i))**2))**4),) for i in range(2*m+1) if Ks(i)<=Kmax]
    def path(s,b,g,T,blocks=True):
        out=np.zeros(T+1); quads(s.l,b,g,T,out); mr=0.
        if blocks:
            for P,A,H,R,w in s.B: mr=max(mr,runblock(P,A,H,s.mu,b,g,T,out,w))
        return out,mr
if __name__=="__main__":
    kap=float(sys.argv[1]); sec=float(sys.argv[2]); rng=np.random.default_rng(int(sys.argv[3])); S=Tower(kap); mu=S.mu; t0=time.time(); n=0; worst=(1e18,); mres=0; T=20000
    start=S.path(.5,1.,0)[0][0]; assert start<=S.pieces
    while time.time()-t0<sec:
        g=np.exp(rng.uniform(np.log(1000*mu),np.log(4.05))); a=np.exp(rng.uniform(np.log(20*mu),np.log(min(2,max(g/20,40*mu)))))
        z=rng.random()
        if z<.15: a=399*mu*(1+1e-3*rng.normal())
        elif z<.3: a=g/100*(1+1e-3*rng.normal())
        elif z<.35: a=-rng.random()*mu*100
        elif z<.4: g=-g
        b=1-a; f,mr=S.path(b,g,T); mres=max(mres,mr); n+=1
        t=np.arange(T+1); lo=6*np.log(mu)+2*t*np.log1p(-200*mu)+np.log(S.pieces)
        sl=(np.log(np.maximum(f,1e-300))-lo)[1:].min()
        worst=min(worst,(float(sl),float(b),float(g)))
    print("kappa %g settings %d horizon %d; smallest log margin over the bound %.3f at beta=%.6f gamma=%.6f; solver residual %.1e"%(kap,n,T,*worst,mres))
