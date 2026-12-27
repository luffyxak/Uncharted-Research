"""Numerical experiment (not a proof): fastest heavy ball found on the tower, and Nesterov, for the same function and start.
usage: first_hit.py kappa power seconds   -> accuracy eps = kappa^-power
full arguments: kappa power seconds cap/(kappa log(1/eps)) [start (1-beta)kappa] [start gamma/(1-beta)]"""
from tower_full_v01 import *
@njit(cache=True)
def nes_quads(l,b,T,out):
    for c in l:
        a=1.;ao=1.
        for t in range(T+1):
            out[t]+=a*a; y=a+b*(a-ao); ao=a; a=y-c*y
@njit(cache=True)
def nes_block(P,A,H,mu,b,T,out,wt):
    x=np.zeros(3); xo=np.zeros(3); Y=H; Yo=H; act=np.zeros(10,np.int64); lam=np.zeros(10); act[0]=len(A)-3; lam[0]=1.; na=1
    ac2=act.copy(); la2=lam.copy(); n2=1
    for t in range(T+1):
        p,h,n2,res=grad(P,A,x,ac2,la2,n2)
        out[t]+=wt*(mu/2*(x[0]**2+x[1]**2+Y*Y)+(1-mu)*h)
        y=x+b*(x-xo); Yy=Y+b*(Y-Yo); p,h,na,res=grad(P,A,y,act,lam,na)
        xo=x.copy(); Yo=Y
        x=np.empty(3); x[0]=(1-mu)*(y[0]-p[0]); x[1]=(1-mu)*(y[1]-p[1]); gz=(1-mu)*p[2]+mu*Yy; x[2]=y[2]-gz; Y=Yy-gz
if __name__=="__main__":
    kap=float(sys.argv[1]); eps=kap**-float(sys.argv[2]); sec=float(sys.argv[3]); S=Tower(kap); mu=S.mu; t0=time.time(); rng=np.random.default_rng(0)
    TN=int(3*np.sqrt(kap)*np.log(2/eps)); o=np.zeros(TN+1); b=(1-mu**.5)/(1+mu**.5); nes_quads(S.l,b,TN,o)
    for P,A,H,R,w in S.B: nes_block(P,A,H,mu,b,TN,o,w)
    ne=int(np.argmax(o<=eps*o[0]))
    def hit(b,g,cap):
        T=min(4000,cap)
        while True:
            q,_=S.path(b,g,T,False); 
            if (q<=eps*o[0]).any() or T>=cap: break
            T=min(cap,T*3)
        k=np.nonzero(q<=eps*o[0])[0]
        if len(k)==0: return cap+1
        T=min(cap,int(k[0]*1.2)+50); f,_=S.path(b,g,T); k=np.nonzero(f<=eps*o[0])[0]
        if len(k): return int(k[0])
        if T<cap: 
            f,_=S.path(b,g,cap); k=np.nonzero(f<=eps*o[0])[0]
            return int(k[0]) if len(k) else cap+1
        return cap+1
    best=(int(kap*np.log(1/eps)*float(sys.argv[4])),0,0); n=0
    if len(sys.argv)>5:
        a=float(sys.argv[5])/kap; g=float(sys.argv[6])*a; best=min(best,(hit(1-a,g,best[0]),1-a,g))
    while time.time()-t0<sec*.5:
        a=np.exp(rng.uniform(np.log(mu),-1)); g=min(np.exp(rng.uniform(np.log(a),np.log(100*a))),3.99); h=hit(1-a,g,best[0]); n+=1
        if h<best[0]: best=(h,1-a,g)
    s=.1
    while time.time()-t0<sec:
        b2=1-(1-best[1])*np.exp(s*rng.normal()); g2=min(best[2]*np.exp(s*rng.normal()),3.99); h=hit(b2,g2,best[0]); n+=1
        if h<best[0]: best=(h,b2,g2)
        else: s=max(s*.97,1e-4)
    print("kappa %g eps %.2e: Nesterov %d; fastest heavy ball found %d (beta %.6f gamma %.5f, (1-beta)kappa=%.2f, gamma/(1-beta)=%.2f), %d settings; proved lower bound %d, Nesterov bound %d; hb/(kappa log(1/eps))=%.4f"%(kap,eps,ne,best[0],best[1],best[2],(1-best[1])*kap,best[2]/(1-best[1]),n,kap*np.log(1/eps)/802,np.ceil(np.sqrt(kap)*np.log(2/eps)),best[0]/(kap*np.log(1/eps))))
