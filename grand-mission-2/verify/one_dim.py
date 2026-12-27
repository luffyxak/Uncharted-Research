# Dimension one, constant 17, tested without using the Lean files.
# (A) For settings in the bad region, boundary cases included: build the cosine cycle in 50 digits, check that its data are interpolated by an
#     increasing function with slopes strictly inside (mu,1) that vanishes at 0.
# (B) Build ONE function that carries many cycles at nested scales plus the linear core; check its slopes on random pairs; run heavy ball on it
#     at slightly wrong settings and starts (cycles survive), and at settings outside the region (measured rate never below 1-17mu).
import sys, random
import numpy as np
from mpmath import mp, mpf, cos, pi, sin, cot
mp.dps=50; seed=int(sys.argv[1]) if len(sys.argv)>1 else 1; random.seed(seed); rng=np.random.default_rng(seed)
def cyc(mu,b,g):
    """returns X,V,r (mpf) or None"""
    ks=[2] if g>2*(1+b) else list(range(3,2000))
    a=1-b+g*mu/3
    for K in ks:
        if K>2:
            y=1-cos(pi/K); y1=1-cos(pi/(K+1))
            if not (2*y>a>=2*y1): continue
        th=2*pi/K
        c=[cos(th*(t+mpf(1)/4)) for t in range(K)]
        gr=[(c[t]+b*(c[t]-c[t-1])-c[(t+1)%K])/g for t in range(K)]
        o=sorted(range(K),key=lambda t:c[t]); 
        sl=[]; room=[]
        for i,j in zip(o,o[1:]):
            dx=c[j]-c[i]; dg=gr[j]-gr[i]
            if abs(dx)<mpf(10)**-40: assert abs(dg)<mpf(10)**-38; continue
            sl.append(dg/dx); v=(dg-mu*dx)/(1-mu); room+= [v,(dx-v)/3]
        if min(room)<=0: return None
        # zero of the gradient: m with mu*(c-m)<g<(c-m) above and reversed below
        best=None
        for i,j in zip(o,o[1:]):
            if gr[i]<0<gr[j]:
                lo=max(c[j]-gr[j]/mu,c[i]-gr[i]); hi=min(c[j]-gr[j],c[i]-gr[i]/mu); assert lo<hi,(lo,hi); best=(lo+hi)/2
        if best is None: return None
        X=[x-best for x in c]; V=[(gr[t]-mu*X[t])/(1-mu) for t in range(K)]
        room+=[abs(v) for v in V]+[(abs(X[t])-abs(V[t]))/3 for t in range(K)]
        assert all(V[t]*X[t]>0 for t in range(K))
        return X,V,min(room),K,min(sl),max(sl)
    return None
def inreg(mu,b,g,k=17):
    r=1-k*mu; A=1+b-g*mu
    return abs(b)<=r*r and r*r-A*r+b>=0 and r*r+A*r+b>=0
def setting(mu):
    r=1-17*mu; c=random.randrange(6)
    a=mpf(10)**mpf(random.uniform(float(mp.log10(34*mu)),0.29)); b=1-a if c else -r*r*mpf(random.random())
    if c==1: b=r*r                                   # largest momentum
    # p(rho)=0  <=> g mu = 1+b-(r^2+b)/r ; p(-rho)=0 <=> g mu = 1+b+(r^2+b)/r
    g1=(1+b-(r*r+b)/r)/mu; g2=(1+b+(r*r+b)/r)/mu
    if c==2: g=g1*(1+mpf(10)**-30)
    elif c==3: g=g2*(1-mpf(10)**-30)
    else: g=mp.exp(mp.log(g1)+(mp.log(g2)-mp.log(g1))*mpf(random.random()))
    return b,g
n=0; worst=[9,9]
for _ in range(1500):
    mu=mpf(1)/1000 if random.random()<.4 else mpf(10)**-mpf(random.uniform(3,5)); b,g=setting(mu)
    if not inreg(mu,b,g): continue
    d=cyc(mu,b,g); assert d,("no cycle",mu,b,g)
    n+=1; worst[0]=min(worst[0],d[4]/mu-1); worst[1]=min(worst[1],1-d[5])
print("A: settings",n,"all have an admissible cycle; smallest (slope/mu-1)=%.3e smallest (1-slope)=%.3e"%(worst[0],worst[1]))
# (B)
mu=1e-3; m=mpf(1)/1000; cs=[]
while len(cs)<6:
    b,g=setting(m)
    if inreg(m,b,g):
        X,V,r,K,_,_=cyc(m,b,g)
        if r>1e-3 : cs.append((float(b),float(g),np.array(X,float),np.array(V,float),float(r)))
s=1.0; C=[];W=[];R=[]; scale=[]
for b,g,X,V,r in cs:
    if scale: s=scale[-1]*min(rr for *_,rr in cs)/(2*max(abs(np.concatenate([c[2] for c in cs])))+1)
    scale.append(s); C+=list(s*X); W+=list(s*V); R+=[s*r]*len(X)
core=scale[-1]*min(c[4] for c in cs)*.4; C=np.array(C+[0.]);W=np.array(W+[0.]);R=np.array(R+[core])
h=lambda x: np.min(W+np.maximum(0,x-C-R))
for i in range(len(C)):           # interpolation on every window
    for x in (C[i]-R[i],C[i],C[i]+R[i]): assert abs(h(x)-W[i])<=1e-12*max(1,1) and abs(h(x)-W[i])<=1e-9*R[i],(i,h(x),W[i])
xs=np.concatenate([rng.uniform(-3,3,1500),rng.uniform(-3,3,3000)*10.**rng.uniform(-18,0,3000)]); xs.sort(); hs=np.array([h(x) for x in xs])
d=np.diff(hs); dx=np.diff(xs); assert (d>=-1e-15).all() and (d<=dx+1e-15).all()
grad=lambda x: mu*x+(1-mu)*h(x)
ok=0
for (b,g,X,V,r),s in zip(cs,scale):
    for _ in range(3):
        dl=1e-9; bb=b+rng.uniform(-dl,dl); gg=g+rng.uniform(-dl,dl); x0=s*X[0]*(1+1e-6*rng.uniform(-1,1)); x1=s*X[1]*(1+1e-6*rng.uniform(-1,1))
        if not inreg(mu,bb,gg): continue
        for t in range(6000):
            x0,x1=x1,x1+bb*(x1-x0)-gg*grad(x1)
            assert abs(x1-s*X[(t+2)%len(X)])<=s*r
        ok+=1
print("B: one function with",len(cs),"cycles at scales down to %.1e;"%scale[-1],"runs of 6000 steps that stayed on their cycle:",ok)
# outside the region: rate measured by log|x| over a long run, many starts, keep the slowest start
tot=0; low=9
for _ in range(60):
    b=rng.uniform(-1.05,1.0) if rng.random()<.5 else 1-10**rng.uniform(-3.5,0); g=10**rng.uniform(-1,3.6)
    if inreg(mu,b,g): continue
    best=-9
    for _ in range(12):
        x0,x1=rng.normal(size=2)*(core if rng.random()<.6 else 1); T=3000; l=0.
        x0,x1=float(x0),float(x1); y=[]; st=max(abs(x0),abs(x1))
        for t in range(T):
            x0,x1=x1,x1+b*(x1-x0)-g*grad(x1); m_=max(abs(x0),abs(x1))
            if not (1e-300<m_<1e200): break
            if t>=T-200 : y.append(m_)
        if m_>=1e200: best=9;break
        if m_<=1e-300: best=max(best,(1e-300/st)**(1/max(t,1)));continue
        best=max(best,(max(y)/st)**(1/T))
    tot+=1; low=min(low,best)
print("B: settings outside the region",tot,"; smallest measured per-step factor over the slowest of 12 starts %.4f (1-17mu=%.4f)"%(low,1-17*mu))
