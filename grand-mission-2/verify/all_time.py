# All-time bound  max(|x_t|,|x_t+1|) >= mu^22 (1-10mu)^t , both halves, high precision, without the Lean files.
# (A) outside region9: one of the three quadratics (curvature mu, 16mu, 1) has max over t,t+1 of |q| >= mu^2 (1-10mu)^t.
# (B) inside region9: the decaying spiral started at rest satisfies the published necessary and sufficient interpolation inequalities
#     (Taylor, Hendrickx, Glineur 2017) for the mu-strongly convex 1-smooth class together with the minimiser 0, on a sample of times up to 4000;
#     then a run at a setting wrong by mu^14 stays in the tubes and keeps |x_t| >= mu^7 (1-8mu)^t |x_0|.
import sys, random
from mpmath import mp, mpf, mpc, exp, pi, cos, sin, log, sqrt
seed=int(sys.argv[1]); random.seed(seed); mp.dps=40
def in9(mu,b,g):
    r=1-9*mu; return 0<=b<=r*r and r*r-(1+b-g*mu)*r+b>=0 and g<=2*(1+b)
U=lambda a,b: mpf(random.uniform(float(a),float(b)))
nA=0; low=mpf(10)**99
while nA<250:
    mu=mpf(1)/1000 if random.random()<.5 else 10**-U(3,5); r=1-9*mu; c=random.randrange(8)
    if c==0: b=r*r*(1+10**-U(3,25)); g=10**U(-6,.6)                # just above the top of the region
    elif c==1: b=r*r*U(0,1); g=(1+b-r-b/r)/mu*(1-10**-U(3,25))     # just left of it
    elif c==2: b=U(0,1); g=2*(1+b)*(1+10**-U(2,25))                # just above the largest step
    elif c==3: b=-10**-U(0,6)*U(0,1); g=10**U(-3,1)
    elif c==4: b=1; g=10**U(-6,.6)
    elif c==5: b=1-10**-U(0,6); g=10**U(-6,.7)
    elif c==6: b=U(-3,3); g=U(-5,8)
    else: b=mpf(0); g=1/mu*U(0,3)
    if in9(mu,b,g): continue
    nA+=1
    st=[[mpf(1),mpf(1),1+b-g*l] for l in (mu,16*mu,mpf(1))]; f=mu**2; big=0; T=random.choice([300,1500,4000])
    for t in range(T):
        m=max(max(abs(s[0]),abs(s[1])) for s in st); low=min(low,m/f); assert m>=f,(mu,b,g,t,m/f)
        for s in st: s[0],s[1]=s[1],s[2]*s[1]-b*s[0]
        f*=1-10*mu
        if m>10**30: break
print("A: %d settings outside region9 ok; smallest max/bound = %.3e"%(nA,low))
mp.dps=110
def pickK(G):
    for lo,K in ((2.41,4),(1.38,6),(0.876,8),(0.602,10),(0.4375,12)):
        if G>=lo: return K
    K=13
    while 1-cos(2*pi/K)>=G/4: K+=1
    return K
for trial in range(3):
    mu=mpf(1)/1000 if trial<2 else 10**-U(3,3.7); r9=1-9*mu; c=random.randrange(4)
    b=r9*r9 if c==0 else 1-10**-U(1.0,float(-mp.log10(1-r9*r9))); g=2*(1+b) if c==1 else exp(U(log((1+b-r9-b/r9)/mu),log(2*(1+b))))
    if c==2: g=(1+b-r9-b/r9)/mu
    assert in9(mu,b,g) or c in(0,1,2)
    G=g*(1-mu); K=pickK(G); r=1-8*mu; w=r*exp(mpc(0,1)*2*pi/K); z=G/(1+b-g*mu-w-b/w); u=z.real-1
    h=(z*w-z*w*w-g*mu*z*w)/G; Lam=mu**-4; k=mu+(1-mu)*mu
    T=4000 if mu==mpf(1)/1000 else 6000
    eta=[Lam,Lam]
    for t in range(2,T+2): eta.append((1+b-g*k)*eta[-1]-b*eta[-2])
    wp=[mpc(1)]
    for t in range(T+2): wp.append(wp[-1]*w)
    Y=lambda t:(z*(wp[t] if t else w),eta[t]); Gr=lambda t:(h if t==1 else wp[t],mu*eta[t])
    A=lambda t:(0 if t==1 else u/2*abs(wp[t])**2)+mu*(1-mu)*eta[t]**2/2
    ip=lambda p,q:(p[0].conjugate()*q[0]).real+p[1]*q[1]; sub=lambda p,q:(p[0]-q[0],p[1]-q[1])
    ts=sorted(set(list(range(1,40))+[random.randrange(1,T) for _ in range(60)]+[T]))
    P=[]
    for t in ts:
        y,q=Y(t),Gr(t); P.append((y,(mu*y[0]+(1-mu)*q[0],mu*y[1]+(1-mu)*q[1]),mu*ip(y,y)/2+(1-mu)*(ip(y,q)-ip(q,q)/2-A(t)),t))
    zero=(mpc(0),mpf(0)); P.append((zero,zero,mpf(0),0)); mn=mpf(9)**99
    for xi,gi,fi,ti in P:
        for xj,gj,fj,tj in P:
            if ti!=tj:
                dx=sub(xi,xj); dg=sub(gi,gj)
                s=fi-fj-ip(gj,dx)-(ip(dg,dg)+mu*ip(dx,dx)-2*mu*ip(dg,dx))/(2*(1-mu)); sc=ip(dg,dg)
                assert s>0,("interpolation",ti,tj,s); mn=min(mn,s/sc)
    bb=b+random.choice([-1,1])*mu**14; gg=g+random.choice([-1,1])*mu**14
    if not in9(mu,bb,gg): bb=b-mu**14; gg=g-0*mu
    x0=x1=Y(0); n0=sqrt(ip(x0,x0)); r0=mu**5; mt=0; ml=mpf(9)**99
    for t in range(1,T+1):
        d=sub(x1,Y(t)); e=sqrt(ip(d,d))/(r0*r**t); mt=max(mt,e); assert e<=1,("tube",t,e)
        ml=min(ml,sqrt(ip(x1,x1))/n0/(mu**7*r**t)); assert ml>=1
        q=Gr(t); nx=tuple(x1[i]+bb*(x1[i]-x0[i])-gg*(mu*x1[i]+(1-mu)*q[i]) for i in(0,1)); x0,x1=x1,nx
    print("B: kappa=%.0f 1-beta=%.2e gamma=%.3e K=%d: %d interpolation inequalities hold (smallest slack/|dg|^2 %.1e); tube use %.1e; smallest |x_t|/bound %.1e"%(1/mu,1-b,g,K,len(P)*(len(P)-1),mn,mt,ml))
