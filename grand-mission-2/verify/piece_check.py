# Finite-time theorem, one spiral piece: build it exactly as in PROOFS.md in 60-digit arithmetic and check
#  (i) all pair conditions with tubes, (ii) that heavy ball run with the TRUE gradient (proximal map of the max function,
#  located by its optimality condition) at a perturbed setting stays in the tubes and grows.
import random, sys
from mpmath import mp, mpf, mpc, exp, pi, cos, log, sqrt, floor
mp.dps=60; random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def piece(mu,b,g,H):
    gp=g*(1-mu); K=4
    while 1-cos(2*pi/K)>=mpf('0.32')*gp: K+=1
    w=exp(mpc(0,1)*2*pi/K); r=1+g/32
    z=gp/(1+b-g*mu-r*w-b/(r*w)); u=z.real-1; n=z-1
    c=mu; k=mu+(1-mu)*c; Lam=10/(g*mu)**2; r0=g/200
    y1=z*r*w; y2=y1*r*w; h=(y1-y2-g*mu*y1)/gp
    eta=[Lam,Lam]
    for t in range(2,H+2): eta.append((1+b-g*k)*eta[-1]-b*eta[-2])
    Y=[None]+[(z*r**t*w**t,eta[t]) for t in range(1,H+1)]
    G=[None]+[((h if t==1 else r**t*w**t),c*eta[t]) for t in range(1,H+1)]
    A=[None]+[(0 if t==1 else u/2*r**(2*t))+c*(1-c)*eta[t]**2/2 for t in range(1,H+1)]
    R=[None]+[r0*r**t for t in range(1,H+1)]
    return K,z,r,Y,G,A,R,y1,Lam
ip=lambda p,q:(p[0].conjugate()*q[0]).real+p[1]*q[1]
sub=lambda p,q:(p[0]-q[0],p[1]-q[1])
nrm=lambda p:sqrt(ip(p,p))
def terms(w,Y,G,A,R,H):
    return [A[s]+ip(sub(Y[s],G[s]),sub(w,G[s]))+R[s]*nrm(sub(w,G[s])) for s in range(1,H+1)]
for trial in range(6):
    mu=mpf(10)**(-random.uniform(9,12)); g=mpf(10)**random.uniform(-1.0,.6); g=min(g,mpf('3.99'))
    lo=1-g/64; hi=1+min(sqrt(96*g*mu),g/64); b=lo+(hi-lo)*mpf(random.random())
    H=60
    K,z,r,Y,G,A,R,y1,Lam=piece(mu,b,g,H)
    bad=mpf('-inf')
    for s in range(1,H+1):
        zc=A[s]-ip(sub(Y[s],G[s]),G[s])+R[s]*nrm(G[s]); assert zc<=0,("zero",s)
        for t in range(1,H+1):
            if s!=t:
                d=A[s]+ip(sub(Y[s],G[s]),sub(G[t],G[s]))+R[s]*nrm(sub(G[t],G[s]))-A[t]
                bad=max(bad,d/(R[s]**2)); assert d<=0,(trial,s,t,d)
    # perturbed run. gradient at x: the proximal point is G_t iff x-G_t is a subgradient there; checked with the max function
    de=g**5*mu**2/mpf(10)**8; bb=b+de*random.choice([-1,1]); gg=g+de*random.choice([-1,1])
    X=[(y1,Lam),(y1,Lam)]
    for t in range(1,H+1):
        x=X[t]; assert nrm(sub(x,Y[t]))<=R[t],("tube",t,nrm(sub(x,Y[t]))/R[t])
        # optimality of p=G_t for |x-w|^2/2+A(w): test at many random w, and A(G_t)=A_t
        val=max(0,max(terms(G[t],Y,G,A,R,H))); assert abs(val-A[t])<=mpf(10)**-25*(1+abs(A[t]))
        for _ in range(3):
            q=G[random.randint(1,H)]; w=tuple(G[t][i]+(q[i]-G[t][i])*mpf(random.random()) for i in (0,1))
            assert max(0,max(terms(w,Y,G,A,R,H)))+mpf(10)**-20*(1+abs(A[t]))>=A[t]+ip(sub(x,G[t]),sub(w,G[t]))
        gr=tuple(mu*x[i]+(1-mu)*G[t][i] for i in (0,1))
        X.append(tuple(x[i]+bb*(x[i]-X[t-1][i])-gg*gr[i] for i in (0,1)))
    print("mu=%.1e gamma=%.4f beta-1=%.5f K=%d |z|=%.3f ok; |y_H|/|y_1|=%.3e (rho^(H-1)=%.3e)"%(mu,g,b-1,K,abs(z),abs(X[H][0])/abs(y1),r**(H-1)))
