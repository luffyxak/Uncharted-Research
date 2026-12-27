"""Adversarial test of Proposition 4.6 (quadratics) over the whole horizon t+1 <= kappa^2, 60-digit arithmetic.
q_t is computed by powers of the companion matrix, so t may be huge. usage: quad_long.py kappa settings seed"""
import sys,time,random
from mpmath import mp,mpf,log
mp.dps=60
kap=int(float(sys.argv[1])); N=int(sys.argv[2]); random.seed(int(sys.argv[3]))
mu=mpf(1)/kap; m=0
while 2**m<kap: m+=1
lam=[mu,16*mu,mpf(1),mpf(1)/8]+[(1+3*mpf(2)**-j)/8 for j in range(4*m+6)]
def q(b,g,t):                      # q_{-1}=q_0=1
    A=(1+b-g,-b,mpf(1),mpf(0)); R=(mpf(1),mpf(0),mpf(0),mpf(1))
    M=lambda X,Y:(X[0]*Y[0]+X[1]*Y[2],X[0]*Y[1]+X[1]*Y[3],X[2]*Y[0]+X[3]*Y[2],X[2]*Y[1]+X[3]*Y[3])
    while t:
        if t&1: R=M(R,A)
        A=M(A,A); t>>=1
    return R[0]+R[1]
U=random.uniform
def setting():
    k=random.randrange(9)
    if k==0: return 1-mpf(10)**U(-13,0), mpf(10)**U(-9,.7)
    if k==1: return 1-399*mu*(1+mpf(U(-1e-3,1e-3))), mpf(10)**U(-6,.7)
    if k==2: a=mpf(10)**U(-5,-1); return 1-a, 100*a*(1+mpf(U(-1e-3,0)))
    if k==3: return 1+mpf(10)**U(-13,.5), mpf(10)**U(-9,1)
    if k==4: return -mpf(10)**U(-6,1), mpf(10)**U(-9,1)*random.choice((-1,1))
    if k==5: return mpf(1), mpf(10)**U(-12,.7)
    if k==6: b=1+mpf(10)**U(-9,.3); return b, (b-1)**2/(32*mu*(1+b))*(1+mpf(U(-.01,.01)))
    if k==7: return -1-mpf(10)**U(-12,0), -mpf(10)**U(-9,1)
    return mpf(U(-3,3)), mpf(U(-6,6))
n=0; worst=(mpf(10)**9,)
while n<N:
    b,c=setting()
    if b>=0 and 399*mu<=1-b and 100*(1-b)<=c<=4: continue
    t=int(10**U(0,2*float(log(kap,10))))-1 if random.random()<.9 else kap*kap-1
    t=max(0,min(t,kap*kap-1))
    best=mpf(0)
    for l in lam:
        v=q(b,c*l,t)**2
        if v>best: best=v
        if best>=mpf(1)/2: break
    mar=log(best)-2*t*log(1-200*mu)+log(32) if best>0 else mpf(-10)**9
    n+=1
    if mar<worst[0]: worst=(mar,b,c,t)
    if mar<0: print("FAIL",b,c,t); break
print("kappa %g: %d settings outside the block region, t up to %.0e, smallest log margin %.3f at beta=%s gamma=%s t=%d"%(kap,n,kap**2,float(worst[0]),mp.nstr(worst[1],10),mp.nstr(worst[2],8),worst[3]))
