# Constant 8: for every mu<=1/1000 and setting with tau=rho-beta/rho>=0, 8 tau+64 mu<=gamma<=2(1+beta), rho=1-8mu,
# the K chosen in PROOFS.md gives a decaying spiral strictly inside the normal cones. Checked from the complex orbit itself.
import numpy as np, sys
rng=np.random.default_rng(int(sys.argv[1])); 
def pickK(G):
    for lo,K in ((2.41,4),(1.38,6),(0.876,8),(0.602,10),(0.4375,12)):
        if G>=lo: return K
    K=13
    while 1-np.cos(2*np.pi/K)>=G/4: K+=1
    return K
mn=9;n=0
for it in range(300000):
    mu=10**rng.uniform(-8,-3); mu=1e-3 if rng.random()<.2 else mu; r=1-8*mu
    g=np.exp(rng.uniform(np.log(64*mu),np.log(4))); 
    c=rng.integers(4)
    tau=(g-64*mu)/8*(1 if c==0 else 0 if c==1 else rng.random())
    if c==2: tau=(g-64*mu)/8*(1-10**rng.uniform(-9,0))
    m=r-tau; b=m*r
    if g>2*(1+b): continue
    G=g*(1-mu); K=pickK(G); th=2*np.pi/K; w=np.exp(1j*th)
    z=G/(1+b-g*mu-r*w-b/(r*w)); 
    val=(z.real-1)*np.sin(th/2)-abs(z.imag)*np.cos(th/2); val/=np.sin(th/2)*np.sqrt(1-np.cos(th))
    n+=1
    if val<mn: mn=val; wst=(mu,g,tau,K)
print("settings",n,"smallest margin ((Re z-1)-|Im z| cot(pi/K))/sqrt(s) =",mn,"at",wst)
