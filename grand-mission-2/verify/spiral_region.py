# Margins of the growing spiral over the whole resonant region.
import numpy as np
rng=np.random.default_rng(1)
mn=dict(margin=9,u=9,s4=9,re=9); mx=dict(u=0,z=0,h=0)
for it in range(400000):
    mu=10**rng.uniform(-9,-3); 
    g=min(4.0,10**rng.uniform(-6,.61)); side=rng.integers(3)
    b=1+ (rng.uniform(-1,1) if side else rng.choice([-1,1]))*g/64
    if g>2*(1+b) or g<5120*mu: continue
    gp=g*(1-mu)
    K=4
    while 1-np.cos(2*np.pi/K)>.3*gp: K+=1
    s=1-np.cos(2*np.pi/K); assert s>=.2*gp-1e-15,(gp,K,s)
    th=2*np.pi/K; r=1+g/32; w=np.exp(1j*th)
    D=1+b-g*mu-r*w-b/(r*w); z=gp/D; u=z.real-1; y=abs(z.imag)
    m0=1-y/(u*np.tan(th/2))
    h=abs((z*r*w-z*r*r*w*w-g*mu*z*r*w)/gp)*np.sqrt(g)
    mn['margin']=min(mn['margin'],m0); mn['u']=min(mn['u'],u); mx['u']=max(mx['u'],u); mx['z']=max(mx['z'],abs(z)); mx['h']=max(mx['h'],h)
print("min of 1-|y|/(u tan(pi/K)) =",mn['margin']," u in",mn['u'],mx['u']," max|z|",mx['z']," max sqrt(gamma)|h| ",mx['h'])
