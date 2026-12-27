import numpy as np
src=open("verify/visible_eval.py").read().split("for T in (500,1000):")[0]; exec(src)
rng=np.random.default_rng(3); C=np.array([(1-.0472,1.083),(1-.04,.7635),(1-.0435,.91),(1-.0399,.97)]); best=None
for s in (.02,.005,.0015):
    c=np.repeat(C,60,0); S=np.r_[C,np.c_[1-(1-c[:,0])*np.exp(s*rng.normal(size=len(c))),c[:,1]*np.exp(s*rng.normal(size=len(c)))]]
    o=go(S,1000,0); i=np.argsort(o[:,2])[:4]; C=o[i,:2]; print(s,[("%.5f"%(1-o[j,0]),"%.4f"%o[j,1],"%.2e"%o[j,2]) for j in i],flush=True)
