# adversary: search for the best heavy-ball setting on the explicit function (random restarts, shrinking neighbourhoods of the current best settings)
import numpy as np, sys
sys.argv=[sys.argv[0]]+sys.argv[1:]; src=open("verify/visible_eval.py").read().split("for T in (500,1000):")[0]; exec(src)
T=int(sys.argv[1]); rng=np.random.default_rng(int(sys.argv[2]))
a=np.exp(rng.uniform(np.log(.02),np.log(.45),30000)); g=np.exp(rng.uniform(np.log(.1),np.log(4.),30000)); o=go(np.c_[1-a,g],T,0); tot=len(o)
for s in (.1,.05,.02,.01,.004,.001):
    b=o[np.argsort(o[:,2])[:12]]; c=np.repeat(b,40,0); S=np.c_[1-(1-c[:,0])*np.exp(s*rng.normal(size=len(c))),c[:,1]*np.exp(s*rng.normal(size=len(c)))]
    o=np.r_[b,go(S,T,0)]; tot+=len(S)
i=o[:,2].argmin(); print("T",T,"seed",sys.argv[2],"settings tried",tot,"best setting 1-beta=%.5f gamma=%.5f error %.2e"%(1-o[i,0],o[i,1],o[i,2]))
