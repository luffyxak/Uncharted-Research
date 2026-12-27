"""Independent look at fast heavy-ball settings on the Mission III function (numerical experiment, floats; it proves no optimum).
Smallest first hit found: step 298 with momentum 0.972008, step 0.227292; Mission III's report said about 312."""
import sys,os; here=os.path.dirname(os.path.abspath(__file__)); V=os.path.join(here,'../../grand-mission-3/verify'); sys.path.insert(0,V); os.chdir(V)
sys.argv=[sys.argv[0],'../lean/Cert']; from test290 import *
def hit(b,g,T=700):
    r,_=total(b,g,T); k=np.asarray(r)<=1e-3
    return int(np.argmax(k)) if k.any() else np.inf   # inf = no hit within T steps
print("0.972008/0.227292 ->",hit(.972008,.227292)," 0.931/0.631 ->",hit(.931,.631))
rng=np.random.default_rng(4); best=(hit(.972008,.227292),.972008,.227292)
for z in range(4):
    h,b,g=best; s=.02
    for i in range(250):
        b2=1-(1-b)*np.exp(s*rng.normal()); g2=g*np.exp(s*rng.normal()); h2=hit(b2,g2)
        if h2<h: h,b,g=h2,b2,g2
        else: s*=.98
    best=min(best,(h,b,g))
print("after local search:",best)
r,_=total(best[1],best[2],320); print("ratio around the hit:",[float("%.5g"%v) for v in np.asarray(r)[best[0]-3:best[0]+2]])
