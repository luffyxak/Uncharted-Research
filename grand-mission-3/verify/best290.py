"""Which heavy-ball setting is fastest on the certified function? random search, then local refinement (numerical experiment)."""
import sys; sys.argv=[sys.argv[0],'../lean/Cert']; from test290 import *
def hit(b,g,T=700):
    q=quads(b,g,T,LAM,W)
    i=np.argmax(q<=THR) if (q<=THR).any() else T+1
    if i>=best[0]+15: return i
    for T2 in (min(T,i+60),T):
        r,_=total(b,g,T2); k=r<=1e-3
        if k.any(): return int(np.argmax(k))
    return T+1
rng=np.random.default_rng(1); best=(400,0,0); t0=time.time(); top=[]
while time.time()-t0<25:
    a=10**rng.uniform(-2.3,-.3); g=a*rng.uniform(4,40); b=1-a
    if g>3.99: continue
    h=hit(b,g); top.append((h,b,g)); best=min(best,(h,b,g))
top.sort(); 
for h,b,g in top[:12]:
    s=.02
    while time.time()-t0<50 and s>1e-4:
        b2=1-(1-b)*np.exp(s*rng.normal()); g2=g*np.exp(s*rng.normal()); h2=hit(b2,g2)
        if h2<h: h,b,g=h2,b2,g2
        else: s*=.93
    best=min(best,(h,b,g))
print("fastest heavy ball found: %d steps at momentum %.5f step %.4f (c=%.2f); samples %d"%(*best,best[2]/(1-best[1]),len(top)))
for h,b,g in sorted(top)[:6]: print("  ",h,round(b,5),round(g,4))
print("plain steps:", [(g,hit(0.,g,5000) if False else int(np.argmax(quads(0.,g,8000,LAM,W)<=THR*1.0))) for g in (1.,1.9)], "standard quadratic tuning:", end=" ")
k=1000**.5; b=((k-1)/(k+1))**2; g=(2/(1+1e-3**.5))**2; r,_=total(b,g,2500); print(round(b,4),round(g,4),"min ratio over 2500 steps %.4f"%r.min())
