"""Numerical experiment (not a proof): first hitting times on the COMPLETE tower function (all 2m+1 polygon blocks) for accuracy eps = kappa^-12.
Nesterov with its standard constants, the heavy-ball settings listed in SETTINGS, and a bounded random search for faster heavy-ball settings.
A hit is recorded only when a computed gap is really <= eps F(x0); otherwise the result is None ("no hit within the cap").
usage: first_hit.py settings                      every setting of SETTINGS and Nesterov, complete function and version 0.1 function -> results/settings.json
       first_hit.py search kappa N1 N2 seed [p q]  N1 random and N2 local tries, fixed numbers of tries, so the run is repeatable -> results/search_kappa.json
                                                  p q: extra start (1-beta)=p/kappa, gamma=q/kappa, for scaling up a good setting of a smaller kappa
The smallest hit of a search is an upper bound for the fastest setting on this function and nothing more."""
from tower_full import *
import json, os, platform, scipy, numba
here=os.path.dirname(os.path.abspath(__file__)); POWER=12
# kappa: list of (beta, gamma, cap, note)
SETTINGS={10000:[(.9938876,.09485,30000,"audit"),(.993888,.09485,30000,"as printed in version 0.1; stays on a cycle")],
          30000:[(.998031,.02942,100000,"audit")],100000:[(.99954,.00534,350000,"audit")],300000:[(.999832,.00216,1100000,"audit")]}
def env(): return dict(python=platform.python_version(),numpy=np.__version__,numba=numba.__version__,scipy=scipy.__version__,arithmetic="IEEE double",machine=platform.machine())
def row(S,b,g,T,nes=False):
    lev=S.k**-float(POWER)*S.start; f,mr,cnt=S.path(b,g,T,nes); h=crossing(f,lev)
    return dict(kappa=S.k,method="nesterov" if nes else "heavy ball",beta=b,gamma=g,cap=T,blocks=len(S.K),largest_K=max(S.K),start_gap=S.start,first_hit=h,
      gap_over_level_before=float(f[h-1]/lev) if h else None,gap_over_level_at_hit=float(f[h]/lev) if h is not None else None,gap_over_level_at_cap=float(f[T]/lev),
      largest_relative_residual=mr,programmes_solved=int(cnt))
if __name__=="__main__":
    if sys.argv[1]=="settings":
        out=[]
        for kap,L in SETTINGS.items():
            for Kmax,name in ((None,"complete"),(100,"version 0.1 (corners <= 100)")):
                S=Tower(float(kap),Kmax); mu=S.mu; R=[(row(S,(1-mu**.5)/(1+mu**.5),1.,int(4*kap**.5*POWER*np.log(kap)),True),"standard")]+[(row(S,b,g,T),n) for b,g,T,n in L]
                for r,n in R:
                    r.update(function=name,note=n); out.append(r); print("kappa %-7d %-28s %-10s beta %-20r gamma %-8r blocks %d hit %s   gap/level before %s at hit %s  residual %.1e"%(kap,name,r["method"],r["beta"],r["gamma"],r["blocks"],r["first_hit"],*["%.4f"%r[q] if r[q] else "-" for q in ("gap_over_level_before","gap_over_level_at_hit")],r["largest_relative_residual"]),flush=True)
        json.dump(dict(epsilon="kappa^-%d"%POWER,environment=env(),runs=out),open(os.path.join(here,"results/settings.json"),"w"),indent=1); sys.exit()
    kap=float(sys.argv[2]); N1,N2,seed=map(int,sys.argv[3:6]); S=Tower(kap); lev=kap**-float(POWER)*S.start; rng=np.random.default_rng(seed); tries=[]; best=None; mres=0.
    cap=int(.1*kap*POWER*np.log(kap))
    def attempt(b,g,stage):
        global best,mres
        T=cap if best is None else best["first_hit"]-1; f,mr,_=S.path(b,g,T,below=lev); mres=max(mres,mr); h=None if f is None else crossing(f,lev)
        tries.append(dict(stage=stage,beta=b,gamma=g,searched_up_to=T,first_hit=h))
        if h is not None: best=tries[-1]; return True
        return False
    for b,g,T,n in SETTINGS.get(int(kap),[]): attempt(b,g,"listed")
    if len(sys.argv)>7: attempt(1-float(sys.argv[6])/kap,float(sys.argv[7])/kap,"scaled")
    for i in range(N1):
        a=float(np.exp(rng.uniform(np.log(5*S.mu),-1))); g=float(min(np.exp(rng.uniform(np.log(a),np.log(100*a))),3.99)); attempt(1-a,g,"random")
    s=.1
    for i in range(N2):
        if best is None: break
        b=float(1-(1-best["beta"])*np.exp(s*rng.normal())); g=float(min(best["gamma"]*np.exp(s*rng.normal()),3.99))
        if not attempt(b,g,"local"): s=max(s*.98,1e-5)
        else: s=min(.1,s*1.3)
    full=None if best is None else row(S,best["beta"],best["gamma"],int(best["first_hit"]*1.15))
    json.dump(dict(kappa=kap,epsilon="kappa^-%d"%POWER,seed=seed,random_tries=N1,local_tries=N2,first_cap=cap,environment=env(),best=full,largest_relative_residual=mres,tries=tries),open(os.path.join(here,"results/search_%d.json"%kap),"w"),indent=0)
    print("kappa %g seed %d tries %d: %s"%(kap,seed,len(tries),"no hit found within %d steps"%cap if best is None else "smallest hit found %d at beta=%r gamma=%r, largest residual %.1e"%(best["first_hit"],best["beta"],best["gamma"],mres)))
