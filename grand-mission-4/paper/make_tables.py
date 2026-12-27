"""Writes tab_hits.tex and tab_settings.tex from the measured data in ../tests/results. No number of these tables is typed by hand."""
import json, os, math
here=os.path.dirname(os.path.abspath(__file__)); D=os.path.join(here,"../tests/results/"); g=lambda n:f"${n:,}$".replace(",","\\,")
S=[r for r in json.load(open(D+"settings.json"))["runs"] if r["function"]=="complete"]; rows=[]; sets=[]
def setting(r,src):
    h=r["first_hit"]; f=lambda v:"--" if v is None else "%.4f"%v
    sets.append("%s&%s&%s&%s&%s&%s&%s\\\\"%(g(int(r["kappa"])),repr(r["beta"]),repr(r["gamma"]),src,"no hit$^\\ast$" if h is None else g(h),f(r["gap_over_level_before"]),f(r["gap_over_level_at_hit"])))
for k in (10000,30000,100000,300000):
    n=[r for r in S if r["kappa"]==k and r["method"]=="nesterov"][0]; a=[r for r in S if r["kappa"]==k and r["note"]=="audit"][0]; b=json.load(open(D+"search_%d.json"%k))["best"]
    assert b["blocks"]==n["blocks"]==a["blocks"]==2*math.ceil(math.log2(k))+1 and None not in (n["first_hit"],a["first_hit"],b["first_hit"]); L=12*math.log(k)
    lo=g(math.ceil(k*L/802)) if k>=1e5 else "--"; up=g(math.ceil(k**.5*(L+math.log(2)))) if k>=1e5 else "--"
    rows.append("%s&%d&%s&%s&%s&%.1f&%s&%s\\\\"%(g(k),n["blocks"],g(n["first_hit"]),g(a["first_hit"]),g(b["first_hit"]),b["first_hit"]/n["first_hit"],lo,up))
    for r in S:
        if r["kappa"]==k and r["method"]!="nesterov": setting(r,"audit" if r["note"]=="audit" else "v0.1")
    setting(b,"search")
open(os.path.join(here,"tab_hits.tex"),"w").write("\n".join(rows)+"\n"); open(os.path.join(here,"tab_settings.tex"),"w").write("\n".join(sets)+"\n"); print("\n".join(rows+sets))
