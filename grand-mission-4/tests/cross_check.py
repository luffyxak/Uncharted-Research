"""Runs every setting recorded in results/ (listed settings and the best of each search) and Nesterov with the auditor's long double program and compares first hits.
usage: cross_check.py path/to/full_tower"""
import json,subprocess,sys,os,re
D=os.path.join(os.path.dirname(os.path.abspath(__file__)),"results/"); R=[r for r in json.load(open(D+"settings.json"))["runs"] if r["function"]=="complete"]
R+=[dict(json.load(open(D+"search_%d.json"%k))["best"],note="search") for k in (10000,30000,100000,300000) if os.path.exists(D+"search_%d.json"%k)]; bad=0
for r in R:
    T=int(r["cap"]); o=subprocess.run([sys.argv[1],"%d"%r["kappa"],"%.17g"%r["beta"],"%.17g"%r["gamma"],"1" if r["method"]=="nesterov" else "0",str(T)],capture_output=True,text=True,check=True).stdout
    l=[x for x in o.splitlines() if x.startswith("full function")][0]; m=re.search(r"first hit (\d+)",l); h=int(m[1]) if m else None; u=re.search(r"unresolved (\d+) max relative KKT gap (\S+)",o); same=h==r["first_hit"]; bad+=not same
    print("kappa %-7d %-10s %-28s beta %-19r gamma %-20r python %s long double %s %s; unresolved %s residual %s"%(r["kappa"],r["method"],r["note"][:28],r["beta"],r["gamma"],r["first_hit"],h,"same" if same else "DIFFERENT",u[1],u[2]),flush=True)
print("different:",bad)
