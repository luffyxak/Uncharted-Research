from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import subprocess,json,re
base=Path('new/grand-mission-4/tests/results')
runs=[r for r in json.loads((base/'settings.json').read_text())['runs'] if r['function']=='complete']
trunc={(r['kappa'],r['method'],r['note']):r['first_hit'] for r in json.loads((base/'settings.json').read_text())['runs'] if r['function']!='complete'}
for k in (10000,30000,100000,300000):
 r=json.loads((base/f'search_{k}.json').read_text())['best'];r['note']='search';runs.append(r)
def check(r):
 k=int(r['kappa']);name=f'{k}-{r["method"]}-{r["note"].split()[0]}'.replace(' ','_')
 args=['./independent-full-tower',str(k),repr(r['beta']),repr(r['gamma']),str(int(r['method']=='nesterov')),str(r['cap'])]
 o=subprocess.check_output(args,text=True)
 (Path('audit-logs')/(name+'.log')).write_text(o)
 m=re.search(r'full first hit (-?\d+) truncated first hit (-?\d+)',o)
 f,t=(int(a) if int(a)>=0 else None for a in m.groups());res=re.search(r'unresolved (\d+) max relative KKT gap (\S+)',o)
 expected=r['first_hit']; et=trunc.get((r['kappa'],r['method'],r['note']))
 ok=f==expected and (r['note']=='search' or t==et) and res[1]=='0'; print(f"{name}: full {f} / expected {expected}, truncated {t} / expected {et}, unresolved {res[1]}, max residual {res[2]}: {'PASS' if ok else 'FAIL'}",flush=True)
 return ok
with ThreadPoolExecutor(max_workers=3) as e: rs=list(e.map(check,runs))
print("TOTAL",sum(rs),"/",len(rs));assert all(rs)
