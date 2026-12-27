"""Compares three solvers for the gradient of a polygon block: the old explicit programme over all corners (K <= 96), the implicit one in
tower_full.py, and the auditor's in full_tower.cpp (all K). Points: random, on the boundaries between the pieces, and where launch planes win.
Checks the dual residual against all corners. usage: validate_oracle.py path/to/full_tower points_per_block"""
from tower_full import *
import subprocess
exe,N=sys.argv[1],int(sys.argv[2]); rng=np.random.default_rng(2027); tot=0; bad=0; w1=w2=w3=wr=0.; launchpts=0; un=0
def points(K,mu,Q,R,n):
    X=[]
    for i in range(n):
        z=rng.integers(7); th=rng.uniform(0,2*np.pi); r=np.exp(rng.uniform(-3,1.5)); s=rng.normal()
        if z==0: X.append((r*np.cos(th),r*np.sin(th),-812*R/(1-mu)*rng.uniform(1,3)))            # late steps: only the polygon
        elif z==1: h=np.pi/K; th=2*h*rng.integers(K)+1e-9*rng.normal(); X.append((r*np.cos(th),r*np.sin(th),-900*R))   # above a corner
        elif z==2: X.append((3*s,3*rng.normal(),-812*R/(1-mu)*(1+.05*rng.normal())))                      # near the second gate
        elif z==3: X.append((3*s,3*rng.normal(),-280*R/(1-mu)*(1+.3*rng.normal())))                       # near the first gate
        elif z==4: X.append((0.,0.,-rng.uniform(0,1200)*R))
        elif z==5: k=rng.integers(2); q=Q[k]; X.append((q[0]*rng.random()+s,q[1]*rng.random(),-rng.uniform(0,900)*R))
        else: j=np.array([rng.dirichlet(np.ones(3))]).ravel(); c=2*np.pi*rng.integers(K)/K; p=j[0]*Q[0]+j[1]*Q[1]; p[0]+=j[2]*np.cos(c); p[1]+=j[2]*np.sin(c); X.append((p[0]+R*s*.1,p[1],p[2]-rng.uniform(270,830)*R))
    return np.array(X)
for mu in (1e-4,1e-5,1/3e5):
    m=int(np.ceil(np.log2(1/mu)))
    for K in [Ks(i) for i in range(2*m+1)]:
        Q,H,R,_=launch(K,mu); X=points(K,mu,Q,R,N)
        o=subprocess.run([exe,"grad"],input="".join("%d %.17g %.17g %.17g %.17g\n"%(K,mu,*x) for x in X),capture_output=True,text=True,check=True).stdout; C=np.array([[float(v) for v in l.split()] for l in o.splitlines()])
        if K<=96: P,A,_,_=block(K,mu)
        for x,c in zip(X,C):
            p,h,na,res=grad(K,Q,x,np.zeros((7,4)),np.zeros(7),0); sc=1+np.abs(p).max(); launchpts+=na>0
            e1=np.abs(p-c[:3]).max()/sc; w1=max(w1,e1,abs(h-c[3])/(1+abs(h))); wr=max(wr,res); un+=c[6]>0; f=e1>1e-6 or res>1e-12
            if K<=96:
                act=np.zeros(10,np.int64); lam=np.zeros(10); act[0]=np.argmax(P@x-A); lam[0]=1.; q,hq,n2,r2=grad_explicit(P,A,x,act,lam,1)
                e2=np.abs(p-q).max()/sc; w2=max(w2,e2,abs(h-hq)/(1+abs(h))); v=P@(x-p)-(A-.5*(P**2).sum(1)); top=h-.5*(p@p); w3=max(w3,(v.max()-top)/(1+np.linalg.norm(p)*np.linalg.norm(x-p)+abs(A).max())); f|=e2>1e-5
            bad+=bool(f); tot+=1
            if f and "-v" in sys.argv: print("K",K,"mu",mu,"x",x,"active",na,"res %.1e"%res,"cpp p",c[:3],"mine",p,"cpp active-set runs",c[5],"unresolved",c[6])
print("points %d (launch planes active at %d), disagreements %d\nlargest relative difference to the C++ solver %.1e, to the explicit programme (K<=96) %.1e\nlargest dual residual: implicit oracle %.1e, against all listed corners %.1e\npoints where the C++ solver itself reports that its stricter stopping rule was not met: %d (blends of the two launch planes; no run in this project visits one)"%(tot,launchpts,bad,w1,w2,wr,w3,un))
sys.exit(bad>0)
