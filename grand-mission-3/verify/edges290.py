"""Corners of the certified cells, and settings a hair outside the special regions; plus an instrumented count of gradient calls."""
import sys; D='../lean/Cert'; sys.argv=[sys.argv[0],D]; from test290 import *
t0=time.time(); R=[]
for f in [f'{D}/Cells.lean']+sorted(glob.glob(f'{D}/T*.lean')): R+=re.findall(r'⟨(\d+), (\d+), (\d+), (\d+)⟩',open(f).read())
R=np.array(R,float)/2**36; rng=np.random.default_rng(5); c=np.array([np.sqrt(eval(re.search(r'about (\d+\.\d+) to (\d+\.\d+)',open(f'{D}/B{j}.lean').read()).expand(r'\1*\2'))) for j in range(n)])
def low(b,g): q,e=total(b,g,290,stop=True,order=np.argsort(abs(np.log(c/max(g,1e-9))))); return q.min(),int(q.argmin())
w=(9,);N=0
while time.time()-t0<40:
    r=R[rng.integers(len(R))]; b=r[rng.integers(2)]; g=1000*r[2+rng.integers(2)]; m,t=low(b,g); N+=1; w=min(w,(m,b,g,t)); assert m>1e-3,(b,g,m,t)
print(len(R),"cells;",N,"random cell corners: smallest gap ratio %.5g at beta %.6f gamma %.6f step %d"%w)
w=(9,);N=0
for _ in range(6000):
    k=rng.integers(5); e=10**rng.uniform(-9,-2)*rng.choice([-1,1]); u=rng.random()
    if k==0: b=e; g=rng.uniform(-1,5)
    elif k==1: b=1+e; g=10**rng.uniform(-3,.7)
    elif k==2: b=1.699+e; g=rng.uniform(0,6)
    elif k==3: b=rng.uniform(0,1.7); g=2+2*b+e
    else: b=rng.uniform(-2,1.7); g=e
    m,t=low(b,g); N+=1; w=min(w,(m,b,g,t)); assert m>1e-3,(b,g,m,t)
print(N,"settings next to beta=0, beta=1, beta=1.699, gamma=2+2beta, gamma=0: smallest gap ratio %.5g at %s"%(w[0],w[1:]))
# gradient calls: one per step for both methods; the whole function at once, start normalised to length 1
nrm=np.sqrt(sum(2*wq/l for wq,l in zip(W,LAM))+sum(w*(X@X) for P,A,X,w in B)); calls=0
def G(xs):
    global calls; calls+=1; o=[l*x for l,x in zip(LAM,xs[:5])]
    for (P,A,X,w),x in zip(B,xs[5:]): s=w**.5; y=x*nrm/s; p=grad(P,A,y,np.zeros(14,np.int64),np.r_[1.,np.zeros(13)],1)[0]; o.append((MU*y+(1-MU)*p)*s/nrm)
    return o
def Fv(xs):
    v=sum(l/2*x*x for l,x in zip(LAM,xs[:5]))
    for (P,A,X,w),x in zip(B,xs[5:]): y=x*nrm/w**.5; v+=(MU/2*(y@y)+(1-MU)*grad(P,A,y,np.zeros(14,np.int64),np.r_[1.,np.zeros(13)],1)[1])*w/nrm**2
    return v
x0=[np.sqrt(2*wq/l)/nrm for wq,l in zip(W,LAM)]+[X*w**.5/nrm for P,A,X,w in B]; print("length of the start: %.12f"%np.sqrt(sum(np.sum(np.square(x)) for x in x0)))
def go(b,g,nest,T):
    global calls; calls=0; F0=Fv(x0); xo=x=x0
    for t in range(1,T+1):
        if nest: y=[u+b*(u-v) for u,v in zip(x,xo)]; d=G(y); z=[u-e for u,e in zip(y,d)]
        else: d=G(x); z=[u+b*(u-v)-g*e for u,v,e in zip(x,xo,d)]
        xo,x=x,z
        if Fv(x)<=F0/1000: return t,calls
    return None,calls
al=MU**.5; print("full function, step count and gradient calls at the first success: Nesterov",go((1-al)/(1+al),1.,True,400),"| heavy ball (0.93103, 0.6311)",go(.93103,.6311,False,400),"| (0.88, 0.738)",go(.88,.738,False,600))
