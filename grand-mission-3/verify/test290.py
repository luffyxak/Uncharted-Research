"""Independent adversarial test of the certified function (it reads the numbers from the Lean files and runs the true dynamics,
solving the small quadratic programme behind every gradient). A finite sample proves nothing; it only tries to catch a mistake."""
import re, sys, time, glob, numpy as np, numba as nb
D=sys.argv[1] if len(sys.argv)>1 else '../lean/Cert'; MU=1e-3; W=np.array([560,326,3,17,1.05]); LAM=np.array([1,1.75,2.5,16,1000])*MU
def block(j):
    s=open(f'{D}/B{j}.lean').read(); s=s[s.index('def b : BData'):]; s=s[s.index('⟨')+1:s.index('⟩')]; h,rest=s.split('[',1); num=[int(x) for x in h.replace('\n',' ').split(',') if x.strip()]
    cb,V=num[1],num[6]; L=eval('[['+rest+']'); P=np.array(L[0],float)/2**cb; A=np.array(L[1],float)/4**cb; X=np.array(L[2],float)/2**cb; return P,A,X,1000/999*4**cb/V
@nb.njit(cache=True)
def grad(P,A,x,act,lam,na):
    """maximise <p,x>-A-|p|^2/2 over p=sum lam_i P_i, lam>=0, sum lam=1 (last row of P is the zero point). returns p, value, #atoms, KKT residual"""
    N,d=P.shape; y=P@x
    for it in range(300):
        n=na; K=np.zeros((n+1,n+1)); r=np.zeros(n+1)
        for i in range(n):
            for k in range(n): K[i,k]=P[act[i]]@P[act[k]]
            K[i,n]=1.;K[n,i]=1.;r[i]=y[act[i]]-A[act[i]];K[i,i]+=1e-14
        r[n]=1.; s=np.linalg.solve(K,r); im=-1;al=1.
        for i in range(n):
            if s[i]<-1e-13:
                q=lam[i]/(lam[i]-s[i])
                if q<al or im<0: al=min(al,q);im=i
        if im>=0:
            for i in range(n): lam[i]+=al*(s[i]-lam[i])
            for i in range(im,n-1): act[i]=act[i+1];lam[i]=lam[i+1]
            na-=1; continue
        for i in range(n): lam[i]=s[i]
        p=np.zeros(d);av=0.
        for i in range(n): p+=lam[i]*P[act[i]];av+=lam[i]*A[act[i]]
        ob=y-A-P@p; top=p@x-av-p@p; j=ob.argmax(); res=ob[j]-top
        if res<1e-10: return p,p@x-av-.5*(p@p),na,res
        act[na]=j;lam[na]=0.;na+=1
    return p,p@x-av-.5*(p@p),-1,res
@nb.njit(cache=True)
def runb(P,A,x0,b,g,T,nest):
    """values of the block along heavy ball (b,g) or Nesterov (nest)"""
    x=x0.copy();xo=x0.copy();act=np.zeros(14,np.int64);lam=np.zeros(14);act[0]=0;lam[0]=1.;na=1;out=np.zeros(T+1);mr=0.
    for t in range(T+1):
        p,h,na,res=grad(P,A,x,act,lam,na); mr=max(mr,res)
        if na<0: out[t:]=np.nan; return out,mr
        out[t]=MU/2*(x@x)+(1-MU)*h
        if out[t]>1e8: out[t:]=1e8; return out,mr
        if nest:
            y=x+b*(x-xo) if t>0 else x.copy(); p2,h2,n2,r2=grad(P,A,y,act.copy(),lam.copy(),na); xn=y-(MU*y+(1-MU)*p2)
        else: xn=x+b*(x-xo)-g*(MU*x+(1-MU)*p)
        xo=x;x=xn
    return out,mr
@nb.njit(cache=True)
def quads(b,g,T,L,W):
    out=np.zeros(T+1)
    for i in range(len(L)):
        q0=1.;q1=1.
        for t in range(T+1):
            out[t]+=W[i]*min(q1*q1,1e20); q0,q1=q1,(1+b-g*L[i])*q1-b*q0
            if abs(q1)>1e10: q1=1e10;q0=1e10*np.sign(q0)
    return out
B=[]; n=len(glob.glob(f'{D}/B*.lean'))-1 if glob.glob(f'{D}/Blocks.lean') else len(glob.glob(f'{D}/B*.lean'))
for j in range(n):
    P,A,X,w=block(j); P=np.vstack([P,np.zeros(P.shape[1])]);A=np.r_[A,0.]; B.append((P,A,X,w))
S0=np.array([w*runb(P,A,X,0.,0.,0,False)[0][0] for P,A,X,w in B]); FA=W.sum()+S0.sum(); THR=FA/1000
def total(b,g,T,nest=False,stop=False,order=None):
    if nest:
        q=np.zeros(T+1)
        for w,l in zip(W,LAM):
            xo=x=1.
            for t in range(T+1): q[t]+=w*x*x; y=x+b*(x-xo); xo,x=x,y*(1-l)
    else: q=quads(b,g,T,LAM,W)
    mr=0.
    for j in (order if order is not None else range(n)):
        if stop and (q>THR).all(): break
        P,A,X,w=B[j]; r,e=runb(P,A,X,b,g,T,nest); q=q+w*r; mr=max(mr,e)
    return q/FA,mr
if __name__=="__main__":
    t0=time.time(); print(n,"blocks; start value",FA,"thousandths; share of blocks",S0.sum())
    al=np.sqrt(MU); q,e=total((1-al)/(1+al),1.,240,True); hit=np.argmax(q<=1e-3); print("Nesterov: first step at 0.1%% of the gap: %d; at 180: %.3g; QP residual %.1e"%(hit,q[180],e))
    mode=sys.argv[2] if len(sys.argv)>2 else 'all'; rng=np.random.default_rng(int(sys.argv[3]) if len(sys.argv)>3 else 0); lim=float(sys.argv[4]) if len(sys.argv)>4 else 40
    c=np.array([np.sqrt(eval(re.search(r'about (\d+\.\d+) to (\d+\.\d+)',open(f'{D}/B{j}.lean').read()).expand(r'\1*\2'))) for j in range(n)])
    worst=[];N=0;Nq=0;bad=0
    while time.time()-t0<lim:
        u=rng.random()
        if u<.15: b=rng.uniform(-3,0); g=rng.uniform(-4,5)
        elif u<.3: b=1+10**rng.uniform(-4,.5); g=10**rng.uniform(-3,1)
        elif u<.4: b=rng.uniform(0,1.5); g=rng.uniform(-1,6)
        else: a=10**rng.uniform(-3.5,0); b=1-a; g=10**rng.uniform(-2.5,np.log10(4.2))
        N+=1; q0=quads(b,g,290,LAM,W)
        if (q0>THR).all(): Nq+=1; continue
        q,e=total(b,g,290,stop=True,order=np.argsort(abs(np.log(c/max(g,1e-9))))); m=q.min(); worst.append((m,b,g,int(q.argmin())))
        if not m>1e-3: bad+=1; print("REACHED EARLY",b,g,m,q.argmin())
    worst.sort(); print("random settings",N,"decided by the quadratics",Nq,"with blocks",N-Nq,"violations",bad); print("smallest gap ratio within 290 steps:",[(float('%.4g'%m),round(b,5),round(g,4),t) for m,b,g,t in worst[:5]])
