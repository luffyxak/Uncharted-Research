"""Independent numerical check of Theorem A (no Lean, floating point).
Builds ONE function: two quadratics plus polygon functions with fixed starts taken on a grid of settings,
then runs heavy ball on it for many random (beta, gamma) and for a fine search for the best setting."""
import numpy as np
import sys
mu=float(sys.argv[1]) if len(sys.argv)>1 else 1e-3; NG=int(sys.argv[2]) if len(sys.argv)>2 else 14; NT=int(sys.argv[3]) if len(sys.argv)>3 else 100
r=np.random.default_rng(5)
def proj(x,K):
    # nearest point of the regular K-gon with vertices exp(2 pi i j/K); K may be an array. Rotate to one edge.
    th=2*np.pi/K; j=np.floor(np.angle(x)/th); rot=np.exp(1j*(j+.5)*th); y=x/rot
    h=np.sin(np.pi/K); ap=np.cos(np.pi/K)
    return np.where(y.real<=ap,y,ap+1j*np.clip(y.imag,-h,h))*rot
def cond(K,b,g):
    s=1-np.cos(2*np.pi/K); d=1-b; return ((2-d)*s-g*mu)**2+d*d*s*(2-s) < g*(1-mu)*(2*(s-d)-g*mu)
def orbit(K,b,g):
    w=np.exp(2j*np.pi/K); z=g*(1-mu)/(1+b-g*mu-w-b*np.conj(w)); return z,z*w
def region(b,g): return 35.67*mu<=1-b and 8.9*(1-b)<=g<=2*(1+b)
# the ONE function: polygon pieces with starts taken on a grid of settings, for a few admissible polygons each
comp=[]
for d in np.geomspace(35.67*mu,4/10.9,NG):
    for g in np.geomspace(8.9*d,2*(2-d),NG):
        for K in range(4,60):
            if cond(K,1-d,g): comp.append((K,)+orbit(K,1-d,g))
Ks=np.array([c[0] for c in comp],float); A=np.array([c[1] for c in comp]); B=np.array([c[2] for c in comp])
def run(b,g,T):
    """growth rate per step of the iterates of heavy ball (b,g) on the one function"""
    x0,x1=A.copy(),B.copy(); q0,q1=np.zeros(2),np.ones(2); lam=np.array([mu,1.])
    for t in range(T):
        G=mu*x1+(1-mu)*proj(x1,Ks); x0,x1=x1,x1+b*(x1-x0)-g*G; q0,q1=q1,q1+b*(q1-q0)-g*lam*q1
        n=max(abs(x1).max(),abs(q1).max())
        if n>1e12: return n**(1/(t+1))
    return n**(1/T)
if __name__=='__main__':
    T=int(12/np.sqrt(mu)*2+400); pol=(((1-np.sqrt(mu))/(1+np.sqrt(mu)))**2, 4/(1+np.sqrt(mu))**2)
    res=[(run(*pol,T),)+pol]
    for i in range(NT):
        if i%2: d=np.exp(r.uniform(np.log(mu),np.log(1.5))); b,g=1-d,np.exp(r.uniform(np.log(.02),np.log(4)))
        else: d=np.exp(r.uniform(np.log(35.67*mu),np.log(4/10.9))); b,g=1-d,np.exp(r.uniform(np.log(8.9*d),np.log(2*(2-d))))
        res.append((run(b,g,T),b,g))
    res.sort(); w=res[0]
    print('mu',mu,'pieces',len(comp)+2,'steps',T,'settings',len(res),'| smallest rate %.5f at beta %.5f gamma %.4f (in region: %s)'%(w[0],w[1],w[2],region(w[1],w[2])),
      '| theorem: at least %.5f | gradient descent %.5f, Nesterov-type %.5f | Polyak setting %.5f'%(1-18*mu,1-mu,1-np.sqrt(mu),run(*pol,T)))
