"""Exact check (integers and rationals) of the 165-step bound for Nesterov's method on the Mission III function.
Quadratics: exact recursion in Z[sqrt 10]; blocks: (1-sqrt mu)^t (gap + mu/2 |x0|^2) with gap and |x0|^2 from the certificate data."""
from fractions import Fraction as Q
import re, ast, os
from math import isqrt
L=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../grand-mission-3/lean/Cert/')
W=Q(0);N=Q(0)
for j in range(39):
    t=open(L+f'B{j}.lean').read()
    m=re.search(r'def b : BData := ⟨(.*?)⟩\n',t,re.S)
    D,cb,S,t0,m_,HF,V,Wj,ln,P,A,X0,qe=ast.literal_eval('('+m.group(1)+')')
    W+=Q(1000,999)*Q(Wj,V); N+=Q(1000,999)*Q(sum(v*v for v in X0),2000*V)
print('blocks: sum of gaps',float(W),' sum of mu/2|x0|^2',float(N))
G=10**60; s10=isqrt(10*G*G); lo,hi=Q(s10,G),Q(s10+1,G)      # sqrt(10)
wt=[Q(560),Q(326),Q(3),Q(17),Q(21,20)]; lam=[Q(1,1000),Q(7,4000),Q(5,2000),Q(16,1000),Q(1)]
def quad(T):
    tot=Q(0); each=[]
    for w,l in zip(wt,lam):
        be=(Q(1001,999),Q(-20,999)); mul=lambda x,y:(x[0]*y[0]+10*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
        x0=(Q(1),Q(0)); x1=(1-l,Q(0))
        for _ in range(T-1):
            y=tuple(a+b for a,b in zip(x1,mul(be,tuple(a-b for a,b in zip(x1,x0))))); x0,x1=x1,tuple((1-l)*v for v in y)
        c=[x1[0]+x1[1]*lo,x1[0]+x1[1]*hi]; m=max(abs(v) for v in c); each.append(w*m*m); tot+=w*m*m
    return tot,each
for T in (155,160,164,165):
    q,e=quad(T); p=(1-lo/100)**T; F0=Q(907)+Q(1,20)+W
    up=q+p*(W+N); print(T,'quadratics',float(q),[float(v) for v in e],'blocks',float(p*(W+N)),'bound',float(up),'target',float(F0/1000),up<=F0/1000, 'margin with gap bound only:',float((Q(907)+Q(1,20))/1000-q-(p-Q(1,1000))*W-p*N))
