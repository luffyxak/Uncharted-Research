"""Independent rational certificate audit: convert residuals to matrices, check all principal minors."""
import sympy as s
from itertools import combinations
R=s.Rational
x,y,p,q,h0,h1=s.symbols('x y p q h0 h1')
mu=R(1,1000); b=R(1753,2000); g=R(99,125); rho=R(4933,5000)
c=R(22173286649,20000000000); C=R(616607082827,500000000000); Q=1/(2*(1-mu))
def P(x,y,p):
    return R(629142727957,10**12)*x*x-R(620235357377,500000000000)*x*y-R(277542568693,500000000000)*x*p+R(122388615887,200000000000)*y*y+R(275689662411,500000000000)*y*p+R(66045650239,10**12)*p*p
def psd(name,poly,args):
    poly=s.expand(poly);assert not poly.has(h0,h1)
    M=s.hessian(poly,args)/2
    assert s.expand(poly-(s.Matrix([args])*M*s.Matrix(args))[0])==0
    D=[M.extract(k,k).det() for r in range(1,len(args)+1) for k in combinations(range(len(args)),r)]
    assert all(v>=0 for v in D)
    print(name, len(D), 'exact principal minors; smallest',float(min(D)))
slacks=[h0-Q*p*p, x*p-h0-Q*p*p]
psd('objective <= potential',(c-1)*h0+P(x,y,p)-mu*x*x/2-sum(m*a for m,a in zip([R(56217782063,500000000000),R(942807919,250000000000)],slacks)),[x,y,p])
psd('initial potential <= C*objective',C*(h0+mu*x*x/2)-(c*h0+P(x,x,p))-sum(m*a for m,a in zip([R(32064668039,250000000000),R(463604869,125000000000)],slacks)),[x,p])
z=(1+b-g*mu)*x-b*y-g*p
slacks=[x*p-h0-Q*p*p,h0-Q*p*p,z*q-h1-Q*q*q,h1-Q*q*q,h0-h1-(x-z)*q-Q*(p-q)**2,h1-h0-(z-x)*p-Q*(p-q)**2]
lam=[R(744550766183,10**14),R(76847,500000000000),R(7410905627,10**12),R(7877,50000000000),R(1101254022367,10**12),R(109501,250000000000)]
assert min(lam)>=0
psd('next potential <= rho*current',rho*(c*h0+P(x,y,p))-(c*h1+P(z,x,q))-sum(m*a for m,a in zip(lam,slacks)),[x,y,p,q])
assert C*rho**528 <=R(1,1000)<C*rho**527
print('528 exact bound',float(C*rho**528),'527',float(C*rho**527),'PASS')
