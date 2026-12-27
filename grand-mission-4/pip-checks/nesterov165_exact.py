"""Independent arithmetic check of 165 step bound: use Fraction and exact algebraic sign test over Q(sqrt(10))."""
import fractions, pathlib, ast, re
from fractions import Fraction as F
from decimal import Decimal, localcontext
def add(a,b):return(a[0]+b[0],a[1]+b[1])
def neg(a):return(-a[0],-a[1])
def mul(a,b):return(a[0]*b[0]+10*a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def scalar(c):return (F(c),F(0))
def power(a,n):
    out=scalar(1)
    while n:
        if n&1:out=mul(out,a)
        a=mul(a,a);n//=2
    return out
def positive(a):
    x,y=a
    if y==0:return x>0
    if x>=0 and y>0:return True
    if x<=0 and y<0:return False
    return x*x>10*y*y if x>0 else 10*y*y>x*x
def approx(a):
    with localcontext() as c:
        c.prec=2500
        d=lambda z:Decimal(z.numerator)/Decimal(z.denominator)
        return float(d(a[0])+d(a[1])*Decimal(10).sqrt())
D=pathlib.Path('new/grand-mission-3/lean/Cert')
B=F(0);C=F(0)
for j in range(39):
    data=re.search(r'def b : BData := ⟨(.*?)⟩',(D/f'B{j}.lean').read_text(),re.S)[1]
    pos=data.index('[');a=ast.literal_eval('['+data[:pos].rstrip(', \n')+']')
    P,A,X,_=ast.literal_eval('['+data[pos:]+']');v=a[6]
    p=P[0]; dot=lambda a,b:sum(x*y for x,y in zip(a,b))
    y=[x-y for x,y in zip(X,p)]
    val=dot(y,p)-A[0]
    assert val>=0 and all(dot(y,q)-aq<=val for q,aq in zip(P,A))
    norm=dot(X,X)
    C+=F(norm,1998*v)
    B+=F(norm+999*(2*dot(X,p)-dot(p,p)-2*A[0]),1998*v)
weights=list(map(F,[560,326,3,17,F(21,20)]));curvs=list(map(F,[F(1,1000),F(7,4000),F(1,400),F(16,1000),1]))
beta=(F(1001,999),F(-20,999));rho=(F(1),F(-1,100))
print('all 39 exact launch active-vertex inequalities PASS; nonlinear gap',float(B),'potential norm term',float(C),'total gap',float(B+sum(weights)))
for n in [164,165,180]:
    total=scalar(0)
    for l,w in zip(curvs,weights):
        prev=x=scalar(1)
        for i in range(n):prev,x=x,mul(scalar(1-l),add(x,mul(beta,add(x,neg(prev)))))
        total=add(total,mul(scalar(w),mul(x,x)))
    upper=add(total,mul(power(rho,n),scalar(B+C)))
    target=scalar((B+sum(weights))/1000)
    margin=add(target,neg(upper))
    print(n,'exact quad',approx(total),'combined certified upper',approx(upper),'target',approx(target),'margin',approx(margin),'pass',positive(margin))
    if n==165:assert positive(margin)
