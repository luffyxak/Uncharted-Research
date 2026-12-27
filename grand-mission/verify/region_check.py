"""Theorem A, step 4: random and boundary settings of the region R (constants 35.67, 8.9).
Recomputes the orbit from scratch for the polygon chosen by the proof's window and checks the cone condition
and beta^2 <= 1 - gamma*mu, both directly from the complex amplitude (not from the simplified inequality)."""
import math, cmath, random, sys
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
worst = 1e9; bad = 0; n = 0; outside_bad = 0
def slow_root(l, b, g):
    a = 1+b-g*l; d = cmath.sqrt(a*a-4*b); return max(abs((a+d)/2), abs((a-d)/2))
for i in range(N):
    mu = 10**random.uniform(-7, -3)
    if random.random() < .1: mu = 1e-3
    m = random.random()
    if m < .5: d = 10**random.uniform(math.log10(35.67*mu), math.log10(4/10.9))
    elif m < .7: d = 35.67*mu
    else: d = random.uniform(35.67*mu, 4/10.9)
    lo, hi = 8.9*d, 2*(2-d)
    if lo > hi: continue
    r = random.random()
    g = lo if r < .2 else hi if r < .4 else random.uniform(lo, hi) if r < .7 else math.exp(random.uniform(math.log(lo), math.log(hi)))
    b = 1-d; G = g*(1-mu)
    K = 4
    if 2*math.sin(math.pi/K)**2 >= 0.32*G:
        K = max(4, int(math.pi/math.asin(min(1,math.sqrt(0.16*G))))-2)
        while 2*math.sin(math.pi/K)**2 >= 0.32*G: K += 1
    s = 2*math.sin(math.pi/K)**2
    w = cmath.exp(2j*math.pi/K)
    z = G/(1+b-g*mu-w-b*w.conjugate())
    marg = (z.real-1)*math.sin(math.pi/K)-abs(z.imag)*math.cos(math.pi/K)
    rel = marg/(abs(z)*math.sin(math.pi/K))
    ok = s >= .2048*G and s < .32*G and marg > 0 and b*b <= 1-g*mu
    n += 1; bad += not ok; worst = min(worst, rel)
# settings outside R: the slowest root over the two quadratics must be at least 1-18mu
k = 0
for i in range(N):
    mu = 10**random.uniform(-7, -3)
    b = random.choice([random.uniform(-3, 3), 1-10**random.uniform(math.log10(mu)-1, .5), 1-35.67*mu*random.uniform(.9, 1.1)])
    g = random.choice([random.uniform(-6, 9), 8.9*(1-b)*random.uniform(.9, 1.0), 2*(1+b)*random.uniform(1, 1.1), 10**random.uniform(-6, 1)])
    if 35.67*mu <= 1-b and 8.9*(1-b) <= g <= 2*(1+b): continue
    k += 1
    if max(slow_root(mu, b, g), slow_root(1, b, g)) < 1-18*mu-1e-13: outside_bad += 1
print(f"inside R: {n} settings, failures {bad}, smallest relative margin {worst:.4f}")
print(f"outside R: {k} settings, failures {outside_bad}")
