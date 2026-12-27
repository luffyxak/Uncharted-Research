"""Start at rest: checks the interpolation inequalities behind Theorem A' for random settings of R.
Plane part: heavy ball from x_0 = x_1 = 0 with the gradient mu x + (1-mu) w^t forced at step t. Extra coordinate: lam*eta^2/2, eta_0 = eta_1 = Lam.
For all pairs s <= T0, any t: the F(mu,1) interpolation slack must be positive once Lam is large. We print the largest Lam needed."""
import numpy as np, sys
r = np.random.default_rng(int(sys.argv[1])); mu = float(sys.argv[2]); N = int(sys.argv[3])
bad = 0; out = []
for _ in range(N):
    d = np.exp(r.uniform(np.log(35.67*mu), np.log(4/10.9))); b = 1-d; g = np.exp(r.uniform(np.log(8.9*d), np.log(2*(2-d)))); G = g*(1-mu)
    K = 4
    while 1-np.cos(2*np.pi/K) >= .32*G: K += 1
    w = np.exp(2j*np.pi/K); z = G/(1+b-g*mu-w-b*np.conj(w))
    m = ((z.real-1)*np.sin(np.pi/K)-abs(z.imag)*np.cos(np.pi/K))/2
    lam = r.uniform(.2, .8)
    T = 6000; x = np.zeros(T, complex); e = np.ones(T); ver = w**(np.arange(T) % K)
    for t in range(1, T-1):
        x[t+1] = x[t]+b*(x[t]-x[t-1])-g*(mu*x[t]+(1-mu)*ver[t]); e[t+1] = e[t]+b*(e[t]-e[t-1])-g*lam*e[t]
    err = x-z*ver; l = g*mu
    en = (1-l)*abs(err[1:]-err[:-1])**2+l*abs(err[1:])**2
    ok = np.where(en <= .25*l*(m/2)**2)[0]
    if len(ok) == 0: print('orbit not reached in', T, b, g); continue
    T0 = ok[0]+1; X = x[1:]; H = e[1:]; W = ver[1:]
    F = mu*abs(X)**2/2+(1-mu)*((np.conj(W)*X).real-.5); V = mu*X+(1-mu)*W
    need = 0.
    for s in range(T0):
        for (i, j) in ((s, slice(None)), (slice(None), s)):      # f_i - f_j - <V_j, X_i-X_j> - ...
            dX, dV = X[i]-X[j], V[i]-V[j]
            sl = F[i]-F[j]-(np.conj(V[j])*dX).real-(abs(dV)**2+mu*abs(dX)**2-2*mu*(np.conj(dV)*dX).real)/(2*(1-mu))
            aux = (lam-mu)*(1-lam)/(2*(1-mu))*(H[i]-H[j])**2
            mask = np.abs(W[i]-W[j]) > 1e-9
            q = np.where(mask & (sl < 1e-3), (1e-3-sl)/np.maximum(aux, 1e-300), 0)
            need = max(need, q.max())
    # tail: different vertices once on the orbit must be fine without help from the extra coordinate
    A = np.arange(T0, min(T0+K, T-1)); 
    tail = min(F[i]-F[j]-(np.conj(V[j])*(X[i]-X[j])).real-(abs(V[i]-V[j])**2+mu*abs(X[i]-X[j])**2-2*mu*(np.conj(V[i]-V[j])*(X[i]-X[j])).real)/(2*(1-mu)) for i in A for j in A if i != j)
    if not (np.isfinite(need) and tail > 0): bad += 1
    out.append((np.sqrt(need), T0, tail))
o = np.array(out); print('mu', mu, 'settings', len(o), 'failures', bad, '| Lam needed: median %.2g, max %.2g | steps to reach the orbit: median %d, max %d | smallest tail slack %.2g' % (np.median(o[:,0]), o[:,0].max(), np.median(o[:,1]), o[:,1].max(), o[:,2].min()))
