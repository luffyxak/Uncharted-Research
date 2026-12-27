import numpy as np, subprocess, sys
r=np.random.default_rng(77); n=60000
a=np.exp(r.uniform(np.log(1e-3),np.log(2.2),n)); g=np.exp(r.uniform(np.log(1e-3),np.log(4.3),n)); W=np.c_[1-a,g]
a=np.exp(r.uniform(np.log(.03),np.log(.5),n)); g=np.exp(r.uniform(np.log(.1),np.log(4.),n)); R=np.c_[1-a,g]
pol=[((1-1/np.sqrt(1000))**2/(1+1/np.sqrt(1000))**2,4/(1+1/np.sqrt(1000))**2),((1-1/np.sqrt(1000))/(1+1/np.sqrt(1000)),1.),(1-1/np.sqrt(1000),1.),((1-1/np.sqrt(1000))**2,1.),(0.9,1.),(.95,1.),(.99,1.),(0,1.),(0,1.998)]
def go(S,T,m):
    ps=[]
    for p in np.array_split(S,4):
        q=subprocess.Popen(["/tmp/visible","results/visible_pieces.txt",str(T),str(m)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True); ps.append((q,"".join("%.17g %.17g\n"%tuple(x) for x in p)))
    import threading; o=[None]*4
    def f(i): o[i]=ps[i][0].communicate(ps[i][1])[0]
    t=[threading.Thread(target=f,args=(i,)) for i in range(4)]; [x.start() for x in t]; [x.join() for x in t]
    return np.array([[float(z) for z in l.split()] for l in "".join(o).split("\n")[:-1]])
for T in (500,1000):
    print("T",T,"Nesterov error",subprocess.run(["/tmp/visible","results/visible_pieces.txt",str(T),"2"],capture_output=True,text=True).stdout.strip())
    for nm,S in (("whole range",W),("fast region",R)):
        o=go(S,T,0); e=o[:,2]; i=np.argsort(e)[:4]; print("  ",nm,len(S),"settings; share with error<1e-4: %.4f <1e-8: %.5f; smallest:"%((e<1e-4).mean(),(e<1e-8).mean()),[("%.4f"%(1-o[j,0]),"%.3f"%o[j,1],"%.1e"%e[j]) for j in i],flush=True)
    print("   textbook settings (beta,gamma,error, all pieces summed):",[("%.4f"%x[0],"%.3f"%x[1],"%.1e"%x[2]) for x in go(np.array(pol),T,1)])
