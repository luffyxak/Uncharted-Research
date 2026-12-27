"""Draws the figures of the paper from the code in ../tests and ../../grand-mission-3/verify.  usage: figures.py [1|2|3|4]"""
import sys, os, numpy as np, matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
here=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(here,"../tests"))
BL,OR,AQ,INK,MUT,GRID="#257de0","#f47230","#00b894","#191919","#666666","#e4e4e4"
plt.rcParams.update({"font.family":"STIXGeneral","mathtext.fontset":"stix","font.size":9,"axes.labelsize":9,"xtick.labelsize":8.5,"ytick.labelsize":8.5,"axes.edgecolor":MUT,"axes.labelcolor":INK,"xtick.color":MUT,"ytick.color":MUT,"axes.spines.top":False,"axes.spines.right":False,"axes.linewidth":.7,"pdf.fonttype":42})
def save(f,n): f.savefig(os.path.join(here,"fig",n)); plt.close(f)   # drawn at the printed size, so all lettering matches the text
def frame(w,h,l,r,b,t,**k):   # page size and margins in inches
    f=plt.figure(figsize=(w,h)); return f,f.add_axes([l/w,b/h,(w-l-r)/w,(h-b-t)/h],**k)
def path(K,S,a,mu,T):
    w=np.exp(2j*np.pi/K); R=1/(4*np.sin(np.pi/K)**2); g=S/((1-mu)*R); H=200*R*R/mu; x=xo=0j; Y=Yo=H; X=[x]; Z=[Y/H]
    for t in range(T):
        if t==0: p,q=-R*w,20*R
        elif t==1: p,q=R*(2-w)*w,10*R
        else: p,q=w**(t%K),0
        x,xo=x+(1-a)*(x-xo)-g*(mu*x+(1-mu)*p),x; Y,Yo=Y+(1-a)*(Y-Yo)-g*(mu*Y+(1-mu)*q),Y; X.append(x); Z.append(Y/H)
    return np.array(X),np.array(Z)
def fig1():
    K=8; W,H=6.1,2.72; f=plt.figure(figsize=(W,H)); ax=[f.add_axes([x/W,.45/H,w/W,2.0/H]) for x,w in ((.45,2.0),(3.72,2.28))]; A=ax[0]
    v=np.exp(2j*np.pi*np.arange(K+1)/K); A.fill(v.real,v.imag,color="#f0f0f0",ec=MUT,lw=1,zorder=1); A.text(.05,-.45,"corners",ha="center",va="center",color=MUT,fontsize=8.5)
    for S,c,m in ((1.5,BL,"o"),(2.2,OR,"s"),(3.0,AQ,"^")):
        X,Z=path(K,S,4e-3,1e-6,400); A.plot(X[:26].real,X[:26].imag,color=c,lw=1.1,marker=m,ms=3.6,mec="white",mew=.4,label=r"$S=%.1f$"%S,zorder=3)
        R=1/(4*np.sin(np.pi/K)**2); ax[1].plot(np.arange(6),(1-Z[:6])*200*R/1e-6,color=c,lw=1.6,marker=m,ms=4,mec="white",mew=.4)
    A.plot(0,0,"o",color=INK,ms=5,zorder=5); A.annotate("start",(0,0),(-.8,.2),fontsize=8.5,color=INK); A.set_aspect("equal"); A.set_xlim(-3.4,3.4); A.set_ylim(-3.4,3.4); A.set_xticks([-3,0,3]); A.set_yticks([-3,0,3])
    A.legend(frameon=False,fontsize=9,loc="center left",bbox_to_anchor=(1.03,.5),handlelength=1.5,borderpad=0,labelspacing=.45); A.set_title("(a) plane part of the iterates",fontsize=9.5,color=INK)
    ax[1].set_title("(b) height lost, in units of $R$",fontsize=9.5,color=INK); ax[1].set_xlabel("step $t$"); ax[1].set_ylim(-60,2600)
    for y,l in ((280,"280"),(812,"812")): ax[1].axhline(y,color=INK,lw=.8,ls=":"); ax[1].text(5.2,y+25,l,fontsize=8.5,color=INK,ha="right")
    ax[1].text(3.17,1130,"step 0: below 280\nstep 1: 280 to 812\nlater: above 812",fontsize=8.5,color=INK)
    save(f,"lock.pdf")
def fig2():
    kap=1e6; mu=1/kap; f,ax=frame(4.9,2.85,.5,.08,.42,.08); lg=np.linspace(-6,np.log10(8),700); 
    ax.set_xlim(-5,.75); ax.set_ylim(-5.4,0); x=np.linspace(-5.0,np.log10(4),500)
    y1=np.log10(399*mu); ax.fill_between(x,np.maximum(x-2,y1),0,color="#dfeaf9",lw=0); ax.fill_between(x,-5.4,np.minimum(y1,0),color="#fde8dc",lw=0)
    ax.fill_between([np.log10(4),.75],-5.4,0,color="#ececec",lw=0)
    from tower_full import Ks
    for i in range(0,13):
        K=Ks(i); R=1/(4*np.sin(np.pi/K)**2); lo,hi=[np.log10(s/R/(1-mu)) for s in (1.4,3.15)]
        xs=np.linspace(max(lo,np.log10(39900*mu)),min(hi,np.log10(4)),30)
        if xs[0]<xs[-1]:
            ax.fill_between(xs,y1,xs-2,color=AQ,alpha=.28,lw=0); ax.plot([xs[0]]*2,[y1,xs[0]-2],color="#00806a",lw=.5)
    ax.plot(x,np.maximum(x-2,y1),color=MUT,lw=.8); ax.axhline(y1,xmax=(np.log10(4)+5)/5.75,color=MUT,lw=.8)
    ax.text(-3.2,-1.1,"much friction for the step:\nthe flattest direction (curvature $\\mu$) decays slowly",ha="center",va="center",fontsize=9,color=INK)
    ax.text(-2.6,-4.4,"almost no friction:\noscillation decays slowly, a ladder of curvatures\nkeeps one coordinate away from zero",ha="center",va="center",fontsize=9,color=INK)
    ax.annotate("polygon blocks:\none $K$ per strip",(-.35,-2.75),(-3.6,-2.65),fontsize=9,color=INK,va="center",ha="center",arrowprops=dict(arrowstyle="-",color=MUT,lw=.7))
    ax.text(.68,-2.7,"diverges",rotation=90,ha="center",va="center",fontsize=9,color=INK)
    ax.set_xlabel(r"$\log_{10}\gamma$ (step size)"); ax.set_ylabel(r"$\log_{10}(1-\beta)$ (friction)"); save(f,"plane.pdf")
def fig3():
    import json, math
    D=os.path.join(here,"../tests/results/"); S=[r for r in json.load(open(D+"settings.json"))["runs"] if r["function"]=="complete"]; ks=[1e4,3e4,1e5,3e5]
    N=[next(r["first_hit"] for r in S if r["kappa"]==k and r["method"]=="nesterov") for k in ks]; A=[next(r["first_hit"] for r in S if r["kappa"]==k and r["note"]=="audit") for k in ks]
    B=[json.load(open(D+"search_%d.json"%k))["best"]["first_hit"] for k in ks]; assert None not in N+A+B
    f,ax=frame(2.95,2.4,.63,.06,.42,.08); k=np.array(ks); L=12*np.log(k); kk=np.geomspace(k[0],k[-1],50); LL=12*np.log(kk)
    ax.loglog(kk,B[0]*kk*LL/(k[0]*L[0]),"--",color=MUT,lw=.9); ax.loglog(kk,N[0]*np.sqrt(kk)*LL/(np.sqrt(k[0])*L[0]),"--",color=MUT,lw=.9)
    ax.loglog(k,A,"o",mfc="none",mec=OR,ms=8,mew=1.1); ax.loglog(k,B,"o-",color=OR,lw=1.8,ms=5,mec="white",mew=.5); ax.loglog(k,N,"s-",color=BL,lw=1.8,ms=6,mec="white")
    ax.annotate("heavy ball,\nmeasured settings",(k[-2],B[-2]),(-16,14),textcoords="offset points",ha="right",fontsize=9,color=INK); ax.annotate("Nesterov",(k[-2],N[-2]),(0,-16),textcoords="offset points",fontsize=9,color=INK)
    ax.set_xlabel(r"condition number $\kappa$"); ax.set_ylabel("first hitting step"); ax.grid(color=GRID,lw=.6,which="major"); save(f,"scaling.pdf")
def fig4():
    V=os.path.join(here,"../../grand-mission-3/verify"); sys.path.insert(0,V); os.chdir(V); sys.argv=["x","../lean/Cert"]
    import test290 as M
    f,ax=frame(2.95,2.4,.63,.06,.42,.08); T=330; t=np.arange(T+1)
    h1=np.asarray(M.total(.972008,.227292,T)[0]); n=nes(M,T)
    ax.semilogy(t,n,color=BL,lw=1.8); ax.semilogy(t,h1,color=OR,lw=1.8); ax.axhline(1e-3,color=INK,lw=.8,ls=":")
    ax.set_ylim(2e-4,1.3); ax.set_xlim(0,T); ax.set_xlabel("step $t$"); ax.set_ylabel("gap / starting gap",labelpad=6); ax.grid(axis="y",color=GRID,lw=.6)
    ax.annotate("Nesterov",(110,n[110]),(-6,-14),textcoords="offset points",ha="right",fontsize=9); ax.annotate("heavy ball,\nfastest known",(150,h1[150]),(2,10),textcoords="offset points",ha="left",fontsize=9); pass
    ax.text(3,1.1e-3,"0.1%",fontsize=8.5,color=INK,va="bottom"); ax.axvspan(0,290,ymin=0,ymax=.02,color="#bbbbbb",lw=0); hit=lambda z: int(np.flatnonzero(z<=1e-3)[0]) if (z<=1e-3).any() else None; print("Nesterov hit",hit(n),"hb",hit(h1)); save(f,"kappa1000.pdf")
def nes(M,T):
    al=1e-3**.5; return np.asarray(M.total((1-al)/(1+al),1.,T,True)[0])
if __name__=="__main__":
    for i in (sys.argv[1:] or "1234"): globals()["fig"+i]()
