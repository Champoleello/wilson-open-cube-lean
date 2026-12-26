# Paper version 2: transverse chart, Jacobians, remainder R, linear estimates, moments of P. Usage: check_transverse.py m
import numpy as np, sys
from itertools import product
rng=np.random.default_rng(7); m=int(sys.argv[1]); l=m+1; V=l**3
idx=lambda p:p[0]*l*l+p[1]*l+p[2]
S=list(product(range(l),repeat=3)); e_=np.eye(3,dtype=int)
ed=[(p,i) for p in S for i in range(3) if p[i]<m]; en={x:n for n,x in enumerate(ed)}; E=len(ed)
u=np.array([idx(p) for p,i in ed]); w=np.array([idx(tuple(np.array(p)+e_[i])) for p,i in ed])
d=np.zeros((E,V)); d[range(E),u]=1; d[range(E),w]=-1
fc=[]
for p in S:
    for i in range(3):
        for j in range(i+1,3):
            if p[i]<m and p[j]<m:
                q=tuple(np.array(p)+e_[i]); r=tuple(np.array(p)+e_[j])
                fc.append((en[p,i],en[q,j],en[r,i],en[p,j]))
fc=np.array(fc); F=len(fc); C=np.zeros((F,E)); sg=np.array([1,1,-1,-1])
for k in range(4): C[range(F),fc[:,k]]+=sg[k]
D=d.T@d; dv,dU=np.linalg.eigh(D); H=dU[:,1:]; ld=np.log(dv[1:]).sum()
mu,W=np.linalg.eigh(C.T@C); X=W[:,mu>1e-9]; mu=mu[mu>1e-9]; n=len(mu)
assert n==E-V+1 and np.abs(d.T@X).max()<1e-9
# Linear estimates: pointwise sup, and L6/L4 ratios maximized by iteration
Gx=(X/mu)@X.T; Gt=(H/dv[1:])@H.T
def best(G,q,T=60):
    r=0
    for s in range(4):
        b=G[rng.integers(len(G))].copy() if s<2 else G@rng.normal(size=len(G))
        for _ in range(T):
            b/=np.linalg.norm(b,q); b=G@(np.abs(b)**(q-1)*np.sign(b))
        f=b/np.linalg.norm(b,q); y=np.abs(f)**(q-1)*np.sign(f); r=max(r,np.sqrt(y@G@y))
    return r
print(f"m={m} V={V} sup|b|/|Cb|={np.sqrt(np.diag(Gx).max()):.3f} L6={best(Gx,6):.3f} L4/m^.25={best(Gx,4)/m**.25:.3f} t: sup={np.sqrt(np.diag(Gt).max()):.3f} L6={best(Gt,6):.3f} L4/m^.25={best(Gt,4)/m**.25:.3f}")
# stationary law nu: x'=r x+sqrt(1-r^2) N, var 1/(2p)
p=np.sqrt(mu+mu**2/4); om=2*np.arcsinh(np.sqrt(mu)/2); r=np.exp(-om); sd=1/np.sqrt(2*p)
def samp():
    x=rng.normal(size=(n,3)); y=r[:,None]*x+np.sqrt(1-r**2)[:,None]*rng.normal(size=(n,3))
    return X@(sd[:,None]*x), X@(sd[:,None]*y), H@(rng.normal(size=(V-1,3))/np.sqrt(dv[1:])[:,None])
def cub(L):   # sum X.sum_{i<j}AixAj
    T=sum(L); Y=sum(np.cross(L[i],L[j]) for i in range(4) for j in range(i+1,4)); return (T*Y).sum()
face=lambda a:[sg[k]*a[fc[:,k]] for k in range(4)]
P=lambda a,b,t:-cub([t[u],b,-t[w],-a])-.5*cub(face(a))-.5*cub(face(b))
def qm(A,B): return np.c_[A[:,0]*B[:,0]-(A[:,1:]*B[:,1:]).sum(1),A[:,:1]*B[:,1:]+B[:,:1]*A[:,1:]+np.cross(A[:,1:],B[:,1:])]
def ex(x): th=np.linalg.norm(x,axis=1)[:,None]; return np.c_[np.cos(th),np.sinc(th/np.pi)*x]
def act(L,g):
    q=ex(g*L[0])
    for z in L[1:]: q=qm(q,ex(g*z))
    return 2*(q[:,1:]**2).sum()/2/g**2 - ((1-q[:,0])**2*0).sum() if False else ((q[:,1:]**2).sum(1)/(1+q[:,0])).sum()/g**2
def left(x):
    t=np.linalg.norm(x); k=np.array([[0,-x[2],x[1]],[x[2],0,-x[0]],[-x[1],x[0],0]])
    return np.eye(3)-k+((1-t/np.tan(t))/t**2 if t>1e-4 else 1/3)*k@k
sc=lambda x:2*np.log(np.sinc(np.linalg.norm(x,axis=1)/np.pi)).sum()
Hd=(H/dv[1:]**.5)
def jac_s(a,g):       # log density of the slice, without its value at zero
    M=np.zeros((3*E,3*V))
    for k in range(E):
        M[3*k:3*k+3,3*u[k]:3*u[k]+3]=left(g*a[k]); M[3*k:3*k+3,3*w[k]:3*w[k]+3]=-left(-g*a[k])
    A=np.einsum('ei,eajb,jk->iakb',d@Hd,M.reshape(E,3,V,3),Hd,optimize=True).reshape(3*(V-1),3*(V-1))
    return np.linalg.slogdet(A)[1]+sc(g*a)
def jac_t(t,g): return np.linalg.slogdet(np.mean([left(-g*x) for x in t],0))[1]+sc(g*t)
a,b,t=samp(); xi=b-a+d@t
U=V+(np.linalg.norm(a,axis=1)**4).sum()+(np.linalg.norm(b,axis=1)**4).sum()+(np.linalg.norm(t,axis=1)**4).sum()
q0=(xi**2).sum()/2+((C@a)**2).sum()/4+((C@b)**2).sum()/4; PP=P(a,b,t); out=[]
for g in (.04,.02,.01):
    full=-act([t[u],b,-t[w],-a],g)-.5*act(face(a),g)-.5*act(face(b),g)
    if m<=6: full+=.5*jac_s(a,g)+.5*jac_s(b,g)+jac_t(t,g)
    out.append((full+q0-g*PP)/(g*g*U))
print("  R/(g^2 U) for g=.04,.02,.01:",np.round(out,4),"  P/sqrtV=%.3f"%(PP/V**.5))
z=[]; low={}
Ls=[4*om.min(),8*om.min()]
for _ in range(300):
    a,b,t=samp(); z.append(P(a,b,t))
    for L in Ls:
        Q=X[:,om<=L]; low.setdefault(L,[]).append(P(Q@(Q.T@a),Q@(Q.T@b),0*t))
print("  std P/sqrtV=%.3f"%(np.std(z)/V**.5)," low part std/(m^1.5 L):",[f"L={L:.2f}: {np.std(v)/(m**1.5*L):.4f}" for L,v in low.items()])
