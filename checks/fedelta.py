# Controllo numerico: le definizioni di Cube.lean (word, fedge, sgn, trip, P) danno davvero il
# termine cubico dell'esponente di Wilson esatto? (esponente esatto - gaussiano)/g -> P per g->0
import numpy as np
rng=np.random.default_rng(1)
def qexp(a):
    n=np.linalg.norm(a); return np.array([np.cos(n),*(np.sinc(n/np.pi)*a)])
def qm(a,b): return np.array([a[0]*b[0]-a[1:]@b[1:],*(a[0]*b[1:]+b[0]*a[1:]+np.cross(a[1:],b[1:]))])
def v(As,g):
    q=np.array([1.,0,0,0])
    for A in As:q=qm(q,qexp(g*A))
    return 2*np.sum(q[1:]**2)/(2*(1+q[0]))if q[0]>0 else 1-q[0]   # 1-q0 stabile
def XY(A):
    X=sum(A);return sum(X@np.cross(A[i],A[j]) for i in range(4) for j in range(i+1,4))
for m in (2,3):
    E=[('x',i,j,k) for i in range(m) for j in range(m+1) for k in range(m+1)]+[('y',i,j,k) for i in range(m+1) for j in range(m) for k in range(m+1)]+[('z',i,j,k) for i in range(m+1) for j in range(m+1) for k in range(m)]
    src=lambda e:e[1:]
    def tgt(e):
        l=list(e[1:]);l['xyz'.index(e[0])]+=1;return tuple(l)
    tree=lambda e:e[0]=='x' or(e[0]=='y' and e[1]==0)or(e[0]=='z' and e[1]==0==e[2])
    F=[[('x',i,j,k),('y',i+1,j,k),('x',i,j+1,k),('y',i,j,k)] for i in range(m) for j in range(m) for k in range(m+1)]
    F+=[[('x',i,j,k),('z',i+1,j,k),('x',i,j,k+1),('z',i,j,k)] for i in range(m) for j in range(m+1) for k in range(m)]
    F+=[[('y',i,j,k),('z',i,j+1,k),('y',i,j,k+1),('z',i,j,k)] for i in range(m+1) for j in range(m) for k in range(m)]
    z,zp=[{e:np.zeros(3) if tree(e) else rng.normal(size=3) for e in E} for _ in 'ab']
    t={(i,j,k):rng.normal(size=3)*((i,j,k)!=(0,0,0)) for i in range(m+1) for j in range(m+1) for k in range(m+1)}
    s=[1,1,-1,-1]
    T=[[t[src(e)],zp[e],-t[tgt(e)],-z[e]] for e in E]
    S=[[s[i]*w[f[i]] for i in range(4)] for w in(z,zp) for f in F]
    P=-sum(map(XY,T))-.5*sum(map(XY,S))
    for g in (1e-2,1e-3,1e-4):
        ex=-(sum(v(w,g) for w in T)+.5*sum(v(w,g) for w in S))/g**2
        ga=-.5*sum(np.sum(sum(w)**2) for w in T)-.25*sum(np.sum(sum(w)**2) for w in S)
        print(m,g,'P Lean',round(P,6),'esatto',round((ex-ga)/g,6))
