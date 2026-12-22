# Controllo numerico di Wilson.lean e Normalizer.lean, con matrici SU(2) e misura di Haar indipendenti.
# 1) c_beta = j_g*Zg(g) (carta logaritmica) contro la formula di Weyl (2/pi) int sin^2 e^{-beta(1-cos)}.
# 2) logaritmo di (nucleo di Wilson esatto / nucleo gaussiano) = g P + O(g^2), con prodotti di matrici.
import numpy as np
from math import lgamma
rng=np.random.default_rng(2)
def quad(f,a,b,n=4000):
    x,w=np.polynomial.legendre.leggauss(200);h=(b-a)/20
    return sum(h/2*np.sum(w*f(a+h*(k+.5)+h/2*x)) for k in range(20))
sinc=lambda s:np.sinc(s/np.pi)
def cb_weyl(g):
    b=1/g**2; return 2/np.pi*quad(lambda s:np.sin(s)**2*np.exp(-b*2*np.sin(s/2)**2),0,min(np.pi,14*g))
def Zg(g): # int_{|x|<pi/g} sinc^2(g|x|) exp(-(1-cos(g|x|))/g^2) dx
    return 4*np.pi*quad(lambda r:r**2*sinc(g*r)**2*np.exp(-2*np.sin(g*r/2)**2/g**2),0,min(np.pi/g,14))
for g in (.5,.1,.02,1e-3):
    j=g**3/(2*np.pi**2)
    print('c_beta',g,j*Zg(g)/cb_weyl(g)-1,'(Zg/gauss-1)/g^2',(Zg(g)/(2*np.pi)**1.5-1)/g**2)
sig=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]])
def ex(a): # exp(i a.sigma), con quaternioni i sigma -> verso di rotazione; inverso = coniugato
    n=np.linalg.norm(a);return np.cos(n)*np.eye(2)-1j*sinc(n)*np.tensordot(a,sig,1)
def v(ms):
    q=np.eye(2)
    for x in ms:q=q@x
    d=q-np.eye(2); return np.sum(abs(d)**2)/4   # 1-Re tr/2 = ||q-1||^2/4
def XY(A):
    X=sum(A);return sum(X@np.cross(A[i],A[j]) for i in range(4) for j in range(i+1,4))
for m in (2,3):
    I=[(i,j,k) for i in range(m+1) for j in range(m+1) for k in range(m+1)]
    E=[(d,p) for d in range(3) for p in I if p[d]<m]
    st=lambda p,d:tuple(p[a]+(a==d) for a in range(3))
    tree=lambda e:all(e[1][a]==0 for a in range(e[0]))
    F=[[(a,p),(b,st(p,a)),(a,st(p,b)),(b,p)] for a in range(3) for b in range(a+1,3) for p in I if p[a]<m and p[b]<m]
    ch=[e for e in E if not tree(e)]
    assert len(ch)+len(I)-1==len(E)
    z,zp=[{e:np.zeros(3) if tree(e) else rng.normal(size=3) for e in E} for _ in 'ab']
    t={p:rng.normal(size=3)*(p!=(0,0,0)) for p in I}
    Tw=[[t[p],zp[d,p],-t[st(p,d)],-z[d,p]] for d,p in E]
    Sw=[[s*w[e] for s,e in zip((1,1,-1,-1),f)] for w in(z,zp) for f in F]
    P=-sum(map(XY,Tw))-.5*sum(map(XY,Sw))
    lG=-1.5*len(E)*np.log(2*np.pi)-.5*sum(np.sum(sum(w)**2) for w in Tw)-.25*sum(np.sum(sum(w)**2) for w in Sw)
    for g in (3e-2,1e-2,3e-3):
        U={p:ex(g*t[p]) for p in I}; A={e:ex(g*z[e]) for e in E}; B={e:ex(g*zp[e]) for e in E}
        inv=lambda q:q.conj().T
        act=sum(v([U[p],B[d,p],inv(U[st(p,d)]),inv(A[d,p])]) for d,p in E)
        act+=.5*sum(v([w[f[0]],w[f[1]],inv(w[f[2]]),inv(w[f[3]])]) for w in(A,B) for f in F)
        lj=np.log(g**3/(2*np.pi**2)); n=np.linalg.norm
        lW=-act/g**2-len(E)*np.log(cb_weyl(g))
        lW+=sum(.5*lj+np.log(abs(sinc(g*n(w[e])))) for w in(z,zp) for e in ch)+sum(lj+2*np.log(abs(sinc(g*n(t[p])))) for p in I if p!=(0,0,0))
        print(m,g,'log(W/G)/g',(lW-lG)/g,'P',P,'resto/g^2',(lW-lG-g*P)/g**2)
