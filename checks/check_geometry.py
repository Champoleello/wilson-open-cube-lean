#!/usr/bin/env python3
"""Independent finite checks of the free-cube identities. Python 3 and NumPy.
These tests do not approximate the Yang-Mills gap, or bound the asymptotic error."""
import itertools as it
import math
import numpy as np

def require(value):
    if not value:
        raise ArithmeticError('benchmark mismatch')

def check(m):
    vertices=list(it.product(range(m+1), repeat=3))
    def advance(v,a):
        return tuple(v[i]+int(i==a) for i in range(3))
    edges=[(v,a) for v in vertices for a in range(3) if v[a]<m]
    E=len(edges)
    n=len(vertices)
    where={v:i for i,v in enumerate(vertices)}
    index={e:i for i,e in enumerate(edges)}
    tree=[j for j,(v,a) in enumerate(edges) if sum(v[:a])==0]
    chord=[j for j in range(E) if j not in set(tree)]
    d=E-n+1
    require(len(tree)==n-1 and len(chord)==d)
    grad=np.zeros((E,n-1),dtype=np.int64)
    for i,(v,a) in enumerate(edges):
        for s,w in [(1,v),(-1,advance(v,a))]:
            if where[w]: grad[i,where[w]-1]=s
    J=np.eye(E,dtype=np.int64)[:,chord]
    C=np.hstack([J,grad])
    D=np.rint(np.linalg.inv(C)).astype(np.int64)
    require(np.array_equal(C@D,np.eye(E,dtype=np.int64)))
    B=D[:d]
    rows=[]
    for v in vertices:
        for i,j in it.combinations(range(3),2):
            if v[i]==m or v[j]==m:continue
            r=np.zeros(E,dtype=np.int64)
            for x,a,s in [(v,i,1),(advance(v,i),j,1),(advance(v,j),i,-1),(v,j,-1)]:
                r[index[(x,a)]]=s
            rows.append(r)
    curl=np.stack(rows)
    F=curl@J
    require(np.array_equal(F@B,curl))
    require(np.all(curl@grad==0))
    require(np.array_equal(F@(B@B.T)@F.T,curl@curl.T))
    Q=np.linalg.cholesky((B@B.T).astype(float))
    vals=np.linalg.eigvalsh(Q.T@F.T@F@Q)
    s2=[4*math.sin(math.pi*i/(2*m+2))**2 for i in range(m+1)]
    direct=[]
    for idx in vertices:
        r=sum(t>0 for t in idx)
        direct.extend([sum(s2[t] for t in idx)]*max(r-1,0))
    direct.sort()
    maxerr=np.max(np.abs(vals-np.array(direct)))
    require(maxerr<1e-10)
    require(sum(abs(x-vals[0])<1e-9 for x in vals)==3)
    require(abs(vals[3]-3*s2[1])<1e-10)
    gap=4*math.asinh(math.sqrt(vals[0])/2)
    require(abs(gap-4*math.asinh(math.sqrt(2)*math.sin(math.pi/(2*m+2))))<1e-10)
    for mu in vals:
        p=math.sqrt(mu+.25*mu*mu)
        r=math.exp(-2*math.asinh(math.sqrt(mu)/2))
        require(abs(r+1/r-2-mu)<1e-11 and abs((1-r*r)/(2*p)-r)<1e-11)
    print(f'{m:2d} {n:4d} {E:5d} {d:4d}  {vals[0]:.8f}   {gap*m:.8f}  {maxerr:.3g}')

if __name__=='__main__':
    print(' m    V     E    d       mu_min       m*gap_G  max_error')
    for m in range(2,6):check(m)
    # A direct radial quadrature for the indicated overlap against N(0,I_3).
    q,w=np.polynomial.legendre.leggauss(120)
    x=6*(q+1)
    ov=np.sqrt(2/np.pi)/np.sqrt(6)*6*np.sum(w*(x**2-3)*x**2*np.exp(-x*x))
    require(abs(ov*ov-3/64)<1e-12)
    print(f'squared probe coefficient, numerical check: {ov*ov:.12f}')

