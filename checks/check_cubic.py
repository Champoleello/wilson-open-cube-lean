#!/usr/bin/env python3
"""Check all coefficients through degree 3 in a quaternion word of length 1..4.
The coefficient ring is Q. Terms of higher degree are discarded. These are
local algebra tests only. No assumption on operator remainders is checked."""
from fractions import Fraction as Q
from collections import defaultdict

def plus(*polys):
    t = defaultdict(Q)
    for p in polys:
        for i, a in p.items():
            t[i] += a
    return {i:a for i,a in t.items() if a}

def scale(c, p):
    return {i:c*a for i,a in p.items() if c*a}

def times(a, b):
    t = defaultdict(Q)
    for i, x in a.items():
        for j, y in b.items():
            if len(i)+len(j) <= 3:
                t[tuple(sorted(i+j))] += x*y
    return {i:x for i,x in t.items() if x}

def dot(x, y):
    return plus(*(times(a,b) for a,b in zip(x,y)))

def cross(x, y):
    return [plus(times(x[i-2],y[i-1]),scale(-1,times(x[i-1],y[i-2])))
            for i in range(3)]

one = {():Q(1)}

def exponential(x):
    u = dot(x,x)
    return [plus(one,scale(Q(-1,2),u))]+[
        times(t,plus(one,scale(Q(-1,6),u))) for t in x]

# Signed multiplication table in the basis (1, i, j, k).
# Index is encoded as +/- (component index + 1).
table = ((1,2,3,4),(2,-1,4,-3),(3,-4,-1,2),(4,3,-2,-1))

def product(x, y):
    z=[{} for _ in range(4)]
    for i,u in enumerate(x):
        for j,v in enumerate(y):
            ij=table[i][j]
            k=abs(ij)-1
            z[k]=plus(z[k],scale(1 if ij>0 else -1,times(u,v)))
    return z

def check(n):
    w=[one,{},{},{}]
    A=[[{(3*i+j,):Q(1)} for j in range(3)] for i in range(n)]
    for a in A:
        w=product(w,exponential(a))
    actual=plus(one,scale(-1,w[0]))
    X=[plus(*(v[k] for v in A)) for k in range(3)]
    Y=[plus(*(cross(A[i],A[j])[k] for j in range(n) for i in range(j)))
       for k in range(3)]
    expected=plus(scale(Q(1,2),dot(X,X)),dot(X,Y))
    if actual!=expected:
        raise ArithmeticError('quaternion expansion mismatch')
    print(n, 'factors: quadratic terms',sum(len(i)==2 for i in actual),
          'cubic terms',sum(len(i)==3 for i in actual),'PASS')

if __name__=='__main__':
    for n in range(1,5):
        check(n)
    # E[(|Y|^2 - 3) exp(-|Y|^2/2)] / sqrt(6)
    # equals (3/2 - 3) * 2^(-3/2) / sqrt(6) for Y standard Gaussian in R^3.
    squared=(Q(3,2)-3)**2*Q(1,8)/6
    if squared != Q(3,64):
        raise ArithmeticError('probe normalization')
    print('squared probe coefficient:',squared,'PASS')

