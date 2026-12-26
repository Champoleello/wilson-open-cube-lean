# (14): log ||K[1_D e^F]||/Lambda <= E_nu sup_D {F - N(s-Y)^2/2}, one mode, discretized operator
import numpy as np
rng=np.random.default_rng(3); bad=0; gaps=[]
for tr in range(60):
    mu=10**rng.uniform(-2,1); p=np.sqrt(mu+mu*mu/4); r=np.exp(-2*np.arcsinh(np.sqrt(mu)/2)); R=rng.uniform(1,5)
    x=np.linspace(-R*1.0001,R*1.0001,161); h=x[1]-x[0]; A,B=np.meshgrid(x,x,indexing='ij')
    c=rng.normal(size=10)*10**rng.uniform(-2,0)
    f=lambda A,B:c[0]*A+c[1]*B+c[2]*A*A+c[3]*A*B+c[4]*B*B+c[5]*A**3+c[6]*A*A*B+c[7]*A*B*B+c[8]*B**3+c[9]*np.sin(3*A)
    D=(A-B)**2+mu*(A*A+B*B)/2<=R*R*rng.uniform(.3,3); Fv=np.where(D,f(A,B),-1e9)
    K=np.where(D,np.exp(-(A-B)**2/2-mu*(A*A+B*B)/4+np.where(D,f(A,B),0)),0)/np.sqrt(2*np.pi)*h
    lhs=np.log(np.linalg.norm(K,2)/np.sqrt(r)); v=[]
    for _ in range(1500):
        y=rng.normal()/np.sqrt(2*p); y2=r*y+np.sqrt((1-r*r)/(2*p))*rng.normal()
        da,db=A-y,B-y2; v.append((Fv-((da-db)**2+mu*(da*da+db*db)/2)/2).max())
    s=np.mean(v)-lhs; se=np.std(v)/1500**.5; gaps.append(s); bad+=s<-4*se-1e-3
print("transport: 60 cases, violations",bad,"slack min %.4f median %.4f"%(min(gaps),np.median(gaps)))
