"""Cross-check the quadrupole certificate directly from Paper 2 with SymPy.

Run python3 quad_algebra.py. Tested with SymPy 1.14.0.
The companion quad_sign.py uses only Python's standard library.
Local symbols d, a, z and (V,H) here represent the radial control t,
its vacuum value V, the vacuum lapse H and (V_e,H_e), respectively.
"""
import sympy as sp

from quad_sign import source


def zero(expr, label):
    diff = sp.cancel(expr)
    if diff != 0:
        raise AssertionError((label, sp.factor(diff)))
    print("verified",label)


def field(A,d,W,T):
    """Rates under partial = h r d/dr. Last two entries mean partial Qp=L Qp+S."""
    h = A-d
    A1 = A**2-1-2*d**2
    W1 = (A+4*h)*W-W**2-4*h**2
    T1 = 4*d**2+A*T-T**2/d**2
    L = 2*A+4*h-2*W-T/d**2
    S = (A*(W**2-4*h**2-4)/6 + 4*d/3
        + T*((W**2-4*h**2+2)/12 + (4-4*A**2+8*A*W-W**2)/(24*d**2)))
    return A1,W1,T1,L,S


def correction(A,d,T):
    h = A-d
    return 2*A*h/3+h*T/3+T/(6*d)


def from_paper_two():
    # article.tex equations (2)-(3), appendix.tex S1-S2.
    h,g,t,eta,B,alpha = sp.symbols("h g t eta B alpha")
    a = alpha/g
    b = 1-(1-h**2)/(2*h**2*g)
    U = -h**2*g*t
    Dh = h*(g-alpha)
    Dg = g*(a+2*b-1+(a-2)*g)
    Dt = 2/h**2+t*(3-2*a-4*b+(2+a)*g-2*t)
    De = -eta**2-3*eta+alpha*(4+eta)
    DB = ((-2*t-2-2*eta+2*alpha)*B
          + (1+g-U*g)*(2*alpha/3+eta**2/6)
          + t*(2*alpha/3-eta**2/6)/2)
    d = h*g
    A = h+d
    W = h*(4+eta)
    T = 2*h**3*g**2*t
    P = h**2*B+correction(A,d,T)

    def rate(X):
        return h*sum(sp.diff(X,s)*v for s,v in zip(
            (h,g,t,eta,B),(Dh,Dg,Dt,De,DB)))

    A1,W1,T1,L,S = field(A,d,W,T)
    for X,Y,name in zip((A,W,T,P),(A1,W1,T1,L*P+S),("A","W","T","Qp")):
        zero(rate(X)-Y, "projected rate of "+name)

    c,V,H = sp.symbols("c V H")
    k = 1-2*c
    hv = sp.sqrt(k)
    Wv,Tv = hv*(4+eta), 2*c**2*t/hv
    M = (Wv-4*hv)**2*(V+t*H)/(288*k)
    Dvac = c**4*(V+t*H)/k
    Qm1 = (8*c**4/(5*Dvac))*(36*B/eta**2+1-t*(1+c))
    zero(k*B+(Wv-4*hv)**2*(1-t*(1+c))/36-5*M*Qm1, "surface normalization")
    Ibar = eta/((6+2*eta)*c**3)
    ZT = 2*c*(1-c)-k*c*t
    Lambda = 8*ZT/(15*c**2*Dvac)
    zero((Wv-hv)**2*ZT/27-5*M*Lambda/Ibar**2, "tidal term at surface")


def exterior_rates():
    c,l = sp.symbols("c l")
    k = 1-2*c
    q = (1-c)/c
    leg = (3*q*q-1)*l/4-3*q/2

    def dc(X):
        return sp.diff(X,c)+2*sp.diff(X,l)/k

    def dq(X):
        return -c*c*dc(X)

    V = -2*dq(leg)*k/c**4
    H = (q*q-1)*dq(dq(leg))*k/c**3
    zero(c*k*dc(V)-2*H+(4-6*c)*V, "V rate")
    zero(c*k*dc(H)-2*k*V+k*H, "H rate")


def comparison():
    z,W,T,d,V,H,delta = sp.symbols("z W T d V H delta")
    c = (1-z*z)/2
    a = c/z
    A = z+a
    A1,W1,T1,L,S = field(A,d,W,T)
    z1 = -z*A1/a
    c1 = -z*z1
    V1 = c1*(2*H-(4-6*c)*V)/(c*z*z)
    H1 = c1*(2*V-H)/c

    tv = T/(2*z*a**2)
    level0 = correction(A,a,T)+(W-4*z)**2*(tv*(1+c)-1)/36
    level1 = 5*(W-4*z)**2*(V+tv*H)/(288*z*z)
    r,x,t = sp.symbols("r x theta")
    Z = c*(2*(1-c)-z*z*tv)
    level0 += (W-z)**2*Z/27
    p0,p1 = source(c,r,x,V,H,delta)
    target = sp.expand(c*(p0+t*p1)/3)
    for j,level in enumerate((level0,level1)):
        level_rate = sum(sp.diff(level,s)*v for s,v in zip(
            (z,W,T,V,H), (z1,W1,T1,V1,H1)))
        expr = sp.cancel((L*level-level_rate+(S if not j else 0))*288*z**4/(a-d))
        expr = expr.subs({W:4*z+a*x,T:2*z*r**2*a**2*t,d:a*r})
        zero(expr-target.coeff(delta,j), "contact polynomial for delta^"+str(j))


if __name__ == "__main__":
    from_paper_two()
    exterior_rates()
    comparison()
