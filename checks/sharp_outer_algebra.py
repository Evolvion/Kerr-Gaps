"""Check the direct quadrupole source polynomial. Run with SymPy 1.14."""

import sympy as sp

from quad_algebra import field, correction, zero
from sharp_outer import source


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
    p0,p1 = source(c,r,x,V,H,delta)
    target = sp.expand(p0+t*p1)
    for j,level in enumerate((level0,level1)):
        level_rate = sum(sp.diff(level,s)*v for s,v in zip(
            (z,W,T,V,H), (z1,W1,T1,V1,H1)))
        expr = sp.cancel((L*level-level_rate+(S if not j else 0))*288*z**4/(a-d))
        expr = expr.subs({W:4*z+a*x,T:2*z*r**2*a**2*t,d:a*r})
        zero(expr-target.coeff(delta,j), "contact polynomial for delta^"+str(j))


if __name__ == "__main__":
    comparison()
