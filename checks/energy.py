"""Quadrupole gap for a geometric ceiling implied by p <= energy density.

Pure rational arithmetic. The ceiling itself is from Sharp Tidal Bounds,
Eq. (60). This file checks the consequences of that ceiling.
"""
from fractions import Fraction as F
from itertools import product, accumulate

from enclose import ONE, exact, require, SCALE
from quad_sign import coefficients
from sharp_outer import source


B = F(463, 1000)
V_MAX = F(86, 25)
H_MAX = F(25, 8)
THETA_MAX = F(15, 2)
DELTA = F(1, 20)


def pressure():
    """Independent coefficient check of Paper III, Eq. (60), via partial sums."""
    n = 80
    gp = F(269,230)
    tb = 2*gp*(2-gp)/(1+2*gp-gp**2)
    require(tb == F(102758,104279), "pressure endpoint")
    require((1+gp)**2/(1+2*gp-gp**2) == F(499**2,104279), "A bound")
    p = [F(3)]

    def val(i):
        return p[i] if 0 <= i < len(p) else F(0)

    def sq(i):
        return sum((val(j)*val(i-j) for j in range(i+1)),F(0))

    def D(i):
        # t (2-t) (psi-1) psi' + 2 psi (psi-3+2t).
        return ((i+2)*sq(i)-(2*i+6)*val(i)
                +(i+3)*val(i-1)-F(i-1,2)*sq(i-1))

    def J(i):
        return 8*val(i)-6*val(i-1)-int(i==1)-sq(i-1)

    for i in range(1,n+1):
        p.append(-D(i)/(4*i+6))
    require(all(D(i)==0 for i in range(n+1)), "vanishing low orders")
    require(sum(p)>1 and max(p[1:])<0, "psi above one")
    dsum = accumulate(D(i)*tb**i for i in range(n+1,2*n+2))
    jsum = accumulate(i*J(i)*tb**(i-1) for i in range(1,2*n+2))
    require(min(dsum)>F(3,10**5), "positive D tail partial sums")
    require(max(jsum)<-9, "negative J derivative partial sums")
    require(sum(J(i)*tb**i for i in range(2*n+2))>F(1,10**6), "J at endpoint")
    print("Pressure comparison passed, A <= 499/sqrt(104279).")


def verify():
    a_sq = F(499**2, 104279)
    q = F(763, 1000)
    require(a_sq < ((1+B*B)/(1-B*B))**2, "beta")
    require(1-1/a_sq < q*q, "q")
    require(a_sq < F(31,20)**2, "geometric ceiling")
    y = F(11,2)
    require(4+3*F(31,20)*y-y*y < 0, "upper T/t^2")
    require(y*(1+B) < 2*(1-B)*THETA_MAX, "theta")
    v = (1+q)**2 * (2-sum(6*q**(2*i)*(1-q*q)/(2*i+5) for i in range(24)))
    h = (1+q) * (2-sum(6*q**(2*i)*(1-q*q)/((2*i+3)*(2*i+5)) for i in range(24)))
    require(v < V_MAX and h < H_MAX, "Legendre upper bounds")

    def poly(s,u,v):
        beta = B*s
        c = 2*beta/(1+beta)**2
        rho = beta+(1-beta)*u
        X = (4-F(14,5)*beta)*v
        p0,p1 = source(c,rho,X,Ve,He,DELTA)
        return (1+beta)**8*(p0+theta*p1)

    for theta in (0,THETA_MAX):
        corners = []
        for Ve, He in product((0,V_MAX),(0,H_MAX)):
            corners.append(min(coefficients(poly,(17,3,2)).values()))
        lower = min(corners)
        require(lower>69,"quadrupole level")
        print("theta",theta, "minimum coefficient",lower)
    A = 499 / exact(104279).sqrt()
    H = A-(A*A-1).sqrt()
    c = (ONE-H*H)/2
    require((1/(c*c*(3-4*c))).l*10**5 > 420892*SCALE, "inertia consequence")
    print("Given the geometric ceiling, Ibar > 4.20892 and Qbar > 1.05.")


if __name__ == "__main__":
    pressure()
    verify()
