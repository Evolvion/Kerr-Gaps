"""Direct quadrupole level on the sector 1 < A <= 5/3.

Run python3 sharp_outer.py with quad_sign.py in the same folder.
Uses only Python's standard library. The upper endpoint for delta
also covers smaller nonnegative values by scaling (Ve,He).
"""

from fractions import Fraction as F
from itertools import product
from quad_sign import coefficients, test_exterior_bounds

ROWS = (
    ((0,0,72), (2,-56,0), (6,0,0), 0),
    ((0,0,72), (2,-40,0), (2,0,0), 0),
    ((0,0,48), (-1,-12,-96), (2,24,0), 0),
    ((0,0,24), (4,-16,-72), (-8,56,0), -6),
    ((0,0,24), (4,-32,-24), (-4,40,0), -2),
)


def source(c,rho,X,Ve,He,delta):
    """Polynomial pair for (D-L_Q)G_Q with D=h r d/dr."""
    k = 1 - 2*c
    Y = 6 - X

    def N(row):
        return sum(c**j*(a*Y*Y+b*Y+d) for j,(a,b,d) in enumerate(row[:3])) \
               + row[3]*c**3*Y*Y

    n0,n1,n2,n3,n4 = (N(row) for row in ROWS)
    r0 = n0 + rho*n1
    r1 = (1+rho)*n2 + rho*rho*(n3+rho*n4)
    E = 4*c*X + 16*k*(2+rho) - 8*c*(1-rho)
    e0 = -E*Ve + 2*X*(1+rho)*(4*k*Ve-He)
    e1 = -E*rho*rho*He + 2*X*(1+rho)*(-k*Ve+rho*rho*(-2*k*Ve+(3-7*c)*He))
    return 8*k*r0 + 5*delta*c*X*e0, 8*k*r1 + 5*delta*c*X*e1


def test_sign():
    upper = F(1,2)
    delta = F(21243,1000000)
    if 14*upper**2 >= 9:
        raise ArithmeticError("beta bound")

    def poly(s,u,v):
        beta = upper*s
        c = 2*beta/(1+beta)**2
        rho = beta + (1-beta)*u
        X = (4-F(14,5)*beta)*v
        p0,p1 = source(c,rho,X,Ve,He,delta)
        p = p0 if i == 0 else (2*beta**2*rho**2*p0
                                +(9-14*beta**2)*(1+beta)**2*p1)
        return (1+beta)**8*p

    count = 0
    for i, threshold in ((0,F(70)),(1,F(241))):
        mn = None
        for Ve,He in product((0,6),(0,F(15,4))):
            values = coefficients(poly,(17,3,2))
            count += len(values)
            smallest = min(values.values())
            if smallest <= threshold:
                raise ArithmeticError((i,Ve,He,smallest))
            if mn is None or smallest < mn:
                mn = smallest
        print(f"Endpoint {i}: minimum Bernstein coefficient {mn} > {threshold}")
    print(f"Verified {count} coefficients. Outer source positive through {delta}.")


if __name__ == "__main__":
    test_exterior_bounds()
    test_sign()
