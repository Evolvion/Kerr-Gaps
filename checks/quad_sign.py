"""Exact coefficient certificate for Qbar > 1 + Lambda_2/Ibar^2 + 9/2000.

Run python3 quad_sign.py. Python >=3.9, standard library only.
The optional companion quad_algebra.py derives these source polynomials.
"""

from fractions import Fraction as F
from itertools import product
from math import comb


# Rows of the N_j array in the paper. Each triplet is in descending
# powers of 6-X, and the final column multiplies c^3 (6-X)^2.
ROWS = (
    ((6,-24,528), (-6,-320,-384), (48,224,0), -32),
    ((6,24,624), (-18,-448,-480), (80,352,0), -64),
    ((-3,60,144), (-10,-216,-288), (48,192,0), -32),
    ((12,0,-48), (-32,40,-48), (6,64,0), -16),
    ((12,-48,48), (-20,56,48), (2,-64,0), 16),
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
    return 8*k*r0 + 15*delta*X*e0, 8*k*r1 + 15*delta*X*e1


def inverse_bernstein(n):
    """Inverse of evaluation at j/n in the Bernstein basis of degree n."""
    a = [[F(comb(n,k)*j**k*(n-j)**(n-k), n**n) for k in range(n+1)]
         + [int(j == k) for k in range(n+1)] for j in range(n+1)]
    for j in range(n+1):
        a[j] = [v/a[j][j] for v in a[j]]
        for i in range(n+1):
            if i != j:
                a[i] = [u - a[i][j]*v for u,v in zip(a[i], a[j])]
    if any(a[i][j] != int(i == j) for i in range(n+1) for j in range(n+1)):
        raise ArithmeticError("singular evaluation matrix")
    return [row[n+1:] for row in a]


def coefficients(fn, degrees):
    """Recover every coefficient exactly. This is polynomial interpolation."""
    indices = list(product(*(range(n+1) for n in degrees)))
    vals = {idx: fn(*(F(i,n) for i,n in zip(idx,degrees))) for idx in indices}
    for axis, n in enumerate(degrees):
        inv = inverse_bernstein(n)
        vals = {idx: sum(inv[idx[axis]][j]*vals[idx[:axis]+(j,)+idx[axis+1:]]
                         for j in range(n+1)) for idx in indices}
    return vals


def test_exterior_bounds():
    """Positive power polynomials after truncating at ten subtractions."""
    q = F(33,35)
    if 9*q*q <= 8:
        raise ArithmeticError("q bound")
    V = (1+q)**2 * (2-sum(6*q**(2*i)*(1-q*q)/(2*i+5) for i in range(10)))
    H = (1+q) * (2-sum(6*q**(2*i)*(1-q*q)/((2*i+3)*(2*i+5)) for i in range(10)))
    if not (V < F(5917,1000) and H < F(3726,1000)):
        raise ArithmeticError("exterior bound")
    print("Exterior upper bounds V_e < 5.917, H_e < 3.726.")


def test_sign():
    upper = F(442,625)
    delta = F(9,2000)
    if not (2*upper**2 > 1 and 14*upper**2 < 9):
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
    for i, threshold in ((0,F(11,2)),(1,F(7,8))):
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
    print(f"Verified {count} coefficients. Qbar > 1 + Lambda_2/Ibar^2 + {delta}.")


if __name__ == "__main__":
    test_exterior_bounds()
    test_sign()
