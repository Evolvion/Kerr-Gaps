"""Exact rational checks of the tide/inertia crossing rate.
Run with enclose.py alongside this file. No third-party libraries.
"""
from fractions import Fraction as F
from math import comb, lcm


class Poly(dict):
    """Sparse polynomials in q and j over the rationals."""
    @staticmethod
    def cast(y):
        return y if isinstance(y, Poly) else Poly({(0, 0): F(y)})

    def __add__(self, y):
        p = Poly(self)
        for k, v in self.cast(y).items():
            p[k] = p.get(k, 0) + v
        return p

    __radd__ = __add__

    def __neg__(self):
        return Poly({k:-v for k, v in self.items()})

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self) + y

    def __mul__(self, y):
        p = Poly()
        for (i, j), a in self.items():
            for (k, l), b in self.cast(y).items():
                e = i + k, j + l
                p[e] = p.get(e, 0) + a*b
        return p

    __rmul__ = __mul__

    def __pow__(self, n):
        if not isinstance(n, int) or n < 0:
            raise ValueError(n)
        z = self.cast(1)
        for _ in range(n):
            z = z*self
        return z


def polynomials(r, terms):
    q, j = Poly({(1,0): F(1)}), Poly({(0,1): F(1)})
    a, f = F(1,5), Poly.cast(0)
    for k in range(terms+1):
        f += (q**(2*k))*a
        a *= F(2*k+1, 2*k+7)
    u = q*(1+q)**2*j**2*(15*r)
    d = (1-q)**2 + u*f
    z = 36 + 4*q**2
    g = 9*(1-q**2)-18*j*(1-q)-(1+q-2*q*j)**2
    return (2*z*d-22*u,
            z*d**2-22*u*d+3*u**2-q*j*(1-q)*(1+q)**2*g*(10*r))


def coefficients(p, qmax, elevate=0):
    """Tensor Bernstein coefficients on [0,qmax] x [0,1]."""
    m = max(i for (i, j), a in p.items() if a)
    n = max(j for (i, j), a in p.items() if a) + elevate
    t = [(i, j, a*qmax**i / (comb(m,i)*comb(n,j)))
         for (i,j), a in p.items() if a]
    denominator = lcm(*(x.denominator for i, j, x in t))
    ints = [(i, j, int(a*denominator)) for i, j, a in t]
    return [[F(sum(v*comb(k,i)*comb(l,j) for i, j, v in ints
                   if i <= k and j <= l), denominator)
             for l in range(n+1)] for k in range(m+1)]



def check_local_rate():
    """Test a proposed extension to 9/8000 on an algebraic contact state.

    The state is outside the proved outer rectangle. Realizability by a
    regular star is unknown. A negative local rate here only rules out a
    pointwise sign proof using these constraints at the proposed level.
    """
    from enclose import ONE, SCALE, ceiling

    A, V = F(125,44), F(117,44)
    H, t, i = A-V, V*F(99,100), F(502,125)
    c, L = H*V, F(9,8000)*i**2
    j = c**2*i
    b = 3*H/(1-2*c*j)-1/H
    bi = 6*H*c**3/(1-2*c*j)**2
    upper = ceiling(A.numerator*ONE/A.denominator)
    if not (1 < A < 3 and A**2-V**2 == 1 and A-1 < t < V and V/A > F(247,265)
            and 4*c**2 < j < 1 and 2*c*j < 1 and 0 < b < F(upper.l,SCALE)
            and upper.h < 2*SCALE
            and 4*(A-t) < b+2*A < 4+F(5931,5000)*(A-1)
            and L > F(1813154,10**8) and i > F(4012,1000)):
        raise ArithmeticError("local geometry or inertia")

    # U = (V*A*(2V²-3) + 3 log(A+V))/8. Bound the atanh tail geometrically.
    x, n = (A+V-1)/(A+V+1), 52
    log_lo = 2*sum(x**(2*k+1)/(2*k+1) for k in range(n))
    log_hi = log_lo + 2*x**(2*n+1)/((2*n+1)*(1-x*x))
    # D = 1+15 L U, Y = y D. Both are positive and increase with the log.
    dl, dh = (1+15*L*(V*A*(2*V**2-3)+3*z)/8 for z in (log_lo,log_hi))
    yl, yh = (4*A*d-15*L*V**5 for d in (dl,dh))
    if not (0 < dl < dh and 0 < yl < yh and V**2*yh < dl*min(10*t**2,46-10*A)):
        raise ArithmeticError("local electric flux")

    # A d log(L/i²)/d tau divided by V²-t², retaining the exact t dependence.
    drag = 4*(2+(A-4*V)*b-b*b+2*b*V**2/(V+t))/(V**2*i*bi)

    def rate(positive_y, negative_y, d):
        return (((2+(V/t)**2)*positive_y**2-2*A*negative_y*d-4*d**2)
                /(15*V**7*L)-drag)

    if not F(-1174594,10**8) < rate(yl,yh,dh) < rate(yh,yl,dl) < F(-1174593,10**8):
        raise ArithmeticError("local crossing rate")
    print("0.001125 algebraic contact only: -0.01174594 < rate < -0.01174593.")


def check():
    # The upper endpoint in q is exactly H=3/16. Keeping only f_0
    # through f_5 gives a lower bound for d by positivity of the tail.
    deriv, floor = polynomials(F(7,6250),5)
    for name,p,elev,threshold in (("derivative",deriv,0,F(17,100)),
                                  ("lower bound",floor,8,F(1,200000))):
        matrix = coefficients(p,F(247,265),elev)
        mn = min(map(min,matrix))
        if mn <= threshold:
            raise ArithmeticError((name,mn))
        print(f"{name}, bidegree {(len(matrix)-1,len(matrix[0])-1)}, "
              f"minimum coefficient {mn} > {threshold}")


if __name__ == '__main__':
    check()
    check_local_rate()
