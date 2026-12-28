"""Symbolic checks for the Qbar > 1.0063 comparison. Requires SymPy."""
import sympy as sp

from quad_algebra import field, zero
from near_f import BREAK, SLOPE
from sharp_outer import source
from sharp_outer_algebra import comparison


def check_upper_W():
    A,t,p,T = sp.symbols("A t p T")
    W = 4+p*(A-1)
    A1,W1,_,_,_ = field(A,t,W,T)
    cost = W1-p*A1
    zero(sp.diff(cost,t)+4*(W-2*A)+4*(2-p)*t, "W derivative in t")
    zero(cost.subs(t,A-1)-(A-1)*(4-5*p+p*(2-p)*(A-1)), "W upper contact")
    at_three = cost.subs({t:2,A:3,p:SLOPE})
    zero(at_three+sp.Rational(4261,6250000), "negative W contact at A=3")


def check_derivative():
    b,r,x,theta,Ve,He,delta,der = sp.symbols("beta rho X theta Ve He delta ddelta")
    A = (1+b*b)/(1-b*b)
    H = (1-b)/(1+b)
    V = 2*b/(1-b*b)
    c = H*V
    k = H**2
    W = 4*H+V*x
    M = (Ve+r*r*theta*He)/k
    beta1 = (V**2-2*(r*V)**2)/sp.diff(A,b)
    zero(beta1-b*(1-2*r**2), "beta rate")
    delta_contribution = -5*(W-4*H)**2*M*der*beta1/288
    D = 5*c*der*b*H*(1-2*r**2)*x**2
    zero(288*k**2*delta_contribution/V+D*(Ve+theta*r**2*He),
         "variable level normalization")
    zero((V-r*V)/V-(1-r), "constant level normalization")


def check_degrees():
    b,u,v,x,r,c,Ve,He,gap = sp.symbols("b u v x r c Ve He gap")
    # Verify the polynomial powers before substituting the rational compactness,
    # then perform that substitution term by term, clearing (1+b)^8.
    p0,p1 = source(c,r,x,Ve,He,gap)
    for inner in (False,True):
        n = 22 if inner else 17
        deg = (n,4 if inner else 3,2)
        y = b-BREAK if inner else 0
        delta = sp.Rational(63,10000)+160*y**4

        def cleared(p):
            ans = 0
            for (j,),a in sp.Poly(p,c).terms():
                if j > 4:
                    raise ValueError("compactness denominator")
                ans += (2*b)**j*(1+b)**(8-2*j)*a.subs(gap,delta)
            return ans

        f,g = cleared(p0),cleared(p1)
        if inner:
            d = 10*b*b*(1-b)*(1+b)**5*(640*y**3)*(1-2*r**2)*x**2
            f,g = (1-r)*f-d*Ve, (1-r)*g-d*r**2*He
        for p in (f,2*b*b*r*r*f+(9-14*b*b)*(1+b)**2*g):
            # beta degree increases by at most one for each power of x and r.
            powers = sp.Poly(p,b,r,x).monoms()
            bounds = (max(sum(m) for m in powers), max(m[1] for m in powers),
                      max(m[2] for m in powers))
            if any(j>l for j,l in zip(bounds,deg)):
                raise ArithmeticError((bounds,deg))
            print("verified degree upper bounds",bounds,"within",deg)


if __name__ == "__main__":
    comparison()
    check_upper_W()
    check_derivative()
    check_degrees()
