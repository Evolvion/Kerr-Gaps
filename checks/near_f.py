"""Exact proof of Qbar > 1.0063 for the full isotropic class.

Run python3 near_f.py with quad_sign.py and sharp_outer.py in the same folder.
Uses only Python's standard library.
"""

from fractions import Fraction as F
from itertools import product
from quad_sign import coefficients
from sharp_outer import source


VE_MAX = F(229,40)
HE_MAX = F(3723,1000)
BETA_MAX = F(707107,1000000)
BREAK = F(17,25)
SLOPE = F(5931,5000)


def test_bounds():
    if not (4-SLOPE-2*SLOPE**2 < 0 and 1 < 2*BETA_MAX**2 < F(9,7)):
        raise ArithmeticError("slope or beta bound")
    q = F(94281,100000)
    if 9*q*q <= 8:
        raise ArithmeticError("q bound")
    Ve = (1+q)**2 * (2-sum(6*q**(2*i)*(1-q*q)/(2*i+5) for i in range(48)))
    He = (1+q) * (2-sum(6*q**(2*i)*(1-q*q)/((2*i+3)*(2*i+5)) for i in range(48)))
    if not (Ve < VE_MAX and He < HE_MAX):
        raise ArithmeticError("exterior bound")
    print(f"Exterior upper bounds V_e < {VE_MAX}, H_e < {HE_MAX}.")


def bisect_rho(vals):
    """de Casteljau subdivision in the second coordinate, of degree four."""
    left,right = {},{}
    for a,b,c in vals:
        if b:
            continue
        row = [vals[a,i,c] for i in range(5)]
        for j in range(5):
            left[a,j,c] = row[0]
            right[a,4-j,c] = row[-1]
            row = [(x+y)/2 for x,y in zip(row,row[1:])]
    return left,right


def test_sign(inner):
    def poly(s,u,v):
        beta = BREAK+(BETA_MAX-BREAK)*s if inner else BREAK*s
        c = 2*beta/(1+beta)**2
        rho = beta+(1-beta)*u
        xmin = F(3,2) if inner else 0
        X = xmin+(4-(4-SLOPE)*beta-xmin)*v
        y = beta-BREAK if inner else 0
        delta = F(63,10000)+160*y**4
        p0,p1 = source(c,rho,X,Ve,He,delta)
        if inner:
            H = (1-beta)/(1+beta)
            D = 5*c*(640*y**3)*beta*H*(1-2*rho*rho)*X*X
            p0,p1 = (1-rho)*p0-D*Ve, (1-rho)*p1-D*rho*rho*He
        p = p0 if i == 0 else (2*beta**2*rho**2*p0
                                +(9-14*beta**2)*(1+beta)**2*p1)
        return (1+beta)**8*p

    degree = (22,4,2) if inner else (17,3,2)
    for i in (0,1):
        count = zeros = 0
        smallest = None
        for Ve,He in product((0,VE_MAX),(0,HE_MAX)):
            blocks = [coefficients(poly,degree)]
            if inner:
                for _ in range(2):
                    blocks = [half for block in blocks for half in bisect_rho(block)]
            for j,block in enumerate(blocks):
                count += len(block)
                for idx,val in block.items():
                    on_edge = inner and j == 3 and idx[1] == 4
                    expected_zero = on_edge and (idx[0] < 3 or (Ve == 0 and (i == 0 or He == 0)))
                    if expected_zero:
                        if val != 0:
                            raise ArithmeticError(("edge",i,j,idx,Ve,He,val))
                        zeros += 1
                    elif val <= F(1,1000):
                        raise ArithmeticError(("bound",i,j,idx,Ve,He,val))
                    elif smallest is None or val < smallest:
                        smallest = val
        print(f"High beta {inner}, endpoint {i}, {count} coefficients, {zeros} zeros.")
        print(f"Minimum positive coefficient {smallest} > 1/1000.")


if __name__ == "__main__":
    test_bounds()
    test_sign(False)
    test_sign(True)
