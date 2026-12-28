"""Enclose the axial reference solutions and the table in the paper.

Only Python standard-library operations. All inequalities use integers.
The small fixed-point interval class is adapted from J. Vorel,
Sharp-Tidal-Bounds/paper/endpoint.py. The recurrences below are specific
to the axial, rotation and ratio calculations here.
"""
from math import isqrt
from functools import lru_cache


def require(cond, label):
    if not cond:
        raise ArithmeticError(label)


BITS = 192
SCALE = 1 << BITS


class I:
    """Closed interval [l,h]/SCALE. Never pass floats."""
    __slots__ = ("l", "h")

    def __init__(self, lo, hi=None):
        self.l = lo
        self.h = lo if hi is None else hi
        require(type(lo) is int and type(self.h) is int and lo <= self.h, "interval endpoints")

    def __neg__(self):
        return I(-self.h, -self.l)

    def __add__(self, other):
        if type(other) is int:
            return I(self.l + other*SCALE, self.h + other*SCALE)
        return I(self.l + other.l, self.h + other.h)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if type(other) is int:
            return I(self.l*other, self.h*other) if other >= 0 else (-self)*(-other)
        p = self.l*other.l, self.l*other.h, self.h*other.l, self.h*other.h
        return I(min(p) >> BITS, -((-max(p)) >> BITS))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if type(other) is int:
            require(other > 0, "positive divisor")
            return I(self.l//other, -((-self.h)//other))
        require(other.l > 0, "denominator away from zero")
        return I((self.l*SCALE)//(other.h if self.l >= 0 else other.l),
                 -((-self.h*SCALE)//(other.l if self.h >= 0 else other.h)))

    def __rtruediv__(self, other):
        return exact(other)/self

    def __pow__(self, n):
        require(type(n) is int and n >= 0, "integer power")
        result = exact(1)
        for _ in range(n):
            result = result*self
        return result

    def sqrt(self):
        require(self.l >= 0, "square root domain")
        return I(isqrt(self.l*SCALE), isqrt(self.h*SCALE)+1)

    def inside(self, box):
        return box.l < self.l and self.h < box.h

    def printed(self, digits):
        # Both endpoints rounded outwards in decimal.
        def fmt(m):
            whole, part = divmod(abs(m), 10**digits)
            return ("-" if m < 0 else "") + f"{whole}.{part:0{digits}d}"
        return "["+fmt((self.l*10**digits)//SCALE)+", "+fmt(-((-self.h*10**digits)//SCALE))+"]"


def exact(n):
    return I(n*SCALE)


ZERO, ONE = exact(0), exact(1)



def hull(a, b):
    return I(min(a.l,b.l), max(a.h,b.h))


def radius(a):
    return I(-max(abs(a.l), abs(a.h)), max(abs(a.l), abs(a.h)))


def bound(x, left, right, places):
    require(left*SCALE < x.l*10**places and x.h*10**places < right*SCALE,
            x.printed(places+2))


def hyper(a,b,c,z,n):
    """F and z F'. A bound on |term_{k+1}/term_k| is used for k >= n."""
    require(z.l > 0 and z.h < SCALE and c.l > 0, "hypergeometric domain")
    f, g, t = ONE, ZERO, ONE
    for m in range(n):
        t = t*z*(a+m)*(b+m)/((c+m)*(m+1))
        f, g = f+t, g+(m+1)*t
    R = z*(1+I(0,radius(a).h)/n)*(1+I(0,radius(b).h)/n)
    require(R.h < SCALE, "geometric tail")
    e = radius(t)*R/(1-R)
    return f+e, g+e*(n+1+R/(1-R))


def inner(ell, sig):
    n = ell*(ell+1)-1+sig
    k = 3+2*sig
    return (exact(k*k+4*n).sqrt()-k)/2


def uniform(ell,sig):
    x = ONE/3
    a = inner(ell,sig)/2
    b = exact(ell+sig)/2
    u = a+b
    F,G = hyper(u,u+3,1+exact(3+2*sig)/2+2*a,x,140)
    return 2*((1-x)*(a+G/F)-b*x)


def ceiling(A):
    x = (A-1)/2
    b = (5-exact(33).sqrt())/4
    F,G = hyper(1+b,b-1,exact(5)/2,x,520)
    return 2*((1-x)*(1+G/F)-b*x)


def inertia(h,b):
    c = (1-h*h)/2
    return (b+1/h-3*h)/(2*c**3*(b+1/h))


def response(ell,sig,h,b):
    if ell == 1:
        return inertia(h,b)
    require(ell == 2, "table only evaluates the quadrupole")
    c = (1-h*h)/2
    y = b/h + (2*c/(h*h) if sig == 1 else 2)
    F,G = hyper(ONE,exact(4),exact(6),2*c,1800)
    return ((y-3)*h*h-2*c)/(c**5*((y+2)*F+G))


def coef(a,b,k):
    total = ZERO
    for i in range(max(0,k+1-len(b)), min(k+1,len(a))):
        total += a[i]*b[k-i]
    return total


def series(s,values,ell,sig,order):
    """Taylor recurrence for (A,B,log r). Rates have common denominator
    s (n + B^2 + B (2A - (2-sigma)s)). For B we use s B' = sigma B A'."""
    n = ell*(ell+1)-1+sig
    a,b,u = [[v] for v in values]
    S = [s,ONE]
    num, den, gap, h, aux, a1, b1, u1 = ([] for _ in range(8))
    for k in range(order):
        sk = S[k] if k < 2 else ZERO
        h.append(a[k]-sk)
        gap.append(coef(a,a,k)-2*coef(S,S,k)-(1 if k==0 else 0))
        aux.append(b[k]+2*a[k]-(2-sig)*sk)
        num.append(coef(b,aux,k)+(n if k==0 else 0))
        den.append(coef(S,num,k))
        a1.append((coef(b,gap,k)-coef(den,a1,k))/den[0])
        b1.append((sig*coef(a1,b,k)-coef(S,b1,k))/s)
        u1.append((coef(b,h,k)-coef(den,u1,k))/den[0])
        a.append(a1[k]/(k+1))
        b.append(b1[k]/(k+1))
        u.append(u1[k]/(k+1))
    return a,b,u


def polynomial(s, y, step, ell,sig,n):
    Istep = hull(ZERO,step)
    tube = [v+radius(step*2) for v in y]
    # The derivative is evaluated over the whole rectangle. Strict
    # inclusion excludes an exit before the end of the step.
    for i,jet in enumerate(series(s+Istep,tube,ell,sig,1)):
        require((y[i]+Istep*jet[1]).inside(tube[i]), "tube inclusion")
    terms = series(s,y,ell,sig,n-1)
    remainder = series(s+Istep,tube,ell,sig,n)
    for p,r in zip(terms,remainder):
        p.append(r[n])

    def evaluate(x):
        out = []
        for p in terms:
            value = p[-1]
            for a in reversed(p[:-1]):
                value = value*x+a
            out.append(value)
        return out
    return evaluate


def gap(s, state):
    return state[0]**2 - s*s - 1


def thickness(u):
    require(0 < u.l and u.h < SCALE,"log radius ratio")
    t, y = ONE, ZERO
    for k in range(1,33):
        t = -u*t/k
        y -= t
    return y+radius(t*u/33)


def free(ell,sig,N,order):
    s, ds = exact(2), ONE/N
    y = [exact(3),inner(ell,sig),ZERO]
    for _ in range(N):
        evaluate = polynomial(s,y,ds,ell,sig,order)
        yn = evaluate(ds)
        event = gap(s+ds,yn)
        if event.h < 0:
            break
        require(event.l>0,"strict event bracket")
        y, s = yn, s+ds
    else:
        raise ArithmeticError("no event before s=3")
    lo, hi = ZERO, ds
    for _ in range(108):
        mid = (lo+hi)/2
        event = gap(s+mid,evaluate(mid))
        if event.l>0:
            lo = mid
        elif event.h<0:
            hi = mid
        else:
            break
    require(gap(s+lo,evaluate(lo)).l>0 and gap(s+hi,evaluate(hi)).h<0, "root signs")
    z = hull(lo,hi)
    A,b,L = evaluate(z)
    h = A-(s+z)
    c = (1-h*h)/2
    value = response(ell,sig,h,b)
    if ell == 1:
        require((b-2*h).l<=0<=(b-2*h).h, "dipole factorization")
        E = value-1/(c*c*(3-4*c))
        require(E.l<=0<=E.h, "inertia identity")
    return c, value, thickness(L)


def log3():
    # 2 atanh(1/2), tail ratio below 1/4
    power = ONE
    y = ZERO
    for m in range(100):
        y += power/(2*m+1)
        power = power/4
    return y + I(0,(2*power).h)


# Uniform-sphere limiting solution. All polynomials below are in x=(3-A)/4.
# S_i multiply 1, b and b^2 in the source of the projected quadrupole.

S0 = [exact(v)/3 for v in (224,-872,1264,-800,192)]
S1 = [exact(v)/3 for v in (72,-216,208,-64)]
S2 = [exact(v)/3 for v in (5,-10,4)]


def get(p,k):
    return p[k] if 0 <= k < len(p) else ZERO


def evaluate(p,x):
    a = p[-1]
    for v in reversed(p[:-1]):
        a = a*x+v
    return a


def norm(p):
    return evaluate([I(0,radius(v).h) for v in p],ONE/3)


@lru_cache(maxsize=1)
def core_polys():
    n = 64
    b = [inner(1,1)]
    for j in range(1,n+1):
        b.append(((2*j+2)*b[-1]-coef(b,b,j))/(2*j+5+2*b[0]))
    square = [coef(b,b,j) for j in range(2*n+1)]
    source = [get(S0,j)+coef(b,S1,j)+coef(square,S2,j)
              for j in range(2*n+3)]
    p = []
    for j in range(n+1):
        p.append((source[j]+2*(j-1)*get(p,j-1)-2*coef(b,p,j))/(2*j+6+2*b[0]))

    # Constant terms vanish exactly. Bound both residuals divided by x.
    eb,ep = [],[]
    for j in range(1,2*n+3):
        eb.append((2*j+5)*get(b,j)-(2*j+2)*get(b,j-1)+get(square,j))
        ep.append((2*j+6)*get(p,j)-2*(j-1)*get(p,j-1)+2*coef(b,p,j)-source[j])
    require(max(norm(eb).h,norm(ep).h)*10**22 < SCALE, "uniform residual")
    require(norm(b).h<SCALE and norm(p).h < 100*SCALE, "uniform range")
    require(norm(S1).h < 120*SCALE and norm(S2).h < 4*SCALE, "source range")
    return (b, [j*b[j] for j in range(1,n+1)],
            p, [j*p[j] for j in range(1,n+1)])


def core_BQ(A):
    """Enclosures B, B_A, Qp, Qp_A on any subinterval of 5/3 <= A <= 3."""
    x = (3-A)/4
    require(x.l>=0 and x.h<=(ONE/3).h, "uniform interval")
    err = radius(ONE/10**18)
    b,bx,p,px = (evaluate(row,x) for row in core_polys())
    return b+err,-bx/4+err,p+err,-px/4+err


def delta_B():
    """Qbar - 1 at the singular uniform sphere."""
    h,V,c,A = ONE/3,4*ONE/3,4*ONE/9,5*ONE/3
    b,_,p,_ = core_BQ(A)
    W = b+2*A
    T = (A+1)**2
    xi = (1-c)/c
    d = xi*xi-1
    log = 2*log3()
    vK = -3*xi*log+(3*xi*xi-1)/d+3
    hK = 3*d*log/2-3*xi+2*xi/d
    tv = T/(2*h*V*V)
    F = (2*A+T)*h/3+T/(6*V)
    D = vK+c*tv*hK
    return 8*c**4/(5*D)*(36*(p-F)/(W-4*h)**2+1-tv*(1+c))


def main():
    rows = [
        (1, 1, (4045783599652,484107396735,4011902001004,20041336681)),
        (2, 1, (73794716711,484228857637,17048685170,17906320233)),
        (2,-1, (-537746674782,482210609821,-376650566765,48773972305))]
    print("ell, sign | uniform response | free C, signed response, shell fraction")
    for ell, sig, ref in rows:
        uni = response(ell,sig,ONE/3,uniform(ell,sig))
        vals = free(ell,sig,32,20)
        fine = free(ell,sig,64,22)
        for a,b in zip(vals,fine):
            require(max(a.l,b.l) <= min(a.h,b.h), "disjoint mesh results")
        print(ell,sig, *(x.printed(15) for x in (uni,)+fine),flush=True)
        for x,m in zip((uni,)+vals,ref):
            bound(x,m,m+1,12)
    bb,_,qb,_ = core_BQ(5*ONE/3)
    cross = bb-uniform(1,1)
    require(cross.l <= 0 <= cross.h, "uniform dipole agreement")
    delta = delta_B()
    bound(delta,21242052548009419,21242052548009420,18)
    print("Uniform Qbar", (1+delta).printed(18))
    Ib = inertia(ONE/3,uniform(1,1))
    Lb = 72/(5*(308-81*log3()))
    print("Uniform Lambda",Lb.printed(16))
    ratio = Lb/Ib**2
    bound(ratio,4016876500,4016876501,12)
    bound(ratio,40168765003264,40168765003265,16)
    print("Uniform Lambda / Ibar^2",ratio.printed(16))
    jB = Ib*16/81
    bound(jB,79916713079549,79916713079550,14)
    require(3*jB.l>2*SCALE,"Newtonian ceiling is not a GR bound")
    print("Uniform I/(MR^2)",jB.printed(14))
    for h in (ONE/3,3*ONE/16):
        up = ceiling((h+1/h)/2)
        top = inertia(h,up)
        if h.l*4 > SCALE:
            bound(top,436085851470991,436085851470992,14)
            bound(Lb/top**2,34574012575003,34574012575004,16)
            print("Coarse B ratio at the join", (Lb/top**2).printed(16))
        else:
            bound(up,46135278,46135279,8)
        print("Upper b and Ibar at h =",h.printed(5),up.printed(14),top.printed(14))
    require(up.h*100 < 47*SCALE and inertia(h,47*ONE/100).h*1000 < 4022*SCALE, "exit")
    require(18131*1000**2*6250 > 7*4022**2*10**6, "ratio at exit")
    for A in [exact(3), 499/exact(104279).sqrt()]:
        H = A-(A*A-1).sqrt()
        c = (1-H*H)/2
        print("Vacuum tangent at A =",A.printed(9), (1/(c*c*(3-4*c))).printed(14))


if __name__ == "__main__":
    main()
