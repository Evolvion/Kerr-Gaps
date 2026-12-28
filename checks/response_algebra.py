"""Symbolic checks of the common geometry, axial response and tide/inertia ratio.

Coordinates with a vacuum square root use H as the free variable. This makes
the equalities rational identities, including the derivative of the integral U.
"""
import sympy as sp

from quad_algebra import field


def zero(expr, label):
    p, _ = sp.fraction(sp.together(expr))
    if sp.expand(p) != 0:
        raise ArithmeticError((label, sp.factor(p)))
    print("verified",label,flush=True)


def geometry():
    h,g,E,A,b,t,s,B,n,Bp,ell,ds = sp.symbols("h g E A b t s B n Bp ell ds")
    z = (1-h*h)/2
    P = h*h*g-z
    alpha = (E+P)/h**2
    Dh = (z-E)/h
    Dg = (E-z+2*P-(E+P)*g-2*g*h*Dh)/h**2
    DA = Dh*(1+g)+h*Dg
    sub = {h:A-t,g:t/(A-t)}
    zero((h*DA).subs(sub)-(A*A-1-2*t*t), "geometry")
    for sig in (1,-1):
        m = ell*(ell+1)-1+sig
        d = 2*sig-1
        y = (b+(1+sig)*h*(1+g))/h-2*sig
        Dy = (1+alpha)*y+(ell*(ell+1)-4*z)/h**2+2*sig*alpha-y*y
        Db = Dh*(y+2*sig)+h*Dy-(1+sig)*DA
        zero((h*Db).subs(sub)-(m+(d*A-4*sig*t)*b-b*b), f"axial flow {sig}")
        delta = 2*s*s-A*A+1
        H = sig*(n/B-B+d*A)-2*s-(A*A-1)/s
        K = n/B+B+2*A-(2-sig)*s
        slope = sig*(B/s-B*H/delta)
        cost = sig*(n+(d*A-4*sig*t)*B-B**2+(2*t*t-A*A+1)*slope)
        zero(cost-2*B*((t-s)**2/s+H*(s*s-t*t)/delta),f"contact cost {sig}")
        dH = sp.diff(H,A)+sp.diff(H,s)*ds+sp.diff(H,B)*slope
        zero(dH-(1+n/B**2)*B*H/delta+K/s+ds*delta/s**2,f"ceiling transport {sig}")
    G,Z = sp.symbols("G Z")
    # Dg = g(2-g), Dz = 2 z/(1+g) for the two-parameter core.
    Pc = (1-2*Z)*G-Z
    dz = 2*Z/(1+G)
    zero(sp.diff(Pc,G)*G*(2-G)+sp.diff(Pc,Z)*dz-2*Pc+(Z+dz+Pc)*G,
         "regular core pressure")
    # The pressure comparison in Appendix A.
    psi,dp = sp.symbols("psi dpsi")
    f = 1-2*Z
    u = 4*Z
    Pb,Pbp = Z*psi,psi+u*dp
    gb = (Z+Pb)/f
    Dp = u*(2-u)*(psi-1)*dp+2*psi*(psi-3+2*u)
    Jp = (8-4*u)*psi-u*(1+psi)**2
    zero((Pb-Z)*Pbp-2*Pb*(1-gb)-Z*Dp/(2*f), "pressure residual")
    zero(2*f*Pb-(Z+Pb)**2-Z*Jp/4, "pressure ceiling")
    zero((Pb-Z)*(Pbp+gb)-Z*(2*Dp+Jp)/(4*f), "pressure derivative")


def hypergeometric():
    x,y,a,ell = sp.symbols("x y a ell")
    rate = 2*x*(1-x)
    # y = F'/F for the hypergeometric function F.
    def test(p,q,aa,bb,cc,linear,constant,name):
        b = rate*(p/x-q/(1-x)+y)
        yp = (aa*bb-(cc-(aa+bb+1)*x)*y)/(x*(1-x))-y**2
        zero(rate*(sp.diff(b,x)+sp.diff(b,y)*yp)-constant-linear*b+b**2,name)
    for sig in (1,-1):
        k = 3+2*sig
        q = (ell+sig)/2
        n = ell*(ell+1)-1+sig
        # The sole algebraic relation is n=4a^2+2ka.
        a0 = (sp.sqrt(k*k+4*n)-k)/4
        test(a0,q,a0+q,a0+q+3,1+sp.Rational(k,2)+2*a0,
             4*x-k,n,f"uniform hypergeometric solution {sig}")
    p = (5-sp.sqrt(33))/4
    test(1,p,1+p,p-1,sp.Rational(5,2),1-6*x,2,"hollow limit")
    A,b = 3-4*x,sp.Symbol("b")
    t = (A+1)/2
    _,_,_,L,S = field(A,t,2*A+b,(A+1)**2)
    zero(L+6+2*b,"uniform quadrupole damping")
    zero(3*S-(224-872*x+1264*x**2-800*x**3+192*x**4)
         -b*(72-216*x+208*x**2-64*x**3)-b**2*(5-10*x+4*x**2),
         "uniform quadrupole source polynomial")


def coupling():
    A,B,Bp,Z,t,T = sp.symbols("A B Bp Z t T")
    s = 1+A
    a,N,mu = s/2,s**2,s**2/8
    da = A*A-1-2*t*t
    db = lambda b: 2+(A-4*t)*b-b*b
    dt = 4*t*t+A*T-T*T/(t*t)
    zero((db(4/s)+4*da/s**2).subs(t,A-1)+2*(7*A-5)*(A-1)/s**2,
         "upper slope at the lower geometry face")
    cost = (2*s*da/T-N*dt/T**2-2*mu*da*Z/s-mu*(db(B+Z)-Bp*da))
    cost = cost.subs(T,N/(1+mu*Z))
    ref_slope = (2-(A+2)*B-B**2)/(s*(A-3)/2)
    zero(cost.subs({t:a,Bp:ref_slope})-mu*Z*(2*B+(1-mu)*Z),
         "joint slope and tide barrier")
    w = t/a
    zero(sp.diff(cost,t)/4+w+w*(1+mu*Z)**2/s+4/(s*w**3)-mu*(B+Z-t*Bp),
         "joint contact derivative")


def exterior():
    H,b,t,T,U = sp.symbols("H b t T U")
    c = (1-H**2)/2
    V = c/H
    A = V+H
    i = (b+2*A-4*H)/(2*c**3*(b+2*A-H))
    ib = sp.diff(i,b)
    phi = 2+(A-4*V)*b-b**2
    zero(i.subs(b,2)*c**2-(1+3*H)/((1+H)*(1+2*H)),"inertia ceiling")
    zero(i.subs(b,2*H)-4/(1-3*H**4+2*H**6),"dipole free optimum")
    bk = 3*H/(1-8*c**3)-1/H
    zero(i.subs(b,bk)-4,"horizon dipole")
    zero(ib.subs(b,bk)*(bk+H*sp.diff(bk,H))-H**4*(3-2*H**2)/c**3,
         "upper rate at the horizon dipole")
    y = T/V**2
    L = (4*A-y)/(15*(V**5-U*(4*A-y)))
    AH = -H*(V*V-2*t*t)/V
    AU = V**3*(V*V-2*t*t)
    di = sp.diff(i,H)*AH+ib*(2+(A-4*t)*b-b**2)
    dL = (sp.diff(L,H)*AH+sp.diff(L,U)*AU
          +sp.diff(L,T)*(4*t*t+A*T-T*T/(t*t)))
    zero(di-(V-t)*ib*(4*b+2*(V+t)*phi/V**2),"vacuum inertia rate")
    zero(sp.diff(L,T)+(1+15*L*U)**2/(15*V**7),"tidal derivative")
    zero(dL+(V**2-t**2)*sp.diff(L,T)*(y*y*(V**2/t**2+2)-4-2*A*y),
         "vacuum tidal rate")
    # Check the unsigned lower bound for the class F crossing polynomial.
    j,l,d = sp.symbols("j lambda d")
    q = V/A
    u = 15*l*q*(1+q)**2*j**2
    b0 = 3*H/(1-2*c*j)-1/H
    bi = 6*H*c**3/(1-2*c*j)**2
    zero(ib.subs(b,b0)*bi-1,"inverse inertia derivative")
    r = A*(4-u/d)
    L0 = l*j**2/c**4
    factor = 15*l*c**3*j**2*(1-q)**2*(1+q)**4/H
    g0 = 9*(1-q*q)-18*j*(1-q)-(1+q-2*q*j)**2
    # Check the tidal and inertia terms separately to limit intermediate size.
    tidal = (3*r*r-2*A*r-4)*(d/(1-q)**2)**2/(15*V**7*L0)
    zero(tidal*factor-((36+4*q*q)*d**2-22*u*d+3*u*u),"class F tidal term")
    spin = -4*(2+(A-2*V)*b0-b0*b0)/(V**2*j/c**2*bi)
    zero(spin*factor+10*l*q*j*(1-q)*(1+q)**2*g0,"class F spin term")


if __name__ == "__main__":
    geometry()
    hypergeometric()
    coupling()
    exterior()
