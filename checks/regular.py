"""Independent, floating-point shooting on regular stars.

The proof evolves b,T,Q_p. This check instead evolves both Hartle metric
pairs and the original axial metric slopes in areal radius. No imports from
the proof code. Fixed-step RK4 is used only for diagnostics and the figure.
"""
from math import ceil, exp, fsum, isfinite, log, sqrt


def step(rhs,x,y,dx):
    def shift(k,f):
        return tuple(v+f*r for v,r in zip(y,k))
    a = rhs(x,y)
    b = rhs(x+dx/2,shift(a,dx/2))
    c = rhs(x+dx/2,shift(b,dx/2))
    d = rhs(x+dx,shift(c,dx))
    return tuple(v+dx*(i+2*j+2*k+l)/6 for v,i,j,k,l in zip(y,a,b,c,d))


def integrate(rhs,y,x0,x1,n):
    dx = (x1-x0)/n
    for j in range(n):
        y = step(rhs,x0+j*dx,y,dx)
    return y


def rates(h,g,alpha,Y,z=None):
    """d/d log r of eta, h_e/r^2, -v_e/(s r^2), h2/N, v2/(s N), y+, y-."""
    eta,u,v,a,b,yp,ym = Y
    f = h*h
    s = f*g
    if z is None:
        z = (1-h)*(1+h)/2
    P = s-z
    q = (alpha*f+2*P)/s
    dlogN = 2-2*alpha+2*eta
    dlogs = q-1-alpha
    m,n = 2*alpha/3, eta*eta/6
    return (alpha*(4+eta)-eta*(eta+3),
            (q-4-2*g)*u+2*v, 2*u/f-(2+dlogs)*v,
            (q-2-2*g-dlogN)*a-2*b+g*(m+n)+(m-n)/(2*s),
            -2*a/f+(1+g)*(m+n)/s-(dlogN+dlogs)*b,
            2+4/f+(1+alpha-yp)*yp+2*alpha,
            2+4/f+(1+alpha-ym)*ym-2*alpha)


def mag(c,y):
    # Decaying ell=2 solution and its weighted derivative.
    x = 2*c
    terms = [1.]
    for n in range(1,6000):
        terms.append(terms[-1]*x*(n+3)/(n+5))
        if n*terms[-1]<1.e-19:
            break
    return ((y-3)*(1-x)-x)/(c**5*fsum((y+2+n)*t for n,t in enumerate(terms)))


def match(h,Y):
    eta,u,v,a,b,yp,ym = Y
    c = (1-h*h)/2
    x = (1-c)/c
    d = x*x-1
    logterm = -2*log(h)
    hK = 1.5*d*logterm-3*x+2*x/d
    vK = -3*x*logterm+(3*x*x-1)/d+3
    # Match the two pairs once, at the true surface.
    B = c*(b+a*v/u)
    D = vK+c*(v/u)*hK
    I = eta/(6+2*eta)/c**3
    Lam = 8*(2*c*(1-c)-h*h*c*(v/u))/(15*c*c*D)
    Q = 1+8*c**4/(5*D)*(36*B/eta**2+1-(v/u)*(1+c))
    return c,I,Lam,Q,mag(c,yp),mag(c,ym)


def core(e,kind,dx):
    # Keep z explicitly in the r -> 0 expansion to avoid loss in 1-h.
    def geometry(x):
        r2 = exp(2*x)
        if kind == 'uniform':
            z = r2/2
            h = sqrt(1-r2)
            g = r2/(h*(e+r2/(1+h)))
            E = 3*z
        else:
            z = e*r2*((e+3)/(e+3*r2))**(2/3)/2
            h = sqrt(1-2*z)
            g = 2*r2/(e+r2)
            E = z*(1+2/(1+g))
        return h,g,(E-z)/(h*h)+g,z

    def rhs(x,Y):
        h,g,alpha,z = geometry(x)
        return rates(h,g,alpha,Y,z)
    stop = log(1-((1+e)/3)**2)/2 if kind == 'uniform' else 0
    start = min(stop-10,log(e)/2-10)
    h,g,alpha,z = geometry(start)
    Y = (0.,1.,.5,0.,alpha/(6*g*h*h),3.,3.)
    Y = integrate(rhs,Y,start,stop,ceil((stop-start)/dx))
    return geometry(stop)[0],Y


def uniform(e,dx=0.002):
    h,Y = core(e,'uniform',dx)
    return match(h,Y)


def K(s,A,mode):
    if mode == 'trial':
        return 3*s-2.1
    ell,sig = mode
    n = ell*(ell+1)-1+sig
    d = 2*s+(A*A-1)/s-(2-sig)*A
    return sqrt(d*d+4*n)+2*A-(2-sig)*s


def shell(e,mode,dx=0.002,n=640):
    h,Y = core(e,'free',dx)
    initial = 2/(3+e)
    def rates_tau(A,Y,w,dw):
        h = A*(1-w)
        g = w/(1-w)
        dA = (A*A*(1-2*w*w)-1)/A
        dh = (1-w)*dA-A*dw
        alpha = g-A*dh/(h*h)
        if h<=0 or alpha*h*h < (A*A*(1-w*w)-1)/2:
            raise ArithmeticError("shell sign")
        return (dA,)+tuple((1-w)*r for r in rates(h,g,alpha,Y))

    def ramp(x,state):
        w = initial+(2/3-initial)*(x/e)
        return rates_tau(state[0],state[1:],w,2/(3*(3+e)))

    state = integrate(ramp,(h/(1-initial),)+Y,0.,e,16)
    state = (3.,)+state
    def outer(s,state):
        ref,A,*Y = state
        dtau = ref/(s*K(s,ref,mode))
        da = (ref*ref-1-2*s*s)/ref
        w = s/ref
        dw = (1/dtau-w*da)/ref
        return (da*dtau,)+tuple(dtau*r for r in rates_tau(A,Y,w,dw))

    def still_fluid(s,state):
        return state[1]**2*(1-(s/state[0])**2)>1
    ds = 1/n
    for j in range(n):
        s = 2+j/n
        test = step(outer,s,state,ds)
        if not still_fluid(s+ds,test):
            break
        state = test
    else:
        raise ArithmeticError("no exit")
    lo,hi = 0.,ds
    for _ in range(50):
        mid = (lo+hi)/2
        test = step(outer,s,state,mid)
        if still_fluid(s+mid,test):
            lo = mid
        else:
            hi = mid
    ref,A,*Y = step(outer,s,state,lo)
    return match(A*(1-(s+lo)/ref),Y)


def test():
    # The paper's limits are used for diagnostics, never to drive an ODE.
    targets = {
        'uniform': (4/9,4.045783599652,.065749700457,1.021242052548,
                    .073794716712,-.537746674781),
        'trial': (.483366571479,4.011921316134,.018131576508,1.006373410391,None,None),
        (1,1): (.484107396735,4.011902001005,None,None,None,None),
        (2,1): (.484228857638,None,None,None,.017048685171,None),
        (2,-1): (.482210609821,None,None,None,None,-.376650566764),
    }
    # The filled point in Fig. 1(a) has e = 3 h_R - 1 = 1/2.
    # Here p(0)/density = (1-h_R)/e = 1 and C = 3/8.
    coarse, fine = uniform(.5,.003), uniform(.5,.0015)
    c, Q = fine[0], fine[3]
    if not (abs(c-3/8) < 1e-14 and abs(Q-coarse[3]) < 1e-9
            and 1.27725 < Q < 1.27735 and 27.65 < 100*(Q-1) < 27.75):
        raise ArithmeticError(("uniform pressure benchmark",coarse,fine))
    print(f"Uniform p_c = density, C = {c:.3f}, Qbar = {Q:.10f}, excess = {100*(Q-1):.1f}%")

    print("control, epsilon, C, Ibar, Lambda, Qbar, S+, S-")
    def solve(mode,e,refine):
        if mode == "uniform":
            values = uniform(e,0.0005/refine)
        else:
            values = shell(e,mode,0.001/refine,1280*refine)
        if not all(map(isfinite,values)):
            raise ArithmeticError(("nonfinite",mode,e))
        c,I,Lam,Q,sp,sm = values
        # These are diagnostic comparisons to rounded values, not enclosures.
        if min(I-4,Lam,Q-1.0063,Q-1-Lam/I**2-.0045,sp,-sm)<=0:
            raise ArithmeticError(("response",mode,e))
        if mode == "uniform":
            if I*c*c<=2/3:
                raise ArithmeticError("uniform counterexample to the Newtonian ceiling")
            if min(I-targets[mode][1],Lam-targets[mode][2],Q-targets[mode][3],
                   sp-targets[mode][4],targets[mode][5]-sm)<=0:
                raise ArithmeticError(("resolve the uniform limit",mode,e))
        return values

    for mode,target in targets.items():
        for e in (1e-3,1e-6,1e-9):
            y = solve(mode,e,1)
            print(mode,e,*(f"{v:.10f}" for v in y))
        z = solve(mode,e,2)
        if max(abs(x-v) for x,v in zip(z,target) if v is not None)>3e-9:
            raise ArithmeticError(("limit",mode,z))
        if max(abs(x-v) for x,v in zip(y,z))>1.e-10:
            raise ArithmeticError(("resolution",mode,z))
    print("Regular-star diagnostics passed. Floating point only.")


if __name__ == "__main__":
    test()
