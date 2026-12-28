"""A regularizable trial for the unrestricted spin quadrupole infimum.

Dyadic Taylor bounds on the arc d/dtau = (s K(s)/A) d/ds, K(s)=3s-21/10. Only stdlib.
"""
from enclose import (SCALE, I, ZERO, ONE, exact, require, coef, radius, hull,
                     core_BQ, inertia, bound, thickness)


def jets(s0,state,order):
    """Series in t-s0. The scaled derivative hD = t K(t) d/dt."""
    # The next coefficient of each field is obtained by matching rates.
    s = [s0,ONE]
    ss = [s0*s0,2*s0,ONE]
    D = [3*ss[k]-(21*coef(s,[ONE],k))/10 for k in range(3)]
    a,b,T,P,L = [[v] for v in state]
    R, U, P1, T2, term, Ap, Bp, Tp, Pp, Lp = ([] for _ in range(10))
    for k in range(order):
        ak,bk,Tk,Pk = a[k],b[k],T[k],P[k]
        sk = s[k] if k <= 1 else ZERO
        s2 = ss[k] if k <= 2 else ZERO
        const = ONE if k == 0 else ZERO
        A2 = coef(a,a,k)
        AB = coef(a,b,k)
        BB = coef(b,b,k)
        # R = W^2 - 4 h^2, U = 4 - 4 A^2 + 8 A W - W^2.
        R.append(4*AB+BB+8*coef(a,s,k)-4*s2)
        U.append(4*const+8*A2+4*AB-BB)
        # Terms divided by t² in the T and Qp rates.
        T2.append((coef(T,T,k)-coef(ss,T2,k))/ss[0])
        term.append(((coef(T,U,k)/24-coef(T,P,k))-coef(ss,term,k))/ss[0])
        P1.append(2*ak-4*sk-2*bk)
        da = A2-const-2*s2
        db = 2*const+AB-4*coef(b,s,k)-BB
        dT = 4*s2+coef(a,T,k)-T2[k]
        dP = (coef(P1,P,k)+(coef(a,R,k)-4*ak)/6+4*sk/3
              +(coef(T,R,k)+2*Tk)/12+term[k])
        for y,yp,rate in zip((a,b,T,P,L),(Ap,Bp,Tp,Pp,Lp),(da,db,dT,dP,ak-sk)):
            yp.append((rate-coef(D,yp,k))/D[0])
            y.append(yp[k]/(k+1))
    return a,b,T,P,L


def step(s,state,ds,n):
    X = s+hull(ZERO,ds)
    box = [v+radius(l*ds) for v,l in zip(state,[2,1,6,12,1])]
    for y,J,p in zip(state,box,jets(X,box,1)):
        require((y+hull(ZERO,ds)*p[1]).inside(J), "trial tube")
    pol = jets(s,state,n-1)
    for p,r in zip(pol,jets(X,box,n)):
        p.append(r[n])

    def value(x):
        result = []
        for p in pol:
            acc = p[-1]
            for t in reversed(p[:-1]):
                acc = acc*x+t
            result.append(acc)
        return result
    return value


def log_atanh(x):
    require(x.l>0 and x.h*100<71*SCALE, "atanh input")
    t, y = x, ZERO
    for j in range(180):
        y += t/(2*j+1)
        t = t*x*x
    return 2*(y+I(0,3*t.h))


def event(s,y):
    return y[0]**2-s*s-1


def trial(N,n):
    b,_,p,_ = core_BQ(3*ONE)
    y = (exact(3),b,exact(16),p,ZERO)
    s,ds = 2*ONE,ONE/N
    for _ in range(N):
        value = step(s,y,ds,n)
        yn = value(ds)
        f = event(s+ds,yn)
        if f.h<0:
            break
        require(f.l>0, "event sign")
        s,y = s+ds,yn
    else:
        raise ArithmeticError("trial does not reach vacuum")
    lo,hi = ZERO,ds
    for _ in range(100):
        m = (lo+hi)/2
        f = event(s+m,value(m))
        if f.l>0:
            lo = m
        elif f.h<0:
            hi = m
        else:
            break
    require(event(s+lo,value(lo)).l>0 and event(s+hi,value(hi)).h<0, "root bracket")
    x = hull(lo,hi)
    A,b,T,P,L = value(x)
    t = s+x
    return match(A,b,T,P,t)+(thickness(L),)


def match(A,b,T,P,t):
    h = A-t
    W = b+2*A
    c = (1-h*h)/2
    xi = (1-c)/c
    d = xi*xi-1
    log = 2*log_atanh((1-h)/(1+h))
    vK = -3*xi*log+(3*xi*xi-1)/d+3
    hK = 3*d*log/2-3*xi+2*xi/d
    tv = T/(2*h*t*t)
    F = (2*A+T)*h/3+T/(6*t)
    D = vK+c*tv*hK
    Q = 1+8*c**4/(5*D)*(36*(P-F)/(W-4*h)**2+1-tv*(1+c))
    Lam = 8*c*(2*(1-c)-h*h*tv)/(15*c*c*D)
    return c, inertia(h,b), Lam, Q


def main():
    a,b = trial(32,18),trial(64,20)
    for label,x,y in zip(["C","Ibar","Lambda","Qbar","shell fraction"],a,b):
        require(max(x.l,y.l)<=min(x.h,y.h),"trial mesh consistency")
        print(label,y.printed(14))
    B,_,Q,_ = core_BQ(3*ONE)
    ceiling = match(3*ONE,B,16*ONE,Q,exact(8).sqrt())
    print("Maximum compactness limit",*(y.printed(14) for y in ceiling))
    bound(ceiling[3],1006412618404,1006412618405,12)
    require(ceiling[3].l > b[3].h,"ceiling spin separation")
    bound(b[0],48336657147916,48336657147917,14)
    bound(b[3],100637341039157,100637341039158,14)
    print("Trial ratio", (b[2]/b[1]**2).printed(13))
    bound(b[4],3835896212726,3835896212727,14)
    for data in (a,b):
        bound(data[3],10063734,10063735,7)
        bound(data[2]/data[1]**2,1126,1127,6)


if __name__ == "__main__":
    main()
