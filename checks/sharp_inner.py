"""Interval certificate for the uniform-core spin quadrupole comparison.

The five polynomials checked below are quadratics in Z=b-B.  Coefficients
are closed integer intervals, with the same scale as checks/enclose.py.
The signs hold on whole boxes, including A=3 and the vacuum join.
"""
from enclose import ONE, SCALE, I, core_BQ, delta_B, log3, require


JOIN = 5*ONE/3
DK = 3*ONE/20
DL = 15*ONE/8


def join_coefficients():
    """Expand the exact exterior level at fixed A=5/3 in Z and X=N-T."""
    B, _, Q, _ = core_BQ(JOIN)
    H, V, c, N = ONE/3, 4*ONE/3, 4*ONE/9, (JOIN+1)**2
    vK = 86*ONE/9 - 15*log3()/2
    hK = 25*ONE/36 + 27*log3()/16
    delta = delta_B()
    u = B+2*JOIN-4*H
    g0 = (-1+5*delta*vK/(8*c**4))/36
    g = (1+c+5*delta*hK/(8*c**3))/(72*H*V**2)
    m = g0+g*N
    k = H/3+1/(6*V)+g*u**2
    difference = (2*JOIN+N)*H/3 + N/(6*V) + m*u**2 - Q
    require(difference.l <= 0 <= difference.h, "uniform matching")
    return k, 2*m*u, m, 2*g*u, g


def bernstein(row, width):
    """Bernstein control values on each half of [0,width]."""
    c0, c1, c2 = row
    h = c1*width/4
    q = c2*width**2/4
    return c0, c0+h, c0+2*h+q, c0+3*h+2*q, c0+4*h+4*q


def inequalities(A, initial):
    B, Bp, Q, Qp = core_BQ(A)
    s = A+1
    a, N, f = s/2, s**2, s*(A-3)/2
    width = (14-4*A)/5-B
    require(width.l > 0, "positive width")
    k0, l0, m, p, g = initial
    k, l = k0+DK*(A-JOIN), l0+DL*(A-JOIN)

    # S_Q(A,a,B+Z,N-X) = S_Q(A,a,B,N) + J*Z + K*Z^2
    #                    - X*(u0+u1*Z+u2*Z^2).
    u0 = ((2*A+B)**2-4*(A-a)**2+2)/12 + (4+8*A**2+4*A*B-B**2)/(24*a**2)
    u1 = (2*A+B)/6 + (2*A-B)/(12*a**2)
    u2 = ONE/12 - 1/(24*a**2)
    J, K = A*(2*A+B)/3+N*u1, A/6+N*u2

    # Residual at t=a is Z*D + X*G.  Use X >= N^2 Z/(8+NZ).
    D0 = (A-4)*l - 2*Q + J - f*DL
    D1 = (2*A-2+2*B)*m - l + K
    G0 = (A-2+2*B)*k + Q/a**2 - u0 + f*DK
    G1 = -4*p+2*k+l/a**2-u1
    G2 = (-A-6-2*B)*g+p+m/a**2-u2
    yield "G", bernstein((G0,G1,G2), width)
    yield "D*(8+NZ)+N^2*G", bernstein((
        8*D0+N**2*G0, 8*D1+N*D0+N**2*G1, N*D1+N**2*G2), width)

    # Residual difference from t=a is
    # (a-t)*[-(a+t)*R2-R1+(a+t)*T*Jm/(a^2 t^2)].
    Jm = ((4+8*A**2+4*A*B-B**2)/24-Q+N*k,
          (4*A-2*B)/24-l+N*p, -ONE/24-m+N*g)
    yield "Jm", bernstein(Jm, width)

    # The next two quadratics are affine in T.
    for T in (0, N):
        X = N-T
        h0,h1,h2 = Q-k*X, l-p*X, m-g*X
        R2 = (-(2*A+T)/3+2*(Qp-DK*X-Bp*h1-2*s*k)-4*k,
              2*DL-4*(s+1)*p-4*Bp*h2, -4*(s+1)*g)
        R1 = (-4*h0+4*B*h1+(4*A**2+4+2*A*T)/3, 8*B*h2, 4*h2)
        yield "-R2", bernstein(tuple(-v for v in R2), width)
        lower = tuple(-(a+A-1)*x-y for x,y in zip(R2,R1))
        yield "-(a+A-1)R2-R1", bernstein(lower, width)


def certify(n):
    initial = join_coefficients()
    minima = {}
    for j in range(n):
        A = I((5*n+4*j)*SCALE//(3*n), -(-(5*n+4*j+4)*SCALE//(3*n)))
        for key, values in inequalities(A, initial):
            low = min(value.l for value in values)
            minima[key] = min(minima.get(key,low),low)
    return minima


if __name__ == "__main__":
    minima = certify(1024)
    lower_hundredths = {
        "G": 13, "D*(8+NZ)+N^2*G": 390, "Jm": 90,
        "-R2": 190, "-(a+A-1)R2-R1": 17,
    }
    for key, bound in lower_hundredths.items():
        low = minima[key]
        require(low*100 > bound*SCALE, key)
        print(key, ">", str(bound)+"/100")
