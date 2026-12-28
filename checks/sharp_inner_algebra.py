"""Direct symbolic verification of the sharp inner comparison coefficients."""
import sympy as sp

from quad_algebra import field, zero


def verify_inner():
    A,B,Q,Bp,Qp,Z,X,t,k,l,m,p,g,DK,DL=sp.symbols(
        'A B Q Bp Qp Z X t k l m p g DK DL')
    s=A+1
    a,N,f=s/2,s**2,s*(A-3)/2
    b=B+Z
    W=2*A+b
    T=N-X
    P=Q+l*Z+m*Z**2-(k+p*Z+g*Z**2)*X
    da,dw,dt,L,S=field(A,t,W,T)
    dz=dw-2*da-Bp*da
    dx=2*s*da-dt
    flow=(Qp+DL*Z-DK*X)*da+sp.diff(P,Z)*dz+sp.diff(P,X)*dx
    R=L*P+S-flow
    Ra=R.subs(t,a)
    Sref=field(A,a,2*A+B,N)[4]
    # Expression at the reference input.
    u0=((2*A+B)**2-4*(A-a)**2+2)/12+(4+8*A**2+4*A*B-B**2)/(24*a**2)
    u1=(2*A+B)/6+(2*A-B)/(12*a**2)
    u2=sp.Rational(1,12)-1/(24*a**2)
    J,K=A*(2*A+B)/3+N*u1,A/6+N*u2
    D0=(A-4)*l-2*Q+J-f*DL
    D1=(2*A-2+2*B)*m-l+K
    G0=(A-2+2*B)*k+Q/a**2-u0+f*DK
    G1=-4*p+2*k+l/a**2-u1
    G2=(-A-6-2*B)*g+p+m/a**2-u2
    D=D0+D1*Z
    G=G0+G1*Z+G2*Z**2
    zero((Ra-Z*D-X*G).subs({
        Bp:(2-(A+2)*B-B**2)/f,
        Qp:(-(6+2*B)*Q+Sref)/f}), "R(a)=Z D + X G")
    # Change of input.
    Jm=((4+8*A**2+4*A*B-B**2)/24-Q+N*k
        +Z*((4*A-2*B)/24-l+N*p)+Z**2*(-sp.Rational(1,24)-m+N*g))
    h0,h1,h2=Q-k*X,l-p*X,m-g*X
    R2=(-(2*A+T)/3+2*(Qp-DK*X-Bp*h1-2*s*k)-4*k
        +Z*(2*DL-4*(s+1)*p-4*Bp*h2)-Z**2*4*(s+1)*g)
    R1=-4*h0+4*B*h1+(4*A**2+4+2*A*T)/3+8*B*h2*Z+4*h2*Z**2
    zero(R-Ra-(a-t)*(-(a+t)*R2-R1+(a+t)*T*Jm/(a**2*t**2)),
        "R(t)-R(a)")


if __name__ == "__main__":
    verify_inner()
