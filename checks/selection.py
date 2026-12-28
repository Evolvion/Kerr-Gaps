"""Exact local variation test for simultaneous minimization. Requires SymPy.

Form the sensitivity to an interior variation of t, transported back to
the initial point. Check the first four derivative columns over Q(sqrt(33)).
The roots of the stationary response equation are never estimated numerically.
"""
import sympy as sp

A,b,T,p,s,v,a,d,x,u = sp.symbols("A b T p s v a d x u")
r = sp.sqrt(33)
b0 = (r-5)/2
p0 = sp.Rational(659,96)+31*r/32
start = {A:3,b:b0,T:16,p:p0,s:2}
state = [A,b,T,p]


def require(test, name):
    if not test:
        raise ArithmeticError(name)


def value(M):
    return M.xreplace(start).applyfunc(sp.expand)


def exceptional_normals(f,jac):
    """Check the two transported normals using zero-based component indices."""
    Y = sp.Symbol("Y")
    j = 2*s**2/(A**2-1)
    eye = sp.eye(4)
    fs = f.diff(s)
    for i,ri,contact,initial in (
        (1,b/s,b*(2/b-b+A-2*s-(A**2-1)/s),b0/2),
        (2,-2-T**2/(2*s**4),(A**2-1)*(4+j*A*Y-(2*j-1)*Y**2)/2,-10),
    ):
        n = eye[i,:]-ri*eye[0,:]
        require(sp.cancel((n*fs)[0])==0,"normal annihilates control derivative")
        require(sp.cancel((n*f)[0].subs(T,s**2*Y)-contact)==0,"free contact")
        # Differentiating f_i = r_i f_0 along the arc gives this rate of r_i.
        dri = jac[i,0]+ri*(jac[i,i]-jac[0,0])
        residual = -dri*eye[0,:]+n*jac-jac[i,i]*n
        require(residual.applyfunc(sp.cancel)==sp.zeros(1,4),"normal transport")
        require(value(n)==eye[i,:]-initial*eye[0,:],"initial covector")


def derivatives():
    W,h = b+2*A,A-s
    S = (A*(W**2-4*h*h-4)/6+4*s/3+T*(W**2-4*h*h+2)/12
         +T*(4-4*A**2+8*A*W-W**2)/(24*s**2))
    L = 2*A+4*h-2*W-T/s**2
    f = sp.Matrix([A*A-1-2*s*s,2+(A-4*s)*b-b*b,
                   4*s*s+A*T-T*T/s**2,L*p+S])
    require(value(f)==sp.zeros(4,1),"stationary core")
    jac = f.jacobian(state)
    exceptional_normals(f,jac)
    J,Js,Jss = (value(jac.diff(s,k)) for k in range(3))
    F,F1,F2,F3 = (value(f.diff(s,k)) for k in range(1,5))
    Jy = value(sum((jac.diff(z)*dz for z,dz in zip(state,F)),sp.zeros(4)))
    # Along y'=f, y'(0)=0, y''(0)=v F; third derivative below.
    Y3 = a*F+v*v*F1+v*J*F
    # Derivatives of f_s along the reference, before multiplying by Phi.
    U1 = v*F1
    U2 = v*v*F2+a*F1+v*Js*F
    U3 = v**3*F3+3*v*a*F2+d*F1+3*v**2*Jss*F+Js*Y3
    # H1, H2 and H3 are derivatives of Phi, with Phi' = -Phi J and Phi(0)=Id.
    H1 = -J
    H2 = J**2-v*Js
    H3 = -J**3+v*(Js*J+2*J*Js)-v*v*Jss-a*Js-v*Jy
    columns = (F,H1*F+U1,H2*F+2*H1*U1+U2,
               H3*F+3*H2*U1+3*H1*U2+U3)
    return sp.Matrix.hstack(*columns).applyfunc(sp.expand)


def speed(mode):
    # Compute v=s', a=s'', d=s''' from s'=s K(A,s) at A=3,s=2.
    if mode in (1,-1):
        # x is the positive square root in K at the initial point.
        q = 2+3*mode
        k,ks,kss,ka = x+2+2*mode, mode-2, 2*q/x, 2+(1+mode)*q/x
    else:
        # x=ell+2. Implicit differentiation of (2j-1)y^2-jAy-lambda=0.
        ys = -(2*x*x-3*x)/(2*x-3)
        yss = -((2*x*x-3*x)/2+2*(4*x-3)*ys+2*ys**2)/(2*x-3)
        ya = (x+sp.Rational(3,4)*(2*x*x-3*x))/(2*x-3)
        k = x-1/(4*x)
        ks = 2*x+ys-1/(4*x)+ys/(4*x*x)-sp.Rational(3,2)
        kss = (x+4*ys+yss-1/(8*x)+ys/(2*x*x)+yss/(4*x*x)
               -ys**2/(2*x**3)-sp.Rational(3,4))
        ka = -3*x/2+ya+3/(16*x)+ya/(4*x*x)+sp.Rational(9,8)
    vel = 2*k
    acc = vel*(k+2*ks)
    jerk = vel**2*(2*ks+2*kss)+acc*(k+2*ks)-16*vel*ka
    return {v:sp.cancel(vel),a:sp.cancel(acc),d:sp.cancel(jerk)}


def positive(z):
    # Pure rational comparisons in the quadratic number field.
    z = sp.expand(z)
    p,q = z.as_coeff_Add()[0],z.coeff(r)
    require(p.is_Rational and q.is_Rational and sp.expand(z-p-q*r)==0,"field")
    if p >= 0 and q >= 0:
        return bool(p>0 or q>0)
    if p<=0 and q<=0:
        return False
    return bool(p*p>33*q*q if p>0 else p*p<33*q*q)


def signs(poly,degree,sign,label):
    row = sp.Poly(sp.cancel(poly),u)
    require(row.degree()==degree and all(positive(sign*z) for z in row.all_coeffs()),label)
    print(label,degree+1,"strictly",("positive" if sign==1 else "negative"),"coefficients")


def verify():
    C = derivatives()
    determinant = sp.expand(C.det(method="berkowitz"))
    for mode,x0,name in [(1,7,"static"),(-1,22,"irrotational"),(0,5,"electric")]:
        sub = speed(mode)
        P = sp.cancel(determinant.xreplace(sub)*(x**5 if mode==0 else 1))
        signs(P.subs(x,u+x0),10 if mode==0 else 5,-1,name)
        if mode==-1:
            signs((1+u)**5*P.subs(x,(4+21*u)/(1+u)),5,1,name+" low orders")
            continue
        M = C.xreplace(sub).subs(x,r if mode==1 else 4).applyfunc(sp.expand)
        row = 1 if mode==1 else 2
        ratio = b0/2 if mode==1 else -10
        require((M[row,:]-ratio*M[0,:]).applyfunc(sp.expand)==sp.zeros(1,4),"exception relation")
        minor = M.extract([0,3-row,3],[0,1,2]).det()
        expected = (-(sp.Rational(11313952,3)+327584*r) if mode==1 else
                    (112632177-19955425*r)/256)
        require(sp.expand(minor-expected)==0 and positive(-minor),"exception minor")
        print(name,"exception, first-three-column minor",sp.expand(minor))


if __name__ == "__main__":
    verify()
