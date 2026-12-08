"""Exact algebraic checks for Appendix A of the paper. Run with python -B (not -O)."""

from itertools import product

import sympy as sp


def ident(expr):
    if sp.cancel(expr) != 0:
        raise AssertionError(sp.factor(expr))


def cone_positive(expr):
    """Numerator and denominator have nonnegative coefficients on an open orthant."""
    num, den = sp.fraction(sp.cancel(expr))
    for poly in (num, den):
        generators = sorted(poly.free_symbols, key=str)
        coeff = sp.Poly(poly, *generators).coeffs() if generators else [poly]
        if min(coeff) < 0 or max(coeff) <= 0:
            raise AssertionError(poly)


def partition():
    # Order ranks: translating/compressing the finitely many DISTINCT values
    # to consecutive integers preserves every comparison, including equalities.
    # (d vs 0,S,B) gives seven cells; the interior refinements only test signs.
    rows = set()
    count = 0
    orders = {(s, eta, xi, one) for s, eta, xi, one in product(range(4), repeat=4)
              if s < one and eta < xi
              and set((s, eta, xi, one)) == set(range(max(s, one, eta, xi) + 1))}
    for d, k, delta, H, T in product(range(-1, 6), *([(-1, 0, 1)] * 4)):
        inner = d in (1, 3)  # heights 0,2,4 and their gaps
        for s, eta, xi, one in orders:
            real = inner and k > 0 and delta > 0
            transport = inner and k < 0
            tests = [
                inner and k > 0 and delta <= 0,
                real and xi <= s,
                real and eta <= s < xi,
                real and s < eta and one <= eta,
                real and s < eta < xi < one,
                real and s < eta < one <= xi,
                inner and k == 0,
                transport and H > 0,
                transport and H <= 0 and T > 0,
                transport and H <= 0 and T <= 0,
                d in (0, 2, 4),
                d < 0 or d > 4,
            ]
            assert sum(tests) == 1
            rows.add(tests.index(True) + 1)
            count += 1
    assert rows == set(range(1, 13))
    print(f"Case division: {count} order/sign combinations (with redundant refinements), each in exactly one of 12 cases")


def coordinates():
    x, y, q, S, B, c, d = sp.symbols("x y q S B c d")
    b = d + q*c - S - B
    e = (-S*B - d*b)/q
    E = e + c*d
    P, Q = -q*x + b*y + y**2, (d-y)*x + e*y + c*y**2
    F = y*(y-S)*(y-B)
    ident(q*E - (d-S)*(B-d))
    ident(q*Q.subs(x, y*(b+y)/q) + F)
    ident((b-d-q*c)**2-4*(-q*e-d*b)-(B-S)**2)
    # Conversely L^2-4D=Delta and D>0 force |L|>sqrt(Delta);
    # S=2D/(-L+sqrt(Delta)), B=(-L+sqrt(Delta))/2 under L<0.
    gap = sp.Symbol("gap")
    for expr in (F.diff(y).subs(y,0), -F.diff(y).subs(y,S), F.diff(y).subs(y,B)):
        cone_positive(expr.subs(B,S+gap))
    # dE has exactly the three advertised zeroes. Each open cell
    # is parametrized by the positive consecutive gaps in {0,d,S,B}.
    i,j,t = sp.symbols("i j t")
    for slow, saddle, upper, sign in ((-i,j,j+t,1), (i,i+j,i+j+t,-1),
                                      (i+j,i,i+j+t,1), (i+j+t,i,i+j,-1)):
        cone_positive((sign*d*E).subs({d:slow,S:saddle,B:upper}))
    for slow in (0,S,B):
        ident((d*E).subs(d,slow))
    det = P.diff(x)*Q.diff(y)-P.diff(y)*Q.diff(x)
    ident(det.subs(x, y*(b+y)/q) - F.diff(y))
    V = Q/(y-d)
    gain = c*(y-d)-q-d*E/(y-d)
    ident(V.diff(x)*P + V.diff(y)*Q + F/(y-d)-gain*V)
    X, Y = sp.symbols("X Y")
    trans = {y: B-Y, x: X+B*(b+B)/q}
    ident(P.subs(trans) - (-q*X + (-b-2*B)*Y + Y**2))
    ident(-Q.subs(trans) - ((B-d-Y)*X +
                            (e+2*c*B-B*(b+B)/q)*Y-c*Y**2))
    A, l, h, r = sp.symbols("A l h r")
    for sign, base, saddle, high in [(1,r,r+l,r+h), (-1,h,h-l,h+r)]:
        sub = {d:base, S:saddle, B:high, y:base+sign*A}
        w0 = r*l*h/q
        ident((F/(y-d)).subs(sub) - (A-h)*(A-l)*(A+r)/A)
        ident(gain.subs(sub) - (sign*c*A-q+w0/A))
        ident(gain.subs(sub).subs(A,-A) - (-sign*c*A-q-w0/A))
    # Direct cone coordinates r,l,h-l,q,A are strictly positive.
    t = sp.Symbol("t")
    for value in (r*l*(l+t)/q, l/(l+t), 1-l/(l+t), r/(l+t),
                  q/(l+t), r*l/(q*(l+t))):
        cone_positive(value)
    z, k = sp.symbols("z k")
    s,j,m,w = l/h,r/h,q/h,r*l/(q*h)
    ident(m*w-s*j)
    ident(((A-h)*(A-l)*(A+r)/A/(h*A)).subs(A,h*z) -
          (z-1)*(z-s)*(z+j)/z**2)
    ident(((k*A-q+w0/A)/A).subs(A,h*z) - (k*z**2-m*z+w)/z**2)
    for slow, side, focus, other in ((0,1,B,S),(S,1,B,0),
                                     (S,-1,0,B),(B,-1,0,S)):
        zf, zo = side*(focus-slow), side*(other-slow)
        ident((F/(y-d)).subs({y:slow+side*z,d:slow}) - (z-zf)*(z-zo))
        for value in (zf,zf-zo):
            cone_positive(sp.sympify(value).subs(B,S+t))
    # P7 (remark): trace and determinant at the inner equilibrium, d>B.
    b0, U, V0 = sp.symbols("b0 U V0")  # U=sqrt(B), V0=sqrt(B-S)
    at_B = {x:B*(b+B)/q, y:B}
    trace = (P.diff(x) + Q.diff(y)).subs(at_B)
    ident(trace - (-c*(d-B)-q-d*(d-S)/q))
    outer = {d:U**2+b0, B:U**2, S:U**2-V0**2}
    ident(det.subs(at_B).subs(outer) - (U*V0)**2)
    ident(-q*(trace.subs(outer)+2*U*V0)
          - ((q-b0-U*V0)**2+b0*(U-V0)**2+(2+c)*b0*q))
    print("Section 2, coordinate changes, invariant line, case 12 inner node: OK")


def energy_and_strip():
    u,v = sp.symbols("u v")
    J,b,g = [sp.Function(name)(u) for name in ("J","b","g")]
    ident(b + (-J.diff(u)*v+J*b)*v-J*(-g+b*v) -
          (b+J*g-J.diff(u)*v**2))
    p,n,f,G = sp.symbols("p n f G")
    width, area = p+n, (p*p-n*n)/2
    def dx(expr):
        return expr.diff(p)*(-f-G/p) + expr.diff(n)*(f-G/n)
    ident(dx(width) + G*width/(p*n))
    ident(dx(area) + f*width)
    ident(width**2/4-area**2/width**2 - p*n)
    A,t = sp.symbols("A t")
    cone_positive(sp.diff(A**2/4-t**2/A**2, A))
    # Turn expansions p,n ~ sqrt(2 |g| distance):
    # write |g|=2a², distance=b². ∫ |f| S dx ~ 8 |f| a b³/3.
    a,b,F = sp.symbols("a b F")
    ident((4*a*b)**3/(8*F*a*b**3/3)-12*(2*a**2)/F)
    z,root,focus,gap,sep = sp.symbols("z root focus gap sep")
    W,dW,C = sp.symbols("W dW C")
    ratio = (z-focus)/(z-root)
    hz = dW*ratio + W*sp.diff(ratio,z)
    for point in (root-gap, root+sep+gap):
        cone_positive(hz.subs({focus:root+sep,z:point}))
    ident(C*(z-root)-C*(z-focus)-C*(focus-root))
    # At x0 (z=root), t_x=-f*A has a simple zero.  The coefficient
    # of (x-x0)^2 in t_*-t is -t_xx(x0)/2, strictly positive.
    x = sp.Symbol("x")
    height = sp.Function("z")(x)
    density = sp.Function("C")
    orbit_width = sp.Function("width")(x)
    drag = density(height)*(height-root)
    # Differentiate before evaluating z(x0)=root; z'(x0) is independent.
    dz = sp.Symbol("dz")
    at_root = {height.diff(x):dz, height:root}
    ident(drag.diff(x).xreplace(at_root) - density(root)*dz)
    coeff = sp.diff(drag*orbit_width,x).xreplace(at_root)/2
    expected = density(root)*dz*orbit_width/2
    ident(coeff-expected)
    cone_positive(expected.xreplace({density(root):C, orbit_width:A}))
    print("Lemmas 3.1, 3.2: density, paired widths, turning limits and endpoint expansion: OK")


def standard_and_outer():
    z,k,m,w,eta,xi,s,j,a,b,d,q,nu = sp.symbols("z k m w eta xi s j a b d q nu")
    U,V,T,L = sp.symbols("U V T L")  # positive ordered gaps
    ident(4*k*(k*z*z-m*z+w)-(2*k*z-m)**2+(m*m-4*k*w))
    ident((k*z*z-m*z+w).subs({m:k*(eta+xi),w:k*eta*xi})-k*(z-eta)*(z-xi))
    # m>sqrt(delta) since m²-delta=4kw>0; eta=2w/(m+sqrt(delta)).
    for expr in (4*k*w, 2*w/(m+T), (m+T)/(2*k), T/k):
        cone_positive(expr)
    for off in (0, V):
        cone_positive((k*(z-eta)*(z-xi)).subs({z:eta+L+off+U,xi:eta+L}))
    W=(z-s)*(z+j)/(k*(z-eta))
    for off in (0, V):
        subs = {s:eta+off,z:eta+off+U}
        for expr in (W, W.diff(z), k*(z-eta)/z**2):
            cone_positive(expr.subs(subs))
    chart = (z-1)*(z-s)*(z+j)/z**2
    ident(k*(z-eta)/z**2*W*(z-1)-chart)
    gain=k*z-m+w/z
    t=(w-k)/((1-s)*(1+j))
    bracket=k-w/z+t*(1-s/z)*(z+j)
    ident(bracket.subs(z,1))
    ident(gain+t*(z-1)*(z-s)*(z+j)/z-gain.subs(z,1)-(z-1)*bracket)
    ident(bracket.diff(z)-w/z**2-t*(1+s*j/z**2))
    for off in (0,V):
        cone_positive((eta*xi-1).subs({eta:1+off,xi:1+off+U}))
        ident(((1-eta)*(1-xi)).subs({eta:1+off,xi:1+off+U})-off*(off+U))
    for expr in (k*z+q+w/z, (z-s)*(z+j)/q, (2*z+j-s)/q, q/z):
        cone_positive(expr.subs(z,s+U))
    ident(q/z*(z-w/q) - (q-w/z))
    ident(q/z*((z-s)*(z+j)/q)*(z-d) - (z-s)*(z+j)*(z-d)/z)
    # Seam signs: z-z_o>0; when k<=0 the gain is <=-q.
    cone_positive(U/k)
    cone_positive(1/k)
    ident(k*(z-q/k) - (k*z-q))
    # Outer root polynomial k z²-qz+dE, dE<0: product negative.
    # xi=(q+sqrt(q²-4kdE))/(2k), nu=-dE/(k xi).
    for expr in ((q+T)/(2*k),U/(k*xi),q+sp.Symbol("c")*z+U/z):
        cone_positive(expr)
    Wo=(z-a)*(z-b)/(k*(z+nu))
    Wi=(d-z)*(a-z)/(k*(z+nu))
    outer = {z:b+V+U,a:b+V}
    inner = {d:z+V+T,a:z+V}
    for expr in (Wo,Wo.diff(z)):
        cone_positive(expr.subs(outer))
    for expr in (Wi,-Wi.diff(z),-z**2*b*Wi.diff(z)/xi):
        cone_positive(expr.subs(inner))
    C=k*(z+nu)/z
    ident(C*Wo*(z-d)-(z-d)*(z-a)*(z-b)/z)
    ident(C*Wi*(z-b)-(z-d)*(z-a)*(z-b)/z)
    ident(-C*(z-xi)-xi*z*C*(1/z-1/xi))
    ident(-C*Wi*(z-b)-xi*z*C*b*Wi/xi*(1/z-1/b))
    print("Cases 1-7, 11, 12: gain, root order, Dulac functions and weights: OK")


def verify_strip_green():
    """T3: the general-speed Green forms, open return, and branch 9 chart."""
    w, V, center, lam = sp.symbols("w V center lam")
    speed = sp.Function("psi")(V)
    F, g = [sp.Function(name)(w) for name in ("F", "g")]
    f, U = F.diff(w), speed-F
    ratio, shifted = f/g, f-lam*g
    ident(sp.diff(U, w) + sp.diff(-g, V) + f)
    ident(U.diff(w)*U - U.diff(V)*g - (-f*U-speed.diff(V)*g))
    F0 = F.subs(w, center)
    ident(g*U - (speed-F0)*g + g*(F-F0))  # energy derivative

    # Along the flow both forms equal shifted*dτ. For A dw + B dV the
    # area coefficient is B_w - A_V. The cut value shifted = g*(ratio-lam)
    # vanishes without any division by U in a turning region.
    central, wing = shifted/U, -(ratio-lam)
    ident(central*U-shifted)
    ident(wing*(-g)-shifted)
    ident(-central.diff(V) - shifted*speed.diff(V)/U**2)
    ident(wing.diff(w) + ratio.diff(w))
    ident(central.subs(lam, ratio))
    ident(wing.subs(lam, ratio))

    # Reversing time and V together changes F to -F and leaves g fixed.
    reflected_speed = -speed.subs(V, -V)
    ident(reflected_speed.diff(V) - speed.diff(V).subs(V, -V))
    ident(reflected_speed-(-F) + U.subs(V, -V))
    ident((-f.subs(w, center))*(-ratio).diff(w) - f.subs(w, center)*ratio.diff(w))

    # Area variation: M'=DX M. In the normalized open tube the extra
    # θ T'(s) X in the s-column has zero determinant with the flow column.
    M = sp.Matrix(2, 2, sp.symbols("m11 m12 m21 m22"))
    field = sp.Matrix([U, -g])
    dM = field.jacobian([w, V])*M
    det = M.det()
    ident(sum(det.diff(entry)*rate for entry, rate in zip(M, dM)) + f*det)
    T, dT, theta, Uin, Uout = sp.symbols("T dT theta Uin Uout")
    tangent = M*sp.Matrix([Uin, 0])  # g(center)=0
    across = M*sp.Matrix([0, 1]) + theta*dT*tangent
    ident((T*tangent).row_join(across).det() - T*Uin*det)

    # At θ=1 the endpoint stays on the section. Apply its flux formula
    # P'=Uin exp(-If)/Uout and the actual endpoint difference P-s=-Ig.
    s0, If, Ig = sp.symbols("s0 If Ig")
    s1 = s0-Ig
    derivative = Uin*sp.exp(-If)/Uout
    conjugate = sp.exp(-lam*s1)*Uout*derivative/(sp.exp(-lam*s0)*Uin)
    ident(sp.simplify(conjugate - sp.exp(-(If-lam*Ig))))
    multiplier = derivative.subs(Uout, Uin)
    ident(sp.simplify(conjugate.subs(Ig, 0) - multiplier))
    ident(multiplier - sp.exp(-If))
    ident(multiplier*multiplier.subs(If, -If) - 1)

    # verify_transport() below supplies the residues and strict signs on
    # the whole strip. Here check the chart and its matching to L_Z itself.
    d, a, h, c, y = sp.symbols("d a h c y")
    S, B = d-a, d+h
    b, e, alpha, beta = c+a-d-h, a*h-c*d, c-h, c+a
    ident(b+S-alpha)
    ident(b+B-beta)
    L, P = 1-c*w+w**2, b-(1+e)*w-d*w**2
    w_dot, log_y_dot = P+L*y, d*w+e+(c-w)*y

    # Inverse chart, positive time factor dτ/dt=LJ, and both transformed
    # components. Throughout, J'/J=(c-w)/L; no explicit primitive is needed.
    J = sp.Function("J")(w)
    height = J*sp.exp(V)
    inverse_chart = sp.Matrix([w*height, height])
    ident(inverse_chart.jacobian([w, V]).det()-height**2)
    potential = -P/(L*J)
    restoring = (w-alpha)*(w-beta)/(L**2*J)
    ident(w_dot.subs(y, height)/(L*J) - (sp.exp(V)-potential))
    ident((log_y_dot-(c-w)*w_dot/L)/(L*J) + restoring)
    ident((w-beta)*restoring - (w-alpha)*(w-beta)**2/(L**2*J))
    slope = potential.diff(w).subs(J.diff(w), J*(c-w)/L)
    slope_ratio = (w*P-L*P.diff(w))/((w-alpha)*(w-beta))
    ident(slope/restoring - slope_ratio)
    ident(slope.subs(w, beta) + (c*h-1-d*a)/(L*J).subs(w, beta))
    Fb = potential.subs(w, beta)
    ident(Fb - B/J.subs(w, beta))

    # Coppel coordinates only reflect V (same τ). Both the new speed and
    # its zero normalization follow from V=log(Fb)-Y; dY/dτ=+restoring.
    Y = sp.Symbol("Y")
    phi, Fc = Fb*(1-sp.exp(-Y)), Fb-potential
    ident(Fc.subs(w, beta))
    ident(Fc.diff(w).subs(J.diff(w), J*(c-w)/L) + slope)
    reflected = sp.Matrix([w-beta, sp.log(Fb)-V]).jacobian([w, V])
    for component in reflected*sp.Matrix([Fc-phi, -restoring]) - sp.Matrix([Fc-phi, restoring]):
        ident(component)
    print("Lemma 3.3: Green forms, open return, multiplier; slope chart of Lemma 4.3: OK")


def verify_transport():
    """Section 4: normal form, weights of Lemma 4.1, slope chart of Lemma 4.3, Proposition 4.4."""
    import sympy as sp

    def same(left, right=0):
        difference = sp.cancel(left - right)
        assert difference == 0, sp.factor(difference)

    def positive_coeffs(expression, *variables):
        # All listed variables are positive. Each term is nonnegative and at least one is positive.
        coefficients = sp.Poly(sp.expand(expression), *variables).coeffs()
        assert coefficients and min(coefficients) >= 0 and max(coefficients) > 0

    x, y, d, a, h, c, z, r, w = sp.symbols("x y d a h c z r w")
    q, b0, e0, d0, S0, B0 = sp.symbols("q b0 e0 d0 S0 B0")

    def field(x, y, q, b, c, d, e):
        return (-q*x + b*y + y**2, (d-y)*x + e*y + c*y**2)

    # Scaling and reflection. b and e are written through the two roots; no discriminant assumption.
    scaled = field(q*x, q*y, q, b0, c, d0, e0)
    unit = field(x, y, 1, b0/q, c, d0/q, e0/q)
    for left, right in zip(scaled, unit):
        same(left/q**2, right)
    b_old = c + d0 - S0 - B0
    e_old = -S0*B0 - b_old*d0
    xB = B0*(b_old+B0)
    pre = field(x+xB, B0-y, 1, b_old, c, d0, e_old)
    post = field(x, y, 1, -b_old-2*B0, -c, B0-d0, e_old+2*c*B0-xB)
    same(pre[0], post[0])
    same(-pre[1], post[1])
    same((B0-d0)-(B0-S0), S0-d0)
    same(B0-(B0-d0), d0)
    # For k<0: if the old d<S then k=c_old and the new c'=-c_old;
    # if the old S<d then k=-c_old and the system already has c'>0.
    for hsign in (-1, 0, 1):
        for tsign in (-1, 0, 1):
            rows = (hsign > 0, hsign <= 0 and tsign > 0,
                    hsign <= 0 and tsign <= 0)
            assert sum(rows) == 1
    # Treat c as the positive coefficient c' of the normal form; d-a=S>0.
    t, s = d+a, d*a
    A = s*h
    b, e = c+a-d-h, a*h-c*d
    S, B = d-a, d+h
    dx, dy = field(x, y, 1, b, c, d, e)
    same(dy.subs(y, d), A)
    same(dy.subs(x, y*(b+y)), -y*(y-S)*(y-B))
    velocity = dy/(y-d)
    K = lambda z: c*z-1-A/z
    g = lambda z: (z-h)*(z+d)*(z+a)/z
    same(dx*sp.diff(velocity, x)+dy*sp.diff(velocity, y),
         K(y-d)*velocity-g(y-d))
    TS, TB = d*h-1-c*a, c*h-1-s
    H = t**2*h-t-c*s
    same(K(-a), TS)
    same(K(h), TB)
    same(-t**2*TS+d*H, a*t+c*a**2*(2*d+a))
    positive_coeffs(a*t+c*a**2*(2*d+a), a, d, c)
    same(sp.diff(K(z), z), c+A/z**2)

    # Lemma 4.1: the two roots of z*K(z) have product -A/c; signs after time reversal on both sides.
    nu = r+1/c
    Wu = (z+d)*(z+a)/(c*(z+r))
    Wl = (z-a)*(z+h)/(c*(z+nu))
    Cu, Cl = c*(z+r)/z, c*(z+nu)/z
    same(c*z-1-(r+c*r**2)/z, Cu*(z-nu))
    same(c*z+1-(r+c*r**2)/z, Cl*(z-r))
    same(g(z), Cu*Wu*(z-h))
    same(g(-z), Cl*Wl*(z-d))
    same(A-s/t-c*(s/t)**2, s*H/t**2)
    same(r+c*r**2-s/t-c*(s/t)**2, (r-s/t)*(1+c*(r+s/t)))
    same(c*(z+r)**2*sp.diff(Wu, z), z*z+2*r*z+r*t-s)
    same(sp.diff((z-a)/(z+nu), z), (a+nu)/(z+nu)**2)
    vgap = sp.Symbol("vgap")
    positive_coeffs(z**2+2*r*z+vgap, z, r, vgap)  # vgap=rt-s

    # Lemma 4.3: equations in the slope chart, residues, and the change to Coppel signs.
    alpha, beta = c-h, c+a
    L = 1-c*w+w**2
    P = b-(1+e)*w-d*w**2
    same(((dx*y-x*dy)/y**2).subs(x, w*y), P+L*y)
    same((dy/y).subs(x, w*y), d*w+e+(c-w)*y)
    same(L, (w-c/2)**2+(2-c)*(2+c)/4)
    same(P.subs(w, alpha), -S*L.subs(w, alpha))
    same(P.subs(w, beta), -B*L.subs(w, beta))
    same((d*w+e)*L-(c-w)*P, -(w-alpha)*(w-beta))
    same(sp.diff(L, w)+(c-w), w)
    numerator = w*P-L*sp.diff(P, w)
    same(numerator.subs(w, beta), -TB*L.subs(w, beta))
    ratio = numerator/((w-alpha)*(w-beta))
    same(sp.diff(ratio, w),
         d-TS*L.subs(w, alpha)/((a+h)*(w-alpha)**2)
         +TB*L.subs(w, beta)/((a+h)*(w-beta)**2))
    Fb, F, Yc = sp.symbols("Fb F Yc")
    phi = Fb*(1-sp.exp(-Yc))
    same(Fb*sp.exp(-Yc)-F, (Fb-F)-phi)
    same(phi.subs(Yc, 0))
    same(sp.diff(phi, Yc), Fb*sp.exp(-Yc))
    # Domain certificates, using the positive gaps of the actual charts.
    # On w>alpha away from beta, let u=w-alpha, v=|w-beta|.
    u, v, nS, pB, La, Lb, J = sp.symbols("u v nS pB La Lb J")
    for expression in (d+nS*La/((h+a)*u**2)+pB*Lb/((h+a)*v**2),
                       pB/(Lb*J), v**2*u/(L**2*J)):
        # L>0 by square completion; use its positive value in the cone.
        cone_positive(expression.subs(L, La))
    cone_positive(((2-c)*(2+c)/4).subs(c, 2*u/(1+u)))
    for value in (Cu, Wu, Cl, Wl, sp.diff(Wl,z)):
        cone_positive(value.subs(z,a+u))
    # Upper chart goes all the way to Z=0; its derivative uses rt-s>0.
    for value in (Cu,Wu,(z*z+2*r*z+u)/(c*(z+r)**2)):
        cone_positive(value)

    # Lemma 4.5: s,t are treated as independent positive numbers; t>=2sqrt(s) is used only where stated.
    s, t, i, j, lam = sp.symbols("s t i j lam")
    V = lambda z: z**2+t*z+s
    g = lambda z: (z-h)*V(z)/z
    K = lambda z: c*z-1-s*h/z
    pot = lambda z: z*z/2+(t-h)*z+(s-t*h)*sp.log(z)+s*h/z
    l, n = i+j, i*j
    D = 1/g(j)-1/g(i)
    X = (j/g(j)-i/g(i))/D
    Y = s*h*(1/(j*g(j))-1/(i*g(i)))/D
    U = (j-i)/(V(i)*V(j)*D)
    same(X-h, (s-n)*U)
    same(Y-s, s*(l+t)*U)
    same(K(j)/g(j)-K(i)/g(i), D*(c*X-1-Y))
    same(c*X-1-Y, c*h-1-s+(c*(s-n)-s*(l+t))*U)
    same(2*X-1-Y, (2*h-1-s)-2*(h-X)-(Y-s))
    same(sp.diff(pot(z), z), g(z)/z)
    gap = pot(j)-pot(i)
    same(gap.subs(sp.log(j), sp.log(i)+(j-i)/lam)/(j-i),
         l/2+t-h+(s-t*h)/lam-s*h/n)
    # Margins in the steps of the contradiction (Step 1). w=n/s, LHS=2h(1+1/w+t/lam).
    same((2*h-(1+s))*(1+1/w+t/lam),
         2*h*(1+1/w)+2*(t*h-s)/lam
         -(1+s)*(1+1/w)-(t*(1+s)-2*s)/lam)
    m, delta = sp.symbols("m delta")
    same((d+a)**2-4*d*a, (d-a)**2)
    # t=2m+delta, s=m^2, delta>=0; the remainder is positive even for delta=0.
    same(((1+s)*t-2*s).subs({s: m**2, t: 2*m+delta}),
         (1+m**2)*delta + 2*m*((1-m)**2+m))
    same(4*(1-w)-(l+2*t), 2*(2*(1-w)-(l+t))+l)
    same(1+1/w-4*(1-w), 1+(2*w-1)**2/w)
    # Endpoint comparison. p=|g(i)|, m=g(j); these are the weights in X.
    p = sp.Symbol("p")
    average = (j*p+i*m)/(m+p)
    same((l-h-average)*(p+m), (j-h)*m-(h-i)*p)
    same((l-2*average)*(p+m), (j-i)*(m-p))
    same(s*(l+t)-l*(s-n), s*t+l*n)
    same(sp.diff((z-h)*g(z), z)-2*h*g(z)/z,
         (z-h)**2*(3+2*t/z+s/z**2))
    gu = z*sp.diff(g(z), z)
    same((gu.subs(z, j)-gu.subs(z, i))/(j-i), 2*l+t-h-s*h/n)
    same(2*l+t-h-(l/2+t-h+(s-t*h)/lam), 3*l/2+(t*h-s)/lam)
    same(sp.diff(g(z)**2, z)/(g(z)/z), 2*gu)
    same((t*h-s).subs({s: m*m, t: 2*m+delta}),
         delta*h + m*(h-m)+m*h)
    X0, Y0 = sp.symbols("X0 Y0")
    same(Y0-s-(X0-h)*(X0+h), Y0-X0**2-(s-h*h))
    same(Y0-s-2*X0*(X0-h), Y0-X0**2-(s-h*h)-(X0-h)**2)
    # Scaled potential difference: check the z-derivative; the constant is fixed by the value 0 at h.
    subs = {s: r*r*s, t: r*t, h: r*h}
    same(g(r*z).subs(subs, simultaneous=True), r**2*g(z))
    same(sp.diff(pot(r*z).subs(subs, simultaneous=True), z),
         r*r*sp.diff(pot(z), z))
    same((r*j/(r*r*g(j))-r*i/(r*r*g(i)))/(D/r**2), r*X)
    same(r**3*s*h*(1/(r*j*r**2*g(j))-1/(r*i*r**2*g(i)))/(D/r**2), r**2*Y)
    u0, theta, left, right = sp.symbols("u0 theta left right")
    Pscale = lambda r: 2*r*X0-1-r*r*Y0
    same(Pscale(r), -(r*X0-1)**2-r**2*(Y0-X0**2))
    same(2*r*h-1-r*r*(h*h-u0*u0), -((h-u0)*r-1)*((h+u0)*r-1))
    same(Pscale(1/X0), 1-Y0/X0**2)
    same(Pscale((1-theta)*left+theta*right)
         -(1-theta)*Pscale(left)-theta*Pscale(right),
         Y0*theta*(1-theta)*(right-left)**2)
    vi, vj = sp.symbols("vi vj")
    same(-1/vj+1/vi, (vj-vi)/(vi*vj))
    print("Section 4: identities and sign decompositions: OK")


def verify_wells():
    """Sections 5 and 6: half-orbits, quadratic models, residues and sign checks."""
    import sympy as sp

    def same(left, right):
        if sp.factor(sp.together(left - right)) != 0:
            raise AssertionError((left, right))

    def positive(expr):
        """All free variables positive. After orienting factors, numerator and denominator have nonnegative coefficients and a positive one."""
        numerator, denominator = sp.fraction(sp.factor(expr))
        sign = 1
        for side in (numerator, denominator):
            content, factors = sp.factor_list(side)
            sign *= sp.sign(content)
            for factor, exponent in factors:
                coeffs = sp.Poly(factor).coeffs()
                if all(c > 0 for c in coeffs):
                    continue
                if all(c < 0 for c in coeffs):
                    sign *= (-1)**exponent
                    continue
                raise AssertionError(("mixed coefficients", factor))
        if sign != 1:
            raise AssertionError(("not strictly positive", expr))

    def check_model():
        x, r, M, v, k = sp.symbols("x r M v k")
        q = r**2 - M**2
        Dr = -r/q
        DM = M/q - k
        Dtheta = (DM/r - M*Dr/r**2)/(1-(M/r)**2)
        same(Dtheta/Dr, k - 2*M/q)
        DL = ((r+M)**-2 - (r-M)**-2)/2
        same(DL/Dr, 2*M/q)
        # Lemma 5.14: actual arc and model with the same angle have the same height derivative at equal half-width.
        K, model_slope, theta_z, slope_z, k_prime = sp.symbols(
            "K model_slope theta_z slope_z k_prime")
        height_rate = -r*(1-(M/r)**2)
        same(1/Dr, height_rate)
        angle_rate = Dtheta/Dr
        label_rate = (angle_rate-angle_rate.subs(k, model_slope))/theta_z
        same(label_rate, (k-model_slope)/theta_z)
        error_rate = k_prime*height_rate - (K*height_rate+slope_z*label_rate)
        same(error_rate + slope_z/theta_z*(k-model_slope), height_rate*(k_prime-K))
        # The density in (5.17) is the difference of L' for the two arcs; its sign is the order of the two angles.
        model_mid = sp.Symbol("model_mid")
        density = DL/Dr
        same(density-density.subs(M, model_mid),
             2*(M-model_mid)*(r**2+M*model_mid)/(q*(r**2-model_mid**2)))
        H0, L, w, g0 = sp.symbols("H0 L w g0")
        same((g0+L*H0)*(w-H0) + w*(-g0+L*(w-H0)), -g0*H0-L*H0**2+L*w**2)


        P, Q, R, S, Rr, Sr = sp.symbols("P Q R S Rr Sr")
        gamma, gr, grr, ar, arr = sp.symbols("gamma gr grr ar arr")
        jac = P*S-Q*R
        jac_r = P*Sr-Q*Rr
        W = R*Sr-S*Rr
        same((Rr*jac-R*jac_r)/jac**2, -P*W/jac**2)
        same(sp.diff(M/q, M)+v*sp.diff(r/q, M), (r**2+M**2+2*r*M*v)/q**2)
        DR = (gamma+ar)*R+gr*P
        DS = (gamma+ar)*S+gr*Q-R
        DRr = (gamma+2*ar)*Rr+(2*gr+arr)*R+grr*P
        DSr = (gamma+2*ar)*Sr+(2*gr+arr)*S+grr*Q-Rr
        same(DR*Sr+R*DSr-DS*Rr-S*DRr, (2*gamma+3*ar)*W+gr*jac_r-grr*jac)
        Y = sp.symbols("Y")
        arc = (1-Y**2)/2
        p0 = sp.integrate(arc, (Y, -1, 1))/2
        q00 = sp.integrate(arc**2/2, (Y, -1, 1))/2
        same(p0, sp.Rational(1, 3))
        same(q00, sp.Rational(1, 15))
        p1, q1 = r**2*p0, r**4*q00
        same(p1.diff(r)*q1.diff(r, 2)-q1.diff(r)*p1.diff(r, 2), 16*r**3/45)


        m, n, ell, w, schwarz = sp.symbols("m n ell w schwarz")
        def dm(expr):
            value = (sp.diff(expr, m) + ell*sp.diff(expr, n)
                     + ell*w*sp.diff(expr, ell) + (schwarz+w**2/2)*sp.diff(expr, w))
            return sp.factor(value)

        X = (ell/m - 1/n)/(1+ell)
        Z = (ell*m - n)/(1+ell)
        G = (ell/m**2 + 1/n**2)/(1+ell)
        endpoint_sub = {r:(m+n)/2, M:(n-m)/2, v:(ell-1)/(ell+1)}
        same(((r*v+M)/q).subs(endpoint_sub), X)
        same((r*v-M).subs(endpoint_sub), Z)
        same(((r**2+M**2+2*r*M*v)/q**2).subs(endpoint_sub), G)
        linear = 1-2*n/m+ell*(2*m/n-1)
        Dstar = (m-n)*schwarz + linear*w + (m+n)*w**2/2
        wstar = 2*(ell*m**4-2*ell*m**3*n+2*m*n**3-n**4)/(m**2*n**2*(m+n))
        Xm, Zm, Gm = map(dm, (X, Z, G))
        Xmm, Zmm, Gmm = map(dm, (Xm, Zm, Gm))
        same(Xm*Zmm-Zm*Xmm, ell**2*(m+n)**2*Dstar/(m**2*n**2*(1+ell)**3))
        s0 = -(linear*w+(m+n)*w**2/2)/(m-n)
        same((Xm*Gmm-Xmm*Gm).subs(schwarz, s0),
             Xm*ell*(m+n)**2*(wstar-w)/((1+ell)*m**2*n**2*(m-n)))


        y, b, d, nu = sp.symbols("y b d nu")
        # Removal of U'/y: logarithmic derivative of sqrt(|y|) equals 1/(2y).
        log_derivative = 1/(2*y)
        potential = (b*y+d**2/4-d/(2*y) + log_derivative/y
                     - log_derivative.diff(y) - log_derivative**2)
        endpoint_s = (2*b*(m+n*ell**2)+d**2*(ell**2-1)/2
                      -d*(1/m+ell**2/n)+3*(ell**2/n**2-1/m**2)/2)
        same((-2*potential).subs(y, -m) + 2*ell**2*potential.subs(y, n), endpoint_s)
        same(2*(d**2/4-nu**2)/(nu-d/2), -d-2*nu)


        z, xi = sp.symbols("z xi")
        scale = {m:z, n:1}
        ws = wstar.subs(scale)
        T = 2*ell*z**3-ell*z**2-z+2
        A = 2*ell*z**3-3*ell*z**2+3*z-2
        S0 = 3*(ell**2-z**-2)/2
        scaled = Dstar.subs(scale)
        same(scaled.subs({w:ws, schwarz:S0}), (z-1)*A*T/(2*z**4))
        same(1/z-ell-ws, -(z-1)*T/((z+1)*z**2))
        slope = z**2*scaled.diff(w).subs(w, ws)
        for value, dslope, aval in [
            (0, xi**2+4*xi+1, 3*xi+1),
            (1, 2*xi*(xi+2)*(xi**2+xi+1), xi*(2*xi**2+3*xi+3))
        ]:
            same(slope.subs({ell:value, z:xi+1}), dslope)
            same(A.subs({ell:value, z:xi+1}), aval)
        same(z**3*(z-2)+2*z-1, (z-1)**3*(z+1))
        same(endpoint_s.subs(scale)-S0,
             (2*b*z-d**2/2)+ell**2*(2*b+d**2/2-d)-d/z)


        e, p, C, Cr, Cl, Ck = sp.symbols("e p C Cr Cl Ck")
        # Lemma 5.16: the two right-hand sides of (5.19) are the transport differences of midpoint and slope.
        lam = sp.Symbol("lambda")
        same(DM-DM.subs(k, lam), lam-k)
        same((1-v**2)*DL, -2*r*M*(1-v**2)/q**2)  # depends only on r, M, v, which are shared by the fit
        same(P*S*e/jac-Q*R*e/jac, e)
        same(R*S*e/jac-S*R*e/jac, 0)
        lambda_r = -Q*p/P
        same(P*lambda_r+Q*p, 0)
        same(ar*p-(Cr+Cl*lambda_r+Ck*p)*e-C*lambda_r,
             (ar+C*Q/P-(Ck-Cl*Q/P)*e)*p-Cr*e)
        # Lemma 5.18: the shift preserves profile increments above the base level, half-widths and relative midpoints.
        base, offset, height = sp.symbols("base offset height")
        profile = sp.Function("profile")
        def shifted_profile(u):
            return profile(offset+u)-profile(offset)
        same(shifted_profile(base-offset+height)-shifted_profile(base-offset),
             profile(base+height)-profile(base))
        lower, upper = (sp.Function(name)(r) for name in ("lower", "upper"))
        new_lower, new_upper = lower-profile(offset), upper-profile(offset)
        same((new_upper-new_lower)/2, (upper-lower)/2)
        new_mid = (new_upper+new_lower)/2-shifted_profile(base-offset)
        old_mid = (upper+lower)/2-profile(base)
        for order in range(3):  # the fit of kappa uses M, M_r; kappa_r at fixed base level also uses M_rr
            same(new_mid.diff(r, order), old_mid.diff(r, order))
        vp, vm = sp.symbols("vp vm")
        multiplier = (vp-1)/(vp+1)*(vm+1)/(vm-1)
        same(1-multiplier, 2*(vp-vm)/((1+vp)*(1-vm)))
        s, midpoint = sp.symbols("s midpoint")
        # A_-(s)=A_+(r) gives M_-(s)=midpoint+s-r, with midpoint=M_+(r).
        same((midpoint+s-r+s)-(midpoint+r), 2*(s-r))

        # Differentiate the midpoint at fixed base height, using peak height tau.
        tau = sp.symbols("tau")
        width, mid = (sp.Function(name)(tau) for name in ("width", "mid"))
        width_t, mid_t = width.diff(tau), mid.diff(tau)
        same((mid_t/width_t).diff(tau)/width_t,
             (mid.diff(tau, 2)*width_t-mid_t*width.diff(tau, 2))/width_t**3)

        # Both derivatives of U(eta(tau), tau)-h vanish at a transverse endpoint.
        deta, dtau = sp.symbols("deta dtau")
        u_eta, j1, u_etaeta, u_etatau, j2 = sp.symbols("u_eta j1 u_etaeta u_etatau j2")
        height_change = (u_eta*deta + j1*dtau
                         + (u_etaeta*deta**2 + 2*u_etatau*deta*dtau + j2*dtau**2)/2)
        eta_t = -j1/u_eta
        eta_tt = -(j2 + 2*u_etatau*eta_t + u_etaeta*eta_t**2)/u_eta
        residual = height_change.subs(deta, eta_t*dtau + eta_tt*dtau**2/2)
        for order in (1, 2):
            same(residual.diff(dtau, order).subs(dtau, 0), 0)

        x, u, h, d, b, e = sp.symbols("x u h d b e")
        f, g, G = (sp.Function(name)(x) for name in ("f", "g", "G"))
        Td = (f/g-d)/G
        same(Td.diff(x).subs(G.diff(x),g)*G**2*g**2,
             G*(f.diff(x)*g-f*g.diff(x))-f*g**2+d*g**3)
        k = sp.Function("k")(u)
        same(-u**2*((k-d)/u).diff(u), k-u*k.diff(u)-d)
        lam, cur, za, zp = sp.symbols("lam cur za zp")
        def poly(z):
            return lam*z+cur*z**2/2
        same(poly(za)-poly(zp), (lam+cur*(za+zp)/2)*(za-zp))
        Tu, Th = sp.symbols("Tu Th")
        same((u*(Tu-Th)+b*(u/h-1)-u*e/h).subs(
            {b:lam-h*cur-d, e:lam-(d+h*Th)}), d+u*Tu-lam-cur*(u-h))
        P,Q,R,S = sp.symbols("P Q R S")
        dl_minus_cur, dc = sp.Matrix([[P,Q],[R,S]]).inv()*sp.Matrix([e,0])
        same(dl_minus_cur-h*dc, (S+h*R)*e/(P*S-Q*R))
        vp, vm = sp.symbols("vp vm")
        same((1+vp)*(1-vm)-(1-vp)*(1+vm), 2*(vp-vm))

        # Lemma 5.12: the three cases for the Schwarzian. Scale n to 1; xi and ell are positive gaps.
        l = sp.Symbol("l")
        positive(-ws.subs({z: xi/(1+xi), ell: 1+l}))
        for large_ell in (1, 1+l):
            point = {z: 1+xi, ell: large_ell}
            positive(linear.subs(scale).subs(point))
            positive(endpoint_s.subs(scale).subs(d, -sp.Symbol("negative_d")).subs(point))
        small_ell = l/(1+l)
        for quantity in (ws, slope, A):
            positive(quantity.subs({z: 1+xi, ell: small_ell}))
        positive((z**2*(2*z-1)-3).subs(z, 2+xi))
        # T<0 gives z>2+3 ell; X>d gives -dz>(z-ell)/(1+ell)>2.
        positive(((z-ell)/(1+ell)-2).subs(z, 2+3*ell+xi))
        positive(linear.subs(scale).subs(z, 2+xi))

    def check_positive_trace():
        z, s, j, eta, xi, k = sp.symbols('z s j eta xi k')
        g = (z - 1) * (z - s) * (z + j) / z**2
        damping = k * (z - eta) * (z - xi) / z**2
        a = k * (1 - eta) * (1 - xi) / ((1 - s) * (1 + j))
        b = k * (eta - s) * (xi - s) / ((1 - s) * (s + j))
        c = k * (j + eta) * (j + xi) / ((1 + j) * (s + j))
        same(damping / g, a / (z - 1) - b / (z - s) + c / (z + j))

        x, th, A, B, C, pole_strength, delta = sp.symbols('x theta A B C rho_A delta')
        inverse = (s + j*x) / (1 - x)
        center = (1 - s) / (1 + j)
        eq_at_center = lambda lhs, rhs: same(lhs.subs(th, center), rhs.subs(th, center))
        R = A/(z - 1) - B/(z - s) + C/(z + j)
        Vx = (1 + j)*(s + j)**3*x*(x - th) / ((1 - x)**3*(s + j*x)**2)
        eq_at_center(Vx, g.subs(z, inverse)*inverse.diff(x))
        Rx = (B/x**2 - C - pole_strength/(x - th)**2)/(s + j)
        eq_at_center(Rx.subs(pole_strength, A*((s + j)/(1 + j))**2),
                     R.subs(z, inverse).diff(x))

        weight = (x + th)*(1 - x)**3*(s + j*x)**2 / ((1 + j)*(s + j)**4*x**3)
        pole = x**2 / ((x - th)**3*(x + th))
        bracket = C + delta/(x**2 - th**2) + pole_strength*pole
        same(-Rx/Vx, weight*bracket.subs(delta, C*th**2 - B))
        # Each summand on the right is strictly positive on 0<x<1.
        same(-weight.diff(x)/weight,
              3/(1 - x) + 2*s/(x*(s + j*x)) + th/(x*(x + th)))
        # The denominators have even powers on both open branches.
        same(-bracket.diff(x),
              2*x*delta/(x**2 - th**2)**2
              + 2*x*pole_strength*(x**2 + x*th + th**2)/((x - th)**4*(x + th)**2))
        # At delta=rho_A=0 this formula is regular at the center. For B>=C*theta**2,
        # the two extra residues only increase R(right)-R(left) at equal energy.
        same(bracket.subs({delta: 0, pole_strength: 0}), C)
        L, U = sp.symbols('L U')
        diff = R.subs(z, U) - R.subs(z, L)
        reference = diff.subs({A: 0, B: C*th**2})
        same(diff - reference,
              A*(U-L)/((U-1)*(1-L)) + (B-C*th**2)*(U-L)/((L-s)*(U-s)))

        # Positive gaps for s,eta,xi,1: a0,a1,a2,1, divided by their sum.
        a0, a1, a2 = sp.symbols("a0 a1 a2")
        total = 1+a0+a1+a2
        ordered = {s: a0/total, eta: (a0+a1)/total, xi: (total-1)/total}
        for residue in (a, b, c):
            positive(residue.subs(ordered))
        # Two points in (0,1): positive gaps a0,a1,1, divided by their sum.
        total = 1+a0+a1
        low, high = a0/total, (a0+a1)/total
        for xx, center_x, direction in [(low, high, -1), (high, low, 1)]:
            chart = {x: xx, th: center_x}
            for quantity in (direction*Vx, weight, -weight.diff(x)/weight,
                             -bracket.diff(x)):
                positive(quantity.subs(chart))
            if direction == 1:
                positive(bracket.subs(chart))
        # Where T_V>=0: -Q_V'=(-omega')T_V+omega(-T_V')>0, including T_V=0.
        # Exact example against convexity of the whole left branch: a point with Q_V<0 and dQ_V/dh<0.
        rat = sp.Rational
        witness = {s: rat(1, 20), j: rat(1, 20), k: 1, eta: rat(3, 50), xi: rat(99, 100)}
        assert 0 < witness[s] < witness[eta] < witness[xi] < 1
        gap_value = (c*center**2-b).subs(witness)
        same(gap_value, rat(3488081, 4398975))
        point = {**witness, x: rat(3, 5), th: center.subs(witness), C: c.subs(witness),
                 delta: gap_value, pole_strength: (a*((s+j)/(1+j))**2).subs(witness)}
        same(point[th], rat(19, 21))
        assert 0 < point[x] < point[th] < 1 and Vx.subs(point) < 0
        q_well = weight*bracket
        same(q_well.subs(point), -rat(23489, 1350))
        same(q_well.diff(x).subs(point), rat(175619, 2880))
        # The equal-potential comparison includes B=C theta^2; then A>0 makes the difference strictly increasing.
        total = 1+a0+a1
        equal_energy = {s: a0/total, L: (a0+a1)/total, U: 1+a2}
        for excess in (0, sp.Symbol("excess")):
            correction = (diff-reference).subs(B, C*th**2+excess)
            positive(correction.subs(equal_energy))

    def check_nonpositive_trace():
        z, s, j, eta, xi, k = sp.symbols('z s j eta xi k')
        A, B, C = sp.symbols('A B C')
        S = (z-s)*(z+j)
        g = (z-1)*S/z**2
        b = k*(z-eta)*(z-xi)/z**2
        center = (1-s)/(1+j)
        R0 = -B/(z-s) + C/(z+j)
        R = A/(z-1) + R0
        residues = {A: k*(1-eta)*(1-xi)/((1-s)*(1+j)),
                    B: k*(eta-s)*(xi-s)/((1-s)*(s+j)),
                    C: k*(j+eta)*(j+xi)/((1+j)*(s+j))}
        same(R.subs(residues), b/g)
        d = R0.subs(z,1)
        c = (C*s/(1+j) + B*j/(1-s))/d
        gap = C*center**2 - B
        same(d, C*(j+s)/(1+j)**2 + gap/(1-s))
        same(d*(c-s), B*(j+s)/(1-s))
        same(d*(1-c), (1+j)*gap/(1-s))
        same(R0-d, -d*(z-1)*(z-c)/S)
        same(R0.diff(z).subs(z,1), -d*(1-c)/S.subs(z,1))
        same(g.diff(z).subs(z,1), (1-s)*(1+j))

        H = sp.Function('H')(z)
        V = sp.Function('V')(z)
        log_slope_V = S.diff(z)/S + H.diff(z)/H
        c0 = sp.Symbol('c')
        regular = -(z-c0)/((z-1)*S*H)
        same(regular.diff(z),
              (1-c0+(z-c0)*(z-1)*log_slope_V)/((z-1)**2*S*H))
        same((A/((z-1)*V)).diff(z).subs(V.diff(z),g),
              -A*(V+(z-1)*g)/((z-1)**2*V**2))
        v, t = sp.symbols('v t')
        w = (v-s)*(v+j)/v**2
        # Primitive check for the two formulas for H_0: differentiate in t and compare both endpoints.
        potential = ((z-1)**2/2 + (j-s)*(z-1) - (j-s+s*j)*sp.log(z) + s*j*(1-1/z))
        same(potential.diff(z), g)
        same(potential.subs(z, 1), 0)
        vt = 1+t*(z-1)
        integrand = t*w.subs(v, vt)
        h0_exact = potential/(z-1)**2
        primitive = potential.subs(z, vt)/(z-1)**2
        derivative_integrand = t**2*w.diff(v).subs(v, vt)
        same(integrand.diff(z), derivative_integrand)
        for antiderivative, density, endpoint in (
                (primitive, integrand, h0_exact),
                (primitive.diff(z), derivative_integrand, h0_exact.diff(z))):
            same(antiderivative.diff(t), density)
            same(antiderivative.subs(t, 0), 0)
            same(antiderivative.subs(t, 1), endpoint)
        # Both integrals are regular at the equilibrium z=1.
        same(sp.integrate(integrand.subs(z, 1), (t, 0, 1)), w.subs(v, 1)/2)
        same(sp.integrate(derivative_integrand.subs(z, 1), (t, 0, 1)), w.diff(v).subs(v, 1)/3)
        same(w.diff(v)/w + 1/v, s/(v*(v-s)) + 1/(v+j))
        same(vt-t*z, 1-t)
        same(S.diff(z)/S - 1/z, s/(z*(z-s)) + 1/(z+j))

        # Fixed-curvature branch B>=C*theta**2, A<=0.
        x = sp.Symbol('x')
        inverse = (s+j*x)/(1-x)
        rx = R.subs(z,inverse).diff(x)
        vx = g.subs(z,inverse)*inverse.diff(x)
        reference = rx.subs({B:C*center**2,A:0})
        same(vx, (1+j)*(s+j)**3*x*(x-center)/((1-x)**3*(s+j*x)**2))
        weight = (x+center)*(1-x)**3*(s+j*x)**2/((1+j)*(s+j)**4*x**3)
        same(reference/vx, -C*weight)
        same(-weight.diff(x)/weight,
              3/(1-x) + 2*s/(x*(s+j*x)) + center/(x*(x+center)))
        same((s+j)*(rx-reference),
              (B-C*center**2)/x**2 - A*((s+j)/(1+j))**2/(x-center)**2)

        # s<eta<1 and the two cases with xi>=1 (A=0 is checked separately).
        a0, a1, a2 = sp.symbols("a0 a1 a2")
        total = 1+a0+a1
        for root in (1, 1+a2):
            ordered = {s: a0/total, eta: (a0+a1)/total, xi: root}
            for residue in (B, C):
                positive(residues[residue].subs(ordered))
            if root == 1:
                same(residues[A].subs(ordered), 0)
            else:
                positive(-residues[A].subs(ordered))
        # Remaining positive factors in (6.3) and (6.4). b_gap=C theta^2-B>0.
        b_gap, log_slope = sp.symbols("b_gap log_slope")
        inside = {s: a0/(1+a0)}
        positive((C*(j+s)/(1+j)**2 + b_gap/(1-s)).subs(inside))
        positive((B*(j+s)/(1-s)).subs(inside))
        positive(((1+j)*b_gap/(1-s)).subs(inside))
        # xi=1, A=0: u=V(z)=g'(1)(z-1)^2/2+O((z-1)^3). Check the sqrt(u) leading terms on both branches.
        gp1 = (1-s)*(1+j)
        same(potential.diff(z).subs(z, 1), 0)
        same(potential.diff(z, 2).subs(z, 1), gp1)
        positive(gp1.subs(inside))
        root_scale = sp.sqrt(2/gp1)
        same(gp1*root_scale**2/2, 1)
        root_slope = -R0.diff(z).subs(z, 1)
        same(root_slope, gap/(1-s)**2)
        positive((b_gap/(1-s)**2).subs(inside))
        # Verify the linear Taylor coefficient for any displacement scale,
        # then specialize to the positive root_scale certified above.
        scale = sp.Symbol("displacement_scale", positive=True)
        root_coeff = d*(1-c)*scale/S.subs(z, 1)
        eps = sp.Symbol("sqrt_u")
        for side in (-1, 1):
            regular_slope = R0.subs(z, 1+side*scale*eps)
            same(regular_slope.subs(eps, 0), d)
            same(regular_slope.diff(eps).subs(eps, 0), -side*root_coeff)
        # z_c=1/(1+a0); left branch z=z_c or z<z_c, right branch z>1.
        cut = 1/(1+a0)
        for point in (cut, cut/(1+a1), 1+a1):
            positive(1-cut+(point-cut)*(point-1)*log_slope)
        positive((s/(v*(v-s)) + 1/(v+j)).subs(v, s+a0))
        positive((s/(z*(z-s)) + 1/(z+j)).subs(z, s+a0))

    def check_intercept():
        y, d, h, t = sp.symbols('y d h t')
        eps, shift = sp.symbols('epsilon midpoint_difference')
        w = sp.Function('w')(y)
        # Weighted endpoint comparison against a translated affine-profile arc.
        factor = sp.exp(-d*y)
        same((factor*w).diff(y).subs(w.diff(y),d*w+eps-shift), factor*(eps-shift))
        r, m, p, hr = sp.symbols('r M p H_r')
        q = r**2-m**2
        rdot = -r/q
        # At contact M=H(d,0,r), the affine transport reads H_r*r' = M/q-d.
        same((m/q-p-hr*rdot).subs(hr,(m/q-d)/rdot), d-p)
        P, Q, R, S, e, kap = sp.symbols('P Q R S error kappa')
        det = P*S-Q*R
        ldot = kap+S*e/det
        kdot = -R*e/det
        same(P*(ldot-kap)+Q*kdot,e)
        same(R*(ldot-kap)+S*kdot,0)
        same(ldot-kap-h*kdot,(S+h*R)*e/det)
        p_t = sp.Function('p')(t)
        same(-t**2*((p_t-d)/t).diff(t),p_t-t*p_t.diff(t)-d)
        T_h, T_u, u = sp.symbols('T_h T_u u')
        same((d+u*T_u)-(d+h*kap+kap*(u-h)),
              u*((T_u-T_h)+(T_h-kap)))
        real_h, model_h, lam = sp.symbols('real_height model_height lambda')
        poly = lambda v: lam*v + kap*v**2/2
        same(poly(real_h)-poly(model_h),
              (lam+kap*(real_h+model_h)/2)*(real_h-model_h))
        vp, vm = sp.symbols('v_plus v_minus')
        multiplier = (1-vp)*(1+vm)/((1+vp)*(1-vm))
        same(1-multiplier, 2*(vp-vm)/((1+vp)*(1-vm)))

    check_model()
    check_positive_trace()
    check_nonpositive_trace()
    check_intercept()
    return True


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O: exact checks use assertions.")
    partition()
    coordinates()
    energy_and_strip()
    standard_and_outer()
    verify_strip_green()
    verify_transport()
    assert verify_wells()
    print("Sections 5, 6: model transport, H_0 and H_0', intercepts, curvature, nonconvex example: OK")
