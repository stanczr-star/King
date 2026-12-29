"""Marginal spheres for Euler and Vlasov annuli (arXiv:2612.20737).

Run `python3 crossing_check.py --refine` with NumPy and SciPy installed.
The initial data, evolution and moments follow the authors' original
RAR_collapse_paper.tex, Appendix A. All radii are in units of R_m = 1.
For each of four deltas, the two evolutions are performed once per grid.
The same spatial splines then serve both the fixed paths and the moving
equal-radius path. Neither a global evolution nor an event horizon is
computed. Observed convergence orders are diagnostics, not error bounds.
"""
import argparse
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq

kappa, chi, Hstar = 0.25, 1.0, 0.5

def quad(n):
    z, w = leggauss(n)
    return (z + 1.) / 2., w / 2.

def occ(z):
    return -np.expm1(z)/(1. + chi*np.exp(z))

def moments(H):
    """Unnormalised rho, p, dp/drho, and 1/15 of the speed-four energy moment."""
    z, wt = quad(64)
    H = np.array(H)[..., None]
    pm = np.sqrt(np.expm1(2*H))
    p = z*pm
    E = np.sqrt(1+p*p)
    m = wt*pm*occ((E*np.exp(-H)-1)/kappa)/E
    A, B, C = [(m*p**k).sum(-1) for k in (4,2,0)]
    return A+B, A/3., (4*A+3*B)/(3*(4*A+5*B+C)), (m*p**6/E**2).sum(-1)/15.

rr, pp, a, qq = moments(Hstar)
K = 1./(8*np.pi*rr)
w, q = pp/rr, qq/rr
D = a*(1+w)*(1+3*w) - (5*w-1)*(w-q)
delay = 2.*D/(3.*(1+w)**4)
hgrid = np.linspace(.09,.95,5001)
den, pre, slope, _ = moments(hgrid)
h_of_d = CubicSpline(den/rr, hgrid, extrapolate=False)
eos = CubicSpline(hgrid, np.array([K*den,K*pre,slope]),axis=1, extrapolate=False)

def gradient(y, dx):
    """Sixth-order centered differences with polynomial ghost values."""
    # Add three values per edge by degree-5 extrapolation.
    weights = np.array([[56,-210,336,-280,120,-21],[21,-70,105,-84,35,-6],
                        [6,-15,20,-15,6,-1]])
    f = np.concatenate((y[...,:6] @ weights.T,y,
                        y[...,:-7:-1] @ weights[::-1].T),axis=-1)
    return (45*(f[...,4:-2]-f[...,2:-4])-9*(f[...,5:-1]-f[...,1:-5])
            +(f[...,6:]-f[...,:-6]))/(60*dx)

def simulate(delta, kinetic, fine):
    """Evolve the annulus and return the time grid and spatial interpolants."""
    N, nquad = (120,18) if fine else (60,12)
    dx = 1./N
    x = np.arange(-N,N+1)*dx
    rd = np.sqrt(1.-delta**2)
    R = rd + delta*np.sinh(x)
    h0 = h_of_d(4*rd/R-3.)
    zero = 0*x
    geom = np.array([R,zero,delta*np.cosh(x),zero,zero,zero])
    if kinetic:
        # Initially label a particle stream by z = |p|/p_max and mu = cos(angle).
        # Each stream transports its w, L and particle number per dx dOmega.
        z, wz = quad(nquad)
        mu, wm = leggauss(nquad)
        top = np.sqrt(np.expm1(2*h0))
        p = z[:,None,None]*top
        mu = mu[None,:,None]
        f = occ((np.sqrt(1+p*p)*np.exp(-h0)-1)/kappa)
        n = R**2*K*.5*wz[:,None,None]*wm[None,:,None]*top*p**2*f
        matter = np.array([p*mu,R**2*p**2*(1-mu**2),n]).reshape(-1,len(x))
    else:
        matter = np.array([h0,zero])
    y = np.vstack((geom,matter))
    # Check the moment normalisation, angular momentum and zero initial flux
    # independently of the evolution. These tests hold on the entire patch.
    if kinetic:
        V,L,n = matter.reshape(3,-1,len(x))
        en = np.sqrt(1+V**2+L/R**2)
        e0, p0, _ = eos(h0)
        np.testing.assert_allclose((n*en).sum(0)/R**2,e0,rtol=2.e-9)
        np.testing.assert_allclose((n*V**2/en).sum(0)/R**2,p0,rtol=2.e-9)
        np.testing.assert_allclose((n*L/en).sum(0)/(2*R**4),p0,rtol=2.e-9)
        np.testing.assert_allclose((n*V).sum(0),0.,atol=1.e-14)
    max_error = 0.
    def rhs(y, monitor=False):
        nonlocal max_error
        R,U,G,b,S,B = y[:6]
        dU,dG = gradient(y[1:3],dx)
        dS,dB = gradient(y[4:6],dx)
        if kinetic:
            V,L,n = y[6:].reshape(3,-1,len(x))
            E = np.sqrt(1+V**2+L/R**2)
            v = V/E
            dm = np.empty_like(y[6:]).reshape(3,-1,len(x))
            dm[:2] = -v*gradient(np.array([V,L]),dx)
            dm[0] += -S*V-B*E+L*G/(E*R**3)
            dm[2] = -gradient(n*v,dx)
            dm = dm.reshape(-1,len(x))
            weights = n*np.exp(-b)/(R**2*E)
            rho_minus_Pr = (weights*(1+L/R**2)).sum(0)
            Pt = (weights*L/(2*R**2)).sum(0)
        else:
            H, eta = y[6:]
            dH,deta = gradient(y[6:],dx)
            rho,Pt,cs2 = eos(H)
            v = np.tanh(eta)
            rho_minus_Pr = rho-Pt
            f1 = -v*dH-cs2*(deta+S+v*B+2*(U+v*G)/R)
            f2 = -v*deta-dH-B-v*S
            dm = np.array([f1-cs2*v*f2,f2-v*f1])/(1-cs2*v**2)
        F = -(np.exp(2*b)+U**2-G**2)/R+4*np.pi*R*np.exp(2*b)*rho_minus_Pr
        if monitor:
            # At full time steps and x=0 test both null Einstein equations,
            # which have not been used to advance any variable.
            for sign in (-1, 1):
                if kinetic:
                    Tnull = (weights[:,N]*(E[:,N]-sign*V[:,N])**2).sum()
                else:
                    Tnull = (rho[N]+Pt[N])*np.exp(-2.*sign*eta[N])
                residual = (2*dG[N]+F[N]+2*sign*dU[N]
                            -2*(S[N]+sign*B[N])*(U[N]+sign*G[N])
                            +4*np.pi*R[N]*np.exp(2*b[N])*Tnull)
                max_error = max(max_error,abs(residual))
        dg = np.array([U,dG+F,dU,S,dB-F/R-8*np.pi*np.exp(2*b)*Pt,dS])
        return np.vstack((dg,dm))
    dt = min(.22*dx,delta/10.)
    # Interpolate the solution in space on each path before locating its zero
    # in time. Evolve past every zero to keep it inside the spline interval.
    times = np.arange(int(np.ceil(2.4*delta/dt))+1)*dt
    splines = []
    for i in range(len(times)):
        splines.append(CubicSpline(x, y[:4], axis=1, extrapolate=False))
        k1 = rhs(y, monitor=True)
        if i == len(times)-1:
            break
        k2 = rhs(y+.5*dt*k1)
        k3 = rhs(y+.5*dt*k2)
        k4 = rhs(y+dt*k3)
        y += (dt/6)*(k1+2*k2+2*k3+k4)
    return (times, splines, rd), max_error


def crossing(history, speed):
    """First D_+ r = 0 on x = speed*t; return time, r-r_delta and clock."""
    t, splines, rd = history
    R, U, G, b = np.array([spline(speed*ti) for ti, spline in zip(t, splines)]).T
    plus, minus = U+G, U-G
    i0 = np.flatnonzero(plus <= 0.)
    if not len(i0) or i0[0] == 0:
        raise RuntimeError("No positive-time crossing bracket")
    j = i0[0]
    t0 = brentq(CubicSpline(t, plus), t[j-1], t[j], xtol=2.e-15)
    if not CubicSpline(t, minus)(t0) < 0.:
        raise RuntimeError("Ingoing expansion is not negative")
    radius = CubicSpline(t, R-rd)(t0)
    lapse = np.exp(b)
    rate = lapse**2 if speed == 1 else lapse*np.sqrt(1.-speed**2)
    clock = CubicSpline(t, rate).integrate(0., t0)
    return t0, float(radius), clock


def equal_radius(ee, ev, delta):
    """Solve s_V(xi)-s_E(xi)=0 using fresh crossing times at every trial."""
    def gap(xi):
        return (crossing(ev, xi)[1]-crossing(ee, xi)[1])/delta**4

    if not gap(.5) < 0. < gap(1.):
        raise RuntimeError("Opposite signs were expected at xi=1/2 and xi=1")
    xi = brentq(gap, .5, 1., xtol=5.e-14)
    # This is the residual of the numerical interpolant. The tolerances of
    # Brent's algorithm are not estimates of the discretisation error.
    residual = abs(gap(xi))
    if residual > 1.e-7:
        raise RuntimeError("Numerical equal-radius residual is too large")
    return xi, residual


paths = np.array([0., .5, .75, 1.])
inverse_deltas = (8, 16, 32, 64)


def check(fine):
    print("Refined run (dx=1/120, 18x18 streams)" if fine
          else "Baseline run (dx=1/60, 12x12 streams)")
    print(" 1/d   proper/d^3    affine/d^3     radius0      radius.5     radius.75    radius1   max residual")
    rows, roots = [], []
    for n in inverse_deltas:
        delta = 1./n
        ee, e1 = simulate(delta, False, fine)
        ev, e2 = simulate(delta, True, fine)
        dif = (np.array([crossing(ev, v) for v in paths])
               - np.array([crossing(ee, v) for v in paths]))
        row = np.r_[dif[[0,-1], 2]/delta**3, dif[:, 1]/delta**4]
        rows.append(row)
        print(f"{n:4}  "+" ".join(f"{r:12.8f}" for r in row)+f" {max(e1,e2):12.3g}", flush=True)
        roots.append(equal_radius(ee, ev, delta))
    predicted = np.r_[delay, delay, (paths-.75)*delay]
    print(" lim  "+" ".join(f"{r:12.8f}" for r in predicted))
    print(" 1/d    xi_delta       xi_delta-3/4    (xi_delta-3/4)/d^2   order     |gap|/d^4")
    xis, residuals = np.array(roots).T
    shifts = xis - .75
    scaled = shifts*np.square(inverse_deltas)
    if not np.all(np.isfinite(shifts)) or np.any(shifts == 0.):
        raise RuntimeError("Shift too small or nonfinite")
    orders = np.log2(abs(shifts[:-1]/shifts[1:]))
    for j, n in enumerate(inverse_deltas):
        order = f"{orders[j-1]:7.4f}" if j else "      -"
        print(f"{n:4}   {xis[j]:.9f}   {shifts[j]:14.8e}    {scaled[j]:15.8f}"
              f"    {order}    {residuals[j]:8.2e}")
    # Regression test for this annulus only. Four data points do not prove
    # an asymptotic estimate. The order uses |xi_delta - 3/4| at two deltas.
    if abs(orders[-1]-2.) > .1 or np.max(abs(scaled)) > 1.:
        raise RuntimeError("Expected near-quadratic decay on the finest pair")
    return np.array(rows), xis, scaled


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine", action="store_true", help="repeat on a second grid")
    args = parser.parse_args()
    print(f"Rm=1 K={K:.12f}, w={w:.12f}, c_d={delay:.12f}")
    print("d = delta; gap = s_V - s_E; radius columns = gap/d^4.")
    print("Max residual = maximum absolute null constraint residual at x=0.")
    base, xi0, scaled0 = check(False)
    if args.refine:
        refined, xi1, scaled1 = check(True)
        print("Maximum absolute change in each time/radius column")
        print(np.max(abs(refined-base), axis=0))
        print(f"Max change in xi_delta: {np.max(abs(xi1-xi0)):.5e}")
        print(f"Max change in scaled shift: {np.max(abs(scaled1-scaled0)):.5e}")
