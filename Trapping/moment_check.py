"""Smooth kinetic data with three matched moments. Run python3 moment_check.py.

Requires NumPy and SciPy. This local quadrature test uses kappa=1/4, chi=1,
H*=1/2. It does not evolve either system. The Euler slope always comes from
the original barotrope. The common density normalization K cancels in ratios.
"""
import numpy as np
from scipy.special import expit, roots_legendre

BANDS = np.array([.25, .55, .85])      # fixed momentum centres u
WIDTH = .10
EPS = (1.e-3, 5.e-4, 2.5e-4)
STATES = (.40, .50, .65)


def grid(knots, order):
    """Gauss integration on each subinterval, including narrow switch layers."""
    x, w = roots_legendre(order)
    half = np.diff(knots)[:, None]/2
    return ((knots[:-1, None]+half*(x+1)).ravel(), (half*w).ravel())


def occupation(u, H):
    # Phi(y) = tanh((1-y)/(2*kappa)) on y<1 when chi=1.
    y = np.hypot(1., u)*np.exp(-H)
    return np.tanh(2*np.maximum(1.-y, 0.))


def switch(y, eps):
    s = np.clip((1.-eps-y)/eps, 0., 1.)
    out = np.zeros_like(s)
    out[s == 1] = 1.
    i = (s > 0) & (s < 1)
    out[i] = expit(1./(1.-s[i])-1./s[i])
    return out


def bumps(u):
    r = (u[None, :]-BANDS[:, None])/WIDTH
    out = np.zeros_like(r)
    i = abs(r) < 1
    out[i] = np.exp(1.-1./(1.-r[i]**2))
    return out


def weights(u, du):
    v2 = u**2/(1.+u**2)
    return du*np.hypot(1., u)*u**2 * np.array([np.ones_like(u), v2/3, v2**2/15])


def coefficient(m, slope):
    w, q = m[1:]/m[0]
    D = slope*(1+w)*(1+3*w)-(5*w-1)*(w-q)
    return 2*D/(3*(1+w)**4)


def check(H):
    top = np.sqrt(np.expm1(2*H))
    u, du = grid(np.array([0., top]), 96)
    W = weights(u, du)
    f = occupation(u, H)
    target = W @ f
    # Differentiate at fixed u. The boundary contribution vanishes.
    dm = W @ (2*np.exp(-H)*np.hypot(1., u)*(1.-f*f))
    a = dm[1]/dm[0]
    exact = coefficient(target, a)
    if H == .50:
        np.testing.assert_allclose(exact, .126824067509, rtol=0, atol=1.e-12)
    print(f"H={H:.2f}  a={a:.10f}  q={target[2]/target[0]:.10f}  c_d={exact:.12f}")
    print("  epsilon       max|b|    min margin   relative error    |change in c_d|")
    norms = []
    for eps in EPS:
        edges = np.sqrt(((1.-eps*np.array([2., 1.]))*np.exp(H))**2-1.)
        knots = np.r_[0., (BANDS[:, None]+[-WIDTH, WIDTH]).ravel(), edges, top]
        if np.min(np.diff(knots)) <= 0 or BANDS[-1]+WIDTH >= np.sqrt(np.expm1(.70)):
            raise ValueError("The chosen bands must be disjoint and inside the plateau")
        u, du = grid(knots, 96)
        W = weights(u, du)
        deficit = W @ (occupation(u, H)*(1.-switch(np.hypot(1., u)*np.exp(-H), eps)))
        b = np.linalg.solve(W @ bumps(u).T, deficit)
        # Each band has one bump bounded by one. Phi decreases with u.
        margin = np.min(occupation(BANDS+WIDTH, H)+np.minimum(b, 0.))
        # Reintegrate the full corrected law in speed coordinates on a different grid.
        v, dv = grid(knots/np.hypot(1., knots), 160)
        E = 1./np.sqrt(1.-v*v)
        u = v*E
        smooth = occupation(u, H)*switch(E*np.exp(-H), eps)+b @ bumps(u)
        restored = weights(u, dv*E**3) @ smooth
        error = np.max(abs(restored/target-1.))
        change = abs(coefficient(restored, a)-exact)
        if margin <= 0 or np.min(smooth) < 0 or not (error < 2.e-11 and change < 1.e-11):
            raise RuntimeError("Positivity or moment test failed")
        norms.append(np.max(abs(b)))
        print(f"  {eps:.2e}    {norms[-1]:.4e}    {margin:.4e}      {error:.3e}         {change:.3e}")
    orders = -np.diff(np.log2(norms))
    print("  Observed orders of max|b| on halving epsilon:", *(f"{p:.4f}" for p in orders))
    np.testing.assert_allclose(orders, 2., atol=.06)


if __name__ == "__main__":
    print("Three matched moments: rho, p and rho*q. Relative error is the largest of the three.")
    print("b denotes bump amplitudes. Margin bounds the occupation from below on the three bands.")
    print("c_d is the cubic coefficient in units of R_m. All results are quadrature diagnostics.")
    for state in STATES:
        check(state)
