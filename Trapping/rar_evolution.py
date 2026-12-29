"""Short-time check of the RAR trapping-time expansion (Python 3, NumPy, SciPy).

Run python rar_evolution.py for the table or use --fine for a refinement check.
Use --trace to print Figure 1 data and --constraints to check both null constraints.
Distances and times in units R_* = 1. Only a small causal neighbourhood is
evolved. This is a diagnostic calculation, not an error-bounded simulation.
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
leading = 2./(1+w)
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

def simulate(delta, kinetic, fine, trace=False, constraints=False):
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
    data = []
    pressures = []
    for i in range(int(np.ceil(3*delta/dt))+1):
        U, G, b = y[1:4,N]
        data.append((i*dt,U+G,U-G,np.exp(b)))
        if trace:
            if kinetic:
                vr,ang,num = y[6:,N].reshape(3,-1)
                radius = y[0,N]
                eng = np.sqrt(1+vr*vr+ang/radius**2)
                radial_p = np.sum(num*vr**2/eng)*np.exp(-b)/radius**2
            else:
                dens,pres,_ = eos(y[6,N])
                radial_p = pres + (dens+pres)*np.sinh(y[7,N])**2
            pressures.append(radial_p/(K*pp))
            if i*dt >= 2.1*delta:
                break
        elif U+G < 0 and data[-3][1] < 0:
            break
        k1 = rhs(y,monitor=constraints)
        k2 = rhs(y+.5*dt*k1)
        k3 = rhs(y+.5*dt*k2)
        k4 = rhs(y+dt*k3)
        y += (dt/6)*(k1+2*k2+2*k3+k4)
    t, plus, minus, lapse = np.array(data).T
    assert np.isfinite(y).all() and (minus < 0.).all()
    if constraints:
        import sys
        print(f"delta={delta:.7f} {('Vlasov' if kinetic else 'Euler'):6} "
              f"max null residual={max_error:.4e}", file=sys.stderr)
    root = brentq(CubicSpline(t,plus),0.,t[-1],xtol=2.e-15)
    assert CubicSpline(t,minus)(root) < 0.
    if trace:
        clock = CubicSpline(t,lapse).antiderivative()
        sigma = (clock(t)-clock(0))/delta
        grid = np.linspace(0.,2.,21)
        compactness = 1.+plus*minus/lapse**2
        return np.array([grid, CubicSpline(sigma,compactness)(grid),
                         CubicSpline(sigma,pressures)(grid)]).T
    return CubicSpline(t,lapse).integrate(0.,root)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fine',action='store_true')
    parser.add_argument('--trace',action='store_true',
                        help='print the time traces for the figure as CSV')
    parser.add_argument('--constraints',action='store_true',
                        help='print null constraint residuals at x=0 to stderr')
    args = parser.parse_args()
    if args.trace:
        import sys
        fluid = simulate(1/8, False, args.fine, True, args.constraints)
        kinetic = simulate(1/8, True, args.fine, True, args.constraints)
        np.savetxt(sys.stdout, np.column_stack((fluid,kinetic[:,1:])),
                   delimiter=",",fmt="%.10f",comments="",
                   header="sigma,C_E,Pr_E_over_pstar,C_V,Pr_V_over_pstar")
        sys.exit(0)
    print('K, w, a, q, D =', K,w,a,q,D)
    print('delta      tau_E/d       tau_V/d      (tau_V-tau_E)/d^3')
    for d in (1/8,1/16,1/32,1/64,1/128):
        Te, Tv = (simulate(d,kinetic,args.fine,constraints=args.constraints) for kinetic in (False,True))
        print(f'{d:.7f}  {Te/d:.10f}  {Tv/d:.10f}    {(Tv-Te)/d**3:.10f}',flush=True)
    print(f'limit      {leading:.10f}  {leading:.10f}    {delay:.10f}')
