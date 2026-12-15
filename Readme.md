![KING — Einstein–Euler and Einstein–Vlasov](IMG_9478.png)
# Gravitational collapse from rest in the RAR model

**Which traps light first, a fluid or a cloud of collisionless particles?** For the highly compact initial configurations studied here, the fluid reaches the trapping threshold first. The two times agree to leading order. Reducing the initial gap to the compactness threshold by a factor of four roughly halves both times and cuts the delay by a factor of eight.

*Trapping from rest for relativistic fermionic King data*\
*A comparison of Einstein–Vlasov and Einstein–Euler collapse*\
https://arxiv.org/abs/2612.20737 · 13 December 2026

**Robert Stańczy** · Instytut Matematyczny, University of Wrocław, Poland  
**Dorota Bors** · Faculty of Mathematics and Computer Science, University of Lodz, Poland

[Main result](#the-trapping-time) · [Numerical example](#numerical-example) · [Lean proof](#what-lean-verifies) · [Lean source on GitHub](https://github.com/stanczr-star/King/blob/main/RAR_Collapse_Taylor.lean) · [ArXiv](https://arxiv.org/abs/2612.20737) · [Presentation (PDF)](RAR_collapse_talk.pdf) · [Comic book – Boby and Dora: The Two Clocks (PDF)](Boby_and_Dora_The_Two_Clocks.pdf)
## What happens to light?

![Formation of trapped spheres](king-light.gif)

*The evolution of outgoing (blue) and ingoing (orange)
light fronts. The dashed circle marks the initial radius.*

Imagine a round shell of lamps flashing simultaneously. One wavefront travels inward and the other outward. Usually the outward wavefront grows. At the threshold its area is momentarily stationary. On a **future trapped sphere**, even the outward wavefront starts to shrink.

| Sphere | Outgoing light | Ingoing light | Compactness |
| --- | --- | --- | --- |
| Untrapped | Area grows | Area shrinks | $2m/R<1$ |
| Marginal | Area is stationary to first order | Area shrinks | $2m/R=1$ |
| Future trapped | Area shrinks | Area shrinks | $2m/R>1$ |

For a sphere of area $A=4\pi R^2$, the **null expansions** $\theta_+$ and $\theta_-$ measure the fractional rate of change of area along the two future light directions. With $G=c=1$, the compactness is $2m/R$, where $m$ is the enclosed Hawking mass. Here the ingoing expansion stays negative, so $2m/R=1$ marks the first zero of the outgoing expansion.

## One initial state, two evolutions

The Ruffini–Argüelles–Rueda (RAR) distribution assigns particle momenta up to an energy cutoff. **From rest** means that the initial bulk current vanishes. Individual particles still move, and their random motion supplies the initial pressure.

Both models start with the same geometry, energy density and isotropic pressure. They differ in how the pressure evolves.

| Model | What evolves | How pressure is determined |
| --- | --- | --- |
| Einstein–Euler (E) | A relativistic fluid | The RAR equation of state $p=p(\rho)$ fixes the pressure in the fluid frame. |
| Einstein–Vlasov (V) | A distribution of freely falling particles | Momentum averages determine the stresses. Radial and tangential pressures can separate. |

## The trapping time

Start with the paper’s family of time-symmetric, spherically symmetric data. The matter has compact support, the centre is regular and the geometry is asymptotically flat. The parameter $\delta$ measures how close the initial configuration is to trapping.

$$
\max_r \frac{2m_0(r)}{r}=1-\delta^2.
$$

At the unique maximum, let $\rho_{\ast}$ and $p_{\ast}$ be the initial density and pressure. Define $w=p_{\ast}/\rho_{\ast}$ and $R_{\ast}=(8\pi\rho_{\ast})^{-1/2}$.

**Which clock?** Start at this maximum. Launch inward and outward light rays toward one another from points at equal initial proper distances on either side. Their meeting points trace the observer’s path. Use this same construction in both models and record the proper time $\tau_i$ when the outgoing expansion first vanishes.

For each fixed admissible profile and fixed RAR parameters, the paper gives the following result for all sufficiently small $\delta>0$.

$$
\frac{\tau_i}{R_{\ast}}=\frac{2\delta}{1+w}+O(\delta^3),
\qquad i\in\{E,V\}.
$$

Strictly trapped spheres occur immediately after the crossing. The **delay for collisionless matter** is positive and cubic in $\delta$.

$$
\frac{\tau_V-\tau_E}{R_{\ast}}=C_{\mathrm{RAR}}\,\delta^3+o(\delta^3),
\qquad C_{\mathrm{RAR}}>0.
$$

The initial pressure-to-density ratio $w$ determines the common leading term. The delay also depends on how the radial pressure responds to contraction. This brings a fourth moment of the particle speed into the calculation.

<details>
<summary>Why is the delay positive?</summary>

At the initial maximum, let $a=dp/d\rho$ and let $q$ be one fifteenth of the energy-weighted mean of the fourth power of the particle speed. The paper obtains

$$
C_{\mathrm{RAR}}=
\frac{2\left[a(1+w)(1+3w)-(5w-1)(w-q)\right]}{3(1+w)^4}.
$$

The RAR moment inequalities give $0<w<a<1/3$ and $0<q<w/5$. The first term in the brackets exceeds $w$. The term being subtracted is smaller than $w$ because $5w-1<1$ and $0<w-q<w$. Hence the delay is strictly positive.

</details>

<details>
<summary>How does the metric function λ enter the clock?</summary>

In the paper’s coordinates the observer follows $x=0$. The metric and the observer’s proper time are

$$
g=e^{2\lambda(t,x)}(-dt^2+dx^2)+R(t,x)^2d\Omega^2,
\qquad
\tau(t)=\int_0^t e^{\lambda(s,0)}\,ds.
$$

Thus $e^{\lambda}$ converts a coordinate time interval into a proper time interval along the observer. The null expansions are $\theta_{\pm}=2e^{-\lambda}(R_t\pm R_x)/R$. Since the prefactor is positive, locating the outgoing zero amounts to solving $R_t+R_x=0$.

</details>

## Numerical example

For $\kappa=1/4$, $\chi=1$, $H_{\ast}=1/2$ and $R_{\ast}=1$, the initial state gives $w\approx0.13579$. At $\delta=1/8$ the initial peak compactness is $0.984375$. The fluid reaches the threshold at scaled time $\sigma_E\approx1.77338$ and the particles at $\sigma_V\approx1.77540$, where $\sigma=\tau/(R_{\ast}\delta)$.

At $\sigma=2$ both spheres are trapped, although the two radial pressures have moved in opposite directions.

| Observable at $\sigma=2$ | Fluid | Collisionless particles |
| --- | ---: | ---: |
| Compactness $2m/R$ | 1.004352 | 1.004293 |
| Change in radial pressure | +3.60% | −0.19% |

To test the cubic law, divide the delay by $R_{\ast}\delta^3$. The last column approaches the coefficient computed independently from the initial moments.

| $\delta$ | $\tau_E/(R_{\ast}\delta)$ | $\tau_V/(R_{\ast}\delta)$ | $(\tau_V-\tau_E)/(R_{\ast}\delta^3)$ |
| ---: | ---: | ---: | ---: |
| 1/8 | 1.7733757 | 1.7753976 | 0.1294022 |
| 1/16 | 1.7640288 | 1.7645268 | 0.1274716 |
| 1/32 | 1.7616744 | 1.7617984 | 0.1269861 |
| 1/64 | 1.7610847 | 1.7611157 | 0.1268646 |
| 1/128 | 1.7609372 | 1.7609450 | 0.1268342 |
| Limit | 1.7608881 | 1.7608881 | 0.1268241 |

The Python experiment in Appendix A of the manuscript evolves a local region around the initial maximum, finds the first zero of $R_t+R_x$ and integrates the clock rate to that zero. The predicted trapping time never enters the root search. The table shows a refined numerical calculation without a rigorous error bound.

## What Lean verifies

### Successful Lean verification

[![Verify RAR collapse](https://github.com/stanczr-star/King/actions/workflows/blank.yml/badge.svg)](https://github.com/stanczr-star/King/actions/workflows/blank.yml)

- **Status:** ✅ Success
- **Date:** 15 December 2026
- **Duration:** 3 minutes 58 seconds
- **Workflow:** [Verify RAR collapse #2](https://github.com/stanczr-star/King/actions/runs/49476526792)
- **Commit:** [`c6ef939`](https://github.com/stanczr-star/King/commit/c6ef939)
- **Lean version:** 4.24.0
- **Mathlib version:** 4.24.0
- **Theorems audited:** 214
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound`
- **No dependency on `sorryAx`**

The formalization was successfully compiled and its axiom
dependencies were checked independently on GitHub Actions.

The [Lean 4 source](https://github.com/stanczr-star/King/blob/main/RAR_Collapse_Taylor.lean) targets Lean 4.24.0 and Mathlib 4.24.0. The two main entry points cover different steps of the argument.

- `RAR.King.lemma_two` for the inequalities derived from the continuous RAR integrals.
- `RAR.Taylor.metric_collapse` for the Taylor remainder estimates, the first crossing along the observer, strict trapping and the positive cubic delay.

The second result assumes uniform bounds on metric derivatives, the initial data identities and the limiting field identities. The manuscript handles local existence, uniform regularity, propagation of the Einstein constraints and the connection to actual spacetime solutions. Those analytical steps remain outside the Lean proof.


## What follows from trapping?

Under the hypotheses of [Penrose’s singularity theorem](https://doi.org/10.1103/PhysRevLett.14.57), a trapped sphere implies future null geodesic incompleteness. The measured $\tau_i$ dates the local trapping threshold. It gives no time for a central singularity or for the formation of an event horizon.

For sufficiently close **smooth approximations of the kinetic data** at fixed small $\delta$, the paper applies results of [Dafermos](https://arxiv.org/abs/gr-qc/0403032) and [Dafermos–Rendall](https://arxiv.org/abs/gr-qc/0411075) to obtain a black hole and complete future null infinity. That stronger conclusion is restricted here to those smooth kinetic approximations.

The construction starts close to trapping. **Can a small perturbation of a static RAR star also lead to trapping?** This remains open for equilibria governed by the Tolman–Oppenheimer–Volkoff equations.

## Related work

- [Pelle et al. (2024), *Imaging fermionic dark matter cores at the centre of galaxies*](https://doi.org/10.1093/mnras/stae2152). Section 2 describes the extended RAR model.
- [Bors and Stańczy (2026), *Kinetic moment estimates and a one-sided Lyapunov barrier for the relativistic fermionic Michie–King equation*](https://arxiv.org/abs/2611.28278). This companion work studies the static problem.
- [Bors and Stańczy (2026), *Trapping from rest for relativistic fermionic King data - a comparison of Einstein-Vlasov and Einstein-Euler collapse*](https://arxiv.org/abs/2612.20737)
**Acknowledgement.** GPT-6.3 Astra (OpenAI) assisted with the mathematical derivation, manuscript preparation, Python implementation, Taylor estimates and Lean formalization.
