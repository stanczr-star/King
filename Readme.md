![KING — Einstein–Euler and Einstein–Vlasov](IMG_9478.png)
# Gravitational collapse from rest in the RAR model

**Which traps light first, a fluid or a cloud of collisionless particles?** For the highly compact initial configurations studied here, the fluid reaches the trapping threshold first. The two times agree to leading order. Reducing the initial gap to the compactness threshold by a factor of four roughly halves both times and cuts the delay by a factor of eight.

*Trapping from rest for relativistic fermionic King data*\
*A comparison of Einstein–Vlasov and Einstein–Euler collapse*\
https://arxiv.org/abs/2612.20737 · First posted 13 December 2026

**Robert Stańczy** · Instytut Matematyczny, University of Wrocław, Poland  
**Dorota Bors** · Faculty of Mathematics and Computer Science, University of Łódź, Poland

[Manuscripts](#manuscripts) · [Main result](#the-trapping-time) · [Numerical example](#numerical-example) · [Lean proof](#what-lean-verifies) · [Lean for v1](RAR_Collapse_Taylor.lean) · [Lean for v2](TrappingV2.lean) · [Presentation (PDF)](RAR_collapse_talk.pdf) · [Comic book – Boby and Dora: The Two Clocks (PDF)](Boby_and_Dora_The_Two_Clocks.pdf)

## Manuscripts

**[GitHub v4 · PDF, 28 pages](Trapping/Trapping_Hong.pdf)** · [LaTeX](Trapping/Trapping_Hong.tex) · [Release notes](https://github.com/stanczr-star/King/releases/tag/trapping-hong-v4) · [Python programs and data](Trapping/ESM_1.zip) · [Reproduction guide](Trapping/README.md)

**What changed in v4?** The remark at the end of Section 8 (p. 12) compares our initial data with [C. M. Hong’s trapping criterion](https://hexagonmath.org/2612.10650v1). The new lemma and proof explain why a small initial gap to trapping on our spacelike slice does not suffice to apply Hong’s criterion at the marked sphere. The main results, their numbering and the numerical supplement are unchanged.

| Earlier version | Manuscript | Accompanying material |
| --- | --- | --- |
| [GitHub v3](https://github.com/stanczr-star/King/releases/tag/trapping-arma-v3) | [PDF, 27 pages](Trapping/Trapping_ARMA.pdf) · [LaTeX](Trapping/Trapping_ARMA.tex) | [Numerical supplement](Trapping/ESM_1.zip) · [v3 guide](https://github.com/stanczr-star/King/blob/trapping-arma-v3/Trapping/README.md) |
| [GitHub v2](https://github.com/stanczr-star/King/releases/tag/trapping-v2) | [PDF](Trapping/Trapping_v2.pdf) · [LaTeX](Trapping/Trapping_v2.tex) | [Lean proof map](Verification.md) · [Numerical tests](https://github.com/stanczr-star/King/tree/trapping-v2/Trapping) |
| [First preprint](https://arxiv.org/abs/2612.20737v1) | [PDF](Trapping/archive/Trapping_v1.pdf) | [Original repository](https://github.com/stanczr-star/King/tree/3af48f42a7788107f62cd7c196e4c982f278890a) · [Talk](RAR_collapse_talk.pdf) · [Comic](Boby_and_Dora_The_Two_Clocks.pdf) |

GitHub and [arXiv](https://arxiv.org/abs/2612.20737) use independent version numbers. The 27-page v3 manuscript prepared for *Archive for Rational Mechanics and Analysis* remains available above. It introduced the lower bound $c_d>6w/[5(1+w)^4]$ in Lemma 2 and a uniform existence time on fixed initial annuli in Section 5. The presentation and comic accompany the first preprint.

### Why the initial surface matters

Hong studies a gas on an initially untrapped ingoing null cone. Along each ingoing ray in his exterior, the areal radius increases towards the past through every larger radius. Our gas and fluid start on a time-symmetric spacelike slice.

In the kinetic solution, follow the ingoing light ray through the initial maximum of compactness. Towards the past its areal radius reaches a strict local maximum. Towards the future the same cone already contains trapped spheres. The lemma also rules out a full exterior of Hong’s form containing the marked marginal sphere with the same time orientation and ingoing direction. Other regions may still admit his criterion.

## Comparing the marginal radii

Let $s_i(\xi)$ be the radius when the outward expansion first vanishes on the path $x=\xi t$. Each evolution is evaluated at its own crossing. Write $c_d=C_{\mathrm{RAR}}>0$ for the coefficient of the kinetic time delay. Then

$$
\frac{s_V(\xi)-s_E(\xi)}{R_\ast}
 =(\xi-3/4)c_d\delta^4+O(\delta^6).
$$

| Measurement | Leading coefficient of the radius difference divided by $R_\ast\delta^4$ |
| --- | ---: |
| Marked observer | $-3c_d/4$ |
| Equal radii | $0$ at the limiting path speed $3/4$ |
| Outgoing null ray | $c_d/4$ |

There is a unique equal-radius path in this family, with $\xi_\delta=3/4+O(\delta^2)$. The proof controls one derivative of the error with respect to the path speed. The time delay has an $O(\delta^5)$ remainder. An example outside the RAR family reverses its sign.

The paper also constructs smooth kinetic data preserving three initial moments and obtains lower bounds on the final Bondi mass. These global conclusions apply to the smooth data. The [scope table](Verification.md) identifies the hypotheses used in each Lean proof, including those taken from the analytical argument.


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

For a sphere of area $A=4\pi R^2$, the **null expansions** $\theta_+$ and $\theta_-$ measure the fractional rate of change of area along the two future light directions. With $G=c=1$, the compactness is $2m/R$, where $m$ is the enclosed Hawking mass. Along the marked observer up to the first crossing, the ingoing expansion stays negative, so $2m/R=1$ marks the first zero of the outgoing expansion.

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
\frac{\tau_V-\tau_E}{R_{\ast}}=C_{\mathrm{RAR}} \delta^3+O(\delta^5),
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

The RAR moment inequalities give $0<w<a<1/3$ and $0<q<w/5$. The first term in the brackets exceeds $w$. The term being subtracted is smaller than $w$ because $5w-1<1$ and $0<w-q<w$. This proves positivity. Lemma 2 of the latest manuscript refines the estimate by treating $5w\leq 1$ and $5w>1$ separately.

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

The Python experiment in Section 14 and Appendix A of the latest manuscript evolves a local region around the initial maximum, finds the first zero of $R_t+R_x$ and integrates the clock rate to that zero. The predicted trapping time never enters the root search. The table shows a refined numerical calculation without a rigorous error bound.

## What Lean verifies

### Scope of the v2 proofs in v4

Results 1–10 retain their numbering. Page references in the [proof map](Verification.md) refer to v2. The new, unnumbered lemma in Section 8 of v4 has an analytical proof. The Lean audit does not cover it.

- **Lemma 2.** Write $\mathcal D=a(1+w)(1+3w)-(5w-1)(w-q)$. The Lean theorem `Trapping.physical_margin` gives $\mathcal D>103w/60$. The manuscript proves the stronger bound $\mathcal D>9w/5$ analytically.
- **Lemma 3.** Given a complete space, a self-map and the stated estimates, `Trapping.Local.characteristic_limit` proves convergence to a unique fixed point. Section 5 of the manuscript supplies the uniform estimates and constructs the Einstein–matter solutions.

### Lean audit for v2

[Extended Lean source](TrappingV2.lean) · [Proof map and hypotheses](Verification.md) · [All audited declarations](Audit.lean) · [Workflow history](https://github.com/stanczr-star/King/actions/workflows/blank.yml)

**[Verify RAR collapse #5](https://github.com/stanczr-star/King/actions/runs/52457668567) passed on 29 December 2026 in 5 min 27 s.** The [axiom audit](https://github.com/stanczr-star/King/actions/runs/52457668567/job/162278725744#step:4:68) passed for **305 theorems** at [d9b927c](https://github.com/stanczr-star/King/commit/d9b927c6759c2d4a0e413a0dd7afe1cbf6f90795). Every audited proof used only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

The original 214 entries are joined by 91 proofs covering parts of every numbered result in v2. Run `sh verify-collapse.sh` from the repository root with Elan installed. Lean and Mathlib are pinned to 4.24.0.

For example, `Trapping.physical_path` computes the sign of the delay from the actual King integrals and uses bounds on the radius difference and its derivative to prove a unique equal-radius path, with a quantitative location estimate. `Trapping.Bondi.focus` proves that a uniformly focusing outgoing ray reaches a first marginal sphere before the end of the given affine interval. Passing to the final mass requires a separate outermost-horizon comparison.

The code does not construct a global spacetime. The proof map lists which regularity, field and continuation estimates must be supplied. The following report is for the original version only.

### First-version Lean verification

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

The second result assumes uniform bounds on metric derivatives, the initial data identities and the limiting field identities. The extension checks a fixed-point argument and propagation from the two Bianchi transport identities. The derivation of those identities, the invariant regularity bounds and the construction of the spacetime remain analytical inputs.


## What follows from trapping?

Under the hypotheses of [Penrose’s singularity theorem](https://doi.org/10.1103/PhysRevLett.14.57), a trapped sphere implies future null geodesic incompleteness. The measured $\tau_i$ dates the local trapping threshold. It gives no time for a central singularity or for the formation of an event horizon.

For sufficiently close **smooth approximations of the kinetic data** at fixed small $\delta$, the paper applies results of [Dafermos](https://arxiv.org/abs/gr-qc/0403032) and [Dafermos–Rendall](https://arxiv.org/abs/gr-qc/0411075) to obtain a black hole and complete future null infinity. That stronger conclusion is restricted here to those smooth kinetic approximations.

The construction starts close to trapping. **Can a small perturbation of a static RAR star also lead to trapping?** This remains open for equilibria governed by the Tolman–Oppenheimer–Volkoff equations.

## Related work

- [C. M. Hong (2026), *Three Impossible Values in Einstein’s 1939 Binding-Energy Table and a Threshold for Gravitational Collapse*](https://hexagonmath.org/2612.10650v1). Proposition 2 and Theorem 2 give the setting for the [comparison in Section 8](#why-the-initial-surface-matters).
- [Pelle et al. (2024), *Imaging fermionic dark matter cores at the centre of galaxies*](https://doi.org/10.1093/mnras/stae2152). Section 2 describes the extended RAR model.
- [Bors and Stańczy (2026), *Kinetic moment estimates and a one-sided Lyapunov barrier for the relativistic fermionic Michie–King equation*](https://arxiv.org/abs/2611.28278). This companion work studies the static problem.
- [Stańczy and Bors (2026), *Trapping from rest for relativistic fermionic King data - a comparison of Einstein-Vlasov and Einstein-Euler collapse*](https://arxiv.org/abs/2612.20737)

**Acknowledgement.** The authors used OpenAI ChatGPT, including GPT-6.3 Astra in the original work, for mathematical derivations, preparation of the manuscript, numerical tests and Lean formalization.
