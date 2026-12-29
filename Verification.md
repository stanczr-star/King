# Which claims does Lean check?

[Manuscript](Trapping/Trapping_v2.pdf) · [Original module](RAR_Collapse_Taylor.lean) · [Extension](TrappingV2.lean) · [Audit](Audit.lean) · [Actions](https://github.com/stanczr-star/King/actions/workflows/blank.yml)

**Scope.** The proof begins with the King integrals and with explicit hypotheses on the evolution. A theorem about the evolution can use a field identity or an analytic estimate as a hypothesis. The audit checks the proof with exactly these hypotheses. It cannot certify that a given solution satisfies them.

## Reproduce the check

From a clean checkout of this repository with Git, Elan and a network connection, run

```sh
sh verify-collapse.sh
```

The pinned Lean and Mathlib versions are both 4.24.0. The script retrieves the Mathlib dependencies, builds both modules and checks the theorem list in `Audit.lean`. The two modules have **214 original and 91 additional audited declarations**. The report checks for the standard dependencies `propext`, `Classical.choice` and `Quot.sound`. The Python results are independent numerical tests.

## Where each numbered result enters

Entries beginning with `RAR` are in the original module. Other names below have the prefix `Trapping.` in the extension. Lengths in the path, clock and Bondi calculations are in units of the reference radius.

| Manuscript result and page | Checked implication and entry points | Inputs from the paper or other sources |
| --- | --- | --- |
| 1 · Trapping time, p. 1 | `RAR.Taylor.metric_collapse` obtains root, expansion signs, loss of radius and positive cubic delay. `Paths.refine_time`, `Consequences.compare_roots`, `Consequences.compare_clocks` and `Consequences.clock_order` handle the higher-order error. | Metric bounds, initial derivatives, limiting field identities, uniform residual estimates for the sharper order. |
| 2 · Strict slope, p. 2 | `RAR.King.lemma_two` differentiates the integrals and proves the strict inequalities. `physical_margin` gives the stronger bound $D>103w/60$. | Positive King parameters and positive enthalpy. No input from a numerical quadrature. |
| 3 · Local evolution, p. 5 | `RAR.Local.cutoff_width` controls the mismatch band. `Local.characteristic_limit` proves existence and uniqueness of a fixed point. `Local.both_constraints` propagates the two zero residuals along the null lines. | Construction of the invariant complete space, estimates along characteristics, smooth moving endpoints, Bianchi transport identities, uniform regularity and gluing. |
| 4 · Equal marginal radii, p. 8 | `Paths.null_crossing`, `Paths.refine_radius`, `Paths.path_split`, `Consequences.subtract_radii`, `physical_path`, `Consequences.path_family` and `Clocks.two_errors` cover root comparison, the factor $1/4$, uniqueness and location near $3/4$, and both clock estimates. | Joint Taylor and lapse estimates. In particular `physical_path` uses differentiable error bounds on the gap between the radii. |
| 5 · First slice, p. 10 | `Paths.first_unique`, `Paths.first_location`, `Paths.first_gain` and `Paths.first_delay` give the minimizer, inward displacement, gain and cancellation. | Localization, convexity and uniform value and derivative estimates on the rescaled graph. |
| 6 · Reversal, p. 10 | `Moments.blend_strict`, `Moments.slope_limit`, `Moments.reversal` and `Consequences.negative_delay` prove the sign change for the two-scale family given the limiting moments. | Construction of the switch and asymptotic integral estimates for its shrinking support. |
| 7 · Smooth data and mass, p. 11 | `Moments.integrated_band`, `Moments.match_three`, `Moments.occupation_bounds` and `Moments.same_coefficient` control the determinant, correction and coefficient. `Bondi.focus`, `Bondi.horizon_comparison`, `Bondi.collar_bound` and `Bondi.distinguished_bound` give the focusing and mass comparisons. | Smooth bump construction and error bounds, persistence of regularity, focusing inequality, smooth global continuation and the outermost horizon bound of Dafermos. |
| 8 · Dilated TOV profiles, p. 13 | `Shells.frame_acceleration`, `Shells.compactness_second_derivative` and `Shells.growth_strict` give the signs and quadratic growth. | Equilibrium relation, energy-frame equations and Taylor error. |
| 9 · Shrinking shells, p. 14 | `Shells.buchdahl`, `Shells.lyapunov_identity`, `Shells.shell_coordinate_limit` and `Shells.shell_limits` give the gap, dissipation and acceleration limits. | Hydrostatic integral inequality, centre construction, orbit control and the intermediate-scale ODE estimate. |
| 10 · Contracting core, p. 15 | `Shells.width_traps` uses an outer annulus at a fixed multiple of the central scale. `Shells.trapped_signs`, `Shells.width_obstruction`, `Shells.core_slope_limit` and `Shells.core_untrapped` give signs and the critical comparison. | Mass and expansion identities, density asymptotics, the upper density bound for the critical example and completion of the constraint data. |

The full Einstein–matter Cauchy problem, global causal structure and numerical error certification remain outside this formalization. In particular the Bondi estimates concern smooth data and use a global comparison hypothesis. The papers cited in the manuscript provide the global results. The historical [first verification](https://github.com/stanczr-star/King/actions/runs/49476526792) describes the earlier module only.

The authors describe their use of ChatGPT for derivations, formalization, programming and writing in the manuscript.
