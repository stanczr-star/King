import RAR_Collapse_Taylor

/-!
# Trapping from rest — extended formal arguments (v2)
Robert Stańczy and Dorota Bors. See the accompanying scope table.
This module works from explicit estimates and field identities.
It does not formalize the Einstein Cauchy problem or global continuation.
Lean 4.24.0, mathlib v4.24.0.
-/

/-!
# Local characteristic iteration and propagation of the null constraints

X is the complete space of admissible iterates on a fixed shrinking patch.
The self-map and its Volterra estimate are analytic inputs, not an assertion
that the Einstein-matter systems have been constructed in Lean.
-/
noncomputable section
open Real Set Filter Topology intervalIntegral

namespace Trapping.Local

/-- A common time for contraction and a prescribed margin of admissibility.
K bounds the rate of departure from the initial range. -/
theorem common_time {C K b : ℝ} (hc : 0 ≤ C) (hk : 0 ≤ K) (hb : 0 < b) :
    ∃ T : ℝ, 0 < T ∧ C*T < 1 ∧ K*T < b := by
  let T := min (1/(1+C)) (b/(1+K))
  have ht : 0 < T := lt_min (by positivity) (by positivity)
  have h₁ : T*(1+C) ≤ 1 :=
    (le_div_iff₀ (by linarith : 0 < 1+C)).mp (min_le_left _ _)
  have h₂ : T*(1+K) ≤ b :=
    (le_div_iff₀ (by linarith : 0 < 1+K)).mp (min_le_right _ _)
  exact ⟨T,ht,by linarith,by linarith⟩

variable {X : Type*} [MetricSpace X]

/-- Comparison of two iterates along characteristics. 'sectionErr' measures
the difference on each time section. The two inequalities connecting it
to dist identify dist as the supremum distance on the patch. -/
structure Bounds (F : X → X) (sectionErr : X → X → ℝ → ℝ) (C T : ℝ) : Prop where
  hc : 0 ≤ C
  ht : 0 < T
  short : C*T < 1
  cont : ∀ x y, Continuous (sectionErr x y)
  upper : ∀ x y t, t ∈ Icc 0 T → sectionErr x y t ≤ dist x y
  cover : ∀ x y r, (∀ t ∈ Icc 0 T, sectionErr x y t ≤ r) → dist x y ≤ r
  step : ∀ x y t, t ∈ Icc 0 T →
    sectionErr (F x) (F y) t ≤ C * ∫ s in (0:ℝ)..t, sectionErr x y s

variable {F : X → X} {sectionErr : X → X → ℝ → ℝ} {C T : ℝ}

theorem contraction (B : Bounds F sectionErr C T) (x y : X) :
    dist (F x) (F y) ≤ C*T*dist x y := by
  apply B.cover
  intro t ht
  have hi := integral_mono_on (μ := MeasureTheory.volume)
    (g := fun _ => dist x y) ht.1
    ((B.cont x y).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    (fun s hs => B.upper x y s ⟨hs.1,hs.2.trans ht.2⟩)
  rw [integral_const,smul_eq_mul,sub_zero] at hi
  rw [mul_assoc]
  exact (B.step x y t ht).trans (mul_le_mul_of_nonneg_left
    (hi.trans (mul_le_mul_of_nonneg_right ht.2 dist_nonneg)) B.hc)

theorem step_continuous (B : Bounds F sectionErr C T) : Continuous F := by
  apply Metric.continuous_iff.mpr
  intro x ε hε
  refine ⟨ε,hε,?_⟩
  intro y hy
  have h := mul_le_mul_of_nonneg_right B.short.le (dist_nonneg : 0 ≤ dist y x)
  rw [one_mul] at h
  exact ((contraction B y x).trans h).trans_lt hy

/-- A posteriori error and sensitivity to a change in the step map. -/
theorem residual_estimate (B : Bounds F sectionErr C T) {x y : X} (hx : F x = x) :
    dist x y ≤ dist (F y) y / (1-C*T) := by
  rw [le_div_iff₀ (sub_pos.mpr B.short)]
  have h := contraction B x y
  rw [hx] at h
  linarith only [h,dist_triangle x (F y) y]

theorem unique (B : Bounds F sectionErr C T) {x y : X} (hx : F x = x) (hy : F y = y) :
    x = y := by
  have h := residual_estimate B (y := y) hx
  rw [hy,dist_self,zero_div] at h
  exact dist_eq_zero.mp (le_antisymm h dist_nonneg)

/-- A limit independent of the starting iterate, with a fixed-point
identity. The original Cauchy estimate gives the limit, after which
continuity identifies it and the residual inequality proves uniqueness. -/
theorem characteristic_limit [CompleteSpace X] (B : Bounds F sectionErr C T)
    (u : ℕ → X) (recurrence : ∀ n, u (n+1) = F (u n)) :
    ∃ x : X, Tendsto u atTop (𝓝 x) ∧ F x = x ∧ ∀ y, F y = y → y = x := by
  let e : ℕ → ℝ → ℝ := fun n => sectionErr (u n) (u (n+1))
  have step : ∀ n, ∀ t ∈ Icc 0 T, e (n+1) t ≤ C * ∫ s in (0:ℝ)..t, e n s := by
    intro n t ht
    have h := B.step (u n) (u (n+1)) t ht
    rw [← recurrence (n+1), ← recurrence n] at h
    exact h
  obtain ⟨x,hx⟩ := RAR.Local.iterate_converges u e B.hc B.ht
    (dist_nonneg : 0 ≤ dist (u 0) (u (0+1))) B.short
    (fun n => B.cont (u n) (u (n+1))) (B.upper (u 0) (u (0+1))) step
    (fun n r => B.cover (u n) (u (n+1)) r)
  have hf : Tendsto (fun n => F (u n)) atTop (𝓝 (F x)) :=
    ((step_continuous B).tendsto x).comp hx
  have hs : Tendsto (fun n => u (n+1)) atTop (𝓝 x) :=
    hx.comp (tendsto_add_atTop_nat 1)
  have he : (fun n => F (u n)) = (fun n => u (n+1)) :=
    funext (fun n => (recurrence n).symm)
  rw [he] at hf
  have hfix : F x = x := tendsto_nhds_unique hf hs
  exact ⟨x,hx,hfix,fun y hy => unique B hy hfix⟩

/-! ## Propagation along the two radial null families -/

theorem constant_zero {f : ℝ → ℝ} (hz : f 0 = 0)
    (hd : ∀ s ∈ Icc 0 T, HasDerivAt f 0 s) (t : ℝ) (ht : t ∈ Icc 0 T) :
    f t = 0 := by
  have hlo := RAR.Taylor.nonnegative (g := fun _ => 0) hz hd
    (fun _ _ => le_rfl) t ht
  have hhi := RAR.Taylor.nonnegative (f := fun s => -f s) (g := fun _ => 0)
    (by simp [hz]) (fun s hs => by simpa using (hd s hs).neg)
    (fun _ _ => le_rfl) t ht
  exact le_antisymm (by linarith) hlo

/-- The Bianchi transport equation on one null line. -/
theorem propagate {R Z : ℝ → ℝ} (hr : ∀ s ∈ Icc 0 T, 0 < R s)
    (initial : Z 0 = 0)
    (bianchi : ∀ s ∈ Icc 0 T, HasDerivAt (fun t => R t ^ 2 * Z t) 0 s)
    (t : ℝ) (ht : t ∈ Icc 0 T) : Z t = 0 := by
  have h := constant_zero (f := fun t => R t ^ 2 * Z t)
    (by simp [initial]) bianchi t ht
  exact (mul_eq_zero.mp h).resolve_left (pow_pos (hr t ht) 2).ne'

/-- The residuals Zuu and Zvv are evaluated on the respective lines
from the initial slice to the same event. -/
theorem both_constraints {Rv Ru Zuu Zvv : ℝ → ℝ}
    (hv : ∀ s ∈ Icc 0 T, 0 < Rv s) (hu : ∀ s ∈ Icc 0 T, 0 < Ru s)
    (h₀ : Zuu 0 = 0 ∧ Zvv 0 = 0)
    (dv : ∀ s ∈ Icc 0 T, HasDerivAt (fun t => Rv t ^ 2 * Zuu t) 0 s)
    (du : ∀ s ∈ Icc 0 T, HasDerivAt (fun t => Ru t ^ 2 * Zvv t) 0 s)
    (t : ℝ) (ht : t ∈ Icc 0 T) : Zuu t = 0 ∧ Zvv t = 0 :=
  ⟨propagate hv h₀.1 dv t ht,propagate hu h₀.2 du t ht⟩

end Trapping.Local

end

/-!
# Marginal events on a path and on a slice

This file uses R_* = 1. The input to the real-variable arguments is a
uniform Taylor or secant estimate, not the Einstein evolution itself.
The secant versions of derivative bounds avoid a choice of endpoint
derivative on a closed interval. The constants in the bounds are explicit.
-/

namespace Trapping.Paths

open Set

/-- An increasing crossing is unique, including among the endpoints. -/
theorem increasing_crossing {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn F (Icc a b)) (ha : F a < 0) (hb : 0 < F b)
    (hs : StrictMonoOn F (Icc a b)) :
    ∃! x, x ∈ Icc a b ∧ F x = 0 := by
  have hz : (0 : ℝ) ∈ Icc (F a) (F b) := ⟨ha.le, hb.le⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hc hz
  exact ⟨x, ⟨hx, hfx⟩, fun y hy => hs.injOn hy.1 hx (hy.2.trans hfx.symm)⟩

/-- Q is the perturbation of 1 - A*u in the outgoing null expansion.
Magnitude controls the endpoint signs, while a secant bound controls the
number of roots. M is the ingoing null expansion on the same path. -/
theorem null_crossing {A d C : ℝ} (hA : 0 < A) (_hd : 0 < d)
    (hsmall : C * d^2 < 1) (hslope : C * d^2 < A)
    {Q M : ℝ → ℝ} (hc : ContinuousOn Q (Icc 0 (2/A)))
    (hQ : ∀ u ∈ Icc 0 (2/A), |Q u| ≤ C * d^2)
    (hM : ∀ u ∈ Icc 0 (2/A), M u ≤ -1 - A*u + C*d^2)
    (hsec : ∀ x ∈ Icc 0 (2/A), ∀ y ∈ Icc 0 (2/A), x < y →
      Q y - Q x ≤ C * d^2 * (y-x)) :
    (∃! u, u ∈ Icc 0 (2/A) ∧ 1 - A*u + Q u = 0) ∧
    (∀ u ∈ Icc 0 (2/A), M u < 0) := by
  have ht : (0 : ℝ) ≤ 2/A := by positivity
  have h0 := (abs_le.mp (hQ 0 (left_mem_Icc.mpr ht))).1
  have h2 := (abs_le.mp (hQ (2/A) (right_mem_Icc.mpr ht))).2
  have hmul : A * (2/A) = 2 := by field_simp
  let F : ℝ → ℝ := fun u => A*u - 1 - Q u
  have hF : ContinuousOn F (Icc 0 (2/A)) :=
    ((continuousOn_const.mul continuousOn_id).sub continuousOn_const).sub hc
  have hleft : F 0 < 0 := by dsimp [F]; linarith
  have hright : 0 < F (2/A) := by dsimp [F]; linarith
  have hmono : StrictMonoOn F (Icc 0 (2/A)) := by
    intro x hx y hy hxy
    dsimp [F]
    linarith only [hsec x hx y hy hxy, mul_lt_mul_of_pos_right hslope (sub_pos.mpr hxy)]
  obtain ⟨u, hu, huniq⟩ := increasing_crossing ht hF hleft hright hmono
  constructor
  · refine ⟨u, ⟨hu.1, ?_⟩, ?_⟩
    · have h := hu.2
      dsimp [F] at h
      linarith
    · intro v hv
      apply huniq v
      refine ⟨hv.1, ?_⟩
      dsimp [F]
      linarith only [hv.2]
  · intro v hv
    linarith only [hM v hv, hsmall, mul_nonneg hA.le hv.1]

/-- On a root graph, the O(d²) estimate on the scaled time is quantitative. -/
theorem leading_time {A d C u q : ℝ} (hA : 0 < A) (hd : 0 < d)
    (hz : 1 - A*u + q = 0) (hq : |q| ≤ C*d^2) :
    |d*u - d/A| ≤ (C/A)*d^3 := by
  have h : d*u - d/A = d*q/A := by
    have he : q = A*u - 1 := by linarith
    rw [he]
    field_simp
  rw [h, abs_div, abs_of_pos hA, abs_mul, abs_of_pos hd]
  calc
    d * |q| / A ≤ d * (C*d^2) / A :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq hd.le) hA.le
    _ = _ := by ring

/-- P = (∂u + ∂y)g. The parameter b stands for beta squared. -/
noncomputable def correction (A b G J u y : ℝ) : ℝ :=
  b*y^2/2 + (A/2 + G*y)*u + G*u^2/2 + J*u^3/6

theorem jump_correction (A b G JV JE u y : ℝ) :
    correction A b G JV u y - correction A b G JE u y =
      (JV-JE)*u^3/6 := by
  unfold correction
  ring

/-- Conversion from the fourth time jet to the cubic delay coefficient. -/
theorem delay_coefficient {w D JV JE : ℝ} (hw : 0 < 1+w)
    (hj : JV-JE = D/4) :
    ((JV-JE)*(1/((1+w)/2))^3/6) / ((1+w)/2) = 2*D/(3*(1+w)^4) := by
  rw [hj]
  have hw' : 1+w ≠ 0 := ne_of_gt hw
  field_simp
  ring

/-- The subtracted root equations at u₀ supply the fifth-order delay. -/
theorem timing_error {d v e u pV pE c C : ℝ}
    (hv : |v - (d*u + d^3*pV)| ≤ C*d^5)
    (he : |e - (d*u + d^3*pE)| ≤ C*d^5)
    (hp : pV - pE = c) :
    |v-e - c*d^3| ≤ 2*C*d^5 := by
  rw [← hp]
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
  obtain ⟨he₁,he₂⟩ := abs_le.mp he
  apply abs_le.mpr
  constructor <;> linarith

theorem delay_positive {d v e c C : ℝ} (hd : 0 < d) (hs : C*d^2 < c)
    (ht : |v-e - c*d^3| ≤ C*d^5) : e < v := by
  linarith only [(abs_le.mp ht).1, mul_lt_mul_of_pos_right hs (pow_pos hd 3)]

/-- Proper time after removing the constant speed factor, or the affine
parameter. The two inputs are integrated errors on the common and extra
intervals. -/
theorem clock_transfer {d tV tE clockV clockE common c C K L : ℝ}
    (ht : |tV-tE - c*d^3| ≤ C*d^5)
    (hc : |common - clockE| ≤ K*d^5)
    (hx : |clockV - common - (tV-tE)| ≤ L*d^5) :
    |clockV-clockE - c*d^3| ≤ (C+K+L)*d^5 := by
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  apply abs_le.mpr
  constructor <;> linarith

theorem leading_displacement {A u x : ℝ} (hu : A*u = 1) :
    x*u - A*u^2/2 = (2*x-1)*u/2 := by
  linarith only [congrArg (fun z : ℝ => z*u) hu]

/-- Equal-coordinate displacement contributes c/4, changing the time
contributes (x-1)c. Their sum changes sign at 3/4. -/
theorem path_split {A u J c x : ℝ} (hu : A*u = 1)
    (hc : J*u^4/6 = c) :
    (x - A*u)*c + J*u^4/24 = (x - 3/4)*c := by
  rw [hu, ← hc]
  ring

theorem radius_error {sV sE same x c d K L : ℝ}
    (h₁ : |same - sE - c*d^4/4| ≤ K*d^6)
    (h₂ : |sV - same - (x-1)*c*d^4| ≤ L*d^6) :
    |sV-sE - (x-3/4)*c*d^4| ≤ (K+L)*d^6 := by
  obtain ⟨ha,hb⟩ := abs_le.mp h₁
  obtain ⟨he,hf⟩ := abs_le.mp h₂
  apply abs_le.mpr
  constructor <;> linarith

/-- A quantitative equal-radius path theorem with the O(d⁶) value error
and the secant form of the O(d⁶) derivative error as input. -/
theorem equal_radius_path {d c C : ℝ} {gap : ℝ → ℝ} (hd : 0 < d)
    (hc : 0 < c) (hsmall : C*d^2 < c/4)
    (hcont : ContinuousOn gap (Icc 0 1))
    (hval : ∀ x ∈ Icc (0 : ℝ) 1, |gap x - (x-3/4)*c*d^4| ≤ C*d^6)
    (hsec : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x < y →
      (c-C*d^2)*d^4*(y-x) ≤ gap y - gap x) :
    gap 0 < 0 ∧ 0 < gap 1 ∧ StrictMonoOn gap (Icc 0 1) ∧
    (∃! x, x ∈ Icc 0 1 ∧ gap x = 0) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, gap x = 0 → |x - 3/4| ≤ (C/c)*d^2) := by
  have h4 := pow_pos hd 4
  have hsmall' := mul_lt_mul_of_pos_right hsmall h4
  have h0 : gap 0 < 0 := by
    have hh := (abs_le.mp (hval 0 (left_mem_Icc.mpr zero_le_one))).2
    linarith only [hh, hsmall', mul_pos hc h4]
  have h1 : 0 < gap 1 := by
    have hh := (abs_le.mp (hval 1 (right_mem_Icc.mpr zero_le_one))).1
    linarith only [hh, hsmall']
  have hm : StrictMonoOn gap (Icc 0 1) := by
    intro x hx y hy hxy
    have hp : 0 < c-C*d^2 := by linarith
    exact sub_pos.mp (lt_of_lt_of_le (mul_pos (mul_pos hp h4) (sub_pos.mpr hxy))
      (hsec x hx y hy hxy))
  refine ⟨h0, h1, hm, increasing_crossing zero_le_one hcont h0 h1 hm, ?_⟩
  intro x hx hz
  have hr := hval x hx
  rw [hz, zero_sub, abs_neg, abs_mul, abs_mul, abs_of_pos hc, abs_of_pos h4] at hr
  apply le_of_not_gt
  intro hgt
  have hcontra := mul_lt_mul_of_pos_right hgt (mul_pos hc h4)
  have heq : C/c*d^2*(c*d^4) = C*d^6 := by
    field_simp
  linarith only [hcontra, heq, hr]

/-! ## The first slice

Here b = beta² and H(y) is the arrival time at d*y minus the arrival
time at zero, divided by d³. A common time coordinate is used on the
two slices. The preliminary localization to a compact interval and
the uniform Taylor estimates are assumptions.
-/

/-- Strict midpoint convexity suffices for uniqueness on a compact interval. -/
theorem first_unique {l r : ℝ} {H : ℝ → ℝ} (hlr : l ≤ r)
    (hc : ContinuousOn H (Icc l r))
    (hmid : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x ≠ y →
      2 * H ((x+y)/2) < H x + H y) :
    ∃! x, x ∈ Icc l r ∧ IsMinOn H (Icc l r) x := by
  obtain ⟨x, hx, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨l, left_mem_Icc.mpr hlr⟩ hc
  refine ⟨x, ⟨hx,hmin⟩, ?_⟩
  intro y hy
  by_contra hne
  have hm : (y+x)/2 ∈ Icc l r := by
    constructor
    · linarith only [hy.1.1, hx.1]
    · linarith only [hy.1.2, hx.2]
  have h₁ : H x ≤ H ((y+x)/2) := hmin hm
  have h₂ : H y ≤ H ((y+x)/2) := hy.2 hm
  linarith only [hmid y hy.1 x hx hne, h₁, h₂]

theorem inward_coefficient {w a slope : ℝ}
    (hw : w < 1) (ha : 0 ≤ a) (hs : slope < -2) :
    0 < (1-w-a*slope)/2 := by
  have hh : a*slope ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (by linarith)
  linarith

/-- Stationarity and the scaled derivative error give an O(d³) error in x.
The normalized derivative in this hypothesis is A times the derivative of H. -/
theorem first_location {l r A b G d C y : ℝ} {H : ℝ → ℝ}
    (hA : 0 < A) (hb : 0 < b) (hd : 0 < d)
    (hy : y ∈ Ioo l r) (hmin : IsMinOn H (Icc l r) y)
    (herr : |A * deriv H y - (b*y + G/A)| ≤ C*d^2)
    (hsmall : C*d^2 < G/A) :
    |d*y - (-(G/(A*b)))*d| ≤ (C/b)*d^3 ∧ d*y < 0 := by
  have hs : deriv H y = 0 :=
    (hmin.isLocalMin (Icc_mem_nhds hy.1 hy.2)).deriv_eq_zero
  rw [hs, mul_zero, zero_sub, abs_neg] at herr
  constructor
  · have he : d*y - (-(G/(A*b)))*d = d*(b*y + G/A)/b := by
      field_simp
      ring
    rw [he, abs_div, abs_of_pos hb, abs_mul, abs_of_pos hd]
    calc
      d * |b*y+G/A| / b ≤ d * (C*d^2) / b :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left herr hd.le) hb.le
      _ = _ := by ring
  · apply mul_neg_of_pos_of_neg hd
    by_contra h
    have hh := mul_nonneg hb.le (le_of_not_gt h)
    linarith only [hh, (abs_le.mp herr).2, hsmall]

noncomputable def bowl (A b G y : ℝ) : ℝ :=
  (b*y^2/2 + G*(1/A)*y)/A

theorem correction_on_slice (A b G J y : ℝ) :
    (correction A b G J (1/A) y - correction A b G J (1/A) 0)/A =
      bowl A b G y := by
  unfold correction bowl
  ring

theorem complete_square {A b : ℝ} (hA : 0 < A) (hb : 0 < b) (G y : ℝ) :
    bowl A b G y + G^2/(2*A^3*b) = b/(2*A)*(y + G/(A*b))^2 := by
  unfold bowl
  field_simp
  ring

/-- Compare the true minimizer with the vertex of the limiting quadratic.
A uniform value estimate alone controls the minimum to order d⁵. -/
theorem first_gain {l r A b G d C y : ℝ} {H : ℝ → ℝ}
    (hA : 0 < A) (hb : 0 < b) (hd : 0 < d)
    (hy : y ∈ Icc l r) (hmin : IsMinOn H (Icc l r) y)
    (hv : -(G/(A*b)) ∈ Icc l r)
    (he : ∀ z ∈ Icc l r, |H z - bowl A b G z| ≤ C*d^2) :
    |d^3 * H y + G^2/(2*A^3*b)*d^3| ≤ C*d^5 := by
  have hlow : 0 ≤ bowl A b G y + G^2/(2*A^3*b) := by
    rw [complete_square hA hb G y]
    positivity
  have hver := complete_square hA hb G (-(G/(A*b)))
  rw [neg_add_cancel, zero_pow (by decide : 2 ≠ 0), mul_zero] at hver
  have hcmp : H y ≤ H (-(G/(A*b))) := hmin hv
  have herror : |H y + G^2/(2*A^3*b)| ≤ C*d^2 := by
    apply abs_le.mpr
    constructor
    · linarith only [hlow, (abs_le.mp (he y hy)).1]
    · linarith only [hcmp, hver, (abs_le.mp (he _ hv)).2]
  have heq : d^3 * H y + G^2/(2*A^3*b)*d^3 = d^3 * (H y + G^2/(2*A^3*b)) := by ring
  rw [heq, abs_mul, abs_of_pos (pow_pos hd 3)]
  calc
    _ ≤ d^3 * (C*d^2) := mul_le_mul_of_nonneg_left herror (pow_pos hd 3).le
    _ = _ := by ring

/-- The common inward gain cancels when comparing the two first times. -/
theorem first_delay {v e firstV firstE d c gain C K L : ℝ}
    (hgap : |v-e - c*d^3| ≤ C*d^5)
    (hv : |firstV-v + gain*d^3| ≤ K*d^5)
    (he : |firstE-e + gain*d^3| ≤ L*d^5) :
    |firstV-firstE - c*d^3| ≤ (C+K+L)*d^5 := by
  obtain ⟨ha,hb⟩ := abs_le.mp hgap
  obtain ⟨hj,hk⟩ := abs_le.mp hv
  obtain ⟨hm,hn⟩ := abs_le.mp he
  apply abs_le.mpr
  constructor <;> linarith


/-- Substitution in the root equation. The Lipschitz bound is on the
path-restricted P(u,xi*u); p and p₀ denote its values at v and u₀. -/
theorem refine_time {A d u v p p₀ B K L : ℝ} (hA : 0 < A) (hd : 0 < d)
    (hu : A*u = 1) (hnear : |v-u| ≤ B*d^2) (hL : 0 ≤ L)
    (hlip : |p-p₀| ≤ L*|v-u|) (hres : |A*v - 1 - d^2*p| ≤ K*d^4) :
    |d*v - (d*u + d^3*(p₀/A))| ≤ ((K+L*B)/A)*d^5 := by
  have hp := hlip.trans (mul_le_mul_of_nonneg_left hnear hL)
  have he : |d^2*(p-p₀)| ≤ d^2*(L*(B*d^2)) := by
    rw [abs_mul, abs_of_pos (pow_pos hd 2)]
    exact mul_le_mul_of_nonneg_left hp (pow_pos hd 2).le
  have hs : |A*v - A*u - d^2*p₀| ≤ (K+L*B)*d^4 := by
    rw [hu]
    obtain ⟨hl,hh⟩ := abs_le.mp hres
    obtain ⟨hm,hn⟩ := abs_le.mp he
    apply abs_le.mpr
    constructor <;> linarith
  have hid : d*v - (d*u + d^3*(p₀/A)) = d*(A*v - A*u - d^2*p₀)/A := by
    field_simp
    ring
  rw [hid, abs_div, abs_of_pos hA, abs_mul, abs_of_pos hd]
  calc
    _ ≤ d*((K+L*B)*d^4)/A :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hd.le) hA.le
    _ = _ := by ring

/-- Substitution in the joint radius expansion. Here v is the actual
scaled time, u the leading root, and p the second-order time correction.
The last two hypotheses bound the variation of g along this path and the
error at the actual crossing, respectively. -/
theorem refine_radius {A d u v x p r s g g₀ B K L M : ℝ}
    (hA : 0 < A) (hd : 0 < d) (hx : |x-A*u| ≤ 1)
    (hnear : |v-u| ≤ B*d^2) (ht : |v-u-d^2*p| ≤ K*d^4)
    (hg : |g-g₀| ≤ L*d^2)
    (hs : |s - (r + d^2*(x*v-A*v^2/2) + d^4*g)| ≤ M*d^6) :
    |s - (r + d^2*(x*u-A*u^2/2) + d^4*((x-A*u)*p+g₀))| ≤
      (M+K+A/2*B^2+L)*d^6 := by
  have ht' : |d^2*((x-A*u)*(v-u-d^2*p))| ≤ d^2*(1*(K*d^4)) := by
    rw [abs_mul, abs_of_pos (pow_pos hd 2), abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hx ht (abs_nonneg _) zero_le_one) (pow_pos hd 2).le
  have hsq := pow_le_pow_left₀ (abs_nonneg (v-u)) hnear 2
  rw [sq_abs] at hsq
  have hq := mul_le_mul_of_nonneg_left hsq (show 0 ≤ d^2*(A/2) by positivity)
  have hq0 : 0 ≤ d^2*(A/2)*(v-u)^2 := by positivity
  have hg' : |d^4*(g-g₀)| ≤ d^4*(L*d^2) := by
    rw [abs_mul, abs_of_pos (pow_pos hd 4)]
    exact mul_le_mul_of_nonneg_left hg (pow_pos hd 4).le
  obtain ⟨ha,hb⟩ := abs_le.mp hs
  obtain ⟨he,hf⟩ := abs_le.mp ht'
  obtain ⟨hi,hj⟩ := abs_le.mp hg'
  apply abs_le.mpr
  constructor <;> linarith only [ha,hb,he,hf,hi,hj,hq,hq0]

end Trapping.Paths

/-!
For a timelike path the rate below omits the constant positive factor
sqrt(1-xi²). For the outward ray the normalized affine rate is the
square of the lapse. The two paths are handled by p = 1 and p = 2.
-/
namespace Trapping.Clocks

open Set intervalIntegral

noncomputable def clock (N : ℝ → ℝ) (p : ℕ) (T : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..T, (N t)^p

theorem affine_rate (u : ℝ) : Real.exp (2*u) = (Real.exp u)^2 := by
  rw [two_mul, Real.exp_add, pow_two]

theorem rate_positive (u : ℝ) (p : ℕ) : 0 < (Real.exp u)^p :=
  pow_pos (Real.exp_pos u) p

/-- Uniform estimate for the two possible clock rates. -/
theorem rate_gap {v e B : ℝ} {p : ℕ} (hp : p = 1 ∨ p = 2)
    (hv : |v-1| ≤ 1) (he : |e-1| ≤ 1) (h : |v-e| ≤ B) :
    |v^p-e^p| ≤ 4*B := by
  have hb : 0 ≤ B := (abs_nonneg _).trans h
  rcases hp with rfl | rfl
  · rw [pow_one, pow_one]
    linarith
  · obtain ⟨hl,hu⟩ := abs_le.mp hv
    obtain ⟨hm,hn⟩ := abs_le.mp he
    have hs : |v+e| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [show v^2-e^2 = (v+e)*(v-e) by ring, abs_mul]
    exact mul_le_mul hs h (abs_nonneg _) (by norm_num)

/-- A pointwise bound propagated over a variable time interval. -/
theorem integral_error {f g : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Icc a b, |f t - g t| ≤ B) :
    |(∫ t in a..b, f t) - (∫ t in a..b, g t)| ≤ (b-a)*B := by
  have hi := integral_mono_on (μ := MeasureTheory.volume)
    (f := fun t => f t - g t) (g := fun _ => B) hab
    ((hf.sub hg).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    (fun t ht => (abs_le.mp (h t ht)).2)
  have lo := integral_mono_on (μ := MeasureTheory.volume)
    (f := fun _ => -B) (g := fun t => f t - g t) hab
    (continuous_const.intervalIntegrable _ _) ((hf.sub hg).intervalIntegrable _ _)
    (fun t ht => (abs_le.mp (h t ht)).1)
  rw [integral_const, smul_eq_mul] at hi lo
  rw [← integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  rw [mul_neg] at lo
  exact abs_le.mpr ⟨lo, hi⟩

/-- Integrated errors entering the clock transfer. The common interval
has length at most U*d and the extra one has length at most W*d³. -/
theorem two_errors {V E : ℝ → ℝ} {p : ℕ} (hp : p = 1 ∨ p = 2)
    {d a b U W K L : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hab : a ≤ b)
    (hu : a ≤ U*d) (hw : b-a ≤ W*d^3) (hk : 0 ≤ K) (hl : 0 ≤ L)
    (hs : L*d^2 ≤ 1) (hv : Continuous V) (he : Continuous E)
    (hV : ∀ t ∈ Icc 0 b, |V t - 1| ≤ L*d^2)
    (hE : ∀ t ∈ Icc 0 a, |E t - 1| ≤ L*d^2)
    (hmatch : ∀ t ∈ Icc 0 a, |V t - E t| ≤ K*d^4) :
    |clock V p a - clock E p a| ≤ (4*U*K)*d^5 ∧
    |clock V p b - clock V p a - (b-a)| ≤ (4*W*L)*d^5 := by
  have cv : Continuous (fun t => (V t)^p) := hv.pow p
  have ce : Continuous (fun t => (E t)^p) := he.pow p
  constructor
  · have hc := integral_error (B := 4*(K*d^4)) ha cv ce (fun t ht =>
      rate_gap hp ((hV t ⟨ht.1,ht.2.trans hab⟩).trans hs)
        ((hE t ht).trans hs) (hmatch t ht))
    rw [sub_zero] at hc
    exact hc.trans ((mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 4*(K*d^4))).trans
      (le_of_eq (by ring)))
  · have hextra := integral_error (B := 4*(L*d^2)) hab cv
      (continuous_const (y := (1:ℝ))) (by
        intro t ht
        have h := hV t ⟨ha.trans ht.1,ht.2⟩
        simpa only [one_pow] using rate_gap hp (h.trans hs)
          (by norm_num : |(1:ℝ)-1| ≤ 1) h)
    rw [integral_const, smul_eq_mul, mul_one] at hextra
    have hadd := integral_add_adjacent_intervals (cv.intervalIntegrable 0 a)
      (cv.intervalIntegrable a b) (μ := MeasureTheory.volume)
    unfold clock
    rw [← hadd, add_sub_cancel_left]
    exact hextra.trans ((mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 4*(L*d^2))).trans
      (le_of_eq (by ring)))

theorem positive_delay {d v e c C : ℝ} (hd : 0 < d) (hs : C*d^2 < c)
    (h : |v-e-c*d^3| ≤ C*d^5) : e < v := by
  linarith only [(abs_le.mp h).1, mul_lt_mul_of_pos_right hs (pow_pos hd 3)]

theorem proper_sign {x v e : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (h : e < v) :
    Real.sqrt (1-x^2)*e < Real.sqrt (1-x^2)*v := by
  have hpos : 0 < 1-x^2 := by
    linarith only [mul_pos (sub_pos.mpr hx') (show 0 < 1+x by linarith)]
  exact mul_lt_mul_of_pos_left h (Real.sqrt_pos.2 hpos)

end Trapping.Clocks

/-!
Moment algebra for Sections 2, 10 and 11. The RAR integral and cutoff
differentiation proof is in RAR.King.lemma_two in the original module.
Here the input for the two-scale limit is convergence of three unscaled
integrals and divergence of the fourth. For matching, each band is modeled
by its action on quadratic polynomials in the squared speed. This module
does not construct the smooth bumps or prove the spacetime estimates.
-/
noncomputable section
open Filter Set Topology

namespace Trapping.Moments

def jump (w a q : ℝ) : ℝ := a * (1+w) * (1+3*w) - (5*w-1) * (w-q)
def cubic (w a q : ℝ) : ℝ := 2 * jump w a q / (3*(1+w)^4)
def slope (A B C : ℝ) : ℝ := (4*A+3*B)/(3*(4*A+5*B+C))

/-- The subluminal bound uses only the signs of the three integrals. -/
theorem slope_bounds {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 ≤ C) :
    0 < slope A B C ∧ slope A B C < 1/3 := by
  unfold slope
  refine ⟨by positivity, (div_lt_iff₀ (by positivity : 0 < 3*(4*A+5*B+C))).2 ?_⟩
  linarith

/-- w_H is the strictly positive covariance. This is the quotient rule
written without divisions, with r = rho and s = rho_H. -/
theorem strict_slope {r s p pH wH : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hquot : r^2*wH = pH*r - p*s) (hcov : 0 < wH) : p/r < pH/s := by
  apply (div_lt_div_iff₀ hr hs).2
  have hv : 0 < r^2*wH := by positivity
  rw [hquot] at hv
  exact sub_pos.mp hv

/-- A quantitative version of strict positivity, including both sides
of 5 w = 1. The square is the remainder in completing the quadratic. -/
theorem jump_margin {w a q : ℝ} (hw : 0 < w) (ha : w < a)
    (hq : 0 < q) (hb : q < w/5) : (103/60)*w < jump w a q := by
  have h₁ : 0 < (a-w)*(1+w)*(1+3*w) :=
    mul_pos (mul_pos (sub_pos.mpr ha) (by positivity)) (by positivity)
  have h₂ : 0 < 5*w*q := by positivity
  have h₃ : 0 ≤ 3*w*(w-1/6)^2 := by positivity
  unfold jump
  linarith only [h₁, h₂, h₃, hb]

theorem delay_positive {w a q : ℝ} (hw : 0 < w) (ha : w < a)
    (hq : 0 < q) (hb : q < w/5) : 0 < cubic w a q := by
  have hd : 0 < jump w a q := lt_trans (by positivity) (jump_margin hw ha hq hb)
  unfold cubic
  positivity

/-- The normalized two-scale occupation with m = 1/nu. -/
def blend (F θ : ℝ → ℝ) (m y : ℝ) : ℝ := (F y + m * θ y)/(1+m)

theorem blend_strict {F θ : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hf : StrictAntiOn F (Icc 0 1)) (ht : AntitoneOn θ (Icc 0 1)) :
    StrictAntiOn (blend F θ m) (Icc 0 1) := by
  intro x hx y hy hxy
  unfold blend
  exact div_lt_div_of_pos_right (add_lt_add_of_lt_of_le (hf hx hy hxy)
    (mul_le_mul_of_nonneg_left (ht hx hy hxy.le) hm.le)) (by positivity)

theorem blend_range {F θ : ℝ → ℝ} {m y : ℝ} (hm : 0 < m)
    (hf : F y ∈ Icc (0:ℝ) 1) (ht : θ y ∈ Icc (0:ℝ) 1) :
    blend F θ m y ∈ Icc (0:ℝ) 1 := by
  unfold blend
  refine ⟨div_nonneg (add_nonneg hf.1 (mul_nonneg hm.le ht.1)) (by positivity),
    (div_le_iff₀ (by positivity : 0 < 1+m)).2 ?_⟩
  linarith only [hf.2, mul_le_mul_of_nonneg_left ht.2 hm.le]

variable {ι : Type*} {l : Filter ι}

/-- The diverging moment C forces the slope to vanish. -/
theorem slope_limit {A B C : ι → ℝ} {a b : ℝ}
    (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b))
    (hC : Tendsto C l atTop) :
    Tendsto (fun n => slope (A n) (B n) (C n)) l (𝓝 0) := by
  have hi : Tendsto (fun n => (C n)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hC
  have hn := ((hA.const_mul 4).add (hB.const_mul 3)).mul hi
  have hd := ((((hA.const_mul 4).add (hB.const_mul 5)).mul hi).add
    (tendsto_const_nhds (x := (1:ℝ)))).const_mul 3
  have ht := hn.div hd (by norm_num)
  rw [mul_zero, zero_div] at ht
  apply ht.congr'
  filter_upwards [hC.eventually (eventually_gt_atTop (0:ℝ))] with i h
  change (4*A i+3*B i)*(C i)⁻¹/(3*((4*A i+5*B i)*(C i)⁻¹+1)) =
    slope (A i) (B i) (C i)
  unfold slope
  rw [show (4*A i+5*B i)*(C i)⁻¹+1 = (4*A i+5*B i+C i)*(C i)⁻¹ by
    rw [add_mul (4*A i+5*B i) (C i), mul_inv_cancel₀ h.ne']]
  rw [← mul_assoc, mul_div_mul_right _ _ (inv_ne_zero h.ne')]

/-- At fixed H, Q is the integral for rho*q, with the factor 1/15.
The common multiplicative normalization cancels in all three ratios. -/
theorem reversal {A B C Q : ι → ℝ} {a b q : ℝ}
    (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b))
    (hC : Tendsto C l atTop) (hQ : Tendsto Q l (𝓝 q))
    (hr : 0 < a+b) (hw : 1/5 < (a/3)/(a+b)) (hq : q/(a+b) < (a/3)/(a+b)) :
    ∀ᶠ i in l, cubic ((A i/3)/(A i+B i)) (slope (A i) (B i) (C i))
      (Q i/(A i+B i)) < 0 := by
  have wlim := (hA.div_const 3).div (hA.add hB) hr.ne'
  have qlim := hQ.div (hA.add hB) hr.ne'
  have alim := slope_limit hA hB hC
  have one : Tendsto (fun _ : ι => (1:ℝ)) l (𝓝 1) := tendsto_const_nhds
  have jlim := ((alim.mul (one.add wlim)).mul (one.add (wlim.const_mul 3))).sub
    (((wlim.const_mul 5).sub one).mul (wlim.sub qlim))
  have hn : 0 < (5*((a/3)/(a+b))-1)*((a/3)/(a+b)-q/(a+b)) :=
    mul_pos (by linarith) (sub_pos.mpr hq)
  have hj := jlim.eventually_lt_const (show
    0*(1+(a/3)/(a+b))*(1+3*((a/3)/(a+b))) -
      (5*((a/3)/(a+b))-1)*((a/3)/(a+b)-q/(a+b)) < 0 by linarith only [hn])
  filter_upwards [hj, wlim.eventually_const_lt (show 0 < (a/3)/(a+b) by linarith)]
    with i hi hp
  change jump ((A i/3)/(A i+B i)) (slope (A i) (B i) (C i)) (Q i/(A i+B i)) < 0 at hi
  unfold cubic
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hi)
    (by positivity)

/-- Coordinates are density, pressure and density times q. -/
structure Col where
  r : ℝ
  p : ℝ
  q : ℝ

def det (a b c : Col) : ℝ :=
  a.r*(b.p*c.q-b.q*c.p) + a.p*(b.q*c.r-b.r*c.q) + a.q*(b.r*c.p-b.p*c.r)

def point (t : ℝ) : Col := ⟨1,t/3,t^2/15⟩

theorem vandermonde {x y z : ℝ} (hxy : x < y) (hyz : y < z) :
    0 < det (point x) (point y) (point z) := by
  have he : det (point x) (point y) (point z) = (y-x)*(z-x)*(z-y)/45 := by
    simp only [det, point]
    ring
  rw [he]
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr hxy)
    (sub_pos.mpr (hxy.trans hyz))) (sub_pos.mpr hyz)) (by norm_num)

/-- A positive band functional on the span of 1, t/3, t^2/15, t=v^2. -/
def Band (S : Set ℝ) (a : Col) : Prop :=
  ∀ x y z : ℝ, (∀ t ∈ S, 0 < x + y*(t/3) + z*(t^2/15)) →
    0 < x*a.r + y*a.p + z*a.q

theorem band_first {S : Set ℝ} {a b c : Col} (h : Band S a)
    (hp : ∀ t ∈ S, 0 < det (point t) b c) : 0 < det a b c := by
  have hh := h (b.p*c.q-b.q*c.p) (b.q*c.r-b.r*c.q) (b.r*c.p-b.p*c.r) (by
    intro t ht
    simpa only [det, point, one_mul, mul_one, mul_comm] using hp t ht)
  simpa only [det, mul_comm] using hh

theorem cycle (a b c : Col) : det a b c = det b c a := by
  unfold det
  ring

/-- Lift the pointwise Vandermonde inequality to three positive bands. -/
theorem ordered_det {X Y Z : Set ℝ} {a b c : Col}
    (ha : Band X a) (hb : Band Y b) (hc : Band Z c)
    (hxy : ∀ x ∈ X, ∀ y ∈ Y, x < y) (hyz : ∀ y ∈ Y, ∀ z ∈ Z, y < z) :
    0 < det a b c := by
  apply band_first ha
  intro x hx
  rw [cycle]
  apply band_first hb
  intro y hy
  rw [cycle]
  apply band_first hc
  intro z hz
  rw [cycle]
  exact vandermonde (hxy x hx y hy) (hyz y hy z hz)

/-- Cramer's rule, with no restriction on the signs of the coefficients. -/
theorem solve (a b c d : Col) (h : 0 < det a b c) :
    ∃ x y z : ℝ, x*a.r+y*b.r+z*c.r = d.r ∧
      x*a.p+y*b.p+z*c.p = d.p ∧ x*a.q+y*b.q+z*c.q = d.q := by
  refine ⟨det d b c/det a b c, det a d c/det a b c, det a b d/det a b c, ?_, ?_, ?_⟩
  all_goals
    field_simp [h.ne']
    unfold det
    ring

/-- The scalar identity applies independently to each of the three rows. -/
theorem taper {old base row χ : ℝ} (hrow : row = old-base) (hχ : χ ∈ Icc (0:ℝ) 1)
    (h : base ≤ old) :
    base+χ*row = old-(1-χ)*(old-base) ∧ base+χ*row ≤ old ∧
    (χ = 1 → base+χ*row = old) := by
  rw [hrow]
  refine ⟨by ring, ?_, ?_⟩
  · linarith only [mul_nonneg (sub_nonneg.mpr hχ.2) (sub_nonneg.mpr h)]
  · intro ht
    rw [ht]
    ring

/-- Pointwise preservation of the occupation bounds on a bump support. -/
theorem occupation_bounds {base margin perturb χ : ℝ}
    (hb : margin ≤ base) (hu : base ≤ 1-margin)
    (hp : |perturb| ≤ margin) (hχ : χ ∈ Icc (0:ℝ) 1) :
    base+χ*perturb ∈ Icc (0:ℝ) 1 := by
  have hm : |χ*perturb| ≤ margin := by
    rw [abs_mul, abs_of_nonneg hχ.1]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hχ.2) hp
  exact ⟨by linarith [(abs_le.mp hm).1], by linarith [(abs_le.mp hm).2]⟩

/-- The leading law is unchanged when the three matching equations hold
and the same fluid slope is used. -/
theorem same_coefficient {u v : Col} (a : ℝ)
    (hr : u.r = v.r) (hp : u.p = v.p) (hq : u.q = v.q) :
    cubic (u.p/u.r) a (u.q/u.r) = cubic (v.p/v.r) a (v.q/v.r) := by
  rw [hr, hp, hq]



open MeasureTheory intervalIntegral

/-- W absorbs the bump and the density weight; T is squared speed.
Use a bounded interval in the interior of momentum space. -/
def integrated (u v : ℝ) (W T : ℝ → ℝ) : Col :=
  ⟨(∫ t in u..v, W t), (∫ t in u..v, W t * (T t/3)),
    (∫ t in u..v, W t * (T t ^ 2 / 15))⟩

/-- Positivity of the band functional follows from positivity in the
open interval. In particular both endpoints can have weight zero. -/
theorem integrated_band {u v : ℝ} {S : Set ℝ} {W T : ℝ → ℝ}
    (huv : u < v) (hw : Continuous W) (ht : Continuous T)
    (hp : ∀ t ∈ Ioo u v, 0 < W t) (hs : ∀ t ∈ Ioo u v, T t ∈ S) :
    Band S (integrated u v W T) := by
  intro x y z h
  have h₀ : Continuous (fun t => x*W t) := by fun_prop
  have h₁ : Continuous (fun t => y*(W t*(T t/3))) := by fun_prop
  have h₂ : Continuous (fun t => z*(W t*(T t^2/15))) := by fun_prop
  have HH : 0 < ∫ t in u..v,
      x*W t + y*(W t*(T t/3)) + z*(W t*(T t^2/15)) := by
    refine intervalIntegral_pos_of_pos_on
      (((h₀.add h₁).add h₂).intervalIntegrable _ _) ?_ huv
    intro t ht'
    have hpos := mul_pos (hp t ht') (h (T t) (hs t ht'))
    linarith only [hpos]
  rw [integral_add ((h₀.add h₁).intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    integral_add (h₀.intervalIntegrable _ _) (h₁.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at HH
  exact HH

/-- Restoring three target moments by correcting the three band weights.
All three coefficients are solved simultaneously. -/
theorem match_three {X Y Z : Set ℝ} {a b c : Col} (smooth sharp : Col)
    (ha : Band X a) (hb : Band Y b) (hc : Band Z c)
    (hxy : ∀ x ∈ X, ∀ y ∈ Y, x < y) (hyz : ∀ y ∈ Y, ∀ z ∈ Z, y < z) :
    ∃ x y z : ℝ, smooth.r+(x*a.r+y*b.r+z*c.r) = sharp.r ∧
      smooth.p+(x*a.p+y*b.p+z*c.p) = sharp.p ∧
      smooth.q+(x*a.q+y*b.q+z*c.q) = sharp.q := by
  obtain ⟨x,y,z,hr,hp,hq⟩ := solve a b c
    ⟨sharp.r-smooth.r, sharp.p-smooth.p, sharp.q-smooth.q⟩
    (ordered_det ha hb hc hxy hyz)
  change x*a.r+y*b.r+z*c.r = sharp.r-smooth.r at hr
  change x*a.p+y*b.p+z*c.p = sharp.p-smooth.p at hp
  change x*a.q+y*b.q+z*c.q = sharp.q-smooth.q at hq
  refine ⟨x,y,z,?_,?_,?_⟩
  · rw [hr]
    ring
  · rw [hp]
    ring
  · rw [hq]
    ring

end Trapping.Moments

end

/-!
# Null focusing and Bondi estimates (Section 11)
All lengths are in units of R_*. The horizon comparison is the global,
external input from the Dafermos theorem. No smooth global development
or conformal completion is constructed here.
-/
namespace Trapping.Bondi
open Set

/-- A negative upper bound for acceleration gives a quantitative first
zero of the expansion, strict focusing afterwards and a lower bound for
the marginal radius. Time here is affine parameter. -/
theorem focus {T c : ℝ} {r v a : ℝ → ℝ}
    (ht : 0 < T) (hc : 0 < c) (hv : 0 < v 0) (hshort : v 0 < c*T)
    (dr : ∀ t ∈ Icc 0 T, HasDerivAt r (v t) t)
    (dv : ∀ t ∈ Icc 0 T, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Icc 0 T, a t ≤ -c) :
    ∃ t ∈ Ioo 0 T, v t = 0 ∧ r 0 ≤ r t ∧ t ≤ v 0/c ∧
      (∀ s ∈ Ico 0 t, 0 < v s) ∧ (∀ s ∈ Ioc t T, v s < 0) := by
  have hd : DifferentiableOn ℝ v (Icc 0 T) :=
    fun s hs => (dv s hs).differentiableAt.differentiableWithinAt
  have dec : StrictAntiOn v (Icc 0 T) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 T) hd.continuousOn
    intro s hs
    rw [(dv s (interior_subset hs)).deriv]
    linarith only [hc, ha s (interior_subset hs)]
  have est : ∀ s ∈ Icc 0 T, 0 ≤ v 0 - v s - c*s := by
    apply RAR.Taylor.nonnegative (g := fun s => 0 - a s - c)
    · simp
    · intro s hs
      simpa using (((hasDerivAt_const s (v 0)).fun_sub
        (dv s hs)).fun_sub ((hasDerivAt_id' s).const_mul c))
    · intro s hs
      linarith only [ha s hs]
  have hb : v T < 0 := by linarith only [est T (right_mem_Icc.mpr ht.le), hshort]
  obtain ⟨t, hmem, hz⟩ := intermediate_value_Icc' ht.le hd.continuousOn
    (show (0:ℝ) ∈ Icc (v T) (v 0) from ⟨hb.le, hv.le⟩)
  have hlo : 0 < t := lt_of_le_of_ne hmem.1 (by rintro rfl; linarith)
  have hhi : t < T := lt_of_le_of_ne hmem.2 (by rintro rfl; linarith)
  refine ⟨t, ⟨hlo,hhi⟩, hz, ?_, ?_, ?_, ?_⟩
  · have grow : 0 ≤ r t - r 0 := by
      apply RAR.Taylor.nonnegative (f := fun s => r s - r 0) (g := v)
        (T := t) (by simp) _ _ t (right_mem_Icc.mpr hlo.le)
      · intro s hs
        exact (dr s ⟨hs.1, hs.2.trans hhi.le⟩).sub_const _
      · intro s hs
        exact hz.symm.trans_le (dec.antitoneOn ⟨hs.1, hs.2.trans hhi.le⟩ hmem hs.2)
    exact sub_nonneg.mp grow
  · rw [le_div_iff₀ hc]
    linarith only [est t hmem, hz]
  · intro s hs
    exact hz.symm.trans_lt (dec ⟨hs.1, hs.2.le.trans hhi.le⟩ hmem hs.2)
  · intro s hs
    exact (dec hmem ⟨hlo.le.trans hs.1.le, hs.2⟩ hs.1).trans_eq hz

/-- On an ingoing segment the first zero can be selected by compactness.
Only at this first zero is the external horizon inequality required. -/
theorem horizon_comparison {T M : ℝ} {p r : ℝ → ℝ}
    (ht : 0 ≤ T) (hp : Continuous p) (hz : p T = 0)
    (hr : AntitoneOn r (Icc 0 T))
    (outer : ∀ s ∈ Icc 0 T, p s = 0 → (∀ u ∈ Ico 0 s, p u ≠ 0) → r s ≤ 2*M) :
    r T ≤ 2*M := by
  let S := Icc 0 T ∩ {s | p s = 0}
  have hT : T ∈ S := ⟨right_mem_Icc.mpr ht,hz⟩
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hp continuous_const)
  obtain ⟨s, hs, hmin⟩ := hS.exists_isMinOn ⟨T, hT⟩ continuous_id.continuousOn
  apply (hr hs.1 hT.1 hs.1.2).trans
  apply outer s hs.1 hs.2
  intro u hu hu0
  have hle : s ≤ u := hmin (show u ∈ S from ⟨⟨hu.1,hu.2.le.trans hs.1.2⟩,hu0⟩)
  exact (not_lt_of_ge hle) hu.2

theorem collar_bound {T c d η M : ℝ} {r v a : ℝ → ℝ}
    (ht : 0 < T) (hc : 0 < c) (hv : 0 < v 0) (hshort : v 0 < c*T)
    (hr : r 0 = (1+η)*Real.sqrt (1-d^2))
    (dr : ∀ t ∈ Icc 0 T, HasDerivAt r (v t) t)
    (dv : ∀ t ∈ Icc 0 T, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Icc 0 T, a t ≤ -c)
    (mass : ∀ t ∈ Ioo 0 T, v t = 0 → r t ≤ 2*M) :
    (1+η)*Real.sqrt (1-d^2) ≤ 2*M := by
  obtain ⟨t,ht',hz,hle,_⟩ := focus ht hc hv hshort dr dv ha
  exact hr.symm.trans_le (hle.trans (mass t ht' hz))

/-- The non-polynomial contribution to the ray estimate is controlled
directly, including a uniform fourth-order remainder. -/
theorem radius_start {d : ℝ} (hd : d^2 ≤ 1) :
    1 - d^2/2 - d^4/2 ≤ Real.sqrt (1-d^2) := by
  let q := Real.sqrt (1-d^2)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hs : q^2 = 1-d^2 := Real.sq_sqrt (by linarith)
  have h1 : q ≤ 1 := by nlinarith [sq_nonneg d]
  have h2 : 1-q ≤ d^2 := by nlinarith
  change _ ≤ q
  nlinarith only [hs, pow_le_pow_left₀ (sub_nonneg.mpr h1) h2 2]

theorem distinguished_bound {w d s M K : ℝ} (hw : 0 < w) (hd : d^2 ≤ 1)
    (hpath : |s - Real.sqrt (1-d^2) - d^2/(1+w)| ≤ K*d^4)
    (hm : s ≤ 2*M) :
    1 + (1-w)/(2*(1+w))*d^2 - (K+1/2)*d^4 ≤ 2*M := by
  have he : (1-w)/(2*(1+w))*d^2 = d^2/(1+w)-d^2/2 := by
    have h : 0 < 1+w := by positivity
    field_simp
    ring
  rw [he]
  linarith only [radius_start hd, hm, (abs_le.mp hpath).1]

end Trapping.Bondi

/-!
# Dilation, radiation shells and the width test

The local Einstein and TOV equations enter as scalar identities.  The
intermediate-scale ODE estimate is an explicit hypothesis.  For the width
theorem f(r) = 8πr²ρ(r), so ∫₀ˢ f = 2m(s).  We prove a finite-interval
comparison on an outer annulus instead of invoking dominated convergence.
-/

noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral

namespace Trapping.Shells

/-! ## Dilation and the compactness gap -/

def acceleration (a A C : ℝ) : ℝ := -(a^2-1)/a * (A/(1-C))
def growth (a A C : ℝ) : ℝ := (a^2-1)*A^2/(1-C)

theorem frame_acceleration {a A C Hx : ℝ} (ha : 1 < a) (hc : C < 1)
    (htov : Hx = -A/(1-C)) :
    -a*A - (1-a^2*C)*Hx/a = acceleration a A C := by
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < 1-C := by linarith
  rw [htov]
  unfold acceleration
  field_simp
  ring

theorem acceleration_neg {a A C : ℝ} (ha : 1 < a) (hA : 0 < A) (hc : C < 1) :
    acceleration a A C < 0 := by
  have ha0 : 0 < a := by linarith
  have h : 0 < a^2-1 := by nlinarith
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos h) ha0)
    (div_pos hA (sub_pos.mpr hc))

theorem compactness_second_derivative {a : ℝ} (ha : 1 < a) (A C : ℝ) :
    -2*a*A*acceleration a A C = 2*growth a A C := by
  have ha0 : 0 < a := by linarith
  unfold acceleration growth
  by_cases h : 1-C = 0
  · simp [h]
  field_simp

theorem growth_pos {a A C : ℝ} (ha : 1 < a) (hA : 0 < A) (hc : C < 1) :
    0 < growth a A C := by
  have h : 0 < a^2-1 := by nlinarith
  exact div_pos (mul_pos h (pow_pos hA 2)) (sub_pos.mpr hc)

/-- Quantified consequence of the even Taylor estimate. -/
theorem growth_strict {a A C t M q : ℝ} (ha : 1 < a) (hA : 0 < A) (hc : C < 1)
    (ht : 0 < t) (hsmall : M*t^2 ≤ growth a A C/2)
    (herr : |q - (a^2*C + growth a A C*t^2)| ≤ M*t^4) :
    a^2*C < q := by
  have h₁ := mul_le_mul_of_nonneg_right hsmall (sq_nonneg t)
  have h₂ := mul_pos (growth_pos ha hA hc) (pow_pos ht 2)
  linarith only [h₁, h₂, (abs_le.mp herr).1]

/-- The comparison integral obtained from the inward TOV monotonicity
estimate forces the local Buchdahl bound at every positive radius. -/
theorem buchdahl {N N₀ Y C : ℝ} (hN : 0 < N) (h₀ : 0 < N₀)
    (hY : 0 < Y) (hC : Y^2 = 1-C)
    (hi : N*(1-Y)/(2*Y) ≤ N-N₀) : C < 8/9 := by
  have hh : N*(1-Y)/(2*Y) < N := by linarith
  have hi' := (div_lt_iff₀ (show 0 < 2*Y by positivity)).mp hh
  have hy : 1/3 < Y := by
    by_contra! h
    linarith only [hi', mul_le_mul_of_nonneg_left h hN.le]
  nlinarith

theorem untrapped_dilation {a C : ℝ} (ha : 1 < a)
    (ha' : a < 3/Real.sqrt 8) (hc : C < 8/9) : a^2*C < 1 := by
  have h₈ : 0 < Real.sqrt 8 := by positivity
  have ha0 : 0 < a := by linarith
  have hm := (lt_div_iff₀ h₈).mp ha'
  have hu : (a*Real.sqrt 8)^2 < 9 := by
    have hp : 0 < a*Real.sqrt 8 := by positivity
    nlinarith
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)] at hu
  linarith only [hu, mul_lt_mul_of_pos_left hc (pow_pos ha0 2)]

/-! ## The limiting radiation flow -/

def radiationX (x y : ℝ) := y-x
def radiationY (x y : ℝ) := y*(14-12*x-2*y)/(7-3*x)

/-- Algebraic derivative of the Lyapunov function, in logarithmic radius. -/
def dissipation (x y : ℝ) :=
  12*(x-1)/(7-3*x)*radiationX x y + (1-1/y)*radiationY x y

theorem radiation_reduction {x y : ℝ} (hx : x < 7/3) :
    2*y - (3*y+y)*(3*x+y)/(2*(7-3*x)) = radiationY x y := by
  have h : 0 < 7-3*x := by linarith
  unfold radiationY
  field_simp
  ring

theorem lyapunov_identity {x y : ℝ} (hx : x < 7/3) (hy : 0 < y) :
    dissipation x y = -(12*(x-1)^2+2*(y-1)^2)/(7-3*x) := by
  have h : 0 < 7-3*x := by linarith
  unfold dissipation radiationX radiationY
  field_simp
  ring

theorem lyapunov_strict {x y : ℝ} (hx : x < 7/3) (hy : 0 < y)
    (hne : x ≠ 1 ∨ y ≠ 1) : dissipation x y < 0 := by
  rw [lyapunov_identity hx hy]
  have h : 0 < 12*(x-1)^2+2*(y-1)^2 := by
    rcases hne with h | h
    · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h), sq_nonneg (y-1)]
    · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h), sq_nonneg (x-1)]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos h) (by linarith)

theorem radiation_equilibrium {x y : ℝ} (hx : x < 7/3) (hy : 0 < y) :
    (radiationX x y = 0 ∧ radiationY x y = 0) ↔ x = 1 ∧ y = 1 := by
  constructor
  · rintro ⟨h₁,h₂⟩
    by_contra h
    have hn : x ≠ 1 ∨ y ≠ 1 := by
      by_cases he : x = 1
      · exact Or.inr (fun hy' => h ⟨he,hy'⟩)
      · exact Or.inl he
    have hd := lyapunov_strict hx hy hn
    simp [dissipation,h₁,h₂] at hd
  · rintro ⟨rfl,rfl⟩
    norm_num [radiationX,radiationY]

/-- Characteristic polynomial of the linearization at the radiation state. -/
theorem focus_polynomial (z : ℝ) :
    (z+1)*(z+1/2) - (-1)*3 = (z+3/4)^2+47/16 := by ring

/-- Either coordinate of the shell tends to one under the two-scale
variation-of-constants bound. The two small terms need no rate relation. -/
theorem shell_coordinate_limit {x u v : ℕ → ℝ} {M : ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, |x n - 1| ≤ M*(u n + v n)) :
    Tendsto x atTop (𝓝 1) := by
  have hzero : Tendsto (fun n => M*(u n + v n)) atTop (𝓝 0) := by
    simpa using (hu.add hv).const_mul M
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [h,hzero.eventually_lt_const hε] with n hn hm
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hn hm

/-- s A = (3x+y)/14 and C=3x/7 for the dimensionless TOV variables. -/
def scaledA (x y : ℝ) := (3*x+y)/14
def scaledC (x : ℝ) := 3*x/7

theorem scaled_identities {a : ℝ} (ha : 1 < a) (s A C : ℝ) :
    s*acceleration a A C = acceleration a (s*A) C ∧
    s^2*(-2*a*A*acceleration a A C) = 2*growth a (s*A) C := by
  rw [compactness_second_derivative ha]
  unfold acceleration growth
  constructor <;> ring

theorem shell_limits {x y : ℕ → ℝ} (a : ℝ)
    (hx : Tendsto x atTop (𝓝 1)) (hy : Tendsto y atTop (𝓝 1)) :
    Tendsto (fun n => acceleration a (scaledA (x n) (y n)) (scaledC (x n)))
      atTop (𝓝 (-(a^2-1)/(2*a))) ∧
    Tendsto (fun n => 2*growth a (scaledA (x n) (y n)) (scaledC (x n)))
      atTop (𝓝 (2*(a^2-1)/7)) := by
  have hA : Tendsto (fun n => scaledA (x n) (y n)) atTop (𝓝 (2/7)) := by
    rw [← show ((3:ℝ)*1+1)/14 = 2/7 by norm_num]
    exact ((hx.const_mul 3).add hy).div_const 14
  have hC : Tendsto (fun n => 1-scaledC (x n)) atTop (𝓝 (4/7)) := by
    have h₁ : Tendsto (fun n => scaledC (x n)) atTop (𝓝 (3/7)) := by
      simpa [scaledC] using (hx.const_mul 3).div_const 7
    have h₂ : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    rw [← show (1:ℝ)-3/7 = 4/7 by norm_num]
    exact h₂.sub h₁
  have hne : (4:ℝ)/7 ≠ 0 := by norm_num
  constructor
  · have he : -(a^2-1)/a * ((2:ℝ)/7 / (4/7)) = -(a^2-1)/(2*a) := by
      by_cases ha : a = 0
      · simp [ha]
      field_simp
      ring
    rw [← he]
    exact (hA.div hC hne).const_mul _
  · have he : 2*((a^2-1)*((2:ℝ)/7)^2/(4/7)) = 2*(a^2-1)/7 := by ring
    rw [← he]
    exact (((hA.pow 2).const_mul (a^2-1)).div hC hne).const_mul 2

/-! ## The sharp width test -/

/-- Strict negativity of both expansion numerators on a collapsing sphere. -/
theorem trapped_signs {V Γ q : ℝ} (hv : V ≤ 0) (hg : 0 < Γ)
    (hid : q = 1 + V^2 - Γ^2) (hq : 1 < q) :
    V + Γ < 0 ∧ V - Γ < 0 := by
  constructor
  · by_contra! h
    have := mul_nonneg h (show 0 ≤ Γ-V by linarith)
    nlinarith
  · linarith

theorem integral_strict {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : Continuous f) (hg : Continuous g) (h : ∀ x ∈ Ioo a b, f x < g x) :
    (∫ x in a..b, f x) < ∫ x in a..b, g x := by
  rw [← sub_pos, ← integral_sub (hg.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  exact intervalIntegral_pos_of_pos_on
    ((hg.sub hf).intervalIntegrable _ _) (fun x hx => sub_pos.mpr (h x hx)) hab

/-- A pointwise estimate on an outer annulus already suffices. -/
theorem annulus_traps {f : ℝ → ℝ} {s c K M : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hc' : c < 1)
    (hgap : M^2 < (1-c)*K) (hm : 0 < M)
    (hf : Continuous f) (hp : ∀ r ∈ Ioo 0 s, 0 < f r)
    (hl : ∀ r ∈ Ioo (c*s) s, K/M^2 < f r) :
    1 < (∫ r in (0:ℝ)..s, f r) / s := by
  have hc0 : 0 < c*s := mul_pos hc hs
  have hcs : c*s < s := by simpa using mul_lt_mul_of_pos_right hc' hs
  have he : 0 < ∫ r in (0:ℝ)..c*s, f r :=
    intervalIntegral_pos_of_pos_on (hf.intervalIntegrable _ _)
      (fun r hr => hp r ⟨hr.1,hr.2.trans hcs⟩) hc0
  have ha := integral_strict hcs (continuous_const (y := K/M^2)) hf hl
  rw [intervalIntegral.integral_const, smul_eq_mul] at ha
  have hr : s < (s-c*s)*(K/M^2) := by
    rw [← mul_div_assoc, lt_div_iff₀ (pow_pos hm 2)]
    linarith only [mul_lt_mul_of_pos_left hgap hs]
  rw [lt_div_iff₀ hs, one_mul, ← integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 (c*s)) (hf.intervalIntegrable (c*s) s)]
  linarith only [he,ha,hr]

/-- At fixed large R choose s = R α. The analytic input is the
high-density coefficient bound f h² ≥ K r² for every K below Lstar².
It is only needed on balls where h tends to zero uniformly. -/
theorem width_traps {L Lstar : ℝ} (hl : 0 < L) (hk : L < Lstar)
    (α b : ℕ → ℝ) (h f : ℕ → ℝ → ℝ)
    (hα : ∀ n, 0 < α n) (ha : Tendsto α atTop (𝓝 0))
    (hb : Tendsto (fun n => b n / α n) atTop atTop)
    (hf : ∀ n, Continuous (f n))
    (hp : ∀ n, ∀ r ∈ Ioo 0 (b n), 0 < f n r)
    (hw : ∀ᶠ n in atTop, ∀ r ∈ Ioo 0 (b n), 0 < h n r ∧ h n r ≤ α n + L*r)
    (hd : ∀ K : ℝ, K < Lstar^2 → ∃ d : ℝ, 0 < d ∧ ∀ n, ∀ r ∈ Ioo 0 (b n),
      h n r < d → K*r^2 ≤ f n r * (h n r)^2) :
    ∀ᶠ n in atTop, ∃ s ∈ Ioo 0 (b n), 1 < (∫ r in (0:ℝ)..s, f n r)/s := by
  obtain ⟨M,hLM,hMk⟩ := exists_between hk
  have hm := hl.trans hLM
  have hm2 : M^2 < Lstar^2 := by nlinarith
  obtain ⟨K,hMK,hK⟩ := exists_between hm2
  have hkp : 0 < K := lt_trans (pow_pos hm 2) hMK
  obtain ⟨c,hc,hcK⟩ := exists_between (div_pos (sub_pos.mpr hMK) hkp)
  have hc1 := (lt_div_iff₀ hkp).mp hcK
  have hgap : M^2 < (1-c)*K := by linarith
  have hc' : c < 1 := by
    by_contra! H
    linarith [mul_le_mul_of_nonneg_right H hkp.le, sq_nonneg M]
  obtain ⟨d,hD,hdens⟩ := hd K hK
  let R := 1 / ((M-L)*c)
  have hdiff : 0 < M-L := sub_pos.mpr hLM
  have hR : 0 < R := by unfold R; positivity
  have hR' : (M-L)*c*R = 1 := by
    unfold R
    field_simp
  have hlim : Tendsto (fun n => α n + L*(R*α n)) atTop (𝓝 0) := by
    simpa using ha.add ((ha.const_mul R).const_mul L)
  filter_upwards [hw, hb.eventually (eventually_gt_atTop R),
    hlim.eventually_lt_const hD] with n hn hlarge hsmall
  let s := R*α n
  have hs : 0 < s := mul_pos hR (hα n)
  have hsb : s < b n := (lt_div_iff₀ (hα n)).mp hlarge
  refine ⟨s,⟨hs,hsb⟩,annulus_traps hs hc hc' hgap hm (hf n) ?_ ?_⟩
  · intro r hr
    exact hp n r ⟨hr.1,hr.2.trans hsb⟩
  · intro r hr
    have hr0 : 0 < r := (mul_pos hc hs).trans hr.1
    have hrb : r ∈ Ioo 0 (b n) := ⟨hr0,hr.2.trans hsb⟩
    obtain ⟨hpos,hup⟩ := hn r hrb
    have hsize : α n + L*s < d := hsmall
    have hd' : h n r < d := by
      linarith only [hsize,hup,mul_lt_mul_of_pos_left hr.2 hl]
    have hr' : (M-L)*(c*s) = α n := by
      calc
        _ = ((M-L)*c*R)*α n := by unfold s; ring
        _ = _ := by rw [hR',one_mul]
    have hm' : h n r < M*r := by
      linarith only [hup,hr',mul_lt_mul_of_pos_left hr.1 hdiff]
    have hsq : (h n r)^2 < (M*r)^2 := by nlinarith
    have hlt := (hdens n r hrb hd').trans_lt
      (mul_lt_mul_of_pos_left hsq (hp n r hrb))
    rw [div_lt_iff₀ (pow_pos hm 2)]
    apply lt_of_mul_lt_mul_right _ (sq_nonneg r)
    linarith only [hlt]

/-- No uniformly smaller slope is compatible with eventual absence of
trapping under the same high-density comparison. -/
theorem width_obstruction {L Lstar : ℝ} (hl : 0 < L)
    (α b : ℕ → ℝ) (h f : ℕ → ℝ → ℝ)
    (hα : ∀ n, 0 < α n) (ha : Tendsto α atTop (𝓝 0))
    (hb : Tendsto (fun n => b n / α n) atTop atTop)
    (hf : ∀ n, Continuous (f n))
    (hp : ∀ n, ∀ r ∈ Ioo 0 (b n), 0 < f n r)
    (hw : ∀ᶠ n in atTop, ∀ r ∈ Ioo 0 (b n), 0 < h n r ∧ h n r ≤ α n + L*r)
    (hd : ∀ K : ℝ, K < Lstar^2 → ∃ d : ℝ, 0 < d ∧ ∀ n, ∀ r ∈ Ioo 0 (b n),
      h n r < d → K*r^2 ≤ f n r * (h n r)^2)
    (hu : ∀ᶠ n in atTop, ∀ s ∈ Ioo 0 (b n), (∫ r in (0:ℝ)..s, f n r)/s ≤ 1) :
    Lstar ≤ L := by
  by_contra! hlt
  obtain ⟨n,ht,hn⟩ := ((width_traps hl hlt α b h f hα ha hb hf hp hw hd).and hu).exists
  obtain ⟨s,hs,hq⟩ := ht
  exact hq.not_ge (hn s hs)

/-! ## Sharpness on a fixed ball -/

def core (a k r : ℝ) := Real.sqrt (a^2+k^2*r^2)

theorem core_slope {a k r : ℝ} (ha : 0 < a) (hk : 0 < k) (hr : 0 < r) :
    k-a/r ≤ (core a k r-a)/r ∧ (core a k r-a)/r ≤ k := by
  have h0 : 0 ≤ core a k r := Real.sqrt_nonneg _
  have he : (core a k r)^2 = a^2+k^2*r^2 := Real.sq_sqrt (by positivity)
  have h1 : k*r ≤ core a k r := by
    by_contra! hlt
    have hp : 0 < k*r + core a k r := add_pos_of_pos_of_nonneg (mul_pos hk hr) h0
    linarith only [he,sq_nonneg a,mul_pos (sub_pos.mpr hlt) hp]
  have h2 : core a k r ≤ a+k*r := by
    by_contra! hlt
    have hp : 0 < core a k r + (a+k*r) := add_pos_of_nonneg_of_pos h0 (by positivity)
    linarith only [he,mul_pos (mul_pos ha hk) hr,mul_pos (sub_pos.mpr hlt) hp]
  constructor
  · rw [le_div_iff₀ hr,sub_mul,div_mul_cancel₀ _ hr.ne']
    linarith
  · rw [div_le_iff₀ hr]
    linarith

theorem core_slope_limit {a : ℕ → ℝ} {k r : ℝ} (hk : 0 < k) (hr : 0 < r)
    (ha : ∀ n, 0 < a n) (ht : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => (core (a n) k r-a n)/r) atTop (𝓝 k) := by
  have h₀ : Tendsto (fun n => k-a n/r) atTop (𝓝 k) := by
    simpa using (tendsto_const_nhds (x := k)).sub (ht.div_const r)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h₀ tendsto_const_nhds
  · intro n
    exact (core_slope (ha n) hk hr).1
  · intro n
    exact (core_slope (ha n) hk hr).2

theorem core_untrapped {a k s : ℝ} (ha : 0 < a) (hs : 0 < s)
    {f : ℝ → ℝ} (hf : Continuous f)
    (hu : ∀ r ∈ Ioo 0 s, f r ≤ k^2*r^2/(a^2+k^2*r^2)) :
    (∫ r in (0:ℝ)..s, f r)/s < 1 := by
  have h : (∫ r in (0:ℝ)..s, f r) < ∫ _r in (0:ℝ)..s, (1:ℝ) := by
    apply integral_strict hs hf continuous_const
    intro r hr
    apply lt_of_le_of_lt (hu r hr)
    rw [div_lt_iff₀ (show 0 < a^2+k^2*r^2 by positivity)]
    linarith [pow_pos ha 2]
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  rw [div_lt_iff₀ hs]
  linarith

end Trapping.Shells

end

/-!
# Link to the physical RAR integrals, and derivative form of the comparison
-/
namespace Trapping
open RAR King Set

/-- A lower bound for the numerator at any physically admissible RAR state. -/
theorem physical_margin (P : Parameters) {H : ℝ} (hh : 0 < H) :
    (103/60) * ratio P H < D (ratio P H) (sound P H) (moment4 P H) :=
  Moments.jump_margin (ratio_pos P hh) (ratio_lt_sound P hh)
    (fourth_pos P hh) (fourth_lt P hh)

/-- The coefficient is evaluated from the original RAR integrals.
Only the C¹ estimates on the actual radius difference are input. -/
theorem physical_path (P : Parameters) {H : ℝ} (hh : 0 < H)
    {d C : ℝ} {gap : ℝ → ℝ} (hd : 0 < d)
    (hcont : ContinuousOn gap (Icc 0 1))
    (hdiff : DifferentiableOn ℝ gap (Ioo 0 1)) :
    let c := delay (ratio P H) (sound P H) (moment4 P H)
    C*d^2 < c/4 →
    (∀ x ∈ Icc (0:ℝ) 1, |gap x - (x-3/4)*c*d^4| ≤ C*d^6) →
    (∀ x ∈ Ioo (0:ℝ) 1, |deriv gap x - c*d^4| ≤ C*d^6) →
    gap 0 < 0 ∧ 0 < gap 1 ∧ StrictMonoOn gap (Icc 0 1) ∧
    (∃! x, x ∈ Icc 0 1 ∧ gap x = 0) ∧
    (∀ x ∈ Icc (0:ℝ) 1, gap x = 0 → |x - 3/4| ≤ (C/c)*d^2) := by
  intro c hs hv he
  have hc : 0 < c := delay_pos (state P hh)
  have hlo : ∀ x ∈ Ioo (0:ℝ) 1, (c-C*d^2)*d^4 ≤ deriv gap x := by
    intro x hx
    linarith only [(abs_le.mp (he x hx)).1]
  have hsec := (convex_Icc 0 1).mul_sub_le_image_sub_of_le_deriv hcont
    (by rw [interior_Icc]; exact hdiff) (C := (c-C*d^2)*d^4)
    (by rw [interior_Icc]; exact hlo)
  exact Paths.equal_radius_path hd hc hs hcont hv
    (fun x hx y hy hxy => hsec x hx y hy hxy.le)

end Trapping

/-!
# Consequences of the uniform estimates
These results combine the previous pointwise lemmas into conclusions
for the whole family of small positive parameters. The radius theorem
takes the two separate ray estimates as its input.
-/

namespace Trapping.Consequences
open RAR King Set Filter Topology Asymptotics

/-- Subtracting the two separate fourth-order expansions on a path. -/
theorem subtract_radii {v e r d x c a b g h K : ℝ}
    (hv : |v - (r + d^4*((x-1)*a+g))| ≤ K*d^6)
    (he : |e - (r + d^4*((x-1)*b+h))| ≤ K*d^6)
    (hp : a-b = c) (hj : g-h = c/4) :
    |v-e - (x-3/4)*c*d^4| ≤ (2*K)*d^6 := by
  have hh : (x-1)*a+g - ((x-1)*b+h) = (x-3/4)*c := by
    linarith only [hj, hp, congrArg (fun z : ℝ => x*z) hp]
  obtain ⟨hl,hu⟩ := abs_le.mp hv
  obtain ⟨hl',hu'⟩ := abs_le.mp he
  apply abs_le.mpr
  constructor <;> linarith only [hl,hu,hl',hu',congrArg (fun z : ℝ => d^4*z) hh]

/-- At fixed speed, the cubic time estimate follows from the two
root equations and the difference in the fourth metric derivatives. -/
theorem compare_roots {w D JV JE b G d x v e K : ℝ}
    (hw : 0 < 1+w) (hj : JV-JE = D/4) :
    let A := (1+w)/2
    let u := 1/A
    |v-(d*u + d^3*(Paths.correction A b G JV u (x*u)/A))| ≤ K*d^5 →
    |e-(d*u + d^3*(Paths.correction A b G JE u (x*u)/A))| ≤ K*d^5 →
    |v-e-2*D/(3*(1+w)^4)*d^3| ≤ 2*K*d^5 := by
  intro A u hv he
  apply Paths.timing_error hv he
  rw [← sub_div, Paths.jump_correction]
  exact Paths.delay_coefficient hw hj

/-- The order-five error for either the normalized proper clock or
the affine clock. The physical sign comes from the actual RAR integrals. -/
theorem compare_clocks (P : Parameters) {H : ℝ} (hh : 0 < H)
    {V E : ℝ → ℝ} {p : ℕ} (hp : p = 1 ∨ p = 2)
    {d a b U W K L C : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hab : a ≤ b)
    (hu : a ≤ U*d) (hw : b-a ≤ W*d^3) (hk : 0 ≤ K) (hl : 0 ≤ L)
    (hs : L*d^2 ≤ 1) (hv : Continuous V) (he : Continuous E)
    (hV : ∀ t ∈ Icc 0 b, |V t - 1| ≤ L*d^2)
    (hE : ∀ t ∈ Icc 0 a, |E t - 1| ≤ L*d^2)
    (hmatch : ∀ t ∈ Icc 0 a, |V t - E t| ≤ K*d^4) :
    let c := delay (ratio P H) (sound P H) (moment4 P H)
    let B := C + 4*U*K + 4*W*L
    |b-a-c*d^3| ≤ C*d^5 → B*d^2 < c →
    0 < c ∧ Clocks.clock E p a < Clocks.clock V p b ∧
    |Clocks.clock V p b - Clocks.clock E p a - c*d^3| ≤ B*d^5 := by
  intro c B ht hsmall
  obtain ⟨h₁,h₂⟩ := Clocks.two_errors hp hd ha hab hu hw hk hl hs hv he hV hE hmatch
  have h := Paths.clock_transfer ht h₁ h₂
  exact ⟨delay_pos (state P hh), Paths.delay_positive hd hsmall h, h⟩

/-- In a non-RAR state a negative coefficient reverses the order. -/
theorem negative_delay {v e c d K : ℝ}
    (hd : 0 < d) (hs : K*d^2 < -c)
    (ht : |v-e - c*d^3| ≤ K*d^5) : v < e := by
  linarith only [(abs_le.mp ht).2, mul_lt_mul_of_pos_right hs (pow_pos hd 3)]

/-- A uniform error bound gives a fifth-order asymptotic estimate. -/
theorem clock_order {v e : ℝ → ℝ} {c K : ℝ}
    (h : ∀ᶠ d in small, |v d - e d - c*d^3| ≤ K*d^5) :
    (fun d => v d - e d - c*d^3) =O[small] (fun d => d^5) := by
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [h, dpos] with d hd hd'
  simpa only [Real.norm_eq_abs, abs_of_pos (pow_pos hd' 5)] using hd

/-- Eventual uniqueness and second-order location of the equal-radius
path. The graph need not be continuous in the small parameter. -/
theorem path_family (P : Parameters) {H : ℝ} (hh : 0 < H)
    (gap : ℝ → ℝ → ℝ) (K : ℝ) :
    let c := delay (ratio P H) (sound P H) (moment4 P H)
    (∀ᶠ d in small, ContinuousOn (gap d) (Icc 0 1) ∧
      DifferentiableOn ℝ (gap d) (Ioo 0 1) ∧
      (∀ x ∈ Icc (0:ℝ) 1, |gap d x - (x-3/4)*c*d^4| ≤ K*d^6) ∧
      (∀ x ∈ Ioo (0:ℝ) 1, |deriv (gap d) x - c*d^4| ≤ K*d^6)) →
    (∀ᶠ d in small, gap d 0 < 0 ∧ 0 < gap d 1 ∧
      ∃! x, x ∈ Icc 0 1 ∧ gap d x = 0) ∧
    (∀ ξ : ℝ → ℝ, (∀ᶠ d in small, ξ d ∈ Icc 0 1 ∧ gap d (ξ d) = 0) →
      (fun d => ξ d - 3/4) =O[small] (fun d => d^2)) := by
  intro c h
  have hc : 0 < c := delay_pos (state P hh)
  have hl : Tendsto (fun d : ℝ => K*d^2) small (𝓝 0) := by
    simpa using (dzero.pow 2).const_mul K
  have hs := hl.eventually_lt_const (show 0 < c/4 by positivity)
  constructor
  · filter_upwards [h, hs, dpos] with d hd hk hp
    obtain ⟨h₁,h₂,_,h₃,_⟩ := physical_path P hh hp hd.1 hd.2.1 hk hd.2.2.1 hd.2.2.2
    exact ⟨h₁,h₂,h₃⟩
  · intro ξ hz
    refine Asymptotics.IsBigO.of_bound (K/c) ?_
    filter_upwards [h, hs, dpos, hz] with d hd hk hp hx
    have Hx := (physical_path P hh hp hd.1 hd.2.1 hk hd.2.2.1 hd.2.2.2).2.2.2.2
      (ξ d) hx.1 hx.2
    simpa only [Real.norm_eq_abs, abs_of_pos (pow_pos hp 2)] using Hx

end Trapping.Consequences
