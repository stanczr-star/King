import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Trapping from rest for relativistic fermionic King data
Lean 4.24.0 with mathlib v4.24.0. This file is self-contained apart from
mathlib. It is an alternative to importing the RARCollapse package.

The main entry point is RAR.Taylor.metric_collapse, near the end.
The proof is conditional on local metric derivative bounds and the matching of geometric
terms in the homogeneous limit. RAR.King.lemma_two starts directly from
the continuous RAR integrals. The construction of full spacetime solutions,
the proof of uniform PDE regularity and the numerical appendix are outside
this formalization. See the accompanying project README for a proof map.
-/

/- Module Basic -/
/-! # Dimensionless coefficients in the RAR collapse paper
Throughout the time analysis, length and proper time are measured in units of R_*.
The right-hand filter is the strong-field limit, not a time limit.
-/
noncomputable section
open Filter Set Topology

namespace RAR

abbrev small : Filter ℝ := 𝓝[>] (0 : ℝ)

def D (w a q : ℝ) : ℝ := a * (1+w) * (1+3*w) - (5*w-1) * (w-q)
def slope (w : ℝ) : ℝ := (1+w)/2
def delay (w a q : ℝ) : ℝ := 2 * D w a q / (3*(1+w)^4)

structure State where
  w : ℝ
  a : ℝ
  q : ℝ
  hw : 0 < w
  hwa : w < a
  ha : a < 1/3
  hq : 0 < q
  hqw : q < w/5

theorem D_pos (S : State) : 0 < D S.w S.a S.q := by
  have hw := S.hw
  have ha := S.hwa
  have hq := S.hq
  have hqw := S.hqw
  have hupper := S.ha
  unfold D
  by_cases h : 5*S.w ≤ 1
  · have hn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
        (show 0 ≤ S.w - S.q by linarith)
    have hpos : 0 < S.a := hw.trans ha
    exact sub_pos.mpr (lt_of_le_of_lt hn (by positivity))
  · have h₁ : 0 < (S.a-S.w)*(1+S.w)*(1+3*S.w) :=
      mul_pos (mul_pos (sub_pos.mpr ha) (by positivity)) (by positivity)
    have h₂ : 0 < (5*S.w-1)*S.q := mul_pos (by linarith) hq
    have h₃ : 0 < S.w * (2-S.w+3*S.w^2) :=
      mul_pos hw (by nlinarith [sq_nonneg S.w])
    linarith only [h₁,h₂,h₃]

theorem delay_pos (S : State) : 0 < delay S.w S.a S.q := by
  have h := D_pos S
  have hw := S.hw
  unfold delay
  positivity

theorem slope_pos (S : State) : 0 < slope S.w := by
  unfold slope
  linarith [S.hw]

theorem leading_eq {w : ℝ} : 1 / slope w = 2/(1+w) := by
  simp [slope, div_div_eq_mul_div]

end RAR

end

/- Module Integrals -/
/-! # Two real analysis lemmas for the RAR cutoff
Differentiation across a moving endpoint with zero boundary value, and
a strict comparison of weighted averages using one interior crossing.
-/
noncomputable section
open Filter Set Topology MeasureTheory intervalIntegral

namespace RAR

theorem continuous_section {F : ℝ → ℝ → ℝ} (h : Continuous (Function.uncurry F)) (x : ℝ) :
    Continuous (F x) := h.comp (continuous_const.prodMk continuous_id)

/-- Differentiation under an integral over a fixed compact interval.
Joint continuity provides a uniform bound for the parameter derivative. -/
theorem fixedEndpoint {F G : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry F)) (hg : Continuous (Function.uncurry G))
    (hder : ∀ x t, HasDerivAt (fun y => F y t) (G x t) x) (x b : ℝ) :
    HasDerivAt (fun y => ∫ t in (0:ℝ)..b, F y t) (∫ t in (0:ℝ)..b, G x t) x := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_uIcc (a := (0:ℝ)) (b := b))).bddAbove_image hg.norm.continuousOn
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => C) (μ := volume) (a := 0) (b := b)
    (x₀ := x) (by norm_num : (0:ℝ) < 1)
    (Eventually.of_forall fun y => (continuous_section hf y).aestronglyMeasurable)
    ((continuous_section hf x).intervalIntegrable 0 b)
    (continuous_section hg x).aestronglyMeasurable
    (Eventually.of_forall fun t ht y hy => hC ⟨(y,t),
      ⟨Metric.ball_subset_closedBall hy, uIoc_subset_uIcc ht⟩,rfl⟩)
    (continuous_const.intervalIntegrable _ _)
    (Eventually.of_forall fun t _ y _ => hder y t)).2

/-- At a moving cutoff the endpoint contributes no first-order term. -/
theorem movingEndpoint {F G : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {x : ℝ}
    (hf : Continuous (Function.uncurry F)) (hg : Continuous (Function.uncurry G))
    (hder : ∀ y t, HasDerivAt (fun z => F z t) (G y t) y)
    (hb : Continuous b) (hd : DifferentiableAt ℝ b x) (hzero : F x (b x) = 0) :
    HasDerivAt (fun y => ∫ t in (0:ℝ)..b y, F y t) (∫ t in (0:ℝ)..b x, G x t) x := by
  let avg (y : ℝ) := ∫ t in (0:ℝ)..1, F y ((b y-b x)*t+b x)
  have hc : Continuous avg := by
    apply continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y t => F y ((b y-b x)*t+b x))
    exact hf.comp (show Continuous (fun z : ℝ × ℝ => (z.1,(b z.1-b x)*z.2+b x)) by fun_prop)
  have hz : avg x = 0 := by simp [avg,hzero]
  have aux : HasDerivAt (fun y => (b y-b x)*avg y) 0 x := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    have H := (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mul
      ((hc.tendsto x).mono_left (nhdsWithin_le_nhds (s := {x}ᶜ)))
    rw [hz,mul_zero] at H
    apply H.congr'
    filter_upwards with y
    simp only [slope_def_field,sub_self,zero_mul,sub_zero]
    ring
  have H := (fixedEndpoint hf hg hder x (b x)).fun_add aux
  rw [add_zero] at H
  apply H.congr_of_eventuallyEq
  filter_upwards with y
  have hsc := continuous_section hf y
  have e : (b y-b x)*avg y = ∫ t in b x..b y, F y t := by
    simpa [avg,smul_eq_mul] using
      (smul_integral_comp_mul_add (a := 0) (b := 1) (F y) (b y-b x) (b x))
  rw [e,integral_add_adjacent_intervals (hsc.intervalIntegrable _ _) (hsc.intervalIntegrable _ _)]

theorem strict_integral {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : Continuous f) (hg : Continuous g) (h : ∀ x ∈ Ioo a b, f x < g x) :
    (∫ x in a..b, f x) < ∫ x in a..b, g x := by
  rw [← sub_pos, ← integral_sub (hg.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  exact intervalIntegral_pos_of_pos_on
    ((hg.sub hf).intervalIntegrable _ _) (fun x hx => sub_pos.mpr (h x hx)) hab

def mean (b : ℝ) (W f : ℝ → ℝ) := (∫ x in (0:ℝ)..b, W x * f x) / (∫ x in (0:ℝ)..b, W x)

theorem weighted_total {b : ℝ} {W : ℝ → ℝ} (hb : 0 < b)
    (hc : Continuous W) (hp : ∀ x ∈ Ioo 0 b, 0 < W x) : 0 < ∫ x in (0:ℝ)..b, W x :=
  intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _) hp hb

theorem mean_lt {b : ℝ} {W f : ℝ → ℝ} {c : ℝ} (hb : 0 < b)
    (hc : Continuous W) (hp : ∀ x ∈ Ioo 0 b, 0 < W x)
    (hf : Continuous f) (h : ∀ x ∈ Ioo 0 b, f x < c) : mean b W f < c := by
  unfold mean
  rw [div_lt_iff₀ (weighted_total hb hc hp),← intervalIntegral.integral_const_mul]
  apply strict_integral hb (hc.mul hf) (continuous_const.mul hc)
  intro x hx
  rw [mul_comm c]
  exact mul_lt_mul_of_pos_left (h x hx) (hp x hx)

theorem mean_pos {b : ℝ} {W f : ℝ → ℝ} (hb : 0 < b)
    (hc : Continuous W) (hp : ∀ x ∈ Ioo 0 b, 0 < W x)
    (hf : Continuous f) (h : ∀ x ∈ Ioo 0 b, 0 < f x) : 0 < mean b W f :=
  div_pos (weighted_total hb (hc.mul hf) (fun x hx => mul_pos (hp x hx) (h x hx)))
    (weighted_total hb hc hp)

theorem centered (b w : ℝ) {W f : ℝ → ℝ} (hc : Continuous W) (hf : Continuous f) :
    (∫ x in (0:ℝ)..b, W x * (f x - w)) =
       (∫ x in (0:ℝ)..b, W x*f x) - (∫ x in (0:ℝ)..b, W x)*w := by
  simp_rw [mul_sub]
  rw [integral_sub ((hc.mul hf).intervalIntegrable _ _)
    ((hc.mul continuous_const).intervalIntegrable _ _),intervalIntegral.integral_mul_const]

/-- Strict monotone-likelihood-ratio comparison. The score need only be
defined correctly on the open interval and may diverge at the cutoff. -/
theorem mean_strict {b : ℝ} {W V f score : ℝ → ℝ} (hb : 0 < b)
    (hc : Continuous W) (hp : ∀ x ∈ Ioo 0 b, 0 < W x)
    (vc : Continuous V) (vp : ∀ x ∈ Ioo 0 b, 0 < V x)
    (hf : Continuous f) (fz : f 0 = 0) (fm : StrictMonoOn f (Icc 0 b))
    (hs : StrictMonoOn score (Ioo 0 b)) (hrel : ∀ x ∈ Ioo 0 b, V x = W x * score x) :
    mean b W f < mean b V f := by
  let w := mean b W f
  have lo : f 0 < w := by
    rw [fz]
    exact mean_pos hb hc hp hf fun x hx => fz.symm.trans_lt
      (fm ⟨le_rfl,hb.le⟩ (Ioo_subset_Icc_self hx) hx.1)
  have hi : w < f b := mean_lt hb hc hp hf fun x hx =>
    fm (Ioo_subset_Icc_self hx) ⟨hb.le,le_rfl⟩ hx.2
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hb.le hf.continuousOn
    (show w ∈ Icc (f 0) (f b) from ⟨lo.le,hi.le⟩)
  have ht' : t ∈ Ioo (0:ℝ) b := by
    rw [← he] at lo hi
    exact ⟨(fm.lt_iff_lt ⟨le_rfl,hb.le⟩ ht).mp lo,
      (fm.lt_iff_lt ht ⟨hb.le,le_rfl⟩).mp hi⟩
  let L := fun x => score t * (W x * (f x-w))
  let R := fun x => V x * (f x-w)
  have cl : Continuous L := by unfold L; fun_prop
  have cr : Continuous R := by unfold R; fun_prop
  have lt : (∫ x in (0:ℝ)..b, L x) < ∫ x in (0:ℝ)..b, R x := by
    rw [← integral_add_adjacent_intervals (cl.intervalIntegrable 0 t) (cl.intervalIntegrable t b),
      ← integral_add_adjacent_intervals (cr.intervalIntegrable 0 t) (cr.intervalIntegrable t b)]
    apply add_lt_add
    · apply strict_integral ht'.1 cl cr
      intro x hx
      have hx' : x ∈ Ioo (0:ℝ) b := ⟨hx.1,hx.2.trans ht'.2⟩
      have hf' := fm (Ioo_subset_Icc_self hx') ht hx.2
      have hh := mul_lt_mul_of_neg_right (hs hx' ht' hx.2)
        (mul_neg_of_pos_of_neg (hp x hx') (sub_neg.mpr (hf'.trans_eq he)))
      unfold L R
      rw [hrel x hx']
      linarith only [hh]
    · apply strict_integral ht'.2 cl cr
      intro x hx
      have hx' : x ∈ Ioo (0:ℝ) b := ⟨ht'.1.trans hx.1,hx.2⟩
      have hf' := fm ht (Ioo_subset_Icc_self hx') hx.1
      have hh := mul_lt_mul_of_pos_right (hs ht' hx' hx.1)
        (mul_pos (hp x hx') (sub_pos.mpr (he.symm.trans_lt hf')))
      unfold L R
      rw [hrel x hx']
      linarith only [hh]
  unfold L R at lt
  rw [intervalIntegral.integral_const_mul,centered b w hc hf,centered b w vc hf] at lt
  have hw : (∫ x in (0:ℝ)..b, W x) * w = ∫ x in (0:ℝ)..b, W x * f x :=
    mul_div_cancel₀ _ (weighted_total hb hc hp).ne'
  rw [hw,sub_self,mul_zero] at lt
  change w < _ / _
  rw [lt_div_iff₀ (weighted_total hb vc vp),mul_comm]
  exact sub_pos.mp lt

end RAR

end

/- Module King -/
/-! # The fermionic King integrands (Section 2)
The upper endpoint implements the truncation. We use the smooth interior
formula beyond that endpoint only to differentiate the parameter integral.
-/
noncomputable section
open Real Set Filter Topology
namespace RAR

structure Parameters where
  κ : ℝ
  χ : ℝ
  K : ℝ
  hk : 0 < κ
  hc : 0 ≤ χ
  hK : 0 < K

namespace King

def energy (u : ℝ) := √(1+u^2)
def edge (H : ℝ) := √(exp H ^ 2 - 1)
def y (H u : ℝ) := exp (-H) * energy u
def speed (u : ℝ) := u^2 / (3*(1+u^2))
def fourthWeight (u : ℝ) := speed u * (3 * speed u) / 5

theorem energy_pos (u : ℝ) : 0 < energy u := by unfold energy; positivity
theorem energy_sq (u : ℝ) : energy u ^ 2 = 1+u^2 := Real.sq_sqrt (by positivity)
theorem edge_sq_pos {H : ℝ} (hh : 0 < H) : 0 < exp H ^ 2 - 1 := by
  nlinarith [Real.one_lt_exp_iff.mpr hh]
theorem edge_pos {H : ℝ} (hh : 0 < H) : 0 < edge H :=
  Real.sqrt_pos_of_pos (edge_sq_pos hh)
theorem edge_y {H : ℝ} (hh : 0 < H) : y H (edge H) = 1 := by
  unfold y energy edge
  rw [Real.sq_sqrt (edge_sq_pos hh).le,add_sub_cancel,Real.sqrt_sq (exp_pos H).le,
    Real.exp_neg,inv_mul_cancel₀ (exp_ne_zero H)]

theorem speed_cont : Continuous speed := by
  unfold speed
  fun_prop (disch := intros; positivity)
theorem speed_pos {u : ℝ} (hu : 0 < u) : 0 < speed u := by unfold speed; positivity
theorem speed_lt (u : ℝ) : speed u < 1/3 := by
  unfold speed
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith
theorem speed_inc (b : ℝ) : StrictMonoOn speed (Icc 0 b) := by
  intro u hu v hv huv
  unfold speed
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [(sq_lt_sq₀ hu.1 hv.1).mpr huv]
theorem y_inc (H b : ℝ) : StrictMonoOn (y H) (Icc 0 b) := by
  intro u hu v hv huv
  apply mul_lt_mul_of_pos_left _ (exp_pos _)
  exact Real.sqrt_lt_sqrt (by positivity) (add_lt_add_left ((sq_lt_sq₀ hu.1 hv.1).mpr huv) _)
theorem y_pos (H u : ℝ) : 0 < y H u := mul_pos (exp_pos _) (energy_pos _)

variable (P : Parameters)
def z (H u : ℝ) := exp ((y H u - 1)/P.κ)
def den (H u : ℝ) := 1 + P.χ * z P H u
def f (H u : ℝ) := (1-z P H u) / den P H u
def g (H u : ℝ) := ((1+P.χ) * z P H u * y H u) / (P.κ * den P H u ^ 2)
def W (H u : ℝ) := (P.K * energy u * u^2) * f P H u
def V (H u : ℝ) := (P.K * energy u * u^2) * g P H u
def score (H u : ℝ) :=
  ((1+P.χ)/P.κ * y H u * (z P H u / den P H u)) / (1 - z P H u)

theorem z_pos (H u : ℝ) : 0 < z P H u := exp_pos _
theorem den_pos (H u : ℝ) : 0 < den P H u :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hc (z_pos P H u).le)
theorem z_lt {H u : ℝ} (hh : 0 < H) (hu : u ∈ Ioo 0 (edge H)) : z P H u < 1 := by
  have he := (y_inc H (edge H)) (Ioo_subset_Icc_self hu) ⟨(edge_pos hh).le,le_rfl⟩ hu.2
  rw [edge_y hh] at he
  exact exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (sub_neg.mpr he) P.hk)
theorem f_edge {H : ℝ} (hh : 0 < H) : f P H (edge H) = 0 := by
  simp [f,z,edge_y hh]
theorem W_edge {H : ℝ} (hh : 0 < H) : W P H (edge H) = 0 := by
  simp [W,f_edge P hh]
theorem W_pos {H : ℝ} (hh : 0 < H) : ∀ u ∈ Ioo 0 (edge H), 0 < W P H u := by
  intro u hu
  exact mul_pos (mul_pos (mul_pos P.hK (energy_pos _)) (sq_pos_of_pos hu.1))
    (div_pos (sub_pos.mpr (z_lt P hh hu)) (den_pos _ _ _))
theorem V_pos (H : ℝ) : ∀ u ∈ Ioo 0 (edge H), 0 < V P H u := by
  intro u hu
  have := P.hc
  have := P.hk
  have hz := z_pos P H u
  have hy := y_pos H u
  have hd := den_pos P H u
  apply mul_pos (mul_pos (mul_pos P.hK (energy_pos _)) (sq_pos_of_pos hu.1))
  unfold g
  positivity

theorem W_cont : Continuous (Function.uncurry (W P)) := by
  unfold Function.uncurry W f
  have hz : Continuous (fun t : ℝ × ℝ => z P t.1 t.2) := by unfold z y energy; fun_prop
  have hd : Continuous (fun t : ℝ × ℝ => den P t.1 t.2) := by unfold den; fun_prop
  have he : Continuous energy := by unfold energy; fun_prop
  exact (show Continuous (fun t : ℝ × ℝ => P.K * energy t.2 * t.2^2) by fun_prop).mul
    ((continuous_const.sub hz).div hd (fun t => (den_pos P t.1 t.2).ne'))
theorem V_cont : Continuous (Function.uncurry (V P)) := by
  unfold Function.uncurry V g
  have hy : Continuous (fun t : ℝ × ℝ => y t.1 t.2) := by unfold y energy; fun_prop
  have hz : Continuous (fun t : ℝ × ℝ => z P t.1 t.2) := by unfold z; fun_prop
  have hd : Continuous (fun t : ℝ × ℝ => den P t.1 t.2) := by unfold den; fun_prop
  have he : Continuous energy := by unfold energy; fun_prop
  exact (show Continuous (fun t : ℝ × ℝ => P.K * energy t.2 * t.2^2) by fun_prop).mul
    (((continuous_const.mul hz).mul hy).div (continuous_const.mul (hd.pow 2))
      (fun t => (mul_pos P.hk (sq_pos_of_pos (den_pos P t.1 t.2))).ne'))

theorem score_eq {H : ℝ} (hh : 0 < H) (u : ℝ) (hu : u ∈ Ioo 0 (edge H)) :
    V P H u = W P H u * score P H u := by
  have h₀ := (sub_pos.mpr (z_lt P hh hu)).ne'
  have h₁ := (den_pos P H u).ne'
  have h₂ := P.hk.ne'
  unfold V W f g score
  field_simp

theorem score_strict {H : ℝ} (hh : 0 < H) : StrictMonoOn (score P H) (Ioo 0 (edge H)) := by
  intro u hu v hv h
  have hy := y_inc H (edge H) (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv) h
  have hz : z P H u < z P H v :=
    exp_lt_exp.mpr (div_lt_div_of_pos_right (sub_lt_sub_right hy 1) P.hk)
  have hratio : z P H u / den P H u < z P H v / den P H v := by
    rw [div_lt_div_iff₀ (den_pos _ _ _) (den_pos _ _ _)]
    unfold den
    linarith only [hz]
  have hc : 0 < (1+P.χ)/P.κ :=
    div_pos (add_pos_of_pos_of_nonneg zero_lt_one P.hc) P.hk
  have htop := mul_lt_mul_of_pos_left hy hc
  have hw := mul_lt_mul_of_pos_left hratio (mul_pos hc (y_pos H v))
  have hl := mul_lt_mul_of_pos_right htop (div_pos (z_pos P H u) (den_pos P H u))
  exact (div_lt_div_of_pos_right (hl.trans hw) (sub_pos.mpr (z_lt P hh hu))).trans
    (div_lt_div_of_pos_left (mul_pos (mul_pos hc (y_pos H v))
       (div_pos (z_pos P H v) (den_pos P H v))) (sub_pos.mpr (z_lt P hh hv))
        (sub_lt_sub_left hz 1))

end King
end RAR

end

/- Module Moments -/
/-! # Lemma 2 from the continuous cutoff integrals
The derivatives are Lean's real derivatives, not supplied moment values.
-/
noncomputable section
open Real Set Filter Topology intervalIntegral

namespace RAR.King
variable (P : Parameters)

def density (H : ℝ) := ∫ u in (0:ℝ)..edge H, W P H u
def pressure (H : ℝ) := ∫ u in (0:ℝ)..edge H, W P H u * speed u
def ratio (H : ℝ) := pressure P H / density P H
def sound (H : ℝ) := deriv (pressure P) H / deriv (density P) H
def moment4 (H : ℝ) := mean (edge H) (W P H) fourthWeight

theorem energy_d (u : ℝ) : HasDerivAt energy (u / energy u) u := by
  have hx : HasDerivAt (fun t : ℝ => 1+t^2) (2*u) u := by
    apply (((hasDerivAt_id' u).fun_pow 2).const_add 1).congr_deriv
    norm_num
  apply (hx.sqrt (by dsimp; positivity)).congr_deriv
  unfold energy
  ring

theorem edge_d {H : ℝ} (hh : 0 < H) : DifferentiableAt ℝ edge H := by
  exact ((((Real.hasDerivAt_exp H).fun_pow 2).sub_const 1).sqrt
    (edge_sq_pos hh).ne').differentiableAt

theorem f_dH (H u : ℝ) : HasDerivAt (fun t => f P t u) (g P H u) H := by
  have hy : HasDerivAt (fun t => y t u) (-y H u) H := by
    apply ((hasDerivAt_id' H).neg.exp.mul_const (energy u)).congr_deriv
    simp [y]
  have hz : HasDerivAt (fun t => z P t u) (z P H u * (-y H u / P.κ)) H :=
    ((hy.sub_const 1).div_const P.κ).exp
  apply ((hz.const_sub 1).fun_div ((hz.const_mul P.χ).const_add 1)
    (den_pos P H u).ne').congr_deriv
  unfold g den
  have hd := (den_pos P H u).ne'
  unfold den at hd
  have hk := P.hk.ne'
  field_simp
  ring

theorem f_du (H u : ℝ) :
    HasDerivAt (f P H) (-(g P H u)*u/energy u^2) u := by
  have hy : HasDerivAt (y H) (y H u*u/energy u^2) u := by
    apply ((energy_d u).const_mul (exp (-H))).congr_deriv
    unfold y
    have := (energy_pos u).ne'
    field_simp
  have hz : HasDerivAt (z P H) (z P H u * (y H u*u/energy u^2/P.κ)) u :=
    ((hy.sub_const 1).div_const P.κ).exp
  apply ((hz.const_sub 1).fun_div ((hz.const_mul P.χ).const_add 1)
    (den_pos P H u).ne').congr_deriv
  unfold g den
  have hd := (den_pos P H u).ne'
  unfold den at hd
  have hk := P.hk.ne'
  have he := (energy_pos u).ne'
  field_simp
  ring

theorem W_dH (H u : ℝ) : HasDerivAt (fun t => W P t u) (V P H u) H :=
  (f_dH P H u).const_mul _

theorem density_d {H : ℝ} (hh : 0 < H) :
    HasDerivAt (density P) (∫ u in (0:ℝ)..edge H, V P H u) H :=
  movingEndpoint (W_cont P) (V_cont P) (W_dH P)
    (by unfold edge; fun_prop) (edge_d hh) (W_edge P hh)

theorem pressure_d {H : ℝ} (hh : 0 < H) :
    HasDerivAt (pressure P) (∫ u in (0:ℝ)..edge H, V P H u * speed u) H := by
  apply movingEndpoint (F := fun h u => W P h u * speed u)
    (G := fun h u => V P h u * speed u)
  · exact (W_cont P).mul (speed_cont.comp continuous_snd)
  · exact (V_cont P).mul (speed_cont.comp continuous_snd)
  · exact fun h u => (W_dH P h u).mul_const _
  · unfold edge; fun_prop
  · exact edge_d hh
  · simp [W_edge P hh]

theorem pressure_primitive (H u : ℝ) :
    HasDerivAt (fun x => P.K * energy x * x^3 / 3 * f P H x)
      (W P H u + W P H u * speed u - V P H u * speed u) u := by
  apply ((((energy_d u).const_mul P.K).fun_mul
    ((hasDerivAt_id' u).fun_pow 3)).div_const 3 |>.fun_mul (f_du P H u)).congr_deriv
  unfold W V speed
  rw [← energy_sq]
  have he := (energy_pos u).ne'
  norm_num
  field_simp
  ring

/-- Integration by parts with both endpoint terms evaluated. -/
theorem enthalpy_identity {H : ℝ} (hh : 0 < H) :
    deriv (pressure P) H = density P H + pressure P H := by
  have cw := continuous_section (W_cont P) H
  have cv := continuous_section (V_cont P) H
  have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := edge H)
    (fun u _ => pressure_primitive P H u)
    (((cw.add (cw.mul speed_cont)).sub (cv.mul speed_cont)).intervalIntegrable _ _)
  rw [integral_sub ((cw.add (cw.mul speed_cont)).intervalIntegrable _ _)
    ((cv.mul speed_cont).intervalIntegrable _ _),
    integral_add (cw.intervalIntegrable _ _) ((cw.mul speed_cont).intervalIntegrable _ _)] at h
  simp only [f_edge P hh, mul_zero,zero_pow (by decide : 3 ≠ 0),zero_div,zero_mul,sub_zero] at h
  rw [(pressure_d P hh).deriv]
  exact (sub_eq_zero.mp h).symm

theorem density_pos {H : ℝ} (hh : 0 < H) : 0 < density P H :=
  weighted_total (edge_pos hh) (continuous_section (W_cont P) H) (W_pos P hh)

theorem density_deriv_pos {H : ℝ} (hh : 0 < H) : 0 < deriv (density P) H := by
  rw [(density_d P hh).deriv]
  exact weighted_total (edge_pos hh) (continuous_section (V_cont P) H) (V_pos P H)

theorem ratio_pos {H : ℝ} (hh : 0 < H) : 0 < ratio P H :=
  mean_pos (edge_pos hh) (continuous_section (W_cont P) H) (W_pos P hh)
    speed_cont fun _ hu => speed_pos hu.1

theorem sound_eq {H : ℝ} (hh : 0 < H) : sound P H = mean (edge H) (V P H) speed := by
  rw [sound,(pressure_d P hh).deriv,(density_d P hh).deriv]
  rfl

theorem ratio_lt_sound {H : ℝ} (hh : 0 < H) : ratio P H < sound P H := by
  rw [sound_eq P hh]
  exact mean_strict (edge_pos hh) (continuous_section (W_cont P) H) (W_pos P hh)
    (continuous_section (V_cont P) H) (V_pos P H) speed_cont (by simp [speed])
    (speed_inc _) (score_strict P hh) (score_eq P hh)

theorem sound_lt {H : ℝ} (hh : 0 < H) : sound P H < 1/3 := by
  rw [sound_eq P hh]
  exact mean_lt (edge_pos hh) (continuous_section (V_cont P) H)
    (V_pos P H) speed_cont fun u _ => speed_lt u

theorem fourth_cont : Continuous fourthWeight := by
  have := speed_cont
  unfold fourthWeight
  fun_prop

theorem fourth_pos {H : ℝ} (hh : 0 < H) : 0 < moment4 P H := by
  apply mean_pos (edge_pos hh) (continuous_section (W_cont P) H) (W_pos P hh) fourth_cont
  intro u hu
  have := speed_pos hu.1
  unfold fourthWeight
  positivity

theorem fourth_lt {H : ℝ} (hh : 0 < H) : moment4 P H < ratio P H / 5 := by
  have cw := continuous_section (W_cont P) H
  have h := strict_integral (edge_pos hh) (cw.mul fourth_cont)
    ((cw.mul speed_cont).mul (continuous_const (y := (1/5:ℝ)))) (by
      intro u hu
      rw [mul_assoc]
      apply mul_lt_mul_of_pos_left _ (W_pos P hh u hu)
      unfold fourthWeight
      nlinarith [mul_lt_mul_of_pos_left (speed_lt u) (speed_pos hu.1)])
  rw [intervalIntegral.integral_mul_const] at h
  unfold moment4 mean ratio pressure
  apply lt_of_lt_of_eq (div_lt_div_of_pos_right h (density_pos P hh))
  ring

/-- Lemma 2 supplies every admissibility condition used in the collapse proof. -/
def state {H : ℝ} (hh : 0 < H) : State :=
  ⟨ratio P H,sound P H,moment4 P H,ratio_pos P hh,ratio_lt_sound P hh,
    sound_lt P hh,fourth_pos P hh,fourth_lt P hh⟩

theorem lemma_two {H : ℝ} (hh : 0 < H) :
    deriv (pressure P) H = density P H + pressure P H ∧
    0 < ratio P H ∧ ratio P H < sound P H ∧ sound P H < 1/3 ∧
    0 < moment4 P H ∧ moment4 P H < ratio P H / 5 ∧
    0 < D (ratio P H) (sound P H) (moment4 P H) :=
  ⟨enthalpy_identity P hh,ratio_pos P hh,ratio_lt_sound P hh,sound_lt P hh,
    fourth_pos P hh,fourth_lt P hh,D_pos (state P hh)⟩

end RAR.King

end

/- Module Crossing -/
/-! # The finite-time crossing (Sections 6–7)
Use d = δ, u = t / (δ R_*). Outgoing and ingoing L are divided by δ.
The three correction functions encode a local Taylor expansion, extended
continuously to d = 0. Only their restrictions near [0,4] are used.
No assumption mentions the existence, uniqueness or location of a zero.
-/
noncomputable section
open Filter Set Topology Asymptotics
namespace RAR

theorem dpos : ∀ᶠ d in small, 0 < d := self_mem_nhdsWithin

theorem dzero : Tendsto (fun d : ℝ => d) small (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem small_interval {P : ℝ → Prop} (h : ∀ᶠ d in small, P d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d, 0 < d → d < ε → P d := by
  obtain ⟨ε,hε,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  exact ⟨ε,hε,fun _ hd he => hs ⟨hd,he⟩⟩

/-- Smoothness data, in scaled coordinates. The upper derivative bound
only concerns the remainder, so it need not have either sign. -/
structure Trace where
  p : ℝ × ℝ → ℝ
  m : ℝ × ℝ → ℝ
  k : ℝ × ℝ → ℝ
  cp : Continuous p
  cm : Continuous m
  ck : Continuous k
  start : ∀ᶠ d in small, p (d,0) = 0 ∧ m (d,0) = 0 ∧ k (d,0) = 0
  regular : ∃ M : ℝ, ∀ᶠ d in small, ∀ u ∈ Ioo (0:ℝ) 4,
    ∃ v, HasDerivAt (fun s => p (d,s)) v u ∧ v ≤ M

namespace Trace
variable (X : Trace) (A : ℝ)

def out (d u : ℝ) := 1 - A*u + d^2 * X.p (d,u)
def inn (d u : ℝ) := -1 - A*u + d^2 * X.m (d,u)
def clock (d u : ℝ) := d*u + d^3 * X.k (d,u)
def Trapped (d u : ℝ) := X.out A d u < 0 ∧ X.inn A d u < 0

def First (d u : ℝ) : Prop :=
  u ∈ Ioo (0:ℝ) 4 ∧ X.out A d u = 0 ∧ X.inn A d u < 0 ∧
  (∀ s ∈ Ico 0 u, 0 < X.out A d s) ∧
  (∀ s ∈ Ioc u 4, X.out A d s < 0) ∧
  (∀ᶠ s in 𝓝[>] u, X.Trapped A d s)

theorem out_cont (d : ℝ) : Continuous (X.out A d) := by
  unfold out
  have := X.cp
  fun_prop

theorem inn_cont (d : ℝ) : Continuous (X.inn A d) := by
  unfold inn
  have := X.cm
  fun_prop

theorem out_limit (u : ℝ) :
    Tendsto (fun d => X.out A d u) small (𝓝 (1 - A*u)) := by
  have h := (X.cp.tendsto (0,u)).comp (dzero.prodMk_nhds tendsto_const_nhds)
  simpa [out, Function.comp_def] using
    (tendsto_const_nhds (x := 1 - A*u)).add ((dzero.pow 2).mul h)

theorem inn_limit {r : ℝ → ℝ} {u : ℝ} (hr : Tendsto r small (𝓝 u)) :
    Tendsto (fun d => X.inn A d (r d)) small (𝓝 (-1 - A*u)) := by
  have h := (X.cm.tendsto (0,u)).comp (dzero.prodMk_nhds hr)
  simpa [inn, Function.comp_def] using
    ((tendsto_const_nhds (x := (-1 : ℝ))).sub (hr.const_mul A)).add ((dzero.pow 2).mul h)

theorem decreasing (ha : 0 < A) :
    ∀ᶠ d in small, StrictAntiOn (X.out A d) (Icc 0 4) := by
  obtain ⟨M,hM⟩ := X.regular
  have ht : Tendsto (fun d : ℝ => d^2*M) small (𝓝 0) := by
    simpa using (dzero.pow 2).mul_const M
  filter_upwards [hM, ht.eventually_lt_const ha] with d hd hd'
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 4) (X.out_cont A d).continuousOn
  intro u hu
  rw [interior_Icc] at hu
  obtain ⟨v,hv,hle⟩ := hd u hu
  have hdiff : HasDerivAt (X.out A d) (0 - A*1 + d^2*v) u :=
    ((hasDerivAt_const u (1:ℝ)).sub ((hasDerivAt_id' u).const_mul A)).add (hv.const_mul (d^2))
  rw [hdiff.deriv]
  linarith [mul_le_mul_of_nonneg_left hle (sq_nonneg d)]

/-- A root is selected only after proving existence by the IVT.
Its value outside the small-parameter regime is irrelevant. -/
def root (d : ℝ) : ℝ := by
  classical
  exact if h : ∃ u ∈ Icc (0:ℝ) 4, X.out A d u = 0 then h.choose else 0

theorem root_spec (ha : 1/2 < A) :
    ∀ᶠ d in small, X.root A d ∈ Ioo (0:ℝ) 4 ∧ X.out A d (X.root A d) = 0 := by
  filter_upwards [(X.out_limit A 0).eventually_const_lt (show 0 < 1-A*0 by linarith),
    (X.out_limit A 4).eventually_lt_const (show 1-A*4 < 0 by linarith)] with d h0 h4
  have h : ∃ u ∈ Icc (0:ℝ) 4, X.out A d u = 0 :=
    intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 4) (X.out_cont A d).continuousOn
      (show (0:ℝ) ∈ Icc (X.out A d 4) (X.out A d 0) from ⟨h4.le,h0.le⟩)
  have he : X.root A d ∈ Icc (0:ℝ) 4 ∧ X.out A d (X.root A d) = 0 := by
    rw [root, dif_pos h]
    exact h.choose_spec
  refine ⟨⟨lt_of_le_of_ne he.1.1 ?_,lt_of_le_of_ne he.1.2 ?_⟩,he.2⟩
  · intro hx
    exact h0.ne (hx ▸ he.2.symm : 0 = X.out A d 0)
  · intro hx
    exact h4.ne (by rw [← hx, he.2])

theorem root_limit (ha : 1/2 < A) : Tendsto (X.root A) small (𝓝 (1/A)) := by
  have hA : 0 < A := by linarith
  have h0 := one_div_pos.mpr hA
  have h4 : 1 / A < 4 := (div_lt_iff₀ hA).mpr (by linarith)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases h : b < 0
    · filter_upwards [X.root_spec A ha] with d hd
      exact h.trans hd.1.1
    have hg : 0 < 1-A*b := by linarith [(lt_div_iff₀ hA).mp hb]
    filter_upwards [X.root_spec A ha,X.decreasing A hA,
      (X.out_limit A b).eventually_const_lt hg] with d hd hanti hpos
    exact (hanti.lt_iff_gt (Ioo_subset_Icc_self hd.1)
      (show b ∈ Icc (0:ℝ) 4 from ⟨le_of_not_gt h,(hb.trans h4).le⟩)).mp (hd.2.trans_lt hpos)
  · intro b hb
    by_cases h : 4 < b
    · filter_upwards [X.root_spec A ha] with d hd
      exact hd.1.2.trans h
    have hg : 1-A*b < 0 := by linarith [(div_lt_iff₀ hA).mp hb]
    filter_upwards [X.root_spec A ha,X.decreasing A hA,
      (X.out_limit A b).eventually_lt_const hg] with d hd hanti hneg
    exact (hanti.lt_iff_gt (show b ∈ Icc (0:ℝ) 4 from ⟨(h0.trans hb).le,le_of_not_gt h⟩)
      (Ioo_subset_Icc_self hd.1)).mp (hneg.trans_eq hd.2.symm)

/-- Strict signs before and after the first marginal sphere. -/
theorem first_eventually (ha : 1/2 < A) :
    ∀ᶠ d in small, X.First A d (X.root A d) := by
  have hA : 0 < A := by linarith
  have hg : -1-A*(1/A) < 0 := by have := one_div_pos.mpr hA; nlinarith
  filter_upwards [X.root_spec A ha, X.decreasing A hA,
    (X.inn_limit A (X.root_limit A ha)).eventually_lt_const hg] with d hd hanti hi
  have post : ∀ s ∈ Ioc (X.root A d) 4, X.out A d s < 0 := by
    intro s hs
    exact (hanti (Ioo_subset_Icc_self hd.1) ⟨hd.1.1.le.trans hs.1.le,hs.2⟩ hs.1).trans_eq hd.2
  refine ⟨hd.1,hd.2,hi,?_,post,?_⟩
  · intro s hs
    exact hd.2.symm.trans_lt (hanti ⟨hs.1,hs.2.le.trans hd.1.2.le⟩ (Ioo_subset_Icc_self hd.1) hs.2)
  · have hh := (X.inn_cont A d).continuousWithinAt (x := X.root A d)
      (s := Ioi (X.root A d))
    filter_upwards [eventually_mem_nhdsWithin,
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const hd.1.2,
      hh.tendsto.eventually_lt_const hi] with s hs h4 hn
    exact ⟨post s ⟨hs,h4.le⟩,hn⟩

def time (d : ℝ) : ℝ := X.clock d (X.root A d)
def cubic : ℝ := X.p (0,1/A)/A + X.k (0,1/A)

/-- The cubic coefficient follows by substituting the root into the
Taylor expansion. In particular it is not an input about the root. -/
theorem cubic_limit (ha : 1/2 < A) :
    Tendsto (fun d => (X.time A d - d*(1/A))/d^3) small (𝓝 (X.cubic A)) := by
  have hA : 0 < A := by linarith
  have hz := dzero.prodMk_nhds (X.root_limit A ha)
  have h := (((X.cp.tendsto _).comp hz).div_const A).add ((X.ck.tendsto _).comp hz)
  apply h.congr'
  filter_upwards [X.root_spec A ha,dpos] with d hr hd
  change X.p (d,X.root A d)/A + X.k (d,X.root A d) = _
  unfold time clock
  have he := hr.2
  unfold out at he
  field_simp
  linear_combination he

theorem leading_order (ha : 1/2 < A) :
    (fun d => X.time A d - d*(1/A)) =O[small] (fun d => d^3) := by
  refine isBigO_of_div_tendsto_nhds ?_ _ (X.cubic_limit A ha)
  filter_upwards [dpos] with d hd
  exact fun h => (ne_of_gt (pow_pos hd 3) h).elim

end Trace
end RAR

end

/- Module Delay -/
/-! # The pressure comparison and conditional form of Theorem 1
The matching hypothesis is about the limiting Taylor coefficients of the
two fields, never about the zeros. All lengths are in units of R_*.
-/
noncomputable section
open Set Topology Filter Asymptotics
namespace RAR

def h₁ (w : ℝ) := (1-w)/2
def h₂ (w : ℝ) := -(1+w)/2
def hsum (w : ℝ) := h₁ w + 2*h₂ w

/-- Twice the second derivative of radial pressure divided by ρ_*.
These expressions use the two constitutive calculations before simplification. -/
def fluid (S : State) := -2*S.a*(1+S.w)*hsum S.w
def gas (S : State) :=
  2 * (-(hsum S.w + 2*h₁ S.w)*S.w + (3*h₁ S.w + 2*h₂ S.w)*S.q)

theorem pressure_E (S : State) : fluid S = S.a*(1+S.w)*(1+3*S.w) := by
  unfold fluid hsum h₁ h₂
  ring

theorem pressure_V (S : State) : gas S = (5*S.w-1)*(S.w-S.q) := by
  unfold gas hsum h₁ h₂
  ring

theorem pressure_gap (S : State) : fluid S - gas S = D S.w S.a S.q := by
  rw [pressure_E,pressure_V]
  rfl

theorem pressure_signs (S : State) (h : S.w < 1/5) : 0 < fluid S ∧ gas S < 0 := by
  rw [pressure_E,pressure_V]
  have hw := S.hw
  have ha := S.hw.trans S.hwa
  exact ⟨by positivity, mul_neg_of_neg_of_pos (by linarith) (by linarith [S.hqw])⟩

/-- The common part g of the fourth derivative of the metric cancels.
The factor 1/4 is 4π times the reference density divided by 2 in units R_*=1. -/
def fourth (g pressure : ℝ) := g - pressure/4

theorem fourth_jump (S : State) (g : ℝ) :
    fourth g (gas S) - fourth g (fluid S) = D S.w S.a S.q / 4 := by
  unfold fourth
  rw [← pressure_gap]
  ring

/-- At d=0 the order-d² corrections to L_+/d have the same linear and
quadratic parts. The conformal clock correction is common. -/
structure Matched (S : State) (E V : Trace) : Prop where
  jets : ∃ b c g : ℝ, ∀ u ∈ Icc (0:ℝ) 4,
    E.p (0,u) = b*u + c*u^2 + fourth g (fluid S)*u^3/6 ∧
    V.p (0,u) = b*u + c*u^2 + fourth g (gas S)*u^3/6 ∧
    E.k (0,u) = V.k (0,u)

theorem slope_half (S : State) : 1/2 < slope S.w := by
  unfold slope
  linarith [S.hw]

namespace Matched
variable {S : State} {E V : Trace}

theorem difference (H : Matched S E V) :
    V.cubic (slope S.w) - E.cubic (slope S.w) = delay S.w S.a S.q := by
  have hA := slope_pos S
  have hB := slope_half S
  obtain ⟨b,c,g,h⟩ := H.jets
  obtain ⟨e,v,k⟩ := h (1/slope S.w) ⟨(one_div_pos.mpr hA).le,
    (div_le_iff₀ hA).mpr (by linarith)⟩
  unfold Trace.cubic
  rw [e,v,k,show fourth g (gas S) = D S.w S.a S.q/4 + fourth g (fluid S)
     from sub_eq_iff_eq_add.mp (fourth_jump S g)]
  unfold slope delay
  have hw : 0 < 1 + S.w := by linarith [S.hw]
  field_simp
  ring

theorem limit (H : Matched S E V) :
    Tendsto (fun d => (V.time (slope S.w) d - E.time (slope S.w) d)/d^3)
      small (𝓝 (delay S.w S.a S.q)) := by
  rw [← H.difference]
  apply ((V.cubic_limit _ (slope_half S)).sub (E.cubic_limit _ (slope_half S))).congr'
  filter_upwards with d
  ring

theorem expansion (H : Matched S E V) :
    (fun d => V.time (slope S.w) d - E.time (slope S.w) d - delay S.w S.a S.q*d^3)
      =o[small] (fun d => d^3) := by
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [dpos] with d hd
    exact fun h => (ne_of_gt (pow_pos hd 3) h).elim
  · have hh := H.limit.sub_const (delay S.w S.a S.q)
    rw [sub_self] at hh
    apply hh.congr'
    filter_upwards [dpos] with d hd
    field_simp

theorem later (H : Matched S E V) :
    ∀ᶠ d in small, E.time (slope S.w) d < V.time (slope S.w) d := by
  filter_upwards [dpos,H.limit.eventually_const_lt (delay_pos S)] with d hd h
  exact sub_pos.mp ((div_pos_iff_of_pos_right (pow_pos hd 3)).mp h)

end Matched

namespace Trace
variable (X : Trace) (S : State)

/-- There is a strictly trapped sphere at t = 3δ in scaled units. -/
theorem trapped_at_three :
    ∀ᶠ d in small, X.Trapped (slope S.w) d 3 := by
  have h := slope_half S
  have hm := X.inn_limit (slope S.w) (r := fun _ => 3) (u := 3) tendsto_const_nhds
  exact ((X.out_limit (slope S.w) 3).eventually_lt_const
    (by linarith : 1 - slope S.w * 3 < 0)).and
    (hm.eventually_lt_const (by linarith : -1 - slope S.w * 3 < 0))

theorem time_pos : ∀ᶠ d in small, 0 < X.time (slope S.w) d := by
  have h := X.root_limit (slope S.w) (slope_half S)
  have ht := (X.ck.tendsto _).comp (dzero.prodMk_nhds h)
  have hl := h.add ((dzero.pow 2).mul ht)
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero,Function.comp_def] at hl
  filter_upwards [dpos,hl.eventually_const_lt (one_div_pos.mpr (slope_pos S))] with d hd hp
  unfold time clock
  convert mul_pos hd hp using 1
  ring

def Conclusion (d : ℝ) :=
  X.First (slope S.w) d (X.root (slope S.w) d) ∧
  X.Trapped (slope S.w) d 3 ∧ 0 < X.time (slope S.w) d

theorem conclusion : ∀ᶠ d in small, X.Conclusion S d :=
  (X.first_eventually _ (slope_half S)).and ((X.trapped_at_three S).and (X.time_pos S))

theorem leading :
    (fun d => X.time (slope S.w) d - 2*d/(1+S.w)) =O[small] (fun d => d^3) := by
  have hh := X.leading_order _ (slope_half S)
  simp only [leading_eq] at hh
  simpa only [mul_div_assoc',mul_comm (2:ℝ)] using hh

end Trace

/-- Observer conclusion of Theorem 1 under the stated local Taylor hypotheses. -/
theorem trapping_time_and_delay {S : State} {E V : Trace} (H : Matched S E V) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ d, 0 < d → d < ε →
      E.Conclusion S d ∧ V.Conclusion S d ∧
      E.time (slope S.w) d < V.time (slope S.w) d) ∧
    ((fun d => E.time (slope S.w) d - 2*d/(1+S.w)) =O[small] (fun d => d^3)) ∧
    ((fun d => V.time (slope S.w) d - 2*d/(1+S.w)) =O[small] (fun d => d^3)) ∧
    ((fun d => V.time (slope S.w) d - E.time (slope S.w) d - delay S.w S.a S.q*d^3)
      =o[small] (fun d => d^3)) ∧ 0 < delay S.w S.a S.q :=
  ⟨small_interval ((E.conclusion S).and ((V.conclusion S).and H.later)),
    E.leading S, V.leading S, H.expansion, delay_pos S⟩

end RAR

end

/- Module Fields -/
/-! # From unscaled field jets to first crossings and proper times
The following data encode the analytic boundary of the proof. Time is
conformal until the lapse is integrated. The variables of the remainders
are (δ,t), not (δ,t/δ). Continuous extensions away from the origin may
be chosen arbitrarily. Nothing below solves the Einstein Cauchy problem.
-/
noncomputable section
open Real Set Filter Topology Asymptotics intervalIntegral

namespace RAR

/-- A local field model at the distinguished sphere, with R_* = 1.
grad d = A'_d(0)/d. J d is the initial fourth time derivative of R.
The functions plusRem, minusRem multiply t^4. The lapse is 1 + t²·l.
The derivative of the positive remainder is used only for uniqueness. -/
structure Fields where
  grad : ℝ → ℝ
  J : ℝ → ℝ
  plusRem : ℝ × ℝ → ℝ
  minusRem : ℝ × ℝ → ℝ
  l : ℝ × ℝ → ℝ
  remDt : ℝ × ℝ → ℝ
  cg : Continuous grad
  cj : Continuous J
  cp : Continuous plusRem
  cm : Continuous minusRem
  cl : Continuous l
  cd : Continuous remDt
  diff : ∀ d t, HasDerivAt (fun v => plusRem (d,v)) (remDt (d,t)) t

namespace Fields
variable (X : Fields) (A : ℝ)

def plus (d t : ℝ) :=
  d - √(1-d^2)*A*t - d*X.grad d*t^2/2 + X.J d*t^3/6 + t^4*X.plusRem (d,t)
def minus (d t : ℝ) :=
  -d - √(1-d^2)*A*t + d*X.grad d*t^2/2 + X.J d*t^3/6 + t^4*X.minusRem (d,t)
def lapse (d t : ℝ) := 1 + t^2*X.l (d,t)
def linear (A d : ℝ) := A/(1+√(1-d^2))
def pc (z : ℝ × ℝ) := linear A z.1*z.2 - X.grad z.1*z.2^2/2 +
  X.J z.1*z.2^3/6 + z.1*z.2^4*X.plusRem (z.1,z.1*z.2)
def mc (z : ℝ × ℝ) := linear A z.1*z.2 + X.grad z.1*z.2^2/2 +
  X.J z.1*z.2^3/6 + z.1*z.2^4*X.minusRem (z.1,z.1*z.2)
def kc (z : ℝ × ℝ) := ∫ u in (0:ℝ)..z.2, u^2*X.l (z.1,z.1*u)
def pc' (z : ℝ × ℝ) := linear A z.1 - X.grad z.1*z.2 +
  X.J z.1*z.2^2/2 + 4*z.1*z.2^3*X.plusRem (z.1,z.1*z.2) +
  z.1^2*z.2^4*X.remDt (z.1,z.1*z.2)

theorem linear_cont : Continuous (linear A) := by
  unfold linear
  fun_prop (disch := intros; positivity)

theorem pc_deriv (d u : ℝ) :
    HasDerivAt (fun v => X.pc A (d,v)) (X.pc' A (d,u)) u := by
  have i := hasDerivAt_id' u
  have r : HasDerivAt (fun v => X.plusRem (d,d*v)) (X.remDt (d,d*u)*(d*1)) u :=
    (X.diff d (d*u)).comp u (i.const_mul d)
  apply ((((i.const_mul (linear A d)).fun_sub
    (((i.fun_pow 2).const_mul (X.grad d)).div_const 2)).fun_add
    (((i.fun_pow 3).const_mul (X.J d)).div_const 6)).fun_add
    (((i.fun_pow 4).const_mul d).fun_mul r)).congr_deriv
  unfold pc'
  norm_num
  ring

def trace : Trace where
  p := X.pc A
  m := X.mc A
  k := X.kc
  cp := by
    have := linear_cont A
    have := X.cp
    have := X.cg
    have := X.cj
    unfold pc
    fun_prop
  cm := by
    have := linear_cont A
    have := X.cm
    have := X.cg
    have := X.cj
    unfold mc
    fun_prop
  ck := by
    have := X.cl
    unfold kc
    fun_prop
  start := by
    filter_upwards with d
    simp [pc,mc,kc]
  regular := by
    have h : Continuous (X.pc' A) := by
      have := linear_cont A
      have := X.cp
      have := X.cd
      have := X.cg
      have := X.cj
      unfold pc'
      fun_prop
    obtain ⟨M,hM⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0:ℝ)) (b := 4))).bddAbove_image h.continuousOn
    refine ⟨M,?_⟩
    filter_upwards [dpos,dzero.eventually_lt_const zero_lt_one] with d hd hd'
    intro u hu
    exact ⟨_,X.pc_deriv A d u,hM ⟨(d,u),⟨⟨hd.le,hd'.le⟩,Ioo_subset_Icc_self hu⟩,rfl⟩⟩

theorem linear_identity {d : ℝ} (hd : d^2 ≤ 1) :
    d^2 * linear A d = A - √(1-d^2)*A := by
  unfold linear
  have h : 0 < 1+√(1-d^2) := by positivity
  field_simp
  nlinarith only [congrArg (fun y : ℝ => y*A) (sq_sqrt (sub_nonneg.mpr hd))]

theorem plus_rescale {d : ℝ} (hd : d^2 ≤ 1) (u : ℝ) :
    X.plus A d (d*u) = d * (X.trace A).out A d u := by
  change _ = d*(1-A*u+d^2 * X.pc A (d,u))
  unfold pc plus
  dsimp only
  linear_combination -d*u * (linear_identity A hd)

theorem minus_rescale {d : ℝ} (hd : d^2 ≤ 1) (u : ℝ) :
    X.minus A d (d*u) = d * (X.trace A).inn A d u := by
  change _ = d*(-1-A*u+d^2 * X.mc A (d,u))
  unfold mc minus
  dsimp only
  linear_combination -d*u * (linear_identity A hd)

/-- Exact conversion of the coordinate time by integration of the lapse. -/
theorem clock_integral (d u : ℝ) :
    (∫ t in (0:ℝ)..d*u, X.lapse d t) = (X.trace A).clock d u := by
  have int : Continuous (fun t => t^2 * X.l (d,t)) := by have := X.cl; fun_prop
  have h := smul_integral_comp_mul_left (a := 0) (b := u)
    (fun t => t^2 * X.l (d,t)) d
  simp only [smul_eq_mul,mul_zero,mul_pow, mul_assoc (d^2),integral_const_mul] at h
  unfold lapse
  rw [integral_add (continuous_const.intervalIntegrable _ _) (int.intervalIntegrable _ _),
      integral_const, ← h]
  change ((d*u-0) • (1:ℝ)) + d*(d^2 * X.kc (d,u)) = d*u+d^3*X.kc (d,u)
  simp only [smul_eq_mul]
  ring

def crossing (d : ℝ) := d*(X.trace A).root A d
def proper (d : ℝ) := ∫ t in (0:ℝ)..X.crossing A d, X.lapse d t

theorem proper_eq : X.proper A = (X.trace A).time A := by
  funext d
  exact X.clock_integral A d _

def Signs (d : ℝ) : Prop :=
  X.crossing A d ∈ Ioo (0:ℝ) (4*d) ∧ X.plus A d (X.crossing A d) = 0 ∧
  X.minus A d (X.crossing A d) < 0 ∧
  (∀ t ∈ Ico 0 (X.crossing A d), 0 < X.plus A d t) ∧
  (∀ t ∈ Ioc (X.crossing A d) (4*d), X.plus A d t < 0) ∧
  X.plus A d (3*d) < 0 ∧ X.minus A d (3*d) < 0 ∧ 0 < X.proper A d

theorem signs (S : State) : ∀ᶠ d in small, X.Signs (slope S.w) d := by
  let a := slope S.w
  filter_upwards [dpos, dzero.eventually_lt_const zero_lt_one,
    (X.trace a).conclusion S] with d hd hd' hx
  have hd2 : d^2 ≤ 1 := by nlinarith
  obtain ⟨⟨hr,ho,hi,hb,ha,_⟩,ht,hp⟩ := hx
  unfold Signs crossing
  change _ ∧ X.plus a d _ = 0 ∧ X.minus a d _ < 0 ∧ _
  refine ⟨⟨mul_pos hd hr.1,by rw [mul_comm (4:ℝ)]; exact mul_lt_mul_of_pos_left hr.2 hd⟩,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · rw [X.plus_rescale a hd2,ho,mul_zero]
  · rw [X.minus_rescale a hd2]
    exact mul_neg_of_pos_of_neg hd hi
  · intro t h
    have hmem : t/d ∈ Ico 0 ((X.trace a).root a d) :=
      ⟨div_nonneg h.1 hd.le,(div_lt_iff₀ hd).mpr (by rw [mul_comm]; exact h.2)⟩
    have hs := X.plus_rescale a hd2 (t/d)
    rw [mul_div_cancel₀ _ hd.ne'] at hs
    exact hs.symm ▸ (mul_pos hd (hb _ hmem))
  · intro t h
    have hmem : t/d ∈ Ioc ((X.trace a).root a d) 4 :=
      ⟨(lt_div_iff₀ hd).mpr (by rw [mul_comm]; exact h.1),(div_le_iff₀ hd).mpr h.2⟩
    have hs := X.plus_rescale a hd2 (t/d)
    rw [mul_div_cancel₀ _ hd.ne'] at hs
    exact hs.symm ▸ (mul_neg_of_pos_of_neg hd (ha _ hmem))
  · rw [mul_comm (3:ℝ),X.plus_rescale _ hd2]
    exact mul_neg_of_pos_of_neg hd ht.1
  · rw [mul_comm (3:ℝ),X.minus_rescale _ hd2]
    exact mul_neg_of_pos_of_neg hd ht.2
  · rw [X.proper_eq]
    exact hp

end Fields

/-- Cancellations required from the initial Einstein and matter derivatives.
These hypotheses concern jets at zero only. No delay formula is assumed. -/
structure Compatible (S : State) (E V : Fields) : Prop where
  grad : E.grad 0 = V.grad 0
  lapse : E.l (0,0) = V.l (0,0)
  radial : 4 * E.J 0 + fluid S = 4 * V.J 0 + gas S

theorem Compatible.matched {S : State} {E V : Fields} (h : Compatible S E V) :
    Matched S (E.trace (slope S.w)) (V.trace (slope S.w)) := by
  refine ⟨slope S.w/2,-E.grad 0/2,E.J 0 + fluid S/4,?_⟩
  intro u _
  change E.pc (slope S.w) (0,u) = _ ∧ V.pc (slope S.w) (0,u) = _ ∧ E.kc (0,u) = V.kc (0,u)
  have he : V.J 0 = E.J 0 + fluid S/4 - gas S/4 := by linarith [h.radial]
  simp only [Fields.pc,Fields.linear,Fields.kc,fourth,← h.grad, he, zero_pow (by decide : 2 ≠ 0),
    sub_zero,Real.sqrt_one,zero_mul,add_zero,h.lapse]
  exact ⟨by ring,by ring,True.intro⟩

/-- Main result specialized to the continuous RAR integrals.
The gap parameter tends to zero through positive values. -/
theorem rar_collapse (P : Parameters) {H : ℝ} (hh : 0 < H) (E V : Fields)
    (h : Compatible (King.state P hh) E V) :
    let S := King.state P hh
    let A := slope S.w
    (∃ ε : ℝ, 0 < ε ∧ ∀ d, 0 < d → d < ε →
      E.Signs A d ∧ V.Signs A d ∧ E.proper A d < V.proper A d) ∧
    ((fun d => E.proper A d - 2*d/(1+S.w)) =O[small] (fun d => d^3)) ∧
    ((fun d => V.proper A d - 2*d/(1+S.w)) =O[small] (fun d => d^3)) ∧
    ((fun d => V.proper A d - E.proper A d - delay S.w S.a S.q*d^3)
      =o[small] (fun d => d^3)) ∧ 0 < delay S.w S.a S.q := by
  intro S A
  rw [E.proper_eq,V.proper_eq]
  exact ⟨small_interval ((E.signs S).and ((V.signs S).and h.matched.later)),
    (E.trace A).leading S,(V.trace A).leading S,h.matched.expansion, delay_pos S⟩

end RAR

end

/- Module Geometry -/
/-! # Initial slice and null expansions, Sections 3, 4 and 6 -/
noncomputable section
open Real Set Filter Topology Asymptotics intervalIntegral

namespace RAR

def mass (ρ : ℝ → ℝ) (r : ℝ) := 4 * π * ∫ s in (0:ℝ)..r, s^2 * ρ s
def compactness (ρ : ℝ → ℝ) (r : ℝ) := 2 * mass ρ r / r
def dilate (α : ℝ) (ρ : ℝ → ℝ) (r : ℝ) := ρ (r / α)
def profile (shape : ℝ → ℝ) (s : ℝ) := (∫ y in (0:ℝ)..s, y^2 * shape y) / s

theorem mass_derivative {ρ : ℝ → ℝ} (hc : Continuous ρ) (r : ℝ) :
    HasDerivAt (mass ρ) (4 * π * (r^2 * ρ r)) r := by
  have hf : Continuous (fun x : ℝ => x^2 * ρ x) := by fun_prop
  exact (integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).const_mul _

theorem mass_dilate {α : ℝ} (hα : 0 < α) (ρ : ℝ → ℝ) (s : ℝ) :
    mass (dilate α ρ) (α*s) = α^3 * mass ρ s := by
  have h := smul_integral_comp_mul_left (a := 0) (b := s)
    (fun r => r^2 * dilate α ρ r) α
  simp only [dilate, mul_div_cancel_left₀ _ hα.ne',mul_pow,mul_zero,
    smul_eq_mul,mul_assoc (α^2),integral_const_mul] at h
  unfold mass dilate
  rw [← h]
  ring

theorem compactness_dilate {α : ℝ} (hα : 0 < α) (ρ : ℝ → ℝ) (s : ℝ) :
    compactness (dilate α ρ) (α*s) = α^2 * compactness ρ s := by
  unfold compactness
  rw [mass_dilate hα]
  by_cases hs : s = 0
  · simp [hs]
  field_simp

theorem compactness_scale {r ρ₀ d : ℝ} (hr : 0 < r)
    (hscale : 8*π*ρ₀*r^2 = 1-d^2) (f : ℝ → ℝ) (s : ℝ) :
    compactness (dilate r (fun x => ρ₀*f x)) (r*s) = (1-d^2)*profile f s := by
  rw [compactness_dilate hr,← hscale]
  unfold compactness mass profile
  simp_rw [show ∀ x : ℝ, x^2*(ρ₀*f x) = ρ₀*(x^2*f x) by intro x; ring]
  rw [integral_const_mul]
  ring

theorem compactness_max {B : ℝ → ℝ} {d : ℝ} (hd : 0 < d) (hd' : d < 1)
    (hb : B 1 = 1) (hm : ∀ s : ℝ, 0 ≤ s → s ≠ 1 → B s < 1) :
    (1-d^2)*B 1 = 1-d^2 ∧
    (∀ s : ℝ, 0 ≤ s → s ≠ 1 → (1-d^2)*B s < 1-d^2) ∧
    ∀ s : ℝ, 0 ≤ s → (1-d^2)*B s < 1 := by
  have h : 0 < 1-d^2 := by nlinarith
  have hs : ∀ s : ℝ, 0 ≤ s → s ≠ 1 → (1-d^2)*B s < 1-d^2 :=
    fun s hp he => mul_lt_of_lt_one_right h (hm s hp he)
  refine ⟨by rw [hb,mul_one],hs,?_⟩
  intro s h0
  by_cases he : s = 1
  · rw [he,hb,mul_one]; nlinarith
  · exact (hs s h0 he).trans (by nlinarith)

theorem initial_signs {r C : ℝ} (hr : 0 < r) (hc : C < 1) :
    0 < 2*√(1-C)/r ∧ -(2*√(1-C)/r) < 0 := by
  have h : 0 < 2*√(1-C)/r := by have := sub_pos.mpr hc; positivity
  exact ⟨h,neg_neg_of_pos h⟩

/-- At a positive interior stationary point of 2m/r. -/
theorem critical_density {ρ : ℝ → ℝ} (hc : Continuous ρ) {s : ℝ} (hs : 0 < s)
    (h : IsLocalMax (compactness ρ) s) :
    8*π*s^2*ρ s = compactness ρ s := by
  have hder := h.hasDerivAt_eq_zero
    (((mass_derivative hc s).const_mul 2).fun_div (hasDerivAt_id' s) hs.ne')
  have hn := (div_eq_zero_iff.mp hder).resolve_right (pow_ne_zero 2 hs.ne')
  unfold compactness
  field_simp
  linarith only [hn]

/-- The explicit local example (7), in units of R_*. -/
def patchR (d x : ℝ) := √(1-d^2)+d*sinh x

theorem patch_derivative (d x : ℝ) :
    HasDerivAt (patchR d) (d*cosh x) x :=
  ((Real.hasDerivAt_sinh x).const_mul d).const_add _

theorem patch_constraint {d : ℝ} (hd : 0 < d) (hd' : d < 1) (x : ℝ) :
    let s := patchR d x / √(1-d^2)
    (deriv (patchR d) x)^2 = 1 - (1-d^2)*(2*s-s^2) := by
  intro s
  have hp : 0 < 1-d^2 := by nlinarith
  have hs : √(1-d^2)*(s-1) = d*sinh x := by
    unfold s patchR
    rw [mul_sub,mul_div_cancel₀ _ (sqrt_pos_of_pos hp).ne',mul_one]
    ring
  have hsq := congrArg (fun z : ℝ => z^2) hs
  simp only [mul_pow,sq_sqrt hp.le] at hsq
  rw [(patch_derivative d x).deriv]
  linear_combination d^2 * (cosh_sq_sub_sinh_sq x) - hsq

/-- Substitute the Hamiltonian constraint into the radial Einstein equation. -/
theorem initial_acceleration {r m ρ p γ rxx rtt : ℝ} (hr : 0 < r)
    (hc : 1-γ^2 = 2*m/r) (hx : rxx = m/r^2 - 4*π*r*ρ)
    (he : rtt-rxx = -(1-γ^2)/r + 4*π*r*(ρ-p)) :
    rtt = -m/r^2 - 4*π*r*p := by
  rw [hx,hc] at he
  field_simp at he ⊢
  linarith only [he]

theorem acceleration_at_max {r m ρ w : ℝ} (hr : 0 < r)
    (hρ : 8*π*ρ = 1) (hm : 2*m/r = r^2) :
    m/r^2 + 4*π*r*(w*ρ) = r*slope w := by
  have hm' := (div_eq_iff hr.ne').mp hm
  unfold slope
  field_simp
  linarith only [hm',congrArg (fun z : ℝ => z*r^3*w) hρ]

def theta (R lapse L : ℝ) := 2*L/(lapse*R)
def Cnull (lapse Lp Lm : ℝ) := 1 + Lp*Lm/lapse^2

theorem trapped_sphere {R lapse Lp Lm : ℝ} (hR : 0 < R) (hl : 0 < lapse)
    (hp : Lp < 0) (hm : Lm < 0) :
    theta R lapse Lp < 0 ∧ theta R lapse Lm < 0 ∧ 1 < Cnull lapse Lp Lm := by
  refine ⟨div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hp) (mul_pos hl hR),
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hm) (mul_pos hl hR),?_⟩
  exact lt_add_of_pos_right _ (div_pos (mul_pos_of_neg_of_neg hp hm) (sq_pos_of_pos hl))

/-- A strictly trapped sphere is stable under convergence of the two null factors. -/
theorem stable_trapping {p m : ℝ → ℝ} {a b : ℝ}
    (hp : Tendsto p small (𝓝 a)) (hm : Tendsto m small (𝓝 b))
    (ha : a < 0) (hb : b < 0) :
    ∀ᶠ d in small, p d < 0 ∧ m d < 0 :=
  (hp.eventually_lt_const ha).and (hm.eventually_lt_const hb)

end RAR

end

/- Module Profile -/
/-! # Proper-time compactness, equation (20)
We solve the scaled clock equation by the IVT. There is no assumption
that coordinate time equals proper time. The Big-O result is pointwise
for each fixed scaled time σ > 0.
-/
noncomputable section
open Filter Set Topology Asymptotics
namespace RAR

/-- A compact bound for a moving sample of a continuous remainder. -/
theorem small_sample {f : ℝ × ℝ → ℝ} (hc : Continuous f) {u : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ᶠ d in small, u d ∈ Icc a b) :
    Tendsto (fun d => d^2 * f (d,u d)) small (𝓝 0) := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_Icc (a := a) (b := b))).bddAbove_image hc.norm.continuousOn
  have h : Tendsto (fun d => d^2 * C) small (𝓝 0) := by
    simpa using (dzero.pow 2).mul_const C
  refine squeeze_zero_norm' ?_ h
  filter_upwards [hu,dpos,dzero.eventually_lt_const zero_lt_one] with d hd h0 h1
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg d)]
  exact mul_le_mul_of_nonneg_left (hC ⟨(d,u d),⟨⟨h0.le,h1.le⟩,hd⟩,rfl⟩) (sq_nonneg _)

namespace Fields
variable (X : Fields) (A : ℝ)

def coordinate (σ d : ℝ) : ℝ := by
  classical
  exact if h : ∃ u ∈ Icc (0:ℝ) (σ+1), u + d^2*X.kc (d,u) = σ then h.choose else 0

theorem coordinate_spec {σ : ℝ} (hs : 0 < σ) :
    ∀ᶠ d in small, X.coordinate σ d ∈ Icc 0 (σ+1) ∧
      X.coordinate σ d + d^2 * X.kc (d,X.coordinate σ d) = σ := by
  have ck : Continuous X.kc := (X.trace 1).ck
  have ht := small_sample (u := fun _ => σ+1) (a := 0) (b := σ+1) ck
    (Eventually.of_forall fun _ => ⟨by linarith,le_rfl⟩)
  filter_upwards [ht.eventually_const_lt (by norm_num : (-1:ℝ)<0)] with d h
  let f := fun u => u + d^2*X.kc (d,u)
  have hc : Continuous f := by unfold f; fun_prop
  have h0 : f 0 = 0 := by simp [f,kc]
  have h1 : σ ≤ f (σ+1) := by unfold f; linarith
  have hex : ∃ u ∈ Icc (0:ℝ) (σ+1), f u = σ :=
    intermediate_value_Icc (by linarith : 0 ≤ σ+1) hc.continuousOn
      (show σ ∈ Icc (f 0) (f (σ+1)) from ⟨h0.trans_le hs.le,h1⟩)
  rw [coordinate,dif_pos hex]
  exact hex.choose_spec

theorem coordinate_limit {σ : ℝ} (hs : 0 < σ) :
    Tendsto (X.coordinate σ) small (𝓝 σ) := by
  have hh := (small_sample (f := X.kc) (X.trace 1).ck
    ((X.coordinate_spec hs).mono fun _ h => h.1)).const_sub σ
  rw [sub_zero] at hh
  apply hh.congr'
  filter_upwards [X.coordinate_spec hs] with d hd
  exact sub_eq_of_eq_add hd.2.symm

theorem proper_label {σ : ℝ} (hs : 0 < σ) :
    ∀ᶠ d in small, (∫ t in (0:ℝ)..d*X.coordinate σ d, X.lapse d t) = d*σ := by
  filter_upwards [X.coordinate_spec hs] with d hd
  rw [X.clock_integral 1]
  change d*X.coordinate σ d + d^3*X.kc (d,X.coordinate σ d) = d*σ
  linear_combination d * hd.2

def compact (d t : ℝ) := Cnull (X.lapse d t) (X.plus A d t) (X.minus A d t)

private theorem quotient_id (d a p m l : ℝ) (hd : d ≠ 0) (hl : 1 + d^2*l ≠ 0) :
    (Cnull (1+d^2*l) (d*(1-a+d^2*p)) (d*(-1-a+d^2*m)) - 1 - d^2*(a^2-1))/d^4 =
    ((1-a)*m + (-1-a)*p + d^2*p*m - (a^2-1)*(2*l+d^2*l^2))/(1+d^2*l)^2 := by
  unfold Cnull
  field_simp
  ring

def profileError (σ : ℝ) (z : ℝ × ℝ) :=
  let a := A*σ
  let p := X.pc A z + A*X.kc z
  let m := X.mc A z + A*X.kc z
  let l := z.2^2*X.l (z.1,z.1*z.2)
  ((1-a)*m + (-1-a)*p + z.1^2*p*m - (a^2-1)*(2*l+z.1^2*l^2))/(1+z.1^2*l)^2

theorem compactness_law {σ : ℝ} (hs : 0 < σ) :
    (fun d => X.compact A d (d*X.coordinate σ d) - 1 - d^2*((A*σ)^2-1))
      =O[small] (fun d => d^4) := by
  have cp : Continuous (X.pc A) := (X.trace A).cp
  have cm : Continuous (X.mc A) := (X.trace A).cm
  have ck : Continuous X.kc := (X.trace A).ck
  have cl := X.cl
  let F := fun z : ℝ × ℝ => 1 + z.1^2*(z.2^2*X.l (z.1,z.1*z.2))
  have cf : Continuous F := by unfold F; fun_prop
  have hf : F (0,σ) ≠ 0 := by simp [F]
  have he : ContinuousAt (X.profileError A σ) (0,σ) := by
    unfold profileError
    apply ContinuousAt.div _ (cf.continuousAt.pow 2) (pow_ne_zero _ hf)
    fun_prop
  have hz := dzero.prodMk_nhds (X.coordinate_limit hs)
  refine isBigO_of_div_tendsto_nhds ?_ (X.profileError A σ (0,σ)) ?_
  · filter_upwards [dpos] with d hd
    exact fun h => ((pow_pos hd 4).ne' h).elim
  · apply (he.tendsto.comp hz).congr'
    filter_upwards [X.coordinate_spec hs,dpos,dzero.eventually_lt_const zero_lt_one,
      ((cf.tendsto _).comp hz).eventually_ne hf] with d hu hd hd' hl
    have h2 : d^2 ≤ 1 := by nlinarith
    let u := X.coordinate σ d
    have ho : X.plus A d (d*u) =
        d*(1-A*σ+d^2*(X.pc A (d,u)+A*X.kc (d,u))) := by
      rw [X.plus_rescale A h2]
      change d*(1-A*u+d^2*X.pc A (d,u)) = _
      linear_combination -d*A * hu.2
    have hm : X.minus A d (d*u) =
        d*(-1-A*σ+d^2*(X.mc A (d,u)+A*X.kc (d,u))) := by
      rw [X.minus_rescale A h2]
      change d*(-1-A*u+d^2*X.mc A (d,u)) = _
      linear_combination -d*A * hu.2
    have hlap : X.lapse d (d*u) = F (d,u) := by simp [lapse,F,mul_pow,mul_assoc]
    change X.profileError A σ (d,u) = (X.compact A d (d*u)-1-d^2*((A*σ)^2-1))/d^4
    rw [compact,ho,hm,hlap]
    exact (quotient_id d (A*σ) (X.pc A (d,u)+A*X.kc (d,u))
      (X.mc A (d,u)+A*X.kc (d,u)) (u^2*X.l (d,d*u)) hd.ne' hl).symm

/-- For any fixed scaled proper time after the leading crossing, the
two future null factors are strictly negative for all small δ. -/
theorem after_threshold (ha : 0 < A) {σ : ℝ} (hs : 1/A < σ) :
    ∀ᶠ d in small, X.plus A d (d*X.coordinate σ d) < 0 ∧
      X.minus A d (d*X.coordinate σ d) < 0 := by
  have hσ := (one_div_pos.mpr ha).trans hs
  have h := X.coordinate_limit hσ
  have he := (div_lt_iff₀ ha).mp hs
  have hp := ((X.trace A).cp.tendsto _).comp (dzero.prodMk_nhds h)
  have hout : Tendsto (fun d => (X.trace A).out A d (X.coordinate σ d))
      small (𝓝 (1-A*σ)) := by
    simpa [Trace.out,Function.comp_def] using
      ((h.const_mul A).const_sub 1).add ((dzero.pow 2).mul hp)
  have hpair := stable_trapping hout ((X.trace A).inn_limit A h)
    (by linarith) (by linarith)
  filter_upwards [hpair,dpos,dzero.eventually_lt_const zero_lt_one] with d hpm hd hd'
  have h2 : d^2 ≤ 1 := by nlinarith
  rw [X.plus_rescale A h2,X.minus_rescale A h2]
  exact ⟨mul_neg_of_pos_of_neg hd hpm.1,mul_neg_of_pos_of_neg hd hpm.2⟩

end Fields
end RAR

end

/- Module Radius -/
/-! # Radius loss and strict trapping at positive radius, Section 6
The radius is reconstructed by integrating R_t = (L₊ + L₋)/2.
-/
noncomputable section
open Real Set Filter Topology Asymptotics intervalIntegral
namespace RAR.Fields
variable (X : Fields) (A : ℝ)

def inward (d t : ℝ) := -(X.plus A d t + X.minus A d t)/2
def loss (d t : ℝ) := ∫ v in (0:ℝ)..t, X.inward A d v
def radius (d t : ℝ) := √(1-d^2) - X.loss A d t
def rc (z : ℝ × ℝ) :=
  ∫ u in (0:ℝ)..z.2, -(X.pc A (z.1,u) + X.mc A (z.1,u))/2

theorem rc_cont : Continuous (X.rc A) := by
  have hp : Continuous (X.pc A) := (X.trace A).cp
  have hm : Continuous (X.mc A) := (X.trace A).cm
  unfold rc
  fun_prop

theorem loss_rescale {d : ℝ} (hd : d^2 ≤ 1) (u : ℝ) :
    X.loss A d (d*u) = d^2*A*u^2/2 + d^4*X.rc A (d,u) := by
  have hg := smul_integral_comp_mul_left (a := 0) (b := u) (X.inward A d) d
  simp only [smul_eq_mul,mul_zero] at hg
  have he : (fun v => X.inward A d (d*v)) =
      (fun v => d*A*v + d^3 * (-(X.pc A (d,v) + X.mc A (d,v))/2)) := by
    funext v
    rw [inward,X.plus_rescale A hd,X.minus_rescale A hd]
    change -(d*(1-A*v+d^2*X.pc A (d,v))+d*(-1-A*v+d^2*X.mc A (d,v)))/2 = _
    ring
  have ci : Continuous (fun v : ℝ => d*A*v) := by fun_prop
  have cj : Continuous (fun v => d^3 * (-(X.pc A (d,v) + X.mc A (d,v))/2)) := by
    have hp : Continuous (X.pc A) := (X.trace A).cp
    have hm : Continuous (X.mc A) := (X.trace A).cm
    fun_prop
  have hlin : (∫ v in (0:ℝ)..u, d*A*v) = d*A*u^2/2 := by
    have hder : ∀ v : ℝ, HasDerivAt (fun x => d*A*x^2/2) (d*A*v) v := by
      intro v
      apply ((((hasDerivAt_id' v).fun_pow 2).const_mul (d*A)).div_const 2).congr_deriv
      norm_num
      ring
    rw [integral_eq_sub_of_hasDerivAt (fun v _ => hder v) (ci.intervalIntegrable _ _)]
    ring
  rw [loss,← hg,he,integral_add (ci.intervalIntegrable _ _) (cj.intervalIntegrable _ _),
    hlin,integral_const_mul]
  change d * (d*A*u^2/2 + d^3*X.rc A (d,u)) = _
  ring

private theorem loss_quotient {a d u p r : ℝ} (ha : 0 < a) (hd : 0 < d)
    (he : 1-a*u+d^2*p = 0) :
    (d^2*a*u^2/2 + d^4*r - d^2/(2*a))/d^4 = r + p*(a*u+1)/(2*a) := by
  field_simp
  linear_combination -(a*u+1) * he

theorem radius_loss (S : State) :
    let a := slope S.w
    (fun d => X.loss a d (X.crossing a d) - d^2/(1+S.w)) =O[small] (fun d => d^4) := by
  intro a
  have h := (X.trace a).root_limit a (slope_half S)
  have hz := dzero.prodMk_nhds h
  have hp := ((X.trace a).cp.tendsto _).comp hz
  have hc := ((X.rc_cont a).tendsto _).comp hz
  have hl := hc.add ((hp.mul ((h.const_mul a).add_const 1)).div_const (2*a))
  refine isBigO_of_div_tendsto_nhds ?_ (X.rc a (0,1/a) + (X.trace a).p (0,1/a)*(a*(1/a)+1)/(2*a)) ?_
  · filter_upwards [dpos] with d hd
    exact fun h0 => ((pow_pos hd 4).ne' h0).elim
  · apply hl.congr'
    filter_upwards [dpos,dzero.eventually_lt_const zero_lt_one,
      (X.trace a).root_spec a (slope_half S)] with d hd hd' hs
    simp only [Pi.div_apply]
    rw [crossing, X.loss_rescale a (by nlinarith : d^2 ≤ 1),
      show 1+S.w = 2*a by unfold a slope; ring]
    exact (loss_quotient (slope_pos S) hd hs.2).symm

theorem radius_limit {u : ℝ → ℝ} {v : ℝ} (h : Tendsto u small (𝓝 v)) :
    Tendsto (fun d => X.radius A d (d*u d)) small (𝓝 1) := by
  have hc := ((X.rc_cont A).tendsto _).comp (dzero.prodMk_nhds h)
  have hl := ((dzero.pow 2).const_sub 1).sqrt.sub
    (((((dzero.pow 2).mul_const A).mul (h.pow 2)).div_const 2).add ((dzero.pow 4).mul hc))
  simp only [zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0), sub_zero,
    sqrt_one,zero_mul,zero_div,add_zero] at hl
  apply hl.congr'
  filter_upwards [dpos,dzero.eventually_lt_const zero_lt_one] with d hd hd'
  rw [radius,X.loss_rescale A (by nlinarith : d^2 ≤ 1)]
  rfl

theorem lapse_limit {u : ℝ → ℝ} {v : ℝ} (h : Tendsto u small (𝓝 v)) :
    Tendsto (fun d => X.lapse d (d*u d)) small (𝓝 1) := by
  have ht := dzero.mul h
  have hl := X.cl.tendsto _ |>.comp (dzero.prodMk_nhds ht)
  simpa [lapse,Function.comp_def] using (((ht.pow 2).mul hl).const_add 1)

theorem positive_crossing (S : State) :
    let a := slope S.w
    ∀ᶠ d in small, 0 < X.radius a d (X.crossing a d) ∧
      0 < X.lapse d (X.crossing a d) ∧ X.compact a d (X.crossing a d) = 1 := by
  intro a
  have h := (X.trace a).root_limit a (slope_half S)
  filter_upwards [(X.radius_limit a h).eventually_const_lt zero_lt_one,
    (X.lapse_limit h).eventually_const_lt zero_lt_one, X.signs S] with d hr hl hs
  exact ⟨hr,hl,by simp [compact,Cnull,a,hs.2.1]⟩

theorem future_trapped (S : State) :
    let a := slope S.w
    ∀ᶠ d in small, 0 < X.radius a d (3*d) ∧ 0 < X.lapse d (3*d) ∧
      theta (X.radius a d (3*d)) (X.lapse d (3*d)) (X.plus a d (3*d)) < 0 ∧
      theta (X.radius a d (3*d)) (X.lapse d (3*d)) (X.minus a d (3*d)) < 0 ∧
      1 < X.compact a d (3*d) := by
  intro a
  have h : Tendsto (fun _ : ℝ => (3:ℝ)) small (𝓝 3) := tendsto_const_nhds
  filter_upwards [(X.radius_limit a h).eventually_const_lt zero_lt_one,
    (X.lapse_limit h).eventually_const_lt zero_lt_one, X.signs S] with d hr hl hs
  rw [mul_comm d] at hr hl
  exact ⟨hr,hl,trapped_sphere hr hl hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1⟩

end RAR.Fields

end

/- Module Kinetic -/
/-! # The collisionless pressure calculation in the homogeneous limit
Write s = t²/2. Differentiating at s = 0 gives the second time jet.
Use b₁⁻², b₂⁻² and the inverse volume as the three metric factors. The
direction cosine is integrated from 0 to 1 by the reflection symmetry.
K absorbs the full solid angle. The cutoff stays in the initial momentum.
-/
noncomputable section
open Real Set Filter Topology Asymptotics intervalIntegral
namespace RAR.Homogeneous
open King

/-- Smooth positive extensions in the squared-time variable s. -/
structure Factor where
  f : ℝ → ℝ
  df : ℝ → ℝ
  c : Continuous f
  cd : Continuous df
  d : ∀ s, HasDerivAt f (df s) s
  pos : ∀ s, 0 < f s
  start : f 0 = 1

structure Background (w : ℝ) where
  X : Factor
  Y : Factor
  Z : Factor
  dx : X.df 0 = -2*h₁ w
  dy : Y.df 0 = -2*h₂ w
  dz : Z.df 0 = -hsum w

def cos2 (m : ℝ) := min 1 (m^2)
def v2 (u : ℝ) := 3 * speed u

variable {w : ℝ} (B : Background w)

/-- (E_b/E_1)² and its derivative with respect to s. -/
def sqE (s u m : ℝ) :=
  1 - v2 u + v2 u * (cos2 m * B.X.f s + (1-cos2 m) * B.Y.f s)
def e (s u m : ℝ) := √(sqE B s u m)
def de (s u m : ℝ) :=
  v2 u * (cos2 m * B.X.df s + (1-cos2 m) * B.Y.df s) / (2*e B s u m)

theorem sqE_pos (s u m : ℝ) : 0 < sqE B s u m := by
  have hc : 0 ≤ cos2 m := le_min zero_le_one (sq_nonneg _)
  have hc' : 0 ≤ 1 - cos2 m := sub_nonneg.mpr (min_le_left _ _)
  have hv : 0 ≤ v2 u := by unfold v2 speed; positivity
  have hv' : 0 < 1-v2 u := by unfold v2; linarith [speed_lt u]
  have := B.X.pos s
  have := B.Y.pos s
  exact add_pos_of_pos_of_nonneg hv' (by positivity)

theorem e_pos (s u m : ℝ) : 0 < e B s u m := sqrt_pos_of_pos (sqE_pos B s u m)

theorem de_spec (s u m : ℝ) :
    HasDerivAt (fun t => e B t u m) (de B s u m) s :=
  (((((B.X.d s).const_mul (cos2 m)).fun_add ((B.Y.d s).const_mul (1-cos2 m))).const_mul
      (v2 u)).const_add (1-v2 u)).sqrt (sqE_pos B s u m).ne'

/-- Integrand relative to the initial energy weight. (a,b) = (1,0) gives
energy density, (0,1) gives radial pressure. -/
def kernel (a b s u m : ℝ) :=
  B.Z.f s * (a * e B s u m + b * (B.X.f s * (v2 u*cos2 m) / e B s u m))
def dk (a b s u m : ℝ) :=
  B.Z.df s * (a * e B s u m + b * (B.X.f s * (v2 u*cos2 m) / e B s u m)) +
    B.Z.f s * (a * de B s u m + b *
      ((B.X.df s * (v2 u*cos2 m) * e B s u m -
        B.X.f s * (v2 u*cos2 m) * de B s u m) / e B s u m ^ 2))

theorem dk_spec (a b s u m : ℝ) :
    HasDerivAt (fun t => kernel B a b t u m) (dk B a b s u m) s :=
  (B.Z.d s).fun_mul (((de_spec B s u m).const_mul a).fun_add
    ((((B.X.d s).mul_const (v2 u*cos2 m)).fun_div (de_spec B s u m)
      (e_pos B s u m).ne').const_mul b))

theorem e_cont : Continuous (fun z : (ℝ × ℝ) × ℝ => e B z.1.1 z.1.2 z.2) := by
  have := B.X.c
  have := B.Y.c
  have := speed_cont
  unfold e sqE cos2 v2
  fun_prop

theorem k_cont (a b : ℝ) :
    Continuous (fun z : (ℝ × ℝ) × ℝ => kernel B a b z.1.1 z.1.2 z.2) := by
  have := B.X.c
  have := B.Z.c
  have := speed_cont
  have he := e_cont B
  unfold kernel cos2 v2
  fun_prop (disch := intros; exact (e_pos B _ _ _).ne')

theorem dk_cont (a b : ℝ) :
    Continuous (fun z : (ℝ × ℝ) × ℝ => dk B a b z.1.1 z.1.2 z.2) := by
  have := B.X.c
  have := B.Z.c
  have := B.X.cd
  have := B.Y.cd
  have := B.Z.cd
  have := speed_cont
  have he := e_cont B
  unfold dk de cos2 v2
  fun_prop (disch := intro x; have := e_pos B x.1.1 x.1.2 x.2; positivity)

def angular (F : ℝ → ℝ → ℝ → ℝ) (s u : ℝ) := ∫ m in (0:ℝ)..1, F s u m

theorem ac {F : ℝ → ℝ → ℝ → ℝ}
    (hc : Continuous (fun z : (ℝ × ℝ) × ℝ => F z.1.1 z.1.2 z.2)) :
    Continuous (Function.uncurry (angular F)) := by
  exact continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z : ℝ × ℝ => F z.1 z.2) (μ := MeasureTheory.volume) hc 0 1

theorem partial_c {F : ℝ → ℝ → ℝ → ℝ}
    (hc : Continuous (fun z : (ℝ × ℝ) × ℝ => F z.1.1 z.1.2 z.2)) (u : ℝ) :
    Continuous (Function.uncurry (fun s m => F s u m)) :=
  hc.comp (show Continuous (fun z : ℝ × ℝ => ((z.1,u),z.2)) by fun_prop)

def moment (P : Parameters) (H a b s : ℝ) :=
  ∫ u in (0:ℝ)..edge H, W P H u * angular (kernel B a b) s u

theorem moment_d (P : Parameters) (H a b s : ℝ) :
    HasDerivAt (moment B P H a b)
      (∫ u in (0:ℝ)..edge H, W P H u * angular (dk B a b) s u) s := by
  have hc := (continuous_section (W_cont P) H).comp
    (continuous_snd : Continuous (fun z : ℝ × ℝ => z.2))
  apply fixedEndpoint (F := fun t u => W P H u * angular (kernel B a b) t u)
    (G := fun t u => W P H u * angular (dk B a b) t u)
    (hc.mul (ac (k_cont B a b))) (hc.mul (ac (dk_cont B a b)))
  intro t u
  exact (fixedEndpoint (partial_c (k_cont B a b) u) (partial_c (dk_cont B a b) u)
    (fun x m => dk_spec B a b x u m) t 1).const_mul _

theorem average (F : ℝ → ℝ) (A C D : ℝ)
    (h : ∀ m ∈ Icc (0:ℝ) 1, F m = A + C*m^2 + D*m^4) :
    (∫ m in (0:ℝ)..1, F m) = A+C/3+D/5 := by
  have hc : Continuous (fun m => A + C*m^2 + D*m^4) := by fun_prop
  have he : EqOn F (fun m => A + C*m^2 + D*m^4) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun m hm => h m hm
  have hd : ∀ m : ℝ, HasDerivAt (fun z => A*z + C*z^3/3 + D*z^5/5)
      (A + C*m^2 + D*m^4) m := by
    intro m
    have i := hasDerivAt_id' m
    apply (((i.const_mul A).fun_add (((i.fun_pow 3).const_mul C).div_const 3)).fun_add
      (((i.fun_pow 5).const_mul D).div_const 5)).congr_deriv
    norm_num
    ring
  rw [integral_congr he, integral_eq_sub_of_hasDerivAt (fun m _ => hd m)
    (hc.intervalIntegrable _ _)]
  ring

theorem e_one (u m : ℝ) : e B 0 u m = 1 := by
  unfold e sqE
  rw [B.X.start,B.Y.start]
  convert Real.sqrt_one using 2
  ring

theorem angle0 (a b u : ℝ) :
    angular (kernel B a b) 0 u = a + b*speed u := by
  have h := average (kernel B a b 0 u) a (b*v2 u) 0 (by
    intro m hm
    have h2 : m^2 ≤ 1 := by nlinarith [hm.1,hm.2]
    unfold kernel cos2
    rw [B.X.start,B.Z.start,e_one,min_eq_right h2]
    ring)
  unfold angular
  rw [h,v2]
  ring

def c0 (w a : ℝ) := -hsum w*a
def c1 (w a b : ℝ) := -hsum w*a - (hsum w + 2*h₁ w)*b
def c2 (w b : ℝ) := (3*h₁ w+2*h₂ w)*b

theorem angle_d (a b u : ℝ) :
    angular (dk B a b) 0 u = c0 w a + c1 w a b*speed u + c2 w b*fourthWeight u := by
  have h := average (dk B a b 0 u) (-hsum w*a-a*v2 u*h₂ w)
    (-a*v2 u*(h₁ w-h₂ w) - b*(hsum w+2*h₁ w)*v2 u + b*v2 u^2*h₂ w)
    (b*v2 u^2*(h₁ w-h₂ w)) (by
      intro m hm
      have h2 : m^2 ≤ 1 := by nlinarith [hm.1,hm.2]
      simp only [dk,de,B.X.start,B.Z.start,e_one,B.dx,B.dy,B.dz,cos2,min_eq_right h2]
      ring)
  unfold angular
  rw [h]
  unfold c0 c1 c2 hsum v2 fourthWeight
  ring

end RAR.Homogeneous

end

/- Module Response -/
/-! # From the homogeneous pressure integrals to the fourth-order field jump
The common geometric term in the differentiated radial Einstein equation
and the homogeneous fluid conservation law are explicit input hypotheses.
-/
noncomputable section
open Real Set Filter Topology Asymptotics intervalIntegral
namespace RAR.Homogeneous
open King

variable (P : Parameters) {H : ℝ} (hh : 0 < H)

include hh in
/-- Evaluation of a linear combination of the three radial moments. -/
theorem integrate_three (a b c : ℝ) :
    (∫ u in (0:ℝ)..edge H, W P H u * (a + b*speed u + c*fourthWeight u)) =
    density P H * (a + b*ratio P H + c*moment4 P H) := by
  have cw := continuous_section (W_cont P) H
  have h0 := continuous_const (y := a) |>.mul cw
  have h1 := continuous_const (y := b) |>.mul (cw.mul speed_cont)
  have h2 := continuous_const (y := c) |>.mul (cw.mul fourth_cont)
  have he : (fun u => W P H u * (a + b*speed u + c*fourthWeight u)) =
      (fun u => a*W P H u + b*(W P H u*speed u) + c*(W P H u*fourthWeight u)) := by
    funext u
    ring
  rw [he,integral_add ((h0.add h1).intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    integral_add (h0.intervalIntegrable _ _) (h1.intervalIntegrable _ _),
    integral_const_mul,integral_const_mul,integral_const_mul]
  have hn := (density_pos P hh).ne'
  unfold ratio pressure moment4 mean density
  unfold density at hn
  field_simp

variable (B : Background (ratio P H))

include hh in
theorem at_rest (a b : ℝ) :
    moment B P H a b 0 = density P H * (a + b*ratio P H) := by
  unfold moment
  simpa only [angle0,zero_mul,add_zero] using integrate_three P hh a b 0

include hh in
theorem derivative (a b : ℝ) :
    deriv (moment B P H a b) 0 =
      let w := ratio P H
      density P H * (c0 w a + c1 w a b*w + c2 w b*moment4 P H) := by
  rw [(moment_d B P H a b 0).deriv]
  simp only [angle_d]
  exact integrate_three P hh _ _ _

def energyJet (P : Parameters) (H : ℝ) :=
  -(density P H + pressure P H)*hsum (ratio P H)

include hh in
theorem energy_response : deriv (moment B P H 1 0) 0 = energyJet P H := by
  rw [derivative P hh]
  unfold energyJet c0 c1 c2
  have hr : density P H * ratio P H = pressure P H :=
    mul_div_cancel₀ _ (density_pos P hh).ne'
  rw [← hr]
  ring

theorem kinetic_response :
    deriv (moment B P H 0 1) 0 = density P H * gas (state P hh) / 2 := by
  rw [derivative P hh]
  simp only [gas,state,c0,c1,c2]
  ring

/-- A barotropic trajectory, parametrized by s = t²/2. Only the initial
enthalpy, differentiability, and the density conservation jet are used. -/
structure FluidPath (P : Parameters) (H : ℝ) where
  h : ℝ → ℝ
  start : h 0 = H
  diff : DifferentiableAt ℝ h 0
  conservation : deriv (density P ∘ h) 0 = energyJet P H

theorem fluid_response (L : FluidPath P H) :
    deriv (pressure P ∘ L.h) 0 = density P H * fluid (state P hh) / 2 := by
  have hd : HasDerivAt L.h (deriv L.h 0) 0 := L.diff.hasDerivAt
  have h0 : 0 < L.h 0 := L.start.symm ▸ hh
  have hp := ((pressure_d P h0).differentiableAt.hasDerivAt.comp 0 hd).deriv
  have hr := ((density_d P h0).differentiableAt.hasDerivAt.comp 0 hd).deriv
  rw [L.start] at hp hr
  rw [L.conservation] at hr
  have hjet : deriv (pressure P ∘ L.h) 0 = sound P H * energyJet P H := by
    rw [hp,hr,sound]
    have := (density_deriv_pos P hh).ne'
    field_simp
  rw [hjet]
  simp only [energyJet,fluid,state]
  have he : density P H * ratio P H = pressure P H :=
    mul_div_cancel₀ _ (density_pos P hh).ne'
  rw [← he]
  ring

/-- Differentiated radial Einstein equation at the reference state.
Common geometric contributions are denoted by G. Here 1/(2ρ) = 4π in
the dimensionless normalization. The pressure derivatives are actual
derivatives of the two matter paths. -/
structure FieldEquations (L : FluidPath P H) (E V : Fields) : Prop where
  grad : E.grad 0 = V.grad 0
  lapse : E.l (0,0) = V.l (0,0)
  radial : ∃ G : ℝ,
    E.J 0 = G + (deriv (density P ∘ L.h) 0 - deriv (pressure P ∘ L.h) 0)/(2*density P H) ∧
    V.J 0 = G + (deriv (moment B P H 1 0) 0 - deriv (moment B P H 0 1) 0)/(2*density P H)

theorem compatibility {L : FluidPath P H} {E V : Fields}
    (eqs : FieldEquations P B L E V) : Compatible (state P hh) E V := by
  obtain ⟨G,he,hv⟩ := eqs.radial
  rw [L.conservation,fluid_response P hh] at he
  rw [energy_response P hh,kinetic_response P hh] at hv
  refine ⟨eqs.grad,eqs.lapse,?_⟩
  rw [he,hv]
  have := (density_pos P hh).ne'
  field_simp
  ring

end RAR.Homogeneous

end

/- Module Local -/
/-! # Some estimates used in the proof of Lemma 3
These estimates do not amount to local existence for either coupled PDE.
-/
noncomputable section
open Real Set Filter Topology intervalIntegral

namespace RAR.Local

theorem addition_speed {v c : ℝ} (hv : |v| < 1) (hc : |c| < 1) :
    0 < 1+v*c ∧ |(v+c)/(1+v*c)| < 1 := by
  have hm : |v*c| < 1 := by
    rw [abs_mul]
    exact (mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) hv hc.le)
  have hp : 0 < 1+v*c := by linarith [(abs_lt.mp hm).1]
  refine ⟨hp,?_⟩
  rw [abs_div,abs_of_pos hp,div_lt_iff₀ hp,one_mul]
  have hv' : 0 < 1-v^2 := sub_pos.mpr (by simpa using
    (sq_lt_sq.mpr (show |v| < |(1:ℝ)| by simpa)))
  have hc' : 0 < 1-c^2 := sub_pos.mpr (by simpa using
    (sq_lt_sq.mpr (show |c| < |(1:ℝ)| by simpa)))
  have h : (v+c)^2 < (1+v*c)^2 := by linarith only [mul_pos hv' hc']
  simpa only [abs_of_pos hp] using sq_lt_sq.mp h

theorem euler_speeds (S : State) {v : ℝ} (hv : |v| < 1) :
    let c := √S.a
    (0 < 1+v*c ∧ |(v+c)/(1+v*c)| < 1) ∧ (0 < 1-v*c ∧ |(v-c)/(1-v*c)| < 1) := by
  have hc : |√S.a| < 1 := by
    rw [abs_of_nonneg (sqrt_nonneg _)]
    simpa only [Real.sqrt_one] using (Real.sqrt_lt_sqrt (S.hw.trans S.hwa).le (show S.a < 1 by linarith [S.ha]))
  exact ⟨addition_speed hv hc,by
    simpa only [mul_neg,← sub_eq_add_neg] using
      addition_speed hv (show |-√S.a| < 1 by rw [abs_neg]; exact hc)⟩

theorem kinetic_speed (z : ℝ) {L R : ℝ} (hL : 0 ≤ L) (hr : 0 < R) :
    |z / √(1+z^2+L/R^2)| < 1 := by
  have h : 0 ≤ L/R^2 := by positivity
  have hp : 0 < 1+z^2+L/R^2 := by positivity
  rw [abs_div,abs_of_nonneg (sqrt_nonneg _),div_lt_iff₀ (sqrt_pos_of_pos hp),one_mul]
  exact (Real.lt_sqrt (abs_nonneg _)).mpr (by rw [sq_abs]; linarith)

/-- The set where two cutoff indicators disagree. -/
def mismatch (Y Z : ℝ → ℝ) (x : ℝ) : Prop :=
  (Y x < 1 ∧ 1 ≤ Z x) ∨ (Z x < 1 ∧ 1 ≤ Y x)

theorem boundary_band {Y Z : ℝ → ℝ} {x ε : ℝ}
    (he : |Y x-Z x| ≤ ε) (h : mismatch Y Z x) : |Y x - 1| ≤ ε := by
  obtain ⟨hl,hu⟩ := abs_le.mp he
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> apply abs_le.mpr <;> constructor <;> linarith

/-- At fixed radial momentum the disagreement set lies in an interval
of diameter at most 2ε/c, where c lower-bounds the L derivative. -/
theorem cutoff_width {Y Z : ℝ → ℝ} {b ε c : ℝ} (hc : 0 < c)
    (hy : ContinuousOn Y (Icc 0 b)) (hd : DifferentiableOn ℝ Y (Ioo 0 b))
    (ht : ∀ x ∈ Ioo 0 b, c ≤ deriv Y x)
    (he : ∀ x ∈ Icc 0 b, |Y x-Z x| ≤ ε)
    {x y : ℝ} (hx : x ∈ Icc 0 b) (hy' : y ∈ Icc 0 b)
    (mx : mismatch Y Z x) (my : mismatch Y Z y) : |x-y| ≤ 2*ε/c := by
  have lo := (convex_Icc 0 b).mul_sub_le_image_sub_of_le_deriv hy
    (by rw [interior_Icc]; exact hd) (C := c) (by rw [interior_Icc]; exact ht)
  obtain ⟨xl,xu⟩ := abs_le.mp (boundary_band (he _ hx) mx)
  obtain ⟨yl,yu⟩ := abs_le.mp (boundary_band (he _ hy') my)
  rw [le_div_iff₀ hc]
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [lo x hx y hy' h]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [lo y hy' x hx h]

/-- Short-time contraction from the integral estimate in Section 5.
For the sup metric, 'cover' is the defining bound for successive iterates.
The derivation of the transport estimate is a separate PDE obligation. -/
theorem iterate_converges {X : Type*} [MetricSpace X] [CompleteSpace X]
    (u : ℕ → X) (e : ℕ → ℝ → ℝ) {C T M : ℝ} (hc : 0 ≤ C) (ht : 0 < T)
    (hm : 0 ≤ M) (short : C*T < 1)
    (cont : ∀ n, Continuous (e n)) (initial : ∀ t ∈ Icc 0 T, e 0 t ≤ M)
    (step : ∀ n, ∀ t ∈ Icc 0 T, e (n+1) t ≤ C * ∫ s in (0:ℝ)..t, e n s)
    (cover : ∀ n r, (∀ t ∈ Icc 0 T, e n t ≤ r) → dist (u n) (u (n+1)) ≤ r) :
    ∃ limit : X, Tendsto u atTop (𝓝 limit) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_le_geometric (C*T) M short
  intro n
  apply cover
  induction n with
  | zero => simpa using initial
  | succ n ih =>
    intro t h
    let B := M*(C*T)^n
    have hb : 0 ≤ B := by unfold B; positivity
    have hi := integral_mono_on (μ := MeasureTheory.volume) (g := fun _ => B) h.1
      ((cont n).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      (fun x hx => ih x ⟨hx.1,hx.2.trans h.2⟩)
    rw [integral_const,smul_eq_mul,sub_zero] at hi
    apply (step n t h).trans
    apply (mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_right h.2 hb)) hc).trans
    unfold B
    rw [pow_succ]
    exact le_of_eq (by ring)

end RAR.Local

end

/- Module Earliest -/
/-! # Compact-annulus minimization in Proposition 4
The clock at x = 0 labels all slices. We take the spatial expansion of
the arrival times as data. No minimizer, displacement or minimized
delay is specified in that data. All coordinates are dimensionless.
-/
noncomputable section
open Real Set Filter Topology Asymptotics
namespace RAR

theorem cosh_bound (y : ℝ) : y^2/2 ≤ cosh y - 1 := by
  have hh : (y/2)^2 ≤ sinh (y/2)^2 := by
    rcases le_total 0 (y/2) with h | h
    · exact pow_le_pow_left₀ h (Real.self_le_sinh_iff.mpr h) 2
    · have h' := pow_le_pow_left₀ (neg_nonneg.mpr h)
        (Real.self_le_sinh_iff.mpr (neg_nonneg.mpr h)) 2
      simpa only [sinh_neg,neg_sq] using h'
  have hc := cosh_two_mul (y/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hc
  linarith only [hc,hh,sinh_sq (y/2)]

/-- Root-time profile on an annulus. The variation bound follows from a
uniform O(δ²) bound on the derivative of the error in the cosh profile. -/
structure Arrival (S : State) (X : Fields) (r : ℝ) where
  T : ℝ → ℝ → ℝ
  beta : ℝ
  M : ℝ
  hr : 0 < r
  hb : 0 < beta
  hm : 0 ≤ M
  cont : ∀ d, ContinuousOn (T d) (Icc (-r) r)
  centre : ∀ᶠ d in small, T d 0 = X.proper (slope S.w) d
  variation : ∀ᶠ d in small, ∀ x ∈ Icc (-r) r,
    |T d x - T d 0 - (d / slope S.w) * (cosh (beta*x) - 1)| ≤ M*d^2*|x|

namespace Arrival
variable {S : State} {X : Fields} {r : ℝ} (F : Arrival S X r)

include F in
theorem zero_mem : (0 : ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr F.hr.le,F.hr.le⟩

theorem minimum (d : ℝ) : ∃ x ∈ Icc (-r) r, IsMinOn (F.T d) (Icc (-r) r) x :=
  isCompact_Icc.exists_isMinOn ⟨0,F.zero_mem⟩ (F.cont d)

def atMin (d : ℝ) := (F.minimum d).choose
def earliest (d : ℝ) := F.T d (F.atMin d)

theorem mem (d : ℝ) : F.atMin d ∈ Icc (-r) r := (F.minimum d).choose_spec.1
theorem lower (d x : ℝ) (hx : x ∈ Icc (-r) r) : F.earliest d ≤ F.T d x :=
  (F.minimum d).choose_spec.2 hx

def curvature := F.beta^2/(2*slope S.w)
theorem curv_pos : 0 < F.curvature := by
  have := F.hb
  have := slope_pos S
  unfold curvature
  positivity

theorem estimates : ∀ᶠ d in small, ∀ x ∈ Icc (-r) r, F.T d x ≤ F.T d 0 →
    |x| ≤ (F.M/F.curvature)*d ∧
    |F.T d x - F.T d 0| ≤ F.M*(F.M/F.curvature)*d^3 := by
  have hc := F.curv_pos
  filter_upwards [dpos,F.variation] with d hd hvar
  intro x hx hmin
  have low : F.curvature*d*|x|^2 ≤ d / slope S.w * (cosh (F.beta*x) - 1) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (cosh_bound (F.beta*x))
      (div_pos hd (slope_pos S)).le)
    rw [sq_abs]
    unfold curvature
    exact le_of_eq (by ring)
  have he := (abs_le.mp (hvar x hx)).1
  have hu : F.curvature*d*|x|^2 ≤ F.M*d^2*|x| := by linarith only [low,he,hmin]
  have hx' : |x| ≤ F.M/F.curvature*d := by
    rcases eq_or_ne x 0 with e | e
    · rw [e,abs_zero]
      exact mul_nonneg (div_nonneg F.hm hc.le) hd.le
    · apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hc hd) (abs_pos.mpr e))

      convert hu using 1 <;> field_simp
  refine ⟨hx',?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hmin)]
  have hn := mul_nonneg (mul_pos hc hd).le (sq_nonneg |x|)
  have hh := mul_le_mul_of_nonneg_left hx' (mul_nonneg F.hm (sq_nonneg d))
  linarith only [low,he,hn,hh]

theorem displacement : F.atMin =O[small] (fun d => d) := by
  apply IsBigO.of_bound (F.M/F.curvature)
  filter_upwards [F.estimates,dpos] with d he hd
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hd.le]
  exact (he _ (F.mem d) (F.lower d 0 F.zero_mem)).1

theorem interior : ∀ᶠ d in small, F.atMin d ∈ Ioo (-r) r :=
  (F.displacement.trans_tendsto dzero).eventually
    (Ioo_mem_nhds (neg_neg_of_pos F.hr) F.hr)

theorem leading :
    (fun d => F.earliest d - 2*d/(1+S.w)) =O[small] (fun d => d^3) := by
  have hb : (fun d => F.earliest d - X.proper (slope S.w) d) =O[small] (fun d => d^3) := by
    apply IsBigO.of_bound (F.M*(F.M/F.curvature))
    filter_upwards [F.estimates,F.centre,dpos] with d he h0 hd
    rw [← h0, Real.norm_eq_abs, Real.norm_of_nonneg (pow_pos hd 3).le]
    exact (he _ (F.mem d) (F.lower d 0 F.zero_mem)).2
  rw [X.proper_eq] at hb
  exact (hb.add ((X.trace (slope S.w)).leading S)).congr'
    (by filter_upwards with d; ring) (EventuallyEq.rfl)

variable {E V : Fields} (U : Arrival S E r) (W : Arrival S V r)

/-- Spatial variation of the *difference*, on every O(δ) neighbourhood.
The unknown leading coefficient is not part of this condition. -/
def UniformGap : Prop :=
  ∀ x : ℝ → ℝ, x =O[small] (fun d => d) →
    Tendsto (fun d => ((W.T d (x d) - U.T d (x d)) - (W.T d 0 - U.T d 0))/d^3)
      small (𝓝 0)

theorem sample_limit (h : Compatible S E V) (hu : UniformGap U W)
    (x : ℝ → ℝ) (hx : x =O[small] (fun d => d)) :
    Tendsto (fun d => (W.T d (x d)-U.T d (x d))/d^3) small (𝓝 (delay S.w S.a S.q)) := by
  have ha := (hu x hx).add h.matched.limit
  rw [zero_add] at ha
  apply ha.congr'
  filter_upwards [U.centre,W.centre] with d he hv
  rw [he,hv,E.proper_eq,V.proper_eq]
  ring

theorem min_limit (h : Compatible S E V) (hu : UniformGap U W) :
    Tendsto (fun d => (W.earliest d-U.earliest d)/d^3) small (𝓝 (delay S.w S.a S.q)) := by
  apply (U.sample_limit W h hu _ W.displacement).squeeze'
    (U.sample_limit W h hu _ U.displacement)
  · filter_upwards [dpos] with d hd
    exact div_le_div_of_nonneg_right (sub_le_sub_left (U.lower _ _ (W.mem d)) _)
      (pow_pos hd 3).le
  · filter_upwards [dpos] with d hd
    exact div_le_div_of_nonneg_right (sub_le_sub_right (W.lower _ _ (U.mem d)) _)
      (pow_pos hd 3).le

/-- Conditional version of Proposition 4. Localization to this annulus
and the spatial profile and comparison estimates remain inputs. -/
theorem earliest_delay (h : Compatible S E V) (hu : UniformGap U W) :
    (U.atMin =O[small] (fun d => d)) ∧ (W.atMin =O[small] (fun d => d)) ∧
    (∀ᶠ d in small, U.atMin d ∈ Ioo (-r) r ∧ W.atMin d ∈ Ioo (-r) r ∧
      U.earliest d < W.earliest d) ∧
    ((fun d => U.earliest d - 2*d/(1+S.w)) =O[small] (fun d => d^3)) ∧
    ((fun d => W.earliest d - 2*d/(1+S.w)) =O[small] (fun d => d^3)) ∧
    ((fun d => W.earliest d - U.earliest d - delay S.w S.a S.q*d^3)
      =o[small] (fun d => d^3)) := by
  have hl := U.min_limit W h hu
  refine ⟨U.displacement,W.displacement,?_,U.leading,W.leading,?_⟩
  · filter_upwards [dpos,U.interior,W.interior,hl.eventually_const_lt (delay_pos S)]
      with d hd he hv hp
    exact ⟨he,hv,sub_pos.mp ((div_pos_iff_of_pos_right (pow_pos hd 3)).mp hp)⟩
  · refine (isLittleO_iff_tendsto' ?_).mpr ?_
    · filter_upwards [dpos] with d hd
      exact fun h0 => (ne_of_gt (pow_pos hd 3) h0).elim
    · have hh := hl.sub_const (delay S.w S.a S.q)
      rw [sub_self] at hh
      apply hh.congr'
      filter_upwards [dpos] with d hd
      field_simp

/-- Uniqueness if the spatial expansion is controlled through two
derivatives. The curvature lower bound is the one implied by the
cosh leading term and a uniform O(δ²) second-derivative error. -/
theorem unique {K : ℝ} (hc : ∀ᶠ d in small, ContinuousOn (deriv (F.T d)) (Icc (-r) r))
    (h2 : ∀ᶠ d in small, ∀ x ∈ Ioo (-r) r,
      2*F.curvature*d - K*d^2 ≤ deriv (deriv (F.T d)) x) :
    ∀ᶠ d in small, ∃! x, x ∈ Icc (-r) r ∧ IsMinOn (F.T d) (Icc (-r) r) x := by
  have ha : Tendsto (fun d => K*d) small (𝓝 0) := by simpa using dzero.const_mul K
  have hb : Tendsto (fun d => (F.M/F.curvature)*d) small (𝓝 0) := by
    simpa using dzero.const_mul (F.M/F.curvature)
  filter_upwards [dpos,hc,h2,F.estimates,hb.eventually_lt_const F.hr,
    ha.eventually_lt_const (show 0 < 2*F.curvature by have := F.curv_pos; positivity)]
    with d hd hcont hder hest hr hk
  have hm : StrictMonoOn (deriv (F.T d)) (Icc (-r) r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    rw [interior_Icc]
    intro x hx
    apply lt_of_lt_of_le _ (hder x hx)
    linarith only [mul_lt_mul_of_pos_right hk hd]
  have stationary : ∀ x ∈ Icc (-r) r, IsMinOn (F.T d) (Icc (-r) r) x →
      deriv (F.T d) x = 0 := by
    intro x hx hmin
    have hi := abs_lt.mp ((hest x hx (hmin F.zero_mem)).1.trans_lt hr)
    exact (hmin.isLocalMin (Icc_mem_nhds hi.1 hi.2)).deriv_eq_zero
  have spec := (F.minimum d).choose_spec
  refine ⟨F.atMin d,spec,?_⟩
  intro y hy
  exact hm.injOn hy.1 (F.mem d)
    ((stationary y hy.1 hy.2).trans (stationary _ (F.mem d) spec.2).symm)

end Arrival
end RAR

end

/- Module Dilation -/
/-! # Onset of collapse for the TOV dilation (Proposition 5)
The inputs are the equilibrium enthalpy equation and the initial
energy-frame acceleration and mass-balance identities. No crossing or
stability conclusion is drawn from the initial acceleration alone.
-/
noncomputable section
open Real Set Filter Topology Asymptotics
namespace RAR.TOV

def attraction (s m p : ℝ) := m/s^2 + 4*π*s*p

theorem attraction_pos {s m p : ℝ} (hs : 0 < s) (hm : 0 < m) (hp : 0 ≤ p) :
    0 < attraction s m p := by
  unfold attraction
  positivity

theorem scaled_attraction {α s : ℝ} (hα : 0 < α) (hs : 0 < s) (m p : ℝ) :
    attraction (α*s) (α^3*m) p = α * attraction s m p := by
  unfold attraction
  field_simp

def acceleration (α A C H' : ℝ) := -α*A - (1-α^2*C)*H'/α
def growth (α A C : ℝ) := (α^2-1)*A^2/(1-C)

theorem onset {α A C H' : ℝ}
    (hα : 1 < α) (ha : 0 < A) (hc : C < 1) (htov : H' = -A/(1-C)) :
    acceleration α A C H' = -((α^2-1)/α)*(A/(1-C)) ∧
    acceleration α A C H' < 0 ∧
    -α*A*acceleration α A C H' = growth α A C ∧ 0 < growth α A C := by
  have hp : 0 < α := by linarith
  have hq : 0 < α^2-1 := by nlinarith
  have hd : 0 < 1-C := by linarith
  have e : acceleration α A C H' = -((α^2-1)/α)*(A/(1-C)) := by
    unfold acceleration
    rw [htov]
    field_simp
    ring
  rw [e]
  unfold growth
  exact ⟨rfl,mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hq hp)) (div_pos ha hd),
    by field_simp, by positivity⟩

/-- An exact algebraic remainder for the second variation of 2m/R.
R and m are even jets with a continuous fourth-order remainder.
The mass acceleration is -4πr²p times the radial acceleration. -/
def radius (r b : ℝ) (f : ℝ → ℝ) (t : ℝ) := r + b*t^2/2 + t^4*f t
def evolvedMass (r m p b : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  m + (-4*π*r^2*p*b)*t^2/2 + t^4*g t
def evolvingC (r m p b : ℝ) (f g : ℝ → ℝ) (t : ℝ) :=
  2*evolvedMass r m p b g t/radius r b f t

theorem remainder_identity {r : ℝ} (hr : 0 < r) (m p b : ℝ) (f g : ℝ → ℝ)
    (t : ℝ) (hrt : radius r b f t ≠ 0) :
    evolvingC r m p b f g t - 2*m/r - (-attraction r m p*b)*t^2 =
    t^4 * ((2*g t - (2*m/r)*f t + attraction r m p*b*(b/2 + t^2*f t)) /
      radius r b f t) := by
  unfold evolvingC attraction
  field_simp
  unfold evolvedMass radius
  ring

theorem growth_order {r : ℝ} (hr : 0 < r) (m p b : ℝ) {f g : ℝ → ℝ}
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) :
    (fun t => evolvingC r m p b f g t - 2*m/r - (-attraction r m p*b)*t^2)
      =O[small] (fun t => t^4) := by
  let R := radius r b f
  let Y := fun t => (2*g t - (2*m/r)*f t + attraction r m p*b*(b/2 + t^2*f t)) / R t
  have hR : ContinuousAt R 0 := by unfold R radius; fun_prop
  have h0 : R 0 ≠ 0 := by simpa [R,radius] using hr.ne'
  have hy : ContinuousAt Y 0 := by
    apply ContinuousAt.div _ hR h0
    fun_prop
  refine isBigO_of_div_tendsto_nhds ?_ (Y 0) ?_
  · filter_upwards [dpos] with t ht
    exact fun h => ((pow_pos ht 4).ne' h).elim
  · apply (hy.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).congr'
    filter_upwards [dpos, (hR.tendsto.mono_left (nhdsWithin_le_nhds
      (s := Ioi 0))).eventually_ne h0] with t ht hn
    simp only [Pi.div_apply,remainder_identity hr m p b f g t hn]
    exact (mul_div_cancel_left₀ (Y t) (pow_pos ht 4).ne').symm

/-- Proposition 5, assuming the time-even local energy-frame expansions. -/
theorem dilation {α s m p H' : ℝ} {f g : ℝ → ℝ}
    (hs : 0 < s) (hm : 0 < m) (hp : 0 ≤ p) (hα : 1 < α)
    (hun : α^2 * (2*m/s) < 1)
    (htov : H' = -attraction s m p / (1-2*m/s))
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) :
    let A := attraction s m p
    let C := 2*m/s
    let b := acceleration α A C H'
    b = -((α^2-1)/α)*(A/(1-C)) ∧ b < 0 ∧ 0 < growth α A C ∧
    ((fun t => evolvingC (α*s) (α^3*m) p b f g t - α^2*C - growth α A C*t^2)
      =O[small] (fun t => t^4)) := by
  intro A C b
  have hαp : 0 < α := by linarith
  have hC : 0 < 2*m/s := by positivity
  have hc : 2*m/s < 1 := lt_of_le_of_lt (le_mul_of_one_le_left hC.le
    (by nlinarith : 1 ≤ α^2)) hun
  obtain ⟨h₁,h₂,h₃,h₄⟩ := onset hα (attraction_pos hs hm hp) hc htov
  refine ⟨h₁,h₂,h₄,?_⟩
  have H := growth_order (mul_pos hαp hs) (α^3*m) p b hf hg
  have he : 2*(α^3*m)/(α*s) = α^2*C := by unfold C; field_simp
  have hb : -attraction (α*s) (α^3*m) p*b = growth α A C := by
    rw [scaled_attraction hαp hs,← neg_mul]
    exact h₃
  simp only [he,hb] at H
  exact H

end RAR.TOV

end

/- Module Result -/
/-! # The combined conditional theorem and non-vacuity check -/
noncomputable section
open Real Set Filter Topology Asymptotics
namespace RAR
open Homogeneous King

/-- At the marginal sphere the radius and lapse are positive. At t = 3δ
both future expansions are strictly negative and the compactness exceeds 1. -/
def LocalOutcome (X : Fields) (A d : ℝ) : Prop :=
  X.Signs A d ∧
  0 < X.radius A d (X.crossing A d) ∧ 0 < X.lapse d (X.crossing A d) ∧
  X.compact A d (X.crossing A d) = 1 ∧
  0 < X.radius A d (3*d) ∧ 0 < X.lapse d (3*d) ∧
  theta (X.radius A d (3*d)) (X.lapse d (3*d)) (X.plus A d (3*d)) < 0 ∧
  theta (X.radius A d (3*d)) (X.lapse d (3*d)) (X.minus A d (3*d)) < 0 ∧
  1 < X.compact A d (3*d)

theorem outcome (X : Fields) (S : State) :
    ∀ᶠ d in small, LocalOutcome X (slope S.w) d := by
  filter_upwards [X.signs S,X.positive_crossing S,X.future_trapped S] with d hs hc ht
  exact ⟨hs,hc.1,hc.2.1,hc.2.2,ht⟩

/-- The two asymptotic statements for an individual evolution. -/
def TimeAndRadius (X : Fields) (w : ℝ) : Prop :=
  ((fun d => X.proper (slope w) d - 2*d/(1+w)) =O[small] (fun d => d^3)) ∧
  ((fun d => X.loss (slope w) d (X.crossing (slope w) d) - d^2/(1+w))
    =O[small] (fun d => d^4))

theorem time_radius (X : Fields) (S : State) : TimeAndRadius X S.w := by
  refine ⟨?_,X.radius_loss S⟩
  rw [X.proper_eq]
  exact (X.trace (slope S.w)).leading S

/-- Theorem 1 and the radius law, in units R_* = 1, conditional on the
local expansion, the homogeneous limit and the differentiated field
equations. These assumptions do not include a sign or a time comparison. -/
theorem collapse_from_field_equations
    (P : Parameters) {H : ℝ} (hh : 0 < H)
    (B : Background (ratio P H)) (L : FluidPath P H) (E V : Fields)
    (h : FieldEquations P B L E V) :
    let w := ratio P H
    let a := sound P H
    let q := moment4 P H
    let A := slope w
    (∃ ε : ℝ, 0 < ε ∧ ∀ d, 0 < d → d < ε →
      LocalOutcome E A d ∧ LocalOutcome V A d ∧ E.proper A d < V.proper A d) ∧
    TimeAndRadius E w ∧ TimeAndRadius V w ∧
    ((fun d => V.proper A d - E.proper A d - delay w a q * d^3)
      =o[small] (fun d => d^3)) ∧ 0 < delay w a q := by
  have hc := compatibility P hh B h
  have hl := hc.matched.later
  rw [← E.proper_eq,← V.proper_eq] at hl
  let S := state P hh
  exact ⟨small_interval ((outcome E S).and ((outcome V S).and hl)),
    time_radius E S,time_radius V S,(rar_collapse P hh E V hc).2.2.2.1,delay_pos S⟩

/-- In the variable s=t²/2 a first derivative at zero gives the usual
second-order time coefficient, even without differentiability off zero. -/
theorem squared_time {f : ℝ → ℝ} {a : ℝ} (h : HasDerivAt f a 0) :
    Tendsto (fun t => (f (t^2/2)-f 0)/(t^2/2)) small (𝓝 a) := by
  have ht : Tendsto (fun t : ℝ => t^2/2) small (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (dzero.pow 2).div_const 2,?_⟩
    filter_upwards [dpos] with t hp
    exact (by positivity : 0 < t^2/2).ne'
  simpa only [slope_def_field,sub_zero,Function.comp_def] using
    (hasDerivAt_iff_tendsto_slope.mp h).comp ht

namespace Witness

/-- Exponential extends a positive factor with any prescribed initial slope. -/
def factor (c : ℝ) : Factor where
  f s := exp (c*s)
  df s := exp (c*s)*c
  c := by fun_prop
  cd := by fun_prop
  d s := by simpa using ((hasDerivAt_id' s).const_mul c).exp
  pos _ := exp_pos _
  start := by simp

def background (w : ℝ) : Background w where
  X := factor (-2*h₁ w)
  Y := factor (-2*h₂ w)
  Z := factor (-hsum w)
  dx := by simp [factor]
  dy := by simp [factor]
  dz := by simp [factor]

def fluidPath (P : Parameters) {H : ℝ} (hh : 0 < H) : FluidPath P H where
  h s := H + (energyJet P H / deriv (density P) H) * s
  start := by simp
  diff := by fun_prop
  conservation := by
    let c := energyJet P H / deriv (density P) H
    have hc : HasDerivAt (fun s => H+c*s) c 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).const_mul c).const_add H)
    have hd := (density_d P hh).differentiableAt.hasDerivAt
    have ha : HasDerivAt (density P) (deriv (density P) H) (H+c*0) := by simpa using hd
    exact (ha.comp 0 hc).deriv.trans (mul_div_cancel₀ _ (density_deriv_pos P hh).ne')

def fields (j : ℝ) : Fields where
  grad _ := 0
  J _ := j
  plusRem _ := 0
  minusRem _ := 0
  l _ := 0
  remDt _ := 0
  cg := continuous_const
  cj := continuous_const
  cp := continuous_const
  cm := continuous_const
  cl := continuous_const
  cd := continuous_const
  diff _ t := hasDerivAt_const t _

/-- Non-vacuity of the local jet conditions. These sample data are not
claimed to be Einstein developments. -/
theorem realizable (P : Parameters) {H : ℝ} (hh : 0 < H) :
    ∃ (B : Background (ratio P H)) (L : FluidPath P H) (E V : Fields),
      FieldEquations P B L E V := by
  let B := background (ratio P H)
  let L := fluidPath P hh
  let e := (deriv (density P ∘ L.h) 0 - deriv (pressure P ∘ L.h) 0)/(2*density P H)
  let v := (deriv (moment B P H 1 0) 0 - deriv (moment B P H 0 1) 0)/(2*density P H)
  exact ⟨B,L,fields e,fields v,rfl,rfl,0,(zero_add e).symm,(zero_add v).symm⟩

end Witness
end RAR

end

/- Module Taylor -/
/-! # Taylor inequalities from bounds on the actual derivatives
Everything here is on a closed time interval. No continuity with respect
to a family parameter or differentiation of a remainder is used.
-/
noncomputable section
open Real Set Filter Topology Asymptotics intervalIntegral
namespace RAR.Taylor

theorem nonnegative {f g : ℝ → ℝ} {T : ℝ} (start : f 0 = 0)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc 0 T, 0 ≤ g t) (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ f t := by
  have hc : DifferentiableOn ℝ f (Icc 0 T) :=
    fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hc.continuousOn
    (hc.mono interior_subset) (fun s hs => (hd s (interior_subset hs)).deriv.symm ▸
      hg s (interior_subset hs))
  exact start.symm.trans_le (hm ⟨le_rfl,ht.1.trans ht.2⟩ ht ht.1)

theorem sandwich {f g b c : ℝ → ℝ} {T : ℝ} (hf : f 0 = 0) (hb : b 0 = 0)
    (df : ∀ t ∈ Icc 0 T, HasDerivAt f (g t) t)
    (db : ∀ t : ℝ, HasDerivAt b (c t) t)
    (h : ∀ t ∈ Icc 0 T, |g t| ≤ c t) :
    ∀ t ∈ Icc 0 T, |f t| ≤ b t := by
  intro t ht
  have hl := nonnegative (f := fun s => b s + f s) (g := fun s => c s + g s)
    (by simp [hf,hb]) (fun s hs => (db s).fun_add (df s hs))
    (fun s hs => by linarith [(abs_le.mp (h s hs)).1]) t ht
  have hu := nonnegative (f := fun s => b s - f s) (g := fun s => c s - g s)
    (by simp [hf,hb]) (fun s hs => (db s).fun_sub (df s hs))
    (fun s hs => sub_nonneg.mpr (abs_le.mp (h s hs)).2) t ht
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Four actual time derivatives, their initial values and the last bound.
Here f can be a null factor, the areal radius, or the integrated lapse. -/
structure Jet (f : ℝ → ℝ) (a b c j T M : ℝ) : Prop where
  start : f 0 = a
  first : deriv f 0 = b
  second : deriv (deriv f) 0 = c
  third : deriv (deriv (deriv f)) 0 = j
  d0 : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ f t
  d1 : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (deriv f) t
  d2 : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (deriv (deriv f)) t
  d3 : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (deriv (deriv (deriv f))) t
  bound : ∀ t ∈ Icc 0 T, |deriv (deriv (deriv (deriv f))) t| ≤ M

/-- A sufficient local criterion with freely named derivatives. -/
theorem of_chain {f p q r s : ℝ → ℝ} {a b c j T M : ℝ}
    {ε : ℝ} (he : 0 < ε) (ht : 0 ≤ T) (fa : f 0 = a) (pb : p 0 = b) (qc : q 0 = c) (rj : r 0 = j)
    (h0 : ∀ t ∈ Ioo (-ε) (T+ε), HasDerivAt f (p t) t)
    (h1 : ∀ t ∈ Ioo (-ε) (T+ε), HasDerivAt p (q t) t)
    (h2 : ∀ t ∈ Ioo (-ε) (T+ε), HasDerivAt q (r t) t)
    (h3 : ∀ t ∈ Icc 0 T, HasDerivAt r (s t) t)
    (hs : ∀ t ∈ Icc 0 T, |s t| ≤ M) :
    Jet f a b c j T M := by
  have sub : Icc (0:ℝ) T ⊆ Ioo (-ε) (T+ε) :=
    fun t h => ⟨by linarith [h.1],by linarith [h.2]⟩
  have e1 : ∀ t ∈ Ioo (-ε) (T+ε), deriv f t = p t := fun t h => (h0 t h).deriv
  have g1 : ∀ t ∈ Ioo (-ε) (T+ε), HasDerivAt (deriv f) (q t) t :=
    fun t h => (h1 t h).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds h.1 h.2) e1)
  have g2 : ∀ t ∈ Ioo (-ε) (T+ε), HasDerivAt (deriv (deriv f)) (r t) t :=
    fun t h => (h2 t h).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds h.1 h.2) (fun u hu => (g1 u hu).deriv))
  have g3 : ∀ t ∈ Icc 0 T, HasDerivAt (deriv (deriv (deriv f))) (s t) t :=
    fun t h => (h3 t h).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds (sub h).1 (sub h).2) (fun u hu => (g2 u hu).deriv))
  have z := sub (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,ht⟩)
  exact ⟨fa,(e1 0 z).trans pb,(g1 0 z).deriv.trans qc,(g2 0 z).deriv.trans rj,
    fun t h => (h0 t (sub h)).differentiableAt,fun t h => (g1 t (sub h)).differentiableAt,
    fun t h => (g2 t (sub h)).differentiableAt,fun t h => (g3 t h).differentiableAt,
    fun t h => (g3 t h).deriv.symm ▸ hs t h⟩

namespace Jet
variable {f : ℝ → ℝ} {a b c j T M : ℝ} (H : Jet f a b c j T M)
include H

theorem third_bound : ∀ t ∈ Icc 0 T, |deriv (deriv (deriv f)) t - j| ≤ M*t := by
  apply sandwich (g := deriv (deriv (deriv (deriv f)))) (c := fun _ => M)
    (by simp [H.third]) (by simp) _ _ H.bound
  · exact fun t ht => (H.d3 t ht).hasDerivAt.sub_const _
  · intro t
    simpa using (hasDerivAt_id' t).const_mul M

theorem second_bound : ∀ t ∈ Icc 0 T, |deriv (deriv f) t - c - j*t| ≤ M*t^2/2 := by
  apply sandwich (g := fun t => deriv (deriv (deriv f)) t - j) (c := fun t => M*t)
    (by simp [H.second]) (by simp) _ _ H.third_bound
  · intro t ht
    simpa using (((H.d2 t ht).hasDerivAt.sub_const c).fun_sub ((hasDerivAt_id' t).const_mul j))
  · intro t
    apply ((((hasDerivAt_id' t).fun_pow 2).const_mul M).div_const 2).congr_deriv
    norm_num
    ring

theorem derivative_bound : ∀ t ∈ Icc 0 T, |deriv f t - b - c*t - j*t^2/2| ≤ M*t^3/6 := by
  apply sandwich (g := fun t => deriv (deriv f) t - c - j*t) (c := fun t => M*t^2/2)
    (by simp [H.first]) (by simp) _ _ H.second_bound
  · intro t ht
    have i := hasDerivAt_id' t
    apply ((((H.d1 t ht).hasDerivAt.sub_const b).fun_sub
      (i.const_mul c)).fun_sub (((i.fun_pow 2).const_mul j).div_const 2)).congr_deriv
    norm_num
    ring
  · intro t
    apply ((((hasDerivAt_id' t).fun_pow 3).const_mul M).div_const 6).congr_deriv
    norm_num
    ring

theorem value_bound : ∀ t ∈ Icc 0 T, |f t - a - b*t - c*t^2/2 - j*t^3/6| ≤ M*t^4/24 := by
  apply sandwich (g := fun t => deriv f t - b - c*t - j*t^2/2) (c := fun t => M*t^3/6)
    (by simp [H.start]) (by simp) _ _ H.derivative_bound
  · intro t ht
    have i := hasDerivAt_id' t
    apply (((((H.d0 t ht).hasDerivAt.sub_const a).fun_sub (i.const_mul b)).fun_sub
      (((i.fun_pow 2).const_mul c).div_const 2)).fun_sub
      (((i.fun_pow 3).const_mul j).div_const 6)).congr_deriv
    norm_num
    ring
  · intro t
    apply ((((hasDerivAt_id' t).fun_pow 4).const_mul M).div_const 24).congr_deriv
    norm_num
    ring

end Jet
/-- For the proper clock it suffices to control the third derivative
of the lapse. In particular there is no fourth derivative of a remainder. -/
theorem clock_jet {N : ℝ → ℝ} {k T M ε : ℝ} (he : 0 < ε) (ht : 0 ≤ T)
    (n0 : N 0 = 1) (n1 : deriv N 0 = 0) (n2 : deriv (deriv N) 0 = k)
    (d0 : ∀ t ∈ Ioo (-ε) (T+ε), DifferentiableAt ℝ N t)
    (d1 : ∀ t ∈ Ioo (-ε) (T+ε), DifferentiableAt ℝ (deriv N) t)
    (d2 : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (deriv (deriv N)) t)
    (bound : ∀ t ∈ Icc 0 T, |deriv (deriv (deriv N)) t| ≤ M) :
    Jet (fun t => ∫ s in (0:ℝ)..t, N s) 0 1 0 k T M := by
  apply of_chain he ht (by simp) n0 n1 n2 _
    (fun t h => (d0 t h).hasDerivAt) (fun t h => (d1 t h).hasDerivAt)
    (fun t h => (d2 t h).hasDerivAt) bound
  intro t h
  have hc : ContinuousOn N (uIcc 0 t) := by
    apply ContinuousOn.mono (s := Ioo (-ε) (T+ε))
      (show ContinuousOn N (Ioo (-ε) (T+ε)) from
        fun x hx => (d0 x hx).continuousAt.continuousWithinAt)
    exact (ordConnected_Ioo.uIcc_subset (show (0:ℝ) ∈ Ioo (-ε) (T+ε)
      from ⟨neg_neg_of_pos he,by linarith⟩) h)
  have hc' : ContinuousOn N (Ioo (-ε) (T+ε)) :=
    fun x hx => (d0 x hx).continuousAt.continuousWithinAt
  exact integral_hasDerivAt_right hc.intervalIntegrable
    (hc'.stronglyMeasurableAtFilter isOpen_Ioo t h) (d0 t h).continuousAt

end RAR.Taylor

end

/- Module Window -/
/-! # Uniform estimates on shrinking time windows
The family need not be continuous in δ. Only the initial coefficients
have limits. All estimates are derived from derivatives of raw functions.
-/
noncomputable section
open Real Set Filter Topology Asymptotics
namespace RAR.Taylor

def poly (B C J u : ℝ) := B*u+C*u^2/2+J*u^3/6

/-- F(δ,0) = aδ and F_t(δ,0) = b + δ²B(δ).
The second and third derivatives at zero are δC(δ) and J(δ). -/
def Family (F : ℝ → ℝ → ℝ) (a b b₂ c j : ℝ) : Prop :=
  ∃ (B C J : ℝ → ℝ) (T M : ℝ), 0 < T ∧ 0 ≤ M ∧
    Tendsto B small (𝓝 b₂) ∧ Tendsto C small (𝓝 c) ∧ Tendsto J small (𝓝 j) ∧
    ∀ᶠ d in small, Jet (F d) (a*d) (b+d^2*B d) (d*C d) (J d) T M

theorem window {T : ℝ} (ht : 0 < T) :
    ∀ᶠ d in small, ∀ u ∈ Icc (0:ℝ) 4, d*u ∈ Icc 0 T := by
  filter_upwards [dpos,dzero.eventually_lt_const (by linarith : 0 < T/4)] with d hd h
  intro u hu
  exact ⟨mul_nonneg hd.le hu.1,(mul_le_mul_of_nonneg_left hu.2 hd.le).trans (by linarith)⟩

namespace Family
variable {F : ℝ → ℝ → ℝ} {a b b₂ c j : ℝ} (H : Family F a b b₂ c j)
include H

/-- The order-four error disappears after division by δ³, including
along a moving sample u(δ), for example the unknown scaled root. -/
theorem cubic {u : ℝ → ℝ} {v : ℝ} (hu : Tendsto u small (𝓝 v))
    (hm : ∀ᶠ d in small, u d ∈ Icc (0:ℝ) 4) :
    Tendsto (fun d => (F d (d*u d)-a*d-b*(d*u d))/d^3) small (𝓝 (poly b₂ c j v)) := by
  obtain ⟨B,C,J,T,M,ht,_,hb,hc,hj,h⟩ := H
  have hp := ((hb.mul hu).add ((hc.mul (hu.pow 2)).div_const 2)).add
    ((hj.mul (hu.pow 3)).div_const 6)
  have he : Tendsto (fun d => M*d*(u d)^4/24) small (𝓝 0) := by
    simpa using (((dzero.const_mul M).mul (hu.pow 4)).div_const 24)
  have he' : Tendsto (fun d =>
      (F d (d*u d)-a*d-b*(d*u d))/d^3 - poly (B d) (C d) (J d) (u d)) small (𝓝 0) := by
    refine squeeze_zero_norm' ?_ he
    filter_upwards [h,dpos,hm,window ht] with d hd hp' hm' hw
    have hh := hd.value_bound _ (hw _ hm')
    rw [Real.norm_eq_abs]
    have eq : (F d (d*u d)-a*d-b*(d*u d))/d^3 - poly (B d) (C d) (J d) (u d) =
        (F d (d*u d)-a*d-(b+d^2*B d)*(d*u d)-d*C d*(d*u d)^2/2-J d*(d*u d)^3/6)/d^3 := by
      unfold poly
      field_simp
      ring
    rw [eq,abs_div,abs_of_pos (pow_pos hp' 3),div_le_iff₀ (pow_pos hp' 3)]
    exact hh.trans (le_of_eq (by ring))
  change Tendsto (fun d => poly (B d) (C d) (J d) (u d)) small (𝓝 (poly b₂ c j v)) at hp
  simpa only [zero_add,sub_add_cancel] using he'.add hp

theorem scaled {u : ℝ → ℝ} {v : ℝ} (hu : Tendsto u small (𝓝 v))
    (hm : ∀ᶠ d in small, u d ∈ Icc (0:ℝ) 4) :
    Tendsto (fun d => F d (d*u d)/d) small (𝓝 (a+b*v)) := by
  have h := ((hu.const_mul b).const_add a).add ((dzero.pow 2).mul (H.cubic hu hm))
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] at h
  apply h.congr'
  filter_upwards [dpos] with d hd
  field_simp
  ring

theorem fixed {v : ℝ} (hv : v ∈ Icc (0:ℝ) 4) :
    Tendsto (fun d => F d (d*v)/d) small (𝓝 (a+b*v)) :=
  H.scaled tendsto_const_nhds (Eventually.of_forall fun _ => hv)

/-- A single derivative estimate covers the entire window, with a
constant independent of δ. -/
theorem derivative_uniform :
    ∃ K : ℝ, ∀ᶠ d in small, ∀ t ∈ Icc (0:ℝ) (4*d), |deriv (F d) t - b| ≤ K*d^2 := by
  obtain ⟨B,C,J,T,M,ht,hM,hb,hc,hj,h⟩ := H
  let k := fun d => |B d|+4*|C d|+8*|J d|+64*M*d/6
  have hk : Tendsto k small (𝓝 (|b₂|+4*|c|+8*|j|)) := by
    simpa [k] using (((hb.abs.add (hc.abs.const_mul 4)).add (hj.abs.const_mul 8)).add
      ((dzero.const_mul (64*M)).div_const 6))
  refine ⟨|b₂|+4*|c|+8*|j|+1,?_⟩
  filter_upwards [dpos,h,dzero.eventually_lt_const (by linarith : 0 < T/4),
    hk.eventually_lt_const (lt_add_one _)] with d hd hf hd' hk'
  intro t htime
  have t0 := htime.1
  have t4 := htime.2
  have hs := hf.derivative_bound t ⟨t0,by linarith⟩
  have hr : M*t^3/6 ≤ M*(4*d)^3/6 := by gcongr
  have hB := abs_le.mp (le_refl |d^2 * B d|)
  have hC := abs_le.mp (le_refl |d*C d*t|)
  have hJ := abs_le.mp (le_refl |J d*t^2/2|)
  rw [abs_mul,abs_sq] at hB
  simp only [abs_mul,abs_of_pos hd,abs_of_nonneg t0] at hC
  simp only [abs_div,abs_mul,abs_sq,abs_of_pos (show (0:ℝ)<2 by norm_num)] at hJ
  have hc' : d*|C d| *t ≤ d*|C d| *(4*d) := by gcongr
  have hj' : |J d| *t^2/2 ≤ |J d| *(4*d)^2/2 := by gcongr
  apply le_trans _ (mul_le_mul_of_nonneg_right hk'.le (sq_nonneg d))
  unfold k
  obtain ⟨l,u⟩ := abs_le.mp hs
  rw [abs_le]
  constructor <;> linarith only [hB.1,hB.2,hC.1,hC.2,hJ.1,hJ.2,hc',hj',l,u,hr]

theorem regular : ∀ᶠ d in small, ∀ t ∈ Icc (0:ℝ) (4*d), DifferentiableAt ℝ (F d) t := by
  obtain ⟨_,_,_,T,_,ht,_,_,_,_,h⟩ := H
  filter_upwards [h,dzero.eventually_lt_const (by linarith : 0 < T/4)] with d hd hd'
  exact fun t h => hd.d0 t ⟨h.1,by linarith [h.2]⟩

theorem decreasing (hb : b < 0) : ∀ᶠ d in small, StrictAntiOn (F d) (Icc 0 (4*d)) := by
  obtain ⟨K,h⟩ := H.derivative_uniform
  have hk : Tendsto (fun d => K*d^2) small (𝓝 0) := by simpa using (dzero.pow 2).const_mul K
  filter_upwards [h,H.regular,hk.eventually_lt_const (neg_pos.mpr hb)] with d hd hr hk'
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 (4*d))
    (fun t ht => (hr t ht).continuousAt.continuousWithinAt)
  intro t ht
  linarith [(abs_le.mp (hd t (interior_subset ht))).2]

theorem start : ∀ᶠ d in small, F d 0 = a*d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := H
  exact h.mono (fun _ hd => hd.start)

theorem value_uniform : ∃ K : ℝ, ∀ᶠ d in small,
    ∀ t ∈ Icc (0:ℝ) (4*d), |F d t - a*d - b*t| ≤ K*d^3 := by
  obtain ⟨K,h⟩ := H.derivative_uniform
  refine ⟨4*|K|,?_⟩
  filter_upwards [h,H.regular,H.start,dpos] with d hd hr h0 hp
  have hh := sandwich (f := fun t => F d t - a*d - b*t) (g := fun t => deriv (F d) t - b)
    (b := fun t => K*d^2*t) (c := fun _ => K*d^2) (T := 4*d)
    (by simp [h0]) (by simp)
    (fun t ht => by simpa using
      (((hr t ht).hasDerivAt.sub_const (a*d)).fun_sub ((hasDerivAt_id' t).const_mul b)))
    (fun t => by simpa using ((hasDerivAt_id' t).const_mul (K*d^2))) hd
  intro t ht
  apply (hh t ht).trans
  calc
    _ ≤ |K| * d^2 * t := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)) ht.1
    _ ≤ |K| * d^2 * (4*d) := mul_le_mul_of_nonneg_left ht.2 (by positivity)
    _ = _ := by ring

end Family
end RAR.Taylor

end

/- Module Observer -/
/-! # The observer with raw null factors and lapse
All input derivatives are derivatives in time. Bounds may be obtained
on any common neighbourhood, then T may be reduced. In particular no
assumption is made about derivatives of a normalized remainder.
-/
noncomputable section
open Real Set Filter Topology Asymptotics intervalIntegral
namespace RAR.Taylor

structure Lapse (N : ℝ → ℝ) (k T M : ℝ) : Prop where
  start : N 0 = 1
  first : deriv N 0 = 0
  second : deriv (deriv N) 0 = k
  d0 : ∀ t ∈ Ioo (-T) (T+T), DifferentiableAt ℝ N t
  d1 : ∀ t ∈ Ioo (-T) (T+T), DifferentiableAt ℝ (deriv N) t
  d2 : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (deriv (deriv N)) t
  bound : ∀ t ∈ Icc 0 T, |deriv (deriv (deriv N)) t| ≤ M

/-- Raw fields and initial derivatives in units R_* = 1.
G is the signed spatial coefficient for L₊, equal to -A'δ(0)/δ.
J is the initial fourth time derivative of R, K the second of the lapse. -/
structure Observer (A : ℝ) where
  plus : ℝ → ℝ → ℝ
  minus : ℝ → ℝ → ℝ
  N : ℝ → ℝ → ℝ
  G : ℝ → ℝ
  J : ℝ → ℝ
  K : ℝ → ℝ
  g : ℝ
  j : ℝ
  k : ℝ
  gl : Tendsto G small (𝓝 g)
  jl : Tendsto J small (𝓝 j)
  kl : Tendsto K small (𝓝 k)
  uniform : ∃ T M : ℝ, 0 < T ∧ 0 ≤ M ∧ ∀ᶠ d in small,
    Jet (plus d) d (-√(1-d^2)*A) (d*G d) (J d) T M ∧
    Jet (minus d) (-d) (-√(1-d^2)*A) (d*(-G d)) (J d) T M ∧ Lapse (N d) (K d) T M

namespace Observer
variable {A : ℝ} (X : Observer A)

def clock (d t : ℝ) := ∫ s in (0:ℝ)..t, X.N d s

theorem linear_limit (a : ℝ) : Tendsto (Fields.linear a) small (𝓝 (a/2)) := by
  have hh := ((Fields.linear_cont a).tendsto (0:ℝ)).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  norm_num [Fields.linear] at hh
  exact hh

theorem out : Family X.plus 1 (-A) (A/2) X.g X.j := by
  obtain ⟨T,M,ht,hm,h⟩ := X.uniform
  refine ⟨Fields.linear A,X.G,X.J,T,M,ht,hm,linear_limit A,X.gl,X.jl,?_⟩
  filter_upwards [h,dpos,dzero.eventually_lt_const zero_lt_one] with d hd h0 h1
  rw [one_mul,Fields.linear_identity A (show d^2 ≤ 1 by nlinarith),
    show -A+(A-√(1-d^2)*A) = -√(1-d^2)*A by ring]
  exact hd.1

theorem inn : Family X.minus (-1) (-A) (A/2) (-X.g) X.j := by
  obtain ⟨T,M,ht,hm,h⟩ := X.uniform
  refine ⟨Fields.linear A,(fun d => -X.G d),X.J,T,M,ht,hm,linear_limit A,X.gl.neg,X.jl,?_⟩
  filter_upwards [h,dpos,dzero.eventually_lt_const zero_lt_one] with d hd h0 h1
  rw [neg_one_mul,Fields.linear_identity A (show d^2 ≤ 1 by nlinarith),
    show -A+(A-√(1-d^2)*A) = -√(1-d^2)*A by ring]
  exact hd.2.1

theorem clock_series : Family X.clock 0 1 0 0 X.k := by
  obtain ⟨T,M,ht,hm,h⟩ := X.uniform
  refine ⟨fun _ => 0,fun _ => 0,X.K,T,M,ht,hm,tendsto_const_nhds,tendsto_const_nhds,X.kl,?_⟩
  filter_upwards [h] with d hd
  have l := hd.2.2
  simp only [zero_mul,mul_zero,add_zero]
  exact clock_jet ht ht.le l.start l.first l.second l.d0 l.d1 l.d2 l.bound

/-- The order bounds of Section 6, simultaneous on the whole time window. -/
theorem estimates :
    (∃ K : ℝ, ∀ᶠ d in small, ∀ t ∈ Icc 0 (4*d), |X.plus d t - d + A*t| ≤ K*d^3) ∧
    (∃ K : ℝ, ∀ᶠ d in small, ∀ t ∈ Icc 0 (4*d), |deriv (X.plus d) t + A| ≤ K*d^2) ∧
    (∃ K : ℝ, ∀ᶠ d in small, ∀ t ∈ Icc 0 (4*d), |X.minus d t + d + A*t| ≤ K*d^3) ∧
    (∃ K : ℝ, ∀ᶠ d in small, ∀ t ∈ Icc 0 (4*d), |X.clock d t - t| ≤ K*d^3) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [one_mul,neg_mul,sub_neg_eq_add] using X.out.value_uniform
  · simpa only [sub_neg_eq_add] using X.out.derivative_uniform
  · simpa only [one_mul,neg_mul,sub_neg_eq_add] using X.inn.value_uniform
  · simpa only [one_mul,zero_mul,sub_zero] using X.clock_series.value_uniform

def root (d : ℝ) : ℝ := by
  classical
  exact if h : ∃ t ∈ Ioo (0:ℝ) (4*d), X.plus d t = 0 then h.choose else 0

def U (d : ℝ) := X.root d / d
def proper (d : ℝ) := X.clock d (X.root d)
def coordCoeff := poly (A/2) X.g X.j (1/A) / A
def coeff := X.coordCoeff + poly 0 0 X.k (1/A)

theorem root_spec (ha : 1/2 < A) :
    ∀ᶠ d in small, X.root d ∈ Ioo 0 (4*d) ∧ X.plus d (X.root d) = 0 := by
  have hh := (X.out.fixed (v := 4) ⟨by norm_num,le_rfl⟩).eventually_lt_const
    (show 1 + -A*4 < 0 by linarith)
  filter_upwards [hh,X.out.start,X.out.regular,dpos] with d h4 h0 hc hd
  have hn := (div_lt_iff₀ hd).mp h4
  rw [zero_mul] at hn
  rw [mul_comm d] at hn
  rw [one_mul] at h0
  have he : ∃ t ∈ Ioo (0:ℝ) (4*d), X.plus d t = 0 := by
    obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc' (show 0 ≤ 4*d by positivity)
      (show ContinuousOn (X.plus d) (Icc 0 (4*d)) from
        fun t h => (hc t h).continuousAt.continuousWithinAt)
      (show (0:ℝ) ∈ Icc (X.plus d (4*d)) (X.plus d 0) from ⟨hn.le,h0.symm ▸ hd.le⟩)
    exact ⟨t,⟨lt_of_le_of_ne ht.1 (by intro e; rw [← e,h0] at ht'; exact hd.ne' ht'),
      lt_of_le_of_ne ht.2 (by intro e; rw [e] at ht'; exact hn.ne ht')⟩,ht'⟩
  rw [root,dif_pos he]
  exact he.choose_spec

theorem U_mem (ha : 1/2 < A) : ∀ᶠ d in small, X.U d ∈ Icc 0 4 := by
  filter_upwards [X.root_spec ha,dpos] with d h hd
  exact ⟨div_nonneg h.1.1.le hd.le,(div_le_iff₀ hd).mpr h.1.2.le⟩

theorem U_limit (ha : 1/2 < A) : Tendsto X.U small (𝓝 (1/A)) := by
  have hp : 0 < A := by linarith
  obtain ⟨K,h⟩ := X.estimates.1
  have hk : Tendsto (fun d => K*d^2/A) small (𝓝 0) := by
    simpa using ((dzero.pow 2).const_mul K).div_const A
  have he : Tendsto (fun d => X.U d - 1/A) small (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hk
    filter_upwards [X.root_spec ha,dpos,h] with d hr hd hK
    have hh := hK _ (Ioo_subset_Icc_self hr.1)
    rw [hr.2] at hh
    have eq : X.U d - 1/A = (0-d+A*X.root d)/(A*d) := by unfold U; field_simp; ring
    rw [Real.norm_eq_abs,eq,abs_div,abs_of_pos (mul_pos hp hd),div_le_iff₀ (mul_pos hp hd)]
    exact hh.trans (le_of_eq (by field_simp))
  simpa only [sub_add_cancel,zero_add] using he.add_const (1/A)

theorem coordinate_limit (ha : 1/2 < A) :
    Tendsto (fun d => (X.root d - d*(1/A))/d^3) small (𝓝 X.coordCoeff) := by
  have hp : 0 < A := by linarith
  apply ((X.out.cubic (X.U_limit ha) (X.U_mem ha)).div_const A).congr'
  filter_upwards [dpos,X.root_spec ha] with d hd hr
  rw [U,mul_div_cancel₀ _ hd.ne',hr.2]
  field_simp
  ring

theorem proper_limit (ha : 1/2 < A) :
    Tendsto (fun d => (X.proper d - d*(1/A))/d^3) small (𝓝 X.coeff) := by
  apply ((X.coordinate_limit ha).add (X.clock_series.cubic
    (X.U_limit ha) (X.U_mem ha))).congr'
  filter_upwards [dpos] with d hd
  rw [U,mul_div_cancel₀ _ hd.ne',proper]
  ring

theorem leading (ha : 1/2 < A) :
    ((fun d => X.root d - d*(1/A)) =O[small] (fun d => d^3)) ∧
    ((fun d => X.proper d - d*(1/A)) =O[small] (fun d => d^3)) := by
  have aux : ∀ᶠ d in small, d^3 ≠ 0 :=
    dpos.mono (fun _ hd => (pow_pos hd 3).ne')
  exact ⟨isBigO_of_div_tendsto_nhds (aux.mono (fun _ hd h => (hd h).elim))
    _ (X.coordinate_limit ha),isBigO_of_div_tendsto_nhds
    (aux.mono (fun _ hd h => (hd h).elim)) _ (X.proper_limit ha)⟩

theorem ingoing_order (ha : 1/2 < A) :
    (fun d => X.minus d (X.root d) + 2*d) =O[small] (fun d => d^3) := by
  have hp : 0 < A := by linarith
  have h := (X.inn.cubic (X.U_limit ha) (X.U_mem ha)).sub
    ((X.coordinate_limit ha).const_mul A)
  refine isBigO_of_div_tendsto_nhds ?_
    (poly (A/2) (-X.g) X.j (1/A) - A*X.coordCoeff) ?_
  · filter_upwards [dpos] with d hd
    exact fun h0 => ((pow_pos hd 3).ne' h0).elim
  · apply h.congr'
    filter_upwards [dpos] with d hd
    simp only [U,mul_div_cancel₀ _ hd.ne',Pi.div_apply]
    field_simp
    ring

def First (d : ℝ) : Prop :=
  X.root d ∈ Ioo (0:ℝ) (4*d) ∧ X.plus d (X.root d) = 0 ∧
  (∀ t ∈ Ico 0 (X.root d), 0 < X.plus d t) ∧
  (∀ t ∈ Ioc (X.root d) (4*d), X.plus d t < 0) ∧
  (∀ t ∈ Icc 0 (4*d), X.minus d t < 0) ∧
  X.plus d (3*d) < 0 ∧ X.minus d (3*d) < 0 ∧ 0 < X.proper d

theorem signs (ha : 1/2 < A) : ∀ᶠ d in small, X.First d := by
  have hp : 0 < A := by linarith
  have h3 := (X.out.fixed (v := 3) ⟨by norm_num,by norm_num⟩).eventually_lt_const
    (by linarith : 1 + -A*3 < 0)
  have hc := (X.clock_series.scaled (X.U_limit ha) (X.U_mem ha)).eventually_const_lt
    (show 0 < 0+1*(1/A) by simpa using one_div_pos.mpr hp)
  filter_upwards [X.root_spec ha,X.out.decreasing (neg_neg_of_pos hp),
    X.inn.decreasing (neg_neg_of_pos hp),X.inn.start,dpos,h3,hc]
    with d hr ho hi h0 hd h3' hproper
  have neg : ∀ t ∈ Icc 0 (4*d), X.minus d t < 0 := by
    intro t ht
    have hh := hi.antitoneOn (show (0:ℝ) ∈ Icc 0 (4*d) from ⟨le_rfl,by positivity⟩) ht ht.1
    rw [h0] at hh
    linarith
  rw [U,mul_div_cancel₀ _ hd.ne'] at hproper
  rw [mul_comm d,div_lt_iff₀ hd,zero_mul] at h3'
  refine ⟨hr.1,hr.2,?_,?_,neg,h3',neg _ ⟨by positivity,by linarith⟩,
    (div_pos_iff_of_pos_right hd).mp hproper⟩
  · intro t h
    exact hr.2.symm.trans_lt (ho ⟨h.1,h.2.le.trans hr.1.2.le⟩ (Ioo_subset_Icc_self hr.1) h.2)
  · intro t h
    exact (ho (Ioo_subset_Icc_self hr.1) ⟨hr.1.1.le.trans h.1.le,h.2⟩ h.1).trans_eq hr.2

end Observer
end RAR.Taylor

end

/- Module FromBounds -/
/-! # The delay without a Taylor remainder hypothesis
The common geometric term and the matter derivatives are matched only
in the limit. The functions supplied to the theorem are the raw fields.
-/
noncomputable section
open Real Set Filter Topology Asymptotics intervalIntegral
namespace RAR.Taylor
open Homogeneous King

variable {S : State} {E V : Observer (slope S.w)}

/-- This is the remaining matching condition at the level of derivatives. -/
structure Match (S : State) (E V : Observer (slope S.w)) : Prop where
  spatial : E.g = V.g
  clock : E.k = V.k
  radial : 4*E.j + fluid S = 4*V.j + gas S

theorem jump (h : Match S E V) :
    V.coeff - E.coeff = delay S.w S.a S.q := by
  have he : V.j = E.j + D S.w S.a S.q/4 := by
    rw [← pressure_gap]
    linarith only [h.radial]
  have hw : 0 < 1+S.w := by linarith [S.hw]
  unfold Observer.coeff Observer.coordCoeff poly
  rw [h.spatial,h.clock,he]
  unfold slope delay
  field_simp
  ring

theorem gap_limit (h : Match S E V) :
    Tendsto (fun d => (V.proper d-E.proper d)/d^3) small (𝓝 (delay S.w S.a S.q)) := by
  rw [← jump h]
  apply ((V.proper_limit (slope_half S)).sub (E.proper_limit (slope_half S))).congr'
  filter_upwards with d
  ring

def Conclusion (S : State) (E V : Observer (slope S.w)) : Prop :=
  (∃ ε : ℝ, 0 < ε ∧ ∀ d, 0 < d → d < ε →
    E.First d ∧ V.First d ∧ E.proper d < V.proper d) ∧
  ((fun d => E.proper d - 2*d/(1+S.w)) =O[small] (fun d => d^3)) ∧
  ((fun d => V.proper d - 2*d/(1+S.w)) =O[small] (fun d => d^3)) ∧
  ((fun d => V.proper d - E.proper d - delay S.w S.a S.q*d^3)
    =o[small] (fun d => d^3)) ∧ 0 < delay S.w S.a S.q

theorem trapping_from_bounds (h : Match S E V) : Conclusion S E V := by
  have hl := gap_limit h
  have later : ∀ᶠ d in small, E.proper d < V.proper d := by
    filter_upwards [dpos,hl.eventually_const_lt (delay_pos S)] with d hd hlt
    exact sub_pos.mp ((div_pos_iff_of_pos_right (pow_pos hd 3)).mp hlt)
  refine ⟨small_interval ((E.signs (slope_half S)).and ((V.signs (slope_half S)).and later)),
    ?_,?_,?_,delay_pos S⟩
  · simpa only [leading_eq,mul_div_assoc',mul_comm (2:ℝ)] using (E.leading (slope_half S)).2
  · simpa only [leading_eq,mul_div_assoc',mul_comm (2:ℝ)] using (V.leading (slope_half S)).2
  · refine (isLittleO_iff_tendsto' ?_).mpr ?_
    · filter_upwards [dpos] with d hd
      exact fun he => ((pow_pos hd 3).ne' he).elim
    · have h0 := hl.sub_const (delay S.w S.a S.q)
      rw [sub_self] at h0
      apply h0.congr'
      filter_upwards [dpos] with d hd
      field_simp

/-- RAR-specific observer theorem. The fourth derivatives satisfy the
two limiting radial Einstein equations with a common geometric term.
The pressure derivatives below are differentiated by the proof. -/
theorem rar_from_bounds (P : Parameters) {H : ℝ} (hh : 0 < H)
    (B : Background (ratio P H)) (L : FluidPath P H)
    (X Y : Observer (slope (ratio P H))) (hg : X.g = Y.g) (hk : X.k = Y.k)
    (radial : ∃ G : ℝ,
      X.j = G + (deriv (density P ∘ L.h) 0 - deriv (pressure P ∘ L.h) 0)/(2*density P H) ∧
      Y.j = G + (deriv (moment B P H 1 0) 0 - deriv (moment B P H 0 1) 0)/(2*density P H)) :
    Conclusion (state P hh) X Y := by
  obtain ⟨G,he,hv⟩ := radial
  rw [L.conservation,fluid_response P hh] at he
  rw [energy_response P hh,kinetic_response P hh] at hv
  refine trapping_from_bounds ⟨hg,hk,?_⟩
  rw [he,hv]
  have := (density_pos P hh).ne'
  field_simp
  ring

end RAR.Taylor

end

/- Module RawRadius -/
/-! # Radius and lapse on the actual time window -/
noncomputable section
open Real Set Filter Topology Asymptotics intervalIntegral
namespace RAR.Taylor.Observer
variable {A : ℝ} (X : Observer A)

/-- A radius compatible with the null factors. -/
def IsRadius (R : ℝ → ℝ → ℝ) : Prop :=
  ∀ᶠ d in small, R d 0 = √(1-d^2) ∧
    ∀ t ∈ Icc 0 (4*d), HasDerivAt (R d) ((X.plus d t + X.minus d t)/2) t

theorem radius_window {R : ℝ → ℝ → ℝ} (hr : X.IsRadius R) :
    ∃ K : ℝ, ∀ᶠ d in small, ∀ t ∈ Icc 0 (4*d),
      |R d 0 - R d t - A*t^2/2| ≤ K*d^4 := by
  obtain ⟨⟨B,hb⟩,_,⟨C,hc⟩,_⟩ := X.estimates
  refine ⟨4*(|B|+|C|),?_⟩
  filter_upwards [hr,hb,hc,dpos] with d hd hB hC hp
  let K := (|B|+|C|)*d^3
  have hk : 0 ≤ K := by unfold K; positivity
  have hh := sandwich (f := fun t => R d 0 - R d t - A*t^2/2)
    (g := fun t => -(X.plus d t + X.minus d t)/2 - A*t)
    (b := fun t => K*t) (c := fun _ => K) (T := 4*d)
    (by simp) (by simp) (by
      intro t ht
      apply (((hd.2 t ht).const_sub (R d 0)).fun_sub
        ((((hasDerivAt_id' t).fun_pow 2).const_mul A).div_const 2)).congr_deriv
      norm_num
      ring)
    (fun t => by simpa using (hasDerivAt_id' t).const_mul K) (by
      intro t ht
      obtain ⟨h₁,h₂⟩ := abs_le.mp (hB t ht)
      obtain ⟨h₃,h₄⟩ := abs_le.mp (hC t ht)
      have hl : B*d^3 ≤ |B| * d^3 :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      have hu : C*d^3 ≤ |C| * d^3 :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      unfold K at hk ⊢
      rw [abs_le]
      constructor <;> linarith only [h₁,h₂,h₃,h₄,hl,hu,hk])
  intro t ht
  apply (hh t ht).trans
  exact (mul_le_mul_of_nonneg_left ht.2 hk).trans (le_of_eq (by unfold K; ring))

theorem radius_loss {R : ℝ → ℝ → ℝ} (hr : X.IsRadius R) (ha : 1/2 < A) :
    (fun d => R d 0 - R d (X.root d) - d^2/(2*A)) =O[small] (fun d => d^4) := by
  obtain ⟨K,h⟩ := X.radius_window hr
  have h₁ : (fun d => R d 0 - R d (X.root d) - A*(X.root d)^2/2)
      =O[small] (fun d => d^4) := by
    apply IsBigO.of_bound K
    filter_upwards [h,X.root_spec ha,dpos] with d hd hs hp
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_pos hp 4).le]
    exact hd _ (Ioo_subset_Icc_self hs.1)
  have h₂ : (fun d => A*(X.root d)^2/2 - d^2/(2*A)) =O[small] (fun d => d^4) := by
    have hl := (((X.coordinate_limit ha).mul ((X.U_limit ha).add_const (1/A))).const_mul A).div_const 2
    refine isBigO_of_div_tendsto_nhds ?_ (A*(X.coordCoeff*(1/A+1/A))/2) ?_
    · filter_upwards [dpos] with d hd
      exact fun he => ((pow_pos hd 4).ne' he).elim
    · apply hl.congr'
      filter_upwards [dpos] with d hd
      have hp : 0 < A := by linarith
      simp only [U,Pi.div_apply]
      field_simp
      ring
  exact (h₁.add h₂).congr' (by filter_upwards with d; ring) EventuallyEq.rfl

theorem lapse_positive :
    ∀ᶠ d in small, ∀ t ∈ Icc 0 (4*d), 0 < X.N d t := by
  obtain ⟨T,M,ht,_,h⟩ := X.uniform
  obtain ⟨K,hK⟩ := X.clock_series.derivative_uniform
  have h0 : Tendsto (fun d => K*d^2) small (𝓝 0) := by simpa using (dzero.pow 2).const_mul K
  filter_upwards [h,hK,dzero.eventually_lt_const (by linarith : 0 < T/4),
    h0.eventually_lt_const zero_lt_one] with d hd hh hd' hk
  intro t hu
  have mem : t ∈ Ioo (-T) (T+T) := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have n := hd.2.2
  have hc : ContinuousOn (X.N d) (Ioo (-T) (T+T)) :=
    fun s hs => (n.d0 s hs).continuousAt.continuousWithinAt
  have hi := hc.mono (ordConnected_Ioo.uIcc_subset
    (show (0:ℝ) ∈ Ioo (-T) (T+T) from ⟨neg_neg_of_pos ht, by linarith⟩) mem)
  have he : deriv (X.clock d) t = X.N d t := (integral_hasDerivAt_right
    hi.intervalIntegrable (hc.stronglyMeasurableAtFilter isOpen_Ioo t mem)
      (n.d0 t mem).continuousAt).deriv
  have hl := (abs_le.mp (hh t hu)).1
  rw [he] at hl
  linarith

theorem radius_positive {R : ℝ → ℝ → ℝ} (hr : X.IsRadius R) (ha : 1/2 < A) :
    ∀ᶠ d in small, ∀ t ∈ Icc 0 (4*d), 0 < R d t := by
  obtain ⟨K,h⟩ := X.radius_window hr
  have he : Tendsto (fun d => √(1-d^2) - A*(4*d)^2/2 - K*d^4) small (𝓝 1) := by
    simpa using ((((dzero.pow 2).const_sub 1).sqrt.sub
      ((((dzero.const_mul 4).pow 2).const_mul A).div_const 2)).sub ((dzero.pow 4).const_mul K))
  filter_upwards [hr,h,he.eventually_const_lt zero_lt_one] with d hd hb hl
  intro t ht
  have hA : 0 < A := by linarith
  have ht0 := ht.1
  have ht' : A*t^2/2 ≤ A*(4*d)^2/2 := by gcongr; exact ht.2
  linarith only [hd.1,hl,ht',(abs_le.mp (hb t ht)).2]

theorem trapped {R : ℝ → ℝ → ℝ} (hr : X.IsRadius R) (ha : 1/2 < A) :
    ∀ᶠ d in small,
      theta (R d (3*d)) (X.N d (3*d)) (X.plus d (3*d)) < 0 ∧
      theta (R d (3*d)) (X.N d (3*d)) (X.minus d (3*d)) < 0 ∧
      1 < Cnull (X.N d (3*d)) (X.plus d (3*d)) (X.minus d (3*d)) := by
  filter_upwards [X.signs ha,X.lapse_positive,X.radius_positive hr ha,dpos] with d hs hl hp hd
  have h3 : 3*d ∈ Icc 0 (4*d) := ⟨by positivity,by linarith⟩
  exact trapped_sphere (hp _ h3) (hl _ h3) hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1

end RAR.Taylor.Observer

end

/- Module Metric -/
/-! # The passage from fifth metric derivatives to the null estimates
Here P is R_t and Q is R_x at the observer. Derivatives of Q in time
are the corresponding mixed derivatives of R. The vanishing initial
derivatives encode time symmetry through the order actually needed.
-/
noncomputable section
open Real Set Filter Topology Asymptotics
namespace RAR.Taylor

structure Regular (f : ℝ → ℝ) (T M : ℝ) : Prop where
  d0 : ∀ t ∈ Ioo (-T) (T+T), DifferentiableAt ℝ f t
  d1 : ∀ t ∈ Ioo (-T) (T+T), DifferentiableAt ℝ (deriv f) t
  d2 : ∀ t ∈ Ioo (-T) (T+T), DifferentiableAt ℝ (deriv (deriv f)) t
  d3 : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (deriv (deriv (deriv f))) t
  upper : ∀ t ∈ Icc 0 T, |deriv (deriv (deriv (deriv f))) t| ≤ M

theorem linear_jet {P Q : ℝ → ℝ} {T M : ℝ} (ht : 0 < T)
    (p : Regular P T M) (q : Regular Q T M) (s : ℝ) (hs : |s| = 1) :
    Jet (fun t => P t+s*Q t) (P 0+s*Q 0) (deriv P 0+s*deriv Q 0)
      (deriv (deriv P) 0+s*deriv (deriv Q) 0)
      (deriv (deriv (deriv P)) 0+s*deriv (deriv (deriv Q)) 0) T (2*M) := by
  apply of_chain (p := fun t => deriv P t+s*deriv Q t)
    (q := fun t => deriv (deriv P) t+s*deriv (deriv Q) t)
    (r := fun t => deriv (deriv (deriv P)) t+s*deriv (deriv (deriv Q)) t)
    (s := fun t => deriv (deriv (deriv (deriv P))) t+s*deriv (deriv (deriv (deriv Q))) t)
    ht ht.le rfl rfl rfl rfl
  · exact fun t h => (p.d0 t h).hasDerivAt.fun_add ((q.d0 t h).hasDerivAt.const_mul s)
  · exact fun t h => (p.d1 t h).hasDerivAt.fun_add ((q.d1 t h).hasDerivAt.const_mul s)
  · exact fun t h => (p.d2 t h).hasDerivAt.fun_add ((q.d2 t h).hasDerivAt.const_mul s)
  · exact fun t h => (p.d3 t h).hasDerivAt.fun_add ((q.d3 t h).hasDerivAt.const_mul s)
  · intro t h
    apply (abs_add_le _ _).trans
    rw [abs_mul,hs,one_mul]
    linarith [p.upper t h,q.upper t h]

/-- Initial data from the constraint, radial equation, and parity. -/
structure Slice (P Q : ℝ → ℝ) (d A G J T M : ℝ) : Prop where
  regP : Regular P T M
  regQ : Regular Q T M
  p0 : P 0 = 0
  p1 : deriv P 0 = -√(1-d^2)*A
  p2 : deriv (deriv P) 0 = 0
  p3 : deriv (deriv (deriv P)) 0 = J
  q0 : Q 0 = d
  q1 : deriv Q 0 = 0
  q2 : deriv (deriv Q) 0 = d*G
  q3 : deriv (deriv (deriv Q)) 0 = 0

theorem null_jets {P Q : ℝ → ℝ} {d A G J T M : ℝ}
    (ht : 0 < T) (H : Slice P Q d A G J T M) :
    Jet (fun t => P t + Q t) d (-√(1-d^2)*A) (d*G) J T (2*M) ∧
    Jet (fun t => P t - Q t) (-d) (-√(1-d^2)*A) (d*(-G)) J T (2*M) := by
  have hp := linear_jet ht H.regP H.regQ 1 abs_one
  have hm := linear_jet ht H.regP H.regQ (-1) (by norm_num)
  simp only [H.p0,H.p1,H.p2,H.p3,H.q0,H.q1,H.q2,H.q3,one_mul,neg_one_mul,
    zero_add,add_zero,neg_zero,zero_sub,← sub_eq_add_neg] at hp hm
  rw [mul_neg]
  exact ⟨hp,hm⟩

/-- Raw metric input to the observer theorem. T and M are uniform.
This structure contains no Taylor polynomials, remainders or zeros. -/
structure Metric (A : ℝ) where
  R : ℝ → ℝ → ℝ
  Rx : ℝ → ℝ → ℝ
  lapse : ℝ → ℝ → ℝ
  G : ℝ → ℝ
  J : ℝ → ℝ
  K : ℝ → ℝ
  g : ℝ
  j : ℝ
  k : ℝ
  gl : Tendsto G small (𝓝 g)
  jl : Tendsto J small (𝓝 j)
  kl : Tendsto K small (𝓝 k)
  common : ∃ T M : ℝ, 0 < T ∧ 0 ≤ M ∧ ∀ᶠ d in small,
    R d 0 = √(1-d^2) ∧ (∀ t ∈ Icc 0 T, DifferentiableAt ℝ (R d) t) ∧
    Slice (deriv (R d)) (Rx d) d A (G d) (J d) T M ∧ Lapse (lapse d) (K d) T M

namespace Metric
variable {A : ℝ} (X : Metric A)

def observer : Observer A where
  plus d t := deriv (X.R d) t + X.Rx d t
  minus d t := deriv (X.R d) t - X.Rx d t
  N := X.lapse
  G := X.G
  J := X.J
  K := X.K
  g := X.g
  j := X.j
  k := X.k
  gl := X.gl
  jl := X.jl
  kl := X.kl
  uniform := by
    obtain ⟨T,M,ht,hm,h⟩ := X.common
    refine ⟨T,2*M,ht,by positivity,?_⟩
    filter_upwards [h] with d hd
    obtain ⟨hp,hn⟩ := null_jets ht hd.2.2.1
    have hl := hd.2.2.2
    exact ⟨hp,hn,hl.start,hl.first,hl.second,hl.d0,hl.d1,hl.d2,
      fun t h => (hl.bound t h).trans (by linarith)⟩

theorem radius : X.observer.IsRadius X.R := by
  obtain ⟨T,M,ht,hm,h⟩ := X.common
  filter_upwards [h,dzero.eventually_lt_const (by linarith : 0 < T/4)] with d hd hd'
  refine ⟨hd.1,?_⟩
  intro t h
  apply (hd.2.1 t ⟨h.1,by linarith [h.2]⟩).hasDerivAt.congr_deriv
  change _ = (deriv (X.R d) t + X.Rx d t + (deriv (X.R d) t-X.Rx d t))/2
  ring

def Geometric : Prop :=
  ((fun d => X.R d 0 - X.R d (X.observer.root d) - d^2/(2*A)) =O[small] (fun d => d^4)) ∧
  ∀ᶠ d in small, (∀ t ∈ Icc 0 (4*d), 0 < X.R d t ∧ 0 < X.lapse d t) ∧
    Cnull (X.lapse d (X.observer.root d)) (X.observer.plus d (X.observer.root d))
      (X.observer.minus d (X.observer.root d)) = 1 ∧
    theta (X.R d (3*d)) (X.lapse d (3*d)) (X.observer.plus d (3*d)) < 0 ∧
    theta (X.R d (3*d)) (X.lapse d (3*d)) (X.observer.minus d (3*d)) < 0 ∧
    1 < Cnull (X.lapse d (3*d)) (X.observer.plus d (3*d)) (X.observer.minus d (3*d))

theorem geometric (ha : 1/2 < A) : X.Geometric := by
  refine ⟨X.observer.radius_loss X.radius ha,?_⟩
  filter_upwards [X.observer.trapped X.radius ha,X.observer.radius_positive X.radius ha,
    X.observer.lapse_positive,X.observer.root_spec ha] with d hd hr hl h
  exact ⟨fun t ht => ⟨hr t ht,hl t ht⟩,by simp [Cnull,h.2],hd⟩
end Metric

open King Homogeneous

/-- Raw metric version of the observer theorem. Uniform derivative
bounds are input. Taylor inequalities, signs, location, radius and
delay are conclusions. The last two equalities encode the limiting
differentiated Einstein equations, before computing the matter response. -/
theorem metric_collapse (P : Parameters) {H : ℝ} (hh : 0 < H)
    (B : Background (ratio P H)) (L : FluidPath P H)
    (E V : Metric (slope (ratio P H))) (hg : E.g = V.g) (hk : E.k = V.k)
    (radial : ∃ G : ℝ,
      E.j = G + (deriv (density P ∘ L.h) 0 - deriv (pressure P ∘ L.h) 0)/(2*density P H) ∧
      V.j = G + (deriv (moment B P H 1 0) 0 - deriv (moment B P H 0 1) 0)/(2*density P H)) :
    Conclusion (state P hh) E.observer V.observer ∧ E.Geometric ∧ V.Geometric :=
  ⟨rar_from_bounds P hh B L E.observer V.observer hg hk radial,
    E.geometric (slope_half (state P hh)),V.geometric (slope_half (state P hh))⟩

end RAR.Taylor

end
