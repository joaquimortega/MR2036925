/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import InterpolationConstant.Majorant
public import TauCeti.Analysis.Complex.UpperHalfPlane.Outer.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Covariance

/-!
# The extremal function `g₀`

`g₀` is the outer function with `|g₀(t)| = (2π/e) t / ((1 + t²) arctan t)` on the real line, up to a
unimodular constant. It is the function `(2i / (z + i))² ψ(z) / ψ(i)` of the paper. We compute the
integral `∫₁^∞ u₀(iy) dy / y = 2π/e` of the least harmonic majorant `u₀` of `|g₀|` and bound the
corresponding Riemann sums.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory InnerProductSpace UpperHalfPlane
open scoped ENNReal NNReal Topology ComplexConjugate

namespace CI

/-- The boundary modulus `p(t) = (2π/e) t / ((1 + t²) arctan t)` of the extremal function, with
`p(0) = 2π/e`. -/
def extremalModulus (t : ℝ) : ℝ :=
  2 * Real.pi / Real.exp 1 * if t = 0 then 1 else t / ((1 + t ^ 2) * Real.arctan t)

private theorem extremalModulus_of_ne {t : ℝ} (ht : t ≠ 0) :
    extremalModulus t = 2 * Real.pi / Real.exp 1 * (t / ((1 + t ^ 2) * Real.arctan t)) := by
  simp [extremalModulus, ht]

private theorem extremalModulus_abs (t : ℝ) : extremalModulus |t| = extremalModulus t := by
  rcases abs_choice t with h | h
  · rw [h]
  rw [h]
  simp [extremalModulus, Real.arctan_neg, neg_div_neg_eq]

/-- `p(t) = (2π/e) sinc (2 arctan t)`. -/
private theorem extremalModulus_eq_sinc (t : ℝ) :
    extremalModulus t = 2 * Real.pi / Real.exp 1 * Real.sinc (2 * Real.arctan t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [extremalModulus]
  have h1 : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : Real.arctan t ≠ 0 := by simpa using ht
  have h3 : √(1 + t ^ 2) ≠ 0 := by positivity
  rw [extremalModulus_of_ne ht, Real.sinc_of_ne_zero (mul_ne_zero two_ne_zero h2),
    Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  field_simp
  rw [h1]

/-- `sin x / x` decreases on `[0, π]`, by the concavity of the sine. -/
private theorem antitoneOn_sinc : AntitoneOn Real.sinc (Icc 0 Real.pi) := by
  intro a ha b hb hab
  rcases ha.1.eq_or_lt with rfl | ha0
  · exact (Real.sinc_le_one b).trans_eq Real.sinc_zero.symm
  have hb0 : 0 < b := ha0.trans_le hab
  have h := strictConcaveOn_sin_Icc.concaveOn.2 hb ⟨le_rfl, Real.pi_pos.le⟩ (div_pos ha0 hb0).le
    (sub_nonneg.2 ((div_le_one hb0).2 hab)) (add_sub_cancel (a / b) 1)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, add_zero, div_mul_cancel₀ _ hb0.ne'] at h
  rw [Real.sinc_of_ne_zero ha0.ne', Real.sinc_of_ne_zero hb0.ne', le_div_iff₀ ha0]
  exact le_of_eq_of_le (by ring) h

/-- The boundary modulus `p` is positive. -/
theorem extremalModulus_pos (t : ℝ) : 0 < extremalModulus t := by
  rw [extremalModulus_eq_sinc]
  refine mul_pos (by positivity) (Real.sinc_pos (abs_lt.2 ⟨?_, ?_⟩))
  · linarith [Real.neg_pi_div_two_lt_arctan t]
  · linarith [Real.arctan_lt_pi_div_two t]

/-- The boundary modulus `p` is at most `p(0) = 2π/e`. -/
theorem extremalModulus_le (t : ℝ) : extremalModulus t ≤ 2 * Real.pi / Real.exp 1 := by
  rw [extremalModulus_eq_sinc]
  exact mul_le_of_le_one_right (by positivity) (Real.sinc_le_one _)

/-- The boundary modulus `p(t)` decreases with `|t|`. -/
theorem extremalModulus_le_of_abs_le {s t : ℝ} (h : |s| ≤ |t|) :
    extremalModulus t ≤ extremalModulus s := by
  rw [← extremalModulus_abs s, ← extremalModulus_abs t, extremalModulus_eq_sinc,
    extremalModulus_eq_sinc]
  have hmem : ∀ x : ℝ, 2 * Real.arctan |x| ∈ Icc 0 Real.pi := fun x ↦
    ⟨mul_nonneg zero_le_two (Real.arctan_nonneg.2 (abs_nonneg x)),
      by linarith [Real.arctan_lt_pi_div_two |x|]⟩
  exact mul_le_mul_of_nonneg_left (antitoneOn_sinc (hmem s) (hmem t)
    (mul_le_mul_of_nonneg_left (Real.arctan_strictMono.monotone h) zero_le_two)) (by positivity)

/-- The boundary modulus `p` is measurable. -/
theorem measurable_extremalModulus : Measurable extremalModulus := by
  rw [funext extremalModulus_eq_sinc]
  exact ((Real.continuous_sinc.comp (Real.continuous_arctan.const_mul 2)).const_mul _).measurable

/-- `log p` is integrable for the measure `dt / (π (1 + t²))`. -/
theorem integrable_log_extremalModulus :
    Integrable (fun t ↦ Real.log (extremalModulus t)) TauCeti.upperHalfPlanePoissonMeasure := by
  set A : ℝ := 2 * Real.pi / Real.exp 1 with hA
  have hbase : Integrable (fun t : ℝ ↦ (1 + ‖t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num)
  rw [TauCeti.integrable_upperHalfPlanePoissonMeasure_iff_integrable_smul]
  refine ((integrable_inv_one_add_sq.mul_const |Real.log A|).add
    (hbase.const_mul 4)).mono' ?_ (.of_forall fun t ↦ ?_)
  · exact ((by fun_prop : Measurable fun t : ℝ ↦ (1 + t ^ 2)⁻¹).smul
      measurable_extremalModulus.log).aestronglyMeasurable
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hlow : A * (1 + t ^ 2)⁻¹ ≤ extremalModulus t := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split_ifs with ht
    · exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg t])
    have key : 1 ≤ t / Real.arctan t := by
      rcases lt_or_gt_of_ne ht with h | h
      · rw [one_le_div_of_neg (Real.arctan_lt_zero.2 h)]
        have := Real.arctan_le_self (neg_nonneg.2 h.le)
        rw [Real.arctan_neg] at this
        linarith
      · rw [one_le_div (Real.arctan_pos.2 h)]
        exact Real.arctan_le_self h.le
    calc (1 + t ^ 2)⁻¹ = 1 * (1 + t ^ 2)⁻¹ := (one_mul _).symm
      _ ≤ t / Real.arctan t * (1 + t ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right key (by positivity)
      _ = t / ((1 + t ^ 2) * Real.arctan t) := by
        rw [div_mul_eq_div_div_swap, div_eq_mul_inv (t / Real.arctan t)]
  have hlog : |Real.log (extremalModulus t)| ≤ |Real.log A| + Real.log (1 + t ^ 2) := by
    have hup := Real.log_le_log (extremalModulus_pos t) (extremalModulus_le t)
    have hlo := Real.log_le_log (by positivity) hlow
    rw [Real.log_mul (by positivity) (by positivity), Real.log_inv] at hlo
    have h0 : 0 ≤ Real.log (1 + t ^ 2) := Real.log_nonneg (by linarith [sq_nonneg t])
    rw [← hA] at hup
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log A)]
    · linarith [le_abs_self (Real.log A)]
  have hr := Real.log_le_rpow_div h1.le (show (0 : ℝ) < 1 / 4 by norm_num)
  have hpow : (1 + t ^ 2) ^ (-(3 / 2 : ℝ) / 2) = (1 + t ^ 2)⁻¹ * (1 + t ^ 2) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add h1]
    norm_num
  rw [Pi.add_apply, Real.norm_eq_abs t, sq_abs, hpow, Real.norm_eq_abs, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.2 h1)]
  calc (1 + t ^ 2)⁻¹ * |Real.log (extremalModulus t)|
      ≤ (1 + t ^ 2)⁻¹ * (|Real.log A| + 4 * (1 + t ^ 2) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hlog.trans (by linarith)) (inv_pos.2 h1).le
    _ = _ := by ring

/-- The computation of `ψ(i)`: `∫ log p(t) / (1 + t²) dt = 0`, that is, the Poisson integral of
`log p` vanishes at `i`. -/
theorem integral_log_extremalModulus :
    ∫ t : ℝ, Real.log (extremalModulus t) / (1 + t ^ 2) = 0 := by
  set A : ℝ := 2 * Real.pi / Real.exp 1 with hA
  set F : ℝ → ℝ := fun t ↦ Real.log (extremalModulus t) / (1 + t ^ 2) with hF
  have heven : (fun t ↦ F |t|) = F := by
    funext t
    simp only [hF, extremalModulus_abs, sq_abs]
  have hhalf : ∫ t, F t = 2 * ∫ t in Ioi 0, F t := by
    conv_lhs => rw [← heven]
    exact integral_comp_abs
  have himage : Real.tan '' Ioo 0 (Real.pi / 2) = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2
    · intro ht
      exact ⟨Real.arctan t, ⟨Real.arctan_pos.2 ht, Real.arctan_lt_pi_div_two t⟩,
        Real.tan_arctan t⟩
  have hmem : ∀ x ∈ Ioo 0 (Real.pi / 2), x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    fun x hx ↦ ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have hcv : ∫ t in Ioi 0, F t =
      ∫ x in Ioo 0 (Real.pi / 2), |1 / Real.cos x ^ 2| • F (Real.tan x) := by
    rw [← himage]
    exact integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun x hx ↦ (Real.hasDerivAt_tan
        (Real.cos_pos_of_mem_Ioo (hmem x hx)).ne').hasDerivWithinAt)
      (Real.injOn_tan.mono hmem) F
  have hpt : EqOn (fun x ↦ |1 / Real.cos x ^ 2| • F (Real.tan x))
      (fun x ↦ Real.log A + Real.log (Real.sin x) + Real.log (Real.cos x) - Real.log x)
      (Ioo 0 (Real.pi / 2)) := by
    intro x hx
    have hc := Real.cos_pos_of_mem_Ioo (hmem x hx)
    have hs : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
    have ht := Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2
    have h1 : 1 + Real.tan x ^ 2 = 1 / Real.cos x ^ 2 := by
      rw [one_div, ← Real.inv_one_add_tan_sq hc.ne', inv_inv]
    have hp : extremalModulus (Real.tan x) = A * (Real.sin x * Real.cos x / x) := by
      rw [extremalModulus_of_ne ht.ne', Real.arctan_tan (hmem x hx).1 hx.2, h1,
        Real.tan_eq_sin_div_cos]
      rw [hA]
      field_simp
    have hx0 := hx.1.ne'
    have hA0 : A ≠ 0 := by positivity
    simp only [hF, smul_eq_mul]
    rw [h1, abs_of_pos (by positivity), hp, Real.log_mul hA0 (by positivity),
      Real.log_div (by positivity) hx0, Real.log_mul hs.ne' hc.ne']
    field_simp
    ring
  have h2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hcos : ∫ x in (0 : ℝ)..Real.pi / 2, Real.log (Real.cos x) =
      -Real.log 2 * Real.pi / 2 := by
    rw [← integral_log_sin_zero_pi_div_two]
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 2)
      (fun x ↦ Real.log (Real.sin x)) (Real.pi / 2)
    simp only [Real.sin_pi_div_two_sub, sub_self, sub_zero] at this
    exact this
  have hisin : IntervalIntegrable (fun x ↦ Real.log (Real.sin x)) volume 0 (Real.pi / 2) :=
    intervalIntegrable_log_sin
  have hicos : IntervalIntegrable (fun x ↦ Real.log (Real.cos x)) volume 0 (Real.pi / 2) :=
    intervalIntegrable_log_cos
  have hilog : IntervalIntegrable Real.log volume 0 (Real.pi / 2) :=
    intervalIntegral.intervalIntegrable_log'
  have hic : IntervalIntegrable (fun _ ↦ Real.log A) volume 0 (Real.pi / 2) :=
    intervalIntegrable_const
  have hval : ∫ t in Ioi 0, F t = 0 := by
    rw [hcv, setIntegral_congr_fun measurableSet_Ioo hpt, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le h2,
      intervalIntegral.integral_sub ((hic.add hisin).add hicos) hilog,
      intervalIntegral.integral_add (hic.add hisin) hicos,
      intervalIntegral.integral_add hic hisin, intervalIntegral.integral_const,
      integral_log_sin_zero_pi_div_two, hcos, integral_log, smul_eq_mul]
    have hlA : Real.log A = Real.log 2 + Real.log Real.pi - 1 := by
      rw [hA, Real.log_div (by positivity) (by positivity),
        Real.log_mul two_ne_zero Real.pi_ne_zero, Real.log_exp]
    rw [hlA, Real.log_div Real.pi_ne_zero two_ne_zero]
    ring
  rw [hhalf, hval, mul_zero]

/-- The Poisson integral of the boundary modulus `p`. It is the least harmonic majorant of `|g₀|`
(`CI.exists_isAdmissible_extremalMajorant`). -/
def extremalMajorant (z : ℂ) : ℝ :=
  ∫ t : ℝ, TauCeti.upperHalfPlanePoissonKernel z t * extremalModulus t

private theorem integrable_kernel_mul (z : ℂ) {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∀ t, ‖f t‖ ≤ 2 * Real.pi / Real.exp 1 := by
      exact fun t ↦ by
        rw [Real.norm_of_nonneg (extremalModulus_pos _).le]
        exact extremalModulus_le _) :
    Integrable fun t ↦ TauCeti.upperHalfPlanePoissonKernel z t * f t :=
  (TauCeti.isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel z).mul_bdd
    hf.aestronglyMeasurable (.of_forall hb)

/-- There is an admissible function `g₀` such that the least harmonic majorant of `|g₀|` is
`CI.extremalMajorant`: the outer function with boundary modulus `p`. -/
theorem exists_isAdmissible_extremalMajorant : ∃ g₀, IsAdmissible g₀ extremalMajorant := by
  set h : ℝ → ℝ := fun t ↦ Real.log (extremalModulus t) with hh_def
  have hh : Integrable h TauCeti.upperHalfPlanePoissonMeasure := integrable_log_extremalModulus
  have hexp : ∀ t, Real.exp (h t) = extremalModulus t := fun t ↦
    Real.exp_log (extremalModulus_pos t)
  set O : ℂ → ℂ := TauCeti.upperHalfPlaneOuter h with hO
  have hd : DifferentiableOn ℂ O upperHalfPlaneSet :=
    TauCeti.differentiableOn_upperHalfPlaneOuter hh
  have hC : ∀ z ∈ upperHalfPlaneSet, ‖O z‖ ≤ 2 * Real.pi / Real.exp 1 := fun z hz ↦ by
    have := TauCeti.norm_upperHalfPlaneOuter_le hh
      (M := Real.log (2 * Real.pi / Real.exp 1))
      (.of_forall fun t ↦ Real.log_le_log (extremalModulus_pos t) (extremalModulus_le t)) hz
    rwa [Real.exp_log (by positivity)] at this
  have hp : ∀ᵐ t : ℝ, Tendsto (fun y : ℝ ↦ ‖O (t + y * I)‖) (𝓝[>] 0)
      (𝓝 (extremalModulus t)) := by
    filter_upwards [TauCeti.ae_tendsto_nontangentialFilter_norm_upperHalfPlaneOuter hh]
      with t ht
    rw [← hexp]
    exact TauCeti.tendsto_vertical_of_tendsto_nontangentialFilter one_pos (ht 1)
  refine ⟨O, hd, ?_, isLeastHarmonicMajorant_of_bounded hd hC hp⟩
  have heven : ∀ x, h (-x) = h x := fun x ↦ by
    simp only [hh_def]
    rw [← extremalModulus_abs, abs_neg, extremalModulus_abs]
  have him := TauCeti.im_upperHalfPlaneSchwarzIntegralFun_ofReal_mul_I_eq_zero heven 1
  rw [ofReal_one, one_mul] at him
  have hre : (TauCeti.upperHalfPlaneSchwarzIntegralFun (fun x ↦ (h x : ℂ)) I).re = 0 := by
    rw [TauCeti.re_upperHalfPlaneSchwarzIntegralFun hh,
      TauCeti.re_upperHalfPlanePoissonIntegralFun (h := fun x ↦ (h x : ℂ)) hh.ofReal]
    simp only [ofReal_re, TauCeti.upperHalfPlanePoissonKernel_I]
    have : (fun x ↦ (Real.pi * (1 + x ^ 2))⁻¹ * h x) =
        fun x ↦ Real.pi⁻¹ * (h x / (1 + x ^ 2)) := by
      funext x
      rw [mul_inv]
      ring
    rw [this, integral_const_mul, integral_log_extremalModulus, mul_zero]
  have hS : TauCeti.upperHalfPlaneSchwarzIntegralFun (fun x ↦ (h x : ℂ)) I = 0 :=
    Complex.ext hre him
  rw [hO, TauCeti.upperHalfPlaneOuter_def, hS, Complex.exp_zero]

/-- The extremal majorant is nonnegative on the imaginary axis. -/
theorem extremalMajorant_mul_I_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ extremalMajorant (y * I) :=
  integral_nonneg fun t ↦ mul_nonneg
    (TauCeti.upperHalfPlanePoissonKernel_nonneg (by simpa using hy.le) t)
    (extremalModulus_pos t).le

/-- The extremal majorant is at most `2π/e` on the imaginary axis. -/
theorem extremalMajorant_mul_I_le {y : ℝ} (hy : 0 < y) :
    extremalMajorant (y * I) ≤ 2 * Real.pi / Real.exp 1 := by
  have hz : 0 < ((y : ℂ) * I).im := by simpa using hy
  refine (integral_mono (integrable_kernel_mul _ measurable_extremalModulus)
    ((TauCeti.isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel _).mul_const
      (2 * Real.pi / Real.exp 1))
    fun t ↦ mul_le_mul_of_nonneg_left (extremalModulus_le t)
      (TauCeti.upperHalfPlanePoissonKernel_nonneg hz.le t)).trans_eq ?_
  rw [integral_mul_const, TauCeti.integral_upperHalfPlanePoissonKernel hz, one_mul]

/-- `y ↦ u₀(iy)` is decreasing on `(0, ∞)`, for the extremal majorant `u₀`. -/
theorem antitoneOn_extremalMajorant_mul_I :
    AntitoneOn (fun y : ℝ ↦ extremalMajorant (y * I)) (Ioi 0) := by
  intro y hy y' hy' hyy'
  have hI : (0 : ℝ) < I.im := by simp
  have key : ∀ {a : ℝ}, 0 < a →
      Integrable (fun s ↦ TauCeti.upperHalfPlanePoissonKernel I s * extremalModulus (a * s)) ∧
      extremalMajorant (a * I) =
        ∫ s, TauCeti.upperHalfPlanePoissonKernel I s * extremalModulus (a * s) := by
    intro a ha
    refine ⟨integrable_kernel_mul _ (measurable_extremalModulus.comp (measurable_const_mul a)),
      ?_⟩
    have hsub := Measure.integral_comp_mul_left
      (fun t ↦ TauCeti.upperHalfPlanePoissonKernel (a * I) t * extremalModulus t) a
    have hk : ∀ s, TauCeti.upperHalfPlanePoissonKernel (a * I) (a * s) =
        a⁻¹ * TauCeti.upperHalfPlanePoissonKernel I s := fun s ↦ by
      simpa using TauCeti.upperHalfPlanePoissonKernel_add_mul 0 ha.ne' I s
    simp only [hk, mul_assoc] at hsub
    rw [integral_const_mul, smul_eq_mul, abs_of_pos (inv_pos.2 ha)] at hsub
    exact (mul_left_cancel₀ (inv_ne_zero ha.ne') hsub).symm
  change extremalMajorant (y' * I) ≤ extremalMajorant (y * I)
  rw [(key hy).2, (key hy').2]
  refine integral_mono (key hy').1 (key hy).1 fun s ↦ mul_le_mul_of_nonneg_left ?_
    (TauCeti.upperHalfPlanePoissonKernel_nonneg hI.le s)
  refine extremalModulus_le_of_abs_le ?_
  rw [abs_mul, abs_mul, abs_of_pos hy, abs_of_pos hy']
  exact mul_le_mul_of_nonneg_right hyy' (abs_nonneg s)

private theorem lintegral_Ioi_inv_sq_add_sq {t : ℝ} (ht : t ≠ 0) :
    ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (t ^ 2 + y ^ 2)⁻¹ =
      ENNReal.ofReal (Real.arctan t / t) := by
  wlog h : 0 < t generalizing t
  · have h' : 0 < -t := neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) ht)
    have := this (neg_ne_zero.2 ht) h'
    rwa [neg_sq, Real.arctan_neg, neg_div_neg_eq] at this
  have hsc : ∀ y : ℝ, (t ^ 2 + y ^ 2)⁻¹ = (t ^ 2)⁻¹ * (1 + (t⁻¹ * y) ^ 2)⁻¹ := fun y ↦ by
    rw [← mul_inv]
    congr 1
    field_simp
  have hint : IntegrableOn (fun y : ℝ ↦ (t ^ 2 + y ^ 2)⁻¹) (Ioi 1) := by
    simp_rw [hsc]
    exact ((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero ht)).const_mul _).integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun y ↦ by positivity)]
  congr 1
  simp_rw [hsc]
  rw [integral_const_mul,
    integral_comp_mul_left_Ioi (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) 1 (inv_pos.2 h), mul_one,
    integral_Ioi_inv_one_add_sq, Real.arctan_inv_of_pos h, sub_sub_cancel, inv_inv, smul_eq_mul]
  field_simp

/-- The value of the extremal problem at `g₀`: `∫₁^∞ u₀(iy) dy / y = 2π/e` for the extremal majorant
`u₀`. -/
theorem lintegral_extremalMajorant :
    ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (extremalMajorant (y * I) / y) =
      ENNReal.ofReal (2 * Real.pi / Real.exp 1) := by
  set A : ℝ := 2 * Real.pi / Real.exp 1 with hA
  have hstep : ∀ y ∈ Ioi (1 : ℝ), ENNReal.ofReal (extremalMajorant (y * I) / y) =
      ∫⁻ t : ℝ, ENNReal.ofReal (extremalModulus t / Real.pi) *
        ENNReal.ofReal (t ^ 2 + y ^ 2)⁻¹ := by
    intro y hy
    have hy0 : 0 < y := one_pos.trans hy
    have hz : 0 < ((y : ℂ) * I).im := by simpa using hy0
    rw [extremalMajorant, ← integral_div, ofReal_integral_eq_lintegral_ofReal
      ((integrable_kernel_mul _ measurable_extremalModulus).div_const y)
      (.of_forall fun t ↦ div_nonneg (mul_nonneg
        (TauCeti.upperHalfPlanePoissonKernel_nonneg hz.le t) (extremalModulus_pos t).le) hy0.le)]
    refine lintegral_congr fun t ↦ ?_
    rw [← ENNReal.ofReal_mul (div_nonneg (extremalModulus_pos t).le Real.pi_pos.le)]
    congr 1
    have h1 := TauCeti.upperHalfPlanePoissonKernel_add_mul_I_eq 0 y t
    rw [ofReal_zero, zero_add, sub_zero] at h1
    rw [h1]
    have := hy0.ne'
    field_simp
  have hmeas : Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal (extremalModulus q.2 / Real.pi) *
      ENNReal.ofReal (q.2 ^ 2 + q.1 ^ 2)⁻¹ :=
    (((measurable_extremalModulus.comp measurable_snd).div_const _).ennreal_ofReal).mul
      (by fun_prop)
  have hinner : ∀ᵐ t : ℝ, ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (extremalModulus t / Real.pi) *
      ENNReal.ofReal (t ^ 2 + y ^ 2)⁻¹ = ENNReal.ofReal (A / Real.pi * (1 + t ^ 2)⁻¹) := by
    filter_upwards [Measure.ae_ne volume 0] with t ht
    have h0 : 0 ≤ extremalModulus t / Real.pi :=
      div_nonneg (extremalModulus_pos t).le Real.pi_pos.le
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_inv_sq_add_sq ht,
      ← ENNReal.ofReal_mul h0]
    congr 1
    have h1 : Real.arctan t ≠ 0 := by simpa using ht
    have h2 : 1 + t ^ 2 ≠ 0 := by positivity
    rw [extremalModulus_of_ne ht, ← hA]
    field_simp
  have hint : Integrable fun t : ℝ ↦ A / Real.pi * (1 + t ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.const_mul _
  rw [setLIntegral_congr_fun measurableSet_Ioi hstep, lintegral_lintegral_swap hmeas.aemeasurable,
    lintegral_congr_ae hinner, ← ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun t ↦ by positivity),
    integral_const_mul, integral_univ_inv_one_add_sq, div_mul_cancel₀ _ Real.pi_ne_zero]

/-- An upper Riemann sum bound on the intervals `(e^{k/γ}, e^{(k+1)/γ}]`: if `0 ≤ v_k ≤ w(y)` for
`y` in the `k`-th interval, then `∑_k v_k ≤ γ ∫₁^∞ w(y) dy / y`. -/
theorem tsum_ofReal_le_lintegral_div {γ : ℝ} (hγ : 0 < γ) {v : ℕ → ℝ} {w : ℝ → ℝ}
    (hv : ∀ k, 0 ≤ v k)
    (hvw : ∀ k : ℕ, ∀ y ∈ Ioc (Real.exp (k / γ)) (Real.exp ((k + 1 : ℕ) / γ)), v k ≤ w y) :
    ∑' k, ENNReal.ofReal (v k) ≤
      ENNReal.ofReal γ * ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (w y / y) := by
  set a : ℕ → ℝ := fun k ↦ Real.exp (k / γ)
  have hpos : ∀ k, 0 < a k := fun k ↦ Real.exp_pos _
  have hmono : Monotone a := fun m n h ↦ Real.exp_le_exp.2 (by gcongr)
  have hstep : ∀ k, ENNReal.ofReal (v k) ≤
      ENNReal.ofReal γ * ∫⁻ y in Ioc (a k) (a (k + 1)), ENNReal.ofReal (w y / y) := by
    intro k
    have hint : IntegrableOn (fun y ↦ v k * y⁻¹) (Ioc (a k) (a (k + 1))) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
      exact continuousOn_const.mul
        (continuousOn_inv₀.mono fun y hy ↦ ((hpos k).trans_le hy.1).ne')
    have hval : ∫ y in Ioc (a k) (a (k + 1)), v k * y⁻¹ = v k / γ := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le (hmono k.le_succ),
        integral_inv_of_pos (hpos _) (hpos _), ← Real.exp_sub, Real.log_exp]
      push_cast
      ring
    calc ENNReal.ofReal (v k) = ENNReal.ofReal γ * ENNReal.ofReal (v k / γ) := by
          rw [← ENNReal.ofReal_mul hγ.le, mul_div_cancel₀ _ hγ.ne']
      _ ≤ _ := by
          rw [← hval, ofReal_integral_eq_lintegral_ofReal hint]
          · refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun y hy ↦
              ENNReal.ofReal_le_ofReal ?_) _
            rw [← div_eq_mul_inv]
            exact div_le_div_of_nonneg_right (hvw k y hy) ((hpos k).trans hy.1).le
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
            exact mul_nonneg (hv k) (inv_nonneg.2 ((hpos k).trans hy.1).le)
  refine (CompleteLattice.summable.tsum_le_tsum hstep CompleteLattice.summable).trans ?_
  rw [ENNReal.tsum_mul_left, ← lintegral_iUnion (fun _ ↦ measurableSet_Ioc)
    (by simpa only [Nat.succ_eq_succ, Nat.succ_eq_add_one] using
      hmono.pairwise_disjoint_on_Ioc_succ)]
  refine mul_le_mul_right (lintegral_mono_set (iUnion_subset fun k y hy ↦ ?_)) _
  exact (Real.one_le_exp (by positivity)).trans_lt hy.1

/-- The upper Riemann sum bound `∑_{k ≥ 0} u₀(i e^{k/γ}) ≤ (2π/e) (1 + γ)` for the extremal majorant
`u₀`. -/
theorem tsum_extremalMajorant_le {γ : ℝ} (hγ : 0 < γ) :
    ∑' k : ℕ, ENNReal.ofReal (extremalMajorant ((Real.exp (k / γ) : ℂ) * I)) ≤
      ENNReal.ofReal (2 * Real.pi / Real.exp 1 * (1 + γ)) := by
  have htail := tsum_ofReal_le_lintegral_div hγ
    (v := fun k ↦ extremalMajorant ((Real.exp ((k + 1 : ℕ) / γ) : ℂ) * I))
    (w := fun y ↦ extremalMajorant (y * I))
    (fun k ↦ extremalMajorant_mul_I_nonneg (Real.exp_pos _))
    fun k y hy ↦ antitoneOn_extremalMajorant_mul_I ((Real.exp_pos _).trans hy.1)
      (Real.exp_pos _) hy.2
  rw [lintegral_extremalMajorant, ← ENNReal.ofReal_mul hγ.le] at htail
  rw [tsum_eq_zero_add' CompleteLattice.summable, mul_add, mul_one,
    ENNReal.ofReal_add (by positivity) (by positivity), mul_comm _ γ]
  exact add_le_add
    (ENNReal.ofReal_le_ofReal (extremalMajorant_mul_I_le (Real.exp_pos _))) htail

end CI
