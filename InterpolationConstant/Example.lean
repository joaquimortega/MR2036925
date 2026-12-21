/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import InterpolationConstant.Duality
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The extremal example `Z_γ = (i e^{k/γ})_{k ∈ ℤ}`

Explicit inequalities for `M(Z_γ)`, `|B_k(z_k)|` and the sums that define the characteristics. They
replace the comparison of the Blaschke product `B` with the function `F` in the paper.

## Implementation notes

* `exists_antiperiodic` merges the two averaging steps of the paper: one Cesàro limit
  (`exists_antiperiodic_aux`) gives the antiperiodicity, and the symmetrization
  `(φ₀ z + conj (φ₀ (-conj z))) / 2` then makes the function real on the imaginary axis.
* In `norm_mul_sinh_le_of_antiperiodic` the function is divided by `sin (π (ζ - δ))`
  (`exists_eq_mul_sin_of_antiperiodic`). The maximum principle (`norm_le_of_periodic_strip`) is
  applied on the strips `|im ζ| ≤ η` with `η < b`, followed by the limit `η → b`.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory InnerProductSpace UpperHalfPlane
open scoped ENNReal NNReal Topology ComplexConjugate

namespace CI

private lemma geomSeq_im (γ : ℝ) (k : ℤ) : (geomSeq γ k).im = Real.exp (k / γ) := by
  rw [geomSeq, mul_I_im, ofReal_re]

private lemma geomSeq_re (γ : ℝ) (k : ℤ) : (geomSeq γ k).re = 0 := by
  rw [geomSeq, mul_I_re, ofReal_im, neg_zero]

/-- `Z_γ` is a sequence of distinct points of the upper half-plane. -/
theorem isSequence_geomSeq {γ : ℝ} (hγ : 0 < γ) : IsSequence (geomSeq γ) := by
  refine ⟨fun j k h ↦ ?_, fun j ↦ by simp [geomSeq, Real.exp_pos, -ofReal_exp]⟩
  have h' := congrArg Complex.im h
  simp only [geomSeq, mul_I_im, ofReal_re, Real.exp_eq_exp] at h'
  exact_mod_cast (div_left_inj₀ hγ.ne').1 h'

/-- The function `sin (π γ log (-i z))`. -/
def sinLog (γ : ℝ) (z : ℂ) : ℂ := Complex.sin (Real.pi * γ * Complex.log (-I * z))

private lemma neg_I_mul_mem_slitPlane {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    -I * z ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inl (by simpa using hz))

private lemma hasDerivAt_sinLog (γ : ℝ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    HasDerivAt (sinLog γ)
      (Complex.cos (Real.pi * γ * Complex.log (-I * z)) * (Real.pi * γ * (-I / (-I * z)))) z := by
  have h : HasDerivAt (fun w : ℂ ↦ -I * w) (-I) z := by
    simpa using (hasDerivAt_id z).const_mul (-I)
  exact ((h.clog (neg_I_mul_mem_slitPlane hz)).const_mul _).csin

/-- `sin (π γ log (-i z))` is holomorphic in the upper half-plane. -/
theorem differentiableOn_sinLog (γ : ℝ) : DifferentiableOn ℂ (sinLog γ) upperHalfPlaneSet :=
  fun _ hz ↦ (hasDerivAt_sinLog γ hz).differentiableAt.differentiableWithinAt

private lemma norm_sin_le_cosh (w : ℂ) : ‖Complex.sin w‖ ≤ Real.cosh w.im := by
  rw [Complex.sin, norm_div, norm_mul, norm_I, mul_one, Complex.norm_two, Real.cosh_eq]
  gcongr
  refine (norm_sub_le _ _).trans_eq ?_
  simp [Complex.norm_exp]

/-- `|sin (π γ log (-i z))| ≤ cosh (π² γ / 2)` in the upper half-plane. -/
theorem norm_sinLog_le {γ : ℝ} (hγ : 0 < γ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ‖sinLog γ z‖ ≤ Real.cosh (Real.pi ^ 2 * γ / 2) := by
  refine (norm_sin_le_cosh _).trans (Real.cosh_le_cosh.2 ?_)
  have harg : |arg (-I * z)| ≤ Real.pi / 2 :=
    abs_arg_le_pi_div_two_iff.2 (by simpa using le_of_lt hz)
  have him : (Real.pi * γ * Complex.log (-I * z) : ℂ).im = Real.pi * γ * arg (-I * z) := by
    rw [← ofReal_mul, im_ofReal_mul, log_im]
  have hπγ : 0 < Real.pi * γ := mul_pos Real.pi_pos hγ
  rw [him, abs_mul, abs_of_pos hπγ,
    abs_of_pos (show 0 < Real.pi ^ 2 * γ / 2 by positivity)]
  calc Real.pi * γ * |arg (-I * z)| ≤ Real.pi * γ * (Real.pi / 2) := by gcongr
    _ = Real.pi ^ 2 * γ / 2 := by ring

private lemma pi_mul_log_neg_I_mul_geomSeq {γ : ℝ} (hγ : 0 < γ) (k : ℤ) :
    (Real.pi * γ * Complex.log (-I * geomSeq γ k) : ℂ) = k * Real.pi := by
  have h : -I * geomSeq γ k = (Real.exp (k / γ) : ℂ) := by
    rw [geomSeq]
    linear_combination (-(Real.exp (k / γ) : ℂ)) * I_mul_I
  rw [h, ← ofReal_log (Real.exp_pos _).le, Real.log_exp]
  have : (γ : ℂ) ≠ 0 := ofReal_ne_zero.2 hγ.ne'
  push_cast
  field_simp

/-- `sin (π γ log (-i z))` vanishes on `Z_γ`. -/
theorem sinLog_geomSeq {γ : ℝ} (hγ : 0 < γ) (k : ℤ) : sinLog γ (geomSeq γ k) = 0 := by
  rw [sinLog, pi_mul_log_neg_I_mul_geomSeq hγ, Complex.sin_int_mul_pi]

/-- At the points `z = z_k` of `Z_γ` the derivative of `S(z) = sin (π γ log (-i z))` satisfies
`Im z |S'(z)| = π γ`. -/
theorem im_mul_norm_deriv_sinLog {γ : ℝ} (hγ : 0 < γ) (k : ℤ) :
    (geomSeq γ k).im * ‖deriv (sinLog γ) (geomSeq γ k)‖ = Real.pi * γ := by
  have hz := (isSequence_geomSeq hγ).im_pos k
  have hcos : ‖Complex.cos (k * Real.pi)‖ = 1 := by
    rw [← ofReal_intCast, ← ofReal_mul, ← ofReal_cos, norm_real, Real.cos_int_mul_pi]
    simp
  have hnorm : ‖geomSeq γ k‖ = (geomSeq γ k).im := by
    simp [geomSeq, -ofReal_exp, abs_of_pos (Real.exp_pos _)]
  rw [(hasDerivAt_sinLog γ hz).deriv, pi_mul_log_neg_I_mul_geomSeq hγ, norm_mul, hcos, one_mul,
    norm_mul, norm_mul, norm_div, norm_mul, norm_neg, norm_I, one_mul, hnorm, norm_real, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hγ.le]
  field_simp

private lemma geomSeq_add (γ : ℝ) (j k : ℤ) :
    geomSeq γ (j + k) = (Real.exp (k / γ) : ℂ) * geomSeq γ j := by
  rw [geomSeq, geomSeq, ← mul_assoc, ← ofReal_mul, ← Real.exp_add]
  push_cast
  ring_nf

/-- The pseudohyperbolic distance is invariant under real dilations. -/
private lemma pdist_ofReal_mul {q : ℝ} (hq : q ≠ 0) (z w : ℂ) :
    pdist (q * z) (q * w) = pdist z w := by
  rw [pdist, pdist, map_mul, conj_ofReal, ← mul_sub, ← mul_sub,
    mul_div_mul_left _ _ (ofReal_ne_zero.2 hq)]

/-- For `Z_γ` the number `|B_k(z_k)|` does not depend on `k`. -/
theorem blaschkeAt_geomSeq (γ : ℝ) (k : ℤ) :
    blaschkeAt (geomSeq γ) k (geomSeq γ k) = blaschkeAt (geomSeq γ) 0 (geomSeq γ 0) := by
  have h : ∀ l, geomSeq γ (Equiv.addRight k l) = (Real.exp (k / γ) : ℂ) * geomSeq γ l := fun l ↦
    geomSeq_add γ l k
  simpa using blaschkeAt_apply_equiv (geomSeq γ) (Equiv.addRight k)
    (fun l m ↦ by rw [h, h, pdist_ofReal_mul (Real.exp_pos _).ne']) 0

/-- The lower bound `|B_0(z_0)| ≥ 2 π γ / cosh (π² γ / 2)` for `Z_γ`. -/
theorem div_cosh_le_blaschkeAt_geomSeq {γ : ℝ} (hγ : 0 < γ) :
    2 * Real.pi * γ / Real.cosh (Real.pi ^ 2 * γ / 2) ≤
      blaschkeAt (geomSeq γ) 0 (geomSeq γ 0) := by
  have h := two_mul_im_mul_norm_deriv_le (isSequence_geomSeq hγ) 0 (differentiableOn_sinLog γ)
    (fun z hz ↦ norm_sinLog_le hγ hz) (sinLog_geomSeq hγ)
  rw [mul_assoc, im_mul_norm_deriv_sinLog hγ, ← mul_assoc] at h
  exact (div_le_iff₀' (Real.cosh_pos _)).2 h

private lemma sum_neg_one_pow_mul_add (g : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (-1) ^ k * (g (k + 1) + g k) = g 0 - (-1) ^ n * g n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- The Cesàro means `(m + 1)⁻¹ ∑_{k ≤ m} (-1)^k f(q^k z)`, `q = e^{1/γ}`, of a solution `f` of the
problem with data `(-1)^k` on `Z_γ` have a limit point `φ` with `φ(q z) = -φ(z)` and `φ(i) = 1`. -/
private lemma exists_antiperiodic_aux {γ C : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet) (hC : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ C)
    (hfZ : ∀ k : ℤ, f (geomSeq γ k) = (-1) ^ k) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, ‖φ z‖ ≤ C) ∧
      (∀ z ∈ upperHalfPlaneSet, φ (Real.exp (1 / γ) * z) = -φ z) ∧ φ I = 1 := by
  set q : ℝ := Real.exp (1 / γ) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hmem : ∀ (k : ℕ), ∀ z ∈ upperHalfPlaneSet, (q : ℂ) ^ k * z ∈ upperHalfPlaneSet := by
    intro k z hz
    change 0 < ((q : ℂ) ^ k * z).im
    rw [← ofReal_pow, im_ofReal_mul]
    exact mul_pos (pow_pos hq0 k) hz
  set F : ℕ → ℂ → ℂ := fun m z ↦
    (∑ k ∈ Finset.range (m + 1), (-1) ^ k * f ((q : ℂ) ^ k * z)) / (m + 1) with hF
  have hm : ∀ m : ℕ, ‖(m : ℂ) + 1‖ = m + 1 := fun m ↦ by
    exact_mod_cast Complex.norm_natCast (m + 1)
  have hm0 : ∀ m : ℕ, (m : ℂ) + 1 ≠ 0 := fun m ↦ by exact_mod_cast m.succ_ne_zero
  have hFd : ∀ m, DifferentiableOn ℂ (F m) upperHalfPlaneSet := by
    intro m
    refine (DifferentiableOn.fun_sum fun k _ ↦ ?_).div_const _
    exact (hf.comp (differentiableOn_id.const_mul _) (hmem k)).const_mul _
  have hFC : ∀ m, ∀ z ∈ upperHalfPlaneSet, ‖F m z‖ ≤ C := by
    intro m z hz
    rw [hF]
    simp only [norm_div, hm]
    rw [div_le_iff₀ (by positivity)]
    refine (norm_sum_le_of_le (n := fun _ ↦ C) _ fun k _ ↦ ?_).trans_eq ?_
    · simpa using hC _ (hmem k z hz)
    · simp [mul_comm]
  have hFI : ∀ m, F m I = 1 := by
    intro m
    have h : ∀ k : ℕ, (-1 : ℂ) ^ k * f ((q : ℂ) ^ k * I) = 1 := by
      intro k
      have : (q : ℂ) ^ k * I = geomSeq γ k := by
        rw [geomSeq, hq, ← ofReal_pow, ← Real.exp_natCast_mul]
        push_cast
        ring_nf
      rw [this, hfZ, zpow_natCast, ← mul_pow]
      simp
    simp only [hF, h, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
      Nat.cast_one]
    exact div_self (hm0 m)
  have hFq : ∀ z ∈ upperHalfPlaneSet,
      Tendsto (fun m ↦ F m (q * z) + F m z) atTop (𝓝 0) := by
    intro z hz
    refine squeeze_zero_norm (a := fun m : ℕ ↦ 2 * C * (1 / ((m : ℝ) + 1))) (fun m ↦ ?_) ?_
    · have h : F m (q * z) + F m z =
          (f z - (-1) ^ (m + 1) * f ((q : ℂ) ^ (m + 1) * z)) / (m + 1) := by
        have := sum_neg_one_pow_mul_add (fun k ↦ f ((q : ℂ) ^ k * z)) (m + 1)
        simp only [pow_zero, one_mul] at this
        rw [← this]
        simp only [hF, ← add_div, ← Finset.sum_add_distrib, mul_add, pow_succ (q : ℂ), mul_assoc]
      rw [h, norm_div, hm, mul_one_div]
      gcongr
      refine (norm_sub_le _ _).trans ?_
      rw [two_mul]
      exact add_le_add (hC z hz) (by simpa using hC _ (hmem (m + 1) z hz))
    · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * C)
  obtain ⟨φ₀, σ, hσ, hd, hb, hlim⟩ := exists_subseq_tendstoLocallyUniformlyOn hFd hFC
  have hpt : ∀ z ∈ upperHalfPlaneSet, Tendsto (fun n ↦ F (σ n) z) atTop (𝓝 (φ₀ z)) :=
    fun z hz ↦ hlim.tendsto_at hz
  have hqmem : ∀ z ∈ upperHalfPlaneSet, (q : ℂ) * z ∈ upperHalfPlaneSet := fun z hz ↦ by
    simpa using hmem 1 z hz
  refine ⟨φ₀, hd, hb, fun z hz ↦ ?_, ?_⟩
  · exact eq_neg_of_add_eq_zero_left <| tendsto_nhds_unique
      ((hpt _ (hqmem z hz)).add (hpt z hz)) ((hFq z hz).comp hσ.tendsto_atTop)
  · exact tendsto_nhds_unique (hpt I I_mem_upperHalfPlaneSet)
      (by simp only [hFI, tendsto_const_nhds])

/-- Averaging: if the problem with data `(-1)^k` on `Z_γ` has a holomorphic solution `f` with
`|f| ≤ C`, then there is a holomorphic `φ` with `|φ| ≤ C`, `φ(e^{1/γ} z) = -φ(z)` and `φ(i) = 1`
that is real on the imaginary axis. -/
theorem exists_antiperiodic {γ C : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet) (hC : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ C)
    (hfZ : ∀ k : ℤ, f (geomSeq γ k) = (-1) ^ k) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, ‖φ z‖ ≤ C) ∧
      (∀ z ∈ upperHalfPlaneSet, φ (Real.exp (1 / γ) * z) = -φ z) ∧
      (∀ y : ℝ, 0 < y → (φ (y * I)).im = 0) ∧ φ I = 1 := by
  obtain ⟨φ₀, hd, hb, hanti, hφI⟩ := exists_antiperiodic_aux hf hC hfZ
  have hrefl : ∀ z ∈ upperHalfPlaneSet, -conj z ∈ upperHalfPlaneSet := fun z hz ↦ by
    simpa [upperHalfPlaneSet] using hz
  have hop : IsOpen upperHalfPlaneSet := isOpen_upperHalfPlaneSet
  refine ⟨fun z ↦ (φ₀ z + conj (φ₀ (-conj z))) / 2, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have h1 : DifferentiableAt ℂ (fun w ↦ φ₀ (-w)) (conj z) :=
      (hd.differentiableAt (hop.mem_nhds (hrefl z hz))).comp (conj z) differentiableAt_id.neg
    have h2 := h1.conj_conj
    rw [conj_conj] at h2
    exact (((hd.differentiableAt (hop.mem_nhds hz)).add h2).div_const 2).differentiableWithinAt
  · intro z hz
    rw [norm_div, Complex.norm_two, div_le_iff₀ two_pos, mul_two]
    refine (norm_add_le _ _).trans (add_le_add (hb z hz) ?_)
    rw [RCLike.norm_conj]
    exact hb _ (hrefl z hz)
  · intro z hz
    have h : -conj ((Real.exp (1 / γ) : ℂ) * z) = Real.exp (1 / γ) * -conj z := by
      rw [map_mul, conj_ofReal, mul_neg]
    simp only [h, hanti z hz, hanti _ (hrefl z hz), map_neg]
    ring
  · intro y _
    have h : -conj ((y : ℂ) * I) = y * I := by simp
    simp only [h, add_conj]
    rw [← ofReal_ofNat, ← ofReal_div, ofReal_im]
  · have h : -conj I = I := by simp
    simp only [h, hφI, map_one]
    norm_num

/-- Division by the sine: a holomorphic function `Φ` in the strip `|Im ζ| < b` with
`Φ(ζ + 1) = -Φ(ζ)` and `Φ(δ) = 0` is `Φ(ζ) = H(ζ) sin (π (ζ - δ))`, with `H` holomorphic in the
strip and of period `1`. -/
private lemma exists_eq_mul_sin_of_antiperiodic {b δ : ℝ} (hb : 0 < b) {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ {ζ | |ζ.im| < b})
    (hper : ∀ ζ, |ζ.im| < b → Φ (ζ + 1) = -Φ ζ) (h0 : Φ δ = 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {ζ | |ζ.im| < b} ∧
      (∀ ζ, |ζ.im| < b → Φ ζ = H ζ * Complex.sin (Real.pi * (ζ - δ))) ∧
      ∀ n : ℤ, ∀ ζ, |ζ.im| < b → H (ζ + n) = H ζ := by
  set V : Set ℂ := {ζ | |ζ.im| < b} with hV
  have hVo : IsOpen V := isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  set s : ℂ → ℂ := fun ζ ↦ Complex.sin (Real.pi * (ζ - δ)) with hs
  have hsd : ∀ ζ, HasDerivAt s (Complex.cos (Real.pi * (ζ - δ)) * Real.pi) ζ := fun ζ ↦ by
    simpa using (((hasDerivAt_id ζ).sub_const (δ : ℂ)).const_mul (Real.pi : ℂ)).csin
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsimple : ∀ ζ, s ζ = 0 → deriv s ζ ≠ 0 := by
    intro ζ h
    rw [(hsd ζ).deriv]
    refine mul_ne_zero (fun hc ↦ ?_) hπ
    have := Complex.sin_sq_add_cos_sq (Real.pi * (ζ - δ))
    rw [show Complex.sin (Real.pi * (ζ - δ)) = 0 from h, hc] at this
    simp at this
  have hmemV : ∀ ζ : ℂ, ∀ n : ℤ, ζ ∈ V → ζ + n ∈ V := fun ζ n h ↦ by simpa [hV] using h
  have hΦint : ∀ n : ℤ, Φ (δ + n) = 0 := by
    have hreal : ∀ n : ℤ, |((δ : ℂ) + n).im| < b := fun n ↦ by simpa using hb
    have hstep : ∀ n : ℤ, Φ (δ + (n + 1 : ℤ)) = -Φ (δ + n) := fun n ↦ by
      rw [Int.cast_add, Int.cast_one, ← add_assoc]
      exact hper _ (hreal n)
    intro n
    induction n using Int.induction_on with
    | zero => simpa using h0
    | succ n ih => rw [hstep, ih, neg_zero]
    | pred n ih =>
      have := hstep (-n - 1)
      rw [sub_add_cancel, ih] at this
      exact neg_eq_zero.1 this.symm
  have hzero : ∀ ζ ∈ V, s ζ = 0 → Φ ζ = 0 := by
    intro ζ _ h
    obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.1 h
    have : ζ = δ + n := by
      rw [mul_comm (n : ℂ)] at hn
      linear_combination mul_left_cancel₀ hπ hn
    rw [this]
    exact hΦint n
  obtain ⟨H, hHd, hH⟩ := exists_eq_mul_of_simple_zeros hVo hΦ
    (fun ζ _ ↦ (hsd ζ).differentiableAt.differentiableWithinAt) (fun ζ _ ↦ hsimple ζ) hzero
  have hsper : ∀ ζ, s (ζ + 1) = -s ζ := fun ζ ↦ by
    simp only [hs]
    rw [← Complex.sin_add_pi]
    ring_nf
  have hHc : ∀ ζ ∈ V, ContinuousAt H ζ := fun ζ h ↦
    (hHd.differentiableAt (hVo.mem_nhds h)).continuousAt
  have hH1 : ∀ ζ ∈ V, H (ζ + 1) = H ζ := by
    have hmem1 : ∀ ζ ∈ V, ζ + 1 ∈ V := fun ζ h ↦ by simpa using hmemV ζ 1 h
    have hne : ∀ ζ ∈ V, s ζ ≠ 0 → H (ζ + 1) = H ζ := by
      intro ζ h hsζ
      have h1 := hH _ (hmem1 ζ h)
      rw [hper ζ h, hH ζ h, hsper, mul_neg, neg_inj] at h1
      exact (mul_right_cancel₀ hsζ h1).symm
    intro ζ h
    by_cases hsζ : s ζ = 0
    swap
    · exact hne ζ h hsζ
    have hev : ∀ᶠ w in 𝓝[≠] ζ, H (w + 1) = H w := by
      have h2 : ∀ᶠ w in 𝓝[≠] ζ, s w ≠ 0 :=
        (hsd ζ).eventually_ne (by rw [← (hsd ζ).deriv]; exact hsimple ζ hsζ)
      filter_upwards [h2, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds h)] with w hw hwV
      exact hne w hwV hw
    have h3 : ContinuousAt (fun w ↦ H (w + 1)) ζ :=
      (hHc _ (hmem1 ζ h)).comp (f := fun w : ℂ ↦ w + 1) (by fun_prop)
    exact tendsto_nhds_unique (h3.tendsto.mono_left nhdsWithin_le_nhds)
      (((hHc ζ h).tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.symm))
  refine ⟨H, hHd, hH, fun n ζ h ↦ ?_⟩
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, hH1 _ (hmemV ζ n h), ih]
  | pred n ih =>
    have := hH1 _ (hmemV ζ (-n - 1) h)
    have e : ζ + ((-n - 1 : ℤ) : ℂ) + 1 = ζ + ((-n : ℤ) : ℂ) := by
      push_cast
      ring
    rw [e] at this
    rw [← this, ih]

/-- The maximum principle for a periodic function: if `H` is holomorphic in the strip `|Im ζ| < b`,
of period `1`, and `|H| ≤ D` on the lines `|Im ζ| = η`, `0 < η < b`, then `|H| ≤ D` for
`|Im ζ| ≤ η`. -/
private lemma norm_le_of_periodic_strip {b η D : ℝ} (hη : 0 < η) (hηb : η < b) {H : ℂ → ℂ}
    (hHd : DifferentiableOn ℂ H {ζ | |ζ.im| < b})
    (hHn : ∀ n : ℤ, ∀ ζ, |ζ.im| < b → H (ζ + n) = H ζ) (hedge : ∀ ζ : ℂ, |ζ.im| = η → ‖H ζ‖ ≤ D)
    {z : ℂ} (hz : |z.im| ≤ η) : ‖H z‖ ≤ D := by
  have hsub : ∀ ζ : ℂ, ζ.im ∈ Icc (-η) η → |ζ.im| < b := fun ζ h ↦ (abs_le.2 h).trans_lt hηb
  have hVo : IsOpen {ζ : ℂ | |ζ.im| < b} :=
    isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  have hKc : IsCompact (Icc (0 : ℝ) 1 ×ℂ Icc (-η) η) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (f := H)
    (fun ζ h ↦
      (hHd.differentiableAt (hVo.mem_nhds (hsub ζ h.2))).continuousAt.continuousWithinAt)
  have hbdd : ∀ ζ : ℂ, ζ.im ∈ Icc (-η) η → ‖H ζ‖ ≤ M := by
    intro ζ h
    have hmem : ζ + (-⌊ζ.re⌋ : ℤ) ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-η) η := by
      refine ⟨?_, by simpa using h⟩
      have := Int.floor_le ζ.re
      have := Int.lt_floor_add_one ζ.re
      simp only [mem_preimage, add_re, Int.cast_neg, neg_re, intCast_re, mem_Icc]
      constructor <;> linarith
    rw [← hHn (-⌊ζ.re⌋) ζ (hsub ζ h)]
    exact hM _ hmem
  refine PhragmenLindelof.horizontal_strip (a := -η) (b := η) ?_ ?_ (fun ζ h ↦ hedge ζ ?_)
    (fun ζ h ↦ hedge ζ ?_) (abs_le.1 hz).1 (abs_le.1 hz).2
  · refine DifferentiableOn.diffContOnCl (hHd.mono ?_)
    refine (closure_minimal (t := Complex.im ⁻¹' Icc (-η) η) (preimage_mono Ioo_subset_Icc_self)
      (isClosed_Icc.preimage Complex.continuous_im)).trans fun ζ h ↦ hsub ζ h
  · refine ⟨0, div_pos Real.pi_pos (by linarith), 0, ?_⟩
    refine Asymptotics.IsBigO.of_bound M (Eventually.filter_mono inf_le_right ?_)
    refine eventually_principal.2 fun ζ h ↦ ?_
    simpa using hbdd ζ (Ioo_subset_Icc_self h)
  · rw [h, abs_neg, abs_of_pos hη]
  · rw [h, abs_of_pos hη]

/-- An antiperiodic function in a strip that vanishes at a real point: if `Φ` is holomorphic with
`|Φ| ≤ C` in the strip `|Im ζ| < b`, `Φ(ζ + 1) = -Φ(ζ)` and `Φ(δ) = 0`, then
`|Φ(x)| sinh (π b) ≤ C` for all real `x`. -/
theorem norm_mul_sinh_le_of_antiperiodic {b C δ : ℝ} (hb : 0 < b) {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ {ζ | |ζ.im| < b}) (hC : ∀ ζ, |ζ.im| < b → ‖Φ ζ‖ ≤ C)
    (hper : ∀ ζ, |ζ.im| < b → Φ (ζ + 1) = -Φ ζ) (h0 : Φ δ = 0) (x : ℝ) :
    ‖Φ x‖ * Real.sinh (Real.pi * b) ≤ C := by
  obtain ⟨H, hHd, hH, hHn⟩ := exists_eq_mul_sin_of_antiperiodic hb hΦ hper h0
  have key : ∀ η ∈ Ioo 0 b, ‖Φ x‖ * Real.sinh (Real.pi * η) ≤ C := by
    rintro η ⟨hη, hηb⟩
    have hsinh : 0 < Real.sinh (Real.pi * η) := Real.sinh_pos_iff.2 (mul_pos Real.pi_pos hη)
    have hedge : ∀ ζ : ℂ, |ζ.im| = η → ‖H ζ‖ ≤ C / Real.sinh (Real.pi * η) := by
      intro ζ h
      have hζ : |ζ.im| < b := by rwa [h]
      have hsge : Real.sinh (Real.pi * η) ≤ ‖Complex.sin (Real.pi * (ζ - δ))‖ := by
        refine le_trans (le_of_eq ?_) (Complex.abs_sinh_im_le_norm_sin _)
        rw [im_ofReal_mul, sub_im, ofReal_im, sub_zero, Real.abs_sinh, abs_mul,
          abs_of_pos Real.pi_pos, h]
      rw [le_div_iff₀ hsinh]
      calc ‖H ζ‖ * Real.sinh (Real.pi * η) ≤
          ‖H ζ‖ * ‖Complex.sin (Real.pi * (ζ - δ))‖ := by gcongr
        _ = ‖Φ ζ‖ := by rw [hH ζ hζ, norm_mul]
        _ ≤ C := hC ζ hζ
    have hx : ‖H x‖ ≤ C / Real.sinh (Real.pi * η) :=
      norm_le_of_periodic_strip hη hηb hHd hHn hedge (by simpa using hη.le)
    have hsx : ‖Complex.sin (Real.pi * (x - δ))‖ ≤ 1 := by
      refine (norm_sin_le_cosh _).trans_eq ?_
      simp
    rw [← le_div_iff₀ hsinh, hH _ (by simpa using hb), norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hsx).trans hx
  have ht : Tendsto (fun η ↦ ‖Φ x‖ * Real.sinh (Real.pi * η)) (𝓝[<] b)
      (𝓝 (‖Φ x‖ * Real.sinh (Real.pi * b))) :=
    ((by fun_prop : Continuous fun η ↦ ‖Φ x‖ * Real.sinh (Real.pi * η)).tendsto b).mono_left
      nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hb] with η hη using key η hη

/-- The lower bound (6): `M(Z_γ) ≥ sinh (π² γ / 2)`. -/
theorem sinh_le_interpConst_geomSeq {γ : ℝ} (hγ : 0 < γ) :
    ENNReal.ofReal (Real.sinh (Real.pi ^ 2 * γ / 2)) ≤ interpConst (geomSeq γ) := by
  by_cases hM : interpConst (geomSeq γ) = ∞
  · rw [hM]
    exact le_top
  obtain ⟨f, hf, hfC, hfZ⟩ := exists_interpolation_of_interpConst_ne_top (isSequence_geomSeq hγ) hM
    (w := fun k : ℤ ↦ (-1 : ℂ) ^ k) (K := 1) (fun k ↦ by simp) zero_le_one
  rw [mul_one] at hfC
  obtain ⟨φ, hφ, hφC, hφq, hφr, hφI⟩ := exists_antiperiodic hf hfC hfZ
  set b := Real.pi * γ / 2 with hbdef
  have hb : 0 < b := by positivity
  set e : ℂ → ℂ := fun ζ ↦ I * cexp (ζ / γ) with he
  have hmem : ∀ ζ : ℂ, |ζ.im| < b → e ζ ∈ upperHalfPlaneSet := by
    intro ζ h
    change 0 < (I * cexp (ζ / γ)).im
    rw [I_mul_im, exp_re, div_ofReal_re, div_ofReal_im]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 ?_))
    rw [abs_div, abs_of_pos hγ, div_lt_iff₀ hγ]
    exact h.trans_eq (by rw [hbdef]; ring)
  set Φ : ℂ → ℂ := fun ζ ↦ φ (e ζ) with hΦdef
  have hΦd : DifferentiableOn ℂ Φ {ζ | |ζ.im| < b} :=
    hφ.comp (by fun_prop : Differentiable ℂ e).differentiableOn hmem
  have hper : ∀ ζ : ℂ, |ζ.im| < b → Φ (ζ + 1) = -Φ ζ := by
    intro ζ h
    have : e (ζ + 1) = (Real.exp (1 / γ) : ℂ) * e ζ := by
      simp only [he, add_div, Complex.exp_add, ofReal_exp, ofReal_div, ofReal_one]
      ring
    simp only [hΦdef, this]
    exact hφq _ (hmem ζ h)
  have hreal : ∀ t : ℝ, e t = (Real.exp (t / γ) : ℂ) * I := fun t ↦ by
    simp only [he, ofReal_exp, ofReal_div, mul_comm I]
  have hΦ0 : Φ (0 : ℝ) = 1 := by
    simpa [hΦdef, he] using hφI
  have hΦ1 : Φ (1 : ℝ) = -1 := by
    have := hper 0 (by simpa using hb)
    rw [zero_add] at this
    rw [ofReal_one, this, ← ofReal_zero, hΦ0]
  obtain ⟨δ, -, hδ⟩ : ∃ δ ∈ Icc (0 : ℝ) 1, (Φ δ).re = 0 := by
    have hc : ContinuousOn (fun t : ℝ ↦ (Φ t).re) (Icc 0 1) :=
      continuous_re.comp_continuousOn
        (hΦd.continuousOn.comp continuous_ofReal.continuousOn fun t _ ↦ by simpa using hb)
    exact intermediate_value_Icc' zero_le_one hc (by simp only [hΦ0, hΦ1]; simp)
  have h0 : Φ δ = 0 := by
    refine Complex.ext hδ ?_
    simp only [hΦdef, hreal]
    exact hφr _ (Real.exp_pos _)
  have h := norm_mul_sinh_le_of_antiperiodic hb hΦd (fun ζ h ↦ hφC _ (hmem ζ h)) hper h0 0
  rw [hΦ0, norm_one, one_mul, show Real.pi * b = Real.pi ^ 2 * γ / 2 by rw [hbdef]; ring] at h
  exact (ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_toReal hM)

/-- The common form of the characteristics of `Z_γ`: the inner sum does not depend on `n`. -/
private lemma iSup_tsum_geomSeq {γ : ℝ} (hγ : 0 < γ) (F : ℤ → ℤ → ℝ) (a : ℕ → ℝ)
    (hF : ∀ (n : ℤ) (k : ℕ), F n (n - k) = a k) :
    (⨆ n, ∑' j : {j // (geomSeq γ j).im ≤ (geomSeq γ n).im},
        ENNReal.ofReal (F n j) / ENNReal.ofReal (blaschkeAt (geomSeq γ) j (geomSeq γ j))) =
      (∑' k : ℕ, ENNReal.ofReal (a k)) /
        ENNReal.ofReal (blaschkeAt (geomSeq γ) 0 (geomSeq γ 0)) := by
  have hle : ∀ j n : ℤ, (geomSeq γ j).im ≤ (geomSeq γ n).im ↔ j ≤ n := fun j n ↦ by
    rw [geomSeq_im, geomSeq_im, Real.exp_le_exp, div_le_div_iff_of_pos_right hγ, Int.cast_le]
  refine (iSup_congr fun n ↦ ?_).trans (iSup_const (ι := ℤ))
  let e : ℕ ≃ {j // (geomSeq γ j).im ≤ (geomSeq γ n).im} :=
    { toFun := fun k ↦ ⟨n - k, (hle _ _).2 (by lia)⟩
      invFun := fun j ↦ (n - j.val).toNat
      left_inv := fun k ↦ by simp
      right_inv := fun j ↦ by
        have := (hle _ _).1 j.property
        exact Subtype.ext (by change n - ((n - j.val).toNat : ℤ) = j.val; lia) }
  rw [← e.tsum_eq, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun k ↦ ?_
  have he : (e k : ℤ) = n - k := rfl
  rw [he, hF, blaschkeAt_geomSeq, div_eq_mul_inv]

/-- `c_J(Z_γ, g) = (∑_{k ≥ 0} u(i e^{k/γ})) / |B_0(z_0)|`, `u` being the least harmonic majorant of
`|g|`. -/
theorem jonesConstOf_geomSeq {γ : ℝ} (hγ : 0 < γ) (u : ℂ → ℝ) :
    jonesConstOf (geomSeq γ) u =
      (∑' k : ℕ, ENNReal.ofReal (u ((Real.exp (k / γ) : ℂ) * I))) /
        ENNReal.ofReal (blaschkeAt (geomSeq γ) 0 (geomSeq γ 0)) := by
  refine iSup_tsum_geomSeq hγ (fun n j ↦ u (toI (geomSeq γ j) (geomSeq γ n)))
    (fun k ↦ u ((Real.exp (k / γ) : ℂ) * I)) fun n k ↦ congrArg u ?_
  have h : (n : ℝ) / γ = k / γ + ((n - k : ℤ) : ℝ) / γ := by
    push_cast
    ring
  rw [toI, geomSeq_re, geomSeq_im, ofReal_zero, sub_zero, geomSeq, h, Real.exp_add, ofReal_mul,
    mul_right_comm, mul_div_cancel_right₀ _ (ofReal_ne_zero.2 (Real.exp_pos _).ne')]

/-- `c_HJ(Z_γ) = (∑_{k ≥ 0} 4 / (e^{k/γ} + 1)) / |B_0(z_0)|`. -/
theorem havinJonesConst_geomSeq {γ : ℝ} (hγ : 0 < γ) :
    havinJonesConst (geomSeq γ) =
      (∑' k : ℕ, ENNReal.ofReal (4 / (Real.exp (k / γ) + 1))) /
        ENNReal.ofReal (blaschkeAt (geomSeq γ) 0 (geomSeq γ 0)) := by
  refine iSup_tsum_geomSeq hγ (fun n j ↦ 4 * (geomSeq γ j).im *
    ((geomSeq γ j).im + (geomSeq γ n).im) / ‖geomSeq γ j - conj (geomSeq γ n)‖ ^ 2)
    (fun k ↦ 4 / (Real.exp (k / γ) + 1)) fun n k ↦ ?_
  have hnorm : ∀ j : ℤ, ‖geomSeq γ j - conj (geomSeq γ n)‖ =
      Real.exp (j / γ) + Real.exp (n / γ) := fun j ↦ by
    have : geomSeq γ j - conj (geomSeq γ n) =
        ((Real.exp (j / γ) + Real.exp (n / γ) : ℝ) : ℂ) * I := by
      rw [geomSeq, geomSeq, map_mul, conj_ofReal, conj_I, ofReal_add]
      ring
    rw [this, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
  have h : (n : ℝ) / γ = k / γ + ((n - k : ℤ) : ℝ) / γ := by
    push_cast
    ring
  simp only [hnorm, geomSeq_im]
  rw [h, Real.exp_add]
  have := Real.exp_pos (((n - k : ℤ) : ℝ) / γ)
  have := Real.exp_pos ((k : ℝ) / γ)
  field_simp
  ring

/-- The Riemann sum in the computation of `c_HJ(Z_γ)`:
`4 γ log 2 ≤ ∑_{k ≥ 0} 4 / (e^{k/γ} + 1) ≤ 2 + 4 γ log 2`. -/
theorem tsum_four_div_exp_add_one {γ : ℝ} (hγ : 0 < γ) :
    ENNReal.ofReal (4 * γ * Real.log 2) ≤
        ∑' k : ℕ, ENNReal.ofReal (4 / (Real.exp (k / γ) + 1)) ∧
      ∑' k : ℕ, ENNReal.ofReal (4 / (Real.exp (k / γ) + 1)) ≤
        ENNReal.ofReal (2 + 4 * γ * Real.log 2) := by
  set h : ℝ → ℝ := fun x ↦ 4 / (Real.exp (x / γ) + 1) with hh
  set P : ℝ → ℝ := fun x ↦ -(4 * γ) * Real.log (1 + Real.exp (-x / γ)) with hP
  have h0 : ∀ x, 0 ≤ h x := fun x ↦ by positivity
  have hanti : Antitone h := fun x y hxy ↦ by
    simp only [hh]
    gcongr
  have hderiv : ∀ x, HasDerivAt P (h x) x := by
    intro x
    have h1 : HasDerivAt (fun x ↦ 1 + Real.exp (-x / γ)) (Real.exp (-x / γ) * (-1 / γ)) x :=
      (((hasDerivAt_id x).neg.div_const γ).exp).const_add 1
    refine ((h1.log (by positivity)).const_mul (-(4 * γ))).congr_deriv ?_
    have := Real.exp_pos (x / γ)
    simp only [hh, neg_div, Real.exp_neg]
    field_simp
  have hint : ∀ N : ℕ, ∫ x in (0 : ℝ)..(0 + N), h x =
      4 * γ * Real.log 2 - 4 * γ * Real.log (1 + Real.exp (-N / γ)) := by
    intro N
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      hanti.intervalIntegrable, zero_add]
    simp only [hP, neg_zero, zero_div, Real.exp_zero]
    norm_num
    ring
  have hupper : ∀ N : ℕ, ∑ k ∈ Finset.range N, h k ≤ 2 + 4 * γ * Real.log 2 := by
    intro N
    have h1 := (hanti.antitoneOn (Icc 0 (0 + N))).sum_le_integral
    rw [hint] at h1
    simp only [zero_add] at h1
    have h2 : 0 ≤ 4 * γ * Real.log (1 + Real.exp (-N / γ)) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith [Real.exp_pos (-N / γ)]))
    have h3 : h 0 = 2 := by
      simp only [hh, zero_div, Real.exp_zero]
      norm_num
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono N.le_succ)
      fun k _ _ ↦ h0 k).trans ?_
    rw [Finset.sum_range_succ', Nat.cast_zero, h3]
    linarith
  have hsum : Summable fun k : ℕ ↦ h k := summable_of_sum_range_le (fun k ↦ h0 k) hupper
  have hlower : 4 * γ * Real.log 2 ≤ ∑' k : ℕ, h k := by
    have hlim : Tendsto (fun N : ℕ ↦
        4 * γ * Real.log 2 - 4 * γ * Real.log (1 + Real.exp (-N / γ))) atTop
        (𝓝 (4 * γ * Real.log 2 - 4 * γ * Real.log (1 + 0))) := by
      refine tendsto_const_nhds.sub (Tendsto.const_mul _ (Tendsto.log ?_ (by norm_num)))
      refine tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp ?_)
      exact (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_div_const hγ
    rw [add_zero, Real.log_one, mul_zero, sub_zero] at hlim
    refine le_of_tendsto' hlim fun N ↦ ?_
    have h1 := (hanti.antitoneOn (Icc 0 (0 + N))).integral_le_sum
    rw [hint] at h1
    simp only [zero_add] at h1
    exact h1.trans (hsum.sum_le_tsum _ fun k _ ↦ h0 k)
  have heq := ENNReal.ofReal_tsum_of_nonneg (fun k : ℕ ↦ h0 k) hsum
  simp only [hh] at heq hlower hupper hsum
  rw [← heq]
  exact ⟨ENNReal.ofReal_le_ofReal hlower,
    ENNReal.ofReal_le_ofReal (Real.tsum_le_of_sum_range_le (fun k ↦ by positivity) hupper)⟩

end CI
