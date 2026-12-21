/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import InterpolationConstant.Sharpness
public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Cauchy
public import TauCeti.Analysis.PDE.Harnack.Planar

/-!
# The chain of inequalities (3)

The chain `c_H ≤ M ≤ e c_J ≤ e c_HJ ≤ 2 e c_H`, and the sharpness of each inequality. For the third
one we use the sequences `(i + ε k)_{k ∈ ℤ}` with `ε → 0`. -/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory InnerProductSpace UpperHalfPlane
open scoped ENNReal NNReal Topology ComplexConjugate

namespace CI

/-- **The chain of inequalities (3)**. -/
theorem chain {ι : Type*} [Countable ι] {Z : ι → ℂ} (hZ : IsSequence Z) :
    havinConst Z ≤ interpConst Z ∧
      interpConst Z ≤ ENNReal.ofReal (Real.exp 1) * jonesConst Z ∧
      ENNReal.ofReal (Real.exp 1) * jonesConst Z ≤
        ENNReal.ofReal (Real.exp 1) * havinJonesConst Z ∧
      ENNReal.ofReal (Real.exp 1) * havinJonesConst Z ≤
        2 * ENNReal.ofReal (Real.exp 1) * havinConst Z := by
  refine ⟨havinConst_le_interpConst hZ, interpConst_le_exp_mul_jonesConst hZ,
    mul_le_mul_right (jonesConst_le_havinJonesConst hZ) _, ?_⟩
  refine (mul_le_mul_right (havinJonesConst_le_two_mul_havinConst hZ) _).trans_eq ?_
  ring

/-- The horizontal sequence `(i + ε k)_{k ∈ ℤ}`. -/
def rowSeq (ε : ℝ) (k : ℤ) : ℂ := (ε * k : ℝ) + I

private lemma rowSeq_im (ε : ℝ) (k : ℤ) : (rowSeq ε k).im = 1 := by
  simp [rowSeq]

/-- `(i + ε k)_{k ∈ ℤ}` is a sequence of distinct points of the upper half-plane. -/
theorem isSequence_rowSeq {ε : ℝ} (hε : 0 < ε) : IsSequence (rowSeq ε) := by
  refine ⟨fun k l h ↦ ?_, fun k ↦ by simp [rowSeq]⟩
  have := congrArg Complex.re h
  simpa [rowSeq, hε.ne'] using this

/-- For the sequence `(i + ε k)` the number `|B_k(z_k)|` does not depend on `k`. -/
theorem blaschkeAt_rowSeq (ε : ℝ) (k : ℤ) :
    blaschkeAt (rowSeq ε) k (rowSeq ε k) = blaschkeAt (rowSeq ε) 0 (rowSeq ε 0) := by
  have h : ∀ l, rowSeq ε (Equiv.addRight k l) = rowSeq ε l + (ε * k : ℝ) := fun l ↦ by
    simp only [rowSeq, Equiv.coe_addRight]
    push_cast
    ring
  simpa using blaschkeAt_apply_equiv (rowSeq ε) (Equiv.addRight k) (fun l m ↦ by
    rw [h, h, pdist, pdist, map_add, conj_ofReal, add_sub_add_right_eq_sub,
      add_sub_add_right_eq_sub]) 0

/-- `|B_0(z_0)| > 0` for the sequence `(i + ε k)`, `ε > 0`. -/
theorem blaschkeAt_rowSeq_pos {ε : ℝ} (hε : 0 < ε) :
    0 < blaschkeAt (rowSeq ε) 0 (rowSeq ε 0) := by
  set f : ℂ → ℂ := fun z ↦ 1 - cexp (2 * Real.pi * I / ε * (z - I)) with hf
  have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 hε.ne'
  have hd : Differentiable ℂ f := by fun_prop
  have hC : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ 1 + Real.exp (2 * Real.pi / ε) := by
    intro z hz
    refine (norm_sub_le _ _).trans (add_le_add norm_one.le ?_)
    have hre : (2 * Real.pi * I / ε * (z - I)).re = 2 * Real.pi / ε * (1 - z.im) := by
      rw [show 2 * Real.pi * I / ε * (z - I) = ((2 * Real.pi / ε : ℝ) : ℂ) * (I * (z - I)) by
        push_cast; ring, re_ofReal_mul, I_mul_re, sub_im, Complex.I_im, neg_sub]
    rw [Complex.norm_exp, hre]
    refine Real.exp_le_exp.2 (mul_le_of_le_one_right (by positivity) ?_)
    have : 0 < z.im := hz
    linarith
  have h0 : ∀ k, f (rowSeq ε k) = 0 := by
    intro k
    have : 2 * Real.pi * I / ε * (rowSeq ε k - I) = k * (2 * Real.pi * I) := by
      simp only [rowSeq, add_sub_cancel_right, ofReal_mul, ofReal_intCast]
      field_simp
    simp only [hf, this, exp_int_mul_two_pi_mul_I, sub_self]
  have hz0 : rowSeq ε 0 = I := by simp [rowSeq]
  have hder : deriv f (rowSeq ε 0) = -(2 * Real.pi * I / ε) := by
    rw [hz0]
    have h := ((((hasDerivAt_id I).sub_const I).const_mul
      (2 * Real.pi * I / ε)).cexp).const_sub 1
    exact h.deriv.trans (by simp)
  have h := two_mul_im_mul_norm_deriv_le (isSequence_rowSeq hε) 0 hd.differentiableOn hC h0
  have hpos : 0 < 2 * (rowSeq ε 0).im * ‖deriv f (rowSeq ε 0)‖ := by
    rw [hder, hz0, Complex.I_im, norm_neg]
    have : (2 * Real.pi * I / ε : ℂ) ≠ 0 :=
      div_ne_zero (mul_ne_zero (by simp [Real.pi_ne_zero]) I_ne_zero) hε'
    exact mul_pos (by norm_num) (norm_pos_iff.2 this)
  exact pos_of_mul_pos_right (hpos.trans_le h) (by positivity)

/-- For the sequence `(i + ε k)`, `c_J(Z, g) = (∑_{k ∈ ℤ} u(i + ε k)) / |B_0(z_0)|`, `u` being the
least harmonic majorant of `|g|`. -/
theorem jonesConstOf_rowSeq (ε : ℝ) (u : ℂ → ℝ) :
    jonesConstOf (rowSeq ε) u = (∑' k : ℤ, ENNReal.ofReal (u (rowSeq ε k))) /
      ENNReal.ofReal (blaschkeAt (rowSeq ε) 0 (rowSeq ε 0)) := by
  have htoI : ∀ j n, toI (rowSeq ε j) (rowSeq ε n) = rowSeq ε (n - j) := fun j n ↦ by
    simp [toI, rowSeq]
    ring
  have hsum : ∀ n, ∑' j : {j // (rowSeq ε j).im ≤ (rowSeq ε n).im},
      ENNReal.ofReal (u (toI (rowSeq ε j) (rowSeq ε n))) /
        ENNReal.ofReal (blaschkeAt (rowSeq ε) j (rowSeq ε j)) =
      (∑' k : ℤ, ENNReal.ofReal (u (rowSeq ε k))) /
        ENNReal.ofReal (blaschkeAt (rowSeq ε) 0 (rowSeq ε 0)) := by
    intro n
    have huniv : ∀ j, (rowSeq ε j).im ≤ (rowSeq ε n).im := fun j ↦ by
      rw [rowSeq_im, rowSeq_im]
    rw [← (Equiv.subtypeUnivEquiv huniv).symm.tsum_eq]
    simp only [Equiv.subtypeUnivEquiv_symm_apply, htoI, blaschkeAt_rowSeq ε, div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right]
    congr 1
    exact (Equiv.subLeft n).tsum_eq fun k ↦ ENNReal.ofReal (u (rowSeq ε k))
  simp only [jonesConstOf, hsum, ciSup_const]

/-- The row sum `∑_m 8 / (ε² m² + 4) ≤ 2 + 4π / ε`, by comparison with the integral. -/
private lemma tsum_row_le {ε : ℝ} (hε : 0 < ε) :
    ∑' m : ℤ, ENNReal.ofReal (8 / (ε ^ 2 * (m : ℝ) ^ 2 + 4)) ≤
      ENNReal.ofReal (2 + 4 * Real.pi / ε) := by
  set f : ℝ → ℝ := fun x ↦ 8 / (ε ^ 2 * x ^ 2 + 4) with hf
  have hanti : AntitoneOn f (Ici 0) := fun x hx y _ hxy ↦ by
    have : 0 ≤ x := hx
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
  have hint : ∀ N : ℝ, ∫ x in (0 : ℝ)..N, f x ≤ 2 * Real.pi / ε := by
    intro N
    have h : ∫ x in (0 : ℝ)..N, f x = 4 / ε * Real.arctan (ε / 2 * N) := by
      have e : f = fun x ↦ 2 * (1 + (ε / 2 * x) ^ 2)⁻¹ := by
        funext x
        simp only [hf]
        field_simp
        ring
      rw [e, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun x ↦ (1 + x ^ 2)⁻¹) (by positivity),
        integral_inv_one_add_sq, mul_zero, Real.arctan_zero, sub_zero, smul_eq_mul]
      field_simp
      ring
    rw [h]
    refine (mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two _).le
      (by positivity)).trans_eq ?_
    ring
  have htail : ∑' n : ℕ, ENNReal.ofReal (f (n + 1 : ℕ)) ≤ ENNReal.ofReal (2 * Real.pi / ε) := by
    refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hint N))
    have h := AntitoneOn.sum_le_integral (x₀ := (0 : ℝ)) (a := N) (f := f)
      (hanti.mono Icc_subset_Ici_self)
    simpa only [zero_add] using h
  rw [tsum_of_nat_of_neg_add_one (f := fun m : ℤ ↦ ENNReal.ofReal (8 / (ε ^ 2 * (m : ℝ) ^ 2 + 4)))
    CompleteLattice.summable CompleteLattice.summable,
    tsum_eq_zero_add' CompleteLattice.summable]
  have h1 : ∀ n : ℕ, ENNReal.ofReal (8 / (ε ^ 2 * (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2 + 4)) =
      ENNReal.ofReal (f (n + 1 : ℕ)) := fun n ↦ by rw [Int.cast_natCast]
  have h2 : ∀ n : ℕ, ENNReal.ofReal (8 / (ε ^ 2 * ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2 + 4)) =
      ENNReal.ofReal (f (n + 1 : ℕ)) := fun n ↦ by
    simp only [hf]
    push_cast
    ring_nf
  have h0 : ENNReal.ofReal (8 / (ε ^ 2 * (((0 : ℕ) : ℤ) : ℝ) ^ 2 + 4)) = ENNReal.ofReal 2 := by
    norm_num
  rw [h0, tsum_congr h1, tsum_congr h2]
  refine (add_le_add (add_le_add le_rfl htail) htail).trans_eq ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- For the sequence `(i + ε k)`, `c_HJ(Z) ≤ (2 + 4π/ε) / |B_0(z_0)|`. -/
theorem havinJonesConst_rowSeq_le {ε : ℝ} (hε : 0 < ε) :
    havinJonesConst (rowSeq ε) ≤ ENNReal.ofReal (2 + 4 * Real.pi / ε) /
      ENNReal.ofReal (blaschkeAt (rowSeq ε) 0 (rowSeq ε 0)) := by
  have hterm : ∀ j n : ℤ, 4 * (rowSeq ε j).im * ((rowSeq ε j).im + (rowSeq ε n).im) /
      ‖rowSeq ε j - conj (rowSeq ε n)‖ ^ 2 = 8 / (ε ^ 2 * ((j - n : ℤ) : ℝ) ^ 2 + 4) := by
    intro j n
    rw [rowSeq_im, rowSeq_im, ← normSq_eq_norm_sq, normSq_apply]
    simp [rowSeq]
    ring
  refine iSup_le fun n ↦ ?_
  simp only [hterm, blaschkeAt_rowSeq ε, div_eq_mul_inv (ENNReal.ofReal (8 / _))]
  rw [ENNReal.tsum_mul_right, ← div_eq_mul_inv]
  refine ENNReal.div_le_div_right ?_ _
  refine (tsum_comp_le_tsum_of_injective Subtype.val_injective
    fun j : ℤ ↦ ENNReal.ofReal (8 / (ε ^ 2 * ((j - n : ℤ) : ℝ) ^ 2 + 4))).trans ?_
  refine le_of_eq_of_le ?_ (tsum_row_le hε)
  exact (Equiv.subRight n).tsum_eq fun m : ℤ ↦ ENNReal.ofReal (8 / (ε ^ 2 * (m : ℝ) ^ 2 + 4))

/-- A nonnegative harmonic function with finite integral on the line `Im z = 1` has the same
integral on every horizontal line, and is bounded by it divided by `π Im z`. -/
private lemma lintegral_line_eq {u : ℂ → ℝ} (hu : HarmonicOnNhd u upperHalfPlaneSet)
    (h0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ u z) (hfin : ∫⁻ x : ℝ, ENNReal.ofReal (u (x + I)) ≠ ∞) :
    (∀ y : ℝ, 0 < y → ∫⁻ x : ℝ, ENNReal.ofReal (u (x + y * I)) =
        ∫⁻ x : ℝ, ENNReal.ofReal (u (x + I))) ∧
      ∀ z ∈ upperHalfPlaneSet,
        u z ≤ (∫⁻ x : ℝ, ENNReal.ofReal (u (x + I))).toReal / (Real.pi * z.im) := by
  obtain ⟨c, ν, hc, hν, hrep⟩ :=
    TauCeti.exists_eq_mul_im_add_upperHalfPlanePoissonIntegral hu h0
  have := hν.isFiniteMeasureOnCompacts
  have hmem : ∀ (x : ℝ) {y : ℝ}, 0 < y → (x : ℂ) + y * I ∈ upperHalfPlaneSet :=
    fun x _ hy ↦ TauCeti.add_mul_I_mem_upperHalfPlaneSet x hy
  have hline : ∀ y : ℝ, 0 < y → ∫⁻ x : ℝ, ENNReal.ofReal (u (x + y * I)) =
      ENNReal.ofReal (c * y) * ∞ + ν univ := by
    intro y hy
    have hsplit : ∀ x : ℝ, ENNReal.ofReal (u (x + y * I)) = ENNReal.ofReal (c * y) +
        ∫⁻ t, ENNReal.ofReal (TauCeti.upperHalfPlanePoissonKernel (x + y * I) t) ∂ν := by
      intro x
      have him : ((x : ℂ) + y * I).im = y := by simp
      rw [hrep _ (hmem x hy), him, ENNReal.ofReal_add (by positivity),
        TauCeti.ofReal_upperHalfPlanePoissonIntegral hν,
        TauCeti.upperHalfPlanePoissonLIntegral_def]
      rw [TauCeti.upperHalfPlanePoissonIntegral_def]
      exact integral_nonneg fun t ↦
        TauCeti.upperHalfPlanePoissonKernel_nonneg (by rw [him]; exact hy.le) t
    have hmeas : Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal (TauCeti.upperHalfPlanePoissonKernel (p.1 + y * I) p.2) :=
      (TauCeti.measurable_uncurry_upperHalfPlanePoissonKernel.comp
        (f := fun p : ℝ × ℝ ↦ ((p.1 : ℂ) + y * I, p.2)) (by fun_prop)).ennreal_ofReal
    have hone : ∀ t : ℝ,
        ∫⁻ x : ℝ, ENNReal.ofReal (TauCeti.upperHalfPlanePoissonKernel (x + y * I) t) = 1 := by
      intro t
      have h1 := TauCeti.integral_upperHalfPlanePoissonKernel_add_mul_I hy t
      rw [← ofReal_integral_eq_lintegral_ofReal, h1, ENNReal.ofReal_one]
      · exact .of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
      · exact .of_forall fun x ↦
          TauCeti.upperHalfPlanePoissonKernel_nonneg (by simpa using hy.le) t
    simp only [hsplit]
    rw [lintegral_add_left measurable_const, lintegral_const, Real.volume_univ,
      lintegral_lintegral_swap hmeas.aemeasurable]
    simp only [hone, lintegral_const, one_mul]
  have hc0 : c = 0 := by
    refine le_antisymm (not_lt.1 fun hcpos ↦ hfin ?_) hc
    have h := hline 1 one_pos
    rw [ofReal_one, one_mul, mul_one,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hcpos).ne', top_add] at h
    exact h
  have hconst : ∀ y : ℝ, 0 < y → ∫⁻ x : ℝ, ENNReal.ofReal (u (x + y * I)) = ν univ := by
    intro y hy
    rw [hline y hy, hc0, zero_mul, ENNReal.ofReal_zero, zero_mul, zero_add]
  have hm : ∫⁻ x : ℝ, ENNReal.ofReal (u (x + I)) = ν univ := by
    simpa only [ofReal_one, one_mul] using hconst 1 one_pos
  refine ⟨fun y hy ↦ (hconst y hy).trans hm.symm, fun z hz ↦ ?_⟩
  have hz' : 0 < z.im := hz
  have : IsFiniteMeasure ν := ⟨(hm ▸ hfin.lt_top : ν univ < ∞)⟩
  have hker : ∀ t : ℝ, TauCeti.upperHalfPlanePoissonKernel z t ≤ (Real.pi * z.im)⁻¹ := by
    intro t
    have hsq : z.im ^ 2 ≤ normSq ((t : ℂ) - z) := by
      rw [normSq_apply]
      simp only [sub_re, ofReal_re, sub_im, ofReal_im, zero_sub]
      nlinarith [mul_self_nonneg (t - z.re)]
    rw [TauCeti.upperHalfPlanePoissonKernel_eq]
    refine (div_le_div_of_nonneg_left hz'.le (by positivity)
      (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le)).trans_eq ?_
    field_simp
  rw [hm, hrep z hz, hc0, zero_mul, zero_add, TauCeti.upperHalfPlanePoissonIntegral_def]
  refine (integral_mono (hν.integrable_upperHalfPlanePoissonKernel z)
    (integrable_const _) hker).trans_eq ?_
  rw [integral_const, smul_eq_mul, div_eq_mul_inv, measureReal_def]

/-- If `f` is integrable on the line and `∫ f(x) / (x + iR) dx = 0` for all `R > 0`, then `∫ f = 0`.
-/
private lemma integral_eq_zero_of_integral_div_add_mul_I {f : ℝ → ℂ} (hf : Integrable f)
    (h : ∀ R : ℝ, 0 < R → ∫ x : ℝ, f x / (x + R * I) = 0) : ∫ x, f x = 0 := by
  have hlim : Tendsto (fun R : ℝ ↦ ∫ x : ℝ, R * I * (f x / (x + R * I))) atTop
      (𝓝 (∫ x, f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖) ?_ ?_ hf.norm ?_
    · refine .of_forall fun R ↦ ?_
      have := hf.aestronglyMeasurable.aemeasurable
      exact AEMeasurable.aestronglyMeasurable (by fun_prop)
    · filter_upwards [eventually_gt_atTop 0] with R hR
      refine .of_forall fun x ↦ ?_
      have hle : R ≤ ‖(x : ℂ) + R * I‖ := by
        refine le_trans ?_ (abs_im_le_norm _)
        simp [abs_of_pos hR]
      rw [norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hR.le, norm_div,
        mul_div_assoc', div_le_iff₀ (hR.trans_le hle), mul_comm ‖f x‖]
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    · refine .of_forall fun x ↦ ?_
      have h1 : Tendsto (fun R : ℝ ↦ f x / (1 + x * ((R⁻¹ : ℝ) : ℂ) * (-I))) atTop
          (𝓝 (f x / (1 + x * ((0 : ℝ) : ℂ) * (-I)))) := by
        refine tendsto_const_nhds.div ?_ (by simp)
        exact (((continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).const_mul
          (x : ℂ)).mul_const (-I) |>.const_add 1
      rw [ofReal_zero, mul_zero, zero_mul, add_zero, div_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with R hR
      have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
      have : (x : ℂ) + R * I ≠ 0 := fun h0 ↦ hR.ne' (by simpa using congrArg Complex.im h0)
      have e : 1 + x * ((R⁻¹ : ℝ) : ℂ) * (-I) = ((x : ℂ) + R * I) / (R * I) := by
        push_cast
        field_simp
        ring_nf
        rw [I_sq]
        ring
      rw [e, div_div_eq_mul_div]
      ring
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [integral_const_mul, h R hR, mul_zero]

/-- If `|k| ≤ S` in the upper half-plane and `∫ |k(x + iy)| dx ≤ m < ∞` for all `y > 0`, then
`k ∈ H²`: `∫ |k(x + iy)|² dx ≤ S m`. -/
private lemma memUpperHalfPlaneHardy_two_of_lintegral_le {k : ℂ → ℂ} {S : ℝ} {m : ℝ≥0∞}
    (hkd : DifferentiableOn ℂ k upperHalfPlaneSet) (hS : ∀ z ∈ upperHalfPlaneSet, ‖k z‖ ≤ S)
    (hm : m ≠ ∞) (hL1 : ∀ y : ℝ, 0 < y → ∫⁻ x : ℝ, ‖k (x + y * I)‖ₑ ≤ m) :
    TauCeti.MemUpperHalfPlaneHardy 2 k := by
  refine .of_eLpNorm_le (C := (ENNReal.ofReal S * m) ^ (1 / 2 : ℝ)) hkd
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm))
    fun y hy ↦ ?_
  have hmem : ∀ x : ℝ, (x : ℂ) + y * I ∈ upperHalfPlaneSet := fun x ↦
    TauCeti.add_mul_I_mem_upperHalfPlaneSet x hy
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ k (x + y * I)) volume :=
    (hkd.continuousOn.comp_continuous (by fun_prop) hmem).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  refine le_trans ?_ (mul_le_mul_right (hL1 y hy) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  rw [ENNReal.rpow_two, sq]
  refine mul_le_mul_left ?_ _
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hS _ (hmem x))

/-- The point bound at `i + iδ`, `δ > 0`: `4π |g(i + iδ)| ≤ ∫ u(x + i) dx` if `u` is a harmonic
majorant of `|g|` and the integral is finite. -/
private lemma four_pi_mul_norm_le {g : ℂ → ℂ} {u : ℂ → ℝ}
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hu : HarmonicOnNhd u upperHalfPlaneSet)
    (hgu : ∀ z ∈ upperHalfPlaneSet, ‖g z‖ ≤ u z)
    (hfin : ∫⁻ x : ℝ, ENNReal.ofReal (u (x + I)) ≠ ∞) {δ : ℝ} (hδ : 0 < δ) :
    4 * Real.pi * ‖g (I + δ * I)‖ ≤ (∫⁻ x : ℝ, ENNReal.ofReal (u (x + I))).toReal := by
  have h0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ u z := fun z hz ↦ (norm_nonneg _).trans (hgu z hz)
  obtain ⟨hline, hbound⟩ := lintegral_line_eq hu h0 hfin
  set m := ∫⁻ x : ℝ, ENNReal.ofReal (u (x + I))
  set k : ℂ → ℂ := fun z ↦ g (z + δ * I) with hk
  have hmem : ∀ z : ℂ, 0 ≤ z.im → z + δ * I ∈ upperHalfPlaneSet := fun z hz ↦ by
    simp only [upperHalfPlaneSet, mem_ofPred_eq, add_im, mul_I_im, ofReal_re]
    linarith
  have hkd : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ k z := fun z hz ↦ by
    have h : DifferentiableAt ℂ g (z + δ * I) :=
      hg.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds (hmem z hz))
    exact h.comp z (differentiableAt_id.add_const _)
  have hS : ∀ z : ℂ, 0 ≤ z.im → ‖k z‖ ≤ m.toReal / (Real.pi * δ) := by
    intro z hz
    refine (hgu _ (hmem z hz)).trans ((hbound _ (hmem z hz)).trans ?_)
    refine div_le_div_of_nonneg_left ENNReal.toReal_nonneg (by positivity)
      (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
    simpa using hz
  have hL1 : ∀ y : ℝ, 0 ≤ y → ∫⁻ x : ℝ, ‖k (x + y * I)‖ₑ ≤ m := by
    intro y hy
    refine le_of_le_of_eq (lintegral_mono fun x ↦ ?_) (hline (y + δ) (by positivity))
    have e : (x : ℂ) + y * I + δ * I = x + ((y + δ : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hk, e]
    exact hgu _ (by simp only [upperHalfPlaneSet, mem_ofPred_eq, add_im, ofReal_im, mul_I_im,
      ofReal_re, zero_add]; positivity)
  have hH : TauCeti.MemUpperHalfPlaneHardy 2 k :=
    memUpperHalfPlaneHardy_two_of_lintegral_le
      (fun z hz ↦ (hkd z (le_of_lt hz)).differentiableWithinAt) (fun z hz ↦ hS z (le_of_lt hz))
      hfin fun y hy ↦ hL1 y hy.le
  set f : ℝ → ℂ := fun x ↦ k x with hf
  have hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ k (x + y * I)) (𝓝[>] 0) (𝓝 (f x)) := by
    refine .of_forall fun x ↦ tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hc : ContinuousAt (fun y : ℝ ↦ (x : ℂ) + y * I) 0 := by fun_prop
    have h := ContinuousAt.comp_of_eq (hkd x (by simp)).continuousAt hc (by simp)
    simpa [ContinuousAt, Function.comp_def, hf] using h
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x ↦
    (hkd x (by simp)).continuousAt.comp continuous_ofReal.continuousAt
  have hfL : ∫⁻ x : ℝ, ‖f x‖ₑ ≤ m := by
    simpa only [ofReal_zero, zero_mul, add_zero] using hL1 0 le_rfl
  have hfi : Integrable f := ⟨hfc.aestronglyMeasurable, hfL.trans_lt hfin.lt_top⟩
  have hzero : ∫ x, f x = 0 := by
    refine integral_eq_zero_of_integral_div_add_mul_I hfi fun R hR ↦ ?_
    have h := hH.integral_div_ofReal_sub_conj_eq_zero hlim (z := R * I) (by simpa using hR)
    simpa only [map_mul, conj_ofReal, conj_I, mul_neg, sub_neg_eq_add] using h
  have hxI : ∀ x : ℝ, (x : ℂ) - I ≠ 0 := fun x h ↦ by
    simpa using congrArg Complex.im h
  have hunit : ∀ x : ℝ, ‖((x : ℂ) + I) / (x - I)‖ = 1 := fun x ↦ by
    have : (x : ℂ) + I = conj ((x : ℂ) - I) := by simp
    rw [norm_div, this, RCLike.norm_conj, div_self (norm_ne_zero_iff.2 (hxI x))]
  have hfdiv : Integrable fun x : ℝ ↦ f x / (x - I) := by
    refine hfi.norm.mono' (hfc.div (by fun_prop) hxI).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    have h1 : 1 ≤ ‖(x : ℂ) - I‖ := le_trans (by simp) (abs_im_le_norm _)
    rw [norm_div]
    exact div_le_self (norm_nonneg _) h1
  have hcauchy := hH.eq_integral_div_ofReal_sub hlim (z := I) (by simp)
  have hint : ∫ x : ℝ, f x * (((x : ℂ) + I) / (x - I)) = -4 * Real.pi * k I := by
    have e : ∀ x : ℝ, f x * (((x : ℂ) + I) / (x - I)) = f x + 2 * I * (f x / (x - I)) := by
      intro x
      have := hxI x
      field_simp
      ring
    simp only [e]
    rw [integral_add hfi (hfdiv.const_mul _), integral_const_mul, hzero, zero_add, hcauchy]
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
    rw [I_sq]
    ring
  have h := norm_integral_le_integral_norm (μ := volume) fun x : ℝ ↦
    f x * (((x : ℂ) + I) / (x - I))
  simp only [norm_mul, hunit, mul_one] at h
  rw [hint, norm_mul, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    RCLike.norm_ofNat, integral_norm_eq_lintegral_eNorm hfi.aestronglyMeasurable] at h
  exact h.trans (ENNReal.toReal_mono hfin hfL)

/-- The point bound for `H¹`: if `u` is harmonic, `u ≥ |g|` and `g(i) = 1`, then the integral of
`u` on the line `Im z = 1` is at least `4π`. -/
theorem four_pi_le_lintegral {g : ℂ → ℂ} {u : ℂ → ℝ}
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hu : HarmonicOnNhd u upperHalfPlaneSet)
    (hgu : ∀ z ∈ upperHalfPlaneSet, ‖g z‖ ≤ u z) (hgI : g I = 1) :
    ENNReal.ofReal (4 * Real.pi) ≤ ∫⁻ x : ℝ, ENNReal.ofReal (u (x + I)) := by
  rcases eq_or_ne (∫⁻ x : ℝ, ENNReal.ofReal (u (x + I))) ∞ with hfin | hfin
  · rw [hfin]
    exact le_top
  refine ENNReal.ofReal_le_of_le_toReal ?_
  have hlim : Tendsto (fun δ : ℝ ↦ 4 * Real.pi * ‖g (I + δ * I)‖) (𝓝[>] 0)
      (𝓝 (4 * Real.pi)) := by
    have hc : ContinuousAt g I :=
      (hg.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds I_mem_upperHalfPlaneSet)).continuousAt
    have hd : ContinuousAt (fun δ : ℝ ↦ I + δ * I) 0 := by fun_prop
    have h := ((ContinuousAt.comp_of_eq hc hd (by simp)).norm.const_mul (4 * Real.pi))
    have h' := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [hgI] using h'
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact four_pi_mul_norm_le hg hu hgu hfin hδ

/-- A Riemann sum bound by Harnack's inequality:
`∫ u(x + i) dx ≤ ε (1 + ε) / (1 - ε) ∑_{k ∈ ℤ} u(i + ε k)` for `u ≥ 0` harmonic in the upper
half-plane and `0 < ε < 1`. -/
theorem lintegral_le_tsum_rowSeq {u : ℂ → ℝ} (hu : HarmonicOnNhd u upperHalfPlaneSet)
    (h0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ u z) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∫⁻ x : ℝ, ENNReal.ofReal (u (x + I)) ≤
      ENNReal.ofReal (ε * (1 + ε) / (1 - ε)) * ∑' k : ℤ, ENNReal.ofReal (u (rowSeq ε k)) := by
  have h1ε : 0 < 1 - ε := by linarith
  have hcell : ∀ k : ℤ, ∫⁻ x in Ico (k • ε) ((k + 1) • ε), ENNReal.ofReal (u (x + I)) ≤
      ENNReal.ofReal (ε * (1 + ε) / (1 - ε)) * ENNReal.ofReal (u (rowSeq ε k)) := by
    intro k
    have hball : Metric.ball (rowSeq ε k) 1 ⊆ upperHalfPlaneSet := by
      intro z hz
      have h := (abs_im_le_norm (z - rowSeq ε k)).trans_lt (mem_ball_iff_norm.1 hz)
      rw [sub_im, rowSeq_im, abs_lt] at h
      change 0 < z.im
      linarith [h.1]
    have hle : ∀ x ∈ Ico (k • ε) ((k + 1) • ε),
        ENNReal.ofReal (u (x + I)) ≤
          ENNReal.ofReal ((1 + ε) / (1 - ε) * u (rowSeq ε k)) := by
      intro x hx
      simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, mem_Ico] at hx
      have hn : ‖(x : ℂ) + I - rowSeq ε k‖ = x - ε * k := by
        rw [rowSeq, add_sub_add_right_eq_sub, ← ofReal_sub, norm_real, Real.norm_of_nonneg]
        linarith [hx.1]
      have : x - ε * k ≤ ε := by linarith [hx.2]
      have : 0 ≤ x - ε * k := by linarith [hx.1]
      have hw : (x : ℂ) + I ∈ Metric.ball (rowSeq ε k) 1 := by
        rw [mem_ball_iff_norm, hn]
        linarith
      have h := ((hu.mono hball).harnack_inequality_center (fun z hz ↦ h0 z (hball hz)) hw).2
      rw [hn] at h
      refine ENNReal.ofReal_le_ofReal (h.trans (mul_le_mul_of_nonneg_right ?_ ?_))
      · exact div_le_div₀ (by positivity) (by linarith) h1ε (by linarith)
      · exact h0 _ (hball (Metric.mem_ball_self one_pos))
    refine (setLIntegral_mono' measurableSet_Ico hle).trans_eq ?_
    rw [setLIntegral_const, Real.volume_Ico]
    have e : (k + 1) • ε - k • ε = ε := by
      rw [add_smul, one_smul, add_sub_cancel_left]
    rw [e, ← ENNReal.ofReal_mul' hε.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [← setLIntegral_univ, ← iUnion_Ico_zsmul hε,
    lintegral_iUnion (fun _ ↦ measurableSet_Ico) (pairwise_disjoint_Ico_zsmul ε),
    ← ENNReal.tsum_mul_left]
  exact Summable.tsum_le_tsum hcell CompleteLattice.summable CompleteLattice.summable

/-- For the sequence `(i + ε k)`, `0 < ε < 1`, `c_J(Z) ≥ (4π/ε) (1 - ε) / (1 + ε) / |B_0(z_0)|`. -/
theorem le_jonesConst_rowSeq {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ENNReal.ofReal (4 * Real.pi / ε * ((1 - ε) / (1 + ε))) /
      ENNReal.ofReal (blaschkeAt (rowSeq ε) 0 (rowSeq ε 0)) ≤ jonesConst (rowSeq ε) := by
  refine le_iInf fun g ↦ le_iInf fun u ↦ le_iInf fun hg ↦ ?_
  rw [jonesConstOf_rowSeq]
  refine ENNReal.div_le_div_right ?_ _
  have : 0 < 1 - ε := by linarith
  have h0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ u z := fun _ hz ↦ hg.isLeast.nonneg hz
  have h := (four_pi_le_lintegral hg.differentiableOn hg.isLeast.harmonic hg.isLeast.norm_le
    hg.map_I).trans (lintegral_le_tsum_rowSeq hg.isLeast.harmonic h0 hε hε1)
  have hc : 0 < ε * (1 + ε) / (1 - ε) := by positivity
  have e : 4 * Real.pi / ε * ((1 - ε) / (1 + ε)) =
      4 * Real.pi / (ε * (1 + ε) / (1 - ε)) := by
    field_simp
  rw [e, ENNReal.ofReal_div_of_pos hc]
  exact ENNReal.div_le_of_le_mul' h

/-- The constant in `c_J ≤ k c_HJ` is at least `1`, from the sequences `(i + ε k)`. -/
private lemma one_le_of_jonesConst_le {k : ℝ≥0∞}
    (hk : ∀ (ι : Type) [Countable ι] (Z : ι → ℂ), IsSequence Z →
      jonesConst Z ≤ k * havinJonesConst Z) : 1 ≤ k := by
  rcases eq_or_ne k ∞ with rfl | hktop
  · exact le_top
  rw [← ENNReal.ofReal_toReal hktop, ENNReal.one_le_ofReal]
  set K := k.toReal with hK
  have := Real.pi_pos
  have hcont : ContinuousAt (fun ε : ℝ ↦ K * (1 + ε / (2 * Real.pi)) * (1 + ε) / (1 - ε)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have hlim : Tendsto (fun ε : ℝ ↦ K * (1 + ε / (2 * Real.pi)) * (1 + ε) / (1 - ε)) (𝓝[>] 0)
      (𝓝 K) := by
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
  obtain ⟨hε0, hε1⟩ := hε
  have h1ε : 0 < 1 - ε := by linarith
  have hb := blaschkeAt_rowSeq_pos hε0
  have h := (le_jonesConst_rowSeq hε0 hε1).trans
    ((hk ℤ (rowSeq ε) (isSequence_rowSeq hε0)).trans
      (mul_le_mul_right (havinJonesConst_rowSeq_le hε0) k))
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hb).ne' ENNReal.ofReal_ne_top, mul_assoc,
    ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 hb).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_toReal hktop, ← hK, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (by positivity))] at h
  have e1 : 4 * Real.pi / ε * ((1 - ε) / (1 + ε)) =
      4 * Real.pi / ε * (1 - ε) / (1 + ε) := by ring
  have e2 : K * (2 + 4 * Real.pi / ε) = 4 * Real.pi / ε * (K * (1 + ε / (2 * Real.pi))) := by
    field_simp
    ring
  rw [e1, e2, div_le_iff₀ (by positivity), mul_assoc] at h
  rw [le_div_iff₀ h1ε]
  rw [one_mul]
  exact le_of_mul_le_mul_left h (show 0 < 4 * Real.pi / ε by positivity)

/-- **Each inequality of (3) is sharp**: `1` is the smallest `k` with `c_H ≤ k M` and with `c_J ≤ k
c_HJ`, and `2` is the smallest `k` with `c_HJ ≤ k c_H`, for every sequence. (For `M ≤ e c_J` this
is `CI.theorem1`.) -/
theorem chain_sharp :
    IsLeast {k : ℝ≥0∞ | ∀ (ι : Type) [Countable ι] (Z : ι → ℂ), IsSequence Z →
        havinConst Z ≤ k * interpConst Z} 1 ∧
      IsLeast {k : ℝ≥0∞ | ∀ (ι : Type) [Countable ι] (Z : ι → ℂ), IsSequence Z →
        jonesConst Z ≤ k * havinJonesConst Z} 1 ∧
      IsLeast {k : ℝ≥0∞ | ∀ (ι : Type) [Countable ι] (Z : ι → ℂ), IsSequence Z →
        havinJonesConst Z ≤ k * havinConst Z} 2 := by
  have hI : IsSequence fun _ : Unit ↦ I :=
    ⟨Function.injective_of_subsingleton _, fun _ ↦ by simp⟩
  obtain ⟨hH, hM, -, hHJ⟩ := characteristics_of_unique hI
  refine ⟨⟨fun ι _ Z hZ ↦ ?_, fun k hk ↦ ?_⟩, ⟨fun ι _ Z hZ ↦ ?_, fun k hk ↦ ?_⟩,
    ⟨fun ι _ Z hZ ↦ havinJonesConst_le_two_mul_havinConst hZ, fun k hk ↦ ?_⟩⟩
  · rw [one_mul]
    exact (chain hZ).1
  · simpa only [hH, hM, mul_one] using hk Unit _ hI
  · rw [one_mul]
    exact jonesConst_le_havinJonesConst hZ
  · exact one_le_of_jonesConst_le hk
  · simpa only [hH, hHJ, mul_one] using hk Unit _ hI

end CI
