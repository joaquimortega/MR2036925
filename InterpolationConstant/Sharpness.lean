/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import InterpolationConstant.Example
public import InterpolationConstant.Extremal

/-!
# Sharpness of Theorems 1 and 2

The asymptotic behaviour of `M(Z_γ)`, `c_J(Z_γ)` and `c_HJ(Z_γ)` as `γ → ∞`, the best constants in
Theorems 1 and 2, and the solution of the extremal problem of the paper.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory InnerProductSpace UpperHalfPlane
open scoped ENNReal NNReal Topology ComplexConjugate

namespace CI

/-- `|B_0(z_0)| > 0` for the sequence `Z_γ`. -/
private lemma blaschkeAt_geomSeq_pos {γ : ℝ} (hγ : 0 < γ) :
    0 < blaschkeAt (geomSeq γ) 0 (geomSeq γ 0) :=
  lt_of_lt_of_le (div_pos (by positivity) (Real.cosh_pos _))
    (div_cosh_le_blaschkeAt_geomSeq hγ)

/-- `c_J(Z_γ, g₀)` is bounded by the Riemann sum of the extremal majorant over `|B_0(z_0)|`. -/
private lemma jonesConstOf_geomSeq_le {γ : ℝ} (hγ : 0 < γ) :
    jonesConstOf (geomSeq γ) extremalMajorant ≤
      ENNReal.ofReal (2 * Real.pi / Real.exp 1 * (1 + γ) /
        blaschkeAt (geomSeq γ) 0 (geomSeq γ 0)) := by
  rw [jonesConstOf_geomSeq hγ, ENNReal.ofReal_div_of_pos (blaschkeAt_geomSeq_pos hγ)]
  exact ENNReal.div_le_div_right (tsum_extremalMajorant_le hγ) _

theorem jonesConst_geomSeq_le {γ : ℝ} (hγ : 0 < γ) :
    jonesConst (geomSeq γ) ≤
      ENNReal.ofReal ((1 + 1 / γ) * Real.cosh (Real.pi ^ 2 * γ / 2) / Real.exp 1) := by
  obtain ⟨g₀, hg₀⟩ := exists_isAdmissible_extremalMajorant
  have := blaschkeAt_geomSeq_pos hγ
  refine le_trans (iInf_le_of_le g₀ <| iInf_le_of_le extremalMajorant <| iInf_le _ hg₀)
    ((jonesConstOf_geomSeq_le hγ).trans (ENNReal.ofReal_le_ofReal ?_))
  have := Real.cosh_pos (Real.pi ^ 2 * γ / 2)
  calc _ ≤ 2 * Real.pi / Real.exp 1 * (1 + γ) /
        (2 * Real.pi * γ / Real.cosh (Real.pi ^ 2 * γ / 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (div_cosh_le_blaschkeAt_geomSeq hγ)
    _ = _ := by
        have := Real.pi_pos.ne'
        field_simp
        ring

theorem interpConst_geomSeq_le {γ : ℝ} (hγ : 0 < γ) :
    interpConst (geomSeq γ) ≤
      ENNReal.ofReal ((1 + 1 / γ) * Real.cosh (Real.pi ^ 2 * γ / 2)) := by
  refine (interpConst_le_exp_mul_jonesConst (isSequence_geomSeq hγ)).trans
    ((mul_le_mul_right (jonesConst_geomSeq_le hγ) _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos 1).le]
  congr 1
  field_simp

theorem blaschkeAt_geomSeq_le {γ : ℝ} (hγ : 0 < γ) :
    blaschkeAt (geomSeq γ) 0 (geomSeq γ 0) ≤
      2 * Real.pi * (1 + γ) / Real.sinh (Real.pi ^ 2 * γ / 2) := by
  obtain ⟨g₀, hg₀⟩ := exists_isAdmissible_extremalMajorant
  have hb := blaschkeAt_geomSeq_pos hγ
  have hs : 0 < Real.sinh (Real.pi ^ 2 * γ / 2) := Real.sinh_pos_iff.2 (by positivity)
  have h := (sinh_le_interpConst_geomSeq hγ).trans
    ((interpConst_le_exp_mul_jonesConstOf (isSequence_geomSeq hγ) hg₀).trans
      (mul_le_mul_right (jonesConstOf_geomSeq_le hγ) _))
  rw [← ENNReal.ofReal_mul (Real.exp_pos 1).le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have e : Real.exp 1 * (2 * Real.pi / Real.exp 1 * (1 + γ) /
      blaschkeAt (geomSeq γ) 0 (geomSeq γ 0)) =
      2 * Real.pi * (1 + γ) / blaschkeAt (geomSeq γ) 0 (geomSeq γ 0) := by
    field_simp
  rw [e, le_div_iff₀ hb] at h
  rw [le_div_iff₀ hs, mul_comm]
  exact h

/-- `sinh (π²γ/2) ∼ e^{π²γ/2} / 2`. -/
private lemma tendsto_sinh_div_exp :
    Tendsto (fun γ : ℝ ↦ Real.sinh (Real.pi ^ 2 * γ / 2) /
      (Real.exp (Real.pi ^ 2 * γ / 2) / 2)) atTop (𝓝 1) := by
  have hE : Tendsto (fun γ : ℝ ↦ Real.pi ^ 2 * γ / 2) atTop atTop :=
    (tendsto_id.const_mul_atTop (by positivity)).atTop_div_const two_pos
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hE.const_mul_atTop two_pos)).const_sub 1
  rw [sub_zero] at h
  refine h.congr fun γ ↦ ?_
  simp only [Function.comp_apply]
  rw [Real.sinh_eq, two_mul, neg_add, Real.exp_add, Real.exp_neg]
  field_simp

/-- `cosh (π²γ/2) ∼ e^{π²γ/2} / 2`. -/
private lemma tendsto_cosh_div_exp :
    Tendsto (fun γ : ℝ ↦ Real.cosh (Real.pi ^ 2 * γ / 2) /
      (Real.exp (Real.pi ^ 2 * γ / 2) / 2)) atTop (𝓝 1) := by
  have hE : Tendsto (fun γ : ℝ ↦ Real.pi ^ 2 * γ / 2) atTop atTop :=
    (tendsto_id.const_mul_atTop (by positivity)).atTop_div_const two_pos
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hE.const_mul_atTop two_pos)).const_add 1
  rw [add_zero] at h
  refine h.congr fun γ ↦ ?_
  simp only [Function.comp_apply]
  rw [Real.cosh_eq, two_mul, neg_add, Real.exp_add, Real.exp_neg]
  field_simp

private lemma tendsto_one_add_one_div : Tendsto (fun γ : ℝ ↦ 1 + 1 / γ) atTop (𝓝 1) := by
  simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_add 1

/-- The two-sided bound for `M(Z_γ)`. -/
private lemma interpConst_geomSeq_toReal {γ : ℝ} (hγ : 0 < γ) :
    Real.sinh (Real.pi ^ 2 * γ / 2) ≤ (interpConst (geomSeq γ)).toReal ∧
      (interpConst (geomSeq γ)).toReal ≤ (1 + 1 / γ) * Real.cosh (Real.pi ^ 2 * γ / 2) := by
  have := Real.cosh_pos (Real.pi ^ 2 * γ / 2)
  have hu := interpConst_geomSeq_le hγ
  have hl := sinh_le_interpConst_geomSeq hγ
  constructor
  · exact (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu)).1 hl
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) hu

/-- The two-sided bound for `c_J(Z_γ)`. -/
private lemma jonesConst_geomSeq_toReal {γ : ℝ} (hγ : 0 < γ) :
    Real.sinh (Real.pi ^ 2 * γ / 2) / Real.exp 1 ≤ (jonesConst (geomSeq γ)).toReal ∧
      (jonesConst (geomSeq γ)).toReal ≤
        (1 + 1 / γ) * Real.cosh (Real.pi ^ 2 * γ / 2) / Real.exp 1 := by
  have := Real.cosh_pos (Real.pi ^ 2 * γ / 2)
  have hu := jonesConst_geomSeq_le hγ
  have htop := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  refine ⟨?_, ENNReal.toReal_le_of_le_ofReal (by positivity) hu⟩
  have h := (sinh_le_interpConst_geomSeq hγ).trans
    (interpConst_le_exp_mul_jonesConst (isSequence_geomSeq hγ))
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos 1).le,
    ENNReal.toReal_ofReal (Real.sinh_nonneg_iff.2 (by positivity))] at h'
  rw [div_le_iff₀ (Real.exp_pos 1)]
  linarith only [h']

/-- The two-sided bound for `c_HJ(Z_γ)`. -/
private lemma havinJonesConst_geomSeq_bounds {γ : ℝ} (hγ : 0 < γ) :
    ENNReal.ofReal (4 * γ * Real.log 2 /
        (2 * Real.pi * (1 + γ) / Real.sinh (Real.pi ^ 2 * γ / 2))) ≤
        havinJonesConst (geomSeq γ) ∧
      havinJonesConst (geomSeq γ) ≤ ENNReal.ofReal ((2 + 4 * γ * Real.log 2) /
        (2 * Real.pi * γ / Real.cosh (Real.pi ^ 2 * γ / 2))) := by
  have := blaschkeAt_geomSeq_pos hγ
  have hs : 0 < Real.sinh (Real.pi ^ 2 * γ / 2) := Real.sinh_pos_iff.2 (by positivity)
  have hc := Real.cosh_pos (Real.pi ^ 2 * γ / 2)
  have hsum := tsum_four_div_exp_add_one hγ
  rw [havinJonesConst_geomSeq hγ,
    ENNReal.ofReal_div_of_pos (div_pos (a := 2 * Real.pi * (1 + γ)) (by positivity) hs),
    ENNReal.ofReal_div_of_pos (div_pos (a := 2 * Real.pi * γ) (by positivity) hc)]
  exact ⟨ENNReal.div_le_div hsum.1 (ENNReal.ofReal_le_ofReal (blaschkeAt_geomSeq_le hγ)),
    ENNReal.div_le_div hsum.2 (ENNReal.ofReal_le_ofReal (div_cosh_le_blaschkeAt_geomSeq hγ))⟩

/-- `|B_k(z_k)| ∼ 4 π γ e^{-π²γ/2}` for the sequence `Z_γ`. -/
theorem tendsto_blaschkeAt_geomSeq (k : ℤ) :
    Tendsto (fun γ : ℝ ↦ blaschkeAt (geomSeq γ) k (geomSeq γ k) /
      (4 * Real.pi * γ * Real.exp (-(Real.pi ^ 2 * γ / 2)))) atTop (𝓝 1) := by
  have hl := tendsto_cosh_div_exp.inv₀ one_ne_zero
  have hu := tendsto_one_add_one_div.div tendsto_sinh_div_exp one_ne_zero
  rw [inv_one] at hl
  rw [div_one] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop 0] with γ hγ
    have : 0 < Real.sinh (Real.pi ^ 2 * γ / 2) := Real.sinh_pos_iff.2 (by positivity)
    have := Real.cosh_pos (Real.pi ^ 2 * γ / 2)
    have := Real.exp_pos (Real.pi ^ 2 * γ / 2)
    have := Real.pi_pos
    rw [blaschkeAt_geomSeq γ k]
  · rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (div_cosh_le_blaschkeAt_geomSeq hγ)
    rw [Real.exp_neg]
    field_simp
    ring
  · simp only [Pi.div_apply]
    rw [div_le_iff₀ (by positivity)]
    refine (blaschkeAt_geomSeq_le hγ).trans (le_of_eq ?_)
    rw [Real.exp_neg]
    field_simp
    ring

/-- `M(Z_γ) ∼ e^{π²γ/2} / 2`. -/
theorem tendsto_interpConst_geomSeq :
    Tendsto (fun γ : ℝ ↦ (interpConst (geomSeq γ)).toReal /
      (Real.exp (Real.pi ^ 2 * γ / 2) / 2)) atTop (𝓝 1) := by
  have hu := tendsto_one_add_one_div.mul tendsto_cosh_div_exp
  rw [one_mul] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_sinh_div_exp hu ?_ ?_
  all_goals filter_upwards [eventually_gt_atTop 0] with γ hγ
  · exact div_le_div_of_nonneg_right (interpConst_geomSeq_toReal hγ).1 (by positivity)
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (interpConst_geomSeq_toReal hγ).2 (by positivity)

/-- `c_J(Z_γ) ∼ e^{π²γ/2} / (2e)`. -/
theorem tendsto_jonesConst_geomSeq :
    Tendsto (fun γ : ℝ ↦ (jonesConst (geomSeq γ)).toReal /
      (Real.exp (Real.pi ^ 2 * γ / 2) / (2 * Real.exp 1))) atTop (𝓝 1) := by
  have hu := tendsto_one_add_one_div.mul tendsto_cosh_div_exp
  rw [one_mul] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_sinh_div_exp hu ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop 0] with γ hγ
    have := Real.exp_pos (Real.pi ^ 2 * γ / 2)
  · rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (jonesConst_geomSeq_toReal hγ).1
    field_simp
  · rw [div_le_iff₀ (by positivity)]
    refine (jonesConst_geomSeq_toReal hγ).2.trans (le_of_eq ?_)
    field_simp

/-- `c_HJ(Z_γ) ∼ (log 2 / π) e^{π²γ/2}`. -/
theorem tendsto_havinJonesConst_geomSeq :
    Tendsto (fun γ : ℝ ↦ (havinJonesConst (geomSeq γ)).toReal /
      (Real.log 2 / Real.pi * Real.exp (Real.pi ^ 2 * γ / 2))) atTop (𝓝 1) := by
  have : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl := (tendsto_one_add_one_div.inv₀ one_ne_zero).mul tendsto_sinh_div_exp
  have hu : Tendsto (fun γ : ℝ ↦ (1 + 1 / (2 * Real.log 2) * γ⁻¹) *
      (Real.cosh (Real.pi ^ 2 * γ / 2) / (Real.exp (Real.pi ^ 2 * γ / 2) / 2))) atTop
      (𝓝 ((1 + 1 / (2 * Real.log 2) * 0) * 1)) :=
    ((tendsto_inv_atTop_zero.const_mul _).const_add 1).mul tendsto_cosh_div_exp
  rw [inv_one, one_mul] at hl
  rw [mul_zero, add_zero, one_mul] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop 0] with γ hγ
    have : 0 < Real.sinh (Real.pi ^ 2 * γ / 2) := Real.sinh_pos_iff.2 (by positivity)
    have := Real.cosh_pos (Real.pi ^ 2 * γ / 2)
    have := Real.exp_pos (Real.pi ^ 2 * γ / 2)
    have := Real.pi_pos
    have h := havinJonesConst_geomSeq_bounds hγ
    have htop := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.2
  · rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ((ENNReal.ofReal_le_iff_le_toReal htop).1 h.1)
    field_simp
    ring
  · rw [div_le_iff₀ (by positivity)]
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h.2).trans (le_of_eq ?_)
    field_simp
    ring

/-- **Theorem 1**: `e` is the smallest constant `k` such that `M(Z) ≤ k c_J(Z)` for every sequence
`Z` in the upper half-plane. -/
theorem theorem1 :
    IsLeast {k : ℝ≥0∞ | ∀ (ι : Type) [Countable ι] (Z : ι → ℂ), IsSequence Z →
      interpConst Z ≤ k * jonesConst Z} (ENNReal.ofReal (Real.exp 1)) := by
  refine ⟨fun ι _ Z hZ ↦ interpConst_le_exp_mul_jonesConst hZ, fun k hk ↦ ?_⟩
  rcases eq_or_ne k ∞ with rfl | hktop
  · exact le_top
  refine ENNReal.ofReal_le_of_le_toReal ?_
  have hl := tendsto_sinh_div_exp.const_mul (Real.exp 1)
  have hu := (tendsto_one_add_one_div.mul tendsto_cosh_div_exp).const_mul k.toReal
  rw [mul_one] at hl
  rw [mul_one, mul_one] at hu
  refine le_of_tendsto_of_tendsto hl hu ?_
  filter_upwards [eventually_gt_atTop 0] with γ hγ
  have := Real.cosh_pos (Real.pi ^ 2 * γ / 2)
  have h := (sinh_le_interpConst_geomSeq hγ).trans
    ((hk ℤ (geomSeq γ) (isSequence_geomSeq hγ)).trans
      (mul_le_mul_right (jonesConst_geomSeq_le hγ) k))
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top hktop ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sinh_nonneg_iff.2 (by positivity)),
    ENNReal.toReal_ofReal (by positivity), mul_div_assoc', le_div_iff₀ (Real.exp_pos 1),
    mul_comm] at h'
  simp only [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h' (by positivity)

/-- A constant `k` with `M(Z) ≤ k c_HJ(Z)` for all `Z` is at least `π / log 4`. -/
private lemma pi_div_log_four_le {k : ℝ≥0∞}
    (hk : ∀ (ι : Type) [Countable ι] (Z : ι → ℂ), IsSequence Z →
      interpConst Z ≤ k * havinJonesConst Z) :
    ENNReal.ofReal (Real.pi / Real.log 4) ≤ k := by
  rcases eq_or_ne k ∞ with rfl | hktop
  · exact le_top
  refine ENNReal.ofReal_le_of_le_toReal ?_
  have : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hπ := Real.pi_pos
  have hu : Tendsto (fun γ : ℝ ↦ k.toReal * (2 * Real.log 2 / Real.pi + 1 / Real.pi * γ⁻¹) *
      (Real.cosh (Real.pi ^ 2 * γ / 2) / (Real.exp (Real.pi ^ 2 * γ / 2) / 2))) atTop
      (𝓝 (k.toReal * (2 * Real.log 2 / Real.pi + 1 / Real.pi * 0) * 1)) :=
    (((tendsto_inv_atTop_zero.const_mul _).const_add _).const_mul _).mul tendsto_cosh_div_exp
  rw [mul_zero, add_zero, mul_one] at hu
  have h1 : 1 ≤ k.toReal * (2 * Real.log 2 / Real.pi) := by
    refine le_of_tendsto_of_tendsto tendsto_sinh_div_exp hu ?_
    filter_upwards [eventually_gt_atTop 0] with γ hγ
    have := Real.cosh_pos (Real.pi ^ 2 * γ / 2)
    have h := (sinh_le_interpConst_geomSeq hγ).trans
      ((hk ℤ (geomSeq γ) (isSequence_geomSeq hγ)).trans
        (mul_le_mul_right (havinJonesConst_geomSeq_bounds hγ).2 k))
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top hktop ENNReal.ofReal_ne_top) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sinh_nonneg_iff.2 (by positivity)),
      ENNReal.toReal_ofReal (by positivity)] at h'
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right (h'.trans (le_of_eq ?_)) (by positivity)
    field_simp
    ring
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  rw [h4, div_le_iff₀ (by positivity)]
  rw [mul_div_assoc', le_div_iff₀ hπ, one_mul] at h1
  exact h1

/-- **Theorem 2**: the smallest constant `k` such that `M(Z) ≤ k c_HJ(Z)` for every sequence `Z` in
the upper half-plane exists and lies in the interval `[π / log 4, e]`. -/
theorem theorem2 :
    ∃ k ∈ Icc (ENNReal.ofReal (Real.pi / Real.log 4)) (ENNReal.ofReal (Real.exp 1)),
      IsLeast {k : ℝ≥0∞ | ∀ (ι : Type) [Countable ι] (Z : ι → ℂ), IsSequence Z →
        interpConst Z ≤ k * havinJonesConst Z} k := by
  set T := {k : ℝ≥0∞ | ∀ (ι : Type) [Countable ι] (Z : ι → ℂ), IsSequence Z →
    interpConst Z ≤ k * havinJonesConst Z}
  have he : ENNReal.ofReal (Real.exp 1) ∈ T := fun ι _ Z hZ ↦
    interpConst_le_exp_mul_havinJonesConst hZ
  have hlow : ENNReal.ofReal (Real.pi / Real.log 4) ≤ sInf T :=
    le_sInf fun k hk ↦ pi_div_log_four_le hk
  have h0 : sInf T ≠ 0 := by
    have : 0 < Real.pi / Real.log 4 := div_pos Real.pi_pos (Real.log_pos (by norm_num))
    exact ((ENNReal.ofReal_pos.2 this).trans_le hlow).ne'
  refine ⟨sInf T, ⟨hlow, sInf_le he⟩, fun ι _ Z hZ ↦ ?_, fun k hk ↦ sInf_le hk⟩
  rcases eq_or_ne (havinJonesConst Z) 0 with hc | hc
  · have h := he ι Z hZ
    rw [hc, mul_zero] at h ⊢
    exact h
  rcases eq_or_ne (havinJonesConst Z) ∞ with hc' | hc'
  · rw [hc', ENNReal.mul_top h0]
    exact le_top
  rw [← ENNReal.div_le_iff hc hc']
  exact le_sInf fun k hk ↦ (ENNReal.div_le_iff hc hc').2 (hk ι Z hZ)

/-- An upper Riemann sum bound by Harnack's inequality, uniform in the harmonic function. -/
theorem tsum_apply_exp_mul_I_le {u : ℂ → ℝ} (hu : HarmonicOnNhd u upperHalfPlaneSet)
    (h0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ u z) {γ : ℝ} (hγ : 0 < γ) :
    ∑' k : ℕ, ENNReal.ofReal (u ((Real.exp (k / γ) : ℂ) * I)) ≤
      ENNReal.ofReal (Real.exp (1 / γ) * γ) *
        ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (u (y * I) / y) := by
  set f : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (u (y * I) / y)
  set a : ℕ → ℝ := fun k ↦ Real.exp (k / γ) with ha
  have hmono : Monotone a := fun m n h ↦ Real.exp_le_exp.2 (by gcongr)
  have hsucc : ∀ k, a (k + 1) = Real.exp (1 / γ) * a k := fun k ↦ by
    simp only [ha, ← Real.exp_add]
    push_cast
    ring_nf
  have hpos : ∀ k, 0 < a k := fun k ↦ Real.exp_pos _
  have hstep : ∀ k, ENNReal.ofReal (u (a k * I)) ≤
      ENNReal.ofReal (Real.exp (1 / γ) * γ) * ∫⁻ y in Ioc (a k) (a (k + 1)), f y := by
    intro k
    have hak := hpos k
    have hle : a k ≤ a (k + 1) := hmono k.le_succ
    have hu0 : 0 ≤ u (a k * I) := h0 _ (by simpa [upperHalfPlaneSet] using hak)
    have hinv : ∫⁻ y in Ioc (a k) (a (k + 1)), ENNReal.ofReal (1 / y) =
        ENNReal.ofReal (1 / γ) := by
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · rw [← intervalIntegral.integral_of_le hle, integral_one_div_of_pos hak (hpos _),
          hsucc, mul_div_cancel_right₀ _ hak.ne', Real.log_exp]
      · refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
        exact continuousOn_const.div continuousOn_id fun y hy ↦ (hak.trans_le hy.1).ne'
      · exact ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦
          (div_pos one_pos (hak.trans hy.1)).le
    have hint : ENNReal.ofReal (u (a k * I) / Real.exp (1 / γ)) * ENNReal.ofReal (1 / γ) ≤
        ∫⁻ y in Ioc (a k) (a (k + 1)), f y := by
      rw [← hinv, ← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_mono' measurableSet_Ioc fun y hy ↦ ?_
      have hy0 : 0 < y := hak.trans hy.1
      rw [← ENNReal.ofReal_mul (div_nonneg hu0 (Real.exp_pos _).le), mul_one_div]
      refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hy0.le)
      have h1 := mul_apply_mul_I_le hu h0 hak hy.1.le
      have h2 : y * u (y * I) ≤ a (k + 1) * u (y * I) :=
        mul_le_mul_of_nonneg_right hy.2 (h0 _ (by simpa [upperHalfPlaneSet] using hy0))
      have h3 := h1.trans h2
      rw [hsucc] at h3
      have h4 : u (a k * I) ≤ Real.exp (1 / γ) * u (y * I) :=
        le_of_mul_le_mul_left (h3.trans_eq (by ring)) hak
      rw [div_le_iff₀ (Real.exp_pos _)]
      linarith only [h4]
    refine le_trans (le_of_eq ?_) (mul_le_mul_right hint _)
    rw [← ENNReal.ofReal_mul (div_nonneg hu0 (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  refine (Summable.tsum_le_tsum hstep CompleteLattice.summable
    CompleteLattice.summable).trans ?_
  rw [ENNReal.tsum_mul_left, ← lintegral_iUnion (fun _ ↦ measurableSet_Ioc)
    (by simpa only [Nat.succ_eq_succ, Order.succ_eq_add_one] using
      hmono.pairwise_disjoint_on_Ioc_succ)]
  refine mul_le_mul_right (lintegral_mono_set (iUnion_subset fun k y hy ↦ ?_)) _
  refine lt_of_le_of_lt ?_ hy.1
  exact Real.one_le_exp (by positivity)

/-- The extremal problem behind the example: the minimum of `∫₁^∞ u(iy) dy / y` over the functions
`g` with `g(i) = 1`, where `u` is the least harmonic majorant of `|g|`, is `2π/e`. -/
theorem isLeast_extremal_problem :
    IsLeast {J : ℝ≥0∞ | ∃ (g : ℂ → ℂ) (u : ℂ → ℝ), IsAdmissible g u ∧
      J = ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (u (y * I) / y)}
      (ENNReal.ofReal (2 * Real.pi / Real.exp 1)) := by
  constructor
  · obtain ⟨g₀, hg₀⟩ := exists_isAdmissible_extremalMajorant
    exact ⟨g₀, extremalMajorant, hg₀, lintegral_extremalMajorant.symm⟩
  rintro J ⟨g, u, hg, rfl⟩
  set J := ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (u (y * I) / y)
  rcases eq_or_ne J ∞ with hJ | hJ
  · rw [hJ]
    exact le_top
  refine ENNReal.ofReal_le_of_le_toReal ?_
  have hq : Tendsto (fun γ : ℝ ↦ Real.exp (1 / γ)) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [Real.exp_zero] at this
    simpa only [Function.comp_def, one_div] using this
  have hl := tendsto_sinh_div_exp.const_mul (2 * Real.pi / Real.exp 1)
  have hu := (hq.mul tendsto_cosh_div_exp).const_mul J.toReal
  rw [mul_one] at hl
  rw [mul_one, mul_one] at hu
  refine le_of_tendsto_of_tendsto hl hu ?_
  filter_upwards [eventually_gt_atTop 0] with γ hγ
  have := Real.cosh_pos (Real.pi ^ 2 * γ / 2)
  have := Real.pi_pos
  have hb : 0 < 2 * Real.pi * γ / Real.cosh (Real.pi ^ 2 * γ / 2) := by positivity
  have h0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ u z := fun z hz ↦
    (norm_nonneg _).trans (hg.isLeast.norm_le z hz)
  have hsum : jonesConstOf (geomSeq γ) u ≤ ENNReal.ofReal (Real.exp (1 / γ) * γ) * J /
      ENNReal.ofReal (2 * Real.pi * γ / Real.cosh (Real.pi ^ 2 * γ / 2)) := by
    rw [jonesConstOf_geomSeq hγ]
    exact ENNReal.div_le_div (tsum_apply_exp_mul_I_le hg.isLeast.harmonic h0 hγ)
      (ENNReal.ofReal_le_ofReal (div_cosh_le_blaschkeAt_geomSeq hγ))
  have h := (sinh_le_interpConst_geomSeq hγ).trans
    ((interpConst_le_exp_mul_jonesConstOf (isSequence_geomSeq hγ) hg).trans
      (mul_le_mul_right hsum _))
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ)
      (ENNReal.ofReal_pos.2 hb).ne')) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sinh_nonneg_iff.2 (by positivity)),
    ENNReal.toReal_ofReal (Real.exp_pos 1).le, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal hb.le] at h'
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos 1)]
  have hmul := mul_le_mul_of_nonneg_left h' (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  refine hmul.trans (le_of_eq ?_)
  field_simp

end CI
