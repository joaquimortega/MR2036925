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

theorem jonesConst_geomSeq_le {γ : ℝ} (hγ : 0 < γ) :
    jonesConst (geomSeq γ) ≤
      ENNReal.ofReal ((1 + 1 / γ) * Real.cosh (Real.pi ^ 2 * γ / 2) / Real.exp 1) := by
  sorry

theorem interpConst_geomSeq_le {γ : ℝ} (hγ : 0 < γ) :
    interpConst (geomSeq γ) ≤
      ENNReal.ofReal ((1 + 1 / γ) * Real.cosh (Real.pi ^ 2 * γ / 2)) := by
  sorry

theorem blaschkeAt_geomSeq_le {γ : ℝ} (hγ : 0 < γ) :
    blaschkeAt (geomSeq γ) 0 (geomSeq γ 0) ≤
      2 * Real.pi * (1 + γ) / Real.sinh (Real.pi ^ 2 * γ / 2) := by
  sorry

/-- `|B_k(z_k)| ∼ 4 π γ e^{-π²γ/2}` for the sequence `Z_γ`. -/
theorem tendsto_blaschkeAt_geomSeq (k : ℤ) :
    Tendsto (fun γ : ℝ ↦ blaschkeAt (geomSeq γ) k (geomSeq γ k) /
      (4 * Real.pi * γ * Real.exp (-(Real.pi ^ 2 * γ / 2)))) atTop (𝓝 1) := by
  sorry

/-- `M(Z_γ) ∼ e^{π²γ/2} / 2`. -/
theorem tendsto_interpConst_geomSeq :
    Tendsto (fun γ : ℝ ↦ (interpConst (geomSeq γ)).toReal /
      (Real.exp (Real.pi ^ 2 * γ / 2) / 2)) atTop (𝓝 1) := by
  sorry

/-- `c_J(Z_γ) ∼ e^{π²γ/2} / (2e)`. -/
theorem tendsto_jonesConst_geomSeq :
    Tendsto (fun γ : ℝ ↦ (jonesConst (geomSeq γ)).toReal /
      (Real.exp (Real.pi ^ 2 * γ / 2) / (2 * Real.exp 1))) atTop (𝓝 1) := by
  sorry

/-- `c_HJ(Z_γ) ∼ (log 2 / π) e^{π²γ/2}`. -/
theorem tendsto_havinJonesConst_geomSeq :
    Tendsto (fun γ : ℝ ↦ (havinJonesConst (geomSeq γ)).toReal /
      (Real.log 2 / Real.pi * Real.exp (Real.pi ^ 2 * γ / 2))) atTop (𝓝 1) := by
  sorry

/-- **Theorem 1**: `e` is the smallest constant `k` such that `M(Z) ≤ k c_J(Z)` for every sequence
`Z` in the upper half-plane. -/
theorem theorem1 :
    IsLeast {k : ℝ≥0∞ | ∀ (ι : Type) [Countable ι] (Z : ι → ℂ), IsSequence Z →
      interpConst Z ≤ k * jonesConst Z} (ENNReal.ofReal (Real.exp 1)) := by
  sorry

/-- **Theorem 2**: the smallest constant `k` such that `M(Z) ≤ k c_HJ(Z)` for every sequence `Z` in
the upper half-plane exists and lies in the interval `[π / log 4, e]`. -/
theorem theorem2 :
    ∃ k ∈ Icc (ENNReal.ofReal (Real.pi / Real.log 4)) (ENNReal.ofReal (Real.exp 1)),
      IsLeast {k : ℝ≥0∞ | ∀ (ι : Type) [Countable ι] (Z : ι → ℂ), IsSequence Z →
        interpConst Z ≤ k * havinJonesConst Z} k := by
  sorry

/-- An upper Riemann sum bound by Harnack's inequality, uniform in the harmonic function. -/
theorem tsum_apply_exp_mul_I_le {u : ℂ → ℝ} (hu : HarmonicOnNhd u upperHalfPlaneSet)
    (h0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ u z) {γ : ℝ} (hγ : 0 < γ) :
    ∑' k : ℕ, ENNReal.ofReal (u ((Real.exp (k / γ) : ℂ) * I)) ≤
      ENNReal.ofReal (Real.exp (1 / γ) * γ) *
        ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (u (y * I) / y) := by
  sorry

/-- The extremal problem behind the example: the minimum of `∫₁^∞ u(iy) dy / y` over the functions
`g` with `g(i) = 1`, where `u` is the least harmonic majorant of `|g|`, is `2π/e`. -/
theorem isLeast_extremal_problem :
    IsLeast {J : ℝ≥0∞ | ∃ (g : ℂ → ℂ) (u : ℂ → ℝ), IsAdmissible g u ∧
      J = ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (u (y * I) / y)}
      (ENNReal.ofReal (2 * Real.pi / Real.exp 1)) := by
  sorry

end CI
