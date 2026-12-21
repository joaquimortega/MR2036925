/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import InterpolationConstant.Sharpness
public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Cauchy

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
  sorry

/-- The horizontal sequence `(i + ε k)_{k ∈ ℤ}`. -/
def rowSeq (ε : ℝ) (k : ℤ) : ℂ := (ε * k : ℝ) + I

theorem isSequence_rowSeq {ε : ℝ} (hε : 0 < ε) : IsSequence (rowSeq ε) := by sorry

theorem blaschkeAt_rowSeq {ε : ℝ} (hε : 0 < ε) (k : ℤ) :
    blaschkeAt (rowSeq ε) k (rowSeq ε k) = blaschkeAt (rowSeq ε) 0 (rowSeq ε 0) := by
  sorry

theorem blaschkeAt_rowSeq_pos {ε : ℝ} (hε : 0 < ε) :
    0 < blaschkeAt (rowSeq ε) 0 (rowSeq ε 0) := by
  sorry

theorem jonesConstOf_rowSeq {ε : ℝ} (hε : 0 < ε) (u : ℂ → ℝ) :
    jonesConstOf (rowSeq ε) u = (∑' k : ℤ, ENNReal.ofReal (u (rowSeq ε k))) /
      ENNReal.ofReal (blaschkeAt (rowSeq ε) 0 (rowSeq ε 0)) := by
  sorry

theorem havinJonesConst_rowSeq_le {ε : ℝ} (hε : 0 < ε) :
    havinJonesConst (rowSeq ε) ≤ ENNReal.ofReal (2 + 4 * Real.pi / ε) /
      ENNReal.ofReal (blaschkeAt (rowSeq ε) 0 (rowSeq ε 0)) := by
  sorry

/-- The point bound for `H¹`: if `u` is harmonic, `u ≥ |g|` and `g(i) = 1`, then the integral of
`u` on the line `Im z = 1` is at least `4π`. -/
theorem four_pi_le_lintegral {g : ℂ → ℂ} {u : ℂ → ℝ}
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hu : HarmonicOnNhd u upperHalfPlaneSet)
    (hgu : ∀ z ∈ upperHalfPlaneSet, ‖g z‖ ≤ u z) (hgI : g I = 1) :
    ENNReal.ofReal (4 * Real.pi) ≤ ∫⁻ x : ℝ, ENNReal.ofReal (u (x + I)) := by
  sorry

theorem lintegral_le_tsum_rowSeq {u : ℂ → ℝ} (hu : HarmonicOnNhd u upperHalfPlaneSet)
    (h0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ u z) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∫⁻ x : ℝ, ENNReal.ofReal (u (x + I)) ≤
      ENNReal.ofReal (ε * (1 + ε) / (1 - ε)) * ∑' k : ℤ, ENNReal.ofReal (u (rowSeq ε k)) := by
  sorry

theorem le_jonesConst_rowSeq {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ENNReal.ofReal (4 * Real.pi / ε * ((1 - ε) / (1 + ε))) /
      ENNReal.ofReal (blaschkeAt (rowSeq ε) 0 (rowSeq ε 0)) ≤ jonesConst (rowSeq ε) := by
  sorry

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
  sorry

end CI
