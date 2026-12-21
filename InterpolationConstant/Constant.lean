/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import InterpolationConstant.Blaschke
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bounded

/-!
# The constant of interpolation

The infimum that defines `M(Z)` is attained, and `M(Z) < ∞` if and only if `Z` is an interpolating
sequence.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory InnerProductSpace UpperHalfPlane
open scoped ENNReal NNReal Topology ComplexConjugate

namespace CI

variable {ι : Type*} {Z : ι → ℂ}

theorem interpConst_le {C : ℝ≥0∞} (h : ∀ w : ι → ℂ, (∀ j, ‖w j‖ ≤ 1) →
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, ‖f z‖ₑ ≤ C) ∧ ∀ j, f (Z j) = w j) : interpConst Z ≤ C := by
  sorry

/-- The constant of interpolation is attained: if `M(Z) < ∞`, every problem `f (z_j) = w_j` with
`|w_j| ≤ K` has a holomorphic solution with `|f| ≤ M(Z) K`. -/
theorem exists_interpolation_of_interpConst_ne_top (hZ : IsSequence Z)
    (hM : interpConst Z ≠ ∞) {w : ι → ℂ} {K : ℝ} (hw : ∀ j, ‖w j‖ ≤ K) (hK : 0 ≤ K) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ (interpConst Z).toReal * K) ∧ ∀ j, f (Z j) = w j := by
  sorry

/-- `M(Z) < ∞` if and only if `Z` is an interpolating sequence (open mapping theorem). -/
theorem interpConst_lt_top_iff (hZ : IsSequence Z) :
    interpConst Z < ∞ ↔ IsInterpolating Z := by
  sorry

end CI
