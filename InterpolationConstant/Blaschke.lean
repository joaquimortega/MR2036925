/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import InterpolationConstant.HalfPlane

/-!
# Blaschke products with one factor removed

The product `|B_j(z)| = ∏_{k ≠ j} |(z - z_k) / (z - z̄_k)|` always converges, and it is the modulus
of a holomorphic function.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory InnerProductSpace UpperHalfPlane
open scoped ENNReal NNReal Topology ComplexConjugate

namespace CI

variable {ι : Type*} {Z : ι → ℂ}

theorem hasProd_blaschkeAt (hZ : IsSequence Z) (j : ι) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    HasProd (fun k : {k // k ≠ j} ↦ pdist z (Z k)) (blaschkeAt Z j z) := by
  sorry

theorem blaschkeAt_nonneg (Z : ι → ℂ) (j : ι) (z : ℂ) : 0 ≤ blaschkeAt Z j z := by sorry

theorem blaschkeAt_le_prod (hZ : IsSequence Z) (j : ι) {z : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (S : Finset {k // k ≠ j}) : blaschkeAt Z j z ≤ ∏ k ∈ S, pdist z (Z k) := by
  sorry

theorem blaschkeAt_le_one (hZ : IsSequence Z) (j : ι) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    blaschkeAt Z j z ≤ 1 := by
  sorry

theorem blaschkeAt_eq_zero (hZ : IsSequence Z) {j k : ι} (hkj : k ≠ j) :
    blaschkeAt Z j (Z k) = 0 := by
  sorry

/-- The Schwarz lemma for the zeros `z_k`, `k ≠ j`. -/
theorem norm_le_mul_blaschkeAt (hZ : IsSequence Z) (j : ι) {f : ℂ → ℂ} {C : ℝ}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet) (hC : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ C)
    (h0 : ∀ k, k ≠ j → f (Z k) = 0) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ‖f z‖ ≤ C * blaschkeAt Z j z := by
  sorry

/-- A lower bound for `|B_j(z_j)|` from a bounded function that vanishes on the sequence. -/
theorem two_mul_im_mul_norm_deriv_le (hZ : IsSequence Z) (j : ι) {f : ℂ → ℂ} {C : ℝ}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet) (hC : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ C)
    (h0 : ∀ k, f (Z k) = 0) : 2 * (Z j).im * ‖deriv f (Z j)‖ ≤ C * blaschkeAt Z j (Z j) := by
  sorry

/-- The Blaschke product with the factor of `z_j` removed. -/
theorem exists_norm_eq_blaschkeAt [Countable ι] (hZ : IsSequence Z) (j : ι) :
    ∃ B : ℂ → ℂ, DifferentiableOn ℂ B upperHalfPlaneSet ∧
      ∀ z ∈ upperHalfPlaneSet, ‖B z‖ = blaschkeAt Z j z := by
  sorry

end CI
