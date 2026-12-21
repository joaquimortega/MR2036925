/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import InterpolationConstant.Duality

/-!
# The extremal example `Z_γ = (i e^{k/γ})_{k ∈ ℤ}`

Explicit inequalities for `M(Z_γ)`, `|B_k(z_k)|` and the sums that define the characteristics. They
replace the comparison of the Blaschke product `B` with the function `F` in the paper.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory InnerProductSpace UpperHalfPlane
open scoped ENNReal NNReal Topology ComplexConjugate

namespace CI

theorem isSequence_geomSeq {γ : ℝ} (hγ : 0 < γ) : IsSequence (geomSeq γ) := by sorry

/-- The function `sin (π γ log (-i z))`. -/
def sinLog (γ : ℝ) (z : ℂ) : ℂ := Complex.sin (Real.pi * γ * Complex.log (-I * z))

theorem differentiableOn_sinLog (γ : ℝ) : DifferentiableOn ℂ (sinLog γ) upperHalfPlaneSet := by
  sorry

theorem norm_sinLog_le {γ : ℝ} (hγ : 0 < γ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ‖sinLog γ z‖ ≤ Real.cosh (Real.pi ^ 2 * γ / 2) := by
  sorry

theorem sinLog_geomSeq {γ : ℝ} (hγ : 0 < γ) (k : ℤ) : sinLog γ (geomSeq γ k) = 0 := by sorry

theorem im_mul_norm_deriv_sinLog {γ : ℝ} (hγ : 0 < γ) (k : ℤ) :
    (geomSeq γ k).im * ‖deriv (sinLog γ) (geomSeq γ k)‖ = Real.pi * γ := by
  sorry

/-- `|B_k(z_k)|` does not depend on `k`. -/
theorem blaschkeAt_geomSeq {γ : ℝ} (hγ : 0 < γ) (k : ℤ) :
    blaschkeAt (geomSeq γ) k (geomSeq γ k) = blaschkeAt (geomSeq γ) 0 (geomSeq γ 0) := by
  sorry

theorem div_cosh_le_blaschkeAt_geomSeq {γ : ℝ} (hγ : 0 < γ) :
    2 * Real.pi * γ / Real.cosh (Real.pi ^ 2 * γ / 2) ≤
      blaschkeAt (geomSeq γ) 0 (geomSeq γ 0) := by
  sorry

/-- Averaging: a problem with data `(-1)^k` on `Z_γ` that has a solution bounded by `C` has one that
is antiperiodic and real on the imaginary axis. -/
theorem exists_antiperiodic {γ C : ℝ} (hγ : 0 < γ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet) (hC : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ C)
    (hfZ : ∀ k : ℤ, f (geomSeq γ k) = (-1) ^ k) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, ‖φ z‖ ≤ C) ∧
      (∀ z ∈ upperHalfPlaneSet, φ (Real.exp (1 / γ) * z) = -φ z) ∧
      (∀ y : ℝ, 0 < y → (φ (y * I)).im = 0) ∧ φ I = 1 := by
  sorry

/-- An antiperiodic function in a strip that vanishes at `δ + ℤ`, compared with `sin π(ζ - δ)`. -/
theorem norm_mul_sinh_le_of_antiperiodic {b C δ : ℝ} (hb : 0 < b) {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ {ζ | |ζ.im| < b}) (hC : ∀ ζ, |ζ.im| < b → ‖Φ ζ‖ ≤ C)
    (hper : ∀ ζ, |ζ.im| < b → Φ (ζ + 1) = -Φ ζ) (h0 : Φ δ = 0) (x : ℝ) :
    ‖Φ x‖ * Real.sinh (Real.pi * b) ≤ C := by
  sorry

/-- The lower bound (6): `M(Z_γ) ≥ sinh (π² γ / 2)`. -/
theorem sinh_le_interpConst_geomSeq {γ : ℝ} (hγ : 0 < γ) :
    ENNReal.ofReal (Real.sinh (Real.pi ^ 2 * γ / 2)) ≤ interpConst (geomSeq γ) := by
  sorry

theorem jonesConstOf_geomSeq {γ : ℝ} (hγ : 0 < γ) (u : ℂ → ℝ) :
    jonesConstOf (geomSeq γ) u =
      (∑' k : ℕ, ENNReal.ofReal (u ((Real.exp (k / γ) : ℂ) * I))) /
        ENNReal.ofReal (blaschkeAt (geomSeq γ) 0 (geomSeq γ 0)) := by
  sorry

theorem havinJonesConst_geomSeq {γ : ℝ} (hγ : 0 < γ) :
    havinJonesConst (geomSeq γ) =
      (∑' k : ℕ, ENNReal.ofReal (4 / (Real.exp (k / γ) + 1))) /
        ENNReal.ofReal (blaschkeAt (geomSeq γ) 0 (geomSeq γ 0)) := by
  sorry

/-- The Riemann sum in the computation of `c_HJ(Z_γ)`. -/
theorem tsum_four_div_exp_add_one {γ : ℝ} (hγ : 0 < γ) :
    ENNReal.ofReal (4 * γ * Real.log 2) ≤
        ∑' k : ℕ, ENNReal.ofReal (4 / (Real.exp (k / γ) + 1)) ∧
      ∑' k : ℕ, ENNReal.ofReal (4 / (Real.exp (k / γ) + 1)) ≤
        ENNReal.ofReal (2 + 4 * γ * Real.log 2) := by
  sorry

end CI
