/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import InterpolationConstant.Jones
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Boundary.Density
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Boundary.Function
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Uniqueness
public import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Least harmonic majorants

For a bounded holomorphic `g` the least harmonic majorant of `|g|` is the Poisson integral of its
boundary values. With `g(z) = -4 / (z + i)²` this gives `c_J(Z) ≤ c_HJ(Z)`.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory InnerProductSpace UpperHalfPlane
open scoped ENNReal NNReal Topology ComplexConjugate

namespace CI

variable {ι : Type*} {Z : ι → ℂ}

/-- A positive harmonic function dominates the Poisson integral of its values on a horizontal
line. -/
theorem integral_poissonKernel_mul_le {v : ℂ → ℝ} (hv : HarmonicOnNhd v upperHalfPlaneSet)
    (h0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ v z) {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    Integrable (fun t : ℝ ↦ TauCeti.upperHalfPlanePoissonKernel z t * v (t + δ * I)) ∧
      ∫ t : ℝ, TauCeti.upperHalfPlanePoissonKernel z t * v (t + δ * I) ≤ v (z + δ * I) := by
  sorry

/-- The least harmonic majorant of `|g|`, for `g` bounded and holomorphic, is the Poisson integral
of the modulus `p` of its boundary values. -/
theorem isLeastHarmonicMajorant_of_bounded {g : ℂ → ℂ} {C : ℝ}
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : ∀ z ∈ upperHalfPlaneSet, ‖g z‖ ≤ C)
    {p : ℝ → ℝ} (hp : ∀ᵐ t : ℝ, Tendsto (fun y : ℝ ↦ ‖g (t + y * I)‖) (𝓝[>] 0) (𝓝 (p t))) :
    IsLeastHarmonicMajorant g
      (fun z ↦ ∫ t : ℝ, TauCeti.upperHalfPlanePoissonKernel z t * p t) := by
  sorry

/-- The least harmonic majorant of `4 / |z + i|²` is `4 (y + 1) / |z + i|²`. -/
theorem isAdmissible_neg_four_div :
    IsAdmissible (fun z ↦ -4 / (z + I) ^ 2) (fun z ↦ 4 * (z.im + 1) / ‖z + I‖ ^ 2) := by
  sorry

/-- With `g(z) = -4 / (z + i)²`, `c_J(Z, g)` is `c_HJ(Z)`. -/
theorem jonesConstOf_eq_havinJonesConst (hZ : IsSequence Z) :
    jonesConstOf Z (fun z ↦ 4 * (z.im + 1) / ‖z + I‖ ^ 2) = havinJonesConst Z := by
  sorry

/-- The third inequality of (3): `c_J(Z) ≤ c_HJ(Z)`. -/
theorem jonesConst_le_havinJonesConst (hZ : IsSequence Z) :
    jonesConst Z ≤ havinJonesConst Z := by
  sorry

/-- The last inequality of (3): `c_HJ(Z) ≤ 2 c_H(Z)`. -/
theorem havinJonesConst_le_two_mul_havinConst (hZ : IsSequence Z) :
    havinJonesConst Z ≤ 2 * havinConst Z := by
  sorry

/-- **Theorem 2**, the upper bound `k ≤ e`: `M(Z) ≤ e c_HJ(Z)`. -/
theorem interpConst_le_exp_mul_havinJonesConst [Countable ι] (hZ : IsSequence Z) :
    interpConst Z ≤ ENNReal.ofReal (Real.exp 1) * havinJonesConst Z := by
  sorry

end CI
