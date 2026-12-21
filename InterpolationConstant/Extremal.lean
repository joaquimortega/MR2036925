/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import InterpolationConstant.Majorant
public import TauCeti.Analysis.Complex.UpperHalfPlane.Outer.Basic

/-!
# The extremal function `g₀`

`g₀` is the outer function with `|g₀(t)| = (2π/e) t / ((1 + t²) arctan t)` on the real line, up to a
unimodular constant. It is the function `(2i / (z + i))² ψ(z) / ψ(i)` of the paper.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory InnerProductSpace UpperHalfPlane
open scoped ENNReal NNReal Topology ComplexConjugate

namespace CI

/-- The boundary modulus `p(t) = (2π/e) t / ((1 + t²) arctan t)` of the extremal function, with
`p(0) = 2π/e`. -/
def extremalModulus (t : ℝ) : ℝ :=
  2 * Real.pi / Real.exp 1 * if t = 0 then 1 else t / ((1 + t ^ 2) * Real.arctan t)

theorem extremalModulus_pos (t : ℝ) : 0 < extremalModulus t := by sorry

theorem extremalModulus_le (t : ℝ) : extremalModulus t ≤ 2 * Real.pi / Real.exp 1 := by sorry

theorem extremalModulus_le_of_abs_le {s t : ℝ} (h : |s| ≤ |t|) :
    extremalModulus t ≤ extremalModulus s := by
  sorry

theorem measurable_extremalModulus : Measurable extremalModulus := by sorry

theorem integrable_log_extremalModulus :
    Integrable (fun t ↦ Real.log (extremalModulus t)) TauCeti.upperHalfPlanePoissonMeasure := by
  sorry

/-- The computation of `ψ(i)`: the logarithm of the boundary modulus has harmonic mean `0` at `i`.
-/
theorem integral_log_extremalModulus :
    ∫ t : ℝ, Real.log (extremalModulus t) / (1 + t ^ 2) = 0 := by
  sorry

/-- The Poisson integral of the boundary modulus. -/
def extremalMajorant (z : ℂ) : ℝ :=
  ∫ t : ℝ, TauCeti.upperHalfPlanePoissonKernel z t * extremalModulus t

theorem exists_isAdmissible_extremalMajorant : ∃ g₀, IsAdmissible g₀ extremalMajorant := by sorry

theorem extremalMajorant_mul_I_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ extremalMajorant (y * I) := by
  sorry

theorem extremalMajorant_mul_I_le {y : ℝ} (hy : 0 < y) :
    extremalMajorant (y * I) ≤ 2 * Real.pi / Real.exp 1 := by
  sorry

theorem antitoneOn_extremalMajorant_mul_I :
    AntitoneOn (fun y : ℝ ↦ extremalMajorant (y * I)) (Ioi 0) := by
  sorry

/-- The value `2π/e` of the extremal problem at `g₀`. -/
theorem lintegral_extremalMajorant :
    ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (extremalMajorant (y * I) / y) =
      ENNReal.ofReal (2 * Real.pi / Real.exp 1) := by
  sorry

/-- The upper Riemann sum bound for the extremal majorant. -/
theorem tsum_extremalMajorant_le {γ : ℝ} (hγ : 0 < γ) :
    ∑' k : ℕ, ENNReal.ofReal (extremalMajorant ((Real.exp (k / γ) : ℂ) * I)) ≤
      ENNReal.ofReal (2 * Real.pi / Real.exp 1 * (1 + γ)) := by
  sorry

end CI
