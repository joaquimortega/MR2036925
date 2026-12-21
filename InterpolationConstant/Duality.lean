/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import InterpolationConstant.Majorant
public import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct

/-!
# The lower bound `c_H(Z) ≤ M(Z)` and Carleson's theorem

The lower bound is the duality argument of Carleson for a single test function, carried out in the
unit disc by the residue theorem. With `M(Z) ≤ 2 e c_H(Z)` it gives Carleson's interpolation
theorem, with the explicit bound of the paper in terms of `δ(Z)`. -/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory InnerProductSpace UpperHalfPlane
open scoped ENNReal NNReal Topology ComplexConjugate

namespace CI

variable {ι : Type*} {Z : ι → ℂ}

/-- The residue theorem for `f / B` in the unit disc, `B` a finite Blaschke product. The number
`∏_{l ≠ j} (a_j - a_l) / (1 - ā_l a_j) / (1 - |a_j|²)` is `B'(a_j)`. -/
theorem norm_sum_div_blaschke_le {κ : Type*} [DecidableEq κ] (S : Finset κ) {a : κ → ℂ}
    (ha : ∀ j ∈ S, ‖a j‖ < 1) (hinj : Set.InjOn a S) {f : ℂ → ℂ} {C : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hC : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ C) :
    ‖∑ j ∈ S, f (a j) * ((1 - ‖a j‖ ^ 2 : ℝ) : ℂ) /
      ∏ l ∈ S.erase j, ((a j - a l) / (1 - conj (a l) * a j))‖ ≤ C := by
  sorry

/-- The estimate of `c_H(Z)` for a finite set of points. -/
theorem sum_div_prod_pdist_le_interpConst [Countable ι] [DecidableEq ι] (hZ : IsSequence Z)
    (hM : interpConst Z ≠ ∞) (k : ι) (S : Finset ι) :
    ∑ j ∈ S, 4 * (Z k).im * (Z j).im / ‖Z k - conj (Z j)‖ ^ 2 /
      ∏ l ∈ S.erase j, pdist (Z j) (Z l) ≤ (interpConst Z).toReal := by
  sorry

/-- The first inequality of (3): `c_H(Z) ≤ M(Z)`. -/
theorem havinConst_le_interpConst [Countable ι] (hZ : IsSequence Z) :
    havinConst Z ≤ interpConst Z := by
  sorry

theorem inv_carlesonDelta_le_havinConst [Nonempty ι] (hZ : IsSequence Z) :
    (carlesonDelta Z)⁻¹ ≤ havinConst Z := by
  sorry

theorem havinConst_le_log [Nonempty ι] (hZ : IsSequence Z) (hδ : 0 < carlesonDelta Z) :
    havinConst Z ≤ ENNReal.ofReal
      ((1 + 2 * Real.log (1 / (carlesonDelta Z).toReal)) / (carlesonDelta Z).toReal) := by
  sorry

/-- The explicit bound `M(Z) ≤ (2e + 4e log (1 / δ(Z))) / δ(Z)`. -/
theorem interpConst_le_log [Countable ι] [Nonempty ι] (hZ : IsSequence Z)
    (hδ : 0 < carlesonDelta Z) :
    interpConst Z ≤ ENNReal.ofReal
      ((2 * Real.exp 1 + 4 * Real.exp 1 * Real.log (1 / (carlesonDelta Z).toReal)) /
        (carlesonDelta Z).toReal) := by
  sorry

/-- **Carleson's interpolation theorem**: `Z` is an interpolating sequence if and only if
`δ(Z) > 0`. -/
theorem isInterpolating_iff_carlesonDelta_pos [Countable ι] (hZ : IsSequence Z) :
    IsInterpolating Z ↔ 0 < carlesonDelta Z := by
  sorry

/-- For one point `c_H = M = 1`, `c_J = 1` and `c_HJ = 2`: the first and the last inequality of (3)
are equalities. -/
theorem one_point (hZ : IsSequence Z) [Unique ι] :
    havinConst Z = 1 ∧ interpConst Z = 1 ∧ jonesConst Z = 1 ∧ havinJonesConst Z = 2 := by
  sorry

end CI
