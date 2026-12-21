/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import InterpolationConstant.Constant
public import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# The adjusted formula of P. Jones

The interpolation formula of the paper and the bound `M(Z) ≤ e c_J(Z)` of Theorem 1.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory InnerProductSpace UpperHalfPlane
open scoped ENNReal NNReal Topology ComplexConjugate

namespace CI

variable {ι : Type*} {Z : ι → ℂ}

theorem toI_mem {a z : ℂ} (ha : 0 < a.im) (hz : z ∈ upperHalfPlaneSet) :
    toI a z ∈ upperHalfPlaneSet := by
  sorry

theorem toI_self {a : ℂ} (ha : 0 < a.im) : toI a a = I := by sorry

theorem harmonicOnNhd_comp_toI {u : ℂ → ℝ} (hu : HarmonicOnNhd u upperHalfPlaneSet) {a : ℂ}
    (ha : 0 < a.im) : HarmonicOnNhd (fun z ↦ u (toI a z)) upperHalfPlaneSet := by
  sorry

/-- The lower Riemann sum of `∫₀^∞ e^{-t} dt` in the proof of Theorem 1. -/
theorem sum_mul_exp_neg_sum_le_one {κ : Type*} (S : Finset κ) (y t : κ → ℝ)
    (ht : ∀ j ∈ S, 0 ≤ t j) :
    ∑ j ∈ S, t j * Real.exp (-∑ k ∈ S with y k ≤ y j, t k) ≤ 1 := by
  sorry

/-- The numbers `|B_j(z_j)|` are positive when `c_J(Z, g)` is finite. -/
theorem blaschkeAt_pos_of_jonesConstOf_ne_top (hZ : IsSequence Z) {g : ℂ → ℂ} {u : ℂ → ℝ}
    (hg : IsAdmissible g u) (hc : jonesConstOf Z u ≠ ∞) (j : ι) : 0 < blaschkeAt Z j (Z j) := by
  sorry

/-- The function `U_n` of the paper is finite at `z_n`, with value at most `c_J(Z, g)`. -/
theorem summable_and_tsum_le_jonesConstOf (hZ : IsSequence Z) {g : ℂ → ℂ} {u : ℂ → ℝ}
    (hg : IsAdmissible g u) (hc : jonesConstOf Z u ≠ ∞) (n : ι) :
    Summable (fun j : {j // (Z j).im ≤ (Z n).im} ↦
        u (toI (Z j) (Z n)) / blaschkeAt Z j (Z j)) ∧
      ∑' j : {j // (Z j).im ≤ (Z n).im}, u (toI (Z j) (Z n)) / blaschkeAt Z j (Z j) ≤
        (jonesConstOf Z u).toReal := by
  sorry

/-- The function `G_n = U_n + i V_n`: `U_n` converges in the whole half-plane and is the real part
of a holomorphic function. -/
theorem exists_re_hasSum [Countable ι] (hZ : IsSequence Z) {g : ℂ → ℂ} {u : ℂ → ℝ}
    (hg : IsAdmissible g u) (hc : jonesConstOf Z u ≠ ∞) (n : ι) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G upperHalfPlaneSet ∧ ∀ z ∈ upperHalfPlaneSet,
      HasSum (fun j : {j // (Z j).im ≤ (Z n).im} ↦
        u (toI (Z j) z) / blaschkeAt Z j (Z j)) (G z).re := by
  sorry

/-- The adjusted formula of P. Jones. If `c_J(Z, g) < ∞`, then there are holomorphic functions `B_j`
with `|B_j| = ∏_{k ≠ j} |(z - z_k) / (z - z̄_k)|` and `G_j` with real part `U_j`, such that for all
`a > 0` and all bounded sequences `w` the series
`f(z) = ∑_j w_j B_j(z) / B_j(z_j) g_j(z) exp (-a (G_j(z) - G_j(z_j)))`
converges absolutely to a holomorphic function with `f (z_j) = w_j` and
`|f| ≤ sup |w_j| exp (a c_J(Z, g)) / a`. -/
theorem jones_formula [Countable ι] (hZ : IsSequence Z) {g : ℂ → ℂ} {u : ℂ → ℝ}
    (hg : IsAdmissible g u) (hc : jonesConstOf Z u ≠ ∞) :
    ∃ B G : ι → ℂ → ℂ,
      (∀ j, DifferentiableOn ℂ (B j) upperHalfPlaneSet ∧
        ∀ z ∈ upperHalfPlaneSet, ‖B j z‖ = blaschkeAt Z j z) ∧
      (∀ n, DifferentiableOn ℂ (G n) upperHalfPlaneSet ∧ ∀ z ∈ upperHalfPlaneSet,
        HasSum (fun j : {j // (Z j).im ≤ (Z n).im} ↦
          u (toI (Z j) z) / blaschkeAt Z j (Z j)) (G n z).re) ∧
      ∀ (a : ℝ) (w : ι → ℂ) (K : ℝ), 0 < a → 0 ≤ K → (∀ j, ‖w j‖ ≤ K) →
        ∃ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalfPlaneSet ∧
          (∀ z ∈ upperHalfPlaneSet, HasSum (fun j ↦ w j * (B j z / B j (Z j)) * g (toI (Z j) z) *
            cexp (-a * (G j z - G j (Z j)))) (f z)) ∧
          (∀ j, f (Z j) = w j) ∧
          ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ K * (Real.exp (a * (jonesConstOf Z u).toReal) / a) := by
  sorry

/-- The bound `M(Z) ≤ e c_J(Z, g)`. -/
theorem interpConst_le_exp_mul_jonesConstOf [Countable ι] (hZ : IsSequence Z) {g : ℂ → ℂ}
    {u : ℂ → ℝ} (hg : IsAdmissible g u) :
    interpConst Z ≤ ENNReal.ofReal (Real.exp 1) * jonesConstOf Z u := by
  sorry

/-- **Theorem 1**, the inequality (2): `M(Z) ≤ e c_J(Z)`. -/
theorem interpConst_le_exp_mul_jonesConst [Countable ι] (hZ : IsSequence Z) :
    interpConst Z ≤ ENNReal.ofReal (Real.exp 1) * jonesConst Z := by
  sorry

end CI
