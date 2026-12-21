/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import InterpolationConstant.Defs
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
public import TauCeti.Analysis.Complex.BranchLogRoot
public import TauCeti.Analysis.Convex.SimplyConnected
public import TauCeti.Analysis.Complex.Harmonic.Conjugate
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.PositiveHarmonic
public import TauCeti.Analysis.PDE.Harnack.Basic
public import TauCeti.Analysis.PDE.Harnack.Planar

/-!
# Function theory in the upper half-plane

Normal families, division by functions with simple zeros, the Schwarz lemma for a finite set of
zeros, Harnack's inequality, and holomorphic logarithms in the upper half-plane.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory InnerProductSpace UpperHalfPlane
open scoped ENNReal NNReal Topology ComplexConjugate

namespace CI

theorem upperHalfPlaneSet_isPreconnected : IsPreconnected upperHalfPlaneSet := by sorry

theorem upperHalfPlaneSet_isSimplyConnected : IsSimplyConnected upperHalfPlaneSet := by sorry

/-- Montel's theorem for uniformly bounded sequences in the upper half-plane. -/
theorem exists_subseq_tendstoLocallyUniformlyOn {f : ℕ → ℂ → ℂ} {C : ℝ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) upperHalfPlaneSet)
    (hC : ∀ n, ∀ z ∈ upperHalfPlaneSet, ‖f n z‖ ≤ C) :
    ∃ (F : ℂ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ DifferentiableOn ℂ F upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, ‖F z‖ ≤ C) ∧
      TendstoLocallyUniformlyOn (fun n ↦ f (φ n)) F atTop upperHalfPlaneSet := by
  sorry

/-- A bounded pointwise limit of holomorphic functions is holomorphic. -/
theorem differentiableOn_of_tendsto_of_norm_le {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ} {C : ℝ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) upperHalfPlaneSet)
    (hC : ∀ n, ∀ z ∈ upperHalfPlaneSet, ‖f n z‖ ≤ C)
    (hlim : ∀ z ∈ upperHalfPlaneSet, Tendsto (fun n ↦ f n z) atTop (𝓝 (F z))) :
    DifferentiableOn ℂ F upperHalfPlaneSet := by
  sorry

/-- Division by a holomorphic function with simple zeros. -/
theorem exists_eq_mul_of_simple_zeros {V : Set ℂ} (hV : IsOpen V) {f s : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f V) (hs : DifferentiableOn ℂ s V)
    (hsimple : ∀ z ∈ V, s z = 0 → deriv s z ≠ 0) (hzero : ∀ z ∈ V, s z = 0 → f z = 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h V ∧ ∀ z ∈ V, f z = h z * s z := by
  sorry

/-- The conformal map `w ↦ (a - ā w) / (1 - w)` from the unit disc onto the upper half-plane that
sends `0` to `a`. -/
def ofDisc (a w : ℂ) : ℂ := (a - conj a * w) / (1 - w)

theorem ofDisc_mem {a w : ℂ} (ha : 0 < a.im) (hw : ‖w‖ < 1) : ofDisc a w ∈ upperHalfPlaneSet := by
  sorry

theorem differentiableOn_ofDisc (a : ℂ) :
    DifferentiableOn ℂ (ofDisc a) (Metric.ball 0 1) := by
  sorry

/-- `(z - a) / (z - ā)` is the inverse of `CI.ofDisc a`. -/
theorem ofDisc_div {a z : ℂ} (ha : 0 < a.im) (hz : 0 < z.im) :
    ofDisc a ((z - a) / (z - conj a)) = z := by
  sorry

theorem pdist_nonneg (z w : ℂ) : 0 ≤ pdist z w := by sorry

theorem pdist_comm (z w : ℂ) : pdist z w = pdist w z := by sorry

theorem pdist_lt_one {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) : pdist z w < 1 := by sorry

theorem pdist_pos {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (h : z ≠ w) : 0 < pdist z w := by
  sorry

/-- The identity `1 - |(z - w) / (z - w̄)|² = 4 Im z Im w / |z - w̄|²`. -/
theorem one_sub_pdist_sq {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    1 - pdist z w ^ 2 = 4 * z.im * w.im / ‖z - conj w‖ ^ 2 := by
  sorry

/-- The Schwarz lemma for one zero. -/
theorem norm_le_mul_pdist {f : ℂ → ℂ} {C : ℝ} (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hC : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ C) {a : ℂ} (ha : 0 < a.im) (hfa : f a = 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, ‖h z‖ ≤ C) ∧
      ∀ z ∈ upperHalfPlaneSet, f z = h z * ((z - a) / (z - conj a)) := by
  sorry

/-- The Schwarz lemma for finitely many zeros. -/
theorem norm_le_mul_prod_pdist {κ : Type*} {f : ℂ → ℂ} {C : ℝ}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet) (hC : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ C)
    {Z : κ → ℂ} (hZ : IsSequence Z) (S : Finset κ) (h0 : ∀ k ∈ S, f (Z k) = 0)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : ‖f z‖ ≤ C * ∏ k ∈ S, pdist z (Z k) := by
  sorry

/-- Harnack's inequality on compact subsets, with a constant independent of the function. -/
theorem exists_harnack (z w : ℂ) (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℂ → ℝ, HarmonicOnNhd u upperHalfPlaneSet →
      (∀ ζ ∈ upperHalfPlaneSet, 0 ≤ u ζ) → u z ≤ C * u w := by
  sorry

/-- Harnack's inequality on the imaginary axis: `y u(iy)` is nondecreasing. -/
theorem mul_apply_mul_I_le {u : ℂ → ℝ} (hu : HarmonicOnNhd u upperHalfPlaneSet)
    (h0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ u z) {y y' : ℝ} (hy : 0 < y) (hyy' : y ≤ y') :
    y * u (y * I) ≤ y' * u (y' * I) := by
  sorry

/-- A harmonic function in the half-plane is the real part of a holomorphic function. -/
theorem exists_re_eq {u : ℂ → ℝ} (hu : HarmonicOnNhd u upperHalfPlaneSet) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G upperHalfPlaneSet ∧
      ∀ z ∈ upperHalfPlaneSet, (G z).re = u z := by
  sorry

/-- A zero-free holomorphic function in the half-plane has a holomorphic logarithm. -/
theorem exists_exp_eq {E : ℂ → ℂ} (hE : DifferentiableOn ℂ E upperHalfPlaneSet)
    (h0 : ∀ z ∈ upperHalfPlaneSet, E z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L upperHalfPlaneSet ∧
      ∀ z ∈ upperHalfPlaneSet, cexp (L z) = E z := by
  sorry

end CI
