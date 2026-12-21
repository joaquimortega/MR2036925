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
  have h1 : ∀ k : {k // k ≠ j}, pdist z (Z k) ≤ 1 := fun k ↦ (pdist_lt_one hz (hZ.im_pos k)).le
  have hanti : Antitone fun S : Finset {k // k ≠ j} ↦ ∏ k ∈ S, pdist z (Z k) := by
    classical
    intro S T hST
    simp only
    rw [← Finset.prod_sdiff hST]
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ pdist_nonneg _ _)
      (Finset.prod_le_one₀ (fun _ _ ↦ pdist_nonneg _ _) fun k _ ↦ h1 k)
  have h : HasProd (fun k : {k // k ≠ j} ↦ pdist z (Z k))
      (⨅ S : Finset {k // k ≠ j}, ∏ k ∈ S, pdist z (Z k)) :=
    tendsto_atTop_ciInf hanti
      ⟨0, forall_mem_range.2 fun _ ↦ Finset.prod_nonneg fun _ _ ↦ pdist_nonneg _ _⟩
  exact h.multipliable.hasProd

theorem blaschkeAt_nonneg (Z : ι → ℂ) (j : ι) (z : ℂ) : 0 ≤ blaschkeAt Z j z := by
  by_cases h : Multipliable fun k : {k // k ≠ j} ↦ pdist z (Z k)
  · exact ge_of_tendsto' h.hasProd fun _ ↦ Finset.prod_nonneg fun _ _ ↦ pdist_nonneg _ _
  · rw [blaschkeAt, tprod_eq_one_of_not_multipliable h]
    exact zero_le_one

theorem blaschkeAt_le_prod (hZ : IsSequence Z) (j : ι) {z : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (S : Finset {k // k ≠ j}) : blaschkeAt Z j z ≤ ∏ k ∈ S, pdist z (Z k) := by
  classical
  refine le_of_tendsto (hasProd_blaschkeAt hZ j hz) ?_
  filter_upwards [eventually_ge_atTop S] with T hT
  rw [← Finset.prod_sdiff hT]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ pdist_nonneg _ _)
    (Finset.prod_le_one₀ (fun _ _ ↦ pdist_nonneg _ _)
      fun k _ ↦ (pdist_lt_one hz (hZ.im_pos k)).le)

theorem blaschkeAt_le_one (hZ : IsSequence Z) (j : ι) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    blaschkeAt Z j z ≤ 1 := by
  simpa using blaschkeAt_le_prod hZ j hz ∅

theorem blaschkeAt_eq_zero (Z : ι → ℂ) {j k : ι} (hkj : k ≠ j) :
    blaschkeAt Z j (Z k) = 0 := by
  exact tprod_of_exists_eq_zero ⟨⟨k, hkj⟩, by simp [pdist]⟩

/-- The Schwarz lemma for the zeros `z_k`, `k ≠ j`. -/
theorem norm_le_mul_blaschkeAt (hZ : IsSequence Z) (j : ι) {f : ℂ → ℂ} {C : ℝ}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet) (hC : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ C)
    (h0 : ∀ k, k ≠ j → f (Z k) = 0) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ‖f z‖ ≤ C * blaschkeAt Z j z := by
  have hZ' : IsSequence fun k : {k // k ≠ j} ↦ Z k :=
    ⟨hZ.injective.comp Subtype.val_injective, fun k ↦ hZ.im_pos k⟩
  exact ge_of_tendsto' ((hasProd_blaschkeAt hZ j hz).const_mul C) fun S ↦
    norm_le_mul_prod_pdist hf hC hZ' S (fun k _ ↦ h0 k k.property) hz

/-- A lower bound for `|B_j(z_j)|` from a bounded function that vanishes on the sequence. -/
theorem two_mul_im_mul_norm_deriv_le (hZ : IsSequence Z) (j : ι) {f : ℂ → ℂ} {C : ℝ}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet) (hC : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ C)
    (h0 : ∀ k, f (Z k) = 0) : 2 * (Z j).im * ‖deriv f (Z j)‖ ≤ C * blaschkeAt Z j (Z j) := by
  have hj := hZ.im_pos j
  obtain ⟨h, hh, hhC, hfh⟩ := norm_le_mul_pdist hf hC hj (h0 j)
  have hne : ∀ k, Z k - conj (Z j) ≠ 0 := by
    intro k hk
    have := congrArg Complex.im hk
    simp only [sub_im, conj_im, zero_im] at this
    linarith [hZ.im_pos k]
  have hh0 : ∀ k, k ≠ j → h (Z k) = 0 := by
    intro k hk
    have e := hfh (Z k) (hZ.im_pos k)
    rw [h0 k] at e
    exact (mul_eq_zero.1 e.symm).resolve_right
      (div_ne_zero (sub_ne_zero.2 (hZ.injective.ne hk)) (hne k))
  have hB := norm_le_mul_blaschkeAt hZ j hh hhC hh0 (z := Z j) hj
  have hU := isOpen_upperHalfPlaneSet.mem_nhds (show Z j ∈ upperHalfPlaneSet from hj)
  have hd : HasDerivAt (fun z ↦ h z * ((z - Z j) / (z - conj (Z j))))
      (h (Z j) / (Z j - conj (Z j))) (Z j) := by
    have h2 := ((hasDerivAt_id (Z j)).sub_const (Z j)).fun_div
      ((hasDerivAt_id (Z j)).sub_const (conj (Z j))) (hne j)
    refine ((hh.differentiableAt hU).hasDerivAt.fun_mul h2).congr_deriv ?_
    have := hne j
    simp only [id_eq, sub_self, zero_div, mul_zero, zero_add]
    field_simp
    ring
  have hdf : deriv f (Z j) = h (Z j) / (Z j - conj (Z j)) :=
    (hd.congr_of_eventuallyEq (eventually_of_mem hU hfh)).deriv
  have hn : ‖Z j - conj (Z j)‖ = 2 * (Z j).im := by
    rw [sub_conj]
    simp [abs_of_pos hj]
  rw [hdf, norm_div, hn, mul_div_cancel₀ _ (by positivity)]
  exact hB

/-- The Blaschke product with the factor of `z_j` removed. -/
theorem exists_norm_eq_blaschkeAt [Countable ι] (hZ : IsSequence Z) (j : ι) :
    ∃ B : ℂ → ℂ, DifferentiableOn ℂ B upperHalfPlaneSet ∧
      ∀ z ∈ upperHalfPlaneSet, ‖B z‖ = blaschkeAt Z j z := by
  obtain ⟨S, hS⟩ := exists_seq_tendsto (atTop : Filter (Finset {k // k ≠ j}))
  let B : ℕ → ℂ → ℂ := fun n z ↦ ∏ k ∈ S n, (z - Z k) / (z - conj (Z k))
  have hne : ∀ z ∈ upperHalfPlaneSet, ∀ k, z - conj (Z k) ≠ 0 := by
    intro z hz k h
    have := congrArg Complex.im h
    simp only [sub_im, conj_im, zero_im] at this
    have hz' : 0 < z.im := hz
    linarith [hZ.im_pos k]
  have hBd : ∀ n, DifferentiableOn ℂ (B n) upperHalfPlaneSet := fun n ↦
    DifferentiableOn.fun_finsetProd fun k _ z hz ↦ by
      have := hne z hz k
      exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := assumption))
  have hBn : ∀ n z, ‖B n z‖ = ∏ k ∈ S n, pdist z (Z k) := fun n z ↦ norm_prod _ _
  have hB1 : ∀ n, ∀ z ∈ upperHalfPlaneSet, ‖B n z‖ ≤ 1 := fun n z hz ↦ by
    rw [hBn]
    exact Finset.prod_le_one₀ (fun _ _ ↦ pdist_nonneg _ _)
      fun k _ ↦ (pdist_lt_one hz (hZ.im_pos k)).le
  obtain ⟨F, φ, hφ, hF, -, hlim⟩ := exists_subseq_tendstoLocallyUniformlyOn hBd hB1
  refine ⟨F, hF, fun z hz ↦ tendsto_nhds_unique (hlim.tendsto_at hz).norm ?_⟩
  simp only [hBn]
  exact (hasProd_blaschkeAt hZ j hz).comp (hS.comp hφ.tendsto_atTop)

end CI
