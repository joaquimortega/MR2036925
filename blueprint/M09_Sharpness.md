# M09 Sharpness
`E = π²γ/2`, `b = |B_0(z_0)|`, `J(u) = ∫_1^∞ u(iy) dy/y`.
* **jonesConst_geomSeq_le**: `c_J ≤ jonesConstOf Z_γ u₀ = (∑ u₀(i q^k))/b ≤ A(1+γ) cosh E/(2πγ) = (1+1/γ) cosh E/e`.
* **interpConst_geomSeq_le**: Theorem 1 upper bound. **blaschkeAt_geomSeq_le**: `sinh E ≤ M ≤ e·(∑ u₀)/b ≤ e·A(1+γ)/b = 2π(1+γ)/b`.
* **Asymptotics** (squeeze, `x = E → ∞`: `sinh x/(e^x/2) → 1`, `cosh x/(e^x/2) → 1`, `1+1/γ → 1`):
  `sinh E ≤ M ≤ (1+1/γ) cosh E`; `M/e ≤ c_J ≤ (1+1/γ) cosh E/e`; `2πγ/cosh E ≤ b ≤ 2π(1+γ)/sinh E`; `4γ log 2 · sinh E/(2π(1+γ)) ≤ c_HJ ≤ (2+4γ log 2) cosh E/(2πγ)`. State the four real inequalities as helper lemmas first
  (all quantities finite for `γ > 0`, use `eventually_gt_atTop 0`).
* **theorem1**. Membership: M04. Lower bound: if `k` is in the set, `sinh E ≤ M(Z_γ) ≤ k c_J(Z_γ) ≤ k (1+1/γ) cosh E/e` for all `γ`; if `k = ∞` trivial; else divide and let `γ → ∞`: `e ≤ k`.
* **theorem2**. Let `T` be the set, `k₀ = sInf T`. `e ∈ T` so `k₀ ≤ e`. Any `k ∈ T` satisfies `sinh E ≤ k(2+4γ log 2) cosh E/(2πγ)`, so `k ≥ 2π/(4 log 2) = π/log 4`; so `k₀ ≥ π/log 4 > 0`. `k₀ ∈ T`: if `c_HJ(Z) = ∞` then `k₀·∞ = ∞`; if finite,
  `k ↦ k c_HJ` is continuous, take `k → k₀` in `T` (or `ENNReal.sInf_mul`-type lemma).
* **tsum_apply_exp_mul_I_le**. For `x ∈ [k,k+1]`: `q^k u(i q^k) ≤ e^{x/γ} u(i e^{x/γ})` (`mul_apply_mul_I_le`), so `u(iq^k) ≤ q u(i e^{x/γ})`. Integrate over `[k,k+1]` and sum: `∑ ≤ q ∫_0^∞ u(i e^{x/γ}) dx = qγ J(u)`, substitution `y = e^{x/γ}`.
* **isLeast_extremal_problem**. Membership: `g₀`, `lintegral_extremalMajorant`. Lower bound: `(g,u)` admissible, for all `γ > 0`: `sinh E ≤ M ≤ e (∑ u(i q^k))/b ≤ e q γ J cosh E/(2πγ)`, so `J ≥ (2π/e) tanh E · e^{-1/γ}`; `γ → ∞`.

## After the review
Read the findings for this module in `reviews/rv2_M07_M10.md`: corrected lemma names, compiled shortcuts, details of the steps.

## Implementation notes
* `tsum_apply_exp_mul_I_le` follows rv2 F6: intervals `Ioc q^k q^(k+1)`, no substitution; it is `tsum_ofReal_le_lintegral_div` (M08) with
  `mul_apply_mul_I_le`.
* `theorem2`: `k₀ ∈ T` by `ENNReal.div_le_iff` (rv2 F3).
