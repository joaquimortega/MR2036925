# M10 Chain
* **chain**: M04, M05, M06, `mul_le_mul_left'`.
* **rowSeq**: `z_k = i + εk`, all heights 1. **blaschkeAt_rowSeq**: translation invariance of `pdist`, reindexing as in M07. **pos**: `f(z) = 1 - e^{2πi(z-i)/ε}`, `|f| ≤ 1 + e^{2π/ε}`, zeros at all `z_k`, `|f'(z_0)| = 2π/ε`; `two_mul_im_mul_norm_deriv_le`.
* **jonesConstOf_rowSeq**: the condition on heights is always true; `toI z_j z_n = i + ε(n-j) = rowSeq ε (n-j)`; reindex.
* **havinJonesConst_rowSeq_le**. Terms `4·2/|z_j - z̄_n|² = 8/(ε²m²+4)`, `m = j-n`. `∑_{m∈ℤ} = 2 + 2∑_{m≥1} ≤ 2 + 2∫_0^∞ 8/(ε²x²+4) dx = 2 + 4π/ε`.
* **four_pi_le_lintegral**. Assume the integral `m` is finite. `u = c im z + P[ν]`; `c = 0` (else `u(x+i) ≥ c`, infinite integral). `∫ P(x+iy,t) dx = 1`, Tonelli: `∫ u(x+iy) dx = ν(ℝ) = m` for all `y > 0`; and `u(z) ≤ m/(π im z)`.
  Fix `δ ∈ (0,1)`, `k(z) = g(z+iδ)`: bounded by `S = m/(πδ)` on `U` and `∫|k(x+iy)|dx ≤ m` for `y ≥ 0`; so `k ∈ H²` (`∫|k|² ≤ S m`), continuous on the closed half-plane, boundary values `k(t) = g(t+iδ)`, `∫|k(t)|dt ≤ m`.
  Tau Ceti `MemUpperHalfPlaneHardy` (Hardy/Cauchy.lean): `k(i) = (1/2πi)∫ k(t)/(t-i) dt` and `∫ k(t)/(t+iR) dt = 0` for all `R > 0`. Multiply the latter by `iR`, `R → ∞`, dominated convergence: `∫ k = 0`.
  Therefore `∫ k(t) (t+i)/(t-i) dt = ∫ k + 2i ∫ k(t)/(t-i) dt = 2i·2πi k(i) = -4π k(i)`, and `|(t+i)/(t-i)| = 1`: `4π|g(i+iδ)| ≤ m`. Let `δ → 0`.
* **lintegral_le_tsum_rowSeq**. Harnack in `ball (i+εk) 1 ⊂ U` (`harnack_inequality_center`): for `|x - εk| ≤ ε`: `u(x+i) ≤ (1+ε)/(1-ε) u(i+εk)`. Integrate over `[εk, ε(k+1))`, sum over `k`.
* **le_jonesConst_rowSeq**: for each admissible `(g,u)`: `4π ≤ ∫ ≤ ε(1+ε)/(1-ε) ∑ u(z_k)`; divide by `b`; `le_iInf`.
* **chain_sharp**. Memberships: `chain`. First and third lower bounds: `characteristics_of_unique` with `ι = Unit`, `Z = i`. Second: `k` in the set, `ε → 0`: `(4π/ε)(1-ε)/(1+ε)/b ≤ k(2+4π/ε)/b`, `0 < b < ∞`, so `(1-ε)/(1+ε) ≤ k(1+ε/(2π))`, so `1 ≤ k`.

## After the review
Read the findings for this module in `reviews/rv2_M07_M10.md`: corrected lemma names, compiled shortcuts, details of the steps.

## Implementation notes
* `havinJonesConst_rowSeq_le`: the row sum is the private lemma `tsum_row_le`.
* `four_pi_le_lintegral` is split into `lintegral_line_eq` (representation, all horizontal lines),
  `memUpperHalfPlaneHardy_two_of_lintegral_le` (bounded with bounded `L¹` norms on the lines implies `H²`),
  `integral_eq_zero_of_integral_div_add_mul_I` and `four_pi_mul_norm_le`.
* `blaschkeAt_rowSeq` is a case of `blaschkeAt_apply_equiv` (M02).
