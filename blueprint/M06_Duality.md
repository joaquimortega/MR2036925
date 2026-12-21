# M06 Duality
* **norm_sum_div_blaschke_le**. `B(z) = ∏_{l∈S} (z - a_l)/(1 - ā_l z)` (or Tau Ceti `blaschkeFactor`, with `norm_blaschkeFactor_eq_one` on the circle). `B` has simple zeros at the `a_j` in the closed disc and
  `B'(a_j) = (1/(1-|a_j|²)) ∏_{l≠j}(a_j - a_l)/(1 - ā_l a_j)`. Let `r_j = f(a_j)/B'(a_j)` (this is the summand). `F = f - B·∑_j r_j/(z - a_j)`, with the removable values, is holomorphic in the
  disc and vanishes at each `a_j`; so `f/B - ∑ r_j/(z-a_j)` extends holomorphically (`exists_eq_mul_of_simple_zeros` with `s = B`, on `ball 0 1`). For `max|a_j| < r < 1`: Cauchy: `∮_{|z|=r} (f/B - ∑ r_j/(z-a_j)) dz = 0` and
  `∮ dz/(z-a_j) = 2πi` (`circleIntegral.integral_sub_inv_of_mem_ball`), so `∑ r_j = (1/2πi)∮_{|z|=r} f/B dz`, of modulus ≤ `r C / min_{|z|=r}|B|`. As `r → 1`, `min_{|z|=r}|B| → 1`, by uniform continuity of `|B|` on the closed
  disc and `|B| = 1` on the circle. (Alternative with less analysis: induction on `S` by Schwarz–Pick steps is not simpler; use the residue proof.)
* **sum_div_prod_pdist_le_interpConst**. Fix `k`; `a_j = (z_j - z_k)/(z_j - z̄_k)`, `ψ(w) = (z_k - z̄_k w)/(1 - w)` maps the disc into `U` and `ψ(a_j) = z_j`. Identities: `1 - |a_j|² = 4y_k y_j/|z_k - z̄_j|²` (`one_sub_pdist_sq`),
  `|(a_j - a_l)/(1 - ā_l a_j)| = pdist z_j z_l`: `a_j - a_l = (z_j - z_l)(z_k - z̄_k)/((z_j - z̄_k)(z_l - z̄_k))`, `1 - ā_l a_j = (z_j - z̄_l)(z_k - z̄_k)/((z_j-z̄_k)(z̄_l - z_k))` up to sign: check with `field_simp; ring`.
  Choose `w_j` (`j ∈ S`) unimodular with `w_j/∏_{l}(…) = 1/∏ pdist` (`w = Π/|Π|`, `Π ≠ 0`), `w_j = 0` for `j ∉ S`; `f` from `exists_interpolation_of_interpConst_ne_top` with `K = 1`; apply the disc lemma to `f∘ψ`.
* **havinConst_le_interpConst**. May assume `M ≠ ∞`. Fix `k`, a finset `S₀`; show `∑_{j∈S₀} ofReal(t_j)/ofReal(b_j) ≤ M`. For `S ⊇ S₀`, `∑_{j∈S₀} t_j/∏_{l∈S\j} pdist ≤ M` by the previous lemma (nonnegative terms). Let `S → atTop`: the products tend
  to `b_j` (HasProd; `S.erase j` corresponds to a finset of the subtype `{l // l ≠ j}`: `Finset.subtype`), and `x ↦ ofReal t / ofReal x` is continuous (`ENNReal.Tendsto.const_div`, `t_j ≠ ∞`).
* **inv_carlesonDelta_le_havinConst**. The term `j = k` of the sum is `4y²/|2iy|² / b_k = 1/b_k`. `(⨅ x)⁻¹ = ⨆ x⁻¹` (`ENNReal.inv_iInf`).
* **havinConst_le_log**. `0 < δ ≤ b_k ≤ 1`, `δ ≠ ∞`. For each `k`: `∑_j t_j/b_j ≤ δ⁻¹ ∑_j t_j`, `t_k = 1`, and for `j ≠ k` `t_j = 1 - pdist² ≤ -2 log pdist z_k z_j`. Over a finset `S` of `{j ≠ k}`: `∑_S t_j ≤ -2 log ∏_S pdist ≤ -2 log b_k ≤ 2 log(1/δ)`.
  So `∑_j t_j ≤ 1 + 2 log (1/δ)`.
* **interpConst_le_log**: `M ≤ e c_HJ ≤ 2e c_H` and the previous bound.
* **isInterpolating_iff_carlesonDelta_pos**. Empty `ι`: `δ = ∞ > 0` and the problem is trivial. Otherwise `interpConst_lt_top_iff`, `δ⁻¹ ≤ c_H ≤ M < ∞` gives `δ ≠ 0`; conversely `interpConst_le_log`.
* **characteristics_of_unique**. `b = 1` (empty product). `c_H = 4y²/(4y²) = 1`; `c_HJ = 4y·2y/(4y²) = 2`. `M ≤ 1` by constants; `M ≥ c_H = 1`. `c_J ≤ 1` with `g = 1`, `u = 1`; `c_J ≥ 1` as `u(i) ≥ |g(i)| = 1`.

## After the review
Findings 10–12 of rv1 correct the proof of `norm_sum_div_blaschke_le` (explicit `g_j = B/(z-a_j)`, dilates `f(rz)` on `|z| = 1`) and the signs in `sum_div_prod_pdist_le_interpConst`: follow them. `ψ = ofDisc (Z k)` from M01.

## Implementation notes
* `norm_sum_div_blaschke_le`: dilation `f(tz)` and limit `t → 1`. For `f` holomorphic near the closed disc
  (`norm_sum_div_blaschke_le_aux`), `f = hB + ∑ r_j g_j` is the lemma `exists_eq_mul_add_sum` (interpolation at simple zeros), and the
  integral over `|z| = 1` is `norm_sum_le_of_eqOn_sphere`. `|B| = 1` on the circle: `TauCeti.norm_blaschkeFactor_eq_one`.
* The invariance of the pseudohyperbolic distance under the Cayley transform is `norm_sub_div_one_sub_conj_mul`.
