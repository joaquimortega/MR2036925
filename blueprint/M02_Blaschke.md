# M02 Blaschke
Depends on M01. All factors `pdist z (Z k) ∈ [0,1]`.
* **hasProd_blaschkeAt**. The partial products over finsets are antitone and bounded below by 0, so they converge to their infimum
  (`tendsto_atTop_ciInf`); hence `Multipliable` and `HasProd` to the `tprod`. `HasProd` is with respect to the unconditional filter.
* **nonneg, le_prod, le_one**: `ge_of_tendsto`/`le_of_tendsto`, antitone partial products; `S = ∅` for `≤ 1`. (For nonneg without
  hypotheses: if not multipliable the `tprod` is `1`; otherwise a limit of nonnegative numbers.)
* **blaschkeAt_eq_zero**: `blaschkeAt_le_prod` with `S = {k}`, `pdist (Z k) (Z k) = 0`.
* **norm_le_mul_blaschkeAt**: for each finset `S` of `{k // k ≠ j}`, `norm_le_mul_prod_pdist` for the restricted sequence; pass to the limit.
* **two_mul_im_mul_norm_deriv_le**: divide `f` by the factor of `Z j` (`exists_eq_mul_sub_div_sub_conj`): `f = h (z - z_j)/(z - z̄_j)`, `|h| ≤ C`, `h(z_k) = 0` for
  `k ≠ j`. So `|h(z_j)| ≤ C blaschkeAt Z j z_j`; and `f'(z_j) = h(z_j)/(2 i y_j)`.
* **exists_norm_eq_blaschkeAt**. `{k // k ≠ j}` countable: choose an exhausting sequence of finsets `S n` tending to `atTop`
  (`Filter.exists_seq_tendsto` for `atTop` on `Finset κ`, `κ` countable). `B n = ∏_{k ∈ S n} (z - z_k)/(z - z̄_k)` is holomorphic, bounded by 1; Montel gives a subsequence
  converging to `B`; `|B n z| → blaschkeAt Z j z` by HasProd.

## After the review
Finding 4 of rv1: `blaschkeAt_eq_zero` in one line.

## Implementation notes
Proved as planned.
`antitone_prod_pdist` (private): the partial products decrease. `blaschkeAt_apply_equiv`: `|B_j(z_j)|` is invariant under permutations of the
indices that preserve `pdist`; used for `Z_γ` (M07) and for the rows `i + εk` (M10).
