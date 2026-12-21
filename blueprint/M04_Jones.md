# M04 Jones
Notation `b_j = blaschkeAt Z j (Z j)`, `u_j(z) = u(toI (Z j) z)`, `c = (jonesConstOf Z u).toReal`. Note `u ≥ |g| ≥ 0` on `U` and `u(i) ≥ |g(i)| = 1`.
* **toI**: `im toI a z = im z / im a`; `toI a a = i`; the map is affine, so harmonicity: write `u = Re G` with `exists_re_eq` and compose (`AnalyticAt`/
  `DifferentiableOn` → `HarmonicAt.re`), then `congr` near each point.
* **sum_mul_exp_neg_sum_le_one**. Prove `∑_{j∈S} t_j e^{-∑_{k∈S, y_k ≤ y_j} t_k} ≤ 1 - e^{-∑_S t}` by strong induction on `S`. `S = ∅` clear. Otherwise let `j₀ ∈ S`
  have maximal `y` (`Finset.exists_max_image`) and `S' = S.erase j₀`, `T' = ∑_{S'} t`, `T = T' + t_{j₀}`. For `j ∈ S'` the inner sum over `S` is ≥ the one over `S'`, so by
  induction these terms contribute ≤ `1 - e^{-T'}`. The term of `j₀` is `t_{j₀} e^{-T}`, and `t e^{-T'-t} ≤ e^{-T'} - e^{-T'-t}` because `1 + t ≤ e^t`.
* **blaschkeAt_pos_of_jonesConstOf_ne_top**. If `b_j = 0`, the term `j` of the sum with `n = j` is `ofReal (u i)/0 = ∞` since `u(i) ≥ 1`.
* **summable_and_tsum_le_jonesConstOf**. `ofReal x / ofReal y = ofReal (x/y)` for `y > 0` (`ENNReal.ofReal_div_of_pos`); sum ≤ `jonesConstOf`;
  `ENNReal.ofReal_tsum_of_nonneg`, `summable` from `ENNReal.tsum ... ≠ ∞`.
* **exists_re_hasSum**. `κ = {j // y_j ≤ y_n}` countable, `v_j = u_j / b_j ≥ 0` harmonic, `v_j = Re H_j`. Summability at every `z ∈ U`: Harnack `v_j(z) ≤ C v_j(z_n)`
  (`exists_harnack`). Let `V(z) = ∑ v_j(z)`. Choose finsets `S m → atTop`, `E_m = exp(-∑_{S m} H_j)`, `|E_m| = exp(-∑_{S m} v_j) ≤ 1`. Montel: a subsequence converges
  locally uniformly to `E`, `|E| = e^{-V} > 0`. So `E` has no zeros, `E = e^{L}` (`exists_exp_eq`), `Re L = -V`; `G = -L`.
  (No Hurwitz theorem is needed.)
* **jones_formula**. Take `B_j` from `exists_norm_eq_blaschkeAt`, `G_n` from the previous result. Let `f_j(z) = B_j(z)/B_j(z_j) · g(toI z_j z) · e^{-a(G_j(z) - G_j(z_j))}`.
  - `|f_j(z)| ≤ (1/b_j) u_j(z) e^{-a U_j(z)} e^{a U_j(z_j)} ≤ (e^{ac}/a) t_j e^{-∑_{y_k ≤ y_j} t_k}` with `t_k = a u_k(z)/b_k ≥ 0`, using `|B_j(z)| ≤ 1`, `U_j(z_j) ≤ c`.
  - for every finset `S`, `∑_{j∈S} |f_j(z)| ≤ e^{ac}/a`: the infinite inner sum is ≥ the sum over `S` with `y_k ≤ y_j` (`sum_le_tsum`), then the Riemann sum lemma.
  - so `∑ w_j f_j(z)` is absolutely summable (`summable_of_sum_le`) with sum `f(z)`, `|f(z)| ≤ K e^{ac}/a` (`0 ≤ K` is a hypothesis because `ι` may be empty).
  - holomorphy: partial sums along `S m → atTop` are holomorphic and uniformly bounded: `differentiableOn_of_tendsto_of_norm_le`.
  - `f(z_k) = w_k`: for `j ≠ k`, `B_j(z_k) = 0` since `|B_j(z_k)| = blaschkeAt Z j (Z k) = 0`; for `j = k` the term is `w_k · 1 · g(i) · 1` (`hasSum_ite_eq`/`hasSum_single`).
* **interpConst_le_exp_mul_jonesConstOf**. If `jonesConstOf = ∞` the right side is `∞`. If `ι` is empty, `interpConst = 0` (`f = 0`). Otherwise `c ≥ u(i)/b_j ≥ 1 > 0` (`b_j ≤ 1`);
  take `a = 1/c`, `K = 1`: the bound is `e·c`.
* **interpConst_le_exp_mul_jonesConst**: `ENNReal.mul_iInf_of_ne` (constant ≠ 0, ∞) and `le_iInf`.

## After the review
Finding 8 of rv1: use `AnalyticAt.harmonicAt_re`.

## Implementation notes
Proved as planned. The bound of the partial sums `∑_{j∈S} |w_j f_j(z)|` is the private lemma `sum_norm_jonesTerm_le`.
`IsLeastHarmonicMajorant.nonneg` (`u ≥ 0`) and `IsAdmissible.one_le_apply_I` (`u(i) ≥ 1`) are shared with M06, M09 and M10.
