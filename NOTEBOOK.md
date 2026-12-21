# Notebook

Mistakes, gaps, clarifications and possible simplifications found in

> A. Nicolau, J. Ortega-Cerdà, K. Seip, *The constant of interpolation*, Pacific J. Math. **213** (2004), 389–398 (MR2036925)

while formalizing it. Pages are those of the printed article. **E** error, **G** gap, **T** typo or slip, **C** clarification,
**S** simplification. "Lean" names the declaration (namespace `CI`) that settles the entry.

| Entry | Page | Kind | Subject | Lean |
|---|---|---|---|---|
| N-01 | 389 | T | Pick matrices lack a factor `i` | – |
| N-02 | 390 | T | `inf_{j≠k}` in the definition of `δ(Z)` | `carlesonDelta` |
| N-03 | 391 | C | The hypothesis that `U_k` is harmonic follows from `c_J(Z,g) < ∞` | `exists_re_hasSum` |
| N-04 | 395 | G | (8): the Riemann-sum asymptotics are not uniform in `g` | `tsum_apply_exp_mul_I_le` |
| N-05 | 395 | T | Inner integral `∫_t^∞ |g(u)|/u du` for `t < 0` | – |
| N-06 | 394 | T | `f̃(e^{2/γ}z) = f(z)` should read `f̃(z)` | – |
| N-07 | 393–394 | S | `B` need not be compared with `F` | `sinh_le_interpConst_geomSeq`, `div_cosh_le_blaschkeAt_geomSeq` |
| N-08 | 395–396 | S | Sharpness needs only `g₀`, not its optimality; optimality then follows | `theorem1`, `isLeast_extremal_problem` |
| N-09 | 394 | S | One averaging step gives an antiperiodic solution | `exists_antiperiodic` |
| N-10 | 393 | G | "each of the inequalities in (3) is sharp" is stated without proof | `chain_sharp` |
| N-11 | 391 | C | The lower Riemann sum needs finite subsets; convergence and holomorphy of the series | `sum_mul_exp_neg_sum_le_one`, `jones_formula` |
| N-12 | 391–392 | C | Convention for sequences that fail the Blaschke condition | `blaschkeAt`, `jonesConstOf` |
| N-13 | 392 | C | `g = -4/(z+i)²` gives Jones' formula only up to the weights `1/|B_k(z_k)|` | `jones_formula` |
| N-14 | 393 | C | The "calculus argument" for the bound by `δ(Z)` | `havinConst_le_log` |
| N-15 | 393 | C | Signs in the product `B(γ,z)` | – |
| N-16 | 394 | G | "`F/B` is an outer function" needs an argument at `0` and `∞` | – (not used) |
| N-17 | 394 | C | The peaks of `|B|` on `iℝ⁺` | – (not used) |
| N-18 | 396 | C | `(z+i)^{-1}g ∈ H¹` is not a misprint | – |
| N-19 | 396 | G | The reduction of the extremal problem to `H²` is not written out | `isLeast_extremal_problem` |
| N-20 | passim | T | Slips | – |
| N-21 | 390 | S | Carleson's theorem follows from (3) and the bound by `δ(Z)` | `isInterpolating_iff_carlesonDelta_pos` |

## N-01 (T). Pick's matrices (p. 389)
Printed: `((1 - w̄_j w_k)/(z_j - z̄_k))`. The diagonal entries are `(1-|w_j|²)/(2iy_j)`, imaginary, so the matrix cannot be positive semi-definite. A factor `i` is missing:
`i(1 - w̄_j w_k)/(z_j - z̄_k)`. The kernel of Pick's theorem has `w_j w̄_k` with `z_j - z̄_k`; since the condition runs over all `w` with `|w_j| ≤ 1/C`, a set
invariant under conjugation, that exchange is harmless.

## N-02 (T). Definition of `δ(Z)` (p. 390)
Printed `inf_{j≠k} ∏_{k≠j}`. The infimum is over `j` only.

## N-03 (C). Harmonicity of `U_k` (p. 391)
"We assume further that `g` is such that `U_k` defines a harmonic function". By Harnack a sum of positive harmonic functions that converges at `z_k` converges to a harmonic function; so
the assumption holds as soon as `c_J(Z,g) < ∞`, and it can be dropped if `c_J(Z,g) = ∞` is allowed.

## N-04 (G). Uniformity in `g` (pp. 395–396)
The infimum over `g` in (8) is taken for each `γ`, and then the sum is replaced by an integral "`∼`" that depends on `g`. This gives an upper bound for `c_J(Z_γ)` (fix `g = g₀`), which is all that
Theorem 1 needs. For the lower bound in (9) through (8) one needs an
estimate uniform in `g`: `u(iy)/y` decreases (Harnack), so `∑_{k≥0} u(ie^{k/γ}) ≥ e^{-1/γ} γ ∫_1^∞ u(iy) dy/y`. By N-08 this is not needed: (2) and (6) give the lower bound in (9). The opposite
inequality `∑_{k≥0} u(ie^{k/γ}) ≤ e^{1/γ} γ ∫_1^∞ u(iy) dy/y` (`y u(iy)` increases) gives the optimality of `g₀`.

## N-05 (T). Change of variables for `t < 0` (p. 395)
`∫_0^∞ |g(te^x)| dx = ∫_t^∞ |g(u)|/u du` holds for `t > 0`; for `t < 0` it is `∫_{-∞}^t |g(u)|/|u| du`. The result with `arctan t / t` is right.

## N-06 (T). (p. 394)
"`f̃(e^{2/γ}z) = f(z)`" should be "`f̃(e^{2/γ}z) = f̃(z)`".

## N-07 (S). No comparison of `B` with `F` (pp. 393–395)
With `S(z) = sin(πγ log(-iz))` one has `|S| ≤ cosh(π²γ/2)` in the half-plane and `|S| ≥ sinh(π²γ/2)` on its boundary, and Schwarz's lemma and the maximum principle give the exact inequalities
`|B_k(z_k)| ≥ 2πγ/cosh(π²γ/2)` and `M(Z_γ) ≥ sinh(π²γ/2)`.

## N-08 (S). The extremal problem (pp. 395–396)
For the sharpness of (2) only the upper bound for `c_J(Z_γ)` given by `g₀` is needed. Conversely (2) and `M(Z_γ) ≥ sinh(π²γ/2)` show that `g₀` is extremal and give the lower bound in (9).

## N-09 (S). Averages (p. 394)
`(1/m) ∑_{k<m} (-1)^k f(e^{k/γ}z)` converges along a subsequence to a solution with (7); the two steps of the paper can be merged and the decomposition `f = g + hB` is not needed.

## N-10 (G). Sharpness of (3) (p. 393)
`c_H ≤ M` and `c_HJ ≤ 2c_H` are equalities for one point. `c_J ≤ c_HJ` is sharp for `Z = (i + εk)_{k∈ℤ}`, `ε → 0`: `∑_k u(i+εk) ∼ ε⁻¹∫ u(x+i) dx ≥ 4π/ε` by the point bound for `H¹`, with equality for `g = -4/(z+i)²`.

## N-11 (C). The Riemann sum (p. 391)
The points of an infinite sequence need not be ordered by height (heights may be dense or accumulate at 0). For a finite set of indices, ordered by `y_j`, the sum is a lower Riemann sum; dropping
terms from `U_j` only increases it, so the bound holds for all finite partial sums and then for the series. This also gives its absolute convergence, and the holomorphy of `f` as a bounded limit. Equal heights only decrease the sum.

## N-12 (C). Sequences without Blaschke product (pp. 391–392)
Theorems 1 and 2 are stated for every sequence, but `B` exists only under the Blaschke condition. If it fails, `|B_j(z_j)|` is the product `∏_{k≠j}|(z_j - z_k)/(z_j - z̄_k)| = 0`, and the characteristics are `+∞`.

## N-13 (C). The original formula (p. 392)
With `g = -4/(z+i)²` the exponent is that of p. 390 with weights `1/|B_k(z_k)|`, bounded above and below when `δ(Z) > 0`.

## N-14 (C). The bound by `δ(Z)` (p. 393)
`4y_jy_k/|z_k - z̄_j|² = 1 - ρ² ≤ -2 log ρ` with `ρ` the pseudohyperbolic distance of `z_j` and `z_k`, `j ≠ k`. Hence `c_H(Z) ≤ (1 + 2 log(1/δ(Z)))/δ(Z)`.

## N-15 (C). Signs (p. 393)
"The signs have been chosen so that `iB'(i) > 0`, which ensures convergence": the convergence comes from the change of sign between `k ≤ 0` and `k > 0`, not from `iB'(i) > 0`.

## N-16 (G). `F/B` is outer (p. 394)
`F/B` is zero-free, continuous on the closed half-plane minus `0`, and `|F/B|` is invariant under `z ↦ e^{1/γ}z`; by compactness `log|F/B|` is bounded, which excludes singular factors at `0` and `∞`.

## N-17 (C). The peaks (p. 394)
`d/ds log|B(ie^s)| = ∑_k 1/sinh(s - k/γ)` decreases on `(0, 1/γ)` and vanishes at the midpoint by symmetry.

## N-18 (C). The class of `g` (p. 396)
On p. 391 the condition is `(z+i)^{-2}g ∈ H¹`; on p. 396 it is `(z+i)^{-1}g ∈ H¹`, because `arctan t/t` is comparable to `1/(1+|t|)` and the integral is finite only for this smaller class.

## N-19 (G). Reduction to `H²` (p. 396)
Dividing by a Blaschke product only increases `|g(i)|`. If `g` has no zeros, `g = ψh²` with `h ∈ H²`, the integral is `‖h‖₂²`, and `|h(i)|² ≤ ‖h‖₂²/(4π)` with equality for multiples of `1/(z+i)`.

## N-20 (T). Slips
p. 390: `‖f‖` → `‖f‖_∞`; pp. 390, 391: `a` can be chosen freely among the *positive* numbers; p. 392: `[2.2662…, 2.7183…]` are rounded values, not the first digits; p. 394: "can expressed" → "can be expressed"; "for real `y`" → "for `y > 0`"; p. 395: "because it is real on `iℝ`" →
"because it is real on `iℝ⁺`, `φ(i) = 1` and `φ(ie^{1/γ}) = -1`"; p. 396: `dt` is missing in the integral of `4/(t²+1)`; p. 397: "Acknowledgments. .".

## N-21 (S). Carleson's theorem (p. 390)
The paper quotes it. It follows from the inequalities of the paper: `1/δ(Z) ≤ c_H(Z) ≤ M(Z) ≤ (2e + 4e log(1/δ(Z)))/δ(Z)`.
