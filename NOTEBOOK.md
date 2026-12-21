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
Theorem 1 needs. For the lower bound in (9) one needs an estimate uniform in `g`: by Harnack `y u(iy)` increases, so `∑_{k≥0} u(ie^{k/γ}) ≤ e^{1/γ} γ ∫_1^∞ u(iy) dy/y`, and an analogous lower bound.

## N-05 (T). Change of variables for `t < 0` (p. 395)
`∫_0^∞ |g(te^x)| dx = ∫_t^∞ |g(u)|/u du` holds for `t > 0`; for `t < 0` it is `∫_{-∞}^t |g(u)|/|u| du`. The result with `arctan t / t` is right.

## N-06 (T). (p. 394)
"`f̃(e^{2/γ}z) = f(z)`" should be "`f̃(e^{2/γ}z) = f̃(z)`".

## N-07 (S). No comparison of `B` with `F` (pp. 393–395)
With `S(z) = sin(πγ log(-iz))` one has `|S| ≤ cosh(π²γ/2)` in the half-plane and `|S| ≥ sinh(π²γ/2)` near its boundary, and Schwarz's lemma and the maximum principle give the exact inequalities
`|B_k(z_k)| ≥ 2πγ/cosh(π²γ/2)` and `M(Z_γ) ≥ sinh(π²γ/2)`.

## N-08 (S). The extremal problem (pp. 395–396)
For the sharpness of (2) only the upper bound for `c_J(Z_γ)` given by `g₀` is needed. Conversely (2) and `M(Z_γ) ≥ sinh(π²γ/2)` show that `g₀` is extremal and give the lower bound in (9).

## N-09 (S). Averages (p. 394)
`(1/m) ∑_{k<m} (-1)^k f(e^{k/γ}z)` converges along a subsequence to a solution with (7); the two steps of the paper can be merged and the decomposition `f = g + hB` is not needed.

## N-10 (G). Sharpness of (3) (p. 393)
`c_H ≤ M` and `c_HJ ≤ 2c_H` are equalities for one point. `c_J ≤ c_HJ` is sharp for `Z = (i + εk)_{k∈ℤ}`, `ε → 0`: `∑_k u(i+εk) ∼ ε⁻¹∫ u(x+i) dx ≥ 4π/ε` by the point bound for `H¹`, with equality for `g = -4/(z+i)²`.
