# Audit of the printed paper (MR2036925), pp. 389–398

Part 1 was made from the PDF before reading `NOTEBOOK.md`; Part 2 compares. Kinds: **E** error, **G** gap, **T** typo or slip, **C** clarification, **S** simplification.
All theorems and all final constants are correct. No error affects a result. `E = π²γ/2`, `q = e^{1/γ}`.

## 1. Findings
| # | Page | Kind | Printed | Correction | Justification |
|---|---|---|---|---|---|
| A1 | 389 | T | `((1 - w̄_j w_k)/(z_j - z̄_k))` positive semi-definite | multiply by `i` | the diagonal is `(1-|w_j|²)/(2iy_j)`. The place of the conjugate (`w̄_j w_k` instead of `w_j w̄_k`) is harmless: the condition is over all `w`, a set closed under conjugation |
| A2 | 390 | T | `δ(Z) = inf_{j≠k} ∏_{k≠j}` | `inf_j ∏_{k≠j}` | `k` is bound by the product |
| A3 | 390 | T | `‖f‖ ≤ C‖(w_j)‖_∞` | `‖f‖_∞` | as elsewhere |
| A4 | 390, 391 | T | "`a` can be chosen freely" | "`a > 0`" | the estimate divides by `a` and uses `e^{-aU_j}` with `a > 0` |
| A5 | 391 | C | "We assume further that … `U_k` defines a harmonic function" | drop it, with `c_J(Z,g) = ∞` when the series diverges | Harnack: a series of positive harmonic functions convergent at `z_k` converges locally uniformly |
| A6 | 391 | C | "the latter sum is a lower Riemann sum" | add: for a finite set of indices, ordered by `y_j`; then take the supremum | an infinite sequence need not be ordered by height (heights may be dense or accumulate at 0), and heights may coincide; ties only decrease the sum. The same estimate gives absolute convergence of the series for `f`, and bounded finite partial sums give holomorphy; the paper does not comment on either |
| A7 | 391–392 | C | `c_J`, `c_HJ`, `c_H`, `B_j` for general `Z` | if `Z` fails the Blaschke condition put `B_j(z_j) = 0`, characteristics `= ∞` | Theorems 1 and 2 are stated "for every sequence", but `B` exists only under the Blaschke condition; `B_j` is defined up to a unimodular constant |
| A8 | 392 | C | "This choice of `g` corresponds to the original version of Jones' formula" | "… up to the weights `1/|B_k(z_k)|` in the exponent" | with `g = -4/(z+i)²` the exponent is `-ai ∑ 4 y_k/((z-z̄_k)|B_k(z_k)|) + …`; the formula on p. 390 has no `|B_k(z_k)|` |
| A9 | 392 | T | `[2.2662…, 2.7183…]` | `[2.2661…, 2.7182…]` or `≈ [2.2662, 2.7183]` | `π/log 4 = 2.26618007…`, `e = 2.71828…`: the printed digits are rounded, not truncated |
| A10 | 393 | G | "it may be checked that each of the inequalities in our chain (3) is sharp" | give examples | `c_H = M`, `c_HJ = 2c_H` for one point (two points are not needed for the first); `c_J ≤ c_HJ`: `Z = (i+εk)_{k∈ℤ}`, `ε → 0`, and `∫u(x+i)dx ≥ 4π|g(i)|` |
| A11 | 393 | C | "a calculus argument" | `4y_jy_k/|z_k-z̄_j|² = 1-ρ_{jk}² ≤ -2 log ρ_{jk}` for `j ≠ k` | so `c_H ≤ (1+2log(1/δ))/δ` and the printed constant `(2e+4e log(1/δ))/δ` is right |
| A12 | 393 | C | "The signs have been chosen so that `iB'(i) > 0`, which ensures convergence" | "The signs ensure convergence, and `iB'(i) > 0`" | a finite number of signs, or a global one, does not matter for convergence; what matters is that the factors tend to 1 at both ends |
| A13 | 394 | G | "is an outer function" | add a reason | `F/B` is zero free, invariant under `z ↦ qz`, and continuous and nonzero on the closed half-plane minus 0; by compactness of a fundamental region `log|F/B|` is bounded, which excludes singular factors at 0 and ∞. The value of the supremum is `-log(1-e^{-π²γ})`, so the asymptotics are right |
| A14 | 394 | C | "We check that … the modulus of `B` peaks at" | add a reason | with `y = e^s`: `d/ds log|B(ie^s)| = ∑_k 1/sinh(s-k/γ)`, decreasing on `(0,1/γ)` and zero at the midpoint by symmetry |
| A15 | 394 | T | "solution can expressed as" | "can be expressed as" | – |
| A16 | 394 | T | `f̃(e^{2/γ}z) = f(z)` | `f̃(e^{2/γ}z) = f̃(z)` | `f` itself is not periodic |
| A17 | 394, 395 | T | "`h̃(iy) ∈ ℝ` for real `y`"; "real on `iℝ`" | `y > 0`; `iℝ⁺` | the functions live in the half-plane |
| A18 | 395 | C | "`φ` has a zero `iδ` because it is real on `iℝ`" | "because it is real on `iℝ⁺`, `φ(i) = 1` and `φ(ie^{1/γ}) = -1`" | the sign change is the reason. The letter `δ` also denotes `δ(Z)` |
| A19 | 394–395 | S | proof by contradiction, `f = g + hB`, two averages | direct | for any solution `f` real on `iℝ⁺`, a limit `φ` of `(1/m)∑_{k<m}(-1)^k f(q^k z)` satisfies (7), and `1 = |B(i/δ)||φ₀(i)| ≤ ‖φ‖_∞/c_γ`, so `‖f‖_∞ ≥ c_γ` |
| A20 | 395 | G | (8) and the following `∼` | see A21 | the `∼` between the sum and the integral depends on `g`, but the infimum over `g` is taken for each `γ` |
| A21 | 395–396 | S | (9) through the solution of the extremal problem | only `g₀` is needed | `g₀` gives `c_J(Z_γ) ≤ (1+o(1)) e^E/(2e)`, and (2) with (6) gives the reverse inequality; so (9) needs neither uniformity nor the optimality of `g₀` |
| A22 | 395 | T | `∫_ℝ 1/(1+t²) ∫_t^∞ |g(u)|/u du dt` | for `t < 0` the inner integral is `∫_{-∞}^t |g(u)|/|u| du` | `u = te^x`. The next formula, with `arctan t/t`, is right (Tonelli; "integrating by parts" is not needed). The letter `u` is also the majorant |
| A23 | 395 | C | "the explicit expression for this majorant" | recall that it is the Poisson integral of the boundary values of `|g|` | true because `(z+i)^{-2}g ∈ H¹` |
| A24 | 396 | C | `(z+i)^{-1}g ∈ H¹` | **not a misprint**; add "the integral is finite only if" | `arctan t/t` is comparable to `1/(1+|t|)`. On p. 391 the condition is `(z+i)^{-2}g ∈ H¹`; the smaller class is the one with finite integral |
| A25 | 396 | G | "we can reduce this problem to one for the standard Hardy space `H²`, and we find" | add the argument | divide `g` by its Blaschke product (this decreases the norm after normalization), `g = ψk`, `k = h²`, `|k(i)| ≤ ‖k‖₁/(4π)`, equality for `k = c(z+i)^{-2}`. The minimum of `∫|g| arctan t/t` is `4π/|ψ(i)|`, as printed |
| A26 | 396 | T | `∫_ℝ 4/((t²+1)) 1/|ψ(i)|` | add `dt` | – |
| A27 | 397 | T | "Acknowledgments. ." | one full stop | – |

Recomputed and correct as printed: Jones' formula (sign of the exponent), `u = 4(y+1)/|z+i|²`, `c_HJ`, the duality formula (`4π`), `‖h‖₁ = 1`, `c_H`, `c_HJ ≤ 2c_H`, (3), `B(qz) = -B(z)`, (5), (6), `|B_k(z_k)| = 2|B'(i)|`,
`iB'(i) ∼ 2πγ e^{-E}`, the factor in (8), `4π/|ψ(i)|`, (9), the formula for `ψ(i)`, the change of variables (`θ = -2 arctan t`), `ψ(i) = 2ie/π`, `c_J(Z_γ) ∼ e^E/(2e)`, `c_HJ(Z_γ) ∼ (log 2/π)e^E`, `π/log 4`.
Not checked: page and theorem numbers in the cited books, review numbers in the bibliography.

## 2. Comparison with NOTEBOOK.md
| Entry | Verdict |
|---|---|
| N-01, N-02, N-03, N-05, N-06, N-08, N-09, N-10 | right (A1, A2, A5, A22, A16, A21, A19, A10) |
| N-04 | conclusion right, **justification to correct**. The inequality displayed, `∑ u(iq^k) ≤ qγ∫`, is the one for the extremal problem (`isLeast_extremal_problem`). The lower bound in (9) through (8) needs the other one: `∑_{k≥0} u(iq^k) ≥ (γ/q) ∫_1^∞ u(iy)dy/y`, which follows from `u(iy) ≤ q u(iq^{k+1})` on `[q^k, q^{k+1}]`. Add that by N-08 neither is needed for (9) |
| N-07 | right; reword "`|S| ≥ sinh(π²γ/2)` near its boundary" to "on its boundary" (at angular distance from the boundary the bound is `sinh(πη)`, `η < πγ/2`). It also makes A13 and A14 unnecessary |
| missing | A3, A4, A6, A7, A8, A9, A11, A12, A13, A14, A15, A17, A18, A23, A24, A25, A26, A27 |

The most useful additions: A8, A24 (so that nobody "corrects" the exponent), A6, A7, A13, A25; and the slips A3, A4, A9, A15, A17, A18, A26, A27 in one entry.

## 3. `constant.tex` against the printed PDF
The TeX is an earlier version with the same mathematics: no formula differs, and A1–A27 apply to both, with one exception (A27). Differences:
1. p. 390: TeX "is to show that Jones' explicit operator, conveniently adjusted, is close to optimal"; printed "is to show that this explicit operator, …".
2. p. 391: TeX "how to ``optimize'' Jones' formula to obtain sharp constants."; printed without "to obtain sharp constants".
3. Punctuation before displays and theorems: printed "as follows: Let", "the following theorem:", "the following result:"; TeX has full stops.
4. A27 (double full stop) is only in the printed version.
5. Bibliography: printed `[Koo98]` "with two appendices by V.P. Havin [Viktor Petrovich Khavin]"; TeX adds "translated to English from the Russian edition, MIR Editors, Moscow, 1984". Printed order `[Vin83]`, `[VGH81]`; TeX the reverse. Zbl numbers only in print.
6. The thanks are on the first page in TeX and after the references in print ("Received January 27, 2003").
7. `\documentclass{pjm}`: the class is not in TeX Live. With `amsart` the file compiles without errors (tested).
8. TeX has a `\label{constint}` inside an unnumbered display and "Theorem 1", "Theorem 2" typed by hand; harmless.

For a corrected TeX with minimal changes: replace the class, apply 1–3 to agree with print, then A1–A4, A9, A15–A18, A22, A26 in place, and one sentence each for A5–A8, A12, A20–A21, A24.
