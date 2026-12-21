# Formalization of Nicolau–Ortega-Cerdà–Seip, *The constant of interpolation* (2004)

A Lean 4 / Mathlib formalization of

> A. Nicolau, J. Ortega-Cerdà, K. Seip, *The constant of interpolation*, Pacific J. Math. **213** (2004), 389–398. MR2036925.

Page numbers are those of the journal. The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

For a sequence `Z = (z_j)` of distinct points of the upper half-plane, `M(Z)` is the smallest `C` such that every problem
`f(z_j) = w_j`, `|w_j| ≤ 1`, has a holomorphic solution with `|f| ≤ C`. The paper bounds `M(Z)` by an adjusted version of the
interpolation formula of P. Jones, whose constant is `c_J(Z)`.

| Paper | Lean (namespace `CI`) |
|---|---|
| `M(Z)` is attained; `M(Z) < ∞` iff `Z` is interpolating (p. 389) | `exists_interpolation_of_interpConst_ne_top`, `interpConst_lt_top_iff` |
| The interpolation formula and its estimate (p. 391), for infinite sequences | `jones_formula`, `interpConst_le_exp_mul_jonesConstOf` |
| **Theorem 1**: `e` is the best constant in `M(Z) ≤ e c_J(Z)` | `theorem1` |
| **Theorem 2**: the best `k` in `M(Z) ≤ k c_HJ(Z)` lies in `[π/log 4, e]` | `theorem2` |
| The chain (3) `c_H ≤ M ≤ e c_J ≤ e c_HJ ≤ 2e c_H`, each inequality sharp (p. 393) | `chain`, `chain_sharp` |
| `M(Z) ≤ (2e + 4e log(1/δ(Z)))/δ(Z)` (p. 393) | `interpConst_le_log` |
| Carleson's interpolation theorem (quoted in the paper; here a consequence) | `isInterpolating_iff_carlesonDelta_pos` |
| The example `Z_γ = (i e^{k/γ})`: (6), (9) and the asymptotics of `\|B_k(z_k)\|`, `c_HJ` (pp. 393–397) | `sinh_le_interpConst_geomSeq`, `tendsto_…_geomSeq` |
| The extremal problem of p. 396, solved by `g₀` | `isLeast_extremal_problem` |

All definitions used in these statements are in [`InterpolationConstant/Defs.lean`](InterpolationConstant/Defs.lean), which imports only Mathlib.

**Not formalized**: Pick's matrix form of `M(Z)` (which the paper does not use), P. Beurling's theorem and Jones' original statement (quoted), the full duality formula
for `M(Z)` (only `c_H ≤ M`), and the equivalence "`|g|` has a harmonic majorant iff `(z+i)⁻²g ∈ H¹`": admissible functions `g` are defined by the majorant.
The comparison of the Blaschke product with `F` on pp. 393–395 is replaced by exact inequalities.

## What the formalization found

All theorems and final constants of the paper are correct. [`NOTEBOOK.md`](NOTEBOOK.md) has 21 entries; the main ones:

- **Gap** (N-04): the asymptotics in (8) are not uniform in `g`. Only the upper bound for `c_J(Z_γ)` is needed, and the lower bound follows from Theorem 1.
- **Simplification** (N-07): `M(Z_γ) ≥ sinh(π²γ/2)` and `|B_k(z_k)| ≥ 2πγ/cosh(π²γ/2)` hold exactly, without comparing `B` with `F`.
- **Simplification** (N-08): the optimality of `g₀` is not needed for the sharpness of Theorem 1; it follows from it.
- **Gap** (N-10): the sharpness of `c_J ≤ c_HJ`, stated without proof, is shown with the sequences `(i + εk)_{k∈ℤ}`, `ε → 0`.
- **Typos**: a factor `i` in Pick's matrices (N-01), the infimum in `δ(Z)` (N-02), and others.

A corrected version of the paper is [`fixed/constant_of_interpolation_fixed.pdf`](fixed/constant_of_interpolation_fixed.pdf).

## Status

**No `sorry`, and no hypotheses from the literature.** The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. The 16 theorems of
[`comparator/statements.lean`](comparator/statements.lean) are accepted by [comparator](https://github.com/leanprover/comparator) against the self-contained file
[`CIChallenge.lean`](CIChallenge.lean) (see [`comparator/README.md`](comparator/README.md)). The library (3830 lines, 11 files) builds without warnings with the Mathlib standard linter set, and
`#lint` reports no error; see [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md) for the quality pass.

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893` (Poisson integrals, outer and Hardy functions in the half-plane, Montel, Harnack).

```sh
lake exe cache get
lake build InterpolationConstant   # the Tau Ceti modules used are compiled on the first build
```

## Repository

| Path | Content |
|---|---|
| `InterpolationConstant/` | the formalization, one file per module (`blueprint/README.md`, §3) |
| `CIChallenge.lean`, `CISolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design, one detailed proof document per module, quality pass |
| `reviews/` | independent reviews: paper audit (rv0), scaffold (rv1, rv2) |
| `NOTEBOOK.md` | errors, gaps, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (26 changes; the TeX and the red-marked version are kept locally) |

Made with Claude Code: design by Claude Opus 5.6, independent reviews by Claude Opus 5.6, implementation by Claude Sonnet 5.6. License: Apache-2.0.
