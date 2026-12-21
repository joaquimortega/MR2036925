# Blueprint: The constant of interpolation (MR2036925)

Paper: `literature/10.2140_pjm.2004.213.389.pdf` (authoritative; pp. 389–398). TeX: `literature/constant.tex`.
Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, Tau Ceti `b1f62893` (`.lake/packages/TauCeti`; search it first). Namespace `CI`.

## 1. Scope
Everything the paper proves: Theorem 1 with sharpness, Theorem 2 with the interval for `k`, the interpolation formula with
its estimate, the chain (3) and the sharpness of all its inequalities (asserted without proof on p. 393), the bound by
`δ(Z)`, the asymptotics of `M`, `c_J`, `c_HJ`, `|B_k(z_k)|` for `Z_γ`, and the extremal problem. In addition Carleson's
theorem comes out for free (`c_H ≤ M ≤ 2e c_H` and the bound by `δ`).
Not formalized (quoted by the paper and not used in its proofs, or replaced): Pick's matrix form of `M(Z)` ("we will make no
use of this definition"), P. Beurling's theorem, the original statement of Jones, the full duality formula for `M(Z)`
(only the inequality used), Garnett's equivalence "`|g|` has a harmonic majorant iff `(z+i)⁻² g ∈ H¹`" (we take the majorant
as the definition), the comparison of `B` with `F` (replaced by exact inequalities).

## 2. Route, and where it differs from the paper
* `B_j`, `G_j` for infinite `Z` are obtained as locally uniform limits of finite products/sums (Montel); their moduli/real parts
  are the convergent product/sum. The harmonicity of `U_k`, assumed in the paper, follows from `c_J(Z,g) < ∞` (Harnack).
* `c_H ≤ M`: residues in the disc on circles `|z| = r → 1`; no boundary values.
* Example. Write `S(z) = sin(πγ log(-iz))`, `E = π²γ/2`. On the half-plane `|S| ≤ cosh E`; Schwarz's lemma gives
  `b := |B_k(z_k)| ≥ 2πγ / cosh E`. An antiperiodic `φ` with a zero `iδ`, divided by `S(z/δ)`, gives
  `M(Z_γ) ≥ sinh E`. The Blaschke product of `Z_γ` is not needed.
* One explicit admissible `g₀` gives `c_J(Z_γ) ≤ (1+1/γ) cosh E / e`. With `M ≤ e c_J` all four asymptotics follow, and so does the
  lower bound in the extremal problem (uniformly in `g`, by Harnack: the paper's `∼` in (8) is not uniform in `g`).

## 3. Modules
| Module | File | Content | Depends |
|---|---|---|---|
| M01 | HalfPlane | Montel, division, Schwarz lemma, Harnack, logarithms | – |
| M02 | Blaschke | `blaschkeAt`, existence of `B_j` | M01 |
| M03 | Constant | `M(Z)` attained; `M(Z) < ∞` iff interpolating | M02 |
| M04 | Jones | the formula, `M ≤ e c_J` | M03 |
| M05 | Majorant | least harmonic majorants; `c_J ≤ c_HJ ≤ 2 c_H` | M04 |
| M06 | Duality | `c_H ≤ M`, the bound by `δ`, Carleson, one point | M05 |
| M07 | Example | `Z_γ`: `b`, `M`, sums | M06 |
| M08 | Extremal | `g₀` | M05 |
| M09 | Sharpness | asymptotics, Theorems 1 and 2, extremal problem | M07, M08 |
| M10 | Chain | (3) and its sharpness | M09 |

Every declaration of a scaffold file is stated with `sorry`; the proof is in the module document `Mxx_*.md`. The statement in
the Lean file is the binding one. Conventions: `GUIDE_impl.md`; files ≤ 1500 lines, lines ≤ 100, declarations ≤ 100 lines.
Positive quantities in `ℝ≥0∞` (`a/0 = ∞` for `a ≠ 0`).
