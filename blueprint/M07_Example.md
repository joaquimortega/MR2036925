# M07 Example
`q = e^{1/γ}`, `E = π²γ/2`, `z_k = i q^k`. On `U`, `-iz` lies in the right half-plane, so `log(-iz)` is holomorphic with `|im| < π/2`; `log(-i·(iy)) = log y`.
* **isSequence_geomSeq**, **differentiableOn_sinLog**: direct (`Complex.differentiableAt_log`, slitPlane).
* **norm_sinLog_le**: `|sin(X+iY)|² = sin²X + sinh²Y ≤ cosh²Y`; `|Y| = πγ|arg(-iz)| ≤ E`, cosh even and increasing on `[0,∞)`.
* **sinLog_geomSeq**: `sin(πγ·k/γ) = sin πk = 0`. **im_mul_norm_deriv_sinLog**: `S'(z) = cos(πγ log(-iz)) πγ/z`, at `z_k`: modulus `πγ/|z_k|`, `|z_k| = im z_k`.
* **blaschkeAt_geomSeq**: `pdist (q^m z)(q^m w) = pdist z w`; reindex the `tprod` by `{l ≠ k} ≃ {l ≠ 0}`, `l ↦ l - k` (`Equiv.tprod_eq`).
* **div_cosh_le_blaschkeAt_geomSeq**: `two_mul_im_mul_norm_deriv_le` with `f = S`, `C = cosh E`, `j = 0`.
* **exists_antiperiodic**. `f_m(z) = (1/m) ∑_{k<m} (-1)^k f(q^k z)` (use `m+1`): holomorphic, `|f_m| ≤ C`, `f_m(z_j) = (-1)^j`, and `f_m(qz) + f_m(z) = (f(z) - (-1)^m f(q^m z))/m → 0`. A subsequence limit `φ₀` satisfies `φ₀(qz) = -φ₀(z)`,
  `|φ₀| ≤ C`, `φ₀(i) = 1`. `φ(z) = (φ₀(z) + conj φ₀(-z̄))/2`: holomorphic (`DifferentiableAt.star_star`/`differentiableAt_conj_conj…`), same bound and antiperiodicity, real on `iℝ₊` as `-conj(iy) = iy`.
  The value at `i` stays 1. (This merges the two averaging steps of the paper.)
* **norm_mul_sinh_le_of_antiperiodic**. `s(ζ) = sin π(ζ-δ)`: zeros `δ + n`, simple. By antiperiodicity `Φ(δ+n) = 0`. Division lemma (M01) on the open strip: `Φ = H s`. `|H(ζ+1)| = |H(ζ)|` (at zeros by continuity, or define things off zeros and use
  continuity). Let `0 < η < b`. On `{|im| ≤ η}` `|H|` is bounded: by continuity on the compact `[0,1]×[-η,η]` and periodicity. On `|im ζ| = η`, `|s| ≥ sinh(πη)`, so `|H| ≤ C/sinh(πη)`. Phragmén–Lindelöf in the strip
  (`PhragmenLindelof.horizontal_strip`, growth hypothesis trivial for bounded functions) gives `|H| ≤ C/sinh πη` inside. For real `x`, `|Φ(x)| ≤ |H(x)| ≤ C/sinh(πη)`. Let `η → b`.
* **sinh_le_interpConst_geomSeq**. If `M = ∞` trivial. Else `f` with `w_k = (-1)^k`, `C = M.toReal`; `φ` as above. `Φ(ζ) = φ(i e^{ζ/γ})`, `|im ζ| < b = πγ/2` maps into `U` (`im(i e^{ζ/γ}) = e^{re/γ} cos(im ζ/γ) > 0`), `Φ(ζ+1) = -Φ(ζ)`, `Φ` real on `ℝ`,
  `Φ(0) = 1`, `Φ(1) = -1`: a zero `δ ∈ (0,1)` by the intermediate value theorem. The previous lemma at `x = 0`: `sinh(πb) ≤ C`, `πb = π²γ/2`.
* **jonesConstOf_geomSeq, havinJonesConst_geomSeq**. `im z_j ≤ im z_n ⇔ j ≤ n`; `{j // j ≤ n} ≃ ℕ`, `j ↦ (n - j).toNat`; `toI z_j z_n = q^{n-j} i`. The inner sum does not depend on `n` (then `ciSup_const`/`iSup_const`). `ENNReal.tsum_mul_right` for the constant `1/b`.
  For `c_HJ`: with `r = q^{-(n-j)}`, `4 y_j(y_j+y_n)/(y_j+y_n)² = 4 y_j/(y_j+y_n) = 4/(q^{n-j}+1)`.
* **tsum_four_div_exp_add_one**. `h(x) = 4/(e^{x/γ}+1)` is antitone, `∫_0^∞ h = 4γ log 2` (primitive `-4γ log(1+e^{-x/γ})`), `h(0) = 2`. `∫_k^{k+1} h ≤ h(k)` and `h(k+1) ≤ ∫_k^{k+1} h`.

## After the review
Read the findings for this module in `reviews/rv2_M07_M10.md`: corrected lemma names, compiled shortcuts, details of the steps.

## Implementation notes
* `exists_antiperiodic`: the Cesàro limit is `exists_antiperiodic_aux`; the symmetrization follows in the main proof.
* `norm_mul_sinh_le_of_antiperiodic`: `exists_eq_mul_sin_of_antiperiodic` (`Φ = H s`, `H` of period 1) and `norm_le_of_periodic_strip`
  (maximum principle for periodic `H`). `|sin ζ| ≥ |sinh (im ζ)|` is Tau Ceti's `Complex.abs_sinh_im_le_norm_sin`.
* `blaschkeAt_geomSeq` is a case of `blaschkeAt_apply_equiv` (M02).
* `iSup_tsum_geomSeq` (private): the common reindexing in `jonesConstOf_geomSeq` and `havinJonesConst_geomSeq`.
