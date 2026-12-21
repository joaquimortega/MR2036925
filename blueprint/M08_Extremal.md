# M08 Extremal
`p = extremalModulus`, `A = 2π/e`. For `t ≠ 0`, `arctan t/t > 0`.
* **pos, le, le_of_abs_le**. `p` is even. `p(t) ≤ A`: `t ≤ (1+t²) arctan t` for `t ≥ 0` (`arctan t ≥ t/(1+t²)`: derivative of `arctan t - t/(1+t²)` is `2t²/(1+t²)² ≥ 0`). Monotone on `(0,∞)`: with `t = tan s`, `t/((1+t²) arctan t) = sin s cos s/s = sin(2s)/(2s)`,
  and `sin x/x` is decreasing on `(0,π)`; or the sign of the derivative: `(1-t²) arctan t ≤ t` for `t > 0` as `arctan t ≤ t`.
* **measurable**: piecewise of measurable functions.
* **integrable_log**, **integral_log = 0**. `upperHalfPlanePoissonMeasure = dt/(π(1+t²))` up to the definition: see `Poisson/Basic.lean`. Change of variables `t = tan s`, `s ∈ (-π/2,π/2)`, `dt/(1+t²) = ds`
  (`MeasureTheory.integral_image_eq_integral_abs_deriv_smul` / `integrableOn_image_iff…` with `Real.tan` on `Ioo (-π/2) (π/2)`): `log p(tan s) = log A + log sin|s| + log cos s - log|s|`. Each term is integrable. `∫_0^{π/2} log sin = ∫_0^{π/2} log cos = -(π/2) log 2`
  (grep `integral_log_sin`), `∫_0^{π/2} log s = (π/2)(log(π/2) - 1)`. Total over the half: `(π/2)(log 2π - 1 - 2 log 2 - log π + log 2 + 1) = 0`. By evenness the full integral is 0.
* **exists_isAdmissible_extremalMajorant**. `O = TauCeti.upperHalfPlaneOuter (log p)`: holomorphic, `|O(i)| = exp(P[log p](i)) = exp((1/π)∫ log p/(1+t²)) = 1`, `|O| ≤ A` (`norm_upperHalfPlaneOuter_le`), `|O(t+iy)| → p(t)` a.e.
  (`ae_tendsto_nontangentialFilter_norm_upperHalfPlaneOuter`, cone of aperture 1 contains the vertical approach). `g₀ = O/O(i)`. Then `isLeastHarmonicMajorant_of_bounded`.
* **mul_I_nonneg, mul_I_le**: `0 ≤ p ≤ A`, `∫ P(iy,t) dt = 1`. **antitoneOn**: `t = ys`: `u₀(iy) = (1/π)∫ p(ys)/(1+s²) ds`, `p(y's) ≤ p(ys)` for `y ≤ y'`.
* **lintegral_extremalMajorant**. `u₀(iy)/y = (1/π)∫ p(t)/(y²+t²) dt`. Tonelli; `∫_1^∞ dy/(y²+t²) = arctan(t)/t` for `t ≠ 0` (primitive `arctan(y/t)/t`, and `π/2 - arctan(1/t) = arctan t` for `t > 0`). So the value is
  `(1/π)∫ p(t) arctan(t)/t dt = (A/π)∫ dt/(1+t²) = A`.
* **tsum_extremalMajorant_le**. Term `k = 0`: ≤ A. For `k ≥ 1`, antitone: `u₀(i q^k) ≤ ∫_{k-1}^k u₀(i e^{x/γ}) dx`; `∑_{k≥1} ≤ ∫_0^∞ u₀(i e^{x/γ}) dx = γ ∫_1^∞ u₀(iy) dy/y = γA`.

## After the review
Read the findings for this module in `reviews/rv2_M07_M10.md`: corrected lemma names, compiled shortcuts, details of the steps.

## Implementation notes
* Integrability of `log p`: `1/(1+t²) ≤ p/A ≤ 1`, and `log (1+t²) ≤ 4 (1+t²)^(1/4)`.
* `p(t) = A sinc(2 arctan t)` for all `t` (`extremalModulus_eq_sinc`), with Mathlib's `Real.sinc`: positivity, `p ≤ A` and measurability are
  immediate. Monotonicity: `sinc` decreases on `[0, π]` by concavity of `sin` (`antitoneOn_sinc`).
* `integral_log`: first `∫_ℝ = 2 ∫_0^∞` (`integral_comp_abs`), then `t = tan s` on `(0, π/2)`.
* `g₀ = O` (no division), and the Riemann sum without substitution (rv2, F6, F7).
* The Riemann sum is `tsum_ofReal_le_lintegral_div`, stated for a general function and used again in M09.
