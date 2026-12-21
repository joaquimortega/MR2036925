# M05 Majorant
`P(z,t) = im z / (π |t - z|²)` = `TauCeti.upperHalfPlanePoissonKernel`.
* **integral_poissonKernel_mul_le**. Representation `v(z) = c im z + ∫ P(z,s) dν(s)`, `c ≥ 0`, `ν` Poisson-finite (`exists_eq_mul_im_add_upperHalfPlanePoissonIntegral`). Semigroup
  property `∫ P(z,t) P(t+iδ, s) dt = P(z+iδ, s)` (grep Tau Ceti for a convolution/semigroup of Poisson or Cauchy kernels; otherwise: for fixed `s`, `z ↦ P(z+iδ,s)` is
  `(1/π) Im (1/(s - z - iδ))`, bounded and holomorphic up to the boundary, so it is the Poisson integral of its boundary values by
  `eq_upperHalfPlanePoissonIntegralFun_upperHalfPlaneBoundaryFun` + `upperHalfPlaneBoundaryFun_eq_of_continuousOn`). Tonelli with `lintegral`s:
  `∫ P(z,t) v(t+iδ) dt = cδ + ∫ P(z+iδ,s) dν ≤ c(im z + δ) + … = v(z+iδ)`; integrability from finiteness.
* **isLeastHarmonicMajorant_of_bounded**. `g` bounded: `g = P[g*]` on `U` and `g(z) → g*(t)` nontangentially a.e. (`Poisson/Boundary/Function.lean`), so along `t+iy`, so `p = |g*|` a.e.
  1. `u = P[p]` is harmonic: `p` is a.e. bounded by `C` and measurable; `u` is the real part of the holomorphic Schwarz integral of `p`
     (`TauCeti.differentiableOn_upperHalfPlaneSchwarzIntegralFun`, `re_…`, see `Outer/Basic.lean`), so harmonic.
  2. `|g| ≤ u`: norm of the integral ≤ integral of the norm.
  3. Least: let `v ≥ |g|` be harmonic. By the previous lemma `v(z+iδ) ≥ ∫ P(z,t) v(t+iδ) dt ≥ ∫ P(z,t)|g(t+iδ)| dt`. Let `δ = 1/(n+1) → 0`: left side → `v(z)` (continuity), right side →
     `∫ P(z,t) p(t) dt` by dominated convergence (`|g| ≤ C`, `P(z,·)` integrable).
* **isAdmissible_neg_four_div**. `|z+i| ≥ 1` on `U`, so `g = -4/(z+i)²` is bounded by 4; `g(i) = -4/(2i)² = 1`; boundary modulus `p(t) = 4/(1+t²)`. Its Poisson integral is
  `4(y+1)/|z+i|² = Re (4i/(z+i))`: the function `4i/(z+i)` is bounded, holomorphic, continuous on the closed half-plane, so it is the Poisson integral of its boundary values, with
  real part `4/(1+t²)`. Transfer `IsLeastHarmonicMajorant` along equality on `U` (small lemma: harmonicity by `congr` near points of the open set).
* **jonesConstOf_eq_havinJonesConst**. With `w = toI z_j z_n`: `im w + 1 = (y_n+y_j)/y_j`, `w + i = (z_n - x_j + i y_j)/y_j = (z_n - z̄_j)/y_j`. So `4(im w+1)/|w+i|² = 4 y_j(y_n+y_j)/|z_n - z̄_j|²`,
  and `|z_n - z̄_j| = |z_j - z̄_n|`.
* **jonesConst_le_havinJonesConst**: `iInf_le` three times.
* **havinJonesConst_le_two_mul_havinConst**. For `y_j ≤ y_n`: `4y_j(y_j+y_n) ≤ 2·4y_n y_j`; `|z_j - z̄_n| = |z_n - z̄_j|`; a sum over a subtype is ≤ the full sum (`ENNReal.tsum_comp_le_tsum_of_injective`); `ENNReal.tsum_mul_left`.
* **interpConst_le_exp_mul_havinJonesConst**: M04 and the previous.

## After the review
Finding 9 of rv1 (Poisson semigroup compiled in `scratch/rv1/B.lean` of the main checkout; measurability of `p` with `aemeasurable_of_tendsto_metrizable_ae`; harmonicity of `P[p]` with `TauCeti.harmonicOnNhd_upperHalfPlanePoissonIntegral`).

## Implementation notes
* `AEMeasurable p` and `0 ≤ p` follow from `p = |g*|` a.e. (vertical approach lies in the cone of aperture 1).
* σ-finiteness of the representing measure (for Tonelli) is inferred from `TauCeti.IsPoissonFinite.isFiniteMeasureOnCompacts`.
* The semigroup property is the private lemma `lintegral_poissonKernel_mul_poissonKernel`; `|z + i| ≥ 1` is Tau Ceti's
  `one_le_norm_add_I_of_im_nonneg`.
