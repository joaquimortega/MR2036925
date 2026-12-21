# M01 HalfPlane
Depends on `Defs`. `U = upperHalfPlaneSet = {0 < im}`.
Library: `UpperHalfPlane.isOpen_upperHalfPlaneSet`, `convex_halfSpace_im_gt 0`, `Convex.isSimplyConnected` (used this way in
Tau Ceti `UpperHalfPlane/Poisson/PositiveHarmonic.lean`).

* **exists_subseq_tendstoLocallyUniformlyOn**. `TauCeti.isCompact_closure_range_of_isLocallyBoundedOn` (HolomorphicFunctions/Montel/
  Precompact) with `f n` bundled as `C(U, ℂ)`. `C(U,ℂ)` with the compact-open topology is first countable (U locally compact, second
  countable), so the compact closure is sequentially compact: `IsCompact.tendsto_subseq`. Convergence in `C(U,ℂ)` is locally uniform
  (`ContinuousMap.tendsto_iff_tendstoLocallyUniformly`), i.e. `TendstoLocallyUniformlyOn` on `U` for the extension of the limit by 0
  (`tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe`). Holomorphy: `TendstoLocallyUniformlyOn.differentiableOn`.
  Bound: `le_of_tendsto` pointwise. (Look in `Montel/Basic.lean` first: a sequential version may exist.)
* **differentiableOn_of_tendsto_of_norm_le**. Take the subsequence limit `F'` of the previous result; `F' = F` on `U` by uniqueness of
  limits; `DifferentiableOn.congr`.
* **exists_eq_mul_of_simple_zeros**. `h z = if s z = 0 then deriv f z / deriv s z else f z / s z`. Near `z₀` with `s z₀ ≠ 0`, `h = f/s` in a
  neighbourhood. If `s z₀ = 0`: `f z = (z - z₀) dslope f z₀ z`, `s z = (z - z₀) dslope s z₀ z` (`sub_smul_dslope`), `dslope` is holomorphic on
  `V` (`Complex.differentiableOn_dslope`), `dslope s z₀ z₀ = deriv s z₀ ≠ 0`, hence `h = dslope f z₀ / dslope s z₀` near `z₀` (at `z ≠ z₀` near,
  `s z ≠ 0`). The product formula is clear in both cases.
* **pdist** lemmas. `|z - w̄|² - |z - w|² = 4 im z im w`; `z ≠ w̄` as `im (z - w̄) > 0`; `|w - z̄| = |z - w̄|` by conjugation.
* **exists_eq_mul_sub_div_sub_conj**. Division lemma with `s z = (z-a)/(z-ā)` (`s' (a) = 1/(a - ā) ≠ 0`, unique zero `a`) gives `h`. Bound: fix `z₀ ∈ U`. For the
  Cayley transform `ψ(w) = (a - ā w)/(1 - w)`, `ψ : ball 0 1 → U`, with inverse `s`; `H = h∘ψ` satisfies `f∘ψ (w) = H(w) w`, `|f∘ψ| ≤ C`. For `|w| < r < 1`,
  maximum principle on `closedBall 0 r`: `|H| ≤ C/r`; let `r → 1`. (`Complex.norm_le_of_forall_mem_frontier_norm_le`.) Alternatively Mathlib's Schwarz
  lemma: `Complex.norm_dslope_le_div_of_mapsTo_ball` and variants (grep `Mathlib/Analysis/Complex/Schwarz.lean`).
* **norm_le_mul_prod_pdist**. Induction on `S` (generalizing `f`): for `insert a S`, divide by the factor of `Z a`; the quotient `h` is bounded by `C` and
  vanishes at `Z k`, `k ∈ S` (since `Z k ≠ Z a`, injectivity).
* **exists_harnack**. Tau Ceti `HarmonicOnNhd.harnack_inequality` on balls + a chain; quicker: the representation
  `TauCeti.exists_eq_mul_im_add_upperHalfPlanePoissonIntegral`, `u z = c im z + ∫ P(z,t) dν`, and `P(z,t) ≤ C P(w,t)` with
  `C = (im z/im w) · sup_t |t-w|²/|t-z|²`; `|t - w| ≤ |t - z| + |z - w| ≤ (1 + |z-w|/im z)|t - z|`. So `C = (im z/im w)(1+|z-w|/im z)² + im z/im w`.
* **mul_apply_mul_I_le**. Same representation: `c y²` is increasing; `y P[ν](iy)`: `TauCeti.monotoneOn_pi_mul_mul_upperHalfPlanePoissonIntegral_mul_I`.
* **exists_re_eq**. `InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_re_eq_of_isSimplyConnected`.
* **exists_exp_eq**. `E'/E` has a primitive `L` on `U` (`DifferentiableOn.isExactOn_of_isSimplyConnected`, see Conjugate.lean); `(E e^{-L})' = 0`, so
  `E = c e^{L}` on the convex set `U`, `c ≠ 0`; replace `L` by `L + log c`.

## After the review
Findings 2, 3 of `reviews/rv1_M01_M06.md` give compiled shorter proofs (`TauCeti.montel`, `TauCeti.exists_differentiableOn_eqOn_exp_comp`, `IsCompact.harnack_inequality`, `Complex.norm_dslope_le_div_of_mapsTo_ball`). `ofDisc a` is the map called `ψ` here.

## Implementation notes
Proved by the library route of the review (`TauCeti.montel`, `IsCompact.harnack_inequality`, `Complex.norm_dslope_le_div_of_mapsTo_ball`,
`TauCeti.exists_differentiableOn_eqOn_exp_comp`); `mul_apply_mul_I_le` uses the Poisson representation as planned. `exists_eq_mul_sub_div_sub_conj`
does not use `exists_eq_mul_of_simple_zeros`. 
The facts on `pdist` and `ofDisc` that Tau Ceti has for bundled points (`UpperHalfPlane.discCoordinate`, `discCoordinateHomeomorph`:
`sub_conj_ne_zero`, `pdist_lt_one`, `ofDisc_mem`, `ofDisc_div`) are deduced from there. Shared by the later modules: `norm_sub_conj_comm`,
`norm_sub_conj_self`, `I_mem_upperHalfPlaneSet`, `ofReal_mul_I_mem_upperHalfPlaneSet`.
