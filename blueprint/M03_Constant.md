# M03 Constant
* **interpConst_le**: `sInf_le`.
* **exists_interpolation_of_interpConst_ne_top**. `M = (interpConst Z).toReal`. If `K = 0`, `f = 0`. By scaling, `K = 1`. For each `n` there is an
  admissible `C_n < M + 1/(n+1)` (`sInf_lt_iff`), hence `f_n` with `|f_n| ≤ M + 1/(n+1) ≤ M+1` and `f_n(Z j) = w j`. Montel: a subsequence
  converges to `f`; `|f z| ≤ M` by the limit, `f (Z j) = w j`.
* **interpConst_lt_top_iff**. (→) previous result. (←) Open mapping theorem. `X` = closed submodule of `BoundedContinuousFunction U ℂ` (`U` as a
  subtype) of the functions `F` whose extension is holomorphic on `U`; closed because uniform limits of holomorphic functions are holomorphic, so `X` is
  complete. `Y = BoundedContinuousFunction ι ℂ` with the discrete topology on `ι` (`letI : TopologicalSpace ι := ⊥`), or `lp (fun _ : ι ↦ ℂ) ∞`. `T F = F ∘ Z` is a
  continuous linear map, onto by hypothesis. `ContinuousLinearMap.exists_preimage_norm_le` gives `C` with a preimage of norm `≤ C ‖w‖`. So
  `interpConst Z ≤ ENNReal.ofReal C < ∞`. No injectivity of `Z` is needed.

## After the review
Finding 5 of rv1: the open mapping direction with `TauCeti.boundedHolomorphicFunctions` is compiled in `scratch/rv1/A.lean` of the main checkout; copy it.

## Implementation notes
Two private lemmas: `exists_interpolation_of_norm_le_one`, the case `K = 1` of the attainment (normal families), and
`interpConst_lt_top_of_isInterpolating`, the open mapping direction with `TauCeti.boundedHolomorphicFunctions`. The general `K` follows by scaling.
