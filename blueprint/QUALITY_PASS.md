## Quality pass (Tau Ceti filters)

Final pass (December 2026) on the finished formalization. The criteria are those of the companion
projects (`../MR1676043/blueprint/QUALITY_PASS.md`, `../MR5032577/blueprint/QUALITY_PASS.md`). The
pass started at commit `d2be979`, on branch `impl/qp`.

Mechanical checks on the final tree:

* `grep` finds no `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint`,
  `maxHeartbeats`, `have _ :=` or `(_h` in `InterpolationConstant/`.
* The axioms of all 16 main theorems are `propext`, `Classical.choice` and `Quot.sound`
  (`#print axioms`).
* `scripts/lbuild InterpolationConstant CIChallenge CISolution`: 0 errors; the only warnings are the
  16 intended `sorry`s of `CIChallenge.lean`. The library is linted with the Mathlib standard set
  (`weak.linter.mathlibStandardSet`, `unusedVariables.analyzeTactics`, `longFile = 1500`).
* `linter.flexible`, run by hand on every file, gives no warning.
* `#lint in InterpolationConstant` (14 linters): 0 errors in 191 declarations, plus 151 automatically
  generated ones (185 and 159 before the pass).
* No line is longer than 100 characters. The longest file is `Example.lean`, at 595 lines. The longest
  declarations have 84 lines, docstring included.
* `scripts/check_binders.py InterpolationConstant`: 0 binders to review.
* `scripts/extract_statements.py` and `scripts/make_challenge.py` regenerate
  `comparator/statements.lean`, `CIChallenge.lean` and `comparator/config.json` byte for byte: the 16
  main statements and their docstrings are unchanged. `Defs.lean` is unchanged.
* `lake comparator`, rerun by the coordinator after the merge, accepts the 16 theorems (`comparator/last_run.log`).
* `scripts/check_statements.py scaffold-reviewed .` lists five helper statements (table below) and no
  main theorem.

### Q1–Q6

- **Q1, library duplicates: changed.** Replaced by library lemmas:
  - `arctan_le_self` (Extremal): Mathlib's `Real.arctan_le_self`;
  - `sinh_im_le_norm_sin` (Example): Tau Ceti's `Complex.abs_sinh_im_le_norm_sin`;
  - `one_sub_conj_mul_ne_zero` (Duality): Tau Ceti's
    `one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one`;
  - `sigmaFinite_of_isPoissonFinite` (Majorant): the instance found from Tau Ceti's
    `IsPoissonFinite.isFiniteMeasureOnCompacts`;
  - the bounds on `|z + i|` in `isAdmissible_neg_four_div`: Tau Ceti's `add_I_ne_zero_of_im_nonneg` and
    `one_le_norm_add_I_of_im_nonneg`.

  Kept, with a proof from the library: `sub_conj_ne_zero`, `pdist_lt_one`, `ofDisc_mem`, `ofDisc_div`
  (Tau Ceti has them for points bundled in `ℍ`, through `discCoordinate`); `norm_blaschke_circle`
  (`norm_blaschkeFactor_eq_one`); the scaling of the Poisson kernel
  (`upperHalfPlanePoissonKernel_add_mul`). `extremalModulus` is now related to Mathlib's `Real.sinc`
  (`extremalModulus_eq_sinc`), which replaces the separate proofs of its positivity, bound and
  measurability.

  Search: `exact?`, one statement at a time (`maxHeartbeats 400000`, Mathlib and the relevant Tau Ceti
  modules in scope), on 30 general-purpose
  statements: 3 hits (the first three above), 16 failures and 11 heartbeat timeouts. A timeout is not a proof of absence.
  The Tau Ceti and Mathlib sources were also grepped by keyword.
- **Q2, project duplicates: changed.** Now one public copy, in the lowest module:
  - HalfPlane: `sub_conj_ne_zero` (a private lemma and four inline proofs), `norm_sub_conj_comm`
    (three inline proofs), `norm_sub_conj_self` (two), `I_mem_upperHalfPlaneSet`,
    `ofReal_mul_I_mem_upperHalfPlaneSet`;
  - Blaschke: `blaschkeAt_apply_equiv`, the reindexing repeated in `blaschkeAt_geomSeq` and
    `blaschkeAt_rowSeq`; the private `antitone_prod_pdist`, repeated in two proofs;
  - Jones: `IsLeastHarmonicMajorant.nonneg`, `IsAdmissible.one_le_apply_I`;
  - Extremal: `tsum_ofReal_le_lintegral_div`, the Riemann sum over the intervals
    `(e^{k/γ}, e^{(k+1)/γ}]`, repeated in `tsum_extremalMajorant_le` and `tsum_apply_exp_mul_I_le`;
  - Sharpness: the private `tendsto_exp_neg_two_mul`, for `sinh` and `cosh`.
- **Q3, hypotheses and imports: checked.** The unused-variables linter and `unusedArguments` are
  silent. A redundant hypothesis `0 ≤ N` inside `tsum_row_le` was dropped, and the points of
  `exists_harnack` are now implicit. Each Tau Ceti and project import was removed in turn and the file
  recompiled: `Harnack.Planar` moved from HalfPlane to Chain, its only user. `Cayley`,
  `Poisson.Boundary.Function` and `Poisson.Uniqueness` in Majorant also arrive transitively; they stay
  because Majorant uses their lemmas. Whether each hypothesis could be weakened was not tested
  systematically.
- **Q4, proofs: changed.** Split into named helpers:
  - `norm_mul_sinh_le_of_antiperiodic` (137 lines): `exists_eq_mul_sin_of_antiperiodic`,
    `norm_le_of_periodic_strip`;
  - `exists_antiperiodic`: `exists_antiperiodic_aux`;
  - `norm_sum_div_blaschke_le_aux`: `exists_eq_mul_add_sum`;
  - `four_pi_mul_norm_le`: `memUpperHalfPlaneHardy_two_of_lintegral_le`.

  Two needless `classical` were removed (each was tested by deletion). Five `simp`/`norm_num` calls
  followed by `ring` were kept: `linter.flexible` accepts them.
- **Q5, names and docstrings: changed.** Every public declaration has a docstring; those that only named
  a result now state it. 15 short private lemmas have none. Renamed: see the table, and the private
  `isInterpolating_interpConst_lt_top`, now `interpConst_lt_top_of_isInterpolating`. The module
  docstrings of HalfPlane, Example and Extremal were updated.
- **Q6, blueprint: changed.** The names in `Mxx_*.md` were checked by script against the code, and the
  implementation notes of M01–M10 describe the final proofs. The plans above the notes are the original
  ones and still mention alternatives that were not used.

### Changes relative to `scaffold-reviewed`

| Declaration | Change | Reason |
|---|---|---|
| `upperHalfPlaneSet_isPreconnected` (HalfPlane) | renamed `isPreconnected_upperHalfPlaneSet` | Mathlib order, as `isOpen_upperHalfPlaneSet` |
| `upperHalfPlaneSet_isSimplyConnected` (HalfPlane) | renamed `isSimplyConnected_upperHalfPlaneSet` | same |
| `norm_le_mul_pdist` (HalfPlane) | renamed `exists_eq_mul_sub_div_sub_conj` | the conclusion is a factorization, not a norm bound |
| `exists_harnack` (HalfPlane) | `z`, `w` implicit | determined by the hypotheses |
| `one_point` (Duality) | renamed `characteristics_of_unique` | the hypothesis is `[Unique ι]` |

Added after the scaffold and removed here: `extremalModulus_zero` (Extremal), unused after the change to
`Real.sinc`, and the private lemmas named under Q1 and Q2.
