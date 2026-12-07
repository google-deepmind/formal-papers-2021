# Formalization of `arXiv:2111.02562v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nuno Arala, *"On the density of a set of primes associated to an
elliptic curve"*, *Journal of Number Theory* (2023), `arXiv:2111.02562v3`.

All proofs in `Papers.arxiv_2111_02562` are verified without `sorry` and depend strictly on
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Conjecture 1.2 /
Conjecture 5.1 is an open conjecture and is formalized explicitly as the `Prop` predicate
`Papers.arxiv_2111_02562.AralaConjecture` (`main.tex:344–352, 631–640`), accompanied by
unconditional proofs of the Euler product's convergence, strict positivity, and numerical bounds,
the finite-`S` convergence of Theorem 4.4 to `conjecturalDensity`, and the
equivalence between `AralaConjecture E` and the natural density of `R_E`.

## Source & Attribution

- **Title**: *On the density of a set of primes associated to an elliptic curve*
- **Author(s)**: Nuno Arala
- **Copyright**: Copyright © 2023 Nuno Arala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.02562 (`arXiv:2111.02562v3`); DOI: https://doi.org/10.1016/j.jnt.2022.06.007; Journal of Number Theory (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Canonical carriers**: Elliptic curves over `ℚ`, minimal integral models, conductors,
  reductions modulo `p`, `ℓ`-adic Tate modules, division fields, Weil pairings, Dirichlet
  characters, and Chebotarev natural densities are stated using canonical `Mathlib`, `TauCeti`,
  and `PaperLib` carriers.
- **Sato–Tate reduction (`Reduction.lean`)**: In Section 1 (`main.tex:331–334`), the paper notes
  that primes `p` with `a_p = 1` have density `0` via the Hasse bound and the Sato–Tate
  theorem. Here, `hasNaturalDensity_traceOnePrimeSet_of_isSerreCurve` proves unconditionally
  under standard Lean axioms that `{p ∤ 𝒩_E : a_p = 1}` has natural density `0` for every
  Serre curve `E/ℚ` (via Cayley–Hamilton and Frobenius trace `1` in `GL₂(𝔽_ℓ)`), while
  `hasNaturalDensity_ramifiedDensityPrimeSet_iff_coprimePrimeSet_of_traceOne_zero` handles
  arbitrary elliptic curves conditioned on `{p ∤ 𝒩_E : a_p = 1}` having natural density `0`.
- **Open conjecture (`Conjecture.lean`)**: `AralaConjecture E` is formalized as a `Prop`
  statement (`IsSerreCurve E → NumberField.Set.HasNaturalDensity (coprimePrimeSet E)
  (conjecturalDensity E)`), together with unconditional proofs of `multipliable_localDensity`,
  `1 / 5 < aralaConstant`, `aralaConstant < 1 / 4`, `conjecturalDensity_pos`,
  `tendsto_maincount_density_conjecturalDensity`, and `aralaConjecture_iff_ramifiedDensityPrimeSet`.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2111_02562/Defs.lean` | §§1–5 definitions | `minimalIntegralModel`, `conductor`, `ramifiedDensitySet`, `galRepAdelic`, `galRepMod`, `galRepDivisionField`, `sgnGL2F2`, `quadDiscr`, `serreChar`, `serreSubgroup`, `IsSerreCurve`, `aralaConstant`, `entanglementFactor`, `AralaConjecture` |
| `Papers/arxiv_2111_02562/CyclotomicIntegral.lean` | §1 Theorem 1.1 & `(E - 0)(ℤ[ζ_{p^n}])` | `mem_integralPointSet_iff_forall_reduction_ne`, `integralPointSet_cyclotomic_eq_empty`, `no_cyclotomic_integral_weierstrass_solutions`, `witnessCurve368b1`, `exists_theorem_one_witness` |
| `Papers/arxiv_2111_02562/LocalCount.lean` | §3 (Lemma 3.1, Propositions 3.2–3.3) | `ell_dvd_cardModP_iff_eigenvalue_one`, `galRepDivisionField_det_arithFrobAt`, `ell_dvd_sub_one_iff_det_eq_one`, `hasNaturalDensity_frobeniusGLSet_of_surjective`, `card_badGL2_prime_eq`, `hasNaturalDensity_localCoprimePrimeSet`, `localWitness368b1_localDensity_two` |
| `Papers/arxiv_2111_02562/SerreCondition.lean` | §4 (Example 4.1, Proposition 4.3) | `sigma_sqrtΔ_eq_sgnGL2F2`, `sigma_sqrtΔ_eq_serreChar`, `sgnGL2F2_eq_serreChar_det`, `serreprop_part_i`, `serreprop_part_ii`, `serreprop_adelic`, `IsSerreCurve.surjective_galRepMod_prime`, `neg_three_sq_good_pair_ratio`, `witnessCurve27a1`, `witnessCurve64a1` |
| `Papers/arxiv_2111_02562/Reduction.lean` | §1 Hasse bound & `R_E` reduction | `frobeniusTraceAt_eq_one_of_prime_dvd_cardModP`, `hasNaturalDensity_traceOnePrimeSet_of_isSerreCurve`, `hasNaturalDensity_ramifiedDensityPrimeSet_iff_coprimePrimeSet` |
| `Papers/arxiv_2111_02562/GlobalCount.lean` | §4 Chebotarev & mod-`Π` images | `prodPrimeFinsetEquiv`, `hasNaturalDensity_avoidFinsetPrimeSet_eq_card_div`, `surjective_galRepMod_prod_of_mod_four_eq_zero`, `surjective_galRepMod_prod_of_mod_four_eq_one_not_dvd`, `range_galRepMod_prod_of_mod_four_eq_one_dvd` |
| `Papers/arxiv_2111_02562/MainCount.lean` | §4 Theorem 4.4 | `maincount_part_i`, `maincount_part_ii_not_dvd`, `maincount_part_ii_dvd`, `maincount`, `hasNaturalDensity_avoidFinset_two_three_of_discr_neg_three` |
| `Papers/arxiv_2111_02562/Conjecture.lean` | §§1, 5 (Conjectures 1.2 and 5.1, Euler product) | `multipliable_localDensity`, `aralaConstant_pos`, `one_fifth_lt_aralaConstant`, `aralaConstant_lt_one_fourth`, `entanglementFactor_pos`, `tendsto_maincount_density_conjecturalDensity`, `aralaConjecture_iff_ramifiedDensityPrimeSet` |
