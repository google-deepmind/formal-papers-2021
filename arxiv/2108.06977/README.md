# On Partial Augmentations of Elements in Integral Group Rings (`arXiv:2108.06977`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Victor Bovdi and Attila Maróti, *On partial augmentations of elements in
integral group rings* (`arXiv:2108.06977`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no external axioms or unproven hypotheses.

## Formalization Notes

Victor Bovdi and Attila Maróti, *On partial augmentations of elements in integral group rings*,
`arXiv:2108.06977` (DOI: `10.1142/s0219498823501724`).

None.

## Source & Attribution

- **Title**: *On partial augmentations of elements in integral group rings*
- **Author(s)**: Victor Bovdi, Attila Maróti (Victor Bovdi, Attila Maroti)
- **Copyright**: Copyright © 2022 Victor Bovdi, Attila Maróti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.06977 (`arXiv:2108.06977v1`, staged from `main.tex` without an explicit version suffix in `NOTICE`); DOI: https://doi.org/10.1142/s0219498823501724; *Journal of Algebra and Its Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs have been translated and formalized in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, remark, intermediate equation, theorem, and corollary in the compiled TeX source
(`main.tex`, lines 1–345) is formalized on canonical `Mathlib`,
`TauCeti`, and `PaperLib` group-ring carriers (`MonoidAlgebra R G`,
`TauCeti.MonoidAlgebra.augmentation`, `MonoidAlgebra.normalizedUnits`,
`MonoidAlgebra.classTraceLinearMap`, `MonoidAlgebra.partialAugmentation`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 Definitions & Background**:
  - Embedding `G →* V(RG)` (`ofNormalizedUnit`, `ofNormalizedUnit_injective`) and unit
    decomposition `U(RG) ≃* V(RG) × U(R)` (`unitsEquivNormalizedProd`).
  - Partial augmentations `MonoidAlgebra.partialAugmentation`, prime-power order slices
    `primePowOrderSet` (`G{n}`), generalized traces `generalizedTrace` (`Tr^(n)(u)`), and group
    torsion order spectrum `torsionOrderSpectrum`.
  - Classical background results cited in Section 1 and Section 2 — the Berman–Higman theorem,
    Cohn–Livingstone's exponent theorem, the Luthar–Passi character formula, Hales–Luthar–Passi
    torsion and idempotent bounds, Zalesskii's theorem, and Weiss's idempotent bound — are proved
    under standard Lean axioms in `PaperLib.Algebra.MonoidAlgebra.PartialAugmentation` and
    `PaperLib.Algebra.MonoidAlgebra.TorsionUnits`.
- **Theorem 2 (`theorem2`, `theorem2_of_pow_eq`) & Nilpotent Specializations (`theorem2_of_pow_eq_zero`, `theorem2_nilpotent`)**:
  - For an arbitrary group `G`, `u : MonoidAlgebra ℤ G`, prime `p`, and `q = q' * m > 0` where
    `m = ordProj[p] q` is the `p`-part of `q` and `¬ p ∣ q'`, proves the modular partial-augmentation
    congruence modulo `p` via cyclic-shift `Fin q` orbit-length decomposition and divisor-restricted
    Möbius inversion (Equations `(4)`–`(6)`), together with the nilpotent specialization when
    `q' < nilpotencyClass u ≤ q`.
- **Formula `(9)` (`formula9`) & Theorem 1 (`theorem1`)**:
  - For a finite group `G` and torsion normalized unit `u : MonoidAlgebra.normalizedUnits ℤ G`,
    combines Equation `(7)` (`equation7`), Dirichlet's theorem on primes in arithmetic progression
    (`Nat.forall_exists_prime_gt_and_modEq`), Cohn–Livingstone's exponent theorem (`equation8`),
    the Hales–Luthar–Passi partial-augmentation bound, and the `4n` double-divisor Möbius bound to
    establish Formula `(9)` and Theorem 1 (generalizing `0 < k` to arbitrary `k : ℕ`).
- **Corollary 1 (`corollary1_modEq`, `corollary1_eq`)**:
  - For an idempotent `e : MonoidAlgebra ℚ G` and `u : MonoidAlgebra ℤ G` satisfying
    `mapRingHom G (Int.castRingHom ℚ) u = β • e` with `¬ (p : ℤ) ∣ β`, proves congruence `(3)`
    modulo `p` over arbitrary groups and exact equality in `ℤ` over finite groups whenever
    `p > 4q' · |β| · |G|^(3/2)`.
- **Non-Abelian `Equiv.Perm (Fin 3)` Witnesses**:
  - Explicit intended-domain non-vacuity checks on the symmetric group `S₃` for nilpotent elements
    (`permFinThreeNilpotent_witness`), torsion normalized units
    (`permFinThreeTorsion_theorem1_witness`), and non-central rational idempotents
    (`permFinThreeSwap_corollary1_witness`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2108_06977.lean` | Public umbrella exporting all formalization modules |
| `Papers/arxiv_2108_06977/Basic.lean` | Normalized unit decomposition, torsion spectrum, `G{n}`, generalized traces `Tr^(n)`, Möbius inversion, and `4n` divisor bounds |
| `Papers/arxiv_2108_06977/CyclicOrbits.lean` | `hasRootPowConj`, `conjClassSumWhere`, double-divisor Möbius telescoping, tuple products, and cyclic-shift `Fin q` orbit periodicity |
| `Papers/arxiv_2108_06977/CyclicCongruence.lean` | Proof of Theorem 2 (`theorem2`, Equations `(4)`–`(6)`), nilpotent specializations (`theorem2_nilpotent`), and `S₃` nilpotent witness |
| `Papers/arxiv_2108_06977/TorsionIdempotentRelations.lean` | Equations `(7)`–`(8)`, Formula `(9)`, Theorem 1 (`theorem1`), Corollary 1 (`corollary1_modEq`, `corollary1_eq`), and `S₃` witnesses |
| `## Formalization Notes` | Formalization notes record (`None.`) |
