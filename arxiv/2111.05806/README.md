# On the Efficiency of a General Attack Against the MOBS Cryptosystem

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Christopher Battarbee, Delaram Kahrobaei, Dylan Tailor, and
Siamak F. Shahandashti, *On the efficiency of a general attack against the MOBS cryptosystem*
(`arXiv:2111.05806v2`).

## Source & Attribution

- **Title**: *On the efficiency of a general attack against the MOBS cryptosystem*
- **Author(s)**: Christopher Battarbee, Delaram Kahrobaei, Dylan Tailor, Siamak F. Shahandashti
- **Copyright**: Copyright © 2021 Christopher Battarbee, Delaram Kahrobaei, Dylan Tailor, Siamak F. Shahandashti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.05806v2 (`arXiv:2111.05806v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`) (https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conventions

All algebraic definitions, constructions, equations, structural decompositions, complexity bounds,
and key-recovery theorems in `main.tex` (`arXiv:2111.05806v2`) are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2111_05806`.

- **Empirical experiments in Sections 4–5**: The Python Monte-Carlo sampling code, histograms
  (Figure 1), and Spearman correlation scatter plots (Figure 2, whose external `.png` image
  files are not included in the staged `.tex` source) are empirical computational experiments
  rather than mathematical theorems and are not formalized as statistical claims. Instead, we
  formally prove the exact underlying algebraic identities (direct-product decomposition,
  product formulas for solution counts and left principal ideal sizes, the fiber-sum identity,
  eventual exponent stabilization and per-bit permutation under `σ`, and concrete `3 × 3`
  non-degenerate witnesses for non-uniqueness, early-exponent growth, equal ideal size with
  unequal solution counts, and regularity/non-regularity).
- **Composition convention in Section 1**: For the semidirect product
  `(g, h) * (g', h') = (θ(h')(g) * g', h * h')` and holomorph
  `(g, φ) * (g', φ') = (φ'(g) * g', φ ∘ φ')` (`main.tex:39-42`), associativity holds under
  right-acting / diagrammatic composition `(φ ∘ φ')(x) = φ'(φ(x))` (i.e., `φ.trans φ'` and
  `θ : H →ₙ* (MulAut S)ᵐᵒᵖ`).
- **Key recovery from `h^x(M)` in Section 3**: The remark at `main.tex:83` states that given
  `h^x(M)` one can compare `h^x(A)` and `A` to recover `h^x` by inspection and compute the key.
  In `mobs_recover_perm_of_distinct_slices` and `mobs_recover_key_of_distinct_slices`, we repair
  the source typo by comparing `h^x(M)` and `M` (rather than `h^x(A)` and `A`) and make explicit
  the mathematically necessary hypothesis that the single-bit slices of `M` are pairwise distinct
  (`Function.Injective (fun i ↦ pull i M)`), without which `h^x` is not uniquely determined by
  `h^x(M)`.
- **Upstream reuse**: Bit strings `BitStringSemiring k` are explicitly bridged to
  `Cslib.BitString k` (`Cslib.Foundations.Data.BitString`), and matrix semirings, automorphism
  groups, permutation orders, and the Chinese Remainder Theorem reuse canonical `Mathlib`
  declarations.

## Modules

- `Papers.arxiv_2111_05806` (`Papers/arxiv_2111_05806.lean`): root umbrella re-exporting all
  submodules.
- `Papers.arxiv_2111_05806.Semidirect` (`Papers/arxiv_2111_05806/Semidirect.lean`): semigroup
  semidirect products, holomorphs, reverse iterated products (`revProdPos`, `revProd`), key
  agreement, the telescoping equality, left principal semigroup ideals, regularity, monotonicity
  and stabilization of solution counts and ideal sizes on finite monoids, and the fiber-sum
  identity.
- `Papers.arxiv_2111_05806.MOBS` (`Papers/arxiv_2111_05806/MOBS.lean`): the Boolean semiring
  `BoolSemiring`, `BitStringSemiring k` (with equivalence to `Cslib.BitString k`), `BoolMatrix n`
  and `MOBSMatrix n k`, the direct-product isomorphism `pullEquiv`, entrywise bit-permutation
  automorphisms (`mobsPermRingAut`, `mobsPermMulAut`, `mobsPermHom`), disjoint prime-cycle
  permutations and order theorems (including the suggested `n = 3, k = 381` parameter set),
  MOBS key agreement and telescoping equality, and key recovery from `h^x(M)` when slices are
  distinct.
- `Papers.arxiv_2111_05806.Decomposition` (`Papers/arxiv_2111_05806/Decomposition.lean`):
  bit-slice decomposition and reassembly bijections and product formulas for both telescoping
  solution counts and left principal ideals, row-level factorizations for single-bit Boolean
  matrices, per-bit stabilization and `σ`-permutation theorems explaining Sections 5.1 and 5.3,
  the `k * 2^(n^2)` vs. `2^(k * n^2)` complexity bound of Section 6.1, and concrete `3 × 3`
  non-degenerate witnesses.
- `Papers.arxiv_2111_05806.MonicoAttack` (`Papers/arxiv_2111_05806/MonicoAttack.lean`):
  Monico's exponent attack (`a : ℕ` and `a : ℤ`), the generalized commuting-automorphism attack
  for both semigroups and monoids, bit-slice decomposition and prime-cycle Chinese Remainder
  Theorem assembly for MOBS, and a joint non-vacuity witness for `n = 3, k = 2 + 3 = 5`.

## Source-to-Lean Correspondence

| Source section (`main.tex`) | Mathematical content | Lean declaration(s) in `Papers.arxiv_2111_05806` |
| :--- | :--- | :--- |
| §1 (`main.tex:39-40`) | Semidirect product of semigroups `(g, h)(g', h') = (θ(h')(g)g', hh')` | `SemidirectSemigroup` |
| §1 (`main.tex:41-42`) | Holomorph `S ⋊ Aut(S)` and identification with `θ = id` | `Holomorph`, `Holomorph.equivSemidirect` |
| §2 (`main.tex:49, 60`) | Reverse iterated product `∏_{i=0}^{x-1} h^i(M)` | `revProdPos`, `revProd`, `revProd_eq_list_prod`, `holomorph_pow` |
| §2 (`main.tex:51`) | `k`-bit string semiring `(OR, AND)`, `n × n` MOBS matrices, bit-permutation automorphisms | `BoolSemiring`, `BitStringSemiring`, `bitStringSemiringEquiv`, `MOBSMatrix`, `mobsPermRingAut`, `mobsPermMulAut`, `mobsPermHom` |
| §2 (`main.tex:53-67`) | Key-exchange protocol, first-component independence, and shared key agreement `K_A = K_B` | `holomorph_key_step_val`, `revProdPos_key_agreement`, `revProd_key_agreement`, `MOBSRound`, `mobs_key_agreement`, `mobsRound_aliceKey_eq_bobKey` |
| §2.1 (`main.tex:69-70`) | Order of disjoint prime cycles; first 16 primes sum to `381` (`n = 3, k = 381`) | `blockCyclePerm`, `orderOf_blockCyclePerm`, `orderOf_mobsPermMulAut`, `mobsPrimes`, `sum_mobsPrimes_eq_381`, `orderOf_mobsSuggestedPerm`, `orderOf_mobsSuggestedAut` |
| §3 (`main.tex:77`) | Telescoping equality `h(A)M = h^x(M)A` | `telescoping_equality_semigroup`, `telescoping_equality`, `mobs_telescoping_equality` |
| §3 (`main.tex:83`) | Recovering `h^x` and `K` from `h^x(M)` when slices are distinct | `mobs_recover_perm_of_distinct_slices`, `mobs_recover_key_of_distinct_slices` |
| §3 (`main.tex:85`) | Admissibility of `Y = h^x(M)`, non-uniqueness in MOBS, and left principal ideal `{YA}` | `telescopingSolutions`, `pow_mem_telescopingSolutions`, `leftPrincipalIdeal`, `exists_mobs_nonunique_telescoping_solutions` |
| §4 (`main.tex:88, 138-148`) | Direct-product isomorphism `pull`, cardinality `2^(n^2)`, and solution-count product formula | `pull`, `pullEquiv`, `card_boolMatrix`, `leftEqSolutionsEquiv`, `card_leftEqSolutions_mobs`, `card_mobs_telescopingSolutions`, `card_leftEqSolutions_bool` |
| §4 (`main.tex:170-191`) | Left principal ideal decomposition and product formula | `leftPrincipalIdealEquiv`, `card_leftPrincipalIdeal_mobs`, `card_leftPrincipalIdeal_bool` |
| §5 (`main.tex:204, 240-255`) | Experimental bitstring lengths `10` (3 primes) and `197` (12 primes) | `sum_first_three_and_twelve_primes` |
| §5.1 (`main.tex:206, 212-230`) | Eventual exponent-independence, early-exponent growth, and per-bit permutation by `σ` | `card_telescopingSolutions_mono`, `exists_card_telescopingSolutions_eventually_const`, `singleBitTelescopingSolutions_subset_succ`, `exists_singleBitTelescoping_eventually_permuted`, `exists_mobs_strict_growth_telescoping_solutions` |
| §5.3 (`main.tex:208, 261-265`) | Fiber-sum inverse relation, ideal stabilization, same ideal size with distinct solution counts, and regularity | `sum_card_leftEqSolutions_leftPrincipalIdeal`, `exists_card_leftPrincipalIdeal_eventually_const`, `exists_singleBit_leftPrincipalIdeal_eventually_permuted`, `exists_mobs_same_ideal_diff_solutions`, `IsRegular`, `exists_mobs_regular`, `exists_mobs_not_regular` |
| §6.1 (`main.tex:294`) | Complexity reduction from `2^(k * n^2)` to `k * 2^(n^2)` | `card_mobsMatrix`, `decomp_work_le_bruteforce`, `decomp_work_lt_bruteforce`, `mobs_suggested_decomp_work_lt_bruteforce` |
| §6.2 (`main.tex:299`) | Monico's exponent attack (`h^a(M)A = h(A)M ⇒ h^a(B)A = K`), existence of `a`, and prime-cycle CRT assembly | `exists_monico_exponent`, `monico_attack_nat`, `monico_attack_int`, `monico_attack_semigroup_int`, `mobs_monico_eq_iff_pull`, `mobs_monico_crt_key_recovery`, `exists_mobs_monico_crt_witness` |
| §6.2 (`main.tex:301`) | Generalized Monico attack for any automorphism `ψ` commuting with `φ` | `monico_generalized_attack_semigroup`, `monico_generalized_key_recovery_semigroup`, `monico_generalized_attack`, `monico_generalized_key_recovery` |
