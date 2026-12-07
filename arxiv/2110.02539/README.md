# Formalization of `arxiv-2110.02539`: *On a different weighted zero-sum constant*

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Standard Lean axioms Lean 4 (`v4.36.0`, `module` system) formalization of Santanu Mondal, Krishnendu Paul, and Shameek Paul, *On a different weighted zero-sum constant* (`main.tex`, `arXiv:2110.02539v4`, published in *Discrete Mathematics*, DOI [`10.1016/j.disc.2023.113350`](https://doi.org/10.1016/j.disc.2023.113350)).

## Formalization Notes

### 1. Theorem 3 (Three-Set Cauchy–Davenport Theorem)

1. **Exact source location**: `main.tex` (Section 2, Theorem 3, lines 164–166):
   > "Let $p$ be a prime and $X, Y, W$ be subsets of $\mathbb{Z}_p$. Then either $X + Y + W = \mathbb{Z}_p$ or $|X + Y + W| \geq |X| + |Y| + |W| - 2$."
2. **Counterexample explaining why the literal statement is false**:
   The statement omits the standard Cauchy–Davenport hypothesis that $X$, $Y$, and $W$ are **nonempty**. Take $p = 2$, $X = \emptyset$, $Y = \mathbb{Z}_2$, and $W = \mathbb{Z}_2$. Then:
   - $X + Y + W = \emptyset \neq \mathbb{Z}_2$, and
   - $|X + Y + W| = 0 < 0 + 2 + 2 - 2 = 2 = |X| + |Y| + |W| - 2$.
3. **Compiling Lean disproof satisfying all remaining original hypotheses**:
   `Papers.arxiv_2110_02539.three_add_card_ge_without_nonempty_false` in [`QuadraticWeights.lean`](Papers/arxiv_2110_02539/QuadraticWeights.lean#L77-L85):
   - Proves `¬ (∀ (p : ℕ), p.Prime → ∀ (X Y W : Set (ZMod p)), X + Y + W = Set.univ ∨ X.ncard + Y.ncard + W.ncard - 2 ≤ (X + Y + W).ncard)` using `p = 2`, `X = ∅`, `Y = Set.univ`, `W = Set.univ`.
4. **Sharp amended theorem**:
   `Papers.arxiv_2110_02539.three_add_eq_univ_or_ncard_ge` in [`QuadraticWeights.lean`](Papers/arxiv_2110_02539/QuadraticWeights.lean#L90-L93):
   - Adds `(hX : X.Nonempty) (hY : Y.Nonempty) (hW : W.Nonempty)` and proves `X + Y + W = Set.univ ∨ X.ncard + Y.ncard + W.ncard - 2 ≤ (X + Y + W).ncard` (via `ZMod.three_add_set_eq_univ_or_ncard_ge` in `PrimePowerWeights.lean`). All uses in Theorem 4 (via Chintamani–Moriya's lemma `p ≥ 7`) satisfy nonemptiness.

### 2. Boundary Domain Clarifications (Implicit in Section 1)

Throughout the paper, Section 1 specifies finite groups/modules, positive moduli $n \in \mathbb{N}_{\ge 1}$ (`ZMod n` finite), and nonempty weight sets $A$ (`main.tex:84, 109`). Accordingly, Lean formalizations make these implicit domain assumptions explicit where required by Lean's totalized types:
- `hn : n ≠ 0` (since `ZMod 0 = ℤ` is infinite and `U(0) = {±1}` has $C_{\{±1\}}(\mathbb{Z}) = 0$ by `sInf ∅ = 0`);
- `hn : 2 ≤ n` in Theorem 2 (`Papers.arxiv_2110_02539.weightedConsecZeroSum_compl_zero`), paired with `Papers.arxiv_2110_02539.compl_zero_nonempty_iff` and `Papers.arxiv_2110_02539.weightedConsecZeroSum_compl_zero_one` proving that at `n = 1` the weight set `ZMod 1 \ {0}` is empty (`C_∅(1) = 0`), violating Section 1's global nonemptiness convention for $A$;
- `hm₁ : m₁ ≠ 0`, `hm₂ : m₂ ≠ 0`, and `hA : A.Nonempty` in Lemma 3 (`Papers.arxiv_2110_02539.weightedConsecZeroSum_mul_ge_of_castHom_subset`), reflecting Section 1's standing domain assumptions (`main.tex:84, 99`) that rings `ZMod m` are finite (`m ≥ 1`) and weight sets are nonempty (whereas Lean totalization gives `C_∅(n) = 0`).

## Source & Attribution

- **Title**: *On a different weighted zero-sum constant*
- **Author(s)**: Santanu Mondal, Krishnendu Paul, Shameek Paul
- **Copyright**: Copyright © 2021 Santanu Mondal, Krishnendu Paul, Shameek Paul (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.02539 (`arXiv:2110.02539v4`, submitted 2021-10-06, updated 2023-02-05)
- **Published Version**: *Discrete Mathematics*, DOI [`10.1016/j.disc.2023.113350`](https://doi.org/10.1016/j.disc.2023.113350)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture Overview

### Layer 3 — Reusable Mathematical Foundations (`PaperLib/`)

- `PaperLib/Combinatorics/Additive/WeightedZeroSum.lean`: Ordered non-abelian consecutive product-one pigeonhole (`List.prefix_prod_pigeonhole`), ordered sequence Davenport constant (`Group.seqDavenport`), module weighted zero-sum predicates (`List.IsWeightedZeroSum`, `List.HasWeightedZeroSumSubseq`, `List.HasWeightedConsecZeroSum`), constants (`Module.weightedDavenport`, `Module.weightedConsecZeroSum`), transfer/unit-scaling APIs, and `AddCommGroup.consecZeroSum_eq_card_of_isAddCyclic`.
- `PaperLib/Combinatorics/Additive/ModularWeights.lean`: Unit-power weight sets `ZMod.unitPowSet`, quotient surjectivity, supermultiplicativity `ZMod.weightedConsecZeroSum_mul_ge`, Chinese Remainder characterization `ZMod.isWeightedZeroSum_unitPowSet_iff_forall_primeFactors`, divisible-block lifting `ZMod.isWeightedZeroSum_unitPowSet_of_dvd_val`, and modulo-`3` factorization `Nat.oneModThreePart` / `Nat.nonOneModThreePart`.
- `PaperLib/FieldTheory/IndexThreeSubgroup.lean`: Index-three multiplicative subgroup coset structure (`Subgroup.neg_one_mem_of_index_eq_three`), Leep–Shapiro Claim 1, Theorem 1 (`Field.unitsVal_add_self_eq_univ_of_index_eq_three`), and Proposition 6.1 (`Field.unitsVal_add_smul_eq_ne_zero_of_index_eq_three`) over arbitrary finite and infinite fields.
- `PaperLib/Combinatorics/Additive/PrimePowerWeights.lean`: Iterated Cauchy–Davenport sumsets over `ZMod p`, Hensel unit-power lifting (`ZMod.exists_pow_eq_primePow_of_prime`), generic `m`-unit list completion, and Griffiths, Chintamani–Moriya, and Sarkar prime-power lemmas.

### Layer 4 — Paper Formalization (`Papers/arxiv_2110_02539/`)

All 59 public paper declarations are scoped under `namespace Papers.arxiv_2110_02539`:

- Sections 1 & 4 (`U(n)`, `ZMod n \ {0}`): [`UnitWeights.lean`](Papers/arxiv_2110_02539/UnitWeights.lean)
- Sections 2 & 5 (`U(n)^2`, `Q_p`, `N_p`, three-set Cauchy–Davenport): [`QuadraticWeights.lean`](Papers/arxiv_2110_02539/QuadraticWeights.lean)
- Sections 3 & 6 (`U(n)^3`, `p ≡ 1 (mod 3)`, squarefree & general bounds): [`CubicWeights.lean`](Papers/arxiv_2110_02539/CubicWeights.lean)

## Source-to-Lean Correspondence

| Source Location (`main.tex`) | Mathematical Result | Lean Declaration(s) |
|:--- |:--- |:--- |
| Theorem 1 (L67–69) | Non-abelian consecutive product-one pigeonhole | `Papers.arxiv_2110_02539.exists_le_consec_prod_eq_one_of_card_le` |
| Definitions 1–2 & Inequality (L75–83) | `IsProdOne`, `D(G) ≤ \|G\|` | `List.IsProdOne`, `Group.seqDavenport`, `Papers.arxiv_2110_02539.seqDavenport_le_card_of_finite` |
| Definitions 3–5 & Observation 1 (L86–104) | `A`-weighted sequences, `0 < D_A(M) ≤ C_A(M) ≤ \|M\|` | `List.IsWeightedZeroSum`, `Module.weightedDavenport`, `Module.weightedConsecZeroSum`, `Papers.arxiv_2110_02539.weighted_constants_pos_and_le_card` |
| Corollary 1 (L111–113) | Cyclic group `C(G) = \|G\|` | `Papers.arxiv_2110_02539.weightedConsecZeroSum_one_of_isAddCyclic` |
| Theorem 2 (L119–120) | `C_{ZMod n \ {0}}(n) = 2` (`2 ≤ n`) | `Papers.arxiv_2110_02539.compl_zero_nonempty_iff`, `Papers.arxiv_2110_02539.weightedConsecZeroSum_compl_zero_one`, `Papers.arxiv_2110_02539.weightedConsecZeroSum_compl_zero` |
| Prime remark (L127) & Observation 2 (L146) | `C_{U(p)}(p) = 2`; fixed-length obstruction | `Papers.arxiv_2110_02539.weightedConsecZeroSum_unitPowSet_one_prime`, `Papers.arxiv_2110_02539.not_exists_infix_length_isWeightedZeroSum` |
| Theorem 3 (L164–166) | 3-set Cauchy–Davenport (**formalization note repaired**) | `Papers.arxiv_2110_02539.three_add_card_ge_without_nonempty_false`, `Papers.arxiv_2110_02539.three_add_eq_univ_or_ncard_ge` |
| Section 2 Setup & Remark (L168–172) | `Q_p`, `N_p`, `D_{Q_p}(p) = D_{N_p}(p) = C_{N_p}(p) = 3` | `Papers.arxiv_2110_02539.quadNonResidues`, `Papers.arxiv_2110_02539.quadNonResidues_def`, `Papers.arxiv_2110_02539.mem_quadNonResidues_iff`, `Papers.arxiv_2110_02539.quadNonResidues_nonempty_of_odd_prime`, `Papers.arxiv_2110_02539.natCard_quadResidues_of_odd_prime`, `Papers.arxiv_2110_02539.isWeightedZeroSum_quadNonResidues_iff`, `Papers.arxiv_2110_02539.weightedDavenport_and_consec_quadNonResidues_prime`, `Papers.arxiv_2110_02539.weightedDavenport_quadResidues_prime` |
| Theorem 4 (L174–176) & Section 1 Bullet 2 | `C_{Q_p}(p) = 3` (`p ≠ 2`), `C_{Q_2}(2) = 2` | `Papers.arxiv_2110_02539.weightedConsecZeroSum_quadResidues_prime` |
| Section 3 Remarks (L212, L216) | `U(p)^3 = U(p)` vs index `3` | `Papers.arxiv_2110_02539.unitPowSet_three_prime_ne_one_mod_three`, `Papers.arxiv_2110_02539.unitPowSet_three_index_three_of_one_mod_three` |
| Theorem 5 (L222–224) | Leep–Shapiro Theorem 1 (`G + G = F`) | `Papers.arxiv_2110_02539.unitsVal_add_self_eq_univ_of_index_three` |
| Theorem 6 (L227–229) | Leep–Shapiro Prop. 6.1 (`G + aG = F*`) | `Papers.arxiv_2110_02539.unitsVal_add_smul_eq_units_of_index_three` |
| Lemma 1 (L232–234) & Remark 3.1 (L245–247) | 3-unit prime cubic lemma & `7, 13` sharpness | `Papers.arxiv_2110_02539.isWeightedZeroSum_unitPowSet_three_prime_ne_seven_thirteen`, `Papers.arxiv_2110_02539.cubic_prime_three_units_sharpness` |
| Theorem 7 (L249–251) & Section 1 Bullet 4 | `D_{U(p)^3}(p) = C_{U(p)^3}(p) = 3` (`p ≠ 7`) | `Papers.arxiv_2110_02539.le_weightedDavenport_unitPowSet_three_of_mod_three_eq_one`, `Papers.arxiv_2110_02539.weightedDavenport_and_consec_unitPowSet_three_of_ne_seven` |
| Lemma 2 (L266–268) & Section 1 Bullet 4 | `D_{U(7)^3}(7) = 3` and `C_{U(7)^3}(7) = 4` | `Papers.arxiv_2110_02539.weightedDavenport_and_consec_unitPowSet_three_seven` |
| Lemma 3 (L297–299) & Section 1 Bullet 7 | Supermultiplicativity of `C_A(n)` | `Papers.arxiv_2110_02539.weightedConsecZeroSum_mul_ge_of_castHom_subset` |
| Corollary 2 (L315–317) | `2 ^ Ω(n) ≤ C_{U(n)}(n)` | `Papers.arxiv_2110_02539.weightedConsecZeroSum_unitPowSet_one_ge_two_pow_omega` |
| Corollary 3 (L323–325) | `C_{U(2^k)}(2^k) = C_{±1}(2^k) = 2^k` | `Papers.arxiv_2110_02539.weightedConsecZeroSum_unitPowSet_two_pow` |
| Observations 3 & 4 (L333–341) | CRT unit-power characterizations | `Papers.arxiv_2110_02539.isWeightedZeroSum_unitPowSet_one_iff_prime_dvd`, `Papers.arxiv_2110_02539.isWeightedZeroSum_unitPowSet_iff_prime_dvd` |
| Lemmas 4 & 5 (L344–357) | Quotient lifting & divisible lifting | `Papers.arxiv_2110_02539.exists_castHom_eq_of_mem_unitPowSet`, `Papers.arxiv_2110_02539.castHom_div_val_eq`, `Papers.arxiv_2110_02539.isWeightedZeroSum_unitPowSet_of_dvd`, `Papers.arxiv_2110_02539.isWeightedZeroSum_unitPowSet_one_and_two_of_dvd` |
| Lemma 6 (L368–370) | Griffiths' lemma (`p` odd, `2` units) | `Papers.arxiv_2110_02539.isWeightedZeroSum_unitPowSet_one_of_primePow_coprime_seq` |
| Theorem 8 & Corollary 4 (L372–403) | `C_{U(n)}(n) = 2 ^ Ω(n)` for odd `n` | `Papers.arxiv_2110_02539.weightedConsecZeroSum_unitPowSet_one_le_of_odd`, `Papers.arxiv_2110_02539.weightedConsecZeroSum_unitPowSet_one_eq_of_odd` |
| Corollary 5 (L425–427) | `2^r 3^{Ω(m)} ≤ C_{U(2^r m)^2}(2^r m)` | `Papers.arxiv_2110_02539.weightedConsecZeroSum_unitPowSet_two_ge_of_eq_two_pow_mul` |
| Lemma 7 (L435–437) & Remark 5.1 (L439–441) | Chintamani–Moriya (`p ≥ 7`) & sharpness | `Papers.arxiv_2110_02539.isWeightedZeroSum_unitPowSet_two_of_primePow_ge_seven`, `Papers.arxiv_2110_02539.quadratic_small_prime_sharpness_examples` |
| Theorem 9 & Corollary 6 (L443–469) | `C_{U(n)^2}(n) = 3^{Ω(n)}` (`p ≥ 7`) | `Papers.arxiv_2110_02539.weightedConsecZeroSum_unitPowSet_two_le_of_prime_ge_seven`, `Papers.arxiv_2110_02539.weightedConsecZeroSum_unitPowSet_two_eq_of_prime_ge_seven` |
| Corollary 7 (L503–505) | `2^{Ω(n₂)} 3^{Ω(n₁)} 4^r ≤ C_{U(7^r n)^3}(7^r n)` | `Papers.arxiv_2110_02539.weightedConsecZeroSum_unitPowSet_three_ge_seven_pow_mul` |
| Theorem 10, Corollary 8 & Remark 6.1 (L513–567) | Squarefree `C_{U(n)^3}(n) = 2^{Ω(n₂)} 3^{Ω(n₁)}` & `7` sharpness | `Papers.arxiv_2110_02539.weightedConsecZeroSum_unitPowSet_three_le_of_squarefree`, `Papers.arxiv_2110_02539.weightedConsecZeroSum_unitPowSet_three_eq_of_squarefree`, `Papers.arxiv_2110_02539.cubic_squarefree_seven_dvd_sharpness` |
| Lemma 8, Remark 6.2, Corollary 9 & Remark 6.3 (L571–596) | Prime-power 4-unit cubic lemmas & sharpness | `Papers.arxiv_2110_02539.isWeightedZeroSum_unitPowSet_three_primePow_ge_thirteen`, `Papers.arxiv_2110_02539.unitPowSet_three_eq_one_of_two_mod_three_primePow`, `Papers.arxiv_2110_02539.isWeightedZeroSum_unitPowSet_three_primePow_ne_three_seven`, `Papers.arxiv_2110_02539.cubic_four_units_sharpness` |
| Theorem 11 (L599–601) & Section 1 Bullet 6 | `2^{Ω(n₂)} 3^{Ω(n₁)} ≤ C_{U(n)^3}(n) ≤ 2^{Ω(n₂)} 4^{Ω(n₁)}` | `Papers.arxiv_2110_02539.weightedConsecZeroSum_unitPowSet_three_le_of_not_dvd`, `Papers.arxiv_2110_02539.weightedConsecZeroSum_unitPowSet_three_bounds` |

## Non-Vacuity & Sharpness Witnesses

Authentic composite and prime-power witnesses verify joint satisfiability of every main theorem on non-degenerate moduli:
- `Papers.arxiv_2110_02539.odd_unit_weightedConsecZeroSum_composite_witnesses`: non-squarefree `45 = 3^2 · 5` (`C = 8`), squarefree `15 = 3 · 5` (`C = 4`), `8 = 2^3` (`C = 8`).
- `Papers.arxiv_2110_02539.quadratic_unitPowSet_composite_witnesses`: `77 = 7 · 11` (`C = 9`), prime power `343 = 7^3` (`C = 27`), `60 = 2^2 · 15` (`36 ≤ C`).
- `Papers.arxiv_2110_02539.cubic_unitPowSet_composite_witnesses`: `95 = 5 · 19` (`C = 6`), `285 = 3 · 5 · 19` (`C = 12`), non-squarefree `845 = 5 · 13^2` (`18 ≤ C ≤ 32`), `665 = 7 · 95` (`24 ≤ C`).
