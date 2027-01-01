# Formalization of `arXiv:2106.14217v3`: *On finite groups whose power graph is a cograph*

> This formalization is of v3 of the paper on arXiv — see [formalization.yaml](formalization.yaml) for the version metadata and scope.

Standalone Lean 4 formalization of Peter J. Cameron, Pallabi Manna and
Ranjit Mehatari, *On finite groups whose power graph is a cograph* (`arXiv:2106.14217v3`,
J. Algebra 591 (2022)). The power graph `P(G)` of a finite group joins two distinct elements
when one is a power of the other. A *power-cograph group* (`IsPCG`) is a group whose power graph
has no induced path on four vertices. The formalization covers:

- **EPPO and nilpotent groups (§1).** Full characterizations of finite nilpotent power-cograph
  groups (Theorem 1.1) and EPPO groups (Theorem 1.2), plus subgroup closure and `C₁₂` vs. `D₁₂`.
- **Direct products (§2).** Full biconditional classification of finite nontrivial direct products
  `G × H` whose power graph is a cograph (Theorem 2.1, including case (c) faithful semidirect
  products and the normal Sylow argument) and Remark 2.2 (`C₄ × C₆`).
- **Minimal non-power-cograph groups (§3).** Characterization of power-cograph groups by pairs of
  elements of orders `p r` and `p q` (Theorem 3.1), nontrivial center of minimal non-power-cograph
  groups (Remark 3.2), reduction to elements of order `p` or `p q` (Corollary 3.3), and the
  `4`-`6` test.
- **Examples and solvable groups (§4).** Theorem 4.1 (maximal cyclic subgroups meeting trivially),
  `S_n` iff `n ≤ 5` (Theorem 4.2), faithful semidirect products `C_p ⋊ C_{q^m}` (Theorem 4.3),
  dihedral groups (Theorem 4.4), Example 4.5 (`F₇ = C₇ ⋊ C₆`), and a formal counterexample to
  Example 4.6 (`H₃ ⋊ C₂`).
- **Simple groups (§5).** `A_n` iff `n ≤ 6` with a repaired witness (Theorem 5.1), full
  classification of `PSL(2, q)` (§5.1), `PSU(3, q)` for odd `q` (Theorem 5.2) and even `q ≥ 4`
  (Theorem 5.3), `PSL(3, 4)` (§5.2), `SL(3, q)` central quotients (Theorem 5.5 forward),
  `PSp(4, F)` (Theorem 5.6), higher-rank classical families `PSU(r + 1, q)` for `r ≥ 3`
  (including `PSU(4, q)` and `PSU(5, q)`), `PSp(2m, F)` for `m ≥ 2`, and `PSL(n, F)` for `n ≥ 4`
  (§§5.2–5.3), Suzuki groups `Sz(2^{2m+1})` (full Theorem 5.4 characterization, both directions),
  a uniform odd-characteristic obstruction for untwisted Lie-type families of rank `≥ 2`
  (`B_l`, `D_l`, `F_4`, `E_6`, `E_7`, `E_8`, and `G_2`; Theorem 5.7 odd `q`), Observation 5.8
  (`M₁₁`), and 14 additional sporadic groups (`M₁₂`, `M₂₂`, `M₂₃`, `M₂₄`, `J₁`, `J₂`, `HS`, `McL`,
  `Co₃`, `Fi₂₂` on `TauCeti`'s permutation models; `M`, `B`, `Fi₂₃`, `Fi₂₄'` on Coxeter-quotient
  presentations).

## Source & Attribution

- **Title**: *On finite groups whose power graph is a cograph*
- **Author(s)**: Peter J. Cameron, Pallabi Manna, Ranjit Mehatari
- **Copyright**: Copyright © 2021 Peter J. Cameron, Pallabi Manna, Ranjit Mehatari (retained
  under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2106.14217> (`arXiv:2106.14217v3`); DOI:
  <https://doi.org/10.1016/j.jalgebra.2021.09.034>; Journal of Algebra, 591 (2022), 59-74
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. They include a
  repaired witness (Theorem 5.1) and a formal counterexample (Example 4.6), which are documented
  below under Formalization Notes. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

This is a **partial** formalization: the power graph and cographs use the canonical `PaperLib`
carriers `Group.powerGraph`, `Group.enhancedPowerGraph`, and `SimpleGraph.IsCograph`, and all
formalized theorems are proved from scratch under standard Lean axioms. All results in §§1–4
(Theorems 1.1, 1.2, 2.1, 3.1, 4.1–4.4, Remarks 2.2 and 3.2, Corollary 3.3, Example 4.5, and the
Example 4.6 counterexample) and the classical and concrete sporadic families of §5 (Theorem 5.1,
§5.1 `PSL(2, q)`, Theorems 5.2, 5.3, 5.5-forward, 5.6, `PSL(3, 4)`, higher-rank `PSL(n, q)` /
`PSp(2m, q)` / `PSU(r + 1, q)`, Observation 5.8 `M₁₁`, plus `M₂₂` and `HS`) are formalized.
Remaining out of scope:

- full assembly of **Theorem 1.3** (the paper's complete classification of finite non-abelian
  simple power-cograph groups, which relies on CFSG);
- the Ree groups `²G₂(3^{2m+1})` (§5.1), `²F₄(2^{2m+1})`, Tits group `²F₄(2)'`, `³D₄(q)`,
  `²E₆(2^e)`, `²D₄(2^e)`, `G₂(2^k)` (Theorem 5.7 even `q`), and the `q = 2` cases of
  `B_l, D_l, ²D_l, F₄, E₆, E₇, E₈` (odd-characteristic untwisted rank-`≥ 2` families plus twisted
  `²D_l` and `²E₆` are covered by `LieTypeOdd.lean`, and even-characteristic `q = 2^e ≥ 4`
  families `B_l, D_l, ²D_l, F₄, E₆, E₇, E₈` are covered by `LieTypeEven.lean`);
- the remaining 11 sporadic simple groups in **Theorem 5.9** (`Co₁`, `Co₂`, `He`, `HN`, `J₃`,
  `J₄`, `Ly`, `O'N`, `Ru`, `Suz`, `Th`), which currently have raw transcribed presentations only
  in `TauCeti` with no permutation models or subgroup-embedding theorems;
- the brief general solvable-group remarks in §4.1 (note that Problem 1.4 in §1 is an open
  question posed in the paper, not a theorem).

## Main Results

All declarations are in the namespace `Papers.arxiv_2106_14217`.

| Source Result | Lean Declaration |
| :--- | :--- |
| Definition (power-cograph group) | `IsPCG` |
| Definition (EPPO group) | `IsEPPO` |
| Definition (Gruenberg–Kegel graph has an edge) | `HasGKEdge` |
| Subgroup-closure of power-cograph groups (§1) | `IsPCG.subgroup`, `IsPCG.of_injective` |
| Theorem 1.1 (`t:nilp_cograph`), full iff | `thm_1_1` |
| Theorem 1.2 (`prime:cograph`), (a) ⇔ (b) | `thm_1_2_a_iff_b` |
| Theorem 1.2, (a) ⇔ (c) | `thm_1_2_a_iff_c` |
| Theorem 1.2, EPPO ⇒ power-cograph | `thm_1_2_pcg` |
| Remark after Theorem 1.2 (`C₁₂` vs. `D₁₂`) | `not_isPCG_C12`, `isPCG_D12`, `hasGKEdge_C12_D12` |
| Theorem 2.1 (`product:cographs`), full iff | `thm_2_1` |
| Theorem 2.1, three-primes step | `not_isPCG_of_commute_three_primes`, `prod_not_isPCG_three_primes` |
| Theorem 2.1, path `(b, ab, a, ac)` | `not_isPCG_of_commute_two`, `prod_not_isPCG_two_subgroups` |
| Theorem 2.1, "if" direction, cases (a)–(c) | `prod_isPCG_of_prime_pow`, `prod_isPCG_of_prime_prime`, `prod_isPCG_of_semidirect` |
| Remark 2.2 (`C₄ × C₆`) | `remark_2_2` |
| Theorem 3.1 (`minimal:cograph`) | `thm_3_1` |
| Theorem 3.1, converse (induced path `(g, g^r, h, h^p)`) | `IsCographWitness.isInducedP4`, `IsCographWitness.not_isPCG` |
| Remark 3.2 (minimal non-PCG has nontrivial center) | `IsMinimalNonPCG`, `remark_3_2` |
| Corollary 3.3 | `cor_3_3` |
| `4`-`6` test (§3) | `not_isPCG_of_four_six`, `not_isPCG_of_four_six_eq` |
| Theorem 4.1 (`t:maxcyclic`) | `thm_4_1`, `IsPCG.card_isPrimePowOrSemiprime` |
| Theorem 4.2 (`symm:cograph`), full iff (`n ≤ 5`) | `thm_4_2`, `not_isPCG_perm`, `isPCG_perm_five` |
| Theorem 4.3 (`C_p ⋊ C_{q^m}` is EPPO / PCG) | `thm_4_3`, `isEPPO_semidirect_prime_primePow` |
| Theorem 4.4 (dihedral groups) | `dihedral_isPCG_iff` |
| Example 4.5 (`F₇ = C₇ ⋊ C₆` is PCG, order 42) | `Frobenius7`, `example_4_5` |
| Example 4.6 (`H₃ ⋊ C₂`, counterexample) | `not_isPCG_heisenberg3_semidirect_C2` |
| Theorem 5.1 (`alter:cograph`), full iff (`n ≤ 6`, repaired) | `thm_5_1`, `not_isPCG_alternatingGroup`, `isPCG_alternatingGroup_of_le_six` |
| Theorem 5.1, the paper's witness `(1, 2, 3, 4)` is odd | `cyc4_not_mem_alternatingGroup` |
| §5.1 (`PSL(2, q)` for `q ≥ 4`, full iff) | `psl2_isPCG_iff` |
| Theorem 5.2 (`PSU(3, q)`, odd `q`) | `thm_5_2`, `thm_5_2_quotient` |
| Theorem 5.3 (`PSU(3, 2^k)` for `k ≥ 2`) | `thm_5_3`, `thm_5_3_quotient` |
| §5.2 (`PSL(3, 4)` is EPPO / PCG) | `isEPPO_psl3_4`, `isPCG_psl3_4` |
| Theorem 5.5 (`sl3q`), `SL(3, q) ⧸ Z` ⇒ `q ∈ {2, 4}` | `thm_5_5_only_if` |
| Theorem 5.6 (`PSp(4, F)`) | `thm_5_6` |
| §§5.2–5.3 (`PSU(r + 1, q)` for `r ≥ 3`, incl. `PSU(4, q)`, `PSU(5, q)`) | `not_isPCG_psu_of_three_le`, `not_isPCG_psu4`, `not_isPCG_psu5` |
| §5.3 (`PSp(2m, F)` for `m ≥ 2` and `PSL(n, F)` for `n ≥ 4`) | `not_isPCG_psp_of_two_le`, `not_isPCG_psl_of_four_le` |
| Observation 5.8 (`M₁₁`) | `obs_5_8` |
| §5.4 (`M₂₂`, `HS`, `M₁₂`, `M₂₃`, `M₂₄`, `J₁`, `J₂`, `McL`, `Co₃`, `Fi₂₂`) | `not_isPCG_M22`, `not_isPCG_HS`, `not_isPCG_M12`, `not_isPCG_M23`, `not_isPCG_M24`, `not_isPCG_J1`, `not_isPCG_J2`, `not_isPCG_McL`, `not_isPCG_Co3`, `not_isPCG_Fi22` |
| §5.4 (`M`, `B`, `Fi₂₃`, `Fi₂₄'` via Coxeter trees, part of Theorem 5.9) | `not_isPCG_Monster_of_not_comm`, `not_isPCG_BabyMonster_of_not_comm`, `not_isPCG_Fi23_of_not_comm`, `not_isPCG_Fi24Prime_of_not_comm` |
| Theorem 5.4 (`Sz(2^{2m+1})`, full iff on both models) | `isPCG_suzukiGroup_iff`, `isPCG_suzukiLieGroup_iff`, `isPCG_suzukiGroup_only_if`, `isPCG_suzukiGroup_if`, `exists_orderOf_eq_suzuki_plus`, `exists_orderOf_eq_suzuki_minus`, `suzuki_four_coprime`, `suzuki_card`, `orderOf_unipotent_eq_two_or_four`, `isPrimePowOrSemiprime_sub_one_of_isPCG_suzukiGroup`, `isPrimePowOrSemiprime_sub_one_of_isPCG_suzukiLieGroup`, `centralizer_unipotent_le_unipotentSubgroupOf`, `centralizer_torus_eq_torusRange` |
| §§5.2–5.3 & Theorem 5.7 (odd-char rank-`≥ 2` Lie-type families, incl. `²D_l`, `²E₆`) | `not_isPCG_geckCandidate_of_odd_char_fixed`, `not_isPCG_geckCandidate_of_odd_char`, `not_isPCG_G2_of_odd_char`, `not_isPCG_F4_of_odd_char`, `not_isPCG_E6_of_odd_char`, `not_isPCG_E7_of_odd_char`, `not_isPCG_E8_of_odd_char`, `not_isPCG_B_of_odd_char`, `not_isPCG_D_of_odd_char`, `not_isPCG_twistedD_of_odd_char`, `not_isPCG_twistedE6_of_odd_char` |
| §§5.2–5.3 (even-char `q = 2^e ≥ 4` Lie-type families, incl. `²D_l`) | `not_isPCG_geckCandidate_of_even_char_ge_four_fixed`, `not_isPCG_geckCandidate_of_even_char_ge_four`, `not_isPCG_B_of_even_char_ge_four`, `not_isPCG_D_of_even_char_ge_four`, `not_isPCG_twistedD_of_even_char_ge_four`, `not_isPCG_F4_of_even_char_ge_four`, `not_isPCG_E6_of_even_char_ge_four`, `not_isPCG_E7_of_even_char_ge_four`, `not_isPCG_E8_of_even_char_ge_four` |

Non-vacuity witnesses for the custom predicates and headline hypotheses are in
`Papers/arxiv_2106_14217/NonVacuity.lean`.

## Formalization Notes

1. **Theorem 5.1: the witness `a = (1, 2, 3, 4)` is not in `A_n`.** For `n ≥ 7` the proof
   applies the `4`-`6` test to `a = (1, 2, 3, 4)` and `b = (1, 3)(2, 4)(5, 6, 7)`. The element
   `b` is even, `a² = (1, 3)(2, 4) = b³`, and the orders are `4` and `6`, but a `4`-cycle is an
   odd permutation, so `a ∉ A_n` (`cyc4_not_mem_alternatingGroup`, `cyc4_b7`). The theorem is
   correct. The repaired witness is `a = (1, 2, 3, 4)(5, 6)`, which is even, has order `4`, and
   still satisfies `a² = (1, 3)(2, 4) = b³` (`a7`, `orderOf_a7`, `a7_sq_eq_b7_cube`). The Lean
   files number points from `0`, so this is `(0 1 2 3)(4 5)` there.

2. **Example 4.6: no semidirect product `H₃ ⋊ C₂` is a power-cograph group.** In §4.1,
   Example 4.6 considers the extraspecial group `H₃` of order `27` and exponent `3`
   (`HeisenbergGroup (ZMod 3)`) extended by an involution acting as `-1` on `H₃ / Z(H₃)`, and
   states that the resulting group of order `54` is a power-cograph group. However, any
   automorphism of `H₃` acting as `-1` on `H₃ / Z(H₃)` fixes `Z(H₃)` pointwise (since
   `[x⁻¹, y⁻¹] = [x, y]`), so the center `Z(H₃) ≅ C₃` commutes with the involution `t`, yielding
   elements of order `6` sharing a common involution/cube or order-`3` square; more generally,
   every homomorphism `φ : Multiplicative (ZMod 2) →* MulAut (HeisenbergGroup (ZMod 3))` produces
   a Theorem 3.1 obstruction (`not_isPCG_heisenberg3_semidirect_C2` in `Examples.lean`).

3. **Theorem 3.1: a direct proof.** The paper proves the "only if" direction by analysing a
   minimal non-power-cograph group. The formal proof avoids the minimality argument (while
   formalizing Remark 3.2 separately as `remark_3_2`). It starts from an arbitrary induced path
   `a – b – c – d` in `P(G)`. Transitivity of the power relation orients it as `a → b ← c → d`,
   or the reverse, so that `b, d ∈ ⟨c⟩`, `b ∈ ⟨a⟩`, `a ∉ ⟨c⟩`, `d ∉ ⟨a⟩`, and `b, d` are
   incomparable (`exists_witness_of_p4`). The proof then distinguishes cases according to `o(c)`:
   - `o(c)` cannot be `1` or a prime power, since then `⟨c⟩` would be a chain;
   - if `o(c)` is divisible by `p q r` (pairwise distinct) or by `p² q`, the witness lies inside
     `⟨c⟩`;
   - if `o(c) = p q`, then `{o(b), o(d)} = {p, q}`. The witness is built from an element of
     `⟨a⟩` of order `p r` and an element of `⟨c⟩` of order `p q` (`exists_witness_of_pq`).

4. **Theorem 4.1, "only if".** The "only if" direction holds without the hypothesis that
   distinct maximal cyclic subgroups intersect trivially (`IsPCG.card_isPrimePowOrSemiprime`).

5. **Conventions.** Cyclic groups `C_n` are `Multiplicative (ZMod n)`, and the dihedral group of
   order `2m` is Mathlib's `DihedralGroup m`, so the paper's `D₆` (order `12`) is
   `DihedralGroup 6`. "Prime power or product of two distinct primes" is `PaperLib`'s
   `Nat.IsPrimePowOrSemiprime`, which also admits `1`. Theorem 2.1 assumes that `G` and `H` are
   non-trivial. Case (a) requires only `|G| = p^a` with `a > 0`.
