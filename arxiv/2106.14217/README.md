# Formalization of `arXiv:2106.14217v3`: *On finite groups whose power graph is a cograph*

Standalone Lean 4 formalization of the CFSG-free part of Peter J. Cameron, Pallabi Manna and
Ranjit Mehatari, *On finite groups whose power graph is a cograph* (`arXiv:2106.14217v3`,
J. Algebra 591 (2022)). The power graph `P(G)` of a finite group joins two distinct elements
when one is a power of the other. A *power-cograph group* (`IsPCG`) is a group whose power graph
has no induced path on four vertices. The formalization covers:

- **Minimal non-power-cograph groups (§3).** This includes the characterization of
  power-cograph groups by pairs of elements of orders `p r` and `p q` (Theorem 3.1), the
  reduction to elements of order `p` or `p q` (Corollary 3.3), and the `4`-`6` test.
- **EPPO groups (§1).** These are the equivalences of Theorem 1.2 and the fact that EPPO groups
  are power-cograph groups. The "if" direction of the nilpotent classification (Theorem 1.1) is
  also included.
- **Direct products (§2).** This covers the `P₄` constructions of the "only if" direction of
  Theorem 2.1, cases (a) and (b) of its "if" direction, and Remark 2.2 (`C₄ × C₆`).
- **Examples (§4, §5).** This includes Theorem 4.1 (maximal cyclic subgroups meeting
  trivially), dihedral groups (Theorem 4.4), `S_n` for `n ≥ 6` (Theorem 4.2), and `A_n` for
  `n ≥ 7` with a repaired witness (Theorem 5.1).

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
  repaired witness, which is documented below under Formalization Notes. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

This is a **partial** formalization. The power graph and cographs are the canonical `PaperLib`
carriers `Group.powerGraph`, `Group.enhancedPowerGraph` and `SimpleGraph.IsCograph`. The following
are **out of scope**:

- the classification of non-abelian finite simple power-cograph groups (Theorem 1.3 and §5.1–§5.4).
  It depends on the Classification of Finite Simple Groups and on ATLAS data. `PaperLib` records
  it as the `megatheorem` `Group.cameronMannaMehatari_isCograph_powerGraph_iff`, which is **not**
  used here;
- the "only if" direction of Theorem 1.1 for nilpotent groups, which the paper cites from earlier
  work. Its consequence for cyclic groups is available (`isPCG_of_isCyclic_iff`, from `PaperLib`);
- the structural parts of Theorem 2.1: the normal Sylow subgroup argument and case (c) of
  the classification of power-cograph direct products;
- Theorem 4.3 (faithful semidirect products `C_p ⋊ C_{q^m}`), the remarks on solvable groups (§4.1)
  and Problem 1.4;
- the "if" directions of Theorem 4.2 (`S_n`, `n ≤ 5`) and Theorem 5.1 for `n = 6`. For
  `A_n` with `n ≤ 5` the "if" direction follows from `PaperLib`'s result for `A₅`
  (`isPCG_alternatingGroup_of_le_five`).

## Main Results

All declarations are in the namespace `Papers.arxiv_2106_14217`.

| Source Result | Lean Declaration |
| :--- | :--- |
| Definition (power-cograph group) | `IsPCG` |
| Definition (EPPO group) | `IsEPPO` |
| Definition (Gruenberg–Kegel graph has an edge) | `HasGKEdge` |
| Subgroup-closure of power-cograph groups (§1) | `IsPCG.subgroup`, `IsPCG.of_injective` |
| Theorem 1.1, "if" direction (`t:nilp_cograph`) | `isPCG_of_isPrimePow_card`, `isPCG_of_isCyclic_of_card_eq_mul` |
| Theorem 1.2 (`prime:cograph`), (a) ⇔ (b) | `thm_1_2_a_iff_b` |
| Theorem 1.2, (a) ⇔ (c) | `thm_1_2_a_iff_c` |
| Theorem 1.2, EPPO ⇒ power-cograph | `thm_1_2_pcg` |
| Remark after Theorem 1.2 (`C₁₂` vs. `D₁₂`) | `not_isPCG_C12`, `isPCG_D12`, `hasGKEdge_C12_D12` |
| Theorem 2.1 (`product:cographs`), three-primes step | `not_isPCG_of_commute_three_primes`, `prod_not_isPCG_three_primes` |
| Theorem 2.1, path `(b, ab, a, ac)` | `not_isPCG_of_commute_two`, `prod_not_isPCG_two_subgroups` |
| Theorem 2.1, "if" direction, case (a) | `prod_isPCG_of_prime_pow` |
| Theorem 2.1, "if" direction, case (b) | `prod_isPCG_of_prime_prime` |
| Remark 2.2 (`C₄ × C₆`) | `remark_2_2` |
| Theorem 3.1 (`minimal:cograph`) | `thm_3_1` |
| Theorem 3.1, converse (induced path `(g, g^r, h, h^p)`) | `IsCographWitness.isInducedP4`, `IsCographWitness.not_isPCG` |
| Corollary 3.3 | `cor_3_3` |
| `4`-`6` test (§3) | `not_isPCG_of_four_six`, `not_isPCG_of_four_six_eq` |
| Theorem 4.1 (`t:maxcyclic`) | `thm_4_1`, `IsPCG.card_isPrimePowOrSemiprime` |
| Theorem 4.2 (`symm:cograph`), "only if" | `not_isPCG_perm` |
| Theorem 4.4 (dihedral groups) | `dihedral_isPCG_iff` |
| Theorem 5.1 (`alter:cograph`), "only if" (repaired) | `not_isPCG_alternatingGroup` |
| Theorem 5.1, "if" for `n ≤ 5` | `isPCG_alternatingGroup_of_le_five` |
| Theorem 5.1, the paper's witness `(1, 2, 3, 4)` is odd | `cyc4_not_mem_alternatingGroup` |

Non-vacuity witnesses for the custom predicates and for the hypothesis of Theorem 4.1 are in
`Papers/arxiv_2106_14217/NonVacuity.lean`.

## Formalization Notes

1. **Theorem 5.1: the witness `a = (1, 2, 3, 4)` is not in `A_n`.** For `n ≥ 7` the proof
   applies the `4`-`6` test to `a = (1, 2, 3, 4)` and `b = (1, 3)(2, 4)(5, 6, 7)`. The element
   `b` is even, `a² = (1, 3)(2, 4) = b³`, and the orders are `4` and `6`, but a `4`-cycle is an
   odd permutation, so `a ∉ A_n` (`cyc4_not_mem_alternatingGroup`, `cyc4_b7`). The theorem is
   correct. The repaired witness is `a = (1, 2, 3, 4)(5, 6)`, which is even, has order `4`, and
   still satisfies `a² = (1, 3)(2, 4) = b³` (`a7`, `orderOf_a7`, `a7_sq_eq_b7_cube`). The Lean
   files number points from `0`, so this is `(0 1 2 3)(4 5)` there.

2. **Theorem 3.1: a direct proof.** The paper proves the "only if" direction by analysing a
   minimal non-power-cograph group. The formal proof avoids the minimality argument. It starts
   from an arbitrary induced path `a – b – c – d` in `P(G)`. Transitivity of the power relation
   orients it as `a → b ← c → d`, or the reverse, so that `b, d ∈ ⟨c⟩`, `b ∈ ⟨a⟩`,
   `a ∉ ⟨c⟩`, `d ∉ ⟨a⟩`, and `b, d` are incomparable (`exists_witness_of_p4`). The proof then
   distinguishes cases according to `o(c)`:
   - `o(c)` cannot be `1` or a prime power, since then `⟨c⟩` would be a chain;
   - if `o(c)` is divisible by `p q r` (pairwise distinct) or by `p² q`, the witness lies inside
     `⟨c⟩`;
   - if `o(c) = p q`, then `{o(b), o(d)} = {p, q}`. The witness is built from an element of
     `⟨a⟩` of order `p r` and an element of `⟨c⟩` of order `p q` (`exists_witness_of_pq`).

3. **Theorem 4.1, "only if".** The "only if" direction holds without the hypothesis that
   distinct maximal cyclic subgroups intersect trivially (`IsPCG.card_isPrimePowOrSemiprime`).

4. **Conventions.** Cyclic groups `C_n` are `Multiplicative (ZMod n)`, and the dihedral group of
   order `2m` is Mathlib's `DihedralGroup m`, so the paper's `D₆` (order `12`) is
   `DihedralGroup 6`. "Prime power or product of two distinct primes" is `PaperLib`'s
   `Nat.IsPrimePowOrSemiprime`, which also admits `1`. Theorem 2.1 assumes that `G` and `H` are
   non-trivial. Case (a) requires only `|G| = p^a` with `a > 0`.

All declarations are `sorry`-free and depend only on the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
