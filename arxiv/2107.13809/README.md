# Generalisations of Matrix Partitions : Complexity and Obstructions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, observations, lemmas, claims, propositions, theorems,
corollaries, and remarks of *"Generalisations of Matrix Partitions : Complexity and Obstructions"*
by Alexey Barsukov and Mamadou Moustapha Kanté (`arXiv:2107.13809`, *Theoretical Computer Science*,
DOI: `10.1016/j.tcs.2024.114652`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Generalisations of Matrix Partitions : Complexity and Obstructions*
- **Author(s)**: Alexey Barsukov, Mamadou Moustapha Kanté
- **Copyright**: Copyright © 2021 Alexey Barsukov, Mamadou Moustapha Kanté (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.13809 (`arXiv:2107.13809v1`); DOI: https://doi.org/10.1016/j.tcs.2024.114652; Published (cs.CC, DOI 10.1016/j.tcs.2024.114652)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Barsukov and Kanté introduce poset-valued relational structures over four finite label posets —
`Poset01` (`{0, 1}` discrete), `PosetCSP` (`{0 < 1}`), `PosetStar` (`{0, 1 < ⋆}`), and `PosetEmpty`
(`{∅ < 0, 1 < ⋆}`) — providing a unified framework for Constraint Satisfaction Problems (`CSP^σ`),
Feder–Hell matrix partition problems (`MP^σ`), and their symmetric and diamond-poset generalizations
(`MP_⋆^σ` and `MP_∅^σ`). All complexity-theoretic statements are formalized directly on canonical
multi-tape Turing machine complexity classes (`Cslib.Complexity.P`, `Cslib.Complexity.NP`,
`Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.PolyTimeEquiv`,
`Cslib.Complexity.NPComplete`, `Cslib.Complexity.EUThreeSAT`,
and `Turing.MultiTapeTM.{ComputableInPolyTime, ComputableInO}`), and all shared textbook results
(poset-valued relational structures and cores, primitive-positive definitions and interpretations,
Feder–Vardi high-girth sparse incomparability, Lindsey/Walsh–Hadamard submatrix discrepancy and
`2^{O(m)}` constructibility, and single-reversed oriented path rigidity) live in reusable
`PaperLib` modules under standard Lean axioms.

### Summary of Main Formalized Results

- **Section 2 — Preliminaries (`Defs.lean`)**:
  - Label posets `Poset01`, `PosetCSP` (`posetCSPEquivBool`), `PosetStar`, and `PosetEmpty`
    (`posetEmptyEquivBoolProd`), sub-poset order embeddings, and **Proposition 2.4**
    (`prop_subposet`, `mpartition_arxiv.tex:178`).
  - Injective binary encodings `encFinRelStruct`, **Definition 2.5** (`MP`, `MPStar`, `MPEmpty`,
    `CSP`, plus directed-graph specializations and `NP`-membership `mp_mem_NP`, `mpStar_mem_NP`,
    `mpEmpty_mem_NP`, `csp_mem_NP`), **Observation 2.6 & Remark 2.7** (`AdmitsMatrixPartition`,
    `obs_matrixPartition_iff`, `mpartition_arxiv.tex:209`), polynomial-time problem and family
    equivalence and dichotomy transfer (`Cslib.Complexity.PolyTimeEquiv`, `FamilyPolyTimeEmbeds`,
    `FamilyPolyTimeEquiv`, `HasPNPDichotomy`), and **Observation 2.8** (`HasUniversalStarVertex`,
    `IsNontrivialTarget`, `obs_trivial_star`, `obs_trivial_empty`, `mpartition_arxiv.tex:228`).
- **Section 3 — From `MP_∅^σ` to `CSP` (`EmptyToCSP.lean`)**:
  - Doubled signature `cspSig`, translations `toCSP` and `ofCSP`, **Observation 3.1**
    (`obs_mptocsp_ptime`, `computableInPolyTime_ofCSP`, `mpartition_arxiv.tex:251`),
    **Observation 3.2** (`obs_mptocsp_equiv`, `mpartition_arxiv.tex:255`), **Theorem 3.3**
    (`polyTimeEquiv_mpEmpty_csp`, `thm_mptocsp`, `hasPNPDichotomy_mpEmpty_iff_csp`,
    `mpartition_arxiv.tex:260`), and **Proposition 3.4** (`prop_exists_unique_core_01`,
    `prop_exists_unique_core_star`, `prop_exists_unique_core_empty`, `mpartition_arxiv.tex:288`).
- **Section 4 — Equivalence between `MP_⋆^σ` and `MP^σ` (`HadamardEquiv.lean`)**:
  - **Definition 4.2** (`IsHadamardMatrix`, `mpartition_arxiv.tex:306`), **Lemma 4.3**
    (`lem_hadamard`, `mpartition_arxiv.tex:312`), **Lemma 4.4** (`lem_monochrome`,
    `mpartition_arxiv.tex:327`), Walsh–Hadamard blow-up `starTo01`, and **Theorem 4.1**
    (`polyTimeEquiv_mp_mpStar`, `thm_mpstardichotomy`, `thm_mpstardichotomy_graph`,
    `hasPNPDichotomy_mp_iff_mpStar`, `mpartition_arxiv.tex:301`), with non-vacuity witness
    `thm_mpstardichotomy_nonvacuous`.
- **Section 5 — Arity Reductions and Tuple-Gadget Limits (`ArityReduction.lean`, `ManyToOne.lean`,
  `OneToBinary.lean`, `OneToBinaryData.lean`, `OneToBinaryGadget.lean`, `OneToBinaryPTime.lean`,
  `OneToBinarySound.lean`, `OneToBinaryReduce.lean`, `OneToBinaryWitnessDef.lean`,
  `OneToBinaryWitness.lean`)**:
  - **Theorem 5.1** (`thm_pp_definition`, `mpartition_arxiv.tex:445`), **Theorem 5.2** and its
    arity-`ℓ` generalization (`thm_binary_to_many`, `thm_arity_to_many`,
    `hasPNPDichotomy_mpStarGraph_of_many`, `mpartition_arxiv.tex:489`).
  - Single-symbol signature `tildeSig`, **Lemma 5.3** (`lem_sigmatotildesigma`,
    `mpartition_arxiv.tex:549`), **Lemma 5.4** (`lem_tildesigmatosigma`,
    `mpartition_arxiv.tex:603`), **Theorem 5.5** (`polyTimeEquiv_many_to_one`, `thm_manytoone`,
    `mpartition_arxiv.tex:649`), and **Figure 1** (`fig_arities_dichotomy_chain`,
    `mpartition_arxiv.tex:460`).
  - Core-class counting **Lemma 5.6** (`lem_3to2many`, `lem_3to2many_nat`,
    `mpartition_arxiv.tex:678`), **Corollary 5.7** (`cor_3to2many`, `mpartition_arxiv.tex:724`),
    five-condition Bulín-style tuple-substitution schemes (`BulinGadgetScheme`), **Proposition 5.8**
    (`prop_twotoincomplete`, `mpartition_arxiv.tex:779`), **Claim 1** (`cl_a_atot`,
    `mpartition_arxiv.tex:796`), and concrete unconditional non-vacuity witness
    `prop_twotoincomplete_nonvacuous`.
- **Section 6 — Minimal Obstructions and Finite Duality (`Obstructions.lean`,
  `ObstructionsEmpty.lean`)**:
  - **Definitions 6.2–6.3** (`IsInclMinObs`, `IsHomMinObs`, `ObsIncl01`, `ObsInclStar`,
    `ObsInclEmpty`, `ObsHom01`, `ObsHomStar`, `ObsHomEmpty`, `mpartition_arxiv.tex:876,881`),
    **Observation 6.4** (`obs_hom_min_inc_min`, `mpartition_arxiv.tex:887`), **Proposition 6.5**
    (`prop_homimpliesinclusion`, `mpartition_arxiv.tex:897`), **Proposition 6.6**
    (`prop_obs_star1`, `mpartition_arxiv.tex:906`), **Proposition 6.7**
    (`prop_finite_duality_01`, `prop_finite_duality_star`, `prop_finite_duality_empty`,
    `mpartition_arxiv.tex:932`), **Proposition 6.8** (`prop_hommin_star_01`,
    `mpartition_arxiv.tex:949`), **Proposition 6.9**
    (`prop_obsInclStar_finite_iff_obsIncl01_finite`, `mpartition_arxiv.tex:970`), and
    **Theorem 6.1** (`thm_finite_01_star`, `mpartition_arxiv.tex:839`).
  - **Proposition 6.10** (`prop_emptycoversstar`, `mpartition_arxiv.tex:1006`), **Corollary 6.11**
    (`cor_obsHomStar_finite_of_obsHomEmpty_finite`, `mpartition_arxiv.tex:1029`),
    **Proposition 6.12** (`prop_obsInclStar_finite_of_obsInclEmpty_finite`,
    `mpartition_arxiv.tex:1035`), **Proposition 6.13**
    (`prop_obsInclEmpty_finite_of_obsHomEmpty_finite`, `mpartition_arxiv.tex:1061`),
    **Proposition 6.14** (`prop_obsHomEmpty_finite_of_obsInclEmpty_finite`,
    `mpartition_arxiv.tex:1077`), **Lemma 6.16** (`lem_girth_general`,
    `mpartition_arxiv.tex:1098`), **Proposition 6.15** (`prop_nocycle`,
    `mpartition_arxiv.tex:1093`), and **Proposition 6.17** (`prop_emptyset_obstruction_infinite`,
    `mpartition_arxiv.tex:1126`).
- **Section 7 — `NP`-Completeness of Matrix Partitions on `01`-Trees (`TreeGadget.lean`,
  `TreeRootLemma.lean`, `TreeSoundness.lean`, `TreeComplexity.lean`)**:
  - **Lemma 7.2** (`lem_pathsincomp`, `mpartition_arxiv.tex:1174`), `threeSATTree` and
    `threeSATTarget`, **Lemma 7.3** (`lem_psize`, `mpartition_arxiv.tex:1227`), **Lemma 7.4**
    (`lem_root2root`, `mpartition_arxiv.tex:1236`), reduction equivalence
    `threeSAT_satisfiable_iff_mem_mpGraph`, polynomial-time reduction
    `polyTimeReducible_euThreeSAT_mpTree` from `Cslib.Complexity.EUThreeSAT`, **Theorem 7.1**
    (`thm_3sat`, `mpartition_arxiv.tex:1150`), and **Remark 7.5**
    (`hasPathwidthAtMost_three_threeSATTree`, `rem_3sat_bounded_pathwidth`,
    `mpartition_arxiv.tex:1255`).

## Formalization Notes

All statements in `arXiv:2107.13809` are formalized under standard Lean axioms. In two places we
make explicit a mild additional hypothesis used implicitly in the paper's proofs, together with
small illustrating examples verified under standard Lean axioms:

1. **Relation-symbol arity `≥ 2` in the Hadamard blow-up and Section 6 `01`/`⋆` obstruction
   comparisons** (Theorem 4.1 / `thm:mpstardichotomy`, `mpartition_arxiv.tex:301,401-406`;
   Theorem 6.1 / `thm:finite-O1-star`, `mpartition_arxiv.tex:839`; Proposition 6.6 /
   `prop:obs-star1`, `mpartition_arxiv.tex:906`; Proposition 6.8 / `prop:hommin-star-01`,
   `mpartition_arxiv.tex:949`; Proposition 6.9, `mpartition_arxiv.tex:970`): The Hadamard
   submatrix argument in Section 4 (`mpartition_arxiv.tex:401-406`) selects two distinct components
   of a tuple in `R_i(V_{a_1} × ⋯ × V_{a_{r_i}})`, requiring `σ.arity i ≥ 2` for every symbol
   `R_i ∈ σ` (satisfied in particular for directed graphs and all purely binary or higher-arity
   signatures). When `σ` contains a unary symbol `U`, a nontrivial target `H` satisfying
   `IsNontrivialTarget H` (Observation 2.8) with two vertices labelled `U(0) = 0`, `U(1) = 1`
   makes `MP^σ(H) = Set.univ` while the 1-vertex `⋆`-structure `G` with `U(0) = ⋆` lies outside
   `MP_⋆^σ(H)` (`Papers.«arxiv-2107.13809».mp_not_reducible_from_mpStar_unary_counterexample` and
   `Papers.«arxiv-2107.13809».prop_obs_star1_unary_counterexample`). Combining `U` with a binary
   loopless relation yields a nontrivial mixed-arity `(⋆, [2, 1])`-structure `H` with
   `Obs_{01}^⊆(H)` and `Obs_{01}^→(H)` finite (`≤ 2` vertices) while `Obs_⋆^⊆(H)` and `Obs_⋆^→(H)`
   are infinite (`Papers.«arxiv-2107.13809».thm_finite_01_star_mixed_arity_counterexample`). Adding
   the hypothesis `∀ i, 2 ≤ σ.arity i` restores Theorem 4.1 (`thm_mpstardichotomy`), Proposition
   6.6 (`prop_obs_star1`), Proposition 6.8 (`prop_hommin_star_01`), Proposition 6.9
   (`prop_obsInclStar_finite_iff_obsIncl01_finite`), and the four-way equivalence of Theorem 6.1
   (`thm_finite_01_star`), with the directed-graph specialization `thm_mpstardichotomy_graph`
   holding unconditionally.
2. **Duality-set condition on `Obs_∅^→(H)` for `∅`-structures** (Proposition 6.7 /
   `prop:finite-duality`, `mpartition_arxiv.tex:932` at `* = ∅`; Proposition 6.10 /
   `prop:emptycoversstar`, `mpartition_arxiv.tex:1006`; Corollary 6.11,
   `mpartition_arxiv.tex:1029`; Proposition 6.13, `mpartition_arxiv.tex:1061`): For a
   homomorphism-closed complement over `P_∅` (corresponding to `CSP` by Theorem 3.3), the
   non-homomorphism class `{G | G ↛ H}` can contain an infinite strictly descending homomorphism
   chain `⋯ → C_7 → C_5 → C_3` with no homomorphism-minimal element below `C_3`. For the nontrivial
   bipartite `∅`-graph `H` on `{0, 1}` with `E(0, 1) = E(1, 0) = ⋆` and `E(0, 0) = E(1, 1) = 0`
   (which satisfies `IsNontrivialTarget H`), every non-homomorphic `∅`-graph maps to a strictly
   homomorphism-smaller odd `⋆`-cycle via Kneser/odd-cycle lifting, so `Obs_∅^→(H)` is empty (hence
   finite) whereas `H` does not have finite duality and `Obs_⋆^→(H)` / `Obs_∅^⊆(H)` contain every
   odd `⋆`-cycle (`Papers.«arxiv-2107.13809».obsHomEmpty_empty_counterexample`). For `01`- and
   `⋆`-structures, `isDualitySet_obsHom01` and `isDualitySet_obsHomStar` establish the duality-set
   property unconditionally, giving `prop_finite_duality_01` and `prop_finite_duality_star` as
   stated; for `∅`-structures, `prop_finite_duality_empty` characterizes finite duality as
   finiteness of `Obs_∅^→(H)` together with `IsDualitySet (ObsHomEmpty H)` (i.e., finite duality of
   `H`), and `prop_emptycoversstar`, `cor_obsHomStar_finite_of_obsHomEmpty_finite`, and
   `prop_obsInclEmpty_finite_of_obsHomEmpty_finite` are proved under this duality-set condition
   (with the converse `prop_obsHomEmpty_finite_of_obsInclEmpty_finite` additionally yielding
   `IsDualitySet (ObsHomEmpty H)` when `Obs_∅^⊆(H)` is finite).
