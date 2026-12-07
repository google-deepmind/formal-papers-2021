# Minimal Envy Matchings in the Hospitals/Residents Problem with Lower Quotas

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Changyong Hu and Vijay K. Garg, *"Minimal Envy Matchings in
the Hospitals/Residents Problem with Lower Quotas"* (`arXiv:2110.15559v1`), proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Minimal Envy Matchings in the Hospitals/Residents Problem with Lower Quotas*
- **Author(s)**: Changyong Hu, Vijay K. Garg
- **Copyright**: Copyright © 2021 Changyong Hu, Vijay K. Garg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.15559 (`arXiv:2110.15559v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, and theorems in `main.tex` (`arXiv:2110.15559v1`), following the paper's shared `[thm]` numbering counter (Definitions 1–4, Theorem 5, Lemmas 6–8, Theorem 9, Theorem 10, Lemmas 11–12):

1. **Preliminaries (Section 2, Definitions 1–4)**: HRLQ instances extending
   `Cslib.Algorithms.Lean.StableMatching.ManyToOneInstance`, hospital subscription/deficiency
   predicates, Definitions 1–4 (`IsEnvyPair`, `HasJustifiedEnvy`, `IsEnvyFree`, `IsEnvyResident`),
   equivalence between envy-freeness and absence of justified envy, optimal matching predicates
   (`IsMinEPMatching`, `IsMinERMatching`), and binary decision languages (`MinEPHRLQ`,
   `MinEP01HRLQ`, `MinERHRLQ`, `MinBP01HRLQ`).
2. **NP-Hardness of 0-1 Min-EP HRLQ (Section 3, Theorem 5 & Lemmas 6–8)**: Explicit gadget
   reduction from `Cslib.Complexity.VertexCover`, complete proofs of Lemma 6 (`lemma_perfect`),
   Lemma 7 (`lemma_yes_ep`), Lemma 8 (`lemma_no_ep`), and polynomial-time many-one reduction
   (`minEP01HRLQ_npHard`, `minEPHRLQ_npHard`, and `minBP01HRLQ_npHard` for the remark at
   `main.tex:239`).
3. **Exact `O(|E|^{t+1})`-Time Algorithm for Min-EP HRLQ (Section 3.1, Theorem 9)**: Self-contained
   proof of Yokoi's (2020) characterization (`yokoi_exists_envyFree_iff`), edge-deletion
   characterization, linear-time CSR preprocessing (`annotateProg`) and hospital-proposing Deferred
   Acceptance with early abort (`yokoiDAProg`) on `Cslib.WordRAM`, base-`|E|` odometer enumeration
   starting from `k = 0` (`minEPHRLQProg`), and uniform exact-basis Word-RAM realization
   (`exists_minEPHRLQ_wordRAM_program`, `theorem_minEP_exact_algorithm_time`).
4. **NP-Hardness of Min-ER HRLQ (Section 4, Theorem 10 & Lemmas 11–12)**: Explicit reduction from
   `Cslib.Complexity.Clique`, complete proofs of Lemma 11 (`lemma_yes_er`) and Lemma 12
   (`lemma_no_er_int` unconditionally over `ℤ` and `lemma_no_er` over `ℕ` when
   `Nat.choose K 2 ≤ edges.length`), and polynomial-time many-one reduction (`minERHRLQ_npHard`).

## Formalized Results

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2110_15559` | Module |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:99-101`) | `HRLQInstance.IsEnvyPair`, `HRLQInstance.envyPairCount` | `Defs.lean` |
| Definition 2 (`main.tex:103-105`) | `HRLQInstance.HasJustifiedEnvy` | `Defs.lean` |
| Definition 3 (`main.tex:107-109`) | `HRLQInstance.IsEnvyFree`, `HRLQInstance.isEnvyFree_iff_no_justifiedEnvy` | `Defs.lean` |
| Definition 4 (`main.tex:115-117`) | `HRLQInstance.IsEnvyResident`, `HRLQInstance.envyResidentCount` | `Defs.lean` |
| Theorem 5 (`main.tex:126-128`) | `polyTimeReducible_VertexCover_MinEP01HRLQ`, `minEP01HRLQ_npHard`, `minEPHRLQ_npHard` | `MinEPHardness.lean` |
| Lemma 6 (`main.tex:209-214`) | `lemma_perfect` | `MinEPPerfect.lean` |
| Lemma 7 (`main.tex:218-225`) | `lemma_yes_ep` | `MinEPReduction.lean` |
| Lemma 8 (`main.tex:227-234`) | `lemma_no_ep` | `MinEPReduction.lean` |
| Remark (`main.tex:239`) | `minBP01HRLQ_npHard` | `MinEPHardness.lean` |
| Yokoi's characterization (`main.tex:242, 249`) | `HRLQInstance.yokoi_exists_envyFree_iff`, `HRLQInstance.yokoiEnvyFree` | `YokoiAndAlgorithm.lean` |
| Theorem 9 (`main.tex:244-246`) | `exists_minEPHRLQ_wordRAM_program`, `theorem_minEP_exact_algorithm_time` | `WordRAMAlgorithm.lean` |
| Theorem 10 (`main.tex:257-259`) | `polyTimeReducible_Clique_MinERHRLQ`, `minERHRLQ_npHard` | `MinERHardness.lean` |
| Lemma 11 (`main.tex:286-291`) | `lemma_yes_er` | `MinERReduction.lean` |
| Lemma 12 (`main.tex:293-300`) | `lemma_no_er_int`, `lemma_no_er` | `MinERReduction.lean` |
| Joint non-vacuity witnesses | `witnessHRLQ_nonvacuity`, `minEP01HRLQ_nonvacuity`, `minERHRLQ_nonvacuity` | `Witnesses.lean` |

## Formalization Notes

- **Theorem and lemma numbering**: `main.tex` declares `defn`, `lem`, and `thm` on a single shared `[thm]` counter, so the compiled manuscript numbers the four definitions as Definitions 1–4, followed by Theorem 5, Lemmas 6–8, Theorem 9, Theorem 10, and Lemmas 11–12.
- **Theorem 9 (edge-deletion enumeration and Word-RAM hypotheses)**: The formalized odometer enumeration (`minEPHRLQProg`) starts from `k = 0` rather than `k = 1` so that envy-free instances (`t = 0`) are handled uniformly alongside `t ≥ 1`. `exists_minEPHRLQ_wordRAM_program` establishes the general `O((|E| + m + n + 1) · max(|E|, 1)^t)` bound across all instances, and `theorem_minEP_exact_algorithm_time` specializes this to `O(|E|^{t+1})` under the standard implicit graph and Word-RAM hypotheses (`HasFeasibleMatching`, `1 ≤ |E|`, `m + n ≤ 2|E|`, and word-size `Fits w (hrlqWordBound I)`).

## Module Structure

- [Papers/arxiv_2110_15559.lean](Papers/arxiv_2110_15559/): umbrella module exporting the full formalization.
- [Defs.lean](Papers/arxiv_2110_15559/Defs.lean): HRLQ instances, envy definitions, binary encodings, and decision languages.
- [MinEPReductionDefs.lean](Papers/arxiv_2110_15559/MinEPReductionDefs.lean): Vertex-Cover reduction construction and polynomial-time instance encoding.
- [MinEPPerfect.lean](Papers/arxiv_2110_15559/MinEPPerfect.lean): global feasible matching structure and Lemma 6 (`lemma_perfect`).
- [MinEPReduction.lean](Papers/arxiv_2110_15559/MinEPReduction.lean): Lemmas 7–8 (`lemma_yes_ep`, `lemma_no_ep`).
- [MinEPHardness.lean](Papers/arxiv_2110_15559/MinEPHardness.lean): polynomial-time reduction and Theorem 5 (`minEP01HRLQ_npHard`, `minEPHRLQ_npHard`, `minBP01HRLQ_npHard`).
- [MinERReduction.lean](Papers/arxiv_2110_15559/MinERReduction.lean): Clique reduction construction and Lemmas 11–12 (`lemma_yes_er`, `lemma_no_er_int`, `lemma_no_er`).
- [MinERHardness.lean](Papers/arxiv_2110_15559/MinERHardness.lean): polynomial-time reduction and Theorem 10 (`minERHRLQ_npHard`).
- [YokoiAndAlgorithm.lean](Papers/arxiv_2110_15559/YokoiAndAlgorithm.lean): Yokoi's theorem, edge-deletion correspondence, exact solver, and hospital-proposing DA invariant.
- [WordRAMLayout.lean](Papers/arxiv_2110_15559/WordRAMLayout.lean): linear CSR Word-RAM input encoding, workspace layout, and `hrlqFillRange`.
- [WordRAMAnnotatePass1.lean](Papers/arxiv_2110_15559/WordRAMAnnotatePass1.lean) & [WordRAMAnnotate.lean](Papers/arxiv_2110_15559/WordRAMAnnotate.lean): `O(m + n + |E|)` resident-rank preprocessing (`annotateProg`), realization, and history validity.
- [WordRAMYokoiStep.lean](Papers/arxiv_2110_15559/WordRAMYokoiStep.lean) & [WordRAMYokoi.lean](Papers/arxiv_2110_15559/WordRAMYokoi.lean): `O(m + n + |E|)` Yokoi DA subroutine (`yokoiDAProg`), realization, and history validity.
- [WordRAMOdometer.lean](Papers/arxiv_2110_15559/WordRAMOdometer.lean) & [WordRAMAlgorithm.lean](Papers/arxiv_2110_15559/WordRAMAlgorithm.lean): base-`|E|` odometer enumeration (`minEPHRLQProg`), realization, history validity, and Theorem 9 (`theorem_minEP_exact_algorithm_time`).
- [Witnesses.lean](Papers/arxiv_2110_15559/Witnesses.lean): non-degenerate concrete witnesses for all core structures, languages, and theorem hypotheses.
