# Formalization of `arXiv:2111.11144`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Allan van Hulst's elementary completeness proof for the Grabmayer–Fokkink axiom system for 1-free binary Kleene star expressions under bisimilarity.

## Source & Attribution

- **Title**: *A Complete Axiom System for 1-Free Kleene Star Expressions under Bisimilarity: An Elementary Proof*
- **Author(s)**: Allan van Hulst
- **Copyright**: Copyright © 2021 Allan van Hulst (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.11144 (`arXiv:2111.11144v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, all 17 lemmas, the main completeness theorem (Sections 2–6), the Section 8 congruence claim and open normalization conjecture for Milner's unary Kleene star theory with `1` (stated strictly as a `Prop` definition), and concrete examples from the paper, proved unconditionally over an arbitrary universe-polymorphic action type `A : Type u` under standard Lean axioms. Bisimilarity is grounded in the upstream `Cslib.LTS` and `Cslib.LTS.HomBisimilarity` framework (`Cslib.Foundations.Semantics.LTS.Basic`, `Cslib.Foundations.Semantics.LTS.Bisimulation`).

## Module Structure

- `Papers/arxiv_2111_11144.lean` — Top-level umbrella re-exporting all submodules.
- `Papers/arxiv_2111_11144/Defs.lean` — 1-free binary Kleene star terms (`Term`), states (`Value`), operational semantics (`Step`), `Cslib.LTS` encoding (`processLTS`, `Bisim`, `bisim_iff`), axiom system (`Ax`), star-nesting depth (`starDepth`), multi-step reductions (`MultiStep`, `PlusStep`), and helpers (`Teq`, `multV`).
- `Papers/arxiv_2111_11144/Soundness.lean` — Section 3 soundness proofs (`bisim_next`, `rsp_sound`, `soundness`) and bisimilarity congruence (`bisim_plus`, `bisim_mult`, `bisim_star`).
- `Papers/arxiv_2111_11144/Summation.lean` — Section 4 finite summation operator (`sigma`), `summation`, and `next_ax`.
- `Papers/arxiv_2111_11144/Normalization.lean` — Section 5 congruence (`Congr`, `congruence`), normal-form predicates (`NfMult`, `Nf`), right-compatibility, transition preservation, `congr_mult`, `congr_ex`, `nf_mult_ex`, and `normalization`.
- `Papers/arxiv_2111_11144/Completeness.lean` — Section 6 predicates (`Tail`, `Next`, `DepthIH`, `Obl`), completeness lemmas (`core`, `complete_split`, `complete`, `towards_split`, `towards`), main completeness theorem (`completeness`), and combined equivalence (`bisim_iff_ax`).
- `Papers/arxiv_2111_11144/MilnerConjecture.lean` — Section 8 Milner theory (`MilnerTerm`, `MilnerStep`, `milnerLTS`, `MilnerBisim`, `MilnerCongr`, `MilnerNfMult`, `milnerStarDepth`, `milnerNormalizationConjecture`), verified congruence theorem (`milnerCongr_right_cancel`), concrete paper examples, and a `Fin 3` joint-hypothesis non-vacuity witness (`non_vacuity_witness_fin3`).

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2111_11144`.

| Paper item (`main.tex`) | Lean declaration | Module |
| :--- | :--- | :--- |
| Section 2 Theorem (`main.tex:194-196`) | `completeness` | `Completeness.lean` |
| Lemma 1 (`lem:bisim_next`, `main.tex:202-210`) | `bisim_next` | `Soundness.lean` |
| Lemma 2 (`lem:rsp_sound`, `main.tex:212-215`) | `rsp_sound` | `Soundness.lean` |
| Lemma 3 (`lem:soundness`, `main.tex:229-232`) | `soundness` | `Soundness.lean` |
| Lemma 4 (`lem:summation`, `main.tex:259-264`) | `summation` | `Summation.lean` |
| Lemma 5 (`lem:next`, `main.tex:292-300`) | `next_ax` | `Summation.lean` |
| Lemma 6 (`lem:congruence`, `main.tex:329-333`) | `congruence` | `Normalization.lean` |
| Lemma 7 (`lem:right_compat`, `main.tex:420-424`) | `congr_right_compat`, `nfMult_right_compat` | `Normalization.lean` |
| Lemma 8 (`lem:preserved`, `main.tex:431-434`) | `nfMult_step`, `nf_step` | `Normalization.lean` |
| Lemma 9 (`lem:congr_mult`, `main.tex:453-463`) | `congr_mult` | `Normalization.lean` |
| Lemma 10 (`lem:congr_ex`, `main.tex:505-515`) | `congr_ex` | `Normalization.lean` |
| Lemma 11 (`lem:nf_mult_ex`, `main.tex:526-530`) | `nf_mult_ex` | `Normalization.lean` |
| Lemma 12 (`lem:normalization`, `main.tex:541-545`) | `normalization` | `Normalization.lean` |
| Lemma 13 (`lem:core`, `main.tex:578-594`) | `core` | `Completeness.lean` |
| Lemma 14 (`lem:complete_split`, `main.tex:616-620`) | `complete_split` | `Completeness.lean` |
| Lemma 15 (`lem:complete`, `main.tex:665-672`) | `complete` | `Completeness.lean` |
| Lemma 16 (`lem:towards_split`, `main.tex:682-687`) | `towards_split` | `Completeness.lean` |
| Lemma 17 (`lem:towards`, `main.tex:698-702`) | `towards` | `Completeness.lean` |
| Theorem 2 (`thm:completeness`, `main.tex:707-710`) | `completeness` | `Completeness.lean` |
| Conjecture 1 (`con:milner`, `main.tex:883-887`) | `milnerNormalizationConjecture` | `MilnerConjecture.lean` |

## Formalization Notes

1. **Star-nesting depth direction in Lemma `lem:normalization` (`main.tex:544`, `arXiv:2111.11144`)**: The printed statement of Lemma `lem:normalization` at `main.tex:544` writes $d(p) \le d(q)$, whereas the introduction (`main.tex:68`, "non-increased star nesting depth"), the proof sketch (`main.tex:547`), and the invocation in the proof of Theorem `thm:completeness` (`main.tex:714`, "$d(r) \le d(p)$") all state and require $d(q) \le d(p)$. We formalize the intended bound `starDepth q ≤ starDepth p` in `Papers.arxiv_2111_11144.normalization`, which directly supports the strong induction in `completeness`.
2. **Informal star-denesting example (`main.tex:157`, `arXiv:2111.11144`)**: In prose at `main.tex:157`, the paper mentions $(a * b) * c \mathbin{\underline{\leftrightarrow}} (a + b) * c$ as an example of bisimilar terms. When $a \ne c$ and $b \ne c$, these two terms are not bisimilar (and hence not axiomatically equal), because $(a * b) * c$ steps via $a$ to $(a * b) \cdot ((a * b) * c)$, which cannot immediately perform $c$, whereas $(a + b) * c$ steps via $a$ uniquely to itself and can immediately perform $c$. This is proved in `Papers.arxiv_2111_11144.example_star_denest_counterexample`; the valid denesting identity with exit term $0$, namely $(a * b) * 0 = (a + b) * 0$, is proved in `Papers.arxiv_2111_11144.ax_star_star_zero` and `Papers.arxiv_2111_11144.example_star_denest_zero`. None of the paper's numbered lemmas or theorems depend on this informal example.
3. **Parenthesization in the proof of Lemma `lem:congr_mult` (`main.tex:496`, `arXiv:2111.11144`)**: In the informal proof of Lemma `lem:congr_mult`, line 496 prints the witness as $(t \cdot (p_1 + s_2 \cdot t)) * 0$, whereas the intended witness (matching line 492) is $t \cdot ((p_1 + s_2 \cdot t) * 0)$, which is verified in `congr_star_step`.
4. **Finite summation operator (`main.tex:246-258`)**: The paper defines $\sigma(N)$ recursively on finite subsets $N \subseteq A \times V$. In Lean, `sigma` is defined on `Finset (A × Value A)` via `Finset.toList` and proved invariant under element ordering up to axiomatic equality `Ax` (`ax_sigma_of_teq`, `ax_sigma_union_of_mem_iff`), with exact transition correspondence `step_sigma_iff` and without requiring `[DecidableEq A]` on the action type `A`.
5. **Conjecture 1 (`con:milner`, `main.tex:883-887`)**: Stated as an open `Prop` definition `milnerNormalizationConjecture` (not an axiom) on Milner's unary-star language with `1`, together with a verified proof (`milnerCongr_right_cancel`) of the Section 8 congruence implication (`main.tex:868-876`).
