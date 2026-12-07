# Formalization of `arXiv:2103.12251`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every compiled definition, theorem, corollary, equation, and proof in Vinny Pagano's preprint *A $p$-adic approach to piecewise polynomial dynamical systems* (`arXiv:2103.12251`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A $p$-adic Approach To Piecewise Polynomial Dynamical Systems*
- **Author(s)**: Vinny Pagano
- **Copyright**: Copyright © 2021 Vinny Pagano (`\copyrightnote{}` in `main.tex`)
- **Source**: https://arxiv.org/abs/2103.12251 (`arXiv:2103.12251v1`, submitted 2021-03-22; arXiv math.DS)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Explicit open-conjecture binder**: Theorem 6 (`main.tex:209-213`) explicitly assumes the Collatz conjecture, formalized cleanly as an explicit `Prop` hypothesis `(hc : Nat.CollatzConjecture)` in `Papers.arxiv_2103_12251.collatz_orbit_to_two_identity_of_conjecture` alongside the unconditional prefix identity `Papers.arxiv_2103_12251.collatz_orbit_to_two_identity`.
- **Compiled source boundary**: Covers 100% of the compiled mathematical content of `main.tex` up to `\end{document}` (excluding `%`-comments and `\begin{comment}...\end{comment}` blocks that are omitted from the compiled PDF).
- **Namespace**: Every declaration in `Papers/arxiv_2103_12251/` lives inside `namespace Papers.arxiv_2103_12251`, built on canonical `Mathlib` types (`ℤ_[p]`, `ℚ_[p]`, `ℤ[X]`), `TauCeti` $p$-adic integer lemmas, and `Nat.collatzStep` / `Nat.CollatzConjecture` from `PaperLib.NumberTheory.Collatz.Basic`.

## Module Map

| Module | Role |
| :--- | :--- |
| `Papers/arxiv_2103_12251.lean` | Root re-export module for all five submodules |
| `Papers/arxiv_2103_12251/CycleStats.lean` | Orbit statistics ($S_{\mathfrak{P}}, S_{\mathfrak{P}}^k, N_{\mathfrak{P}}, S$) and piecewise polynomial maps |
| `Papers/arxiv_2103_12251/PadicCorrespondence.lean` | $p$-adic convergence and the $p$-adic correspondence theorem in $\mathbb{Z}_p$ and $\mathbb{Q}_p$ |
| `Papers/arxiv_2103_12251/CycleEquations.lean` | $\mathbb{Z}_p$-to-$\mathbb{Z}$ identity, summed cycle identity, and main cycle theorem |
| `Papers/arxiv_2103_12251/CollatzCycles.lean` | Uncompressed Collatz map, cycle-to-divergence reduction, and Collatz cycle corollaries |
| `Papers/arxiv_2103_12251/InverseAndOrbits.lean` | Inverse Collatz map, cycle inequalities, and orbit-to-`2` prefix identities |

## Correspondence to `main.tex`

| Source Item (`main.tex`) | Primary Lean 4 Declaration(s) (`Papers.arxiv_2103_12251.*`) |
| :--- | :--- |
| Abstract (`main.tex:38-41`): uncompressed $\mathrm{Col}$ & cycle-to-divergence reduction | `collatz`, `collatzConjecture_iff_collatz`, `collatz_no_nontrivial_cycles_reduces`, `collatz_no_nontrivial_cycles_reduces_bddAbove` |
| Definition 1 (`main.tex:44-48`): $S_{\mathfrak{P}}, N_{\mathfrak{P}}, S = S_{\mathfrak{P}} + S_{\neg\mathfrak{P}}$ | `orbitSum`, `orbitPowSum`, `orbitCount`, `totalOrbitSum`, `orbitSum_add_not` |
| Theorem 1 (`main.tex:49-56`, ``): $(p - 1)S = \dots$ | `piecewisePolyMap`, `IsPiecewisePolyStep`, `piecewisePoly_cycle_stat_eq`, `piecewisePoly_cycle_stat_eq_of_coeff` |
| Theorem 2 (`main.tex:64-82`, ``) | `padic_correspondence`, `padic_correspondence_subtype`, `padic_correspondence_padic`, `padic_correspondence_of_coeff` |
| Theorem 3 (`main.tex:84-101`, ``) | `cycle_mul_pow_sub_one_eq`, `cycle_mul_pow_sub_one_eq_of_coeff`, `cycle_mul_pow_sub_one_eq_of_padic` |
| Theorem 4 (`main.tex:103-129`, ``) | `cycle_p_sub_one_mul_totalOrbitSum_eq`, `cycle_p_sub_one_mul_totalOrbitSum_eq_of_coeff`, `cycle_p_sub_one_mul_totalOrbitSum_eq_of_pow_sub_one` |
| Corollary 1 (`main.tex:133-136`, ``) | `collatz_twoadic_correspondence`, `collatz_twoadic_correspondence_subtype`, `collatz_twoadic_correspondence_padic`, `collatz_twoadic_correspondence_int` |
| Corollary 2 (`main.tex:150-155`, ``) | `collatz_cycle_mul_pow_sub_one_eq`, `collatz_cycle_mul_pow_sub_one_eq_int` |
| Corollary 3 (`main.tex:168-173`, ``) | `collatz_cycle_sum_eq`, `collatz_cycle_sum_eq_int` |
| Equation (`main.tex:190-193`, ``): $S = 5 S_{\mathrm{odd}} + 2 N_{\mathrm{odd}}$ | `collatz_cycle_stat_eq`, `collatz_cycle_stat_eq_int`, `collatz_cycle_stat_trivial_witness` |
| Inverse Collatz map & Theorem 5 (`main.tex:194-203`): $2S \le 5 S_{\mathrm{odd}'} - N_{\mathrm{even}'}$ | `invCollatz`, `intInvCollatz`, `collatz_invCollatz`, `invCollatz_cycle_two_mul_sum_eq`, `invCollatz_cycle_stat_le`, `rightInverse_collatz_cycle_stat_le` |
| Inverse Collatz inequalities (`main.tex:205-207`) | `step_cycle_parity_count_eq`, `invCollatz_cycle_count_eq`, `invCollatz_cycle_even'_le`, `invCollatz_cycle_odd'_ge`, `invCollatz_cycle_diff_le`, `rightInverse_collatz_cycle_inequalities` |
| Theorem 6 (`main.tex:209-222`): $S - (5 S_{\mathrm{odd}} + 2 N_{\mathrm{odd}}) = 2(n - 1)$ | `collatz_orbit_prefix_identity`, `collatz_orbit_to_two_identity`, `collatz_orbit_to_two_identity_of_conjecture` |

## Formalization Notes

Source: Vinny Pagano, *A $p$-adic Approach To Piecewise Polynomial Dynamical Systems*, `arXiv:2103.12251` (`main.tex`).
