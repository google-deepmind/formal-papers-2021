# State Complexity of Protocols With Leaders (`arXiv:2109.15171`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *State Complexity of Protocols With Leaders*
- **Author(s)**: Jérôme Leroux
- **Copyright**: Copyright (c) 2021 the author(s)
- **Source**: https://arxiv.org/abs/2109.15171 (`arXiv:2109.15171v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, examples, lemmas, theorems, and corollaries of Jérôme Leroux's paper *"State Complexity of Protocols With Leaders"* (`arXiv:2109.15171`) in Lean 4 under `namespace Papers.arxiv_2109_15171`.

The headline result proves that any protocol with finite interaction-width stably computing the threshold counting predicate $\phi_{i \ge n}$ satisfies

$$n \le (4 + 4\,\mathrm{width}(\xrightarrow{*}) + 2\,|\rho_L|)^{|P|^{(|P|+2)^2}},$$

and consequently, for any $h < \tfrac{1}{2}$ and $m \ge 1$, every protocol stably computing $\phi_{i \ge n}$ with interaction-width at most $m$ and at most $m$ leaders requires $\Omega((\log\log n)^h)$ states.

### Upstream Library Reuse

- `Cslib.Foundations.Semantics.LTS.Basic`: `Cslib.LTS` and `Cslib.LTS.MTr` provide the labeled transition system and multi-step execution carrier for both Petri net firing sequences (`transitionLTS`, `ReachWord`) and control-state Petri net paths (`ControlStatePetriNet.lts`, `ControlStatePetriNet.IsPath`).
- `Mathlib`: finite sets and cardinalities (`Fintype`, `Finset`, `Set.ncard`), linear algebra (`Module.finrank`, `LinearMap.ker`) for the Grinberg–Sevast'yanov rearrangement step, and real logarithms/powers (`Real.log`, `Real.rpow`, `isLittleO_log_rpow_atTop`) for Corollary 2.

## Axioms

- **Megatheorems / external axioms**: None. Every auxiliary result used in the paper — including Rackoff's coverability length bound (Appendix A), Euler's lemma for total multicycles, and the small-solution multicycle reduction (proved unconditionally via the Grinberg–Sevast'yanov / Steinitz rearrangement lemma) — is proved from first principles.

## Module Structure

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2109_15171/Defs.lean` | Sections 2–3 | Configurations, norms, protocols, output stability, stable computation, counting predicates, transitions, Petri nets (`Cslib.LTS`), interaction-width, Section 3 equivalence |
| `Papers/arxiv_2109_15171/Examples.lean` | Section 4 | Example 1 (`TwoState`, width $n$, $0$ leaders) and Example 2 (`SixState`, width $\le 2$, $n$ leaders) |
| `Papers/arxiv_2109_15171/Stabilization.lean` | Section 5 & Appendix A | `(T, F)`-stabilization, Lemma `lem:stable`, Lemma `lem:large`, Rackoff's Lemma `lem:rackoff`, Lemma `lem:basis` |
| `Papers/arxiv_2109_15171/BottomConfig.lean` | Section 6 | Bottom-component extraction step (`lem:extract`) and iterated bottom-configuration theorem (`thm:extract`) |
| `Papers/arxiv_2109_15171/ControlStateNet.lean` | Section 7 | Control-state Petri nets (`Cslib.LTS`), path/cycle decompositions, Euler's Lemma (`lem:euler`), short total cycles (`lem:total`) |
| `Papers/arxiv_2109_15171/MulticycleReduction.lean` | Section 7 | Grinberg–Sevast'yanov rearrangement lemma, minimal zero-sum length bound, and Multicycle Reduction (`lem:multi`) |
| `Papers/arxiv_2109_15171/MainTheorem.lean` | Sections 4 & 8 | Proof of Theorem 1 (`thm:main`: `state_complexity_lower_bound`) |
| `Papers/arxiv_2109_15171/Asymptotics.lean` | Section 4 | Explicit inequality (`main.tex:233`), Corollary 2 (`cor:main`: `state_complexity_asymptotic`), and intended-domain non-vacuity witnesses |
| `Papers/arxiv_2109_15171.lean` | Root | Public re-export umbrella |

## Theorem & Definition Index

All declarations live in `namespace Papers.arxiv_2109_15171`.

| Source Item (`main.tex`) | Lean Declaration | Module |
| :--- | :--- | :--- |
| Protocol, $S_0$, $S_1$, stably computing (Sec. 2) | `Protocol`, `IsZeroStable`, `IsOneStable`, `Protocol.StablyComputes`, `countingPredicate` | `Defs` |
| Petri net, width, Sec. 3 equivalence (Sec. 3) | `Transition`, `PetriNet`, `interactionWidth`, `PetriNet.ofRelWidth_reachable_eq` | `Defs` |
| Example 1 (`main.tex:175-188`) | `example1Protocol`, `example1Protocol_stablyComputes`, `example1Protocol_interactionWidth` | `Examples` |
| Example 2 (`main.tex:191-212`) | `example2Protocol`, `example2Protocol_stablyComputes`, `example2Protocol_width_le_two` | `Examples` |
| Theorem 1 (`thm:main`, `main.tex:219-222`) | `state_complexity_lower_bound` | `MainTheorem` |
| Corollary 2 (`cor:main`, `main.tex:226-235`) | `state_complexity_asymptotic`, `state_complexity_asymptotic_explicit` | `Asymptotics` |
| Lemma 3 (`lem:stable`, `main.tex:240-245`) | `isStabilized_iff_isZeroStable`, `protocol_isStabilized_iff_isZeroStable` | `Stabilization` |
| Lemma 4 (`lem:large`, `main.tex:253-258`) | `reachWord_lift_of_large` | `Stabilization` |
| Lemma 5 (`lem:rackoff`, `main.tex:266-271`, App. A) | `exists_short_cover_word` | `Stabilization` |
| Lemma 6 (`lem:basis`, `main.tex:275-280`) | `isStabilized_of_restrict_le` | `Stabilization` |
| Theorem 7 (`thm:extract`, `main.tex:294-304`) | `extract_bottom_config` | `BottomConfig` |
| Lemma 8 (`lem:extract`, `main.tex:308-340`) | `extract_step` | `BottomConfig` |
| Lemma 9 (`lem:euler`, `main.tex:382-384`) | `euler_lemma` | `ControlStateNet` |
| Lemma 10 (`lem:total`, `main.tex:387-392`) | `exists_total_cycle_le` | `ControlStateNet` |
| Lemma 11 (`lem:multi`, `main.tex:397-435`) | `multicycle_reduction` | `MulticycleReduction` |
| Non-vacuity witnesses (Examples 1 & 2) | `state_complexity_nonvacuous` | `Asymptotics` |

## Verification

Build and check under the repository's strict gates:

```bash
lake build
lake exe module-system Papers.arxiv_2109_15171
lake exe axioms --module Papers.arxiv_2109_15171
lake exe runLinter --no-build
```
