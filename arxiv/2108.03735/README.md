# Lean 4 Formalization of `arXiv:2108.03735`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of León Bohn and Christof Löding, *Constructing deterministic ω-automata from
examples by an extension of the RPNI algorithm* (`arXiv:2108.03735v1`, `irclearning.tex`, MFCS
2021) in Lean 4 (`v4.36.0`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Constructing deterministic $\omega$-automata from examples by an extension of the RPNI algorithm*
- **Author(s)**: León Bohn, Christof Löding
- **Copyright**: © León Bohn and Christof Löding
- **Source**: https://arxiv.org/abs/2108.03735 (`arXiv:2108.03735v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Summary

The paper extends the RPNI algorithm to deterministic ω-automata. It gives consistency
algorithms for Büchi, generalized Büchi, parity and Rabin conditions (Section 3), the learning
algorithm `Sprout` (Section 4), and results on active learning (Section 5).

This formalization covers Section 2 (preliminaries), the *correctness* of the Section 3
algorithms, the correctness of the reduction behind Lemma 6, the algorithm `Sprout` with
Proposition 8 (it returns an automaton consistent with the sample), and the *core statement* of
Theorem 9: for every ω-language with an informative right congruence there is a finite sample
such that `Sprout` returns an automaton for the language on every consistent sample extending it.

**Not formalized** (see `## Formalization Notes`): running-time and size bounds (polynomial time
of the algorithms, NP-membership/hardness, polynomial size of characteristic samples),
Lemma 22, Propositions 10, 11 and 35, Lemmas 31–34, and Section 5 (Theorem 12, Proposition 13).

## Section-to-Lean Map

| Paper | Module | Content |
| :--- | :--- | :--- |
| §2 | `Basic`, `Preliminaries` | partial conditions, acceptance conditions, transition systems, runs, infinity sets, samples, `∼_L`, escaping words, `Ω`-consistency |
| §3, Lemmas 14, 15, Thm 1 | `Buchi` | `buchiCons`, `genBuchiCons` |
| §3, Lemmas 16–19, Lemma 2, Thm 4 | `Parity` | `parityCons` (Zielonka path `zs`) |
| §3, Lemmas 20, 21, Thm 5 | `Rabin` | `rabinCons` |
| §2–3 | `Consistency` | `Ω`-consistency of a transition system with a sample, decided by the Section 3 algorithms |
| Lemma 6 | `Lemma6` | correctness of the 3-colouring reduction |
| §4 (`Extend`) | `AccExt`, `SproutExtend`, `SproutPer` | acceptance types closed under adding gadgets; the gadget `Extend`; reduced forms of ultimately periodic words |
| §4, Alg. 3 | `Sprout`, `SproutInv`, `SproutTerm` | main loop, consistency of intermediate systems, termination |
| Prop. 8 | `SproutProp8` | `Sprout` returns a consistent automaton |
| Def. 24, 25 | `ThmCong`, `ThmChar` | congruence automaton, `MR`, `MTR`, characteristic samples |
| Lemma 30 | `ThmUP`, `ThmSample` | ultimately periodic witnesses |
| Lemmas 23, 27, 28 | `ThmHom`, `ThmInv2` | embedding of intermediate systems into the congruence automaton, threshold bound |
| Thm 9 | `ThmMain` | core statement |

## Main Results

| Source Result | Lean Declaration |
| :--- | :--- |
| Theorem 1 (correctness) | `Papers.arxiv_2108_03735.buchiCons_spec`, `Papers.arxiv_2108_03735.genBuchiCons_spec` |
| Lemma 2 | `Papers.arxiv_2108_03735.PartialCond.no_parity_of_union_eq` |
| Theorem 4 (correctness, optimality) | `Papers.arxiv_2108_03735.PartialCond.parityCons_spec` |
| Theorem 5 (correctness) | `Papers.arxiv_2108_03735.rabinCons_spec` |
| Lemma 6 (reduction correctness) | `Papers.arxiv_2108_03735.Lemma6.three_colorable_iff` |
| Proposition 8 (consistency) | `Papers.arxiv_2108_03735.Sprout.sprout_consistent` |
| Lemma 23 | `Papers.arxiv_2108_03735.Sprout.up_eq_of_agree` |
| Lemma 27 | `Papers.arxiv_2108_03735.Sprout.Inv2.step`, `Papers.arxiv_2108_03735.Sprout.inv2_run` |
| Lemma 28 | `Papers.arxiv_2108_03735.Sprout.MR_len_le` |
| Lemma 30 | `Papers.arxiv_2108_03735.Sprout.exists_up_same_inf` |
| Theorem 9 (core statement) | `Papers.arxiv_2108_03735.Sprout.theorem9_core` |
| Non-vacuity of Theorem 9 | `Papers.arxiv_2108_03735.Sprout.isIRCLang_univ` |

## Formalization Notes

**Abstraction level.** Section 3 never looks inside `Q × Σ`, so partial conditions are over an
abstract type of transitions. Infinite words are `ℕ → Σ`, ultimately periodic words are
`u vᵚ`, and transition systems are partial (`δ q a : Option Q`). The states of `Sprout` are
words, as in the paper, and "canonical order" is the length-lexicographic order for a fixed linear
order on the finite alphabet.

**Complexity statements are not formalized.** The paper claims polynomial running time for
`BuchiCons`, `genBuchiCons`, `ParityCons`, `RabinCons` and `Sprout`, NP-completeness of
fixed-size consistency (Lemma 6, Lemma 22, Theorem 7), and polynomial size of characteristic
samples. Only the *correctness* parts are formalized; for Lemma 6 this is the equivalence
"`G` is 3-colourable iff `T_G` is 3-generalized-Büchi consistent with `S_G`". For `Sprout`, the
number of main-loop iterations is bounded (`exists_stop`), but polynomial time is not claimed.
(A prototype cost-monad model of the Section 3 running times was not included, since it is a
bespoke surrogate for a machine model rather than a faithful formalization of complexity.)

**Lemma 6 and self-loops.** The sample `S_G` of the reduction is only a sample (disjoint
`S₊`, `S₋`) if the graph has no self-loops, because `(iijj)ᵚ = iᵚ`. The statement of
`three_colorable_iff` therefore assumes loop-free graphs; graphs with a self-loop are trivially
not 3-colourable.

**`Extend` repaired.** The gadget `T^⟲_{E(q)}` of the appendix returns to `ε` as soon as
`(wa)ᵚ ∈ E(q)`. For `E(q) = {aᵚ, (aab)ᵚ}` the word `(aab)ᵚ` reads `a`, then `a`, is sent back to
`ε`, and gets stuck on `b`; hence it still escapes, contradicting the claim that no word of `S₊`
escapes after `Extend`. We use a deterministic gadget whose states record the set of exit
strings still consistent with the letters read and the position modulo a common period
(`(max period)!`); `extend_spec` proves that no positive word escapes afterwards and that a
separating condition exists. Proposition 8 itself is unchanged.

**`Aut` is any separating condition.** Our `autCond` returns an arbitrary `Ω`-condition that
separates the sample on the final transition system (it exists by Section 3, see
`omegaConsistent_*`), not the specific output of the Section 3 algorithms.

**Theorem 9 is formalized as a core statement.** `theorem9_core` states: if `L` has an
informative right congruence of type `Ω` (`IsIRCLang`: the congruence automaton, with finitely
many classes, recognizes `L` with a condition of type `Ω`), then there is a finite sample `S₀` of
ultimately periodic words, consistent with `L`, such that `Sprout` run on any consistent sample
extending `S₀` returns an automaton whose language is exactly `L`. We do **not** prove that
`S₀` is of polynomial size or that `Sprout` runs in polynomial time. Our `S₀` is simpler than the
paper's: besides the minimal (transition) representatives and separating words of Definition 25 it
contains a witness word for *every* loop of the live part of the congruence automaton. Hence any
condition that separates the sample classifies every loop correctly, and Lemmas 31–34 (which
exploit the structure of each acceptance type to obtain polynomially many words) are not needed;
the price is that `S₀` may be exponentially large. Separating words of Proposition 35 are obtained
by an existence argument (Lemma 30 on a product of two copies of the congruence automaton)
without a length bound. `IsIRCLang` is stated for the congruence automaton directly; we did not
prove it equivalent to the paper's definition ("some `Ω`-automaton with an informative right
congruence recognizes `L`"). `isIRCLang_univ` shows that the hypothesis is satisfiable.
In the proof, Lemma 27's embedding is `HomData`/`Inv2`, and the threshold argument (Lemma 28)
combines Lemma 23 (`up_eq_of_agree`) with `MR_len_le`.

**Languages with empty residuals.** Classes with `u⁻¹L = ∅` are not in `Prf(L)`; their
transitions are never created by `Sprout`, so the final transition system is isomorphic to the
*live* part of the congruence automaton rather than to all of it.

**Acceptance types.** The conditions are transition-based as in the paper. Parity conditions
are `ℕ`-valued priority functions and `ParitySat` requires the minimal priority to exist and be
even; `parityCons` minimizes the number of distinct priorities (`parityAux_spec`).

**Source versions.** All remarks refer to `arXiv:2108.03735v1`.
