# Games for Succinctness of Regular Expressions (`arXiv:2109.08324v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Lean Namespace:** `Papers.arxiv_2109_08324`
- **Axioms:** Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Formalization Notes

1. **Section 3, Definition of $\mathrm{GRES}$ (`arXiv:2109.08324v1`, `regame.tex` lines 178, 183–186, and Theorem 3.1 lines 193–199):**
   - *Discrepancy:* Positions of $\mathrm{GRES}(k_0, s_0, \mathcal{A}_0, \mathcal{B}_0)$ are required to satisfy the invariant $k \ge s$ on every position (`regame.tex` line 178), and the $\neg$-move from $(k, s, \mathcal{A}, \mathcal{B})$ transitions to $(k - 1, s, \mathcal{B}, \mathcal{A})$ (`regame.tex` line 186). When $k = s \ge 1$, a $\neg$-move produces $(k - 1, s, \mathcal{B}, \mathcal{A})$ with $k - 1 < s$, which violates $k \ge s$. Even though a generalized regular expression of size $k$ has strictly fewer than $k$ stars, bounding the star budget $s$ in Theorem 3.1 at $k_0 = s_0 = 2$ allows separating expressions such as $R = \neg \epsilon$ (which has $\mathrm{size}(R) = 2 \le 2$ and $0 \le 2$ stars) that cannot execute a $\neg$-move if $k \ge s$ is enforced at every step.
   - *Counterexample:* In `Papers/arxiv_2109_08324/GRES.lean`, `GRES.LiteralBoundedSamsonWins` models the literal game with $s \le k$ enforced on every position, and `GRES.literalBounded_counterexample` proves that $R = \neg \epsilon$ separates $\mathcal{A} = \{[0], [1]\}$ from $\mathcal{B} = \{[]\}$ over $\Sigma = \{0, 1\}$ with $\mathrm{size}(R) = 2 \le 2$ and $0 \le 2$ stars, while Samson has no winning strategy in `GRES.LiteralBoundedSamsonWins 2 2 A B`.
   - *Adjusted formulation:* Omitting the redundant $s \le k$ restriction on intermediate positions (retaining $k_1 + k_2 + 1 = k$ and $s_1 + s_2 = s$ for binary moves, $(k - 1, s - 1)$ for $*$-moves, and $(k - 1, s)$ for $\neg$-moves) restores the exact equivalence in Theorem 3.1 (`GRES.samsonWins_iff_exists_gre`).

2. **Section 3, Definition of $\mathrm{RESFS}$ (`arXiv:2109.08324v1`, `regame.tex` line 241, and Theorem 3.3 lines 243–249):**
   - *Discrepancy:* The $\neg$-move transition of $\mathrm{RESFS}(k, s, \mathcal{A}, \mathcal{B})$ is written as $(k, 0, \mathcal{B}, \mathcal{A})$ rather than $(k - 1, 0, \mathcal{B}, \mathcal{A})$ (`regame.tex` line 241). Without decrementing the size budget $k$ on a $\neg$-move, the $\neg$ operator contributes $0$ rather than $1$ to $\mathrm{size}(R)$, so Samson can win at $k = 1$ with an expression $\neg R_1$ of actual size $2$.
   - *Counterexample:* In `Papers/arxiv_2109_08324/RESAndRESFS.lean`, `RESFS.LiteralUnchangedNegSamsonWins` models the literal $(k, s, \mathcal{A}, \mathcal{B}) \mapsto (k, 0, \mathcal{B}, \mathcal{A})$ transition, and `RESFS.literalUnchangedNeg_counterexample` proves that Samson wins at $k = 1, s = 0$ for $\mathcal{A} = \{[0], [1]\}$ and $\mathcal{B} = \{[]\}$ over $\Sigma = \{0, 1\}$, whereas every generalized regular expression separating $\mathcal{A}$ from $\mathcal{B}$ has size at least $2$.
   - *Adjusted formulation:* Transitioning from $(k, s, \mathcal{A}, \mathcal{B})$ to $(k - 1, 0, \mathcal{B}, \mathcal{A})$ on a $\neg$-move restores the exact equivalence in Theorem 3.3 (`RESFS.samsonWins_iff_exists_reOverStarFree`).

## Source & Attribution

- **Title:** *Games for Succinctness of Regular Expressions*
- **Author:** Miikka Vilander
- **Copyright:** Copyright © 2021 Miikka Vilander (retained under CC BY 4.0)
- **Source:** <https://arxiv.org/abs/2109.08324> (`arXiv:2109.08324v1`, submitted 2021-09-16; also published in *Electronic Proceedings in Theoretical Computer Science* (EPTCS) 346, 2021, pp. 258–272, DOI `10.4204/EPTCS.346.17`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties:** As provided in Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>), the source material is offered as-is and as-available, without representations or warranties of any kind.
- **Modifications / Adaptation Notice:** The Lean 4 modules in `Papers/arxiv_2109_08324/*.lean`, together with `README.md`, are an AI-generated Lean 4 formalization adapted from `arXiv:2109.08324v1` (with mathematical statements and proofs translated into Lean 4 and two minor Section 3 game-transition discrepancies documented in `## Formalization Notes`). No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, and theorems in Sections 2–5 of `arXiv:2109.08324v1` completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or `sorry`:

1. **Section 2 (Preliminaries):** Regular expression size (`reSize`), star count (`reStarCount`), generalized regular expressions (`GeneralizedRegularExpression`), star-free (`IsStarFree`) and regular-expressions-over-star-free (`IsReOverStarFree`) fragments, language separation (`LanguageSeparates`), the tower function (`tower`), and $n$-splits (`splitsN`).
2. **Section 3 (Size Games & Equivalence):** The generalized regular expression size game $\mathrm{GRES}$ (`GRES.SamsonWins`, `GRES.DelilahWins`), the regular expression size game $\mathrm{RES}$ (`RES.SamsonWins`, `RES.DelilahWins`), and the regular-expression-over-star-free size game $\mathrm{RESFS}$ (`RESFS.SamsonWins`, `RESFS.DelilahWins`), together with the characterization theorems (**Theorems 3.1, 3.2, and 3.3**), the common-word winning condition (**Lemma 3.4**), and the chain-difference invariance lemma (**Lemma 3.5**).
3. **Section 4 (Non-Elementary Succinctness Gap):** The logarithmic size lower bound for finite languages (**Proposition 4.1**), the hereditarily finite set hierarchy $V_n$ and prime-balanced parenthesis encodings $\mathrm{enc}(X)$, the first-order sentences $\varphi_n$ of size $O(c^n)$ in $\mathrm{FO}(<, P)$, and the non-elementary succinctness gap between $\mathrm{FO}(<, P)$ and regular expressions (**Theorem 4.2**).
4. **Section 5 (Star-Height Hierarchy for RE over Star-Free):** Alternating chain characterization of complementation on $L_n = \bigcup_{i=1}^n (a_1 \cup \dots \cup a_i^2 \cup \dots \cup a_n)^*$, the Delilah winning strategy invariant across all game moves, and the strict star-height hierarchy for regular expressions over star-free (**Theorem 5.1**).

Two minor edge-case slips in the Section 3 game parameter transitions of `arXiv:2109.08324v1` are documented with formalized counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Source Section | Lean Module | Main Declarations |
| --- | --- | --- |
| §2 Preliminaries | `Papers/arxiv_2109_08324/Preliminaries.lean` | `reSize`, `GeneralizedRegularExpression`, `IsStarFree`, `IsReOverStarFree`, `LanguageSeparates`, `tower`, `splitsN` |
| §3 GRES Game | `Papers/arxiv_2109_08324/GRES.lean` | `GRES.samsonWins_iff_exists_gre` (Thm 3.1), `GRES.delilahWins_of_mem_inter` (Lem 3.4), `GRES.literalBounded_counterexample` |
| §3 RES & RESFS Games | `Papers/arxiv_2109_08324/RESAndRESFS.lean` | `RES.samsonWins_iff_exists_re` (Thm 3.2), `RESFS.samsonWins_iff_exists_reOverStarFree` (Thm 3.3), `RESFS.literalUnchangedNeg_counterexample` |
| §3 Chain Equivalence | `Papers/arxiv_2109_08324/ChainEquiv.lean` | `ChainEquiv`, `ChainDiff`, `GRES.delilahWins_of_chainDiff` (Lem 3.5), `RESFS.delilahWins_of_chainDiff` (Lem 3.5) |
| §4 Finite Language Bound | `Papers/arxiv_2109_08324/FiniteLanguageBound.lean` | `ncard_lt_two_pow_reSize`, `logb_two_ncard_le_reSize` (Prop 4.1) |
| §4 Cumulative Hierarchy | `Papers/arxiv_2109_08324/CumulativeHierarchy.lean` | `CumulativeSet`, `CumulativeSet.enc`, `CumulativeSet.lang`, `CumulativeSet.tower_le_ncard_lang` |
| §4 First-Order Sentences | `Papers/arxiv_2109_08324/WordFO.lean` | `WordModel`, `WordFO.phi`, `WordFO.exists_exp_bound_phi` |
| §4 Formula Evaluation | `Papers/arxiv_2109_08324/WordFOEval.lean` | `subword`, `primeBalanced_subword_dichotomy`, `WordFO.realize_phi_iff` |
| §4 Succinctness Gap | `Papers/arxiv_2109_08324/SuccinctnessGap.lean` | `WordFO.sentenceLang_phi`, `WordFO.fo_nonElementarily_more_succinct_than_re` (Thm 4.2) |
| §5 Star-Height Chains | `Papers/arxiv_2109_08324/StarHierarchyChains.lean` | `StarHierarchy.HasAllEvenChains`, `StarHierarchy.not_hasAllEvenChains_iff_hasOddChain`, `StarHierarchy.witnessLang` |
| §5 Star-Height Move Step | `Papers/arxiv_2109_08324/StarHierarchyMove.lean` | `StarHierarchy.exists_negMove_partner`, `StarHierarchy.starMove_word_in_compl_lang` |
| §5 Star-Height Hierarchy | `Papers/arxiv_2109_08324/StarHierarchy.lean` | `StarHierarchy.le_starCount_of_reOverStarFree` (Thm 5.1), `StarHierarchy.starCount_hierarchy` |
