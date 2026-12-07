# Frequency Estimation in the Shuffle Model with (Almost) a Single Message (`arXiv:2111.06833`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Qiyao Luo, Yilei Wang, and Ke Yi, *Frequency Estimation in the Shuffle Model with (Almost) a Single Message* (`arXiv:2111.06833v1`). All definitions, protocols (Algorithms 1–5), theorems (Theorems 2.1, 2.4, and 2.8), lemmas (Lemmas 2.2, 2.3, 2.5, 2.6, and 2.7), asymptotic corollaries (Corollaries 2.4.1 and 2.8.1), robust `(ε, δ, γ)` shuffle-DP guarantees, and non-degenerate joint-hypothesis non-vacuity witnesses are formally proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2111_06833`, with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *Frequency Estimation in the Shuffle Model with (Almost) a Single Message*
- **Author(s)**: Qiyao Luo, Yilei Wang, Ke Yi
- **Copyright**: Copyright © 2021 Qiyao Luo, Yilei Wang, Ke Yi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.06833v1 (`arXiv:2111.06833v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2111_06833/Defs.lean`: Frequency counting (`trueFreq`), `(α, β)`-accuracy (`IsAccurate`), shuffle-model multiset composition (`shuffleMechanism`), Bernoulli-uniform message draws (`optionalUniformPMF`), and reusable privacy-loss tail and two-sided Chernoff lemmas built on `Cslib.Privacy.DifferentiallyPrivate`, `Cslib.Privacy.HammingAdjacent`, `Cslib.Probability.PMF.pi`, and `CslibFrontier.Probability.Chernoff`.
- `Papers/arxiv_2111_06833/UniversalHash.lean`: Pairwise-independent Carter–Wegman hash family `h_{u,v}(x) = ((u x + v) mod q) mod b` (`HashKey`, `hashEval`), exact collision probability `p_col = (q - (q mod b)) (q + (q mod b) - b) / (q (q - 1) b) < 1 / b` (`pCol`, `hashEval_collision_prob`, `pCol_lt_inv_b`), Bertrand's postulate prime existence in `[B, 2 B)` (`exists_prime_in_range`), and explicit preimage enumeration `X(u, v, w)` (`preimageSet`, `preimageSet_eq_formula`, `card_preimageSet_le_ceil`, `expected_card_preimageSet_real`).
- `Papers/arxiv_2111_06833/BallsIntoBins.lean`: Balls-into-bins mechanism `M^BIB` (Algorithm 1, `bibMechanism`), exact probability-ratio identity (`bibMechanism_ratio_identity`), and Theorem 2.1 (`bibMechanism_differentiallyPrivate`).
- `Papers/arxiv_2111_06833/SmallDomain.lean`: Small-domain protocol `P^FE0 = (R^FE0, S, A^FE0)` (Algorithms 2–3), privacy Lemma 2.2 (`fe0_differentiallyPrivate`), unbiasedness (`fe0_unbiased`), accuracy Lemma 2.3 (`fe0_accurate`), efficiency bounds (`fe0_expectedMessages`, `fe0_expectedQueryTime`), Theorem 2.4 (`fe0_main_theorem`), and Corollary 2.4.1 (`fe0_corollary`).
- `Papers/arxiv_2111_06833/LargeDomain.lean`: Large-domain protocol `P^FE1 = (R^FE1, S, A^FE1)` (Algorithms 4–5), general honest-subset privacy reduction (`fe1_honestSubset_differentiallyPrivate`), privacy Lemma 2.5 (`fe1_differentiallyPrivate`), unbiasedness (`fe1_unbiased`), accuracy Lemma 2.6 (`fe1_accurate`), efficiency Lemma 2.7 (`fe1_expectedMessages`, `fe1_messageBits`, `fe1_expectedSingleQueryTime`, `fe1_expectedAllQueryTime_exact`, `fe1_expectedAllQueryTime_le_ceil`), and the Lemma 2.7(3) counterexample theorems (`preimageSet_literal_bound_counterexample`, `fe1_literal_allQueryTime_counterexample`).
- `Papers/arxiv_2111_06833/MainResults.lean`: Main Theorem 2.8 (`fe1_main_theorem`), Corollary 2.8.1 (`fe1_corollary`), robust `(ε, δ, γ)` shuffle-DP (`fe1_robust_differentiallyPrivate`), and non-degenerate joint-hypothesis non-vacuity witnesses (`bib_nonvacuity_witness`, `fe0_nonvacuity_witness`, `fe1_nonvacuity_witness`).

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2111_06833.*`) | Notes |
| :--- | :--- | :--- |
| `(α, β)`-accuracy (`main.tex:113-117`) | `IsAccurate`, `trueFreq` | Maximum error over all `x ∈ [B]` |
| Shuffle model `P = (R, S, A)` (`main.tex:127-130`) | `shuffleMechanism` | Multiset sum of independent user messages |
| Algorithm 1 (`algo:bib`, `main.tex:155-174`) | `bibMechanism`, `bibNoisePMF`, `BibAdjacent` | Balls-into-bins mechanism `M^BIB` |
| Theorem 2.1 (`thm:bibdp`, `main.tex:176-179`) | `bibMechanism_differentiallyPrivate`, `bibMechanism_differentiallyPrivate_all` | `(ε, δ)`-DP for `M^BIB` |
| Algorithm 2 (`algo:lr-fe0`, `main.tex:233-246`) | `localRandomizerFE0`, `shuffleFE0`, `fe0Rho` | Small-domain local randomizer `R^FE0` |
| Algorithm 3 (`algo:a-fe0`, `main.tex:249-257`) | `analyzerFE0`, `protocolFE0` | Small-domain analyzer `A^FE0` |
| Lemma 2.2 (`lem:prife0`, `main.tex:259-262`) | `fe0_differentiallyPrivate` | `(ε, δ)`-DP of `P^FE0` |
| Lemma 2.3 (`lem:accfe0`, `main.tex:293-296`) | `fe0_accurate`, `fe0_unbiased` | Unbiasedness and `(α, β)`-accuracy of `P^FE0` |
| Theorem 2.4 (`the:fe0`, `main.tex:332-335`) | `fe0_main_theorem`, `fe0_expectedMessages`, `fe0_expectedQueryTime` | Privacy, message count, time, and constant-`β` error |
| Corollary 2.4.1 (`main.tex:337-340`) | `fe0_corollary` | `1 + o(1)` messages when `B = o(ε² n / ln(2 / δ))` |
| Hash family & `p_col` (`main.tex:345-346`) | `hashEval`, `pCol`, `hashEval_collision_prob`, `pCol_lt_inv_b`, `exists_prime_in_range` | Pairwise independence and Bertrand's postulate |
| Algorithm 4 (`algo:lr-fe1`, `main.tex:353-371`) | `localRandomizerFE1`, `shuffleFE1`, `fe1Rho` | Large-domain local randomizer `R^FE1` |
| Algorithm 5 (`algo:a-fe1`, `main.tex:376-385`) | `analyzerFE1`, `protocolFE1` | Large-domain analyzer `A^FE1` |
| Lemma 2.5 (`lem:prife1`, `main.tex:387-390`) | `fe1_differentiallyPrivate`, `fe1_honestSubset_differentiallyPrivate` | `(ε, δ)`-DP of `P^FE1` via `M^BIB` |
| Lemma 2.6 (`lem:accfe1`, `main.tex:396-399`) | `fe1_accurate`, `fe1_unbiased` | Unbiasedness and `(α, β)`-accuracy of `P^FE1` |
| Lemma 2.7 (`lem:efffe1`, `main.tex:431-439`) | `fe1_expectedMessages`, `fe1_messageBits`, `fe1_expectedSingleQueryTime`, `fe1_expectedAllQueryTime_exact`, `fe1_expectedAllQueryTime_le_ceil` | Item (3) sharply repaired (see Formalization Notes) |
| Theorem 2.8 (`the:fe1`, `main.tex:449-451`) | `fe1_main_theorem` | Full privacy, communication, time, and accuracy guarantee |
| Corollary 2.8.1 (`main.tex:453-456`) | `fe1_corollary` | `1 + o(1)` messages and `Õ(1)` error for large `B` |
| Robust shuffle-DP (`main.tex:488`) | `fe1_robust_differentiallyPrivate`, `HonestAdjacent`, `fe1RhoRobust` | `(ε, δ, γ)`-robustness against `(1 - γ) n` colluding users |
| Non-vacuity witnesses | `bib_nonvacuity_witness`, `fe0_nonvacuity_witness`, `fe1_nonvacuity_witness` | Non-degenerate parameter & dataset witnesses |

## Formalization Notes

- **Preimage cardinality and all-elements query work in Lemma 2.7(3) (`lem:efffe1`, `main.tex:437, 445`, `arXiv:2111.06833v1`):**
  In the proof of Lemma 2.7 (`main.tex:445`), the preimage set `X(u, v, w) = {x ∈ [B] | ((u x + v) mod q) mod b = w}` is enumerated over `z ∈ {0, ..., ⌊(q - 1 - w) / b⌋}`, and its size is bounded by `q / b`, leading to the stated all-elements query work bound `(q / b) · (n + b · 32 ln(2 / δ) / ε²)` (`main.tex:437`). Because `{0, ..., ⌊(q - 1 - w) / b⌋}` has `1 + ⌊(q - 1 - w) / b⌋ ≤ ⌈q / b⌉ = (q + b - 1) / b` elements, this bound misses a ceiling when `b` does not divide `q` (which always occurs for prime `q > b ≥ 2`).
  - **Counterexamples (under standard Lean axioms):**
    - `Papers.arxiv_2111_06833.preimageSet_literal_bound_counterexample` shows that for `B = q = 7` (prime, `q ∈ [B, 2 B)`), `b = 3` (`2 ≤ b ≤ B / 2`), and `(u, v, w) = (1, 0, 0)`, the preimage set has cardinality `|X(1, 0, 0)| = 3 > 7 / 3 = q / b`.
    - `Papers.arxiv_2111_06833.fe1_literal_allQueryTime_counterexample` shows that at `B = q = 7`, `b = 3`, for every `n ≥ 1`, `0 < ε ≤ 3`, `0 < δ < 1`, and every dataset `D : Fin n → Fin 7`, the exact expected preimage work `E[∑_{m ∈ T} |X(m)|]` strictly exceeds `(q / b) · (n + b · 32 ln(2 / δ) / ε²)` by `(2 / 21) n`.
  - **Exact formula and sharp ceiling repair:**
    We formalize both the exact expected preimage work `Papers.arxiv_2111_06833.fe1_expectedAllQueryTime_exact` (`n (1 + (B - 1) p_col) + B · 32 ln(2 / δ) / ε²`) and the tight ceiling upper bound `Papers.arxiv_2111_06833.fe1_expectedAllQueryTime_le_ceil` (`⌈q / b⌉ · (n + b · 32 ln(2 / δ) / ε²)`). Downstream Theorem 2.8 (`Papers.arxiv_2111_06833.fe1_main_theorem`) and Corollary 2.8.1 (`Papers.arxiv_2111_06833.fe1_corollary`) hold unaffected, since `q < 2 B` and `b ≤ B / 2` imply `⌈q / b⌉ ≤ (5 / 2) (B / b)`.

- **Proof-level remarks:**
  - In the proof of Theorem 2.1 (`main.tex:221`), the final high-probability combination is written as `(1 - δ/2)² > 1 - δ` for two events depending on the same balls-into-bins draw (`X₁` and `X₂`, which are dependent rather than independent: `Cov(X₁, X₂)` has the sign of `m |S ∩ S'| - s²`, so they are negatively correlated when `|S ∩ S'| < s² / m` and positively correlated when `|S ∩ S'| > s² / m`, where the product bound fails). The union bound `Pr[Bad₁ ∪ Bad₂] ≤ Pr[Bad₁] + Pr[Bad₂] < δ/2 + δ/2 = δ` proves the exact same statement of Theorem 2.1 unconditionally (`bibMechanism_differentiallyPrivate`).
  - In the proof of Lemma 2.6 (`main.tex:406-408`), Algorithm 4 emits `n ⌊ρ⌋` fixed uniform blanket messages plus `n` Bernoulli(`ρ - ⌊ρ⌋`) uniform blanket messages, so the blanket contribution to any element's match count is distributed as `Bin(n ⌊ρ⌋, 1/b) + Bin(n, (ρ - ⌊ρ⌋)/b)` rather than `Bin(n, ρ/b)`. Because this is still a sum of independent `[0, 1]`-bounded Bernoulli random variables with the exact same mean `n ρ / b = 32 ln(2 / δ) / ε²`, the multiplicative Chernoff bound gives Lemma 2.6 verbatim for all `ρ ≥ 0` (`fe1_accurate`).
  - The commented-out heavy-hitters sketch (`\begin{comment}...\end{comment}` at `main.tex:138-147`) is not part of the compiled paper and is omitted accordingly.
