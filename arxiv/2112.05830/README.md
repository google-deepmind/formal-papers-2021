# Collecting Coupons is Faster with Friends (`arXiv:2112.05830v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Dan Alistarh, Peter Davies
- **Source**: `arXiv:2112.05830v1` (`cs.DC`, `math.PR`), [https://arxiv.org/abs/2112.05830](https://arxiv.org/abs/2112.05830)
- **Scope**: Formalization of all definitions, lemmas, theorems, and corollaries in Sections 1–4 of the paper under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with the open conjecture at the end of Section 4 stated as an explicit `Prop` definition.

## Mathematical Overview

In the distributed coupon collector problem, $m$ collectors sample coupons independently and uniformly at random from a universe of $n$ coupon types over $r_c$ synchronous collection rounds, and then interact in $r_e$ pairwise exchange rounds where in each round a uniformly random ordered pair of distinct collectors meets and transfers coupons according to a deterministic protocol.

The paper establishes tight trade-offs between collection rounds $r_c$ and pairwise exchange rounds $r_e$ for all $m$ collectors to obtain a full set of $n$ coupons:

1. **Classical single-collector baseline (`st:lb`)**: For a single collector ($m = 1$), $r_c = n \ln n + \omega(n)$ samples suffice with probability $1 - o(1)$, while $r_c = n \ln n - \omega(n)$ samples succeed with probability $o(1)$.
2. **Extreme exchange regimes (Sections 2 & 3)**:
   - With zero exchanges ($r_e = 0$, Section 2), $r_c = O(n \log(mn))$ collection rounds (specifically $r_c \ge 2 n \ln(mn)$) suffice to succeed with probability at least $1 - \frac{1}{mn}$, while for $n \ge 2$, $r_c = \Omega(n \log(mn))$ rounds are necessary to succeed with any positive constant probability $\varepsilon > 0$.
   - With unlimited exchanges ($r_e = \infty$, Section 3), $r_c = O(n + \frac{n \log n}{m})$ collection rounds (specifically $r_c \ge 16(n + \frac{n \ln n}{m})$) suffice to succeed with probability at least $1 - \frac{1}{n}$, while $r_c = \Omega(n + \frac{n \log n}{m})$ rounds are necessary to succeed with any positive constant probability $\varepsilon > 0$.
3. **Main upper bound (`thm:mainub`, Section 4)**: With $r_c \ge 36 (n + \frac{n \ln n}{m})$ collection rounds and $r_e \ge 6 m \ln(mn)$ exchange rounds ($m \ge 2$, and $r_e = 0$ for $m = 1$), a deterministic greedy exchange protocol completes all $m$ collections with probability at least $1 - \frac{1}{mn}$.
4. **Main lower bounds (`lem:mainlb1`, `lem:mainlb2`, `thm:mainlb`, Section 4)**:
   - If $r_c \le \frac{1}{4} n \ln n$, then $r_e = \Omega(m \log n)$ exchange rounds are necessary to succeed with probability at least $1 - \frac{1}{n}$.
   - If $r_c = n \ln n - \omega(n)$, then $r_e = \Omega(m \log m)$ exchange rounds are necessary to succeed with any positive constant probability $\varepsilon > 0$.
   - Combining both bounds, if $r_c \le \frac{1}{4} n \ln n$, then $r_e = \Omega(m \log(mn))$ exchange rounds are necessary to succeed with probability at least $1 - \frac{1}{n}$.
5. **Open conjecture (Section 4)**: Whether $r_e = \Omega(m \log(mn))$ remains necessary for sufficiently large $m$ and $n$ ($m \ge \ln n$) when $r_c = O(n + \frac{n \ln n}{m})$ and only a positive constant success probability is required (`OptimalCollectionExchangeLowerBoundConjecture`).

## Module Map

| Paper Reference | Formalization Module | Main Declarations |
|---|---|---|
| Shared coupon-collector foundations (`st:lb`) | `PaperLib/Probability/Combinatorics/CouponCollector.lean` | `ProbabilityTheory.couponSampleMeasure`, `ProbabilityTheory.tendsto_couponSampleMeasure_real_surjective`, `ProbabilityTheory.tendsto_couponSampleMeasure_real_not_surjective`, `ProbabilityTheory.exists_couponSampleMeasure_real_surjective_lt` |
| Section 1.1 & Section 3 (Model & Protocols) | `Papers/arxiv_2112_05830/Model.lean` | `CollectionOutcome`, `collectionMeasure`, `initialCount`, `HasFullCollection`, `AllFullCollections`, `DistinctCollectorPair`, `ValidPairExchange`, `ExchangeProtocol`, `execPrefix`, `protocolMeasure`, `runProtocol`, `completable_via_exchanges_iff` |
| Sections 1.2, 2 & 3 (`lem:Chernoff`, `st:lb`, no-exchange & unlimited-exchange bounds) | `Papers/arxiv_2112_05830/ExtremeRegimes.lean` | `chernoff_lower_tail_bernoulli`, `motwani_raghavan_coupon_limit`, `no_exchange_upper_bound`, `no_exchange_lower_bound`, `unlimited_exchange_upper_bound`, `unlimited_exchange_lower_bound` |
| Section 4 (`thm:mainub`) | `Papers/arxiv_2112_05830/MainUpperBound.lean` | `SuccessfulCollectionPhase`, `successful_collection_phase_prob`, `greedyStep`, `greedyExchangeProtocol`, `greedy_protocol_invariant`, `greedy_protocol_exchanging_phase_prob`, `main_upper_bound` |
| Section 4 (`lem:mainlb1`) | `Papers/arxiv_2112_05830/MainLowerBoundLogN.lean` | `exchangeMeasure_real_not_involved_single`, `main_lower_bound_log_n` |
| Section 4 (`lem:mainlb2`, `thm:mainlb`, Conjecture) | `Papers/arxiv_2112_05830/MainLowerBound.lean` | `main_lower_bound_log_m`, `main_lower_bound`, `OptimalCollectionExchangeLowerBoundConjecture` |

## Conditional Hypotheses

- `Papers.arxiv_2112_05830.OptimalCollectionExchangeLowerBoundConjecture` (Section 4, Conjecture 11): formalized as a standalone explicit `Prop` definition. None of the proved theorems in this package depend on it; all proved results hold unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Large-$m$ threshold in Conjecture 11 (`OptimalCollectionExchangeLowerBoundConjecture`)**: In Section 4 of `PopCoupon.tex`, the informal conjecture states that if $r_c = O(n + \frac{n \ln n}{m})$, then $r_e = \Omega(m \log(mn))$ exchanges are required for any constant success probability $\varepsilon > 0$, justified on line 305 by noting that *"most collectors will have $\Theta(n)$ coupons missing after the collection phase."* When $m$ is small—either $m = 1$ (where `no_exchange_upper_bound` succeeds at $r_e = 0$ for $C_c \ge 2$), or fixed $m$ / $m = o(\ln n / \ln \ln n)$ with $C_c \ge 12$ (where $\mu = \Omega((\ln n)/m)$ ensures only a small fraction of collectors have $< 2$ copies of any coupon and $r_e = O(m^2 \ln m) = o(m \ln(mn))$ suffices for every pair to interact at least once with probability $1 - o(1)$)—collectors miss $o(n)$ coupons and the unguarded quantifier fails. `OptimalCollectionExchangeLowerBoundConjecture` therefore explicitly restricts to `M₀ ≤ m` (`2 ≤ M₀`, ensuring `protocolMeasure` is non-degenerate), `N₀ ≤ n` (`2 ≤ N₀`), and `Real.log n ≤ (m : ℝ)` (where $r_c = O(n)$ and collectors genuinely miss $\Theta(n)$ coupons).
- **Degenerate `m = 1, r_e > 0` measure edge case**: `DistinctCollectorPair 1` is empty, so `protocolMeasure m n r_c r_e` is a probability measure whenever $n \ge 1$ and either $r_e = 0$ or $m \ge 2$, while collapsing to the zero measure when $m = 1$ and $r_e > 0$. All upper bounds (`main_upper_bound`) select $r_e = 0$ when $m = 1$, and all lower bounds treat the genuine pairwise-exchange domain $m \ge 2$ (with `main_lower_bound_log_m` forcing $r_e = 0$ for $m = 1$ and `main_lower_bound_log_n` proving the $m = 1, r_e = 0$ case directly).

## Source & Attribution

- **Original Work**: Dan Alistarh, Peter Davies, *"Collecting Coupons is Faster with Friends"*, `arXiv:2112.05830` (v1), [https://arxiv.org/abs/2112.05830](https://arxiv.org/abs/2112.05830), copyright © 2021 the author(s).
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications & Disclaimer**: This repository contains an AI-generated Lean 4 formalization translating and formalizing the mathematical definitions, theorem statements, and proofs of the source paper. It is provided without warranties of any kind, and no endorsement by the original authors is implied.
