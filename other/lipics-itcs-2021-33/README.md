# Query Complexity Lower Bounds for Local List-Decoding and Hard-Core Predicates (Even for Small Rate and Huge Lists)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2021.33`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`leanprover/lean4:v4.36.0`) of Noga Ron-Zewi, Ronen Shaltiel, and Nithin Varma's paper *"Query Complexity Lower Bounds for Local List-Decoding and Hard-Core Predicates (Even for Small Rate and Huge Lists)"* (LIPIcs ITCS 2021).

## Source & Attribution

- **Title**: *Query Complexity Lower Bounds for Local List-Decoding and Hard-Core Predicates (Even for Small Rate and Huge Lists)*
- **Author(s)**: Noga Ron-Zewi, Ronen Shaltiel, Nithin Varma
- **Copyright**: Copyright © Noga Ron-Zewi, Ronen Shaltiel, and Nithin Varma (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2021-33`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2021.33; LIPIcs ITCS 2021
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all formal definitions, technical lemmas, and main lower-bound theorems present in `lipics-itcs-2021-33` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with the exception of Informal Theorem 13 (black-box impossibility for hard-to-invert one-way functions), which is not formalized because `lipics-itcs-2021-33` states it only informally and defers both its formal model and precise statement to the external full version [13]:

- **Tight query lower bound for large $\varepsilon$ (Theorem 5 & Hadamard corollary)**: Every $(\frac{1}{2} - \varepsilon, L, q, \delta)$-local list-decoder for $\mathrm{Enc} : \{0,1\}^k \to \{0,1\}^n$ with $0 < k$, $0 < n$, $L \le 2^{k^{0.9}}$, $\varepsilon \in (k^{-\nu}, \frac{1}{4})$, and $\delta \in (k^{-\nu}, \frac{1}{3})$ must make $q \ge \frac{\log(1/\delta)}{c_1 \varepsilon^2}$ queries (`Papers.lipics_itcs_2021_33.query_lower_bound_large_eps`), applying in particular to the Hadamard code (`Papers.lipics_itcs_2021_33.hadamard_large_eps_query_lower_bound`).
- **Query lower bound for small $\varepsilon$ (Theorem 6)**: Every $(\frac{1}{2} - \varepsilon, L, q, \delta)$-local list-decoder with $0 < n$, $L \le \beta \cdot 2^k$, $0 \le \delta < \frac{1}{3}$, and $\frac{\beta}{\sqrt{n}} \le \varepsilon \le \frac{1}{2}$ must make $q \ge \frac{1}{c_1 \log k \cdot \sqrt{\varepsilon}} - c_2 \log L$ queries (`Papers.lipics_itcs_2021_33.query_lower_bound_small_eps`).
- **Black-box hard-core predicate lower bounds (Theorems 9 & 19)**: Any $q$-query $t$-bit-advice nonuniform black-box proof for hard-core predicates of hard-to-compute functions with parameters $\ell \ge 48$, $\ell' \ge 15$, $2^{-\ell'/3} \le \varepsilon \le \frac{1}{2}$, $t \le 2^{\ell/3}$, and $\rho \ge 2^{-\ell/3}$ satisfies $q \ge c_1 \varepsilon^{-\beta} - c_2 (t + \ell)$ (`Papers.lipics_itcs_2021_33.hardcore_bb_query_lower_bound`) and rules out $\varepsilon = s^{-\omega(1)}$ at $s = 2^{o(\ell)}$ (`Papers.lipics_itcs_2021_33.hardcore_bb_size_impossibility`).
- **Supporting probability, switching, and KL-fixing results**: I.i.d. random restriction switching lemma (`iid_switching_le`), depth-3 and depth-4 coin-problem lower bounds (`coinProblem_or_cnf_le`, `coinProblem_or_and_dnf_le`), KL-divergence coin lower bound (`coinProblem_kl_lower_bound`, Informal Theorem 17), Raz–Holenstein subset marginal agreement (`subset_marginal_agreement_le`), and deterministic greedy KL-fixing (`kl_fixing_partialAssign`).

## Upstream Declarations Used

The formalization reuses `Cslib.*`, `CslibFrontier.*`, and `Mathlib.*` carriers directly:

- **Bitstrings, Hamming distance, codes, and BSC noise**: `Cslib.BitString`, `Cslib.BitString.hammingDist`, `Cslib.BitString.weight`, `Cslib.BitString.hadamardCode`, `Cslib.BitString.isListDecodable`, `Cslib.BitString.bscNoise`, `Cslib.BitString.bscNoise_toOuterMeasure_lt_weight_toReal_le`.
- **Decision trees and DNF switching**: `Cslib.DecisionTree`, `Cslib.DecisionTree.complexity`, `CslibFrontier.Foundations.Data.BitString.PartialAssignment`, `CslibFrontier.Computability.DecisionTree.Restrict`, `CslibFrontier.Computability.DecisionTree.Switching`.
- **Information theory and conditioning**: `CslibFrontier.Probability.BinaryKL`, `CslibFrontier.Probability.Divergence`, `CslibFrontier.Probability.ProductConditioning`, `CslibFrontier.Probability.Chernoff`.

## Module & Declaration Map

| Paper Reference | Formalized Declaration | Module |
| :--- | :--- | :--- |
| Definition 1 | `listOf`, `IsListDecodableCode` | `Defs.lean` |
| Definition 2 | `LocallyComputes` | `Defs.lean` |
| Definition 3 | `LocalListDecoder`, `IsLocalListDecoder` | `Defs.lean` |
| Definitions 15–16 | `bscNoisePMF`, `rnsyPMF` | `Defs.lean` |
| Definition 18 | `NonuniformBBProof`, `IsNonuniformBBProof` | `Defs.lean` |
| Non-vacuity witnesses | `exists_nondegenerate_localListDecoder`, `exists_nondegenerate_nonuniformBBProof` | `Defs.lean` |
| I.i.d. switching & pruning | `iidRestrictPMF`, `iid_switching_le`, `bsc_distinguish_decisionTree_le` | `IIDSwitching.lean` |
| Constant-depth coin bounds | `coinProblem_or_cnf_le`, `coinProblem_or_and_dnf_le` | `IIDCoinBounds.lean` |
| Theorem 6 | `query_lower_bound_small_eps` | `SmallEps.lean` |
| Theorem 19 & Theorem 9 | `hardcore_bb_query_lower_bound`, `hardcore_bb_size_impossibility` | `HardCoreBB.lean` |
| Informal Theorem 17 & KL-fixing | `coinProblem_kl_lower_bound`, `subset_marginal_agreement_le`, `kl_fixing_partialAssign` | `CoinKL.lean` |
| Large-`ε` coupling & trench warfare | `prob_evalWithNoiseTape_eq_assignCondProb`, `prob_evalWithNoiseTape_half_eq_evalPartialWord`, `trench_warfare_aux` | `LargeEpsHelpers.lean` |
| Theorem 5 & Hadamard corollary | `query_lower_bound_large_eps`, `hadamard_large_eps_query_lower_bound` | `LargeEps.lean` |

## Formalization Notes

- **Positive message/codeword length guards (`0 < k`, `0 < n`)**: In the informal statements of Theorem 5 and its Hadamard corollary, positive lengths $k, n \ge 1$ are standing conventions. In Lean/Mathlib, `(0 : ℝ) ^ (-ν) = 0` (`Real.zero_rpow`), so at $k = 0$ and $L = 1 \le 2^{0^{0.9}}$ every pair $\varepsilon \in (0, 1/4)$, $\delta \in (0, 1/3)$ satisfies the numerical hypotheses while `LocallyComputes` on `Fin 0` holds vacuously for a $0$-query decoder; this boundary case is witnessed by `Papers.lipics_itcs_2021_33.query_lower_bound_large_eps_zero_length_counterexample`. Accordingly, `query_lower_bound_large_eps` and `hadamard_large_eps_query_lower_bound` include explicit `_hk : 0 < k` (and `_hn : 0 < n`) hypotheses, and `query_lower_bound_small_eps` includes `_hn : 0 < n`.
- **Parameter thresholds and domain guards in Theorem 19**: Theorem 19 (`hardcore_bb_query_lower_bound`) assumes explicit thresholds $\ell \ge 48$ and $\ell' \ge 15$ to make the "sufficiently large $\ell, \ell'$" premise concrete, includes the implicit probability domain guard $\varepsilon \le 1/2$ (ensuring $1/2 + \varepsilon \le 1$), and states $c_1 \varepsilon^{-\beta} - c_2 (t + \ell) \le q$ without an explicit upper bound $\rho \le 1$ (under the hypothesis $2^{-(\ell/3)} \le \rho$, since any valid `NonuniformBBProof` forces $\rho \le 1$).
