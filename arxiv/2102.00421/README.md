# Larger Corner-Free Sets from Better NOF Exactly-$N$ Protocols (`arXiv:2102.00421v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nati Linial and Adi Shraibman, *"Larger Corner-Free Sets from Better NOF Exactly-$N$ Protocols"* (`arXiv:2102.00421v2`, *Discrete Analysis* 2021:19, DOI `10.19086/da.28933`). All definitions, theorems, and proofs are verified completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` and no custom axioms.

## Formalization Notes

The notes below record statement-level discrepancies identified while formalizing Nati Linial and Adi Shraibman, *"Larger Corner-Free Sets from Better NOF Exactly-$N$ Protocols"* (`shraibman2021.tex`, `arXiv:2102.00421v2`, *Discrete Analysis* 2021:19). Only compiled text up to `\end{document}` is considered (draft blocks inside `\begin{comment}...\end{comment}` on lines 283–293 and 500–570 are excluded). Every discrepancy below is witnessed by a Lean 4 counterexample theorem and accompanied by the sharp amended formulation proved in `Papers.arxiv_2102_00421`.

---

### 1. Claim 1.2(2) (`shraibman2021.tex` lines 246–251): Message fibers of `Exactly_N` on $x + y \ge N$

- **Paper statement**: For any one-round NOF protocol for $\mathrm{Exactly}_N$ on $[N]^3$ and any message $T = \mathbb{T}(x, y)$ sent by $P_z$, the full fiber $S(T) = \{(x, y) \in [N]^2 : \mathbb{T}(x, y) = T\}$ is asserted to be corner-free.
- **Note**: Because $[N] = \{1, \dots, N\}$, every $z \in [N]$ satisfies $z \ge 1$, so whenever $x + y \ge N$ we have $x + y + z > N$ unconditionally. Hence $\mathrm{Exactly}_N$ evaluates to $0$ throughout $\{x + y \ge N\} \times [N]$, allowing $P_z$ (even in an *optimal* one-round protocol) to send a single constant message $T_0$ on $\{N - 1, N\} \times \{N - 1, N\}$ while $P_x, P_y$ output $0$. For every $N \ge 2$, the resulting fiber $S(T_0)$ contains the nontrivial corner $(N - 1, N - 1), (N - 1, N), (N, N - 1)$.
- **Formal counterexamples**:
  - `Papers.arxiv_2102_00421.counterexample_exactlyN_two_fiber_not_isCornerFree` (concrete $N = 2$, $0$-bit optimal protocol with $S(T_0) = [2]^2$),
  - `Papers.arxiv_2102_00421.exists_optimal_oneRound_exactlyN_fiber_not_isCornerFree` (all $N \ge 2$, optimal one-round protocol of complexity `oneRoundNOFComplexity (exactlyNFun N)`).
- **Adjusted formulations**:
  - Restrict to the active triangle $\{(x, y) \in [N]^2 \mid x + y < N\}$ (`isCornerFree_activeOneRoundFiber_of_computes_exactlyNFun`, yielding density bound $(N - 1)(N - 2) \le 2^{c + 1}|A|$), or
  - Formulate the fiber claim for `additionFun N` on $[N] \times [N] \times [2N]$ (`isCornerFree_oneRoundFiber_of_computes_additionFun`, yielding $N^2 \le 2^c|A|$).

---

### 2. Equation (4) (`shraibman2021.tex` lines 355–357): Equality case $q^d = 2N$

- **Paper statement**: Parameters $q, d > 1$ are required to satisfy $2qN > q^d \ge 2N$, under which $x + y = z$ is claimed equivalent to $x_q + \eta = z_q$ for $x, y \in [N]$ and $z = N - Z$.
- **Note**: For $x, y \in [N]$, the sum $x + y$ can reach $2N$. If $q^d = 2N$, then $x + y = q^d \equiv 0 = z \pmod{q^d}$ occurs when $X = Y = Z = N$, giving $x_q + \eta = z_q$ even though $x + y = 2N \ne 0 = z$.
- **Formal counterexample**:
  - `Papers.arxiv_2102_00421.exists_wraparound_at_q_pow_d_eq_two_mul_N` (at $(N, q, d) = (2, 2, 2)$ and $(X, Y, Z) = (2, 2, 2) \in [2]^3$, where $2 < 2^2 = 4 \le 4 < 8$, $X + Y = 4 \ne 0 = N - Z$, yet `baseQVec 2 2 2 + etaVec 2 2 2 2 = baseQVec 2 2 0`).
- **Formalization**:
  - Require strict inequality $q^d > 2N$ (`baseQVec_add_etaVec_eq_iff_of_lt`), ensured unconditionally by `optBase N := ⌊(2 * N)^(1 / optDim N)⌋ + 1` in `two_mul_lt_optBase_pow_optDim` and `eventually_strict_qnd_bounds`.

---

### 3. Section 2 Subset Tail Entropy (`shraibman2021.tex` lines 395–399): Missing half-interval condition

- **Paper statement**: For integers $s \ge t \ge 0$, a uniformly sampled subset $X \subseteq [s]$ of cardinality $\ge t$ (and likewise of cardinality $\le t$) is asserted to have Shannon entropy $H(X) = (1 + o_s(1)) \cdot s \cdot h(t/s)$.
- **Note**: Because $\binom{s}{k}$ attains its maximum at $k = \lfloor s / 2 \rfloor$, the upper tail $\{A \subseteq [s] : |A| \ge t\}$ is dominated by the middle layers rather than level $t$ whenever $t < s / 2$ (and symmetrically the lower tail $\{A \subseteq [s] : |A| \le t\}$ when $t > s / 2$). In particular, at the explicitly allowed boundary $t = 0$, every subset of $[s]$ has cardinality $\ge 0$, so $H_2(X) = s$ whereas $s \cdot h_2(0 / s) = 0$.
- **Formal counterexample**:
  - `Papers.arxiv_2102_00421.exists_uniform_subset_ge_zero_entropy_counterexample` (proves $H_2(X) = s > 0 = s \cdot h_2(0 / s)$ for every $s > 0$).
- **Formalization**:
  - `Papers.arxiv_2102_00421.pmfShannonEntropyReal_uniform_subset_ge_bounds` (under $s \le 2t$) and `pmfShannonEntropyReal_uniform_subset_le_bounds` (under $2t \le s$).

---

### 4. Section 2 Carry Digit Condition (`shraibman2021.tex` lines 405–406): Incoming carry boundary

- **Paper statement**: On bucket $S_j = \{i \mid \frac{qj}{r} > y_i \ge \frac{q(j-1)}{r}\}$ ($1 \le j \le r$), the text states: *"A carry occurs in digit $i \in S_j$ only if $x_i > \frac{q(r-j)}{r}$."*
- **Note**: An incoming carry $c_i = 1$ from position $i - 1$ contributes $+1$ to the digit sum, so a carry out of position $i$ can occur whenever $x_i + y_i + 1 \ge q$. If $y_i < \frac{qj}{r}$, this permits $x_i > \frac{q(r - j)}{r} - 1$, including $x_i = \frac{q(r - j)}{r}$.
- **Formal counterexample**:
  - `Papers.arxiv_2102_00421.exists_carry_strict_digit_bound_counterexample` (at $(q, d, r, j) = (4, 2, 2, 1)$ and $(x, y) = (11, 7)$, digit $1$ has $y_1 = 1 < 2 = qj/r$, incoming carry $c_1 = 1$, outgoing carry $c_2 = 1$, yet $x_1 = 2 = q(r - j)/r$).
- **Formalization**:
  - `Papers.arxiv_2102_00421.carryVec_eq_one_imp_add_one_gt` proves $q(r - j)/r < x_i + 1$, and `carryBool_eq_true_imp_mem_upperCarryDigits` tracks the shifted digit set `upperCarryDigits q r j` of normalized size $\le j/r + 1/q$, preserving the asymptotic conditional entropy bound.

---

### 5. Proposition 2.1 (`shraibman2021.tex` lines 467–498): Unrestricted `Exactly_N` domain & positive shift set

- **Paper statement**: Proposition 2.1 is stated for an NOF protocol $\mathcal{P}$ solving $\mathrm{Exactly}_N$ on an $\Omega(1)$-fraction of pairs $(x, y) \in [N] \times [N]$ (and all $z \in [N]$), using shifts $\Delta \in [N] \times [N]$ (line 476, before line 495 widens to $[-N, N] \times [-N, N]$) to evaluate $\mathcal{P}$ at $(x - \Delta_1, y - \Delta_2, z - \Delta_1 - \Delta_2)$.
- **Note**:
  1. Positive shifts $\Delta \in [N] \times [N]$ cannot cover $(1, 1) \in [N] \times [N]$ for any $S \subseteq [N] \times [N]$ (since $1 - \Delta_1 \le 0$); signed shifts $\Delta \in [-N, N]^2$ are required.
  2. Even with signed shifts $\Delta \in [-N, N]^2$, the statement cannot hold for arbitrary dense subsets $S \subseteq [N]^2$ of `Exactly_N`: on the upper-right quadrant $S = [\lfloor N/2 \rfloor + 1, N]^2$ (density $\ge 1/4$), every $(x, y, z) \in S \times [N]$ satisfies $x + y + z > N$, so the trivial $0$-bit constant-`false` protocol agrees with `Exactly_N` on $S \times [N]$. Yet for the accepting input $(1, 1, N - 2)$ ($N \ge 3$), every shift $\Delta$ moving $(1, 1)$ into $S$ satisfies $\Delta_1, \Delta_2 < 0$ and sends $N - 2$ to $(N - 2) + \Delta_1 + \Delta_2 \le 0 \notin [1, N]$. In fact, an unrestricted version of Proposition 2.1 applied to this $0$-bit protocol would unconditionally establish `ExactlyNPolyLogLogConjecture` ($C_3(\mathrm{Exactly}_N) \le O(\log \log N)$).
- **Formal counterexamples**:
  - `Papers.arxiv_2102_00421.counterexample_smear_shift_out_of_range` (all $N \ge 3$),
  - `Papers.arxiv_2102_00421.unrestricted_smear_implies_polyLogLog_conjecture`.
- **Adjusted formulations**:
  - Solve `additionFun N` on $S \times [2, 2N] \subseteq [N] \times [N] \times [2N]$ (`computes_smearAdditionProtocol` and `computes_smearExactlyNOfAdditionProtocol`), as Protocol 2 indeed supports via $x + y = z \in [2, 2N]$, or
  - On `exactlyNFun N`, require $S \subseteq \mathrm{activeTriangle}(N) = \{(x, y) \in [N]^2 \mid x + y < N\}$ and add a $1$-bit range check on the shifted $z$-coordinate (`computes_smearActiveExactlyNProtocol`).

## Source & Attribution

- **Title**: *Larger Corner-Free Sets from Better NOF Exactly-$N$ Protocols*
- **Author(s)**: Nati Linial, Adi Shraibman
- **Copyright**: Copyright © 2021 Nati Linial, Adi Shraibman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.00421 (`arXiv:2102.00421v2`, *Discrete Analysis* 2021:19, DOI `10.19086/da.28933`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The formalization covers **100% of the compiled mathematical content** of `shraibman2021.tex` (`arXiv:2102.00421v2`, through `\end{document}` at line 770; two `\begin{comment}...\end{comment}` draft blocks on lines 283–293 and 500–570 are excluded from compiled output). Specifically:

- **Theorem 1.1**: Explicit construction of corner-free subsets `linialShraibmanCornerFreeSet N ⊆ [1, N] × [1, N]` for every `N : ℕ` with cardinality at least `N^2 / 2^{2 √(log_2 e) √(log_2 N) + o(√(log_2 N))}` (`2.4022 < 2 √(log_2 e) < 2.4023`), strictly improving Behrend's exponent `2 √2 ≈ 2.828...` (`eventually_behrend_lt_linialShraibman`).
- **Theorem 1.3 (Equation (3))**: Explicit deterministic 3-player Number-on-the-Forehead (NOF) protocols `linialShraibmanAdditionProtocol` (for `additionFun N`) and `linialShraibmanExactlyNProtocol` (for `exactlyNFun N`) verified on all inputs in `[N] × [N] × [2N]` and `[N]^3` respectively, with two-sided asymptotic transcript length `2 √(log_2 e) √(log_2 N) + o(√(log_2 N))`.
- **Claim 1.2**: Optimal one-round NOF protocols (`exists_optimal_oneRound_exactlyN`, `exists_optimal_oneRound_additionFun`), inactive-region counterexamples on `x + y ≥ N`, and adjusted formulations (`isCornerFree_activeOneRoundFiber_of_computes_exactlyNFun`, `isCornerFree_oneRoundFiber_of_computes_additionFun`).
- **Protocol 1, Carry Calculus & Entropy**: Base-$q$ carry representation $\eta = (x + y)_q - x_q$, parallelogram vector-addition protocol `sqNormVecAddNOFProtocol`, binary entropy integral $\lambda = \int_0^1 h_2(u)\,du = (\log_2 e)/2$, Riemann-sum bounds, conditional carry entropy $H_2(C \mid Y)$, explicit typical-carry encoding/decoding (`typicalCarryFinset`), and Chebyshev `1/10`-density pair concentration on `[1, N]^2`.
- **Proposition 2.1 & Protocol 2**: Fractional set cover ($c^* \le 40$) and greedy shift cover (`≤ 80 log_2 N`) smearing protocols on `[N]^2`, lifting typical-pair protocols to all inputs with `+ O(log log N)` communication overhead.
- **Section 3 Conjecture Translation**: Open Conjecture 3.1 (`CommunicationComplexity.ExactlyNSubSqrtLogConjecture`, `CommunicationComplexity.ExactlyNPolyLogLogConjecture`) implies open Conjecture 3.2 (`Finset.CornerFreeSubSqrtLogConjecture`, `Finset.CornerFreePolyLogLogConjecture`), formalized unconditionally as implications between `Prop` definitions.

## Module Map

Root module: [`Papers/arxiv_2102_00421.lean`](Papers/arxiv_2102_00421/) (all paper declarations reside in `namespace Papers.arxiv_2102_00421`):

| Module | Main Contents | Source Reference |
| --- | --- | --- |
| [`CornerProtocol.lean`](Papers/arxiv_2102_00421/CornerProtocol.lean) | Claim 1.2(1)–(2), inactive-region counterexamples, sharp fiber repairs, pigeonhole corner-free lower bounds, Section 3 Conjecture 3.1 $\implies$ 3.2 | Sec. 1.1 (lines 237–252), Sec. 3 (lines 581–594) |
| [`SetCover.lean`](Papers/arxiv_2102_00421/SetCover.lean) | Planar grid-shift covering of `[1, N]^2`, fractional cover bound `c* ≤ 40`, greedy cover `≤ 80 log_2 N` | Proof of Prop. 2.1 (lines 483–498) |
| [`SmearProtocol.lean`](Papers/arxiv_2102_00421/SmearProtocol.lean) | Proposition 2.1 smearing protocols for `additionFun N` and `exactlyNFun N`, `O(log log N)` bounds, out-of-range shift counterexamples | Prop. 2.1 (lines 467–498) |
| [`CarryCalculus.lean`](Papers/arxiv_2102_00421/CarryCalculus.lean) | Squared $\ell_2$-norm identity, Protocol 1 (`baseNOFProtocol`), base-$q$ digit/carry calculus, $\zeta$ and $\eta$ representations, bucket criteria | Sec. 2 (lines 317–385) |
| [`CarryEntropy.lean`](Papers/arxiv_2102_00421/CarryEntropy.lean) | Binary entropy integral $\lambda = (\log_2 e)/2$, Riemann sums, subset tail entropy, $H_2(C \mid Y)$, `typicalCarryFinset` codec, Chebyshev `1/10` density | Sec. 2 (lines 389–418) |
| [`MainTheorem.lean`](Papers/arxiv_2102_00421/MainTheorem.lean) | Protocol 2 (`typicalAdditionProtocol`, `typicalExactlyNProtocol`), schedule Eq. (5) / strict Eq. (4), Theorem 1.3, Theorem 1.1 (`linialShraibmanCornerFreeSet`) | Sec. 1 (Thm. 1.1, Thm. 1.3), Sec. 2 (lines 419–465) |

### Reusable Upstream Modules

Paper-independent definitions and textbook results are built on canonical shared `Mathlib`, `TauCeti`, and `PaperLib` modules, including:

- `Mathlib.Combinatorics.Additive.Corner.Defs` (`IsCorner`, `IsCornerFree`)
- `Mathlib.Combinatorics.Additive.AP.Three.Behrend` (`ThreeAPFree`, `rothNumberNat`, Behrend's construction)
- `PaperLib.Combinatorics.Additive.CornerFreeDensity` (`Finset.maxCornerFreeCard`, `Finset.cornerFreeDensity`, `Finset.behrend_cornerFreeDensity_lower_bound`, `Finset.CornerFreeSubSqrtLogConjecture`, `Finset.CornerFreePolyLogLogConjecture`)
- `PaperLib.Optimization.Combinatorial.FractionalSetCover` (`Optimization.minFractionalSetCoverCost`, `Optimization.greedySetCover`, Lovász's greedy fractional cover bound)
- `PaperLib.Computability.CommunicationComplexity.NumberOnForehead` (`CommunicationComplexity.NOFProtocol`, `CommunicationComplexity.nofComplexity`)
- `PaperLib.Computability.CommunicationComplexity.ExactlyN` (`CommunicationComplexity.exactlyNFun`, `CommunicationComplexity.additionFun`, `CommunicationComplexity.OneRoundNOFProtocol`, `CommunicationComplexity.ExactlyNSubSqrtLogConjecture`, `CommunicationComplexity.ExactlyNPolyLogLogConjecture`)
- `PaperLib.Combinatorics.Enumerative.BinomialAsymptotics` & `PaperLib.InformationTheory.Entropy.Conditional`

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2102_00421
```

All declarations across `Papers.arxiv_2102_00421` depend exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See `## Formalization Notes` for boundary hypotheses and formalization notes on `arXiv:2102.00421v2`.
