# On the Skew-Symmetric Binary Sequences and the Merit Factor Problem (`arXiv:2106.03377v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Miroslav Dimitrov, *On the Skew-Symmetric Binary Sequences and the Merit Factor Problem* (`arXiv:2106.03377v1`).

## Formalization Notes

The following minor mathematical discrepancies were identified while formalizing Miroslav Dimitrov, *On the Skew-Symmetric Binary Sequences and the Merit Factor Problem* (`arXiv:2106.03377v1`, `bare_jrnl.tex`). Each item is accompanied by a compiling counterexample on a genuine skew-symmetric binary sequence in [`Errata.lean`](Papers/arxiv_2106_03377/Errata.lean).

### 1. Mainlobe Upper Bound $r \le n - 1$ in Theorem 1 (`theorem:transformation`, Properties II–VI)

- **Source location**: `bare_jrnl.tex:147-160` (``, Properties V–VI) and `bare_jrnl.tex:314-335`.
- **Note**: In `bare_jrnl.tex:117` and `bare_jrnl.tex:132`, the array $S = [\hat{C}_0(L), \dots, \hat{C}_{n-1}(L)]$ has length $n = 2l + 1$, so its final odd 1-based entry $S_n = \hat{C}_{n-1}(L) = C_0(L) = n$ is the mainlobe rather than a sidelobe. Theorem 1 (`bare_jrnl.tex:155, 157`) and the case partition (`bare_jrnl.tex:318-332`) quantify over all odd integers $r \ge n - q$ without the upper bound $r \le n - 1$. At $r = n$ (which is odd and satisfies $n \ge n - q$ and $q \neq n - q - 1$ whenever $0 \le q < l$), we have $S^q_n - S_n = n - n = 0$, whereas the right-hand side of Property V evaluates to $-8$.
- **Counterexample**: [`theorem1_property5_mainlobe_counterexample`](Papers/arxiv_2106_03377/Errata.lean) takes $n = 3$ ($l = 1$), $q = 0$, $r = 3$, and $L = [1, 1, -1]$, for which $S^0_3 - S_3 = 0 \neq -8$.
- **Formalization**: Restrict Properties II–VI (and the case partition in `bare_jrnl.tex:318-332`) to sidelobe indices $1 \le r \le n - 1$, matching Algorithm 1 (`bare_jrnl.tex:350`, $r < n - 1$) and Theorem 2 (`bare_jrnl.tex:384`, $r \le n - 1$).

### 2. Odd-Index Summation and $\sigma^2 = 1$ Simplification in Theorem 2 (`theorem:meritFactor`) and Algorithm 2 (`algor:InMemoryProbing`)

- **Source location**: `bare_jrnl.tex:378-388` (``), `bare_jrnl.tex:506-525` (proof of Theorem 2), and `bare_jrnl.tex:590-622` (``, line 19).
- **Note**:
  1. **Odd index restriction**: The three sums in Theorem 2 (`bare_jrnl.tex:384`) omit the condition that $r$ is odd (present in Theorem 1 and in Algorithm 1's loop `r = 1; r < n - 1; r += 2`). For even $r$, $(S^q_r)^2 - (S_r)^2 = 0 - 0 = 0$, whereas the summand $16 + \sigma \kappa \epsilon_1$ does not vanish.
  2. **Spurious $\sigma$ factor in $\delta_6$**: For $r = 2q + 1 \ge n - q$ (Case VI), both $L[n-q-1] = \sigma L[q]$ and $L[2n-q-r-1] = \sigma L[q+r-n]$ carry $\sigma = (-1)^{l-q} \in \{-1, 1\}$, so their product is $\sigma^2 L[q] \epsilon_2 = L[q] \epsilon_2$ and $\delta_6 = -4 L[q] \epsilon_2$. In `bare_jrnl.tex:507, 516, 525` and line 19 of Algorithm 2 (`bare_jrnl.tex:615`), $\sigma^2$ was simplified to $\sigma$, yielding $16 + \kappa \sigma \epsilon_2$ instead of the true formula $16 + \kappa \epsilon_2$ printed in Theorem 2 (`bare_jrnl.tex:384`).
- **Counterexamples**:
  - [`theorem2_even_index_counterexample`](Papers/arxiv_2106_03377/Errata.lean) takes $n = 5$ ($l = 2$), $q = 0$, $r = 2$, and $L = [1, 1, 1, -1, 1]$, where $(S^0_2)^2 - (S_2)^2 = 0$ while $16 + \sigma \kappa \epsilon_1 = 16$.
  - [`algorithm2_sigma_factor_counterexample`](Papers/arxiv_2106_03377/Errata.lean) takes $n = 7$ ($l = 3$), $q = 2$, $r = 5 = 2q + 1$, and $L = [1, 1, 1, 1, -1, 1, -1]$ ($\sigma = -1$), where $\mathbb{E}(L^2) - \mathbb{E}(L) = 11 - 11 = 0$ matches Theorem 2 (`flipEnergyDerivative 3 2 L = 0`), whereas replacing $16 + \kappa \epsilon_2$ by $16 + \kappa \sigma \epsilon_2$ evaluates to $48$.
- **Formalization**: Restrict the three sums in Theorem 2 (`bare_jrnl.tex:384`) to odd $r$, and replace $\kappa \sigma \epsilon_2$ by $\kappa \epsilon_2$ in `bare_jrnl.tex:507, 516, 525` and line 19 of Algorithm 2 (`bare_jrnl.tex:615`).

### 3. Autocorrelation Lag Parity in Section 1 Prose

- **Source location**: `bare_jrnl.tex:87` (Introduction).
- **Note**: The introductory summary states that "all aperiodic autocorrelations of a skew-symmetric sequence with even indexes are equal to 0" (referring to $C_u$). For a skew-symmetric sequence $L$ of odd length $n = 2l + 1$, $C_u(L) = 0$ holds for **odd** lags $u$, which correspond to odd 0-based indices $i = 2l - u$ in $S[i] = \hat{C}_i(L)$ and even 1-based indices $r = i + 1$ in $S_r$, as correctly stated and used in Section 3 (`bare_jrnl.tex:127`) and Theorem 1 (`bare_jrnl.tex:151`).
- **Counterexample**: [`intro_even_lag_autocorrelation_counterexample`](Papers/arxiv_2106_03377/Errata.lean) exhibits $L = [1, 1, 1, -1, 1]$ ($n = 5, l = 2$), which is skew-symmetric with $C_2(L) = 1 \neq 0$ at even lag $u = 2$ (and $C_1(L) = C_3(L) = 0$ at odd lags).

## Source & Attribution

- **Title**: *On the Skew-Symmetric Binary Sequences and the Merit Factor Problem*
- **Author(s)**: Miroslav Dimitrov
- **Copyright**: Copyright © 2021 Miroslav Dimitrov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.03377 (`arXiv:2106.03377v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**:
  - Section 2 (`sec:prelims`, `bare_jrnl.tex:109`): binary sequences $B \in \{-1, 1\}^n$, aperiodic autocorrelation $C_u(B)$, reversed sidelobe indexing $\hat{C}_i(B) = C_{n-i-1}(B)$, peak sidelobe level $B_{\mathrm{PSL}}$ and its invariance under sidelobe reversal, sidelobe energy $\mathbb{E}(B)$, and merit factor $\mathbb{MF}(B) = n^2 / (2 \mathbb{E}(B))$.
  - Section 3 (`sec:problemRevisited`, `bare_jrnl.tex:114-371`): Golay skew-symmetry $b_{l-i} = (-1)^i b_{l+i}$ for odd length $n = 2l + 1$, reflected indexing $L[q] = (-1)^{l+q} L[2l-q]$, vanishing of odd-lag autocorrelations $C_u(L)$ and even 1-based sidelobes $S_e(L)$, preservation of binary and skew-symmetric structure under symmetric bit-pair flips $L^q$ ($q < l$), all six cases (Properties I–VI) of Theorem 1 (`theorem:transformation`), completeness and mutual disjointness of the six-case sidelobe partition, and exact correctness of Algorithm 1 (`algor:InMemoryFlip`).
  - Section 4 (`sec:fitness`, `bare_jrnl.tex:378-698`): squared-difference decomposition and closed-form energy increment of Theorem 2 (`theorem:meritFactor`), exact correctness of Algorithm 2 (`algor:InMemoryProbing`), merit factor monotonicity ($\Delta < 0 \implies \mathbb{MF}(L^q) > \mathbb{MF}(L)$), invariance of autocorrelations, energy, and merit factor under bitwise negation $\overline{L}$, and explicit evaluations on concrete skew-symmetric sequences (including the length-13 Barker sequence with $\mathbb{E} = 6$ and $\mathbb{MF} = 169/12$).
- **Non-theorem experimental content**: Sections 4–5 also present randomized C++ stochastic search heuristics (`algor:HasseOptimized`, `algor:pickBestNeighbor`, `algor:TotalReduction`) and empirical benchmark tables/regressions (`tab:memoryRequirements`, `tab:meritFactor449`, `tab:quakesMeasurements`, `fig:LinearFitQ`, `fig:QuadraticFitT`), which are empirical hardware measurements rather than mathematical theorems.
- **Discrepancies documented**: Three minor statement/proof discrepancies in `arXiv:2106.03377v1` are documented with compiling counterexamples in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2106_03377/Errata.lean).

## Module Map

- [`Papers/arxiv_2106_03377.lean`](Papers/arxiv_2106_03377/): Top-level umbrella module re-exporting all submodules.
- [`Papers/arxiv_2106_03377/Defs.lean`](Papers/arxiv_2106_03377/Defs.lean): Core definitions (`IsBinarySeq`, `IsSkewSymmetric`, `aperiodicAutoCorr`, `revAperiodicAutoCorr`, `sidelobeOneBased`, `peakSidelobeLevel`, `energy`, `meritFactor`, `flipPair`, `negSeq`) and structural invariance lemmas.
- [`Papers/arxiv_2106_03377/FlipTransformation.lean`](Papers/arxiv_2106_03377/FlipTransformation.lean): Theorem 1 (`theorem:transformation`, Properties I–VI), the six-case sidelobe partition, and Algorithm 1 (`algor:InMemoryFlip`) correctness.
- [`Papers/arxiv_2106_03377/EnergyMeritFactor.lean`](Papers/arxiv_2106_03377/EnergyMeritFactor.lean): Theorem 2 (`theorem:meritFactor`), Algorithm 2 (`algor:InMemoryProbing`) correctness, merit factor monotonicity, and concrete sequence evaluations.
- [`Papers/arxiv_2106_03377/Errata.lean`](Papers/arxiv_2106_03377/Errata.lean): Compiling counterexamples on skew-symmetric binary sequences for the discrepancies recorded in `## Formalization Notes`.

## Building

```bash
lake build
```
