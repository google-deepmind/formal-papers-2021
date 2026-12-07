# Decoding Orders for Securing Untrusted NOMA (`arXiv:2103.16478v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Decoding Orders for Securing Untrusted NOMA* (`arXiv:2103.16478v1`).

## Formalization Notes

The items below record statement discrepancies identified in the compiled LaTeX source `Letter_Round3.tex` (`arXiv:2103.16478v1`) of Sapna Thapar, Deepak Mishra, and Ravikant Saini, *Decoding Orders for Securing Untrusted NOMA*, together with machine-checked counterexamples on physical NOMA configurations (`IsPhysicalNoma`) and sharp amended statements.

## Source & Attribution

- **Title**: Decoding Orders for Securing Untrusted NOMA
- **Authors**: Sapna Thapar, Deepak Mishra, and Ravikant Saini
- **Copyright**: Copyright © 2021 Sapna Thapar, Deepak Mishra, and Ravikant Saini (retained under CC BY 4.0)
- **Source**: [arXiv:2103.16478](https://arxiv.org/abs/2103.16478) (formalized version: `arXiv:2103.16478v1`, `Letter_Round3.tex`), published in *IEEE Networking Letters*, Vol. 3, Issue 1, pp. 27–30, January 2021, DOI: [10.1109/LNET.2021.3051757](https://doi.org/10.1109/LNET.2021.3051757)
- **Source Paper License**: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is without warranties of any kind; see Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0 license ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2103_16478.lean`, `Papers/arxiv_2103_16478/*.lean`, and `README.md`) is an AI-generated adaptation translated and formalized from `arXiv:2103.16478v1`, with formal repairs and counterexamples for compiled statement discrepancies documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical definitions, combinatorial counts, secrecy criteria, optimization reductions, Algorithm 1 policies, and concrete physical system witnesses from Sections 2–5 of `Letter_Round3.tex` (`arXiv:2103.16478v1`) are formalized in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms:

- **Section 2 (System Model, Decoding Orders, Secrecy Rates, Power Allocation)**: complex channel-gain carrier `DownlinkNoma`, physical validity class `IsPhysicalNoma`, path-loss mean and Rayleigh fading channel law `rayleighChannelLaw` (with exponential squared-modulus law, expected power gain `integral_norm_sq_rayleighChannelLaw`, and Rayleigh amplitude pushforward law), permutation-matrix decoding orders `DecodingOrder`, imperfect-SIC SINR `sinr`, base-2 data rate `dataRate`, secrecy rate `secrecyRate`, and parametric power allocation `paCoeff`.
- **Section 3 (Decoding Order Strategy)**: total decoding order count `(N!) ^ N`, conventional NOMA insecurity for weaker users and security for stronger users (Lemma 1, Corollary 1, Remark 1), repaired SINR comparison equivalences, sharp threshold characterization for weaker-user power-allocation feasibility (Theorem 1, with unconditional infeasibility theorem `not_exists_pa_sinr_lt_self_of_ge`), unconditional feasibility of a power allocation for stronger users (Corollary 2), and exact counts `1`, `12`, `3036` of secure decoding orders for `N = 2, 3, 4` (Remark 2).
- **Section 4 (Optimization Problem, Favourable Orders, Algorithm 1)**: minimum-secrecy-rate problem `OP`, exact equivalence between optimizing over `S` and optimizing over the last-stage subset `L` via the security-preserving projection `toLastStageOrder` (Proposition 2, `isSecureDecodingOrder_toLastStageOrder`), exact cardinality `((N - 1)!) ^ N` of `L` (Proposition 3), Algorithm 1 decoding orders `lpwuOrder`, `lpsuOrder`, and `suboptimalOrder`, ordering proofs (`S-W` and `W-S`), `DownlinkNoma` weakest/strongest-user eavesdropping SINR and secrecy-rate comparisons, and physical-validity constructor `isPhysicalNoma_of_paCoeff`.
- **Section 5 (Benchmark & Deterministic Invariants)**: benchmark scheme average `benchmarkMinSecrecyRate`, exact coincidence of `Benchmark`, `LPWU`, `LPSU`, and `Optimal` at `N = 2`, and concrete `C1`-feasible physical three-user NOMA instances using the Section 5 parameters.
- **Outside scope**: Monte Carlo numerical averages reported in Section 5 (`90%` suboptimal-policy accuracy, `137%` average secrecy-rate gain over the benchmark, and the empirical plotted curves of Figs. 1–2) are stochastic simulation results outside this deterministic analytical formalization.

Compiled-source statement discrepancies in `arXiv:2103.16478v1`, together with machine-checked counterexamples and amended theorems, are documented in `## Formalization Notes`.

## Modules

| Module | Sections | Summary |
|:--- |:--- |:--- |
| [`Papers/arxiv_2103_16478.lean`](Papers/arxiv_2103_16478/) | All | Public umbrella module re-exporting all submodules |
| [`Defs.lean`](Papers/arxiv_2103_16478/Defs.lean) | §§2.1–2.3, §3.3, §§4.1–4.2 | `DownlinkNoma`, `IsPhysicalNoma`, `rayleighChannelLaw`, `integral_norm_sq_rayleighChannelLaw`, `DecodingOrder`, `sinr`, `dataRate`, `secrecyRate`, `paCoeff` |
| [`DecodingOrders.lean`](Papers/arxiv_2103_16478/DecodingOrders.lean) | §§3.1–3.3 | `(N!)^N` count, conventional NOMA analysis, corrected SINR criteria, sharp Theorem 1 PA threshold, Corollary 2, and `N = 2, 3, 4` secure counts (`1, 12, 3036`) |
| [`FavourableOrders.lean`](Papers/arxiv_2103_16478/FavourableOrders.lean) | §§4, 4.1, 5 | `OP` formalization, `toLastStageOrder`, `L`/`S` equivalence, `((N - 1)!)^N` count, `user 0` last-stage theorem, `benchmarkMinSecrecyRate` |
| [`SuboptimalDesign.lean`](Papers/arxiv_2103_16478/SuboptimalDesign.lean) | §§4.2, 5 | Algorithm 1 (`lpwuOrder`, `lpsuOrder`, `suboptimalOrder`), sorting/extremal SINR & secrecy-rate theorems, `isPhysicalNoma_of_paCoeff`, `N = 2` scheme identity, Section 5 3-user witnesses |
| [`Counterexamples.lean`](Papers/arxiv_2103_16478/Counterexamples.lean) | §§3.3, 4.1 | `IsPhysicalNoma` counterexamples for Eq. (5), Theorem 1 (`0 ≤ α`, `ζ = 1`, and all decoding orders / secrecy rates), and Section 4.1 (`O` and pairwise dominance) |

## 1. Section 3.3, Eq. (5) (``, lines 130–132 of `Letter_Round3.tex`, `arXiv:2103.16478v1`)

### Statement Discrepancy

From the SINR formula (Eq. (1), ``), rearranging $\gamma^o_{nn} > \gamma^o_{nm}$ for $m < n$ yields
$$\frac{\bigl(\zeta \sum_{i \in \mathcal{U}_{om}^{bn}} \alpha_i + \sum_{j \in \mathcal{U}_{om}^{an}} \alpha_j\bigr) |h_m|^2 + \frac{1}{\rho_t}}{\bigl(\zeta \sum_{i \in \mathcal{U}_{on}^{bn}} \alpha_i + \sum_{j \in \mathcal{U}_{on}^{an}} \alpha_j\bigr) |h_n|^2 + \frac{1}{\rho_t}} > \frac{|h_m|^2}{|h_n|^2}.$$
In `Letter_Round3.tex` (`arXiv:2103.16478v1`, lines 130–132), Eq. (5) omits the channel power gain factors $|h_m|^2$ and $|h_n|^2$ multiplying the interference terms in the numerator and denominator on the left-hand side.

### Machine-Checked Counterexamples (`Counterexamples.lean`)

Neither implication holds in general between literal Eq. (5) (`eq5RHS C.gainSq n m < eq5LHS C.powerAlloc C.sicFactor C.snr D n m`) and the intended SINR condition `C.sinr D n m < C.sinr D n n`:

- **`eq5CounterexampleForward`** (`IsPhysicalNoma eq5CounterexampleForward`): A two-user system with channel gains $h_0 = 2$, $h_1 = 1$, power allocation $\alpha = (4/5, 1/5)$, $P_t = 1$, $\sigma^2 = 1$, $\zeta = 0$ under `secureTwoUserOrder`. Here $\gamma^o_{10} = 4/21 < 1/5 = \gamma^o_{11}$ (`eq5CounterexampleForward_sinr_lt`), whereas literal Eq. (5) evaluates to $9/5 > 4$, which is false (`eq5CounterexampleForward_not_eq5`).
- **`eq5CounterexampleBackward`** (`IsPhysicalNoma eq5CounterexampleBackward`): A two-user system with $h_0 = 3/4$, $h_1 = 1/2$, $\alpha = (1/6, 5/6)$, $P_t = 10$, $\sigma^2 = 1$, $\zeta = 0$ under `secureTwoUserOrder`. Here literal Eq. (5) holds ($8/3 > 9/4$, `eq5CounterexampleBackward_eq5`), whereas $\gamma^o_{11} = 25/12 < 75/31 = \gamma^o_{10}$ (`eq5CounterexampleBackward_not_sinr_lt`).

### Sharp Amended Statement (`DecodingOrders.lean`)

- **`sinr_lt_sinr_iff_ratio`**: Restores the $|h_m|^2$ and $|h_n|^2$ factors on the interference terms and proves exact equivalence with `sinr g α ζ ρₜ D n m < sinr g α ζ ρₜ D n n`.
- **`sinr_lt_sinr_iff_interferenceFactor`**: Equivalent additive form comparing `interferenceFactor α ζ (D n) n + 1 / (ρₜ * g n)` and `interferenceFactor α ζ (D m) n + 1 / (ρₜ * g m)`.

## 2. Section 3.3, Theorem 1 (``, lines 125–127 of `Letter_Round3.tex`, `arXiv:2103.16478v1`)

### Statement Discrepancy

Theorem 1 asserts unconditionally that whenever $U_n$ decodes itself at stage $k$, $U_m$ decodes $U_n$ at stage $k'$ with $m < n$ and $k' < k$, user $U_n$'s data can be safeguarded against $U_m$ by a suitable constraint on power allocation $\alpha$. However, from the exact SINR equivalence (`sinr_lt_sinr_iff_interferenceFactor`),
$$\gamma^o_{nm} < \gamma^o_{nn} \iff \frac{1}{\rho_t |h_n|^2} - \frac{1}{\rho_t |h_m|^2} < (1 - \zeta) \Bigl(\sum_{j \in \mathcal{U}_{om}^{an}} \alpha_j - \sum_{j \in \mathcal{U}_{on}^{an}} \alpha_j\Bigr).$$
Because $|h_n|^2 < |h_m|^2$, the left-hand noise gap is strictly positive, while $\sum \alpha_j \in [0, 1]$ forces the right-hand side to be at most $1 - \zeta$. Consequently, no positive (or even nonnegative) normalized power allocation exists whenever $1 - \zeta \le \frac{1}{\rho_t |h_n|^2} - \frac{1}{\rho_t |h_m|^2}$, and in particular whenever $\zeta = 1$ (totally unsuccessful SIC, explicitly permitted by $0 \le \zeta \le 1$ in Section 2.1).

### Machine-Checked Counterexamples (`DecodingOrders.lean`, `Counterexamples.lean`)

- **`infeasibleTwoUserNoma` / `not_exists_isPhysicalNoma_sinr_lt_self_two`** (`DecodingOrders.lean`) and **`not_exists_nonneg_pa_infeasibleTwoUserNoma`** (`Counterexamples.lean`): A physical two-user system with $h_0 = 2$, $h_1 = 1$, $P_t = 1$, $\sigma^2 = 1$, $\zeta = 1/2$ under `secureTwoUserOrder`. Here $1 - \zeta = 1/2 \le 3/4 = \frac{1}{\rho_t |h_1|^2} - \frac{1}{\rho_t |h_0|^2}$, so no positive or nonnegative normalized power allocation yields $\gamma^o_{10} < \gamma^o_{11}$.
- **All-orders and secrecy-rate refutations** (`Counterexamples.lean`): **`not_exists_isPhysicalNoma_infeasibleTwoUserNoma_all_orders`**, **`not_exists_nonneg_pa_infeasibleTwoUserNoma_all_orders`**, **`isPhysicalNoma_infeasibleTwoUserNoma_secrecyRate_eq_zero`**, **`not_exists_isPhysicalNoma_secrecyRate_pos_two`**, **`not_forall_theorem1_secrecyRate_pos`**, and **`not_forall_theorem1_pa_secrecyRate_pos`** prove that on `infeasibleTwoUserNoma`, user `1` has identically zero secrecy rate across *all* decoding orders `D : DecodingOrder 2` and all nonnegative (hence positive) normalized power allocations, directly refuting Theorem 1's universal quantification over `(C₀, D, m, n)` satisfying `m < n` and `(D m).symm n < (D n).symm n`.
- **`zetaOneTwoUserNoma` / `not_exists_isPhysicalNoma_zetaOneTwoUserNoma`** (`Counterexamples.lean`): A high-SNR ($\rho_t = 100$) physical two-user system with $\zeta = 1$ where no normalized power allocation under *any* decoding order $D$ satisfies $\gamma^o_{10} < \gamma^o_{11}$.
- General obstructions: **`not_exists_pa_sinr_lt_self_of_ge`** (`DecodingOrders.lean`, proved unconditionally without stage hypotheses), **`not_exists_nonneg_pa_sinr_lt_self_of_ge`**, and **`not_exists_nonneg_pa_zeta_one`** (`Counterexamples.lean`).

### Sharp Amended Statement (`DecodingOrders.lean`)

- **`exists_pa_sinr_lt_self_iff`** (and **`exists_pa_dataRate_lt_self_iff`**, **`exists_isPhysicalNoma_sinr_lt_self_iff`**): Under $m < n$, $(D\,m)^{-1}(n) < (D\,n)^{-1}(n)$, strictly antitone positive channel power gains, $0 \le \zeta \le 1$, and $0 < \rho_t$, a positive normalized power allocation achieving $\gamma^o_{nm} < \gamma^o_{nn}$ exists if and only if
  $$\frac{1}{\rho_t |h_n|^2} - \frac{1}{\rho_t |h_m|^2} < 1 - \zeta.$$

## 3. Section 4.1 (`Letter_Round3.tex`, line 173, `arXiv:2103.16478v1`)

### Statement Discrepancy

Line 173 of `Letter_Round3.tex` (`arXiv:2103.16478v1`) introduces the complement $\mathcal{O}$ of $\mathcal{L}$ inside $\mathcal{S}$ with two literal overstatements:

1. **Definition of $\mathcal{O}$**: Line 173 defines $\mathcal{O}$ as the secure decoding orders in $\mathcal{S}$ in which *no* user decodes its own data at the last stage, while asserting $\mathcal{L} \cup \mathcal{O} = \mathcal{S}$. However, in every secure order $D \in \mathcal{S}$ for $N \ge 1$, the strongest user $U_1$ (`0`) necessarily decodes itself at the final stage (`isSecureDecodingOrder_apply_last_zero`), so the literal set of secure orders with no last-stage self-decoding user is empty for all $N \ge 1$, and $\mathcal{L} \cup \mathcal{O} \ne \mathcal{S}$ for all $N \ge 3$ (matching the paper's counts $|\mathcal{L}| = 8 < 12 = |\mathcal{S}|$ for $N = 3$ and $1296 < 3036$ for $N = 4$). The intended set is the complement $\mathcal{S} \setminus \mathcal{L}$ of secure orders in which *not every* user decodes itself last (`nonFavourableDecodingOrderSet`).
2. **Pairwise dominance between $\mathcal{O} = \mathcal{S} \setminus \mathcal{L}$ and $\mathcal{L}$**: Line 173 states that the achievable secrecy rate at each user is smaller in orders of $\mathcal{O}$ than in orders of $\mathcal{L}$. On $\mathcal{S} \setminus \mathcal{L}$, an arbitrary pair $(D_{\mathcal{O}} \in \mathcal{S} \setminus \mathcal{L}, D_{\mathcal{L}} \in \mathcal{L})$ need not satisfy $R^o_{sn}(D_{\mathcal{O}}) \le R^o_{sn}(D_{\mathcal{L}})$ for every user because changing the eavesdroppers' columns can increase interference on user $n$'s signal.

### Machine-Checked Counterexamples (`Counterexamples.lean`)

- **`literalNonFavourableSet_eq_empty`** and **`favourableDecodingOrderSet_union_literal_ne_secure`**: Formalize emptiness of the literal "no user decodes last" subset for all $N \ge 1$ and failure of $\mathcal{L} \cup \mathcal{O}_{\mathrm{lit}} = \mathcal{S}$ for all $N \ge 3$.
- **`sec41CounterexampleNoma`** (`IsPhysicalNoma sec41CounterexampleNoma`) with **`orderNonFavThree ∈ nonFavourableDecodingOrderSet 3`** (`orderNonFavThree_mem_nonFavourable`) and **`orderFavThree ∈ favourableDecodingOrderSet 3`** (`orderFavThree_mem_favourable`): A three-user system with $h = (5/2, 2, 1)$, $\alpha = (4/5, 1/10, 1/10)$, $P_t = 10$, $\sigma^2 = 1$, $\zeta = 0$. Both decoding orders satisfy constraint `C1` (`∀ n, 0 < C.secrecyRate D n`, proved in `sec41CounterexampleNoma_C1_nonFav` and `sec41CounterexampleNoma_C1_fav`), yet user `2` achieves a strictly higher secrecy rate under `orderNonFavThree ∈ S \ L` than under `orderFavThree ∈ L` (`sec41CounterexampleNoma_secrecyRate_fav_lt_nonFav`).

### Sharp Amended Statements (`FavourableOrders.lean`)

- **Partition repair**: `nonFavourableDecodingOrderSet N := secureDecodingOrderSet N \ favourableDecodingOrderSet N` yields exact disjointness (`disjoint_favourableDecodingOrderSet_nonFavourableDecodingOrderSet`) and partition `L ∪ (S \ L) = S` (`favourableDecodingOrderSet_union_nonFavourableDecodingOrderSet`).
- **Projection dominance (`secrecyRate_le_toLastStageOrder`)**: Shifting every user's self-decoding stage to the final position via `toLastStageOrder D ∈ L` (preserving the relative decoding order of all other users in each column) simultaneously increases or preserves every user's secrecy rate.
- **Equivalence of `OP` (`optimalMinSecrecyRateOn_favourable_eq_secure`, `optimalMinSecrecyRateOn_nonFavourable_le_favourable`)**: Consequently, the optimal objective value of `OP` over `L` equals that over `S` and dominates the optimal value over `S \ L`.
