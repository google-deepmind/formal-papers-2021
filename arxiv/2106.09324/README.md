# Solving the Bose-Hubbard model in new ways (`arXiv:2106.09324v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. P. Sowa and J. Fransson, *Solving the Bose-Hubbard model in new ways*, [`arXiv:2106.09324v3`](https://arxiv.org/abs/2106.09324), *Quantum* **6**, 728 (2022).

## Formalization Notes

Source file: `Bose-Hubbard_NT_Quanta_onecolumn.tex` (*Solving the Bose-Hubbard model in new ways*, A. P. Sowa and J. Fransson, `arXiv:2106.09324v3`, *Quantum* **6**, 728 (2022)).

The following mathematical discrepancies, refutations, and domain/quantization clarifications arise in the compiled LaTeX source under the paper's standing assumptions. Each entry records the formalized counterexamples or clarification theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Empty spectral interval when $t < 0$ (Section 2.2, Eq. (12), line 187; Section 3 preamble, line 250)

- **Source statement**: States that the spectrum of the single-particle restriction $\mathcal{H}|_{\mathbb{H}_{\mathrm{SP}}^{\odot 1}}$ (and the limiting spectral closure of the $\pi(N) \times \pi(N)$ single-particle submatrices) is the closed interval $[-\mu - 2t, -\mu + 2t]$.
- **Note**: Whenever $t < 0$ (in particular, at the Figure 1 parameters $\mu = 0$, $t = -0.1$), $-\mu - 2t > -\mu + 2t$, so the printed interval $[-\mu - 2t, -\mu + 2t]$ is empty, whereas $-\mu$ (and the full symmetric band) lies in the spectrum.
- **Formalized counterexamples**:
  - `toep_printed_Icc_empty_of_neg` (`Papers/arxiv_2106_09324/BoseHubbardSectors.lean`): `t < 0 → Set.Icc (-μ - 2 * t) (-μ + 2 * t) = ∅`.
  - `neg_mu_mem_spectrum_bhOnKParticle_one` (`Papers/arxiv_2106_09324/BoseHubbardSectors.lean`): `((-μ : ℝ) : ℂ) ∈ spectrum ℂ (bhOnKParticle U μ t 1)`.
  - `toep_counterexample_neg_t` (`Papers/arxiv_2106_09324/BoseHubbardSectors.lean`): witnesses both emptiness of the printed interval and $0 \in \sigma(\mathcal{H}|_{\mathbb{H}_{\mathrm{SP}}^{\odot 1}})$ at $\mu = 0, t = -1/10$.
- **Exact repair**:
  - `spectrum_bhOnKParticle_one`: `spectrum ℂ (bhOnKParticle U μ t 1) = Complex.ofReal '' Set.Icc (-μ - 2 * |t|) (-μ + 2 * |t|)`.
  - `bhCore_approx_eigenfunction`, `bhOnKParticle_one_approx_eigenfunction`: approximate eigenfunctions in $k = 1$ for every $\lambda \in [-\mu - 2|t|, -\mu + 2|t|]$.
  - `spectrum_real_piSubMatrix`, `dense_piSubMatrix_eigenvalues` (`Papers/arxiv_2106_09324/FiniteTruncation.lean`): exact finite eigenvalues and density in $[-\mu - 2|t|, -\mu + 2|t|]$.

---

### 2. Row sparsity lower bound (Section 2.3, line 240)

- **Source statement**: States unconditionally that row $n$ of the Bose-Hubbard matrix has at least $\omega(n) + 1$ and at most $2\omega(n) + 1$ nonzero entries (where $\omega(n)$ is the number of distinct prime factors of $n$).
- **Note**: The upper bound $\le 2\omega(n) + 1$ holds unconditionally, but the lower bound $\omega(n) + 1$ fails unconditionally at $n = 1$ (the vacuum row is identically zero, giving $0 < \omega(1) + 1 = 1$) and fails at $n = 2$ when $\mu = 0$ (where the diagonal entry $H_{2,2} = 0$, leaving only $H_{2,3} = -t$ for $t \ne 0$, i.e., $1 < \omega(2) + 1 = 2$). It also fails generally whenever $t = 0$ (at most $1$ entry) or $H_{n,n} = 0$ with $2 \mid n$ and $\omega(n) = 1$ (since even rows have $2\omega(n) - 1$ nonzero off-diagonal entries rather than $2\omega(n)$).
- **Formalized counterexamples**:
  - `rowSupport_one_eq_empty` (`Papers/arxiv_2106_09324/BoseHubbardMatrix.lean`): `rowSupport U μ t 1 = ∅`.
  - `rowSupport_two_mu_zero` (`Papers/arxiv_2106_09324/BoseHubbardMatrix.lean`): `t ≠ 0 → rowSupport U 0 t 2 = {3}`.
- **Exact repair**:
  - `rowSupport_card_le`: `(rowSupport U μ t m).card ≤ 2 * distinctOmega m + 1` unconditionally.
  - `rowSupport_card_eq_of_ne_zero`: exact count (`2 * distinctOmega m` if $2 \mid m$, else `2 * distinctOmega m + 1`) when $t \ne 0$ and `bhEntry U μ t m m ≠ 0`.
  - `rowSupport_card_ge_of_ne_zero`: `distinctOmega m + 1 ≤ (rowSupport U μ t m).card` under $m \ge 2$, $t \ne 0$, and $H_{m,m} \ne 0$.
  - `bhTruncNNZ_le_sum_distinctOmega`, `isBigO_bhTruncNNZ`: $O(N \log \log N)$ total nonzero count bound in $F_N$.

---

### 3. Strict vs. non-strict prime bound in $F_N \cap \mathbb{H}_{\mathrm{SP}}^{\odot 1}$ (Section 3 preamble, line 246)

- **Source statement**: Writes $\{\delta_p : p < N\}$ for the basis of the single-particle truncated subspace $F_N \cap \mathbb{H}_{\mathrm{SP}}^{\odot 1}$ while stating that its dimension is $\pi(N)$ (the number of primes $\le N$).
- **Note**: Whenever $N$ is prime, $\{\delta_p : p < N\}$ has cardinality $\pi(N) - 1 < \pi(N) = \dim(F_N \cap \mathbb{H}_{\mathrm{SP}}^{\odot 1})$. In particular, at $N = 2$ there are $0$ primes strictly less than $2$, whereas $\dim(F_2 \cap \mathbb{H}_{\mathrm{SP}}^{\odot 1}) = 1$.
- **Formalized counterexamples**:
  - `primes_lt_card_lt_finrank_truncOneParticleCore` (`Papers/arxiv_2106_09324/FiniteTruncation.lean`): for prime $N$, `(Nat.primesBelow N).card = Nat.primeCounting N - 1` and `(Nat.primesBelow N).card < Module.finrank ℂ (truncOneParticleCore N)`.
  - `primesBelow_two_card_lt_finrank_truncOneParticleCore` (`Papers/arxiv_2106_09324/FiniteTruncation.lean`): `(Nat.primesBelow 2).card = 0 ∧ Module.finrank ℂ (truncOneParticleCore 2) = 1`.
- **Exact repair**:
  - `finrank_truncOneParticleCore`, `finrank_truncOneParticleSpace`: exact dimension `Nat.primeCounting N` with basis $\{\delta_p : p \le N\}$.
  - `piSubMatrix_eq_tridiagToeplitz`: $\pi(N) \times \pi(N)$ tridiagonal Toeplitz submatrix over primes $p \le N$.

---

### 4. Global $C^\infty$ smoothness of finite-system $\log Z(\mu, t)$ (Abstract; Section 1; Section 3.2, Eq. (17) and Fig. 3; Section 6)

- **Source statement**: Claims in the Abstract, Introduction, Section 3.2 (Eq. (17) and Figure 3), and Summary that the discrete Laplacian of $\log Z(\mu, t)$ for the $150 \times 150$ truncation at $U = 10$, $\beta = 10$ detects singularities of $\log Z(\mu, t)$, providing a "rigorous computer assisted proof of quantum phase transitions in finite systems."
- **Note**: For every finite truncation size $N > 0$ and all finite $U, \beta \in \mathbb{R}$, the grand canonical partition function $Z_N(U, \mu, t, \beta) = \mathrm{trace}\,\exp(-\beta(\mathcal{H}|_{F_N} - \mu\hat{N}|_{F_N}))$ is strictly positive and smooth, so $(\mu, t) \mapsto \log Z_N(U, \mu, t, \beta)$ is globally $C^\infty$ on $\mathbb{R}^2$. In particular, at $N = 150$, $U = 10$, $\beta = 10$, $\log Z(\mu, t)$ has no mathematical singularities; the creases highlighted by the 5-point discrete Laplacian filter in Figure 3 are smooth, sharply peaked finite-size/finite-temperature crossover ridges rather than non-analyticities.
- **Formalized refutation and analysis**:
  - `grandCanonicalZ_pos` (`Papers/arxiv_2106_09324/FiniteTruncation.lean`): strict positivity $0 < Z_N(U, \mu, t, \beta)$ for all $N > 0$ and $U, \mu, t, \beta \in \mathbb{R}$.
  - `contDiff_grandCanonicalZ`, `contDiff_grandCanonicalZ_mu_t`, `contDiff_log_grandCanonicalZ`, `contDiff_log_grandCanonicalZ_mu_t` (`Papers/arxiv_2106_09324/FiniteTruncation.lean`): proves that for every finite $N > 0$ and all finite $U, \beta \in \mathbb{R}$, $(\mu, t) \mapsto \log Z_N(U, \mu, t, \beta)$ (as well as $Z_N$ itself) is globally $C^\infty$ on $\mathbb{R}^2$.
  - `isBigO_discreteLaplacian5_log_grandCanonicalZ`, `tendsto_discreteLaplacian5_log_grandCanonicalZ` (`Papers/arxiv_2106_09324/FiniteTruncation.lean`): $O(h^2)$ convergence of the 5-point discrete Laplacian filter to the smooth analytic Laplacian $\Delta \log Z_N(\mu, t)$.

---

### 5. Alternating Fourier transform sign conventions (Section 4.1, Eqs. (20), (22), (23), (24); Section 4.3, Eq. (35))

- **Source statement**: Defines $\hat{f}(\chi) = \sum_{w} f(w) \chi(w)^*$ in Eq. (20) (line 346), and later writes $\hat{f}(\vec{\mu}) = \sum_{\vec{a}} f(\vec{a}) \exp(2\pi i \vec{a}\cdot\vec{\mu})$ in Eq. (24) (line 385). It then states the multiplication rule (Eq. (22), line 354) as $\hat{g}(\chi) = \chi(u^{-1})\hat{f}(\chi)$ for $g(w) = f(uw)$, the shift rule (Eq. (23), line 362) as $g(\vec{\mu}) = \hat{f}(\vec{\mu}-\vec{\nu}) \leftrightarrow g(w) = \chi_{\vec{\nu}}(w) f(w)$, the flow multiplier $\exp(-2\pi i \tau \vec{a}\cdot\vec{\nu})$ at line 500 under $\vec{\mu} \mapsto \vec{\mu} - \tau\vec{\nu}$, and Eq. (35) (line 505) with $\prod_p p^{i a_p(n)\theta_p\tau}$ for the same flow.
- **Note**: Eq. (20) (conjugate characters $\chi(w)^*$) and Eq. (24) (direct characters $\chi(w)$) are inverse Fourier conventions differing by $\chi \mapsto \chi^{-1}$:
  - Eq. (22) and line 500 ($\exp(-2\pi i \tau \vec{a}\cdot\vec{\nu})$) match the direct convention (Eq. (24)), under which $\vec{\mu} \mapsto \vec{\mu} - \tau\vec{\nu}$ intertwines $\sigma_\tau^\dagger$ rather than $\sigma_\tau$.
  - Eq. (23) and Eq. (35) (line 505, positive exponent $+i a_p(n)\theta_p\tau$) match the conjugate convention (Eq. (20)).
  Under either single convention, the line-500 multiplier and line-505 multiplier are conjugates rather than equal (giving $-i \ne i$ at $\nu_2 = 1/4, \tau = 1, n = 2$).
- **Formalized counterexample**:
  - `flow_sign_discrepancy_counterexample` (`Papers/arxiv_2106_09324/UnitaryFlow.lean`): for $\nu_2 = 1/4$, $\theta_p = 2\pi \nu_p / \log p$, $\tau = 1$, and $n = 2$, `flowDualTorusTheta θ 1 = flowDualTorus ν 1`, the direct-convention (Eq. (24)) translated coefficient is `-Complex.I`, the conjugate-convention / `unitaryFlowTheta` coefficient is `Complex.I`, and `-Complex.I ≠ Complex.I`.
- **Exact repair**: Both unitary equivalences `fourierPosRatEquiv` (Eq. (24)) and `fourierTransformConj` (Eq. (20)) are formalized in `Papers/arxiv_2106_09324/PositiveRationalsFourier.lean` together with exact intertwining identities:
  - `fourierPosRat_mulTranslate`, `fourierTransformConj_mulTranslate`
  - `leftTranslateLp_fourierPosRatEquiv_symm`, `leftTranslateLp_inv_fourierPosRatEquiv_symm`, `leftTranslateLp_fourierTransformConj_symm`
  - `heckeSubspaceEquivArithmetic_unitaryFlow_inv`, `fourierPosRatEquiv_symm_leftTranslateLp_flow`, `fourierTransformConj_symm_leftTranslateLp_arith` (`Papers/arxiv_2106_09324/UnitaryFlow.lean`).

---

### 6. Swapped prefactors in Kastrup function-space action (Section 4.2, Eq. (33), lines 485–486)

- **Source statement**: After defining $K_{+,p}\,\delta_{\vec{a}} = (a_p + 1)\,\delta_{\vec{a} + e_p}$ and $K_{-,p}\,\delta_{\vec{a}} = a_p\,\delta_{\vec{a} - e_p}$ on the left-hand side of Eq. (33) (lines 485–486, with $w$ identified with $n \in \mathbb{N}_+$ at line 489, giving $K_{+,p}\delta_n = (a_p(n)+1)\delta_{np}$ and $K_{-,p}\delta_n = a_p(n)\delta_{n/p}$), writes for $f = \sum_{w \in \mathbb{N}_+} f(w)\delta_w$:
  $$K_{+,p}[f](w) = (a_p(w) + 1)\,f(w/p), \qquad K_{-,p}[f](w) = a_p(w)\,f(wp).$$
- **Note**: Shifting the summation index $w = np$ in $K_{+,p}$ gives prefactor $a_p(w/p) + 1 = a_p(w)$ (supported on $p \mid w$), and shifting $w = n/p$ in $K_{-,p}$ gives prefactor $a_p(wp) = a_p(w) + 1$; thus the printed prefactors are swapped.
- **Formalized counterexamples**:
  - `kastrupPlusCore_single_one_apply_prime` (`Papers/arxiv_2106_09324/KastrupModel.lean`): `kastrupPlusCore p (Finsupp.single 1 1) (p : ℕ+) = 1`, whereas the printed prefactor gives `(primeMult p p + 1) * 1 = 2`.
  - `kastrupMinusCore_single_prime_apply_one` (`Papers/arxiv_2106_09324/KastrupModel.lean`): `kastrupMinusCore p (Finsupp.single (p : ℕ+) 1) 1 = 1`, whereas the printed prefactor gives `primeMult p 1 * 1 = 0`.
- **Exact repair**:
  - `kastrupPlusCore_apply`: `kastrupPlusCore p f m = if h : (p : ℕ) ∣ (m : ℕ) then (primeMult p m : ℂ) * f (divPrime m p h) else 0`.
  - `kastrupMinusCore_apply`: `kastrupMinusCore p f m = ((primeMult p m : ℂ) + 1) * f (m * (p : ℕ+))`.

---

### 7. $\mathfrak{su}(2)$ spin commutators vs. Kastrup's $\mathfrak{su}(1,1)$ commutators (Section 5, line 526; Section 4.2, Eq. (30))

- **Source statement**: States in Section 5 (line 526) that the spin-operator $\mathfrak{su}(2)$ commutation relations $[S_i, S_j] = i\epsilon_{ijk} S_k$ are "captured in" Eq. (30).
- **Note**: Eq. (30) gives the Kastrup operators' $\mathfrak{su}(1,1)$ commutation relations $[K_0, K_1] = i K_2$, $[K_0, K_2] = -i K_1$, $[K_1, K_2] = -i K_0$, which have the opposite sign in the $[K_1, K_2]$ commutator compared to the compact $\mathfrak{su}(2)$ spin algebra $[S_x, S_y] = +i S_z$. Consequently, the two real Lie algebras are non-isomorphic and have opposite-sign quadratic Casimir eigenvalues: $S_x^2 + S_y^2 + S_z^2 = S(S+1) > 0$ on the finite-dimensional spin-$S$ physical subspace versus $K_0^2 - K_1^2 - K_2^2 = -\frac{1}{4}$ on the infinite-dimensional Hardy space. The true connection is the structural analogy between the Holstein-Primakoff transform (Eqs. (37a)–(37c)) and the inverse Kastrup reconstruction (Eq. (38)).
- **Formalized comparison and refutation**:
  - `hp_su2_vs_kastrup_su11` (`Papers/arxiv_2106_09324/SpinChainMapping.lean`): directly contrasts the $\mathfrak{su}(2)$ bracket $[S_x, S_y] = +i S_z$ on `hpPhysicalSubspace M` against Kastrup's $\mathfrak{su}(1,1)$ bracket $[K_1, K_2] = -i K_0$.
  - `hpCasimir_on`, `kastrup_casimir` (`Papers/arxiv_2106_09324/SpinChainMapping.lean`): proves $S_x^2 + S_y^2 + S_z^2 = S(S+1)\,\mathrm{id}$ on `hpPhysicalSubspace M` versus $K_0^2 - K_1^2 - K_2^2 = -\frac{1}{4}\,\mathrm{id}$ on `HardyCore`.
  - `hp_vs_kastrup_inverse_bridge` (`Papers/arxiv_2106_09324/SpinChainMapping.lean`): formalizes the structural inverse Holstein-Primakoff relation of Eq. (38).

---

### 8. Half-integer quantization and physical subspace restriction for the Holstein-Primakoff representation (Section 5, Eqs. (37a)–(37c))

- **Source statement**: Writes the Holstein-Primakoff relations in Eqs. (37a)–(37c) ($S^z = S - \hat{N}$, $S^+ = \sqrt{2S(1 - \hat{N}/(2S))}\,\hat{a}$, $S^- = \hat{a}^\dagger \sqrt{2S(1 - \hat{N}/(2S))}$) for an unspecified spin amplitude $S$ without stating quantization or domain restrictions.
- **Note**: For the square root $\sqrt{2S - \hat{N}}$ to remain real and for $S^x, S^y, S^z$ to preserve the state space and satisfy the $\mathfrak{su}(2)$ commutation relations and Casimir identity, one requires half-integer spin quantization $2S = M \in \mathbb{N}_+$ and restriction to the $(M+1)$-dimensional physical subspace $\hat{N} \le M$ (`hpPhysicalSubspace M`), on which $S^-$ annihilates the top state $|M\rangle$ and all spin operators leave the subspace invariant.
- **Formalized domain and representation theorems**:
  - `hpPhysicalSubspace` (`Papers/arxiv_2106_09324/SpinChainMapping.lean`): defines the $(M+1)$-dimensional physical subspace spanned by $\{\delta_n : n \le M\}$ for $2S = M \in \mathbb{N}_+$.
  - `hpSz_mem_hpPhysicalSubspace`, `hpSPlus_mem_hpPhysicalSubspace`, `hpSMinus_mem_hpPhysicalSubspace`, `hpSx_mem_hpPhysicalSubspace`, `hpSy_mem_hpPhysicalSubspace`, `hpSMinus_single_top` (`Papers/arxiv_2106_09324/SpinChainMapping.lean`): invariance of `hpPhysicalSubspace M` under all spin operators and annihilation of the top occupation state $|M\rangle$ by $S^-$.
  - `hpSPlus_hpSMinus_comm_on`, `hpSx_hpSy_comm_on`, `hpSy_hpSz_comm_on`, `hpSz_hpSx_comm_on`, `hpCasimir_on` (`Papers/arxiv_2106_09324/SpinChainMapping.lean`): exact $\mathfrak{su}(2)$ commutation relations and Casimir identity on `hpPhysicalSubspace M`.

---

### 9. Intermediate single-ion anisotropy factor of 2 and open-chain boundary terms (Section 5, Eq. (39), lines 570–607, especially line 575)

- **Source statement**: Expanding the single-ion anisotropy term $-D \sum_m (S_m^z)^2$ via $S_m^z = S - \hat{N}_m$ writes $2D(N_m - N_m^2/S)$ at line 575 (after factoring out $-S$ and dropping constants), and groups $\sum_{m>0} (N_m + N_{m+1}) = 2 \sum_{m>0} N_m$ across bonds $m > 0$ into the Bose-Hubbard Hamiltonian with parameters $U = -2(J + D)$, $\mu = -(2S - 1)(J + D)$, $t = SJ$.
- **Note**:
  1. The anisotropy expansion satisfies $(D(S - N_m)^2 - D S^2)/(-S) = 2D N_m - D N_m^2 / S$, not $2D(N_m - N_m^2 / S)$ (a spurious factor of $2$ on $N_m^2 / S$; the combined expression at line 584 has the correct coefficient $D/S$).
  2. For a finite open chain of $L$ sites (or the half-line $m \ge 1$), $\sum_{m=0}^{L-2} (N_{p_m} + N_{p_{m+1}}) = 2 \sum_{m=0}^{L-1} N_{p_m} - (N_{p_0} + N_{p_{L-1}})$ and $\sum_{m=0}^{L-2} (N_{p_m}^2 + N_{p_{m+1}}^2) = 2 \sum_{m=0}^{L-1} N_{p_m}^2 - (N_{p_0}^2 + N_{p_{L-1}}^2)$, so matching the Bose-Hubbard parameters $U = -2(J+D), \mu = -(2S-1)(J+D)$ leaves edge terms $-S J (\hat{N}_{p_0} + \hat{N}_{p_{L-1}}) + \frac{J}{2}(\hat{N}_{p_0}^2 + \hat{N}_{p_{L-1}}^2)$ unless periodic boundary conditions are imposed.
- **Formalized counterexamples**:
  - `spin_anisotropy_line575_erratum` (`Papers/arxiv_2106_09324/SpinChainMapping.lean`): scalar identity and strict inequality at $n = 1$ for any $S \ne 0, D \ne 0$.
  - `spin_anisotropy_line575_operator_erratum` (`Papers/arxiv_2106_09324/SpinChainMapping.lean`): operator counterexample on `ArithmeticCore` evaluated at $\delta_p$.
- **Exact repair**:
  - `spinQuarticPeriodicCore_eq_expanded`, `spinQuarticPeriodicCore_eq_line584`: exact algebraic identity matching line 584 for $S \ne 0$ (and unconditionally).
  - `spinQuarticPeriodicCore_eq_bhPeriodicCore`, `spinQuarticPeriodicCore_apply_of_uniform`: exact Bose-Hubbard reduction plus gradient residual under periodic boundary conditions, plus `mottState_is_uniform` witnessing uniform Mott states annihilated by the gradient term.
  - `spinQuarticOpenCore_boundary_correction`: exact open-chain identity explicitly retaining the boundary corrections $-SJ(\hat{N}_{p_0} + \hat{N}_{p_{L-1}}) + \frac{J}{2}(\hat{N}_{p_0}^2 + \hat{N}_{p_{L-1}}^2)$ and the gradient residual.

## Source & Attribution

- **Title**: *Solving the Bose-Hubbard model in new ways*
- **Author(s)**: A. P. Sowa, J. Fransson
- **Copyright**: Copyright © 2021 A. P. Sowa, J. Fransson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.09324 (`arXiv:2106.09324v3`); DOI: https://doi.org/10.22331/q-2022-06-02-728; Quantum 6, 728 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source**: `Bose-Hubbard_NT_Quanta_onecolumn.tex` (`arXiv:2106.09324v3`).
- **Mathematical scope**: All mathematical definitions, operator constructions, algebraic identities, spectral analyses, harmonic-analytic equivalences, unitary flow invariances, spin-chain reductions, finite-truncation trace/partition-function results, and discrete Laplacian convergence theorems in Sections 1–5 are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Figures 1–3 of the source paper are numerical plot visualizations of the finite-truncation single-particle spectrum, $\log Z$ / $\Delta \log Z$, and unitary flow matrix magnitudes; the underlying mathematical objects, spectral density, smoothness, Laplacian consistency, and magnitude/trace invariances are formalized, whereas numerical plotting itself is non-theorem visualization.
- **Formalization notes**: Nine source discrepancies, refutations, and domain/quantization clarifications uncovered during formalization—all accompanied by compiling Lean theorems and exact repairs—are documented in `## Formalization Notes`.

## Module Map

### `Papers.arxiv_2106_09324`

- [`Papers/arxiv_2106_09324/FockSpace.lean`](Papers/arxiv_2106_09324/FockSpace.lean) (Section 2 preamble & 2.1) — $\ell_2(\mathbb{N}_+)$ (`ArithmeticHilbert`) and finitely supported dense core (`ArithmeticCore`), unitary equivalence with the symmetric-algebra bosonic Fock space (`fockHilbertEquiv`), mode creation/annihilation operators (`createCore`, `annihilCore`), canonical commutation relations (`annihilCore_createCore_comm`), mode/total number operators (`numberCore`, `totalNumberCore`), $k$-particle sectors (`kParticleSpace`, `kParticleCore`), and two-site evaluations.
- [`Papers/arxiv_2106_09324/BoseHubbardHamiltonian.lean`](Papers/arxiv_2106_09324/BoseHubbardHamiltonian.lean) (Section 1 & 2.2–2.3) — number-theoretic Bose-Hubbard Hamiltonian `bhCore` = `orderCore` − `t • hopCore`, formal symmetry (`inner_coreToHilbert_bhCore`), particle-number conservation (`bhCore_commute_totalNumberCore`), and $k$-particle invariance (`bhCore_mem_kParticleCore`).
- [`Papers/arxiv_2106_09324/BoseHubbardMatrix.lean`](Papers/arxiv_2106_09324/BoseHubbardMatrix.lean) (Subsections 2.2–2.3) — explicit hopping table (`hopCore_apply_one` .. `hopCore_apply_eight`), matrix entries (`bhEntry`, `bhEntry_symm`, `bhEntry_nthPrime`), row sparsity upper bound (`rowSupport_card_le`), exact sparsity formula and sharp lower bound (`rowSupport_card_eq_of_ne_zero`, `rowSupport_card_ge_of_ne_zero`), vacuum/zero-diagonal counterexamples (`rowSupport_one_eq_empty`, `rowSupport_two_mu_zero`), and $O(N \log \log N)$ nonzero count asymptotics (`isBigO_bhTruncNNZ`).
- [`Papers/arxiv_2106_09324/BoseHubbardSectors.lean`](Papers/arxiv_2106_09324/BoseHubbardSectors.lean) (Subsection 2.2) — bounded $k$-particle sector operators (`bhOnKParticle`), single-particle Toeplitz conjugation (`bhOnKParticle_one_conj`), exact spectrum `Complex.ofReal '' Set.Icc (-μ - 2 * |t|) (-μ + 2 * |t|)` (`spectrum_bhOnKParticle_one`), approximate eigenfunctions (`bhCore_approx_eigenfunction`), and negative-$t$ interval counterexamples (`toep_printed_Icc_empty_of_neg`, `toep_counterexample_neg_t`).
- [`Papers/arxiv_2106_09324/PositiveRationalsFourier.lean`](Papers/arxiv_2106_09324/PositiveRationalsFourier.lean) (Subsection 4.1) — positive rationals $\mathbb{Q}_+$ (`Units.posSubgroup ℚ`), dual infinite torus $\widehat{\mathbb{Q}}_+ = (\text{Nat.Primes} \to \text{Circle})$ with Haar probability measure `dVecMu`, Pontryagin dual identifications, unitary Fourier equivalence `fourierPosRatEquiv` (and conjugate convention `fourierTransformConj`), multiplication/translation identities, and non-square-integrability of characters (`not_memℓp_posRatChar`).
- [`Papers/arxiv_2106_09324/KastrupModel.lean`](Papers/arxiv_2106_09324/KastrupModel.lean) (Subsection 4.2) — Hardy-space Kastrup $\mathfrak{su}(1,1)$ model (`kastrupK0`, `kastrupK1`, `kastrupK2`, `kastrupPlus`, `kastrupMinus`), bosonic reconstruction (`hardyAnnihil`, `hardyCreate`), mode-wise Kastrup operators on `ArithmeticCore` (`kastrupZeroCore`, `kastrupPlusCore`, `kastrupMinusCore`), inverse Holstein-Primakoff identities, and Eq. (33) prefactor formalization note witnesses (`kastrupPlusCore_single_one_apply_prime`, `kastrupMinusCore_single_prime_apply_one`).
- [`Papers/arxiv_2106_09324/KastrupFourierEquiv.lean`](Papers/arxiv_2106_09324/KastrupFourierEquiv.lean) (Subsection 4.2) — coprime-fiber and single-mode Hardy embeddings intertwining all seven Kastrup/bosonic operators, multi-prime tensor-product decomposition on `DualTorus`, and Toeplitz realizations via `TauCeti.toeplitz`.
- [`Papers/arxiv_2106_09324/UnitaryFlow.lean`](Papers/arxiv_2106_09324/UnitaryFlow.lean) (Subsections 3.1 & 4.3) — strongly continuous one-parameter unitary flows `unitaryFlow` / `unitaryFlowTheta`, prime/one-particle uniqueness, Hecke subspace invariance (`leftTranslateLp_mem_heckeProductSubspace`), dual realizations under both Fourier conventions (`heckeSubspaceEquivArithmetic_unitaryFlow_inv`, `fourierTransformConj_symm_leftTranslateLp_arith`, `flow_sign_discrepancy_counterexample`), sparsity/magnitude invariance, $k$-particle spectral invariance (`spectrum_bhFlowOnKParticle`), $\langle \hat{N} \rangle$ invariance, and diagonal phase conjugation invariance of $\mathrm{trace}(\exp(-\beta K))$ (`trace_exp_diagPhase_conj`).
- [`Papers/arxiv_2106_09324/SpinChainMapping.lean`](Papers/arxiv_2106_09324/SpinChainMapping.lean) (Section 5) — finite-dimensional spin-$S$ Holstein-Primakoff $\mathfrak{su}(2)$ algebra on `hpPhysicalSubspace M` with Casimir identity (`hpCasimir_on`), comparison with Kastrup's $\mathfrak{su}(1,1)$ (`hp_su2_vs_kastrup_su11`), periodic and open anisotropic spin-chain mappings (`spinQuarticPeriodicCore_eq_bhPeriodicCore`, `spinQuarticOpenCore_boundary_correction`), Mott-state non-vacuity (`mottState_is_uniform`), and the line-575 anisotropy counterexamples (`spin_anisotropy_line575_erratum`, `spin_anisotropy_line575_operator_erratum`).
- [`Papers/arxiv_2106_09324/FiniteTruncation.lean`](Papers/arxiv_2106_09324/FiniteTruncation.lean) (Subsections 2.1, 2.3, & Section 3) — finite truncation $F_N$ (`truncCore`, `truncSpace`), truncated matrices (`bhTruncMatrix`, `numberTruncMatrix`), single-particle restriction $F_N \cap \mathbb{H}_{\mathrm{SP}}^{\odot 1}$ (`piSubMatrix_eq_tridiagToeplitz`, `spectrum_real_piSubMatrix`, `dense_piSubMatrix_eigenvalues`), exact trace formulas (`trace_bhTruncMatrix`, `trace_numberTruncMatrix_eq_tsum`), $C^\infty$ smoothness of `grandCanonicalZ` and `Real.log ∘ grandCanonicalZ`, 5-point discrete Laplacian $O(h^2)$ convergence (`isBigO_discreteLaplacian5_log_grandCanonicalZ`, `tendsto_discreteLaplacian5_log_grandCanonicalZ`), and prime-counting formalization note witnesses (`primes_lt_card_lt_finrank_truncOneParticleCore`, `primesBelow_two_card_lt_finrank_truncOneParticleCore`).

### Supporting `PaperLib` Modules

- `PaperLib.NumberTheory.EulerProduct.OmegaSummatory` — summatory identity $\sum_{n=1}^N \omega(n) = \sum_{p \le N} \lfloor N / p \rfloor$, Mertens comparisons, and $O(N \log \log N)$ average-order asymptotics.
- `PaperLib.Analysis.Toeplitz.TridiagonalOperator` — unilateral shifts and symmetric tridiagonal Toeplitz operators on $\ell^2(\mathbb{N})$, exact spectral interval, and density of finite matrix eigenvalues.
- `PaperLib.Topology.Algebra.PontryaginDual.InfiniteTorusHaar` — Haar probability measure on countable product tori, cylinder-box measure formula, circle angle parametrization, and $L^2$ left-translation unitaries.
- `PaperLib.NumericalAnalysis.FiniteDifference.CenteredStencil` (upstream `PaperLib`) — $O(h^2)$ error estimate for the centered second-order difference stencil.
