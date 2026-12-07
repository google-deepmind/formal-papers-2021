# Uniqueness for the Fractional Calderón Problem with Quasilocal Perturbations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following four discrepancies were identified in the compiled LaTeX source `MAIN.tex` of Giovanni Covi, *Uniqueness for the Fractional Calderón Problem with Quasilocal Perturbations* (`arXiv:2110.11063v1`). Each entry is accompanied by a compiling Lean 4 counterexample or witness and an amended theorem.

---

### 1. Theorem 2.6 (lines 312--316) and Appendix Eq. `(7)` / line 836

#### Source statement (`MAIN.tex`, lines 312--316, 739--741, 836)

Theorem 2.6 states that for a bounded smooth domain $\Omega \subset \mathbb{R}^n$, $s \in (0, 1)$, open $W \subset \Omega_e$, and $\Psi \in B(L^2(\Omega), L^2(\Omega))$ satisfying condition `(4)` ($0 \notin \Sigma(\Psi)$) and $\|\Psi\|_{B(L^2(\Omega), L^2(\Omega))} \le M$, there exist constants $c, \sigma$ depending on $\Omega, W, n, s, M$ such that
$$\|v\|_{H^{-s}(\Omega)} \le c \, \lvert \log(\|(-\Delta)^s w\|_{H^{-s}(W)}) \rvert^{-\sigma}$$
for all $v \in L^2(\Omega)$ with $\|v\|_{L^2(\Omega)} = 1$, where $w \in \widetilde{H}^s(\Omega)$ solves $(-\Delta)^s w + \Psi w = v$ in $\Omega$. In the Appendix, Eq. `(7)` (lines 739--741) asserts the uniform well-posedness bound $\|w\|_{H^s(\mathbb{R}^n)} \le c_{\Omega, M} \|v\|_{L^2(\Omega)}$ with a constant depending only on $\Omega$ and $M$, and line 836 drops the rescaling factor $E$ via $\lvert \log(\eta/E) \rvert^{-\sigma} \le \lvert \log \eta \rvert^{-\sigma}$ where $\eta := \|(-\Delta)^s w\|_{H^{-s}(W)}$.

#### Note

1. **Missing smallness restriction $\eta < 1$ in Theorem 2.6 (and line 836).**
   The bound $\lvert \log(\eta / E) \rvert^{-\sigma} \le \lvert \log \eta \rvert^{-\sigma}$ for $E \ge 1$ holds only when $0 < \eta < 1$. At $\eta = 1$, $\log \eta = 0$, so the unrescaled modulus $\lvert \log \eta \rvert^{-\sigma}$ is singular (undefined) while $\|v\|_{H^{-s}(\Omega)} > 0$. Moreover, if $1 < \eta \to \infty$ while $\|v\|_{H^{-s}(\Omega)}$ remains fixed and positive, $\lvert \log \eta \rvert^{-\sigma} \to 0$, violating the inequality for every fixed $c, \sigma > 0$.
2. **Non-uniformity of the well-posedness bound in Appendix Eq. `(7)` (lines 739--741).**
   Let $(\varphi_1, \lambda_1)$ be the first Dirichlet eigenpair of $(-\Delta)^s$ on $\Omega$ ($\lambda_1 > 0$, $\|\varphi_1\|_{L^2(\Omega)} = 1$). For every $\varepsilon \in (0, \lambda_1)$, the perturbation $\Psi_\varepsilon := -(\lambda_1 - \varepsilon) \mathrm{Id}_{L^2(\Omega)}$ satisfies $\|\Psi_\varepsilon\| \le \lambda_1 =: M$ and $0 \notin \Sigma(\Psi_\varepsilon)$ (since $(-\Delta)^s + \Psi_\varepsilon$ is strictly coercive on $\widetilde{H}^s(\Omega)$), yet the solution $w_\varepsilon = \varepsilon^{-1} \varphi_1$ to $(-\Delta)^s w_\varepsilon + \Psi_\varepsilon w_\varepsilon = \varphi_1$ satisfies $\|w_\varepsilon\|_{H^s} = \varepsilon^{-1} \|\varphi_1\|_{H^s} \to \infty$ and $\eta_\varepsilon = \varepsilon^{-1} \|(-\Delta)^s \varphi_1\|_{H^{-s}(W)} \to \infty$ as $\varepsilon \to 0^+$.

#### Compiling counterexamples and amended statements

- **Counterexamples** (`Papers/arxiv_2110_11063/LogStability.lean`, standard Lean axioms):
  - `not_uniform_wellPosedness_in_appendix`: on the smooth bounded disjoint balls $\Omega = B_1(0)$ and $W = B_1(3e)$ (`‖e‖ = 1`), constructs the family $\Psi_\varepsilon = -(\lambda_1 - \varepsilon)\mathrm{Id}$ ($\|\Psi_\varepsilon\| \le \lambda_1$, $0 \notin \Sigma(\Psi_\varepsilon)$), giving a counterexample to both Appendix Eq. `(7)` ($\|w_\varepsilon\|_{H^s} \to \infty$) and the $\eta$-unrestricted inequality of Theorem 2.6 in the totalization-free regime $1 < \eta_\varepsilon \to \infty$.
  - `exists_eta_one_singularity_for_theorem_2_6`: on the same smooth disjoint balls $\Omega = B_1(0)$ and $W = B_1(3e)$, constructs a rank-one operator $\Psi \in B(L^2(\Omega), L^2(\Omega))$ satisfying $0 \notin \Sigma(\Psi)$ and a unit source $v \in L^2(\Omega)$ whose solution $w \in \widetilde{H}^s(\Omega)$ attains $\eta = 1$ (so $\log \eta = 0$ and $\lvert \log \eta \rvert^{-\sigma}$ is singular) with $\|v\|_{H^{-s}(\Omega)} > 0$.
- **Amended statements** (`Papers/arxiv_2110_11063/LogStability.lean`):
  - `logStability_perturbed`: once the smallness hypothesis $\eta < 1$ is added (which holds automatically in all applications to Theorems 1.2, 5.1, and 1.3), Theorem 2.6 holds **uniformly** with constants $c(\Omega, W, E, s, M)$ and $\sigma(\Omega, W, E, s)$ independent of the well-posedness constant of $\Psi$, proved by splitting on $\|w\|_{H^s} \le 1$ versus $\|w\|_{H^s} > 1$ in the unperturbed stability bound.
  - `logStability_perturbed_rescaled`: for arbitrary $\eta > 0$, the estimate holds using the rescaled logarithm $(\log(E_0 / \eta))^{-\sigma}$ with $E_0 = \max(1 + M \|w\|_{H^s}, e \eta)$.

---

### 2. Section 7, Example 2 (lines 668--686) and Example 3 (lines 688--689): Quasilocal operators of prescribed decay $\mu$

#### Source statement (`MAIN.tex`, lines 668, 679--681, 688--689)

Example 2 states that for *any* function $\mu \colon \mathbb{R}^+ \to \mathbb{R}^+$ satisfying $\lim_{r \to \infty} \mu(r) = 0$, one can choose a strictly decreasing $\widetilde{\mu} \in C^\infty(\mathbb{R}^+)$ with $0 < \widetilde{\mu}(r) \le \mu(r)$ for all $r > 0$ and thereby construct a quasilocal operator $\Psi \in B(L^2, L^2)$ with decay function $\mu$ that does not have finite propagation. Example 3 applies Example 2 to $\mu(r) = \exp(-(c_M(r) f(r))^{1/\sigma(r)})$ for any $f \colon \mathbb{R}^+ \to \mathbb{R}^+_0$ with $f(r) \to \infty$.

#### Note

A strictly positive, strictly decreasing minorant $0 < \widetilde{\mu} \le \mu$ on $(0, \infty)$ exists if and only if $\inf_{r \in (0, R]} \mu(r) > 0$ for every $R > 0$. When $\liminf_{r \to 0^+} \mu(r) = 0$ (for example, $\mu(r) = r / (1 + r^2)$, which satisfies $\mu(r) > 0$ for all $r > 0$ and $\lim_{r \to \infty} \mu(r) = 0$), every $\mu$-quasilocal operator is forced to be local ($p(\Psi) = 0$): for any $u$ and any test function $\varphi \in C_c^\infty((\mathrm{spt}\, u)^c)$, $\mathrm{spt}\, \varphi$ lies in $N(\mathrm{spt}\, u, r)_e$ for all sufficiently small $r > 0$, so letting $r \to 0^+$ gives $\lvert \langle \Psi u, \varphi \rangle \rvert \le \mu(r) \|u\| \|\varphi\| \to 0$. By the same mechanism, Example 3 inherits the requirement that $f$ be bounded above on every $(0, R]$: if $f(r) = r^{-1} + r$, then $\liminf_{r \to 0^+} \mu(r) = 0$ and every $\mu$-quasilocal operator is local.

#### Compiling counterexamples and amended statements

- **Counterexamples** (`Papers/arxiv_2110_11063/{Examples,Witnesses}.lean`, standard Lean axioms):
  - `erratum2_counterexample_local_of_vanishing_at_zero` and `erratum2_counterexample_l2_local_of_vanishing_at_zero` (`Examples.lean`): for $\mu(r) = r / (1 + r^2)$, proves $\mu(r) > 0$ for all $r > 0$ and $\lim_{r \to \infty} \mu(r) = 0$, while every $\mu$-quasilocal operator in $B(H^s, H^{-s})$ is local (with $p(\Psi) = 0$) and every $L^2$ $\mu$-quasilocal operator has $L^2$-propagation $0$.
  - `example3_counterexample_unbounded_near_zero` (`Witnesses.lean`): for $f(r) = r^{-1} + r$ ($f \ge 0$ on $(0, \infty)$, $f(r) \to \infty$), proves that every operator with decay `example3Decay E s Ω W M f` is local.
- **Sharp repaired characterization** (`Papers/arxiv_2110_11063/Examples.lean`, standard Lean axioms):
  - `exists_quasilocal_not_finitePropagation_of_locally_bounded_below`: assuming $\lim_{r \to \infty} \mu(r) = 0$ and $\forall R > 0,\, \exists c > 0,\, \forall r \in (0, R],\, c \le \mu(r)$, constructs a strictly positive Hilbert--Schmidt operator $\Psi \in B(L^2, L^2)$ of arbitrarily small norm $\|\Psi\| \le M$ that is $\mu$-quasilocal and does not have finite propagation.
  - `exists_quasilocal_not_finitePropagation_iff`, `exists_l2Quasilocal_not_finitePropagation_iff`, and `exists_quasilocal_not_local_iff`: prove that this local positive lower bound on every $(0, R]$ is both necessary and sufficient.
  - `example3_exists_perturbation` and `example3_exists_perturbation_two_sets`: construct non-finite-propagation Example 3 families under local upper boundedness of $f$ on each $(0, R]$ (and unconditionally for $f = \mathrm{id}$ simultaneously on $W_1, W_2$).

---

### 3. Section 7, Example 4 (lines 713--716): Missing squares in the variable-coefficient convolution decay formula

#### Source statement (`MAIN.tex`, lines 713--716)

For $K(x, y) := k_1(x) k_2(x - y)$ with Schwartz functions $k_1, k_2 \in \mathscr{S}(\mathbb{R}^n)$, Example 4 writes
$$\int_{\mathbb{R}^n} \int_{\mathbb{R}^n \setminus B_r(x)} K^2(x, y) \, dy \, dx = \int_{\mathbb{R}^n} k_1^2(x) \int_{\mathbb{R}^n \setminus B_r(x)} k_2^2(x - y) \, dy \, dx = \|k_1\|_{L^2(\mathbb{R}^n)} \|k_2\|_{L^2(\mathbb{R}^n \setminus B_r)},$$
and concludes that the operator $\Psi u(x) = k_1(x)(k_2 \ast u)(x)$ admits the decay function
$$\mu_{\mathrm{lit}}(r) = \bigl(\|k_1\|_{L^2(\mathbb{R}^n)} \|k_2\|_{L^2(\mathbb{R}^n \setminus B_r)}\bigr)^{1/2}.$$

#### Note

The $L^2$ norms on the right-hand side of line 714 are missing their squares: the double integral equals $\|k_1\|_{L^2(\mathbb{R}^n)}^2 \|k_2\|_{L^2(\mathbb{R}^n \setminus B_r)}^2$, whose square root is $\|k_1\|_{L^2(\mathbb{R}^n)} \|k_2\|_{L^2(\mathbb{R}^n \setminus B_r)}$ rather than its square root. Because $\Psi$ scales linearly in $k_1$ whereas $\mu_{\mathrm{lit}}$ scales only as $\|k_1\|_{L^2}^{1/2}$, replacing $k_1$ by $C k_1$ with $C$ sufficiently large violates both the integral identity on line 714 and the quasilocality inequality for $\mu_{\mathrm{lit}}$ on line 716.

#### Compiling counterexamples and amended statements

- **Counterexamples** (`Papers/arxiv_2110_11063/Examples.lean`, standard Lean axioms):
  - `erratum3_counterexample_tail_identity`: for every dimension $n \ge 1$, exhibits Schwartz Gaussians $k_1, k_2 \in \mathscr{S}(\mathbb{R}^n)$ at $r = 1$ for which $\int \int_{\mathbb{R}^n \setminus \overline{B}_1(x)} K^2(x, y)\, dy\, dx \ne \|k_1\|_{L^2(\mathbb{R}^n)} \|k_2\|_{L^2(\mathbb{R}^n \setminus \overline{B}_1)}$.
  - `erratum3_counterexample_unsquared_decay`: for every dimension $n \ge 1$, exhibits Schwartz Gaussians $k_1 = C g, k_2 = g \in \mathscr{S}(\mathbb{R}^n)$ such that the operator $\Psi u = k_1 (k_2 \ast u)$ fails both `IsL2Quasilocal` and `IsQuasilocal` with the un-squared decay function `literalVarConvDecay k₁ k₂`.
- **Amended statements** (`Papers/arxiv_2110_11063/Examples.lean`, standard Lean axioms):
  - `example4_repaired_tail_integral`: proves $\int_{\mathbb{R}^n} \int_{\mathbb{R}^n \setminus \overline{B}_r(x)} (k_1(x) k_2(x - y))^2\, dy\, dx = \bigl(\int_{\mathbb{R}^n} k_1^2\bigr) \bigl(\int_{\mathbb{R}^n \setminus \overline{B}_r(0)} k_2^2\bigr)$.
  - `isL2Quasilocal_varConvOp` and `isQuasilocal_l2OpToHsNegCLM_varConvOp`: prove that $\Psi$ is quasilocal (both in $B(L^2, L^2)$ and in $B(H^s, H^{-s})$) with the repaired decay function `repairedVarConvDecay k₁ k₂ r = ‖k₁‖_{L²} * ‖k₂‖_{L²(B_rᶜ)}`.

---

### 4. Section 5, Theorem 5.1 (lines 521--567): Zero-decay singularity when $\mu(R) = 0$

#### Source statement (`MAIN.tex`, lines 521--524, 537--538, 565--566)

Theorem 5.1 states that for a bounded smooth open set $\Omega \subset \mathbb{R}^n$, an unbounded smooth open set $W \subset \Omega_e$, $s \in (0, 1)$, $M > 0$, an $L^2$-quasilocal perturbation $\Psi \in B(L^2, L^2)$ with $\|\Psi\| \le M$ whose decay function $\mu$ satisfies Eq. `(2)`, and any $v \in \widetilde{H}^s(\Omega)$ and $\varepsilon, \delta \in (0, 1)$, there exist $R_\varepsilon > 0$ and $f_\varepsilon \in H^s_{\overline{W}_{R_\varepsilon}}$ such that
$$\|P_\Psi f_\varepsilon - v\|_{L^2(\Omega)} \le \varepsilon \|v\|_{H^s_{\overline{\Omega}}} \qquad \text{and} \qquad \|f_\varepsilon\|_{H^s_{\overline{W}_{R_\varepsilon}}} \le \mu(R_\varepsilon)^{\delta - 1} \|v\|_{L^2}.$$

#### Note

Because quasilocality permits $\mu(R) = 0$ (for example, $\Psi = 0$ with $\mu \equiv 0$, or any finite-propagation perturbation with $\mu(r) = 0$ for $r > p(\Psi)$), the negative exponent $\delta - 1 \in (-1, 0)$ gives the singular expression $\mu(R_\varepsilon)^{\delta - 1} = 0^{\delta - 1} = +\infty$, and in Steps 3 and 5 of the proof the spectral threshold $N_\varepsilon := \mu(R_\varepsilon)^{1 - \delta} = 0$ cannot be inverted. In Lean's real-valued power `Real.rpow`, totalization sets `0 ^ (δ - 1) = 0`, which would falsely collapse the real-valued control inequality to $\|f_\varepsilon\| \le 0$.

#### Compiling witness and amended statements

- **Witness** (`Papers/arxiv_2110_11063/UcpRunge.lean`, standard Lean axioms):
  - `quantitative_runge_zero_decay_singularity_witness`: takes $\Psi = 0$ and $\mu \equiv 0$, proving `IsL2Quasilocal Ψ μ` and `SatisfiesDecayCondition E s Ω W M μ`, while for every $R > 0$ and $\delta < 1$ both $\mu(R)^{1 - \delta} = 0$ and `(ENNReal.ofReal (μ R)) ^ (δ - 1) = ⊤`.
- **Amended statements** (`Papers/arxiv_2110_11063/UcpRunge.lean`):
  - `quantitative_runge`: formulates Theorem 5.1 unconditionally for $\mu \ge 0$ in `ℝ≥0∞` via `ENNReal.ofReal ‖f‖ ≤ (ENNReal.ofReal (μ R)) ^ (δ - 1) * ENNReal.ofReal ‖v.toLp‖`, which agrees verbatim with the real bound whenever $\mu(R) > 0$ and faithfully encodes $0^{\delta - 1} = +\infty$ when $\mu(R) = 0$ (where $\Psi$ has finite propagation $\le R$ and Proposition 4.5 supplies the approximation).
  - `quantitative_runge_of_eventually_pos`: recovers the exact real-valued bound `‖f‖ ≤ (μ R) ^ (δ - 1) * ‖v.toLp‖` with $0 < \mu(R)$ whenever $\mu$ is eventually strictly positive (`∀ᶠ r in atTop, 0 < μ r`).

## Source & Attribution

- **Title**: *Uniqueness for the Fractional Calderón Problem with Quasilocal Perturbations*
- **Author(s)**: Giovanni Covi
- **Copyright**: Copyright © 2021 Giovanni Covi (`arXiv:2110.11063v1`, submitted 2021-10-21; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.11063 (`arXiv:2110.11063v1`, submitted 2021-10-21; subsequently published in *SIAM Journal on Mathematical Analysis*, DOI: https://doi.org/10.1137/22m1478641)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes Giovanni Covi's *Uniqueness for the Fractional Calderón Problem with Quasilocal Perturbations* (`arXiv:2110.11063v1`, `MAIN.tex`) in Lean 4 on canonical fractional Sobolev (`RealFracSobolev`, `RealBesselSpace`, `tildeSubmodule`, `NegFracSobolev`, `DomainNegFracSobolev`, `ExteriorTraceSpace`), distribution (`𝓓'(Ω ×ˢ Ω, ℝ)`), and Kohn--Nirenberg pseudodifferential (`TauCeti.Symbol`, `TauCeti.quantizeSchwartzValue`) spaces inside `namespace Papers.arxiv_2110_11063`.

### Mathematical Scope

- Sections 2.1--2.2: exteriors, closed neighborhoods, distributional supports, fractional UCP and Poincaré inequality, `B₀(H^s, H^{-s})`, finite propagation, quasilocality, and Lemma 2.5.
- Section 3 and Lemma 6.1: boundedness and Gårding coercivity of `B_Ψ`, Fredholm well-posedness and discrete real Dirichlet spectrum, automatic equivalence of non-resonance for `Ψ` and `Ψ^*`, Poisson operator `P_Ψ`, Dirichlet-to-Neumann maps `Λ_Ψ` with `(Λ_Ψ)^* = Λ_{Ψ^*}`, and the Alessandrini identity.
- Finite-propagation inverse-problem results: Theorem 4.1 (UCP), Proposition 4.5 (Runge approximation), Theorem 1.1 (uniqueness), Remark 6.2 (polar cones, opposite orthants, and smooth unbounded opposite paraboloids), and the finite-propagation case of Corollary 6.3 (Schwartz kernel uniqueness).
- Quasilocal inverse-problem results: perturbed logarithmic stability (Theorem 2.6), quasilocal unique continuation (Theorem 1.2), qualitative and quantitative quasilocal Runge approximation (Proposition 4.6 and Theorem 5.1), quasilocal uniqueness in the Calderón problem (Theorem 1.3), and the quasilocal case of Corollary 6.3, building on the quantitative logarithmic stability estimate for `(-Δ)^s` (Rüland and Salo, *Nonlinear Analysis* **193** (2020), 111529; Grubb, *Advances in Mathematics* **268** (2015), 478--528) in `PaperLib.Analysis.FractionalSobolev.LogStability`.
- Section 7 examples and Section 8 Appendix: Hilbert--Schmidt finite-propagation operators of prescribed propagation `p(Ψ) = R`, non-finite-propagation quasilocal operators, decay-condition perturbations, order-`0` pseudodifferential convolution operators, ball-chain geometry and `h`-optimization estimates, the four entries in `## Formalization Notes`, and joint intended-domain non-vacuity witnesses.

Four minor discrepancies encountered in the compiled source text (`arXiv:2110.11063v1`, `MAIN.tex`)—in Theorem 2.6 / Appendix Eq. `(7)`, Example 2 (and Example 3), Example 4, and Theorem 5.1—are documented with compiling counterexamples or witnesses and sharp amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2110_11063`) |
|:--- |:--- |:--- |
| Sec. 1 & 2.1--2.2 (Defs. 2.3--2.4, Lemmas 2.1, 2.2, 2.5) | [`Quasilocal.lean`](Papers/arxiv_2110_11063/Quasilocal.lean) | `exterior`, `closedNeighborhood`, `hsSupport`, `l2Support`, `ucp_fracLaplacian`, `poincare_fracLaplacian`, `B0Submodule`, `HasFinitePropagation`, `propagation`, `IsQuasilocal`, `IsL2Quasilocal`, `hasFinitePropagation_of_isLocalOp`, `isQuasilocal_of_hasFinitePropagation`, `isQuasilocal_l2OpToHsNegCLM`, `isQuasilocal_opAdjoint`, `opAdjoint_mem_B0Submodule` |
| Sec. 2.3 (Thm. 2.6), Eq. `(2)`, Sec. 8 Appendix, Note 1 | [`LogStability.lean`](Papers/arxiv_2110_11063/LogStability.lean) | `perturbedLogConst`, `perturbedLogExp`, `logStability_perturbed`, `logStability_unperturbed`, `logStability_perturbed_rescaled`, `exteriorShell`, `radialLogConst`, `radialLogExp`, `logStability_perturbed_radial`, `SatisfiesDecayCondition`, `appendix_initial_ball_subset`, `appendix_upward_ball_subset`, `appendix_downward_ball_subset`, `appendix_three_ball_iter`, `appendix_h_optimization`, `exists_eta_one_singularity_for_theorem_2_6`, `not_uniform_wellPosedness_in_appendix` |
| Sec. 3 (Lemmas 3.1--3.2, Prop. 3.3, Cond. `(4)`, Rem. 3.4, Prop. 3.5) & Lemma 6.1 | [`WellPosedness.lean`](Papers/arxiv_2110_11063/WellPosedness.lean) | `perturbationFormCLM`, `norm_perturbationFormCLM_le`, `exists_coercive_perturbationForm`, `dirichletSpectrum`, `ZeroNotDirichletEigenvalue`, `wellposed_of_not_mem_dirichletSpectrum`, `wellposed_sequence`, `zeroNotDirichletEigenvalue_opAdjoint_iff`, `homogSolOp`, `poissonOp`, `dnMap`, `dnMap_adjoint_eq`, `alessandrini_identity` |
| Sec. 4 & 5 (Thm. 4.1, Thm. 1.2, Props. 4.5--4.6, Thm. 5.1), Note 4 | [`UcpRunge.lean`](Papers/arxiv_2110_11063/UcpRunge.lean) | `ucp_finite_propagation`, `ucp_quasilocal`, `dense_rungeSetTilde`, `dense_rungeSetL2`, `quantitative_runge_at_radius`, `quantitative_runge_smooth_at_radius`, `quantitative_runge_of_eventually_pos`, `quantitative_runge`, `quantitative_runge_zero_decay_singularity_witness` |
| Sec. 6 (Thms. 1.1 & 1.3, Rem. 6.2, Cor. 6.3) | [`MainTheorems.lean`](Papers/arxiv_2110_11063/MainTheorems.lean) | `uniqueness_finite_propagation`, `uniqueness_quasilocal`, `polarCone`, `subset_polarCone_comm`, `ge_max_infDist_of_subset_polarCone`, `posParaboloid`, `negParaboloid`, `opSchwartzKernel`, `schwartzKernel_eq_of_finite_propagation`, `schwartzKernel_eq_of_quasilocal`, `ae_eq_of_opSchwartzKernel_eq`, `eqOn_of_opSchwartzKernel_eq` |
| Sec. 7 (Examples 1--4), Formalization notes 2 & 3 | [`Examples.lean`](Papers/arxiv_2110_11063/Examples.lean) | `hilbertSchmidtOp`, `example1_exists_operator`, `exists_quasilocal_not_finitePropagation_of_locally_bounded_below`, `exists_quasilocal_not_finitePropagation_iff`, `example3_exists_perturbation`, `example3_exists_perturbation_two_sets`, `convOp`, `convSymbol`, `quantizeSchwartzValue_convSymbol_eq_conv`, `varConvOp`, `varConvSymbol`, `quantizeSchwartzValue_varConvSymbol_eq`, `isL2Quasilocal_varConvOp`, `erratum2_counterexample_local_of_vanishing_at_zero`, `erratum3_counterexample_tail_identity`, `erratum3_counterexample_unsquared_decay` |
| Joint intended-domain & sharpness witnesses | [`Witnesses.lean`](Papers/arxiv_2110_11063/Witnesses.lean) | `exists_joint_witness_finite_propagation`, `exists_joint_witness_quasilocal`, `example3_counterexample_unbounded_near_zero` |
