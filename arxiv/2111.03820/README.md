# Distributed Stochastic Proximal Algorithm with Random Reshuffling for Non-Smooth Finite-Sum Optimization (`arXiv:2111.03820v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor statement and proof discrepancies encountered when formalizing Xia Jiang, Xianlin Zeng, Jian Sun, Jie Chen, and Lihua Xie, *Distributed stochastic proximal algorithm with random reshuffling for non-smooth finite-sum optimization* (`arXiv:2111.03820v2`, `TNNLS-2021-P-19414.R1.tex`). Every amended statement is paired with a self-contained, machine-checked counterexample on canonical carriers in `Papers/arxiv_2111_03820/Counterexamples.lean` satisfying the paper's standing assumptions.

Importantly, the main theorem of the paper (`Theorem \ref{con_theo}`, both consensus convergence and the $\mathcal{O}(1/T + 1/\sqrt{T})$ expected objective suboptimality rate) holds **unconditionally** under literal `Assumption \ref{f_assump}` and `Assumption \ref{net_assum}` for all $m \ge 1$ and $n \ge 1$, as formalized in `con_theo_consensus`, `con_theo_rate`, and `con_theo` (`Papers/arxiv_2111_03820/Convergence.lean`).

---

### Item 1: `Lemma \ref{in_V_lem}` (`TNNLS-2021-P-19414.R1.tex`, lines 762–769 and Appendix IV-D, lines 1338–1389)

#### Source statement
Under `Assumption \ref{f_assump}`, the forward per-epoch deviation $\mathcal{V}_t = \sum_{i=0}^{n-1} \|\bar{x}_t^i - \bar{x}_{t+1}\|^2$ satisfies
$$\mathbb{E}[\mathcal{V}_t] \le 24\gamma^2 L n^2 \sum_{i=0}^{n-1} \mathbb{E}[D_{\mathbf{f}_{\pi_t^i}}(x_*, \bar{x}_t^i)] + 3\gamma^2 n^2 \sigma_*^2 + 9\gamma^2 n G_f^2 + 6\gamma^2 n G_\phi^2 + 12 n^3 (\gamma^2 b_{e,t}^2 + \gamma^4 C_0^2) + 4 n \gamma b_{\varepsilon,t},$$
where $\mathbf{f}_i(x) = \frac{1}{m}\sum_{j=1}^m f_{j,i}(x)$ and $\sigma_*^2 = \frac{1}{n}\sum_{i=1}^n \|\nabla \mathbf{f}_i(x_*) - \frac{1}{n}\nabla f(x_*)\|^2$.

#### Three independent discrepancies in `Lemma \ref{in_V_lem}`

1. **Global convexity vs. componentwise convexity in `\eqref{fnablf}` (line 1360):**
   `Assumption \ref{f_assump}` (a) assumes convexity only of the global sum $f(x) = \sum_{i=1}^n \mathbf{f}_i(x)$ and of $\phi(x)$ (lines 524, 517), whereas line 1360 applies the Bregman cocoercivity inequality $\|\nabla \mathbf{f}_i(\bar{x}_t^i) - \nabla \mathbf{f}_i(x_*)\|^2 \le 2 L D_{\mathbf{f}_i}(x_*, \bar{x}_t^i)$ (`\eqref{fnablf}`, line 740) to each individual sample-averaged component $\mathbf{f}_i$. When $\mathbf{f}_i$ is smooth but non-convex while $\sum_i \mathbf{f}_i$ is convex, $D_{\mathbf{f}_i}(x_*, \bar{x}_t^i)$ can take arbitrarily large negative values, making the right-hand side of `Lemma \ref{in_V_lem}` strictly negative while $\mathbb{E}[\mathcal{V}_t] \ge 0$.
   * **Machine-checked counterexample:** `Papers.arxiv_2111_03820.exists_assumption1_not_in_V_lem` and `Papers.arxiv_2111_03820.exists_assumption1_not_in_V_lem_dpgRRMeasure` (`Counterexamples.lean`) construct `nonConvexCosProblem R` ($m = 2, n = 2, d = 1$, $f_{j,0}(x) = \cos x_0$, $f_{j,1}(x) = -\cos x_0$, $\phi = 0$, $L = 1$, $G_\phi = 1$, $G_f = 2$, $x_* = R$) and `trivialTwoAgentNetwork` ($A(t) = \frac{1}{2}\mathbf{1}\mathbf{1}^\top$, $B = 1$, $\eta = 1/4$) satisfying `Assumption1` and `Assumption2` in the genuine multi-agent regime $m \ge 2$ with step size $\gamma = 1/12 \le \sqrt{3}/(6 L n)$, for which the literal right-hand side of `Lemma \ref{in_V_lem}` at $t = 0$ (including the positive multi-agent $b_{e,0}$ and $b_{\varepsilon,0}$ terms) is strictly negative ($< 0 \le \mathbb{E}[\mathcal{V}_0]$).

2. **Missing $n^2$ factor when bounding $\|\nabla f(x_*)\|^2$ in `\eqref{sumnablaf}` (lines 1378–1380):**
   Even when every component $\mathbf{f}_i$ is globally convex, line 1378 obtains
   $$\sum_{k=0}^{n-1} \mathbb{E}\!\left[\left\|\sum_{i=k}^{n-1} \nabla \mathbf{f}_{\pi_t^i}(x_*)\right\|^2\right] = \frac{n(n+1)(2n+1)}{6n^2}\|\nabla f(x_*)\|^2 + \frac{n(n+1)}{6}\sigma_*^2,$$
   and line 1379 bounds the first term by $\frac{3n}{4} G_f^2$. However, $f(x) = \sum_{i=1}^n \mathbf{f}_i(x)$ is a sum (not an average) of $n$ components each bounded in gradient norm by $G_f$, so `Assumption \ref{f_assump}` (d) gives $\|\nabla f(x_*)\| < n G_f$ (`\|\nabla f(x_*)\|^2 < n^2 G_f^2`), yielding $\frac{3 n^3}{4} G_f^2$ (multiplying by $12\gamma^2$ gives $9\gamma^2 n^3 G_f^2$). Alternatively, Fermat's optimality condition $-\nabla f(x_*) \in \partial \phi(x_*)$ combined with `Assumption \ref{f_assump}` (c) gives $\|\nabla f(x_*)\| < G_\phi$, yielding $\frac{3n}{4} G_\phi^2$ (merging into $15\gamma^2 n G_\phi^2$).
   * **Machine-checked counterexample:** `Papers.arxiv_2111_03820.linearAbsProblem_not_sumnablaf_Gf` and `Papers.arxiv_2111_03820.exists_convex_not_sumnablaf_Gf` (`Counterexamples.lean`) evaluate `linearAbsProblem` ($m = 2, n = 2, d = 1$, $f_{j,i}(x) = x_0$, $\phi(x) = 2|x_0|$, $G_f = 11/10$, $G_\phi = 3$, $x_* = 0$), where every component is linear (hence convex), `Assumption1` holds, $\sigma_*^2 = 0$, and the left-hand side of `\eqref{sumnablaf}` equals $5$ while $\frac{3n}{4} G_f^2 + \frac{n^2}{4}\sigma_*^2 = \frac{363}{200} < 5$.

3. **Sample-size guard $n \ge 2$ (`Lemma \ref{xavelem}`, line 1110, and line 1381):**
   Line 1381 explicitly invokes $n \ge 2$ (`n + 1 < 2n` and division by $n - 1$ in `Lemma \ref{xavelem}`). For $n = 1$, $\frac{n(n+1)(2n+1)}{6n^2} = 1 > \frac{3}{4}$.

#### Formalized resolution (`ForwardDeviation.lean`)
* `in_V_lem_exact` proves the exact bound with $9\gamma^2 n \|\nabla f(x_*)\|^2$ under `Assumption1`, `Assumption2`, componentwise convexity of $\mathbf{f}_i$, and $2 \le n$.
* `in_V_lem_repaired_n3` deduces the $9\gamma^2 n^3 G_f^2$ bound via $\|\nabla f(x_*)\| < n G_f$.
* `in_V_lem_repaired_fermat` deduces the $15\gamma^2 n G_\phi^2$ bound (preserving linear $\mathcal{O}(n)$ scaling) via Fermat's rule $\|\nabla f(x_*)\| < G_\phi$.
* `in_V_lem_of_norm_grad_le` recovers the literal $9\gamma^2 n G_f^2 + 6\gamma^2 n G_\phi^2$ expression whenever $\|\nabla f(x_*)\| \le G_f$.

---

### Item 2: Proof of `Lemma \ref{qbound_lemma}` (`TNNLS-2021-P-19414.R1.tex`, lines 1291–1302)

#### Source proof step
The statement of `Lemma \ref{qbound_lemma}` (lines 1255–1260) — that $\sum_{j=1}^m \|x_{j,t}^n\| \le C_q + C_q^1 t + C_q^2 t^2$ for nonnegative constants $C_q, C_q^1, C_q^2$ — is **true**; indeed, direct telescoping of `\eqref{xn}` (`ite_seq_a`) already yields the linear bound with $C_q^2 = 0$ (`qbound_lemma` in `NetworkConsensus.lean`). However, the inductive step written in lines 1291–1302 attempts to dominate the constant term $2 m \Gamma (C_q S_0^\Xi + C_q^1 S_1^\Xi + C_q^2 S_2^\Xi)$ in `\eqref{xtplus}` by $C_q^1 + C_q^2$ via
$$C_q^1 = \frac{2 m \Gamma C_q S_0^\Xi + (2 m \Gamma S_2^\Xi - 1) C_q^2}{2 m \Gamma S_1^\Xi - 1}.$$
Because $\Gamma \Xi \ge 1$ for every $m \ge 2$ and $S_r^\Xi = \sum_{k=1}^\infty k^r \Xi^k \ge \Xi$, one always has $2 m \Gamma S_r^\Xi \ge 4 > 1$ ($r \in \{0, 1, 2\}$). Rearranging $2 m \Gamma (C_q S_0^\Xi + C_q^1 S_1^\Xi + C_q^2 S_2^\Xi) \le C_q^1 + C_q^2$ gives $(2 m \Gamma S_1^\Xi - 1) C_q^1 \le -2 m \Gamma C_q S_0^\Xi - (2 m \Gamma S_2^\Xi - 1) C_q^2 < 0$, which admits no nonnegative solution $C_q^1 \ge 0$ whenever $C_q + C_q^2 > 0$ (the denominator in line 1299 has its sign flipped from $1 - 2 m \Gamma S_1^\Xi$ to $2 m \Gamma S_1^\Xi - 1$).

#### Formalized resolution (`NetworkConsensus.lean` & `Counterexamples.lean`)
* `qbound_lemma` (`NetworkConsensus.lean`) proves `Lemma \ref{qbound_lemma}` directly by telescoping `ite_seq_a` with explicit nonnegative constants (`Cq2 = 0`).
* `qbound_proof_inequality_impossible` and `qbound_proof_denom_pos_and_unsolvable` (`Counterexamples.lean`, witnessed on `trivialTwoAgentNetwork`) verify $2 m \Gamma S_1^\Xi > 1$ and the unsolvability of the line 1292–1302 constant-term comparison for $C_q^1 \ge 0$.

---

### Item 3: Minor Notation and Step-Size Notes in `Theorem \ref{con_theo}` (`Convergence.lean`)

1. **Lower bound $F_*$ vs. optimal value $F(x_*)$:** `Assumption \ref{f_assump}` (e) (line 533) introduces $F_* \in \mathbb{R}$ as a lower bound on $F$ alongside an optimal solution $x_*$, whereas the proof of `Theorem \ref{con_theo}` (lines 799, 848, 853) uses $F_* = f_* + \phi_* = F(x_*) = \min_{x \in \mathbb{R}^d} F(x)$. In `Convergence.lean`, `con_theo_rate` and `con_theo` state the $\mathcal{O}(1/T + 1/\sqrt{T})$ suboptimality rate directly against the minimum value `P.objective P.xStar`, and `con_theo_rate_of_eq_FStar` specializes immediately when `P.FStar = P.objective P.xStar`.
2. **Step-size constant at $T = 1$ in the Bregman route:** `Theorem \ref{con_theo}` (line 640) allows $\gamma = M/\sqrt{T}$ with $M \le \sqrt{6}/(6 L n)$, whereas line 820 (`\eqref{dfsub}`) invokes $1 - 12\gamma^2 L^2 n^2 \ge 0$ (i.e. $\gamma \le \sqrt{3}/(6 L n)$). Notice that for every $T \ge 2$, $M \le \sqrt{6}/(6 L n)$ automatically implies $\gamma = M/\sqrt{T} \le M/\sqrt{2} \le \sqrt{3}/(6 L n)$! Thus both the unconditional direct proof (`con_theo_rate`, valid for all $T \ge 1$) and the Section IV-C Bregman variance-reduced proof (`con_theo_rate_via_bregman`, valid for all $T \ge 2$ and hence asymptotically as $T \to \infty$) hold under the theorem's literal constant $M \le \sqrt{6}/(6 L n)$.

## Source & Attribution

- **Title**: *Distributed stochastic proximal algorithm with random reshuffling for non-smooth finite-sum optimization*
- **Author(s)**: Xia Jiang, Xianlin Zeng, Jian Sun, Jie Chen, Lihua Xie
- **Copyright**: Copyright © 2021 Xia Jiang, Xianlin Zeng, Jian Sun, Jie Chen, Lihua Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.03820 (`arXiv:2111.03820v2`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview and Scope

This directory formalizes the mathematical definitions, algorithm, intermediate lemmas, propositions, main convergence theorem, and concrete logistic-regression example of `arXiv:2111.03820v2` (`TNNLS-2021-P-19414.R1.tex`) in Lean 4 inside `namespace Papers.arxiv_2111_03820`.

* **Axioms**: Every declaration is verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems.
* **Canonical carriers**: Decision variables live in `EuclideanSpace ℝ (Fin d)`; proximal operators and $\varepsilon$-subdifferentials use `TauCeti.proximalMap`, `TauCeti.subdifferential`, and `TauCeti.epsSubdifferential`; smoothness, Bregman divergences, logistic loss, and $\ell_1$ regularization use `TauCeti.HasLipschitzGrad`, `bregmanDivergence`, `Real.softplus`, and `EuclideanSpace.l1Norm`; time-varying doubly stochastic communication graphs use `doublyStochastic ℝ (Fin m)`, `Matrix.transitionProd`, `Matrix.timeVaryingTransition`, `Matrix.dobrushinCoeff`, and `Matrix.spanSeminorm`; and independent uniform random reshuffling across epochs is modeled on the infinite product probability space `dpgRRMeasure n = Measure.infinitePi (fun _ ↦ (ProbabilityTheory.uniformPermPMF n).toMeasure)`.
* **Simulation section**: Section V of the source reports empirical dataset benchmarks (`a9a`, `w8a`) and running-time tables; its mathematical optimization problem (`\eqref{black_box}` and `Example 1`, distributed binary logistic regression with $\ell_1$ regularization over a periodically time-varying multi-agent graph) is formalized and proved to satisfy all standing assumptions in `ExampleWitness.lean` and instantiated end-to-end in `Convergence.lean`.
* **Statement discrepancies**: Minor discrepancies in `Lemma \ref{in_V_lem}` (componentwise vs. global convexity, missing $n^2$ factor in `\eqref{sumnablaf}`, and $n \ge 2$) and in the inductive algebra of `Lemma \ref{qbound_lemma}` are documented in `## Formalization Notes` with machine-checked multi-agent (`m = 2`) counterexamples in `Counterexamples.lean`. Notably, `Theorem \ref{con_theo}` (both consensus convergence and the $\mathcal{O}(1/T + 1/\sqrt{T})$ expected suboptimality rate) holds unconditionally under literal `Assumption1` and `Assumption2` for all $m \ge 1, n \ge 1$, and is also proved via the paper's Section IV-C Bregman variance-reduced route under componentwise convexity and $n \ge 2$.

---

## Module Map & Source Correspondence

| Module | Contents & Source Correspondence (`TNNLS-2021-P-19414.R1.tex`) |
|:--- |:--- |
| `Papers/arxiv_2111_03820.lean` | Top-level umbrella re-exporting all modules of the formalization. |
| `Papers/arxiv_2111_03820/Defs.lean` | `\eqref{part_phi}`, `\eqref{prox_ope}`, `Proposition \ref{prox_proposition}` (`prox_nonexpansive_ereal`, `prox_nonexpansive`), `\eqref{inprox_def}` (`inexactProx`, `inexactProxReal`), `\eqref{opti_pro}` (`FiniteSumProblem`), `Assumption \ref{f_assump}` (`Assumption1` + automatic continuity of convex $\phi$ on $\mathbb{R}^d$ and Fermat optimality at $x_*$), `Assumption \ref{net_assum}` (`TimeVaryingNetwork`, `Assumption2`), `Algorithm \ref{pg_rr_algo}` (`innerIterates`, `commMatrix`, `consensusVec`, `outerIterates`, `avgOutput`), and `dpgRRMeasure`. |
| `Papers/arxiv_2111_03820/AppendixLemmas.lean` | `Lemma \ref{pk_lemma}` (`pk_lemma_witness`, `pk_lemma`), `Lemma \ref{poly_lemma}` & `\eqref{kn_poly}` (`polyGeoSum`, `poly_lemma`), `Lemma \ref{xavelem}` & `\eqref{sumnablaf}` (`permSampleMean`, `xavelem_mean`, `xavelem_var`, `xavelem_pmf`, `xavelem_tail_sum_sq`), and `Lemma \ref{usseq}` (`usseq`). |
| `Papers/arxiv_2111_03820/NetworkConsensus.lean` | Nedić–Ozdaglar Proposition 1 in paper parameters $\Gamma, \Xi$ (`netGamma`, `netXi`, `abs_commMatrix_sub_inv_le`, `norm_epochConsensus_sub_mean_le`), `Proposition \ref{aver_up}` (`aver_up`), `Lemma \ref{ite_seq}` (`ite_seq_a`, `ite_seq_b`, `ite_seq_c`), `Lemma \ref{qbound_lemma}` (`qbound_lemma`), and `Proposition \ref{e_sum_pro}` (`seqBe`, `seqBeps`, `seqBsqrtEps`, `e_sum_pro`, plus uniform-in-$\gamma$ finite-horizon sum bounds). |
| `Papers/arxiv_2111_03820/ForwardDeviation.lean` | Finite-horizon Bochner integrability and expectation bridge on `dpgRRMeasure` (`integrable_of_depends_on_prefix`, `integral_eval_dpgRRMeasure`), optimal gradient variance `optGradVar` and component Bregman identities (`\eqref{fnablf}`, `\eqref{inabx}`, `\eqref{df}`), and exact/repaired `Lemma \ref{in_V_lem}` (`in_V_lem_exact`, `in_V_lem_repaired_n3`, `in_V_lem_repaired_fermat`, `in_V_lem_of_norm_grad_le`). |
| `Papers/arxiv_2111_03820/Counterexamples.lean` | Self-contained multi-agent (`m = 2`) counterexamples refuting literal `Lemma \ref{in_V_lem}` under literal `Assumption \ref{f_assump}` (`exists_assumption1_not_in_V_lem`, `exists_assumption1_not_in_V_lem_dpgRRMeasure`), refuting `\eqref{sumnablaf}` under componentwise convexity (`exists_convex_not_sumnablaf_Gf`), and proving unsolvability of the sign-flipped inductive inequality in the proof of `Lemma \ref{qbound_lemma}` (`qbound_proof_denom_pos_and_unsolvable`). |
| `Papers/arxiv_2111_03820/ExampleWitness.lean` | Intended-domain non-vacuity witness formalizing `Example 1` and `\eqref{black_box}` (`example1Problem` built on `Real.softplus` and `EuclideanSpace.l1Norm`, `example1Network` built on `Matrix.lazyPeriodicFinThree`, `example1_intended_domain_witness`). |
| `Papers/arxiv_2111_03820/Convergence.lean` | `Theorem \ref{con_theo}` part (1) (`con_theo_consensus`, `con_theo_consensus_stepSize`) and part (2) unconditionally under literal `Assumption1` and `Assumption2` (`con_theo_rate`, `con_theo`, `con_theo_rate_of_eq_FStar`), the Section IV-C Bregman variance-reduced proof route (`con_theo_bregman_explicit_bound`, `con_theo_rate_via_bregman`), and end-to-end instantiation on Example 1 (`example1_convergence`). |
