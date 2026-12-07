# Convergence Analysis of Projection Method for Variational Inequalities

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Yekini Shehu, Olaniyi S. Iyiola, Xiao-Huan Li, and Qiao-Li Dong
- **Publication**: *Computational and Applied Mathematics* 38, 161 (2019),
  DOI `10.1007/s40314-019-0955-9`
- **arXiv version formalized**: `arXiv:2101.09081v1`

## Source & Attribution

- **Title**: *Convergence Analysis of Projection Method for Variational Inequalities*
- **Author(s)**: Yekini Shehu, Olaniyi S. Iyiola, Xiao-Huan Li, Qiao-Li Dong
- **Copyright**: Copyright © 2021 Yekini Shehu, Olaniyi S. Iyiola, Xiao-Huan Li, Qiao-Li Dong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.09081 (`arXiv:2101.09081v1`); DOI: https://doi.org/10.1007/s40314-019-0955-9; Comp. Appl. Math. 38, 161 (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes `arXiv:2101.09081v1` in Lean 4 inside `namespace Papers.arxiv_2101_09081`
using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
axiom pillars or open-conjecture assumptions:

- All definitions, preliminary lemmas, algorithmic constructions, weak and finite-dimensional strong
  convergence theorems, nonasymptotic $O(1/n)$ convergence-rate bounds, analytical remarks, and the
  Appendix extension to pseudo-monotone sequentially weakly continuous operators (Sections 1–5 and
  Section 8) are formalized in full generality on arbitrary real Hilbert spaces.
- In Section 6 (*Numerical Experiments*), the mathematical operator models, monotonicity and
  continuity properties, unique variational inequality solutions, and convergence guarantees of
  Examples 6.1 and 6.2 are formalized (alongside infinite-dimensional realizations on
  $\ell^2(\mathbb{N})$ with proper closed affine subspaces); the empirical MATLAB `quadprog`
  iteration/CPU-time tables (Tables 1–4) and `.eps` plots (Figures 1–5) are numerical benchmarks
  outside formal theorem scope.
- Three statement discrepancies in `arXiv:2101.09081v1` (ambient vs. relative sublevel sets in
  Lemma 2.4, affine feasibility of Step 1 and Step 4 of Algorithm 1 when $C \subsetneq H$ is a
  proper closed affine subspace, and retaining $\min_{1 \le i \le n}$ in the $\alpha_n = 0$
  specialization of Remark 5.2) are documented below under `## Formalization Notes` with
  counterexamples and repaired theorems.

## Section-to-Module Mapping

| Paper section (`arXiv:2101.09081v1`) | Lean module | Main formalized content |
| :--- | :--- | :--- |
| Section 1 & Section 2 | [`Preliminaries.lean`](Papers/arxiv_2101_09081/Preliminaries.lean) | Definition 1.1 operator classes (`IsLipschitzOperatorOn`, `IsSeqWeaklyContinuous`, `IsUniformContinuousOnBounded`, reusing `GameTheory.IsMonotoneOperatorOn` and `GameTheory.IsPseudoMonotoneOperatorOn`), Stampacchia solution set `GameTheory.viSolSet`, Hilbert metric projection properties, norm identities (Lemma 2.1), Alvarez's inertial convergence lemma (Lemma 2.2), Opial's weak convergence theorem (Lemma 2.3), Lipschitz sublevel distance bounds and counterexample (Lemma 2.4), Pythagorean projection bound (Lemma 2.5), boundedness on bounded sets (Lemma 2.6), and Minty's lemma (Lemma 2.7). |
| Section 3 | [`Algorithm.lean`](Papers/arxiv_2101_09081/Algorithm.lean) | Admissible inertial parameter schedule `IsAdmissibleParamSchedule` and sharp bound $\alpha < 1/3$ (Assumption 3.2), projected residual `viResidual`, finite termination and feasibility of the Armijo backtracking search (`armijoSet_nonempty`, Remark 3.3(c)), affine-feasible and ambient sequences `algSeq` and `rawAlgSeq` (Algorithm 1), separating half-space bounds (Lemma 3.4), and proper-affine counterexample `exists_counterexample_rawAlgSeq_proper_affine`. |
| Section 4 — Step 1, Lemma 4.1 & Lemma 4.2 | [`Boundedness.lean`](Papers/arxiv_2101_09081/Boundedness.lean) | Step 1 ambient-start counterexample `exists_counterexample_armijo_outside_affine`, step-difference summability, limit of $\|x_n - x^*\|$, and iterate boundedness (Lemma 4.1), and vanishing of $\eta_n \|w_n - z_n\|^2$ and $\|w_n - z_n\|$ (Lemma 4.2). |
| Section 4 & Section 8 (Appendix) | [`Convergence.lean`](Papers/arxiv_2101_09081/Convergence.lean) | Optimality of weak sequential cluster points (Lemma 4.3), weak convergence in real Hilbert spaces (Theorem 4.4), norm convergence in finite dimensions (Remark 4.5(b)), and weak convergence for pseudo-monotone sequentially weakly continuous operators (Remark 4.5(c), Appendix Lemma 8.1). |
| Section 5 | [`Rate.lean`](Papers/arxiv_2101_09081/Rate.lean) | Sharp Lyapunov telescoping inequality, nonasymptotic $O(1/n)$ convergence rate for $\min_{1 \le i \le n} \|x_{i+1} - w_i\|^2$ with the exact constant of Theorem 5.1, fixed-point optimality of $x_{n+1} = w_n$, $O(1/\varepsilon)$ iteration complexity, and the running-minimum zero-inertia specialization and last-iterate counterexample `exists_counterexample_zero_inertia_last_iterate` (Remark 5.2). |
| Section 6 & Infinite-Dimensional Realizations | [`Examples.lean`](Papers/arxiv_2101_09081/Examples.lean) | Anti-diagonal skew-symmetric operator and global convergence to $0$ for even dimension $m$ (Example 6.1), Harker–Pang operator and uniqueness of $0$ on polyhedral constraint sets (Example 6.2), and infinite-dimensional realizations on $\ell^2(\mathbb{N})$ (`lp (fun _ : ℕ ↦ ℝ) 2`) with proper closed affine hyperplanes for non-Lipschitz monotone and non-monotone pseudo-monotone operators. |

## Formalization Notes

Three statement discrepancies in `arXiv:2101.09081v1` (`YN_Weak-PseudoVI_012018__1_.tex`)—a repairable domain omission in Lemma 2.4, failure of literal Algorithm 1 Step 1 and Step 4 on proper closed affine subspaces $C \subsetneq H$, and an unrepairable zero-inertia last-iterate claim in Remark 5.2(a)—were identified and documented with explicit standard-Lean-axioms counterexamples and repaired formulations covering all valid downstream results:

1. **Ambient sublevel set vs. subset Lipschitz continuity in Lemma 2.4 (`YN_Weak-PseudoVI_012018__1_.tex:244-251`, `arXiv:2101.09081v1`)**:
   Lemma 2.4 lets $C \subseteq H$ be a nonempty closed convex subset of a real Hilbert space $H$, defines $K := \{x : h(x) \le 0\}$ in the ambient space $H$, assumes $K$ is nonempty and $h : H \to \mathbb{R}$ is $\theta$-Lipschitz continuous on $C$ ($\theta > 0$), and concludes $\mathrm{dist}(x, K) \ge \theta^{-1}\max\{h(x), 0\}$ for all $x \in C$. Because $h$ is unconstrained outside $C$, points in $K \setminus C$ can lie strictly closer to $x \in C$ than $\theta^{-1}\max\{h(x), 0\}$.
   - *Counterexample*: `Papers.arxiv_2101_09081.exists_counterexample_lemma_2_4` (`Preliminaries.lean`) instantiates $H = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`), $C = \{u \mid u_1 = 0\}$, $h(u) = 1 - 4 u_1^2$, $\theta = 1$, and $x = 0 \in C$, where $(0, 1/2) \in K$ yields $\mathrm{dist}(0, K) \le 1/2 < 1 = \theta^{-1}\max\{h(0), 0\}$.
   - *Repaired theorems*: `Papers.arxiv_2101_09081.inv_mul_max_le_infDist_sublevel_on` restricts $K$ to $\{z \in C \mid h(z) \le 0\}$ under $\theta$-Lipschitz continuity on $C$, and `Papers.arxiv_2101_09081.inv_mul_max_le_infDist_sublevel` retains the ambient sublevel set $\{z : H \mid h(z) \le 0\}$ under global $\theta$-Lipschitz continuity on $H$ (which holds for the affine separating functional $h_n(x) = \langle F(y_n), x - y_n\rangle$ in Lemma 4.2).

2. **Affine feasibility in Algorithm 1 Step 1 and Step 4 (`YN_Weak-PseudoVI_012018__1_.tex:293-301, 333, 344-351`, `arXiv:2101.09081v1`)**:
   Assumption 3.1 allows $C$ to be any nonempty closed affine subset of $H$ and $F : C \to H$ to be monotone and uniformly continuous on bounded subsets, while Algorithm 1 initializes $x_0 = x_1 \in H$ in Step 1 and sets $x_{n+1} = P_{C_n}(w_n)$ in Step 4 onto the unconstrained ambient half-space $C_n = \{x : \langle F(y_n), x - y_n\rangle \le 0\}$. Finite termination of the Armijo backtracking line search in Step 3 (Eq. (14), Remark 3.3(c)) relies on Eq. (13) ($\langle F(w), r(w)\rangle \ge \|r(w)\|^2$), which requires $w \in C$. When $C \subsetneq H$ is a proper closed affine subspace, either starting at $x_0 = x_1 \in H \setminus C$ or projecting onto $C_n$ when $F(y_1)$ has a nonzero component orthogonal to $C$'s direction moves iterates outside $C$ and can leave the Armijo set empty despite a nonzero residual.
   - *Counterexamples*: Under all standing hypotheses of Assumptions 3.1 and 3.2 on `EuclideanSpace ℝ (Fin 2)` ($C = \{u \mid u_1 = 0\}$, globally monotone, Lipschitz, sequentially weakly continuous $F$, $0 \in \mathrm{SOL}$, $\alpha_n = 1/5 \in (0, 1)$, $\sigma = 1/2 \in (0, 1)$, $\gamma = 1/2 \in (0, 1)$), `Papers.arxiv_2101_09081.exists_counterexample_armijo_outside_affine` (`Boundedness.lean`) witnesses an empty Armijo set at $n = 1$ for $x_0 \in H \setminus C$, and `Papers.arxiv_2101_09081.exists_counterexample_rawAlgSeq_proper_affine` (`Algorithm.lean`) witnesses $x_0 \in C$ for which `rawAlgSeq` leaves $C$ at $n = 2$ with $r(w_2) \neq 0$ and empty Armijo set.
   - *Repaired formulation*: Initializing $x_0 = x_1 \in C$ and projecting onto $C \cap C_n$ in Step 4 (`Papers.arxiv_2101_09081.algSeq`) preserves feasibility in $C$, depends only on $F|_C$ (`Papers.arxiv_2101_09081.algSeq_congr_on`), proves every convergence and $O(1/n)$ rate result in Sections 3–5 and Section 8, and coincides identically with the literal ambient sequence `Papers.arxiv_2101_09081.rawAlgSeq` when $C = H$ (`Papers.arxiv_2101_09081.algSeq_univ_eq_rawAlgSeq`), for which unconstrained ambient corollaries are also exported.

3. **Zero-inertia last-iterate specialization in Remark 5.2 (`YN_Weak-PseudoVI_012018__1_.tex:839-840`, `arXiv:2101.09081v1`)**:
   The concluding sentence of Remark 5.2 states that when $\alpha_n = 0$ for all $n$, the running minimum $\min_{1 \le i \le n}$ in Theorem 5.1 can be removed by setting $i = n$. Because Step 3 selects iteration-dependent Armijo exponents $m_n$ and Step 4 projects onto iteration-dependent half-spaces $C_n$, $\|x_{n+1} - x_n\|$ need not be non-increasing when $\alpha_n = 0$, so $\|x_{n+1} - w_n\|^2$ at $i = n$ can exceed the right-hand side of Theorem 5.1 even when $C = H$.
   - *Counterexample*: `Papers.arxiv_2101_09081.exists_counterexample_zero_inertia_last_iterate` (`Rate.lean`) instantiates $H = \mathbb{R}$, $C = H$ (`Set.univ`), $F(t) = \min(100 t, \max(1/2, 2 t - 9/10))$, $0 \in \mathrm{SOL}$, $\alpha_n = 0$, $\beta = 1/2$, $\delta = 2$, $\sigma = 1/2$, $\gamma = 1/10$, and $x_0 = 1$ (for both $\alpha = 0$ and $\alpha = 1/100 > 0$), where at $n = 2$ one has $\|x_3 - w_2\|^2 = 484/625 > \mathrm{rateConstant}(\alpha, 0, \beta)\|x_0 - 0\|^2 / 2$.
   - *Repaired theorems*: `Papers.arxiv_2101_09081.inf_norm_algSeq_succ_sub_sq_le_of_zero_inertia` and `Papers.arxiv_2101_09081.inf_norm_algSeq_succ_sub_sq_le_zero_of_pseudoMonotone` (`Rate.lean`) retain the running minimum over $1 \le i \le n$ and establish $\min_{1 \le i \le n} \|x_{i+1} - x_i\|^2 \le \|x_0 - x^*\|^2 / n$ when $\alpha_n = 0$.
