# Lean 4 Formalization of `arXiv:2111.13017v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yi Zhang, Xianzheng Jia, and Gongsheng Li, *Uniqueness in determination
of the fractional order in the TFDE using one measurement* (`arXiv:2111.13017v1`). **Theorem 2**
(`Identification_orders_one-data.tex:283-285`, `arXiv:2111.13017v1`) is false as stated under all
standing and local hypotheses of the paper and is formally refuted
(`Papers.arxiv_2111_13017.not_theorem_two_conditional_uniqueness`, see
[Formalization Notes](#formalization-notes)), while all remaining results (Lemmas 1–4, repaired Lemma 2 and
Corollary 1, the Section 3 forward TFDE verification, Theorem 1, and the closed-form algebraic
identities of Examples 1–2) are formally proved strictly under standard Lean axioms.

## Source & Attribution

- **Title**: *Uniqueness in determination of the fractional order in the TFDE using one measurement*
- **Author(s)**: Yi Zhang, Xianzheng Jia, Gongsheng Li
- **Copyright**: Copyright © 2021 Yi Zhang, Xianzheng Jia, Gongsheng Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.13017 (`arXiv:2111.13017v1`); arXiv math.AP
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations, proofs, repairs, and disproofs in `Papers.arxiv_2111_13017` are verified
strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

During formalization, **Theorem 2** (`Identification_orders_one-data.tex:283-285`,
`arXiv:2111.13017v1`) was found to be false as stated under all standing and local hypotheses of
the paper; it is formally refuted below rather than proved. In addition, minor statement
discrepancies in **Lemma 2** and **Corollary 1** are documented with counterexamples and proved
in sharp repaired form (see [Formalization Notes](#formalization-notes)). All sound results of the paper — Lemma 1,
eq. (2.3), repaired Lemma 2, Lemma 3, Lemma 4, repaired Corollary 1, the Section 3 forward TFDE
verification, **Theorem 1** (local well-posedness), and the closed-form algebraic formulas of
Examples 1 and 2 — are formally proved in full. Figures 1 and 2 in Section 4.3 are numerical
plots of $F(\alpha) - d$ and carry no additional formal theorem statements.

## Module Map

| Module | Contents | Source correspondence |
| :--- | :--- | :--- |
| `Papers/arxiv_2111_13017/Preliminaries.lean` | Gamma ratio limit, digamma series, Lemma 2 disproofs & sharp repairs, Lemma 3 derivative & $C^1$ regularity | §2.1, eq. (2.3), Lemmas 1–3 (`Identification_orders_one-data.tex:79-159`) |
| `Papers/arxiv_2111_13017/NonlinearEq.lean` | Perturbation homeomorphism theorem on $\mathbb{R}^N$ and 1D local homeomorphism disproof & sharp repair | §2.2, Lemma 4, Corollary 1 (`Identification_orders_one-data.tex:160-201`) |
| `Papers/arxiv_2111_13017/ForwardProblem.lean` | Dirichlet eigenpairs, finite-mode $L^2$ orthogonality, Caputo TFDE verification, measurement map & derivative | §3, §4.1 setup, eqs. (3.1)–(3.5), (4.1)–(4.5) (`Identification_orders_one-data.tex:202-273`) |
| `Papers/arxiv_2111_13017/InverseProblem.lean` | Local well-posedness (Theorem 1), Theorem 2 non-vacuity & refutation, Examples 1–2 algebraic identities | §4.1–§4.3, Theorems 1–2, Examples 1–2 (`Identification_orders_one-data.tex:275-355`) |
| `Papers/arxiv_2111_13017.lean` | Root umbrella re-exporting all modules | Full paper (`arXiv:2111.13017v1`) |

## Formalization Notes

This document records mathematical statement discrepancies identified during the Lean 4
formalization of Yi Zhang, Xianzheng Jia, and Gongsheng Li, *Uniqueness in determination of the
fractional order in the TFDE using one measurement* (`arXiv:2111.13017v1`, compiled source
`Identification_orders_one-data.tex`). Every disproof and
counterexample below is verified under standard Lean axioms on canonical carriers satisfying all
standing and local hypotheses of the source preprint.

### 1. Theorem 2 (`Identification_orders_one-data.tex:283-285`, `arXiv:2111.13017v1`) — Refuted

- **Compiled statement**: Assuming the finite-mode initial function (4.2) satisfies
  $f_n \varphi_n(x) \ge 0$ for all $n \in \Sigma_N$ and $x \in \Omega = (0, \pi)$, the
  fractional order $\alpha \in (0, 1)$ is uniquely determined by one measurement
  $u(\alpha)(x_0, t_1)$ whenever $\varphi_n(x_0) \neq 0$ and $t_1 > 0$.
- **Mathematical discrepancy**: The proof (`Identification_orders_one-data.tex:307`) deduces
  strict monotonicity of $F(\alpha) = \sum_{n \in \Sigma_N} f_n \sin(n x_0)
  E_\alpha(-D n^2 t_1^\alpha)$ in the order parameter $\alpha \in (0, 1)$ from monotonicity of
  $z \mapsto E_\alpha(z)$ in the spatial/argument variable $z$. However, for fixed $c > 0$ and
  $t_1 > 0$, the map $\alpha \mapsto E_\alpha(-c t_1^\alpha)$ is not in general monotone or
  injective on $(0, 1)$. Specifically, at $t_1 = 1$,
  $$E_\alpha(-c) = 1 - \frac{c}{\Gamma(\alpha + 1)} + O(c^2),$$
  and because $\Gamma(\alpha + 1)$ attains a strict minimum on $(0, 1)$ (with
  $\Gamma(3/2) = \sqrt{\pi}/2 < 9/10 < 1 = \Gamma(1) = \Gamma(2)$), for $c = 1/100$ the map
  $\alpha \mapsto E_\alpha(-1/100)$ drops below $0.9893$ at $\alpha = 1/2$ while exceeding
  $0.98945$ both near $\alpha = 0^+$ and near $\alpha = 1^-$. By the Intermediate Value Theorem,
  there exist two distinct orders $\alpha_1 < \alpha_2$ in $(0, 1)$ with
  $E_{\alpha_1}(-1/100) = E_{\alpha_2}(-1/100)$.
- **Formal refutation & non-vacuity**:
  - Standing-hypothesis non-vacuity:
    `Papers.arxiv_2111_13017.theorem_two_hypotheses_nonempty` verifies that all standing and
    local hypotheses of Theorem 2 — including $D = 1/100 > 0$, $T = 2 > 0$, $\Sigma = \{1\}$,
    $f(x) = \sin(x) \in L^2(0, \pi)$ satisfying eqs. (4.1)–(4.2), $f_1 \sin(x) \ge 0$ on all of
    $(0, \pi)$, $x_0 = \pi/2 \in (0, \pi)$ with $\sin(x_0) = 1 > 0$, $t_1 = 1 \in (0, T)$, and
    the Caputo TFDE forward problem (3.1)–(3.3) — hold jointly.
  - Concrete counterexample (simultaneously valid at every $x_0 \in (0, \pi)$):
    `Papers.arxiv_2111_13017.theorem_two_counterexample_all_points` proves there exist
    $\alpha_1 < \alpha_2$ in $(0, 1)$ such that $u(\alpha_1)(x_0, 1) = u(\alpha_2)(x_0, 1)$ for
    all $x_0 \in (0, \pi)$, and that $F$ at $x_0 = \pi/2$ is neither injective, nor strictly
    increasing, nor strictly decreasing on $(0, 1)$.
  - Negation of the universally quantified literal statement:
    `Papers.arxiv_2111_13017.not_theorem_two_conditional_uniqueness`.
  - Secondary structural note: `Papers.arxiv_2111_13017.higher_mode_sign_change_on_Ioo` shows
    that for every $n \ge 2$ and $f_n \neq 0$, the product $f_n \sin(n x)$ changes sign on
    $(0, \pi)$, so the literal hypothesis $f_n \varphi_n(x) \ge 0$ for all $x \in (0, \pi)$
    already forces $\Sigma_N \subseteq \{1\}$. The counterexample above satisfies this literal
    hypothesis with $\Sigma_N = \{1\}$.
- **Downstream impact**: None of the remaining numbered results (Lemmas 1–4, Corollary 1,
  Theorem 1, and the algebraic identities of Examples 1–2) depend on Theorem 2.

### 2. Lemma 2 (`Identification_orders_one-data.tex:131-134`, `arXiv:2111.13017v1`) — Repaired

- **Part (i) discrepancy**: The compiled statement claims there exists $c > 0$ such that
  $|E_\alpha(z)| \le c / (1 + |z|)$ for all $\alpha > 0$, omitting both the complex sector
  condition $r \le |\arg z|$ ($\pi \alpha / 2 < r < \min(\pi, \pi \alpha)$) and the upper bound
  $\alpha < 2$. For any $\alpha > 0$ and real $z = x \ge 0$, $E_\alpha(x) \ge 1$, so no such
  global bound holds on $\mathbb{C}$ or $\mathbb{R}$; moreover, at $\alpha = 2$,
  $E_2(-\xi) = \cos(\sqrt{\xi})$ fails to decay as $O(1/(1 + \xi))$ even on the negative real
  axis.
  - Disproofs: `Papers.arxiv_2111_13017.not_mittagLefflerOne_global_bound` and
    `Papers.arxiv_2111_13017.not_mittagLefflerOne_two_neg_bound`.
  - Sharp repairs: `Papers.arxiv_2111_13017.mittagLefflerOne_sectorial_bound` (complex sector)
    and `Papers.arxiv_2111_13017.mittagLefflerOne_neg_bound` (negative real axis for
    $0 < \alpha < 2$).
- **Part (ii) discrepancy**: The compiled statement claims that for real $z$, $E_\alpha(z)$ is
  strictly monotone on $z > 0$ and decreasing on $z < 0$. While $E_\alpha(z)$ is indeed strictly
  increasing on $z \ge 0$ for every $\alpha > 0$, for $0 < \alpha \le 1$ it is strictly
  *increasing* on $z < 0$ (and hence on all of $\mathbb{R}$), whereas $x \mapsto E_\alpha(-x)$
  is strictly decreasing on $x \ge 0$; for $\alpha = 2$, $E_2(z) = \cos(\sqrt{-z})$ is neither
  increasing nor decreasing on $z < 0$.
  - Disproof: `Papers.arxiv_2111_13017.not_antitoneOn_mittagLefflerOne_Iio`.
  - Sharp repairs: `Papers.arxiv_2111_13017.strictMonoOn_mittagLefflerOne_Ici`,
    `Papers.arxiv_2111_13017.strictAntiOn_mittagLefflerOne_neg_Ici`, and
    `Papers.arxiv_2111_13017.strictMono_mittagLefflerOne`.

### 3. Corollary 1 (`Identification_orders_one-data.tex:190-192`, `arXiv:2111.13017v1`) — Repaired

- **Discrepancy**: The compiled statement defines $V_0 = \{x : |x - x_0| \le \delta\}$ "for any
  $\delta > 0$" and concludes that $g(x) = y$ has a unique solution in $V_0$ for $y \in g(V_0)$.
  For $g(x) = x^2$ on $D = (-3, 3)$ at $x_0 = 1$, $g'(1) = 2 \neq 0$, yet $g$ is not injective
  on $V_0 = \overline{B}(1, 3/2) = [-1/2, 5/2] \subset D$. The paper's own proof
  (`Identification_orders_one-data.tex:197`) establishes existence of a sufficiently small
  $\delta > 0$ (and requires $C^1$ continuity of $g'$ near $x_0$ to obtain the two-point bound
  in Lemma 4).
- **Disproof & repair**:
  - Disproof of the literal universal quantifier:
    `Papers.arxiv_2111_13017.not_corollary_one_forall_delta`.
  - Sharp existential repair deduced from Lemma 4:
    `Papers.arxiv_2111_13017.exists_closedBall_homeomorph_of_contDiffOn`.

### Minor Prose Typographical Notes (Non-Blocking)

- Equation (2.1) (`Identification_orders_one-data.tex:82`) writes $\Gamma(z) = \int_0^\infty
  x^z e^{-x}\,dx$ instead of $x^{z-1} e^{-x}$; the formalization uses the canonical Mathlib
  `Real.Gamma` / `Complex.Gamma`.
- Section 4.3.2 (`Identification_orders_one-data.tex:335`) writes $\lambda_3 = 3$ in prose,
  while eq. (4.11) on line 337 uses the correct eigenvalue $\lambda_3 = 3^2 = 9$ (giving
  $D \lambda_3 = 0.05 \times 9 = 0.45$).
