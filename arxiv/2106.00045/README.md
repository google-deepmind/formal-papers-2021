# Existence Results for a Generalized Fractional Boundary Value Problem in $b$-Metric Space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Faouzi Haddouchi, *Existence results for a generalized fractional
boundary value problem in $b$-metric space* (`arXiv:2106.00045v1`).

## Source & Attribution

- **Title**: *Existence results for a generalized fractional boundary value problem in $b$-metric space*
- **Author(s)**: Faouzi Haddouchi
- **Copyright**: Copyright © 2021 Faouzi Haddouchi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.00045 (`arXiv:2106.00045v1`); arXiv math.CA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All formal results from Sections 2–4 of `arXiv:2106.00045v1` are formalized in Lean with standard
Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s or external axioms.
Two source-statement nuances in `main.tex` (`arXiv:2106.00045v1`)
are accompanied by explicit compiling counterexamples and repaired statements:

1. **Integer-order fractional derivative convention (``, `main.tex:119–126,134–143`)**:
   Definition `` sets $n = \lfloor \alpha \rfloor + 1$ without additional regularity
   on $u$ beyond $u \in C(a, b) \cap L(a, b)$. Whenever $\alpha \in \mathbb{N}_+$ is an integer
   (such as $\alpha = 3 \in (2, 3]$, which lies in the paper's standing range $2 < \alpha \le 3$),
   $n = 4$ introduces a fourth kernel term $(\varphi(t) - \varphi(a))^{-1} \notin L^1(a, b)$
   when $c_4 \neq 0$, whereas Lemma `` (`\eqref{eq4}`, line 223) uses three terms
   ($n = 3$) on $2 < \alpha \le 3$. `Papers.arxiv_2106_00045.lemp1_2_counterexample` witnesses
   $\alpha = 3$, $a = 0$, $b = 1$, $\varphi = \mathrm{id}$ (showing $t^{-1} \in C(0, 1) \setminus L^1(0, 1)$
   while $D_{0^+}^{3, \mathrm{id}} 0 = 0$), and the repaired theorems
   `Papers.arxiv_2106_00045.lemp1_2_homogeneous` and `Papers.arxiv_2106_00045.lemp1_2_inversion`
   use $n \ge 1$ with $n - 1 < \alpha \le n$ ($n = \lceil \alpha \rceil$) together with
   $C^{n - 1}[\varphi(a), \varphi(b)] \cap C^n(\varphi(a), \varphi(b))$-regularity of a continuous
   extension of $\widetilde{I}_{a^+}^{n - \alpha, \varphi} u \circ \varphi^{-1}$ (witnessed on the
   singular mode $t^{-1/2}$ by `Papers.arxiv_2106_00045.lemp1_2_witness`).
2. **Nonnegative vs. strictly positive solutions (``, `main.tex:455–474`, and Example 4.1, `main.tex:515–553`)**:
   Under hypothesis `(H3)` ($f \in C([0, 1] \times [0, \infty), [0, \infty))$) and `(i)`–`(iv)`,
   no nonzero condition at $u = 0$ is imposed, so $u \equiv 0$ is a solution whenever
   $f(t, 0) = 0$. In particular, `Papers.arxiv_2106_00045.thmm2_strict_pos_counterexample`
   instantiates $\varphi = \mathrm{id}$, $\alpha = 5 / 2$, $\beta = 0$, $\eta = 1 / 2$,
   $\tau \equiv 1$, $\psi = \mathrm{id}$, $\theta \equiv 0$, $u_0 \equiv 0$, and $f \equiv 0$,
   verifying all hypotheses of `` while proving that $u \equiv 0$ is the unique
   solution on $[0, 1]$; similarly, `Papers.arxiv_2106_00045.ex4_1_unique_zero` proves that
   $u \equiv 0$ is the unique solution for Example 4.1's linear source $f_1(t, u) = c u$.
   Accordingly, `Papers.arxiv_2106_00045.thmm2` and `Papers.arxiv_2106_00045.ex4_1_exists`
   establish existence of nonnegative solutions $u \in C([0, 1], [0, \infty))$, while
   `Papers.arxiv_2106_00045.thmm2_nontrivial_witness` shows strict positivity on $(0, 1)$ when
   $f \equiv 1$.

## Section-to-Module Map

| Source section | Modules / Declarations | Mathematical content |
| :--- | :--- | :--- |
| Section 2.1–2.2 (``–``) | `Papers/arxiv_2106_00045/Preliminaries.lean` | $\varphi$-Riemann–Liouville left-inversion and semigroup laws (`lemp1_1_leftInv`, `lemp1_1_semigroup`, `lemp1_1_semigroup_of_integrableOn`, `lemp1_1_semigroup_ae`), integer-order counterexample (`lemp1_2_counterexample`) and repaired inversion (`lemp1_2_homogeneous`, `lemp1_2_inversion`), $b$-metric Banach and $\gamma$-$\psi$-Geraghty fixed-point theorems (`thmp1_banach`, `thmp2_geraghty`) |
| Section 2.3 (`\eqref{eq3}`, ``) | `Papers/arxiv_2106_00045/Defs.lean` | Shifted scale `phiShift`, boundary determinant `muConst`, ratio `lambdaRatio`, Green's function `greensFun`, `greensFun_eq_sum`, `IsBvpSolution`, and Example 4.1–4.2 data |
| Section 2.3 (``) | `Papers/arxiv_2106_00045/GreensFunction.lean` | Continuity on $[0, 1]^2$ (`lem1_4_continuousOn`), strict positivity on $(0, 1)^2$ (`lem1_4_pos`), nonnegativity (`lem1_4_nonneg`), and upper bounds (`lem1_4_le`, `lem1_4_sSup_le`) |
| Section 2.3 (``) | `Papers/arxiv_2106_00045/BvpHelpers.lean`, `BvpForward.lean`, `BvpEquivalence.lean` | Boundary integral representation (`integral_greensFun_eq_neg_integral_add_c1`), forward BVP verification (`lem1_3_integral_eq_bvp`), nondegenerate witness (`bvp_nondegenerate_witness`), and full equivalence (`lem1_3_iff`) |
| Section 3 (`\eqref{eq3.1}`, ``, ``) | `Papers/arxiv_2106_00045/Operators.lean`, `MainResults.lean` | Integral operators (`bvpOperator`, `bvpNonnegOperator`), Banach existence and uniqueness (`thmm1`), nonnegative-cone existence via $\gamma$-$\psi$-Geraghty (`thmm2`), zero-solution counterexample (`thmm2_strict_pos_counterexample`), and strictly positive witness (`thmm2_nontrivial_witness`) |
| Section 4 (`\eqref{eq4.1}`, `\eqref{eq4.2}`) | `Papers/arxiv_2106_00045/Examples.lean` | Verification of Example 4.1 (`ex4_1_threshold`, `ex4_1_exists`, `ex4_1_unique_zero`) and Example 4.2 (`ex4_2_threshold`, `ex4_2_unique`) |
| Umbrella export | `Papers/arxiv_2106_00045.lean` | Re-exports all modules of the formalization |
