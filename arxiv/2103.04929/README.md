# Banach Convolution Modules of Group Algebras on Covariant Functions of Characters of Normal Subgroups (`arXiv:2103.04929v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arash Ghaani Farashahi's paper on Banach convolution modules of $L^1(G)$ acting on covariant function spaces $L^p_\xi(G, N)$ attached to continuous characters of closed normal subgroups, together with explicit applications to general semidirect products, abstract Weyl–Heisenberg groups, and Heisenberg groups.

## Formalization Notes

Every discrepancy listed below pertains to the compiled source `main.tex` (`arXiv:2103.04929v1`, submitted `2021-03-08`).

### 1. Compact normal subgroup norm scaling (`Proposition `, `main.tex:255–260`)

- **Source location**: `main.tex` lines `255–260` (`Proposition `, equation `` in `arXiv:2103.04929v1`).
- **Note**: Equation `` writes
  $$\|\psi\|_{(p)} = \lambda_N(N)^{1/p} \|\psi\|_{L^p(G)},$$
  with exponent $+1/p$ rather than $-1/p$. In the paper's own proof immediately following (`main.tex:271`), Weil's formula derives $\|\psi\|_{L^p(G)}^p = \lambda_N(N)\|\psi\|_{(p)}^p$, which gives $\|\psi\|_{(p)} = \lambda_N(N)^{-1/p}\|\psi\|_{L^p(G)}$. Thus the printed statement fails whenever $\lambda_N(N) \neq 1$ and $\psi \neq 0$.
- **Compiling Lean counterexample**: `Papers.arxiv_2103_04929.counterexample_NC_norm_p` in `Papers/arxiv_2103_04929/CovariantSpaces.lean`, constructed on the non-abelian locally compact group `G = Multiplicative ℝ × GL (Fin 2) (ZMod 2)` modulo the non-abelian compact normal subgroup `N = {1} × GL (Fin 2) (ZMod 2)` equipped with counting Haar measure ($\lambda_N(N) = 6$), at $p = 1$ and trivial character $\xi = 1$, exhibiting a nonzero $\psi \in \mathcal{C}_1(G, N)$ with $\|\psi\|_{(1)} \neq 6 \|\psi\|_{L^1(G)}$.
- **Formalized statement**: `Papers.arxiv_2103_04929.prop_NC_norm_p_rpow` and `Papers.arxiv_2103_04929.prop_NC_norm_p` (`\|\psi\|_{(p)} = \lambda_N(N)^{-1/p} \|\psi\|_{L^p(G)}`) in `Papers/arxiv_2103_04929/CovariantSpaces.lean`.

### 2. Cyclic Weyl–Heisenberg convolution for $N = \widehat{L} \times \mathbb{T}$ (Example 6, `main.tex:632–638`)

- **Source location**: `main.tex` lines `632–638` (Section 5.1.2, Example 6, `arXiv:2103.04929v1`).
- **Note**: Comparing the specialization for $L = \mathbb{Z}_M$ and $\xi = \chi_{k, n}$ at line `636` with the general formula `` (`main.tex:618`), there are two slips:
  1. The denominator phase in the prefactor is printed as $e^{2\pi i n m k / M}$ (using $k$) rather than $e^{2\pi i n m \ell / M}$ (from $\omega_\ell(m)^n$).
  2. Inside the double sum, $\psi(m - m', \ell - \ell', 1)$ is written together with the already-factored character phase $e^{-2\pi i \ell'(k - nm)/M}$, instead of $\psi(m - m', 0, 1)$, thereby double-counting the $\widehat{L}$-covariance factor.
- **Compiling Lean counterexample**: `Papers.arxiv_2103_04929.counterexample_weylHeisenberg_LT_zmod_literal` in `Papers/arxiv_2103_04929/WeylHeisenbergExamples.lean`, constructed on `WeylHeisenberg (ZModMult 2)` ($M = 2$, $k = 1$, $n = 0$, $m = 0$, $\ell = 0$, $z = 1$), exhibiting $f \in C_c$ and nonzero $\psi \in \mathcal{C}_{\chi_{1, 0}}$ for which the true convolution $(f \ast \psi)(0, 0, 1) = -1$ whereas the literal right-hand side of line `636` evaluates to $+1$.
- **Formalized statement**: `Papers.arxiv_2103_04929.example_weylHeisenberg_LT_zmod` (with prefactor denominator $e^{2\pi i n m \ell / M}$ and $\psi(m - m', 0, 1)$) and `Papers.arxiv_2103_04929.example_weylHeisenberg_LT_zmod_shifted` (unreduced shifted-frequency form with $\psi(m - m', \ell - \ell', 1)$) in `Papers/arxiv_2103_04929/WeylHeisenbergExamples.lean`.

### 3. Heisenberg group $L^p$ norm exponent for $N = \mathbb{R}^{d+1}$ (`main.tex:673–676`)

- **Source location**: `main.tex` lines `673–676` (Section 5.2.2, Case $N = \mathbb{R}^{d+1}$, `arXiv:2103.04929v1`).
- **Note**: Line `675` displays
  $$\|\psi\|_{(p)}^p = \int_{\mathbb{R}^d} |\psi(\mathbf{x}, \mathbf{0}, 0)| \, \mathrm{d}\mathbf{x},$$
  omitting the exponent $p$ inside the integrand (contrast the general semidirect formula at line `520`, the Weyl–Heisenberg formula at line `608`, and the $N = \mathbb{R}$ Heisenberg formula at line `656`). For $p \neq 1$ and general nonzero $\psi$, homogeneity under scalar multiplication gives $\|\lambda \psi\|_{(p)}^p = |\lambda|^p \|\psi\|_{(p)}^p \neq |\lambda| \int_{\mathbb{R}^d} |\psi(\mathbf{x}, \mathbf{0}, 0)|\,\mathrm{d}\mathbf{x}$.
- **Compiling Lean counterexample**: `Papers.arxiv_2103_04929.counterexample_heisenberg_top_lp_norm_missing_exp` in `Papers/arxiv_2103_04929/Heisenberg.lean` ($d = 1$, $p = 2$, $z = 0$, $\nu = 1$, exhibiting nonzero $\psi \in \mathcal{C}_{\mathbf{e}_{0,1}}(\mathbb{H}^1, \mathbb{R}^2)$ with $\|\psi\|_{(2)}^2 \neq \int_{\mathbb{R}} |\psi(x, 0, 0)|\,\mathrm{d}x$).
- **Formalized statement**: `Papers.arxiv_2103_04929.eq_heisenberg_top_lp_norm` (`\|\psi\|_{(p)}^p = \int_{\mathbb{R}^d} |\psi(\mathbf{x}, \mathbf{0}, 0)|^p \, \mathrm{d}\mathbf{x}`) in `Papers/arxiv_2103_04929/Heisenberg.lean`.

## Source & Attribution

- **Title**: *Banach Convolution Modules of Group Algebras on Covariant Functions of Characters of Normal Subgroups*
- **Author(s)**: Arash Ghaani Farashahi
- **Copyright**: Copyright © 2021 Arash Ghaani Farashahi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.04929 (`arXiv:2103.04929v1`, submitted 2021-03-08); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, propositions, theorems, corollaries, remarks, and concrete examples across Sections 2–5 of `main.tex` (`arXiv:2103.04929v1`, lines 1–745) are formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero unproved axioms, zero external megatheorems, and zero `sorry` placeholders.

Three mathematical discrepancies discovered in `arXiv:2103.04929v1` (`` at line 258, Example 6 at line 636, and the dropped exponent $p$ in the norm formula at line 675) are refuted on concrete intended-domain carriers and repaired in `## Formalization Notes`. Minor source typos (`d\lambda_G(x)` for `d\lambda_G(y)` at line 284, and `n \in \mathbb{N}` at line 601 versus `n \in \mathbb{Z}` at lines 599 and 621) are formalized with their intended mathematical types.

## Section-to-Module Map

| Source Section | Main Topics & Results | Lean Module(s) |
|:--- |:--- |:--- |
| Upstream prerequisites | Normal-quotient Weil integration, local nullity / `L^1` transfer, semidirect Haar measure & quotient factorization | `PaperLib.MeasureTheory.Group.{NormalQuotientWeil,NormalQuotientL1,SemidirectHaar}` |
| Section 2 (`main.tex:178–218`) | Convolution on $C_c(G)$ and $L^1(G) * L^p(G) \to L^p(G)$, quotient homomorphism $T_N : L^1(G) \to L^1(G/N)$, character covariance `` | `CovariantSpaces.lean`, `ConvolutionAction.lean`, `BanachModule.lean` |
| Section 3 (`main.tex:219–278`) | Spaces $\mathcal{C}_c(G\mid N)$ and $\mathcal{C}_\xi(G, N)$, surjection $T_\xi : C_c(G) \to \mathcal{C}_\xi(G, N)$, norm $\Vert \cdot \Vert_{(p)}$, Remark `` / ``, amended Proposition `` + counterexample | `CovariantSpaces.lean` |
| Section 4, Part 1 (`main.tex:279–347`) | Module action $f \ast_G \psi$, Theorem ``, associativity & left module laws, Remarks `` & ``, Minkowski $L^p$ inequality & normed module corollary | `ConvolutionAction.lean` |
| Section 4, Part 2 (`main.tex:349–471`) | Banach completion $L^p_\xi(G, N)$, Remarks `` & ``, function realization ``, contractive surjection $T_\xi : L^1(G) \to L^1_\xi(G, N)$, Theorem `` (intertwined with `MeasureTheory.Lp.convolutionL`), l.a.e. formula ``, module homomorphism property of $T_\xi$, Remarks `` | `BanachCompletion.lean`, `CovariantRealization.lean`, `TwistOperatorL1.lean`, `BanachModule.lean` |
| Section 5 (`main.tex:473–546`) | Semidirect products $H \ltimes_\theta K$, action modulus factorization & normalized quotient Haar measure, semidirect covariance ``, norm & convolution ``, Proposition `` | `SemidirectCovariant.lean` |
| Section 5.1 (`main.tex:549–638`) | Abstract Weyl–Heisenberg groups $\mathbb{W}(L)$ for $N = \mathbb{T}$ and $N = \widehat{L} \times \mathbb{T}$, character exhaustion, formulas `` & ``, Examples 1–6 ($L = \mathbb{R}^d, \mathbb{Z}^d, \mathbb{Z}_M$) + Example 6 literal counterexample | `WeylHeisenberg.lean`, `WeylHeisenbergExamples.lean` |
| Section 5.2 (`main.tex:640–685`) | Heisenberg groups $\mathbb{H}^d$ for $N = \mathbb{R}$ and $N = \mathbb{R}^{d+1}$, covariance `` & ``, $L^p$ norms & triple-integral convolutions + witness & `L675` counterexample | `Heisenberg.lean` |
