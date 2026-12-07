# Relations on Continuities and Boundedness in Intuitionistic Fuzzy Pseudo-Normed Linear Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bivas Dinda, Santanu Kumar Ghosh, and T. K. Samanta, *"Relations on continuities and boundedness in intuitionistic fuzzy pseudo normed linear spaces"* (`arXiv:2102.06519v1`).

## Scope

Every formalizable definition, note, theorem, corollary, repair, and separating counterexample in `main.tex` (`arXiv:2102.06519v1`) is formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

## Module Structure

- **Shared `PaperLib` foundations**:
  - `PaperLib/Analysis/LocallyConvex/PseudoNorm.lean` — universe-polymorphic `PseudoNorm 𝕜 X` carrier over a `NormedField 𝕜` (Schaefer–Wolff F-norms), basic triangle/symmetry/unit-disk contraction API, and standard constructions (`PseudoNorm.ofNorm`, `PseudoNorm.sqrt`, `PseudoNorm.divOneAdd`).
  - `PaperLib/Analysis/LocallyConvex/FuzzyPseudoNorm.lean` — universe-polymorphic `IntuitionisticFuzzyPseudoNorm 𝕜 X` carrier satisfying `(IFP.1)`–`(IFP.15)`, bridge `IntuitionisticFuzzyPseudoNorm.toAIFS` to `IntuitionisticFuzzy.AIFS`, sequence convergence (`IFPNTendsto`) and uniqueness of limits, ascending and descending `α`-pseudo-norms (`alphaPseudoNorm`, `coAlphaPseudoNorm`), level-set recovery (`mem_eq_sSup_alphaPseudoNorm`, `nonMem_eq_sInf_coAlphaPseudoNorm`), and canonical constructions (`ofPseudoNormPair`, `ofPseudoNorm`), covering Section 2 (Definitions 2.1, 2.2, 2.4; Theorems 2.5, 2.6).
- **Paper formalization (`namespace Papers.arxiv_2102_06519`)**:
  - `Papers/arxiv_2102_06519/Continuity.lean` — Note 2.3 (`idempotent_tNorm_eq_min` on `TNorm`, `idempotent_sNorm_eq_max` on `SNorm`), Section 3 definitions (`IsIFCAt`, `IsIFC`, `IsSequentiallyIFCAt`, `IsSequentiallyIFC`, `IsStronglyIFCAt`, `IsStronglyIFC`, `IsWeaklyIFCAt`, `IsWeaklyIFC`), Theorems 3.3, 3.4, 3.6, 3.8, 3.9, 3.11, Corollary 3.13, conditioned converse for Theorem 3.4 (`isIFC_of_isSequentiallyIFC_of_nonMem_imp_mem`), and separating counterexamples for Theorem 2.6 (`exists_ifpn_nonStrict_sSup_ne_mem`), Theorem 3.4 (`exists_linear_sequentiallyIFC_not_isIFC` on `ℕ →₀ ℝ`), and Examples 3.10 & 3.12 (`exists_linear_weaklyIFC_and_sequentiallyIFC_not_isStronglyIFC`).
  - `Papers/arxiv_2102_06519/Boundedness.lean` — Section 4 definitions (`IsStronglyIFB`, `IsWeaklyIFB`, `IsUniformlyIFB`), Theorems 4.3, 4.5, 4.6, 4.9, Corollaries 4.7, 4.8, conditioned converses (`isStronglyIFB_of_isStronglyIFC_ge`, `isWeaklyIFB_of_isWeaklyIFC_ge`), and separating counterexamples (`exists_linear_stronglyIFC_not_isStronglyIFB`, `exists_linear_weaklyIFC_not_isWeaklyIFB`).
  - `Papers/arxiv_2102_06519.lean` — root export module importing `Continuity` and `Boundedness`.

## Formalization Notes

All references below are to `main.tex` (`arXiv:2102.06519v1`, Bivas Dinda, Santanu Kumar Ghosh, and T. K. Samanta, *"Relations on continuities and boundedness in intuitionistic fuzzy pseudo normed linear spaces"*).

---

### 1. Theorem 2.6: Non-Strict vs. Strict Inequality in Level-Set Reconstruction

- **Source location**: Section 2, Theorem 2.6 (`main.tex`, lines 128–138).
- **Source statement**: For $t > 0$, defines
  $$\mu'(x, t) = \bigvee \{\alpha \in (0, 1) : \|x\|_\alpha \le t\}, \qquad \nu'(x, t) = \bigwedge \{\alpha \in (0, 1) : \|x\|_\alpha^\ast \le t\},$$
  and asserts $\mu' = \mu$ and $\nu' = \nu$.
- **Note**: Because $\mu(x, \cdot)$ and $\nu(x, \cdot)$ are only required to be left-continuous (`(IFP.8)`, `(IFP.15)`), they may jump upward (respectively downward) immediately to the right of $t$. At a right-discontinuity point $t > 0$ where $\mu(x, t) < \alpha \le \lim_{s \to t^+} \mu(x, s)$, the infimum $\|x\|_\alpha = \inf \{s > 0 : \mu(x, s) \ge \alpha\}$ equals $t$, so $\{\alpha \in (0, 1) : \|x\|_\alpha \le t\}$ includes values strictly above $\mu(x, t)$.
- **Counterexample & Formalization**:
  - **Counterexample** (`Papers.arxiv_2102_06519.exists_ifpn_nonStrict_sSup_ne_mem` in `Papers/arxiv_2102_06519/Continuity.lean`): On $\mathbb{R}$, scaling the standard membership grade by $\frac{1}{2}$ on $0 < t \le 1$ for $x \ne 0$ defines a valid left-continuous intuitionistic fuzzy pseudo-norm $N$ with $\mu(1, 1) = \frac{1}{4}$ and $\mu(1, s) = \frac{s}{s + 1} > \frac{1}{2}$ for all $s > 1$; consequently $\|1\|_\alpha \le 1$ for every $\alpha \in (0, \frac{1}{2}]$ (with equality on $(\frac{1}{4}, \frac{1}{2}]$), so $\sup\bigl(\{0\} \cup \{\alpha \in (0, 1) : \|1\|_\alpha \le 1\}\bigr) \ge \frac{1}{2} \ne \frac{1}{4} = \mu(1, 1)$.
  - **Amended Reconstruction**: Using the strict condition $\|x\|_\alpha < t$ (equivalently $\alpha < \mu(x, t)$, proved in `IntuitionisticFuzzyPseudoNorm.alphaPseudoNorm_lt_iff`) and $\|x\|_\alpha^\ast < t$ (equivalently $\nu(x, t) < \alpha$, proved in `IntuitionisticFuzzyPseudoNorm.coAlphaPseudoNorm_lt_iff`), the exact identities $\mu(x, t) = \sup \{\alpha \in (0, 1) : \|x\|_\alpha < t\}$ and $\nu(x, t) = \inf \{\alpha \in (0, 1) : \|x\|_\alpha^\ast < t\}$ hold unconditionally for every $t > 0$ (`IntuitionisticFuzzyPseudoNorm.mem_eq_sSup_alphaPseudoNorm` and `IntuitionisticFuzzyPseudoNorm.nonMem_eq_sInf_coAlphaPseudoNorm` in `PaperLib/Analysis/LocallyConvex/FuzzyPseudoNorm.lean`).

---

### 2. Definition 3.2: Limit Variable in Sequential Intuitionistic Fuzzy Continuity

- **Source location**: Section 3, Definition 3.2 (`main.tex`, lines 150–154).
- **Source statement**: Writes $\lim_{t \to \infty} \mu_1(x_n - x_0, t) = 1 \Rightarrow \lim_{t \to \infty} \mu_2(T(x_n) - T(x_0), t) = 1$ (and similarly for $\nu_1, \nu_2$) for a sequence $\{x_n\}_n$ and $t > 0$.
- **Note**: Typographical index slip ($t \to \infty$ instead of $n \to \infty$ for all $t > 0$); by `(IFP.6)` and `(IFP.13)`, the $t \to \infty$ limits hold identically for every fixed vector. In the proof of Theorem 3.3 immediately following (`main.tex`, lines 160–165), the authors use the intended sequence convergence $\forall t > 0,\ \lim_{n \to \infty} \mu_1(x_n - x_0, t) = 1$ and $\lim_{n \to \infty} \nu_1(x_n - x_0, t) = 0$.
- **Formalization**: `IsSequentiallyIFCAt` and `IsSequentiallyIFC` (`Papers/arxiv_2102_06519/Continuity.lean`) use `IFPNTendsto` (sequence convergence as $n \to \infty$ for every $t > 0$).

---

### 3. Theorem 3.4: Converse Implication (Sequential IFC $\not\Rightarrow$ IFC in General)

- **Source location**: Section 3, Theorem 3.4 (`main.tex`, lines 168–183).
- **Source statement**: Asserts that a linear operator $T : (X, \mu_1, \nu_1) \to (Y, \mu_2, \nu_2)$ is sequentially IFC if and only if it is IFC.
- **Note**: The forward implication ($\text{IFC} \Rightarrow \text{sequentially IFC}$) holds unconditionally. In the converse proof (`main.tex`, lines 179–182), the negation of IFC at $a_0$ yields for each $n$ a point $b_n$ satisfying $\mu_1(b_n - a_0, \frac{1}{n+1}) > 1 - \frac{1}{n+1}$ and $\nu_1(b_n - a_0, \frac{1}{n+1}) < \frac{1}{n+1}$, which does not force $\lim_{n \to \infty} \mu_1(b_n - a_0, t) = 1$ and $\lim_{n \to \infty} \nu_1(b_n - a_0, t) = 0$ when $\mu_1$ and $\nu_1$ are governed by two distinct pseudo-norms $p_2 \le p_1$ (`IntuitionisticFuzzyPseudoNorm.ofPseudoNormPair`): $\mu_1$ is defined via $p_1$ and $\nu_1$ via $p_2$, so $\mu_1(x_n, t) \to 1$ forces $p_1(x_n) \to 0$ (hence $p_2(x_n) \to 0$ and $\nu_1(x_n, t) \to 0$), whereas in IFC the non-membership clause $\nu_1(x - x_0, \delta) < \beta$ only bounds $p_2(x - x_0)$ and not $p_1(x - x_0)$.
- **Counterexample and formalization**:
  - **Counterexample** (`Papers.arxiv_2102_06519.exists_linear_sequentiallyIFC_not_isIFC` in `Papers/arxiv_2102_06519/Continuity.lean`): Let $X = \mathbb{N} \to_0 \mathbb{R}$ (finitely supported real sequences), let $p_1(x) = \sum_n |x_n|$ ($\ell^1$-norm) and $p_2(x) = \sup_n |x_n|$ ($\ell^\infty$-norm), set $N_1 = \mathrm{ofPseudoNormPair}(p_1, p_2)$ (so $\mu_1$ uses $p_1$ and $\nu_1$ uses $p_2$) and $N_2 = \mathrm{ofPseudoNorm}(p_1)$, and take the identity linear operator $\mathrm{id} : (X, N_1) \to (X, N_2)$. In $(X, N_1)$, $u^{(k)} \to 0$ implies $\mu_1(u^{(k)}, t) \to 1$, hence $p_1(u^{(k)}) \to 0$, so $\mathrm{id}$ is sequentially IFC; however, for any $\delta > 0$ and $\beta \in (0, 1)$, setting $r = \frac{\beta \delta}{2(1 - \beta)}$ and choosing $k > 1/r$, the vector $x = r \sum_{i \le k} e_i$ satisfies $p_2(x) = r$ (so $\nu_1(x, \delta) < \beta$) while $p_1(x) = (k + 1) r \ge 1$ (so $\nu_2(x, 1) \ge \frac{1}{2}$), contradicting the non-membership clause of IFC at $0$ (with $\varepsilon = 1$, $\alpha = \frac{1}{2}$).
  - **Repaired Converse** (`Papers.arxiv_2102_06519.isIFC_of_isSequentiallyIFC_of_nonMem_imp_mem` in `Papers/arxiv_2102_06519/Continuity.lean`): If $T$ is sequentially IFC and $N_1$ is balanced in the sense that small non-membership grades imply large membership grades for the same $x$ and $t$ (in particular, whenever $N_1 = \mathrm{ofPseudoNorm}(p)$), then $T$ is IFC.

---

### 4. Examples 3.10 and 3.12: Non-Linearity and Singular Domain of $T(x) = \frac{x^3}{1 + x}$

- **Source location**: Section 3, Example 3.10 (`main.tex`, lines 229–277) and Example 3.12 (`main.tex`, lines 291–304).
- **Source statement**: Considers $(X, \mu, \nu)$ induced by a pseudo-norm $\|\cdot\|$ and defines "a linear operator $T : (X, \mu, \nu) \to (X, \mu, \nu)$ defined by $T(x) = \frac{x^3}{1 + x}$" to separate weak/sequential IFC from strong IFC.
- **Discrepancies**:
  1. $T(x) = \frac{x^3}{1 + x}$ is neither defined on an abstract pseudo-normed linear space $X$, nor defined at $x = -1$ on $\mathbb{R}$, nor linear ($T(2) = \frac{8}{3} \ne 2 T(1) = 1$).
  2. The piecewise formula in lines 231–236 sets $\mu(x, t) = 1$ whenever $0 < \|x\| < t$, which violates `(IFP.3)` ($\mu(x, t) = 1 \iff x = \theta$ for $t > 0$); the standard IFPN associated with $\|\cdot\|$ is $\mu(x, t) = \frac{t}{t + \|x\|}$, $\nu(x, t) = \frac{\|x\|}{t + \|x\|}$ for $t > 0$ (`IntuitionisticFuzzyPseudoNorm.ofPseudoNorm`).
- **Counterexample**: `Papers.arxiv_2102_06519.exists_linear_weaklyIFC_and_sequentiallyIFC_not_isStronglyIFC` (`Papers/arxiv_2102_06519/Continuity.lean`) establishes the exact separation claimed by Examples 3.10 and 3.12 using a genuine linear operator on valid IFPNLSs: the identity map $\mathrm{id} : (\mathbb{R}, N_{\sqrt{|\cdot|}}) \to (\mathbb{R}, N_{|\cdot|})$, which is both weakly IFC (with $\delta(\alpha, \varepsilon) = \min\bigl(\sqrt{\frac{\alpha}{1 - \alpha}\varepsilon},\, \sqrt{\frac{1 - \alpha}{\alpha}\varepsilon}\bigr)$) and sequentially IFC, yet not strongly IFC because for any fixed $\delta > 0$, $\mu_1(x, \delta) \le \mu_2(x, 1)$ fails as $|x| \to \infty$ (for instance at $x = (2/\delta)^2$).

---

### 5. Definition 4.4: Quantifiers and Unused Constant in Uniform IFB

- **Source location**: Section 4, Definition 4.4 (`main.tex`, lines 339–345) and Theorem 4.5 (`main.tex`, lines 347–378).
- **Source statement**: Defines $T$ to be uniformly IFB "if there exist $c > 0,\ \alpha \in (0, 1)$ such that $\|T(x)\|_\alpha^2 \le \|x\|_\alpha^1,\ \|T(x)\|_\alpha^{2\ast} \le \|x\|_\alpha^{1\ast}$."
- **Note**: The constant $c > 0$ never appears in the inequalities, and Theorem 4.5 proves equivalence between strong IFB and uniform IFB "with respect to corresponding $\alpha$-norms, $\alpha \in (0, 1)$" by using the inequalities for *all* $\alpha \in (0, 1)$ (`main.tex`, lines 364–377).
- **Formalization**: `IsUniformlyIFB` (`Papers/arxiv_2102_06519/Boundedness.lean`) quantifies over all $\alpha \in (0, 1)$, under which `isStronglyIFB_iff_isUniformlyIFB` (Theorem 4.5) holds as an exact equivalence.

---

### 6. Theorems 4.6 and 4.9: Converse Implications (Strong/Weak IFC $\not\Rightarrow$ Strong/Weak IFB)

- **Source location**: Section 4, Theorem 4.6 (`main.tex`, lines 380–394) and Theorem 4.9 (`main.tex`, lines 410–424).
- **Source statement**: Asserts that a linear operator $T$ is strongly IFC iff it is strongly IFB (Theorem 4.6), and weakly IFC iff it is weakly IFB (Theorem 4.9).
- **Note**: Both forward directions ($\text{strongly IFB} \Rightarrow \text{strongly IFC}$ and $\text{weakly IFB} \Rightarrow \text{weakly IFC}$) hold unconditionally (`isStronglyIFC_of_isStronglyIFB`, `isWeaklyIFC_of_isWeaklyIFB`). However, in both converse proofs (`main.tex`, lines 389 and 418), the authors set $\delta = \varepsilon = t$, whereas continuity at $0$ only provides *some* $\delta > 0$ depending on $\varepsilon$ (and $\alpha$), which may be strictly smaller than $t$.
- **Counterexample and formalization**:
  - **Counterexamples** (`Papers.arxiv_2102_06519.exists_linear_stronglyIFC_not_isStronglyIFB` and `Papers.arxiv_2102_06519.exists_linear_weaklyIFC_not_isWeaklyIFB` in `Papers/arxiv_2102_06519/Boundedness.lean`): On $(\mathbb{R}, N_{|\cdot|})$, the linear operator $T(x) = 2x$ is strongly IFC (with $\delta(\varepsilon) = \varepsilon / 2 < \varepsilon$) and hence weakly IFC, yet fails both strong IFB and weak IFB at $x = 1, t = 1$ since $\mu(2, 1) = \frac{1}{3} < \frac{1}{2} = \mu(1, 1)$.
  - **Repaired Converses** (`Papers.arxiv_2102_06519.isStronglyIFB_of_isStronglyIFC_ge` and `Papers.arxiv_2102_06519.isWeaklyIFB_of_isWeaklyIFC_ge` in `Papers/arxiv_2102_06519/Boundedness.lean`): Requiring $\delta \ge \varepsilon$ in the continuity modulus at $0$ restores both converses.

## Source & Attribution

- **Title**: *Relations on continuities and boundedness in intuitionistic fuzzy pseudo normed linear spaces*
- **Author(s)**: Bivas Dinda, Santanu Kumar Ghosh, T. K. Samanta
- **Copyright**: Copyright © 2021 Bivas Dinda, Santanu Kumar Ghosh, T. K. Samanta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.06519 (`arXiv:2102.06519v1`); arXiv math.GM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
