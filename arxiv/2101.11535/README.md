# Constructing New APN Functions Through Relative Trace Functions (`arXiv:2101.11535v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer strictly to the compiled LaTeX body (`lines 1–1112`, ending at `\end{document}`) of `main.tex` (`arXiv:2101.11535v1`). Each discrepancy is accompanied by a machine-checked counterexample on genuine finite-field carriers under standard Lean axioms and a proof of the intended mathematical statement.

---

### 1. Inverted Ratio in Theorem 3.3(iv)

- **Location**: `main.tex`, Section 3.1, Theorem 3.3(iv), line 403 (compare the proof of `(iv)` on lines 464–480).
- **Compiled text (line 403)**:
  > `iv) ${\rm gcd}(3,m)=1$, $ 3s \equiv 1 {\rm ~mod~} n$, $ b $ not a cube, $ \frac{c}{b^{2^{2s}-2^s+1}}\in \mathbb{F}_{2^m} $; or`
- **Comparison with the proof (line 464)**:
  At the beginning of the proof of `(iv)` (line 464, and again on lines 474, 476, and 480), the authors write the intended ratio:
  > `$ iv) $ ${\rm gcd}(3,m)=1$, $ 3s \equiv 1 {\rm ~mod~} n$, $ b $ is a non-cube in $ \mathbb{F}_{2^n} $ and $ \frac{c^{2^{2s}-2^s+1}}{b}\in \mathbb{F}^{\ast}_{2^m} $.`
  Substituting $d^{2^s+1} = \frac{\beta}{c(x + x^{2^s})}$ into $d^{2^{3s}+1} b(x + x^2) = 1$ using $2^{3s} + 1 = (2^s + 1)(2^{2s} - 2^s + 1)$ yields $\frac{b}{c^{2^{2s}-2^s+1}} \cdot \frac{x + x^2}{(x + x^{2^s})^{2^{2s}-2^s+1}} \in \mathbb{F}_{2^m}$, which requires $\frac{c^{2^{2s}-2^s+1}}{b} \in \mathbb{F}_{2^m}$ rather than $\frac{c}{b^{2^{2s}-2^s+1}} \in \mathbb{F}_{2^m}$.
- **Counterexample (`not_goldType_iv_literal_galoisField_two_fourteen` in `ErrataWitnesses.lean`)**:
  Take $m = 7$, $n = 14$, and $s = 5$ (so $m$ and $s$ are odd positive integers with $\gcd(3, 7) = 1$ and $3 \cdot 5 = 15 \equiv 1 \pmod{14}$), and let $z \in \mathbb{F}_{2^{14}}$ be a root of $X^{14} + X^5 + X^3 + X + 1$. Setting $a = z \notin \mathbb{F}_{2^7}$, $b = z$ (a non-cube), and $c = z^{2^{10} - 2^5 + 1} = z^{993}$ gives $\frac{c}{b^{2^{10}-2^5+1}} = 1 \in \mathbb{F}_{2^7}$, yet for $d = z$ and $x = z^{11} + z^{10} + z^6 + z^5 + z^4 \notin \{0, 1\}$ both $d^3 b(x + x^2) \in \mathbb{F}_{2^7}$ and $d^{33} c(x + x^{32}) \in \mathbb{F}_{2^7}$ hold, so `goldPairFn 7 a b c 5` is not APN.
- **Amended statement (`goldType_isAPN_iv` and `not_exists_goldType_iv_params` in `GoldType/Theorem31.lean`)**:
  With $\frac{c^{2^{2s}-2^s+1}}{b} \in \mathbb{F}_{2^m}$, the proof of Theorem 3.3(iv) goes through (`goldType_isAPN_iv`). Furthermore, because $3 \mid (2^{2s} - 2^s + 1)$ for every odd $s$, any $(b, c)$ with $bc \neq 0$ and $\frac{c^{2^{2s}-2^s+1}}{b} \in \mathbb{F}_{2^m}$ forces $b$ to be a cube, confirming the authors' observation in Remark 3.8 (line 566) that no parameters satisfy `(iv)` (`not_exists_goldType_iv_params`).

---

### 2. Superscript Slip ($b = \omega$ vs. $b = \omega^2$) in Remark 3.5 (BHK Quadrinomials)

- **Location**: `main.tex`, Section 3.1, Remark 3.5, line 540.
- **Compiled text (line 540)**:
  > `$ g_{s}(x)=\omega{\rm Tr}^{n}_{m}(\omega^2 x^3)+\omega^2{\rm Tr}^{n}_{m}(\omega^2 x^{2^s+1})=a{\rm Tr}^{n}_{m}(b x^3)+a^q{\rm Tr}^{n}_{m}(c x^{2^s+1})$, where $ a=\omega, b=c=\omega^2$. It is clear that $ a+a^q=1\neq 0 $, and $ b=\omega$ is a non-cube since $ {\rm gcd}(m,3)=1 $, and $ \frac{c^4}{b}=1=\frac{c^{2^t-1}}{b^{2^{2t}}} $, where $ t=(m-2)^{-1} {\rm ~mod}~n$.`
- **Explanation**:
  The displayed identity rightly sets $a = \omega$ and $b = c = \omega^2$ (matching Section 1, line 176), for which $b = \omega^2$ is a non-cube when $\gcd(m, 3) = 1$ and $\frac{c^4}{b} = \frac{\omega^8}{\omega^2} = \omega^6 = 1 = \frac{(\omega^2)^{2^t-1}}{(\omega^2)^{2^{2t}}}$. In the following sentence, `$b = \omega$` is a minor superscript slip for `$b = \omega^2$`: if one took $b = \omega$ while keeping $c = \omega^2$, then $\frac{c^4}{b} = \frac{\omega^8}{\omega} = \omega \notin \mathbb{F}_{2^m}$ for every odd $m$.
- **Counterexample (`not_bhk_remark_literal_params_of_odd` and `not_bhk_remark_literal_params_galoisField_two_two` in `ErrataWitnesses.lean`)**:
  For every odd $m$ and every $\omega \in E$ satisfying $\omega^2 + \omega + 1 = 0$, $(\omega^2)^4 / \omega = \omega \notin \mathrm{subFieldHalf}\ E\ m$ (instantiated concretely on `GaloisField 2 2`).
- **Amended statement (`bhkQuadrinomial_eq_goldPairFn`, `isAPN_bhkQuadrinomial_of_not_isCube`, and `isAPN_bhkQuadrinomial_of_primitive` in `GoldType/Remarks.lean`)**:
  Using $a = \omega$ and $b = c = \omega^2$, `bhkQuadrinomial m ω s` equals `goldPairFn m ω (ω ^ 2) (ω ^ 2) s` and is APN for both $s = m - 2$ ($m \ge 3$) and $s \equiv (m - 2)^{-1} \pmod{2m}$.

---

### 3. Linear Output Twist in the Family F3 Remark

- **Location**: `main.tex`, Section 3.2, line 577.
- **Compiled text (line 577)**:
  > `In fact, let $ i=m$, $ b\notin \mathbb{F}_{2^m} $, $c=0 $, $ g=1 $, then (11) becomes $ a^{q-1}(b+b^q)x^{q+1}+x^{2^s+1}+x^{(2^s+1)q}+ex^{2^sq+1}+e^qx^{2^s+q} $, which are exactly the functions in F3, since $a^{q-1}(b+b^q)$ can be choosen as any elements in $\mathbb{F}_{2^n}\backslash \mathbb{F}_{2^m}$.`
- **Explanation**:
  Substituting $i = m, c = 0, g = 1$ directly into equation `(11)` yields
  $$h_{m,s,b,0,1,e}(x) = a(b + b^q)x^{q+1} + a^q\bigl(x^{2^s+1} + x^{(2^s+1)q} + e x^{2^s q + 1} + e^q x^{2^s + q}\bigr).$$
  Raw equality with the displayed Family F3 polynomial omits the $\mathbb{F}_2$-linear automorphism $y \mapsto a^{-1} y^q$: applying $y \mapsto a^{-1} y^q$ to $h_{m,s,b,0,1,e}(x)$ (`binomialTypeF3_pow_mul_inv_eq`) gives the exact displayed polynomial $a^{q-1}(b + b^q)x^{q+1} + x^{2^s+1} + x^{(2^s+1)q} + e x^{2^s q + 1} + e^q x^{2^s + q}$ (since both trace summands lie in $\mathbb{F}_q$ while $(a x)^q = a^q x^q$), whereas dividing by $a$ leaves $a^{q-1}$ on the second sum (`binomialTypeF3_mul_inv_eq`) and dividing by $a^q$ gives coefficient $a^{1-q}(b + b^q)$ (`binomialTypeF3_mul_pow_inv_eq`).
- **Counterexample (`not_binomialTypeF3_eq_literal_galoisField_two_two` and `not_binomialTypeF3_mul_inv_eq_literal_galoisField_two_two` in `BinomialType.lean`)**:
  Over `GaloisField 2 2` ($m = 1, s = 1$), neither `binomialPairFn 1 a 1 1 b 0 1 e` nor `a⁻¹ * binomialPairFn 1 a 1 1 b 0 1 0` equals the displayed polynomial on $x = 1$.
- **Amended statement (`binomialTypeF3_pow_mul_inv_eq`, `binomialTypeF3_isEAEquiv`, and `binomialTypeF3_coeff_surjective` in `BinomialType.lean`)**:
  Applying the $\mathbb{F}_2$-linear bijection $y \mapsto a^{-1} y^q$ yields the exact displayed Family F3 polynomial, establishing EA-equivalence (`binomialTypeF3_isEAEquiv`), and $a^{q-1}(b + b^q)$ ranges over all of $\mathbb{F}_{2^{2m}} \setminus \mathbb{F}_{2^m}$ (`binomialTypeF3_coeff_surjective`).

---

### 4. Prose Slip ("empty" vs. "nonempty") and $m \ge 5$ Bound in Open Problem 2

- **Location**: `main.tex`, Section 3.2, Remark 3.11 (on $\Gamma$ and Open Problem 2), lines 628–630.
- **Compiled text (lines 628–630)**:
  > `We expect that $\Gamma$ does indeed empty for any odd positive integer $ m $, and hence propose the following:`
  >
  > `{\bf Open problem 2.} Let $ n=2m $ with $ m $ odd. Show that $ \Gamma $ is always nonempty.`
- **Explanation**:
  1. On line 628, `"empty"` is a slip for `"nonempty"` (compare line 624: `"Numerical experiments suggest that $\Gamma$ is always nonempty for any odd $m$"` and line 630).
  2. For $m = 1$ ($\mathbb{F}_4$) and $m = 3$ ($\mathbb{F}_{64}$), the subset $\Gamma \subseteq \mathbb{F}_{2^m}^\ast$ defined on line 624 is in fact empty: at $m = 1$, every $x \in \mathbb{F}_4 \setminus \mathbb{F}_2$ has $x + x^2 = 1 = 1^3$; at $m = 3$, membership $A \in \mathbb{F}_8^\ast$ forces $(x + x^2)^7 = 1$, whence $x + x^2 \in \mathbb{F}_8$ is automatically a cube. At $m = 5$ ($\mathbb{F}_{2^{10}}$), both components of $\Gamma$ are nonempty.
- **Counterexample (`gammaSet_empty_one`, `gammaSet_empty_three`, and `not_openProblemTwo` in `BinomialType.lean`)**:
  `gammaSet E 1 = ∅` for $|E| = 4$, `gammaSet E 3 = ∅` for $|E| = 64$, and `¬ OpenProblemTwo`.
- **Amended statement (`OpenProblemTwoFromFive` in `BinomialType.lean` and `exists_gammaSet_nonempty_galoisField_two_ten` in `Examples.lean`)**:
  Restricting Open Problem 2 to odd integers $m \ge 5$ (`OpenProblemTwoFromFive`) excludes the degenerate small-degree cases $m = 1, 3$ and holds at $m = 5$ (`exists_gammaSet_nonempty_galoisField_two_ten`).

---

### 5. Primitive-Element Minimal-Polynomial Dependence in Example 1

- **Location**: `main.tex`, Section 3.2, Example 1, lines 734–738 (and Table III, line 786).
- **Compiled text (lines 734–738)**:
  > `{\bf Example 1}. ... Let $ z $ be a primitive element in $ \mathbb{F}^{\ast}_{2^{10}} $. Then $h_{s}(x)=a{\rm Tr}^n_{m}(bx^{3})+ a^q{\rm Tr}^n_{m}(gx^{5}+ex^{4q+1})$ is an APN function over $ \mathbb{F}_{2^{10}} $, where $ b=1 $, $ g=z $, $ e=z^{369}$.`
- **Explanation**:
  Because the exponent $369$ is fixed relative to a chosen generator $z$ of $\mathbb{F}_{2^{10}}^\ast$, replacing $z$ by another primitive element $z^k$ ($\gcd(k, 1023) = 1$) outside the Frobenius orbit $\{z^{2^j}\}$ changes the minimal polynomial of $z$ over $\mathbb{F}_2$ and need not preserve the APN property of $(g, e) = (z, z^{369})$.
- **Witness and Counterexample (`exists_example1_isAPN_galoisField_two_ten`, `example1_isAPN_of_root`, `exists_example1_not_isAPN_galoisField_two_ten`, and `example1_not_isAPN_of_root` in `Examples.lean`)**:
  - When $z \in \mathbb{F}_{2^{10}}$ is a root of $X^{10} + X^6 + X^5 + X^3 + X^2 + X + 1$ (Magma's standard Conway polynomial for $\mathbb{F}_{2^{10}}$), $z$ is primitive and `cubicBinomialPairFn 5 a 1 z (z ^ 369) 2` is APN for every $a \notin \mathbb{F}_{2^5}$ (`exists_example1_isAPN_galoisField_two_ten`, and universally over any finite field of order $2^{10}$ in `example1_isAPN_of_root`).
  - When $z \in \mathbb{F}_{2^{10}}$ is a root of $X^{10} + X^3 + 1$, $z$ is primitive and `cubicBinomialPairFn 5 a 1 z (z ^ 369) 2` is not APN for any $a \notin \mathbb{F}_{2^5}$, witnessed by $d = 1$ and $x = z^9 + z^8 + z^7 + z^6 + z^5$ (`exists_example1_not_isAPN_galoisField_two_ten`, and universally over any finite field of order $2^{10}$ in `example1_not_isAPN_of_root`).
- **Amended statement (`exists_example1_isAPN_galoisField_two_ten` and `example1_isAPN_of_root` in `Examples.lean`)**:
  Specify explicitly that $z \in \mathbb{F}_{2^{10}}^\ast$ is a root of $X^{10} + X^6 + X^5 + X^3 + X^2 + X + 1$ (equivalently, lies in its $\mathbb{F}_2$-Frobenius orbit).

## Source & Attribution

- **Title**: *Constructing New APN Functions Through Relative Trace Functions*
- **Author(s)**: Lijing Zheng, Haibin Kan, Yanjun Li, Jie Peng, Deng Tang
- **Copyright**: Copyright © 2022 Lijing Zheng, Haibin Kan, Yanjun Li, Jie Peng, Deng Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.11535v1 (`arXiv:2101.11535v1`); DOI: https://doi.org/10.1109/tit.2022.3186899; IEEE Transactions on Information Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers the mathematical definitions, intermediate lemmas, propositions, theorems, corollaries, algebraic remarks, open problems, and $\mathbb{F}_{2^{10}}$ ($m = 5$) examples in `main.tex` (`arXiv:2101.11535v1`). Every theorem is proved without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including the cited finite-field prerequisites (CCZ-invariance of differential uniformity and APN functions, Williams's 1975 classification of roots of $X^3 + X + a = 0$ over $\mathbb{F}_{2^n}$, Kim–Mesnager's 2020 Theorem 7, and Budaghyan–Helleseth–Kaleyski's 2020 Lemma 1). Computational Magma code-isomorphism / CCZ-inequivalence searches reported as prose remarks in Remark 3.4 (`main.tex`, lines 534–537), Section 3.2 (`main.tex`, line 579), and Table III, together with the computer-search observations for $m = 7, 9, 11$ in Remark 3.6 (`main.tex`, lines 549–551, *"With the help of computer, we find..."*), are computational reports outside the concrete $\mathbb{F}_{2^{10}}$ ($m = 5$) verification scope rather than proved theorems in the paper.

## Module Map

### Reusable `PaperLib/` Carrier & Background Modules

- [`PaperLib/FieldTheory/Finite/DifferentialUniformity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/FieldTheory/Finite/DifferentialUniformity.lean): additive derivatives, differential uniformity, APN functions (`Function.IsAPN`), EA-equivalence (`Function.IsEAEquivOver`), CCZ-equivalence (`Function.IsCCZEquivOver`) and CCZ-invariance of APN functions (`Function.IsCCZEquivOver.isAPN_iff`), binary weight, univariate algebraic degree (`FiniteField.algebraicDegree`), quadratic functions (`FiniteField.IsQuadratic`, `FiniteField.quadDelta`), and the quadratic APN criterion `FiniteField.isAPN_iff_quadDelta_eq_zero`.
- [`PaperLib/FieldTheory/Finite/CubicEquations.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/FieldTheory/Finite/CubicEquations.lean): cube predicates (`FiniteField.IsCube`), characteristic-$2$ quadratic polar decomposition (`FiniteField.exists_mul_relNorm_one_of_ne_zero`), Kim–Mesnager's unit-circle cube criterion (`FiniteField.kimMesnager_isCube_of_inv_add_self`), Budaghyan–Helleseth–Kaleyski's cube criterion (`FiniteField.bhk_isCube_add_sq_of_div_mem`), and Williams's 1975 root-count classification for $X^3 + X + a = 0$ (`FiniteField.Williams.roots_X_pow_three_add_X_add_C_eq_zero_iff_of_natCard`, Theorem 3.9).

### Paper Formalization Modules (`namespace Papers.arxiv_2101_11535`)

- [`Papers/arxiv_2101_11535/Preliminaries.lean`](Papers/arxiv_2101_11535/Preliminaries.lean): quadratic subfield $\mathbb{F}_{2^m} \subset \mathbb{F}_{2^{2m}}$ (`subFieldHalf`), relative trace $\mathrm{Tr}^{2m}_m$ (`relTraceHalf`), general quadratic relative-trace pair $a\mathrm{Tr}^{2m}_m(F(x)) + a^q\mathrm{Tr}^{2m}_m(G(x))$ (`relativeTracePairFn`), Lemma 2.1 APN characterizations (`isAPN_relativeTracePairFn_iff`, `isAPN_goldPairFn_iff`, `isAPN_binomialPairFn_iff`, `isAPN_cubicBinomialPairFn_iff`), and the paper's function families (`goldPairFn`, `binomialPairFn`, `cubicBinomialPairFn`, `bhkQuadrinomial`, `f10FamilyFn`).
- [`Papers/arxiv_2101_11535/GoldType/Cubes.lean`](Papers/arxiv_2101_11535/GoldType/Cubes.lean): Lemma 3.1 (`isCube_of_pow_three_mul_pow_natCard_mem`), Lemma 3.2 (`isCube_add_pow_two_pow_of_div_mem`), and the Gold-type APN contradiction system (`goldType_contra_system`).
- [`Papers/arxiv_2101_11535/GoldType/CaseTwo.lean`](Papers/arxiv_2101_11535/GoldType/CaseTwo.lean): Theorem 3.3(ii) (`goldType_isAPN_ii`) via Kim–Mesnager's criterion.
- [`Papers/arxiv_2101_11535/GoldType/Theorem31.lean`](Papers/arxiv_2101_11535/GoldType/Theorem31.lean): all seven cases `(i)`–`(vii)` of Theorem 3.3 (`goldType_isAPN_i`–`vii`, bundled `goldType_isAPN`), Remark 3.8 vacuity of `(iv)` (`not_exists_goldType_iv_params`), and Family F15 (`goldType_f15_isAPN`, `goldType_f15_isAPN_of_isPrimitiveRoot`).
- [`Papers/arxiv_2101_11535/GoldType/Remarks.lean`](Papers/arxiv_2101_11535/GoldType/Remarks.lean): Remark 3.5 BHK quadrinomial equivalence (`bhkQuadrinomial_eq_goldPairFn`, `isAPN_bhkQuadrinomial_of_not_isCube`, `isAPN_bhkQuadrinomial_of_primitive`), Remark 3.6 Property $\mathbf{P}_{m-2}$, universal candidate-set transfer, and Open Problem 1 (`PropPMSubTwo`, `goldType_isAPN_of_propPMSubTwo`, `propPCandidateSet`, `propPMSubTwo_of_mem_propPCandidateSet`, `OpenProblemOne`), and Remark 3.7 generalized $s = m$ family and EA-equivalence to Family F10 (`goldTypeGeneralM_isAPN`, `isEAEquiv_goldTypeGeneralM_f10`).
- [`Papers/arxiv_2101_11535/VitalCubic.lean`](Papers/arxiv_2101_11535/VitalCubic.lean): Theorem 3.10 and Appendix (`vital_no_roots_1`, `vital_no_roots_2`, `vital_no_roots`) proving that the two cubic equations have no roots in $\mathbb{F}_{2^{2m}}$ when $x + x^2$ is a non-cube.
- [`Papers/arxiv_2101_11535/BinomialType.lean`](Papers/arxiv_2101_11535/BinomialType.lean): Family F3 EA-equivalence (`binomialTypeF3_*`), Remark 3.11 subset $\Gamma$ and Open Problems 2–3 (`gammaSet*`, `f3_cubic_no_roots_*`, `OpenProblemTwo`, `OpenProblemTwoFromFive`, `IsRootFreeProjectivePoly`, `not_openProblemTwo`), and Corollary 1 (`binomialType_isAPN_1`, `binomialType_isAPN_2`, `binomialType_isAPN`).
- [`Papers/arxiv_2101_11535/ConcreteFields.lean`](Papers/arxiv_2101_11535/ConcreteFields.lean): kernel-reducible bitmask polynomial arithmetic in $\mathbb{F}_2[X]/(p)$ and evaluation homomorphisms into `GaloisField 2 d`.
- [`Papers/arxiv_2101_11535/Examples.lean`](Papers/arxiv_2101_11535/Examples.lean): concrete and universal $m = 5$ theorems over finite fields of order $2^{10}$ for Example 1 (`exists_example1_isAPN_galoisField_two_ten`, `example1_isAPN_of_root`, `exists_example1_not_isAPN_galoisField_two_ten`, `example1_not_isAPN_of_root`), Remark 3.6 Property $\mathbf{P}_3$ and Table III row 12 (`propPMSubTwo_of_mem_propPCandidateSet_two_pow_ten`, `goldType_isAPN_of_mem_propPCandidateSet_two_pow_ten`, `goldType_f5_table3_isAPN`, `exists_propPMSubTwo_galoisField_two_ten`), Remark 3.11 nonemptiness of $\Gamma$ (`exists_gammaSet_nonempty_galoisField_two_ten`), Corollary 1 (`exists_binomialType_isAPN_galoisField_two_ten`), and all six satisfiable cases of Theorem 3.3 (`exists_goldType_isAPN_all_satisfiable_cases_galoisField_two_ten`).
- [`Papers/arxiv_2101_11535/ErrataWitnesses.lean`](Papers/arxiv_2101_11535/ErrataWitnesses.lean): machine-verified counterexamples over $\mathbb{F}_{2^{14}}$ and $\mathbb{F}_{2^{2m}}$ (`not_goldType_iv_literal_galoisField_two_fourteen`, `not_bhk_remark_literal_params_of_odd`, `not_bhk_remark_literal_params_galoisField_two_two`).
