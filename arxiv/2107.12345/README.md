# `arXiv:2107.12345v1` — Uniqueness of Meromorphic Functions Concerning $k$-th Derivatives and Difference Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Several minor typographical and calculation details in `main.tex` are resolved during
formalization while preserving all main theorems in full generality; see below for details
(including the explicit counterexample and repair for Lemma 2.11, `main.tex:227–229`).

All main theorems, corollaries, examples, and remarks in `arXiv:2107.12345v1` hold and are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Below we
record several minor typographical slips and intermediate proof steps in `main.tex` together with
how they are handled in the Lean 4 formalization.

### 1. Typographical Error Term in Lemma 2.11 (`main.tex:227–229`)

- **Statement in `main.tex:227–229`**: Lemma 2.11 repeats Lemma 2.6 (citing Yi
  1999) for two non-constant meromorphic functions $F, G$ sharing $(1, 0)$ with $H \not\equiv 0$,
  writing
  $$N_E^{1)}(r, 1; F) \leq N(r, \infty; H) + S(r, F) + S(r, H)$$
  with $S(r, H)$ on the right-hand side instead of $S(r, G)$ (compare Lemma 2.6 on
  `main.tex:210–211`, and note how `main.tex:260` immediately applies Lemma 2.11 with error term
  $S(r, F) + S(r, G)$).
- **Counterexample to the literal $S(r, H)$ wording**: Take
  $$F(z) = 1 + \frac{z}{2 z^2 - 1}, \qquad G(z) = 1 + z e^{z^2}$$
  (`lemma211CounterexampleF` and `lemma211CounterexampleG` in `LahiriAux.lean`). Here $F$ is
  non-constant rational ($T(r, F) = 2 \log r + O(1)$) and $G$ is transcendental entire, and both
  take the value $1$ solely at $z = 0$ with multiplicity $1$, so they share $(1, 0)$ (in fact
  $(1, \infty)$) with $N_E^{1)}(r, 1; F) = \log r$ for $r \geq 1$. Writing
  $u_F(z) = (F(z) - 1)^{-1} = 2 z - z^{-1}$ and $u_G(z) = (G(z) - 1)^{-1} = z^{-1} e^{-z^2}$, one
  has $u_G'(z) = -e^{-z^2}(2 + z^{-2}) = -e^{-z^2} u_F'(z)$, so Lahiri's auxiliary function
  simplifies codiscretely to the linear polynomial $H(z) = 2 z \not\equiv 0$. Consequently
  $N(r, \infty; H) = 0$ and $T(r, H) = \log r + O(1)$, so $S(r, F) + S(r, H) = o(\log r)$ off a set
  of zero upper density, which cannot bound $N_E^{1)}(r, 1; F) = \log r$.
- **Formalization in `Papers/arxiv_2107_12345/LahiriAux.lean`**:
  - `lemma211Counterexample_hypotheses` verifies all standing and local hypotheses of Lemma 2.11
    for $(F, G) = (\text{lemma211CounterexampleF}, \text{lemma211CounterexampleG})$.
  - `not_commonSimpleOneCounting_le_logCounting_lahiriAux_self` and
    `not_forall_commonSimpleOneCounting_le_logCounting_lahiriAux_self` disprove the literal
    $S(r, H)$ inequality under standard Lean axioms.
  - `commonSimpleOneCounting_le_logCounting_lahiriAux_repaired` proves the intended Yi (1999)
    inequality with $S(r, F) + S(r, G)$, which matches `main.tex:211` and `main.tex:260`.

### 2. Stray Word "distinct" in Lemma 2.12 (`main.tex:230–233`)

- **Statement in `main.tex:231–232`**: "Let $f$ and $g$ be two distinct non-constant rational
  functions and let $a_1, a_2, a_3, a_4$ be four distinct values. If $f$ and $g$ share
  $a_1, a_2, a_3, a_4$ IM, then $f(z) = g(z)$."
- **Resolution**: In `FourValueSharing.lean`
  (`eventuallyEq_of_isRationalFunction_of_sharesIM_four`), the redundant contradictory word
  "distinct" on $f$ and $g$ is dropped so the theorem is non-vacuous and proves $f = g$
  (codiscretely on $\mathbb{C}$) for any two non-constant rational functions sharing four distinct
  values IM (including $\infty \in \mathbb{C} \cup \{\infty\}$).

### 3. Standing Positive Derivative Order $k \geq 1$ in Theorem 1.13 (`main.tex:180–182, 293`)

- **Context**: Throughout the title and paper, $f^{(k)}$ denotes a positive-order derivative
  ($k \geq 1$, explicitly stated in Theorems 1.6, 1.7, 1.11 and Corollary 1.1). In Theorem 1.13
  (`main.tex:180–182`), $k \geq 1$ is left implicit in the statement and used directly on
  `main.tex:293`:
  $$N(r, f) + k \overline{N}(r, f) = N(r, f^{(k)}) = \overline{N}(r, f^{(k)}) + S(r, f^{(k)})
    = \overline{N}(r, f) + S(r, f^{(k)}),$$
  from which $k \geq 1$ yields $\overline{N}(r, f) = S(r, f^{(k)})$.
- **Resolution**: `iteratedDeriv_eventuallyEq_linearDiffPoly_of_sharesIM_four` in
  `FourValueUniqueness.lean` includes the explicit binder `(hk : 1 ≤ k)`. Also note a minor typo on
  `main.tex:296` where $\sum_{j=1}^4 \overline{N}(r, \frac{1}{f^{(k)} - 1})$ is printed for
  $\sum_{j=1}^4 \overline{N}(r, \frac{1}{f^{(k)} - a_j})$.

### 4. Intermediate Steps in Section 3 (`main.tex:204, 249, 267, 273, 281–284`)

1. **Sharp form of Lemma 2.3 (`main.tex:204, 254, 260`)**: Lemma 2.3 states
   $N(r, H) \leq N(r, 0; F \mid \geq 2) + N(r, 0; G \mid \geq 2) + \dots$, whereas `main.tex:254`
   and `main.tex:260` use the sharper Lahiri–Banerjee (2006) pole multiplicity bound with
   $\overline{N}(r, 0; F \mid \geq 2) + \overline{N}(r, 0; G \mid \geq 2)$ (since every multiple
   zero of $F$ or $G$ is at most a simple pole of $H$). Both the stated bound
   (`logCounting_lahiriAux_le`) and the sharp reduced bound
   (`logCounting_lahiriAux_le_reducedGe`) are proved in `LahiriAux.lean` (without needing
   $H \not\equiv 0$, since $N(r, 0) = 0$). Likewise, in Theorem 1.7
   (`iteratedDeriv_eventuallyEq_const_mul_linearDiffPoly_of_entire` and
   `iteratedDeriv_eq_const_mul_linearDiffPoly_of_entire` in `MainTheorems.lean`), no pole-counting
   step is needed, so the formal theorem holds for all $k : \mathbb{N}$ (including $k = 0$ as well
   as all positive integers $k \geq 1$).
2. **Pole count in Case 1(iv) (`main.tex:267`)**: Substituting `(3.4)` and `(3.5)` into `(3.1)`
   produces $5(\overline{N}(r, \infty; F) + \overline{N}(r, \infty; G)) + 2\overline{N}_*(r, \infty; F, G)$
   rather than $3(\overline{N}(r, \infty; F) + \overline{N}(r, \infty; G)) + 2\overline{N}_*(r, \infty; F, G)$.
   Because $F$ and $G$ share $(\infty, 0)$, $\overline{N}(r, \infty; F) = \overline{N}(r, \infty; G)
   = \overline{N}(r, \infty; f^{(k)})$ and $\overline{N}_*(r, \infty; F, G) \leq \overline{N}(r, \infty; f^{(k)})$,
   giving at most $12\,\overline{N}(r, \infty; f^{(k)}) = 4\,\overline{N}(r, \infty; L) +
   8\,\overline{N}(r, \infty; f^{(k)})$. Since $k \geq 1$, every pole of $f^{(k)}$ has multiplicity
   at least $2$, so $2\,\overline{N}(r, \infty; f^{(k)}) \leq N(r, \infty; f^{(k)}) \leq T(r, f^{(k)})$
   (`two_mul_truncatedLogCounting_iteratedDeriv_top_le`), recovering the exact
   $4 T(r, L) + 4 T(r, f^{(k)})$ and $11(T(r, L) + T(r, f^{(k)}))$ bound of `main.tex:267` for all
   $n \geq 12$!
3. **Möbius Case 2 (`C \neq 0`, `main.tex:273, 281–284`)**:
   - When $C \neq 0$ in $F = \frac{A G + B}{C G + D}$, $G$ omits $-D/C$ only when $F$ has no poles;
     because $F$ and $G$ share $\infty$ IM and $A D - B C \neq 0$, a pole of $G$ could not coincide
     with a pole of $F$, so both $F$ and $G$ are indeed pole-free (`PowerSharing.lean`).
   - In Subcase 2.2.2 (`main.tex:283–284`), when $F = \frac{1}{\gamma G + 1 - \gamma}$ has a
     $1$-point and $\gamma = 1$ ($\delta = 0$), the omitted value $\frac{\gamma - 1}{\gamma}$ equals
     $0$, yielding the reciprocal branch $F \cdot G \equiv 1$ (`pow_eventuallyEq_or_mul_eventuallyEq_one`).
     In `MainTheorems.lean`, this reciprocal branch is ruled out unconditionally both for
     finite-order $L(z, f)$ (`not_linearDiffPoly_pow_mul_iteratedDeriv_pow_eventuallyEq_one`, via
     Hadamard-exponential polynomial factorization $f_0^{(k)}(z) = e^{P(z)}$ and asymptotic decay
     along the ray where $\text{lead}(P) u^{\deg P} = -\|\text{lead}(P)\|$) and for zero-order
     $L_q(z, f)$ (`not_pow_mul_eventuallyEq_one_of_zero_order`, via Borel–Carathéodory and
     Liouville).

## Source & Attribution

- **Title**: *Uniqueness of Meromorphic functions concerning k-th derivatives and difference operators*
- **Author(s)**: Goutam Haldar
- **Copyright**: Copyright © 2021 Goutam Haldar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.12345 (`arXiv:2107.12345v1`); arXiv math.CV (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `0`-`sorry` Lean 4 formalization of Goutam Haldar's preprint
`arXiv:2107.12345v1` on value-sharing uniqueness of meromorphic and entire functions concerning
higher-order derivatives $f^{(k)}$ and linear difference / $q$-difference operators $L(z, f)$ and
$L_q(z, f)$. Every compiled definition, lemma, example, remark, corollary, and theorem in
`main.tex` is formalized inside `namespace Papers.arxiv_2107_12345`
and verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2107_12345/Defs.lean` | Non-constant meromorphic/entire predicates, CM/IM/weighted value sharing (Definitions 1.1–1.4), restricted and auxiliary Nevanlinna counting functions, linear difference and $q$-difference operators (Equations (1.1), (1.2)), and Lahiri's auxiliary function (Equation (2.1)). |
| `Papers/arxiv_2107_12345/RationalTranscendental.lean` | Codiscrete derivative constancy, rational-transcendental dichotomy (`isRationalFunction_or_isTranscendental`), small-error calculus (`IsSmallError`), and Nevanlinna's Second Main Theorem with ramification for arbitrary non-constant meromorphic functions. |
| `Papers/arxiv_2107_12345/LahiriAux.lean` | Logarithmic-derivative representation and Möbius integration of `lahiriAux =ᶠ 0` (Equation (3.6)), Lemmas 2.1, 2.3, and 2.6, plus the counterexample, disproof, and amended statement for Lemma 2.11. |
| `Papers/arxiv_2107_12345/KeyLemmas.lean` | Weighted-sharing counting inequalities and Valiron-Mohon'ko / Lahiri-Dewan lemmas: Lemmas 2.2, 2.4, 2.5, 2.7, 2.8, 2.9, and 2.10. |
| `Papers/arxiv_2107_12345/FourValueSharing.lean` | Four-value IM sharing theory: Lemma 2.12 (rational uniqueness) and Lemma 2.13 (Gundersen's characteristic comparison and four-value counting equality off a finite-measure set). |
| `Papers/arxiv_2107_12345/FourValueUniqueness.lean` | Growth-order stability of `iteratedDeriv` and proofs of Theorem 1.13 and Theorem 1.12. |
| `Papers/arxiv_2107_12345/RubelYang.lean` | Complete proof of Rubel–Yang's theorem (Theorem 1.1) for non-constant entire functions sharing two distinct finite values CM with their derivative. |
| `Papers/arxiv_2107_12345/PowerSharing.lean` | General Section 3 power-sharing dichotomies (`g₁^n =ᶠ g₂^n` or `g₁^n · g₂^n =ᶠ 1`) for meromorphic and entire functions (Equations (3.1)–(3.6)). |
| `Papers/arxiv_2107_12345/MainTheorems.lean` | Elimination of the reciprocal branch `F · G ≡ 1` in the finite-order difference and zero-order $q$-difference settings, and proofs of Theorems 1.2–1.11, Example 1.1, Remark 1.1, and Corollary 1.1. |

## Source-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_2107_12345`.

| Source Item (`main.tex`) | Lines | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| CM / IM sharing & non-constant meromorphic/entire functions | §1 (`69`, `74`) | `IsNonConstantMeromorphic`, `IsNonConstantEntire`, `SharesCM`, `SharesIM`, `sharesCM_iff_sharesWithWeight_top`, `sharesIM_iff_sharesWithWeight_zero` | `Defs.lean` |
| Definition 1.1 (weighted sharing $(a, k)$) | `71–74` | `weightedMultiplicity`, `SharesWithWeight`, `SharesWithWeight.mono` | `Defs.lean` |
| Definition 1.2 (multiplicity-restricted counting functions) | `75–78` | `simpleValueCounting`, `leValueCounting`, `geValueCounting`, `ltValueCounting`, `gtValueCounting`, `reducedLeValueCounting`, `reducedGeValueCounting`, `reducedLtValueCounting`, `reducedGtValueCounting` | `Defs.lean` |
| Definition 1.3 ($N_2(r, a; f)$) | `79–81` | `n2Counting` | `Defs.lean` |
| Definition 1.4 ($\overline{N}_*(r, a; f, g)$) | `82–83` | `diffMultCounting` | `Defs.lean` |
| Linear difference polynomial $L(z, f)$ | `(1.1)` (`84–86`) | `linearDiffPoly` | `Defs.lean` |
| $q$-shift, $q$-difference, and $L_q(z, f)$ | `(1.2)` (`87–88`) | `qShift`, `qDiff`, `linearQDiffPoly` | `Defs.lean` |
| Theorem 1.1 (Rubel–Yang 1977) | `90–92` | `eventuallyEq_deriv_of_entire_of_sharesCM_two`, `eq_deriv_of_entire_of_sharesCM_two` | `RubelYang.lean` |
| Theorem 1.2 (Qi–Li–Yang 2018) | `98–100` | `deriv_eventuallyEq_const_mul_shift_of_sharesCM_nonzero` | `MainTheorems.lean` |
| Theorem 1.3 (Meng–Liu 2019) | `102–104` | `deriv_eventuallyEq_const_mul_shift_of_weight_two_zero` | `MainTheorems.lean` |
| Theorem 1.4 (Meng–Liu 2019) | `105–107` | `deriv_eventuallyEq_const_mul_shift_of_weight_two_top` | `MainTheorems.lean` |
| Theorem 1.5 (Meng–Liu 2019) | `108–110` | `deriv_eventuallyEq_const_mul_shift_of_weight_zero_zero` | `MainTheorems.lean` |
| Theorem 1.6 (main meromorphic difference theorem) | `119–128`, `244–284` | `PowerSharingBranch`, `iteratedDeriv_eventuallyEq_const_mul_linearDiffPoly` | `PowerSharing.lean`, `MainTheorems.lean` |
| Example 1.1 ($f(z) = e^{z/n}$) | `130–131` | `exampleExpFunc`, `exampleShiftConst`, `isNonConstantEntire_exampleExpFunc`, `isFiniteNevanlinnaOrder_exampleExpFunc`, `deriv_exampleExpFunc_eq_linearDiffPoly`, `exampleExpFunc_sharesWithWeight` | `MainTheorems.lean` |
| Remark 1.1 ($L(z, f) = \Delta_c^p f$) | `132–134` | `fwdDiffIterCoeff`, `fwdDiffIterShift`, `linearDiffPoly_eq_iter_fwdDiff` | `MainTheorems.lean` |
| Corollary 1.1 (iterated difference $\Delta_c^p f$) | `135–144` | `iteratedDeriv_eventuallyEq_const_mul_iter_fwdDiff` | `MainTheorems.lean` |
| Theorem 1.7 (entire difference theorem) | `146–153` | `iteratedDeriv_eventuallyEq_const_mul_linearDiffPoly_of_entire`, `iteratedDeriv_eq_const_mul_linearDiffPoly_of_entire` | `MainTheorems.lean` |
| Theorem 1.8 (Meng–Liu 2019, $q$-shift) | `155–157` | `deriv_eventuallyEq_const_mul_qShift_of_weight_two_zero` | `MainTheorems.lean` |
| Theorem 1.9 (Meng–Liu 2019, $q$-shift) | `158–160` | `deriv_eventuallyEq_const_mul_qShift_of_weight_two_top` | `MainTheorems.lean` |
| Theorem 1.10 (Meng–Liu 2019, $q$-shift) | `161–163` | `deriv_eventuallyEq_const_mul_qShift_of_weight_zero_zero` | `MainTheorems.lean` |
| Theorem 1.11 (main zero-order $q$-difference theorem) | `165–174` | `iteratedDeriv_eventuallyEq_const_mul_linearQDiffPoly_of_zero_order` | `MainTheorems.lean` |
| Theorem 1.12 (Qi–Li–Yang 2018, four values IM) | `176–178` | `deriv_eventuallyEq_fwdDiff_of_sharesIM_four` | `FourValueUniqueness.lean` |
| Theorem 1.13 (main four-value IM theorem) | `180–182`, `285–297` | `iteratedDeriv_eventuallyEq_linearDiffPoly_of_sharesIM_four` | `FourValueUniqueness.lean` |
| Lahiri auxiliary function $H$ | `(2.1)` (`196`) | `lahiriAuxTerm`, `lahiriAux` | `Defs.lean` |
| Lemma 2.1 | `197–199` | `simpleValueCounting_one_eq_and_le_logCounting_lahiriAux` | `LahiriAux.lean` |
| Lemma 2.2 | `200–202` | `truncatedLogCounting_one_add_le_half_logCounting` | `KeyLemmas.lean` |
| Lemma 2.3 | `203–205` | `logCounting_lahiriAux_le`, `logCounting_lahiriAux_le_reducedGe` | `LahiriAux.lean` |
| Lemma 2.4 | `206–208` | `isBigO_characteristic_polynomial_comp_sub_one`, `isBigO_characteristic_polySum_sub` | `KeyLemmas.lean` |
| Lemma 2.5 | `209` | `derivZeroOffBaseCounting_le` | `KeyLemmas.lean` |
| Lemma 2.6 | `210–211` | `commonSimpleOneCounting_le_logCounting_lahiriAux`, `commonSimpleOneCounting_symm_le_logCounting_lahiriAux` | `LahiriAux.lean` |
| Lemma 2.7 | `212–215` | `two_mul_largerMultOneCounting_le_sub` | `KeyLemmas.lean` |
| Lemma 2.8 | `216–219` | `exceedMultOneCounting_two_le` | `KeyLemmas.lean` |
| Lemma 2.9 | `220–222` | `largerMultOneCounting_add_two_mul_le_sub` | `KeyLemmas.lean` |
| Lemma 2.10 | `223–226` | `largerMultOneCounting_le`, `largerMultOneCounting_symm_le`, `exceedMultOneCounting_one_le`, `exceedMultOneCounting_one_symm_le` | `KeyLemmas.lean` |
| Lemma 2.11 (typo `S(r, H)` vs `S(r, G)`; repaired & refuted) | `227–229` | `lemma211CounterexampleF`, `lemma211CounterexampleG`, `lemma211Counterexample_hypotheses`, `not_commonSimpleOneCounting_le_logCounting_lahiriAux_self`, `not_forall_commonSimpleOneCounting_le_logCounting_lahiriAux_self`, `commonSimpleOneCounting_le_logCounting_lahiriAux_repaired` | `LahiriAux.lean` |
| Lemma 2.12 | `230–233` | `eventuallyEq_of_isRationalFunction_of_sharesIM_four` | `FourValueSharing.lean` |
| Lemma 2.13 | `234–241` | `exists_volume_lt_top_characteristic_and_sum_truncated_of_sharesIM_four` | `FourValueSharing.lean` |
