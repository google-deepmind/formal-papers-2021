# Comparison Properties of Asymptotically Tracially Approximation $C^*$-Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Qingzhai Fan and Xiaochun Fang, *"Comparison properties of asymptotically
tracially approximation $C^*$-algebras"*, `arXiv:2101.09881v1` (2021), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Qingzhai Fan and Xiaochun Fang, *"Comparison properties of asymptotically tracially
approximation $C^*$-algebras"*, `arXiv:2101.09881v1` (`main.tex`,
submitted 2021-01-24).

### 1. Two-Variable Norm Limit in Definition 1.1 (`main.tex` line 104)

- **Compiled statement**: In Section 1, Definition 1.1 (`main.tex` lines 93–107),
  condition `(4)` (line 104) is printed as:
  $$\lim_{n\to \infty}\|\beta_n(xy)-\beta_n(x)\beta_n(y)\|=0 \quad\text{and}\quad \lim_{n\to \infty}\|\beta_n(xy)\|=\|x\| \quad\text{for all } x,y\in B.$$
- **Note**: Taken literally as universally quantified over all $x, y \in B$,
  the second limit $\lim_{n\to\infty}\|\beta_n(xy)\| = \|x\|$ is unsatisfiable whenever $B$ is
  nontrivial: specializing to $x = 1_B$ and $y = 0$ gives $\beta_n(1_B \cdot 0) = \beta_n(0) = 0$
  for every $n \in \mathbb{N}$, forcing $0 = \lim_{n\to\infty}\|\beta_n(0)\| = \|1_B\| = 1$.
  Moreover, for any simple unital $C^*$-algebra $A$, conditions `(1)` and `(3)` of Definition 1.1
  at $\varepsilon = 1/2$ and $F = \{1_A\}$ force $\|1_B\| = \|\alpha(1_A)\| > 1 - 1/2 = 1/2$, so $B$
  cannot be trivial either; hence no unital $C^*$-algebra $A$ belongs to the literally printed
  class for any $\mathcal{P}$.
- **Formalized counterexample and witness**:
  - `Papers.arxiv_2101_09881.InLiteralATAClass` (`Papers/arxiv-2101.09881/Defs.lean`): literal
    transcription of Definition 1.1 with $\lim_{n\to\infty}\|\beta_n(xy)\| = \|x\|$.
  - `Papers.arxiv_2101_09881.not_inLiteralATAClass_of_nontrivial`
    (`Papers/arxiv-2101.09881/Defs.lean`) and `Papers.arxiv_2101_09881.not_inLiteralATAClass`
    (`Papers/arxiv-2101.09881/ATAStableFiniteness.lean`): proof that `¬ InLiteralATAClass P A`
    holds for every class $\mathcal{P}$ and every unital $C^*$-algebra $A$.
  - `Papers.arxiv_2101_09881.inATAClass_complex_and_not_inLiteralATAClass`
    (`Papers/arxiv-2101.09881/Defs.lean`): concrete witness on the stably finite simple unital
    $C^*$-algebra $A = \mathbb{C}$ with $\mathcal{P}(B) \coloneqq
    \mathrm{Nonempty}(B \simeq_{\star} \mathbb{C})$, satisfying all standing hypotheses of the
    paper along with `InATAClass P ℂ` while giving a counterexample to `InLiteralATAClass P ℂ`.
- **Formalization**: In accordance with Proposition 3.8 of X. Fu and H. Lin (`arXiv:2004.10901v1`, cited
  at `main.tex` lines 88–89 as the source of Definition 1.1), and noting that the Section 3 proofs
  only apply the single-variable norm limit $\lim_{n\to\infty}\|\beta_n(x)\| = \|x\|$ (e.g., to
  projections and elements, even though the Section 3 statements repeat the printed two-variable
  typo), `Papers.arxiv_2101_09881.InATAClass` replaces $\lim_{n\to\infty}\|\beta_n(xy)\| = \|x\|$
  with the single-variable asymptotic isometry condition $\lim_{n\to\infty}\|\beta_n(x)\| = \|x\|$
  for all $x \in B$.

### 2. Typographical Notation in Corollary 3.3 (`main.tex` line 1119)

- **Compiled statement**: In Section 3, Corollary 3.3 (`main.tex` lines 1117–1122), the hypothesis
  prints $A \in \mathrm{TA}\mathcal{P}$ rather than $A \in \mathrm{ATA}\mathcal{P}$.
- **Note**: The notation $\mathrm{TA}\mathcal{P}$ is never defined in the paper, and the one-line
  proof of Corollary 3.3 states *"This is a special case of Theorem 3.1 and also of Theorem 3.2"*,
  both of which assume $A \in \mathrm{ATA}\mathcal{P}$.
- **Formalization**: Both `IsAlmostUnperforated.of_inATAClass` and
  `IsAlmostUnperforated.of_inATAClass_via_winter` (`Papers/arxiv-2101.09881/WinterComparison.lean`)
  are stated over `InATAClass P A`.

## Source & Attribution

- **Title**: *Comparison properties of asymptotically tracially approximation C*-algebras*
- **Author(s)**: Qingzhai Fan, Xiaochun Fang
- **Copyright**: Copyright © 2021 Qingzhai Fan, Xiaochun Fang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.09881v1 (`arXiv:2101.09881v1`); arXiv math.OA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, preliminary results, main theorems, and corollaries of `arXiv:2101.09881v1` are
formalized inside `namespace Papers.arxiv_2101_09881` and exported via `Papers/arxiv-2101.09881.lean`
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external
megatheorems and zero open-conjecture hypotheses.

In Definition 1.1 (`main.tex` line 104), the printed two-variable norm limit
$\lim_{n\to\infty}\|\beta_n(xy)\| = \|x\|$ is amended in `InATAClass` to the intended
single-variable asymptotic isometry condition $\lim_{n\to\infty}\|\beta_n(x)\| = \|x\|$; see
`## Formalization Notes` for details and compiling witnesses (`InLiteralATAClass`, `not_inLiteralATAClass`, and
`inATAClass_complex_and_not_inLiteralATAClass`). In Corollary 3.3 (`main.tex` line 1119), the
undefined notation $\mathrm{TA}\mathcal{P}$ is formalized as `InATAClass P A`, matching its
derivation from Theorems 3.1 and 3.2.

## Correspondence with `arXiv:2101.09881v1`

| Source item (`main.tex`) | Lean declaration(s) in `namespace Papers.arxiv_2101_09881` | Module(s) |
|:--- |:--- |:--- |
| Definition 1.1 (lines 93–107): class $\mathrm{ATA}\mathcal{P}$ | `InATAClass`, `InLiteralATAClass`, `not_inLiteralATAClass`, `inATAClass_complex_and_not_inLiteralATAClass` | `Defs.lean`, `ATAStableFiniteness.lean` |
| Section 2 (lines 124–136): Cuntz subequivalence, Cuntz semigroup $\mathrm{W}(A)$, cut-downs $(a - \varepsilon)_+$ | `MatrixPositive`, `StablyCuntzSubequiv`, `StablyCuntzEquiv`, `CuntzSemigroup`, `CStarAlgebra.cutDown` | `Defs.lean` |
| Section 2, Definition 2.1 (lines 142–146): strict subequivalence $<_s$ and Winter's $n$-comparison | `CuntzSemigroup.StrictSubequiv`, `HasWinterComparison` | `Defs.lean` |
| Section 2, Definition 2.2 (lines 149–153): Kirchberg–Rørdam $\beta$-comparison and almost unperforation ($\beta = 1$) | `HasBetaComparison`, `IsAlmostUnperforated`, `isAlmostUnperforated_iff_hasBetaComparison_one`, `isAlmostUnperforated_iff_hasWinterComparison_zero` | `Defs.lean` |
| Theorem 2.3 (1) & (3) (lines 157–168): cut-down perturbation and TFAE for Cuntz subequivalence | `cuntzSubequiv_cutDown_of_norm_sub_lt`, `cuntzSubequiv_cutDown_of_norm_sub_le`, `cuntzSubequiv_cutDown_tfae`, `CuntzSemigroup.ofLevelOne_le_of_forall_cutDown` | `CutDownCalculus.lean` |
| Theorem 2.3 (2) (lines 162–165): purely positive elements and orthogonal bump $(a - \eta)_+ + f(a) \precsim a$ | `IsPurelyPositive`, `not_isPurelyPositive_iff_exists_isStarProjection`, `cfcₙ_ne_zero_and_cutDown_add_cuntzSubequiv_of_isPurelyPositive`, `exists_pos_orthog_cutDown_of_isPurelyPositive` | `PurelyPositive.lean` |
| Lemma 2.4 (lines 172–176): permanence of $\mathrm{ATA}\mathcal{P}$ under matrix algebras and unital hereditary $C^*$-subalgebras | `InATAClass.cstarMatrix`, `InATAClass.corner`, `inATAClass_cstarMatrix_and_corner`, `InATAClass.of_isHereditary_embedding` | `ATAMatrixPermanence.lean`, `ATACornerPermanence.lean` |
| Lemma 2.5 (lines 180–182): permanence of $n$-comparison and $\beta$-comparison under matrix algebras and unital hereditary $C^*$-subalgebras | `cuntzSemigroupMatrixOrderIso`, `HasWinterComparison.cstarMatrix`, `HasBetaComparison.cstarMatrix`, `HasWinterComparison.of_isHereditary_embedding`, `HasBetaComparison.of_isHereditary_embedding` | `MoritaCuntz.lean` |
| Theorem 3.1 (lines 188–591): $\beta$-comparison for simple unital $A \in \mathrm{ATA}\mathcal{P}$ ($1 \le \beta < \infty$) | `HasBetaComparison.of_inATAClass` (via `levelOne_cutDown_le_sum_caseI`, `levelOne_cutDown_le_sum_caseII`, `levelOne_proj_le_sum_caseIII`, `cuntzSemigroup_le_sum_of_inATAClass`) | `ComparisonCases.lean`, `ComparisonCaseII.lean`, `ComparisonEngine.lean`, `BetaComparison.lean` |
| Theorem 3.2 (lines 594–1115): Winter's $n$-comparison for simple unital $A \in \mathrm{ATA}\mathcal{P}$ | `exists_common_strictSubequiv_exponent`, `HasWinterComparison.of_inATAClass` | `WinterComparison.lean` |
| Corollary 3.3 (lines 1117–1122): almost unperforation of $\mathrm{W}(A)$ for simple unital $A \in \mathrm{ATA}\mathcal{P}$ | `IsAlmostUnperforated.of_inATAClass`, `IsAlmostUnperforated.of_inATAClass_via_winter`, `cuntzSemigroupComplexOrderIso`, `noncommutative_matrix_inATAClass_comparison_witness` | `WinterComparison.lean` |

## Module Structure

- `Papers/arxiv-2101.09881.lean`: top-level umbrella module re-exporting all leaf modules.
- `Papers/arxiv-2101.09881/Defs.lean`: `MatrixPositive`, `CuntzSemigroup`, `StrictSubequiv`,
  `HasWinterComparison`, `HasBetaComparison`, `IsAlmostUnperforated`, `InATAClass`, and
  `InLiteralATAClass`.
- `Papers/arxiv-2101.09881/CutDownCalculus.lean`: cut-down Cuntz calculus, Theorem 2.3 (1) and (3),
  subadditivity, and approximate-orthogonality superadditivity in $\mathrm{W}(A)$.
- `Papers/arxiv-2101.09881/SimpleCorners.lean`: simplicity of matrix amplifications and nonzero
  projection corners, and Cuntz fullness in simple unital $C^*$-algebras.
- `Papers/arxiv-2101.09881/PurelyPositive.lean`: purely positive elements, Theorem 2.3 (2), and
  completely positive pushforwards of diagonal compressions.
- `Papers/arxiv-2101.09881/MatrixCPApprox.lean`: matrix amplification of completely positive
  approximate embeddings and asymptotic morphisms.
- `Papers/arxiv-2101.09881/MoritaCuntz.lean`: Lemma 2.5 ($\mathrm{W}(\mathrm{M}_m(A)) \simeq_{+o}
  \mathrm{W}(A)$ and hereditary-subalgebra order embeddings on $\mathrm{W}(-)$).
- `Papers/arxiv-2101.09881/ATAMatrixPermanence.lean`: matrix permanence of $\mathrm{ATA}\mathcal{P}$
  (first half of Lemma 2.4).
- `Papers/arxiv-2101.09881/CornerProjectionMaps.lean` and
  `Papers/arxiv-2101.09881/ATACornerApprox.lean`: functional-calculus projection perturbations and
  compressed corner maps.
- `Papers/arxiv-2101.09881/ATACornerPermanence.lean`: hereditary corner permanence of
  $\mathrm{ATA}\mathcal{P}$ (second half of Lemma 2.4).
- `Papers/arxiv-2101.09881/ATAStableFiniteness.lean`: inheritance of stable finiteness
  (`InATAClass.isStablyFinite`) and universal refutation of `InLiteralATAClass`.
- `Papers/arxiv-2101.09881/CutDownApprox.lean`: asymptotic commutation of continuous functional
  cut-downs with approximate embeddings and asymptotic morphisms.
- `Papers/arxiv-2101.09881/NestedCornerCuntz.lean`: projection cancellation under stable finiteness,
  orthogonal positive complements, and two-stage nested-corner cut-down bounds.
- `Papers/arxiv-2101.09881/ComparisonCases.lean`, `Papers/arxiv-2101.09881/ComparisonCaseII.lean`,
  and `Papers/arxiv-2101.09881/ComparisonEngine.lean`: Stage-1 pushforward-pullback lemmas, Cases I,
  II, and III (subcases III.I–III.III), and matrix-stabilized $(r, k, l)$-comparison in
  $\mathrm{W}(A)$.
- `Papers/arxiv-2101.09881/BetaComparison.lean`: Theorem 3.1 (`HasBetaComparison.of_inATAClass`).
- `Papers/arxiv-2101.09881/WinterComparison.lean`: Theorem 3.2 (`HasWinterComparison.of_inATAClass`),
  Corollary 3.3 (`IsAlmostUnperforated.of_inATAClass`), $\mathrm{W}(\mathbb{C}) \simeq_{+o}
  \mathbb{N}$, and noncommutative matrix non-vacuity witnesses.
