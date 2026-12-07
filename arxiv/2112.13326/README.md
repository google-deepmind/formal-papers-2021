# Compatibility and Companions for Leonard Pairs (`arXiv:2112.13326v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Kazumasa Nomura and Paul Terwilliger, *Compatibility and
companions for Leonard pairs* (`arXiv:2112.13326v1`), verified strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *Compatibility and companions for Leonard pairs*
- **Author(s)**: Kazumasa Nomura, Paul Terwilliger
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2112.13326 (`arXiv:2112.13326v1`); arXiv math.RA (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Formalized scope**: Covers all compiled mathematical content in Sections 2–30 of
  `main.tex` (`arXiv:2112.13326v1`, lines 503–6027, together with
  the Section 1 introductory definitions `Matrix.IsIrredTridiagonal`,
  `Module.End.FormsLeonardPair`, `Module.End.ParamArray`, and overview results proved in
  Sections 12–30), including all definitions, remarks, intermediate lemmas, propositions,
  theorems, and corollaries, plus concrete intended-domain non-vacuity witnesses across diameters
  $d = 0, 1, 2, 3, 4$ and types $\mathrm{O}, \mathrm{I}, \mathrm{II}, \mathrm{III}^+, \mathrm{III}^-, \mathrm{IV}$.
- **Shared canonical carriers**: Stated directly on the canonical `PaperLib` Leonard-pair and
  Leonard-system carriers (`FormsLeonardPair`, `LeonardSys`, `ParamArray`, `ParamArray.IsAdmissible`,
  `ParamArray.fundConst`, `ParamArray.invVal`, `LeonardSys.firstSplitSeq`,
  `LeonardSys.secondSplitSeq`, `LeonardSys.interA`, `LeonardSys.interX`, `IsBidiagonal`) under
  `PaperLib.LinearAlgebra.LeonardPair.*`.
- **Namespace**: Every declaration in `Papers/arxiv_2112_13326/` lives strictly inside
  `namespace Papers.arxiv_2112_13326`, exported via [`Papers/arxiv_2112_13326.lean`](Papers/arxiv_2112_13326/).
- **Formalization notes**: Five statement refinements in `arXiv:2112.13326v1` are documented with
  compiling Lean counterexamples on genuine carriers and sharp repaired theorems below under
  [`## Formalization Notes`](#formalization-notes).

## Formalization Notes

All references below are to the compiled text of Kazumasa Nomura and Paul Terwilliger,
*Compatibility and companions for Leonard pairs*, `arXiv:2112.13326v1`
(`main.tex`).

1. **Section 6, Lemma 6.21 (`main.tex:1744–1756`; unlabelled prose at `main.tex:2292`, `arXiv:2112.13326v1`)**

   - **Observation**: Lemma 6.21 states that if $M \in \mathrm{Mat}_{d+1}(\mathbb{F})$ represents
     $A$ with respect to a basis $\{v_i\}_{i=0}^d$ satisfying Definition 6.1(i) (i.e., $A^*$ is
     diagonal and $A$ is irreducible tridiagonal with respect to $\{v_i\}_{i=0}^d$), then
     $M_{i, i} = a_i$ ($0 \le i \le d$) and $M_{i, i-1} M_{i-1, i} = x_i$ ($1 \le i \le d$).
     Unlike the cited source (`[T:qRacah, Lemma 7.2]`), the hypothesis omits
     $v_i \in E^*_i V$ ($0 \le i \le d$). Reversing any basis satisfying Definition 6.1(i) yields a
     second basis satisfying Definition 6.1(i) adapted to $\Phi^\downarrow$
     ($v_i \in E^*_{d-i} V$), for which $M_{i, i} = a_{d-i}$ and
     $M_{i, i-1} M_{i-1, i} = x_{d-i+1}$. Similarly, at `main.tex:2292`, the basis isomorphism
     $\flat$ sends $\mathcal{S} \mapsto \mathbb{S}$ when $v_i \in E^*_i V$, whereas for a basis
     adapted to $\Phi^\downarrow$ it sends $\mathcal{S} \mapsto (-1)^d \mathbb{S}$ (while
     $(A^\flat)^\vee = (A^\vee)^\flat$ holds without assuming $v_i \in E^*_i V$).
   - **Lean counterexample**: `Papers.arxiv_2112_13326.exists_counterexample_lem_ai0` in
     [`LeonardBond.lean`](Papers/arxiv_2112_13326/LeonardBond.lean) constructs a diameter $d = 1$ Leonard system $\Phi$ on
     $\mathbb{Q}^2$ and a basis $b$ satisfying `IsLeonardBasis Φ.Astar Φ.A b` with
     `LinearMap.toMatrix b b Φ.A 0 0 ≠ Φ.interA 0`.
   - **Repaired formalization**: `Papers.arxiv_2112_13326.toMatrix_A_entries_of_mem_range_Estar`
     proves the stated entries under `∀ i, b i ∈ LinearMap.range (Φ.Estar i)`;
     `Papers.arxiv_2112_13326.toMatrix_A_entries_of_isLeonardBasis` proves the exact disjunction
     for arbitrary Definition 6.1(i) bases; and `Papers.arxiv_2112_13326.toMatrix_leonardSysAltSign`
     / `Papers.arxiv_2112_13326.toMatrix_leonardSysAltSign_of_isLeonardBasis` treat
     $\mathcal{S}^\flat$ analogously.

2. **Section 7, Lemma 7.2 (`main.tex:2109–2124`, `arXiv:2112.13326v1`)**

   - **Observation**: Lemma 7.2 states that if $\mathrm{Char}(\mathbb{F}) \neq 2$, then a Leonard
     system $\Phi$ is bonded to itself ($\Phi^\vee = \Phi$) if and only if $\Phi$ is bipartite.
     Whenever $\mathrm{Char}(\mathbb{F}) \neq 2$ and $d \ge 1$, Lemma 7.3 shows that $\Phi^\vee$
     has eigenvalue sequence $\{-\theta_i\}_{i=0}^d$; thus $\Phi^\vee = \Phi$ would force
     $\theta_i = -\theta_i$, hence $\theta_i = 0$ for all $0 \le i \le d$, contradicting
     $\theta_0 \neq \theta_1$.
   - **Lean counterexample**: `Papers.arxiv_2112_13326.exists_counterexample_lem_bondLS4` in
     [`LeonardBond.lean`](Papers/arxiv_2112_13326/LeonardBond.lean) exhibits a diameter $d = 1$ bipartite Leonard system
     $\Phi$ on $\mathbb{Q}^2$ over $\mathbb{Q}$ (`ringChar ℚ ≠ 2`) satisfying
     `¬ IsLeonardSysBonded Φ Φ` and `IsLeonardSysBonded Φ Φ.ddown`.
   - **Repaired formalization**: `Papers.arxiv_2112_13326.not_isLeonardSysBonded_self_of_one_le`
     proves that no Leonard system with $d \ge 1$ and $\mathrm{Char}(\mathbb{F}) \neq 2$ is
     self-bonded; `Papers.arxiv_2112_13326.leonardSysBondPartner_A_eq_self_iff_isBipartite` proves
     $(\Phi^\vee).A = \Phi.A$ if and only if $\Phi$ is bipartite (explaining why the Leonard-pair
     counterpart, Lemma 7.7, holds verbatim); and
     `Papers.arxiv_2112_13326.isLeonardSysBonded_ddown_iff_isBipartite_of_ringChar_ne_two`
     establishes the exact equivalence $\Phi^\vee = \Phi^\Downarrow \iff \Phi$ is bipartite for all
     $d \ge 0$.

3. **Section 25, Lemma 25.4 (`main.tex:5299–5320`, `arXiv:2112.13326v1`)**

   - **Observation**: In the table of basic sequences for type $\mathrm{III}^-$ (odd $d \ge 3$),
     `main.tex:5307–5309` list the basic sequence of $\Phi^\downarrow$ as
     $(\delta, s, h, \delta^*, s^*, -h^*, \tau)$ and that of $\Phi^\Downarrow$ as
     $(\delta, s, -h, \delta^*, s^*, h^*, \tau)$. Because $d$ is odd in type $\mathrm{III}^-$,
     $i$ and $d - i$ have opposite parity, so index reversal $i \mapsto d - i$ negates $s^*$
     (for $\Phi^\downarrow$) and $s$ (for $\Phi^\Downarrow$) rather than $h^*$ and $h$:
     $\theta^*_{d-i} = \delta^* + (-s^*) + h^*(i - d/2)$ for even $i$ and
     $\theta_{d-i} = \delta + (-s) + h(i - d/2)$ for even $i$. The actual basic sequences are
     $(\delta, s, h, \delta^*, -s^*, h^*, \tau)$ for $\Phi^\downarrow$ and
     $(\delta, -s, h, \delta^*, s^*, h^*, \tau)$ for $\Phi^\Downarrow$.
   - **Lean counterexamples**:
     `Papers.arxiv_2112_13326.exists_counterexample_lem_type3_minus_paramDown` (over
     $\overline{\mathbb{Q}}$) and
     `Papers.arxiv_2112_13326.exists_counterexample_lem_type3_minus_paramDown_rat` (over
     $\mathbb{Q}$) in [`TypeIIIMinusParam.lean`](Papers/arxiv_2112_13326/TypeIIIMinusParam.lean) construct diameter
     $d = 3$ type-$\mathrm{III}^-$ Leonard systems refuting both printed rows simultaneously.
   - **Repaired formalization**:
     `Papers.arxiv_2112_13326.IsLeonardSysTypeIIIMinusBasicSeq.down` and
     `Papers.arxiv_2112_13326.IsLeonardSysTypeIIIMinusBasicSeq.ddown` in
     [`TypeIIIMinusParam.lean`](Papers/arxiv_2112_13326/TypeIIIMinusParam.lean) establish the exact basic sequences used in
     Section 26 (`TypeIIIMinusCompanions.lean`).

4. **Section 28, Lemma 28.3 (`main.tex:5769–5790`, `arXiv:2112.13326v1`)**

   - **Observation**: The definition of the type-$\mathrm{IV}$ basic sequence (`main.tex:5723`) and
     `main.tex:5765` order the type-$\mathrm{IV}$ basic sequence as
     $(\delta, h, s, \delta^*, h^*, s^*, r)$, whereas all three rows of the table in Lemma 28.3
     (`main.tex:5777–5781`) swap positions $2 \leftrightarrow 3$ ($h, s$ written as $s, h$) and
     positions $5 \leftrightarrow 6$ ($h^*, s^*$ written as $s^*, h^*$), including the third row
     $\Phi^\vee$ (even though $\Phi^\vee = \Phi$ in characteristic $2$).
   - **Lean counterexample**: `Papers.arxiv_2112_13326.exists_counterexample_lem_type4_paramDown`
     in [`TypeIVParam.lean`](Papers/arxiv_2112_13326/TypeIVParam.lean) constructs a type-$\mathrm{IV}$ Leonard system over
     $\overline{\mathbb{F}_2}$ with $h = h^* = 1$ and $s = s^* = r = \omega$
     ($\omega^2 + \omega + 1 = 0$, so $h \neq s$), refuting all three printed rows simultaneously by
     uniqueness of the type-$\mathrm{IV}$ basic sequence.
   - **Repaired formalization**:
     `Papers.arxiv_2112_13326.IsLeonardSysTypeIVBasicSeq.down`,
     `Papers.arxiv_2112_13326.IsLeonardSysTypeIVBasicSeq.ddown`, and
     `Papers.arxiv_2112_13326.IsLeonardSysTypeIVBasicSeq.bondPartner` in
     [`TypeIVParam.lean`](Papers/arxiv_2112_13326/TypeIVParam.lean) prove the exact basic sequences
     $(\delta, h, s, \delta^* + h^* s^*, h^*, s^*, r + s^* + s s^*)$,
     $(\delta + h s, h, s, \delta^*, h^*, s^*, r + s + s s^*)$, and
     $(\delta, h, s, \delta^*, h^*, s^*, r)$, respectively.

5. **Section 29 (`main.tex:5963`) and Section 30 (`main.tex:6004–6007`, `arXiv:2112.13326v1`): Scalar shift $\zeta$ in the first type-$\mathrm{IV}$ compatibility branch**

   - **Observation**: Under the first type-$\mathrm{IV}$ compatibility branch
     ($h' = h$, $s' = s$, and either $r' = r$ or $r' = r + s + s s^*$),
     `main.tex:5961–5962` state correctly that there exists $\zeta \in \mathbb{F}$ such that
     $B = A + \zeta I$. `main.tex:5963` then asserts $\zeta = \delta' - \delta$, and Section 30
     (`main.tex:6006–6007`) concludes $B = A + (\delta' - \delta) I$ and $K = (\delta - \delta') I$
     whenever this branch holds. While $\zeta = \delta' - \delta$ holds in the first
     subcase $r' = r$, in the second subcase $r' = r + s + s s^*$ the system $\Phi'$ is an affine
     scalar shift of $\Phi^\Downarrow$, whose initial eigenvalue is $\theta_3 = \delta + h s$ rather
     than $\delta$ (`IsLeonardSysTypeIVBasicSeq.ddown`). Since $\mathrm{Char}(\mathbb{F}) = 2$ and
     $h s \neq 0$, the second subcase always satisfies $B = A + (\delta' - \delta + h s) I$ and
     $K = (\delta - \delta' + h s) I$, with $B \neq A + (\delta' - \delta) I$ and
     $K \neq (\delta - \delta') I$.
   - **Lean counterexample**: `Papers.arxiv_2112_13326.exists_counterexample_type4_sol1_shift` in
     [`TypeIVCompanions.lean`](Papers/arxiv_2112_13326/TypeIVCompanions.lean) constructs compatible matrices $A = B$ in
     $\Omega(\theta^*)$ over $\overline{\mathbb{F}_2}$ with associated type-$\mathrm{IV}$ Leonard
     systems $\Phi$ and $\Phi' = \Phi^\Downarrow$ satisfying $h' = h$, $s' = s$, and
     $r' = r + s + s s^*$, yet $B \neq A + (\delta' - \delta) I$ and
     $K = 0 \neq (\delta - \delta') I$.
   - **Repaired formalization**:
     `Papers.arxiv_2112_13326.eq_add_sub_smul_one_of_typeIV_sol1_left`,
     `Papers.arxiv_2112_13326.eq_add_sub_add_mul_smul_one_of_typeIV_sol1_right`,
     `Papers.arxiv_2112_13326.typeIV_sol1_iff_exists_eq_add_smul_one`,
     `Papers.arxiv_2112_13326.companion_eq_of_typeIV_sol1_disj`, and
     `Papers.arxiv_2112_13326.companion_eq_of_typeIV_sol1_ite` in
     [`TypeIVCompanions.lean`](Papers/arxiv_2112_13326/TypeIVCompanions.lean) prove both subcases sharply.

## Section-to-Module Mapping

| Source Sections (`main.tex`) | Lean Module | Mathematical Content |
| :--- | :--- | :--- |
| Secs 2–4 (lines 503–899) | [`TridiagonalEquiv.lean`](Papers/arxiv_2112_13326/TridiagonalEquiv.lean) | Multiplicity-free commutants, Skolem–Noether, `IsDiagEquiv`, subdiagonal normalization |
| Sec 5 & Note 6.3 (lines 901–1154) | [`MatrixBond.lean`](Papers/arxiv_2112_13326/MatrixBond.lean) | Matrix bond relation (`IsBonded`, `bondPartner`) and diameter $d = 0$ remark |
| Secs 6–7 (lines 1120–2324) | [`LeonardBond.lean`](Papers/arxiv_2112_13326/LeonardBond.lean) | Leonard pair/system matrix bridges, `leonardSysBondPartner`, `IsBondedLeonardSys`, `IsBondedLeonardPair`, counterexamples (Lemmas 6.21 and 7.2) |
| Secs 8, 9, 11 (lines 2325–2819) | [`CompatiblePairs.lean`](Papers/arxiv_2112_13326/CompatiblePairs.lean) | `IsCompatibleLeonardPair`, `IsLeonardCompanion`, `omegaSet`, `IsOmegaCompatible`, `IsOmegaCompanion` |
| Secs 6–7 invariants, 10, 12, 14 (companion diagonal identity), 15 (lines 1398–3421) | [`OmegaCharacterization.lean`](Papers/arxiv_2112_13326/OmegaCharacterization.lean) | $\beta$, $\kappa$, eigenvalue comparisons, bond on $\Omega$, `IsOmegaLeonardSys`, compatibility characterization theorem, shift and bond-partner propositions, type O companions |
| Secs 13–14 `(R, S, T)` defs (lines 3036–3238) | [`LeonardType.lean`](Papers/arxiv_2112_13326/LeonardType.lean) | `LeonardType`, `HasParamArrayType`, `HasLeonardSysType`, existence of $q$ with $q^2 + q^{-2} = \beta$, `(R, S, T)` framework & denominator nonvanishing |
| Sec 16 & Sec 14 type $\mathrm{I}$ (lines 3443–3657) | [`TypeIParam.lean`](Papers/arxiv_2112_13326/TypeIParam.lean) | Type $\mathrm{I}$ parameter arrays, basic sequences, `(R, S, T)` split-product identity, $\kappa$-compatibility criterion |
| Secs 17–18 (lines 3658–4115) | [`TypeICompanions.lean`](Papers/arxiv_2112_13326/TypeICompanions.lean) | Type $\mathrm{I}$ compatibility equations, solutions ($\mathrm{char}(F) \neq 2$ and $\mathrm{char}(F) = 2$), companions |
| Sec 19 & Sec 14 type $\mathrm{II}$ (lines 4139–4352) | [`TypeIIParam.lean`](Papers/arxiv_2112_13326/TypeIIParam.lean) | Type $\mathrm{II}$ parameter arrays, basic sequences, `(R, S, T)` split-product identity, $\kappa$-compatibility criterion |
| Secs 20–21 (lines 4353–4653) | [`TypeIICompanions.lean`](Papers/arxiv_2112_13326/TypeIICompanions.lean) | Type $\mathrm{II}$ compatibility equations, solutions, reduced companions |
| Sec 22 & Sec 14 type $\mathrm{III}^+$ (lines 4670–4927) | [`TypeIIIPlusParam.lean`](Papers/arxiv_2112_13326/TypeIIIPlusParam.lean) | Type $\mathrm{III}^+$ parameter arrays, basic sequences, `(R, S, T)` split-product identity, $\kappa$-compatibility criterion |
| Secs 23–24 (lines 4928–5120) | [`TypeIIIPlusCompanions.lean`](Papers/arxiv_2112_13326/TypeIIIPlusCompanions.lean) | Type $\mathrm{III}^+$ compatibility equations, solutions, reduced companions |
| Sec 25 & Sec 14 type $\mathrm{III}^-$ (lines 5144–5397) | [`TypeIIIMinusParam.lean`](Papers/arxiv_2112_13326/TypeIIIMinusParam.lean) | Type $\mathrm{III}^-$ parameter arrays, repaired Lemma 25.4, counterexamples, `(R, S, T)` split-product identity, $\kappa$-compatibility criterion |
| Secs 26–27 (lines 5398–5639) | [`TypeIIIMinusCompanions.lean`](Papers/arxiv_2112_13326/TypeIIIMinusCompanions.lean) | Type $\mathrm{III}^-$ compatibility equations, solutions, reduced companions |
| Sec 28 & Sec 14 type $\mathrm{IV}$ (lines 5657–5845) | [`TypeIVParam.lean`](Papers/arxiv_2112_13326/TypeIVParam.lean) | Type $\mathrm{IV}$ parameter arrays, repaired Lemma 28.3, counterexample, `(R, S, T)` split-product identity, $\kappa$-compatibility criterion |
| Secs 29–30 (lines 5846–6028) | [`TypeIVCompanions.lean`](Papers/arxiv_2112_13326/TypeIVCompanions.lean) | Type $\mathrm{IV}$ compatibility equations, repaired first-branch scalar shift, counterexample, companions |
| Sec 14 unified (lines 3119–3356) | [`KappaRefinement.lean`](Papers/arxiv_2112_13326/KappaRefinement.lean) | Unified `(R, S, T)` split-product identity, $\kappa$-compatibility theorem and corollary, and companion diagonal identity across all $d \ge 1$ and types $\mathrm{I}$–$\mathrm{IV}$, plus $d = 0, 1, 2, 3$ witnesses |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2112_13326
```
