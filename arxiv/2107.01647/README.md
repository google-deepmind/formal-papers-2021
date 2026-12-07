# Symmetry Analysis for the $(2+1)$ Generalized Quantum Zakharov–Kuznetsov Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Andronikos Paliathanasis and P. G. L. Leach, *"Symmetry analysis for
the $2+1$ generalized quantum Zakharov-Kuznetsov equation"* (`arXiv:2107.01647v1`), establishing
every Lie point symmetry classification, Lie algebra structure and non-isomorphism theorem,
adjoint representation table, one-dimensional optimal system, similarity reduction, Hamiltonian
quadrature periodic-wave theorem, planar equilibrium stability result, and time-varying symmetry
classification under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry`s.

## Formalization Notes

### Statement Discrepancies and Formalization Notes (`arXiv:2107.01647v1`)

This document records the compiled statement discrepancies, repaired formulations, and minor
typographical notes encountered while formalizing Andronikos Paliathanasis and P. G. L. Leach,
*"Symmetry analysis for the $2+1$ generalized quantum Zakharov-Kuznetsov equation"*
(`arXiv:2107.01647v1`, `main.tex`, published in *Phys. Scr.* 96
105210, 2021, DOI `10.1088/1402-4896/ac0dff`). Every discrepancy below is formalized with a
compiling genuine-carrier counterexample and sharp repaired theorem in `Papers.arxiv_2107_01647`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Scaling Generator $X_5$ for the Standard qZK Equation (Section 3)

- **Source location**: `main.tex`, lines 278–279 (Section 3).
- **Printed statement**: The fifth symmetry generator of $u_t + u u_z + u_{zzz} + u_{xxz} = 0$
  (Eq. (1)) is printed as $X_5 = 3t\,\partial_t + x\,\partial_x + z\,\partial_z$.
- **Discrepancy and repair**: On jet solutions, the third prolongation of
  `symX5Printed = 3t ∂_t + x ∂_x + z ∂_z` leaves a residual $+2 u u_z$ (which vanishes identically
  only when an extra $-2u\,\partial_u$ term is present), and `[X_4, symX5Printed]` has zero
  $\partial_u$-component so the printed basis is not closed under the Lie bracket. The exact fifth
  Lie point symmetry is `symX5 = 3t ∂_t + x ∂_x + z ∂_z - 2u ∂_u`, which reproduces the source's
  own Table 1 and Table 2 (`[X_4, X_5] = -2X_4`,
  `Ad(exp(ε X_5)) X_4 = e^{-2ε} X_4`).
- **Lean declarations**:
  - Printed generator & refutations (`Generators.lean`, `QzkSymmetries.lean`): `symX5Printed`,
    `prolong3Action_symX5Printed_qzkPde`, `symX5Printed_prolong3Action_witness`,
    `not_isScalarPde3SymmetryOn_symX5Printed_fieldDom`, `not_isScalarPde3SymmetryOn_symX5Printed_qzkPde`,
    `lie_sX4_symX5Printed_not_mem`.
  - Repair & completeness (`QzkSymmetries.lean`): `symX5`, `isScalarPde3SymmetryOn_symX5_qzkPde`,
    `isScalarPde3SymmetryOn_qzkPde_iff`, `qzk_table1`.

---

### 2. Power-Law Scaling Generator $X_4^B$ (Section 4.2)

- **Source location**: `main.tex`, lines 549–551 (Case B,
  $f(u) = u^\mu + u_0$).
- **Printed statement**: $X_4^B$ is printed as
  $3t\,\partial_t + x\,\partial_x + (z + 2u_0 t)\,\partial_z - \frac{u}{\mu}\,\partial_u$.
- **Discrepancy and repair**: Since $X_4^B$ rescales $u^\mu$ by $t^{-2/3}$ while $u_t$ and $u_{zzz}$
  scale by $t^{-5/3}$, $u^\mu$ must scale with exponent $-2/3$, requiring $-2u/\mu\,\partial_u$
  rather than $-u/\mu\,\partial_u$. On $u > 0$, `symX4BPrinted` leaves a nonzero residual on-shell.
  The exact generator is
  `symX4B μ u₀ = 3t ∂_t + x ∂_x + (z + 2 u₀ t) ∂_z - (2 u / μ) ∂_u`.
- **Lean declarations** (`Generators.lean`, `GroupClassification.lean`):
  - Refutation: `symX4BPrinted`, `not_isScalarPde3SymmetryOn_symX4BPrinted`.
  - Repair & classification: `symX4B`, `isScalarPde3SymmetryOn_symX4B_genQzkPde`,
    `isScalarPde3SymmetryOn_caseB_iff`, `proposition1_group_classification`.

---

### 3. Adjoint Table Row 4 in Case C (Table 9, Section 4.3)

- **Source location**: `main.tex`, lines 672–675 (Table 9).
- **Printed statement**: Row 4 (`Ad(exp(ε X_4^C)) X_j`) is printed with $e^{2\varepsilon}$ in the
  $X_3$-correction of `Ad(exp(ε X_4^C)) X_1`, and with $e^\varepsilon X_2$ and $e^\varepsilon X_3$
  in columns 2 and 3.
- **Discrepancy and repair**: Since `[X_2, X_4^C] = 2κ X_2`, `[X_3, X_4^C] = 2κ X_3`, and
  `[X_1, X_4^C] = 6κ X_1 + (4κ u_0 - 1) X_3`, integrating $\frac{d}{d\varepsilon}\mathrm{Ad}(\exp(\varepsilon X_4^C)) = -\mathrm{ad}_{X_4^C}$ yields factors of $e^{2\kappa\varepsilon}$ (not $e^{2\varepsilon}$ or $e^\varepsilon$). When $4\kappa u_0 \neq 1$, the printed row is not even a Lie algebra automorphism; when $\kappa \neq 1/2$, its derivative at $\varepsilon = 0$ on $X_2$ disagrees with $[X_2, X_4^C]$.
- **Lean declarations** (`ClassificationOptimalSystems.lean`):
  - Refutations: `adExpCaseC4Printed`, `adExpCaseC4Printed_deriv_ne_neg_ad_X2`,
    `adExpCaseC4Printed_not_lieHom`.
  - Repair: `adExpCaseC_row4`, `adExpCaseC_table`.

---

### 4. Morozov–Mubarakzyanov Algebra Identifications (Section 3, Table 3, Sections 4.1–4.5)

- **Source locations**: `main.tex`, line 283 (Section 3), lines
  420–453 (Proposition 1 and Table 3), and lines 474, 566, 628, 693, 702–706.
- **Printed statements**:
  - **4a (Section 3, line 283; Table 3, line 443)**: `qzkLieAlg` is described as
    $A_{4,2} \oplus A_1$.
  - **4b (Section 4.1, lines 445, 474)**: `caseALieAlg u₀` (the finite 5D symmetry subalgebra of
    Case A) is described as $A_{3,1} \oplus 2A_1$ (and in Proposition 1, line 422, as $A_{4,2} \oplus A_1$).
  - **4c (Sections 4.2–4.5, lines 447–451, 566, 628, 693, 702–706)**: Cases B, C, D, and E are all
    described as $A_{4,2}$ (and Case E is described as the 4D subalgebra of the standard qZK algebra,
    citing $X_5$ on line 706).
- **Discrepancy and structural repairs**:
  - **4a**: `qzkLieAlg` has trivial center (`center ℝ qzkLieAlg = ⊥`) and is therefore indecomposable:
    it is not isomorphic to any direct product $L_4 \times \mathbb{R}$. Its 4D derived ideal
    $[G_5, G_5]$ is nilpotent and isomorphic to `TauCeti.heisenberg ℝ × ℝ` ($A_{3,1} \oplus A_1$),
    making `qzkLieAlg` a semidirect extension of the non-abelian 4D nilpotent ideal $A_{3,1} \oplus A_1$
    by the derivation $\mathrm{diag}(3, 1, 1, -2)$ on $(X_1, X_2, X_3, X_4)$ (not $A_{4,2} \oplus A_1$).
  - **4b**: `caseALieAlg u₀` is isomorphic to `DiagScaleLie4 × ℝ` ($A_{4,5}^{1/3,1/3} \oplus A_1$,
    solvable, non-nilpotent, 1D center spanned by $X_4^A$), hence not isomorphic to the nilpotent
    algebra $A_{3,1} \oplus 2A_1$, nor to $A_{4,2}^a \oplus A_1$, nor to `JordanSolvable3Ext × ℝ`.
  - **4c**: Cases B, C, and D are pairwise isomorphic to `DiagScaleLie4` ($A_{4,5}^{1/3,1/3}$: diagonal
    eigenvalues $(3, 1, 1)$ on the abelian nilradical, non-nilpotent, trivial center), which is not
    isomorphic to `MubarakzyanovA42 a` ($A_{4,2}^a$, which has a $2 \times 2$ Jordan block) or to
    `JordanSolvable3Ext` ($A_{3,2} \oplus A_1$). Case E (`caseELieAlg`) is nilpotent of class $2$
    with 2D center and is isomorphic to `TauCeti.heisenberg ℝ × ℝ` ($A_{3,1} \oplus A_1$), so it is
    not isomorphic to $A_{4,2}^a$, `JordanSolvable3Ext`, or `DiagScaleLie4` (hence distinct from
    Cases B–D); moreover, $X_5 \notin \text{caseELieAlg}$.
- **Lean declarations** (`SolvableModels.lean`, `QzkSymmetries.lean`, `ClassificationAlgebras.lean`):
  - **4a**: `center_qzkLieAlg_eq_bot`, `isEmpty_qzkLieAlg_equiv_prod_real`,
    `isEmpty_qzkLieAlg_equiv_mubarakzyanovA42_prod`,
    `isEmpty_qzkLieAlg_equiv_jordanSolvable3Ext_prod`, `derivedSeriesOneQzkEquivHeisenbergProd`,
    `isNilpotent_derivedSeries_one_qzkLieAlg`, `nilradical_maximality_qzkLieAlg`.
  - **4b**: `caseAEquivDiagScaleProd`, `caseALieAlg_structure`,
    `not_nonempty_caseA_equiv_heisenberg_prod`, `not_nonempty_caseA_equiv_mubarakzyanovA42_prod`,
    `not_nonempty_caseA_equiv_jordanSolvable3Ext_prod`.
  - **4c**: `caseBEquivDiagScale`, `caseCEquivDiagScale`, `caseDEquivDiagScale`,
    `caseEEquivHeisenbergProd`, `caseBLieAlg_structure`, `isNilpotent_caseELieAlg`,
    `sX5_not_mem_caseELieAlg`, `not_nonempty_caseB_equiv_mubarakzyanovA42`,
    `not_nonempty_caseB_equiv_jordanSolvable3Ext`, `not_nonempty_caseC_equiv_mubarakzyanovA42`,
    `not_nonempty_caseC_equiv_jordanSolvable3Ext`, `not_nonempty_caseD_equiv_mubarakzyanovA42`,
    `not_nonempty_caseD_equiv_jordanSolvable3Ext`, `not_nonempty_caseE_equiv_mubarakzyanovA42`,
    `not_nonempty_caseE_equiv_jordanSolvable3Ext`, `not_nonempty_caseE_equiv_diagScale`,
    `not_nonempty_caseE_equiv_caseB`.

---

### 5. One-Dimensional Optimal Systems (Sections 3 and 4.1–4.5)

- **Source locations**: `main.tex`, lines 338–348 (qZK), lines
  480–491 (Case A), lines 558–565 (Case B), line 629 (Case C), line 694 (Case D), lines 704–706
  (Case E).
- **Discrepancies and repaired optimal systems**:
  - **5a (qZK, lines 338–348)**: The printed 14-family list has adjoint and scaling redundancies
    under $\mathrm{Ad}(\exp(\varepsilon X_4))$, $\mathrm{Ad}(\exp(\varepsilon X_1))$, and
    $\mathrm{Ad}(\exp(\varepsilon X_5))$: e.g. $X_1 + \alpha X_3 \sim X_1$,
    $X_3 + \alpha X_4 \sim X_4$ ($\alpha \neq 0$),
    $X_1 + \alpha X_2 + \beta X_3 \sim X_1 + \alpha X_2$,
    $X_2 + \alpha X_3 + \beta X_4 \sim X_2 + \beta X_4$ ($\beta \neq 0$), while $X_1 + \alpha X_2$
    ($\alpha > 0$) rescales to $X_1 + X_2$ and $X_2 + \alpha X_4$ ($\alpha > 0$) rescales to
    $X_2 + X_4$. The exact irredundant 1D optimal system `optimalSetQzk` consists of the discrete
    representatives $\{X_5, X_1, X_1 \pm X_2, X_4, X_2 \pm X_4, X_3\}$ together with the three
    1-parameter families $\{X_1 + \alpha X_2 \pm X_4\}_{\alpha \in \mathbb{R}}$ and
    $\{X_2 + \alpha X_3\}_{\alpha \in \mathbb{R}}$.
  - **5b (Case A, lines 480–491)**: In addition to internal redundancies, every printed vector field
    has either zero $X_5^A$-component or zero $X_4^A$-component, whereas the genuine 1D orbit of
    $X_5^A + X_4^A$ stabilizes both components simultaneously under $\mathrm{Int}(\text{caseALieAlg})$,
    so the printed list fails completeness. The repaired exact system `optimalSetCaseA` is
    transferred from `DiagScaleLie4 × ℝ`.
  - **5c (Cases B–D, lines 558–565, 629, 694)**: The printed list keeps $X_1 + \beta X_4^{B,C,D}$
    ($\beta \neq 0$), which is conjugate to $\beta X_4^{B,C,D}$ via $\mathrm{Ad}(\exp(\varepsilon_1 X_1)) \circ \mathrm{Ad}(\exp(\varepsilon_3 X_3))$, and keeps unscaled $X_1 + \alpha X_2$ for all $\alpha \in \mathbb{R}$ when $u_0 = 0$. The repaired exact systems `optimalSetCaseB`, `optimalSetCaseC`, and `optimalSetCaseD` have the 6 canonical strata of `DiagScaleLie4` (`diagOptimalSet`).
  - **5d (Case E, lines 704–706)**: Case E is isomorphic to `TauCeti.heisenberg ℝ × ℝ`, not the 5D
    qZK algebra, and in Case E $X_1 + \alpha X_3$ is conjugate to $X_1$ via
    $\mathrm{Ad}(\exp(-\alpha X_4^E))$. Its exact 4-stratum optimal system is `optimalSetCaseE`:
    $\{X_1 + \alpha X_2 + \beta X_4^E\} \cup \{X_4^E + \alpha X_2\} \cup \{X_2 + \alpha X_3\} \cup \{X_3\}$.
- **Lean declarations** (`ModelOptimalSystems.lean`, `QzkOptimalSystem.lean`,
  `ClassificationOptimalSystems.lean`):
  - Exact optimal systems: `isOptimalOneDimSystem_qzk`, `isOptimalSubalgebraSystem_qzk`,
    `isOptimalOneDimSystem_caseA`, `isOptimalOneDimSystem_caseB`, `isOptimalOneDimSystem_caseC`,
    `isOptimalOneDimSystem_caseD`, `isOptimalOneDimSystem_caseE`.
  - Refutations: `qzk_printed_redundancy_X1_add_X3`, `qzk_printed_redundancy_X3_add_X4`,
    `qzk_printed_redundancy_X1_add_X2_add_X3`, `qzk_printed_redundancy_X2_add_X3_add_X4`,
    `qzk_printed_redundancy_X1_add_X2_scaling`, `qzk_printed_redundancy_X2_add_X4_scaling`,
    `not_isOptimalOneDimSystem_qzk_of_printed_redundancy`,
    `not_isOptimalOneDimSystem_caseA_printed`, `caseB_printed_redundancy_X1_add_X4B`,
    `caseB_printed_redundancy_scaling`, `caseC_printed_redundancy_X1_add_X4C`,
    `caseD_printed_redundancy_X1_add_X4D`, `caseE_printed_redundancy_X1_add_X3`.

---

### 6. Travelling-Wave Invariant, First Integrals, Energy, Equilibria, and Centers (Sections 3.1.2 & 6)

- **Source locations**: `main.tex`, lines 378–405 (Section 3.1.2,
  Eqs. (16), (18)) and lines 786–805 (Section 6, Eqs. (19), (20), (21)).
- **Discrepancies and repairs**:
  1. *Joint invariant (lines 380, 790)*: Printed $y = \beta z - \gamma t + \gamma x$
     (`travWaveCoordPrinted`) is annihilated by $X_1 + \beta X_2$ only when $\gamma = 0$ or
     $\beta = 0$, and annihilated by $X_1 + \gamma X_3$ only when $\beta = 1$ or $\gamma = 0$. The
     joint invariant matching the printed PDE reductions (Eq. (16), Eq. (19)) is
     `travWaveCoord β γ w = z - γ t + (γ / β) x` (with $\beta \neq 0$).
  2. *General-$f$ first integral (line 794, Eq. (20))*: Printed as
     $(\beta^2 + \gamma^2) U_{yy} - \beta^2 (\gamma U - F(U)) U - U_1 = 0$, which carries an extra
     factor $U$ inconsistent with differentiating to Eq. (19) (and with the authors' own
     first-order system Eq. (21) on line 799). The exact first integral omits the outer $U$:
     $(\beta^2 + \gamma^2) U_{yy} - \beta^2 (\gamma U - F(U)) - U_1 = 0$.
  3. *Energy first integral (line 389)*: Printed with $-U_1 y$ instead of $-U_1 U$; $-U_1 y$ is
     not conserved along the equilibrium $U \equiv 2$ when $U_1 = 2$. The exact conserved energy is
     `qzkEnergy β γ U₁ U U_y` with $-U_1 U$.
  4. *First-order planar systems (Eq. (18), line 395; Eq. (21), line 799)*: Rewriting
     $(\beta^2 + \gamma^2) U_{yy} - \dots = 0$ as $(U_y, V_y) = (V, \dots)$ requires dividing the
     $V_y$ right-hand side by $\beta^2 + \gamma^2$ (`qzkWaveField`, `genQzkWaveField`). The printed
     systems omit this $(\beta^2 + \gamma^2)^{-1}$ factor (`qzkWaveFieldUnscaled`), which preserves
     equilibria (`qzkWaveFieldUnscaled_eq_zero_iff`) but alters non-constant trajectories whenever
     $\beta^2 + \gamma^2 \neq 1$ (`printed_eq2_unscaled_refutation`).
  5. *Equilibria, reality threshold, and saddle vs. source (lines 398–404)*: Printed as
     $U_\pm^A = \gamma \pm \sqrt{\gamma^2 - 2U_1/\beta^2}$ under $\gamma^2 \ge 2U_1/\beta^2$, with
     $U_-^+$ called a "source". In Eq. (16) / Eq. (18),
     the discriminant is $\gamma^2 + 2U_1/\beta^2$ (`+`, not `-`). Moreover, the Jacobian of Eq. (18)
     is traceless everywhere and has $\det J(U_-^A, 0) < 0$ when $\gamma^2 + 2U_1/\beta^2 > 0$, so
     $(U_-^A, 0)$ is a hyperbolic saddle (Lyapunov unstable, not a source).
  6. *Periodic-wave equilibrium inequality (lines 803–805)*: Claimed as strict $f(U_P) > \gamma$
     for any periodic solution of Eq. (21). For degenerate centers such as
     $f(u) = 3u^2$, $\gamma = 0$, $U_1 = 0$, $\beta = 1$ ($U'' = -U^3$), non-constant periodic
     travelling waves exist even though the unique equilibrium $U_P = 0$ satisfies $f(U_P) = \gamma$.
     The exact general inequality is non-strict $f(U_P) \ge \gamma$, becoming strict when all
     equilibria are non-degenerate ($f(U_P) \neq \gamma$).
- **Lean declarations** (`SimilaritySolutions.lean`):
  - Repairs: `travWaveCoord`, `actionBase_travWaveCoord_X1_add_beta_X2`,
    `actionBase_travWaveCoord_X1_add_gamma_X3`, `genQzkPde_travWaveAnsatz`,
    `travWave_thirdOrder_iff_exists_secondOrder`, `qzk_travWave_thirdOrder_iff_eq1`, `qzkEnergy`,
    `qzkEnergy_const_of_eq1`, `qzkEq1_iff_qzkWaveField`, `genQzkEq04_iff_genQzkWaveField`,
    `qzkWaveFieldUnscaled_eq_zero_iff`, `qzkEqPlus`, `qzkEqMinus`, `qzkWaveField_eq_zero_iff_roots`,
    `qzkWaveJac_trace_and_dets`, `not_isLyapunovStable_qzkEqMinus`,
    `genQzk_periodic_travWave_of_center`, `qzkEqPlus_center_and_periodic_travWave`,
    `genQzk_exists_equilibrium_of_periodic`, `genQzk_exists_strict_equilibrium_of_periodic`.
  - Refutations: `not_invariant_travWaveCoordPrinted`, `travWaveCoordPrinted_fails_genQzkPde_reduction`,
    `printed_eq04_refutation`, `printed_qzkEnergy_refutation`, `printed_eq2_unscaled_refutation`,
    `printed_qzkEquilibria_refutation`, `degenerate_center_periodic_counterexample`.

---

### 7. Time-Varying Brackets and Exceptional Conformal Symmetry (Section 5)

- **Source locations**: `main.tex`, lines 722–750 (Proposition 2 and
  commutator identities).
- **Discrepancies and repairs**:
  1. *Power-law bracket `[X_4, X_T^1]` (lines 742–743)*: Printed as `[X_4, X_T^1] = X_4`, which
     holds only when $p = 5$; for general $(p, q)$, $[X_4, X_T^1] = \frac{p - 2}{3} X_4$.
  2. *Exponential bracket `[X_4, X_T^2]` (lines 748–749)*: Printed with label `[X_4, X_T^1]` and
     value `-X_2 + (p/3) X_4`, whereas the commutator is `[X_4, X_T^2] = -X_3 + (p/3) X_4`.
  3. *Exceptional projective symmetry at `(p, q) = (1, -1)` (lines 728–731)*: For
     $\lambda(t) = t^p$, $\varepsilon(t) = t^q$ ($t > 0$), Proposition 2 lists a 4D algebra
     $\{X_2, X_3, X_4, X_T^1\}$. Solving the complete determining system reveals a fifth conformal
     time symmetry `symXTProj = t² ∂_t + t z ∂_z + (z - t u) ∂_u` exclusively at `(p, q) = (1, -1)`.
- **Lean declarations** (`TimeVarying.lean`):
  - Repairs & complete classifications: `timeVar_pow_brackets`, `timeVar_exp_brackets`,
    `symXTProj`, `isScalarPde3SymmetryOn_symXTProj`, `timeVar_pow_1_neg1_proj_brackets`,
    `isScalarPde3SymmetryOn_timeVar_pow_iff`, `isScalarPde3SymmetryOn_timeVar_pow_1_neg1_iff`,
    `isScalarPde3SymmetryOn_timeVar_exp_iff`, `isScalarPde3SymmetryOn_timeVar_generic_iff`.
  - Refutations: `timeVar_pow_printed_bracket_iff`, `timeVar_pow_printed_bracket_refutation`,
    `timeVar_exp_printed_bracket_refutation`, `timeVar_exp_printed_literal_bracket_refutation`.

---

### 8. Minor Typographical and Cross-Reference Notes

- **Line 290, 314, 436, 498, 521, 573, 595, 637, 660**: Captions write "qKZ" for "qZK"; line 424
  writes "Finally Moreover".
- **Line 451 (Table 3, Case E)**: Last generator printed as $X_4$ instead of $X_4^E$
  (similarly line 700 prints $X_4 = t\partial_z + u\partial_u$ instead of $X_4^E$, and line 706
  prints $X_5$ for $X_4$).
- **Line 498 & line 521 (Tables 4 and 5)**: Captions write $f(u) = f_0$ for
  $f(u) = u_0$; line 535 (`Ad(exp(ε X_5^A)) X_1`) evaluates cleanly as
  $e^{3\varepsilon} (X_1 + u_0 X_3) - u_0 e^{\varepsilon} X_3$ at $u_0 = 1$ (`adExpCaseA_u0_one`).
- **Line 554**: Cross-references Tables 4 and 5 instead of Tables 6 and 7.
- **Line 619**: Case C body prose prints $f(u) = u + \kappa u^2$ while the subsection heading,
  Table 3, `X_4^C`, and Tables 8–9 include $+ u_0$.
- **Lines 646 and 666–675 (Tables 8 and 9)**: Row/entry labels write $X_4^B$
  instead of $X_4^C$.
- **Lines 728–734 (Proposition 2)**: Coefficient functions are written $B(t), C(t)$ for
  $\lambda(t), \varepsilon(t)$ from Eq. (3); line 769 cites Eq. (2) for
  Eq. (3); line 785 writes "partial differential equation" before Eq. (19) (an ODE).

## Source & Attribution

- **Title**: *Symmetry analysis for the $2+1$ generalized quantum Zakharov-Kuznetsov equation*
- **Author(s)**: Andronikos Paliathanasis, P. G. L. Leach
- **Copyright**: Copyright © 2021 Andronikos Paliathanasis, P. G. L. Leach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.01647 (`arXiv:2107.01647v1`); DOI: https://doi.org/10.1088/1402-4896/ac0dff; Phys. Scr. 96 105210 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Key Design Notes

- **Target PDEs (`main.tex`)**:
  1. Standard $(2+1)$ qZK equation (Eq. (1)): $u_t + u u_z + u_{zzz} + u_{xxz} = 0$.
  2. Generalized $(2+1)$ qZK equation (Eq. (2)): $u_t + f(u) u_z + u_{zzz} + u_{xxz} = 0$.
  3. Time-varying $(2+1)$ qZK equation (Eq. (3)): $u_t + \delta(t) u u_z + \lambda(t) u_{zzz} + \varepsilon(t) u_{xxz} = 0$.
- **Axiom footprint**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via `lake exe axioms --module Papers.arxiv_2107_01647`.
- **Canonical carriers & semantic grounding**:
  - *Jet-bundle Lie point symmetries*: Formulated directly on `Manifold.ScalarJet3 3`, `Manifold.ScalarPdeVectorField 3`, and `Manifold.IsScalarPde3SymmetryOn` (`PaperLib.Geometry.Manifold.JetBundle.PdeSymmetry`), where the third prolongation `X.prolong3` is computed from genuine Fréchet derivatives (`fderiv ℝ`) via iterated total derivatives, paired with classical $C^3$ PDE solution predicates (`IsClassicalQzkSolOn`, `IsClassicalGenQzkSolOn`, `IsClassicalTimeVarQzkSolOn`).
  - *Lie algebras & Ovsiannikov optimal systems*: Symmetry subalgebras are realized as `LieSubalgebra ℝ SmoothPdeVec3` equipped with the genuine vector-field commutator, classified via `LieEquiv` against `DiagScaleLie4`, `MubarakzyanovA42`, `LieAlgebra.JordanSolvable3Ext` (`PaperLib.Algebra.Lie.LowDimSolvable`), and `TauCeti.heisenberg ℝ` (`TauCeti.Algebra.Lie.Heisenberg`), with 1D optimal systems proved via `LieAlgebra.IsOptimalOneDimSystem` and `LieSubalgebra.IsOptimalSubalgebraSystem` (`PaperLib.Algebra.Lie.OptimalSubalgebra`, `ProjectiveOptimalSystem`).
  - *Planar ODE stability & periodic waves*: Hyperbolic saddle instability at $(U_-^A, 0)$ and nonlinear center / Lyapunov stability at $(U_+^A, 0)$ use `ODE.IsLyapunovStable` (`PaperLib.Analysis.ODE.PlanarEquilibrium`), `ODE.IsPhaseCenter` (`PaperLib.Analysis.ODE.LienardCenter.Basic`), and Hamiltonian quadrature (`ODE.symmPeriodicSol`, `ODE.quadratureTime` in `PaperLib.Analysis.PlanarHamiltonian.Quadrature`).
- **Source discrepancies & repairs**: Seven statement discrepancies in the manuscript (scaling generators $X_5$ and $X_4^B$, Table 9 Row 4, Morozov–Mubarakzyanov algebra identifications, 1D optimal system redundancies/incompleteness, travelling-wave invariant/integrals/planar scaling/equilibria/saddle-vs-source/center inequality, and Section 5 time-varying brackets plus the $(p,q) = (1,-1)$ conformal extension) are documented with compiled counterexamples and sharp repaired theorems in [Formalization Notes](#formalization-notes).

## Module Map

Root umbrella: [`Papers/arxiv_2107_01647.lean`](Papers/arxiv_2107_01647/) (imports all 12 submodules below).

| Module | Source Correspondence | Summary |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2107_01647/Defs.lean) | Eqs. (1)–(3), Sec. 2 | 3-jet PDE residuals, classical $C^3$ solution predicates, 9-parameter affine vector field `affineGen`, prolongation calculus. |
| [`Generators.lean`](Papers/arxiv_2107_01647/Generators.lean) | Secs. 3, 4, 5 | Prolongation actions on qZK residuals, concrete generators `symX1..symXT2` (plus `symX5Printed`, `symX4BPrinted`), real Lie algebra `SmoothPdeVec3`. |
| [`DeterminingSystem.lean`](Papers/arxiv_2107_01647/DeterminingSystem.lean) | Secs. 2, 3, 4, 5 (Eqs. (9), (13)) | Master third-order Olver determining system integration (`exists_integrated_of_isScalarPde3SymmetryOn_masterQzkPde`), Case A & Ovsiannikov ODE reduction, `timeVarQzk_det_form`. |
| [`SolvableModels.lean`](Papers/arxiv_2107_01647/SolvableModels.lean) | Secs. 2, 3, 4 (Eq. (12)) | Inner automorphism subgroup `genAutGroup`, optimal-system transport, `SemidirectLie4`, `DiagScaleLie4`, `MubarakzyanovA42`, and structural non-isomorphisms. |
| [`ModelOptimalSystems.lean`](Papers/arxiv_2107_01647/ModelOptimalSystems.lean) | Secs. 3, 4 | Explicit inner automorphisms and exact 1D optimal systems for `DiagScaleLie4`, `DiagScaleLie4 × ℝ`, and `TauCeti.heisenberg ℝ × ℝ`. |
| [`QzkSymmetries.lean`](Papers/arxiv_2107_01647/QzkSymmetries.lean) | Sec. 3, Table 1 | 5D qZK Lie symmetry completeness (`isScalarPde3SymmetryOn_qzkPde_iff`), `symX5Printed` refutations, Table 1 commutators, trivial center/indecomposability, 4D nilradical `heisenberg ℝ × ℝ`. |
| [`QzkOptimalSystem.lean`](Papers/arxiv_2107_01647/QzkOptimalSystem.lean) | Sec. 3, Table 2 | Table 2 adjoint matrices, derivative identity (Eq. (12)), exact 6-stratum 1D optimal system `optimalSetQzk`, and printed-list redundancy refutations. |
| [`GroupClassification.lean`](Papers/arxiv_2107_01647/GroupClassification.lean) | Sec. 4, Prop. 1, Table 3 | Complete Ovsiannikov ODE integration (`ovsiannikov_classification_iff`), exact symmetry iff characterizations for $3A_1$ and Cases A–E, `symX4BPrinted` refutation, and `proposition1_group_classification`. |
| [`ClassificationAlgebras.lean`](Papers/arxiv_2107_01647/ClassificationAlgebras.lean) | Sec. 4.1–4.5, Tables 4, 6, 8 | Commutator tables, `LieEquiv` classifications of Cases A–E, and Mubarakzyanov non-isomorphism theorems. |
| [`ClassificationOptimalSystems.lean`](Papers/arxiv_2107_01647/ClassificationOptimalSystems.lean) | Sec. 4.1–4.5, Tables 5, 7, 9 | Adjoint tables (repairing and refuting Table 9 Row 4) and exact 1D optimal systems + printed-list refutations for Cases A–E. |
| [`SimilaritySolutions.lean`](Papers/arxiv_2107_01647/SimilaritySolutions.lean) | Sec. 3.1, Sec. 6 (Eqs. (16), (18), (19)–(21)) | `{X₄, X₅}` scaling reduction & rational solution $(z + x)/t$; travelling-wave invariant/integrals/energy; planar ODE equivalence; saddle instability of $U_-^A$, nonlinear center $U_+^A$, quadrature periodic waves, and printed-formula refutations. |
| [`TimeVarying.lean`](Papers/arxiv_2107_01647/TimeVarying.lean) | Sec. 5, Prop. 2 | $C^3$ time-reparametrization $\delta(t) \to 1$, complete determining-equation classification for arbitrary/power-law/exponential $(\lambda(t), \varepsilon(t))$, conformal 5th symmetry at $(1, -1)$, and repaired brackets. |

## TeX↔Lean Correspondence Table

| Source Item (`main.tex`) | Mathematical Content | Lean Declarations |
| :--- | :--- | :--- |
| Eq. (1), Sec. 1 | Standard $(2+1)$ qZK PDE $u_t + u u_z + u_{zzz} + u_{xxz} = 0$ | `qzkPde`, `IsClassicalQzkSolOn` (`Defs.lean`) |
| Eq. (2), Sec. 1 | Generalized $(2+1)$ qZK PDE $u_t + f(u) u_z + u_{zzz} + u_{xxz} = 0$ | `genQzkPde`, `IsClassicalGenQzkSolOn` (`Defs.lean`) |
| Eq. (3), Sec. 1 | Time-varying $(2+1)$ qZK PDE | `timeVarQzkPde`, `IsClassicalTimeVarQzkSolOn` (`Defs.lean`) |
| Eqs. (9), (13), Sec. 2 | Third prolongation & on-shell symmetry condition $X^{[3]}(H)\|_{H=0} = 0$ | `ScalarPdeVectorField.prolong3`, `IsScalarPde3SymmetryOn`, `exists_integrated_of_isScalarPde3SymmetryOn_masterQzkPde` (`Defs.lean`, `DeterminingSystem.lean`) |
| Eqs. (14), (12), Sec. 2 | Adjoint action $\mathrm{Ad}(\exp(\varepsilon X_i)) X_j$ and optimal subalgebra systems | `LieAlgebra.IsOptimalOneDimSystem`, `LieSubalgebra.IsOptimalSubalgebraSystem`, `hasDerivAt_adExpQzk` (`QzkOptimalSystem.lean`) |
| Sec. 3, Table 1 | 5D qZK symmetry algebra $\{X_1,\dots,X_5\}$, completeness, commutator table, structure | `isScalarPde3SymmetryOn_qzkPde_iff`, `qzkLieAlg`, `qzk_table1`, `center_qzkLieAlg_eq_bot`, `derivedSeriesOneQzkEquivHeisenbergProd`, `not_isScalarPde3SymmetryOn_symX5Printed_qzkPde` (`QzkSymmetries.lean`) |
| Sec. 3, Table 2 | Adjoint representation table & 1D optimal system of `qzkLieAlg` | `adExpQzk`, `qzk_table2`, `optimalSetQzk`, `isOptimalOneDimSystem_qzk`, `isOptimalSubalgebraSystem_qzk`, `not_isOptimalOneDimSystem_qzk_of_printed_redundancy` (`QzkOptimalSystem.lean`) |
| Sec. 3.1.1, Eq. (15) | $\{X_4, X_5\}$ scaling reduction $U_\zeta = U/\zeta$ & exact solution $u = (z+x)/t$ | `scalingZeta`, `scalingAnsatz`, `qzkPde_scalingAnsatz`, `scalingOde_eq_mul_iff`, `qzkRationalSol`, `isClassicalQzkSolOn_qzkRationalSol` (`SimilaritySolutions.lean`) |
| Sec. 3.1.2, Eqs. (16), (17), (18) | $\{X_1 + \beta X_2, X_1 + \gamma X_3\}$ wave reduction, energy integral, planar system, equilibria $U_\pm^A$, saddle vs. center | `travWaveCoord`, `qzk_travWave_thirdOrder_iff_eq1`, `qzkEnergy_const_of_eq1`, `qzkEq1_iff_qzkWaveField`, `qzkWaveField_eq_zero_iff_roots`, `not_isLyapunovStable_qzkEqMinus`, `qzkEqPlus_center_and_periodic_travWave`, `printed_eq2_unscaled_refutation` (`SimilaritySolutions.lean`) |
| Sec. 4, Prop. 1 & Table 3 | Complete Ovsiannikov group classification of $u_t + f(u) u_z + u_{zzz} + u_{xxz} = 0$ ($3A_1$ vs. Cases A–E) | `ovsiannikov_classification_iff`, `proposition1_group_classification`, `isScalarPde3SymmetryOn_generic_cubic_iff`, `isScalarPde3SymmetryOn_caseA_iff`..`isScalarPde3SymmetryOn_caseE_iff` (`GroupClassification.lean`) |
| Sec. 4.1, Tables 4–5 | Case A ($f(u) = u_0$): infinite superposition symmetry $X_b$, finite 5D algebra, commutators, adjoint table, optimal system | `symXbA`, `isScalarPde3SymmetryOn_symXbA_genQzkPde`, `caseA_brackets`, `caseAEquivDiagScaleProd`, `adExpCaseA_table`, `isOptimalOneDimSystem_caseA`, `not_isOptimalOneDimSystem_caseA_printed` (`GroupClassification.lean`, `ClassificationAlgebras.lean`, `ClassificationOptimalSystems.lean`) |
| Sec. 4.2, Tables 6–7 | Case B ($f(u) = u^\mu + u_0$): repaired $X_4^B$, commutators, `DiagScaleLie4` equivalence, adjoint table, optimal system | `symX4B`, `not_isScalarPde3SymmetryOn_symX4BPrinted`, `caseB_brackets`, `caseBEquivDiagScale`, `adExpCaseB_table`, `isOptimalOneDimSystem_caseB` (`GroupClassification.lean`, `ClassificationAlgebras.lean`, `ClassificationOptimalSystems.lean`) |
| Sec. 4.3, Tables 8–9 | Case C ($f(u) = u + \kappa u^2 + u_0$): commutators, `DiagScaleLie4` equivalence, repaired Row 4, optimal system | `symX4C`, `caseC_brackets`, `caseCEquivDiagScale`, `adExpCaseC_row4`, `adExpCaseC_table`, `adExpCaseC4Printed_not_lieHom`, `isOptimalOneDimSystem_caseC` (`ClassificationAlgebras.lean`, `ClassificationOptimalSystems.lean`) |
| Sec. 4.4 | Case D ($f(u) = e^{\mu u} + u_0$): commutators, `DiagScaleLie4` equivalence, adjoint table, optimal system | `symX4D`, `caseD_brackets`, `caseDEquivDiagScale`, `adExpCaseD_table`, `isOptimalOneDimSystem_caseD` (`ClassificationAlgebras.lean`, `ClassificationOptimalSystems.lean`) |
| Sec. 4.5 | Case E ($f(u) = \ln u + u_0$): commutators, `heisenberg ℝ × ℝ` equivalence, adjoint table, optimal system | `symX4E`, `caseE_brackets`, `caseEEquivHeisenbergProd`, `adExpCaseE_table`, `isOptimalOneDimSystem_caseE`, `caseE_printed_redundancy_X1_add_X3` (`ClassificationAlgebras.lean`, `ClassificationOptimalSystems.lean`) |
| Sec. 5, Prop. 2 | Time-varying reduction $\delta(t) \to 1$, symmetry classification for $(\lambda(t), \varepsilon(t))$, power-law/exponential extensions & $(1, -1)$ conformal 5th symmetry | `isClassicalTimeVarQzkSolOn_timeChange_iff`, `isScalarPde3SymmetryOn_timeVar_generic_iff`, `isScalarPde3SymmetryOn_timeVar_pow_iff`, `isScalarPde3SymmetryOn_timeVar_pow_1_neg1_iff`, `isScalarPde3SymmetryOn_timeVar_exp_iff`, `timeVar_pow_brackets`, `timeVar_exp_brackets` (`TimeVarying.lean`) |
| Sec. 6, Eqs. (19)–(21) | General-$f$ travelling-wave ODE, first integral, planar system, center periodic waves, equilibrium condition $f(U_P) \ge \gamma$ | `genQzkPde_travWaveAnsatz`, `travWave_thirdOrder_iff_exists_secondOrder`, `genQzkEq04_iff_genQzkWaveField`, `genQzk_periodic_travWave_of_center`, `genQzk_exists_equilibrium_of_periodic`, `genQzk_exists_strict_equilibrium_of_periodic`, `degenerate_center_periodic_counterexample` (`SimilaritySolutions.lean`) |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2107_01647
lake exe axioms --module Papers.arxiv_2107_01647
```
