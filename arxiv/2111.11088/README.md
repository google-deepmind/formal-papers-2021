# A Note on Geometric Algebras and Control Problems with $SO(3)$-Symmetries

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jaroslav Hrdina, Aleš Návrat, Petr Vašík, and Lenka Zalabová**, *A note on geometric algebras and control problems with SO(3)--symmetries*, `arXiv:2111.11088v2` (`math.DG`, 22 November 2021).

## Formalization Notes

The notes below record compiled-source formula and statement discrepancies encountered while formalizing Jaroslav Hrdina, Aleš Návrat, Petr Vašík, and Lenka Zalabová, *A note on geometric algebras and control problems with SO(3)--symmetries* (`arXiv:2111.11088v2`, `arxiv_version.tex`). Each item cites the exact compiled location in `arXiv:2111.11088v2`, provides a compiling Lean counterexample on the paper's genuine mathematical carriers in [`Errata.lean`](Papers/arxiv_2111_11088/Errata.lean), and points to the amended theorem proved under standard Lean axioms.

---

### 1. Group Law for the $(4,7)$ Carnot Group $N$ (eq. (16), Section 2.3, line 484)

- **Source location**: `arXiv:2111.11088v2`, `arxiv_version.tex`, Section 2.3, eq. (16) (line 484).
- **Note**: Eq. (16) writes the group multiplication on $N \cong \mathbb{R} \oplus \mathbb{R}^3 \oplus \mathbb{R}^3$ as
  $$(x, \ell, y) \cdot (x', \ell', y') = \left(x + x',\; \ell + \ell',\; y + y' + \tfrac{1}{2}\,\ell \times \ell'\right).$$
  For that product, the left-invariant vector fields extending the standard basis at the identity satisfy $\tilde{Y}_0 = \partial_x$, $[\tilde{Y}_0, \tilde{Y}_1] = 0 \neq \partial_{y_1}$, and $[\tilde{Y}_1, \tilde{Y}_2] \neq 0$, rather than the horizontal frame $Y_0, \dots, Y_3$ of eq. (14) (lines 438–442), the Lie bracket Table 2 (lines 455–478), and the horizontal ODE eq. (20) (line 571).
- **Lean counterexample**: `Papers.arxiv_2111_11088.compiledFrame47_disagrees_with_vf` (`Errata.lean`).
- **Formalized statement**: With the bilinear vertical coupling $(x, \ell, y) \cdot (x', \ell', y') = (x + x', \ell + \ell', y + y' + \tfrac{1}{2}(x \ell' - x' \ell))$, left translation reproduces eq. (14) and Table 2 (`Carnot47`, `leftInvariant_frame47`, `lieBracket_frame47_zero_succ`, `lieBracket_frame47_succ_succ` in `CarnotSymmetries.lean`; `repaired_leftMul47_frame_and_bracket` in `Errata.lean`).

---

### 2. Unit-Speed Level Set for the $(4,7)$ Vertical System (Section 2.3, line 563)

- **Source location**: `arXiv:2111.11088v2`, `arxiv_version.tex`, Section 2.3, line 563 (following eq. (19)).
- **Note**: Line 563 states that for the vertical solution $h_0 = K(C_2 \cos(Kt) - C_1 \sin(Kt))$, $\bar{h} = K(C_2 \sin(Kt) + C_1 \cos(Kt)) r_1 + C r_2$ in eq. (19) (lines 537–540), the unit-speed condition $\|h(t)\| = 1$ reads $C_1^2 + C_2^2 + C_3^2 = 1$. Because $h_0$ and the $r_1$-component of $\bar{h}$ carry a factor of $K$ and the $r_2$-component has amplitude $C$, the squared norm is $\|h(t)\|^2 = K^2(C_1^2 + C_2^2) + C^2$ (as stated later in Proposition 4, line 1145).
- **Lean counterexample**: `Papers.arxiv_2111_11088.fiberSol47_levelSet_counterexample` and `Papers.arxiv_2111_11088.fiberSol47_r2Vec_levelSet_counterexample` (`Errata.lean`).
- **Formalized statement**: `Papers.arxiv_2111_11088.fiberSol47_dot_self` (`CarnotSymmetries.lean`) and `Papers.arxiv_2111_11088.fiberSol47_unit_norm_iff` (`Errata.lean`).

---

### 3. Blade Cancellation in Lemma 3 (Section 3.4, line 907), Flag Step in Lemma 4 (line 927), and Rotor Step in Algorithm 1 (line 991)

- **Source location**: `arXiv:2111.11088v2`, `arxiv_version.tex`, Section 3.4, Lemma 3 (line 907), Lemma 4 (line 927), and Algorithm 1 (line 991).
- **Note**:
  1. In Lemma 3 (line 907), the subspace equality hypothesis is printed as $NO(x_1 \wedge \dots \wedge x_i) = NO(x_1 \wedge \dots \wedge x_i)$ rather than $NO(x_1 \wedge \dots \wedge x_i) = NO(y_1 \wedge \dots \wedge y_i)$ (as written in its proof on line 911). Under the literal tautological hypothesis, $x_1 = e_1$, $y_1 = e_1 + e_2$, $z = e_2$ in $\mathbb{R}^2$ satisfy $x_1 \wedge z = y_1 \wedge z$ while $x_1 \neq y_1$.
  2. In Lemma 4 (line 927), the index range is stated as $i \le m$; since the step rotor maps $V_i \to W_i$ inside $V_{i+1} = W_{i+1}$ while fixing $V_{i+1}^\perp = W_{i+1}^\perp$, the inductive step restricts to $1 \le i < m$ (with $R_m = \mathrm{Id}$) and requires an antipodal $\pi$-rotation branch (`flag_step_rotor_antipodal` via `spinPiRotation` in `RotorConstruction.lean`) when the hyperplane normals satisfy $n_V + n_W = 0$.
  3. In Algorithm 1 (line 991), the step rotor is written $R_i \leftarrow \widehat{1 + \hat{H}_V^* \hat{H}_W^*}$ without an antipodal fallback. By Lemma 1 (eq. (26), line 776), $R_{uv} = \widehat{1 + v u}$ maps $u \mapsto v$, so $\widehat{1 + \hat{H}_V^* \hat{H}_W^*}$ rotates $\hat{H}_W^* \mapsto \hat{H}_V^*$ (the inverse rotation; compare Example 5.1, line 1257, which uses $\widehat{1 + \hat{H}_W^* \hat{H}_V^*}$). Moreover, when $\hat{H}_V^* + \hat{H}_W^* = 0$ (for example, $(x_1, x_2) = (e_1, e_2)$ and $(y_1, y_2) = (-e_1, -e_2)$ in $\mathbb{R}^2$), $1 + \hat{H}_W^* \hat{H}_V^* = 0$ vanishes in $\mathbb{G}_m$ and requires a $\pi$-rotation in $W_{i+1}$.
- **Lean counterexamples**: `Papers.arxiv_2111_11088.wedgeVecs_opns_self_typo_counterexample`, `Papers.arxiv_2111_11088.algor_reversed_factor_counterexample`, and `Papers.arxiv_2111_11088.algor_antipodal_vanishing_counterexample` (`Errata.lean`).
- **Amended statements**: `Papers.arxiv_2111_11088.wedgeVecs_eq_of_opns_eq`, `Papers.arxiv_2111_11088.flag_step_rotor`, `Papers.arxiv_2111_11088.flag_step_rotor_antipodal`, `Papers.arxiv_2111_11088.stepRotor`, and `Papers.arxiv_2111_11088.spinVectorAction_algorRotor_eq` (`RotorConstruction.lean`).

---

### 4. Geometric Algebra Horizontal ODEs (eq. (27), Section 4.1, line 1013 and eq. (31), Section 4.2, line 1113)

- **Source location**: `arXiv:2111.11088v2`, `arxiv_version.tex`, Section 4.1, eq. (27) (line 1013) and Section 4.2, eq. (31) (line 1113).
- **Note**:
  1. Eq. (27) writes $\dot{z} = -\tfrac{1}{2} x \wedge h$ in $\mathbb{G}_3$. Applying $u \times v = -(u \wedge v) I_3$ (eq. (25), line 731) and $I_3^2 = -1$ to $\dot{z}_{\mathrm{vec}} = \tfrac{1}{2} x \times h$ (eq. (12), line 387) under the bivector identification $z_{\mathrm{GA}} = z_{\mathrm{vec}} I_3$ yields $\dot{z}_{\mathrm{GA}} = +\tfrac{1}{2} x \wedge h$, which is the sign integrated in Proposition 2 (eq. (28), lines 1021–1024).
  2. Eq. (31) writes $\dot{y} = -x \wedge \bar{h} - \ell \wedge h_0$ in $\mathbb{G}_4$. Under the bivector embedding $y_{\mathrm{GA}} = \sum_{j=1}^3 y_j (e_1 \wedge e_{j+1})$ used in Proposition 4 (eq. (32), lines 1138–1139) and Example 5.2 (lines 1298–1299), $(x e_1) \wedge \bar{h} + \ell \wedge (h_0 e_1) = \sum_{j=1}^3 (x \bar{h}_j - h_0 \ell_j)(e_1 \wedge e_{j+1})$, so eq. (20) ($\dot{y} = \tfrac{1}{2}(x \bar{h} - h_0 \ell)$, line 571) corresponds to $\dot{y}_{\mathrm{GA}} = +\tfrac{1}{2}(x \wedge \bar{h} + \ell \wedge h_0)$.
- **Lean counterexamples**: `Papers.arxiv_2111_11088.geodesic36_bivec_deriv_sign` and `Papers.arxiv_2111_11088.geodesic47_bivec_deriv_sign` (`Errata.lean`).
- **Amended statements**: `Papers.arxiv_2111_11088.embed36_deriv_of_baseSystem36` (`Control36.lean`) and `Papers.arxiv_2111_11088.embed47_horizontal_ode` (`Control47.lean`).

---

### 5. Orientation of the Adapted Orthonormal Frame in the Proof of Proposition 2 (Section 4.1, lines 1049–1059)

- **Source location**: `arXiv:2111.11088v2`, `arxiv_version.tex`, Section 4.1, proof of Proposition 2 (lines 1049–1059).
- **Note**: For a right-handed eigenbasis $(v_1, v_2, v_3)$ ($v_1 \times v_2 = v_3$, lines 377–379) and $D = \sqrt{C_1^2 + C_2^2} > 0$, the vectors $\bar{v}_1 = D^{-1}(-C_1 v_1 + C_2 v_2)$ and $\bar{v}_2 = D^{-1}(C_2 v_1 + C_1 v_2)$ written on lines 1049–1050 satisfy $\bar{v}_1 \times \bar{v}_2 = -v_3$, so $(\bar{v}_1, \bar{v}_2, v_3)$ is left-handed ($\det = -1$) and cannot be written as $(R e_1, R e_2, R e_3)$ for $R \in SO(3)$ (lines 1055–1059), in addition to swapping $C_1$ and $C_2$ relative to eq. (11). Setting $\bar{v}_1 = D^{-1}(-C_2 v_1 + C_1 v_2)$, $\bar{v}_2 = D^{-1}(C_1 v_1 + C_2 v_2)$, and $\bar{v}_3 = -v_3$ (with $C_3 \mapsto -C_3$, preserving $D^2 + C_3^2 = 1$) restores $\bar{v}_1 \times \bar{v}_2 = \bar{v}_3$ ($\det R = +1$) and yields the exact canonical curve eq. (28) of Proposition 2.
- **Lean counterexamples**: `Papers.arxiv_2111_11088.compiledBarV_handedness_obstruction` and `Papers.arxiv_2111_11088.compiledBarV_stdVec_counterexample` (`Errata.lean`).
- **Formalized statement**: `Papers.arxiv_2111_11088.repaired_barV_so3_alignment` (`Errata.lean`) and `Papers.arxiv_2111_11088.exists_so3_canonicalGeodesic36_of_normalExtremal` (`Control36.lean`).

---

### 6. Moduli-Space Invariant Formulas for $(3,6)$ in Proposition 3 (eq. (30), Section 4.1, lines 1090–1097)

- **Source location**: `arXiv:2111.11088v2`, `arxiv_version.tex`, Section 4.1, Proposition 3, eq. (30) (lines 1090–1097).
- **Note**: In eq. (30), the expressions for $z \cdot z$ (lines 1090–1092) and $(x \wedge z)^*$ (lines 1096–1097) include extra factors of $K$ — such as $(4 C_3^2 K^2 - 4 C_3^2 - D^2)\cos^2(Kt)$, $2 t (K - 1) \sin(Kt)$, and $(-2K + 2)\cos^2(Kt) + (2K + 2)\cos(Kt)$ — that agree with the invariants of eq. (28) when $K = 1$ (or $C_3 = 0$) but diverge whenever $K \neq 1$ and $D, C_3 \neq 0$ (for example at $K = 2$, $D = 3/5$, $C_3 = 4/5$, $t = \pi / 2$).
- **Lean counterexample**: `Papers.arxiv_2111_11088.compiledInv36_disagrees_with_canonicalGeodesic36` (`Errata.lean`).
- **Formalized statement**: Direct evaluation of the invariants of eq. (28) gives
  $$z \cdot z = -\frac{D^2}{4K^4}\Big(-D^2 \cos^2(Kt) + (2K^2 t^2 - 8) C_3^2 \cos(Kt) - 2Kt(4C_3^2 + D^2)\sin(Kt) + (2K^2 t^2 + 8) C_3^2 + D^2(K^2 t^2 + 1)\Big),$$
  $$(x \wedge z)^* = \frac{D^2 C_3}{2K^3}\big(K^2 t^2 + Kt \sin(Kt) - 4 + 4\cos(Kt)\big),$$
  proved in `Papers.arxiv_2111_11088.invariants36_canonicalGeodesic36` (`Control36.lean`).

---

### 7. Moduli-Space Invariant Formulas for $(4,7)$ in Proposition 5 (eq. (33), Section 4.2, lines 1196–1201)

- **Source location**: `arXiv:2111.11088v2`, `arxiv_version.tex`, Section 4.2, Proposition 5, eq. (33) (lines 1196–1201).
- **Note**: In eq. (33), the formulas for $(\ell \cdot y) e_1$ (lines 1196–1199) and $y \cdot y$ (lines 1200–1201) omit the overall minus sign ($+\tfrac{1}{2}$ and $+\tfrac{1}{4}$ instead of $-\tfrac{1}{2}$ and $-\tfrac{1}{4}$; compare Example 5.2, line 1302, where $(\ell \cdot y) e_1 = -6$ and $y \cdot y = -9$) and print $(Kt - \cos Kt)$ in place of $(Kt - \sin Kt)$ (for instance, at $t = 0$ with $K = 1, C_1 = 1, C_2 = C = 0$, the printed $y \cdot y$ evaluates to $+\tfrac{1}{4}$ whereas $y(0) = 0$, and at $t = \pi / 2$ both printed expressions have opposite sign and value from the curve eq. (32)).
- **Lean counterexample**: `Papers.arxiv_2111_11088.compiledInv47_disagrees_with_canonicalGeodesic47` (`Errata.lean`).
- **Formalized statement**: Direct evaluation on eq. (32) gives
  $$(\ell \cdot y) e_1 = -\frac{1}{2}\Big((C_1^2 + C_2^2)\big(C_1 \sin(Kt) + C_2(1 - \cos(Kt))\big)(Kt - \sin(Kt)) + \frac{C^2}{K} t \big(C_1(2\sin(Kt) - Kt\cos(Kt) - Kt) + C_2(2 - 2\cos(Kt) - Kt\sin(Kt))\big)\Big),$$
  $$y \cdot y = -\frac{1}{4}\Big((C_1^2 + C_2^2)^2 (Kt - \sin(Kt))^2 + \frac{C^2}{K^2}\big(C_1(2\sin(Kt) - Kt\cos(Kt) - Kt) + C_2(2 - 2\cos(Kt) - Kt\sin(Kt))\big)^2\Big),$$
  proved in `Papers.arxiv_2111_11088.invariants47_canonicalGeodesic47` (`Control47.lean`).

---

### 8. Nonvanishing Vertical-Covector Convention in Propositions 2 and 4 (Sections 4.1–4.2)

- **Source location**: `arXiv:2111.11088v2`, `arxiv_version.tex`, Sections 2.2–2.3 and Propositions 2 and 4 (Sections 4.1–4.2).
- **Note**: Propositions 2 and 4 state their classification of arc-length parameterized normal geodesics up to $SO(3)$ with $K > 0$ under the standing convention from Sections 2.2–2.3 that at least one vertical momentum constant $K_i$ is nonzero (when $K = 0$, normal extremals reduce to straight lines with vanishing vertical coordinates). The Lean classification theorems `exists_so3_canonicalGeodesic36_of_normalExtremal` (`Control36.lean`) and `exists_so3_canonicalGeodesic47_of_normalExtremal` (`Control47.lean`) make this nonvanishing vertical-covector convention explicit via the hypotheses `vertCoord36 q p 0 ≠ 0` and `vertCoord47 q p 0 ≠ 0`.

## Source & Attribution

- **Title**: *A note on geometric algebras and control problems with SO(3)--symmetries* (`SOURCE_LICENSE.txt`: *Note on geometric algebras and control problems with SO(3)-symmetries*)
- **Author(s)**: Jaroslav Hrdina, Aleš Návrat (Ales Navrat), Petr Vašík (Petr Vasik), Lenka Zalabová (Lenka Zalabova)
- **Copyright**: Copyright © 2021 Jaroslav Hrdina, Ales Navrat, Petr Vasik, Lenka Zalabova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.11088 (`arXiv:2111.11088v2`, submitted 2021-11-22); arXiv `math.DG` (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every mathematical definition, lemma, proposition, theorem, constructive rotor algorithm, and worked target-invariant example in `arXiv:2111.11088v2` (Sections 2–5) is formalized and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no imported external megatheorems and no assumed open conjectures:

- **Canonical mathematical carriers**:
  - Euclidean quadratic form $Q_m$ and real geometric algebra $\mathbb{G}_m = \mathrm{Cl}(\mathbb{R}^m, Q_m)$: `TauCeti.realCliffordForm m 0` and `CliffordAlgebra (TauCeti.realCliffordForm m 0)`, with `CliffordAlgebra.bivector`, `CliffordAlgebra.contractLeft`, `CliffordAlgebra.equivExterior`, `CliffordAlgebra.spinGroup`, `CliffordAlgebra.spinVectorAction`, and `CliffordAlgebra.spinToSpecialOrthogonal`.
  - Special orthogonal matrices and $\mathbb{R}^3$ vector product: `Matrix.specialOrthogonalGroup (Fin m) ℝ` and `crossProduct` (`⨯₃`).
  - Sub-Riemannian Hamiltonian extremals, smooth vector-field Lie brackets, and matrix exponentials: `TauCeti.frameDistribution`, `TauCeti.subRiemannianHamiltonian`, `TauCeti.IsNormalSubRiemannianExtremalOn`, `VectorField.lieBracket ℝ`, and `NormedSpace.exp` on `Matrix`.
- **Figures and floating-point CAS approximations**: Figures 1–3 in the preprint (missing from the arXiv source archive) are illustrative sketches of generalized trident snakes and numerical trajectory plots, and the four-decimal Maple floating-point approximations in Sections 5.1–5.2 illustrate the exact algebraic five-step steering procedure formalized in `Control36.lean` and `Control47.lean`.
- **Statement discrepancies**: Several formula and sign discrepancies in `arXiv:2111.11088v2` are documented in `## Formalization Notes` alongside compiling counterexamples on the paper's genuine carriers and sharp amended statements in `Errata.lean`.

## Module Structure & Source Correspondence

All declarations reside in `namespace Papers.arxiv_2111_11088` and are exported by [`Papers/arxiv-2111.11088.lean`](Papers/arxiv_2111_11088/):

| Module | Preprint Sections (`arxiv_version.tex`) | Mathematical Contents |
|:--- |:--- |:--- |
| [`CarnotSymmetries.lean`](Papers/arxiv_2111_11088/CarnotSymmetries.lean) | Sections 2–2.4 | Step-2 Carnot groups `Carnot36` ($M$) and `Carnot47` ($N$); left-invariant horizontal and vertical frames (eqs. (7), (14)); Lie bracket multiplication tables (Tables 1 and 2); equivalence of `TauCeti.IsNormalSubRiemannianExtremalOn` with the base/fiber Hamiltonian ODEs (eqs. (12), (20), $\dot h = -\Omega h$, $\dot w = 0$); matrix exponential solutions $h(t) = \exp(-t\Omega)h(0)$ and global orthonormal eigenbasis formulas (eqs. (11), (19)); Proposition 1 ($SO(3)$-invariance of normal extremals and Hamiltonians). |
| [`GeometricAlgebra.lean`](Papers/arxiv_2111_11088/GeometricAlgebra.lean) | Sections 3.1–3.3 | Euclidean geometric algebra $\mathbb{G}_m$, standard generators $e_i$, geometric product decomposition $uv = u \cdot v + u \wedge v$, left contraction, outer product null space $NO(A)$ (eq. (24)), pseudoscalar duality $A^* = A I_m$, OPNS/IPNS equivalence $x \wedge A = 0 \iff x \cdot A^* = 0$, Remark 1 (eq. (25): $u \times v = -(u \wedge v) I_3$ in $\mathbb{G}_3$), orthogonal reflections $-n x n$, and Lemma 1 (eq. (26): minimal rotor $R_{xy} = \widehat{1 + yx} \in \mathrm{Spin}(Q_m)$). |
| [`RotorConstruction.lean`](Papers/arxiv_2111_11088/RotorConstruction.lean) | Section 3.4 | $\mathrm{Spin}(Q_m)$ twisted-conjugation bridge `spinToMatrixSO` onto $SO(m)$, $k$-blades `wedgeVecs` and OPNS subspace recovery $NO(x_1 \wedge \dots \wedge x_k) = \mathrm{span}\{x_1, \dots, x_k\}$, Lemmas 2, 3, and 4 (including the antipodal $\pi$-rotation case), constructive Algorithm 1 (`algorRotor`), and Theorem 3.5 (`spinVectorAction_algorRotor_eq`, `exists_spinRotor_eq`, `exists_specialOrthogonal_mulVec_eq`). |
| [`Control36.lean`](Papers/arxiv_2111_11088/Control36.lean) | Sections 4.1 & 5.1 | $\mathrm{Spin}(3)$-equivariant embedding $M \hookrightarrow \bigwedge^1 \mathbb{R}^3 \oplus \bigwedge^2 \mathbb{R}^3 \subset \mathbb{G}_3$, Proposition 2 (eq. (28) canonical geodesic representative up to $SO(3)$), orbit-separating completeness of the $M/SO(3)$ invariants $(x \cdot x, z \cdot z, (x \wedge z)^*)$, Proposition 3 (repaired eq. (30)), constructive five-step rotor steering theorem, and Example 5.1 target invariants $(14, -9, 3)$. |
| [`Control47.lean`](Papers/arxiv_2111_11088/Control47.lean) | Sections 4.2 & 5.2 | $\mathrm{Spin}(3)$-equivariant embedding $N \hookrightarrow \bigwedge^1 \mathbb{R}^4 \oplus \bigwedge^2 \mathbb{R}^4 \subset \mathbb{G}_4$, Proposition 4 (eq. (32) canonical geodesic representative up to $SO(3)$), orbit-separating completeness of the $N/SO(3)$ invariants $(x, \ell \cdot \ell, (\ell \cdot y)e_1, y \cdot y)$, Proposition 5 (repaired eq. (33)), constructive five-step rotor steering theorem, and Example 5.2 target invariants $(1, 14, -6, -9)$. |
| [`Errata.lean`](Papers/arxiv_2111_11088/Errata.lean) | Sections 2.2, 3.4, 4.1, 4.2 | Compiling counterexamples on the genuine Carnot, sub-Riemannian, and Clifford-algebra carriers for the compiled formula discrepancies recorded in `## Formalization Notes`, paired with pointers to the amended theorems. |
