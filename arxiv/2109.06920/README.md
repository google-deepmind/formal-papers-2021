# Formalization of `arXiv:2109.06920`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

**Source**: Amedeo Altavilla and Samuele Mongodi, *Slice regular functions as covering maps and global $\star$-roots*, `arXiv:2109.06920v2` (DOI: `10.1007/s12220-022-00945-9`), compiled source `main_revised__2_.tex`.

Each item below records a mathematical discrepancy or convention clarification in the compiled v2 source under its standing assumptions, together with a formal witness (proved under standard Lean axioms in `Papers/arxiv_2109_06920/Errata.lean`) and the sharp amended statement proved in the formalization.

---

### 1. Corollary 3.3 (`main_revised__2_.tex:565`): missing non-real hypothesis $\operatorname{Im}(z) \neq 0$

- **Source statement**: For any $q = \pi(z, I) \in \mathbb{H}$, the real differential $Df_q$ is singular if and only if $z$ is a zero of multiplicity greater than $1$ for $\Phi_{f(q)} \circ F : \mathcal{U} \to \mathbb{C}$.
- **Note**: At real points ($\operatorname{Im}(z) = 0$), a stem function $F$ satisfies $F_1(z) = 0$, so $F(z)$ is the vertex of the quadratic cone $Z_{f(q)} = \{\Phi_{f(q)} = 0\}$ and $\Phi_{f(q)} \circ F$ always vanishes to order at least $2$ at $z$, even when $Df_q$ is invertible.
- **Formal counterexample**: `Papers.arxiv_2109_06920.erratum_cor_mult_counterexample` (`Errata.lean`). For the identity slice regular function $f(q) = q$ induced by $F(z) = (z, 0, 0, 0)$ at $q = 0 = \pi(0, i)$, the real Fréchet derivative $Df_0 = \mathrm{id}_{\mathbb{H}}$ is invertible, whereas $(\Phi_{f(0)} \circ F)(z) = z^2$ vanishes at $z = 0$ with analytic order $2 > 1$.
- **Formalization**: Restricting to non-real points $\operatorname{Im}(z) \neq 0$ (matching the preceding Lemmas 3.1 and 3.2), the equivalence holds unconditionally and is proved in `CriticalDifferential.lean` (`not_isInvertible_fderiv_iff_analyticOrder_gt_one`).

---

### 2. Lemma 4.1 (`main_revised__2_.tex:717, 779`): missing exponent $(k - 1)$ on $N(z)^2 = z_0^2 + \underline{z}^2$

- **Source statement**: $\det D\sigma_k(z) = k^2 (z_0^2 + \underline{z}^2) [p_1^{k-1}(z_0, \underline{z}^2)]^2$ (line 717), and at the last line of its proof (line 779), $\det D\sigma_k(z) = k^2 (z_0^2 + z_1^2 + z_2^2 + z_3^2) [p_1^{k-1}(z_0, \underline{z}^2)]^2$.
- **Note**: The second-to-last line of the proof (line 778) correctly computes
  $$\det D\sigma_k(z) = k^2 N(z)^{2(k-1)} [N(z)^{k-1} U_{k-1}(t)]^2 = k^2 (z_0^2 + \underline{z}^2)^{k-1} [p_1^{k-1}(z_0, \underline{z}^2)]^2,$$
  which is homogeneous of degree $4(k - 1)$ in $z$, whereas dropping the exponent $(k - 1)$ gives degree $2k$, disagreeing for every $k \ge 3$ whenever $z_0^2 + \underline{z}^2 \notin \{0, 1\}$.
- **Formal counterexamples**: `Papers.arxiv_2109_06920.erratum_lmm_jacobianpower_counterexample` (at $k = 3$, $z = (2, 0, 0, 0)$, where $D\sigma_3(z) = 20736 \neq 5184$) and `Papers.arxiv_2109_06920.erratum_lmm_jacobianpower_omegaPaperK_counterexample` (inside $\Omega_3$ at $z = (2, 1, 0, 0)$, where $D\sigma_3(z) = 27225 \neq 5445$) in `Errata.lean`.
- **Formalization**: The exact polynomial identity $\det D\sigma_k(z) = k^2 (z_0^2 + \underline{z}^2)^{k-1} [p_1^{k-1}(z_0, \underline{z}^2)]^2$ for all $k \ge 1$ and $z \in \mathbb{C}^4$ is proved in `SigmaJacobian.lean` (`det_fderiv_sigmaMap`). Note that the zero locus $\{\det D\sigma_k(z) = 0\}$ is unaffected for $k \ge 2$.

---

### 3. Remark 4.2 (`main_revised__2_.tex:844`): sign discrepancy in the real-imaginary characterization of $\mathcal{S}$

- **Source statement**: For purely imaginary quaternions $p, q$, the element $p + \sqrt{-1}\,q \in \mathbb{C} \otimes \mathbb{H}$ lies in $\mathcal{S} = \{s : s^2 = -1\}$ if and only if $-\|p\|^2 + \|q\|^2 = 1$ and $\langle p, q \rangle = 0$.
- **Note**: Just above (line 842), the text computes $(p + \sqrt{-1}\,q)^2 = -\|p\|^2 + \|q\|^2 + 2\sqrt{-1}\langle p, q \rangle$, so equating this to $-1$ gives $\|p\|^2 - \|q\|^2 = 1$ (equivalently $-\|p\|^2 + \|q\|^2 = -1$), not $-\|p\|^2 + \|q\|^2 = 1$.
- **Formal counterexample**: `Papers.arxiv_2109_06920.erratum_remark_complexUnitSphere_sign_counterexample` (`Errata.lean`). Taking $p = i$ and $q = 0$ gives $(p + \sqrt{-1}\,q)^2 = -1$ and $s = (0, 1, 0, 0) \in \mathcal{S}$, whereas $-\|p\|^2 + \|q\|^2 = -1 \neq 1$.
- **Formalization**: The corrected characterization $\|p\|^2 - \|q\|^2 = 1$ and $\langle p, q \rangle = 0$ is proved in `PowerCovering.lean` (`mem_complexUnitSphere_iff_norm_sq_sub_and_inner`).

---

### 4. Definition of $\Omega$ and $\Omega_k$ (`main_revised__2_.tex`) and downstream covering/deck statements (Propositions 4.3, 6.2, 6.3, Theorems 4.4, 5.4)

- **Source definitions**:
  $$\Omega = \{(z_0, \underline{z}) \in \Omega' : z_0^2 + \underline{z}^2 \neq 0,\; z_0 \neq 0\}, \qquad \Omega_k = \Omega'_k \cap \Omega.$$
- **Discrepancies**:
  1. **$\sigma_k(\Omega_k) \not\subseteq \Omega$**: Excluding $z_0 = 0$ from $\Omega$ prevents $\sigma_k$ from mapping $\Omega_k$ into $\Omega$, because $p_0^k(z_0, \underline{z}^2)$ can vanish on $\Omega_k$ for both even and odd $k \ge 2$ (e.g., $\sigma_2(1, 1, 0, 0) = (0, 2, 0, 0) \notin \Omega$ and $\sigma_3(\sqrt{3}, 1, 0, 0) = (0, 8, 0, 0) \notin \Omega$).
  2. **Theorem 5.4 proof (`main_revised__2_.tex`)**: For $g(q) = q^2$ on $\mathbb{H}$, the point $i \in \mathbb{H} \setminus C(g)$ is a regular value of $g$, yet its real-coordinate embedding $(0, 1, 0, 0)$ fails $z_0 \neq 0$ and thus does not lie in $h(\mathbb{R}^4 \cap \Omega)$.
  3. **Section 6 deck action (`main_revised__2_.tex`)**: The rotation matrices $A_\eta$ ($\eta \in U_k$) do not preserve $\{u_0 \neq 0\}$ and therefore do not act as automorphisms of $W_k = \rho^{-1}(\Omega_k)$ (e.g., for $k = 3$ and $\eta = e^{2\pi i / 3}$, $A_\eta$ sends $(1, \sqrt{3})$ to $(-2, 0)$ and $(\sqrt{3}, 1)$ to $(0, 2)$).
- **Formal counterexamples**: `Papers.arxiv_2109_06920.erratum_sigmaMap_not_mapsTo_omegaPaper_even`, `erratum_sigmaMap_not_mapsTo_omegaPaper_odd`, `erratum_sigmaMap_not_mapsTo_omegaPaper`, `erratum_real_pow_codomain_misses_pure_imag`, and `erratum_rotAction_not_preserving_omegaPaper` (`Errata.lean`).
- **Adjusted formulations**: Removing the extraneous condition $z_0 \neq 0$ yields the exact maximal covering pair
  $$\widetilde{\Omega} = \Omega' \setminus V_{-1} = \{(z_0, \underline{z}) \in \mathbb{C}^4 : \underline{z}^2 \neq 0,\; z_0^2 + \underline{z}^2 \neq 0\}, \qquad \widetilde{\Omega}_k = \Omega'_k \setminus V_{-1} = \sigma_k^{-1}(\widetilde{\Omega}),$$
  on which $\sigma_k : \widetilde{\Omega}_k \to \widetilde{\Omega}$ and $\mathfrak{s}_k : \widetilde{W}_k \to \widetilde{W}$ are genuine $k^2$-sheeted covering maps (`PowerCovering.lean`), $h(\mathbb{R}^4 \cap \widetilde{\Omega}) = \mathbb{H} \setminus \mathbb{R}$, Proposition 5.2, Theorems 5.3–5.4, and Corollary 5.5 hold for $F(\mathcal{U}) \subseteq \widetilde{\Omega}$ (`GlobalRoots.lean`), and $\mathrm{Aut}_{\mathfrak{s}_k} \cong \mathbb{Z}_k \times \mathbb{Z}_k$ and $\mathrm{Aut}_{\sigma_k} \cong \mathbb{Z}_k$ hold verbatim (`DeckAutomorphisms.lean`, `RootPermutations.lean`). For the literal codomain $\Omega \subset \widetilde{\Omega}$, restricting to the true pullback $\sigma_k^{-1}(\Omega) \subset \widetilde{\Omega}_k$ also yields a $k^2$-sheeted covering map (`isCoveringMap_sigmaMapOmegaPaperPreimageK`, `exists_fin_sigmaLifts_of_mem_omegaPaper`).

---

### 5. Remark 4.4 bullet 3 (`main_revised__2_.tex:900`) and Remark 4.5 (`main_revised__2_.tex:992–994`)

- **Remark 4.4 bullet 3 (`main_revised__2_.tex:900`)**: States $F(z) \in \Omega \iff f^{\mathsf{s}}(\pi(z, I)) \neq 0 \text{ and } f_0(\pi(z, I)) \neq 0$, omitting the condition $f_v^{\mathsf{s}}(\pi(z, I)) \neq 0$ required by $\Omega \subseteq \Omega'$.
  - **Formal counterexample**: `Papers.arxiv_2109_06920.erratum_remomegaslice_bullet3_counterexample` (`Errata.lean`), using the constant slice function $f \equiv 1$ (for which $f^{\mathsf{s}} = 1 \neq 0$ and $f_0 = 1 \neq 0$, while $f_v^{\mathsf{s}} = 0$ so $F(z) \notin \Omega$).
  - **Formalization**: Including $f_v^{\mathsf{s}}(\pi(z, I)) \neq 0$ gives the exact equivalence (`SingularLoci.lean`, `mem_omegaTilde_iff_slice`, `mem_omegaPaper_iff_slice`).
- **Remark 4.5 (`main_revised__2_.tex:992–994`)**: States that on $V_{-1} = \{z_0^2 + \underline{z}^2 = 0\}$ we have $p_0^k(z_0, \underline{z}^2) = z_0^k$, $p_1^{k-1}(z_0, \underline{z}^2) = z_0^{k-1}$, and $\sigma_k(z_0, \underline{z}) = z_0^{k-1}(z_0, \underline{z})$, and asserts "the same happens with $V_\infty$".
  - **Note**: On $V_{-1}$ (where $\underline{z}^2 = -z_0^2$), the binomial sums evaluate to $p_0^k(z_0, -z_0^2) = 2^{k-1} z_0^k$ and $p_1^{k-1}(z_0, -z_0^2) = 2^{k-1} z_0^{k-1}$, giving $\sigma_k(z_0, \underline{z}) = (2 z_0)^{k-1}(z_0, \underline{z})$ (missing the factor $2^{k-1}$). On $V_\infty$ (where $\underline{z}^2 = 0$), $p_0^k(z_0, 0) = z_0^k$ and $p_1^{k-1}(z_0, 0) = k z_0^{k-1}$, giving $\sigma_k(z_0, \underline{z}) = z_0^{k-1}(z_0, k \underline{z})$ (missing the factor $k$ on $\underline{z}$).
  - **Formal counterexamples**: `Papers.arxiv_2109_06920.erratum_rem_V_neg_one_factor_counterexample` and `erratum_rem_V_inf_factor_counterexample` (`Errata.lean`), at $k = 2$.
  - **Formalization**: Exact formulas on $V_{-1}$ and $V_\infty$ are proved in `SingularLoci.lean` (`sigmaMap_eq_smul_of_mem_locusV_neg_one`, `sigmaMap_eq_of_mem_locusVInf`).

---

### 6. Example 6.2 (`main_revised__2_.tex:1455`) and Section 6 non-degeneracy guards

- **Example 6.2 (`main_revised__2_.tex:1455`)**: Writes $g_3(q) = \mathcal{J}(q) g_1(q) \star \mathcal{J}(g_1(q))$, using $\mathcal{J}(g_1(q))$ (pointwise composition with Definition 5.6's $\mathcal{J}(p) = p_v / \|p_v\|$) in place of the slice-regular normalized vector part $(g_1)_v / \sqrt{(g_1)_v^{\mathsf{s}}}$ that appears in Example 6.1 and arises from the deck transformation $\Zhe = \lambda A_\mu \in \mathrm{Aut}_{\mathfrak{s}_2}$. (Note: in arXiv v2 `main_revised__2_.tex:1290`, Example 5.2 already includes the $\frac{\sqrt{2}}{2}$ factor in $R(q) = \frac{\sqrt{2}}{2}[q(1 + k) - i + j]$; `Errata.lean` also retains `erratum_exsubdolo_missing_sqrt2_factor` comparing the scaled v2 formula against the unscaled $R(q)$.)
  - **Formal witness**: `Papers.arxiv_2109_06920.erratum_ex62_sliceJ_composition_witness` (`Errata.lean`). At $q = i \in \mathbb{H} \setminus \mathbb{R}$, the normalized square root satisfies $g_1(i) = 0 \in \mathbb{R}$, where pointwise $\mathcal{J}(g_1(i))$ degenerates, whereas $(g_1)_v^{\mathsf{s}}(i) = \tfrac{1}{2} \neq 0$ and $(g_1)_v(i) \neq 0$ remain non-degenerate.
  - **Formalization**: Replacing $\mathcal{J}(g_1(q))$ with $(g_1)_v / \sqrt{(g_1)_v^{\mathsf{s}}}$ matches the exact deck transformation sending the $W_2$-lift of $G_1$ to the $W_2$-lift of $G_3$ (`RootExamples.lean`).
- **Section 6 non-degeneracy guards (`2 ≤ k`)**: Proposition 6.5 (`not_isRegular_sigmaMapOmegaTildeK`) and Lemma 6.8(4) (`dihedralSubgroupLiftG_mulEquiv`) include the natural non-degeneracy guard $2 \le k$, since at $k = 1$ the map $\sigma_1 = \mathrm{id}$ is a $1$-sheeted regular covering and $|\mathcal{G}| = 1$.

## Source & Attribution

- **Title**: *Slice regular functions as covering maps and global $\star$-roots*
- **Author(s)**: Amedeo Altavilla, Samuele Mongodi
- **Copyright**: Copyright © 2021 Amedeo Altavilla, Samuele Mongodi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.06920 (`arXiv:2109.06920`); DOI: https://doi.org/10.1007/s12220-022-00945-9
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the compiled LaTeX source `main_revised__2_.tex` (`arXiv:2109.06920v2`) in Lean 4 inside `namespace Papers.arxiv_2109_06920`, re-exported via `Papers/arxiv_2109_06920.lean`.

Every definition, lemma, proposition, theorem, corollary, and worked example in Sections 2–6 is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom pillars. The documented discrepancies in the compiled source are recorded with formal witnesses in `Errata.lean` and `## Formalization Notes`, and their sharp amended statements are proved throughout the modules.

## Canonical Carriers

- **Quaternions and slice regularity**: `Quaternion ℝ` (`ℍ`), `PaperLib.Analysis.Quaternion.{AxialSphere,SliceRegular.Basic,SliceRegular.Representation,SliceRegular.StarProduct}`
- **Biquaternions**: `ℍ[ℂ]` via `PaperLib.Algebra.Quaternion.Biquaternion` and `phiLinearEquiv : ℍ[ℂ] ≃ₗ[ℂ] (Fin 4 → ℂ)`
- **Covering maps, double covers, and deck groups**: `Mathlib.Topology.Covering.{Basic,Deck}`, `Mathlib.Topology.Homotopy.Lifting`, `PaperLib.Topology.Covering.{Degree,DoubleCover,ProperHomeomorph}`, `TauCeti.AlgebraicTopology.UniversalCover.Deck.{Connected.Basic,Regular.Basic}`
- **Complex analysis and real differential geometry**: `TauCeti.Analysis.Complex.Conformal.Hurwitz`, `TauCeti.Analysis.Calculus.Sard.{EqualDimension,LowEqualDimension}`

## Module Map

| Module | Source Section | Content |
|---|---|---|
| `CoveringHelpers.lean` | Supporting | Covering-map, proper-local-homeomorphism, and Sard/Hurwitz utilities |
| `StemFunctions.lean` | Section 2 | Stem functions, axial domains, slice regularity, and $\star$-product |
| `SliceDecomposition.lean` | Section 2 | Scalar/vector decomposition, slice-preserving functions, and $\star$-powers |
| `CriticalDifferential.lean` | Section 3 | Real Fréchet derivative $Df_q$, cones $Z_q$, Lemmas 3.1–3.2, Corollary 3.3 |
| `CriticalCovering.lean` | Section 3 | Critical locus $S(f)$, Theorem 3.4 (global covering), Corollary 3.5 (injective $\Rightarrow$ nonsingular) |
| `PowerPolynomials.lean` | Section 4 | Bivariate polynomials $p_0^k, p_1^{k-1}$, Chebyshev identities, and $\sigma_k : \mathbb{C}^4 \to \mathbb{C}^4$ |
| `QPolynomialRoots.lean` | Section 4 | Lemma 4.2: simple real roots and positive root count of $Q^k(t)$ via Cayley transform |
| `SigmaJacobian.lean` | Section 4 | Lemma 4.1: exact Jacobian determinant of $\sigma_k$ and local-homeomorphism locus |
| `PowerCovering.lean` | Section 4 | Complex sphere $\mathcal{S}$, double cover $\rho$, $\mathfrak{s}_k$, Proposition 4.3, Theorem 4.4 |
| `SingularLoci.lean` | Section 4 | Singular varieties $V_\alpha, V_\infty$, Proposition 4.5, Corollary 4.6 |
| `GlobalRoots.lean` | Section 5 | Assumption 5.1, Proposition 5.2, Theorems 5.3–5.4, Corollary 5.5, Definition 5.6 ($\mathcal{J}$, $\ell_\pm$, Peirce decomposition) |
| `DeckAutomorphisms.lean` | Section 6 | Definition 6.1, Remark 6.1 ($\mathrm{Aut}_\rho$), Propositions 6.2 & 6.3 ($\mathrm{Aut}_{\mathfrak{s}_k} \cong \mathbb{Z}_k \times \mathbb{Z}_k$), Corollary 6.4, Proposition 6.5 ($\mathrm{Aut}_{\sigma_k} \cong \mathbb{Z}_k$) |
| `RootPermutations.lean` | Section 6.1 | Proposition 6.6, Definition 6.7 ($T$), Lemmas 6.8 & 6.10, Theorems 6.9 & 6.11, dihedral action |
| `RootExamples.lean` | Sections 5–6 | Examples 5.1, 5.2, 6.1, 6.2, $\star$-commutativity criterion, and joint non-vacuity witnesses |
| `Errata.lean` | Sections 3–6 | Formal witnesses for the source discrepancies documented in `## Formalization Notes` |

## Principal Results

- **Section 3 (Differential and covering properties)**:
  - Tangency and vanishing/singularity of $Df_q$ (`CriticalDifferential.lean`: `tangent_coneZq_of_not_isInvertible_fderiv`, `not_isInvertible_fderiv_induceSlice_iff`, `not_isInvertible_fderiv_iff_analyticOrder_gt_one`).
  - Finite slice regular maps restrict to covering maps outside $S(f)$ (`CriticalCovering.lean`: `isCoveringMap_restrict_compl_singularLocus_of_isFiniteMapOn`).
  - Injective slice regular functions have everywhere invertible real differential (`CriticalCovering.lean`: `isInvertible_fderiv_of_injOn`).
- **Section 4 (Complexified power map $\sigma_k$)**:
  - Jacobian determinant $D\sigma_k(z) = k^2 (z_0^2 + \underline{z}^2)^{k-1} [p_1^{k-1}(z_0, \underline{z}^2)]^2$ (`SigmaJacobian.lean`: `det_fderiv_sigmaMap`).
  - Simple real roots of $Q^k(t)$ (`QPolynomialRoots.lean`: `separable_QPoly`, `card_roots_QPoly`, `natCard_posRootsQ`).
  - $k^2$-sheeted covering maps $\sigma_k : \widetilde{\Omega}_k \to \widetilde{\Omega}$ and $\mathfrak{s}_k : \widetilde{W}_k \to \widetilde{W}$ (`PowerCovering.lean`: `isCoveringMap_sigmaMapOmegaTildeK`, `degree_sigmaMapOmegaTildeK`, `isCoveringMap_sMapWTildeK`, `degree_sMapWTildeK`, and pullback `isCoveringMap_sigmaMapOmegaPaperPreimageK`).
  - Action on singular varieties $V_{-1}, V_0, V_\infty, V_{r^2}$ (`SingularLoci.lean`: `sigmaMap_mem_locusV_neg_one`, `sigmaMap_mem_locusV_zero_of_odd`, `sigmaMap_mem_locusVInf_of_even`, `sigmaMap_mem_locusVInf`, `sigmaMap_vec_eq_zero_of_mem_locusV_sq`, and slice corollaries).
- **Section 5 (Global $\star$-roots)**:
  - $k^2$ lifts on simply connected domains (`GlobalRoots.lean`: `exists_fin_sigmaLifts`, `natCard_sigmaLiftSet`).
  - $k^2$ distinct slice regular $k$-th $\star$-roots when $\mathcal{U} \cap \mathbb{R} = \emptyset$ (`GlobalRoots.lean`: `exists_k_sq_slice_roots_of_disjoint_real`, `exists_k_sq_sliceRegular_roots_of_disjoint_real`).
  - $k$ distinct slice regular $k$-th $\star$-roots when $\mathcal{U} \cap \mathbb{R} \neq \emptyset$ (`GlobalRoots.lean`: `exists_k_slice_roots_of_inter_real`, `exists_k_sliceRegular_roots_of_inter_real`, `exists_all_sigmaLifts_of_odd_inter_real`).
  - Imaginary unit $\mathcal{J}$, Peirce idempotents $\ell_\pm$, and Peirce decomposition (`GlobalRoots.lean`: `sliceJ`, `ellPlus`, `ellMinus`, `peirce_decomp_slice`).
- **Section 6 (Covering automorphisms and monodromy)**:
  - $\mathrm{Aut}_\rho \cong \mathbb{Z}_2$, $\mathrm{Aut}_{\mathfrak{s}_k} \cong \mathbb{Z}_k \times \mathbb{Z}_k$ for odd and even $k$, regularity of $\mathfrak{s}_k$, and $\mathrm{Aut}_{\sigma_k} \cong \mathbb{Z}_k$ (`DeckAutomorphisms.lean`: `deck_rhoWTilde_mulEquiv`, `deck_sMap_odd_mulEquiv`, `deck_sMap_even_eq`, `deckSMapMulEquiv`, `isRegular_sMapWTildeK`, `deck_sigmaMap_mulEquiv`, `not_isRegular_sigmaMapOmegaTildeK`).
  - Conjugation involution $T$, dihedral action, and existence of $k$ stem $k$-th roots for odd and arbitrary $k \ge 1$ (`RootPermutations.lean`: `deckSMapLiftG_depends_on_lift`, `exists_stem_kth_roots_odd`, `exists_stem_kth_roots`, `dihedralSubgroupLiftG_mulEquiv`).
  - Worked Examples 5.1, 5.2, 6.1, 6.2 and joint non-vacuity witnesses (`RootExamples.lean`).
