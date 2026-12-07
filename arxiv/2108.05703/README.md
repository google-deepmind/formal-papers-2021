# Group of Isometries of the Hilbert Ball Equipped with the Carathéodory Metric

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mukund Madhav Mishra and Rachna Aggarwal, *"Group of isometries of the Hilbert ball equipped with the Carathéodory metric"*, `arXiv:2108.05703v2` (2021).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2108.05703v2`) of Mukund Madhav Mishra and Rachna Aggarwal, *"Group of isometries of the Hilbert ball equipped with the Carathéodory metric"*, together with the compiling counterexamples and amended statements formalized in `Papers/arxiv_2108_05703/`.

### 1. Section 3, Proposition 3.5 (lines 237–263): Invariant vs. Reducing Subspace of `U`

- **Source statement**: For a closed subspace $K \subseteq H$ containing $\xi$, if $K$ is *invariant* under the unitary operator $U$, then $T = e^{i\theta}\begin{bmatrix} U A_\xi & U\xi \\ \langle \cdot, \xi \rangle & a \end{bmatrix}$ decomposes $H \oplus \mathbb{C}$ into $K \oplus \mathbb{C}$ and $(K \oplus \mathbb{C})^\perp$, with $T(y, 0) = (U(y), 0) \in (K \oplus \mathbb{C})^\perp$ for $y \in K^\perp$.
- **Mathematical issue**: On an infinite-dimensional complex Hilbert space $H$, a closed $U$-invariant subspace of a unitary operator $U$ need not be $U^*$-invariant (reducing), so $U(K^\perp) \subseteq K^\perp$ can fail. On $H = \ell^2(\mathbb{Z}, \mathbb{C})$ with the bilateral shift $U$ ($(Ux)_n = x_{n-1}$), the closed subspace $K = \{x \in \ell^2(\mathbb{Z}, \mathbb{C}) \mid \forall n < 0,\, x_n = 0\}$ is $U$-invariant and contains $\xi = e_0$, yet $e_{-1} \in K^\perp$ satisfies $T(e_{-1}, 0) = (e_0, 0) \in K \oplus \mathbb{C} \setminus \{(0, 0)\}$, so $(K \oplus \mathbb{C})^\perp$ is not $T$-invariant.
- **Formalized counterexample**: `Papers.arxiv_2108_05703.exists_closed_invariant_not_orthogonal_invariant_l2_int` in [`Papers/arxiv_2108_05703/SpecialSubclasses.lean`](Papers/arxiv_2108_05703/SpecialSubclasses.lean).
- **Formalized statement**: Assuming that $K$ *reduces* $U$ ($U(K) \subseteq K$ and $U^*(K) \subseteq K$), both $K \oplus \mathbb{C}$ and $(K \oplus \mathbb{C})^\perp$ are $T$-invariant, $T|_{(K \oplus \mathbb{C})^\perp}$ is unitarily equivalent to $e^{i\theta} U|_{K^\perp}$, and $T$ is unitarily equivalent to $T|_{K \oplus \mathbb{C}} \oplus e^{i\theta} U|_{K^\perp}$ (`Papers.arxiv_2108_05703.isReducing_kreinSubspaceLift_of_mem_of_reducing` and `Papers.arxiv_2108_05703.isUnitarilyEquiv_kreinCanonical_directSum_of_mem_of_reducing` in [`Papers/arxiv_2108_05703/SpecialSubclasses.lean`](Papers/arxiv_2108_05703/SpecialSubclasses.lean)).

### 2. Section 3, Theorem 3.6(3) (lines 265–283, specifically line 280): Missing Scalar Phase Factor $e^{i\theta}$ in the Spectrum of Normal Elements

- **Source statement**: For a normal element $S = e^{i\theta}\begin{bmatrix} U A_\xi & \xi \\ \langle \cdot, \xi \rangle & a \end{bmatrix} \in G$ (so $U\xi = \xi$, with standing assumption $\xi \neq 0$ from line 168), line 280 states $\sigma(S) = \{a \pm \|\xi\|\} \cup \sigma(U|_{\langle \xi \rangle^\perp})$.
- **Mathematical issue**: Multiplying an operator by the unimodular scalar $e^{i\theta}$ scales its spectrum by $e^{i\theta}$. On $H = \mathbb{C}$ with $\theta = \pi/2$, $U = I$, and $\xi = 1 \neq 0$, we have $a = \sqrt{2}$ and $\langle \xi \rangle^\perp = \{0\}$, so $\sigma(S) = \{i(\sqrt{2} + 1), i(\sqrt{2} - 1)\}$ has nonzero imaginary parts, whereas $\{a \pm \|\xi\|\} \cup \sigma(U|_{\langle \xi \rangle^\perp}) = \{\sqrt{2} + 1, \sqrt{2} - 1\} \subseteq \mathbb{R}$.
- **Formalized counterexample**: `Papers.arxiv_2108_05703.exists_kreinCanonical_isStarNormal_spectrum_ne_unshifted` in [`Papers/arxiv_2108_05703/SpectralSubclasses.lean`](Papers/arxiv_2108_05703/SpectralSubclasses.lean).
- **Formalized statement**: For $\xi \neq 0$ and $U\xi = \xi$, $\sigma(S) = e^{i\theta}\bigl(\{a + \|\xi\|, a - \|\xi\|\} \cup \sigma(U|_{\langle \xi \rangle^\perp})\bigr)$ (`Papers.arxiv_2108_05703.spectrum_kreinOp_of_isStarNormal_kreinCanonical` in [`Papers/arxiv_2108_05703/SpectralSubclasses.lean`](Papers/arxiv_2108_05703/SpectralSubclasses.lean)).

### 3. Section 3, Proposition 3.7(2) (lines 294–314, specifically line 301): Spectrum of Self-Adjoint Elements of $G$

- **Source statement**: For a self-adjoint element $T = \pm\begin{bmatrix} U A_\xi & \xi \\ \langle \cdot, \xi \rangle & a \end{bmatrix} \in G$ ($U$ unitary and involutory, $U\xi = \xi$, $\xi \neq 0$), line 301 writes $\sigma(T) = \{a \pm \|\xi\|\} \cup \{\pm 1\}$.
- **Mathematical issue**: Two errors appear in line 301:
  1. When the outer sign is $-1$ ($\theta \equiv \pi \pmod{2\pi}$), the eigenvalues on $\langle \xi \rangle \oplus \mathbb{C}$ are $-(a \pm \|\xi\|)$ rather than $a \pm \|\xi\|$.
  2. The spectrum of $U|_{\langle \xi \rangle^\perp}$ is a *subset* of $\{1, -1\}$ rather than equal to $\{1, -1\}$ (for instance, $\sigma(U|_{\langle \xi \rangle^\perp}) = \emptyset$ when $\langle \xi \rangle^\perp = \{0\}$, and $\sigma(U|_{\langle \xi \rangle^\perp}) = \{1\}$ when $U = I$ on $H \neq \langle \xi \rangle$).
  On $H = \mathbb{C}$ with $U = I$ and $\xi = 1 \neq 0$, $T_- = -\begin{bmatrix} A_1 & 1 \\ \langle \cdot, 1 \rangle & \sqrt{2} \end{bmatrix}$ ($\theta = \pi$) has $\sigma(T_-) = \{-\sqrt{2} - 1, -\sqrt{2} + 1\}$ (not containing $\sqrt{2} + 1$), while $T_+ = +\begin{bmatrix} A_1 & 1 \\ \langle \cdot, 1 \rangle & \sqrt{2} \end{bmatrix}$ ($\theta = 0$) has $\sigma(T_+) = \{\sqrt{2} + 1, \sqrt{2} - 1\}$ (not containing $1$ or $-1$).
- **Formalized counterexamples**: `Papers.arxiv_2108_05703.exists_isSelfAdjoint_kreinOp_spectrum_ne` in [`Papers/arxiv_2108_05703/SpectralSubclasses.lean`](Papers/arxiv_2108_05703/SpectralSubclasses.lean).
- **Formalized statement**: If $T \in G$ is self-adjoint, then $T = s\begin{bmatrix} U A_\xi & \xi \\ \langle \cdot, \xi \rangle & a \end{bmatrix}$ with $s \in \{1, -1\}$, $U^2 = I$, and $U\xi = \xi$; for $\xi \neq 0$, $\sigma(T) = s\bigl(\{a + \|\xi\|, a - \|\xi\|\} \cup \sigma(U|_{\langle \xi \rangle^\perp})\bigr)$ with $\sigma(U|_{\langle \xi \rangle^\perp}) \subseteq \{1, -1\}$ (`Papers.arxiv_2108_05703.isSelfAdjoint_kreinOp_iff` and `Papers.arxiv_2108_05703.spectrum_kreinOp_of_isSelfAdjoint` in [`Papers/arxiv_2108_05703/SpectralSubclasses.lean`](Papers/arxiv_2108_05703/SpectralSubclasses.lean)).

### 4. Section 4, Proposition 4.1 (lines 346–376): Unitary Conjugacy in $G$ vs. Unitary Equivalence on $H \oplus \mathbb{C}$

- **Source statement**: Lines 346–351 state: *"An isometry $T=e^{i\theta}\begin{bmatrix} U A & U(\xi) \\ \langle \cdot, \xi \rangle & a \end{bmatrix}$ and its inverse are unitarily equivalent if and only if there exists a unitary operator $V$ such that $(UA)^*=V^{-1}UAV$, $V(\xi)=V^{-1}(\xi)=-U(\xi)$ and $\theta=n\pi$."*
- **Mathematical issue**: The proof (lines 353–376) conjugates $T$ solely by block-diagonal unitary elements $\mathrm{diag}(V, 1) \in G$. Thus $\theta \in \pi \mathbb{Z}$ is necessary and sufficient for conjugacy of $T$ to $T^{-1}$ *within the subgroup $G$* (forced by matching the $(2, 2)$-entries $e^{i\theta} a = e^{-i\theta} a$), whereas for unitary equivalence on the ambient Hilbert space $H \oplus \mathbb{C}$ via an arbitrary unitary operator $W \in U(H \oplus \mathbb{C})$ (which need not preserve the indefinite form $\mathcal{A}$), $\theta \in \pi \mathbb{Z}$ is sufficient but *not* necessary. On $H = \ell^2(\mathbb{N}, \mathbb{C})$ with $\theta = \pi/2 \notin \pi \mathbb{Z}$, $\xi = e_0 \neq 0$, and $U = \mathrm{diag}(-1, 1, -1, 1, -1, \dots)$, the operator $\mathrm{kreinOp}(T)$ is unitarily equivalent on $H \oplus \mathbb{C}$ to $\mathrm{kreinOp}(T^{-1})$ via an explicit unitary involution swapping $e_0$ with the $\mathbb{C}$-coordinate and swapping odd/even tail basis pairs $(e_{2k+1}, e_{2k+2})$, even though $T$ is not conjugate to $T^{-1}$ by any unitary element of $G$.
- **Formalized counterexample**: `Papers.arxiv_2108_05703.exists_kreinCanonical_isUnitarilyEquiv_inv_theta_not_int_mul_pi_l2` in [`Papers/arxiv_2108_05703/UnitaryEquivCardinality.lean`](Papers/arxiv_2108_05703/UnitaryEquivCardinality.lean).
- **Formalized statement**: Exact necessary and sufficient conditions for conjugacy of $T$ to $T^{-1}$ in $G$ (by $\mathrm{diag}(V, 1)$ or by an arbitrary unitary element of $G$), together with sufficiency for ambient unitary equivalence on $H \oplus \mathbb{C}$ (`Papers.arxiv_2108_05703.exists_kreinUnitaryLift_conj_eq_inv_iff`, `Papers.arxiv_2108_05703.exists_unitary_krein_conj_eq_inv_iff`, and `Papers.arxiv_2108_05703.isUnitarilyEquiv_kreinOp_inv_of_exists_unitary` in [`Papers/arxiv_2108_05703/UnitaryEquivCardinality.lean`](Papers/arxiv_2108_05703/UnitaryEquivCardinality.lean)).

## Source & Attribution

- **Title**: *Group of isometries of the Hilbert ball equipped with the Caratheodory metric*
- **Author(s)**: Mukund Madhav Mishra, Rachna Aggarwal
- **Copyright**: Copyright © 2021 Mukund Madhav Mishra, Rachna Aggarwal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.05703 (`arXiv:2108.05703v2`); arXiv math.MG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Status

Every definition, construction, lemma, proposition, theorem, and example across Sections 2–4 of `arXiv:2108.05703v2` is formalized in `namespace Papers.arxiv_2108_05703` with zero `sorry`s and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Four mathematical discrepancies identified in `arXiv:2108.05703v2` are documented with verified counterexamples and sharp amended formulations in `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Key Declarations |
| --- | --- | --- |
| [`Papers/arxiv_2108_05703/CaratheodoryAut.lean`](Papers/arxiv_2108_05703/CaratheodoryAut.lean) | Section 2 (Carathéodory metric & $\mathrm{Aut}(B)$) | `poincareCaratheodoryDist`, `CaratheodoryBall`, `HilbertBallAut`, `hilbertBallMoebiusAut`, `HilbertBallAut.exists_unitary_mul_moebius` |
| [`Papers/arxiv_2108_05703/PontryaginGroup.lean`](Papers/arxiv_2108_05703/PontryaginGroup.lean) | Section 2 & Proposition 3.1 (Pontryagin group $G$) | `kreinForm`, `kreinSignature`, `kreinIsometryGroup`, `kreinIsometryGroupEquivAlg`, `boostPosOp`, `kreinCanonical`, `exists_kreinCanonical_eq`, `exists_unitary_mul_isSelfAdjoint`, `center_kreinIsometryGroup` |
| [`Papers/arxiv_2108_05703/ProjectiveDynamics.lean`](Papers/arxiv_2108_05703/ProjectiveDynamics.lean) | Theorem 2.1, Theorem 3.2 & dynamical classification | `kreinMoebiusMap`, `kreinToBallAut`, `kreinQuotientCenterEquiv`, `HilbertBallAut.closedBallExtend`, `HilbertBallAut.hayden_suffridge`, `HilbertBallAut.trichotomy`, `isHyperbolicKrein_of_isStarNormal`, `isEllipticKrein_of_mul_self_eq_one` |
| [`Papers/arxiv_2108_05703/SpecialSubclasses.lean`](Papers/arxiv_2108_05703/SpecialSubclasses.lean) | Proposition 3.3 & Proposition 3.5 (reducing subspaces) | `directSumCLM`, `spectrum_directSumCLM`, `kreinSubspaceLift`, `isReducing_kreinSubspaceLift_of_mem_of_reducing`, `isUnitarilyEquiv_kreinCanonical_directSum_of_mem_of_reducing`, `exists_closed_invariant_not_orthogonal_invariant_l2_int`, `kreinSpanSubspace`, `isReducing_kreinSpanSubspace_kreinCanonical_iff` |
| [`Papers/arxiv_2108_05703/SpectralSubclasses.lean`](Papers/arxiv_2108_05703/SpectralSubclasses.lean) | Proposition 3.4, Theorem 3.6, Proposition 3.7 & Proposition 3.8 | `spectrum_kreinCanonical_of_apply_eq_smul`, `isStarNormal_kreinOp_kreinCanonical_iff`, `kreinOp_kreinCanonical_mem_unitary_iff`, `spectrum_kreinOp_of_isStarNormal_kreinCanonical`, `ballBoundaryFixed_of_isStarNormal_kreinCanonical`, `isSelfAdjoint_kreinOp_iff`, `spectrum_kreinOp_of_isSelfAdjoint`, `isUnitary_and_mul_self_eq_one_iff`, `mul_self_eq_one_kreinIsometryGroup_iff`, `spectrum_kreinOp_of_mul_self_eq_one_ne_zero` |
| [`Papers/arxiv_2108_05703/UnitaryEquivCardinality.lean`](Papers/arxiv_2108_05703/UnitaryEquivCardinality.lean) | Proposition 4.1, Proposition 4.2, Theorem 4.3 & Proposition 4.4 | `exists_kreinUnitaryLift_conj_eq_inv_iff`, `exists_unitary_krein_conj_eq_inv_iff`, `isUnitarilyEquiv_kreinOp_inv_of_exists_unitary`, `exists_kreinCanonical_isUnitarilyEquiv_inv_theta_not_int_mul_pi_l2`, `cardinal_kreinIsometryGroup_eq_continuum`, `cardinal_hilbertBallAut_eq_continuum`, `NormalUnitaryClass`, `exists_normalUnitaryClass_spectrum_eq`, `surjective_normalUnitaryClass_spectrum`, `cardinal_normalOperatorSet_eq_continuum`, `cardinal_normalUnitaryClass_eq_continuum` |

## Reusable Spectral Prerequisites

Paper-independent declarations on unitary equivalence of bounded operators and Conway's Borel spectral multiplicity decomposition for normal operators on separable complex Hilbert spaces are placed in:

- `PaperLib/Analysis/Spectral/NormalMultiplicity/Basic.lean` (`ContinuousLinearMap.IsUnitarilyEquiv`, spectrum/normality/self-adjointness invariance, unitary group characterization)
- `PaperLib/Analysis/Spectral/NormalMultiplicity/Decomposition.lean` (`ContinuousLinearMap.exists_antitone_borel_isUnitarilyEquiv_directSum_spectralMul`, `ContinuousLinearMap.exists_isStarNormal_spectrum_eq_of_isCompact`)

## Inner-Product Convention

`arXiv:2108.05703v2` defines inner products $\langle x, y \rangle$ linear in the first argument $x$ and conjugate-linear in the second argument $y$, whereas Mathlib's `inner ℂ u v` (`⟪u, v⟫_ℂ`) is conjugate-linear in `u` and linear in `v`. Consequently, $\langle x, y \rangle_{\mathrm{paper}}$ corresponds to `inner ℂ y x` throughout the formalization.
