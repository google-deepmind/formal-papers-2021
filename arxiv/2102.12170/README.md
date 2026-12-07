# On Super-Recurrent Operators (`arXiv:2102.12170v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies observed between the compiled text of Mohamed Amouch and Otmane Benchiheb, *On Super-Recurrent Operators* (`arXiv:2102.12170v1`, `main.tex`), and the formal statements proved under standard Lean axioms. Counterexamples for Items 1–4 are formalized and verified in `Papers/arxiv-2102.12170/ErrataExamples.lean`, the counterexample for Item 5 is formalized and verified in `Papers/arxiv-2102.12170/HyperplaneCounterexample.lean`, and the counterexample for Item 6 is formalized and verified in `Papers/arxiv-2102.12170/NonSeparableCounterexample.lean` (building on `NonSeparableRigidUnitary.lean`, `NonSeparablePhaseEstimates.lean`, `NonSeparableDriftVectors.lean`, `NonSeparableDriftBounds.lean`, and `NonSeparableShifts.lean`).

### 1. Zero Operator on a One-Dimensional Space in Remark 2.2(1) (`main.tex` L264)

- **Source statement**: Remark 2.2(1) (`main.tex` L264) states without restriction that supercyclicity implies super-recurrence.
- **Note**: In Section 1 (`main.tex` L199), an operator $T$ is supercyclic if there exists $x \in X$ whose projective orbit $\{\lambda T^n x : \lambda \in \mathbb{C},\ n \in \mathbb{N}\}$ (including $n = 0$, where $T^0 = I$) is dense in $X$. In Definition 2.1 (`main.tex` L250–252), $T$ is super-recurrent if for every nonempty open $U \subseteq X$ there exist $n \ge 1$ and $\lambda \in \mathbb{C}$ such that $\lambda T^n(U) \cap U \ne \emptyset$. On $X = \mathbb{C}$, the zero operator $T = 0$ is supercyclic (since $\{\lambda \cdot 0^0 \cdot 1 : \lambda \in \mathbb{C}\} = \mathbb{C}$), whereas for $U = B(1, 1/2)$ and every $n \ge 1$, $\lambda T^n(U) = \{0\}$ is disjoint from $U$.
- **Counterexample**: `Papers.arxiv_2102_12170.zeroCLM_complex_isSupercyclic_not_isSuperRecurrent` (`Papers/arxiv-2102.12170/ErrataExamples.lean`).
- **Formalization**: Require $T \ne 0$ in `IsSupercyclic.isSuperRecurrent` (`Papers/arxiv-2102.12170/Defs.lean`), which holds automatically whenever $\dim_{\mathbb{C}} X \ge 2$ (`not_isSupercyclic_of_two_le_finrank`) or $\dim_{\mathbb{C}} X = \infty$ (`IsSupercyclic.isSuperRecurrent_of_infiniteDimensional`).

### 2. Zero Image Under Commuting Operators in Proposition 3.1 (`main.tex` L311–313)

- **Source statement**: Proposition 3.1 (`main.tex` L311–313) states that if $S \in \mathcal{B}(X)$ satisfies $TS = ST$, then $\mathrm{SRec}(T)$ is invariant under $S$.
- **Note**: Definition 2.1 (`main.tex` L254) defines a super-recurrent vector as an element of $X \setminus \{0\}$, so $0 \notin \mathrm{SRec}(T)$. Taking $X = \mathbb{C}$, $T = I$, and $S = 0$ gives $TS = ST$ and $1 \in \mathrm{SRec}(T)$, yet $S(1) = 0 \notin \mathrm{SRec}(T)$ (and more generally $Sx \notin \mathrm{SRec}(T)$ whenever $x \in \mathrm{SRec}(T) \cap \ker S$).
- **Counterexample**: `Papers.arxiv_2102_12170.commute_zeroCLM_not_mapsTo_superRecurrentVectors` (`Papers/arxiv-2102.12170/ErrataExamples.lean`).
- **Formalization**: Restrict invariance to vectors with $Sx \ne 0$, proving $S(\mathrm{SRec}(T)) \setminus \{0\} \subseteq \mathrm{SRec}(T)$ (`Commute.isSuperRecurrentVector_apply` and `Commute.mapsTo_superRecurrentVectors_sdiff_zero`) and $S(\mathrm{SRec}(T)) \subseteq \mathrm{SRec}(T)$ when $S$ is injective (`Commute.mapsTo_superRecurrentVectors_of_injective`) in `Papers/arxiv-2102.12170/Properties.lean`.

### 3. Quasinilpotent Operators in Theorem 4.1 (`main.tex` L590–593)

- **Source statement**: Theorem 4.1 (`main.tex` L590–593) states that if $T \in \mathcal{B}(X)$ is super-recurrent on a complex Banach space $X$, then there exists $R > 0$ such that each connected component of $\sigma(T)$ intersects the circle $\{z \in \mathbb{C} : |z| = R\}$.
- **Note**: When $T$ is super-recurrent and quasinilpotent ($\sigma(T) = \{0\}$), the unique connected component of $\sigma(T)$ is $\{0\}$, which is disjoint from $\{z \in \mathbb{C} : |z| = R\}$ for every $R > 0$ (matching the $R \ge 0$ / non-quasinilpotent formulation of Bayart–Matheron, *Dynamics of Linear Operators*, Theorem 1.24). On $\ell^2(\mathbb{N})$, the weighted backward shift $(Tx)_n = (n + 1)^{-1} x_{n+1}$ is super-recurrent and satisfies $\sigma(T) = \{0\}$.
- **Counterexample**: `Papers.arxiv_2102_12170.quasinilpotentShiftCLM_isSuperRecurrent_and_spectrum` (`Papers/arxiv-2102.12170/ErrataExamples.lean`).
- **Formalization**: Include the non-quasinilpotent hypothesis $\sigma(T) \ne \{0\}$ in `IsSuperRecurrent.exists_sphere_inter_connectedComponent_spectrum` (`Papers/arxiv-2102.12170/Spectral.lean`).

### 4. Intermediate Dense-Range Claim in the Proof of Theorem 4.4 (`main.tex` L691)

- **Source statement**: Within the proof of Theorem 4.4 (`main.tex` L671–710), line 691 claims that for $T_0 := \lambda^{-1} T|_{X_0}$ on the $T$-invariant hyperplane $X_0 = \ker x_0^*$, the operator $T_0 - I$ has dense range in $X_0$.
- **Note**: On $X = \mathbb{C}^3$ with $T = I_{\mathbb{C}^3}$ and $\lambda = 1$, $T$ is super-recurrent, $\dim_{\mathbb{C}} X = 3 > 1$, and $1 \in \sigma_p(T^*)$, yet for every $T$-invariant closed hyperplane $X_0 = \ker x^*$, the restriction $T_0 = I_{X_0}$ satisfies $T_0 - I = 0$, whose range $\{0\}$ is not dense in $X_0$ (even though $T_0 = I_{X_0}$ is still recurrent on $X_0$).
- **Counterexample**: `Papers.arxiv_2102_12170.id_euclidean_three_hyperplane_sub_id_not_denseRange` (`Papers/arxiv-2102.12170/ErrataExamples.lean`).
- **Formalization**: `IsSuperRecurrent.mem_closure_range_sub_id_of_adjoint_eigenvector` and `IsSuperRecurrent.isRecurrentOperator_restrict_of_denseRange_or_mem_range` (`Papers/arxiv-2102.12170/AdjointSpectrum.lean`) prove unconditionally that $y := (\mu^{-1} T)u - u \in \overline{\mathrm{range}(T_0 - I)}$ whenever $x^*(u) = 1$, and establish recurrence of $T_0$ whenever $\mathrm{range}(T_0 - I)$ is dense or $y \in \mathrm{range}(T_0 - I)$ (covering all finite-dimensional and closed-range cases; see also Item 5 and `Papers/arxiv-2102.12170/HyperplaneRecurrence.lean`).

### 5. Arbitrary Adjoint-Eigenvector Choice in Theorem 4.4 (`main.tex` L680–709)

- **Source statement**: Within the proof of Theorem 4.4 (`main.tex` L671–710), line 680 selects an arbitrary nonzero adjoint eigenvector $x_0^* \in \ker(T^* - \lambda I) \setminus \{0\}$ and sets $X_0 := \ker x_0^*$, claiming that $T_0 := \lambda^{-1} T|_{X_0}$ is recurrent on $X_0$.
- **Note**: Unlike supercyclic operators (whose adjoint eigenspaces have dimension at most $1$), a super-recurrent (or even recurrent) operator can satisfy $\dim \ker(T^* - \lambda I) \ge 2$. In that situation, recurrence of $\lambda^{-1} T|_{\ker x_0^*}$ does not hold for every $x_0^* \in \ker(T^* - \lambda I) \setminus \{0\}$: on the separable complex Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$, there exists a recurrent (hence super-recurrent) operator $S$ with $1 \in \sigma_p(S^*)$ and an explicit eigenvector $x_0^* \in (\ell^2)^* \setminus \{0\}$ ($x_0^* \circ S = x_0^*$) such that $S|_{\ker x_0^*}$ is not recurrent.
- **Counterexample**: `Papers.arxiv_2102_12170.recurrentCounterexampleCLM_hyperplane_not_isRecurrentOperator` and `Papers.arxiv_2102_12170.exists_recurrentCLM_adjointEigenvector_hyperplane_not_isRecurrentOperator` (`Papers/arxiv-2102.12170/HyperplaneCounterexample.lean`).
- **Formalization**: In `Papers/arxiv-2102.12170/HyperplaneRecurrence.lean`, every nonzero eigenvector $x^* \in \ker(T^* - \mu I)$ works when $\dim X < \infty$ with $\dim_{\mathbb{C}} X > 1$ (`IsSuperRecurrent.isRecurrentOperator_restrict_of_finiteDimensional`) or when $\dim \ker(T^* - \mu I) = 1$ on an arbitrary complex Banach space with $\dim_{\mathbb{C}} X > 1$ (`IsSuperRecurrent.isRecurrentOperator_restrict_of_eigenspace_dim_one`); for any separable complex Banach space with $\dim_{\mathbb{C}} X > 1$, `IsSuperRecurrent.exists_hyperplane_isRecurrentOperator_of_separableSpace` proves Theorem 4.4 by exhibiting a suitable linear combination $x^* = x_2^* - \gamma x_1^* \in \ker(T^* - \mu I) \setminus \{0\}$ via the $G_\delta$ property of $\mathrm{SRec}(T)$ and a Kuratowski–Ulam dense-slice argument.

### 6. Non-Separable Complex Banach Spaces in Theorem 4.4 (`main.tex` L181, L671–710)

- **Source statement**: Section 1 (`main.tex` L181) lets $X$ be an arbitrary complex Banach space without assuming separability, and Theorem 4.4 (`main.tex` L671–710) states that for every complex Banach space $X$ with $\dim(X) > 1$, every super-recurrent operator $T$ on $X$, and every $\lambda \in \sigma_p(T^*)$, there exists a closed $T$-invariant hyperplane $X_0 \subset X$ such that $T_0 := \lambda^{-1} T|_{X_0}$ is recurrent on $X_0$.
- **Note**: Theorem 4.4 fails in general on non-separable complex Banach spaces when the adjoint eigenspace has dimension $\ge 2$. Specifically, on the non-separable complex Banach space $X = \mathbb{C} \times \mathbb{C} \times K_0 \times K_0 \times Z_1$ (where $K_0 = L^2([0, 1))$ and $Z_1 = \ell^2(\mathbb{C} \times \mathbb{N}, \mathbb{C})$, with $\dim_{\mathbb{C}} X > 1$), the bounded linear operator $T(c, t, h_1, h_2, w) = (c, t, A_0 h_1 + c(v + y_{0,1}), A_0 h_2 + c y_{0,2} + t v, B w)$ is recurrent (hence super-recurrent) and satisfies $\sigma_p(T^*) = \{1\}$, yet for every $\mu \in \mathbb{C}$ and every nonzero adjoint eigenvector $x^* \in X^*$ ($x^* \circ T = \mu x^*$), the restriction $(\mu^{-1} T)|_{\ker x^*}$ is not recurrent on $\ker x^*$.
- **Counterexample**: `Papers.arxiv_2102_12170.nonSepModelOp_isRecurrentOperator`, `Papers.arxiv_2102_12170.nonSepModelOp_adjointPointSpectrum_eq`, `Papers.arxiv_2102_12170.nonSepModelOp_every_invariant_hyperplane_not_isRecurrentOperator`, and `Papers.arxiv_2102_12170.exists_nonSeparable_superRecurrent_adjointEigenvector_no_hyperplane_recurrent` (`Papers/arxiv-2102.12170/NonSeparableCounterexample.lean`).
- **Formalization**: Require `[TopologicalSpace.SeparableSpace X]` in the general-multiplicity case of Theorem 4.4 (`IsSuperRecurrent.exists_hyperplane_isRecurrentOperator_of_separableSpace` in `Papers/arxiv-2102.12170/HyperplaneRecurrence.lean`); without separability, Theorem 4.4 still holds in every finite-dimensional space (`IsSuperRecurrent.isRecurrentOperator_restrict_of_finiteDimensional`) and whenever $\dim \ker(T^* - \mu I) = 1$ (`IsSuperRecurrent.isRecurrentOperator_restrict_of_eigenspace_dim_one`).

### 7. Dimension Requirement $\dim X \ge 2$ in Example 3.9 (`main.tex` L524–532)

- **Source statement**: Example 3.9 (`main.tex` L524–532) defines $T e_{i_0} = \lambda e_{i_0}$ ($\lambda \ne 0$) and $T e_i = 0$ for $i \in I \setminus \{i_0\}$, concluding that $T$ is not super-recurrent because it does not have dense range.
- **Note**: If $|I| = 1$ (so $\dim_{\mathbb{C}} X = 1$), then $I \setminus \{i_0\} = \emptyset$ and $T = \lambda I$ is invertible, hence super-recurrent. The non-dense-range argument requires $|I| \ge 2$ (i.e., $\dim_{\mathbb{C}} X \ge 2$).
- **Formalization**: `not_isSuperRecurrent_rankOneCLM` includes the nontrivial-kernel hypothesis `∃ y : X, φ y = 0 ∧ y ≠ 0` (equivalently $\dim_{\mathbb{C}} X \ge 2$), and `not_isSuperRecurrent_lpSingleBasisCLM` includes `[Nontrivial I]` on $\ell^2(I, \mathbb{C})$ (`Papers/arxiv-2102.12170/Properties.lean`).

### 8. Modulus and Distinctness Hypotheses in Remark 4.3 (`main.tex` L655–663)

- **Source statement**: Remark 4.3 (`main.tex` L658) lets $(\lambda_n)_{n \in \mathbb{N}}$ be a sequence of nonzero complex numbers "of the same argument" and defines $T(x_1, x_2, \dots) = (\lambda_1 x_1, \lambda_2 x_2, \dots)$ on $\ell^2(\mathbb{N})$, concluding that $T$ is super-recurrent and $\sigma_p(T^*)$ is infinite.
- **Note**: By Theorem 4.2, super-recurrence requires the eigenvalues to have the same *modulus* ($|\lambda_n| = R > 0$, which also ensures boundedness of $T$), whereas having the same argument with unbounded or varying moduli need not even define a bounded or super-recurrent operator. Moreover, for $\sigma_p(T^*)$ to be infinite, the sequence $(\lambda_n)$ must take infinitely many distinct values (e.g., be injective).
- **Formalization**: `isSuperRecurrent_diagLpCLM` assumes `∀ n : ℕ, ‖d n‖ = R` with `0 < R`, and `infinite_adjointPointSpectrum_diagLpCLM` assumes `Function.Injective d` (alongside boundedness of `d`) in `Papers/arxiv-2102.12170/AdjointSpectrum.lean`.

## Source & Attribution

- **Title**: *On super-recurrent operators*
- **Author(s)**: Mohamed Amouch, Otmane Benchiheb
- **Copyright**: Copyright © 2021 Mohamed Amouch, Otmane Benchiheb (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.12170v1 (`arXiv:2102.12170v1`); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers Sections 1–4 of Mohamed Amouch and Otmane Benchiheb, *On Super-Recurrent Operators* (`arXiv:2102.12170v1`, `main.tex`). All formalized declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical Mathlib and PaperLib carriers (`ContinuousLinearMap`, `StrongDual`, `EuclideanSpace`, `lp`, `spectrum`, `Dynamics.recurrentSet`, and `ContinuousLinearMap.holoCalc`).

For Theorem 4.4 (`main.tex` L671–710), `AdjointSpectrum.lean` proves the unconditional closure membership $(\mu^{-1} T)u - u \in \overline{\mathrm{range}(T_0 - I)}$ and establishes recurrence of $T_0 := \mu^{-1} T|_{\ker x^*}$ whenever $\mathrm{range}(T_0 - I)$ is dense or $(\mu^{-1} T)u - u \in \mathrm{range}(T_0 - I)$. `HyperplaneRecurrence.lean` proves Theorem 4.4 unconditionally under standard Lean axioms in every finite-dimensional complex normed space with $\dim_{\mathbb{C}} X > 1$ (`isRecurrentOperator_restrict_of_finiteDimensional`), for every multiplicity-one adjoint eigenspace ($\dim \ker(T^* - \mu I) = 1$) on an arbitrary complex Banach space with $\dim_{\mathbb{C}} X > 1$ (`isRecurrentOperator_restrict_of_eigenspace_dim_one`), and on every separable complex Banach space with $\dim_{\mathbb{C}} X > 1$ (`exists_hyperplane_isRecurrentOperator_of_separableSpace`, constructing a suitable adjoint eigenvector $x^* = x_2^* - \gamma x_1^* \in \ker(T^* - \mu I) \setminus \{0\}$ via a Kuratowski–Ulam dense-slice argument on the $G_\delta$ set $\mathrm{SRec}(T)$). Complementing these positive results, `HyperplaneCounterexample.lean` exhibits an explicit separable Hilbert-space counterexample showing that the source proof's arbitrary-eigenvector selection (`main.tex` L680–709) can fail, and `NonSeparableCounterexample.lean` constructs an explicit non-separable complex Banach-space counterexample showing that separability cannot be dropped from Theorem 4.4 when $\dim \ker(T^* - \mu I) \ge 2$.

Eight formalization notes are documented in `## Formalization Notes` (including hypothesis clarifications for Example 3.9 and Remark 4.3 in Items 7–8, and six statement/proof refinements with compiling counterexamples in `Papers/arxiv-2102.12170/ErrataExamples.lean`, `Papers/arxiv-2102.12170/HyperplaneCounterexample.lean`, and `Papers/arxiv-2102.12170/NonSeparableCounterexample.lean`):

1. **Remark 2.2(1)** (`main.tex` L264): on $X = \mathbb{C}$, the zero operator $T = 0$ is supercyclic (via the $n = 0$ projective orbit $\mathbb{C} \cdot T^0(1) = \mathbb{C}$) yet fails super-recurrence (which requires $n \ge 1$); `IsSupercyclic.isSuperRecurrent` includes $T \ne 0$ (automatic whenever $\dim_{\mathbb{C}} X \ge 2$ or $\dim_{\mathbb{C}} X = \infty$).
2. **Proposition 3.1** (`main.tex` L311–313): since $\mathrm{SRec}(T) \subseteq X \setminus \{0\}$ by definition, a commuting operator $S$ with $TS = ST$ satisfies $S(\mathrm{SRec}(T)) \setminus \{0\} \subseteq \mathrm{SRec}(T)$ (rather than $S(\mathrm{SRec}(T)) \subseteq \mathrm{SRec}(T)$, which fails for $S = 0$).
3. **Theorem 4.1** (`main.tex` L590–593): when $T$ is super-recurrent and quasinilpotent ($\sigma(T) = \{0\}$, realized by a weighted backward shift on $\ell^2(\mathbb{N})$), the unique connected component $\{0\}$ of $\sigma(T)$ does not intersect $\{|z| = R\}$ for any $R > 0$; `IsSuperRecurrent.exists_sphere_inter_connectedComponent_spectrum` assumes $\sigma(T) \ne \{0\}$.
4. **Theorem 4.4 intermediate claim** (`main.tex` L691): within the proof of Theorem 4.4 (`main.tex` L671–710), line 691 claims that $T_0 - I$ has dense range on $X_0 = \ker x^*$, which fails for $T = I_{\mathbb{C}^3}$; `IsSuperRecurrent.mem_closure_range_sub_id_of_adjoint_eigenvector` proves $(\mu^{-1} T)u - u \in \overline{\mathrm{range}(T_0 - I)}$ unconditionally.
5. **Theorem 4.4 arbitrary-eigenvector choice** (`main.tex` L680–709): within the proof of Theorem 4.4, choosing an *arbitrary* $x_0^* \in \ker(T^* - \lambda I) \setminus \{0\}$ when $\dim \ker(T^* - \lambda I) \ge 2$ need not yield a recurrent restriction $\lambda^{-1} T|_{\ker x_0^*}$; `HyperplaneCounterexample.lean` constructs an explicit recurrent (hence super-recurrent) operator $S$ on $\ell^2(\mathbb{N}, \mathbb{C})$ with $x_0^* \circ S = x_0^*$ such that $S|_{\ker x_0^*}$ is not recurrent, while `HyperplaneRecurrence.lean` proves Theorem 4.4 on separable Banach spaces by selecting a good eigenvector via Kuratowski–Ulam.
6. **Theorem 4.4 non-separable failure** (`main.tex` L181, L671–710): on non-separable complex Banach spaces, Theorem 4.4 fails when $\dim \ker(T^* - \lambda I) \ge 2$; `NonSeparableCounterexample.lean` constructs an explicit non-separable complex Banach space $X$ with $\dim_{\mathbb{C}} X > 1$ and a recurrent (hence super-recurrent) operator $T \in \mathcal{B}(X)$ with $\sigma_p(T^*) = \{1\}$ such that **no** nonzero adjoint eigenvector $x^*$ gives a recurrent restriction $(\mu^{-1} T)|_{\ker x^*}$.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2102.12170.lean` | Top-level umbrella importing all paper modules |
| `Papers/arxiv-2102.12170/Defs.lean` | Core definitions (`IsSuperRecurrent`, `IsSuperRecurrentVector`, `superRecurrentVectors`, `IsSupercyclic`, `IsRecurrentOperator`, `IsQuasiSimilar`, `IsSimilar`), Kronecker approximation, diagonal operators on $\mathbb{C}^n$, Hilden–Wallen dimension obstruction, and all four Section 2 diagram separations |
| `Papers/arxiv-2102.12170/Properties.lean` | Commutant invariance, polynomial invariant subspaces, dense range, quasi-similarity/similarity invariance, neighborhood and sequence characterizations, direct-sum factors, Baire density equivalence, rank-one and $\ell^2(I)$ basis examples, nonzero scalar invariance, and iterate invariance |
| `Papers/arxiv-2102.12170/Spectral.lean` | Spectral circle intersection for connected components of $\sigma(T)$ (Theorem 4.1) via Riesz–Dunford functional calculus |
| `Papers/arxiv-2102.12170/AdjointSpectrum.lean` | Adjoint point spectrum circle containment and dense range of $T - \mu I$ (Theorem 4.2), $\ell^2(\mathbb{N})$ diagonal operators with infinite $\sigma_p(T^*)$, invariant hyperplane closure/dense-range results, and dense eigenvector-span criterion |
| `Papers/arxiv-2102.12170/HyperplaneRecurrence.lean` | Section 1 recurrent-vector density equivalence (`isRecurrentOperator_iff_dense_recurrentSet`), finite-dimensional and multiplicity-one invariant hyperplane theorems, and the separable complex Banach-space invariant hyperplane theorem |
| `Papers/arxiv-2102.12170/HyperplaneCounterexample.lean` | Explicit separable Hilbert-space counterexample on $\ell^2(\mathbb{N}, \mathbb{C})$ showing recurrence can fail on $\ker x_0^*$ for an arbitrarily chosen adjoint eigenvector $x_0^*$ |
| `Papers/arxiv-2102.12170/NonSeparableRigidUnitary.lean` | Unitary multiplication operator $A_0$ on $K_0 = L^2([0, 1))$ with $\sigma_p(A_0^*) = \emptyset$ and lacunary phase denominators |
| `Papers/arxiv-2102.12170/NonSeparablePhaseEstimates.lean` | Quantitative exponential-sum estimates and dyadic interval bounds for $A_0$ |
| `Papers/arxiv-2102.12170/NonSeparableDriftVectors.lean` | Dyadic $L^2$ norm bridge, block schedule, and dense rational complex sequence for the non-separable counterexample |
| `Papers/arxiv-2102.12170/NonSeparableDriftBounds.lean` | Block-structured drift vectors $v, y_{0,1}, y_{0,2} \in K_0$ and two-sided orbit-sum bounds under $A_0$ |
| `Papers/arxiv-2102.12170/NonSeparableShifts.lean` | Weighted backward shift $B$ on $Z_1 = \ell^2(\mathbb{C} \times \mathbb{N}, \mathbb{C})$ with $\sigma_p(B^*) = \emptyset$ and block-bad separation |
| `Papers/arxiv-2102.12170/NonSeparableCounterexample.lean` | Explicit non-separable complex Banach-space counterexample showing Theorem 4.4 fails in general without separability |
| `Papers/arxiv-2102.12170/ErrataExamples.lean` | Compiling counterexamples for the first four discrepancies in `## Formalization Notes` |

## Source Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2102_12170`) |
|:--- |:--- |
| Section 1 recurrence characterization (L217–221) | `IsRecurrentOperator`, `isRecurrentOperator_iff_dense_recurrentSet` |
| Definition 2.1 (L249–259) | `IsSuperRecurrent`, `IsSuperRecurrentVector`, `superRecurrentVectors` |
| Remarks 2.2(1)–(2) (L261–286) | `IsSupercyclic.isSuperRecurrent`, `IsSupercyclic.isSuperRecurrent_of_infiniteDimensional`, `not_isSupercyclic_of_two_le_finrank`, `isSuperRecurrent_diagEuclidean`, `IsRecurrentOperator.isSuperRecurrent`, `isRecurrentOperator_diagEuclidean_iff` |
| Comparison diagram (L288–303) | `isSupercyclic_of_isHypercyclic`, `isRecurrentOperator_of_isHypercyclic`, `exists_isSupercyclic_not_isHypercyclic`, `exists_isRecurrentOperator_not_isHypercyclic`, `exists_isSuperRecurrent_not_isSupercyclic`, `exists_isSuperRecurrent_not_isRecurrentOperator` |
| Proposition 3.1 (L311–324) | `Commute.isSuperRecurrentVector_apply`, `Commute.mapsTo_superRecurrentVectors_sdiff_zero`, `Commute.mapsTo_superRecurrentVectors_of_injective` |
| Theorem 3.2 (L330–340) | `aeval_mem_superRecurrentVectors`, `exists_invariant_submodule_superRecurrentVectors` |
| Remark 3.3 (L342–344) | `IsSuperRecurrent.denseRange` |
| Proposition 3.4 & Remark 3.5 (L351–371) | `IsQuasiSimilar.isSuperRecurrent`, `IsSimilar.isSuperRecurrent_iff` |
| Theorem 3.6 (L390–424) | `isSuperRecurrent_iff_tendsto_seq`, `isSuperRecurrent_iff_nhds_zero`, `isSuperRecurrent_tfae` |
| Proposition 3.7 (L429–441) | `isSuperRecurrent_prodMap_left`, `isSuperRecurrent_prodMap_right` |
| Theorem 3.8 (L460–519) | `isSuperRecurrent_iff_dense_superRecurrentVectors` |
| Example 3.9 (L524–532) | `rankOneCLM`, `isSuperRecurrentVector_rankOneCLM`, `not_isSuperRecurrent_rankOneCLM`, `lpSingleBasisCLM`, `isSuperRecurrentVector_lpSingleBasisCLM`, `not_isSuperRecurrent_lpSingleBasisCLM` |
| Remark 3.10 (L534–538) | `superRecurrentVectors_smul`, `isSuperRecurrent_smul_iff` |
| Theorem 3.11 (L543–573) | `superRecurrentVectors_pow`, `isSuperRecurrent_pow_iff` |
| Theorem 4.1 (L590–613) | `IsSuperRecurrent.exists_sphere_inter_connectedComponent_spectrum` |
| Theorem 4.2 (L629–653) | `adjointPointSpectrum`, `IsSuperRecurrent.exists_adjointPointSpectrum_subset_sphere`, `IsSuperRecurrent.denseRange_sub_smul_id_of_notMem_sphere`, `IsSuperRecurrent.exists_sphere_adjointPointSpectrum_and_denseRange` |
| Remark 4.3 (L655–663) | `diagLpCLM`, `isSuperRecurrent_diagLpCLM`, `infinite_adjointPointSpectrum_diagLpCLM` |
| Theorem 4.4 (L671–710, closure & partial cases) | `IsSuperRecurrent.mem_closure_range_sub_id_of_adjoint_eigenvector`, `IsSuperRecurrent.isRecurrentOperator_restrict_of_denseRange_or_mem_range` |
| Theorem 4.4 (L671–710, finite-dim, multiplicity-1, separable) | `IsSuperRecurrent.isRecurrentOperator_restrict_of_finiteDimensional`, `IsSuperRecurrent.denseRange_sub_id_restrict_of_eigenspace_dim_one`, `IsSuperRecurrent.isRecurrentOperator_restrict_of_eigenspace_dim_one`, `IsSuperRecurrent.exists_hyperplane_isRecurrentOperator_of_separableSpace` |
| Theorem 4.4 (L680–709, arbitrary-eigenvector counterexample) | `recurrentCounterexampleCLM_hyperplane_not_isRecurrentOperator`, `exists_recurrentCLM_adjointEigenvector_hyperplane_not_isRecurrentOperator` |
| Theorem 4.4 (L181, L671–710, non-separable counterexample) | `NonSepCounterexampleSpace`, `not_separableSpace_nonSepCounterexampleSpace`, `one_lt_rank_nonSepCounterexampleSpace`, `nonSepModelOp`, `nonSepModelOp_isRecurrentOperator`, `nonSepModelOp_isSuperRecurrent`, `nonSepModelOp_adjointPointSpectrum_eq`, `nonSepModelOp_every_invariant_hyperplane_not_isRecurrentOperator`, `exists_nonSeparable_superRecurrent_adjointEigenvector_no_hyperplane_recurrent` |
| Proposition 4.5 (L715–732) | `IsSuperRecurrent.of_dense_span_eigenvectors_sphere` |
