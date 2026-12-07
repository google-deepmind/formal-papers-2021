module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Faustino, "On fractional
   semidiscrete Dirac operators of L\'evy-Leblond type", arXiv:2105.00355,
   https://arxiv.org/abs/2105.00355, DOI: https://doi.org/10.1002/mana.202100234. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00355.BrillouinZone

/-!
# Spatial Discrete Dirac Operator, Discrete Laplacian, and Fourier Multipliers

Spatial discrete Dirac operators $D_h$ on $\mathbb{C} \otimes \mathcal{C}\ell_{n,n}$ and
$\mathbb{C} \otimes \mathcal{C}\ell_{n+1,n+1}$, discrete Laplacian $\Delta_h$, Witt grading
anticommutation relations and algebraic factorization $(D_h)^2 = -\Delta_h$, discrete Schwartz
continuity on $\mathcal{S}(h\mathbb{Z}^n)$, $\ell_1$ summability bounds, and discrete Fourier
multiplier identities from Sections 3.1 and 3.2 of Nelson Faustino, *On fractional semidiscrete
Dirac operators of Lévy-Leblond type* (`arXiv:2105.00355v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_00355.embedSpatialCLM`, `wittCompCLM`: continuous $\mathbb{C}$-linear
  maps for spatial embedding and Witt component projections.
* `Papers.arxiv_2105_00355.discreteDiracSpatial`, `discreteDirac`,
  `discreteDirac_eq_sum_eGen`, `discreteLaplacian`, `wittF_mul_discreteDirac`,
  `wittFDag_mul_discreteDirac`, `wittComp_discreteDirac`, `discreteDiracSpatial_sq`,
  `discreteDirac_sq`: spatial discrete Dirac operator $D_h$, discrete Laplacian $\Delta_h$,
  Witt anticommutation relations, and factorization $(D_h)^2 = -\Delta_h$.
* `Papers.arxiv_2105_00355.IsRapidDecayLattice.shift`, `IsRapidDecayLattice.sub_shift`,
  `schwartzDiscreteDiracSpatial`, `schwartzDiscreteDirac`, `schwartzDiscreteLaplacian`,
  `IsRapidDecayLattice.discreteDiracSpatial`, `IsRapidDecayLattice.discreteDirac`,
  `IsRapidDecayLattice.discreteLaplacian`: shift invariance and continuous discrete Schwartz
  mapping properties on $\mathcal{S}(h\mathbb{Z}^n)$.
* `Papers.arxiv_2105_00355.summable_discreteDiracSpatial`, `summable_discreteDirac`,
  `summable_discreteLaplacian`, `discreteFourier_discreteDiracSpatial`,
  `discreteFourier_discreteDirac`, `discreteFourier_neg_discreteLaplacian`: $\ell_1$ summability
  and discrete Fourier multiplier identities $\mathcal{F}_h(D_h \Psi) = \mathbf{z}_h
  \mathcal{F}_h \Psi$ and $\mathcal{F}_h(-\Delta_h \Phi) = d_h^2 \mathcal{F}_h \Phi$.

## Source correspondence

* Section 3.1, eqs. `DiracEqh`, `discreteLaplacian` (`LevyLeblond_Preprint.tex:418-431`):
  `discreteDiracSpatial`, `discreteDirac`, `discreteDirac_eq_sum_eGen`, `discreteLaplacian`,
  `discreteDiracSpatial_sq`, `discreteDirac_sq`.
* Section 3.2 & Section 3.2/4.3 Witt relations (`LevyLeblond_Preprint.tex:457-469,617,923`):
  `wittF_mul_discreteDirac`, `wittFDag_mul_discreteDirac`,
  `wittF_mul_wittFDag_mul_discreteDirac`, `wittFDag_mul_wittF_mul_discreteDirac`,
  `schwartzDiscreteDiracSpatial`, `schwartzDiscreteDirac`, `schwartzDiscreteLaplacian`,
  `discreteFourier_discreteDiracSpatial`, `discreteFourier_discreteDirac`,
  `discreteFourier_neg_discreteLaplacian`.

## Formalization Notes

None.
-/

public section
open scoped ComplexConjugate Topology ENNReal NNReal ContDiff
namespace Papers.arxiv_2105_00355

open MeasureTheory Filter Set

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev ClN (n : ℕ) := ClComplex n n
private abbrev ClSucc (n : ℕ) := ClComplex (n + 1) (n + 1)
private abbrev Lat (n : ℕ) (h : ℝ) := latticeSubgroup n h

/-! ### 1. Continuous Linear Maps for Spatial Embedding and Witt Projections -/

/-- Spatial subalgebra embedding `embedSpatial n` bundled as a continuous $\mathbb{C}$-linear
map. -/
noncomputable def embedSpatialCLM (n : ℕ) : ClComplex n n →L[ℂ] ClComplex (n + 1) (n + 1) :=
  (embedSpatial n).toLinearMap.mkContinuous 1 fun a ↦ by simp

@[simp, grind =] theorem embedSpatialCLM_apply (n : ℕ) (a : ClComplex n n) :
    embedSpatialCLM n a = embedSpatial n a := by rfl

/-- Coordinate projection `wittComp n m` onto the $m$-th Witt ansatz component bundled as a
continuous $\mathbb{C}$-linear map. -/
noncomputable def wittCompCLM (n : ℕ) (m : Fin 4) :
    ClComplex (n + 1) (n + 1) →L[ℂ] ClComplex n n :=
  (wittComp n m).mkContinuous 2 (norm_wittComp_le n m)

@[simp, grind =] theorem wittCompCLM_apply (n : ℕ) (m : Fin 4) (Ψ : ClComplex (n + 1) (n + 1)) :
    wittCompCLM n m Ψ = wittComp n m Ψ := by rfl

/-! ### 2. Spatial Discrete Dirac Operator, Discrete Laplacian, and $(D_h)^2 = -\Delta_h$ -/

/-- Spatial discrete Dirac operator $D_h$ acting on
$\mathbb{C} \otimes \mathcal{C}\ell_{n,n}$-valued lattice functions. -/
noncomputable def discreteDiracSpatial {n : ℕ} (h : ℝ)
    (Φ : latticeSubgroup n h → ClComplex n n) (x : latticeSubgroup n h) : ClComplex n n :=
  ∑ j : Fin n, eSpatialNeg n j *
    ((2 * h : ℂ)⁻¹ • (Φ (x + latticeStep n h j) - Φ (x - latticeStep n h j))) +
  ∑ j : Fin n, eSpatialPos n j *
    ((2 * h : ℂ)⁻¹ • ((2 : ℂ) • Φ x - Φ (x + latticeStep n h j) - Φ (x - latticeStep n h j)))

/-- Unfolding equation for `discreteDiracSpatial`. -/
theorem discreteDiracSpatial_def {n : ℕ} (h : ℝ)
    (Φ : latticeSubgroup n h → ClComplex n n) (x : latticeSubgroup n h) :
    discreteDiracSpatial h Φ x =
      ∑ j : Fin n, eSpatialNeg n j *
        ((2 * h : ℂ)⁻¹ • (Φ (x + latticeStep n h j) - Φ (x - latticeStep n h j))) +
      ∑ j : Fin n, eSpatialPos n j *
        ((2 * h : ℂ)⁻¹ •
          ((2 : ℂ) • Φ x - Φ (x + latticeStep n h j) - Φ (x - latticeStep n h j))) := by
  rfl

@[simp] theorem discreteDiracSpatial_zero {n : ℕ} (h : ℝ) (x : latticeSubgroup n h) :
    discreteDiracSpatial h (0 : latticeSubgroup n h → ClComplex n n) x = 0 := by
  simp [discreteDiracSpatial_def]

/-- Additivity of `discreteDiracSpatial`. -/
theorem discreteDiracSpatial_add {n : ℕ} (h : ℝ)
    (Φ₁ Φ₂ : latticeSubgroup n h → ClComplex n n) (x : latticeSubgroup n h) :
    discreteDiracSpatial h (fun y ↦ Φ₁ y + Φ₂ y) x =
      discreteDiracSpatial h Φ₁ x + discreteDiracSpatial h Φ₂ x := by
  rw [discreteDiracSpatial_def, discreteDiracSpatial_def, discreteDiracSpatial_def]
  have h1 : ∀ j : Fin n,
      eSpatialNeg n j * ((2 * h : ℂ)⁻¹ •
        ((Φ₁ (x + latticeStep n h j) + Φ₂ (x + latticeStep n h j)) -
          (Φ₁ (x - latticeStep n h j) + Φ₂ (x - latticeStep n h j)))) =
      eSpatialNeg n j * ((2 * h : ℂ)⁻¹ •
        (Φ₁ (x + latticeStep n h j) - Φ₁ (x - latticeStep n h j))) +
      eSpatialNeg n j * ((2 * h : ℂ)⁻¹ •
        (Φ₂ (x + latticeStep n h j) - Φ₂ (x - latticeStep n h j))) := fun j ↦ by
    rw [← mul_add, ← smul_add]; congr 2; abel
  have h2 : ∀ j : Fin n,
      eSpatialPos n j * ((2 * h : ℂ)⁻¹ •
        ((2 : ℂ) • (Φ₁ x + Φ₂ x) -
          (Φ₁ (x + latticeStep n h j) + Φ₂ (x + latticeStep n h j)) -
          (Φ₁ (x - latticeStep n h j) + Φ₂ (x - latticeStep n h j)))) =
      eSpatialPos n j * ((2 * h : ℂ)⁻¹ •
        ((2 : ℂ) • Φ₁ x - Φ₁ (x + latticeStep n h j) - Φ₁ (x - latticeStep n h j))) +
      eSpatialPos n j * ((2 * h : ℂ)⁻¹ •
        ((2 : ℂ) • Φ₂ x - Φ₂ (x + latticeStep n h j) - Φ₂ (x - latticeStep n h j))) := fun j ↦ by
    rw [← mul_add, ← smul_add, smul_add]; congr 2; abel
  simp_rw [h1, h2, Finset.sum_add_distrib]
  abel

/-- Complex scalar homogeneity of `discreteDiracSpatial`. -/
theorem discreteDiracSpatial_smul {n : ℕ} (h : ℝ) (c : ℂ)
    (Φ : latticeSubgroup n h → ClComplex n n) (x : latticeSubgroup n h) :
    discreteDiracSpatial h (fun y ↦ c • Φ y) x = c • discreteDiracSpatial h Φ x := by
  rw [discreteDiracSpatial_def, discreteDiracSpatial_def, smul_add, Finset.smul_sum,
    Finset.smul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
  · rw [← smul_sub, smul_comm (2 * h : ℂ)⁻¹ c, mul_smul_comm]
  · rw [smul_comm (2 : ℂ) c, ← smul_sub, ← smul_sub, smul_comm (2 * h : ℂ)⁻¹ c, mul_smul_comm]

@[simp] theorem discreteDiracSpatial_neg {n : ℕ} (h : ℝ)
    (Φ : latticeSubgroup n h → ClComplex n n) (x : latticeSubgroup n h) :
    discreteDiracSpatial h (fun y ↦ -Φ y) x = -discreteDiracSpatial h Φ x := by
  simpa using discreteDiracSpatial_smul h (-1 : ℂ) Φ x

/-- Subtraction compatibility of `discreteDiracSpatial`. -/
theorem discreteDiracSpatial_sub {n : ℕ} (h : ℝ)
    (Φ₁ Φ₂ : latticeSubgroup n h → ClComplex n n) (x : latticeSubgroup n h) :
    discreteDiracSpatial h (fun y ↦ Φ₁ y - Φ₂ y) x =
      discreteDiracSpatial h Φ₁ x - discreteDiracSpatial h Φ₂ x := by
  simp_rw [sub_eq_add_neg]
  rw [discreteDiracSpatial_add, discreteDiracSpatial_neg]

/-- Spatial discrete Dirac operator $D_h$ acting on
$\mathbb{C} \otimes \mathcal{C}\ell_{n+1,n+1}$-valued lattice functions. -/
noncomputable def discreteDirac {n : ℕ} (h : ℝ)
    (Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1))
    (x : latticeSubgroup n h) : ClComplex (n + 1) (n + 1) :=
  ∑ j : Fin n, embedSpatial n (eSpatialNeg n j) *
    ((2 * h : ℂ)⁻¹ • (Ψ (x + latticeStep n h j) - Ψ (x - latticeStep n h j))) +
  ∑ j : Fin n, embedSpatial n (eSpatialPos n j) *
    ((2 * h : ℂ)⁻¹ • ((2 : ℂ) • Ψ x - Ψ (x + latticeStep n h j) - Ψ (x - latticeStep n h j)))

/-- Unfolding equation for `discreteDirac`. -/
theorem discreteDirac_def {n : ℕ} (h : ℝ)
    (Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h) :
    discreteDirac h Ψ x =
      ∑ j : Fin n, embedSpatial n (eSpatialNeg n j) *
        ((2 * h : ℂ)⁻¹ • (Ψ (x + latticeStep n h j) - Ψ (x - latticeStep n h j))) +
      ∑ j : Fin n, embedSpatial n (eSpatialPos n j) *
        ((2 * h : ℂ)⁻¹ •
          ((2 : ℂ) • Ψ x - Ψ (x + latticeStep n h j) - Ψ (x - latticeStep n h j))) := by
  rfl

/-- Numbered-generator representation of `discreteDirac` in terms of $\mathbf{e}_{j+1}$ and
$\mathbf{e}_{n+1+j}$ (`j : Fin n`). -/
theorem discreteDirac_eq_sum_eGen {n : ℕ} (h : ℝ)
    (Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h) :
    discreteDirac h Ψ x =
      ∑ j : Fin n, eGen n ⟨(j : ℕ) + 1, by omega⟩ *
        ((2 * h : ℂ)⁻¹ • (Ψ (x + latticeStep n h j) - Ψ (x - latticeStep n h j))) +
      ∑ j : Fin n, eGen n ⟨n + 1 + (j : ℕ), by omega⟩ *
        ((2 * h : ℂ)⁻¹ •
          ((2 : ℂ) • Ψ x - Ψ (x + latticeStep n h j) - Ψ (x - latticeStep n h j))) := by
  simp [discreteDirac_def]

/-- Intertwining of `discreteDirac` and `discreteDiracSpatial` under `embedSpatial`. -/
@[simp] theorem discreteDirac_embedSpatial {n : ℕ} (h : ℝ)
    (Φ : latticeSubgroup n h → ClComplex n n) (x : latticeSubgroup n h) :
    discreteDirac h (fun y ↦ embedSpatial n (Φ y)) x =
      embedSpatial n (discreteDiracSpatial h Φ x) := by
  rw [discreteDirac_def, discreteDiracSpatial_def, map_add, map_sum, map_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
  · rw [map_mul, map_smul, map_sub]
  · rw [map_mul, map_smul, map_sub, map_sub, map_smul]

@[simp] theorem discreteDirac_zero {n : ℕ} (h : ℝ) (x : latticeSubgroup n h) :
    discreteDirac h (0 : latticeSubgroup n h → ClComplex (n + 1) (n + 1)) x = 0 := by
  simp [discreteDirac_def]

/-- Additivity of `discreteDirac`. -/
theorem discreteDirac_add {n : ℕ} (h : ℝ)
    (Ψ₁ Ψ₂ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h) :
    discreteDirac h (fun y ↦ Ψ₁ y + Ψ₂ y) x =
      discreteDirac h Ψ₁ x + discreteDirac h Ψ₂ x := by
  rw [discreteDirac_def, discreteDirac_def, discreteDirac_def]
  have h1 : ∀ j : Fin n,
      embedSpatial n (eSpatialNeg n j) * ((2 * h : ℂ)⁻¹ •
        ((Ψ₁ (x + latticeStep n h j) + Ψ₂ (x + latticeStep n h j)) -
          (Ψ₁ (x - latticeStep n h j) + Ψ₂ (x - latticeStep n h j)))) =
      embedSpatial n (eSpatialNeg n j) * ((2 * h : ℂ)⁻¹ •
        (Ψ₁ (x + latticeStep n h j) - Ψ₁ (x - latticeStep n h j))) +
      embedSpatial n (eSpatialNeg n j) * ((2 * h : ℂ)⁻¹ •
        (Ψ₂ (x + latticeStep n h j) - Ψ₂ (x - latticeStep n h j))) := fun j ↦ by
    rw [← mul_add, ← smul_add]; congr 2; abel
  have h2 : ∀ j : Fin n,
      embedSpatial n (eSpatialPos n j) * ((2 * h : ℂ)⁻¹ •
        ((2 : ℂ) • (Ψ₁ x + Ψ₂ x) -
          (Ψ₁ (x + latticeStep n h j) + Ψ₂ (x + latticeStep n h j)) -
          (Ψ₁ (x - latticeStep n h j) + Ψ₂ (x - latticeStep n h j)))) =
      embedSpatial n (eSpatialPos n j) * ((2 * h : ℂ)⁻¹ •
        ((2 : ℂ) • Ψ₁ x - Ψ₁ (x + latticeStep n h j) - Ψ₁ (x - latticeStep n h j))) +
      embedSpatial n (eSpatialPos n j) * ((2 * h : ℂ)⁻¹ •
        ((2 : ℂ) • Ψ₂ x - Ψ₂ (x + latticeStep n h j) - Ψ₂ (x - latticeStep n h j))) := fun j ↦ by
    rw [← mul_add, ← smul_add, smul_add]; congr 2; abel
  simp_rw [h1, h2, Finset.sum_add_distrib]
  abel

/-- Complex scalar homogeneity of `discreteDirac`. -/
theorem discreteDirac_smul {n : ℕ} (h : ℝ) (c : ℂ)
    (Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h) :
    discreteDirac h (fun y ↦ c • Ψ y) x = c • discreteDirac h Ψ x := by
  rw [discreteDirac_def, discreteDirac_def, smul_add, Finset.smul_sum, Finset.smul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
  · rw [← smul_sub, smul_comm (2 * h : ℂ)⁻¹ c, mul_smul_comm]
  · rw [smul_comm (2 : ℂ) c, ← smul_sub, ← smul_sub, smul_comm (2 * h : ℂ)⁻¹ c, mul_smul_comm]

@[simp] theorem discreteDirac_neg {n : ℕ} (h : ℝ)
    (Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h) :
    discreteDirac h (fun y ↦ -Ψ y) x = -discreteDirac h Ψ x := by
  simpa using discreteDirac_smul h (-1 : ℂ) Ψ x

/-- Subtraction compatibility of `discreteDirac`. -/
theorem discreteDirac_sub {n : ℕ} (h : ℝ)
    (Ψ₁ Ψ₂ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h) :
    discreteDirac h (fun y ↦ Ψ₁ y - Ψ₂ y) x =
      discreteDirac h Ψ₁ x - discreteDirac h Ψ₂ x := by
  simp_rw [sub_eq_add_neg]
  rw [discreteDirac_add, discreteDirac_neg]

/-- Discrete Laplacian $\Delta_h \Psi(x) = \sum_{j=1}^n h^{-2} (\Psi(x + h\mathbf{e}_j) +
\Psi(x - h\mathbf{e}_j) - 2\Psi(x))$ on a complex normed space $E$. -/
noncomputable def discreteLaplacian {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (Ψ : latticeSubgroup n h → E) (x : latticeSubgroup n h) : E :=
  ∑ j : Fin n, ((h ^ 2 : ℝ) : ℂ)⁻¹ •
    (Ψ (x + latticeStep n h j) + Ψ (x - latticeStep n h j) - (2 : ℂ) • Ψ x)

/-- Unfolding equation for `discreteLaplacian`. -/
theorem discreteLaplacian_def {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (Ψ : latticeSubgroup n h → E) (x : latticeSubgroup n h) :
    discreteLaplacian h Ψ x = ∑ j : Fin n, ((h ^ 2 : ℝ) : ℂ)⁻¹ •
      (Ψ (x + latticeStep n h j) + Ψ (x - latticeStep n h j) - (2 : ℂ) • Ψ x) := by
  rfl

@[simp] theorem discreteLaplacian_zero {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (x : latticeSubgroup n h) :
    discreteLaplacian h (0 : latticeSubgroup n h → E) x = 0 := by
  simp [discreteLaplacian_def]

/-- Commutation of any $\mathbb{C}$-linear map with `discreteLaplacian`. -/
theorem LinearMap.comp_discreteLaplacian {n : ℕ} {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →ₗ[ℂ] F) (h : ℝ)
    (Ψ : latticeSubgroup n h → E) (x : latticeSubgroup n h) :
    L (discreteLaplacian h Ψ x) = discreteLaplacian h (fun y ↦ L (Ψ y)) x := by
  rw [discreteLaplacian_def, discreteLaplacian_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_sub, map_add, map_smul]

/-- Additivity of `discreteLaplacian`. -/
theorem discreteLaplacian_add {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (Ψ₁ Ψ₂ : latticeSubgroup n h → E) (x : latticeSubgroup n h) :
    discreteLaplacian h (fun y ↦ Ψ₁ y + Ψ₂ y) x =
      discreteLaplacian h Ψ₁ x + discreteLaplacian h Ψ₂ x := by
  rw [discreteLaplacian_def, discreteLaplacian_def, discreteLaplacian_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← smul_add, smul_add]; congr 1; abel

/-- Complex scalar homogeneity of `discreteLaplacian`. -/
theorem discreteLaplacian_smul {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (c : ℂ) (Ψ : latticeSubgroup n h → E) (x : latticeSubgroup n h) :
    discreteLaplacian h (fun y ↦ c • Ψ y) x = c • discreteLaplacian h Ψ x := by
  rw [discreteLaplacian_def, discreteLaplacian_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_comm (2 : ℂ) c, ← smul_add, ← smul_sub, smul_comm ((h ^ 2 : ℝ) : ℂ)⁻¹ c]

@[simp] theorem discreteLaplacian_neg {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (Ψ : latticeSubgroup n h → E) (x : latticeSubgroup n h) :
    discreteLaplacian h (fun y ↦ -Ψ y) x = -discreteLaplacian h Ψ x := by
  simpa using discreteLaplacian_smul h (-1 : ℂ) Ψ x

/-- Subtraction compatibility of `discreteLaplacian`. -/
theorem discreteLaplacian_sub {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (Ψ₁ Ψ₂ : latticeSubgroup n h → E) (x : latticeSubgroup n h) :
    discreteLaplacian h (fun y ↦ Ψ₁ y - Ψ₂ y) x =
      discreteLaplacian h Ψ₁ x - discreteLaplacian h Ψ₂ x := by
  simp_rw [sub_eq_add_neg]
  rw [discreteLaplacian_add, discreteLaplacian_neg]

@[simp] theorem wittComp_discreteLaplacian {n : ℕ} (h : ℝ) (m : Fin 4)
    (Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h) :
    wittComp n m (discreteLaplacian h Ψ x) =
      discreteLaplacian h (fun y ↦ wittComp n m (Ψ y)) x :=
  LinearMap.comp_discreteLaplacian (wittComp n m) h Ψ x

@[simp] theorem embedSpatial_discreteLaplacian {n : ℕ} (h : ℝ)
    (Φ : latticeSubgroup n h → ClComplex n n) (x : latticeSubgroup n h) :
    embedSpatial n (discreteLaplacian h Φ x) =
      discreteLaplacian h (fun y ↦ embedSpatial n (Φ y)) x :=
  LinearMap.comp_discreteLaplacian (embedSpatial n).toLinearMap h Φ x

/-- Anticommutation $\mathfrak{f} D_h = -D_h \mathfrak{f}$ between `wittF` and `discreteDirac`. -/
theorem wittF_mul_discreteDirac {n : ℕ} (h : ℝ)
    (Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h) :
    wittF n * discreteDirac h Ψ x = -discreteDirac h (fun y ↦ wittF n * Ψ y) x := by
  rw [discreteDirac_def, discreteDirac_def, mul_add, neg_add, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
  · have hac := eq_neg_of_add_eq_zero_right (embedSpatial_eSpatialNeg_mul_wittF n j)
    rw [← mul_assoc, hac, neg_mul, mul_assoc, mul_smul_comm, mul_sub]
  · have hac := eq_neg_of_add_eq_zero_right (embedSpatial_eSpatialPos_mul_wittF n j)
    rw [← mul_assoc, hac, neg_mul, mul_assoc, mul_smul_comm (2 * h : ℂ)⁻¹, mul_sub, mul_sub,
      mul_smul_comm (2 : ℂ)]

/-- Anticommutation $\mathfrak{f}^\dagger D_h = -D_h \mathfrak{f}^\dagger$ between `wittFDag` and
`discreteDirac`. -/
theorem wittFDag_mul_discreteDirac {n : ℕ} (h : ℝ)
    (Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h) :
    wittFDag n * discreteDirac h Ψ x = -discreteDirac h (fun y ↦ wittFDag n * Ψ y) x := by
  rw [discreteDirac_def, discreteDirac_def, mul_add, neg_add, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
  · have hac := eq_neg_of_add_eq_zero_right (embedSpatial_eSpatialNeg_mul_wittFDag n j)
    rw [← mul_assoc, hac, neg_mul, mul_assoc, mul_smul_comm, mul_sub]
  · have hac := eq_neg_of_add_eq_zero_right (embedSpatial_eSpatialPos_mul_wittFDag n j)
    rw [← mul_assoc, hac, neg_mul, mul_assoc, mul_smul_comm (2 * h : ℂ)⁻¹, mul_sub, mul_sub,
      mul_smul_comm (2 : ℂ)]

/-- Commutation $\mathfrak{f}\mathfrak{f}^\dagger D_h = D_h \mathfrak{f}\mathfrak{f}^\dagger$. -/
theorem wittF_mul_wittFDag_mul_discreteDirac {n : ℕ} (h : ℝ)
    (Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h) :
    (wittF n * wittFDag n) * discreteDirac h Ψ x =
      discreteDirac h (fun y ↦ (wittF n * wittFDag n) * Ψ y) x := by
  rw [mul_assoc, wittFDag_mul_discreteDirac, mul_neg, wittF_mul_discreteDirac, neg_neg]
  exact congrArg (fun u ↦ discreteDirac h u x) (funext fun y ↦ (mul_assoc _ _ _).symm)

/-- Commutation $\mathfrak{f}^\dagger\mathfrak{f} D_h = D_h \mathfrak{f}^\dagger\mathfrak{f}$. -/
theorem wittFDag_mul_wittF_mul_discreteDirac {n : ℕ} (h : ℝ)
    (Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h) :
    (wittFDag n * wittF n) * discreteDirac h Ψ x =
      discreteDirac h (fun y ↦ (wittFDag n * wittF n) * Ψ y) x := by
  rw [mul_assoc, wittF_mul_discreteDirac, mul_neg, wittFDag_mul_discreteDirac, neg_neg]
  exact congrArg (fun u ↦ discreteDirac h u x) (funext fun y ↦ (mul_assoc _ _ _).symm)

/-- Action of `wittComp` on `discreteDirac`: components $0$ and $3$ intertwine with $+D_h$ while
odd Witt components $1$ and $2$ intertwine with $-D_h$. -/
theorem wittComp_discreteDirac {n : ℕ} (h : ℝ) (m : Fin 4)
    (Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h) :
    wittComp n m (discreteDirac h Ψ x) =
      if m = 0 ∨ m = 3 then discreteDiracSpatial h (fun y ↦ wittComp n m (Ψ y)) x
      else -discreteDiracSpatial h (fun y ↦ wittComp n m (Ψ y)) x := by
  have hΨ : Ψ = fun y ↦ embedSpatial n (wittComp n 0 (Ψ y)) +
      wittF n * embedSpatial n (wittComp n 1 (Ψ y)) +
      wittFDag n * embedSpatial n (wittComp n 2 (Ψ y)) +
      (wittF n * wittFDag n) * embedSpatial n (wittComp n 3 (Ψ y)) :=
    funext fun y ↦ wittAnsatz_eq n (Ψ y)
  conv_lhs => rw [hΨ]
  rw [discreteDirac_add, discreteDirac_add, discreteDirac_add, discreteDirac_embedSpatial,
    ← neg_neg (discreteDirac h (fun y ↦ wittF n * _) x), ← wittF_mul_discreteDirac,
    discreteDirac_embedSpatial,
    ← neg_neg (discreteDirac h (fun y ↦ wittFDag n * _) x), ← wittFDag_mul_discreteDirac,
    discreteDirac_embedSpatial,
    ← wittF_mul_wittFDag_mul_discreteDirac, discreteDirac_embedSpatial]
  simp only [map_add, map_neg, wittComp_embedSpatial, wittComp_wittF_mul_embedSpatial,
    wittComp_wittFDag_mul_embedSpatial, wittComp_wittF_mul_wittFDag_mul_embedSpatial]
  fin_cases m <;> simp

@[simp] theorem wittComp_zero_discreteDirac {n : ℕ} (h : ℝ)
    (Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h) :
    wittComp n 0 (discreteDirac h Ψ x) =
      discreteDiracSpatial h (fun y ↦ wittComp n 0 (Ψ y)) x := by
  simpa using wittComp_discreteDirac h 0 Ψ x

@[simp] theorem wittComp_one_discreteDirac {n : ℕ} (h : ℝ)
    (Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h) :
    wittComp n 1 (discreteDirac h Ψ x) =
      -discreteDiracSpatial h (fun y ↦ wittComp n 1 (Ψ y)) x := by
  simpa using wittComp_discreteDirac h 1 Ψ x

@[simp] theorem wittComp_two_discreteDirac {n : ℕ} (h : ℝ)
    (Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h) :
    wittComp n 2 (discreteDirac h Ψ x) =
      -discreteDiracSpatial h (fun y ↦ wittComp n 2 (Ψ y)) x := by
  simpa using wittComp_discreteDirac h 2 Ψ x

@[simp] theorem wittComp_three_discreteDirac {n : ℕ} (h : ℝ)
    (Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h) :
    wittComp n 3 (discreteDirac h Ψ x) =
      discreteDiracSpatial h (fun y ↦ wittComp n 3 (Ψ y)) x := by
  simpa using wittComp_discreteDirac h 3 Ψ x

private noncomputable def diffNeg {n : ℕ} (h : ℝ) (j : Fin n)
    (Φ : Lat n h → ClN n) (x : Lat n h) : ClN n :=
  (2 * h : ℂ)⁻¹ • (Φ (x + latticeStep n h j) - Φ (x - latticeStep n h j))

private noncomputable def diffPos {n : ℕ} (h : ℝ) (j : Fin n)
    (Φ : Lat n h → ClN n) (x : Lat n h) : ClN n :=
  (2 * h : ℂ)⁻¹ • ((2 : ℂ) • Φ x - Φ (x + latticeStep n h j) - Φ (x - latticeStep n h j))

private lemma diffNeg_add {n : ℕ} (h : ℝ) (j : Fin n) (Φ₁ Φ₂ : Lat n h → ClN n) (x : Lat n h) :
    diffNeg h j (fun y ↦ Φ₁ y + Φ₂ y) x = diffNeg h j Φ₁ x + diffNeg h j Φ₂ x := by
  simp only [diffNeg, ← smul_add]; congr 1; abel

private lemma diffPos_add {n : ℕ} (h : ℝ) (j : Fin n) (Φ₁ Φ₂ : Lat n h → ClN n) (x : Lat n h) :
    diffPos h j (fun y ↦ Φ₁ y + Φ₂ y) x = diffPos h j Φ₁ x + diffPos h j Φ₂ x := by
  dsimp only [diffPos]
  rw [← smul_add, smul_add]
  congr 1; abel

private lemma diffNeg_sum {n : ℕ} (h : ℝ) (j : Fin n) (F : Fin n → Lat n h → ClN n)
    (x : Lat n h) :
    diffNeg h j (fun y ↦ ∑ k : Fin n, F k y) x = ∑ k : Fin n, diffNeg h j (F k) x := by
  simp only [diffNeg, ← Finset.sum_sub_distrib, Finset.smul_sum]

private lemma diffPos_sum {n : ℕ} (h : ℝ) (j : Fin n) (F : Fin n → Lat n h → ClN n)
    (x : Lat n h) :
    diffPos h j (fun y ↦ ∑ k : Fin n, F k y) x = ∑ k : Fin n, diffPos h j (F k) x := by
  simp only [diffPos, Finset.smul_sum, ← Finset.sum_sub_distrib]

private lemma diffNeg_mul_left {n : ℕ} (h : ℝ) (j : Fin n) (a : ClN n)
    (Φ : Lat n h → ClN n) (x : Lat n h) :
    diffNeg h j (fun y ↦ a * Φ y) x = a * diffNeg h j Φ x := by
  simp only [diffNeg, mul_smul_comm, mul_sub]

private lemma diffPos_mul_left {n : ℕ} (h : ℝ) (j : Fin n) (a : ClN n)
    (Φ : Lat n h → ClN n) (x : Lat n h) :
    diffPos h j (fun y ↦ a * Φ y) x = a * diffPos h j Φ x := by
  simp only [diffPos, mul_smul_comm (2 * h : ℂ)⁻¹, mul_sub, mul_smul_comm (2 : ℂ)]

private lemma diffNeg_comm {n : ℕ} (h : ℝ) (j k : Fin n) (Φ : Lat n h → ClN n) (x : Lat n h) :
    diffNeg h j (diffNeg h k Φ) x = diffNeg h k (diffNeg h j Φ) x := by
  let u := latticeStep n h j; let v := latticeStep n h k
  dsimp only [diffNeg]
  rw [← smul_sub, ← smul_sub, smul_smul, smul_smul]
  congr 1
  rw [show x + u + v = x + v + u by abel, show x + u - v = x - v + u by abel,
    show x - u + v = x + v - u by abel, show x - u - v = x - v - u by abel]
  abel

private lemma diffPos_comm {n : ℕ} (h : ℝ) (j k : Fin n) (Φ : Lat n h → ClN n) (x : Lat n h) :
    diffPos h j (diffPos h k Φ) x = diffPos h k (diffPos h j Φ) x := by
  let u := latticeStep n h j; let v := latticeStep n h k
  dsimp only [diffPos]
  rw [smul_comm (2 : ℂ) (2 * h : ℂ)⁻¹, smul_comm (2 : ℂ) (2 * h : ℂ)⁻¹,
    ← smul_sub, ← smul_sub, ← smul_sub, ← smul_sub, smul_smul, smul_smul]
  congr 1
  simp only [two_smul]
  rw [show x + u + v = x + v + u by abel, show x + u - v = x - v + u by abel,
    show x - u + v = x + v - u by abel, show x - u - v = x - v - u by abel]
  abel

private lemma diffNeg_diffPos_comm {n : ℕ} (h : ℝ) (j k : Fin n)
    (Φ : Lat n h → ClN n) (x : Lat n h) :
    diffNeg h j (diffPos h k Φ) x = diffPos h k (diffNeg h j Φ) x := by
  let u := latticeStep n h j; let v := latticeStep n h k
  dsimp only [diffNeg, diffPos]
  rw [smul_comm (2 : ℂ) (2 * h : ℂ)⁻¹, ← smul_sub, ← smul_sub, ← smul_sub, smul_smul, smul_smul]
  congr 1
  simp only [two_smul]
  rw [show x + u + v = x + v + u by abel, show x + u - v = x - v + u by abel,
    show x - u + v = x + v - u by abel, show x - u - v = x - v - u by abel]
  abel

private lemma sum_anticomm_symm {n : ℕ} (v : Fin n → ClN n) (c : ℂ)
    (hv : ∀ j k, v j * v k + v k * v j = if j = k then ((2 : ℂ) * c) • (1 : ClN n) else 0)
    (F : Fin n → Fin n → ClN n) (hF : ∀ j k, F j k = F k j) :
    (∑ j : Fin n, ∑ k : Fin n, v j * (v k * F j k)) = ∑ j : Fin n, c • F j j := by
  have h2 : (2 : ℂ) • (∑ j : Fin n, ∑ k : Fin n, v j * (v k * F j k)) =
      (2 : ℂ) • ∑ j : Fin n, c • F j j := by
    rw [two_smul]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    have hcongr : ∀ k : Fin n, v j * (v k * F j k) + v k * (v j * F k j) =
        (v j * v k + v k * v j) * F j k := fun k ↦ by
      rw [hF k j, ← mul_assoc, ← mul_assoc, ← add_mul]
    simp_rw [hcongr, hv]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm]) (by simp)]
    simp only [↓reduceIte, smul_mul_assoc, one_mul, mul_smul]
  exact smul_right_injective (ClN n) two_ne_zero h2

/-- Algebraic factorization $(D_h)^2 \Phi = -\Delta_h \Phi$ on
$\mathbb{C} \otimes \mathcal{C}\ell_{n,n}$-valued lattice functions. -/
theorem discreteDiracSpatial_sq {n : ℕ} (h : ℝ)
    (Φ : latticeSubgroup n h → ClComplex n n) (x : latticeSubgroup n h) :
    discreteDiracSpatial h (discreteDiracSpatial h Φ) x = -discreteLaplacian h Φ x := by
  have hD (Ψ : Lat n h → ClN n) : discreteDiracSpatial h Ψ = fun y ↦
      ∑ j : Fin n, eSpatialNeg n j * diffNeg h j Ψ y +
        ∑ j : Fin n, eSpatialPos n j * diffPos h j Ψ y := rfl
  rw [hD (discreteDiracSpatial h Φ), hD Φ]
  dsimp only
  simp_rw [diffNeg_add, diffPos_add, diffNeg_sum, diffPos_sum,
    diffNeg_mul_left, diffPos_mul_left, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have hcross :
      (∑ j : Fin n, ∑ k : Fin n,
        eSpatialNeg n j * (eSpatialPos n k * diffNeg h j (diffPos h k Φ) x)) +
      (∑ j : Fin n, ∑ k : Fin n,
        eSpatialPos n j * (eSpatialNeg n k * diffPos h j (diffNeg h k Φ) x)) = 0 := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k j ↦ eSpatialPos n k * (eSpatialNeg n j * diffPos h k (diffNeg h j Φ) x)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← diffNeg_diffPos_comm, ← mul_assoc, ← mul_assoc, ← add_mul,
      eSpatialNeg_mul_eSpatialPos_add, zero_mul]
  have hneg_ac : ∀ j k : Fin n,
      eSpatialNeg n j * eSpatialNeg n k + eSpatialNeg n k * eSpatialNeg n j =
      if j = k then ((2 : ℂ) * (-1)) • (1 : ClN n) else 0 := fun j k ↦ by
    rw [eSpatialNeg_anticomm]; split_ifs <;> simp [Algebra.smul_def, map_neg, map_ofNat]
  have hpos_ac : ∀ j k : Fin n,
      eSpatialPos n j * eSpatialPos n k + eSpatialPos n k * eSpatialPos n j =
      if j = k then ((2 : ℂ) * 1) • (1 : ClN n) else 0 := fun j k ↦ by
    rw [eSpatialPos_anticomm]; split_ifs <;> simp [Algebra.smul_def, map_ofNat]
  have h1 := sum_anticomm_symm (eSpatialNeg n) (-1) hneg_ac
    (fun j k ↦ diffNeg h j (diffNeg h k Φ) x) (fun j k ↦ diffNeg_comm h j k Φ x)
  have h2 := sum_anticomm_symm (eSpatialPos n) 1 hpos_ac
    (fun j k ↦ diffPos h j (diffPos h k Φ) x) (fun j k ↦ diffPos_comm h j k Φ x)
  rw [show ∀ a b c d : ClN n, (a + b) + (c + d) = a + d + (b + c) by intros; abel,
    hcross, add_zero, h1, h2, ← Finset.sum_add_distrib, discreteLaplacian_def,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [neg_one_smul, one_smul]
  rw [neg_add_eq_sub]
  simp only [diffPos, diffNeg]
  rw [smul_comm (2 : ℂ) (2 * (h : ℂ))⁻¹]
  simp only [← smul_sub]
  rw [smul_smul]
  simp only [add_sub_cancel_right, sub_add_cancel]
  set u := latticeStep n h j
  have hinner :
      ((2 : ℂ) • ((2 : ℂ) • Φ x - Φ (x + u) - Φ (x - u)) -
        ((2 : ℂ) • Φ (x + u) - Φ (x + u + u) - Φ x) -
        ((2 : ℂ) • Φ (x - u) - Φ x - Φ (x - u - u))) -
      (Φ (x + u + u) - Φ x - (Φ x - Φ (x - u - u))) =
      -((4 : ℂ) • (Φ (x + u) + Φ (x - u) - (2 : ℂ) • Φ x)) := by
    have h4 : (4 : ℂ) = 1 + 1 + 1 + 1 := by norm_num
    have h2' : (2 : ℂ) = 1 + 1 := by norm_num
    simp only [h4, h2', add_smul, one_smul]
    abel
  have hscalar : (2 * (h : ℂ))⁻¹ * (2 * (h : ℂ))⁻¹ * 4 = ((h ^ 2 : ℝ) : ℂ)⁻¹ := by
    calc (2 * (h : ℂ))⁻¹ * (2 * (h : ℂ))⁻¹ * 4
        = ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * 4) * ((h : ℂ)⁻¹ ^ 2) := by rw [mul_inv]; ring
      _ = ((h ^ 2 : ℝ) : ℂ)⁻¹ := by
        rw [show (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * 4 = 1 by norm_num, one_mul, inv_pow, Complex.ofReal_pow]
  rw [hinner, smul_neg, smul_smul, hscalar]

/-- Algebraic factorization $(D_h)^2 \Psi = -\Delta_h \Psi$ on
$\mathbb{C} \otimes \mathcal{C}\ell_{n+1,n+1}$-valued lattice functions. -/
theorem discreteDirac_sq {n : ℕ} (h : ℝ)
    (Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h) :
    discreteDirac h (discreteDirac h Ψ) x = -discreteLaplacian h Ψ x := by
  rw [eq_iff_forall_wittComp_eq]; intro m
  rw [map_neg, wittComp_discreteLaplacian]
  fin_cases m <;> dsimp <;> simp [discreteDiracSpatial_sq]

/-! ### 3. Discrete Schwartz Mapping and Fourier Multiplier Intertwining -/

private lemma one_add_norm_sq_le_shift {n : ℕ} {h : ℝ} (a x : Lat n h) :
    1 + ‖(x : Rn n)‖ ^ 2 ≤ (2 + 2 * ‖(a : Rn n)‖ ^ 2) * (1 + ‖((x + a : Lat n h) : Rn n)‖ ^ 2) := by
  let y : Rn n := ((x + a : Lat n h) : Rn n)
  have hx : (x : Rn n) = y - (a : Rn n) := by simp [y]
  have htri : ‖(x : Rn n)‖ ≤ ‖y‖ + ‖(a : Rn n)‖ := hx ▸ norm_sub_le y (a : Rn n)
  have hsq : ‖(x : Rn n)‖ ^ 2 ≤ (‖y‖ + ‖(a : Rn n)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖y‖ - ‖(a : Rn n)‖), sq_nonneg ‖y‖, sq_nonneg ‖(a : Rn n)‖]

/-- Translation invariance of `IsRapidDecayLattice` on $h\mathbb{Z}^n$. -/
theorem IsRapidDecayLattice.shift {n : ℕ} {h : ℝ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : latticeSubgroup n h → E} (hΦ : IsRapidDecayLattice Φ) (a : latticeSubgroup n h) :
    IsRapidDecayLattice (fun x ↦ Φ (x + a)) := by
  rw [isRapidDecayLattice_iff_nat] at hΦ ⊢
  intro k
  obtain ⟨C, hC0, hC⟩ := hΦ k
  let K : ℝ := 2 + 2 * ‖(a : Rn n)‖ ^ 2
  refine ⟨K ^ k * C, by positivity, fun x ↦ ?_⟩
  calc (1 + ‖(x : Rn n)‖ ^ 2) ^ k * ‖Φ (x + a)‖
      ≤ (K * (1 + ‖((x + a : Lat n h) : Rn n)‖ ^ 2)) ^ k * ‖Φ (x + a)‖ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (one_add_norm_sq_le_shift a x) k) (norm_nonneg _)
    _ = K ^ k * ((1 + ‖((x + a : Lat n h) : Rn n)‖ ^ 2) ^ k * ‖Φ (x + a)‖) := by rw [mul_pow]; ring
    _ ≤ K ^ k * C := mul_le_mul_of_nonneg_left (hC (x + a)) (by positivity)

/-- Backward-translation invariance of `IsRapidDecayLattice` on $h\mathbb{Z}^n$. -/
theorem IsRapidDecayLattice.sub_shift {n : ℕ} {h : ℝ} {E : Type*} [SeminormedAddCommGroup E]
    {Φ : latticeSubgroup n h → E} (hΦ : IsRapidDecayLattice Φ) (a : latticeSubgroup n h) :
    IsRapidDecayLattice (fun x ↦ Φ (x - a)) := by
  simpa [sub_eq_add_neg] using hΦ.shift (-a)

private lemma isRapidDecay_of_schwartz {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (Ψ : SchwartzLattice n h E) {f : Lat n h → E} (hf : ∀ x, Ψ x = f x) :
    IsRapidDecayLattice f :=
  isRapidDecayLattice_iff_nat.mpr fun k ↦ by
    obtain ⟨C, hC⟩ := schwartzLattice_range_bddAbove k Ψ
    refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
    rw [← hf x]
    exact (hC ⟨x, rfl⟩).trans (le_max_left _ _)

private def schwartzShiftLin {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (a : Lat n h) : SchwartzLattice n h E →ₗ[ℂ] SchwartzLattice n h E where
  toFun Φ := ⟨fun x ↦ Φ (x + a), Φ.2.shift a⟩
  map_add' _ _ := DFunLike.ext _ _ fun _ ↦ rfl
  map_smul' _ _ := DFunLike.ext _ _ fun _ ↦ rfl

private noncomputable def schwartzShift {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (a : Lat n h) : SchwartzLattice n h E →L[ℂ] SchwartzLattice n h E :=
  ContinuousLinearMap.mk (schwartzShiftLin a)
    ((schwartzLattice_withSeminorms n h E).continuous_of_isBounded
      (schwartzLattice_withSeminorms n h E) (schwartzShiftLin a) fun k ↦ by
      let K : ℝ := 2 + 2 * ‖(a : Rn n)‖ ^ 2
      let C : ℝ≥0 := ⟨K ^ k, by positivity⟩
      refine ⟨{k}, C, fun Φ ↦ ?_⟩
      simp only [Seminorm.comp_apply, Finset.sup_singleton, smul_apply, NNReal.smul_def,
        smul_eq_mul, schwartzLatticeSeminorm_apply]
      change _ ≤ K ^ k * _
      refine ciSup_le fun x ↦ ?_
      change (1 + ‖(x : Rn n)‖ ^ 2) ^ k * ‖Φ (x + a)‖ ≤ _
      calc (1 + ‖(x : Rn n)‖ ^ 2) ^ k * ‖Φ (x + a)‖
          ≤ (K * (1 + ‖((x + a : Lat n h) : Rn n)‖ ^ 2)) ^ k * ‖Φ (x + a)‖ :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (one_add_norm_sq_le_shift a x) k) (norm_nonneg _)
        _ = K ^ k * ((1 + ‖((x + a : Lat n h) : Rn n)‖ ^ 2) ^ k * ‖Φ (x + a)‖) := by
            rw [mul_pow]; ring
        _ ≤ K ^ k * ⨆ y : Lat n h, (1 + ‖(y : Rn n)‖ ^ 2) ^ k * ‖Φ y‖ :=
            mul_le_mul_of_nonneg_left (le_ciSup (schwartzLattice_range_bddAbove k Φ) (x + a))
              (by positivity))

@[simp] private lemma schwartzShift_apply {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (a : Lat n h) (Φ : SchwartzLattice n h E) (x : Lat n h) :
    schwartzShift a Φ x = Φ (x + a) := rfl

private noncomputable def compSchwartzCLM {n : ℕ} {h : ℝ} {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F) :
    SchwartzLattice n h E →L[ℂ] SchwartzLattice n h F :=
  ContinuousLinearMap.mk (ContinuousLinearMap.compSchwartzLattice L)
    ((schwartzLattice_withSeminorms n h E).continuous_of_isBounded
      (schwartzLattice_withSeminorms n h F) (ContinuousLinearMap.compSchwartzLattice L) fun k ↦ by
      let C : ℝ≥0 := ⟨‖L‖, norm_nonneg L⟩
      refine ⟨{k}, C, fun Φ ↦ ?_⟩
      simp only [Seminorm.comp_apply, Finset.sup_singleton, smul_apply, NNReal.smul_def,
        smul_eq_mul, schwartzLatticeSeminorm_apply]
      change _ ≤ ‖L‖ * _
      refine ciSup_le fun x ↦ ?_
      rw [ContinuousLinearMap.compSchwartzLattice_apply]
      calc (1 + ‖(x : Rn n)‖ ^ 2) ^ k * ‖L (Φ x)‖
          ≤ (1 + ‖(x : Rn n)‖ ^ 2) ^ k * (‖L‖ * ‖Φ x‖) :=
            mul_le_mul_of_nonneg_left (L.le_opNorm (Φ x)) (by positivity)
        _ = ‖L‖ * ((1 + ‖(x : Rn n)‖ ^ 2) ^ k * ‖Φ x‖) := by ring
        _ ≤ ‖L‖ * ⨆ y : Lat n h, (1 + ‖(y : Rn n)‖ ^ 2) ^ k * ‖Φ y‖ :=
            mul_le_mul_of_nonneg_left (le_ciSup (schwartzLattice_range_bddAbove k Φ) x)
              (norm_nonneg L))

@[simp] private lemma compSchwartzCLM_apply {n : ℕ} {h : ℝ} {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F)
    (Φ : SchwartzLattice n h E) (x : Lat n h) :
    compSchwartzCLM L Φ x = L (Φ x) :=
  ContinuousLinearMap.compSchwartzLattice_apply L Φ x

private def schwartzEvalLin {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : Lat n h) : SchwartzLattice n h E →ₗ[ℂ] E where
  toFun Φ := Φ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma schwartzEvalLin_apply {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (x : Lat n h) (Φ : SchwartzLattice n h E) :
    schwartzEvalLin x Φ = Φ x := rfl

/-- Continuous $\mathbb{C}$-linear action of `discreteDiracSpatial` on
$\mathcal{S}(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$. -/
noncomputable def schwartzDiscreteDiracSpatial (n : ℕ) (h : ℝ) :
    SchwartzLattice n h (ClComplex n n) →L[ℂ] SchwartzLattice n h (ClComplex n n) :=
  ∑ j : Fin n, (compSchwartzCLM (clMulLeftCLM (eSpatialNeg n j))).comp
    ((2 * h : ℂ)⁻¹ • (schwartzShift (latticeStep n h j) - schwartzShift (-latticeStep n h j))) +
  ∑ j : Fin n, (compSchwartzCLM (clMulLeftCLM (eSpatialPos n j))).comp
    ((2 * h : ℂ)⁻¹ • ((2 : ℂ) • ContinuousLinearMap.id ℂ _ -
      schwartzShift (latticeStep n h j) - schwartzShift (-latticeStep n h j)))

@[simp, grind =] theorem schwartzDiscreteDiracSpatial_apply {n : ℕ} (h : ℝ)
    (Φ : SchwartzLattice n h (ClComplex n n)) (x : latticeSubgroup n h) :
    schwartzDiscreteDiracSpatial n h Φ x = discreteDiracSpatial h Φ x := by
  rw [← schwartzEvalLin_apply x, schwartzDiscreteDiracSpatial, add_apply, map_add, sum_apply,
    sum_apply, map_sum, map_sum, discreteDiracSpatial_def]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
  · rw [schwartzEvalLin_apply, ContinuousLinearMap.comp_apply, compSchwartzCLM_apply,
      clMulLeftCLM_apply, smul_apply, SchwartzLattice.coe_smul, Pi.smul_apply, sub_apply,
      SchwartzLattice.coe_sub, Pi.sub_apply, schwartzShift_apply, schwartzShift_apply,
      ← sub_eq_add_neg]
  · rw [schwartzEvalLin_apply, ContinuousLinearMap.comp_apply, compSchwartzCLM_apply,
      clMulLeftCLM_apply, smul_apply, SchwartzLattice.coe_smul, Pi.smul_apply, sub_apply,
      SchwartzLattice.coe_sub, Pi.sub_apply, sub_apply, SchwartzLattice.coe_sub, Pi.sub_apply,
      smul_apply, SchwartzLattice.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      schwartzShift_apply, schwartzShift_apply, ← sub_eq_add_neg]

/-- Preservation of `IsRapidDecayLattice` under `discreteDiracSpatial`. -/
theorem IsRapidDecayLattice.discreteDiracSpatial {n : ℕ} {h : ℝ}
    {Φ : latticeSubgroup n h → ClComplex n n} (hΦ : IsRapidDecayLattice Φ) :
    IsRapidDecayLattice (Papers.arxiv_2105_00355.discreteDiracSpatial h Φ) :=
  isRapidDecay_of_schwartz (schwartzDiscreteDiracSpatial n h ⟨Φ, hΦ⟩) fun x ↦
    schwartzDiscreteDiracSpatial_apply h ⟨Φ, hΦ⟩ x

/-- Continuous $\mathbb{C}$-linear action of `discreteDirac` on
$\mathcal{S}(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n+1,n+1})$. -/
noncomputable def schwartzDiscreteDirac (n : ℕ) (h : ℝ) :
    SchwartzLattice n h (ClComplex (n + 1) (n + 1)) →L[ℂ]
      SchwartzLattice n h (ClComplex (n + 1) (n + 1)) :=
  ∑ j : Fin n, (compSchwartzCLM (clMulLeftCLM (embedSpatial n (eSpatialNeg n j)))).comp
    ((2 * h : ℂ)⁻¹ • (schwartzShift (latticeStep n h j) - schwartzShift (-latticeStep n h j))) +
  ∑ j : Fin n, (compSchwartzCLM (clMulLeftCLM (embedSpatial n (eSpatialPos n j)))).comp
    ((2 * h : ℂ)⁻¹ • ((2 : ℂ) • ContinuousLinearMap.id ℂ _ -
      schwartzShift (latticeStep n h j) - schwartzShift (-latticeStep n h j)))

@[simp, grind =] theorem schwartzDiscreteDirac_apply {n : ℕ} (h : ℝ)
    (Ψ : SchwartzLattice n h (ClComplex (n + 1) (n + 1))) (x : latticeSubgroup n h) :
    schwartzDiscreteDirac n h Ψ x = discreteDirac h Ψ x := by
  rw [← schwartzEvalLin_apply x, schwartzDiscreteDirac, add_apply, map_add, sum_apply,
    sum_apply, map_sum, map_sum, discreteDirac_def]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
  · rw [schwartzEvalLin_apply, ContinuousLinearMap.comp_apply, compSchwartzCLM_apply,
      clMulLeftCLM_apply, smul_apply, SchwartzLattice.coe_smul, Pi.smul_apply, sub_apply,
      SchwartzLattice.coe_sub, Pi.sub_apply, schwartzShift_apply, schwartzShift_apply,
      ← sub_eq_add_neg]
  · rw [schwartzEvalLin_apply, ContinuousLinearMap.comp_apply, compSchwartzCLM_apply,
      clMulLeftCLM_apply, smul_apply, SchwartzLattice.coe_smul, Pi.smul_apply, sub_apply,
      SchwartzLattice.coe_sub, Pi.sub_apply, sub_apply, SchwartzLattice.coe_sub, Pi.sub_apply,
      smul_apply, SchwartzLattice.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      schwartzShift_apply, schwartzShift_apply, ← sub_eq_add_neg]

/-- Preservation of `IsRapidDecayLattice` under `discreteDirac`. -/
theorem IsRapidDecayLattice.discreteDirac {n : ℕ} {h : ℝ}
    {Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)} (hΨ : IsRapidDecayLattice Ψ) :
    IsRapidDecayLattice (Papers.arxiv_2105_00355.discreteDirac h Ψ) :=
  isRapidDecay_of_schwartz (schwartzDiscreteDirac n h ⟨Ψ, hΨ⟩) fun x ↦
    schwartzDiscreteDirac_apply h ⟨Ψ, hΨ⟩ x

/-- Continuous $\mathbb{C}$-linear action of `discreteLaplacian` on
$\mathcal{S}(h\mathbb{Z}^n; E)$. -/
noncomputable def schwartzDiscreteLaplacian (n : ℕ) (h : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] : SchwartzLattice n h E →L[ℂ] SchwartzLattice n h E :=
  ∑ j : Fin n, ((h ^ 2 : ℝ) : ℂ)⁻¹ •
    (schwartzShift (latticeStep n h j) + schwartzShift (-latticeStep n h j) -
      (2 : ℂ) • ContinuousLinearMap.id ℂ _)

@[simp, grind =] theorem schwartzDiscreteLaplacian_apply {n : ℕ} (h : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (Φ : SchwartzLattice n h E)
    (x : latticeSubgroup n h) :
    schwartzDiscreteLaplacian n h Φ x = discreteLaplacian h Φ x := by
  rw [← schwartzEvalLin_apply x, schwartzDiscreteLaplacian, sum_apply, map_sum,
    discreteLaplacian_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [schwartzEvalLin_apply, smul_apply, SchwartzLattice.coe_smul, Pi.smul_apply, sub_apply,
    SchwartzLattice.coe_sub, Pi.sub_apply, add_apply, SchwartzLattice.coe_add, Pi.add_apply,
    smul_apply, SchwartzLattice.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
    schwartzShift_apply, schwartzShift_apply, ← sub_eq_add_neg]

/-- Preservation of `IsRapidDecayLattice` under `discreteLaplacian`. -/
theorem IsRapidDecayLattice.discreteLaplacian {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {Φ : latticeSubgroup n h → E} (hΦ : IsRapidDecayLattice Φ) :
    IsRapidDecayLattice (Papers.arxiv_2105_00355.discreteLaplacian h Φ) :=
  isRapidDecay_of_schwartz (schwartzDiscreteLaplacian n h (⟨Φ, hΦ⟩ : SchwartzLattice n h E))
    fun x ↦ schwartzDiscreteLaplacian_apply h ⟨Φ, hΦ⟩ x

private lemma summable_fourierTerm {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {Φ : Lat n h → E} (hΦ : Summable (fun x ↦ ‖Φ x‖))
    (ξ : Rn n) :
    Summable (fun x : Lat n h ↦
      Complex.exp (Complex.I * (@inner ℝ _ _ (x : Rn n) ξ : ℂ)) • Φ x) := by
  refine Summable.of_norm (hΦ.congr fun x ↦ ?_)
  rw [norm_smul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma summable_norm_shift {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E]
    {Φ : Lat n h → E} (hΦ : Summable (fun x ↦ ‖Φ x‖)) (a : Lat n h) :
    Summable (fun x : Lat n h ↦ ‖Φ (x + a)‖) :=
  (Equiv.addRight a).summable_iff.mpr hΦ

private lemma discreteFourierPeriodic_add {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {Φ₁ Φ₂ : Lat n h → E}
    (h₁ : Summable (fun x ↦ ‖Φ₁ x‖)) (h₂ : Summable (fun x ↦ ‖Φ₂ x‖)) (ξ : Rn n) :
    discreteFourierPeriodic h (fun x ↦ Φ₁ x + Φ₂ x) ξ =
      discreteFourierPeriodic h Φ₁ ξ + discreteFourierPeriodic h Φ₂ ξ := by
  rw [discreteFourierPeriodic_def, discreteFourierPeriodic_def, discreteFourierPeriodic_def,
    ← smul_add, ← (summable_fourierTerm h₁ ξ).tsum_add (summable_fourierTerm h₂ ξ)]
  congr 1; exact tsum_congr fun x ↦ smul_add _ _ _

private lemma discreteFourierPeriodic_sum {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {ι : Type*} (s : Finset ι) {F : ι → Lat n h → E}
    (hF : ∀ i ∈ s, Summable (fun x ↦ ‖F i x‖)) (ξ : Rn n) :
    discreteFourierPeriodic h (fun x ↦ ∑ i ∈ s, F i x) ξ =
      ∑ i ∈ s, discreteFourierPeriodic h (F i) ξ := by
  classical
  induction s using Finset.induction with
  | empty => simp [discreteFourierPeriodic_def]
  | insert i₀ s hi₀ ih =>
    simp_rw [Finset.sum_insert hi₀]
    have hs_sum : Summable (fun x ↦ ‖∑ i ∈ s, F i x‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ norm_sum_le s _)
        (summable_sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    rw [discreteFourierPeriodic_add (hF i₀ (Finset.mem_insert_self i₀ s)) hs_sum,
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))]

private lemma discreteFourierPeriodic_smul {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (c : ℂ) (Φ : Lat n h → E) (ξ : Rn n) :
    discreteFourierPeriodic h (fun x ↦ c • Φ x) ξ = c • discreteFourierPeriodic h Φ ξ := by
  have hc := tsum_const_smul'' (L := SummationFilter.unconditional _)
    (f := fun x : Lat n h ↦
      Complex.exp (Complex.I * (@inner ℝ _ _ (x : Rn n) ξ : ℂ)) • Φ x) c
  rw [discreteFourierPeriodic_def, discreteFourierPeriodic_def,
    smul_comm c ((h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ), ← hc]
  congr 1; exact tsum_congr fun x ↦ smul_comm _ c (Φ x)

private lemma discreteFourierPeriodic_sub {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {Φ₁ Φ₂ : Lat n h → E}
    (h₁ : Summable (fun x ↦ ‖Φ₁ x‖)) (h₂ : Summable (fun x ↦ ‖Φ₂ x‖)) (ξ : Rn n) :
    discreteFourierPeriodic h (fun x ↦ Φ₁ x - Φ₂ x) ξ =
      discreteFourierPeriodic h Φ₁ ξ - discreteFourierPeriodic h Φ₂ ξ := by
  have h₂' : Summable (fun x ↦ ‖-Φ₂ x‖) := by simpa using h₂
  simp_rw [sub_eq_add_neg]
  rw [discreteFourierPeriodic_add h₁ h₂',
    show (fun x ↦ -Φ₂ x) = fun x ↦ (-1 : ℂ) • Φ₂ x by ext; simp,
    discreteFourierPeriodic_smul, neg_one_smul]

private lemma comp_discreteFourierPeriodic {n : ℕ} {h : ℝ} {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F)
    {Φ : Lat n h → E} (hΦ : Summable (fun x ↦ ‖Φ x‖)) (ξ : Rn n) :
    L (discreteFourierPeriodic h Φ ξ) = discreteFourierPeriodic h (fun x ↦ L (Φ x)) ξ := by
  rw [discreteFourierPeriodic_def, discreteFourierPeriodic_def, L.map_smul,
    L.map_tsum (summable_fourierTerm hΦ ξ)]
  congr 1; exact tsum_congr fun x ↦ L.map_smul _ _

private lemma discreteFourierPeriodic_shift {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (Φ : Lat n h → E) (a : Lat n h) (ξ : Rn n) :
    discreteFourierPeriodic h (fun x ↦ Φ (x + a)) ξ =
      Complex.exp (-Complex.I * (@inner ℝ _ _ (a : Rn n) ξ : ℂ)) •
        discreteFourierPeriodic h Φ ξ := by
  let z : ℂ := Complex.exp (-Complex.I * (@inner ℝ _ _ (a : Rn n) ξ : ℂ))
  have hz := tsum_const_smul'' (L := SummationFilter.unconditional _)
    (f := fun x : Lat n h ↦
      Complex.exp (Complex.I * (@inner ℝ _ _ (x : Rn n) ξ : ℂ)) • Φ x) z
  rw [discreteFourierPeriodic_def, discreteFourierPeriodic_def,
    smul_comm z ((h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ), ← hz]
  congr 1
  rw [← (Equiv.subRight a).tsum_eq]
  refine tsum_congr fun y ↦ ?_
  change Complex.exp (Complex.I * (@inner ℝ _ _ ((y - a : Lat n h) : Rn n) ξ : ℂ)) •
    Φ (y - a + a) = z • _
  rw [sub_add_cancel, AddSubgroup.coe_sub, inner_sub_left, Complex.ofReal_sub, mul_sub,
    sub_eq_add_neg, add_comm, ← neg_mul, Complex.exp_add, smul_smul]

private lemma inner_latticeStep {n : ℕ} (h : ℝ) (j : Fin n) (ξ : Rn n) :
    @inner ℝ _ _ (latticeStep n h j : Rn n) ξ = h * ξ.ofLp j := by
  rw [PiLp.inner_apply, Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]
  simp [mul_comm]

private lemma summable_diffNeg {n : ℕ} {h : ℝ} {Φ : Lat n h → ClN n}
    (hΦ : Summable (fun x ↦ ‖Φ x‖)) (j : Fin n) :
    Summable (fun x ↦ ‖diffNeg h j Φ x‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
    (((summable_norm_shift hΦ (latticeStep n h j)).add
      (summable_norm_shift hΦ (-latticeStep n h j))).mul_left ‖(2 * h : ℂ)⁻¹‖)
  rw [diffNeg, norm_smul, sub_eq_add_neg (x : Lat n h)]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)

private lemma summable_diffPos {n : ℕ} {h : ℝ} {Φ : Lat n h → ClN n}
    (hΦ : Summable (fun x ↦ ‖Φ x‖)) (j : Fin n) :
    Summable (fun x ↦ ‖diffPos h j Φ x‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
    ((((hΦ.mul_left 2).add (summable_norm_shift hΦ (latticeStep n h j))).add
      (summable_norm_shift hΦ (-latticeStep n h j))).mul_left ‖(2 * h : ℂ)⁻¹‖)
  rw [diffPos, norm_smul, sub_eq_add_neg (x : Lat n h)]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  refine add_le_add ((norm_sub_le _ _).trans ?_) le_rfl
  rw [norm_smul, Complex.norm_ofNat]

/-- $\ell_1$ summability preservation under `discreteDiracSpatial`. -/
theorem summable_discreteDiracSpatial {n : ℕ} {h : ℝ} {Φ : latticeSubgroup n h → ClComplex n n}
    (hΦ : Summable (fun x : latticeSubgroup n h ↦ ‖Φ x‖)) :
    Summable (fun x : latticeSubgroup n h ↦ ‖discreteDiracSpatial h Φ x‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun x ↦ (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)))
    ((summable_sum fun j _ ↦ ?_).add (summable_sum fun j _ ↦ ?_))
  · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_mul_le _ _)
      ((summable_diffNeg hΦ j).mul_left _)
  · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_mul_le _ _)
      ((summable_diffPos hΦ j).mul_left _)

/-- $\ell_1$ summability preservation under `discreteDirac`. -/
theorem summable_discreteDirac {n : ℕ} {h : ℝ}
    {Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)}
    (hΨ : Summable (fun x : latticeSubgroup n h ↦ ‖Ψ x‖)) :
    Summable (fun x : latticeSubgroup n h ↦ ‖discreteDirac h Ψ x‖) := by
  have hm (m : Fin 4) : Summable (fun x ↦ ‖wittComp n m (Ψ x)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ norm_wittComp_le n m (Ψ x))
      (hΨ.mul_left 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun x ↦ norm_le_sum_norm_wittComp n (discreteDirac h Ψ x))
    (summable_sum fun m _ ↦ (summable_discreteDiracSpatial (hm m)).congr fun x ↦ ?_)
  rw [wittComp_discreteDirac]; split_ifs <;> simp

/-- $\ell_1$ summability preservation under `discreteLaplacian`. -/
theorem summable_discreteLaplacian {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {Φ : latticeSubgroup n h → E}
    (hΦ : Summable (fun x : latticeSubgroup n h ↦ ‖Φ x‖)) :
    Summable (fun x : latticeSubgroup n h ↦ ‖discreteLaplacian h Φ x‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun x ↦ by rw [discreteLaplacian_def]; exact norm_sum_le _ _)
    (summable_sum fun j _ ↦ ?_)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
    ((((summable_norm_shift hΦ (latticeStep n h j)).add
      (summable_norm_shift hΦ (-latticeStep n h j))).add (hΦ.mul_left 2)).mul_left
      ‖((h ^ 2 : ℝ) : ℂ)⁻¹‖)
  rw [norm_smul, sub_eq_add_neg (x : Lat n h)]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  refine add_le_add (norm_add_le _ _) ?_
  rw [norm_smul, Complex.norm_ofNat]

/-- Periodic discrete Fourier multiplier identity for `discreteDiracSpatial`. -/
theorem discreteFourierPeriodic_discreteDiracSpatial {n : ℕ} (h : ℝ)
    {Φ : latticeSubgroup n h → ClComplex n n}
    (hΦ : Summable (fun x : latticeSubgroup n h ↦ ‖Φ x‖)) (ξ : EuclideanSpace ℝ (Fin n)) :
    discreteFourierPeriodic h (discreteDiracSpatial h Φ) ξ =
      diracSymbolSpatial h ξ * discreteFourierPeriodic h Φ ξ := by
  have hsum1 (j : Fin n) : Summable (fun x ↦ ‖eSpatialNeg n j * diffNeg h j Φ x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_mul_le _ _)
      ((summable_diffNeg hΦ j).mul_left _)
  have hsum2 (j : Fin n) : Summable (fun x ↦ ‖eSpatialPos n j * diffPos h j Φ x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_mul_le _ _)
      ((summable_diffPos hΦ j).mul_left _)
  have hs1 : Summable (fun x ↦ ‖∑ j : Fin n, eSpatialNeg n j * diffNeg h j Φ x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sum_le _ _)
      (summable_sum fun j _ ↦ hsum1 j)
  have hs2 : Summable (fun x ↦ ‖∑ j : Fin n, eSpatialPos n j * diffPos h j Φ x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sum_le _ _)
      (summable_sum fun j _ ↦ hsum2 j)
  change discreteFourierPeriodic h
      (fun x ↦ (∑ j : Fin n, eSpatialNeg n j * diffNeg h j Φ x) +
        ∑ j : Fin n, eSpatialPos n j * diffPos h j Φ x) ξ = _
  rw [discreteFourierPeriodic_add hs1 hs2,
    discreteFourierPeriodic_sum Finset.univ (fun j _ ↦ hsum1 j),
    discreteFourierPeriodic_sum Finset.univ (fun j _ ↦ hsum2 j),
    diracSymbolSpatial_def, add_mul, Finset.sum_mul, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
  · rw [show (fun x ↦ eSpatialNeg n j * diffNeg h j Φ x) =
        fun x ↦ clMulLeftCLM (eSpatialNeg n j) (diffNeg h j Φ x) from
        funext fun x ↦ (clMulLeftCLM_apply _ _).symm,
      ← comp_discreteFourierPeriodic (clMulLeftCLM (eSpatialNeg n j)) (summable_diffNeg hΦ j) ξ,
      clMulLeftCLM_apply]
    rw [show diffNeg h j Φ = fun x ↦ (2 * h : ℂ)⁻¹ •
        (Φ (x + latticeStep n h j) - Φ (x + -latticeStep n h j)) from
      funext fun x ↦ by simp [diffNeg, sub_eq_add_neg]]
    rw [discreteFourierPeriodic_smul,
      discreteFourierPeriodic_sub (summable_norm_shift hΦ _) (summable_norm_shift hΦ _),
      discreteFourierPeriodic_shift, discreteFourierPeriodic_shift, AddSubgroup.coe_neg,
      inner_neg_left, inner_latticeStep, Complex.ofReal_neg,
      show -Complex.I * -((h * ξ.ofLp j : ℝ) : ℂ) = Complex.I * ((h * ξ.ofLp j : ℝ) : ℂ) by ring,
      ← sub_smul, smul_smul, smul_mul_assoc, mul_smul_comm]
    congr 1
    have hsin : Complex.exp (-Complex.I * ((h * ξ.ofLp j : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((h * ξ.ofLp j : ℝ) : ℂ)) =
        -2 * Complex.I * (Real.sin (h * ξ.ofLp j) : ℂ) := by
      have h1 := Complex.exp_mul_I ((h * ξ.ofLp j : ℝ) : ℂ)
      have h2 := Complex.exp_mul_I (-((h * ξ.ofLp j : ℝ) : ℂ))
      rw [Complex.cos_neg, Complex.sin_neg] at h2
      rw [show -Complex.I * ((h * ξ.ofLp j : ℝ) : ℂ) = -((h * ξ.ofLp j : ℝ) : ℂ) * Complex.I by
          ring,
        show Complex.I * ((h * ξ.ofLp j : ℝ) : ℂ) = ((h * ξ.ofLp j : ℝ) : ℂ) * Complex.I by ring,
        h1, h2, ← Complex.ofReal_sin]
      ring
    rw [hsin, mul_inv, div_eq_mul_inv]
    ring
  · rw [show (fun x ↦ eSpatialPos n j * diffPos h j Φ x) =
        fun x ↦ clMulLeftCLM (eSpatialPos n j) (diffPos h j Φ x) from
        funext fun x ↦ (clMulLeftCLM_apply _ _).symm,
      ← comp_discreteFourierPeriodic (clMulLeftCLM (eSpatialPos n j)) (summable_diffPos hΦ j) ξ,
      clMulLeftCLM_apply]
    have hs_sub1 : Summable (fun x ↦ ‖(2 : ℂ) • Φ x - Φ (x + latticeStep n h j)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
        ((hΦ.mul_left 2).add (summable_norm_shift hΦ (latticeStep n h j)))
      refine (norm_sub_le _ _).trans ?_; rw [norm_smul, Complex.norm_ofNat]
    have hs_2 : Summable (fun x ↦ ‖(2 : ℂ) • Φ x‖) := by
      simpa [norm_smul] using hΦ.mul_left 2
    rw [show diffPos h j Φ = fun x ↦ (2 * h : ℂ)⁻¹ •
        ((2 : ℂ) • Φ x - Φ (x + latticeStep n h j) - Φ (x - latticeStep n h j)) from rfl]
    rw [discreteFourierPeriodic_smul,
      discreteFourierPeriodic_sub hs_sub1
        (by simpa [sub_eq_add_neg] using summable_norm_shift hΦ (-latticeStep n h j)),
      discreteFourierPeriodic_sub hs_2 (summable_norm_shift hΦ (latticeStep n h j)),
      discreteFourierPeriodic_smul, discreteFourierPeriodic_shift,
      show (fun x ↦ Φ (x - latticeStep n h j)) = fun x ↦ Φ (x + -latticeStep n h j) by
        ext; rw [sub_eq_add_neg],
      discreteFourierPeriodic_shift, AddSubgroup.coe_neg, inner_neg_left, inner_latticeStep,
      Complex.ofReal_neg,
      show -Complex.I * -((h * ξ.ofLp j : ℝ) : ℂ) = Complex.I * ((h * ξ.ofLp j : ℝ) : ℂ) by ring,
      ← sub_smul, ← sub_smul, smul_smul, smul_mul_assoc, mul_smul_comm]
    congr 1
    have hcos : (2 : ℂ) - Complex.exp (-Complex.I * ((h * ξ.ofLp j : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((h * ξ.ofLp j : ℝ) : ℂ)) =
        2 * (1 - (Real.cos (h * ξ.ofLp j) : ℂ)) := by
      have h1 := Complex.exp_mul_I ((h * ξ.ofLp j : ℝ) : ℂ)
      have h2 := Complex.exp_mul_I (-((h * ξ.ofLp j : ℝ) : ℂ))
      rw [Complex.cos_neg, Complex.sin_neg] at h2
      rw [show -Complex.I * ((h * ξ.ofLp j : ℝ) : ℂ) = -((h * ξ.ofLp j : ℝ) : ℂ) * Complex.I by
          ring,
        show Complex.I * ((h * ξ.ofLp j : ℝ) : ℂ) = ((h * ξ.ofLp j : ℝ) : ℂ) * Complex.I by ring,
        h1, h2, ← Complex.ofReal_cos]
      ring
    rw [hcos, mul_inv, div_eq_mul_inv]
    ring

/-- Discrete Fourier multiplier identity $\mathcal{F}_h(D_h \Phi)(\xi) = \mathbf{z}_h(\xi)
\mathcal{F}_h\Phi(\xi)$ on $\mathbb{C} \otimes \mathcal{C}\ell_{n,n}$. -/
theorem discreteFourier_discreteDiracSpatial {n : ℕ} (h : ℝ)
    {Φ : latticeSubgroup n h → ClComplex n n}
    (hΦ : Summable (fun x : latticeSubgroup n h ↦ ‖Φ x‖)) (ξ : EuclideanSpace ℝ (Fin n)) :
    discreteFourier h (discreteDiracSpatial h Φ) ξ =
      diracSymbolSpatial h ξ * discreteFourier h Φ ξ := by
  by_cases hξ : ξ ∈ brillouinZone n h
  · simp [hξ, discreteFourierPeriodic_discreteDiracSpatial h hΦ ξ]
  · simp [hξ]

/-- Periodic discrete Fourier multiplier identity for `discreteDirac` on
$\mathbb{C} \otimes \mathcal{C}\ell_{n+1,n+1}$. -/
theorem discreteFourierPeriodic_discreteDirac {n : ℕ} (h : ℝ)
    {Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)}
    (hΨ : Summable (fun x : latticeSubgroup n h ↦ ‖Ψ x‖)) (ξ : EuclideanSpace ℝ (Fin n)) :
    discreteFourierPeriodic h (discreteDirac h Ψ) ξ =
      diracSymbol h ξ * discreteFourierPeriodic h Ψ ξ := by
  have hm (m : Fin 4) : Summable (fun x ↦ ‖wittComp n m (Ψ x)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ norm_wittComp_le n m (Ψ x))
      (hΨ.mul_left 2)
  have hsum_dirac : Summable (fun x ↦ ‖discreteDirac h Ψ x‖) := summable_discreteDirac hΨ
  rw [eq_iff_forall_wittComp_eq]; intro m
  change wittCompCLM n m (discreteFourierPeriodic h (discreteDirac h Ψ) ξ) = _
  rw [comp_discreteFourierPeriodic (wittCompCLM n m) hsum_dirac ξ]
  have hRHS : diracSymbol h ξ * discreteFourierPeriodic h Ψ ξ =
      embedSpatial n (diracSymbolSpatial h ξ *
        discreteFourierPeriodic h (fun x ↦ wittComp n 0 (Ψ x)) ξ) +
      wittF n * embedSpatial n (-diracSymbolSpatial h ξ *
        discreteFourierPeriodic h (fun x ↦ wittComp n 1 (Ψ x)) ξ) +
      wittFDag n * embedSpatial n (-diracSymbolSpatial h ξ *
        discreteFourierPeriodic h (fun x ↦ wittComp n 2 (Ψ x)) ξ) +
      (wittF n * wittFDag n) * embedSpatial n (diracSymbolSpatial h ξ *
        discreteFourierPeriodic h (fun x ↦ wittComp n 3 (Ψ x)) ξ) := by
    have hc (k : Fin 4) : wittComp n k (discreteFourierPeriodic h Ψ ξ) =
        discreteFourierPeriodic h (fun x ↦ wittComp n k (Ψ x)) ξ :=
      comp_discreteFourierPeriodic (wittCompCLM n k) hΨ ξ
    have hFΨ : discreteFourierPeriodic h Ψ ξ =
        embedSpatial n (discreteFourierPeriodic h (fun x ↦ wittComp n 0 (Ψ x)) ξ) +
        wittF n * embedSpatial n (discreteFourierPeriodic h (fun x ↦ wittComp n 1 (Ψ x)) ξ) +
        wittFDag n * embedSpatial n (discreteFourierPeriodic h (fun x ↦ wittComp n 2 (Ψ x)) ξ) +
        (wittF n * wittFDag n) *
          embedSpatial n (discreteFourierPeriodic h (fun x ↦ wittComp n 3 (Ψ x)) ξ) := by
      conv_lhs => rw [wittAnsatz_eq n (discreteFourierPeriodic h Ψ ξ)]
      rw [hc 0, hc 1, hc 2, hc 3]
    have hz_wittF : diracSymbol h ξ * wittF n = -(wittF n * diracSymbol h ξ) := by
      rw [diracSymbol_def, diracSymbolSpatial_def, map_add, map_sum, map_sum, add_mul, mul_add,
        neg_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
      · rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_neg,
          eq_neg_of_add_eq_zero_left (embedSpatial_eSpatialNeg_mul_wittF n j)]
      · rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_neg,
          eq_neg_of_add_eq_zero_left (embedSpatial_eSpatialPos_mul_wittF n j)]
    have hz_wittFDag : diracSymbol h ξ * wittFDag n = -(wittFDag n * diracSymbol h ξ) := by
      rw [diracSymbol_def, diracSymbolSpatial_def, map_add, map_sum, map_sum, add_mul, mul_add,
        neg_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
      · rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_neg,
          eq_neg_of_add_eq_zero_left (embedSpatial_eSpatialNeg_mul_wittFDag n j)]
      · rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_neg,
          eq_neg_of_add_eq_zero_left (embedSpatial_eSpatialPos_mul_wittFDag n j)]
    have hz_proj : diracSymbol h ξ * (wittF n * wittFDag n) =
        (wittF n * wittFDag n) * diracSymbol h ξ := by
      rw [← mul_assoc, hz_wittF, neg_mul, mul_assoc, hz_wittFDag, mul_neg, neg_neg, mul_assoc]
    rw [hFΨ, mul_add, mul_add, mul_add,
      ← mul_assoc (diracSymbol h ξ) (wittF n), hz_wittF, neg_mul, mul_assoc,
      ← mul_assoc (diracSymbol h ξ) (wittFDag n), hz_wittFDag, neg_mul, mul_assoc,
      ← mul_assoc (diracSymbol h ξ) (wittF n * wittFDag n), hz_proj, mul_assoc]
    simp only [diracSymbol_def, ← map_mul, map_neg, mul_neg, neg_mul]
  rw [hRHS]
  have hneg_smul (Φ : Lat n h → ClN n) :
      discreteFourierPeriodic h (fun x ↦ -Φ x) ξ = -discreteFourierPeriodic h Φ ξ := by
    simpa using discreteFourierPeriodic_smul (-1 : ℂ) Φ ξ
  fin_cases m <;> dsimp
  · simp only [wittCompCLM_apply, wittComp_zero_discreteDirac, map_add, wittComp_embedSpatial,
      wittComp_wittF_mul_embedSpatial, wittComp_wittFDag_mul_embedSpatial,
      wittComp_wittF_mul_wittFDag_mul_embedSpatial, ↓reduceIte, Fin.reduceEq, add_zero,
      discreteFourierPeriodic_discreteDiracSpatial h (hm 0) ξ]
  · simp only [wittCompCLM_apply, wittComp_one_discreteDirac, hneg_smul, map_add,
      wittComp_embedSpatial, wittComp_wittF_mul_embedSpatial, wittComp_wittFDag_mul_embedSpatial,
      wittComp_wittF_mul_wittFDag_mul_embedSpatial, ↓reduceIte, Fin.reduceEq, add_zero, zero_add,
      neg_mul, discreteFourierPeriodic_discreteDiracSpatial h (hm 1) ξ]
  · simp only [wittCompCLM_apply, wittComp_two_discreteDirac, hneg_smul, map_add,
      wittComp_embedSpatial, wittComp_wittF_mul_embedSpatial, wittComp_wittFDag_mul_embedSpatial,
      wittComp_wittF_mul_wittFDag_mul_embedSpatial, ↓reduceIte, Fin.reduceEq, add_zero, zero_add,
      neg_mul, discreteFourierPeriodic_discreteDiracSpatial h (hm 2) ξ]
  · simp only [wittCompCLM_apply, wittComp_three_discreteDirac, map_add, wittComp_embedSpatial,
      wittComp_wittF_mul_embedSpatial, wittComp_wittFDag_mul_embedSpatial,
      wittComp_wittF_mul_wittFDag_mul_embedSpatial, ↓reduceIte, Fin.reduceEq, zero_add,
      discreteFourierPeriodic_discreteDiracSpatial h (hm 3) ξ]

/-- Discrete Fourier multiplier identity $\mathcal{F}_h(D_h \Psi)(\xi) = \mathbf{z}_h(\xi)
\mathcal{F}_h\Psi(\xi)$ on $\mathbb{C} \otimes \mathcal{C}\ell_{n+1,n+1}$. -/
theorem discreteFourier_discreteDirac {n : ℕ} (h : ℝ)
    {Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)}
    (hΨ : Summable (fun x : latticeSubgroup n h ↦ ‖Ψ x‖)) (ξ : EuclideanSpace ℝ (Fin n)) :
    discreteFourier h (discreteDirac h Ψ) ξ = diracSymbol h ξ * discreteFourier h Ψ ξ := by
  by_cases hξ : ξ ∈ brillouinZone n h
  · simp [hξ, discreteFourierPeriodic_discreteDirac h hΨ ξ]
  · simp [hξ]

/-- Periodic discrete Fourier multiplier identity for `-discreteLaplacian`. -/
theorem discreteFourierPeriodic_neg_discreteLaplacian {n : ℕ} (h : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {Φ : latticeSubgroup n h → E}
    (hΦ : Summable (fun x : latticeSubgroup n h ↦ ‖Φ x‖)) (ξ : EuclideanSpace ℝ (Fin n)) :
    discreteFourierPeriodic h (fun x ↦ -discreteLaplacian h Φ x) ξ =
      ((laplacianSymbol h ξ : ℝ) : ℂ) • discreteFourierPeriodic h Φ ξ := by
  have hsum_j (j : Fin n) : Summable (fun x ↦ ‖((h ^ 2 : ℝ) : ℂ)⁻¹ •
      (Φ (x + latticeStep n h j) + Φ (x - latticeStep n h j) - (2 : ℂ) • Φ x)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
      ((((summable_norm_shift hΦ (latticeStep n h j)).add
        (summable_norm_shift hΦ (-latticeStep n h j))).add (hΦ.mul_left 2)).mul_left
        ‖((h ^ 2 : ℝ) : ℂ)⁻¹‖)
    rw [norm_smul, sub_eq_add_neg (x : Lat n h)]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    refine add_le_add (norm_add_le _ _) ?_
    rw [norm_smul, Complex.norm_ofNat]
  rw [show (fun x ↦ -discreteLaplacian h Φ x) =
      fun x ↦ (-1 : ℂ) • ∑ j : Fin n, ((h ^ 2 : ℝ) : ℂ)⁻¹ •
        (Φ (x + latticeStep n h j) + Φ (x - latticeStep n h j) - (2 : ℂ) • Φ x) by
      ext x; rw [discreteLaplacian_def, neg_one_smul],
    discreteFourierPeriodic_smul, discreteFourierPeriodic_sum Finset.univ (fun j _ ↦ hsum_j j),
    laplacianSymbol_eq_sum_one_sub_cos, Complex.ofReal_sum, Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hs_add : Summable (fun x ↦ ‖Φ (x + latticeStep n h j) + Φ (x - latticeStep n h j)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_add_le _ _)
      ((summable_norm_shift hΦ (latticeStep n h j)).add
        (by simpa [sub_eq_add_neg] using summable_norm_shift hΦ (-latticeStep n h j)))
  rw [discreteFourierPeriodic_smul,
    discreteFourierPeriodic_sub hs_add (by simpa [norm_smul] using hΦ.mul_left 2),
    discreteFourierPeriodic_add (summable_norm_shift hΦ (latticeStep n h j))
      (by simpa [sub_eq_add_neg] using summable_norm_shift hΦ (-latticeStep n h j)),
    discreteFourierPeriodic_smul, discreteFourierPeriodic_shift,
    show (fun x ↦ Φ (x - latticeStep n h j)) = fun x ↦ Φ (x + -latticeStep n h j) by
      ext; rw [sub_eq_add_neg],
    discreteFourierPeriodic_shift, AddSubgroup.coe_neg, inner_neg_left, inner_latticeStep,
    Complex.ofReal_neg,
    show -Complex.I * -((h * ξ.ofLp j : ℝ) : ℂ) = Complex.I * ((h * ξ.ofLp j : ℝ) : ℂ) by ring,
    ← add_smul, ← sub_smul, smul_smul, smul_smul]
  congr 1
  have hcos : Complex.exp (-Complex.I * ((h * ξ.ofLp j : ℝ) : ℂ)) +
      Complex.exp (Complex.I * ((h * ξ.ofLp j : ℝ) : ℂ)) - 2 =
      -2 * (1 - (Real.cos (h * ξ.ofLp j) : ℂ)) := by
    have h1 := Complex.exp_mul_I ((h * ξ.ofLp j : ℝ) : ℂ)
    have h2 := Complex.exp_mul_I (-((h * ξ.ofLp j : ℝ) : ℂ))
    rw [Complex.cos_neg, Complex.sin_neg] at h2
    rw [show -Complex.I * ((h * ξ.ofLp j : ℝ) : ℂ) = -((h * ξ.ofLp j : ℝ) : ℂ) * Complex.I by
        ring,
      show Complex.I * ((h * ξ.ofLp j : ℝ) : ℂ) = ((h * ξ.ofLp j : ℝ) : ℂ) * Complex.I by ring,
      h1, h2, ← Complex.ofReal_cos]
    ring
  rw [hcos, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow, Complex.ofReal_ofNat, div_eq_mul_inv]
  ring

/-- Discrete Fourier multiplier identity $\mathcal{F}_h(-\Delta_h \Phi)(\xi) = d_h(\xi)^2
\mathcal{F}_h\Phi(\xi)$. -/
theorem discreteFourier_neg_discreteLaplacian {n : ℕ} (h : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {Φ : latticeSubgroup n h → E}
    (hΦ : Summable (fun x : latticeSubgroup n h ↦ ‖Φ x‖)) (ξ : EuclideanSpace ℝ (Fin n)) :
    discreteFourier h (fun x ↦ -discreteLaplacian h Φ x) ξ =
      ((laplacianSymbol h ξ : ℝ) : ℂ) • discreteFourier h Φ ξ := by
  by_cases hξ : ξ ∈ brillouinZone n h
  · simp [hξ, discreteFourierPeriodic_neg_discreteLaplacian h hΦ ξ]
  · simp [hξ]

end Papers.arxiv_2105_00355
