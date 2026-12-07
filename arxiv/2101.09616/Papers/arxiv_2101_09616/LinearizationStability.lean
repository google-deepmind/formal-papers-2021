module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajay B. Harish, Vijay Nandurdikar, Shubham
   Deshpande, Stephanie Andress, "Mathematics of stable tensegrity structures",
   arXiv:2101.09616, https://arxiv.org/abs/2101.09616, DOI: https://doi.org/10.46298/jtcam.7337.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09616.MechanicsEquilibrium
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.Geometry.Convex.Cone.Alternative

/-!
# Linearization Stability Criterion and Minimal String Bounds for $n$-Rod Tensegrities

This module formalizes the linearization stability criterion, Gordan--Stiemke characterization,
$5(n - 1)$ string-count bounds, one-dimensional self-stress uniqueness, Gauss-elimination
expansion and negative multiplier test, Euclidean stress normalization, and a non-degenerate
three-dimensional 3-rod, 10-string intended-domain witness from `arXiv:2101.09616v4` in Lean with
standard axioms.

## Main declarations

* **Linearization stability criterion**:
  - `Papers.arxiv_2101_09616.finrank_configSpace`,
    `Papers.arxiv_2101_09616.constraintCovectorFamily`,
    `Papers.arxiv_2101_09616.HasFullConstraintRank`,
    `Papers.arxiv_2101_09616.memberSelfStressMap`,
    `Papers.arxiv_2101_09616.HasPositiveStringSelfStress`,
    `Papers.arxiv_2101_09616.IsLinearizationStable`: conditions (a) and (b) of the linearization
    stability criterion.
  - `Papers.arxiv_2101_09616.edgeCovector_string_eq_zero_of_hasPositiveStringSelfStress`,
    `Papers.arxiv_2101_09616.eq_zero_of_isLinearizationStable_of_gauge`,
    `Papers.arxiv_2101_09616.mem_trivialFlexSubmodule_of_hasFullConstraintRank`,
    `Papers.arxiv_2101_09616.mem_trivialFlexSubmodule_of_isLinearizationStable`,
    `Papers.arxiv_2101_09616.forall_mem_trivialFlexSubmodule_iff_isLinearizationStable`:
    soundness of linearization stability and full equivalence via Stiemke's theorem of the
    alternative on non-collinear configurations.
* **String-count bounds, 1D self-stress, and normalization**:
  - `Papers.arxiv_2101_09616.six_add_rods_add_strings_ge_six_mul_of_hasFullConstraintRank`,
    `Papers.arxiv_2101_09616.not_hasPositiveStringSelfStress_of_card_eq_six_mul`,
    `Papers.arxiv_2101_09616.exists_nontrivial_admissible_displacement_of_card_eq_six_mul`,
    `Papers.arxiv_2101_09616.six_add_rods_add_strings_ge_succ_of_isLinearizationStable`,
    `Papers.arxiv_2101_09616.five_mul_pred_le_strings_of_isLinearizationStable`: the rank lower
    bound $\sigma \ge 5n - 6$, strict instability at the basis threshold $6 + n + \sigma = 6n$,
    and the minimum string count $\sigma \ge 5(n - 1)$.
  - `Papers.arxiv_2101_09616.finrank_ker_memberSelfStressMap_eq_one`,
    `Papers.arxiv_2101_09616.selfStress_unique_up_to_scalar`,
    `Papers.arxiv_2101_09616.exists_string_gaussElimination_of_hasFullConstraintRank`,
    `Papers.arxiv_2101_09616.hasPositiveStringSelfStress_iff_gaussMultipliers_neg`,
    `Papers.arxiv_2101_09616.stressNormScalar`,
    `Papers.arxiv_2101_09616.normalizedRodForce`,
    `Papers.arxiv_2101_09616.normalizedStringForce`,
    `Papers.arxiv_2101_09616.stressNormScalar_pos_and_unit_norm`,
    `Papers.arxiv_2101_09616.isInStaticEquilibrium_normalizedForces`: one-dimensionality of
    self-stress at $\sigma = 5(n - 1)$, existence and uniqueness of the Gauss-elimination
    expansion, the negative Gauss-elimination multiplier criterion, and static equilibrium of
    Euclidean-normalized member forces.
* **Intended-domain 3D benchmark and rod-sign discrepancy witness**:
  - `Papers.arxiv_2101_09616.threeRodTenStringConfig`,
    `Papers.arxiv_2101_09616.threeRodTenStringPairs`,
    `Papers.arxiv_2101_09616.threeRodTenStringPairs_distinctRod`,
    `Papers.arxiv_2101_09616.not_collinear_threeRodTenStringConfig`,
    `Papers.arxiv_2101_09616.isLinearizationStable_threeRodTenString`,
    `Papers.arxiv_2101_09616.threeRodTenString_rod_selfStress_neg`: verified non-collinear
    three-rod, ten-string ($\sigma = 5(3 - 1) = 10$) tensegrity in $\mathbb{R}^3$ satisfying full
    constraint rank, strictly positive string self-stress, and strictly negative rod covector
    coefficients $\rho_r < 0$ corresponding to strictly positive compressive rod forces $c_r > 0$.

## Source correspondence

* Subsection 4.2 (`Section4a/section4a.tex`, L56--103, compiled Eqs. (30)--(37)):
  `finrank_configSpace`, `constraintCovectorFamily`, `HasFullConstraintRank`,
  `memberSelfStressMap`, `HasPositiveStringSelfStress`, `IsLinearizationStable`,
  `mem_trivialFlexSubmodule_of_isLinearizationStable`,
  `forall_mem_trivialFlexSubmodule_iff_isLinearizationStable`,
  `six_add_rods_add_strings_ge_six_mul_of_hasFullConstraintRank`,
  `not_hasPositiveStringSelfStress_of_card_eq_six_mul`,
  `exists_nontrivial_admissible_displacement_of_card_eq_six_mul`,
  `six_add_rods_add_strings_ge_succ_of_isLinearizationStable`,
  `five_mul_pred_le_strings_of_isLinearizationStable`, `finrank_ker_memberSelfStressMap_eq_one`,
  `selfStress_unique_up_to_scalar`, `exists_string_gaussElimination_of_hasFullConstraintRank`,
  `hasPositiveStringSelfStress_iff_gaussMultipliers_neg`, `stressNormScalar`,
  `normalizedRodForce`, `normalizedStringForce`, `stressNormScalar_pos_and_unit_norm`,
  `isInStaticEquilibrium_normalizedForces`.
* Section 6.3 intended-domain witness (`Section6/section6.tex`): `threeRodTenStringConfig`,
  `threeRodTenStringPairs`, `isLinearizationStable_threeRodTenString`,
  `threeRodTenString_rod_selfStress_neg`.

## Formalization Notes

* **Sign convention for rod self-stress scalars (`Section4a/section4a.tex` L63, L91, L100,
  `arXiv:2101.09616v4`)**: In `Section4a/section4a.tex` L91 and L100 (Eqs. (35) and (37) of
  `arXiv:2101.09616v4`), the rod self-stress coefficient $\rho_r$ in
  $\sum_r \rho_r [C_{2r,2r+1}] + \sum_{\{i,j\}} a_{i,j} [C_{i,j}] = 0$ is written as
  $+c_r / \|\mathbf{v}_{2r,2r+1}\|$ with $c_r = +\gamma \rho_r \|\mathbf{v}_{2r,2r+1}\|$, whereas
  covector-to-vertex balance requires $\rho_r = -c_r / \|\mathbf{v}_{2r,2r+1}\|$ and
  $c_r = -\gamma \rho_r \|\mathbf{v}_{2r,2r+1}\|$ (positive under rod compression $\rho_r < 0$),
  as formalized in `normalizedRodForce` and `isInStaticEquilibrium_normalizedForces`. Theorem
  `threeRodTenString_rod_selfStress_neg` verifies on the 3-rod, 10-string tensegrity that every
  self-stress with $a_k > 0$ has $\rho_0, \rho_1, \rho_2 < 0$ while the static-equilibrium
  compressive rod forces $c_r = (-\rho_r)\|\mathbf{v}_{2r,2r+1}\|$ are strictly positive.
* **Index and factor typos (`Section4a/section4a.tex` L63, L86, `arXiv:2101.09616v4`)**: L63
  (Eq. (30)) writes $\rho_n [C_{2n-2,2n-1}]$ for $\rho_{n-1} [C_{2n-2,2n-1}]$, and L86 (Eq. (34))
  appends an extraneous factor $\delta\mathbf{p}$ on the right-hand side of a covector identity.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2101_09616

/-! ### Linearization stability criterion, Stiemke equivalence, and $5(n - 1)$ string bounds -/

/-- Ambient configuration-space dimension $\dim_{\mathbb{R}}(\mathrm{Fin}(2n) \to \mathbb{R}^3) =
6n$. -/
theorem finrank_configSpace (n : ℕ) :
    Module.finrank ℝ (Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) = 6 * n := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, finrank_euclideanSpace_fin]
  ring

/-- Combined family of $6 + n + \sigma$ linear constraint covectors: $3$ net translations, $3$ net
rotations, $n$ rod edge covectors, and $\sigma$ string edge covectors. -/
noncomputable def constraintCovectorFamily {n σ : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (S : Fin σ → Fin (2 * n) × Fin (2 * n)) :
    (Fin 3 ⊕ Fin 3) ⊕ (Fin n ⊕ Fin σ) →
      Module.Dual ℝ (Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :=
  Sum.elim (Sum.elim (netTransCovector n) (netRotCovector p))
    (Sum.elim (fun r ↦ edgeCovector p (rodEnd0 r) (rodEnd1 r))
      (fun k ↦ edgeCovector p (S k).1 (S k).2))

/-- Definitional unfolding of `constraintCovectorFamily`. -/
theorem constraintCovectorFamily_def {n σ : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (S : Fin σ → Fin (2 * n) × Fin (2 * n)) :
    constraintCovectorFamily p S =
      Sum.elim (Sum.elim (netTransCovector n) (netRotCovector p))
        (Sum.elim (fun r ↦ edgeCovector p (rodEnd0 r) (rodEnd1 r))
          (fun k ↦ edgeCovector p (S k).1 (S k).2)) := rfl

/-- Evaluation of `constraintCovectorFamily` on a rigid-body translation gauge index. -/
@[simp, grind =]
theorem constraintCovectorFamily_apply_trans {n σ : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (S : Fin σ → Fin (2 * n) × Fin (2 * n))
    (a : Fin 3) :
    constraintCovectorFamily p S (Sum.inl (Sum.inl a)) = netTransCovector n a := rfl

/-- Evaluation of `constraintCovectorFamily` on a rigid-body rotation gauge index. -/
@[simp, grind =]
theorem constraintCovectorFamily_apply_rot {n σ : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (S : Fin σ → Fin (2 * n) × Fin (2 * n))
    (a : Fin 3) :
    constraintCovectorFamily p S (Sum.inl (Sum.inr a)) = netRotCovector p a := rfl

/-- Evaluation of `constraintCovectorFamily` on a rod index. -/
@[simp, grind =]
theorem constraintCovectorFamily_apply_rod {n σ : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (S : Fin σ → Fin (2 * n) × Fin (2 * n))
    (r : Fin n) :
    constraintCovectorFamily p S (Sum.inr (Sum.inl r)) =
      edgeCovector p (rodEnd0 r) (rodEnd1 r) := rfl

/-- Evaluation of `constraintCovectorFamily` on a string index. -/
@[simp, grind =]
theorem constraintCovectorFamily_apply_string {n σ : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (S : Fin σ → Fin (2 * n) × Fin (2 * n))
    (k : Fin σ) :
    constraintCovectorFamily p S (Sum.inr (Sum.inr k)) =
      edgeCovector p (S k).1 (S k).2 := rfl

/-- Condition (a) of the linearization stability criterion: the $6 + n + \sigma$ rigid-body and
member covectors span the full $6n$-dimensional dual space $\mathcal{L}_n$. -/
def HasFullConstraintRank {n σ : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (S : Fin σ → Fin (2 * n) × Fin (2 * n)) : Prop :=
  Submodule.span ℝ (Set.range (constraintCovectorFamily p S)) = ⊤

/-- Definitional unfolding of `HasFullConstraintRank`. -/
theorem hasFullConstraintRank_def {n σ : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (S : Fin σ → Fin (2 * n) × Fin (2 * n)) :
    HasFullConstraintRank p S =
      (Submodule.span ℝ (Set.range (constraintCovectorFamily p S)) = ⊤) := rfl

/-- Equivalence characterization of `HasFullConstraintRank`. -/
@[simp, grind =]
theorem hasFullConstraintRank_iff {n σ : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} {S : Fin σ → Fin (2 * n) × Fin (2 * n)} :
    HasFullConstraintRank p S ↔
      Submodule.span ℝ (Set.range (constraintCovectorFamily p S)) = ⊤ := Iff.rfl

/-- Full constraint rank holds iff the common kernel of all rigid-body gauge, rod, and string
covectors is `{0}`. -/
theorem hasFullConstraintRank_iff_forall_eq_zero {n σ : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} {S : Fin σ → Fin (2 * n) × Fin (2 * n)} :
    HasFullConstraintRank p S ↔
      ∀ δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3),
        IsGaugeOrthogonal p δp →
        (∀ r : Fin n, edgeCovector p (rodEnd0 r) (rodEnd1 r) δp = 0) →
        (∀ k : Fin σ, edgeCovector p (S k).1 (S k).2 δp = 0) →
        δp = 0 := by
  let Φ : Submodule ℝ (Module.Dual ℝ (Fin (2 * n) → EuclideanSpace ℝ (Fin 3))) :=
    Submodule.span ℝ (Set.range (constraintCovectorFamily p S))
  have hco : Φ.dualCoannihilator = ⊥ ↔ Φ = ⊤ := by
    constructor
    · intro h
      have := congrArg Submodule.dualAnnihilator h
      rw [Subspace.dualCoannihilator_dualAnnihilator_eq, Submodule.dualAnnihilator_bot] at this
      exact this
    · intro h
      rw [h, Submodule.dualCoannihilator_top]
  have hmem : ∀ δp, δp ∈ Φ.dualCoannihilator ↔
      IsGaugeOrthogonal p δp ∧
        (∀ r : Fin n, edgeCovector p (rodEnd0 r) (rodEnd1 r) δp = 0) ∧
        (∀ k : Fin σ, edgeCovector p (S k).1 (S k).2 δp = 0) := by
    intro δp
    rw [Submodule.mem_dualCoannihilator, isGaugeOrthogonal_iff]
    constructor
    · intro h
      refine ⟨⟨fun a ↦ h _ (Submodule.subset_span ⟨Sum.inl (Sum.inl a), rfl⟩),
        fun a ↦ h _ (Submodule.subset_span ⟨Sum.inl (Sum.inr a), rfl⟩)⟩,
        fun r ↦ h _ (Submodule.subset_span ⟨Sum.inr (Sum.inl r), rfl⟩),
        fun k ↦ h _ (Submodule.subset_span ⟨Sum.inr (Sum.inr k), rfl⟩)⟩
    · rintro ⟨⟨ht, hr⟩, hrod, hstr⟩ φ hφ
      refine Submodule.span_induction ?_ (by simp) ?_ ?_ hφ
      · rintro _ ⟨(a | a) | (r | k), rfl⟩
        · exact ht a
        · exact hr a
        · exact hrod r
        · exact hstr k
      · intro u v _ _ hu hv
        simp only [LinearMap.add_apply, hu, hv, add_zero]
      · intro c u _ hu
        simp only [LinearMap.smul_apply, smul_eq_mul, hu, mul_zero]
  rw [hasFullConstraintRank_iff]
  change Φ = ⊤ ↔ _
  rw [← hco, Submodule.eq_bot_iff]
  constructor
  · intro h δp hg hrod hstr
    exact h δp ((hmem δp).mpr ⟨hg, hrod, hstr⟩)
  · intro h δp hδ
    obtain ⟨hg, hrod, hstr⟩ := (hmem δp).mp hδ
    exact h δp hg hrod hstr

/-- When every displacement satisfying all rod and string covector equalities lies in
`EuclideanGeometry.trivialFlexSubmodule p`, condition (a) (`HasFullConstraintRank p S`) holds. -/
theorem hasFullConstraintRank_of_ker_le_trivialFlexSubmodule {n σ : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} {S : Fin σ → Fin (2 * n) × Fin (2 * n)}
    (hker : ∀ δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3),
      (∀ r : Fin n, edgeCovector p (rodEnd0 r) (rodEnd1 r) δp = 0) →
      (∀ k : Fin σ, edgeCovector p (S k).1 (S k).2 δp = 0) →
      δp ∈ EuclideanGeometry.trivialFlexSubmodule p) :
    HasFullConstraintRank p S := by
  rw [hasFullConstraintRank_iff_forall_eq_zero]
  intro δp hg hrod hstr
  exact eq_zero_of_mem_trivialFlexSubmodule_of_gauge (hker δp hrod hstr) hg

/-- Linear map sending member scalar weights $(\rho, a) \in (\mathrm{Fin}\,n \to \mathbb{R}) \times
(\mathrm{Fin}\,\sigma \to \mathbb{R})$ to the covector combination
$\sum_r \rho_r [C_{2r,2r+1}] + \sum_k a_k [C_{S_k}]$. Its kernel is the self-stress space. -/
noncomputable def memberSelfStressMap {n σ : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (S : Fin σ → Fin (2 * n) × Fin (2 * n)) :
    (Fin n ⊕ Fin σ → ℝ) →ₗ[ℝ]
      Module.Dual ℝ (Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) where
  toFun w := ∑ r : Fin n, w (Sum.inl r) • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
    ∑ k : Fin σ, w (Sum.inr k) • edgeCovector p (S k).1 (S k).2
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_add, RingHom.id_apply]

/-- Definitional unfolding of `memberSelfStressMap`. -/
theorem memberSelfStressMap_def {n σ : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (S : Fin σ → Fin (2 * n) × Fin (2 * n)) :
    (memberSelfStressMap p S : (Fin n ⊕ Fin σ → ℝ) →
        Module.Dual ℝ (Fin (2 * n) → EuclideanSpace ℝ (Fin 3))) =
      fun w ↦ ∑ r : Fin n, w (Sum.inl r) • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
        ∑ k : Fin σ, w (Sum.inr k) • edgeCovector p (S k).1 (S k).2 := rfl

/-- Evaluation of `memberSelfStressMap p S w`. -/
@[simp, grind =]
theorem memberSelfStressMap_apply {n σ : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (S : Fin σ → Fin (2 * n) × Fin (2 * n))
    (w : Fin n ⊕ Fin σ → ℝ) :
    memberSelfStressMap p S w =
      ∑ r : Fin n, w (Sum.inl r) • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
        ∑ k : Fin σ, w (Sum.inr k) • edgeCovector p (S k).1 (S k).2 := rfl

/-- Condition (b) of the linearization stability criterion: existence of a self-stress
$(\rho, a)$ with strictly positive string coefficients $a_k > 0$ for all
$k \in \mathrm{Fin}\,\sigma$ such that
$\sum_r \rho_r [C_{2r,2r+1}] + \sum_k a_k [C_{S_k}] = 0$. -/
def HasPositiveStringSelfStress {n σ : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (S : Fin σ → Fin (2 * n) × Fin (2 * n)) : Prop :=
  ∃ (ρ : Fin n → ℝ) (a : Fin σ → ℝ),
    (∀ k : Fin σ, 0 < a k) ∧
      ∑ r : Fin n, ρ r • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
        ∑ k : Fin σ, a k • edgeCovector p (S k).1 (S k).2 = 0

/-- Definitional unfolding of `HasPositiveStringSelfStress`. -/
theorem hasPositiveStringSelfStress_def {n σ : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (S : Fin σ → Fin (2 * n) × Fin (2 * n)) :
    HasPositiveStringSelfStress p S =
      (∃ (ρ : Fin n → ℝ) (a : Fin σ → ℝ),
        (∀ k : Fin σ, 0 < a k) ∧
          ∑ r : Fin n, ρ r • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
            ∑ k : Fin σ, a k • edgeCovector p (S k).1 (S k).2 = 0) := rfl

/-- Equivalence characterization of `HasPositiveStringSelfStress`. -/
@[simp, grind =]
theorem hasPositiveStringSelfStress_iff {n σ : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} {S : Fin σ → Fin (2 * n) × Fin (2 * n)} :
    HasPositiveStringSelfStress p S ↔
      ∃ (ρ : Fin n → ℝ) (a : Fin σ → ℝ),
        (∀ k : Fin σ, 0 < a k) ∧
          ∑ r : Fin n, ρ r • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
            ∑ k : Fin σ, a k • edgeCovector p (S k).1 (S k).2 = 0 := Iff.rfl

/-- Linearization stability criterion for an $n$-rod tensegrity $(p, S)$: both full constraint
rank (Condition (a)) and a strictly positive string self-stress (Condition (b)) hold. -/
def IsLinearizationStable {n σ : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (S : Fin σ → Fin (2 * n) × Fin (2 * n)) : Prop :=
  HasFullConstraintRank p S ∧ HasPositiveStringSelfStress p S

/-- Definitional unfolding of `IsLinearizationStable`. -/
theorem isLinearizationStable_def {n σ : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (S : Fin σ → Fin (2 * n) × Fin (2 * n)) :
    IsLinearizationStable p S =
      (HasFullConstraintRank p S ∧ HasPositiveStringSelfStress p S) := rfl

/-- Equivalence characterization of `IsLinearizationStable`. -/
@[simp, grind =]
theorem isLinearizationStable_iff {n σ : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} {S : Fin σ → Fin (2 * n) × Fin (2 * n)} :
    IsLinearizationStable p S ↔ HasFullConstraintRank p S ∧ HasPositiveStringSelfStress p S :=
  Iff.rfl

/-- If Condition (b) (`HasPositiveStringSelfStress p S`) holds, every admissible displacement
$\delta\mathbf{p}$ satisfying rod equalities and string inequalities necessarily makes every
string inequality hold with equality ($[C_{S_k}]\delta\mathbf{p} = 0$). -/
theorem edgeCovector_string_eq_zero_of_hasPositiveStringSelfStress {n σ : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} {S : Fin σ → Fin (2 * n) × Fin (2 * n)}
    (hb : HasPositiveStringSelfStress p S)
    {δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)}
    (hδ : IsAdmissibleDisplacement p S δp) :
    ∀ k : Fin σ, edgeCovector p (S k).1 (S k).2 δp = 0 := by
  rw [isAdmissibleDisplacement_iff] at hδ
  obtain ⟨ρ, a, ha, hsum⟩ := hb
  have heval := congrArg (fun φ : Module.Dual ℝ _ ↦ φ δp) hsum
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.zero_apply] at heval
  have hrod_sum : ∑ r : Fin n, ρ r * edgeCovector p (rodEnd0 r) (rodEnd1 r) δp = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by rw [hδ.1 r, mul_zero]
  rw [hrod_sum, zero_add] at heval
  have hneg_sum : ∑ k : Fin σ, -(a k * edgeCovector p (S k).1 (S k).2 δp) = 0 := by
    rw [Finset.sum_neg_distrib, heval, neg_zero]
  have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin σ)),
      0 ≤ -(a k * edgeCovector p (S k).1 (S k).2 δp) := fun k _ ↦
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (ha k).le (hδ.2 k))
  intro k
  have hk := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hneg_sum k (Finset.mem_univ k)
  rw [neg_eq_zero, mul_eq_zero] at hk
  exact hk.resolve_left (ha k).ne'

/-- Soundness of the linearization stability criterion: if `IsLinearizationStable p S` holds and
$\delta\mathbf{p}$ satisfies the rod equalities, string inequalities, and rigid-body gauge
conditions, then $\delta\mathbf{p} = 0$. -/
theorem eq_zero_of_isLinearizationStable_of_gauge {n σ : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} {S : Fin σ → Fin (2 * n) × Fin (2 * n)}
    (hs : IsLinearizationStable p S)
    {δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)}
    (hδ : IsAdmissibleDisplacement p S δp)
    (hg : IsGaugeOrthogonal p δp) :
    δp = 0 := by
  have hstr := edgeCovector_string_eq_zero_of_hasPositiveStringSelfStress hs.2 hδ
  exact (hasFullConstraintRank_iff_forall_eq_zero.mp hs.1) δp hg
    (isAdmissibleDisplacement_iff.mp hδ).1 hstr

/-- Under `HasFullConstraintRank p S` on a non-collinear configuration $p$, every displacement
annihilated by all rod and string covectors is a trivial rigid-body motion in $T_p$. -/
theorem mem_trivialFlexSubmodule_of_hasFullConstraintRank {n σ : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} {S : Fin σ → Fin (2 * n) × Fin (2 * n)}
    (hp : ¬ Collinear ℝ (Set.range p))
    (ha : HasFullConstraintRank p S)
    {δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)}
    (hrod : ∀ r : Fin n, edgeCovector p (rodEnd0 r) (rodEnd1 r) δp = 0)
    (hstr : ∀ k : Fin σ, edgeCovector p (S k).1 (S k).2 δp = 0) :
    δp ∈ EuclideanGeometry.trivialFlexSubmodule p := by
  let rigidCovs : Fin 3 ⊕ Fin 3 →
      Module.Dual ℝ (Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :=
    Sum.elim (netTransCovector n) (netRotCovector p)
  let rigidModes : Fin 3 ⊕ Fin 3 → (Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :=
    Sum.elim (rigidTransMotion n) (rigidRotMotion p)
  let gram : (Fin 3 ⊕ Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 ⊕ Fin 3 → ℝ) :=
    { toFun := fun c x ↦ rigidCovs x (∑ y : Fin 3 ⊕ Fin 3, c y • rigidModes y)
      map_add' := fun c₁ c₂ ↦ by
        ext x
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun r c ↦ by
        ext x
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul,
          RingHom.id_apply] }
  have hker_gram : LinearMap.ker gram = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    let m : Fin (2 * n) → EuclideanSpace ℝ (Fin 3) := ∑ y : Fin 3 ⊕ Fin 3, c y • rigidModes y
    have hm_zero : ∑ i : Fin (2 * n), ‖m i‖ ^ 2 = 0 := by
      dsimp only [m, rigidModes]
      rw [← sum_rigidGauge_mul_eq_sum_norm_sq p c]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hcx := congrFun hc x
      change rigidCovs x m = 0 at hcx
      dsimp only [rigidCovs, m, rigidModes] at hcx
      rw [hcx, mul_zero]
    have hpt := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖m i‖).mp hm_zero
    have hm : m = 0 :=
      funext fun i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (hpt i (Finset.mem_univ i)))
    ext y
    exact Fintype.linearIndependent_iff.mp
      (linearIndependent_rigidBodyMotions_and_gauge hp).1 c hm y
  have hsurj_gram : Function.Surjective gram :=
    LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker_gram)
  obtain ⟨c, hc⟩ := hsurj_gram (fun x ↦ rigidCovs x δp)
  let r : Fin (2 * n) → EuclideanSpace ℝ (Fin 3) := ∑ y : Fin 3 ⊕ Fin 3, c y • rigidModes y
  have hr_mem : r ∈ EuclideanGeometry.trivialFlexSubmodule p := by
    rw [trivialFlexSubmodule_eq_span_rigidMotions p]
    exact Submodule.sum_mem _ fun y _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
  have hgauge : IsGaugeOrthogonal p (δp - r) := by
    rw [isGaugeOrthogonal_iff]
    constructor
    · intro a
      have hca := congrFun hc (Sum.inl a)
      change netTransCovector n a r = netTransCovector n a δp at hca
      rw [map_sub, hca, sub_self]
    · intro a
      have hca := congrFun hc (Sum.inr a)
      change netRotCovector p a r = netRotCovector p a δp at hca
      rw [map_sub, hca, sub_self]
  have hrod' : ∀ j : Fin n, edgeCovector p (rodEnd0 j) (rodEnd1 j) (δp - r) = 0 := fun j ↦ by
    rw [map_sub, hrod j, edgeCovector_eq_zero_of_mem_trivialFlexSubmodule hr_mem, sub_zero]
  have hstr' : ∀ k : Fin σ, edgeCovector p (S k).1 (S k).2 (δp - r) = 0 := fun k ↦ by
    rw [map_sub, hstr k, edgeCovector_eq_zero_of_mem_trivialFlexSubmodule hr_mem, sub_zero]
  have hdiff_zero := (hasFullConstraintRank_iff_forall_eq_zero.mp ha) (δp - r) hgauge hrod' hstr'
  rwa [sub_eq_zero.mp hdiff_zero]

/-- Main soundness theorem of linearization stability: if `IsLinearizationStable p S` holds on a
non-collinear configuration $p$, every admissible displacement $\delta\mathbf{p}$ satisfying rod
equalities and string inequalities is a trivial rigid-body motion in $T_p$. -/
theorem mem_trivialFlexSubmodule_of_isLinearizationStable {n σ : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} {S : Fin σ → Fin (2 * n) × Fin (2 * n)}
    (hp : ¬ Collinear ℝ (Set.range p))
    (hs : IsLinearizationStable p S)
    {δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)}
    (hδ : IsAdmissibleDisplacement p S δp) :
    δp ∈ EuclideanGeometry.trivialFlexSubmodule p :=
  mem_trivialFlexSubmodule_of_hasFullConstraintRank hp hs.1
    (isAdmissibleDisplacement_iff.mp hδ).1
    (edgeCovector_string_eq_zero_of_hasPositiveStringSelfStress hs.2 hδ)

/-- Exact Stiemke/Gordan equivalence on non-collinear configurations $p$: every displacement
satisfying the linearized rod equalities and string inequalities is a trivial rigid-body motion iff
$(p, S)$ satisfies `IsLinearizationStable p S`. -/
theorem forall_mem_trivialFlexSubmodule_iff_isLinearizationStable {n σ : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} {S : Fin σ → Fin (2 * n) × Fin (2 * n)}
    (hp : ¬ Collinear ℝ (Set.range p)) :
    (∀ δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3),
      IsAdmissibleDisplacement p S δp → δp ∈ EuclideanGeometry.trivialFlexSubmodule p) ↔
      IsLinearizationStable p S := by
  constructor
  · intro hall
    refine ⟨?_, ?_⟩
    · refine hasFullConstraintRank_of_ker_le_trivialFlexSubmodule fun δp hrod hstr ↦
        hall δp (isAdmissibleDisplacement_iff.mpr ⟨hrod, fun k ↦ le_of_eq (hstr k)⟩)
    · let Krod : Submodule ℝ (Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :=
        ⨅ r : Fin n, LinearMap.ker (edgeCovector p (rodEnd0 r) (rodEnd1 r))
      let L : ↥Krod →ₗ[ℝ] (Fin σ → ℝ) :=
        { toFun := fun u k ↦ edgeCovector p (S k).1 (S k).2 u.1
          map_add' := fun u v ↦ by ext k; exact map_add _ _ _
          map_smul' := fun r u ↦ by ext k; exact map_smul _ _ _ }
      let R : Submodule ℝ (Fin σ → ℝ) := LinearMap.range L
      have hstiemke_hyp : ∀ x ∈ R, 0 ≤ x → x = 0 := by
        rintro x ⟨⟨u, hu⟩, rfl⟩ hx0
        have hu_rod : ∀ r : Fin n, edgeCovector p (rodEnd0 r) (rodEnd1 r) u = 0 := fun r ↦ by
          have hmem := (Submodule.mem_iInf _).mp hu r
          simpa using hmem
        have hneg_u : IsAdmissibleDisplacement p S (-u) := by
          rw [isAdmissibleDisplacement_iff]
          refine ⟨fun r ↦ by rw [map_neg, hu_rod r, neg_zero], fun k ↦ ?_⟩
          have hk : 0 ≤ edgeCovector p (S k).1 (S k).2 u := hx0 k
          rw [map_neg, neg_nonpos]
          exact hk
        have htriv : -u ∈ EuclideanGeometry.trivialFlexSubmodule p := hall (-u) hneg_u
        ext k
        have heq := edgeCovector_eq_zero_of_mem_trivialFlexSubmodule htriv (S k).1 (S k).2
        rw [map_neg, neg_eq_zero] at heq
        simpa [L] using heq
      obtain ⟨a, ha_pos, ha_orth⟩ :=
        (Submodule.exists_pos_dotProduct_eq_zero_iff R).mpr hstiemke_hyp
      let Φ : ↥Krod →ₗ[ℝ] ℝ :=
        { toFun := fun u ↦ ∑ k : Fin σ, a k * edgeCovector p (S k).1 (S k).2 u.1
          map_add' := fun u v ↦ by
            simp only [Submodule.coe_add, map_add, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r u ↦ by
            simp only [Submodule.coe_smul, map_smul, smul_eq_mul, RingHom.id_apply]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring }
      have hΦ_zero : Φ = 0 := by
        ext ⟨u, hu⟩
        have hdot := ha_orth (L ⟨u, hu⟩) ⟨⟨u, hu⟩, rfl⟩
        simpa [Φ, L, dotProduct] using hdot
      let F : Module.Dual ℝ (Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :=
        ∑ k : Fin σ, a k • edgeCovector p (S k).1 (S k).2
      let rodSpan : Submodule ℝ (Module.Dual ℝ (Fin (2 * n) → EuclideanSpace ℝ (Fin 3))) :=
        Submodule.span ℝ (Set.range fun r : Fin n ↦ edgeCovector p (rodEnd0 r) (rodEnd1 r))
      have hKrod_eq : Krod = rodSpan.dualCoannihilator := by
        ext u
        rw [Submodule.mem_dualCoannihilator, Submodule.mem_iInf]
        constructor
        · intro hu φ hφ
          refine Submodule.span_induction ?_ (by simp) ?_ ?_ hφ
          · rintro _ ⟨r, rfl⟩; simpa using hu r
          · intro x y _ _ hx hy; simp [hx, hy]
          · intro c x _ hx; simp [hx]
        · intro hu r
          simpa using hu _ (Submodule.subset_span ⟨r, rfl⟩)
      have hF_ann : F ∈ rodSpan.dualCoannihilator.dualAnnihilator := by
        rw [← hKrod_eq, Submodule.mem_dualAnnihilator]
        intro u hu
        have h0 := congrArg (fun f : ↥Krod →ₗ[ℝ] ℝ ↦ f ⟨u, hu⟩) hΦ_zero
        simpa [F, Φ] using h0
      rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at hF_ann
      rw [Submodule.mem_span_range_iff_exists_fun] at hF_ann
      obtain ⟨c, hc⟩ := hF_ann
      refine ⟨fun r ↦ -c r, a, ha_pos, ?_⟩
      have hsum : ∑ r : Fin n, (-c r) • edgeCovector p (rodEnd0 r) (rodEnd1 r) = -F := by
        rw [← hc]
        simp [neg_smul, Finset.sum_neg_distrib]
      rw [hsum, neg_add_cancel]
  · intro hs δp hδ
    exact mem_trivialFlexSubmodule_of_isLinearizationStable hp hs hδ

/-- Rank lower bound: if `HasFullConstraintRank p S` holds, then $6n \le 6 + n + \sigma$
(equivalently $5n - 6 \le \sigma$). -/
theorem six_add_rods_add_strings_ge_six_mul_of_hasFullConstraintRank {n σ : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} {S : Fin σ → Fin (2 * n) × Fin (2 * n)}
    (ha : HasFullConstraintRank p S) :
    6 * n ≤ 6 + n + σ := by
  have hdim_dual : Module.finrank ℝ (Module.Dual ℝ (Fin (2 * n) → EuclideanSpace ℝ (Fin 3))) =
      6 * n := by
    rw [Subspace.dual_finrank_eq, finrank_configSpace]
  have hle : Module.finrank ℝ (Module.Dual ℝ (Fin (2 * n) → EuclideanSpace ℝ (Fin 3))) ≤
      Fintype.card ((Fin 3 ⊕ Fin 3) ⊕ (Fin n ⊕ Fin σ)) := by
    have hfin := congrArg (fun W : Submodule ℝ _ ↦ Module.finrank ℝ W) ha
    rw [finrank_top] at hfin
    rw [← hfin]
    exact finrank_range_le_card (constraintCovectorFamily p S)
  rw [hdim_dual] at hle
  simp only [Fintype.card_sum, Fintype.card_fin] at hle
  omega

/-- Corollary of the rank lower bound: $\sigma \ge 5n - 6$ under `HasFullConstraintRank p S`. -/
theorem five_mul_sub_six_le_strings_of_hasFullConstraintRank {n σ : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} {S : Fin σ → Fin (2 * n) × Fin (2 * n)}
    (ha : HasFullConstraintRank p S) :
    5 * n - 6 ≤ σ := by
  have h := six_add_rods_add_strings_ge_six_mul_of_hasFullConstraintRank ha
  omega

/-- Basis-threshold failure of positive self-stress: if Condition (a) (`HasFullConstraintRank p S`)
holds with exact cardinality $6 + n + \sigma = 6n$, then the $6 + n + \sigma$ covectors form a
basis of $\mathcal{L}_n$, forcing all self-stress weights to vanish and precluding
`HasPositiveStringSelfStress p S`. -/
theorem not_hasPositiveStringSelfStress_of_card_eq_six_mul {n σ : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} {S : Fin σ → Fin (2 * n) × Fin (2 * n)}
    (ha : HasFullConstraintRank p S) (hcard : 6 + n + σ = 6 * n) :
    ¬ HasPositiveStringSelfStress p S := by
  intro ⟨ρ, a, ha_pos, hsum⟩
  have hσ : 0 < σ := by omega
  have hdim : Module.finrank ℝ (Module.Dual ℝ (Fin (2 * n) → EuclideanSpace ℝ (Fin 3))) =
      Fintype.card ((Fin 3 ⊕ Fin 3) ⊕ (Fin n ⊕ Fin σ)) := by
    rw [Subspace.dual_finrank_eq, finrank_configSpace]
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hli : LinearIndependent ℝ (constraintCovectorFamily p S) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank ha.ge hdim.symm
  let w : (Fin 3 ⊕ Fin 3) ⊕ (Fin n ⊕ Fin σ) → ℝ :=
    Sum.elim (fun _ ↦ 0) (Sum.elim ρ a)
  have hw_sum : ∑ idx, w idx • constraintCovectorFamily p S idx = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simpa [w] using hsum
  have hw_zero := Fintype.linearIndependent_iff.mp hli w hw_sum
  have ha0 : a ⟨0, hσ⟩ = 0 := hw_zero (Sum.inr (Sum.inr ⟨0, hσ⟩))
  exact (ha_pos ⟨0, hσ⟩).ne' ha0

/-- Instability at the basis threshold: when `HasFullConstraintRank p S` holds with exact basis
cardinality $6 + n + \sigma = 6n$ on a non-collinear configuration $p$, there necessarily exists a
non-trivial admissible displacement $\delta\mathbf{p} \notin T_p$ satisfying all rod equalities and
string inequalities. -/
theorem exists_nontrivial_admissible_displacement_of_card_eq_six_mul {n σ : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} {S : Fin σ → Fin (2 * n) × Fin (2 * n)}
    (hp : ¬ Collinear ℝ (Set.range p))
    (ha : HasFullConstraintRank p S) (hcard : 6 + n + σ = 6 * n) :
    ∃ δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3),
      IsAdmissibleDisplacement p S δp ∧ δp ∉ EuclideanGeometry.trivialFlexSubmodule p := by
  by_contra hnone
  push Not at hnone
  have hstab := (forall_mem_trivialFlexSubmodule_iff_isLinearizationStable hp).mp hnone
  exact not_hasPositiveStringSelfStress_of_card_eq_six_mul ha hcard hstab.2

/-- Strict rank-plus-redundancy lower bound for linearization stability:
$6n + 1 \le 6 + n + \sigma$. -/
theorem six_add_rods_add_strings_ge_succ_of_isLinearizationStable {n σ : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} {S : Fin σ → Fin (2 * n) × Fin (2 * n)}
    (hs : IsLinearizationStable p S) :
    6 * n + 1 ≤ 6 + n + σ := by
  have hge := six_add_rods_add_strings_ge_six_mul_of_hasFullConstraintRank hs.1
  rcases hge.eq_or_lt with heq | hlt
  · exfalso
    exact not_hasPositiveStringSelfStress_of_card_eq_six_mul hs.1 heq.symm hs.2
  · omega

/-- Minimum string count theorem: every linearization-stable $n$-rod tensegrity requires at
least $5(n - 1)$ strings (holding unconditionally for $n = 0, 1$ and by the basis-threshold
obstruction for all $n \ge 2$). -/
theorem five_mul_pred_le_strings_of_isLinearizationStable {n σ : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} {S : Fin σ → Fin (2 * n) × Fin (2 * n)}
    (hs : IsLinearizationStable p S) :
    5 * (n - 1) ≤ σ := by
  have hsucc := six_add_rods_add_strings_ge_succ_of_isLinearizationStable hs
  omega

/-- Orthogonality of rigid-body gauge covectors against member self-stresses: on any
configuration $p$, member covectors vanish on $T_p$, while the 6 rigid-body gauge covectors pair
positively with the 6 rigid-body modes when $p$ is non-collinear; hence no nontrivial linear
combination of rigid-body gauge covectors can lie in the span of member covectors. -/
private lemma rigidBodyGauge_disjoint_memberSpan {n σ : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} (S : Fin σ → Fin (2 * n) × Fin (2 * n))
    (hp : ¬ Collinear ℝ (Set.range p)) :
    Disjoint
      (Submodule.span ℝ (Set.range (Sum.elim (netTransCovector n) (netRotCovector p))))
      (LinearMap.range (memberSelfStressMap p S)) := by
  rw [Submodule.disjoint_def]
  intro φ hφ_rig hφ_mem
  rw [Submodule.mem_span_range_iff_exists_fun] at hφ_rig
  obtain ⟨d, hd⟩ := hφ_rig
  rw [LinearMap.mem_range] at hφ_mem
  obtain ⟨w, hw⟩ := hφ_mem
  have hvanish : ∀ u ∈ EuclideanGeometry.trivialFlexSubmodule p, φ u = 0 := by
    intro u hu
    rw [← hw, memberSelfStressMap_apply]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero fun r _ ↦ ?_, Finset.sum_eq_zero fun k _ ↦ ?_, add_zero]
    · rw [edgeCovector_eq_zero_of_mem_trivialFlexSubmodule hu, mul_zero]
    · rw [edgeCovector_eq_zero_of_mem_trivialFlexSubmodule hu, mul_zero]
  let rigidModes : Fin 3 ⊕ Fin 3 → (Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :=
    Sum.elim (rigidTransMotion n) (rigidRotMotion p)
  let m : Fin (2 * n) → EuclideanSpace ℝ (Fin 3) := ∑ y : Fin 3 ⊕ Fin 3, d y • rigidModes y
  have hm_mem : m ∈ EuclideanGeometry.trivialFlexSubmodule p := by
    rw [trivialFlexSubmodule_eq_span_rigidMotions p]
    exact Submodule.sum_mem _ fun y _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
  have hm_zero : ∑ i : Fin (2 * n), ‖m i‖ ^ 2 = 0 := by
    dsimp only [m, rigidModes]
    rw [← sum_rigidGauge_mul_eq_sum_norm_sq p d]
    have h0 := hvanish m hm_mem
    rw [← hd] at h0
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using h0
  have hpt := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖m i‖).mp hm_zero
  have hm : m = 0 :=
    funext fun i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (hpt i (Finset.mem_univ i)))
  have hd0 := Fintype.linearIndependent_iff.mp
    (linearIndependent_rigidBodyMotions_and_gauge hp).1 d hm
  rw [← hd]
  exact Finset.sum_eq_zero fun y _ ↦ by rw [hd0 y, zero_smul]

/-- In the minimal stable case $6 + n + \sigma = 6n + 1$ (i.e., $\sigma = 5(n - 1)$ for $n \ge 2$)
on a non-collinear configuration $p$ satisfying Condition (a) (`HasFullConstraintRank p S`), the
self-stress space $\ker(\mathrm{memberSelfStressMap}\,p\,S)$ has dimension **exactly $1$**. -/
theorem finrank_ker_memberSelfStressMap_eq_one {n σ : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} {S : Fin σ → Fin (2 * n) × Fin (2 * n)}
    (hp : ¬ Collinear ℝ (Set.range p))
    (ha : HasFullConstraintRank p S) (hcard : 6 + n + σ = 6 * n + 1) :
    Module.finrank ℝ (LinearMap.ker (memberSelfStressMap p S)) = 1 := by
  let Rrig : Submodule ℝ (Module.Dual ℝ (Fin (2 * n) → EuclideanSpace ℝ (Fin 3))) :=
    Submodule.span ℝ (Set.range (Sum.elim (netTransCovector n) (netRotCovector p)))
  let Rmem : Submodule ℝ (Module.Dual ℝ (Fin (2 * n) → EuclideanSpace ℝ (Fin 3))) :=
    LinearMap.range (memberSelfStressMap p S)
  have hsup : Rrig ⊔ Rmem = ⊤ := by
    rw [eq_top_iff, ← ha, Submodule.span_le]
    rintro _ ⟨(a | a) | (r | k), rfl⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨Sum.inl a, rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨Sum.inr a, rfl⟩)
    · refine Submodule.mem_sup_right ⟨Pi.single (Sum.inl r) 1, ?_⟩
      simp [memberSelfStressMap_apply, Pi.single_apply, Finset.sum_ite_eq']
    · refine Submodule.mem_sup_right ⟨Pi.single (Sum.inr k) 1, ?_⟩
      simp [memberSelfStressMap_apply, Pi.single_apply, Finset.sum_ite_eq']
  have hdisj : Rrig ⊓ Rmem = ⊥ :=
    (disjoint_iff.mp (rigidBodyGauge_disjoint_memberSpan S hp))
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq Rrig Rmem
  rw [hsup, hdisj, finrank_top, finrank_bot, add_zero, Subspace.dual_finrank_eq,
    finrank_configSpace, (finrank_trivialFlexSubmodule_eq_six hp).2] at hadd
  have hRmem : Module.finrank ℝ Rmem = 6 * n - 6 := by omega
  have hrn := LinearMap.finrank_range_add_finrank_ker (memberSelfStressMap p S)
  have hdom : Module.finrank ℝ (Fin n ⊕ Fin σ → ℝ) = n + σ := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, Module.finrank_self, smul_eq_mul, mul_one]
  rw [hdom] at hrn
  change Module.finrank ℝ Rmem + Module.finrank ℝ (LinearMap.ker (memberSelfStressMap p S)) =
    n + σ at hrn
  omega

/-- Uniqueness up to scalar multiple of self-stress at the minimal threshold $\sigma = 5(n - 1)$:
any two self-stresses $(\rho, a)$ and $(\rho', a')$ with $(\rho, a) \ne 0$ satisfy
$(\rho', a') = \lambda (\rho, a)$ for a unique scalar $\lambda \in \mathbb{R}$. -/
theorem selfStress_unique_up_to_scalar {n σ : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} {S : Fin σ → Fin (2 * n) × Fin (2 * n)}
    (hp : ¬ Collinear ℝ (Set.range p))
    (ha : HasFullConstraintRank p S) (hcard : 6 + n + σ = 6 * n + 1)
    {ρ ρ' : Fin n → ℝ} {a a' : Fin σ → ℝ}
    (hne : ρ ≠ 0 ∨ a ≠ 0)
    (h1 : ∑ r : Fin n, ρ r • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
        ∑ k : Fin σ, a k • edgeCovector p (S k).1 (S k).2 = 0)
    (h2 : ∑ r : Fin n, ρ' r • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
        ∑ k : Fin σ, a' k • edgeCovector p (S k).1 (S k).2 = 0) :
    ∃ t : ℝ, ρ' = t • ρ ∧ a' = t • a := by
  let v : LinearMap.ker (memberSelfStressMap p S) := ⟨Sum.elim ρ a, h1⟩
  let v' : LinearMap.ker (memberSelfStressMap p S) := ⟨Sum.elim ρ' a', h2⟩
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hval := congrArg Subtype.val hv0
    rcases hne with hρ | ha0
    · apply hρ; ext r; simpa [v] using congrFun hval (Sum.inl r)
    · apply ha0; ext k; simpa [v] using congrFun hval (Sum.inr k)
  have hdim1 := finrank_ker_memberSelfStressMap_eq_one hp ha hcard
  have hv_span : Submodule.span ℝ ({v} : Set (LinearMap.ker (memberSelfStressMap p S))) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [hdim1, finrank_span_singleton hv_ne]
  have hv'_mem : v' ∈ Submodule.span ℝ ({v} : Set (LinearMap.ker (memberSelfStressMap p S))) := by
    rw [hv_span]
    trivial
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hv'_mem
  refine ⟨t, ?_, ?_⟩
  · ext r
    have h := congrFun (congrArg Subtype.val ht) (Sum.inl r)
    simpa [v, v'] using h.symm
  · ext k
    have h := congrFun (congrArg Subtype.val ht) (Sum.inr k)
    simpa [v, v'] using h.symm

/-- Existence and uniqueness of the Gauss-elimination expansion at the minimal threshold
$6 + n + \sigma = 6n + 1$: on any non-collinear configuration $p$ with non-degenerate rods
($p_{2r} \ne p_{2r+1}$) satisfying Condition (a) (`HasFullConstraintRank p S`), some string covector
$[C_{S_{k_0}}]$ is a linear combination of the rod covectors and the remaining string covectors
($k \ne k_0$), with uniquely determined coefficients $(\beta, b_{k \ne k_0})$. -/
theorem exists_string_gaussElimination_of_hasFullConstraintRank {n σ : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} {S : Fin σ → Fin (2 * n) × Fin (2 * n)}
    (hp : ¬ Collinear ℝ (Set.range p))
    (hrod : ∀ r : Fin n, p (rodEnd0 r) ≠ p (rodEnd1 r))
    (ha : HasFullConstraintRank p S) (hcard : 6 + n + σ = 6 * n + 1) :
    ∃ (k₀ : Fin σ) (β : Fin n → ℝ) (b : Fin σ → ℝ),
      b k₀ = 0 ∧
      edgeCovector p (S k₀).1 (S k₀).2 =
        ∑ r : Fin n, β r • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
          ∑ k ∈ Finset.univ.erase k₀, b k • edgeCovector p (S k).1 (S k).2 ∧
      ∀ (β' : Fin n → ℝ) (b' : Fin σ → ℝ),
        edgeCovector p (S k₀).1 (S k₀).2 =
          ∑ r : Fin n, β' r • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
            ∑ k ∈ Finset.univ.erase k₀, b' k • edgeCovector p (S k).1 (S k).2 →
        (∀ r : Fin n, β' r = β r) ∧ (∀ k : Fin σ, k ≠ k₀ → b' k = b k) := by
  have hK_ne : LinearMap.ker (memberSelfStressMap p S) ≠ ⊥ := by
    intro hbot
    have hdim := finrank_ker_memberSelfStressMap_eq_one hp ha hcard
    rw [hbot, finrank_bot] at hdim
    exact one_ne_zero hdim.symm
  obtain ⟨w, hw_ker, hw_ne⟩ := (Submodule.ne_bot_iff _).mp hK_ne
  let ρ : Fin n → ℝ := fun r ↦ w (Sum.inl r)
  let a : Fin σ → ℝ := fun k ↦ w (Sum.inr k)
  have hw_sum : ∑ r : Fin n, ρ r • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
      ∑ k : Fin σ, a k • edgeCovector p (S k).1 (S k).2 = 0 := by
    simpa [ρ, a, memberSelfStressMap_apply] using LinearMap.mem_ker.mp hw_ker
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hrod_sum : ∑ r : Fin n, ρ r • edgeCovector p (rodEnd0 r) (rodEnd1 r) = 0 := by
      simpa [ha0] using hw_sum
    have hρ0 : ρ = 0 := by
      ext r₀
      let δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3) :=
        Pi.single (rodEnd1 r₀) (edgeVec p (rodEnd0 r₀) (rodEnd1 r₀))
      have heval := congrArg (fun φ : Module.Dual ℝ _ ↦ φ δp) hrod_sum
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply] at heval
      rw [Finset.sum_eq_single r₀] at heval
      · simp only [δp, edgeCovector_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (rodEnd0_ne_rodEnd1 r₀ r₀), sub_zero,
          real_inner_self_eq_norm_sq, ← edgeModulus_def] at heval
        have hpos : 0 < edgeModulus p (rodEnd0 r₀) (rodEnd1 r₀) ^ 2 :=
          sq_pos_of_pos (edgeModulus_pos_iff.mpr (hrod r₀))
        exact (mul_eq_zero.mp heval).resolve_right hpos.ne'
      · intro r _ hr
        have hne1 : rodEnd1 r ≠ rodEnd1 r₀ := fun h ↦ hr (rodEnd1_injective h)
        simp only [δp, edgeCovector_apply, Pi.single_eq_of_ne hne1,
          Pi.single_eq_of_ne (rodEnd0_ne_rodEnd1 r r₀), sub_self, inner_zero_right, mul_zero]
      · intro habs
        exact (habs (Finset.mem_univ r₀)).elim
    apply hw_ne
    ext (r | k)
    · exact congrFun hρ0 r
    · exact congrFun ha0 k
  have hex_k : ∃ k₀ : Fin σ, a k₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact ha_ne (funext h)
  obtain ⟨k₀, hk₀⟩ := hex_k
  let β : Fin n → ℝ := fun r ↦ -ρ r / a k₀
  let b : Fin σ → ℝ := fun k ↦ if k = k₀ then 0 else -a k / a k₀
  have helim : edgeCovector p (S k₀).1 (S k₀).2 =
      ∑ r : Fin n, β r • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
        ∑ k ∈ Finset.univ.erase k₀, b k • edgeCovector p (S k).1 (S k).2 := by
    have hsplit : ∑ k : Fin σ, a k • edgeCovector p (S k).1 (S k).2 =
        a k₀ • edgeCovector p (S k₀).1 (S k₀).2 +
          ∑ k ∈ Finset.univ.erase k₀, a k • edgeCovector p (S k).1 (S k).2 :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)).symm
    have hiso : a k₀ • edgeCovector p (S k₀).1 (S k₀).2 =
        ∑ r : Fin n, (-ρ r) • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
          ∑ k ∈ Finset.univ.erase k₀, (-a k) • edgeCovector p (S k).1 (S k).2 := by
      simp only [neg_smul, Finset.sum_neg_distrib]
      rw [hsplit] at hw_sum
      calc a k₀ • edgeCovector p (S k₀).1 (S k₀).2
          = (∑ r : Fin n, ρ r • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
              (a k₀ • edgeCovector p (S k₀).1 (S k₀).2 +
                ∑ k ∈ Finset.univ.erase k₀, a k • edgeCovector p (S k).1 (S k).2)) -
            ∑ r : Fin n, ρ r • edgeCovector p (rodEnd0 r) (rodEnd1 r) -
            ∑ k ∈ Finset.univ.erase k₀, a k • edgeCovector p (S k).1 (S k).2 := by abel
        _ = -∑ r : Fin n, ρ r • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
            -∑ k ∈ Finset.univ.erase k₀, a k • edgeCovector p (S k).1 (S k).2 := by
            rw [hw_sum]; abel
    have hinv := congrArg (fun φ : Module.Dual ℝ _ ↦ (a k₀)⁻¹ • φ) hiso
    rw [inv_smul_smul₀ hk₀, smul_add, Finset.smul_sum, Finset.smul_sum] at hinv
    refine hinv.trans ?_
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [smul_smul]
      congr 1
      dsimp only [β]
      ring
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [smul_smul]
      congr 1
      have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
      simp only [b, hne, ↓reduceIte]
      ring
  refine ⟨k₀, β, b, by simp [b], helim, fun β' b' helim' ↦ ?_⟩
  let a0 : Fin σ → ℝ := fun k ↦ if k = k₀ then -1 else b k
  let a0' : Fin σ → ℝ := fun k ↦ if k = k₀ then -1 else b' k
  have hrel0 : ∑ r : Fin n, β r • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
      ∑ k : Fin σ, a0 k • edgeCovector p (S k).1 (S k).2 = 0 := by
    have hsp : ∑ k : Fin σ, a0 k • edgeCovector p (S k).1 (S k).2 =
        (-1 : ℝ) • edgeCovector p (S k₀).1 (S k₀).2 +
          ∑ k ∈ Finset.univ.erase k₀, b k • edgeCovector p (S k).1 (S k).2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
      congr 1
      · simp [a0]
      · refine Finset.sum_congr rfl fun k hk ↦ by simp [a0, (Finset.mem_erase.mp hk).1]
    rw [hsp, neg_one_smul, helim]
    abel
  have hrel0' : ∑ r : Fin n, β' r • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
      ∑ k : Fin σ, a0' k • edgeCovector p (S k).1 (S k).2 = 0 := by
    have hsp : ∑ k : Fin σ, a0' k • edgeCovector p (S k).1 (S k).2 =
        (-1 : ℝ) • edgeCovector p (S k₀).1 (S k₀).2 +
          ∑ k ∈ Finset.univ.erase k₀, b' k • edgeCovector p (S k).1 (S k).2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
      congr 1
      · simp [a0']
      · refine Finset.sum_congr rfl fun k hk ↦ by simp [a0', (Finset.mem_erase.mp hk).1]
    rw [hsp, neg_one_smul, helim']
    abel
  have hne0 : β ≠ 0 ∨ a0 ≠ 0 := by
    right
    intro ha00
    have h0 := congrFun ha00 k₀
    simp [a0] at h0
  obtain ⟨t, hβt, hat⟩ := selfStress_unique_up_to_scalar hp ha hcard hne0 hrel0 hrel0'
  have ht1 : t = 1 := by
    have hk0_eq := congrFun hat k₀
    simp only [a0, a0', ↓reduceIte, Pi.smul_apply, smul_eq_mul] at hk0_eq
    linarith
  subst ht1
  refine ⟨fun r ↦ by simpa using congrFun hβt r, fun k hkk₀ ↦ ?_⟩
  have hk_eq := congrFun hat k
  simpa [a0, a0', hkk₀] using hk_eq

/-- Negative Gauss-elimination multiplier criterion: in the minimal case $6 + n + \sigma = 6n + 1$
with Condition (a) (`HasFullConstraintRank p S`) and a non-collinear configuration $p$, if string
covector $k_0$ satisfies the elimination expansion
$[C_{S_{k_0}}] = \sum_r \beta_r [C_{2r,2r+1}] + \sum_{k \ne k_0} b_k [C_{S_k}]$, then
Condition (b) (`HasPositiveStringSelfStress p S`) holds **if and only if** every other string
multiplier $b_k$ is strictly negative ($b_k < 0$ for all $k \ne k_0$). -/
theorem hasPositiveStringSelfStress_iff_gaussMultipliers_neg {n σ : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} {S : Fin σ → Fin (2 * n) × Fin (2 * n)}
    (hp : ¬ Collinear ℝ (Set.range p))
    (ha : HasFullConstraintRank p S) (hcard : 6 + n + σ = 6 * n + 1)
    (k₀ : Fin σ) (β : Fin n → ℝ) (b : Fin σ → ℝ)
    (helim : edgeCovector p (S k₀).1 (S k₀).2 =
      ∑ r : Fin n, β r • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
        ∑ k ∈ Finset.univ.erase k₀, b k • edgeCovector p (S k).1 (S k).2) :
    HasPositiveStringSelfStress p S ↔ ∀ k : Fin σ, k ≠ k₀ → b k < 0 := by
  let ρ0 : Fin n → ℝ := fun r ↦ β r
  let a0 : Fin σ → ℝ := fun k ↦ if k = k₀ then -1 else b k
  have hrel0 : ∑ r : Fin n, ρ0 r • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
      ∑ k : Fin σ, a0 k • edgeCovector p (S k).1 (S k).2 = 0 := by
    have hsplit : ∑ k : Fin σ, a0 k • edgeCovector p (S k).1 (S k).2 =
        (-1 : ℝ) • edgeCovector p (S k₀).1 (S k₀).2 +
          ∑ k ∈ Finset.univ.erase k₀, b k • edgeCovector p (S k).1 (S k).2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
      congr 1
      · simp [a0]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp [a0, (Finset.mem_erase.mp hk).1]
    rw [hsplit, neg_one_smul, helim]
    abel
  have hne0 : ρ0 ≠ 0 ∨ a0 ≠ 0 := by
    right
    intro ha00
    have h0 := congrFun ha00 k₀
    simp [a0] at h0
  constructor
  · rintro ⟨ρ, a, ha_pos, hsum⟩ k hkk₀
    obtain ⟨t, -, hat⟩ := selfStress_unique_up_to_scalar hp ha hcard hne0 hrel0 hsum
    have hk0_eq : a k₀ = t * (-1) := by
      have := congrFun hat k₀
      simpa [a0] using this
    have ht_neg : t < 0 := by
      have hk0_pos : 0 < a k₀ := ha_pos k₀
      linarith
    have hk_eq : a k = t * b k := by
      have := congrFun hat k
      simpa [a0, hkk₀] using this
    have hk_pos : 0 < a k := ha_pos k
    nlinarith
  · intro hb_neg
    refine ⟨fun r ↦ -ρ0 r, fun k ↦ -a0 k, fun k ↦ ?_, ?_⟩
    · by_cases hk : k = k₀
      · subst hk; simp [a0]
      · dsimp only [a0]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hk), neg_pos]
        exact hb_neg k hk
    · simp only [neg_smul, Finset.sum_neg_distrib, ← neg_add, hrel0, neg_zero]

/-- Euclidean stress normalization scalar
$\gamma = (\sum_r \rho_r^2 + \sum_k a_k^2)^{-1/2}$. -/
noncomputable def stressNormScalar {n σ : ℕ} (ρ : Fin n → ℝ) (a : Fin σ → ℝ) : ℝ :=
  1 / Real.sqrt (∑ r : Fin n, ρ r ^ 2 + ∑ k : Fin σ, a k ^ 2)

/-- Definitional unfolding of `stressNormScalar`. -/
theorem stressNormScalar_def {n σ : ℕ} (ρ : Fin n → ℝ) (a : Fin σ → ℝ) :
    stressNormScalar ρ a = 1 / Real.sqrt (∑ r : Fin n, ρ r ^ 2 + ∑ k : Fin σ, a k ^ 2) := rfl

/-- Normalized compressive rod force magnitude $c_r = -\gamma \rho_r \|\mathbf{v}_{2r,2r+1}\|$
(positive under rod compression $\rho_r < 0$). -/
noncomputable def normalizedRodForce {n σ : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (ρ : Fin n → ℝ) (a : Fin σ → ℝ) (r : Fin n) : ℝ :=
  -stressNormScalar ρ a * ρ r * edgeModulus p (rodEnd0 r) (rodEnd1 r)

/-- Definitional unfolding of `normalizedRodForce`. -/
theorem normalizedRodForce_def {n σ : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (ρ : Fin n → ℝ) (a : Fin σ → ℝ) (r : Fin n) :
    normalizedRodForce p ρ a r =
      -stressNormScalar ρ a * ρ r * edgeModulus p (rodEnd0 r) (rodEnd1 r) := rfl

/-- Normalized string tensile force magnitude $t_k = \gamma a_k \|\mathbf{v}_{i_k, j_k}\|$. -/
noncomputable def normalizedStringForce {n σ : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (S : Fin σ → Fin (2 * n) × Fin (2 * n))
    (ρ : Fin n → ℝ) (a : Fin σ → ℝ) (k : Fin σ) : ℝ :=
  stressNormScalar ρ a * a k * edgeModulus p (S k).1 (S k).2

/-- Definitional unfolding of `normalizedStringForce`. -/
theorem normalizedStringForce_def {n σ : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (S : Fin σ → Fin (2 * n) × Fin (2 * n))
    (ρ : Fin n → ℝ) (a : Fin σ → ℝ) (k : Fin σ) :
    normalizedStringForce p S ρ a k =
      stressNormScalar ρ a * a k * edgeModulus p (S k).1 (S k).2 := rfl

/-- When at least one self-stress coefficient is nonzero (in particular whenever $\sigma > 0$ and
$a_k > 0$), $\gamma > 0$, the normalized force densities have Euclidean norm $1$, and scaling
$(\rho, a)$ by $\gamma$ preserves the self-stress covector identity. -/
theorem stressNormScalar_pos_and_unit_norm {n σ : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (S : Fin σ → Fin (2 * n) × Fin (2 * n))
    {ρ : Fin n → ℝ} {a : Fin σ → ℝ} (hne : ρ ≠ 0 ∨ a ≠ 0)
    (hself : ∑ r : Fin n, ρ r • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
        ∑ k : Fin σ, a k • edgeCovector p (S k).1 (S k).2 = 0) :
    0 < stressNormScalar ρ a ∧
      ∑ r : Fin n, (stressNormScalar ρ a * ρ r) ^ 2 +
          ∑ k : Fin σ, (stressNormScalar ρ a * a k) ^ 2 = 1 ∧
        ∑ r : Fin n, (stressNormScalar ρ a * ρ r) • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
          ∑ k : Fin σ, (stressNormScalar ρ a * a k) • edgeCovector p (S k).1 (S k).2 = 0 := by
  let S2 : ℝ := ∑ r : Fin n, ρ r ^ 2 + ∑ k : Fin σ, a k ^ 2
  have hS2_pos : 0 < S2 := by
    have hnonneg1 : 0 ≤ ∑ r : Fin n, ρ r ^ 2 :=
      Finset.sum_nonneg fun r _ ↦ sq_nonneg (ρ r)
    have hnonneg2 : 0 ≤ ∑ k : Fin σ, a k ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg (a k)
    rcases hne with hρ | ha
    · have hex : ∃ r : Fin n, ρ r ≠ 0 := by
        by_contra h
        push Not at h
        exact hρ (funext h)
      obtain ⟨r, hr⟩ := hex
      have hpos1 : 0 < ∑ r : Fin n, ρ r ^ 2 :=
        Finset.sum_pos' (fun r _ ↦ sq_nonneg _) ⟨r, Finset.mem_univ r, sq_pos_of_ne_zero hr⟩
      linarith
    · have hex : ∃ k : Fin σ, a k ≠ 0 := by
        by_contra h
        push Not at h
        exact ha (funext h)
      obtain ⟨k, hk⟩ := hex
      have hpos2 : 0 < ∑ k : Fin σ, a k ^ 2 :=
        Finset.sum_pos' (fun k _ ↦ sq_nonneg _) ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero hk⟩
      linarith
  have hγ_pos : 0 < stressNormScalar ρ a := by
    rw [stressNormScalar_def]
    exact one_div_pos.mpr (Real.sqrt_pos.mpr hS2_pos)
  have hnorm1 : ∑ r : Fin n, (stressNormScalar ρ a * ρ r) ^ 2 +
      ∑ k : Fin σ, (stressNormScalar ρ a * a k) ^ 2 = 1 := by
    simp_rw [mul_pow, ← Finset.mul_sum, ← mul_add]
    change (stressNormScalar ρ a) ^ 2 * S2 = 1
    rw [stressNormScalar_def, div_pow, one_pow, Real.sq_sqrt hS2_pos.le, one_div_mul_cancel
      hS2_pos.ne']
  have hscaled : ∑ r : Fin n, (stressNormScalar ρ a * ρ r) •
        edgeCovector p (rodEnd0 r) (rodEnd1 r) +
      ∑ k : Fin σ, (stressNormScalar ρ a * a k) • edgeCovector p (S k).1 (S k).2 = 0 := by
    simp_rw [mul_smul, ← Finset.smul_sum, ← smul_add, hself, smul_zero]
  exact ⟨hγ_pos, hnorm1, hscaled⟩

/-- Static equilibrium and sign properties of Euclidean-normalized member forces: for any nonzero
self-stress $(\rho, a)$ on a tensegrity with distinct-rod string pairs and non-zero member lengths,
`normalizedRodForce p ρ a r` is strictly positive whenever $\rho_r < 0$,
`normalizedStringForce p S ρ a k` is strictly positive whenever $a_k > 0$, and there exists a
symmetric tension assignment realizing `normalizedStringForce` on $S$ in static equilibrium with
`normalizedRodForce`. -/
theorem isInStaticEquilibrium_normalizedForces {n σ : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} {S : Fin σ → Fin (2 * n) × Fin (2 * n)}
    (hS : ∀ k : Fin σ, IsDistinctRodPair (S k))
    (hSinj : Function.Injective fun k : Fin σ ↦ s((S k).1, (S k).2))
    (hrod : ∀ r : Fin n, p (rodEnd0 r) ≠ p (rodEnd1 r))
    (hstr : ∀ k : Fin σ, p (S k).1 ≠ p (S k).2)
    {ρ : Fin n → ℝ} {a : Fin σ → ℝ}
    (hne : ρ ≠ 0 ∨ a ≠ 0)
    (hself : ∑ r : Fin n, ρ r • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
        ∑ k : Fin σ, a k • edgeCovector p (S k).1 (S k).2 = 0) :
    (∀ r : Fin n, ρ r < 0 → 0 < normalizedRodForce p ρ a r) ∧
      (∀ k : Fin σ, 0 < a k → 0 < normalizedStringForce p S ρ a k) ∧
      ∃ t : Fin (2 * n) → Fin (2 * n) → ℝ,
        (∀ i j, t j i = t i j) ∧
        (∀ k : Fin σ, t (S k).1 (S k).2 = normalizedStringForce p S ρ a k) ∧
        IsInStaticEquilibrium p S (normalizedRodForce p ρ a) t := by
  obtain ⟨hγ_pos, -, hscaled⟩ := stressNormScalar_pos_and_unit_norm p S hne hself
  have hrod_mod : ∀ r : Fin n, 0 < edgeModulus p (rodEnd0 r) (rodEnd1 r) := fun r ↦
    edgeModulus_pos_iff.mpr (hrod r)
  have hstr_mod : ∀ k : Fin σ, 0 < edgeModulus p (S k).1 (S k).2 := fun k ↦
    edgeModulus_pos_iff.mpr (hstr k)
  refine ⟨fun r hρr ↦ ?_, fun k hak ↦ ?_, ?_⟩
  · rw [normalizedRodForce_def]
    exact mul_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hγ_pos) hρr) (hrod_mod r)
  · rw [normalizedStringForce_def]
    exact mul_pos (mul_pos hγ_pos hak) (hstr_mod k)
  · classical
    let t : Fin (2 * n) → Fin (2 * n) → ℝ := fun i j ↦
      ∑ k : Fin σ,
        if s(i, j) = s((S k).1, (S k).2) then normalizedStringForce p S ρ a k else 0
    have ht_sym : ∀ i j, t j i = t i j := fun i j ↦ by
      simp only [t, Sym2.eq_swap]
    have ht_val : ∀ k : Fin σ, t (S k).1 (S k).2 = normalizedStringForce p S ρ a k := by
      intro k
      dsimp only [t]
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'
        have hne_s : s((S k).1, (S k).2) ≠ s((S k').1, (S k').2) :=
          fun heq ↦ hk' (hSinj heq).symm
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne_s)]
      · intro hk_abs
        exact (hk_abs (Finset.mem_univ k)).elim
    have heq_stat : IsInStaticEquilibrium p S (normalizedRodForce p ρ a) t := by
      rw [isInStaticEquilibrium_iff_selfStressCovector_eq_zero p S hS hSinj
        (normalizedRodForce p ρ a) t ht_sym]
      have hrod_dens : ∀ r : Fin n,
          -rodForceDensity p (normalizedRodForce p ρ a) r = stressNormScalar ρ a * ρ r :=
        fun r ↦ by
          rw [rodForceDensity_def, normalizedRodForce_def,
            mul_div_cancel_right₀ _ (hrod_mod r).ne']
          ring
      have hstr_dens : ∀ k : Fin σ,
          stringForceDensity p t (S k).1 (S k).2 = stressNormScalar ρ a * a k := fun k ↦ by
        rw [stringForceDensity_def, ht_val k, normalizedStringForce_def,
          mul_div_cancel_right₀ _ (hstr_mod k).ne']
      simpa only [hrod_dens, hstr_dens] using hscaled
    exact ⟨t, ht_sym, ht_val, heq_stat⟩

/-! ### Non-degenerate 3D 3-rod, 10-string intended-domain witness -/

/-- Exact 3-rod, 6-endpoint configuration in $\mathbb{R}^3$ ($n = 3$, $\sigma = 10$, with the
signed $z = -1/2$ coordinate on rod 1 matching its intended 4-unit rod length). -/
noncomputable def threeRodTenStringConfig : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[(1 / 2 : ℝ), 0, -2],
    !₂[(1 / 2 : ℝ), 0, 2],
    !₂[0, -2, (-1 / 2 : ℝ)],
    !₂[0, 2, (-1 / 2 : ℝ)],
    !₂[2, (1 / 2 : ℝ), 0],
    !₂[-2, (1 / 2 : ℝ), 0]]

/-- Ten valid string endpoint pairs $(p_i, p_j)$ ($i < j$, distinct rods) of the 3-rod
10-string tensegrity ($\sigma = 10 = 5(3 - 1)$). -/
def threeRodTenStringPairs : Fin 10 → Fin 6 × Fin 6 :=
  ![(0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)]

private lemma rodEnd0_three_vals :
    rodEnd0 (0 : Fin 3) = 0 ∧ rodEnd0 (1 : Fin 3) = 2 ∧ rodEnd0 (2 : Fin 3) = 4 :=
  ⟨Fin.ext (by simp), Fin.ext (by simp), Fin.ext (by simp)⟩

private lemma rodEnd1_three_vals :
    rodEnd1 (0 : Fin 3) = 1 ∧ rodEnd1 (1 : Fin 3) = 3 ∧ rodEnd1 (2 : Fin 3) = 5 :=
  ⟨Fin.ext (by simp), Fin.ext (by simp), Fin.ext (by simp)⟩

/-- Every string pair in `threeRodTenStringPairs` joins endpoints on distinct rods with `i < j`. -/
theorem threeRodTenStringPairs_distinctRod (k : Fin 10) :
    IsDistinctRodPair (n := 3) (threeRodTenStringPairs k) := by
  fin_cases k <;> simp [isDistinctRodPair_iff, threeRodTenStringPairs, Fin.ext_iff, val_rodOfVertex]

/-- The 10 unordered string pairs in `threeRodTenStringPairs` are pairwise distinct. -/
theorem threeRodTenStringPairs_sym2_injective :
    Function.Injective fun k : Fin 10 ↦
      s((threeRodTenStringPairs k).1, (threeRodTenStringPairs k).2) := by
  intro k₁ k₂ h
  fin_cases k₁ <;> fin_cases k₂ <;>
    simp [threeRodTenStringPairs] at h ⊢

/-- The 6 endpoint positions of `threeRodTenStringConfig` are non-collinear in $\mathbb{R}^3$. -/
theorem not_collinear_threeRodTenStringConfig :
    ¬ Collinear ℝ (Set.range threeRodTenStringConfig) := by
  intro hcol
  rw [collinear_iff_of_mem (Set.mem_range_self (0 : Fin 6))] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨r₁, hr₁⟩ := hv (threeRodTenStringConfig 1) (Set.mem_range_self (1 : Fin 6))
  obtain ⟨r₂, hr₂⟩ := hv (threeRodTenStringConfig 2) (Set.mem_range_self (2 : Fin 6))
  have h1x := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) hr₁
  have h1z := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) hr₁
  have h2x := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) hr₂
  rw [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1x h1z h2x
  have hc00 : threeRodTenStringConfig 0 0 = 1 / 2 := by simp [threeRodTenStringConfig]
  have hc02 : threeRodTenStringConfig 0 2 = -2 := by simp [threeRodTenStringConfig]
  have hc10 : threeRodTenStringConfig 1 0 = 1 / 2 := by simp [threeRodTenStringConfig]
  have hc12 : threeRodTenStringConfig 1 2 = 2 := by simp [threeRodTenStringConfig]
  have hc20 : threeRodTenStringConfig 2 0 = 0 := by simp [threeRodTenStringConfig]
  rw [hc10, hc00] at h1x
  rw [hc12, hc02] at h1z
  rw [hc20, hc00] at h2x
  have hr1_ne : r₁ ≠ 0 := by intro h; rw [h] at h1z; norm_num at h1z
  have hv0 : v 0 = 0 := by
    have hmul : r₁ * v 0 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hr1_ne
  rw [hv0] at h2x
  norm_num at h2x

/-- Explicit self-stress covector identity on `threeRodTenStringConfig` and
`threeRodTenStringPairs` with rod coefficients `![-2184, -3003, -3003]` and strictly positive
string coefficients `![2184, 1848, 1344, 832, 2184, 1144, 819, 1573, 2541, 3003]`. -/
private theorem threeRodTenString_explicit_selfStress_eq_zero :
    ∑ r : Fin 3,
        (![(-2184 : ℝ), -3003, -3003] r) •
          edgeCovector (n := 3) threeRodTenStringConfig (rodEnd0 r) (rodEnd1 r) +
      ∑ k : Fin 10,
        (![(2184 : ℝ), 1848, 1344, 832, 2184, 1144, 819, 1573, 2541, 3003] k) •
          edgeCovector (n := 3) threeRodTenStringConfig
            (threeRodTenStringPairs k).1 (threeRodTenStringPairs k).2 = 0 := by
  refine LinearMap.ext fun δp ↦ ?_
  rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply, Fin.sum_univ_three]
  simp only [LinearMap.smul_apply, smul_eq_mul, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero, edgeCovector_apply, edgeVec_def,
    rodEnd0_three_vals.1, rodEnd0_three_vals.2.1, rodEnd0_three_vals.2.2,
    rodEnd1_three_vals.1, rodEnd1_three_vals.2.1, rodEnd1_three_vals.2.2,
    threeRodTenStringConfig, threeRodTenStringPairs, PiLp.inner_apply, PiLp.sub_apply,
    Real.inner_apply]
  norm_num
  ring

private lemma threeRodTenString_ker_eq_zero (δ' : Fin 6 → EuclideanSpace ℝ (Fin 3))
    (hδ'0 : δ' 0 = 0) (hδ'10 : δ' 1 0 = 0) (hδ'11 : δ' 1 1 = 0) (hδ'20 : δ' 2 0 = 0)
    (hδ'rod : ∀ r : Fin 3, edgeCovector threeRodTenStringConfig (rodEnd0 r) (rodEnd1 r) δ' = 0)
    (hδ'str : ∀ k : Fin 10,
      edgeCovector (n := 3) threeRodTenStringConfig
        (threeRodTenStringPairs k).1 (threeRodTenStringPairs k).2 δ' = 0) :
    δ' = 0 := by
  have hδ'0_0 : δ' 0 0 = 0 := by simp [hδ'0]
  have hδ'0_1 : δ' 0 1 = 0 := by simp [hδ'0]
  have hδ'0_2 : δ' 0 2 = 0 := by simp [hδ'0]
  have hr0 := hδ'rod 0
  have hr1 := hδ'rod 1
  have hr2 := hδ'rod 2
  have hs0 := hδ'str 0
  have hs1 := hδ'str 1
  have hs2 := hδ'str 2
  have hs3 := hδ'str 3
  have hs4 := hδ'str 4
  have hs5 := hδ'str 5
  have hs6 := hδ'str 6
  have hs7 := hδ'str 7
  have hs8 := hδ'str 8
  simp only [edgeCovector_apply, edgeVec_def, threeRodTenStringConfig, threeRodTenStringPairs,
    rodEnd0_three_vals.1, rodEnd0_three_vals.2.1, rodEnd0_three_vals.2.2,
    rodEnd1_three_vals.1, rodEnd1_three_vals.2.1, rodEnd1_three_vals.2.2,
    PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply, hδ'0_0, hδ'0_1, hδ'0_2, hδ'10,
    hδ'11, hδ'20] at hr0 hr1 hr2 hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8
  norm_num at hr0 hr1 hr2 hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8
  have hδ'12 : δ' 1 2 = 0 := by linarith [hr0]
  have hδ'21 : δ' 2 1 = 0 := by linarith [hs0, hs3, hδ'12]
  have hδ'22 : δ' 2 2 = 0 := by linarith [hs0, hδ'21]
  have hδ'31 : δ' 3 1 = 0 := by linarith [hr1, hδ'21]
  have hδ'42 : δ' 4 2 = 0 := by linarith [hs2, hs4, hδ'12]
  have hδ'40 : δ' 4 0 = 0 := by linarith [hs2, hs6, hδ'21, hδ'22, hδ'42]
  have hδ'41 : δ' 4 1 = 0 := by linarith [hs2, hδ'40, hδ'42]
  have hδ'32 : δ' 3 2 = 0 := by linarith [hs1, hs8, hδ'31, hδ'40, hδ'41, hδ'42]
  have hδ'30 : δ' 3 0 = 0 := by linarith [hs1, hδ'31, hδ'32]
  have hδ'50 : δ' 5 0 = 0 := by linarith [hr2, hδ'40]
  have hδ'51 : δ' 5 1 = 0 := by linarith [hs5, hs7, hδ'12, hδ'21, hδ'22, hδ'50]
  have hδ'52 : δ' 5 2 = 0 := by linarith [hs5, hδ'12, hδ'50, hδ'51]
  ext i c
  fin_cases i <;> fin_cases c <;> simp only [Pi.zero_apply, PiLp.zero_apply]
  · exact hδ'0_0
  · exact hδ'0_1
  · exact hδ'0_2
  · exact hδ'10
  · exact hδ'11
  · exact hδ'12
  · exact hδ'20
  · exact hδ'21
  · exact hδ'22
  · exact hδ'30
  · exact hδ'31
  · exact hδ'32
  · exact hδ'40
  · exact hδ'41
  · exact hδ'42
  · exact hδ'50
  · exact hδ'51
  · exact hδ'52

/-- The 3-rod, 10-string benchmark configuration satisfies Condition (a) (`HasFullConstraintRank`)
and Condition (b) (`HasPositiveStringSelfStress`), witnessing non-vacuity of
`IsLinearizationStable` at the minimal threshold $\sigma = 5(n - 1) = 10$. -/
theorem isLinearizationStable_threeRodTenString :
    IsLinearizationStable (n := 3) (σ := 10) threeRodTenStringConfig threeRodTenStringPairs := by
  refine ⟨?_, ?_⟩
  · refine hasFullConstraintRank_of_ker_le_trivialFlexSubmodule fun δp hrod hstr ↦ ?_
    let p0 := threeRodTenStringConfig 0
    let u0 := δp 0
    let q1 : ℝ := (δp 1 0 - δp 0 0) / 4
    let q2 : ℝ := -(δp 1 1 - δp 0 1) / 4
    let q3 : ℝ := ((δp 2 0 - δp 0 0) - q1 * (3 / 2)) / 2
    let A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun x ↦
          !₂[q1 * x 2 - q3 * x 1, q3 * x 0 - q2 * x 2, q2 * x 1 - q1 * x 0]
        map_add' := fun x y ↦ by ext c; fin_cases c <;> simp <;> ring
        map_smul' := fun r x ↦ by ext c; fin_cases c <;> simp <;> ring }
    have hAskew : EuclideanGeometry.IsSkewSymmetricLinearMap A := fun x y ↦ by
      simp [A, PiLp.inner_apply, Fin.sum_univ_three]
      ring
    let v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ A x + (u0 - A p0)
    have hv_rig : EuclideanGeometry.IsInfinitesimalRigidMotion v :=
      EuclideanGeometry.isInfinitesimalRigidMotion_of_skewSymmetric_add_const hAskew (u0 - A p0)
    let δ' : Fin 6 → EuclideanSpace ℝ (Fin 3) := fun i ↦ δp i - v (threeRodTenStringConfig i)
    have hv_mem : (v ∘ threeRodTenStringConfig) ∈
        EuclideanGeometry.trivialFlexSubmodule threeRodTenStringConfig :=
      ⟨v, hv_rig, rfl⟩
    have hδ'rod : ∀ r : Fin 3,
        edgeCovector threeRodTenStringConfig (rodEnd0 r) (rodEnd1 r) δ' = 0 := fun r ↦ by
      have hsub_eq : δ' = δp - (v ∘ threeRodTenStringConfig) := rfl
      rw [hsub_eq, map_sub, hrod r,
        edgeCovector_eq_zero_of_mem_trivialFlexSubmodule hv_mem, sub_zero]
    have hδ'str : ∀ k : Fin 10,
        edgeCovector (n := 3) threeRodTenStringConfig
          (threeRodTenStringPairs k).1 (threeRodTenStringPairs k).2 δ' = 0 := fun k ↦ by
      have hsub_eq : δ' = δp - (v ∘ threeRodTenStringConfig) := rfl
      rw [hsub_eq, map_sub, hstr k,
        edgeCovector_eq_zero_of_mem_trivialFlexSubmodule hv_mem, sub_zero]
    have hδ'0 : δ' 0 = 0 := by
      ext c; fin_cases c <;> simp [δ', v, u0, p0]
    have hδ'10 : δ' 1 0 = 0 := by
      simp [δ', v, A, p0, u0, q1, threeRodTenStringConfig]; ring
    have hδ'11 : δ' 1 1 = 0 := by
      simp [δ', v, A, p0, u0, q2, threeRodTenStringConfig]; ring
    have hδ'20 : δ' 2 0 = 0 := by
      simp [δ', v, A, p0, u0, q3, q1, threeRodTenStringConfig]; ring
    have hδ'zero : δ' = 0 :=
      threeRodTenString_ker_eq_zero δ' hδ'0 hδ'10 hδ'11 hδ'20 hδ'rod hδ'str
    refine ⟨v, hv_rig, ?_⟩
    ext i c
    have hi := congrArg (fun f : Fin 6 → EuclideanSpace ℝ (Fin 3) ↦ f i c) hδ'zero
    simp only [δ', PiLp.sub_apply, Pi.zero_apply, PiLp.zero_apply, sub_eq_zero] at hi
    exact hi.symm
  · refine ⟨![(-2184 : ℝ), -3003, -3003],
      ![(2184 : ℝ), 1848, 1344, 832, 2184, 1144, 819, 1573, 2541, 3003],
      fun k ↦ by fin_cases k <;> norm_num, threeRodTenString_explicit_selfStress_eq_zero⟩

/-- Explicit rod-sign verification on the 3-rod, 10-string tensegrity: for every self-stress
$(\rho, a)$ with strictly positive string weights $a_k > 0$, all three rod covector coefficients
are strictly negative ($\rho_0, \rho_1, \rho_2 < 0$), whereas the corresponding static-equilibrium
compressive rod forces $c_r = (-\rho_r) \|\mathbf{v}_{2r,2r+1}\|$ are strictly positive ($c_r > 0$)
and balance strictly positive string tensions in static equilibrium. -/
theorem threeRodTenString_rod_selfStress_neg {ρ : Fin 3 → ℝ} {a : Fin 10 → ℝ}
    (ha_pos : ∀ k : Fin 10, 0 < a k)
    (hself : ∑ r : Fin 3,
        ρ r • edgeCovector (n := 3) threeRodTenStringConfig (rodEnd0 r) (rodEnd1 r) +
      ∑ k : Fin 10,
        a k • edgeCovector (n := 3) threeRodTenStringConfig
          (threeRodTenStringPairs k).1 (threeRodTenStringPairs k).2 = 0) :
    (ρ 0 < 0 ∧ ρ 1 < 0 ∧ ρ 2 < 0) ∧
      (∀ r : Fin 3,
        0 < (-ρ r) * edgeModulus threeRodTenStringConfig (rodEnd0 r) (rodEnd1 r)) ∧
      ∃ t : Fin 6 → Fin 6 → ℝ, (∀ i j, t j i = t i j) ∧
        (∀ k : Fin 10, 0 < t (threeRodTenStringPairs k).1 (threeRodTenStringPairs k).2) ∧
        IsInStaticEquilibrium (n := 3) threeRodTenStringConfig threeRodTenStringPairs
          (fun r ↦ (-ρ r) * edgeModulus threeRodTenStringConfig (rodEnd0 r) (rodEnd1 r)) t := by
  have hne₀ : (![(-2184 : ℝ), -3003, -3003] : Fin 3 → ℝ) ≠ 0 ∨
      (![(2184 : ℝ), 1848, 1344, 832, 2184, 1144, 819, 1573, 2541, 3003] : Fin 10 → ℝ) ≠ 0 :=
    Or.inl fun h ↦ by
      have h0 := congrFun h 0
      norm_num at h0
  obtain ⟨s, hρs, has⟩ := selfStress_unique_up_to_scalar (n := 3) (σ := 10)
    (p := threeRodTenStringConfig) (S := threeRodTenStringPairs)
    not_collinear_threeRodTenStringConfig isLinearizationStable_threeRodTenString.1
    rfl (ρ := ![(-2184 : ℝ), -3003, -3003])
    (a := ![(2184 : ℝ), 1848, 1344, 832, 2184, 1144, 819, 1573, 2541, 3003])
    hne₀ threeRodTenString_explicit_selfStress_eq_zero hself
  have hs_pos : 0 < s := by
    have ha0 : a 0 = s * 2184 := by
      have h := congrFun has 0
      simpa using h
    have ha0_pos : 0 < a 0 := ha_pos 0
    nlinarith
  have hρ0 : ρ 0 < 0 := by
    have h := congrFun hρs 0
    change ρ 0 = s * (-2184) at h
    nlinarith
  have hρ1 : ρ 1 < 0 := by
    have h := congrFun hρs 1
    change ρ 1 = s * (-3003) at h
    nlinarith
  have hρ2 : ρ 2 < 0 := by
    have h := congrFun hρs 2
    change ρ 2 = s * (-3003) at h
    nlinarith
  have hp_inj : ∀ i j : Fin 6, i ≠ j →
      threeRodTenStringConfig i ≠ threeRodTenStringConfig j := by
    let key : EuclideanSpace ℝ (Fin 3) → ℝ := fun u ↦ 2 * u 0 + 6 * u 1 + 18 * u 2
    let codes : Fin 6 → ℤ := ![-35, 37, -21, 3, 7, -1]
    have hkey : ∀ i : Fin 6, key (threeRodTenStringConfig i) = (codes i : ℝ) := by
      intro i
      fin_cases i <;>
        · dsimp only [key, codes]
          norm_num [threeRodTenStringConfig]
    have hcodes : Function.Injective codes := by decide
    intro i j hij heq
    apply hij
    apply hcodes
    apply Int.cast_injective (α := ℝ)
    rw [← hkey i, ← hkey j, heq]
  have hrod_mod_pos : ∀ r : Fin 3,
      0 < edgeModulus threeRodTenStringConfig (rodEnd0 r) (rodEnd1 r) := fun r ↦ by
    rw [edgeModulus_pos_iff]
    exact hp_inj _ _ (rodEnd0_ne_rodEnd1 r r)
  have hc_pos : ∀ r : Fin 3,
      0 < (-ρ r) * edgeModulus threeRodTenStringConfig (rodEnd0 r) (rodEnd1 r) := fun r ↦ by
    have hneg : 0 < -ρ r := neg_pos.mpr (by fin_cases r <;> assumption)
    exact mul_pos hneg (hrod_mod_pos r)
  have hstr_mod_pos : ∀ k : Fin 10,
      0 < edgeModulus (n := 3) threeRodTenStringConfig
        (threeRodTenStringPairs k).1 (threeRodTenStringPairs k).2 := fun k ↦ by
    rw [edgeModulus_pos_iff]
    exact hp_inj _ _ (threeRodTenStringPairs_distinctRod k).ne
  classical
  let t : Fin 6 → Fin 6 → ℝ := fun i j ↦
    ∑ k : Fin 10,
      if s(i, j) = s((threeRodTenStringPairs k).1, (threeRodTenStringPairs k).2) then
        a k * edgeModulus (n := 3) threeRodTenStringConfig
          (threeRodTenStringPairs k).1 (threeRodTenStringPairs k).2
      else 0
  have ht_sym : ∀ i j, t j i = t i j := fun i j ↦ by
    simp only [t, Sym2.eq_swap]
  have ht_val : ∀ k : Fin 10,
      t (threeRodTenStringPairs k).1 (threeRodTenStringPairs k).2 =
        a k * edgeModulus (n := 3) threeRodTenStringConfig
          (threeRodTenStringPairs k).1 (threeRodTenStringPairs k).2 := by
    intro k
    dsimp only [t]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      have hne : s((threeRodTenStringPairs k).1, (threeRodTenStringPairs k).2) ≠
          s((threeRodTenStringPairs k').1, (threeRodTenStringPairs k').2) :=
        fun heq ↦ hk' (threeRodTenStringPairs_sym2_injective heq).symm
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
    · intro hk_abs
      exact (hk_abs (Finset.mem_univ k)).elim
  have ht_pos : ∀ k : Fin 10,
      0 < t (threeRodTenStringPairs k).1 (threeRodTenStringPairs k).2 := fun k ↦ by
    rw [ht_val k]
    exact mul_pos (ha_pos k) (hstr_mod_pos k)
  have heq_stat : IsInStaticEquilibrium (n := 3) threeRodTenStringConfig threeRodTenStringPairs
      (fun r ↦ (-ρ r) * edgeModulus threeRodTenStringConfig (rodEnd0 r) (rodEnd1 r)) t := by
    rw [isInStaticEquilibrium_iff_selfStressCovector_eq_zero (n := 3) threeRodTenStringConfig
      threeRodTenStringPairs threeRodTenStringPairs_distinctRod
      threeRodTenStringPairs_sym2_injective _ t ht_sym]
    have hrod_dens : ∀ r : Fin 3,
        -rodForceDensity threeRodTenStringConfig
          (fun r ↦ (-ρ r) * edgeModulus threeRodTenStringConfig (rodEnd0 r) (rodEnd1 r)) r =
          ρ r := fun r ↦ by
      rw [rodForceDensity_def, mul_div_cancel_right₀ _ (hrod_mod_pos r).ne', neg_neg]
    have hstr_dens : ∀ k : Fin 10,
        stringForceDensity (n := 3) threeRodTenStringConfig t
          (threeRodTenStringPairs k).1 (threeRodTenStringPairs k).2 = a k := fun k ↦ by
      rw [stringForceDensity_def, ht_val k, mul_div_cancel_right₀ _ (hstr_mod_pos k).ne']
    simpa only [hrod_dens, hstr_dens] using hself
  exact ⟨⟨hρ0, hρ1, hρ2⟩, hc_pos, ⟨t, ht_sym, ht_pos, heq_stat⟩⟩

end Papers.arxiv_2101_09616
