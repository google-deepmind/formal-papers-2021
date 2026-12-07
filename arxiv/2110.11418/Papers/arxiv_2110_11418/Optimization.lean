module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohit Agrawal, Kapil Ahuja, Marc C.
   Steinbach, Thomas Wick, "SABMIS: Sparse approximation based blind multi-image steganography
   scheme", arXiv:2110.11418, https://arxiv.org/abs/2110.11418. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.SparseRegression
public import Papers.arxiv_2110_11418.Embedding

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Overdetermined $\ell_1$-Minimization and LASSO Relaxation for SABMIS

Formalizes the stego-image reconstruction optimization problem of Section 2.2
(`Subsec:L1SABMIS_StegoImageConstruction`, Equations (4a)–(4b), L335–350) of `arXiv:2110.11418`:

1. **Equality-constrained $\ell_1$-minimization (Equation (4b))**: existence of a minimizer
   whenever `Φ s = y'` is feasible, uniqueness when `Φ` has full column rank, the general
   overdetermined infeasibility theorem (`p₂ < p₃ → ∃ y', ∀ s, Φ s ≠ y'`), and a concrete
   column-normalized SABMIS counterexample at the paper's exact experimental dimensions showing
   that Algorithm 1 maps feasible cover measurements outside `range Φ`.
2. **LASSO relaxation (Section 2.2, L349)**: unnormalized LASSO objective bridged 1:1 to
   `PaperLib.Statistics.HighDimensional.SparseRegression` (`Matrix.IsLassoMinimizer`), proving
   unconditional global minimizer existence for every `λ > 0` and uniqueness for full-column-rank
   `Φ`.

ADMM convergence for this LASSO formulation is developed in
`Papers.«arxiv-2110.11418».ADMM`.

## Main definitions

- `IsL1ConstrainedMinimizer`: equality-constrained $\ell_1$-minimization (Equation (4b)).
- `unnormalizedLassoObj`, `IsUnnormalizedLassoMinimizer`: LASSO relaxation of Equation (4b).

## Main results

- `exists_l1ConstrainedMinimizer_of_feasible`, `isL1ConstrainedMinimizer_unique_of_injective`
- `exists_infeasible_of_overdetermined`, `sabmis_eq4b_infeasible_witness`
- `isUnnormalizedLassoMinimizer_iff_paperLib`, `exists_unnormalizedLassoMinimizer`,
  `unique_unnormalizedLassoMinimizer_of_injective`
-/

public section

namespace Papers.arxiv_2110_11418

open scoped Matrix

section Helpers

/-- Vector $\ell_1$-norm `∑ j, |v j|`. -/
@[expose]
def vecL1Norm {J : Type*} [Fintype J] (v : J → ℝ) : ℝ :=
  ∑ j : J, |v j|

/-- Vector squared $\ell_2$-norm `∑ j, (v j) ^ 2`. -/
@[expose]
def vecL2NormSq {J : Type*} [Fintype J] (v : J → ℝ) : ℝ :=
  ∑ j : J, (v j) ^ 2

theorem vecL1Norm_def {J : Type*} [Fintype J] (v : J → ℝ) :
    vecL1Norm v = ∑ j : J, |v j| := rfl

theorem vecL2NormSq_def {J : Type*} [Fintype J] (v : J → ℝ) :
    vecL2NormSq v = ∑ j : J, (v j) ^ 2 := rfl

private lemma vecL1Norm_nonneg {J : Type*} [Fintype J] (v : J → ℝ) :
    0 ≤ vecL1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp]
private lemma vecL1Norm_zero {J : Type*} [Fintype J] :
    vecL1Norm (0 : J → ℝ) = 0 := by
  simp [vecL1Norm]

theorem vecL1Norm_smul {J : Type*} [Fintype J] (c : ℝ) (v : J → ℝ) :
    vecL1Norm (c • v) = |c| * vecL1Norm v := by
  simp only [vecL1Norm, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

theorem vecL1Norm_add_le {J : Type*} [Fintype J] (u v : J → ℝ) :
    vecL1Norm (u + v) ≤ vecL1Norm u + vecL1Norm v := by
  simp only [vecL1Norm, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ abs_add_le (u j) (v j)

private lemma abs_le_vecL1Norm {J : Type*} [Fintype J] (v : J → ℝ) (j : J) :
    |v j| ≤ vecL1Norm v := by
  rw [vecL1Norm_def]
  exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (v i)) (Finset.mem_univ j)

private lemma pi_norm_le_vecL1Norm {J : Type*} [Fintype J] (v : J → ℝ) :
    ‖v‖ ≤ vecL1Norm v := by
  rw [pi_norm_le_iff_of_nonneg (vecL1Norm_nonneg v)]
  intro j
  simpa [Real.norm_eq_abs] using abs_le_vecL1Norm v j

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_vecL1Norm {J : Type*} [Fintype J] :
    Continuous (vecL1Norm (J := J)) := by
  classical
  have hfun : (vecL1Norm (J := J)) = fun v ↦ ∑ j : J, |v j| := by
    funext v; exact vecL1Norm_def v
  rw [hfun]
  exact continuous_sum_finset _ _ fun j _ ↦ (continuous_apply j).abs

private lemma continuous_vecL2NormSq {J : Type*} [Fintype J] :
    Continuous (vecL2NormSq (J := J)) := by
  classical
  have hfun : (vecL2NormSq (J := J)) = fun v ↦ ∑ j : J, (v j) ^ 2 := by
    funext v; exact vecL2NormSq_def v
  rw [hfun]
  exact continuous_sum_finset _ _ fun j _ ↦ (continuous_apply j).pow 2

private lemma continuous_mulVec {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (fun s : Fin n → ℝ ↦ Φ *ᵥ s) := by
  refine continuous_pi fun i ↦ ?_
  have hrow : (fun s : Fin n → ℝ ↦ (Φ *ᵥ s) i) = fun s ↦ ∑ j : Fin n, Φ i j * s j := by
    funext s; rfl
  rw [hrow]
  exact continuous_sum_finset _ _ fun j _ ↦ continuous_const.mul (continuous_apply j)

private lemma vecL2NormSq_nonneg {J : Type*} [Fintype J] (v : J → ℝ) :
    0 ≤ vecL2NormSq v := by
  rw [vecL2NormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma vecL2NormSq_eq_zero_iff {J : Type*} [Fintype J] {v : J → ℝ} :
    vecL2NormSq v = 0 ↔ v = 0 := by
  rw [vecL2NormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h
    funext j
    exact sq_eq_zero_iff.mp (h j (Finset.mem_univ j))
  · intro h j _
    simp [h]

end Helpers

section OverdeterminedBasisPursuit

variable {p₂ p₃ : ℕ}

/-- Equality-constrained $\ell_1$-minimization predicate (Section 2.2, Equation (4b),
`eq:stego reconstruction SABMIS_eq2`): `s` minimizes `‖s‖₁` subject to `Φ *ᵥ s = y`. -/
@[expose]
def IsL1ConstrainedMinimizer (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ)
    (s : Fin p₂ → ℝ) : Prop :=
  Φ *ᵥ s = y ∧ ∀ u : Fin p₂ → ℝ, Φ *ᵥ u = y → vecL1Norm s ≤ vecL1Norm u

/-- Characterization of `IsL1ConstrainedMinimizer`. -/
theorem isL1ConstrainedMinimizer_iff (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ)
    (s : Fin p₂ → ℝ) :
    IsL1ConstrainedMinimizer Φ y s ↔
      Φ *ᵥ s = y ∧ ∀ u : Fin p₂ → ℝ, Φ *ᵥ u = y → vecL1Norm s ≤ vecL1Norm u := by
  rfl

/-- Whenever `Φ` has full column rank (`Function.Injective Φ.mulVec`), any feasible vector
`Φ *ᵥ s = y` is the unique feasible point and hence the unique Equation (4b) minimizer. -/
theorem isL1ConstrainedMinimizer_unique_of_injective {Φ : Matrix (Fin p₃) (Fin p₂) ℝ}
    (hΦ : Function.Injective Φ.mulVec) {y : Fin p₃ → ℝ} {s : Fin p₂ → ℝ} (hfeas : Φ *ᵥ s = y) :
    IsL1ConstrainedMinimizer Φ y s ∧ ∀ u, IsL1ConstrainedMinimizer Φ y u → u = s := by
  refine ⟨⟨hfeas, fun u hu ↦ by rw [hΦ (hu.trans hfeas.symm)]⟩, ?_⟩
  intro u hu
  exact hΦ (hu.1.trans hfeas.symm)

/-- Whenever the linear constraint `Φ *ᵥ s = y` is feasible, the Equation (4b) $\ell_1$-minimization
problem admits a global minimizer. -/
theorem exists_l1ConstrainedMinimizer_of_feasible (Φ : Matrix (Fin p₃) (Fin p₂) ℝ)
    (y : Fin p₃ → ℝ) (hfeas : ∃ s₀ : Fin p₂ → ℝ, Φ *ᵥ s₀ = y) :
    ∃ s : Fin p₂ → ℝ, IsL1ConstrainedMinimizer Φ y s := by
  obtain ⟨s₀, hs₀⟩ := hfeas
  let K : Set (Fin p₂ → ℝ) :=
    {u | Φ *ᵥ u = y ∧ vecL1Norm u ≤ vecL1Norm s₀}
  have hK_ne : K.Nonempty := ⟨s₀, hs₀, le_rfl⟩
  have hK_closed : IsClosed K :=
    IsClosed.inter (isClosed_eq (continuous_mulVec Φ) continuous_const)
      (isClosed_le continuous_vecL1Norm continuous_const)
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨vecL1Norm s₀, fun u hu ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_vecL1Norm u).trans hu.2
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  obtain ⟨s, hsK, hsMin⟩ :=
    hK_compact.exists_isMinOn hK_ne continuous_vecL1Norm.continuousOn
  refine ⟨s, hsK.1, fun u hu ↦ ?_⟩
  by_cases hle : vecL1Norm u ≤ vecL1Norm s₀
  · exact hsMin ⟨hu, hle⟩
  · push Not at hle
    exact hsK.2.trans hle.le

/-- **Overdetermined Infeasibility Theorem (Section 2.2, Equation (4b))**: whenever the measurement
system is overdetermined (`p₂ < p₃`, as required by Section 2.1 L244), for *every* measurement
matrix `Φ ∈ ℝ^(p₃ × p₂)` there exists a modified measurement vector `y' ∈ ℝ^p₃` for which the exact
equality constraint `Φ *ᵥ s = y'` is infeasible (so Equation (4b) has no solution). -/
theorem exists_infeasible_of_overdetermined (h : p₂ < p₃) (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) :
    ∃ y' : Fin p₃ → ℝ, (∀ s : Fin p₂ → ℝ, Φ *ᵥ s ≠ y') ∧
      ∀ s : Fin p₂ → ℝ, ¬ IsL1ConstrainedMinimizer Φ y' s := by
  have hrank :
      Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin Φ)) <
        Module.finrank ℝ (Fin p₃ → ℝ) := by
    calc
      Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin Φ))
          ≤ Module.finrank ℝ (Fin p₂ → ℝ) := LinearMap.finrank_range_le _
      _ = p₂ := by simp
      _ < p₃ := h
      _ = Module.finrank ℝ (Fin p₃ → ℝ) := by simp
  have hne_top : LinearMap.range (Matrix.mulVecLin Φ) ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top] at hrank
    exact lt_irrefl _ hrank
  obtain ⟨y', hy'⟩ : ∃ y' : Fin p₃ → ℝ, y' ∉ LinearMap.range (Matrix.mulVecLin Φ) := by
    by_contra hall
    push Not at hall
    exact hne_top (Submodule.eq_top_iff'.mpr hall)
  refine ⟨y', ?_, ?_⟩
  · intro s hs
    exact hy' ⟨s, hs⟩
  · intro s hs
    exact hy' ⟨s, hs.1⟩

/-- **Formalization Note Counterexample (Equation (4b) Overdetermined Infeasibility in SABMIS)**:
at the paper's exact experimental parameters (`b = l = 8`, `p₁ = p₂ = 32`, `p₃ = 1600`, `p₄ = 32`,
`c = 6`, `α = 0.01`, `β = 0.1`, `γ = 1`), there exist a column-normalized full-column-rank
measurement matrix `Φ`, a cover block `x`, and a nonzero secret block `z` such that the Algorithm 1
modified measurement vector `y'_v` leaves `range Φ`, rendering Equation (4b) infeasible and
mathematically necessitating the LASSO relaxation of Section 2.2 (L349). -/
theorem sabmis_eq4b_infeasible_witness :
    ∃ (Φ : Matrix (Fin paperExperimentalConfig.p₃) (Fin 32) ℝ)
      (x z : Matrix (Fin 8) (Fin 8) ℝ),
      paperExperimentalConfig.p₃ = 1600 ∧
      IsColNormalized Φ ∧ Function.Injective Φ.mulVec ∧ z ≠ 0 ∧
      ∀ s : Fin 32 → ℝ,
        Φ *ᵥ s ≠ splitVecRight
          (sabmisModifiedMeasurements paperExperimentalConfig (p₂ := 32) (b := 8) (l := 8)
            (by rw [paperExperimentalConfig_p₁])
            (by rw [paperExperimentalConfig_p₄]; omega)
            Φ x z) := by
  let Φ : Matrix (Fin paperExperimentalConfig.p₃) (Fin 32) ℝ :=
    Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  let x : Matrix (Fin 8) (Fin 8) ℝ := 0
  let e6 : Fin 64 → ℝ := fun idx ↦ if idx.val = 6 then 1 else 0
  let z : Matrix (Fin 8) (Fin 8) ℝ := idct2D (invZigZagVec e6)
  refine ⟨Φ, x, z, paperExperimentalConfig_p₃, ?_, ?_, ?_, ?_⟩
  · rw [isColNormalized_iff]
    intro j
    have hj : j.val < paperExperimentalConfig.p₃ := by
      rw [paperExperimentalConfig_p₃]; omega
    calc
      ∑ i : Fin paperExperimentalConfig.p₃, (Φ i j) ^ 2
          = ∑ i : Fin paperExperimentalConfig.p₃, if i = ⟨j.val, hj⟩ then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases h : i.val = j.val
            · have hi : i = ⟨j.val, hj⟩ := Fin.ext h
              simp [Φ, hi]
            · have hi : i ≠ ⟨j.val, hj⟩ := fun heq ↦ h (congrArg Fin.val heq)
              simp [Φ, h, hi]
      _ = 1 := by simp
  · intro s₁ s₂ h
    funext j
    have hj : j.val < paperExperimentalConfig.p₃ := by
      rw [paperExperimentalConfig_p₃]; omega
    have hrow := congrFun h ⟨j.val, hj⟩
    have evalΦ : ∀ s : Fin 32 → ℝ, (Φ *ᵥ s) ⟨j.val, hj⟩ = s j := by
      intro s
      simp only [Matrix.mulVec, dotProduct, Φ, Matrix.of_apply]
      calc
        ∑ k : Fin 32, (if j.val = k.val then (1 : ℝ) else 0) * s k
            = ∑ k : Fin 32, if k = j then s k else 0 := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              by_cases hkj : k = j
              · subst hkj; simp
              · have hne : j.val ≠ k.val := fun hv ↦ hkj (Fin.ext hv.symm)
                simp [hkj, hne]
        _ = s j := by simp
    rwa [evalΦ s₁, evalΦ s₂] at hrow
  · intro hz
    have hzz : zigZagVec (dct2D z) ⟨6, by omega⟩ = 1 := by
      simp [z, e6]
    rw [hz, dct2D_zero, zigZagVec_zero] at hzz
    norm_num at hzz
  · intro s hs
    let i32 : Fin paperExperimentalConfig.p₃ :=
      ⟨32, by rw [paperExperimentalConfig_p₃]; omega⟩
    have h32 := congrFun hs i32
    have hlhs : (Φ *ᵥ s) i32 = 0 := by
      simp only [Matrix.mulVec, dotProduct, Φ, Matrix.of_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : i32.val ≠ k.val := by dsimp [i32]; omega
      simp [hne]
    have hzz : zigZagVec (dct2D z) = e6 := by
      simp [z]
    have hy0 : projectMeasurements Φ
        (coverBlockToSparse paperExperimentalConfig (p₂ := 32) (b := 8)
          (by rw [paperExperimentalConfig_p₁]) x) = 0 := by
      simp only [x, coverBlockToSparse_zero, projectMeasurements_zero]
    have hrhs :
        splitVecRight
            (sabmisModifiedMeasurements paperExperimentalConfig (p₂ := 32) (b := 8) (l := 8)
              (by rw [paperExperimentalConfig_p₁])
              (by rw [paperExperimentalConfig_p₄]; omega)
              Φ x z) i32 = 1 := by
      rw [splitVecRight_eq_natAdd, sabmisModifiedMeasurements_eq, hy0, hzz]
      have hreg := embedBlock_region3 paperExperimentalConfig (lSq := 64)
        (by rw [paperExperimentalConfig_p₄]; omega) 0 e6 (m := 6)
        (by rw [paperExperimentalConfig_c]) (by rw [paperExperimentalConfig_p₄]; omega)
      have hidx : Fin.natAdd paperExperimentalConfig.p₁ i32 =
          ⟨paperExperimentalConfig.p₁ + paperExperimentalConfig.p₄ -
            paperExperimentalConfig.c + 6, by
              rw [paperExperimentalConfig_p₁, paperExperimentalConfig_p₃,
                paperExperimentalConfig_p₄, paperExperimentalConfig_c]; omega⟩ := by
        ext
        dsimp [i32]
        rw [paperExperimentalConfig_p₁, paperExperimentalConfig_p₄, paperExperimentalConfig_c]
      rw [hidx, hreg]
      simp [paperExperimentalConfig_γ, e6]
    rw [hlhs, hrhs] at h32
    norm_num at h32

end OverdeterminedBasisPursuit

section LassoFormulation

variable {p₂ p₃ : ℕ}

/-- Unnormalized Boyd–Tibshirani LASSO objective for Section 2.2 (L349):
`L(s) = (1/2) ‖Φ s - y‖₂² + λ ‖s‖₁`. -/
@[expose]
noncomputable def unnormalizedLassoObj (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ)
    (lam : ℝ) (s : Fin p₂ → ℝ) : ℝ :=
  (1 / 2) * vecL2NormSq (Φ *ᵥ s - y) + lam * vecL1Norm s

/-- Explicit formula for `unnormalizedLassoObj`. -/
theorem unnormalizedLassoObj_eq (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ)
    (lam : ℝ) (s : Fin p₂ → ℝ) :
    unnormalizedLassoObj Φ y lam s =
      (1 / 2) * vecL2NormSq (Φ *ᵥ s - y) + lam * vecL1Norm s := by
  rfl

/-- Global minimizer predicate for `unnormalizedLassoObj`. -/
@[expose]
def IsUnnormalizedLassoMinimizer (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ)
    (lam : ℝ) (sHat : Fin p₂ → ℝ) : Prop :=
  ∀ s : Fin p₂ → ℝ, unnormalizedLassoObj Φ y lam sHat ≤ unnormalizedLassoObj Φ y lam s

/-- Characterization of `IsUnnormalizedLassoMinimizer`. -/
theorem isUnnormalizedLassoMinimizer_iff (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ)
    (lam : ℝ) (sHat : Fin p₂ → ℝ) :
    IsUnnormalizedLassoMinimizer Φ y lam sHat ↔
      ∀ s : Fin p₂ → ℝ, unnormalizedLassoObj Φ y lam sHat ≤ unnormalizedLassoObj Φ y lam s := by
  rfl

/-- Normalized LASSO objective `(1 / (2 * p₃)) * ‖y - Φ s‖₂² + λ * ‖s‖₁`. -/
@[expose]
noncomputable def lassoObjective (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ)
    (lam : ℝ) (s : Fin p₂ → ℝ) : ℝ :=
  (1 / (2 * (Fintype.card (Fin p₃) : ℝ))) * ∑ i : Fin p₃, (y i - (Φ *ᵥ s) i) ^ 2 +
    lam * ∑ j : Fin p₂, |s j|

/-- Explicit formula for `lassoObjective`. -/
theorem lassoObjective_def (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ)
    (lam : ℝ) (s : Fin p₂ → ℝ) :
    lassoObjective Φ y lam s =
      (1 / (2 * (Fintype.card (Fin p₃) : ℝ))) * ∑ i : Fin p₃, (y i - (Φ *ᵥ s) i) ^ 2 +
        lam * ∑ j : Fin p₂, |s j| := rfl

/-- Global minimizer predicate for `lassoObjective`. -/
@[expose]
def IsLassoMinimizer (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ)
    (lam : ℝ) (sHat : Fin p₂ → ℝ) : Prop :=
  ∀ s : Fin p₂ → ℝ, lassoObjective Φ y lam sHat ≤ lassoObjective Φ y lam s

/-- Characterization of `IsLassoMinimizer`. -/
theorem isLassoMinimizer_iff (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ)
    (lam : ℝ) (sHat : Fin p₂ → ℝ) :
    IsLassoMinimizer Φ y lam sHat ↔
      ∀ s : Fin p₂ → ℝ, lassoObjective Φ y lam sHat ≤ lassoObjective Φ y lam s := Iff.rfl

/-- Exact scaling bridge between `unnormalizedLassoObj` and `lassoObjective`. -/
theorem lassoObjective_eq_div_unnormalized {hp₃ : 0 < p₃}
    (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ) (lam : ℝ) (s : Fin p₂ → ℝ) :
    lassoObjective Φ y (lam / (p₃ : ℝ)) s =
      unnormalizedLassoObj Φ y lam s / (p₃ : ℝ) := by
  have hp3R : (0 : ℝ) < (p₃ : ℝ) := Nat.cast_pos.mpr hp₃
  rw [lassoObjective_def, unnormalizedLassoObj, vecL2NormSq_def, vecL1Norm_def]
  have hsq : ∑ i : Fin p₃, (y i - (Φ *ᵥ s) i) ^ 2 = ∑ i : Fin p₃, ((Φ *ᵥ s - y) i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.sub_apply]
    ring
  rw [hsq, Fintype.card_fin]
  field_simp [hp3R.ne']

/-- Exact equivalence between `IsUnnormalizedLassoMinimizer` and `IsLassoMinimizer`
(with scaled regularization `λ / p₃`). -/
theorem isUnnormalizedLassoMinimizer_iff_paperLib (hp₃ : 0 < p₃)
    (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ) (lam : ℝ) (sHat : Fin p₂ → ℝ) :
    IsUnnormalizedLassoMinimizer Φ y lam sHat ↔
      IsLassoMinimizer Φ y (lam / (p₃ : ℝ)) sHat := by
  have hp3R : (0 : ℝ) < (p₃ : ℝ) := Nat.cast_pos.mpr hp₃
  rw [isLassoMinimizer_iff]
  constructor
  · intro h s
    rw [lassoObjective_eq_div_unnormalized (hp₃ := hp₃),
      lassoObjective_eq_div_unnormalized (hp₃ := hp₃)]
    exact div_le_div_of_nonneg_right (h s) hp3R.le
  · intro h s
    have hs := h s
    rw [lassoObjective_eq_div_unnormalized (hp₃ := hp₃),
      lassoObjective_eq_div_unnormalized (hp₃ := hp₃)] at hs
    exact (div_le_div_iff_of_pos_right hp3R).mp hs

/-- Continuity of `unnormalizedLassoObj`. -/
theorem continuous_unnormalizedLassoObj (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ)
    (lam : ℝ) : Continuous (unnormalizedLassoObj Φ y lam) := by
  have hfun : unnormalizedLassoObj Φ y lam =
      fun s ↦ (1 / 2) * vecL2NormSq (Φ *ᵥ s - y) + lam * vecL1Norm s := rfl
  rw [hfun]
  exact (continuous_const.mul
    (continuous_vecL2NormSq.comp ((continuous_mulVec Φ).sub continuous_const))).add
    (continuous_const.mul continuous_vecL1Norm)

/-- **Unconditional LASSO Existence Theorem (Section 2.2, L349)**: for *every* matrix
`Φ ∈ ℝ^(p₃ × p₂)`, *every* measurement vector `y ∈ ℝ^p₃` (even when `Φ s = y` is infeasible),
and every regularization parameter `λ > 0`, `unnormalizedLassoObj Φ y lam` attains a global
minimizer. -/
theorem exists_unnormalizedLassoMinimizer (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ sHat : Fin p₂ → ℝ, IsUnnormalizedLassoMinimizer Φ y lam sHat := by
  let R : ℝ := unnormalizedLassoObj Φ y lam 0 / lam
  let K : Set (Fin p₂ → ℝ) := {s | vecL1Norm s ≤ R}
  have hR_nonneg : 0 ≤ R := by
    refine div_nonneg ?_ hlam.le
    simp only [unnormalizedLassoObj, vecL1Norm_zero, mul_zero, add_zero]
    exact mul_nonneg (by positivity) (vecL2NormSq_nonneg _)
  have hK_ne : K.Nonempty := ⟨0, by simp [K, vecL1Norm_zero, hR_nonneg]⟩
  have hK_closed : IsClosed K := isClosed_le continuous_vecL1Norm continuous_const
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R, fun s hs ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_vecL1Norm s).trans hs
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  obtain ⟨sHat, hsHatK, hsHatMin⟩ :=
    hK_compact.exists_isMinOn hK_ne (continuous_unnormalizedLassoObj Φ y lam).continuousOn
  refine ⟨sHat, fun s ↦ ?_⟩
  by_cases hsK : s ∈ K
  · exact hsHatMin hsK
  · have hlt : R < vecL1Norm s := lt_of_not_ge hsK
    have h0le : unnormalizedLassoObj Φ y lam 0 ≤ lam * vecL1Norm s := by
      have hmul := mul_lt_mul_of_pos_left hlt hlam
      have hcancel : lam * R = unnormalizedLassoObj Φ y lam 0 := by
        dsimp only [R]; field_simp [hlam.ne']
      linarith
    have hsHat_le0 : unnormalizedLassoObj Φ y lam sHat ≤ unnormalizedLassoObj Φ y lam 0 :=
      hsHatMin (by simp [K, vecL1Norm_zero, hR_nonneg])
    have hquad : 0 ≤ (1 / 2 : ℝ) * vecL2NormSq (Φ *ᵥ s - y) :=
      mul_nonneg (by positivity) (vecL2NormSq_nonneg _)
    have hobj : lam * vecL1Norm s ≤ unnormalizedLassoObj Φ y lam s := by
      simp only [unnormalizedLassoObj]; linarith
    exact hsHat_le0.trans (h0le.trans hobj)

/-- **LASSO Uniqueness for Full-Column-Rank `Φ`**: whenever `Φ.mulVec` is injective and `0 ≤ λ`,
the LASSO global minimizer is unique. -/
theorem unique_unnormalizedLassoMinimizer_of_injective {Φ : Matrix (Fin p₃) (Fin p₂) ℝ}
    (hΦ : Function.Injective Φ.mulVec) {y : Fin p₃ → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    {s₁ s₂ : Fin p₂ → ℝ} (h₁ : IsUnnormalizedLassoMinimizer Φ y lam s₁)
    (h₂ : IsUnnormalizedLassoMinimizer Φ y lam s₂) : s₁ = s₂ := by
  let mid : Fin p₂ → ℝ := (1 / 2 : ℝ) • (s₁ + s₂)
  have hmid_mul : Φ *ᵥ mid - y = (1 / 2 : ℝ) • ((Φ *ᵥ s₁ - y) + (Φ *ᵥ s₂ - y)) := by
    funext i
    simp only [mid, Matrix.mulVec_smul, Matrix.mulVec_add, Pi.sub_apply, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul]
    ring
  have hpar :
      vecL2NormSq (Φ *ᵥ mid - y) + (1 / 4 : ℝ) * vecL2NormSq (Φ *ᵥ (s₁ - s₂)) =
        (1 / 2 : ℝ) * vecL2NormSq (Φ *ᵥ s₁ - y) +
          (1 / 2 : ℝ) * vecL2NormSq (Φ *ᵥ s₂ - y) := by
    rw [hmid_mul]
    simp only [vecL2NormSq_def, Matrix.mulVec_sub, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hl1 :
      vecL1Norm mid ≤
        (1 / 2 : ℝ) * vecL1Norm s₁ + (1 / 2 : ℝ) * vecL1Norm s₂ := by
    calc
      vecL1Norm mid = |(1 / 2 : ℝ)| * vecL1Norm (s₁ + s₂) :=
        vecL1Norm_smul (1 / 2 : ℝ) (s₁ + s₂)
      _ = (1 / 2 : ℝ) * vecL1Norm (s₁ + s₂) := by norm_num
      _ ≤ (1 / 2 : ℝ) * (vecL1Norm s₁ + vecL1Norm s₂) :=
        mul_le_mul_of_nonneg_left (vecL1Norm_add_le s₁ s₂) (by positivity)
      _ = (1 / 2 : ℝ) * vecL1Norm s₁ + (1 / 2 : ℝ) * vecL1Norm s₂ := by ring
  have h12 : unnormalizedLassoObj Φ y lam s₁ = unnormalizedLassoObj Φ y lam s₂ :=
    le_antisymm (h₁ s₂) (h₂ s₁)
  have hgap :
      unnormalizedLassoObj Φ y lam mid + (1 / 8 : ℝ) * vecL2NormSq (Φ *ᵥ (s₁ - s₂)) ≤
        unnormalizedLassoObj Φ y lam s₁ := by
    have hlam_mul := mul_le_mul_of_nonneg_left hl1 hlam
    simp only [unnormalizedLassoObj] at h12 ⊢
    linarith
  have hmin : unnormalizedLassoObj Φ y lam s₁ ≤ unnormalizedLassoObj Φ y lam mid := h₁ mid
  have hle_zero : vecL2NormSq (Φ *ᵥ (s₁ - s₂)) ≤ 0 := by
    have h1 :
        unnormalizedLassoObj Φ y lam mid + (1 / 8 : ℝ) * vecL2NormSq (Φ *ᵥ (s₁ - s₂)) ≤
          unnormalizedLassoObj Φ y lam mid + 0 := by
      rw [add_zero]
      exact hgap.trans hmin
    have h2 : (1 / 8 : ℝ) * vecL2NormSq (Φ *ᵥ (s₁ - s₂)) ≤ 0 :=
      le_of_add_le_add_left h1
    have hmul := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 8)
    rw [← mul_assoc] at hmul
    norm_num at hmul
    exact hmul
  have hzero : vecL2NormSq (Φ *ᵥ (s₁ - s₂)) = 0 :=
    le_antisymm hle_zero (vecL2NormSq_nonneg _)
  have hdiff : Φ *ᵥ (s₁ - s₂) = 0 := vecL2NormSq_eq_zero_iff.mp hzero
  rw [Matrix.mulVec_sub, sub_eq_zero] at hdiff
  exact hΦ hdiff

end LassoFormulation

end Papers.arxiv_2110_11418
