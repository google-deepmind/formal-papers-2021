module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bartosz Regula, "Tight constraints on probabilistic convertibility of quantum states",
arXiv:2112.11321 (v4), https://arxiv.org/abs/2112.11321 (Quantum 6, 817 (2022),
DOI: 10.22331/q-2022-09-22-817). Original paper copyright (c) 2021 Bartosz Regula, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_2112_11321.Channels
public import Papers.arxiv_2112_11321.Monotones
public import Papers.arxiv_2112_11321.Operations
public import Papers.arxiv_2112_11321.ProjectiveDuality
public import Papers.arxiv_2112_11321.ProjectiveProperties
public import Papers.arxiv_2112_11321.RobustnessDuality
public import TauCeti.Analysis.Matrix.Order

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Sequences
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Topology.Instances.Matrix

/-!
# Necessary and Sufficient Conditions for Probabilistic Convertibility (`arXiv:2112.11321v4`)

Formalization of Section 3.2–3.3 (Theorem 4, Remark at line 786, Theorem 5, line 821 equivalence,
Theorem 7, Lemma 8, and the infinite-robustness interconvertibility corollary) of Bartosz Regula,
*"Tight constraints on probabilistic convertibility of quantum states"* (`arXiv:2112.11321v4`,
<https://arxiv.org/abs/2112.11321>), proved under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2112_11321`)

- **Monotonicity**: `projRobustness_mono_posMap_limit`, `freeProjRobustness_mono_posMap_limit`,
  `projRobustness_mono_probConvertsTo`, `freeProjRobustness_mono_probConvertsTo`,
  `projRobustness_and_freeProjRobustness_mono_probConvertsTo`.
- **Infinite robustness witness**: `exists_pureState_pos_of_robustness_eq_top`,
  `exists_exact_of_robustness_eq_top`, `probConvertsTo_of_robustness_eq_top`.
- **Affine sufficiency & equivalence**: `probConvertsTo_of_affine_of_projRobustness_le`,
  `probConvertsTo_of_affine_of_projRobustness_eq_top`, `probConvertsTo_of_affine`,
  `probConvertsTo_iff_projRobustness_le_of_affine`.
- **General convex sufficiency**: `probConvertsTo_of_convex_of_freeProjRobustness_le`,
  `probConvertsTo_of_convex_of_projRobustness_eq_top`, `probConvertsTo_of_convex`.
- **Exact nonzero-probability achievability**: `exists_projRobustness_dual_optimal_of_posDef`,
  `exists_projRobustness_affine_dual_optimal_of_posDef`,
  `exists_affine_reciprocal_dual_zero_of_weight_eq_zero`, `exists_exact_of_affine_of_posDef`,
  `exists_exact_of_convex_of_posDef`, `exists_exact_of_convex_of_weight_eq_zero`,
  `exists_exact_of_affine_of_weight_eq_zero`, `exists_exact_of_affine_of_achiev_omega`,
  `exists_exact_of_convex_of_achiev_omega`.
- **Interconvertibility**: `probConvertsTo_interconvertible_of_affine_of_projRobustness_eq_top`,
  `probConvertsTo_interconvertible_of_convex_of_projRobustness_eq_top`,
  `probConvertsTo_interconvertible_of_projRobustness_eq_top`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder CStarAlgebra ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2112_11321

/-! ### 1. Necessary Conditions and Positive-Map Monotonicity -/

section Monotonicity

private lemma isDensityMatrix_re_trace {m : Type*} [Fintype m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) : ρ.trace.re = 1 := hρ.re_trace

private lemma posSemidef_trace_eq_re {m : Type*} [Fintype m]
    {X : Matrix m m ℂ} (hX : X.PosSemidef) : X.trace = (X.trace.re : ℂ) :=
  Complex.ext rfl (RCLike.nonneg_iff.mp hX.trace_nonneg).2

private lemma isDensityMatrix_inv_re_trace_smul {m : Type*} [Fintype m]
    {X : Matrix m m ℂ} (hX : X.PosSemidef) (htr : 0 < X.trace.re) :
    ((X.trace.re)⁻¹ • X).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨hX.smul (inv_nonneg.mpr htr.le), ?_⟩
  rw [Matrix.trace_smul, Complex.real_smul]; nth_rw 2 [posSemidef_trace_eq_re hX]
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ htr.ne', Complex.ofReal_one]

private lemma proj_mono_posMap_freeCone_core {m n : Type*} [Fintype m] [Fintype n]
    {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : ∀ σ ∈ F_in, σ.IsDensityMatrix) (Φ : Matrix m m ℂ →ₗ[ℝ] Matrix n n ℂ)
    (hΦ : ∀ X : Matrix m m ℂ, X.PosSemidef → (Φ X).PosSemidef)
    (hcone : ∀ σ ∈ F_in, Φ σ ∈ freeCone F_out)
    (r_in : Matrix m m ℂ → Matrix m m ℂ → ℝ≥0∞) (r_out : Matrix n n ℂ → Matrix n n ℂ → ℝ≥0∞)
    (hr_ge : ∀ ρ σ, rMax ρ σ ≤ r_in ρ σ)
    (hr_smul : ∀ {p : ℝ}, 0 < p → ∀ X Y, r_out X (p • Y) = (ENNReal.ofReal p)⁻¹ * r_out X Y)
    (hr_mono : ∀ ρ σ, r_out (Φ ρ) (Φ σ) ≤ r_in ρ σ)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (htr : 0 < (Φ ρ).trace.re) :
    (⨅ σ' ∈ F_out, r_out (Φ ρ) σ' * rMax σ' (Φ ρ)) ≤ ⨅ σ ∈ F_in, r_in ρ σ * rMax σ ρ := by
  refine le_iInf₂_iff.mpr fun σ hσ ↦ ?_
  obtain ⟨p, hp0, σ', hσ', hΦσ⟩ := mem_freeCone_iff.mp (hcone σ hσ)
  rcases eq_or_lt_of_le hp0 with rfl | hp
  · rw [zero_smul] at hΦσ
    have hrmax : rMax ρ σ = ⊤ := by
      by_contra hne
      obtain ⟨c, _, _, hle⟩ := exists_le_of_rMax_lt_top (lt_top_iff_ne_top.mpr hne)
      have hpsd : (-(Φ ρ)).PosSemidef := by
        have h := hΦ _ (Matrix.le_iff.mp hle)
        rwa [map_sub, map_smul, hΦσ, smul_zero, zero_sub] at h
      have hnn : 0 ≤ (-(Φ ρ)).trace.re := (RCLike.nonneg_iff.mp hpsd.trace_nonneg).1
      rw [Matrix.trace_neg, Complex.neg_re] at hnn; linarith
    have hr_top : r_in ρ σ = ⊤ := top_unique (hrmax ▸ hr_ge ρ σ)
    rw [hr_top,
      ENNReal.top_mul (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_rMax (hF_in σ hσ) hρ)))]
    exact le_top
  · have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
    have h1 : r_out (Φ ρ) σ' = ENNReal.ofReal p * r_out (Φ ρ) (Φ σ) := by
      rw [hΦσ, hr_smul hp, ← mul_assoc, ENNReal.mul_inv_cancel hp_ne ENNReal.ofReal_ne_top, one_mul]
    have h2 : rMax σ' (Φ ρ) = (ENNReal.ofReal p)⁻¹ * rMax (Φ σ) (Φ ρ) := by
      rw [hΦσ, rMax_smul_left hp, ← mul_assoc, ENNReal.inv_mul_cancel hp_ne ENNReal.ofReal_ne_top,
        one_mul]
    calc (⨅ τ ∈ F_out, r_out (Φ ρ) τ * rMax τ (Φ ρ))
        ≤ r_out (Φ ρ) σ' * rMax σ' (Φ ρ) := iInf₂_le σ' hσ'
      _ = r_out (Φ ρ) (Φ σ) * rMax (Φ σ) (Φ ρ) := by
          rw [h1, h2]
          calc (ENNReal.ofReal p * r_out (Φ ρ) (Φ σ)) * ((ENNReal.ofReal p)⁻¹ * rMax (Φ σ) (Φ ρ))
              = (ENNReal.ofReal p * (ENNReal.ofReal p)⁻¹) *
                (r_out (Φ ρ) (Φ σ) * rMax (Φ σ) (Φ ρ)) := by ring
            _ = r_out (Φ ρ) (Φ σ) * rMax (Φ σ) (Φ ρ) := by
                rw [ENNReal.mul_inv_cancel hp_ne ENNReal.ofReal_ne_top, one_mul]
      _ ≤ r_in ρ σ * rMax σ ρ := mul_le_mul' (hr_mono ρ σ) (rMax_mono_posMap Φ hΦ σ ρ)

/-- Monotonicity of `projRobustness` under asymptotic limits of merely positive `ℝ`-linear maps
mapping `F_in` into `freeCone F_out`. -/
theorem projRobustness_mono_posMap_limit {m n : Type*} [Fintype m] [Fintype n]
    {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsResourceSet F_in) (hF_out : IsResourceSet F_out)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (Φ : ℕ → Matrix m m ℂ →ₗ[ℝ] Matrix n n ℂ)
    (hpos : ∀ k, ∀ X : Matrix m m ℂ, X.PosSemidef → (Φ k X).PosSemidef)
    (hcone : ∀ k, ∀ σ ∈ F_in, Φ k σ ∈ freeCone F_out) (htr : ∀ k, 0 < (Φ k ρ).trace.re)
    (hlim : Tendsto (fun k : ℕ ↦ ((Φ k ρ).trace.re)⁻¹ • Φ k ρ) atTop (𝓝 ρ')) :
    projRobustness F_out ρ' ≤ projRobustness F_in ρ :=
  calc projRobustness F_out ρ'
      ≤ Filter.liminf (fun k ↦ projRobustness F_out (((Φ k ρ).trace.re)⁻¹ • Φ k ρ)) atTop :=
        projRobustness_le_liminf hF_out
          (fun k ↦ isDensityMatrix_inv_re_trace_smul (hpos k ρ hρ.posSemidef) (htr k)) hlim
    _ ≤ Filter.liminf (fun _ : ℕ ↦ projRobustness F_in ρ) atTop :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall fun k ↦ by
          rw [projRobustness_smul F_out (inv_pos.mpr (htr k)), projRobustness_def,
            projRobustness_def]
          exact proj_mono_posMap_freeCone_core hF_in.1 (Φ k) (hpos k) (hcone k) rMax rMax
            (fun _ _ ↦ le_rfl) (fun hp _ _ ↦ rMax_smul_right hp _ _)
            (rMax_mono_posMap (Φ k) (hpos k)) hρ (htr k))
    _ = projRobustness F_in ρ := Filter.liminf_const _

/-- Monotonicity of `freeProjRobustness` under asymptotic limits of merely positive `ℝ`-linear
maps mapping `F_in` into `freeCone F_out`. -/
theorem freeProjRobustness_mono_posMap_limit {m n : Type*} [Fintype m] [Fintype n]
    {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsResourceSet F_in) (hF_out : IsResourceSet F_out)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (Φ : ℕ → Matrix m m ℂ →ₗ[ℝ] Matrix n n ℂ)
    (hpos : ∀ k, ∀ X : Matrix m m ℂ, X.PosSemidef → (Φ k X).PosSemidef)
    (hcone : ∀ k, ∀ σ ∈ F_in, Φ k σ ∈ freeCone F_out) (htr : ∀ k, 0 < (Φ k ρ).trace.re)
    (hlim : Tendsto (fun k : ℕ ↦ ((Φ k ρ).trace.re)⁻¹ • Φ k ρ) atTop (𝓝 ρ')) :
    freeProjRobustness F_out ρ' ≤ freeProjRobustness F_in ρ :=
  calc freeProjRobustness F_out ρ'
      ≤ Filter.liminf (fun k ↦ freeProjRobustness F_out (((Φ k ρ).trace.re)⁻¹ • Φ k ρ)) atTop :=
        freeProjRobustness_le_liminf hF_out
          (fun k ↦ isDensityMatrix_inv_re_trace_smul (hpos k ρ hρ.posSemidef) (htr k)) hlim
    _ ≤ Filter.liminf (fun _ : ℕ ↦ freeProjRobustness F_in ρ) atTop :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall fun k ↦ by
          rw [freeProjRobustness_smul F_out (inv_pos.mpr (htr k)), freeProjRobustness_def,
            freeProjRobustness_def]
          exact proj_mono_posMap_freeCone_core hF_in.1 (Φ k) (hpos k) (hcone k)
            (rMaxFree F_in) (rMaxFree F_out) (rMax_le_rMaxFree hF_in.1)
            (fun hp _ _ ↦ rMaxFree_smul_right F_out hp _ _)
            (rMaxFree_mono_coneMap (Φ k) (mapsTo_freeCone_of_mapsTo (Φ k) (hcone k))) hρ (htr k))
    _ = freeProjRobustness F_in ρ := Filter.liminf_const _

section CPMonotonicity

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma cpMap_posSemidef (Φ : Matrix m m ℂ →CP Matrix n n ℂ) {X : Matrix m m ℂ}
    (hX : X.PosSemidef) : (Φ X).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp
    (map_zero Φ ▸ OrderHomClass.mono Φ (Matrix.nonneg_iff_posSemidef.mpr hX))

private lemma isFreeOp_mapsTo_freeCone {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    {Φ : Matrix m m ℂ →CP Matrix n n ℂ} (hΦ : IsFreeOp F_in F_out Φ) :
    ∀ σ ∈ F_in, Φ σ ∈ freeCone F_out := fun σ hσ ↦ by
  obtain ⟨σ', hσ', p, hp0, _, heq⟩ := hΦ.2 σ hσ
  exact mem_freeCone_iff.mpr ⟨p, hp0, σ', hσ', heq⟩

/-- Necessary condition for probabilistic free convertibility: `projRobustness` cannot increase
under probabilistic free state transformations. -/
theorem projRobustness_mono_probConvertsTo {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsResourceSet F_in) (hF_out : IsResourceSet F_out)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (hconv : ProbConvertsTo F_in F_out ρ ρ') :
    projRobustness F_out ρ' ≤ projRobustness F_in ρ := by
  obtain ⟨Φ, hΦ, htr, hlim⟩ := probConvertsTo_iff_seq.mp hconv
  exact projRobustness_mono_posMap_limit hF_in hF_out hρ
    (fun k ↦ (Φ k).toLinearMap.restrictScalars ℝ)
    (fun k _ hX ↦ cpMap_posSemidef (Φ k) hX) (fun k ↦ isFreeOp_mapsTo_freeCone (hΦ k)) htr hlim

/-- Necessary condition for probabilistic free convertibility: `freeProjRobustness` cannot
increase under probabilistic free state transformations. -/
theorem freeProjRobustness_mono_probConvertsTo {F_in : Set (Matrix m m ℂ)}
    {F_out : Set (Matrix n n ℂ)} (hF_in : IsResourceSet F_in) (hF_out : IsResourceSet F_out)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (hconv : ProbConvertsTo F_in F_out ρ ρ') :
    freeProjRobustness F_out ρ' ≤ freeProjRobustness F_in ρ := by
  obtain ⟨Φ, hΦ, htr, hlim⟩ := probConvertsTo_iff_seq.mp hconv
  exact freeProjRobustness_mono_posMap_limit hF_in hF_out hρ
    (fun k ↦ (Φ k).toLinearMap.restrictScalars ℝ)
    (fun k _ hX ↦ cpMap_posSemidef (Φ k) hX) (fun k ↦ isFreeOp_mapsTo_freeCone (hΦ k)) htr hlim

/-- Combined monotonicity of `projRobustness` and `freeProjRobustness` under probabilistic
free state transformations. -/
theorem projRobustness_and_freeProjRobustness_mono_probConvertsTo {F_in : Set (Matrix m m ℂ)}
    {F_out : Set (Matrix n n ℂ)} (hF_in : IsResourceSet F_in) (hF_out : IsResourceSet F_out)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (hconv : ProbConvertsTo F_in F_out ρ ρ') :
    projRobustness F_out ρ' ≤ projRobustness F_in ρ ∧
      freeProjRobustness F_out ρ' ≤ freeProjRobustness F_in ρ :=
  ⟨projRobustness_mono_probConvertsTo hF_in hF_out hρ hconv,
    freeProjRobustness_mono_probConvertsTo hF_in hF_out hρ hconv⟩

end CPMonotonicity

end Monotonicity

/-! ### 2. Universal Orthogonality Witness for Infinite Robustness -/

section InfiniteRobustness

private lemma pureState_mulVec_self {m : Type*} [Fintype m]
    {ψ : EuclideanSpace ℂ m} (hψ : ‖ψ‖ = 1) : pureState ψ *ᵥ ψ.ofLp = ψ.ofLp := by
  ext i; simp only [Matrix.mulVec, dotProduct, pureState_apply]
  have h1 : (∑ j : m, ‖ψ.ofLp j‖ ^ 2 : ℝ) = 1 := by
    rw [← EuclideanSpace.norm_sq_eq ψ, hψ, one_pow]
  have hnorm : (∑ j : m, star (ψ.ofLp j) * ψ.ofLp j) = 1 := by
    have h2 := congrArg (fun r : ℝ ↦ (r : ℂ)) h1
    rw [Complex.ofReal_sum, Complex.ofReal_one] at h2
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h2
    rw [mul_comm, RCLike.star_def, RCLike.mul_conj, Complex.ofReal_pow]; rfl
  rw [show (∑ j : m, ψ.ofLp i * star (ψ.ofLp j) * ψ.ofLp j) =
      ψ.ofLp i * ∑ j : m, star (ψ.ofLp j) * ψ.ofLp j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    hnorm, mul_one]

/-- When `robustness F_in ρ = ⊤` for a nonempty convex resource set `F_in`, there exists a pure
state `φ` with strictly positive overlap with `ρ` that is orthogonal to every state in `F_in`. -/
theorem exists_pureState_pos_of_robustness_eq_top {m : Type*} [Fintype m]
    {F_in : Set (Matrix m m ℂ)} (hF : IsConvexResourceSet F_in) (hne : F_in.Nonempty)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (htop : robustness F_in ρ = ⊤) :
    ∃ φ : Matrix m m ℂ, IsPureState φ ∧ 0 < Matrix.hermTraceInner φ ρ ∧
      ∀ σ ∈ F_in, Matrix.hermTraceInner φ σ = 0 := by
  classical
  let rk : Matrix m m ℂ → ℕ := fun σ ↦ Module.finrank ℂ (LinearMap.range σ.mulVecLin)
  have hS_bdd : BddAbove (rk '' F_in) :=
    ⟨Module.finrank ℂ (m → ℂ), by rintro _ ⟨σ, _, rfl⟩; exact Submodule.finrank_le _⟩
  obtain ⟨σ_max, hσ_max, hrk_max⟩ := Nat.sSup_mem (hne.image rk) hS_bdd
  have hmax : ∀ τ ∈ F_in, rk τ ≤ rk σ_max := fun τ hτ ↦
    hrk_max.symm ▸ le_csSup hS_bdd ⟨τ, hτ, rfl⟩
  have hker_le : ∀ τ ∈ F_in, LinearMap.ker σ_max.mulVecLin ≤ LinearMap.ker τ.mulVecLin := by
    intro τ hτ; by_contra hnot
    obtain ⟨x, hx_ker, hx_nker⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    let σ' : Matrix m m ℂ := (1 / 2 : ℝ) • σ_max + (1 / 2 : ℝ) • τ
    have hσ'_mem : σ' ∈ F_in := hF.convex hσ_max hτ (by norm_num) (by norm_num) (by norm_num)
    have hσ'_psd := (hF.toIsResourceSet.isDensityMatrix hσ'_mem).posSemidef
    have hle_ker : ∀ {A B : Matrix m m ℂ}, A.PosSemidef → B.PosSemidef → (2 : ℝ) • σ' - A = B →
        LinearMap.ker σ'.mulVecLin ≤ LinearMap.ker A.mulVecLin := fun hA hB heq ↦
      (exists_pos_smul_ge_iff_ker_le hσ'_psd hA).mp ⟨2, by norm_num, Matrix.le_iff.mpr (heq ▸ hB)⟩
    have hk1 := hle_ker (hF.toIsResourceSet.isDensityMatrix hσ_max).posSemidef
      (hF.toIsResourceSet.isDensityMatrix hτ).posSemidef
      (by dsimp only [σ']; rw [smul_add, smul_smul, smul_smul]; norm_num)
    have hk2 := hle_ker (hF.toIsResourceSet.isDensityMatrix hτ).posSemidef
      (hF.toIsResourceSet.isDensityMatrix hσ_max).posSemidef
      (by dsimp only [σ']; rw [smul_add, smul_smul, smul_smul]; norm_num)
    have hfr_lt := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne hk1 fun heq ↦ hx_nker (hk2 (heq.symm ▸ hx_ker)))
    have hrn1 := LinearMap.finrank_range_add_finrank_ker σ'.mulVecLin
    have hrn2 := LinearMap.finrank_range_add_finrank_ker σ_max.mulVecLin
    exact not_lt_of_ge (hmax σ' hσ'_mem) (by dsimp only [rk]; omega)
  have hnot_ker : ¬ (LinearMap.ker σ_max.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) := by
    rw [← rMax_lt_top_iff_ker_le hρ (hF.toIsResourceSet.isDensityMatrix hσ_max)]
    exact not_lt_of_ge (htop ▸ robustness_le_rMax hσ_max)
  obtain ⟨x, hx_ker, hx_nker⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_ker
  let v : EuclideanSpace ℂ m := WithLp.toLp 2 x
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 ↦ hx_nker (by
    have hx0 : x = 0 := by simpa [v] using congrArg WithLp.ofLp hv0
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hx0, Matrix.mulVec_zero])
  let ψ : EuclideanSpace ℂ m := (‖v‖⁻¹ : ℝ) • v
  have hψ_norm : ‖ψ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le), inv_mul_cancel₀ hnv.ne']
  refine ⟨pureState ψ, ⟨ψ, hψ_norm, rfl⟩, ?_, fun σ hσ ↦ ?_⟩
  · refine lt_of_le_of_ne ((pureState_posSemidef ψ).hermTraceInner_nonneg hρ.posSemidef) fun h0 ↦ ?_
    have hmul0 := ((pureState_posSemidef ψ).hermTraceInner_eq_zero_iff_mul_eq_zero
      hρ.posSemidef).mp h0.symm
    have hmul0' : ρ * pureState ψ = 0 := by
      have hct := congrArg Matrix.conjTranspose hmul0
      rwa [Matrix.conjTranspose_mul, hρ.isHermitian.eq, (pureState_posSemidef ψ).isHermitian.eq,
        Matrix.conjTranspose_zero] at hct
    have hρψ : ρ *ᵥ ψ.ofLp = 0 := by
      rw [← pureState_mulVec_self hψ_norm, Matrix.mulVec_mulVec, hmul0', Matrix.zero_mulVec]
    exact hx_nker (by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact (smul_eq_zero.mp (by simpa [ψ, v, Matrix.mulVec_smul] using hρψ)).resolve_left
        (inv_ne_zero hnv.ne'))
  · have hσx : σ *ᵥ x = 0 := by
      have hmem := hker_le σ hσ hx_ker; rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem
    have hσψ : σ *ᵥ ψ.ofLp = 0 := by
      change σ *ᵥ ((‖v‖⁻¹ : ℝ) • x) = 0; rw [Matrix.mulVec_smul, hσx, smul_zero]
    rw [hermTraceInner_pureState_left, hσψ, dotProduct_zero, Complex.zero_re]

/-- Exact nonzero-probability free conversion whenever `robustness F_in ρ = ⊤`. -/
theorem exists_exact_of_robustness_eq_top {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsConvexResourceSet F_in) (hne_out : F_out.Nonempty)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (htop : robustness F_in ρ = ⊤) :
    ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Φ ∧
      ∃ p : ℝ, 0 < p ∧ Φ ρ = p • ρ' := by
  rcases F_in.eq_empty_or_nonempty with rfl | hne_in
  · let Φ := measurePrepareCP (1 : Matrix m m ℂ) ρ' Matrix.PosSemidef.one hρ'.posSemidef
    have hcptni : IsCPTNI Φ := (hsAdjoint_one_le_one_iff_trace_le Φ).mp (by
      rw [hsAdjoint_measurePrepareCP, Matrix.mul_one, hρ'.trace, one_smul])
    refine ⟨Φ, ⟨hcptni, fun _ hσ ↦ False.elim hσ⟩, 1, zero_lt_one, ?_⟩
    rw [measurePrepareCP_hermitian_apply _ _ _ _ hρ.isHermitian, Matrix.hermTraceInner_def,
      Matrix.one_mul, isDensityMatrix_re_trace hρ]
  · obtain ⟨φ, hφ, hφρ, hφσ⟩ := exists_pureState_pos_of_robustness_eq_top hF_in hne_in hρ htop
    obtain ⟨σ₀, hσ₀⟩ := hne_out
    let Φ := measurePrepareCP φ ρ' hφ.posSemidef hρ'.posSemidef
    have hcptni : IsCPTNI Φ := (hsAdjoint_one_le_one_iff_trace_le Φ).mp (by
      rw [hsAdjoint_measurePrepareCP, Matrix.mul_one, hρ'.trace, one_smul]
      exact isDensityMatrix_le_one hφ.isDensityMatrix)
    refine ⟨Φ, ⟨hcptni, fun σ hσ ↦ ⟨σ₀, hσ₀, 0, le_rfl, zero_le_one, ?_⟩⟩,
      Matrix.hermTraceInner φ ρ, hφρ, measurePrepareCP_hermitian_apply _ _ _ _ hρ.isHermitian⟩
    rw [measurePrepareCP_hermitian_apply _ _ _ _
      (hF_in.toIsResourceSet.isDensityMatrix hσ).isHermitian, hφσ σ hσ, zero_smul, zero_smul]

/-- Probabilistic free conversion whenever `robustness F_in ρ = ⊤`. -/
theorem probConvertsTo_of_robustness_eq_top {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsConvexResourceSet F_in) (hne_out : F_out.Nonempty)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (htop : robustness F_in ρ = ⊤) :
    ProbConvertsTo F_in F_out ρ ρ' := by
  obtain ⟨Φ, hΦ, p, hp, heq⟩ := exists_exact_of_robustness_eq_top hF_in hne_out hρ hρ' htop
  exact probConvertsTo_of_exact hΦ hp hρ' heq

end InfiniteRobustness

/-! ### 3. Measure-and-Prepare Channel Construction and Rescaling Helpers -/

section MeasurePrepareHelpers

private lemma hermTraceInner_one_density {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    Matrix.hermTraceInner (1 : Matrix m m ℂ) ρ = 1 := by
  rw [Matrix.hermTraceInner_def, Matrix.one_mul, isDensityMatrix_re_trace hρ]

private lemma one_le_of_isDensityMatrix_le_smul {k : Type*} [Fintype k]
    {ρ σ : Matrix k k ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    {c : ℝ} (hle : ρ ≤ c • σ) : 1 ≤ c := by
  have htr : 0 ≤ (c • σ - ρ).trace.re :=
    (RCLike.nonneg_iff.mp (Matrix.le_iff.mp hle).trace_nonneg).1
  rw [Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, Complex.real_smul, hσ.trace, mul_one,
    Complex.ofReal_re, isDensityMatrix_re_trace hρ] at htr; linarith

private lemma nonempty_of_biInf_lt_top {α : Type*} {F : Set α} {f : α → ℝ≥0∞}
    (hlt : (⨅ x ∈ F, f x) < ⊤) : F.Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; simp [h] at hlt

private lemma rescaling_identities {n : Type*} [Fintype n] {ρ' σ' : Matrix n n ℂ}
    (hρ' : ρ'.IsDensityMatrix) {lam mu lam' mu' : ℝ} (hlam : 1 ≤ lam) (hmu : 1 ≤ mu)
    (hlam' : 1 ≤ lam') (h1lt : 1 < lam * mu) (hprod : lam' * mu' ≤ lam * mu)
    (hσ'_le : σ' ≤ mu' • ρ') :
    0 < lam / lam' ∧ lam • σ' - (lam / lam') • ρ' = (lam / lam') • (lam' • σ' - ρ') ∧
      ((lam / lam') • ρ' - mu⁻¹ • σ').PosSemidef ∧ 0 ≤ lam - mu⁻¹ := by
  refine ⟨div_pos (by linarith) (by linarith),
    by rw [smul_sub, smul_smul]; congr 2; field_simp, ?_, ?_⟩
  · have hmu'_le : mu' ≤ mu * (lam / lam') := by
      rw [mul_div_assoc', le_div_iff₀ (by linarith : 0 < lam')]; linarith
    have h1 : σ' ≤ (mu * (lam / lam')) • ρ' := hσ'_le.trans (Matrix.le_iff.mpr (by
      rw [← sub_smul]; exact hρ'.posSemidef.smul (sub_nonneg.mpr hmu'_le)))
    have h2 := (Matrix.le_iff.mp h1).smul (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ mu))
    rwa [smul_sub, smul_smul, ← mul_assoc, inv_mul_cancel₀ (by linarith : mu ≠ 0), one_mul] at h2
  · have : mu⁻¹ < lam := (inv_lt_iff_one_lt_mul₀ (by linarith : 0 < mu)).mpr (by linarith)
    linarith

private lemma finite_affine_witness {m n : Type*} [Fintype m] [Fintype n]
    {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsResourceSet F_in) (hF_out : IsResourceSet F_out)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hgt1 : 1 < projRobustness F_in ρ) (hfin : projRobustness F_in ρ < ⊤)
    (hle : projRobustness F_out ρ' ≤ projRobustness F_in ρ) :
    ∃ σ' ∈ F_out, ∃ lam mu k : ℝ, 0 < mu ∧ 0 < k ∧ 1 < lam * mu ∧ 0 ≤ lam - mu⁻¹ ∧
      ENNReal.ofReal (lam * mu) = projRobustness F_in ρ ∧
      (lam • σ' - k • ρ').PosSemidef ∧ (k • ρ' - mu⁻¹ • σ').PosSemidef := by
  obtain ⟨σ, hσ, lam, mu, _, _, hΩ, hρ_le, hσ_le⟩ := exists_projRobustness_witness_of_lt_top
    hF_in.1 hF_in.2 (nonempty_of_biInf_lt_top hfin) hρ hfin
  have hfin' := hle.trans_lt hfin
  obtain ⟨σ', hσ', lam', mu', _, _, hΩ', hρ'_le, hσ'_le⟩ := exists_projRobustness_witness_of_lt_top
    hF_out.1 hF_out.2 (nonempty_of_biInf_lt_top hfin') hρ' hfin'
  have hlam := one_le_of_isDensityMatrix_le_smul hρ (hF_in.1 σ hσ) hρ_le
  have hmu := one_le_of_isDensityMatrix_le_smul (hF_in.1 σ hσ) hρ hσ_le
  have hlam' := one_le_of_isDensityMatrix_le_smul hρ' (hF_out.1 σ' hσ') hρ'_le
  have h1lt : 1 < lam * mu :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (by rwa [ENNReal.ofReal_one, hΩ])
  have hprod : lam' * mu' ≤ lam * mu :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by rwa [hΩ', hΩ])
  obtain ⟨hk, hM₁_eq, hM₂, hlam_mu⟩ := rescaling_identities hρ' hlam hmu hlam' h1lt hprod hσ'_le
  exact ⟨σ', hσ', lam, mu, lam / lam', by linarith, hk, h1lt, hlam_mu, hΩ,
    hM₁_eq ▸ (Matrix.le_iff.mp hρ'_le).smul hk.le, hM₂⟩

private lemma finite_convex_witness {m n : Type*} [Fintype m] [Fintype n]
    {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsResourceSet F_in) (hF_out : IsResourceSet F_out)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hgt1 : 1 < projRobustness F_in ρ) (hfin : projRobustness F_in ρ < ⊤)
    (hle : freeProjRobustness F_out ρ' ≤ projRobustness F_in ρ) :
    ∃ σ' ∈ F_out, ∃ lam mu k : ℝ, 0 < mu ∧ 0 < k ∧ 1 < lam * mu ∧ 0 ≤ lam - mu⁻¹ ∧
      ENNReal.ofReal (lam * mu) = projRobustness F_in ρ ∧
      lam • σ' - k • ρ' ∈ freeCone F_out ∧ (k • ρ' - mu⁻¹ • σ').PosSemidef := by
  obtain ⟨σ, hσ, lam, mu, _, _, hΩ, hρ_le, hσ_le⟩ := exists_projRobustness_witness_of_lt_top
    hF_in.1 hF_in.2 (nonempty_of_biInf_lt_top hfin) hρ hfin
  have hfin' := hle.trans_lt hfin
  obtain ⟨σ', hσ', lam', mu', _, _, hΩ', hcone', hσ'_le⟩ :=
    exists_freeProjRobustness_witness_of_lt_top hF_out.1 hF_out.2
      (nonempty_of_biInf_lt_top hfin') hρ' hfin'
  have hlam := one_le_of_isDensityMatrix_le_smul hρ (hF_in.1 σ hσ) hρ_le
  have hmu := one_le_of_isDensityMatrix_le_smul (hF_in.1 σ hσ) hρ hσ_le
  have hlam' := one_le_of_isDensityMatrix_le_smul hρ' (hF_out.1 σ' hσ')
    (Matrix.le_iff.mpr (freeCone_posSemidef hF_out.1 hcone'))
  have h1lt : 1 < lam * mu :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (by rwa [ENNReal.ofReal_one, hΩ])
  have hprod : lam' * mu' ≤ lam * mu :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by rwa [hΩ', hΩ])
  obtain ⟨hk, hM₁_eq, hM₂, hlam_mu⟩ := rescaling_identities hρ' hlam hmu hlam' h1lt hprod hσ'_le
  exact ⟨σ', hσ', lam, mu, lam / lam', by linarith, hk, h1lt, hlam_mu, hΩ,
    hM₁_eq ▸ smul_mem_freeCone hk.le hcone', hM₂⟩

private lemma mem_freeCone_finite_affine {n : Type*} {F_out : Set (Matrix n n ℂ)}
    {ρ' σ' : Matrix n n ℂ} (hσ' : σ' ∈ F_out) {lam mu k a b : ℝ}
    (hlam_mu : 0 ≤ lam - mu⁻¹) (hb : 0 ≤ b) (hab : a = b) :
    b • (lam • σ' - k • ρ') + a • (k • ρ' - mu⁻¹ • σ') ∈ freeCone F_out := by
  have heq : b • (lam • σ' - k • ρ') + a • (k • ρ' - mu⁻¹ • σ') = ((lam - mu⁻¹) * b) • σ' := by
    rw [hab, ← smul_add, show (lam • σ' - k • ρ') + (k • ρ' - mu⁻¹ • σ') = (lam - mu⁻¹) • σ' by
      rw [sub_smul]; abel, smul_smul, mul_comm]
  rw [heq]; exact mem_freeCone_iff.mpr ⟨(lam - mu⁻¹) * b, mul_nonneg hlam_mu hb, σ', hσ', rfl⟩

private lemma mem_freeCone_finite_convex {n : Type*} {F_out : Set (Matrix n n ℂ)}
    (hF_out : Convex ℝ F_out) {ρ' σ' : Matrix n n ℂ} (hσ' : σ' ∈ F_out) {lam mu k a b : ℝ}
    (hM₁ : lam • σ' - k • ρ' ∈ freeCone F_out) (hlam_mu : 0 ≤ lam - mu⁻¹)
    (ha : 0 ≤ a) (hba : 0 ≤ b - a) :
    b • (lam • σ' - k • ρ') + a • (k • ρ' - mu⁻¹ • σ') ∈ freeCone F_out := by
  have heq : b • (lam • σ' - k • ρ') + a • (k • ρ' - mu⁻¹ • σ') =
      (b - a) • (lam • σ' - k • ρ') + ((lam - mu⁻¹) * a) • σ' := by
    rw [show b • (lam • σ' - k • ρ') = (b - a) • (lam • σ' - k • ρ') + a • (lam • σ' - k • ρ') by
      rw [← add_smul, sub_add_cancel], add_assoc, ← smul_add,
      show (lam • σ' - k • ρ') + (k • ρ' - mu⁻¹ • σ') = (lam - mu⁻¹) • σ' by rw [sub_smul]; abel,
      smul_smul, mul_comm]
  rw [heq]
  exact add_mem_freeCone hF_out (smul_mem_freeCone hba hM₁)
    (mem_freeCone_iff.mpr ⟨(lam - mu⁻¹) * a, mul_nonneg hlam_mu ha, σ', hσ', rfl⟩)

private lemma mem_freeCone_inf_affine {n : Type*} {F_out : Set (Matrix n n ℂ)}
    {ρ' σ' : Matrix n n ℂ} (hσ' : σ' ∈ F_out) {lam' a b : ℝ}
    (hlam' : 0 ≤ lam') (hb : 0 ≤ b) (hab : a = b) :
    b • ρ' + a • (lam' • σ' - ρ') ∈ freeCone F_out := by
  rw [hab, ← smul_add, add_sub_cancel, smul_smul]
  exact mem_freeCone_iff.mpr ⟨b * lam', mul_nonneg hb hlam', σ', hσ', rfl⟩

private lemma mem_freeCone_inf_convex {n : Type*} {F_out : Set (Matrix n n ℂ)}
    (hF_out : Convex ℝ F_out) {ρ' σ' : Matrix n n ℂ} (hσ' : σ' ∈ F_out) {lam' a b : ℝ}
    (hcone : lam' • σ' - ρ' ∈ freeCone F_out) (hlam' : 0 ≤ lam') (hb : 0 ≤ b) (hab : 0 ≤ a - b) :
    b • ρ' + a • (lam' • σ' - ρ') ∈ freeCone F_out := by
  have heq : b • ρ' + a • (lam' • σ' - ρ') = (a - b) • (lam' • σ' - ρ') + (b * lam') • σ' := by
    rw [show a • (lam' • σ' - ρ') = (a - b) • (lam' • σ' - ρ') + b • (lam' • σ' - ρ') by
      rw [← add_smul, sub_add_cancel], ← add_assoc, add_comm (b • ρ'), add_assoc,
      show b • ρ' + b • (lam' • σ' - ρ') = (b * lam') • σ' by
        rw [← smul_add, add_sub_cancel, smul_smul]]
  rw [heq]
  exact add_mem_freeCone hF_out (smul_mem_freeCone hab hcone)
    (mem_freeCone_iff.mpr ⟨b * lam', mul_nonneg hb hlam', σ', hσ', rfl⟩)

private lemma approx_dual_of_sSup_eq {m : Type*} [Fintype m] {ρ : Matrix m m ℂ}
    (Q : Matrix m m ℂ → Prop) {r : ℝ≥0∞} {γ : ℝ} (h1lt : 1 < γ) (hr : ENNReal.ofReal γ = r)
    (hdual : r = sSup {x : ℝ≥0∞ | ∃ A B : Matrix m m ℂ, A.PosSemidef ∧ B.PosSemidef ∧
      Matrix.hermTraceInner B ρ = 1 ∧ Q (B - A) ∧ x = ENNReal.ofReal (Matrix.hermTraceInner A ρ)})
    (j : ℕ) :
    ∃ A B : Matrix m m ℂ, A.PosSemidef ∧ B.PosSemidef ∧ Matrix.hermTraceInner B ρ = 1 ∧
      Q (B - A) ∧ 1 < Matrix.hermTraceInner A ρ ∧ Matrix.hermTraceInner A ρ ≤ γ ∧
      γ - 1 / (j + 1 : ℝ) < Matrix.hermTraceInner A ρ := by
  let t : ℝ := max 1 (γ - 1 / (j + 1 : ℝ))
  have ht_lt : ENNReal.ofReal t < r := by
    rw [← hr]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (max_lt h1lt (sub_lt_self _ (by positivity)))
  rw [hdual] at ht_lt
  obtain ⟨_, ⟨A, B, hA, hB, hBρ, hQ, rfl⟩, hlt⟩ := lt_sSup_iff.mp ht_lt
  have hgt := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (zero_le_one.trans (le_max_left _ _))).mp hlt
  have hle : Matrix.hermTraceInner A ρ ≤ γ :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      (by rw [hr, hdual]; exact le_sSup ⟨A, B, hA, hB, hBρ, hQ, rfl⟩)
  exact ⟨A, B, hA, hB, hBρ, hQ, lt_of_le_of_lt (le_max_left _ _) hgt, hle,
    lt_of_le_of_lt (le_max_right _ _) hgt⟩

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma isFreeOp_of_mapsTo_freeCone {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : ∀ σ ∈ F_in, σ.IsDensityMatrix) (hF_out : ∀ τ ∈ F_out, τ.IsDensityMatrix)
    {Φ : Matrix m m ℂ →CP Matrix n n ℂ} (hcptni : IsCPTNI Φ)
    (hcone : ∀ σ ∈ F_in, Φ σ ∈ freeCone F_out) : IsFreeOp F_in F_out Φ := by
  refine ⟨hcptni, fun σ hσ ↦ ?_⟩
  obtain ⟨p, hp0, σ', hσ', heq⟩ := mem_freeCone_iff.mp (hcone σ hσ)
  refine ⟨σ', hσ', p, hp0, ?_, heq⟩
  have htr := hcptni.le_trace_of_posSemidef (hF_in σ hσ).posSemidef
  rwa [heq, Matrix.trace_smul, Complex.real_smul, (hF_out σ' hσ').trace, mul_one,
    Complex.ofReal_re, isDensityMatrix_re_trace (hF_in σ hσ)] at htr

private lemma exists_exact_of_mem_out {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : ∀ σ ∈ F_in, σ.IsDensityMatrix) {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix) (hmem : ρ' ∈ F_out) :
    ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Φ ∧
      ∃ p : ℝ, 0 < p ∧ Φ ρ = p • ρ' := by
  let Φ := measurePrepareCP (1 : Matrix m m ℂ) ρ' Matrix.PosSemidef.one hρ'.posSemidef
  have hcptni : IsCPTNI Φ := (hsAdjoint_one_le_one_iff_trace_le Φ).mp (by
    rw [hsAdjoint_measurePrepareCP, Matrix.mul_one, hρ'.trace, one_smul])
  refine ⟨Φ, ⟨hcptni, fun σ hσ ↦ ⟨ρ', hmem, 1, zero_le_one, le_rfl, ?_⟩⟩, 1, zero_lt_one, ?_⟩
  · rw [measurePrepareCP_hermitian_apply _ _ _ _ (hF_in σ hσ).isHermitian,
      hermTraceInner_one_density (hF_in σ hσ)]
  · rw [measurePrepareCP_hermitian_apply _ _ _ _ hρ.isHermitian, hermTraceInner_one_density hρ]

private lemma isCPTNI_measurePrepare_scaled {A : Matrix m m ℂ} {M : Matrix n n ℂ}
    (hA : A.PosSemidef) (hM : M.PosSemidef) {c : ℝ} (hc : 0 < c)
    (hle : M.trace.re * A.trace.re ≤ c) :
    IsCPTNI (measurePrepareCP (c⁻¹ • A) M (hA.smul (inv_nonneg.mpr hc.le)) hM) := by
  refine (hsAdjoint_one_le_one_iff_trace_le _).mp ?_
  rw [hsAdjoint_measurePrepareCP, Matrix.mul_one, posSemidef_trace_eq_re hM, Complex.coe_smul,
    smul_smul]
  have h1 : (M.trace.re * c⁻¹) • A ≤ (M.trace.re * c⁻¹ * A.trace.re) • (1 : Matrix m m ℂ) :=
    Matrix.le_iff.mpr (by
      rw [mul_smul, ← smul_sub]
      exact (Matrix.le_iff.mp (posSemidef_le_trace_smul_one hA)).smul
        (mul_nonneg (RCLike.nonneg_iff.mp hM.trace_nonneg).1 (inv_nonneg.mpr hc.le)))
  have hcoeff : M.trace.re * c⁻¹ * A.trace.re ≤ 1 := by
    have : M.trace.re * A.trace.re * c⁻¹ ≤ 1 := (mul_inv_le_iff₀ hc).mpr (by linarith)
    linarith
  exact h1.trans (Matrix.le_iff.mpr (by
    rw [show (1 : Matrix m m ℂ) - (M.trace.re * c⁻¹ * A.trace.re) • (1 : Matrix m m ℂ) =
      (1 - M.trace.re * c⁻¹ * A.trace.re) • (1 : Matrix m m ℂ) by rw [sub_smul, one_smul]]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hcoeff)))

private lemma exists_cptni_twoTerm {A B : Matrix m m ℂ} {M₁ M₂ : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hM₁ : M₁.PosSemidef) (hM₂ : M₂.PosSemidef) :
    ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, ∃ s : ℝ, 0 < s ∧ IsCPTNI Φ ∧
      ∀ X : Matrix m m ℂ, X.IsHermitian →
        Φ X = s⁻¹ • (Matrix.hermTraceInner B X • M₁ + Matrix.hermTraceInner A X • M₂) := by
  let c : ℝ := max 1 (max (M₁.trace.re * B.trace.re) (M₂.trace.re * A.trace.re))
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨Φ, hΦ_cptni, hΦ_eq⟩ := IsCPTNI.convex
    (isCPTNI_measurePrepare_scaled hB hM₁ hc ((le_max_left _ _).trans (le_max_right _ _)))
    (isCPTNI_measurePrepare_scaled hA hM₂ hc ((le_max_right _ _).trans (le_max_right _ _)))
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨Φ, 2 * c, by positivity, hΦ_cptni, fun X hX ↦ ?_⟩
  rw [hΦ_eq, measurePrepareCP_hermitian_apply _ _ _ _ hX,
    measurePrepareCP_hermitian_apply _ _ _ _ hX, Matrix.hermTraceInner_smul_left,
    Matrix.hermTraceInner_smul_left, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> ring

private lemma exists_freeOp_finite_dual_step {F_in : Set (Matrix m m ℂ)}
    {F_out : Set (Matrix n n ℂ)} (hF_in : ∀ σ ∈ F_in, σ.IsDensityMatrix)
    (hF_out : ∀ τ ∈ F_out, τ.IsDensityMatrix) {ρ : Matrix m m ℂ} {ρ' σ' : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) {lam mu k : ℝ} (hmu : 0 < mu) {A B : Matrix m m ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hBρ : Matrix.hermTraceInner B ρ = 1)
    (hM₁ : (lam • σ' - k • ρ').PosSemidef) (hM₂ : (k • ρ' - mu⁻¹ • σ').PosSemidef)
    (hfree : ∀ π ∈ F_in, Matrix.hermTraceInner B π • (lam • σ' - k • ρ') +
        Matrix.hermTraceInner A π • (k • ρ' - mu⁻¹ • σ') ∈ freeCone F_out) :
    ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, ∃ s : ℝ, 0 < s ∧ IsFreeOp F_in F_out Φ ∧
      Φ ρ = s⁻¹ • ((mu⁻¹ * (lam * mu - Matrix.hermTraceInner A ρ)) • σ' +
        (Matrix.hermTraceInner A ρ - 1) • (k • ρ')) := by
  obtain ⟨Φ, s, hs, hcptni, hΦ_eq⟩ := exists_cptni_twoTerm hA hB hM₁ hM₂
  refine ⟨Φ, s, hs, isFreeOp_of_mapsTo_freeCone hF_in hF_out hcptni fun π hπ ↦ ?_, ?_⟩
  · rw [hΦ_eq π (hF_in π hπ).isHermitian]
    exact smul_mem_freeCone (inv_nonneg.mpr hs.le) (hfree π hπ)
  · rw [hΦ_eq ρ hρ.isHermitian, hBρ, one_smul]; congr 1
    have hc : lam - Matrix.hermTraceInner A ρ * mu⁻¹ =
        mu⁻¹ * (lam * mu - Matrix.hermTraceInner A ρ) := by field_simp [hmu.ne']
    rw [← hc, smul_sub, sub_smul, sub_smul, one_smul,
      smul_smul (Matrix.hermTraceInner A ρ) mu⁻¹ σ']; abel

private lemma exists_freeOp_inf_dual_step {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : ∀ σ ∈ F_in, σ.IsDensityMatrix) (hF_out : ∀ τ ∈ F_out, τ.IsDensityMatrix)
    {ρ : Matrix m m ℂ} {ρ' σ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    {lam' : ℝ} {A B : Matrix m m ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hBρ : Matrix.hermTraceInner B ρ = 1) (hM₂ : (lam' • σ' - ρ').PosSemidef)
    (hfree : ∀ π ∈ F_in, Matrix.hermTraceInner B π • ρ' +
        Matrix.hermTraceInner A π • (lam' • σ' - ρ') ∈ freeCone F_out) :
    ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, ∃ s : ℝ, 0 < s ∧ IsFreeOp F_in F_out Φ ∧
      Φ ρ = s⁻¹ • (Matrix.hermTraceInner A ρ • (lam' • σ' - ρ') + ρ') := by
  obtain ⟨Φ, s, hs, hcptni, hΦ_eq⟩ := exists_cptni_twoTerm hA hB hρ'.posSemidef hM₂
  refine ⟨Φ, s, hs, isFreeOp_of_mapsTo_freeCone hF_in hF_out hcptni fun π hπ ↦ ?_, ?_⟩
  · rw [hΦ_eq π (hF_in π hπ).isHermitian]
    exact smul_mem_freeCone (inv_nonneg.mpr hs.le) (hfree π hπ)
  · rw [hΦ_eq ρ hρ.isHermitian, hBρ, one_smul, add_comm]

private lemma probConvertsTo_of_scaled_seq {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} {Φ : ℕ → Matrix m m ℂ →CP Matrix n n ℂ}
    {s : ℕ → ℝ} {Y : ℕ → Matrix n n ℂ} {c : ℝ} (hc : 0 < c) (hs : ∀ j, 0 < s j)
    (hΦ : ∀ j, IsFreeOp F_in F_out (Φ j)) (hΦρ : ∀ j, Φ j ρ = (s j)⁻¹ • Y j)
    (hY_pos : ∀ j, 0 < (Y j).trace.re) (hY_lim : Tendsto Y atTop (𝓝 (c • ρ')))
    (htr_lim : Tendsto (fun j ↦ (Y j).trace.re) atTop (𝓝 c)) :
    ProbConvertsTo F_in F_out ρ ρ' := by
  have hΦ_tr : ∀ j, (Φ j ρ).trace.re = (s j)⁻¹ * (Y j).trace.re := fun j ↦ by
    rw [hΦρ j, Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  refine probConvertsTo_of_tendsto hΦ
    (fun j ↦ by rw [hΦ_tr j]; exact mul_pos (inv_pos.mpr (hs j)) (hY_pos j)) ?_
  rw [show (fun j ↦ ((Φ j ρ).trace.re)⁻¹ • Φ j ρ) = (fun j ↦ ((Y j).trace.re)⁻¹ • Y j) from
    funext fun j ↦ by rw [hΦ_tr j, hΦρ j, mul_inv, smul_smul]; congr 1; field_simp [(hs j).ne']]
  simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using (htr_lim.inv₀ hc.ne').smul hY_lim

private lemma probConvertsTo_of_finite_dual_seq {F_in : Set (Matrix m m ℂ)}
    {F_out : Set (Matrix n n ℂ)} (hF_in : ∀ σ ∈ F_in, σ.IsDensityMatrix)
    (hF_out : ∀ τ ∈ F_out, τ.IsDensityMatrix) {ρ : Matrix m m ℂ} {ρ' σ' : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix) (hσ' : σ'.IsDensityMatrix)
    {lam mu k : ℝ} (hmu : 0 < mu) (hk : 0 < k) (h1lt : 1 < lam * mu)
    (hM₁ : (lam • σ' - k • ρ').PosSemidef) (hM₂ : (k • ρ' - mu⁻¹ • σ').PosSemidef)
    (hseq : ∀ j : ℕ, ∃ A B : Matrix m m ℂ, A.PosSemidef ∧ B.PosSemidef ∧
      Matrix.hermTraceInner B ρ = 1 ∧ 1 < Matrix.hermTraceInner A ρ ∧
      Matrix.hermTraceInner A ρ ≤ lam * mu ∧
      lam * mu - 1 / (j + 1 : ℝ) < Matrix.hermTraceInner A ρ ∧
      ∀ π ∈ F_in, Matrix.hermTraceInner B π • (lam • σ' - k • ρ') +
        Matrix.hermTraceInner A π • (k • ρ' - mu⁻¹ • σ') ∈ freeCone F_out) :
    ProbConvertsTo F_in F_out ρ ρ' := by
  choose A B hA hB hBρ hA_gt1 hA_le hA_approx hfree using hseq
  choose Φ s hs hΦ hΦρ using fun j ↦
    exists_freeOp_finite_dual_step hF_in hF_out hρ hmu (hA j) (hB j) (hBρ j) hM₁ hM₂ (hfree j)
  let a : ℕ → ℝ := fun j ↦ Matrix.hermTraceInner (A j) ρ
  let Y : ℕ → Matrix n n ℂ := fun j ↦ (mu⁻¹ * (lam * mu - a j)) • σ' + (a j - 1) • (k • ρ')
  have hY_tr : ∀ j, (Y j).trace.re = mu⁻¹ * (lam * mu - a j) + (a j - 1) * k := fun j ↦ by
    simp [Y, Matrix.trace_add, Matrix.trace_smul, Complex.real_smul, hσ'.trace, hρ'.trace]
  have ha_lim : Tendsto a atTop (𝓝 (lam * mu)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using
        (tendsto_const_nhds (x := lam * mu)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
      tendsto_const_nhds (fun j ↦ (hA_approx j).le) hA_le
  refine probConvertsTo_of_scaled_seq (mul_pos (sub_pos.mpr h1lt) hk) hs hΦ hΦρ
    (fun j ↦ by rw [hY_tr j]; nlinarith [inv_pos.mpr hmu, hA_le j, hA_gt1 j]) ?_ ?_
  · have h1 : Tendsto (fun j ↦ (mu⁻¹ * (lam * mu - a j)) • σ') atTop (𝓝 (0 : Matrix n n ℂ)) := by
      simpa only [sub_self, mul_zero, zero_smul] using ((tendsto_const_nhds (x := mu⁻¹)).mul
        ((tendsto_const_nhds (x := lam * mu)).sub ha_lim)).smul (tendsto_const_nhds (x := σ'))
    have h2 : Tendsto (fun j ↦ (a j - 1) • (k • ρ')) atTop (𝓝 (((lam * mu - 1) * k) • ρ')) := by
      simpa only [smul_smul] using
        (ha_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).smul (tendsto_const_nhds (x := k • ρ'))
    simpa only [zero_add] using h1.add h2
  · rw [show (fun j ↦ (Y j).trace.re) = _ from funext hY_tr]
    simpa only [sub_self, mul_zero, zero_add] using
      ((tendsto_const_nhds (x := mu⁻¹)).mul ((tendsto_const_nhds (x := lam * mu)).sub ha_lim)).add
        ((ha_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul (tendsto_const_nhds (x := k)))

private lemma probConvertsTo_of_inf_dual_seq {F_in : Set (Matrix m m ℂ)}
    {F_out : Set (Matrix n n ℂ)} (hF_in : ∀ σ ∈ F_in, σ.IsDensityMatrix)
    (hF_out : ∀ τ ∈ F_out, τ.IsDensityMatrix) {ρ : Matrix m m ℂ} {ρ' σ' : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix) (hσ' : σ'.IsDensityMatrix)
    {lam' : ℝ} (hlam' : 1 ≤ lam') (hM₂ : (lam' • σ' - ρ').PosSemidef)
    (hseq : ∀ j : ℕ, ∃ A B : Matrix m m ℂ, A.PosSemidef ∧ B.PosSemidef ∧
      Matrix.hermTraceInner B ρ = 1 ∧ Matrix.hermTraceInner A ρ < 1 / (j + 1 : ℝ) ∧
      ∀ π ∈ F_in, Matrix.hermTraceInner B π • ρ' +
        Matrix.hermTraceInner A π • (lam' • σ' - ρ') ∈ freeCone F_out) :
    ProbConvertsTo F_in F_out ρ ρ' := by
  choose A B hA hB hBρ hA_lt hfree using hseq
  choose Φ s hs hΦ hΦρ using fun j ↦
    exists_freeOp_inf_dual_step hF_in hF_out hρ hρ' (hA j) (hB j) (hBρ j) hM₂ (hfree j)
  let a : ℕ → ℝ := fun j ↦ Matrix.hermTraceInner (A j) ρ
  let Y : ℕ → Matrix n n ℂ := fun j ↦ a j • (lam' • σ' - ρ') + ρ'
  have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ (hA j).hermTraceInner_nonneg hρ.posSemidef
  have hY_tr : ∀ j, (Y j).trace.re = a j * (lam' - 1) + 1 := fun j ↦ by
    simp [Y, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Complex.real_smul,
      hσ'.trace, hρ'.trace]
  have ha_lim : Tendsto a atTop (𝓝 (0 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat ha_nn (fun j ↦ (hA_lt j).le)
  refine probConvertsTo_of_scaled_seq zero_lt_one hs hΦ hΦρ
    (fun j ↦ by rw [hY_tr j]; nlinarith [ha_nn j]) ?_ ?_
  · simpa only [zero_smul, zero_add, one_smul] using
      (ha_lim.smul (tendsto_const_nhds (x := lam' • σ' - ρ'))).add (tendsto_const_nhds (x := ρ'))
  · rw [show (fun j ↦ (Y j).trace.re) = _ from funext hY_tr]
    simpa only [zero_mul, zero_add] using
      (ha_lim.mul (tendsto_const_nhds (x := lam' - 1))).add (tendsto_const_nhds (x := (1 : ℝ)))

end MeasurePrepareHelpers

/-! ### 4. Sufficient and Necessary Conditions for Affine Resource Theories -/

section AffineSufficiency

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Affine sufficiency in the finite regime: if `projRobustness F_in ρ < ⊤` and
`projRobustness F_out ρ' ≤ projRobustness F_in ρ`, then `ProbConvertsTo F_in F_out ρ ρ'`. -/
theorem probConvertsTo_of_affine_of_projRobustness_le {F_in : Set (Matrix m m ℂ)}
    {F_out : Set (Matrix n n ℂ)} (hF_in : IsAffineResourceSet F_in) (hF_out : IsResourceSet F_out)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hfin : projRobustness F_in ρ < ⊤) (hle : projRobustness F_out ρ' ≤ projRobustness F_in ρ) :
    ProbConvertsTo F_in F_out ρ ρ' := by
  have hF_in_res := hF_in.toIsConvexResourceSet.toIsResourceSet
  rcases eq_or_lt_of_le (one_le_projRobustness hF_in_res.1 hρ) with h1 | hgt1
  · obtain ⟨Φ, hΦ, p, hp, heq⟩ := exists_exact_of_mem_out hF_in_res.1 hρ hρ'
      ((projRobustness_eq_one_iff hF_out hρ').mp
        (le_antisymm (h1 ▸ hle) (one_le_projRobustness hF_out.1 hρ')))
    exact probConvertsTo_of_exact hΦ hp hρ' heq
  · obtain ⟨σ', hσ', lam, mu, k, hmu, hk, h1lt, hlam_mu, hΩ, hM₁, hM₂⟩ :=
      finite_affine_witness hF_in_res hF_out hρ hρ' hgt1 hfin hle
    refine probConvertsTo_of_finite_dual_seq hF_in_res.1 hF_out.1 hρ hρ' (hF_out.1 σ' hσ')
      hmu hk h1lt hM₁ hM₂ fun j ↦ ?_
    obtain ⟨A, B, hA, hB, hBρ, hBA, h1, h2, h3⟩ := approx_dual_of_sSup_eq
      (fun X ↦ ∀ σ ∈ F_in, Matrix.hermTraceInner X σ = 0) h1lt hΩ
      (projRobustness_eq_sSup_affine_dual hF_in hρ) j
    exact ⟨A, B, hA, hB, hBρ, h1, h2, h3, fun π hπ ↦ mem_freeCone_finite_affine hσ' hlam_mu
      (hB.hermTraceInner_nonneg (hF_in_res.1 π hπ).posSemidef)
      (by have h0 := hBA π hπ; rw [Matrix.hermTraceInner_sub_left] at h0; linarith)⟩

/-- Affine sufficiency in the infinite projective robustness regime: if
`projRobustness F_in ρ = ⊤` and `robustness F_out ρ' < ⊤`, then
`ProbConvertsTo F_in F_out ρ ρ'`. -/
theorem probConvertsTo_of_affine_of_projRobustness_eq_top {F_in : Set (Matrix m m ℂ)}
    {F_out : Set (Matrix n n ℂ)} (hF_in : IsAffineResourceSet F_in) (hF_out : IsResourceSet F_out)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (htop : projRobustness F_in ρ = ⊤) (hR' : robustness F_out ρ' < ⊤) :
    ProbConvertsTo F_in F_out ρ ρ' := by
  have hF_in_dm := hF_in.toIsConvexResourceSet.toIsResourceSet.1
  obtain ⟨σ', hσ', hR'_eq⟩ :=
    exists_robustness_eq hF_out.1 hF_out.2 (nonempty_of_biInf_lt_top hR') ρ'
  obtain ⟨lam', _, _, hρ'_le⟩ := exists_le_of_rMax_lt_top (hR'_eq ▸ hR')
  have hlam' := one_le_of_isDensityMatrix_le_smul hρ' (hF_out.1 σ' hσ') hρ'_le
  refine probConvertsTo_of_inf_dual_seq hF_in_dm hF_out.1 hρ hρ' (hF_out.1 σ' hσ') hlam'
    (Matrix.le_iff.mp hρ'_le) fun j ↦ ?_
  have hlt : (projRobustness F_in ρ)⁻¹ < ENNReal.ofReal (1 / (j + 1 : ℝ)) := by
    rw [htop, ENNReal.inv_top]; exact ENNReal.ofReal_pos.mpr (by positivity)
  rw [inv_projRobustness_eq_sInf_affine_dual hF_in hρ] at hlt
  obtain ⟨_, ⟨A, B, hA, hB, hBρ, hAB, rfl⟩, hAlt⟩ := sInf_lt_iff.mp hlt
  exact ⟨A, B, hA, hB, hBρ, (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hAlt, fun π hπ ↦
    mem_freeCone_inf_affine hσ' (by linarith) (hB.hermTraceInner_nonneg (hF_in_dm π hπ).posSemidef)
      (by have h0 := hAB π hπ; rw [Matrix.hermTraceInner_sub_left] at h0; linarith)⟩

/-- Sufficient conditions for probabilistic free convertibility in affine resource theories. -/
theorem probConvertsTo_of_affine {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsAffineResourceSet F_in) (hF_out : IsResourceSet F_out) (hne_out : F_out.Nonempty)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hcond : (projRobustness F_in ρ < ⊤ ∧ projRobustness F_out ρ' ≤ projRobustness F_in ρ) ∨
      (projRobustness F_in ρ = ⊤ ∧ robustness F_out ρ' < ⊤) ∨ robustness F_in ρ = ⊤) :
    ProbConvertsTo F_in F_out ρ ρ' := by
  rcases hcond with ⟨hfin, hle⟩ | ⟨htop, hR'⟩ | hR
  · exact probConvertsTo_of_affine_of_projRobustness_le hF_in hF_out hρ hρ' hfin hle
  · exact probConvertsTo_of_affine_of_projRobustness_eq_top hF_in hF_out hρ hρ' htop hR'
  · exact probConvertsTo_of_robustness_eq_top hF_in.toIsConvexResourceSet hne_out hρ hρ' hR

/-- Necessary and sufficient characterization of probabilistic convertibility in affine resource
theories: when `robustness F_out ρ' < ⊤`, `ProbConvertsTo F_in F_out ρ ρ'` holds if and only if
`projRobustness F_out ρ' ≤ projRobustness F_in ρ`. -/
theorem probConvertsTo_iff_projRobustness_le_of_affine {F_in : Set (Matrix m m ℂ)}
    {F_out : Set (Matrix n n ℂ)} (hF_in : IsAffineResourceSet F_in) (hF_out : IsResourceSet F_out)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hR' : robustness F_out ρ' < ⊤) :
    ProbConvertsTo F_in F_out ρ ρ' ↔ projRobustness F_out ρ' ≤ projRobustness F_in ρ := by
  refine ⟨projRobustness_mono_probConvertsTo
    hF_in.toIsConvexResourceSet.toIsResourceSet hF_out hρ, fun hle ↦ ?_⟩
  rcases eq_or_lt_of_le (le_top (a := projRobustness F_in ρ)) with htop | hfin
  · exact probConvertsTo_of_affine_of_projRobustness_eq_top hF_in hF_out hρ hρ' htop hR'
  · exact probConvertsTo_of_affine_of_projRobustness_le hF_in hF_out hρ hρ' hfin hle

end AffineSufficiency

/-! ### 5. Sufficient Conditions for General Convex Resource Theories -/

section ConvexSufficiency

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- General convex sufficiency in the finite regime: if `projRobustness F_in ρ < ⊤` and
`freeProjRobustness F_out ρ' ≤ projRobustness F_in ρ`, then `ProbConvertsTo F_in F_out ρ ρ'`. -/
theorem probConvertsTo_of_convex_of_freeProjRobustness_le {F_in : Set (Matrix m m ℂ)}
    {F_out : Set (Matrix n n ℂ)} (hF_in : IsConvexResourceSet F_in)
    (hF_out : IsConvexResourceSet F_out) {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix) (hfin : projRobustness F_in ρ < ⊤)
    (hle : freeProjRobustness F_out ρ' ≤ projRobustness F_in ρ) :
    ProbConvertsTo F_in F_out ρ ρ' := by
  have hF_in_res := hF_in.toIsResourceSet; have hF_out_res := hF_out.toIsResourceSet
  rcases eq_or_lt_of_le (one_le_projRobustness hF_in_res.1 hρ) with h1 | hgt1
  · obtain ⟨Φ, hΦ, p, hp, heq⟩ := exists_exact_of_mem_out hF_in_res.1 hρ hρ'
      ((freeProjRobustness_eq_one_iff hF_out_res hρ').mp
        (le_antisymm (h1 ▸ hle) (one_le_freeProjRobustness hF_out_res.1 hρ')))
    exact probConvertsTo_of_exact hΦ hp hρ' heq
  · obtain ⟨σ', hσ', lam, mu, k, hmu, hk, h1lt, hlam_mu, hΩ, hM₁_cone, hM₂⟩ :=
      finite_convex_witness hF_in_res hF_out_res hρ hρ' hgt1 hfin hle
    refine probConvertsTo_of_finite_dual_seq hF_in_res.1 hF_out_res.1 hρ hρ' (hF_out_res.1 σ' hσ')
      hmu hk h1lt (freeCone_posSemidef hF_out_res.1 hM₁_cone) hM₂ fun j ↦ ?_
    obtain ⟨A, B, hA, hB, hBρ, hBA, h1, h2, h3⟩ := approx_dual_of_sSup_eq
      (· ∈ freeDualCone F_in) h1lt hΩ (projRobustness_eq_sSup_dual hF_in hρ) j
    exact ⟨A, B, hA, hB, hBρ, h1, h2, h3, fun π hπ ↦
      mem_freeCone_finite_convex hF_out.convex hσ' hM₁_cone hlam_mu
        (hA.hermTraceInner_nonneg (hF_in_res.1 π hπ).posSemidef)
        (by have h0 := hBA.2 π hπ; rwa [Matrix.hermTraceInner_sub_left] at h0)⟩

/-- General convex sufficiency in the infinite projective robustness regime: if
`projRobustness F_in ρ = ⊤` and `stdRobustness F_out ρ' < ⊤`, then
`ProbConvertsTo F_in F_out ρ ρ'`. -/
theorem probConvertsTo_of_convex_of_projRobustness_eq_top {F_in : Set (Matrix m m ℂ)}
    {F_out : Set (Matrix n n ℂ)} (hF_in : IsConvexResourceSet F_in)
    (hF_out : IsConvexResourceSet F_out) {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (htop : projRobustness F_in ρ = ⊤) (hR' : stdRobustness F_out ρ' < ⊤) :
    ProbConvertsTo F_in F_out ρ ρ' := by
  have hF_in_dm := hF_in.toIsResourceSet.1; have hF_out_dm := hF_out.toIsResourceSet.1
  obtain ⟨σ', hσ', hR'_eq⟩ := exists_stdRobustness_eq hF_out_dm hF_out.toIsResourceSet.2
    (nonempty_of_biInf_lt_top hR') ρ'
  obtain ⟨lam', _, _, hcone'⟩ :=
    exists_mem_of_rMaxFree_lt_top hF_out_dm hF_out.toIsResourceSet.2 (hR'_eq ▸ hR')
  have hM₂ : (lam' • σ' - ρ').PosSemidef := freeCone_posSemidef hF_out_dm hcone'
  have hlam' := one_le_of_isDensityMatrix_le_smul hρ' (hF_out_dm σ' hσ') (Matrix.le_iff.mpr hM₂)
  refine probConvertsTo_of_inf_dual_seq hF_in_dm hF_out_dm hρ hρ' (hF_out_dm σ' hσ') hlam'
    hM₂ fun j ↦ ?_
  have hlt : (projRobustness F_in ρ)⁻¹ < ENNReal.ofReal (1 / (j + 1 : ℝ)) := by
    rw [htop, ENNReal.inv_top]; exact ENNReal.ofReal_pos.mpr (by positivity)
  rw [inv_projRobustness_eq_sInf_dual hF_in hρ] at hlt
  obtain ⟨_, ⟨A, B, hA, hB, hBρ, hAB, rfl⟩, hAlt⟩ := sInf_lt_iff.mp hlt
  exact ⟨A, B, hA, hB, hBρ, (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hAlt, fun π hπ ↦
    mem_freeCone_inf_convex hF_out.convex hσ' hcone' (by linarith)
      (hB.hermTraceInner_nonneg (hF_in_dm π hπ).posSemidef)
      (by have h0 := hAB.2 π hπ; rwa [Matrix.hermTraceInner_sub_left] at h0)⟩

/-- Sufficient conditions for probabilistic free convertibility in general convex resource
theories. -/
theorem probConvertsTo_of_convex {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsConvexResourceSet F_in) (hF_out : IsConvexResourceSet F_out)
    (hne_out : F_out.Nonempty) {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hcond : (projRobustness F_in ρ < ⊤ ∧ freeProjRobustness F_out ρ' ≤ projRobustness F_in ρ) ∨
      (projRobustness F_in ρ = ⊤ ∧ stdRobustness F_out ρ' < ⊤) ∨ robustness F_in ρ = ⊤) :
    ProbConvertsTo F_in F_out ρ ρ' := by
  rcases hcond with ⟨hfin, hle⟩ | ⟨htop, hR'⟩ | hR
  · exact probConvertsTo_of_convex_of_freeProjRobustness_le hF_in hF_out hρ hρ' hfin hle
  · exact probConvertsTo_of_convex_of_projRobustness_eq_top hF_in hF_out hρ hρ' htop hR'
  · exact probConvertsTo_of_robustness_eq_top hF_in hne_out hρ hρ' hR

end ConvexSufficiency

/-! ### 6. Exact Nonzero-Probability Achievability -/

section ExactAchievability

private lemma continuous_hermTraceInner_left {m : Type*} [Fintype m] (B : Matrix m m ℂ) :
    Continuous (fun A : Matrix m m ℂ ↦ Matrix.hermTraceInner A B) := by
  have hlin : (fun A : Matrix m m ℂ ↦ Matrix.hermTraceInner A B) =
      Complex.reCLM.comp (((Matrix.traceLinearMap m ℂ ℂ).restrictScalars ℝ).comp
        (LinearMap.mulRight ℝ B)).toContinuousLinearMap := by ext A; rfl
  rw [hlin]; exact ContinuousLinearMap.continuous _

private lemma exists_projRobustness_dual_optimal_of_posDef_aux {m : Type*} [Fintype m]
    {F : Set (Matrix m m ℂ)} (hF_dm : ∀ σ ∈ F, σ.IsDensityMatrix)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (hpos : ρ.PosDef)
    (hfin : projRobustness F ρ < ⊤)
    {Q : Matrix m m ℂ → Prop} (hQ_closed : IsClosed {X : Matrix m m ℂ | Q X})
    (hdual : projRobustness F ρ =
      sSup {r : ℝ≥0∞ | ∃ A B : Matrix m m ℂ, A.PosSemidef ∧ B.PosSemidef ∧
        Matrix.hermTraceInner B ρ = 1 ∧ Q (B - A) ∧
        r = ENNReal.ofReal (Matrix.hermTraceInner A ρ)}) :
    ∃ A B : Matrix m m ℂ, A.PosSemidef ∧ B.PosSemidef ∧
      Matrix.hermTraceInner B ρ = 1 ∧ Q (B - A) ∧
      ENNReal.ofReal (Matrix.hermTraceInner A ρ) = projRobustness F ρ := by
  classical
  let c : ℝ := minEigenvalue ρ
  have hc_pos : 0 < c := (minEigenvalue_pos_iff_posDef hρ).mpr hpos
  have hc_le : c • (1 : Matrix m m ℂ) ≤ ρ := minEigenvalue_smul_one_le hρ.posSemidef
  have hbound : ∀ X : Matrix m m ℂ, X.PosSemidef →
      X ≤ (c⁻¹ * Matrix.hermTraceInner X ρ) • (1 : Matrix m m ℂ) := fun X hX ↦ by
    have hnn := hX.hermTraceInner_nonneg (Matrix.le_iff.mp hc_le)
    rw [Matrix.hermTraceInner_sub_right, Matrix.hermTraceInner_smul_right,
      show Matrix.hermTraceInner X 1 = X.trace.re by rw [Matrix.hermTraceInner_def, Matrix.mul_one]]
      at hnn
    have htr_le : X.trace.re ≤ c⁻¹ * Matrix.hermTraceInner X ρ := by
      rw [inv_mul_eq_div, le_div_iff₀ hc_pos]; linarith
    exact (posSemidef_le_trace_smul_one hX).trans (Matrix.le_iff.mpr (by
      rw [← sub_smul]; exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr htr_le)))
  let Ω : ℝ := (projRobustness F ρ).toReal
  have hΩ_eq : ENNReal.ofReal Ω = projRobustness F ρ := ENNReal.ofReal_toReal hfin.ne
  have hΩ_ge1 : 1 ≤ Ω := ENNReal.one_le_ofReal.mp (hΩ_eq.symm ▸ one_le_projRobustness hF_dm hρ)
  have happrox : ∀ j : ℕ, ∃ A B : Matrix m m ℂ, A.PosSemidef ∧ B.PosSemidef ∧
      Matrix.hermTraceInner B ρ = 1 ∧ Q (B - A) ∧
      Ω - 1 / (j + 1 : ℝ) < Matrix.hermTraceInner A ρ ∧ Matrix.hermTraceInner A ρ ≤ Ω := fun j ↦ by
    have ht_nn : 0 ≤ Ω - 1 / (j + 1 : ℝ) := sub_nonneg.mpr
      ((div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)).trans hΩ_ge1)
    have hlt : ENNReal.ofReal (Ω - 1 / (j + 1 : ℝ)) < projRobustness F ρ := by
      rw [← hΩ_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
        (sub_lt_self _ (by positivity))
    rw [hdual] at hlt
    obtain ⟨_, ⟨A, B, hA, hB, hBρ, hQ, rfl⟩, hAlt⟩ := lt_sSup_iff.mp hlt
    exact ⟨A, B, hA, hB, hBρ, hQ, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht_nn).mp hAlt,
      (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp
        (by rw [hΩ_eq, hdual]; exact le_sSup ⟨A, B, hA, hB, hBρ, hQ, rfl⟩)⟩
  choose A B hA hB hBρ hQ hA_gt hA_le using happrox
  let K : Set (Matrix m m ℂ) := Set.Icc 0 ((c⁻¹ * Ω) • (1 : Matrix m m ℂ))
  have hmemK : ∀ j, (A j, B j) ∈ K ×ˢ K := fun j ↦
    ⟨⟨Matrix.nonneg_iff_posSemidef.mpr (hA j), (hbound (A j) (hA j)).trans (Matrix.le_iff.mpr (by
        rw [← sub_smul]; exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr
          (mul_le_mul_of_nonneg_left (hA_le j) (inv_nonneg.mpr hc_pos.le)))))⟩,
     ⟨Matrix.nonneg_iff_posSemidef.mpr (hB j), (hbound (B j) (hB j)).trans (Matrix.le_iff.mpr (by
        rw [hBρ j, mul_one, ← sub_smul]
        exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr (by nlinarith [inv_pos.mpr hc_pos]))))⟩⟩
  obtain ⟨⟨A₀, B₀⟩, ⟨⟨hA₀_nn, _⟩, ⟨hB₀_nn, _⟩⟩, φ, hφ, hlim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hmemK
  have hA_lim : Tendsto (fun j ↦ A (φ j)) atTop (𝓝 A₀) := (continuous_fst.tendsto _).comp hlim
  have hB_lim : Tendsto (fun j ↦ B (φ j)) atTop (𝓝 B₀) := (continuous_snd.tendsto _).comp hlim
  have hB₀ρ : Matrix.hermTraceInner B₀ ρ = 1 :=
    tendsto_nhds_unique (((continuous_hermTraceInner_left ρ).tendsto B₀).comp hB_lim)
      (by simpa only [Function.comp_def, hBρ] using tendsto_const_nhds (x := (1 : ℝ)))
  have hA₀ρ : Matrix.hermTraceInner A₀ ρ = Ω :=
    tendsto_nhds_unique (((continuous_hermTraceInner_left ρ).tendsto A₀).comp hA_lim)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa only [Function.comp_def, sub_zero] using
          ((tendsto_const_nhds (x := Ω)).sub
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)))
        tendsto_const_nhds (fun j ↦ (hA_gt (φ j)).le) (fun j ↦ hA_le (φ j)))
  exact ⟨A₀, B₀, Matrix.nonneg_iff_posSemidef.mp hA₀_nn, Matrix.nonneg_iff_posSemidef.mp hB₀_nn,
    hB₀ρ, hQ_closed.mem_of_tendsto (hB_lim.sub hA_lim)
      (Filter.Eventually.of_forall fun j ↦ hQ (φ j)), by rw [hA₀ρ, hΩ_eq]⟩

/-- Attainment of the general conic dual of `projRobustness F ρ` when `ρ` is full rank and
`projRobustness F ρ < ⊤`. -/
theorem exists_projRobustness_dual_optimal_of_posDef {m : Type*} [Fintype m]
    {F : Set (Matrix m m ℂ)} (hF : IsConvexResourceSet F)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (hpos : ρ.PosDef)
    (hfin : projRobustness F ρ < ⊤) :
    ∃ A B : Matrix m m ℂ, A.PosSemidef ∧ B.PosSemidef ∧
      Matrix.hermTraceInner B ρ = 1 ∧ B - A ∈ freeDualCone F ∧
      ENNReal.ofReal (Matrix.hermTraceInner A ρ) = projRobustness F ρ := by
  have hclosed : IsClosed (freeDualCone F) := by
    have heq : freeDualCone F =
        (⋂ i : m, ⋂ j : m, {X : Matrix m m ℂ | star (X j i) = X i j}) ∩
          ⋂ σ ∈ F, {X : Matrix m m ℂ | 0 ≤ Matrix.hermTraceInner X σ} := by
      ext X; simp only [mem_freeDualCone_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        Matrix.IsHermitian]
      exact and_congr_left fun _ ↦ ⟨fun h i j ↦ congrFun (congrFun h i) j, fun h ↦ Matrix.ext h⟩
    rw [heq]
    exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq
      (continuous_star.comp ((continuous_apply i).comp (continuous_apply j)))
      ((continuous_apply j).comp (continuous_apply i))).inter
      (isClosed_biInter fun σ _ ↦ isClosed_le continuous_const (continuous_hermTraceInner_left σ))
  exact exists_projRobustness_dual_optimal_of_posDef_aux hF.toIsResourceSet.1 hρ hpos hfin
    hclosed (projRobustness_eq_sSup_dual hF hρ)

/-- Attainment of the affine equality-constrained dual of `projRobustness F ρ` when `ρ` is full
rank and `projRobustness F ρ < ⊤`. -/
theorem exists_projRobustness_affine_dual_optimal_of_posDef {m : Type*} [Fintype m]
    {F : Set (Matrix m m ℂ)} (hF : IsAffineResourceSet F)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (hpos : ρ.PosDef)
    (hfin : projRobustness F ρ < ⊤) :
    ∃ A B : Matrix m m ℂ, A.PosSemidef ∧ B.PosSemidef ∧
      Matrix.hermTraceInner B ρ = 1 ∧ (∀ σ ∈ F, Matrix.hermTraceInner (B - A) σ = 0) ∧
      ENNReal.ofReal (Matrix.hermTraceInner A ρ) = projRobustness F ρ := by
  have hclosed : IsClosed {X : Matrix m m ℂ | ∀ σ ∈ F, Matrix.hermTraceInner X σ = 0} := by
    rw [show {X : Matrix m m ℂ | ∀ σ ∈ F, Matrix.hermTraceInner X σ = 0} =
      ⋂ σ ∈ F, {X : Matrix m m ℂ | Matrix.hermTraceInner X σ = 0} by ext X; simp]
    exact isClosed_biInter fun σ _ ↦ isClosed_eq (continuous_hermTraceInner_left σ) continuous_const
  exact exists_projRobustness_dual_optimal_of_posDef_aux
    hF.toIsConvexResourceSet.toIsResourceSet.1 hρ hpos hfin hclosed
    (projRobustness_eq_sSup_affine_dual hF hρ)

/-- Attainment of the affine equality-constrained reciprocal dual at value `0` whenever
`weight F_in ρ = 0` for a nonempty affine resource set `F_in`. -/
theorem exists_affine_reciprocal_dual_zero_of_weight_eq_zero {m : Type*} [Fintype m]
    {F_in : Set (Matrix m m ℂ)} (hF : IsAffineResourceSet F_in) (hne : F_in.Nonempty)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (hw : weight F_in ρ = 0) :
    ∃ A B : Matrix m m ℂ, A.PosSemidef ∧ B.PosSemidef ∧
      Matrix.hermTraceInner A ρ = 0 ∧ Matrix.hermTraceInner B ρ = 1 ∧
      ∀ σ ∈ F_in, Matrix.hermTraceInner (A - B) σ = 0 := by
  classical
  let H := Matrix.HermFrobenius m
  let P : Matrix m m ℂ := suppProj ρ; let Q : Matrix m m ℂ := 1 - P
  have hP_sq := suppProj_mul_self ρ
  have hQ_psd : Q.PosSemidef := Matrix.le_iff.mp (suppProj_le_one ρ)
  let V : Submodule ℝ H := Submodule.span ℝ {X : H | X.toMatrix ∈ F_in}
  let S_P : Set H := {X : H | X.toMatrix.IsDensityMatrix ∧ P * X.toMatrix * P = X.toMatrix}
  have hS_conv : Convex ℝ S_P := by
    rintro X ⟨hX, hXP⟩ Y ⟨hY, hYP⟩ a b ha hb hab
    refine ⟨Matrix.isDensityMatrix_iff.mpr ⟨(hX.posSemidef.smul ha).add (hY.posSemidef.smul hb), by
      rw [map_add, map_smul, map_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        hX.trace, hY.trace, Complex.real_smul, Complex.real_smul, mul_one, mul_one,
        ← Complex.ofReal_add, hab, Complex.ofReal_one]⟩, by
      rw [map_add, map_smul, map_smul, Matrix.mul_add, Matrix.add_mul, mul_smul_comm,
        mul_smul_comm, smul_mul_assoc, smul_mul_assoc, hXP, hYP]⟩
  have hS_compact : IsCompact S_P :=
    (isCompact_closedBall (0 : H) 1).of_isClosed_subset
      (((isCompact_setOf_isDensityMatrix m).isClosed.preimage
        Matrix.HermFrobenius.continuous_toMatrix).inter (isClosed_eq
          ((continuous_const.mul Matrix.HermFrobenius.continuous_toMatrix).mul continuous_const)
          Matrix.HermFrobenius.continuous_toMatrix)) fun X ⟨hX, _⟩ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hnn := hX.posSemidef.hermTraceInner_nonneg (Matrix.le_iff.mp (isDensityMatrix_le_one hX))
      rw [Matrix.hermTraceInner_sub_right, Matrix.hermTraceInner_def, Matrix.mul_one,
        isDensityMatrix_re_trace hX, Matrix.hermTraceInner_def,
        ← Matrix.HermFrobenius.norm_sq_eq_re_trace_sq] at hnn
      nlinarith [norm_nonneg X]
  have hdisj : Disjoint S_P (V : Set H) := Set.disjoint_left.mpr fun X ⟨hX, hXP⟩ hXV ↦ by
    have hX_span : X.toMatrix ∈ Submodule.span ℝ F_in := by
      have hmap := Submodule.mem_map_of_mem (f := Matrix.HermFrobenius.toMatrix) hXV
      rw [Submodule.map_span] at hmap
      exact Submodule.span_mono (fun M hM ↦ by rcases hM with ⟨Z, hZ, rfl⟩; exact hZ) hmap
    have hX_mem : X.toMatrix ∈ F_in :=
      (isAffineResourceSet_iff_span hF X.toMatrix).mpr ⟨hX_span, hX.posSemidef, hX.trace⟩
    have hPX : P * X.toMatrix = X.toMatrix := by
      calc P * X.toMatrix = P * (P * X.toMatrix * P) := by rw [hXP]
        _ = (P * P) * X.toMatrix * P := by simp only [Matrix.mul_assoc]
        _ = X.toMatrix := by rw [hP_sq, hXP]
    have hov1 : stateOverlap F_in ρ = 1 :=
      le_antisymm (stateOverlap_le_one hF.toIsConvexResourceSet.toIsResourceSet.1 ρ) (by
        rw [stateOverlap_def]
        exact le_trans (by rw [Matrix.hermTraceInner_def, hPX, isDensityMatrix_re_trace hX,
            ENNReal.ofReal_one])
          (le_iSup_of_le X.toMatrix (le_iSup (fun _ : X.toMatrix ∈ F_in ↦ _) hX_mem)))
    exact ((stateOverlap_eq_one_iff_zero_lt_weight
      hF.toIsConvexResourceSet.toIsResourceSet hne hρ).mp hov1).ne' hw
  obtain ⟨f, u, v, hfu, huv, hfv⟩ := geometric_hahn_banach_compact_closed
    hS_conv hS_compact V.convex V.isClosed_of_finiteDimensional hdisj
  have hfV : ∀ X ∈ V, f X = 0 := fun X hX ↦ by
    by_contra hne0
    have hlt := hfv (((v - 1) / f X) • X) (V.smul_mem _ hX)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne0] at hlt; linarith
  have hv_neg : v < 0 := by simpa [hfV 0 V.zero_mem] using hfv 0 V.zero_mem
  let δ : ℝ := -u; have hδ : 0 < δ := by dsimp only [δ]; linarith
  let Y : H := -((InnerProductSpace.toDual ℝ H).symm f)
  have hY_inner : ∀ X : H, inner ℝ Y X = -f X := fun X ↦ by
    dsimp only [Y]; rw [inner_neg_left, InnerProductSpace.toDual_symm_apply]
  have hY_S : ∀ Z ∈ S_P, δ < inner ℝ Y Z := fun Z hZ ↦ by
    rw [hY_inner]; dsimp only [δ]; linarith [hfu Z hZ]
  have hY_F : ∀ σ ∈ F_in, Matrix.hermTraceInner Y.toMatrix σ = 0 := fun σ hσ ↦ by
    let Xσ : H := Matrix.HermFrobenius.ofIsHermitian σ
      (hF.toIsConvexResourceSet.toIsResourceSet.isDensityMatrix hσ).isHermitian
    have h0 : inner ℝ Y Xσ = 0 := by
      rw [hY_inner, hfV Xσ (Submodule.subset_span (by simpa [Xσ] using hσ)), neg_zero]
    rwa [Matrix.HermFrobenius.inner_eq_re_trace_mul, ← Matrix.hermTraceInner_def,
      Matrix.HermFrobenius.toMatrix_ofIsHermitian] at h0
  have hex_t : ∃ k : ℕ, (((k : ℝ) + 1) • Q + Y.toMatrix).PosSemidef := by
    by_contra hnone; push Not at hnone
    have hneg_unit : ∀ k : ℕ, ∃ ψ : EuclideanSpace ℂ m,
        ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ m) 1 ∧
        ((k : ℝ) + 1) * Matrix.hermTraceInner Q (pureState ψ) +
          Matrix.hermTraceInner Y.toMatrix (pureState ψ) < 0 := fun k ↦ by
      have hkh : (((k : ℝ) + 1) • Q + Y.toMatrix).IsHermitian :=
        (hQ_psd.smul (by positivity)).isHermitian.add Y.isHermitian_toMatrix
      have hnex : ∃ x : m → ℂ, (star x ⬝ᵥ (((k : ℝ) + 1) • Q + Y.toMatrix) *ᵥ x).re < 0 := by
        by_contra hall; push Not at hall
        exact hnone k (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hkh fun x ↦
          RCLike.nonneg_iff.mpr ⟨hall x, (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr
            (hkh.star_dotProduct_mulVec_comm x x)⟩)
      obtain ⟨x, hx⟩ := hnex
      let v : EuclideanSpace ℂ m := WithLp.toLp 2 x
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 ↦ by
        have hx0 : x = 0 := by simpa [v] using congrArg WithLp.ofLp hv0
        simp [hx0] at hx
      let ψ : EuclideanSpace ℂ m := (‖v‖⁻¹ : ℝ) • v
      have hψ_norm : ‖ψ‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le), inv_mul_cancel₀ hnv.ne']
      refine ⟨ψ, by simpa [Metric.mem_sphere, dist_zero_right] using hψ_norm, ?_⟩
      rw [← Matrix.hermTraceInner_smul_left, ← Matrix.hermTraceInner_add_left,
        hermTraceInner_pureState_right]
      have hscal : (star ψ.ofLp ⬝ᵥ (((k : ℝ) + 1) • Q + Y.toMatrix) *ᵥ ψ.ofLp).re =
          (‖v‖ ^ 2)⁻¹ * (star x ⬝ᵥ (((k : ℝ) + 1) • Q + Y.toMatrix) *ᵥ x).re := by
        change (star ((‖v‖⁻¹ : ℝ) • x) ⬝ᵥ _ *ᵥ ((‖v‖⁻¹ : ℝ) • x)).re = _
        rw [Matrix.mulVec_smul, star_smul, star_trivial, smul_dotProduct, dotProduct_smul,
          smul_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]; ring
      rw [hscal]; exact mul_neg_of_pos_of_neg (inv_pos.mpr (sq_pos_of_pos hnv)) hx
    choose ψ hψ_mem hψ_neg using hneg_unit
    obtain ⟨ψ₀, hψ₀_mem, φ, hφ, hψ_lim⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℂ m) 1).tendsto_subseq hψ_mem
    have hcont_ps : Continuous (pureState : EuclideanSpace ℂ m → Matrix m m ℂ) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        ((PiLp.continuous_apply 2 _ i).mul (continuous_star.comp (PiLp.continuous_apply 2 _ j)))
    have hps_lim : Tendsto (fun j ↦ pureState (ψ (φ j))) atTop (𝓝 (pureState ψ₀)) :=
      (hcont_ps.tendsto ψ₀).comp hψ_lim
    have ha_lim : Tendsto (fun j ↦ Matrix.hermTraceInner Q (pureState (ψ (φ j)))) atTop
        (𝓝 (Matrix.hermTraceInner Q (pureState ψ₀))) := by
      simpa only [Function.comp_def, Matrix.hermTraceInner_comm] using
        ((continuous_hermTraceInner_left Q).tendsto (pureState ψ₀)).comp hps_lim
    have hb_lim : Tendsto (fun j ↦ Matrix.hermTraceInner Y.toMatrix (pureState (ψ (φ j)))) atTop
        (𝓝 (Matrix.hermTraceInner Y.toMatrix (pureState ψ₀))) := by
      simpa only [Function.comp_def, Matrix.hermTraceInner_comm] using
        ((continuous_hermTraceInner_left Y.toMatrix).tendsto (pureState ψ₀)).comp hps_lim
    have hb₀_le : Matrix.hermTraceInner Y.toMatrix (pureState ψ₀) ≤ 0 :=
      le_of_tendsto hb_lim (Filter.Eventually.of_forall fun j ↦ by
        have h1 : 0 ≤ ((φ j : ℝ) + 1) * Matrix.hermTraceInner Q (pureState (ψ (φ j))) :=
          mul_nonneg (by positivity) (hQ_psd.hermTraceInner_nonneg (pureState_posSemidef _))
        linarith [hψ_neg (φ j)])
    have ha₀_eq : Matrix.hermTraceInner Q (pureState ψ₀) = 0 := by
      have hinv : Tendsto (fun j : ℕ ↦ ((φ j : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
        simpa only [Function.comp_def, one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      refine le_antisymm (le_of_tendsto_of_tendsto' ha_lim
        (by simpa only [mul_zero] using hb_lim.neg.mul hinv) fun j ↦ ?_)
        (hQ_psd.hermTraceInner_nonneg (pureState_posSemidef ψ₀))
      exact (le_mul_inv_iff₀ (by positivity : (0 : ℝ) < (φ j : ℝ) + 1)).mpr
        (by linarith [hψ_neg (φ j)])
    have hQmul : Q * pureState ψ₀ = 0 :=
      (hQ_psd.hermTraceInner_eq_zero_iff_mul_eq_zero (pureState_posSemidef ψ₀)).mp ha₀_eq
    have hPmul : P * pureState ψ₀ = pureState ψ₀ := by
      have hsub : pureState ψ₀ - P * pureState ψ₀ = 0 := by
        simpa [Q, Matrix.sub_mul, Matrix.one_mul] using hQmul
      exact (sub_eq_zero.mp hsub).symm
    have hmulP : pureState ψ₀ * P = pureState ψ₀ := by
      have hct := congrArg Matrix.conjTranspose hPmul
      rwa [Matrix.conjTranspose_mul, (pureState_posSemidef ψ₀).isHermitian.eq,
        (suppProj_isHermitian ρ).eq] at hct
    have hψ₀_norm : ‖ψ₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hψ₀_mem
    have hgt := hY_S (Matrix.HermFrobenius.outerSelf ψ₀)
      ⟨isDensityMatrix_pureState hψ₀_norm,
        by change P * pureState ψ₀ * P = pureState ψ₀; rw [hPmul, hmulP]⟩
    rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, ← Matrix.hermTraceInner_def] at hgt
    change δ < Matrix.hermTraceInner Y.toMatrix (pureState ψ₀) at hgt
    linarith
  obtain ⟨k, hB₀_psd⟩ := hex_t
  let A₀ : Matrix m m ℂ := ((k : ℝ) + 1) • Q
  let B₀ : Matrix m m ℂ := ((k : ℝ) + 1) • Q + Y.toMatrix
  have hA₀ρ : Matrix.hermTraceInner A₀ ρ = 0 := by
    dsimp only [A₀, Q]; rw [Matrix.hermTraceInner_smul_left, Matrix.hermTraceInner_sub_left,
      hermTraceInner_one_density hρ, hermTraceInner_suppProj_self hρ, sub_self, mul_zero]
  have hB₀ρ_pos : 0 < Matrix.hermTraceInner B₀ ρ := by
    have hgt := hY_S (Matrix.HermFrobenius.ofIsHermitian ρ hρ.isHermitian) ⟨hρ, by
      change P * ρ * P = ρ; rw [suppProj_mul hρ.isHermitian, mul_suppProj hρ.isHermitian]⟩
    rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, ← Matrix.hermTraceInner_def,
      Matrix.HermFrobenius.toMatrix_ofIsHermitian] at hgt
    dsimp only [B₀]; rw [Matrix.hermTraceInner_add_left, hA₀ρ, zero_add]; linarith
  let α : ℝ := Matrix.hermTraceInner B₀ ρ
  refine ⟨α⁻¹ • A₀, α⁻¹ • B₀, (hQ_psd.smul (by positivity)).smul (inv_nonneg.mpr hB₀ρ_pos.le),
    hB₀_psd.smul (inv_nonneg.mpr hB₀ρ_pos.le),
    by rw [Matrix.hermTraceInner_smul_left, hA₀ρ, mul_zero],
    by rw [Matrix.hermTraceInner_smul_left, inv_mul_cancel₀ hB₀ρ_pos.ne'], fun σ hσ ↦ ?_⟩
  rw [← smul_sub, show A₀ - B₀ = -Y.toMatrix by dsimp only [A₀, B₀]; abel,
    Matrix.hermTraceInner_smul_left, Matrix.hermTraceInner_neg_left, hY_F σ hσ, neg_zero, mul_zero]

private lemma projRobustness_eq_top_of_weight_eq_zero {m : Type*} [Fintype m]
    {F : Set (Matrix m m ℂ)} (hF : ∀ σ ∈ F, σ.IsDensityMatrix) {ρ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) (hw : weight F ρ = 0) : projRobustness F ρ = ⊤ := by
  have hle := robustness_mul_inv_weight_le_projRobustness F ρ
  rw [hw, ENNReal.inv_zero,
    ENNReal.mul_top (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_robustness hF hρ)))] at hle
  exact top_unique hle

section ExactChannels

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Exact nonzero-probability conversion in affine resource theories when `ρ` is full rank and
`projRobustness F_out ρ' ≤ projRobustness F_in ρ < ⊤`. -/
theorem exists_exact_of_affine_of_posDef {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsAffineResourceSet F_in) (hF_out : IsResourceSet F_out)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hpos : ρ.PosDef) (hfin : projRobustness F_in ρ < ⊤)
    (hle : projRobustness F_out ρ' ≤ projRobustness F_in ρ) :
    ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Φ ∧
      ∃ p : ℝ, 0 < p ∧ Φ ρ = p • ρ' := by
  have hF_in_res := hF_in.toIsConvexResourceSet.toIsResourceSet
  rcases eq_or_lt_of_le (one_le_projRobustness hF_in_res.1 hρ) with h1 | hgt1
  · exact exists_exact_of_mem_out hF_in_res.1 hρ hρ'
      ((projRobustness_eq_one_iff hF_out hρ').mp
        (le_antisymm (h1 ▸ hle) (one_le_projRobustness hF_out.1 hρ')))
  · obtain ⟨σ', hσ', lam, mu, k, hmu, hk, h1lt, hlam_mu, hΩ, hM₁, hM₂⟩ :=
      finite_affine_witness hF_in_res hF_out hρ hρ' hgt1 hfin hle
    obtain ⟨A, B, hA, hB, hBρ, hBA, hAρ_enn⟩ :=
      exists_projRobustness_affine_dual_optimal_of_posDef hF_in hρ hpos hfin
    have hAρ : Matrix.hermTraceInner A ρ = lam * mu :=
      (ENNReal.ofReal_eq_ofReal_iff (hA.hermTraceInner_nonneg hρ.posSemidef) (by positivity)).mp
        (hAρ_enn.trans hΩ.symm)
    obtain ⟨Φ, s, hs, hΦ, hΦρ⟩ := exists_freeOp_finite_dual_step hF_in_res.1 hF_out.1 hρ hmu
      hA hB hBρ hM₁ hM₂ fun π hπ ↦ mem_freeCone_finite_affine hσ' hlam_mu
        (hB.hermTraceInner_nonneg (hF_in_res.1 π hπ).posSemidef)
        (by have h0 := hBA π hπ; rw [Matrix.hermTraceInner_sub_left] at h0; linarith)
    refine ⟨Φ, hΦ, s⁻¹ * ((lam * mu - 1) * k),
      mul_pos (inv_pos.mpr hs) (mul_pos (sub_pos.mpr h1lt) hk), ?_⟩
    rw [hΦρ, hAρ, sub_self, mul_zero, zero_smul, zero_add, smul_smul, smul_smul, mul_assoc]

/-- Exact nonzero-probability conversion in general convex resource theories when `ρ` is full rank
and `freeProjRobustness F_out ρ' ≤ projRobustness F_in ρ < ⊤`. -/
theorem exists_exact_of_convex_of_posDef {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsConvexResourceSet F_in) (hF_out : IsConvexResourceSet F_out)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hpos : ρ.PosDef) (hfin : projRobustness F_in ρ < ⊤)
    (hle : freeProjRobustness F_out ρ' ≤ projRobustness F_in ρ) :
    ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Φ ∧
      ∃ p : ℝ, 0 < p ∧ Φ ρ = p • ρ' := by
  have hF_in_res := hF_in.toIsResourceSet; have hF_out_res := hF_out.toIsResourceSet
  rcases eq_or_lt_of_le (one_le_projRobustness hF_in_res.1 hρ) with h1 | hgt1
  · exact exists_exact_of_mem_out hF_in_res.1 hρ hρ'
      ((freeProjRobustness_eq_one_iff hF_out_res hρ').mp
        (le_antisymm (h1 ▸ hle) (one_le_freeProjRobustness hF_out_res.1 hρ')))
  · obtain ⟨σ', hσ', lam, mu, k, hmu, hk, h1lt, hlam_mu, hΩ, hM₁_cone, hM₂⟩ :=
      finite_convex_witness hF_in_res hF_out_res hρ hρ' hgt1 hfin hle
    obtain ⟨A, B, hA, hB, hBρ, hBA, hAρ_enn⟩ :=
      exists_projRobustness_dual_optimal_of_posDef hF_in hρ hpos hfin
    have hAρ : Matrix.hermTraceInner A ρ = lam * mu :=
      (ENNReal.ofReal_eq_ofReal_iff (hA.hermTraceInner_nonneg hρ.posSemidef) (by positivity)).mp
        (hAρ_enn.trans hΩ.symm)
    obtain ⟨Φ, s, hs, hΦ, hΦρ⟩ := exists_freeOp_finite_dual_step hF_in_res.1 hF_out_res.1 hρ hmu
      hA hB hBρ (freeCone_posSemidef hF_out_res.1 hM₁_cone) hM₂ fun π hπ ↦
        mem_freeCone_finite_convex hF_out.convex hσ' hM₁_cone hlam_mu
          (hA.hermTraceInner_nonneg (hF_in_res.1 π hπ).posSemidef)
          (by have h0 := hBA.2 π hπ; rwa [Matrix.hermTraceInner_sub_left] at h0)
    refine ⟨Φ, hΦ, s⁻¹ * ((lam * mu - 1) * k),
      mul_pos (inv_pos.mpr hs) (mul_pos (sub_pos.mpr h1lt) hk), ?_⟩
    rw [hΦρ, hAρ, sub_self, mul_zero, zero_smul, zero_add, smul_smul, smul_smul, mul_assoc]

/-- Exact nonzero-probability conversion in general convex resource theories when
`weight F_in ρ = 0` and `stdRobustness F_out ρ' < ⊤`. -/
theorem exists_exact_of_convex_of_weight_eq_zero {F_in : Set (Matrix m m ℂ)}
    {F_out : Set (Matrix n n ℂ)} (hF_in : IsConvexResourceSet F_in)
    (hF_out : IsConvexResourceSet F_out) {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hw : weight F_in ρ = 0) (hR' : stdRobustness F_out ρ' < ⊤) :
    ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Φ ∧
      ∃ p : ℝ, 0 < p ∧ Φ ρ = p • ρ' := by
  have hF_in_dm := hF_in.toIsResourceSet.1; have hF_out_dm := hF_out.toIsResourceSet.1
  have hne_out := nonempty_of_biInf_lt_top hR'
  rcases F_in.eq_empty_or_nonempty with rfl | hne_in
  · exact exists_exact_of_robustness_eq_top hF_in hne_out hρ hρ' (by simp [robustness_def])
  · obtain ⟨σ', hσ', hR'_eq⟩ :=
      exists_stdRobustness_eq hF_out_dm hF_out.toIsResourceSet.2 hne_out ρ'
    obtain ⟨lam', _, _, hcone'⟩ :=
      exists_mem_of_rMaxFree_lt_top hF_out_dm hF_out.toIsResourceSet.2 (hR'_eq ▸ hR')
    have hM₂ : (lam' • σ' - ρ').PosSemidef := freeCone_posSemidef hF_out_dm hcone'
    have hlam' := one_le_of_isDensityMatrix_le_smul hρ' (hF_out_dm σ' hσ') (Matrix.le_iff.mpr hM₂)
    have hov_lt1 : stateOverlap F_in ρ < 1 := lt_of_le_of_ne (stateOverlap_le_one hF_in_dm ρ)
      fun h1 ↦ ((stateOverlap_eq_one_iff_zero_lt_weight
        hF_in.toIsResourceSet hne_in hρ).mp h1).ne' hw
    let ζ : ℝ := (stateOverlap F_in ρ).toReal
    have hζ_nn : 0 ≤ ζ := ENNReal.toReal_nonneg
    have h1sub : 0 < 1 - ζ := sub_pos.mpr (by
      simpa only [ENNReal.toReal_one] using
        (ENNReal.toReal_lt_toReal (hov_lt1.trans_le le_top).ne ENNReal.one_ne_top).mpr hov_lt1)
    let A : Matrix m m ℂ := (ζ / (1 - ζ)) • (1 - suppProj ρ)
    have hAρ : Matrix.hermTraceInner A ρ = 0 := by
      dsimp only [A]; rw [Matrix.hermTraceInner_smul_left, Matrix.hermTraceInner_sub_left,
        hermTraceInner_one_density hρ, hermTraceInner_suppProj_self hρ, sub_self, mul_zero]
    obtain ⟨Φ, s, hs, hΦ, hΦρ⟩ := exists_freeOp_inf_dual_step hF_in_dm hF_out_dm hρ hρ'
      ((Matrix.le_iff.mp (suppProj_le_one ρ)).smul (div_nonneg hζ_nn h1sub.le))
      (suppProj_posSemidef ρ) (hermTraceInner_suppProj_self hρ) hM₂ fun π hπ ↦ by
        have hBπ_le : Matrix.hermTraceInner (suppProj ρ) π ≤ ζ :=
          (ENNReal.ofReal_le_ofReal_iff hζ_nn).mp (by
            rw [ENNReal.ofReal_toReal (hov_lt1.trans_le le_top).ne, stateOverlap_def]
            exact le_iSup_of_le π (le_iSup (fun _ : π ∈ F_in ↦ _) hπ))
        have hABπ : 0 ≤ Matrix.hermTraceInner A π - Matrix.hermTraceInner (suppProj ρ) π := by
          dsimp only [A]; rw [Matrix.hermTraceInner_smul_left, Matrix.hermTraceInner_sub_left,
            hermTraceInner_one_density (hF_in_dm π hπ),
            show ζ / (1 - ζ) * (1 - Matrix.hermTraceInner (suppProj ρ) π) -
              Matrix.hermTraceInner (suppProj ρ) π =
              (ζ - Matrix.hermTraceInner (suppProj ρ) π) / (1 - ζ) by
              field_simp [h1sub.ne']; ring]
          exact div_nonneg (sub_nonneg.mpr hBπ_le) h1sub.le
        exact mem_freeCone_inf_convex hF_out.convex hσ' hcone' (by linarith)
          ((suppProj_posSemidef ρ).hermTraceInner_nonneg (hF_in_dm π hπ).posSemidef) hABπ
    exact ⟨Φ, hΦ, s⁻¹, inv_pos.mpr hs, by rw [hΦρ, hAρ, zero_smul, zero_add]⟩

/-- Exact nonzero-probability conversion in affine resource theories when `weight F_in ρ = 0` and
`robustness F_out ρ' < ⊤`. -/
theorem exists_exact_of_affine_of_weight_eq_zero {F_in : Set (Matrix m m ℂ)}
    {F_out : Set (Matrix n n ℂ)} (hF_in : IsAffineResourceSet F_in) (hF_out : IsResourceSet F_out)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hw : weight F_in ρ = 0) (hR' : robustness F_out ρ' < ⊤) :
    ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Φ ∧
      ∃ p : ℝ, 0 < p ∧ Φ ρ = p • ρ' := by
  have hF_in_dm := hF_in.toIsConvexResourceSet.toIsResourceSet.1
  have hne_out := nonempty_of_biInf_lt_top hR'
  rcases F_in.eq_empty_or_nonempty with rfl | hne_in
  · exact exists_exact_of_robustness_eq_top hF_in.toIsConvexResourceSet hne_out hρ hρ'
      (by simp [robustness_def])
  · obtain ⟨σ', hσ', hR'_eq⟩ := exists_robustness_eq hF_out.1 hF_out.2 hne_out ρ'
    obtain ⟨lam', _, _, hρ'_le⟩ := exists_le_of_rMax_lt_top (hR'_eq ▸ hR')
    have hlam' := one_le_of_isDensityMatrix_le_smul hρ' (hF_out.1 σ' hσ') hρ'_le
    obtain ⟨A, B, hA, hB, hAρ, hBρ, hAB⟩ :=
      exists_affine_reciprocal_dual_zero_of_weight_eq_zero hF_in hne_in hρ hw
    obtain ⟨Φ, s, hs, hΦ, hΦρ⟩ := exists_freeOp_inf_dual_step hF_in_dm hF_out.1 hρ hρ'
      hA hB hBρ (Matrix.le_iff.mp hρ'_le) fun π hπ ↦ mem_freeCone_inf_affine hσ' (by linarith)
        (hB.hermTraceInner_nonneg (hF_in_dm π hπ).posSemidef)
        (by have h0 := hAB π hπ; rw [Matrix.hermTraceInner_sub_left] at h0; linarith)
    exact ⟨Φ, hΦ, s⁻¹, inv_pos.mpr hs, by rw [hΦρ, hAρ, zero_smul, zero_add]⟩

/-- Exact nonzero-probability achievability in affine resource theories: under the affine
probabilistic convertibility conditions, if `ρ` is full rank with `projRobustness F_in ρ < ⊤` or
`weight F_in ρ = 0`, then a single free operation achieves `Φ ρ = p • ρ'` with `p > 0`. -/
theorem exists_exact_of_affine_of_achiev_omega {F_in : Set (Matrix m m ℂ)}
    {F_out : Set (Matrix n n ℂ)} (hF_in : IsAffineResourceSet F_in) (hF_out : IsResourceSet F_out)
    (hne_out : F_out.Nonempty) {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hcond : (projRobustness F_in ρ < ⊤ ∧ projRobustness F_out ρ' ≤ projRobustness F_in ρ) ∨
      (projRobustness F_in ρ = ⊤ ∧ robustness F_out ρ' < ⊤) ∨ robustness F_in ρ = ⊤)
    (hach : (ρ.PosDef ∧ projRobustness F_in ρ < ⊤) ∨ weight F_in ρ = 0) :
    ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Φ ∧
      ∃ p : ℝ, 0 < p ∧ Φ ρ = p • ρ' := by
  rcases hcond with ⟨hfin, hle⟩ | ⟨htop, hR'⟩ | hR
  · rcases hach with ⟨hpos, _⟩ | hw
    · exact exists_exact_of_affine_of_posDef hF_in hF_out hρ hρ' hpos hfin hle
    · exact absurd (projRobustness_eq_top_of_weight_eq_zero
        hF_in.toIsConvexResourceSet.toIsResourceSet.1 hρ hw) hfin.ne
  · rcases hach with ⟨_, hfin⟩ | hw
    · exact absurd htop hfin.ne
    · exact exists_exact_of_affine_of_weight_eq_zero hF_in hF_out hρ hρ' hw hR'
  · exact exists_exact_of_robustness_eq_top hF_in.toIsConvexResourceSet hne_out hρ hρ' hR

/-- Exact nonzero-probability achievability in general convex resource theories: under the general
convex probabilistic convertibility conditions, if `ρ` is full rank with
`projRobustness F_in ρ < ⊤` or `weight F_in ρ = 0`, then a single free operation achieves
`Φ ρ = p • ρ'` with `p > 0`. -/
theorem exists_exact_of_convex_of_achiev_omega {F_in : Set (Matrix m m ℂ)}
    {F_out : Set (Matrix n n ℂ)} (hF_in : IsConvexResourceSet F_in)
    (hF_out : IsConvexResourceSet F_out) (hne_out : F_out.Nonempty)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hcond : (projRobustness F_in ρ < ⊤ ∧ freeProjRobustness F_out ρ' ≤ projRobustness F_in ρ) ∨
      (projRobustness F_in ρ = ⊤ ∧ stdRobustness F_out ρ' < ⊤) ∨ robustness F_in ρ = ⊤)
    (hach : (ρ.PosDef ∧ projRobustness F_in ρ < ⊤) ∨ weight F_in ρ = 0) :
    ∃ Φ : Matrix m m ℂ →CP Matrix n n ℂ, IsFreeOp F_in F_out Φ ∧
      ∃ p : ℝ, 0 < p ∧ Φ ρ = p • ρ' := by
  rcases hcond with ⟨hfin, hle⟩ | ⟨htop, hR'⟩ | hR
  · rcases hach with ⟨hpos, _⟩ | hw
    · exact exists_exact_of_convex_of_posDef hF_in hF_out hρ hρ' hpos hfin hle
    · exact absurd (projRobustness_eq_top_of_weight_eq_zero
        hF_in.toIsResourceSet.1 hρ hw) hfin.ne
  · rcases hach with ⟨_, hfin⟩ | hw
    · exact absurd htop hfin.ne
    · exact exists_exact_of_convex_of_weight_eq_zero hF_in hF_out hρ hρ' hw hR'
  · exact exists_exact_of_robustness_eq_top hF_in hne_out hρ hρ' hR

end ExactChannels

end ExactAchievability

/-! ### 7. Interconvertibility of Infinite-Robustness States -/

section Interconvertibility

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- In affine resource theories, any two states with infinite projective robustness and finite
generalised robustness are probabilistically interconvertible. -/
theorem probConvertsTo_interconvertible_of_affine_of_projRobustness_eq_top
    {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsAffineResourceSet F_in) (hF_out : IsAffineResourceSet F_out)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hΩ : projRobustness F_in ρ = ⊤) (hΩ' : projRobustness F_out ρ' = ⊤)
    (hR : robustness F_in ρ < ⊤) (hR' : robustness F_out ρ' < ⊤) :
    ProbConvertsTo F_in F_out ρ ρ' ∧ ProbConvertsTo F_out F_in ρ' ρ :=
  ⟨probConvertsTo_of_affine_of_projRobustness_eq_top hF_in
      hF_out.toIsConvexResourceSet.toIsResourceSet hρ hρ' hΩ hR',
    probConvertsTo_of_affine_of_projRobustness_eq_top hF_out
      hF_in.toIsConvexResourceSet.toIsResourceSet hρ' hρ hΩ' hR⟩

/-- In general convex resource theories, any two states with infinite projective robustness and
finite standard robustness are probabilistically interconvertible. -/
theorem probConvertsTo_interconvertible_of_convex_of_projRobustness_eq_top
    {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    (hF_in : IsConvexResourceSet F_in) (hF_out : IsConvexResourceSet F_out)
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hΩ : projRobustness F_in ρ = ⊤) (hΩ' : projRobustness F_out ρ' = ⊤)
    (hR : stdRobustness F_in ρ < ⊤) (hR' : stdRobustness F_out ρ' < ⊤) :
    ProbConvertsTo F_in F_out ρ ρ' ∧ ProbConvertsTo F_out F_in ρ' ρ :=
  ⟨probConvertsTo_of_convex_of_projRobustness_eq_top hF_in hF_out hρ hρ' hΩ hR',
    probConvertsTo_of_convex_of_projRobustness_eq_top hF_out hF_in hρ' hρ hΩ' hR⟩

/-- Combined interconvertibility corollary: two states with infinite projective robustness are
probabilistically interconvertible in both affine (finite `robustness`) and general convex
(finite `stdRobustness`) resource theories. -/
theorem probConvertsTo_interconvertible_of_projRobustness_eq_top
    {F_in : Set (Matrix m m ℂ)} {F_out : Set (Matrix n n ℂ)}
    {ρ : Matrix m m ℂ} {ρ' : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hΩ : projRobustness F_in ρ = ⊤) (hΩ' : projRobustness F_out ρ' = ⊤)
    (hreg : (IsAffineResourceSet F_in ∧ IsAffineResourceSet F_out ∧
        robustness F_in ρ < ⊤ ∧ robustness F_out ρ' < ⊤) ∨
      (IsConvexResourceSet F_in ∧ IsConvexResourceSet F_out ∧
        stdRobustness F_in ρ < ⊤ ∧ stdRobustness F_out ρ' < ⊤)) :
    ProbConvertsTo F_in F_out ρ ρ' ∧ ProbConvertsTo F_out F_in ρ' ρ := by
  rcases hreg with ⟨hF_in, hF_out, hR, hR'⟩ | ⟨hF_in, hF_out, hR, hR'⟩
  · exact probConvertsTo_interconvertible_of_affine_of_projRobustness_eq_top
      hF_in hF_out hρ hρ' hΩ hΩ' hR hR'
  · exact probConvertsTo_interconvertible_of_convex_of_projRobustness_eq_top
      hF_in hF_out hρ hρ' hΩ hΩ' hR hR'

end Interconvertibility

end Papers.arxiv_2112_11321
