/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Dohyun Kim, Hansol Park,
   "Existence and emergent dynamics of quadratically separable states to the Lohe tensor model",
   arXiv:2103.17029, https://arxiv.org/abs/2103.17029, DOI: https://doi.org/10.1137/21m1409664.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Swarm Double Sphere and Generalized Lohe Matrix Models (`arXiv:2103.17029` §2.1)

Formalization of `main.tex` §2.1 (`ll. 207–253`):
the swarm double sphere (SDS) model (`Eq. (2.1)`), its rank-2 real generalized Lohe matrix
(LM) formulation (`Eq. (2.2)`–`Eq. (2.3)`), norm/sphere conservation, global forward
existence and uniqueness on `[0, ∞)`, and the equivalence via completely separable rank-1 tensors
(`T i t = u i t ⊗ v i t`, Proposition 2.1).

## Main declarations

- `norm_eq_one_of_hasDerivWithinAt_sphere_sq`, `norm_eq_norm_zero_of_inner_deriv_eq_zero`,
  `pi_globalForward_of_sphereTrapping`, `potential_nonneg_of_le_one`.
- `sdsRhsU`, `sdsRhsV`, `inner_sdsRhsU`, `inner_sdsRhsV`, `sds_sphere_invariance`,
  `sds_eqOn_Ici`, `sds_existsUnique_globalForward`.
- `vecOuterProd`, `frobenius_inner_vecOuterProd`, `frobenius_norm_vecOuterProd`,
  `lmFreeFlow`, `lmRhs`, `lm_inner_rhs_eq_zero`, `lm_norm_conservation`, `lm_eqOn_Ici`,
  `lm_existsUnique_globalForward`, `prop2_1_sds_to_lm`, `prop2_1_lm_to_sds`.

## Source correspondence

- `Eq. (2.1)` (`ll. 209–220`): `sdsRhsU`, `sdsRhsV`, `sds_sphere_invariance`,
  `sds_existsUnique_globalForward`.
- `Eq. (2.2)`–`Eq. (2.3)` (`ll. 227–242`): `lmFreeFlow`, `lmRhs`,
  `lm_norm_conservation`, `lm_existsUnique_globalForward`.
- Proposition 2.1 (`ll. 235–252`): `prop2_1_sds_to_lm`, `prop2_1_lm_to_sds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_17029

open Filter Matrix
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius

/-! ### Shared ODE Invariance & Trapping Helpers -/

private lemma inner_toEuclideanLin_self_eq_zero_of_transpose_eq_neg {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : Aᵀ = -A) (x : EuclideanSpace ℝ ι) :
    ⟪x, Matrix.toEuclideanLin A x⟫_ℝ = 0 := by
  have h1 : ⟪x, Matrix.toEuclideanLin A x⟫_ℝ = -⟪x, Matrix.toEuclideanLin A x⟫_ℝ := calc
    _ = ⟪(Matrix.toEuclideanLin A).adjoint x, x⟫_ℝ := (LinearMap.adjoint_inner_left _ x x).symm
    _ = ⟪Matrix.toEuclideanLin Aᵀ x, x⟫_ℝ := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial]
    _ = -⟪x, Matrix.toEuclideanLin A x⟫_ℝ := by
        rw [hA, map_neg, LinearMap.neg_apply, inner_neg_left, real_inner_comm]
  linarith

/-- Unit-norm preservation on `[0, T)` whenever the radial inner product of `f` and its right-hand
derivative factors as `c s * (1 - ‖f s‖ ^ 2)` with continuous `c`. -/
theorem norm_eq_one_of_hasDerivWithinAt_sphere_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ → ℝ} {T : ℝ} {f f' : ℝ → E} (hx0 : ‖f 0‖ = 1)
    (hf : ∀ s ∈ Set.Ico (0 : ℝ) T, HasDerivWithinAt f (f' s) (Set.Ici 0) s)
    (hc : ContinuousOn c (Set.Ico (0 : ℝ) T))
    (hinner : ∀ s ∈ Set.Ico (0 : ℝ) T, ⟪f s, f' s⟫_ℝ = c s * (1 - ‖f s‖ ^ 2)) :
    ∀ t ∈ Set.Ico (0 : ℝ) T, ‖f t‖ = 1 := fun t ht ↦ by
  by_cases ht0 : t = 0; · subst ht0; exact hx0
  have hcf : ContinuousOn f (Set.Icc 0 t) := fun s hs ↦
    (hf s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩).continuousWithinAt.mono Set.Icc_subset_Ici_self
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc.image_of_continuousOn (hc.mono (Set.Icc_subset_Ico_right ht.2)).abs).bddAbove
  let W : ℝ → ℝ := fun s ↦ (‖f s‖ ^ 2 - 1) ^ 2
  have hWd : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt W (-4 * c s * W s) (Set.Ici s) s := fun s hs ↦ by
    have hsT : s ∈ Set.Ico (0 : ℝ) T := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2.le⟩
    have hn : HasDerivWithinAt (fun r ↦ ‖f r‖ ^ 2) (2 * ⟪f s, f' s⟫_ℝ) (Set.Ici s) s := by
      simpa [real_inner_self_eq_norm_sq, two_mul, real_inner_comm] using
        ODE.hasDerivWithinAt_norm_sq ((hf s hsT).mono (Set.Ici_subset_Ici.mpr hs.1))
    convert (hn.sub_const 1).pow 2 using 1; rw [hinner s hsT]; dsimp only [W]; ring
  have hW_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := -(4 * max M 0))
    (((hcf.norm.pow 2).sub continuousOn_const).pow 2) hWd (fun s hs ↦ by
      have hneg := (neg_le_abs (c s)).trans
        ((hM ⟨s, Set.Ico_subset_Icc_self hs, rfl⟩).trans (le_max_left M 0))
      dsimp only [Pi.pow_apply, Pi.sub_apply, W]; nlinarith [sq_nonneg (‖f s‖ ^ 2 - 1)])
    (Set.right_mem_Icc.mpr ht.1)
  have hsq1 : ‖f t‖ ^ 2 = 1 := sub_eq_zero.mp <| sq_eq_zero_iff.mp <| le_antisymm
    (by simpa [W, hx0] using hW_le) (sq_nonneg _)
  nlinarith [norm_nonneg (f t)]

/-- Norm conservation on `[0, T)` whenever `⟪f s, f' s⟫_ℝ = 0` everywhere on `[0, T)`. -/
theorem norm_eq_norm_zero_of_inner_deriv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f f' : ℝ → E} {T : ℝ}
    (hf : ∀ s ∈ Set.Ico (0 : ℝ) T, HasDerivWithinAt f (f' s) (Set.Ici 0) s)
    (hinner : ∀ s ∈ Set.Ico (0 : ℝ) T, ⟪f s, f' s⟫_ℝ = 0) :
    ∀ t ∈ Set.Ico (0 : ℝ) T, ‖f t‖ = ‖f 0‖ := fun t ht ↦ by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0; · rfl
  have hd : ∀ r ∈ Set.Icc (0 : ℝ) t,
      HasDerivWithinAt (fun s ↦ ‖f s‖ ^ 2) 0 (Set.Icc 0 t) r := fun r hr ↦ by
    have hrT : r ∈ Set.Ico (0 : ℝ) T := ⟨hr.1, hr.2.trans_lt ht.2⟩
    have hfIcc : HasDerivWithinAt f (f' r) (Set.Icc 0 t) r :=
      (hf r hrT).mono Set.Icc_subset_Ici_self
    have hn : HasDerivWithinAt (fun s ↦ ‖f s‖ ^ 2)
        (⟪f r, f' r⟫_ℝ + ⟪f' r, f r⟫_ℝ) (Set.Icc 0 t) r := by
      simpa only [real_inner_self_eq_norm_sq] using hfIcc.inner ℝ hfIcc
    exact hn.congr_deriv (by rw [hinner r hrT, zero_add, real_inner_comm, hinner r hrT])
  have hconst := (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun r ↦ ‖f r‖ ^ 2) (fun r hr ↦ (hd r hr).differentiableWithinAt)
    (fun r hr ↦ by
      simpa only [ContinuousLinearMap.toSpanSingleton_zero] using
        (hd r hr).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc ht0 r hr))
    (Set.right_mem_Icc.mpr ht0.le) (Set.left_mem_Icc.mpr ht0.le)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hconst

/-- Global forward existence, norm conservation, and uniqueness on `[0, ∞)` for a `C¹` vector field
on `Fin N → G` that is everywhere orthogonal to each component state. -/
theorem pi_globalForward_of_sphereTrapping {N : ℕ} {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [ProperSpace G] {rhs : (Fin N → G) → (Fin N → G)}
    (hrhs : ContDiff ℝ 1 rhs) (x₀ : Fin N → G) (hi : ∀ x : Fin N → G, ∀ i, ⟪x i, rhs x i⟫_ℝ = 0) :
    ∃ x : Fin N → ℝ → G, (∀ i, x i 0 = x₀ i) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ i,
        ‖x i t‖ = ‖x₀ i‖ ∧ HasDerivAt (x i) (rhs (fun j ↦ x j t) i) t) ∧
      (∀ x' : Fin N → ℝ → G, (∀ i, x' i 0 = x₀ i) → (∀ t ∈ Set.Ici (0 : ℝ), ∀ i,
        HasDerivWithinAt (x' i) (rhs (fun j ↦ x' j t) i) (Set.Ici 0) t) →
        ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, x' i t = x i t) := by
  let K : Set (Fin N → G) := Set.pi Set.univ fun i ↦ Metric.sphere 0 ‖x₀ i‖
  obtain ⟨γ, hγ0, hγ_sol, _⟩ := ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ
    hrhs.contDiffOn (Set.mem_univ x₀) (isCompact_univ_pi fun i ↦ isCompact_sphere 0 ‖x₀ i‖)
    (Set.subset_univ K) (fun _ δ _ hδ0 hδ_ode _ ht i _ ↦ by
      rw [mem_sphere_zero_iff_norm, norm_eq_norm_zero_of_inner_deriv_eq_zero
        (fun s hs ↦ hasDerivWithinAt_pi.1 (hδ_ode s hs).2 i) (fun s _ ↦ hi (δ s) i) _ ht, hδ0])
  exact ⟨fun i t ↦ γ t i, fun i ↦ congr_fun hγ0 i,
    fun t ht i ↦ ⟨mem_sphere_zero_iff_norm.1 ((hγ_sol t ht).2.1 i (Set.mem_univ _)),
      hasDerivAt_pi.1 (hγ_sol t ht).2.2 i⟩,
    fun x' h0 hx' t ht i ↦ congr_fun (ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hrhs.contDiffOn
      (fun s hs ↦ ⟨trivial, hasDerivWithinAt_pi.2 (hx' s hs)⟩) (fun s hs ↦ ⟨trivial,
        hasDerivWithinAt_pi.2 fun j ↦ (hasDerivAt_pi.1 (hγ_sol s hs).2.2 j).hasDerivWithinAt⟩)
      (funext fun j ↦ (h0 j).trans (congr_fun hγ0 j).symm) ht) i⟩

/-- Nonnegativity of normalized pair-potential `1 - N⁻² ∑ i j, c i j` whenever `c i j ≤ 1`. -/
theorem potential_nonneg_of_le_one {N : ℕ} [NeZero N] (c : Fin N → Fin N → ℝ)
    (hc : ∀ i j, c i j ≤ 1) : 0 ≤ 1 - ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, c i j := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsum : ∑ i : Fin N, ∑ j : Fin N, c i j ≤ (N : ℝ) ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hc i j).trans_eq <| by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  linarith [(mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ((N : ℝ) ^ 2)⁻¹)).trans_eq
    (inv_mul_cancel₀ (pow_ne_zero 2 hN.ne'))]

/-! ### 1. Swarm Double Sphere (SDS) Model -/

section SDS

variable {N : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Right-hand side for `u`-agents in the swarm double sphere (SDS) model. -/
@[expose] noncomputable def sdsRhsU [DecidableEq ι₁] (Ω : Fin N → Matrix ι₁ ι₁ ℝ) (κ : ℝ)
    (u : Fin N → EuclideanSpace ℝ ι₁) (v : Fin N → EuclideanSpace ℝ ι₂) (i : Fin N) :
    EuclideanSpace ℝ ι₁ := Matrix.toEuclideanLin (Ω i) (u i) +
  (κ / (N : ℝ)) • ∑ j : Fin N, ⟪v i, v j⟫_ℝ • (u j - ⟪u i, u j⟫_ℝ • u i)

/-- Defining equality for `sdsRhsU`. -/
theorem sdsRhsU_def [DecidableEq ι₁] (Ω : Fin N → Matrix ι₁ ι₁ ℝ) (κ : ℝ)
    (u : Fin N → EuclideanSpace ℝ ι₁) (v : Fin N → EuclideanSpace ℝ ι₂) :
    sdsRhsU Ω κ u v = fun i ↦ Matrix.toEuclideanLin (Ω i) (u i) +
      (κ / (N : ℝ)) • ∑ j : Fin N, ⟪v i, v j⟫_ℝ • (u j - ⟪u i, u j⟫_ℝ • u i) := rfl

@[simp, grind =] theorem sdsRhsU_apply [DecidableEq ι₁] (Ω : Fin N → Matrix ι₁ ι₁ ℝ) (κ : ℝ)
    (u : Fin N → EuclideanSpace ℝ ι₁) (v : Fin N → EuclideanSpace ℝ ι₂) (i : Fin N) :
    sdsRhsU Ω κ u v i = Matrix.toEuclideanLin (Ω i) (u i) +
      (κ / (N : ℝ)) • ∑ j : Fin N, ⟪v i, v j⟫_ℝ • (u j - ⟪u i, u j⟫_ℝ • u i) := rfl

/-- Right-hand side for `v`-agents in the swarm double sphere (SDS) model. -/
@[expose] noncomputable def sdsRhsV [DecidableEq ι₂] (Λ : Fin N → Matrix ι₂ ι₂ ℝ) (κ : ℝ)
    (u : Fin N → EuclideanSpace ℝ ι₁) (v : Fin N → EuclideanSpace ℝ ι₂) (i : Fin N) :
    EuclideanSpace ℝ ι₂ := Matrix.toEuclideanLin (Λ i) (v i) +
  (κ / (N : ℝ)) • ∑ j : Fin N, ⟪u i, u j⟫_ℝ • (v j - ⟪v i, v j⟫_ℝ • v i)

/-- Defining equality for `sdsRhsV`. -/
theorem sdsRhsV_def [DecidableEq ι₂] (Λ : Fin N → Matrix ι₂ ι₂ ℝ) (κ : ℝ)
    (u : Fin N → EuclideanSpace ℝ ι₁) (v : Fin N → EuclideanSpace ℝ ι₂) :
    sdsRhsV Λ κ u v = fun i ↦ Matrix.toEuclideanLin (Λ i) (v i) +
      (κ / (N : ℝ)) • ∑ j : Fin N, ⟪u i, u j⟫_ℝ • (v j - ⟪v i, v j⟫_ℝ • v i) := rfl

@[simp, grind =] theorem sdsRhsV_apply [DecidableEq ι₂] (Λ : Fin N → Matrix ι₂ ι₂ ℝ) (κ : ℝ)
    (u : Fin N → EuclideanSpace ℝ ι₁) (v : Fin N → EuclideanSpace ℝ ι₂) (i : Fin N) :
    sdsRhsV Λ κ u v i = Matrix.toEuclideanLin (Λ i) (v i) +
      (κ / (N : ℝ)) • ∑ j : Fin N, ⟪u i, u j⟫_ℝ • (v j - ⟪v i, v j⟫_ℝ • v i) := rfl

/-- Radial projection of `sdsRhsU` onto `u i`. -/
theorem inner_sdsRhsU [DecidableEq ι₁] {Ω : Fin N → Matrix ι₁ ι₁ ℝ} (κ : ℝ)
    (u : Fin N → EuclideanSpace ℝ ι₁) (v : Fin N → EuclideanSpace ℝ ι₂) (i : Fin N)
    (hΩ : (Ω i)ᵀ = -(Ω i)) : ⟪u i, sdsRhsU Ω κ u v i⟫_ℝ =
      (κ / (N : ℝ)) * (∑ j : Fin N, ⟪v i, v j⟫_ℝ * ⟪u i, u j⟫_ℝ) * (1 - ‖u i‖ ^ 2) := by
  rw [sdsRhsU_apply, inner_add_right, inner_toEuclideanLin_self_eq_zero_of_transpose_eq_neg hΩ,
    zero_add, inner_smul_right, inner_sum]
  simp only [inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, Finset.sum_mul,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Radial projection of `sdsRhsV` onto `v i`. -/
theorem inner_sdsRhsV [DecidableEq ι₂] {Λ : Fin N → Matrix ι₂ ι₂ ℝ} (κ : ℝ)
    (u : Fin N → EuclideanSpace ℝ ι₁) (v : Fin N → EuclideanSpace ℝ ι₂) (i : Fin N)
    (hΛ : (Λ i)ᵀ = -(Λ i)) : ⟪v i, sdsRhsV Λ κ u v i⟫_ℝ =
      (κ / (N : ℝ)) * (∑ j : Fin N, ⟪u i, u j⟫_ℝ * ⟪v i, v j⟫_ℝ) * (1 - ‖v i‖ ^ 2) :=
  inner_sdsRhsU κ v u i hΛ

variable [DecidableEq ι₁] [DecidableEq ι₂]

private lemma sds_sphere_invariance_Ico {Ω : Fin N → Matrix ι₁ ι₁ ℝ} {Λ : Fin N → Matrix ι₂ ι₂ ℝ}
    {κ T : ℝ} {u : Fin N → ℝ → EuclideanSpace ℝ ι₁} {v : Fin N → ℝ → EuclideanSpace ℝ ι₂}
    (hΩ : ∀ i, (Ω i)ᵀ = -(Ω i)) (hΛ : ∀ i, (Λ i)ᵀ = -(Λ i))
    (hu0 : ∀ i, ‖u i 0‖ = 1) (hv0 : ∀ i, ‖v i 0‖ = 1)
    (hu : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ i,
      HasDerivWithinAt (u i) (sdsRhsU Ω κ (fun j ↦ u j s) (fun j ↦ v j s) i) (Set.Ici 0) s)
    (hv : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ i,
      HasDerivWithinAt (v i) (sdsRhsV Λ κ (fun j ↦ u j s) (fun j ↦ v j s) i) (Set.Ici 0) s) :
    ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ i, ‖u i t‖ = 1 ∧ ‖v i t‖ = 1 := fun t ht i ↦
  let hcu : ∀ j, ContinuousOn (u j) (Set.Ico 0 T) :=
    fun j s hs ↦ (hu s hs j).continuousWithinAt.mono Set.Ico_subset_Ici_self
  let hcv : ∀ j, ContinuousOn (v j) (Set.Ico 0 T) :=
    fun j s hs ↦ (hv s hs j).continuousWithinAt.mono Set.Ico_subset_Ici_self
  ⟨norm_eq_one_of_hasDerivWithinAt_sphere_sq (hu0 i) (fun s hs ↦ hu s hs i)
      (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ ↦
        ((hcv i).inner (hcv j)).mul ((hcu i).inner (hcu j))))
      (fun s _ ↦ inner_sdsRhsU κ (fun j ↦ u j s) (fun j ↦ v j s) i (hΩ i)) t ht,
    norm_eq_one_of_hasDerivWithinAt_sphere_sq (hv0 i) (fun s hs ↦ hv s hs i)
      (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ ↦
        ((hcu i).inner (hcu j)).mul ((hcv i).inner (hcv j))))
      (fun s _ ↦ inner_sdsRhsV κ (fun j ↦ u j s) (fun j ↦ v j s) i (hΛ i)) t ht⟩

/-- Global sphere conservation on `[0, ∞)` for any forward solution of the SDS model. -/
theorem sds_sphere_invariance {Ω : Fin N → Matrix ι₁ ι₁ ℝ} {Λ : Fin N → Matrix ι₂ ι₂ ℝ}
    {κ : ℝ} {u : Fin N → ℝ → EuclideanSpace ℝ ι₁} {v : Fin N → ℝ → EuclideanSpace ℝ ι₂}
    (hΩ : ∀ i, (Ω i)ᵀ = -(Ω i)) (hΛ : ∀ i, (Λ i)ᵀ = -(Λ i))
    (hu0 : ∀ i, ‖u i 0‖ = 1) (hv0 : ∀ i, ‖v i 0‖ = 1)
    (hu : ∀ s ∈ Set.Ici (0 : ℝ), ∀ i,
      HasDerivWithinAt (u i) (sdsRhsU Ω κ (fun j ↦ u j s) (fun j ↦ v j s) i) (Set.Ici 0) s)
    (hv : ∀ s ∈ Set.Ici (0 : ℝ), ∀ i,
      HasDerivWithinAt (v i) (sdsRhsV Λ κ (fun j ↦ u j s) (fun j ↦ v j s) i) (Set.Ici 0) s) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, ‖u i t‖ = 1 ∧ ‖v i t‖ = 1 := fun t ht i ↦
  sds_sphere_invariance_Ico hΩ hΛ hu0 hv0 (fun s hs ↦ hu s hs.1) (fun s hs ↦ hv s hs.1)
    t ⟨ht, lt_add_one t⟩ i

private lemma contDiff_sdsRhsU {l m : Type*} [Fintype l] [DecidableEq l] [Fintype m]
    (M : Fin N → Matrix l l ℝ) (κ : ℝ) : ContDiff ℝ 1
      (fun q : (Fin N → EuclideanSpace ℝ l) × (Fin N → EuclideanSpace ℝ m) ↦
        sdsRhsU M κ q.1 q.2) := contDiff_pi.2 fun i ↦ by
  have h1 : ∀ j, ContDiff ℝ 1
      (fun q : (Fin N → EuclideanSpace ℝ l) × (Fin N → EuclideanSpace ℝ m) ↦ q.1 j) :=
    fun j ↦ (contDiff_apply ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ l) j).comp contDiff_fst
  have h2 : ∀ j, ContDiff ℝ 1
      (fun q : (Fin N → EuclideanSpace ℝ l) × (Fin N → EuclideanSpace ℝ m) ↦ q.2 j) :=
    fun j ↦ (contDiff_apply ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ m) j).comp contDiff_snd
  exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) (M i)).contDiff.comp (h1 i)).add
    ((ContDiff.sum fun j _ ↦ ((h2 i).inner ℝ (h2 j)).smul
      ((h1 j).sub (((h1 i).inner ℝ (h1 j)).smul (h1 i)))).const_smul (κ / (N : ℝ)))

private lemma contDiff_sdsRhs (Ω : Fin N → Matrix ι₁ ι₁ ℝ) (Λ : Fin N → Matrix ι₂ ι₂ ℝ)
    (κ : ℝ) : ContDiff ℝ 1
      (fun p : (Fin N → EuclideanSpace ℝ ι₁) × (Fin N → EuclideanSpace ℝ ι₂) ↦
        (sdsRhsU Ω κ p.1 p.2, sdsRhsV Λ κ p.1 p.2)) := by
  have hv : ContDiff ℝ 1
      (fun p : (Fin N → EuclideanSpace ℝ ι₁) × (Fin N → EuclideanSpace ℝ ι₂) ↦
        sdsRhsV Λ κ p.1 p.2) := contDiff_pi.2 fun i ↦ by
    have h1 : ∀ j, ContDiff ℝ 1
        (fun q : (Fin N → EuclideanSpace ℝ ι₁) × (Fin N → EuclideanSpace ℝ ι₂) ↦ q.1 j) :=
      fun j ↦ (contDiff_apply ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ ι₁) j).comp contDiff_fst
    have h2 : ∀ j, ContDiff ℝ 1
        (fun q : (Fin N → EuclideanSpace ℝ ι₁) × (Fin N → EuclideanSpace ℝ ι₂) ↦ q.2 j) :=
      fun j ↦ (contDiff_apply ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ ι₂) j).comp contDiff_snd
    exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Λ i)).contDiff.comp (h2 i)).add
      ((ContDiff.sum fun j _ ↦ ((h1 i).inner ℝ (h1 j)).smul
        ((h2 j).sub (((h2 i).inner ℝ (h2 j)).smul (h2 i)))).const_smul (κ / (N : ℝ)))
  exact (contDiff_sdsRhsU Ω κ).prodMk hv

/-- Uniqueness of forward solutions to the SDS model on `[0, ∞)`. -/
theorem sds_eqOn_Ici {Ω : Fin N → Matrix ι₁ ι₁ ℝ} {Λ : Fin N → Matrix ι₂ ι₂ ℝ} {κ : ℝ}
    {u₁ u₂ : Fin N → ℝ → EuclideanSpace ℝ ι₁} {v₁ v₂ : Fin N → ℝ → EuclideanSpace ℝ ι₂}
    (h0u : ∀ i, u₁ i 0 = u₂ i 0) (h0v : ∀ i, v₁ i 0 = v₂ i 0)
    (hu₁ : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i,
      HasDerivWithinAt (u₁ i) (sdsRhsU Ω κ (fun j ↦ u₁ j t) (fun j ↦ v₁ j t) i) (Set.Ici 0) t)
    (hv₁ : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i,
      HasDerivWithinAt (v₁ i) (sdsRhsV Λ κ (fun j ↦ u₁ j t) (fun j ↦ v₁ j t) i) (Set.Ici 0) t)
    (hu₂ : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i,
      HasDerivWithinAt (u₂ i) (sdsRhsU Ω κ (fun j ↦ u₂ j t) (fun j ↦ v₂ j t) i) (Set.Ici 0) t)
    (hv₂ : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i,
      HasDerivWithinAt (v₂ i) (sdsRhsV Λ κ (fun j ↦ u₂ j t) (fun j ↦ v₂ j t) i) (Set.Ici 0) t) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, u₁ i t = u₂ i t ∧ v₁ i t = v₂ i t := fun _ ht i ↦
  have hpt := congr_arg (fun p : (Fin N → EuclideanSpace ℝ ι₁) × (Fin N → EuclideanSpace ℝ ι₂) ↦
    (p.1 i, p.2 i)) <| ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ
      (contDiff_sdsRhs Ω Λ κ).contDiffOn
      (fun s hs ↦ ⟨trivial, (hasDerivWithinAt_pi.2 (hu₁ s hs)).prodMk
        (hasDerivWithinAt_pi.2 (hv₁ s hs))⟩)
      (fun s hs ↦ ⟨trivial, (hasDerivWithinAt_pi.2 (hu₂ s hs)).prodMk
        (hasDerivWithinAt_pi.2 (hv₂ s hs))⟩) (Prod.ext (funext h0u) (funext h0v)) ht
  ⟨congr_arg Prod.fst hpt, congr_arg Prod.snd hpt⟩

/-- Global forward existence and uniqueness on `[0, ∞)` for the SDS model. -/
theorem sds_existsUnique_globalForward {Ω : Fin N → Matrix ι₁ ι₁ ℝ} {Λ : Fin N → Matrix ι₂ ι₂ ℝ}
    (κ : ℝ) (u₀ : Fin N → EuclideanSpace ℝ ι₁) (v₀ : Fin N → EuclideanSpace ℝ ι₂)
    (hΩ : ∀ i, (Ω i)ᵀ = -(Ω i)) (hΛ : ∀ i, (Λ i)ᵀ = -(Λ i))
    (hu0 : ∀ i, ‖u₀ i‖ = 1) (hv0 : ∀ i, ‖v₀ i‖ = 1) :
    ∃ (u : Fin N → ℝ → EuclideanSpace ℝ ι₁) (v : Fin N → ℝ → EuclideanSpace ℝ ι₂),
      (∀ i, u i 0 = u₀ i ∧ v i 0 = v₀ i) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ i, ‖u i t‖ = 1 ∧ ‖v i t‖ = 1 ∧
        HasDerivAt (u i) (sdsRhsU Ω κ (fun j ↦ u j t) (fun j ↦ v j t) i) t ∧
        HasDerivAt (v i) (sdsRhsV Λ κ (fun j ↦ u j t) (fun j ↦ v j t) i) t) ∧
      (∀ (u' : Fin N → ℝ → EuclideanSpace ℝ ι₁) (v' : Fin N → ℝ → EuclideanSpace ℝ ι₂),
        (∀ i, u' i 0 = u₀ i ∧ v' i 0 = v₀ i) →
        (∀ t ∈ Set.Ici (0 : ℝ), ∀ i, HasDerivWithinAt (u' i)
          (sdsRhsU Ω κ (fun j ↦ u' j t) (fun j ↦ v' j t) i) (Set.Ici 0) t) →
        (∀ t ∈ Set.Ici (0 : ℝ), ∀ i, HasDerivWithinAt (v' i)
          (sdsRhsV Λ κ (fun j ↦ u' j t) (fun j ↦ v' j t) i) (Set.Ici 0) t) →
        ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, u' i t = u i t ∧ v' i t = v i t) := by
  let K : Set ((Fin N → EuclideanSpace ℝ ι₁) × (Fin N → EuclideanSpace ℝ ι₂)) :=
    (Set.pi Set.univ fun _ ↦ Metric.sphere 0 1) ×ˢ (Set.pi Set.univ fun _ ↦ Metric.sphere 0 1)
  obtain ⟨γ, hγ0, hγ_sol, _⟩ := ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ
    (contDiff_sdsRhs Ω Λ κ).contDiffOn (Set.mem_univ (u₀, v₀))
    ((isCompact_univ_pi fun _ ↦ isCompact_sphere 0 1).prod
      (isCompact_univ_pi fun _ ↦ isCompact_sphere 0 1)) (Set.subset_univ K)
    (fun _ δ _ hδ0 hδ_ode t ht ↦ by
      have hinv := sds_sphere_invariance_Ico hΩ hΛ
        (fun i ↦ by rw [congr_fun (congr_arg Prod.fst hδ0) i]; exact hu0 i)
        (fun i ↦ by rw [congr_fun (congr_arg Prod.snd hδ0) i]; exact hv0 i)
        (fun s hs i ↦ hasDerivWithinAt_pi.1 (hδ_ode s hs).2.fst i)
        (fun s hs i ↦ hasDerivWithinAt_pi.1 (hδ_ode s hs).2.snd i) t ht
      exact ⟨fun i _ ↦ mem_sphere_zero_iff_norm.2 (hinv i).1,
        fun i _ ↦ mem_sphere_zero_iff_norm.2 (hinv i).2⟩)
  exact ⟨fun i t ↦ (γ t).1 i, fun i t ↦ (γ t).2 i,
    fun i ↦ ⟨congr_arg (fun p ↦ p.1 i) hγ0, congr_arg (fun p ↦ p.2 i) hγ0⟩,
    fun t ht i ↦ ⟨mem_sphere_zero_iff_norm.1 ((hγ_sol t ht).2.1.1 i (Set.mem_univ _)),
      mem_sphere_zero_iff_norm.1 ((hγ_sol t ht).2.1.2 i (Set.mem_univ _)),
      hasDerivAt_pi.1 (hγ_sol t ht).2.2.fst i, hasDerivAt_pi.1 (hγ_sol t ht).2.2.snd i⟩,
    fun u' v' h0 hu' hv' t ht i ↦ sds_eqOn_Ici
      (fun j ↦ (h0 j).1.trans (congr_arg (fun p ↦ p.1 j) hγ0).symm)
      (fun j ↦ (h0 j).2.trans (congr_arg (fun p ↦ p.2 j) hγ0).symm) hu' hv'
      (fun s hs j ↦ (hasDerivAt_pi.1 (hγ_sol s hs).2.2.fst j).hasDerivWithinAt)
      (fun s hs j ↦ (hasDerivAt_pi.1 (hγ_sol s hs).2.2.snd j).hasDerivWithinAt) t ht i⟩

end SDS

/-! ### 2. Generalized Lohe Matrix (LM) Model & Rank-1 Equivalence -/

section LoheMatrix

variable {N : ℕ} {ι₁ ι₂ : Type*}

/-- Rank-1 real outer product `u ⊗ v` as a `Matrix ι₁ ι₂ ℝ`. -/
@[expose] def vecOuterProd (u : EuclideanSpace ℝ ι₁) (v : EuclideanSpace ℝ ι₂) :
    Matrix ι₁ ι₂ ℝ :=
  Matrix.of fun a b ↦ u a * v b

/-- Defining equality for `vecOuterProd`. -/
theorem vecOuterProd_def (u : EuclideanSpace ℝ ι₁) (v : EuclideanSpace ℝ ι₂) :
    vecOuterProd u v = Matrix.of fun a b ↦ u a * v b := rfl

@[simp, grind =] theorem vecOuterProd_apply (u : EuclideanSpace ℝ ι₁) (v : EuclideanSpace ℝ ι₂)
    (a : ι₁) (b : ι₂) : vecOuterProd u v a b = u a * v b := rfl

variable [Fintype ι₁] [Fintype ι₂]

/-- Frobenius inner product of two rank-1 real outer products factors as `⟪u₁, u₂⟫ * ⟪v₁, v₂⟫`. -/
theorem frobenius_inner_vecOuterProd (u₁ u₂ : EuclideanSpace ℝ ι₁)
    (v₁ v₂ : EuclideanSpace ℝ ι₂) :
    ⟪vecOuterProd u₁ v₁, vecOuterProd u₂ v₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ * ⟪v₁, v₂⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [vecOuterProd_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem frobenius_norm_vecOuterProd (u : EuclideanSpace ℝ ι₁) (v : EuclideanSpace ℝ ι₂) :
    ‖vecOuterProd u v‖ = ‖u‖ * ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg u) (norm_nonneg v)), mul_pow,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    frobenius_inner_vecOuterProd]

private lemma vecOuterProd_mul_transpose_mul_vecOuterProd (u₁ u₂ u₃ : EuclideanSpace ℝ ι₁)
    (v₁ v₂ v₃ : EuclideanSpace ℝ ι₂) : vecOuterProd u₁ v₁ * (vecOuterProd u₂ v₂)ᵀ *
      vecOuterProd u₃ v₃ = (⟪v₂, v₁⟫_ℝ * ⟪u₂, u₃⟫_ℝ) • vecOuterProd u₁ v₃ := by
  ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, vecOuterProd_apply,
    Matrix.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  calc ∑ c : ι₁, (∑ d : ι₂, (u₁ a * v₁ d) * (u₂ c * v₂ d)) * (u₃ c * v₃ b)
      = ∑ c : ι₁, ∑ d : ι₂, (v₁ d * v₂ d) * (u₃ c * u₂ c) * (u₁ a * v₃ b) :=
        Finset.sum_congr rfl fun c _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun d _ ↦ by ring
    _ = ∑ d : ι₂, ∑ c : ι₁, (v₁ d * v₂ d) * (u₃ c * u₂ c) * (u₁ a * v₃ b) := Finset.sum_comm
    _ = ((∑ d : ι₂, v₁ d * v₂ d) * ∑ c : ι₁, u₃ c * u₂ c) * (u₁ a * v₃ b) := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]

private noncomputable def realFrobToPiCLE (l m : Type*) [Fintype l] [Fintype m] :
    Matrix l m ℝ ≃L[ℝ] (l → m → ℝ) :=
  let toL : Matrix l m ℝ →ₗ[ℝ] (l → m → ℝ) :=
    { toFun := fun M a b ↦ M a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let invL : (l → m → ℝ) →ₗ[ℝ] Matrix l m ℝ :=
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  { toLinearEquiv := LinearEquiv.ofLinearMap toL invL rfl rfl
    continuous_toFun := AddMonoidHomClass.continuous_of_bound toL 1 fun M ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg M)]; intro a
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg M)]; intro b
      exact Matrix.norm_apply_le_frobenius_norm M a b
    continuous_invFun := AddMonoidHomClass.continuous_of_bound invL
        (Real.sqrt (Fintype.card l * Fintype.card m : ℝ)) fun f ↦ by
      have hsq :
          ‖invL f‖ ^ 2 ≤ (Real.sqrt (Fintype.card l * Fintype.card m : ℝ) * ‖f‖) ^ 2 := by
        rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
          mul_pow, Real.sq_sqrt (by positivity)]
        simp only [Real.rpow_two]
        calc ∑ a : l, ∑ b : m, ‖invL f a b‖ ^ 2
            ≤ ∑ _a : l, ∑ _b : m, ‖f‖ ^ 2 :=
              Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
                pow_le_pow_left₀ (norm_nonneg _)
                  ((norm_le_pi_norm (f a) b).trans (norm_le_pi_norm f a)) 2
          _ = (Fintype.card l * Fintype.card m : ℝ) * ‖f‖ ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      exact le_of_sq_le_sq hsq (by positivity) }

private noncomputable def realFrobToEucCLM (l m : Type*) [Fintype l] [Fintype m] :
    Matrix l m ℝ →L[ℝ] EuclideanSpace ℝ (l × m) :=
  let lm : Matrix l m ℝ →ₗ[ℝ] EuclideanSpace ℝ (l × m) :=
    { toFun := fun M ↦ WithLp.toLp 2 fun p : l × m ↦ M p.1 p.2
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := lm
    cont := AddMonoidHomClass.continuous_of_bound lm 1 fun M ↦ by
      have hsq : ‖lm M‖ ^ 2 = ‖M‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
          Fintype.sum_prod_type]
        simp_rw [Real.rpow_two]; rfl
      rw [one_mul]; exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le }

private lemma realFrobToEucCLM_inner {l m : Type*} [Fintype l] [Fintype m]
    (A B : Matrix l m ℝ) :
    ⟪realFrobToEucCLM l m A, realFrobToEucCLM l m B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [PiLp.inner_apply, Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type]
  simp only [RCLike.inner_apply, conj_trivial]; exact Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma realFrobToEucCLM_norm {l m : Type*} [Fintype l] [Fintype m] (A : Matrix l m ℝ) :
    ‖realFrobToEucCLM l m A‖ = ‖A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, realFrobToEucCLM_inner]

/-- Free-flow linear operator `T ↦ Ω i * T + T * (Λ i)ᵀ` in the LM model. -/
@[expose] def lmFreeFlow (Ω : Fin N → Matrix ι₁ ι₁ ℝ) (Λ : Fin N → Matrix ι₂ ι₂ ℝ)
    (i : Fin N) (T : Matrix ι₁ ι₂ ℝ) : Matrix ι₁ ι₂ ℝ := Ω i * T + T * (Λ i)ᵀ

/-- Defining equality for `lmFreeFlow`. -/
theorem lmFreeFlow_def (Ω : Fin N → Matrix ι₁ ι₁ ℝ) (Λ : Fin N → Matrix ι₂ ι₂ ℝ)
    (i : Fin N) (T : Matrix ι₁ ι₂ ℝ) : lmFreeFlow Ω Λ i T = Ω i * T + T * (Λ i)ᵀ := rfl

@[simp, grind =] theorem lmFreeFlow_apply (Ω : Fin N → Matrix ι₁ ι₁ ℝ) (Λ : Fin N → Matrix ι₂ ι₂ ℝ)
    (i : Fin N) (T : Matrix ι₁ ι₂ ℝ) (a : ι₁) (b : ι₂) :
    lmFreeFlow Ω Λ i T a b = (Ω i * T + T * (Λ i)ᵀ) a b := rfl

/-- Right-hand side for the generalized Lohe matrix (LM) model over `ℝ`. -/
@[expose] noncomputable def lmRhs (Ω : Fin N → Matrix ι₁ ι₁ ℝ) (Λ : Fin N → Matrix ι₂ ι₂ ℝ)
    (κ : ℝ) (T : Fin N → Matrix ι₁ ι₂ ℝ) (i : Fin N) : Matrix ι₁ ι₂ ℝ :=
  let Tc := (N : ℝ)⁻¹ • ∑ k : Fin N, T k
  lmFreeFlow Ω Λ i (T i) + κ • (Tc * (T i)ᵀ * T i - T i * Tcᵀ * T i) +
    κ • (T i * (T i)ᵀ * Tc - T i * Tcᵀ * T i)

/-- Defining equality for `lmRhs`. -/
theorem lmRhs_def (Ω : Fin N → Matrix ι₁ ι₁ ℝ) (Λ : Fin N → Matrix ι₂ ι₂ ℝ) (κ : ℝ)
    (T : Fin N → Matrix ι₁ ι₂ ℝ) : lmRhs Ω Λ κ T = fun i ↦ lmFreeFlow Ω Λ i (T i) +
      κ • (((N : ℝ)⁻¹ • ∑ k : Fin N, T k) * (T i)ᵀ * T i -
        T i * ((N : ℝ)⁻¹ • ∑ k : Fin N, T k)ᵀ * T i) +
      κ • (T i * (T i)ᵀ * ((N : ℝ)⁻¹ • ∑ k : Fin N, T k) -
        T i * ((N : ℝ)⁻¹ • ∑ k : Fin N, T k)ᵀ * T i) := rfl

@[simp, grind =] theorem lmRhs_apply (Ω : Fin N → Matrix ι₁ ι₁ ℝ) (Λ : Fin N → Matrix ι₂ ι₂ ℝ)
    (κ : ℝ) (T : Fin N → Matrix ι₁ ι₂ ℝ) (i : Fin N) :
    lmRhs Ω Λ κ T i = lmFreeFlow Ω Λ i (T i) +
      κ • (((N : ℝ)⁻¹ • ∑ k : Fin N, T k) * (T i)ᵀ * T i -
        T i * ((N : ℝ)⁻¹ • ∑ k : Fin N, T k)ᵀ * T i) +
      κ • (T i * (T i)ᵀ * ((N : ℝ)⁻¹ • ∑ k : Fin N, T k) -
        T i * ((N : ℝ)⁻¹ • ∑ k : Fin N, T k)ᵀ * T i) := rfl

private lemma frobenius_inner_skew_mul {l m : Type*} [Fintype l] [Fintype m]
    {A : Matrix l l ℝ} (hA : Aᵀ = -A) (T : Matrix l m ℝ) : ⟪T, A * T⟫_ℝ = 0 := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  have htr : (Tᵀ * (A * T)).trace = -(Tᵀ * (A * T)).trace := calc
    _ = ((Tᵀ * (A * T))ᵀ).trace := (Matrix.trace_transpose _).symm
    _ = (Tᵀ * Aᵀ * T).trace := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = -(Tᵀ * (A * T)).trace := by
        rw [hA, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
  linarith

/-- Unconditional orthogonality `⟪T i, lmRhs Ω Λ κ T i⟫_ℝ = 0` under skew-symmetric frequencies. -/
theorem lm_inner_rhs_eq_zero {Ω : Fin N → Matrix ι₁ ι₁ ℝ} {Λ : Fin N → Matrix ι₂ ι₂ ℝ}
    (κ : ℝ) (T : Fin N → Matrix ι₁ ι₂ ℝ) (i : Fin N)
    (hΩ : (Ω i)ᵀ = -(Ω i)) (hΛ : (Λ i)ᵀ = -(Λ i)) : ⟪T i, lmRhs Ω Λ κ T i⟫_ℝ = 0 := by
  let Tc : Matrix ι₁ ι₂ ℝ := (N : ℝ)⁻¹ • ∑ k : Fin N, T k
  have h1 : ((T i)ᵀ * (Ω i * T i)).trace = 0 := by
    have htr : ((T i)ᵀ * (Ω i * T i)).trace = -((T i)ᵀ * (Ω i * T i)).trace := calc
      _ = (((T i)ᵀ * (Ω i * T i))ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = ((T i)ᵀ * (Ω i)ᵀ * T i).trace := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = -((T i)ᵀ * (Ω i * T i)).trace := by
          rw [hΩ, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
    linarith
  have h2 : ((T i)ᵀ * (T i * (Λ i)ᵀ)).trace = 0 := by
    have hΛ' : Λ i = -(Λ i)ᵀ := by rw [hΛ, neg_neg]
    have htr : ((T i)ᵀ * (T i * (Λ i)ᵀ)).trace = -((T i)ᵀ * (T i * (Λ i)ᵀ)).trace := calc
      _ = (((T i)ᵀ * (T i * (Λ i)ᵀ))ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Λ i * ((T i)ᵀ * T i)).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (((T i)ᵀ * T i) * Λ i).trace := Matrix.trace_mul_comm _ _
      _ = -((T i)ᵀ * (T i * (Λ i)ᵀ)).trace := by
          nth_rw 1 [hΛ']; rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_assoc]
    linarith
  have h3 : ((T i)ᵀ * (Tc * (T i)ᵀ * T i)).trace = ((T i)ᵀ * (T i * Tcᵀ * T i)).trace := calc
    _ = (((T i)ᵀ * (Tc * (T i)ᵀ * T i))ᵀ).trace := (Matrix.trace_transpose _).symm
    _ = ((T i)ᵀ * (T i * Tcᵀ * T i)).trace := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have h4 : ((T i)ᵀ * (T i * (T i)ᵀ * Tc)).trace = ((T i)ᵀ * (Tc * (T i)ᵀ * T i)).trace := by
    rw [show (T i)ᵀ * (T i * (T i)ᵀ * Tc) = ((T i)ᵀ * T i) * ((T i)ᵀ * Tc) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, lmRhs_apply, lmFreeFlow_def]
  change ((T i)ᵀ * ((Ω i * T i + T i * (Λ i)ᵀ) +
    κ • (Tc * (T i)ᵀ * T i - T i * Tcᵀ * T i) + κ • (T i * (T i)ᵀ * Tc - T i * Tcᵀ * T i))).trace
    = 0
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul, h1, h2, h3, h4]; ring

private lemma lm_norm_conservation_Ico {Ω : Fin N → Matrix ι₁ ι₁ ℝ} {Λ : Fin N → Matrix ι₂ ι₂ ℝ}
    {κ B : ℝ} {T : Fin N → ℝ → Matrix ι₁ ι₂ ℝ}
    (hΩ : ∀ i, (Ω i)ᵀ = -(Ω i)) (hΛ : ∀ i, (Λ i)ᵀ = -(Λ i))
    (hT : ∀ s ∈ Set.Ico (0 : ℝ) B, ∀ i,
      HasDerivWithinAt (T i) (lmRhs Ω Λ κ (fun j ↦ T j s) i) (Set.Ici 0) s) :
    ∀ t ∈ Set.Ico (0 : ℝ) B, ∀ i, ‖T i t‖ = ‖T i 0‖ := fun t ht i ↦ by
  let φ := realFrobToEucCLM ι₁ ι₂
  have hnorm := norm_eq_norm_zero_of_inner_deriv_eq_zero (f := fun s ↦ φ (T i s))
    (f' := fun s ↦ φ (lmRhs Ω Λ κ (fun j ↦ T j s) i))
    (fun s hs ↦ φ.hasFDerivAt.comp_hasDerivWithinAt s (hT s hs i))
    (fun s _ ↦ by
      rw [realFrobToEucCLM_inner]
      exact lm_inner_rhs_eq_zero κ (fun j ↦ T j s) i (hΩ i) (hΛ i)) t ht
  simpa only [φ, realFrobToEucCLM_norm] using hnorm

/-- Global Frobenius norm conservation on `[0, ∞)` for forward solutions of the LM model. -/
theorem lm_norm_conservation {Ω : Fin N → Matrix ι₁ ι₁ ℝ} {Λ : Fin N → Matrix ι₂ ι₂ ℝ}
    {κ : ℝ} {T : Fin N → ℝ → Matrix ι₁ ι₂ ℝ}
    (hΩ : ∀ i, (Ω i)ᵀ = -(Ω i)) (hΛ : ∀ i, (Λ i)ᵀ = -(Λ i))
    (hT : ∀ s ∈ Set.Ici (0 : ℝ), ∀ i,
      HasDerivWithinAt (T i) (lmRhs Ω Λ κ (fun j ↦ T j s) i) (Set.Ici 0) s) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, ‖T i t‖ = ‖T i 0‖ := fun t ht i ↦
  lm_norm_conservation_Ico hΩ hΛ (fun s hs ↦ hT s hs.1) t ⟨ht, lt_add_one t⟩ i

private lemma contDiff_real_matrix_of_coord {E l m : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype l] [Fintype m] {F : E → Matrix l m ℝ}
    (hF : ∀ a b, ContDiff ℝ 1 (fun x ↦ F x a b)) : ContDiff ℝ 1 F :=
  (realFrobToPiCLE l m).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_pi' fun a ↦ contDiff_pi' fun b ↦ hF a b)

private lemma contDiff_real_matrix_mul_coord {E l m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype m] {F : E → Matrix l m ℝ} {G : E → Matrix m n ℝ}
    (hF : ∀ x y, ContDiff ℝ 1 (fun e ↦ F e x y)) (hG : ∀ y z, ContDiff ℝ 1 (fun e ↦ G e y z))
    (x : l) (z : n) : ContDiff ℝ 1 (fun e ↦ (F e * G e) x z) := by
  simp only [Matrix.mul_apply]; exact ContDiff.sum fun y _ ↦ (hF x y).mul (hG y z)

private lemma contDiff_lmRhs (Ω : Fin N → Matrix ι₁ ι₁ ℝ) (Λ : Fin N → Matrix ι₂ ι₂ ℝ) (κ : ℝ) :
    ContDiff ℝ 1 (lmRhs Ω Λ κ) := contDiff_pi.2 fun i ↦
  contDiff_real_matrix_of_coord fun a b ↦ by
    have hc : ∀ k c d, ContDiff ℝ 1 (fun T : Fin N → Matrix ι₁ ι₂ ℝ ↦ T k c d) :=
      fun k c d ↦ ((ContinuousLinearMap.proj (R := ℝ) d).comp
        ((ContinuousLinearMap.proj (R := ℝ) c).comp
          ((realFrobToPiCLE ι₁ ι₂).toContinuousLinearMap.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Matrix ι₁ ι₂ ℝ) k)))).contDiff
    have hTct : ∀ c d, ContDiff ℝ 1
        (fun T : Fin N → Matrix ι₁ ι₂ ℝ ↦ ((N : ℝ)⁻¹ • ∑ k : Fin N, T k)ᵀ c d) := fun c d ↦ by
      simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      exact (ContDiff.sum fun k _ ↦ hc k d c).const_smul (N : ℝ)⁻¹
    have hTc : ∀ c d, ContDiff ℝ 1
        (fun T : Fin N → Matrix ι₁ ι₂ ℝ ↦ ((N : ℝ)⁻¹ • ∑ k : Fin N, T k) c d) := fun c d ↦ by
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      exact (ContDiff.sum fun k _ ↦ hc k c d).const_smul (N : ℝ)⁻¹
    have hTit : ∀ c d, ContDiff ℝ 1 (fun T : Fin N → Matrix ι₁ ι₂ ℝ ↦ (T i)ᵀ c d) :=
      fun c d ↦ hc i d c
    simp_rw [lmRhs_apply, lmFreeFlow_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul]
    have hfree : ContDiff ℝ 1
        (fun T : Fin N → Matrix ι₁ ι₂ ℝ ↦ (Ω i * T i) a b + (T i * (Λ i)ᵀ) a b) :=
      (contDiff_real_matrix_mul_coord (F := fun _ ↦ Ω i) (fun _ _ ↦ contDiff_const)
        (hc i) a b).add
        (contDiff_real_matrix_mul_coord (G := fun _ ↦ (Λ i)ᵀ) (hc i)
          (fun _ _ ↦ contDiff_const) a b)
    have ht1 := ((contDiff_real_matrix_mul_coord (contDiff_real_matrix_mul_coord hTc hTit)
      (hc i) a b).sub (contDiff_real_matrix_mul_coord
        (contDiff_real_matrix_mul_coord (hc i) hTct) (hc i) a b)).const_smul κ
    have ht2 := ((contDiff_real_matrix_mul_coord (contDiff_real_matrix_mul_coord (hc i) hTit)
      hTc a b).sub (contDiff_real_matrix_mul_coord
        (contDiff_real_matrix_mul_coord (hc i) hTct) (hc i) a b)).const_smul κ
    exact (hfree.add ht1).add ht2

/-- Uniqueness of forward solutions to the LM model on `[0, ∞)`. -/
theorem lm_eqOn_Ici {Ω : Fin N → Matrix ι₁ ι₁ ℝ} {Λ : Fin N → Matrix ι₂ ι₂ ℝ} {κ : ℝ}
    {T₁ T₂ : Fin N → ℝ → Matrix ι₁ ι₂ ℝ} (h0 : ∀ i, T₁ i 0 = T₂ i 0)
    (hT₁ : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i,
      HasDerivWithinAt (T₁ i) (lmRhs Ω Λ κ (fun j ↦ T₁ j t) i) (Set.Ici 0) t)
    (hT₂ : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i,
      HasDerivWithinAt (T₂ i) (lmRhs Ω Λ κ (fun j ↦ T₂ j t) i) (Set.Ici 0) t) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, T₁ i t = T₂ i t := fun _ ht i ↦
  congr_fun (ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ (contDiff_lmRhs Ω Λ κ).contDiffOn
    (fun s hs ↦ ⟨trivial, hasDerivWithinAt_pi.2 (hT₁ s hs)⟩)
    (fun s hs ↦ ⟨trivial, hasDerivWithinAt_pi.2 (hT₂ s hs)⟩) (funext h0) ht) i

/-- Global forward existence and uniqueness on `[0, ∞)` for the LM model. -/
theorem lm_existsUnique_globalForward {Ω : Fin N → Matrix ι₁ ι₁ ℝ} {Λ : Fin N → Matrix ι₂ ι₂ ℝ}
    (κ : ℝ) (T₀ : Fin N → Matrix ι₁ ι₂ ℝ)
    (hΩ : ∀ i, (Ω i)ᵀ = -(Ω i)) (hΛ : ∀ i, (Λ i)ᵀ = -(Λ i)) :
    ∃ T : Fin N → ℝ → Matrix ι₁ ι₂ ℝ, (∀ i, T i 0 = T₀ i) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ i,
        ‖T i t‖ = ‖T₀ i‖ ∧ HasDerivAt (T i) (lmRhs Ω Λ κ (fun j ↦ T j t) i) t) ∧
      (∀ T' : Fin N → ℝ → Matrix ι₁ ι₂ ℝ, (∀ i, T' i 0 = T₀ i) →
        (∀ t ∈ Set.Ici (0 : ℝ), ∀ i,
          HasDerivWithinAt (T' i) (lmRhs Ω Λ κ (fun j ↦ T' j t) i) (Set.Ici 0) t) →
        ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, T' i t = T i t) := by
  let K : Set (Fin N → Matrix ι₁ ι₂ ℝ) :=
    Set.pi Set.univ fun i ↦ {M : Matrix ι₁ ι₂ ℝ | ‖M‖ = ‖T₀ i‖}
  have hKc : ∀ i : Fin N, IsCompact {M : Matrix ι₁ ι₂ ℝ | ‖M‖ = ‖T₀ i‖} := fun i ↦ by
    let B : Set (ι₁ → ι₂ → ℝ) :=
      Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Metric.closedBall (0 : ℝ) ‖T₀ i‖
    have hB : IsCompact B :=
      isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℝ) ‖T₀ i‖
    let e := realFrobToPiCLE ι₁ ι₂
    let S : Set (ι₁ → ι₂ → ℝ) := B ∩ {f | ‖e.symm f‖ = ‖T₀ i‖}
    have hS : IsCompact S := hB.inter_right (isClosed_singleton.preimage e.symm.continuous.norm)
    have himg : e.symm '' S = {M : Matrix ι₁ ι₂ ℝ | ‖M‖ = ‖T₀ i‖} := by
      ext M; refine ⟨?_, fun hM ↦ ⟨e M, ⟨fun a _ b _ ↦ ?_, ?_⟩, e.symm_apply_apply M⟩⟩
      · rintro ⟨f, hf, rfl⟩; exact hf.2
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact (Matrix.norm_apply_le_frobenius_norm M a b).trans_eq hM
      · simpa [e.symm_apply_apply] using hM
    exact himg ▸ hS.image e.symm.continuous
  obtain ⟨γ, hγ0, hγ_sol, _⟩ := ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ
    (contDiff_lmRhs Ω Λ κ).contDiffOn (Set.mem_univ T₀) (isCompact_univ_pi hKc) (Set.subset_univ K)
    (fun _ δ _ hδ0 hδ_ode _ ht i _ ↦ by
      rw [Set.mem_ofPred_eq, lm_norm_conservation_Ico hΩ hΛ
        (fun s hs j ↦ hasDerivWithinAt_pi.1 (hδ_ode s hs).2 j) _ ht i, congr_fun hδ0 i])
  exact ⟨fun i t ↦ γ t i, fun i ↦ congr_fun hγ0 i,
    fun t ht i ↦ ⟨(hγ_sol t ht).2.1 i (Set.mem_univ _), hasDerivAt_pi.1 (hγ_sol t ht).2.2 i⟩,
    fun T' h0 hT' t ht i ↦ lm_eqOn_Ici (fun j ↦ (h0 j).trans (congr_fun hγ0 j).symm) hT'
      (fun s hs j ↦ (hasDerivAt_pi.1 (hγ_sol s hs).2.2 j).hasDerivWithinAt) t ht i⟩

private lemma vecOuterProd_sds_eq_lmRhs [DecidableEq ι₁] [DecidableEq ι₂]
    (Ω : Fin N → Matrix ι₁ ι₁ ℝ) (Λ : Fin N → Matrix ι₂ ι₂ ℝ) (κ : ℝ)
    (u : Fin N → EuclideanSpace ℝ ι₁) (v : Fin N → EuclideanSpace ℝ ι₂) (i : Fin N)
    (hui : ‖u i‖ = 1) (hvi : ‖v i‖ = 1) :
    vecOuterProd (sdsRhsU Ω κ u v i) (v i) + vecOuterProd (u i) (sdsRhsV Λ κ u v i) =
      lmRhs Ω Λ κ (fun j ↦ vecOuterProd (u j) (v j)) i := by
  have hu_sq : ⟪u i, u i⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hui, one_pow]
  have hv_sq : ⟪v i, v i⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hvi, one_pow]
  have hfree : vecOuterProd (Matrix.toEuclideanLin (Ω i) (u i)) (v i) +
      vecOuterProd (u i) (Matrix.toEuclideanLin (Λ i) (v i)) =
      lmFreeFlow Ω Λ i (vecOuterProd (u i) (v i)) := by
    ext a b; simp only [Matrix.add_apply, vecOuterProd_apply, lmFreeFlow_apply,
      ← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hc1 : ((N : ℝ)⁻¹ • ∑ k : Fin N, vecOuterProd (u k) (v k)) * (vecOuterProd (u i) (v i))ᵀ *
      vecOuterProd (u i) (v i) - vecOuterProd (u i) (v i) *
      ((N : ℝ)⁻¹ • ∑ k : Fin N, vecOuterProd (u k) (v k))ᵀ * vecOuterProd (u i) (v i) =
      (N : ℝ)⁻¹ • ∑ j : Fin N, ⟪v i, v j⟫_ℝ •
        (vecOuterProd (u j) (v i) - ⟪u i, u j⟫_ℝ • vecOuterProd (u i) (v i)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, Matrix.transpose_sum,
      Matrix.sum_mul, Matrix.mul_sum, ← smul_sub, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp only [vecOuterProd_mul_transpose_mul_vecOuterProd, hu_sq, mul_one, real_inner_comm]
    rw [smul_sub, smul_smul, mul_comm ⟪v i, v j⟫_ℝ ⟪u i, u j⟫_ℝ]
  have hc2 : vecOuterProd (u i) (v i) * (vecOuterProd (u i) (v i))ᵀ *
      ((N : ℝ)⁻¹ • ∑ k : Fin N, vecOuterProd (u k) (v k)) - vecOuterProd (u i) (v i) *
      ((N : ℝ)⁻¹ • ∑ k : Fin N, vecOuterProd (u k) (v k))ᵀ * vecOuterProd (u i) (v i) =
      (N : ℝ)⁻¹ • ∑ j : Fin N, ⟪u i, u j⟫_ℝ •
        (vecOuterProd (u i) (v j) - ⟪v i, v j⟫_ℝ • vecOuterProd (u i) (v i)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, Matrix.transpose_sum,
      Matrix.mul_sum, Matrix.sum_mul, ← smul_sub, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp only [vecOuterProd_mul_transpose_mul_vecOuterProd, hv_sq, one_mul, real_inner_comm]
    rw [smul_sub, smul_smul, mul_comm ⟪u i, u j⟫_ℝ ⟪v i, v j⟫_ℝ]
  rw [sdsRhsU_apply, sdsRhsV_apply, lmRhs_apply,
    show ∀ x y : EuclideanSpace ℝ ι₁, vecOuterProd (x + y) (v i) =
      vecOuterProd x (v i) + vecOuterProd y (v i) from fun _ _ ↦ by ext a b; simp [add_mul],
    show ∀ x y : EuclideanSpace ℝ ι₂, vecOuterProd (u i) (x + y) =
      vecOuterProd (u i) x + vecOuterProd (u i) y from fun _ _ ↦ by ext a b; simp [mul_add],
    add_add_add_comm, hfree, hc1, hc2, add_assoc]
  congr 1; ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply,
    vecOuterProd_apply, PiLp.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_sub, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, Finset.mul_sum,
    Finset.sum_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- If `(u, v)` solves the SDS system on unit spheres with skew-symmetric frequencies, then
`T i t := u i t ⊗ v i t` solves the generalized LM system. -/
theorem prop2_1_sds_to_lm [DecidableEq ι₁] [DecidableEq ι₂]
    {Ω : Fin N → Matrix ι₁ ι₁ ℝ} {Λ : Fin N → Matrix ι₂ ι₂ ℝ} {κ : ℝ}
    {u : Fin N → ℝ → EuclideanSpace ℝ ι₁} {v : Fin N → ℝ → EuclideanSpace ℝ ι₂}
    (hΩ : ∀ i, (Ω i)ᵀ = -(Ω i)) (hΛ : ∀ i, (Λ i)ᵀ = -(Λ i))
    (hu0 : ∀ i, ‖u i 0‖ = 1) (hv0 : ∀ i, ‖v i 0‖ = 1)
    (hu : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i,
      HasDerivWithinAt (u i) (sdsRhsU Ω κ (fun j ↦ u j t) (fun j ↦ v j t) i) (Set.Ici 0) t)
    (hv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i,
      HasDerivWithinAt (v i) (sdsRhsV Λ κ (fun j ↦ u j t) (fun j ↦ v j t) i) (Set.Ici 0) t) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, HasDerivWithinAt (fun s ↦ vecOuterProd (u i s) (v i s))
      (lmRhs Ω Λ κ (fun j ↦ vecOuterProd (u j t) (v j t)) i) (Set.Ici 0) t := by
  have hnorm := sds_sphere_invariance hΩ hΛ hu0 hv0 hu hv; intro t ht i
  have hpi : HasDerivWithinAt (fun s (a : ι₁) (b : ι₂) ↦ u i s a * v i s b)
      (fun a b ↦ sdsRhsU Ω κ (fun j ↦ u j t) (fun j ↦ v j t) i a * v i t b +
        u i t a * sdsRhsV Λ κ (fun j ↦ u j t) (fun j ↦ v j t) i b) (Set.Ici 0) t :=
    hasDerivWithinAt_pi.2 fun a ↦ hasDerivWithinAt_pi.2 fun b ↦
      ((PiLp.proj 2 (fun _ : ι₁ ↦ ℝ) a).hasFDerivAt.comp_hasDerivWithinAt t (hu t ht i)).mul
        ((PiLp.proj 2 (fun _ : ι₂ ↦ ℝ) b).hasFDerivAt.comp_hasDerivWithinAt t (hv t ht i))
  have hd :=
    ((realFrobToPiCLE ι₁ ι₂).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
      hpi).congr_deriv (show (realFrobToPiCLE ι₁ ι₂).symm _ =
      vecOuterProd (sdsRhsU Ω κ (fun j ↦ u j t) (fun j ↦ v j t) i) (v i t) +
        vecOuterProd (u i t) (sdsRhsV Λ κ (fun j ↦ u j t) (fun j ↦ v j t) i) by ext a b; rfl)
  rwa [vecOuterProd_sds_eq_lmRhs Ω Λ κ (fun j ↦ u j t) (fun j ↦ v j t) i
    (hnorm t ht i).1 (hnorm t ht i).2] at hd

/-- Any forward solution `T` to the generalized LM system starting at factorized unit-sphere data
`T i 0 = u₀ i ⊗ v₀ i` stays factorized as `T i t = u i t ⊗ v i t` along a unique SDS solution. -/
theorem prop2_1_lm_to_sds [DecidableEq ι₁] [DecidableEq ι₂]
    {Ω : Fin N → Matrix ι₁ ι₁ ℝ} {Λ : Fin N → Matrix ι₂ ι₂ ℝ} (κ : ℝ)
    {u₀ : Fin N → EuclideanSpace ℝ ι₁} {v₀ : Fin N → EuclideanSpace ℝ ι₂}
    {T : Fin N → ℝ → Matrix ι₁ ι₂ ℝ}
    (hΩ : ∀ i, (Ω i)ᵀ = -(Ω i)) (hΛ : ∀ i, (Λ i)ᵀ = -(Λ i))
    (hu0 : ∀ i, ‖u₀ i‖ = 1) (hv0 : ∀ i, ‖v₀ i‖ = 1)
    (hT0 : ∀ i, T i 0 = vecOuterProd (u₀ i) (v₀ i))
    (hT : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i,
      HasDerivWithinAt (T i) (lmRhs Ω Λ κ (fun j ↦ T j t) i) (Set.Ici 0) t) :
    ∃ (u : Fin N → ℝ → EuclideanSpace ℝ ι₁) (v : Fin N → ℝ → EuclideanSpace ℝ ι₂),
      (∀ i, u i 0 = u₀ i ∧ v i 0 = v₀ i) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ i, ‖u i t‖ = 1 ∧ ‖v i t‖ = 1 ∧
        HasDerivAt (u i) (sdsRhsU Ω κ (fun j ↦ u j t) (fun j ↦ v j t) i) t ∧
        HasDerivAt (v i) (sdsRhsV Λ κ (fun j ↦ u j t) (fun j ↦ v j t) i) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ i, T i t = vecOuterProd (u i t) (v i t)) := by
  obtain ⟨u, v, h0, hsol, _⟩ := sds_existsUnique_globalForward κ u₀ v₀ hΩ hΛ hu0 hv0
  exact ⟨u, v, h0, hsol, lm_eqOn_Ici (fun i ↦ by rw [hT0 i, (h0 i).1, (h0 i).2]) hT <|
    prop2_1_sds_to_lm hΩ hΛ (fun i ↦ by rw [(h0 i).1]; exact hu0 i)
      (fun i ↦ by rw [(h0 i).2]; exact hv0 i)
      (fun t ht i ↦ (hsol t ht i).2.2.1.hasDerivWithinAt)
      (fun t ht i ↦ (hsol t ht i).2.2.2.hasDerivWithinAt)⟩

end LoheMatrix

end Papers.arxiv_2103_17029
