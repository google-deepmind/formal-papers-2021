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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2103_17029.DoubleSphere

import PaperLib.Analysis.Matrix.DissipativeExponential
import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.Real.ExtremaDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Double Sphere Positivity Cone, Gradient Flow & Energy Dissipation (`arXiv:2103.17029` §2.1)

Formalization of the emergent synchronization and gradient-flow parts of
`main.tex` §2.1 (`ll. 254–294`): positivity-cone trapping and
exponential pairwise synchronization (`Prop 2.2`, repaired with `0 < κ` and uniform skew
frequencies), the coupling potential (`Eq. (2.5)`), tangent projection & gradient-flow identity
(`Eq. (2.4)`), energy dissipation, and a nontrivial `S¹ × S²` synchronization witness.

## Main declarations

- `inner_exp_decay_of_pos_cone`, `sum_pos_cone_inner_deriv_le`,
  `exp_sync_pair_bound`, `tendsto_sup'_pair_exp_zero`.
- `prop2_2_pos_cone_and_exp_sync`, `sdsPotential`, `sphereProj`,
  `hasGradientAt_sdsPotential_u`, `hasGradientAt_sdsPotential_v`,
  `sds_gradFlow_rhsU`, `sds_gradFlow_rhsV`, `sds_gradFlow_rhsU_zeroFreq`,
  `sds_gradFlow_rhsV_zeroFreq`, `sds_hasDerivAt_potential`,
  `sds_hasDerivAt_potential_zeroFreq`, `sds_potential_antitone`, `sds_s1_s2_sync_witness`.

## Source correspondence

- Repaired Proposition 2.2 (`ll. 254–264`): `prop2_2_pos_cone_and_exp_sync`.
- `Eq. (2.4)`–`Eq. (2.5)` (`ll. 268–286`): `sdsPotential`, `sphereProj`,
  `hasGradientAt_sdsPotential_u`, `hasGradientAt_sdsPotential_v`, `sds_gradFlow_rhsU`,
  `sds_gradFlow_rhsV`, `sds_gradFlow_rhsU_zeroFreq`, `sds_gradFlow_rhsV_zeroFreq`,
  `sds_hasDerivAt_potential`, `sds_potential_antitone`.

## Formalization Notes

1. Proposition 2.2 omits `0 < κ` and uniform frequencies `Ωᵢ = Ω`, `Λᵢ = Λ`
   (counterexample formalized in `Errata.lean`).
2. `Eq. (2.4)` omits the free-flow skew-symmetric terms `Ωᵢ uᵢ`, `Λᵢ vᵢ`, which vanish only when
   `Ω = Λ = 0` (`sds_gradFlow_rhsU` vs `sds_gradFlow_rhsU_zeroFreq`).
-/

public section

namespace Papers.arxiv_2103_17029

open Filter Matrix
open scoped BigOperators InnerProductSpace Topology

/-! ### 1. Positivity Cone & Exponential Decay Helpers -/

section Prop2_2

/-- Danskin-barrier positivity cone preservation and exponential convergence of `1 - g x t` when
the minimum pair coordinate `g x₀` stays `1` and extreme-pair derivatives satisfy
`rate c * (1 - c) ≤ g' x s`. -/
theorem inner_exp_decay_of_pos_cone {X : Type*} [Fintype X] [Nonempty X]
    {g g' : X → ℝ → ℝ} {rate : ℝ → ℝ} (x₀ : X)
    (hderiv : ∀ x, ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (g x) (g' x s) (Set.Ici 0) s)
    (hg0 : ∀ x, 0 < g x 0) (hg0_le1 : ∀ x, g x 0 ≤ 1) (hg1 : ∀ s ∈ Set.Ici (0 : ℝ), g x₀ s = 1)
    (hrate_nn : ∀ c, 0 ≤ c → 0 ≤ rate c) (hrate_mono : MonotoneOn rate (Set.Ici 0))
    (hbound : ∀ s ∈ Set.Ici (0 : ℝ), ∀ x c, 0 ≤ c → (∀ y, c ≤ g y s) → g x s = c →
      rate c * (1 - c) ≤ g' x s) :
    let c₀ := Finset.univ.inf' Finset.univ_nonempty (fun x ↦ g x 0)
    0 < c₀ ∧ c₀ ≤ 1 ∧ (∀ t ∈ Set.Ici (0 : ℝ), ∀ x, c₀ ≤ g x t) ∧
    (∀ t ∈ Set.Ici (0 : ℝ), ∀ x, 1 - g x t ≤ (1 - c₀) * Real.exp (-(rate c₀) * t)) := by
  intro c₀; let f : X → ℝ → ℝ := fun x t ↦ 1 - g x t
  let V : ℝ → ℝ := fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x t)
  have hf_deriv : ∀ x, ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (f x) (-g' x s) (Set.Ici 0) s :=
    fun x s hs ↦ ((hasDerivWithinAt_const s _ (1 : ℝ)).sub (hderiv x s hs)).congr_deriv (zero_sub _)
  have hV0_eq : V 0 = 1 - c₀ :=
    le_antisymm (Finset.sup'_le Finset.univ_nonempty (fun x ↦ f x 0) fun x _ ↦ by
      dsimp only [f]; linarith [Finset.inf'_le (fun y ↦ g y 0) (Finset.mem_univ x)]) (by
      obtain ⟨xm, _, _⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun x ↦ g x 0)
      have hle := Finset.le_sup' (fun x ↦ f x 0) (Finset.mem_univ xm)
      dsimp only [f, c₀] at *; linarith)
  have hc₀_pos : 0 < c₀ := (Finset.lt_inf'_iff _).2 fun x _ ↦ hg0 x
  have hc₀_le1 : c₀ ≤ 1 := (Finset.inf'_le (fun x ↦ g x 0) (Finset.mem_univ x₀)).trans (hg0_le1 x₀)
  have hnn : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ V s := fun s hs ↦
    (show f x₀ s = 0 by simp [f, hg1 s hs]).symm.le.trans
      (Finset.le_sup' (fun x ↦ f x s) (Finset.mem_univ x₀))
  have hcont : ContinuousOn V (Set.Ici 0) :=
    (ContinuousOn.finset_sup' Finset.univ_nonempty (f := fun x t ↦ f x t) fun x _ s hs ↦
      (hf_deriv x s hs).continuousWithinAt).congr fun t _ ↦
        (Finset.sup'_apply Finset.univ_nonempty (fun x t ↦ f x t) t).symm
  have hVd : ∀ s ∈ Set.Ici (0 : ℝ), ∃ V' : ℝ, HasDerivWithinAt V V' (Set.Ici s) s ∧
      (V s ≤ 1 → V' ≤ -(rate (1 - V s)) * V s) := fun s hs ↦ by
    obtain ⟨xm, hxm, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x ↦ f x s)
    have harg : (Finset.univ.filter fun x ↦ f x s = V s).Nonempty :=
      ⟨xm, Finset.mem_filter.mpr ⟨hxm, heq.symm⟩⟩
    refine ⟨(Finset.univ.filter fun x ↦ f x s = V s).sup' harg (fun x ↦ -g' x s), ?_, ?_⟩
    · have hs_eq : insert s (Set.Ioi s) = Set.Ici s := by ext y; simp [le_iff_lt_or_eq]
      rw [← hs_eq, hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_insert_self,
        ← hasDerivWithinAt_iff_hasFDerivWithinAt]
      exact Real.hasDerivWithinAt_sup'_Ioi
        (fun x ↦ (hf_deriv x s hs).mono (Set.Ioi_subset_Ici hs)) harg
    · intro hVs; rw [Finset.sup'_le_iff]; intro x hx
      have hge : ∀ y, 1 - V s ≤ g y s := fun y ↦ by
        have hle := Finset.le_sup' (fun z ↦ f z s) (Finset.mem_univ y)
        dsimp only [f] at hle; linarith
      have hb := hbound s hs x (1 - V s) (sub_nonneg.mpr hVs) hge
        (by have hfx : 1 - g x s = V s := (Finset.mem_filter.mp hx).2; linarith); linarith
  let V' : ℝ → ℝ := fun s ↦ if hs : s ∈ Set.Ici (0 : ℝ) then (hVd s hs).choose else 0
  have hVd' : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Set.Ici s) s :=
    fun s hs ↦ by simpa only [V', hs, ↓reduceDIte] using (hVd s hs).choose_spec.1
  obtain ⟨hlt1, hanti⟩ :=
    ODE.antitoneOn_of_hasDerivWithinAt_nonpos_below_barrier (B := 1) hcont hVd'
    (by rw [hV0_eq]; linarith) fun s hs hVs ↦ by
      have h1 : V' s ≤ -(rate (1 - V s)) * V s := by
        simpa only [V', hs, ↓reduceDIte] using (hVd s hs).choose_spec.2 hVs
      nlinarith [hrate_nn (1 - V s) (sub_nonneg.mpr hVs), hnn s hs]
  have hdec : ∀ t ∈ Set.Ici (0 : ℝ), V t ≤ (1 - c₀) * Real.exp (-(rate c₀) * t) := fun t ht ↦ by
    simpa [hV0_eq] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hcont hVd' (fun s hs ↦ by
      have h1 : V' s ≤ -(rate (1 - V s)) * V s := by
        simpa only [V', hs, ↓reduceDIte] using (hVd s hs).choose_spec.2 (hlt1 s hs).le
      have hVs_le : V s ≤ 1 - c₀ := hV0_eq ▸ hanti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hs hs
      have hr := hrate_mono hc₀_pos.le (sub_nonneg.mpr (hlt1 s hs).le) (by linarith)
      nlinarith [hnn s hs]) ht
  refine ⟨hc₀_pos, hc₀_le1, fun t ht x ↦ ?_,
    fun t ht x ↦ (Finset.le_sup' (fun y ↦ f y t) (Finset.mem_univ x)).trans (hdec t ht)⟩
  have hle := (Finset.le_sup' (fun y ↦ f y t) (Finset.mem_univ x)).trans
    (hV0_eq ▸ hanti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht); dsimp only [f] at hle; linarith

/-- Algebraic lower bound for positive-cone extreme-pair inner-product derivatives. -/
theorem sum_pos_cone_inner_deriv_le {N : ℕ} [NeZero N] {κ c : ℝ} {r : ℕ}
    (hκ : 0 < κ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {w₁ w₂ a₁ a₂ : Fin N → ℝ}
    (hw₁ : ∀ k, c ^ r ≤ w₁ k) (hw₂ : ∀ k, c ^ r ≤ w₂ k)
    (ha₁ : ∀ k, c ≤ a₁ k) (ha₂ : ∀ k, c ≤ a₂ k)
    (ha₁_le : ∀ k, a₁ k ≤ 1) (ha₂_le : ∀ k, a₂ k ≤ 1) :
    2 * κ * c ^ (r + 1) * (1 - c) ≤
      (κ / (N : ℝ)) * ∑ k : Fin N, (w₁ k * (a₁ k - a₂ k * c) + w₂ k * (a₂ k - a₁ k * c)) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsum_le : (N : ℝ) * (2 * c ^ (r + 1) * (1 - c)) ≤
      ∑ k : Fin N, (w₁ k * (a₁ k - a₂ k * c) + w₂ k * (a₂ k - a₁ k * c)) := calc
    _ = ∑ _k : Fin N, (c ^ r * (1 - c) * (c + c)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
        ring
    _ ≤ ∑ k : Fin N, (c ^ r * (a₁ k - a₂ k * c) + c ^ r * (a₂ k - a₁ k * c)) :=
        Finset.sum_le_sum fun k _ ↦ by
          have h1 : 0 ≤ (1 - c) * c ^ r := mul_nonneg (sub_nonneg.mpr hc1) (pow_nonneg hc0 _)
          rw [show c ^ r * (a₁ k - a₂ k * c) + c ^ r * (a₂ k - a₁ k * c) =
              (1 - c) * c ^ r * (a₁ k + a₂ k) by ring]
          nlinarith [ha₁ k, ha₂ k]
    _ ≤ _ := Finset.sum_le_sum fun k _ ↦ add_le_add
        (mul_le_mul_of_nonneg_right (hw₁ k) (by nlinarith [ha₁ k, ha₂_le k]))
        (mul_le_mul_of_nonneg_right (hw₂ k) (by nlinarith [ha₂ k, ha₁_le k]))
  calc 2 * κ * c ^ (r + 1) * (1 - c) = (κ / (N : ℝ)) * ((N : ℝ) * (2 * c ^ (r + 1) * (1 - c))) :=
        by field_simp [hN.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum_le (div_nonneg hκ.le hN.le)

/-- Pairwise Euclidean norm decay from exponential convergence of inner products on unit spheres. -/
theorem exp_sync_pair_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} {c₀ r : ℝ} (hc₀ : c₀ ≤ 1) {u : Fin N → ℝ → E}
    (hnu : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, ‖u i t‖ = 1)
    (hexp : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i j,
      1 - ⟪u i t, u j t⟫_ℝ ≤ (1 - c₀) * Real.exp (-(2 * r) * t)) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ i j,
      ‖u i t - u j t‖ ≤ Real.sqrt (2 * (1 - c₀)) * Real.exp (-r * t) := fun t ht i j ↦ by
  refine le_of_sq_le_sq ?_ (by positivity)
  have hdist : ‖u i t - u j t‖ ^ 2 = 2 * (1 - ⟪u i t, u j t⟫_ℝ) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnu t ht i, hnu t ht j,
      real_inner_comm (u j t)]; ring
  have he2 : (Real.exp (-r * t)) ^ 2 = Real.exp (-(2 * r) * t) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hdist, mul_pow, Real.sq_sqrt (by linarith), he2]; linarith [hexp t ht i j]

/-- Convergence of the pairwise supremum diameter to `0` under exponential decay bounds. -/
theorem tendsto_sup'_pair_exp_zero {N : ℕ} [NeZero N] {C r : ℝ} (hr : 0 < r)
    {g : Fin N → Fin N → ℝ → ℝ} (hnonneg : ∀ t i j, 0 ≤ g i j t)
    (hle : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i j, g i j t ≤ C * Real.exp (-r * t)) :
    Tendsto (fun t ↦ Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
      g p.1 p.2 t) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun t ↦ (hnonneg t 0 0).trans
    (Finset.le_sup' (fun p : Fin N × Fin N ↦ g p.1 p.2 t) (Finset.mem_univ (0, 0))))
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact Finset.sup'_le Finset.univ_nonempty (fun p : Fin N × Fin N ↦ g p.1 p.2 t)
          fun p _ ↦ hle t ht p.1 p.2)
    (by simpa using (tendsto_const_nhds (x := C)).mul (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hr))))

@[irreducible] private noncomputable def skewExpCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (t : ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  NormedSpace.exp ((-t) • Matrix.toEuclideanCLM (𝕜 := ℝ) A)

private lemma skewExpCLM_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : Aᵀ = -A) (t : ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪skewExpCLM A t x, skewExpCLM A t y⟫_ℝ = ⟪x, y⟫_ℝ := by
  unfold skewExpCLM; rw [← Matrix.toEuclideanCLM_exp_smul]
  refine Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM.mp ?_ x y
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.exp_transpose, transpose_smul, hA,
    smul_neg]; exact Matrix.exp_mul_exp_neg ((-t) • A)

private lemma skewExpCLM_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : skewExpCLM A 0 x = x := by
  unfold skewExpCLM
  have h0 : (-0 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) A = 0 := by ext y i; simp
  rw [h0, NormedSpace.exp_zero]; rfl

private lemma sds_comoving_deriv_u {N : ℕ} {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {Ω : Matrix ι₁ ι₁ ℝ} {Λ : Matrix ι₂ ι₂ ℝ} (hΩ : Ωᵀ = -Ω) (hΛ : Λᵀ = -Λ) (κ : ℝ)
    {u : Fin N → ℝ → EuclideanSpace ℝ ι₁} {v : Fin N → ℝ → EuclideanSpace ℝ ι₂}
    (hu : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, HasDerivWithinAt (u i)
      (sdsRhsU (fun _ ↦ Ω) κ (fun j ↦ u j t) (fun j ↦ v j t) i) (Set.Ici 0) t) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, HasDerivWithinAt (fun s ↦ skewExpCLM Ω s (u i s))
      (sdsRhsU (fun _ ↦ 0) κ (fun j ↦ skewExpCLM Ω t (u j t))
        (fun j ↦ skewExpCLM Λ t (v j t)) i) (Set.Ici 0) t := fun t ht i ↦ by
  have hde : HasDerivAt (skewExpCLM Ω)
      (-(skewExpCLM Ω t * Matrix.toEuclideanCLM (𝕜 := ℝ) Ω)) t := by
    have hd := hasDerivAt_exp_smul_const (-(Matrix.toEuclideanCLM (𝕜 := ℝ) Ω)) t
    unfold skewExpCLM
    have hsm : ∀ s : ℝ,
        (-s) • Matrix.toEuclideanCLM (𝕜 := ℝ) Ω = s • (-Matrix.toEuclideanCLM (𝕜 := ℝ) Ω) :=
      fun s ↦ (neg_smul s (Matrix.toEuclideanCLM (𝕜 := ℝ) Ω)).trans
        (smul_neg s (Matrix.toEuclideanCLM (𝕜 := ℝ) Ω)).symm
    have hfun : (fun s : ℝ ↦ NormedSpace.exp ((-s) • Matrix.toEuclideanCLM (𝕜 := ℝ) Ω)) =
        fun s : ℝ ↦ NormedSpace.exp (s • (-Matrix.toEuclideanCLM (𝕜 := ℝ) Ω)) :=
      funext fun s ↦ congrArg NormedSpace.exp (hsm s)
    have hder : -(NormedSpace.exp ((-t) • Matrix.toEuclideanCLM (𝕜 := ℝ) Ω) *
        Matrix.toEuclideanCLM (𝕜 := ℝ) Ω) =
        NormedSpace.exp (t • (-Matrix.toEuclideanCLM (𝕜 := ℝ) Ω)) *
          (-Matrix.toEuclideanCLM (𝕜 := ℝ) Ω) := by
      rw [hsm t]; ext y i; simp
    rw [hfun, hder]; exact hd
  refine (hde.hasDerivWithinAt.clm_apply (hu t ht i)).congr_deriv ?_
  simp only [sdsRhsU_apply, map_zero, LinearMap.zero_apply, zero_add, neg_apply,
    mul_apply_eq_comp, map_add, map_smul, map_sum, map_sub]
  change -(skewExpCLM Ω t (Matrix.toEuclideanCLM (𝕜 := ℝ) Ω (u i t))) +
      (skewExpCLM Ω t (Matrix.toEuclideanLin Ω (u i t)) + _) = _
  rw [Matrix.toEuclideanCLM_apply, neg_add_cancel_left]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [skewExpCLM_inner hΩ, skewExpCLM_inner hΛ]

private lemma sds_comoving_deriv_v {N : ℕ} {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {Ω : Matrix ι₁ ι₁ ℝ} {Λ : Matrix ι₂ ι₂ ℝ} (hΩ : Ωᵀ = -Ω) (hΛ : Λᵀ = -Λ) (κ : ℝ)
    {u : Fin N → ℝ → EuclideanSpace ℝ ι₁} {v : Fin N → ℝ → EuclideanSpace ℝ ι₂}
    (hv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, HasDerivWithinAt (v i)
      (sdsRhsV (fun _ ↦ Λ) κ (fun j ↦ u j t) (fun j ↦ v j t) i) (Set.Ici 0) t) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, HasDerivWithinAt (fun s ↦ skewExpCLM Λ s (v i s))
      (sdsRhsV (fun _ ↦ 0) κ (fun j ↦ skewExpCLM Ω t (u j t))
        (fun j ↦ skewExpCLM Λ t (v j t)) i) (Set.Ici 0) t := fun t ht i ↦ by
  refine (sds_comoving_deriv_u hΛ hΩ κ (u := v) (v := u) (fun s hs j ↦ ?_) t ht i).congr_deriv ?_
  · simpa only [sdsRhsU_apply, sdsRhsV_apply] using hv s hs j
  · simp only [sdsRhsU_apply, sdsRhsV_apply]

private lemma sds_zeroFreq_inner_deriv_bound {N : ℕ} [NeZero N] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] {κ c : ℝ} (hκ : 0 < κ) (hc : 0 ≤ c)
    {u : Fin N → EuclideanSpace ℝ ι₁} {v : Fin N → EuclideanSpace ℝ ι₂}
    (hnu : ∀ r, ‖u r‖ = 1) (hu_ge : ∀ p q, c ≤ ⟪u p, u q⟫_ℝ) (hv_ge : ∀ p q, c ≤ ⟪v p, v q⟫_ℝ)
    {i j : Fin N} (hij : ⟪u i, u j⟫_ℝ = c) :
    2 * κ * c ^ 2 * (1 - c) ≤
      ⟪u i, sdsRhsU (fun _ ↦ 0) κ u v j⟫_ℝ + ⟪sdsRhsU (fun _ ↦ 0) κ u v i, u j⟫_ℝ := by
  have hc1 : c ≤ 1 := hij ▸ (real_inner_le_norm (u i) (u j)).trans (by rw [hnu i, hnu j, mul_one])
  rw [show ⟪u i, sdsRhsU (fun _ ↦ 0) κ u v j⟫_ℝ + ⟪sdsRhsU (fun _ ↦ 0) κ u v i, u j⟫_ℝ =
      (κ / (N : ℝ)) * ∑ k : Fin N, (⟪v j, v k⟫_ℝ * (⟪u i, u k⟫_ℝ - ⟪u j, u k⟫_ℝ * c) +
        ⟪v i, v k⟫_ℝ * (⟪u j, u k⟫_ℝ - ⟪u i, u k⟫_ℝ * c)) from by
    simp only [sdsRhsU_apply, map_zero, LinearMap.zero_apply, zero_add, inner_smul_right,
      inner_smul_left, inner_sum, sum_inner, inner_sub_right, inner_sub_left, hij, conj_trivial]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_comm (u k) (u j)]]
  simpa using sum_pos_cone_inner_deriv_le (r := 1) hκ hc hc1 (fun k ↦ by simpa using hv_ge j k)
    (fun k ↦ by simpa using hv_ge i k) (hu_ge i) (hu_ge j)
    (fun k ↦ by simpa [hnu i, hnu k] using real_inner_le_norm (u i) (u k))
    (fun k ↦ by simpa [hnu j, hnu k] using real_inner_le_norm (u j) (u k))

private lemma sds_zeroFreq_pos_cone_and_exp_sync {N : ℕ} [NeZero N] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {κ : ℝ}
    {u : Fin N → ℝ → EuclideanSpace ℝ ι₁} {v : Fin N → ℝ → EuclideanSpace ℝ ι₂}
    (hκ : 0 < κ) (hnu : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, ‖u i t‖ = 1)
    (hnv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, ‖v i t‖ = 1)
    (hpos_u0 : ∀ i j, 0 < ⟪u i 0, u j 0⟫_ℝ) (hpos_v0 : ∀ i j, 0 < ⟪v i 0, v j 0⟫_ℝ)
    (hu : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, HasDerivWithinAt (u i)
      (sdsRhsU (fun _ ↦ 0) κ (fun j ↦ u j t) (fun j ↦ v j t) i) (Set.Ici 0) t)
    (hv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, HasDerivWithinAt (v i)
      (sdsRhsV (fun _ ↦ 0) κ (fun j ↦ u j t) (fun j ↦ v j t) i) (Set.Ici 0) t) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ i j, c₀ ≤ ⟪u i t, u j t⟫_ℝ ∧ c₀ ≤ ⟪v i t, v j t⟫_ℝ) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ i j,
        1 - ⟪u i t, u j t⟫_ℝ ≤ (1 - c₀) * Real.exp (-(2 * κ * c₀ ^ 2) * t) ∧
        1 - ⟪v i t, v j t⟫_ℝ ≤ (1 - c₀) * Real.exp (-(2 * κ * c₀ ^ 2) * t)) := by
  let g := Sum.elim (fun p : Fin N × Fin N ↦ fun t ↦ ⟪u p.1 t, u p.2 t⟫_ℝ)
    (fun p : Fin N × Fin N ↦ fun t ↦ ⟪v p.1 t, v p.2 t⟫_ℝ)
  let g' := Sum.elim (fun p : Fin N × Fin N ↦ fun t ↦
      ⟪u p.1 t, sdsRhsU (fun _ ↦ 0) κ (fun j ↦ u j t) (fun j ↦ v j t) p.2⟫_ℝ +
        ⟪sdsRhsU (fun _ ↦ 0) κ (fun j ↦ u j t) (fun j ↦ v j t) p.1, u p.2 t⟫_ℝ)
    (fun p : Fin N × Fin N ↦ fun t ↦
      ⟪v p.1 t, sdsRhsV (fun _ ↦ 0) κ (fun j ↦ u j t) (fun j ↦ v j t) p.2⟫_ℝ +
        ⟪sdsRhsV (fun _ ↦ 0) κ (fun j ↦ u j t) (fun j ↦ v j t) p.1, v p.2 t⟫_ℝ)
  obtain ⟨hc₀_pos, hc₀_le1, hfloor, hexp⟩ := inner_exp_decay_of_pos_cone (g := g) (g' := g')
    (rate := fun c ↦ 2 * κ * c ^ 2) (Sum.inl (0, 0))
    (Sum.rec (fun p s hs ↦ (hu s hs p.1).inner ℝ (hu s hs p.2))
      (fun p s hs ↦ (hv s hs p.1).inner ℝ (hv s hs p.2)))
    (Sum.rec (fun p ↦ hpos_u0 p.1 p.2) (fun p ↦ hpos_v0 p.1 p.2))
    (Sum.rec (fun p ↦ by
        simpa [g, hnu 0 (le_refl _) p.1, hnu 0 (le_refl _) p.2] using
          real_inner_le_norm (u p.1 0) (u p.2 0))
      (fun p ↦ by
        simpa [g, hnv 0 (le_refl _) p.1, hnv 0 (le_refl _) p.2] using
          real_inner_le_norm (v p.1 0) (v p.2 0)))
    (fun s hs ↦ by simp [g, hnu s hs 0]) (fun _ _ ↦ by positivity)
    (fun a ha b _ hab ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) (by positivity))
    (fun s hs x c hc hge hxc ↦ match x with
      | Sum.inl p => sds_zeroFreq_inner_deriv_bound hκ hc (hnu s hs)
          (fun a b ↦ hge (Sum.inl (a, b))) (fun a b ↦ hge (Sum.inr (a, b))) hxc
      | Sum.inr p => by
        change _ ≤ ⟪v p.1 s, sdsRhsU (fun _ ↦ 0) κ (fun j ↦ v j s) (fun j ↦ u j s) p.2⟫_ℝ +
          ⟪sdsRhsU (fun _ ↦ 0) κ (fun j ↦ v j s) (fun j ↦ u j s) p.1, v p.2 s⟫_ℝ
        exact sds_zeroFreq_inner_deriv_bound hκ hc (hnv s hs)
          (fun a b ↦ hge (Sum.inr (a, b))) (fun a b ↦ hge (Sum.inl (a, b))) hxc)
  exact ⟨_, hc₀_pos, hc₀_le1,
    fun t ht i j ↦ ⟨hfloor t ht (Sum.inl (i, j)), hfloor t ht (Sum.inr (i, j))⟩,
    fun t ht i j ↦ ⟨hexp t ht (Sum.inl (i, j)), hexp t ht (Sum.inr (i, j))⟩⟩

private lemma skewExpCLM_norm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : Aᵀ = -A) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    ‖skewExpCLM A t x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, skewExpCLM_inner hA]

/-- Under uniform skew-symmetric frequencies `Ωᵀ = -Ω`, `Λᵀ = -Λ` and `0 < κ`, strictly
positive initial inner products keep the positivity cone forward-invariant with floor `c₀ > 0`
and enforce exponential pairwise synchronization to `0` at rate `κ * c₀ ^ 2`. -/
theorem prop2_2_pos_cone_and_exp_sync {N : ℕ} [NeZero N] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {Ω : Matrix ι₁ ι₁ ℝ} {Λ : Matrix ι₂ ι₂ ℝ} {κ : ℝ}
    {u : Fin N → ℝ → EuclideanSpace ℝ ι₁} {v : Fin N → ℝ → EuclideanSpace ℝ ι₂}
    (hΩ : Ωᵀ = -Ω) (hΛ : Λᵀ = -Λ) (hκ : 0 < κ)
    (hu0 : ∀ i, ‖u i 0‖ = 1) (hv0 : ∀ i, ‖v i 0‖ = 1)
    (hpos_u0 : ∀ i j, 0 < ⟪u i 0, u j 0⟫_ℝ) (hpos_v0 : ∀ i j, 0 < ⟪v i 0, v j 0⟫_ℝ)
    (hu : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, HasDerivWithinAt (u i)
      (sdsRhsU (fun _ ↦ Ω) κ (fun j ↦ u j t) (fun j ↦ v j t) i) (Set.Ici 0) t)
    (hv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, HasDerivWithinAt (v i)
      (sdsRhsV (fun _ ↦ Λ) κ (fun j ↦ u j t) (fun j ↦ v j t) i) (Set.Ici 0) t) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ i j, c₀ ≤ ⟪u i t, u j t⟫_ℝ ∧ c₀ ≤ ⟪v i t, v j t⟫_ℝ) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ i j,
        ‖u i t - u j t‖ ≤ Real.sqrt (2 * (1 - c₀)) * Real.exp (-(κ * c₀ ^ 2) * t) ∧
        ‖v i t - v j t‖ ≤ Real.sqrt (2 * (1 - c₀)) * Real.exp (-(κ * c₀ ^ 2) * t)) ∧
      Tendsto (fun t ↦ Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
        ‖u p.1 t - u p.2 t‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
        ‖v p.1 t - v p.2 t‖) atTop (𝓝 0) := by
  have hnorm : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, ‖u i t‖ = 1 ∧ ‖v i t‖ = 1 :=
    sds_sphere_invariance (fun _ ↦ hΩ) (fun _ ↦ hΛ) hu0 hv0 hu hv
  have hnu : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, ‖skewExpCLM Ω t (u i t)‖ = 1 :=
    fun t ht i ↦ (skewExpCLM_norm_eq hΩ t (u i t)).trans (hnorm t ht i).1
  have hnv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, ‖skewExpCLM Λ t (v i t)‖ = 1 :=
    fun t ht i ↦ (skewExpCLM_norm_eq hΛ t (v i t)).trans (hnorm t ht i).2
  obtain ⟨c₀, hc₀_pos, hc₀_le1, hfloor, hexp⟩ :=
    sds_zeroFreq_pos_cone_and_exp_sync (u := fun i t ↦ skewExpCLM Ω t (u i t))
      (v := fun i t ↦ skewExpCLM Λ t (v i t)) hκ hnu hnv
      (fun i j ↦ by simp only [skewExpCLM_zero]; exact hpos_u0 i j)
      (fun i j ↦ by simp only [skewExpCLM_zero]; exact hpos_v0 i j)
      (sds_comoving_deriv_u hΩ hΛ κ hu) (sds_comoving_deriv_v hΩ hΛ κ hv)
  have hfloor' : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i j, c₀ ≤ ⟪u i t, u j t⟫_ℝ ∧ c₀ ≤ ⟪v i t, v j t⟫_ℝ :=
    fun t ht i j ↦ by simpa only [skewExpCLM_inner hΩ, skewExpCLM_inner hΛ] using hfloor t ht i j
  have hbu : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i j,
      ‖u i t - u j t‖ ≤ Real.sqrt (2 * (1 - c₀)) * Real.exp (-(κ * c₀ ^ 2) * t) :=
    exp_sync_pair_bound (r := κ * c₀ ^ 2) hc₀_le1 (fun t ht i ↦ (hnorm t ht i).1)
      fun t ht i j ↦ by simpa only [skewExpCLM_inner hΩ, mul_assoc] using (hexp t ht i j).1
  have hbv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i j,
      ‖v i t - v j t‖ ≤ Real.sqrt (2 * (1 - c₀)) * Real.exp (-(κ * c₀ ^ 2) * t) :=
    exp_sync_pair_bound (r := κ * c₀ ^ 2) hc₀_le1 (fun t ht i ↦ (hnorm t ht i).2)
      fun t ht i j ↦ by simpa only [skewExpCLM_inner hΛ, mul_assoc] using (hexp t ht i j).2
  exact ⟨c₀, hc₀_pos, hc₀_le1, hfloor', fun t ht i j ↦ ⟨hbu t ht i j, hbv t ht i j⟩,
    tendsto_sup'_pair_exp_zero (g := fun i j t ↦ ‖u i t - u j t‖)
      (C := Real.sqrt (2 * (1 - c₀))) (r := κ * c₀ ^ 2)
      (mul_pos hκ (sq_pos_of_pos hc₀_pos)) (fun _ _ _ ↦ norm_nonneg _) hbu,
    tendsto_sup'_pair_exp_zero (g := fun i j t ↦ ‖v i t - v j t‖)
      (C := Real.sqrt (2 * (1 - c₀))) (r := κ * c₀ ^ 2)
      (mul_pos hκ (sq_pos_of_pos hc₀_pos)) (fun _ _ _ ↦ norm_nonneg _) hbv⟩

end Prop2_2

/-! ### 2. Gradient-Flow Structure & Energy Dissipation -/

section GradientFlow

variable {N : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Coupling potential `1 - N⁻² ∑ i j, ⟪u i, u j⟫ * ⟪v i, v j⟫` for the SDS model. -/
@[expose] noncomputable def sdsPotential (u : Fin N → EuclideanSpace ℝ ι₁)
    (v : Fin N → EuclideanSpace ℝ ι₂) : ℝ :=
  1 - ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, ⟪u i, u j⟫_ℝ * ⟪v i, v j⟫_ℝ

/-- Defining equality for `sdsPotential`. -/
theorem sdsPotential_def (u : Fin N → EuclideanSpace ℝ ι₁) (v : Fin N → EuclideanSpace ℝ ι₂) :
    sdsPotential u v =
      1 - ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, ⟪u i, u j⟫_ℝ * ⟪v i, v j⟫_ℝ := rfl

/-- Nonnegativity of `sdsPotential` on the product of closed unit balls. -/
theorem sdsPotential_nonneg_of_norm_le_one [NeZero N] {u : Fin N → EuclideanSpace ℝ ι₁}
    {v : Fin N → EuclideanSpace ℝ ι₂} (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1) :
    0 ≤ sdsPotential u v :=
  potential_nonneg_of_le_one (fun i j ↦ ⟪u i, u j⟫_ℝ * ⟪v i, v j⟫_ℝ) fun i j ↦
    (le_abs_self _).trans <| by rw [abs_mul]; exact (mul_le_mul
      ((abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (u i), hu i, hu j]))
      ((abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (v i), hv i, hv j]))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Orthogonal tangent projection `w - ⟪w, x⟫ x` onto the tangent space at `x`. -/
@[expose] def sphereProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w x : E) : E :=
  w - ⟪w, x⟫_ℝ • x

/-- Defining equality for `sphereProj`. -/
theorem sphereProj_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w x : E) :
    sphereProj w x = w - ⟪w, x⟫_ℝ • x := rfl

@[simp, grind =] theorem sphereProj_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w x : E) : sphereProj w x = w - ⟪w, x⟫_ℝ • x := rfl

/-- Tangent projection `sphereProj w x` is orthogonal to any unit vector `x`. -/
theorem inner_self_sphereProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w x : E} (hx : ‖x‖ = 1) : ⟪x, sphereProj w x⟫_ℝ = 0 := by
  rw [sphereProj_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx, one_pow,
    mul_one, real_inner_comm, sub_self]

private lemma inner_sphereProj_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w x : E} (hx : ‖x‖ = 1) : ⟪sphereProj w x, w⟫_ℝ = ‖sphereProj w x‖ ^ 2 := by
  have h0 : ⟪sphereProj w x, x⟫_ℝ = 0 := by rw [real_inner_comm, inner_self_sphereProj hx]
  conv_lhs => rhs; rw [show w = sphereProj w x + ⟪w, x⟫_ℝ • x by simp [sphereProj_apply]]
  rw [inner_add_right, real_inner_self_eq_norm_sq, inner_smul_right, h0, mul_zero, add_zero]

/-- Exact partial gradient of `sdsPotential` with respect to `u i`. -/
theorem hasGradientAt_sdsPotential_u (u : Fin N → EuclideanSpace ℝ ι₁)
    (v : Fin N → EuclideanSpace ℝ ι₂) (i : Fin N) :
    HasGradientAt (fun x ↦ sdsPotential (Function.update u i x) v)
      (-(2 / (N : ℝ) ^ 2) • ∑ j : Fin N, ⟪v i, v j⟫_ℝ • u j) (u i) := by
  let Dp : Fin N → EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₁ :=
    fun p ↦ if p = i then ContinuousLinearMap.id ℝ _ else 0
  have hg : ∀ p, HasFDerivAt (fun x ↦ Function.update u i x p) (Dp p) (u i) := fun p ↦ by
    by_cases hp : p = i
    · subst hp; simp only [Function.update_self, Dp, ↓reduceIte]; exact hasFDerivAt_id (u p)
    · simp only [Function.update_of_ne hp, Dp, hp, ↓reduceIte]; exact hasFDerivAt_const _ (u i)
  have hterm : ∀ p q, HasFDerivAt
      (fun x ↦ ⟪Function.update u i x p, Function.update u i x q⟫_ℝ * ⟪v p, v q⟫_ℝ)
      ((fderivInnerCLM ℝ (u p, u q)).comp ((Dp p).prod (Dp q)) |>.smulRight ⟪v p, v q⟫_ℝ)
      (u i) := fun p q ↦ by
    have hpq : HasFDerivAt (fun x ↦ ⟪Function.update u i x p, Function.update u i x q⟫_ℝ)
        ((fderivInnerCLM ℝ (u p, u q)).comp ((Dp p).prod (Dp q))) (u i) := by
      simpa only [Function.update_eq_self] using (hg p).inner ℝ (hg q)
    exact (hpq.mul_const ⟪v p, v q⟫_ℝ).congr_fderiv (by
      ext y; simp [smul_eq_mul, mul_comm])
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasFDerivAt_const (1 : ℝ) (u i)).sub ((HasFDerivAt.fun_sum fun p _ ↦
    HasFDerivAt.fun_sum fun q _ ↦ hterm p q).const_mul ((N : ℝ) ^ 2)⁻¹)).congr_fderiv ?_
  ext y
  have hsum : (∑ p : Fin N, ∑ q : Fin N,
      (⟪u p, Dp q y⟫_ℝ + ⟪Dp p y, u q⟫_ℝ) * ⟪v p, v q⟫_ℝ) =
      2 * ∑ j : Fin N, ⟪v i, v j⟫_ℝ * ⟪u j, y⟫_ℝ := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    have hs1 : (∑ p : Fin N, ∑ q : Fin N, ⟪u p, Dp q y⟫_ℝ * ⟪v p, v q⟫_ℝ) =
        ∑ j : Fin N, ⟪v i, v j⟫_ℝ * ⟪u j, y⟫_ℝ := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single i (fun q _ hq ↦ by simp [Dp, hq]) (by simp)]
      simp [Dp, mul_comm, real_inner_comm (v i)]
    have hs2 : (∑ p : Fin N, ∑ q : Fin N, ⟪Dp p y, u q⟫_ℝ * ⟪v p, v q⟫_ℝ) =
        ∑ j : Fin N, ⟪v i, v j⟫_ℝ * ⟪u j, y⟫_ℝ := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_eq_single i (fun p _ hp ↦ by simp [Dp, hp]) (by simp)]
      simp [Dp, real_inner_comm y (u q), mul_comm]
    rw [hs1, hs2, two_mul]
  simp only [zero_sub, neg_apply, smul_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    InnerProductSpace.toDual_apply_apply, inner_smul_left, sum_inner, conj_trivial, smul_eq_mul]
  rw [hsum]; ring

/-- Exact partial gradient of `sdsPotential` with respect to `v i`. -/
theorem hasGradientAt_sdsPotential_v (u : Fin N → EuclideanSpace ℝ ι₁)
    (v : Fin N → EuclideanSpace ℝ ι₂) (i : Fin N) :
    HasGradientAt (fun y ↦ sdsPotential u (Function.update v i y))
      (-(2 / (N : ℝ) ^ 2) • ∑ j : Fin N, ⟪u i, u j⟫_ℝ • v j) (v i) := by
  rw [show (fun y ↦ sdsPotential u (Function.update v i y)) =
      fun y ↦ sdsPotential (Function.update v i y) u from funext fun y ↦ by
    simp only [sdsPotential_def]; congr 2
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ mul_comm _ _]
  exact hasGradientAt_sdsPotential_u v u i

private lemma sdsRhsU_zeroFreq_eq_sphereProj [DecidableEq ι₁] (κ : ℝ)
    (u : Fin N → EuclideanSpace ℝ ι₁) (v : Fin N → EuclideanSpace ℝ ι₂) (i : Fin N) :
    sdsRhsU (fun _ ↦ 0) κ u v i =
      (κ / (N : ℝ)) • sphereProj (∑ j : Fin N, ⟪v i, v j⟫_ℝ • u j) (u i) := by
  rw [sdsRhsU_apply, map_zero, LinearMap.zero_apply, zero_add, sphereProj_apply]
  congr 1; simp_rw [smul_sub]; rw [Finset.sum_sub_distrib, sum_inner]
  congr 1; simp_rw [inner_smul_left, conj_trivial, smul_smul, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (u j) (u i)]

private lemma sdsRhsV_zeroFreq_eq_sphereProj [DecidableEq ι₂] (κ : ℝ)
    (u : Fin N → EuclideanSpace ℝ ι₁) (v : Fin N → EuclideanSpace ℝ ι₂) (i : Fin N) :
    sdsRhsV (fun _ ↦ 0) κ u v i =
      (κ / (N : ℝ)) • sphereProj (∑ j : Fin N, ⟪u i, u j⟫_ℝ • v j) (v i) :=
  sdsRhsU_zeroFreq_eq_sphereProj κ v u i

/-- Zero-frequency gradient-flow identity for `sdsRhsU`. -/
theorem sds_gradFlow_rhsU_zeroFreq [DecidableEq ι₁] (κ : ℝ)
    (u : Fin N → EuclideanSpace ℝ ι₁) (v : Fin N → EuclideanSpace ℝ ι₂) (i : Fin N) :
    sdsRhsU (fun _ ↦ 0) κ u v i = -((N : ℝ) * κ / 2) •
      sphereProj (gradient (fun x ↦ sdsPotential (Function.update u i x) v) (u i)) (u i) := by
  rw [(hasGradientAt_sdsPotential_u u v i).gradient, sdsRhsU_zeroFreq_eq_sphereProj]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    rw [sphereProj_apply, sphereProj_apply, inner_smul_left, conj_trivial, ← smul_smul,
      ← smul_sub, smul_smul]; congr 1; field_simp [hN']

/-- Zero-frequency gradient-flow identity for `sdsRhsV`. -/
theorem sds_gradFlow_rhsV_zeroFreq [DecidableEq ι₂] (κ : ℝ)
    (u : Fin N → EuclideanSpace ℝ ι₁) (v : Fin N → EuclideanSpace ℝ ι₂) (i : Fin N) :
    sdsRhsV (fun _ ↦ 0) κ u v i = -((N : ℝ) * κ / 2) •
      sphereProj (gradient (fun y ↦ sdsPotential u (Function.update v i y)) (v i)) (v i) := by
  rw [show (fun y ↦ sdsPotential u (Function.update v i y)) =
      fun y ↦ sdsPotential (Function.update v i y) u from funext fun y ↦ by
    simp only [sdsPotential_def]; congr 2
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ mul_comm _ _]
  exact sds_gradFlow_rhsU_zeroFreq κ v u i

/-- Full SDS vector field for `u`-agents decomposed into linear free flow plus tangent-projected
gradient of `sdsPotential`. -/
theorem sds_gradFlow_rhsU [DecidableEq ι₁] (Ω : Fin N → Matrix ι₁ ι₁ ℝ) (κ : ℝ)
    (u : Fin N → EuclideanSpace ℝ ι₁) (v : Fin N → EuclideanSpace ℝ ι₂) (i : Fin N) :
    sdsRhsU Ω κ u v i = Matrix.toEuclideanLin (Ω i) (u i) - ((N : ℝ) * κ / 2) •
      sphereProj (gradient (fun x ↦ sdsPotential (Function.update u i x) v) (u i)) (u i) := by
  have hzf := sds_gradFlow_rhsU_zeroFreq κ u v i
  rw [sdsRhsU_apply, map_zero, LinearMap.zero_apply, zero_add] at hzf
  rw [sdsRhsU_apply, hzf, sub_eq_add_neg, neg_smul]

/-- Full SDS vector field for `v`-agents decomposed into linear free flow plus tangent-projected
gradient of `sdsPotential`. -/
theorem sds_gradFlow_rhsV [DecidableEq ι₂] (Λ : Fin N → Matrix ι₂ ι₂ ℝ) (κ : ℝ)
    (u : Fin N → EuclideanSpace ℝ ι₁) (v : Fin N → EuclideanSpace ℝ ι₂) (i : Fin N) :
    sdsRhsV Λ κ u v i = Matrix.toEuclideanLin (Λ i) (v i) - ((N : ℝ) * κ / 2) •
      sphereProj (gradient (fun y ↦ sdsPotential u (Function.update v i y)) (v i)) (v i) := by
  have hzf := sds_gradFlow_rhsV_zeroFreq κ u v i
  rw [sdsRhsV_apply, map_zero, LinearMap.zero_apply, zero_add] at hzf
  rw [sdsRhsV_apply, hzf, sub_eq_add_neg, neg_smul]

private lemma sum_inner_deriv_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : Fin N → E) (c : Fin N → Fin N → ℝ) (hc : ∀ i j, c i j = c j i) :
    ∑ i : Fin N, ∑ j : Fin N, (⟪a i, b j⟫_ℝ + ⟪b i, a j⟫_ℝ) * c i j =
      2 * ∑ i : Fin N, ⟪b i, ∑ j : Fin N, c i j • a j⟫_ℝ := by
  have hswap : ∑ i : Fin N, ∑ j : Fin N, ⟪a i, b j⟫_ℝ * c i j =
      ∑ i : Fin N, ∑ j : Fin N, ⟪b i, a j⟫_ℝ * c i j := calc
    _ = ∑ j : Fin N, ∑ i : Fin N, ⟪a i, b j⟫_ℝ * c i j := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [real_inner_comm (a j) (b i), hc j i]
  rw [show ∑ i : Fin N, ∑ j : Fin N, (⟪a i, b j⟫_ℝ + ⟪b i, a j⟫_ℝ) * c i j =
      2 * ∑ i : Fin N, ∑ j : Fin N, ⟪b i, a j⟫_ℝ * c i j from by
    simp_rw [add_mul, Finset.sum_add_distrib]; rw [hswap, ← two_mul]]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right]; ring

private lemma sds_potential_deriv_zeroFreq [NeZero N] [DecidableEq ι₁] [DecidableEq ι₂]
    {κ : ℝ} {u : Fin N → ℝ → EuclideanSpace ℝ ι₁} {v : Fin N → ℝ → EuclideanSpace ℝ ι₂}
    (hu0 : ∀ i, ‖u i 0‖ = 1) (hv0 : ∀ i, ‖v i 0‖ = 1)
    (hu : ∀ s ∈ Set.Ici (0 : ℝ), ∀ i, HasDerivWithinAt (u i)
      (sdsRhsU (fun _ ↦ 0) κ (fun j ↦ u j s) (fun j ↦ v j s) i) (Set.Ici 0) s)
    (hv : ∀ s ∈ Set.Ici (0 : ℝ), ∀ i, HasDerivWithinAt (v i)
      (sdsRhsV (fun _ ↦ 0) κ (fun j ↦ u j s) (fun j ↦ v j s) i) (Set.Ici 0) s) :
    ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ sdsPotential (fun i ↦ u i s) (fun i ↦ v i s))
      (-(2 * κ / (N : ℝ) ^ 3) * ∑ i : Fin N,
        (‖sphereProj (∑ j : Fin N, ⟪v i t, v j t⟫_ℝ • u j t) (u i t)‖ ^ 2 +
          ‖sphereProj (∑ j : Fin N, ⟪u i t, u j t⟫_ℝ • v j t) (v i t)‖ ^ 2)) (Set.Ici 0) t := by
  have hnorm := sds_sphere_invariance (fun _ ↦ by simp) (fun _ ↦ by simp) hu0 hv0 hu hv
  intro t ht; have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let u' := fun i ↦ sdsRhsU (fun _ ↦ 0) κ (fun j ↦ u j t) (fun j ↦ v j t) i
  let v' := fun i ↦ sdsRhsV (fun _ ↦ 0) κ (fun j ↦ u j t) (fun j ↦ v j t) i
  refine ((hasDerivWithinAt_const t (Set.Ici 0) (1 : ℝ)).sub
    ((HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦
      ((hu t ht i).inner ℝ (hu t ht j)).mul ((hv t ht i).inner ℝ (hv t ht j))).const_smul
        ((N : ℝ) ^ 2)⁻¹)).congr_deriv ?_
  have hpu : ∀ i, ⟪u' i, ∑ j : Fin N, ⟪v i t, v j t⟫_ℝ • u j t⟫_ℝ =
      (κ / (N : ℝ)) * ‖sphereProj (∑ j : Fin N, ⟪v i t, v j t⟫_ℝ • u j t) (u i t)‖ ^ 2 := fun i ↦ by
    rw [show u' i = _ from sdsRhsU_zeroFreq_eq_sphereProj κ _ _ i, inner_smul_left, conj_trivial,
      inner_sphereProj_self (hnorm t ht i).1]
  have hpv : ∀ i, ⟪v' i, ∑ j : Fin N, ⟪u i t, u j t⟫_ℝ • v j t⟫_ℝ =
      (κ / (N : ℝ)) * ‖sphereProj (∑ j : Fin N, ⟪u i t, u j t⟫_ℝ • v j t) (v i t)‖ ^ 2 := fun i ↦ by
    rw [show v' i = _ from sdsRhsV_zeroFreq_eq_sphereProj κ _ _ i, inner_smul_left, conj_trivial,
      inner_sphereProj_self (hnorm t ht i).2]
  simp only [smul_eq_mul, zero_sub]; simp_rw [Finset.sum_add_distrib]
  rw [sum_inner_deriv_symm (fun i ↦ u i t) u' (fun i j ↦ ⟪v i t, v j t⟫_ℝ)
      (fun i j ↦ real_inner_comm (v j t) (v i t)),
    show ∑ i : Fin N, ∑ j : Fin N, ⟪u i t, u j t⟫_ℝ * (⟪v i t, v' j⟫_ℝ + ⟪v' i, v j t⟫_ℝ) =
      ∑ i : Fin N, ∑ j : Fin N, (⟪v i t, v' j⟫_ℝ + ⟪v' i, v j t⟫_ℝ) * ⟪u i t, u j t⟫_ℝ from
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
    sum_inner_deriv_symm (fun i ↦ v i t) v' (fun i j ↦ ⟪u i t, u j t⟫_ℝ)
      (fun i j ↦ real_inner_comm (u j t) (u i t))]
  simp_rw [hpu, hpv, ← Finset.mul_sum]; field_simp [hN.ne']

private lemma norm_sq_sphereProj_skewExpCLM {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : Aᵀ = -A) (t : ℝ) (a : Fin N → EuclideanSpace ℝ ι)
    (b : EuclideanSpace ℝ ι) (c : Fin N → ℝ) :
    ‖sphereProj (∑ j : Fin N, c j • skewExpCLM A t (a j)) (skewExpCLM A t b)‖ ^ 2 =
      ‖sphereProj (∑ j : Fin N, c j • a j) b‖ ^ 2 := by
  have hproj : sphereProj (∑ j : Fin N, c j • skewExpCLM A t (a j)) (skewExpCLM A t b) =
      skewExpCLM A t (sphereProj (∑ j : Fin N, c j • a j) b) := by
    simp only [sphereProj_apply, map_sub, map_smul, map_sum, sum_inner, inner_smul_left,
      conj_trivial, skewExpCLM_inner hA]
  rw [hproj, ← real_inner_self_eq_norm_sq, skewExpCLM_inner hA, real_inner_self_eq_norm_sq]

/-- Exact energy dissipation identity for uniform skew-symmetric SDS trajectories (`Ωᵀ = -Ω`,
`Λᵀ = -Λ`), expressed in terms of the tangent-projected coupling forces. -/
theorem sds_hasDerivAt_potential [NeZero N] [DecidableEq ι₁] [DecidableEq ι₂]
    {Ω : Matrix ι₁ ι₁ ℝ} {Λ : Matrix ι₂ ι₂ ℝ} (κ : ℝ)
    {u : Fin N → ℝ → EuclideanSpace ℝ ι₁} {v : Fin N → ℝ → EuclideanSpace ℝ ι₂}
    (hΩ : Ωᵀ = -Ω) (hΛ : Λᵀ = -Λ) (hu0 : ∀ i, ‖u i 0‖ = 1) (hv0 : ∀ i, ‖v i 0‖ = 1)
    (hu : ∀ s ∈ Set.Ici (0 : ℝ), ∀ i, HasDerivWithinAt (u i)
      (sdsRhsU (fun _ ↦ Ω) κ (fun j ↦ u j s) (fun j ↦ v j s) i) (Set.Ici 0) s)
    (hv : ∀ s ∈ Set.Ici (0 : ℝ), ∀ i, HasDerivWithinAt (v i)
      (sdsRhsV (fun _ ↦ Λ) κ (fun j ↦ u j s) (fun j ↦ v j s) i) (Set.Ici 0) s) :
    ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ sdsPotential (fun i ↦ u i s) (fun i ↦ v i s))
      (-(2 * κ / (N : ℝ) ^ 3) * ∑ i : Fin N,
        (‖sphereProj (∑ j : Fin N, ⟪v i t, v j t⟫_ℝ • u j t) (u i t)‖ ^ 2 +
          ‖sphereProj (∑ j : Fin N, ⟪u i t, u j t⟫_ℝ • v j t) (v i t)‖ ^ 2)) (Set.Ici 0) t := by
  let uT : Fin N → ℝ → EuclideanSpace ℝ ι₁ := fun i t ↦ skewExpCLM Ω t (u i t)
  let vT : Fin N → ℝ → EuclideanSpace ℝ ι₂ := fun i t ↦ skewExpCLM Λ t (v i t)
  have hderiv := sds_potential_deriv_zeroFreq (u := uT) (v := vT)
    (fun i ↦ by simp only [uT, skewExpCLM_zero, hu0 i])
    (fun i ↦ by simp only [vT, skewExpCLM_zero, hv0 i])
    (sds_comoving_deriv_u hΩ hΛ κ hu) (sds_comoving_deriv_v hΩ hΛ κ hv)
  have hpot_eq : ∀ s, sdsPotential (fun i ↦ u i s) (fun i ↦ v i s) =
      sdsPotential (fun i ↦ uT i s) (fun i ↦ vT i s) := fun s ↦ by
    simp only [sdsPotential_def, uT, vT, skewExpCLM_inner hΩ, skewExpCLM_inner hΛ]
  intro t ht
  have hd : HasDerivWithinAt (fun s ↦ sdsPotential (fun i ↦ u i s) (fun i ↦ v i s)) _
      (Set.Ici 0) t :=
    (hderiv t ht).congr_of_eventuallyEq (Eventually.of_forall hpot_eq) (hpot_eq t)
  refine hd.congr_deriv ?_
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [uT, vT]; simp_rw [skewExpCLM_inner hΛ, skewExpCLM_inner hΩ]
  rw [norm_sq_sphereProj_skewExpCLM hΩ t (fun j ↦ u j t) (u i t),
    norm_sq_sphereProj_skewExpCLM hΛ t (fun j ↦ v j t) (v i t)]

/-- Exact energy dissipation identity for zero-frequency SDS trajectories (`κ ≠ 0`). -/
theorem sds_hasDerivAt_potential_zeroFreq [NeZero N] [DecidableEq ι₁] [DecidableEq ι₂]
    {κ : ℝ} (hκ : κ ≠ 0) {u : Fin N → ℝ → EuclideanSpace ℝ ι₁}
    {v : Fin N → ℝ → EuclideanSpace ℝ ι₂} (hu0 : ∀ i, ‖u i 0‖ = 1) (hv0 : ∀ i, ‖v i 0‖ = 1)
    (hu : ∀ s ∈ Set.Ici (0 : ℝ), ∀ i, HasDerivWithinAt (u i)
      (sdsRhsU (fun _ ↦ 0) κ (fun j ↦ u j s) (fun j ↦ v j s) i) (Set.Ici 0) s)
    (hv : ∀ s ∈ Set.Ici (0 : ℝ), ∀ i, HasDerivWithinAt (v i)
      (sdsRhsV (fun _ ↦ 0) κ (fun j ↦ u j s) (fun j ↦ v j s) i) (Set.Ici 0) s) :
    ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ sdsPotential (fun i ↦ u i s) (fun i ↦ v i s))
      (-(2 / ((N : ℝ) * κ)) * ∑ i : Fin N,
        (‖sdsRhsU (fun _ ↦ 0) κ (fun j ↦ u j t) (fun j ↦ v j t) i‖ ^ 2 +
          ‖sdsRhsV (fun _ ↦ 0) κ (fun j ↦ u j t) (fun j ↦ v j t) i‖ ^ 2)) (Set.Ici 0) t := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N); intro t ht
  refine (sds_potential_deriv_zeroFreq hu0 hv0 hu hv t ht).congr_deriv ?_
  simp only [sdsRhsU_zeroFreq_eq_sphereProj, sdsRhsV_zeroFreq_eq_sphereProj, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, ← mul_add, ← Finset.mul_sum]; field_simp [hN.ne', hκ]

/-- Monotonicity of `sdsPotential` along forward solutions with uniform skew frequencies. -/
theorem sds_potential_antitone [NeZero N] [DecidableEq ι₁] [DecidableEq ι₂]
    {Ω : Matrix ι₁ ι₁ ℝ} {Λ : Matrix ι₂ ι₂ ℝ} {κ : ℝ}
    {u : Fin N → ℝ → EuclideanSpace ℝ ι₁} {v : Fin N → ℝ → EuclideanSpace ℝ ι₂}
    (hΩ : Ωᵀ = -Ω) (hΛ : Λᵀ = -Λ) (hκ : 0 ≤ κ)
    (hu0 : ∀ i, ‖u i 0‖ = 1) (hv0 : ∀ i, ‖v i 0‖ = 1)
    (hu : ∀ s ∈ Set.Ici (0 : ℝ), ∀ i, HasDerivWithinAt (u i)
      (sdsRhsU (fun _ ↦ Ω) κ (fun j ↦ u j s) (fun j ↦ v j s) i) (Set.Ici 0) s)
    (hv : ∀ s ∈ Set.Ici (0 : ℝ), ∀ i, HasDerivWithinAt (v i)
      (sdsRhsV (fun _ ↦ Λ) κ (fun j ↦ u j s) (fun j ↦ v j s) i) (Set.Ici 0) s) :
    AntitoneOn (fun t ↦ sdsPotential (fun i ↦ u i t) (fun i ↦ v i t)) (Set.Ici 0) := by
  have hderiv := sds_hasDerivAt_potential κ hΩ hΛ hu0 hv0 hu hv
  intro a ha b _ hab; rcases hab.eq_or_lt with rfl | hlt; · exact le_rfl
  simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (fun s hs ↦ (hderiv s (ha.trans hs.1)).continuousWithinAt.mono fun _ hr ↦ ha.trans hr.1)
    (fun s hs ↦ (hderiv s (ha.trans hs.1)).mono (Set.Ici_subset_Ici.mpr (ha.trans hs.1)))
    (fun _ _ ↦ by
      rw [neg_zero, zero_mul]
      have hpos : 0 ≤ 2 * κ / (N : ℝ) ^ 3 := by positivity
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (Finset.sum_nonneg fun _ _ ↦ by positivity))
    (Set.right_mem_Icc.mpr hlt.le)

/-- Concrete `S¹ × S²` synchronization witness with nonzero skew rotation `Ω ≠ 0`, `κ = 1`. -/
theorem sds_s1_s2_sync_witness :
    ∃ (Ω : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2))
      (v : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)), Ωᵀ = -Ω ∧ Ω ≠ 0 ∧ u 0 0 ≠ u 1 0 ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ i, ‖u i t‖ = 1 ∧ ‖v i t‖ = 1 ∧
        HasDerivAt (u i) (sdsRhsU (fun _ ↦ Ω) 1 (fun j ↦ u j t) (fun j ↦ v j t) i) t ∧
        HasDerivAt (v i) (sdsRhsV (fun _ ↦ (0 : Matrix (Fin 3) (Fin 3) ℝ)) 1
          (fun j ↦ u j t) (fun j ↦ v j t) i) t) ∧
      Tendsto (fun t ↦ Finset.univ.sup' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦
        ‖u p.1 t - u p.2 t‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Finset.univ.sup' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦
        ‖v p.1 t - v p.2 t‖) atTop (𝓝 0) := by
  let Ω : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else if i = 0 then -1 else 1
  let u₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[4 / 5, 3 / 5]]
  let v₀ : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![!₂[1, 0, 0], !₂[3 / 5, 4 / 5, 0]]
  have hΩ : Ωᵀ = -Ω := by ext i j; fin_cases i <;> fin_cases j <;> simp [Ω]
  have hu0 : ∀ i, ‖u₀ i‖ = 1 :=
    fun i ↦ by fin_cases i <;> rw [EuclideanSpace.norm_eq] <;> norm_num [u₀, Fin.sum_univ_two]
  have hv0 : ∀ i, ‖v₀ i‖ = 1 :=
    fun i ↦ by fin_cases i <;> rw [EuclideanSpace.norm_eq] <;> norm_num [v₀, Fin.sum_univ_three]
  obtain ⟨u, v, h0, hsol, _⟩ :=
    sds_existsUnique_globalForward (Λ := fun _ ↦ (0 : Matrix (Fin 3) (Fin 3) ℝ))
      1 u₀ v₀ (fun _ ↦ hΩ) (fun _ ↦ by ext; simp) hu0 hv0
  obtain ⟨_, _, _, _, _, hsyncU, hsyncV⟩ := prop2_2_pos_cone_and_exp_sync hΩ
    (by ext; simp : (0 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = -0)
    one_pos (fun i ↦ by rw [(h0 i).1]; exact hu0 i) (fun i ↦ by rw [(h0 i).2]; exact hv0 i)
    (fun i j ↦ by
      rw [(h0 i).1, (h0 j).1]
      fin_cases i <;> fin_cases j <;> norm_num [u₀, PiLp.inner_apply, Fin.sum_univ_two])
    (fun i j ↦ by
      rw [(h0 i).2, (h0 j).2]
      fin_cases i <;> fin_cases j <;> norm_num [v₀, PiLp.inner_apply, Fin.sum_univ_three])
    (fun t ht i ↦ (hsol t ht i).2.2.1.hasDerivWithinAt)
    (fun t ht i ↦ (hsol t ht i).2.2.2.hasDerivWithinAt)
  exact ⟨Ω, u, v, hΩ, fun h ↦ by simpa [Ω] using congr_fun (congr_fun h 1) 0,
    fun h ↦ absurd (congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h)
      (by rw [(h0 0).1, (h0 1).1]; norm_num [u₀]),
    hsol, hsyncU, hsyncV⟩

end GradientFlow

end Papers.arxiv_2103_17029
