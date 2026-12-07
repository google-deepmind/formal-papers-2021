module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khodr Shamseddine, "On the analyticity of
   WLUD^\infty functions of one variable and WLUD^\infty functions of several variables in a
   complete non-Archimedean valued field", arXiv:2108.12933 (v2),
   https://arxiv.org/abs/2108.12933. Original paper copyright (c) 2021 Khodr Shamseddine,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2108_12933.SeveralVariablesDefs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2108_12933.SeveralVariablesCalculus

/-!
# Regularity and Algebraic/Compositional Closure of Multivariate WLUD Maps

This module establishes `C¹` regularity (continuity of maps and Jacobian matrices) and algebraic
and compositional closure properties of multivariate weak local uniform differentiability over an
ordered field `𝒩` under standard Lean axioms, following Section 2 of Khodr Shamseddine,
*On the analyticity of $\mathrm{WLUD}^\infty$ functions of one variable and $\mathrm{WLUD}^\infty$
functions of several variables in a complete non-Archimedean valued field*, `arXiv:2108.12933v2`.

## Main declarations

* `Nonarchimedean.abs_jacobianMatrix_sub_le_of_wlud_bound`: uniform `6 * ε` Jacobian oscillation
  bound on a half-ball from a local WLUD remainder bound.
* `Nonarchimedean.IsWLUDMapAt.continuousAt_jacobian`,
  `Nonarchimedean.IsWLUDMapOn.continuousOn_jacobian`: every WLUD map is `C¹` (continuous with
  continuous partial derivatives / Jacobian matrix entries).
* `Nonarchimedean.isWLUDMapAt_const`, `Nonarchimedean.isWLUDMapAt_linearMap`,
  `Nonarchimedean.IsWLUDMapAt.add`, `Nonarchimedean.IsWLUDMapAt.smul`,
  `Nonarchimedean.IsWLUDMapAt.add_smul`, `Nonarchimedean.IsWLUDMapOn.add_smul`,
  `Nonarchimedean.IsWLUDMapAt.dotProduct`, `Nonarchimedean.IsWLUDMapAt.joinCoords`,
  `Nonarchimedean.isWLUDMapAt_truncCoords`, `Nonarchimedean.isWLUDMapAt_tailCoords`,
  `Nonarchimedean.IsWLUDMapAt.comp`, `Nonarchimedean.IsWLUDMapOn.comp`: closure of WLUD maps
  under constants, linear maps, linear combinations, dot products, coordinate pairing/projections,
  and composition.

## Source correspondence

* Section 2, Definition `` and surrounding properties (lines 214–231): `C¹`
  regularity and algebraic and compositional closure of multivariate WLUD maps.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_12933

namespace Nonarchimedean

section WLUDHelpers

variable {𝒩 : Type*} [Field 𝒩]

private lemma update_add_sub_self {n : ℕ} (x₀ : Fin n → 𝒩) (j : Fin n) (t : 𝒩) :
    Function.update x₀ j (x₀ j + t) - x₀ = t • Pi.single j 1 := by
  ext k
  by_cases hkj : k = j
  · subst hkj
    simp [Function.update_self]
  · simp [Function.update_of_ne hkj, Pi.single_eq_of_ne hkj]


end WLUDHelpers

section WLUDRegularity

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
  [TopologicalSpace 𝒩] [OrderTopology 𝒩]

omit [TopologicalSpace 𝒩] [OrderTopology 𝒩] in
/-- Uniform `6 * ε` bound on Jacobian matrix oscillation from a local WLUD remainder bound. -/
theorem abs_jacobianMatrix_sub_le_of_wlud_bound {n m : ℕ}
    {g : (Fin n → 𝒩) → (Fin m → 𝒩)} {Ω : Set (Fin n → 𝒩)} {x₀ : Fin n → 𝒩} {δ ε : 𝒩}
    (hδ : 0 < δ) (hsub : maxBall x₀ δ ⊆ Ω) (hdiff : ∀ x ∈ Ω, IsFrechetDiffAt g x)
    (hbound : ∀ x ∈ maxBall x₀ δ, ∀ y ∈ maxBall x₀ δ,
      maxNorm (g y - g x - frechetDeriv g x (y - x)) ≤ ε * maxNorm (y - x))
    {t : Fin n → 𝒩} (ht : t ∈ maxBall x₀ (δ / 2)) (i : Fin m) (j : Fin n) :
    |jacobianMatrix g t i j - jacobianMatrix g x₀ i j| ≤ 6 * ε := by
  let h : 𝒩 := δ / 2
  have hh : 0 < h := half_pos hδ
  let s : Fin n → 𝒩 := Function.update t j (t j + h)
  have ht_ball : t ∈ maxBall x₀ δ := maxBall_subset_maxBall (half_le_self hδ.le) ht
  have hs_sub_t : s - t = h • Pi.single j 1 := update_add_sub_self t j h
  have hnorm_st : maxNorm (s - t) = h := by
    rw [hs_sub_t, maxNorm_smul, maxNorm_piSingle, abs_one, mul_one, abs_of_pos hh]
  have hs_ball : s ∈ maxBall x₀ δ := by
    rw [mem_maxBall_iff] at ht ⊢
    have htr : maxNorm (s - x₀) ≤ maxNorm (s - t) + maxNorm (t - x₀) :=
      maxNorm_sub_le s t x₀
    have hsum : maxNorm (s - t) + maxNorm (t - x₀) < δ := by
      rw [hnorm_st]
      have hδh : h + h = δ := add_halves δ
      have hlt : h + maxNorm (t - x₀) < h + h := add_lt_add_right ht h
      linarith
    exact htr.trans_lt hsum
  have hx₀_ball : x₀ ∈ maxBall x₀ δ := self_mem_maxBall x₀ hδ
  have htx₀_lt : maxNorm (t - x₀) < h := mem_maxBall_iff.mp ht
  have hsx₀_le : maxNorm (s - x₀) ≤ 2 * h := by
    have htr : maxNorm (s - x₀) ≤ maxNorm (s - t) + maxNorm (t - x₀) :=
      maxNorm_sub_le s t x₀
    rw [hnorm_st] at htr
    linarith
  have hε0 : 0 ≤ ε := by
    have h0 := (maxNorm_nonneg (g s - g t - frechetDeriv g t (s - t))).trans
      (hbound t ht_ball s hs_ball)
    rw [hnorm_st] at h0
    exact nonneg_of_mul_nonneg_left h0 hh
  have h1 : |g s i - g x₀ i - (frechetDeriv g x₀ (s - x₀)) i| ≤ ε * (2 * h) := by
    have hb := hbound x₀ hx₀_ball s hs_ball
    have hc := (abs_apply_le_maxNorm (g s - g x₀ - frechetDeriv g x₀ (s - x₀)) i).trans hb
    exact hc.trans (mul_le_mul_of_nonneg_left hsx₀_le hε0)
  have h2 : |g t i - g x₀ i - (frechetDeriv g x₀ (t - x₀)) i| ≤ ε * h := by
    have hb := hbound x₀ hx₀_ball t ht_ball
    have hc := (abs_apply_le_maxNorm (g t - g x₀ - frechetDeriv g x₀ (t - x₀)) i).trans hb
    exact hc.trans (mul_le_mul_of_nonneg_left htx₀_lt.le hε0)
  have h3 : |g s i - g t i - (frechetDeriv g t (s - t)) i| ≤ ε * h := by
    have hb := hbound t ht_ball s hs_ball
    rw [hnorm_st] at hb
    exact (abs_apply_le_maxNorm (g s - g t - frechetDeriv g t (s - t)) i).trans hb
  have h_eval : ∀ x ∈ maxBall x₀ δ,
      (frechetDeriv g x (s - t)) i = jacobianMatrix g x i j * h := by
    intro x hx
    have hfd := hdiff x (hsub hx)
    rw [hfd.frechetDeriv_apply_eq_mulVec, hs_sub_t, Matrix.mulVec, dotProduct]
    have hsum :
        (∑ k : Fin n, jacobianMatrix g x i k * (h • Pi.single j (1 : 𝒩) : Fin n → 𝒩) k) =
          ∑ k : Fin n, if k = j then jacobianMatrix g x i j * h else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    rw [hsum, Finset.sum_ite_eq']
    simp
  have hdiff_lin : (frechetDeriv g x₀ (s - x₀)) i - (frechetDeriv g x₀ (t - x₀)) i =
      (frechetDeriv g x₀ (s - t)) i := by
    have hst : (s - x₀) - (t - x₀) = s - t := by abel
    rw [← Pi.sub_apply, ← map_sub, hst]
  have hid : (jacobianMatrix g t i j - jacobianMatrix g x₀ i j) * h =
      (g s i - g x₀ i - (frechetDeriv g x₀ (s - x₀)) i) -
        (g t i - g x₀ i - (frechetDeriv g x₀ (t - x₀)) i) -
        (g s i - g t i - (frechetDeriv g t (s - t)) i) := by
    have ht_eval := h_eval t ht_ball
    have hx₀_eval := h_eval x₀ hx₀_ball
    linarith [ht_eval, hx₀_eval, hdiff_lin]
  have hmul : |jacobianMatrix g t i j - jacobianMatrix g x₀ i j| * h ≤ 4 * ε * h := by
    calc
      |jacobianMatrix g t i j - jacobianMatrix g x₀ i j| * h
        = |(jacobianMatrix g t i j - jacobianMatrix g x₀ i j) * h| := by
          rw [abs_mul, abs_of_pos hh]
      _ ≤ |g s i - g x₀ i - (frechetDeriv g x₀ (s - x₀)) i| +
            |g t i - g x₀ i - (frechetDeriv g x₀ (t - x₀)) i| +
            |g s i - g t i - (frechetDeriv g t (s - t)) i| := by
          rw [hid]
          calc
            |((g s i - g x₀ i - (frechetDeriv g x₀ (s - x₀)) i) -
                (g t i - g x₀ i - (frechetDeriv g x₀ (t - x₀)) i)) -
                (g s i - g t i - (frechetDeriv g t (s - t)) i)|
              ≤ |(g s i - g x₀ i - (frechetDeriv g x₀ (s - x₀)) i) -
                  (g t i - g x₀ i - (frechetDeriv g x₀ (t - x₀)) i)| +
                  |g s i - g t i - (frechetDeriv g t (s - t)) i| := abs_sub _ _
            _ ≤ |g s i - g x₀ i - (frechetDeriv g x₀ (s - x₀)) i| +
                  |g t i - g x₀ i - (frechetDeriv g x₀ (t - x₀)) i| +
                  |g s i - g t i - (frechetDeriv g t (s - t)) i| :=
                add_le_add (abs_sub _ _) le_rfl
      _ ≤ ε * (2 * h) + ε * h + ε * h := add_le_add (add_le_add h1 h2) h3
      _ = 4 * ε * h := by ring
  have h4 : |jacobianMatrix g t i j - jacobianMatrix g x₀ i j| ≤ 4 * ε :=
    le_of_mul_le_mul_right hmul hh
  linarith

/-- A WLUD map at `x₀` is continuous at `x₀` and each entry of its Jacobian matrix is
continuous at `x₀` (`C¹` at `x₀`). -/
theorem IsWLUDMapAt.continuousAt_jacobian {n m : ℕ} {g : (Fin n → 𝒩) → (Fin m → 𝒩)}
    {Ω : Set (Fin n → 𝒩)} {x₀ : Fin n → 𝒩} (hg : IsWLUDMapAt g Ω x₀) :
    ContinuousAt g x₀ ∧
      ∀ i : Fin m, ∀ j : Fin n, ContinuousAt (fun x ↦ jacobianMatrix g x i j) x₀ := by
  rcases hg with ⟨_, _, U, _, _, _, hdiffU, hε_all⟩
  have hx₀U : x₀ ∈ U := by
    rcases hε_all 1 zero_lt_one with ⟨δ, hδ, hball, _⟩
    exact hball (self_mem_maxBall x₀ hδ)
  refine ⟨(hdiffU x₀ hx₀U).continuousAt, fun i j ↦ ?_⟩
  rw [ContinuousAt, Filter.tendsto_def]
  intro V hV
  rcases mem_nhds_iff_exists_Ioo_subset.mp hV with ⟨l, u, ⟨hl, hu⟩, hlu⟩
  let η : 𝒩 := min (jacobianMatrix g x₀ i j - l) (u - jacobianMatrix g x₀ i j)
  have hη : 0 < η := lt_min (sub_pos.mpr hl) (sub_pos.mpr hu)
  rcases hε_all (η / 7) (div_pos hη (by norm_num)) with ⟨δ, hδ, hball, hbound⟩
  refine mem_nhds_pi_iff_exists_maxBall.mpr ⟨δ / 2, half_pos hδ, fun t ht ↦ hlu ?_⟩
  have hle := abs_jacobianMatrix_sub_le_of_wlud_bound hδ hball hdiffU hbound ht i j
  have hlt : |jacobianMatrix g t i j - jacobianMatrix g x₀ i j| < η := by
    have h6 : 6 * (η / 7) < η := by linarith
    exact hle.trans_lt h6
  rw [abs_sub_lt_iff] at hlt
  have hmin₁ : η ≤ jacobianMatrix g x₀ i j - l := min_le_left _ _
  have hmin₂ : η ≤ u - jacobianMatrix g x₀ i j := min_le_right _ _
  exact ⟨by linarith, by linarith⟩

/-- A WLUD map on `Ω` is `C¹` on `Ω`: differentiable, continuous, and with continuous
Jacobian entries on `Ω`. -/
theorem IsWLUDMapOn.continuousOn_jacobian {n m : ℕ} {g : (Fin n → 𝒩) → (Fin m → 𝒩)}
    {Ω : Set (Fin n → 𝒩)} (hg : IsWLUDMapOn g Ω) :
    (∀ x ∈ Ω, IsFrechetDiffAt g x) ∧ ContinuousOn g Ω ∧
      ∀ i : Fin m, ∀ j : Fin n, ContinuousOn (fun x ↦ jacobianMatrix g x i j) Ω := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ (hg.2 x hx).continuousAt_jacobian.1.continuousWithinAt,
    fun i j x hx ↦ ((hg.2 x hx).continuousAt_jacobian.2 i j).continuousWithinAt⟩
  rcases hg.2 x hx with ⟨_, _, U, _, hxU, _, hdiffU, _⟩
  exact hdiffU x hxU

end WLUDRegularity

section WLUDClosure

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
  [TopologicalSpace 𝒩] [OrderTopology 𝒩]

/-- Constant maps are WLUD at any point of an open set. -/
theorem isWLUDMapAt_const {n m : ℕ} (c : Fin m → 𝒩) {Ω : Set (Fin n → 𝒩)}
    (hΩ : IsOpen Ω) {x₀ : Fin n → 𝒩} (hx₀ : x₀ ∈ Ω) :
    IsWLUDMapAt (fun _ ↦ c) Ω x₀ := by
  have h0 : ∀ x : Fin n → 𝒩,
      HasFrechetDerivAt (fun _ : Fin n → 𝒩 ↦ c) (0 : (Fin n → 𝒩) →ₗ[𝒩] (Fin m → 𝒩)) x :=
    fun x r hr ↦ ⟨1, zero_lt_one, fun z _ ↦ by simpa using mul_nonneg hr.le (maxNorm_nonneg _)⟩
  refine ⟨hΩ, hx₀, Ω, hΩ, hx₀, le_rfl, fun x _ ↦ (h0 x).isFrechetDiffAt, fun ε hε ↦ ?_⟩
  rcases mem_nhds_pi_iff_exists_maxBall.mp (hΩ.mem_nhds hx₀) with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, hball, fun x _ y _ ↦ ?_⟩
  rw [(h0 x).frechetDeriv_eq]
  simpa using mul_nonneg hε.le (maxNorm_nonneg (y - x))

/-- Linear maps are WLUD at any point of an open set. -/
theorem isWLUDMapAt_linearMap {n m : ℕ} (L : (Fin n → 𝒩) →ₗ[𝒩] (Fin m → 𝒩))
    {Ω : Set (Fin n → 𝒩)} (hΩ : IsOpen Ω) {x₀ : Fin n → 𝒩} (hx₀ : x₀ ∈ Ω) :
    IsWLUDMapAt L Ω x₀ := by
  have hdiff : ∀ x : Fin n → 𝒩, HasFrechetDerivAt L L x := fun x ε hε ↦
    ⟨1, zero_lt_one, fun y _ ↦ by
      rw [← map_sub, sub_self, maxNorm_zero]
      exact mul_nonneg hε.le (maxNorm_nonneg _)⟩
  refine ⟨hΩ, hx₀, Ω, hΩ, hx₀, le_rfl, fun x _ ↦ (hdiff x).isFrechetDiffAt, fun ε hε ↦ ?_⟩
  rcases mem_nhds_pi_iff_exists_maxBall.mp (hΩ.mem_nhds hx₀) with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, hball, fun x _ y _ ↦ ?_⟩
  rw [(hdiff x).frechetDeriv_eq, ← map_sub, sub_self, maxNorm_zero]
  exact mul_nonneg hε.le (maxNorm_nonneg _)

omit [OrderTopology 𝒩] in
/-- Addition of two WLUD maps at `x₀` is WLUD at `x₀`. -/
theorem IsWLUDMapAt.add {n m : ℕ} {f g : (Fin n → 𝒩) → (Fin m → 𝒩)}
    {Ω : Set (Fin n → 𝒩)} {x₀ : Fin n → 𝒩}
    (hf : IsWLUDMapAt f Ω x₀) (hg : IsWLUDMapAt g Ω x₀) :
    IsWLUDMapAt (fun x ↦ f x + g x) Ω x₀ := by
  rcases hf with ⟨hΩ, hx₀, U₁, hU₁, hxU₁, hU₁Ω, hdf, hbf⟩
  rcases hg with ⟨_, _, U₂, hU₂, hxU₂, _, hdg, hbg⟩
  have hdiff : ∀ x ∈ U₁ ∩ U₂,
      HasFrechetDerivAt (fun z ↦ f z + g z) (frechetDeriv f x + frechetDeriv g x) x := by
    intro x hx ε hε
    rcases (hdf x hx.1).hasFrechetDerivAt (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁, hb₁⟩
    rcases (hdg x hx.2).hasFrechetDerivAt (ε / 2) (half_pos hε) with ⟨δ₂, hδ₂, hb₂⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦ ?_⟩
    have hid : f y + g y - (f x + g x) - (frechetDeriv f x + frechetDeriv g x) (y - x) =
        (f y - f x - frechetDeriv f x (y - x)) + (g y - g x - frechetDeriv g x (y - x)) := by
      simp only [LinearMap.add_apply]; abel
    rw [hid]
    calc
      maxNorm ((f y - f x - frechetDeriv f x (y - x)) + (g y - g x - frechetDeriv g x (y - x)))
        ≤ maxNorm (f y - f x - frechetDeriv f x (y - x)) +
            maxNorm (g y - g x - frechetDeriv g x (y - x)) := maxNorm_add_le _ _
      _ ≤ ε / 2 * maxNorm (y - x) + ε / 2 * maxNorm (y - x) :=
        add_le_add (hb₁ y (hy.trans_le (min_le_left _ _))) (hb₂ y (hy.trans_le (min_le_right _ _)))
      _ = ε * maxNorm (y - x) := by ring
  refine ⟨hΩ, hx₀, U₁ ∩ U₂, hU₁.inter hU₂, ⟨hxU₁, hxU₂⟩, Set.inter_subset_left.trans hU₁Ω,
    fun x hx ↦ (hdiff x hx).isFrechetDiffAt, fun ε hε ↦ ?_⟩
  rcases hbf (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁, hb₁, hbound₁⟩
  rcases hbg (ε / 2) (half_pos hε) with ⟨δ₂, hδ₂, hb₂, hbound₂⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦
    ⟨hb₁ (hy.trans_le (min_le_left _ _)), hb₂ (hy.trans_le (min_le_right _ _))⟩,
    fun x hx y hy ↦ ?_⟩
  have hxU : x ∈ U₁ ∩ U₂ :=
    ⟨hb₁ (hx.trans_le (min_le_left _ _)), hb₂ (hx.trans_le (min_le_right _ _))⟩
  rw [(hdiff x hxU).frechetDeriv_eq]
  have hid : f y + g y - (f x + g x) - (frechetDeriv f x + frechetDeriv g x) (y - x) =
      (f y - f x - frechetDeriv f x (y - x)) + (g y - g x - frechetDeriv g x (y - x)) := by
    simp only [LinearMap.add_apply]; abel
  rw [hid]
  calc
    maxNorm ((f y - f x - frechetDeriv f x (y - x)) + (g y - g x - frechetDeriv g x (y - x)))
      ≤ maxNorm (f y - f x - frechetDeriv f x (y - x)) +
          maxNorm (g y - g x - frechetDeriv g x (y - x)) := maxNorm_add_le _ _
    _ ≤ ε / 2 * maxNorm (y - x) + ε / 2 * maxNorm (y - x) :=
      add_le_add (hbound₁ x (hx.trans_le (min_le_left _ _)) y (hy.trans_le (min_le_left _ _)))
        (hbound₂ x (hx.trans_le (min_le_right _ _)) y (hy.trans_le (min_le_right _ _)))
    _ = ε * maxNorm (y - x) := by ring

omit [OrderTopology 𝒩] in
/-- Scalar multiplication of a WLUD map at `x₀` is WLUD at `x₀`. -/
theorem IsWLUDMapAt.smul {n m : ℕ} (α : 𝒩) {g : (Fin n → 𝒩) → (Fin m → 𝒩)}
    {Ω : Set (Fin n → 𝒩)} {x₀ : Fin n → 𝒩} (hg : IsWLUDMapAt g Ω x₀) :
    IsWLUDMapAt (fun x ↦ α • g x) Ω x₀ := by
  rcases hg with ⟨hΩ, hx₀, U, hU, hxU, hUΩ, hdg, hbg⟩
  have hden : 0 < |α| + 1 := by positivity
  have hdiff : ∀ x ∈ U, HasFrechetDerivAt (fun z ↦ α • g z) (α • frechetDeriv g x) x := by
    intro x hx ε hε
    rcases (hdg x hx).hasFrechetDerivAt (ε / (|α| + 1)) (div_pos hε hden) with ⟨δ, hδ, hb⟩
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have hid : α • g y - α • g x - (α • frechetDeriv g x) (y - x) =
        α • (g y - g x - frechetDeriv g x (y - x)) := by
      simp only [LinearMap.smul_apply, smul_sub]
    rw [hid, maxNorm_smul]
    calc
      |α| * maxNorm (g y - g x - frechetDeriv g x (y - x))
        ≤ (|α| + 1) * (ε / (|α| + 1) * maxNorm (y - x)) :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one) (hb y hy) (maxNorm_nonneg _) hden.le
      _ = ε * maxNorm (y - x) := by field_simp [hden.ne']
  refine ⟨hΩ, hx₀, U, hU, hxU, hUΩ, fun x hx ↦ (hdiff x hx).isFrechetDiffAt, fun ε hε ↦ ?_⟩
  rcases hbg (ε / (|α| + 1)) (div_pos hε hden) with ⟨δ, hδ, hball, hbound⟩
  refine ⟨δ, hδ, hball, fun x hx y hy ↦ ?_⟩
  rw [(hdiff x (hball hx)).frechetDeriv_eq]
  have hid : α • g y - α • g x - (α • frechetDeriv g x) (y - x) =
      α • (g y - g x - frechetDeriv g x (y - x)) := by
    simp only [LinearMap.smul_apply, smul_sub]
  rw [hid, maxNorm_smul]
  calc
    |α| * maxNorm (g y - g x - frechetDeriv g x (y - x))
      ≤ (|α| + 1) * (ε / (|α| + 1) * maxNorm (y - x)) :=
        mul_le_mul (le_add_of_nonneg_right zero_le_one)
          (hbound x hx y hy) (maxNorm_nonneg _) hden.le
    _ = ε * maxNorm (y - x) := by field_simp [hden.ne']

omit [OrderTopology 𝒩] in
/-- Linear combination `f + α • g` of WLUD maps at `x₀` is WLUD at `x₀`. -/
theorem IsWLUDMapAt.add_smul {n m : ℕ} {f g : (Fin n → 𝒩) → (Fin m → 𝒩)} (α : 𝒩)
    {Ω : Set (Fin n → 𝒩)} {x₀ : Fin n → 𝒩}
    (hf : IsWLUDMapAt f Ω x₀) (hg : IsWLUDMapAt g Ω x₀) :
    IsWLUDMapAt (fun x ↦ f x + α • g x) Ω x₀ :=
  hf.add (hg.smul α)

omit [OrderTopology 𝒩] in
/-- Linear combination `f + α • g` of WLUD maps on `Ω` is WLUD on `Ω`. -/
theorem IsWLUDMapOn.add_smul {n m : ℕ} {f g : (Fin n → 𝒩) → (Fin m → 𝒩)} (α : 𝒩)
    {Ω : Set (Fin n → 𝒩)} (hf : IsWLUDMapOn f Ω) (hg : IsWLUDMapOn g Ω) :
    IsWLUDMapOn (fun x ↦ f x + α • g x) Ω :=
  ⟨hf.1, fun x hx ↦ (hf.2 x hx).add_smul α (hg.2 x hx)⟩

private lemma isWLUDMvAt_mul {n : ℕ} {f g : (Fin n → 𝒩) → 𝒩}
    {Ω : Set (Fin n → 𝒩)} {x₀ : Fin n → 𝒩}
    (hf : IsWLUDMvAt f Ω x₀) (hg : IsWLUDMvAt g Ω x₀) :
    IsWLUDMvAt (fun x ↦ f x * g x) Ω x₀ := by
  have hfp : IsWLUDMapAt (fun x (_ : Fin 1) ↦ f x) Ω x₀ :=
    isWLUDMvAt_iff_isWLUDMapAt_fin_one.mp hf
  have hgp : IsWLUDMapAt (fun x (_ : Fin 1) ↦ g x) Ω x₀ :=
    isWLUDMvAt_iff_isWLUDMapAt_fin_one.mp hg
  rcases hf with ⟨hΩ, hx₀, U₁, hU₁, hxU₁, hU₁Ω, hdf, hbf⟩
  rcases hg with ⟨_, _, U₂, hU₂, hxU₂, _, hdg, hbg⟩
  have hcont_f : ContinuousAt f x₀ := (hdf x₀ hxU₁).continuousAt
  have hcont_g : ContinuousAt g x₀ := (hdg x₀ hxU₂).continuousAt
  have hcont_gf : ∀ j : Fin n, ContinuousAt (fun x ↦ gradVec f x j) x₀ := by
    have hJ := hfp.continuousAt_jacobian.2 0
    intro j
    simpa [jacobianMatrix_apply, gradVec_apply] using hJ j
  have hdiff : ∀ x ∈ U₁ ∩ U₂,
      HasScalarFrechetDerivAt (fun z ↦ f z * g z)
        (g x • scalarFrechetDeriv f x + f x • scalarFrechetDeriv g x) x := by
    intro x hx ε hε
    let Lf := scalarFrechetDeriv f x
    let Lg := scalarFrechetDeriv g x
    let Cdf : 𝒩 := ∑ j : Fin n, |Lf (Pi.single j 1)|
    let Cdg : 𝒩 := ∑ j : Fin n, |Lg (Pi.single j 1)|
    have hBf : 0 < |f x| + 1 := by positivity
    have hBg : 0 < |g x| + 2 := by positivity
    have hCdf : 0 < Cdf + 1 := by
      have h0 : 0 ≤ Cdf := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    have hCdg : 0 < Cdg + 1 := by
      have h0 : 0 ≤ Cdg := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    rcases (hdf x hx.1).hasScalarFrechetDerivAt (ε / (3 * (|g x| + 2)))
      (div_pos hε (by positivity)) with ⟨δ₁, hδ₁, hb₁⟩
    rcases (hdg x hx.2).hasScalarFrechetDerivAt (ε / (3 * (|f x| + 1)))
      (div_pos hε (by positivity)) with ⟨δ₂, hδ₂, hb₂⟩
    rcases (hdg x hx.2).hasScalarFrechetDerivAt 1 zero_lt_one with ⟨δg₀, hδg₀, hbg₀⟩
    let η : 𝒩 := min 1 (ε / (3 * (Cdf + 1)))
    have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
    refine ⟨min (min δ₁ δ₂) (min δg₀ (η / (Cdg + 1))),
      lt_min (lt_min hδ₁ hδ₂) (lt_min hδg₀ (div_pos hη hCdg)), fun y hy ↦ ?_⟩
    have hy₁ : maxNorm (y - x) < δ₁ :=
      hy.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hy₂ : maxNorm (y - x) < δ₂ :=
      hy.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hyg₀ : maxNorm (y - x) < δg₀ :=
      hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hyη : maxNorm (y - x) < η / (Cdg + 1) :=
      hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hLg_bound : |Lg (y - x)| ≤ Cdg * maxNorm (y - x) := by
      have h1 : |Lg (y - x)| =
          |(LinearMap.pi fun _ : Fin 1 ↦ Lg) (y - x) 0| := rfl
      have h2 := abs_apply_le_maxNorm ((LinearMap.pi fun _ : Fin 1 ↦ Lg) (y - x)) 0
      have h3 := maxNorm_linearMap_le (LinearMap.pi fun _ : Fin 1 ↦ Lg) (y - x)
      have hC : (∑ _ : Fin 1, ∑ j : Fin n,
          |(LinearMap.pi fun _ : Fin 1 ↦ Lg) (Pi.single j 1) 0|) = Cdg := by
        simp [Cdg]
      have h3' : maxNorm ((LinearMap.pi fun _ : Fin 1 ↦ Lg) (y - x)) ≤ Cdg * maxNorm (y - x) := by
        simpa [hC] using h3
      exact h2.trans h3'
    have hLf_bound : |Lf (y - x)| ≤ Cdf * maxNorm (y - x) := by
      have h2 := abs_apply_le_maxNorm ((LinearMap.pi fun _ : Fin 1 ↦ Lf) (y - x)) 0
      have h3 := maxNorm_linearMap_le (LinearMap.pi fun _ : Fin 1 ↦ Lf) (y - x)
      have hC : (∑ _ : Fin 1, ∑ j : Fin n,
          |(LinearMap.pi fun _ : Fin 1 ↦ Lf) (Pi.single j 1) 0|) = Cdf := by
        simp [Cdf]
      have h3' : maxNorm ((LinearMap.pi fun _ : Fin 1 ↦ Lf) (y - x)) ≤ Cdf * maxNorm (y - x) := by
        simpa [hC] using h3
      exact h2.trans h3'
    have hg_diff : |g y - g x| ≤ η := by
      have hdiff_g : |g y - g x| ≤ (Cdg + 1) * maxNorm (y - x) := by
        have hsplit : g y - g x = (g y - g x - Lg (y - x)) + Lg (y - x) := by ring
        calc
          |g y - g x| ≤ |g y - g x - Lg (y - x)| + |Lg (y - x)| := by
            conv_lhs => rw [hsplit]
            exact abs_add_le _ _
          _ ≤ 1 * maxNorm (y - x) + Cdg * maxNorm (y - x) :=
            add_le_add (hbg₀ y hyg₀) hLg_bound
          _ = (Cdg + 1) * maxNorm (y - x) := by ring
      exact le_of_lt (by
        calc
          |g y - g x| ≤ (Cdg + 1) * maxNorm (y - x) := hdiff_g
          _ < (Cdg + 1) * (η / (Cdg + 1)) := mul_lt_mul_of_pos_left hyη hCdg
          _ = η := mul_div_cancel₀ η hCdg.ne')
    have hgy : |g y| ≤ |g x| + 2 := by
      have h1 : |g y| ≤ |g x| + |g y - g x| := by
        simpa [add_comm] using abs_add_le (g x) (g y - g x)
      have hη1 : η ≤ 1 := min_le_left _ _
      linarith
    have hid : f y * g y - f x * g x - (g x • Lf + f x • Lg) (y - x) =
        (f y - f x - Lf (y - x)) * g y + f x * (g y - g x - Lg (y - x)) +
          Lf (y - x) * (g y - g x) := by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
    have hp1 : |(f y - f x - Lf (y - x)) * g y| ≤ ε / 3 * maxNorm (y - x) := by
      rw [abs_mul]
      have hnn : 0 ≤ ε / (3 * (|g x| + 2)) * maxNorm (y - x) :=
        mul_nonneg (div_nonneg hε.le (by positivity)) (maxNorm_nonneg _)
      calc
        |f y - f x - Lf (y - x)| * |g y|
          ≤ (ε / (3 * (|g x| + 2)) * maxNorm (y - x)) * (|g x| + 2) :=
            mul_le_mul (hb₁ y hy₁) hgy (abs_nonneg _) hnn
        _ = ε / 3 * maxNorm (y - x) := by field_simp [hBg.ne']
    have hp2 : |f x * (g y - g x - Lg (y - x))| ≤ ε / 3 * maxNorm (y - x) := by
      rw [abs_mul]
      calc
        |f x| * |g y - g x - Lg (y - x)|
          ≤ (|f x| + 1) * (ε / (3 * (|f x| + 1)) * maxNorm (y - x)) :=
            mul_le_mul (le_add_of_nonneg_right zero_le_one) (hb₂ y hy₂) (abs_nonneg _) hBf.le
        _ = ε / 3 * maxNorm (y - x) := by field_simp [hBf.ne']
    have hp3 : |Lf (y - x) * (g y - g x)| ≤ ε / 3 * maxNorm (y - x) := by
      rw [abs_mul]
      have hCdf_le : Cdf ≤ Cdf + 1 := le_add_of_nonneg_right zero_le_one
      have hη_le : η ≤ ε / (3 * (Cdf + 1)) := min_le_right _ _
      have hnn : 0 ≤ (Cdf + 1) * maxNorm (y - x) :=
        mul_nonneg hCdf.le (maxNorm_nonneg _)
      calc
        |Lf (y - x)| * |g y - g x|
          ≤ ((Cdf + 1) * maxNorm (y - x)) * (ε / (3 * (Cdf + 1))) :=
            mul_le_mul (hLf_bound.trans (mul_le_mul_of_nonneg_right hCdf_le
              (maxNorm_nonneg _))) (hg_diff.trans hη_le) (abs_nonneg _) hnn
        _ = ε / 3 * maxNorm (y - x) := by field_simp [hCdf.ne']
    rw [hid]
    calc
      |(f y - f x - Lf (y - x)) * g y + f x * (g y - g x - Lg (y - x)) +
          Lf (y - x) * (g y - g x)|
        ≤ |(f y - f x - Lf (y - x)) * g y + f x * (g y - g x - Lg (y - x))| +
            |Lf (y - x) * (g y - g x)| := abs_add_le _ _
      _ ≤ |(f y - f x - Lf (y - x)) * g y| + |f x * (g y - g x - Lg (y - x))| +
            |Lf (y - x) * (g y - g x)| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ ε / 3 * maxNorm (y - x) + ε / 3 * maxNorm (y - x) + ε / 3 * maxNorm (y - x) :=
        add_le_add (add_le_add hp1 hp2) hp3
      _ = ε * maxNorm (y - x) := by ring
  have h_ball_bounds : ∃ δ₀ : 𝒩, 0 < δ₀ ∧ maxBall x₀ δ₀ ⊆ U₁ ∩ U₂ ∧
      (∀ x ∈ maxBall x₀ δ₀, |f x| ≤ |f x₀| + 1) ∧
      (∀ x ∈ maxBall x₀ δ₀, |g x| ≤ |g x₀| + 1) ∧
      (∀ x ∈ maxBall x₀ δ₀, ∀ j : Fin n, |gradVec f x j| ≤ |gradVec f x₀ j| + 1) := by
    have h_f_nhds : {x | |f x| ≤ |f x₀| + 1} ∈ nhds x₀ := by
      have hlt : {x | |f x - f x₀| < 1} ∈ nhds x₀ := by
        have hIoo : Set.Ioo (f x₀ - 1) (f x₀ + 1) ∈ nhds (f x₀) :=
          isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
        refine Filter.mem_of_superset (hcont_f.preimage_mem_nhds hIoo) fun x hx ↦ ?_
        exact abs_sub_lt_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
      refine Filter.mem_of_superset hlt fun x hx ↦ ?_
      have hx' : |f x - f x₀| < 1 := hx
      have h1 : |f x| ≤ |f x₀| + |f x - f x₀| := by
        simpa [add_comm] using abs_add_le (f x₀) (f x - f x₀)
      exact h1.trans (by linarith [hx'])
    have h_g_nhds : {x | |g x| ≤ |g x₀| + 1} ∈ nhds x₀ := by
      have hlt : {x | |g x - g x₀| < 1} ∈ nhds x₀ := by
        have hIoo : Set.Ioo (g x₀ - 1) (g x₀ + 1) ∈ nhds (g x₀) :=
          isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
        refine Filter.mem_of_superset (hcont_g.preimage_mem_nhds hIoo) fun x hx ↦ ?_
        exact abs_sub_lt_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
      refine Filter.mem_of_superset hlt fun x hx ↦ ?_
      have hx' : |g x - g x₀| < 1 := hx
      have h1 : |g x| ≤ |g x₀| + |g x - g x₀| := by
        simpa [add_comm] using abs_add_le (g x₀) (g x - g x₀)
      exact h1.trans (by linarith [hx'])
    have h_gf_nhds : {x | ∀ j : Fin n, |gradVec f x j| ≤ |gradVec f x₀ j| + 1} ∈ nhds x₀ := by
      have h_each : ∀ j : Fin n, {x | |gradVec f x j| ≤ |gradVec f x₀ j| + 1} ∈ nhds x₀ := by
        intro j
        have hlt : {x | |gradVec f x j - gradVec f x₀ j| < 1} ∈ nhds x₀ := by
          have hIoo : Set.Ioo (gradVec f x₀ j - 1) (gradVec f x₀ j + 1) ∈
              nhds (gradVec f x₀ j) := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
          refine Filter.mem_of_superset
            ((hcont_gf j).preimage_mem_nhds hIoo) fun x hx ↦ ?_
          exact abs_sub_lt_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
        refine Filter.mem_of_superset hlt fun x hx ↦ ?_
        have hx' : |gradVec f x j - gradVec f x₀ j| < 1 := hx
        have h1 : |gradVec f x j| ≤ |gradVec f x₀ j| + |gradVec f x j - gradVec f x₀ j| := by
          simpa [add_comm] using abs_add_le (gradVec f x₀ j) (gradVec f x j - gradVec f x₀ j)
        exact h1.trans (by linarith [hx'])
      have hbi : (⋂ j ∈ (Finset.univ : Finset (Fin n)),
          {x | |gradVec f x j| ≤ |gradVec f x₀ j| + 1}) ∈ nhds x₀ :=
        (Filter.biInter_finset_mem Finset.univ).mpr fun j _ ↦ h_each j
      refine Filter.mem_of_superset hbi fun x hx j ↦ ?_
      exact (Set.mem_iInter₂.mp hx) j (Finset.mem_univ j)
    have hU_nhds : (U₁ ∩ U₂) ∈ nhds x₀ := (hU₁.inter hU₂).mem_nhds ⟨hxU₁, hxU₂⟩
    have hall := Filter.inter_mem hU_nhds (Filter.inter_mem h_f_nhds
      (Filter.inter_mem h_g_nhds h_gf_nhds))
    rcases mem_nhds_pi_iff_exists_maxBall.mp hall with ⟨δ₀, hδ₀, hball₀⟩
    exact ⟨δ₀, hδ₀, fun x hx ↦ (hball₀ hx).1, fun x hx ↦ (hball₀ hx).2.1,
      fun x hx ↦ (hball₀ hx).2.2.1, fun x hx ↦ (hball₀ hx).2.2.2⟩
  rcases h_ball_bounds with ⟨δ₀, hδ₀, hU₀, hBf₀, hBg₀, hBgf₀⟩
  let Bf : 𝒩 := |f x₀| + 1
  let Bg : 𝒩 := |g x₀| + 1
  let Cgf : 𝒩 := ∑ j : Fin n, (|gradVec f x₀ j| + 1)
  have hBf_pos : 0 < Bf := by positivity
  have hBg_pos : 0 < Bg := by positivity
  have hCgf_pos : 0 < Cgf + 1 := by
    have h0 : 0 ≤ Cgf := Finset.sum_nonneg fun j _ ↦ by positivity
    linarith
  refine ⟨hΩ, hx₀, U₁ ∩ U₂, hU₁.inter hU₂, ⟨hxU₁, hxU₂⟩, Set.inter_subset_left.trans hU₁Ω,
    fun x hx ↦ (hdiff x hx).isScalarFrechetDiffAt, fun ε hε ↦ ?_⟩
  rcases hbf (ε / (3 * Bg)) (div_pos hε (by positivity)) with ⟨δ₁, hδ₁, hb₁, hbound₁⟩
  rcases hbg (ε / (3 * Bf)) (div_pos hε (by positivity)) with ⟨δ₂, hδ₂, hb₂, hbound₂⟩
  have hg_osc : ∃ δ₄ : 𝒩, 0 < δ₄ ∧
      ∀ x ∈ maxBall x₀ δ₄, ∀ y ∈ maxBall x₀ δ₄,
        |g y - g x| ≤ ε / (3 * (Cgf + 1)) := by
    let r : 𝒩 := ε / (6 * (Cgf + 1))
    have hr : 0 < r := div_pos hε (by positivity)
    have hIoo : Set.Ioo (g x₀ - r) (g x₀ + r) ∈ nhds (g x₀) :=
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    rcases mem_nhds_pi_iff_exists_maxBall.mp (hcont_g.preimage_mem_nhds hIoo) with
      ⟨δ₄, hδ₄, hball₄⟩
    refine ⟨δ₄, hδ₄, fun x hx y hy ↦ ?_⟩
    have hxI := hball₄ hx
    have hyI := hball₄ hy
    have hgx : |g x - g x₀| < r := abs_sub_lt_iff.mpr ⟨by linarith [hxI.2], by linarith [hxI.1]⟩
    have hgy : |g y - g x₀| < r := abs_sub_lt_iff.mpr ⟨by linarith [hyI.2], by linarith [hyI.1]⟩
    have hsplit : g y - g x = (g y - g x₀) - (g x - g x₀) := by ring
    calc
      |g y - g x| ≤ |g y - g x₀| + |g x - g x₀| := by
        rw [hsplit]; exact abs_sub _ _
      _ ≤ r + r := add_le_add hgy.le hgx.le
      _ = ε / (3 * (Cgf + 1)) := by dsimp [r]; ring_nf; field_simp [hCgf_pos.ne']; ring
  rcases hg_osc with ⟨δ₄, hδ₄, hosc⟩
  let δ : 𝒩 := min (min δ₀ δ₁) (min δ₂ δ₄)
  have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ₁) (lt_min hδ₂ hδ₄)
  refine ⟨δ, hδ, fun y hy ↦ hU₀ (hy.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
    fun x hx y hy ↦ ?_⟩
  have hx₀ : x ∈ maxBall x₀ δ₀ := hx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hy₀ : y ∈ maxBall x₀ δ₀ := hy.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hx₁ : x ∈ maxBall x₀ δ₁ := hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hy₁ : y ∈ maxBall x₀ δ₁ := hy.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hx₂ : x ∈ maxBall x₀ δ₂ := hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hy₂ : y ∈ maxBall x₀ δ₂ := hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hx₄ : x ∈ maxBall x₀ δ₄ := hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hy₄ : y ∈ maxBall x₀ δ₄ := hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hxU : x ∈ U₁ ∩ U₂ := hU₀ hx₀
  have hgrad : ∀ j : Fin n, gradVec (fun z ↦ f z * g z) x j =
      gradVec f x j * g x + f x * gradVec g x j := by
    intro j
    rw [gradVec_apply, gradVec_apply, gradVec_apply]
    exact partialDeriv_mul ((hdf x hxU.1).isPartialDiffAt j) ((hdg x hxU.2).isPartialDiffAt j)
  have hsum_grad : (∑ j : Fin n, gradVec (fun z ↦ f z * g z) x j * (y j - x j)) =
      g x * (∑ j : Fin n, gradVec f x j * (y j - x j)) +
        f x * (∑ j : Fin n, gradVec g x j * (y j - x j)) := by
    simp_rw [hgrad, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hid : f y * g y - f x * g x -
      ∑ j : Fin n, gradVec (fun z ↦ f z * g z) x j * (y j - x j) =
      (f y - f x - ∑ j : Fin n, gradVec f x j * (y j - x j)) * g y +
        f x * (g y - g x - ∑ j : Fin n, gradVec g x j * (y j - x j)) +
        (∑ j : Fin n, gradVec f x j * (y j - x j)) * (g y - g x) := by
    rw [hsum_grad]; ring
  have hp1 : |(f y - f x - ∑ j : Fin n, gradVec f x j * (y j - x j)) * g y| ≤
      ε / 3 * maxNorm (y - x) := by
    rw [abs_mul]
    have hnn : 0 ≤ ε / (3 * Bg) * maxNorm (y - x) :=
      mul_nonneg (div_nonneg hε.le (by positivity)) (maxNorm_nonneg _)
    calc
      |f y - f x - ∑ j : Fin n, gradVec f x j * (y j - x j)| * |g y|
        ≤ (ε / (3 * Bg) * maxNorm (y - x)) * Bg :=
          mul_le_mul (hbound₁ x hx₁ y hy₁) (hBg₀ y hy₀) (abs_nonneg _) hnn
      _ = ε / 3 * maxNorm (y - x) := by field_simp [hBg_pos.ne']
  have hp2 : |f x * (g y - g x - ∑ j : Fin n, gradVec g x j * (y j - x j))| ≤
      ε / 3 * maxNorm (y - x) := by
    rw [abs_mul]
    calc
      |f x| * |g y - g x - ∑ j : Fin n, gradVec g x j * (y j - x j)|
        ≤ Bf * (ε / (3 * Bf) * maxNorm (y - x)) :=
          mul_le_mul (hBf₀ x hx₀) (hbound₂ x hx₂ y hy₂) (abs_nonneg _) hBf_pos.le
      _ = ε / 3 * maxNorm (y - x) := by field_simp [hBf_pos.ne']
  have hp3 : |(∑ j : Fin n, gradVec f x j * (y j - x j)) * (g y - g x)| ≤
      ε / 3 * maxNorm (y - x) := by
    rw [abs_mul]
    have hsum_le : |∑ j : Fin n, gradVec f x j * (y j - x j)| ≤
        (Cgf + 1) * maxNorm (y - x) := by
      calc
        |∑ j : Fin n, gradVec f x j * (y j - x j)|
          ≤ ∑ j : Fin n, |gradVec f x j * (y j - x j)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, |gradVec f x j| * |y j - x j| := by simp only [abs_mul]
        _ ≤ ∑ j : Fin n, (|gradVec f x₀ j| + 1) * maxNorm (y - x) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul (hBgf₀ x hx₀ j) (abs_apply_le_maxNorm (y - x) j) (abs_nonneg _)
              (by positivity)
        _ = Cgf * maxNorm (y - x) := (Finset.sum_mul _ _ _).symm
        _ ≤ (Cgf + 1) * maxNorm (y - x) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (maxNorm_nonneg _)
    have hnn : 0 ≤ (Cgf + 1) * maxNorm (y - x) := mul_nonneg hCgf_pos.le (maxNorm_nonneg _)
    calc
      |∑ j : Fin n, gradVec f x j * (y j - x j)| * |g y - g x|
        ≤ ((Cgf + 1) * maxNorm (y - x)) * (ε / (3 * (Cgf + 1))) :=
          mul_le_mul hsum_le (hosc x hx₄ y hy₄) (abs_nonneg _) hnn
      _ = ε / 3 * maxNorm (y - x) := by field_simp [hCgf_pos.ne']
  rw [hid]
  calc
    |(f y - f x - ∑ j : Fin n, gradVec f x j * (y j - x j)) * g y +
        f x * (g y - g x - ∑ j : Fin n, gradVec g x j * (y j - x j)) +
        (∑ j : Fin n, gradVec f x j * (y j - x j)) * (g y - g x)|
      ≤ |(f y - f x - ∑ j : Fin n, gradVec f x j * (y j - x j)) * g y +
          f x * (g y - g x - ∑ j : Fin n, gradVec g x j * (y j - x j))| +
          |(∑ j : Fin n, gradVec f x j * (y j - x j)) * (g y - g x)| := abs_add_le _ _
    _ ≤ |(f y - f x - ∑ j : Fin n, gradVec f x j * (y j - x j)) * g y| +
          |f x * (g y - g x - ∑ j : Fin n, gradVec g x j * (y j - x j))| +
          |(∑ j : Fin n, gradVec f x j * (y j - x j)) * (g y - g x)| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ε / 3 * maxNorm (y - x) + ε / 3 * maxNorm (y - x) + ε / 3 * maxNorm (y - x) :=
      add_le_add (add_le_add hp1 hp2) hp3
    _ = ε * maxNorm (y - x) := by ring

omit [OrderTopology 𝒩] in
/-- Scalar addition preserves `IsWLUDMvAt`. -/
private lemma isWLUDMvAt_add {n : ℕ} {f g : (Fin n → 𝒩) → 𝒩}
    {Ω : Set (Fin n → 𝒩)} {x₀ : Fin n → 𝒩}
    (hf : IsWLUDMvAt f Ω x₀) (hg : IsWLUDMvAt g Ω x₀) :
    IsWLUDMvAt (fun x ↦ f x + g x) Ω x₀ := by
  rw [isWLUDMvAt_iff_isWLUDMapAt_fin_one] at hf hg ⊢
  exact hf.add hg

/-- Finite sum preserves `IsWLUDMvAt`. -/
private lemma isWLUDMvAt_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (Fin n → 𝒩) → 𝒩} {Ω : Set (Fin n → 𝒩)} (hΩ : IsOpen Ω)
    {x₀ : Fin n → 𝒩} (hx₀ : x₀ ∈ Ω) (hf : ∀ i ∈ s, IsWLUDMvAt (f i) Ω x₀) :
    IsWLUDMvAt (fun x ↦ ∑ i ∈ s, f i x) Ω x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [isWLUDMvAt_iff_isWLUDMapAt_fin_one]
    exact isWLUDMapAt_const (0 : Fin 1 → 𝒩) hΩ hx₀
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact isWLUDMvAt_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Dot product `x ↦ ∑ i, f x i * g x i` of two WLUD maps at `x₀` is WLUD at `x₀`. -/
theorem IsWLUDMapAt.dotProduct {n m : ℕ} {f g : (Fin n → 𝒩) → (Fin m → 𝒩)}
    {Ω : Set (Fin n → 𝒩)} {x₀ : Fin n → 𝒩}
    (hf : IsWLUDMapAt f Ω x₀) (hg : IsWLUDMapAt g Ω x₀) :
    IsWLUDMvAt (fun x ↦ ∑ i : Fin m, f x i * g x i) Ω x₀ := by
  have h_proj : ∀ {q : ℕ} {h : (Fin n → 𝒩) → (Fin q → 𝒩)},
      IsWLUDMapAt h Ω x₀ → ∀ i : Fin q, IsWLUDMvAt (fun x ↦ h x i) Ω x₀ := by
    intro q h hh i
    rw [isWLUDMvAt_iff_isWLUDMapAt_fin_one]
    rcases hh with ⟨hΩ, hx₀, U, hU, hxU, hUΩ, hdiff, hb⟩
    refine ⟨hΩ, hx₀, U, hU, hxU, hUΩ, ?_, ?_⟩
    · intro x hx
      rw [isFrechetDiffAt_iff_forall_coord]
      intro _
      exact isFrechetDiffAt_iff_forall_coord.mp (hdiff x hx) i
    · intro ε hε
      rcases hb ε hε with ⟨δ, hδ, hball, hbound⟩
      refine ⟨δ, hδ, hball, fun x hx y hy ↦ ?_⟩
      have hfd := hdiff x (hball hx)
      have hi : IsScalarFrechetDiffAt (fun z ↦ h z i) x :=
        isFrechetDiffAt_iff_forall_coord.mp hfd i
      have hfd1 : IsFrechetDiffAt (fun z (_ : Fin 1) ↦ h z i) x :=
        isFrechetDiffAt_iff_forall_coord.mpr fun _ ↦ hi
      have hL1 : frechetDeriv (fun z (_ : Fin 1) ↦ h z i) x (y - x) 0 =
          (frechetDeriv h x (y - x)) i := by
        rw [hfd1.frechetDeriv_apply_eq_mulVec, hfd.frechetDeriv_apply_eq_mulVec,
          Matrix.mulVec, Matrix.mulVec, _root_.dotProduct, _root_.dotProduct]
        rfl
      have hvec : (fun _ : Fin 1 ↦ h y i) - (fun _ : Fin 1 ↦ h x i) -
          frechetDeriv (fun z (_ : Fin 1) ↦ h z i) x (y - x) =
          fun _ ↦ (h y - h x - frechetDeriv h x (y - x)) i := by
        ext k
        rw [Fin.eq_zero k]
        simp only [Pi.sub_apply, hL1]
      rw [hvec, maxNorm_fin_one]
      exact (abs_apply_le_maxNorm (h y - h x - frechetDeriv h x (y - x)) i).trans
        (hbound x hx y hy)
  exact isWLUDMvAt_sum Finset.univ hf.1 hf.2.1 fun i _ ↦
    isWLUDMvAt_mul (h_proj hf i) (h_proj hg i)

omit [OrderTopology 𝒩] in
/-- Coordinate pairing `joinCoords` preserves `IsWLUDMapAt`. -/
theorem IsWLUDMapAt.joinCoords {n m p : ℕ} (hmp : m ≤ p)
    {f : (Fin n → 𝒩) → (Fin (p - m) → 𝒩)} {g : (Fin n → 𝒩) → (Fin m → 𝒩)}
    {Ω : Set (Fin n → 𝒩)} {x₀ : Fin n → 𝒩}
    (hf : IsWLUDMapAt f Ω x₀) (hg : IsWLUDMapAt g Ω x₀) :
    IsWLUDMapAt (fun x ↦ Nonarchimedean.joinCoords hmp (f x) (g x)) Ω x₀ := by
  rcases hf with ⟨hΩ, hx₀, U₁, hU₁, hxU₁, hU₁Ω, hdf, hbf⟩
  rcases hg with ⟨_, _, U₂, hU₂, hxU₂, _, hdg, hbg⟩
  have hdiff : ∀ x ∈ U₁ ∩ U₂,
      HasFrechetDerivAt (fun z ↦ Nonarchimedean.joinCoords hmp (f z) (g z))
        ((joinLinearMap hmp).comp ((frechetDeriv f x).prod (frechetDeriv g x))) x := by
    intro x hx ε hε
    rcases (hdf x hx.1).hasFrechetDerivAt ε hε with ⟨δ₁, hδ₁, hb₁⟩
    rcases (hdg x hx.2).hasFrechetDerivAt ε hε with ⟨δ₂, hδ₂, hb₂⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦ ?_⟩
    have hid : Nonarchimedean.joinCoords hmp (f y) (g y) -
        Nonarchimedean.joinCoords hmp (f x) (g x) -
        ((joinLinearMap hmp).comp ((frechetDeriv f x).prod (frechetDeriv g x))) (y - x) =
        Nonarchimedean.joinCoords hmp (f y - f x - frechetDeriv f x (y - x))
          (g y - g x - frechetDeriv g x (y - x)) := by
      ext i
      by_cases hi : i.1 < p - m <;>
        simp [joinLinearMap_apply, joinCoords_def, hi, sub_eq_add_neg, add_assoc]
    rw [hid, maxNorm_joinCoords]
    exact max_le (hb₁ y (hy.trans_le (min_le_left _ _))) (hb₂ y (hy.trans_le (min_le_right _ _)))
  refine ⟨hΩ, hx₀, U₁ ∩ U₂, hU₁.inter hU₂, ⟨hxU₁, hxU₂⟩, Set.inter_subset_left.trans hU₁Ω,
    fun x hx ↦ (hdiff x hx).isFrechetDiffAt, fun ε hε ↦ ?_⟩
  rcases hbf ε hε with ⟨δ₁, hδ₁, hb₁, hbound₁⟩
  rcases hbg ε hε with ⟨δ₂, hδ₂, hb₂, hbound₂⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦
    ⟨hb₁ (hy.trans_le (min_le_left _ _)), hb₂ (hy.trans_le (min_le_right _ _))⟩,
    fun x hx y hy ↦ ?_⟩
  have hxU : x ∈ U₁ ∩ U₂ :=
    ⟨hb₁ (hx.trans_le (min_le_left _ _)), hb₂ (hx.trans_le (min_le_right _ _))⟩
  rw [(hdiff x hxU).frechetDeriv_eq]
  have hid : Nonarchimedean.joinCoords hmp (f y) (g y) -
      Nonarchimedean.joinCoords hmp (f x) (g x) -
      ((joinLinearMap hmp).comp ((frechetDeriv f x).prod (frechetDeriv g x))) (y - x) =
      Nonarchimedean.joinCoords hmp (f y - f x - frechetDeriv f x (y - x))
        (g y - g x - frechetDeriv g x (y - x)) := by
    ext i
    by_cases hi : i.1 < p - m <;>
      simp [joinLinearMap_apply, joinCoords_def, hi, sub_eq_add_neg, add_assoc]
  rw [hid, maxNorm_joinCoords]
  exact max_le (hbound₁ x (hx.trans_le (min_le_left _ _)) y (hy.trans_le (min_le_left _ _)))
    (hbound₂ x (hx.trans_le (min_le_right _ _)) y (hy.trans_le (min_le_right _ _)))

/-- `truncCoords` preserves `IsWLUDMapAt`. -/
theorem isWLUDMapAt_truncCoords {n m : ℕ} {Ω : Set (Fin n → 𝒩)}
    (hΩ : IsOpen Ω) {x₀ : Fin n → 𝒩} (hx₀ : x₀ ∈ Ω) :
    IsWLUDMapAt (fun x ↦ truncCoords (m := m) x) Ω x₀ :=
  isWLUDMapAt_linearMap (truncLinearMap n m) hΩ hx₀

/-- `tailCoords` preserves `IsWLUDMapAt`. -/
theorem isWLUDMapAt_tailCoords {n m : ℕ} (hmn : m ≤ n) {Ω : Set (Fin n → 𝒩)}
    (hΩ : IsOpen Ω) {x₀ : Fin n → 𝒩} (hx₀ : x₀ ∈ Ω) :
    IsWLUDMapAt (fun x ↦ tailCoords hmn x) Ω x₀ :=
  isWLUDMapAt_linearMap (tailLinearMap hmn) hΩ hx₀

/-- Composition `g ∘ f` of WLUD maps at `x₀` is WLUD at `x₀`. -/
theorem IsWLUDMapAt.comp {n m p : ℕ} {f : (Fin n → 𝒩) → (Fin m → 𝒩)}
    {g : (Fin m → 𝒩) → (Fin p → 𝒩)} {A : Set (Fin n → 𝒩)} {C : Set (Fin m → 𝒩)}
    {x₀ : Fin n → 𝒩} (hf : IsWLUDMapAt f A x₀) (hg : IsWLUDMapAt g C (f x₀)) :
    IsWLUDMapAt (g ∘ f) A x₀ := by
  have hf_copy := hf
  have hg_copy := hg
  rcases hf with ⟨hA, hx₀A, U₁, hU₁, hx₀U₁, hU₁A, hdf, hbf⟩
  rcases hg with ⟨hC, hfx₀C, U₂, hU₂, hfx₀U₂, hU₂C, hdg, hbg⟩
  have hcont_f : ContinuousAt f x₀ := (hdf x₀ hx₀U₁).continuousAt
  have hcont_Jf := hf_copy.continuousAt_jacobian.2
  have hcont_Jg := hg_copy.continuousAt_jacobian.2
  let U : Set (Fin n → 𝒩) := U₁ ∩ f ⁻¹' U₂
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hcx : ContinuousAt f x := (hdf x hx.1).continuousAt
    exact Filter.inter_mem (hU₁.mem_nhds hx.1) (hcx.preimage_mem_nhds (hU₂.mem_nhds hx.2))
  have hx₀U : x₀ ∈ U := ⟨hx₀U₁, hfx₀U₂⟩
  have hUA : U ⊆ A := Set.inter_subset_left.trans hU₁A
  have hdiffU : ∀ x ∈ U,
      HasFrechetDerivAt (g ∘ f) ((frechetDeriv g (f x)).comp (frechetDeriv f x)) x :=
    fun x hx ↦ (hdf x hx.1).hasFrechetDerivAt.comp (hdg (f x) hx.2).hasFrechetDerivAt
  let Kf : 𝒩 := ∑ i : Fin m, ∑ j : Fin n, (|jacobianMatrix f x₀ i j| + 1)
  let Kg : 𝒩 := ∑ k : Fin p, ∑ i : Fin m, (|jacobianMatrix g (f x₀) k i| + 1)
  have hKf_pos : 0 < Kf + 1 := by
    have h0 : 0 ≤ Kf := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hKg_pos : 0 < Kg + 1 := by
    have h0 : 0 ≤ Kg := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have h_local_bounds : ∃ δ₀ : 𝒩, 0 < δ₀ ∧ maxBall x₀ δ₀ ⊆ U ∧
      (∀ x ∈ maxBall x₀ δ₀, ∀ i j, |jacobianMatrix f x i j| ≤ |jacobianMatrix f x₀ i j| + 1) ∧
      (∀ x ∈ maxBall x₀ δ₀, ∀ k i,
        |jacobianMatrix g (f x) k i| ≤ |jacobianMatrix g (f x₀) k i| + 1) := by
    have h_Jf_nhds :
        {x | ∀ i j, |jacobianMatrix f x i j| ≤ |jacobianMatrix f x₀ i j| + 1} ∈ nhds x₀ := by
      have h_each : ∀ i : Fin m, ∀ j : Fin n,
          {x | |jacobianMatrix f x i j| ≤ |jacobianMatrix f x₀ i j| + 1} ∈ nhds x₀ := by
        intro i j
        have hIoo : Set.Ioo (jacobianMatrix f x₀ i j - 1) (jacobianMatrix f x₀ i j + 1) ∈
            nhds (jacobianMatrix f x₀ i j) := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
        refine Filter.mem_of_superset ((hcont_Jf i j).preimage_mem_nhds hIoo) fun x hx ↦ ?_
        have hlt : |jacobianMatrix f x i j - jacobianMatrix f x₀ i j| < 1 :=
          abs_sub_lt_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
        have h1 : |jacobianMatrix f x i j| ≤
            |jacobianMatrix f x₀ i j| + |jacobianMatrix f x i j - jacobianMatrix f x₀ i j| := by
          simpa [add_comm] using
            abs_add_le (jacobianMatrix f x₀ i j) (jacobianMatrix f x i j - jacobianMatrix f x₀ i j)
        exact h1.trans (by linarith [hlt])
      have hbi : (⋂ i ∈ (Finset.univ : Finset (Fin m)), ⋂ j ∈ (Finset.univ : Finset (Fin n)),
          {x | |jacobianMatrix f x i j| ≤ |jacobianMatrix f x₀ i j| + 1}) ∈ nhds x₀ :=
        (Filter.biInter_finset_mem Finset.univ).mpr fun i _ ↦
          (Filter.biInter_finset_mem Finset.univ).mpr fun j _ ↦ h_each i j
      refine Filter.mem_of_superset hbi fun x hx i j ↦ ?_
      exact (Set.mem_iInter₂.mp ((Set.mem_iInter₂.mp hx) i (Finset.mem_univ i))) j
        (Finset.mem_univ j)
    have h_Jg_nhds : {x | ∀ k i,
        |jacobianMatrix g (f x) k i| ≤ |jacobianMatrix g (f x₀) k i| + 1} ∈ nhds x₀ := by
      have h_each : ∀ k : Fin p, ∀ i : Fin m,
          {x | |jacobianMatrix g (f x) k i| ≤ |jacobianMatrix g (f x₀) k i| + 1} ∈ nhds x₀ := by
        intro k i
        have hIoo : Set.Ioo (jacobianMatrix g (f x₀) k i - 1)
            (jacobianMatrix g (f x₀) k i + 1) ∈ nhds (jacobianMatrix g (f x₀) k i) :=
          isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
        refine Filter.mem_of_superset
          (((hcont_Jg k i).comp hcont_f).preimage_mem_nhds hIoo) fun x hx ↦ ?_
        have hx' : jacobianMatrix g (f x) k i ∈
            Set.Ioo (jacobianMatrix g (f x₀) k i - 1) (jacobianMatrix g (f x₀) k i + 1) := hx
        have hlt : |jacobianMatrix g (f x) k i - jacobianMatrix g (f x₀) k i| < 1 :=
          abs_sub_lt_iff.mpr ⟨by linarith [hx'.2], by linarith [hx'.1]⟩
        have h1 : |jacobianMatrix g (f x) k i| ≤
            |jacobianMatrix g (f x₀) k i| +
              |jacobianMatrix g (f x) k i - jacobianMatrix g (f x₀) k i| := by
          simpa [add_comm] using abs_add_le (jacobianMatrix g (f x₀) k i)
            (jacobianMatrix g (f x) k i - jacobianMatrix g (f x₀) k i)
        exact h1.trans (by linarith [hlt])
      have hbi : (⋂ k ∈ (Finset.univ : Finset (Fin p)), ⋂ i ∈ (Finset.univ : Finset (Fin m)),
          {x | |jacobianMatrix g (f x) k i| ≤ |jacobianMatrix g (f x₀) k i| + 1}) ∈ nhds x₀ :=
        (Filter.biInter_finset_mem Finset.univ).mpr fun k _ ↦
          (Filter.biInter_finset_mem Finset.univ).mpr fun i _ ↦ h_each k i
      refine Filter.mem_of_superset hbi fun x hx k i ↦ ?_
      exact (Set.mem_iInter₂.mp ((Set.mem_iInter₂.mp hx) k (Finset.mem_univ k))) i
        (Finset.mem_univ i)
    have hall := Filter.inter_mem (hU_open.mem_nhds hx₀U)
      (Filter.inter_mem h_Jf_nhds h_Jg_nhds)
    rcases mem_nhds_pi_iff_exists_maxBall.mp hall with ⟨δ₀, hδ₀, hball₀⟩
    exact ⟨δ₀, hδ₀, fun x hx ↦ (hball₀ hx).1, fun x hx ↦ (hball₀ hx).2.1,
      fun x hx ↦ (hball₀ hx).2.2⟩
  rcases h_local_bounds with ⟨δ₀, hδ₀, hU₀, hJf_bound, hJg_bound⟩
  refine ⟨hA, hx₀A, U, hU_open, hx₀U, hUA, fun x hx ↦ (hdiffU x hx).isFrechetDiffAt,
    fun ε hε ↦ ?_⟩
  rcases hbg (ε / (2 * (Kf + 1))) (div_pos hε (by positivity)) with ⟨δg, hδg, hball_g, hbound_g⟩
  rcases hbf 1 zero_lt_one with ⟨δf₁, hδf₁, hball_f₁, hbound_f₁⟩
  rcases hbf (ε / (2 * (Kg + 1))) (div_pos hε (by positivity)) with ⟨δf₂, hδf₂, hball_f₂, hbound_f₂⟩
  have h_pre : {x | f x ∈ maxBall (f x₀) δg} ∈ nhds x₀ :=
    hcont_f.preimage_mem_nhds ((isOpen_maxBall (f x₀) δg).mem_nhds (self_mem_maxBall (f x₀) hδg))
  rcases mem_nhds_pi_iff_exists_maxBall.mp h_pre with ⟨δc, hδc, hball_c⟩
  let δ : 𝒩 := min (min δ₀ δf₁) (min δf₂ δc)
  have hδ : 0 < δ := lt_min (lt_min hδ₀ hδf₁) (lt_min hδf₂ hδc)
  refine ⟨δ, hδ, fun y hy ↦ hU₀ (hy.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
    fun x hx y hy ↦ ?_⟩
  have hx₀ : x ∈ maxBall x₀ δ₀ := hx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hy₀ : y ∈ maxBall x₀ δ₀ := hy.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hxf₁ : x ∈ maxBall x₀ δf₁ := hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hyf₁ : y ∈ maxBall x₀ δf₁ := hy.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hxf₂ : x ∈ maxBall x₀ δf₂ := hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hyf₂ : y ∈ maxBall x₀ δf₂ := hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hxc : x ∈ maxBall x₀ δc := hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hyc : y ∈ maxBall x₀ δc := hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hxU : x ∈ U := hU₀ hx₀
  rw [(hdiffU x hxU).frechetDeriv_eq]
  have hfx_ball : f x ∈ maxBall (f x₀) δg := hball_c hxc
  have hfy_ball : f y ∈ maxBall (f x₀) δg := hball_c hyc
  have hfx_lip : maxNorm (f y - f x) ≤ (Kf + 1) * maxNorm (y - x) := by
    have hsplit : f y - f x = (f y - f x - frechetDeriv f x (y - x)) +
        frechetDeriv f x (y - x) := by abel
    have h1 : maxNorm (f y - f x) ≤
        maxNorm (f y - f x - frechetDeriv f x (y - x)) + maxNorm (frechetDeriv f x (y - x)) := by
      conv_lhs => rw [hsplit]
      exact maxNorm_add_le _ _
    have hL : maxNorm (frechetDeriv f x (y - x)) ≤ Kf * maxNorm (y - x) := by
      rw [(hdf x hxU.1).frechetDeriv_apply_eq_mulVec]
      refine (maxNorm_mulVec_le (jacobianMatrix f x) (y - x)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (maxNorm_nonneg _)
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hJf_bound x hx₀ i j
    calc
      maxNorm (f y - f x) ≤ maxNorm (f y - f x - frechetDeriv f x (y - x)) +
          maxNorm (frechetDeriv f x (y - x)) := h1
      _ ≤ 1 * maxNorm (y - x) + Kf * maxNorm (y - x) :=
        add_le_add (hbound_f₁ x hxf₁ y hyf₁) hL
      _ = (Kf + 1) * maxNorm (y - x) := by ring
  have hdecomp : (g ∘ f) y - (g ∘ f) x -
      ((frechetDeriv g (f x)).comp (frechetDeriv f x)) (y - x) =
      (g (f y) - g (f x) - frechetDeriv g (f x) (f y - f x)) +
        frechetDeriv g (f x) (f y - f x - frechetDeriv f x (y - x)) := by
    simp only [Function.comp_apply, LinearMap.comp_apply, map_sub]
    abel
  have hp1 : maxNorm (g (f y) - g (f x) - frechetDeriv g (f x) (f y - f x)) ≤
      ε / 2 * maxNorm (y - x) := by
    calc
      maxNorm (g (f y) - g (f x) - frechetDeriv g (f x) (f y - f x))
        ≤ ε / (2 * (Kf + 1)) * maxNorm (f y - f x) := hbound_g (f x) hfx_ball (f y) hfy_ball
      _ ≤ ε / (2 * (Kf + 1)) * ((Kf + 1) * maxNorm (y - x)) :=
        mul_le_mul_of_nonneg_left hfx_lip (div_nonneg hε.le (by positivity))
      _ = ε / 2 * maxNorm (y - x) := by field_simp [hKf_pos.ne']
  have hp2 : maxNorm (frechetDeriv g (f x) (f y - f x - frechetDeriv f x (y - x))) ≤
      ε / 2 * maxNorm (y - x) := by
    have hL : ∀ v : Fin m → 𝒩, maxNorm (frechetDeriv g (f x) v) ≤ (Kg + 1) * maxNorm v := by
      intro v
      rw [(hdg (f x) hxU.2).frechetDeriv_apply_eq_mulVec]
      refine (maxNorm_mulVec_le (jacobianMatrix g (f x)) v).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (maxNorm_nonneg _)
      calc
        ∑ k : Fin p, ∑ i : Fin m, |jacobianMatrix g (f x) k i|
          ≤ Kg := Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ hJg_bound x hx₀ k i
        _ ≤ Kg + 1 := le_add_of_nonneg_right zero_le_one
    calc
      maxNorm (frechetDeriv g (f x) (f y - f x - frechetDeriv f x (y - x)))
        ≤ (Kg + 1) * maxNorm (f y - f x - frechetDeriv f x (y - x)) := hL _
      _ ≤ (Kg + 1) * (ε / (2 * (Kg + 1)) * maxNorm (y - x)) :=
        mul_le_mul_of_nonneg_left (hbound_f₂ x hxf₂ y hyf₂) hKg_pos.le
      _ = ε / 2 * maxNorm (y - x) := by field_simp [hKg_pos.ne']
  rw [hdecomp]
  calc
    maxNorm ((g (f y) - g (f x) - frechetDeriv g (f x) (f y - f x)) +
        frechetDeriv g (f x) (f y - f x - frechetDeriv f x (y - x)))
      ≤ maxNorm (g (f y) - g (f x) - frechetDeriv g (f x) (f y - f x)) +
          maxNorm (frechetDeriv g (f x) (f y - f x - frechetDeriv f x (y - x))) :=
        maxNorm_add_le _ _
    _ ≤ ε / 2 * maxNorm (y - x) + ε / 2 * maxNorm (y - x) := add_le_add hp1 hp2
    _ = ε * maxNorm (y - x) := by ring

/-- Global closure of `IsWLUDMapOn` under composition. -/
theorem IsWLUDMapOn.comp {n m p : ℕ} {f : (Fin n → 𝒩) → (Fin m → 𝒩)}
    {g : (Fin m → 𝒩) → (Fin p → 𝒩)} {A : Set (Fin n → 𝒩)} {C : Set (Fin m → 𝒩)}
    (hf : IsWLUDMapOn f A) (hg : IsWLUDMapOn g C) (hAC : Set.MapsTo f A C) :
    IsWLUDMapOn (g ∘ f) A :=
  ⟨hf.1, fun x hx ↦ (hf.2 x hx).comp (hg.2 (f x) (hAC hx))⟩

end WLUDClosure


end Nonarchimedean

end Papers.arxiv_2108_12933
