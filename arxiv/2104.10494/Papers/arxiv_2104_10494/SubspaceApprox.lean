module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoël Perreau, "On the embeddability of
   countably branching bundle graphs into dual spaces", arXiv:2104.10494,
   https://arxiv.org/abs/2104.10494. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.AsymptoticConvexity
public import PaperLib.Analysis.BanachLocalTheory.BundleGraphEmbedding

import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Finite-Codimension Subspace Approximation and Perturbation Lemmas (`arXiv:2104.10494v1`)

Shared functional-analytic tools used across Sections 1–5 of Yoël Perreau, *On the embeddability of
countably branching bundle graphs into dual spaces* (`arXiv:2104.10494v1`):

1. Weak$^*$ and weak neighborhood approximation for finite-codimension closed subspaces
   (`exists_weakStar_approx_of_mem_weakStarCofSubspaces`,
   `exists_weak_approx_of_mem_cofSubspaces`, `exists_weakStarKerInterSubspace_subset_nhds_zero`).
2. Eventual sphere approximation for weak$^*$-null and weakly null normalized sequences
   (`weakStarNull_eventually_close_subspace`, `weakStarNull_eventually_close_sphere`,
   `weakNull_eventually_close_subspace`, `weakNull_eventually_close_sphere`).
3. Uniform `ℓ₁` coordinate bounds for linearly independent finite tuples and small-perturbation
   stability of `AreEquivTuples` (`exists_l1_bound_of_linearIndependent`,
   `exists_perturb_delta_areEquivTuples`).

## Source correspondence

* `cbbg_in_dual_spaces.tex`:
  - Section 1.3 (`L212–215`): distance from weak$^*$-null sequences to finite-codimension
    weak$^*$-closed subspaces and perturbation of equivalence constants.
  - Section 3.1 (`L475, 530–540`): duality between weak$^*$ neighborhoods of `0` and
    weak$^*$-closed finite-codimension subspaces.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2104_10494

open NormedSpace

/-- Every `Z ∈ weakStarCofSubspaces ℝ X` admits finitely many vectors `x_1, …, x_d ∈ X` and
`η > 0` such that `∀ i, |w^*(x_i)| < η` forces `∃ z ∈ Z, ‖w^* - z‖ < μ`. -/
theorem exists_weakStar_approx_of_mem_weakStarCofSubspaces
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Z : Submodule ℝ (StrongDual ℝ X)} (hZ : Z ∈ AsymptoticConvexity.weakStarCofSubspaces ℝ X)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ (d : ℕ) (x : Fin d → X) (η : ℝ), 0 < η ∧
      ∀ wStar : StrongDual ℝ X, (∀ i : Fin d, |wStar (x i)| < η) →
        ∃ z ∈ Z, ‖wStar - z‖ < μ := by
  rw [AsymptoticConvexity.mem_weakStarCofSubspaces_iff] at hZ
  let e : StrongDual ℝ X ≃ₗ[ℝ] WeakDual ℝ X := StrongDual.toWeakDual (𝕜 := ℝ) (E := X)
  let W : Submodule ℝ (WeakDual ℝ X) := Z.map e.toLinearMap
  have hW_eq : (W : Set (WeakDual ℝ X)) = e '' (Z : Set (StrongDual ℝ X)) := by ext w; simp [W]
  have hW_closed : IsClosed (W : Set (WeakDual ℝ X)) := hW_eq ▸ hZ.1
  have : FiniteDimensional ℝ (StrongDual ℝ X ⧸ Z) := hZ.2
  let qLift : (StrongDual ℝ X ⧸ Z) →ₗ[ℝ] (WeakDual ℝ X ⧸ W) :=
    Z.liftQ (W.mkQ.comp e.toLinearMap) fun z hz ↦
      LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero W).mpr (Submodule.mem_map_of_mem hz))
  have hq_surj : Function.Surjective qLift := fun q ↦ by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective W q
    exact ⟨Submodule.Quotient.mk (e.symm w), by simp [qLift]⟩
  have : FiniteDimensional ℝ (WeakDual ℝ X ⧸ W) := Module.Finite.of_surjective qLift hq_surj
  let d : ℕ := Module.finrank ℝ (WeakDual ℝ X ⧸ W)
  let b : Module.Basis (Fin d) ℝ (WeakDual ℝ X ⧸ W) := Module.finBasis ℝ (WeakDual ℝ X ⧸ W)
  let φ : Fin d → (WeakDual ℝ X →ₗ[ℝ] ℝ) := fun i ↦ (b.coord i).comp W.mkQ
  have hφ_cont (i : Fin d) : Continuous (φ i) := by
    refine (φ i).continuous_of_isClosed_ker ?_
    refine Submodule.isClosed_mono_of_finiteDimensional_quotient hW_closed fun w hw ↦ ?_
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero]
  let φCLM : Fin d → StrongDual ℝ (WeakDual ℝ X) := fun i ↦ ⟨φ i, hφ_cont i⟩
  have hx_ex (i : Fin d) : ∃ x : X, WeakBilin.eval (topDualPairing ℝ X) x = φCLM i :=
    LinearMap.dualEmbedding_surjective (topDualPairing ℝ X) (φCLM i)
  let x : Fin d → X := fun i ↦ (hx_ex i).choose
  have hx_eval (i : Fin d) (w : WeakDual ℝ X) : w (x i) = b.coord i (W.mkQ w) :=
    congrArg (fun f : StrongDual ℝ (WeakDual ℝ X) ↦ f w) (hx_ex i).choose_spec
  have hv_ex (i : Fin d) : ∃ v : StrongDual ℝ X, W.mkQ (e v) = b i := by
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective W (b i)
    exact ⟨e.symm w, by simpa using hw⟩
  let v : Fin d → StrongDual ℝ X := fun i ↦ (hv_ex i).choose
  have hv_spec (i : Fin d) : W.mkQ (e (v i)) = b i := (hv_ex i).choose_spec
  let S : ℝ := ∑ i : Fin d, ‖v i‖
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let M : ℝ := 1 + S
  have hM_pos : 0 < M := by linarith
  let η : ℝ := μ / M
  have hη_pos : 0 < η := div_pos hμ hM_pos
  refine ⟨d, x, η, hη_pos, fun wStar hw ↦ ?_⟩
  let p : StrongDual ℝ X := ∑ i : Fin d, wStar (x i) • v i
  refine ⟨wStar - p, ?_, ?_⟩
  · have he_mem : e (wStar - p) ∈ W := by
      rw [← Submodule.ker_mkQ W, LinearMap.mem_ker, map_sub, map_sub]
      dsimp only [p]
      rw [map_sum, map_sum]
      have hsum : ∑ i : Fin d, W.mkQ (e (wStar (x i) • v i)) = W.mkQ (e wStar) := by
        calc ∑ i : Fin d, W.mkQ (e (wStar (x i) • v i))
            = ∑ i : Fin d, b.repr (W.mkQ (e wStar)) i • b i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul, map_smul, hv_spec i, ← b.coord_apply]
              have hwx : wStar (x i) = (e wStar) (x i) := rfl
              rw [hwx, hx_eval i (e wStar)]
          _ = W.mkQ (e wStar) := b.sum_repr _
      rw [hsum, sub_self]
    obtain ⟨z, hz, hez⟩ := Submodule.mem_map.mp he_mem
    exact e.injective hez ▸ hz
  · rw [sub_sub_cancel]
    calc ‖p‖ = ‖∑ i : Fin d, wStar (x i) • v i‖ := rfl
      _ ≤ ∑ i : Fin d, ‖wStar (x i) • v i‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, |wStar (x i)| * ‖v i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin d, η * ‖v i‖ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (le_of_lt (hw i)) (norm_nonneg _)
      _ = η * S := (Finset.mul_sum _ _ _).symm
      _ < η * M := mul_lt_mul_of_pos_left (by dsimp [M]; linarith) hη_pos
      _ = μ := div_mul_cancel₀ μ hM_pos.ne'

/-- Every `Y ∈ cofSubspaces ℝ X` admits finitely many continuous functionals `f_1, …, f_d` and
`η > 0` such that `∀ i, |f_i(w)| < η` forces `∃ y ∈ Y, ‖w - y‖ < μ`. -/
theorem exists_weak_approx_of_mem_cofSubspaces
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Submodule ℝ X} (hY : Y ∈ AsymptoticConvexity.cofSubspaces ℝ X)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ (d : ℕ) (f : Fin d → StrongDual ℝ X) (η : ℝ), 0 < η ∧
      ∀ w : X, (∀ i : Fin d, |f i w| < η) → ∃ y ∈ Y, ‖w - y‖ < μ := by
  rw [AsymptoticConvexity.mem_cofSubspaces_iff] at hY
  have : FiniteDimensional ℝ (X ⧸ Y) := hY.2
  let d : ℕ := Module.finrank ℝ (X ⧸ Y)
  let b : Module.Basis (Fin d) ℝ (X ⧸ Y) := Module.finBasis ℝ (X ⧸ Y)
  let φ : Fin d → (X →ₗ[ℝ] ℝ) := fun i ↦ (b.coord i).comp Y.mkQ
  have hφ_cont (i : Fin d) : Continuous (φ i) := by
    refine (φ i).continuous_of_isClosed_ker ?_
    refine Submodule.isClosed_mono_of_finiteDimensional_quotient hY.1 fun w hw ↦ ?_
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero Y).mpr hw, map_zero]
  let f : Fin d → StrongDual ℝ X := fun i ↦ ⟨φ i, hφ_cont i⟩
  have hv_ex (i : Fin d) : ∃ v : X, Y.mkQ v = b i := Submodule.Quotient.mk_surjective Y (b i)
  let v : Fin d → X := fun i ↦ (hv_ex i).choose
  have hv_spec (i : Fin d) : Y.mkQ (v i) = b i := (hv_ex i).choose_spec
  let S : ℝ := ∑ i : Fin d, ‖v i‖
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let M : ℝ := 1 + S
  have hM_pos : 0 < M := by linarith
  let η : ℝ := μ / M
  have hη_pos : 0 < η := div_pos hμ hM_pos
  refine ⟨d, f, η, hη_pos, fun w hw ↦ ?_⟩
  let p : X := ∑ i : Fin d, f i w • v i
  refine ⟨w - p, ?_, ?_⟩
  · rw [← Submodule.ker_mkQ Y, LinearMap.mem_ker, map_sub]
    dsimp only [p]
    rw [map_sum]
    have hsum : ∑ i : Fin d, Y.mkQ (f i w • v i) = Y.mkQ w := by
      calc ∑ i : Fin d, Y.mkQ (f i w • v i)
          = ∑ i : Fin d, b.repr (Y.mkQ w) i • b i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, hv_spec i, ← b.coord_apply]
            rfl
        _ = Y.mkQ w := b.sum_repr _
    rw [hsum, sub_self]
  · rw [sub_sub_cancel]
    calc ‖p‖ = ‖∑ i : Fin d, f i w • v i‖ := rfl
      _ ≤ ∑ i : Fin d, ‖f i w • v i‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, |f i w| * ‖v i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin d, η * ‖v i‖ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (le_of_lt (hw i)) (norm_nonneg _)
      _ = η * S := (Finset.mul_sum _ _ _).symm
      _ < η * M := mul_lt_mul_of_pos_left (by dsimp [M]; linarith) hη_pos
      _ = μ := div_mul_cancel₀ μ hM_pos.ne'

/-- Every weak$^*$ neighborhood of `0` contains a finite intersection of evaluation kernels. -/
theorem exists_weakStarKerInterSubspace_subset_nhds_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set (WeakDual ℝ X)} (hU : U ∈ 𝓝 (0 : WeakDual ℝ X)) :
    ∃ (m : ℕ) (x : Fin m → X),
      ∀ z ∈ AsymptoticConvexity.weakStarKerInterSubspace ℝ X x,
        StrongDual.toWeakDual (𝕜 := ℝ) (E := X) z ∈ U := by
  obtain ⟨W, hW, hWU⟩ := (mem_nhds_induced (fun (w : WeakDual ℝ X) (y : X) ↦ w y) 0 U).mp hU
  have hzero_fn : (fun y : X ↦ (0 : WeakDual ℝ X) y) = (0 : X → ℝ) := by
    ext y
    rw [← map_zero StrongDual.toWeakDual, StrongDual.toWeakDual_apply, zero_apply]
    rfl
  have hW0 : W ∈ 𝓝 (0 : X → ℝ) := hzero_fn ▸ hW
  obtain ⟨s, t, ht, hst⟩ := Filter.mem_pi'.mp (by rwa [nhds_pi] at hW0)
  let eFin : Fin s.card ≃ s := s.equivFin.symm
  let x : Fin s.card → X := fun i ↦ (eFin i).1
  refine ⟨s.card, x, fun z hz ↦ hWU (hst fun y hy ↦ ?_)⟩
  rw [AsymptoticConvexity.mem_weakStarKerInterSubspace_iff] at hz
  let i : Fin s.card := eFin.symm ⟨y, hy⟩
  have hxy : x i = y := congrArg Subtype.val (eFin.apply_symm_apply ⟨y, hy⟩)
  change z y ∈ t y
  have hzy : z y = 0 := hxy ▸ hz i
  rw [hzy]
  exact mem_of_mem_nhds (ht y)

/-- If `(z^*_k)` is weak$^*$-null in `StrongDual ℝ X` and `Z ∈ weakStarCofSubspaces ℝ X`, then
eventually `z^*_k` lies within norm distance `< ε` of `Z`. -/
theorem weakStarNull_eventually_close_subspace
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {zStar : ℕ → StrongDual ℝ X}
    (hz : ∀ y : X, Tendsto (fun k ↦ zStar k y) atTop (𝓝 0))
    {Z : Submodule ℝ (StrongDual ℝ X)} (hZ : Z ∈ AsymptoticConvexity.weakStarCofSubspaces ℝ X)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ z ∈ Z, ‖zStar k - z‖ < ε := by
  obtain ⟨d, x, η, hη, happrox⟩ := exists_weakStar_approx_of_mem_weakStarCofSubspaces hZ hε
  have hev : ∀ i : Fin d, ∀ᶠ k in atTop, |zStar k (x i)| < η := fun i ↦ by
    have h := (Metric.tendsto_atTop.mp (hz (x i))) η hη
    exact Filter.eventually_atTop.mpr ⟨h.choose, fun k hk ↦ by
      simpa [Real.dist_eq] using h.choose_spec k hk⟩
  have hall : ∀ᶠ k in atTop, ∀ i : Fin d, |zStar k (x i)| < η := Filter.eventually_all.mpr hev
  exact hall.mono fun k hk ↦ happrox (zStar k) hk

/-- Normalized version: if `(z^*_k)` is weak$^*$-null and normalized in `StrongDual ℝ X`, then
for any `Z ∈ weakStarCofSubspaces ℝ X` and `ε > 0`, eventually `z^*_k` is within `< ε` of `S_Z`. -/
theorem weakStarNull_eventually_close_sphere
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {zStar : ℕ → StrongDual ℝ X}
    (hz : ∀ y : X, Tendsto (fun k ↦ zStar k y) atTop (𝓝 0))
    (hnorm : ∀ k, ‖zStar k‖ = 1)
    {Z : Submodule ℝ (StrongDual ℝ X)} (hZ : Z ∈ AsymptoticConvexity.weakStarCofSubspaces ℝ X)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ z : Z, ‖(z : StrongDual ℝ X)‖ = 1 ∧ ‖zStar k - (z : StrongDual ℝ X)‖ < ε := by
  have hμ : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  refine (weakStarNull_eventually_close_subspace hz hZ hμ).mono fun k ⟨z, hzZ, hdist⟩ ↦ ?_
  have hdist1 : ‖zStar k - z‖ < ε / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist2 : ‖zStar k - z‖ < 1 / 2 := lt_of_lt_of_le hdist (min_le_right _ _)
  have hzn_pos : 0 < ‖z‖ := by
    have htri : ‖zStar k‖ - ‖z‖ ≤ ‖zStar k - z‖ := norm_sub_norm_le _ _
    rw [hnorm k] at htri
    linarith
  let u : Z := ⟨‖z‖⁻¹ • z, Z.smul_mem _ hzZ⟩
  have hu_norm : ‖(u : StrongDual ℝ X)‖ = 1 := by
    change ‖‖z‖⁻¹ • z‖ = 1
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hzn_pos, inv_mul_cancel₀ hzn_pos.ne']
  refine ⟨u, hu_norm, ?_⟩
  have hzu : ‖z - (u : StrongDual ℝ X)‖ = |‖z‖ - 1| := by
    have hrew : z - (u : StrongDual ℝ X) = (1 - ‖z‖⁻¹) • z := by
      change z - ‖z‖⁻¹ • z = (1 - ‖z‖⁻¹) • z
      rw [sub_smul, one_smul]
    rw [hrew, norm_smul, Real.norm_eq_abs, ← abs_of_pos hzn_pos, ← abs_mul]
    congr 1
    rw [abs_of_pos hzn_pos]
    field_simp [hzn_pos.ne']
  have habs : |‖z‖ - 1| ≤ ‖zStar k - z‖ := by
    rw [← hnorm k, abs_sub_comm]
    simpa [abs_sub_comm] using abs_norm_sub_norm_le (zStar k) z
  calc ‖zStar k - (u : StrongDual ℝ X)‖
      = ‖(zStar k - z) + (z - (u : StrongDual ℝ X))‖ := by abel_nf
    _ ≤ ‖zStar k - z‖ + ‖z - (u : StrongDual ℝ X)‖ := norm_add_le _ _
    _ = ‖zStar k - z‖ + |‖z‖ - 1| := by rw [hzu]
    _ ≤ ‖zStar k - z‖ + ‖zStar k - z‖ := by linarith
    _ < ε := by linarith

/-- Weak counterpart: if `(z_k)` is weakly null in `X` and `Y ∈ cofSubspaces ℝ X`, then
eventually `z_k` lies within norm distance `< ε` of `Y`. -/
theorem weakNull_eventually_close_subspace
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {z : ℕ → X}
    (hz : ∀ f : StrongDual ℝ X, Tendsto (fun k ↦ f (z k)) atTop (𝓝 0))
    {Y : Submodule ℝ X} (hY : Y ∈ AsymptoticConvexity.cofSubspaces ℝ X)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ y ∈ Y, ‖z k - y‖ < ε := by
  obtain ⟨d, f, η, hη, happrox⟩ := exists_weak_approx_of_mem_cofSubspaces hY hε
  have hev : ∀ i : Fin d, ∀ᶠ k in atTop, |f i (z k)| < η := fun i ↦ by
    have h := (Metric.tendsto_atTop.mp (hz (f i))) η hη
    exact Filter.eventually_atTop.mpr ⟨h.choose, fun k hk ↦ by
      simpa [Real.dist_eq] using h.choose_spec k hk⟩
  have hall : ∀ᶠ k in atTop, ∀ i : Fin d, |f i (z k)| < η := Filter.eventually_all.mpr hev
  exact hall.mono fun k hk ↦ happrox (z k) hk

/-- Normalized weak counterpart: if `(z_k)` is weakly null and normalized in `X`, then for any
`Y ∈ cofSubspaces ℝ X` and `ε > 0`, eventually `z_k` is within `< ε` of `S_Y`. -/
theorem weakNull_eventually_close_sphere
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {z : ℕ → X}
    (hz : ∀ f : StrongDual ℝ X, Tendsto (fun k ↦ f (z k)) atTop (𝓝 0))
    (hnorm : ∀ k, ‖z k‖ = 1)
    {Y : Submodule ℝ X} (hY : Y ∈ AsymptoticConvexity.cofSubspaces ℝ X)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ y : Y, ‖(y : X)‖ = 1 ∧ ‖z k - (y : X)‖ < ε := by
  have hμ : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  refine (weakNull_eventually_close_subspace hz hY hμ).mono fun k ⟨y, hyY, hdist⟩ ↦ ?_
  have hdist1 : ‖z k - y‖ < ε / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist2 : ‖z k - y‖ < 1 / 2 := lt_of_lt_of_le hdist (min_le_right _ _)
  have hyn_pos : 0 < ‖y‖ := by
    have htri : ‖z k‖ - ‖y‖ ≤ ‖z k - y‖ := norm_sub_norm_le _ _
    rw [hnorm k] at htri
    linarith
  let u : Y := ⟨‖y‖⁻¹ • y, Y.smul_mem _ hyY⟩
  have hu_norm : ‖(u : X)‖ = 1 := by
    change ‖‖y‖⁻¹ • y‖ = 1
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hyn_pos, inv_mul_cancel₀ hyn_pos.ne']
  refine ⟨u, hu_norm, ?_⟩
  have hyu : ‖y - (u : X)‖ = |‖y‖ - 1| := by
    have hrew : y - (u : X) = (1 - ‖y‖⁻¹) • y := by
      change y - ‖y‖⁻¹ • y = (1 - ‖y‖⁻¹) • y
      rw [sub_smul, one_smul]
    rw [hrew, norm_smul, Real.norm_eq_abs, ← abs_of_pos hyn_pos, ← abs_mul]
    congr 1
    rw [abs_of_pos hyn_pos]
    field_simp [hyn_pos.ne']
  have habs : |‖y‖ - 1| ≤ ‖z k - y‖ := by
    rw [← hnorm k, abs_sub_comm]
    simpa [abs_sub_comm] using abs_norm_sub_norm_le (z k) y
  calc ‖z k - (u : X)‖
      = ‖(z k - y) + (y - (u : X))‖ := by abel_nf
    _ ≤ ‖z k - y‖ + ‖y - (u : X)‖ := norm_add_le _ _
    _ = ‖z k - y‖ + |‖y‖ - 1| := by rw [hyu]
    _ ≤ ‖z k - y‖ + ‖z k - y‖ := by linarith
    _ < ε := by linarith

/-- Uniform `ℓ₁` coordinate bound for a linearly independent finite tuple `e : Fin n → F`. -/
theorem exists_l1_bound_of_linearIndependent {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {e : Fin n → F} (he : LinearIndependent ℝ e) :
    ∃ M : ℝ, 0 < M ∧ ∀ a : Fin n → ℝ, ∑ i : Fin n, |a i| ≤ M * ‖∑ i : Fin n, a i • e i‖ := by
  let L : WithLp 1 (Fin n → ℝ) →ₗ[ℝ] F :=
    { toFun := fun a ↦ ∑ i : Fin n, a.ofLp i • e i
      map_add' := fun a b ↦ by
        simp only [WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a ↦ by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
          RingHom.id_apply] }
  have hL_inj : Function.Injective L := by
    intro a b hab
    have hsub : ∑ i : Fin n, (a.ofLp i - b.ofLp i) • e i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hab
    have hzero := Fintype.linearIndependent_iff.mp he (fun i ↦ a.ofLp i - b.ofLp i) hsub
    ext i
    exact sub_eq_zero.mp (hzero i)
  let eEquiv : WithLp 1 (Fin n → ℝ) ≃L[ℝ] LinearMap.range L :=
    (LinearEquiv.ofInjective L hL_inj).toContinuousLinearEquiv
  let T : LinearMap.range L →L[ℝ] WithLp 1 (Fin n → ℝ) := eEquiv.symm.toContinuousLinearMap
  refine ⟨‖T‖ + 1, by positivity, fun a ↦ ?_⟩
  let u : WithLp 1 (Fin n → ℝ) := WithLp.toLp 1 a
  have hnorm_u : ‖u‖ = ∑ i : Fin n, |a i| := by
    rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp [u]
  have hle : ‖u‖ ≤ ‖T‖ * ‖eEquiv u‖ := by
    have := T.le_opNorm (eEquiv u)
    simpa [T] using this
  have hne : ‖eEquiv u‖ = ‖∑ i : Fin n, a i • e i‖ := rfl
  rw [← hnorm_u]
  calc ‖u‖ ≤ ‖T‖ * ‖∑ i : Fin n, a i • e i‖ := hne ▸ hle
    _ ≤ (‖T‖ + 1) * ‖∑ i : Fin n, a i • e i‖ := by
        nlinarith [norm_nonneg (∑ i : Fin n, a i • e i)]

/-- Small norm perturbation of a normalized tuple preserves `AreEquivTuples` up to an
arbitrarily small multiplicative factor `1 + ε` when `e` is linearly independent and normalized. -/
theorem exists_perturb_delta_areEquivTuples {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {e : Fin n → F} (he : LinearIndependent ℝ e)
    (he_norm : ∀ i, ‖e i‖ = 1) {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
        (v w : Fin n → E), (∀ i, ‖v i‖ = 1) →
        AreEquivTuples (C * (1 + δ)) v e → (∀ i, ‖v i - w i‖ ≤ δ) →
        AreEquivTuples (C * (1 + ε)) w e := by
  obtain ⟨M, hM, hMl1⟩ := exists_l1_bound_of_linearIndependent he
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, one_pos, fun v w _ _ _ ↦
      areEquivTuples_iff.mpr ⟨1, C * (1 + ε), one_pos, by nlinarith, by linarith, fun a ↦ by simp⟩⟩
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    set K : ℝ := 12 * C * (1 + ε) * M + 12 * C + 12
    have hK_pos : 0 < K := by positivity
    set δ : ℝ := min (ε / K) (1 / K)
    have hδ_pos : 0 < δ := lt_min (div_pos hε hK_pos) (div_pos one_pos hK_pos)
    refine ⟨δ, hδ_pos, fun v w hv_norm hve hvw ↦ ?_⟩
    obtain ⟨A, B, hA, hB, hAB, hbounds⟩ := areEquivTuples_iff.mp hve
    have hB_ge : 1 ≤ B := by
      let i₀ : Fin n := ⟨0, hn_pos⟩
      let a₀ : Fin n → ℝ := Pi.single i₀ 1
      have hb := (hbounds a₀).2
      have hsum_v : ∑ i : Fin n, a₀ i • v i = v i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp [a₀]
        · intro b _ hb'; simp [a₀, Pi.single_eq_of_ne hb']
        · intro h; exact absurd (Finset.mem_univ i₀) h
      have hsum_e : ∑ i : Fin n, a₀ i • e i = e i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp [a₀]
        · intro b _ hb'; simp [a₀, Pi.single_eq_of_ne hb']
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hsum_v, hsum_e, hv_norm i₀, he_norm i₀, mul_one] at hb
      exact hb
    have hA_ge : 1 ≤ A := by
      let i₀ : Fin n := ⟨0, hn_pos⟩
      let a₀ : Fin n → ℝ := Pi.single i₀ 1
      have hb := (hbounds a₀).1
      have hsum_v : ∑ i : Fin n, a₀ i • v i = v i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp [a₀]
        · intro b _ hb'; simp [a₀, Pi.single_eq_of_ne hb']
        · intro h; exact absurd (Finset.mem_univ i₀) h
      have hsum_e : ∑ i : Fin n, a₀ i • e i = e i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp [a₀]
        · intro b _ hb'; simp [a₀, Pi.single_eq_of_ne hb']
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hsum_v, hsum_e, hv_norm i₀, he_norm i₀, mul_one] at hb
      exact (inv_le_one_iff₀.mp hb).resolve_left (not_le_of_gt hA)
    have hδK_le_one : δ * K ≤ 1 := (le_div_iff₀ hK_pos).mp (min_le_right _ _)
    have hδK_le_eps : δ * K ≤ ε := (le_div_iff₀ hK_pos).mp (min_le_left _ _)
    have hK_ge : 12 < K := by
      have h1 : 0 < 12 * C * (1 + ε) * M := by positivity
      dsimp [K]; linarith
    have hδ_lt_one : δ < 1 := by nlinarith
    have hA_le : A ≤ 2 * C := by nlinarith
    have hCM_pos : 0 < C * (1 + ε) * M := by positivity
    have hAMδ_half : A * M * δ ≤ 1 / 2 := by
      have h1 : 12 * C * M * δ ≤ 1 := by
        have : 12 * C * M ≤ K := by dsimp [K]; nlinarith
        nlinarith
      nlinarith
    have hAinv_pos : 0 < A⁻¹ - M * δ := by
      have h1 : A * (A⁻¹ - M * δ) = 1 - A * M * δ := by field_simp [hA.ne']
      have h2 : 0 < A * (A⁻¹ - M * δ) := by linarith
      exact pos_of_mul_pos_right h2 hA.le
    set A' : ℝ := (A⁻¹ - M * δ)⁻¹
    set B' : ℝ := B + M * δ
    have hA' : 0 < A' := inv_pos.mpr hAinv_pos
    have hB' : 0 < B' := by positivity
    have hA'B' : A' * B' ≤ C * (1 + ε) := by
      have h1 : A' * B' = (B + M * δ) / (A⁻¹ - M * δ) := by
        dsimp only [A', B']; rw [inv_mul_eq_div]
      rw [h1, div_le_iff₀ hAinv_pos]
      have hLHS : A * (B + M * δ) = A * B + A * M * δ := by ring
      have hRHS : A * (C * (1 + ε) * (A⁻¹ - M * δ)) =
          C * (1 + ε) * (1 - A * M * δ) := by
        field_simp [hA.ne']
      have hbound : A * (B + M * δ) ≤ A * (C * (1 + ε) * (A⁻¹ - M * δ)) := by
        rw [hLHS, hRHS]
        have h1' : C * δ ≤ C * ε / 12 := by
          have : 12 * δ ≤ ε := by nlinarith
          nlinarith
        have h2' : A * M * δ ≤ C * ε / 6 := by
          have h12M : 12 * M ≤ 12 * C * (1 + ε) * M := by
            have hC1 : 1 ≤ C * (1 + ε) := by nlinarith
            nlinarith
          have hKM : 12 * M ≤ K := by dsimp [K]; linarith
          have : 12 * M * δ ≤ ε := by nlinarith
          nlinarith
        have h3' : C * (1 + ε) * (A * M * δ) ≤ C * ε / 6 := by
          have h12 : 12 * C * (1 + ε) * M ≤ K := by dsimp [K]; linarith
          have h4' : 12 * C * (1 + ε) * M * δ ≤ ε := by nlinarith
          have h5' : A * (C * (1 + ε) * M * δ) ≤ 2 * C * (C * (1 + ε) * M * δ) :=
            mul_le_mul_of_nonneg_right hA_le (by positivity)
          have h6' : 2 * C * (C * (1 + ε) * M * δ) ≤ C * ε / 6 := by nlinarith
          linarith
        nlinarith
      exact le_of_mul_le_mul_left hbound hA
    refine areEquivTuples_iff.mpr ⟨A', B', hA', hB', hA'B', fun a ↦ ?_⟩
    have hdiff : ‖(∑ i : Fin n, a i • v i) - (∑ i : Fin n, a i • w i)‖ ≤
        M * δ * ‖∑ i : Fin n, a i • e i‖ := by
      have hrew : (∑ i : Fin n, a i • v i) - (∑ i : Fin n, a i • w i) =
          ∑ i : Fin n, a i • (v i - w i) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
      rw [hrew]
      calc ‖∑ i : Fin n, a i • (v i - w i)‖
          ≤ ∑ i : Fin n, ‖a i • (v i - w i)‖ := norm_sum_le _ _
        _ = ∑ i : Fin n, |a i| * ‖v i - w i‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ i : Fin n, |a i| * δ :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hvw i) (abs_nonneg _)
        _ = (∑ i : Fin n, |a i|) * δ := (Finset.sum_mul _ _ _).symm
        _ ≤ (M * ‖∑ i : Fin n, a i • e i‖) * δ :=
            mul_le_mul_of_nonneg_right (hMl1 a) hδ_pos.le
        _ = M * δ * ‖∑ i : Fin n, a i • e i‖ := by ring
    have hlo : A'⁻¹ * ‖∑ i : Fin n, a i • e i‖ ≤ ‖∑ i : Fin n, a i • w i‖ := by
      rw [inv_inv]
      have htri := norm_sub_norm_le (∑ i : Fin n, a i • v i) (∑ i : Fin n, a i • w i)
      linarith [(hbounds a).1]
    have hhi : ‖∑ i : Fin n, a i • w i‖ ≤ B' * ‖∑ i : Fin n, a i • e i‖ := by
      have htri := norm_sub_norm_le (∑ i : Fin n, a i • w i) (∑ i : Fin n, a i • v i)
      rw [norm_sub_rev] at htri
      linarith [(hbounds a).2]
    exact ⟨hlo, hhi⟩

end Papers.arxiv_2104_10494

end
