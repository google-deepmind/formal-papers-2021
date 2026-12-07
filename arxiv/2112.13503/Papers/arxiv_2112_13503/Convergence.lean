module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Jun Liu, "Under-Approximate
   Reachability Analysis for a Class of Linear Systems with Inputs", arXiv:2112.13503 (v5),
   https://arxiv.org/abs/2112.13503. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13503.UnderApproximation

import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Convergence Guarantees and Double Integrator Witnesses

This module formalizes Section VI (`thm:Convergence`, `lem:ErrorHomogeneous`, `lem:ErrorInput`,
`lem:BoundingSandV`) and the Section VI-A 2-D double integrator verification of Mohamed Serry and
Jun Liu, *"Under-Approximate Reachability Analysis for a Class of Linear Systems with Inputs"*
(`arXiv:2112.13503v5`), under standard Lean axioms.

## Main declarations

- `seminorm_intervalIntegral_le`, `hausdorffDistWrt_setValuedIntegral_le`: seminorm-integral
  inequality via Hahn–Banach and Hausdorff bound for set-valued integrals.
- `homogUnderApprox_hausdorffDistWrt_le`: Lemma 11 (`lem:ErrorHomogeneous`).
- `inputUnderApprox_hausdorffDistWrt_le`: Lemma 12 (`lem:ErrorInput`).
- `setNorm_exactSeqS_le`, `setNorm_exactSeqV_le`: Lemma 13 (`lem:BoundingSandV`).
- `convergenceD1`, `convergenceD2`, `convergenceD3`, `convergenceD4`,
  `proposedMethod_convergence`: Theorem 2 (`thm:Convergence`) with explicit $N$-independent
  constants covering all $A$.
- `doubleIntegrator_approxSeqW_subset_closedForm`,
  `doubleIntegrator_joint_underApprox_and_convergence`: joint non-vacuity witnesses for Theorem 1
  (`thm:ProposedMethod`) and Theorem 2 (`thm:Convergence`).
-/

public section

namespace Papers.arxiv_2112_13503

open Filter MeasureTheory Topology
open scoped Matrix Pointwise

noncomputable section

/-! ### Private continuity, boundedness, and convexity helpers -/

open scoped Matrix.Norms.Operator in
private lemma continuous_exp_smul_conv {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_exp_smul_const A s).continuousAt

open scoped Matrix.Norms.Operator in
private lemma continuous_inducedMatrixNorm_conv {n m : Type*} [Finite n] [Fintype m]
    (νn : Seminorm ℝ (n → ℝ)) {νm : Seminorm ℝ (m → ℝ)} (hνm : νm.IsDefinite) :
    Continuous fun M : Matrix n m ℝ ↦ inducedMatrixNorm νn νm M := by
  obtain ⟨_⟩ := nonempty_fintype n
  obtain ⟨cm, _, hcm, _, hm_le⟩ :=
    Seminorm.exists_pos_le_le (Seminorm.isDefinite_normSeminorm ℝ (m → ℝ)) hνm
  obtain ⟨Cn, hCn, hn_le⟩ := seminorm_le_const_mul_norm νn
  let K : ℝ := Cn * cm⁻¹
  have hK : 0 ≤ K := mul_nonneg hCn (inv_nonneg.mpr hcm.le)
  have hbd (M : Matrix n m ℝ) : inducedMatrixNorm νn νm M ≤ K * ‖M‖ := by
    refine inducedMatrixNorm_le_of_mulVec_le νn νm M (mul_nonneg hK (norm_nonneg M)) fun x ↦ ?_
    have hx : ‖x‖ ≤ cm⁻¹ * νm x := by
      have h := mul_le_mul_of_nonneg_left (hm_le x).1 (inv_nonneg.mpr hcm.le)
      simpa [← mul_assoc, hcm.ne'] using h
    calc νn (M *ᵥ x) ≤ Cn * ‖M *ᵥ x‖ := hn_le _
      _ ≤ Cn * (‖M‖ * (cm⁻¹ * νm x)) := mul_le_mul_of_nonneg_left
          ((Matrix.linfty_opNorm_mulVec M x).trans
            (mul_le_mul_of_nonneg_left hx (norm_nonneg M))) hCn
      _ = (K * ‖M‖) * νm x := by dsimp [K]; ring
  have hsub (A B : Matrix n m ℝ) :
      inducedMatrixNorm νn νm A - inducedMatrixNorm νn νm B ≤
        inducedMatrixNorm νn νm (A - B) := by
    have h := inducedMatrixNorm_add_le νn hνm B (A - B); rw [add_sub_cancel] at h; linarith
  have hlip : LipschitzWith ⟨K, hK⟩ (inducedMatrixNorm νn νm) :=
    LipschitzWith.of_dist_le_mul fun N M ↦ by
      have hNM : inducedMatrixNorm νn νm (N - M) ≤ K * dist N M := by
        rw [dist_eq_norm]; exact hbd (N - M)
      have hMN : inducedMatrixNorm νn νm (M - N) ≤ K * dist N M := by
        rw [← neg_sub N M, inducedMatrixNorm_neg, dist_eq_norm]; exact hbd (N - M)
      change |inducedMatrixNorm νn νm N - inducedMatrixNorm νn νm M| ≤ K * dist N M
      rw [abs_le]; exact ⟨by linarith [hsub M N], by linarith [hsub N M]⟩
  exact hlip.continuous

private lemma intervalIntegrable_seminorm_comp {n : Type*} [Fintype n]
    (ν : Seminorm ℝ (n → ℝ)) {a b : ℝ} {g : ℝ → n → ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun s ↦ ν (g s)) volume a b := by
  obtain ⟨C, _, hbd⟩ := seminorm_le_const_mul_norm ν
  have h_int : ∀ {u v : ℝ}, IntegrableOn g (Set.Ioc u v) volume →
      IntegrableOn (fun s ↦ ν (g s)) (Set.Ioc u v) volume := fun h ↦
    (h.norm.const_mul C).mono'
      ((continuous_seminorm ν).comp_aestronglyMeasurable h.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (apply_nonneg ν _)]
        exact hbd (g s))
  exact ⟨h_int hg.1, h_int hg.2⟩

private lemma affineUnitBall_closedBall_isBounded {n : Type*} [Fintype n]
    (Ω : AffineUnitBall n) : Bornology.IsBounded (Ω.normDom.closedBall 0 1) := by
  obtain ⟨cm, _, hcm, _, hm_le⟩ :=
    Seminorm.exists_pos_le_le (Seminorm.isDefinite_normSeminorm ℝ (Fin Ω.dim → ℝ))
      Ω.isDefinite_normDom
  refine (Metric.isBounded_closedBall (x := 0) (r := cm⁻¹)).subset fun b hb ↦ ?_
  rw [Seminorm.mem_closedBall_zero] at hb
  rw [Metric.mem_closedBall, dist_zero_right]
  simpa using (le_mul_inv_iff₀' hcm).mpr ((hm_le b).1.trans hb)

private lemma affineUnitBall_convex_toSet {n : Type*} [Fintype n] (Ω : AffineUnitBall n) :
    Convex ℝ Ω.toSet := by
  rw [AffineUnitBall.toSet_def]
  exact ((Ω.normDom.convex_closedBall 0 1).linear_image Ω.gen.mulVecLin).translate Ω.center

private lemma setNorm_closedBall_le_one {n : Type*} (ν : Seminorm ℝ (n → ℝ)) :
    setNorm ν (ν.closedBall 0 1) ≤ 1 := by
  rw [setNorm_def]
  refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact Seminorm.mem_closedBall_zero ν |>.mp hx

private lemma hausdorffDistWrt_vadd_le {n : Type*} [Finite n] (ν : Seminorm ℝ (n → ℝ))
    (hν : ν.IsDefinite) (c : n → ℝ) {S₁ S₂ : Set (n → ℝ)} (hS₁ : S₁.Nonempty)
    (hS₂ : S₂.Nonempty) (hS₁_bdd : Bornology.IsBounded S₁)
    (hS₂_bdd : Bornology.IsBounded S₂) :
    hausdorffDistWrt ν hν (c +ᵥ S₁) (c +ᵥ S₂) ≤ hausdorffDistWrt ν hν S₁ S₂ := by
  have hvadd : ∀ S : Set (n → ℝ), c +ᵥ S = ({c} : Set (n → ℝ)) + S := fun S ↦ by
    ext y; simp only [Set.mem_vadd_set, Set.mem_add, Set.mem_singleton_iff, vadd_eq_add,
      exists_eq_left]
  rw [hvadd S₁, hvadd S₂]
  simpa using hausdorffDistWrt_add_le ν hν (Set.singleton_nonempty c)
    (Set.singleton_nonempty c) hS₁ hS₂ Bornology.isBounded_singleton
    Bornology.isBounded_singleton hS₁_bdd hS₂_bdd

private lemma hausdorffDistWrt_deflated_mulVec_le {n : Type*} [Fintype n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (Ω : AffineUnitBall n)
    (L : Matrix n n ℝ) {α : ℝ} (hα1 : α ≤ 1) :
    hausdorffDistWrt ν hν
        (L.mulVec '' (Ω.center +ᵥ ((α • Ω.gen).mulVec '' Ω.normDom.closedBall 0 1)))
        (L.mulVec '' Ω.toSet) ≤
      inducedMatrixNorm ν ν L * (2 * (1 - α) * setNorm ν Ω.toSet) := by
  let B : Set (Fin Ω.dim → ℝ) := Ω.normDom.closedBall 0 1
  have hB_ne : B.Nonempty := ⟨0, by simp [B]⟩
  have hB_bdd : Bornology.IsBounded B := affineUnitBall_closedBall_isBounded Ω
  let S₁ : Set (n → ℝ) := (α • Ω.gen).mulVec '' B
  let S₂ : Set (n → ℝ) := Ω.gen.mulVec '' B
  have hS₁_ne : S₁.Nonempty := hB_ne.image _
  have hS₂_ne : S₂.Nonempty := hB_ne.image _
  have hS₁_bdd : Bornology.IsBounded S₁ :=
    (α • Ω.gen).mulVecLin.toContinuousLinearMap.lipschitzWith.isBounded_image hB_bdd
  have hS₂_bdd : Bornology.IsBounded S₂ :=
    Ω.gen.mulVecLin.toContinuousLinearMap.lipschitzWith.isBounded_image hB_bdd
  have hsub : hausdorffDistWrt ν hν S₁ S₂ ≤
      (1 - α) * (2 * setNorm ν Ω.toSet) := by
    calc hausdorffDistWrt ν hν ((α • Ω.gen).mulVec '' B) (Ω.gen.mulVec '' B)
        ≤ inducedMatrixNorm ν Ω.normDom (α • Ω.gen - Ω.gen) * setNorm Ω.normDom B :=
          hausdorffDistWrt_image_mulVec_sub_le ν hν Ω.normDom Ω.isDefinite_normDom _ _ hB_bdd
      _ = |α - 1| * inducedMatrixNorm ν Ω.normDom Ω.gen * setNorm Ω.normDom B := by
          rw [show α • Ω.gen - Ω.gen = (α - 1) • Ω.gen by rw [sub_smul, one_smul],
            inducedMatrixNorm_smul]
      _ = (1 - α) * inducedMatrixNorm ν Ω.normDom Ω.gen * setNorm Ω.normDom B := by
          rw [abs_of_nonpos (sub_nonpos.mpr hα1), neg_sub]
      _ ≤ (1 - α) * (2 * setNorm ν Ω.toSet) * 1 := by
          have hG := inducedMatrixNorm_gen_le_two_mul_setNorm ν Ω.isDefinite_normDom
            Ω.center Ω.gen
          rw [← AffineUnitBall.toSet_def] at hG
          exact mul_le_mul (mul_le_mul_of_nonneg_left hG (sub_nonneg.mpr hα1))
            (setNorm_closedBall_le_one Ω.normDom) (setNorm_nonneg _ _)
            (mul_nonneg (sub_nonneg.mpr hα1) (mul_nonneg zero_le_two (setNorm_nonneg _ _)))
      _ = (1 - α) * (2 * setNorm ν Ω.toSet) := mul_one _
  calc hausdorffDistWrt ν hν (L.mulVec '' (Ω.center +ᵥ S₁)) (L.mulVec '' Ω.toSet)
      ≤ inducedMatrixNorm ν ν L * hausdorffDistWrt ν hν (Ω.center +ᵥ S₁) Ω.toSet :=
        hausdorffDistWrt_image_mulVec_le ν hν ν hν L
          ⟨_, Set.mem_vadd_set.mpr ⟨_, hS₁_ne.some_mem, rfl⟩⟩ Ω.nonempty_toSet
          (hS₁_bdd.vadd _) Ω.isBounded_toSet
    _ = inducedMatrixNorm ν ν L * hausdorffDistWrt ν hν (Ω.center +ᵥ S₁) (Ω.center +ᵥ S₂) := by
        rw [AffineUnitBall.toSet_def]
    _ ≤ inducedMatrixNorm ν ν L * hausdorffDistWrt ν hν S₁ S₂ :=
        mul_le_mul_of_nonneg_left
          (hausdorffDistWrt_vadd_le ν hν Ω.center hS₁_ne hS₂_ne hS₁_bdd hS₂_bdd)
          (inducedMatrixNorm_nonneg ν ν L)
    _ ≤ inducedMatrixNorm ν ν L * ((1 - α) * (2 * setNorm ν Ω.toSet)) :=
        mul_le_mul_of_nonneg_left hsub (inducedMatrixNorm_nonneg ν ν L)
    _ = inducedMatrixNorm ν ν L * (2 * (1 - α) * setNorm ν Ω.toSet) := by ring

/-! ### Seminorm integral inequality and set-valued integral Hausdorff bound -/

section SeminormAndSetIntegralBounds

/-- Hahn–Banach seminorm inequality for Bochner interval integrals: for `a ≤ b` and an
interval-integrable vector-valued function `g : ℝ → n → ℝ`,
`ν (∫ s in a..b, g s) ≤ ∫ s in a..b, ν (g s)`. -/
theorem seminorm_intervalIntegral_le {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ))
    {a b : ℝ} (hab : a ≤ b) {g : ℝ → n → ℝ} (hg : IntervalIntegrable g volume a b) :
    ν (∫ s in a..b, g s) ≤ ∫ s in a..b, ν (g s) := by
  have hνg_int : IntervalIntegrable (fun s ↦ ν (g s)) volume a b :=
    intervalIntegrable_seminorm_comp ν hg
  let y : n → ℝ := ∫ s in a..b, g s
  by_cases hy : y = 0
  · change ν y ≤ ∫ s in a..b, ν (g s)
    rw [hy, map_zero]
    exact intervalIntegral.integral_nonneg hab fun s _ ↦ apply_nonneg ν (g s)
  · let L : ℝ →ₗ[ℝ] (n → ℝ) := LinearMap.toSpanSingleton ℝ (n → ℝ) y
    have hLinj : Function.Injective L := fun r₁ r₂ h ↦ sub_eq_zero.mp
      ((smul_eq_zero.mp (by simpa [L, sub_smul] using sub_eq_zero.mpr h)).resolve_right hy)
    let e := LinearEquiv.ofInjective L hLinj
    let f : Module.Dual ℝ (LinearMap.range L) :=
      { toFun := fun z ↦ e.symm z * ν y
        map_add' := fun z₁ z₂ ↦ by rw [map_add, add_mul]
        map_smul' := fun r z ↦ by simp [mul_assoc] }
    have hfp : ∀ z : LinearMap.range L, f z ≤ ν z := fun z ↦ by
      have hz : (e.symm z) • y = (z : n → ℝ) := congrArg Subtype.val (e.apply_symm_apply z)
      calc f z = e.symm z * ν y := rfl
        _ ≤ |e.symm z| * ν y := mul_le_mul_of_nonneg_right (le_abs_self _) (apply_nonneg ν y)
        _ = ν (z : n → ℝ) := by rw [← hz, map_smul_eq_mul, Real.norm_eq_abs]
    obtain ⟨φ, hφ_ext, hφ_le⟩ := Module.Dual.exists_extension_of_le_seminorm_real _ f hfp
    let φL : (n → ℝ) →L[ℝ] ℝ := ⟨φ, φ.continuous_of_finiteDimensional⟩
    have hφy : φL y = ν y := by
      have h1 : (e 1 : n → ℝ) = y := by simp [e, L]
      calc φL y = φ (e 1 : LinearMap.range L) := by rw [h1]; rfl
        _ = f (e 1) := hφ_ext (e 1)
        _ = ν y := by simp [f]
    have hφg_int : IntervalIntegrable (fun s ↦ φL (g s)) volume a b :=
      ⟨φL.integrable_comp hg.1, φL.integrable_comp hg.2⟩
    calc ν y = φL y := hφy.symm
      _ = ∫ s in a..b, φL (g s) := (φL.intervalIntegral_comp_comm hg).symm
      _ ≤ ∫ s in a..b, ν (g s) := intervalIntegral.integral_mono_on hab hφg_int hνg_int
          fun s _ ↦ (le_abs_self _).trans (hφ_le (g s))

/-- Hausdorff distance bound between two set-valued Bochner integrals over `[a, b]` (`a ≤ b`):
$\mathfrak{d}(\int_a^b F(s) \Omega\,\mathrm{d}s, \int_a^b G(s) \Omega\,\mathrm{d}s) \le
\|\Omega\| \int_a^b \|F(s) - G(s)\|\,\mathrm{d}s$. -/
theorem hausdorffDistWrt_setValuedIntegral_le {n m : Type*} [Fintype n] [Fintype m]
    (νn : Seminorm ℝ (n → ℝ)) (hνn : νn.IsDefinite) (νm : Seminorm ℝ (m → ℝ))
    (hνm : νm.IsDefinite) {F G : ℝ → Matrix n m ℝ} {Ω : Set (m → ℝ)} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Set.Icc a b)) (hG : ContinuousOn G (Set.Icc a b))
    (hΩ_bdd : Bornology.IsBounded Ω) :
    hausdorffDistWrt νn hνn (setValuedIntegral F Ω a b) (setValuedIntegral G Ω a b) ≤
      setNorm νm Ω * ∫ s in a..b, inducedMatrixNorm νn νm (F s - G s) := by
  have hnorm_cont : ContinuousOn (fun s ↦ inducedMatrixNorm νn νm (F s - G s)) (Set.Icc a b) :=
    (continuous_inducedMatrixNorm_conv νn hνm).comp_continuousOn (hF.sub hG)
  have hnorm_int : IntervalIntegrable (fun s ↦ inducedMatrixNorm νn νm (F s - G s)) volume a b :=
    hnorm_cont.intervalIntegrable_of_Icc hab
  have hr_nn : 0 ≤ setNorm νm Ω * ∫ s in a..b, inducedMatrixNorm νn νm (F s - G s) :=
    mul_nonneg (setNorm_nonneg νm Ω)
      (intervalIntegral.integral_nonneg hab fun s _ ↦ inducedMatrixNorm_nonneg _ _ _)
  have hdir : ∀ {P Q : ℝ → Matrix n m ℝ}, ContinuousOn Q (Set.Icc a b) →
      (∀ s ∈ Set.Icc a b, inducedMatrixNorm νn νm (P s - Q s) =
        inducedMatrixNorm νn νm (F s - G s)) →
      ∀ x ∈ setValuedIntegral P Ω a b, ∃ y ∈ setValuedIntegral Q Ω a b,
        νn (x - y) ≤ setNorm νm Ω * ∫ s in a..b, inducedMatrixNorm νn νm (F s - G s) := by
    intro P Q hQ hnorm_eq x hx
    obtain ⟨w, hw_meas, hw_mem, hwP_int, rfl⟩ := mem_setValuedIntegral_iff.mp hx
    have hwQ_int := intervalIntegrable_mulVec_of_continuousOn hab hQ hΩ_bdd hw_meas hw_mem
    refine ⟨∫ s in a..b, Q s *ᵥ w s,
      mem_setValuedIntegral_iff.mpr ⟨w, hw_meas, hw_mem, hwQ_int, rfl⟩, ?_⟩
    have hsub_eq : (∫ s in a..b, P s *ᵥ w s) - (∫ s in a..b, Q s *ᵥ w s) =
        ∫ s in a..b, (P s - Q s) *ᵥ w s := by
      rw [← intervalIntegral.integral_sub hwP_int hwQ_int]
      exact intervalIntegral.integral_congr fun s _ ↦ (Matrix.sub_mulVec (P s) (Q s) (w s)).symm
    rw [hsub_eq]
    calc νn (∫ s in a..b, (P s - Q s) *ᵥ w s)
        ≤ ∫ s in a..b, νn ((P s - Q s) *ᵥ w s) :=
          seminorm_intervalIntegral_le νn hab (by
            have : (fun s ↦ (P s - Q s) *ᵥ w s) = fun s ↦ P s *ᵥ w s - Q s *ᵥ w s := by
              ext s i; exact congrFun (Matrix.sub_mulVec (P s) (Q s) (w s)) i
            rw [this]; exact hwP_int.sub hwQ_int)
      _ ≤ ∫ s in a..b, setNorm νm Ω * inducedMatrixNorm νn νm (F s - G s) := by
          refine intervalIntegral.integral_mono_on hab (intervalIntegrable_seminorm_comp νn (by
            have : (fun s ↦ (P s - Q s) *ᵥ w s) = fun s ↦ P s *ᵥ w s - Q s *ᵥ w s := by
              ext s i; exact congrFun (Matrix.sub_mulVec (P s) (Q s) (w s)) i
            rw [this]; exact hwP_int.sub hwQ_int)) (hnorm_int.const_mul (setNorm νm Ω)) ?_
          intro s hs
          calc νn ((P s - Q s) *ᵥ w s)
              ≤ inducedMatrixNorm νn νm (P s - Q s) * νm (w s) :=
                apply_mulVec_le_inducedMatrixNorm νn hνm _ _
            _ ≤ inducedMatrixNorm νn νm (F s - G s) * setNorm νm Ω := by
                rw [hnorm_eq s hs]
                exact mul_le_mul_of_nonneg_left (le_setNorm_of_mem hΩ_bdd (hw_mem s hs))
                  (inducedMatrixNorm_nonneg _ _ _)
            _ = setNorm νm Ω * inducedMatrixNorm νn νm (F s - G s) := mul_comm _ _
      _ = setNorm νm Ω * ∫ s in a..b, inducedMatrixNorm νn νm (F s - G s) :=
          intervalIntegral.integral_const_mul _ _
  refine hausdorffDistWrt_le_of_mem_dist νn hνn hr_nn ?_ ?_
  · exact hdir hG fun _ _ ↦ rfl
  · exact hdir hF fun s _ ↦ by rw [← inducedMatrixNorm_neg]; simp

end SeminormAndSetIntegralBounds

/-! ### Lemmas 11, 12, and 13 -/

section ErrorAndSequenceBounds

/-- **Lemma 11 (`lem:ErrorHomogeneous`)**: for $\Omega \in \mathbb{A}_n$,
$\epsilon \in [0, 1)$, and $t \in [0, T]$ with $t \|A\| \le 1$,
$\mathfrak{d}(\mathcal{H}(t, \Omega, \epsilon), \e^{tA}\Omega) \le
(2(1 - \epsilon) + (t\|A\|)^2) \e^{T\|A\|} \|\Omega\|$. -/
theorem homogUnderApprox_hausdorffDistWrt_le {n : Type*} [Fintype n] [DecidableEq n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ) (Ω : AffineUnitBall n)
    {ε : ℝ} (hε : ε ∈ Set.Ico 0 1) {T t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (htA : t * inducedMatrixNorm ν ν A ≤ 1) :
    hausdorffDistWrt ν hν (homogUnderApprox ν A ht.1 Ω hε).toSet (homogReachSet A Ω.toSet t) ≤
      (2 * (1 - ε) + (t * inducedMatrixNorm ν ν A) ^ 2) *
        Real.exp (T * inducedMatrixNorm ν ν A) * setNorm ν Ω.toSet := by
  let κ : ℕ := taylorTermsKappa ν A t Ω ε
  let lam : ℝ := deflationLambda ν A t Ω κ
  let L : Matrix n n ℝ := taylorExp A t κ
  let E : Matrix n n ℝ := NormedSpace.exp (t • A)
  have hlam1 : lam ≤ 1 := deflationLambda_le_one ν A ht.1 Ω κ
  have hε_lam : ε < lam := lt_deflationLambda_taylorTermsKappa ν A t Ω hε.2
  have hL_bdd : Bornology.IsBounded (L.mulVec '' Ω.toSet) :=
    L.mulVecLin.toContinuousLinearMap.lipschitzWith.isBounded_image Ω.isBounded_toSet
  have hL_ne : (L.mulVec '' Ω.toSet).Nonempty := Ω.nonempty_toSet.image _
  have htri : hausdorffDistWrt ν hν (homogUnderApprox ν A ht.1 Ω hε).toSet
      (homogReachSet A Ω.toSet t) ≤
      hausdorffDistWrt ν hν (homogUnderApprox ν A ht.1 Ω hε).toSet (L.mulVec '' Ω.toSet) +
        hausdorffDistWrt ν hν (L.mulVec '' Ω.toSet) (homogReachSet A Ω.toSet t) :=
    hausdorffDistWrt_triangle ν hν (homogUnderApprox ν A ht.1 Ω hε).nonempty_toSet hL_ne
      (homogUnderApprox ν A ht.1 Ω hε).isBounded_toSet hL_bdd
  have h1 : hausdorffDistWrt ν hν (homogUnderApprox ν A ht.1 Ω hε).toSet
      (L.mulVec '' Ω.toSet) ≤
      2 * (1 - ε) * Real.exp (t * inducedMatrixNorm ν ν A) * setNorm ν Ω.toSet := by
    rw [homogUnderApprox_toSet]
    calc hausdorffDistWrt ν hν
          (L.mulVec '' (Ω.center +ᵥ ((lam • Ω.gen).mulVec '' Ω.normDom.closedBall 0 1)))
          (L.mulVec '' Ω.toSet)
        ≤ inducedMatrixNorm ν ν L * (2 * (1 - lam) * setNorm ν Ω.toSet) :=
          hausdorffDistWrt_deflated_mulVec_le hν Ω L hlam1
      _ ≤ Real.exp (t * inducedMatrixNorm ν ν A) * (2 * (1 - ε) * setNorm ν Ω.toSet) :=
          mul_le_mul (inducedMatrixNorm_taylorExp_le hν A ht.1 κ)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) zero_le_two)
              (setNorm_nonneg _ _))
            (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hlam1)) (setNorm_nonneg _ _))
            (Real.exp_pos _).le
      _ = 2 * (1 - ε) * Real.exp (t * inducedMatrixNorm ν ν A) * setNorm ν Ω.toSet := by ring
  have h2 : hausdorffDistWrt ν hν (L.mulVec '' Ω.toSet) (homogReachSet A Ω.toSet t) ≤
      (t * inducedMatrixNorm ν ν A) ^ 2 * Real.exp (t * inducedMatrixNorm ν ν A) *
        setNorm ν Ω.toSet := by
    have hκ2 : 2 ≤ κ := two_le_taylorTermsKappa ν A t Ω hε.2
    have htA_nn : 0 ≤ t * inducedMatrixNorm ν ν A :=
      mul_nonneg ht.1 (inducedMatrixNorm_nonneg ν ν A)
    have hpow : (t * inducedMatrixNorm ν ν A) ^ κ ≤ (t * inducedMatrixNorm ν ν A) ^ 2 :=
      pow_le_pow_of_le_one htA_nn htA hκ2
    have hfac : (1 : ℝ) ≤ (κ.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos κ
    have herr : inducedMatrixNorm ν ν (L - E) ≤
        (t * inducedMatrixNorm ν ν A) ^ 2 * Real.exp (t * inducedMatrixNorm ν ν A) := by
      rw [← neg_sub E L, inducedMatrixNorm_neg]
      calc inducedMatrixNorm ν ν (E - L)
          ≤ expRemainderTheta (t * inducedMatrixNorm ν ν A) κ :=
            inducedMatrixNorm_exp_sub_taylorExp_le hν A ht.1 κ
        _ ≤ ((t * inducedMatrixNorm ν ν A) ^ κ / (κ.factorial : ℝ)) *
              Real.exp (t * inducedMatrixNorm ν ν A) :=
            expRemainderTheta_le htA_nn κ
        _ ≤ ((t * inducedMatrixNorm ν ν A) ^ 2 / 1) * Real.exp (t * inducedMatrixNorm ν ν A) := by
            gcongr
        _ = (t * inducedMatrixNorm ν ν A) ^ 2 * Real.exp (t * inducedMatrixNorm ν ν A) := by
            rw [div_one]
    rw [homogReachSet_def]
    calc hausdorffDistWrt ν hν (L.mulVec '' Ω.toSet) (E.mulVec '' Ω.toSet)
        ≤ inducedMatrixNorm ν ν (L - E) * setNorm ν Ω.toSet :=
          hausdorffDistWrt_image_mulVec_sub_le ν hν ν hν L E Ω.isBounded_toSet
      _ ≤ (t * inducedMatrixNorm ν ν A) ^ 2 * Real.exp (t * inducedMatrixNorm ν ν A) *
            setNorm ν Ω.toSet :=
          mul_le_mul_of_nonneg_right herr (setNorm_nonneg _ _)
  have hexp_le :
      Real.exp (t * inducedMatrixNorm ν ν A) ≤ Real.exp (T * inducedMatrixNorm ν ν A) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 (inducedMatrixNorm_nonneg ν ν A))
  calc hausdorffDistWrt ν hν (homogUnderApprox ν A ht.1 Ω hε).toSet (homogReachSet A Ω.toSet t)
      ≤ 2 * (1 - ε) * Real.exp (t * inducedMatrixNorm ν ν A) * setNorm ν Ω.toSet +
          (t * inducedMatrixNorm ν ν A) ^ 2 * Real.exp (t * inducedMatrixNorm ν ν A) *
            setNorm ν Ω.toSet := htri.trans (add_le_add h1 h2)
    _ = (2 * (1 - ε) + (t * inducedMatrixNorm ν ν A) ^ 2) *
          Real.exp (t * inducedMatrixNorm ν ν A) * setNorm ν Ω.toSet := by ring
    _ ≤ (2 * (1 - ε) + (t * inducedMatrixNorm ν ν A) ^ 2) *
          Real.exp (T * inducedMatrixNorm ν ν A) * setNorm ν Ω.toSet := by
        have h1e : 0 ≤ 2 * (1 - ε) + (t * inducedMatrixNorm ν ν A) ^ 2 :=
          add_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hε.2.le)) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le h1e)
          (setNorm_nonneg _ _)

open scoped Matrix.Norms.Operator in
/-- **Lemma 12 (`lem:ErrorInput`)**: for $\Omega \in \mathbb{A}_n$, $\epsilon \in [0, 1)$, and
$t \in \mathbb{I} \cap [0, T]$ with $t \|A\| \le 1$,
$\mathfrak{d}(\mathcal{I}(t, \Omega, \epsilon), \int_0^t \e^{sA}\Omega\,\mathrm{d}s) \le
2((1 - \epsilon)t + t^2\|A\|)\e^{T\|A\|}\|\Omega\|$. -/
theorem inputUnderApprox_hausdorffDistWrt_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ) (Ω : AffineUnitBall n)
    {ε : ℝ} (hε : ε ∈ Set.Ico 0 1) {T t : ℝ} (ht_inv : t ∈ invertibleIntegralTimes A)
    (ht_Icc : t ∈ Set.Icc 0 T) (htA : t * inducedMatrixNorm ν ν A ≤ 1) :
    hausdorffDistWrt ν hν (inputUnderApprox ν A ht_inv Ω hε).toSet
        (inputReachSet A Ω.toSet t) ≤
      2 * ((1 - ε) * t + t ^ 2 * inducedMatrixNorm ν ν A) *
        Real.exp (T * inducedMatrixNorm ν ν A) * setNorm ν Ω.toSet := by
  have ht_pos : 0 < t := by
    refine lt_of_le_of_ne ht_Icc.1 ?_
    intro h0
    have hunit := ((mem_invertibleIntegralTimes_iff A t).mp ht_inv).2
    rw [← h0, intervalIntegral.integral_same] at hunit
    exact ((Matrix.isUnit_iff_isUnit_det (0 : Matrix n n ℝ)).mp hunit).ne_zero Matrix.det_zero
  let η : ℕ := taylorTermsEta ν A t Ω ε
  let lam : ℝ := deflationLambda ν A t Ω η
  let Tmat : Matrix n n ℝ := taylorExpIntegral A t η
  let P : Matrix n n ℝ := ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • A)
  let I₁ : Set (n → ℝ) := (inputUnderApprox ν A ht_inv Ω hε).toSet
  let I₂ : Set (n → ℝ) := P.mulVec '' Ω.toSet
  let I₃ : Set (n → ℝ) := inputReachSet A Ω.toSet t
  have hI₂_ne : I₂.Nonempty := Ω.nonempty_toSet.image _
  have hI₂_bdd : Bornology.IsBounded I₂ :=
    P.mulVecLin.toContinuousLinearMap.lipschitzWith.isBounded_image Ω.isBounded_toSet
  have hT_ne : (Tmat.mulVec '' Ω.toSet).Nonempty := Ω.nonempty_toSet.image _
  have hT_bdd : Bornology.IsBounded (Tmat.mulVec '' Ω.toSet) :=
    Tmat.mulVecLin.toContinuousLinearMap.lipschitzWith.isBounded_image Ω.isBounded_toSet
  have hlam1 : lam ≤ 1 := deflationLambda_le_one ν A ht_Icc.1 Ω η
  have hε_lam : ε < lam := lt_deflationLambda_taylorTermsEta ν A ht_inv Ω hε.2
  have htA_nn : 0 ≤ t * inducedMatrixNorm ν ν A :=
    mul_nonneg ht_Icc.1 (inducedMatrixNorm_nonneg ν ν A)
  have hI₁I₂ : hausdorffDistWrt ν hν I₁ I₂ ≤
      (2 * (1 - ε) * t + t ^ 2 * inducedMatrixNorm ν ν A) *
        Real.exp (t * inducedMatrixNorm ν ν A) * setNorm ν Ω.toSet := by
    have htri1 : hausdorffDistWrt ν hν I₁ I₂ ≤
        hausdorffDistWrt ν hν I₁ (Tmat.mulVec '' Ω.toSet) +
          hausdorffDistWrt ν hν (Tmat.mulVec '' Ω.toSet) I₂ :=
      hausdorffDistWrt_triangle ν hν (inputUnderApprox ν A ht_inv Ω hε).nonempty_toSet hT_ne
        (inputUnderApprox ν A ht_inv Ω hε).isBounded_toSet hT_bdd
    have h1a : hausdorffDistWrt ν hν I₁ (Tmat.mulVec '' Ω.toSet) ≤
        2 * (1 - ε) * t * Real.exp (t * inducedMatrixNorm ν ν A) * setNorm ν Ω.toSet := by
      dsimp only [I₁]
      rw [inputUnderApprox_toSet]
      calc hausdorffDistWrt ν hν
            (Tmat.mulVec '' (Ω.center +ᵥ ((lam • Ω.gen).mulVec '' Ω.normDom.closedBall 0 1)))
            (Tmat.mulVec '' Ω.toSet)
          ≤ inducedMatrixNorm ν ν Tmat * (2 * (1 - lam) * setNorm ν Ω.toSet) :=
            hausdorffDistWrt_deflated_mulVec_le hν Ω Tmat hlam1
        _ ≤ (t * Real.exp (t * inducedMatrixNorm ν ν A)) *
              (2 * (1 - ε) * setNorm ν Ω.toSet) :=
            mul_le_mul (inducedMatrixNorm_taylorExpIntegral_le hν A ht_Icc.1 η)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) zero_le_two)
                (setNorm_nonneg _ _))
              (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hlam1)) (setNorm_nonneg _ _))
              (mul_nonneg ht_Icc.1 (Real.exp_pos _).le)
        _ = 2 * (1 - ε) * t * Real.exp (t * inducedMatrixNorm ν ν A) * setNorm ν Ω.toSet := by
            ring
    have h1b : hausdorffDistWrt ν hν (Tmat.mulVec '' Ω.toSet) I₂ ≤
        t ^ 2 * inducedMatrixNorm ν ν A * Real.exp (t * inducedMatrixNorm ν ν A) *
          setNorm ν Ω.toSet := by
      have hη1 : 1 ≤ η := one_le_taylorTermsEta ν A ht_inv Ω hε.2
      have hpow : (t * inducedMatrixNorm ν ν A) ^ η ≤ (t * inducedMatrixNorm ν ν A) ^ 1 :=
        pow_le_pow_of_le_one htA_nn htA hη1
      have hfac : (1 : ℝ) ≤ (η.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos η
      have herr : inducedMatrixNorm ν ν (Tmat - P) ≤
          t ^ 2 * inducedMatrixNorm ν ν A * Real.exp (t * inducedMatrixNorm ν ν A) := by
        rw [← neg_sub P Tmat, inducedMatrixNorm_neg]
        dsimp only [P, Tmat]
        calc inducedMatrixNorm ν ν ((∫ s in (0 : ℝ)..t, NormedSpace.exp (s • A)) -
              taylorExpIntegral A t η)
            ≤ t * expRemainderTheta (t * inducedMatrixNorm ν ν A) η :=
              inducedMatrixNorm_integral_exp_sub_taylorExpIntegral_le hν A ht_Icc.1 η
          _ ≤ t * (((t * inducedMatrixNorm ν ν A) ^ η / (η.factorial : ℝ)) *
                Real.exp (t * inducedMatrixNorm ν ν A)) :=
              mul_le_mul_of_nonneg_left (expRemainderTheta_le htA_nn η) ht_Icc.1
          _ ≤ t * (((t * inducedMatrixNorm ν ν A) ^ 1 / 1) *
                Real.exp (t * inducedMatrixNorm ν ν A)) := by gcongr
          _ = t ^ 2 * inducedMatrixNorm ν ν A * Real.exp (t * inducedMatrixNorm ν ν A) := by
              rw [pow_one, div_one]; ring
      calc hausdorffDistWrt ν hν (Tmat.mulVec '' Ω.toSet) (P.mulVec '' Ω.toSet)
          ≤ inducedMatrixNorm ν ν (Tmat - P) * setNorm ν Ω.toSet :=
            hausdorffDistWrt_image_mulVec_sub_le ν hν ν hν Tmat P Ω.isBounded_toSet
        _ ≤ t ^ 2 * inducedMatrixNorm ν ν A * Real.exp (t * inducedMatrixNorm ν ν A) *
              setNorm ν Ω.toSet :=
            mul_le_mul_of_nonneg_right herr (setNorm_nonneg _ _)
    exact htri1.trans ((add_le_add h1a h1b).trans_eq (by ring))
  let B : Matrix n n ℝ := t⁻¹ • P
  have hI₂_eq : I₂ = setValuedIntegral (fun _ ↦ B) Ω.toSet 0 t := by
    rw [setValuedIntegral_const_eq_smul B (affineUnitBall_convex_toSet Ω) Ω.isCompact_toSet
      Ω.nonempty_toSet ht_Icc.1]
    ext y; simp only [I₂, Set.mem_image, Set.mem_smul_set]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨B *ᵥ x, ⟨x, hx, rfl⟩, ?_⟩
      change t • ((t⁻¹ • P) *ᵥ x) = P *ᵥ x
      rw [Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      change P *ᵥ x = t • ((t⁻¹ • P) *ᵥ x)
      rw [Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
  have hI₂I₃ : hausdorffDistWrt ν hν I₂ I₃ ≤
      t ^ 2 * inducedMatrixNorm ν ν A * Real.exp (t * inducedMatrixNorm ν ν A) *
        setNorm ν Ω.toSet := by
    rw [hI₂_eq]; dsimp only [I₃]; rw [inputReachSet_def]
    have hcont_exp := (continuous_exp_smul_conv A).continuousOn (s := Set.Icc 0 t)
    have hcont_B : ContinuousOn (fun _ : ℝ ↦ B) (Set.Icc 0 t) := continuousOn_const
    have hnorm_int : IntervalIntegrable
        (fun s ↦ inducedMatrixNorm ν ν (B - NormedSpace.exp (s • A))) volume 0 t :=
      ((continuous_inducedMatrixNorm_conv ν hν).comp_continuousOn
        (hcont_B.sub hcont_exp)).intervalIntegrable_of_Icc ht_Icc.1
    have hint_le : (∫ s in (0 : ℝ)..t, inducedMatrixNorm ν ν (B - NormedSpace.exp (s • A))) ≤
        t ^ 2 * inducedMatrixNorm ν ν A * Real.exp (t * inducedMatrixNorm ν ν A) := by
      have hconst := intervalIntegral.integral_mono_on ht_Icc.1 hnorm_int intervalIntegrable_const
        fun s hs ↦ inducedMatrixNorm_avg_integral_exp_sub_exp_le hν A ht_pos hs
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hconst
      exact hconst.trans_eq (by ring)
    calc hausdorffDistWrt ν hν (setValuedIntegral (fun _ ↦ B) Ω.toSet 0 t)
          (setValuedIntegral (fun s ↦ NormedSpace.exp (s • A)) Ω.toSet 0 t)
        ≤ setNorm ν Ω.toSet *
            ∫ s in (0 : ℝ)..t, inducedMatrixNorm ν ν (B - NormedSpace.exp (s • A)) :=
          hausdorffDistWrt_setValuedIntegral_le ν hν ν hν ht_Icc.1 hcont_B hcont_exp
            Ω.isBounded_toSet
      _ ≤ setNorm ν Ω.toSet *
            (t ^ 2 * inducedMatrixNorm ν ν A * Real.exp (t * inducedMatrixNorm ν ν A)) :=
          mul_le_mul_of_nonneg_left hint_le (setNorm_nonneg _ _)
      _ = t ^ 2 * inducedMatrixNorm ν ν A * Real.exp (t * inducedMatrixNorm ν ν A) *
            setNorm ν Ω.toSet := mul_comm _ _
  have htri : hausdorffDistWrt ν hν I₁ I₃ ≤
      hausdorffDistWrt ν hν I₁ I₂ + hausdorffDistWrt ν hν I₂ I₃ :=
    hausdorffDistWrt_triangle ν hν (inputUnderApprox ν A ht_inv Ω hε).nonempty_toSet hI₂_ne
      (inputUnderApprox ν A ht_inv Ω hε).isBounded_toSet hI₂_bdd
  have hexp_le :
      Real.exp (t * inducedMatrixNorm ν ν A) ≤ Real.exp (T * inducedMatrixNorm ν ν A) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht_Icc.2 (inducedMatrixNorm_nonneg ν ν A))
  calc hausdorffDistWrt ν hν I₁ I₃
      ≤ (2 * (1 - ε) * t + t ^ 2 * inducedMatrixNorm ν ν A) *
          Real.exp (t * inducedMatrixNorm ν ν A) * setNorm ν Ω.toSet +
          t ^ 2 * inducedMatrixNorm ν ν A * Real.exp (t * inducedMatrixNorm ν ν A) *
            setNorm ν Ω.toSet := htri.trans (add_le_add hI₁I₂ hI₂I₃)
    _ = 2 * ((1 - ε) * t + t ^ 2 * inducedMatrixNorm ν ν A) *
          Real.exp (t * inducedMatrixNorm ν ν A) * setNorm ν Ω.toSet := by ring
    _ ≤ 2 * ((1 - ε) * t + t ^ 2 * inducedMatrixNorm ν ν A) *
          Real.exp (T * inducedMatrixNorm ν ν A) * setNorm ν Ω.toSet := by
        have h1e : 0 ≤ 2 * ((1 - ε) * t + t ^ 2 * inducedMatrixNorm ν ν A) :=
          mul_nonneg zero_le_two (add_nonneg (mul_nonneg (sub_nonneg.mpr hε.2.le) ht_Icc.1)
            (mul_nonneg (sq_nonneg t) (inducedMatrixNorm_nonneg ν ν A)))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le h1e)
          (setNorm_nonneg _ _)

/-- **Lemma 13 (`lem:BoundingSandV`, homogeneous sequence)**: for `0 < N`, `0 ≤ T`, and `i ≤ N`,
$\|S_i^N\| \le \exp(T\|A\|) \|X_0\|$. -/
theorem setNorm_exactSeqS_le {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (hν : ν.IsDefinite) (A : Matrix n n ℝ)
    (X₀ : Set (n → ℝ)) (hX₀ : X₀.Nonempty) (hX₀_bdd : Bornology.IsBounded X₀)
    {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 0 < N) {i : ℕ} (hi : i ≤ N) :
    setNorm ν (exactSeqS A X₀ (T / N) i) ≤
      Real.exp (T * inducedMatrixNorm ν ν A) * setNorm ν X₀ := by
  have hτ : 0 ≤ T / N := div_nonneg hT (Nat.cast_nonneg N)
  have hit : (i : ℝ) * (T / N) ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hτ).trans_eq
      (mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne'))
  rw [exactSeqS_eq, homogReachSet_def]
  refine (setNorm_image_mulVec_le ν hν _ hX₀ hX₀_bdd).trans
    (mul_le_mul_of_nonneg_right ((inducedMatrixNorm_exp_smul_le ν hν A _).trans ?_)
      (setNorm_nonneg ν X₀))
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg i) hτ)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hit (inducedMatrixNorm_nonneg ν ν A))

/-- **Lemma 13 (`lem:BoundingSandV`, input sequence)**: for `0 < N`, `0 ≤ T`, and `i ≤ N`,
$\|V_i^N\| \le \tau \exp(2T\|A\|) \|U\|$. -/
theorem setNorm_exactSeqV_le {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (hν : ν.IsDefinite) (A : Matrix n n ℝ)
    (U : Set (n → ℝ)) (hU : U.Nonempty) (hU_bdd : Bornology.IsBounded U)
    {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 0 < N) {i : ℕ} (hi : i ≤ N) :
    setNorm ν (exactSeqV A U (T / N) i) ≤
      (T / N) * Real.exp (2 * T * inducedMatrixNorm ν ν A) * setNorm ν U := by
  have hτ : 0 ≤ T / N := div_nonneg hT (Nat.cast_nonneg N)
  have hτ_le : T / N ≤ T := div_le_self hT (by exact_mod_cast hN)
  have hit : (i : ℝ) * (T / N) ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hτ).trans_eq
      (mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne'))
  rw [exactSeqV_eq]
  have h1 := setNorm_image_mulVec_le ν hν (NormedSpace.exp (((i : ℝ) * (T / N)) • A))
    (inputReachSet_nonempty A hU hU_bdd hτ) (inputReachSet_isBounded A hU_bdd hτ)
  have h2 : inducedMatrixNorm ν ν (NormedSpace.exp (((i : ℝ) * (T / N)) • A)) ≤
      Real.exp (T * inducedMatrixNorm ν ν A) := by
    refine (inducedMatrixNorm_exp_smul_le ν hν A _).trans ?_
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg i) hτ)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hit (inducedMatrixNorm_nonneg ν ν A))
  have h3 : setNorm ν (inputReachSet A U (T / N)) ≤
      (T / N) * Real.exp (T * inducedMatrixNorm ν ν A) * setNorm ν U := by
    refine (setNorm_inputReachSet_le ν hν A hU hU_bdd hτ).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hτ_le (inducedMatrixNorm_nonneg ν ν A))) hτ)
      (setNorm_nonneg ν U)
  calc setNorm ν ((NormedSpace.exp (((i : ℝ) * (T / N)) • A)).mulVec '' inputReachSet A U (T / N))
      ≤ Real.exp (T * inducedMatrixNorm ν ν A) *
          ((T / N) * Real.exp (T * inducedMatrixNorm ν ν A) * setNorm ν U) :=
        h1.trans (mul_le_mul h2 h3 (setNorm_nonneg _ _) (Real.exp_pos _).le)
    _ = (T / N) * Real.exp (2 * T * inducedMatrixNorm ν ν A) * setNorm ν U := by
        rw [show 2 * T * inducedMatrixNorm ν ν A =
          T * inducedMatrixNorm ν ν A + T * inducedMatrixNorm ν ν A by ring, Real.exp_add]
        ring

end ErrorAndSequenceBounds

/-! ### Theorem 2 (`thm:Convergence`) -/

section ConvergenceTheorem

private def convC1 {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ)
    (T : ℝ) : ℝ :=
  (2 / T ^ 2 + inducedMatrixNorm ν ν A ^ 2) * Real.exp (T * inducedMatrixNorm ν ν A)

private def convC2 {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ)
    (T : ℝ) (U : Set (n → ℝ)) : ℝ :=
  2 * (1 / T + inducedMatrixNorm ν ν A) * Real.exp (T * inducedMatrixNorm ν ν A) * setNorm ν U

private def convC3 {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ)
    (T : ℝ) (U : Set (n → ℝ)) : ℝ :=
  convC2 ν A T U + T * convC1 ν A T * (Real.exp (2 * T * inducedMatrixNorm ν ν A) * setNorm ν U)

private lemma convC1_nonneg {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) (T : ℝ) : 0 ≤ convC1 ν A T := by
  dsimp [convC1]; positivity

private lemma convC2_nonneg {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) {T : ℝ} (hT : 0 ≤ T) (U : Set (n → ℝ)) : 0 ≤ convC2 ν A T U := by
  dsimp [convC2]
  have ha := inducedMatrixNorm_nonneg ν ν A
  have hU := setNorm_nonneg ν U
  positivity

private lemma convC3_nonneg {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) {T : ℝ} (hT : 0 ≤ T) (U : Set (n → ℝ)) : 0 ≤ convC3 ν A T U := by
  dsimp [convC3]
  exact add_nonneg (convC2_nonneg ν A hT U)
    (mul_nonneg (mul_nonneg hT (convC1_nonneg ν A T))
      (mul_nonneg (Real.exp_pos _).le (setNorm_nonneg ν U)))

/-- First convergence constant $D_1$ in Theorem 2 (`thm:Convergence`), independent of $N$. -/
def convergenceD1 {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ)
    (T : ℝ) (X₀ : Set (n → ℝ)) : ℝ :=
  T * Real.exp (T * inducedMatrixNorm ν ν A) * convC1 ν A T *
    (Real.exp (T * inducedMatrixNorm ν ν A) * setNorm ν X₀)

/-- Definitional unfolding of `convergenceD1`. -/
theorem convergenceD1_def {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ)
    (T : ℝ) (X₀ : Set (n → ℝ)) :
    convergenceD1 ν A T X₀ =
      T * Real.exp (T * inducedMatrixNorm ν ν A) *
        ((2 / T ^ 2 + inducedMatrixNorm ν ν A ^ 2) * Real.exp (T * inducedMatrixNorm ν ν A)) *
        (Real.exp (T * inducedMatrixNorm ν ν A) * setNorm ν X₀) := by rfl

/-- Nonnegativity of `convergenceD1` for `0 ≤ T`. -/
theorem convergenceD1_nonneg {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) {T : ℝ} (hT : 0 ≤ T) (X₀ : Set (n → ℝ)) :
    0 ≤ convergenceD1 ν A T X₀ := by
  rw [convergenceD1_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg hT (Real.exp_pos _).le) (convC1_nonneg ν A T))
    (mul_nonneg (Real.exp_pos _).le (setNorm_nonneg ν X₀))

/-- Second convergence constant $D_2$ in Theorem 2 (`thm:Convergence`), independent of $N$. -/
def convergenceD2 {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ)
    (T : ℝ) (U : Set (n → ℝ)) : ℝ :=
  T * Real.exp (T * inducedMatrixNorm ν ν A) * convC3 ν A T U

/-- Definitional unfolding of `convergenceD2`. -/
theorem convergenceD2_def {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ)
    (T : ℝ) (U : Set (n → ℝ)) :
    convergenceD2 ν A T U =
      T * Real.exp (T * inducedMatrixNorm ν ν A) *
        (2 * (1 / T + inducedMatrixNorm ν ν A) * Real.exp (T * inducedMatrixNorm ν ν A) *
            setNorm ν U +
          T * ((2 / T ^ 2 + inducedMatrixNorm ν ν A ^ 2) *
              Real.exp (T * inducedMatrixNorm ν ν A)) *
            (Real.exp (2 * T * inducedMatrixNorm ν ν A) * setNorm ν U)) := by rfl

/-- Nonnegativity of `convergenceD2` for `0 ≤ T`. -/
theorem convergenceD2_nonneg {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) {T : ℝ} (hT : 0 ≤ T) (U : Set (n → ℝ)) :
    0 ≤ convergenceD2 ν A T U :=
  mul_nonneg (mul_nonneg hT (Real.exp_pos _).le) (convC3_nonneg ν A hT U)

/-- Third convergence constant $D_3 = D_1 + D_2$ in Theorem 2 (`thm:Convergence`),
independent of $N$. -/
def convergenceD3 {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ)
    (T : ℝ) (X₀ U : Set (n → ℝ)) : ℝ :=
  convergenceD1 ν A T X₀ + convergenceD2 ν A T U

/-- Definitional unfolding of `convergenceD3`. -/
theorem convergenceD3_def {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ)
    (T : ℝ) (X₀ U : Set (n → ℝ)) :
    convergenceD3 ν A T X₀ U = convergenceD1 ν A T X₀ + convergenceD2 ν A T U := by rfl

/-- Nonnegativity of `convergenceD3` for `0 ≤ T`. -/
theorem convergenceD3_nonneg {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) {T : ℝ} (hT : 0 ≤ T) (X₀ U : Set (n → ℝ)) :
    0 ≤ convergenceD3 ν A T X₀ U :=
  add_nonneg (convergenceD1_nonneg ν A hT X₀) (convergenceD2_nonneg ν A hT U)

/-- Fourth convergence constant $D_4 = C_4 + D_3$ in Theorem 2 (`thm:Convergence`),
independent of $N$. -/
def convergenceD4 {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ)
    (T : ℝ) (X₀ U : Set (n → ℝ)) : ℝ :=
  (Real.exp (T * inducedMatrixNorm ν ν A) * (setNorm ν X₀ + T * setNorm ν U) *
      inducedMatrixNorm ν ν A + setNorm ν U) *
    Real.exp (T * inducedMatrixNorm ν ν A) + convergenceD3 ν A T X₀ U

/-- Definitional unfolding of `convergenceD4`. -/
theorem convergenceD4_def {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ)) (A : Matrix n n ℝ)
    (T : ℝ) (X₀ U : Set (n → ℝ)) :
    convergenceD4 ν A T X₀ U =
      (Real.exp (T * inducedMatrixNorm ν ν A) * (setNorm ν X₀ + T * setNorm ν U) *
          inducedMatrixNorm ν ν A + setNorm ν U) *
        Real.exp (T * inducedMatrixNorm ν ν A) + convergenceD3 ν A T X₀ U := by rfl

/-- Nonnegativity of `convergenceD4` for `0 ≤ T`. -/
theorem convergenceD4_nonneg {n : Type*} [Fintype n] (ν : Seminorm ℝ (n → ℝ))
    (A : Matrix n n ℝ) {T : ℝ} (hT : 0 ≤ T) (X₀ U : Set (n → ℝ)) :
    0 ≤ convergenceD4 ν A T X₀ U := by
  rw [convergenceD4_def]
  have hX₀ := setNorm_nonneg ν X₀
  have hU := setNorm_nonneg ν U
  have ha := inducedMatrixNorm_nonneg ν ν A
  exact add_nonneg (by positivity) (convergenceD3_nonneg ν A hT X₀ U)

private lemma linear_recurrence_zero_bound {p : ℕ → ℝ} {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hp0 : p 0 = 0) (hstep : ∀ i : ℕ, p (i + 1) ≤ Real.exp a * p i + c) :
    ∀ i : ℕ, p i ≤ (i : ℝ) * Real.exp ((i : ℝ) * a) * c := by
  intro i; induction i with
  | zero => simp [hp0]
  | succ i ih =>
    have h1 : Real.exp a * p i ≤ (i : ℝ) * Real.exp (((i + 1 : ℕ) : ℝ) * a) * c := by
      calc Real.exp a * p i
          ≤ Real.exp a * ((i : ℝ) * Real.exp ((i : ℝ) * a) * c) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = (i : ℝ) * (Real.exp a * Real.exp ((i : ℝ) * a)) * c := by ring
        _ = (i : ℝ) * Real.exp (((i + 1 : ℕ) : ℝ) * a) * c := by
            rw [← Real.exp_add, show a + (i : ℝ) * a = ((i + 1 : ℕ) : ℝ) * a by push_cast; ring]
    have h2 : c ≤ Real.exp (((i + 1 : ℕ) : ℝ) * a) * c :=
      le_mul_of_one_le_left hc (Real.one_le_exp (by positivity))
    calc p (i + 1) ≤ Real.exp a * p i + c := hstep i
      _ ≤ (i : ℝ) * Real.exp (((i + 1 : ℕ) : ℝ) * a) * c +
            Real.exp (((i + 1 : ℕ) : ℝ) * a) * c := add_le_add h1 h2
      _ = ((i + 1 : ℕ) : ℝ) * Real.exp (((i + 1 : ℕ) : ℝ) * a) * c := by push_cast; ring

private lemma linear_recurrence_init_bound {q : ℕ → ℝ} {a c₀ c₁ : ℝ} (ha : 0 ≤ a)
    (hc₁ : 0 ≤ c₁) (hq0 : q 0 ≤ c₀) (hstep : ∀ i : ℕ, q (i + 1) ≤ Real.exp a * q i + c₁) :
    ∀ i : ℕ, q i ≤ Real.exp ((i : ℝ) * a) * (c₀ + (i : ℝ) * c₁) := by
  intro i; induction i with
  | zero => simpa using hq0
  | succ i ih =>
    have h1 : Real.exp a * q i ≤
        Real.exp (((i + 1 : ℕ) : ℝ) * a) * (c₀ + (i : ℝ) * c₁) := by
      calc Real.exp a * q i
          ≤ Real.exp a * (Real.exp ((i : ℝ) * a) * (c₀ + (i : ℝ) * c₁)) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = (Real.exp a * Real.exp ((i : ℝ) * a)) * (c₀ + (i : ℝ) * c₁) := by ring
        _ = Real.exp (((i + 1 : ℕ) : ℝ) * a) * (c₀ + (i : ℝ) * c₁) := by
            rw [← Real.exp_add, show a + (i : ℝ) * a = ((i + 1 : ℕ) : ℝ) * a by push_cast; ring]
    have h2 : c₁ ≤ Real.exp (((i + 1 : ℕ) : ℝ) * a) * c₁ :=
      le_mul_of_one_le_left hc₁ (Real.one_le_exp (by positivity))
    calc q (i + 1) ≤ Real.exp a * q i + c₁ := hstep i
      _ ≤ Real.exp (((i + 1 : ℕ) : ℝ) * a) * (c₀ + (i : ℝ) * c₁) +
            Real.exp (((i + 1 : ℕ) : ℝ) * a) * c₁ := add_le_add h1 h2
      _ = Real.exp (((i + 1 : ℕ) : ℝ) * a) * (c₀ + ((i + 1 : ℕ) : ℝ) * c₁) := by
          push_cast; ring

private lemma sum_recurrence_bound {r q : ℕ → ℝ} {c : ℝ} (hr0 : r 0 = 0)
    (hstep : ∀ i : ℕ, r (i + 1) ≤ r i + q i) (hq : ∀ j : ℕ, q j ≤ c) :
    ∀ i : ℕ, r i ≤ (i : ℝ) * c := by
  intro i; induction i with
  | zero => simp [hr0]
  | succ i ih =>
    calc r (i + 1) ≤ r i + q i := hstep i
      _ ≤ (i : ℝ) * c + c := add_le_add ih (hq i)
      _ = ((i + 1 : ℕ) : ℝ) * c := by push_cast; ring

/-- **Theorem 2 (`thm:Convergence`)**: with $T > 0$, $N \ge 1$, $\tau = T/N \in \mathbb{I}$,
$\tau \|A\| \le 1$, $\epsilon_h = 1 - 1/N^2$, and $\epsilon_u = 1 - 1/N$, the under-approximate
sequences converge at order $O(\tau)$ in Hausdorff distance with the $N$-independent constants
`convergenceD1`, `convergenceD2`, `convergenceD3`, `convergenceD4`. -/
theorem proposedMethod_convergence {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ν : Seminorm ℝ (n → ℝ)} (hν : ν.IsDefinite) (A : Matrix n n ℝ) (X₀ U : AffineUnitBall n)
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (hτ_inv : T / N ∈ invertibleIntegralTimes A)
    (hτA : (T / N) * inducedMatrixNorm ν ν A ≤ 1)
    (hεh : (1 - 1 / (N : ℝ) ^ 2) ∈ Set.Ico 0 1)
    (hεu : (1 - 1 / (N : ℝ)) ∈ Set.Ico 0 1) :
    let τ : ℝ := T / N
    let hτ0 : 0 ≤ τ := ((mem_invertibleIntegralTimes_iff A τ).mp hτ_inv).1
    (∀ i ≤ N,
      hausdorffDistWrt ν hν (approxSeqS ν A X₀ hτ0 hεh i).toSet
          (homogReachSet A X₀.toSet (i * τ)) ≤ convergenceD1 ν A T X₀.toSet * τ ∧
      hausdorffDistWrt ν hν (approxSeqW ν A U hτ_inv hεh hεu i)
          (inputReachSet A U.toSet (i * τ)) ≤ convergenceD2 ν A T U.toSet * τ ∧
      hausdorffDistWrt ν hν (approxSeqLambda ν A X₀ U hτ_inv hεh hεu i)
          (reachSet A X₀.toSet U.toSet (i * τ)) ≤ convergenceD3 ν A T X₀.toSet U.toSet * τ) ∧
    hausdorffDistWrt ν hν (⋃ i ≤ N, approxSeqLambda ν A X₀ U hτ_inv hεh hεu i)
      (reachTube A X₀.toSet U.toSet (Set.Icc 0 T)) ≤
        convergenceD4 ν A T X₀.toSet U.toSet * τ := by
  intro τ hτ0
  let εh : ℝ := 1 - 1 / (N : ℝ) ^ 2
  let εu : ℝ := 1 - 1 / (N : ℝ)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hτ_pos : 0 < τ := div_pos hT hN_pos
  have hτ_le_T : τ ≤ T := div_le_self hT.le (by exact_mod_cast hN)
  have ha_nn : 0 ≤ inducedMatrixNorm ν ν A := inducedMatrixNorm_nonneg ν ν A
  have hNτ : (N : ℝ) * τ = T := mul_div_cancel₀ T hN_pos.ne'
  have hεh_sub : 1 - εh = (τ / T) ^ 2 := by
    dsimp [εh, τ]; field_simp [hT.ne', hN_pos.ne']; ring
  have hεu_sub : 1 - εu = τ / T := by
    dsimp [εu, τ]; field_simp [hT.ne', hN_pos.ne']; ring
  let Sseq := exactSeqS A X₀.toSet τ
  let Vseq := exactSeqV A U.toSet τ
  let Wseq := exactSeqW A U.toSet τ
  let Γseq := exactSeqGamma A X₀.toSet U.toSet τ
  let aS := approxSeqS ν A X₀ hτ0 hεh
  let aV := approxSeqV ν A U hτ_inv hεh hεu
  let aW := approxSeqW ν A U hτ_inv hεh hεu
  let aΛ := approxSeqLambda ν A X₀ U hτ_inv hεh hεu
  let M : ℝ := Real.exp (T * inducedMatrixNorm ν ν A) * setNorm ν X₀.toSet
  let Mt : ℝ := Real.exp (2 * T * inducedMatrixNorm ν ν A) * setNorm ν U.toSet
  have hM_nn : 0 ≤ M := mul_nonneg (Real.exp_pos _).le (setNorm_nonneg _ _)
  have hMt_nn : 0 ≤ Mt := mul_nonneg (Real.exp_pos _).le (setNorm_nonneg _ _)
  let p : ℕ → ℝ := fun i ↦ hausdorffDistWrt ν hν (Sseq i) (aS i).toSet
  have hp_bd : ∀ i ≤ N, p i ≤ convergenceD1 ν A T X₀.toSet * τ := by
    let pp : ℕ → ℝ := fun i ↦ if i ≤ N then p i else 0
    have hpp0 : pp 0 = 0 := by simp [pp, p, Sseq, aS, exactSeqS_zero, approxSeqS_zero]
    have hpp_step : ∀ i : ℕ, pp (i + 1) ≤
        Real.exp (τ * inducedMatrixNorm ν ν A) * pp i + convC1 ν A T * M * τ ^ 2 := by
      intro i
      by_cases hi1 : i + 1 ≤ N
      · have hi : i ≤ N := Nat.le_of_succ_le hi1
        simp only [pp, hi1, hi, ↓reduceIte, p]
        let H := homogReachSet A (aS i).toSet τ
        have hH_ne : H.Nonempty := homogReachSet_nonempty A (aS i).nonempty_toSet τ
        have hH_bdd : Bornology.IsBounded H :=
          homogReachSet_isBounded A (aS i).isBounded_toSet τ
        have hS_ne : (Sseq i).Nonempty := by
          rw [show Sseq i = exactSeqS A X₀.toSet τ i from rfl, exactSeqS_eq]
          exact homogReachSet_nonempty A X₀.nonempty_toSet _
        have hS_bdd : Bornology.IsBounded (Sseq i) := by
          rw [show Sseq i = exactSeqS A X₀.toSet τ i from rfl, exactSeqS_eq]
          exact homogReachSet_isBounded A X₀.isBounded_toSet _
        have htri : hausdorffDistWrt ν hν (Sseq (i + 1)) (aS (i + 1)).toSet ≤
            hausdorffDistWrt ν hν (Sseq (i + 1)) H +
              hausdorffDistWrt ν hν H (aS (i + 1)).toSet :=
          hausdorffDistWrt_triangle ν hν
            (by rw [show Sseq (i + 1) = exactSeqS A X₀.toSet τ (i + 1) from rfl,
              exactSeqS_eq]; exact homogReachSet_nonempty A X₀.nonempty_toSet _)
            hH_ne
            (by rw [show Sseq (i + 1) = exactSeqS A X₀.toSet τ (i + 1) from rfl,
              exactSeqS_eq]; exact homogReachSet_isBounded A X₀.isBounded_toSet _)
            hH_bdd
        have hterm1 : hausdorffDistWrt ν hν (Sseq (i + 1)) H ≤
            Real.exp (τ * inducedMatrixNorm ν ν A) * p i := by
          rw [show Sseq (i + 1) = exactSeqS A X₀.toSet τ (i + 1) from rfl, exactSeqS_succ]
          dsimp only [H]; rw [homogReachSet_def]
          refine (hausdorffDistWrt_image_mulVec_le ν hν ν hν _ hS_ne
            (aS i).nonempty_toSet hS_bdd (aS i).isBounded_toSet).trans ?_
          exact mul_le_mul_of_nonneg_right (inducedMatrixNorm_exp_le hν A hτ0)
            (hausdorffDistWrt_nonneg _ _ _ _)
        have hterm2 : hausdorffDistWrt ν hν H (aS (i + 1)).toSet ≤
            convC1 ν A T * M * τ ^ 2 := by
          rw [hausdorffDistWrt_comm]
          have hlem11 := homogUnderApprox_hausdorffDistWrt_le hν A (aS i) hεh
            ⟨hτ0, hτ_le_T⟩ hτA
          have hsn : setNorm ν (aS i).toSet ≤ M := by
            have hsub := approxSeqS_subset_exactSeqS hν A X₀ hτ0 hεh i
            have hbd : Bornology.IsBounded (Sseq i) := by
              rw [show Sseq i = exactSeqS A X₀.toSet τ i from rfl, exactSeqS_eq]
              exact homogReachSet_isBounded A X₀.isBounded_toSet _
            exact (setNorm_mono (aS i).nonempty_toSet hbd hsub).trans
              (setNorm_exactSeqS_le ν hν A X₀.toSet X₀.nonempty_toSet X₀.isBounded_toSet
                hT.le hN hi)
          have heq_coef : (2 * (1 - εh) + (τ * inducedMatrixNorm ν ν A) ^ 2) *
              Real.exp (T * inducedMatrixNorm ν ν A) = convC1 ν A T * τ ^ 2 := by
            rw [hεh_sub]; dsimp [convC1]; field_simp [hT.ne']
          dsimp only [aS, H]; rw [approxSeqS_succ]
          calc hausdorffDistWrt ν hν (homogUnderApprox ν A hτ0 (aS i) hεh).toSet
                (homogReachSet A (aS i).toSet τ)
              ≤ (2 * (1 - εh) + (τ * inducedMatrixNorm ν ν A) ^ 2) *
                  Real.exp (T * inducedMatrixNorm ν ν A) * setNorm ν (aS i).toSet := by
                simpa [εh] using hlem11
            _ = convC1 ν A T * τ ^ 2 * setNorm ν (aS i).toSet := by rw [heq_coef]
            _ ≤ convC1 ν A T * τ ^ 2 * M :=
                mul_le_mul_of_nonneg_left hsn (mul_nonneg (convC1_nonneg ν A T) (sq_nonneg τ))
            _ = convC1 ν A T * M * τ ^ 2 := by ring
        exact htri.trans (add_le_add hterm1 hterm2)
      · simp only [pp, hi1, ↓reduceIte]
        exact add_nonneg (mul_nonneg (Real.exp_pos _).le (by
          split_ifs <;> [exact hausdorffDistWrt_nonneg _ _ _ _; exact le_rfl]))
          (mul_nonneg (mul_nonneg (convC1_nonneg ν A T) hM_nn) (sq_nonneg τ))
    have hpp_all := linear_recurrence_zero_bound (mul_nonneg hτ0 ha_nn)
      (mul_nonneg (mul_nonneg (convC1_nonneg ν A T) hM_nn) (sq_nonneg τ)) hpp0 hpp_step
    intro i hi
    have hpi : p i ≤ (i : ℝ) * Real.exp ((i : ℝ) * (τ * inducedMatrixNorm ν ν A)) *
        (convC1 ν A T * M * τ ^ 2) := by
      simpa [pp, hi] using hpp_all i
    have hit_le : (i : ℝ) * (τ * inducedMatrixNorm ν ν A) ≤ T * inducedMatrixNorm ν ν A := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hτ0).trans_eq hNτ) ha_nn
    calc p i ≤ (N : ℝ) * Real.exp (T * inducedMatrixNorm ν ν A) *
          (convC1 ν A T * M * τ ^ 2) := hpi.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul (Nat.cast_le.mpr hi) (Real.exp_le_exp.mpr hit_le)
              (Real.exp_pos _).le (Nat.cast_nonneg N))
            (mul_nonneg (mul_nonneg (convC1_nonneg ν A T) hM_nn) (sq_nonneg τ)))
      _ = (T * Real.exp (T * inducedMatrixNorm ν ν A) * convC1 ν A T * M) * τ := by
          rw [show (N : ℝ) * Real.exp (T * inducedMatrixNorm ν ν A) *
              (convC1 ν A T * M * τ ^ 2) =
            ((N : ℝ) * τ) * Real.exp (T * inducedMatrixNorm ν ν A) *
              convC1 ν A T * M * τ by ring, hNτ]
      _ = convergenceD1 ν A T X₀.toSet * τ := rfl
  let q : ℕ → ℝ := fun i ↦ hausdorffDistWrt ν hν (Vseq i) (aV i).toSet
  have hq_bd : ∀ i ≤ N, q i ≤
      Real.exp ((i : ℝ) * (τ * inducedMatrixNorm ν ν A)) * convC3 ν A T U.toSet * τ ^ 2 := by
    let qq : ℕ → ℝ := fun i ↦ if i ≤ N then q i else 0
    have hqq0 : qq 0 ≤ convC2 ν A T U.toSet * τ ^ 2 := by
      simp only [qq, Nat.zero_le, ↓reduceIte, q, Vseq, aV, exactSeqV_zero, approxSeqV_zero]
      rw [hausdorffDistWrt_comm]
      have hlem12 := inputUnderApprox_hausdorffDistWrt_le hν A U hεu hτ_inv
        ⟨hτ0, hτ_le_T⟩ hτA
      have heq_coef : 2 * ((1 - εu) * τ + τ ^ 2 * inducedMatrixNorm ν ν A) *
          Real.exp (T * inducedMatrixNorm ν ν A) * setNorm ν U.toSet =
          convC2 ν A T U.toSet * τ ^ 2 := by
        rw [hεu_sub]; dsimp [convC2]; field_simp [hT.ne']
      exact hlem12.trans_eq heq_coef
    have hqq_step : ∀ i : ℕ, qq (i + 1) ≤
        Real.exp (τ * inducedMatrixNorm ν ν A) * qq i + convC1 ν A T * Mt * τ ^ 3 := by
      intro i
      by_cases hi1 : i + 1 ≤ N
      · have hi : i ≤ N := Nat.le_of_succ_le hi1
        simp only [qq, hi1, hi, ↓reduceIte, q]
        let H := homogReachSet A (aV i).toSet τ
        have hH_ne : H.Nonempty := homogReachSet_nonempty A (aV i).nonempty_toSet τ
        have hH_bdd : Bornology.IsBounded H :=
          homogReachSet_isBounded A (aV i).isBounded_toSet τ
        have hV_ne : (Vseq i).Nonempty := by
          rw [show Vseq i = exactSeqV A U.toSet τ i from rfl, exactSeqV_eq]
          exact (inputReachSet_nonempty A U.nonempty_toSet U.isBounded_toSet hτ0).image _
        have hV_bdd : Bornology.IsBounded (Vseq i) := by
          rw [show Vseq i = exactSeqV A U.toSet τ i from rfl, exactSeqV_eq]
          exact (NormedSpace.exp (((i : ℝ) * τ) • A)).mulVecLin.toContinuousLinearMap
            |>.lipschitzWith.isBounded_image (inputReachSet_isBounded A U.isBounded_toSet hτ0)
        have htri : hausdorffDistWrt ν hν (Vseq (i + 1)) (aV (i + 1)).toSet ≤
            hausdorffDistWrt ν hν (Vseq (i + 1)) H +
              hausdorffDistWrt ν hν H (aV (i + 1)).toSet :=
          hausdorffDistWrt_triangle ν hν
            (by rw [show Vseq (i + 1) = exactSeqV A U.toSet τ (i + 1) from rfl, exactSeqV_eq]
                exact (inputReachSet_nonempty A U.nonempty_toSet U.isBounded_toSet hτ0).image _)
            hH_ne
            (by rw [show Vseq (i + 1) = exactSeqV A U.toSet τ (i + 1) from rfl, exactSeqV_eq]
                exact (NormedSpace.exp ((((i + 1 : ℕ) : ℝ) * τ) •
                  A)).mulVecLin.toContinuousLinearMap.lipschitzWith.isBounded_image
                  (inputReachSet_isBounded A U.isBounded_toSet hτ0))
            hH_bdd
        have hterm1 : hausdorffDistWrt ν hν (Vseq (i + 1)) H ≤
            Real.exp (τ * inducedMatrixNorm ν ν A) * q i := by
          rw [show Vseq (i + 1) = exactSeqV A U.toSet τ (i + 1) from rfl, exactSeqV_succ]
          dsimp only [H]; rw [homogReachSet_def]
          refine (hausdorffDistWrt_image_mulVec_le ν hν ν hν _ hV_ne
            (aV i).nonempty_toSet hV_bdd (aV i).isBounded_toSet).trans ?_
          exact mul_le_mul_of_nonneg_right (inducedMatrixNorm_exp_le hν A hτ0)
            (hausdorffDistWrt_nonneg _ _ _ _)
        have hterm2 : hausdorffDistWrt ν hν H (aV (i + 1)).toSet ≤
            convC1 ν A T * Mt * τ ^ 3 := by
          rw [hausdorffDistWrt_comm]
          have hlem11 := homogUnderApprox_hausdorffDistWrt_le hν A (aV i) hεh
            ⟨hτ0, hτ_le_T⟩ hτA
          have hsn : setNorm ν (aV i).toSet ≤ τ * Mt := by
            have hsub := approxSeqV_subset_exactSeqV hν A U hτ_inv hεh hεu i
            rw [show Vseq i = exactSeqV A U.toSet τ i from rfl] at hV_bdd
            exact (setNorm_mono (aV i).nonempty_toSet hV_bdd hsub).trans
              ((setNorm_exactSeqV_le ν hν A U.toSet U.nonempty_toSet U.isBounded_toSet
                hT.le hN hi).trans_eq (by dsimp only [τ, Mt]; ring))
          have heq_coef : (2 * (1 - εh) + (τ * inducedMatrixNorm ν ν A) ^ 2) *
              Real.exp (T * inducedMatrixNorm ν ν A) = convC1 ν A T * τ ^ 2 := by
            rw [hεh_sub]; dsimp [convC1]; field_simp [hT.ne']
          dsimp only [aV, H]; rw [approxSeqV_succ]
          calc hausdorffDistWrt ν hν (homogUnderApprox ν A hτ0 (aV i) hεh).toSet
                (homogReachSet A (aV i).toSet τ)
              ≤ (2 * (1 - εh) + (τ * inducedMatrixNorm ν ν A) ^ 2) *
                  Real.exp (T * inducedMatrixNorm ν ν A) * setNorm ν (aV i).toSet := by
                simpa [εh] using hlem11
            _ = convC1 ν A T * τ ^ 2 * setNorm ν (aV i).toSet := by rw [heq_coef]
            _ ≤ convC1 ν A T * τ ^ 2 * (τ * Mt) :=
                mul_le_mul_of_nonneg_left hsn (mul_nonneg (convC1_nonneg ν A T) (sq_nonneg τ))
            _ = convC1 ν A T * Mt * τ ^ 3 := by ring
        exact htri.trans (add_le_add hterm1 hterm2)
      · simp only [qq, hi1, ↓reduceIte]
        exact add_nonneg (mul_nonneg (Real.exp_pos _).le (by
          split_ifs <;> [exact hausdorffDistWrt_nonneg _ _ _ _; exact le_rfl]))
          (mul_nonneg (mul_nonneg (convC1_nonneg ν A T) hMt_nn) (pow_nonneg hτ0 3))
    have hqq_all := linear_recurrence_init_bound (mul_nonneg hτ0 ha_nn)
      (mul_nonneg (mul_nonneg (convC1_nonneg ν A T) hMt_nn) (pow_nonneg hτ0 3))
      hqq0 hqq_step
    intro i hi
    have hqi : q i ≤ Real.exp ((i : ℝ) * (τ * inducedMatrixNorm ν ν A)) *
        (convC2 ν A T U.toSet * τ ^ 2 + (i : ℝ) * (convC1 ν A T * Mt * τ ^ 3)) := by
      simpa [qq, hi] using hqq_all i
    have hit_le : (i : ℝ) * τ ≤ T :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hτ0).trans_eq hNτ
    have hinner : convC2 ν A T U.toSet * τ ^ 2 + (i : ℝ) * (convC1 ν A T * Mt * τ ^ 3) ≤
        convC3 ν A T U.toSet * τ ^ 2 := by
      have h1 : (i : ℝ) * (convC1 ν A T * Mt * τ ^ 3) =
          ((i : ℝ) * τ) * convC1 ν A T * Mt * τ ^ 2 := by ring
      rw [h1]
      have hle : ((i : ℝ) * τ) * convC1 ν A T * Mt * τ ^ 2 ≤
          T * convC1 ν A T * Mt * τ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hit_le (convC1_nonneg ν A T)) hMt_nn) (sq_nonneg τ)
      dsimp [convC3]
      linarith
    calc q i ≤ Real.exp ((i : ℝ) * (τ * inducedMatrixNorm ν ν A)) *
          (convC3 ν A T U.toSet * τ ^ 2) :=
        hqi.trans (mul_le_mul_of_nonneg_left hinner (Real.exp_pos _).le)
      _ = Real.exp ((i : ℝ) * (τ * inducedMatrixNorm ν ν A)) * convC3 ν A T U.toSet * τ ^ 2 := by
        ring
  let r : ℕ → ℝ := fun i ↦ hausdorffDistWrt ν hν (Wseq i) (aW i)
  have hr_bd : ∀ i ≤ N, r i ≤ convergenceD2 ν A T U.toSet * τ := by
    let rr : ℕ → ℝ := fun i ↦ if i ≤ N then r i else 0
    let qq' : ℕ → ℝ := fun i ↦ if i ≤ N then q i else 0
    have hrr0 : rr 0 = 0 := by simp [rr, r, Wseq, aW, exactSeqW_zero, approxSeqW_zero]
    have hrr_step : ∀ i : ℕ, rr (i + 1) ≤ rr i + qq' i := by
      intro i
      by_cases hi1 : i + 1 ≤ N
      · have hi : i ≤ N := Nat.le_of_succ_le hi1
        simp only [rr, qq', hi1, hi, ↓reduceIte, r, q]
        have hW_ne : (Wseq i).Nonempty := by
          rw [show Wseq i = exactSeqW A U.toSet τ i from rfl,
            exactSeqW_eq A U.nonempty_toSet U.isBounded_toSet hτ0 i]
          exact inputReachSet_nonempty A U.nonempty_toSet U.isBounded_toSet
            (mul_nonneg (Nat.cast_nonneg i) hτ0)
        have hW_bdd : Bornology.IsBounded (Wseq i) := by
          rw [show Wseq i = exactSeqW A U.toSet τ i from rfl,
            exactSeqW_eq A U.nonempty_toSet U.isBounded_toSet hτ0 i]
          exact inputReachSet_isBounded A U.isBounded_toSet (mul_nonneg (Nat.cast_nonneg i) hτ0)
        have hV_ne : (Vseq i).Nonempty := by
          rw [show Vseq i = exactSeqV A U.toSet τ i from rfl, exactSeqV_eq]
          exact (inputReachSet_nonempty A U.nonempty_toSet U.isBounded_toSet hτ0).image _
        have hV_bdd : Bornology.IsBounded (Vseq i) := by
          rw [show Vseq i = exactSeqV A U.toSet τ i from rfl, exactSeqV_eq]
          exact (NormedSpace.exp (((i : ℝ) * τ) • A)).mulVecLin.toContinuousLinearMap
            |>.lipschitzWith.isBounded_image (inputReachSet_isBounded A U.isBounded_toSet hτ0)
        rw [show Wseq (i + 1) = exactSeqW A U.toSet τ (i + 1) from rfl, exactSeqW_succ]
        dsimp only [aW]; rw [approxSeqW_succ]
        exact hausdorffDistWrt_add_le ν hν hW_ne
          (approxSeqW_nonempty ν A U hτ_inv hεh hεu i) hV_ne (aV i).nonempty_toSet hW_bdd
          (approxSeqW_isBounded ν A U hτ_inv hεh hεu i) hV_bdd (aV i).isBounded_toSet
      · simp only [rr, qq', hi1, ↓reduceIte]
        exact add_nonneg (by split_ifs <;> [exact hausdorffDistWrt_nonneg _ _ _ _;
          exact le_rfl]) (by split_ifs <;> [exact hausdorffDistWrt_nonneg _ _ _ _; exact le_rfl])
    have hqq'_bd : ∀ j : ℕ, qq' j ≤
        Real.exp (T * inducedMatrixNorm ν ν A) * convC3 ν A T U.toSet * τ ^ 2 := by
      intro j
      by_cases hj : j ≤ N
      · simp only [qq', hj, ↓reduceIte]
        have hjt : (j : ℝ) * (τ * inducedMatrixNorm ν ν A) ≤ T * inducedMatrixNorm ν ν A := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hτ0).trans_eq hNτ) ha_nn
        exact (hq_bd j hj).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr hjt) (convC3_nonneg ν A hT.le U.toSet)) (sq_nonneg τ))
      · simp only [qq', hj, ↓reduceIte]
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (convC3_nonneg ν A hT.le U.toSet))
          (sq_nonneg τ)
    have hrr_all := sum_recurrence_bound hrr0 hrr_step hqq'_bd
    intro i hi
    have hri : r i ≤ (i : ℝ) *
        (Real.exp (T * inducedMatrixNorm ν ν A) * convC3 ν A T U.toSet * τ ^ 2) := by
      simpa [rr, hi] using hrr_all i
    calc r i ≤ (N : ℝ) *
          (Real.exp (T * inducedMatrixNorm ν ν A) * convC3 ν A T U.toSet * τ ^ 2) :=
        hri.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi)
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le (convC3_nonneg ν A hT.le U.toSet))
            (sq_nonneg τ)))
      _ = (T * Real.exp (T * inducedMatrixNorm ν ν A) * convC3 ν A T U.toSet) * τ := by
          rw [show (N : ℝ) *
              (Real.exp (T * inducedMatrixNorm ν ν A) * convC3 ν A T U.toSet * τ ^ 2) =
            ((N : ℝ) * τ) * Real.exp (T * inducedMatrixNorm ν ν A) *
              convC3 ν A T U.toSet * τ by ring, hNτ]
      _ = convergenceD2 ν A T U.toSet * τ := rfl
  have hs_bd : ∀ i ≤ N, hausdorffDistWrt ν hν (aΛ i) (reachSet A X₀.toSet U.toSet (i * τ)) ≤
      convergenceD3 ν A T X₀.toSet U.toSet * τ := by
    intro i hi
    rw [hausdorffDistWrt_comm, ← exactSeqGamma_eq A X₀.toSet U.nonempty_toSet U.isBounded_toSet
      hτ0 i]
    have hS_ne : (Sseq i).Nonempty := by
      rw [show Sseq i = exactSeqS A X₀.toSet τ i from rfl, exactSeqS_eq]
      exact homogReachSet_nonempty A X₀.nonempty_toSet _
    have hS_bdd : Bornology.IsBounded (Sseq i) := by
      rw [show Sseq i = exactSeqS A X₀.toSet τ i from rfl, exactSeqS_eq]
      exact homogReachSet_isBounded A X₀.isBounded_toSet _
    have hW_ne : (Wseq i).Nonempty := by
      rw [show Wseq i = exactSeqW A U.toSet τ i from rfl,
        exactSeqW_eq A U.nonempty_toSet U.isBounded_toSet hτ0 i]
      exact inputReachSet_nonempty A U.nonempty_toSet U.isBounded_toSet
        (mul_nonneg (Nat.cast_nonneg i) hτ0)
    have hW_bdd : Bornology.IsBounded (Wseq i) := by
      rw [show Wseq i = exactSeqW A U.toSet τ i from rfl,
        exactSeqW_eq A U.nonempty_toSet U.isBounded_toSet hτ0 i]
      exact inputReachSet_isBounded A U.isBounded_toSet (mul_nonneg (Nat.cast_nonneg i) hτ0)
    rw [exactSeqGamma_def]; dsimp only [aΛ]; rw [approxSeqLambda_def]
    have hadd := hausdorffDistWrt_add_le ν hν hS_ne
      (aS i).nonempty_toSet hW_ne (approxSeqW_nonempty ν A U hτ_inv hεh hεu i) hS_bdd
      (aS i).isBounded_toSet hW_bdd (approxSeqW_isBounded ν A U hτ_inv hεh hεu i)
    calc hausdorffDistWrt ν hν (Sseq i + Wseq i) ((aS i).toSet + aW i)
        ≤ p i + r i := hadd
      _ ≤ convergenceD1 ν A T X₀.toSet * τ + convergenceD2 ν A T U.toSet * τ :=
          add_le_add (hp_bd i hi) (hr_bd i hi)
      _ = convergenceD3 ν A T X₀.toSet U.toSet * τ := by
          rw [convergenceD3_def]; ring
  refine ⟨fun i hi ↦ ⟨?_, ?_, hs_bd i hi⟩, ?_⟩
  · rw [hausdorffDistWrt_comm, ← exactSeqS_eq A X₀.toSet τ i]; exact hp_bd i hi
  · rw [hausdorffDistWrt_comm,
      ← exactSeqW_eq A U.nonempty_toSet U.isBounded_toSet hτ0 i]; exact hr_bd i hi
  · have hidx_le : ∀ t ∈ Set.Icc 0 T, Nat.floor (t / τ) ≤ N := fun t ht ↦ by
      have hdiv_le : t / τ ≤ N := by
        rw [div_le_iff₀ hτ_pos, hNτ]; exact ht.2
      exact_mod_cast (Nat.floor_le (div_nonneg ht.1 hτ_pos.le)).trans hdiv_le
    have hunion : (⋃ i ≤ N, aΛ i) = ⋃ t ∈ Set.Icc 0 T, aΛ (Nat.floor (t / τ)) := by
      ext x; simp only [Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨i, hi, hxi⟩
        refine ⟨(i : ℝ) * τ, ⟨mul_nonneg (Nat.cast_nonneg i) hτ0,
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hτ0).trans_eq hNτ⟩, ?_⟩
        rwa [mul_div_cancel_right₀ _ hτ_pos.ne', Nat.floor_natCast]
      · rintro ⟨t, ht, hxt⟩
        exact ⟨Nat.floor (t / τ), hidx_le t ht, hxt⟩
    rw [hunion, reachTube_def, Set.biUnion_eq_iUnion, Set.biUnion_eq_iUnion]
    refine hausdorffDistWrt_iUnion_le_of_forall_le ν hν
      (mul_nonneg (convergenceD4_nonneg ν A hT.le X₀.toSet U.toSet) hτ0)
      (fun t ↦ approxSeqLambda_nonempty ν A X₀ U hτ_inv hεh hεu _)
      (fun t ↦ reachSet_nonempty A X₀.nonempty_toSet U.nonempty_toSet U.isBounded_toSet t.2.1)
      (fun t ↦ approxSeqLambda_isBounded ν A X₀ U hτ_inv hεh hεu _)
      (fun t ↦ reachSet_isBounded A X₀.isBounded_toSet U.isBounded_toSet t.2.1) ?_
    rintro ⟨t, ht⟩
    let i : ℕ := Nat.floor (t / τ)
    have hi : i ≤ N := hidx_le t ht
    have hiτ0 : 0 ≤ (i : ℝ) * τ := mul_nonneg (Nat.cast_nonneg i) hτ0
    have hΔ0 : 0 ≤ t - (i : ℝ) * τ := sub_nonneg.mpr <|
      (le_div_iff₀ hτ_pos).mp (Nat.floor_le (div_nonneg ht.1 hτ_pos.le))
    have hΔτ : t - (i : ℝ) * τ ≤ τ := by
      have hlt : t / τ < (i : ℝ) + 1 := Nat.lt_floor_add_one (t / τ)
      have hlt2 : t < ((i : ℝ) + 1) * τ := (div_lt_iff₀ hτ_pos).mp hlt
      linarith
    have hiτ_Icc : (i : ℝ) * τ ∈ Set.Icc 0 T := ⟨hiτ0,
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hτ0).trans_eq hNτ⟩
    let Δ : ℝ := t - (i : ℝ) * τ
    let Riτ := reachSet A X₀.toSet U.toSet (i * τ)
    let Rt := reachSet A X₀.toSet U.toSet t
    have hRiτ_ne : Riτ.Nonempty :=
      reachSet_nonempty A X₀.nonempty_toSet U.nonempty_toSet U.isBounded_toSet hiτ0
    have hRiτ_bdd : Bornology.IsBounded Riτ :=
      reachSet_isBounded A X₀.isBounded_toSet U.isBounded_toSet hiτ0
    have htri : hausdorffDistWrt ν hν (aΛ i) Rt ≤
        hausdorffDistWrt ν hν (aΛ i) Riτ + hausdorffDistWrt ν hν Riτ Rt :=
      hausdorffDistWrt_triangle ν hν (approxSeqLambda_nonempty ν A X₀ U hτ_inv hεh hεu i)
        hRiτ_ne (approxSeqLambda_isBounded ν A X₀ U hτ_inv hεh hεu i) hRiτ_bdd
    have hsemi : Rt = (NormedSpace.exp (Δ • A)).mulVec '' Riτ + inputReachSet A U.toSet Δ :=
      reachSet_semigroup A X₀.toSet U.isBounded_toSet hiτ0 (by linarith)
    have hRiτ_split : Riτ = (1 : Matrix n n ℝ).mulVec '' Riτ + ({0} : Set (n → ℝ)) := by
      ext y; simp [Matrix.one_mulVec]
    have hRt_dist : hausdorffDistWrt ν hν Riτ Rt ≤
        (Real.exp (T * inducedMatrixNorm ν ν A) * (setNorm ν X₀.toSet + T * setNorm ν U.toSet) *
            inducedMatrixNorm ν ν A + setNorm ν U.toSet) *
          Real.exp (T * inducedMatrixNorm ν ν A) * τ := by
      rw [hausdorffDistWrt_comm, hsemi]
      nth_rw 2 [hRiτ_split]
      have hadd := hausdorffDistWrt_add_le ν hν
        (hRiτ_ne.image _) (hRiτ_ne.image _)
        (inputReachSet_nonempty A U.nonempty_toSet U.isBounded_toSet hΔ0)
        (Set.singleton_nonempty 0)
        ((NormedSpace.exp (Δ • A)).mulVecLin.toContinuousLinearMap.lipschitzWith.isBounded_image
          hRiτ_bdd)
        ((1 : Matrix n n ℝ).mulVecLin.toContinuousLinearMap.lipschitzWith.isBounded_image
          hRiτ_bdd)
        (inputReachSet_isBounded A U.isBounded_toSet hΔ0) Bornology.isBounded_singleton
      have hK_bd : setNorm ν Riτ ≤
          Real.exp (T * inducedMatrixNorm ν ν A) * (setNorm ν X₀.toSet + T * setNorm ν U.toSet) :=
        setNorm_reachSet_le ν hν A X₀.nonempty_toSet U.nonempty_toSet X₀.isBounded_toSet
          U.isBounded_toSet hiτ_Icc
      have hΔ_le_T : Δ ≤ T := hΔτ.trans hτ_le_T
      have hexpΔ : Real.exp (Δ * inducedMatrixNorm ν ν A) ≤
          Real.exp (T * inducedMatrixNorm ν ν A) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hΔ_le_T ha_nn)
      have ha_bd : hausdorffDistWrt ν hν
          ((NormedSpace.exp (Δ • A)).mulVec '' Riτ) ((1 : Matrix n n ℝ).mulVec '' Riτ) ≤
          Real.exp (T * inducedMatrixNorm ν ν A) * (setNorm ν X₀.toSet + T * setNorm ν U.toSet) *
            inducedMatrixNorm ν ν A * Real.exp (T * inducedMatrixNorm ν ν A) * τ := by
        have hsub := hausdorffDistWrt_image_mulVec_sub_le ν hν ν hν
          (NormedSpace.exp (Δ • A)) 1 hRiτ_bdd
        have herr := inducedMatrixNorm_exp_sub_one_le hν A hΔ0
        have herr_T : inducedMatrixNorm ν ν (NormedSpace.exp (Δ • A) - 1) ≤
            τ * inducedMatrixNorm ν ν A * Real.exp (T * inducedMatrixNorm ν ν A) :=
          herr.trans (mul_le_mul (mul_le_mul_of_nonneg_right hΔτ ha_nn) hexpΔ
            (Real.exp_pos _).le (mul_nonneg hτ0 ha_nn))
        calc hausdorffDistWrt ν hν
              ((NormedSpace.exp (Δ • A)).mulVec '' Riτ) ((1 : Matrix n n ℝ).mulVec '' Riτ)
            ≤ inducedMatrixNorm ν ν (NormedSpace.exp (Δ • A) - 1) * setNorm ν Riτ := hsub
          _ ≤ (τ * inducedMatrixNorm ν ν A * Real.exp (T * inducedMatrixNorm ν ν A)) *
                (Real.exp (T * inducedMatrixNorm ν ν A) *
                  (setNorm ν X₀.toSet + T * setNorm ν U.toSet)) :=
              mul_le_mul herr_T hK_bd (setNorm_nonneg _ _) (by positivity)
          _ = Real.exp (T * inducedMatrixNorm ν ν A) *
                (setNorm ν X₀.toSet + T * setNorm ν U.toSet) *
                inducedMatrixNorm ν ν A * Real.exp (T * inducedMatrixNorm ν ν A) * τ := by ring
      have hb_bd : hausdorffDistWrt ν hν (inputReachSet A U.toSet Δ) ({0} : Set (n → ℝ)) ≤
          setNorm ν U.toSet * Real.exp (T * inducedMatrixNorm ν ν A) * τ := by
        calc hausdorffDistWrt ν hν (inputReachSet A U.toSet Δ) ({0} : Set (n → ℝ))
            ≤ setNorm ν (inputReachSet A U.toSet Δ) :=
              hausdorffDistWrt_singleton_zero_le ν hν
                (inputReachSet_nonempty A U.nonempty_toSet U.isBounded_toSet hΔ0)
                (inputReachSet_isBounded A U.isBounded_toSet hΔ0)
          _ ≤ Δ * Real.exp (Δ * inducedMatrixNorm ν ν A) * setNorm ν U.toSet :=
              setNorm_inputReachSet_le ν hν A U.nonempty_toSet U.isBounded_toSet hΔ0
          _ ≤ τ * Real.exp (T * inducedMatrixNorm ν ν A) * setNorm ν U.toSet :=
              mul_le_mul_of_nonneg_right (mul_le_mul hΔτ hexpΔ (Real.exp_pos _).le hτ0)
                (setNorm_nonneg _ _)
          _ = setNorm ν U.toSet * Real.exp (T * inducedMatrixNorm ν ν A) * τ := by ring
      exact hadd.trans ((add_le_add ha_bd hb_bd).trans_eq (by ring))
    calc hausdorffDistWrt ν hν (aΛ i) Rt
        ≤ convergenceD3 ν A T X₀.toSet U.toSet * τ +
            (Real.exp (T * inducedMatrixNorm ν ν A) *
                (setNorm ν X₀.toSet + T * setNorm ν U.toSet) *
                inducedMatrixNorm ν ν A + setNorm ν U.toSet) *
              Real.exp (T * inducedMatrixNorm ν ν A) * τ :=
          htri.trans (add_le_add (hs_bd i hi) hRt_dist)
      _ = convergenceD4 ν A T X₀.toSet U.toSet * τ := by
          rw [convergenceD4_def]; ring

end ConvergenceTheorem

/-! ### Joint non-vacuity witnesses: 2-D Double Integrator -/

section DoubleIntegratorWitnesses

/-- The input hypercube $U = [0, 1] \times [0, 1]$ represented as an `AffineUnitBall (Fin 2)`. -/
def doubleIntegratorUBall : AffineUnitBall (Fin 2) where
  dim := 2
  nonempty_dim := by norm_num
  normDom := normSeminorm ℝ (Fin 2 → ℝ)
  isDefinite_normDom := Seminorm.isDefinite_normSeminorm ℝ (Fin 2 → ℝ)
  center := ![1 / 2, 1 / 2]
  gen := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  fullRowRank := by
    rw [rank_smul_eq_of_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0), Matrix.rank_one,
      Fintype.card_fin]

/-- Definitional set equality `doubleIntegratorUBall.toSet = doubleIntegratorU`. -/
theorem doubleIntegratorUBall_toSet_eq :
    doubleIntegratorUBall.toSet = doubleIntegratorU := by
  have h_eq : doubleIntegratorUBall.toSet =
      zonotopeSet (![1 / 2, 1 / 2] : Fin 2 → ℝ)
        ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [AffineUnitBall.toSet_def, zonotopeSet_def, linftyBall_def]; rfl
  rw [h_eq]
  ext u
  rw [mem_zonotopeSet_iff, doubleIntegratorU_def]
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨b, hb, rfl⟩
    have h0 := abs_le.mp (hb 0)
    have h1 := abs_le.mp (hb 1)
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.isValue,
      zero_ne_one, not_false_eq_true, one_ne_zero, smul_eq_mul, mul_zero, zero_mul, add_zero,
      zero_add, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
    refine ⟨![2 * u 0 - 1, 2 * u 1 - 1], fun j ↦ ?_, ?_⟩
    · fin_cases j <;> dsimp <;> rw [abs_le] <;>
        [exact ⟨by linarith, by linarith⟩; exact ⟨by linarith, by linarith⟩]
    · ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Matrix.one_apply] <;> ring

/-- The unit ball $X_0 = \mathbf{B}_2^\infty$ as an `AffineUnitBall (Fin 2)` for the joint
Theorem 1 & 2 non-vacuity witness. -/
def doubleIntegratorX0Ball : AffineUnitBall (Fin 2) where
  dim := 2
  nonempty_dim := by norm_num
  normDom := normSeminorm ℝ (Fin 2 → ℝ)
  isDefinite_normDom := Seminorm.isDefinite_normSeminorm ℝ (Fin 2 → ℝ)
  center := 0
  gen := 1
  fullRowRank := by rw [Matrix.rank_one, Fintype.card_fin]

/-- The 2-D double integrator matrix has no nonzero purely imaginary eigenvalues. -/
theorem pureImaginaryEigenvalueModuli_doubleIntegratorA :
    pureImaginaryEigenvalueModuli doubleIntegratorA = ∅ := by
  ext m
  simp only [pureImaginaryEigenvalueModuli_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false, not_and, not_exists]
  intro hm μ _ hμ_norm v hv_ne hv
  have hμ_ne : μ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hμ_norm; linarith
  have h0 : (0 : ℂ) = μ * v 0 := by
    have := congrFun hv 0
    simpa [doubleIntegratorA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have h1 : v 0 = μ * v 1 := by
    have := congrFun hv 1
    simpa [doubleIntegratorA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hv0 : v 0 = 0 := (mul_eq_zero.mp h0.symm).resolve_left hμ_ne
  rw [hv0] at h1
  have hv1 : v 1 = 0 := (mul_eq_zero.mp h1.symm).resolve_left hμ_ne
  exact hv_ne (funext fun i ↦ by fin_cases i <;> [exact hv0; exact hv1])

/-- `tMaxInvertible doubleIntegratorA = ⊤`. -/
theorem tMaxInvertible_doubleIntegratorA :
    tMaxInvertible doubleIntegratorA = ⊤ :=
  tMaxInvertible_eq_top doubleIntegratorA
    (by rw [pureImaginaryEigenvalueModuli_doubleIntegratorA]; exact Set.not_nonempty_empty)

/-- Every positive time belongs to `invertibleIntegralTimes doubleIntegratorA`. -/
theorem mem_invertibleIntegralTimes_doubleIntegratorA {t : ℝ} (ht : 0 < t) :
    t ∈ invertibleIntegralTimes doubleIntegratorA :=
  mem_invertibleIntegralTimes_of_lt_tMaxInvertible doubleIntegratorA ht
    (by rw [tMaxInvertible_doubleIntegratorA]; exact WithTop.coe_lt_top t)

/-- Induced $\ell^\infty$ matrix norm of `doubleIntegratorA` equals `1`. -/
theorem inducedMatrixNorm_doubleIntegratorA :
    inducedMatrixNorm (normSeminorm ℝ (Fin 2 → ℝ)) (normSeminorm ℝ (Fin 2 → ℝ))
      doubleIntegratorA = 1 := by
  refine le_antisymm ?_ ?_
  · refine inducedMatrixNorm_le_of_mulVec_le _ _ _ zero_le_one fun x ↦ ?_
    rw [one_mul, coe_normSeminorm, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    intro i
    fin_cases i
    · simp [doubleIntegratorA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · have h0 := norm_le_pi_norm x 0
      simpa [doubleIntegratorA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  · let x : Fin 2 → ℝ := ![1, 0]
    have hx : normSeminorm ℝ (Fin 2 → ℝ) x ≤ 1 := by
      rw [coe_normSeminorm, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; fin_cases i <;> norm_num [x]
    have hAx : normSeminorm ℝ (Fin 2 → ℝ) (doubleIntegratorA *ᵥ x) = 1 := by
      have heq : doubleIntegratorA *ᵥ x = ![0, 1] := by
        ext i; fin_cases i <;>
          simp [x, doubleIntegratorA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [heq, coe_normSeminorm]
      refine le_antisymm (pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun i ↦ by
        fin_cases i <;> norm_num) ?_
      simpa using norm_le_pi_norm (![0, 1] : Fin 2 → ℝ) 1
    rw [inducedMatrixNorm_def]
    refine le_csSup ?_ ⟨x, hx, hAx.symm⟩
    refine ⟨1, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [coe_normSeminorm] at hy ⊢
    rw [pi_norm_le_iff_of_nonneg zero_le_one] at hy ⊢
    intro i; fin_cases i
    · simp [doubleIntegratorA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simpa [doubleIntegratorA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Real.norm_eq_abs] using hy 0

/-- **Joint Witness 1 (Section VI-A, Remark 2)**: for every `N ≥ 1`, step size `1 / N` lies in
`invertibleIntegralTimes doubleIntegratorA`, and `approxSeqW` at step `N` is enclosed inside the
closed-form reachable set of the 2-D double integrator with $X_0 = \{0\}$. -/
theorem doubleIntegrator_approxSeqW_subset_closedForm (ν : Seminorm ℝ (Fin 2 → ℝ))
    (hν : ν.IsDefinite) {N : ℕ} (hN : 0 < N) {εh εu : ℝ}
    (hεh : εh ∈ Set.Ico 0 1) (hεu : εu ∈ Set.Ico 0 1) :
    approxSeqW ν doubleIntegratorA doubleIntegratorUBall
        (mem_invertibleIntegralTimes_doubleIntegratorA (div_pos one_pos (Nat.cast_pos.mpr hN)))
        hεh hεu N ⊆
      {p : Fin 2 → ℝ | p 0 ∈ Set.Icc 0 1 ∧ p 0 ^ 2 / 2 ≤ p 1 ∧ p 1 ≤ p 0 - p 0 ^ 2 / 2 + 1} := by
  have hsub := approxSeqW_subset_reachSet_zero hν doubleIntegratorA doubleIntegratorUBall
    (mem_invertibleIntegralTimes_doubleIntegratorA (div_pos one_pos (Nat.cast_pos.mpr hN)))
    hεh hεu N
  have hNT : (N : ℝ) * (1 / (N : ℝ)) = 1 :=
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hN.ne')
  rw [hNT, ← doubleIntegratorX0_def, doubleIntegratorUBall_toSet_eq,
    doubleIntegratorReachSet_eq] at hsub
  exact hsub

/-- **Joint Witness 2 (Full Non-Degenerate 2-D LTI System)**: for every $N \ge 1$, the system
with $A = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$, $T = 1$, $X_0 = \mathbf{B}_2^\infty$,
$U = [0, 1]^2$, and $\nu = \|\cdot\|_\infty$ simultaneously satisfies all hypotheses and
conclusions of both Theorem 1 (`proposedMethod_underApprox`) and Theorem 2
(`proposedMethod_convergence`) with $N$-independent constants `convergenceD1/2/3/4`. -/
theorem doubleIntegrator_joint_underApprox_and_convergence {N : ℕ} (hN : 0 < N) :
    let ν := normSeminorm ℝ (Fin 2 → ℝ)
    let hν := Seminorm.isDefinite_normSeminorm ℝ (Fin 2 → ℝ)
    let τ : ℝ := 1 / N
    let εh : ℝ := 1 - 1 / (N : ℝ) ^ 2
    let εu : ℝ := 1 - 1 / (N : ℝ)
    let hτ : τ ∈ invertibleIntegralTimes doubleIntegratorA :=
      mem_invertibleIntegralTimes_doubleIntegratorA (div_pos one_pos (Nat.cast_pos.mpr hN))
    let hτ0 : 0 ≤ τ := ((mem_invertibleIntegralTimes_iff doubleIntegratorA τ).mp hτ).1
    let hεh : εh ∈ Set.Ico 0 1 := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ hN2 (by positivity)),
        sub_lt_self 1 (div_pos one_pos (by positivity))⟩
    let hεu : εu ∈ Set.Ico 0 1 := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ hN1 (by positivity)),
        sub_lt_self 1 (div_pos one_pos (by positivity))⟩
    (∀ i ≤ N,
      (approxSeqS ν doubleIntegratorA doubleIntegratorX0Ball hτ0 hεh i).toSet ⊆
        homogReachSet doubleIntegratorA doubleIntegratorX0Ball.toSet (i * τ) ∧
      approxSeqW ν doubleIntegratorA doubleIntegratorUBall hτ hεh hεu i ⊆
        inputReachSet doubleIntegratorA doubleIntegratorUBall.toSet (i * τ) ∧
      approxSeqLambda ν doubleIntegratorA doubleIntegratorX0Ball doubleIntegratorUBall
          hτ hεh hεu i ⊆
        reachSet doubleIntegratorA doubleIntegratorX0Ball.toSet doubleIntegratorUBall.toSet
          (i * τ) ∧
      hausdorffDistWrt ν hν
          (approxSeqS ν doubleIntegratorA doubleIntegratorX0Ball hτ0 hεh i).toSet
          (homogReachSet doubleIntegratorA doubleIntegratorX0Ball.toSet (i * τ)) ≤
        convergenceD1 ν doubleIntegratorA 1 doubleIntegratorX0Ball.toSet * τ ∧
      hausdorffDistWrt ν hν
          (approxSeqW ν doubleIntegratorA doubleIntegratorUBall hτ hεh hεu i)
          (inputReachSet doubleIntegratorA doubleIntegratorUBall.toSet (i * τ)) ≤
        convergenceD2 ν doubleIntegratorA 1 doubleIntegratorUBall.toSet * τ ∧
      hausdorffDistWrt ν hν
          (approxSeqLambda ν doubleIntegratorA doubleIntegratorX0Ball doubleIntegratorUBall
            hτ hεh hεu i)
          (reachSet doubleIntegratorA doubleIntegratorX0Ball.toSet doubleIntegratorUBall.toSet
            (i * τ)) ≤
        convergenceD3 ν doubleIntegratorA 1 doubleIntegratorX0Ball.toSet
          doubleIntegratorUBall.toSet * τ) ∧
    (⋃ i ≤ N, approxSeqLambda ν doubleIntegratorA doubleIntegratorX0Ball doubleIntegratorUBall
        hτ hεh hεu i) ⊆
      reachTube doubleIntegratorA doubleIntegratorX0Ball.toSet doubleIntegratorUBall.toSet
        (Set.Icc 0 1) ∧
    hausdorffDistWrt ν hν
        (⋃ i ≤ N, approxSeqLambda ν doubleIntegratorA doubleIntegratorX0Ball doubleIntegratorUBall
          hτ hεh hεu i)
        (reachTube doubleIntegratorA doubleIntegratorX0Ball.toSet doubleIntegratorUBall.toSet
          (Set.Icc 0 1)) ≤
      convergenceD4 ν doubleIntegratorA 1 doubleIntegratorX0Ball.toSet
        doubleIntegratorUBall.toSet * τ := by
  intro ν hν τ εh εu hτ hτ0 hεh hεu
  have hτA : (1 / (N : ℝ)) * inducedMatrixNorm ν ν doubleIntegratorA ≤ 1 := by
    rw [inducedMatrixNorm_doubleIntegratorA, mul_one]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact div_le_one_of_le₀ hN1 (by positivity)
  have hT1 := proposedMethod_underApprox hν doubleIntegratorA doubleIntegratorX0Ball
    doubleIntegratorUBall zero_le_one hN hτ hεh hεu
  have hT2 := proposedMethod_convergence hν doubleIntegratorA doubleIntegratorX0Ball
    doubleIntegratorUBall zero_lt_one hN hτ hτA hεh hεu
  refine ⟨fun i hi ↦ ?_, hT1.2, hT2.2⟩
  obtain ⟨hS_sub, hS_eq, _, hW_sub, hW_eq, hΛ_sub, hΛ_eq⟩ := hT1.1 i hi
  obtain ⟨hS_hd, hW_hd, hΛ_hd⟩ := hT2.1 i hi
  exact ⟨hS_eq ▸ hS_sub, hW_eq ▸ hW_sub, hΛ_eq ▸ hΛ_sub, hS_hd, hW_hd, hΛ_hd⟩

end DoubleIntegratorWitnesses

end

end Papers.arxiv_2112_13503
