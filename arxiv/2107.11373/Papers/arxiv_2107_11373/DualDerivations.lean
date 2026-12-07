/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenan Fan, Huang Fang, Michael P.
   Friedlander, "Cardinality-constrained structured data-fitting problems", arXiv:2107.11373v2
   (2021-07-23), https://arxiv.org/abs/2107.11373. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.Convex.FenchelRockafellar
public import Papers.arxiv_2107_11373.AtomIdentification
public import Papers.arxiv_2107_11373.Defs

/-!
# Strong Duality Derivations and Perspective Scalar Bounds

Appendix A and Appendix C of Fan, Fang, and
Friedlander (`arXiv:2107.11373v2`): Fenchel–Rockafellar strong duality, conjugate-gauge polar
duality, strong duality and attainment for `(P₁)`–`(D₁)`, `(P₂)`–`(D₂)`, and `(P₃)`–`(D₃)`,
repaired `(P₁)`/`(D₁)` equivalence via `w = β⁻¹ • y`, and bisection brackets on `β^*`.

## Main declarations & source correspondence (`main.tex`)
* **Appendix A, Theorem 16 & Proposition 17 (`\label{thm-fenchel}`,
  `main.tex:887–896`)**:
  `fenchel_rockafellar_strong_duality`, `not_fenchel_inf_eq_pos_inf_on_real`,
  `minkowskiGauge_eq_support_and_conjugate_polar`.
* **Appendix A (`\label{prob:dual1}`–`\label{prob:dual3}`, `main.tex:898–929`)**:
  `strong_duality₁`, `strong_duality₁_of_bddBelow`, `exists_isPrimalDualOpt₁_of_isPrimalOpt₁`,
  `strong_duality₂`, `exists_isPrimalDualOpt₂`, `sublevel_atomicGauge_ne_smul_atoms_fin_one`,
  `strong_duality₃`, `not_exists_pos_beta_attaining_dualObj₃_at_zero`.
* **Appendix C (`\label{app:bounds}`, `main.tex:1005–1035`)**:
  `dualFeas₃_iff_dualFeas₁_inv_smul`, `dualObj₃Param_eq_mul_dualObj₁_add`,
  `isPrimalDualOpt₁_inv_betaStar_of_isPrimalDualOpt₃`,
  `lam_eq_supportFun_grad_of_isPrimalDualOpt₁`, `lam_eq_supportFun_grad_of_isPrimalOpt₁`,
  `inv_betaStar_eq_supportFun_grad`, `atomicGauge_antitone_of_isPrimalOpt₁`,
  `betaStar_mem_Icc_of_primalOpt₁_brackets`, `betaStar_mem_Icc_inv_supportFun_of_brackets`,
  `not_dual3_equiv_dual1_at_betaStar`.

## Formalization Notes (`arXiv:2107.11373v2`)
* Theorem 16 (`main.tex:889`) omits `-` before `\inf_y` (`not_fenchel_inf_eq_pos_inf_on_real`).
* `main.tex:910` writes `\delta_{\tau A}` for `\delta_{\tau\mathrm{conv}(A)}`
  (`sublevel_atomicGauge_ne_smul_atoms_fin_one`); `main.tex:926, 928` writes `\min_{\beta > 0}`
  where `\inf_{\beta > 0}` is unattained at `y = 0`
  (`not_exists_pos_beta_attaining_dualObj₃_at_zero`).
* Appendix C (`main.tex:1008–1033`) substitutes `w = y / \beta` as `\sigma_A(M^* w) \le \beta`
  instead of `\beta^{-1}`, inverting `\lambda = (\beta^*)^{-1}` and `\lambda_1^{-1} \le \beta^*
  \le \lambda_2^{-1}` (`not_dual3_equiv_dual1_at_betaStar`).
-/

public section
noncomputable section
open Bornology Filter Set Topology
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2107_11373

private lemma ereal_iInf_sub_coe {ι : Sort*} (g : ι → EReal) (c : ℝ) :
    (⨅ i, g i) - (c : EReal) = ⨅ i, (g i - (c : EReal)) := by
  refine le_antisymm (le_iInf fun i ↦ EReal.sub_le_sub (iInf_le g i) le_rfl) ?_
  rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c))]
  exact le_iInf fun i ↦ (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot c))
    (.inl (EReal.coe_ne_top c))).1 (iInf_le (fun i ↦ g i - (c : EReal)) i)
private lemma add_eq_zero_of_eq_neg {p d : EReal} (hp_top : p ≠ ⊤) (hp_bot : p ≠ ⊥)
    (heq : p = -d) : p + d = 0 := by
  lift p to ℝ using ⟨hp_top, hp_bot⟩; cases d with
  | bot | top => simp at heq
  | coe s =>
    rw [← EReal.coe_neg, EReal.coe_eq_coe_iff] at heq
    rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_eq_coe_iff]; linarith
private lemma neg_sub_eq_neg_add_of_finite {a b : EReal} (ha_top : a ≠ ⊤) (ha_bot : a ≠ ⊥)
    (hb_top : b ≠ ⊤) (hb_bot : b ≠ ⊥) : -a - b = -(a + b) := by
  lift a to ℝ using ⟨ha_top, ha_bot⟩; lift b to ℝ using ⟨hb_top, hb_bot⟩
  rw [← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_neg]; congr 1; ring
private lemma iInf_add_erealIndicator_eq {X : Type*} (S : Set X) (g : X → EReal)
    (hbot : ∀ x, g x ≠ ⊥) : (⨅ x : X, (g x + TauCeti.erealIndicator S x)) = ⨅ x : S, g x.1 := by
  refine le_antisymm (le_iInf fun x ↦ (iInf_le _ x.1).trans_eq ?_) (le_iInf fun z ↦ ?_)
  · rw [TauCeti.erealIndicator_of_mem x.2, add_zero]
  · by_cases hz : z ∈ S
    · exact (iInf_le (fun x : S ↦ g x.1) ⟨z, hz⟩).trans_eq
        (by rw [TauCeti.erealIndicator_of_mem hz, add_zero])
    · rw [TauCeti.erealIndicator_of_notMem hz, EReal.add_top_of_ne_bot (hbot z)]; exact le_top
private lemma convex_epigraph_coe_of_convexOn {F : Type*} [AddCommGroup F] [Module ℝ F] {f : F → ℝ}
    (hf : ConvexOn ℝ Set.univ f) : Convex ℝ {q : F × ℝ | (f q.1 : EReal) ≤ (q.2 : EReal)} := by
  intro q₁ hq₁ q₂ hq₂ a c ha hc hac
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
    EReal.coe_le_coe_iff] at hq₁ hq₂ ⊢
  exact (hf.2 (mem_univ _) (mem_univ _) ha hc hac).trans
    (add_le_add (mul_le_mul_of_nonneg_left hq₁ ha) (mul_le_mul_of_nonneg_left hq₂ hc))
private lemma convex_epigraph_comp_sub {F : Type*} [AddCommGroup F] [Module ℝ F] {f : F → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (b : F) :
    Convex ℝ {q : F × ℝ | (f (b - q.1) : EReal) ≤ (q.2 : EReal)} := by
  refine convex_epigraph_coe_of_convexOn (f := fun w ↦ f (b - w))
    ⟨convex_univ, fun w₁ _ w₂ _ a c ha hc hac ↦ ?_⟩
  dsimp only; rw [show b - (a • w₁ + c • w₂) = a • (b - w₁) + c • (b - w₂) by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hac, one_smul]]
  exact hf.2 (mem_univ _) (mem_univ _) ha hc hac
private lemma eventually_coe_comp_sub_le {F : Type*} [NormedAddCommGroup F] {f : F → ℝ}
    (hf_cont : Continuous f) (b w₀ : F) : ∃ C : ℝ, ∀ᶠ w in 𝓝 w₀, (f (b - w) : EReal) ≤ C :=
  ⟨f (b - w₀) + 1, ((hf_cont.comp (continuous_const.sub continuous_id)).continuousAt.eventually
    (isOpen_Iio.mem_nhds (lt_add_one _))).mono fun _ hw ↦ EReal.coe_le_coe_iff.2 hw.le⟩
private lemma fenchelConjugate_comp_sub_neg_eq_dualObj₁ {F : Type*} [SeminormedAddCommGroup F]
    [InnerProductSpace ℝ F] (f : F → ℝ) (b y : F) :
    TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f (b - w) : EReal)) (-y) = dualObj₁ f b y := by
  rw [Convex.fenchelConjugate_innerₗ_comp_sub_left (fun w ↦ (f w : EReal)) b (-y), neg_neg,
    inner_neg_right, EReal.coe_neg, ← sub_eq_add_neg, ← dualObj₁_def]
private lemma exists_affine_minorant_of_convex_continuous {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {f : F → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) : ∃ (z₀ : F) (c₀ : ℝ), ∀ u : F, ⟪u, z₀⟫_ℝ - c₀ ≤ f u := by
  let f₁ : F → EReal := TauCeti.erealIndicator ({0} : Set F); let f₂ : F → EReal := fun w ↦ f w
  have hinf : (⨅ x : F, (f₁ x + f₂ (ContinuousLinearMap.id ℝ F x))) = (f 0 : EReal) := by
    refine le_antisymm ((iInf_le _ (0 : F)).trans_eq (by simp [f₁, f₂])) (le_iInf fun x ↦ ?_)
    rcases eq_or_ne x 0 with rfl | hx
    · simp [f₁, f₂]
    · rw [show f₁ x = ⊤ from TauCeti.erealIndicator_of_notMem (by simp [hx]),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  obtain ⟨_, ⟨y, _, hy₂, _⟩, -⟩ := TauCeti.fenchel_rockafellar_duality_innerₗ
    (f := f₁) (g := f₂) (ContinuousLinearMap.id ℝ F)
    (TauCeti.convex_epigraph_erealIndicator_iff.2 (convex_singleton 0))
    (convex_epigraph_coe_of_convexOn hf) (TauCeti.erealIndicator_ne_bot _)
    (fun w ↦ EReal.coe_ne_bot (f w)) ⟨0, by simp [f₁], EReal.coe_ne_top _, f 0 + 1,
      (hf_cont.continuousAt.eventually (isOpen_Iio.mem_nhds (lt_add_one (f 0)))).mono
        fun _ hw ↦ EReal.coe_le_coe_iff.2 hw.le⟩ (hinf ▸ EReal.coe_ne_bot (f 0))
  exact ⟨-y, (TauCeti.fenchelConjugate (innerₗ F) f₂ (-y)).toReal,
    fun u ↦ by linarith [TauCeti.inner_le_add_toReal_fenchelConjugate hy₂ u]⟩
private lemma real_half_sq_props :
    let q : ℝ → ℝ := fun u ↦ u ^ 2 / 2
    ConvexOn ℝ Set.univ q ∧ TauCeti.HasLipschitzGrad 1 q (fun u ↦ u) ∧ ∀ w : ℝ,
      TauCeti.fenchelConjugate (innerₗ ℝ) (fun u ↦ (q u : EReal)) w = ((w ^ 2 / 2 : ℝ) : EReal) :=
  ⟨by simpa [div_eq_inv_mul, mul_comm] using TauCeti.convexOn_half_mul_norm_sq (H := ℝ) zero_le_one,
   by simpa [div_eq_inv_mul, mul_comm] using
        TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := ℝ) zero_le_one,
   fun w ↦ by simpa [div_eq_inv_mul, mul_comm] using
        TauCeti.fenchelConjugate_half_mul_norm_sq (H := ℝ) (L := 1) zero_lt_one w⟩
private lemma pair_unit_real_support_and_gauge :
    let A : Set ℝ := {-1, 1}
    IsCompact A ∧ (0 : ℝ) ∈ convexHull ℝ A ∧ (∀ z : ℝ, Convex.supportFun A z = |z|) ∧
      (∀ z : ℝ, Convex.erealSupportFun A z = ((|z| : ℝ) : EReal)) ∧
      (∀ x : ℝ, Convex.atomicGauge A x = ((|x| : ℝ) : EReal)) := by
  set A : Set ℝ := {-1, 1}
  have hAc : IsCompact A := ((finite_singleton (1 : ℝ)).insert (-1)).isCompact
  have hAne : A.Nonempty := ⟨-1, by simp [A]⟩
  have h0 : (0 : ℝ) ∈ convexHull ℝ A := by
    simpa using convex_convexHull ℝ A (subset_convexHull ℝ A (by simp [A] : (-1 : ℝ) ∈ A))
      (subset_convexHull ℝ A (by simp [A] : (1 : ℝ) ∈ A))
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  have hrsup (z : ℝ) : Convex.supportFun A z = |z| := by
    refine le_antisymm ((Convex.supportFun_le_iff hAne hAc.isBounded).2 ?_) ?_
    · rintro a (rfl | rfl) <;> [simpa using neg_le_abs z; simpa using le_abs_self z]
    · rcases le_or_gt 0 z with hz | hz
      · simpa [abs_of_nonneg hz] using
          Convex.inner_le_supportFun hAc.isBounded (by simp [A] : (1 : ℝ) ∈ A) z
      · simpa [abs_of_neg hz] using
          Convex.inner_le_supportFun hAc.isBounded (by simp [A] : (-1 : ℝ) ∈ A) z
  have hesup (z : ℝ) : Convex.erealSupportFun A z = ((|z| : ℝ) : EReal) := by
    rw [← Convex.coe_supportFun_eq_erealSupportFun hAne hAc.isBounded z, hrsup z]
  refine ⟨hAc, h0, hrsup, hesup, fun x ↦ ?_⟩; set s : ℝ := if 0 ≤ x then 1 else -1
  have hs : s ∈ A := by by_cases h : 0 ≤ x <;> simp [s, h, A]
  have hx_eq : |x| • s = x := by
    by_cases h : 0 ≤ x <;> [simp [s, h, abs_of_nonneg h]; simp [s, h, abs_of_neg (not_le.1 h)]]
  refine le_antisymm ?_ ?_
  · rw [← hx_eq, Convex.atomicGauge_smul_of_nonneg A (abs_nonneg x) s]
    exact (mul_le_mul_of_nonneg_left (Convex.atomicGauge_le_of_mem hs)
      (EReal.coe_nonneg.2 (abs_nonneg x))).trans_eq (by rw [hx_eq, mul_one])
  · have hs_pol : s ∈ Convex.realPolar A := by
      have hs_abs : |s| = 1 := by by_cases h : 0 ≤ x <;> simp [s, h]
      rw [Convex.mem_realPolar_iff_erealSupportFun_le_one, hesup s, hs_abs, EReal.coe_one]
    have hxs : ⟪x, s⟫_ℝ = |x| := by
      by_cases h : 0 ≤ x <;> [simp [s, h, abs_of_nonneg h]; simp [s, h, abs_of_neg (not_le.1 h)]]
    have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (Convex.atomicGauge A) x s
    rw [Convex.fenchelConjugate_atomicGauge_eq_erealIndicator A,
      TauCeti.erealIndicator_of_mem hs_pol, innerₗ_apply_apply, hxs] at hfy
    exact EReal.sub_nonpos.1 hfy

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-! ### 1. Appendix A: Fenchel–Rockafellar Strong Duality and Conjugate-Gauge Duality -/

/-- **Fenchel–Rockafellar strong duality** (with repaired minus sign on the dual infimum): under
qualification at `x₀ : E`, some `yStar : F` minimizes `y ↦ f₁⋆(M† y) + f₂⋆(-y)` and
`(⨅ x, f₁ x + f₂ (M x)) = -(⨅ y, f₁⋆(M† y) + f₂⋆(-y))`. -/
theorem fenchel_rockafellar_strong_duality (M : E →L[ℝ] F) {f₁ : E → EReal} {f₂ : F → EReal}
    (hf₁ : Convex ℝ {p : E × ℝ | f₁ p.1 ≤ (p.2 : EReal)})
    (hf₂ : Convex ℝ {q : F × ℝ | f₂ q.1 ≤ (q.2 : EReal)}) (hf₁_bot : ∀ x, f₁ x ≠ ⊥)
    (hf₂_bot : ∀ w, f₂ w ≠ ⊥) (hqual : ∃ x₀ : E, f₁ x₀ ≠ ⊤ ∧ f₂ (M x₀) ≠ ⊤ ∧
      ∃ C : ℝ, ∀ᶠ w in 𝓝 (M x₀), f₂ w ≤ C) :
    ∃ yStar : F, (∀ y : F, TauCeti.fenchelConjugate (innerₗ E) f₁ (M.adjoint yStar) +
        TauCeti.fenchelConjugate (innerₗ F) f₂ (-yStar) ≤
      TauCeti.fenchelConjugate (innerₗ E) f₁ (M.adjoint y) +
        TauCeti.fenchelConjugate (innerₗ F) f₂ (-y)) ∧
      (⨅ x : E, (f₁ x + f₂ (M x))) = -(TauCeti.fenchelConjugate (innerₗ E) f₁ (M.adjoint yStar) +
        TauCeti.fenchelConjugate (innerₗ F) f₂ (-yStar)) ∧
      (⨅ x : E, (f₁ x + f₂ (M x))) = -(⨅ y : F,
        (TauCeti.fenchelConjugate (innerₗ E) f₁ (M.adjoint y) +
          TauCeti.fenchelConjugate (innerₗ F) f₂ (-y))) := by
  obtain ⟨x₀, hfx₀, hgx₀, C, hC⟩ := hqual; let P : EReal := ⨅ x : E, (f₁ x + f₂ (M x))
  let D : F → EReal := fun y ↦ TauCeti.fenchelConjugate (innerₗ E) f₁ (M.adjoint y) +
    TauCeti.fenchelConjugate (innerₗ F) f₂ (-y)
  have hadj (x : E) (y : F) :
      innerₗ E x (M.adjoint.toLinearMap y) = innerₗ F (M.toLinearMap x) y := by
    simp [innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right]
  have hwd (y : F) : -D y ≤ P := by
    have hb₁ := TauCeti.fenchelConjugate_ne_bot (innerₗ E) hfx₀ (M.adjoint y)
    have hb₂ := TauCeti.fenchelConjugate_ne_bot (innerₗ F) hgx₀ (-y)
    rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ E) f₁ (M.adjoint y)) ⊤ with ht₁ | ht₁
    · simp [D, ht₁, EReal.top_add_of_ne_bot hb₂]
    rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ F) f₂ (-y)) ⊤ with ht₂ | ht₂
    · simp [D, ht₂, EReal.add_top_of_ne_bot hb₁]
    rw [show -D y = -TauCeti.fenchelConjugate (innerₗ E) f₁ (M.adjoint y) -
        TauCeti.fenchelConjugate (innerₗ F) f₂ (-y) from
      (neg_sub_eq_neg_add_of_finite ht₁ hb₁ ht₂ hb₂).symm]
    exact TauCeti.weak_fenchel_duality_le_iInf (innerₗ E) (innerₗ F) M.toLinearMap
      M.adjoint.toLinearMap hadj hf₁_bot hf₂_bot ht₁ ht₂
  rcases eq_or_ne P ⊥ with hP_bot | hP_bot
  · have hD_top (y : F) : D y = ⊤ := EReal.neg_eq_bot_iff.1 (eq_bot_iff.2 (hP_bot ▸ hwd y))
    refine ⟨0, fun y ↦ by change D 0 ≤ D y; rw [hD_top 0, hD_top y],
      by change P = -D 0; rw [hP_bot, hD_top 0]; simp, ?_⟩
    change P = -(⨅ y, D y); rw [hP_bot, le_antisymm le_top (le_iInf fun y ↦ (hD_top y).ge)]; simp
  · obtain ⟨_, ⟨yStar, hy₁, hy₂, hgap⟩, -⟩ := TauCeti.fenchel_rockafellar_duality_innerₗ M
      hf₁ hf₂ hf₁_bot hf₂_bot ⟨x₀, hfx₀, hgx₀, C, hC⟩ hP_bot
    have hb₁ := TauCeti.fenchelConjugate_ne_bot (innerₗ E) hfx₀ (M.adjoint yStar)
    have hb₂ := TauCeti.fenchelConjugate_ne_bot (innerₗ F) hgx₀ (-yStar)
    have hP_eq : P = -D yStar := hgap.trans (neg_sub_eq_neg_add_of_finite hy₁ hb₁ hy₂ hb₂)
    have hmin (y : F) : D yStar ≤ D y := EReal.neg_le_neg_iff.1 ((hwd y).trans_eq hP_eq)
    exact ⟨yStar, hmin, hP_eq, hP_eq.trans ((le_antisymm (iInf_le D yStar) (le_iInf hmin)) ▸ rfl)⟩

/-- **1-D counterexample to the missing minus sign in Fenchel–Rockafellar duality**. -/
theorem not_fenchel_inf_eq_pos_inf_on_real :
    let M : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let f₁ : ℝ → EReal := fun x ↦ ((x ^ 2 / 2 : ℝ) : EReal)
    let f₂ : ℝ → EReal := fun w ↦ (((w - 2) ^ 2 / 2 : ℝ) : EReal)
    Convex ℝ {p : ℝ × ℝ | f₁ p.1 ≤ (p.2 : EReal)} ∧ Convex ℝ {q : ℝ × ℝ | f₂ q.1 ≤ (q.2 : EReal)} ∧
      LowerSemicontinuous f₁ ∧ LowerSemicontinuous f₂ ∧ (∀ x, f₁ x ≠ ⊥) ∧ (∀ w, f₂ w ≠ ⊥) ∧
      (0 : ℝ) ∈ interior {x : ℝ | f₁ x ≠ ⊤} ∧ M 0 ∈ interior {w : ℝ | f₂ w ≠ ⊤} ∧
      (∃ x₀ : ℝ, f₁ x₀ ≠ ⊤ ∧ f₂ (M x₀) ≠ ⊤ ∧ ∃ C : ℝ, ∀ᶠ w in 𝓝 (M x₀), f₂ w ≤ (C : EReal)) ∧
      (⨅ x : ℝ, (f₁ x + f₂ (M x))) = (1 : EReal) ∧
      (⨅ y : ℝ, (TauCeti.fenchelConjugate (innerₗ ℝ) f₁ (M.adjoint y) +
        TauCeti.fenchelConjugate (innerₗ ℝ) f₂ (-y))) = (-1 : EReal) ∧
      (⨅ x : ℝ, (f₁ x + f₂ (M x))) ≠ (⨅ y : ℝ,
        (TauCeti.fenchelConjugate (innerₗ ℝ) f₁ (M.adjoint y) +
          TauCeti.fenchelConjugate (innerₗ ℝ) f₂ (-y))) := by
  set M : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ; set g : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  set f₁ : ℝ → EReal := fun x ↦ (g x : EReal); set f₂ : ℝ → EReal := fun w ↦ (g (2 - w) : EReal)
  rw [show (fun w : ℝ ↦ (((w - 2) ^ 2 / 2 : ℝ) : EReal)) = f₂ by
    ext w; dsimp only [f₂, g]; congr 1; ring]
  obtain ⟨hg_conv, _, hconj₁⟩ := real_half_sq_props; have hg_cont : Continuous g := by continuity
  have hdom₁ : {x : ℝ | f₁ x ≠ ⊤} = Set.univ := Set.eq_univ_of_forall fun _ ↦ EReal.coe_ne_top _
  have hdom₂ : {w : ℝ | f₂ w ≠ ⊤} = Set.univ := Set.eq_univ_of_forall fun _ ↦ EReal.coe_ne_top _
  have hconj₂ (y : ℝ) : TauCeti.fenchelConjugate (innerₗ ℝ) f₂ (-y) =
      ((y ^ 2 / 2 - 2 * y : ℝ) : EReal) := by
    rw [show f₂ = fun w ↦ f₁ (2 - w) from rfl,
      Convex.fenchelConjugate_innerₗ_comp_sub_left f₁ 2 (-y), neg_neg, hconj₁ y,
      RCLike.inner_apply, conj_trivial, ← EReal.coe_add]; congr 1; ring
  have hprimal : (⨅ x : ℝ, (f₁ x + f₂ (M x))) = (1 : EReal) := by
    refine le_antisymm ((iInf_le _ (1 : ℝ)).trans_eq ?_) (le_iInf fun x ↦ ?_)
    · simp only [f₁, f₂, g, M, ContinuousLinearMap.id_apply, ← EReal.coe_add]; norm_num
    · simp only [f₁, f₂, g, M, ContinuousLinearMap.id_apply, ← EReal.coe_add]
      rw [← EReal.coe_one, EReal.coe_le_coe_iff]; nlinarith [sq_nonneg (x - 1)]
  have hadj (y : ℝ) : M.adjoint y = y := by
    rw [show M = ContinuousLinearMap.id ℝ ℝ from rfl, ContinuousLinearMap.adjoint_id]; rfl
  have hdual : (⨅ y : ℝ, (TauCeti.fenchelConjugate (innerₗ ℝ) f₁ (M.adjoint y) +
      TauCeti.fenchelConjugate (innerₗ ℝ) f₂ (-y))) = (-1 : EReal) := by
    refine le_antisymm ((iInf_le _ (1 : ℝ)).trans_eq ?_) (le_iInf fun y ↦ ?_)
    · rw [hadj 1, hconj₁ 1, hconj₂ 1, ← EReal.coe_add]; norm_num
    · rw [hadj y, hconj₁ y, hconj₂ y, ← EReal.coe_add, ← EReal.coe_one, ← EReal.coe_neg,
        EReal.coe_le_coe_iff]; nlinarith [sq_nonneg (y - 1)]
  refine ⟨convex_epigraph_coe_of_convexOn hg_conv, convex_epigraph_comp_sub hg_conv 2,
    (EReal.continuous_coe_iff.2 hg_cont).lowerSemicontinuous,
    (EReal.continuous_coe_iff.2 (hg_cont.comp (continuous_const.sub continuous_id)))
      |>.lowerSemicontinuous, fun _ ↦ EReal.coe_ne_bot _, fun _ ↦ EReal.coe_ne_bot _,
    by simp [hdom₁], by simp [hdom₂],
    ⟨0, EReal.coe_ne_top _, EReal.coe_ne_top _, eventually_coe_comp_sub_le hg_cont 2 (M 0)⟩,
    hprimal, hdual, ?_⟩
  rw [hprimal, hdual, ← EReal.coe_one, ← EReal.coe_neg, ne_eq, EReal.coe_eq_coe_iff]; norm_num

/-- **Gauge–polar conjugacy identity**: `γ_C = σ_{C^∘} = δ_{C^∘}^*` for closed convex `C ⊆ E`
containing `0`. -/
theorem minkowskiGauge_eq_support_and_conjugate_polar {C : Set E} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (h0 : (0 : E) ∈ C) :
    Convex.minkowskiGaugeEReal C = Convex.erealSupportFun (Convex.realPolar C) ∧
      Convex.minkowskiGaugeEReal C =
        TauCeti.fenchelConjugate (innerₗ E) (TauCeti.erealIndicator (Convex.realPolar C)) :=
  let h1 := Convex.minkowskiGaugeEReal_eq_erealSupportFun_realPolar hC_closed hC_conv h0
  ⟨h1, h1.trans (funext (Convex.erealSupportFun_def (Convex.realPolar C)))⟩

/-! ### 2. Appendix A: Strong Duality for `(P₁)`–`(D₁)`, `(P₂)`–`(D₂)`, and `(P₃)`–`(D₃)` -/

/-- **Strong duality for `(P₁)`–`(D₁)`**. -/
theorem strong_duality₁ {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) (b : F) {lam : ℝ} (hlam : 0 < lam)
    (hbot : (⨅ x : E, primalObj₁ A M f b lam x) ≠ ⊥) :
    ∃ yStar : F, IsDualOpt₁ A M f b lam yStar ∧
      (⨅ x : E, primalObj₁ A M f b lam x) + dualObj₁ f b yStar = 0 := by
  let f₁ : E → EReal := fun x ↦ (lam : EReal) * Convex.atomicGauge A x
  let f₂ : F → EReal := fun w ↦ (f (b - w) : EReal)
  let T : E × ℝ →ₗ[ℝ] E × ℝ := (LinearMap.fst ℝ E ℝ).prod (lam⁻¹ • LinearMap.snd ℝ E ℝ)
  have hf₁ : Convex ℝ {p : E × ℝ | f₁ p.1 ≤ (p.2 : EReal)} := by
    convert (Convex.convex_epigraph_atomicGauge A).linear_preimage T using 1; ext ⟨x, r⟩
    change (lam : EReal) * Convex.atomicGauge A x ≤ (r : EReal) ↔
      Convex.atomicGauge A x ≤ ((lam⁻¹ * r : ℝ) : EReal)
    rw [← EReal.coe_mul_le_coe_mul_iff hlam (Convex.atomicGauge A x) _, ← EReal.coe_mul,
      mul_inv_cancel_left₀ hlam.ne']
  have hf₁_bot (x : E) : f₁ x ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0)
    (mul_nonneg (EReal.coe_nonneg.2 hlam.le) (Convex.atomicGauge_nonneg A x))
  obtain ⟨yStar, hmin, hgap, -⟩ := fenchel_rockafellar_strong_duality (f₁ := f₁) (f₂ := f₂) M hf₁
    (convex_epigraph_comp_sub hf b) hf₁_bot (fun _ ↦ EReal.coe_ne_bot _)
    ⟨0, by simp [f₁], EReal.coe_ne_top _, eventually_coe_comp_sub_le hf_cont b (M 0)⟩
  rw [show (⨅ x : E, (f₁ x + f₂ (M x))) = ⨅ x : E, primalObj₁ A M f b lam x from
    iInf_congr fun x ↦ by rw [primalObj₁_def, add_comm]] at hgap
  have hD_feas {y : F} (hy : dualFeas₁ A M lam y) :
      TauCeti.fenchelConjugate (innerₗ E) f₁ (M.adjoint y) +
        TauCeti.fenchelConjugate (innerₗ F) f₂ (-y) = dualObj₁ f b y := by
    have hmem : M.adjoint y ∈ lam • Convex.realPolar A := by
      rwa [Convex.smul_realPolar_eq_setOf_erealSupportFun_le A hlam]
    rw [show f₁ = fun x ↦ (lam : EReal) * Convex.atomicGauge A x from rfl,
      Convex.fenchelConjugate_smul_atomicGauge A hlam, TauCeti.erealIndicator_of_mem hmem,
      zero_add, fenchelConjugate_comp_sub_neg_eq_dualObj₁]
  have hyStar : dualFeas₁ A M lam yStar := by
    by_contra hnot
    have hnp : M.adjoint yStar ∉ lam • Convex.realPolar A := by
      rwa [Convex.smul_realPolar_eq_setOf_erealSupportFun_le A hlam]
    rw [show f₁ = fun x ↦ (lam : EReal) * Convex.atomicGauge A x from rfl,
      Convex.fenchelConjugate_smul_atomicGauge A hlam, TauCeti.erealIndicator_of_notMem hnp,
      fenchelConjugate_comp_sub_neg_eq_dualObj₁,
      EReal.top_add_of_ne_bot (dualObj₁_ne_bot f b yStar)] at hgap
    exact hbot (by simpa using hgap)
  have htop : (⨅ x : E, primalObj₁ A M f b lam x) ≠ ⊤ := ne_top_of_le_ne_top
    (EReal.coe_ne_top (f b)) ((iInf_le (primalObj₁ A M f b lam) 0).trans_eq (by simp))
  rw [hD_feas hyStar] at hgap
  refine ⟨yStar, ⟨hyStar, fun y hy ↦ ?_⟩, add_eq_zero_of_eq_neg htop hbot hgap⟩
  have h := hmin y; rwa [hD_feas hyStar, hD_feas hy] at h

/-- **Bounded-below specialization of `strong_duality₁`**. -/
theorem strong_duality₁_of_bddBelow {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) (hbdd : BddBelow (Set.range f))
    (b : F) {lam : ℝ} (hlam : 0 < lam) :
    ∃ yStar : F, IsDualOpt₁ A M f b lam yStar ∧
      (⨅ x : E, primalObj₁ A M f b lam x) + dualObj₁ f b yStar = 0 := by
  obtain ⟨c, hc⟩ := hbdd
  refine strong_duality₁ hf hf_cont b hlam (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) ?_)
  refine le_iInf fun x ↦ ?_; rw [primalObj₁_def]
  simpa using add_le_add (EReal.coe_le_coe_iff.2 (hc ⟨b - M x, rfl⟩))
    (mul_nonneg (EReal.coe_nonneg.2 hlam.le) (Convex.atomicGauge_nonneg A x))

/-- Every `(P₁)`-optimal `xStar` (`0 < lam`) admits `yStar` with `IsPrimalDualOpt₁`. -/
theorem exists_isPrimalDualOpt₁_of_isPrimalOpt₁ {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) {b : F} {lam : ℝ} (hlam : 0 < lam)
    {xStar : E} (hx : IsPrimalOpt₁ A M f b lam xStar) :
    ∃ yStar : F, IsPrimalDualOpt₁ A M f b lam xStar yStar := by
  have hinf : (⨅ x : E, primalObj₁ A M f b lam x) = primalObj₁ A M f b lam xStar :=
    le_antisymm (iInf_le _ xStar) (le_iInf hx)
  have hbot : primalObj₁ A M f b lam xStar ≠ ⊥ := by
    rw [primalObj₁_def, ne_eq, EReal.add_eq_bot_iff]; push Not
    exact ⟨EReal.coe_ne_bot _, ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0)
      (mul_nonneg (EReal.coe_nonneg.2 hlam.le) (Convex.atomicGauge_nonneg A xStar))⟩
  obtain ⟨yStar, hopt, hgap⟩ := strong_duality₁ (A := A) (M := M) hf hf_cont b hlam (hinf ▸ hbot)
  exact ⟨yStar, hopt.1, hinf ▸ hgap⟩

/-- **Strong duality for `(P₂)`–`(D₂)`**. -/
theorem strong_duality₂ {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) (hAbd : IsBounded A) (h0 : (0 : E) ∈ convexHull ℝ A) (b : F) {τ : ℝ}
    (hτ : 0 ≤ τ) : ∃ yStar : F, IsDualOpt₂ A M f b τ yStar ∧
      (⨅ x : {x : E // primalFeas₂ A τ x}, (primalObj₂ M f b x.1 : EReal)) +
        dualObj₂ A M f b τ yStar = 0 := by
  let S : Set E := {x : E | Convex.atomicGauge A x ≤ (τ : EReal)}
  let f₁ : E → EReal := TauCeti.erealIndicator S; let f₂ : F → EReal := fun w ↦ (f (b - w) : EReal)
  have hS_conv : Convex ℝ S := by
    intro x₁ hx₁ x₂ hx₂ a c ha hc hac; rw [mem_ofPred_eq] at hx₁ hx₂ ⊢
    refine (Convex.atomicGauge_add_le A _ _).trans ?_
    rw [Convex.atomicGauge_smul_of_nonneg A ha, Convex.atomicGauge_smul_of_nonneg A hc]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx₁ (EReal.coe_nonneg.2 ha))
      (mul_le_mul_of_nonneg_left hx₂ (EReal.coe_nonneg.2 hc))).trans_eq
      (by rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← add_mul, hac, one_mul])
  obtain ⟨yStar, hmin, hgap, -⟩ := fenchel_rockafellar_strong_duality (f₁ := f₁) (f₂ := f₂) M
    (TauCeti.convex_epigraph_erealIndicator_iff.2 hS_conv) (convex_epigraph_comp_sub hf b)
    (TauCeti.erealIndicator_ne_bot S) (fun _ ↦ EReal.coe_ne_bot _)
    ⟨0, by simp [f₁, TauCeti.erealIndicator_of_mem (by simp [S, hτ] : (0 : E) ∈ S)],
      EReal.coe_ne_top _, eventually_coe_comp_sub_le hf_cont b (M 0)⟩
  have hprimal_eq : (⨅ x : E, (f₁ x + f₂ (M x))) =
      ⨅ x : {x : E // primalFeas₂ A τ x}, (primalObj₂ M f b x.1 : EReal) :=
    (iInf_congr fun _ ↦ add_comm _ _).trans (iInf_add_erealIndicator_eq S
      (fun x ↦ (primalObj₂ M f b x : EReal)) fun _ ↦ EReal.coe_ne_bot _)
  have hdual_eq (y : F) : TauCeti.fenchelConjugate (innerₗ E) f₁ (M.adjoint y) +
      TauCeti.fenchelConjugate (innerₗ F) f₂ (-y) = dualObj₂ A M f b τ y := by
    rw [show f₁ = TauCeti.erealIndicator {x : E | Convex.atomicGauge A x ≤ (τ : EReal)} from rfl,
      Convex.fenchelConjugate_erealIndicator_sublevel_atomicGauge hAbd h0 hτ,
      fenchelConjugate_comp_sub_neg_eq_dualObj₁, dualObj₁_def, dualObj₂_def, add_comm]
  rw [hprimal_eq, hdual_eq yStar] at hgap
  have htop : (⨅ x : {x : E // primalFeas₂ A τ x}, (primalObj₂ M f b x.1 : EReal)) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top (primalObj₂ M f b 0)) (iInf_le
      (fun x : {x : E // primalFeas₂ A τ x} ↦ (primalObj₂ M f b x.1 : EReal)) ⟨0, by simp [hτ]⟩)
  have hbot : (⨅ x : {x : E // primalFeas₂ A τ x}, (primalObj₂ M f b x.1 : EReal)) ≠ ⊥ := by
    obtain ⟨z₀, c₀, hmin_f⟩ := exists_affine_minorant_of_convex_continuous hf hf_cont
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hAbd; set B : ℝ := ‖b‖ + ‖M‖ * (max R 0 * τ)
    have hR' : ∀ a ∈ A, ‖a‖ ≤ max R 0 := fun a ha ↦ (hR a ha).trans (le_max_left R 0)
    refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-(B * ‖z₀‖) - c₀)) (le_iInf fun x ↦ ?_)
    rw [EReal.coe_le_coe_iff, primalObj₂_def]
    have hx_top : Convex.atomicGauge A x.1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top τ) x.2
    have hx_toReal : (Convex.atomicGauge A x.1).toReal ≤ τ := by
      have h : Convex.atomicGauge A x.1 ≤ (τ : EReal) := x.2
      rwa [← EReal.coe_toReal hx_top (Convex.atomicGauge_ne_bot A x.1), EReal.coe_le_coe_iff] at h
    have hx_norm : ‖x.1‖ ≤ max R 0 * τ := (Convex.norm_le_mul_toReal_atomicGauge hR' hx_top).trans
      (mul_le_mul_of_nonneg_left hx_toReal (le_max_right R 0))
    have hbm_norm : ‖b - M x.1‖ ≤ B := (norm_sub_le b (M x.1)).trans (add_le_add_right
      ((M.le_opNorm x.1).trans (mul_le_mul_of_nonneg_left hx_norm (norm_nonneg M))) ‖b‖)
    have habs := (abs_real_inner_le_norm (b - M x.1) z₀).trans
      (mul_le_mul_of_nonneg_right hbm_norm (norm_nonneg z₀))
    linarith [hmin_f (b - M x.1), (abs_le.1 habs).1]
  exact ⟨yStar, fun y ↦ by have h := hmin y; rwa [hdual_eq yStar, hdual_eq y] at h,
    add_eq_zero_of_eq_neg htop hbot hgap⟩

/-- **Primal–dual attainment for `(P₂)`–`(D₂)` in finite dimensions**. -/
theorem exists_isPrimalDualOpt₂ [FiniteDimensional ℝ E] {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) (hAc : IsCompact A)
    (h0 : (0 : E) ∈ convexHull ℝ A) (b : F) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ (xStar : E) (yStar : F), IsPrimalDualOpt₂ A M f b τ xStar yStar := by
  obtain ⟨xStar, hxStar, hmin⟩ := (Convex.isCompact_sublevel_atomicGauge hAc h0 τ).exists_isMinOn
    ⟨0, by simp [hτ]⟩ (hf_cont.comp (continuous_const.sub M.continuous)).continuousOn
  obtain ⟨yStar, _, hgap⟩ := strong_duality₂ hf hf_cont hAc.isBounded h0 b hτ (M := M)
  exact ⟨xStar, yStar, hxStar, (le_antisymm (iInf_le
    (fun x : {x : E // primalFeas₂ A τ x} ↦ (primalObj₂ M f b x.1 : EReal)) ⟨xStar, hxStar⟩)
    (le_iInf fun x ↦ EReal.coe_le_coe_iff.2 (hmin x.2))) ▸ hgap⟩

/-- **Nonconvex dictionary sublevel note**: `{x | atomicGauge A x ≤ τ}` need not equal `τ • A`.
-/
theorem sublevel_atomicGauge_ne_smul_atoms_fin_one :
    let A : Set ℝ := {-1, 1}
    IsCompact A ∧ (0 : ℝ) ∈ convexHull ℝ A ∧
      {x : ℝ | Convex.atomicGauge A x ≤ ((1 : ℝ) : EReal)} = Set.Icc (-1 : ℝ) 1 ∧
      {x : ℝ | Convex.atomicGauge A x ≤ ((1 : ℝ) : EReal)} ≠ (1 : ℝ) • A ∧
      TauCeti.erealIndicator {x : ℝ | Convex.atomicGauge A x ≤ ((1 : ℝ) : EReal)} ≠
        TauCeti.erealIndicator ((1 : ℝ) • A) := by
  obtain ⟨hAc, h0, _, _, hgauge⟩ := pair_unit_real_support_and_gauge; set A : Set ℝ := {-1, 1}
  have hsub : {x : ℝ | Convex.atomicGauge A x ≤ ((1 : ℝ) : EReal)} = Set.Icc (-1 : ℝ) 1 := by
    ext x; rw [mem_ofPred_eq, hgauge x, EReal.coe_le_coe_iff, abs_le]; rfl
  have hne : {x : ℝ | Convex.atomicGauge A x ≤ ((1 : ℝ) : EReal)} ≠ (1 : ℝ) • A := by
    rw [hsub, one_smul]; intro heq
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    rw [heq] at h0_mem; simp [A] at h0_mem
  refine ⟨hAc, h0, hsub, hne, fun heq ↦ EReal.zero_ne_top ?_⟩; have h0_eval := congrFun heq 0
  rwa [hsub, one_smul, TauCeti.erealIndicator_of_mem (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1),
    TauCeti.erealIndicator_of_notMem (by simp [A] : (0 : ℝ) ∉ A)] at h0_eval

/-- **Strong duality for `(P₃)`–`(D₃)`**. -/
theorem strong_duality₃ {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) (hbdd : BddBelow (Set.range f)) (b : F) {α : ℝ}
    (hslater : ∃ x₀ : E, Convex.atomicGauge A x₀ ≠ ⊤ ∧ f (b - M x₀) < α) :
    ∃ yStar : F, IsDualOpt₃ A M f b α yStar ∧
      (⨅ x : {x : E // primalFeas₃ M f b α x}, primalObj₃ A x.1) + dualObj₃ f b α yStar = 0 := by
  obtain ⟨x₀, hx₀_top, hx₀_lt⟩ := hslater; let S : Set F := {w : F | f (b - w) ≤ α}
  let f₁ : E → EReal := Convex.atomicGauge A; let f₂ : F → EReal := TauCeti.erealIndicator S
  have hS_conv : Convex ℝ S := by
    intro w₁ hw₁ w₂ hw₂ a c ha hc hac; rw [mem_ofPred_eq] at hw₁ hw₂ ⊢
    rw [show b - (a • w₁ + c • w₂) = a • (b - w₁) + c • (b - w₂) by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hac, one_smul]]
    exact (hf.2 (mem_univ _) (mem_univ _) ha hc hac).trans ((add_le_add
      (mul_le_mul_of_nonneg_left hw₁ ha) (mul_le_mul_of_nonneg_left hw₂ hc)).trans_eq
      (by rw [← add_mul, hac, one_mul]))
  have hMx₀ : M x₀ ∈ S := hx₀_lt.le
  have hopen : IsOpen {w : F | f (b - w) < α} :=
    isOpen_lt (hf_cont.comp (continuous_const.sub continuous_id)) continuous_const
  obtain ⟨yStar, hmin, hgap, -⟩ := fenchel_rockafellar_strong_duality (f₁ := f₁) (f₂ := f₂) M
    (Convex.convex_epigraph_atomicGauge A) (TauCeti.convex_epigraph_erealIndicator_iff.2 hS_conv)
    (Convex.atomicGauge_ne_bot A) (TauCeti.erealIndicator_ne_bot S)
    ⟨x₀, hx₀_top, by rw [show f₂ (M x₀) = 0 from TauCeti.erealIndicator_of_mem hMx₀]; simp, 0,
      Filter.Eventually.mono (hopen.mem_nhds hx₀_lt) fun w hw ↦ by
        rw [show f₂ w = 0 from TauCeti.erealIndicator_of_mem (show w ∈ S from le_of_lt hw)]; simp⟩
  have hprimal_eq : (⨅ x : E, (f₁ x + f₂ (M x))) =
      ⨅ x : {x : E // primalFeas₃ M f b α x}, primalObj₃ A x.1 := by
    refine (iInf_congr fun x ↦ ?_).trans (iInf_add_erealIndicator_eq
      {x : E | primalFeas₃ M f b α x} (primalObj₃ A) (Convex.atomicGauge_ne_bot A))
    by_cases hx : primalFeas₃ M f b α x
    · rw [primalObj₃_def, show f₂ (M x) = 0 from TauCeti.erealIndicator_of_mem hx,
        TauCeti.erealIndicator_of_mem hx]
    · rw [primalObj₃_def, show f₂ (M x) = ⊤ from TauCeti.erealIndicator_of_notMem hx,
        TauCeti.erealIndicator_of_notMem hx]
  have hf₂_conj (y : F) : TauCeti.fenchelConjugate (innerₗ F) f₂ (-y) = dualObj₃ f b α y := by
    rw [show f₂ = TauCeti.erealIndicator {w : F | f (b - w) ≤ α} from rfl,
      Convex.fenchelConjugate_erealIndicator_sub_sublevel_of_bddBelow hf hbdd
        ⟨b - M x₀, hx₀_lt⟩ b (-y), neg_neg, inner_neg_right, EReal.coe_neg, ← sub_eq_add_neg,
      ereal_iInf_sub_coe, dualObj₃_def]; rfl
  have hd_ne_bot (y : F) : dualObj₃ f b α y ≠ ⊥ := hf₂_conj y ▸ TauCeti.fenchelConjugate_ne_bot
    (innerₗ F) (by rw [show f₂ (M x₀) = 0 from TauCeti.erealIndicator_of_mem hMx₀]; simp) (-y)
  have hD_feas {y : F} (hy : dualFeas₃ A M y) : TauCeti.fenchelConjugate (innerₗ E) f₁
      (M.adjoint y) + TauCeti.fenchelConjugate (innerₗ F) f₂ (-y) = dualObj₃ f b α y := by
    rw [show f₁ = Convex.atomicGauge A from rfl,
      Convex.fenchelConjugate_atomicGauge_eq_erealIndicator A,
      TauCeti.erealIndicator_of_mem (Convex.mem_realPolar_iff_erealSupportFun_le_one.2 hy),
      zero_add, hf₂_conj y]
  have htop : (⨅ x : {x : E // primalFeas₃ M f b α x}, primalObj₃ A x.1) ≠ ⊤ := ne_top_of_le_ne_top
    hx₀_top (iInf_le (fun x : {x : E // primalFeas₃ M f b α x} ↦ primalObj₃ A x.1) ⟨x₀, hx₀_lt.le⟩)
  have hbot : (⨅ x : {x : E // primalFeas₃ M f b α x}, primalObj₃ A x.1) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (le_iInf fun x ↦ Convex.atomicGauge_nonneg A x.1)
  rw [hprimal_eq] at hgap; have hyStar_feas : dualFeas₃ A M yStar := by
    by_contra hnot
    rw [show f₁ = Convex.atomicGauge A from rfl,
      Convex.fenchelConjugate_atomicGauge_eq_erealIndicator A, TauCeti.erealIndicator_of_notMem
        (fun h ↦ hnot (Convex.mem_realPolar_iff_erealSupportFun_le_one.1 h)),
      hf₂_conj yStar, EReal.top_add_of_ne_bot (hd_ne_bot yStar)] at hgap
    exact hbot (by simpa using hgap)
  rw [hD_feas hyStar_feas] at hgap
  exact ⟨yStar, ⟨hyStar_feas, fun y hy ↦ by have h := hmin y; rwa [hD_feas hyStar_feas, hD_feas hy]
    at h⟩, add_eq_zero_of_eq_neg htop hbot hgap⟩

/-- **Non-attainment of `inf_{β > 0}` in `(D₃)` at `y = 0`**. -/
theorem not_exists_pos_beta_attaining_dualObj₃_at_zero :
    let A : Set ℝ := {-1, 1}; let M : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let f : ℝ → ℝ := fun w ↦ w ^ 2 / 2
    IsDualOpt₃ A M f 0 (2⁻¹) 0 ∧ dualObj₃ f 0 (2⁻¹) 0 = 0 ∧ (∀ β : ℝ, 0 < β →
      dualObj₃Param f 0 (2⁻¹) 0 β = ((β / 2 : ℝ) : EReal) ∧ 0 < dualObj₃Param f 0 (2⁻¹) 0 β) ∧
      ¬ ∃ β : ℝ, 0 < β ∧ dualObj₃Param f 0 (2⁻¹) 0 β = dualObj₃ f 0 (2⁻¹) 0 := by
  set A : Set ℝ := {-1, 1}; set M : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  set f : ℝ → ℝ := fun w ↦ w ^ 2 / 2; obtain ⟨_, _, hconj⟩ := real_half_sq_props
  obtain ⟨_, _, _, hesup, _⟩ := pair_unit_real_support_and_gauge
  have hconj0 : TauCeti.fenchelConjugate (innerₗ ℝ) (fun w ↦ (f w : EReal)) 0 = 0 := by
    rw [hconj 0, show (0 : ℝ) ^ 2 / 2 = 0 by norm_num, EReal.coe_zero]
  have hparam (β : ℝ) : dualObj₃Param f 0 (2⁻¹) 0 β = ((β / 2 : ℝ) : EReal) := by
    rw [dualObj₃Param_def, smul_zero, hconj0, zero_add, inner_zero_left, EReal.coe_zero, sub_zero,
      ← EReal.coe_mul, div_eq_mul_inv]
  have hd0 : dualObj₃ f 0 (2⁻¹) 0 = 0 := by
    rw [dualObj₃_def]; refine le_antisymm ?_ (le_iInf fun β ↦ ?_)
    · refine EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_; rw [EReal.coe_pos] at hr
      refine (iInf_le (fun b : {β : ℝ // 0 < β} ↦ dualObj₃Param f 0 (2⁻¹) 0 b.1) ⟨r, hr⟩).trans ?_
      rw [hparam r, EReal.coe_le_coe_iff]; linarith
    · rw [hparam β.1]; exact EReal.coe_nonneg.2 (half_pos β.2).le
  have hfeas0 : dualFeas₃ A M 0 := by
    rw [dualFeas₃_iff, map_zero, hesup 0, abs_zero, EReal.coe_zero]; exact zero_le_one
  have hopt0 : IsDualOpt₃ A M f 0 (2⁻¹) 0 := ⟨hfeas0, fun y hy ↦ by
    have hwd := weak_duality₃ (A := A) (show primalFeas₃ M f 0 (2⁻¹) 0 by simp [f]) hy
    rwa [primalObj₃_def, Convex.atomicGauge_zero, zero_add, ← hd0] at hwd⟩
  refine ⟨hopt0, hd0, fun β hβ ↦ ⟨hparam β, by rw [hparam β, EReal.coe_pos]; positivity⟩, ?_⟩
  rintro ⟨β, hβ, heq⟩; rw [hparam β, hd0, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at heq; linarith

/-! ### 3. Appendix C: Repaired `w = β⁻¹ • y` Equivalence and Bounds on `β^*` -/
/-- **Repaired `(D₃)`–`(D₁)` feasibility equivalence**. -/
theorem dualFeas₃_iff_dualFeas₁_inv_smul {A : Set E} {M : E →L[ℝ] F} {y : F} {β : ℝ} (hβ : 0 < β) :
    dualFeas₃ A M y ↔ dualFeas₁ A M β⁻¹ (β⁻¹ • y) := by
  rw [dualFeas₃_iff, dualFeas₁_iff, map_smul,
    Convex.erealSupportFun_smul_right_of_pos A (inv_pos.2 hβ) (M.adjoint y)]
  conv_rhs => rhs; rw [show ((β⁻¹ : ℝ) : EReal) = ((β⁻¹ : ℝ) : EReal) * 1 by rw [mul_one]]
  exact (EReal.coe_mul_le_coe_mul_iff (inv_pos.2 hβ) _ 1).symm

omit [CompleteSpace F] in
/-- **Parametric `(D₃)`–`(D₁)` objective factorization**. -/
theorem dualObj₃Param_eq_mul_dualObj₁_add (f : F → ℝ) (b : F) (α : ℝ) (y : F) {β : ℝ}
    (hβ : 0 < β) : dualObj₃Param f b α y β = (β : EReal) * (dualObj₁ f b (β⁻¹ • y) + α) := by
  rw [dualObj₃Param_def, dualObj₁_def]
  have hc_bot := TauCeti.fenchelConjugate_coe_ne_bot f (β⁻¹ • y)
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) (β⁻¹ • y)) ⊤ with
      hc_top | hc_top
  · simp [hc_top, EReal.coe_mul_top_of_pos hβ]
  · rw [← EReal.coe_toReal hc_top hc_bot, real_inner_smul_right, ← EReal.coe_add, ← EReal.coe_mul,
      ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_mul]
    congr 1; field_simp [hβ.ne']; ring

/-- **Repaired `(P₃)`/`(D₃)` to `(P₁)`/`(D₁)` primal–dual equivalence**. -/
theorem isPrimalDualOpt₁_inv_betaStar_of_isPrimalDualOpt₃ {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ}
    {b : F} {α : ℝ} {xStar : E} {yStar : F} {betaStar : ℝ}
    (hOpt : IsPrimalDualOpt₃ A M f b α xStar yStar betaStar) :
    IsPrimalDualOpt₁ A M f b betaStar⁻¹ xStar (betaStar⁻¹ • yStar) ∧ f (b - M xStar) = α := by
  have hβ : 0 < betaStar := hOpt.2.2.1; set wStar : F := betaStar⁻¹ • yStar
  have hw_feas : dualFeas₁ A M betaStar⁻¹ wStar := (dualFeas₃_iff_dualFeas₁_inv_smul hβ).1 hOpt.2.1
  set g₀ : ℝ := (Convex.atomicGauge A xStar).toReal; have hgap := hOpt.2.2.2
  have hg₀ : (g₀ : EReal) = Convex.atomicGauge A xStar :=
    EReal.coe_toReal hOpt.primalObj₃_ne_top (Convex.atomicGauge_ne_bot A xStar)
  rw [primalObj₃_def, ← hg₀, dualObj₃Param_eq_mul_dualObj₁_add f b α yStar hβ] at hgap
  have hd₁_top : dualObj₁ f b wStar ≠ ⊤ := fun htop ↦ EReal.top_ne_zero <| by
    rwa [htop, EReal.top_add_coe, EReal.coe_mul_top_of_pos hβ, EReal.coe_add_top] at hgap
  set d₁ : ℝ := (dualObj₁ f b wStar).toReal
  have hd₁ : (d₁ : EReal) = dualObj₁ f b wStar :=
    EReal.coe_toReal hd₁_top (dualObj₁_ne_bot f b wStar)
  rw [← hd₁, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_zero,
    EReal.coe_eq_coe_iff] at hgap
  have hwd := weak_duality₁ (f := f) (b := b) (inv_pos.2 hβ) xStar hw_feas
  rw [primalObj₁_def, ← hg₀, ← hd₁, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
    ← EReal.coe_zero, EReal.coe_le_coe_iff] at hwd
  have hmul := mul_le_mul_of_nonneg_left hwd hβ.le
  rw [mul_zero, mul_add, mul_add, mul_inv_cancel_left₀ hβ.ne'] at hmul
  have hf_eq : f (b - M xStar) = α :=
    le_antisymm hOpt.1 (le_of_mul_le_mul_left (by linarith [hOpt.1]) hβ)
  refine ⟨⟨hw_feas, ?_⟩, hf_eq⟩
  rw [primalObj₁_def, ← hg₀, ← hd₁, hf_eq, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
    ← EReal.coe_zero, EReal.coe_eq_coe_iff]
  exact (mul_eq_zero.1 (by rw [mul_add, mul_add, mul_inv_cancel_left₀ hβ.ne']; linarith :
    betaStar * (α + betaStar⁻¹ * g₀ + d₁) = 0)).resolve_left hβ.ne'

/-- **Active gradient support-function identity for `(P₁)`–`(D₁)`**. -/
theorem lam_eq_supportFun_grad_of_isPrimalDualOpt₁ {A : Set E} {M : E →L[ℝ] F} {L : ℝ}
    {f : F → ℝ} {g : F → F} (hf : ConvexOn ℝ Set.univ f) (hLip : TauCeti.HasLipschitzGrad L f g)
    {b : F} {lam : ℝ} (hlam : 0 < lam) (hAbd : IsBounded A) {xStar : E} {yStar : F}
    (hOpt : IsPrimalDualOpt₁ A M f b lam xStar yStar) (hx0 : xStar ≠ 0) :
    yStar = g (b - M xStar) ∧ lam = Convex.supportFun A (M.adjoint (g (b - M xStar))) := by
  have hx_top : Convex.atomicGauge A xStar ≠ ⊤ := fun htop ↦ hOpt.primalObj₁_ne_top <| by
    rw [primalObj₁_def, htop, EReal.coe_mul_top_of_pos hlam, EReal.coe_add_top]
  have hf_top : TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) yStar ≠ ⊤ := by
    intro htop; apply hOpt.dualObj₁_ne_top; rw [dualObj₁_def, htop, EReal.top_sub_coe]
  set g₀ : ℝ := (Convex.atomicGauge A xStar).toReal; have hgap := hOpt.2
  have hg₀ : (g₀ : EReal) = Convex.atomicGauge A xStar :=
    EReal.coe_toReal hx_top (Convex.atomicGauge_ne_bot A xStar)
  have hpol : M.adjoint yStar ∈ lam • Convex.realPolar A := by
    rw [Convex.smul_realPolar_eq_setOf_erealSupportFun_le A hlam]; exact hOpt.1
  have hgauge_fy := TauCeti.sub_le_fenchelConjugate (innerₗ E)
    (fun z ↦ (lam : EReal) * Convex.atomicGauge A z) xStar (M.adjoint yStar)
  rw [Convex.fenchelConjugate_smul_atomicGauge A hlam, TauCeti.erealIndicator_of_mem hpol,
    innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right, ← hg₀, ← EReal.coe_mul]
    at hgauge_fy
  have hinner_le : ⟪M xStar, yStar⟫_ℝ ≤ lam * g₀ :=
    EReal.coe_le_coe_iff.1 (EReal.sub_nonpos.1 hgauge_fy)
  rw [primalObj₁_def, ← hg₀, dualObj₁_def, ← TauCeti.coe_toReal_fenchelConjugate_coe hf_top,
    ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_zero,
    EReal.coe_eq_coe_iff] at hgap
  have hsub : yStar ∈ TauCeti.subdifferential (innerₗ F) (fun w ↦ (f w : EReal)) (b - M xStar) := by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro w
    have hw := TauCeti.inner_le_add_toReal_fenchelConjugate hf_top w
    rw [innerₗ_apply_apply, inner_sub_left, inner_sub_left]; linarith
  have hy_eq : yStar = g (b - M xStar) :=
    (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hf
      (hLip.hasFDerivAt (b - M xStar))).1 hsub
  have hsup_eq := erealSupportFun_adjoint_eq_lam_of_isPrimalDualOpt₁ hlam hAbd hOpt hx0
  have hAne : A.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty.1 hemp, Convex.erealSupportFun_empty] at hsup_eq
    exact EReal.coe_ne_bot lam hsup_eq.symm
  rw [← Convex.coe_supportFun_eq_erealSupportFun hAne hAbd, hy_eq, EReal.coe_eq_coe_iff]
    at hsup_eq; exact ⟨hy_eq, hsup_eq.symm⟩

/-- **Primal-only active gradient support-function identity**. -/
theorem lam_eq_supportFun_grad_of_isPrimalOpt₁ {A : Set E} {M : E →L[ℝ] F} {L : ℝ}
    {f : F → ℝ} {g : F → F} (hf : ConvexOn ℝ Set.univ f) (hLip : TauCeti.HasLipschitzGrad L f g)
    {b : F} {lam : ℝ} (hlam : 0 < lam) (hAbd : IsBounded A) {xStar : E}
    (hx : IsPrimalOpt₁ A M f b lam xStar) (hx0 : xStar ≠ 0) :
    lam = Convex.supportFun A (M.adjoint (g (b - M xStar))) := by
  obtain ⟨yStar, hOpt⟩ := exists_isPrimalDualOpt₁_of_isPrimalOpt₁ hf
    (continuous_iff_continuousAt.2 fun u ↦ (hLip.hasFDerivAt u).continuousAt) hlam hx
  exact (lam_eq_supportFun_grad_of_isPrimalDualOpt₁ hf hLip hlam hAbd hOpt hx0).2

/-- **Repaired `β^*` support-function formula**. -/
theorem inv_betaStar_eq_supportFun_grad {A : Set E} {M : E →L[ℝ] F} {L : ℝ}
    {f : F → ℝ} {g : F → F} (hf : ConvexOn ℝ Set.univ f) (hLip : TauCeti.HasLipschitzGrad L f g)
    (hAbd : IsBounded A) {b : F} {α : ℝ} {xStar : E} {yStar : F} {betaStar : ℝ}
    (hOpt : IsPrimalDualOpt₃ A M f b α xStar yStar betaStar) (hx0 : xStar ≠ 0) :
    betaStar⁻¹ = Convex.supportFun A (M.adjoint (g (b - M xStar))) ∧
      betaStar = (Convex.supportFun A (M.adjoint (g (b - M xStar))))⁻¹ := by
  have hinv := (lam_eq_supportFun_grad_of_isPrimalDualOpt₁ hf hLip (inv_pos.2 hOpt.2.2.1) hAbd
    (isPrimalDualOpt₁_inv_betaStar_of_isPrimalDualOpt₃ hOpt).1 hx0).2
  exact ⟨hinv, by rw [← hinv, inv_inv]⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- **Antitonicity of `atomicGauge A` in `(P₁)`** (`0 < lam₂ < lam₁`). -/
theorem atomicGauge_antitone_of_isPrimalOpt₁ {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {lam₁ lam₂ : ℝ} (hlam₂ : 0 < lam₂) (hlt : lam₂ < lam₁) {x₁ x₂ : E}
    (h₁ : IsPrimalOpt₁ A M f b lam₁ x₁) (h₂ : IsPrimalOpt₁ A M f b lam₂ x₂) :
    Convex.atomicGauge A x₁ ≤ Convex.atomicGauge A x₂ := by
  have hfin {lam : ℝ} (hl : 0 < lam) {x : E} (hx : IsPrimalOpt₁ A M f b lam x) :
      Convex.atomicGauge A x ≠ ⊤ := fun htop ↦ by
    have hle := hx 0; rw [primalObj₁_def, primalObj₁_def, htop, EReal.coe_mul_top_of_pos hl,
      EReal.coe_add_top, Convex.atomicGauge_zero, mul_zero, add_zero] at hle
    exact EReal.coe_ne_top _ (top_le_iff.1 hle)
  have ht₁ := hfin (hlam₂.trans hlt) h₁; have ht₂ := hfin hlam₂ h₂
  rw [← EReal.coe_toReal ht₁ (Convex.atomicGauge_ne_bot A x₁),
    ← EReal.coe_toReal ht₂ (Convex.atomicGauge_ne_bot A x₂), EReal.coe_le_coe_iff]
  have ineq₁ := h₁ x₂; have ineq₂ := h₂ x₁
  rw [primalObj₁_def, primalObj₁_def, ← EReal.coe_toReal ht₁ (Convex.atomicGauge_ne_bot A x₁),
    ← EReal.coe_toReal ht₂ (Convex.atomicGauge_ne_bot A x₂), ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at ineq₁ ineq₂
  have hdiff : (lam₁ - lam₂) * (Convex.atomicGauge A x₁).toReal ≤
      (lam₁ - lam₂) * (Convex.atomicGauge A x₂).toReal := by linarith
  exact le_of_mul_le_mul_left hdiff (sub_pos.2 hlt)

/-- **Repaired level-set bisection brackets on `β^*`**. -/
theorem betaStar_mem_Icc_of_primalOpt₁_brackets {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {α : ℝ} {xStar : E} {yStar : F} {betaStar : ℝ}
    (hOpt : IsPrimalDualOpt₃ A M f b α xStar yStar betaStar) {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) {x₁ x₂ : E} (h₁ : IsPrimalOpt₁ A M f b lam₁ x₁)
    (h₂ : IsPrimalOpt₁ A M f b lam₂ x₂) (hg₁ : Convex.atomicGauge A x₁ < Convex.atomicGauge A xStar)
    (hg₂ : Convex.atomicGauge A xStar < Convex.atomicGauge A x₂) :
    lam₂ ≤ betaStar⁻¹ ∧ betaStar⁻¹ ≤ lam₁ ∧ betaStar ∈ Set.Icc lam₁⁻¹ lam₂⁻¹ := by
  have hβ : 0 < betaStar := hOpt.2.2.1; have hOptStar : IsPrimalOpt₁ A M f b betaStar⁻¹ xStar :=
    (isPrimalDualOpt₁_inv_betaStar_of_isPrimalDualOpt₃ hOpt).1.isPrimalOpt₁ (inv_pos.2 hβ)
  have hle₁ : betaStar⁻¹ ≤ lam₁ := by
    by_contra! hlt; exact hg₁.not_ge (atomicGauge_antitone_of_isPrimalOpt₁ hlam₁ hlt hOptStar h₁)
  have hle₂ : lam₂ ≤ betaStar⁻¹ := by
    by_contra! hlt
    exact hg₂.not_ge (atomicGauge_antitone_of_isPrimalOpt₁ (inv_pos.2 hβ) hlt h₂ hOptStar)
  exact ⟨hle₂, hle₁, by simpa using inv_anti₀ (inv_pos.2 hβ) hle₁,
    by simpa using inv_anti₀ hlam₂ hle₂⟩

/-- **Gradient support-function form of the repaired `β^*` brackets**. -/
theorem betaStar_mem_Icc_inv_supportFun_of_brackets {A : Set E} {M : E →L[ℝ] F} {L : ℝ}
    {f : F → ℝ} {g : F → F} (hf : ConvexOn ℝ Set.univ f) (hLip : TauCeti.HasLipschitzGrad L f g)
    (hAbd : IsBounded A) {b : F} {α : ℝ} {xStar : E} {yStar : F} {betaStar : ℝ}
    (hOpt : IsPrimalDualOpt₃ A M f b α xStar yStar betaStar) {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) {x₁ x₂ : E} (h₁ : IsPrimalOpt₁ A M f b lam₁ x₁)
    (h₂ : IsPrimalOpt₁ A M f b lam₂ x₂) (hx₁ : x₁ ≠ 0)
    (hg₁ : Convex.atomicGauge A x₁ < Convex.atomicGauge A xStar)
    (hg₂ : Convex.atomicGauge A xStar < Convex.atomicGauge A x₂) :
    betaStar ∈ Set.Icc (Convex.supportFun A (M.adjoint (g (b - M x₁))))⁻¹
      (Convex.supportFun A (M.adjoint (g (b - M x₂))))⁻¹ := by
  have hx₂ : x₂ ≠ 0 := fun h ↦ by
    subst h; exact ((Convex.atomicGauge_nonneg A xStar).trans_lt (by simpa using hg₂)).false
  obtain ⟨_, _, hmem⟩ := betaStar_mem_Icc_of_primalOpt₁_brackets hOpt hlam₁ hlam₂ h₁ h₂ hg₁ hg₂
  rwa [lam_eq_supportFun_grad_of_isPrimalOpt₁ hf hLip hlam₁ hAbd h₁ hx₁,
    lam_eq_supportFun_grad_of_isPrimalOpt₁ hf hLip hlam₂ hAbd h₂ hx₂] at hmem

/-- **1-D counterexample refuting `lam = β^*` in the reciprocal scaling step**. -/
theorem not_dual3_equiv_dual1_at_betaStar :
    let A : Set ℝ := {-1, 1}; let M : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let f : ℝ → ℝ := fun u ↦ u ^ 2 / 2; let g : ℝ → ℝ := fun u ↦ u
    IsCompact A ∧ (0 : ℝ) ∈ convexHull ℝ A ∧ ConvexOn ℝ Set.univ f ∧
      TauCeti.HasLipschitzGrad 1 f g ∧ IsPrimalDualOpt₃ A M f 6 2 4 1 (2⁻¹) ∧
      ¬ dualFeas₁ A M (2⁻¹) ((2⁻¹ : ℝ)⁻¹ • (1 : ℝ)) ∧ ¬ IsPrimalOpt₁ A M f 6 (2⁻¹) 4 ∧
      Convex.supportFun A (M.adjoint (g ((6 : ℝ) - 4))) = 2 ∧
      Convex.supportFun A (M.adjoint (g ((6 : ℝ) - 4))) ≠ (2⁻¹ : ℝ) ∧
      (2⁻¹ : ℝ) = (Convex.supportFun A (M.adjoint (g ((6 : ℝ) - 4))))⁻¹ ∧
      IsPrimalDualOpt₁ A M f 6 ((2⁻¹ : ℝ)⁻¹) 4 (((2⁻¹ : ℝ)⁻¹) • (1 : ℝ)) := by
  set A : Set ℝ := {-1, 1}; set M : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  set f : ℝ → ℝ := fun u ↦ u ^ 2 / 2; set g : ℝ → ℝ := fun u ↦ u
  obtain ⟨hAc, h0, hrsup, hesup, hgauge⟩ := pair_unit_real_support_and_gauge
  obtain ⟨hf_conv, hf_lip, hconj⟩ := real_half_sq_props
  have hadj (y : ℝ) : M.adjoint y = y := by
    rw [show M = ContinuousLinearMap.id ℝ ℝ from rfl, ContinuousLinearMap.adjoint_id]; rfl
  have hOpt₃ : IsPrimalDualOpt₃ A M f 6 2 4 1 (2⁻¹) := by
    refine ⟨by simp only [primalFeas₃_def, M, ContinuousLinearMap.id_apply, f]; norm_num,
      by rw [dualFeas₃_iff, hadj 1, hesup 1, abs_one, EReal.coe_one], by norm_num, ?_⟩
    rw [primalObj₃_def, hgauge 4, dualObj₃Param_def, show (2⁻¹ : ℝ)⁻¹ • (1 : ℝ) = 2 by norm_num,
      hconj 2]
    simp only [RCLike.inner_apply, conj_trivial, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_sub]
    rw [← EReal.coe_zero, EReal.coe_eq_coe_iff]; norm_num
  have hnot_feas₁ : ¬ dualFeas₁ A M (2⁻¹) ((2⁻¹ : ℝ)⁻¹ • (1 : ℝ)) := by
    rw [dualFeas₁_iff, show (2⁻¹ : ℝ)⁻¹ • (1 : ℝ) = 2 by norm_num, hadj 2, hesup 2,
      EReal.coe_le_coe_iff]; norm_num
  have hnot_opt₁ : ¬ IsPrimalOpt₁ A M f 6 (2⁻¹) 4 := fun hopt ↦ by
    have hle := hopt 5; rw [primalObj₁_def, primalObj₁_def, hgauge 4, hgauge 5] at hle
    simp only [M, ContinuousLinearMap.id_apply, f] at hle
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle; norm_num at hle
  have hsup_grad : Convex.supportFun A (M.adjoint (g ((6 : ℝ) - 4))) = 2 := by
    rw [hadj _, show g ((6 : ℝ) - 4) = 2 by simp [g]; norm_num, hrsup 2]; norm_num
  exact ⟨hAc, h0, hf_conv, hf_lip, hOpt₃, hnot_feas₁, hnot_opt₁, hsup_grad,
    by rw [hsup_grad]; norm_num, by rw [hsup_grad],
    (isPrimalDualOpt₁_inv_betaStar_of_isPrimalDualOpt₃ hOpt₃).1⟩

end Papers.arxiv_2107_11373

end
end
