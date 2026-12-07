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

public import PaperLib.Analysis.Convex.ConjugateSmoothness
public import Papers.arxiv_2107_11373.Defs

/-!
# Conjugate Strong Convexity and Atom-Identification Rules

Formalization of conjugate strong convexity, dual quadratic growth bounds, exact optimal
atomic-support identification, and generalized approximate atom-identification rules for the three
convex relaxations `(P₁)`–`(D₁)`, `(P₂)`–`(D₂)`, and `(P₃)`–`(D₃)`.

## Main declarations

* **Conjugate strong convexity and quadratic growth**:
  `Papers.arxiv_2107_11373.strongConvexOn_fenchelConjugate_of_hasLipschitzGrad`,
  `Papers.arxiv_2107_11373.norm_sub_le_sqrt_dualGap₁`,
  `Papers.arxiv_2107_11373.norm_sub_le_sqrt_dualGap₂`,
  `Papers.arxiv_2107_11373.norm_sub_le_sqrt_dualGap₃Param`,
  `Papers.arxiv_2107_11373.dualObj₃Param_sub_ge_of_isPrimalDualOpt₃`,
  `Papers.arxiv_2107_11373.norm_sub_le_of_dualObj₃Param_gap`,
  `Papers.arxiv_2107_11373.norm_sub_le_of_dualObj₃_gap`.
* **Exact optimal atom identification**:
  `Papers.arxiv_2107_11373.subset_exposedAtoms_of_isPrimalDualOpt₁`,
  `Papers.arxiv_2107_11373.subset_exposedAtoms_of_isPrimalDualOpt₂`,
  `Papers.arxiv_2107_11373.subset_exposedAtoms_of_isPrimalDualOpt₃`.
* **Lipschitz approximate atom-identification bounds**:
  `Papers.arxiv_2107_11373.exposedAtoms_subset_approxExposedAtoms_of_norm_sub`,
  `Papers.arxiv_2107_11373.exposedAtoms_subset_approxExposedAtoms_of_erealSupportFun_le`.
* **Generalized atom identification**:
  `Papers.arxiv_2107_11373.erealSupportFun_adjoint_eq_lam_of_isPrimalDualOpt₁`,
  `Papers.arxiv_2107_11373.exposedAtoms_subset_approxExposedAtoms_epsTol₁_of_ne_zero`,
  `Papers.arxiv_2107_11373.subset_approxExposedAtoms_epsTol₁`,
  `Papers.arxiv_2107_11373.exposedAtoms_subset_approxExposedAtoms_epsTol₂`,
  `Papers.arxiv_2107_11373.subset_approxExposedAtoms_epsTol₂`,
  `Papers.arxiv_2107_11373.exposedAtoms_subset_approxExposedAtoms_epsTol₃`,
  `Papers.arxiv_2107_11373.subset_approxExposedAtoms_epsTol₃`, and
  `Papers.arxiv_2107_11373.not_exposedAtoms_subset_approxExposedAtoms_epsTol₁_at_zero`.

## Source correspondence

Read against `main.tex` (`arXiv:2107.11373v2`):
* Appendix B, Lemma 18:
  `Papers.arxiv_2107_11373.strongConvexOn_fenchelConjugate_of_hasLipschitzGrad`.
* Section 5, Theorem 4 (`\label{thm:opt_supp_id}`, `\eqref{eq:1exact}`):
  `Papers.arxiv_2107_11373.subset_exposedAtoms_of_isPrimalDualOpt₁`,
  `Papers.arxiv_2107_11373.subset_exposedAtoms_of_isPrimalDualOpt₂`,
  `Papers.arxiv_2107_11373.subset_exposedAtoms_of_isPrimalDualOpt₃`.
* Section 5, Theorem 5(a)–(c) and Appendix B:
  `Papers.arxiv_2107_11373.norm_sub_le_sqrt_dualGap₁`,
  `Papers.arxiv_2107_11373.norm_sub_le_sqrt_dualGap₂`,
  `Papers.arxiv_2107_11373.norm_sub_le_sqrt_dualGap₃Param`,
  `Papers.arxiv_2107_11373.subset_approxExposedAtoms_epsTol₁`,
  `Papers.arxiv_2107_11373.subset_approxExposedAtoms_epsTol₂`,
  `Papers.arxiv_2107_11373.subset_approxExposedAtoms_epsTol₃`.

## Formalization Notes

* In `arXiv:2107.11373v2`, the statement of `\label{thm:p1}` holds unconditionally
  (`Papers.arxiv_2107_11373.subset_approxExposedAtoms_epsTol₁`) because `\suppa(0) = \emptyset`.
  However, the intermediate claims in the Appendix B proof (`main.tex:952, 959`) that
  `\sigma\As(M^* y_1^*) = \lambda` and `\Escr\As(M^* y_1^*) \subseteq \Escr\As(M^* y_1, \epsilon_1)`
  require `x_1^* ≠ 0`
  (`Papers.arxiv_2107_11373.erealSupportFun_adjoint_eq_lam_of_isPrimalDualOpt₁`,
  `Papers.arxiv_2107_11373.exposedAtoms_subset_approxExposedAtoms_epsTol₁_of_ne_zero`) and do
  not hold when `x_1^* = 0`
  (`Papers.arxiv_2107_11373.not_exposedAtoms_subset_approxExposedAtoms_epsTol₁_at_zero`).
-/

@[expose] public section

noncomputable section

open Bornology Filter Set Topology
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2107_11373

/-! ### Private Helpers -/

section PrivateHelpers

private lemma ereal_toReal_sub {a b : EReal} (haTop : a ≠ ⊤) (haBot : a ≠ ⊥)
    (hbTop : b ≠ ⊤) (hbBot : b ≠ ⊥) : (a - b).toReal = a.toReal - b.toReal := by
  conv_lhs => rw [← EReal.coe_toReal haTop haBot, ← EReal.coe_toReal hbTop hbBot,
    ← EReal.coe_sub, EReal.toReal_coe]

private lemma ereal_eq_coe_of_le_of_add_eq_zero {r : ℝ} {a b : EReal}
    (ha : (r : EReal) ≤ a) (hb : ((-r : ℝ) : EReal) ≤ b) (hab : a + b = 0) :
    a = (r : EReal) ∧ b = ((-r : ℝ) : EReal) := by
  have haBot : a ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot r) ha
  have hbBot : b ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-r)) hb
  have haTop : a ≠ ⊤ := by
    rintro rfl
    rw [EReal.top_add_of_ne_bot hbBot] at hab
    exact EReal.top_ne_zero hab
  have hbTop : b ≠ ⊤ := by
    rintro rfl
    rw [EReal.add_top_of_ne_bot haBot] at hab
    exact EReal.top_ne_zero hab
  rw [← EReal.coe_toReal haTop haBot, ← EReal.coe_toReal hbTop hbBot, ← EReal.coe_add,
    ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hab
  rw [← EReal.coe_toReal haTop haBot, EReal.coe_le_coe_iff] at ha
  rw [← EReal.coe_toReal hbTop hbBot, EReal.coe_le_coe_iff] at hb
  have hsa : a.toReal = r := by linarith
  have hsb : b.toReal = -r := by linarith
  exact ⟨by rw [← EReal.coe_toReal haTop haBot, hsa],
    by rw [← EReal.coe_toReal hbTop hbBot, hsb]⟩

private lemma norm_sub_le_sqrt_of_half_mul_sq_le {F : Type*} [SeminormedAddCommGroup F]
    {m : ℝ} (hm : 0 < m) {x y : F} {gap : ℝ} (h : m / 2 * ‖x - y‖ ^ 2 ≤ gap) :
    ‖x - y‖ ≤ Real.sqrt ((2 / m) * gap) := by
  have hsq : ‖x - y‖ ^ 2 ≤ (2 / m) * gap := by
    have hmul := mul_le_mul_of_nonneg_left h (div_pos two_pos hm).le
    refine hmul.trans_eq' ?_
    field_simp [hm.ne']
  calc ‖x - y‖ = Real.sqrt (‖x - y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((2 / m) * gap) := Real.sqrt_le_sqrt hsq

private lemma isAtomicSupport_zero_eq_empty {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A S : Set E} (hS : Convex.IsAtomicSupport A 0 S) : S = ∅ := by
  rw [Convex.isAtomicSupport_iff] at hS
  obtain ⟨hSA, _, c, hc, hsupp, _, hgauge⟩ := hS
  rw [Convex.atomicGauge_zero, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hgauge
  have hc0 : ∀ a ∈ c.support, c a = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hc a).1 hgauge
  ext a
  simp only [mem_empty_iff_false, iff_false]
  intro haS
  have hpos : 0 < c ⟨a, hSA haS⟩ := (hsupp ⟨a, hSA haS⟩).1 haS
  exact hpos.ne' (hc0 ⟨a, hSA haS⟩ (Finsupp.mem_support_iff.2 hpos.ne'))

private lemma dualObj₁_ne_top_iff {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : F → ℝ) (b y : F) :
    dualObj₁ f b y ≠ ⊤ ↔
      TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) y ≠ ⊤ := by
  rw [dualObj₁_def, sub_eq_add_neg, ← EReal.coe_neg]
  exact ⟨fun h htop ↦ h (by rw [htop, EReal.top_add_coe]),
    fun h ↦ EReal.add_ne_top h (EReal.coe_ne_top _)⟩

private lemma dualObj₁_toReal {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : F → ℝ} (b : F) {y : F}
    (hy : TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) y ≠ ⊤) :
    (dualObj₁ f b y).toReal =
      (TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) y).toReal - ⟪b, y⟫_ℝ := by
  rw [dualObj₁_def, ← TauCeti.coe_toReal_fenchelConjugate_coe hy, ← EReal.coe_sub]
  exact EReal.toReal_coe _

private lemma strongConvexOn_toReal_fenchelConjugate_sub_inner {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {L : ℝ} {f : F → ℝ} {g : F → F} (hL : 0 < L)
    (hf : ConvexOn ℝ Set.univ f) (hLip : TauCeti.HasLipschitzGrad L f g) (b : F) {D : Set F}
    (hD_conv : Convex ℝ D)
    (hD_sub : D ⊆ {w : F | TauCeti.fenchelConjugate (innerₗ F) (fun u ↦ (f u : EReal)) w ≠ ⊤}) :
    StrongConvexOn D (1 / L) (fun w : F ↦
      (TauCeti.fenchelConjugate (innerₗ F) (fun u ↦ (f u : EReal)) w).toReal - ⟪b, w⟫_ℝ) := by
  have hsc := TauCeti.strongConvexOn_toReal_fenchelConjugate_of_hasLipschitzGrad hL hf hLip
  refine ⟨hD_conv, fun y₁ hy₁ y₂ hy₂ u v hu hv huv ↦ ?_⟩
  have hineq := hsc.2 (hD_sub hy₁) (hD_sub hy₂) hu hv huv
  simp only [smul_eq_mul] at hineq ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  linarith

private lemma convex_setOf_erealSupportFun_adjoint_le {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (A : Set E) (M : E →L[ℝ] F) (r : ℝ) :
    Convex ℝ {w : F | Convex.erealSupportFun A (M.adjoint w) ≤ (r : EReal)} := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hw₁ hw₂ ⊢
  have hcomb := Convex.convex_epigraph_erealSupportFun A (x := (M.adjoint w₁, r))
    (y := (M.adjoint w₂, r)) hw₁ hw₂ ha hb hab
  change Convex.erealSupportFun A (a • M.adjoint w₁ + b • M.adjoint w₂) ≤
    ((a * r + b * r : ℝ) : EReal) at hcomb
  rw [← add_mul, hab, one_mul, ← map_smul, ← map_smul, ← map_add] at hcomb
  exact hcomb

private lemma dualObj₂_ne_top_iff {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {A : Set E} (hAne : A.Nonempty) (hAbd : IsBounded A) (M : E →L[ℝ] F) (f : F → ℝ) (b : F)
    (τ : ℝ) (y : F) :
    dualObj₂ A M f b τ y ≠ ⊤ ↔
      TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) y ≠ ⊤ := by
  rw [dualObj₂_def, ← Convex.coe_supportFun_eq_erealSupportFun hAne hAbd, ← EReal.coe_mul,
    ← dualObj₁_def, ← dualObj₁_ne_top_iff f b y]
  exact ⟨fun h htop ↦ h (by rw [htop, EReal.top_add_coe]),
    fun h ↦ EReal.add_ne_top h (EReal.coe_ne_top _)⟩

private lemma dualObj₂_toReal {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {A : Set E} (hAne : A.Nonempty) (hAbd : IsBounded A) (M : E →L[ℝ] F) {f : F → ℝ} (b : F)
    (τ : ℝ) {y : F}
    (hy : TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) y ≠ ⊤) :
    (dualObj₂ A M f b τ y).toReal =
      (TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) y).toReal - ⟪b, y⟫_ℝ +
        τ * Convex.supportFun A (M.adjoint y) := by
  rw [dualObj₂_def, ← Convex.coe_supportFun_eq_erealSupportFun hAne hAbd, ← EReal.coe_mul,
    ← TauCeti.coe_toReal_fenchelConjugate_coe hy, ← EReal.coe_sub, ← EReal.coe_add]
  exact EReal.toReal_coe _

private lemma convexOn_supportFun_adjoint {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {A : Set E} (hAne : A.Nonempty) (hAbd : IsBounded A) (M : E →L[ℝ] F) :
    ConvexOn ℝ Set.univ (fun w : F ↦ Convex.supportFun A (M.adjoint w)) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [Convex.supportFun_le_iff hAne hAbd]
  intro x hx
  rw [map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Convex.inner_le_supportFun hAbd hx (M.adjoint y₁)) ha)
    (mul_le_mul_of_nonneg_left (Convex.inner_le_supportFun hAbd hx (M.adjoint y₂)) hb)

private lemma dualObj₃Param_ne_top_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (f : F → ℝ) (b : F) (α : ℝ) (y : F) {β : ℝ} (hβ : 0 < β) :
    dualObj₃Param f b α y β ≠ ⊤ ↔
      TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) (β⁻¹ • y) ≠ ⊤ := by
  rw [dualObj₃Param_def, sub_eq_add_neg, ← EReal.coe_neg]
  constructor
  · intro h htop
    rw [htop, EReal.top_add_coe, EReal.coe_mul_top_of_pos hβ, EReal.top_add_coe] at h
    exact h rfl
  · intro htop
    rw [← TauCeti.coe_toReal_fenchelConjugate_coe htop, ← EReal.coe_add, ← EReal.coe_mul,
      ← EReal.coe_add]
    exact EReal.coe_ne_top _

private lemma dualObj₃Param_toReal {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : F → ℝ} (b : F) (α : ℝ) {y : F} {β : ℝ}
    (hy : TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) (β⁻¹ • y) ≠ ⊤) :
    (dualObj₃Param f b α y β).toReal =
      β * ((TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) (β⁻¹ • y)).toReal + α) -
        ⟪b, y⟫_ℝ := by
  rw [dualObj₃Param_def, ← TauCeti.coe_toReal_fenchelConjugate_coe hy, ← EReal.coe_add,
    ← EReal.coe_mul, ← EReal.coe_sub]
  exact EReal.toReal_coe _

private lemma inner_le_sum_mul_supportFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : Set E} (hAbd : IsBounded A) {x : E} {c : A →₀ ℝ}
    (hc : ∀ a, 0 ≤ c a) (hsum : c.sum (fun a r ↦ r • (a : E)) = x) (z : E) :
    ⟪x, z⟫_ℝ ≤ (c.sum fun _ r ↦ r) * Convex.supportFun A z := by
  rw [← hsum, Finsupp.sum_inner]
  calc ∑ a ∈ c.support, ⟪c a • (a : E), z⟫_ℝ
      = ∑ a ∈ c.support, c a * ⟪(a : E), z⟫_ℝ :=
          Finset.sum_congr rfl fun _ _ ↦ real_inner_smul_left _ _ _
    _ ≤ ∑ a ∈ c.support, c a * Convex.supportFun A z := Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (Convex.inner_le_supportFun hAbd a.2 z) (hc a)
    _ = (c.sum fun _ r ↦ r) * Convex.supportFun A z := (Finset.sum_mul _ _ _).symm

private lemma inner_le_toReal_atomicGauge_mul_supportFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : Set E} (hAbd : IsBounded A) {x : E}
    (hx : Convex.atomicGauge A x ≠ ⊤) (z : E) :
    ⟪x, z⟫_ℝ ≤ (Convex.atomicGauge A x).toReal * Convex.supportFun A z := by
  set g : ℝ := (Convex.atomicGauge A x).toReal
  set s : ℝ := Convex.supportFun A z
  have hg_coe : (g : EReal) = Convex.atomicGauge A x :=
    EReal.coe_toReal hx (Convex.atomicGauge_ne_bot A x)
  rcases le_or_gt 0 s with hs0 | hs_neg
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ : ℝ := ε / (s + 1)
    have hlt : Convex.atomicGauge A x < ((g + δ : ℝ) : EReal) := by
      rw [← hg_coe, EReal.coe_lt_coe_iff]
      exact lt_add_of_pos_right g (div_pos hε (by linarith))
    rw [Convex.atomicGauge_def] at hlt
    obtain ⟨_, ⟨c, hc, hsum, rfl⟩, hu⟩ := sInf_lt_iff.1 hlt
    rw [EReal.coe_lt_coe_iff] at hu
    have hinner := inner_le_sum_mul_supportFun hAbd hc hsum z
    have hδs : δ * s ≤ ε := by
      dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith [hε.le]
    nlinarith [mul_le_mul_of_nonneg_right hu.le hs0]
  · have hlt : Convex.atomicGauge A x < ((g + 1 : ℝ) : EReal) := by
      rw [← hg_coe, EReal.coe_lt_coe_iff]; linarith
    rw [Convex.atomicGauge_def] at hlt
    obtain ⟨_, ⟨c, hc, hsum, rfl⟩, -⟩ := sInf_lt_iff.1 hlt
    have hge : g ≤ c.sum fun _ r ↦ r := by
      rw [← EReal.coe_le_coe_iff, hg_coe]
      exact Convex.atomicGauge_le_of_finsupp hc hsum
    exact (inner_le_sum_mul_supportFun hAbd hc hsum z).trans
      (mul_le_mul_of_nonpos_right hge hs_neg.le)

private lemma pos_toReal_atomicGauge_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : Set E} (hAbd : IsBounded A) {x : E}
    (hx_top : Convex.atomicGauge A x ≠ ⊤) (hx0 : x ≠ 0) :
    0 < (Convex.atomicGauge A x).toReal := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hAbd
  have hnorm := Convex.norm_le_mul_toReal_atomicGauge hR hx_top
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hnn : 0 ≤ (Convex.atomicGauge A x).toReal :=
    EReal.toReal_nonneg (Convex.atomicGauge_nonneg A x)
  rcases hnn.eq_or_lt with h0 | hpos
  · exfalso; rw [← h0, mul_zero] at hnorm; linarith
  · exact hpos

private lemma nonempty_of_atomicGauge_ne_top_of_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Set E} {x : E} (hx_top : Convex.atomicGauge A x ≠ ⊤) (hx0 : x ≠ 0) : A.Nonempty := by
  by_contra hnot
  rw [not_nonempty_iff_eq_empty] at hnot
  subst hnot
  refine hx_top (top_le_iff.1 (le_sInf fun _ ⟨_, _, hsum, _⟩ ↦ ?_))
  exfalso
  apply hx0
  rw [← hsum]
  exact Finset.sum_eq_zero fun a _ ↦ False.elim a.2

private lemma inner_adjoint_le_smul_atomicGauge' {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {A : Set E} {M : E →L[ℝ] F} {lam : ℝ} (hlam : 0 < lam) {y : F}
    (hy : dualFeas₁ A M lam y) (x : E) :
    (⟪M x, y⟫_ℝ : EReal) ≤ (lam : EReal) * Convex.atomicGauge A x := by
  have hpol : M.adjoint y ∈ lam • Convex.realPolar A := by
    rw [Convex.smul_realPolar_eq_setOf_erealSupportFun_le A hlam]; exact hy
  have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ E)
    (fun z ↦ (lam : EReal) * Convex.atomicGauge A z) x (M.adjoint y)
  rw [Convex.fenchelConjugate_smul_atomicGauge A hlam, TauCeti.erealIndicator_of_mem hpol,
    innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right] at hfy
  exact EReal.sub_nonpos.1 hfy

private lemma inner_adjoint_le_atomicGauge' {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {A : Set E} {M : E →L[ℝ] F} {y : F} (hy : dualFeas₃ A M y) (x : E) :
    (⟪M x, y⟫_ℝ : EReal) ≤ Convex.atomicGauge A x := by
  have hpol : M.adjoint y ∈ Convex.realPolar A :=
    Convex.mem_realPolar_iff_erealSupportFun_le_one.2 hy
  have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ E) (Convex.atomicGauge A) x (M.adjoint y)
  rw [Convex.fenchelConjugate_atomicGauge_eq_erealIndicator A, TauCeti.erealIndicator_of_mem hpol,
    innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right] at hfy
  exact EReal.sub_nonpos.1 hfy

private lemma exposedAtoms_smul_of_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Set E) {t : ℝ} (ht : 0 < t) (z : E) :
    Convex.exposedAtoms A (t • z) = Convex.exposedAtoms A z := by
  ext a
  simp only [Convex.mem_exposedAtoms_iff, real_inner_smul_right,
    Convex.erealSupportFun_smul_right_of_pos A ht z]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ le_antisymm ?_ ?_, fun h ↦ by rw [EReal.coe_mul, h]⟩
  · rw [← EReal.coe_mul_le_coe_mul_iff ht, ← EReal.coe_mul, h]
  · rw [← EReal.coe_mul_le_coe_mul_iff ht, ← EReal.coe_mul, h]

end PrivateHelpers

/-! ### 1. Conjugate Strong Convexity and Quadratic Growth Bounds -/

section ConjugateStrongConvexity

section ConjugateLemma

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Conjugate strong convexity of `L`-smooth convex functions**: if `f : F → ℝ` is globally
convex and has `L`-Lipschitz gradient `g` (`0 < L`), then `y ↦ (f⋆ y).toReal` is
`(1 / L)`-strongly convex on the effective domain `{y | f⋆ y ≠ ⊤}`. -/
theorem strongConvexOn_fenchelConjugate_of_hasLipschitzGrad {L : ℝ} {f : F → ℝ} {g : F → F}
    (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f) (hLip : TauCeti.HasLipschitzGrad L f g) :
    StrongConvexOn
      {y : F | TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) y ≠ ⊤} (1 / L)
      (fun y ↦ (TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) y).toReal) :=
  TauCeti.strongConvexOn_toReal_fenchelConjugate_of_hasLipschitzGrad hL hf hLip

end ConjugateLemma

section QuadraticGrowth

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Quadratic growth for dual problem `(D₁)`**: if `f : F → ℝ` is globally convex with
`L`-Lipschitz gradient (`0 < L`) and `yStar` is `(D₁)`-optimal with finite dual objective, then
every `(D₁)`-feasible `y` with `dualObj₁ f b y ≠ ⊤` satisfies
`‖y - yStar‖ ≤ Real.sqrt (2 * L * (dualObj₁ f b y - dualObj₁ f b yStar).toReal)`. -/
theorem norm_sub_le_sqrt_dualGap₁ {A : Set E} {M : E →L[ℝ] F} {L : ℝ} {f : F → ℝ} {g : F → F}
    (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f) (hLip : TauCeti.HasLipschitzGrad L f g)
    {b : F} {lam : ℝ} {yStar : F} (hOpt : IsDualOpt₁ A M f b lam yStar)
    (hyStar_top : dualObj₁ f b yStar ≠ ⊤) {y : F} (hy : dualFeas₁ A M lam y)
    (hy_top : dualObj₁ f b y ≠ ⊤) :
    ‖y - yStar‖ ≤ Real.sqrt (2 * L * (dualObj₁ f b y - dualObj₁ f b yStar).toReal) := by
  let D : Set F := {w : F | dualFeas₁ A M lam w ∧
    TauCeti.fenchelConjugate (innerₗ F) (fun u ↦ (f u : EReal)) w ≠ ⊤}
  have hD_conv : Convex ℝ D :=
    (convex_setOf_erealSupportFun_adjoint_le A M lam).inter
      (TauCeti.convex_setOf_fenchelConjugate_coe_ne_top f)
  have hsc := strongConvexOn_toReal_fenchelConjugate_sub_inner hL hf hLip b hD_conv
    (fun _ hw ↦ hw.2)
  have hyStar_mem : yStar ∈ D := ⟨hOpt.1, (dualObj₁_ne_top_iff f b yStar).1 hyStar_top⟩
  have hy_mem : y ∈ D := ⟨hy, (dualObj₁_ne_top_iff f b y).1 hy_top⟩
  have hmin : IsMinOn (fun w : F ↦
      (TauCeti.fenchelConjugate (innerₗ F) (fun u ↦ (f u : EReal)) w).toReal - ⟪b, w⟫_ℝ)
      D yStar := fun w hw ↦ by
    change (TauCeti.fenchelConjugate (innerₗ F) (fun u ↦ (f u : EReal)) yStar).toReal -
        ⟪b, yStar⟫_ℝ ≤
      (TauCeti.fenchelConjugate (innerₗ F) (fun u ↦ (f u : EReal)) w).toReal - ⟪b, w⟫_ℝ
    rw [← dualObj₁_toReal b hyStar_mem.2, ← dualObj₁_toReal b hw.2]
    have hle := hOpt.2 w hw.1
    rw [← EReal.coe_toReal hyStar_top (dualObj₁_ne_bot f b yStar),
      ← EReal.coe_toReal ((dualObj₁_ne_top_iff f b w).2 hw.2) (dualObj₁_ne_bot f b w),
      EReal.coe_le_coe_iff] at hle
    exact hle
  have hquad := hsc.half_mul_norm_sub_sq_le_of_isMinOn hyStar_mem hmin hy_mem
  rw [← dualObj₁_toReal b hy_mem.2, ← dualObj₁_toReal b hyStar_mem.2,
    ← ereal_toReal_sub hy_top (dualObj₁_ne_bot f b y) hyStar_top
      (dualObj₁_ne_bot f b yStar)] at hquad
  simpa only [one_div, inv_inv, div_inv_eq_mul] using
    norm_sub_le_sqrt_of_half_mul_sq_le (one_div_pos.2 hL) hquad

/-- **Quadratic growth for dual problem `(D₂)`**: for nonempty bounded `A`, `0 ≤ τ`, globally
convex `L`-smooth `f` (`0 < L`), and `(D₂)`-optimal `yStar` with finite objective, every `y` with
`dualObj₂ A M f b τ y ≠ ⊤` satisfies
`‖y - yStar‖ ≤ Real.sqrt (2 * L * (dualObj₂ A M f b τ y - dualObj₂ A M f b τ yStar).toReal)`. -/
theorem norm_sub_le_sqrt_dualGap₂ {A : Set E} {M : E →L[ℝ] F} {L : ℝ} {f : F → ℝ} {g : F → F}
    (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f) (hLip : TauCeti.HasLipschitzGrad L f g)
    (hAne : A.Nonempty) (hAbd : IsBounded A) {b : F} {τ : ℝ} (hτ : 0 ≤ τ) {yStar : F}
    (hOpt : IsDualOpt₂ A M f b τ yStar) (hyStar_top : dualObj₂ A M f b τ yStar ≠ ⊤) {y : F}
    (hy_top : dualObj₂ A M f b τ y ≠ ⊤) :
    ‖y - yStar‖ ≤ Real.sqrt (2 * L * (dualObj₂ A M f b τ y - dualObj₂ A M f b τ yStar).toReal) := by
  let D : Set F := {w : F | TauCeti.fenchelConjugate (innerₗ F) (fun u ↦ (f u : EReal)) w ≠ ⊤}
  have hD_conv : Convex ℝ D := TauCeti.convex_setOf_fenchelConjugate_coe_ne_top f
  have hsc_base := strongConvexOn_toReal_fenchelConjugate_sub_inner hL hf hLip b hD_conv Subset.rfl
  have hconv_sup : ConvexOn ℝ Set.univ (fun w : F ↦ τ * Convex.supportFun A (M.adjoint w)) :=
    (convexOn_supportFun_adjoint hAne hAbd M).smul hτ
  let φ : F → ℝ := fun w ↦
    (TauCeti.fenchelConjugate (innerₗ F) (fun u ↦ (f u : EReal)) w).toReal - ⟪b, w⟫_ℝ +
      τ * Convex.supportFun A (M.adjoint w)
  have hsc : StrongConvexOn D (1 / L) φ := by
    refine ⟨hD_conv, fun w₁ hw₁ w₂ hw₂ u v hu hv huv ↦ ?_⟩
    have h1 := hsc_base.2 hw₁ hw₂ hu hv huv
    have h2 := hconv_sup.2 (Set.mem_univ w₁) (Set.mem_univ w₂) hu hv huv
    simp only [smul_eq_mul] at h1 h2 ⊢
    dsimp only [φ]
    linarith
  have hyStar_mem : yStar ∈ D := (dualObj₂_ne_top_iff hAne hAbd M f b τ yStar).1 hyStar_top
  have hy_mem : y ∈ D := (dualObj₂_ne_top_iff hAne hAbd M f b τ y).1 hy_top
  have hmin : IsMinOn φ D yStar := fun w hw ↦ by
    change φ yStar ≤ φ w
    dsimp only [φ]
    rw [← dualObj₂_toReal hAne hAbd M b τ hyStar_mem, ← dualObj₂_toReal hAne hAbd M b τ hw]
    have hw_top : dualObj₂ A M f b τ w ≠ ⊤ :=
      (dualObj₂_ne_top_iff hAne hAbd M f b τ w).2 hw
    have hle := hOpt w
    rw [← EReal.coe_toReal hyStar_top (dualObj₂_ne_bot hAne M f b hτ yStar),
      ← EReal.coe_toReal hw_top (dualObj₂_ne_bot hAne M f b hτ w), EReal.coe_le_coe_iff] at hle
    exact hle
  have hquad := hsc.half_mul_norm_sub_sq_le_of_isMinOn hyStar_mem hmin hy_mem
  dsimp only [φ] at hquad
  rw [← dualObj₂_toReal hAne hAbd M b τ hy_mem, ← dualObj₂_toReal hAne hAbd M b τ hyStar_mem,
    ← ereal_toReal_sub hy_top (dualObj₂_ne_bot hAne M f b hτ y) hyStar_top
      (dualObj₂_ne_bot hAne M f b hτ yStar)] at hquad
  simpa only [one_div, inv_inv, div_inv_eq_mul] using
    norm_sub_le_sqrt_of_half_mul_sq_le (one_div_pos.2 hL) hquad

/-- **Quadratic growth for parametric dual problem `(D₃)`**: under bracket bounds
`0 < betaLo ≤ betaStar ≤ betaHi` on the optimal perspective scalar `betaStar`, any `(D₃)`-feasible
`y` with finite `dualObj₃Param` at `betaLo` and `betaHi` satisfies the quantitative bound
`‖y - yStar‖ ≤ Real.sqrt (2 * betaHi * L * gap)` where `gap` is
`(max (dualObj₃Param f b α y betaLo) (dualObj₃Param f b α y betaHi)`
`- dualObj₃Param f b α yStar betaStar).toReal`. -/
theorem norm_sub_le_sqrt_dualGap₃Param {A : Set E} {M : E →L[ℝ] F} {L : ℝ} {f : F → ℝ}
    {g : F → F} (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f) (hLip : TauCeti.HasLipschitzGrad L f g)
    {b : F} {α : ℝ} {yStar : F} {betaStar betaLo betaHi : ℝ}
    (hOpt : IsDualOpt₃WithBeta A M f b α yStar betaStar)
    (hyStar_top : dualObj₃Param f b α yStar betaStar ≠ ⊤)
    (hbetaLo : 0 < betaLo) (hLo_le : betaLo ≤ betaStar) (hHi_le : betaStar ≤ betaHi)
    {y : F} (hy : dualFeas₃ A M y)
    (hLo_top : dualObj₃Param f b α y betaLo ≠ ⊤)
    (hHi_top : dualObj₃Param f b α y betaHi ≠ ⊤) :
    ‖y - yStar‖ ≤ Real.sqrt (2 * betaHi * L *
      (max (dualObj₃Param f b α y betaLo) (dualObj₃Param f b α y betaHi) -
        dualObj₃Param f b α yStar betaStar).toReal) := by
  have hbetaStar : 0 < betaStar := hOpt.2.1
  have hpersp := Convex.sublevelPerspective_le_max f α y hLo_le hHi_le
  have hsub_le_max : dualObj₃Param f b α y betaStar ≤
      max (dualObj₃Param f b α y betaLo) (dualObj₃Param f b α y betaHi) := by
    rw [dualObj₃Param_eq_sublevelPerspective_sub f b α y hbetaStar,
      dualObj₃Param_eq_sublevelPerspective_sub f b α y hbetaLo,
      dualObj₃Param_eq_sublevelPerspective_sub f b α y (hbetaLo.trans_le (hLo_le.trans hHi_le))]
    have hsub := EReal.sub_le_sub hpersp (le_refl (⟪b, y⟫_ℝ : EReal))
    rcases le_total (Convex.sublevelPerspective f α y betaLo)
        (Convex.sublevelPerspective f α y betaHi) with h | h
    · rw [max_eq_right h] at hsub
      exact hsub.trans (le_max_right _ _)
    · rw [max_eq_left h] at hsub
      exact hsub.trans (le_max_left _ _)
  have hmax_top :
      max (dualObj₃Param f b α y betaLo) (dualObj₃Param f b α y betaHi) ≠ ⊤ := by
    rcases le_total (dualObj₃Param f b α y betaLo) (dualObj₃Param f b α y betaHi) with h | h
    · rw [max_eq_right h]; exact hHi_top
    · rw [max_eq_left h]; exact hLo_top
  have hy_starBeta_top : dualObj₃Param f b α y betaStar ≠ ⊤ :=
    ne_top_of_le_ne_top hmax_top hsub_le_max
  let D : Set F := {w : F | dualFeas₃ A M w ∧
    TauCeti.fenchelConjugate (innerₗ F) (fun u ↦ (f u : EReal)) (betaStar⁻¹ • w) ≠ ⊤}
  have hD_conv : Convex ℝ D := by
    intro w₁ hw₁ w₂ hw₂ u v hu hv huv
    refine ⟨?_, ?_⟩
    · have hD1 : Convex ℝ {w : F | dualFeas₃ A M w} := by
        simpa only [dualFeas₃_iff, ← EReal.coe_one] using
          convex_setOf_erealSupportFun_adjoint_le A M 1
      exact hD1 hw₁.1 hw₂.1 hu hv huv
    · simp only [smul_add, smul_smul]
      rw [mul_comm betaStar⁻¹ u, ← smul_smul, mul_comm betaStar⁻¹ v, ← smul_smul]
      exact TauCeti.convex_setOf_fenchelConjugate_coe_ne_top f hw₁.2 hw₂.2 hu hv huv
  let φ : F → ℝ := fun w ↦ betaStar *
    ((TauCeti.fenchelConjugate (innerₗ F) (fun u ↦ (f u : EReal)) (betaStar⁻¹ • w)).toReal + α) -
    ⟪b, w⟫_ℝ
  have hsc : StrongConvexOn D (1 / (betaStar * L)) φ := by
    have hconj := TauCeti.strongConvexOn_toReal_fenchelConjugate_of_hasLipschitzGrad hL hf hLip
    refine ⟨hD_conv, fun w₁ hw₁ w₂ hw₂ u v hu hv huv ↦ ?_⟩
    have h1 := hconj.2 hw₁.2 hw₂.2 hu hv huv
    simp only [smul_eq_mul] at h1
    have hsmul : betaStar⁻¹ • (u • w₁ + v • w₂) =
        u • (betaStar⁻¹ • w₁) + v • (betaStar⁻¹ • w₂) := by
      rw [smul_add, smul_smul, smul_smul, mul_comm betaStar⁻¹ u, mul_comm betaStar⁻¹ v,
        ← smul_smul, ← smul_smul]
    have hnorm : ‖betaStar⁻¹ • w₁ - betaStar⁻¹ • w₂‖ ^ 2 = (betaStar⁻¹) ^ 2 * ‖w₁ - w₂‖ ^ 2 := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.2 hbetaStar).le, mul_pow]
    rw [← hsmul, hnorm] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hbetaStar.le
    have hcoef : betaStar * (u * v * (1 / L / 2 * ((betaStar⁻¹) ^ 2 * ‖w₁ - w₂‖ ^ 2))) =
        u * v * (1 / (betaStar * L) / 2 * ‖w₁ - w₂‖ ^ 2) := by
      field_simp [hbetaStar.ne', hL.ne']
    have haff : u * (betaStar * α - ⟪b, w₁⟫_ℝ) + v * (betaStar * α - ⟪b, w₂⟫_ℝ) =
        betaStar * α - ⟪b, u • w₁ + v • w₂⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hα : (u + v) * (betaStar * α) = betaStar * α := by rw [huv, one_mul]
      linarith
    simp only [smul_eq_mul]
    dsimp only [φ]
    linarith
  have hyStar_mem : yStar ∈ D :=
    ⟨hOpt.1, (dualObj₃Param_ne_top_iff f b α yStar hbetaStar).1 hyStar_top⟩
  have hy_mem : y ∈ D := ⟨hy, (dualObj₃Param_ne_top_iff f b α y hbetaStar).1 hy_starBeta_top⟩
  have hmin : IsMinOn φ D yStar := fun w hw ↦ by
    change φ yStar ≤ φ w
    dsimp only [φ]
    rw [← dualObj₃Param_toReal b α hyStar_mem.2, ← dualObj₃Param_toReal b α hw.2]
    have hw_top := (dualObj₃Param_ne_top_iff f b α w hbetaStar).2 hw.2
    have hle := hOpt.2.2 w betaStar hw.1 hbetaStar
    rw [← EReal.coe_toReal hyStar_top (dualObj₃Param_ne_bot f b α yStar hbetaStar.le),
      ← EReal.coe_toReal hw_top (dualObj₃Param_ne_bot f b α w hbetaStar.le),
      EReal.coe_le_coe_iff] at hle
    exact hle
  have hquad := hsc.half_mul_norm_sub_sq_le_of_isMinOn hyStar_mem hmin hy_mem
  dsimp only [φ] at hquad
  rw [← dualObj₃Param_toReal b α hy_mem.2, ← dualObj₃Param_toReal b α hyStar_mem.2] at hquad
  have hyStar_bot := dualObj₃Param_ne_bot f b α yStar hbetaStar.le
  have hy_bot := dualObj₃Param_ne_bot f b α y hbetaStar.le
  have hmax_bot : max (dualObj₃Param f b α y betaLo) (dualObj₃Param f b α y betaHi) ≠ ⊥ :=
    ne_bot_of_le_ne_bot hy_bot hsub_le_max
  have hgap_le :
      (dualObj₃Param f b α y betaStar).toReal - (dualObj₃Param f b α yStar betaStar).toReal ≤
        (max (dualObj₃Param f b α y betaLo) (dualObj₃Param f b α y betaHi) -
          dualObj₃Param f b α yStar betaStar).toReal := by
    rw [ereal_toReal_sub hmax_top hmax_bot hyStar_top hyStar_bot]
    have hle := EReal.toReal_le_toReal hsub_le_max hy_bot hmax_top
    linarith
  have hbound := norm_sub_le_sqrt_of_half_mul_sq_le (one_div_pos.2 (mul_pos hbetaStar hL))
    (hquad.trans hgap_le)
  have hgap_nonneg : 0 ≤ (max (dualObj₃Param f b α y betaLo) (dualObj₃Param f b α y betaHi) -
      dualObj₃Param f b α yStar betaStar).toReal := by
    have h0 := hquad.trans hgap_le
    have hnn : 0 ≤ 1 / (betaStar * L) / 2 * ‖y - yStar‖ ^ 2 := by positivity
    linarith
  refine hbound.trans (Real.sqrt_le_sqrt ?_)
  rw [show 2 / (1 / (betaStar * L)) = 2 * betaStar * L by field_simp [hbetaStar.ne', hL.ne']]
  exact mul_le_mul_of_nonneg_right (by nlinarith [hL.le]) hgap_nonneg

private lemma isPrimalDualOpt₃_gradient_eq {A : Set E} {M : E →L[ℝ] F} {L : ℝ} {f : F → ℝ}
    {g : F → F} (hf : ConvexOn ℝ Set.univ f) (hLip : TauCeti.HasLipschitzGrad L f g) {b : F}
    {α : ℝ} {xStar : E} {yStar : F} {betaStar : ℝ}
    (hOpt : IsPrimalDualOpt₃ A M f b α xStar yStar betaStar) :
    (⟪M xStar, yStar⟫_ℝ : EReal) = Convex.atomicGauge A xStar ∧
      f (b - M xStar) = α ∧
      betaStar⁻¹ • yStar = g (b - M xStar) := by
  have hbetaStar := hOpt.2.2.1
  have hyStar_top := hOpt.dualObj₃Param_ne_top
  have hf_top : TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal))
      (betaStar⁻¹ • yStar) ≠ ⊤ :=
    (dualObj₃Param_ne_top_iff f b α yStar hbetaStar).1 hyStar_top
  have hfy : ⟪b - M xStar, betaStar⁻¹ • yStar⟫_ℝ ≤
      f (b - M xStar) +
        (TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal))
          (betaStar⁻¹ • yStar)).toReal :=
    TauCeti.inner_le_add_toReal_fenchelConjugate hf_top (b - M xStar)
  have hinner_d : ((-⟪M xStar, yStar⟫_ℝ : ℝ) : EReal) ≤ dualObj₃Param f b α yStar betaStar := by
    rw [← EReal.coe_toReal hyStar_top (dualObj₃Param_ne_bot f b α yStar hbetaStar.le),
      dualObj₃Param_toReal b α hf_top, EReal.coe_le_coe_iff]
    rw [real_inner_smul_right, inner_sub_left] at hfy
    have h1 := mul_le_mul_of_nonneg_left (hfy.trans (add_le_add_left hOpt.1 _)) hbetaStar.le
    have hmul : betaStar * ((⟪b, yStar⟫_ℝ - ⟪M xStar, yStar⟫_ℝ) * betaStar⁻¹) =
        ⟪b, yStar⟫_ℝ - ⟪M xStar, yStar⟫_ℝ := by field_simp [hbetaStar.ne']
    linarith
  have heq := ereal_eq_coe_of_le_of_add_eq_zero (inner_adjoint_le_atomicGauge' hOpt.2.1 xStar)
    hinner_d hOpt.2.2.2
  have hd_eq : ⟪M xStar, yStar⟫_ℝ =
      ⟪b, yStar⟫_ℝ -
        betaStar * ((TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal))
          (betaStar⁻¹ • yStar)).toReal + α) := by
    have h2 := congrArg EReal.toReal heq.2
    rw [dualObj₃Param_toReal b α hf_top, EReal.toReal_coe] at h2
    linarith
  have hf_eq : f (b - M xStar) = α := by
    rw [real_inner_smul_right, inner_sub_left] at hfy
    have h1 := mul_le_mul_of_nonneg_left hfy hbetaStar.le
    have hmul : betaStar * ((⟪b, yStar⟫_ℝ - ⟪M xStar, yStar⟫_ℝ) * betaStar⁻¹) =
        ⟪b, yStar⟫_ℝ - ⟪M xStar, yStar⟫_ℝ := by field_simp [hbetaStar.ne']
    have hle : betaStar * α ≤ betaStar * f (b - M xStar) := by linarith
    exact le_antisymm hOpt.1 (le_of_mul_le_mul_left hle hbetaStar)
  have hsubgrad : betaStar⁻¹ • yStar ∈
      TauCeti.subdifferential (innerₗ F) (fun w ↦ (f w : EReal)) (b - M xStar) := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro w
    have hw := TauCeti.inner_le_add_toReal_fenchelConjugate hf_top w
    have hstar : ⟪b - M xStar, betaStar⁻¹ • yStar⟫_ℝ =
        f (b - M xStar) + (TauCeti.fenchelConjugate (innerₗ F) (fun u ↦ (f u : EReal))
          (betaStar⁻¹ • yStar)).toReal := by
      rw [real_inner_smul_right, inner_sub_left, hf_eq]
      have hmul : (⟪b, yStar⟫_ℝ - ⟪M xStar, yStar⟫_ℝ) * betaStar⁻¹ =
          α + (TauCeti.fenchelConjugate (innerₗ F) (fun u ↦ (f u : EReal))
            (betaStar⁻¹ • yStar)).toReal := by
        have hzero : betaStar * ((⟪b, yStar⟫_ℝ - ⟪M xStar, yStar⟫_ℝ) * betaStar⁻¹ -
            (α + (TauCeti.fenchelConjugate (innerₗ F) (fun u ↦ (f u : EReal))
              (betaStar⁻¹ • yStar)).toReal)) = 0 := by
          have hmul' : betaStar * ((⟪b, yStar⟫_ℝ - ⟪M xStar, yStar⟫_ℝ) * betaStar⁻¹) =
              ⟪b, yStar⟫_ℝ - ⟪M xStar, yStar⟫_ℝ := by field_simp [hbetaStar.ne']
          linarith
        rcases mul_eq_zero.1 hzero with h0 | h0
        · exact absurd h0 hbetaStar.ne'
        · linarith
      linarith
    rw [innerₗ_apply_apply, inner_sub_left]
    linarith
  have hgrad := (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hf
    (hLip.hasFDerivAt (b - M xStar))).1 hsubgrad
  exact ⟨heq.1.symm, hf_eq, hgrad⟩

/-- **Subgradient–perspective gap lower bound for `(P₃)`–`(D₃)`**: at any primal–dual optimal
triple `(xStar, yStar, betaStar)` for `(P₃)`–`(D₃)`, every `y` and `β > 0` with
`dualObj₃Param f b α y β ≠ ⊤` satisfies
`(Convex.atomicGauge A xStar).toReal - ⟪M xStar, y⟫_ℝ + (β / (2 * L)) * norm_sq ≤ gap`,
where `norm_sq = ‖β⁻¹ • y - betaStar⁻¹ • yStar‖ ^ 2` and
`gap = (dualObj₃Param f b α y β - dualObj₃Param f b α yStar betaStar).toReal`. -/
theorem dualObj₃Param_sub_ge_of_isPrimalDualOpt₃ {A : Set E} {M : E →L[ℝ] F} {L : ℝ} {f : F → ℝ}
    {g : F → F} (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f) (hLip : TauCeti.HasLipschitzGrad L f g)
    {b : F} {α : ℝ} {xStar : E} {yStar : F} {betaStar : ℝ}
    (hOpt : IsPrimalDualOpt₃ A M f b α xStar yStar betaStar)
    {y : F} {β : ℝ} (hβ : 0 < β) (hy_top : dualObj₃Param f b α y β ≠ ⊤) :
    (Convex.atomicGauge A xStar).toReal - ⟪M xStar, y⟫_ℝ +
        (β / (2 * L)) * ‖β⁻¹ • y - betaStar⁻¹ • yStar‖ ^ 2 ≤
      (dualObj₃Param f b α y β - dualObj₃Param f b α yStar betaStar).toReal := by
  obtain ⟨hgauge, hf_eq, hgrad⟩ := isPrimalDualOpt₃_gradient_eq hf hLip hOpt
  have hbetaStar := hOpt.2.2.1
  have hf_y_top : TauCeti.fenchelConjugate (innerₗ F) (fun u ↦ (f u : EReal)) (β⁻¹ • y) ≠ ⊤ :=
    (dualObj₃Param_ne_top_iff f b α y hβ).1 hy_top
  have hlb := TauCeti.toReal_fenchelConjugate_grad_add_inner_add_sq_le hL hf hLip (b - M xStar)
    hf_y_top
  have hconj_star := TauCeti.toReal_fenchelConjugate_coe_grad hf (hLip.hasFDerivAt (b - M xStar))
  rw [← hgrad, hf_eq] at hconj_star
  rw [← hgrad, hconj_star] at hlb
  have hinner_id : ⟪b - M xStar, betaStar⁻¹ • yStar⟫_ℝ - α +
      ⟪b - M xStar, β⁻¹ • y - betaStar⁻¹ • yStar⟫_ℝ = ⟪b - M xStar, β⁻¹ • y⟫_ℝ - α := by
    rw [inner_sub_right]; ring
  rw [hinner_id] at hlb
  have hmul := mul_le_mul_of_nonneg_left hlb hβ.le
  have hinner_β : β * ⟪b - M xStar, β⁻¹ • y⟫_ℝ = ⟪b, y⟫_ℝ - ⟪M xStar, y⟫_ℝ := by
    rw [real_inner_smul_right, inner_sub_left]; field_simp [hβ.ne']
  have hd_y : (dualObj₃Param f b α y β).toReal =
      β * ((TauCeti.fenchelConjugate (innerₗ F) (fun u ↦ (f u : EReal)) (β⁻¹ • y)).toReal + α) -
        ⟪b, y⟫_ℝ := dualObj₃Param_toReal b α hf_y_top
  have hd_star : (dualObj₃Param f b α yStar betaStar).toReal =
      -(Convex.atomicGauge A xStar).toReal := by
    have h1 := hOpt.2.2.2
    rw [← EReal.coe_toReal hOpt.primalObj₃_ne_top (Convex.atomicGauge_ne_bot A xStar),
      ← EReal.coe_toReal hOpt.dualObj₃Param_ne_top
        (dualObj₃Param_ne_bot f b α yStar hbetaStar.le),
      ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at h1
    change (Convex.atomicGauge A xStar).toReal +
      (dualObj₃Param f b α yStar betaStar).toReal = 0 at h1
    linarith
  rw [ereal_toReal_sub hy_top (dualObj₃Param_ne_bot f b α y hβ.le) hOpt.dualObj₃Param_ne_top
    (dualObj₃Param_ne_bot f b α yStar hbetaStar.le), hd_y, hd_star]
  have hcoef : β * (1 / (2 * L) * ‖β⁻¹ • y - betaStar⁻¹ • yStar‖ ^ 2) =
      (β / (2 * L)) * ‖β⁻¹ • y - betaStar⁻¹ • yStar‖ ^ 2 := by ring
  linarith

/-- **Unconditional quantitative quadratic growth for parametric `(D₃)`**: when `A` is bounded
and `xStar ≠ 0` in a primal–dual optimal triple `(xStar, yStar, betaStar)`, there exists `C > 0`
(independent of `y` and `β`) such that every `(D₃)`-feasible `y` and `β > 0` with
`dualObj₃Param f b α y β ≠ ⊤` satisfies `‖y - yStar‖ ≤ C * (Real.sqrt ε + ε)` where
`ε = (dualObj₃Param f b α y β - dualObj₃Param f b α yStar betaStar).toReal`. -/
theorem norm_sub_le_of_dualObj₃Param_gap {A : Set E} (hAbd : IsBounded A) {M : E →L[ℝ] F}
    {L : ℝ} {f : F → ℝ} {g : F → F} (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f g) {b : F} {α : ℝ} {xStar : E} {yStar : F}
    {betaStar : ℝ} (hOpt : IsPrimalDualOpt₃ A M f b α xStar yStar betaStar) (hx0 : xStar ≠ 0) :
    ∃ C > 0, ∀ (y : F) (β : ℝ), dualFeas₃ A M y → 0 < β →
      dualObj₃Param f b α y β ≠ ⊤ →
      ‖y - yStar‖ ≤ C * (Real.sqrt
        (dualObj₃Param f b α y β - dualObj₃Param f b α yStar betaStar).toReal +
        (dualObj₃Param f b α y β - dualObj₃Param f b α yStar betaStar).toReal) := by
  obtain ⟨hgauge_eq, _, _⟩ := isPrimalDualOpt₃_gradient_eq hf hLip hOpt
  have hbetaStar : 0 < betaStar := hOpt.2.2.1
  let gStar : ℝ := (Convex.atomicGauge A xStar).toReal
  have hgStar_pos : 0 < gStar := pos_toReal_atomicGauge_of_ne_zero hAbd hOpt.primalObj₃_ne_top hx0
  have hinner_star : ⟪M xStar, yStar⟫_ℝ = gStar := by
    have h1 := congrArg EReal.toReal hgauge_eq
    simpa [gStar] using h1
  let K₀ : ℝ := Real.sqrt (2 * betaStar * L)
  have hK₀_pos : 0 < K₀ := Real.sqrt_pos.2 (mul_pos (mul_pos two_pos hbetaStar) hL)
  let K : ℝ := ‖M xStar‖ * K₀
  have hK_nn : 0 ≤ K := mul_nonneg (norm_nonneg _) hK₀_pos.le
  let C : ℝ := K₀ + ‖yStar‖ * K / gStar + K₀ * K / gStar +
    ‖yStar‖ * (K ^ 2 / gStar ^ 2 + 1 / gStar)
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ ‖yStar‖ * K / gStar := div_nonneg (mul_nonneg (norm_nonneg _) hK_nn) hgStar_pos.le
    have h2 : 0 ≤ K₀ * K / gStar := div_nonneg (mul_nonneg hK₀_pos.le hK_nn) hgStar_pos.le
    have h3 : 0 ≤ ‖yStar‖ * (K ^ 2 / gStar ^ 2 + 1 / gStar) :=
      mul_nonneg (norm_nonneg _) (add_nonneg (by positivity) (by positivity))
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun y β hy hβ hy_top ↦ ?_⟩
  set ε : ℝ := (dualObj₃Param f b α y β - dualObj₃Param f b α yStar betaStar).toReal
  have hlb := dualObj₃Param_sub_ge_of_isPrimalDualOpt₃ hL hf hLip hOpt hβ hy_top
  have hinner_y : ⟪M xStar, y⟫_ℝ ≤ gStar := by
    have h1 := inner_adjoint_le_atomicGauge' hy xStar
    have hx_top : Convex.atomicGauge A xStar ≠ ⊤ := hOpt.primalObj₃_ne_top
    rw [← EReal.coe_toReal hx_top (Convex.atomicGauge_ne_bot A xStar), EReal.coe_le_coe_iff] at h1
    exact h1
  have hgap_nn : 0 ≤ gStar - ⟪M xStar, y⟫_ℝ := sub_nonneg.2 hinner_y
  have hquad_nn : 0 ≤ (β / (2 * L)) * ‖β⁻¹ • y - betaStar⁻¹ • yStar‖ ^ 2 := by positivity
  have hε_nn : 0 ≤ ε := by linarith
  have hgap_le : gStar - ⟪M xStar, y⟫_ℝ ≤ ε := by linarith
  have hquad_le : (β / (2 * L)) * ‖β⁻¹ • y - betaStar⁻¹ • yStar‖ ^ 2 ≤ ε := by linarith
  set t : ℝ := β / betaStar
  have ht_pos : 0 < t := div_pos hβ hbetaStar
  have hdiff_eq : y - t • yStar = β • (β⁻¹ • y - betaStar⁻¹ • yStar) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul, smul_smul]; rfl
  have hyt_sq : ‖y - t • yStar‖ ^ 2 ≤ (2 * betaStar * L * ε) * t := by
    have hnorm : ‖y - t • yStar‖ ^ 2 = β ^ 2 * ‖β⁻¹ • y - betaStar⁻¹ • yStar‖ ^ 2 := by
      rw [hdiff_eq, norm_smul, Real.norm_of_nonneg hβ.le, mul_pow]
    have hmul := mul_le_mul_of_nonneg_left hquad_le (mul_pos two_pos (mul_pos hβ hL)).le
    have hlhs : (2 * (β * L)) * ((β / (2 * L)) * ‖β⁻¹ • y - betaStar⁻¹ • yStar‖ ^ 2) =
        β ^ 2 * ‖β⁻¹ • y - betaStar⁻¹ • yStar‖ ^ 2 := by field_simp [hL.ne']
    have hrhs : (2 * (β * L)) * ε = (2 * betaStar * L * ε) * t := by
      dsimp only [t]; field_simp [hbetaStar.ne']
    linarith
  have hyt_bound : ‖y - t • yStar‖ ≤ K₀ * Real.sqrt ε * Real.sqrt t := by
    have h1 : ‖y - t • yStar‖ ≤ Real.sqrt ((2 * betaStar * L * ε) * t) :=
      (Real.sqrt_sq (norm_nonneg (y - t • yStar))).symm ▸ Real.sqrt_le_sqrt hyt_sq
    refine h1.trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hinner_diff : |⟪M xStar, y⟫_ℝ - t * gStar| ≤ K * Real.sqrt ε * Real.sqrt t := by
    have heq : ⟪M xStar, y⟫_ℝ - t * gStar = ⟪M xStar, y - t • yStar⟫_ℝ := by
      rw [inner_sub_right, real_inner_smul_right, hinner_star]
    rw [heq]
    calc |⟪M xStar, y - t • yStar⟫_ℝ| ≤ ‖M xStar‖ * ‖y - t • yStar‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖M xStar‖ * (K₀ * Real.sqrt ε * Real.sqrt t) :=
          mul_le_mul_of_nonneg_left hyt_bound (norm_nonneg _)
      _ = K * Real.sqrt ε * Real.sqrt t := by ring
  set s : ℝ := Real.sqrt t
  have hs_pos : 0 < s := Real.sqrt_pos.2 ht_pos
  have hs_sq : s ^ 2 = t := Real.sq_sqrt ht_pos.le
  have hs_bound : s ≤ 1 + (K / gStar) * Real.sqrt ε := by
    have ht_ineq : gStar * s ^ 2 ≤ gStar + K * Real.sqrt ε * s := by
      have h1 : t * gStar - ⟪M xStar, y⟫_ℝ ≤ K * Real.sqrt ε * s := by
        linarith [(neg_le_abs _).trans hinner_diff]
      rw [hs_sq]
      linarith
    by_contra! hlt
    have h1 : 1 < s := by
      have : 0 ≤ (K / gStar) * Real.sqrt ε :=
        mul_nonneg (div_nonneg hK_nn hgStar_pos.le) (Real.sqrt_nonneg _)
      linarith
    have h2 : gStar < gStar * s - K * Real.sqrt ε := by
      have hmul := mul_lt_mul_of_pos_left hlt hgStar_pos
      have heq : gStar * (1 + (K / gStar) * Real.sqrt ε) = gStar + K * Real.sqrt ε := by
        field_simp [hgStar_pos.ne']
      linarith
    have h3 : gStar * 1 < (gStar * s - K * Real.sqrt ε) * s := by
      have hmul1 : gStar * 1 < gStar * s := mul_lt_mul_of_pos_left h1 hgStar_pos
      have hmul2 : gStar * s < (gStar * s - K * Real.sqrt ε) * s :=
        mul_lt_mul_of_pos_right h2 hs_pos
      linarith
    nlinarith
  have ht_sub_bound : |t - 1| ≤
      (K / gStar) * Real.sqrt ε + (K ^ 2 / gStar ^ 2 + 1 / gStar) * ε := by
    have h1 : gStar * |t - 1| ≤ K * Real.sqrt ε * s + ε := by
      rw [← abs_of_pos hgStar_pos, ← abs_mul, mul_sub, mul_one, mul_comm gStar t]
      have htri : |t * gStar - gStar| ≤
          |t * gStar - ⟪M xStar, y⟫_ℝ| + |⟪M xStar, y⟫_ℝ - gStar| := by
        simpa [sub_eq_add_neg, add_assoc] using abs_add_le (t * gStar - ⟪M xStar, y⟫_ℝ)
          (⟪M xStar, y⟫_ℝ - gStar)
      rw [abs_sub_comm (t * gStar) ⟪M xStar, y⟫_ℝ, abs_of_nonpos (sub_nonpos.2 hinner_y),
        neg_sub] at htri
      linarith
    have h2 : K * Real.sqrt ε * s ≤ K * Real.sqrt ε * (1 + (K / gStar) * Real.sqrt ε) :=
      mul_le_mul_of_nonneg_left hs_bound (mul_nonneg hK_nn (Real.sqrt_nonneg _))
    have hsq_ε : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε_nn
    have h3 : K * Real.sqrt ε * (1 + (K / gStar) * Real.sqrt ε) + ε =
        K * Real.sqrt ε + (K ^ 2 / gStar + 1) * ε := by
      calc K * Real.sqrt ε * (1 + (K / gStar) * Real.sqrt ε) + ε
          = K * Real.sqrt ε + (K ^ 2 / gStar) * (Real.sqrt ε * Real.sqrt ε) + ε := by ring
        _ = K * Real.sqrt ε + (K ^ 2 / gStar + 1) * ε := by rw [hsq_ε]; ring
    have h1' : gStar * |t - 1| ≤ K * Real.sqrt ε + (K ^ 2 / gStar + 1) * ε := by linarith
    have hdiv := div_le_div_of_nonneg_right h1' hgStar_pos.le
    rw [mul_div_cancel_left₀ _ hgStar_pos.ne'] at hdiv
    refine hdiv.trans_eq ?_
    field_simp [hgStar_pos.ne']
  have hsq_ε : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε_nn
  have hyt_bound' : ‖y - t • yStar‖ ≤ K₀ * Real.sqrt ε + (K₀ * K / gStar) * ε := by
    have h1 := hyt_bound.trans (mul_le_mul_of_nonneg_left hs_bound
      (mul_nonneg hK₀_pos.le (Real.sqrt_nonneg _)))
    refine h1.trans_eq ?_
    calc K₀ * Real.sqrt ε * (1 + (K / gStar) * Real.sqrt ε)
        = K₀ * Real.sqrt ε + (K₀ * K / gStar) * (Real.sqrt ε * Real.sqrt ε) := by ring
      _ = K₀ * Real.sqrt ε + (K₀ * K / gStar) * ε := by rw [hsq_ε]
  calc ‖y - yStar‖ = ‖(y - t • yStar) + (t - 1) • yStar‖ := by
        congr 1; rw [sub_smul, one_smul]; abel
    _ ≤ ‖y - t • yStar‖ + ‖(t - 1) • yStar‖ := norm_add_le _ _
    _ = ‖y - t • yStar‖ + |t - 1| * ‖yStar‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ (K₀ * Real.sqrt ε + (K₀ * K / gStar) * ε) +
        ((K / gStar) * Real.sqrt ε + (K ^ 2 / gStar ^ 2 + 1 / gStar) * ε) * ‖yStar‖ :=
        add_le_add hyt_bound' (mul_le_mul_of_nonneg_right ht_sub_bound (norm_nonneg _))
    _ = (K₀ + ‖yStar‖ * K / gStar) * Real.sqrt ε +
        (K₀ * K / gStar + ‖yStar‖ * (K ^ 2 / gStar ^ 2 + 1 / gStar)) * ε := by ring
    _ ≤ C * Real.sqrt ε + C * ε := by
        have hA : K₀ + ‖yStar‖ * K / gStar ≤ C := by
          have : 0 ≤ K₀ * K / gStar := by positivity
          have : 0 ≤ ‖yStar‖ * (K ^ 2 / gStar ^ 2 + 1 / gStar) :=
            mul_nonneg (norm_nonneg _) (by positivity)
          dsimp only [C]; linarith
        have hB : K₀ * K / gStar + ‖yStar‖ * (K ^ 2 / gStar ^ 2 + 1 / gStar) ≤ C := by
          have : 0 ≤ ‖yStar‖ * K / gStar := by positivity
          dsimp only [C]; linarith
        exact add_le_add (mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_right hB hε_nn)
    _ = C * (Real.sqrt ε + ε) := by ring

/-- **Unconditional quantitative quadratic growth for infimal `(D₃)`**: when `A` is bounded
and `xStar ≠ 0` in a primal–dual optimal triple `(xStar, yStar, betaStar)`, there exists `C > 0`
(independent of `y`) such that every `(D₃)`-feasible `y` with `dualObj₃ f b α y ≠ ⊤` satisfies
`‖y - yStar‖ ≤ C * (Real.sqrt gap + gap)` where
`gap = (dualObj₃ f b α y - dualObj₃ f b α yStar).toReal`. -/
theorem norm_sub_le_of_dualObj₃_gap {A : Set E} (hAbd : IsBounded A) {M : E →L[ℝ] F}
    {L : ℝ} {f : F → ℝ} {g : F → F} (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f g) {b : F} {α : ℝ} {xStar : E} {yStar : F}
    {betaStar : ℝ} (hOpt : IsPrimalDualOpt₃ A M f b α xStar yStar betaStar) (hx0 : xStar ≠ 0) :
    ∃ C > 0, ∀ (y : F), dualFeas₃ A M y → dualObj₃ f b α y ≠ ⊤ →
      ‖y - yStar‖ ≤ C * (Real.sqrt (dualObj₃ f b α y - dualObj₃ f b α yStar).toReal +
        (dualObj₃ f b α y - dualObj₃ f b α yStar).toReal) := by
  obtain ⟨C, hC_pos, hbound⟩ := norm_sub_le_of_dualObj₃Param_gap hAbd hL hf hLip hOpt hx0
  refine ⟨C, hC_pos, fun y hy hy_top ↦ ?_⟩
  have hbetaStar := hOpt.2.2.1
  have hyStar_eq := hOpt.dualObj₃_eq
  have hyStar_top : dualObj₃ f b α yStar ≠ ⊤ := hyStar_eq ▸ hOpt.dualObj₃Param_ne_top
  have hyStar_bot : dualObj₃ f b α yStar ≠ ⊥ :=
    hyStar_eq ▸ dualObj₃Param_ne_bot f b α yStar hbetaStar.le
  have hyStar_le_y : dualObj₃ f b α yStar ≤ dualObj₃ f b α y :=
    hOpt.isDualOpt₃.2 y hy
  have hy_bot : dualObj₃ f b α y ≠ ⊥ := ne_bot_of_le_ne_bot hyStar_bot hyStar_le_y
  set ε₀ : ℝ := (dualObj₃ f b α y - dualObj₃ f b α yStar).toReal
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, ‖y - yStar‖ ≤ C * (Real.sqrt (ε₀ + δ) + (ε₀ + δ)) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ_pos : 0 < δ := hδ
    have hlt : dualObj₃ f b α y < (((dualObj₃ f b α y).toReal + δ : ℝ) : EReal) := by
      conv_lhs => rw [← EReal.coe_toReal hy_top hy_bot]
      rw [EReal.coe_lt_coe_iff]
      linarith
    rw [dualObj₃_def] at hlt
    obtain ⟨β, hβ_lt⟩ := iInf_lt_iff.1 hlt
    have hβ_top : dualObj₃Param f b α y β.1 ≠ ⊤ := ne_top_of_lt hβ_lt
    have hβ_ge : dualObj₃ f b α y ≤ dualObj₃Param f b α y β.1 := by
      rw [dualObj₃_def]; exact iInf_le _ β
    have hβ_bot : dualObj₃Param f b α y β.1 ≠ ⊥ := ne_bot_of_le_ne_bot hy_bot hβ_ge
    set εβ : ℝ := (dualObj₃Param f b α y β.1 - dualObj₃Param f b α yStar betaStar).toReal
    have hεβ_le : εβ ≤ ε₀ + δ := by
      dsimp only [εβ]
      rw [ereal_toReal_sub hβ_top hβ_bot hOpt.dualObj₃Param_ne_top
        (dualObj₃Param_ne_bot f b α yStar hbetaStar.le)]
      have h1 : (dualObj₃Param f b α y β.1).toReal ≤ (dualObj₃ f b α y).toReal + δ := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hβ_top hβ_bot]
        exact hβ_lt.le
      rw [← hyStar_eq]
      rw [show ε₀ = (dualObj₃ f b α y).toReal - (dualObj₃ f b α yStar).toReal from
        ereal_toReal_sub hy_top hy_bot hyStar_top hyStar_bot]
      linarith
    have hstep := hbound y β.1 hy β.2 hβ_top
    refine hstep.trans (mul_le_mul_of_nonneg_left ?_ hC_pos.le)
    exact add_le_add (Real.sqrt_le_sqrt hεβ_le) hεβ_le
  have hlim : Tendsto (fun δ : ℝ ↦ C * (Real.sqrt (ε₀ + δ) + (ε₀ + δ))) (𝓝[>] 0)
      (𝓝 (C * (Real.sqrt (ε₀ + 0) + (ε₀ + 0)))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  simpa using ge_of_tendsto hlim hev

end QuadraticGrowth

end ConjugateStrongConvexity

/-! ### 2. Exact Atom Identification (`thm:opt_supp_id`) -/

section ExactAtomIdentification

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Exact atom identification for `(P₁)`–`(D₁)`**: at any primal–dual zero-gap pair
`(xStar, yStar)` with `0 < lam`, every atomic support `S` of `xStar` is contained in
`Convex.exposedAtoms A (M.adjoint yStar)`. -/
theorem subset_exposedAtoms_of_isPrimalDualOpt₁ {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {lam : ℝ} (hlam : 0 < lam) {xStar : E} {yStar : F}
    (hOpt : IsPrimalDualOpt₁ A M f b lam xStar yStar) {S : Set E}
    (hS : Convex.IsAtomicSupport A xStar S) :
    S ⊆ Convex.exposedAtoms A (M.adjoint yStar) := by
  have hyStar_top : dualObj₁ f b yStar ≠ ⊤ := hOpt.dualObj₁_ne_top
  have hf_top : TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) yStar ≠ ⊤ :=
    (dualObj₁_ne_top_iff f b yStar).1 hyStar_top
  have hfy : ((-⟪M xStar, yStar⟫_ℝ : ℝ) : EReal) ≤
      (f (b - M xStar) : EReal) + dualObj₁ f b yStar := by
    rw [← EReal.coe_toReal hyStar_top (dualObj₁_ne_bot f b yStar), dualObj₁_toReal b hf_top,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    have h1 := TauCeti.inner_le_add_toReal_fenchelConjugate hf_top (b - M xStar)
    rw [inner_sub_left] at h1
    linarith
  have hsum_eq : (lam : EReal) * Convex.atomicGauge A xStar +
      ((f (b - M xStar) : EReal) + dualObj₁ f b yStar) = 0 := by
    have h2 := hOpt.2
    rw [primalObj₁_def] at h2
    calc (lam : EReal) * Convex.atomicGauge A xStar +
          ((f (b - M xStar) : EReal) + dualObj₁ f b yStar)
        = ((f (b - M xStar) : EReal) + (lam : EReal) * Convex.atomicGauge A xStar) +
            dualObj₁ f b yStar := by ac_rfl
      _ = 0 := h2
  have heq := (ereal_eq_coe_of_le_of_add_eq_zero
    (inner_adjoint_le_smul_atomicGauge' hlam hOpt.1 xStar) hfy hsum_eq).1
  have hpol : lam⁻¹ • M.adjoint yStar ∈ Convex.realPolar A := by
    rw [← Set.mem_smul_set_iff_inv_smul_mem₀ hlam.ne',
      Convex.smul_realPolar_eq_setOf_erealSupportFun_le A hlam]
    exact hOpt.1
  have hinner : (⟪xStar, lam⁻¹ • M.adjoint yStar⟫_ℝ : EReal) = Convex.atomicGauge A xStar := by
    have hmul := congrArg (fun u : EReal ↦ ((lam⁻¹ : ℝ) : EReal) * u) heq
    have hg_top : Convex.atomicGauge A xStar ≠ ⊤ := by
      have hp := hOpt.primalObj₁_ne_top
      rw [primalObj₁_def] at hp
      intro htop
      rw [htop, EReal.coe_mul_top_of_pos hlam, EReal.coe_add_top] at hp
      exact hp rfl
    rw [← EReal.coe_toReal hg_top (Convex.atomicGauge_ne_bot A xStar), ← EReal.coe_mul,
      ← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul,
      EReal.coe_toReal hg_top (Convex.atomicGauge_ne_bot A xStar)] at hmul
    simpa [real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right] using hmul.symm
  rw [← exposedAtoms_smul_of_pos A (inv_pos.2 hlam) (M.adjoint yStar)]
  exact hS.subset_exposedAtoms_of_inner_eq hpol hinner

/-- **Exact atom identification for `(P₂)`–`(D₂)`**: when `0 ∈ convexHull ℝ A` and `A` is bounded,
at any primal–dual zero-gap pair `(xStar, yStar)`, every atomic support `S` of `xStar` is
contained in `Convex.exposedAtoms A (M.adjoint yStar)`. -/
theorem subset_exposedAtoms_of_isPrimalDualOpt₂ {A : Set E} (h0 : (0 : E) ∈ convexHull ℝ A)
    (hAbd : IsBounded A) {M : E →L[ℝ] F} {f : F → ℝ} {b : F} {τ : ℝ} {xStar : E} {yStar : F}
    (hOpt : IsPrimalDualOpt₂ A M f b τ xStar yStar) {S : Set E}
    (hS : Convex.IsAtomicSupport A xStar S) :
    S ⊆ Convex.exposedAtoms A (M.adjoint yStar) := by
  have hAne : A.Nonempty := convexHull_nonempty_iff.1 ⟨0, h0⟩
  have hτ0 : 0 ≤ τ := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_zero]
    exact (Convex.atomicGauge_nonneg A xStar).trans hOpt.1
  have hyStar_top : dualObj₂ A M f b τ yStar ≠ ⊤ := hOpt.dualObj₂_ne_top
  have hf_top : TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) yStar ≠ ⊤ :=
    (dualObj₂_ne_top_iff hAne hAbd M f b τ yStar).1 hyStar_top
  have h1 : (⟪M xStar, yStar⟫_ℝ : EReal) ≤
      (τ : EReal) * Convex.erealSupportFun A (M.adjoint yStar) := by
    have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ E)
      (TauCeti.erealIndicator {z : E | Convex.atomicGauge A z ≤ (τ : EReal)}) xStar
      (M.adjoint yStar)
    rw [Convex.fenchelConjugate_erealIndicator_sublevel_atomicGauge hAbd h0 hτ0,
      TauCeti.erealIndicator_of_mem hOpt.1, sub_zero, innerₗ_apply_apply,
      ContinuousLinearMap.adjoint_inner_right] at hfy
    exact hfy
  have h2 : ((-⟪M xStar, yStar⟫_ℝ : ℝ) : EReal) ≤
      (f (b - M xStar) : EReal) + dualObj₁ f b yStar := by
    rw [← EReal.coe_toReal ((dualObj₁_ne_top_iff f b yStar).2 hf_top) (dualObj₁_ne_bot f b yStar),
      dualObj₁_toReal b hf_top, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hfy := TauCeti.inner_le_add_toReal_fenchelConjugate hf_top (b - M xStar)
    rw [inner_sub_left] at hfy
    linarith
  have hsum_eq : (τ : EReal) * Convex.erealSupportFun A (M.adjoint yStar) +
      ((f (b - M xStar) : EReal) + dualObj₁ f b yStar) = 0 := by
    have hopt := hOpt.2
    rw [primalObj₂_def, dualObj₂_def, ← dualObj₁_def] at hopt
    calc (τ : EReal) * Convex.erealSupportFun A (M.adjoint yStar) +
          ((f (b - M xStar) : EReal) + dualObj₁ f b yStar)
        = (f (b - M xStar) : EReal) +
            (dualObj₁ f b yStar + (τ : EReal) * Convex.erealSupportFun A (M.adjoint yStar)) := by
          ac_rfl
      _ = 0 := hopt
  have heq := (ereal_eq_coe_of_le_of_add_eq_zero h1 h2 hsum_eq).1
  set σ : ℝ := Convex.supportFun A (M.adjoint yStar)
  have hσ_eq : Convex.erealSupportFun A (M.adjoint yStar) = (σ : EReal) :=
    (Convex.coe_supportFun_eq_erealSupportFun hAne hAbd (M.adjoint yStar)).symm
  have hσ_nn : 0 ≤ σ := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_zero, ← hσ_eq]
    exact Convex.erealSupportFun_nonneg_of_zero_mem_convexHull h0 (M.adjoint yStar)
  have hinner_eq : ⟪xStar, M.adjoint yStar⟫_ℝ = τ * σ := by
    rw [hσ_eq, ← EReal.coe_mul, EReal.coe_eq_coe_iff] at heq
    rw [ContinuousLinearMap.adjoint_inner_right]; exact heq.symm
  have hxStar_top : Convex.atomicGauge A xStar ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top τ) hOpt.1
  set gStar : ℝ := (Convex.atomicGauge A xStar).toReal
  have hgStar_le : gStar ≤ τ := by
    have hle := hOpt.1
    rw [primalFeas₂_iff, ← EReal.coe_toReal hxStar_top (Convex.atomicGauge_ne_bot A xStar),
      EReal.coe_le_coe_iff] at hle
    exact hle
  obtain ⟨hSA, _, c, hc, hsupp, hsum, hgauge⟩ := hS
  have hwt_eq : c.sum (fun _ r ↦ r) = gStar := by
    rw [← EReal.coe_toReal hxStar_top (Convex.atomicGauge_ne_bot A xStar),
      EReal.coe_eq_coe_iff] at hgauge
    exact hgauge
  have hdiff0 : ∑ a ∈ c.support, c a * (σ - ⟪(a : E), M.adjoint yStar⟫_ℝ) = 0 := by
    have hsum_x : ∑ a ∈ c.support, c a * ⟪(a : E), M.adjoint yStar⟫_ℝ = τ * σ := by
      rw [← hinner_eq, ← hsum, Finsupp.sum_inner]
      simp only [real_inner_smul_left]; rfl
    have hle0 : ∑ a ∈ c.support, c a * (σ - ⟪(a : E), M.adjoint yStar⟫_ℝ) ≤ 0 := by
      calc ∑ a ∈ c.support, c a * (σ - ⟪(a : E), M.adjoint yStar⟫_ℝ)
          = (∑ a ∈ c.support, c a) * σ -
              ∑ a ∈ c.support, c a * ⟪(a : E), M.adjoint yStar⟫_ℝ := by
            simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        _ = (gStar - τ) * σ := by change c.sum (fun _ r ↦ r) * σ - _ = _; rw [hwt_eq, hsum_x]; ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hgStar_le) hσ_nn
    refine le_antisymm hle0 (Finset.sum_nonneg fun a _ ↦ ?_)
    exact mul_nonneg (hc a) (sub_nonneg.2 (Convex.inner_le_supportFun hAbd a.2 _))
  intro a haS
  have haA : a ∈ A := hSA haS
  have hca_pos : 0 < c ⟨a, haA⟩ := (hsupp ⟨a, haA⟩).1 haS
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
    mul_nonneg (hc b) (sub_nonneg.2 (Convex.inner_le_supportFun hAbd b.2 _))).1
    hdiff0 ⟨a, haA⟩ (Finsupp.mem_support_iff.2 hca_pos.ne')
  have ha_eq : ⟪a, M.adjoint yStar⟫_ℝ = σ := by
    rcases mul_eq_zero.1 hterm0 with h0' | h0'
    · exact absurd h0' hca_pos.ne'
    · linarith
  exact ⟨haA, by rw [ha_eq, ← hσ_eq]⟩

/-- **Exact atom identification for `(P₃)`–`(D₃)`**: at any primal–dual zero-gap triple
`(xStar, yStar, betaStar)`, every atomic support `S` of `xStar` is contained in
`Convex.exposedAtoms A (M.adjoint yStar)`. -/
theorem subset_exposedAtoms_of_isPrimalDualOpt₃ {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b : F}
    {α : ℝ} {xStar : E} {yStar : F} {betaStar : ℝ}
    (hOpt : IsPrimalDualOpt₃ A M f b α xStar yStar betaStar) {S : Set E}
    (hS : Convex.IsAtomicSupport A xStar S) :
    S ⊆ Convex.exposedAtoms A (M.adjoint yStar) := by
  have hbetaStar := hOpt.2.2.1
  have hyStar_top := hOpt.dualObj₃Param_ne_top
  have hf_top : TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal))
      (betaStar⁻¹ • yStar) ≠ ⊤ :=
    (dualObj₃Param_ne_top_iff f b α yStar hbetaStar).1 hyStar_top
  have hfy_d : ((-⟪M xStar, yStar⟫_ℝ : ℝ) : EReal) ≤ dualObj₃Param f b α yStar betaStar := by
    rw [← EReal.coe_toReal hyStar_top (dualObj₃Param_ne_bot f b α yStar hbetaStar.le),
      dualObj₃Param_toReal b α hf_top, EReal.coe_le_coe_iff]
    have h1 := TauCeti.inner_le_add_toReal_fenchelConjugate hf_top (b - M xStar)
    rw [real_inner_smul_right, inner_sub_left] at h1
    have h2 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left hOpt.1 _)) hbetaStar.le
    have hmul : betaStar * ((⟪b, yStar⟫_ℝ - ⟪M xStar, yStar⟫_ℝ) * betaStar⁻¹) =
        ⟪b, yStar⟫_ℝ - ⟪M xStar, yStar⟫_ℝ := by field_simp [hbetaStar.ne']
    linarith
  have heq := (ereal_eq_coe_of_le_of_add_eq_zero
    (inner_adjoint_le_atomicGauge' hOpt.2.1 xStar) hfy_d hOpt.2.2.2).1
  have hpol : M.adjoint yStar ∈ Convex.realPolar A :=
    Convex.mem_realPolar_iff_erealSupportFun_le_one.2 hOpt.2.1
  have hinner : (⟪xStar, M.adjoint yStar⟫_ℝ : EReal) = Convex.atomicGauge A xStar := by
    simpa [ContinuousLinearMap.adjoint_inner_right] using heq.symm
  exact hS.subset_exposedAtoms_of_inner_eq hpol hinner

end ExactAtomIdentification

/-! ### 3. Lipschitz Approximate Atom-Identification Lemmas -/

section LipschitzApproxAtoms

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Lipschitz approximate atom identification**: when `A` is bounded and
`2 * atomicOpNorm A M * ‖y - yStar‖ ≤ ε`, every exposed atom in direction `M.adjoint yStar` is
`ε`-exposed in direction `M.adjoint y`. -/
theorem exposedAtoms_subset_approxExposedAtoms_of_norm_sub {A : Set E} (hAbd : IsBounded A)
    {M : E →L[ℝ] F} {y yStar : F} {ε : ℝ} (hε : 2 * atomicOpNorm A M * ‖y - yStar‖ ≤ ε) :
    Convex.exposedAtoms A (M.adjoint yStar) ⊆ Convex.approxExposedAtoms A (M.adjoint y) ε := by
  intro a ha
  rw [Convex.mem_exposedAtoms_iff] at ha
  obtain ⟨haA, ha_eq⟩ := ha
  have hAne : A.Nonempty := ⟨a, haA⟩
  have hsup_diff := abs_supportFun_adjoint_sub_le hAne hAbd M y yStar
  have hsup_le : Convex.supportFun A (M.adjoint y) -
      Convex.supportFun A (M.adjoint yStar) ≤ atomicOpNorm A M * ‖y - yStar‖ :=
    (le_abs_self _).trans hsup_diff
  have ha_diff := abs_inner_adjoint_sub_le_atomicOpNorm hAbd M haA yStar y
  have ha_le : ⟪a, M.adjoint yStar⟫_ℝ - ⟪a, M.adjoint y⟫_ℝ ≤ atomicOpNorm A M * ‖y - yStar‖ := by
    have h1 := (le_abs_self _).trans ha_diff
    rwa [norm_sub_rev] at h1
  have ha_real : ⟪a, M.adjoint yStar⟫_ℝ = Convex.supportFun A (M.adjoint yStar) := by
    rw [← EReal.coe_eq_coe_iff, ha_eq,
      Convex.coe_supportFun_eq_erealSupportFun hAne hAbd (M.adjoint yStar)]
  refine ⟨haA, ?_⟩
  rw [← Convex.coe_supportFun_eq_erealSupportFun hAne hAbd (M.adjoint y), ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  linarith

/-- **One-sided Lipschitz approximate atom identification**: when `A` is bounded,
`Convex.erealSupportFun A (M.adjoint y) ≤ Convex.erealSupportFun A (M.adjoint yStar)`, and
`atomicOpNorm A M * ‖y - yStar‖ ≤ ε`, every exposed atom in direction `M.adjoint yStar` is
`ε`-exposed in direction `M.adjoint y`. -/
theorem exposedAtoms_subset_approxExposedAtoms_of_erealSupportFun_le {A : Set E}
    (hAbd : IsBounded A) {M : E →L[ℝ] F} {y yStar : F}
    (hsup : Convex.erealSupportFun A (M.adjoint y) ≤ Convex.erealSupportFun A (M.adjoint yStar))
    {ε : ℝ} (hε : atomicOpNorm A M * ‖y - yStar‖ ≤ ε) :
    Convex.exposedAtoms A (M.adjoint yStar) ⊆ Convex.approxExposedAtoms A (M.adjoint y) ε := by
  intro a ha
  rw [Convex.mem_exposedAtoms_iff] at ha
  obtain ⟨haA, ha_eq⟩ := ha
  have ha_diff := abs_inner_adjoint_sub_le_atomicOpNorm hAbd M haA yStar y
  have ha_le : ⟪a, M.adjoint yStar⟫_ℝ - ⟪a, M.adjoint y⟫_ℝ ≤ atomicOpNorm A M * ‖y - yStar‖ := by
    have h1 := (le_abs_self _).trans ha_diff
    rwa [norm_sub_rev] at h1
  refine ⟨haA, hsup.trans ?_⟩
  rw [← ha_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

end LipschitzApproxAtoms

/-! ### 4. Generalized Atom Identification (`thm:p0`) -/

section GeneralizedAtomIdentification

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- When `0 < lam`, `A` is bounded, `(xStar, yStar)` is primal–dual optimal for `(P₁)`–`(D₁)`,
and `xStar ≠ 0`, the dual constraint is active at `yStar`:
`Convex.erealSupportFun A (M.adjoint yStar) = (lam : EReal)`. -/
theorem erealSupportFun_adjoint_eq_lam_of_isPrimalDualOpt₁ {A : Set E} {M : E →L[ℝ] F} {f : F → ℝ}
    {b : F} {lam : ℝ} (hlam : 0 < lam) (hAbd : IsBounded A) {xStar : E} {yStar : F}
    (hOpt : IsPrimalDualOpt₁ A M f b lam xStar yStar) (hx0 : xStar ≠ 0) :
    Convex.erealSupportFun A (M.adjoint yStar) = (lam : EReal) := by
  have hx_top : Convex.atomicGauge A xStar ≠ ⊤ := by
    have hp := hOpt.primalObj₁_ne_top
    rw [primalObj₁_def] at hp
    intro htop
    rw [htop, EReal.coe_mul_top_of_pos hlam, EReal.coe_add_top] at hp
    exact hp rfl
  have hAne : A.Nonempty := nonempty_of_atomicGauge_ne_top_of_ne_zero hx_top hx0
  have hg_pos : 0 < (Convex.atomicGauge A xStar).toReal :=
    pos_toReal_atomicGauge_of_ne_zero hAbd hx_top hx0
  have hyStar_top : dualObj₁ f b yStar ≠ ⊤ := hOpt.dualObj₁_ne_top
  have hf_top : TauCeti.fenchelConjugate (innerₗ F) (fun w ↦ (f w : EReal)) yStar ≠ ⊤ :=
    (dualObj₁_ne_top_iff f b yStar).1 hyStar_top
  have hfy : ((-⟪M xStar, yStar⟫_ℝ : ℝ) : EReal) ≤
      (f (b - M xStar) : EReal) + dualObj₁ f b yStar := by
    rw [← EReal.coe_toReal hyStar_top (dualObj₁_ne_bot f b yStar), dualObj₁_toReal b hf_top,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    have h1 := TauCeti.inner_le_add_toReal_fenchelConjugate hf_top (b - M xStar)
    rw [inner_sub_left] at h1
    linarith
  have hsum_eq : (lam : EReal) * Convex.atomicGauge A xStar +
      ((f (b - M xStar) : EReal) + dualObj₁ f b yStar) = 0 := by
    have h2 := hOpt.2
    rw [primalObj₁_def] at h2
    calc (lam : EReal) * Convex.atomicGauge A xStar +
          ((f (b - M xStar) : EReal) + dualObj₁ f b yStar)
        = ((f (b - M xStar) : EReal) + (lam : EReal) * Convex.atomicGauge A xStar) +
            dualObj₁ f b yStar := by ac_rfl
      _ = 0 := h2
  have heq := (ereal_eq_coe_of_le_of_add_eq_zero
    (inner_adjoint_le_smul_atomicGauge' hlam hOpt.1 xStar) hfy hsum_eq).1
  have hinner_eq : ⟪xStar, M.adjoint yStar⟫_ℝ = lam * (Convex.atomicGauge A xStar).toReal := by
    rw [← EReal.coe_toReal hx_top (Convex.atomicGauge_ne_bot A xStar), ← EReal.coe_mul,
      EReal.coe_eq_coe_iff] at heq
    rw [ContinuousLinearMap.adjoint_inner_right]; exact heq.symm
  have hinner_le := inner_le_toReal_atomicGauge_mul_supportFun hAbd hx_top
    (M.adjoint yStar)
  have hlam_le : lam ≤ Convex.supportFun A (M.adjoint yStar) := by
    have hmul : (Convex.atomicGauge A xStar).toReal * lam ≤
        (Convex.atomicGauge A xStar).toReal * Convex.supportFun A (M.adjoint yStar) := by
      linarith
    exact le_of_mul_le_mul_left hmul hg_pos
  refine le_antisymm hOpt.1 ?_
  rw [← Convex.coe_supportFun_eq_erealSupportFun hAne hAbd, EReal.coe_le_coe_iff]
  exact hlam_le

/-- **Exposed-atom inclusion for `(P₁)`–`(D₁)` when `xStar ≠ 0`**: under `0 < L`, `L`-smooth
convex `f`, bounded `A`, `0 < lam`, primal–dual optimality
`IsPrimalDualOpt₁ A M f b lam xStar yStar` with `xStar ≠ 0`, and `(D₁)`-feasible `y` with
`dualObj₁ f b y ≠ ⊤`, `Convex.exposedAtoms A (M.adjoint yStar)` is contained in
`Convex.approxExposedAtoms A (M.adjoint y) (epsTol₁ A M L f b y yStar)`. -/
theorem exposedAtoms_subset_approxExposedAtoms_epsTol₁_of_ne_zero {A : Set E} {M : E →L[ℝ] F}
    {L : ℝ} {f : F → ℝ} {g : F → F} (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f g) (hAbd : IsBounded A) {b : F} {lam : ℝ}
    (hlam : 0 < lam) {xStar : E} {yStar : F} (hOpt : IsPrimalDualOpt₁ A M f b lam xStar yStar)
    (hx0 : xStar ≠ 0) {y : F} (hy : dualFeas₁ A M lam y) (hy_top : dualObj₁ f b y ≠ ⊤) :
    Convex.exposedAtoms A (M.adjoint yStar) ⊆
      Convex.approxExposedAtoms A (M.adjoint y) (epsTol₁ A M L f b y yStar) := by
  have hsup : Convex.erealSupportFun A (M.adjoint y) ≤
      Convex.erealSupportFun A (M.adjoint yStar) := by
    rw [erealSupportFun_adjoint_eq_lam_of_isPrimalDualOpt₁ hlam hAbd hOpt hx0]
    exact hy
  have hnorm := norm_sub_le_sqrt_dualGap₁ hL hf hLip (hOpt.isDualOpt₁ hlam)
    hOpt.dualObj₁_ne_top hy hy_top
  have hε : atomicOpNorm A M * ‖y - yStar‖ ≤ epsTol₁ A M L f b y yStar := by
    rw [epsTol₁_def]
    exact mul_le_mul_of_nonneg_left hnorm (atomicOpNorm_nonneg A M)
  exact exposedAtoms_subset_approxExposedAtoms_of_erealSupportFun_le hAbd hsup hε

/-- **Generalized atom identification for `(P₁)`–`(D₁)`**: under `0 < L`, `L`-smooth convex `f`,
bounded `A`, `0 < lam`, primal–dual optimality `IsPrimalDualOpt₁ A M f b lam xStar yStar`,
`(D₁)`-feasible `y` with `dualObj₁ f b y ≠ ⊤`, and atomic support `S` of `xStar`,
`S ⊆ Convex.approxExposedAtoms A (M.adjoint y) (epsTol₁ A M L f b y yStar)`. -/
theorem subset_approxExposedAtoms_epsTol₁ {A : Set E} {M : E →L[ℝ] F} {L : ℝ} {f : F → ℝ}
    {g : F → F} (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f g) (hAbd : IsBounded A) {b : F} {lam : ℝ}
    (hlam : 0 < lam) {xStar : E} {yStar : F} (hOpt : IsPrimalDualOpt₁ A M f b lam xStar yStar)
    {y : F} (hy : dualFeas₁ A M lam y) (hy_top : dualObj₁ f b y ≠ ⊤) {S : Set E}
    (hS : Convex.IsAtomicSupport A xStar S) :
    S ⊆ Convex.approxExposedAtoms A (M.adjoint y) (epsTol₁ A M L f b y yStar) := by
  by_cases hx0 : xStar = 0
  · subst hx0
    rw [isAtomicSupport_zero_eq_empty hS]
    exact Set.empty_subset _
  · exact (subset_exposedAtoms_of_isPrimalDualOpt₁ hlam hOpt hS).trans
      (exposedAtoms_subset_approxExposedAtoms_epsTol₁_of_ne_zero hL hf hLip hAbd hlam hOpt hx0 hy
        hy_top)

/-- **Exposed-atom inclusion for `(P₂)`–`(D₂)`**: under `0 < L`, `L`-smooth convex `f`, nonempty
bounded `A`, `0 ≤ τ`, `(D₂)`-optimal `yStar` with `dualObj₂ A M f b τ yStar ≠ ⊤`, and `y` with
`dualObj₂ A M f b τ y ≠ ⊤`, `Convex.exposedAtoms A (M.adjoint yStar)` is contained in
`Convex.approxExposedAtoms A (M.adjoint y) (epsTol₂ A M L f b τ y yStar)`. -/
theorem exposedAtoms_subset_approxExposedAtoms_epsTol₂ {A : Set E} {M : E →L[ℝ] F} {L : ℝ}
    {f : F → ℝ} {g : F → F} (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f g) (hAne : A.Nonempty) (hAbd : IsBounded A) {b : F}
    {τ : ℝ} (hτ : 0 ≤ τ) {yStar : F} (hOpt : IsDualOpt₂ A M f b τ yStar)
    (hyStar_top : dualObj₂ A M f b τ yStar ≠ ⊤) {y : F} (hy_top : dualObj₂ A M f b τ y ≠ ⊤) :
    Convex.exposedAtoms A (M.adjoint yStar) ⊆
      Convex.approxExposedAtoms A (M.adjoint y) (epsTol₂ A M L f b τ y yStar) := by
  have hnorm := norm_sub_le_sqrt_dualGap₂ hL hf hLip hAne hAbd hτ hOpt hyStar_top hy_top
  have hε : 2 * atomicOpNorm A M * ‖y - yStar‖ ≤ epsTol₂ A M L f b τ y yStar := by
    rw [epsTol₂_def]
    exact mul_le_mul_of_nonneg_left hnorm (mul_nonneg two_pos.le (atomicOpNorm_nonneg A M))
  exact exposedAtoms_subset_approxExposedAtoms_of_norm_sub hAbd hε

/-- **Generalized atom identification for `(P₂)`–`(D₂)`**: under `0 < L`, `L`-smooth convex `f`,
bounded `A` with `0 ∈ convexHull ℝ A`, primal–dual optimality
`IsPrimalDualOpt₂ A M f b τ xStar yStar`, `y` with `dualObj₂ A M f b τ y ≠ ⊤`, and atomic
support `S` of `xStar`,
`S ⊆ Convex.approxExposedAtoms A (M.adjoint y) (epsTol₂ A M L f b τ y yStar)`. -/
theorem subset_approxExposedAtoms_epsTol₂ {A : Set E} {M : E →L[ℝ] F} {L : ℝ} {f : F → ℝ}
    {g : F → F} (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f g) (hAbd : IsBounded A) (h0 : (0 : E) ∈ convexHull ℝ A)
    {b : F} {τ : ℝ} {xStar : E} {yStar : F} (hOpt : IsPrimalDualOpt₂ A M f b τ xStar yStar)
    {y : F} (hy_top : dualObj₂ A M f b τ y ≠ ⊤) {S : Set E}
    (hS : Convex.IsAtomicSupport A xStar S) :
    S ⊆ Convex.approxExposedAtoms A (M.adjoint y) (epsTol₂ A M L f b τ y yStar) := by
  have hAne : A.Nonempty := convexHull_nonempty_iff.1 ⟨0, h0⟩
  have hτ : 0 ≤ τ := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_zero]
    exact (Convex.atomicGauge_nonneg A xStar).trans hOpt.1
  exact (subset_exposedAtoms_of_isPrimalDualOpt₂ h0 hAbd hOpt hS).trans
    (exposedAtoms_subset_approxExposedAtoms_epsTol₂ hL hf hLip hAne hAbd hτ
      (hOpt.isDualOpt₂ h0 (.inr hAbd)) hOpt.dualObj₂_ne_top hy_top)

/-- **Exposed-atom inclusion for `(P₃)`–`(D₃)`**: under `0 < L`, `L`-smooth convex `f`, bounded `A`,
joint `(D₃)` optimality `IsDualOpt₃WithBeta A M f b α yStar betaStar` with finite objective,
bracket bounds `0 < betaLo ≤ betaStar ≤ betaHi`, and `(D₃)`-feasible `y` with finite objectives
at `betaLo` and `betaHi`, `Convex.exposedAtoms A (M.adjoint yStar)` is contained in
`Convex.approxExposedAtoms A (M.adjoint y) (epsTol₃ A M L f b α betaLo betaHi y yStar betaStar)`. -/
theorem exposedAtoms_subset_approxExposedAtoms_epsTol₃ {A : Set E} {M : E →L[ℝ] F} {L : ℝ}
    {f : F → ℝ} {g : F → F} (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f g) (hAbd : IsBounded A) {b : F} {α : ℝ} {yStar : F}
    {betaStar betaLo betaHi : ℝ} (hOpt : IsDualOpt₃WithBeta A M f b α yStar betaStar)
    (hyStar_top : dualObj₃Param f b α yStar betaStar ≠ ⊤) (hbetaLo : 0 < betaLo)
    (hLo_le : betaLo ≤ betaStar) (hHi_le : betaStar ≤ betaHi) {y : F} (hy : dualFeas₃ A M y)
    (hLo_top : dualObj₃Param f b α y betaLo ≠ ⊤) (hHi_top : dualObj₃Param f b α y betaHi ≠ ⊤) :
    Convex.exposedAtoms A (M.adjoint yStar) ⊆
      Convex.approxExposedAtoms A (M.adjoint y)
        (epsTol₃ A M L f b α betaLo betaHi y yStar betaStar) := by
  have hnorm := norm_sub_le_sqrt_dualGap₃Param hL hf hLip hOpt hyStar_top hbetaLo hLo_le hHi_le hy
    hLo_top hHi_top
  have hε : 2 * atomicOpNorm A M * ‖y - yStar‖ ≤
      epsTol₃ A M L f b α betaLo betaHi y yStar betaStar := by
    rw [epsTol₃_def]
    exact mul_le_mul_of_nonneg_left hnorm (mul_nonneg two_pos.le (atomicOpNorm_nonneg A M))
  exact exposedAtoms_subset_approxExposedAtoms_of_norm_sub hAbd hε

/-- **Generalized atom identification for `(P₃)`–`(D₃)`**: under `0 < L`, `L`-smooth convex `f`,
bounded `A`, primal–dual optimality `IsPrimalDualOpt₃ A M f b α xStar yStar betaStar`, bracket
bounds `0 < betaLo ≤ betaStar ≤ betaHi`, `(D₃)`-feasible `y` with finite objectives at `betaLo` and
`betaHi`, and atomic support `S` of `xStar`, `S` is contained in
`Convex.approxExposedAtoms A (M.adjoint y) (epsTol₃ A M L f b α betaLo betaHi y yStar betaStar)`. -/
theorem subset_approxExposedAtoms_epsTol₃ {A : Set E} {M : E →L[ℝ] F} {L : ℝ} {f : F → ℝ}
    {g : F → F} (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f g) (hAbd : IsBounded A) {b : F} {α : ℝ} {xStar : E}
    {yStar : F} {betaStar betaLo betaHi : ℝ}
    (hOpt : IsPrimalDualOpt₃ A M f b α xStar yStar betaStar)
    (hbetaLo : 0 < betaLo) (hLo_le : betaLo ≤ betaStar) (hHi_le : betaStar ≤ betaHi)
    {y : F} (hy : dualFeas₃ A M y) (hLo_top : dualObj₃Param f b α y betaLo ≠ ⊤)
    (hHi_top : dualObj₃Param f b α y betaHi ≠ ⊤) {S : Set E}
    (hS : Convex.IsAtomicSupport A xStar S) :
    S ⊆ Convex.approxExposedAtoms A (M.adjoint y)
      (epsTol₃ A M L f b α betaLo betaHi y yStar betaStar) :=
  (subset_exposedAtoms_of_isPrimalDualOpt₃ hOpt hS).trans
    (exposedAtoms_subset_approxExposedAtoms_epsTol₃ hL hf hLip hAbd hOpt.isDualOpt₃WithBeta
      hOpt.dualObj₃Param_ne_top hbetaLo hLo_le hHi_le hy hLo_top hHi_top)

end GeneralizedAtomIdentification

/-! ### 5. Boundary Witness at `xStar = 0` for `(P₁)`–`(D₁)` -/

section BoundaryWitness

/-- **Concrete 1-D witness showing `xStar ≠ 0` is sharp for exposed-atom inclusion in `(P₁)`**:
with `A = {-1, 1}`, `M = id`, `f w = ‖w‖ ^ 2 / 2` (`L = 1`), `b = 0`, `lam = 1`, optimal pair
`xStar = 0, yStar = 0`, and `(D₁)`-feasible `y = 2⁻¹`, all standing hypotheses of `(P₁)`–`(D₁)`
hold, yet `Convex.erealSupportFun A (M.adjoint yStar) ≠ (1 : EReal)` and
`Convex.exposedAtoms A (M.adjoint yStar)` is not contained in
`Convex.approxExposedAtoms A (M.adjoint y) (epsTol₁ A M 1 f 0 y yStar)`. -/
theorem not_exposedAtoms_subset_approxExposedAtoms_epsTol₁_at_zero :
    let A : Set ℝ := {-1, 1}
    let M : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let f : ℝ → ℝ := fun w ↦ ‖w‖ ^ 2 / 2
    let y : ℝ := 2⁻¹
    ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad 1 f id ∧ IsBounded A ∧
      IsPrimalDualOpt₁ A M f 0 1 0 0 ∧ dualFeas₁ A M 1 y ∧ dualObj₁ f 0 y ≠ ⊤ ∧
      Convex.erealSupportFun A (M.adjoint (0 : ℝ)) ≠ (1 : EReal) ∧
      ¬ (Convex.exposedAtoms A (M.adjoint (0 : ℝ)) ⊆
          Convex.approxExposedAtoms A (M.adjoint y) (epsTol₁ A M 1 f 0 y 0)) := by
  let A : Set ℝ := {-1, 1}
  let M : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let f : ℝ → ℝ := fun w ↦ ‖w‖ ^ 2 / 2
  let y : ℝ := 2⁻¹
  have hf_conv : ConvexOn ℝ Set.univ f := by
    simpa [f, div_eq_inv_mul, Real.norm_eq_abs, sq_abs] using
      TauCeti.convexOn_half_mul_norm_sq (H := ℝ) zero_le_one
  have hf_lip : TauCeti.HasLipschitzGrad 1 f id := TauCeti.hasLipschitzGrad_half_norm_sq
  have hAbd : IsBounded A := ((finite_singleton (1 : ℝ)).insert (-1)).isBounded
  have hconj : ∀ w : ℝ,
      TauCeti.fenchelConjugate (innerₗ ℝ) (fun u ↦ (f u : EReal)) w =
        (((1 / (2 * (1 : ℝ))) * ‖w‖ ^ 2 : ℝ) : EReal) := by
    intro w
    have heq := TauCeti.fenchelConjugate_half_mul_norm_sq (H := ℝ) (L := 1) zero_lt_one w
    simpa [f, div_eq_inv_mul, mul_comm] using heq
  have hsup0 : Convex.erealSupportFun A (M.adjoint (0 : ℝ)) = 0 := by
    rw [map_zero, Convex.erealSupportFun_eq_iSup]
    refine le_antisymm (iSup₂_le fun a _ ↦ by simp) ?_
    exact le_iSup₂_of_le (-1 : ℝ) (by simp [A]) (by simp)
  have hMadj : M.adjoint y = y := by
    rw [show M = ContinuousLinearMap.id ℝ ℝ from rfl, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply]
  have hsup_y : Convex.erealSupportFun A (M.adjoint y) = (y : EReal) := by
    rw [hMadj, Convex.erealSupportFun_eq_iSup]
    refine le_antisymm (iSup₂_le fun a ha ↦ ?_) ?_
    · rw [EReal.coe_le_coe_iff]
      rcases ha with rfl | rfl
      · norm_num [y]
      · simp [y]
    · exact le_iSup₂_of_le (1 : ℝ) (by simp [A]) (by simp [y])
  have hopt : IsPrimalDualOpt₁ A M f 0 1 0 0 := by
    refine ⟨?_, ?_⟩
    · rw [dualFeas₁_iff, hsup0]; exact zero_le_one
    · rw [primalObj₁_def, dualObj₁_def, hconj 0]
      simp [f]
  have hy_feas : dualFeas₁ A M 1 y := by
    rw [dualFeas₁_iff, hsup_y, EReal.coe_le_coe_iff]
    norm_num [y]
  have hy_top : dualObj₁ f 0 y ≠ ⊤ := by
    rw [dualObj₁_def, hconj y, inner_zero_left, EReal.coe_zero, sub_zero]
    exact EReal.coe_ne_top _
  have hnorm_M : atomicOpNorm A M = 1 := by
    rw [atomicOpNorm_def]
    have himg : (fun a ↦ ‖M a‖) '' A = {1} := by
      ext r
      simp only [mem_image, mem_singleton_iff, M, ContinuousLinearMap.id_apply]
      refine ⟨?_, fun h ↦ ⟨1, Or.inr rfl, by simpa using h.symm⟩⟩
      rintro ⟨a, rfl | rfl, rfl⟩ <;> norm_num
    rw [himg, csSup_singleton]
  have heps : epsTol₁ A M 1 f 0 y 0 = 2⁻¹ := by
    rw [epsTol₁_def, hnorm_M, one_mul, dualObj₁_def, dualObj₁_def, hconj y, hconj 0]
    simp only [inner_zero_left, EReal.coe_zero, sub_zero, mul_one, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, EReal.toReal_coe]
    norm_num [y]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hnot_sub : ¬ (Convex.exposedAtoms A (M.adjoint (0 : ℝ)) ⊆
      Convex.approxExposedAtoms A (M.adjoint y) (epsTol₁ A M 1 f 0 y 0)) := by
    intro hsub
    have hmem0 : (-1 : ℝ) ∈ Convex.exposedAtoms A (M.adjoint (0 : ℝ)) := by
      rw [Convex.mem_exposedAtoms_iff, hsup0]
      exact ⟨by simp [A], by simp⟩
    have hmem_y := hsub hmem0
    rw [Convex.mem_approxExposedAtoms_iff, heps, hsup_y, hMadj, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hmem_y
    simp only [RCLike.inner_apply, conj_trivial, mul_neg, mul_one] at hmem_y
    norm_num [y] at hmem_y
  refine ⟨hf_conv, hf_lip, hAbd, hopt, hy_feas, hy_top, ?_, hnot_sub⟩
  rw [hsup0, ← EReal.coe_zero, ← EReal.coe_one, ne_eq, EReal.coe_eq_coe_iff]
  norm_num

end BoundaryWitness

end Papers.arxiv_2107_11373

end
