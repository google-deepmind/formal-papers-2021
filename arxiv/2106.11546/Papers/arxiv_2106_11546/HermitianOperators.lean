module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiho Oi, "ISOMETRIES AND HERMITIAN
   OPERATORS ON SPACES OF VECTOR-VALUED LIPSCHITZ MAPS", arXiv:2106.11546,
   https://arxiv.org/abs/2106.11546, DOI: https://doi.org/10.1017/s1474748023000415. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11546.Defs

import PaperLib.Analysis.NormedSpace.LumerGiles
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Module.DualitySet

/-!
# Characterization of Hermitian Operators on Vector-Valued Lipschitz Spaces

This module formalizes Section 2 of Shiho Oi, *"Isometries and hermitian operators on spaces of
vector-valued Lipschitz maps"* (`arXiv:2106.11546v2`), proving under standard Lean axioms that a
continuous `ℂ`-linear operator `T : LipschitzSum X E →L[ℂ] LipschitzSum X E` on the Lipschitz
space over a compact metric space `X` taking values in a complex Banach space `E` is Hermitian if
and only if it is a generalized composition operator `T F x = φ (F x)` for a Hermitian operator
`φ : E →L[ℂ] E`.

## Main declarations

* `Papers.arxiv_2106_11546.lemma_empty`: nonemptiness of the norm-attaining peak set `peakSet G`
  for every `G : LipschitzSum X E` when `X` is a nontrivial compact metric space.
* `Papers.arxiv_2106_11546.peakChoice`, `Papers.arxiv_2106_11546.peakChoice_mem_peakSet`,
  `Papers.arxiv_2106_11546.peakChoice_smul`: ray-invariant choice function selecting a point in
  `peakSet G`.
* `Papers.arxiv_2106_11546.psiSemiInnerProduct`,
  `Papers.arxiv_2106_11546.isSemiInnerProduct_psiSemiInnerProduct`: de Leeuw pullback pairing
  `[\cdot, \cdot]_{\Psi L}` on `LipschitzSum X E`, satisfying Lumer's semi-inner-product axioms
  for every peak selector and Lumer–Giles `NormedSpace.IsSemiInnerProduct ℂ` whenever `Ψ` is
  ray-invariant (`Ψ (c • G) = Ψ G` for `c ≠ 0`).
* `Papers.arxiv_2106_11546.lemma_tako`: every Hermitian operator on `LipschitzSum X E` maps
  constant functions `LipschitzSum.const e` to constant functions.
* `Papers.arxiv_2106_11546.inducedOp`, `Papers.arxiv_2106_11546.const_inducedOp`,
  `Papers.arxiv_2106_11546.inducedOp_apply`,
  `Papers.arxiv_2106_11546.isHermitianOperator_inducedOp`: the induced Hermitian operator
  `φ : E →L[ℂ] E` satisfying `T (const e) = const (φ e)`.
* `Papers.arxiv_2106_11546.compOp`, `Papers.arxiv_2106_11546.isHermitianOperator_compOp`,
  `Papers.arxiv_2106_11546.theorem_hermitian`: complete characterization of Hermitian operators
  on `LipschitzSum X E`.

## Source correspondence

* `main.tex` (`arXiv:2106.11546v2`), Section 2:
  - Lemma `` (L381–393): `lemma_empty`.
  - Choice function `Ψ` and pairing `` (L394–403): `peakChoice`,
    `psiSemiInnerProduct`, `isSemiInnerProduct_psiSemiInnerProduct`.
  - Lemma `` (L405–456): `lemma_tako`.
  - Induced Hermitian operator `` (L458–467): `inducedOp`, `const_inducedOp`,
    `inducedOp_apply`, `isHermitianOperator_inducedOp`.
  - Theorem `` (``, L470–684): `compOp`,
    `isHermitianOperator_compOp`, `theorem_hermitian`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_11546

open Filter Function Set PaperLib
open scoped Topology

section PeakSetAndSemiInnerProduct

/-- Scaling a Lipschitz map by a nonzero complex scalar preserves its norm-attaining peak set
`peakSet`. -/
theorem peakSet_smul {X E : Type*} [MetricSpace X] [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {c : ℂ} (hc : c ≠ 0) (G : LipschitzSum X E) :
    peakSet (c • G) = peakSet G := by
  ext t
  have hnc : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  simp only [mem_peakSet_iff, map_smul, smul_apply, norm_smul]
  exact ⟨fun ht ↦ mul_left_cancel₀ hnc ht, fun ht ↦ by rw [ht]⟩

private lemma exists_stoneCech_max_unimodular {X E : Type*} [MetricSpace X] [Nontrivial X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (G : LipschitzSum X E) :
    ∃ (ξ : StoneCech (wx X × es E)) (α : ℂ),
      ‖α‖ = 1 ∧ α * tildeExtend G ξ = (G.lipConst : ℂ) := by
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne X
  have _ : Nonempty (StoneCech (wx X × es E)) :=
    ⟨stoneCechUnit (⟨(x₁, x₂), hne⟩, ⟨0, by simp⟩)⟩
  obtain ⟨ξ, -, hξ⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (tildeExtend G).continuous.norm.continuousOn
  have htilde_norm : ‖tildeExtend G ξ‖ = G.lipConst := by
    rw [← norm_tildeExtend_eq G]
    exact le_antisymm (ContinuousMap.norm_coe_le_norm _ _)
      ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun η ↦ hξ (mem_univ η))
  let α : ℂ := if tildeExtend G ξ = 0 then 1 else star (tildeExtend G ξ) / ‖tildeExtend G ξ‖
  have hα_norm : ‖α‖ = 1 := by
    dsimp [α]
    split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hα_mul : α * tildeExtend G ξ = (G.lipConst : ℂ) := by
    dsimp [α]
    split_ifs with h0
    · rw [h0, mul_zero, ← htilde_norm, h0, norm_zero, Complex.ofReal_zero]
    · have hn : (‖tildeExtend G ξ‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [div_mul_eq_mul_div, RCLike.conj_mul, sq, htilde_norm]
      exact mul_div_cancel_right₀ (G.lipConst : ℂ) (htilde_norm ▸ hn)
  exact ⟨ξ, α, hα_norm, hα_mul⟩

/-- Lemma (``): on a nontrivial compact metric space `X`, the peak set `peakSet G`
is nonempty for every `G : LipschitzSum X E`. -/
theorem lemma_empty {X E : Type*} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (G : LipschitzSum X E) :
    (peakSet G).Nonempty := by
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne X
  let ξ₀ : StoneCech (wx X × es E) :=
    stoneCechUnit (⟨(x₁, x₂), hne⟩, ⟨0, by simp⟩)
  by_cases hG : G = 0
  · refine ⟨(x₁, ξ₀, ⟨0, by simp⟩), ?_⟩
    subst hG
    simp
  · have _ : Nonempty X := ⟨x₁⟩
    have hsup_pos : 0 < G.supNorm := by
      by_contra hle
      push Not at hle
      have h0 : G.supNorm = 0 := le_antisymm hle G.supNorm_nonneg
      exact hG (LipschitzSum.ext fun x ↦ norm_eq_zero.mp
        (le_antisymm (h0 ▸ G.norm_apply_le_supNorm x) (norm_nonneg _)))
    obtain ⟨x₀, -, hx₀⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty G.continuous.norm.continuousOn
    have hGx₀ : ‖G x₀‖ = G.supNorm := le_antisymm (G.norm_apply_le_supNorm x₀)
      ((G.supNorm_le_iff (norm_nonneg _)).mpr fun x ↦ hx₀ (mem_univ x))
    obtain ⟨ξ, α, hα_norm, hα_mul⟩ := exists_stoneCech_max_unimodular G
    let eVal : E := (α / (G.supNorm : ℂ)) • G x₀
    have heVal_norm : ‖eVal‖ = 1 := by
      dsimp [eVal]
      rw [norm_smul, norm_div, hα_norm, Complex.norm_real, Real.norm_of_nonneg hsup_pos.le,
        hGx₀, one_div, inv_mul_cancel₀ hsup_pos.ne']
    let e : unitBall E := ⟨eVal, mem_closedBall_zero_iff.mpr heVal_norm.le⟩
    refine ⟨(x₀, ξ, e), ?_⟩
    rw [mem_peakSet_iff]
    have hval : gammaMap G (x₀, ξ, e) =
        ((1 + G.lipConst / G.supNorm : ℝ) : ℂ) • G x₀ := by
      simp only [gammaMap_apply, e, eVal]
      rw [smul_smul, show tildeExtend G ξ * (α / (G.supNorm : ℂ)) =
          ((G.lipConst / G.supNorm : ℝ) : ℂ) by
        rw [mul_div_assoc', mul_comm (tildeExtend G ξ) α, hα_mul]; push_cast; rfl]
      conv_lhs =>
        lhs
        rw [← one_smul ℂ (G x₀)]
      rw [← add_smul, Complex.ofReal_add, Complex.ofReal_one]
    rw [hval, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity [hsup_pos, G.lipConst_nonneg]), hGx₀,
      add_mul, one_mul, div_mul_cancel₀ _ hsup_pos.ne',
      LipschitzSum.norm_eq_supNorm_add_lipConst]

private def peakRayRel {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] (G₁ G₂ : {G : LipschitzSum X E // G ≠ 0}) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ G₂.1 = c • G₁.1

private lemma peakRayRel_equivalence {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] :
    Equivalence (peakRayRel (X := X) (E := E)) where
  refl G := ⟨1, one_ne_zero, (one_smul ℂ G.1).symm⟩
  symm := by
    rintro G₁ G₂ ⟨c, hc, h⟩
    exact ⟨c⁻¹, inv_ne_zero hc, by rw [h, inv_smul_smul₀ hc]⟩
  trans := by
    rintro G₁ G₂ G₃ ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩
    exact ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, by rw [h₂, h₁, smul_smul]⟩

private def peakRaySetoid {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] : Setoid {G : LipschitzSum X E // G ≠ 0} :=
  ⟨peakRayRel, peakRayRel_equivalence⟩

private noncomputable def peakRayRep {X E : Type*} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (q : Quotient (peakRaySetoid (X := X) (E := E))) :
    X × StoneCech (wx X × es E) × unitBall E :=
  Classical.choose (lemma_empty (Quotient.out q).1)

private lemma peakRayRep_mem_peakSet {X E : Type*} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (q : Quotient (peakRaySetoid (X := X) (E := E))) :
    peakRayRep q ∈ peakSet (Quotient.out q).1 :=
  Classical.choose_spec (lemma_empty (Quotient.out q).1)

/-- Projective-ray-invariant choice function `Ψ : LipschitzSum X E → X × β(wx X × es E) × 𝔹(E)`
selecting a peak point `Ψ G ∈ peakSet G` for every `G : LipschitzSum X E`. -/
noncomputable def peakChoice {X E : Type*} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (G : LipschitzSum X E) :
    X × StoneCech (wx X × es E) × unitBall E := by
  classical
  exact if hG : G = 0 then Classical.choose (lemma_empty (0 : LipschitzSum X E))
  else peakRayRep (Quotient.mk peakRaySetoid ⟨G, hG⟩)

/-- Every value `peakChoice G` lies in the norm-attaining peak set `peakSet G`. -/
theorem peakChoice_mem_peakSet {X E : Type*} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (G : LipschitzSum X E) :
    peakChoice G ∈ peakSet G := by
  classical
  by_cases hG : G = 0
  · subst hG
    simp only [peakChoice, ↓reduceDIte]
    exact Classical.choose_spec (lemma_empty (0 : LipschitzSum X E))
  · simp only [peakChoice, hG, ↓reduceDIte]
    have hspec := peakRayRep_mem_peakSet (Quotient.mk peakRaySetoid ⟨G, hG⟩)
    obtain ⟨c, hc, hrel⟩ :=
      Quotient.exact (Quotient.out_eq (Quotient.mk peakRaySetoid ⟨G, hG⟩))
    have hsmul : G = c • (Quotient.out (Quotient.mk peakRaySetoid ⟨G, hG⟩)).1 := hrel
    rwa [← peakSet_smul hc, ← hsmul] at hspec

/-- Ray invariance of `peakChoice`: `peakChoice (c • G) = peakChoice G` for all `c ≠ 0`. -/
theorem peakChoice_smul {X E : Type*} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {c : ℂ} (hc : c ≠ 0) (G : LipschitzSum X E) :
    peakChoice (c • G) = peakChoice G := by
  classical
  by_cases hG : G = 0
  · subst hG
    simp
  · have hcG : c • G ≠ 0 := smul_ne_zero hc hG
    have hq : Quotient.mk peakRaySetoid ⟨c • G, hcG⟩ =
        Quotient.mk peakRaySetoid ⟨G, hG⟩ :=
      (Quotient.sound (⟨c, hc, rfl⟩ : peakRayRel ⟨G, hG⟩ ⟨c • G, hcG⟩)).symm
    simp only [peakChoice, hG, hcG, ↓reduceDIte]
    exact congrArg peakRayRep hq

/-- The de Leeuw pullback pairing `[F, G]_{Ψ L} = [Γ F (Ψ G), Γ G (Ψ G)]_E` induced by a peak
selector `Ψ` and a Lumer–Giles semi-inner product `s` on `E`. -/
noncomputable def psiSemiInnerProduct {X E : Type*} [MetricSpace X] [SeminormedAddCommGroup E]
    [NormedSpace ℂ E]
    (Ψ : LipschitzSum X E → X × StoneCech (wx X × es E) × unitBall E)
    (s : E → E → ℂ) (F G : LipschitzSum X E) : ℂ :=
  s (gammaMap F (Ψ G)) (gammaMap G (Ψ G))

/-- Definitional unfolding of `psiSemiInnerProduct`. -/
theorem psiSemiInnerProduct_def {X E : Type*} [MetricSpace X] [SeminormedAddCommGroup E]
    [NormedSpace ℂ E]
    (Ψ : LipschitzSum X E → X × StoneCech (wx X × es E) × unitBall E)
    (s : E → E → ℂ) :
    psiSemiInnerProduct Ψ s = fun F G ↦ s (gammaMap F (Ψ G)) (gammaMap G (Ψ G)) := by
  rfl

/-- Evaluation formula for `psiSemiInnerProduct`. -/
@[simp, grind =]
theorem psiSemiInnerProduct_apply {X E : Type*} [MetricSpace X] [SeminormedAddCommGroup E]
    [NormedSpace ℂ E]
    (Ψ : LipschitzSum X E → X × StoneCech (wx X × es E) × unitBall E)
    (s : E → E → ℂ) (F G : LipschitzSum X E) :
    psiSemiInnerProduct Ψ s F G = s (gammaMap F (Ψ G)) (gammaMap G (Ψ G)) := by
  rfl

section LumerAndGilesProperties

variable {X E : Type*} [MetricSpace X] [SeminormedAddCommGroup E] [NormedSpace ℂ E]

/-- Additivity in the first argument of `psiSemiInnerProduct`. -/
theorem psiSemiInnerProduct_add_left
    (Ψ : LipschitzSum X E → X × StoneCech (wx X × es E) × unitBall E)
    {s : E → E → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    (F₁ F₂ G : LipschitzSum X E) :
    psiSemiInnerProduct Ψ s (F₁ + F₂) G =
      psiSemiInnerProduct Ψ s F₁ G + psiSemiInnerProduct Ψ s F₂ G := by
  simp only [psiSemiInnerProduct_apply, map_add, add_apply]
  exact hs.add_left _ _ _

/-- Complex linearity in the first argument of `psiSemiInnerProduct`. -/
theorem psiSemiInnerProduct_smul_left
    (Ψ : LipschitzSum X E → X × StoneCech (wx X × es E) × unitBall E)
    {s : E → E → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    (c : ℂ) (F G : LipschitzSum X E) :
    psiSemiInnerProduct Ψ s (c • F) G = c * psiSemiInnerProduct Ψ s F G := by
  simp only [psiSemiInnerProduct_apply, map_smul, smul_apply]
  exact hs.smul_left _ _ _

/-- Diagonal norm compatibility `[G, G]_{Ψ L} = ‖G‖^2` whenever `Ψ G ∈ peakSet G`. -/
theorem psiSemiInnerProduct_apply_self
    {Ψ : LipschitzSum X E → X × StoneCech (wx X × es E) × unitBall E}
    (hΨ : ∀ G, Ψ G ∈ peakSet G) {s : E → E → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    (G : LipschitzSum X E) :
    psiSemiInnerProduct Ψ s G G = (‖G‖ : ℂ) ^ 2 := by
  rw [psiSemiInnerProduct_apply, hs.apply_self, mem_peakSet_iff.mp (hΨ G)]
  simp only [Complex.coe_algebraMap]

/-- Cauchy–Schwarz bound `‖[F, G]_{Ψ L}‖ ≤ ‖F‖ * ‖G‖`. -/
theorem norm_psiSemiInnerProduct_le
    (Ψ : LipschitzSum X E → X × StoneCech (wx X × es E) × unitBall E)
    {s : E → E → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    (F G : LipschitzSum X E) :
    ‖psiSemiInnerProduct Ψ s F G‖ ≤ ‖F‖ * ‖G‖ := by
  calc ‖psiSemiInnerProduct Ψ s F G‖
    _ = ‖s (gammaMap F (Ψ G)) (gammaMap G (Ψ G))‖ := rfl
    _ ≤ ‖gammaMap F (Ψ G)‖ * ‖gammaMap G (Ψ G)‖ := hs.norm_le _ _
    _ ≤ ‖F‖ * ‖G‖ := mul_le_mul
        ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans (norm_gammaMap_le F))
        ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans (norm_gammaMap_le G))
        (norm_nonneg _) (norm_nonneg _)

/-- For any Hermitian operator `T` and any peak point `t ∈ peakSet G`, `s (Γ (T G) t) (Γ G t)`
is real. -/
theorem isHermitianOperator_psi_im_eq_zero {T : LipschitzSum X E →L[ℂ] LipschitzSum X E}
    (hT : NormedSpace.IsHermitianOperator T) {s : E → E → ℂ}
    (hs : NormedSpace.IsSemiInnerProduct ℂ s) {G : LipschitzSum X E}
    {t : X × StoneCech (wx X × es E) × unitBall E} (ht : t ∈ peakSet G) :
    (s (gammaMap (T G) t) (gammaMap G t)).im = 0 := by
  let f : StrongDual ℂ (LipschitzSum X E) :=
    LinearMap.mkContinuous
      { toFun := fun F ↦ s (gammaMap F t) (gammaMap G t)
        map_add' := fun F₁ F₂ ↦ by
          simp only [map_add, add_apply]
          exact hs.add_left _ _ _
        map_smul' := fun c F ↦ by
          simp only [map_smul, smul_apply, RingHom.id_apply, smul_eq_mul]
          exact hs.smul_left _ _ _ }
      ‖G‖ fun F ↦ by
        calc ‖s (gammaMap F t) (gammaMap G t)‖
          _ ≤ ‖gammaMap F t‖ * ‖gammaMap G t‖ := hs.norm_le _ _
          _ ≤ ‖F‖ * ‖G‖ := mul_le_mul
              ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans (norm_gammaMap_le F))
              (mem_peakSet_iff.mp ht).le (norm_nonneg _) (norm_nonneg _)
          _ = ‖G‖ * ‖F‖ := mul_comm _ _
  have hf : f ∈ TauCeti.dualitySet ℂ G := by
    rw [TauCeti.mem_dualitySet_iff_norm_le]
    refine ⟨?_, f.opNorm_le_bound (norm_nonneg _) fun F ↦ ?_⟩
    · change s (gammaMap G t) (gammaMap G t) = (‖G‖ : ℂ) ^ 2
      rw [hs.apply_self, mem_peakSet_iff.mp ht]
      simp only [Complex.coe_algebraMap]
    · calc ‖f F‖
        _ = ‖s (gammaMap F t) (gammaMap G t)‖ := rfl
        _ ≤ ‖gammaMap F t‖ * ‖gammaMap G t‖ := hs.norm_le _ _
        _ ≤ ‖F‖ * ‖G‖ := mul_le_mul
            ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans (norm_gammaMap_le F))
            (mem_peakSet_iff.mp ht).le (norm_nonneg _) (norm_nonneg _)
        _ = ‖G‖ * ‖F‖ := mul_comm _ _
  exact NormedSpace.isHermitianOperator_iff_forall_dualitySet.mp hT G f hf

/-- If `Ψ` is peak-selecting (`Ψ G ∈ peakSet G`) and ray-invariant (`Ψ (c • G) = Ψ G` for
`c ≠ 0`), then `psiSemiInnerProduct Ψ s` is a Lumer–Giles semi-inner product on
`LipschitzSum X E`. -/
theorem isSemiInnerProduct_psiSemiInnerProduct
    {Ψ : LipschitzSum X E → X × StoneCech (wx X × es E) × unitBall E}
    (hΨ : ∀ G, Ψ G ∈ peakSet G)
    (hΨ_smul : ∀ (c : ℂ) (G : LipschitzSum X E), c ≠ 0 → Ψ (c • G) = Ψ G)
    {s : E → E → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s) :
    NormedSpace.IsSemiInnerProduct ℂ (psiSemiInnerProduct Ψ s) := by
  rw [NormedSpace.isSemiInnerProduct_iff]
  refine ⟨fun F₁ F₂ G ↦ psiSemiInnerProduct_add_left Ψ hs F₁ F₂ G,
    fun c F G ↦ psiSemiInnerProduct_smul_left Ψ hs c F G, fun c F G ↦ ?_,
    fun G ↦ psiSemiInnerProduct_apply_self hΨ hs G,
    fun F G ↦ norm_psiSemiInnerProduct_le Ψ hs F G⟩
  rcases eq_or_ne c 0 with rfl | hc
  · simp [psiSemiInnerProduct_apply, hs.zero_right]
  · simp only [psiSemiInnerProduct_apply, hΨ_smul c G hc, map_smul, smul_apply]
    exact hs.smul_right c _ _

private noncomputable def peakOverride
    (Ψ₀ : LipschitzSum X E → X × StoneCech (wx X × es E) × unitBall E)
    (G₀ : LipschitzSum X E) (t₀ : X × StoneCech (wx X × es E) × unitBall E)
    (H : LipschitzSum X E) : X × StoneCech (wx X × es E) × unitBall E := by
  classical
  exact if ∃ c : ℂ, c ≠ 0 ∧ H = c • G₀ then t₀ else Ψ₀ H

private lemma peakOverride_self
    (Ψ₀ : LipschitzSum X E → X × StoneCech (wx X × es E) × unitBall E)
    (G₀ : LipschitzSum X E) (t₀ : X × StoneCech (wx X × es E) × unitBall E) :
    peakOverride Ψ₀ G₀ t₀ G₀ = t₀ := by
  classical
  dsimp only [peakOverride]
  split_ifs with h
  · rfl
  · exact absurd ⟨1, one_ne_zero, (one_smul ℂ G₀).symm⟩ h

private lemma peakOverride_mem_peakSet
    {Ψ₀ : LipschitzSum X E → X × StoneCech (wx X × es E) × unitBall E}
    (hΨ₀ : ∀ H, Ψ₀ H ∈ peakSet H) {G₀ : LipschitzSum X E}
    {t₀ : X × StoneCech (wx X × es E) × unitBall E} (ht₀ : t₀ ∈ peakSet G₀)
    (H : LipschitzSum X E) :
    peakOverride Ψ₀ G₀ t₀ H ∈ peakSet H := by
  classical
  dsimp only [peakOverride]
  split_ifs with h
  · rcases h with ⟨c, hc, rfl⟩
    rwa [peakSet_smul hc]
  · exact hΨ₀ H

private lemma peakOverride_smul
    {Ψ₀ : LipschitzSum X E → X × StoneCech (wx X × es E) × unitBall E}
    (hΨ₀_smul : ∀ (c : ℂ) (H : LipschitzSum X E), c ≠ 0 → Ψ₀ (c • H) = Ψ₀ H)
    (G₀ : LipschitzSum X E) (t₀ : X × StoneCech (wx X × es E) × unitBall E)
    {d : ℂ} (hd : d ≠ 0) (H : LipschitzSum X E) :
    peakOverride Ψ₀ G₀ t₀ (d • H) = peakOverride Ψ₀ G₀ t₀ H := by
  classical
  dsimp only [peakOverride]
  have hequiv : (∃ c : ℂ, c ≠ 0 ∧ d • H = c • G₀) ↔
      (∃ c : ℂ, c ≠ 0 ∧ H = c • G₀) := by
    constructor
    · rintro ⟨c, hc, h⟩
      refine ⟨d⁻¹ * c, mul_ne_zero (inv_ne_zero hd) hc, ?_⟩
      rw [mul_smul, ← h, inv_smul_smul₀ hd]
    · rintro ⟨c, hc, h⟩
      exact ⟨d * c, mul_ne_zero hd hc, by rw [h, smul_smul]⟩
  by_cases h₁ : ∃ c : ℂ, c ≠ 0 ∧ d • H = c • G₀ <;>
    by_cases h₂ : ∃ c : ℂ, c ≠ 0 ∧ H = c • G₀
  · simp [h₁, h₂]
  · exact absurd (hequiv.mp h₁) h₂
  · exact absurd (hequiv.mpr h₂) h₁
  · simp [h₁, h₂, hΨ₀_smul d H hd]

end LumerAndGilesProperties

/-- `psiSemiInnerProduct peakChoice s` is a Lumer–Giles semi-inner product on
`LipschitzSum X E`. -/
theorem isSemiInnerProduct_psiSemiInnerProduct_peakChoice {X E : Type*} [MetricSpace X]
    [CompactSpace X] [Nontrivial X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : E → E → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s) :
    NormedSpace.IsSemiInnerProduct ℂ (psiSemiInnerProduct (peakChoice (X := X) (E := E)) s) :=
  isSemiInnerProduct_psiSemiInnerProduct peakChoice_mem_peakSet
    (fun _ G hc ↦ peakChoice_smul hc G) hs

end PeakSetAndSemiInnerProduct

section HermitianCharacterization

private noncomputable def evalCLM {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] (x : X) :
    LipschitzSum X E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ F x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun F ↦ by
      rw [one_mul]
      exact F.norm_apply_le_norm x

private lemma evalCLM_apply {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] (x : X) (F : LipschitzSum X E) :
    evalCLM x F = F x :=
  rfl

/-- Lemma (``): every Hermitian operator on `LipschitzSum X E` maps constant
functions to constant functions. -/
theorem lemma_tako {X E : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : LipschitzSum X E →L[ℂ] LipschitzSum X E}
    (hT : NormedSpace.IsHermitianOperator T) (e : E) :
    ∃ e₀ : E, T (LipschitzSum.const e) = LipschitzSum.const e₀ := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · rcases isEmpty_or_nonempty X with hEmpty | hNonempty
    · exact ⟨0, LipschitzSum.eq_of_empty _ _⟩
    · obtain ⟨x₀⟩ := hNonempty
      refine ⟨T (LipschitzSum.const e) x₀, LipschitzSum.ext fun x ↦ ?_⟩
      rw [Subsingleton.elim x x₀, LipschitzSum.const_apply]
  · by_cases he : e = 0
    · subst he
      exact ⟨0, by
        have hc0 : LipschitzSum.const (X := X) (0 : E) = 0 := by ext x; simp
        rw [hc0, map_zero]⟩
    · have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
      have hne_c : (‖e‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he_pos.ne'
      let e₁ : E := (‖e‖ : ℂ)⁻¹ • e
      have he₁_norm : ‖e₁‖ = 1 := by
        simp [e₁, norm_smul, inv_mul_cancel₀ he_pos.ne']
      let x' : X := Classical.arbitrary X
      have hconst_eval : ∀ x y : X,
          T (LipschitzSum.const e₁) x = T (LipschitzSum.const e₁) y := fun x y ↦ by
        by_cases hxy : x = y
        · subst hxy; rfl
        · let p : wx X := ⟨(x, y), hxy⟩
          let v : E := T (LipschitzSum.const e₁) x - T (LipschitzSum.const e₁) y
          have hdual : ∀ eStar : es E, eStar.1 v = 0 := fun eStar ↦ by
            let s : E → E → ℂ := NormedSpace.gilesSemiInnerProduct ℂ E
            have hs : NormedSpace.IsSemiInnerProduct ℂ s :=
              NormedSpace.isSemiInnerProduct_gilesSemiInnerProduct
            let q : ℂ := eStar.1 (((dist x y : ℂ)⁻¹) • v)
            have him_zero : ∀ θ : ℝ,
                (s (T (LipschitzSum.const e₁) x') e₁ +
                  Complex.exp (Complex.I * (θ : ℂ)) * q).im = 0 := fun θ ↦ by
              let α : ℂ := Complex.exp (Complex.I * (θ : ℂ))
              have hα : ‖α‖ = 1 := Complex.norm_exp_I_mul_ofReal θ
              let u : es E := ⟨α • eStar.1, mem_closedBall_zero_iff.mpr (by
                rw [norm_smul, hα, one_mul]
                exact mem_closedBall_zero_iff.mp eStar.2)⟩
              let tθ : X × StoneCech (wx X × es E) × unitBall E :=
                (x', stoneCechUnit (p, u), ⟨e₁, mem_closedBall_zero_iff.mpr he₁_norm.le⟩)
              have hgamma_const : gammaMap (LipschitzSum.const e₁) tθ = e₁ := by
                have htilde0 :
                    tildeExtend (LipschitzSum.const e₁) (stoneCechUnit (p, u)) = 0 := by
                  refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
                  calc ‖tildeExtend (LipschitzSum.const e₁) (stoneCechUnit (p, u))‖
                    _ ≤ (LipschitzSum.const (X := X) e₁).lipConst :=
                        norm_tildeExtend_apply_le _ _
                    _ = 0 := LipschitzSum.lipConst_const e₁
                simp [gammaMap_apply, tθ, htilde0]
              have htθ : tθ ∈ peakSet (LipschitzSum.const e₁) := by
                rw [mem_peakSet_iff, hgamma_const, LipschitzSum.norm_const]
              let Ψθ := peakOverride peakChoice (LipschitzSum.const e₁) tθ
              have hSIP : NormedSpace.IsSemiInnerProduct ℂ (psiSemiInnerProduct Ψθ s) :=
                isSemiInnerProduct_psiSemiInnerProduct
                  (peakOverride_mem_peakSet peakChoice_mem_peakSet htθ)
                  (fun _ H hc ↦ peakOverride_smul (fun _ K hd ↦ peakChoice_smul hd K)
                    (LipschitzSum.const e₁) tθ hc H) hs
              have him := (NormedSpace.isHermitianOperator_iff_forall_isSemiInnerProduct.mp hT
                _ hSIP (LipschitzSum.const e₁))
              have heval_psi : psiSemiInnerProduct Ψθ s (T (LipschitzSum.const e₁))
                  (LipschitzSum.const e₁) =
                  s (T (LipschitzSum.const e₁) x') e₁ + α * q := by
                dsimp only [Ψθ]
                rw [psiSemiInnerProduct_apply, peakOverride_self, hgamma_const, gammaMap_apply]
                have htilde_val : tildeExtend (T (LipschitzSum.const e₁))
                    (stoneCechUnit (p, u)) = α * q := by
                  rw [tildeExtend_stoneCechUnit]
                  simp [u, q, p, α, v]
                  ring
                change s (T (LipschitzSum.const e₁) x' +
                    tildeExtend (T (LipschitzSum.const e₁)) (stoneCechUnit (p, u)) • e₁) e₁ = _
                rw [htilde_val, hs.add_left, hs.smul_left, hs.apply_self, he₁_norm]
                simp only [RCLike.ofReal_one, one_pow, mul_one]
              rw [heval_psi] at him
              exact him
            have h0 := him_zero 0
            have hpi := him_zero Real.pi
            have hhalf := him_zero (Real.pi / 2)
            rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Complex.add_im] at h0
            rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, neg_one_mul,
              Complex.add_im, Complex.neg_im] at hpi
            rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi : ℂ) / 2) * Complex.I by
              push_cast; ring, Complex.exp_pi_div_two_mul_I, Complex.add_im,
              Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at hhalf
            have hq_im : q.im = 0 := by linarith
            have ha_im : (s (T (LipschitzSum.const e₁) x') e₁).im = 0 := by linarith
            have hq_re : q.re = 0 := by linarith
            have hq0 : q = 0 := Complex.ext hq_re hq_im
            have hq' : ((dist x y : ℂ)⁻¹) * eStar.1 v = 0 := by
              simpa [q, map_smul, smul_eq_mul] using hq0
            have hd_ne : (dist x y : ℂ)⁻¹ ≠ 0 :=
              inv_ne_zero (Complex.ofReal_ne_zero.mpr (dist_pos.mpr hxy).ne')
            exact (mul_eq_zero.mp hq').resolve_left hd_ne
          by_contra hv0
          have hv_ne : v ≠ 0 := sub_ne_zero.mpr hv0
          obtain ⟨g, hgn, hgv⟩ := exists_dual_vector ℂ v (norm_ne_zero_iff.mpr hv_ne)
          have hzero := hdual ⟨g, mem_closedBall_zero_iff.mpr hgn.le⟩
          rw [hgv] at hzero
          exact hv_ne (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hzero))
      refine ⟨(‖e‖ : ℂ) • T (LipschitzSum.const e₁) x', LipschitzSum.ext fun x ↦ ?_⟩
      have he_eq : e = (‖e‖ : ℂ) • e₁ := by
        dsimp only [e₁]
        rw [smul_smul, mul_inv_cancel₀ hne_c, one_smul]
      have hconst_smul : LipschitzSum.const (X := X) e =
          (‖e‖ : ℂ) • LipschitzSum.const (X := X) e₁ := by
        ext y
        rw [LipschitzSum.const_apply, LipschitzSum.smul_apply, LipschitzSum.const_apply, ← he_eq]
      rw [hconst_smul, map_smul, LipschitzSum.smul_apply, hconst_eval x x',
        LipschitzSum.const_apply]

/-- Induced operator `φ : E →L[ℂ] E` on `E` defined by `T (1 ⊗ e) = 1 ⊗ φ e` (``).
When `X` is empty, `LipschitzSum X E` is a singleton and `inducedOp` defaults to `0`. -/
noncomputable def inducedOp {X E : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : LipschitzSum X E →L[ℂ] LipschitzSum X E}
    (hT : NormedSpace.IsHermitianOperator T) : E →L[ℂ] E := by
  classical
  exact if hX : Nonempty X then
    let x₀ : X := hX.some
    let φFun : E → E := fun e ↦ Classical.choose (lemma_tako hT e)
    have hφ_eq : ∀ e : E, φFun e = T (LipschitzSum.const e) x₀ := fun e ↦ by
      have hspec := Classical.choose_spec (lemma_tako hT e)
      have hv := congrArg (fun F : LipschitzSum X E ↦ F x₀) hspec
      simpa only [LipschitzSum.const_apply] using hv.symm
    LinearMap.mkContinuous
      { toFun := φFun
        map_add' := fun e₁ e₂ ↦ by
          rw [hφ_eq, hφ_eq, hφ_eq, show LipschitzSum.const (X := X) (e₁ + e₂) =
            LipschitzSum.const e₁ + LipschitzSum.const e₂ from by ext y; simp, map_add,
            LipschitzSum.add_apply]
        map_smul' := fun c e ↦ by
          rw [hφ_eq, hφ_eq, RingHom.id_apply, show LipschitzSum.const (X := X) (c • e) =
            c • LipschitzSum.const e from by ext y; simp, map_smul, LipschitzSum.smul_apply] }
      ‖T‖ fun e ↦ by
        change ‖φFun e‖ ≤ ‖T‖ * ‖e‖
        rw [hφ_eq]
        calc ‖T (LipschitzSum.const e) x₀‖
          _ ≤ ‖T (LipschitzSum.const (X := X) e)‖ :=
              (T (LipschitzSum.const e)).norm_apply_le_norm x₀
          _ ≤ ‖T‖ * ‖LipschitzSum.const (X := X) e‖ := T.le_opNorm _
          _ = ‖T‖ * ‖e‖ := by rw [LipschitzSum.norm_const]
  else 0

/-- `T` maps `const e` to `const (inducedOp hT e)`. -/
theorem const_inducedOp {X E : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : LipschitzSum X E →L[ℂ] LipschitzSum X E}
    (hT : NormedSpace.IsHermitianOperator T) (e : E) :
    T (LipschitzSum.const e) = LipschitzSum.const (inducedOp hT e) := by
  by_cases hX : Nonempty X
  · have hspec := Classical.choose_spec (lemma_tako hT e)
    have hind : inducedOp hT e = Classical.choose (lemma_tako hT e) := by
      simp only [inducedOp, hX, ↓reduceDIte]
      rfl
    exact hspec.trans (congrArg LipschitzSum.const hind.symm)
  · have : IsEmpty X := not_nonempty_iff.mp hX
    exact LipschitzSum.eq_of_empty _ _

/-- Pointwise evaluation formula `inducedOp hT e = T (const e) x`. -/
theorem inducedOp_apply {X E : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : LipschitzSum X E →L[ℂ] LipschitzSum X E}
    (hT : NormedSpace.IsHermitianOperator T) (e : E) (x : X) :
    inducedOp hT e = T (LipschitzSum.const e) x := by
  rw [const_inducedOp hT e, LipschitzSum.const_apply]

/-- The induced operator `inducedOp hT` on `E` is Hermitian. -/
theorem isHermitianOperator_inducedOp {X E : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : LipschitzSum X E →L[ℂ] LipschitzSum X E}
    (hT : NormedSpace.IsHermitianOperator T) :
    NormedSpace.IsHermitianOperator (inducedOp hT) := by
  by_cases hX : Nonempty X
  · rw [NormedSpace.isHermitianOperator_iff_forall_dualitySet]
    intro e f hf
    let x₀ : X := hX.some
    let g : StrongDual ℂ (LipschitzSum X E) := f.comp (evalCLM x₀)
    obtain ⟨hfe, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
    have hg : g ∈ TauCeti.dualitySet ℂ (LipschitzSum.const (X := X) e) := by
      rw [TauCeti.mem_dualitySet_iff_norm_le]
      refine ⟨?_, g.opNorm_le_bound (norm_nonneg _) fun F ↦ ?_⟩
      · change f (LipschitzSum.const e x₀) = (‖LipschitzSum.const (X := X) e‖ : ℂ) ^ 2
        have : Nonempty X := hX
        rw [LipschitzSum.const_apply, hfe, LipschitzSum.norm_const]
        simp only [Complex.coe_algebraMap]
      · have : Nonempty X := hX
        rw [LipschitzSum.norm_const]
        calc ‖g F‖
          _ = ‖f (F x₀)‖ := rfl
          _ ≤ ‖f‖ * ‖F x₀‖ := f.le_opNorm _
          _ ≤ ‖e‖ * ‖F‖ := mul_le_mul hfn.le (F.norm_apply_le_norm x₀)
              (norm_nonneg _) (norm_nonneg _)
    have him := NormedSpace.isHermitianOperator_iff_forall_dualitySet.mp hT
      (LipschitzSum.const e) g hg
    simpa [g, evalCLM_apply, ← inducedOp_apply hT e x₀] using him
  · have h0 : inducedOp hT = 0 := by simp [inducedOp, hX]
    rw [h0]
    exact NormedSpace.IsHermitianOperator.zero

/-- Generalized composition operator `F ↦ φ ∘ F` on `LipschitzSum X E`. -/
noncomputable def compOp {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (φ : E →L[ℂ] E) : LipschitzSum X E →L[ℂ] LipschitzSum X E :=
  liftDerivation φ

/-- Definitional unfolding of `compOp`. -/
theorem compOp_def {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (φ : E →L[ℂ] E) :
    compOp (X := X) φ = liftDerivation φ := by
  rfl

/-- Pointwise evaluation of `compOp`. -/
@[simp, grind =]
theorem compOp_apply {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (φ : E →L[ℂ] E) (F : LipschitzSum X E) (x : X) :
    compOp φ F x = φ (F x) := by
  rw [compOp_def, liftDerivation_apply]

/-- Pointwise exponential compatibility `exp ((I * t) • compOp φ) F x = exp ((I * t) • φ) (F x)`.
-/
theorem exp_compOp_apply {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (φ : E →L[ℂ] E) (t : ℝ) (F : LipschitzSum X E)
    (x : X) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • compOp φ) F x =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • φ) (F x) := by
  let A : LipschitzSum X E →L[ℂ] LipschitzSum X E := (Complex.I * (t : ℂ)) • compOp φ
  let B : E →L[ℂ] E := (Complex.I * (t : ℂ)) • φ
  have hpow : ∀ n : ℕ, ((A ^ n) F) x = (B ^ n) (F x) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n hn =>
      rw [pow_succ', pow_succ']
      change A ((A ^ n) F) x = B ((B ^ n) (F x))
      simp [A, B, hn]
  let evL : (LipschitzSum X E →L[ℂ] LipschitzSum X E) →L[ℂ] E :=
    (evalCLM x).comp (ContinuousLinearMap.apply ℂ (LipschitzSum X E) F)
  let evE : (E →L[ℂ] E) →L[ℂ] E :=
    ContinuousLinearMap.apply ℂ E (F x)
  have hSumA : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (A ^ n) F x)
      (NormedSpace.exp A F x) := by
    have h0 : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • A ^ n) (NormedSpace.exp A) := by
      rw [NormedSpace.exp_eq_tsum ℂ]
      simpa only [NormedSpace.expSeries_apply_eq] using
        (NormedSpace.expSeries_summable (𝕂 := ℂ) A).hasSum
    simpa only [evL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      evalCLM_apply, smul_apply, LipschitzSum.smul_apply] using evL.hasSum h0
  have hSumB : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (B ^ n) (F x))
      (NormedSpace.exp B (F x)) := by
    have h0 : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • B ^ n) (NormedSpace.exp B) := by
      rw [NormedSpace.exp_eq_tsum ℂ]
      simpa only [NormedSpace.expSeries_apply_eq] using
        (NormedSpace.expSeries_summable (𝕂 := ℂ) B).hasSum
    simpa only [evE, ContinuousLinearMap.apply_apply, smul_apply] using evE.hasSum h0
  have hSumA' : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (B ^ n) (F x))
      (NormedSpace.exp A F x) := by
    simpa only [hpow] using hSumA
  exact hSumA'.unique hSumB

/-- If `φ : E →L[ℂ] E` is Hermitian, then `compOp φ` is Hermitian on `LipschitzSum X E`. -/
theorem isHermitianOperator_compOp {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {φ : E →L[ℂ] E}
    (hφ : NormedSpace.IsHermitianOperator φ) :
    NormedSpace.IsHermitianOperator (compOp (X := X) φ) := by
  rw [NormedSpace.isHermitianOperator_iff_norm_exp_le_one]
  intro t
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun F ↦ ?_
  rw [one_mul]
  have hnorm_exp : ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • φ)‖ ≤ 1 :=
    hφ.norm_exp_I_mul_smul_le_one t
  let G : LipschitzSum X E := NormedSpace.exp ((Complex.I * (t : ℂ)) • compOp φ) F
  have hsup : G.supNorm ≤ F.supNorm := by
    refine (G.supNorm_le_iff F.supNorm_nonneg).mpr fun x ↦ ?_
    change ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • compOp φ) F x‖ ≤ F.supNorm
    rw [exp_compOp_apply]
    calc ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • φ) (F x)‖
      _ ≤ ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • φ)‖ * ‖F x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * F.supNorm := mul_le_mul hnorm_exp (F.norm_apply_le_supNorm x)
          (norm_nonneg _) zero_le_one
      _ = F.supNorm := one_mul _
  have hlip : G.lipConst ≤ F.lipConst := by
    refine (G.lipConst_le_iff F.lipConst_nonneg).mpr fun x y ↦ ?_
    rw [dist_eq_norm]
    change ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • compOp φ) F x -
        NormedSpace.exp ((Complex.I * (t : ℂ)) • compOp φ) F y‖ ≤ F.lipConst * dist x y
    rw [exp_compOp_apply, exp_compOp_apply, ← map_sub]
    calc ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • φ) (F x - F y)‖
      _ ≤ ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • φ)‖ * ‖F x - F y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (F.lipConst * dist x y) := mul_le_mul hnorm_exp
          (F.norm_sub_apply_le_lipConst_mul_dist x y) (norm_nonneg _) zero_le_one
      _ = F.lipConst * dist x y := one_mul _
  change ‖G‖ ≤ ‖F‖
  rw [LipschitzSum.norm_eq_supNorm_add_lipConst, LipschitzSum.norm_eq_supNorm_add_lipConst]
  exact add_le_add hsup hlip

private noncomputable def dualEvalFun {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] (f : StrongDual ℂ E)
    (F : LipschitzSum X E) : LipschitzSum X ℂ :=
  ⟨fun x ↦ f (F x),
    Metric.isLipschitz_iff_exists_real.mpr ⟨‖f‖ * F.lipConst,
      mul_nonneg (norm_nonneg f) F.lipConst_nonneg, fun x y ↦ by
        rw [dist_eq_norm, ← map_sub, mul_assoc]
        exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (F.norm_sub_apply_le_lipConst_mul_dist x y) (norm_nonneg f))⟩,
    ⟨‖f‖ * F.supNorm, by
      rintro _ ⟨x, rfl⟩
      exact (f.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (F.norm_apply_le_supNorm x) (norm_nonneg f))⟩⟩

private lemma dualEvalFun_apply {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] (f : StrongDual ℂ E)
    (F : LipschitzSum X E) (x : X) :
    dualEvalFun f F x = f (F x) :=
  congrFun (LipschitzSum.coe_mk _ _ _) x

private noncomputable def dualEvalLipschitz {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] (f : StrongDual ℂ E) :
    LipschitzSum X E →L[ℂ] LipschitzSum X ℂ :=
  LinearMap.mkContinuous
    { toFun := dualEvalFun f
      map_add' := fun F₁ F₂ ↦ LipschitzSum.ext fun x ↦ by
        rw [dualEvalFun_apply, LipschitzSum.add_apply, map_add, LipschitzSum.add_apply,
          dualEvalFun_apply, dualEvalFun_apply]
      map_smul' := fun c F ↦ LipschitzSum.ext fun x ↦ by
        rw [dualEvalFun_apply, RingHom.id_apply, LipschitzSum.smul_apply, LipschitzSum.smul_apply,
          map_smul, dualEvalFun_apply] }
    ‖f‖ fun F ↦ by
      have hsup : (dualEvalFun f F).supNorm ≤ ‖f‖ * F.supNorm :=
        (LipschitzSum.supNorm_le_iff _ (mul_nonneg (norm_nonneg f) F.supNorm_nonneg)).mpr
          fun x ↦ by
            rw [dualEvalFun_apply]
            exact (f.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (F.norm_apply_le_supNorm x) (norm_nonneg f))
      have hlip : (dualEvalFun f F).lipConst ≤ ‖f‖ * F.lipConst :=
        (LipschitzSum.lipConst_le_iff _ (mul_nonneg (norm_nonneg f) F.lipConst_nonneg)).mpr
          fun x y ↦ by
            rw [dist_eq_norm, dualEvalFun_apply, dualEvalFun_apply, ← map_sub, mul_assoc]
            exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left
              (F.norm_sub_apply_le_lipConst_mul_dist x y) (norm_nonneg f))
      change ‖dualEvalFun f F‖ ≤ ‖f‖ * ‖F‖
      rw [LipschitzSum.norm_eq_supNorm_add_lipConst, LipschitzSum.norm_eq_supNorm_add_lipConst,
        mul_add]
      exact add_le_add hsup hlip

private lemma dualEvalLipschitz_apply {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] (f : StrongDual ℂ E)
    (F : LipschitzSum X E) (x : X) :
    dualEvalLipschitz f F x = f (F x) :=
  dualEvalFun_apply f F x

private noncomputable def tensorLeftCLM {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] (e : E) :
    LipschitzSum X ℂ →L[ℂ] LipschitzSum X E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ LipschitzSum.tensor f e
      map_add' := fun f₁ f₂ ↦ LipschitzSum.ext fun x ↦ by
        simp [add_smul]
      map_smul' := fun c f ↦ LipschitzSum.ext fun x ↦ by
        simp [smul_smul] }
    ‖e‖ fun f ↦ by
      change ‖LipschitzSum.tensor f e‖ ≤ ‖e‖ * ‖f‖
      rw [LipschitzSum.norm_tensor, mul_comm]

private lemma tensorLeftCLM_apply {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] (e : E) (f : LipschitzSum X ℂ) :
    tensorLeftCLM e f = LipschitzSum.tensor f e :=
  rfl

private noncomputable def tensorRightCLM {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] (f : LipschitzSum X ℂ) :
    E →L[ℂ] LipschitzSum X E :=
  LinearMap.mkContinuous
    { toFun := fun e ↦ LipschitzSum.tensor f e
      map_add' := fun e₁ e₂ ↦ LipschitzSum.ext fun x ↦ by
        simp [smul_add]
      map_smul' := fun c e ↦ LipschitzSum.ext fun x ↦ by
        rw [LipschitzSum.tensor_apply, LipschitzSum.smul_apply, LipschitzSum.tensor_apply,
          RingHom.id_apply, smul_comm] }
    ‖f‖ fun e ↦ by
      change ‖LipschitzSum.tensor f e‖ ≤ ‖f‖ * ‖e‖
      rw [LipschitzSum.norm_tensor]

private lemma tensorRightCLM_apply {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] (f : LipschitzSum X ℂ) (e : E) :
    tensorRightCLM f e = LipschitzSum.tensor f e :=
  rfl

private noncomputable def absMap {X E : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [SeminormedAddCommGroup E] (F : LipschitzSum X E) : LipschitzSum X ℂ :=
  LipschitzSum.ofIsLipschitz (fun x ↦ (‖F x‖ : ℂ))
    (Metric.isLipschitz_iff_exists_real.mpr ⟨F.lipConst, F.lipConst_nonneg, fun x y ↦ by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
      exact (abs_norm_sub_norm_le (F x) (F y)).trans
        (F.norm_sub_apply_le_lipConst_mul_dist x y)⟩)

private lemma absMap_apply {X E : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [SeminormedAddCommGroup E] (F : LipschitzSum X E) (x : X) :
    absMap F x = (‖F x‖ : ℂ) :=
  LipschitzSum.ofIsLipschitz_apply _ _ x

private lemma step1_tensor_vanish {X E : Type*} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    {T₀ : LipschitzSum X E →L[ℂ] LipschitzSum X E}
    (hT₀ : NormedSpace.IsHermitianOperator T₀)
    (hconst : ∀ e : E, T₀ (LipschitzSum.const e) = 0)
    (f : LipschitzSum X ℂ) (e : E) :
    T₀ (LipschitzSum.tensor f e) = 0 := by
  let s : E → E → ℂ := NormedSpace.gilesSemiInnerProduct ℂ E
  have hs : NormedSpace.IsSemiInnerProduct ℂ s :=
    NormedSpace.isSemiInnerProduct_gilesSemiInnerProduct
  have _ : Nonempty (LipschitzSum X E) := ⟨0⟩
  have _ : Nontrivial (LipschitzSum X E) := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    refine ⟨⟨LipschitzSum.const v, 0, fun h ↦ hv ?_⟩⟩
    simpa using congrArg (fun F : LipschitzSum X E ↦ F x₀) h
  have hunit : ∀ u : E, ‖u‖ = 1 → ∀ (g : LipschitzSum X ℂ) (x : X),
      s (T₀ (LipschitzSum.tensor g u) x) u = 0 := fun u hu g x ↦ by
    let l : StrongDual ℂ E := hs.toStrongDual u
    let S : LipschitzSum X ℂ →L[ℂ] LipschitzSum X ℂ :=
      (dualEvalLipschitz l).comp (T₀.comp (tensorLeftCLM u))
    have hS_apply : ∀ (h : LipschitzSum X ℂ) (y : X),
        S h y = s (T₀ (LipschitzSum.tensor h u) y) u := fun h y ↦ by
      dsimp only [S, l]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        dualEvalLipschitz_apply, tensorLeftCLM_apply, hs.toStrongDual_apply]
    have hl_norm : ‖l‖ = 1 := by
      have hmem := hs.mem_dualitySet u
      rw [(TauCeti.mem_dualitySet_iff.mp hmem).2, hu]
    have hl_u : l u = 1 := by
      rw [hs.toStrongDual_apply, hs.apply_self, hu]
      simp
    have hS_herm : NormedSpace.IsHermitianOperator S := by
      have hg : (fun t : ℝ ↦ ‖(1 : LipschitzSum X E →L[ℂ] LipschitzSum X E) +
          (Complex.I * (t : ℂ)) • T₀‖ - 1) =o[𝓝 0] (fun t : ℝ ↦ t) :=
        hT₀.isLittleO_norm_one_add
      refine NormedSpace.isHermitianOperator_of_norm_one_add_le_one_add_isLittleO hg
        (Eventually.of_forall fun t ↦ ?_)
      rw [add_sub_cancel]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f' ↦ ?_
      have hid : ((1 : LipschitzSum X ℂ →L[ℂ] LipschitzSum X ℂ) +
          (Complex.I * (t : ℂ)) • S) f' =
          dualEvalLipschitz l (((1 : LipschitzSum X E →L[ℂ] LipschitzSum X E) +
            (Complex.I * (t : ℂ)) • T₀) (LipschitzSum.tensor f' u)) := by
        ext y
        simp only [add_apply, one_apply_eq_self, smul_apply,
          LipschitzSum.add_apply, LipschitzSum.smul_apply, smul_eq_mul, hS_apply,
          dualEvalLipschitz_apply, map_add, map_smul, LipschitzSum.tensor_apply, hl_u, mul_one]
        dsimp only [l]
        rw [hs.toStrongDual_apply]
      rw [hid]
      calc ‖dualEvalLipschitz l (((1 : LipschitzSum X E →L[ℂ] LipschitzSum X E) +
            (Complex.I * (t : ℂ)) • T₀) (LipschitzSum.tensor f' u))‖
        _ ≤ ‖dualEvalLipschitz l‖ * ‖((1 : LipschitzSum X E →L[ℂ] LipschitzSum X E) +
            (Complex.I * (t : ℂ)) • T₀) (LipschitzSum.tensor f' u)‖ :=
            (dualEvalLipschitz l).le_opNorm _
        _ ≤ 1 * (‖(1 : LipschitzSum X E →L[ℂ] LipschitzSum X E) +
            (Complex.I * (t : ℂ)) • T₀‖ * ‖LipschitzSum.tensor f' u‖) := by
            have hdl : ‖dualEvalLipschitz (X := X) l‖ ≤ 1 := by
              rw [← hl_norm]
              exact LinearMap.mkContinuous_norm_le _ (norm_nonneg l) _
            exact mul_le_mul hdl (ContinuousLinearMap.le_opNorm _ _)
              (norm_nonneg _) zero_le_one
        _ = ‖(1 : LipschitzSum X E →L[ℂ] LipschitzSum X E) +
            (Complex.I * (t : ℂ)) • T₀‖ * ‖f'‖ := by
            rw [one_mul, LipschitzSum.norm_tensor, hu, mul_one]
    obtain ⟨c, hc⟩ := (LipschitzSum.isHermitianOperator_iff_exists_real_smul_id S).mp hS_herm
    have hS1 : S 1 x = 0 := by
      rw [hS_apply, tensor_one, hconst u, LipschitzSum.zero_apply, hs.zero_left]
    have hc0 : c = 0 := by
      have hc1 := congrArg (fun A : LipschitzSum X ℂ →L[ℂ] LipschitzSum X ℂ ↦ A 1 x) hc
      rw [hS1] at hc1
      simp only [smul_apply, ContinuousLinearMap.id_apply,
        LipschitzSum.smul_apply, LipschitzSum.one_apply, smul_eq_mul, mul_one] at hc1
      exact Complex.ofReal_eq_zero.mp hc1.symm
    rw [← hS_apply g x, hc, hc0, Complex.ofReal_zero, zero_smul, zero_apply,
      LipschitzSum.zero_apply]
  have hall : ∀ (g : LipschitzSum X ℂ) (x : X) (u : E),
      s (T₀ (LipschitzSum.tensor g u) x) u = 0 := fun g x u ↦ by
    by_cases hu : u = 0
    · subst hu
      simp [hs.zero_right]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hu_c : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
      let u₁ : E := (‖u‖ : ℂ)⁻¹ • u
      have hu₁ : ‖u₁‖ = 1 := by simp [u₁, norm_smul, inv_mul_cancel₀ hu_pos.ne']
      have hu_eq : u = (‖u‖ : ℂ) • u₁ := by
        dsimp only [u₁]
        rw [smul_smul, mul_inv_cancel₀ hu_c, one_smul]
      have htens : LipschitzSum.tensor g u = (‖u‖ : ℂ) • LipschitzSum.tensor g u₁ := by
        ext y
        rw [LipschitzSum.tensor_apply, LipschitzSum.smul_apply, LipschitzSum.tensor_apply]
        conv_lhs => rw [hu_eq]
        exact smul_comm (g y) (‖u‖ : ℂ) u₁
      rw [htens, map_smul, LipschitzSum.smul_apply, hs.smul_left, hu_eq, hs.smul_right,
        hunit u₁ hu₁ g x, mul_zero, mul_zero]
  refine LipschitzSum.ext fun x ↦ ?_
  let Sfx : E →L[ℂ] E := (evalCLM x).comp (T₀.comp (tensorRightCLM f))
  have hSfx : Sfx = 0 := NormedSpace.eq_zero_of_isSemiInnerProduct_eq_zero hs fun u ↦ by
    simpa [Sfx, evalCLM_apply, tensorRightCLM_apply] using hall f x u
  have hres := congrArg (fun A : E →L[ℂ] E ↦ A e) hSfx
  simpa [Sfx, evalCLM_apply, tensorRightCLM_apply] using hres

private lemma step2_pointwise_vanish {X E : Type*} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T₀ : LipschitzSum X E →L[ℂ] LipschitzSum X E}
    (hT₀ : NormedSpace.IsHermitianOperator T₀)
    (hstep1 : ∀ (f : LipschitzSum X ℂ) (e : E), T₀ (LipschitzSum.tensor f e) = 0)
    {F : LipschitzSum X E} {x₀ : X} (hx₀ : F x₀ = 0) :
    T₀ F x₀ = 0 := by
  by_cases hF : F = 0
  · subst hF
    simp
  · obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne X
    have _ : Nonempty (StoneCech (wx X × es E)) :=
      ⟨stoneCechUnit (⟨(x₁, x₂), hne⟩, ⟨0, by simp⟩)⟩
    have _ : Nonempty X := ⟨x₀⟩
    have hsup_pos : 0 < F.supNorm := by
      by_contra hle
      push Not at hle
      have h0 : F.supNorm = 0 := le_antisymm hle F.supNorm_nonneg
      exact hF (LipschitzSum.ext fun x ↦ norm_eq_zero.mp
        (le_antisymm (h0 ▸ F.norm_apply_le_supNorm x) (norm_nonneg _)))
    have hsup_c : (F.supNorm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsup_pos.ne'
    obtain ⟨y₀, -, hy₀⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty F.continuous.norm.continuousOn
    have hFy₀ : ‖F y₀‖ = F.supNorm := le_antisymm (F.norm_apply_le_supNorm y₀)
      ((F.supNorm_le_iff (norm_nonneg _)).mpr fun x ↦ hy₀ (mem_univ x))
    let f_y₀ : E := (F.supNorm : ℂ)⁻¹ • F y₀
    have hf_y₀_norm : ‖f_y₀‖ = 1 := by
      dsimp only [f_y₀]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsup_pos.le, hFy₀,
        inv_mul_cancel₀ hsup_pos.ne']
    have hFy₀_eq : F y₀ = (F.supNorm : ℂ) • f_y₀ := by
      dsimp only [f_y₀]
      rw [smul_smul, mul_inv_cancel₀ hsup_c, one_smul]
    let s : E → E → ℂ := NormedSpace.gilesSemiInnerProduct ℂ E
    have hs : NormedSpace.IsSemiInnerProduct ℂ s :=
      NormedSpace.isSemiInnerProduct_gilesSemiInnerProduct
    have him_eq : ∀ e : E, ‖e‖ = 1 →
        (s (T₀ F x₀) e).im = (s (T₀ F y₀) f_y₀).im := fun e he ↦ by
      let hscalar : LipschitzSum X ℂ :=
        LipschitzSum.const (F.supNorm : ℂ) - absMap F
      let Ge : LipschitzSum X E := LipschitzSum.tensor hscalar e + F
      have hT₀Ge : T₀ Ge = T₀ F := by
        rw [map_add, hstep1 hscalar e, zero_add]
      have hGe_x₀ : Ge x₀ = (F.supNorm : ℂ) • e := by
        simp [Ge, hscalar, absMap_apply, hx₀]
      have hGe_y₀ : Ge y₀ = (F.supNorm : ℂ) • f_y₀ := by
        rw [LipschitzSum.add_apply, LipschitzSum.tensor_apply, LipschitzSum.sub_apply,
          LipschitzSum.const_apply, absMap_apply, hFy₀, sub_self, zero_smul, zero_add, hFy₀_eq]
      have hGe_sup : Ge.supNorm = F.supNorm := by
        refine le_antisymm ?_ ?_
        · refine (Ge.supNorm_le_iff F.supNorm_nonneg).mpr fun x ↦ ?_
          have hsub : ‖F x‖ ≤ F.supNorm := F.norm_apply_le_supNorm x
          calc ‖Ge x‖
            _ = ‖((F.supNorm - ‖F x‖ : ℝ) : ℂ) • e + F x‖ := by
                simp [Ge, hscalar, absMap_apply]
            _ ≤ ‖((F.supNorm - ‖F x‖ : ℝ) : ℂ) • e‖ + ‖F x‖ := norm_add_le _ _
            _ = |F.supNorm - ‖F x‖| * ‖e‖ + ‖F x‖ := by
                rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            _ = (F.supNorm - ‖F x‖) * 1 + ‖F x‖ := by
                rw [abs_of_nonneg (sub_nonneg.mpr hsub), he]
            _ = F.supNorm := by ring
        · calc F.supNorm
            _ = ‖(F.supNorm : ℂ) • e‖ := by
                rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hsup_pos.le, he, mul_one]
            _ = ‖Ge x₀‖ := by rw [hGe_x₀]
            _ ≤ Ge.supNorm := Ge.norm_apply_le_supNorm x₀
      have hGe_pos : 0 < ‖Ge‖ := by
        rw [LipschitzSum.norm_eq_supNorm_add_lipConst, hGe_sup]
        linarith [Ge.lipConst_nonneg]
      obtain ⟨ξ, α, hα_norm, hα_mul⟩ := exists_stoneCech_max_unimodular Ge
      let t₁ : X × StoneCech (wx X × es E) × unitBall E :=
        (x₀, ξ, ⟨α • e, mem_closedBall_zero_iff.mpr (by rw [norm_smul, hα_norm, he, mul_one])⟩)
      let t₂ : X × StoneCech (wx X × es E) × unitBall E :=
        (y₀, ξ, ⟨α • f_y₀, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, hα_norm, hf_y₀_norm, mul_one])⟩)
      have hGe_t₁ : gammaMap Ge t₁ = (‖Ge‖ : ℂ) • e := by
        rw [gammaMap_apply]
        change Ge x₀ + tildeExtend Ge ξ • (α • e) = (‖Ge‖ : ℂ) • e
        rw [hGe_x₀, smul_smul (tildeExtend Ge ξ) α e, mul_comm (tildeExtend Ge ξ) α, hα_mul,
          ← add_smul, ← hGe_sup, ← Complex.ofReal_add,
          ← LipschitzSum.norm_eq_supNorm_add_lipConst]
      have hGe_t₂ : gammaMap Ge t₂ = (‖Ge‖ : ℂ) • f_y₀ := by
        rw [gammaMap_apply]
        change Ge y₀ + tildeExtend Ge ξ • (α • f_y₀) = (‖Ge‖ : ℂ) • f_y₀
        rw [hGe_y₀, smul_smul (tildeExtend Ge ξ) α f_y₀, mul_comm (tildeExtend Ge ξ) α, hα_mul,
          ← add_smul, ← hGe_sup, ← Complex.ofReal_add,
          ← LipschitzSum.norm_eq_supNorm_add_lipConst]
      have ht₁ : t₁ ∈ peakSet Ge := by
        rw [mem_peakSet_iff, hGe_t₁, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg hGe_pos.le, he, mul_one]
      have ht₂ : t₂ ∈ peakSet Ge := by
        rw [mem_peakSet_iff, hGe_t₂, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg hGe_pos.le, hf_y₀_norm, mul_one]
      let Ψ₁ := peakOverride peakChoice Ge t₁
      let Ψ₂ := peakOverride peakChoice Ge t₂
      have hSIP₁ : NormedSpace.IsSemiInnerProduct ℂ (psiSemiInnerProduct Ψ₁ s) :=
        isSemiInnerProduct_psiSemiInnerProduct
          (peakOverride_mem_peakSet peakChoice_mem_peakSet ht₁)
          (fun _ H hc ↦ peakOverride_smul (fun _ K hd ↦ peakChoice_smul hd K) Ge t₁ hc H) hs
      have hSIP₂ : NormedSpace.IsSemiInnerProduct ℂ (psiSemiInnerProduct Ψ₂ s) :=
        isSemiInnerProduct_psiSemiInnerProduct
          (peakOverride_mem_peakSet peakChoice_mem_peakSet ht₂)
          (fun _ H hc ↦ peakOverride_smul (fun _ K hd ↦ peakChoice_smul hd K) Ge t₂ hc H) hs
      have him₁ := NormedSpace.isHermitianOperator_iff_forall_isSemiInnerProduct.mp hT₀
        _ hSIP₁ Ge
      have him₂ := NormedSpace.isHermitianOperator_iff_forall_isSemiInnerProduct.mp hT₀
        _ hSIP₂ Ge
      have hval₁ : psiSemiInnerProduct Ψ₁ s (T₀ Ge) Ge =
          (‖Ge‖ : ℂ) * (s (T₀ F x₀) e + α * tildeExtend (T₀ F) ξ) := by
        dsimp only [Ψ₁]
        rw [psiSemiInnerProduct_apply, peakOverride_self, hGe_t₁, hT₀Ge, gammaMap_apply]
        change s (T₀ F x₀ + tildeExtend (T₀ F) ξ • (α • e)) ((‖Ge‖ : ℂ) • e) = _
        rw [hs.smul_right, RCLike.star_def, Complex.conj_ofReal,
          smul_smul (tildeExtend (T₀ F) ξ) α e,
          mul_comm (tildeExtend (T₀ F) ξ) α, hs.add_left, hs.smul_left, hs.apply_self, he]
        simp only [RCLike.ofReal_one, one_pow, mul_one]
      have hval₂ : psiSemiInnerProduct Ψ₂ s (T₀ Ge) Ge =
          (‖Ge‖ : ℂ) * (s (T₀ F y₀) f_y₀ + α * tildeExtend (T₀ F) ξ) := by
        dsimp only [Ψ₂]
        rw [psiSemiInnerProduct_apply, peakOverride_self, hGe_t₂, hT₀Ge, gammaMap_apply]
        change s (T₀ F y₀ + tildeExtend (T₀ F) ξ • (α • f_y₀)) ((‖Ge‖ : ℂ) • f_y₀) = _
        rw [hs.smul_right, RCLike.star_def, Complex.conj_ofReal,
          smul_smul (tildeExtend (T₀ F) ξ) α f_y₀,
          mul_comm (tildeExtend (T₀ F) ξ) α, hs.add_left, hs.smul_left, hs.apply_self, hf_y₀_norm]
        simp only [RCLike.ofReal_one, one_pow, mul_one]
      rw [hval₁, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him₁
      rw [hval₂, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him₂
      have him₁' : (s (T₀ F x₀) e + α * tildeExtend (T₀ F) ξ).im = 0 :=
        (mul_eq_zero.mp him₁).resolve_left hGe_pos.ne'
      have him₂' : (s (T₀ F y₀) f_y₀ + α * tildeExtend (T₀ F) ξ).im = 0 :=
        (mul_eq_zero.mp him₂).resolve_left hGe_pos.ne'
      rw [Complex.add_im] at him₁' him₂'
      linarith
    have hs_zero : ∀ e : E, ‖e‖ = 1 → s (T₀ F x₀) e = 0 := fun e he ↦ by
      have hneg := him_eq (-e) (by simpa using he)
      have hpos := him_eq e he
      rw [hs.neg_right, Complex.neg_im] at hneg
      have him_e : (s (T₀ F x₀) e).im = 0 := by linarith
      have hI := him_eq (Complex.I • e) (by simp [norm_smul, he])
      rw [hs.smul_right, RCLike.star_def, Complex.conj_I, neg_mul, Complex.neg_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at hI
      have hre_e : (s (T₀ F x₀) e).re = 0 := by linarith
      exact Complex.ext hre_e him_e
    by_contra hne0
    have hnorm_pos : 0 < ‖T₀ F x₀‖ := norm_pos_iff.mpr hne0
    have hnorm_c : (‖T₀ F x₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    let e₀ : E := (‖T₀ F x₀‖ : ℂ)⁻¹ • T₀ F x₀
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    have hval := hs_zero e₀ he₀
    have hT₀_eq : T₀ F x₀ = (‖T₀ F x₀‖ : ℂ) • e₀ := by
      dsimp only [e₀]
      rw [smul_smul, mul_inv_cancel₀ hnorm_c, one_smul]
    rw [hT₀_eq, hs.smul_left, hs.apply_self, he₀] at hval
    simp only [RCLike.ofReal_one, one_pow, mul_one, Complex.ofReal_eq_zero] at hval
    exact hnorm_pos.ne' hval

/-- Main Theorem (``, ``): an operator
`T : LipschitzSum X E →L[ℂ] LipschitzSum X E` is Hermitian if and only if there exists a Hermitian
operator `φ : E →L[ℂ] E` such that `T F x = φ (F x)` for all `F` and `x`. -/
theorem theorem_hermitian {X E : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : LipschitzSum X E →L[ℂ] LipschitzSum X E) :
    NormedSpace.IsHermitianOperator T ↔
      ∃ φ : E →L[ℂ] E, NormedSpace.IsHermitianOperator φ ∧
        ∀ (F : LipschitzSum X E) (x : X), T F x = φ (F x) := by
  constructor
  · intro hT
    rcases subsingleton_or_nontrivial X with hX | hX
    · rcases isEmpty_or_nonempty X with hEmpty | ⟨x₀⟩
      · exact ⟨0, NormedSpace.IsHermitianOperator.zero, fun F x ↦ IsEmpty.elim hEmpty x⟩
      · refine ⟨inducedOp hT, isHermitianOperator_inducedOp hT, fun F x ↦ ?_⟩
        have hF : F = LipschitzSum.const (F x) := LipschitzSum.ext fun y ↦ by
          rw [Subsingleton.elim y x, LipschitzSum.const_apply]
        conv_lhs => rw [hF, const_inducedOp hT (F x), LipschitzSum.const_apply]
    · rcases subsingleton_or_nontrivial E with hE | hE
      · exact ⟨0, NormedSpace.IsHermitianOperator.zero, fun _ _ ↦ Subsingleton.elim _ _⟩
      · let φ : E →L[ℂ] E := inducedOp hT
        have hφ : NormedSpace.IsHermitianOperator φ := isHermitianOperator_inducedOp hT
        let T₀ : LipschitzSum X E →L[ℂ] LipschitzSum X E := T - compOp φ
        have hT₀ : NormedSpace.IsHermitianOperator T₀ :=
          hT.sub (isHermitianOperator_compOp hφ)
        have hconst : ∀ e : E, T₀ (LipschitzSum.const e) = 0 := fun e ↦ by
          ext x
          simp [T₀, φ, const_inducedOp hT e]
        have hstep1 : ∀ (f : LipschitzSum X ℂ) (e : E),
            T₀ (LipschitzSum.tensor f e) = 0 :=
          step1_tensor_vanish hT₀ hconst
        refine ⟨φ, hφ, fun F x ↦ ?_⟩
        let Fx : LipschitzSum X E := F - LipschitzSum.const (F x)
        have hFx : Fx x = 0 := by simp [Fx]
        have hT₀Fx : T₀ Fx x = 0 := step2_pointwise_vanish hT₀ hstep1 hFx
        have hT₀F : T₀ F x = 0 := by
          have hdecomp : F = Fx + LipschitzSum.const (F x) := by
            ext y
            simp [Fx]
          calc T₀ F x
            _ = T₀ (Fx + LipschitzSum.const (F x)) x := by rw [← hdecomp]
            _ = T₀ Fx x + T₀ (LipschitzSum.const (F x)) x := by simp
            _ = 0 := by rw [hT₀Fx, hconst (F x), LipschitzSum.zero_apply, add_zero]
        have hsub : T F x - φ (F x) = 0 := by
          simpa [T₀] using hT₀F
        exact sub_eq_zero.mp hsub
  · rintro ⟨φ, hφ, hTφ⟩
    have hT_eq : T = compOp φ := by
      ext F x
      rw [hTφ F x, compOp_apply]
    rw [hT_eq]
    exact isHermitianOperator_compOp hφ

end HermitianCharacterization

end Papers.arxiv_2106_11546
