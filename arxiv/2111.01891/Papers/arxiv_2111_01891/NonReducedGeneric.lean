module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev S. Athreya, David Aulicino, Harry
   Richman, "Counting Tripods on the Torus", arXiv:2111.01891v1,
   https://arxiv.org/abs/2111.01891, DOI: https://doi.org/10.1007/s40598-022-00216-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2111_01891.FermatSteiner
public import Papers.arxiv_2111_01891.TripodDefs
public import TauCeti.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Generic Absence of Non-Reduced Tripods

Formalizes complex similarity of planar lattices and geometric tripods (`complexScaleLattice`,
`scaleTripodEquiv`, `tauLattice`, `unimodularTauLattice`, `rotatedUnimodularTauLattice`,
`sl2ComplexLattice`), the rational-line constraint (`nonReduced_rational_line_constraint`), and
Lebesgue measure-zero / `o(R ^ 4)` vanishing of non-reduced tripods under standard Lean axioms.

## Source correspondence

Formalizes `\label{theorem:AEreduced}` and the first half of `\label{sec:NonRedTripods}` (including
`\label{ImPartsEqn}`) of `Tripods_on_the_Torus_v7.tex`
(`arXiv:2111.01891v1`).
-/

public section
open scoped EuclideanGeometry RealInnerProductSpace Real ComplexConjugate Topology Asymptotics
  Pointwise
namespace Papers.arxiv_2111_01891
namespace TorusTripod
open EuclideanGeometry MeasureTheory Filter
section ComplexScaleAndParametrization
/-- Complex similarity image `c · Λ` of a `ℤ`-submodule `Λ : Submodule ℤ ℂ`. -/
def complexScaleLattice (c : ℂ) (Λ : Submodule ℤ ℂ) : Submodule ℤ ℂ :=
  Λ.map (LinearMap.mulLeft ℤ c)
theorem complexScaleLattice_def (c : ℂ) (Λ : Submodule ℤ ℂ) :
    complexScaleLattice c Λ = Λ.map (LinearMap.mulLeft ℤ c) := by rfl
@[simp] theorem mem_complexScaleLattice_iff {c : ℂ} {Λ : Submodule ℤ ℂ} {w : ℂ} :
    w ∈ complexScaleLattice c Λ ↔ ∃ z ∈ Λ, c * z = w := by exact Submodule.mem_map
@[simp] theorem complexScaleLattice_one (Λ : Submodule ℤ ℂ) :
    complexScaleLattice 1 Λ = Λ := by ext z; simp
theorem complexScaleLattice_mul (c₁ c₂ : ℂ) (Λ : Submodule ℤ ℂ) :
    complexScaleLattice (c₁ * c₂) Λ = complexScaleLattice c₁ (complexScaleLattice c₂ Λ) := by
  ext w; simp only [mem_complexScaleLattice_iff]
  exact ⟨fun ⟨z, hz, hw⟩ ↦ ⟨c₂ * z, ⟨z, hz, rfl⟩, hw ▸ (mul_assoc c₁ c₂ z).symm⟩,
    fun ⟨_, ⟨z, hz, rfl⟩, hw⟩ ↦ ⟨z, hz, hw ▸ mul_assoc c₁ c₂ z⟩⟩
theorem discreteTopology_complexScaleLattice {c : ℂ} (hc : c ≠ 0) (Λ : Submodule ℤ ℂ)
    [DiscreteTopology Λ] : DiscreteTopology (complexScaleLattice c Λ) :=
  discreteTopology_iff_forall_isOpen.mpr fun S ↦ by
    let f : complexScaleLattice c Λ → Λ := fun w ↦ ⟨c⁻¹ * w.1, by
      obtain ⟨z, hz, hcz⟩ := mem_complexScaleLattice_iff.mp w.2
      rwa [← hcz, inv_mul_cancel_left₀ hc]⟩
    have hf : Function.Injective f := fun _ _ h ↦
      Subtype.ext (mul_left_cancel₀ (inv_ne_zero hc) (congrArg Subtype.val h))
    exact (hf.preimage_image S).symm ▸
      (isOpen_discrete _).preimage ((continuous_const.mul continuous_subtype_val).subtype_mk _)
theorem isZLattice_complexScaleLattice {c : ℂ} (hc : c ≠ 0) (Λ : Submodule ℤ ℂ)
    [DiscreteTopology Λ] [DiscreteTopology (complexScaleLattice c Λ)] [IsZLattice ℝ Λ] :
    IsZLattice ℝ (complexScaleLattice c Λ) := ⟨eq_top_iff.mpr fun w _ ↦ by
  have hm : c⁻¹ * w ∈ Submodule.span ℝ (Λ : Set ℂ) := by
    rw [IsZLattice.span_top (K := ℝ) (L := Λ)]; trivial
  have hmap : w ∈ Submodule.map (LinearMap.mulLeft ℝ c) (Submodule.span ℝ (Λ : Set ℂ)) :=
    Submodule.mem_map.mpr ⟨c⁻¹ * w, hm, mul_inv_cancel_left₀ hc w⟩
  rwa [LinearMap.map_span, show (LinearMap.mulLeft ℝ c) '' (Λ : Set ℂ) =
    (complexScaleLattice c Λ : Set ℂ) by ext x; simp [mem_complexScaleLattice_iff]] at hmap⟩
section ScaleHelpers
variable {c : ℂ} {Λ₁ Λ₂ : Submodule ℤ ℂ}
private noncomputable def mapFlatTorusOf (c : ℂ) (hΛ : ∀ z, z ∈ Λ₁ ↔ c * z ∈ Λ₂) :
    FlatTorus Λ₁ →+ FlatTorus Λ₂ := QuotientAddGroup.lift Λ₁.toAddSubgroup ((torusMk Λ₂).comp
  (LinearMap.mulLeft ℤ c).toAddMonoidHom) fun z hz ↦ torusMk_eq_zero_iff.mpr ((hΛ z).mp hz)
private lemma mapFlatTorusOf_cancel {c₁ c₂ : ℂ} (h1 : c₂ * c₁ = 1)
    (hΛ₁ : ∀ z, z ∈ Λ₁ ↔ c₁ * z ∈ Λ₂) (hΛ₂ : ∀ w, w ∈ Λ₂ ↔ c₂ * w ∈ Λ₁) (q : FlatTorus Λ₁) :
    mapFlatTorusOf c₂ hΛ₂ (mapFlatTorusOf c₁ hΛ₁ q) = q := by
  induction q using QuotientAddGroup.induction_on with | H z =>
  change torusMk Λ₁ (c₂ * (c₁ * z)) = torusMk Λ₁ z; rw [← mul_assoc, h1, one_mul]
private lemma dist_mapFlatTorusOf (hc : c ≠ 0) (hΛ : ∀ z, z ∈ Λ₁ ↔ c * z ∈ Λ₂)
    (q₁ q₂ : FlatTorus Λ₁) :
    dist (mapFlatTorusOf c hΛ q₁) (mapFlatTorusOf c hΛ q₂) = ‖c‖ * dist q₁ q₂ := by
  have hle : ∀ {a : ℂ} (ha : a ≠ 0) {L₁ L₂ : Submodule ℤ ℂ} (hL : ∀ z, z ∈ L₁ ↔ a * z ∈ L₂)
      (q : FlatTorus L₁), ‖mapFlatTorusOf a hL q‖ ≤ ‖a‖ * ‖q‖ := fun {a} ha {L₁ L₂} hL q ↦ by
    have hap : 0 < ‖a‖ := norm_pos_iff.mpr ha; rw [← div_le_iff₀' hap]
    induction q using QuotientAddGroup.induction_on with | H z =>
    refine QuotientAddGroup.le_norm_iff.mpr fun y (hy : torusMk L₁ y = torusMk L₁ z) ↦ ?_
    have hcy : torusMk L₂ (a * z) = torusMk L₂ (a * y) := by
      rw [eq_comm, torusMk_eq_iff, show a * y - a * z = a * (y - z) by ring, ← hL]
      exact torusMk_eq_iff.mp hy
    rw [div_le_iff₀' hap, ← norm_mul]; exact (congrArg norm hcy).le.trans (norm_torusMk_le L₂ _)
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]; refine le_antisymm (hle hc hΛ _)
    ((le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp ?_)
  have h := hle (inv_ne_zero hc) (fun _ ↦ by rw [hΛ, mul_inv_cancel_left₀ hc])
    (mapFlatTorusOf c hΛ (q₁ - q₂))
  rwa [mapFlatTorusOf_cancel (inv_mul_cancel₀ hc) hΛ _ _, norm_inv] at h
private noncomputable def graphEquiv {r : ℝ} (hr : 0 < r) {ℓ₁ ℓ₂ : Fin 3 → ℝ}
    (hlen : ∀ i, ℓ₂ i = r * ℓ₁ i) : metricTripodGraph ℓ₁ ≃ metricTripodGraph ℓ₂ :=
  let mem : ∀ {s : ℝ}, 0 < s → ∀ {a b : Fin 3 → ℝ}, (∀ i, b i = s * a i) → ∀ {z : ℂ},
      z ∈ metricTripodGraph a → ((s : ℂ) * z) ∈ metricTripodGraph b := fun {s} hs {_ _} hab _ hz ↦
    let ⟨i, t, ⟨ht0, ht1⟩, hzeq⟩ := mem_metricTripodGraph_iff.mp hz
    mem_metricTripodGraph_iff.mpr ⟨i, s * t, ⟨mul_nonneg hs.le ht0,
      hab i ▸ mul_le_mul_of_nonneg_left ht1 hs.le⟩, by rw [hzeq, Complex.ofReal_mul, mul_assoc]⟩
  ⟨fun x ↦ ⟨(r : ℂ) * x.1, mem hr hlen x.2⟩, fun y ↦ ⟨((r⁻¹ : ℝ) : ℂ) * y.1, mem (inv_pos.mpr hr)
    (fun i ↦ by rw [hlen i, inv_mul_cancel_left₀ hr.ne']) y.2⟩,
    fun _ ↦ Subtype.ext (by simp [hr.ne']), fun _ ↦ Subtype.ext (by simp [hr.ne'])⟩
private lemma dist_graphEquiv {r : ℝ} (hr : 0 < r) {ℓ₁ ℓ₂ : Fin 3 → ℝ}
    (hlen : ∀ i, ℓ₂ i = r * ℓ₁ i) (a b : metricTripodGraph ℓ₁) :
    dist (graphEquiv hr hlen a) (graphEquiv hr hlen b) = r * dist a b := by
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]; dsimp [graphEquiv]
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
private noncomputable def scaleImmersedTripodOf (hc : c ≠ 0) (hΛ : ∀ z, z ∈ Λ₁ ↔ c * z ∈ Λ₂)
    (t : ImmersedTripod Λ₁) : ImmersedTripod Λ₂ where
  lengths i := ‖c‖ * t.lengths i
  lengths_pos i := mul_pos (norm_pos_iff.mpr hc) (t.lengths_pos i)
  immersion y := mapFlatTorusOf c hΛ
    (t.immersion ((graphEquiv (norm_pos_iff.mpr hc) (fun _ ↦ rfl)).symm y))
  isLocalIsometry y := by
    have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let e := graphEquiv hcp (ℓ₁ := t.lengths) fun _ ↦ rfl
    have hde : ∀ a b, dist (e.symm a) (e.symm b) = ‖c‖⁻¹ * dist a b := fun a b ↦
      dist_graphEquiv (inv_pos.mpr hcp) (fun _ ↦ (inv_mul_cancel_left₀ hcp.ne' _).symm) a b
    obtain ⟨r, hr, hisom⟩ := t.isLocalIsometry (e.symm y)
    refine ⟨‖c‖ * r, mul_pos hcp hr, Isometry.of_dist_eq fun y₁ y₂ ↦ ?_⟩
    have hm : ∀ z : Metric.ball y (‖c‖ * r), e.symm z.1 ∈ Metric.ball (e.symm y) r := fun z ↦ by
      rw [Metric.mem_ball, hde, inv_mul_lt_iff₀ hcp]; exact z.2
    have hd := hisom.dist_eq ⟨e.symm y₁.1, hm y₁⟩ ⟨e.symm y₂.1, hm y₂⟩
    rw [Set.domRestrict_apply, Set.domRestrict_apply, Subtype.dist_eq] at hd ⊢
    change dist (mapFlatTorusOf c hΛ (t.immersion (e.symm y₁.1)))
      (mapFlatTorusOf c hΛ (t.immersion (e.symm y₂.1))) = dist y₁.1 y₂.1
    rw [dist_mapFlatTorusOf hc hΛ, hd, hde, mul_inv_cancel_left₀ hcp.ne']
  endpoints_map_zero i := by
    have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc
    rw [show (graphEquiv hcp (ℓ₁ := t.lengths) (fun _ ↦ rfl)).symm
        ⟨metricTripodEndpoint (fun j ↦ ‖c‖ * t.lengths j) i,
          metricTripodEndpoint_mem_metricTripodGraph (mul_pos hcp (t.lengths_pos i)).le⟩ =
        ⟨metricTripodEndpoint t.lengths i,
          metricTripodEndpoint_mem_metricTripodGraph (t.lengths_pos i).le⟩ from Subtype.ext
        (by dsimp [graphEquiv, metricTripodEndpoint_def]; push_cast; field_simp [hcp.ne']),
      t.endpoints_map_zero i, map_zero]
private lemma scaleImmersedTripodOf_respects_equiv (hc : c ≠ 0) (hΛ : ∀ z, z ∈ Λ₁ ↔ c * z ∈ Λ₂)
    {t₁ t₂ : ImmersedTripod Λ₁} (h : TripodEquiv t₁ t₂) :
    TripodEquiv (scaleImmersedTripodOf hc hΛ t₁) (scaleImmersedTripodOf hc hΛ t₂) := by
  obtain ⟨ψ, h0, himm⟩ := h; have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let e₁ := graphEquiv hcp (ℓ₂ := (scaleImmersedTripodOf hc hΛ t₁).lengths) fun _ ↦ rfl
  let e₂ := graphEquiv hcp (ℓ₂ := (scaleImmersedTripodOf hc hΛ t₂).lengths) fun _ ↦ rfl
  refine ⟨⟨(e₁.symm.trans ψ.toEquiv).trans e₂, Isometry.of_dist_eq fun y₁ y₂ ↦
    (dist_graphEquiv hcp (fun _ ↦ rfl) (ψ (e₁.symm y₁)) (ψ (e₁.symm y₂))).trans (by
      rw [ψ.dist_eq, show dist (e₁.symm y₁) (e₁.symm y₂) = ‖c‖⁻¹ * dist y₁ y₂ from by
        dsimp only [e₁]; exact dist_graphEquiv (inv_pos.mpr hcp)
          (fun _ ↦ (inv_mul_cancel_left₀ hcp.ne' _).symm) y₁ y₂, mul_inv_cancel_left₀ hcp.ne'])⟩,
    ?_, fun y ↦ ?_⟩
  · change e₂ (ψ (e₁.symm ⟨0, _⟩)) = _
    rw [show e₁.symm ⟨0, _⟩ = ⟨0, zero_mem_metricTripodGraph (fun i ↦ (t₁.lengths_pos i).le)⟩ from
      Subtype.ext (mul_zero _), h0]; exact Subtype.ext (mul_zero _)
  · change mapFlatTorusOf c hΛ (t₂.immersion (e₂.symm (e₂ (ψ (e₁.symm y))))) =
      mapFlatTorusOf c hΛ (t₁.immersion (e₁.symm y)); rw [e₂.symm_apply_apply, himm]
private noncomputable def scaleTripodFun (hc : c ≠ 0) (hΛ : ∀ z, z ∈ Λ₁ ↔ c * z ∈ Λ₂) :
    TorusTripod Λ₁ → TorusTripod Λ₂ := Quotient.lift
  (fun t ↦ Quotient.mk _ (scaleImmersedTripodOf hc hΛ t))
  (fun _ _ h ↦ Quotient.sound (scaleImmersedTripodOf_respects_equiv hc hΛ h))
private lemma scaleTripodFun_cancel {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (h1 : c₂ * c₁ = 1)
    (hΛ₁ : ∀ z, z ∈ Λ₁ ↔ c₁ * z ∈ Λ₂) (hΛ₂ : ∀ w, w ∈ Λ₂ ↔ c₂ * w ∈ Λ₁) (⅄ : TorusTripod Λ₁) :
    scaleTripodFun hc₂ hΛ₂ (scaleTripodFun hc₁ hΛ₁ ⅄) = ⅄ := by
  induction ⅄ using Quotient.inductionOn with | h t =>
  have hn1 : ‖c₂‖ * ‖c₁‖ = 1 := by rw [← norm_mul, h1, norm_one]
  let tc := scaleImmersedTripodOf hc₂ hΛ₂ (scaleImmersedTripodOf hc₁ hΛ₁ t)
  have hlen : ∀ i, t.lengths i = 1 * tc.lengths i := fun i ↦ by
    dsimp [tc, scaleImmersedTripodOf]; rw [one_mul, ← mul_assoc, hn1, one_mul]
  refine Quotient.sound ⟨⟨graphEquiv one_pos hlen, Isometry.of_dist_eq fun a b ↦
    (dist_graphEquiv one_pos hlen a b).trans (one_mul _)⟩, Subtype.ext (mul_zero _), fun x ↦ ?_⟩
  change t.immersion (graphEquiv one_pos hlen x) =
    mapFlatTorusOf c₂ hΛ₂ (mapFlatTorusOf c₁ hΛ₁ (t.immersion _))
  rw [mapFlatTorusOf_cancel h1 hΛ₁ hΛ₂]; congr 1; apply Subtype.ext; dsimp [graphEquiv]
  rw [← mul_assoc, ← Complex.ofReal_mul, show ‖c₁‖⁻¹ * ‖c₂‖⁻¹ = 1 by
    rw [← mul_inv, mul_comm, hn1, inv_one], Complex.ofReal_one, one_mul]
private lemma isNonReducedImmersed_scaleTripodFun_mp (hc : c ≠ 0) (hΛ : ∀ z, z ∈ Λ₁ ↔ c * z ∈ Λ₂)
    {⅄ : TorusTripod Λ₁} (hnr : IsNonReducedImmersed (scaleTripodFun hc hΛ ⅄)) :
    IsNonReducedImmersed ⅄ := by
  induction ⅄ using Quotient.inductionOn with | h t =>
  obtain ⟨y, hy0, hy_ne⟩ := (isNonReducedImmersed_mk_iff _).mp hnr
  let e := graphEquiv (norm_pos_iff.mpr hc) (ℓ₁ := t.lengths)
    (ℓ₂ := (scaleImmersedTripodOf hc hΛ t).lengths) (fun _ ↦ rfl)
  change mapFlatTorusOf c hΛ (t.immersion (e.symm y)) = 0 at hy0
  refine (isNonReducedImmersed_mk_iff t).mpr ⟨e.symm y, ?_, fun i hi ↦ hy_ne i ?_⟩
  · rw [← mapFlatTorusOf_cancel (inv_mul_cancel₀ hc) hΛ
      (fun _ ↦ by rw [hΛ, mul_inv_cancel_left₀ hc]) (t.immersion (e.symm y)), hy0, map_zero]
  · have hyx := congrArg Subtype.val (e.apply_symm_apply y); dsimp [e, graphEquiv] at hyx
    dsimp only [scaleImmersedTripodOf]; rw [← hyx, show (((‖c‖⁻¹ : ℝ) : ℂ) * y.1) = (e.symm y).1
      from rfl, hi, metricTripodEndpoint_def, metricTripodEndpoint_def, Complex.ofReal_mul,
      mul_assoc]
end ScaleHelpers
/-- Complex similarity equivalence on geometric tripods induced by `c ≠ 0`. -/
noncomputable def scaleTripodEquiv {c : ℂ} (hc : c ≠ 0) (Λ : Submodule ℤ ℂ) :
    TorusTripod Λ ≃ TorusTripod (complexScaleLattice c Λ) :=
  let hΛ : ∀ z, z ∈ Λ ↔ c * z ∈ complexScaleLattice c Λ := fun z ↦
    ⟨fun hz ↦ mem_complexScaleLattice_iff.mpr ⟨z, hz, rfl⟩,
      fun ⟨_, hw, hcw⟩ ↦ by rwa [← mul_left_cancel₀ hc hcw]⟩
  ⟨scaleTripodFun hc hΛ,
    scaleTripodFun (inv_ne_zero hc) (fun _ ↦ by rw [hΛ, mul_inv_cancel_left₀ hc]),
    scaleTripodFun_cancel hc (inv_ne_zero hc) (inv_mul_cancel₀ hc) hΛ _,
    scaleTripodFun_cancel (inv_ne_zero hc) hc (mul_inv_cancel₀ hc) _ hΛ⟩
@[simp] theorem length_scaleTripodEquiv {c : ℂ} (hc : c ≠ 0) (Λ : Submodule ℤ ℂ)
    (⅄ : TorusTripod Λ) : (scaleTripodEquiv hc Λ ⅄).length = ‖c‖ * ⅄.length := by
  induction ⅄ using Quotient.inductionOn with | h t =>
  change length (Quotient.mk (tripodEquivSetoid _) (scaleImmersedTripodOf hc _ t)) = _
  rw [length_mk, length_mk, Finset.mul_sum]; rfl
@[simp] theorem isNonReducedImmersed_scaleTripodEquiv_iff {c : ℂ} (hc : c ≠ 0)
    (Λ : Submodule ℤ ℂ) (⅄ : TorusTripod Λ) :
    IsNonReducedImmersed (scaleTripodEquiv hc Λ ⅄) ↔ IsNonReducedImmersed ⅄ :=
  ⟨isNonReducedImmersed_scaleTripodFun_mp hc _, fun h ↦ isNonReducedImmersed_scaleTripodFun_mp
    (inv_ne_zero hc) _ (((scaleTripodEquiv hc Λ).symm_apply_apply ⅄).symm ▸ h)⟩
private lemma scaleTripodEquiv_nsmul {c : ℂ} (hc : c ≠ 0) (Λ : Submodule ℤ ℂ)
    [DiscreteTopology Λ] [DiscreteTopology (complexScaleLattice c Λ)]
    (k : ℕ) (hk : 1 ≤ k) (⅄ : TorusTripod Λ) :
    scaleTripodEquiv hc Λ (nsmul k hk ⅄) = nsmul k hk (scaleTripodEquiv hc Λ ⅄) := by
  suffices hsc : IsScaledCopy (scaleTripodEquiv hc Λ (nsmul k hk ⅄)) (k : ℝ)
      (scaleTripodEquiv hc Λ ⅄) by
    obtain ⟨_, hpair⟩ := (isScaledCopy_iff_canonLiftPair _ _ _).mp hsc
    exact (canonicalLiftEquiv (complexScaleLattice c Λ)).injective
      (Subtype.ext (by rw [hpair, canonicalLiftEquiv_nsmul, Nat.cast_smul_eq_nsmul]))
  obtain ⟨hkpos, t, t', Φ, Φ', ht, ht', hlen, hΦ, hΦ', hend0, hscale⟩ := isScaledCopy_nsmul k hk ⅄
  have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc; let inv : ℂ := ((‖c‖⁻¹ : ℝ) : ℂ)
  let conjIsom : (ℂ ≃ᵢ ℂ) → (ℂ ≃ᵢ ℂ) := fun F ↦
    ⟨⟨fun z ↦ c * F (inv * z), fun w ↦ (‖c‖ : ℂ) * F.symm (c⁻¹ * w),
      fun z ↦ by simp [inv, hc, hcp.ne'], fun w ↦ by simp [inv, hc, hcp.ne']⟩,
      Isometry.of_dist_eq fun z₁ z₂ ↦ by
        dsimp only; rw [dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm, F.dist_eq, dist_eq_norm,
          ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hcp).le,
          mul_inv_cancel_left₀ hcp.ne', ← dist_eq_norm]⟩
  let hΛ : ∀ z, z ∈ Λ ↔ c * z ∈ complexScaleLattice c Λ := fun z ↦
    ⟨fun hz ↦ mem_complexScaleLattice_iff.mpr ⟨z, hz, rfl⟩,
      fun ⟨_, hw, hcw⟩ ↦ by rwa [← mul_left_cancel₀ hc hcw]⟩
  refine ⟨hkpos, scaleImmersedTripodOf hc hΛ t, scaleImmersedTripodOf hc hΛ t', conjIsom Φ,
    conjIsom Φ', by rw [← ht]; rfl, by rw [← ht']; rfl,
    funext fun i ↦ by dsimp [scaleImmersedTripodOf]; rw [congrFun hlen i]; ring,
    fun y ↦ by dsimp [scaleImmersedTripodOf]; rw [hΦ]; rfl,
    fun y' ↦ by dsimp [scaleImmersedTripodOf]; rw [hΦ']; rfl, ?_, fun z ↦ ?_⟩
  · dsimp [conjIsom, inv]
    rw [show inv * metricTripodEndpoint (scaleImmersedTripodOf hc hΛ t').lengths 0 =
        metricTripodEndpoint t'.lengths 0 by
      dsimp [inv, scaleImmersedTripodOf, metricTripodEndpoint_def]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hcp.ne'], hend0, mul_zero]
  · dsimp [conjIsom]
    have hsc' : Φ ((k : ℂ) * (inv * z)) = (k : ℂ) * Φ' (inv * z) := by
      simpa only [Complex.ofReal_natCast] using hscale (inv * z)
    rw [mul_left_comm inv, hsc']; ring
@[simp] theorem isPrimitive_scaleTripodEquiv_iff {c : ℂ} (hc : c ≠ 0) (Λ : Submodule ℤ ℂ)
    [DiscreteTopology Λ] [DiscreteTopology (complexScaleLattice c Λ)] (⅄ : TorusTripod Λ) :
    IsPrimitive (scaleTripodEquiv hc Λ ⅄) ↔ IsPrimitive ⅄ := by
  rw [isPrimitive_def, isPrimitive_def]
  refine ⟨fun h ⟨k, hk2, ⅄', h⅄⟩ ↦ h ⟨k, hk2, scaleTripodEquiv hc Λ ⅄',
    by rw [h⅄, scaleTripodEquiv_nsmul hc Λ k (by omega) ⅄']⟩, fun h ⟨k, hk2, ⅄_c, h⅄⟩ ↦ ?_⟩
  let ⅄' := (scaleTripodEquiv hc Λ).symm ⅄_c
  rw [show ⅄_c = scaleTripodEquiv hc Λ ⅄' from ((scaleTripodEquiv hc Λ).apply_symm_apply _).symm,
    ← scaleTripodEquiv_nsmul hc Λ k (by omega) ⅄'] at h⅄
  exact h ⟨k, hk2, ⅄', (scaleTripodEquiv hc Λ).injective h⅄⟩
private lemma ncard_equiv_pred {α β : Type*} (e : α ≃ β) {s : Set α} {t : Set β}
    (hst : ∀ a, a ∈ s ↔ e a ∈ t) : t.ncard = s.ncard := by
  rw [← Set.ncard_image_of_injective s e.injective]; congr 1; ext b
  exact ⟨fun hb ↦ ⟨e.symm b, (hst _).mpr (by rwa [e.apply_symm_apply]), e.apply_symm_apply b⟩,
    fun ⟨a, ha, hab⟩ ↦ hab ▸ (hst a).mp ha⟩
/-- Complex scaling scales the length cutoff in `nonReducedTripodCount` by `‖c‖`. -/
theorem nonReducedTripodCount_complexScaleLattice {c : ℂ} (hc : c ≠ 0) (Λ : Submodule ℤ ℂ)
    (R : ℝ) : nonReducedTripodCount (complexScaleLattice c Λ) (‖c‖ * R) =
      nonReducedTripodCount Λ R :=
  ncard_equiv_pred (scaleTripodEquiv hc Λ) fun ⅄ ↦ and_congr
    (isNonReducedImmersed_scaleTripodEquiv_iff hc Λ ⅄).symm
    (by rw [length_scaleTripodEquiv, mul_le_mul_iff_right₀ (norm_pos_iff.mpr hc)])
/-- Complex scaling scales the length cutoff in `nonReducedPrimitiveTripodCount` by `‖c‖`. -/
theorem nonReducedPrimitiveTripodCount_complexScaleLattice {c : ℂ} (hc : c ≠ 0)
    (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] [DiscreteTopology (complexScaleLattice c Λ)]
    (R : ℝ) : nonReducedPrimitiveTripodCount (complexScaleLattice c Λ) (‖c‖ * R) =
      nonReducedPrimitiveTripodCount Λ R :=
  ncard_equiv_pred (scaleTripodEquiv hc Λ) fun ⅄ ↦ and_congr
    (isPrimitive_scaleTripodEquiv_iff hc Λ ⅄).symm (and_congr
      (isNonReducedImmersed_scaleTripodEquiv_iff hc Λ ⅄).symm
      (by rw [length_scaleTripodEquiv, mul_le_mul_iff_right₀ (norm_pos_iff.mpr hc)]))
private lemma span_pair_props {b₁ b₂ : ℂ} (h : (starRingEnd ℂ b₁ * b₂).im ≠ 0) :
    DiscreteTopology (Submodule.span ℤ ({b₁, b₂} : Set ℂ)) ∧
    Submodule.span ℝ (Submodule.span ℤ ({b₁, b₂} : Set ℂ) : Set ℂ) = ⊤ ∧
    ZLattice.covolume (Submodule.span ℤ ({b₁, b₂} : Set ℂ)) volume =
      |(starRingEnd ℂ b₁ * b₂).im| := by
  let b : Module.Basis (Fin 2) ℝ ℂ := basisOfLinearIndependentOfCardEqFinrank (b := ![b₁, b₂])
    (Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      rw [Fin.sum_univ_two] at hg; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have hdet : b₁.re * b₂.im - b₁.im * b₂.re = (starRingEnd ℂ b₁ * b₂).im := by
        simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
      have hre := congrArg Complex.re hg; have him := congrArg Complex.im hg
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.zero_re,
        Complex.zero_im] at hre him
      rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) i with rfl | rfl <;>
        refine (mul_eq_zero.mp ?_).resolve_right h <;> rw [← hdet]
      · linear_combination b₂.im * hre - b₂.re * him
      · linear_combination -b₁.im * hre + b₁.re * him) (by simp [Complex.finrank_real_complex])
  have hrng : ({b₁, b₂} : Set ℂ) = Set.range b := by
    ext x; simp [b, coe_basisOfLinearIndependentOfCardEqFinrank, or_comm, eq_comm]
  rw [hrng]; refine ⟨inferInstance, IsZLattice.span_top (K := ℝ)
    (L := Submodule.span ℤ (Set.range b)), ?_⟩
  have hgram : (Matrix.gram ℝ b).det = ((starRingEnd ℂ b₁ * b₂).im) ^ 2 := by
    rw [Matrix.det_fin_two]; simp [Matrix.gram_apply, b, Complex.inner, Complex.sq_norm,
      coe_basisOfLinearIndependentOfCardEqFinrank, Complex.normSq_apply]; ring
  exact (sq_eq_sq₀ (ZLattice.covolume_pos (Submodule.span ℤ (Set.range b)) volume).le
    (abs_nonneg _)).mp (by rw [ZLattice.covolume_span_sq_eq_det_gram b, hgram, sq_abs])
private lemma unit_span_props {L : Submodule ℤ ℂ} [DiscreteTopology L] {b₁ b₂ : ℂ}
    (hL : L = Submodule.span ℤ {b₁, b₂}) (h : (starRingEnd ℂ b₁ * b₂).im = 1) :
    IsZLattice ℝ L ∧ ZLattice.covolume L volume = 1 := by
  subst hL; have h0 : (starRingEnd ℂ b₁ * b₂).im ≠ 0 := by rw [h]; exact one_ne_zero
  exact ⟨⟨(span_pair_props h0).2.1⟩, by rw [(span_pair_props h0).2.2, h, abs_one]⟩
/-- The planar lattice `ℤ + ℤ τ` generated by `1` and `τ ∈ ℂ`. -/
def tauLattice (τ : ℂ) : Submodule ℤ ℂ := Submodule.span ℤ {(1 : ℂ), τ}
theorem tauLattice_def (τ : ℂ) : tauLattice τ = Submodule.span ℤ {(1 : ℂ), τ} := by rfl
@[simp] theorem mem_tauLattice_iff {τ z : ℂ} :
    z ∈ tauLattice τ ↔ ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * τ := by
  rw [tauLattice_def, Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, by simpa [zsmul_eq_mul] using h.symm⟩,
    fun ⟨a, b, h⟩ ↦ ⟨a, b, by simpa [zsmul_eq_mul] using h.symm⟩⟩
theorem discreteTopology_tauLattice {τ : ℂ} (hτ : τ.im ≠ 0) : DiscreteTopology (tauLattice τ) :=
  tauLattice_def τ ▸ (span_pair_props (by simpa using hτ)).1
theorem isZLattice_tauLattice {τ : ℂ} (hτ : τ.im ≠ 0) [DiscreteTopology (tauLattice τ)] :
    IsZLattice ℝ (tauLattice τ) := ⟨tauLattice_def τ ▸ (span_pair_props (by simpa)).2.1⟩
theorem covolume_tauLattice {τ : ℂ} (hτ : 0 < τ.im) :
    ZLattice.covolume (tauLattice τ) volume = τ.im := by
  rw [tauLattice_def, (span_pair_props (by simpa using hτ.ne')).2.2]; simp [abs_of_pos hτ]
/-- The unit-covolume lattice `(√(Im τ))⁻¹ · (ℤ + ℤ τ)` attached to `τ ∈ ℂ`. -/
noncomputable def unimodularTauLattice (τ : ℂ) : Submodule ℤ ℂ :=
  Submodule.span ℤ {(((Real.sqrt τ.im)⁻¹ : ℝ) : ℂ), (((Real.sqrt τ.im)⁻¹ : ℝ) : ℂ) * τ}
theorem unimodularTauLattice_def (τ : ℂ) : unimodularTauLattice τ = Submodule.span ℤ
    {(((Real.sqrt τ.im)⁻¹ : ℝ) : ℂ), (((Real.sqrt τ.im)⁻¹ : ℝ) : ℂ) * τ} := by rfl
theorem unimodularTauLattice_eq_complexScaleLattice (τ : ℂ) :
    unimodularTauLattice τ =
      complexScaleLattice (((Real.sqrt τ.im)⁻¹ : ℝ) : ℂ) (tauLattice τ) := by
  rw [unimodularTauLattice_def, complexScaleLattice_def, tauLattice_def, Submodule.map_span]
  congr 1; ext x; simp
instance instDiscreteTopologyUnimodularTauLattice (τ : ℂ) :
    DiscreteTopology (unimodularTauLattice τ) := by
  by_cases hτ : 0 < τ.im
  · let _ := discreteTopology_tauLattice hτ.ne'; rw [unimodularTauLattice_eq_complexScaleLattice]
    exact discreteTopology_complexScaleLattice
      (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hτ).ne')) (tauLattice τ)
  · rw [show unimodularTauLattice τ = ⊥ by
      rw [unimodularTauLattice_def, Real.sqrt_eq_zero_of_nonpos (not_lt.mp hτ), inv_zero,
        Complex.ofReal_zero, zero_mul, Set.pair_eq_singleton, Submodule.span_zero_singleton]]
    infer_instance
private lemma unimodular_im_eq_one {τ : ℂ} (hτ : 0 < τ.im) :
    (starRingEnd ℂ (((Real.sqrt τ.im)⁻¹ : ℝ) : ℂ) *
      ((((Real.sqrt τ.im)⁻¹ : ℝ) : ℂ) * τ)).im = 1 := by
  rw [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt hτ.le,
    Complex.im_ofReal_mul, inv_mul_cancel₀ hτ.ne']
theorem isZLattice_unimodularTauLattice {τ : ℂ} (hτ : 0 < τ.im) :
    IsZLattice ℝ (unimodularTauLattice τ) :=
  (unit_span_props (unimodularTauLattice_def τ) (unimodular_im_eq_one hτ)).1
theorem covolume_unimodularTauLattice {τ : ℂ} (hτ : 0 < τ.im) :
    ZLattice.covolume (unimodularTauLattice τ) volume = 1 :=
  (unit_span_props (unimodularTauLattice_def τ) (unimodular_im_eq_one hτ)).2
/-- Rotated unit-covolume lattice `e^{i θ} · unimodularTauLattice τ`. -/
noncomputable def rotatedUnimodularTauLattice (θ : ℝ) (τ : ℂ) : Submodule ℤ ℂ :=
  complexScaleLattice (Complex.exp ((θ : ℂ) * Complex.I)) (unimodularTauLattice τ)
theorem rotatedUnimodularTauLattice_def (θ : ℝ) (τ : ℂ) : rotatedUnimodularTauLattice θ τ =
    complexScaleLattice (Complex.exp ((θ : ℂ) * Complex.I)) (unimodularTauLattice τ) := by rfl
instance instDiscreteTopologyRotatedUnimodularTauLattice (θ : ℝ) (τ : ℂ) :
    DiscreteTopology (rotatedUnimodularTauLattice θ τ) :=
  discreteTopology_complexScaleLattice (Complex.exp_ne_zero _) (unimodularTauLattice τ)
theorem isZLattice_rotatedUnimodularTauLattice (θ : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    IsZLattice ℝ (rotatedUnimodularTauLattice θ τ) := by
  let _ := isZLattice_unimodularTauLattice hτ
  let _ := discreteTopology_complexScaleLattice (c := Complex.exp ((θ : ℂ) * Complex.I))
    (Complex.exp_ne_zero _) (unimodularTauLattice τ)
  exact ⟨(isZLattice_complexScaleLattice (c := Complex.exp ((θ : ℂ) * Complex.I))
    (Complex.exp_ne_zero _) (unimodularTauLattice τ)).span_top⟩
theorem covolume_rotatedUnimodularTauLattice (θ : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    ZLattice.covolume (rotatedUnimodularTauLattice θ τ) volume = 1 := by
  let c : ℂ := Complex.exp ((θ : ℂ) * Complex.I); let s : ℂ := (((Real.sqrt τ.im)⁻¹ : ℝ) : ℂ)
  refine (unit_span_props (b₁ := c * s) (b₂ := c * (s * τ)) (by
    rw [rotatedUnimodularTauLattice_def, unimodularTauLattice_def, complexScaleLattice_def,
      Submodule.map_span]; congr 1; ext x; simp [c, s]) (by
    rw [show starRingEnd ℂ (c * s) * (c * (s * τ)) = (c * starRingEnd ℂ c) *
        (starRingEnd ℂ s * (s * τ)) by rw [map_mul]; ring, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one,
      one_mul, unimodular_im_eq_one hτ])).2
/-- Unit-covolume planar lattice attached to `g ∈ SL(2, ℝ)` via the standard basis `(1, i)`. -/
def sl2ComplexLattice (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Submodule ℤ ℂ :=
  Submodule.span ℤ {(g.1 0 0 : ℂ) + (g.1 1 0 : ℂ) * Complex.I,
    (g.1 0 1 : ℂ) + (g.1 1 1 : ℂ) * Complex.I}
theorem sl2ComplexLattice_def (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    sl2ComplexLattice g = Submodule.span ℤ {(g.1 0 0 : ℂ) + (g.1 1 0 : ℂ) * Complex.I,
      (g.1 0 1 : ℂ) + (g.1 1 1 : ℂ) * Complex.I} := by rfl
private lemma sl2ComplexLattice_im_eq_one (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (starRingEnd ℂ ((g.1 0 0 : ℂ) + (g.1 1 0 : ℂ) * Complex.I) *
      ((g.1 0 1 : ℂ) + (g.1 1 1 : ℂ) * Complex.I)).im = 1 :=
  (by simp [Complex.mul_im]; ring : _ = g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0).trans
    (by simpa only [Matrix.det_fin_two] using Matrix.SpecialLinearGroup.det_coe g)
instance instDiscreteTopologySl2ComplexLattice (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    DiscreteTopology (sl2ComplexLattice g) := sl2ComplexLattice_def g ▸
  (span_pair_props (by rw [sl2ComplexLattice_im_eq_one g]; exact one_ne_zero)).1
instance instIsZLatticeSl2ComplexLattice (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    IsZLattice ℝ (sl2ComplexLattice g) :=
  (unit_span_props (sl2ComplexLattice_def g) (sl2ComplexLattice_im_eq_one g)).1
theorem covolume_sl2ComplexLattice (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    ZLattice.covolume (sl2ComplexLattice g) volume = 1 :=
  (unit_span_props (sl2ComplexLattice_def g) (sl2ComplexLattice_im_eq_one g)).2
theorem sl2ComplexLattice_eq_rotatedUnimodularTauLattice
    (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    let c : ℂ := (g.1 0 0 : ℂ) + (g.1 1 0 : ℂ) * Complex.I
    let d : ℂ := (g.1 0 1 : ℂ) + (g.1 1 1 : ℂ) * Complex.I
    0 < (d / c).im ∧ sl2ComplexLattice g = rotatedUnimodularTauLattice c.arg (d / c) := by
  intro c d; have him1 : (starRingEnd ℂ c * d).im = 1 := sl2ComplexLattice_im_eq_one g
  have hc0 : c ≠ 0 := fun h0 ↦ by simp [h0] at him1
  have htau_im : (d / c).im = 1 / ‖c‖ ^ 2 := by
    rw [show d / c = (((‖c‖ ^ 2)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ c * d) by
      rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq]; ring,
      Complex.im_ofReal_mul, him1, mul_one, one_div]
  have hrot : Complex.exp ((c.arg : ℂ) * Complex.I) * (((Real.sqrt (d / c).im)⁻¹ : ℝ) : ℂ) = c := by
    rw [htau_im, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (norm_nonneg c), one_div,
      inv_inv, mul_comm]; exact Complex.norm_mul_exp_arg_mul_I c
  refine ⟨by rw [htau_im]; positivity, ?_⟩
  rw [rotatedUnimodularTauLattice_def, unimodularTauLattice_eq_complexScaleLattice,
    ← complexScaleLattice_mul, hrot, complexScaleLattice_def, tauLattice_def, Submodule.map_span,
    sl2ComplexLattice_def]; congr 1; ext x
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, LinearMap.mulLeft_apply]
  exact ⟨by rintro (rfl | rfl); exacts [⟨1, Or.inl rfl, mul_one c⟩,
      ⟨d / c, Or.inr rfl, mul_div_cancel₀ d hc0⟩],
    by rintro ⟨y, rfl | rfl, rfl⟩; exacts [Or.inl (mul_one c), Or.inr (mul_div_cancel₀ d hc0)]⟩
end ComplexScaleAndParametrization
section NonReducedAlgebraicConstraint
private lemma tripodLegVec_step (i : Fin 3) :
    tripodLegVec (i + 1) = tripodLegVec i * (-starRingEnd ℂ torricelliRoot) ∧
    tripodLegVec (i + 2) = tripodLegVec i * (-torricelliRoot) := by
  have hm := torricelliRoot_mul_conj; have h1 := torricelliRoot_sq
  have h2 := conj_torricelliRoot_sq
  rcases (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) i with rfl | rfl | rfl
  · change tripodLegVec 1 = tripodLegVec 0 * _ ∧ tripodLegVec 2 = tripodLegVec 0 * _
    rw [tripodLegVec_zero, tripodLegVec_one, tripodLegVec_two, one_mul, one_mul, h1, h2]
    exact ⟨rfl, rfl⟩
  · change tripodLegVec 2 = tripodLegVec 1 * _ ∧ tripodLegVec 0 = tripodLegVec 1 * _
    rw [tripodLegVec_zero, tripodLegVec_one, tripodLegVec_two, h1, h2]
    exact ⟨by linear_combination -h2, by linear_combination -hm⟩
  · change tripodLegVec 0 = tripodLegVec 2 * _ ∧ tripodLegVec 1 = tripodLegVec 2 * _
    rw [tripodLegVec_zero, tripodLegVec_one, tripodLegVec_two, h1, h2]
    exact ⟨by linear_combination -hm, by linear_combination -h1⟩
private lemma canonLift_ray_vectors {z w : ℂ} (hzw : 0 < (starRingEnd ℂ z * w).im)
    (hAng : AllAnglesLtTwoPiDivThree 0 z w) (i : Fin 3) {t_leg : ℝ}
    (ht_lt : t_leg < canonLengths z w i) :
    let ℓ := canonLengths z w; let Φ := canonPhi z w hzw
    let v := Φ ((t_leg : ℂ) * tripodLegVec i) - Φ (metricTripodEndpoint ℓ i)
    let z' := Φ (metricTripodEndpoint ℓ (i + 1)) - Φ (metricTripodEndpoint ℓ i)
    let w' := Φ (metricTripodEndpoint ℓ (i + 2)) - Φ (metricTripodEndpoint ℓ i)
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ v ≠ 0 ∧ 0 < (starRingEnd ℂ z' * w').im ∧
      z' = (((ℓ i / (ℓ i - t_leg) : ℝ) : ℂ) + (c₁ : ℂ) * starRingEnd ℂ torricelliRoot) * v ∧
      w' = (((ℓ i / (ℓ i - t_leg) : ℝ) : ℂ) + (c₂ : ℂ) * torricelliRoot) * v := by
  intro ℓ Φ v z' w'; have hd : 0 < ℓ i - t_leg := sub_pos.mpr ht_lt
  have hℓ_pos := canonLengths_pos hzw hAng; have hΦ := canonPhi_apply (z := z) hzw
  have hv_eq : v = ((ℓ i - t_leg : ℝ) : ℂ) *
      (torricelliPoint z w / (‖torricelliPoint z w‖ : ℂ) * tripodLegVec i) := by
    dsimp only [v, Φ]; rw [hΦ, hΦ, metricTripodEndpoint_def]; push_cast; ring
  have hu_ne := torricelliPoint_ne_zero_of_im_pos hzw
  have hv_ne : v ≠ 0 := hv_eq ▸ mul_ne_zero (Complex.ofReal_ne_zero.mpr hd.ne') (mul_ne_zero
    (div_ne_zero hu_ne (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu_ne)))
    (tripodLegVec_ne_zero i))
  let r_p := ℓ i / (ℓ i - t_leg); let c₁ := ℓ (i + 1) / (ℓ i - t_leg)
  let c₂ := ℓ (i + 2) / (ℓ i - t_leg); obtain ⟨hleg1, hleg2⟩ := tripodLegVec_step i
  have hne' : (ℓ i : ℂ) - (t_leg : ℂ) ≠ 0 := sub_ne_zero.mpr (mt Complex.ofReal_inj.mp ht_lt.ne')
  have hz'_eq : z' = ((r_p : ℂ) + (c₁ : ℂ) * starRingEnd ℂ torricelliRoot) * v := by
    dsimp only [z', Φ, r_p, c₁]; rw [hΦ, hΦ, metricTripodEndpoint_def, metricTripodEndpoint_def,
      hleg1, hv_eq]; push_cast; field_simp [hne']; ring
  have hw'_eq : w' = ((r_p : ℂ) + (c₂ : ℂ) * torricelliRoot) * v := by
    dsimp only [w', Φ, r_p, c₂]; rw [hΦ, hΦ, metricTripodEndpoint_def, metricTripodEndpoint_def,
      hleg2, hv_eq]; push_cast; field_simp [hne']; ring
  have hrp : 0 < r_p := div_pos (hℓ_pos i) hd; have hc₁ : 0 < c₁ := div_pos (hℓ_pos (i + 1)) hd
  have hc₂ : 0 < c₂ := div_pos (hℓ_pos (i + 2)) hd
  refine ⟨c₁, c₂, hc₁, hc₂, hv_ne, ?_, hz'_eq, hw'_eq⟩
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hvv : starRingEnd ℂ v * v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [show starRingEnd ℂ z' * w' = ((‖v‖ ^ 2 : ℝ) : ℂ) *
      (((r_p : ℂ) + (c₁ : ℂ) * torricelliRoot) * ((r_p : ℂ) + (c₂ : ℂ) * torricelliRoot)) by
      rw [hz'_eq, hw'_eq, map_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
        Complex.conj_conj, ← hvv]; ring, Complex.im_ofReal_mul,
    show (((r_p : ℂ) + (c₁ : ℂ) * torricelliRoot) * ((r_p : ℂ) + (c₂ : ℂ) * torricelliRoot)).im =
      (r_p * c₁ + r_p * c₂ + c₁ * c₂) * (√3 / 2) by
      simp [Complex.mul_im, torricelliRoot_re, torricelliRoot_im]; ring]; positivity
private lemma ray_im_zero {Z W : ℂ} {R C₁ C₂ : ℝ}
    (hZ : Z - (R : ℂ) = (C₁ : ℂ) * starRingEnd ℂ torricelliRoot)
    (hW : W - (R : ℂ) = (C₂ : ℂ) * torricelliRoot) :
    Z.im + √3 * (Z.re - R) = 0 ∧ W.im - √3 * (W.re - R) = 0 := by
  have h1 : (torricelliRoot * (Z - (R : ℂ))).im = 0 := by
    rw [hZ, mul_left_comm, torricelliRoot_mul_conj, mul_one, Complex.ofReal_im]
  have h2 : (starRingEnd ℂ torricelliRoot * (W - (R : ℂ))).im = 0 := by
    rw [hW, mul_left_comm, conj_mul_torricelliRoot, mul_one, Complex.ofReal_im]
  have e1 : (torricelliRoot * (Z - (R : ℂ))).im = (Z.im + √3 * (Z.re - R)) / 2 := by
    simp [Complex.mul_im, torricelliRoot_re, torricelliRoot_im]; ring
  have e2 : (starRingEnd ℂ torricelliRoot * (W - (R : ℂ))).im = (W.im - √3 * (W.re - R)) / 2 := by
    simp [Complex.mul_im, torricelliRoot_re, torricelliRoot_im]; ring
  exact ⟨by linarith, by linarith⟩
/-- **Normalized rational-line constraint for non-reduced tripods**: when a canonical tripod lift
with endpoints `0`, `z = a_z + b_z τ`, `w = a_w + b_w τ` (`0 < τ.im`) passes through `1` on leg `0`
(`0 ≤ t < canonLengths z w 0`), `τ = s + i √3 t'` (`t' = τ.im / √3`) satisfies the linear system and
rational-line equation `(b_z + b_w) t' + (a_z - a_w) + (b_z - b_w) s = 0` with
`(b_z + b_w, b_z - b_w) ≠ (0, 0)`. -/
theorem nonReduced_rational_line_constraint {τ : ℂ} (hτ : 0 < τ.im) (a_z b_z a_w b_w : ℤ)
    (hzw : 0 < (starRingEnd ℂ ((a_z : ℂ) + (b_z : ℂ) * τ) * ((a_w : ℂ) + (b_w : ℂ) * τ)).im)
    (hAng : AllAnglesLtTwoPiDivThree 0 ((a_z : ℂ) + (b_z : ℂ) * τ) ((a_w : ℂ) + (b_w : ℂ) * τ))
    {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < canonLengths ((a_z : ℂ) + (b_z : ℂ) * τ) ((a_w : ℂ) + (b_w : ℂ) * τ) 0)
    (h1 : canonPhi ((a_z : ℂ) + (b_z : ℂ) * τ) ((a_w : ℂ) + (b_w : ℂ) * τ) hzw
      ((t : ℂ) * tripodLegVec 0) = 1) :
    ∃ r_p : ℝ, 1 ≤ r_p ∧ (b_z : ℝ) * (τ.im / √3) + (a_z : ℝ) + (b_z : ℝ) * τ.re - r_p = 0 ∧
      (b_w : ℝ) * (τ.im / √3) - (a_w : ℝ) - (b_w : ℝ) * τ.re + r_p = 0 ∧
      (b_z + b_w : ℝ) * (τ.im / √3) + (a_z - a_w : ℝ) + (b_z - b_w : ℝ) * τ.re = 0 ∧
      (b_z + b_w ≠ 0 ∨ b_z - b_w ≠ 0) := by
  let z : ℂ := (a_z : ℂ) + (b_z : ℂ) * τ; let w : ℂ := (a_w : ℂ) + (b_w : ℂ) * τ
  obtain ⟨c₁, c₂, _, _, _, _, hz_eq, hw_eq⟩ := canonLift_ray_vectors hzw hAng 0 ht1
  have hend0 := canonPhi_endpoint hzw 0; have hend1 := canonPhi_endpoint hzw 1
  have hend2 := canonPhi_endpoint hzw 2
  dsimp only at hend0 hend1 hend2; change _ = _ at hz_eq hw_eq
  rw [h1, hend0, sub_zero, show (0 : Fin 3) + 1 = 1 from rfl, hend1, sub_zero, mul_one] at hz_eq
  rw [h1, hend0, sub_zero, show (0 : Fin 3) + 2 = 2 from rfl, hend2, sub_zero, mul_one] at hw_eq
  let r_p := canonLengths z w 0 / (canonLengths z w 0 - t)
  obtain ⟨him1, him2⟩ := ray_im_zero (Z := z) (W := w) (R := r_p) (C₁ := c₁) (C₂ := c₂)
    (sub_eq_iff_eq_add'.mpr hz_eq) (sub_eq_iff_eq_add'.mpr hw_eq)
  have hs3 : (√3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity); have _ := hτ
  dsimp only [z, w] at him1 him2; simp only [Complex.add_im, Complex.add_re, Complex.mul_im,
    Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, zero_add]
    at him1 him2
  have hb_nz : b_z + b_w ≠ 0 ∨ b_z - b_w ≠ 0 := by
    by_contra! h0; obtain ⟨rfl, rfl⟩ : b_z = 0 ∧ b_w = 0 := ⟨by omega, by omega⟩
    simp only [Int.cast_zero, zero_mul, add_zero, map_intCast, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, mul_zero, lt_self_iff_false] at hzw
  have heq1 : (b_z : ℝ) * (τ.im / √3) + (a_z : ℝ) + (b_z : ℝ) * τ.re - r_p = 0 :=
    mul_left_cancel₀ hs3 (by field_simp [hs3]; linarith)
  have heq2 : (b_w : ℝ) * (τ.im / √3) - (a_w : ℝ) - (b_w : ℝ) * τ.re + r_p = 0 :=
    mul_left_cancel₀ hs3 (by field_simp [hs3]; linarith)
  exact ⟨r_p, (one_le_div (sub_pos.mpr ht1)).mpr (by linarith), heq1, heq2, by linarith, hb_nz⟩
private noncomputable def nonReducedPoly (q : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (s t : ℝ) : ℝ :=
  ((q.2.2.2.1 + q.2.2.2.2.2 : ℝ) * (q.1 : ℝ) - (q.2.2.1 + q.2.2.2.2.1 : ℝ) * (q.2.1 : ℝ)) * t +
    √3 * ((q.2.2.1 - q.2.2.2.2.1 : ℝ) * (q.1 : ℝ) + ((q.2.2.1 - q.2.2.2.2.1 : ℝ) * (q.2.1 : ℝ) +
      (q.2.2.2.1 - q.2.2.2.2.2 : ℝ) * (q.1 : ℝ)) * s +
      (q.2.2.2.1 - q.2.2.2.2.2 : ℝ) * (q.2.1 : ℝ) * (s ^ 2 + t ^ 2))
private lemma exists_nonReducedPoly_eq_zero {τ : ℂ} (hτ : 0 < τ.im)
    (hnr : ∃ ⅄ : TorusTripod (tauLattice τ), IsNonReducedImmersed ⅄) :
    ∃ q : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ, (q.1 ≠ 0 ∨ q.2.1 ≠ 0) ∧
      (q.2.2.1 ≠ q.2.2.2.2.1 ∨ q.2.2.2.1 ≠ q.2.2.2.2.2) ∧ nonReducedPoly q τ.re τ.im = 0 := by
  let _ := discreteTopology_tauLattice hτ.ne'; obtain ⟨⅄, h⅄⟩ := hnr
  let p := canonicalLiftEquiv (tauLattice τ) ⅄
  rw [show ⅄ = Quotient.mk (tripodEquivSetoid _) (tripodOfCanonLiftPair _ p) from
    ((canonicalLiftEquiv _).symm_apply_apply ⅄).symm, isNonReducedImmersed_mk_iff] at h⅄
  obtain ⟨x, hx0, hx_ne⟩ := h⅄; rw [tripodOfCanonLiftPair_immersion_apply] at hx0
  have hlen_eq := tripodOfCanonLiftPair_lengths (tauLattice τ) p; have hzw := p.2.2.2.1
  let ℓ := canonLengths p.1.1 p.1.2; let Φ := canonPhi p.1.1 p.1.2 hzw
  obtain ⟨i, t_leg, ⟨_, ht_le⟩, hx_eq⟩ := mem_metricTripodGraph_iff.mp x.2; rw [hlen_eq] at ht_le
  have ht_lt : t_leg < ℓ i := lt_of_le_of_ne ht_le fun heq ↦
    hx_ne i (by rw [hx_eq, heq, hlen_eq, metricTripodEndpoint_def])
  have hend : ∀ j : Fin 3, Φ (metricTripodEndpoint ℓ j) ∈ tauLattice τ := fun j ↦ by
    dsimp only [Φ, ℓ]; rw [canonPhi_endpoint hzw j]
    rcases (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) j with rfl | rfl | rfl <;>
      [exact (tauLattice τ).zero_mem; exact p.2.1; exact p.2.2.1]
  obtain ⟨c₁, c₂, _, _, hv_ne, hzw'_im, hz'_eq, hw'_eq⟩ :=
    canonLift_ray_vectors hzw p.2.2.2.2.1 i ht_lt
  set v := Φ ((t_leg : ℂ) * tripodLegVec i) - Φ (metricTripodEndpoint ℓ i)
  set z' := Φ (metricTripodEndpoint ℓ (i + 1)) - Φ (metricTripodEndpoint ℓ i)
  set w' := Φ (metricTripodEndpoint ℓ (i + 2)) - Φ (metricTripodEndpoint ℓ i)
  obtain ⟨m, n, hmn⟩ := mem_tauLattice_iff.mp
    ((tauLattice τ).sub_mem (hx_eq ▸ torusMk_eq_zero_iff.mp hx0) (hend i))
  obtain ⟨a_z, b_z, hzb⟩ := mem_tauLattice_iff.mp ((tauLattice τ).sub_mem (hend (i + 1)) (hend i))
  obtain ⟨a_w, b_w, hwb⟩ := mem_tauLattice_iff.mp ((tauLattice τ).sub_mem (hend (i + 2)) (hend i))
  have hmn_nz : m ≠ 0 ∨ n ≠ 0 := by
    by_contra! h0; rcases h0 with ⟨rfl, rfl⟩
    rw [Int.cast_zero, zero_mul, add_zero] at hmn; exact hv_ne hmn
  have hzw_ne : a_z ≠ a_w ∨ b_z ≠ b_w := by
    by_contra! h0; rcases h0 with ⟨rfl, rfl⟩
    have h0 : 0 < (starRingEnd ℂ w' * w').im := by
      have hz_eq_w : z' = w' := hzb.trans hwb.symm; rwa [hz_eq_w] at hzw'_im
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_im] at h0
    exact lt_irrefl 0 h0
  have hvv : v * starRingEnd ℂ v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  obtain ⟨him1, him2⟩ := ray_im_zero (Z := z' * starRingEnd ℂ v) (W := w' * starRingEnd ℂ v)
    (R := (ℓ i / (ℓ i - t_leg)) * ‖v‖ ^ 2) (C₁ := c₁ * ‖v‖ ^ 2) (C₂ := c₂ * ‖v‖ ^ 2)
    (by rw [show z' = _ from hz'_eq, mul_assoc, hvv]; push_cast; ring)
    (by rw [show w' = _ from hw'_eq, mul_assoc, hvv]; push_cast; ring)
  have hsum : ((z' + w') * starRingEnd ℂ v).im + √3 * ((z' - w') * starRingEnd ℂ v).re = 0 := by
    rw [show (z' + w') * starRingEnd ℂ v = z' * starRingEnd ℂ v + w' * starRingEnd ℂ v by ring,
      show (z' - w') * starRingEnd ℂ v = z' * starRingEnd ℂ v - w' * starRingEnd ℂ v by ring,
      Complex.add_im, Complex.sub_re]; linarith [him1, him2]
  refine ⟨(m, n, a_z, b_z, a_w, b_w), hmn_nz, hzw_ne, ?_⟩
  dsimp only [nonReducedPoly]; rw [← hsum, show z' = _ from hzb, show w' = _ from hwb,
    show v = _ from hmn]; simp [Complex.mul_im, Complex.mul_re]; ring
end NonReducedAlgebraicConstraint
section AlmostEveryLatticeReduced
private lemma volume_nonReducedPoly_zero_set {q : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ}
    (hmn : q.1 ≠ 0 ∨ q.2.1 ≠ 0) (hzw : q.2.2.1 ≠ q.2.2.2.2.1 ∨ q.2.2.2.1 ≠ q.2.2.2.2.2) :
    volume { τ : ℂ | nonReducedPoly q τ.re τ.im = 0 } = 0 := by
  let S : Set (ℝ × ℝ) := { p : ℝ × ℝ | nonReducedPoly q p.1 p.2 = 0 }
  have hS_closed : IsClosed S := isClosed_eq (by dsimp [nonReducedPoly]; fun_prop) continuous_const
  rw [show { τ : ℂ | nonReducedPoly q τ.re τ.im = 0 } = Complex.measurableEquivRealProd ⁻¹' S
    from rfl, Complex.volume_preserving_equiv_real_prod.measure_preimage
      hS_closed.measurableSet.nullMeasurableSet]
  set m : ℝ := (q.1 : ℝ); set n : ℝ := (q.2.1 : ℝ)
  set A₁ : ℝ := (q.2.2.1 + q.2.2.2.2.1 : ℝ); set B₁ : ℝ := (q.2.2.2.1 + q.2.2.2.2.2 : ℝ)
  set A₂ : ℝ := (q.2.2.1 - q.2.2.2.2.1 : ℝ); set B₂ : ℝ := (q.2.2.2.1 - q.2.2.2.2.2 : ℝ)
  have hpoly : ∀ s t : ℝ, nonReducedPoly q s t =
      (B₁ * m - A₁ * n) * t + √3 * (A₂ * m + (A₂ * n + B₂ * m) * s + B₂ * n * (s ^ 2 + t ^ 2)) :=
    fun _ _ ↦ rfl
  have hs3 : (√3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  change (volume.prod volume) S = 0
  by_cases ht_nz : √3 * (B₂ * n) ≠ 0 ∨ B₁ * m - A₁ * n ≠ 0
  · rw [Measure.prod_apply hS_closed.measurableSet]
    have hsl : ∀ s : ℝ, volume (Prod.mk s ⁻¹' S) = 0 := fun s ↦ by
      set a := √3 * (B₂ * n); set b := B₁ * m - A₁ * n
      set c := √3 * (A₂ * m + (A₂ * n + B₂ * m) * s + B₂ * n * s ^ 2)
      rw [show Prod.mk s ⁻¹' S = { t : ℝ | a * t ^ 2 + b * t + c = 0 } by
        ext t; simp only [S, Set.mem_preimage, Set.mem_ofPred, hpoly, a, b, c]
        exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩]
      by_cases ha : a ≠ 0
      · by_cases hne : ({ t : ℝ | a * t ^ 2 + b * t + c = 0 }).Nonempty
        · obtain ⟨t₁, ht₁⟩ := hne
          refine measure_mono_null (t := {-b / a - t₁, t₁}) (fun t ht ↦ ?_)
            ((Set.finite_singleton t₁ |>.insert _).measure_zero volume)
          have h1 : a * t ^ 2 + b * t + c = 0 := ht; have h2 : a * t₁ ^ 2 + b * t₁ + c = 0 := ht₁
          exact (mul_eq_zero.mp (by linear_combination h1 - h2 :
            (t - t₁) * (a * (t + t₁) + b) = 0)).elim (Or.inr ∘ sub_eq_zero.mp)
            (fun h0 ↦ Or.inl (mul_left_cancel₀ ha (by field_simp [ha]; linear_combination h0)))
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
      · push Not at ha; have hb : b ≠ 0 := ht_nz.resolve_left (not_not.mpr ha)
        exact measure_mono_null (t := {-c / b}) (fun t (ht : a * t ^ 2 + b * t + c = 0) ↦
          mul_left_cancel₀ hb (by rw [ha, zero_mul, zero_add] at ht; field_simp [hb]; linarith))
          (measure_singleton _)
    simp [hsl]
  · push Not at ht_nz; obtain ⟨h1', h2⟩ := ht_nz
    have h1 : B₂ * n = 0 := (mul_eq_zero.mp h1').resolve_left hs3
    by_cases h3 : A₂ * n + B₂ * m ≠ 0
    · refine measure_mono_null (t := {-A₂ * m / (A₂ * n + B₂ * m)} ×ˢ Set.univ) (fun p
        (hp : nonReducedPoly q p.1 p.2 = 0) ↦ ⟨mul_left_cancel₀ h3 (by
          rw [hpoly, h2, zero_mul, zero_add, h1, zero_mul, add_zero] at hp
          field_simp [h3]; linarith [(mul_eq_zero.mp hp).resolve_left hs3]), trivial⟩)
        (by rw [Measure.prod_prod, measure_singleton, zero_mul])
    · push Not at h3
      have hvan : ∀ x : ℝ, x * m = 0 → x * n = 0 → x = 0 := fun x hxm hxn ↦
        hmn.elim (fun hm ↦ (mul_eq_zero.mp hxm).resolve_right (Int.cast_ne_zero.mpr hm))
          (fun hn ↦ (mul_eq_zero.mp hxn).resolve_right (Int.cast_ne_zero.mpr hn))
      have hA₂m_ne : A₂ * m ≠ 0 := fun h4 ↦ by
        have hB₂ : B₂ = 0 := (em (n = 0)).elim
          (fun hn ↦ hvan B₂ (by rw [hn, mul_zero, zero_add] at h3; exact h3) (by simp [hn]))
          ((mul_eq_zero.mp h1).resolve_right)
        have hA₂ : A₂ = 0 := hvan A₂ h4 (by rw [hB₂, zero_mul, add_zero] at h3; exact h3)
        exact hzw.elim (fun h ↦ h (Int.cast_inj.mp (sub_eq_zero.mp hA₂)))
          (fun h ↦ h (Int.cast_inj.mp (sub_eq_zero.mp hB₂)))
      rw [show S = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun p
        (hp : nonReducedPoly q p.1 p.2 = 0) ↦ mul_ne_zero hs3 hA₂m_ne (by
          rwa [hpoly, h2, zero_mul, zero_add, h3, zero_mul, add_zero, h1, zero_mul, add_zero]
            at hp), measure_empty]
private def exceptionalTauEnvelope : Set ℂ :=
  ⋃ q : { q : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ //
      (q.1 ≠ 0 ∨ q.2.1 ≠ 0) ∧ (q.2.2.1 ≠ q.2.2.2.2.1 ∨ q.2.2.2.1 ≠ q.2.2.2.2.2) },
    { τ : ℂ | nonReducedPoly q.1 τ.re τ.im = 0 }
private lemma volume_exceptionalTauEnvelope : volume exceptionalTauEnvelope = 0 :=
  measure_iUnion_null fun q ↦ volume_nonReducedPoly_zero_set q.2.1 q.2.2
/-- The set of `τ ∈ ℂ` (`0 < τ.im`) admitting a non-reduced tripod has Lebesgue measure zero. -/
theorem volume_setOf_exists_nonReduced_tauLattice :
    volume { τ : ℂ | 0 < τ.im ∧ ∃ ⅄ : TorusTripod (tauLattice τ), IsNonReducedImmersed ⅄ } = 0 :=
  measure_mono_null (fun _ ⟨hτ, hnr⟩ ↦
    let ⟨q, hmn, hzw, hzero⟩ := exists_nonReducedPoly_eq_zero hτ hnr
    Set.mem_iUnion.mpr ⟨⟨q, hmn, hzw⟩, hzero⟩) volume_exceptionalTauEnvelope
private lemma count_zero_imp {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    (h : ∀ R, nonReducedTripodCount Λ R = 0) :
    (∀ R, nonReducedTripodCount Λ R = 0) ∧ (∀ R, nonReducedPrimitiveTripodCount Λ R = 0) ∧
    (fun R : ℝ ↦ (nonReducedTripodCount Λ R : ℝ)) =o[atTop] (fun R : ℝ ↦ R ^ 4) ∧
    (fun R : ℝ ↦ (nonReducedPrimitiveTripodCount Λ R : ℝ)) =o[atTop] (fun R : ℝ ↦ R ^ 4) := by
  have hp : ∀ R, nonReducedPrimitiveTripodCount Λ R = 0 := fun R ↦ by
    have h1 : nonReducedTripodCount Λ R = (nonReducedTripodSet Λ R).ncard := rfl
    have h2 : nonReducedPrimitiveTripodCount Λ R = (nonReducedPrimitiveTripodSet Λ R).ncard := rfl
    rw [h2, show nonReducedPrimitiveTripodSet Λ R = ∅ from Set.eq_empty_iff_forall_notMem.mpr
      fun ⅄ h⅄ ↦ by
        have hm : ⅄ ∈ nonReducedTripodSet Λ R := ⟨h⅄.2.1, h⅄.2.2⟩
        rwa [(Set.ncard_eq_zero (nonReducedTripodSet_finite Λ R)).mp (h1 ▸ h R)] at hm,
      Set.ncard_empty]
  refine ⟨h, hp, ?_, ?_⟩ <;> [simp [h]; simp [hp]]
private lemma zero_counts_of_notMem {τ : ℂ} (hτ : 0 < τ.im) (hnot : τ ∉ exceptionalTauEnvelope) :
    (∀ R, nonReducedTripodCount (tauLattice τ) R = 0) ∧
    (∀ R, nonReducedTripodCount (unimodularTauLattice τ) R = 0) := by
  have hz : ∀ r, nonReducedTripodCount (tauLattice τ) r = 0 := fun r ↦ by
    have h1 : nonReducedTripodCount (tauLattice τ) r =
        (nonReducedTripodSet (tauLattice τ) r).ncard := rfl
    rw [h1, show nonReducedTripodSet (tauLattice τ) r = ∅ from Set.eq_empty_iff_forall_notMem.mpr
      fun ⅄ h⅄ ↦ let ⟨q, hmn, hzw, hzero⟩ := exists_nonReducedPoly_eq_zero hτ ⟨⅄, h⅄.1⟩
        hnot (Set.mem_iUnion.mpr ⟨⟨q, hmn, hzw⟩, hzero⟩), Set.ncard_empty]
  refine ⟨hz, fun r ↦ ?_⟩
  let c : ℂ := (((Real.sqrt τ.im)⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hτ).ne')
  rw [unimodularTauLattice_eq_complexScaleLattice,
    show r = ‖c‖ * (‖c‖⁻¹ * r) by rw [mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hc)],
    nonReducedTripodCount_complexScaleLattice hc, hz]
/-- For a.e. `τ ∈ ℂ` (`0 < τ.im`), `tauLattice τ` and `unimodularTauLattice τ` admit zero
non-reduced tripods. -/
theorem ae_tau_nonReducedTripodCount_eq_zero :
    ∀ᵐ τ : ℂ ∂volume, 0 < τ.im → ∀ R : ℝ, nonReducedTripodCount (tauLattice τ) R = 0 ∧
      nonReducedTripodCount (unimodularTauLattice τ) R = 0 ∧
      nonReducedPrimitiveTripodCount (unimodularTauLattice τ) R = 0 := by
  filter_upwards [compl_mem_ae_iff.mpr volume_exceptionalTauEnvelope] with τ hnot hτ R
  obtain ⟨h1, h2⟩ := zero_counts_of_notMem hτ hnot
  exact ⟨h1 R, h2 R, (count_zero_imp h2).2.1 R⟩
/-- For a.e. `τ ∈ ℂ` (`0 < τ.im`), `tauLattice τ` has `= o(R ^ 4)` non-reduced tripods. -/
theorem ae_tau_nonReducedTripodCount_isLittleO :
    ∀ᵐ τ : ℂ ∂volume, 0 < τ.im →
      (fun R : ℝ ↦ (nonReducedTripodCount (tauLattice τ) R : ℝ)) =o[atTop] (fun R : ℝ ↦ R ^ 4) ∧
      ∀ [DiscreteTopology (tauLattice τ)], (fun R : ℝ ↦
        (nonReducedPrimitiveTripodCount (tauLattice τ) R : ℝ)) =o[atTop] (fun R : ℝ ↦ R ^ 4) := by
  filter_upwards [ae_tau_nonReducedTripodCount_eq_zero] with τ hτ hpos
  exact ⟨by simp [fun R ↦ (hτ hpos R).1], (count_zero_imp fun R ↦ (hτ hpos R).1).2.2.2⟩
/-- For a.e. `τ ∈ ℂ` (`0 < τ.im`), `unimodularTauLattice τ` has `= o(R ^ 4)` non-reduced tripods. -/
theorem ae_unimodularTau_nonReducedTripodCount_isLittleO :
    ∀ᵐ τ : ℂ ∂volume, 0 < τ.im → (fun R : ℝ ↦
      (nonReducedTripodCount (unimodularTauLattice τ) R : ℝ)) =o[atTop] (fun R : ℝ ↦ R ^ 4) ∧
      (fun R : ℝ ↦ (nonReducedPrimitiveTripodCount (unimodularTauLattice τ) R : ℝ)) =o[atTop]
        (fun R : ℝ ↦ R ^ 4) := by
  filter_upwards [ae_tau_nonReducedTripodCount_eq_zero] with τ hτ hpos
  exact ⟨by simp [fun R ↦ (hτ hpos R).2.1], by simp [fun R ↦ (hτ hpos R).2.2]⟩
/-- For a.e. `τ ∈ ℂ` (`0 < τ.im`), reduced and primitive tripod counts on `unimodularTauLattice τ`
coincide for every `R : ℝ`. -/
theorem ae_unimodularTau_reducedTripodCount_eq_primitive :
    ∀ᵐ τ : ℂ ∂volume, 0 < τ.im → ∀ R : ℝ,
      reducedTripodCount (unimodularTauLattice τ) R =
        primitiveTripodCount (unimodularTauLattice τ) R := by
  filter_upwards [ae_tau_nonReducedTripodCount_eq_zero] with τ hτ hpos R
  have hpart := primitiveTripodCount_eq_reduced_add_nonReducedPrimitive (unimodularTauLattice τ) R
  rw [(hτ hpos R).2.2, add_zero] at hpart; exact hpart.symm
/-- For a.e. `(θ, τ) ∈ ℝ × ℂ` (`0 < τ.im`), `rotatedUnimodularTauLattice θ τ` has zero non-reduced
tripods (`= o(R ^ 4)`). -/
theorem ae_rotatedUnimodularTau_nonReducedTripodCount_isLittleO :
    ∀ᵐ p : ℝ × ℂ ∂volume, 0 < p.2.im →
      (∀ R : ℝ, nonReducedTripodCount (rotatedUnimodularTauLattice p.1 p.2) R = 0) ∧
      (fun R : ℝ ↦ (nonReducedTripodCount (rotatedUnimodularTauLattice p.1 p.2) R : ℝ)) =o[atTop]
        (fun R : ℝ ↦ R ^ 4) ∧ (fun R : ℝ ↦
        (nonReducedPrimitiveTripodCount (rotatedUnimodularTauLattice p.1 p.2) R : ℝ)) =o[atTop]
        (fun R : ℝ ↦ R ^ 4) := by
  have hnull : volume (Set.univ ×ˢ exceptionalTauEnvelope : Set (ℝ × ℂ)) = 0 := by
    change (volume.prod volume) (Set.univ ×ˢ exceptionalTauEnvelope) = 0
    rw [Measure.prod_prod, volume_exceptionalTauEnvelope, mul_zero]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp hpos
  have hz_uni := (zero_counts_of_notMem hpos (fun hm ↦ hp ⟨trivial, hm⟩)).2
  have hz_rot : ∀ r, nonReducedTripodCount (rotatedUnimodularTauLattice p.1 p.2) r = 0 := fun r ↦ by
    rw [rotatedUnimodularTauLattice_def,
      show r = ‖Complex.exp ((p.1 : ℂ) * Complex.I)‖ *
        (‖Complex.exp ((p.1 : ℂ) * Complex.I)‖⁻¹ * r) by
        rw [mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _))],
      nonReducedTripodCount_complexScaleLattice (Complex.exp_ne_zero _), hz_uni]
  have ⟨h1, _, h3, h4⟩ := count_zero_imp hz_rot; exact ⟨h1, h3, h4⟩
end AlmostEveryLatticeReduced
end TorusTripod
end Papers.arxiv_2111_01891
