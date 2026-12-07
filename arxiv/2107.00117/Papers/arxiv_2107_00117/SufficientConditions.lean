module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armand Gissler, Tim Hoheisel, "A note on
   the K-epigraph", arXiv:2107.00117 (v1), https://arxiv.org/abs/2107.00117. Original paper
   copyright (c) 2021 Armand Gissler, Tim Hoheisel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2107_00117.HorizonCharacterization
public import Papers.arxiv_2107_00117.SmallestCones

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.List.TFAE
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Sufficient Conditions for $K$-Epigraphs to Equal the Closed Convex Hull of the Graph

This module formalizes Section 4.3 (lines 1362–1575) of `arXiv:2107.00117v1`
under standard Lean axioms:

1. **Scalar sufficient conditions**: closed convex hull of the graph of `clFun f` equals
   that of `f` restricted to `intrinsicInterior ℝ (effDom f)`, equivalence of affine majorants on
   `effDom (clFun f)`, `intrinsicInterior ℝ (effDom f)`, and `effDom f` (when `f` is relatively
   closed on `effDom f`), and three-way TFAE characterizations for functions in `gammaSet E` and
   `gamma0OnSet (effDom f)`.
2. **Vector-valued sufficient conditions**: general ray-witness sufficient condition via a subset
   `L ⊆ K ∩ rangeMap F` with `closure (coneHull L) = K`, polyhedral finitely generated special
   case, lower-semicontinuous scalarizations on `intrinsicInterior ℝ K` when `K ⊆ dualCone K`,
   and the self-dual/relative-interior sufficient condition.

## Main declarations

- Scalar lemmas and corollaries: `closedConvexHull_graphEReal_clFun_eq`,
  `isAffineMajorantOn_clFun_iff_intrinsicInterior`,
  `hasAffineMajorantOn_clFun_iff_intrinsicInterior`, `isAffineMajorantOn_clFun_iff_effDom`,
  `hasAffineMajorantOn_clFun_iff_effDom`, `tfae_closedConvexHull_graphEReal_intrinsicInterior`,
  `tfae_closedConvexHull_graphEReal_of_mem_gamma0OnSet`.
- Vector-valued criteria: `kEpigraph_eq_closedConvexHull_of_rayWitness`,
  `kEpigraph_eq_closedConvexHull_of_coneHull_range`,
  `scalarize_mem_gamma0Set_of_mem_intrinsicInterior`,
  `kEpigraph_eq_closedConvexHull_of_intrinsicInterior_rayWitness`.

## Source correspondence

- Section 4.3 (lines 1362–1575 of `arXiv:2107.00117v1`): Lemma 42, Corollary
  43, Corollary 44, Lemma 45,
  Proposition 46, Lemma 47, and Proposition 48.

## Formalization Notes

None in this module (in Lemma 47, line 1542 writes $H : D \to \mathrm{aff}\, K$ for $F - G$,
which takes values in $(\mathrm{aff}\, K)^\perp$; only $\{0\}$-convexity of $H$ in $E_2$ is used
in the proof).
-/

public section

open Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2107_00117

/-! ### Scalar relative-interior lemmas and corollaries -/

section ScalarSufficient

/-- Restriction of an extended-real function `f` to `S ⊆ E` by setting values outside `S` to `⊤`,
used for `f|_{ri(dom f)}` in Lemma 42 and Corollary 43. -/
noncomputable def restrictEReal {E : Type*} (S : Set E) (f : E → EReal) (x : E) : EReal := by
  classical exact if x ∈ S then f x else ⊤

lemma restrictEReal_def {E : Type*} (S : Set E) (f : E → EReal) :
    restrictEReal S f = fun x ↦
      have := Classical.propDecidable (x ∈ S)
      if x ∈ S then f x else ⊤ := by rfl

@[simp, grind =]
lemma restrictEReal_apply_of_mem {E : Type*} {S : Set E} (f : E → EReal) {x : E} (hx : x ∈ S) :
    restrictEReal S f x = f x := by
  classical simp [restrictEReal_def, hx]

@[simp, grind =]
lemma restrictEReal_apply_of_notMem {E : Type*} {S : Set E} (f : E → EReal) {x : E} (hx : x ∉ S) :
    restrictEReal S f x = ⊤ := by
  classical simp [restrictEReal_def, hx]

private lemma closedConvexHull_mono_set {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S T : Set G} (hST : S ⊆ T) : closedConvexHull ℝ S ⊆ closedConvexHull ℝ T := by
  rw [closedConvexHull_eq_closure_convexHull, closedConvexHull_eq_closure_convexHull]
  exact closure_mono (convexHull_mono hST)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Lemma 42(a): for `f ∈ gammaSet E`,
`closedConvexHull ℝ (graphEReal (clFun f))` equals
`closedConvexHull ℝ (graphEReal (restrictEReal (intrinsicInterior ℝ (effDom f)) f))`. -/
theorem closedConvexHull_graphEReal_clFun_eq {f : E → EReal} (hf : f ∈ gammaSet E) :
    closedConvexHull ℝ (graphEReal (clFun f)) =
      closedConvexHull ℝ (graphEReal (restrictEReal (intrinsicInterior ℝ (effDom f)) f)) := by
  set riF : E → EReal := restrictEReal (intrinsicInterior ℝ (effDom f)) f
  have hsub₁ : graphEReal riF ⊆ graphEReal (clFun f) := by
    rintro ⟨x, r⟩ hmem
    rw [mem_graphEReal_iff] at hmem ⊢
    dsimp only [riF] at hmem
    dsimp only
    by_cases hx : x ∈ intrinsicInterior ℝ (effDom f)
    · rw [restrictEReal_apply_of_mem f hx] at hmem
      exact (clFun_eq_on_intrinsicInterior_effDom hf hx).trans hmem
    · rw [restrictEReal_apply_of_notMem f hx] at hmem
      exact absurd hmem.symm (EReal.coe_ne_top r)
  have hsub₂ : graphEReal (clFun f) ⊆ closedConvexHull ℝ (graphEReal riF) := by
    rintro ⟨x, r⟩ hmem
    rw [mem_graphEReal_iff] at hmem
    dsimp only at hmem
    have hx_dom : x ∈ effDom (clFun f) := mem_effDom_iff.mpr (hmem ▸ EReal.coe_lt_top r)
    obtain ⟨seq, hseq_ri, hseq_lim, hf_lim⟩ :=
      exists_seq_intrinsicInterior_tendsto_clFun hf hx_dom
    have hcl_bot :=
      (isProperFun_iff.mp
        (mem_gammaSet_iff.mp (mem_gamma0Set_iff.mp (clFun_mem_gamma0Set hf)).1).1).2
    have hpt_lim : Tendsto (fun k ↦ (seq k, (f (seq k)).toReal)) atTop (𝓝 (x, r)) := by
      refine hseq_lim.prodMk_nhds ?_
      have hreal : Tendsto (fun k ↦ (f (seq k)).toReal) atTop (𝓝 (clFun f x).toReal) :=
        (EReal.tendsto_toReal (lt_top_iff_ne_top.mp (mem_effDom_iff.mp hx_dom))
          (hcl_bot x)).comp hf_lim
      rw [hmem, EReal.toReal_coe] at hreal
      exact hreal
    have hpt_mem : ∀ k, (seq k, (f (seq k)).toReal) ∈ closedConvexHull ℝ (graphEReal riF) := by
      intro k
      refine subset_closedConvexHull (𝕜 := ℝ) (mem_graphEReal_iff.mpr ?_)
      dsimp only [riF]
      rw [restrictEReal_apply_of_mem f (hseq_ri k)]
      have hdom_k : seq k ∈ effDom f := intrinsicInterior_subset (hseq_ri k)
      have hbot_f := (isProperFun_iff.mp (mem_gammaSet_iff.mp hf).1).2
      exact (EReal.coe_toReal (lt_top_iff_ne_top.mp (mem_effDom_iff.mp hdom_k))
        (hbot_f (seq k))).symm
    exact isClosed_closedConvexHull.mem_of_tendsto hpt_lim (Filter.Eventually.of_forall hpt_mem)
  exact Set.Subset.antisymm (closedConvexHull_min hsub₂ convex_closedConvexHull
    isClosed_closedConvexHull) (closedConvexHull_mono_set hsub₁)

/-- Lemma 42(b) (fixed `φ`): for `f ∈ gammaSet E`, `φ : E →ᵃ[ℝ] ℝ` is an
affine majorant of `clFun f` on `effDom (clFun f)` iff it is an affine majorant of `f` on
`intrinsicInterior ℝ (effDom f)`. -/
theorem isAffineMajorantOn_clFun_iff_intrinsicInterior {f : E → EReal} (hf : f ∈ gammaSet E)
    (φ : E →ᵃ[ℝ] ℝ) :
    IsAffineMajorantOn (effDom (clFun f)) (clFun f) φ ↔
      IsAffineMajorantOn (intrinsicInterior ℝ (effDom f)) f φ := by
  rw [isAffineMajorantOn_iff, isAffineMajorantOn_iff]
  constructor
  · intro hmaj x hx
    rw [← clFun_eq_on_intrinsicInterior_effDom hf hx]
    exact hmaj x (effDom_subset_effDom_clFun f (intrinsicInterior_subset hx))
  · intro hmaj x hx
    obtain ⟨seq, hseq_ri, hseq_lim, hf_lim⟩ := exists_seq_intrinsicInterior_tendsto_clFun hf hx
    have hφ_cont : Continuous φ := φ.continuous_of_finiteDimensional
    have hφ_lim : Tendsto (fun k ↦ ((φ (seq k) : ℝ) : EReal)) atTop (𝓝 ((φ x : ℝ) : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp ((hφ_cont.tendsto x).comp hseq_lim)
    exact le_of_tendsto_of_tendsto hf_lim hφ_lim
      (Filter.Eventually.of_forall fun k ↦ hmaj (seq k) (hseq_ri k))

/-- Lemma 42(b) (existence): for `f ∈ gammaSet E`, `clFun f` has an affine
majorant on `effDom (clFun f)` iff `f` has an affine majorant on
`intrinsicInterior ℝ (effDom f)`. -/
theorem hasAffineMajorantOn_clFun_iff_intrinsicInterior {f : E → EReal} (hf : f ∈ gammaSet E) :
    HasAffineMajorantOn (effDom (clFun f)) (clFun f) ↔
      HasAffineMajorantOn (intrinsicInterior ℝ (effDom f)) f := by
  simp only [hasAffineMajorantOn_iff]
  exact exists_congr fun φ ↦ isAffineMajorantOn_clFun_iff_intrinsicInterior hf φ

/-- Lemma 42(c) (fixed `φ`): for `f ∈ gamma0OnSet (effDom f)`,
`φ : E →ᵃ[ℝ] ℝ` is an affine majorant of `clFun f` on `effDom (clFun f)` iff it is an affine
majorant of `f` on `effDom f`. -/
theorem isAffineMajorantOn_clFun_iff_effDom {f : E → EReal} (hf : f ∈ gamma0OnSet (effDom f))
    (φ : E →ᵃ[ℝ] ℝ) :
    IsAffineMajorantOn (effDom (clFun f)) (clFun f) φ ↔ IsAffineMajorantOn (effDom f) f φ := by
  have hgam : f ∈ gammaSet E := (mem_gamma0OnSet_iff.mp hf).1
  have hcl_eq := (mem_gamma0OnSet_effDom_iff_eq_clFun hgam).mp hf
  constructor
  · intro hmaj
    rw [isAffineMajorantOn_iff] at hmaj ⊢
    intro x hx
    rw [hcl_eq x hx]
    exact hmaj x (effDom_subset_effDom_clFun f hx)
  · intro hmaj
    refine (isAffineMajorantOn_clFun_iff_intrinsicInterior hgam φ).mpr ?_
    rw [isAffineMajorantOn_iff] at hmaj ⊢
    intro x hx
    exact hmaj x (intrinsicInterior_subset hx)

/-- Lemma 42(c) (existence): for `f ∈ gamma0OnSet (effDom f)`, `clFun f` has
an affine majorant on `effDom (clFun f)` iff `f` has an affine majorant on `effDom f`. -/
theorem hasAffineMajorantOn_clFun_iff_effDom {f : E → EReal} (hf : f ∈ gamma0OnSet (effDom f)) :
    HasAffineMajorantOn (effDom (clFun f)) (clFun f) ↔ HasAffineMajorantOn (effDom f) f := by
  simp only [hasAffineMajorantOn_iff]
  exact exists_congr fun φ ↦ isAffineMajorantOn_clFun_iff_effDom hf φ

end ScalarSufficient

section ScalarTFAE

private noncomputable def toWithTop {E : Type*} (g : E → EReal) (x : E) : WithTop ℝ :=
  if g x = ⊥ ∨ g x = ⊤ then ⊤ else ((g x).toReal : WithTop ℝ)

private lemma toWithTop_mem_graphMap_iff {E : Type*} {g : E → EReal} (hg_bot : ∀ x, g x ≠ ⊥)
    (p : E × ℝ) :
    p ∈ graphMap (toWithTop g) ↔ p ∈ graphEReal g := by
  rw [mem_graphMap_iff, mem_graphEReal_iff]
  dsimp only [toWithTop]
  cases h : g p.1 with
  | bot => exact absurd h (hg_bot p.1)
  | top =>
    simp only [or_true, ↓reduceIte, WithTop.top_ne_coe, false_iff]
    exact Ne.symm (EReal.coe_ne_top p.2)
  | coe r =>
    simp only [EReal.coe_ne_bot, EReal.coe_ne_top, or_self, ↓reduceIte, EReal.toReal_coe,
      WithTop.coe_inj, EReal.coe_eq_coe_iff]

private lemma toWithTop_mem_kEpigraph_iff {E : Type*} {g : E → EReal} (hg_bot : ∀ x, g x ≠ ⊥)
    (p : E × ℝ) :
    p ∈ kEpigraph (Set.Ici (0 : ℝ)) (toWithTop g) ↔ p ∈ epigraph g := by
  rw [mem_kEpigraph_iff, mem_epigraph_iff]
  simp only [coneLE_iff, Set.mem_Ici, sub_nonneg]
  dsimp only [toWithTop]
  cases h : g p.1 with
  | bot => exact absurd h (hg_bot p.1)
  | top => simp
  | coe r =>
    simp only [EReal.coe_ne_bot, EReal.coe_ne_top, or_self, ↓reduceIte, EReal.toReal_coe,
      WithTop.coe_inj, EReal.coe_le_coe_iff, exists_eq_left']

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma kEpigraph_toWithTop_eq_closedConvexHull_iff {g : E → EReal} (hg : g ∈ gamma0Set E) :
    closedConvexHull ℝ (graphEReal g) = epigraph g ↔
      ({0} : Set E) ×ˢ Set.Ici (0 : ℝ) ⊆ horizonCone (closedConvexHull ℝ (graphEReal g)) := by
  obtain ⟨hg_gam, hcl⟩ := mem_gamma0Set_iff.mp hg
  obtain ⟨hprop, hconv⟩ := mem_gammaSet_iff.mp hg_gam
  obtain ⟨⟨x₀, hx₀⟩, hg_bot⟩ := isProperFun_iff.mp hprop
  have hgr : graphMap (toWithTop g) = graphEReal g := Set.ext (toWithTop_mem_graphMap_iff hg_bot)
  have hepi : kEpigraph (Set.Ici (0 : ℝ)) (toWithTop g) = epigraph g :=
    Set.ext (toWithTop_mem_kEpigraph_iff hg_bot)
  have hprop_map : IsProperMap (toWithTop g) := by
    refine isProperMap_iff.mpr ⟨x₀, mem_domMap_iff.mpr ?_⟩
    have hx₀_top : g x₀ ≠ ⊤ := lt_top_iff_ne_top.mp (mem_effDom_iff.mp hx₀)
    have hbot₀ : g x₀ ≠ ⊥ := hg_bot x₀
    dsimp only [toWithTop]
    simp [hbot₀, hx₀_top]
  have hK_cone : IsCone (Set.Ici (0 : ℝ)) := isCone_iff.mpr ⟨⟨0, le_rfl⟩, fun _ hx _ ht ↦
    mul_nonneg ht hx⟩
  have hFconv : IsKConvex (Set.Ici (0 : ℝ)) (toWithTop g) := by
    rw [isKConvex_iff, hepi]; exact isConvexFun_iff.mp hconv
  have hFcl : IsKClosed (Set.Ici (0 : ℝ)) (toWithTop g) := by
    rw [isKClosed_iff, hepi]; exact isClosedFun_iff.mp hcl
  have hrec := kEpigraph_eq_closedConvexHull_iff hK_cone isClosed_Ici (convex_Ici 0)
    hprop_map hFconv hFcl
  rw [hgr, hepi, eq_comm] at hrec
  exact hrec

/-- Corollary 43: for `f ∈ gammaSet E`, the following
are equivalent:
(i) `closedConvexHull ℝ (graphEReal (restrictEReal (intrinsicInterior ℝ (effDom f)) f)) =
  closure (epigraph f)`;
(ii) `¬ HasAffineMajorantOn (intrinsicInterior ℝ (effDom f)) f`;
(iii) `({0} : Set E) ×ˢ Set.Ici 0 ⊆ horizonCone (closedConvexHull ℝ
  (graphEReal (restrictEReal (intrinsicInterior ℝ (effDom f)) f)))`. -/
theorem tfae_closedConvexHull_graphEReal_intrinsicInterior {f : E → EReal} (hf : f ∈ gammaSet E) :
    List.TFAE
      [closedConvexHull ℝ (graphEReal (restrictEReal (intrinsicInterior ℝ (effDom f)) f)) =
        closure (epigraph f),
      ¬ HasAffineMajorantOn (intrinsicInterior ℝ (effDom f)) f,
      ({0} : Set E) ×ˢ Set.Ici (0 : ℝ) ⊆ horizonCone (closedConvexHull ℝ
        (graphEReal (restrictEReal (intrinsicInterior ℝ (effDom f)) f)))] := by
  have hcl_gam := clFun_mem_gamma0Set hf
  have hepi_eq : epigraph (clFun f) = closure (epigraph f) := epigraph_clFun_eq_closure_epigraph f
  have hgr_eq := closedConvexHull_graphEReal_clFun_eq hf
  tfae_have 1 ↔ 2 := by
    rw [← hgr_eq, ← hepi_eq, eq_comm, epigraph_eq_closedConvexHull_graphEReal_iff hcl_gam,
      hasAffineMajorantOn_clFun_iff_intrinsicInterior hf]
  tfae_have 1 ↔ 3 := by
    rw [← hgr_eq, ← hepi_eq]
    exact kEpigraph_toWithTop_eq_closedConvexHull_iff hcl_gam
  tfae_finish

/-- Corollary 44: for `f ∈ gamma0OnSet (effDom f)`, the
following are equivalent:
(i) `closedConvexHull ℝ (graphEReal f) = closure (epigraph f)`;
(ii) `¬ HasAffineMajorantOn (effDom f) f`;
(iii) `({0} : Set E) ×ˢ Set.Ici 0 ⊆ horizonCone (closedConvexHull ℝ (graphEReal f))`. -/
theorem tfae_closedConvexHull_graphEReal_of_mem_gamma0OnSet {f : E → EReal}
    (hf : f ∈ gamma0OnSet (effDom f)) :
    List.TFAE
      [closedConvexHull ℝ (graphEReal f) = closure (epigraph f),
      ¬ HasAffineMajorantOn (effDom f) f,
      ({0} : Set E) ×ˢ Set.Ici (0 : ℝ) ⊆ horizonCone (closedConvexHull ℝ (graphEReal f))] := by
  have hgam : f ∈ gammaSet E := (mem_gamma0OnSet_iff.mp hf).1
  have hcl_eq := (mem_gamma0OnSet_effDom_iff_eq_clFun hgam).mp hf
  have hgr_f_eq :
      closedConvexHull ℝ (graphEReal f) = closedConvexHull ℝ (graphEReal (clFun f)) := by
    refine Set.Subset.antisymm (closedConvexHull_mono_set ?_) ?_
    · rintro ⟨x, r⟩ hx
      rw [mem_graphEReal_iff] at hx ⊢
      dsimp only at hx ⊢
      have hxD : x ∈ effDom f := mem_effDom_iff.mpr (hx ▸ EReal.coe_lt_top r)
      exact (hcl_eq x hxD).symm.trans hx
    · rw [closedConvexHull_graphEReal_clFun_eq hgam]
      refine closedConvexHull_mono_set ?_
      rintro ⟨x, r⟩ hx
      rw [mem_graphEReal_iff] at hx ⊢
      dsimp only at hx ⊢
      by_cases hxri : x ∈ intrinsicInterior ℝ (effDom f)
      · rwa [restrictEReal_apply_of_mem f hxri] at hx
      · rw [restrictEReal_apply_of_notMem f hxri] at hx
        exact absurd hx.symm (EReal.coe_ne_top r)
  have htfae := tfae_closedConvexHull_graphEReal_intrinsicInterior hgam
  have h12 : (closedConvexHull ℝ (graphEReal f) = closure (epigraph f)) ↔
      ¬ HasAffineMajorantOn (effDom f) f := by
    have h := htfae.out 1 2
    rw [← closedConvexHull_graphEReal_clFun_eq hgam, ← hgr_f_eq] at h
    have hmaj : HasAffineMajorantOn (intrinsicInterior ℝ (effDom f)) f ↔
        HasAffineMajorantOn (effDom f) f := by
      rw [← hasAffineMajorantOn_clFun_iff_intrinsicInterior hgam,
        hasAffineMajorantOn_clFun_iff_effDom hf]
    rwa [hmaj] at h
  have h13 : (closedConvexHull ℝ (graphEReal f) = closure (epigraph f)) ↔
      ({0} : Set E) ×ˢ Set.Ici (0 : ℝ) ⊆ horizonCone (closedConvexHull ℝ (graphEReal f)) := by
    have h := htfae.out 1 3
    rwa [← closedConvexHull_graphEReal_clFun_eq hgam, ← hgr_f_eq] at h
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_finish

end ScalarTFAE

/-! ### Vector-valued sufficient conditions -/

section VectorSufficientHelpers

/-- Helper: adding a convex indicator `charIndicator C` to `scalarize u F` shifts `effDom` to `C`
when `C ⊆ domMap F`. -/
private lemma effDom_scalarize_add_charIndicator {E₁ E₂ : Type*}
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {u : E₂} {F : E₁ → WithTop E₂} {C : Set E₁} (hC : C ⊆ domMap F) :
    effDom (scalarize u F + VariationalAnalysis.charIndicator C) = C := by
  ext x
  simp only [mem_effDom_iff, Pi.add_apply]
  by_cases hx : x ∈ C
  · have hxF : x ∈ domMap F := hC hx
    obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.mp (mem_domMap_iff.mp hxF)
    rw [VariationalAnalysis.charIndicator_of_mem hx, add_zero, scalarize_of_eq_coe hy.symm]
    exact ⟨fun _ ↦ hx, fun _ ↦ EReal.coe_lt_top _⟩
  · rw [VariationalAnalysis.charIndicator_of_notMem hx, EReal.add_top_of_ne_bot
      (scalarize_ne_bot u F x)]
    simp [hx]

/-- Helper: for a convex set `C ⊆ domMap F` and `u : E₂` with `F x ∈ ℝ₊ u` for `x ∈ C` and
`‖u‖ = 1`, if `(scalarize u F + charIndicator C) ∈ gamma0OnSet C` has no affine majorant on `C`,
then `(0, u) ∈ horizonCone (closedConvexHull ℝ (graphMap F))`. -/
private lemma ray_mem_horizonCone_graphMap {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {F : E₁ → WithTop E₂} {u : E₂} (hu_norm : ‖u‖ = 1)
    {C : Set E₁} (hC_sub : C ⊆ domMap F)
    (hC_ray : ∀ x ∈ C, ∃ t : ℝ, 0 ≤ t ∧ F x = ((t • u : E₂) : WithTop E₂))
    (hfu_mem : (scalarize u F + VariationalAnalysis.charIndicator C) ∈ gamma0OnSet C)
    (hfu_nomaj : ¬ HasAffineMajorantOn C (scalarize u F + VariationalAnalysis.charIndicator C)) :
    ((0 : E₁), u) ∈ horizonCone (closedConvexHull ℝ (graphMap F)) := by
  set f_u : E₁ → EReal := scalarize u F + VariationalAnalysis.charIndicator C
  have hdom_fu : effDom f_u = C := effDom_scalarize_add_charIndicator hC_sub
  have hfu_mem' : f_u ∈ gamma0OnSet (effDom f_u) := hdom_fu ▸ hfu_mem
  have hfu_nomaj' : ¬ HasAffineMajorantOn (effDom f_u) f_u := hdom_fu ▸ hfu_nomaj
  have htfae := (tfae_closedConvexHull_graphEReal_of_mem_gamma0OnSet hfu_mem').out 2 3
  have hhzn_fu := htfae.mp hfu_nomaj'
  have hfu_gam : IsProperFun f_u := (mem_gammaSet_iff.mp (mem_gamma0OnSet_iff.mp hfu_mem').1).1
  obtain ⟨⟨x₀, hx₀⟩, hfu_bot⟩ := isProperFun_iff.mp hfu_gam
  have hfu_x₀_top : f_u x₀ ≠ ⊤ := lt_top_iff_ne_top.mp (mem_effDom_iff.mp hx₀)
  set r₀ : ℝ := (f_u x₀).toReal
  have hx₀_gr : (x₀, r₀) ∈ closedConvexHull ℝ (graphEReal f_u) :=
    subset_closedConvexHull (𝕜 := ℝ) (mem_graphEReal_iff.mpr
      (EReal.coe_toReal hfu_x₀_top (hfu_bot x₀)).symm)
  have hcl_fu_pt : ∀ t : ℝ, 0 ≤ t → (x₀, r₀ + t) ∈ closedConvexHull ℝ (graphEReal f_u) := by
    intro t ht
    have h0t : ((0 : E₁), t) ∈ horizonCone (closedConvexHull ℝ (graphEReal f_u)) :=
      hhzn_fu ⟨Set.mem_singleton 0, Set.mem_Ici.mpr ht⟩
    have hsum := add_horizonCone_subset_closure convex_closedConvexHull
      ⟨(x₀, r₀), hx₀_gr, (0, t), h0t, rfl⟩
    rw [isClosed_closedConvexHull.closure_eq] at hsum
    simpa using hsum
  have hmap_pt : ∀ t : ℝ, 0 ≤ t → (x₀, (r₀ + t) • u) ∈ closedConvexHull ℝ (graphMap F) := by
    intro t ht
    let Φ : (E₁ × ℝ) →L[ℝ] (E₁ × E₂) :=
      (ContinuousLinearMap.fst ℝ E₁ ℝ).prod
        ((ContinuousLinearMap.snd ℝ E₁ ℝ).smulRight u)
    have hΦ_apply : ∀ p : E₁ × ℝ, Φ p = (p.1, p.2 • u) := fun p ↦ by simp [Φ]
    have hgr_sub : graphEReal f_u ⊆ Φ ⁻¹' graphMap F := by
      rintro ⟨x, r⟩ hxr
      rw [Set.mem_preimage, hΦ_apply, mem_graphMap_iff]
      rw [mem_graphEReal_iff] at hxr
      dsimp only at hxr ⊢
      have hx_dom : x ∈ effDom f_u := mem_effDom_iff.mpr (hxr ▸ EReal.coe_lt_top r)
      have hxC : x ∈ C := hdom_fu ▸ hx_dom
      obtain ⟨γ, _, hFx⟩ := hC_ray x hxC
      have hfu_eq : f_u x = ((inner ℝ u (γ • u) : ℝ) : EReal) := by
        simp [f_u, VariationalAnalysis.charIndicator_of_mem hxC, scalarize_of_eq_coe hFx]
      have hγr : γ = r := by
        have h1 : ((inner ℝ u (γ • u) : ℝ) : EReal) = (r : EReal) := hfu_eq.symm.trans hxr
        rw [EReal.coe_eq_coe_iff, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm,
          one_pow, mul_one] at h1
        exact h1
      rw [hFx, hγr]
    have hpre_conv : Convex ℝ (Φ ⁻¹' closedConvexHull ℝ (graphMap F)) :=
      convex_closedConvexHull.linear_preimage Φ.toLinearMap
    have hpre_cl : IsClosed (Φ ⁻¹' closedConvexHull ℝ (graphMap F)) :=
      isClosed_closedConvexHull.preimage Φ.continuous
    have hsub_clco : closedConvexHull ℝ (graphEReal f_u) ⊆
        Φ ⁻¹' closedConvexHull ℝ (graphMap F) :=
      closedConvexHull_min
        (hgr_sub.trans (Set.preimage_mono (subset_closedConvexHull (𝕜 := ℝ))))
        hpre_conv hpre_cl
    simpa [hΦ_apply] using hsub_clco (hcl_fu_pt t ht)
  refine mem_horizonCone_iff_seq.mpr ⟨fun k ↦ 1 / ((k : ℝ) + 1),
    fun k ↦ (x₀, (r₀ + ((k : ℝ) + 1)) • u), fun _ ↦ by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat, fun k ↦ hmap_pt ((k : ℝ) + 1) (by positivity), ?_⟩
  have hsimp : (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • (x₀, (r₀ + ((k : ℝ) + 1)) • u)) =
      fun k : ℕ ↦ ((1 / ((k : ℝ) + 1)) • x₀, (r₀ * (1 / ((k : ℝ) + 1)) + 1) • u) := by
    ext k
    · rfl
    · simp only [Prod.smul_mk, smul_smul]
      congr 1
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp
  rw [hsimp]
  have ht0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • x₀) atTop (𝓝 (0 : E₁)) := by
    simpa using ht0.smul_const x₀
  have h2 : Tendsto (fun k : ℕ ↦ (r₀ * (1 / ((k : ℝ) + 1)) + 1) • u) atTop (𝓝 u) := by
    have hcoeff : Tendsto (fun k : ℕ ↦ r₀ * (1 / ((k : ℝ) + 1)) + 1) atTop (𝓝 (1 : ℝ)) := by
      simpa using ((tendsto_const_nhds (x := r₀)).mul ht0).add tendsto_const_nhds
    simpa using hcoeff.smul_const u
  exact h1.prodMk_nhds h2

private lemma isConvexFun_scalarize_add_charIndicator_of_mem_dualCone {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {K : Set E₂} (hK : IsCone K) (hcl : IsClosed K) (hconv : Convex ℝ K) {F : E₁ → WithTop E₂}
    (hFconv : IsKConvex K F) {u : E₂} (hu_dual : u ∈ dualCone K) {C : Set E₁}
    (hC_conv : Convex ℝ C) (hC_sub : C ⊆ domMap F) :
    IsConvexFun (scalarize u F + VariationalAnalysis.charIndicator C) := by
  have hu_conv : IsConvexFun (scalarize u F) :=
    (isKConvex_iff_forall_dualCone hK hcl hconv).mp hFconv u hu_dual
  have hsum_bot : ∀ x, (scalarize u F + VariationalAnalysis.charIndicator C) x ≠ ⊥ := fun x ↦ by
    by_cases hx : x ∈ C
    · simp [VariationalAnalysis.charIndicator_of_mem hx, scalarize_ne_bot u F x]
    · simp [VariationalAnalysis.charIndicator_of_notMem hx,
        EReal.add_top_of_ne_bot (scalarize_ne_bot u F x)]
  rw [isConvexFun_iff_secant hsum_bot, effDom_scalarize_add_charIndicator hC_sub]
  refine ⟨hC_conv, fun x hx y hy α hα ↦ ?_⟩
  have hsec := ((isConvexFun_iff_secant (scalarize_ne_bot u F)).mp hu_conv).2
  rw [effDom_scalarize] at hsec
  have hz : α • x + (1 - α) • y ∈ C :=
    hC_conv hx hy hα.1.le (sub_nonneg.mpr hα.2.le) (add_sub_cancel α 1)
  have h1 := hsec x (hC_sub hx) y (hC_sub hy) α hα
  simpa [VariationalAnalysis.charIndicator_of_mem hx, VariationalAnalysis.charIndicator_of_mem hy,
    VariationalAnalysis.charIndicator_of_mem hz] using h1

end VectorSufficientHelpers

section VectorSufficient

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

/-- Lemma 45: if `K ⊆ E₂` is a closed convex cone, `F` is proper,
`K`-closed, and `K`-convex, and there exists a set `L ⊆ E₂` with `closure (coneHull L) = K` such
that every `u ∈ L` admits a convex set `C ⊆ domMap F` mapping into `ℝ₊ u` on which
`scalarize u F + charIndicator C` belongs to `gamma0OnSet C` and has no affine majorant on `C`,
then `kEpigraph K F = closedConvexHull ℝ (graphMap F)` and `K = hatKFCone F`.
(Note: `L ⊆ K ∩ rangeMap F`, `L.Nonempty`, `K ≠ {0}`, and `K ⊆ dualCone K` from the prose
statement are omitted because they are unused by this proof; `K ⊆ dualCone K` follows
automatically under `rangeMap F ⊆ dualCone K` by Corollary 37.) -/
theorem kEpigraph_eq_closedConvexHull_of_rayWitness {K : Set E₂} (hK : IsCone K) (hcl : IsClosed K)
    (hconv : Convex ℝ K) {F : E₁ → WithTop E₂} (hprop : IsProperMap F) (hFcl : IsKClosed K F)
    (hFconv : IsKConvex K F) {L : Set E₂} (hL_gen : closure (coneHull L) = K)
    (hC : ∀ u ∈ L, ∃ C : Set E₁, C ⊆ domMap F ∧
      (∀ x ∈ C, ∃ t : ℝ, 0 ≤ t ∧ F x = ((t • u : E₂) : WithTop E₂)) ∧
      (scalarize u F + VariationalAnalysis.charIndicator C) ∈ gamma0OnSet C ∧
      ¬ HasAffineMajorantOn C (scalarize u F + VariationalAnalysis.charIndicator C)) :
    kEpigraph K F = closedConvexHull ℝ (graphMap F) ∧ K = hatKFCone F := by
  have hsub_L : L ⊆ kUpperFCone F := by
    intro u huL
    by_cases hu0 : u = 0
    · subst hu0
      exact (isCone_kUpperFCone hprop).zero_mem
    · rw [mem_kUpperFCone_iff]
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      set u' : E₂ := ‖u‖⁻¹ • u
      have hu'_norm : ‖u'‖ = 1 := norm_smul_inv_norm hu0
      obtain ⟨C, hC_sub, hC_ray, hfu_mem, hfu_nomaj⟩ := hC u huL
      have hC_ray' : ∀ x ∈ C, ∃ t : ℝ, 0 ≤ t ∧ F x = ((t • u' : E₂) : WithTop E₂) := by
        intro x hx
        obtain ⟨t, ht, hFx⟩ := hC_ray x hx
        refine ⟨t * ‖u‖, mul_nonneg ht (norm_nonneg u), ?_⟩
        rw [hFx, WithTop.coe_inj, smul_smul, mul_assoc, mul_inv_cancel₀ hu_pos.ne', mul_one]
      have hfu'_eq : scalarize u' F + VariationalAnalysis.charIndicator C =
          ((‖u‖⁻¹ : ℝ) : EReal) • (scalarize u F + VariationalAnalysis.charIndicator C) := by
        ext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hx : x ∈ C
        · rw [VariationalAnalysis.charIndicator_of_mem hx, add_zero, add_zero]
          exact scalarize_smul_pos (inv_pos.mpr hu_pos) u F x
        · have hxF : scalarize u F x ≠ ⊥ := scalarize_ne_bot u F x
          have hxF' : scalarize u' F x ≠ ⊥ := scalarize_ne_bot u' F x
          rw [VariationalAnalysis.charIndicator_of_notMem hx, EReal.add_top_of_ne_bot hxF',
            EReal.add_top_of_ne_bot hxF, EReal.coe_mul_top_of_pos (inv_pos.mpr hu_pos)]
      have hfu_prop := (mem_gammaSet_iff.mp (mem_gamma0OnSet_iff.mp hfu_mem).1).1
      have hfu_bot := (isProperFun_iff.mp hfu_prop).2
      have hfu'_mem : (scalarize u' F + VariationalAnalysis.charIndicator C) ∈ gamma0OnSet C := by
        rw [hfu'_eq]
        refine mem_gamma0OnSet_iff.mpr ⟨mem_gammaSet_iff.mpr ⟨isProperFun_iff.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · obtain ⟨x₀, hx₀⟩ := (isProperFun_iff.mp hfu_prop).1
          refine ⟨x₀, mem_effDom_iff.mpr ?_⟩
          have hx_dom : (scalarize u F + VariationalAnalysis.charIndicator C) x₀ < ⊤ :=
            mem_effDom_iff.mp hx₀
          have hbot0 := hfu_bot x₀
          cases hval : (scalarize u F + VariationalAnalysis.charIndicator C) x₀ with
          | top => exact absurd hval hx_dom.ne
          | bot => exact absurd hval hbot0
          | coe s =>
            change ((‖u‖⁻¹ : ℝ) : EReal) *
              (scalarize u F + VariationalAnalysis.charIndicator C) x₀ < ⊤
            rw [hval, ← EReal.coe_mul]
            exact EReal.coe_lt_top _
        · intro x
          rcases eq_or_ne ((scalarize u F + VariationalAnalysis.charIndicator C) x) ⊤ with
              htop | hntop
          · change ((‖u‖⁻¹ : ℝ) : EReal) *
              (scalarize u F + VariationalAnalysis.charIndicator C) x ≠ ⊥
            rw [htop, EReal.coe_mul_top_of_pos (inv_pos.mpr hu_pos)]
            exact top_ne_bot
          · have hbot := hfu_bot x
            obtain ⟨s, hs⟩ : ∃ s : ℝ,
                (scalarize u F + VariationalAnalysis.charIndicator C) x = (s : EReal) := by
              cases hval : (scalarize u F + VariationalAnalysis.charIndicator C) x with
              | top => exact absurd hval hntop
              | bot => exact absurd hval hbot
              | coe s => exact ⟨s, rfl⟩
            change ((‖u‖⁻¹ : ℝ) : EReal) *
              (scalarize u F + VariationalAnalysis.charIndicator C) x ≠ ⊥
            rw [hs, ← EReal.coe_mul]
            exact EReal.coe_ne_bot _
        · rw [isConvexFun_iff]
          let L_map : (E₁ × ℝ) →ₗ[ℝ] (E₁ × ℝ) :=
            (LinearMap.fst ℝ E₁ ℝ).prod (‖u‖ • LinearMap.snd ℝ E₁ ℝ)
          have hpre : epigraph (((‖u‖⁻¹ : ℝ) : EReal) •
              (scalarize u F + VariationalAnalysis.charIndicator C)) =
              L_map ⁻¹' epigraph (scalarize u F + VariationalAnalysis.charIndicator C) := by
            ext ⟨x, r⟩
            simp only [mem_epigraph_iff, Set.mem_preimage, Pi.smul_apply, smul_eq_mul, L_map,
              LinearMap.prod_apply]
            change ((‖u‖⁻¹ : ℝ) : EReal) *
                (scalarize u F + VariationalAnalysis.charIndicator C) x ≤ (r : EReal) ↔
              (scalarize u F + VariationalAnalysis.charIndicator C) x ≤ ((‖u‖ * r : ℝ) : EReal)
            cases hval : (scalarize u F + VariationalAnalysis.charIndicator C) x with
            | top =>
              rw [EReal.coe_mul_top_of_pos (inv_pos.mpr hu_pos), top_le_iff, top_le_iff]
              exact iff_of_false (EReal.coe_ne_top _) (EReal.coe_ne_top _)
            | bot => exact absurd hval (hfu_bot x)
            | coe s =>
              rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff,
                inv_mul_le_iff₀ hu_pos]
          rw [hpre]
          exact (isConvexFun_iff.mp
            (mem_gammaSet_iff.mp (mem_gamma0OnSet_iff.mp hfu_mem).1).2).linear_preimage L_map
        · rw [isRelClosedFun_iff_exists_closed]
          obtain ⟨S, hS_cl, hS_eq⟩ :=
            isRelClosedFun_iff_exists_closed.mp (mem_gamma0OnSet_iff.mp hfu_mem).2
          let g : E₁ × ℝ → E₁ × ℝ := fun p ↦ (p.1, ‖u‖ * p.2)
          have hg_cont : Continuous g := continuous_fst.prodMk (continuous_const.mul continuous_snd)
          have hpre : epigraph (((‖u‖⁻¹ : ℝ) : EReal) •
              (scalarize u F + VariationalAnalysis.charIndicator C)) =
              g ⁻¹' epigraph (scalarize u F + VariationalAnalysis.charIndicator C) := by
            ext ⟨x, r⟩
            simp only [mem_epigraph_iff, Set.mem_preimage, Pi.smul_apply, smul_eq_mul, g]
            cases hval : (scalarize u F + VariationalAnalysis.charIndicator C) x with
            | top =>
              rw [EReal.coe_mul_top_of_pos (inv_pos.mpr hu_pos), top_le_iff, top_le_iff]
              exact iff_of_false (EReal.coe_ne_top _) (EReal.coe_ne_top _)
            | bot => exact absurd hval (hfu_bot x)
            | coe s =>
              rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff,
                inv_mul_le_iff₀ hu_pos]
          refine ⟨g ⁻¹' S, hS_cl.preimage hg_cont, ?_⟩
          ext ⟨x, r⟩
          have hmem_D :
              (x, r) ∈ C ×ˢ (Set.univ : Set ℝ) ↔ g (x, r) ∈ C ×ˢ (Set.univ : Set ℝ) := by
            simp [g]
          have hsub := Set.ext_iff.mp hS_eq (g (x, r))
          simp only [Set.mem_inter_iff, Set.mem_preimage, hpre] at hsub ⊢
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨(hsub.mp ⟨h1, hmem_D.mp h2⟩).1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨(hsub.mpr ⟨h1, hmem_D.mp h2⟩).1, h2⟩
      have hfu'_nomaj :
          ¬ HasAffineMajorantOn C (scalarize u' F + VariationalAnalysis.charIndicator C) := by
        intro hmaj
        rw [hfu'_eq] at hmaj
        obtain ⟨φ, hφ⟩ := hasAffineMajorantOn_iff.mp hmaj
        refine hfu_nomaj (hasAffineMajorantOn_iff.mpr ⟨‖u‖ • φ, ?_⟩)
        rw [isAffineMajorantOn_iff]
        intro x hx
        have h1 := isAffineMajorantOn_iff.mp hφ x hx
        simp only [Pi.smul_apply, smul_eq_mul, FunLike.coe_smul] at h1 ⊢
        change ((‖u‖⁻¹ : ℝ) : EReal) *
          (scalarize u F + VariationalAnalysis.charIndicator C) x ≤ ((φ x : ℝ) : EReal) at h1
        cases hval : (scalarize u F + VariationalAnalysis.charIndicator C) x with
        | top =>
          have hxF : x ∈ domMap F := hC_sub hx
          obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.mp (mem_domMap_iff.mp hxF)
          change scalarize u F x + VariationalAnalysis.charIndicator C x = ⊤ at hval
          simp [VariationalAnalysis.charIndicator_of_mem hx, scalarize_of_eq_coe hy.symm] at hval
        | bot => exact absurd hval (hfu_bot x)
        | coe s =>
          rw [hval, ← EReal.coe_mul, EReal.coe_le_coe_iff, inv_mul_le_iff₀ hu_pos] at h1
          change (s : EReal) ≤ ((‖u‖ * φ x : ℝ) : EReal)
          exact EReal.coe_le_coe_iff.mpr h1
      have hu'_hzn := ray_mem_horizonCone_graphMap hu'_norm hC_sub hC_ray' hfu'_mem hfu'_nomaj
      have hu'_KF : u' ∈ kUpperFCone F := mem_kUpperFCone_iff.mpr hu'_hzn
      have hu_eq : u = ‖u‖ • u' := (smul_inv_smul₀ hu_pos.ne' u).symm
      rw [hu_eq]
      exact mem_kUpperFCone_iff.mp ((isCone_kUpperFCone hprop).smul_mem hu'_KF hu_pos.le)
  have hK_sub_KF : K ⊆ kUpperFCone F := by
    rw [← hL_gen]
    refine closure_minimal ?_ (isClosed_kUpperFCone F)
    exact (coneHull_le_iff (isCone_kUpperFCone hprop) (convex_kUpperFCone F)).mpr hsub_L
  have hK_hzn : ({0} : Set E₁) ×ˢ K ⊆ horizonCone (closedConvexHull ℝ (graphMap F)) := by
    rintro ⟨x, u⟩ ⟨hx, hu⟩
    subst hx
    exact mem_kUpperFCone_iff.mp (hK_sub_KF hu)
  have hEq := (kEpigraph_eq_closedConvexHull_iff hK hcl hconv hprop hFconv hFcl).mpr hK_hzn
  have hhat := (kEpigraph_eq_closedConvexHull_iff_eq_kUpperFCone_and_hatKFCone hK hprop).mp hEq
  exact ⟨hEq, hhat.2.1.trans hhat.2.2⟩

/-- Proposition 46: finite-generator polyhedral special case of
`kEpigraph_eq_closedConvexHull_of_rayWitness` with `K = coneHull (Set.range b)` and
`K ⊆ dualCone K`.
(Note: `0 < N` and `Set.range b ⊆ rangeMap F` from the prose statement are omitted because they are
unused when deriving the result from `kEpigraph_eq_closedConvexHull_of_rayWitness`.) -/
theorem kEpigraph_eq_closedConvexHull_of_coneHull_range {N : ℕ} {b : Fin N → E₂}
    {K : Set E₂} (hK_gen : K = coneHull (Set.range b)) (hK_dual : K ⊆ dualCone K)
    {F : E₁ → WithTop E₂} (hprop : IsProperMap F) (hFconv : IsKConvex K F) (hFcl : IsKClosed K F)
    (hC : ∀ i : Fin N, ∃ C : Set E₁, C.Nonempty ∧ Convex ℝ C ∧ C ⊆ domMap F ∧
      (∀ x ∈ C, ∃ t : ℝ, 0 ≤ t ∧ F x = ((t • b i : E₂) : WithTop E₂)) ∧
      IsRelClosedFun C (scalarize (b i) F + VariationalAnalysis.charIndicator C) ∧
      ¬ HasAffineMajorantOn C (scalarize (b i) F + VariationalAnalysis.charIndicator C)) :
    kEpigraph K F = closedConvexHull ℝ (graphMap F) ∧ K = hatKFCone F := by
  have hK_cone : IsCone K := hK_gen ▸ isCone_coneHull (Set.range b)
  have hK_conv : Convex ℝ K := hK_gen ▸ convex_coneHull (Set.range b)
  have hK_cl : IsClosed K := hK_gen ▸ isClosed_coneHull_of_finite (Set.finite_range b)
  have hL_gen : closure (coneHull (Set.range b)) = K := by
    rw [← hK_gen, hK_cl.closure_eq]
  refine kEpigraph_eq_closedConvexHull_of_rayWitness hK_cone hK_cl hK_conv hprop hFcl hFconv
    hL_gen ?_
  rintro u ⟨i, rfl⟩
  obtain ⟨C, ⟨x₀, hx₀⟩, hC_conv, hC_sub, hC_ray, hC_rel, hC_nomaj⟩ := hC i
  have hbi_dual : b i ∈ dualCone K := hK_dual (hK_gen ▸ subset_coneHull (Set.range b) ⟨i, rfl⟩)
  refine ⟨C, hC_sub, hC_ray, mem_gamma0OnSet_iff.mpr ⟨mem_gammaSet_iff.mpr ⟨isProperFun_iff.mpr
    ⟨?_, ?_⟩, ?_⟩, hC_rel⟩, hC_nomaj⟩
  · refine ⟨x₀, mem_effDom_iff.mpr ?_⟩
    obtain ⟨y₀, hy₀⟩ := WithTop.ne_top_iff_exists.mp (mem_domMap_iff.mp (hC_sub hx₀))
    simp [VariationalAnalysis.charIndicator_of_mem hx₀, scalarize_of_eq_coe hy₀.symm,
      EReal.coe_lt_top]
  · intro x
    by_cases hx : x ∈ C
    · simp [VariationalAnalysis.charIndicator_of_mem hx, scalarize_ne_bot (b i) F x]
    · simp [VariationalAnalysis.charIndicator_of_notMem hx,
        EReal.add_top_of_ne_bot (scalarize_ne_bot (b i) F x)]
  · exact isConvexFun_scalarize_add_charIndicator_of_mem_dualCone hK_cone hK_cl hK_conv
      hFconv hbi_dual hC_conv hC_sub

/-- Lemma 47: if `K ⊆ E₂` is a closed
convex cone with `K ⊆ dualCone K`, and `F : E₁ → WithTop E₂` is proper, `K`-convex, and
`K`-closed, then `scalarize u F ∈ gamma0Set E₁` for every `u ∈ intrinsicInterior ℝ K`. -/
theorem scalarize_mem_gamma0Set_of_mem_intrinsicInterior {K : Set E₂} (hK : IsCone K)
    (hcl : IsClosed K) (hconv : Convex ℝ K) (hK_dual : K ⊆ dualCone K)
    {F : E₁ → WithTop E₂} (hprop : IsProperMap F) (hFconv : IsKConvex K F) (hFcl : IsKClosed K F)
    {u : E₂} (hu : u ∈ intrinsicInterior ℝ K) :
    scalarize u F ∈ gamma0Set E₁ := by
  let V : Submodule ℝ E₂ := Submodule.span ℝ K
  have : FiniteDimensional ℝ V := Submodule.finiteDimensional_of_le (le_top : V ≤ ⊤)
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  have h0K : (0 : E₂) ∈ K := hK.zero_mem
  have haff_eq : affineSpan ℝ K = V.toAffineSubspace := by
    rw [AffineSubspace.eq_iff_direction_eq_of_mem (subset_affineSpan ℝ K h0K) V.zero_mem]
    rw [Submodule.toAffineSubspace_direction, direction_affineSpan,
      vectorSpan_eq_span_vsub_set_left ℝ h0K]
    have himg : ((fun x : E₂ ↦ (0 : E₂) -ᵥ x) '' K) = -K := by ext y; simp [Set.mem_neg]
    rw [himg, Submodule.span_neg]
  let KV : Set V := Subtype.val ⁻¹' K
  have hKV_img : (Subtype.val : V → E₂) '' KV = K := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, KV, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨Submodule.subset_span hy, hy⟩⟩
  have hKV_cone : IsCone KV := isCone_iff.mpr
    ⟨⟨0, h0K⟩, fun y hy t ht ↦ hK.smul_mem hy ht⟩
  have hKV_cl : IsClosed KV := hcl.preimage continuous_subtype_val
  have hKV_conv : Convex ℝ KV := hconv.linear_preimage V.subtype
  let G : E₁ → WithTop V := fun x ↦
    match F x with
    | (y : E₂) => (V.orthogonalProjectionOnto y : WithTop V)
    | ⊤ => ⊤
  have hG_coe : ∀ {x : E₁} {y : E₂}, F x = (y : WithTop E₂) →
      G x = (V.orthogonalProjectionOnto y : WithTop V) := fun h ↦ by simp [G, h]
  have hG_top : ∀ {x : E₁}, F x = ⊤ → G x = ⊤ := fun h ↦ by simp [G, h]
  have hdomG : domMap G = domMap F := by
    ext x
    rw [mem_domMap_iff, mem_domMap_iff]
    cases hFx : F x <;> simp [G, hFx]
  have hG_prop : IsProperMap G := by
    rwa [isProperMap_iff, hdomG, ← isProperMap_iff]
  have hG_conv : IsKConvex KV G := by
    rw [isKConvex_iff_secant hKV_cone hG_prop]
    obtain ⟨_, hdomF, hsecF⟩ := (isKConvex_iff_secant hK hprop).mp hFconv
    refine ⟨hKV_conv, hdomG ▸ hdomF, fun x y yVx yVy hyVx hyVy α hα ↦ ?_⟩
    cases hFx : F x with
    | top => simp [hG_top hFx] at hyVx
    | coe yx => cases hFy : F y with
      | top => simp [hG_top hFy] at hyVy
      | coe yy =>
        obtain ⟨yz, hyz, hleF⟩ := hsecF x y yx yy hFx hFy α hα
        rw [hG_coe hFx, WithTop.coe_inj] at hyVx
        rw [hG_coe hFy, WithTop.coe_inj] at hyVy
        refine ⟨V.orthogonalProjectionOnto yz, hG_coe hyz, coneLE_iff.mpr ?_⟩
        change (((α • yVx + (1 - α) • yVy) - V.orthogonalProjectionOnto yz : V) : E₂) ∈
          K
        rw [← hyVx, ← hyVy, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul,
          Submodule.coe_smul, Submodule.coe_orthogonalProjectionOnto_apply,
          Submodule.coe_orthogonalProjectionOnto_apply,
          Submodule.coe_orthogonalProjectionOnto_apply]
        have hdiff_in : (α • yx + (1 - α) • yy) - yz ∈ K := coneLE_iff.mp hleF
        have hdiff_V : (α • yx + (1 - α) • yy) - yz ∈ V := Submodule.subset_span hdiff_in
        have hproj_id := (Submodule.starProjection_eq_self_iff (K := V)).mpr hdiff_V
        have hlin : (α • V.starProjection yx + (1 - α) • V.starProjection yy) -
            V.starProjection yz = V.starProjection ((α • yx + (1 - α) • yy) - yz) := by
          rw [map_sub, map_add, map_smul, map_smul]
        rwa [hlin, hproj_id]
  have hD_conv : Convex ℝ (domMap F) := ((isKConvex_iff_secant hK hprop).mp hFconv).2.1
  have hD_ne : (domMap F).Nonempty := isProperMap_iff.mp hprop
  let H_on : domMap F → E₂ := fun x ↦
    let y : E₂ := (F x.1).untop (mem_domMap_iff.mp x.2)
    y - V.starProjection y
  have hH_on_eq : ∀ (x : domMap F) (y : E₂), F x.1 = (y : WithTop E₂) →
      H_on x = y - V.starProjection y := fun x y hy ↦ by
    dsimp only [H_on]
    congr 1
    · rw [← WithTop.coe_inj (α := E₂)]
      rw [WithTop.coe_untop, hy]
    · congr 1
      rw [← WithTop.coe_inj (α := E₂)]
      rw [WithTop.coe_untop, hy]
  have hH_zero : IsKConvex ({0} : Set E₂) (extendFromDom (domMap F) H_on) := by
    rw [isKConvex_extendFromDom_iff hD_conv hD_ne isCone_singleton_zero]
    refine ⟨convex_singleton 0, fun x y α hα ↦ ?_⟩
    rw [coneLE_iff, Set.mem_singleton_iff, sub_eq_zero]
    obtain ⟨yx, hyx⟩ := WithTop.ne_top_iff_exists.mp (mem_domMap_iff.mp x.2)
    obtain ⟨yy, hyy⟩ := WithTop.ne_top_iff_exists.mp (mem_domMap_iff.mp y.2)
    have hsecF := ((isKConvex_iff_secant hK hprop).mp hFconv).2.2
    obtain ⟨yz, hyz, hleF⟩ := hsecF x.1 y.1 yx yy hyx.symm hyy.symm α hα
    set z : domMap F := ⟨α • x.1 + (1 - α) • y.1,
      hD_conv x.2 y.2 hα.1.le (sub_nonneg.mpr hα.2.le) (add_sub_cancel α 1)⟩
    rw [hH_on_eq x yx hyx.symm, hH_on_eq y yy hyy.symm, hH_on_eq z yz hyz]
    have hdiff_in : (α • yx + (1 - α) • yy) - yz ∈ K := coneLE_iff.mp hleF
    have hdiff_V : (α • yx + (1 - α) • yy) - yz ∈ V := Submodule.subset_span hdiff_in
    have hproj_id := (Submodule.starProjection_eq_self_iff (K := V)).mpr hdiff_V
    have hlin : V.starProjection ((α • yx + (1 - α) • yy) - yz) =
        (α • V.starProjection yx + (1 - α) • V.starProjection yy) - V.starProjection yz := by
      rw [map_sub, map_add, map_smul, map_smul]
    have hsub_eq : (α • yx + (1 - α) • yy) - yz =
        (α • V.starProjection yx + (1 - α) • V.starProjection yy) - V.starProjection yz := by
      rw [← hlin]; exact hproj_id.symm
    change α • (yx - V.starProjection yx) + (1 - α) • (yy - V.starProjection yy) =
      yz - V.starProjection yz
    rw [← sub_eq_zero,
      show α • (yx - V.starProjection yx) + (1 - α) • (yy - V.starProjection yy) -
          (yz - V.starProjection yz) =
        ((α • yx + (1 - α) • yy) - yz) -
          ((α • V.starProjection yx + (1 - α) • V.starProjection yy) - V.starProjection yz) by
        module,
      hsub_eq, sub_self]
  obtain ⟨H_aff0, hH_aff0, hH_ext0⟩ :=
    (isKConvex_zero_extendFromDom_iff hD_conv hD_ne).mp hH_zero
  obtain ⟨H_hat, hH_hat⟩ := isAffineOn_iff_exists_affineMap.mp hH_aff0
  have hH_hat_eq : ∀ (x : E₁) (y : E₂), F x = (y : WithTop E₂) →
      H_hat x = y - V.starProjection y := fun x y hy ↦ by
    have hxD : x ∈ domMap F := mem_domMap_iff.mpr (by rw [hy]; exact WithTop.coe_ne_top)
    calc H_hat x = H_aff0 ⟨x, subset_affineSpan ℝ (domMap F) hxD⟩ :=
          (hH_hat ⟨x, subset_affineSpan ℝ (domMap F) hxD⟩).symm
      _ = H_on ⟨x, hxD⟩ := (hH_ext0 ⟨x, hxD⟩).symm
      _ = y - V.starProjection y := hH_on_eq ⟨x, hxD⟩ y hy
  have hG_cl : IsKClosed KV G := by
    rw [isKClosed_iff, ← isSeqClosed_iff_isClosed]
    intro seq p hp_epi hp_lim
    have hH_cont : Continuous H_hat := H_hat.continuous_of_finiteDimensional
    have hp_kepiF : ∀ k, ((seq k).1, ((seq k).2 : E₂) + H_hat (seq k).1) ∈ kEpigraph K F := by
      intro k
      obtain ⟨yVk, hyVk_eq, hyVk_le⟩ := mem_kEpigraph_iff.mp (hp_epi k)
      cases hFk : F (seq k).1 with
      | top => simp [hG_top hFk] at hyVk_eq
      | coe yk =>
        rw [hG_coe hFk, WithTop.coe_inj] at hyVk_eq
        refine mem_kEpigraph_iff.mpr ⟨yk, hFk, coneLE_iff.mpr ?_⟩
        rw [hH_hat_eq (seq k).1 yk hFk]
        have hdiff_mem : ((seq k).2 - yVk : V) ∈ KV := coneLE_iff.mp hyVk_le
        have hdiff_coe : (((seq k).2 - yVk : V) : E₂) ∈ K := hdiff_mem
        rw [Submodule.coe_sub, ← hyVk_eq, Submodule.coe_orthogonalProjectionOnto_apply] at hdiff_coe
        rwa [show ((seq k).2 : E₂) + (yk - V.starProjection yk) - yk =
          ((seq k).2 : E₂) - V.starProjection yk by abel]
    have hseq_limF : Tendsto (fun k ↦ ((seq k).1, ((seq k).2 : E₂) + H_hat (seq k).1)) atTop
        (𝓝 (p.1, (p.2 : E₂) + H_hat p.1)) := by
      refine ((continuous_fst.tendsto p).comp hp_lim).prodMk_nhds ?_
      have h2 := continuous_subtype_val.tendsto p.2 |>.comp ((continuous_snd.tendsto p).comp hp_lim)
      have hH := (hH_cont.tendsto p.1).comp ((continuous_fst.tendsto p).comp hp_lim)
      exact h2.add hH
    have hpF := (isKClosed_iff.mp hFcl).mem_of_tendsto hseq_limF
      (Filter.Eventually.of_forall hp_kepiF)
    obtain ⟨yp, hyp_eq, hyp_le⟩ := mem_kEpigraph_iff.mp hpF
    refine mem_kEpigraph_iff.mpr ⟨V.orthogonalProjectionOnto yp, hG_coe hyp_eq, coneLE_iff.mpr ?_⟩
    change ((p.2 - V.orthogonalProjectionOnto yp : V) : E₂) ∈ K
    rw [Submodule.coe_sub, Submodule.coe_orthogonalProjectionOnto_apply]
    have hle := coneLE_iff.mp hyp_le
    rw [hH_hat_eq p.1 yp hyp_eq] at hle
    rwa [show (p.2 : E₂) + (yp - V.starProjection yp) - yp =
      (p.2 : E₂) - V.starProjection yp by abel] at hle
  have hKV_dual : KV ⊆ dualCone KV := fun v hv ↦ mem_dualCone_iff.mpr fun w hw ↦ by
    rw [Submodule.coe_inner, real_inner_comm]
    exact (mem_dualCone_iff.mp (hK_dual hw)) v hv
  have hKV_aff : affineSpan ℝ KV = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hyV⟩ _
    have hy_aff : y ∈ affineSpan ℝ K := by rw [haff_eq]; exact hyV
    have hmem_span : y ∈ affineSpan ℝ ((V.subtype.toAffineMap) '' KV) := hKV_img.symm ▸ hy_aff
    have hmap : affineSpan ℝ ((V.subtype.toAffineMap) '' KV) =
        (affineSpan ℝ KV).map V.subtype.toAffineMap :=
      (AffineSubspace.map_span V.subtype.toAffineMap KV).symm
    rw [hmap, AffineSubspace.mem_map] at hmem_span
    obtain ⟨z, hz, hzy⟩ := hmem_span
    have hzx : z = ⟨y, hyV⟩ := Subtype.ext hzy
    exact hzx ▸ hz
  have hKV_int_ne : (interior KV).Nonempty :=
    (hKV_conv.interior_nonempty_iff_affineSpan_eq_top).mpr hKV_aff
  have hdual_int_ne : (interior (dualCone KV)).Nonempty :=
    hKV_int_ne.mono (interior_mono hKV_dual)
  have hri_eq_int : ∀ {S : Set V}, affineSpan ℝ S = ⊤ → intrinsicInterior ℝ S = interior S := by
    intro S hS_aff
    ext x
    rw [TauCeti.mem_intrinsicInterior_iff_eventually, mem_interior_iff_mem_nhds]
    constructor
    · rintro ⟨_, hx⟩
      filter_upwards [hx] with y hy
      exact hy (by rw [hS_aff]; trivial)
    · intro hx
      refine ⟨by rw [hS_aff]; trivial, ?_⟩
      filter_upwards [hx] with y hy _
      exact hy
  have hKV_ri_eq : intrinsicInterior ℝ KV = interior KV := hri_eq_int hKV_aff
  have hdual_aff : affineSpan ℝ (dualCone KV) = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior
      (hdual_int_ne.mono (interior_mono (subset_convexHull ℝ (dualCone KV))))
  have hdual_ri_eq : intrinsicInterior ℝ (dualCone KV) = interior (dualCone KV) :=
    hri_eq_int hdual_aff
  have hri_KV_sub : intrinsicInterior ℝ KV ⊆ intrinsicInterior ℝ (dualCone KV) := by
    rw [hKV_ri_eq, hdual_ri_eq]
    exact interior_mono hKV_dual
  have huV : u ∈ V := by
    have : u ∈ affineSpan ℝ K := subset_affineSpan ℝ K (intrinsicInterior_subset hu)
    rwa [haff_eq] at this
  let uV : V := ⟨u, huV⟩
  have huV_ri : uV ∈ intrinsicInterior ℝ KV := by
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨by rw [hKV_aff]; trivial, ?_⟩
    have hu_ev := (TauCeti.mem_intrinsicInterior_iff_eventually.mp hu).2
    have hcont : ContinuousAt (Subtype.val : V → E₂) uV := continuous_subtype_val.continuousAt
    filter_upwards [hcont.tendsto.eventually hu_ev] with y hy _
    exact hy (by rw [haff_eq]; exact y.2)
  have hscalG := scalarize_mem_gamma0Set_of_mem_intrinsicInterior_dualCone hKV_cone hKV_cl hKV_conv
    hG_prop hG_conv hG_cl (hri_KV_sub huV_ri)
  have hscal_eq : scalarize uV G = scalarize u F := by
    ext x
    cases hFx : F x with
    | top => rw [scalarize_of_eq_top hFx, scalarize_of_eq_top (hG_top hFx)]
    | coe y =>
      rw [scalarize_of_eq_coe (hG_coe hFx), scalarize_of_eq_coe hFx]
      congr 1
      rw [Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply,
        ← Submodule.inner_starProjection_left_eq_right V u y,
        (Submodule.starProjection_eq_self_iff (K := V)).mpr huV]
  rwa [← hscal_eq]

/-- Proposition 48: if `K ⊆ E₂` is a closed convex cone with
`K ⊆ dualCone K`, `F` is proper, `K`-convex, and `K`-closed, and every
`u ∈ intrinsicInterior ℝ K` admits a nonempty convex set `C ⊆ domMap F` mapping into `ℝ₊ u` on
which `scalarize u F + charIndicator C` has no affine majorant on `C`, then
`kEpigraph K F = closedConvexHull ℝ (graphMap F)` and `K = hatKFCone F`.
(Note: `intrinsicInterior ℝ K ⊆ rangeMap F` from the prose statement is omitted because it is
unused by this proof.) -/
theorem kEpigraph_eq_closedConvexHull_of_intrinsicInterior_rayWitness {K : Set E₂} (hK : IsCone K)
    (hcl : IsClosed K) (hconv : Convex ℝ K) (hK_dual : K ⊆ dualCone K) {F : E₁ → WithTop E₂}
    (hprop : IsProperMap F) (hFconv : IsKConvex K F) (hFcl : IsKClosed K F)
    (hC : ∀ u ∈ intrinsicInterior ℝ K, ∃ C : Set E₁, C.Nonempty ∧ Convex ℝ C ∧ C ⊆ domMap F ∧
      (∀ x ∈ C, ∃ t : ℝ, 0 ≤ t ∧ F x = ((t • u : E₂) : WithTop E₂)) ∧
      ¬ HasAffineMajorantOn C (scalarize u F + VariationalAnalysis.charIndicator C)) :
    kEpigraph K F = closedConvexHull ℝ (graphMap F) ∧ K = hatKFCone F := by
  have hL_gen : closure (coneHull (intrinsicInterior ℝ K)) = K := by
    have hcone_eq : coneHull (intrinsicInterior ℝ K) =
        insert (0 : E₂) (intrinsicInterior ℝ K) := by
      refine Set.Subset.antisymm ?_ ?_
      · have hpre := isPreCone_intrinsicInterior_of_isCone hK hconv
        have hconv_ri : Convex ℝ (intrinsicInterior ℝ K) := by
          intro x hx y hy a b ha hb hab
          rcases ha.eq_or_lt with rfl | ha_pos
          · rw [zero_add] at hab; subst hab; simpa using hy
          · rcases hb.eq_or_lt with rfl | hb_pos
            · rw [add_zero] at hab; subst hab; simpa using hx
            · have hseg : a • x + b • y ∈ openSegment ℝ x y :=
                ⟨a, b, ha_pos, hb_pos, hab, rfl⟩
              exact hconv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
                hx (subset_intrinsicClosure (intrinsicInterior_subset hy)) hseg
        have hcone_ins : IsCone (insert (0 : E₂) (intrinsicInterior ℝ K)) := by
          refine isCone_iff.mpr ⟨⟨0, Set.mem_insert 0 _⟩, fun x hx t ht ↦ ?_⟩
          rcases hx with rfl | hx
          · rw [smul_zero]; exact Set.mem_insert 0 _
          · rcases ht.eq_or_lt with rfl | ht_pos
            · rw [zero_smul]; exact Set.mem_insert 0 _
            · exact Set.mem_insert_of_mem _ (hpre.smul_mem hx ht_pos)
        have hconv_ins : Convex ℝ (insert (0 : E₂) (intrinsicInterior ℝ K)) := by
          intro x hx y hy a b ha hb hab
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · simp only [smul_zero, zero_add]; exact Set.mem_insert 0 _
          · rcases hb.eq_or_lt with rfl | hb_pos
            · simp only [smul_zero, zero_smul, add_zero]; exact Set.mem_insert 0 _
            · exact Set.mem_insert_of_mem _ (by simpa using hpre.smul_mem hy hb_pos)
          · rcases ha.eq_or_lt with rfl | ha_pos
            · simp only [smul_zero, zero_smul, add_zero]; exact Set.mem_insert 0 _
            · exact Set.mem_insert_of_mem _ (by simpa using hpre.smul_mem hx ha_pos)
          · exact Set.mem_insert_of_mem _ (hconv_ri hx hy ha hb hab)
        exact (coneHull_le_iff hcone_ins hconv_ins).mpr (Set.subset_insert 0 _)
      · rintro u (rfl | hu)
        · exact zero_mem_coneHull _
        · exact subset_coneHull _ hu
    rw [hcone_eq]
    refine Set.Subset.antisymm (closure_minimal (Set.insert_subset hK.zero_mem
      intrinsicInterior_subset) hcl) ?_
    have hcl_sub : closure (intrinsicInterior ℝ K) ⊆
        closure (insert (0 : E₂) (intrinsicInterior ℝ K)) :=
      closure_mono (Set.subset_insert (0 : E₂) (intrinsicInterior ℝ K))
    rwa [closure_intrinsicInterior_eq_closure hconv, hcl.closure_eq] at hcl_sub
  refine kEpigraph_eq_closedConvexHull_of_rayWitness hK hcl hconv hprop hFcl hFconv hL_gen ?_
  intro u hu
  obtain ⟨C, ⟨x₀, hx₀⟩, hC_conv, hC_sub, hC_ray, hC_nomaj⟩ := hC u hu
  have hscal_gam0 := scalarize_mem_gamma0Set_of_mem_intrinsicInterior hK hcl hconv hK_dual
    hprop hFconv hFcl hu
  have hfu_rel : IsRelClosedFun C (scalarize u F + VariationalAnalysis.charIndicator C) := by
    have hscal_cl : IsClosedFun (scalarize u F) := (mem_gamma0Set_iff.mp hscal_gam0).2
    rw [isRelClosedFun_iff_exists_closed]
    refine ⟨epigraph (scalarize u F), isClosedFun_iff.mp hscal_cl, ?_⟩
    ext ⟨x, r⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, mem_epigraph_iff,
      Pi.add_apply]
    by_cases hx : x ∈ C
    · simp [hx]
    · simp [EReal.add_top_of_ne_bot (scalarize_ne_bot u F x), hx]
  refine ⟨C, hC_sub, hC_ray, mem_gamma0OnSet_iff.mpr ⟨mem_gammaSet_iff.mpr ⟨isProperFun_iff.mpr
    ⟨?_, ?_⟩, ?_⟩, hfu_rel⟩, hC_nomaj⟩
  · refine ⟨x₀, mem_effDom_iff.mpr ?_⟩
    obtain ⟨y₀, hy₀⟩ := WithTop.ne_top_iff_exists.mp (mem_domMap_iff.mp (hC_sub hx₀))
    simp [VariationalAnalysis.charIndicator_of_mem hx₀, scalarize_of_eq_coe hy₀.symm,
      EReal.coe_lt_top]
  · intro x
    by_cases hx : x ∈ C
    · simp [VariationalAnalysis.charIndicator_of_mem hx, scalarize_ne_bot u F x]
    · simp [VariationalAnalysis.charIndicator_of_notMem hx,
        EReal.add_top_of_ne_bot (scalarize_ne_bot u F x)]
  · exact isConvexFun_scalarize_add_charIndicator_of_mem_dualCone hK hcl hconv hFconv
      (hK_dual (intrinsicInterior_subset hu)) hC_conv hC_sub

end VectorSufficient

end Papers.arxiv_2107_00117

end
