module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armand Gissler, Tim Hoheisel, "A note on
   the K-epigraph", arXiv:2107.00117 (v1), https://arxiv.org/abs/2107.00117. Original paper
   copyright (c) 2021 Armand Gissler, Tim Hoheisel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2107_00117.ExtendedConvex
public import Papers.arxiv_2107_00117.KConvexity

/-!
# Scalarizations of Extended Vector-Valued Maps and Minimal Cones $K_F$, $\hat{K}_F$

This module formalizes scalarizations $\langle u, F \rangle$, dual characterizations of
$K$-epigraphs, graphs, $K$-convexity, and $K$-closedness, and the minimal cones $K_F$ and
$\hat{K}_F$ from Section 3 (lines 565–650 and 880–939) of
`arXiv:2107.00117v1` under standard Lean axioms.

## Main declarations

- Scalarizations: `scalarize`,
  `kEpigraph_eq_biInter_scalarize`, `graphMap_eq_biInter_scalarize`,
  `isKConvex_iff_forall_dualCone`, `isKConvex_iff_forall_intrinsicInterior_dualCone`,
  `isKClosed_of_lowerSemicontinuous_scalarize`, `isKClosed_and_isKConvex_of_mem_gamma0Set`.
- Minimal cones $K_F$ and $\hat{K}_F$: `kFCone`,
  `isCone_kFCone`, `isClosed_kFCone`, `convex_kFCone`, `isKConvex_kFCone`, `kFCone_subset`,
  `kFCone_subset_of_isClosed`, `dualCone_kFCone_eq`, `HasHatKF`, `hatKFCone`, `isCone_hatKFCone`,
  `isClosed_hatKFCone`, `convex_hatKFCone`, `isKConvex_hatKFCone`, `isKClosed_hatKFCone`,
  `hatKFCone_subset`, `hatKFCone_subset_of_isProperMap`, `kFCone_subset_hatKFCone`.

## Source correspondence

- Eq. (4), Proposition 13, and Proposition 14
  (Section 3, lines 565–650 of `arXiv:2107.00117v1`).
- Proposition 24 (Section 3.4, lines 889–906 of `arXiv:2107.00117v1`) and
  Proposition 25 (Section 3.5, lines 931–938 of `arXiv:2107.00117v1`).

## Formalization Notes

None in this module.
-/

public section

open Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2107_00117

/-! ### Scalarizations and epigraphical/closedness characterizations -/

section Scalarize
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- The *scalarization* $\langle u, F \rangle : E_1 \to \overline{\mathbb{R}}$ of an extended map
`F : E₁ → WithTop E₂` along `u : E₂`, equal to `inner ℝ u y` when `F x = y` and `⊤` when
`F x = ⊤`. -/
noncomputable def scalarize (u : E₂) (F : E₁ → WithTop E₂) (x : E₁) : EReal :=
  match F x with
  | (y : E₂) => ((inner ℝ u y : ℝ) : EReal)
  | ⊤ => ⊤

lemma scalarize_def (u : E₂) (F : E₁ → WithTop E₂) (x : E₁) :
    scalarize u F x =
      match F x with
      | (y : E₂) => ((inner ℝ u y : ℝ) : EReal)
      | ⊤ => ⊤ := by rfl

/-- Evaluation of `scalarize u F x` when `F x = (y : WithTop E₂)`. -/
theorem scalarize_of_eq_coe {u : E₂} {F : E₁ → WithTop E₂} {x : E₁} {y : E₂}
    (h : F x = (y : WithTop E₂)) :
    scalarize u F x = ((inner ℝ u y : ℝ) : EReal) := by
  rw [scalarize_def, h]

/-- Evaluation of `scalarize u F x` when `F x = ⊤`. -/
theorem scalarize_of_eq_top {u : E₂} {F : E₁ → WithTop E₂} {x : E₁} (h : F x = ⊤) :
    scalarize u F x = ⊤ := by
  rw [scalarize_def, h]

@[simp]
lemma scalarize_liftTotal_apply (u : E₂) (f : E₁ → E₂) (x : E₁) :
    scalarize u (liftTotal f) x = ((inner ℝ u (f x) : ℝ) : EReal) := by
  rw [scalarize_def, liftTotal_apply]

/-- Evaluation of `scalarize u (extendFromDom D f)` on `D`. -/
theorem scalarize_extendFromDom_of_mem {D : Set E₁} (u : E₂) (f : D → E₂) {x : E₁} (hx : x ∈ D) :
    scalarize u (extendFromDom D f) x = ((inner ℝ u (f ⟨x, hx⟩) : ℝ) : EReal) :=
  scalarize_of_eq_coe (extendFromDom_apply_of_mem f hx)

/-- Evaluation of `scalarize u (extendFromDom D f)` outside `D`. -/
theorem scalarize_extendFromDom_of_notMem {D : Set E₁} (u : E₂) (f : D → E₂) {x : E₁}
    (hx : x ∉ D) : scalarize u (extendFromDom D f) x = ⊤ :=
  scalarize_of_eq_top (extendFromDom_apply_of_notMem f hx)

/-- Effective domain of `scalarize u F` equals `domMap F`. -/
@[simp]
theorem effDom_scalarize (u : E₂) (F : E₁ → WithTop E₂) :
    effDom (scalarize u F) = domMap F := by
  ext x
  rw [mem_effDom_iff, mem_domMap_iff]
  cases h : F x with
  | top => simp [scalarize_of_eq_top h]
  | coe y => simp [scalarize_of_eq_coe h, EReal.coe_lt_top]

/-- `scalarize u F` never takes the value `⊥`. -/
theorem scalarize_ne_bot (u : E₂) (F : E₁ → WithTop E₂) (x : E₁) :
    scalarize u F x ≠ ⊥ := by
  cases h : F x with
  | top => simp [scalarize_of_eq_top h]
  | coe y => simp [scalarize_of_eq_coe h]

/-- `scalarize u F` is a proper extended-real function iff `F` is a proper map. -/
theorem isProperFun_scalarize_iff {u : E₂} {F : E₁ → WithTop E₂} :
    IsProperFun (scalarize u F) ↔ IsProperMap F := by
  rw [isProperFun_iff, effDom_scalarize, isProperMap_iff]
  exact and_iff_left (scalarize_ne_bot u F)

/-- Scalarizing along `0` yields the characteristic indicator of `domMap F`. -/
@[simp]
theorem scalarize_zero (F : E₁ → WithTop E₂) :
    scalarize (0 : E₂) F = VariationalAnalysis.charIndicator (domMap F) := by
  ext x
  cases h : F x with
  | top =>
    have hx : x ∉ domMap F := by simp [mem_domMap_iff, h]
    rw [scalarize_of_eq_top h, VariationalAnalysis.charIndicator_of_notMem hx]
  | coe y =>
    have hx : x ∈ domMap F := by simp [mem_domMap_iff, h]
    rw [scalarize_of_eq_coe h, inner_zero_left, EReal.coe_zero,
      VariationalAnalysis.charIndicator_of_mem hx]

/-- Positive homogeneity of `scalarize` in the direction `u` for `0 < t`. -/
theorem scalarize_smul_pos {t : ℝ} (ht : 0 < t) (u : E₂) (F : E₁ → WithTop E₂) (x : E₁) :
    scalarize (t • u) F x = (t : EReal) * scalarize u F x := by
  cases h : F x with
  | top => rw [scalarize_of_eq_top h, scalarize_of_eq_top h, EReal.coe_mul_top_of_pos ht]
  | coe y => rw [scalarize_of_eq_coe h, scalarize_of_eq_coe h, real_inner_smul_left, EReal.coe_mul]

/-- Additivity of `scalarize` in the direction argument `u + v`. -/
theorem scalarize_add (u v : E₂) (F : E₁ → WithTop E₂) (x : E₁) :
    scalarize (u + v) F x = scalarize u F x + scalarize v F x := by
  cases h : F x with
  | top => simp [scalarize_of_eq_top h]
  | coe y =>
    rw [scalarize_of_eq_coe h, scalarize_of_eq_coe h, scalarize_of_eq_coe h, inner_add_left,
      EReal.coe_add]

/-- Pointwise continuity of `u ↦ scalarize u F x` along convergent sequences in `E₂`. -/
theorem tendsto_scalarize_of_tendsto {useq : ℕ → E₂} {u : E₂}
    (hu : Tendsto useq atTop (𝓝 u)) (F : E₁ → WithTop E₂) (x : E₁) :
    Tendsto (fun k ↦ scalarize (useq k) F x) atTop (𝓝 (scalarize u F x)) := by
  cases h : F x with
  | top =>
    simp only [scalarize_of_eq_top h]
    exact tendsto_const_nhds
  | coe y =>
    simp only [scalarize_of_eq_coe h]
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp
      ((continuous_id.inner continuous_const).tendsto u |>.comp hu)

/-- Membership in the preimage of `epigraph (scalarize u F)` under `(x, y) ↦ (x, inner ℝ u y)`. -/
theorem mem_preimage_epigraph_scalarize_iff {u : E₂} {F : E₁ → WithTop E₂} {p : E₁ × E₂} :
    (p.1, inner ℝ u p.2) ∈ epigraph (scalarize u F) ↔
      ∃ y₀ : E₂, F p.1 = (y₀ : WithTop E₂) ∧ inner ℝ u y₀ ≤ inner ℝ u p.2 := by
  rw [mem_epigraph_iff]
  cases h : F p.1 with
  | top => simp [scalarize_of_eq_top h]
  | coe y₀ => simp [scalarize_of_eq_coe h]

/-- Membership in the preimage of `graphEReal (scalarize u F)` under `(x, y) ↦ (x, inner ℝ u y)`. -/
theorem mem_preimage_graphEReal_scalarize_iff {u : E₂} {F : E₁ → WithTop E₂} {p : E₁ × E₂} :
    (p.1, inner ℝ u p.2) ∈ graphEReal (scalarize u F) ↔
      ∃ y₀ : E₂, F p.1 = (y₀ : WithTop E₂) ∧ inner ℝ u y₀ = inner ℝ u p.2 := by
  rw [mem_graphEReal_iff]
  cases h : F p.1 with
  | top => simp [scalarize_of_eq_top h]
  | coe y₀ => simp [scalarize_of_eq_coe h]

end Scalarize

section EpiCharAndLsc
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Proposition 13a: for a closed convex cone `K`,
`kEpigraph K F` is the intersection over `u ∈ dualCone K` of the preimages of
`epigraph (scalarize u F)`. -/
theorem kEpigraph_eq_biInter_scalarize {K : Set E₂} (hK : IsCone K) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (F : E₁ → WithTop E₂) :
    kEpigraph K F =
      ⋂ u ∈ dualCone K,
        (fun p : E₁ × E₂ ↦ (p.1, inner ℝ u p.2)) ⁻¹' epigraph (scalarize u F) := by
  ext p
  simp only [mem_kEpigraph_iff, coneLE_iff_forall_dualCone hK hcl hconv, Set.mem_iInter,
    Set.mem_preimage, mem_preimage_epigraph_scalarize_iff]
  refine ⟨fun ⟨y₀, hy₀, hle⟩ u hu ↦ ⟨y₀, hy₀, hle u hu⟩, fun h ↦ ?_⟩
  obtain ⟨y₀, hy₀, -⟩ := h 0 (isCone_dualCone K).zero_mem
  refine ⟨y₀, hy₀, fun u hu ↦ ?_⟩
  obtain ⟨y₁, hy₁, hle⟩ := h u hu
  rw [hy₀, WithTop.coe_inj] at hy₁
  subst hy₁
  exact hle

/-- Proposition 13b: for a closed convex pointed cone
`K`, `graphMap F` is the intersection over `u ∈ dualCone K` of the preimages of
`graphEReal (scalarize u F)`. -/
theorem graphMap_eq_biInter_scalarize {K : Set E₂} (hK : IsPointedCone K) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (F : E₁ → WithTop E₂) :
    graphMap F =
      ⋂ u ∈ dualCone K,
        (fun p : E₁ × E₂ ↦ (p.1, inner ℝ u p.2)) ⁻¹' graphEReal (scalarize u F) := by
  ext p
  simp only [mem_graphMap_iff, Set.mem_iInter, Set.mem_preimage,
    mem_preimage_graphEReal_scalarize_iff]
  refine ⟨fun hx u _ ↦ ⟨p.2, hx, rfl⟩, fun h ↦ ?_⟩
  obtain ⟨y₀, hy₀, -⟩ := h 0 (isCone_dualCone K).zero_mem
  have heq : y₀ = p.2 := by
    rw [eq_iff_coneLE_and_coneLE hK, coneLE_iff_forall_dualCone hK.isCone hcl hconv,
      coneLE_iff_forall_dualCone hK.isCone hcl hconv]
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · obtain ⟨y₁, hy₁, hu_eq⟩ := h u hu
      rw [hy₀, WithTop.coe_inj] at hy₁; subst hy₁; exact hu_eq.ge
    · obtain ⟨y₁, hy₁, hu_eq⟩ := h u hu
      rw [hy₀, WithTop.coe_inj] at hy₁; subst hy₁; exact hu_eq.le
  rwa [← heq]

/-- Proposition 14a (ii ↔ iii): for a closed convex cone `K` in a complete real
inner product space, `F` is `K`-convex iff `scalarize u F` is convex for every `u ∈ dualCone K`. -/
theorem isKConvex_iff_forall_dualCone [AddCommGroup E₁] [Module ℝ E₁] {K : Set E₂} (hK : IsCone K)
    (hcl : IsClosed K) (hconv : Convex ℝ K) {F : E₁ → WithTop E₂} :
    IsKConvex K F ↔ ∀ u ∈ dualCone K, IsConvexFun (scalarize u F) := by
  constructor
  · intro hF u hu
    by_cases hprop : IsProperMap F
    · obtain ⟨_, hdom, hsec⟩ := (isKConvex_iff_secant hK hprop).mp hF
      rw [isConvexFun_iff_secant (scalarize_ne_bot u F), effDom_scalarize]
      refine ⟨hdom, fun x hx y hy α hα ↦ ?_⟩
      obtain ⟨yx, hyx⟩ := WithTop.ne_top_iff_exists.mp (mem_domMap_iff.mp hx)
      obtain ⟨yy, hyy⟩ := WithTop.ne_top_iff_exists.mp (mem_domMap_iff.mp hy)
      obtain ⟨yz, hyz, hle⟩ := hsec x y yx yy hyx.symm hyy.symm α hα
      have hu_le := (coneLE_iff_forall_dualCone hK hcl hconv).mp hle u hu
      rw [scalarize_of_eq_coe hyx.symm, scalarize_of_eq_coe hyy.symm, scalarize_of_eq_coe hyz,
        ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      simpa [inner_add_right, real_inner_smul_right] using hu_le
    · have htop : ∀ x, F x = ⊤ := fun x ↦ by
        by_contra hx; exact hprop (isProperMap_iff.mpr ⟨x, mem_domMap_iff.mpr hx⟩)
      have hepi : epigraph (scalarize u F) = ∅ := by
        ext ⟨x, r⟩; simp [scalarize_of_eq_top (htop x)]
      rw [isConvexFun_iff, hepi]
      exact convex_empty
  · intro hscal
    rw [isKConvex_iff, kEpigraph_eq_biInter_scalarize hK hcl hconv F]
    refine convex_iInter₂ fun u hu ↦ ?_
    let L : (E₁ × E₂) →ₗ[ℝ] (E₁ × ℝ) :=
      (LinearMap.fst ℝ E₁ E₂).prod ((InnerProductSpace.toDual ℝ E₂ u).toLinearMap.comp
        (LinearMap.snd ℝ E₁ E₂))
    have hL : (fun p : E₁ × E₂ ↦ (p.1, inner ℝ u p.2)) = L := by ext ⟨x, y⟩ <;> simp [L]
    rw [hL]
    exact (isConvexFun_iff.mp (hscal u hu)).linear_preimage L

/-- Proposition 14b: if `K ≠ Set.univ` is a closed convex cone and
`scalarize u F` is lower semicontinuous for all `u ∈ dualCone K \ {0}`, then `F` is `K`-closed. -/
theorem isKClosed_of_lowerSemicontinuous_scalarize [TopologicalSpace E₁] {K : Set E₂}
    (hK : IsCone K) (hcl : IsClosed K) (hconv : Convex ℝ K) (hne : K ≠ Set.univ)
    {F : E₁ → WithTop E₂} (hlsc : ∀ u ∈ dualCone K \ {0}, LowerSemicontinuous (scalarize u F)) :
    IsKClosed K F := by
  have hex_nz : ∃ u₀ ∈ dualCone K, u₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub0 : dualCone K ⊆ {0} := fun u hu ↦ Set.mem_singleton_iff.mpr (hall u hu)
    have huniv : (Set.univ : Set E₂) ⊆ K := by
      rw [← dualCone_dualCone_eq_self hK hcl hconv]
      intro y _
      exact dualCone_anti hsub0 (by simp)
    exact hne (Set.eq_univ_of_univ_subset huniv)
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := hex_nz
  have hEq : kEpigraph K F =
      ⋂ u ∈ dualCone K \ {0},
        (fun p : E₁ × E₂ ↦ (p.1, inner ℝ u p.2)) ⁻¹' epigraph (scalarize u F) := by
    rw [kEpigraph_eq_biInter_scalarize hK hcl hconv F]
    refine Set.Subset.antisymm
      (Set.biInter_subset_biInter_left Set.sdiff_subset) fun p hp ↦ ?_
    simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_singleton_iff] at hp ⊢
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      have hp0 := mem_preimage_epigraph_scalarize_iff.mp (hp u₀ ⟨hu₀_mem, hu₀_ne⟩)
      obtain ⟨y₀, hy₀, -⟩ := hp0
      exact mem_preimage_epigraph_scalarize_iff.mpr ⟨y₀, hy₀, by simp⟩
    · exact hp u ⟨hu, hu0⟩
  rw [isKClosed_iff, hEq]
  refine isClosed_biInter fun u hu ↦ ?_
  have hcl_epi : IsClosed (epigraph (scalarize u F)) :=
    isClosedFun_iff.mp (isClosedFun_iff_lowerSemicontinuous.mpr (hlsc u hu))
  exact hcl_epi.preimage (continuous_fst.prodMk (continuous_const.inner continuous_snd))

/-- Addendum to Proposition 14: if `K ≠ Set.univ` is a closed convex cone and
`scalarize u F ∈ gamma0Set E₁` for all `u ∈ dualCone K \ {0}`, then `F` is both `K`-closed and
`K`-convex. -/
theorem isKClosed_and_isKConvex_of_mem_gamma0Set [TopologicalSpace E₁] [AddCommGroup E₁]
    [Module ℝ E₁] {K : Set E₂} (hK : IsCone K) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (hne : K ≠ Set.univ) {F : E₁ → WithTop E₂}
    (hγ : ∀ u ∈ dualCone K \ {0}, scalarize u F ∈ gamma0Set E₁) :
    IsKClosed K F ∧ IsKConvex K F := by
  have hlsc : ∀ u ∈ dualCone K \ {0}, LowerSemicontinuous (scalarize u F) := fun u hu ↦
    isClosedFun_iff_lowerSemicontinuous.mp (mem_gamma0Set_iff.mp (hγ u hu)).2
  refine ⟨isKClosed_of_lowerSemicontinuous_scalarize hK hcl hconv hne hlsc, ?_⟩
  have hex_nz : ∃ u₀ ∈ dualCone K, u₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have huniv : (Set.univ : Set E₂) ⊆ K := by
      rw [← dualCone_dualCone_eq_self hK hcl hconv]
      exact fun y _ ↦ dualCone_anti (fun u hu ↦ Set.mem_singleton_iff.mpr (hall u hu)) (by simp)
    exact hne (Set.eq_univ_of_univ_subset huniv)
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := hex_nz
  rw [isKConvex_iff_forall_dualCone hK hcl hconv]
  intro u hu
  by_cases hu0 : u = 0
  · subst hu0
    rw [scalarize_zero, isConvexFun_iff, epigraph_def,
      VariationalAnalysis.convex_epigraph_charIndicator_iff]
    have hconv₀ := (mem_gammaSet_iff.mp (mem_gamma0Set_iff.mp (hγ u₀ ⟨hu₀_mem, hu₀_ne⟩)).1).2
    have hdom := ((isConvexFun_iff_secant (scalarize_ne_bot u₀ F)).mp hconv₀).1
    rwa [effDom_scalarize] at hdom
  · exact (mem_gammaSet_iff.mp (mem_gamma0Set_iff.mp (hγ u ⟨hu, hu0⟩)).1).2

end EpiCharAndLsc

section ScalarizeFiniteDim
variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

/-- Proposition 14a (i ↔ ii): in finite dimension, `scalarize u F` is convex for
all `u ∈ intrinsicInterior ℝ (dualCone K)` iff it is convex for all `u ∈ dualCone K`. -/
theorem isConvexFun_scalarize_intrinsicInterior_iff_dualCone {K : Set E₂}
    {F : E₁ → WithTop E₂} :
    (∀ u ∈ intrinsicInterior ℝ (dualCone K), IsConvexFun (scalarize u F)) ↔
      (∀ u ∈ dualCone K, IsConvexFun (scalarize u F)) := by
  refine ⟨fun hri u hu ↦ ?_, fun h u hu ↦ h u (intrinsicInterior_subset hu)⟩
  have hu_cl : u ∈ closure (intrinsicInterior ℝ (dualCone K)) := by
    rw [closure_intrinsicInterior_eq_closure (convex_dualCone K),
      (isClosed_dualCone K).closure_eq]
    exact hu
  obtain ⟨useq, huseq_mem, huseq_lim⟩ := mem_closure_iff_seq_limit.mp hu_cl
  exact isConvexFun_of_tendsto (tendsto_scalarize_of_tendsto huseq_lim F)
    (Filter.Eventually.of_forall fun k ↦ hri (useq k) (huseq_mem k))

/-- Proposition 14a (i ↔ iii): in finite dimension, for a closed convex cone `K`,
`F` is `K`-convex iff `scalarize u F` is convex for all `u ∈ intrinsicInterior ℝ (dualCone K)`. -/
theorem isKConvex_iff_forall_intrinsicInterior_dualCone {K : Set E₂} (hK : IsCone K)
    (hcl : IsClosed K) (hconv : Convex ℝ K) {F : E₁ → WithTop E₂} :
    IsKConvex K F ↔ ∀ u ∈ intrinsicInterior ℝ (dualCone K), IsConvexFun (scalarize u F) := by
  rw [isKConvex_iff_forall_dualCone hK hcl hconv,
    isConvexFun_scalarize_intrinsicInterior_iff_dualCone]

end ScalarizeFiniteDim

/-! ### Minimal cones $K_F$ and $\hat{K}_F$ (Sections 3.4 and 3.5) -/

section MinimalCones
variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- The smallest closed convex cone $K_F \subseteq E_2$ with respect to which `F` is convex. -/
def kFCone (F : E₁ → WithTop E₂) : Set E₂ :=
  ⋂₀ {K : Set E₂ | IsCone K ∧ IsClosed K ∧ Convex ℝ K ∧ IsKConvex K F}

lemma kFCone_def (F : E₁ → WithTop E₂) :
    kFCone F = ⋂₀ {K : Set E₂ | IsCone K ∧ IsClosed K ∧ Convex ℝ K ∧ IsKConvex K F} := by rfl

/-- `kFCone F` is a cone. -/
theorem isCone_kFCone (F : E₁ → WithTop E₂) : IsCone (kFCone F) :=
  isCone_sInter fun _ hK ↦ hK.1

/-- `kFCone F` is closed. -/
theorem isClosed_kFCone (F : E₁ → WithTop E₂) : IsClosed (kFCone F) :=
  isClosed_sInter fun _ hK ↦ hK.2.1

/-- `kFCone F` is convex. -/
theorem convex_kFCone (F : E₁ → WithTop E₂) : Convex ℝ (kFCone F) :=
  convex_sInter fun _ hK ↦ hK.2.2.1

private lemma univ_mem_kFCone_family {F : E₁ → WithTop E₂} (hdom : Convex ℝ (domMap F)) :
    (Set.univ : Set E₂) ∈ {K : Set E₂ | IsCone K ∧ IsClosed K ∧ Convex ℝ K ∧ IsKConvex K F} := by
  refine ⟨isCone_iff.mpr ⟨⟨0, trivial⟩, fun _ _ _ _ ↦ trivial⟩, isClosed_univ, convex_univ, ?_⟩
  rw [isKConvex_iff]
  have hepi : kEpigraph (Set.univ : Set E₂) F = domMap F ×ˢ Set.univ := by
    ext ⟨x, y⟩
    simp [mem_domMap_iff, WithTop.ne_top_iff_exists, eq_comm]
  rw [hepi]
  exact hdom.prod convex_univ

/-- Proposition 24a: when `domMap F` is convex, `F` is `(kFCone F)`-convex. -/
theorem isKConvex_kFCone {F : E₁ → WithTop E₂} (hdom : Convex ℝ (domMap F)) :
    IsKConvex (kFCone F) F :=
  isKConvex_sInter ⟨Set.univ, univ_mem_kFCone_family hdom⟩ fun _ hK ↦ hK.2.2.2

/-- Minimality of `kFCone F` among closed convex cones `K` with `IsKConvex K F`
(Proposition 24a). -/
theorem kFCone_subset {K : Set E₂} {F : E₁ → WithTop E₂} (hK : IsCone K) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (hF : IsKConvex K F) : kFCone F ⊆ K :=
  Set.sInter_subset_of_mem ⟨hK, hcl, hconv, hF⟩

/-- For a proper map `F`, any closed cone `K` with `IsKConvex K F` contains `kFCone F`
(automatic convexity of `K` via Proposition 11b). -/
theorem kFCone_subset_of_isClosed {K : Set E₂} {F : E₁ → WithTop E₂} (hprop : IsProperMap F)
    (hK : IsCone K) (hcl : IsClosed K) (hF : IsKConvex K F) : kFCone F ⊆ K :=
  kFCone_subset hK hcl (hF.convex_cone hprop) hF

/-- Scaling `u` by `0 < t` preserves convexity of `scalarize u F`. -/
theorem isConvexFun_scalarize_smul_pos {t : ℝ} (ht : 0 < t)
    {u : E₂} {F : E₁ → WithTop E₂} (hu : IsConvexFun (scalarize u F)) :
    IsConvexFun (scalarize (t • u) F) := by
  let L : (E₁ × ℝ) →ₗ[ℝ] (E₁ × ℝ) :=
    (LinearMap.fst ℝ E₁ ℝ).prod (t⁻¹ • LinearMap.snd ℝ E₁ ℝ)
  have hL : ∀ x r, L (x, r) = (x, t⁻¹ * r) := fun _ _ ↦ rfl
  have hpre : epigraph (scalarize (t • u) F) = L ⁻¹' epigraph (scalarize u F) := by
    ext ⟨x, r⟩
    simp only [Set.mem_preimage, hL, mem_epigraph_iff, scalarize_smul_pos ht]
    cases hFx : scalarize u F x with
    | top => simp [EReal.coe_mul_top_of_pos ht, -EReal.coe_mul]
    | bot => exact absurd hFx (scalarize_ne_bot u F x)
    | coe s =>
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ by simpa [inv_mul_cancel_left₀ ht.ne'] using
          mul_le_mul_of_nonneg_left h (inv_pos.mpr ht).le,
        fun h ↦ by simpa [mul_inv_cancel_left₀ ht.ne'] using
          mul_le_mul_of_nonneg_left h ht.le⟩
  rw [isConvexFun_iff, hpre]
  exact (isConvexFun_iff.mp hu).linear_preimage L

/-- Proposition 24b (Pennanen [Pen 99, Lemma 6.1]): when `domMap F` is convex,
the dual cone of `kFCone F` is `{u : E₂ | IsConvexFun (scalarize u F)}`. -/
theorem dualCone_kFCone_eq [CompleteSpace E₂] {F : E₁ → WithTop E₂} (hdom : Convex ℝ (domMap F)) :
    dualCone (kFCone F) = {u : E₂ | IsConvexFun (scalarize u F)} := by
  set C : Set E₂ := {u : E₂ | IsConvexFun (scalarize u F)}
  have h0C : (0 : E₂) ∈ C := by
    change IsConvexFun (scalarize (0 : E₂) F)
    rw [scalarize_zero, isConvexFun_iff, epigraph_def,
      VariationalAnalysis.convex_epigraph_charIndicator_iff]
    exact hdom
  have hC_cone : IsCone C := isCone_iff.mpr ⟨⟨0, h0C⟩, fun u hu t ht ↦ by
    rcases ht.eq_or_lt with rfl | ht_pos
    · simpa using h0C
    · exact isConvexFun_scalarize_smul_pos ht_pos hu⟩
  have hC_conv : Convex ℝ C := fun u hu v hv a b ha hb hab ↦ by
    rcases ha.eq_or_lt with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hv
    · rcases hb.eq_or_lt with rfl | hb_pos
      · rw [add_zero] at hab; subst hab; simpa using hu
      · change IsConvexFun (scalarize (a • u + b • v) F)
        rw [isConvexFun_iff_secant (scalarize_ne_bot _ F), effDom_scalarize]
        have hu_sec := ((isConvexFun_iff_secant (scalarize_ne_bot u F)).mp hu).2
        have hv_sec := ((isConvexFun_iff_secant (scalarize_ne_bot v F)).mp hv).2
        rw [effDom_scalarize] at hu_sec hv_sec
        refine ⟨hdom, fun x hx y hy α hα ↦ ?_⟩
        obtain ⟨yx, hyx⟩ := WithTop.ne_top_iff_exists.mp (mem_domMap_iff.mp hx)
        obtain ⟨yy, hyy⟩ := WithTop.ne_top_iff_exists.mp (mem_domMap_iff.mp hy)
        have hz : α • x + (1 - α) • y ∈ domMap F :=
          hdom hx hy hα.1.le (sub_nonneg.mpr hα.2.le) (add_sub_cancel α 1)
        obtain ⟨yz, hyz⟩ := WithTop.ne_top_iff_exists.mp (mem_domMap_iff.mp hz)
        have h1 := hu_sec x hx y hy α hα
        have h2 := hv_sec x hx y hy α hα
        rw [scalarize_of_eq_coe hyx.symm, scalarize_of_eq_coe hyy.symm,
          scalarize_of_eq_coe hyz.symm, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
          EReal.coe_le_coe_iff] at h1 h2 ⊢
        simp only [inner_add_left, real_inner_smul_left]
        nlinarith
  have hC_cl : IsClosed C := by
    rw [← isSeqClosed_iff_isClosed]
    intro useq u hmem hlim
    exact isConvexFun_of_tendsto (tendsto_scalarize_of_tendsto hlim F)
      (Filter.Eventually.of_forall hmem)
  have hF_dualC : IsKConvex (dualCone C) F := by
    rw [isKConvex_iff_forall_dualCone (isCone_dualCone C) (isClosed_dualCone C)
      (convex_dualCone C), dualCone_dualCone_eq_self hC_cone hC_cl hC_conv]
    exact fun u hu ↦ hu
  have hsub1 : kFCone F ⊆ dualCone C :=
    kFCone_subset (isCone_dualCone C) (isClosed_dualCone C) (convex_dualCone C) hF_dualC
  have hsub2 : dualCone (kFCone F) ⊆ C := fun u hu ↦
    (isKConvex_iff_forall_dualCone (isCone_kFCone F) (isClosed_kFCone F) (convex_kFCone F)).mp
      (isKConvex_kFCone hdom) u hu
  refine Set.Subset.antisymm hsub2 ?_
  have hanti := dualCone_anti hsub1
  rwa [dualCone_dualCone_eq_self hC_cone hC_cl hC_conv] at hanti

/-- Existence predicate for $\hat{K}_F$: there exists a closed convex cone `K ⊆ E₂` with respect to
which `F` is both `K`-convex and `K`-closed. -/
def HasHatKF [TopologicalSpace E₁] (F : E₁ → WithTop E₂) : Prop :=
  ∃ K : Set E₂, IsCone K ∧ IsClosed K ∧ Convex ℝ K ∧ IsKConvex K F ∧ IsKClosed K F

lemma hasHatKF_def [TopologicalSpace E₁] (F : E₁ → WithTop E₂) :
    HasHatKF F =
      ∃ K : Set E₂, IsCone K ∧ IsClosed K ∧ Convex ℝ K ∧ IsKConvex K F ∧ IsKClosed K F := by rfl

@[simp, grind =]
lemma hasHatKF_iff [TopologicalSpace E₁] {F : E₁ → WithTop E₂} :
    HasHatKF F ↔
      ∃ K : Set E₂, IsCone K ∧ IsClosed K ∧ Convex ℝ K ∧ IsKConvex K F ∧ IsKClosed K F := by rfl

/-- For a proper map `F`, `HasHatKF F` holds iff there exists any cone `K` such that `F` is
`K`-convex and `K`-closed (closedness and convexity of `K` follow automatically by Prop 11). -/
theorem hasHatKF_iff_of_isProperMap [TopologicalSpace E₁] {F : E₁ → WithTop E₂}
    (hprop : IsProperMap F) :
    HasHatKF F ↔ ∃ K : Set E₂, IsCone K ∧ IsKConvex K F ∧ IsKClosed K F :=
  ⟨fun ⟨K, hK, _, _, hconv, hcl⟩ ↦ ⟨K, hK, hconv, hcl⟩,
    fun ⟨K, hK, hconv, hcl⟩ ↦ ⟨K, hK, hcl.isClosed_cone hprop, hconv.convex_cone hprop, hconv, hcl⟩⟩

/-- The smallest closed convex cone $\hat{K}_F \subseteq E_2$ with respect to which `F` is both
convex and closed. Guarded in downstream statements by `HasHatKF F`. -/
def hatKFCone [TopologicalSpace E₁] (F : E₁ → WithTop E₂) : Set E₂ :=
  ⋂₀ {K : Set E₂ | IsCone K ∧ IsClosed K ∧ Convex ℝ K ∧ IsKConvex K F ∧ IsKClosed K F}

lemma hatKFCone_def [TopologicalSpace E₁] (F : E₁ → WithTop E₂) :
    hatKFCone F =
      ⋂₀ {K : Set E₂ | IsCone K ∧ IsClosed K ∧ Convex ℝ K ∧ IsKConvex K F ∧ IsKClosed K F} := by
  rfl

/-- `hatKFCone F` is a cone. -/
theorem isCone_hatKFCone [TopologicalSpace E₁] (F : E₁ → WithTop E₂) : IsCone (hatKFCone F) :=
  isCone_sInter fun _ hK ↦ hK.1

/-- `hatKFCone F` is closed. -/
theorem isClosed_hatKFCone [TopologicalSpace E₁] (F : E₁ → WithTop E₂) :
    IsClosed (hatKFCone F) :=
  isClosed_sInter fun _ hK ↦ hK.2.1

/-- `hatKFCone F` is convex. -/
theorem convex_hatKFCone [TopologicalSpace E₁] (F : E₁ → WithTop E₂) :
    Convex ℝ (hatKFCone F) :=
  convex_sInter fun _ hK ↦ hK.2.2.1

/-- Proposition 25: when `HasHatKF F` holds, `F` is
`(hatKFCone F)`-convex. -/
theorem isKConvex_hatKFCone [TopologicalSpace E₁] {F : E₁ → WithTop E₂} (h : HasHatKF F) :
    IsKConvex (hatKFCone F) F := by
  obtain ⟨K, hK⟩ := hasHatKF_iff.mp h
  exact isKConvex_sInter ⟨K, hK⟩ fun _ hK' ↦ hK'.2.2.2.1

/-- Proposition 25: when `HasHatKF F` holds, `F` is
`(hatKFCone F)`-closed. -/
theorem isKClosed_hatKFCone [TopologicalSpace E₁] {F : E₁ → WithTop E₂} (h : HasHatKF F) :
    IsKClosed (hatKFCone F) F := by
  obtain ⟨K, hK⟩ := hasHatKF_iff.mp h
  exact isKClosed_sInter ⟨K, hK⟩ fun _ hK' ↦ hK'.2.2.2.2

/-- Minimality of `hatKFCone F` among closed convex cones `K` with `IsKConvex K F` and
`IsKClosed K F`. -/
theorem hatKFCone_subset [TopologicalSpace E₁] {K : Set E₂} {F : E₁ → WithTop E₂}
    (hK : IsCone K) (hcl : IsClosed K) (hconv : Convex ℝ K) (hFconv : IsKConvex K F)
    (hFcl : IsKClosed K F) : hatKFCone F ⊆ K :=
  Set.sInter_subset_of_mem ⟨hK, hcl, hconv, hFconv, hFcl⟩

/-- Minimality of `hatKFCone F` for proper `F` among arbitrary cones `K` with `IsKConvex K F` and
`IsKClosed K F`. -/
theorem hatKFCone_subset_of_isProperMap [TopologicalSpace E₁] {K : Set E₂} {F : E₁ → WithTop E₂}
    (hprop : IsProperMap F) (hK : IsCone K) (hFconv : IsKConvex K F) (hFcl : IsKClosed K F) :
    hatKFCone F ⊆ K :=
  hatKFCone_subset hK (hFcl.isClosed_cone hprop) (hFconv.convex_cone hprop) hFconv hFcl

/-- `kFCone F` is always contained in `hatKFCone F`. -/
theorem kFCone_subset_hatKFCone [TopologicalSpace E₁] (F : E₁ → WithTop E₂) :
    kFCone F ⊆ hatKFCone F :=
  Set.sInter_subset_sInter fun _ ⟨hK, hcl, hconv, hFconv, _⟩ ↦ ⟨hK, hcl, hconv, hFconv⟩

end MinimalCones

end Papers.arxiv_2107_00117

end
