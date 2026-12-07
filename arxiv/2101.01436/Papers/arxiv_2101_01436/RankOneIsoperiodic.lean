module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Ygouf, "Isoperiodic Dynamics in
   Rank 1 Affine Invariant Orbifolds", arXiv:2101.01436v1, https://arxiv.org/abs/2101.01436v1, DOI:
   https://doi.org/10.1093/imrn/rnab153. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01436.Defs

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Maps.OpenQuotient

/-!
# $\mathrm{SL}_2(\mathbb{R})$-Transitivity, Leaf-Space Homeomorphism, and Rank-1 Period Charts

Formalization under standard Lean axioms of Proposition 1 and the Section 3
leaf-space homeomorphism (`line 144`) of Florent Ygouf,
*Isoperiodic dynamics in rank 1 affine invariant orbifolds*
(`isoperiodic_in_rank_1.tex`, `arXiv:2101.01436v1`):

1. **Proposition 1 from local transversality**: for any
   `IsRankOneIsoperiodicOrbifold G leaf`, connectedness and local $G$-transversality imply global
   $G$-transitivity on the set of leaves (`IsRankOneIsoperiodicOrbifold.exists_smul_mem_leaf`),
   inducing `IsRankOneIsoperiodicOrbifold.toIsTransitiveFoliation`.
2. **Quotient leaf-space homeomorphism and closed-leaf criterion**: the orbit map
   `g ↦ leafQuotientMk (g • x)` is open (`IsRankOneIsoperiodicOrbifold.isOpenMap_orbit_quotient`),
   yielding the canonical $G$-equivariant homeomorphism
   `leafSpaceHomeomorph : G ⧸ leafStabilizer ... x ≃ₜ LeafSpace leaf ...`. Discreteness of the
   leaf stabilizer in a $T_2$ group $G$ implies `T2Space (LeafSpace leaf ...)` and closedness of
   every leaf (`isClosed_leaf_of_discreteTopology_leafStabilizer`).
3. **Multi-branch rank-1 period-chart orbifolds**: for any `IsRankOnePeriodSubmanifold` (allowing
   finitely many local linear branches `V : Fin k → Submodule ℝ (Fin d → ℝ)`), explicit bilinear
   $\mathrm{SL}_2(\mathbb{R})$ transitions on the $2$-dimensional symplectic absolute-period plane
   establish `IsRankOnePeriodSubmanifold.local_transverse`,
   `IsRankOnePeriodSubmanifold.toIsRankOneIsoperiodicOrbifold`, and Proposition 1
   (`IsRankOnePeriodSubmanifold.exists_smul_mem_mIsoperiodicLeaf`). We also supply the convex
   chart criterion `isRankOnePeriodSubmanifold_of_convex_chart` and the direct multi-branch bridge
   `isRankOnePeriodSubmanifold_of_isAffineInvariantSubmanifold` from
   `Dynamics.IsAffineInvariantSubmanifold`.

## Main declarations

- `Papers.arxiv_2101_01436.IsRankOneIsoperiodicOrbifold.exists_smul_mem_leaf`,
  `Papers.arxiv_2101_01436.IsRankOneIsoperiodicOrbifold.toIsTransitiveFoliation`,
  `Papers.arxiv_2101_01436.IsRankOneIsoperiodicOrbifold.isOpenMap_orbit_quotient`,
  `Papers.arxiv_2101_01436.leafSpaceHomeomorph`,
  `Papers.arxiv_2101_01436.t2Space_leafSpace_of_discreteTopology_leafStabilizer`,
  `Papers.arxiv_2101_01436.isClosed_leaf_of_discreteTopology_leafStabilizer`.
- `Papers.arxiv_2101_01436.IsRankOnePeriodSubmanifold.local_transverse`,
  `Papers.arxiv_2101_01436.IsRankOnePeriodSubmanifold.toIsRankOneIsoperiodicOrbifold`,
  `Papers.arxiv_2101_01436.IsRankOnePeriodSubmanifold.exists_smul_mem_mIsoperiodicLeaf`,
  `Papers.arxiv_2101_01436.isRankOnePeriodSubmanifold_of_convex_chart`,
  `Papers.arxiv_2101_01436.isRankOnePeriodSubmanifold_of_isAffineInvariantSubmanifold`.

## Source correspondence

- `isoperiodic_in_rank_1.tex`:
  - Proposition 1 (`lines 66–68`):
    `IsRankOneIsoperiodicOrbifold.exists_smul_mem_leaf`,
    `IsRankOnePeriodSubmanifold.exists_smul_mem_mIsoperiodicLeaf`.
  - Section 3 leaf-space homeomorphism (`line 144`): `leafSpaceHomeomorph`,
    `t2Space_leafSpace_of_discreteTopology_leafStabilizer`,
    `isClosed_leaf_of_discreteTopology_leafStabilizer`.

## Formalization notes

None.
-/

public section

noncomputable section

open Dynamics Filter Matrix Set Topology
open scoped Dynamics Manifold MatrixGroups Pointwise

namespace Papers.arxiv_2101_01436

/-! ### 1. Transitivity, Leaf Space Homeomorphism, and Closed Leaves -/

section TransitiveFoliationTopo

variable (G : Type*) [Group G] [TopologicalSpace G] {M₁ : Type*} [TopologicalSpace M₁]
  [MulAction G M₁] (leaf : M₁ → Set M₁)

/-- **Proposition 1 for `IsRankOneIsoperiodicOrbifold`**: local
`G`-transversality and connectedness imply global `G`-transitivity on the set of leaves. -/
theorem IsRankOneIsoperiodicOrbifold.exists_smul_mem_leaf
    [hR : IsRankOneIsoperiodicOrbifold G leaf] (x y : M₁) :
    ∃ g : G, g • x ∈ leaf y := by
  let S : Set M₁ := {z : M₁ | ∃ g : G, g • x ∈ leaf z}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨g, hg⟩
    filter_upwards [hR.local_transverse z (W := univ) univ_mem] with w ⟨h, _, hhz⟩
    refine ⟨h * g, ?_⟩
    have hz_g : z ∈ leaf (g • x) := by
      have hz_self : z ∈ leaf z := hR.mem_leaf_self z
      rwa [hR.leaf_eq_of_mem hg]
    have hhz_g : h • z ∈ leaf (h • g • x) := by
      rw [hR.leaf_smul h (g • x)]
      exact ⟨z, hz_g, rfl⟩
    have hhz_eq : leaf (h • z) = leaf w := hR.leaf_eq_of_mem hhz
    have h_eq : leaf (h • g • x) = leaf (h • z) := (hR.leaf_eq_of_mem hhz_g).symm
    have h_self : (h * g) • x ∈ leaf ((h * g) • x) := hR.mem_leaf_self _
    have h_res : (h * g) • x ∈ leaf (h • g • x) := by simpa [mul_smul] using h_self
    rwa [h_eq, hhz_eq] at h_res
  have hSc_open : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    filter_upwards [hR.local_transverse z (W := univ) univ_mem] with w ⟨h, _, hhz⟩ hw
    apply hz
    obtain ⟨g, hg⟩ := hw
    refine ⟨h⁻¹ * g, ?_⟩
    have hw_g : g • x ∈ leaf (h • z) := by
      rwa [hR.leaf_eq_of_mem hhz]
    have h_inv : h⁻¹ • (g • x) ∈ (h⁻¹ • ·) '' leaf (h • z) := ⟨g • x, hw_g, rfl⟩
    rw [← hR.leaf_smul h⁻¹ (h • z), inv_smul_smul, ← mul_smul] at h_inv
    exact h_inv
  have hS_clopen : IsClopen S := ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩
  have hS_ne : S.Nonempty := ⟨x, 1, by rw [one_smul]; exact hR.mem_leaf_self x⟩
  have _ : ConnectedSpace M₁ := hR.connectedSpace
  have hS_univ : S = Set.univ := hS_clopen.eq_univ hS_ne
  have hyS : y ∈ S := by rw [hS_univ]; trivial
  exact hyS

/-- Every `IsRankOneIsoperiodicOrbifold` yields an `IsTransitiveFoliation`. -/
scoped instance (priority := 100) IsRankOneIsoperiodicOrbifold.toIsTransitiveFoliation
    [hR : IsRankOneIsoperiodicOrbifold G leaf] :
    IsTransitiveFoliation G leaf where
  continuousSMul := hR.continuousSMul
  mem_leaf_self := hR.mem_leaf_self
  leaf_eq_of_mem := hR.leaf_eq_of_mem
  leaf_smul := hR.leaf_smul
  exists_smul_mem_leaf := hR.exists_smul_mem_leaf G leaf

/-- **Openness of the orbit map `g ↦ leafQuotientMk (g • x)`** under `IsRankOneIsoperiodicOrbifold`
and `[IsTopologicalGroup G]`: for every open set `V ⊆ G`, the leaf saturation of `V • x` is open
in `M₁`. -/
theorem IsRankOneIsoperiodicOrbifold.isOpenMap_orbit_quotient
    [hR : IsRankOneIsoperiodicOrbifold G leaf] [IsTopologicalGroup G] (x : M₁) :
    IsOpenMap (fun g : G ↦
      leafQuotientMk leaf hR.mem_leaf_self hR.leaf_eq_of_mem (g • x)) := by
  intro V hV
  rw [← (isQuotientMap_leafQuotientMk leaf hR.mem_leaf_self hR.leaf_eq_of_mem).isOpen_preimage,
    isOpen_iff_mem_nhds]
  intro z hz
  simp only [mem_preimage, mem_image, leafQuotientMk_eq_iff] at hz
  obtain ⟨g₀, hg₀V, hzg₀⟩ := hz
  let W : Set G := (· * g₀) ⁻¹' V
  have hW_nhds : W ∈ 𝓝 (1 : G) :=
    (hV.preimage (continuous_id.mul continuous_const)).mem_nhds (by simpa [W] using hg₀V)
  filter_upwards [hR.local_transverse z hW_nhds] with y ⟨h, hhW, hhy⟩
  refine ⟨h * g₀, by simpa [W] using hhW, ?_⟩
  change leafQuotientMk leaf hR.mem_leaf_self hR.leaf_eq_of_mem ((h * g₀) • x) =
    leafQuotientMk leaf hR.mem_leaf_self hR.leaf_eq_of_mem y
  rw [leafQuotientMk_eq_iff]
  have hz_g₀ : z ∈ leaf (g₀ • x) := by
    have hz_self : z ∈ leaf z := hR.mem_leaf_self z
    rwa [← hR.leaf_eq_of_mem hzg₀]
  have hhz_g₀ : h • z ∈ leaf ((h * g₀) • x) := by
    rw [mul_smul, hR.leaf_smul h (g₀ • x)]
    exact ⟨z, hz_g₀, rfl⟩
  have h_eq : leaf ((h * g₀) • x) = leaf (h • z) := (hR.leaf_eq_of_mem hhz_g₀).symm
  have h_eq2 : leaf (h • z) = leaf y := hR.leaf_eq_of_mem hhy
  have hy_self : y ∈ leaf y := hR.mem_leaf_self y
  rwa [← h_eq2, ← h_eq] at hy_self

/-- **Leaf-space quotient homeomorphism (`G / Stab(F_x) ≃ₜ M₁ / F`)**: for any
`IsRankOneIsoperiodicOrbifold G leaf` with `[IsTopologicalGroup G]` and any `x : M₁`, the orbit
map induces a canonical `G`-equivariant homeomorphism
`G ⧸ leafStabilizer G leaf ... x ≃ₜ LeafSpace leaf ...`. -/
@[expose]
def leafSpaceHomeomorph [hR : IsRankOneIsoperiodicOrbifold G leaf] [IsTopologicalGroup G]
    (x : M₁) :
    G ⧸ leafStabilizer G leaf hR.mem_leaf_self hR.leaf_eq_of_mem hR.leaf_smul x ≃ₜ
      LeafSpace leaf hR.mem_leaf_self hR.leaf_eq_of_mem := by
  let _ : ContinuousSMul G M₁ := hR.continuousSMul
  let π : M₁ → LeafSpace leaf hR.mem_leaf_self hR.leaf_eq_of_mem :=
    leafQuotientMk leaf hR.mem_leaf_self hR.leaf_eq_of_mem
  let φ : G → LeafSpace leaf hR.mem_leaf_self hR.leaf_eq_of_mem := fun g ↦ π (g • x)
  have hφ_cont : Continuous φ :=
    (continuous_leafQuotientMk leaf hR.mem_leaf_self hR.leaf_eq_of_mem).comp
      (continuous_id.smul continuous_const)
  have hφ_open : IsOpenMap φ := hR.isOpenMap_orbit_quotient G leaf x
  have hφ_surj : Function.Surjective φ := fun q ↦ Quotient.inductionOn' q fun y ↦ by
    obtain ⟨g, hg⟩ := hR.exists_smul_mem_leaf G leaf x y
    refine ⟨g, (leafQuotientMk_eq_iff leaf hR.mem_leaf_self hR.leaf_eq_of_mem).mpr ?_⟩
    have h_self : y ∈ leaf y := hR.mem_leaf_self y
    rwa [← hR.leaf_eq_of_mem hg] at h_self
  let Γ := leafStabilizer G leaf hR.mem_leaf_self hR.leaf_eq_of_mem hR.leaf_smul x
  have hwel : ∀ g₁ g₂ : G, QuotientGroup.leftRel Γ g₁ g₂ → φ g₁ = φ g₂ := fun g₁ g₂ hrel ↦ by
    rw [QuotientGroup.leftRel_apply] at hrel
    have hmem : (g₁⁻¹ * g₂) • x ∈ leaf x :=
      (mem_leafStabilizer_iff G leaf hR.mem_leaf_self hR.leaf_eq_of_mem hR.leaf_smul x
        (g₁⁻¹ * g₂)).mp hrel
    have h_eq : g₂ • x ∈ leaf (g₁ • x) := by
      have h1 : g₁ • ((g₁⁻¹ * g₂) • x) ∈ (g₁ • ·) '' leaf x := ⟨_, hmem, rfl⟩
      rw [← hR.leaf_smul g₁ x, ← mul_smul, mul_inv_cancel_left] at h1
      exact h1
    exact (leafQuotientMk_eq_iff leaf hR.mem_leaf_self hR.leaf_eq_of_mem).mpr h_eq
  let f : G ⧸ Γ → LeafSpace leaf hR.mem_leaf_self hR.leaf_eq_of_mem := Quotient.lift φ hwel
  have hf_inj : Function.Injective f := fun q₁ q₂ hq ↦
    Quotient.inductionOn₂' q₁ q₂ (fun g₁ g₂ h ↦ by
      rw [QuotientGroup.eq]
      rw [mem_leafStabilizer_iff]
      have h1 : g₂ • x ∈ leaf (g₁ • x) :=
        (leafQuotientMk_eq_iff leaf hR.mem_leaf_self hR.leaf_eq_of_mem).mp h
      have h2 : g₁⁻¹ • (g₂ • x) ∈ (g₁⁻¹ • ·) '' leaf (g₁ • x) := ⟨g₂ • x, h1, rfl⟩
      rw [← hR.leaf_smul g₁⁻¹ (g₁ • x), inv_smul_smul, ← mul_smul] at h2
      exact h2) hq
  have hf_surj : Function.Surjective f := fun q ↦ by
    obtain ⟨g, rfl⟩ := hφ_surj q
    exact ⟨QuotientGroup.mk g, rfl⟩
  have hf_cont : Continuous f := hφ_cont.quotient_lift hwel
  have hf_open : IsOpenMap f :=
    IsOpenMap.of_comp QuotientGroup.continuous_mk QuotientGroup.mk_surjective hφ_open
  exact (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩).toHomeomorphOfContinuousOpen hf_cont hf_open

/-- Evaluation of `leafSpaceHomeomorph` on a coset `QuotientGroup.mk g`. -/
@[simp, grind =] theorem leafSpaceHomeomorph_mk [hR : IsRankOneIsoperiodicOrbifold G leaf]
    [IsTopologicalGroup G] (x : M₁) (g : G) :
    leafSpaceHomeomorph G leaf x (QuotientGroup.mk g) =
      leafQuotientMk leaf hR.mem_leaf_self hR.leaf_eq_of_mem (g • x) := rfl

/-- `G`-equivariance of `leafSpaceHomeomorph`. -/
theorem leafSpaceHomeomorph_smul [hR : IsRankOneIsoperiodicOrbifold G leaf]
    [IsTopologicalGroup G] (x : M₁) (g : G)
    (q : G ⧸ leafStabilizer G leaf hR.mem_leaf_self hR.leaf_eq_of_mem hR.leaf_smul x) :
    let _ := leafSpaceMulAction G leaf hR.mem_leaf_self hR.leaf_eq_of_mem hR.leaf_smul
    leafSpaceHomeomorph G leaf x (g • q) = g • leafSpaceHomeomorph G leaf x q := by
  let instAct := leafSpaceMulAction G leaf hR.mem_leaf_self hR.leaf_eq_of_mem hR.leaf_smul
  induction q using QuotientGroup.induction_on with
  | H h =>
    have hleft : leafSpaceHomeomorph G leaf x (g • QuotientGroup.mk h) =
        leafQuotientMk leaf hR.mem_leaf_self hR.leaf_eq_of_mem ((g * h) • x) := rfl
    have hright : instAct.smul g (leafSpaceHomeomorph G leaf x (QuotientGroup.mk h)) =
        leafQuotientMk leaf hR.mem_leaf_self hR.leaf_eq_of_mem (g • h • x) := rfl
    change leafSpaceHomeomorph G leaf x (g • QuotientGroup.mk h) =
      instAct.smul g (leafSpaceHomeomorph G leaf x (QuotientGroup.mk h))
    rw [hleft, hright, mul_smul]

/-- **Section 3 Hausdorffness & Closed-Leaf Criterion**: if the leaf stabilizer at some `x : M₁`
is discrete in a $T_2$ topological group `G`, then `LeafSpace leaf` is Hausdorff (`T2Space`). -/
theorem t2Space_leafSpace_of_discreteTopology_leafStabilizer
    [hR : IsRankOneIsoperiodicOrbifold G leaf] [IsTopologicalGroup G] [T2Space G] {x : M₁}
    (hdisc : DiscreteTopology
      (leafStabilizer G leaf hR.mem_leaf_self hR.leaf_eq_of_mem hR.leaf_smul x)) :
    T2Space (LeafSpace leaf hR.mem_leaf_self hR.leaf_eq_of_mem) := by
  have _ : IsClosed
      ((leafStabilizer G leaf hR.mem_leaf_self hR.leaf_eq_of_mem hR.leaf_smul x : Subgroup G) :
        Set G) :=
    Subgroup.isClosed_of_discreteTopology
  have _ : T2Space
      (G ⧸ leafStabilizer G leaf hR.mem_leaf_self hR.leaf_eq_of_mem hR.leaf_smul x) :=
    QuotientGroup.instT2Space
  exact (leafSpaceHomeomorph G leaf x).symm.isEmbedding.t2Space

/-- When the leaf stabilizer at `x` is discrete in a $T_2$ topological group `G`, every leaf
`leaf y` (`y : M₁`) is closed in `M₁`. -/
theorem isClosed_leaf_of_discreteTopology_leafStabilizer
    [hR : IsRankOneIsoperiodicOrbifold G leaf] [IsTopologicalGroup G] [T2Space G] {x : M₁}
    (hdisc : DiscreteTopology
      (leafStabilizer G leaf hR.mem_leaf_self hR.leaf_eq_of_mem hR.leaf_smul x))
    (y : M₁) : IsClosed (leaf y) := by
  have _ : T2Space (LeafSpace leaf hR.mem_leaf_self hR.leaf_eq_of_mem) :=
    t2Space_leafSpace_of_discreteTopology_leafStabilizer G leaf hdisc
  rw [← preimage_leafQuotientMk_singleton leaf hR.mem_leaf_self hR.leaf_eq_of_mem y]
  exact isClosed_singleton.preimage
    (continuous_leafQuotientMk leaf hR.mem_leaf_self hR.leaf_eq_of_mem)

end TransitiveFoliationTopo

/-! ### 2. Multi-Branch Rank-1 Period Charts and Proof of Proposition 1 -/

section RankOnePeriodSubmanifold

private lemma eq_symplectic_comb_of_finrank_eq_two {g : ℕ} {W : Submodule ℝ (Fin (2 * g) → ℝ)}
    (hdim : Module.finrank ℝ W = 2) {u w : Fin (2 * g) → ℝ} (hu : u ∈ W) (hw : w ∈ W)
    (huw : stdSymplecticForm g u w = 1) {p : Fin (2 * g) → ℝ} (hp : p ∈ W) :
    p = stdSymplecticForm g p w • u + stdSymplecticForm g u p • w := by
  let φ : W →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![stdSymplecticForm g v.1 w, stdSymplecticForm g u v.1]
      map_add' := fun v₁ v₂ ↦ by
        ext i; fin_cases i
        · exact (stdSymplecticForm g).add_left v₁.1 v₂.1 w
        · exact (stdSymplecticForm g).add_right u v₁.1 v₂.1
      map_smul' := fun c v ↦ by
        ext i; fin_cases i
        · exact (stdSymplecticForm g).smul_left c v.1 w
        · exact (stdSymplecticForm g).smul_right c u v.1 }
  have hφ_surj : Function.Surjective φ := fun c ↦ by
    refine ⟨⟨c 0 • u + c 1 • w, W.add_mem (W.smul_mem _ hu) (W.smul_mem _ hw)⟩, ?_⟩
    ext i; fin_cases i
    · change stdSymplecticForm g (c 0 • u + c 1 • w) w = c 0
      rw [(stdSymplecticForm g).add_left, (stdSymplecticForm g).smul_left,
        (stdSymplecticForm g).smul_left, stdSymplecticForm_isAlt g w, huw]
      ring
    · change stdSymplecticForm g u (c 0 • u + c 1 • w) = c 1
      rw [(stdSymplecticForm g).add_right, (stdSymplecticForm g).smul_right,
        (stdSymplecticForm g).smul_right, stdSymplecticForm_isAlt g u, huw]
      ring
  have hφ_inj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hdim.trans (Module.finrank_fin_fun ℝ).symm)).mpr hφ_surj
  let lhs : W := ⟨p, hp⟩
  let rhs : W := ⟨stdSymplecticForm g p w • u + stdSymplecticForm g u p • w,
    W.add_mem (W.smul_mem _ hu) (W.smul_mem _ hw)⟩
  have hφ_eq : φ lhs = φ rhs := by
    ext i; fin_cases i
    · change stdSymplecticForm g p w =
        stdSymplecticForm g (stdSymplecticForm g p w • u + stdSymplecticForm g u p • w) w
      rw [(stdSymplecticForm g).add_left, (stdSymplecticForm g).smul_left,
        (stdSymplecticForm g).smul_left, stdSymplecticForm_isAlt g w, huw]
      ring
    · change stdSymplecticForm g u p =
        stdSymplecticForm g u (stdSymplecticForm g p w • u + stdSymplecticForm g u p • w)
      rw [(stdSymplecticForm g).add_right, (stdSymplecticForm g).smul_right,
        (stdSymplecticForm g).smul_right, stdSymplecticForm_isAlt g u, huw]
      ring
  exact congrArg Subtype.val (hφ_inj hφ_eq)

private def symplecticTransSL2 {g : ℕ} {W : Submodule ℝ (Fin (2 * g) → ℝ)}
    (hdim : Module.finrank ℝ W = 2) {u₀ w₀ u₁ w₁ : Fin (2 * g) → ℝ}
    (hu₀ : u₀ ∈ W) (hw₀ : w₀ ∈ W) (huw₀ : stdSymplecticForm g u₀ w₀ = 1)
    (hu₁ : u₁ ∈ W) (hw₁ : w₁ ∈ W) (huw₁ : stdSymplecticForm g u₁ w₁ = 1) : SL(2, ℝ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then stdSymplecticForm g u₁ w₀ else stdSymplecticForm g u₀ u₁)
    else (if j = 0 then stdSymplecticForm g w₁ w₀ else stdSymplecticForm g u₀ w₁),
   by
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then stdSymplecticForm g u₁ w₀ else stdSymplecticForm g u₀ u₁)
      else (if j = 0 then stdSymplecticForm g w₁ w₀ else stdSymplecticForm g u₀ w₁)
    have hu₁_eq : u₁ = B 0 0 • u₀ + B 0 1 • w₀ := by
      simpa [B] using eq_symplectic_comb_of_finrank_eq_two hdim hu₀ hw₀ huw₀ hu₁
    have hw₁_eq : w₁ = B 1 0 • u₀ + B 1 1 • w₀ := by
      simpa [B] using eq_symplectic_comb_of_finrank_eq_two hdim hu₀ hw₀ huw₀ hw₁
    have hprod : prodMatTwoRealAct (Fin (2 * g) → ℝ) B (u₀, w₀) = (u₁, w₁) := by
      ext i
      · exact congrFun hu₁_eq.symm i
      · exact congrFun hw₁_eq.symm i
    have harea := stdSymplecticForm_prodMatTwoRealAct g B u₀ w₀
    rw [hprod, huw₀, huw₁, mul_one] at harea
    exact harea.symm⟩

private lemma symplecticTransSL2_act {g : ℕ} {W : Submodule ℝ (Fin (2 * g) → ℝ)}
    (hdim : Module.finrank ℝ W = 2) {u₀ w₀ u₁ w₁ : Fin (2 * g) → ℝ}
    (hu₀ : u₀ ∈ W) (hw₀ : w₀ ∈ W) (huw₀ : stdSymplecticForm g u₀ w₀ = 1)
    (hu₁ : u₁ ∈ W) (hw₁ : w₁ ∈ W) (huw₁ : stdSymplecticForm g u₁ w₁ = 1) :
    prodMatTwoRealAct (Fin (2 * g) → ℝ)
        (symplecticTransSL2 hdim hu₀ hw₀ huw₀ hu₁ hw₁ huw₁).1 (u₀, w₀) = (u₁, w₁) := by
  ext i
  · exact congrFun (eq_symplectic_comb_of_finrank_eq_two hdim hu₀ hw₀ huw₀ hu₁).symm i
  · exact congrFun (eq_symplectic_comb_of_finrank_eq_two hdim hu₀ hw₀ huw₀ hw₁).symm i

private lemma prodMatTwoRealAct_mem_complexifiedSubspace {d : ℕ}
    (V : Submodule ℝ (Fin d → ℝ)) (B : Matrix (Fin 2) (Fin 2) ℝ) {p : PeriodSpace d}
    (hp : p ∈ complexifiedSubspace V) :
    prodMatTwoRealAct (Fin d → ℝ) B p ∈ complexifiedSubspace V :=
  ⟨V.add_mem (V.smul_mem _ hp.1) (V.smul_mem _ hp.2),
    V.add_mem (V.smul_mem _ hp.1) (V.smul_mem _ hp.2)⟩

/-- Local rank-$1$ chart transversality (including multi-branch self-intersection points): for any
`IsRankOnePeriodSubmanifold`, every `z : M` and neighborhood `W` of `1` in `SL(2, ℝ)`, all
sufficiently close `y : M` admit `h ∈ W` with `h • z ∈ mIsoperiodicLeaf F M y`. -/
theorem IsRankOnePeriodSubmanifold.local_transverse {g d : ℕ} {hgd : 2 * g ≤ d} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X]
    [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hpm : IsIntegralPeriodManifold d X A]
    {F : unitAreaLocus A → Set (unitAreaLocus A)} {M : Set (unitAreaLocus A)}
    [hRO : IsRankOnePeriodSubmanifold g d hgd A F M] :
    let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
      unitAreaSpecialLinearAct A (IsIntegralPeriodManifold.area_sl2_invariant (d := d) (A := A))
    let _ : MulAction SL(2, ℝ) M :=
      { smul := fun B y ↦ ⟨B • y.1, hRO.sl2_invariant_M B y.1 y.2⟩
        one_smul := fun y ↦ Subtype.ext (one_smul _ y.1)
        mul_smul := fun B₁ B₂ y ↦ Subtype.ext (mul_smul B₁ B₂ y.1) }
    ∀ (z : M) {W : Set SL(2, ℝ)}, W ∈ 𝓝 (1 : SL(2, ℝ)) →
      ∀ᶠ y in 𝓝 z, ∃ h ∈ W, h • z ∈ mIsoperiodicLeaf F M y := by
  let instUL : MulAction SL(2, ℝ) (unitAreaLocus A) :=
    unitAreaSpecialLinearAct A (IsIntegralPeriodManifold.area_sl2_invariant (d := d) (A := A))
  let instM : MulAction SL(2, ℝ) M :=
    { smul := fun B y ↦ ⟨instUL.smul B y.1, hRO.sl2_invariant_M B y.1 y.2⟩
      one_smul := fun y ↦ Subtype.ext (instUL.one_smul y.1)
      mul_smul := fun B₁ B₂ y ↦ Subtype.ext (instUL.mul_smul B₁ B₂ y.1) }
  exact fun z W hW ↦ by
    classical
    obtain ⟨e, k, V, U, he_atlas, _, hU_open, hzU, hU_src, hV_dim, hM_chart, hsymp, hrel_leaf⟩ :=
      hRO.local_rankOne_chart z
    have _ : ContinuousSMul SL(2, ℝ) X := hpm.continuousSMul_sl2
    let U' : Set X := U ∩ ⋂ j : Fin k,
      if e z.1.1 ∈ complexifiedSubspace (V j) then Set.univ
      else e.source ∩ e ⁻¹' (complexifiedSubspace (V j) : Set (PeriodSpace d))ᶜ
    have hU'_open : IsOpen U' := by
      refine hU_open.inter (isOpen_iInter_of_finite fun j ↦ ?_)
      split_ifs
      · exact isOpen_univ
      · exact e.continuousOn.isOpen_inter_preimage e.open_source
          (Submodule.isClosed_of_finiteDimensional (complexifiedSubspace (V j))).isOpen_compl
    have hzU' : z.1.1 ∈ U' := by
      refine ⟨hzU, mem_iInter.mpr fun j ↦ ?_⟩
      split_ifs with hj
      · trivial
      · exact ⟨hU_src hzU, hj⟩
    have hU'U : U' ⊆ U := inter_subset_left
    have hbranch : ∀ y : M, y.1.1 ∈ U' →
        ∃ j : Fin k, e z.1.1 ∈ complexifiedSubspace (V j) ∧
          e y.1.1 ∈ complexifiedSubspace (V j) := fun y hyU' ↦ by
      obtain ⟨j, hy_Vj⟩ := (hM_chart y.1 (hU'U hyU')).mp y.2
      have hz_Vj : e z.1.1 ∈ complexifiedSubspace (V j) := by
        by_contra hnot
        have hmem := mem_iInter.mp hyU'.2 j
        simp only [hnot, ↓reduceIte] at hmem
        exact hmem.2 hy_Vj
      exact ⟨j, hz_Vj, hy_Vj⟩
    let O : Set SL(2, ℝ) := W ∩ {B : SL(2, ℝ) | B • z.1.1 ∈ e.source ∧
        e (B • z.1.1) = prodMatTwoRealAct (Fin d → ℝ) B.1 (e z.1.1)} ∩
        {B : SL(2, ℝ) | B • z.1.1 ∈ U}
    have hW_tot : O ∈ 𝓝 (1 : SL(2, ℝ)) := by
      refine Filter.inter_mem (Filter.inter_mem hW ?_) ?_
      · exact hpm.local_sl2_linear e he_atlas z.1.1 (hU_src hzU)
      · exact (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
          (hU_open.mem_nhds (by simpa using hzU))
    let u₀ := absPeriodLinearProj hgd (e z.1.1).1
    let w₀ := absPeriodLinearProj hgd (e z.1.1).2
    have huw₀ : stdSymplecticForm g u₀ w₀ = 1 := hsymp z hzU
    let transMat : PeriodSpace (2 * g) → Matrix (Fin 2) (Fin 2) ℝ := fun p ↦
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then stdSymplecticForm g p.1 w₀ else stdSymplecticForm g u₀ p.1)
        else (if j = 0 then stdSymplecticForm g p.2 w₀ else stdSymplecticForm g u₀ p.2)
    have htrans_cont : Continuous transMat := continuous_matrix fun i j ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [transMat]
      · exact (continuous_stdSymplecticForm g).comp (continuous_fst.prodMk continuous_const)
      · exact (continuous_stdSymplecticForm g).comp (continuous_const.prodMk continuous_fst)
      · exact (continuous_stdSymplecticForm g).comp (continuous_snd.prodMk continuous_const)
      · exact (continuous_stdSymplecticForm g).comp (continuous_const.prodMk continuous_snd)
    have htrans_z : transMat (absPeriodProj hgd (e z.1.1)) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> dsimp [transMat, u₀, w₀]
      · exact huw₀
      · exact stdSymplecticForm_isAlt g u₀
      · exact stdSymplecticForm_isAlt g w₀
      · exact huw₀
    have he_cont : ContinuousAt e z.1.1 := e.continuousAt (hU_src hzU)
    have hcoe_cont : Continuous (fun y : M ↦ y.1.1) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hmap_cont : ContinuousAt (fun y : M ↦ transMat (absPeriodProj hgd (e y.1.1))) z :=
      ((htrans_cont.comp (continuous_absPeriodProj hgd)).continuousAt).comp
        (ContinuousAt.comp (g := e) (f := fun y : M ↦ y.1.1) he_cont hcoe_cont.continuousAt)
    have hU'_nhds : {y : M | y.1.1 ∈ U'} ∈ 𝓝 z :=
      hcoe_cont.continuousAt.preimage_mem_nhds (hU'_open.mem_nhds hzU')
    have hW_pre : {y : M | ∃ h : SL(2, ℝ), h.1 = transMat (absPeriodProj hgd (e y.1.1)) ∧
        h ∈ O} ∈ 𝓝 z := by
      have hInd : Topology.IsInducing (Subtype.val : SL(2, ℝ) → Matrix (Fin 2) (Fin 2) ℝ) := ⟨rfl⟩
      obtain ⟨U_sl, hU_sl_open, hU_sl_eq⟩ :=
        hInd.isOpen_iff.mp (isOpen_interior : IsOpen (interior O))
      have h1_int : (1 : SL(2, ℝ)) ∈ interior O := mem_interior_iff_mem_nhds.mpr hW_tot
      have h1_U : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ U_sl := by
        have hmem : (1 : SL(2, ℝ)) ∈ Subtype.val ⁻¹' U_sl := by rw [hU_sl_eq]; exact h1_int
        exact hmem
      have hpre_nhds : (fun y : M ↦ transMat (absPeriodProj hgd (e y.1.1))) ⁻¹' U_sl ∈ 𝓝 z :=
        hmap_cont.preimage_mem_nhds (hU_sl_open.mem_nhds (by simpa [htrans_z] using h1_U))
      filter_upwards [hU'_nhds, hpre_nhds] with y hyU' hyUsl
      obtain ⟨j, hz_Vj, hy_Vj⟩ := hbranch y hyU'
      let h := symplecticTransSL2 (hV_dim j)
        (Submodule.mem_map_of_mem hz_Vj.1) (Submodule.mem_map_of_mem hz_Vj.2) huw₀
        (Submodule.mem_map_of_mem hy_Vj.1) (Submodule.mem_map_of_mem hy_Vj.2)
        (hsymp y (hU'U hyU'))
      have hh_eq : h.1 = transMat (absPeriodProj hgd (e y.1.1)) := rfl
      have hh_int : h ∈ interior O := by
        have hmem : h ∈ Subtype.val ⁻¹' U_sl := by change h.1 ∈ U_sl; rw [hh_eq]; exact hyUsl
        rwa [hU_sl_eq] at hmem
      exact ⟨h, hh_eq, interior_subset hh_int⟩
    filter_upwards [hU'_nhds, hW_pre] with y hyU' ⟨h, hh_eq, ⟨⟨hhW, _, hhe⟩, hhU⟩⟩
    obtain ⟨j, hz_Vj, hy_Vj⟩ := hbranch y hyU'
    refine ⟨h, hhW, ?_⟩
    have habs_eq : absPeriodProj hgd (e (instM.smul h z).1.1) = absPeriodProj hgd (e y.1.1) := by
      change absPeriodProj hgd (e (h • z.1.1)) = absPeriodProj hgd (e y.1.1)
      rw [hhe, absPeriodProj_prodMatTwoRealAct]
      have hact := symplecticTransSL2_act (hV_dim j)
        (Submodule.mem_map_of_mem hz_Vj.1) (Submodule.mem_map_of_mem hz_Vj.2) huw₀
        (Submodule.mem_map_of_mem hy_Vj.1) (Submodule.mem_map_of_mem hy_Vj.2)
        (hsymp y (hU'U hyU'))
      have hh_sub : h = symplecticTransSL2 (hV_dim j)
          (Submodule.mem_map_of_mem hz_Vj.1) (Submodule.mem_map_of_mem hz_Vj.2) huw₀
          (Submodule.mem_map_of_mem hy_Vj.1) (Submodule.mem_map_of_mem hy_Vj.2)
          (hsymp y (hU'U hyU')) := Subtype.ext hh_eq
      rw [hh_sub]
      exact hact
    have hhz_Vj : e (instM.smul h z).1.1 ∈ complexifiedSubspace (V j) := by
      change e (h • z.1.1) ∈ complexifiedSubspace (V j)
      rw [hhe]
      exact prodMatTwoRealAct_mem_complexifiedSubspace (V j) h.1 hz_Vj
    exact (mem_mIsoperiodicLeaf_comm hRO.mem_F_self hRO.F_eq_of_mem).mp
      (hrel_leaf (instM.smul h z) y hhU (hU'U hyU') ⟨j, hhz_Vj, hy_Vj⟩ habs_eq)

/-- Every `IsRankOnePeriodSubmanifold` yields an `IsRankOneIsoperiodicOrbifold` on `M` with
`SL(2, ℝ)`-action `unitAreaSpecialLinearAct` and foliation `mIsoperiodicLeaf F M`. -/
theorem IsRankOnePeriodSubmanifold.toIsRankOneIsoperiodicOrbifold {g d : ℕ} {hgd : 2 * g ≤ d}
    {X : Type*} [TopologicalSpace X] [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X]
    [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hpm : IsIntegralPeriodManifold d X A]
    {F : unitAreaLocus A → Set (unitAreaLocus A)} {M : Set (unitAreaLocus A)}
    [hRO : IsRankOnePeriodSubmanifold g d hgd A F M] :
    let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
      unitAreaSpecialLinearAct A (IsIntegralPeriodManifold.area_sl2_invariant (d := d) (A := A))
    let _ : MulAction SL(2, ℝ) M :=
      { smul := fun B y ↦ ⟨B • y.1, hRO.sl2_invariant_M B y.1 y.2⟩
        one_smul := fun y ↦ Subtype.ext (one_smul _ y.1)
        mul_smul := fun B₁ B₂ y ↦ Subtype.ext (mul_smul B₁ B₂ y.1) }
    IsRankOneIsoperiodicOrbifold SL(2, ℝ) (mIsoperiodicLeaf F M) := by
  let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
    unitAreaSpecialLinearAct A (IsIntegralPeriodManifold.area_sl2_invariant (d := d) (A := A))
  let _ : MulAction SL(2, ℝ) M :=
    { smul := fun B y ↦ ⟨B • y.1, hRO.sl2_invariant_M B y.1 y.2⟩
      one_smul := fun y ↦ Subtype.ext (one_smul _ y.1)
      mul_smul := fun B₁ B₂ y ↦ Subtype.ext (mul_smul B₁ B₂ y.1) }
  have _ : ContinuousSMul SL(2, ℝ) X := hpm.continuousSMul_sl2
  have _ : ContinuousSMul SL(2, ℝ) (unitAreaLocus A) :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have _ : ContinuousSMul SL(2, ℝ) M :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  refine
    { connectedSpace := isConnected_iff_connectedSpace.mp hRO.isConnected_M
      continuousSMul := inferInstance
      mem_leaf_self := mem_mIsoperiodicLeaf_self (fun y _ ↦ hRO.mem_F_self y)
      leaf_eq_of_mem := mIsoperiodicLeaf_eq_of_mem hRO.F_eq_of_mem
      leaf_smul := mIsoperiodicLeaf_smul hRO.F_sl2_equivariant M
        (fun B a ha ↦ hRO.sl2_invariant_M B a ha)
      local_transverse := hRO.local_transverse }

/-- **Proposition 1 (full multi-branch period-chart version)**: for any
rank-$1$ affine invariant period submanifold / orbifold `(M, F)`, $\mathrm{SL}_2(\mathbb{R})$
acts transitively on the set of $\mathcal{M}$-isoperiodic leaves `mIsoperiodicLeaf F M`. -/
theorem IsRankOnePeriodSubmanifold.exists_smul_mem_mIsoperiodicLeaf {g d : ℕ} {hgd : 2 * g ≤ d}
    {X : Type*} [TopologicalSpace X] [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X]
    [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [IsIntegralPeriodManifold d X A]
    {F : unitAreaLocus A → Set (unitAreaLocus A)} {M : Set (unitAreaLocus A)}
    [hRO : IsRankOnePeriodSubmanifold g d hgd A F M] (x y : M) :
    let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
      unitAreaSpecialLinearAct A (IsIntegralPeriodManifold.area_sl2_invariant (d := d) (A := A))
    let _ : MulAction SL(2, ℝ) M :=
      { smul := fun B z ↦ ⟨B • z.1, hRO.sl2_invariant_M B z.1 z.2⟩
        one_smul := fun z ↦ Subtype.ext (one_smul _ z.1)
        mul_smul := fun B₁ B₂ z ↦ Subtype.ext (mul_smul B₁ B₂ z.1) }
    ∃ B : SL(2, ℝ), B • x ∈ mIsoperiodicLeaf F M y := by
  let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
    unitAreaSpecialLinearAct A (IsIntegralPeriodManifold.area_sl2_invariant (d := d) (A := A))
  let _ : MulAction SL(2, ℝ) M :=
    { smul := fun B z ↦ ⟨B • z.1, hRO.sl2_invariant_M B z.1 z.2⟩
      one_smul := fun z ↦ Subtype.ext (one_smul _ z.1)
      mul_smul := fun B₁ B₂ z ↦ Subtype.ext (mul_smul B₁ B₂ z.1) }
  have _ := hRO.toIsRankOneIsoperiodicOrbifold
  exact IsRankOneIsoperiodicOrbifold.exists_smul_mem_leaf SL(2, ℝ) (mIsoperiodicLeaf F M) x y

/-- **Convex multi-branch relative-fiber criterion for `IsRankOnePeriodSubmanifold`**: whenever
`M ⊆ unitAreaLocus A` is connected, closed, $\mathrm{SL}_2(\mathbb{R})$-invariant, and at each
`x ∈ M` has a period chart `e` with `U ⊆ e.source` whose image `e '' U` is convex and on which
`A y` equals
`stdSymplecticForm g (absPeriodLinearProj hgd (e y).1) (absPeriodLinearProj hgd (e y).2)`
and `M` is cut out by `⋃ j : Fin k, complexifiedSubspace (V j)` with every branch projecting to
a `2`-dimensional real plane, `(M, F)` is an `IsRankOnePeriodSubmanifold`. -/
theorem isRankOnePeriodSubmanifold_of_convex_chart {g d : ℕ} {hgd : 2 * g ≤ d} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X]
    [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [IsIntegralPeriodManifold d X A]
    {F : unitAreaLocus A → Set (unitAreaLocus A)} {M : Set (unitAreaLocus A)}
    (hconn : IsConnected M) (hclosed : IsClosed M)
    (hinv :
      let _ := unitAreaSpecialLinearAct A
        (IsIntegralPeriodManifold.area_sl2_invariant (d := d) (A := A))
      ∀ (B : SL(2, ℝ)) (x : unitAreaLocus A), x ∈ M → B • x ∈ M)
    (hFself : ∀ x : unitAreaLocus A, x ∈ F x)
    (hFeq : ∀ {x y : unitAreaLocus A}, y ∈ F x → F y = F x)
    (hFsl2 :
      let _ := unitAreaSpecialLinearAct A
        (IsIntegralPeriodManifold.area_sl2_invariant (d := d) (A := A))
      ∀ (B : SL(2, ℝ)) (x : unitAreaLocus A), F (B • x) = (B • ·) '' F x)
    (hF_abs : ∀ (e : OpenPartialHomeomorph X (PeriodSpace d)) {y₁ y₂ : unitAreaLocus A},
      e ∈ atlas (PeriodSpace d) X → y₁.1 ∈ e.source → y₂.1 ∈ e.source →
      absPeriodProj hgd (e y₁.1) = absPeriodProj hgd (e y₂.1) → y₂ ∈ F y₁)
    (hcharts : ∀ x : M,
      ∃ (e : OpenPartialHomeomorph X (PeriodSpace d)) (k : ℕ)
        (V : Fin k → Submodule ℝ (Fin d → ℝ)) (U : Set X),
        e ∈ atlas (PeriodSpace d) X ∧ 0 < k ∧ IsOpen U ∧ x.1.1 ∈ U ∧ U ⊆ e.source ∧
        Convex ℝ (e '' U) ∧
        (∀ j : Fin k, Module.finrank ℝ ((V j).map (absPeriodLinearProj hgd)) = 2) ∧
        (∀ y : unitAreaLocus A, y.1 ∈ U →
          (y ∈ M ↔ ∃ j : Fin k, e y.1 ∈ complexifiedSubspace (V j))) ∧
        (∀ y ∈ U,
          A y = stdSymplecticForm g (absPeriodLinearProj hgd (e y).1)
            (absPeriodLinearProj hgd (e y).2))) :
    IsRankOnePeriodSubmanifold g d hgd A F M where
  isConnected_M := hconn
  isClosed_M := hclosed
  sl2_invariant_M := hinv
  mem_F_self := hFself
  F_eq_of_mem := hFeq
  F_sl2_equivariant := hFsl2
  local_rankOne_chart := fun x ↦ by
    obtain ⟨e, k, V, U, he, hk, hUo, hxU, hUsrc, hconv, hdim, hM_chart, hA_eq⟩ := hcharts x
    refine ⟨e, k, V, U, he, hk, hUo, hxU, hUsrc, hdim, hM_chart, fun y hyU ↦ ?_,
      fun y₁ y₂ hy₁U hy₂U ⟨j, hy₁_Vj, hy₂_Vj⟩ habs ↦ ?_⟩
    · rw [← hA_eq y.1.1 hyU, y.1.2]
    · let z₁ : PeriodSpace d := e y₁.1.1
      let z₂ : PeriodSpace d := e y₂.1.1
      let seg : ℝ → PeriodSpace d := fun t ↦ (1 - t) • z₁ + t • z₂
      have hseg_U : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ e '' U := fun t ht ↦
        hconv ⟨y₁.1.1, hy₁U, rfl⟩ ⟨y₂.1.1, hy₂U, rfl⟩ (sub_nonneg.mpr ht.2) ht.1
          (sub_add_cancel 1 t)
      have hseg_abs : ∀ t : ℝ, absPeriodProj hgd (seg t) = absPeriodProj hgd z₁ := fun t ↦ by
        dsimp only [seg]
        rw [absPeriodProj_add, absPeriodProj_smul, absPeriodProj_smul, habs, ← add_smul,
          sub_add_cancel, one_smul]
      have hseg_V : ∀ t : ℝ, seg t ∈ complexifiedSubspace (V j) := fun t ↦
        (complexifiedSubspace (V j)).add_mem
          ((complexifiedSubspace (V j)).smul_mem _ hy₁_Vj)
          ((complexifiedSubspace (V j)).smul_mem _ hy₂_Vj)
      have hseg_A : ∀ t ∈ Icc (0 : ℝ) 1, e.symm (seg t) ∈ U ∧ A (e.symm (seg t)) = 1 :=
        fun t ht ↦ by
          obtain ⟨u, huU, hu_eq⟩ := hseg_U t ht
          have hu_symm : e.symm (seg t) = u := by rw [← hu_eq, e.left_inv (hUsrc huU)]
          rw [hu_symm]
          refine ⟨huU, ?_⟩
          rw [hA_eq u huU]
          change stdSymplecticForm g (absPeriodProj hgd (e u)).1 (absPeriodProj hgd (e u)).2 = 1
          rw [hu_eq, hseg_abs t]
          change stdSymplecticForm g (absPeriodLinearProj hgd (e y₁.1.1).1)
            (absPeriodLinearProj hgd (e y₁.1.1).2) = 1
          rw [← hA_eq y₁.1.1 hy₁U, y₁.1.2]
      let γ : unitInterval → M := fun t ↦
        ⟨⟨e.symm (seg t.1), (hseg_A t.1 t.2).2⟩,
          (hM_chart ⟨e.symm (seg t.1), (hseg_A t.1 t.2).2⟩ (hseg_A t.1 t.2).1).mpr (by
            have hu_target : seg t.1 ∈ e.target := by
              obtain ⟨u, huU, hu_eq⟩ := hseg_U t.1 t.2
              rw [← hu_eq]; exact e.map_source (hUsrc huU)
            rw [e.right_inv hu_target]
            exact ⟨j, hseg_V t.1⟩)⟩
      have hγ_cont : Continuous γ := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        have hseg_cont : Continuous (fun t : unitInterval ↦ seg t.1) :=
          ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const)
        exact e.continuousOn_symm.comp_continuous hseg_cont fun t ↦ by
          obtain ⟨u, huU, hu_eq⟩ := hseg_U t.1 t.2
          rw [← hu_eq]; exact e.map_source (hUsrc huU)
      have hγ_mem : ∀ t : unitInterval, γ t ∈ (Subtype.val : M → unitAreaLocus A) ⁻¹' F y₁.1 :=
        fun t ↦ by
          refine hF_abs e he (hUsrc hy₁U) (hUsrc (hseg_A t.1 t.2).1) ?_
          have hu_target : seg t.1 ∈ e.target := by
            obtain ⟨u, huU, hu_eq⟩ := hseg_U t.1 t.2
            rw [← hu_eq]; exact e.map_source (hUsrc huU)
          change absPeriodProj hgd z₁ = absPeriodProj hgd (e (e.symm (seg t.1)))
          rw [e.right_inv hu_target, hseg_abs t.1]
      have himg_pre : IsPreconnected (γ '' Set.univ) :=
        isPreconnected_univ.image γ hγ_cont.continuousOn
      have hγ0 : γ 0 = y₁ := Subtype.ext <| Subtype.ext <| by
        change e.symm ((1 - (0 : ℝ)) • e y₁.1.1 + (0 : ℝ) • e y₂.1.1) = y₁.1.1
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        exact e.left_inv (hUsrc hy₁U)
      have hγ1 : γ 1 = y₂ := Subtype.ext <| Subtype.ext <| by
        change e.symm ((1 - (1 : ℝ)) • e y₁.1.1 + (1 : ℝ) • e y₂.1.1) = y₂.1.1
        simp only [sub_self, zero_smul, one_smul, zero_add]
        exact e.left_inv (hUsrc hy₂U)
      refine himg_pre.subset_connectedComponentIn ?_ ?_ ⟨1, trivial, hγ1⟩
      · exact ⟨0, trivial, hγ0⟩
      · rintro _ ⟨t, _, rfl⟩; exact hγ_mem t

/-- **Multi-branch bridge from `Dynamics.IsAffineInvariantSubmanifold`**: any connected immersed
affine invariant submanifold / orbifold `M ⊆ unitAreaLocus A` (`IsAffineInvariantSubmanifold d A M`)
whose non-redundant chart branches meeting `e '' U` all project to `2`-dimensional real subspaces
under `absPeriodLinearProj hgd` and whose area functional `A` agrees in charts with
`stdSymplecticForm g` satisfies `IsRankOnePeriodSubmanifold g d hgd A F M`. Convexity of the local
chart neighborhood is obtained automatically by shrinking to an open ball in `PeriodSpace d`. -/
theorem isRankOnePeriodSubmanifold_of_isAffineInvariantSubmanifold {g d : ℕ} {hgd : 2 * g ≤ d}
    {X : Type*} [TopologicalSpace X] [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X]
    [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hpm : IsIntegralPeriodManifold d X A]
    {F : unitAreaLocus A → Set (unitAreaLocus A)} {M : Set (unitAreaLocus A)}
    (haff : IsAffineInvariantSubmanifold d A M) (hconn : IsConnected M)
    (hFself : ∀ x : unitAreaLocus A, x ∈ F x)
    (hFeq : ∀ {x y : unitAreaLocus A}, y ∈ F x → F y = F x)
    (hFsl2 :
      let _ := unitAreaSpecialLinearAct A
        (IsIntegralPeriodManifold.area_sl2_invariant (d := d) (A := A))
      ∀ (B : SL(2, ℝ)) (x : unitAreaLocus A), F (B • x) = (B • ·) '' F x)
    (hF_abs : ∀ (e : OpenPartialHomeomorph X (PeriodSpace d)) {y₁ y₂ : unitAreaLocus A},
      e ∈ atlas (PeriodSpace d) X → y₁.1 ∈ e.source → y₂.1 ∈ e.source →
      absPeriodProj hgd (e y₁.1) = absPeriodProj hgd (e y₂.1) → y₂ ∈ F y₁)
    (hA_symp : ∀ e ∈ atlas (PeriodSpace d) X, ∀ y ∈ e.source,
      A y = stdSymplecticForm g (absPeriodLinearProj hgd (e y).1)
        (absPeriodLinearProj hgd (e y).2))
    (hrank : ∀ (e : OpenPartialHomeomorph X (PeriodSpace d)) (k : ℕ)
      (V : Fin k → Submodule ℝ (Fin d → ℝ)) (U : Set X),
      e ∈ atlas (PeriodSpace d) X → 0 < k → IsOpen U → U ⊆ e.source →
      (U ∩ radialConeMap A '' (Set.univ ×ˢ M)).Nonempty →
      e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ M)) =
        e '' U ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d)) →
      ∀ j : Fin k,
        (e '' U ∩ (complexifiedSubspace (V j) : Set (PeriodSpace d))).Nonempty →
        Module.finrank ℝ ((V j).map (absPeriodLinearProj hgd)) = 2) :
    IsRankOnePeriodSubmanifold g d hgd A F M := by
  classical
  have _ : IsQuadraticConeScaling A := hpm.isQuadraticConeScaling
  obtain ⟨_, hclosed, hinv_raw, _, _, _, haff_charts⟩ := haff
  refine isRankOnePeriodSubmanifold_of_convex_chart hconn hclosed
    (fun B x hxM ↦ hinv_raw B x hxM _) hFself hFeq hFsl2 hF_abs (fun x ↦ ?_)
  have hx_cone : x.1.1 ∈ radialConeMap A '' (Set.univ ×ˢ M) :=
    ⟨(1, x.1), ⟨trivial, x.2⟩, by rw [radialConeMap_apply, one_smul]⟩
  obtain ⟨e, he, _, k, V, U, hk, _, hUo, hxU, hUsrc, hEq⟩ := haff_charts x.1.1 hx_cone
  have hdim_hit : ∀ j : Fin k,
      (e '' U ∩ (complexifiedSubspace (V j) : Set (PeriodSpace d))).Nonempty →
      Module.finrank ℝ ((V j).map (absPeriodLinearProj hgd)) = 2 :=
    hrank e k V U he hk hUo hUsrc ⟨x.1.1, hxU, hx_cone⟩ hEq
  let I : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦
    (e '' U ∩ (complexifiedSubspace (V j) : Set (PeriodSpace d))).Nonempty
  have hI_nonempty : I.Nonempty := by
    have hx_img : e x.1.1 ∈ e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ M)) :=
      ⟨x.1.1, ⟨hxU, hx_cone⟩, rfl⟩
    rw [hEq] at hx_img
    obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hx_img.2
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, ⟨e x.1.1, hx_img.1, hj₀⟩⟩⟩
  have hk' : 0 < I.card := Finset.card_pos.mpr hI_nonempty
  let eI : Fin I.card ≃ {j : Fin k // j ∈ I} := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let V' : Fin I.card → Submodule ℝ (Fin d → ℝ) := fun i ↦ V (eI i).1
  have hdim : ∀ i : Fin I.card, Module.finrank ℝ ((V' i).map (absPeriodLinearProj hgd)) = 2 :=
    fun i ↦ hdim_hit (eI i).1 (Finset.mem_filter.mp (eI i).2).2
  have heU_open : IsOpen (e '' U) := by
    rw [e.image_eq_target_inter_inv_preimage hUsrc]
    exact e.continuousOn_symm.isOpen_inter_preimage e.open_target hUo
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp heU_open (e x.1.1) ⟨x.1.1, hxU, rfl⟩
  let U₀ : Set X := U ∩ e ⁻¹' Metric.ball (e x.1.1) r
  have hU₀o : IsOpen U₀ := by
    have hEqU₀ : U₀ = U ∩ (e.source ∩ e ⁻¹' Metric.ball (e x.1.1) r) := by
      ext w; exact ⟨fun ⟨hwU, hwb⟩ ↦ ⟨hwU, hUsrc hwU, hwb⟩, fun ⟨hwU, _, hwb⟩ ↦ ⟨hwU, hwb⟩⟩
    rw [hEqU₀]
    exact hUo.inter (e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball)
  have hxU₀ : x.1.1 ∈ U₀ := ⟨hxU, Metric.mem_ball_self hr_pos⟩
  have hU₀src : U₀ ⊆ e.source := inter_subset_left.trans hUsrc
  have heU₀_eq : e '' U₀ = Metric.ball (e x.1.1) r := by
    ext z
    constructor
    · rintro ⟨w, ⟨_, hwb⟩, rfl⟩; exact hwb
    · intro hz
      obtain ⟨w, hwU, rfl⟩ := hr_sub hz
      exact ⟨w, ⟨hwU, hz⟩, rfl⟩
  refine ⟨e, I.card, V', U₀, he, hk', hU₀o, hxU₀, hU₀src, heU₀_eq ▸ convex_ball (e x.1.1) r, hdim,
    fun y hyU₀ ↦ ?_, fun y hyU₀ ↦ hA_symp e he y (hU₀src hyU₀)⟩
  have hyU : y.1 ∈ U := hyU₀.1
  constructor
  · intro hyM
    have hmem : e y.1 ∈ e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ M)) :=
      ⟨y.1, ⟨hyU, ⟨(1, y), ⟨trivial, hyM⟩, by rw [radialConeMap_apply, one_smul]⟩⟩, rfl⟩
    rw [hEq] at hmem
    obtain ⟨j, hj⟩ := mem_iUnion.mp hmem.2
    have hjI : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨e y.1, hmem.1, hj⟩⟩
    refine ⟨eI.symm ⟨j, hjI⟩, ?_⟩
    simpa only [V', Equiv.apply_symm_apply, SetLike.mem_coe] using hj
  · intro ⟨i, hyV⟩
    have hmem : e y.1 ∈ e '' U ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d)) :=
      ⟨⟨y.1, hyU, rfl⟩, mem_iUnion.mpr ⟨(eI i).1, hyV⟩⟩
    rw [← hEq] at hmem
    rcases hmem with ⟨z, ⟨hzU, ⟨r', z'⟩, ⟨_, hz'M⟩, hrz'⟩, hez⟩
    have hzy : z = y.1 := e.injOn (hUsrc hzU) (hUsrc hyU) hez
    have hcone : radialConeHomeomorph A (r', z') = radialConeHomeomorph A (1, y) := by
      change radialConeMap A (r', z') = radialConeMap A (1, y)
      rw [hrz', hzy, radialConeMap_apply, one_smul]
    have hz'y : z' = y := congrArg Prod.snd ((radialConeHomeomorph A).injective hcone)
    rwa [← hz'y]

end RankOnePeriodSubmanifold

end Papers.arxiv_2101_01436
end
