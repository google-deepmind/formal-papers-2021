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

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.TorusUniformization
public import Papers.arxiv_2101_01436.MainTheorem

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SpinOppenheim

/-!
# Concrete Non-Vacuity and Dichotomy Branch Witnesses

Concrete intended-domain inhabitation and separation witnesses under standard Lean axioms for the
foliation predicates and both branches of Theorem A in Florent Ygouf,
*Isoperiodic dynamics in rank 1 affine invariant orbifolds*
(`isoperiodic_in_rank_1.tex`, `arXiv:2101.01436v1`):

- Positive and negative witnesses for `IsFoliationErgodic` on `Bool` with
  `ProbabilityTheory.symmetricBoolMeasure`.
- Closed-leaf, non-ergodic branch witness on `UnitAreaTorusStratum × UnitAreaTorusStratum` with
  product Masur–Veech probability measure (`isRankOneIsoperiodicOrbifold_unitAreaTorusStratumProd`).
- Dense-leaf, ergodic branch witness on `UnitAreaTorusStratum` with `torusMasurVeechProb`
  (`isRankOneIsoperiodicOrbifold_unitAreaTorusStratumUniv`).
- Joint Abelian stratum witness on the genus-$1$ torus stratum `Dynamics.TorusStratum`
  ($\mathcal{H}(0)$) with its genuine singleton isoperiodic foliation `fun x ↦ {x}` (zero relative
  periods) and Masur–Veech affine invariant measure (`isRankOnePeriodSubmanifold_torusStratum`).

## Main declarations

- `Papers.arxiv_2101_01436.isFoliationErgodic_bool_univ`,
  `Papers.arxiv_2101_01436.not_isFoliationErgodic_bool_singleton`,
  `Papers.arxiv_2101_01436.nontrivial_unitAreaTorusStratum`,
  `Papers.arxiv_2101_01436.unitAreaTorusStratumProdLeaf`,
  `Papers.arxiv_2101_01436.isRankOneIsoperiodicOrbifold_unitAreaTorusStratumProd`,
  `Papers.arxiv_2101_01436.isRankOneIsoperiodicOrbifold_unitAreaTorusStratumUniv`,
  `Papers.arxiv_2101_01436.isRankOnePeriodSubmanifold_torusStratum`.

## Source correspondence

- Joint non-vacuity and branch separation witnesses for Theorem A of
  `isoperiodic_in_rank_1.tex` (`arXiv:2101.01436v1`).

## Formalization notes

None.
-/

public section

noncomputable section

open Dynamics Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Dynamics ENNReal Manifold MatrixGroups Pointwise

namespace Papers.arxiv_2101_01436

section ConcreteBranchWitnesses

/-- **Positive `[Nontrivial]` witness for `IsFoliationErgodic`**: the codiscrete single-leaf
foliation on `Bool` is ergodic with respect to `ProbabilityTheory.symmetricBoolMeasure`. -/
theorem isFoliationErgodic_bool_univ :
    Nontrivial Bool ∧
      IsFoliationErgodic (fun _ : Bool ↦ (Set.univ : Set Bool))
        ProbabilityTheory.symmetricBoolMeasure := by
  refine ⟨inferInstance, fun S _ hSsat ↦ ?_⟩
  rcases Set.eq_empty_or_nonempty S with rfl | ⟨b, hb⟩
  · exact Or.inl measure_empty
  · right
    have huniv : S = Set.univ := Set.eq_univ_of_forall fun c ↦ hSsat b hb c trivial
    rw [huniv, compl_univ, measure_empty]

/-- **Negative `[Nontrivial]` witness for `IsFoliationErgodic`**: the discrete singleton foliation
on `Bool` is not ergodic with respect to `ProbabilityTheory.symmetricBoolMeasure`. -/
theorem not_isFoliationErgodic_bool_singleton :
    Nontrivial Bool ∧
      ¬ IsFoliationErgodic (fun b : Bool ↦ ({b} : Set Bool))
        ProbabilityTheory.symmetricBoolMeasure := by
  refine ⟨inferInstance, fun hErg ↦ ?_⟩
  have hsat : Dynamics.IsLeafSaturated (fun a b : Bool ↦ b ∈ ({a} : Set Bool)) {true} := by
    intro a ha b hab
    rw [Set.mem_singleton_iff] at ha hab
    rw [Set.mem_singleton_iff, hab, ha]
  rcases hErg {true} (measurableSet_singleton true) hsat with h0 | hc
  · simp [ProbabilityTheory.symmetricBoolMeasure_def] at h0
  · have hcompl : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
    rw [hcompl] at hc
    simp [ProbabilityTheory.symmetricBoolMeasure_def] at hc

/-- Nontriviality of the genus-$1$ unit-area torus stratum `Dynamics.UnitAreaTorusStratum`. -/
theorem nontrivial_unitAreaTorusStratum : Nontrivial UnitAreaTorusStratum := by
  refine ⟨⟨QuotientGroup.mk 1, QuotientGroup.mk (sl2UpperHorocycle (1 / 2)), fun h ↦ ?_⟩⟩
  obtain ⟨γ, hγ⟩ := (TauCeti.Lie.mem_integralSL2Subgroup _).mp (QuotientGroup.eq.mp h)
  have h01 : (γ : SL(2, ℝ)).1 0 1 = ((1⁻¹ * sl2UpperHorocycle (1 / 2) : SL(2, ℝ)).1 0 1) :=
    congrArg (fun M : SL(2, ℝ) ↦ M.1 0 1) hγ
  have h_int : (γ : SL(2, ℝ)).1 0 1 = (γ.1 0 1 : ℝ) := by simp
  rw [h_int, inv_one, one_mul, sl2UpperHorocycle_apply] at h01
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte, and_self] at h01
  have hnot_int : ¬ ∃ n : ℤ, (n : ℝ) = 1 / 2 := by
    rintro ⟨n, hn⟩
    have h2 : (2 : ℝ) * (n : ℝ) = 1 := by linarith
    have h2z : (2 : ℤ) * n = 1 := by exact_mod_cast h2
    omega
  exact hnot_int ⟨γ.1 0 1, h01⟩

/-- Product leaf foliation `{x} ×ˢ Set.univ` on `UnitAreaTorusStratum × UnitAreaTorusStratum`. -/
@[expose]
def unitAreaTorusStratumProdLeaf (p : UnitAreaTorusStratum × UnitAreaTorusStratum) :
    Set (UnitAreaTorusStratum × UnitAreaTorusStratum) :=
  {p.1} ×ˢ Set.univ

/-- Definitional formula for `unitAreaTorusStratumProdLeaf`. -/
lemma unitAreaTorusStratumProdLeaf_def (p : UnitAreaTorusStratum × UnitAreaTorusStratum) :
    unitAreaTorusStratumProdLeaf p = {p.1} ×ˢ Set.univ := rfl

/-- Membership characterization for `unitAreaTorusStratumProdLeaf`. -/
@[simp, grind =] lemma mem_unitAreaTorusStratumProdLeaf_iff
    {p q : UnitAreaTorusStratum × UnitAreaTorusStratum} :
    q ∈ unitAreaTorusStratumProdLeaf p ↔ q.1 = p.1 := by
  simp [unitAreaTorusStratumProdLeaf_def]

/-- **Closed-leaf, non-ergodic `[Nontrivial]` branch witness of Theorem A**: on
`UnitAreaTorusStratum × UnitAreaTorusStratum` with the diagonal `SL(2, ℝ)`-action,
product leaves `{x} ×ˢ Set.univ`, and product Masur–Veech measure
`m := torusMasurVeechProb.prod torusMasurVeechProb`, all hypotheses of
`rankOne_isoperiodic_dichotomy` hold, every leaf is closed, and the foliation is neither dense
nor ergodic. -/
theorem isRankOneIsoperiodicOrbifold_unitAreaTorusStratumProd :
    let m : Measure (UnitAreaTorusStratum × UnitAreaTorusStratum) :=
      torusMasurVeechProb.prod torusMasurVeechProb
    Nontrivial (UnitAreaTorusStratum × UnitAreaTorusStratum) ∧
      IsRankOneIsoperiodicOrbifold SL(2, ℝ) unitAreaTorusStratumProdLeaf ∧
      IsProbabilityMeasure m ∧
      SMulInvariantMeasure SL(2, ℝ) (UnitAreaTorusStratum × UnitAreaTorusStratum) m ∧
      (∀ p : UnitAreaTorusStratum × UnitAreaTorusStratum,
        IsClosed (unitAreaTorusStratumProdLeaf p)) ∧
      ¬ (∀ p : UnitAreaTorusStratum × UnitAreaTorusStratum,
        Dense (unitAreaTorusStratumProdLeaf p)) ∧
      ¬ IsFoliationErgodic unitAreaTorusStratumProdLeaf m := by
  intro m
  have _ : Nontrivial UnitAreaTorusStratum := nontrivial_unitAreaTorusStratum
  have _ : BorelSpace UnitAreaTorusStratum := instBorelSpaceUnitAreaTorusStratum
  have _ : ConnectedSpace SL(2, ℝ) := connectedSpace_specialLinearGroup 2
  have _ : ConnectedSpace UnitAreaTorusStratum := by
    rw [connectedSpace_iff_univ, ← QuotientGroup.mk_surjective.range_eq, ← Set.image_univ]
    exact isConnected_univ.image QuotientGroup.mk QuotientGroup.continuous_mk.continuousOn
  obtain ⟨hmv_prob, hmv_sl2, -⟩ := isProbabilityMeasure_and_sl2Invariant_torusMasurVeechProb
  have _ : IsProbabilityMeasure torusMasurVeechProb := hmv_prob
  have _ : SMulInvariantMeasure SL(2, ℝ) UnitAreaTorusStratum torusMasurVeechProb := hmv_sl2
  have hR : IsRankOneIsoperiodicOrbifold SL(2, ℝ) unitAreaTorusStratumProdLeaf :=
    { connectedSpace := inferInstance
      continuousSMul := inferInstance
      mem_leaf_self := fun _ ↦ mem_unitAreaTorusStratumProdLeaf_iff.mpr rfl
      leaf_eq_of_mem := fun {p q} hpq ↦ by
        ext r
        simp [mem_unitAreaTorusStratumProdLeaf_iff.mp hpq]
      leaf_smul := fun g p ↦ by
        ext q
        simp only [mem_unitAreaTorusStratumProdLeaf_iff, Set.mem_image]
        constructor
        · intro hq
          refine ⟨(g⁻¹ • q.1, g⁻¹ • q.2), ?_, ?_⟩
          · change g⁻¹ • q.1 = p.1
            change q.1 = g • p.1 at hq
            rw [hq, inv_smul_smul]
          · ext <;> simp [Prod.smul_def]
        · rintro ⟨r, hr, rfl⟩
          change g • r.1 = g • p.1
          rw [hr]
      local_transverse := fun ⟨x₀, y₀⟩ W hW ↦ by
        obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective x₀
        let φ : SL(2, ℝ) → UnitAreaTorusStratum := fun g ↦ g • x₀
        have hφ_open : IsOpenMap φ := by
          have heq : φ = QuotientGroup.mk ∘ (· * g₀) := by
            ext g
            simp [φ, ← hg₀]
          rw [heq]
          exact QuotientGroup.isOpenMap_coe.comp (Homeomorph.mulRight g₀).isOpenMap
        obtain ⟨W₀, hW₀W, hW₀o, h1W₀⟩ := mem_nhds_iff.mp hW
        have hU_open : IsOpen ((φ '' W₀) ×ˢ (Set.univ : Set UnitAreaTorusStratum)) :=
          (hφ_open W₀ hW₀o).prod isOpen_univ
        have hz_mem : (x₀, y₀) ∈ (φ '' W₀) ×ˢ (Set.univ : Set UnitAreaTorusStratum) :=
          ⟨⟨1, h1W₀, one_smul _ x₀⟩, trivial⟩
        filter_upwards [hU_open.mem_nhds hz_mem] with ⟨x, y⟩ ⟨⟨h, hhW₀, hhx⟩, _⟩
        exact ⟨h, hW₀W hhW₀, mem_unitAreaTorusStratumProdLeaf_iff.mpr hhx⟩ }
  have hm_prob : IsProbabilityMeasure m := inferInstance
  have hm_inv : SMulInvariantMeasure SL(2, ℝ) (UnitAreaTorusStratum × UnitAreaTorusStratum) m :=
    ⟨fun g S hS ↦ by
      change m (Prod.map (g • ·) (g • ·) ⁻¹' S) = m S
      exact ((measurePreserving_smul g torusMasurVeechProb).prod
        (measurePreserving_smul g torusMasurVeechProb)).measure_preimage hS.nullMeasurableSet⟩
  have hclosed : ∀ p : UnitAreaTorusStratum × UnitAreaTorusStratum,
      IsClosed (unitAreaTorusStratumProdLeaf p) :=
    fun p ↦ isClosed_singleton.prod isClosed_univ
  have hnot_dense : ¬ (∀ p : UnitAreaTorusStratum × UnitAreaTorusStratum,
      Dense (unitAreaTorusStratumProdLeaf p)) := by
    intro hdense
    obtain ⟨p₀, p₁, hpne⟩ := exists_pair_ne UnitAreaTorusStratum
    have hd := (hdense (p₀, p₀)).closure_eq
    rw [(hclosed (p₀, p₀)).closure_eq] at hd
    have hmem : (p₁, p₀) ∈ unitAreaTorusStratumProdLeaf (p₀, p₀) := by
      rw [hd]
      trivial
    exact hpne (mem_unitAreaTorusStratumProdLeaf_iff.mp hmem).symm
  have hnot_erg : ¬ IsFoliationErgodic unitAreaTorusStratumProdLeaf m := by
    intro hErg
    obtain ⟨p₀, p₁, hpne⟩ := exists_pair_ne UnitAreaTorusStratum
    obtain ⟨U₀, U₁, hU₀o, hU₁o, hp₀U₀, hp₁U₁, hdisj⟩ := t2_separation hpne
    have hopen_pos : ∀ U : Set UnitAreaTorusStratum, IsOpen U → U.Nonempty →
        0 < torusMasurVeechProb U := by
      intro U hUo ⟨u₀, hu₀⟩
      by_contra hle
      have h0 : torusMasurVeechProb U = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
      have hcov : ∀ y : UnitAreaTorusStratum, ∃ g : SL(2, ℝ), y ∈ (g • ·) '' U := by
        intro y
        obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective y
        obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective u₀
        refine ⟨g₁ * g₀⁻¹, QuotientGroup.mk g₀, hu₀, ?_⟩
        change QuotientGroup.mk (g₁ * g₀⁻¹ * g₀) = QuotientGroup.mk g₁
        rw [inv_mul_cancel_right]
      choose f hf using hcov
      have hpre : ∀ y : UnitAreaTorusStratum,
          (f y • ·) '' U = ((f y)⁻¹ • ·) ⁻¹' U := fun y ↦ by
        ext z
        exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun hz ↦ ⟨(f y)⁻¹ • z, hz, by simp⟩⟩
      obtain ⟨t, htc, htcov⟩ := TopologicalSpace.isOpen_iUnion_countable
        (fun y : UnitAreaTorusStratum ↦ (f y • ·) '' U)
        fun y ↦ by rw [hpre y]; exact hUo.preimage (continuous_const_smul _)
      have huniv0 : torusMasurVeechProb Set.univ = 0 := by
        rw [← Set.eq_univ_iff_forall.mpr fun y ↦ htcov.symm ▸ Set.mem_iUnion.mpr ⟨y, hf y⟩]
        refine (measure_biUnion_null_iff htc).mpr fun y _ ↦ ?_
        rw [hpre y, MeasureTheory.measure_preimage_smul torusMasurVeechProb (f y)⁻¹ U, h0]
      rw [measure_univ] at huniv0
      exact one_ne_zero huniv0
    let S : Set (UnitAreaTorusStratum × UnitAreaTorusStratum) := U₀ ×ˢ Set.univ
    have hSo : IsOpen S := hU₀o.prod isOpen_univ
    have hSsat : Dynamics.IsLeafSaturated
        (fun a b ↦ b ∈ unitAreaTorusStratumProdLeaf a) S := by
      rintro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hab
      have hb₁ : b₁ = a₁ := mem_unitAreaTorusStratumProdLeaf_iff.mp hab
      exact ⟨hb₁ ▸ ha.1, trivial⟩
    rcases hErg S hSo.measurableSet hSsat with hS0 | hSc0
    · have hprod : m S = torusMasurVeechProb U₀ * torusMasurVeechProb Set.univ :=
        Measure.prod_prod U₀ Set.univ
      rw [hS0, measure_univ, mul_one] at hprod
      exact (hopen_pos U₀ hU₀o ⟨p₀, hp₀U₀⟩).ne' hprod.symm
    · have hsub : U₁ ×ˢ (Set.univ : Set UnitAreaTorusStratum) ⊆ Sᶜ := by
        rintro ⟨x, y⟩ ⟨hxU₁, _⟩ ⟨hxU₀, _⟩
        exact Set.disjoint_left.mp hdisj hxU₀ hxU₁
      have hle : m (U₁ ×ˢ Set.univ) ≤ m Sᶜ := measure_mono hsub
      rw [hSc0, nonpos_iff_eq_zero, Measure.prod_prod, measure_univ, mul_one] at hle
      exact (hopen_pos U₁ hU₁o ⟨p₁, hp₁U₁⟩).ne' hle
  exact ⟨inferInstance, hR, hm_prob, hm_inv, hclosed, hnot_dense, hnot_erg⟩

/-- **Dense-leaf, ergodic `[Nontrivial]` branch witness of Theorem A**: on `UnitAreaTorusStratum`
with the codiscrete single-leaf foliation `fun _ ↦ Set.univ` and `torusMasurVeechProb`, all
hypotheses of `rankOne_isoperiodic_dichotomy` hold, every leaf is dense, and the foliation is
ergodic. -/
theorem isRankOneIsoperiodicOrbifold_unitAreaTorusStratumUniv :
    Nontrivial UnitAreaTorusStratum ∧
      IsRankOneIsoperiodicOrbifold SL(2, ℝ) (fun _ : UnitAreaTorusStratum ↦ Set.univ) ∧
      IsProbabilityMeasure torusMasurVeechProb ∧
      SMulInvariantMeasure SL(2, ℝ) UnitAreaTorusStratum torusMasurVeechProb ∧
      (∀ _ : UnitAreaTorusStratum, Dense (Set.univ : Set UnitAreaTorusStratum)) ∧
      IsFoliationErgodic (fun _ : UnitAreaTorusStratum ↦ Set.univ) torusMasurVeechProb := by
  have _ : Nontrivial UnitAreaTorusStratum := nontrivial_unitAreaTorusStratum
  have _ : BorelSpace UnitAreaTorusStratum := instBorelSpaceUnitAreaTorusStratum
  have _ : ConnectedSpace SL(2, ℝ) := connectedSpace_specialLinearGroup 2
  have _ : ConnectedSpace UnitAreaTorusStratum := by
    rw [connectedSpace_iff_univ, ← QuotientGroup.mk_surjective.range_eq, ← Set.image_univ]
    exact isConnected_univ.image QuotientGroup.mk QuotientGroup.continuous_mk.continuousOn
  obtain ⟨hmv_prob, hmv_sl2, -⟩ := isProbabilityMeasure_and_sl2Invariant_torusMasurVeechProb
  have _ : IsProbabilityMeasure torusMasurVeechProb := hmv_prob
  have _ : SMulInvariantMeasure SL(2, ℝ) UnitAreaTorusStratum torusMasurVeechProb := hmv_sl2
  have hR : IsRankOneIsoperiodicOrbifold SL(2, ℝ) (fun _ : UnitAreaTorusStratum ↦ Set.univ) :=
    { connectedSpace := inferInstance
      continuousSMul := inferInstance
      mem_leaf_self := fun _ ↦ trivial
      leaf_eq_of_mem := fun _ ↦ rfl
      leaf_smul := fun g _ ↦ by
        symm
        rw [Set.eq_univ_iff_forall]
        intro y
        exact ⟨g⁻¹ • y, Set.mem_univ _, smul_inv_smul g y⟩
      local_transverse := fun z _ hW ↦
        Filter.Eventually.of_forall fun _ ↦ ⟨1, mem_of_mem_nhds hW, trivial⟩ }
  have hErg : IsFoliationErgodic (fun _ : UnitAreaTorusStratum ↦ Set.univ) torusMasurVeechProb := by
    intro S _ hSsat
    rcases Set.eq_empty_or_nonempty S with rfl | ⟨x, hx⟩
    · exact Or.inl measure_empty
    · right
      have huniv : S = Set.univ := Set.eq_univ_of_forall fun y ↦ hSsat x hx y trivial
      rw [huniv, compl_univ, measure_empty]
  exact ⟨inferInstance, hR, hmv_prob, hmv_sl2, fun _ ↦ dense_univ, hErg⟩

/-- **Joint intended-domain Abelian stratum & affine-measure `[Nontrivial]` witness**: the
genus-$1$ torus stratum `Dynamics.TorusStratum` ($\mathcal{H}(0)$) with `torusStratumArea`,
its genuine zero-relative-period singleton isoperiodic foliation `fun x ↦ {x}`, and the
Masur–Veech measure `torusStratumMasurVeechProb` jointly satisfies
`IsAbelianStratum 1 (![0] : Fin 1 → ℕ) torusStratumArea`,
`IsRankOnePeriodSubmanifold 1 2 le_rfl torusStratumArea (fun x ↦ {x}) Set.univ`, and
`IsAffineInvariantMeasure 2 torusStratumArea torusStratumMasurVeechProb`. -/
theorem isRankOnePeriodSubmanifold_torusStratum :
    let _ := isIntegralPeriodManifold_torusStratum
    Nontrivial TorusStratum ∧
      IsAbelianStratum 1 (![0] : Fin 1 → ℕ) torusStratumArea ∧
      IsRankOnePeriodSubmanifold 1 2 le_rfl torusStratumArea
        (fun x : unitAreaLocus torusStratumArea ↦ ({x} : Set (unitAreaLocus torusStratumArea)))
        Set.univ ∧
      IsAffineInvariantMeasure 2 torusStratumArea torusStratumMasurVeechProb := by
  dsimp only
  have _ : Nontrivial UnitAreaTorusStratum := nontrivial_unitAreaTorusStratum
  have _ : Nontrivial TorusStratum :=
    ⟨⟨(⟨1, one_pos⟩, Classical.arbitrary UnitAreaTorusStratum),
      (⟨2, two_pos⟩, Classical.arbitrary UnitAreaTorusStratum),
      fun h ↦ by
        have h1 : (1 : ℝ) = 2 := congrArg (fun x : TorusStratum ↦ (x.1 : ℝ)) h
        norm_num at h1⟩⟩
  have _ : ConnectedSpace (unitAreaLocus torusStratumArea) :=
    connectedSpace_unitAreaLocus_torusStratum
  have _ : IsIntegralPeriodManifold 2 TorusStratum torusStratumArea :=
    isIntegralPeriodManifold_torusStratum
  have hRO : IsRankOnePeriodSubmanifold 1 2 le_rfl torusStratumArea
      (fun x : unitAreaLocus torusStratumArea ↦ ({x} : Set (unitAreaLocus torusStratumArea)))
      Set.univ :=
    { isConnected_M := connectedSpace_iff_univ.mp connectedSpace_unitAreaLocus_torusStratum
      isClosed_M := isClosed_univ
      sl2_invariant_M := fun _ _ _ ↦ trivial
      mem_F_self := fun x ↦ mem_singleton x
      F_eq_of_mem := fun {x y} hy ↦ by rw [mem_singleton_iff.mp hy]
      F_sl2_equivariant := fun B x ↦ by simp [Set.image_singleton]
      local_rankOne_chart := fun x ↦ by
        let e := chartAt (PeriodSpace 2) x.1.1
        have he : e ∈ atlas (PeriodSpace 2) TorusStratum := chart_mem_atlas _ x.1.1
        obtain ⟨s, hes_src, hs_val, hs_proj, -⟩ :=
          exists_localInverse_of_mem_atlas_torusStratum he
        have hdim : Module.finrank ℝ ((⊤ : Submodule ℝ (Fin 2 → ℝ)).map
            (absPeriodLinearProj (le_refl (2 * 1)))) = 2 := by
          have hid : (absPeriodLinearProj (le_refl (2 * 1))) = LinearMap.id := by
            ext v i
            rfl
          rw [hid, Submodule.map_id, finrank_top, Module.finrank_fin_fun]
        refine ⟨e, 1, fun _ ↦ ⊤, e.source, he, Nat.zero_lt_one, e.open_source,
          mem_chart_source _ x.1.1, Subset.rfl, fun _ ↦ hdim,
          fun _ _ ↦ ⟨fun _ ↦ ⟨0, ⟨trivial, trivial⟩⟩, fun _ ↦ trivial⟩, fun y hy ↦ ?_,
          fun y₁ y₂ hy₁ hy₂ _ habs ↦ ?_⟩
        · have hy_proj : torusPeriodConeProj (s y.1.1) = y.1.1 := hs_proj y.1.1 (hes_src ▸ hy)
          have harea : torusStratumArea y.1.1 = torusConeArea (s y.1.1) := by
            have h1 : torusConeArea (s y.1.1) = (torusPeriodConeToPosSL2 (s y.1.1)).1 ^ 2 := by
              change torusConeArea (s y.1.1) = (√(torusConeArea (s y.1.1))) ^ 2
              exact (Real.sq_sqrt (s y.1.1).2.le).symm
            conv_lhs => rw [← hy_proj]
            rw [torusPeriodConeProj_def, torusStratumArea_def, ← h1]
          have hey : e y.1.1 = (s y.1.1).1 := hs_val y.1.1 hy
          have hsymp_eq : stdSymplecticForm 1 (absPeriodLinearProj (le_refl (2 * 1)) (e y.1.1).1)
              (absPeriodLinearProj (le_refl (2 * 1)) (e y.1.1).2) = torusConeArea (s y.1.1) := by
            rw [stdSymplecticForm_def, Fin.sum_univ_one, hey, torusConeArea_def]
            rfl
          rw [hsymp_eq, ← harea]
          exact y.1.2
        · have hey_eq : e y₁.1.1 = e y₂.1.1 := by
            ext i
            · exact congrArg (fun p : PeriodSpace 2 ↦ p.1 i) habs
            · exact congrArg (fun p : PeriodSpace 2 ↦ p.2 i) habs
          have hy_eq : y₂ = y₁ :=
            Subtype.ext (Subtype.ext (e.injOn hy₁ hy₂ hey_eq).symm)
          rw [hy_eq]
          exact mem_mIsoperiodicLeaf_self (fun z _ ↦ mem_singleton z) y₁ }
  exact ⟨inferInstance, isAbelianStratum_torusStratum, hRO, isAffineInvariantMeasure_torusStratum.1⟩

end ConcreteBranchWitnesses

end Papers.arxiv_2101_01436
end
