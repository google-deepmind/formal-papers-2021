module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiang Zhang, Kai Wan, Hua Sun, Mingyue Ji, and Giuseppe Caire, "A New Design of Cache-aided
Multiuser Private Information Retrieval with Uncoded Prefetching", arXiv:2102.01643 (v2),
https://arxiv.org/abs/2102.01643. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2102_01643.Defs
public import Papers.arxiv_2102_01643.LoadCurves
public import Papers.arxiv_2102_01643.ProposedScheme
public import PaperLib.InformationTheory.Renyi.Entropy

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Memory Sharing and Proof of Theorem 1 on `[0, 2]`

Formalization of the finite-blocklength rational memory-sharing combinator for cache-aided
multiuser private information retrieval (MuPIR) with uncoded prefetching and the complete proof of
Theorem 1 (``) across `M ∈ [0, 2]` from Zhang, Wan, Sun, Ji, and Caire
(`arXiv:2102.01643v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2102_01643.memoryShareScheme`: message-slice memory-sharing combinator using
  `PMF.prod` from `PaperLib.InformationTheory.Renyi.Entropy`.
- `Papers.arxiv_2102_01643.memoryShareScheme_isUncodedPrefetching`,
  `Papers.arxiv_2102_01643.memoryShareScheme_hasMemoryAtMost`,
  `Papers.arxiv_2102_01643.memoryShareScheme_isDecodable`,
  `Papers.arxiv_2102_01643.memoryShareScheme_isPrivate`,
  `Papers.arxiv_2102_01643.memoryShareScheme_load_le`: scheme validity and load bounds.
- `Papers.arxiv_2102_01643.isExactAchievable_rational_convex_comb`,
  `Papers.arxiv_2102_01643.proposedNode_isExactAchievable`,
  `Papers.arxiv_2102_01643.theorem_1_exact_rat`,
  `Papers.arxiv_2102_01643.theorem_1_achievable`: rational memory sharing and Theorem 1.

## Source correspondence

Corresponds to `Uncoded_MuPIR_ISIT_arXIV_v1.tex` (`arXiv:2102.01643v2`), Section III
(``, ``). Source discrepancies: none in this module.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2102_01643

/-! ### 1. Product PMF Helpers and Message-Slice Combinator -/

private lemma pmf_prod_eq_bind {α β : Type*} (p : PMF α) (q : PMF β) :
    p.prod q = p.bind fun a ↦ q.map fun b ↦ (a, b) := by
  classical
  ext ⟨a₀, b₀⟩
  rw [PMF.prod_apply, PMF.bind_apply]
  have hmap : ∀ a : α, (q.map fun b ↦ (a, b)) (a₀, b₀) = if a = a₀ then q b₀ else 0 := fun a ↦ by
    rw [PMF.map_apply]; split_ifs with ha
    · subst ha; refine (tsum_congr fun b ↦ ?_).trans (tsum_ite_eq b₀ q)
      by_cases hb : b = b₀
      · subst hb; simp
      · simp [Ne.symm hb, hb]
    · exact (tsum_congr fun b ↦ by simp [Ne.symm ha]).trans tsum_zero
  simp_rw [hmap, mul_ite, mul_zero]; exact (tsum_ite_eq a₀ (fun a ↦ p a * q b₀)).symm

private lemma pmf_prod_map_prodMap {α β γ δ : Type*} (p : PMF α) (q : PMF β)
    (f : α → γ) (g : β → δ) :
    (p.prod q).map (Prod.map f g) = (p.map f).prod (q.map g) := by
  rw [pmf_prod_eq_bind, pmf_prod_eq_bind, PMF.map_bind, PMF.bind_map]
  congr 1; ext a; dsimp only [Function.comp_apply]; rw [PMF.map_comp, PMF.map_comp]; rfl

private lemma pmf_prod_fst {α β : Type*} (p : PMF α) (q : PMF β) :
    (p.prod q).map Prod.fst = p := by
  rw [pmf_prod_eq_bind, PMF.map_bind]
  have hconst : ∀ a : α, ((q.map fun b ↦ (a, b)).map Prod.fst) = PMF.pure a := fun a ↦
    (PMF.map_comp _ _ _).trans (PMF.map_const q a)
  simp_rw [hconst, PMF.bind_pure]

private lemma pmf_prod_snd {α β : Type*} (p : PMF α) (q : PMF β) :
    (p.prod q).map Prod.snd = q := by
  rw [pmf_prod_eq_bind, PMF.map_bind]
  have hid : ∀ a : α, ((q.map fun b ↦ (a, b)).map Prod.snd) = q := fun a ↦
    (PMF.map_comp _ _ _).trans (PMF.map_id q)
  simp_rw [hid]; ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

private def msgBitEquiv (w₁ L₁ w₂ L₂ : ℕ) :
    (Fin w₁ × Fin L₁) ⊕ (Fin w₂ × Fin L₂) ≃ Fin (w₁ * L₁ + w₂ * L₂) :=
  (finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv

private def slice₁ {K w₁ L₁ w₂ L₂ : ℕ}
    (w : Fin K → Fin (w₁ * L₁ + w₂ * L₂) → ZMod 2) (i : Fin w₁) : Fin K → Fin L₁ → ZMod 2 :=
  fun k b ↦ w k (msgBitEquiv w₁ L₁ w₂ L₂ (Sum.inl (i, b)))

private def slice₂ {K w₁ L₁ w₂ L₂ : ℕ}
    (w : Fin K → Fin (w₁ * L₁ + w₂ * L₂) → ZMod 2) (j : Fin w₂) : Fin K → Fin L₂ → ZMod 2 :=
  fun k b ↦ w k (msgBitEquiv w₁ L₁ w₂ L₂ (Sum.inr (j, b)))

/-- Memory-sharing combinator subdividing each `(w₁ * S₁.msgLen + w₂ * S₂.msgLen)`-bit message
into `w₁` slices of length `S₁.msgLen` and `w₂` slices of length `S₂.msgLen`, while reusing a
single independent query pair `(q₁, q₂)` across all slices of each sub-scheme. -/
def memoryShareScheme {K Ku N : ℕ} (S₁ S₂ : PrivateRetrievalScheme K Ku N) (w₁ w₂ : ℕ) :
    PrivateRetrievalScheme K Ku N where
  msgLen := w₁ * S₁.msgLen + w₂ * S₂.msgLen
  Cache u := (Fin w₁ → S₁.Cache u) × (Fin w₂ → S₂.Cache u)
  Query n := S₁.Query n × S₂.Query n
  Answer n := (Fin w₁ → S₁.Answer n) × (Fin w₂ → S₂.Answer n)
  QueryRand := S₁.QueryRand × S₂.QueryRand
  queryPMF := S₁.queryPMF.prod S₂.queryPMF
  cacheFn u w := (fun i ↦ S₁.cacheFn u (slice₁ w i), fun j ↦ S₂.cacheFn u (slice₂ w j))
  queryFn θ r n := (S₁.queryFn θ r.1 n, S₂.queryFn θ r.2 n)
  answerFn n q w :=
    (fun i ↦ S₁.answerFn n q.1 (slice₁ w i), fun j ↦ S₂.answerFn n q.2 (slice₂ w j))

@[simp, grind =]
lemma memoryShareScheme_msgLen {K Ku N : ℕ} (S₁ S₂ : PrivateRetrievalScheme K Ku N) (w₁ w₂ : ℕ) :
    (memoryShareScheme S₁ S₂ w₁ w₂).msgLen = w₁ * S₁.msgLen + w₂ * S₂.msgLen := (rfl)

/-! ### 2. Uncoded Prefetching and Cache Memory Budget -/

/-- `memoryShareScheme` preserves uncoded prefetching. -/
theorem memoryShareScheme_isUncodedPrefetching {K Ku N : ℕ}
    (S₁ S₂ : PrivateRetrievalScheme K Ku N) (w₁ w₂ : ℕ)
    (h₁ : S₁.IsUncodedPrefetching) (h₂ : S₂.IsUncodedPrefetching) :
    (memoryShareScheme S₁ S₂ w₁ w₂).IsUncodedPrefetching := by
  classical
  rw [PrivateRetrievalScheme.isUncodedPrefetching_def] at h₁ h₂ ⊢; intro u
  obtain ⟨coords₁, e₁, he₁⟩ := h₁ u; obtain ⟨coords₂, e₂, he₂⟩ := h₂ u
  let L := w₁ * S₁.msgLen + w₂ * S₂.msgLen
  let Idx := (Fin w₁ × coords₁) ⊕ (Fin w₂ × coords₂)
  let coordMap : Idx → Fin K × Fin L := fun
    | Sum.inl (i, x) => (x.1.1, msgBitEquiv w₁ S₁.msgLen w₂ S₂.msgLen (Sum.inl (i, x.1.2)))
    | Sum.inr (j, y) => (y.1.1, msgBitEquiv w₁ S₁.msgLen w₂ S₂.msgLen (Sum.inr (j, y.1.2)))
  have hinj : Function.Injective coordMap := by
    rintro (⟨i₁, x₁⟩ | ⟨j₁, y₁⟩) (⟨i₂, x₂⟩ | ⟨j₂, y₂⟩) h <;>
      simp only [coordMap, Prod.mk.injEq] at h <;>
      have hbit := (msgBitEquiv w₁ S₁.msgLen w₂ S₂.msgLen).injective h.2
    · simp only [Sum.inl.injEq, Prod.mk.injEq] at hbit; rcases hbit with ⟨rfl, hb⟩
      exact congrArg Sum.inl (Prod.ext rfl (Subtype.ext (Prod.ext h.1 hb)))
    · nomatch hbit
    · nomatch hbit
    · simp only [Sum.inr.injEq, Prod.mk.injEq] at hbit; rcases hbit with ⟨rfl, hb⟩
      exact congrArg Sum.inr (Prod.ext rfl (Subtype.ext (Prod.ext h.1 hb)))
  let coords : Finset (Fin K × Fin L) := Finset.univ.image coordMap
  let eIdx : Idx ≃ coords :=
    { toFun := fun x ↦ ⟨coordMap x, Finset.mem_image_of_mem coordMap (Finset.mem_univ x)⟩
      invFun := fun z ↦ Classical.choose (Finset.mem_image.mp z.2)
      left_inv := fun x ↦ hinj (Classical.choose_spec
        (Finset.mem_image.mp (Finset.mem_image_of_mem coordMap (Finset.mem_univ x)))).2
      right_inv := fun z ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp z.2)).2 }
  let eCache₁ : (Fin w₁ → S₁.Cache u) ≃ (Fin w₁ × coords₁ → ZMod 2) :=
    (Equiv.piCongrRight fun _ ↦ e₁).trans (Equiv.curry (Fin w₁) coords₁ (ZMod 2)).symm
  let eCache₂ : (Fin w₂ → S₂.Cache u) ≃ (Fin w₂ × coords₂ → ZMod 2) :=
    (Equiv.piCongrRight fun _ ↦ e₂).trans (Equiv.curry (Fin w₂) coords₂ (ZMod 2)).symm
  let eAll : ((Fin w₁ → S₁.Cache u) × (Fin w₂ → S₂.Cache u)) ≃ (coords → ZMod 2) :=
    ((eCache₁.prodCongr eCache₂).trans
      (Equiv.sumArrowEquivProdArrow (Fin w₁ × coords₁) (Fin w₂ × coords₂) (ZMod 2)).symm).trans
      (Equiv.arrowCongr eIdx (Equiv.refl (ZMod 2)))
  refine ⟨coords, eAll, fun w z ↦ ?_⟩
  have hspec : coordMap (eIdx.symm z) = z.1 :=
    (Classical.choose_spec (Finset.mem_image.mp z.2)).2
  change ((Equiv.sumArrowEquivProdArrow _ _ _).symm
    (eCache₁ fun i ↦ S₁.cacheFn u (slice₁ w i),
     eCache₂ fun j ↦ S₂.cacheFn u (slice₂ w j))) (eIdx.symm z) = w z.1.1 z.1.2
  rw [← hspec]
  rcases eIdx.symm z with ⟨i, x⟩ | ⟨j, y⟩
  · simpa [eCache₁, coordMap, slice₁] using he₁ (slice₁ w i) x
  · simpa [eCache₂, coordMap, slice₂] using he₂ (slice₂ w j) y

/-- `memoryShareScheme` achieves the length-weighted convex combination of the cache memory
budgets of `S₁` and `S₂`. -/
theorem memoryShareScheme_hasMemoryAtMost {K Ku N : ℕ}
    (S₁ S₂ : PrivateRetrievalScheme K Ku N) (w₁ w₂ : ℕ) {M₁ M₂ : ℝ}
    (h₁ : S₁.HasMemoryAtMost M₁) (h₂ : S₂.HasMemoryAtMost M₂)
    (hL : 0 < w₁ * S₁.msgLen + w₂ * S₂.msgLen) :
    (memoryShareScheme S₁ S₂ w₁ w₂).HasMemoryAtMost
      (((w₁ * S₁.msgLen : ℝ) * M₁ + (w₂ * S₂.msgLen : ℝ) * M₂) /
        (w₁ * S₁.msgLen + w₂ * S₂.msgLen : ℝ)) := by
  rw [PrivateRetrievalScheme.hasMemoryAtMost_def] at h₁ h₂ ⊢; intro u
  change (Fintype.card ((Fin w₁ → S₁.Cache u) × (Fin w₂ → S₂.Cache u)) : ℝ) ≤ _
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]
  push_cast
  have hpow₁ := pow_le_pow_left₀ (Nat.cast_nonneg _) (h₁ u) w₁
  have hpow₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) (h₂ u) w₂
  refine (mul_le_mul hpow₁ hpow₂ (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), memoryShareScheme_msgLen]; congr 1
  have hL_pos : (0 : ℝ) < (w₁ * S₁.msgLen + w₂ * S₂.msgLen : ℝ) := by exact_mod_cast hL
  have hcast : ((w₁ * S₁.msgLen + w₂ * S₂.msgLen : ℕ) : ℝ) =
      (w₁ * S₁.msgLen : ℝ) + (w₂ * S₂.msgLen : ℝ) := by push_cast; ring
  rw [hcast, div_mul_cancel₀ _ hL_pos.ne']; ring

/-! ### 3. Decodability and Privacy Preservation -/

private lemma singleton_jointMeasure {K Ku N : ℕ} (S : PrivateRetrievalScheme K Ku N)
    (demandPMF : PMF (Fin Ku → Fin K))
    (w : Fin K → Fin S.msgLen → ZMod 2) (θ : Fin Ku → Fin K) (r : S.QueryRand) :
    S.jointMeasure demandPMF {(w, θ, r)} =
      PMF.uniformFintype (Fin K → Fin S.msgLen → ZMod 2) w * (demandPMF θ * S.queryPMF r) := by
  rw [PrivateRetrievalScheme.jointMeasure_def, ← Set.singleton_prod_singleton,
    ← Set.singleton_prod_singleton, Measure.prod_prod, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private lemma singleton_jointMeasure_ne_zero {K Ku N : ℕ} (S : PrivateRetrievalScheme K Ku N)
    {demandPMF : PMF (Fin Ku → Fin K)} (w : Fin K → Fin S.msgLen → ZMod 2)
    {θ : Fin Ku → Fin K} {r : S.QueryRand} (hθ : demandPMF θ ≠ 0) (hr : S.queryPMF r ≠ 0) :
    S.jointMeasure demandPMF {(w, θ, r)} ≠ 0 := by
  rw [singleton_jointMeasure, PMF.uniformFintype_apply]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) (mul_ne_zero hθ hr)

private lemma filter_jointMeasure_eq_sum {K Ku N : ℕ} (S : PrivateRetrievalScheme K Ku N)
    (demandPMF : PMF (Fin Ku → Fin K)) (p : S.SampleSpace → Prop) [DecidablePred p] :
    S.jointMeasure demandPMF ((Finset.univ.filter p : Finset S.SampleSpace) : Set S.SampleSpace) =
      ∑ w : Fin K → Fin S.msgLen → ZMod 2, ∑ θ : Fin Ku → Fin K, ∑ r : S.QueryRand,
        if p (w, θ, r) then
          PMF.uniformFintype (Fin K → Fin S.msgLen → ZMod 2) w * (demandPMF θ * S.queryPMF r)
        else 0 := by
  rw [← sum_measure_singleton (s := Finset.univ.filter p), Finset.sum_filter]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun θ _ ↦
    Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs
  · exact singleton_jointMeasure S demandPMF w θ r
  · rfl

private lemma isDecodable_iff_exists_support_decoder {K Ku N : ℕ}
    (S : PrivateRetrievalScheme K Ku N) (demandPMF : PMF (Fin Ku → Fin K)) :
    S.IsDecodable demandPMF ↔
      ∀ u : Fin Ku, ∃ dec :
          ((Fin Ku → Fin K) × (∀ n, S.Query n) × (∀ n, S.Answer n) × S.Cache u) →
            (Fin S.msgLen → ZMod 2),
        ∀ (w : Fin K → Fin S.msgLen → ZMod 2) (θ : Fin Ku → Fin K) (r : S.QueryRand),
          demandPMF θ ≠ 0 → S.queryPMF r ≠ 0 →
            dec (θ, S.queryFn θ r, fun n ↦ S.answerFn n (S.queryFn θ r n) w, S.cacheFn u w) =
              w (θ u) := by
  classical
  rw [PrivateRetrievalScheme.isDecodable_def]; refine forall_congr' fun u ↦ ?_
  let P := S.jointMeasure demandPMF
  let U : S.SampleSpace → (Fin S.msgLen → ZMod 2) := S.desiredMsgRV u
  let V : S.SampleSpace → ((Fin Ku → Fin K) × (∀ n, S.Query n) × (∀ n, S.Answer n) × S.Cache u) :=
    fun ω ↦ (S.demandRV ω, S.queryAllRV ω, S.answerAllRV ω, S.cacheRV u ω)
  rw [InformationTheory.condEntropyRVReal_eq_zero_iff
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  constructor
  · intro h
    let dec : ((Fin Ku → Fin K) × (∀ n, S.Query n) × (∀ n, S.Answer n) × S.Cache u) →
        (Fin S.msgLen → ZMod 2) :=
      fun y ↦ if hy : P.map V {y} ≠ 0 then (h y hy).choose else 0
    refine ⟨dec, fun w θ r hθ hr ↦ ?_⟩
    let ω₀ : S.SampleSpace := (w, θ, r)
    have hω₀_ne : P {ω₀} ≠ 0 := singleton_jointMeasure_ne_zero S w hθ hr
    let y := V ω₀
    have hy_eq : P.map V {y} = P (V ⁻¹' {y}) :=
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton y)
    have hsub_y : ({ω₀} : Set S.SampleSpace) ⊆ V ⁻¹' {y} := fun ω hω ↦ by
      rw [Set.mem_singleton_iff.mp hω]; exact Set.mem_singleton y
    have hy : P.map V {y} ≠ 0 := hy_eq ▸ fun h0 ↦
      hω₀_ne (nonpos_iff_eq_zero.mp ((measure_mono hsub_y).trans_eq h0))
    let x₀ : Fin S.msgLen → ZMod 2 := (h y hy).choose
    have hdec_y : dec y = x₀ := by simp [dec, x₀, hy]
    have hspec : (P.map (fun ω ↦ (U ω, V ω))) {(x₀, y)} = P.map V {y} := (h y hy).choose_spec
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), hy_eq] at hspec
    have heq_y :
        (θ, S.queryFn θ r, (fun n ↦ S.answerFn n (S.queryFn θ r n) w), S.cacheFn u w) = y := by
      simp [y, V, ω₀, PrivateRetrievalScheme.answerAllRV_def]
    rw [heq_y, hdec_y]; by_contra hne
    have hdisj : Disjoint ({ω₀} : Set S.SampleSpace) ((fun ω ↦ (U ω, V ω)) ⁻¹' {(x₀, y)}) := by
      rw [Set.disjoint_singleton_left]; intro hmem
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, U, ω₀,
        PrivateRetrievalScheme.desiredMsgRV_apply] at hmem
      exact hne hmem.1.symm
    have hunion_sub : ({ω₀} : Set S.SampleSpace) ∪ ((fun ω ↦ (U ω, V ω)) ⁻¹' {(x₀, y)}) ⊆
        V ⁻¹' {y} := Set.union_subset hsub_y fun ω hω ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hω ⊢; exact hω.2
    have hadd_le : P {ω₀} + P (V ⁻¹' {y}) ≤ 0 + P (V ⁻¹' {y}) := calc
      P {ω₀} + P (V ⁻¹' {y})
        = P {ω₀} + P ((fun ω ↦ (U ω, V ω)) ⁻¹' {(x₀, y)}) := by rw [← hspec]
      _ = P (({ω₀} : Set S.SampleSpace) ∪ ((fun ω ↦ (U ω, V ω)) ⁻¹' {(x₀, y)})) :=
          (measure_union hdisj MeasurableSet.of_discrete).symm
      _ ≤ P (V ⁻¹' {y}) := measure_mono hunion_sub
      _ = 0 + P (V ⁻¹' {y}) := (zero_add _).symm
    exact hω₀_ne (nonpos_iff_eq_zero.mp
      ((ENNReal.add_le_add_iff_right (measure_ne_top P _)).mp hadd_le))
  · rintro ⟨dec, hdec⟩ y _
    refine ⟨dec y, ?_⟩
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton y)]
    refine le_antisymm (measure_mono fun ω hω ↦ ?_) ?_
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hω ⊢; exact hω.2
    · let bad : Set S.SampleSpace := {ω | U ω ≠ dec (V ω)}
      have hbad_zero : P bad = 0 := by
        have hbad_eq : bad = ((Finset.univ.filter fun ω : S.SampleSpace ↦ U ω ≠ dec (V ω) :
            Finset S.SampleSpace) : Set S.SampleSpace) := by ext ω; simp [bad]
        rw [hbad_eq, ← sum_measure_singleton]
        refine Finset.sum_eq_zero fun ⟨w, θ, r⟩ hmem ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, U, V,
          PrivateRetrievalScheme.desiredMsgRV_apply, PrivateRetrievalScheme.demandRV_apply,
          PrivateRetrievalScheme.queryAllRV_apply, PrivateRetrievalScheme.answerAllRV_def,
          PrivateRetrievalScheme.cacheRV_apply] at hmem
        rw [singleton_jointMeasure]
        by_cases hθ : demandPMF θ = 0
        · simp [hθ]
        · by_cases hr : S.queryPMF r = 0
          · simp [hr]
          · exact absurd (hdec w θ r hθ hr).symm hmem
      have hsub : V ⁻¹' {y} ⊆ ((fun ω ↦ (U ω, V ω)) ⁻¹' {(dec y, y)}) ∪ bad := fun ω hω ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
        exact if hUω : U ω = dec y then Or.inl (by simp [hUω, hω])
          else Or.inr (by simp [bad, hω, hUω])
      exact (measure_mono hsub).trans
        ((measure_union_le _ _).trans_eq (by rw [hbad_zero, add_zero]))

/-- `memoryShareScheme` preserves decodability for every demand distribution. -/
theorem memoryShareScheme_isDecodable {K Ku N : ℕ}
    (S₁ S₂ : PrivateRetrievalScheme K Ku N) (w₁ w₂ : ℕ) {demandPMF : PMF (Fin Ku → Fin K)}
    (h₁ : S₁.IsDecodable demandPMF) (h₂ : S₂.IsDecodable demandPMF) :
    (memoryShareScheme S₁ S₂ w₁ w₂).IsDecodable demandPMF := by
  rw [isDecodable_iff_exists_support_decoder] at h₁ h₂ ⊢; intro u
  obtain ⟨dec₁, hdec₁⟩ := h₁ u; obtain ⟨dec₂, hdec₂⟩ := h₂ u
  let dec : ((Fin Ku → Fin K) ×
      (∀ n, (memoryShareScheme S₁ S₂ w₁ w₂).Query n) ×
      (∀ n, (memoryShareScheme S₁ S₂ w₁ w₂).Answer n) ×
      (memoryShareScheme S₁ S₂ w₁ w₂).Cache u) →
      (Fin (w₁ * S₁.msgLen + w₂ * S₂.msgLen) → ZMod 2) :=
    fun ⟨θ, q, a, c⟩ idx ↦ match (msgBitEquiv w₁ S₁.msgLen w₂ S₂.msgLen).symm idx with
      | Sum.inl (i, b) => dec₁ (θ, fun n ↦ (q n).1, fun n ↦ (a n).1 i, c.1 i) b
      | Sum.inr (j, b) => dec₂ (θ, fun n ↦ (q n).2, fun n ↦ (a n).2 j, c.2 j) b
  refine ⟨dec, fun (w : Fin K → Fin (w₁ * S₁.msgLen + w₂ * S₂.msgLen) → ZMod 2)
      θ ⟨r₁, r₂⟩ hθ hr ↦ ?_⟩
  rw [show (memoryShareScheme S₁ S₂ w₁ w₂).queryPMF (r₁, r₂) =
      S₁.queryPMF r₁ * S₂.queryPMF r₂ from PMF.prod_apply _ _ _] at hr
  ext idx
  change (match (msgBitEquiv w₁ S₁.msgLen w₂ S₂.msgLen).symm idx with
    | Sum.inl (i, b) =>
      dec₁ (θ, S₁.queryFn θ r₁, fun n ↦ S₁.answerFn n (S₁.queryFn θ r₁ n) (slice₁ w i),
        S₁.cacheFn u (slice₁ w i)) b
    | Sum.inr (j, b) =>
      dec₂ (θ, S₂.queryFn θ r₂, fun n ↦ S₂.answerFn n (S₂.queryFn θ r₂ n) (slice₂ w j),
        S₂.cacheFn u (slice₂ w j)) b) = w (θ u) idx
  rcases hsymm : (msgBitEquiv w₁ S₁.msgLen w₂ S₂.msgLen).symm idx with ⟨i, b⟩ | ⟨j, b⟩
  · dsimp only; rw [hdec₁ (slice₁ w i) θ r₁ hθ (left_ne_zero_of_mul hr)]
    exact congrArg (w (θ u)) (by rw [← hsymm, Equiv.apply_symm_apply])
  · dsimp only; rw [hdec₂ (slice₂ w j) θ r₂ hθ (right_ne_zero_of_mul hr)]
    exact congrArg (w (θ u)) (by rw [← hsymm, Equiv.apply_symm_apply])

private lemma pmf_map_apply_fintype {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (b : β) :
    (p.map f) b = ∑ a : α, if f a = b then p a else 0 := by
  rw [PMF.map_apply, tsum_fintype]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : f a = b
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma exists_marginal_query_eq_of_isPrivate {K Ku N : ℕ}
    (S : PrivateRetrievalScheme K Ku N) {demandPMF : PMF (Fin Ku → Fin K)}
    (hpriv : S.IsPrivate demandPMF) (hsupp : ∀ θ, demandPMF θ ≠ 0) :
    ∃ qLaw : ∀ n : Fin N, PMF (S.Query n),
      ∀ (n : Fin N) (θ : Fin Ku → Fin K),
        S.queryPMF.map (fun r ↦ S.queryFn θ r n) = qLaw n := by
  classical
  let θ₀ : Fin Ku → Fin K := demandPMF.support_nonempty.some
  refine ⟨fun n ↦ S.queryPMF.map (fun r ↦ S.queryFn θ₀ r n), fun n θ ↦ ?_⟩
  rw [PrivateRetrievalScheme.isPrivate_def] at hpriv
  let P := S.jointMeasure demandPMF
  have hind : S.demandRV ⟂ᵢ[P] S.queryRV n :=
    ((InformationTheory.mutualInfoRV_eq_zero_iff_indepFun
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).mp (hpriv n)).comp
      measurable_id measurable_fst
  have hunif_sum : (∑ w : Fin K → Fin S.msgLen → ZMod 2,
      PMF.uniformFintype (Fin K → Fin S.msgLen → ZMod 2) w) = 1 :=
    (tsum_fintype _).symm.trans (PMF.uniformFintype _).tsum_coe
  have hpre_val : ∀ (θ₁ : Fin Ku → Fin K) (t : Set (S.Query n)),
      P (S.demandRV ⁻¹' {θ₁} ∩ S.queryRV n ⁻¹' t) =
        demandPMF θ₁ * ∑ r : S.QueryRand, if S.queryFn θ₁ r n ∈ t then S.queryPMF r else 0 := by
    intro θ₁ t
    have hset : S.demandRV ⁻¹' {θ₁} ∩ S.queryRV n ⁻¹' t =
        ((Finset.univ.filter fun ω : S.SampleSpace ↦
          ω.2.1 = θ₁ ∧ S.queryFn ω.2.1 ω.2.2 n ∈ t :
          Finset S.SampleSpace) : Set S.SampleSpace) := by ext ⟨w, θ', r⟩; simp
    rw [hset, filter_jointMeasure_eq_sum]
    have hinner : ∀ w : Fin K → Fin S.msgLen → ZMod 2,
        (∑ θ' : Fin Ku → Fin K, ∑ r : S.QueryRand,
          if θ' = θ₁ ∧ S.queryFn θ' r n ∈ t then
            PMF.uniformFintype (Fin K → Fin S.msgLen → ZMod 2) w * (demandPMF θ' * S.queryPMF r)
          else 0) =
        PMF.uniformFintype (Fin K → Fin S.msgLen → ZMod 2) w * (demandPMF θ₁ *
          ∑ r : S.QueryRand, if S.queryFn θ₁ r n ∈ t then S.queryPMF r else 0) := fun w ↦ by
      rw [Finset.sum_eq_single θ₁]
      · simp only [true_and]; rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp
      · intro θ' _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hinner, ← Finset.sum_mul, hunif_sum, one_mul]
  have hdem : ∀ θ₁ : Fin Ku → Fin K, P (S.demandRV ⁻¹' {θ₁}) = demandPMF θ₁ := fun θ₁ ↦ by
    have huniv : S.demandRV ⁻¹' {θ₁} = S.demandRV ⁻¹' {θ₁} ∩ S.queryRV n ⁻¹' Set.univ := by simp
    have hq1 : (∑ r : S.QueryRand, S.queryPMF r) = 1 :=
      (tsum_fintype _).symm.trans S.queryPMF.tsum_coe
    rw [huniv, hpre_val θ₁ Set.univ]
    simp [hq1]
  have hmarg : ∀ (θ₁ : Fin Ku → Fin K) (q : S.Query n),
      (S.queryPMF.map (fun r ↦ S.queryFn θ₁ r n)) q = P (S.queryRV n ⁻¹' {q}) := fun θ₁ q ↦ by
    have hmul := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind)
      {θ₁} {q} (measurableSet_singleton _) (measurableSet_singleton _)
    rw [hpre_val θ₁ {q}, hdem θ₁] at hmul
    simp only [Set.mem_singleton_iff, ← pmf_map_apply_fintype] at hmul
    exact (ENNReal.mul_right_inj (hsupp θ₁) (demandPMF.apply_ne_top θ₁)).mp hmul
  ext q; rw [hmarg θ q, hmarg θ₀ q]

/-- `memoryShareScheme` preserves database-wise privacy under any full-support demand
distribution. -/
theorem memoryShareScheme_isPrivate {K Ku N : ℕ}
    (S₁ S₂ : PrivateRetrievalScheme K Ku N) (w₁ w₂ : ℕ) {demandPMF : PMF (Fin Ku → Fin K)}
    (h₁ : S₁.IsPrivate demandPMF) (h₂ : S₂.IsPrivate demandPMF)
    (hsupp : ∀ θ, demandPMF θ ≠ 0) :
    (memoryShareScheme S₁ S₂ w₁ w₂).IsPrivate demandPMF := by
  obtain ⟨qLaw₁, hq₁⟩ := exists_marginal_query_eq_of_isPrivate S₁ h₁ hsupp
  obtain ⟨qLaw₂, hq₂⟩ := exists_marginal_query_eq_of_isPrivate S₂ h₂ hsupp
  refine isPrivate_of_marginal_query_eq (memoryShareScheme S₁ S₂ w₁ w₂)
    (fun n ↦ (qLaw₁ n).prod (qLaw₂ n)) (fun n θ ↦ ?_) demandPMF
  change (S₁.queryPMF.prod S₂.queryPMF).map
      (Prod.map (fun r₁ ↦ S₁.queryFn θ r₁ n) (fun r₂ ↦ S₂.queryFn θ r₂ n)) =
    (qLaw₁ n).prod (qLaw₂ n)
  rw [pmf_prod_map_prodMap, hq₁ n θ, hq₂ n θ]

/-! ### 4. Subadditivity of Download Entropy and Normalized Load Bound -/

private lemma uniformFintype_map_fst_equiv {W α β : Type*}
    [Fintype W] [Nonempty W] [Fintype α] [Nonempty α] [Finite β] [Nonempty β] (e : W ≃ α × β) :
    (PMF.uniformFintype W).map (fun w ↦ (e w).1) = PMF.uniformFintype α := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  ext a
  rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply]
  simp_rw [PMF.uniformFintype_apply]
  rw [Fintype.sum_equiv e _ (fun p : α × β ↦
      if a = p.1 then (Fintype.card W : ℝ≥0∞)⁻¹ else 0) (fun _ ↦ rfl), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp only [ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : Fintype.card W = Fintype.card α * Fintype.card β := by
      rw [Fintype.card_congr e, Fintype.card_prod]
    have hb0 : (Fintype.card β : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hb_top : (Fintype.card β : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [hcard, Nat.cast_mul, ENNReal.mul_inv (Or.inr hb_top) (Or.inr hb0),
      ← mul_assoc, mul_comm (Fintype.card β : ℝ≥0∞) (Fintype.card α : ℝ≥0∞)⁻¹,
      mul_assoc, ENNReal.mul_inv_cancel hb0 hb_top, mul_one]
  · intro a' _ hne; simp [Ne.symm hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private def msgSplitEquiv (K w₁ L₁ w₂ L₂ : ℕ) :
    (Fin K → Fin (w₁ * L₁ + w₂ * L₂) → ZMod 2) ≃
      (Fin w₁ → Fin K → Fin L₁ → ZMod 2) × (Fin w₂ → Fin K → Fin L₂ → ZMod 2) where
  toFun w := (fun i ↦ slice₁ w i, fun j ↦ slice₂ w j)
  invFun p k idx := match (msgBitEquiv w₁ L₁ w₂ L₂).symm idx with
    | Sum.inl (i, b) => p.1 i k b
    | Sum.inr (j, b) => p.2 j k b
  left_inv w := by
    ext k idx; dsimp only
    rcases h : (msgBitEquiv w₁ L₁ w₂ L₂).symm idx with ⟨i, b⟩ | ⟨j, b⟩ <;>
      exact congrArg (w k) (by rw [← h, Equiv.apply_symm_apply])
  right_inv := fun ⟨p₁, p₂⟩ ↦ by ext <;> simp [slice₁, slice₂]

private lemma slice₁_uniform_map {K w₁ L₁ w₂ L₂ : ℕ} (i : Fin w₁) :
    (PMF.uniformFintype (Fin K → Fin (w₁ * L₁ + w₂ * L₂) → ZMod 2)).map (fun w ↦ slice₁ w i) =
      PMF.uniformFintype (Fin K → Fin L₁ → ZMod 2) := by
  classical
  let ePi₁ := Equiv.piSplitAt i fun _ : Fin w₁ ↦ (Fin K → Fin L₁ → ZMod 2)
  exact uniformFintype_map_fst_equiv
    (((msgSplitEquiv K w₁ L₁ w₂ L₂).trans (ePi₁.prodCongr (Equiv.refl _))).trans
      (Equiv.prodAssoc _ _ _))

private lemma slice₂_uniform_map {K w₁ L₁ w₂ L₂ : ℕ} (j : Fin w₂) :
    (PMF.uniformFintype (Fin K → Fin (w₁ * L₁ + w₂ * L₂) → ZMod 2)).map (fun w ↦ slice₂ w j) =
      PMF.uniformFintype (Fin K → Fin L₂ → ZMod 2) := by
  classical
  let ePi₂ := Equiv.piSplitAt j fun _ : Fin w₂ ↦ (Fin K → Fin L₂ → ZMod 2)
  exact uniformFintype_map_fst_equiv
    ((((msgSplitEquiv K w₁ L₁ w₂ L₂).trans (Equiv.prodComm _ _)).trans
      (ePi₂.prodCongr (Equiv.refl _))).trans (Equiv.prodAssoc _ _ _))

private lemma jointMeasure_map_proj {K Ku N : ℕ} (S S' : PrivateRetrievalScheme K Ku N)
    (demandPMF : PMF (Fin Ku → Fin K))
    (wProj : (Fin K → Fin S.msgLen → ZMod 2) → (Fin K → Fin S'.msgLen → ZMod 2))
    (rProj : S.QueryRand → S'.QueryRand)
    (hw : (PMF.uniformFintype (Fin K → Fin S.msgLen → ZMod 2)).map wProj =
      PMF.uniformFintype (Fin K → Fin S'.msgLen → ZMod 2))
    (hr : S.queryPMF.map rProj = S'.queryPMF) :
    (S.jointMeasure demandPMF).map (fun ω : S.SampleSpace ↦ (wProj ω.1, ω.2.1, rProj ω.2.2)) =
      S'.jointMeasure demandPMF := by
  classical
  let proj : S.SampleSpace → S'.SampleSpace := fun ω ↦ (wProj ω.1, ω.2.1, rProj ω.2.2)
  ext s _
  have hs : s = ((Finset.univ.filter (· ∈ s) : Finset S'.SampleSpace) : Set S'.SampleSpace) := by
    ext x; simp
  rw [hs, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun ⟨w', θ', r'⟩ _ ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    singleton_jointMeasure S' demandPMF w' θ' r']
  have hpre : proj ⁻¹' {(w', θ', r')} =
      ((Finset.univ.filter fun ω : S.SampleSpace ↦
        wProj ω.1 = w' ∧ ω.2.1 = θ' ∧ rProj ω.2.2 = r' :
        Finset S.SampleSpace) : Set S.SampleSpace) := by ext ⟨w, θ, r⟩; simp [proj]
  rw [hpre, filter_jointMeasure_eq_sum]
  have hr_sum :
      (∑ r : S.QueryRand, if rProj r = r' then S.queryPMF r else 0) = S'.queryPMF r' := by
    rw [← pmf_map_apply_fintype, hr]
  have hw_sum : (∑ w : Fin K → Fin S.msgLen → ZMod 2,
      if wProj w = w' then PMF.uniformFintype (Fin K → Fin S.msgLen → ZMod 2) w else 0) =
      PMF.uniformFintype (Fin K → Fin S'.msgLen → ZMod 2) w' := by
    rw [← pmf_map_apply_fintype, hw]
  have hstep : ∀ w : Fin K → Fin S.msgLen → ZMod 2,
      (∑ θ : Fin Ku → Fin K, ∑ r : S.QueryRand,
        if wProj w = w' ∧ θ = θ' ∧ rProj r = r' then
          PMF.uniformFintype (Fin K → Fin S.msgLen → ZMod 2) w * (demandPMF θ * S.queryPMF r)
        else 0) =
      (if wProj w = w' then PMF.uniformFintype (Fin K → Fin S.msgLen → ZMod 2) w else 0) *
        (demandPMF θ' * S'.queryPMF r') := fun w ↦ by
    by_cases hww : wProj w = w'
    · simp only [hww, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single θ']
      · simp only [true_and]
        have hmul : ∀ r : S.QueryRand,
            (if rProj r = r' then
              PMF.uniformFintype (Fin K → Fin S.msgLen → ZMod 2) w * (demandPMF θ' * S.queryPMF r)
            else 0) =
            PMF.uniformFintype (Fin K → Fin S.msgLen → ZMod 2) w *
              (demandPMF θ' * if rProj r = r' then S.queryPMF r else 0) := fun r ↦ by
          split_ifs <;> simp
        simp_rw [hmul, ← Finset.mul_sum, hr_sum]
      · intro θ _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp [hww]
  simp_rw [hstep, ← Finset.sum_mul, hw_sum]

private lemma shannonEntropyRVReal_pi_fin_le_sum {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {α : Fin m → Type*} [∀ k, Fintype (α k)] [∀ k, MeasurableSpace (α k)]
    [∀ k, MeasurableSingletonClass (α k)] (P : Measure Ω) [IsProbabilityMeasure P]
    {U : ∀ k : Fin m, Ω → α k} (hU : ∀ k, AEMeasurable (U k) P) :
    InformationTheory.shannonEntropyRVReal (fun ω (k : Fin m) ↦ U k ω) P ≤
      ∑ k : Fin m, InformationTheory.shannonEntropyRVReal (U k) P := by
  rw [InformationTheory.shannonEntropyRVReal_pi_fin hU]
  exact Finset.sum_le_sum fun k _ ↦
    InformationTheory.condEntropyRVReal_le_shannonEntropyRVReal (hU k)
      (AEMeasurable.of_eval fun j : Fin k.val ↦ hU ⟨j.val, j.isLt.trans k.isLt⟩)

private lemma shannonEntropyRVReal_comp_of_map_eq {Ω Ω' α : Type*}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
    [MeasurableSpace Ω'] [MeasurableSingletonClass Ω'] [Finite Ω']
    [Fintype α] [MeasurableSpace α] {P : Measure Ω} {P' : Measure Ω'} {proj : Ω → Ω'}
    (hmap : P.map proj = P') (X : Ω' → α) :
    InformationTheory.shannonEntropyRVReal (fun ω ↦ X (proj ω)) P =
      InformationTheory.shannonEntropyRVReal X P' := by
  rw [InformationTheory.shannonEntropyRVReal_def, InformationTheory.shannonEntropyRVReal_def,
    show (fun ω ↦ X (proj ω)) = X ∘ proj from rfl,
    ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmap]

/-- Subadditivity bound on total downloaded bits under `memoryShareScheme`. -/
theorem memoryShareScheme_downloadBits_le {K Ku N : ℕ}
    (S₁ S₂ : PrivateRetrievalScheme K Ku N) (w₁ w₂ : ℕ) (demandPMF : PMF (Fin Ku → Fin K)) :
    (memoryShareScheme S₁ S₂ w₁ w₂).downloadBits demandPMF ≤
      (w₁ : ℝ) * S₁.downloadBits demandPMF + (w₂ : ℝ) * S₂.downloadBits demandPMF := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [PrivateRetrievalScheme.downloadBits_def, PrivateRetrievalScheme.downloadBits_def,
    PrivateRetrievalScheme.downloadBits_def]
  let P := (memoryShareScheme S₁ S₂ w₁ w₂).jointMeasure demandPMF
  have hterm : ∀ n : Fin N,
      InformationTheory.shannonEntropyRVReal ((memoryShareScheme S₁ S₂ w₁ w₂).answerRV n) P ≤
        (w₁ : ℝ) * InformationTheory.shannonEntropyRVReal (S₁.answerRV n)
          (S₁.jointMeasure demandPMF) +
        (w₂ : ℝ) * InformationTheory.shannonEntropyRVReal (S₂.answerRV n)
          (S₂.jointMeasure demandPMF) := fun n ↦ by
    let proj₁ : Fin w₁ → (memoryShareScheme S₁ S₂ w₁ w₂).SampleSpace → S₁.SampleSpace :=
      fun i ω ↦ (slice₁ ω.1 i, ω.2.1, ω.2.2.1)
    let proj₂ : Fin w₂ → (memoryShareScheme S₁ S₂ w₁ w₂).SampleSpace → S₂.SampleSpace :=
      fun j ω ↦ (slice₂ ω.1 j, ω.2.1, ω.2.2.2)
    have hans_eq : (memoryShareScheme S₁ S₂ w₁ w₂).answerRV n = fun ω ↦
        (fun i : Fin w₁ ↦ S₁.answerRV n (proj₁ i ω),
         fun j : Fin w₂ ↦ S₂.answerRV n (proj₂ j ω)) := by
      ext1 ω; rw [PrivateRetrievalScheme.answerRV_apply]
      change (fun i ↦ S₁.answerFn n (S₁.queryFn ω.2.1 ω.2.2.1 n) (slice₁ ω.1 i),
        fun j ↦ S₂.answerFn n (S₂.queryFn ω.2.1 ω.2.2.2 n) (slice₂ ω.1 j)) = _
      simp only [PrivateRetrievalScheme.answerRV_apply, proj₁, proj₂]
    rw [hans_eq]
    have hprod := InformationTheory.shannonEntropyRVReal_prod_le_add (P := P)
      (U := fun ω (i : Fin w₁) ↦ S₁.answerRV n (proj₁ i ω))
      (V := fun ω (j : Fin w₂) ↦ S₂.answerRV n (proj₂ j ω))
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    have hpi₁ := shannonEntropyRVReal_pi_fin_le_sum P
      (U := fun (i : Fin w₁) ω ↦ S₁.answerRV n (proj₁ i ω))
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
    have hpi₂ := shannonEntropyRVReal_pi_fin_le_sum P
      (U := fun (j : Fin w₂) ω ↦ S₂.answerRV n (proj₂ j ω))
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
    have hslice₁ : ∀ i : Fin w₁,
        InformationTheory.shannonEntropyRVReal (fun ω ↦ S₁.answerRV n (proj₁ i ω)) P =
          InformationTheory.shannonEntropyRVReal (S₁.answerRV n)
            (S₁.jointMeasure demandPMF) := fun i ↦
      shannonEntropyRVReal_comp_of_map_eq
        (jointMeasure_map_proj (memoryShareScheme S₁ S₂ w₁ w₂) S₁ demandPMF
          (fun w ↦ slice₁ w i) Prod.fst (slice₁_uniform_map i)
          (pmf_prod_fst S₁.queryPMF S₂.queryPMF)) (S₁.answerRV n)
    have hslice₂ : ∀ j : Fin w₂,
        InformationTheory.shannonEntropyRVReal (fun ω ↦ S₂.answerRV n (proj₂ j ω)) P =
          InformationTheory.shannonEntropyRVReal (S₂.answerRV n)
            (S₂.jointMeasure demandPMF) := fun j ↦
      shannonEntropyRVReal_comp_of_map_eq
        (jointMeasure_map_proj (memoryShareScheme S₁ S₂ w₁ w₂) S₂ demandPMF
          (fun w ↦ slice₂ w j) Prod.snd (slice₂_uniform_map j)
          (pmf_prod_snd S₁.queryPMF S₂.queryPMF)) (S₂.answerRV n)
    simp_rw [hslice₁, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hpi₁
    simp_rw [hslice₂, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hpi₂
    exact hprod.trans (add_le_add hpi₁ hpi₂)
  have hsum := (Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ hterm n).trans_eq (by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
  exact (div_le_div_of_nonneg_right hsum hlog2.le).trans_eq (by ring)

/-- Normalized download load bound for `memoryShareScheme`: the combined load is at most the
length-weighted convex combination of the loads of `S₁` and `S₂`. -/
theorem memoryShareScheme_load_le {K Ku N : ℕ}
    (S₁ S₂ : PrivateRetrievalScheme K Ku N) (w₁ w₂ : ℕ) (demandPMF : PMF (Fin Ku → Fin K))
    (hL₁ : 0 < S₁.msgLen) (hL₂ : 0 < S₂.msgLen) (hL : 0 < w₁ * S₁.msgLen + w₂ * S₂.msgLen) :
    (memoryShareScheme S₁ S₂ w₁ w₂).load demandPMF ≤
      ((w₁ * S₁.msgLen : ℝ) * S₁.load demandPMF +
        (w₂ * S₂.msgLen : ℝ) * S₂.load demandPMF) /
      (w₁ * S₁.msgLen + w₂ * S₂.msgLen : ℝ) := by
  have hL₁_ne : (S₁.msgLen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL₁.ne'
  have hL₂_ne : (S₂.msgLen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL₂.ne'
  have hL_pos : (0 : ℝ) < (w₁ * S₁.msgLen + w₂ * S₂.msgLen : ℝ) := by exact_mod_cast hL
  rw [PrivateRetrievalScheme.load_def, PrivateRetrievalScheme.load_def,
    PrivateRetrievalScheme.load_def, memoryShareScheme_msgLen]
  have hcast : ((w₁ * S₁.msgLen + w₂ * S₂.msgLen : ℕ) : ℝ) =
      (w₁ * S₁.msgLen : ℝ) + (w₂ * S₂.msgLen : ℝ) := by push_cast; ring
  rw [hcast]
  refine (div_le_div_of_nonneg_right
    (memoryShareScheme_downloadBits_le S₁ S₂ w₁ w₂ demandPMF) hL_pos.le).trans_eq ?_
  congr 1; field_simp [hL₁_ne, hL₂_ne]

/-! ### 5. Rational Memory Sharing and Proof of Theorem 1 -/

/-- Exact finite-blocklength achievability is closed under rational convex combinations
`(1 - p / q) * (M₁, R₁) + (p / q) * (M₂, R₂)` for `0 ≤ p ≤ q` and `q > 0`. -/
theorem isExactAchievable_rational_convex_comb {K Ku N : ℕ} {M₁ R₁ M₂ R₂ : ℝ}
    (h₁ : IsExactAchievable K Ku N M₁ R₁) (h₂ : IsExactAchievable K Ku N M₂ R₂)
    {p q : ℕ} (hpq : p ≤ q) (hq : 0 < q) :
    IsExactAchievable K Ku N
      ((1 - (p : ℝ) / q) * M₁ + ((p : ℝ) / q) * M₂)
      ((1 - (p : ℝ) / q) * R₁ + ((p : ℝ) / q) * R₂) := by
  rw [isExactAchievable_def] at h₁ h₂ ⊢
  obtain ⟨S₁, hL₁, hunc₁, hmem₁, hgen₁⟩ := h₁; obtain ⟨S₂, hL₂, hunc₂, hmem₂, hgen₂⟩ := h₂
  let w₁ : ℕ := (q - p) * S₂.msgLen; let w₂ : ℕ := p * S₁.msgLen
  have hlen_eq : w₁ * S₁.msgLen + w₂ * S₂.msgLen = q * S₁.msgLen * S₂.msgLen :=
    (by ring : (q - p) * S₂.msgLen * S₁.msgLen + p * S₁.msgLen * S₂.msgLen =
      ((q - p) + p) * S₁.msgLen * S₂.msgLen).trans (by rw [Nat.sub_add_cancel hpq])
  have hL_pos : 0 < w₁ * S₁.msgLen + w₂ * S₂.msgLen := by rw [hlen_eq]; positivity
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hL₁R : (S₁.msgLen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL₁.ne'
  have hL₂R : (S₂.msgLen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL₂.ne'
  have hcomb_eq : ∀ a b : ℝ,
      ((w₁ * S₁.msgLen : ℝ) * a + (w₂ * S₂.msgLen : ℝ) * b) /
        (w₁ * S₁.msgLen + w₂ * S₂.msgLen : ℝ) =
      (1 - (p : ℝ) / q) * a + ((p : ℝ) / q) * b := fun a b ↦ by
    have hw₁R : (w₁ : ℝ) = ((q : ℝ) - (p : ℝ)) * (S₂.msgLen : ℝ) := by
      dsimp only [w₁]; rw [Nat.cast_mul, Nat.cast_sub hpq]
    have hw₂R : (w₂ : ℝ) = (p : ℝ) * (S₁.msgLen : ℝ) := by dsimp only [w₂]; rw [Nat.cast_mul]
    rw [hw₁R, hw₂R]; field_simp [hqR, hL₁R, hL₂R]; ring
  refine ⟨memoryShareScheme S₁ S₂ w₁ w₂, memoryShareScheme_msgLen S₁ S₂ w₁ w₂ ▸ hL_pos,
    memoryShareScheme_isUncodedPrefetching S₁ S₂ w₁ w₂ hunc₁ hunc₂, ?_, fun demandPMF hsupp ↦ ?_⟩
  · have hmem := memoryShareScheme_hasMemoryAtMost S₁ S₂ w₁ w₂ hmem₁ hmem₂ hL_pos
    rwa [hcomb_eq M₁ M₂] at hmem
  · obtain ⟨hdec₁, hpriv₁, hload₁⟩ := hgen₁ demandPMF hsupp
    obtain ⟨hdec₂, hpriv₂, hload₂⟩ := hgen₂ demandPMF hsupp
    have hden_pos : (0 : ℝ) < (w₁ * S₁.msgLen + w₂ * S₂.msgLen : ℝ) := by exact_mod_cast hL_pos
    exact ⟨memoryShareScheme_isDecodable S₁ S₂ w₁ w₂ hdec₁ hdec₂,
      memoryShareScheme_isPrivate S₁ S₂ w₁ w₂ hpriv₁ hpriv₂ hsupp,
      (memoryShareScheme_load_le S₁ S₂ w₁ w₂ demandPMF hL₁ hL₂ hL_pos).trans
        ((by gcongr : _ ≤ ((w₁ * S₁.msgLen : ℝ) * R₁ + (w₂ * S₂.msgLen : ℝ) * R₂) /
          (w₁ * S₁.msgLen + w₂ * S₂.msgLen : ℝ)).trans_eq (hcomb_eq R₁ R₂))⟩

/-- Every node `(m, proposedNodeVal Ku N m)` of the lower convex envelope `proposedLoadCurve Ku N`
is exactly achievable in finite blocklength for `K = 2`, `Ku` users, and `N ≥ 2`. -/
theorem proposedNode_isExactAchievable (Ku : ℕ) {N : ℕ} (hN : 2 ≤ N) {m : ℝ}
    (hm : m ∈ proposedNodes Ku N) :
    IsExactAchievable 2 Ku N m (proposedNodeVal Ku N m) := by
  rw [proposedNodes_def] at hm
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at hm
  rcases hm with rfl | rfl | ⟨t, ⟨ht1, ht2⟩, rfl⟩
  · rw [proposedNodeVal_zero]; exact zeroCache_isExactAchievable hN
  · rw [proposedNodeVal_two]; exact fullCache_isExactAchievable hN
  · rw [proposedNodeVal_corner hN (Finset.mem_Icc.mpr ⟨ht1, ht2⟩)]
    exact corner_isExactAchievable hN ht1 (by omega)

private lemma exists_rat_of_mem_proposedNodes {Ku N : ℕ} {m : ℝ}
    (hm : m ∈ proposedNodes Ku N) : ∃ q : ℚ, (q : ℝ) = m := by
  rw [proposedNodes_def] at hm
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at hm
  rcases hm with rfl | rfl | ⟨t, _, rfl⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · rw [cornerMemory_def]
    exact ⟨((2 * Nat.choose (Ku - 1) (t - 1) * (N - 1) : ℕ) : ℚ) /
      ((Nat.choose Ku t * (N - 1) + Nat.choose Ku (t + 1) : ℕ) : ℚ), by push_cast; rfl⟩

/-- Exact finite-blocklength achievability of `proposedLoadCurve Ku N M` at every rational memory
size `M ∈ [0, 2] ∩ ℚ` for `K = 2` messages, `Ku` users, and `N ≥ 2` databases. -/
theorem theorem_1_exact_rat (Ku : ℕ) {N : ℕ} (hN : 2 ≤ N) {M : ℚ}
    (hM : (M : ℝ) ∈ Set.Icc (0 : ℝ) 2) :
    IsExactAchievable 2 Ku N (M : ℝ) (proposedLoadCurve Ku N (M : ℝ)) := by
  obtain ⟨m₁, m₂, lam, hm₁, hm₂, hm_le, hlam0, hlam1, hM_eq, hR_eq⟩ :=
    proposedLoadCurve_caratheodory Ku hN hM
  by_cases heq : m₁ = m₂
  · subst heq
    have hm₁_eq : (M : ℝ) = m₁ := by linarith
    have hval_eq : proposedLoadCurve Ku N (M : ℝ) = proposedNodeVal Ku N m₁ := by linarith
    rw [hval_eq, hm₁_eq]; exact proposedNode_isExactAchievable Ku hN hm₁
  · obtain ⟨q₁, hq₁⟩ := exists_rat_of_mem_proposedNodes hm₁
    obtain ⟨q₂, hq₂⟩ := exists_rat_of_mem_proposedNodes hm₂
    have hdiff_pos : 0 < (q₂ : ℝ) - (q₁ : ℝ) := by linarith [lt_of_le_of_ne hm_le heq]
    let r : ℚ := (M - q₁) / (q₂ - q₁)
    have hr_cast : (r : ℝ) = lam := by
      have hlin : lam * ((q₂ : ℝ) - (q₁ : ℝ)) = (M : ℝ) - (q₁ : ℝ) := by
        rw [hq₁, hq₂]; linarith [hM_eq]
      dsimp only [r]; push_cast; exact (eq_div_of_mul_eq hdiff_pos.ne' hlin).symm
    have hr0 : 0 ≤ r := by exact_mod_cast (hr_cast ▸ hlam0 : (0 : ℝ) ≤ (r : ℝ))
    let p : ℕ := r.num.toNat; let q : ℕ := r.den
    have hq_pos : 0 < q := r.den_pos
    have hp_cast : (p : ℤ) = r.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr0)
    have hpq_real : (p : ℝ) / (q : ℝ) = lam := by
      rw [← hr_cast, Rat.cast_def]; dsimp only [q]; rw [← hp_cast, Int.cast_natCast]
    have hpq : p ≤ q := by
      have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      exact_mod_cast (div_le_one hqR_pos).mp (hpq_real ▸ hlam1)
    have hcomb := isExactAchievable_rational_convex_comb
      (proposedNode_isExactAchievable Ku hN hm₁)
      (proposedNode_isExactAchievable Ku hN hm₂) hpq hq_pos
    rwa [hpq_real, hM_eq, hR_eq] at hcomb

/-- Main achievability result across the full memory interval `M ∈ [0, 2]`: for `K = 2` messages,
`Ku` users (in particular `Ku ≥ 2`), and `N ≥ 2` databases, the lower convex envelope load
`proposedLoadCurve Ku N M` is achievable with uncoded prefetching. -/
theorem theorem_1_achievable (Ku : ℕ) {N : ℕ} (hN : 2 ≤ N) {M : ℝ}
    (hM : M ∈ Set.Icc (0 : ℝ) 2) :
    IsAchievable 2 Ku N M (proposedLoadCurve Ku N M) := by
  rw [isAchievable_def]; intro ε hε
  obtain ⟨m₁, m₂, lam, hm₁, hm₂, hm_le, hlam0, hlam1, hM_eq, hR_eq⟩ :=
    proposedLoadCurve_caratheodory Ku hN hM
  let v₁ : ℝ := proposedNodeVal Ku N m₁; let v₂ : ℝ := proposedNodeVal Ku N m₂
  let q : ℕ := ⌈|v₁ - v₂| / ε⌉₊ + 1
  have hq_pos : 0 < q := Nat.succ_pos _
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hval_div_le : |v₁ - v₂| / (q : ℝ) ≤ ε := by
    rw [div_le_iff₀ hqR_pos]
    have hceil : |v₁ - v₂| / ε ≤ (q : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [q]; push_cast; linarith)
    have hmul := mul_le_mul_of_nonneg_right hceil hε.le
    rwa [div_mul_cancel₀ _ hε.ne', mul_comm] at hmul
  let p : ℕ := ⌊lam * (q : ℝ)⌋₊
  have hpq : p ≤ q := Nat.floor_le_of_le <|
    (mul_le_mul_of_nonneg_right hlam1 hqR_pos.le).trans_eq (one_mul _)
  let r : ℝ := (p : ℝ) / (q : ℝ)
  have hr_le_lam : r ≤ lam := by
    dsimp only [r]; rw [div_le_iff₀ hqR_pos]; exact Nat.floor_le (mul_nonneg hlam0 hqR_pos.le)
  have hlam_sub_le : lam - r ≤ 1 / (q : ℝ) := by
    have hdiv : lam ≤ ((p : ℝ) + 1) / (q : ℝ) :=
      (le_div_iff₀ hqR_pos).mpr (Nat.lt_floor_add_one (lam * (q : ℝ))).le
    dsimp only [r]; linarith [add_div (p : ℝ) (1 : ℝ) (q : ℝ)]
  refine ⟨(1 - r) * m₁ + r * m₂, (1 - r) * v₁ + r * v₂, ?_, ?_,
    isExactAchievable_rational_convex_comb
      (proposedNode_isExactAchievable Ku hN hm₁)
      (proposedNode_isExactAchievable Ku hN hm₂) hpq hq_pos⟩
  · have hdiff : M - ((1 - r) * m₁ + r * m₂) = (lam - r) * (m₂ - m₁) := by rw [← hM_eq]; ring
    linarith [mul_nonneg (sub_nonneg.mpr hr_le_lam) (sub_nonneg.mpr hm_le)]
  · have hdiff : ((1 - r) * v₁ + r * v₂) - proposedLoadCurve Ku N M = (lam - r) * (v₁ - v₂) := by
      rw [← hR_eq]; dsimp only [v₁, v₂]; ring
    have hbound : (lam - r) * (v₁ - v₂) ≤ ε :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.mpr hr_le_lam)).trans
        ((mul_le_mul_of_nonneg_right hlam_sub_le (abs_nonneg _)).trans
          ((one_div_mul_eq_div _ _).trans_le hval_div_le))
    linarith

/-- Specialization of `theorem_1_achievable` to any full-support demand distribution. -/
theorem theorem_1_achievableFor (Ku : ℕ) {N : ℕ} (hN : 2 ≤ N)
    {demandPMF : PMF (Fin Ku → Fin 2)} (hsupp : ∀ θ, demandPMF θ ≠ 0)
    {M : ℝ} (hM : M ∈ Set.Icc (0 : ℝ) 2) :
    IsAchievableFor 2 Ku N demandPMF M (proposedLoadCurve Ku N M) :=
  (theorem_1_achievable Ku hN hM).isAchievableFor hsupp

end Papers.arxiv_2102_01643
