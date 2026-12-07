module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Michielan, Clara Stegehuis,
   "Cliques in geometric inhomogeneous random graph", arXiv:2106.01875,
   https://arxiv.org/abs/2106.01875, DOI: https://doi.org/10.1093/comnet/cnac002. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01875.LowerBound

import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Cliques in GIRGs: Self-Averaging & Concentration (`arxiv-2106.01875`)

This module formalizes Sections 3.3 and 3.4 of `arXiv:2106.01875v3` (*Cliques in geometric
inhomogeneous random graphs*, R. Michielan, C. Stegehuis): overlapping-tuple variance decay for
$W^{\mathrm{NG}}(\varepsilon)$ and $W^{\mathrm{G}}(\varepsilon)$, self-averaging and Chebyshev
relative concentration for $N(\mathcal{K}_k, M_\varepsilon^{(\alpha^*, \beta^*)})$, and the
probabilistic localized $k$-clique lower bounds.

## Main declarations

* **Overlapping-tuple variance decay**: `variance_girgWNGCliqueCount_div_tendsto`,
  `variance_girgWGCliqueCount_div_tendsto`.
* **Self-averaging and relative concentration**: `girgLocalizedCliqueCount_opt_integral_pos`,
  `lemma_selfaveraging`, `girgLocalizedCliqueCount_rel_conc`.
* **Probabilistic localized clique lower bounds**: `thm_lowerbound_prob`,
  `thm_lowerbound_prob_uniform`, `thm_lowerbound_isBigOmegaInProb`.

## Source correspondence

`main.tex` (`arXiv:2106.01875v3`):
- ``: `girgLocalizedCliqueCount_opt_integral_pos`,
  `lemma_selfaveraging`, `girgLocalizedCliqueCount_rel_conc`,
  `variance_girgWNGCliqueCount_div_tendsto`, `variance_girgWGCliqueCount_div_tendsto`.
- ``(ii), ``: `thm_lowerbound_prob`,
  `thm_lowerbound_prob_uniform`, `thm_lowerbound_isBigOmegaInProb`.

## Formalization Notes

1. **Upper thresholds $\varepsilon < 1 / 2$ and $\varepsilon w_0 < 1$ in
   `` and ``**: inherited from
   `thm_lowerbound_expected` so that the denominator expectation is eventually positive (see
   `Errata.lean`).
2. **Dependence of $c$ on $\varepsilon$ in ``**: ``
   writes $c$ independent of $\varepsilon$, whereas the rescaled expectation vanishes as
   $\varepsilon \uparrow \min(1 / 2, 1 / w_0)$. A positive constant holds for each fixed admissible
   $\varepsilon$ (`thm_lowerbound_prob`) and uniformly on $(0, \varepsilon_0]$ for any fixed
   admissible $\varepsilon_0$ (`thm_lowerbound_prob_uniform`, refuted globally in `Errata.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_01875

open ProbabilityTheory MeasureTheory Measure Filter Set SimpleGraph
open scoped ENNReal NNReal Topology

/-! ### 1. Unified Overlapping-Tuple Variance Bound and $W^{\mathrm{NG}}$, $W^{\mathrm{G}}$ Decay -/

private lemma nat_choose_le_pow (n m : ℕ) : n.choose m ≤ n ^ m :=
  (Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)).trans
    ((Nat.descFactorial_eq_factorial_mul_choose n m).symm.le.trans (Nat.descFactorial_le_pow n m))

private def girgBoundedTupleSet (d k : ℕ) (pw : Set ℝ) (Rx : ℝ) : Set (GirgAttrSpace d k) :=
  {wx | (∀ i : Fin k, wx.1 i ∈ pw) ∧
    (∀ i : {i : Fin k // 0 < i.1}, ‖wx.2 i.1 - wx.2 ⟨0, Nat.zero_lt_of_lt i.1.2⟩‖ ≤ Rx)}

private lemma girgBoundedTupleSet_dist_zero_le {d k : ℕ} (hk₀ : 0 < k) {pw : Set ℝ} {Rx : ℝ}
    (hRx : 0 ≤ Rx) {wx : GirgAttrSpace d k} (hwx : wx ∈ girgBoundedTupleSet d k pw Rx)
    (i : Fin k) : ‖wx.2 i - wx.2 ⟨0, hk₀⟩‖ ≤ Rx := by
  by_cases hi : 0 < i.1
  · exact hwx.2 ⟨i, hi⟩
  · rw [show i = ⟨0, hk₀⟩ from Fin.ext (Nat.eq_zero_of_not_pos hi), sub_self, norm_zero]
    exact hRx

private lemma girgOverlappingPair_prob_le {d : ℕ} (hd : 0 < d) {w₀ τ : ℝ} (hw₀ : 0 < w₀)
    (hτ₁ : 1 < τ) {n k : ℕ} (hk₁ : 1 ≤ k) {pw : Set ℝ} {Rx : ℝ}
    (hRx : 0 ≤ Rx) {S : Set (GirgAttrSpace d k)} (hST : S ⊆ girgBoundedTupleSet d k pw Rx)
    {v u : Fin k ↪o Fin n}
    (hndisj : ¬ Disjoint (Finset.univ.map v.toEmbedding) (Finset.univ.map u.toEmbedding)) :
    let m := (Finset.univ.map v.toEmbedding ∪ Finset.univ.map u.toEmbedding).card
    (girgAttrMeasure d w₀ τ n).real
        {wx | girgTupleProj v.toEmbedding wx ∈ S ∧ girgTupleProj u.toEmbedding wx ∈ S} ≤
      ((paretoMeasure w₀ (τ - 1)).real pw) ^ m * ((min 1 (4 * Rx)) ^ d) ^ (m - 1) := by
  intro m
  have hk₀ : 0 < k := Nat.pos_of_ne_zero (by omega)
  let _ := isProbabilityMeasure_paretoMeasure hw₀ (sub_pos.mpr hτ₁)
  let _ : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  obtain ⟨z₀, hz₀_v, hz₀_u⟩ := Finset.not_disjoint_iff.mp hndisj
  set U := Finset.univ.map v.toEmbedding ∪ Finset.univ.map u.toEmbedding
  have hz₀_U : z₀ ∈ U := Finset.mem_union_left _ hz₀_v
  obtain ⟨i₀, _, rfl⟩ := Finset.mem_map.mp hz₀_v
  obtain ⟨j₀, _, hj₀_eq⟩ := Finset.mem_map.mp hz₀_u
  set W_ev : Set (Fin n → ℝ) := Set.univ.pi fun z : Fin n ↦ if z ∈ U then pw else Set.univ
  set X_ev : Set (Fin n → UnitAddTorus (Fin d)) :=
    {x | ∀ j : {j : Fin n // j ≠ v.toEmbedding i₀}, x j.1 - x (v.toEmbedding i₀) ∈
      if j.1 ∈ U.erase (v.toEmbedding i₀) then {z : UnitAddTorus (Fin d) | ‖z‖ ≤ 2 * Rx}
      else Set.univ}
  have hsub : {wx : GirgAttrSpace d n |
      girgTupleProj v.toEmbedding wx ∈ S ∧ girgTupleProj u.toEmbedding wx ∈ S} ⊆
        W_ev ×ˢ X_ev := fun wx ⟨hvS, huS⟩ ↦ by
    have hvT := hST hvS; have huT := hST huS
    refine ⟨fun z _ ↦ ?_, fun j ↦ ?_⟩
    · dsimp only; split_ifs with hz
      · rcases Finset.mem_union.mp hz with hzv | hzu
        · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hzv
          have h1 := hvT.1 i; rwa [girgTupleProj_fst] at h1
        · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hzu
          have h1 := huT.1 j; rwa [girgTupleProj_fst] at h1
      · trivial
    · split_ifs with hj_er
      · have hz₀_v0 := girgBoundedTupleSet_dist_zero_le hk₀ hRx hvT i₀
        have hz₀_u0 := girgBoundedTupleSet_dist_zero_le hk₀ hRx huT j₀
        simp only [girgTupleProj_snd] at hz₀_v0 hz₀_u0
        rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hj_er) with hjv | hju
        · obtain ⟨i, _, hvi⟩ := Finset.mem_map.mp hjv
          have hvi0 := girgBoundedTupleSet_dist_zero_le hk₀ hRx hvT i
          simp only [girgTupleProj_snd] at hvi0; rw [Set.mem_ofPred_eq, ← hvi]
          have htri : ‖wx.2 (v.toEmbedding i) - wx.2 (v.toEmbedding i₀)‖ ≤
              ‖wx.2 (v.toEmbedding i) - wx.2 (v.toEmbedding ⟨0, hk₀⟩)‖ +
                ‖wx.2 (v.toEmbedding i₀) - wx.2 (v.toEmbedding ⟨0, hk₀⟩)‖ := by
            simpa only [sub_sub_sub_cancel_right] using
              norm_sub_le (wx.2 (v.toEmbedding i) - wx.2 (v.toEmbedding ⟨0, hk₀⟩))
                (wx.2 (v.toEmbedding i₀) - wx.2 (v.toEmbedding ⟨0, hk₀⟩))
          exact (htri.trans (add_le_add hvi0 hz₀_v0)).trans_eq (by ring)
        · obtain ⟨j', _, huj⟩ := Finset.mem_map.mp hju
          have huj0 := girgBoundedTupleSet_dist_zero_le hk₀ hRx huT j'
          simp only [girgTupleProj_snd] at huj0; rw [Set.mem_ofPred_eq, ← huj, ← hj₀_eq]
          have htri : ‖wx.2 (u.toEmbedding j') - wx.2 (u.toEmbedding j₀)‖ ≤
              ‖wx.2 (u.toEmbedding j') - wx.2 (u.toEmbedding ⟨0, hk₀⟩)‖ +
                ‖wx.2 (u.toEmbedding j₀) - wx.2 (u.toEmbedding ⟨0, hk₀⟩)‖ := by
            simpa only [sub_sub_sub_cancel_right] using
              norm_sub_le (wx.2 (u.toEmbedding j') - wx.2 (u.toEmbedding ⟨0, hk₀⟩))
                (wx.2 (u.toEmbedding j₀) - wx.2 (u.toEmbedding ⟨0, hk₀⟩))
          exact (htri.trans (add_le_add huj0 hz₀_u0)).trans_eq (by ring)
      · trivial
  have hW_eq : (Measure.pi fun _ : Fin n ↦ paretoMeasure w₀ (τ - 1)).real W_ev =
      ((paretoMeasure w₀ (τ - 1)).real pw) ^ m := by
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    have hprod : (∏ z : Fin n, ((paretoMeasure w₀ (τ - 1))
          (if z ∈ U then pw else Set.univ)).toReal) =
        ∏ _ ∈ U, (paretoMeasure w₀ (τ - 1)).real pw := by
      rw [← Finset.prod_subset (Finset.subset_univ U) (fun z _ hz ↦ by simp [hz])]
      exact Finset.prod_congr rfl fun z hz ↦ by simp [hz, measureReal_def]
    rw [hprod, Finset.prod_const]
  have hX_le : (Measure.pi fun _ : Fin n ↦ (volume : Measure (UnitAddTorus (Fin d)))).real X_ev ≤
      ((min 1 (4 * Rx)) ^ d) ^ (m - 1) := by
    have hmeas : ∀ j : {j : Fin n // j ≠ v.toEmbedding i₀}, MeasurableSet
        (if j.1 ∈ U.erase (v.toEmbedding i₀) then {z : UnitAddTorus (Fin d) | ‖z‖ ≤ 2 * Rx}
        else Set.univ) := fun _ ↦ by
      split_ifs
      · exact measurableSet_Iic.preimage continuous_norm.measurable
      · exact MeasurableSet.univ
    rw [torusPi_real_sub_mem (v.toEmbedding i₀) hmeas]
    set b := (volume : Measure (UnitAddTorus (Fin d))).real
      {z : UnitAddTorus (Fin d) | ‖z‖ ≤ 2 * Rx}
    set F : Finset {j : Fin n // j ≠ v.toEmbedding i₀} :=
      Finset.univ.filter fun j ↦ j.1 ∈ U.erase (v.toEmbedding i₀)
    have hprod_F : (∏ j : {j : Fin n // j ≠ v.toEmbedding i₀},
          (volume : Measure (UnitAddTorus (Fin d))).real
            (if j.1 ∈ U.erase (v.toEmbedding i₀) then {z : UnitAddTorus (Fin d) | ‖z‖ ≤ 2 * Rx}
            else Set.univ)) = b ^ F.card := by
      rw [← Finset.prod_subset (Finset.subset_univ F)]
      · trans (∏ _ ∈ F, b)
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [ite_eq_left_iff.mpr fun hn ↦ (hn (Finset.mem_filter.mp hj).2).elim]
        · exact Finset.prod_const b
      · intro j _ hj
        rw [ite_eq_right_iff.mpr fun hp ↦ (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)).elim,
          probReal_univ]
    have hcard_F : F.card = m - 1 := by
      rw [← Finset.card_erase_of_mem hz₀_U]
      exact Finset.card_bij (fun j _ ↦ j.1) (fun _ hj ↦ (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun z hz ↦
          ⟨⟨z, (Finset.mem_erase.mp hz).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
    rw [hprod_F, hcard_F]
    have hball := unitAddTorus_volume_real_norm_le hd (r := 2 * Rx) (by positivity)
    rw [show 2 * (2 * Rx) = 4 * Rx by ring] at hball
    exact pow_le_pow_left₀ measureReal_nonneg hball (m - 1)
  let _ := isProbabilityMeasure_girgAttrMeasure (d := d) hw₀ hτ₁ n
  refine (measureReal_mono hsub).trans ?_
  rw [girgAttrMeasure_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, hW_eq]
  exact mul_le_mul_of_nonneg_left hX_le (pow_nonneg measureReal_nonneg m)

private lemma variance_girgTupleCliqueCount_bounded_le {d : ℕ} (hd : 0 < d) {w₀ τ : ℝ}
    (hw₀ : 0 < w₀) (hτ₁ : 1 < τ) (γ : ℝ) {n k : ℕ} (hk₁ : 1 ≤ k) {pw : Set ℝ}
    {Rx : ℝ} (hRx : 0 ≤ Rx) {S : Set (GirgAttrSpace d k)}
    (hS : MeasurableSet S) (hST : S ⊆ girgBoundedTupleSet d k pw Rx) :
    variance (girgTupleCliqueCount S) (girgMeasure d w₀ τ γ n) ≤
      ∑ m ∈ Finset.Icc k (2 * k - 1),
        (m.choose k : ℝ) ^ 2 * (n : ℝ) ^ m *
          ((paretoMeasure w₀ (τ - 1)).real pw) ^ m * ((min 1 (4 * Rx)) ^ d) ^ (m - 1) := by
  classical
  let UOf : (Fin k ↪o Fin n) × (Fin k ↪o Fin n) → Finset (Fin n) := fun p ↦
    Finset.univ.map p.1.toEmbedding ∪ Finset.univ.map p.2.toEmbedding
  let g : ℕ → ℝ := fun m ↦
    ((paretoMeasure w₀ (τ - 1)).real pw) ^ m * ((min 1 (4 * Rx)) ^ d) ^ (m - 1)
  have hg_nn : ∀ m, 0 ≤ g m := fun m ↦
    mul_nonneg (pow_nonneg measureReal_nonneg m) (pow_nonneg (by positivity) (m - 1))
  let ovPairs : Finset ((Fin k ↪o Fin n) × (Fin k ↪o Fin n)) :=
    Finset.univ.filter fun p ↦
      ¬ Disjoint (Finset.univ.map p.1.toEmbedding) (Finset.univ.map p.2.toEmbedding)
  have hsum_eq : (∑ v : Fin k ↪o Fin n, ∑ u : Fin k ↪o Fin n,
        if Disjoint (Finset.univ.map v.toEmbedding) (Finset.univ.map u.toEmbedding) then 0
        else (girgAttrMeasure d w₀ τ n).real
          {wx | girgTupleProj v.toEmbedding wx ∈ S ∧ girgTupleProj u.toEmbedding wx ∈ S}) =
      ∑ p ∈ ovPairs, (girgAttrMeasure d w₀ τ n).real
        {wx | girgTupleProj p.1.toEmbedding wx ∈ S ∧ girgTupleProj p.2.toEmbedding wx ∈ S} := by
    rw [← Fintype.sum_prod_type', Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hd_p : Disjoint (Finset.univ.map p.1.toEmbedding) (Finset.univ.map p.2.toEmbedding) <;>
      simp [hd_p]
  refine (variance_girgTupleCliqueCount_le hw₀ hτ₁ γ (n := n) hS).trans (hsum_eq.le.trans ?_)
  refine (Finset.sum_le_sum fun p hp ↦
    girgOverlappingPair_prob_le hd hw₀ hτ₁ hk₁ hRx hST (Finset.mem_filter.mp hp).2).trans ?_
  have hmaps_m : ∀ p ∈ ovPairs, (UOf p).card ∈ Finset.Icc k (2 * k - 1) := fun p hp ↦ by
    obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hp).2
    have hpos : 1 ≤ (Finset.univ.map p.1.toEmbedding ∩ Finset.univ.map p.2.toEmbedding).card :=
      Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hz1, hz2⟩⟩
    have hunion := Finset.card_union_add_card_inter
      (Finset.univ.map p.1.toEmbedding) (Finset.univ.map p.2.toEmbedding)
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hunion
    have hlo : k ≤ (UOf p).card := by
      simpa using Finset.card_le_card
        (Finset.subset_union_left (s₁ := Finset.univ.map p.1.toEmbedding))
    exact Finset.mem_Icc.mpr ⟨hlo, by dsimp only [UOf]; omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_m]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  set fib_m := ovPairs.filter fun p ↦ (UOf p).card = m
  have hmaps_U : ∀ p ∈ fib_m, UOf p ∈ (Finset.univ : Finset (Fin n)).powersetCard m :=
    fun p hp ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hp).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_U]
  let toSubsets : (Fin k ↪o Fin n) × (Fin k ↪o Fin n) → Finset (Fin n) × Finset (Fin n) :=
    fun p ↦ (Finset.univ.map p.1.toEmbedding, Finset.univ.map p.2.toEmbedding)
  have htoSub_inj : Function.Injective toSubsets := by
    have hmap_inj : ∀ a b : Fin k ↪o Fin n,
        Finset.univ.map a.toEmbedding = Finset.univ.map b.toEmbedding → a = b := fun a b hab ↦
      (Finset.orderEmbOfFin_unique' (s := Finset.univ.map a.toEmbedding) (by simp)
        fun i ↦ Finset.mem_map_of_mem _ (Finset.mem_univ i)).trans
        (by simp_rw [hab]; exact (Finset.orderEmbOfFin_unique'
          (s := Finset.univ.map b.toEmbedding) (by simp)
          fun i ↦ Finset.mem_map_of_mem _ (Finset.mem_univ i)).symm)
    exact fun p q hEq ↦
      Prod.ext (hmap_inj _ _ (congrArg Prod.fst hEq)) (hmap_inj _ _ (congrArg Prod.snd hEq))
  have hU_bound : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
      (∑ p ∈ fib_m with UOf p = U, g (UOf p).card) ≤ (m.choose k : ℝ) ^ 2 * g m := fun U hU ↦ by
    rw [Finset.sum_congr rfl fun p hp ↦ by
      rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2], Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hg_nn m)
    have hcard_k : ∀ v : Fin k ↪o Fin n, (Finset.univ.map v.toEmbedding).card = k := by simp
    have hcard_le := Finset.card_le_card_of_injOn (s := fib_m.filter fun p ↦ UOf p = U)
      (t := U.powersetCard k ×ˢ U.powersetCard k) toSubsets
      (fun p hp ↦ by
        have hpU : UOf p = U := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨hpU ▸ Finset.subset_union_left, hcard_k p.1⟩,
            Finset.mem_powersetCard.mpr ⟨hpU ▸ Finset.subset_union_right, hcard_k p.2⟩⟩))
      htoSub_inj.injOn
    rw [Finset.card_product, Finset.card_powersetCard, (Finset.mem_powersetCard.mp hU).2,
      ← sq] at hcard_le
    exact_mod_cast hcard_le
  refine (Finset.sum_le_sum hU_bound).trans ?_
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (c := (n : ℝ) ^ m)
    (by exact_mod_cast nat_choose_le_pow n m) (mul_nonneg (sq_nonneg _) (hg_nn m))).trans_eq ?_
  dsimp only [g]; ring

private lemma variance_girgTupleCliqueCount_of_subset_wng_div_tendsto {d : ℕ} (hd : 0 < d)
    {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (γ : ℝ) {k : ℕ} (hk₁ : 1 ≤ k)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {S : ℕ → Set (GirgAttrSpace d k)}
    (hS : ∀ n, MeasurableSet (S n)) (hsub : ∀ n, S n ⊆ girgWNGTupleSet d w₀ τ n k ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ variance (girgTupleCliqueCount (S n)) (girgMeasure d w₀ τ γ n) /
        ((n : ℝ) ^ ((3 - τ) * (k : ℝ) / 2)) ^ 2)
      Filter.atTop (nhds 0) := by
  have hμ : 0 < girgMean w₀ τ := girgMean_pos hw₀ hτ₂
  have hτ₁ : 1 < τ := by linarith
  let _ := isProbabilityMeasure_paretoMeasure hw₀ (sub_pos.mpr hτ₁)
  set Cw := (w₀ / (ε ^ 2 * Real.sqrt (girgMean w₀ τ))) ^ (τ - 1)
  set Ctot := ∑ m ∈ Finset.Icc k (2 * k - 1), (m.choose k : ℝ) ^ 2 * Cw ^ m
  have hupper_tend : Filter.Tendsto
      (fun n : ℕ ↦ Ctot * (n : ℝ) ^ (-((3 - τ) / 2))) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (div_pos (sub_pos.mpr hτ₃) two_pos)).comp
        tendsto_natCast_atTop_atTop).const_mul Ctot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend
    (Eventually.of_forall fun _ ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _)) ?_
  have hsqrt_tend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hsqrt_tend.eventually_ge_atTop (w₀ / (ε ^ 2 * Real.sqrt (girgMean w₀ τ)))] with n hn₁ hn_w
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn₁
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₁
  have hRx_ge_half : (1 / 2 : ℝ) ≤ 1 / (2 * ε) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hSn_sub : S n ⊆ girgBoundedTupleSet d k (girgScaleInterval w₀ τ n ε (1 / 2))
      (1 / (2 * ε)) := fun wx hwx ↦
    ⟨mem_girgWNGTupleSet.mp (hsub n hwx),
      fun _ ↦ (unitAddTorus_norm_sub_le_half hd _ _).trans hRx_ge_half⟩
  have hvar := variance_girgTupleCliqueCount_bounded_le hd hw₀ hτ₁ γ (n := n) hk₁ (by positivity)
    (hS n) hSn_sub
  have hmin1 : min (1 : ℝ) (4 * (1 / (2 * ε))) = 1 :=
    min_eq_left (by rw [show 4 * (1 / (2 * ε)) = 2 / ε by ring, le_div_iff₀ hε₀]; linarith)
  have hpw_le : (paretoMeasure w₀ (τ - 1)).real (girgScaleInterval w₀ τ n ε (1 / 2)) ≤
      Cw * (n : ℝ) ^ ((1 - τ) / 2) := by
    set a := ε ^ 2 * Real.sqrt (girgMean w₀ τ * (n : ℝ))
    have ha_eq : a = (ε ^ 2 * Real.sqrt (girgMean w₀ τ)) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      dsimp only [a]; rw [Real.sqrt_mul hμ.le, Real.sqrt_eq_rpow (n : ℝ)]; ring
    have hwa : w₀ ≤ a := by have h1 := (div_le_iff₀ (by positivity)).mp hn_w; rw [ha_eq]; linarith
    have hIoi : girgScaleInterval w₀ τ n ε (1 / 2) ⊆ Set.Ioi a := by
      rw [girgScaleInterval_half]; intro w hw
      exact (mul_lt_mul_of_pos_right (by nlinarith : ε ^ 2 < ε)
        (Real.sqrt_pos.mpr (mul_pos hμ hn_pos))).trans_le hw.1
    refine (measureReal_mono hIoi).trans ((paretoMeasure_real_Ioi a hw₀ hτ₁ hwa).trans ?_).le
    rw [ha_eq, show w₀ / (ε ^ 2 * Real.sqrt (girgMean w₀ τ) * (n : ℝ) ^ (1 / 2 : ℝ)) =
      (w₀ / (ε ^ 2 * Real.sqrt (girgMean w₀ τ))) * ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ by ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_neg hn_pos.le,
      ← Real.rpow_mul hn_pos.le, show -(1 / 2 : ℝ) * (τ - 1) = (1 - τ) / 2 by ring]
  refine (div_le_iff₀ (sq_pos_of_pos (Real.rpow_pos_of_pos hn_pos _))).mpr (hvar.trans ?_)
  dsimp only [Ctot]; rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  rw [hmin1, one_pow, one_pow, mul_one]
  have hm_le : (m : ℝ) ≤ 2 * (k : ℝ) - 1 := by
    have hcast : (m : ℝ) + 1 ≤ 2 * (k : ℝ) := by
      exact_mod_cast (by have := (Finset.mem_Icc.mp hm).2; omega : m + 1 ≤ 2 * k)
    linarith
  have hpow_m : ((paretoMeasure w₀ (τ - 1)).real (girgScaleInterval w₀ τ n ε (1 / 2))) ^ m ≤
      Cw ^ m * (n : ℝ) ^ ((m : ℝ) * (1 - τ) / 2) := by
    refine (pow_le_pow_left₀ measureReal_nonneg hpw_le m).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]; congr 2; ring
  have hrpow_m_le : (n : ℝ) ^ ((m : ℝ) + (m : ℝ) * (1 - τ) / 2) ≤
      (n : ℝ) ^ (-((3 - τ) / 2)) * ((n : ℝ) ^ ((3 - τ) * (k : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
    refine Real.rpow_le_rpow_of_exponent_le hn_ge_one ?_
    push_cast; nlinarith [sub_pos.mpr hτ₃]
  calc (m.choose k : ℝ) ^ 2 * (n : ℝ) ^ m *
          ((paretoMeasure w₀ (τ - 1)).real (girgScaleInterval w₀ τ n ε (1 / 2))) ^ m
      ≤ (m.choose k : ℝ) ^ 2 * (n : ℝ) ^ m * (Cw ^ m * (n : ℝ) ^ ((m : ℝ) * (1 - τ) / 2)) :=
        mul_le_mul_of_nonneg_left hpow_m (by positivity)
    _ = (m.choose k : ℝ) ^ 2 * Cw ^ m * (n : ℝ) ^ ((m : ℝ) + (m : ℝ) * (1 - τ) / 2) := by
        rw [Real.rpow_add hn_pos, Real.rpow_natCast]; ring
    _ ≤ (m.choose k : ℝ) ^ 2 * Cw ^ m *
          ((n : ℝ) ^ (-((3 - τ) / 2)) * ((n : ℝ) ^ ((3 - τ) * (k : ℝ) / 2)) ^ 2) :=
        mul_le_mul_of_nonneg_left hrpow_m_le (by positivity)
    _ = (m.choose k : ℝ) ^ 2 * Cw ^ m * (n : ℝ) ^ (-((3 - τ) / 2)) *
          ((n : ℝ) ^ ((3 - τ) * (k : ℝ) / 2)) ^ 2 := by ring

private lemma variance_girgTupleCliqueCount_of_subset_wg_div_tendsto {d : ℕ} (hd : 0 < d)
    {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (γ : ℝ) {k : ℕ} (hk₁ : 1 ≤ k)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {S : ℕ → Set (GirgAttrSpace d k)}
    (hS : ∀ n, MeasurableSet (S n)) (hsub : ∀ n, S n ⊆ girgWGTupleSet d w₀ τ n k ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ variance (girgTupleCliqueCount (S n)) (girgMeasure d w₀ τ γ n) / (n : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
  have hμ : 0 < girgMean w₀ τ := by linarith [hw₀, girgMean_gt_two_mul hw₀ hτ₂ hτ₃]
  have hτ₁ : 1 < τ := by linarith
  let _ := isProbabilityMeasure_paretoMeasure hw₀ (sub_pos.mpr hτ₁)
  set Cx := (4 / ε) ^ d / girgMean w₀ τ
  set Ctot := ∑ m ∈ Finset.Icc k (2 * k - 1), (m.choose k : ℝ) ^ 2 * Cx ^ (m - 1)
  have hupper_tend : Filter.Tendsto (fun n : ℕ ↦ Ctot * (1 / (n : ℝ))) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).const_mul Ctot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend
    (Eventually.of_forall fun _ ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn₁
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn₁
  set s := (girgMean w₀ τ * (n : ℝ)) ^ (-(1 / (d : ℝ)))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (mul_pos hμ hn_pos) _
  set Rx := s / ε
  have hRx_nn : 0 ≤ Rx :=
    hs_pos.le.trans ((le_div_iff₀ hε₀).mpr (mul_le_of_le_one_right hs_pos.le hε₁.le))
  have hSn_sub : S n ⊆ girgBoundedTupleSet d k Set.univ Rx := fun wx hwx ↦
    ⟨fun _ ↦ trivial, fun i ↦ by
      rw [unitAddTorus_norm_sub_eq_sup' hd]
      refine Finset.sup'_le _ _ fun h _ ↦ ?_
      have hih := mem_girgWGTupleSet.mp (hsub n hwx) i h
      rw [girgScaleInterval_def] at hih; exact hih.2⟩
  have hvar := variance_girgTupleCliqueCount_bounded_le hd hw₀ hτ₁ γ (n := n) hk₁ hRx_nn
    (hS n) hSn_sub
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h4Rx_pow : (min 1 (4 * Rx)) ^ d ≤ Cx * ((n : ℝ))⁻¹ := by
    refine (pow_le_pow_left₀ (le_min zero_le_one (by positivity))
      (min_le_right 1 (4 * Rx)) d).trans_eq ?_
    dsimp only [Rx, s, Cx]
    rw [show 4 * ((girgMean w₀ τ * (n : ℝ)) ^ (-(1 / (d : ℝ))) / ε) =
      (4 / ε) * (girgMean w₀ τ * (n : ℝ)) ^ (-(1 / (d : ℝ))) by ring, mul_pow,
      ← Real.rpow_natCast ((girgMean w₀ τ * (n : ℝ)) ^ _), ← Real.rpow_mul (mul_pos hμ hn_pos).le,
      show -(1 / (d : ℝ)) * (d : ℝ) = -1 by field_simp [hd_ne], Real.rpow_neg_one]
    field_simp [hμ.ne', hn_pos.ne']
  refine (div_le_iff₀ (sq_pos_of_pos hn_pos)).mpr (hvar.trans ?_)
  rw [show Ctot * (1 / (n : ℝ)) * (n : ℝ) ^ 2 = Ctot * (n : ℝ) by field_simp [hn_pos.ne']]
  dsimp only [Ctot]; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  have hm_ge1 : 1 ≤ m := hk₁.trans (Finset.mem_Icc.mp hm).1
  rw [probReal_univ, one_pow, mul_one]
  calc (m.choose k : ℝ) ^ 2 * (n : ℝ) ^ m * ((min 1 (4 * Rx)) ^ d) ^ (m - 1)
      ≤ (m.choose k : ℝ) ^ 2 * (n : ℝ) ^ m * (Cx * ((n : ℝ))⁻¹) ^ (m - 1) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (pow_nonneg (le_min zero_le_one (by positivity)) d) h4Rx_pow (m - 1))
          (by positivity)
    _ = (m.choose k : ℝ) ^ 2 * Cx ^ (m - 1) *
          ((n : ℝ) ^ ((m - 1) + 1) * (((n : ℝ))⁻¹) ^ (m - 1)) := by
        rw [mul_pow, Nat.sub_add_cancel hm_ge1]; ring
    _ = (m.choose k : ℝ) ^ 2 * Cx ^ (m - 1) * (n : ℝ) := by
        rw [pow_succ (n : ℝ) (m - 1), inv_pow]; field_simp [pow_ne_zero (m - 1) hn_pos.ne']

/-- Rescaled variance decay of the typical non-geometric $k$-clique count
$N(\mathcal{K}_k, W^{\mathrm{NG}}(\varepsilon))$:
$\mathrm{Var}(N(\mathcal{K}_k, W^{\mathrm{NG}}(\varepsilon))) / (n^{(3 - \tau) k / 2})^2 \to 0$ as
$n \to \infty$ for $d > 0$, $w_0 > 0$, $\tau \in (2, 3)$, $k \ge 1$, and $\varepsilon \in (0, 1)$.
-/
theorem variance_girgWNGCliqueCount_div_tendsto {d : ℕ} (hd : 0 < d) {w₀ τ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (γ : ℝ) {k : ℕ} (hk₁ : 1 ≤ k) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ variance (girgWNGCliqueCount d w₀ τ n k ε) (girgMeasure d w₀ τ γ n) /
        ((n : ℝ) ^ ((3 - τ) * (k : ℝ) / 2)) ^ 2)
      Filter.atTop (nhds 0) := by
  simp_rw [show ∀ n, girgWNGCliqueCount d w₀ τ n k ε =
    girgTupleCliqueCount (girgWNGTupleSet d w₀ τ n k ε) from
    fun n ↦ funext (girgWNGCliqueCount_def d w₀ τ n k ε)]
  exact variance_girgTupleCliqueCount_of_subset_wng_div_tendsto hd hw₀ hτ₂ hτ₃ γ hk₁ hε₀ hε₁
    (fun n ↦ measurableSet_girgWNGTupleSet d w₀ τ n k ε) fun _ ↦ Subset.rfl

/-- Rescaled variance decay of the typical geometric $k$-clique count
$N(\mathcal{K}_k, W^{\mathrm{G}}(\varepsilon))$:
$\mathrm{Var}(N(\mathcal{K}_k, W^{\mathrm{G}}(\varepsilon))) / n^2 \to 0$ as $n \to \infty$ for
$d > 0$, $w_0 > 0$, $\tau \in (2, 3)$, $k \ge 1$, and $\varepsilon \in (0, 1)$. -/
theorem variance_girgWGCliqueCount_div_tendsto {d : ℕ} (hd : 0 < d) {w₀ τ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (γ : ℝ) {k : ℕ} (hk₁ : 1 ≤ k) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ variance (girgWGCliqueCount d w₀ τ n k ε) (girgMeasure d w₀ τ γ n) /
        (n : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
  simp_rw [show ∀ n, girgWGCliqueCount d w₀ τ n k ε =
    girgTupleCliqueCount (girgWGTupleSet d w₀ τ n k ε) from
    fun n ↦ funext (girgWGCliqueCount_def d w₀ τ n k ε)]
  exact variance_girgTupleCliqueCount_of_subset_wg_div_tendsto hd hw₀ hτ₂ hτ₃ γ hk₁ hε₀ hε₁
    (fun n ↦ measurableSet_girgWGTupleSet d w₀ τ n k ε) fun _ ↦ Subset.rfl

/-! ### 2. Self-Averaging, Relative Concentration & Probabilistic Lower Bounds -/

private lemma girgOptAlpha_nonneg (τ : ℝ) (k : ℕ) (i : Fin k) : 0 ≤ girgOptAlpha τ k i := by
  rw [girgOptAlpha_def]; dsimp only; rw [girgOptAlphaScalar_def]; split_ifs <;> norm_num

private lemma girgOptBeta_nonpos (d : ℕ) (τ : ℝ) (k : ℕ) (i : {i : Fin k // 0 < i.1})
    (h : Fin d) : girgOptBeta d τ k i h ≤ 0 := by
  rw [girgOptBeta_def]; dsimp only; rw [girgOptBetaScalar_def]
  split_ifs
  · exact le_rfl
  · exact neg_nonpos.mpr (by positivity)

private lemma card_posFin_local (k : ℕ) : Fintype.card {i : Fin k // 0 < i.1} = k - 1 := by
  cases k with
  | zero =>
    have _ : IsEmpty {i : Fin 0 // 0 < i.1} := ⟨fun i ↦ i.1.elim0⟩
    exact Fintype.card_eq_zero
  | succ m =>
    simpa using (Fintype.card_congr
      { toFun := fun j : Fin m ↦ (⟨j.succ, Fin.succ_pos j⟩ : {i : Fin (m + 1) // 0 < i.1})
        invFun := fun i ↦ i.1.pred (Fin.pos_iff_ne_zero.mp i.2)
        left_inv := fun j ↦ Fin.pred_succ j
        right_inv := fun i ↦ Subtype.ext (Fin.succ_pred i.1 (Fin.pos_iff_ne_zero.mp i.2)) }).symm

private lemma girgExponent_opt_of_not_gt {d : ℕ} (hd : 0 < d) {τ : ℝ} (γ : ℝ) {k : ℕ}
    (hk₁ : 1 ≤ k) (hnot : ¬ ((k : ℝ) > 2 / (3 - τ))) :
    girgExponent d τ γ k (girgOptAlpha τ k) (girgOptBeta d τ k) = 1 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [girgExponent_of_pos hd, girgOptAlpha_def, girgOptBeta_def, girgOptAlphaScalar_def,
    girgOptBetaScalar_def, ite_eq_right_iff.mpr (fun hp ↦ (hnot hp).elim),
    ite_eq_right_iff.mpr (fun hp ↦ (hnot hp).elim)]
  have hpair : ∀ p ∈ (girgOffDiagPairs k).attach, γ * min ((0 : ℝ) + 0 - 1 - (d : ℝ) *
      (if hp1 : 0 < p.1.1.1 then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
        (fun _ : Fin d ↦ max (-(1 / (d : ℝ))) (-(1 / (d : ℝ))))
      else Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
        (fun _ : Fin d ↦ -(1 / (d : ℝ))))) 0 = 0 := by
    intro p _; simp_rw [max_self, Finset.sup'_const]
    have hval : (0 : ℝ) + 0 - 1 - (d : ℝ) * (-(1 / (d : ℝ))) = 0 := by field_simp [hd_ne]; ring
    split_ifs <;> rw [hval, min_self, mul_zero]
  rw [Finset.sum_eq_zero hpair]
  simp only [Finset.sum_const_zero, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, card_posFin_local, nsmul_eq_mul]
  rw [Nat.cast_sub hk₁, Nat.cast_one]; field_simp [hd_ne]; ring

/-- Eventual strict positivity of
$\mathbb{E}[N(\mathcal{K}_k, M_\varepsilon^{(\alpha^*, \beta^*)})]$ for $d > 0$, $w_0 > 0$,
$\tau \in (2, 3)$, $\gamma > 1$, $k \ge 1$, $0 < \varepsilon < 1 / 2$, and $\varepsilon w_0 < 1$. -/
theorem girgLocalizedCliqueCount_opt_integral_pos {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ}
    (hw₀ : 0 < w₀) (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k) {ε : ℝ}
    (hε₀ : 0 < ε) (hε_half : ε < 1 / 2) (hε_w₀ : ε * w₀ < 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      0 < ∫ ω, girgLocalizedCliqueCount d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k) ω
        ∂girgMeasure d w₀ τ γ n := by
  obtain ⟨c, hc_pos, hev⟩ := thm_lowerbound_expected hd hw₀ hτ₂ hτ₃ hγ hk₁ hε₀ hε_half hε_w₀
    (girgOptAlpha_nonneg τ k) (girgOptBeta_nonpos d τ k)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hev] with n hn₁ hn_le
  exact (mul_pos hc_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn₁) _)).trans_le hn_le

/-- Self-averaging of the optimal localized $k$-clique count
$N(\mathcal{K}_k, M_\varepsilon^{(\alpha^*, \beta^*)})$:
$\mathrm{Var}(N(\mathcal{K}_k, M_\varepsilon^{(\alpha^*, \beta^*)})) /
\mathbb{E}[N(\mathcal{K}_k, M_\varepsilon^{(\alpha^*, \beta^*)})]^2 \to 0$ as $n \to \infty$. -/
theorem lemma_selfaveraging {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀) (hτ₂ : 2 < τ)
    (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k) {ε : ℝ} (hε₀ : 0 < ε)
    (hε_half : ε < 1 / 2) (hε_w₀ : ε * w₀ < 1) :
    Filter.Tendsto
      (fun n : ℕ ↦
        variance (girgLocalizedCliqueCount d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k))
            (girgMeasure d w₀ τ γ n) /
          (∫ ω, girgLocalizedCliqueCount d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k) ω
            ∂girgMeasure d w₀ τ γ n) ^ 2)
      Filter.atTop (nhds 0) := by
  have hε₁ : ε < 1 := by linarith
  obtain ⟨c, hc_pos, hev⟩ := thm_lowerbound_expected hd hw₀ hτ₂ hτ₃ hγ hk₁ hε₀ hε_half hε_w₀
    (girgOptAlpha_nonneg τ k) (girgOptBeta_nonpos d τ k)
  set S : ℕ → Set (GirgAttrSpace d k) := fun n ↦
    girgLocalizedTupleSet d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k)
  set f_opt := girgExponent d τ γ k (girgOptAlpha τ k) (girgOptBeta d τ k)
  have hfn : ∀ n, girgLocalizedCliqueCount d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k) =
      girgTupleCliqueCount (S n) :=
    fun n ↦ funext (girgLocalizedCliqueCount_def d w₀ τ n k ε _ _)
  have hvar_scaled : Filter.Tendsto
      (fun n : ℕ ↦ variance (girgTupleCliqueCount (S n)) (girgMeasure d w₀ τ γ n) /
        ((n : ℝ) ^ f_opt) ^ 2) Filter.atTop (nhds 0) := by
    by_cases hk : (k : ℝ) > 2 / (3 - τ)
    · rw [show f_opt = (3 - τ) * (k : ℝ) / 2 from girgExponent_opt_ng hd γ hk]
      refine variance_girgTupleCliqueCount_of_subset_wng_div_tendsto hd hw₀ hτ₂ hτ₃ γ hk₁ hε₀ hε₁
        (fun n ↦ measurableSet_girgLocalizedTupleSet ..) fun n wx hwx ↦ ?_
      rw [mem_girgWNGTupleSet]; intro i
      have hi := (mem_girgLocalizedTupleSet.mp hwx).1 i
      rwa [girgOptAlpha_def, girgOptAlphaScalar_def,
        ite_eq_left_iff.mpr fun hn ↦ (hn hk).elim] at hi
    · have hf : f_opt = 1 := girgExponent_opt_of_not_gt hd γ hk₁ hk
      rw [show (fun n : ℕ ↦ variance (girgTupleCliqueCount (S n)) (girgMeasure d w₀ τ γ n) /
            ((n : ℝ) ^ f_opt) ^ 2) =
          (fun n : ℕ ↦ variance (girgTupleCliqueCount (S n)) (girgMeasure d w₀ τ γ n) /
            (n : ℝ) ^ 2) by ext n; rw [hf, Real.rpow_one]]
      refine variance_girgTupleCliqueCount_of_subset_wg_div_tendsto hd hw₀ hτ₂ hτ₃ γ hk₁ hε₀ hε₁
        (fun n ↦ measurableSet_girgLocalizedTupleSet ..) fun n wx hwx ↦ ?_
      rw [mem_girgWGTupleSet]; intro i h
      have hih := (mem_girgLocalizedTupleSet.mp hwx).2 i h
      rwa [girgOptBeta_def, girgOptBetaScalar_def,
        ite_eq_right_iff.mpr fun hp ↦ (hk hp).elim] at hih
  have hupper_tend : Filter.Tendsto
      (fun n : ℕ ↦ (1 / c ^ 2) * (variance (girgTupleCliqueCount (S n)) (girgMeasure d w₀ τ γ n) /
        ((n : ℝ) ^ f_opt) ^ 2)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hvar_scaled.const_mul (1 / c ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend
    (Eventually.of_forall fun _ ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), hev] with n hn₁ hn_le
  have hbase_pos : 0 < c * (n : ℝ) ^ f_opt :=
    mul_pos hc_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn₁) _)
  have hsq_le : (c * (n : ℝ) ^ f_opt) ^ 2 ≤
      (∫ ω, girgTupleCliqueCount (S n) ω ∂girgMeasure d w₀ τ γ n) ^ 2 := by
    rw [← hfn n]; exact pow_le_pow_left₀ hbase_pos.le hn_le 2
  rw [hfn n]
  exact (div_le_div_of_nonneg_left (variance_nonneg _ _) (sq_pos_of_pos hbase_pos)
    hsq_le).trans_eq (by ring)

/-- Chebyshev relative concentration of the optimal localized $k$-clique count around its mean:
for every $\delta > 0$,
$\mathbb{P}(|N(\mathcal{K}_k, M_\varepsilon^{(\alpha^*, \beta^*)}) /
\mathbb{E}[N(\mathcal{K}_k, M_\varepsilon^{(\alpha^*, \beta^*)})] - 1| > \delta) \to 0$. -/
theorem girgLocalizedCliqueCount_rel_conc {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k) {ε : ℝ} (hε₀ : 0 < ε)
    (hε_half : ε < 1 / 2) (hε_w₀ : ε * w₀ < 1) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (girgMeasure d w₀ τ γ n).real
        {ω | δ < |girgLocalizedCliqueCount d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k) ω /
          (∫ ω', girgLocalizedCliqueCount d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k) ω'
            ∂girgMeasure d w₀ τ γ n) - 1|})
      Filter.atTop (nhds 0) := by
  have hτ₁ : 1 < τ := by linarith
  have hself := lemma_selfaveraging hd hw₀ hτ₂ hτ₃ hγ hk₁ hε₀ hε_half hε_w₀
  have hupper : Filter.Tendsto
      (fun n : ℕ ↦ (1 / δ ^ 2) *
        (variance (girgLocalizedCliqueCount d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k))
            (girgMeasure d w₀ τ γ n) /
          (∫ ω, girgLocalizedCliqueCount d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k) ω
            ∂girgMeasure d w₀ τ γ n) ^ 2))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hself.const_mul (1 / δ ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun n ↦ by
      let _ := isProbabilityMeasure_girgMeasure (d := d) hw₀ hτ₁ γ n
      exact measureReal_nonneg) ?_
  filter_upwards [girgLocalizedCliqueCount_opt_integral_pos hd hw₀ hτ₂ hτ₃ hγ hk₁ hε₀ hε_half
    hε_w₀] with n hm_pos
  let μ := girgMeasure d w₀ τ γ n
  let _ := isProbabilityMeasure_girgMeasure (d := d) hw₀ hτ₁ γ n
  set X := girgLocalizedCliqueCount d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k)
  set m := ∫ ω', X ω' ∂μ
  have hX_lp : MemLp X 2 μ := by
    rw [show X = girgTupleCliqueCount
      (girgLocalizedTupleSet d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k)) from
      funext (girgLocalizedCliqueCount_def d w₀ τ n k ε _ _)]
    exact memLp_girgTupleCliqueCount (measurableSet_girgLocalizedTupleSet ..) μ
  have hsub : {ω | δ < |X ω / m - 1|} ⊆ {ω | δ * m ≤ |X ω - m|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [show X ω / m - 1 = (X ω - m) / m by field_simp [hm_pos.ne'], abs_div, abs_of_pos hm_pos,
      lt_div_iff₀ hm_pos] at hω
    exact hω.le
  exact (measureReal_mono hsub).trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (meas_ge_le_variance_div_sq hX_lp (mul_pos hδ hm_pos))).trans_eq
    ((ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))).trans (by ring)))

/-- Probabilistic lower bound for the optimal localized $k$-clique count at fixed $\varepsilon$:
for $d > 0$, $w_0 > 0$, $\tau \in (2, 3)$, $\gamma > 1$, $k \ge 1$, $0 < \varepsilon < 1 / 2$,
and $\varepsilon w_0 < 1$, there exists $c > 0$ such that
$\mathbb{P}(N(\mathcal{K}_k, M_\varepsilon^{(\alpha^*, \beta^*)}) /
n^{f(\alpha^*, \beta^*)} \le c) \to 0$. -/
theorem thm_lowerbound_prob {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀) (hτ₂ : 2 < τ)
    (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k) {ε : ℝ} (hε₀ : 0 < ε)
    (hε_half : ε < 1 / 2) (hε_w₀ : ε * w₀ < 1) :
    ∃ c > 0, Filter.Tendsto
      (fun n : ℕ ↦ (girgMeasure d w₀ τ γ n).real
        {ω | girgLocalizedCliqueCount d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k) ω /
          (n : ℝ) ^ girgExponent d τ γ k (girgOptAlpha τ k) (girgOptBeta d τ k) ≤ c})
      Filter.atTop (nhds 0) := by
  have hτ₁ : 1 < τ := by linarith
  obtain ⟨c₀, hc₀_pos, hev⟩ := thm_lowerbound_expected hd hw₀ hτ₂ hτ₃ hγ hk₁ hε₀ hε_half hε_w₀
    (girgOptAlpha_nonneg τ k) (girgOptBeta_nonpos d τ k)
  refine ⟨c₀ / 4, by positivity, ?_⟩
  have hconc := girgLocalizedCliqueCount_rel_conc hd hw₀ hτ₂ hτ₃ hγ hk₁ hε₀ hε_half hε_w₀
    (δ := (1 / 2 : ℝ)) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconc
    (Eventually.of_forall fun n ↦ by
      let _ := isProbabilityMeasure_girgMeasure (d := d) hw₀ hτ₁ γ n
      exact measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), hev] with n hn₁ hn_le
  let _ := isProbabilityMeasure_girgMeasure (d := d) hw₀ hτ₁ γ n
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  set X := girgLocalizedCliqueCount d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k) ω
  set f_opt := girgExponent d τ γ k (girgOptAlpha τ k) (girgOptBeta d τ k)
  set m := ∫ ω', girgLocalizedCliqueCount d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k) ω'
    ∂girgMeasure d w₀ τ γ n
  have hpow_pos : 0 < (n : ℝ) ^ f_opt := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn₁) _
  have hm_pos : 0 < m := (mul_pos hc₀_pos hpow_pos).trans_le hn_le
  have hX_le : X ≤ (1 / 4) * m :=
    ((div_le_iff₀ hpow_pos).mp hω).trans ((by ring : (c₀ / 4) * (n : ℝ) ^ f_opt =
      (1 / 4) * (c₀ * (n : ℝ) ^ f_opt)).le.trans (mul_le_mul_of_nonneg_left hn_le (by norm_num)))
  have hdiv_le : X / m ≤ 1 / 4 := (div_le_iff₀ hm_pos).mpr (by linarith)
  linarith [neg_le_abs (X / m - 1)]

/-- Uniform probabilistic lower bound on $(0, \varepsilon_0]$: for any $\varepsilon_0$ satisfying
$0 < \varepsilon_0 < 1 / 2$ and $\varepsilon_0 w_0 < 1$, a single constant $c > 0$ satisfies
$\mathbb{P}(N(\mathcal{K}_k, M_\varepsilon^{(\alpha^*, \beta^*)}) /
n^{f(\alpha^*, \beta^*)} \le c) \to 0$ simultaneously for every
$\varepsilon \in (0, \varepsilon_0]$. -/
theorem thm_lowerbound_prob_uniform {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hε₀_half : ε₀ < 1 / 2) (hε₀_w₀ : ε₀ * w₀ < 1) :
    ∃ c > 0, ∀ ε ∈ Set.Ioc 0 ε₀, Filter.Tendsto
      (fun n : ℕ ↦ (girgMeasure d w₀ τ γ n).real
        {ω | girgLocalizedCliqueCount d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k) ω /
          (n : ℝ) ^ girgExponent d τ γ k (girgOptAlpha τ k) (girgOptBeta d τ k) ≤ c})
      Filter.atTop (nhds 0) := by
  have hτ₁ : 1 < τ := by linarith
  obtain ⟨c, hc_pos, hc_tend⟩ := thm_lowerbound_prob hd hw₀ hτ₂ hτ₃ hγ hk₁ hε₀ hε₀_half hε₀_w₀
  refine ⟨c, hc_pos, fun ε hε ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc_tend
    (fun n ↦ by
      let _ := isProbabilityMeasure_girgMeasure (d := d) hw₀ hτ₁ γ n
      exact measureReal_nonneg) fun n ↦ ?_
  let _ := isProbabilityMeasure_girgMeasure (d := d) hw₀ hτ₁ γ n
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hscale_sub : ∀ η : ℝ, girgScaleInterval w₀ τ n ε₀ η ⊆ girgScaleInterval w₀ τ n ε η := by
    intro η x hx; rw [girgScaleInterval_def] at hx ⊢
    have hs_nn : 0 ≤ (girgMean w₀ τ * (n : ℝ)) ^ η :=
      Real.rpow_nonneg (mul_nonneg (girgMean_nonneg hw₀.le hτ₂) (Nat.cast_nonneg n)) η
    exact ⟨(mul_le_mul_of_nonneg_right hε.2 hs_nn).trans hx.1,
      hx.2.trans (div_le_div_of_nonneg_left hs_nn hε.1 hε.2)⟩
  have htuple_sub :
      girgLocalizedTupleSet d w₀ τ n k ε₀ (girgOptAlpha τ k) (girgOptBeta d τ k) ⊆
        girgLocalizedTupleSet d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k) := by
    intro wx hwx; rw [mem_girgLocalizedTupleSet] at hwx ⊢
    exact ⟨fun i ↦ hscale_sub _ (hwx.1 i), fun i h ↦ hscale_sub _ (hwx.2 i h)⟩
  have hcount_le :
      girgLocalizedCliqueCount d w₀ τ n k ε₀ (girgOptAlpha τ k) (girgOptBeta d τ k) ω ≤
        girgLocalizedCliqueCount d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k) ω := by
    rw [girgLocalizedCliqueCount_def, girgLocalizedCliqueCount_def]
    exact girgTupleCliqueCount_mono htuple_sub ω
  exact (div_le_div_of_nonneg_right hcount_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans hω

/-- Probabilistic $\Omega_{\mathbb{P}}$ form of the localized $k$-clique lower bound:
$N(\mathcal{K}_k, M_\varepsilon^{(\alpha^*, \beta^*)}) = \Omega_{\mathbb{P}}(n^{f(\alpha^*,
\beta^*)})$. -/
theorem thm_lowerbound_isBigOmegaInProb {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k) {ε : ℝ} (hε₀ : 0 < ε)
    (hε_half : ε < 1 / 2) (hε_w₀ : ε * w₀ < 1) :
    IsBigOmegaInProb Filter.atTop (fun n ↦ girgMeasure d w₀ τ γ n)
      (fun n ↦ girgLocalizedCliqueCount d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k))
      (fun n ↦ (n : ℝ) ^ girgExponent d τ γ k (girgOptAlpha τ k) (girgOptBeta d τ k)) := by
  obtain ⟨c, hc_pos, htend⟩ := thm_lowerbound_prob hd hw₀ hτ₂ hτ₃ hγ hk₁ hε₀ hε_half hε_w₀
  exact isBigOmegaInProb_of_prob_le_tendsto hc_pos htend

end Papers.arxiv_2106_01875

end

end
