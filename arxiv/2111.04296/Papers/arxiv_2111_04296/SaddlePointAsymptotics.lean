module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Yaskov, "Marchenko-Pastur law for a
   random tensor model", arXiv:2111.04296, https://arxiv.org/abs/2111.04296, DOI:
   https://doi.org/10.1214/23-ecp527. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04296.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.IdentDistrib
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Order.IntermediateValue

/-!
# Saddle-Point Asymptotics for Elementary Symmetric Random Polynomials (`arXiv:2111.04296`)

This module defines the saddle-point radius associated with `n` nonnegative variables and order
`d`, proves its existence, uniqueness, positivity, and measurability, and establishes the
saddle-point asymptotic representation (Lemma 2.5) of Yaskov (*Electron. Commun. Probab.* **28**,
2023, `arXiv:2111.04296`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_04296.saddlePointRadius`: unique positive root `ρ > 0` of
  `∑ k ∈ Finset.range n, ρ / (z k + ρ) = n - d` on nonnegative inputs when unique, else `1`.
* `Papers.arxiv_2111_04296.saddlePointRadius_pos`: positivity `0 < saddlePointRadius n d z`.
* `Papers.arxiv_2111_04296.saddlePointRadius_spec`: saddle-point equation when `0 < d`, `d < n`,
  `∀ k < n, 0 ≤ z k`, and fewer than `n - d` coordinates vanish.
* `Papers.arxiv_2111_04296.measurable_saddlePointRadius`: measurability of `saddlePointRadius`.
* `Papers.arxiv_2111_04296.saddlePointRadius_mul_div_tendstoInMeasure`: convergence in
  probability `ρ d / n → 1` for i.i.d. nonnegative unit-mean random variables.
* `Papers.arxiv_2111_04296.lemma_2_5`: saddle-point logarithmic asymptotic expansion of
  `S_n^{(d)} / n.choose d` when `d^2 = o(n)` and `d → ∞`.

## Source correspondence

* `main.tex`: Lemma 2.5 (equation (4), lines 163–169, where line 163 writes "Theorem 2.3" in
  place of Theorem 2.4) and Supplementary Material proof (equation (14), lines 367–419).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2111_04296

/-! ### Saddle-point radius: existence, uniqueness, positivity, and measurability -/

private def saddleSum (n : ℕ) (z : ℕ → ℝ) (ρ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, ρ / (z k + ρ)

private lemma saddleSum_eq_card_add_pos (n : ℕ) (z : ℕ → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    saddleSum n z ρ = ((Finset.filter (fun k ↦ z k = 0) (Finset.range n)).card : ℝ) +
      ∑ k ∈ Finset.filter (fun k ↦ z k ≠ 0) (Finset.range n), ρ / (z k + ρ) := by
  unfold saddleSum
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun k ↦ z k = 0)]
  congr 1
  have h1 : ∀ k ∈ Finset.filter (fun k ↦ z k = 0) (Finset.range n), ρ / (z k + ρ) = 1 :=
    fun k hk ↦ by rw [(Finset.mem_filter.1 hk).2, zero_add, div_self hρ.ne']
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma strictMonoOn_saddleSum {n : ℕ} {z : ℕ → ℝ} (hz : ∀ k < n, 0 ≤ z k)
    (hcard : (Finset.filter (fun k ↦ z k = 0) (Finset.range n)).card < n) :
    StrictMonoOn (saddleSum n z) (Ioi 0) := by
  intro r₁ (hr₁ : 0 < r₁) r₂ (hr₂ : 0 < r₂) hlt
  have ⟨k₀, hk₀, hzk₀_ne⟩ : ∃ k ∈ Finset.range n, z k ≠ 0 := by
    by_contra! hall
    rw [Finset.filter_eq_self.2 hall, Finset.card_range] at hcard; exact lt_irrefl _ hcard
  refine Finset.sum_lt_sum (fun k hk ↦ ?_) ⟨k₀, hk₀, ?_⟩
  · have := hz k (Finset.mem_range.1 hk)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · have : 0 < z k₀ := lt_of_le_of_ne (hz k₀ (Finset.mem_range.1 hk₀)) (Ne.symm hzk₀_ne)
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma continuousOn_saddleSum {n : ℕ} {z : ℕ → ℝ} (hz : ∀ k < n, 0 ≤ z k) :
    ContinuousOn (saddleSum n z) (Ioi 0) :=
  continuousOn_finsetSum _ fun k hk ↦ continuousOn_id.div (continuousOn_const.add continuousOn_id)
    fun r hr ↦ by linarith [hz k (Finset.mem_range.1 hk), show (0 : ℝ) < r from hr]

private lemma tendsto_saddleSum_nhdsGT_zero {n : ℕ} {z : ℕ → ℝ} (hz : ∀ k < n, 0 ≤ z k) :
    Tendsto (saddleSum n z) (𝓝[>] 0)
      (𝓝 ((Finset.filter (fun k ↦ z k = 0) (Finset.range n)).card : ℝ)) := by
  have heq : saddleSum n z =ᶠ[𝓝[>] 0] fun ρ ↦
      ((Finset.filter (fun k ↦ z k = 0) (Finset.range n)).card : ℝ) +
      ∑ k ∈ Finset.filter (fun k ↦ z k ≠ 0) (Finset.range n), ρ / (z k + ρ) := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ; exact saddleSum_eq_card_add_pos n z hρ
  rw [tendsto_congr' heq]
  simpa using tendsto_const_nhds.add (tendsto_finsetSum
    (Finset.filter (fun k ↦ z k ≠ 0) (Finset.range n)) (x := 𝓝[>] (0 : ℝ)) (a := fun _ ↦ (0 : ℝ))
    fun k hk ↦ by
      obtain ⟨hk_mem, hzk_ne⟩ := Finset.mem_filter.1 hk
      have : 0 < z k := lt_of_le_of_ne (hz k (Finset.mem_range.1 hk_mem)) (Ne.symm hzk_ne)
      have hcont : ContinuousAt (fun ρ : ℝ ↦ ρ / (z k + ρ)) 0 :=
        continuousAt_id.div (continuousAt_const.add continuousAt_id) (by linarith)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds)

private lemma tendsto_saddleSum_atTop (n : ℕ) (z : ℕ → ℝ) :
    Tendsto (saddleSum n z) atTop (𝓝 (n : ℝ)) := by
  unfold saddleSum
  rw [show (n : ℝ) = ∑ _k ∈ Finset.range n, (1 : ℝ) by simp]
  refine tendsto_finsetSum _ fun k _ ↦ ?_
  have heq : (fun ρ : ℝ ↦ ρ / (z k + ρ)) =ᶠ[atTop] fun ρ ↦ (z k / ρ + 1)⁻¹ := by
    filter_upwards [eventually_gt_atTop (max 0 (-z k))] with ρ hρ
    have hρ_pos : 0 < ρ := lt_of_le_of_lt (le_max_left _ _) hρ; field_simp [hρ_pos.ne']
  rw [tendsto_congr' heq]
  have hdiv : Tendsto (fun ρ : ℝ ↦ z k / ρ + 1) atTop (𝓝 (0 + 1)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  simpa using hdiv.inv₀ (by norm_num)

private lemma existsUnique_saddlePoint_iff {n d : ℕ} {z : ℕ → ℝ} (hz : ∀ k < n, 0 ≤ z k) :
    (∃! ρ : ℝ, 0 < ρ ∧ ∑ k ∈ Finset.range n, ρ / (z k + ρ) = (n : ℝ) - (d : ℝ)) ↔
      0 < d ∧ d < n ∧ (Finset.filter (fun k ↦ z k = 0) (Finset.range n)).card < n - d := by
  let m := (Finset.filter (fun k ↦ z k = 0) (Finset.range n)).card
  constructor
  · rintro ⟨ρ₀, ⟨hρ₀_pos, hρ₀_eq⟩, huniq⟩
    have hex_ne : (Finset.filter (fun k ↦ z k ≠ 0) (Finset.range n)).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hconst : ∀ ρ > 0, ∑ k ∈ Finset.range n, ρ / (z k + ρ) = (n : ℝ) := fun ρ hρ ↦ by
        have h1 : ∀ k ∈ Finset.range n, ρ / (z k + ρ) = 1 := fun k hk ↦ by
          have hzk : z k = 0 := by
            by_contra h; exact Finset.notMem_empty k (hne ▸ Finset.mem_filter.2 ⟨hk, h⟩)
          rw [hzk, zero_add, div_self hρ.ne']
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have h1 := huniq (ρ₀ + 1)
        ⟨by linarith, by linarith [hconst (ρ₀ + 1) (by linarith), hconst ρ₀ hρ₀_pos]⟩
      linarith
    have hm_lt_sum : (m : ℝ) < saddleSum n z ρ₀ := by
      rw [saddleSum_eq_card_add_pos n z hρ₀_pos]
      have hpos : 0 < ∑ k ∈ Finset.filter (fun k ↦ z k ≠ 0) (Finset.range n), ρ₀ / (z k + ρ₀) :=
        Finset.sum_pos (fun k hk ↦ div_pos hρ₀_pos
          (by linarith [hz k (Finset.mem_range.1 (Finset.mem_filter.1 hk).1)])) hex_ne
      linarith
    have hsum_lt_n : saddleSum n z ρ₀ < (n : ℝ) := by
      obtain ⟨k₀, hk₀⟩ := hex_ne
      obtain ⟨hk₀_mem, hzk₀_ne⟩ := Finset.mem_filter.1 hk₀
      have hzk₀ := lt_of_le_of_ne (hz k₀ (Finset.mem_range.1 hk₀_mem)) (Ne.symm hzk₀_ne)
      rw [show (n : ℝ) = ∑ _k ∈ Finset.range n, (1 : ℝ) by simp]
      exact Finset.sum_lt_sum
        (fun k hk ↦ (div_le_one (by linarith [hz k (Finset.mem_range.1 hk)])).2
          (by linarith [hz k (Finset.mem_range.1 hk)]))
        ⟨k₀, hk₀_mem, (div_lt_one (by linarith)).2 (by linarith)⟩
    change saddleSum n z ρ₀ = (n : ℝ) - (d : ℝ) at hρ₀_eq
    rw [hρ₀_eq] at hm_lt_sum hsum_lt_n
    have hd_lt_n : d < n :=
      Nat.cast_lt.1 (show (d : ℝ) < (n : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) m])
    rw [← Nat.cast_sub hd_lt_n.le] at hm_lt_sum
    exact ⟨Nat.cast_pos.1 (show (0 : ℝ) < (d : ℝ) by linarith), hd_lt_n, Nat.cast_lt.1 hm_lt_sum⟩
  · rintro ⟨hd_pos, hd_lt_n, hm_lt_nd⟩
    have hstrict := strictMonoOn_saddleSum hz (by omega)
    have htarget_gt : (m : ℝ) < (n : ℝ) - (d : ℝ) := by
      rw [← Nat.cast_sub hd_lt_n.le]; exact Nat.cast_lt.2 hm_lt_nd
    have htarget_lt : (n : ℝ) - (d : ℝ) < (n : ℝ) := by linarith [Nat.cast_pos (α := ℝ).2 hd_pos]
    obtain ⟨a, ha_lt, ha_pos⟩ := (((tendsto_saddleSum_nhdsGT_zero hz).eventually
      (gt_mem_nhds htarget_gt)).and self_mem_nhdsWithin).exists
    obtain ⟨b, hb_gt, hab⟩ := (((tendsto_saddleSum_atTop n z).eventually
      (lt_mem_nhds htarget_lt)).and (eventually_gt_atTop a)).exists
    obtain ⟨ρ₀, hρ₀_mem, hρ₀_eq⟩ := intermediate_value_Ioo hab.le
      ((continuousOn_saddleSum hz).mono fun r hr ↦ lt_of_lt_of_le ha_pos hr.1) ⟨ha_lt, hb_gt⟩
    exact ⟨ρ₀, ⟨lt_trans ha_pos hρ₀_mem.1, hρ₀_eq⟩, fun ρ₁ ⟨hρ₁_pos, hρ₁_eq⟩ ↦
      hstrict.injOn hρ₁_pos (lt_trans ha_pos hρ₀_mem.1) (hρ₁_eq.trans hρ₀_eq.symm)⟩

/-- The saddle-point radius associated with `n`, `d`, and `z`: on nonnegative inputs
`∀ k < n, 0 ≤ z k`, the unique positive root `ρ > 0` of
`∑ k ∈ Finset.range n, ρ / (z k + ρ) = n - d` when such a root exists, and `1` otherwise. -/
def saddlePointRadius (n d : ℕ) (z : ℕ → ℝ) : ℝ := by
  classical
  exact if h : (∀ k < n, 0 ≤ z k) ∧
      ∃! ρ : ℝ, 0 < ρ ∧ ∑ k ∈ Finset.range n, ρ / (z k + ρ) = (n : ℝ) - (d : ℝ) then
    h.2.choose
  else 1

lemma saddlePointRadius_pos (n d : ℕ) (z : ℕ → ℝ) : 0 < saddlePointRadius n d z := by
  classical
  unfold saddlePointRadius; split_ifs with h
  · exact h.2.choose_spec.1.1
  · exact one_pos

lemma saddlePointRadius_spec {n d : ℕ} {z : ℕ → ℝ}
    (hd_pos : 0 < d) (hd_lt : d < n) (hz : ∀ k < n, 0 ≤ z k)
    (hcard : (Finset.filter (fun k ↦ z k = 0) (Finset.range n)).card < n - d) :
    ∑ k ∈ Finset.range n, saddlePointRadius n d z / (z k + saddlePointRadius n d z) =
      (n : ℝ) - (d : ℝ) := by
  classical
  have hex := (existsUnique_saddlePoint_iff hz).2 ⟨hd_pos, hd_lt, hcard⟩
  unfold saddlePointRadius; split_ifs with hcond
  · exact hcond.2.choose_spec.1.2
  · exact False.elim (hcond ⟨hz, hex⟩)

private lemma saddlePointRadius_eq_one_of_not {n d : ℕ} {z : ℕ → ℝ}
    (h : ¬ (0 < d ∧ d < n ∧ (∀ k < n, 0 ≤ z k) ∧
      (Finset.filter (fun k ↦ z k = 0) (Finset.range n)).card < n - d)) :
    saddlePointRadius n d z = 1 := by
  classical
  unfold saddlePointRadius; split_ifs with hcond
  · obtain ⟨h1, h2, h3⟩ := (existsUnique_saddlePoint_iff hcond.1).1 hcond.2
    exact False.elim (h ⟨h1, h2, hcond.1, h3⟩)
  · rfl

lemma measurable_saddlePointRadius {Ω : Type*} [MeasurableSpace Ω] (n d : ℕ)
    {Z : ℕ → Ω → ℝ} (hZ : ∀ k, Measurable (Z k)) :
    Measurable (fun ω ↦ saddlePointRadius n d (fun k ↦ Z k ω)) := by
  refine measurable_of_Iic fun t ↦ ?_
  by_cases ht : t ≤ 0
  · rw [show (fun ω ↦ saddlePointRadius n d (fun k ↦ Z k ω)) ⁻¹' Iic t = ∅ by
      ext ω; simp [not_le.2 (lt_of_le_of_lt ht (saddlePointRadius_pos n d _))]]
    exact MeasurableSet.empty
  · push Not at ht
    let G : Set Ω := {ω | 0 < d ∧ d < n ∧ (∀ k < n, 0 ≤ Z k ω) ∧
      (Finset.filter (fun k ↦ Z k ω = 0) (Finset.range n)).card < n - d}
    have hG_meas : MeasurableSet G := by
      have hcard_meas : Measurable fun ω ↦
          (Finset.filter (fun k ↦ Z k ω = 0) (Finset.range n)).card := by
        simp_rw [Finset.card_filter]
        exact Finset.measurable_sum _ fun k _ ↦ Measurable.ite
          (measurableSet_eq_fun (hZ k) measurable_const) measurable_const measurable_const
      have hnonneg_meas : MeasurableSet {ω : Ω | ∀ k < n, 0 ≤ Z k ω} := by
        rw [show {ω : Ω | ∀ k < n, 0 ≤ Z k ω} = ⋂ k ∈ Finset.range n, {ω | 0 ≤ Z k ω} by
          ext ω; simp]
        exact Finset.measurableSet_biInter _ fun k _ ↦ measurableSet_le measurable_const (hZ k)
      exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        (hnonneg_meas.inter (measurableSet_lt hcard_meas measurable_const)))
    have hsum_meas : Measurable fun ω ↦ ∑ k ∈ Finset.range n, t / (Z k ω + t) :=
      Finset.measurable_sum _ fun k _ ↦ measurable_const.div ((hZ k).add measurable_const)
    have hpre : (fun ω ↦ saddlePointRadius n d (fun k ↦ Z k ω)) ⁻¹' Iic t =
        (G ∩ {ω | (n : ℝ) - (d : ℝ) ≤ ∑ k ∈ Finset.range n, t / (Z k ω + t)}) ∪
        (Gᶜ ∩ {_ω | 1 ≤ t}) := by
      ext ω; by_cases hω : ω ∈ G
      · have ⟨hd_pos, hd_lt, hz, hcard⟩ := hω
        have hiff : saddlePointRadius n d (fun k ↦ Z k ω) ≤ t ↔
            (n : ℝ) - (d : ℝ) ≤ ∑ k ∈ Finset.range n, t / (Z k ω + t) := by
          rw [← saddlePointRadius_spec hd_pos hd_lt hz hcard]
          exact ((strictMonoOn_saddleSum hz (by omega)).le_iff_le
            (saddlePointRadius_pos n d _) ht).symm
        simp [hω, hiff]
      · simp [hω, saddlePointRadius_eq_one_of_not hω]
    rw [hpre]
    exact (hG_meas.inter (measurableSet_le measurable_const hsum_meas)).union
      (hG_meas.compl.inter (MeasurableSet.const _))

/-! ### Contour representation, cubic Taylor remainder, and Gaussian saddle-point estimate -/

private def elemSymmRange (n d : ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ t ∈ (Finset.range n).powersetCard d, ∏ k ∈ t, z k

private lemma elemSymmRV_eq_elemSymmRange {Ω : Type*} (n d : ℕ) (Z : ℕ → Ω → ℝ) (ω : Ω) :
    elemSymmRV n d Z ω = elemSymmRange n d (fun k ↦ Z k ω) := by
  rw [elemSymmRV_apply, Finset.esymm_map_val, elemSymmRange]
  refine Finset.sum_bij (fun s _ ↦ s.map Fin.valEmbedding)
    (fun s hs ↦ by
      rw [Finset.mem_powersetCard] at hs ⊢
      refine ⟨fun k hk ↦ ?_, by rw [Finset.card_map, hs.2]⟩
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hk; exact Finset.mem_range.2 a.isLt)
    (fun _ _ _ _ h ↦ Finset.map_injective Fin.valEmbedding h) (fun t ht ↦ ?_)
    (fun _ _ ↦ by simp [Finset.prod_map])
  obtain ⟨ht_sub, ht_card⟩ := Finset.mem_powersetCard.1 ht
  let emb : {k // k ∈ t} ↪ Fin n :=
    ⟨fun x ↦ ⟨x.1, Finset.mem_range.1 (ht_sub x.2)⟩, fun _ _ h ↦ Subtype.ext (Fin.ext_iff.1 h)⟩
  refine ⟨t.attach.map emb, Finset.mem_powersetCard.2
    ⟨Finset.subset_univ _, by rw [Finset.card_map, Finset.card_attach, ht_card]⟩, ?_⟩
  ext k
  simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, emb,
    Fin.valEmbedding_apply]
  exact ⟨by rintro ⟨_, ⟨_, hb, rfl⟩, rfl⟩; exact hb,
    fun hk ↦ ⟨⟨k, Finset.mem_range.1 (ht_sub hk)⟩, ⟨k, hk, rfl⟩, rfl⟩⟩

private lemma measurable_elemSymmRV {Ω : Type*} [MeasurableSpace Ω] (n d : ℕ)
    {Z : ℕ → Ω → ℝ} (hZ : ∀ k, Measurable (Z k)) :
    Measurable (elemSymmRV n d Z) := by
  rw [show elemSymmRV n d Z = fun ω ↦ elemSymmRange n d (fun k ↦ Z k ω) from
    funext (elemSymmRV_eq_elemSymmRange n d Z)]
  exact Finset.measurable_sum _ fun t _ ↦ Finset.measurable_prod t fun k _ ↦ hZ k

private def contourIntegrand (n d : ℕ) (z : ℕ → ℝ) (ρ θ : ℝ) : ℂ :=
  (∏ k ∈ Finset.range n, ((z k : ℂ) + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) *
    ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))⁻¹ ^ (n - d)

private def saddlePhase (n d : ℕ) (z : ℕ → ℝ) (ρ θ : ℝ) : ℂ :=
  (∑ k ∈ Finset.range n,
    Complex.log ((z k : ℂ) + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) -
    ((n : ℝ) - (d : ℝ)) * ((Real.log ρ : ℂ) + Complex.I * (θ : ℂ))

private def saddleDeriv1 (n d : ℕ) (z : ℕ → ℝ) (ρ θ : ℝ) : ℂ :=
  (∑ k ∈ Finset.range n,
    (Complex.I * (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) /
      ((z k : ℂ) + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) -
    ((n : ℝ) - (d : ℝ)) * Complex.I

private def saddleDeriv2 (n : ℕ) (z : ℕ → ℝ) (ρ θ : ℝ) : ℂ :=
  - ∑ k ∈ Finset.range n,
    ((z k : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) /
      ((z k : ℂ) + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2

private def saddleDeriv3 (n : ℕ) (z : ℕ → ℝ) (ρ θ : ℝ) : ℂ :=
  ∑ k ∈ Finset.range n,
    (Complex.I * (z k : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
      ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (z k : ℂ))) /
      ((z k : ℂ) + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 3

private lemma mem_slitPlane_add_mul_exp_I {z ρ θ : ℝ} (hz : 0 ≤ z) (hρ : 0 < ρ)
    (hθ : θ ∈ Ioo (-π) π) :
    (z : ℂ) + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have hre : ((z : ℂ) + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re = z + ρ * Real.cos θ := by
    rw [mul_comm Complex.I]; simp [Complex.exp_ofReal_mul_I_re]
  have him : ((z : ℂ) + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).im = ρ * Real.sin θ := by
    rw [mul_comm Complex.I]; simp [Complex.exp_ofReal_mul_I_im]
  rcases lt_trichotomy θ 0 with hlt | rfl | hgt
  · right; rw [him, mul_ne_zero_iff]
    exact ⟨hρ.ne', by linarith [Real.sin_neg θ,
      Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -θ) (by linarith [hθ.1])]⟩
  · left; rw [hre, Real.cos_zero, mul_one]; linarith
  · right; rw [him, mul_ne_zero_iff]
    exact ⟨hρ.ne', (Real.sin_pos_of_pos_of_lt_pi hgt hθ.2).ne'⟩

private lemma integral_cexp_int_mul_I {m : ℤ} (hm : m ≠ 0) :
    ∫ θ : ℝ in (-π)..π, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) = 0 := by
  have hm_c : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 hm)
  let F : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) / (Complex.I * (m : ℂ))
  have hderiv : ∀ θ ∈ uIcc (-π) π,
      HasDerivAt F (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (m : ℂ) * (t : ℂ)) (Complex.I * (m : ℂ)) θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (m : ℂ))
    simpa [F, mul_div_cancel_right₀ _ hm_c] using h1.cexp.div_const (Complex.I * (m : ℂ))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)]
  have hexp_eq : Complex.exp (Complex.I * (m : ℂ) * (π : ℂ)) =
      Complex.exp (Complex.I * (m : ℂ) * ((-π : ℝ) : ℂ)) :=
    Complex.exp_eq_exp_iff_exists_int.2 ⟨m, by push_cast; ring⟩
  simp [F, hexp_eq]

private lemma elemSymmRange_eq_contour_integral {n d : ℕ} (hd : d ≤ n) (z : ℕ → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (2 * π : ℂ) * (elemSymmRange n d z : ℂ) =
      ∫ θ : ℝ in (-π)..π, contourIntegrand n d z ρ θ := by
  let w : ℝ → ℂ := fun θ ↦ (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hw_ne : ∀ θ : ℝ, w θ ≠ 0 := fun _ ↦
    mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (Complex.exp_ne_zero _)
  have hw_cont : Continuous w := continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hprod : ∀ θ : ℝ, contourIntegrand n d z ρ θ = ∑ t ∈ (Finset.range n).powerset,
      (∏ k ∈ t, (z k : ℂ)) * ((w θ) ^ (n - t.card) * (w θ)⁻¹ ^ (n - d)) := fun θ ↦ by
    unfold contourIntegrand
    change (∏ k ∈ Finset.range n, ((z k : ℂ) + w θ)) * (w θ)⁻¹ ^ (n - d) = _
    rw [Finset.prod_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.1 ht),
      Finset.card_range, mul_assoc]
  simp_rw [hprod]
  have hint : ∀ t ∈ (Finset.range n).powerset,
      IntervalIntegrable
        (fun θ : ℝ ↦ (∏ k ∈ t, (z k : ℂ)) * ((w θ) ^ (n - t.card) * (w θ)⁻¹ ^ (n - d)))
        volume (-π) π := fun t _ ↦
    (continuous_const.mul ((hw_cont.pow _).mul
      ((hw_cont.inv₀ hw_ne).pow _))).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hint]
  have hterm : ∀ t ∈ (Finset.range n).powerset,
      (∫ θ : ℝ in (-π)..π, (∏ k ∈ t, (z k : ℂ)) * ((w θ) ^ (n - t.card) * (w θ)⁻¹ ^ (n - d))) =
        if t.card = d then (2 * π : ℂ) * (∏ k ∈ t, (z k : ℂ)) else 0 := fun t ht ↦ by
    have ht_le : t.card ≤ n :=
      (Finset.card_le_card (Finset.mem_powerset.1 ht)).trans_eq (Finset.card_range n)
    rw [intervalIntegral.integral_const_mul]
    split_ifs with hcd
    · subst hcd
      simp_rw [show ∀ θ : ℝ, (w θ) ^ (n - t.card) * (w θ)⁻¹ ^ (n - t.card) = 1 from fun θ ↦ by
        rw [← mul_pow, mul_inv_cancel₀ (hw_ne θ), one_pow]]
      rw [intervalIntegral.integral_const, Complex.real_smul, mul_one]; push_cast; ring
    · suffices ∫ θ : ℝ in (-π)..π, (w θ) ^ (n - t.card) * (w θ)⁻¹ ^ (n - d) = 0 by
        rw [this, mul_zero]
      rcases lt_or_gt_of_ne hcd with hlt | hgt
      · let q : ℕ := d - t.card
        have hw_pow : ∀ θ : ℝ, (w θ) ^ (n - t.card) * (w θ)⁻¹ ^ (n - d) =
            (ρ : ℂ) ^ q * Complex.exp (Complex.I * ((q : ℤ) : ℂ) * (θ : ℂ)) := fun θ ↦ by
          rw [show n - t.card = (n - d) + q by omega, pow_add, mul_right_comm, ← mul_pow,
            mul_inv_cancel₀ (hw_ne θ), one_pow, one_mul]
          simp only [w, mul_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
        simp_rw [hw_pow]
        rw [intervalIntegral.integral_const_mul,
          integral_cexp_int_mul_I (Int.natCast_ne_zero.2 (Nat.sub_pos_of_lt hlt).ne'), mul_zero]
      · let q : ℕ := t.card - d; let m : ℤ := -(q : ℤ)
        have hw_pow : ∀ θ : ℝ, (w θ) ^ (n - t.card) * (w θ)⁻¹ ^ (n - d) =
            ((ρ : ℂ)⁻¹) ^ q * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := fun θ ↦ by
          rw [show n - d = (n - t.card) + q by omega, pow_add, ← mul_assoc, ← mul_pow,
            mul_inv_cancel₀ (hw_ne θ), one_pow, one_mul]
          simp only [w, mul_inv_rev, mul_pow, ← Complex.exp_neg, ← Complex.exp_nat_mul, m]
          rw [mul_comm (Complex.exp _)]; congr 2; push_cast; ring
        simp_rw [hw_pow]
        rw [intervalIntegral.integral_const_mul, integral_cexp_int_mul_I
          (neg_ne_zero.2 (Int.natCast_ne_zero.2 (Nat.sub_pos_of_lt hgt).ne')), mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
    show Finset.filter (fun t : Finset ℕ ↦ t.card = d) (Finset.range n).powerset =
      (Finset.range n).powersetCard d by
      ext t; simp [Finset.mem_powersetCard, Finset.mem_powerset],
    ← Finset.mul_sum, elemSymmRange]
  push_cast; rfl

private lemma cexp_saddlePhase_eq {n d : ℕ} (hd : d ≤ n) {z : ℕ → ℝ} (hz : ∀ k < n, 0 ≤ z k)
    {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Ioo (-π) π) :
    Complex.exp (saddlePhase n d z ρ θ) = contourIntegrand n d z ρ θ := by
  unfold saddlePhase contourIntegrand
  rw [Complex.exp_sub, Complex.exp_sum, div_eq_mul_inv]
  congr 1
  · exact Finset.prod_congr rfl fun k hk ↦ Complex.exp_log (Complex.slitPlane_ne_zero
      (mem_slitPlane_add_mul_exp_I (hz k (Finset.mem_range.1 hk)) hρ hθ))
  · have hcast : ((n : ℝ) : ℂ) - ((d : ℝ) : ℂ) = ((n - d : ℕ) : ℂ) := by
      exact_mod_cast (Nat.cast_sub (R := ℝ) hd).symm
    rw [hcast, Complex.exp_nat_mul, inv_pow]; congr 2
    rw [Complex.exp_add, Complex.ofReal_log hρ.le,
      Complex.exp_log (Complex.ofReal_ne_zero.2 hρ.ne')]

private lemma norm_contourIntegrand_le_of_abs_ge {n d : ℕ} (z : ℕ → ℝ) (hz : ∀ k < n, 0 ≤ z k)
    {ρ δ θ : ℝ} (hρ : 0 < ρ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ π)
    (hθ_ge : δ ≤ |θ|) (hθ_le : |θ| ≤ π) :
    ‖contourIntegrand n d z ρ θ‖ ≤ ‖contourIntegrand n d z ρ δ‖ := by
  unfold contourIntegrand
  have hcos : Real.cos θ ≤ Real.cos δ := by
    rw [← Real.cos_abs θ]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hδ_pos.le, hδ_le⟩ ⟨abs_nonneg θ, hθ_le⟩ hθ_ge
  have hunit : ∀ t : ℝ, ‖(ρ : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ = ρ := fun t ↦ by
    rw [norm_mul, Complex.norm_of_nonneg hρ.le, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, norm_inv, hunit θ, hunit δ]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [norm_prod, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k hk ↦ ?_
  have hzk : 0 ≤ z k := hz k (Finset.mem_range.1 hk)
  have hsq : ∀ t : ℝ, ‖(z k : ℂ) + (ρ : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ ^ 2 =
      z k ^ 2 + ρ ^ 2 + 2 * ρ * z k * Real.cos t := fun t ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((z k : ℂ) + (ρ : ℂ) * Complex.exp (Complex.I * (t : ℂ))).re =
        z k + ρ * Real.cos t := by rw [mul_comm Complex.I]; simp [Complex.exp_ofReal_mul_I_re]
    have him : ((z k : ℂ) + (ρ : ℂ) * Complex.exp (Complex.I * (t : ℂ))).im =
        ρ * Real.sin t := by rw [mul_comm Complex.I]; simp [Complex.exp_ofReal_mul_I_im]
    rw [hre, him]; nlinarith [Real.sin_sq_add_cos_sq t]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    (by rw [hsq θ, hsq δ]
        linarith [mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ 2 * ρ * z k)])

private lemma contour_outer_bound {n d : ℕ} (hd : d ≤ n) {z : ℕ → ℝ} (hz : ∀ k < n, 0 ≤ z k)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ_pos : 0 < δ) (hδ_lt : δ < π) :
    ‖(2 * π : ℂ) * (elemSymmRange n d z : ℂ) -
        ∫ θ : ℝ in (-δ)..δ, Complex.exp (saddlePhase n d z ρ θ)‖ ≤
      2 * π * ‖Complex.exp (saddlePhase n d z ρ δ)‖ := by
  have hcont : Continuous (contourIntegrand n d z ρ) := by
    unfold contourIntegrand
    have hw_cont : Continuous fun θ : ℝ ↦ (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) :=
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))
    exact (continuous_finsetProd _ fun _ _ ↦ continuous_const.add hw_cont).mul
      ((hw_cont.inv₀ fun _ ↦ mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne')
        (Complex.exp_ne_zero _)).pow _)
  have hmid : (∫ θ : ℝ in (-δ)..δ, contourIntegrand n d z ρ θ) =
      ∫ θ : ℝ in (-δ)..δ, Complex.exp (saddlePhase n d z ρ θ) :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [uIcc_of_le (by linarith)] at hθ
      exact (cexp_saddlePhase_eq hd hz hρ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).symm
  rw [elemSymmRange_eq_contour_integral hd z hρ,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-π) (-δ)) (hcont.intervalIntegrable (-δ) π),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-δ) δ) (hcont.intervalIntegrable δ π), hmid,
    show ((∫ θ : ℝ in (-π)..(-δ), contourIntegrand n d z ρ θ) +
        ((∫ θ : ℝ in (-δ)..δ, Complex.exp (saddlePhase n d z ρ θ)) +
          ∫ θ : ℝ in δ..π, contourIntegrand n d z ρ θ)) -
        ∫ θ : ℝ in (-δ)..δ, Complex.exp (saddlePhase n d z ρ θ) =
        (∫ θ : ℝ in (-π)..(-δ), contourIntegrand n d z ρ θ) +
          ∫ θ : ℝ in δ..π, contourIntegrand n d z ρ θ by ring]
  have hδ_val : ‖contourIntegrand n d z ρ δ‖ = ‖Complex.exp (saddlePhase n d z ρ δ)‖ := by
    rw [cexp_saddlePhase_eq hd hz hρ ⟨by linarith, hδ_lt⟩]
  have hleft : ‖∫ θ : ℝ in (-π)..(-δ), contourIntegrand n d z ρ θ‖ ≤
      ‖Complex.exp (saddlePhase n d z ρ δ)‖ * |-δ - (-π)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ by
      rw [uIoc_of_le (by linarith)] at hθ; rw [← hδ_val]
      exact norm_contourIntegrand_le_of_abs_ge z hz hρ hδ_pos hδ_lt.le
        (by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.2])
        (by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.1])
  have hright : ‖∫ θ : ℝ in δ..π, contourIntegrand n d z ρ θ‖ ≤
      ‖Complex.exp (saddlePhase n d z ρ δ)‖ * |π - δ| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ by
      rw [uIoc_of_le hδ_lt.le] at hθ; rw [← hδ_val]
      exact norm_contourIntegrand_le_of_abs_ge z hz hρ hδ_pos hδ_lt.le
        (by rw [abs_of_pos (lt_trans hδ_pos hθ.1)]; exact hθ.1.le)
        (by rw [abs_of_pos (lt_trans hδ_pos hθ.1)]; exact hθ.2)
  rw [abs_of_nonneg (by linarith : 0 ≤ -δ - (-π))] at hleft
  rw [abs_of_nonneg (by linarith : 0 ≤ π - δ)] at hright
  nlinarith [norm_add_le (∫ θ : ℝ in (-π)..(-δ), contourIntegrand n d z ρ θ)
    (∫ θ : ℝ in δ..π, contourIntegrand n d z ρ θ),
    norm_nonneg (Complex.exp (saddlePhase n d z ρ δ))]

private lemma hasDerivAt_rho_exp_I (ρ θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (ρ : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
      (Complex.I * ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I
  simpa [mul_assoc, mul_left_comm, mul_comm] using h1.cexp.const_mul (ρ : ℂ)

private lemma hasDerivAt_saddlePhase {n d : ℕ} {z : ℕ → ℝ} (hz : ∀ k < n, 0 ≤ z k)
    {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Ioo (-π) π) :
    HasDerivAt (saddlePhase n d z ρ) (saddleDeriv1 n d z ρ θ) θ := by
  unfold saddlePhase saddleDeriv1
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ k ∈ Finset.range n,
        Complex.log ((z k : ℂ) + (ρ : ℂ) * Complex.exp (Complex.I * (t : ℂ))))
      (∑ k ∈ Finset.range n,
        (Complex.I * (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) /
          ((z k : ℂ) + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) θ :=
    HasDerivAt.fun_sum fun k hk ↦ by
      simpa [mul_assoc] using ((hasDerivAt_const θ (z k : ℂ)).fun_add
        (hasDerivAt_rho_exp_I ρ θ)).clog_real
        (mem_slitPlane_add_mul_exp_I (hz k (Finset.mem_range.1 hk)) hρ hθ)
  have hlin : HasDerivAt (fun t : ℝ ↦ (Real.log ρ : ℂ) + Complex.I * (t : ℂ)) Complex.I θ := by
    simpa using (hasDerivAt_const θ (Real.log ρ : ℂ)).fun_add
      ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I)
  exact hsum.fun_sub (hlin.const_mul _)

private lemma hasDerivAt_saddleDeriv1 {n d : ℕ} {z : ℕ → ℝ} (hz : ∀ k < n, 0 ≤ z k)
    {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Ioo (-π) π) :
    HasDerivAt (saddleDeriv1 n d z ρ) (saddleDeriv2 n z ρ θ) θ := by
  unfold saddleDeriv1 saddleDeriv2
  let w : ℝ → ℂ := fun t ↦ (ρ : ℂ) * Complex.exp (Complex.I * (t : ℂ))
  have hw : HasDerivAt w (Complex.I * w θ) θ := hasDerivAt_rho_exp_I ρ θ
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.range n, (Complex.I * w t) / ((z k : ℂ) + w t))
      (∑ k ∈ Finset.range n, - (((z k : ℂ) * w θ) / ((z k : ℂ) + w θ) ^ 2)) θ :=
    HasDerivAt.fun_sum fun k hk ↦ by
      have hne := Complex.slitPlane_ne_zero
        (mem_slitPlane_add_mul_exp_I (hz k (Finset.mem_range.1 hk)) hρ hθ)
      have hden : HasDerivAt (fun t : ℝ ↦ (z k : ℂ) + w t) (Complex.I * w θ) θ := by
        simpa using (hasDerivAt_const θ (z k : ℂ)).fun_add hw
      convert (hw.const_mul Complex.I).fun_div hden hne using 1
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc
        -(((z k : ℂ) * w θ) / ((z k : ℂ) + w θ) ^ 2)
          = ((-1 : ℂ) * w θ * ((z k : ℂ) + w θ) - (-1 : ℂ) * w θ ^ 2) /
              ((z k : ℂ) + w θ) ^ 2 := by ring
        _ = _ := by rw [← hI2]; ring
  simpa [w, mul_assoc, Finset.sum_neg_distrib] using
    hsum.sub_const (((n : ℝ) - (d : ℝ)) * Complex.I)

private lemma hasDerivAt_saddleDeriv2 {n : ℕ} {z : ℕ → ℝ} (hz : ∀ k < n, 0 ≤ z k)
    {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Ioo (-π) π) :
    HasDerivAt (saddleDeriv2 n z ρ) (saddleDeriv3 n z ρ θ) θ := by
  unfold saddleDeriv2 saddleDeriv3
  let w : ℝ → ℂ := fun t ↦ (ρ : ℂ) * Complex.exp (Complex.I * (t : ℂ))
  have hw : HasDerivAt w (Complex.I * w θ) θ := hasDerivAt_rho_exp_I ρ θ
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ k ∈ Finset.range n, ((z k : ℂ) * w t) / ((z k : ℂ) + w t) ^ 2)
      (∑ k ∈ Finset.range n,
        - ((Complex.I * (z k : ℂ) * w θ * (w θ - (z k : ℂ))) / ((z k : ℂ) + w θ) ^ 3)) θ :=
    HasDerivAt.fun_sum fun k hk ↦ by
      have hne : (z k : ℂ) + w θ ≠ 0 := Complex.slitPlane_ne_zero
        (mem_slitPlane_add_mul_exp_I (hz k (Finset.mem_range.1 hk)) hρ hθ)
      have hden1 : HasDerivAt (fun t : ℝ ↦ (z k : ℂ) + w t) (Complex.I * w θ) θ := by
        simpa using (hasDerivAt_const θ (z k : ℂ)).fun_add hw
      have hden : HasDerivAt (fun t : ℝ ↦ ((z k : ℂ) + w t) ^ 2)
          ((2 : ℕ) * ((z k : ℂ) + w θ) ^ 1 * (Complex.I * w θ)) θ := hden1.pow 2
      convert (hw.const_mul (z k : ℂ)).fun_div hden (pow_ne_zero 2 hne) using 1
      field_simp [hne]; ring
  simpa [w, Finset.sum_neg_distrib] using hsum.fun_neg

private lemma norm_saddleDeriv3_le {n : ℕ} {z : ℕ → ℝ} (hz : ∀ k < n, 0 ≤ z k)
    {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Icc (-(π / 4)) (π / 4)) :
    ‖saddleDeriv3 n z ρ θ‖ ≤ 2 * ∑ k ∈ Finset.range n, ρ * z k / (z k + ρ) ^ 2 := by
  unfold saddleDeriv3; rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hzk : 0 ≤ z k := hz k (Finset.mem_range.1 hk)
  have habs : |θ| ≤ π / 4 := abs_le.2 hθ
  have hcos_ge : √2 / 2 ≤ Real.cos θ := by
    rw [← Real.cos_abs θ, ← Real.cos_pi_div_four]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg θ, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ habs
  let w : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hw_norm : ‖w‖ = ρ := by
    simp only [w, norm_mul, Complex.norm_of_nonneg hρ.le, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hw_re : w.re = ρ * Real.cos θ := by
    simp only [w]; rw [mul_comm Complex.I]; simp [Complex.exp_ofReal_mul_I_re]
  have hw_im : w.im = ρ * Real.sin θ := by
    simp only [w]; rw [mul_comm Complex.I]; simp [Complex.exp_ofReal_mul_I_im]
  have hdiff_le : ‖w - (z k : ℂ)‖ ≤ ‖(z k : ℂ) + w‖ := by
    have hsq1 : ‖w - (z k : ℂ)‖ ^ 2 = ρ ^ 2 + z k ^ 2 - 2 * ρ * z k * Real.cos θ := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, hw_re, hw_im]; nlinarith [Real.sin_sq_add_cos_sq θ]
    have hsq2 : ‖(z k : ℂ) + w‖ ^ 2 = ρ ^ 2 + z k ^ 2 + 2 * ρ * z k * Real.cos θ := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, hw_re, hw_im]; nlinarith [Real.sin_sq_add_cos_sq θ]
    have : 0 ≤ ρ * z k * Real.cos θ := by
      have : 0 ≤ Real.cos θ := le_trans (by positivity) hcos_ge; positivity
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  have hsum_ge : √2 / 2 * (z k + ρ) ≤ ‖(z k : ℂ) + w‖ := by
    have : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have hre : z k + ρ * Real.cos θ ≤ ‖(z k : ℂ) + w‖ := by
      simpa [hw_re] using Complex.re_le_norm ((z k : ℂ) + w)
    nlinarith
  have hden_pos : 0 < ‖(z k : ℂ) + w‖ := lt_of_lt_of_le (by positivity) hsum_ge
  have hden_sq : (z k + ρ) ^ 2 / 2 ≤ ‖(z k : ℂ) + w‖ ^ 2 := by
    have hsq := mul_self_le_mul_self (by positivity) hsum_ge
    rw [show (√2 / 2 * (z k + ρ)) * (√2 / 2 * (z k + ρ)) = (z k + ρ) ^ 2 / 2 by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)], ← sq] at hsq; exact hsq
  change ‖(Complex.I * (z k : ℂ) * w * (w - (z k : ℂ))) / ((z k : ℂ) + w) ^ 3‖ ≤ _
  rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_of_nonneg hzk, hw_norm, norm_pow]
  calc
    z k * ρ * ‖w - (z k : ℂ)‖ / ‖(z k : ℂ) + w‖ ^ 3
      ≤ z k * ρ * ‖(z k : ℂ) + w‖ / ‖(z k : ℂ) + w‖ ^ 3 := by gcongr
    _ = ρ * z k / ‖(z k : ℂ) + w‖ ^ 2 := by field_simp [hden_pos.ne']
    _ ≤ ρ * z k / ((z k + ρ) ^ 2 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_sq
    _ = 2 * (ρ * z k / (z k + ρ) ^ 2) := by rw [div_div_eq_mul_div]; ring

private lemma saddlePhase_taylor_remainder_bound {n d : ℕ} {z : ℕ → ℝ} (hz : ∀ k < n, 0 ≤ z k)
    {ρ θ : ℝ} (hρ : 0 < ρ)
    (hsaddle : ∑ k ∈ Finset.range n, ρ / (z k + ρ) = (n : ℝ) - (d : ℝ))
    (hθ : θ ∈ Icc (-(π / 4)) (π / 4)) :
    let u₀ : ℝ := (∑ k ∈ Finset.range n, Real.log (z k + ρ)) - ((n : ℝ) - (d : ℝ)) * Real.log ρ
    let W : ℝ := ∑ k ∈ Finset.range n, ρ * z k / (z k + ρ) ^ 2
    ‖saddlePhase n d z ρ θ - ((u₀ : ℂ) - (W / 2 : ℝ) * (θ : ℂ) ^ 2)‖ ≤ (W / 2) * |θ| ^ 3 := by
  intro u₀ W
  have hu₀_eq : saddlePhase n d z ρ 0 = (u₀ : ℂ) := by
    unfold saddlePhase
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, add_zero, u₀]
    push_cast; congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by
      have := hz k (Finset.mem_range.1 hk)
      exact_mod_cast (Complex.ofReal_log (by positivity : 0 ≤ z k + ρ)).symm
  have hu₁_eq : saddleDeriv1 n d z ρ 0 = 0 := by
    unfold saddleDeriv1; simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hsum_eq : (∑ k ∈ Finset.range n, (Complex.I * (ρ : ℂ)) / ((z k : ℂ) + (ρ : ℂ))) =
        Complex.I * ((∑ k ∈ Finset.range n, ρ / (z k + ρ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    rw [hsum_eq, hsaddle]; push_cast; ring
  have hu₂_eq : saddleDeriv2 n z ρ 0 = -(W : ℂ) := by
    unfold saddleDeriv2; simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, W]
    push_cast; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let g : ℝ → ℂ := fun t ↦ saddlePhase n d z ρ (t * θ) +
    ((1 - t : ℝ) : ℂ) * (θ : ℂ) * saddleDeriv1 n d z ρ (t * θ) +
    (((1 - t) ^ 2 / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2 * saddleDeriv2 n z ρ (t * θ)
  let g' : ℝ → ℂ := fun t ↦ (((1 - t) ^ 2 / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 3 * saddleDeriv3 n z ρ (t * θ)
  have htθ_Icc : ∀ t ∈ Icc (0 : ℝ) 1, t * θ ∈ Icc (-(π / 4)) (π / 4) := fun t ht ↦
    ⟨by nlinarith [ht.1, ht.2, hθ.1, hθ.2, Real.pi_pos],
      by nlinarith [ht.1, ht.2, hθ.1, hθ.2, Real.pi_pos]⟩
  have htθ_Ioo : ∀ t ∈ Icc (0 : ℝ) 1, t * θ ∈ Ioo (-π) π := fun t ht ↦
    ⟨by linarith [(htθ_Icc t ht).1, Real.pi_pos], by linarith [(htθ_Icc t ht).2, Real.pi_pos]⟩
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    rw [uIcc_of_le zero_le_one]; intro t ht
    have hlin : HasDerivAt (fun s : ℝ ↦ s * θ) θ t := by simpa using (hasDerivAt_id t).mul_const θ
    have hd0 : HasDerivAt (fun s : ℝ ↦ saddlePhase n d z ρ (s * θ))
        (saddleDeriv1 n d z ρ (t * θ) * (θ : ℂ)) t := by
      have h := (hasDerivAt_saddlePhase (d := d) hz hρ (htθ_Ioo t ht)).scomp t hlin
      rw [Complex.real_smul, mul_comm] at h; exact h
    have hd1 : HasDerivAt (fun s : ℝ ↦ saddleDeriv1 n d z ρ (s * θ))
        (saddleDeriv2 n z ρ (t * θ) * (θ : ℂ)) t := by
      have h := (hasDerivAt_saddleDeriv1 (d := d) hz hρ (htθ_Ioo t ht)).scomp t hlin
      rw [Complex.real_smul, mul_comm] at h; exact h
    have hd2 : HasDerivAt (fun s : ℝ ↦ saddleDeriv2 n z ρ (s * θ))
        (saddleDeriv3 n z ρ (t * θ) * (θ : ℂ)) t := by
      have h := (hasDerivAt_saddleDeriv2 hz hρ (htθ_Ioo t ht)).scomp t hlin
      rw [Complex.real_smul, mul_comm] at h; exact h
    have hsub_r : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hc1 : HasDerivAt (fun s : ℝ ↦ (((1 - s : ℝ) : ℂ) * (θ : ℂ))) (-(θ : ℂ)) t := by
      have h := (Complex.ofRealCLM.hasDerivAt (x := 1 - t).scomp t hsub_r).mul_const (θ : ℂ)
      rw [Complex.real_smul] at h; simpa using h
    have hc2 : HasDerivAt (fun s : ℝ ↦ ((((1 - s) ^ 2 / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2))
        (- (((1 - t : ℝ) : ℂ) * (θ : ℂ) ^ 2)) t := by
      have hquad : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2 / 2) (-(1 - t)) t := by
        convert (hsub_r.pow 2).div_const 2 using 1; ring
      have h : HasDerivAt (fun s : ℝ ↦ ((((1 - s) ^ 2 / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2))
          (((-(1 - t) : ℝ) : ℂ) * (θ : ℂ) ^ 2) t := by
        simpa [Function.comp_def, Complex.real_smul] using
          (Complex.ofRealCLM.hasDerivAt (x := (1 - t) ^ 2 / 2).scomp t hquad).mul_const
            ((θ : ℂ) ^ 2)
      convert h using 1; push_cast; ring
    convert ((hd0.fun_add (hc1.fun_mul hd1)).fun_add (hc2.fun_mul hd2)) using 1
    dsimp only [g']; ring
  have hg'_cont : ContinuousOn g' (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.mul (Continuous.continuousOn ((Complex.continuous_ofReal.comp
      (((continuous_const.sub continuous_id).pow 2).div_const 2)).mul continuous_const)) ?_
    unfold saddleDeriv3
    refine continuousOn_finsetSum _ fun k hk ↦ ?_
    have hw_cont : Continuous fun t : ℝ ↦ (ρ : ℂ) * Complex.exp (Complex.I * ((t * θ : ℝ) : ℂ)) :=
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))))
    exact ContinuousOn.div
      (Continuous.continuousOn
        ((continuous_const.mul hw_cont).mul (hw_cont.sub continuous_const)))
      (Continuous.continuousOn ((continuous_const.add hw_cont).pow 3)) fun t ht ↦
      pow_ne_zero 3 (Complex.slitPlane_ne_zero
        (mem_slitPlane_add_mul_exp_I (hz k (Finset.mem_range.1 hk)) hρ (htθ_Ioo t ht)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg'_cont.intervalIntegrable
  rw [show g 1 = saddlePhase n d z ρ θ by simp [g],
    show g 0 = (u₀ : ℂ) - (W / 2 : ℝ) * (θ : ℂ) ^ 2 by
      simp only [g, zero_mul, sub_zero, Complex.ofReal_one, one_mul, one_pow, hu₀_eq, hu₁_eq,
        hu₂_eq, mul_zero, add_zero]; push_cast; ring] at hftc
  rw [← hftc]
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun k hk ↦ by
    have := hz k (Finset.mem_range.1 hk); positivity
  have hnorm_le : ∀ t ∈ Ioc (0 : ℝ) 1, ‖g' t‖ ≤ (1 - t) ^ 2 * W * |θ| ^ 3 := fun t ht ↦ by
    have h3 := norm_saddleDeriv3_le hz hρ (htθ_Icc t ⟨ht.1.le, ht.2⟩)
    dsimp only [g']
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity : 0 ≤ (1 - t) ^ 2 / 2),
      norm_pow, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [show 0 ≤ (1 - t) ^ 2 / 2 * |θ| ^ 3 by positivity]
  have hint_bound : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ 2 * W * |θ| ^ 3) volume 0 1 :=
    ((((continuous_const.sub continuous_id).pow 2).mul continuous_const).mul
      continuous_const).intervalIntegrable 0 1
  have hle1 := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall hnorm_le) hint_bound
  have hint_val : ∫ t : ℝ in (0 : ℝ)..1, (1 - t) ^ 2 * W * |θ| ^ 3 = (W / 3) * |θ| ^ 3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦
        - ((1 - s) ^ 3 / 3) * W * |θ| ^ 3) (fun t _ ↦ by
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      convert (((hsub.pow 3).div_const 3).neg.mul_const W).mul_const (|θ| ^ 3) using 1; ring)
      hint_bound]; ring
  rw [hint_val] at hle1; nlinarith [show 0 ≤ |θ| ^ 3 by positivity]

private lemma norm_cexp_sub_one_le (w : ℂ) : ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ Complex.exp ((s : ℂ) * w)) (f' := fun t : ℝ ↦ w * Complex.exp ((t : ℂ) * w))
    (fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
      simpa [mul_comm] using h1.cexp)
    ((continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable 0 1)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  have hbound : ∀ t ∈ uIoc (0 : ℝ) 1, ‖w * Complex.exp ((t : ℂ) * w)‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
    rw [uIoc_of_le zero_le_one]; intro t ht
    rw [norm_mul, Complex.norm_exp]; gcongr
    rw [show ((t : ℂ) * w).re = t * w.re by simp]
    nlinarith [ht.1, ht.2, Complex.re_le_norm w, norm_nonneg w]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

private lemma deterministic_saddle_point_asymptotic
    {d : ℕ → ℕ} {z : ℕ → ℕ → ℝ} {ρ : ℕ → ℝ}
    (hev : ∀ᶠ n in atTop,
      d n ≤ n ∧ (∀ k < n, 0 ≤ z n k) ∧ 0 < ρ n ∧
      ∑ k ∈ Finset.range n, ρ n / (z n k + ρ n) = (n : ℝ) - (d n : ℝ))
    (hW_top : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ρ n * z n k / (z n k + ρ n) ^ 2)
      atTop atTop) :
    Tendsto
      (fun n ↦
        let W := ∑ k ∈ Finset.range n, ρ n * z n k / (z n k + ρ n) ^ 2
        let u₀ := (∑ k ∈ Finset.range n, Real.log (z n k + ρ n)) -
          ((n : ℝ) - (d n : ℝ)) * Real.log (ρ n)
        Real.sqrt (2 * π * W) * Real.exp (-u₀) * elemSymmRange n (d n) (z n))
      atTop (𝓝 1) := by
  let W : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, ρ n * z n k / (z n k + ρ n) ^ 2
  let u₀ : ℕ → ℝ := fun n ↦
    (∑ k ∈ Finset.range n, Real.log (z n k + ρ n)) - ((n : ℝ) - (d n : ℝ)) * Real.log (ρ n)
  let U := fun n ↦ Real.sqrt (W n); let δ := fun n ↦ min (Real.sqrt (U n))⁻¹ (1 / 4)
  let R := fun n ↦ δ n * U n
  have hU_top : Tendsto U atTop atTop := tendsto_sqrt_atTop.comp hW_top
  have hsqrtU_top : Tendsto (fun n ↦ Real.sqrt (U n)) atTop atTop :=
    tendsto_sqrt_atTop.comp hU_top
  have hδ_zero : Tendsto δ atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hsqrtU_top).congr' (by
      filter_upwards [hsqrtU_top.eventually (eventually_ge_atTop 4)] with n hn
      exact (min_eq_left ((inv_le_comm₀ (by positivity) (by positivity)).2 (by linarith))).symm)
  have hR_top : Tendsto R atTop atTop := hsqrtU_top.congr' (by
    filter_upwards [hsqrtU_top.eventually (eventually_ge_atTop 4)] with n hn
    have hδ_eq : δ n = (Real.sqrt (U n))⁻¹ :=
      min_eq_left ((inv_le_comm₀ (by positivity) (by positivity)).2 (by linarith))
    dsimp only [R]; rw [hδ_eq, inv_mul_eq_div, eq_div_iff (by linarith),
      Real.mul_self_sqrt (Real.sqrt_nonneg _)])
  have hgauss_int : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  have hgauss_lim : Tendsto (fun n ↦ ∫ x : ℝ in (-R n)..R n, Real.exp (-(1 / 2) * x ^ 2))
      atTop (𝓝 (Real.sqrt (2 * π))) := by
    have hlim := MeasureTheory.intervalIntegral_tendsto_integral hgauss_int
      (tendsto_neg_atTop_atBot.comp hR_top) hR_top
    rwa [show (∫ x : ℝ, Real.exp (-(1 / 2) * x ^ 2)) = Real.sqrt (2 * π) by
      rw [integral_gaussian (1 / 2)]; norm_num; ring] at hlim
  have houter_lim : Tendsto (fun n ↦ 8 * Real.exp (-U n / 8)) atTop (𝓝 0) := by
    simpa [neg_div] using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (hU_top.atTop_div_const (by norm_num)))).const_mul 8
  suffices hmain : Tendsto (fun n ↦ U n * Real.exp (-u₀ n) * elemSymmRange n (d n) (z n))
      atTop (𝓝 ((2 * π)⁻¹ * Real.sqrt (2 * π))) by
    have hmul := hmain.const_mul (Real.sqrt (2 * π))
    rw [show Real.sqrt (2 * π) * ((2 * π)⁻¹ * Real.sqrt (2 * π)) = 1 by
      rw [mul_left_comm, Real.mul_self_sqrt (by positivity),
        inv_mul_cancel₀ (by positivity)]] at hmul
    refine hmul.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    change Real.sqrt (2 * π) * (U n * Real.exp (-u₀ n) * elemSymmRange n (d n) (z n)) =
      Real.sqrt (2 * π * W n) * Real.exp (-u₀ n) * elemSymmRange n (d n) (z n)
    rw [Real.sqrt_mul (by positivity) (W n)]; ring
  rw [Metric.tendsto_nhds]; intro ε hε
  have h_ev_bound : ∀ᶠ n in atTop,
      ‖U n * Real.exp (-u₀ n) * elemSymmRange n (d n) (z n) - (2 * π)⁻¹ * Real.sqrt (2 * π)‖ ≤
      8 * Real.exp (-U n / 8) + (2 * π)⁻¹ * (4 * δ n * Real.sqrt (8 * π)) +
        (2 * π)⁻¹ * ‖(∫ x : ℝ in (-R n)..R n, Real.exp (-(1 / 2) * x ^ 2)) -
          Real.sqrt (2 * π)‖ := by
    filter_upwards [hev, hW_top.eventually (eventually_ge_atTop 256)] with n hn hWn
    obtain ⟨hd_le, hz_n, hρ_pos, hsaddle⟩ := hn
    have hU_ge : 16 ≤ U n := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]; exact Real.sqrt_le_sqrt (by linarith)
    have hU_pos : 0 < U n := by linarith
    have hU_sq : U n ^ 2 = W n := Real.sq_sqrt (by linarith)
    have hsqrtU_ge : 4 ≤ Real.sqrt (U n) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by linarith)
    have hδ_eq : δ n = (Real.sqrt (U n))⁻¹ :=
      min_eq_left ((inv_le_comm₀ (by positivity) (by positivity)).2 (by linarith))
    have hδ_pos : 0 < δ n := by rw [hδ_eq]; positivity
    have hδ_le_quarter : δ n ≤ 1 / 4 := min_le_right _ _
    have hδ_lt_pi4 : δ n < π / 4 := by linarith [Real.two_le_pi]
    have houter := contour_outer_bound hd_le hz_n hρ_pos hδ_pos (by linarith [Real.two_le_pi])
    have hU_exp_le :
        U n * Real.exp (-u₀ n) * ‖Complex.exp (saddlePhase n (d n) (z n) (ρ n) (δ n))‖ ≤
          8 * Real.exp (-U n / 8) := by
      have hnorm_uδ : ‖Complex.exp (saddlePhase n (d n) (z n) (ρ n) (δ n))‖ ≤
          Real.exp (u₀ n - U n / 4) := by
        rw [Complex.norm_exp]; refine Real.exp_le_exp.2 ?_
        let rem := saddlePhase n (d n) (z n) (ρ n) (δ n) -
          ((u₀ n : ℂ) - (W n / 2 : ℝ) * (δ n : ℂ) ^ 2)
        have hrem_δ := saddlePhase_taylor_remainder_bound hz_n hρ_pos hsaddle
          ⟨by linarith, hδ_lt_pi4.le⟩
        dsimp only at hrem_δ; rw [abs_of_pos hδ_pos] at hrem_δ
        have hre_decomp : (saddlePhase n (d n) (z n) (ρ n) (δ n)).re =
            u₀ n - W n / 2 * δ n ^ 2 + rem.re := by
          have : saddlePhase n (d n) (z n) (ρ n) (δ n) =
              ((u₀ n : ℂ) - (((W n / 2) * δ n ^ 2 : ℝ) : ℂ)) + rem := by
            dsimp only [rem]; push_cast; ring
          rw [this, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
        have hδ_sq : δ n ^ 2 * W n = U n := by
          rw [hδ_eq, inv_pow, Real.sq_sqrt hU_pos.le, ← hU_sq]; field_simp [hU_pos.ne']
        have hrem_re : rem.re ≤ (W n / 2) * δ n ^ 3 := (Complex.re_le_norm rem).trans hrem_δ
        have : U n / 4 ≤ W n / 2 * δ n ^ 2 - (W n / 2) * δ n ^ 3 := by
          rw [show W n / 2 * δ n ^ 2 - (W n / 2) * δ n ^ 3 = (δ n ^ 2 * W n) * ((1 - δ n) / 2) by
            ring, hδ_sq]; nlinarith
        linarith
      calc _ ≤ U n * Real.exp (-u₀ n) * Real.exp (u₀ n - U n / 4) := by gcongr
        _ = U n * Real.exp (-U n / 4) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (8 * Real.exp (U n / 8)) * Real.exp (-U n / 4) := by
          gcongr; linarith [Real.add_one_le_exp (U n / 8)]
        _ = 8 * Real.exp (-U n / 8) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    let remX : ℝ → ℂ := fun x ↦ saddlePhase n (d n) (z n) (ρ n) (x / U n) -
      ((u₀ n : ℂ) - (W n / 2 : ℝ) * ((x / U n : ℝ) : ℂ) ^ 2)
    have hWx_eq : ∀ x : ℝ, (-((1 / 2) * x ^ 2 : ℝ) : ℂ) + remX x =
        (-(u₀ n : ℂ)) + saddlePhase n (d n) (z n) (ρ n) (x / U n) := fun x ↦ by
      dsimp only [remX]
      have hWx_c : ((W n / 2 : ℝ) : ℂ) * ((x / U n : ℝ) : ℂ) ^ 2 =
          (((1 / 2) * x ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast (show (W n / 2 : ℝ) * (x / U n) ^ 2 = (1 / 2) * x ^ 2 by
          rw [← hU_sq]; field_simp [hU_pos.ne'])
      rw [hWx_c]; push_cast; ring
    have hchange : ((U n * Real.exp (-u₀ n) : ℝ) : ℂ) *
          (∫ θ : ℝ in (-δ n)..δ n, Complex.exp (saddlePhase n (d n) (z n) (ρ n) θ)) =
        ∫ x : ℝ in (-R n)..R n, Complex.exp (-((1 / 2) * x ^ 2 : ℝ) + remX x) := by
      have hcomp := intervalIntegral.integral_comp_div
        (fun θ : ℝ ↦ Complex.exp (saddlePhase n (d n) (z n) (ρ n) θ)) hU_pos.ne'
        (a := -R n) (b := R n)
      rw [show -R n / U n = -δ n by dsimp only [R]; field_simp [hU_pos.ne'],
        show R n / U n = δ n by dsimp only [R]; field_simp [hU_pos.ne'],
        Complex.real_smul] at hcomp
      rw [show ((U n * Real.exp (-u₀ n) : ℝ) : ℂ) *
          (∫ θ : ℝ in (-δ n)..δ n, Complex.exp (saddlePhase n (d n) (z n) (ρ n) θ)) =
          ((Real.exp (-u₀ n) : ℝ) : ℂ) * ((U n : ℂ) *
            ∫ θ : ℝ in (-δ n)..δ n, Complex.exp (saddlePhase n (d n) (z n) (ρ n) θ)) by
          push_cast; ring, ← hcomp, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        rw [Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add, hWx_eq x]
    have hinner_diff : ‖(∫ x : ℝ in (-R n)..R n, Complex.exp (-((1 / 2) * x ^ 2 : ℝ) + remX x)) -
        ((∫ x : ℝ in (-R n)..R n, Real.exp (-(1 / 2) * x ^ 2) : ℝ) : ℂ)‖ ≤
        4 * δ n * Real.sqrt (8 * π) := by
      have hcont_rem : ContinuousOn
          (fun x : ℝ ↦ Complex.exp (-((1 / 2) * x ^ 2 : ℝ) + remX x)) (uIcc (-R n) (R n)) := by
        rw [uIcc_of_le (by have := mul_pos hδ_pos hU_pos; linarith)]; simp_rw [hWx_eq]
        refine Complex.continuous_exp.comp_continuousOn (continuousOn_const.add ?_)
        unfold saddlePhase
        refine ContinuousOn.sub (continuousOn_finsetSum _ fun k hk ↦ ContinuousOn.clog
          (Continuous.continuousOn (continuous_const.add (continuous_const.mul
            (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_id.div_const (U n))))))))
          fun x hx ↦ ?_) (Continuous.continuousOn (continuous_const.mul (continuous_const.add
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_id.div_const (U n)))))))
        have hx_div : x / U n ∈ Icc (-δ n) (δ n) := by
          rw [mem_Icc, div_le_iff₀ hU_pos, le_div_iff₀ hU_pos]
          exact ⟨by simpa [R] using hx.1, by simpa [R] using hx.2⟩
        exact mem_slitPlane_add_mul_exp_I (hz_n k (Finset.mem_range.1 hk)) hρ_pos
          ⟨by linarith [hx_div.1, Real.two_le_pi], by linarith [hx_div.2, Real.two_le_pi]⟩
      have hg_c_int : IntervalIntegrable
          (fun x : ℝ ↦ ((Real.exp (-(1 / 2) * x ^ 2) : ℝ) : ℂ)) volume (-R n) (R n) :=
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.pow 2)))).intervalIntegrable (-R n) (R n)
      rw [← intervalIntegral.integral_ofReal,
        ← intervalIntegral.integral_sub hcont_rem.intervalIntegrable hg_c_int]
      have hg8_int : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 8) * x ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by positivity)
      refine (intervalIntegral.norm_integral_le_of_norm_le
        (by have := mul_pos hδ_pos hU_pos; linarith)
        (Filter.Eventually.of_forall fun x hx ↦ ?_)
        ((hg8_int.const_mul (4 * δ n)).intervalIntegrable)).trans ?_
      · have hx_abs : |x / U n| ≤ δ n := by
          rw [abs_div, abs_of_pos hU_pos, div_le_iff₀ hU_pos]; exact abs_le.2 ⟨hx.1.le, hx.2⟩
        have hrem_x := saddlePhase_taylor_remainder_bound hz_n hρ_pos hsaddle
          (abs_le.1 (hx_abs.trans hδ_lt_pi4.le))
        have hrem_le : ‖remX x‖ ≤ (δ n / 2) * x ^ 2 := by
          calc ‖remX x‖ ≤ (W n / 2) * |x / U n| ^ 3 := hrem_x
            _ = (1 / 2) * |x / U n| * (W n / U n ^ 2) * |x| ^ 2 := by
              rw [abs_div, abs_of_pos hU_pos]; ring
            _ = (1 / 2) * |x / U n| * x ^ 2 := by
              rw [hU_sq, div_self (by linarith), mul_one, sq_abs]
            _ ≤ (δ n / 2) * x ^ 2 := by nlinarith [sq_nonneg x]
        have hrem_q : ‖remX x‖ ≤ x ^ 2 / 4 := by nlinarith [sq_nonneg x]
        rw [show Complex.exp (-((1 / 2) * x ^ 2 : ℝ) + remX x) -
              ((Real.exp (-(1 / 2) * x ^ 2) : ℝ) : ℂ) =
              ((Real.exp (-(1 / 2) * x ^ 2) : ℝ) : ℂ) * (Complex.exp (remX x) - 1) by
            rw [Complex.exp_add, Complex.ofReal_exp, neg_mul]; push_cast; ring,
          norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
        calc Real.exp (-(1 / 2) * x ^ 2) * ‖Complex.exp (remX x) - 1‖
            ≤ Real.exp (-(1 / 2) * x ^ 2) * ((δ n / 2) * x ^ 2 * Real.exp (x ^ 2 / 4)) := by
              gcongr; exact (norm_cexp_sub_one_le _).trans (by gcongr)
          _ = (δ n / 2) * x ^ 2 * Real.exp (-(1 / 4) * x ^ 2) := by
              rw [show Real.exp (-(1 / 2) * x ^ 2) * ((δ n / 2) * x ^ 2 * Real.exp (x ^ 2 / 4)) =
                (δ n / 2) * x ^ 2 * (Real.exp (-(1 / 2) * x ^ 2) * Real.exp (x ^ 2 / 4)) by ring,
                ← Real.exp_add]; congr 2; ring
          _ ≤ (δ n / 2) * (8 * Real.exp (x ^ 2 / 8)) * Real.exp (-(1 / 4) * x ^ 2) := by
              gcongr; linarith [Real.add_one_le_exp (x ^ 2 / 8)]
          _ = 4 * δ n * Real.exp (-(1 / 8) * x ^ 2) := by
              rw [show (δ n / 2) * (8 * Real.exp (x ^ 2 / 8)) * Real.exp (-(1 / 4) * x ^ 2) =
                4 * δ n * (Real.exp (x ^ 2 / 8) * Real.exp (-(1 / 4) * x ^ 2)) by ring,
                ← Real.exp_add]; congr 2; ring
      · rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le (by have := mul_pos hδ_pos hU_pos; linarith)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hle_vol := setIntegral_le_integral (s := Ioc (-R n) (R n)) hg8_int
          (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        rwa [show (∫ x : ℝ, Real.exp (-(1 / 8) * x ^ 2)) = Real.sqrt (8 * π) by
          rw [integral_gaussian (1 / 8)]; norm_num; ring] at hle_vol
    let A : ℂ := ((U n * Real.exp (-u₀ n) * elemSymmRange n (d n) (z n) : ℝ) : ℂ)
    let B : ℂ := ((2 * π : ℝ)⁻¹ : ℂ) *
      ∫ x : ℝ in (-R n)..R n, Complex.exp (-((1 / 2) * x ^ 2 : ℝ) + remX x)
    let C : ℂ := ((2 * π : ℝ)⁻¹ : ℂ) *
      ((∫ x : ℝ in (-R n)..R n, Real.exp (-(1 / 2) * x ^ 2) : ℝ) : ℂ)
    let D : ℂ := (((2 * π)⁻¹ * Real.sqrt (2 * π) : ℝ) : ℂ)
    have hAB : ‖A - B‖ ≤ 8 * Real.exp (-U n / 8) := by
      have h2pi_c : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      rw [show A - B = (((2 * π : ℝ)⁻¹ * (U n * Real.exp (-u₀ n)) : ℝ) : ℂ) *
          ((2 * π : ℂ) * (elemSymmRange n (d n) (z n) : ℂ) -
            ∫ θ : ℝ in (-δ n)..δ n, Complex.exp (saddlePhase n (d n) (z n) (ρ n) θ)) by
        dsimp only [A, B]; rw [← hchange]; push_cast; field_simp [h2pi_c],
        norm_mul, Complex.norm_of_nonneg (by positivity)]
      calc _ ≤ (2 * π)⁻¹ * (U n * Real.exp (-u₀ n)) *
              (2 * π * ‖Complex.exp (saddlePhase n (d n) (z n) (ρ n) (δ n))‖) := by gcongr
        _ = U n * Real.exp (-u₀ n) * ‖Complex.exp (saddlePhase n (d n) (z n) (ρ n) (δ n))‖ := by
            have := Real.two_pi_pos.ne'; field_simp [this]
        _ ≤ 8 * Real.exp (-U n / 8) := hU_exp_le
    have hBC : ‖B - C‖ ≤ (2 * π)⁻¹ * (4 * δ n * Real.sqrt (8 * π)) := by
      rw [show B - C = (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
          ((∫ x : ℝ in (-R n)..R n, Complex.exp (-((1 / 2) * x ^ 2 : ℝ) + remX x)) -
            ((∫ x : ℝ in (-R n)..R n, Real.exp (-(1 / 2) * x ^ 2) : ℝ) : ℂ)) by
        dsimp only [B, C]; push_cast; ring, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]; gcongr
    have hCD : ‖C - D‖ = (2 * π)⁻¹ *
        ‖(∫ x : ℝ in (-R n)..R n, Real.exp (-(1 / 2) * x ^ 2)) - Real.sqrt (2 * π)‖ := by
      rw [show C - D = (((2 * π)⁻¹ *
          ((∫ x : ℝ in (-R n)..R n, Real.exp (-(1 / 2) * x ^ 2)) - Real.sqrt (2 * π)) : ℝ) : ℂ) by
        dsimp only [C, D]; push_cast; ring, Complex.norm_real, norm_mul,
        Real.norm_of_nonneg (by positivity)]
    have hAD : ‖U n * Real.exp (-u₀ n) * elemSymmRange n (d n) (z n) -
        (2 * π)⁻¹ * Real.sqrt (2 * π)‖ = ‖(A - B) + (B - C) + (C - D)‖ := by
      rw [← Complex.norm_real (U n * Real.exp (-u₀ n) * elemSymmRange n (d n) (z n) -
        (2 * π)⁻¹ * Real.sqrt (2 * π))]
      congr 1; dsimp only [A, D]; push_cast; ring
    rw [hAD]
    linarith [norm_add_le ((A - B) + (B - C)) (C - D), norm_add_le (A - B) (B - C)]
  have hrhs_lim : Tendsto (fun n ↦ 8 * Real.exp (-U n / 8) +
      (2 * π)⁻¹ * (4 * δ n * Real.sqrt (8 * π)) +
      (2 * π)⁻¹ * ‖(∫ x : ℝ in (-R n)..R n, Real.exp (-(1 / 2) * x ^ 2)) -
        Real.sqrt (2 * π)‖) atTop (𝓝 0) := by
    have hinner_lim : Tendsto (fun n ↦ 4 * δ n * Real.sqrt (8 * π)) atTop (𝓝 0) := by
      simpa using (hδ_zero.const_mul 4).mul_const (Real.sqrt (8 * π))
    simpa using (houter_lim.add (hinner_lim.const_mul (2 * π)⁻¹)).add
      ((tendsto_iff_norm_sub_tendsto_zero.1 hgauss_lim).const_mul (2 * π)⁻¹)
  filter_upwards [h_ev_bound, (Metric.tendsto_nhds.1 hrhs_lim) ε hε] with n hle hlt
  rw [Real.dist_eq, ← Real.norm_eq_abs]; rw [Real.dist_eq, sub_zero] at hlt
  exact lt_of_le_of_lt hle (lt_of_le_of_lt (le_abs_self _) hlt)

/-! ### Stirling binomial asymptotic for `d^2 = o(n)` and `d → ∞` -/

private lemma log_one_sub_ge_neg_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -2 * x ≤ Real.log (1 - x) := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h3 : 1 ≤ (1 - x) * Real.exp (2 * x) :=
    (by nlinarith : (1 : ℝ) ≤ (1 - x) * (1 + 2 * x)).trans
      (mul_le_mul_of_nonneg_left h1 (by linarith))
  have hexp : Real.exp (-(2 * x)) ≤ 1 - x := by
    calc Real.exp (-(2 * x)) = 1 * (Real.exp (2 * x))⁻¹ := by rw [one_mul, Real.exp_neg]
      _ ≤ ((1 - x) * Real.exp (2 * x)) * (Real.exp (2 * x))⁻¹ := by gcongr
      _ = 1 - x := mul_inv_cancel_right₀ (Real.exp_pos _).ne' _
  rw [show -2 * x = -(2 * x) by ring, ← Real.log_exp (-(2 * x))]
  exact Real.log_le_log (Real.exp_pos _) hexp

private lemma log_choose_sub_log_prod_div_factorial {n d : ℕ} (hd_le : d ≤ n) :
    Real.log (n.choose d : ℝ) - ((d : ℝ) * Real.log (n : ℝ) - Real.log (d.factorial : ℝ)) =
      ∑ j ∈ Finset.range d, Real.log (1 - (j : ℝ) / (n : ℝ)) := by
  rcases eq_or_ne d 0 with rfl | hd_ne; · simp
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (le_trans (Nat.one_le_iff_ne_zero.2 hd_ne) hd_le)
  have hprod_pos : ∀ j ∈ Finset.range d, 0 < (n : ℝ) - (j : ℝ) := fun j hj ↦ by
    have : (j : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (Finset.mem_range.1 hj) hd_le
    linarith
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hp_ne : (∏ j ∈ Finset.range d, ((n : ℝ) - (j : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j hj ↦ (hprod_pos j hj).ne'
  have hchoose_eq : (n.choose d : ℝ) =
      (∏ j ∈ Finset.range d, ((n : ℝ) - (j : ℝ))) / (d.factorial : ℝ) := by
    have hcast : ((n.descFactorial d : ℕ) : ℝ) = (d.factorial : ℝ) * (n.choose d : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n d
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod,
      Finset.prod_congr rfl fun j hj ↦ Nat.cast_sub (le_trans (Finset.mem_range.1 hj).le hd_le)]
      at hcast
    field_simp [hfac_pos.ne']; linarith
  rw [hchoose_eq, Real.log_div hp_ne hfac_pos.ne', Real.log_prod fun j hj ↦ (hprod_pos j hj).ne',
    show (d : ℝ) * Real.log (n : ℝ) = ∑ _j ∈ Finset.range d, Real.log (n : ℝ) by simp,
    show (∑ j ∈ Finset.range d, Real.log ((n : ℝ) - (j : ℝ))) - Real.log (d.factorial : ℝ) -
      ((∑ _j ∈ Finset.range d, Real.log (n : ℝ)) - Real.log (d.factorial : ℝ)) =
      ∑ j ∈ Finset.range d, (Real.log ((n : ℝ) - (j : ℝ)) - Real.log (n : ℝ)) by
      rw [Finset.sum_sub_distrib]; ring]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← Real.log_div (hprod_pos j hj).ne' hn_pos.ne']; congr 1; field_simp [hn_pos.ne']

private lemma log_choose_asymptotic {d : ℕ → ℕ}
    (hd_bounds : ∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ≤ n)
    (hd_sq : Tendsto (fun n ↦ (d n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0))
    (hd_top : Tendsto d atTop atTop) :
    Tendsto (fun n ↦ Real.log (n.choose (d n) : ℝ) -
        ((d n : ℝ) * Real.log ((n : ℝ) / (d n : ℝ)) + (d n : ℝ) -
          (1 / 2 : ℝ) * Real.log (2 * π * (d n : ℝ)))) atTop (𝓝 0) := by
  have hd_div : Tendsto (fun n ↦ (d n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity) (fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn1; · simp
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      have : (1 : ℝ) ≤ (d n : ℝ) := Nat.one_le_cast.2 (hd_bounds n hn1).1; nlinarith) hd_sq
  have hdesc_lim : Tendsto (fun n ↦ Real.log (n.choose (d n) : ℝ) -
      ((d n : ℝ) * Real.log (n : ℝ) - Real.log ((d n).factorial : ℝ))) atTop (𝓝 0) := by
    have hneg2 : Tendsto (fun n ↦ -2 * ((d n : ℝ) ^ 2 / (n : ℝ))) atTop (𝓝 0) := by
      simpa using hd_sq.const_mul (-2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg2 tendsto_const_nhds ?_ ?_
    · filter_upwards [hd_div.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 2)),
        eventually_ge_atTop 1] with n hn hn1
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn1
      rw [log_choose_sub_log_prod_div_factorial (hd_bounds n hn1).2]
      calc -2 * ((d n : ℝ) ^ 2 / (n : ℝ))
          = ∑ _j ∈ Finset.range (d n), (-2 * ((d n : ℝ) / (n : ℝ))) := by simp; ring
        _ ≤ ∑ j ∈ Finset.range (d n), Real.log (1 - (j : ℝ) / (n : ℝ)) :=
          Finset.sum_le_sum fun j hj ↦ by
            have hjn : (j : ℝ) / (n : ℝ) ≤ (d n : ℝ) / (n : ℝ) :=
              div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.mem_range.1 hj).le) hn_pos.le
            linarith [log_one_sub_ge_neg_two_mul (by positivity) (hjn.trans hn.le)]
    · filter_upwards [hd_div.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 2)),
        eventually_ge_atTop 1] with n hn hn1
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn1
      rw [log_choose_sub_log_prod_div_factorial (hd_bounds n hn1).2]
      exact Finset.sum_nonpos fun j hj ↦ Real.log_nonpos
        (by linarith [(div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.mem_range.1 hj).le)
          hn_pos.le).trans hn.le])
        (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) j) (Nat.cast_nonneg (α := ℝ) n)])
  have hstirling : Tendsto (fun n ↦ Real.log ((d n).factorial : ℝ) -
      ((1 / 2 : ℝ) * Real.log (2 * π * (d n : ℝ)) + (d n : ℝ) * Real.log (d n : ℝ) - (d n : ℝ)))
      atTop (𝓝 0) := by
    have hlim_sub : Tendsto
        (fun n ↦ Real.log (Stirling.stirlingSeq (d n)) - (1 / 2 : ℝ) * Real.log π)
        atTop (𝓝 0) := by
      rw [← show Real.log (√π) - (1 / 2 : ℝ) * Real.log π = 0 by
        rw [Real.log_sqrt Real.pi_pos.le]; ring]
      exact ((Stirling.tendsto_stirlingSeq_sqrt_pi.log
        (Real.sqrt_pos.2 Real.pi_pos).ne').comp hd_top).sub_const _
    refine hlim_sub.congr' (eventually_ge_atTop 1 |>.mono fun n hn1 ↦ ?_)
    dsimp only; have hd_pos : 0 < (d n : ℝ) := Nat.cast_pos.2 (hd_bounds n hn1).1
    rw [Stirling.log_stirlingSeq_formula (d n), Real.log_div hd_pos.ne' (Real.exp_pos 1).ne',
      Real.log_exp, Real.log_mul (by positivity) hd_pos.ne',
      Real.log_mul (by positivity : (2 * π : ℝ) ≠ 0) hd_pos.ne',
      Real.log_mul (by positivity : (2 : ℝ) ≠ 0) Real.pi_pos.ne']; ring
  have hcomb := hdesc_lim.sub hstirling; rw [sub_zero] at hcomb
  refine hcomb.congr' (eventually_ge_atTop 1 |>.mono fun n hn1 ↦ ?_)
  dsimp only; have hd_pos : 0 < (d n : ℝ) := Nat.cast_pos.2 (hd_bounds n hn1).1
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn1
  rw [Real.log_div hn_pos.ne' hd_pos.ne']; ring

/-! ### Probabilistic saddle-point asymptotics and Lemma 2.5 -/

private lemma chebyshev_saddle_upper {n : ℕ} {z : ℕ → ℝ} {ρ : ℝ}
    (hz : ∀ k < n, 0 ≤ z k) (hρ : 0 < ρ) :
    (n : ℝ) * ∑ k ∈ Finset.range n, ρ * z k / (z k + ρ) ^ 2 ≤
      (∑ k ∈ Finset.range n, z k / (z k + ρ)) * ∑ k ∈ Finset.range n, ρ / (z k + ρ) := by
  let a : ℕ → ℝ := fun k ↦ z k / (z k + ρ); let b : ℕ → ℝ := fun k ↦ ρ / (z k + ρ)
  have hsum_nonpos : ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, (a j - a k) * (b j - b k) ≤ 0 :=
    Finset.sum_nonpos fun j hj ↦ Finset.sum_nonpos fun k hk ↦ by
      have hdj : 0 < z j + ρ := by linarith [hz j (Finset.mem_range.1 hj)]
      have hdk : 0 < z k + ρ := by linarith [hz k (Finset.mem_range.1 hk)]
      rw [show (a j - a k) * (b j - b k) =
          -(ρ ^ 2 * (z j - z k) ^ 2 / ((z j + ρ) ^ 2 * (z k + ρ) ^ 2)) by
        dsimp only [a, b]; field_simp [hdj.ne', hdk.ne']; ring]
      linarith [show 0 ≤ ρ ^ 2 * (z j - z k) ^ 2 / ((z j + ρ) ^ 2 * (z k + ρ) ^ 2) by positivity]
  have hid : ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, (a j - a k) * (b j - b k) =
      2 * ((n : ℝ) * (∑ k ∈ Finset.range n, a k * b k) -
        (∑ k ∈ Finset.range n, a k) * ∑ k ∈ Finset.range n, b k) := by
    simp_rw [show ∀ j k : ℕ, (a j - a k) * (b j - b k) =
      a j * b j - a j * b k - a k * b j + a k * b k from fun _ _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.mul_sum]; ring
  rw [hid, Finset.sum_congr rfl fun k _ ↦ show a k * b k = ρ * z k / (z k + ρ) ^ 2 by
    dsimp only [a, b]; rw [div_mul_div_comm, ← sq, mul_comm (z k)]] at hsum_nonpos; linarith

private lemma cauchy_saddle_lower {n : ℕ} {z : ℕ → ℝ} {ρ : ℝ} (hz : ∀ k < n, 0 ≤ z k) :
    (∑ k ∈ Finset.range n, z k / (z k + ρ)) ^ 2 ≤
      (∑ k ∈ Finset.range n, z k / (z k + ρ) ^ 2) * ∑ k ∈ Finset.range n, z k := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
    (fun k ↦ Real.sqrt (z k) / (z k + ρ)) (fun k ↦ Real.sqrt (z k))
  rwa [Finset.sum_congr rfl fun k hk ↦
      show (Real.sqrt (z k) / (z k + ρ)) * Real.sqrt (z k) = z k / (z k + ρ) by
        rw [div_mul_eq_mul_div, Real.mul_self_sqrt (hz k (Finset.mem_range.1 hk))],
    Finset.sum_congr rfl fun k hk ↦
      show (Real.sqrt (z k) / (z k + ρ)) ^ 2 = z k / (z k + ρ) ^ 2 by
        rw [div_pow, Real.sq_sqrt (hz k (Finset.mem_range.1 hk))],
    Finset.sum_congr rfl fun k hk ↦ Real.sq_sqrt (hz k (Finset.mem_range.1 hk))] at hcs

private lemma slln_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → ℝ} (hZ_indep : iIndepFun Z P) (hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (φ : ℝ → ℝ) (hφ_meas : Measurable φ) (hφ_int : Integrable (fun ω ↦ φ (Z 0 ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (∑ k ∈ Finset.range n, φ (Z k ω)) / (n : ℝ)) atTop
      (𝓝 (∫ ω, φ (Z 0 ω) ∂P)) :=
  ProbabilityTheory.strong_law_ae_real (fun k ω ↦ φ (Z k ω)) hφ_int
    (fun _ _ hij ↦ (hZ_indep.indepFun hij).comp hφ_meas hφ_meas)
    (fun k ↦ (hZ_ident k).comp hφ_meas)

private lemma saddle_sum_comp_eq {n d : ℕ} {z : ℕ → ℝ} {ρ : ℝ}
    (hz : ∀ k < n, 0 ≤ z k) (hρ : 0 < ρ)
    (hspec : ∑ k ∈ Finset.range n, ρ / (z k + ρ) = (n : ℝ) - (d : ℝ)) :
    ∑ k ∈ Finset.range n, z k / (z k + ρ) = (d : ℝ) := by
  have h1 : (∑ k ∈ Finset.range n, z k / (z k + ρ)) +
      ∑ k ∈ Finset.range n, ρ / (z k + ρ) = (n : ℝ) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k hk ↦
      show z k / (z k + ρ) + ρ / (z k + ρ) = 1 by
        have := hz k (Finset.mem_range.1 hk); field_simp [show z k + ρ ≠ 0 by linarith],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  linarith

private lemma integral_lt_one_of_compl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
    (hf_01 : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) (hg_01 : ∀ ω, 0 ≤ g ω ∧ g ω ≤ 1)
    (hsum : ∀ ω, f ω + g ω = 1) (hsupp : 0 < P (Function.support g)) :
    (∫ ω, f ω ∂P) < 1 := by
  have hf_int : Integrable f P := (integrable_const (1 : ℝ)).mono' hf_m.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hf_01 ω).1]; exact (hf_01 ω).2)
  have hg_int : Integrable g P := (integrable_const (1 : ℝ)).mono' hg_m.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hg_01 ω).1]; exact (hg_01 ω).2)
  have hg_pos : 0 < ∫ ω, g ω ∂P :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω ↦ (hg_01 ω).1) hg_int).2 hsupp
  have h1 : (∫ ω, f ω ∂P) + (∫ ω, g ω ∂P) = 1 := by rw [← integral_add hf_int hg_int]; simp [hsum]
  linarith

private lemma saddle_expectation_bounds
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX_nonneg : ∀ ω, 0 ≤ X ω)
    (hX_int : Integrable X P) (hX_mean : ∫ ω, X ω ∂P = 1) :
    (∫ ω, (if X ω = 0 then (1 : ℝ) else 0) ∂P) < 1 ∧
    (∀ m : ℕ, (∫ ω, ((m + 1 : ℝ) / (X ω + (m + 1 : ℝ))) ∂P) < 1) ∧
    Tendsto (fun m : ℕ ↦ ∫ ω, X ω * (m + 1 : ℝ) / (X ω + (m + 1 : ℝ)) ∂P) atTop (𝓝 1) := by
  have hX_pos_meas : 0 < P {ω | X ω ≠ 0} := by
    rw [show {ω | X ω ≠ 0} = Function.support X from rfl, ← integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall hX_nonneg) hX_int, hX_mean]; exact zero_lt_one
  refine ⟨?_, ?_, ?_⟩
  · have hEq : MeasurableSet {ω : Ω | X ω = 0} := measurableSet_eq_fun hX_meas measurable_const
    refine integral_lt_one_of_compl (g := fun ω ↦ if X ω = 0 then (0 : ℝ) else 1)
      (Measurable.ite hEq measurable_const measurable_const)
      (Measurable.ite hEq measurable_const measurable_const)
      (fun ω ↦ by split_ifs <;> norm_num) (fun ω ↦ by split_ifs <;> norm_num)
      (fun ω ↦ by split_ifs <;> ring) ?_
    rwa [show Function.support (fun ω ↦ if X ω = 0 then (0 : ℝ) else 1) = {ω | X ω ≠ 0} by
      ext ω; simp]
  · intro m; let c : ℝ := (m + 1 : ℝ); have hc : 0 < c := by positivity
    refine integral_lt_one_of_compl (f := fun ω ↦ c / (X ω + c)) (g := fun ω ↦ X ω / (X ω + c))
      (measurable_const.div (hX_meas.add measurable_const))
      (hX_meas.div (hX_meas.add measurable_const))
      (fun ω ↦ ⟨by have := hX_nonneg ω; positivity,
        (div_le_one (by linarith [hX_nonneg ω])).2 (by linarith [hX_nonneg ω])⟩)
      (fun ω ↦ ⟨by have := hX_nonneg ω; positivity,
        (div_le_one (by linarith [hX_nonneg ω])).2 (by linarith [hX_nonneg ω])⟩)
      (fun ω ↦ by have := hX_nonneg ω; field_simp [show X ω + c ≠ 0 by linarith]; ring) ?_
    rwa [show Function.support (fun ω ↦ X ω / (X ω + c)) = {ω | X ω ≠ 0} by
      ext ω; simp only [Function.mem_support, mem_ofPred_eq, div_ne_zero_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith [hX_nonneg ω]⟩⟩]
  · have hlim : Tendsto (fun m : ℕ ↦ ∫ ω, X ω * (m + 1 : ℝ) / (X ω + (m + 1 : ℝ)) ∂P)
        atTop (𝓝 (∫ ω, X ω ∂P)) :=
      MeasureTheory.tendsto_integral_of_dominated_convergence X
        (fun m ↦ ((hX_meas.mul_const _).div (hX_meas.add measurable_const)).aestronglyMeasurable)
        hX_int (fun m ↦ Filter.Eventually.of_forall fun ω ↦ by
          have hx := hX_nonneg ω; have hm : 0 < (m + 1 : ℝ) := by positivity
          rw [Real.norm_of_nonneg (by positivity), mul_div_assoc]
          exact mul_le_of_le_one_right hx ((div_le_one (by linarith)).2 (by linarith)))
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [show (fun m : ℕ ↦ X ω * (m + 1 : ℝ) / (X ω + (m + 1 : ℝ))) =
              fun m : ℕ ↦ X ω * (X ω / (m + 1 : ℝ) + 1)⁻¹ by
            ext m; have hx := hX_nonneg ω; have hm : 0 < (m + 1 : ℝ) := by positivity
            field_simp [hm.ne', show X ω + (m + 1 : ℝ) ≠ 0 by linarith]]
          have hnat : Tendsto (fun m : ℕ ↦ (m + 1 : ℝ)) atTop atTop :=
            (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
          have h1 : Tendsto (fun m : ℕ ↦ X ω / (m + 1 : ℝ) + 1) atTop (𝓝 (0 + 1)) :=
            (tendsto_const_nhds.div_atTop hnat).add tendsto_const_nhds
          simpa using (h1.inv₀ (by norm_num)).const_mul (X ω))
    rwa [hX_mean] at hlim

private lemma ae_saddlePoint_asymptotics
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hZ_nonneg : ∀ k ω, 0 ≤ Z k ω)
    (hZ_int : Integrable (Z 0) P) (hZ_mean : ∫ ω, Z 0 ω ∂P = 1)
    {d : ℕ → ℕ} (hd_bounds : ∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ≤ n)
    (hd_div : Tendsto (fun n ↦ (d n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P,
      (∀ᶠ n in atTop,
        let ρ := saddlePointRadius n (d n) (fun k ↦ Z k ω)
        d n < n ∧
        (Finset.filter (fun k ↦ Z k ω = 0) (Finset.range n)).card < n - d n ∧
        ∑ k ∈ Finset.range n, ρ / (Z k ω + ρ) = (n : ℝ) - (d n : ℝ)) ∧
      Tendsto (fun n ↦ (∑ k ∈ Finset.range n, Z k ω) / (n : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ saddlePointRadius n (d n) (fun k ↦ Z k ω) * (d n : ℝ) / (n : ℝ))
        atTop (𝓝 1) := by
  obtain ⟨h1_lt_p0, hmean_c_lt, hdct⟩ :=
    saddle_expectation_bounds (hZ_meas 0) (hZ_nonneg 0) hZ_int hZ_mean
  have hslln_Z : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ (∑ k ∈ Finset.range n, Z k ω) / (n : ℝ)) atTop (𝓝 1) := by
    simpa [hZ_mean] using slln_comp hZ_indep hZ_ident id measurable_id hZ_int
  have hslln_zero : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ (∑ k ∈ Finset.range n, if Z k ω = 0 then (1 : ℝ) else 0) / (n : ℝ))
        atTop (𝓝 (∫ ω, (if Z 0 ω = 0 then (1 : ℝ) else 0) ∂P)) := by
    let φ : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0
    have hφ : Measurable φ := Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const measurable_const
    exact slln_comp hZ_indep hZ_ident φ hφ ((integrable_const (1 : ℝ)).mono'
      (hφ.comp (hZ_meas 0)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only [φ]; split_ifs <;> norm_num))
  have hslln_c : ∀ᵐ ω ∂P, ∀ m : ℕ,
      Tendsto (fun n ↦ (∑ k ∈ Finset.range n, (m + 1 : ℝ) / (Z k ω + (m + 1 : ℝ))) / (n : ℝ))
        atTop (𝓝 (∫ ω, (m + 1 : ℝ) / (Z 0 ω + (m + 1 : ℝ)) ∂P)) := by
    rw [MeasureTheory.ae_all_iff]; intro m
    let φ : ℝ → ℝ := fun x ↦ (m + 1 : ℝ) / (x + (m + 1 : ℝ))
    have hφ : Measurable φ := measurable_const.div (measurable_id.add measurable_const)
    exact slln_comp hZ_indep hZ_ident φ hφ ((integrable_const (1 : ℝ)).mono'
      (hφ.comp (hZ_meas 0)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
        have hz := hZ_nonneg 0 ω; have hm : 0 < (m + 1 : ℝ) := by positivity
        dsimp only [φ]; rw [Real.norm_of_nonneg (by positivity)]
        exact (div_le_one (by linarith)).2 (by linarith)))
  have hslln_Zc : ∀ᵐ ω ∂P, ∀ m : ℕ,
      Tendsto
        (fun n ↦ (∑ k ∈ Finset.range n, Z k ω * (m + 1 : ℝ) / (Z k ω + (m + 1 : ℝ))) / (n : ℝ))
        atTop (𝓝 (∫ ω, Z 0 ω * (m + 1 : ℝ) / (Z 0 ω + (m + 1 : ℝ)) ∂P)) := by
    rw [MeasureTheory.ae_all_iff]; intro m
    let φ : ℝ → ℝ := fun x ↦ x * (m + 1 : ℝ) / (x + (m + 1 : ℝ))
    have hφ : Measurable φ := (measurable_id.mul_const _).div (measurable_id.add measurable_const)
    exact slln_comp hZ_indep hZ_ident φ hφ
      (hZ_int.mono' (hφ.comp (hZ_meas 0)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          have hz := hZ_nonneg 0 ω; have hm : 0 < (m + 1 : ℝ) := by positivity
          dsimp only [φ]; rw [Real.norm_of_nonneg (by positivity), mul_div_assoc]
          exact mul_le_of_le_one_right hz ((div_le_one (by linarith)).2 (by linarith))))
  filter_upwards [hslln_Z, hslln_zero, hslln_c, hslln_Zc] with ω hZ_lim h0_lim hc_lim hZc_lim
  let p₀ := ∫ ω', (if Z 0 ω' = 0 then (1 : ℝ) else 0) ∂P
  have hev_spec : ∀ᶠ n in atTop,
      let ρ := saddlePointRadius n (d n) (fun k ↦ Z k ω)
      d n < n ∧ (Finset.filter (fun k ↦ Z k ω = 0) (Finset.range n)).card < n - d n ∧
      ∑ k ∈ Finset.range n, ρ / (Z k ω + ρ) = (n : ℝ) - (d n : ℝ) := by
    have hp0_nonneg : 0 ≤ p₀ := integral_nonneg fun _ ↦ by split_ifs <;> norm_num
    filter_upwards [h0_lim.eventually (gt_mem_nhds (show p₀ < p₀ + (1 - p₀) / 3 by linarith)),
      hd_div.eventually (gt_mem_nhds (show 0 < (1 - p₀) / 3 by linarith)),
      eventually_ge_atTop 1] with n h0_n hd_n hn1
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn1
    have hd_lt_n : d n < n := Nat.cast_lt.1 ((div_lt_one hn_pos).1 (by linarith))
    have hcard_eq : ((Finset.filter (fun k ↦ Z k ω = 0) (Finset.range n)).card : ℝ) =
        ∑ k ∈ Finset.range n, if Z k ω = 0 then (1 : ℝ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    have hcard_lt : (Finset.filter (fun k ↦ Z k ω = 0) (Finset.range n)).card < n - d n := by
      have hlt_r : ((Finset.filter (fun k ↦ Z k ω = 0) (Finset.range n)).card : ℝ) <
          (n : ℝ) - (d n : ℝ) := by
        rw [hcard_eq]; nlinarith [(div_lt_iff₀ hn_pos).1 h0_n, (div_lt_iff₀ hn_pos).1 hd_n]
      rw [← Nat.cast_sub hd_lt_n.le] at hlt_r; exact Nat.cast_lt.1 hlt_r
    exact ⟨hd_lt_n, hcard_lt,
      saddlePointRadius_spec (hd_bounds n hn1).1 hd_lt_n (fun k _ ↦ hZ_nonneg k ω) hcard_lt⟩
  have hρ_gt : ∀ m : ℕ,
      ∀ᶠ n in atTop, (m + 1 : ℝ) < saddlePointRadius n (d n) (fun k ↦ Z k ω) := by
    intro m; let μc := ∫ ω', (m + 1 : ℝ) / (Z 0 ω' + (m + 1 : ℝ)) ∂P; have hlt1 := hmean_c_lt m
    filter_upwards [hev_spec,
      (hc_lim m).eventually (gt_mem_nhds (show μc < μc + (1 - μc) / 3 by linarith)),
      hd_div.eventually (gt_mem_nhds (show 0 < (1 - μc) / 3 by linarith)),
      eventually_ge_atTop 1] with n hsp hc_n hd_n hn1
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn1
    have hlt_sum : saddleSum n (fun k ↦ Z k ω) (m + 1 : ℝ) <
        saddleSum n (fun k ↦ Z k ω) (saddlePointRadius n (d n) (fun k ↦ Z k ω)) := by
      change (∑ k ∈ Finset.range n, (m + 1 : ℝ) / (Z k ω + (m + 1 : ℝ))) <
        ∑ k ∈ Finset.range n, saddlePointRadius n (d n) (fun k ↦ Z k ω) /
          (Z k ω + saddlePointRadius n (d n) (fun k ↦ Z k ω))
      rw [hsp.2.2]; nlinarith [(div_lt_iff₀ hn_pos).1 hc_n, (div_lt_iff₀ hn_pos).1 hd_n]
    exact ((strictMonoOn_saddleSum (n := n) (fun k _ ↦ hZ_nonneg k ω)
      (by have := hsp.2.1; omega)).lt_iff_lt (show (0 : ℝ) < (m + 1 : ℝ) by positivity)
      (saddlePointRadius_pos n (d n) _)).1 hlt_sum
  have hρd_lim : Tendsto (fun n ↦ saddlePointRadius n (d n) (fun k ↦ Z k ω) * (d n : ℝ) / (n : ℝ))
      atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.1 hdct (ε / 2) (by linarith)).exists
    have hμm_gt : 1 - ε / 2 < ∫ ω', Z 0 ω' * (m + 1 : ℝ) / (Z 0 ω' + (m + 1 : ℝ)) ∂P := by
      rw [Real.dist_eq] at hm; linarith [(abs_lt.1 hm).1]
    filter_upwards [hev_spec, hρ_gt m,
      hZ_lim.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + ε by linarith)),
      (hZc_lim m).eventually (lt_mem_nhds (show 1 - ε <
        ∫ ω', Z 0 ω' * (m + 1 : ℝ) / (Z 0 ω' + (m + 1 : ℝ)) ∂P by linarith)),
      eventually_ge_atTop 1] with n hsp hρm hZ_n hZc_n hn1
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn1
    let ρ := saddlePointRadius n (d n) (fun k ↦ Z k ω)
    have hρ_pos : 0 < ρ := saddlePointRadius_pos n (d n) _
    have hid : ρ * (d n : ℝ) / (n : ℝ) =
        (∑ k ∈ Finset.range n, Z k ω * ρ / (Z k ω + ρ)) / (n : ℝ) := by
      rw [← saddle_sum_comp_eq (fun k _ ↦ hZ_nonneg k ω) hρ_pos hsp.2.2, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hupper : ρ * (d n : ℝ) / (n : ℝ) ≤ (∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) := by
      rw [hid]; refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ ?_) hn_pos.le
      have hz := hZ_nonneg k ω; rw [mul_div_assoc]
      exact mul_le_of_le_one_right hz ((div_le_one (by linarith)).2 (by linarith))
    have hlower : (∑ k ∈ Finset.range n, Z k ω * (m + 1 : ℝ) / (Z k ω + (m + 1 : ℝ))) / (n : ℝ) ≤
        ρ * (d n : ℝ) / (n : ℝ) := by
      rw [hid]; refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ ?_) hn_pos.le
      have hz := hZ_nonneg k ω; have hρm' : (m + 1 : ℝ) < ρ := hρm
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg (Z k ω)]
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  exact ⟨hev_spec, hZ_lim, hρd_lim⟩

/-- Convergence in probability `ρ_n d(n) / n → 1` for the saddle-point radius of i.i.d.
nonnegative unit-mean random variables when `d(n) / n → 0`. -/
lemma saddlePointRadius_mul_div_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hZ_nonneg : ∀ k ω, 0 ≤ Z k ω)
    (hZ_int : Integrable (Z 0) P) (hZ_mean : ∫ ω, Z 0 ω ∂P = 1)
    {d : ℕ → ℕ} (hd_bounds : ∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ≤ n)
    (hd_div : Tendsto (fun n ↦ (d n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ saddlePointRadius n (d n) (fun k ↦ Z k ω) * (d n : ℝ) / (n : ℝ))
      atTop 1 := by
  refine MeasureTheory.tendstoInMeasure_of_tendsto_ae (fun n ↦ (((measurable_saddlePointRadius n
    (d n) hZ_meas).mul_const _).div_const _).aestronglyMeasurable) ?_
  filter_upwards [ae_saddlePoint_asymptotics hZ_meas hZ_indep hZ_ident hZ_nonneg hZ_int hZ_mean
    hd_bounds hd_div] with _ hω; exact hω.2.2

/-- Saddle-point logarithmic asymptotic representation of the normalized elementary symmetric
random polynomial `S_n^{(d)} / n.choose d` when `d(n)^2 / n → 0` and `d(n) → ∞`. -/
theorem lemma_2_5
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hZ_nonneg : ∀ k ω, 0 ≤ Z k ω)
    (hZ_int : Integrable (Z 0) P) (hZ_mean : ∫ ω, Z 0 ω ∂P = 1)
    {d : ℕ → ℕ} (hd_bounds : ∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ≤ n)
    (hd_sq : Tendsto (fun n ↦ (d n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0))
    (hd_top : Tendsto d atTop atTop) :
    TendstoInMeasure P
      (fun n ω ↦
        let ρ := saddlePointRadius n (d n) (fun k ↦ Z k ω)
        Real.log (elemSymmRV n (d n) Z ω / (n.choose (d n) : ℝ)) -
          ((∑ k ∈ Finset.range n, Real.log (Z k ω / ρ + 1)) -
            (d n : ℝ) + (d n : ℝ) * Real.log (ρ * (d n : ℝ) / (n : ℝ))))
      atTop 0 := by
  have hd_div : Tendsto (fun n ↦ (d n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity) (fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn1; · simp
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      have : (1 : ℝ) ≤ (d n : ℝ) := Nat.one_le_cast.2 (hd_bounds n hn1).1; nlinarith) hd_sq
  have hchoose := log_choose_asymptotic hd_bounds hd_sq hd_top
  refine MeasureTheory.tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_) ?_
  · have hρm := measurable_saddlePointRadius n (d n) hZ_meas
    exact ((Real.measurable_log.comp ((measurable_elemSymmRV n (d n) hZ_meas).div_const _)).sub
      (((Finset.measurable_sum _ fun k _ ↦ Real.measurable_log.comp
          (((hZ_meas k).div hρm).add measurable_const)).sub measurable_const).add
        (measurable_const.mul (Real.measurable_log.comp
          ((hρm.mul_const _).div_const _))))).aestronglyMeasurable
  · filter_upwards [ae_saddlePoint_asymptotics hZ_meas hZ_indep hZ_ident hZ_nonneg hZ_int hZ_mean
      hd_bounds hd_div] with ω ⟨hev_spec, hZ_lim, hρd_lim⟩
    let ρ : ℕ → ℝ := fun n ↦ saddlePointRadius n (d n) (fun k ↦ Z k ω)
    let W : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, ρ n * Z k ω / (Z k ω + ρ n) ^ 2
    let u₀ : ℕ → ℝ := fun n ↦
      (∑ k ∈ Finset.range n, Real.log (Z k ω + ρ n)) - ((n : ℝ) - (d n : ℝ)) * Real.log (ρ n)
    have hW_div_lim : Tendsto (fun n ↦ W n / (d n : ℝ)) atTop (𝓝 1) := by
      have hup_lim : Tendsto (fun n ↦ 1 - (d n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hd_div
      have hlow_lim : Tendsto (fun n ↦
          (ρ n * (d n : ℝ) / (n : ℝ)) / ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ)))
          atTop (𝓝 1) := by
        have h := Tendsto.div hρd_lim hZ_lim one_ne_zero; rw [div_one] at h; exact h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
      · filter_upwards [hev_spec, hZ_lim.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
          eventually_ge_atTop 1] with n hsp hZ_pos hn1
        have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn1
        have hd_pos : 0 < (d n : ℝ) := Nat.cast_pos.2 (hd_bounds n hn1).1
        have hρ_pos : 0 < ρ n := saddlePointRadius_pos n (d n) _
        have hcs := cauchy_saddle_lower (n := n) (ρ := ρ n) (fun k _ ↦ hZ_nonneg k ω)
        rw [saddle_sum_comp_eq (fun k _ ↦ hZ_nonneg k ω) hρ_pos hsp.2.2] at hcs
        have hW_eq : W n = ρ n * ∑ k ∈ Finset.range n, Z k ω / (Z k ω + ρ n) ^ 2 := by
          dsimp only [W]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have h1 : (d n : ℝ) ^ 2 * ρ n ≤ W n * ∑ k ∈ Finset.range n, Z k ω := by
          rw [hW_eq, mul_assoc]; nlinarith
        rw [div_le_div_iff₀ hZ_pos hd_pos,
          show ρ n * (d n : ℝ) / (n : ℝ) * (d n : ℝ) = ((d n : ℝ) ^ 2 * ρ n) / (n : ℝ) by ring,
          show W n * ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ)) =
            (W n * ∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) by ring]
        exact div_le_div_of_nonneg_right h1 hn_pos.le
      · filter_upwards [hev_spec, eventually_ge_atTop 1] with n hsp hn1
        have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn1
        have hd_pos : 0 < (d n : ℝ) := Nat.cast_pos.2 (hd_bounds n hn1).1
        have hρ_pos : 0 < ρ n := saddlePointRadius_pos n (d n) _
        have hcheb := chebyshev_saddle_upper (n := n) (fun k _ ↦ hZ_nonneg k ω) hρ_pos
        rw [saddle_sum_comp_eq (fun k _ ↦ hZ_nonneg k ω) hρ_pos hsp.2.2, hsp.2.2] at hcheb
        rw [div_le_iff₀ hd_pos, show (1 - (d n : ℝ) / (n : ℝ)) * (d n : ℝ) =
          (d n : ℝ) * ((n : ℝ) - (d n : ℝ)) / (n : ℝ) by field_simp [hn_pos.ne']]
        exact (le_div_iff₀ hn_pos).2 (by dsimp only [W]; linarith)
    have hW_top : Tendsto W atTop atTop :=
      ((tendsto_natCast_atTop_atTop.comp hd_top).atTop_mul_pos zero_lt_one hW_div_lim).congr'
        ((eventually_ge_atTop 1).mono fun n hn1 ↦ by
          change (d n : ℝ) * (W n / (d n : ℝ)) = W n
          field_simp [(Nat.cast_pos (α := ℝ).2 (hd_bounds n hn1).1).ne'])
    have hsaddle : Tendsto (fun n ↦ Real.sqrt (2 * π * W n) * Real.exp (-u₀ n) *
        elemSymmRange n (d n) (fun k ↦ Z k ω)) atTop (𝓝 1) :=
      deterministic_saddle_point_asymptotic (d := d) (z := fun _ k ↦ Z k ω) (ρ := ρ)
        (by filter_upwards [hev_spec] with n hsp
            exact ⟨hsp.1.le, fun k _ ↦ hZ_nonneg k ω, saddlePointRadius_pos n (d n) _, hsp.2.2⟩)
        hW_top
    have hlog_s : Tendsto (fun n ↦ Real.log (Real.sqrt (2 * π * W n) * Real.exp (-u₀ n) *
        elemSymmRange n (d n) (fun k ↦ Z k ω))) atTop (𝓝 0) :=
      Real.log_one ▸ hsaddle.log one_ne_zero
    have hlog_w : Tendsto (fun n ↦ (1 / 2 : ℝ) * Real.log (W n / (d n : ℝ))) atTop (𝓝 0) := by
      simpa using (hW_div_lim.log one_ne_zero).const_mul (1 / 2 : ℝ)
    have hcomb := (hlog_s.sub hlog_w).sub hchoose; simp only [sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hev_spec, hsaddle.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hW_top.eventually (eventually_gt_atTop 0), eventually_ge_atTop 1] with n _ hs_pos hW_pos hn1
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn1
    have hd_pos : 0 < (d n : ℝ) := Nat.cast_pos.2 (hd_bounds n hn1).1
    have hρ_pos : 0 < ρ n := saddlePointRadius_pos n (d n) _
    have hch_pos : 0 < (n.choose (d n) : ℝ) :=
      Nat.cast_pos.2 (Nat.choose_pos (hd_bounds n hn1).2)
    have hS_pos : 0 < elemSymmRange n (d n) (fun k ↦ Z k ω) := by
      by_contra hle; push Not at hle
      linarith [mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ Real.sqrt (2 * π * W n) * Real.exp (-u₀ n) by positivity) hle]
    have hu₀_eq : u₀ n = (∑ k ∈ Finset.range n, Real.log (Z k ω / ρ n + 1)) +
        (d n : ℝ) * Real.log (ρ n) := by
      dsimp only [u₀]
      rw [Finset.sum_congr rfl fun k _ ↦ show Real.log (Z k ω + ρ n) =
          Real.log (Z k ω / ρ n + 1) + Real.log (ρ n) by
        have := hZ_nonneg k ω; rw [← Real.log_mul (by positivity) hρ_pos.ne']; congr 1
        field_simp [hρ_pos.ne'], Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]; ring
    dsimp only; rw [elemSymmRV_eq_elemSymmRange, Real.log_div hS_pos.ne' hch_pos.ne',
      Real.log_mul (by positivity) hS_pos.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_sqrt (by positivity), Real.log_exp, Real.log_div hW_pos.ne' hd_pos.ne',
      Real.log_mul (by positivity : (2 * π : ℝ) ≠ 0) hW_pos.ne',
      Real.log_mul (by positivity : (2 * π : ℝ) ≠ 0) hd_pos.ne',
      Real.log_div (by positivity : ρ n * (d n : ℝ) ≠ 0) hn_pos.ne',
      Real.log_mul hρ_pos.ne' hd_pos.ne', Real.log_div hn_pos.ne' hd_pos.ne', hu₀_eq]; ring

end Papers.arxiv_2111_04296
