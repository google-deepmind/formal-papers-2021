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

public import Papers.arxiv_2111_04296.ElemSymmSymmetrization
import Mathlib.Probability.Independence.Integration

/-!
# Equivalence `(ii) ↔ (iii)` for the Mean Rate and Truncated Moments (`arXiv:2111.04296`)

This module proves the necessity direction `(ii) → (iii)` (via symmetrization, Lévy's maximal
inequality, the characteristic-function cosine bound `cos u ≤ 1 - 2 u^2 / π^2`, and truncation
mean/variance splitting) and concludes the full equivalence `(ii) ↔ (iii)` of Theorem 2.4 of
Yaskov (*Electron. Commun. Probab.* **28**, 2023, `arXiv:2111.04296`).

## Main declarations

* `Papers.arxiv_2111_04296.iii_of_ii_and_d_sq_div_tendsto_zero`: deduction of `(iii)` from
  `(ii)` and `d^2 = o(n)` under standard Lean axioms.
* `Papers.arxiv_2111_04296.theorem_2_4_ii_iff_iii`: equivalence `(ii) ↔ (iii)` of Theorem 2.4.

## Source correspondence

* `main.tex`:
  * Theorem 2.4 (lines 151–159): equivalence between `(ii)` and `(iii)`.
  * Proof of Theorem 2.4 (lines 282–308): Kolmogorov–Rogozin `d^2 = o(n)` and degenerate WLLN
    characterization `(ii) ↔ (iii)`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2111_04296

/-! ### Implication `(ii) → (iii)` via symmetrization and cosine characteristic bound -/

lemma iii_of_ii_and_d_sq_div_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hZ_nonneg : ∀ k ω, 0 ≤ Z k ω)
    (hZ_int : Integrable (Z 0) P) (hZ_mean : ∫ ω, Z 0 ω ∂P = 1)
    {d : ℕ → ℕ} (hd_bounds : ∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ≤ n)
    (hd_sq : Tendsto (fun n ↦ (d n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0))
    (hii : TendstoInMeasure P
      (fun n ω ↦ (d n : ℝ) * ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) - 1)) atTop 0) :
    Tendsto (fun n ↦ (d n : ℝ) * ∫ ω in {ω | (n : ℝ) < (d n : ℝ) * Z 0 ω}, Z 0 ω ∂P)
      atTop (𝓝 0) ∧
    Tendsto (fun n ↦
        ((d n : ℝ) ^ 2 / (n : ℝ)) * ∫ ω in {ω | (d n : ℝ) * Z 0 ω ≤ (n : ℝ)}, Z 0 ω ^ 2 ∂P)
      atTop (𝓝 0) := by
  let Q := P.prod P
  let ξ : ℕ → Ω → ℝ := fun n ω ↦ (d n : ℝ) * ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) - 1)
  have hsymm_sum : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ Q.real {p : Ω × Ω |
      ε ≤ |((d n : ℝ) / (n : ℝ)) * ∑ k ∈ Finset.range n, (Z k p.1 - Z k p.2)|}) atTop (𝓝 0) := by
    intro ε hε
    have hξ := tendstoInMeasure_zero_iff_measureReal.1 hii (ε / 2) (by linarith)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa only [add_zero] using hξ.add hξ)
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn1).ne'
    have hsub : {p : Ω × Ω |
        ε ≤ |((d n : ℝ) / (n : ℝ)) * ∑ k ∈ Finset.range n, (Z k p.1 - Z k p.2)|} ⊆
        (Prod.fst ⁻¹' {ω | ε / 2 ≤ |ξ n ω|}) ∪ (Prod.snd ⁻¹' {ω | ε / 2 ≤ |ξ n ω|}) := by
      intro p hp; simp only [mem_ofPred_eq, mem_union, mem_preimage] at hp ⊢
      by_contra hnot; rw [not_or, not_le, not_le] at hnot
      have heq : ((d n : ℝ) / (n : ℝ)) * ∑ k ∈ Finset.range n, (Z k p.1 - Z k p.2) =
          ξ n p.1 - ξ n p.2 := by
        dsimp only [ξ]; rw [Finset.sum_sub_distrib]; field_simp [hn_pos]; ring
      rw [heq] at hp; linarith [abs_sub (ξ n p.1) (ξ n p.2)]
    have hm1 : Q.real (Prod.fst ⁻¹' {ω | ε / 2 ≤ |ξ n ω|}) = P.real {ω | ε / 2 ≤ |ξ n ω|} := by
      rw [show (Prod.fst : Ω × Ω → Ω) ⁻¹' {ω | ε / 2 ≤ |ξ n ω|} =
          {ω | ε / 2 ≤ |ξ n ω|} ×ˢ univ from by ext p; simp,
        measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
    have hm2 : Q.real (Prod.snd ⁻¹' {ω | ε / 2 ≤ |ξ n ω|}) = P.real {ω | ε / 2 ≤ |ξ n ω|} := by
      rw [show (Prod.snd : Ω × Ω → Ω) ⁻¹' {ω | ε / 2 ≤ |ξ n ω|} =
          univ ×ˢ {ω | ε / 2 ≤ |ξ n ω|} from by ext p; simp,
        measureReal_def, Measure.prod_prod, measure_univ, one_mul, ← measureReal_def]
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq ?_)
    dsimp only [ξ] at hm1 hm2; rw [hm1, hm2]
  have hmax_symm : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ Q.real {p : Ω × Ω |
      ∃ k < n, δ * ((n : ℝ) / (d n : ℝ)) < |Z k p.1 - Z k p.2|}) atTop (𝓝 0) := by
    intro δ hδ
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa only [mul_zero] using (hsymm_sum (δ / 2) (by linarith)).const_mul 2)
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    have hd_pos : (0 : ℝ) < d n := Nat.cast_pos.2 (hd_bounds n hn1).1
    have hlevy := symm_max_le_two_sum (n := n) hZ_meas hZ_indep
      (by positivity : 0 ≤ (δ / 2) * ((n : ℝ) / (d n : ℝ)))
    rw [show 2 * ((δ / 2) * ((n : ℝ) / (d n : ℝ))) = δ * ((n : ℝ) / (d n : ℝ)) by ring] at hlevy
    refine hlevy.trans (mul_le_mul_of_nonneg_left (measureReal_mono fun p hp ↦ ?_) zero_le_two)
    simp only [mem_ofPred_eq] at hp ⊢
    have hdn : 0 < (d n : ℝ) / (n : ℝ) := div_pos hd_pos hn_pos
    have hm := mul_lt_mul_of_pos_left hp hdn
    rw [show ((d n : ℝ) / (n : ℝ)) * ((δ / 2) * ((n : ℝ) / (d n : ℝ))) = δ / 2 by
        field_simp [hn_pos.ne', hd_pos.ne'],
      ← abs_of_pos hdn, ← abs_mul] at hm
    exact hm.le
  have hn_tail : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n : ℕ ↦ (n : ℝ) * P.real {ω | δ * ((n : ℝ) / (d n : ℝ)) < Z 0 ω}) atTop (𝓝 0) := by
    intro δ hδ
    have hMed : (1 / 2 : ℝ) ≤ P.real {ω | Z 0 ω ≤ 2} := by
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
        (Filter.Eventually.of_forall (hZ_nonneg 0)) hZ_int 2
      rw [hZ_mean] at hmarkov
      have h1 := (measureReal_mono (μ := P) (s₁ := univ)
        (s₂ := {ω | Z 0 ω ≤ 2} ∪ {ω | 2 ≤ Z 0 ω})
        (fun ω _ ↦ le_total (Z 0 ω) 2) (measure_ne_top P _)).trans (measureReal_union_le _ _)
      rw [probReal_univ] at h1; linarith
    have hb_top : Tendsto (fun n : ℕ ↦ (n : ℝ) / (d n : ℝ)) atTop atTop := by
      have hd_div : Tendsto (fun n : ℕ ↦ (d n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ by positivity) (fun n ↦ by
          rcases Nat.eq_zero_or_pos n with rfl | hn1; · simp
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
          have : (1 : ℝ) ≤ d n := Nat.one_le_cast.2 (hd_bounds n hn1).1; nlinarith) hd_sq
      refine (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.2 ⟨hd_div,
        (eventually_ge_atTop 1).mono fun n hn1 ↦
          div_pos (Nat.cast_pos.2 (hd_bounds n hn1).1) (Nat.cast_pos.2 hn1)⟩)).congr
        fun n ↦ inv_div _ _
    have hcomp_one : Tendsto (fun n : ℕ ↦
        1 - Q.real {p : Ω × Ω | ∃ k < n, (δ / 2) * ((n : ℝ) / (d n : ℝ)) < |Z k p.1 - Z k p.2|})
        atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub (hmax_symm (δ / 2) (by linarith))
    have hprod_one : Tendsto (fun n : ℕ ↦
        (1 - (1 / 2 : ℝ) * P.real {ω | δ * ((n : ℝ) / (d n : ℝ)) < Z 0 ω}) ^ n) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcomp_one tendsto_const_nhds ?_ ?_
      · filter_upwards [hb_top.eventually (eventually_ge_atTop (2 * 2 / δ)),
          eventually_ge_atTop 1] with n hbn hn1
        have hM_le : (2 : ℝ) ≤ (δ / 2) * ((n : ℝ) / (d n : ℝ)) := by
          have := (div_le_iff₀ hδ).1 hbn; linarith
        let B : ℕ → Set (Ω × Ω) := fun k ↦
          {p | (δ / 2) * ((n : ℝ) / (d n : ℝ)) < |Z k p.1 - Z k p.2|}
        have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦
          measurableSet_lt measurable_const (continuous_abs.measurable.comp
            (((hZ_meas k).comp measurable_fst).sub ((hZ_meas k).comp measurable_snd)))
        have hBc_indep : iIndepFun (fun k p ↦ Set.indicator (B k)ᶜ (1 : Ω × Ω → ℝ≥0∞) p) Q :=
          (iIndepFun_prod_pair hZ_meas hZ_indep).comp (fun _ q ↦
            Set.indicator {r : ℝ × ℝ | (δ / 2) * ((n : ℝ) / (d n : ℝ)) < |r.1 - r.2|}ᶜ 1 q)
            fun _ ↦ measurable_one.indicator (measurableSet_lt measurable_const
              (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))).compl
        have hprod_eq := lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range n)
          (fun k p ↦ Set.indicator (B k)ᶜ 1 p) hBc_indep
          (fun k ↦ measurable_one.indicator (hB_meas k).compl)
        have hlhs_eq : Q (⋂ k ∈ Finset.range n, (B k)ᶜ) =
            ∫⁻ p, ∏ k ∈ Finset.range n, Set.indicator (B k)ᶜ 1 p ∂Q := by
          have hpre : (⋂ k ∈ Finset.range n, (B k)ᶜ).indicator (1 : Ω × Ω → ℝ≥0∞) =
              fun p ↦ ∏ k ∈ Finset.range n, Set.indicator (B k)ᶜ 1 p := by
            ext p; by_cases hp : p ∈ ⋂ k ∈ Finset.range n, (B k)ᶜ
            · rw [Set.indicator_of_mem hp, Pi.one_apply, Finset.prod_eq_one]
              intro k hk
              exact Set.indicator_of_mem ((mem_iInter₂.1 hp) k hk) (1 : Ω × Ω → ℝ≥0∞)
            · rw [Set.indicator_of_notMem hp]; simp only [mem_iInter₂, not_forall] at hp
              obtain ⟨k, hk, hnk⟩ := hp
              exact (Finset.prod_eq_zero hk (Set.indicator_of_notMem hnk (1 : Ω × Ω → ℝ≥0∞))).symm
          rw [← lintegral_indicator_one
            (Finset.measurableSet_biInter _ fun k _ ↦ (hB_meas k).compl)]
          exact congrArg (∫⁻ p, · p ∂Q) hpre
        have hBk_ge : ∀ k ∈ Finset.range n,
            (1 / 2 : ℝ) * P.real {ω | δ * ((n : ℝ) / (d n : ℝ)) < Z 0 ω} ≤ Q.real (B k) := by
          intro k _
          let A1 : Set Ω := {ω | δ * ((n : ℝ) / (d n : ℝ)) < Z k ω}
          let A2 : Set Ω := {ω | Z k ω ≤ 2}
          have hsub_prod : A1 ×ˢ A2 ⊆ B k := fun p ⟨hp1, hp2⟩ ↦ by
            simp only [A1, A2, B, mem_ofPred_eq] at hp1 hp2 ⊢
            exact lt_of_lt_of_le (by linarith) (le_abs_self _)
          have hA1_eq : P.real A1 = P.real {ω | δ * ((n : ℝ) / (d n : ℝ)) < Z 0 ω} :=
            identDistrib_measureReal_preimage (hZ_ident k)
              (measurableSet_lt measurable_const measurable_id)
          have hA2_eq : P.real A2 = P.real {ω | Z 0 ω ≤ 2} :=
            identDistrib_measureReal_preimage (hZ_ident k)
              (measurableSet_le measurable_id measurable_const)
          calc (1 / 2 : ℝ) * P.real {ω | δ * ((n : ℝ) / (d n : ℝ)) < Z 0 ω}
              ≤ P.real {ω | Z 0 ω ≤ 2} * P.real {ω | δ * ((n : ℝ) / (d n : ℝ)) < Z 0 ω} :=
                mul_le_mul_of_nonneg_right hMed measureReal_nonneg
            _ = (P.prod P).real (A1 ×ˢ A2) := by
                rw [← hA1_eq, ← hA2_eq]
                simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, mul_comm]
            _ ≤ Q.real (B k) := measureReal_mono hsub_prod
        have hQ_compl : 1 - Q.real {p : Ω × Ω | ∃ k < n,
            (δ / 2) * ((n : ℝ) / (d n : ℝ)) < |Z k p.1 - Z k p.2|} =
            ∏ k ∈ Finset.range n, (1 - Q.real (B k)) := by
          have hset_u : {p : Ω × Ω | ∃ k < n,
              (δ / 2) * ((n : ℝ) / (d n : ℝ)) < |Z k p.1 - Z k p.2|} =
              ⋃ k ∈ Finset.range n, B k := by ext p; simp [B]
          have hm_u : MeasurableSet {p : Ω × Ω | ∃ k < n,
              (δ / 2) * ((n : ℝ) / (d n : ℝ)) < |Z k p.1 - Z k p.2|} := by
            rw [hset_u]; exact Finset.measurableSet_biUnion _ fun k _ ↦ hB_meas k
          have hci : {p : Ω × Ω | ∃ k < n,
              (δ / 2) * ((n : ℝ) / (d n : ℝ)) < |Z k p.1 - Z k p.2|}ᶜ =
              ⋂ k ∈ Finset.range n, (B k)ᶜ := by ext p; simp [B]
          rw [← probReal_univ (μ := Q), ← measureReal_compl hm_u, hci, measureReal_def,
            hlhs_eq, hprod_eq, ENNReal.toReal_prod]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [lintegral_indicator_one (hB_meas k).compl, ← measureReal_def,
            measureReal_compl (hB_meas k), probReal_univ]
        rw [hQ_compl, show (1 - (1 / 2 : ℝ) * P.real {ω | δ * ((n : ℝ) / (d n : ℝ)) < Z 0 ω}) ^ n =
            ∏ _k ∈ Finset.range n,
              (1 - (1 / 2 : ℝ) * P.real {ω | δ * ((n : ℝ) / (d n : ℝ)) < Z 0 ω}) by simp]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ sub_nonneg.2 measureReal_le_one)
          fun k hk ↦ by linarith [hBk_ge k hk]
      · refine Filter.Eventually.of_forall fun n ↦ pow_le_one₀ ?_ ?_
        · have : P.real {ω | δ * ((n : ℝ) / (d n : ℝ)) < Z 0 ω} ≤ 1 := measureReal_le_one
          linarith
        · linarith [measureReal_nonneg (μ := P) (s := {ω | δ * ((n : ℝ) / (d n : ℝ)) < Z 0 ω})]
    have hlog_zero := Real.log_one ▸ hprod_one.log one_ne_zero
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
      (by simpa only [neg_zero, mul_zero] using (hlog_zero.neg).const_mul 2)
    filter_upwards [hprod_one.eventually (lt_mem_nhds zero_lt_one)] with n hpos
    let p_n := P.real {ω | δ * ((n : ℝ) / (d n : ℝ)) < Z 0 ω}
    have hbase_pos : 0 < 1 - (1 / 2 : ℝ) * p_n := by
      have : p_n ≤ 1 := measureReal_le_one; linarith
    have hexp : (1 - (1 / 2 : ℝ) * p_n) ^ n ≤ Real.exp (-((n : ℝ) * ((1 / 2 : ℝ) * p_n))) := by
      have h1 : 1 - (1 / 2 : ℝ) * p_n ≤ Real.exp (-((1 / 2 : ℝ) * p_n)) := by
        linarith [Real.add_one_le_exp (-((1 / 2 : ℝ) * p_n))]
      exact (pow_le_pow_left₀ hbase_pos.le h1 n).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
    have hlog_le := (Real.log_le_log hpos hexp).trans_eq (Real.log_exp _)
    have hneg : (n : ℝ) * p_n ≤ 2 * (-Real.log ((1 - (1 / 2 : ℝ) * p_n) ^ n)) := by linarith
    exact hneg
  let Y : ℕ → ℕ → Ω → ℝ := fun n k ω ↦ truncBelow n (d n) (Z k ω)
  let T : ℕ → ℕ → Ω → ℝ := fun n k ω ↦ truncAbove n (d n) (Z k ω)
  have hY_meas : ∀ n k, Measurable (Y n k) := fun n k ↦
    (measurable_truncBelow n (d n)).comp (hZ_meas k)
  have hY_ident : ∀ n k, IdentDistrib (Y n k) (Y n 0) P P := fun n k ↦
    (hZ_ident k).comp (measurable_truncBelow n (d n))
  have hY_Lp : ∀ n, 1 ≤ n → ∀ k, MemLp (Y n k) 2 P := fun n hn1 k ↦
    memLp_truncBelow (hZ_meas k) (hZ_nonneg k) (hd_bounds n hn1).1
  let U : ℕ → ℕ → Ω × Ω → ℝ := fun n k p ↦ ((d n : ℝ) / (n : ℝ)) * (Y n k p.1 - Y n k p.2)
  have hU_abs : ∀ n, 1 ≤ n → ∀ k p, |U n k p| ≤ 1 := fun n hn1 k p ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    have hd_pos : (0 : ℝ) < d n := Nat.cast_pos.2 (hd_bounds n hn1).1
    have h01 : ∀ ω, 0 ≤ ((d n : ℝ) / (n : ℝ)) * Y n k ω ∧ ((d n : ℝ) / (n : ℝ)) * Y n k ω ≤ 1 :=
      fun ω ↦ by
        simp only [Y, truncBelow_apply]; split_ifs with h
        · exact ⟨mul_nonneg (div_nonneg hd_pos.le hn_pos.le) (hZ_nonneg k ω),
            by rw [div_mul_eq_mul_div, div_le_one hn_pos]; exact h⟩
        · simp
    dsimp only [U]; rw [mul_sub, abs_le]
    exact ⟨by linarith [(h01 p.1).1, (h01 p.2).2], by linarith [(h01 p.1).2, (h01 p.2).1]⟩
  have hsumU_prob : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n : ℕ ↦ Q.real {p | ε ≤ |∑ k ∈ Finset.range n, U n k p|}) atTop (𝓝 0) := by
    intro ε hε
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa only [mul_zero, add_zero] using
        (hsymm_sum ε hε).add ((hn_tail 1 zero_lt_one).const_mul 2))
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hd_pos : (0 : ℝ) < d n := Nat.cast_pos.2 (hd_bounds n hn1).1
    let Bad : Set (Ω × Ω) := ⋃ k ∈ Finset.range n,
      (({ω | (n : ℝ) < (d n : ℝ) * Z k ω} ×ˢ univ) ∪ (univ ×ˢ {ω | (n : ℝ) < (d n : ℝ) * Z k ω}))
    have hsub : {p | ε ≤ |∑ k ∈ Finset.range n, U n k p|} ⊆
        {p | ε ≤ |((d n : ℝ) / (n : ℝ)) * ∑ k ∈ Finset.range n, (Z k p.1 - Z k p.2)|} ∪ Bad := by
      intro p hp; by_cases hbad : p ∈ Bad
      · exact Or.inr hbad
      · left; simp only [Bad, mem_iUnion, Finset.mem_range, mem_union, mem_prod, mem_ofPred_eq,
          mem_univ, and_true, true_and, not_exists, not_or, not_lt] at hbad
        have heq : ∑ k ∈ Finset.range n, U n k p =
            ((d n : ℝ) / (n : ℝ)) * ∑ k ∈ Finset.range n, (Z k p.1 - Z k p.2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
          obtain ⟨h1, h2⟩ := hbad k (Finset.mem_range.1 hk)
          simp only [U, Y, truncBelow_apply]
          rw [ite_eq_left_iff.2 (fun h' ↦ absurd h1 h'), ite_eq_left_iff.2 (fun h' ↦ absurd h2 h')]
        change ε ≤ _ at hp ⊢; rwa [← heq]
    have hBad_le : Q.real Bad ≤ 2 * ((n : ℝ) * P.real {ω | 1 * ((n : ℝ) / (d n : ℝ)) < Z 0 ω}) := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      have hterm : ∀ k ∈ Finset.range n,
          Q.real (({ω | (n : ℝ) < (d n : ℝ) * Z k ω} ×ˢ univ) ∪
            (univ ×ˢ {ω | (n : ℝ) < (d n : ℝ) * Z k ω})) ≤
            2 * P.real {ω | 1 * ((n : ℝ) / (d n : ℝ)) < Z 0 ω} := fun k _ ↦ by
        have hm := identDistrib_measureReal_preimage (hZ_ident k)
          (measurableSet_lt measurable_const measurable_id :
            MeasurableSet {x : ℝ | 1 * ((n : ℝ) / (d n : ℝ)) < x})
        have hset : {ω | (n : ℝ) < (d n : ℝ) * Z k ω} =
            Z k ⁻¹' {x : ℝ | 1 * ((n : ℝ) / (d n : ℝ)) < x} := by
          ext ω; simp [one_mul, div_lt_iff₀' hd_pos]
        change P.real (Z k ⁻¹' _) = P.real (Z 0 ⁻¹' _) at hm
        rw [← hset] at hm
        refine (measureReal_union_le _ _).trans ?_
        have h1 : Q.real ({ω | (n : ℝ) < (d n : ℝ) * Z k ω} ×ˢ univ) =
            P.real {ω | 1 * ((n : ℝ) / (d n : ℝ)) < Z 0 ω} := by
          rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
          exact hm
        have h2 : Q.real (univ ×ˢ {ω | (n : ℝ) < (d n : ℝ) * Z k ω}) =
            P.real {ω | 1 * ((n : ℝ) / (d n : ℝ)) < Z 0 ω} := by
          rw [measureReal_def, Measure.prod_prod, measure_univ, one_mul, ← measureReal_def]
          exact hm
        linarith
      refine (Finset.sum_le_sum hterm).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl hBad_le))
  have hcos_sum_one : Tendsto
      (fun n : ℕ ↦ ∫ p, Real.cos (∑ k ∈ Finset.range n, U n k p) ∂Q) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let δ := Real.sqrt ε; have hδ : 0 < δ := Real.sqrt_pos.2 hε
    filter_upwards [(hsumU_prob δ hδ).eventually (gt_mem_nhds (by linarith : 0 < ε / 4))] with n hn
    rw [Real.dist_eq, abs_lt]
    have hU_sum_meas : Measurable (fun p ↦ ∑ k ∈ Finset.range n, U n k p) :=
      Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
        (((hY_meas n k).comp measurable_fst).sub ((hY_meas n k).comp measurable_snd))
    have hint : Integrable (fun p ↦ Real.cos (∑ k ∈ Finset.range n, U n k p)) Q :=
      Integrable.of_bound (Real.continuous_cos.measurable.comp hU_sum_meas).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hle1 : ∫ p, Real.cos (∑ k ∈ Finset.range n, U n k p) ∂Q ≤ 1 := by
      have := integral_mono hint (integrable_const (1 : ℝ)) fun p ↦ Real.cos_le_one _
      rwa [integral_const, probReal_univ, one_smul] at this
    have hdiff_le : ∫ p, (1 - Real.cos (∑ k ∈ Finset.range n, U n k p)) ∂Q < ε := by
      let A : Set (Ω × Ω) := {p | δ ≤ |∑ k ∈ Finset.range n, U n k p|}
      have hA_meas : MeasurableSet A :=
        measurableSet_le measurable_const (continuous_abs.measurable.comp hU_sum_meas)
      have hbound : ∀ p, 1 - Real.cos (∑ k ∈ Finset.range n, U n k p) ≤
          (δ ^ 2 / 2) + 2 * A.indicator 1 p := fun p ↦ by
        by_cases hp : p ∈ A
        · rw [Set.indicator_of_mem hp, Pi.one_apply, mul_one]
          linarith [Real.neg_one_le_cos (∑ k ∈ Finset.range n, U n k p), sq_nonneg δ]
        · rw [Set.indicator_of_notMem hp, mul_zero, add_zero]
          simp only [A, mem_ofPred_eq, not_le] at hp
          have hsq : (∑ k ∈ Finset.range n, U n k p) ^ 2 ≤ δ ^ 2 := by
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (∑ k ∈ Finset.range n, U n k p)]) hp.le
          linarith [Real.one_sub_sq_div_two_le_cos (x := ∑ k ∈ Finset.range n, U n k p)]
      have hint_ind : Integrable (fun p ↦ 2 * A.indicator (1 : Ω × Ω → ℝ) p) Q :=
        ((integrable_const (1 : ℝ)).indicator hA_meas).const_mul 2
      have hm := integral_mono ((integrable_const (1 : ℝ)).sub hint)
        ((integrable_const (δ ^ 2 / 2)).add hint_ind) hbound
      change ∫ p, (1 - Real.cos (∑ k ∈ Finset.range n, U n k p)) ∂Q ≤
        ∫ p, (δ ^ 2 / 2 + 2 * A.indicator (1 : Ω × Ω → ℝ) p) ∂Q at hm
      rw [integral_add (integrable_const (δ ^ 2 / 2)) hint_ind, integral_const, probReal_univ,
        one_smul, integral_const_mul, integral_indicator hA_meas] at hm
      have hset : ∫ x in A, (1 : Ω × Ω → ℝ) x ∂Q = Q.real A := by
        rw [show (fun x : Ω × Ω ↦ (1 : Ω × Ω → ℝ) x) = fun _ ↦ (1 : ℝ) from rfl,
          setIntegral_const, smul_eq_mul, mul_one]
      rw [hset] at hm; have hδ_sq : δ ^ 2 = ε := Real.sq_sqrt hε.le; linarith
    rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul] at hdiff_le
    exact ⟨by linarith, by linarith⟩
  have hn_var : Tendsto (fun n : ℕ ↦ ((d n : ℝ) ^ 2 / (n : ℝ)) * Var[Y n 0; P])
      atTop (𝓝 0) := by
    have hcf_eq : ∀ n, 1 ≤ n → ∫ p, Real.cos (∑ k ∈ Finset.range n, U n k p) ∂Q =
        (∫ p, Real.cos (U n 0 p) ∂Q) ^ n := fun n hn1 ↦ by
      let V : Fin n → Ω × Ω → ℝ := fun k p ↦ U n k.1 p
      have hU_indep : iIndepFun (U n) Q :=
        (iIndepFun_prod_pair hZ_meas hZ_indep).comp (fun _ q ↦ ((d n : ℝ) / (n : ℝ)) *
          (truncBelow n (d n) q.1 - truncBelow n (d n) q.2)) fun _ ↦ measurable_const.mul
            (((measurable_truncBelow n (d n)).comp measurable_fst).sub
              ((measurable_truncBelow n (d n)).comp measurable_snd))
      have hV_indep : iIndepFun V Q := hU_indep.precomp Fin.val_injective
      have hV_meas : ∀ k : Fin n, Measurable (V k) := fun k ↦ measurable_const.mul
        (((hY_meas n k.1).comp measurable_fst).sub ((hY_meas n k.1).comp measurable_snd))
      let φ : ℝ → ℂ := fun u ↦ Complex.exp (u * Complex.I)
      have hφ_cont : Continuous φ :=
        Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
      have hprod_int := hV_indep.integral_fun_prod_comp (f := fun _ ↦ φ)
        (fun k ↦ (hV_meas k).aemeasurable) (fun _ ↦ hφ_cont.measurable.aestronglyMeasurable)
      have hsum_exp : ∀ p, ∏ k : Fin n, φ (V k p) =
          Complex.exp ((∑ k ∈ Finset.range n, U n k p : ℝ) * Complex.I) := fun p ↦ by
        dsimp only [φ, V]
        rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum,
          Fin.sum_univ_eq_sum_range (fun k ↦ U n k p) n]
      simp_rw [hsum_exp] at hprod_int
      have hre := congrArg Complex.re hprod_int
      have hre_lhs : (∫ p, Complex.exp ((∑ k ∈ Finset.range n, U n k p : ℝ) * Complex.I) ∂Q).re =
          ∫ p, Real.cos (∑ k ∈ Finset.range n, U n k p) ∂Q := by
        have hintC : Integrable
            (fun p ↦ Complex.exp ((∑ k ∈ Finset.range n, U n k p : ℝ) * Complex.I)) Q :=
          Integrable.of_bound (hφ_cont.measurable.comp (Finset.measurable_sum _ fun k _ ↦
            measurable_const.mul (((hY_meas n k).comp measurable_fst).sub
              ((hY_meas n k).comp measurable_snd)))).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun p ↦ (Complex.norm_exp_ofReal_mul_I _).le)
        change Complex.reCLM _ = _
        rw [← Complex.reCLM.integral_comp_comm hintC]
        exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦
          Complex.exp_ofReal_mul_I_re _)
      have hterm_eq : ∀ k : Fin n, ∫ p, φ (V k p) ∂Q = ↑(∫ p, Real.cos (U n 0 p) ∂Q) := fun k ↦ by
        have hintCk : Integrable (fun p ↦ φ (V k p)) Q :=
          Integrable.of_bound (hφ_cont.measurable.comp (hV_meas k)).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun p ↦ (Complex.norm_exp_ofReal_mul_I _).le)
        have him_zero : (∫ p, φ (V k p) ∂Q).im = 0 := by
          change Complex.imCLM _ = 0
          rw [← Complex.imCLM.integral_comp_comm hintCk]
          simp_rw [show ∀ p, Complex.imCLM (φ (V k p)) = Real.sin (U n k.1 p) from
            fun p ↦ Complex.exp_ofReal_mul_I_im _]
          have hcomp := (Measure.measurePreserving_swap (μ := P) (ν := P)).integral_comp'
            (f := MeasurableEquiv.prodComm) (fun p ↦ Real.sin (U n k.1 p))
          have hneg : (fun p : Ω × Ω ↦ Real.sin (U n k.1 (Prod.swap p))) =
              fun p ↦ -Real.sin (U n k.1 p) := by
            ext p; dsimp only [U, Prod.fst_swap, Prod.snd_swap]
            rw [show ((d n : ℝ) / (n : ℝ)) * (Y n k.1 p.2 - Y n k.1 p.1) =
              -(((d n : ℝ) / (n : ℝ)) * (Y n k.1 p.1 - Y n k.1 p.2)) by ring, Real.sin_neg]
          change ∫ x : Ω × Ω, Real.sin (U n k.1 (Prod.swap x)) ∂Q = _ at hcomp
          rw [hneg, integral_neg] at hcomp; linarith
        have hre_k : (∫ p, φ (V k p) ∂Q).re = ∫ p, Real.cos (U n 0 p) ∂Q := by
          change Complex.reCLM _ = _
          rw [← Complex.reCLM.integral_comp_comm hintCk]
          simp_rw [show ∀ p, Complex.reCLM (φ (V k p)) = Real.cos (U n k.1 p) from
            fun p ↦ Complex.exp_ofReal_mul_I_re _]
          have hid_pair : IdentDistrib (fun p : Ω × Ω ↦ (Y n k.1 p.1, Y n k.1 p.2))
              (fun p : Ω × Ω ↦ (Y n 0 p.1, Y n 0 p.2)) Q Q := by
            refine ⟨((hY_meas n k.1).comp measurable_fst |>.prodMk
              ((hY_meas n k.1).comp measurable_snd)).aemeasurable,
              ((hY_meas n 0).comp measurable_fst |>.prodMk
              ((hY_meas n 0).comp measurable_snd)).aemeasurable, ?_⟩
            have hm_eq : ∀ j, Measure.map (fun p : Ω × Ω ↦ (Y n j p.1, Y n j p.2)) Q =
                (Measure.map (Y n j) P).prod (Measure.map (Y n j) P) := fun j ↦
              (Measure.map_prod_map P P (hY_meas n j) (hY_meas n j)).symm
            rw [hm_eq k.1, hm_eq 0, (hY_ident n k.1).map_eq]
          exact (hid_pair.comp (Real.continuous_cos.measurable.comp
            (measurable_const.mul (measurable_fst.sub measurable_snd)))).integral_eq
        exact Complex.ext (by rw [hre_k, Complex.ofReal_re]) (by rw [him_zero, Complex.ofReal_im])
      simp_rw [hterm_eq] at hre
      rw [hre_lhs, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.ofReal_pow,
        Complex.ofReal_re] at hre
      exact hre
    have hlog_cf : Tendsto
        (fun n : ℕ ↦ Real.log (∫ p, Real.cos (∑ k ∈ Finset.range n, U n k p) ∂Q)) atTop (𝓝 0) :=
      Real.log_one ▸ hcos_sum_one.log one_ne_zero
    refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦
      mul_nonneg (by positivity) (variance_nonneg _ _)) ?_
      (by simpa only [neg_zero, mul_zero] using (hlog_cf.neg).const_mul (π ^ 2 / 4))
    filter_upwards [hcos_sum_one.eventually (lt_mem_nhds zero_lt_one),
      eventually_ge_atTop 1] with n hcos_pos hn1
    have hcos0_nn : 0 ≤ ∫ p, Real.cos (U n 0 p) ∂Q :=
      integral_nonneg fun p ↦ cos_nonneg_of_abs_le_one (hU_abs n hn1 0 p)
    have hU2_int : Integrable (fun p ↦ U n 0 p ^ 2) Q :=
      Integrable.of_bound
        ((measurable_const.mul (((hY_meas n 0).comp measurable_fst).sub
          ((hY_meas n 0).comp measurable_snd))).pow_const 2).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact (sq_le_one_iff_abs_le_one (U n 0 p)).2 (hU_abs n hn1 0 p))
    have hcos_ub : ∫ p, Real.cos (U n 0 p) ∂Q ≤ 1 - (2 / π ^ 2) * ∫ p, U n 0 p ^ 2 ∂Q := by
      have hint_c : Integrable (fun p ↦ Real.cos (U n 0 p)) Q :=
        Integrable.of_bound (Real.continuous_cos.measurable.comp (measurable_const.mul
          (((hY_meas n 0).comp measurable_fst).sub
            ((hY_meas n 0).comp measurable_snd)))).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun p ↦ by
            rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      have hm := integral_mono hint_c
        ((integrable_const (1 : ℝ)).sub (hU2_int.const_mul (2 / π ^ 2)))
        fun p ↦ Real.cos_le_one_sub_mul_cos_sq
          ((hU_abs n hn1 0 p).trans (by linarith [Real.two_le_pi]))
      change ∫ p, Real.cos (U n 0 p) ∂Q ≤ ∫ p, (1 - (2 / π ^ 2) * U n 0 p ^ 2) ∂Q at hm
      refine hm.trans_eq ?_
      rw [integral_sub (integrable_const 1) (hU2_int.const_mul _), integral_const,
        probReal_univ, one_smul, integral_const_mul]
    have hexp_ub : ∫ p, Real.cos (∑ k ∈ Finset.range n, U n k p) ∂Q ≤
        Real.exp (-(n : ℝ) * ((2 / π ^ 2) * ∫ p, U n 0 p ^ 2 ∂Q)) := by
      rw [hcf_eq n hn1]
      have hle_e : ∫ p, Real.cos (U n 0 p) ∂Q ≤
          Real.exp (-((2 / π ^ 2) * ∫ p, U n 0 p ^ 2 ∂Q)) :=
        hcos_ub.trans (by linarith [Real.add_one_le_exp (-((2 / π ^ 2) * ∫ p, U n 0 p ^ 2 ∂Q))])
      exact (pow_le_pow_left₀ hcos0_nn hle_e n).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
    have hlog_le := (Real.log_le_log hcos_pos hexp_ub).trans_eq (Real.log_exp _)
    have hU2_eq : ∫ p, U n 0 p ^ 2 ∂Q = 2 * ((d n : ℝ) / (n : ℝ)) ^ 2 * Var[Y n 0; P] := by
      have hLp := hY_Lp n hn1 0
      have hintY := hLp.integrable one_le_two
      have hmean0 : ∫ p : Ω × Ω, (Y n 0 p.1 - Y n 0 p.2) ∂Q = 0 := by
        have h1 := hintY.comp_fst P; have h2 := hintY.comp_snd P
        rw [integral_sub h1 h2, integral_prod _ h1, integral_prod _ h2]
        simp [integral_const, probReal_univ]
      have hvar_diff : Var[fun p : Ω × Ω ↦ Y n 0 p.1 - Y n 0 p.2; Q] = 2 * Var[Y n 0; P] := by
        simpa [sub_eq_add_neg, variance_neg, two_mul] using
          variance_add_prod (μ := P) (ν := P) hLp hLp.neg
      have hvar_int : Var[fun p : Ω × Ω ↦ Y n 0 p.1 - Y n 0 p.2; Q] =
          ∫ p : Ω × Ω, (Y n 0 p.1 - Y n 0 p.2) ^ 2 ∂Q :=
        variance_of_integral_eq_zero (((hY_meas n 0).comp measurable_fst).sub
          ((hY_meas n 0).comp measurable_snd)).aemeasurable hmean0
      have hfactor : (fun p : Ω × Ω ↦ U n 0 p ^ 2) =
          fun p ↦ ((d n : ℝ) / (n : ℝ)) ^ 2 * (Y n 0 p.1 - Y n 0 p.2) ^ 2 := by
        ext p; dsimp only [U]; ring
      rw [hfactor, integral_const_mul, ← hvar_int, hvar_diff]; ring
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    have hpi_pos : (0 : ℝ) < π ^ 2 := sq_pos_of_pos Real.pi_pos
    rw [hU2_eq, show -(n : ℝ) * (2 / π ^ 2 * (2 * ((d n : ℝ) / (n : ℝ)) ^ 2 * Var[Y n 0; P])) =
      -(4 / π ^ 2) * (((d n : ℝ) ^ 2 / (n : ℝ)) * Var[Y n 0; P]) by
        field_simp [hn_pos.ne', hpi_pos.ne']; ring] at hlog_le
    have hdiv := (le_div_iff₀ (show (0 : ℝ) < 4 / π ^ 2 by positivity)).2
      (show ((d n : ℝ) ^ 2 / (n : ℝ)) * Var[Y n 0; P] * (4 / π ^ 2) ≤
        -Real.log (∫ p, Real.cos (∑ k ∈ Finset.range n, U n k p) ∂Q) by linarith)
    refine hdiv.trans_eq ?_; field_simp [hpi_pos.ne']
  have hY_mean : ∀ n k, ∫ ω, Y n k ω ∂P =
      1 - ∫ ω in {ω | (n : ℝ) < (d n : ℝ) * Z 0 ω}, Z 0 ω ∂P := fun n k ↦ by
    rw [(hY_ident n k).integral_eq]
    exact integral_truncBelow_eq_one_sub (hZ_meas 0) (hZ_nonneg 0) hZ_int hZ_mean n (d n)
  have hA_prob := tendstoInMeasure_truncBelow_centered_of_var hZ_meas hZ_indep hZ_ident hZ_nonneg
    hd_bounds hn_var (Filter.Eventually.of_forall fun _ ↦ le_rfl)
  have hiii1 : Tendsto (fun n : ℕ ↦
      (d n : ℝ) * ∫ ω in {ω | (n : ℝ) < (d n : ℝ) * Z 0 ω}, Z 0 ω ∂P) atTop (𝓝 0) := by
    let Tsum : ℕ → Ω → ℝ := fun n ω ↦ ((d n : ℝ) / (n : ℝ)) * ∑ k ∈ Finset.range n, T n k ω
    have hTsum_zero : TendstoInMeasure P Tsum atTop 0 := by
      refine tendstoInMeasure_truncAbove_sum_of_tail hZ_ident (squeeze_zero'
        (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_ (hn_tail 1 zero_lt_one))
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hd_pos : (0 : ℝ) < d n := Nat.cast_pos.2 (hd_bounds n hn1).1
      rw [show {ω | (n : ℝ) < (d n : ℝ) * Z 0 ω} =
        {ω | 1 * ((n : ℝ) / (d n : ℝ)) < Z 0 ω} by ext ω; simp [one_mul, div_lt_iff₀' hd_pos]]
    have hconst_prob : TendstoInMeasure P
        (fun n (_ : Ω) ↦ (d n : ℝ) * ∫ ω in {ω | (n : ℝ) < (d n : ℝ) * Z 0 ω}, Z 0 ω ∂P)
        atTop 0 := by
      refine tendstoInMeasure_zero_of_abs_le
        (tendstoInMeasure_zero_sub (tendstoInMeasure_zero_add hA_prob hTsum_zero) hii) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1 ω
      have hn_pos : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn1).ne'
      have hYm : ∀ k, ∫ ω', truncBelow n (d n) (Z k ω') ∂P =
          1 - ∫ ω' in {ω' | (n : ℝ) < (d n : ℝ) * Z 0 ω'}, Z 0 ω' ∂P := hY_mean n
      simp_rw [hYm]
      have hsum_eq : ∑ k ∈ Finset.range n, Y n k ω + ∑ k ∈ Finset.range n, T n k ω =
          ∑ k ∈ Finset.range n, Z k ω := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ (add_truncBelow_truncAbove n (d n) (Z k ω)).symm
      have heq : (d n : ℝ) * ∫ ω' in {ω' | (n : ℝ) < (d n : ℝ) * Z 0 ω'}, Z 0 ω' ∂P =
          ((d n : ℝ) / (n : ℝ)) * ∑ k ∈ Finset.range n,
            (truncBelow n (d n) (Z k ω) -
              (1 - ∫ ω' in {ω' | (n : ℝ) < (d n : ℝ) * Z 0 ω'}, Z 0 ω' ∂P)) +
            Tsum n ω - ξ n ω := by
        dsimp only [Tsum, ξ]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hn_pos]; linear_combination -((d n : ℝ) * hsum_eq)
      change |(d n : ℝ) * ∫ ω' in {ω' | (n : ℝ) < (d n : ℝ) * Z 0 ω'}, Z 0 ω' ∂P| ≤ _
      rw [heq]
    rw [Metric.tendsto_nhds]; intro ε hε
    have hp := (tendstoInMeasure_zero_iff_measureReal.1 hconst_prob (ε / 2)
      (by linarith)).eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hp] with n hn
    rw [Real.dist_eq, sub_zero]; by_contra hge; rw [not_lt] at hge
    have huniv : {ω : Ω | ε / 2 ≤
        |(d n : ℝ) * ∫ ω' in {ω' | (n : ℝ) < (d n : ℝ) * Z 0 ω'}, Z 0 ω' ∂P|} = univ := by
      ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]; linarith
    rw [huniv, probReal_univ] at hn; exact lt_irrefl _ hn
  have hiii2 : Tendsto (fun n : ℕ ↦
      ((d n : ℝ) ^ 2 / (n : ℝ)) * ∫ ω in {ω | (d n : ℝ) * Z 0 ω ≤ (n : ℝ)}, Z 0 ω ^ 2 ∂P)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ mul_nonneg (by positivity)
      (setIntegral_nonneg (measurableSet_le (measurable_const.mul (hZ_meas 0)) measurable_const)
        fun _ _ ↦ sq_nonneg _)) ?_ (by simpa only [add_zero] using hn_var.add hd_sq)
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hY_sq : ∫ ω in {ω | (d n : ℝ) * Z 0 ω ≤ (n : ℝ)}, Z 0 ω ^ 2 ∂P =
        Var[Y n 0; P] + (∫ ω, Y n 0 ω ∂P) ^ 2 := by
      rw [← integral_truncBelow_sq_eq (hZ_meas 0) n (d n)]
      change ∫ ω, Y n 0 ω ^ 2 ∂P = _
      rw [variance_eq_sub (hY_Lp n hn1 0)]; simp [Pi.pow_apply]
    have hmean_le : (∫ ω, Y n 0 ω ∂P) ^ 2 ≤ 1 := by
      have hnn : 0 ≤ ∫ ω, Y n 0 ω ∂P := integral_nonneg fun ω ↦ by
        simp only [Y, truncBelow_apply]; split_ifs <;> simp [hZ_nonneg 0 ω]
      have hle1 : ∫ ω, Y n 0 ω ∂P ≤ 1 := by
        rw [hY_mean n 0]
        linarith [setIntegral_nonneg (μ := P) (s := {ω | (n : ℝ) < (d n : ℝ) * Z 0 ω})
          (measurableSet_lt measurable_const (measurable_const.mul (hZ_meas 0)))
          fun ω _ ↦ hZ_nonneg 0 ω]
      nlinarith
    rw [hY_sq, mul_add]
    nlinarith [show (0 : ℝ) ≤ (d n : ℝ) ^ 2 / (n : ℝ) by positivity]
  exact ⟨hiii1, hiii2⟩

/-- Equivalence between `(ii)` and `(iii)` of Theorem 2.4: for i.i.d. nonnegative
nondegenerate unit-mean random variables `Z_k`, `d(n) (S_n / n - 1) → 0` in probability if and
only if `d(n) 𝔼[Z 1_{d Z > n}] → 0` and `(d(n)^2 / n) 𝔼[Z^2 1_{d Z ≤ n}] → 0`. -/
theorem theorem_2_4_ii_iff_iii
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hZ_nonneg : ∀ k ω, 0 ≤ Z k ω)
    (hZ_nondeg : ∀ c : ℝ, 0 < P {ω | Z 0 ω ≠ c})
    (hZ_int : Integrable (Z 0) P) (hZ_mean : ∫ ω, Z 0 ω ∂P = 1)
    {d : ℕ → ℕ} (hd_bounds : ∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ≤ n) :
    TendstoInMeasure P
      (fun n ω ↦ (d n : ℝ) * ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) - 1)) atTop 0 ↔
    (Tendsto (fun n ↦ (d n : ℝ) * ∫ ω in {ω | (n : ℝ) < (d n : ℝ) * Z 0 ω}, Z 0 ω ∂P)
      atTop (𝓝 0) ∧
    Tendsto (fun n ↦
        ((d n : ℝ) ^ 2 / (n : ℝ)) * ∫ ω in {ω | (d n : ℝ) * Z 0 ω ≤ (n : ℝ)}, Z 0 ω ^ 2 ∂P)
      atTop (𝓝 0)) := by
  constructor
  · intro hii
    have hii_shift : TendstoInMeasure P
        (fun l ω ↦ (d (l + 1) : ℝ) * ((∑ k ∈ Finset.range (l + 1), Z k ω) /
          ((l + 1 : ℕ) : ℝ) - 1)) atTop 0 :=
      tendstoInMeasure_comp_tendsto
        (f := fun n ω ↦ (d n : ℝ) * ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) - 1))
        hii (tendsto_add_atTop_nat 1)
    have hshift : Tendsto (fun l ↦ (d (l + 1) : ℝ) ^ 2 / ((l + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      subseq_d_sq_div_tendsto_zero_of_iv hZ_meas hZ_indep hZ_ident hZ_nonneg hZ_int hZ_mean
        hZ_nondeg (tendsto_add_atTop_nat 1) (fun l ↦ by omega)
        (iv_of_ii (d := d) (m := fun l ↦ l + 1) hii_shift)
    have hd_sq : Tendsto (fun n ↦ (d n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).1 hshift
    exact iii_of_ii_and_d_sq_div_tendsto_zero hZ_meas hZ_indep hZ_ident hZ_nonneg hZ_int hZ_mean
      hd_bounds hd_sq hii
  · rintro ⟨hiii1, hiii2⟩
    exact ii_of_iii hZ_meas hZ_indep hZ_ident hZ_nonneg hZ_int hZ_mean hd_bounds hiii1 hiii2

end Papers.arxiv_2111_04296
