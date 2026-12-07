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

public import Papers.arxiv_2111_04296.ElemSymmMeanEquiv
public import Papers.arxiv_2111_04296.SaddlePointAsymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw

/-!
# Saddle-Point Bounds and Sufficiency `(ii) → (i)` for Elementary Symmetric Polynomials

This module establishes the deterministic logarithmic bounds on the saddle-point main term
(equations (9)–(10)), the probability vanishings of the degenerate saddle-point complement event,
the slow-multiplier sequence lemma, and the sufficiency direction `(ii) → (i)` of Theorem 2.4 of
Yaskov (*Electron. Commun. Probab.* **28**, 2023, `arXiv:2111.04296`).

## Main declarations

* `Papers.arxiv_2111_04296.saddleMainTerm`, `Papers.arxiv_2111_04296.saddleQuadSum`,
  `Papers.arxiv_2111_04296.saddleMainTerm_bounds`: deterministic saddle-point inequalities
  (equations (9) and (10)).
* `Papers.arxiv_2111_04296.tendsto_prob_bad_saddle`: asymptotic vanishing of the event where the
  saddle-point equation fails.
* `Papers.arxiv_2111_04296.i_of_ii`: sufficiency direction `(ii) → (i)` of Theorem 2.4.

## Source correspondence

* `main.tex`:
  * Proof of Theorem 2.4 (equations (9)–(10), lines 309–331).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2111_04296

/-! ### Elementary logarithmic, saddle-point, and positivity helpers -/

lemma abs_min_zero_le (x : ℝ) : |min 0 x| ≤ |x| := by
  rcases le_total 0 x with h | h
  · rw [min_eq_left h, abs_zero]; exact abs_nonneg x
  · rw [min_eq_right h]

lemma abs_max_zero_le (x : ℝ) : |max 0 x| ≤ |x| := by
  rcases le_total 0 x with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, abs_zero]; exact abs_nonneg x

lemma integrable_finsetSum' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by ext ω; simp [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma div_le_log_add_one {x : ℝ} (hx : 0 ≤ x) :
    x / (x + 1) ≤ Real.log (x + 1) := by
  have hx1 : 0 < x + 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.2 hx1)
  rw [Real.log_inv] at h
  have hid : (x + 1)⁻¹ - 1 = -(x / (x + 1)) := by field_simp [hx1.ne']; ring
  linarith

private lemma log_add_one_le_quad {x : ℝ} (hx : 0 ≤ x) :
    Real.log (x + 1) ≤ x / (x + 1) + x ^ 2 / (2 * (x + 1)) := by
  let g : ℝ → ℝ := fun u ↦ (u - u⁻¹) / 2 - Real.log u
  have hg_cont : ContinuousOn g (Ici 1) :=
    (((continuousOn_id.sub (continuousOn_id.inv₀ fun u hu ↦ by
        change u ≠ 0; linarith [show (1 : ℝ) ≤ u from hu])).div_const 2).sub
      (ContinuousOn.log continuousOn_id fun u hu ↦ by
        linarith [show (1 : ℝ) ≤ u from hu]))
  have hderiv : ∀ u ∈ interior (Ici (1 : ℝ)),
      HasDerivAt g ((1 + (u ^ 2)⁻¹) / 2 - u⁻¹) u := by
    rw [interior_Ici]; intro u (hu : 1 < u)
    have hu0 : u ≠ 0 := by linarith
    convert (((hasDerivAt_id' u).fun_sub (hasDerivAt_inv hu0)).div_const 2).fun_sub
      (Real.hasDerivAt_log hu0) using 1
    ring
  have hmono : MonotoneOn g (Ici 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1) hg_cont
      (fun u hu ↦ (hderiv u hu).differentiableAt.differentiableWithinAt) fun u hu ↦ by
      rw [(hderiv u hu).deriv]; rw [interior_Ici] at hu
      have hu1 : (1 : ℝ) < u := hu
      have hu0 : (0 : ℝ) < u := by linarith
      have hid : (1 + (u ^ 2)⁻¹) / 2 - u⁻¹ = (u - 1) ^ 2 / (2 * u ^ 2) := by
        field_simp [hu0.ne']; ring
      rw [hid]; positivity
  have hle := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 (by linarith : (1 : ℝ) ≤ x + 1)) (by linarith)
  have hg1 : g 1 = 0 := by simp [g]
  rw [hg1] at hle
  have hx1 : x + 1 ≠ 0 := by linarith
  have hid : ((x + 1) - (x + 1)⁻¹) / 2 = x / (x + 1) + x ^ 2 / (2 * (x + 1)) := by
    field_simp [hx1]; ring
  dsimp only [g] at hle; linarith

/-- Saddle-point logarithmic main term `(∑_{k < n} log(z_k / ρ + 1)) - d + d log(ρ d / n)`. -/
def saddleMainTerm (n d : ℕ) (z : ℕ → ℝ) : ℝ :=
  let ρ := saddlePointRadius n d z
  (∑ k ∈ Finset.range n, Real.log (z k / ρ + 1)) - (d : ℝ) +
    (d : ℝ) * Real.log (ρ * (d : ℝ) / (n : ℝ))

lemma saddleMainTerm_apply (n d : ℕ) (z : ℕ → ℝ) :
    saddleMainTerm n d z =
      (∑ k ∈ Finset.range n, Real.log (z k / saddlePointRadius n d z + 1)) - (d : ℝ) +
        (d : ℝ) * Real.log (saddlePointRadius n d z * (d : ℝ) / (n : ℝ)) := by rfl

/-- Empirical quadratic saddle-point sum `(d / n) ∑_{k < n} z_k^2 / (z_k + ρ)`. -/
def saddleQuadSum (n d : ℕ) (z : ℕ → ℝ) : ℝ :=
  let ρ := saddlePointRadius n d z
  ((d : ℝ) / (n : ℝ)) * ∑ k ∈ Finset.range n, z k ^ 2 / (z k + ρ)

lemma saddleQuadSum_apply (n d : ℕ) (z : ℕ → ℝ) :
    saddleQuadSum n d z =
      ((d : ℝ) / (n : ℝ)) * ∑ k ∈ Finset.range n, z k ^ 2 / (z k + saddlePointRadius n d z) := by
  rfl

/-- Deterministic saddle-point inequalities bounding `saddleMainTerm n d z` from below and above in
terms of `(d / n) ∑ z_k - d` and `saddleQuadSum n d z` when `saddlePointRadius n d z` solves the
saddle-point equation. -/
lemma saddleMainTerm_bounds {n d : ℕ} (hn1 : 1 ≤ n) (hd1 : 1 ≤ d) {z : ℕ → ℝ}
    (hz : ∀ k < n, 0 ≤ z k)
    (hspec : ∑ k ∈ Finset.range n,
      saddlePointRadius n d z / (z k + saddlePointRadius n d z) = (n : ℝ) - (d : ℝ)) :
    let r := saddlePointRadius n d z * (d : ℝ) / (n : ℝ)
    let ξ := (d : ℝ) * ((∑ k ∈ Finset.range n, z k) / (n : ℝ) - 1)
    let Q := saddleQuadSum n d z
    (1 / r) * (ξ - Q) ≤ saddleMainTerm n d z ∧
      saddleMainTerm n d z ≤ ξ - (1 - 1 / (2 * r)) * Q := by
  intro r ξ Q
  set ρ := saddlePointRadius n d z
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd1
  have hρ_pos : 0 < ρ := saddlePointRadius_pos n d z
  have hr_eq : r = ρ * (d : ℝ) / (n : ℝ) := rfl
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hsum_z : ∑ k ∈ Finset.range n, z k / (z k + ρ) = (d : ℝ) := by
    have hadd : (∑ k ∈ Finset.range n, z k / (z k + ρ)) +
        ∑ k ∈ Finset.range n, ρ / (z k + ρ) = (n : ℝ) := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k hk ↦
        show z k / (z k + ρ) + ρ / (z k + ρ) = 1 by
          have := hz k (Finset.mem_range.1 hk); field_simp [show z k + ρ ≠ 0 by linarith],
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    linarith
  have hsum_x : ∑ k ∈ Finset.range n, (z k / ρ) / (z k / ρ + 1) = (d : ℝ) := by
    rw [← hsum_z]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := hz k (Finset.mem_range.1 hk)
    field_simp [hρ_pos.ne', show z k + ρ ≠ 0 by linarith]
  have hQ_eq : Q = ((d : ℝ) / (n : ℝ)) * ∑ k ∈ Finset.range n, z k ^ 2 / (z k + ρ) := rfl
  have hdr_eq : (d : ℝ) * (r - 1) = ξ - Q := by
    have h1 : ∑ k ∈ Finset.range n, (z k - z k ^ 2 / (z k + ρ)) = ρ * (d : ℝ) := by
      rw [← hsum_z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have := hz k (Finset.mem_range.1 hk)
      field_simp [show z k + ρ ≠ 0 by linarith]; ring
    rw [Finset.sum_sub_distrib] at h1
    rw [hr_eq, hQ_eq]; dsimp only [ξ]
    field_simp [hn_pos.ne']
    nlinarith
  have hlog_low : 0 ≤ (∑ k ∈ Finset.range n, Real.log (z k / ρ + 1)) - (d : ℝ) := by
    have hle : (d : ℝ) ≤ ∑ k ∈ Finset.range n, Real.log (z k / ρ + 1) := by
      rw [← hsum_x]
      exact Finset.sum_le_sum fun k hk ↦
        div_le_log_add_one (div_nonneg (hz k (Finset.mem_range.1 hk)) hρ_pos.le)
    linarith
  have hlog_high : (∑ k ∈ Finset.range n, Real.log (z k / ρ + 1)) - (d : ℝ) ≤
      (1 / (2 * r)) * Q := by
    have hle : ∑ k ∈ Finset.range n, Real.log (z k / ρ + 1) ≤
        (∑ k ∈ Finset.range n, (z k / ρ) / (z k / ρ + 1)) +
          ∑ k ∈ Finset.range n, (z k / ρ) ^ 2 / (2 * (z k / ρ + 1)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k hk ↦
        log_add_one_le_quad (div_nonneg (hz k (Finset.mem_range.1 hk)) hρ_pos.le)
    rw [hsum_x] at hle
    have hq_eq : ∑ k ∈ Finset.range n, (z k / ρ) ^ 2 / (2 * (z k / ρ + 1)) =
        (1 / (2 * r)) * Q := by
      rw [hr_eq, hQ_eq, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have := hz k (Finset.mem_range.1 hk)
      field_simp [hρ_pos.ne', hn_pos.ne', hd_pos.ne', show z k + ρ ≠ 0 by linarith]
    linarith
  have hr_low : (1 / r) * ((d : ℝ) * (r - 1)) ≤ (d : ℝ) * Real.log r := by
    have h0 := zero_le_inv_sub_one_add_log hr_pos
    have hid : 1 - 1 / r = (1 / r) * (r - 1) := by field_simp [hr_pos.ne']
    have h1 : (1 / r) * (r - 1) ≤ Real.log r := by linarith
    have hm := mul_le_mul_of_nonneg_left h1 hd_pos.le
    rwa [← mul_assoc, mul_comm (d : ℝ) (1 / r), mul_assoc] at hm
  have hr_high : (d : ℝ) * Real.log r ≤ (d : ℝ) * (r - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr_pos) hd_pos.le
  have hmain_eq : saddleMainTerm n d z =
      (∑ k ∈ Finset.range n, Real.log (z k / ρ + 1)) - (d : ℝ) + (d : ℝ) * Real.log r := rfl
  rw [hmain_eq]
  rw [hdr_eq] at hr_low hr_high
  have hprod_eq : (1 - 1 / (2 * r)) * Q = Q - (1 / (2 * r)) * Q := by ring
  exact ⟨by linarith, by linarith⟩

lemma elemSymmRV_pos_of_card_zero_lt {Ω : Type*} {n d : ℕ} (hdn : d ≤ n)
    {Z : ℕ → Ω → ℝ} {ω : Ω} (hz : ∀ k < n, 0 ≤ Z k ω)
    (hcard : (Finset.filter (fun k ↦ Z k ω = 0) (Finset.range n)).card < n - d) :
    0 < elemSymmRV n d Z ω := by
  let P0 := Finset.filter (fun k : Fin n ↦ Z k.1 ω = 0) Finset.univ
  let P1 := Finset.filter (fun k : Fin n ↦ Z k.1 ω ≠ 0) Finset.univ
  have hP0_card : P0.card = (Finset.filter (fun k ↦ Z k ω = 0) (Finset.range n)).card := by
    refine Finset.card_bij (fun k _ ↦ k.1)
      (fun k hk ↦ Finset.mem_filter.2 ⟨Finset.mem_range.2 k.isLt, (Finset.mem_filter.1 hk).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, Finset.mem_range.1 (Finset.mem_filter.1 hm).1⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hm).2⟩, rfl⟩)
  have hsum_card : P0.card + P1.card = n := by
    have hdisj : Disjoint P0 P1 := Finset.disjoint_left.2 fun k hk0 hk1 ↦
      (Finset.mem_filter.1 hk1).2 (Finset.mem_filter.1 hk0).2
    have hunion : P0 ∪ P1 = Finset.univ := by
      ext k; simp only [P0, P1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (em _)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hd_le_P1 : d ≤ P1.card := by omega
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hd_le_P1
  rw [elemSymmRV_eq_sum_tensorProductIndex]
  have hs_pos : 0 < ∏ α ∈ s, Z α.1 ω := Finset.prod_pos fun α hα ↦
    lt_of_le_of_ne (hz α.1 α.isLt) (Ne.symm (Finset.mem_filter.1 (hs_sub hα)).2)
  exact lt_of_lt_of_le hs_pos (Finset.single_le_sum
    (f := fun i : tensorProductIndex n d ↦ ∏ α ∈ i.1, Z α.1 ω)
    (fun i _ ↦ Finset.prod_nonneg fun α _ ↦ hz α.1 α.isLt)
    (Finset.mem_univ (⟨s, hs_card⟩ : tensorProductIndex n d)))

/-- Asymptotic vanishing of the event where the saddle-point root equation fails when `d / n → 0`.
-/
lemma tendsto_prob_bad_saddle
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hZ_mean : ∫ ω, Z 0 ω ∂P = 1)
    {d : ℕ → ℕ} (hd_bounds : ∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ≤ n)
    (hd_div : Tendsto (fun n ↦ (d n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P.real {ω | ¬ (0 < d n ∧ d n < n ∧
      (Finset.filter (fun k ↦ Z k ω = 0) (Finset.range n)).card < n - d n)}) atTop (𝓝 0) := by
  let φ : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0
  have hφ_meas : Measurable φ :=
    Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const measurable_const
  have hφ_int : Integrable (fun ω ↦ φ (Z 0 ω)) P :=
    (integrable_const (1 : ℝ)).mono' (hφ_meas.comp (hZ_meas 0)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only [φ]; split_ifs <;> norm_num)
  let p₀ : ℝ := ∫ ω, φ (Z 0 ω) ∂P
  have hp₀_lt : p₀ < 1 := by
    have hp₀_le : p₀ ≤ 1 := by
      simpa [probReal_univ] using integral_mono hφ_int (integrable_const (1 : ℝ))
        (fun ω ↦ by dsimp only [φ]; split_ifs <;> norm_num)
    refine lt_of_le_of_ne hp₀_le fun hEq ↦ ?_
    have hdiff_nn : ∀ ω, 0 ≤ 1 - φ (Z 0 ω) := fun ω ↦ by dsimp only [φ]; split_ifs <;> norm_num
    have hint0 : ∫ ω, (1 - φ (Z 0 ω)) ∂P = 0 := by
      rw [integral_sub (integrable_const 1) hφ_int, integral_const, probReal_univ, smul_eq_mul,
        mul_one]; dsimp only [p₀] at hEq; linarith
    have hae0 := (integral_eq_zero_iff_of_nonneg hdiff_nn
      ((integrable_const 1).sub hφ_int)).1 hint0
    have hZ_ae0 : Z 0 =ᵐ[P] 0 := hae0.mono fun ω hω ↦ by
      change 1 - (if Z 0 ω = 0 then (1 : ℝ) else 0) = 0 at hω
      split_ifs at hω with hz
      · exact hz
      · norm_num at hω
    have : ∫ ω, Z 0 ω ∂P = 0 := by rw [integral_congr_ae hZ_ae0]; simp
    linarith [hZ_mean]
  have hslln : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ (∑ k ∈ Finset.range n, φ (Z k ω)) / (n : ℝ)) atTop (𝓝 p₀) :=
    ProbabilityTheory.strong_law_ae_real (fun k ω ↦ φ (Z k ω)) hφ_int
      (fun _ _ hij ↦ (hZ_indep.indepFun hij).comp hφ_meas hφ_meas)
      (fun k ↦ (hZ_ident k).comp hφ_meas)
  have hprob : TendstoInMeasure P
      (fun n ω ↦ (∑ k ∈ Finset.range n, φ (Z k ω)) / (n : ℝ) - p₀) atTop 0 := by
    refine MeasureTheory.tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (((Finset.measurable_sum _ fun k _ ↦ hφ_meas.comp (hZ_meas k)).div_const _).sub
        measurable_const).aestronglyMeasurable) ?_
    filter_upwards [hslln] with ω hω
    simpa using hω.sub_const p₀
  let ε : ℝ := (1 - p₀) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendstoInMeasure_zero_iff_measureReal.1 hprob ε hε_pos)
  filter_upwards [hd_div.eventually (gt_mem_nhds hε_pos), eventually_ge_atTop 1] with n hdn_lt hn1
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [mem_ofPred_eq] at hω ⊢
  by_contra hlt; push Not at hlt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hd_pos : 0 < d n := (hd_bounds n hn1).1
  have hd_lt_n : d n < n := by
    have : (d n : ℝ) / (n : ℝ) < 1 := lt_of_lt_of_le hdn_lt (by
      have hp₀_nn : 0 ≤ p₀ := integral_nonneg fun _ ↦ by dsimp only [φ]; split_ifs <;> norm_num
      dsimp only [ε]; linarith)
    exact Nat.cast_lt.1 ((div_lt_one hn_pos).1 this)
  have hcard_eq : ((Finset.filter (fun k ↦ Z k ω = 0) (Finset.range n)).card : ℝ) =
      ∑ k ∈ Finset.range n, φ (Z k ω) := by
    rw [Finset.card_filter]; push_cast; rfl
  have hf_lt : (∑ k ∈ Finset.range n, φ (Z k ω)) / (n : ℝ) < 1 - (d n : ℝ) / (n : ℝ) := by
    have h1 := (abs_lt.1 hlt).2
    dsimp only [ε] at h1 hdn_lt; linarith
  have hcard_lt : (Finset.filter (fun k ↦ Z k ω = 0) (Finset.range n)).card < n - d n := by
    have hmul := (div_lt_iff₀ hn_pos).1 hf_lt
    rw [← hcard_eq, sub_mul, div_mul_cancel₀ _ hn_pos.ne', one_mul,
      ← Nat.cast_sub hd_lt_n.le] at hmul
    exact Nat.cast_lt.1 hmul
  exact hω ⟨hd_pos, hd_lt_n, hcard_lt⟩

/-! ### Sufficiency `(ii) → (i)` of Theorem 2.4 -/

private lemma i_of_ii_of_tendsto_atTop
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hZ_nonneg : ∀ k ω, 0 ≤ Z k ω)
    (hZ_nondeg : ∀ c : ℝ, 0 < P {ω | Z 0 ω ≠ c})
    (hZ_int : Integrable (Z 0) P) (hZ_mean : ∫ ω, Z 0 ω ∂P = 1)
    {d : ℕ → ℕ} (hd_bounds : ∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ≤ n)
    (hd_top : Tendsto d atTop atTop)
    (hii : TendstoInMeasure P
      (fun n ω ↦ (d n : ℝ) * ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) - 1)) atTop 0) :
    TendstoInMeasure P (fun n ω ↦ elemSymmRV n (d n) Z ω / (n.choose (d n) : ℝ)) atTop 1 := by
  obtain ⟨hiii1, hiii2⟩ := (theorem_2_4_ii_iff_iii hZ_meas hZ_indep hZ_ident hZ_nonneg hZ_nondeg
    hZ_int hZ_mean hd_bounds).1 hii
  have hd_sq : Tendsto (fun n ↦ (d n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
    d_sq_div_tendsto_zero_of_iii (hZ_meas 0) (hZ_nonneg 0) hZ_int hZ_mean hd_bounds hiii1 hiii2
  have hd_div : Tendsto (fun n ↦ (d n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity) (fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn1; · simp
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      have : (1 : ℝ) ≤ (d n : ℝ) := Nat.one_le_cast.2 (hd_bounds n hn1).1; nlinarith) hd_sq
  have hr_lim := saddlePointRadius_mul_div_tendstoInMeasure hZ_meas hZ_indep hZ_ident hZ_nonneg
    hZ_int hZ_mean hd_bounds hd_div
  have hsaddle := lemma_2_5 hZ_meas hZ_indep hZ_ident hZ_nonneg hZ_int hZ_mean hd_bounds hd_sq
    hd_top
  have hbad := tendsto_prob_bad_saddle hZ_meas hZ_indep hZ_ident hZ_mean hd_bounds hd_div
  have hQ_zero : TendstoInMeasure P
      (fun n ω ↦ saddleQuadSum n (d n) (fun k ↦ Z k ω)) atTop 0 := by
    let A : ℕ → Ω → ℝ := fun n ω ↦
      ((d n : ℝ) / (n : ℝ)) * ∑ k ∈ Finset.range n, truncAbove n (d n) (Z k ω)
    let B : ℕ → Ω → ℝ := fun n ω ↦
      ((d n : ℝ) ^ 2 / (n : ℝ) ^ 2) * ∑ k ∈ Finset.range n, truncBelow n (d n) (Z k ω) ^ 2
    have hA_zero : TendstoInMeasure P A atTop 0 := by
      rw [tendstoInMeasure_zero_iff_measureReal]; intro ε hε
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
        (by simpa only [zero_div] using hiii1.div_const ε)
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
      have hA_nn : ∀ ω, 0 ≤ A n ω := fun ω ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun k _ ↦ by simp only [truncAbove_apply]; split_ifs <;>
          simp [hZ_nonneg k ω])
      have hA_int : Integrable (A n) P :=
        (integrable_finsetSum' _ fun k _ ↦
          integrable_truncAbove (hZ_meas k) (hZ_nonneg k)
            ((hZ_ident k).symm.integrable_iff.1 hZ_int) n (d n)).const_mul _
      have hA_mean : ∫ ω, A n ω ∂P =
          (d n : ℝ) * ∫ ω in {ω | (n : ℝ) < (d n : ℝ) * Z 0 ω}, Z 0 ω ∂P := by
        dsimp only [A]
        rw [integral_const_mul, integral_finsetSum _ fun k _ ↦
          integrable_truncAbove (hZ_meas k) (hZ_nonneg k)
            ((hZ_ident k).symm.integrable_iff.1 hZ_int) n (d n)]
        have hc : ∀ k ∈ Finset.range n, ∫ ω, truncAbove n (d n) (Z k ω) ∂P =
            ∫ ω in {ω | (n : ℝ) < (d n : ℝ) * Z 0 ω}, Z 0 ω ∂P := fun k _ ↦ by
          have hid := (hZ_ident k).comp (measurable_truncAbove n (d n))
          change IdentDistrib (fun ω ↦ truncAbove n (d n) (Z k ω))
            (fun ω ↦ truncAbove n (d n) (Z 0 ω)) P P at hid
          rw [hid.integral_eq, integral_truncAbove_eq (hZ_meas 0)]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hn_pos.ne']
      have hm : MeasurableSet {ω | ε ≤ |A n ω|} :=
        measurableSet_le measurable_const
          (continuous_abs.measurable.comp ((Finset.measurable_sum _ fun k _ ↦
            (measurable_truncAbove n (d n)).comp (hZ_meas k)).const_mul _))
      have hmarkov := setIntegral_ge_of_const_le hm (measure_ne_top P _)
        (fun ω (hω : ε ≤ |A n ω|) ↦ by rwa [abs_of_nonneg (hA_nn ω)] at hω) hA_int.integrableOn
      rw [smul_eq_mul] at hmarkov
      have hle_full : ∫ ω in {ω | ε ≤ |A n ω|}, A n ω ∂P ≤ ∫ ω, A n ω ∂P :=
        setIntegral_le_integral hA_int (Filter.Eventually.of_forall hA_nn)
      rw [hA_mean] at hle_full
      exact (le_div_iff₀ hε).2 (hmarkov.trans hle_full)
    have hB_zero : TendstoInMeasure P B atTop 0 := by
      rw [tendstoInMeasure_zero_iff_measureReal]; intro ε hε
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
        (by simpa only [zero_div] using hiii2.div_const ε)
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
      have hd1 := (hd_bounds n hn1).1
      have hB_nn : ∀ ω, 0 ≤ B n ω := fun ω ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hB_int : Integrable (B n) P :=
        (integrable_finsetSum' _ fun k _ ↦
          (memLp_truncBelow (hZ_meas k) (hZ_nonneg k) hd1).integrable_sq).const_mul _
      have hB_mean : ∫ ω, B n ω ∂P =
          ((d n : ℝ) ^ 2 / (n : ℝ)) *
            ∫ ω in {ω | (d n : ℝ) * Z 0 ω ≤ (n : ℝ)}, Z 0 ω ^ 2 ∂P := by
        dsimp only [B]
        rw [integral_const_mul, integral_finsetSum _ fun k _ ↦
          (memLp_truncBelow (hZ_meas k) (hZ_nonneg k) hd1).integrable_sq]
        have hc : ∀ k ∈ Finset.range n, ∫ ω, truncBelow n (d n) (Z k ω) ^ 2 ∂P =
            ∫ ω in {ω | (d n : ℝ) * Z 0 ω ≤ (n : ℝ)}, Z 0 ω ^ 2 ∂P := fun k _ ↦ by
          have hid := ((hZ_ident k).comp (measurable_truncBelow n (d n))).comp
            (measurable_id.pow_const 2)
          change IdentDistrib (fun ω ↦ truncBelow n (d n) (Z k ω) ^ 2)
            (fun ω ↦ truncBelow n (d n) (Z 0 ω) ^ 2) P P at hid
          rw [hid.integral_eq, integral_truncBelow_sq_eq (hZ_meas 0)]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hn_pos.ne']
      have hm : MeasurableSet {ω | ε ≤ |B n ω|} :=
        measurableSet_le measurable_const
          (continuous_abs.measurable.comp ((Finset.measurable_sum _ fun k _ ↦
            ((measurable_truncBelow n (d n)).comp (hZ_meas k)).pow_const 2).const_mul _))
      have hmarkov := setIntegral_ge_of_const_le hm (measure_ne_top P _)
        (fun ω (hω : ε ≤ |B n ω|) ↦ by rwa [abs_of_nonneg (hB_nn ω)] at hω) hB_int.integrableOn
      rw [smul_eq_mul] at hmarkov
      have hle_full : ∫ ω in {ω | ε ≤ |B n ω|}, B n ω ∂P ≤ ∫ ω, B n ω ∂P :=
        setIntegral_le_integral hB_int (Filter.Eventually.of_forall hB_nn)
      rw [hB_mean] at hle_full
      exact (le_div_iff₀ hε).2 (hmarkov.trans hle_full)
    have hupper := tendstoInMeasure_zero_add hA_zero (tendstoInMeasure_zero_div_one hB_zero hr_lim)
    refine tendstoInMeasure_zero_of_abs_le hupper ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1 ω
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    have hd_pos : (0 : ℝ) < d n := Nat.cast_pos.2 (hd_bounds n hn1).1
    let ρ := saddlePointRadius n (d n) (fun k ↦ Z k ω)
    have hρ_pos : 0 < ρ := saddlePointRadius_pos n (d n) _
    have hr_pos : 0 < ρ * (d n : ℝ) / (n : ℝ) := by positivity
    have hQ_nn : 0 ≤ saddleQuadSum n (d n) (fun k ↦ Z k ω) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
        div_nonneg (sq_nonneg _) (by linarith [hZ_nonneg k ω]))
    have hAB_nn : 0 ≤ A n ω + B n ω / (ρ * (d n : ℝ) / (n : ℝ)) :=
      add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by
        simp only [truncAbove_apply]; split_ifs <;> simp [hZ_nonneg k ω]))
        (div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          hr_pos.le)
    rw [abs_of_nonneg hQ_nn, abs_of_nonneg hAB_nn]
    have hB_div : B n ω / (ρ * (d n : ℝ) / (n : ℝ)) =
        ((d n : ℝ) / (n : ℝ)) * ∑ k ∈ Finset.range n, truncBelow n (d n) (Z k ω) ^ 2 / ρ := by
      dsimp only [B]
      rw [← Finset.sum_div, mul_div_assoc]
      field_simp [hn_pos.ne', hd_pos.ne', hρ_pos.ne']
    rw [hB_div]; dsimp only [saddleQuadSum, A]; rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
    have hz := hZ_nonneg k ω
    by_cases hle : (d n : ℝ) * Z k ω ≤ (n : ℝ)
    · simp only [truncAbove_apply, not_lt.2 hle, ↓reduceIte, truncBelow_apply, hle, zero_add]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hρ_pos (by linarith)
    · simp only [truncAbove_apply, not_le.1 hle, ↓reduceIte, truncBelow_apply, hle, zero_pow
        (by norm_num : 2 ≠ 0), zero_div, add_zero]
      exact (div_le_iff₀ (by linarith)).2 (by nlinarith)
  let low : ℕ → Ω → ℝ := fun n ω ↦
    ((d n : ℝ) * ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) - 1) -
      saddleQuadSum n (d n) (fun k ↦ Z k ω)) /
      (saddlePointRadius n (d n) (fun k ↦ Z k ω) * (d n : ℝ) / (n : ℝ))
  let high : ℕ → Ω → ℝ := fun n ω ↦
    (d n : ℝ) * ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) - 1) -
      saddleQuadSum n (d n) (fun k ↦ Z k ω) +
      ((2 : ℝ)⁻¹ * saddleQuadSum n (d n) (fun k ↦ Z k ω)) /
        (saddlePointRadius n (d n) (fun k ↦ Z k ω) * (d n : ℝ) / (n : ℝ))
  have hlow_raw : TendstoInMeasure P low atTop 0 :=
    tendstoInMeasure_zero_div_one (tendstoInMeasure_zero_sub hii hQ_zero) hr_lim
  have hhigh_raw : TendstoInMeasure P high atTop 0 :=
    tendstoInMeasure_zero_add (tendstoInMeasure_zero_sub hii hQ_zero)
      (tendstoInMeasure_zero_div_one (tendstoInMeasure_zero_const_mul (2 : ℝ)⁻¹ hQ_zero) hr_lim)
  have hlow_zero : TendstoInMeasure P (fun n ω ↦ min 0 (low n ω)) atTop 0 :=
    tendstoInMeasure_zero_of_abs_le hlow_raw
      (Filter.Eventually.of_forall fun n ω ↦ abs_min_zero_le (low n ω))
  have hhigh_zero : TendstoInMeasure P (fun n ω ↦ max 0 (high n ω)) atTop 0 :=
    tendstoInMeasure_zero_of_abs_le hhigh_raw
      (Filter.Eventually.of_forall fun n ω ↦ abs_max_zero_le (high n ω))
  let Ψtrunc : ℕ → Ω → ℝ := fun n ω ↦
    if 0 < d n ∧ d n < n ∧
        (Finset.filter (fun k ↦ Z k ω = 0) (Finset.range n)).card < n - d n then
      saddleMainTerm n (d n) (fun k ↦ Z k ω)
    else 0
  have hΨtrunc_zero : TendstoInMeasure P Ψtrunc atTop 0 := by
    refine tendstoInMeasure_zero_of_squeeze hlow_zero hhigh_zero ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1 ω
    dsimp only [Ψtrunc]
    split_ifs with hgood
    · have hb := saddleMainTerm_bounds hn1 (hd_bounds n hn1).1 (fun k _ ↦ hZ_nonneg k ω)
        (saddlePointRadius_spec hgood.1 hgood.2.1 (fun k _ ↦ hZ_nonneg k ω) hgood.2.2)
      refine ⟨(min_le_right _ _).trans ?_, ?_⟩
      · simpa [low, div_eq_inv_mul, one_div] using hb.1
      · refine (hb.2.trans_eq ?_).trans (le_max_right _ _)
        dsimp only [high]
        have hr_ne : (saddlePointRadius n (d n) (fun k ↦ Z k ω) * (d n : ℝ) / (n : ℝ)) ≠ 0 := by
          have := saddlePointRadius_pos n (d n) (fun k ↦ Z k ω)
          have := Nat.cast_pos (α := ℝ).2 (hd_bounds n hn1).1
          have := Nat.cast_pos (α := ℝ).2 hn1
          positivity
        field_simp [hr_ne]; ring
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
  have hΨ_zero : TendstoInMeasure P
      (fun n ω ↦ saddleMainTerm n (d n) (fun k ↦ Z k ω)) atTop 0 :=
    tendstoInMeasure_zero_of_congr_prob hΨtrunc_zero <|
      squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ by
        simp only [Ψtrunc, mem_ofPred_eq] at hω ⊢
        intro hgood; simp [hgood] at hω) hbad
  have hlog_zero : TendstoInMeasure P
      (fun n ω ↦ Real.log (elemSymmRV n (d n) Z ω / (n.choose (d n) : ℝ))) atTop 0 := by
    have hadd := tendstoInMeasure_zero_add hsaddle hΨ_zero
    refine hadd.congr_left fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only [saddleMainTerm]; ring
  have hexp_zero : TendstoInMeasure P
      (fun n ω ↦ Real.exp (Real.log (elemSymmRV n (d n) Z ω / (n.choose (d n) : ℝ))) - 1)
      atTop 0 :=
    tendstoInMeasure_one_iff.1 (tendstoInMeasure_exp_of_tendstoInMeasure_zero hlog_zero)
  rw [tendstoInMeasure_one_iff]
  refine tendstoInMeasure_zero_of_congr_prob hexp_zero <|
    squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_) hbad
  simp only [mem_ofPred_eq] at hω ⊢
  intro hgood
  have hpos := div_pos (elemSymmRV_pos_of_card_zero_lt hgood.2.1.le (fun k _ ↦ hZ_nonneg k ω)
    hgood.2.2) (Nat.cast_pos.2 (Nat.choose_pos hgood.2.1.le))
  exact hω (by rw [Real.exp_log hpos])

private lemma exists_slow_multiplier {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ}
    (hf : TendstoInMeasure P f atTop 0) :
    ∃ α : ℕ → ℕ, (∀ n, 1 ≤ n → 1 ≤ α n ∧ α n ≤ n) ∧
      Tendsto α atTop atTop ∧
      TendstoInMeasure P (fun n ω ↦ (α n : ℝ) * f n ω) atTop 0 := by
  have hchoice : ∀ m : ℕ, ∃ N : ℕ, m + 1 ≤ N ∧ ∀ n ≥ N,
      P.real {ω | 1 / (m + 1 : ℝ) ^ 2 ≤ |f n ω|} ≤ 1 / (m + 1 : ℝ) := fun m ↦ by
    have hlim := tendstoInMeasure_zero_iff_measureReal.1 hf (1 / (m + 1 : ℝ) ^ 2) (by positivity)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
      (hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ))))
    exact ⟨max (m + 1) N₀, le_max_left _ _, fun n hn ↦ (hN₀ n ((le_max_right _ _).trans hn)).le⟩
  choose N hN_ge hN_prob using hchoice
  let α : ℕ → ℕ := fun n ↦
    ((Finset.filter (fun m ↦ N m ≤ n) (Finset.range n)).sup fun m ↦ m + 1) ⊔ 1
  have hα_bounds : ∀ n, 1 ≤ n → 1 ≤ α n ∧ α n ≤ n := fun n hn1 ↦ by
    refine ⟨le_sup_right, sup_le (Finset.sup_le fun m hm ↦ ?_) hn1⟩
    exact (hN_ge m).trans (Finset.mem_filter.1 hm).2
  have hα_top : Tendsto α atTop atTop := by
    rw [tendsto_atTop_atTop]; intro K
    refine ⟨N K, fun n hn ↦ ?_⟩
    have hmem : K ∈ Finset.filter (fun m ↦ N m ≤ n) (Finset.range n) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_lt_of_le (Nat.lt_succ_self K)
        ((hN_ge K).trans hn)), hn⟩
    exact (Nat.le_succ K).trans ((Finset.le_sup (f := fun m ↦ m + 1) hmem).trans le_sup_left)
  refine ⟨α, hα_bounds, hα_top, ?_⟩
  rw [tendstoInMeasure_zero_iff_measureReal]; intro ε hε
  rw [Metric.tendsto_nhds]; intro δ hδ
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (lt_min hε hδ)
  rw [eventually_atTop]
  refine ⟨max (N 1) (N K), fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hn1_N : N 1 ≤ n := (le_max_left _ _).trans hn
  have hnK_N : N K ≤ n := (le_max_right _ _).trans hn
  let S := Finset.filter (fun m ↦ N m ≤ n) (Finset.range n)
  have h1_mem : 1 ∈ S := Finset.mem_filter.2
    ⟨Finset.mem_range.2 (lt_of_lt_of_le (by omega : 1 < 2) ((hN_ge 1).trans hn1_N)), hn1_N⟩
  have hK_mem : K ∈ S := Finset.mem_filter.2
    ⟨Finset.mem_range.2 (lt_of_lt_of_le (Nat.lt_succ_self K) ((hN_ge K).trans hnK_N)), hnK_N⟩
  obtain ⟨m, hm_mem, hm_sup⟩ := Finset.exists_mem_eq_sup S ⟨1, h1_mem⟩ (fun m ↦ m + 1)
  have hsup_ge2 : 2 ≤ S.sup (fun m ↦ m + 1) := Finset.le_sup (f := fun m ↦ m + 1) h1_mem
  have hα_eq : α n = m + 1 := by
    dsimp only [α, S] at hm_sup ⊢; rw [sup_eq_left.2 (by omega), hm_sup]
  have hK_le : K + 1 ≤ m + 1 := by
    rw [← hm_sup]; exact Finset.le_sup (f := fun j ↦ j + 1) hK_mem
  have hm_lt : 1 / (m + 1 : ℝ) < min ε δ :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hK_le)) hK
  have hsub : {ω | ε ≤ |(α n : ℝ) * f n ω|} ⊆ {ω | 1 / (m + 1 : ℝ) ^ 2 ≤ |f n ω|} := by
    intro ω hω; simp only [mem_ofPred_eq] at hω ⊢
    rw [hα_eq, Nat.cast_add, Nat.cast_one, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)] at hω
    have h1 : 1 / ((m : ℝ) + 1) ≤ ((m : ℝ) + 1) * |f n ω| :=
      le_trans (lt_min_iff.1 hm_lt).1.le hω
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2 : 1 ≤ ((m : ℝ) + 1) ^ 2 * |f n ω| := by
      have hm1 := mul_le_mul_of_nonneg_left h1 hm_pos.le
      have hc := mul_div_cancel₀ (1 : ℝ) hm_pos.ne'
      nlinarith
    exact (div_le_iff₀' (sq_pos_of_pos hm_pos)).2 h2
  exact lt_of_le_of_lt ((measureReal_mono hsub).trans (hN_prob m n (Finset.mem_filter.1 hm_mem).2))
    (lt_min_iff.1 hm_lt).2

private lemma min_one_le_rpow_of_le_one {u θ : ℝ} (hu : 0 ≤ u) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    min 1 u ≤ u ^ θ := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [min_eq_right zero_le_one, Real.zero_rpow hθ0.ne']
  · rcases le_or_gt u 1 with hu1 | hu1
    · rw [min_eq_right hu1]
      simpa using Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 hθ1
    · rw [min_eq_left hu1.le]
      exact Real.one_le_rpow hu1.le hθ0.le

/-- Sufficiency of scaled empirical-mean convergence for convergence in probability of the
normalized elementary symmetric polynomial `S_n^{(d)} / n.choose d` to `1`. -/
lemma i_of_ii
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hZ_nonneg : ∀ k ω, 0 ≤ Z k ω)
    (hZ_nondeg : ∀ c : ℝ, 0 < P {ω | Z 0 ω ≠ c})
    (hZ_int : Integrable (Z 0) P) (hZ_mean : ∫ ω, Z 0 ω ∂P = 1)
    {d : ℕ → ℕ} (hd_bounds : ∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ≤ n)
    (hii : TendstoInMeasure P
      (fun n ω ↦ (d n : ℝ) * ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) - 1)) atTop 0) :
    TendstoInMeasure P (fun n ω ↦ elemSymmRV n (d n) Z ω / (n.choose (d n) : ℝ)) atTop 1 := by
  obtain ⟨α, hα_bounds, hα_top, hα_zero⟩ := exists_slow_multiplier hii
  let dStar : ℕ → ℕ := fun n ↦ if 1 ≤ n then min n (d n * α n) else 1
  have hdStar_bounds : ∀ n, 1 ≤ n → 1 ≤ dStar n ∧ dStar n ≤ n := fun n hn1 ↦ by
    simp only [dStar, hn1, ↓reduceIte]
    exact ⟨le_min hn1 (Nat.mul_pos (hd_bounds n hn1).1 (hα_bounds n hn1).1), min_le_left _ _⟩
  have hd_le_dStar : ∀ n, 1 ≤ n → d n ≤ dStar n := fun n hn1 ↦ by
    simp only [dStar, hn1, ↓reduceIte]
    exact le_min (hd_bounds n hn1).2 (Nat.le_mul_of_pos_right _ (hα_bounds n hn1).1)
  have hdStar_top : Tendsto dStar atTop atTop := by
    rw [tendsto_atTop_atTop]; intro K
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hα_top.eventually (eventually_ge_atTop K))
    refine ⟨max 1 (max K N₀), fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
    have hnK : K ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hαK : K ≤ α n := hN₀ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
    simp only [dStar, hn1, ↓reduceIte]
    exact le_min hnK (hαK.trans (Nat.le_mul_of_pos_left _ (hd_bounds n hn1).1))
  have hii_star : TendstoInMeasure P
      (fun n ω ↦ (dStar n : ℝ) * ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) - 1)) atTop 0 := by
    refine tendstoInMeasure_zero_of_abs_le hα_zero ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1 ω
    have hle : (dStar n : ℝ) ≤ (α n : ℝ) * (d n : ℝ) := by
      simp only [dStar, hn1, ↓reduceIte]; rw [mul_comm (α n : ℝ)]
      exact_mod_cast min_le_right n (d n * α n)
    simp_rw [abs_mul, Nat.abs_cast, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have hi_star := i_of_ii_of_tendsto_atTop hZ_meas hZ_indep hZ_ident hZ_nonneg hZ_nondeg hZ_int
    hZ_mean hdStar_bounds hdStar_top hii_star
  have hlow_zero : TendstoInMeasure P
      (fun n ω ↦ min 0 (elemSymmRV n (dStar n) Z ω / (n.choose (dStar n) : ℝ) - 1)) atTop 0 :=
    tendstoInMeasure_zero_of_abs_le (tendstoInMeasure_one_iff.1 hi_star)
      (Filter.Eventually.of_forall fun n ω ↦
        abs_min_zero_le (elemSymmRV n (dStar n) Z ω / (n.choose (dStar n) : ℝ) - 1))
  have hhigh_zero : TendstoInMeasure P
      (fun n ω ↦ Real.exp ((d n : ℝ) * ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) - 1)) - 1)
      atTop 0 :=
    tendstoInMeasure_one_iff.1 (tendstoInMeasure_exp_of_tendstoInMeasure_zero hii)
  rw [tendstoInMeasure_one_iff]
  refine tendstoInMeasure_zero_of_squeeze hlow_zero hhigh_zero ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1 ω
  have hd1 := (hd_bounds n hn1).1; have hdn := (hd_bounds n hn1).2
  have hdS1 := (hdStar_bounds n hn1).1; have hdSn := (hdStar_bounds n hn1).2
  have hddS := hd_le_dStar n hn1
  have hd_pos : (0 : ℝ) < d n := Nat.cast_pos.2 hd1
  have hdS_pos : (0 : ℝ) < dStar n := Nat.cast_pos.2 hdS1
  let U := elemSymmRV n (d n) Z ω / (n.choose (d n) : ℝ)
  let Ustar := elemSymmRV n (dStar n) Z ω / (n.choose (dStar n) : ℝ)
  have hU_nn : 0 ≤ U := by
    dsimp only [U]; rw [elemSymmRV_apply, Finset.esymm_map_val]
    exact div_nonneg (Finset.sum_nonneg fun s _ ↦ Finset.prod_nonneg fun k _ ↦ hZ_nonneg k.1 ω)
      (Nat.cast_nonneg _)
  have hUstar_nn : 0 ≤ Ustar := by
    dsimp only [Ustar]; rw [elemSymmRV_apply, Finset.esymm_map_val]
    exact div_nonneg (Finset.sum_nonneg fun s _ ↦ Finset.prod_nonneg fun k _ ↦ hZ_nonneg k.1 ω)
      (Nat.cast_nonneg _)
  have hmac1 : Ustar ^ (1 / (dStar n : ℝ)) ≤ U ^ (1 / (d n : ℝ)) := by
    simpa [U, Ustar, elemSymmRV_apply] using
      maclaurin_esymm_le hd1 hddS hdSn (z := fun k ↦ Z k ω) (fun k _ ↦ hZ_nonneg k ω)
  have hlow_U : min 1 Ustar ≤ U := by
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hUstar_nn _) hmac1 hd_pos.le
    rw [← Real.rpow_mul hUstar_nn, ← Real.rpow_mul hU_nn, one_div_mul_cancel hd_pos.ne',
      Real.rpow_one, one_div_mul_eq_div] at hrpow
    exact (min_one_le_rpow_of_le_one hUstar_nn (div_pos hd_pos hdS_pos)
      ((div_le_one hdS_pos).2 (Nat.cast_le.2 hddS))).trans hrpow
  have hmac2 : U ^ (1 / (d n : ℝ)) ≤ (∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) := by
    simpa [U, elemSymmRV_apply] using
      maclaurin_esymm_one_ge hd1 hdn (z := fun k ↦ Z k ω) (fun k _ ↦ hZ_nonneg k ω)
  have hhigh_U : U ≤ Real.exp ((d n : ℝ) * ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) - 1)) := by
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hU_nn _) hmac2 hd_pos.le
    rw [← Real.rpow_mul hU_nn, one_div_mul_cancel hd_pos.ne', Real.rpow_one] at hrpow
    have hmean_nn : 0 ≤ (∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun k _ ↦ hZ_nonneg k ω) (Nat.cast_nonneg _)
    have hexp_le : (∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) ≤
        Real.exp ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) - 1) := by
      linarith [Real.add_one_le_exp ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) - 1)]
    exact hrpow.trans ((Real.rpow_le_rpow hmean_nn hexp_le hd_pos.le).trans_eq
      (by rw [← Real.exp_mul, mul_comm]))
  refine ⟨?_, by dsimp only [U] at hhigh_U; linarith⟩
  have hmin_sub : min 0 (Ustar - 1) = min 1 Ustar - 1 := by
    rcases le_total 1 Ustar with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]; ring
    · rw [min_eq_right h, min_eq_right (by linarith)]
  dsimp only [U, Ustar] at hmin_sub hlow_U; linarith

end Papers.arxiv_2111_04296
