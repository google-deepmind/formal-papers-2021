module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingshang Hu, Xiaojuan Li, Xinpeng Li, "A
   note on the convergence rate of Peng's law of large numbers under sublinear expectations",
   arXiv:2107.02465, https://arxiv.org/abs/2107.02465. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02465.RademacherSpace

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Counterexample to Unrepaired Remark 3.1 Without Quadratic Uniform Integrability

This module constructs an explicit counterexample (`exists_counterexample_remark_r1`) showing that
without a quadratic uniform integrability condition, a complete sublinear expectation space
`(Ω, ℋ, 𝔼̂)` carrying an i.i.d. sequence `{X_i}` with `𝔼̂[|X_0|^2] < ∞` can violate the second
display of Remark 3.1,
`𝔼̂[d_{[μ_lo, μ_hi]}^2(S_n / n)] ≤ σ̄^2 / n`, for every `n ≥ 1`.

## Main declarations

* `Papers.«arxiv-2107.02465».exists_counterexample_remark_r1`: counterexample demonstrating that
  quadratic uniform integrability is essential in Remark 3.1.

## Source correspondence

* Remark 3.1 (second display): `exists_counterexample_remark_r1`.

## Formalization notes

* Remark 3.1 (second display): the sublinear quadratic distance inequality
  `𝔼̂[d_{[μ_lo, μ_hi]}^2(S_n / n)] ≤ σ̄^2 / n` fails without quadratic uniform integrability,
  as demonstrated by `exists_counterexample_remark_r1`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2107_02465

open scoped Papers.arxiv_2107_02465

section CounterexampleRemark31

private abbrev CounterSample : Type := (ℕ → Bool) ⊕ ℕ

private def counterRV (i : ℕ) : CounterSample → ℝ
  | Sum.inl ω => rad i ω
  | Sum.inr m => (m : ℝ) + 1

private def hasTailBound (Y : CounterSample → ℝ) : Prop :=
  ∃ C : ℝ, ∀ m : ℕ, |Y (Sum.inr m)| ≤ C * ((m : ℝ) + 1) ^ 2

private lemma hasTailBound_of_bounded (B : ℝ) {Y : CounterSample → ℝ}
    (hY : ∀ x, |Y x| ≤ B) : hasTailBound Y := by
  refine ⟨max B 0, fun m ↦ ?_⟩
  have hm1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  exact (hY (Sum.inr m)).trans ((le_max_left B 0).trans
    (le_mul_of_one_le_right (le_max_right B 0) hm1))

private lemma hasTailBound_add {Y₁ Y₂ : CounterSample → ℝ}
    (h₁ : hasTailBound Y₁) (h₂ : hasTailBound Y₂) :
    hasTailBound (fun x ↦ Y₁ x + Y₂ x) := by
  obtain ⟨C₁, hC₁⟩ := h₁
  obtain ⟨C₂, hC₂⟩ := h₂
  exact ⟨C₁ + C₂, fun m ↦ (abs_add_le _ _).trans (by
    rw [add_mul]
    exact add_le_add (hC₁ m) (hC₂ m))⟩

private lemma hasTailBound_smul (c : ℝ) {Y : CounterSample → ℝ} (hY : hasTailBound Y) :
    hasTailBound (fun x ↦ c * Y x) := by
  obtain ⟨C, hC⟩ := hY
  exact ⟨|c| * C, fun m ↦ by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC m) (abs_nonneg c)⟩

private def tailScaled (Y : CounterSample → ℝ) (m : ℕ) : ℝ :=
  max (Y (Sum.inr m)) 0 / ((m : ℝ) + 1) ^ 2

private lemma tailScaled_nonneg (Y : CounterSample → ℝ) (m : ℕ) :
    0 ≤ tailScaled Y m :=
  div_nonneg (le_max_right _ _) (sq_nonneg _)

private lemma tailScaled_le_of_bound {Y : CounterSample → ℝ} {C : ℝ}
    (hC : ∀ m : ℕ, |Y (Sum.inr m)| ≤ C * ((m : ℝ) + 1) ^ 2) (m : ℕ) :
    tailScaled Y m ≤ max C 0 := by
  have hm_pos : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
  rw [tailScaled, div_le_iff₀ hm_pos]
  exact max_le ((le_abs_self _).trans ((hC m).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 0) hm_pos.le))) (by positivity)

private lemma tailScaled_tendsto_zero_of_bounded {Y : CounterSample → ℝ} (B : ℝ)
    (hY : ∀ x, |Y x| ≤ B) :
    Tendsto (tailScaled Y) atTop (𝓝 0) := by
  have hle : ∀ m : ℕ, 0 ≤ tailScaled Y m := tailScaled_nonneg Y
  have hup : ∀ m : ℕ, tailScaled Y m ≤ max B 0 * (1 / ((m : ℝ) + 1) ^ 2) := fun m ↦ by
    have hm_pos : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
    rw [tailScaled]
    calc max (Y (Sum.inr m)) 0 / ((m : ℝ) + 1) ^ 2
        ≤ max B 0 / ((m : ℝ) + 1) ^ 2 :=
          div_le_div_of_nonneg_right (max_le ((le_abs_self _).trans
            ((hY (Sum.inr m)).trans (le_max_left B 0))) (le_max_right B 0)) hm_pos.le
      _ = max B 0 * (1 / ((m : ℝ) + 1) ^ 2) := by ring
  have htend_inv : Tendsto (fun m : ℕ ↦ max B 0 * (1 / ((m : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))))
    simpa only [mul_zero] using hpow.const_mul (max B 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_inv hle hup

private lemma limsup_tailScaled_eq_zero_of_bounded {Y : CounterSample → ℝ} (B : ℝ)
    (hY : ∀ x, |Y x| ≤ B) :
    Filter.limsup (tailScaled Y) atTop = 0 :=
  (tailScaled_tendsto_zero_of_bounded B hY).limsup_eq

private def counterCarrier : Submodule ℝ (CounterSample → ℝ) where
  carrier := {Y | Integrable (Y ∘ Sum.inl) fairProd ∧ hasTailBound Y}
  zero_mem' := ⟨integrable_zero _ _ _, hasTailBound_of_bounded 0 fun _ ↦ by simp⟩
  add_mem' h1 h2 := ⟨h1.1.add h2.1, hasTailBound_add h1.2 h2.2⟩
  smul_mem' c _ h := ⟨h.1.const_mul c, hasTailBound_smul c h.2⟩

private def counterExpect (Y : counterCarrier) : ℝ :=
  (∫ ω, Y.1 (Sum.inl ω) ∂fairProd) + Filter.limsup (tailScaled Y.1) atTop

private lemma tailScaled_isBoundedUnder {Y : CounterSample → ℝ} (hY : hasTailBound Y) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (tailScaled Y) := by
  obtain ⟨C, hC⟩ := hY
  exact ⟨max C 0, eventually_atTop.mpr ⟨0, fun m _ ↦ tailScaled_le_of_bound hC m⟩⟩

private lemma tailScaled_isCoboundedUnder (Y : CounterSample → ℝ) :
    Filter.IsCoboundedUnder (· ≤ ·) atTop (tailScaled Y) :=
  ⟨0, fun b hb ↦ by
    obtain ⟨m, hm⟩ := (eventually_map.mp hb).exists
    exact (tailScaled_nonneg Y m).trans hm⟩

private lemma limsup_tailScaled_smul_le {c : ℝ} (hc : 0 ≤ c) (X : counterCarrier) :
    Filter.limsup (tailScaled (c • X).1) atTop ≤
      c * Filter.limsup (tailScaled X.1) atTop := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hzero : tailScaled ((0 : ℝ) • X).1 = fun _ ↦ (0 : ℝ) := by
      ext m; simp [tailScaled]
    rw [hzero, limsup_const, zero_mul]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set a := Filter.limsup (tailScaled X.1) atTop
    obtain ⟨m₀, hm₀⟩ := (Filter.eventually_lt_of_limsup_lt
      (lt_add_of_pos_right a (div_pos hε hc_pos))
      (tailScaled_isBoundedUnder X.2.2)).exists_forall_of_atTop
    refine Filter.limsup_le_of_le (tailScaled_isCoboundedUnder (c • X).1) ?_
    refine eventually_atTop.mpr ⟨m₀, fun m hm ↦ ?_⟩
    have h1 : tailScaled X.1 m < a + ε / c := hm₀ m hm
    have hpt : tailScaled (c • X).1 m = c * tailScaled X.1 m := by
      simp only [tailScaled, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
      rw [← mul_zero c, ← mul_max_of_nonneg _ _ hc, mul_zero, mul_div_assoc]
    have hmul : c * tailScaled X.1 m ≤ c * (a + ε / c) :=
      mul_le_mul_of_nonneg_left h1.le hc
    rw [hpt]
    exact hmul.trans_eq (by field_simp)

private lemma limsup_tailScaled_smul {c : ℝ} (hc : 0 ≤ c) (X : counterCarrier) :
    Filter.limsup (tailScaled (c • X).1) atTop =
      c * Filter.limsup (tailScaled X.1) atTop := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hzero : tailScaled ((0 : ℝ) • X).1 = fun _ ↦ (0 : ℝ) := by
      ext m; simp [tailScaled]
    rw [hzero, limsup_const, zero_mul]
  · refine le_antisymm (limsup_tailScaled_smul_le hc X) ?_
    have hinv := limsup_tailScaled_smul_le (inv_nonneg.mpr hc) (c • X)
    have hsmul : c⁻¹ • (c • X) = X := by
      ext x
      simp [smul_smul, inv_mul_cancel₀ hc_pos.ne']
    rw [hsmul] at hinv
    calc c * Filter.limsup (tailScaled X.1) atTop
        ≤ c * (c⁻¹ * Filter.limsup (tailScaled (c • X).1) atTop) :=
          mul_le_mul_of_nonneg_left hinv hc
      _ = Filter.limsup (tailScaled (c • X).1) atTop := by
          rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]

private def counterExpectSpace : SublinearExpectationSpace CounterSample where
  carrier := counterCarrier
  expect := counterExpect

private lemma isSublinearExpectationSpace_counterExpectSpace :
    IsSublinearExpectationSpace counterExpectSpace := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    exact ⟨integrable_const c, hasTailBound_of_bounded |c| fun _ ↦ le_rfl⟩
  · intro X hX
    obtain ⟨C, hC⟩ := hX.2
    exact ⟨hX.1.abs, C, fun m ↦ by rw [abs_abs]; exact hC m⟩
  · intro n φ hφ X hX
    obtain ⟨B, hB⟩ := hφ.1
    let g : Fin n → (ℕ → Bool) → ℝ :=
      fun i ↦ (hX i).1.aestronglyMeasurable.mk (fun ω ↦ X i (Sum.inl ω))
    have hg_meas : AEStronglyMeasurable (fun ω (i : Fin n) ↦ g i ω) fairProd :=
      (measurable_pi_iff.mpr fun i ↦
        (hX i).1.aestronglyMeasurable.stronglyMeasurable_mk.measurable).aestronglyMeasurable
    have hg_ae : (fun ω (i : Fin n) ↦ g i ω) =ᵐ[fairProd]
        fun ω (i : Fin n) ↦ X i (Sum.inl ω) := by
      filter_upwards [ae_all_iff.mpr fun i ↦ (hX i).1.aestronglyMeasurable.ae_eq_mk] with ω hω
      exact funext fun i ↦ (hω i).symm
    have hint : Integrable (fun ω ↦ φ fun i : Fin n ↦ X i (Sum.inl ω)) fairProd :=
      Integrable.of_bound
        ((IsBoundedLipschitz.continuous hφ).comp_aestronglyMeasurable (hg_meas.congr hg_ae))
        B (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hB _)
    exact ⟨hint, hasTailBound_of_bounded B fun x ↦ hB _⟩
  · intro X Y hXY
    dsimp only [counterExpectSpace, counterExpect]
    have hint : ∫ ω, X.1 (Sum.inl ω) ∂fairProd ≤ ∫ ω, Y.1 (Sum.inl ω) ∂fairProd :=
      integral_mono X.2.1 Y.2.1 fun ω ↦ hXY (Sum.inl ω)
    have htail : Filter.limsup (tailScaled X.1) atTop ≤
        Filter.limsup (tailScaled Y.1) atTop := by
      refine Filter.limsup_le_limsup ?_
        (tailScaled_isCoboundedUnder X.1) (tailScaled_isBoundedUnder Y.2.2)
      refine eventually_atTop.mpr ⟨0, fun m _ ↦ ?_⟩
      exact div_le_div_of_nonneg_right (max_le_max (hXY (Sum.inr m)) le_rfl) (sq_nonneg _)
    exact add_le_add hint htail
  · intro c _
    dsimp only [counterExpectSpace, counterExpect]
    have hint : ∫ ω, (fun _ : CounterSample ↦ c) (Sum.inl ω) ∂fairProd = c := by simp
    have htail : Filter.limsup (tailScaled fun _ : CounterSample ↦ c) atTop = 0 :=
      limsup_tailScaled_eq_zero_of_bounded |c| fun _ ↦ le_rfl
    rw [hint, htail, add_zero]
  · intro X Y
    dsimp only [counterExpectSpace, counterExpect]
    have hint : ∫ ω, (X + Y).1 (Sum.inl ω) ∂fairProd =
        ∫ ω, X.1 (Sum.inl ω) ∂fairProd + ∫ ω, Y.1 (Sum.inl ω) ∂fairProd :=
      MeasureTheory.integral_add X.2.1 Y.2.1
    have htail : Filter.limsup (tailScaled (X + Y).1) atTop ≤
        Filter.limsup (tailScaled X.1) atTop + Filter.limsup (tailScaled Y.1) atTop := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set a := Filter.limsup (tailScaled X.1) atTop
      set b := Filter.limsup (tailScaled Y.1) atTop
      obtain ⟨m₁, hm₁⟩ := (Filter.eventually_lt_of_limsup_lt
        (lt_add_of_pos_right a (half_pos hε))
        (tailScaled_isBoundedUnder X.2.2)).exists_forall_of_atTop
      obtain ⟨m₂, hm₂⟩ := (Filter.eventually_lt_of_limsup_lt
        (lt_add_of_pos_right b (half_pos hε))
        (tailScaled_isBoundedUnder Y.2.2)).exists_forall_of_atTop
      refine Filter.limsup_le_of_le (tailScaled_isCoboundedUnder (X + Y).1) ?_
      refine eventually_atTop.mpr ⟨max m₁ m₂, fun m hm ↦ ?_⟩
      have h1 : tailScaled X.1 m < a + ε / 2 := hm₁ m ((le_max_left m₁ m₂).trans hm)
      have h2 : tailScaled Y.1 m < b + ε / 2 := hm₂ m ((le_max_right m₁ m₂).trans hm)
      have hpt : tailScaled (X + Y).1 m ≤ tailScaled X.1 m + tailScaled Y.1 m := by
        simp only [tailScaled, Submodule.coe_add, Pi.add_apply, ← add_div]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
          (add_nonneg (le_max_right _ _) (le_max_right _ _))
      linarith
    exact (add_le_add hint.le htail).trans_eq (by ring)
  · intro c hc X
    change counterExpect (c • X) = c * counterExpect X
    have hint : ∫ ω, (c • X).1 (Sum.inl ω) ∂fairProd = c * ∫ ω, X.1 (Sum.inl ω) ∂fairProd :=
      integral_smul c (X.1 ∘ Sum.inl)
    have hlim : Filter.limsup (tailScaled (c • X).1) atTop =
        c * Filter.limsup (tailScaled X.1) atTop :=
      limsup_tailScaled_smul hc ⟨X.1, X.2⟩
    dsimp only [counterExpect]
    rw [hint, hlim, mul_add]

private lemma coe_nnnorm_eq_ofReal_abs (x : ℝ) :
    (‖x‖₊ : ℝ≥0∞) = ENNReal.ofReal |x| := by
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_eq_abs]

private lemma tendsto_of_majorant_diffs {g : ℕ → ℝ}
    (hg : ∀ k : ℕ, ∃ K ≥ k, ∀ j ≥ K, |g (j + 1) - g j| ≤ (1 / 2 : ℝ) ^ j) :
    ∃ L : ℝ, Tendsto g atTop (𝓝 L) := by
  have hcauchy : CauchySeq g := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp
      (by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 : ℝ))
      ε hε
    obtain ⟨M, hM_ge, hM⟩ := hg M₀
    refine ⟨M, fun j hj ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    have htel : ∀ d' : ℕ,
        |g (M + d') - g M| ≤ 2 * (1 / 2 : ℝ) ^ M - 2 * (1 / 2 : ℝ) ^ (M + d') := by
      intro d'
      induction d' with
      | zero => simp
      | succ d' ih =>
        calc |g (M + (d' + 1)) - g M|
            = |(g (M + d' + 1) - g (M + d')) + (g (M + d') - g M)| := by ring_nf
          _ ≤ |g (M + d' + 1) - g (M + d')| + |g (M + d') - g M| := abs_add_le _ _
          _ ≤ (1 / 2 : ℝ) ^ (M + d') +
                (2 * (1 / 2 : ℝ) ^ M - 2 * (1 / 2 : ℝ) ^ (M + d')) :=
              add_le_add (hM (M + d') (Nat.le_add_right M d')) ih
          _ = 2 * (1 / 2 : ℝ) ^ M - 2 * (1 / 2 : ℝ) ^ (M + (d' + 1)) := by
              rw [pow_add, pow_add]; ring
    have hle : dist (g (M + d)) (g M) ≤ 2 * (1 / 2 : ℝ) ^ M := by
      rw [Real.dist_eq]
      exact (htel d).trans (sub_le_self _ (by positivity))
    have hM₀' := hM₀ M hM_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hM₀'
    exact hle.trans_lt hM₀'
  exact cauchySeq_tendsto_of_complete hcauchy

private lemma isComplete_counterExpectSpace : IsComplete counterExpectSpace := by
  have hcomp2 : ∀ Y : CounterSample → ℝ,
      (∀ ε > 0, ∃ U ∈ counterExpectSpace.carrier, ∃ Z : CounterSample → ℝ,
        ∃ hZ : Z ∈ counterExpectSpace.carrier,
        (∀ x, |U x - Y x| ≤ Z x) ∧ counterExpectSpace.expect ⟨Z, hZ⟩ < ε) →
      Y ∈ counterExpectSpace.carrier := by
    intro Y hY
    obtain ⟨U₀, hU₀, Z₀, hZ₀, hle₀, _⟩ := hY 1 zero_lt_one
    obtain ⟨C_U, hCU⟩ := hU₀.2
    obtain ⟨C_Z, hCZ⟩ := hZ₀.2
    have htail_Y : hasTailBound Y := ⟨C_U + C_Z, fun m ↦ by
      have htri : |Y (Sum.inr m)| ≤ |U₀ (Sum.inr m) - Y (Sum.inr m)| + |U₀ (Sum.inr m)| := by
        simpa only [sub_zero, abs_sub_comm (Y (Sum.inr m))] using
          abs_sub_le (Y (Sum.inr m)) (U₀ (Sum.inr m)) 0
      calc |Y (Sum.inr m)|
          ≤ |U₀ (Sum.inr m) - Y (Sum.inr m)| + |U₀ (Sum.inr m)| := htri
        _ ≤ Z₀ (Sum.inr m) + |U₀ (Sum.inr m)| :=
            add_le_add (hle₀ (Sum.inr m)) le_rfl
        _ ≤ C_Z * ((m : ℝ) + 1) ^ 2 + C_U * ((m : ℝ) + 1) ^ 2 :=
            add_le_add ((le_abs_self _).trans (hCZ m)) (hCU m)
        _ = (C_U + C_Z) * ((m : ℝ) + 1) ^ 2 := by ring⟩
    have hstep : ∀ k : ℕ, ∃ UZ : (CounterSample → ℝ) × counterCarrier,
        UZ.1 ∈ counterCarrier ∧ (∀ x, |UZ.1 x - Y x| ≤ UZ.2.1 x) ∧
          counterExpect UZ.2 ≤ (1 / 4 : ℝ) ^ k := fun k ↦ by
      obtain ⟨U, hU, Z, hZ, hle, hexp⟩ := hY ((1 / 4 : ℝ) ^ k) (by positivity)
      exact ⟨(U, ⟨Z, hZ⟩), hU, hle, hexp.le⟩
    choose seq hseq_mem hseq_le hseq_exp using hstep
    let U : ℕ → CounterSample → ℝ := fun k ↦ (seq k).1
    let Z : ℕ → counterCarrier := fun k ↦ (seq k).2
    have hZ_lint : ∀ k, ∫⁻ ω, ENNReal.ofReal ((Z k).1 (Sum.inl ω)) ∂fairProd ≤
        ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := fun k ↦ by
      have hZk_nn : ∀ ω, 0 ≤ (Z k).1 (Sum.inl ω) :=
        fun ω ↦ (abs_nonneg _).trans (hseq_le k (Sum.inl ω))
      have hlimsup_nn : 0 ≤ Filter.limsup (tailScaled (Z k).1) atTop := by
        refine Filter.le_limsup_of_le (tailScaled_isBoundedUnder (Z k).2.2) fun b hb ↦ ?_
        obtain ⟨m, hm⟩ := hb.exists
        exact (tailScaled_nonneg _ m).trans hm
      have hint_le : ∫ ω, (Z k).1 (Sum.inl ω) ∂fairProd ≤ (1 / 4 : ℝ) ^ k :=
        by linarith [hseq_exp k, show counterExpect (Z k) =
          (∫ ω, (Z k).1 (Sum.inl ω) ∂fairProd) + Filter.limsup (tailScaled (Z k).1) atTop from rfl]
      have hint_eq : ∫⁻ ω, ENNReal.ofReal ((Z k).1 (Sum.inl ω)) ∂fairProd =
          ENNReal.ofReal (∫ ω, (Z k).1 (Sum.inl ω) ∂fairProd) :=
        (ofReal_integral_eq_lintegral_ofReal (Z k).2.1 (ae_of_all _ hZk_nn)).symm
      rw [hint_eq]
      exact ENNReal.ofReal_le_ofReal hint_le
    let bad : ℕ → Set (ℕ → Bool) := fun j ↦ {ω | (1 / 2 : ℝ) ^ j ≤ (Z j).1 (Sum.inl ω)}
    have hbad_bound : ∀ j, fairProd (bad j) ≤ (1 / 2 : ℝ≥0∞) ^ j := fun j ↦ by
      have hj_pos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ j := ENNReal.pow_pos (by norm_num) j
      rw [← ENNReal.mul_le_mul_iff_right hj_pos.ne' (by simp)]
      have hZk_nn : ∀ ω, 0 ≤ (Z j).1 (Sum.inl ω) :=
        fun ω ↦ (abs_nonneg _).trans (hseq_le j (Sum.inl ω))
      have hbad_eq : bad j = {ω | (1 / 2 : ℝ≥0∞) ^ j ≤ ENNReal.ofReal ((Z j).1 (Sum.inl ω))} := by
        ext ω
        simp only [bad, Set.mem_ofPred_eq]
        have hpow : (1 / 2 : ℝ≥0∞) ^ j = ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
          have hq : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
          rw [hq, ← ENNReal.ofReal_pow (by norm_num)]
        rw [hpow, ENNReal.ofReal_le_ofReal_iff (hZk_nn ω)]
      have hmarkov : (1 / 2 : ℝ≥0∞) ^ j * fairProd (bad j) ≤
          ∫⁻ ω, ENNReal.ofReal ((Z j).1 (Sum.inl ω)) ∂fairProd := by
        rw [hbad_eq]
        exact mul_meas_ge_le_lintegral₀
          (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
            (Z j).2.1.aestronglyMeasurable).aemeasurable
          ((1 / 2 : ℝ≥0∞) ^ j)
      have hprod : (1 / 2 : ℝ≥0∞) ^ j * (1 / 2 : ℝ≥0∞) ^ j = ENNReal.ofReal ((1 / 4 : ℝ) ^ j) := by
        have hq : (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) := by
          have h2 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
          rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
        rw [← mul_pow, hq, ← ENNReal.ofReal_pow (by norm_num)]
      rw [hprod]
      exact hmarkov.trans (hZ_lint j)
    have hnull : fairProd (⋂ m : ℕ, ⋃ j ≥ m, bad j) = 0 :=
      fairProd_limsup_eq_zero hbad_bound
    let gU : ℕ → (ℕ → Bool) → ℝ :=
      fun k ↦ (hseq_mem k).1.aestronglyMeasurable.mk (fun ω ↦ U k (Sum.inl ω))
    have hgU_meas : ∀ k, Measurable (gU k) :=
      fun k ↦ (hseq_mem k).1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hgU_ae : ∀ k, (fun ω ↦ U k (Sum.inl ω)) =ᵐ[fairProd] gU k :=
      fun k ↦ (hseq_mem k).1.aestronglyMeasurable.ae_eq_mk
    let Yinl₀ : (ℕ → Bool) → ℝ := fun ω ↦ Filter.liminf (fun k ↦ gU k ω) atTop
    have hYinl₀_meas : Measurable Yinl₀ := Measurable.liminf hgU_meas
    have hae_not_bad : ∀ᵐ ω ∂fairProd, ω ∉ ⋂ m : ℕ, ⋃ j ≥ m, bad j :=
      compl_mem_ae_iff.mpr hnull
    have hYinl_ae : (fun ω ↦ Y (Sum.inl ω)) =ᵐ[fairProd] Yinl₀ := by
      filter_upwards [hae_not_bad, ae_all_iff.mpr hgU_ae] with ω hω hgU_ω
      simp only [mem_iInter, mem_iUnion, exists_prop, not_forall, not_exists, not_and] at hω
      obtain ⟨m, hm⟩ := hω
      have htend : Tendsto (fun k ↦ gU k ω) atTop (𝓝 (Y (Sum.inl ω))) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)) ε hε
        refine ⟨max m K₀, fun j hj ↦ ?_⟩
        rw [← hgU_ω j]
        have hlt : (Z j).1 (Sum.inl ω) < (1 / 2 : ℝ) ^ j :=
          lt_of_not_ge (hm j (le_trans (le_max_left m K₀) hj))
        calc dist (U j (Sum.inl ω)) (Y (Sum.inl ω))
            = |U j (Sum.inl ω) - Y (Sum.inl ω)| := Real.dist_eq _ _
          _ ≤ (Z j).1 (Sum.inl ω) := hseq_le j (Sum.inl ω)
          _ < (1 / 2 : ℝ) ^ j := hlt
          _ < ε := by
            have hK₀' := hK₀ j (le_trans (le_max_right m K₀) hj)
            rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hK₀'
      exact htend.liminf_eq.symm
    have hYinl_meas : AEStronglyMeasurable (fun ω ↦ Y (Sum.inl ω)) fairProd :=
      hYinl₀_meas.aestronglyMeasurable.congr hYinl_ae.symm
    have hYinl_int : Integrable (fun ω ↦ Y (Sum.inl ω)) fairProd := by
      refine (hU₀.1.abs.add hZ₀.1.abs).mono' hYinl_meas (ae_of_all _ fun ω ↦ ?_)
      have htri : |Y (Sum.inl ω)| ≤ |U₀ (Sum.inl ω) - Y (Sum.inl ω)| + |U₀ (Sum.inl ω)| := by
        have h0 := abs_sub_le (Y (Sum.inl ω)) (U₀ (Sum.inl ω)) 0
        simp only [sub_zero] at h0
        rwa [abs_sub_comm (Y (Sum.inl ω)) (U₀ (Sum.inl ω))] at h0
      simp only [Real.norm_eq_abs, Pi.add_apply, Function.comp_apply]
      rw [add_comm |U₀ (Sum.inl ω)| |Z₀ (Sum.inl ω)|]
      exact htri.trans (add_le_add ((hle₀ (Sum.inl ω)).trans (le_abs_self _)) le_rfl)
    exact ⟨hYinl_int, htail_Y⟩
  refine ⟨?_, hcomp2⟩
  intro u hu
  have hsub : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ,
      ∃ hk : (fun x ↦ |(u (φ (k + 1))).1 x - (u (φ k)).1 x|) ∈ counterCarrier,
        counterExpect ⟨fun x ↦ |(u (φ (k + 1))).1 x - (u (φ k)).1 x|, hk⟩ < (1 / 4 : ℝ) ^ k := by
    have hN : ∀ k : ℕ, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
        ∃ hmn : (fun x ↦ |(u m).1 x - (u n).1 x|) ∈ counterCarrier,
          counterExpect ⟨fun x ↦ |(u m).1 x - (u n).1 x|, hmn⟩ < (1 / 4 : ℝ) ^ k :=
      fun k ↦ hu ((1 / 4 : ℝ) ^ k) (by positivity)
    choose N hN using hN
    let φ : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
      dsimp only [φ]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hφ_ge : ∀ k, N k ≤ φ k := fun k ↦ by
      cases k with
      | zero => exact le_rfl
      | succ k => exact le_max_right _ _
    exact ⟨φ, hφ_mono, fun k ↦ hN k (φ (k + 1)) (φ k)
      ((hφ_ge k).trans (hφ_mono (Nat.lt_succ_self k)).le) (hφ_ge k)⟩
  obtain ⟨φ, hφ_mono, hφ_bound⟩ := hsub
  have hM_exists : ∃ M : ℕ → ℕ, StrictMono M ∧ (∀ k : ℕ, k < M k) ∧ ∀ k m : ℕ, M k ≤ m →
      |(u (φ (k + 1))).1 (Sum.inr m) - (u (φ k)).1 (Sum.inr m)| / ((m : ℝ) + 1) ^ 2 ≤
        (1 / 4 : ℝ) ^ k := by
    have hM_step : ∀ k : ℕ, ∃ M₀ : ℕ, ∀ m ≥ M₀,
        |(u (φ (k + 1))).1 (Sum.inr m) - (u (φ k)).1 (Sum.inr m)| / ((m : ℝ) + 1) ^ 2 ≤
          (1 / 4 : ℝ) ^ k := fun k ↦ by
      obtain ⟨hk, hlt⟩ := hφ_bound k
      have hint_nn : 0 ≤ ∫ ω, |(u (φ (k + 1))).1 (Sum.inl ω) - (u (φ k)).1 (Sum.inl ω)| ∂fairProd :=
        integral_nonneg fun _ ↦ abs_nonneg _
      have hlimsup_lt : Filter.limsup
          (tailScaled fun x ↦ |(u (φ (k + 1))).1 x - (u (φ k)).1 x|) atTop < (1 / 4 : ℝ) ^ k := by
        dsimp only [counterExpect] at hlt
        linarith
      obtain ⟨M₀, hM₀⟩ := (Filter.eventually_lt_of_limsup_lt hlimsup_lt
        (tailScaled_isBoundedUnder hk.2)).exists_forall_of_atTop
      refine ⟨M₀, fun m hm ↦ ?_⟩
      have hm' := hM₀ m hm
      have hmax : max |(u (φ (k + 1))).1 (Sum.inr m) - (u (φ k)).1 (Sum.inr m)| 0 =
          |(u (φ (k + 1))).1 (Sum.inr m) - (u (φ k)).1 (Sum.inr m)| :=
        max_eq_left (abs_nonneg _)
      dsimp only [tailScaled] at hm'
      rw [hmax] at hm'
      exact hm'.le
    choose M₀ hM₀ using hM_step
    let M : ℕ → ℕ := Nat.rec (max (M₀ 0) 1) fun k prev ↦ max (prev + 1) (M₀ (k + 1))
    have hM_mono : StrictMono M := strictMono_nat_of_lt_succ fun k ↦ by
      dsimp only [M]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hM_gt : ∀ k : ℕ, k < M k := fun k ↦ by
      induction k with
      | zero => exact Nat.lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      | succ k ih => exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ ih) (le_max_left _ _)
    refine ⟨M, hM_mono, hM_gt, fun k m hm ↦ hM₀ k m (le_trans ?_ hm)⟩
    cases k with
    | zero => exact le_max_left _ _
    | succ k => exact le_max_right _ _
  obtain ⟨M, hM_mono, hM_gt, hM_bound⟩ := hM_exists
  classical
  let Kidx : ℕ → ℕ := fun m ↦
    if _ : ∃ k : ℕ, M k ≤ m then Nat.findGreatest (fun k ↦ M k ≤ m) m else 0
  have hKidx_spec : ∀ k m : ℕ, M k ≤ m → k ≤ Kidx m := fun k m hkm ↦ by
    have hex : ∃ k', M k' ≤ m := ⟨k, hkm⟩
    simp only [Kidx]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact Nat.le_findGreatest (le_trans (hM_gt k).le hkm) hkm
  have hKidx_le : ∀ m : ℕ, M 0 ≤ m → M (Kidx m) ≤ m := fun m hm0 ↦ by
    have hex : ∃ k', M k' ≤ m := ⟨0, hm0⟩
    simp only [Kidx]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact Nat.findGreatest_spec (P := fun k ↦ M k ≤ m) (Nat.zero_le m) hm0
  let badInl : ℕ → Set (ℕ → Bool) := fun j ↦
    {ω | (1 / 2 : ℝ) ^ j ≤ |(u (φ (j + 1))).1 (Sum.inl ω) - (u (φ j)).1 (Sum.inl ω)|}
  have hbadInl_bound : ∀ j, fairProd (badInl j) ≤ (1 / 2 : ℝ≥0∞) ^ j := fun j ↦ by
    obtain ⟨hj_mem, hj_lt⟩ := hφ_bound j
    have hj_pos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ j := ENNReal.pow_pos (by norm_num) j
    rw [← ENNReal.mul_le_mul_iff_right hj_pos.ne' (by simp)]
    have hbad_eq : badInl j = {ω | (1 / 2 : ℝ≥0∞) ^ j ≤
        ENNReal.ofReal |(u (φ (j + 1))).1 (Sum.inl ω) - (u (φ j)).1 (Sum.inl ω)|} := by
      ext ω
      simp only [badInl, Set.mem_ofPred_eq]
      have hpow : (1 / 2 : ℝ≥0∞) ^ j = ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
        have hq : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        rw [hq, ← ENNReal.ofReal_pow (by norm_num)]
      rw [hpow, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
    have hmarkov : (1 / 2 : ℝ≥0∞) ^ j * fairProd (badInl j) ≤
        ∫⁻ ω, ENNReal.ofReal
          |(u (φ (j + 1))).1 (Sum.inl ω) - (u (φ j)).1 (Sum.inl ω)| ∂fairProd := by
      rw [hbad_eq]
      exact mul_meas_ge_le_lintegral₀
        (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
          hj_mem.1.aestronglyMeasurable).aemeasurable
        ((1 / 2 : ℝ≥0∞) ^ j)
    have hlimsup_nn : 0 ≤ Filter.limsup
        (tailScaled fun x ↦ |(u (φ (j + 1))).1 x - (u (φ j)).1 x|) atTop := by
      refine Filter.le_limsup_of_le (tailScaled_isBoundedUnder hj_mem.2) fun b hb ↦ ?_
      obtain ⟨m, hm⟩ := hb.exists
      exact (tailScaled_nonneg _ m).trans hm
    have hint_le : ∫ ω, |(u (φ (j + 1))).1 (Sum.inl ω) - (u (φ j)).1 (Sum.inl ω)| ∂fairProd ≤
        (1 / 4 : ℝ) ^ j := by
      dsimp only [counterExpect] at hj_lt
      linarith
    have hlint_le : ∫⁻ ω, ENNReal.ofReal |(u (φ (j + 1))).1 (Sum.inl ω) - (u (φ j)).1 (Sum.inl ω)|
        ∂fairProd ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ j) := by
      have hint_eq : ∫⁻ ω, ENNReal.ofReal
            |(u (φ (j + 1))).1 (Sum.inl ω) - (u (φ j)).1 (Sum.inl ω)| ∂fairProd =
          ENNReal.ofReal
            (∫ ω, |(u (φ (j + 1))).1 (Sum.inl ω) - (u (φ j)).1 (Sum.inl ω)| ∂fairProd) :=
        (ofReal_integral_eq_lintegral_ofReal hj_mem.1 (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
      rw [hint_eq]
      exact ENNReal.ofReal_le_ofReal hint_le
    have hprod : (1 / 2 : ℝ≥0∞) ^ j * (1 / 2 : ℝ≥0∞) ^ j = ENNReal.ofReal ((1 / 4 : ℝ) ^ j) := by
      have hq : (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) := by
        have h2 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      rw [← mul_pow, hq, ← ENNReal.ofReal_pow (by norm_num)]
    rw [hprod]
    exact hmarkov.trans hlint_le
  have hnullInl : fairProd (⋂ m : ℕ, ⋃ j ≥ m, badInl j) = 0 :=
    fairProd_limsup_eq_zero hbadInl_bound
  let gInl : ℕ → (ℕ → Bool) → ℝ :=
    fun k ↦ (u (φ k)).2.1.aestronglyMeasurable.mk (fun ω ↦ (u (φ k)).1 (Sum.inl ω))
  have hgInl_meas : ∀ k, Measurable (gInl k) :=
    fun k ↦ (u (φ k)).2.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgInl_ae : ∀ k, (fun ω ↦ (u (φ k)).1 (Sum.inl ω)) =ᵐ[fairProd] gInl k :=
    fun k ↦ (u (φ k)).2.1.aestronglyMeasurable.ae_eq_mk
  let limit : CounterSample → ℝ
    | Sum.inl ω => Filter.liminf (fun k ↦ gInl k ω) atTop
    | Sum.inr m => (u (φ (Kidx m))).1 (Sum.inr m)
  have hae_not_badInl : ∀ᵐ ω ∂fairProd, ω ∉ ⋂ m : ℕ, ⋃ j ≥ m, badInl j :=
    compl_mem_ae_iff.mpr hnullInl
  have hae_inl_conv : ∀ᵐ ω ∂fairProd,
      Tendsto (fun k ↦ (u (φ k)).1 (Sum.inl ω)) atTop (𝓝 (limit (Sum.inl ω))) := by
    filter_upwards [hae_not_badInl, ae_all_iff.mpr hgInl_ae] with ω hω hg_ω
    simp only [mem_iInter, mem_iUnion, exists_prop, not_forall, not_exists, not_and] at hω
    obtain ⟨m, hm⟩ := hω
    obtain ⟨L, hL⟩ := tendsto_of_majorant_diffs (g := fun k ↦ gInl k ω) fun k ↦ by
      refine ⟨max m k, le_max_right m k, fun j hj ↦ ?_⟩
      rw [← hg_ω (j + 1), ← hg_ω j]
      exact le_of_not_ge (hm j (le_trans (le_max_left m k) hj))
    have hlim_eq : limit (Sum.inl ω) = L := hL.liminf_eq
    rw [hlim_eq]
    exact hL.congr fun k ↦ (hg_ω k).symm
  have htel_inr : ∀ r m : ℕ, M r ≤ m →
      |(u (φ r)).1 (Sum.inr m) - limit (Sum.inr m)| / ((m : ℝ) + 1) ^ 2 ≤
        2 * (1 / 4 : ℝ) ^ r := by
    intro r m hm
    have hr_le : r ≤ Kidx m := hKidx_spec r m hm
    have hm0 : M 0 ≤ m := (hM_mono.monotone (Nat.zero_le r)).trans hm
    have hKm : M (Kidx m) ≤ m := hKidx_le m hm0
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr_le
    have hbound : ∀ d' : ℕ, (∀ j < d', M (r + j) ≤ m) →
        |(u (φ (r + d'))).1 (Sum.inr m) - (u (φ r)).1 (Sum.inr m)| / ((m : ℝ) + 1) ^ 2 ≤
          2 * (1 / 4 : ℝ) ^ r - 2 * (1 / 4 : ℝ) ^ (r + d') := by
      intro d' hd'
      induction d' with
      | zero => simp
      | succ d' ih =>
        have hprev := ih fun j hj ↦ hd' j (Nat.lt_succ_of_lt hj)
        have hstep := hM_bound (r + d') m (hd' d' (Nat.lt_succ_self d'))
        have hm_pos : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
        have htri : |(u (φ (r + (d' + 1)))).1 (Sum.inr m) - (u (φ r)).1 (Sum.inr m)| ≤
            |(u (φ (r + d' + 1))).1 (Sum.inr m) - (u (φ (r + d'))).1 (Sum.inr m)| +
            |(u (φ (r + d'))).1 (Sum.inr m) - (u (φ r)).1 (Sum.inr m)| :=
          abs_sub_le _ _ _
        calc |(u (φ (r + (d' + 1)))).1 (Sum.inr m) - (u (φ r)).1 (Sum.inr m)| / ((m : ℝ) + 1) ^ 2
            ≤ (|(u (φ (r + d' + 1))).1 (Sum.inr m) - (u (φ (r + d'))).1 (Sum.inr m)| +
                |(u (φ (r + d'))).1 (Sum.inr m) - (u (φ r)).1 (Sum.inr m)|) / ((m : ℝ) + 1) ^ 2 :=
              div_le_div_of_nonneg_right htri hm_pos.le
          _ = |(u (φ (r + d' + 1))).1 (Sum.inr m) - (u (φ (r + d'))).1 (Sum.inr m)| /
                ((m : ℝ) + 1) ^ 2 +
              |(u (φ (r + d'))).1 (Sum.inr m) - (u (φ r)).1 (Sum.inr m)| / ((m : ℝ) + 1) ^ 2 :=
              add_div _ _ _
          _ ≤ (1 / 4 : ℝ) ^ (r + d') + (2 * (1 / 4 : ℝ) ^ r - 2 * (1 / 4 : ℝ) ^ (r + d')) :=
              add_le_add hstep hprev
          _ = 2 * (1 / 4 : ℝ) ^ r - (1 / 4 : ℝ) ^ (r + d') := by ring
          _ ≤ 2 * (1 / 4 : ℝ) ^ r - 2 * (1 / 4 : ℝ) ^ (r + (d' + 1)) := by
              have hle4 : 2 * (1 / 4 : ℝ) ^ (r + (d' + 1)) ≤ (1 / 4 : ℝ) ^ (r + d') := by
                rw [← add_assoc, pow_add, pow_one]
                linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (r + d')]
              linarith
    have hjd : ∀ j < d, M (r + j) ≤ m := fun j hj ↦ by
      have hle_K : r + j ≤ Kidx m := by omega
      exact (hM_mono.monotone hle_K).trans hKm
    have hbd := hbound d hjd
    rw [← hd, abs_sub_comm] at hbd
    exact hbd.trans (sub_le_self _ (by positivity))
  have hlimit_tail : hasTailBound limit := by
    obtain ⟨C₀, hC₀⟩ := (u (φ 0)).2.2
    let B₀ : ℝ := ∑ m ∈ Finset.range (M 0), |limit (Sum.inr m)|
    refine ⟨C₀ + 2 + B₀, fun m ↦ ?_⟩
    rcases lt_or_ge m (M 0) with hm_lt | hm_ge
    · have hm1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
      have hsingle : |limit (Sum.inr m)| ≤ B₀ :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (limit (Sum.inr j)))
          (Finset.mem_range.mpr hm_lt)
      have hC₀0 : 0 ≤ C₀ := by
        have h0 := hC₀ 0
        simp only [CharP.cast_eq_zero, zero_add, one_pow, mul_one] at h0
        exact (abs_nonneg _).trans h0
      exact hsingle.trans (le_trans (le_add_of_nonneg_left (by positivity))
        (le_mul_of_one_le_right (by positivity) hm1))
    · have h0 := htel_inr 0 m hm_ge
      simp only [pow_zero, mul_one] at h0
      have hm_pos : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
      rw [div_le_iff₀ hm_pos] at h0
      have htri : |limit (Sum.inr m)| ≤
          |(u (φ 0)).1 (Sum.inr m) - limit (Sum.inr m)| + |(u (φ 0)).1 (Sum.inr m)| := by
        have h1 := abs_sub_le (limit (Sum.inr m)) ((u (φ 0)).1 (Sum.inr m)) 0
        simp only [sub_zero] at h1
        rwa [abs_sub_comm (limit (Sum.inr m)) ((u (φ 0)).1 (Sum.inr m))] at h1
      have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      nlinarith [hC₀ m]
  have hlimit_inl_meas : AEStronglyMeasurable (fun ω ↦ limit (Sum.inl ω)) fairProd :=
    (Measurable.liminf hgInl_meas).aestronglyMeasurable
  have hlimit_inl_int : Integrable (fun ω ↦ limit (Sum.inl ω)) fairProd := by
    let fTerm : ℕ → (ℕ → Bool) → ℝ :=
      fun j ω ↦ |(u (φ (j + 1))).1 (Sum.inl ω) - (u (φ j)).1 (Sum.inl ω)|
    have hfTerm_meas : ∀ j, AEStronglyMeasurable (fTerm j) fairProd := fun j ↦
      continuous_abs.comp_aestronglyMeasurable
        ((u (φ (j + 1))).2.1.sub (u (φ j)).2.1).aestronglyMeasurable
    let gTerm : ℕ → (ℕ → Bool) → ℝ := fun j ↦ (hfTerm_meas j).mk (fTerm j)
    have hgTerm_meas : ∀ j, Measurable (gTerm j) :=
      fun j ↦ (hfTerm_meas j).stronglyMeasurable_mk.measurable
    have hgTerm_ae : ∀ j, fTerm j =ᵐ[fairProd] gTerm j :=
      fun j ↦ (hfTerm_meas j).ae_eq_mk
    have h0_ae : ∀ᵐ ω ∂fairProd,
        ‖limit (Sum.inl ω)‖ ≤ |(u (φ 0)).1 (Sum.inl ω)| + ∑' j : ℕ, fTerm j ω := by
      filter_upwards [hae_not_badInl, ae_all_iff.mpr hgInl_ae] with ω hω hg_ω
      simp only [mem_iInter, mem_iUnion, exists_prop, not_forall, not_exists, not_and] at hω
      obtain ⟨m, hm⟩ := hω
      have hsum : Summable fun j : ℕ ↦ fTerm j ω := by
        have hgeom : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ j :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        rw [← summable_nat_add_iff m] at hgeom ⊢
        refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun i ↦ ?_) hgeom
        exact le_of_not_ge (hm (i + m) (Nat.le_add_left m i))
      have htend_tel : Tendsto (fun N : ℕ ↦
          |(u (φ N)).1 (Sum.inl ω) - (u (φ 0)).1 (Sum.inl ω)|) atTop
          (𝓝 |limit (Sum.inl ω) - (u (φ 0)).1 (Sum.inl ω)|) := by
        have ht0 : Tendsto (fun N : ℕ ↦ (u (φ N)).1 (Sum.inl ω)) atTop
            (𝓝 (limit (Sum.inl ω))) := by
          obtain ⟨L, hL⟩ := tendsto_of_majorant_diffs (g := fun k ↦ gInl k ω) fun k ↦ by
            refine ⟨max m k, le_max_right m k, fun j hj ↦ ?_⟩
            rw [← hg_ω (j + 1), ← hg_ω j]
            exact le_of_not_ge (hm j (le_trans (le_max_left m k) hj))
          have hlim_eq : limit (Sum.inl ω) = L := hL.liminf_eq
          rw [hlim_eq]
          exact hL.congr fun k ↦ (hg_ω k).symm
        exact continuous_abs.continuousAt.tendsto.comp (ht0.sub tendsto_const_nhds)
      have htel_sum : ∀ N : ℕ, |(u (φ N)).1 (Sum.inl ω) - (u (φ 0)).1 (Sum.inl ω)| ≤
          ∑ j ∈ Finset.range N, fTerm j ω := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, add_comm (∑ j ∈ Finset.range N, fTerm j ω)]
          exact (abs_sub_le ((u (φ (N + 1))).1 (Sum.inl ω)) ((u (φ N)).1 (Sum.inl ω))
            ((u (φ 0)).1 (Sum.inl ω))).trans (add_le_add le_rfl ih)
      have hdiff_le : |limit (Sum.inl ω) - (u (φ 0)).1 (Sum.inl ω)| ≤ ∑' j : ℕ, fTerm j ω :=
        le_of_tendsto_of_tendsto' htend_tel hsum.hasSum.tendsto_sum_nat htel_sum
      have htri : |limit (Sum.inl ω)| ≤
          |(u (φ 0)).1 (Sum.inl ω)| + |limit (Sum.inl ω) - (u (φ 0)).1 (Sum.inl ω)| := by
        simpa only [sub_zero, add_comm] using
          abs_sub_le (limit (Sum.inl ω)) ((u (φ 0)).1 (Sum.inl ω)) 0
      rw [Real.norm_eq_abs]
      linarith
    have htsum_g_int : Integrable (fun ω ↦ ∑' j : ℕ, gTerm j ω) fairProd := by
      have hmeas : AEStronglyMeasurable (fun ω ↦ ∑' j : ℕ, gTerm j ω) fairProd :=
        (Measurable.tsum hgTerm_meas).aestronglyMeasurable
      have hfin : HasFiniteIntegral (fun ω ↦ ∑' j : ℕ, gTerm j ω) fairProd := by
        dsimp only [HasFiniteIntegral]
        have hle_sum : ∫⁻ ω, (‖∑' j : ℕ, gTerm j ω‖₊ : ℝ≥0∞) ∂fairProd ≤
            ∫⁻ ω, ∑' j : ℕ, (‖gTerm j ω‖₊ : ℝ≥0∞) ∂fairProd := by
          refine lintegral_mono fun ω ↦ ?_
          by_cases hsum_ω : Summable (fun j : ℕ ↦ ‖gTerm j ω‖)
          · have hle_real : ‖∑' j : ℕ, gTerm j ω‖ ≤ ∑' j : ℕ, ‖gTerm j ω‖ :=
              norm_tsum_le_tsum_norm hsum_ω
            have hnn : 0 ≤ ∑' j : ℕ, ‖gTerm j ω‖ := tsum_nonneg fun _ ↦ norm_nonneg _
            have hsum_nn : Summable (fun j : ℕ ↦ ‖gTerm j ω‖₊) := NNReal.summable_coe.mp hsum_ω
            have hcoe_tsum : (∑' j : ℕ, (‖gTerm j ω‖₊ : ℝ≥0∞)) =
                ENNReal.ofReal (∑' j : ℕ, ‖gTerm j ω‖) := by
              rw [ENNReal.ofReal_eq_coe_nnreal hnn, ← ENNReal.coe_tsum hsum_nn]
              congr 1
              apply Subtype.ext
              exact NNReal.coe_tsum (f := fun j ↦ ‖gTerm j ω‖₊)
            rw [coe_nnnorm_eq_ofReal_abs, hcoe_tsum, ← Real.norm_eq_abs]
            exact ENNReal.ofReal_le_ofReal hle_real
          · have htop : (∑' j : ℕ, (‖gTerm j ω‖₊ : ℝ≥0∞)) = ⊤ := by
              by_contra hne
              exact hsum_ω (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne))
            rw [htop]
            exact le_top
        have hlt_top : ∫⁻ ω, ∑' j : ℕ, (‖gTerm j ω‖₊ : ℝ≥0∞) ∂fairProd < ⊤ := by
          rw [lintegral_tsum fun j ↦ (hgTerm_meas j).nnNorm.coe_nnreal_ennreal.aemeasurable]
          have hterm : ∀ j : ℕ, ∫⁻ ω, (‖gTerm j ω‖₊ : ℝ≥0∞) ∂fairProd ≤ (1 / 4 : ℝ≥0∞) ^ j :=
            fun j ↦ by
              obtain ⟨hj_mem, hj_lt⟩ := hφ_bound j
              have hlimsup_nn : 0 ≤ Filter.limsup
                  (tailScaled fun x ↦ |(u (φ (j + 1))).1 x - (u (φ j)).1 x|) atTop := by
                refine Filter.le_limsup_of_le (tailScaled_isBoundedUnder hj_mem.2) fun b hb ↦ ?_
                obtain ⟨m, hm⟩ := hb.exists
                exact (tailScaled_nonneg _ m).trans hm
              have hint_le :
                  ∫ ω, |(u (φ (j + 1))).1 (Sum.inl ω) - (u (φ j)).1 (Sum.inl ω)| ∂fairProd ≤
                    (1 / 4 : ℝ) ^ j := by
                dsimp only [counterExpect] at hj_lt; linarith
              have hcongr : ∫⁻ ω, (‖gTerm j ω‖₊ : ℝ≥0∞) ∂fairProd =
                  ∫⁻ ω, ENNReal.ofReal |(u (φ (j + 1))).1 (Sum.inl ω) - (u (φ j)).1 (Sum.inl ω)|
                    ∂fairProd := by
                refine lintegral_congr_ae ?_
                filter_upwards [hgTerm_ae j] with ω hω
                rw [coe_nnnorm_eq_ofReal_abs, ← hω, abs_abs]
              have hint_eq : ∫⁻ ω, ENNReal.ofReal
                    |(u (φ (j + 1))).1 (Sum.inl ω) - (u (φ j)).1 (Sum.inl ω)| ∂fairProd =
                  ENNReal.ofReal
                    (∫ ω, |(u (φ (j + 1))).1 (Sum.inl ω) - (u (φ j)).1 (Sum.inl ω)| ∂fairProd) :=
                (ofReal_integral_eq_lintegral_ofReal
                  hj_mem.1 (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
              rw [hcongr, hint_eq]
              have hpow : ENNReal.ofReal ((1 / 4 : ℝ) ^ j) = (1 / 4 : ℝ≥0∞) ^ j := by
                have hq : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) := by
                  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
                    ENNReal.ofReal_ofNat]
                rw [hq, ← ENNReal.ofReal_pow (by norm_num)]
              exact (ENNReal.ofReal_le_ofReal hint_le).trans_eq hpow
          exact lt_of_le_of_lt (tsum_le_tsum hterm)
            (by rw [ENNReal.tsum_geometric]; norm_num)
        exact lt_of_le_of_lt hle_sum hlt_top
      exact ⟨hmeas, hfin⟩
    have htsum_int : Integrable (fun ω ↦ ∑' j : ℕ, fTerm j ω) fairProd := by
      refine htsum_g_int.congr ?_
      filter_upwards [ae_all_iff.mpr hgTerm_ae] with ω hω
      exact tsum_congr fun j ↦ (hω j).symm
    refine ((u (φ 0)).2.1.abs.add htsum_int).mono hlimit_inl_meas ?_
    filter_upwards [h0_ae] with ω hω
    refine hω.trans_eq ?_
    rw [Pi.add_apply,
      Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (tsum_nonneg fun _ ↦ abs_nonneg _))]
    rfl
  let limitCarrier : counterCarrier := ⟨limit, hlimit_inl_int, hlimit_tail⟩
  refine ⟨limitCarrier, fun ε hε ↦ ?_⟩
  obtain ⟨r₀, hr₀⟩ := Metric.tendsto_atTop.mp
    (by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (2 : ℝ))
    (ε / 4) (by positivity)
  obtain ⟨N₀, hN₀⟩ := hu (ε / 4) (by positivity)
  let r := max r₀ N₀
  have hr_ge : N₀ ≤ φ r := (le_max_right r₀ N₀).trans (hφ_mono.id_le r)
  have hr' : 2 * (1 / 4 : ℝ) ^ r < ε / 4 := by
    have h0 := hr₀ r (le_max_left r₀ N₀)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
  let N := max N₀ (φ r)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : N₀ ≤ n := (le_max_left N₀ (φ r)).trans hn
  have hmem : (fun x ↦ |(u n).1 x - limit x|) ∈ counterExpectSpace.carrier :=
    isSublinearExpectationSpace_counterExpectSpace.abs_mem
      (counterExpectSpace.carrier.sub_mem (u n).2 limitCarrier.2)
  refine ⟨hmem, ?_⟩
  have hφr_mem : (fun x ↦ |(u n).1 x - (u (φ r)).1 x|) ∈ counterExpectSpace.carrier :=
    isSublinearExpectationSpace_counterExpectSpace.abs_mem
      (counterExpectSpace.carrier.sub_mem (u n).2 (u (φ r)).2)
  have hφr_lim_mem : (fun x ↦ |(u (φ r)).1 x - limit x|) ∈ counterExpectSpace.carrier :=
    isSublinearExpectationSpace_counterExpectSpace.abs_mem
      (counterExpectSpace.carrier.sub_mem (u (φ r)).2 limitCarrier.2)
  have htri_mem : (⟨fun x ↦ |(u n).1 x - limit x|, hmem⟩ : counterCarrier) ≤
      ⟨fun x ↦ |(u n).1 x - (u (φ r)).1 x|, hφr_mem⟩ +
      ⟨fun x ↦ |(u (φ r)).1 x - limit x|, hφr_lim_mem⟩ := fun x ↦ abs_sub_le _ _ _
  have hexp_tri := (isSublinearExpectationSpace_counterExpectSpace.mono htri_mem).trans
    (isSublinearExpectationSpace_counterExpectSpace.add_le _ _)
  obtain ⟨hdiff_mem, hdiff_lt⟩ := hN₀ n (φ r) hn1 hr_ge
  have hpart1 :
      counterExpectSpace.expect ⟨fun x ↦ |(u n).1 x - (u (φ r)).1 x|, hφr_mem⟩ < ε / 4 := by
    have heq : counterExpectSpace.expect ⟨fun x ↦ |(u n).1 x - (u (φ r)).1 x|, hφr_mem⟩ =
        counterExpectSpace.expect ⟨fun ω ↦ |(u n).1 ω - (u (φ r)).1 ω|, hdiff_mem⟩ := rfl
    rw [heq]
    exact hdiff_lt
  have hpart2 : counterExpectSpace.expect ⟨fun x ↦ |(u (φ r)).1 x - limit x|, hφr_lim_mem⟩ ≤
      ε / 2 := by
    dsimp only [counterExpectSpace, counterExpect]
    have hinl2 : ∫ ω, |(u (φ r)).1 (Sum.inl ω) - limit (Sum.inl ω)| ∂fairProd ≤ ε / 4 := by
      let fSeq : ℕ → (ℕ → Bool) → ℝ≥0∞ :=
        fun k ω ↦ ‖(u (φ r)).1 (Sum.inl ω) - (u (φ k)).1 (Sum.inl ω)‖₊
      have hfSeq_meas : ∀ k, AEMeasurable (fSeq k) fairProd := fun k ↦
        ((ENNReal.continuous_coe.comp continuous_nnNorm).comp_aestronglyMeasurable
          ((u (φ r)).2.1.sub (u (φ k)).2.1).aestronglyMeasurable).aemeasurable
      have hfatou : ∫⁻ ω, liminf (fun k ↦ fSeq k ω) atTop ∂fairProd ≤
          liminf (fun k ↦ ∫⁻ ω, fSeq k ω ∂fairProd) atTop :=
        lintegral_liminf_le' hfSeq_meas
      have hlim_eq : (fun ω ↦ ‖(u (φ r)).1 (Sum.inl ω) - limit (Sum.inl ω)‖₊ :
          (ℕ → Bool) → ℝ≥0∞) =ᵐ[fairProd] fun ω ↦ liminf (fun k ↦ fSeq k ω) atTop := by
        filter_upwards [hae_inl_conv] with ω hω
        exact (ENNReal.continuous_coe.continuousAt.tendsto.comp
          (continuous_nnNorm.continuousAt.tendsto.comp (tendsto_const_nhds.sub hω))).liminf_eq.symm
      have hlim_le : liminf (fun k ↦ ∫⁻ ω, fSeq k ω ∂fairProd) atTop ≤ ENNReal.ofReal (ε / 4) := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
        obtain ⟨k₀, hk₀⟩ : ∃ k₀, N₀ ≤ φ k₀ := ⟨N₀, hφ_mono.id_le N₀⟩
        obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp hb
        let k := max k₀ k₁
        refine (hk₁ k (le_max_right _ _)).trans ?_
        obtain ⟨hk_mem, hk_lt⟩ :=
          hN₀ (φ r) (φ k) hr_ge (hk₀.trans (hφ_mono.monotone (le_max_left k₀ k₁)))
        have hlimsup_nn : 0 ≤ Filter.limsup
            (tailScaled fun x ↦ |(u (φ r)).1 x - (u (φ k)).1 x|) atTop := by
          refine Filter.le_limsup_of_le (tailScaled_isBoundedUnder hk_mem.2) fun b' hb' ↦ ?_
          obtain ⟨m, hm⟩ := hb'.exists
          exact (tailScaled_nonneg _ m).trans hm
        have hint_k :
            ∫ ω, |(u (φ r)).1 (Sum.inl ω) - (u (φ k)).1 (Sum.inl ω)| ∂fairProd ≤ ε / 4 := by
          change (∫ ω, |(u (φ r)).1 (Sum.inl ω) - (u (φ k)).1 (Sum.inl ω)| ∂fairProd) +
            Filter.limsup
              (tailScaled fun x ↦ |(u (φ r)).1 x - (u (φ k)).1 x|) atTop < ε / 4 at hk_lt
          linarith
        have hpt : (fun ω ↦ (fSeq k ω : ℝ≥0∞)) =
            fun ω ↦ ENNReal.ofReal |(u (φ r)).1 (Sum.inl ω) - (u (φ k)).1 (Sum.inl ω)| := by
          ext ω
          exact coe_nnnorm_eq_ofReal_abs _
        have hint_eq : ∫⁻ ω, ENNReal.ofReal
              |(u (φ r)).1 (Sum.inl ω) - (u (φ k)).1 (Sum.inl ω)| ∂fairProd =
            ENNReal.ofReal
              (∫ ω, |(u (φ r)).1 (Sum.inl ω) - (u (φ k)).1 (Sum.inl ω)| ∂fairProd) :=
          (ofReal_integral_eq_lintegral_ofReal hk_mem.1 (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
        rw [hpt, hint_eq]
        exact ENNReal.ofReal_le_ofReal hint_k
      have hpt_enorm : (fun ω ↦ (‖(u (φ r)).1 (Sum.inl ω) - limit (Sum.inl ω)‖₊ : ℝ≥0∞)) =
          fun ω ↦ ENNReal.ofReal |(u (φ r)).1 (Sum.inl ω) - limit (Sum.inl ω)| := funext fun ω ↦
        coe_nnnorm_eq_ofReal_abs _
      have hint_eq : ENNReal.ofReal
          (∫ ω, |(u (φ r)).1 (Sum.inl ω) - limit (Sum.inl ω)| ∂fairProd) =
          ∫⁻ ω, ‖(u (φ r)).1 (Sum.inl ω) - limit (Sum.inl ω)‖₊ ∂fairProd := by
        rw [hpt_enorm]
        exact ofReal_integral_eq_lintegral_ofReal hφr_lim_mem.1 (ae_of_all _ fun _ ↦ abs_nonneg _)
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), hint_eq, lintegral_congr_ae hlim_eq]
      exact hfatou.trans hlim_le
    have htail2 : Filter.limsup (tailScaled fun x ↦ |(u (φ r)).1 x - limit x|) atTop ≤ ε / 4 := by
      refine le_trans (Filter.limsup_le_of_le (tailScaled_isCoboundedUnder _) ?_) hr'.le
      refine eventually_atTop.mpr ⟨M r, fun m hm ↦ ?_⟩
      dsimp only [tailScaled]
      rw [max_eq_left (abs_nonneg _)]
      exact htel_inr r m hm
    exact (add_le_add hinl2 htail2).trans_eq (by ring)
  exact hexp_tri.trans_lt ((add_lt_add_of_lt_of_le hpart1 hpart2).trans (by linarith))

private lemma counterRV_mem (i : ℕ) : counterRV i ∈ counterExpectSpace.carrier := by
  have hint : Integrable (fun ω ↦ counterRV i (Sum.inl ω)) fairProd :=
    Integrable.of_bound (measurable_rad i).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact (abs_boolBit (ω i)).le)
  refine ⟨hint, ⟨1, fun m ↦ ?_⟩⟩
  have hm0 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  simp only [counterRV, abs_of_nonneg hm0]
  nlinarith

private lemma counterRV_expect_eq_fairProd {Y : CounterSample → ℝ}
    (hmem : Y ∈ counterExpectSpace.carrier) (B : ℝ) (hY : ∀ x, |Y x| ≤ B) :
    counterExpectSpace.expect ⟨Y, hmem⟩ = ∫ ω, Y (Sum.inl ω) ∂fairProd := by
  dsimp only [counterExpectSpace, counterExpect]
  rw [limsup_tailScaled_eq_zero_of_bounded B hY, add_zero]

private lemma counterRV_lowerMean (i : ℕ) :
    -counterExpectSpace.expect ⟨fun x ↦ -counterRV i x,
      counterExpectSpace.carrier.neg_mem (counterRV_mem i)⟩ = 0 := by
  dsimp only [counterExpectSpace, counterExpect]
  have hint : ∫ ω, -counterRV i (Sum.inl ω) ∂fairProd = 0 := by
    have hpt : (fun ω ↦ -counterRV i (Sum.inl ω)) =
        fun ω ↦ (fun x : Fin (i + 1) → Bool ↦ (-1 : ℝ) * boolBit (x ⟨i, Nat.lt_succ_self i⟩))
          (restrictFin (i + 1) ω) := by
      ext ω; simp only [counterRV, rad_apply, restrictFin_apply]; ring
    rw [hpt, integral_restrictFin_eq_fairFinSum (i + 1)
        (fun x : Fin (i + 1) → Bool ↦ (-1 : ℝ) * boolBit (x ⟨i, Nat.lt_succ_self i⟩)),
      fairFinSum_mul_const, fairFinSum_zero_coord, mul_zero]
  have htail : Filter.limsup (tailScaled fun x ↦ -counterRV i x) atTop = 0 := by
    have hzero : tailScaled (fun x ↦ -counterRV i x) = fun _ ↦ 0 := by
      ext m
      have hm_neg : -((m : ℝ) + 1) ≤ 0 := by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
      simp only [tailScaled, counterRV, max_eq_right hm_neg, zero_div]
    rw [hzero]
    exact limsup_const 0
  rw [hint, htail, add_zero, neg_zero]

private lemma counterRV_upperMean (i : ℕ) :
    counterExpectSpace.expect ⟨counterRV i, counterRV_mem i⟩ = 0 := by
  dsimp only [counterExpectSpace, counterExpect]
  have hint : ∫ ω, counterRV i (Sum.inl ω) ∂fairProd = 0 := by
    have hpt : (fun ω ↦ counterRV i (Sum.inl ω)) =
        fun ω ↦ (fun x : Fin (i + 1) → Bool ↦ boolBit (x ⟨i, Nat.lt_succ_self i⟩))
          (restrictFin (i + 1) ω) := rfl
    rw [hpt, integral_restrictFin_eq_fairFinSum (i + 1)
        (fun x : Fin (i + 1) → Bool ↦ boolBit (x ⟨i, Nat.lt_succ_self i⟩)),
      fairFinSum_zero_coord]
  have htail : Filter.limsup (tailScaled (counterRV i)) atTop = 0 := by
    have htend : Tendsto (tailScaled (counterRV i)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))
      refine h1.congr fun m ↦ ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      simp only [tailScaled, counterRV, max_eq_left hm_pos.le]
      field_simp [hm_pos.ne']
    exact htend.limsup_eq
  rw [hint, htail, add_zero]

private lemma counterRV_identicallyDistributed (i : ℕ) :
    IdenticallyDistributed counterExpectSpace (counterRV i) (counterRV 0) := by
  intro φ ⟨⟨B, hB⟩, _⟩ hmem_i hmem_0
  rw [counterRV_expect_eq_fairProd hmem_i B fun _ ↦ hB _,
    counterRV_expect_eq_fairProd hmem_0 B fun _ ↦ hB _]
  have h1 : (fun ω ↦ φ (counterRV i (Sum.inl ω))) =
      fun ω ↦ (fun x : Fin (i + 1) → Bool ↦ φ (boolBit (x ⟨i, Nat.lt_succ_self i⟩)))
        (restrictFin (i + 1) ω) := rfl
  have h2 : (fun ω ↦ φ (counterRV 0 (Sum.inl ω))) =
      fun ω ↦ (fun x : Fin 1 → Bool ↦ φ (boolBit (x ⟨0, Nat.lt_succ_self 0⟩)))
        (restrictFin 1 ω) := rfl
  rw [h1, h2,
    integral_restrictFin_eq_fairFinSum (i + 1)
      (fun x : Fin (i + 1) → Bool ↦ φ (boolBit (x ⟨i, Nat.lt_succ_self i⟩))),
    integral_restrictFin_eq_fairFinSum 1
      (fun x : Fin 1 → Bool ↦ φ (boolBit (x ⟨0, Nat.lt_succ_self 0⟩)))]
  have hsingle : ∀ (k : ℕ) (j : Fin k),
      fairFinSum k (fun x : Fin k → Bool ↦ φ (boolBit (x j))) =
        (1 / 2 : ℝ) * φ 1 + (1 / 2 : ℝ) * φ (-1) := fun k j ↦ by
    induction k with
    | zero => exact j.elim0
    | succ k ih =>
      rw [fairFinSum_succ]
      rcases Fin.lastCases
          (motive := fun m : Fin (k + 1) ↦ m = Fin.last k ∨ ∃ j' : Fin k, m = j'.castSucc)
          (Or.inl rfl) (fun j' ↦ Or.inr ⟨j', rfl⟩) j with rfl | ⟨j', rfl⟩
      · simp only [Fin.snoc_last]
        have hc1 : (fun _ : Fin k → Bool ↦ φ (boolBit true)) = fun _ ↦ φ 1 := rfl
        have hc0 : (fun _ : Fin k → Bool ↦ φ (boolBit false)) = fun _ ↦ φ (-1) := rfl
        rw [hc1, hc0, fairFinSum_const, fairFinSum_const]
      · have hsnoc1 : (fun x : Fin k → Bool ↦
            φ (boolBit (Fin.snoc (α := fun _ ↦ Bool) x true j'.castSucc))) =
            fun x ↦ φ (boolBit (x j')) := by ext x; simp only [Fin.snoc_castSucc]
        have hsnoc0 : (fun x : Fin k → Bool ↦
            φ (boolBit (Fin.snoc (α := fun _ ↦ Bool) x false j'.castSucc))) =
            fun x ↦ φ (boolBit (x j')) := by ext x; simp only [Fin.snoc_castSucc]
        rw [hsnoc1, hsnoc0, ih j']
        ring
  rw [hsingle, hsingle]

private lemma fairFinSum_last_coord (n : ℕ) (h : Bool → ℝ) :
    fairFinSum (n + 1) (fun y : Fin (n + 1) → Bool ↦ h (y (Fin.last n))) =
      fairFinSum 1 (fun b : Fin 1 → Bool ↦ h (b 0)) := by
  rw [fairFinSum_succ]
  have ht : (fun y : Fin n → Bool ↦ h (Fin.snoc (α := fun _ ↦ Bool) y true (Fin.last n))) =
      fun _ ↦ h true := by ext y; simp only [Fin.snoc_last]
  have hf : (fun y : Fin n → Bool ↦ h (Fin.snoc (α := fun _ ↦ Bool) y false (Fin.last n))) =
      fun _ ↦ h false := by ext y; simp only [Fin.snoc_last]
  rw [ht, hf, fairFinSum_const, fairFinSum_const]
  rw [fairFinSum_succ]
  have h0 : (0 : Fin 1) = Fin.last 0 := rfl
  have hst : ∀ x : Fin 0 → Bool, Fin.snoc (α := fun _ ↦ Bool) x true (0 : Fin 1) = true :=
    fun x ↦ by rw [h0, Fin.snoc_last]
  have hsf : ∀ x : Fin 0 → Bool, Fin.snoc (α := fun _ ↦ Bool) x false (0 : Fin 1) = false :=
    fun x ↦ by rw [h0, Fin.snoc_last]
  simp_rw [hst, hsf, fairFinSum_const]

private lemma counterRV_isSeqIndependent :
    IsSeqIndependent counterExpectSpace counterRV := by
  intro n _ φ hφ
  have hS := isSublinearExpectationSpace_counterExpectSpace
  obtain ⟨B, hB⟩ := hφ.1
  obtain ⟨L, hL0, hL⟩ := hφ.2
  have hSlice : ∀ x : Fin n → ℝ,
      (fun y ↦ φ (x, counterRV n y)) ∈ counterExpectSpace.carrier :=
    fun x ↦ hS.comp_one_mem (IsBoundedLipschitz.slice_right hφ x) (counterRV_mem n)
  have hJoint : (fun y ↦ φ (fun i : Fin n ↦ counterRV i.1 y, counterRV n y)) ∈
      counterExpectSpace.carrier := by
    let ψ : (Fin (n + 1) → ℝ) → ℝ :=
      fun v ↦ φ (fun i : Fin n ↦ v i.castSucc, v (Fin.last n))
    have hψ : IsBoundedLipschitz ψ := by
      refine ⟨⟨B, fun v ↦ hB _⟩, ⟨L, hL0, fun u v ↦ ?_⟩⟩
      refine (hL _ _).trans (mul_le_mul_of_nonneg_left ?_ hL0)
      rw [Prod.dist_eq, max_le_iff]
      refine ⟨(dist_pi_le_iff dist_nonneg).mpr fun i ↦ dist_le_pi_dist u v i.castSucc,
        dist_le_pi_dist u v (Fin.last n)⟩
    have heq : (fun y ↦ φ (fun i : Fin n ↦ counterRV i.1 y, counterRV n y)) =
        fun y ↦ ψ (fun i : Fin (n + 1) ↦ counterRV i.1 y) := by
      ext y; rfl
    rw [heq]
    exact hS.comp_mem hψ fun i ↦ counterRV_mem i.1
  have hIter_bl := hS.isBoundedLipschitz_iteratedSlice φ hφ (counterRV_mem n)
  have hIter : (fun y ↦ counterExpectSpace.expect
      ⟨fun y' ↦ φ (fun i : Fin n ↦ counterRV i.1 y, counterRV n y'),
        hS.comp_one_mem (IsBoundedLipschitz.slice_right hφ _) (counterRV_mem n)⟩) ∈
      counterExpectSpace.carrier :=
    hS.comp_mem hIter_bl fun i : Fin n ↦ counterRV_mem i.1
  refine ⟨hSlice, hJoint, hIter, ?_⟩
  let G : (Fin (n + 1) → Bool) → ℝ := fun x ↦
    φ (fun i : Fin n ↦ boolBit (x i.castSucc), boolBit (x (Fin.last n)))
  have hleft : counterExpectSpace.expect
      ⟨fun y ↦ φ (fun i : Fin n ↦ counterRV i.1 y, counterRV n y), hJoint⟩ =
      fairFinSum (n + 1) G := by
    rw [counterRV_expect_eq_fairProd hJoint B fun _ ↦ hB _]
    have hpt : (fun ω ↦ φ (fun i : Fin n ↦ counterRV i.1 (Sum.inl ω),
        counterRV n (Sum.inl ω))) = fun ω ↦ G (restrictFin (n + 1) ω) := rfl
    rw [hpt, integral_restrictFin_eq_fairFinSum (n + 1) G]
  have hslice_eq : ∀ x : Fin n → Bool,
      counterExpectSpace.expect
        ⟨fun y' ↦ φ (fun i : Fin n ↦ boolBit (x i), counterRV n y'),
          hSlice (fun i : Fin n ↦ boolBit (x i))⟩ =
        fairFinSum 1 (fun b : Fin 1 → Bool ↦ G (Fin.snoc (α := fun _ ↦ Bool) x (b 0))) :=
    fun x ↦ by
      rw [counterRV_expect_eq_fairProd (hSlice (fun i : Fin n ↦ boolBit (x i))) B fun _ ↦ hB _]
      have hpt : (fun ω' ↦ φ (fun i : Fin n ↦ boolBit (x i), counterRV n (Sum.inl ω'))) =
          fun ω' ↦ (fun y : Fin (n + 1) → Bool ↦
            G (Fin.snoc (α := fun _ ↦ Bool) x (y (Fin.last n))))
            (restrictFin (n + 1) ω') := by
        ext ω'
        simp only [counterRV, rad_apply, restrictFin_apply, Fin.val_last]
        dsimp only [G]
        congr 1
        ext i
        · simp only [Fin.snoc_castSucc]
        · simp only [Fin.snoc_last]
      rw [hpt, integral_restrictFin_eq_fairFinSum (n + 1)
        (fun y : Fin (n + 1) → Bool ↦ G (Fin.snoc (α := fun _ ↦ Bool) x (y (Fin.last n)))),
        fairFinSum_last_coord n (fun b ↦ G (Fin.snoc (α := fun _ ↦ Bool) x b))]
  have hright : counterExpectSpace.expect ⟨fun y ↦ counterExpectSpace.expect
        ⟨fun y' ↦ φ (fun i : Fin n ↦ counterRV i.1 y, counterRV n y'),
          hS.comp_one_mem (IsBoundedLipschitz.slice_right hφ _) (counterRV_mem n)⟩, hIter⟩ =
      fairFinSum (n + 1) G := by
    obtain ⟨B₂, hB₂⟩ := hIter_bl.1
    rw [counterRV_expect_eq_fairProd hIter B₂ fun y ↦ hB₂ _]
    have hpt : (fun ω ↦ counterExpectSpace.expect
        ⟨fun y' ↦ φ (fun i : Fin n ↦ counterRV i.1 (Sum.inl ω), counterRV n y'),
          hS.comp_one_mem (IsBoundedLipschitz.slice_right hφ _) (counterRV_mem n)⟩) =
        fun ω ↦ (fun x : Fin n → Bool ↦
          fairFinSum 1 (fun b : Fin 1 → Bool ↦ G (Fin.snoc (α := fun _ ↦ Bool) x (b 0))))
          (restrictFin n ω) := by
      ext ω
      exact hslice_eq (restrictFin n ω)
    rw [hpt, integral_restrictFin_eq_fairFinSum n (fun x : Fin n → Bool ↦
        fairFinSum 1 (fun b : Fin 1 → Bool ↦ G (Fin.snoc (α := fun _ ↦ Bool) x (b 0)))),
      fairFinSum_snoc_marginal]
  exact hleft.trans hright.symm

private lemma counterRV_sq_mem (i : ℕ) :
    (fun x ↦ |counterRV i x| ^ (2 : ℝ)) ∈ counterExpectSpace.carrier := by
  have hint : Integrable (fun ω ↦ |counterRV i (Sum.inl ω)| ^ (2 : ℝ)) fairProd := by
    have hpt : (fun ω ↦ |counterRV i (Sum.inl ω)| ^ (2 : ℝ)) = fun _ ↦ (1 : ℝ) := by
      ext ω; simp only [counterRV, Real.rpow_two, sq_abs]; exact rad_sq i ω
    rw [hpt]
    exact integrable_const 1
  refine ⟨hint, ⟨1, fun m ↦ ?_⟩⟩
  simp only [counterRV, Real.rpow_two, sq_abs, abs_of_nonneg (sq_nonneg ((m : ℝ) + 1)),
    one_mul, le_rfl]

private lemma isBoundedLipschitz_clampSq0 (N : ℕ) :
    IsBoundedLipschitz (fun x : Fin 1 → ℝ ↦ (clampR N (x 0)) ^ 2) := by
  refine ⟨⟨(N : ℝ) ^ 2, fun x ↦ ?_⟩,
      ⟨2 * (N : ℝ), by positivity, fun x y ↦ ?_⟩⟩
  · rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr ((abs_clampR_le (Nat.cast_nonneg N) (x 0)).trans (le_abs_self _))
  · have hlip := abs_clampR_sub_clampR_le (N : ℝ) (x 0) (y 0)
    have ha := abs_clampR_le (Nat.cast_nonneg N) (x 0)
    have hb := abs_clampR_le (Nat.cast_nonneg N) (y 0)
    have hdiff : (clampR N (x 0)) ^ 2 - (clampR N (y 0)) ^ 2 =
        (clampR N (x 0) + clampR N (y 0)) * (clampR N (x 0) - clampR N (y 0)) := by
      ring
    dsimp only
    rw [hdiff, abs_mul]
    have hsum : |clampR N (x 0) + clampR N (y 0)| ≤ 2 * (N : ℝ) :=
      (abs_add_le _ _).trans (by linarith)
    have hxy : |x 0 - y 0| ≤ dist x y := by
      rw [← Real.dist_eq]
      exact dist_le_pi_dist x y 0
    calc |clampR N (x 0) + clampR N (y 0)| * |clampR N (x 0) - clampR N (y 0)|
        ≤ (2 * (N : ℝ)) * |x 0 - y 0| :=
          mul_le_mul hsum hlip (abs_nonneg _) (by positivity)
      _ ≤ (2 * (N : ℝ)) * dist x y :=
          mul_le_mul_of_nonneg_left hxy (by positivity)

private lemma counterRV_credalUpperVariance :
    credalUpperVariance counterExpectSpace (counterRV 0) = 1 := by
  have hS := isSublinearExpectationSpace_counterExpectSpace
  have h_ub : ∀ v ∈ (fun P : ProbabilityMeasure (Fin 1 → ℝ) ↦
      ∫ x : Fin 1 → ℝ, (x 0 - ∫ y : Fin 1 → ℝ, y 0 ∂(P : Measure (Fin 1 → ℝ))) ^ 2
        ∂(P : Measure (Fin 1 → ℝ))) '' credalSet counterExpectSpace (fun _ : Fin 1 ↦ counterRV 0),
      v ≤ 1 := by
    rintro _ ⟨P, hP, rfl⟩
    let ν : Measure (Fin 1 → ℝ) := (P : Measure (Fin 1 → ℝ))
    have hP_rpow : Integrable (fun x : Fin 1 → ℝ ↦ |x 0| ^ (2 : ℝ)) ν :=
      (integrable_abs_coordRV_rpow_of_mem_credalSet hS (X := fun _ : Fin 1 ↦ counterRV 0)
        (fun _ ↦ counterRV_mem 0) hP 0 (by norm_num) (counterRV_sq_mem 0)).1
    have hP_int : Integrable (fun x : Fin 1 → ℝ ↦ x 0) ν :=
      (integrable_and_integral_le_of_isLipschitz hS (X := fun _ : Fin 1 ↦ counterRV 0)
        (fun _ ↦ counterRV_mem 0) hP (by norm_num : (1 : ℝ) < 2) (fun _ ↦ counterRV_sq_mem 0)
        ⟨1, zero_le_one, fun x y ↦ by rw [one_mul]; exact dist_le_pi_dist x y 0⟩
        (counterRV_mem 0)).1
    have hbound_int : Integrable (fun x : Fin 1 → ℝ ↦ (x 0) ^ 2) ν := by
      have heq : (fun x : Fin 1 → ℝ ↦ (x 0) ^ 2) = fun x : Fin 1 → ℝ ↦ |x 0| ^ (2 : ℝ) := by
        ext x; rw [Real.rpow_two, sq_abs]
      exact heq ▸ hP_rpow
    let F : ℕ → (Fin 1 → ℝ) → ℝ := fun N x ↦ (clampR N (x 0)) ^ 2
    have hF_meas : ∀ N, AEStronglyMeasurable (F N) ν :=
      fun N ↦ (isBoundedLipschitz_clampSq0 N).continuous.aestronglyMeasurable
    have hF_bound : ∀ N, ∀ᵐ x ∂ν, ‖F N x‖ ≤ (x 0) ^ 2 := fun N ↦
      ae_of_all ν fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        rcases le_or_gt |x 0| (N : ℝ) with hx | hx
        · rw [clampR_eq_self hx]
        · exact sq_le_sq.mpr ((abs_clampR_le (Nat.cast_nonneg N) (x 0)).trans hx.le)
    have hF_lim : ∀ᵐ x ∂ν, Tendsto (fun N ↦ F N x) atTop (𝓝 ((x 0) ^ 2)) :=
      ae_of_all ν fun x ↦ by
        obtain ⟨N, hN⟩ := exists_nat_ge |x 0|
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
        have hk' : |x 0| ≤ (k : ℝ) := hN.trans (Nat.cast_le.mpr hk)
        dsimp only [F]
        rw [clampR_eq_self hk']
    have htend := tendsto_integral_of_dominated_convergence (fun x : Fin 1 → ℝ ↦ (x 0) ^ 2)
      hF_meas hbound_int hF_bound hF_lim
    have hN_le : ∀ N : ℕ, ∫ x : Fin 1 → ℝ, F N x ∂ν ≤ 1 := fun N ↦ by
      have hbl := isBoundedLipschitz_clampSq0 N
      have hmem : (fun y ↦ F N (fun _ : Fin 1 ↦ counterRV 0 y)) ∈ counterExpectSpace.carrier :=
        hS.comp_mem hbl (fun _ ↦ counterRV_mem 0)
      have hcred := integral_le_of_mem_credalSet hS (X := fun _ : Fin 1 ↦ counterRV 0)
        (fun _ ↦ counterRV_mem 0) hP hbl
      have hexp_eq : counterExpectSpace.expect
          ⟨fun y ↦ F N (fun _ : Fin 1 ↦ counterRV 0 y), hmem⟩ =
          ∫ ω, (clampR N (rad 0 ω)) ^ 2 ∂fairProd := by
        refine counterRV_expect_eq_fairProd hmem ((N : ℝ) ^ 2) fun y ↦ ?_
        rw [abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr ((abs_clampR_le (Nat.cast_nonneg N) _).trans (le_abs_self _))
      have hint_rad : ∫ ω, (clampR N (rad 0 ω)) ^ 2 ∂fairProd ≤ 1 := by
        have hint1 : Integrable (fun ω ↦ (clampR N (rad 0 ω)) ^ 2) fairProd := by
          refine Integrable.of_bound ?_ ((N : ℝ) ^ 2) (ae_of_all _ fun ω ↦ ?_)
          · exact ((hbl.continuous.comp (continuous_pi fun _ ↦ continuous_id)).measurable.comp
              (measurable_rad 0)).aestronglyMeasurable
          · rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact sq_le_sq.mpr ((abs_clampR_le (Nat.cast_nonneg N) _).trans (le_abs_self _))
        have hpt : ∀ ω, (clampR N (rad 0 ω)) ^ 2 ≤ (1 : ℝ) := fun ω ↦ by
          rw [← rad_sq 0 ω]
          rcases le_or_gt |rad 0 ω| (N : ℝ) with hω | hω
          · rw [clampR_eq_self hω]
          · exact sq_le_sq.mpr ((abs_clampR_le (Nat.cast_nonneg N) (rad 0 ω)).trans hω.le)
        exact (integral_mono hint1 (integrable_const 1) hpt).trans_eq (by simp)
      exact hcred.trans (hexp_eq.le.trans hint_rad)
    have hsq_le : ∫ x : Fin 1 → ℝ, (x 0) ^ 2 ∂ν ≤ 1 :=
      le_of_tendsto htend (Eventually.of_forall hN_le)
    set m : ℝ := ∫ y : Fin 1 → ℝ, y 0 ∂ν
    change ∫ x : Fin 1 → ℝ, (x 0 - m) ^ 2 ∂ν ≤ 1
    have exp_eq : (fun x : Fin 1 → ℝ ↦ (x 0 - m) ^ 2) =
        fun x : Fin 1 → ℝ ↦ ((x 0) ^ 2 - 2 * m * x 0) + m ^ 2 := by
      ext x; ring
    have hint_sub : Integrable (fun x : Fin 1 → ℝ ↦ (x 0) ^ 2 - 2 * m * x 0) ν :=
      hbound_int.sub (hP_int.const_mul (2 * m))
    rw [exp_eq, MeasureTheory.integral_add hint_sub (integrable_const (m ^ 2)),
      MeasureTheory.integral_sub hbound_int (hP_int.const_mul (2 * m)),
      integral_const_mul, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
      ENNReal.toReal_one, one_mul]
    have hm_eq : ∫ x : Fin 1 → ℝ, x 0 ∂ν = m := rfl
    rw [hm_eq]
    linarith [sq_nonneg m]
  let f : (ℕ → Bool) → (Fin 1 → ℝ) := fun ω _ ↦ rad 0 ω
  have hf_meas : Measurable f := measurable_pi_iff.mpr fun _ ↦ measurable_rad 0
  let P₀Prob : ProbabilityMeasure (ℕ → Bool) := ⟨fairProd, inferInstance⟩
  let Pstar : ProbabilityMeasure (Fin 1 → ℝ) := P₀Prob.map f
  have hPstar_mem : Pstar ∈ credalSet counterExpectSpace (fun _ : Fin 1 ↦ counterRV 0) := by
    intro φ hφ hmem
    obtain ⟨⟨B, hB⟩, hLip⟩ := hφ
    rw [MeasureTheory.ProbabilityMeasure.toMeasure_map,
      show (P₀Prob : Measure (ℕ → Bool)) = fairProd from rfl,
      MeasureTheory.integral_map hf_meas.aemeasurable
        (IsBoundedLipschitz.continuous ⟨⟨B, hB⟩, hLip⟩).aestronglyMeasurable,
      counterRV_expect_eq_fairProd hmem B fun y ↦ hB (fun _ ↦ counterRV 0 y)]
    rfl
  have hmean0 : ∫ x : Fin 1 → ℝ, x 0 ∂(Pstar : Measure (Fin 1 → ℝ)) = 0 := by
    rw [MeasureTheory.ProbabilityMeasure.toMeasure_map,
      show (P₀Prob : Measure (ℕ → Bool)) = fairProd from rfl,
      MeasureTheory.integral_map hf_meas.aemeasurable (measurable_pi_apply 0).aestronglyMeasurable]
    have hpt : (fun ω ↦ f ω 0) =
        fun ω ↦ (fun x : Fin 1 → Bool ↦ boolBit (x 0)) (restrictFin 1 ω) := rfl
    rw [hpt, integral_restrictFin_eq_fairFinSum 1 (fun x : Fin 1 → Bool ↦ boolBit (x 0)),
      fairFinSum_zero_coord]
  have hvar1 : ∫ x : Fin 1 → ℝ, (x 0 - ∫ y : Fin 1 → ℝ, y 0 ∂(Pstar : Measure (Fin 1 → ℝ))) ^ 2
      ∂(Pstar : Measure (Fin 1 → ℝ)) = 1 := by
    rw [hmean0]
    have hmeas_sq : AEStronglyMeasurable (fun x : Fin 1 → ℝ ↦ (x 0 - 0) ^ 2)
        (Measure.map f fairProd) :=
      ((measurable_pi_apply 0).sub_const 0 |>.pow_const 2).aestronglyMeasurable
    rw [MeasureTheory.ProbabilityMeasure.toMeasure_map,
      show (P₀Prob : Measure (ℕ → Bool)) = fairProd from rfl,
      MeasureTheory.integral_map hf_meas.aemeasurable hmeas_sq]
    have hpt : (fun ω ↦ (f ω 0 - 0) ^ 2) = fun ω ↦ (1 : ℝ) := by
      ext ω; rw [sub_zero]; exact rad_sq 0 ω
    rw [hpt, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
      ENNReal.toReal_one, one_mul]
  have h_lb : (1 : ℝ) ∈ (fun P : ProbabilityMeasure (Fin 1 → ℝ) ↦
      ∫ x : Fin 1 → ℝ, (x 0 - ∫ y : Fin 1 → ℝ, y 0 ∂(P : Measure (Fin 1 → ℝ))) ^ 2
        ∂(P : Measure (Fin 1 → ℝ))) '' credalSet counterExpectSpace (fun _ : Fin 1 ↦ counterRV 0) :=
    ⟨Pstar, hPstar_mem, hvar1⟩
  rw [credalUpperVariance_def]
  exact le_antisymm (csSup_le ⟨1, h_lb⟩ h_ub) (le_csSup ⟨1, h_ub⟩ h_lb)

private lemma intervalDist_zero_zero_sq (t : ℝ) : (intervalDist 0 0 t) ^ 2 = t ^ 2 := by
  rw [intervalDist_def, Set.Icc_self, Metric.infDist_singleton, Real.dist_eq, sub_zero, sq_abs]

private lemma counterRV_intervalDist_sq_gt {n : ℕ} (hn : 1 ≤ n) :
    ∃ hmem : (fun x ↦ (intervalDist 0 0
        ((∑ i ∈ Finset.range n, counterRV i x) / (n : ℝ))) ^ 2) ∈ counterExpectSpace.carrier,
      credalUpperVariance counterExpectSpace (counterRV 0) / (n : ℝ) <
        counterExpectSpace.expect ⟨fun x ↦ (intervalDist 0 0
            ((∑ i ∈ Finset.range n, counterRV i x) / (n : ℝ))) ^ 2, hmem⟩ := by
  let Y : CounterSample → ℝ := fun x ↦
    (intervalDist 0 0 ((∑ i ∈ Finset.range n, counterRV i x) / (n : ℝ))) ^ 2
  have hY_eq : ∀ x, Y x = ((∑ i ∈ Finset.range n, counterRV i x) / (n : ℝ)) ^ 2 := fun x ↦
    intervalDist_zero_zero_sq _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hint_inl : Integrable (Y ∘ Sum.inl) fairProd := by
    have hpt : (Y ∘ Sum.inl) =
        fun ω ↦ ((∑ i : Fin n, boolBit (restrictFin n ω i)) / (n : ℝ)) ^ 2 := by
      ext ω
      simp only [Function.comp_apply, hY_eq, counterRV, rad_apply, restrictFin_apply]
      rw [← Fin.sum_univ_eq_sum_range]
    rw [hpt]
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω ↦ ?_)
    · have hmeas : Measurable (fun ω : ℕ → Bool ↦
          ((∑ i : Fin n, boolBit (restrictFin n ω i)) / (n : ℝ)) ^ 2) :=
        ((Finset.measurable_sum Finset.univ fun i _ ↦
          (measurable_of_countable boolBit).comp ((measurable_pi_apply i).comp
            (measurable_restrictFin n))).div_const (n : ℝ)).pow_const 2
      exact hmeas.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _), div_pow, div_le_one (sq_pos_of_pos hn_pos)]
      have habs : |∑ i : Fin n, boolBit (restrictFin n ω i)| ≤ (n : ℝ) := by
        calc |∑ i : Fin n, boolBit (restrictFin n ω i)|
            ≤ ∑ i : Fin n, |boolBit (restrictFin n ω i)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ _i : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ abs_boolBit _
          _ = (n : ℝ) := by simp
      calc (∑ i : Fin n, boolBit (restrictFin n ω i)) ^ 2
          = |∑ i : Fin n, boolBit (restrictFin n ω i)| ^ 2 := (sq_abs _).symm
        _ ≤ (n : ℝ) ^ 2 := sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hn_pos]; exact habs)
  have hY_inr : ∀ m : ℕ, Y (Sum.inr m) = ((m : ℝ) + 1) ^ 2 := fun m ↦ by
    rw [hY_eq]
    have hsum : ∑ i ∈ Finset.range n, counterRV i (Sum.inr m) = (n : ℝ) * ((m : ℝ) + 1) := by
      simp [counterRV]; ring
    rw [hsum, mul_div_cancel_left₀ _ hn_pos.ne']
  have htail_Y : hasTailBound Y := ⟨1, fun m ↦ by
    rw [hY_inr m, abs_of_nonneg (sq_nonneg _), one_mul]⟩
  have hmem : Y ∈ counterExpectSpace.carrier := ⟨hint_inl, htail_Y⟩
  refine ⟨hmem, ?_⟩
  have hint_val : ∫ ω, Y (Sum.inl ω) ∂fairProd = 1 / (n : ℝ) := by
    have hpt : (fun ω ↦ Y (Sum.inl ω)) =
        fun ω ↦ (fun x : Fin n → Bool ↦ ((∑ i : Fin n, boolBit (x i)) / (n : ℝ)) ^ 2)
          (restrictFin n ω) := by
      ext ω
      simp only [hY_eq, counterRV, rad_apply, restrictFin_apply]
      rw [← Fin.sum_univ_eq_sum_range]
    rw [hpt, integral_restrictFin_eq_fairFinSum n
      (fun x : Fin n → Bool ↦ ((∑ i : Fin n, boolBit (x i)) / (n : ℝ)) ^ 2),
      fairFinSum_avg_sq hn]
  have htail_val : Filter.limsup (tailScaled Y) atTop = 1 := by
    have hconst1 : tailScaled Y = fun _ ↦ (1 : ℝ) := by
      ext m
      have hm_pos : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
      simp only [tailScaled, hY_inr m, max_eq_left hm_pos.le, div_self hm_pos.ne']
    rw [hconst1]
    exact limsup_const 1
  have hexp_val : counterExpectSpace.expect ⟨Y, hmem⟩ = 1 / (n : ℝ) + 1 := by
    change (∫ ω, Y (Sum.inl ω) ∂fairProd) + Filter.limsup (tailScaled Y) atTop = 1 / (n : ℝ) + 1
    rw [hint_val, htail_val]
  rw [hexp_val, counterRV_credalUpperVariance]
  linarith

/-- **Counterexample to Unrepaired Remark 3.1**: Without quadratic uniform
integrability, there exists a complete sublinear expectation space `(Ω, ℋ, 𝔼̂)` and an i.i.d.
sequence `{X_i}` with `𝔼̂[|X_0|^2] < ∞` (`|X_i|^2 ∈ ℋ`) and `μ_lo = μ_hi = 0` such that
`𝔼̂[d_{[μ_lo, μ_hi]}^2(S_n / n)] > σ̄^2 / n` for every `n ≥ 1`. -/
theorem exists_counterexample_remark_r1 :
    ∃ (Ω : Type) (S : SublinearExpectationSpace Ω) (X : ℕ → Ω → ℝ) (μLo μHi : ℝ),
      IsSublinearExpectationSpace S ∧
      (∀ i, X i ∈ S.carrier) ∧
      (∀ i, (fun ω ↦ |X i ω| ^ (2 : ℝ)) ∈ S.carrier) ∧
      IsComplete S ∧
      IsSeqIndependent S X ∧
      (∀ i, IdenticallyDistributed S (X i) (X 0)) ∧
      (∀ hX0 : X 0 ∈ S.carrier,
        -S.expect ⟨fun ω ↦ -X 0 ω, S.carrier.neg_mem hX0⟩ = μLo ∧
        S.expect ⟨X 0, hX0⟩ = μHi) ∧
      credalUpperVariance S (X 0) = 1 ∧
      ∀ {n : ℕ}, 1 ≤ n →
        ∃ hmem : (fun ω ↦ (intervalDist μLo μHi
            ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))) ^ 2) ∈ S.carrier,
          credalUpperVariance S (X 0) / (n : ℝ) <
            S.expect ⟨fun ω ↦ (intervalDist μLo μHi
                ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))) ^ 2, hmem⟩ :=
  ⟨CounterSample, counterExpectSpace, counterRV, 0, 0,
    isSublinearExpectationSpace_counterExpectSpace, counterRV_mem, counterRV_sq_mem,
    isComplete_counterExpectSpace, counterRV_isSeqIndependent, counterRV_identicallyDistributed,
    fun _ ↦ ⟨counterRV_lowerMean 0, counterRV_upperMean 0⟩, counterRV_credalUpperVariance,
    fun hn ↦ counterRV_intervalDist_sq_gt hn⟩

end CounterexampleRemark31

end Papers.arxiv_2107_02465
