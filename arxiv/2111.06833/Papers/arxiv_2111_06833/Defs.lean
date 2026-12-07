module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiyao Luo, Yilei Wang, Ke Yi, "Frequency
   Estimation in the Shuffle Model with (Almost) a Single Message", arXiv:2111.06833v1,
   https://arxiv.org/abs/2111.06833v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import CslibFrontier.Probability.Product
public import Mathlib.Data.Multiset.Fintype
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Frequency Estimation in the Shuffle Model

This module defines the frequency estimation task, `(α, β)`-accuracy, and the multi-message
shuffle model from Section 1 of Qiyao Luo, Yilei Wang, and Ke Yi,
*Frequency Estimation in the Shuffle Model with (Almost) a Single Message* (`arXiv:2111.06833v1`),
reusing `Cslib.Privacy.DifferentiallyPrivate` and `Cslib.Privacy.HammingAdjacent`.

It also provides shared discrete probability helpers connecting general `Multiset`-valued
shuffling to finite `Cslib.Probability.PMF.pi` product distributions, the privacy-loss-tail
sufficient condition for `(ε, δ)`-differential privacy, and the two-regime strict Chernoff tail
bound used in Lemmas 2.3 and 2.6.

## Main definitions

* `Papers.arxiv_2111_06833.trueFreq`: exact frequency of element `j` in dataset `D`.
* `Papers.arxiv_2111_06833.IsAccurate`: `(α, β)`-accuracy for frequency estimation protocols.
* `Papers.arxiv_2111_06833.tuplePMF`: independent product distribution on `Fin n → α`.
* `Papers.arxiv_2111_06833.shuffleMechanism`: multi-message shuffle mechanism `⨄_i R(x_i)`.
* `Papers.arxiv_2111_06833.optionalUniformPMF`: Bernoulli(`p`) draw of a uniform element.

## Main results

* `Papers.arxiv_2111_06833.differentiallyPrivate_of_privacyLoss_tail`: privacy-loss tail bound
  implies `(ε, δ)`-differential privacy.
* `Papers.arxiv_2111_06833.pi_sum_abs_sub_mean_gt_max_lt`: two-regime strict Chernoff bound
  used for accuracy of `P^FE0` and `P^FE1`.
-/

open scoped ENNReal BigOperators

public section

namespace Papers.arxiv_2111_06833

/-! ### Frequency estimation and shuffle-model definitions -/

/-- Exact frequency `∑_{i=1}^n 1[x_i = j]` of element `j` in dataset `D : Fin n → Fin B`. -/
def trueFreq {n B : ℕ} (D : Fin n → Fin B) (j : Fin B) : ℕ :=
  (Finset.univ.filter fun i ↦ D i = j).card

/-- Card-of-filter characterization of `trueFreq`. -/
theorem trueFreq_eq_card_filter {n B : ℕ} (D : Fin n → Fin B) (j : Fin B) :
    trueFreq D j = (Finset.univ.filter fun i ↦ D i = j).card := by
  rfl

/-- Every element's frequency is at most the number of users `n`. -/
theorem trueFreq_le {n B : ℕ} (D : Fin n → Fin B) (j : Fin B) : trueFreq D j ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

/-- A randomized frequency estimation protocol `P : [B]^n → PMF (ℝ^B)` is `(α, β)`-accurate if for
every dataset `D`, the maximum estimation error across all `j ∈ [B]` exceeds `α` with probability
strictly less than `β`. -/
def IsAccurate {n B : ℕ} (P : (Fin n → Fin B) → PMF (Fin B → ℝ)) (α β : ℝ) : Prop :=
  ∀ D : Fin n → Fin B,
    ((P D).toOuterMeasure {est | ∃ j : Fin B, α < |est j - (trueFreq D j : ℝ)|}).toReal < β

/-- Pointwise characterization of `(α, β)`-accuracy. -/
theorem isAccurate_iff {n B : ℕ} {P : (Fin n → Fin B) → PMF (Fin B → ℝ)} {α β : ℝ} :
    IsAccurate P α β ↔
      ∀ D : Fin n → Fin B,
        ((P D).toOuterMeasure
          {est | ∃ j : Fin B, α < |est j - (trueFreq D j : ℝ)|}).toReal < β :=
  Iff.rfl

/-- Monotonicity of `(α, β)`-accuracy in the error tolerance `α` and failure probability `β`. -/
theorem isAccurate_mono {n B : ℕ} {P : (Fin n → Fin B) → PMF (Fin B → ℝ)}
    {α α' β β' : ℝ} (h : IsAccurate P α β) (hα : α ≤ α') (hβ : β ≤ β') :
    IsAccurate P α' β' := fun D ↦ by
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le (h D) hβ)
  exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun est ⟨j, hj⟩ ↦ ⟨j, lt_of_le_of_lt hα hj⟩)

/-- Independent tuple distribution on `Fin n → α` without requiring `Finite α`. -/
noncomputable def tuplePMF {α : Type*} : {n : ℕ} → (Fin n → PMF α) → PMF (Fin n → α)
  | 0, _ => PMF.pure Fin.elim0
  | _ + 1, p => (p 0).bind fun a ↦ (tuplePMF fun i ↦ p i.succ).map (Fin.cons a)

/-- Multi-message shuffle mechanism `M(D) = ⨄_{i=1}^n R(x_i)` induced by a local randomizer
`R : X → PMF (Multiset M)` (Section 1.2, `main.tex:130`). -/
noncomputable def shuffleMechanism {n : ℕ} {X M : Type*}
    (R : X → PMF (Multiset M)) (D : Fin n → X) : PMF (Multiset M) :=
  (tuplePMF fun i ↦ R (D i)).map fun T ↦ ∑ i : Fin n, T i

/-- Optional uniform sample from a nonempty finite type `α`: returns `some x` with `x` uniform on
`α` with probability `p`, and `none` with probability `1 - p`. -/
noncomputable def optionalUniformPMF (α : Type*) [Fintype α] [Nonempty α]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Option α) :=
  PMF.ofFintype
    (fun o ↦ match o with
      | none => ENNReal.ofReal (1 - p)
      | some _ => ENNReal.ofReal p * (Fintype.card α : ℝ≥0∞)⁻¹)
    (by
      rw [Fintype.sum_option, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_left_comm, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _), mul_one,
        ← ENNReal.ofReal_add (by linarith) hp0, sub_add_cancel, ENNReal.ofReal_one])

/-- Convert an optional element to a multiset of size `0` or `1`. -/
def optionToMultiset {α : Type*} : Option α → Multiset α
  | none => 0
  | some x => {x}

@[simp] theorem optionToMultiset_none {α : Type*} :
    optionToMultiset (none : Option α) = 0 := by rfl

@[simp] theorem optionToMultiset_some {α : Type*} (x : α) :
    optionToMultiset (some x) = {x} := by rfl

/-! ### Basic properties of `tuplePMF`, `shuffleMechanism`, and `optionalUniformPMF` -/

/-- On a finite type, `tuplePMF` coincides with `Cslib.Probability.PMF.pi`. -/
theorem tuplePMF_eq_pi {α : Type*} [Finite α] :
    ∀ {n : ℕ} (p : Fin n → PMF α), tuplePMF p = Cslib.Probability.PMF.pi p
  | 0, p => by
    ext f
    have hf : f = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    subst hf
    simp [tuplePMF, Cslib.Probability.PMF.pi_apply]
  | n + 1, p => by
    rw [tuplePMF, tuplePMF_eq_pi (fun i ↦ p i.succ)]
    exact (Cslib.Probability.PMF.pi_fin_succ_dep p).symm

/-- Mapping each coordinate commutes with `tuplePMF`. -/
theorem tuplePMF_map {α β : Type*} :
    ∀ {n : ℕ} (p : Fin n → PMF α) (f : Fin n → α → β),
      tuplePMF (fun i ↦ (p i).map (f i)) = (tuplePMF p).map fun ω i ↦ f i (ω i)
  | 0, p, f => by
    simp only [tuplePMF, PMF.map, PMF.pure_bind, Function.comp_def]
    congr 1
    exact funext fun i ↦ Fin.elim0 i
  | n + 1, p, f => by
    simp only [tuplePMF, PMF.bind_map, PMF.map_bind, PMF.map_comp,
      tuplePMF_map (fun i ↦ p i.succ) (fun i ↦ f i.succ)]
    congr 1
    funext a
    simp only [Function.comp_def]
    congr 1
    funext ω
    funext i
    refine Fin.cases ?_ ?_ i <;> simp

/-- Bridge from `shuffleMechanism` to a finite `Cslib.Probability.PMF.pi` product when each user's
local randomizer pushes forward a finite randomness space. -/
theorem shuffleMechanism_of_map {n : ℕ} {X M Raw : Type*} [Finite Raw]
    (raw : X → PMF Raw) (toM : X → Raw → Multiset M) (D : Fin n → X) :
    shuffleMechanism (fun x ↦ (raw x).map (toM x)) D =
      (Cslib.Probability.PMF.pi fun i ↦ raw (D i)).map fun ω ↦ ∑ i : Fin n, toM (D i) (ω i) := by
  rw [shuffleMechanism, tuplePMF_map (fun i ↦ raw (D i)) (fun i ↦ toM (D i)),
    tuplePMF_eq_pi, PMF.map_comp]
  rfl

/-- Probability mass of `none` under `optionalUniformPMF`. -/
@[simp] theorem optionalUniformPMF_none {α : Type*} [Fintype α] [Nonempty α]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    optionalUniformPMF α p hp0 hp1 none = ENNReal.ofReal (1 - p) := by
  rfl

/-- Probability mass of `some x` under `optionalUniformPMF`. -/
@[simp] theorem optionalUniformPMF_some {α : Type*} [Fintype α] [Nonempty α]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : α) :
    optionalUniformPMF α p hp0 hp1 (some x) =
      ENNReal.ofReal p * (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rfl

/-- Real-valued probability mass of `some x` under `optionalUniformPMF`. -/
theorem optionalUniformPMF_some_toReal {α : Type*} [Fintype α] [Nonempty α]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : α) :
    (optionalUniformPMF α p hp0 hp1 (some x)).toReal = p / Fintype.card α := by
  rw [optionalUniformPMF_some, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Real-valued probability mass of `none` under `optionalUniformPMF`. -/
theorem optionalUniformPMF_none_toReal {α : Type*} [Fintype α] [Nonempty α]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (optionalUniformPMF α p hp0 hp1 none).toReal = 1 - p := by
  rw [optionalUniformPMF_none, ENNReal.toReal_ofReal (by linarith)]

/-- Expectation of an indicator on `Option α` under `optionalUniformPMF`: if `f none = 0`, the
expectation is `p * (∑ a, f (some a)) / card α`. -/
theorem sum_optionalUniformPMF_toReal_mul {α : Type*} [Fintype α] [Nonempty α]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Option α → ℝ) (h0 : f none = 0) :
    ∑ o : Option α, (optionalUniformPMF α p hp0 hp1 o).toReal * f o =
      p * (∑ a : α, f (some a)) / Fintype.card α := by
  rw [Fintype.sum_option, h0, mul_zero, zero_add]
  simp_rw [optionalUniformPMF_some_toReal, div_eq_mul_inv, mul_assoc, ← Finset.mul_sum]
  ring

/-! ### Privacy-loss tail criterion for `(ε, δ)`-differential privacy -/

/-- The privacy-loss tail condition `Pr_{y ∼ M x}[e^ε · M y < M x] ≤ δ` implies
`(ε, δ)`-differential privacy (`main.tex:123-125`, `185-188`). -/
theorem differentiallyPrivate_of_privacyLoss_tail {D R : Type*}
    {Adj : D → D → Prop} {M : D → PMF R} {ε : ℝ} {δ : ℝ≥0∞}
    (h : ∀ ⦃x y : D⦄, Adj x y →
      (M x).toOuterMeasure {r | ENNReal.ofReal (Real.exp ε) * M y r < M x r} ≤ δ) :
    Cslib.Privacy.DifferentiallyPrivate Adj M ε δ := by
  classical
  rw [Cslib.Privacy.DifferentiallyPrivate.iff_hockeyStick_le]
  intro x y hxy
  refine le_trans ?_ (h hxy)
  rw [Cslib.Probability.PMF.hockeyStick_def, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun r ↦ ?_
  by_cases hr : ENNReal.ofReal (Real.exp ε) * M y r < M x r
  · rw [Set.indicator_of_mem hr]
    exact tsub_le_self
  · rw [tsub_eq_zero_of_le (le_of_not_gt hr)]
    exact zero_le

/-! ### Two-regime strict Chernoff bound -/

/-- Strict two-regime multiplicative Chernoff bound for a finite product of independent
`[0, 1]`-valued random variables with positive mean `μ`: for any `c > 0`,
`Pr[|S - μ| > max c (√(c μ))] < 2 exp (-c / 3)` (`main.tex:301-316`). -/
theorem pi_sum_abs_sub_mean_gt_max_lt {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1)
    {c : ℝ} (hc : 0 < c)
    (hμ_pos : 0 < ∑ i, ∑ a, (p i a).toReal * score i a) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {ω | max c (Real.sqrt (c * ∑ i, ∑ a, (p i a).toReal * score i a)) <
        |∑ i, score i (ω i) - ∑ i, ∑ a, (p i a).toReal * score i a|}).toReal <
      2 * Real.exp (-c / 3) := by
  set μ := ∑ i, ∑ a, (p i a).toReal * score i a
  set α₀ := max c (Real.sqrt (c * μ))
  have hS_ge_zero : ∀ ω ∈ (Cslib.Probability.PMF.pi p).support,
      0 ≤ ∑ i, score i (ω i) := fun ω hω ↦
    Finset.sum_nonneg fun i _ ↦
      (hscore i (ω i) ((Cslib.Probability.PMF.mem_support_pi_iff p ω).mp hω i)).1
  by_cases hμc : c ≤ μ
  · set η := Real.sqrt (c / μ)
    have hη_pos : 0 < η := Real.sqrt_pos.mpr (div_pos hc hμ_pos)
    have hη_le : η ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hμ_pos).mpr hμc)
    have hηsq : η ^ 2 * μ = c := by
      rw [Real.sq_sqrt (div_nonneg hc.le hμ_pos.le), div_mul_cancel₀ _ hμ_pos.ne']
    have hημ : η * μ = Real.sqrt (c * μ) := by
      calc η * μ = Real.sqrt (c / μ) * Real.sqrt (μ ^ 2) := by
            rw [Real.sqrt_sq hμ_pos.le]
        _ = Real.sqrt (c / μ * μ ^ 2) := (Real.sqrt_mul (div_nonneg hc.le hμ_pos.le) _).symm
        _ = Real.sqrt (c * μ) := by
            congr 1
            field_simp [hμ_pos.ne']
    have hsub : {ω : ∀ i, α i | α₀ < |∑ i, score i (ω i) - μ|} ⊆
        {ω | η * μ ≤ |∑ i, score i (ω i) - μ|} := fun ω hω ↦ by
      have hle : η * μ ≤ α₀ := by
        rw [hημ]
        exact le_max_right c _
      exact le_trans hle (le_of_lt hω)
    have hmono : ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | α₀ < |∑ i, score i (ω i) - μ|}).toReal ≤
      ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | η * μ ≤ |∑ i, score i (ω i) - μ|}).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hsub)
    have hunion := Cslib.Probability.PMF.toOuterMeasure_abs_sub_ge_toReal_le
      (Cslib.Probability.PMF.pi p) (fun ω ↦ ∑ i, score i (ω i)) μ (η * μ)
    simp only [show μ + η * μ = (1 + η) * μ by ring,
      show μ - η * μ = (1 - η) * μ by ring] at hunion
    have hlower_lt : ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | ∑ i, score i (ω i) ≤ (1 - η) * μ}).toReal < Real.exp (-c / 3) := by
      refine (Cslib.Probability.PMF.pi_sum_le_one_sub_mul p score hscore le_rfl hη_pos.le).trans_lt
        ?_
      rw [Real.exp_lt_exp, hηsq]
      linarith
    have hupper_lt : ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | (1 + η) * μ ≤ ∑ i, score i (ω i)}).toReal < Real.exp (-c / 3) := by
      rcases lt_or_eq_of_le hη_le with hη_lt | hη_eq
      · refine (Cslib.Probability.PMF.pi_sum_ge_one_add_mul p score hscore le_rfl
          hη_pos.le).trans_lt ?_
        rw [Real.exp_lt_exp, hηsq]
        have hdiv : c / 3 < c / (2 + η) :=
          div_lt_div_of_pos_left hc (by linarith) (by linarith)
        linarith
      · refine (Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log p score hscore le_rfl
          hη_pos.le).trans_lt ?_
        rw [Real.exp_lt_exp]
        have hc_eq : c = μ := by
          have : η ^ 2 * μ = μ := by rw [hη_eq]; ring
          linarith
        rw [hη_eq, hc_eq]
        have hlog2 : (2 : ℝ) / 3 < Real.log 2 := by
          linarith [Real.log_two_gt_d9]
        have h1 : 1 - (1 + (1 : ℝ)) * Real.log (1 + 1) < -(1 / 3) := by
          have h2 : (1 + (1 : ℝ)) = 2 := by norm_num
          rw [h2]
          linarith
        nlinarith
    linarith
  · push Not at hμc
    set η := c / μ
    have hη_gt : 1 < η := (one_lt_div hμ_pos).mpr hμc
    have hη_pos : 0 < η := by linarith
    have hημ : η * μ = c := div_mul_cancel₀ c hμ_pos.ne'
    have hsub : {ω : ∀ i, α i | α₀ < |∑ i, score i (ω i) - μ|} ∩
        (Cslib.Probability.PMF.pi p).support ⊆
        {ω | (1 + η) * μ ≤ ∑ i, score i (ω i)} := by
      intro ω ⟨hω, hsupp⟩
      have hge0 : 0 ≤ ∑ i, score i (ω i) := hS_ge_zero ω hsupp
      have hgt : c < |∑ i, score i (ω i) - μ| := lt_of_le_of_lt (le_max_left c _) hω
      have h1 : c < ∑ i, score i (ω i) - μ := by
        rcases le_or_gt 0 (∑ i, score i (ω i) - μ) with hnn | hneg
        · rwa [abs_of_nonneg hnn] at hgt
        · rw [abs_of_neg hneg] at hgt
          linarith
      change (1 + η) * μ ≤ ∑ i, score i (ω i)
      nlinarith [hημ]
    have hmeas_le : (Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | α₀ < |∑ i, score i (ω i) - μ|} ≤
        (Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | (1 + η) * μ ≤ ∑ i, score i (ω i)} := by
      rw [← (Cslib.Probability.PMF.pi p).toOuterMeasure_apply_inter_support]
      exact MeasureTheory.measure_mono hsub
    have hreal_le : ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | α₀ < |∑ i, score i (ω i) - μ|}).toReal ≤
      ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | (1 + η) * μ ≤ ∑ i, score i (ω i)}).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hmeas_le
    have hupper := Cslib.Probability.PMF.pi_sum_ge_one_add_mul p score hscore le_rfl hη_pos.le
    have hexp_lt : Real.exp (-(η ^ 2 * μ / (2 + η))) < Real.exp (-c / 3) := by
      rw [Real.exp_lt_exp]
      have hden : 0 < 2 + η := by linarith
      have hfrac : c / 3 < η ^ 2 * μ / (2 + η) := by
        rw [div_lt_div_iff₀ (by norm_num) hden]
        have h1 : η ^ 2 * μ = η * c := by
          calc η ^ 2 * μ = η * (η * μ) := by ring
            _ = η * c := by rw [hημ]
        rw [h1]
        nlinarith
      linarith
    have hexp_pos : 0 < Real.exp (-c / 3) := Real.exp_pos _
    linarith

end Papers.arxiv_2111_06833
