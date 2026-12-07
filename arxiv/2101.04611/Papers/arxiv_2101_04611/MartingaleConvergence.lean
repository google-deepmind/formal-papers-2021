module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiandong Wang, Panpan Zhang, "Directed
   Hybrid Random Networks Mixing Preferential Attachment with Uniform Attachment Mechanisms",
   arXiv:2101.04611 (v2), https://arxiv.org/abs/2101.04611. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/


public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Martingale.Convergence
public import Papers.arxiv_2101_04611.Model
public import Papers.arxiv_2101_04611.VertexProcess
public import Papers.arxiv_2101_04611.ExpectedDegrees
public import Papers.arxiv_2101_04611.DegreeSubmartingales

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Stopped Degree Submartingales and Almost-Sure Convergence (Theorem 2)

This module formalizes the stopped in-degree and out-degree submartingales indexed from the
vertex creation stopping time $S_i$, the almost-sure polynomial scaling asymptotics of the
normalizing product sequence, and the almost-sure convergence of scaled in- and out-degrees for
fixed nodes in directed hybrid random networks (Theorem 2 of Wang and Zhang)
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.04611».birthShiftedFiltration`,
  `Papers.«arxiv-2101.04611».stoppedInDegSubmartingale`,
  `Papers.«arxiv-2101.04611».stoppedOutDegSubmartingale`,
  `Papers.«arxiv-2101.04611».submartingale_stoppedInDegSubmartingale`,
  `Papers.«arxiv-2101.04611».submartingale_stoppedOutDegSubmartingale`: stopped submartingales
  $M_n^{\mathrm{in}}(i)$ and $M_n^{\mathrm{out}}(i)$ indexed from the vertex creation stopping
  time $S_i$ and adapted to the stopped filtration $(\mathcal{F}_{S_i + n})_{n \ge 0}$.
* `Papers.«arxiv-2101.04611».ae_tendsto_prodScaleIn_div_rpow`: almost-sure convergence of the
  normalized product scale $X_n / n^{C_1}$ to a positive finite random variable $W$.
* `Papers.«arxiv-2101.04611».ae_tendsto_stoppedInDegSubmartingale`,
  `Papers.«arxiv-2101.04611».ae_tendsto_stoppedOutDegSubmartingale`: almost-sure convergence of
  the stopped submartingales $M_n^{\mathrm{in}}(i)$ and $M_n^{\mathrm{out}}(i)$ to finite
  measurable random variables for every fixed vertex index $i \ge 1$.
* `Papers.«arxiv-2101.04611».ae_tendsto_inDegree_div_rpow`,
  `Papers.«arxiv-2101.04611».ae_tendsto_outDegree_div_rpow`,
  `Papers.«arxiv-2101.04611».thm_mtg`: almost-sure convergence of
  $(D_i^{\mathrm{in}}(n) / n^{C_1}, D_i^{\mathrm{out}}(n) / n^{C_2})$ to finite random
  variables $(\zeta_i, \xi_i)$ for every fixed vertex index $i \ge 1$.

## Source correspondence

* Section 3.2 (Equations (6)–(7) and Theorem 2) in `HRN-arxiv.tex` (`arXiv:2101.04611v2`).
* Appendix B (Equations (1)–(3) of Appendix B).

## Source discrepancies

* In `HRN-arxiv.tex` (`arXiv:2101.04611v2`), Section 3.2, Equations (6)–(7) (lines 410–429) state
  that $M_{n+1}^{\mathrm{in}}$ and $M_{n+1}^{\mathrm{out}}$ are sub-martingales with respect to
  the unshifted filtration $(\mathcal{F}_n)_{n \ge 0}$. Since both processes depend on network
  states at times $S_i + k$ starting from the vertex-creation stopping time
  $S_i := \inf\{n \ge 0 : |V_n| = i\}$, they are not $\mathcal{F}_n$-adapted for $i \ge 2$; the
  submartingale property holds with respect to the birth-shifted filtration
  $(\mathcal{F}_{S_i + n})_{n \ge 0}$ (as used in Appendices A and B), formalized here as
  `birthShiftedFiltration i`.
-/

public section

namespace Papers.arxiv_2101_04611

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ### Shared Measurability and Step-Ratio Helpers -/

private lemma measurable_finset_prod {Ω : Type*} {m : MeasurableSpace Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ k ∈ s, Measurable[m] (f k)) :
    Measurable[m] (fun ω => ∏ k ∈ s, f k ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω => ∏ k ∈ insert a s, f k ω) = fun ω => f a ω * ∏ k ∈ s, f k ω :=
      funext fun ω => Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private lemma measurable_piLE_state_eval {β : Type*} [MeasurableSpace β] (f : HRNState → β)
    {k n : ℕ} (hkn : k ≤ n) :
    Measurable[MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState) n]
      (fun ω : ℕ → HRNState => f (ω k)) :=
  (measurable_of_countable f).comp
    ((MeasureTheory.Filtration.adapted_piLE (X := fun _ : ℕ => HRNState) k).mono
      ((MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)).mono hkn) le_rfl)

private def stepRatioIn (θ : HRNParams) (k : ℕ) (s : HRNState) : ℝ :=
  θ.p * (θ.alpha + θ.beta) / ((k : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ))


private lemma stepRatioIn_nonneg (θ : HRNParams) (k : ℕ) (s : HRNState) :
    0 ≤ stepRatioIn θ k s := by
  have hv : (0 : ℝ) < s.vertexCount := Nat.cast_pos.mpr s.vertexCount_pos
  have hd : 0 < θ.deltaIn * (s.vertexCount : ℝ) := mul_pos θ.deltaIn_pos hv
  exact div_nonneg (mul_nonneg θ.p_nonneg θ.alpha_add_beta_nonneg) (by positivity)

private lemma stepRatioIn_le_inv (θ : HRNParams) (k : ℕ) (s : HRNState) :
    stepRatioIn θ k s ≤ ((k : ℝ) + 1)⁻¹ := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hv : (0 : ℝ) < s.vertexCount := Nat.cast_pos.mpr s.vertexCount_pos
  have hd : 0 < θ.deltaIn * (s.vertexCount : ℝ) := mul_pos θ.deltaIn_pos hv
  have hden_ge : (k : ℝ) + 1 ≤ (k : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ) := by linarith
  have hpab : θ.p * (θ.alpha + θ.beta) ≤ 1 := by
    simpa using mul_le_mul θ.p_le_one θ.alpha_add_beta_le_one θ.alpha_add_beta_nonneg zero_le_one
  dsimp only [stepRatioIn]
  calc θ.p * (θ.alpha + θ.beta) / ((k : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ))
      ≤ 1 / ((k : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ)) :=
        div_le_div_of_nonneg_right hpab (by positivity)
    _ ≤ 1 / ((k : ℝ) + 1) := div_le_div_of_nonneg_left zero_le_one hk1 hden_ge
    _ = ((k : ℝ) + 1)⁻¹ := one_div _


private lemma abs_dev_vertexCount_le_on_traj (θ : HRNParams) {ω : ℕ → HRNState} (hω : IsHRNTraj ω)
    (k : ℕ) : |(1 - θ.beta) * ((k : ℝ) + 1) - ((ω k).vertexCount : ℝ)| ≤ (k : ℝ) + 1 := by
  have h1 : (1 : ℝ) ≤ (ω k).vertexCount := by exact_mod_cast (ω k).vertexCount_pos
  have h2 : ((ω k).vertexCount : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hω.vertexCount_le k
  rw [abs_le]; constructor <;> nlinarith [θ.beta_nonneg, θ.beta_le_one]

private lemma stepRatioIn_sub_growthExpIn_abs_le (θ : HRNParams) (hβ : θ.beta < 1)
    (k : ℕ) (s : HRNState) :
    |stepRatioIn θ k s - θ.growthExpIn / ((k : ℝ) + 1)| ≤
      θ.deltaIn * |(1 - θ.beta) * ((k : ℝ) + 1) - (s.vertexCount : ℝ)| / ((k : ℝ) + 1) ^ 2 := by
  have h1β : 0 < 1 - θ.beta := θ.one_sub_beta_pos hβ
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hv : (0 : ℝ) < s.vertexCount := Nat.cast_pos.mpr s.vertexCount_pos
  have hD : 0 < (k : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ) := by
    have : 0 < θ.deltaIn * (s.vertexCount : ℝ) := mul_pos θ.deltaIn_pos hv; positivity
  have hK : 0 < 1 + θ.deltaIn * (1 - θ.beta) := by
    have : 0 < θ.deltaIn * (1 - θ.beta) := mul_pos θ.deltaIn_pos h1β; positivity
  have hdiff : stepRatioIn θ k s - θ.growthExpIn / ((k : ℝ) + 1) =
      (θ.p * (θ.alpha + θ.beta)) * θ.deltaIn *
        ((1 - θ.beta) * ((k : ℝ) + 1) - (s.vertexCount : ℝ)) /
        (((k : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ)) *
          (1 + θ.deltaIn * (1 - θ.beta)) * ((k : ℝ) + 1)) := by
    dsimp only [stepRatioIn]; rw [θ.growthExpIn_def]
    field_simp [hD.ne', hK.ne', hk1.ne']; ring
  have hpab : θ.p * (θ.alpha + θ.beta) ≤ 1 := by
    simpa using mul_le_mul θ.p_le_one θ.alpha_add_beta_le_one θ.alpha_add_beta_nonneg zero_le_one
  have hden_pos : 0 < ((k : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ)) *
      (1 + θ.deltaIn * (1 - θ.beta)) * ((k : ℝ) + 1) := by positivity
  have hden_ge : ((k : ℝ) + 1) ^ 2 ≤
      ((k : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ)) *
        (1 + θ.deltaIn * (1 - θ.beta)) * ((k : ℝ) + 1) := by
    have h1 : (k : ℝ) + 1 ≤ (k : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ) := by
      linarith [mul_nonneg θ.deltaIn_pos.le hv.le]
    have h2 : (1 : ℝ) ≤ 1 + θ.deltaIn * (1 - θ.beta) := by
      linarith [mul_nonneg θ.deltaIn_pos.le h1β.le]
    calc ((k : ℝ) + 1) ^ 2 = ((k : ℝ) + 1) * 1 * ((k : ℝ) + 1) := by ring
      _ ≤ _ := by gcongr
  rw [hdiff, abs_div, abs_of_pos hden_pos, abs_mul, abs_mul,
    abs_of_nonneg (mul_nonneg θ.p_nonneg θ.alpha_add_beta_nonneg), abs_of_pos θ.deltaIn_pos]
  have hd_nn := θ.deltaIn_pos.le
  have hnum_le : θ.p * (θ.alpha + θ.beta) * θ.deltaIn *
      |(1 - θ.beta) * ((k : ℝ) + 1) - (s.vertexCount : ℝ)| ≤
      θ.deltaIn * |(1 - θ.beta) * ((k : ℝ) + 1) - (s.vertexCount : ℝ)| := by
    calc θ.p * (θ.alpha + θ.beta) * θ.deltaIn *
          |(1 - θ.beta) * ((k : ℝ) + 1) - (s.vertexCount : ℝ)|
        ≤ 1 * θ.deltaIn * |(1 - θ.beta) * ((k : ℝ) + 1) - (s.vertexCount : ℝ)| := by gcongr
      _ = _ := by ring
  exact (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg hd_nn (abs_nonneg _)) (sq_pos_of_pos hk1) hden_ge)


private lemma one_le_prodScaleIn_factor (θ : HRNParams) (k : ℕ) (s : HRNState) :
    1 ≤ 1 + θ.p * (θ.alpha + θ.beta) / ((k : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ)) :=
  le_add_of_nonneg_right (stepRatioIn_nonneg θ k s)


private theorem log_one_add_ge_sub_sq {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 ≤ Real.log (1 + x) := by
  have h1x : 0 < 1 + x := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
  rw [Real.log_inv] at hlog
  have hge : x / (1 + x) ≤ Real.log (1 + x) := by
    have heq : (1 + x)⁻¹ - 1 = -(x / (1 + x)) := by field_simp [h1x.ne']; ring
    linarith
  have hdiff : x - x ^ 2 ≤ x / (1 + x) := by rw [le_div_iff₀ h1x]; nlinarith [sq_nonneg x]
  exact hdiff.trans hge

private theorem abs_log_one_add_sub_le_sq {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (1 + x) - x| ≤ x ^ 2 := by
  have hup : Real.log (1 + x) - x ≤ 0 := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]
  have hlow : -(x ^ 2) ≤ Real.log (1 + x) - x := by linarith [log_one_add_ge_sub_sq hx]
  rw [abs_le]; exact ⟨hlow, hup.trans (sq_nonneg x)⟩

/-! ### Stopped Submartingales $M_n^{\mathrm{in}}(i)$ and $M_n^{\mathrm{out}}(i)$ -/

/-- Shifted stopping-time filtration $(\mathcal{F}_{S_i + n})_{n \ge 0}$ generated by the
vertex-creation stopping time $S_i = \inf\{t \ge 0 : |V_t| = i\}$. -/
def birthShiftedFiltration (i : ℕ) :
    MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace (ℕ → HRNState)) where
  seq n := (isStoppingTime_birthTime_add i n).measurableSpace
  mono' m₁ m₂ hmn :=
    MeasureTheory.IsStoppingTime.measurableSpace_mono
      (isStoppingTime_birthTime_add i m₁) (isStoppingTime_birthTime_add i m₂)
      (fun ω => by
        dsimp only
        cases h : birthTime i ω with
        | top => exact le_rfl
        | coe k => exact Nat.cast_le.mpr (Nat.add_le_add_left hmn k))
  le' n := (isStoppingTime_birthTime_add i n).measurableSpace_le

/-- Stopped normalized in-degree submartingale $M_n^{\mathrm{in}}(i)$ indexed from the vertex
creation stopping time $S_i = \inf\{t \ge 0 : |V_t| = i\}$ (`0` on the null event $S_i = \top$). -/
def stoppedInDegSubmartingale (θ : HRNParams) (i n : ℕ) (ω : ℕ → HRNState) : ℝ :=
  if birthTime i ω ≠ ⊤ then
    let s₀ := (birthTime i ω).toNat
    (((ω (s₀ + n)).inDegree i : ℝ) + θ.deltaIn) /
      ∏ k ∈ Finset.range n,
        (1 + θ.p * (θ.alpha + θ.beta) /
          (((s₀ + k : ℕ) : ℝ) + 1 + θ.deltaIn * ((ω (s₀ + k)).vertexCount : ℝ)))
  else 0

theorem stoppedInDegSubmartingale_def (θ : HRNParams) (i n : ℕ) (ω : ℕ → HRNState) :
    stoppedInDegSubmartingale θ i n ω =
      if birthTime i ω ≠ ⊤ then
        let s₀ := (birthTime i ω).toNat
        (((ω (s₀ + n)).inDegree i : ℝ) + θ.deltaIn) /
          ∏ k ∈ Finset.range n,
            (1 + θ.p * (θ.alpha + θ.beta) /
              (((s₀ + k : ℕ) : ℝ) + 1 + θ.deltaIn * ((ω (s₀ + k)).vertexCount : ℝ)))
      else 0 := (rfl)

/-- Stopped normalized out-degree submartingale $M_n^{\mathrm{out}}(i)$ indexed from the vertex
creation stopping time $S_i = \inf\{t \ge 0 : |V_t| = i\}$ (`0` on the null event $S_i = \top$). -/
def stoppedOutDegSubmartingale (θ : HRNParams) (i n : ℕ) (ω : ℕ → HRNState) : ℝ :=
  if birthTime i ω ≠ ⊤ then
    let s₀ := (birthTime i ω).toNat
    (((ω (s₀ + n)).outDegree i : ℝ) + θ.deltaOut) /
      ∏ k ∈ Finset.range n,
        (1 + θ.p * (θ.beta + θ.gamma) /
          (((s₀ + k : ℕ) : ℝ) + 1 + θ.deltaOut * ((ω (s₀ + k)).vertexCount : ℝ)))
  else 0

theorem stoppedOutDegSubmartingale_def (θ : HRNParams) (i n : ℕ) (ω : ℕ → HRNState) :
    stoppedOutDegSubmartingale θ i n ω =
      if birthTime i ω ≠ ⊤ then
        let s₀ := (birthTime i ω).toNat
        (((ω (s₀ + n)).outDegree i : ℝ) + θ.deltaOut) /
          ∏ k ∈ Finset.range n,
            (1 + θ.p * (θ.beta + θ.gamma) /
              (((s₀ + k : ℕ) : ℝ) + 1 + θ.deltaOut * ((ω (s₀ + k)).vertexCount : ℝ)))
      else 0 := (rfl)

private lemma birthTime_reverse (i : ℕ) (ω : ℕ → HRNState) :
    birthTime i (fun k => (ω k).reverse) = birthTime i ω := by
  simp only [birthTime_eq_sInf, HRNState.vertexCount_reverse]

theorem stoppedOutDegSubmartingale_eq_swapInOut_reverse (θ : HRNParams) (i n : ℕ)
    (ω : ℕ → HRNState) :
    stoppedOutDegSubmartingale θ i n ω =
      stoppedInDegSubmartingale θ.swapInOut i n (fun k => (ω k).reverse) := by
  simp only [stoppedOutDegSubmartingale_def, stoppedInDegSubmartingale_def, birthTime_reverse,
    HRNState.inDegree_reverse, HRNState.vertexCount_reverse, HRNParams.swapInOut_deltaIn,
    HRNParams.swapInOut_p, HRNParams.swapInOut_alpha, HRNParams.swapInOut_beta, add_comm]

private def shiftedProdIn (θ : HRNParams) (s₀ n : ℕ) (ω : ℕ → HRNState) : ℝ :=
  ∏ k ∈ Finset.range n,
    (1 + θ.p * (θ.alpha + θ.beta) /
      (((s₀ + k : ℕ) : ℝ) + 1 + θ.deltaIn * ((ω (s₀ + k)).vertexCount : ℝ)))

private lemma one_le_shiftedProdIn (θ : HRNParams) (s₀ n : ℕ) (ω : ℕ → HRNState) :
    1 ≤ shiftedProdIn θ s₀ n ω := by
  induction n with
  | zero => simp [shiftedProdIn]
  | succ n ih =>
    simp only [shiftedProdIn, Finset.prod_range_succ]
    exact one_le_mul_of_one_le_of_one_le ih (one_le_prodScaleIn_factor θ (s₀ + n) (ω (s₀ + n)))

private lemma shiftedProdIn_pos (θ : HRNParams) (s₀ n : ℕ) (ω : ℕ → HRNState) :
    0 < shiftedProdIn θ s₀ n ω :=
  zero_lt_one.trans_le (one_le_shiftedProdIn θ s₀ n ω)

private lemma measurable_piLE_shiftedProdIn (θ : HRNParams) (s₀ n t : ℕ) (ht : s₀ + n ≤ t + 1) :
    Measurable[MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState) t]
      (shiftedProdIn θ s₀ n) := by
  have heq : shiftedProdIn θ s₀ n =
      fun ω => ∏ k ∈ Finset.range n, (1 + stepRatioIn θ (s₀ + k) (ω (s₀ + k))) := rfl
  rw [heq]
  refine measurable_finset_prod (Finset.range n) fun k hk => ?_
  have hkt : s₀ + k ≤ t := by have := Finset.mem_range.mp hk; omega
  exact measurable_piLE_state_eval (fun s : HRNState => 1 + stepRatioIn θ (s₀ + k) s) hkt

private lemma stoppedInDegSubmartingale_of_birthTime_eq (θ : HRNParams) {i n m : ℕ}
    {ω : ℕ → HRNState} (hb : birthTime i ω = (m : ℕ∞)) :
    stoppedInDegSubmartingale θ i n ω =
      (((ω (m + n)).inDegree i : ℝ) + θ.deltaIn) / shiftedProdIn θ m n ω := by
  have hne : birthTime i ω ≠ ⊤ := by rw [hb]; exact ENat.natCast_ne_top m
  have hto : (birthTime i ω).toNat = m := by rw [hb, ENat.toNat_natCast]
  rw [stoppedInDegSubmartingale_def, ite_eq_left_iff.mpr (fun nh => absurd hne nh)]
  dsimp only [shiftedProdIn]; rw [hto]

private lemma stoppedInDegSubmartingale_nonneg (θ : HRNParams) (i n : ℕ) (ω : ℕ → HRNState) :
    0 ≤ stoppedInDegSubmartingale θ i n ω := by
  cases hb : birthTime i ω with
  | top => simp [stoppedInDegSubmartingale_def, hb]
  | coe m =>
    rw [stoppedInDegSubmartingale_of_birthTime_eq θ hb]
    exact div_nonneg (add_nonneg (Nat.cast_nonneg _) θ.deltaIn_pos.le)
      (shiftedProdIn_pos θ m n ω).le

private lemma birthTime_eq_natCast_of_add_eq {i n m : ℕ} {ω : ℕ → HRNState}
    (h : birthTime i ω + (n : ℕ∞) = (WithTop.some (m + n) : WithTop ℕ)) :
    birthTime i ω = (m : ℕ∞) := by
  cases hb : birthTime i ω with
  | top =>
    have htop : (⊤ : ℕ∞) + (n : ℕ∞) = ⊤ := top_add _
    rw [hb, htop] at h
    exact absurd h (ENat.top_ne_natCast (m + n))
  | coe k =>
    rw [hb, ← Nat.cast_add] at h
    have h' : k + n = m + n := Nat.cast_inj.mp h
    have hkm : k = m := by omega
    rw [hkm]

private lemma vertexCount_eq_of_birthTime_eq_natCast {i m : ℕ} {ω : ℕ → HRNState}
    (h : birthTime i ω = (m : ℕ∞)) : (ω m).vertexCount = i := by
  rw [birthTime_eq_sInf] at h
  by_cases hex : {n : ℕ | (ω n).vertexCount = i}.Nonempty
  · let s₀ : ℕ := sInf {n : ℕ | (ω n).vertexCount = i}
    have hsInf : sInf ((↑) '' {n : ℕ | (ω n).vertexCount = i}) = (s₀ : ℕ∞) := by
      refine le_antisymm (sInf_le ⟨s₀, Nat.sInf_mem hex, rfl⟩) (le_sInf ?_)
      rintro _ ⟨k, hk, rfl⟩; exact Nat.cast_le.mpr (Nat.sInf_le hk)
    rw [hsInf, Nat.cast_inj] at h; subst h; exact Nat.sInf_mem hex
  · have hemp : ((↑) '' {n : ℕ | (ω n).vertexCount = i} : Set ℕ∞) = ∅ := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨k, hk, _⟩; exact hex ⟨k, hk⟩
    rw [hemp, sInf_empty] at h; exact absurd h (ENat.top_ne_natCast m)

private lemma inDegree_add_le_on_traj {ω : ℕ → HRNState} (hω : IsHRNTraj ω) (i a k : ℕ) :
    (ω (a + k)).inDegree i ≤ (ω a).inDegree i + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := hω.2 (a + k)
    have hstep : (ω (a + k + 1)).inDegree i ≤ (ω (a + k)).inDegree i + 1 := by
      rw [hc]; cases c <;> simp <;> split_ifs <;> omega
    have heq : a + (k + 1) = a + k + 1 := by omega
    rw [heq]; omega

private lemma exists_vertexCount_eq_on_traj {ω : ℕ → HRNState} (hω : IsHRNTraj ω) {i p : ℕ}
    (hi : 1 ≤ i) (hle : i ≤ (ω p).vertexCount) : ∃ t ≤ p, (ω t).vertexCount = i := by
  induction p with
  | zero =>
    have h0 : (ω 0).vertexCount = 1 := by rw [hω.1, vertexCount_hrnInitialState]
    rw [h0] at hle; exact ⟨0, le_rfl, by rw [h0]; omega⟩
  | succ q ih =>
    obtain ⟨c, hc⟩ := hω.2 q
    have hstep : (ω (q + 1)).vertexCount = (ω q).vertexCount ∨
        (ω (q + 1)).vertexCount = (ω q).vertexCount + 1 := by rw [hc]; cases c <;> simp
    rcases hstep with hsame | hinc
    · obtain ⟨t, ht, hvt⟩ := ih (hsame ▸ hle); exact ⟨t, ht.trans (Nat.le_succ q), hvt⟩
    · by_cases hiq : i ≤ (ω q).vertexCount
      · obtain ⟨t, ht, hvt⟩ := ih hiq; exact ⟨t, ht.trans (Nat.le_succ q), hvt⟩
      · exact ⟨q + 1, le_rfl, by omega⟩

private lemma stoppedInDegSubmartingale_le_on_traj (θ : HRNParams) {ω : ℕ → HRNState}
    (hω : IsHRNTraj ω) (i n : ℕ) :
    stoppedInDegSubmartingale θ i n ω ≤ (n : ℝ) + 1 + θ.deltaIn := by
  cases hb : birthTime i ω with
  | top =>
    simp only [stoppedInDegSubmartingale_def, hb, ne_eq, not_true_eq_false, ↓reduceIte]
    exact add_nonneg (by positivity) θ.deltaIn_pos.le
  | coe m =>
    rw [stoppedInDegSubmartingale_of_birthTime_eq θ hb]
    have hdiv : (((ω (m + n)).inDegree i : ℝ) + θ.deltaIn) / shiftedProdIn θ m n ω ≤
        ((ω (m + n)).inDegree i : ℝ) + θ.deltaIn :=
      div_le_self (add_nonneg (Nat.cast_nonneg _) θ.deltaIn_pos.le) (one_le_shiftedProdIn θ m n ω)
    have hvm : (ω m).vertexCount = i := vertexCount_eq_of_birthTime_eq_natCast hb
    have hi_pos : 1 ≤ i := hvm ▸ (ω m).vertexCount_pos
    have hdeg_le : (ω (m + n)).inDegree i ≤ n + 1 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simpa using hω.inDegree_le i n
      · obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
        have hnot_le : ¬ i ≤ (ω p).vertexCount := by
          intro hle
          obtain ⟨t, _, hvt⟩ := exists_vertexCount_eq_on_traj hω hi_pos hle
          have hle_sInf : birthTime i ω ≤ (t : ℕ∞) := by
            rw [birthTime_eq_sInf]; exact sInf_le ⟨t, hvt, rfl⟩
          rw [hb, Nat.cast_le] at hle_sInf; omega
        have hnot_mem : i ∉ (ω p).vertexSet := by
          rw [HRNState.mem_vertexSet_iff]; exact fun hx => hnot_le hx.2
        have hdeg0 : (ω p).inDegree i = 0 := (ω p).inDegree_eq_zero_of_not_mem hnot_mem
        have hadd : p + 1 + n = p + (n + 1) := by omega
        rw [hadd]
        have hbound := inDegree_add_le_on_traj hω i p (n + 1)
        omega
    have hdeg_r : ((ω (m + n)).inDegree i : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hdeg_le
    linarith

/-- `stoppedInDegSubmartingale θ i` is strongly adapted to `birthShiftedFiltration i`. -/
theorem stronglyAdapted_stoppedInDegSubmartingale (θ : HRNParams) (i : ℕ) :
    MeasureTheory.StronglyAdapted (birthShiftedFiltration i) (stoppedInDegSubmartingale θ i) := by
  intro n
  refine Measurable.stronglyMeasurable ?_
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)
  let τ : (ℕ → HRNState) → ℕ∞ := fun ω => birthTime i ω + (n : ℕ∞)
  have hτ : MeasureTheory.IsStoppingTime ℱ τ := isStoppingTime_birthTime_add i n
  intro B hB
  change MeasurableSet[hτ.measurableSpace] _
  let f := stoppedInDegSubmartingale θ i n
  have htop_meas : MeasurableSet[hτ.measurableSpace] {ω | τ ω = ⊤} := by
    have heq : {ω | τ ω = ⊤} = (⋃ k : ℕ, {ω | τ ω ≤ (WithTop.some k : ℕ∞)})ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      cases hτω : τ ω with
      | top =>
        simp only [true_iff]; intro x hx; exact ENat.top_ne_natCast x (top_le_iff.mp hx).symm
      | coe m =>
        simp only [ENat.natCast_ne_top, false_iff, not_forall, not_not]; exact ⟨m, le_rfl⟩
    rw [heq]; exact (MeasurableSet.iUnion fun k => hτ.measurableSet_le' k).compl
  have htop_part : MeasurableSet[hτ.measurableSpace] ((f ⁻¹' B) ∩ {ω | τ ω = ⊤}) := by
    have h0 : ∀ ω, τ ω = ⊤ → f ω = 0 := fun ω hω => by
      have hb : birthTime i ω = ⊤ := by
        cases h : birthTime i ω with
        | top => rfl
        | coe m =>
          have htop : ((m + n : ℕ) : ℕ∞) = ⊤ := by simp [τ, h, ← Nat.cast_add] at hω
          exact absurd htop (ENat.natCast_ne_top _)
      simp [f, stoppedInDegSubmartingale_def, hb]
    by_cases h0B : (0 : ℝ) ∈ B
    · have heq : (f ⁻¹' B) ∩ {ω | τ ω = ⊤} = {ω | τ ω = ⊤} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, and_iff_right_iff_imp]
        intro hω; rw [h0 ω hω]; exact h0B
      rw [heq]; exact htop_meas
    · have heq : (f ⁻¹' B) ∩ {ω | τ ω = ⊤} = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hf hω; rw [h0 ω hω] at hf; exact h0B hf
      rw [heq]; exact @MeasurableSet.empty _ hτ.measurableSpace
  have hm_part : ∀ m : ℕ,
      MeasurableSet[hτ.measurableSpace] ((f ⁻¹' B) ∩ {ω | τ ω = WithTop.some (m + n)}) := by
    intro m
    let gm : (ℕ → HRNState) → ℝ := fun ω =>
      (((ω (m + n)).inDegree i : ℝ) + θ.deltaIn) / shiftedProdIn θ m n ω
    have hgm_meas : Measurable[ℱ (m + n)] gm :=
      (measurable_piLE_state_eval (fun s : HRNState => (s.inDegree i : ℝ) + θ.deltaIn) le_rfl).div
        (measurable_piLE_shiftedProdIn θ m n (m + n) (by omega))
    have heq : (f ⁻¹' B) ∩ {ω | τ ω = (WithTop.some (m + n) : ℕ∞)} =
        (gm ⁻¹' B) ∩ {ω | τ ω = (WithTop.some (m + n) : ℕ∞)} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, and_congr_left_iff]
      intro hω
      have hb : birthTime i ω = (m : ℕ∞) := birthTime_eq_natCast_of_add_eq hω
      dsimp only [f, gm]; rw [stoppedInDegSubmartingale_of_birthTime_eq θ hb]
    have hfin : MeasurableSet[hτ.measurableSpace]
        ((gm ⁻¹' B) ∩ {ω | τ ω = ((m + n : ℕ) : WithTop ℕ)}) :=
      (IsStoppingTime.measurableSet_inter_eq_iff hτ (gm ⁻¹' B) (m + n)).mpr
        ((hgm_meas hB).inter (hτ.measurableSet_eq_of_countable (m + n)))
    exact heq ▸ hfin
  have hunion : f ⁻¹' B = ((f ⁻¹' B) ∩ {ω | τ ω = ⊤}) ∪
      ⋃ m : ℕ, ((f ⁻¹' B) ∩ {ω | τ ω = WithTop.some (m + n)}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iUnion]
    constructor
    · intro hf
      cases hb : birthTime i ω with
      | top =>
        have htop : τ ω = ⊤ := by simp only [τ, hb, top_add]
        exact Or.inl ⟨hf, htop⟩
      | coe m => exact Or.inr ⟨m, hf, by simp only [τ, hb]; norm_cast⟩
    · rintro (⟨hf, _⟩ | ⟨m, hf, _⟩) <;> exact hf
  rw [hunion]; exact htop_part.union (MeasurableSet.iUnion hm_part)

/-- `stoppedInDegSubmartingale θ i n` is Bochner integrable with respect to `hrnPathLaw θ`. -/
theorem integrable_stoppedInDegSubmartingale (θ : HRNParams) (i n : ℕ) :
    Integrable (stoppedInDegSubmartingale θ i n) (hrnPathLaw θ) := by
  have hm : Measurable (stoppedInDegSubmartingale θ i n) :=
    (stronglyAdapted_stoppedInDegSubmartingale θ i n).measurable.mono
      ((birthShiftedFiltration i).le n) le_rfl
  refine (integrable_const ((n : ℝ) + 1 + θ.deltaIn)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_isHRNTraj θ] with ω hω
  rw [Real.norm_of_nonneg (stoppedInDegSubmartingale_nonneg θ i n ω)]
  exact stoppedInDegSubmartingale_le_on_traj θ hω i n

private theorem setIntegral_birthTime_tsum (θ : HRNParams) (i n : ℕ)
    {A : Set (ℕ → HRNState)} (hA : MeasurableSet[birthShiftedFiltration i n] A)
    (g : (ℕ → HRNState) → ℝ) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hg_top : ∀ ω, birthTime i ω = ⊤ → g ω = 0) (hg_int : Integrable g (hrnPathLaw θ)) :
    Summable (fun m : ℕ =>
      ∫ ω in A ∩ {ω | birthTime i ω + (n : ℕ∞) = WithTop.some (m + n)},
        g ω ∂(hrnPathLaw θ)) ∧
    ∫ ω in A, g ω ∂(hrnPathLaw θ) =
      ∑' m : ℕ,
        ∫ ω in A ∩ {ω | birthTime i ω + (n : ℕ∞) = WithTop.some (m + n)},
          g ω ∂(hrnPathLaw θ) := by
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)
  let τ : (ℕ → HRNState) → WithTop ℕ := fun ω => birthTime i ω + (n : ℕ∞)
  have hτ : MeasureTheory.IsStoppingTime ℱ τ := isStoppingTime_birthTime_add i n
  change MeasurableSet[hτ.measurableSpace] A at hA
  let Em : ℕ → Set (ℕ → HRNState) := fun m => A ∩ {ω | τ ω = WithTop.some (m + n)}
  have hEm_meas : ∀ m : ℕ, MeasurableSet (Em m) := fun m =>
    ℱ.le (m + n) _ ((hτ.measurableSet_inter_eq_iff A (m + n)).mp
      (hA.inter (hτ.measurableSet_eq' (m + n))))
  have hpt : ∀ ω, ENNReal.ofReal (A.indicator g ω) =
      ∑' m : ℕ, ENNReal.ofReal ((Em m).indicator g ω) := by
    intro ω
    cases hb : birthTime i ω with
    | top => simp [Set.indicator, hg_top ω hb]
    | coe m₀ =>
      have hτ_eq : τ ω = WithTop.some (m₀ + n) := by simp only [τ, hb]; norm_cast
      rw [tsum_eq_single m₀]
      · by_cases hωA : ω ∈ A
        · have hωE : ω ∈ Em m₀ := ⟨hωA, hτ_eq⟩
          simp [Set.indicator_of_mem hωA, Set.indicator_of_mem hωE]
        · have hωE : ω ∉ Em m₀ := fun h => hωA h.1
          simp [Set.indicator_of_notMem hωA, Set.indicator_of_notMem hωE]
      · intro m hm
        have hωE : ω ∉ Em m := by
          intro h; have heq := h.2
          rw [Set.mem_ofPred_eq, hτ_eq] at heq
          have hinj : m₀ + n = m + n := Option.some.inj heq
          omega
        simp [Set.indicator_of_notMem hωE]
  have hA_meas : MeasurableSet A := hτ.measurableSpace_le A hA
  have hlint : ∫⁻ ω, ENNReal.ofReal (A.indicator g ω) ∂(hrnPathLaw θ) =
      ∑' m : ℕ, ∫⁻ ω, ENNReal.ofReal ((Em m).indicator g ω) ∂(hrnPathLaw θ) := by
    simp_rw [hpt]
    exact lintegral_tsum fun m => (hg_int.1.indicator (hEm_meas m)).aemeasurable.ennreal_ofReal
  have h_int_nn : ∀ m : ℕ, 0 ≤ ∫ ω in Em m, g ω ∂(hrnPathLaw θ) := fun m =>
    setIntegral_nonneg (hEm_meas m) fun ω _ => hg_nn ω
  have hlint_eq : ENNReal.ofReal (∫ ω in A, g ω ∂(hrnPathLaw θ)) =
      ∑' m : ℕ, ENNReal.ofReal (∫ ω in Em m, g ω ∂(hrnPathLaw θ)) := by
    rw [← integral_indicator hA_meas,
      ofReal_integral_eq_lintegral_ofReal (hg_int.indicator hA_meas)
        (Eventually.of_forall fun ω => Set.indicator_nonneg (fun ω _ => hg_nn ω) ω), hlint]
    refine tsum_congr fun m => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hg_int.indicator (hEm_meas m))
      (Eventually.of_forall fun ω => Set.indicator_nonneg (fun ω _ => hg_nn ω) ω),
      integral_indicator (hEm_meas m)]
  have hsum_ne_top : (∑' m : ℕ, ENNReal.ofReal (∫ ω in Em m, g ω ∂(hrnPathLaw θ))) ≠ ⊤ := by
    rw [← hlint_eq]; exact ENNReal.ofReal_ne_top
  have hsumm : Summable (fun m : ℕ => ∫ ω in Em m, g ω ∂(hrnPathLaw θ)) := by
    have hnn_sum : Summable (fun m : ℕ => (∫ ω in Em m, g ω ∂(hrnPathLaw θ)).toNNReal) := by
      refine ENNReal.tsum_coe_ne_top_iff_summable.mp ?_
      have hcongr : (∑' m : ℕ, ((∫ ω in Em m, g ω ∂(hrnPathLaw θ)).toNNReal : ℝ≥0∞)) =
          ∑' m : ℕ, ENNReal.ofReal (∫ ω in Em m, g ω ∂(hrnPathLaw θ)) :=
        tsum_congr fun m => by
          have h1 : ((∫ ω in Em m, g ω ∂(hrnPathLaw θ)).toNNReal : ℝ≥0∞) =
              ENNReal.ofReal ((∫ ω in Em m, g ω ∂(hrnPathLaw θ)).toNNReal : ℝ) :=
            ENNReal.ofReal_coe_nnreal.symm
          rw [h1, Real.coe_toNNReal _ (h_int_nn m)]
      rwa [hcongr]
    have hcoe := NNReal.summable_coe.mpr hnn_sum
    refine hcoe.congr fun m => Real.coe_toNNReal _ (h_int_nn m)
  have htsum := ENNReal.ofReal_tsum_of_nonneg h_int_nn hsumm
  have hfinal : ENNReal.ofReal (∫ ω in A, g ω ∂(hrnPathLaw θ)) =
      ENNReal.ofReal (∑' m : ℕ, ∫ ω in Em m, g ω ∂(hrnPathLaw θ)) := hlint_eq.trans htsum.symm
  exact ⟨hsumm, (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg hA_meas fun ω _ => hg_nn ω)
    (tsum_nonneg h_int_nn)).mp hfinal⟩

private theorem setIntegral_stoppedInDegSubmartingale_piece_le (θ : HRNParams) (i n m : ℕ)
    {A : Set (ℕ → HRNState)} (hA : MeasurableSet[birthShiftedFiltration i n] A) :
    ∫ ω in A ∩ {ω | birthTime i ω + (n : ℕ∞) = WithTop.some (m + n)},
        stoppedInDegSubmartingale θ i n ω ∂(hrnPathLaw θ) ≤
      ∫ ω in A ∩ {ω | birthTime i ω + (n : ℕ∞) = WithTop.some (m + n)},
        stoppedInDegSubmartingale θ i (n + 1) ω ∂(hrnPathLaw θ) := by
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)
  let τ : (ℕ → HRNState) → WithTop ℕ := fun ω => birthTime i ω + (n : ℕ∞)
  have hτ : MeasureTheory.IsStoppingTime ℱ τ := isStoppingTime_birthTime_add i n
  change MeasurableSet[hτ.measurableSpace] A at hA
  let Em : Set (ℕ → HRNState) := A ∩ {ω | τ ω = WithTop.some (m + n)}
  have hm_pi : MeasurableSet[ℱ (m + n)] Em :=
    (hτ.measurableSet_inter_eq_iff A (m + n)).mp (hA.inter (hτ.measurableSet_eq' (m + n)))
  have hEm_meas : MeasurableSet Em := ℱ.le (m + n) _ hm_pi
  let invP : (ℕ → HRNState) → ℝ := fun ω => (shiftedProdIn θ m (n + 1) ω)⁻¹
  let deg1 : (ℕ → HRNState) → ℝ := fun ω => ((ω (m + n + 1)).inDegree i : ℝ) + θ.deltaIn
  have hinvP_meas : StronglyMeasurable[ℱ (m + n)] invP :=
    (measurable_piLE_shiftedProdIn θ m (n + 1) (m + n) (by omega)).inv.stronglyMeasurable
  have hdeg1_meas : Measurable deg1 :=
    ((measurable_of_countable (fun s : HRNState => (s.inDegree i : ℝ))).comp
      (measurable_pi_apply (m + n + 1))).add measurable_const
  have hdeg1_int : Integrable deg1 (hrnPathLaw θ) := by
    refine (integrable_const (((m + n + 1 : ℕ) : ℝ) + 1 + θ.deltaIn)).mono'
      hdeg1_meas.aestronglyMeasurable ?_
    filter_upwards [ae_isHRNTraj θ] with ω hω
    rw [Real.norm_of_nonneg (add_nonneg (Nat.cast_nonneg _) θ.deltaIn_pos.le)]
    have hdeg : ((ω (m + n + 1)).inDegree i : ℝ) ≤ ((m + n + 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast hω.inDegree_le i (m + n + 1)
    linarith
  have hprod_int : Integrable (invP * deg1) (hrnPathLaw θ) := by
    refine hdeg1_int.bdd_mul (hinvP_meas.mono (ℱ.le (m + n))).aestronglyMeasurable (c := 1) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (shiftedProdIn_pos θ m (n + 1) ω).le)]
    exact inv_le_one_of_one_le₀ (one_le_shiftedProdIn θ m (n + 1) ω)
  have hpull := condExp_mul_of_stronglyMeasurable_left (μ := hrnPathLaw θ)
    hinvP_meas hprod_int hdeg1_int
  have hraw_int : Integrable (fun ω : ℕ → HRNState => ((ω (m + n + 1)).inDegree i : ℝ))
      (hrnPathLaw θ) := by
    have heq : (fun ω : ℕ → HRNState => ((ω (m + n + 1)).inDegree i : ℝ)) =
        fun ω => deg1 ω - θ.deltaIn := by funext ω; dsimp only [deg1]; ring
    rw [heq]; exact hdeg1_int.sub (integrable_const θ.deltaIn)
  have hce_deg1 : (hrnPathLaw θ)[deg1 | ℱ (m + n)] =ᵐ[hrnPathLaw θ]
      fun ω => (hrnPathLaw θ)[fun ω => ((ω (m + n + 1)).inDegree i : ℝ) | ℱ (m + n)] ω +
        θ.deltaIn := by
    have hadd := condExp_add hraw_int (integrable_const θ.deltaIn) (ℱ (m + n))
    filter_upwards [hadd] with ω hω
    change (hrnPathLaw θ)[(fun ω => ((ω (m + n + 1)).inDegree i : ℝ)) +
      (fun _ => θ.deltaIn) | ℱ (m + n)] ω = _
    rw [hω, Pi.add_apply, condExp_const (ℱ.le (m + n)) θ.deltaIn]
  have hae_on_Em : ∀ᵐ ω ∂((hrnPathLaw θ).restrict Em),
      stoppedInDegSubmartingale θ i n ω ≤ (hrnPathLaw θ)[invP * deg1 | ℱ (m + n)] ω := by
    filter_upwards [ae_restrict_mem hEm_meas, ae_restrict_of_ae (ae_isHRNTraj θ),
      ae_restrict_of_ae hpull, ae_restrict_of_ae hce_deg1,
      ae_restrict_of_ae (condExp_inDegree_succ_piLE θ (m + n) i)] with
      ω hωE hω_traj hω_pull hω_deg1 hω_in
    have hb : birthTime i ω = (m : ℕ∞) := birthTime_eq_natCast_of_add_eq hωE.2
    have hvm : (ω m).vertexCount = i := vertexCount_eq_of_birthTime_eq_natCast hb
    have hi_pos : 1 ≤ i := hvm ▸ (ω m).vertexCount_pos
    have hi_le : i ≤ (ω (m + n)).vertexCount :=
      hvm ▸ hω_traj.vertexCount_mono (Nat.le_add_right m n)
    have hi_mem : i ∈ (ω (m + n)).vertexSet :=
      (HRNState.mem_vertexSet_iff (ω (m + n)) i).mpr ⟨hi_pos, hi_le⟩
    rw [hω_pull, Pi.mul_apply, hω_deg1, hω_in, ite_eq_left_iff.mpr (fun h => absurd hi_mem h),
      stoppedInDegSubmartingale_of_birthTime_eq θ hb]
    have hP_pos : 0 < shiftedProdIn θ m n ω := shiftedProdIn_pos θ m n ω
    have hP1_eq : shiftedProdIn θ m (n + 1) ω =
        shiftedProdIn θ m n ω * (1 + stepRatioIn θ (m + n) (ω (m + n))) := by
      simp [shiftedProdIn, stepRatioIn, Finset.prod_range_succ]
    have hfac_pos : 0 < 1 + stepRatioIn θ (m + n) (ω (m + n)) := by
      linarith [stepRatioIn_nonneg θ (m + n) (ω (m + n))]
    have hv_pos : (0 : ℝ) < (ω (m + n)).vertexCount := Nat.cast_pos.mpr (ω (m + n)).vertexCount_pos
    have hD_pos : 0 < ((m + n : ℕ) : ℝ) + 1 + θ.deltaIn * ((ω (m + n)).vertexCount : ℝ) := by
      have : 0 < θ.deltaIn * ((ω (m + n)).vertexCount : ℝ) := mul_pos θ.deltaIn_pos hv_pos
      positivity
    have hextra_nn :
        0 ≤ (θ.alpha + θ.beta) * ((1 - θ.p) * (1 / ((ω (m + n)).vertexCount : ℝ))) :=
      mul_nonneg θ.alpha_add_beta_nonneg (mul_nonneg θ.one_sub_p_nonneg (by positivity))
    have hnum_ge : (((ω (m + n)).inDegree i : ℝ) + θ.deltaIn) *
        (1 + stepRatioIn θ (m + n) (ω (m + n))) ≤
        ((ω (m + n)).inDegree i : ℝ) +
          (θ.alpha + θ.beta) *
            (θ.p * ((((ω (m + n)).inDegree i : ℝ) + θ.deltaIn) /
              (((m + n : ℕ) : ℝ) + 1 + θ.deltaIn * ((ω (m + n)).vertexCount : ℝ))) +
            (1 - θ.p) * (1 / ((ω (m + n)).vertexCount : ℝ))) + θ.deltaIn := by
      have hid : (((ω (m + n)).inDegree i : ℝ) + θ.deltaIn) *
          (1 + stepRatioIn θ (m + n) (ω (m + n))) =
          ((ω (m + n)).inDegree i : ℝ) +
            (θ.alpha + θ.beta) *
              (θ.p * ((((ω (m + n)).inDegree i : ℝ) + θ.deltaIn) /
                (((m + n : ℕ) : ℝ) + 1 + θ.deltaIn * ((ω (m + n)).vertexCount : ℝ)))) +
            θ.deltaIn := by
        dsimp only [stepRatioIn]; field_simp [hD_pos.ne']; ring
      linarith
    dsimp only [invP]; rw [hP1_eq]
    calc
      (((ω (m + n)).inDegree i : ℝ) + θ.deltaIn) / shiftedProdIn θ m n ω
        = (shiftedProdIn θ m n ω * (1 + stepRatioIn θ (m + n) (ω (m + n))))⁻¹ *
            ((((ω (m + n)).inDegree i : ℝ) + θ.deltaIn) *
              (1 + stepRatioIn θ (m + n) (ω (m + n)))) := by field_simp [hP_pos.ne', hfac_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hnum_ge (inv_nonneg.mpr (mul_pos hP_pos hfac_pos).le)
  have h_eq_on_Em : ∀ᵐ ω ∂(hrnPathLaw θ),
      ω ∈ Em → (invP * deg1) ω = stoppedInDegSubmartingale θ i (n + 1) ω := by
    refine (ae_restrict_iff' hEm_meas).mp ?_
    filter_upwards [ae_restrict_mem hEm_meas] with ω hωE
    have hb : birthTime i ω = (m : ℕ∞) := birthTime_eq_natCast_of_add_eq hωE.2
    rw [stoppedInDegSubmartingale_of_birthTime_eq θ hb]
    simp only [Pi.mul_apply, invP, deg1, div_eq_inv_mul, add_assoc]
  calc
    ∫ ω in Em, stoppedInDegSubmartingale θ i n ω ∂(hrnPathLaw θ)
      ≤ ∫ ω in Em, (hrnPathLaw θ)[invP * deg1 | ℱ (m + n)] ω ∂(hrnPathLaw θ) :=
        setIntegral_mono_ae_restrict (integrable_stoppedInDegSubmartingale θ i n).integrableOn
          integrable_condExp.integrableOn hae_on_Em
    _ = ∫ ω in Em, (invP * deg1) ω ∂(hrnPathLaw θ) :=
        setIntegral_condExp (ℱ.le (m + n)) hprod_int hm_pi
    _ = ∫ ω in Em, stoppedInDegSubmartingale θ i (n + 1) ω ∂(hrnPathLaw θ) :=
        setIntegral_congr_ae hEm_meas h_eq_on_Em

/-- The stopped in-degree process $(M_n^{\mathrm{in}}(i))_{n \ge 0}$ is a submartingale with
respect to the shifted stopping-time filtration `birthShiftedFiltration i`. -/
theorem submartingale_stoppedInDegSubmartingale (θ : HRNParams) (i : ℕ) :
    MeasureTheory.Submartingale (stoppedInDegSubmartingale θ i)
      (birthShiftedFiltration i) (hrnPathLaw θ) := by
  refine MeasureTheory.submartingale_of_setIntegral_le_succ
    (stronglyAdapted_stoppedInDegSubmartingale θ i)
    (integrable_stoppedInDegSubmartingale θ i) fun n A hA => ?_
  have htop0 : ∀ k, ∀ ω, birthTime i ω = ⊤ → stoppedInDegSubmartingale θ i k ω = 0 := by
    intro k ω hb; simp [stoppedInDegSubmartingale_def, hb]
  obtain ⟨hsumm_n, heq_n⟩ := setIntegral_birthTime_tsum θ i n hA
    (stoppedInDegSubmartingale θ i n) (stoppedInDegSubmartingale_nonneg θ i n) (htop0 n)
    (integrable_stoppedInDegSubmartingale θ i n)
  obtain ⟨hsumm_n1, heq_n1⟩ := setIntegral_birthTime_tsum θ i n hA
    (stoppedInDegSubmartingale θ i (n + 1)) (stoppedInDegSubmartingale_nonneg θ i (n + 1))
    (htop0 (n + 1)) (integrable_stoppedInDegSubmartingale θ i (n + 1))
  rw [heq_n, heq_n1]
  exact hsumm_n.tsum_le_tsum (fun m => setIntegral_stoppedInDegSubmartingale_piece_le θ i n m hA)
    hsumm_n1

/-- Conditional expectation submartingale inequality for $(M_n^{\mathrm{in}}(i))_{n \ge 0}$
with respect to the stopped filtration $(\mathcal{F}_{S_i + n})_{n \ge 0}$. -/
theorem ae_le_condExp_stoppedInDegSubmartingale (θ : HRNParams) (i m n : ℕ) (hmn : m ≤ n) :
    stoppedInDegSubmartingale θ i m ≤ᵐ[hrnPathLaw θ]
      (hrnPathLaw θ)[stoppedInDegSubmartingale θ i n | birthShiftedFiltration i m] :=
  (submartingale_stoppedInDegSubmartingale θ i).ae_le_condExp hmn

private lemma measurable_piLE_revPath (k : ℕ) :
    @Measurable (ℕ → HRNState) (ℕ → HRNState)
      (MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState) k)
      (MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState) k)
      (fun (ω : ℕ → HRNState) t => (ω t).reverse) := by
  rw [measurable_iff_comap_le, MeasureTheory.Filtration.piLE_eq_comap_frestrictLe,
    MeasurableSpace.comap_comp]
  have hcomp : (Preorder.frestrictLe k ∘ fun (ω : ℕ → HRNState) t => (ω t).reverse) =
      (fun (u : Finset.Iic k → HRNState) j => (u j).reverse) ∘ Preorder.frestrictLe k := rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp
    (measurable_pi_iff.mpr fun j =>
      (measurable_of_countable HRNState.reverse).comp (measurable_pi_apply j)))

private lemma measurable_birthShifted_revPath (i n : ℕ) :
    @Measurable (ℕ → HRNState) (ℕ → HRNState)
      (birthShiftedFiltration i n) (birthShiftedFiltration i n)
      (fun (ω : ℕ → HRNState) t => (ω t).reverse) := by
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)
  let τ : (ℕ → HRNState) → WithTop ℕ := fun ω => birthTime i ω + (n : ℕ∞)
  have hτ : MeasureTheory.IsStoppingTime ℱ τ := isStoppingTime_birthTime_add i n
  intro A hA
  change MeasurableSet[hτ.measurableSpace] A at hA
  change MeasurableSet[hτ.measurableSpace] _
  rw [hτ.measurableSet] at hA ⊢
  refine ⟨?_, fun j => ?_⟩
  · have hmeas_sup : @Measurable (ℕ → HRNState) (ℕ → HRNState) (⨆ t, ℱ t) (⨆ t, ℱ t)
        (fun (ω : ℕ → HRNState) r => (ω r).reverse) := by
      rw [measurable_iff_comap_le, MeasurableSpace.comap_iSup, iSup_le_iff]
      intro t; exact (measurable_iff_comap_le.mp (measurable_piLE_revPath t)).trans (le_iSup ℱ t)
    exact hmeas_sup hA.1
  · have hpre : ((fun (ω : ℕ → HRNState) r => (ω r).reverse) ⁻¹' A) ∩
        {ω | τ ω ≤ WithTop.some j} =
        (fun (ω : ℕ → HRNState) r => (ω r).reverse) ⁻¹' (A ∩ {ω | τ ω ≤ WithTop.some j}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, τ, birthTime_reverse]
    rw [hpre]; exact measurable_piLE_revPath j (hA.2 j)

/-- The stopped out-degree process $(M_n^{\mathrm{out}}(i))_{n \ge 0}$ is a submartingale with
respect to the shifted stopping-time filtration `birthShiftedFiltration i`. -/
theorem submartingale_stoppedOutDegSubmartingale (θ : HRNParams) (i : ℕ) :
    MeasureTheory.Submartingale (stoppedOutDegSubmartingale θ i)
      (birthShiftedFiltration i) (hrnPathLaw θ) := by
  let revPath : (ℕ → HRNState) → (ℕ → HRNState) := fun ω k => (ω k).reverse
  have hrev_meas : Measurable revPath :=
    measurable_pi_iff.mpr fun k =>
      (measurable_of_countable HRNState.reverse).comp (measurable_pi_apply k)
  have hadp : MeasureTheory.StronglyAdapted (birthShiftedFiltration i)
      (stoppedOutDegSubmartingale θ i) := by
    intro n
    have heq : stoppedOutDegSubmartingale θ i n =
        (stoppedInDegSubmartingale θ.swapInOut i n) ∘ revPath :=
      funext fun ω => stoppedOutDegSubmartingale_eq_swapInOut_reverse θ i n ω
    rw [heq]
    exact (stronglyAdapted_stoppedInDegSubmartingale θ.swapInOut i n).comp_measurable
      (measurable_birthShifted_revPath i n)
  have hint : ∀ n, Integrable (stoppedOutDegSubmartingale θ i n) (hrnPathLaw θ) := by
    intro n
    have hm : Measurable (stoppedOutDegSubmartingale θ i n) :=
      (hadp n).measurable.mono ((birthShiftedFiltration i).le n) le_rfl
    refine (integrable_const ((n : ℝ) + 1 + θ.deltaOut)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_isHRNTraj θ] with ω hω
    rw [stoppedOutDegSubmartingale_eq_swapInOut_reverse,
      Real.norm_of_nonneg (stoppedInDegSubmartingale_nonneg θ.swapInOut i n _)]
    have hle := stoppedInDegSubmartingale_le_on_traj θ.swapInOut hω.reverse i n
    rwa [HRNParams.swapInOut_deltaIn] at hle
  refine MeasureTheory.submartingale_of_setIntegral_le_succ hadp hint fun n A hA => ?_
  have hA_rev : MeasurableSet[birthShiftedFiltration i n] (revPath ⁻¹' A) :=
    measurable_birthShifted_revPath i n hA
  have hA_rev_meas : MeasurableSet (revPath ⁻¹' A) := (birthShiftedFiltration i).le n _ hA_rev
  have hrev_inv : revPath ⁻¹' (revPath ⁻¹' A) = A := by ext ω; simp [revPath]
  have hmap_int : ∀ k : ℕ,
      ∫ ω in A, stoppedOutDegSubmartingale θ i k ω ∂(hrnPathLaw θ) =
        ∫ ω' in revPath ⁻¹' A,
          stoppedInDegSubmartingale θ.swapInOut i k ω' ∂(hrnPathLaw θ.swapInOut) := by
    intro k
    have hint_swap : Integrable (stoppedInDegSubmartingale θ.swapInOut i k)
        ((hrnPathLaw θ).map revPath) := by
      rw [hrnPathLaw_map_reverse θ]; exact integrable_stoppedInDegSubmartingale θ.swapInOut i k
    rw [← hrnPathLaw_map_reverse θ,
      setIntegral_map hA_rev_meas hint_swap.1 hrev_meas.aemeasurable, hrev_inv]
    refine setIntegral_congr_ae ((birthShiftedFiltration i).le n A hA)
      (Eventually.of_forall fun ω _ => ?_)
    exact stoppedOutDegSubmartingale_eq_swapInOut_reverse θ i k ω
  rw [hmap_int n, hmap_int (n + 1)]
  exact (submartingale_stoppedInDegSubmartingale θ.swapInOut i).setIntegral_le
    (Nat.le_succ n) hA_rev

/-- Conditional expectation submartingale inequality for $(M_n^{\mathrm{out}}(i))_{n \ge 0}$
with respect to the stopped filtration $(\mathcal{F}_{S_i + n})_{n \ge 0}$. -/
theorem ae_le_condExp_stoppedOutDegSubmartingale (θ : HRNParams) (i m n : ℕ) (hmn : m ≤ n) :
    stoppedOutDegSubmartingale θ i m ≤ᵐ[hrnPathLaw θ]
      (hrnPathLaw θ)[stoppedOutDegSubmartingale θ i n | birthShiftedFiltration i m] :=
  (submartingale_stoppedOutDegSubmartingale θ i).ae_le_condExp hmn

/-! ### Almost-Sure Asymptotics of the Normalizing Product Scale -/

private theorem summable_log_one_add_sub_step (θ : HRNParams) (ω : ℕ → HRNState) :
    Summable (fun k : ℕ =>
      Real.log (1 + stepRatioIn θ k (ω k)) - stepRatioIn θ k (ω k)) := by
  have hsum2 : Summable (fun k : ℕ => (((k : ℝ) + 1) ^ 2)⁻¹) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    simpa [Nat.cast_add_one] using h
  refine hsum2.of_norm_bounded fun k => ?_
  rw [Real.norm_eq_abs]
  have hx_nn := stepRatioIn_nonneg θ k (ω k)
  have hx_sq : (stepRatioIn θ k (ω k)) ^ 2 ≤ (((k : ℝ) + 1) ^ 2)⁻¹ := by
    rw [← inv_pow]; exact pow_le_pow_left₀ hx_nn (stepRatioIn_le_inv θ k (ω k)) 2
  exact (abs_log_one_add_sub_le_sq hx_nn).trans hx_sq

private theorem integral_abs_stepRatioIn_sub_le (θ : HRNParams) (hβ : θ.beta < 1) (k : ℕ) :
    Integrable (fun ω : ℕ → HRNState =>
      |stepRatioIn θ k (ω k) - θ.growthExpIn / ((k : ℝ) + 1)|) (hrnPathLaw θ) ∧
    ∫ ω, |stepRatioIn θ k (ω k) - θ.growthExpIn / ((k : ℝ) + 1)| ∂(hrnPathLaw θ) ≤
      θ.deltaIn / ((k : ℝ) + 1) ^ (3 / 2 : ℝ) := by
  let d : (ℕ → HRNState) → ℝ := fun ω => stepRatioIn θ k (ω k) - θ.growthExpIn / ((k : ℝ) + 1)
  have hd_meas : Measurable d :=
    (measurable_of_countable (fun s : HRNState =>
      stepRatioIn θ k s - θ.growthExpIn / ((k : ℝ) + 1))).comp (measurable_pi_apply k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hd_abs_int : Integrable (fun ω => |d ω|) (hrnPathLaw θ) := by
    refine (integrable_const (2 * θ.deltaIn)).mono'
      (continuous_abs.measurable.comp hd_meas).aestronglyMeasurable ?_
    filter_upwards [ae_isHRNTraj θ] with ω hω
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have hfrac : θ.deltaIn * |(1 - θ.beta) * ((k : ℝ) + 1) - ((ω k).vertexCount : ℝ)| /
        ((k : ℝ) + 1) ^ 2 ≤ θ.deltaIn / ((k : ℝ) + 1) := by
      calc θ.deltaIn * |(1 - θ.beta) * ((k : ℝ) + 1) - ((ω k).vertexCount : ℝ)| /
            ((k : ℝ) + 1) ^ 2
          ≤ θ.deltaIn * ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2 := by
            have := abs_dev_vertexCount_le_on_traj θ hω k; gcongr; exact θ.deltaIn_pos.le
        _ = θ.deltaIn / ((k : ℝ) + 1) := by field_simp [hk1_pos.ne']
    have hdiv1 : θ.deltaIn / ((k : ℝ) + 1) ≤ 2 * θ.deltaIn := by
      have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      linarith [div_le_self θ.deltaIn_pos.le hk1_ge1, θ.deltaIn_pos]
    exact (stepRatioIn_sub_growthExpIn_abs_le θ hβ k (ω k)).trans (hfrac.trans hdiv1)
  refine ⟨hd_abs_int, ?_⟩
  let c : ℝ := θ.deltaIn / ((k : ℝ) + 1) ^ 2
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity [θ.deltaIn_pos]
  have hdev_meas : Measurable
      (fun ω : ℕ → HRNState => |(1 - θ.beta) * ((k : ℝ) + 1) - ((ω k).vertexCount : ℝ)|) :=
    (measurable_of_countable (fun s : HRNState =>
      |(1 - θ.beta) * ((k : ℝ) + 1) - (s.vertexCount : ℝ)|)).comp (measurable_pi_apply k)
  have hdev_int : Integrable
      (fun ω : ℕ → HRNState => |(1 - θ.beta) * ((k : ℝ) + 1) - ((ω k).vertexCount : ℝ)|)
      (hrnPathLaw θ) := by
    refine (integrable_const ((k : ℝ) + 1)).mono' hdev_meas.aestronglyMeasurable ?_
    filter_upwards [ae_isHRNTraj θ] with ω hω
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact abs_dev_vertexCount_le_on_traj θ hω k
  have hpt : ∀ ω, |d ω| ≤ c * |(1 - θ.beta) * ((k : ℝ) + 1) - ((ω k).vertexCount : ℝ)| :=
    fun ω => by
      have heq : θ.deltaIn * |(1 - θ.beta) * ((k : ℝ) + 1) - ((ω k).vertexCount : ℝ)| /
          ((k : ℝ) + 1) ^ 2 = c * |(1 - θ.beta) * ((k : ℝ) + 1) - ((ω k).vertexCount : ℝ)| := by
        dsimp only [c]; ring
      linarith [stepRatioIn_sub_growthExpIn_abs_le θ hβ k (ω k)]
  calc
    ∫ ω, |d ω| ∂(hrnPathLaw θ)
      ≤ ∫ ω, c * |(1 - θ.beta) * ((k : ℝ) + 1) - ((ω k).vertexCount : ℝ)| ∂(hrnPathLaw θ) :=
        integral_mono hd_abs_int (hdev_int.const_mul c) hpt
    _ = c * ∫ ω, |(1 - θ.beta) * ((k : ℝ) + 1) - ((ω k).vertexCount : ℝ)| ∂(hrnPathLaw θ) :=
        integral_const_mul c _
    _ ≤ c * Real.sqrt ((k : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (integral_abs_dev_vertexCount_le θ k) hc_nn
    _ = θ.deltaIn / ((k : ℝ) + 1) ^ (3 / 2 : ℝ) := by
        dsimp only [c]
        have hpow : ((k : ℝ) + 1) ^ (2 : ℕ) =
            ((k : ℝ) + 1) ^ (3 / 2 : ℝ) * Real.sqrt ((k : ℝ) + 1) := by
          rw [← Real.rpow_natCast, show ((2 : ℕ) : ℝ) = 3 / 2 + 1 / 2 by norm_num,
            Real.rpow_add hk1_pos, Real.sqrt_eq_rpow]
        rw [hpow]
        field_simp [(Real.rpow_pos_of_pos hk1_pos _).ne', (Real.sqrt_pos.mpr hk1_pos).ne']

private theorem ae_summable_step_sub_growthExpIn (θ : HRNParams) (hβ : θ.beta < 1) :
    ∀ᵐ ω ∂(hrnPathLaw θ),
      Summable (fun k : ℕ => stepRatioIn θ k (ω k) - θ.growthExpIn / ((k : ℝ) + 1)) := by
  let d : ℕ → (ℕ → HRNState) → ℝ := fun k ω =>
    stepRatioIn θ k (ω k) - θ.growthExpIn / ((k : ℝ) + 1)
  have hd_meas : ∀ k : ℕ, Measurable (d k) := fun k =>
    (measurable_of_countable (fun s : HRNState =>
      stepRatioIn θ k s - θ.growthExpIn / ((k : ℝ) + 1))).comp (measurable_pi_apply k)
  have hsum_32 : Summable (fun k : ℕ => θ.deltaIn / ((k : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
    have hb : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
      (summable_nat_add_iff 1).mpr
        (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))
    have heq : (fun k : ℕ => θ.deltaIn / ((k : ℝ) + 1) ^ (3 / 2 : ℝ)) =
        fun k : ℕ => θ.deltaIn * (((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
      funext fun k => by rw [Nat.cast_add_one, div_eq_mul_inv]
    rw [heq]; exact hb.mul_left θ.deltaIn
  have hsum_int : Summable (fun k : ℕ => ∫ ω, |d k ω| ∂(hrnPathLaw θ)) :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => abs_nonneg _)
      (fun k => (integral_abs_stepRatioIn_sub_le θ hβ k).2) hsum_32
  have htsum_eq : (∑' k : ℕ, ENNReal.ofReal (∫ ω, |d k ω| ∂(hrnPathLaw θ))) =
      ENNReal.ofReal (∑' k : ℕ, ∫ ω, |d k ω| ∂(hrnPathLaw θ)) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg fun _ => abs_nonneg _) hsum_int).symm
  have hlint_ne_top : (∫⁻ ω, ∑' k : ℕ, ‖d k ω‖ₑ ∂(hrnPathLaw θ)) ≠ ⊤ := by
    rw [lintegral_tsum fun k => (hd_meas k).eNorm.aemeasurable]
    have hcongr : (∑' k : ℕ, ∫⁻ ω, ‖d k ω‖ₑ ∂(hrnPathLaw θ)) =
        ∑' k : ℕ, ENNReal.ofReal (∫ ω, |d k ω| ∂(hrnPathLaw θ)) := by
      refine tsum_congr fun k => ?_
      dsimp only [d]; simp_rw [Real.eNorm_eq_ofReal_abs]
      exact (ofReal_integral_eq_lintegral_ofReal (integral_abs_stepRatioIn_sub_le θ hβ k).1
        (Eventually.of_forall fun _ => abs_nonneg _)).symm
    rw [hcongr, htsum_eq]; exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ ω ∂(hrnPathLaw θ), (∑' k : ℕ, ‖d k ω‖ₑ) < ⊤ :=
    ae_lt_top (Measurable.tsum fun k => (hd_meas k).eNorm) hlint_ne_top
  filter_upwards [hae] with ω hω
  exact summable_norm_iff.mp (NNReal.summable_coe.mpr
    (ENNReal.tsum_coe_ne_top_iff_summable.mp hω.ne))

/-- Almost-sure polynomial scaling limit for the normalizing product scale: there exists a
strictly positive measurable random variable $W$ such that
$\mathrm{prodScaleIn}(\bm{\theta}, n) / n^{C_1} \to W$ almost surely as $n \to \infty$
whenever $\beta < 1$. -/
theorem ae_tendsto_prodScaleIn_div_rpow (θ : HRNParams) (hβ : θ.beta < 1) :
    ∃ W : (ℕ → HRNState) → ℝ, Measurable W ∧ (∀ ω, 0 < W ω) ∧
      ∀ᵐ ω ∂(hrnPathLaw θ),
        Filter.Tendsto (fun n : ℕ => prodScaleIn θ n ω / ((n : ℝ) ^ θ.growthExpIn))
          Filter.atTop (nhds (W ω)) := by
  let t₁ : ℕ → (ℕ → HRNState) → ℝ := fun k ω =>
    Real.log (1 + stepRatioIn θ k (ω k)) - stepRatioIn θ k (ω k)
  let t₂ : ℕ → (ℕ → HRNState) → ℝ := fun k ω =>
    stepRatioIn θ k (ω k) - θ.growthExpIn / ((k : ℝ) + 1)
  have ht₁_meas : ∀ k : ℕ, Measurable (t₁ k) := fun k =>
    (measurable_of_countable (fun s : HRNState =>
      Real.log (1 + stepRatioIn θ k s) - stepRatioIn θ k s)).comp (measurable_pi_apply k)
  have ht₂_meas : ∀ k : ℕ, Measurable (t₂ k) := fun k =>
    (measurable_of_countable (fun s : HRNState =>
      stepRatioIn θ k s - θ.growthExpIn / ((k : ℝ) + 1))).comp (measurable_pi_apply k)
  let S₁ : (ℕ → HRNState) → ℝ := fun ω => ∑' k : ℕ, t₁ k ω
  let S₂ : (ℕ → HRNState) → ℝ := fun ω => ∑' k : ℕ, t₂ k ω
  let W : (ℕ → HRNState) → ℝ := fun ω =>
    Real.exp (S₁ ω + S₂ ω + θ.growthExpIn * Real.eulerMascheroniConstant)
  have hW_meas : Measurable W :=
    ((Measurable.tsum ht₁_meas).add (Measurable.tsum ht₂_meas) |>.add measurable_const).exp
  refine ⟨W, hW_meas, fun ω => Real.exp_pos _, ?_⟩
  have hharm : Tendsto (fun n : ℕ =>
      θ.growthExpIn * ((∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹) - Real.log (n : ℝ)))
      atTop (nhds (θ.growthExpIn * Real.eulerMascheroniConstant)) := by
    have hcast : (fun n : ℕ =>
        θ.growthExpIn * ((∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹) - Real.log (n : ℝ))) =
        fun n : ℕ => θ.growthExpIn * ((harmonic n : ℝ) - Real.log (n : ℝ)) := by
      funext n; congr 2; rw [harmonic, Rat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Rat.cast_inv, Rat.cast_natCast, Nat.cast_add_one]
    rw [hcast]; exact Real.tendsto_harmonic_sub_log.const_mul θ.growthExpIn
  filter_upwards [ae_summable_step_sub_growthExpIn θ hβ] with ω hsum₂
  have hlim₁ : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, t₁ k ω) atTop (nhds (S₁ ω)) :=
    (summable_log_one_add_sub_step θ ω).hasSum.tendsto_sum_nat
  have hlim₂ : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, t₂ k ω) atTop (nhds (S₂ ω)) :=
    hsum₂.hasSum.tendsto_sum_nat
  have hlim_exp := (Real.continuous_exp.tendsto _).comp ((hlim₁.add hlim₂).add hharm)
  refine hlim_exp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hlog_prod : Real.log (prodScaleIn θ n ω) =
      ∑ k ∈ Finset.range n, Real.log (1 + stepRatioIn θ k (ω k)) := by
    rw [prodScaleIn_def]
    exact Real.log_prod fun k _ => by linarith [one_le_prodScaleIn_factor θ k (ω k)]
  have hsum_id : (∑ k ∈ Finset.range n, t₁ k ω) + (∑ k ∈ Finset.range n, t₂ k ω) +
      θ.growthExpIn * ((∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹) - Real.log (n : ℝ)) =
      Real.log (prodScaleIn θ n ω) - θ.growthExpIn * Real.log (n : ℝ) := by
    rw [hlog_prod, ← Finset.sum_add_distrib]
    have hcombine : ∑ k ∈ Finset.range n, (t₁ k ω + t₂ k ω) =
        (∑ k ∈ Finset.range n, Real.log (1 + stepRatioIn θ k (ω k))) -
          θ.growthExpIn * ∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹ := by
      have hterm : ∀ k ∈ Finset.range n, t₁ k ω + t₂ k ω =
          Real.log (1 + stepRatioIn θ k (ω k)) - θ.growthExpIn * ((k : ℝ) + 1)⁻¹ := fun k _ => by
        dsimp only [t₁, t₂]; rw [div_eq_mul_inv]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hcombine]; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  dsimp only [Function.comp_apply]
  rw [hsum_id, Real.exp_sub, Real.exp_log (prodScaleIn_pos θ n ω),
    mul_comm θ.growthExpIn (Real.log (n : ℝ)), ← Real.rpow_def_of_pos hn_pos]

/-! ### Almost-Sure Convergence of Scaled In- and Out-Degrees (Theorem 2) -/

/-- Almost-sure convergence of scaled in-degrees: for every fixed vertex index $i \ge 1$,
there exists a measurable finite random variable $\zeta_i$ such that
$D_i^{\mathrm{in}}(n) / n^{C_1} \to \zeta_i$ almost surely as $n \to \infty$ whenever $p > 0$
and $\beta < 1$. -/
theorem ae_tendsto_inDegree_div_rpow (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1)
    (i : ℕ) (hi : 1 ≤ i) :
    ∃ ζ : (ℕ → HRNState) → ℝ, Measurable ζ ∧
      ∀ᵐ ω ∂(hrnPathLaw θ),
        Filter.Tendsto (fun n : ℕ => ((ω n).inDegree i : ℝ) / ((n : ℝ) ^ θ.growthExpIn))
          Filter.atTop (nhds (ζ ω)) := by
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)
  let L : (ℕ → HRNState) → ℝ := ℱ.limitProcess (inDegSubmartingale θ i) (hrnPathLaw θ)
  have hL_meas : Measurable L := ℱ.stronglyMeasurable_limit_process'.measurable
  have hL_ae := ae_tendsto_inDegSubmartingale θ hp hβ hi
  by_cases hab : 0 < θ.alpha + θ.beta
  · obtain ⟨W, hW_meas, _, hW_ae⟩ := ae_tendsto_prodScaleIn_div_rpow θ hβ
    refine ⟨fun ω => L ω * W ω, hL_meas.mul hW_meas, ?_⟩
    have hC1_pos : 0 < θ.growthExpIn := by
      rw [θ.growthExpIn_def]
      have hden : 0 < 1 + θ.deltaIn * (1 - θ.beta) := by
        have := mul_pos θ.deltaIn_pos (θ.one_sub_beta_pos hβ); linarith
      exact div_pos (mul_pos hab hp) hden
    have hrpow_atTop : Tendsto (fun n : ℕ => (n : ℝ) ^ θ.growthExpIn) atTop atTop :=
      (tendsto_rpow_atTop hC1_pos).comp tendsto_natCast_atTop_atTop
    have hdelta_zero : Tendsto (fun n : ℕ => θ.deltaIn / ((n : ℝ) ^ θ.growthExpIn))
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hrpow_atTop
    filter_upwards [hL_ae, hW_ae, ae_tendsto_vertexCount_atTop θ hβ] with ω hLω hWω hVω
    have hsub := (hLω.mul hWω).sub hdelta_zero
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hVω.eventually (Filter.eventually_ge_atTop i)]
      with n hn hvi
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hN_pos : 0 < (n : ℝ) ^ θ.growthExpIn := Real.rpow_pos_of_pos hn_pos _
    have hP_pos : 0 < prodScaleIn θ n ω := prodScaleIn_pos θ n ω
    rw [inDegSubmartingale_def, ite_eq_left_iff.mpr (fun h => absurd hvi h), mul_one]
    field_simp [hP_pos.ne', hN_pos.ne']; ring
  · have hab0 : θ.alpha + θ.beta = 0 := le_antisymm (not_lt.mp hab) θ.alpha_add_beta_nonneg
    have hC1_zero : θ.growthExpIn = 0 := by simp [θ.growthExpIn_def, hab0]
    refine ⟨fun ω => L ω - θ.deltaIn, hL_meas.sub measurable_const, ?_⟩
    filter_upwards [hL_ae, ae_tendsto_vertexCount_atTop θ hβ] with ω hLω hVω
    refine (hLω.sub tendsto_const_nhds).congr' ?_
    filter_upwards [hVω.eventually (Filter.eventually_ge_atTop i)] with n hvi
    have hP_one : prodScaleIn θ n ω = 1 := by
      rw [prodScaleIn_def]; exact Finset.prod_eq_one fun k _ => by simp [hab0]
    rw [hC1_zero, Real.rpow_zero, div_one, inDegSubmartingale_def, hP_one, div_one,
      ite_eq_left_iff.mpr (fun h => absurd hvi h), mul_one]
    ring

/-- Almost-sure convergence of scaled out-degrees: for every fixed vertex index $i \ge 1$,
there exists a measurable finite random variable $\xi_i$ such that
$D_i^{\mathrm{out}}(n) / n^{C_2} \to \xi_i$ almost surely as $n \to \infty$ whenever $p > 0$
and $\beta < 1$. -/
theorem ae_tendsto_outDegree_div_rpow (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1)
    (i : ℕ) (hi : 1 ≤ i) :
    ∃ ξ : (ℕ → HRNState) → ℝ, Measurable ξ ∧
      ∀ᵐ ω ∂(hrnPathLaw θ),
        Filter.Tendsto (fun n : ℕ => ((ω n).outDegree i : ℝ) / ((n : ℝ) ^ θ.growthExpOut))
          Filter.atTop (nhds (ξ ω)) := by
  obtain ⟨ζ', hζ'_meas, hζ'_ae⟩ :=
    ae_tendsto_inDegree_div_rpow θ.swapInOut (by simpa using hp) (by simpa using hβ) i hi
  let revPath : (ℕ → HRNState) → (ℕ → HRNState) := fun ω k => (ω k).reverse
  have hrev_meas : Measurable revPath :=
    measurable_pi_iff.mpr fun k =>
      (measurable_of_countable HRNState.reverse).comp (measurable_pi_apply k)
  let f : ℕ → (ℕ → HRNState) → ℝ := fun n ω' =>
    ((ω' n).inDegree i : ℝ) / ((n : ℝ) ^ θ.swapInOut.growthExpIn)
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n =>
    ((measurable_of_countable (fun s : HRNState => (s.inDegree i : ℝ))).comp
      (measurable_pi_apply n)).div measurable_const
  have hS_meas : MeasurableSet {ω' | Tendsto (fun n => f n ω') atTop (nhds (ζ' ω'))} :=
    MeasureTheory.measurableSet_tendsto_fun hf_meas hζ'_meas
  have hae_rev : ∀ᵐ ω ∂(hrnPathLaw θ),
      Tendsto (fun n => f n (revPath ω)) atTop (nhds (ζ' (revPath ω))) := by
    rw [← hrnPathLaw_map_reverse θ] at hζ'_ae
    exact (ae_map_iff hrev_meas.aemeasurable hS_meas).mp hζ'_ae
  refine ⟨fun ω => ζ' (revPath ω), hζ'_meas.comp hrev_meas, ?_⟩
  filter_upwards [hae_rev] with ω hω
  refine hω.congr fun n => ?_
  dsimp only [f, revPath]; rw [HRNState.inDegree_reverse, θ.growthExpOut_eq_swapInOut]

/-- Joint almost-sure convergence of scaled in- and out-degrees for a fixed vertex index $i \ge 1$:
there exist measurable finite random variables $\zeta_i$ and $\xi_i$ such that
$\left(D_i^{\mathrm{in}}(n) / n^{C_1}, D_i^{\mathrm{out}}(n) / n^{C_2}\right) \to (\zeta_i, \xi_i)$
almost surely as $n \to \infty$ whenever $p > 0$ and $\beta < 1$. -/
theorem thm_mtg (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1) (i : ℕ) (hi : 1 ≤ i) :
    ∃ ζ ξ : (ℕ → HRNState) → ℝ, Measurable ζ ∧ Measurable ξ ∧
      ∀ᵐ ω ∂(hrnPathLaw θ),
        Filter.Tendsto
          (fun n : ℕ =>
            (((ω n).inDegree i : ℝ) / ((n : ℝ) ^ θ.growthExpIn),
             ((ω n).outDegree i : ℝ) / ((n : ℝ) ^ θ.growthExpOut)))
          Filter.atTop (nhds (ζ ω, ξ ω)) := by
  obtain ⟨ζ, hζ_meas, hζ_ae⟩ := ae_tendsto_inDegree_div_rpow θ hp hβ i hi
  obtain ⟨ξ, hξ_meas, hξ_ae⟩ := ae_tendsto_outDegree_div_rpow θ hp hβ i hi
  refine ⟨ζ, ξ, hζ_meas, hξ_meas, ?_⟩
  filter_upwards [hζ_ae, hξ_ae] with ω h1 h2
  exact h1.prodMk_nhds h2

/-! ### Almost-Sure Convergence of Stopped Degree Submartingales -/

private lemma prodScaleIn_add (θ : HRNParams) (s₀ n : ℕ) (ω : ℕ → HRNState) :
    prodScaleIn θ (s₀ + n) ω = prodScaleIn θ s₀ ω * shiftedProdIn θ s₀ n ω := by
  simp only [prodScaleIn_def, shiftedProdIn, Finset.prod_range_add]

private lemma stoppedInDegSubmartingale_eq_mul_inDegSubmartingale (θ : HRNParams)
    {ω : ℕ → HRNState} (hω : IsHRNTraj ω) {i s₀ : ℕ} (hb : birthTime i ω = (s₀ : ℕ∞))
    (n : ℕ) :
    stoppedInDegSubmartingale θ i n ω =
      prodScaleIn θ s₀ ω * inDegSubmartingale θ i (s₀ + n) ω := by
  have hvm : (ω s₀).vertexCount = i := vertexCount_eq_of_birthTime_eq_natCast hb
  have hi_le : i ≤ (ω (s₀ + n)).vertexCount :=
    hvm ▸ hω.vertexCount_mono (Nat.le_add_right s₀ n)
  rw [stoppedInDegSubmartingale_of_birthTime_eq θ hb, inDegSubmartingale_def,
    ite_eq_left_iff.mpr (fun h => absurd hi_le h), mul_one, prodScaleIn_add]
  have hP0 : 0 < prodScaleIn θ s₀ ω := prodScaleIn_pos θ s₀ ω
  rw [← mul_div_assoc, mul_div_mul_left _ _ hP0.ne']

private lemma measurable_piecewise_birthTime (i : ℕ) (g : ℕ → (ℕ → HRNState) → ℝ)
    (hg : ∀ k : ℕ, Measurable (g k)) :
    Measurable (fun ω : ℕ → HRNState =>
      if birthTime i ω ≠ ⊤ then g (birthTime i ω).toNat ω else 0) := by
  let E : ℕ → Set (ℕ → HRNState) := fun k => {ω | birthTime i ω = (k : ℕ∞)}
  have hE : ∀ k : ℕ, MeasurableSet (E k) := fun k =>
    (isStoppingTime_birthTime i).measurableSpace_le (E k)
      ((isStoppingTime_birthTime i).measurableSet_eq' k)
  have hmem_top : ∀ ω, birthTime i ω = ⊤ → ∀ k, ω ∉ E k := fun ω hb k hk =>
    ENat.top_ne_natCast k (hb.symm.trans hk)
  have hmem_coe : ∀ ω (k m : ℕ), birthTime i ω = (k : ℕ∞) → ω ∈ E m → m = k :=
    fun ω k m hbk hbm => Nat.cast_inj.mp (hbm.symm.trans hbk)
  intro B hB
  by_cases h0 : (0 : ℝ) ∈ B
  · have heq : (fun ω : ℕ → HRNState =>
        if birthTime i ω ≠ ⊤ then g (birthTime i ω).toNat ω else 0) ⁻¹' B =
        (⋃ k : ℕ, E k)ᶜ ∪ ⋃ k : ℕ, (E k ∩ (g k ⁻¹' B)) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_inter_iff]
      cases hb : birthTime i ω with
      | top =>
        rw [ite_eq_right_iff.mpr (fun h => absurd rfl h)]
        exact iff_of_true h0 (Or.inl fun ⟨k, hk⟩ => hmem_top ω hb k hk)
      | coe k =>
        rw [ite_eq_left_iff.mpr (fun h => absurd (ENat.natCast_ne_top k) h), ENat.toNat_natCast]
        constructor
        · intro hgB; exact Or.inr ⟨k, hb, hgB⟩
        · rintro (hnot | ⟨m, hm, hgB⟩)
          · exact False.elim (hnot ⟨k, hb⟩)
          · exact (hmem_coe ω k m hb hm) ▸ hgB
    rw [heq]
    exact (MeasurableSet.iUnion hE).compl.union
      (MeasurableSet.iUnion fun k => (hE k).inter (hg k hB))
  · have heq : (fun ω : ℕ → HRNState =>
        if birthTime i ω ≠ ⊤ then g (birthTime i ω).toNat ω else 0) ⁻¹' B =
        ⋃ k : ℕ, (E k ∩ (g k ⁻¹' B)) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
      cases hb : birthTime i ω with
      | top =>
        rw [ite_eq_right_iff.mpr (fun h => absurd rfl h)]
        exact iff_of_false h0 (fun ⟨k, hk, _⟩ => hmem_top ω hb k hk)
      | coe k =>
        rw [ite_eq_left_iff.mpr (fun h => absurd (ENat.natCast_ne_top k) h), ENat.toNat_natCast]
        exact ⟨fun hgB => ⟨k, hb, hgB⟩, fun ⟨m, hm, hgB⟩ => (hmem_coe ω k m hb hm) ▸ hgB⟩
    rw [heq]
    exact MeasurableSet.iUnion fun k => (hE k).inter (hg k hB)

/-- Almost-sure martingale convergence of the stopped in-degree submartingale
$M_n^{\mathrm{in}}(i)$ indexed from the vertex creation stopping time $S_i$ whenever $p > 0$,
$\beta < 1$, and $i \ge 1$. -/
theorem ae_tendsto_stoppedInDegSubmartingale (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1)
    (i : ℕ) (hi : 1 ≤ i) :
    ∃ L : (ℕ → HRNState) → ℝ, Measurable L ∧
      ∀ᵐ ω ∂(hrnPathLaw θ),
        Filter.Tendsto (fun n : ℕ => stoppedInDegSubmartingale θ i n ω)
          Filter.atTop (nhds (L ω)) := by
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)
  let L₀ : (ℕ → HRNState) → ℝ := ℱ.limitProcess (inDegSubmartingale θ i) (hrnPathLaw θ)
  have hL₀_meas : Measurable L₀ := ℱ.stronglyMeasurable_limit_process'.measurable
  let L : (ℕ → HRNState) → ℝ := fun ω =>
    if birthTime i ω ≠ ⊤ then prodScaleIn θ (birthTime i ω).toNat ω * L₀ ω else 0
  have hL_meas : Measurable L :=
    measurable_piecewise_birthTime i (fun k ω => prodScaleIn θ k ω * L₀ ω) fun k =>
      (measurable_prodScaleIn θ k).mul hL₀_meas
  refine ⟨L, hL_meas, ?_⟩
  filter_upwards [ae_isHRNTraj θ, birthTime_lt_top_ae θ hβ i hi,
    ae_tendsto_inDegSubmartingale θ hp hβ hi] with ω hω hbirth hlim
  cases hb : birthTime i ω with
  | top => exact absurd hb hbirth
  | coe s₀ =>
    have hne : birthTime i ω ≠ ⊤ := hb ▸ ENat.natCast_ne_top s₀
    have hto : (birthTime i ω).toNat = s₀ := by rw [hb, ENat.toNat_natCast]
    have hLω : L ω = prodScaleIn θ s₀ ω * L₀ ω := by
      dsimp only [L]
      rw [ite_eq_left_iff.mpr (fun h => absurd hne h), hto]
    have hshift : Tendsto (fun n : ℕ => inDegSubmartingale θ i (s₀ + n) ω)
        atTop (nhds (L₀ ω)) :=
      ((tendsto_add_atTop_iff_nat s₀).mpr hlim).congr (fun n => by rw [Nat.add_comm])
    have hmul := hshift.const_mul (prodScaleIn θ s₀ ω)
    rw [← hLω] at hmul
    exact hmul.congr fun n => (stoppedInDegSubmartingale_eq_mul_inDegSubmartingale θ hω hb n).symm

/-- Almost-sure martingale convergence of the stopped out-degree submartingale
$M_n^{\mathrm{out}}(i)$ indexed from the vertex creation stopping time $S_i$ whenever $p > 0$,
$\beta < 1$, and $i \ge 1$. -/
theorem ae_tendsto_stoppedOutDegSubmartingale (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1)
    (i : ℕ) (hi : 1 ≤ i) :
    ∃ L : (ℕ → HRNState) → ℝ, Measurable L ∧
      ∀ᵐ ω ∂(hrnPathLaw θ),
        Filter.Tendsto (fun n : ℕ => stoppedOutDegSubmartingale θ i n ω)
          Filter.atTop (nhds (L ω)) := by
  obtain ⟨L', hL'_meas, hL'_ae⟩ := ae_tendsto_stoppedInDegSubmartingale θ.swapInOut
    (θ.swapInOut_p.symm ▸ hp) (θ.swapInOut_beta.symm ▸ hβ) i hi
  let revPath : (ℕ → HRNState) → (ℕ → HRNState) := fun ω k => (ω k).reverse
  have hrev_meas : Measurable revPath :=
    measurable_pi_iff.mpr fun k =>
      (measurable_of_countable HRNState.reverse).comp (measurable_pi_apply k)
  let f : ℕ → (ℕ → HRNState) → ℝ := fun n ω' => stoppedInDegSubmartingale θ.swapInOut i n ω'
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n =>
    (stronglyAdapted_stoppedInDegSubmartingale θ.swapInOut i n).measurable.mono
      ((birthShiftedFiltration i).le n) le_rfl
  have hS_meas : MeasurableSet {ω' | Tendsto (fun n => f n ω') atTop (nhds (L' ω'))} :=
    MeasureTheory.measurableSet_tendsto_fun hf_meas hL'_meas
  have hae_rev : ∀ᵐ ω ∂(hrnPathLaw θ),
      Tendsto (fun n => f n (revPath ω)) atTop (nhds (L' (revPath ω))) := by
    rw [← hrnPathLaw_map_reverse θ] at hL'_ae
    exact (ae_map_iff hrev_meas.aemeasurable hS_meas).mp hL'_ae
  refine ⟨fun ω => L' (revPath ω), hL'_meas.comp hrev_meas, ?_⟩
  filter_upwards [hae_rev] with ω hω
  exact hω.congr fun n => (stoppedOutDegSubmartingale_eq_swapInOut_reverse θ i n ω).symm

end

end Papers.arxiv_2101_04611
