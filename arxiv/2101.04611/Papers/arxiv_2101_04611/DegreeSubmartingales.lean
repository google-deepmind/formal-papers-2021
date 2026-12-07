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
public import Mathlib.Probability.Martingale.Convergence
public import Papers.arxiv_2101_04611.Model
public import Papers.arxiv_2101_04611.VertexProcess
public import Papers.arxiv_2101_04611.ExpectedDegrees

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Preferential-Attachment Product Scales and Normalized In-Degree Submartingales

This module formalizes the deterministic-time preferential-attachment product scales and the
normalized in-degree submartingale $\overline{M}_n^{\mathrm{in}}(i)$, including its exact
one-step conditional expectation inequality, uniform $L^1$ boundedness, and almost-sure
martingale convergence for directed hybrid random networks (Section 3.2 and Appendix B of Wang
and Zhang) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.04611».HRNParams.growthExpOut_strictMono_p`: strict reduction of the
  out-degree growth exponent $C_2$ when uniform attachment is mixed in ($p < 1$).
* `Papers.«arxiv-2101.04611».condExp_indicator_inDegree_inc_ge_piLE`,
  `Papers.«arxiv-2101.04611».condExp_indicator_outDegree_inc_ge_piLE`: one-step conditional
  increment lower bounds for existing vertices $i \in V_n$.
* `Papers.«arxiv-2101.04611».prodScaleIn`, `Papers.«arxiv-2101.04611».prodScaleOut`:
  preferential-attachment product scales normalizing the in-degree and out-degree processes.
* `Papers.«arxiv-2101.04611».inDegSubmartingale`,
  `Papers.«arxiv-2101.04611».submartingale_inDegSubmartingale`,
  `Papers.«arxiv-2101.04611».exists_bound_eLpNorm_inDegSubmartingale`,
  `Papers.«arxiv-2101.04611».ae_tendsto_inDegSubmartingale`: deterministic-time normalized
  in-degree submartingale $\overline{M}_n^{\mathrm{in}}(i)$, uniform $L^1$ boundedness, and
  almost-sure martingale convergence.

## Source correspondence

* Section 3.1 (comparison of $C_1, C_2$ with the pure preferential-attachment case $p = 1$) and
  Section 3.2 (conditional increment lower bound, Equations (6)–(7), and Theorem 2) in
  `HRN-arxiv.tex` (`arXiv:2101.04611v2`).
* Appendix B, deterministic-time submartingale $L^1$ bound and Doob martingale convergence.

## Source discrepancies

None.
-/

public section

namespace Papers.arxiv_2101_04611

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ### Measurability and Elementary Step-Ratio Helpers -/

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

private lemma birthCoeff_nonneg (θ : HRNParams) :
    0 ≤ θ.alpha * θ.deltaIn + θ.gamma * (1 + θ.deltaIn) :=
  add_nonneg (mul_nonneg θ.alpha_nonneg θ.deltaIn_pos.le)
    (mul_nonneg θ.gamma_nonneg (by linarith [θ.deltaIn_pos]))

private lemma attachRemCoeff_nonneg (θ : HRNParams) : 0 ≤ (θ.alpha + θ.beta) * (1 - θ.p) :=
  mul_nonneg θ.alpha_add_beta_nonneg θ.one_sub_p_nonneg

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

private lemma stepRatioIn_ge_of_traj (θ : HRNParams) {ω : ℕ → HRNState} (hω : IsHRNTraj ω)
    (k : ℕ) :
    (θ.p * (θ.alpha + θ.beta) / (1 + θ.deltaIn)) * ((k : ℝ) + 1)⁻¹ ≤ stepRatioIn θ k (ω k) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hv : (0 : ℝ) < (ω k).vertexCount := Nat.cast_pos.mpr (ω k).vertexCount_pos
  have hv_le : ((ω k).vertexCount : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hω.vertexCount_le k
  have hden_pos : 0 < (k : ℝ) + 1 + θ.deltaIn * ((ω k).vertexCount : ℝ) := by
    have : 0 < θ.deltaIn * ((ω k).vertexCount : ℝ) := mul_pos θ.deltaIn_pos hv; positivity
  have hden_le : (k : ℝ) + 1 + θ.deltaIn * ((ω k).vertexCount : ℝ) ≤
      (1 + θ.deltaIn) * ((k : ℝ) + 1) := by nlinarith [θ.deltaIn_pos]
  have hdiv := div_le_div_of_nonneg_left
    (mul_nonneg θ.p_nonneg θ.alpha_add_beta_nonneg) hden_pos hden_le
  have h1d : (1 + θ.deltaIn : ℝ) ≠ 0 := by linarith [θ.deltaIn_pos]
  dsimp only [stepRatioIn]
  have halg : θ.p * (θ.alpha + θ.beta) / ((1 + θ.deltaIn) * ((k : ℝ) + 1)) =
      (θ.p * (θ.alpha + θ.beta) / (1 + θ.deltaIn)) * ((k : ℝ) + 1)⁻¹ := by
    field_simp [h1d, hk1.ne']
  linarith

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

/-! ### Deterministic-Time Product Scales and Normalized In-Degree Submartingale -/

/-- Deterministic-time preferential-attachment product scale
$\prod_{k = 0}^{n - 1} \left(1 + \frac{p(\alpha + \beta)}{k + 1 + \delta_{\mathrm{in}} |V_k|}
\right)$ normalizing the in-degree submartingale. -/
def prodScaleIn (θ : HRNParams) (n : ℕ) (ω : ℕ → HRNState) : ℝ :=
  ∏ k ∈ Finset.range n,
    (1 + θ.p * (θ.alpha + θ.beta) / ((k : ℝ) + 1 + θ.deltaIn * ((ω k).vertexCount : ℝ)))

theorem prodScaleIn_def (θ : HRNParams) (n : ℕ) (ω : ℕ → HRNState) :
    prodScaleIn θ n ω = ∏ k ∈ Finset.range n,
      (1 + θ.p * (θ.alpha + θ.beta) /
        ((k : ℝ) + 1 + θ.deltaIn * ((ω k).vertexCount : ℝ))) := (rfl)

@[simp]
theorem prodScaleIn_zero (θ : HRNParams) (ω : ℕ → HRNState) : prodScaleIn θ 0 ω = 1 := by
  simp [prodScaleIn]

theorem prodScaleIn_succ (θ : HRNParams) (n : ℕ) (ω : ℕ → HRNState) :
    prodScaleIn θ (n + 1) ω = prodScaleIn θ n ω *
      (1 + θ.p * (θ.alpha + θ.beta) /
        ((n : ℝ) + 1 + θ.deltaIn * ((ω n).vertexCount : ℝ))) := by
  simp [prodScaleIn, Finset.prod_range_succ]

private lemma one_le_prodScaleIn_factor (θ : HRNParams) (k : ℕ) (s : HRNState) :
    1 ≤ 1 + θ.p * (θ.alpha + θ.beta) / ((k : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ)) :=
  le_add_of_nonneg_right (stepRatioIn_nonneg θ k s)

theorem one_le_prodScaleIn (θ : HRNParams) (n : ℕ) (ω : ℕ → HRNState) :
    1 ≤ prodScaleIn θ n ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prodScaleIn_succ]
    exact one_le_mul_of_one_le_of_one_le ih (one_le_prodScaleIn_factor θ n (ω n))

theorem prodScaleIn_pos (θ : HRNParams) (n : ℕ) (ω : ℕ → HRNState) : 0 < prodScaleIn θ n ω :=
  zero_lt_one.trans_le (one_le_prodScaleIn θ n ω)

theorem measurable_prodScaleIn (θ : HRNParams) (n : ℕ) : Measurable (prodScaleIn θ n) := by
  have heq : prodScaleIn θ n = fun ω => ∏ k ∈ Finset.range n, (1 + stepRatioIn θ k (ω k)) := rfl
  rw [heq]
  exact measurable_finset_prod (Finset.range n) fun k _ =>
    (measurable_of_countable (fun s : HRNState => 1 + stepRatioIn θ k s)).comp
      (measurable_pi_apply k)

theorem measurable_piLE_prodScaleIn_succ (θ : HRNParams) (n : ℕ) :
    Measurable[MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState) n]
      (prodScaleIn θ (n + 1)) := by
  have heq : prodScaleIn θ (n + 1) =
      fun ω => ∏ k ∈ Finset.range (n + 1), (1 + stepRatioIn θ k (ω k)) := rfl
  rw [heq]
  exact measurable_finset_prod (Finset.range (n + 1)) fun k hk =>
    measurable_piLE_state_eval (fun s : HRNState => 1 + stepRatioIn θ k s)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

theorem measurable_piLE_prodScaleIn (θ : HRNParams) (n : ℕ) :
    Measurable[MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState) n]
      (prodScaleIn θ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have heq : prodScaleIn θ 0 = fun _ => (1 : ℝ) := funext (prodScaleIn_zero θ)
    rw [heq]; exact measurable_const
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact (measurable_piLE_prodScaleIn_succ θ m).mono
      ((MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)).mono (Nat.le_succ m)) le_rfl

/-- Deterministic-time preferential-attachment product scale
$\prod_{k = 0}^{n - 1} \left(1 + \frac{p(\beta + \gamma)}{k + 1 + \delta_{\mathrm{out}} |V_k|}
\right)$ normalizing the out-degree process. -/
def prodScaleOut (θ : HRNParams) (n : ℕ) (ω : ℕ → HRNState) : ℝ :=
  ∏ k ∈ Finset.range n,
    (1 + θ.p * (θ.beta + θ.gamma) / ((k : ℝ) + 1 + θ.deltaOut * ((ω k).vertexCount : ℝ)))

theorem prodScaleOut_def (θ : HRNParams) (n : ℕ) (ω : ℕ → HRNState) :
    prodScaleOut θ n ω = ∏ k ∈ Finset.range n,
      (1 + θ.p * (θ.beta + θ.gamma) /
        ((k : ℝ) + 1 + θ.deltaOut * ((ω k).vertexCount : ℝ))) := (rfl)

theorem prodScaleOut_eq_swapInOut_reverse (θ : HRNParams) (n : ℕ) (ω : ℕ → HRNState) :
    prodScaleOut θ n ω = prodScaleIn θ.swapInOut n (fun k => (ω k).reverse) := by
  simp only [prodScaleOut_def, prodScaleIn_def, HRNParams.swapInOut_p, HRNParams.swapInOut_alpha,
    HRNParams.swapInOut_beta, HRNParams.swapInOut_deltaIn, HRNState.vertexCount_reverse, add_comm]

theorem one_le_prodScaleOut (θ : HRNParams) (n : ℕ) (ω : ℕ → HRNState) :
    1 ≤ prodScaleOut θ n ω := by
  rw [prodScaleOut_eq_swapInOut_reverse]; exact one_le_prodScaleIn θ.swapInOut n _

theorem prodScaleOut_pos (θ : HRNParams) (n : ℕ) (ω : ℕ → HRNState) : 0 < prodScaleOut θ n ω :=
  zero_lt_one.trans_le (one_le_prodScaleOut θ n ω)

/-- Deterministic-time normalized in-degree submartingale
$\overline{M}_n^{\mathrm{in}}(i) =
\frac{(D_i^{\mathrm{in}}(n) + \delta_{\mathrm{in}}) \mathbf{1}_{i \le |V_n|}}
{\prod_{k = 0}^{n - 1} \left(1 + \frac{p(\alpha + \beta)}{k + 1 + \delta_{\mathrm{in}}|V_k|}
\right)}$. -/
def inDegSubmartingale (θ : HRNParams) (i n : ℕ) (ω : ℕ → HRNState) : ℝ :=
  (((ω n).inDegree i : ℝ) + θ.deltaIn) *
    (if i ≤ (ω n).vertexCount then 1 else 0) / prodScaleIn θ n ω

theorem inDegSubmartingale_def (θ : HRNParams) (i n : ℕ) (ω : ℕ → HRNState) :
    inDegSubmartingale θ i n ω = (((ω n).inDegree i : ℝ) + θ.deltaIn) *
      (if i ≤ (ω n).vertexCount then 1 else 0) / prodScaleIn θ n ω := (rfl)

@[simp]
theorem inDegSubmartingale_apply (θ : HRNParams) (i n : ℕ) (ω : ℕ → HRNState) :
    inDegSubmartingale θ i n ω = (((ω n).inDegree i : ℝ) + θ.deltaIn) *
      (if i ≤ (ω n).vertexCount then 1 else 0) / prodScaleIn θ n ω := (rfl)

theorem inDegSubmartingale_nonneg (θ : HRNParams) (i n : ℕ) (ω : ℕ → HRNState) :
    0 ≤ inDegSubmartingale θ i n ω := by
  rw [inDegSubmartingale_def]
  have hnum : 0 ≤ (((ω n).inDegree i : ℝ) + θ.deltaIn) *
      (if i ≤ (ω n).vertexCount then 1 else 0) := by
    have h1 := add_nonneg (Nat.cast_nonneg (α := ℝ) ((ω n).inDegree i)) θ.deltaIn_pos.le
    split_ifs <;> linarith
  exact div_nonneg hnum (prodScaleIn_pos θ n ω).le

theorem inDegSubmartingale_le_on_traj (θ : HRNParams) {ω : ℕ → HRNState} (hω : IsHRNTraj ω)
    (i n : ℕ) : inDegSubmartingale θ i n ω ≤ (n : ℝ) + 1 + θ.deltaIn := by
  rw [inDegSubmartingale_def]
  have hnum_nn : 0 ≤ (((ω n).inDegree i : ℝ) + θ.deltaIn) *
      (if i ≤ (ω n).vertexCount then 1 else 0) := by
    have h1 := add_nonneg (Nat.cast_nonneg (α := ℝ) ((ω n).inDegree i)) θ.deltaIn_pos.le
    split_ifs <;> linarith
  have hdiv := div_le_self hnum_nn (one_le_prodScaleIn θ n ω)
  have hdeg : ((ω n).inDegree i : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hω.inDegree_le i n
  have hd := θ.deltaIn_pos; have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine hdiv.trans ?_; split_ifs <;> linarith

theorem adapted_inDegSubmartingale (θ : HRNParams) (i : ℕ) :
    MeasureTheory.Adapted (MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState))
      (inDegSubmartingale θ i) := fun n =>
  (measurable_piLE_state_eval (fun s : HRNState =>
    ((s.inDegree i : ℝ) + θ.deltaIn) * (if i ≤ s.vertexCount then 1 else 0)) le_rfl).div
    (measurable_piLE_prodScaleIn θ n)

theorem stronglyAdapted_inDegSubmartingale (θ : HRNParams) (i : ℕ) :
    MeasureTheory.StronglyAdapted (MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState))
      (inDegSubmartingale θ i) :=
  (adapted_inDegSubmartingale θ i).stronglyAdapted

theorem integrable_inDegSubmartingale (θ : HRNParams) (i n : ℕ) :
    Integrable (inDegSubmartingale θ i n) (hrnPathLaw θ) := by
  have hm : Measurable (inDegSubmartingale θ i n) :=
    (adapted_inDegSubmartingale θ i n).mono
      ((MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)).le n) le_rfl
  refine (integrable_const ((n : ℝ) + 1 + θ.deltaIn)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_isHRNTraj θ] with ω hω
  rw [Real.norm_of_nonneg (inDegSubmartingale_nonneg θ i n ω)]
  exact inDegSubmartingale_le_on_traj θ hω i n

private def inDegNumState (θ : HRNParams) (i : ℕ) (s : HRNState) : ℝ :=
  ((s.inDegree i : ℝ) + θ.deltaIn) * (if i ≤ s.vertexCount then 1 else 0)

private lemma inDegNumState_nonneg (θ : HRNParams) (i : ℕ) (s : HRNState) :
    0 ≤ inDegNumState θ i s := by
  dsimp only [inDegNumState]
  have h1 := add_nonneg (Nat.cast_nonneg (α := ℝ) (s.inDegree i)) θ.deltaIn_pos.le
  split_ifs <;> linarith

private def stepChoiceEquiv (s : HRNState) :
    StepChoice s ≃ (↥s.vertexSet ⊕ (↥s.vertexSet × ↥s.vertexSet) ⊕ ↥s.vertexSet) where
  toFun | .sc1 i => Sum.inl i | .sc2 j i => Sum.inr (Sum.inl (j, i)) | .sc3 j => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl i => .sc1 i
    | Sum.inr (Sum.inl (j, i)) => .sc2 j i
    | Sum.inr (Sum.inr j) => .sc3 j
  left_inv c := by cases c <;> rfl
  right_inv x := by rcases x with i | ⟨j, i⟩ | j <;> rfl

private theorem sum_stepChoice_real (s : HRNState) (f : StepChoice s → ℝ) :
    ∑ c : StepChoice s, f c = (∑ k : ↥s.vertexSet, f (.sc1 k)) +
      (∑ j : ↥s.vertexSet, ∑ k : ↥s.vertexSet, f (.sc2 j k)) +
      (∑ j : ↥s.vertexSet, f (.sc3 j)) := by
  rw [Fintype.sum_equiv (stepChoiceEquiv s) f
    (fun x => f ((stepChoiceEquiv s).symm x)) (fun c => by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  change (∑ k, f (.sc1 k)) + ((∑ j, ∑ k, f (.sc2 j k)) + ∑ j, f (.sc3 j)) = _
  ring

private theorem sum_stepWeight_inDegNumState (θ : HRNParams) {i : ℕ} (hi : 1 ≤ i) (n : ℕ)
    (s : HRNState) (hs_len : s.edges.length = n + 1) :
    ∑ c : StepChoice s, (stepWeight θ s c : ℝ) * inDegNumState θ i (applyStep s c) =
      inDegNumState θ i s *
          (1 + θ.p * (θ.alpha + θ.beta) / ((n : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ))) +
        (θ.alpha + θ.beta) * (1 - θ.p) / (s.vertexCount : ℝ) *
          (if i ≤ s.vertexCount then 1 else 0) +
        (θ.alpha * θ.deltaIn + θ.gamma * (1 + θ.deltaIn)) *
          (if s.vertexCount = i - 1 then 1 else 0) := by
  have hv_pos : (0 : ℝ) < s.vertexCount := Nat.cast_pos.mpr s.vertexCount_pos
  have hD_pos : 0 < (n : ℝ) + 1 + θ.deltaIn * (s.vertexCount : ℝ) := by
    have : 0 < θ.deltaIn * (s.vertexCount : ℝ) := mul_pos θ.deltaIn_pos hv_pos; positivity
  have hsc1_w : ∑ k : ↥s.vertexSet, (stepWeight θ s (.sc1 k) : ℝ) = θ.alpha := by
    simp only [coe_stepWeight_sc1, ← Finset.mul_sum]
    rw [Finset.sum_coe_sort s.vertexSet (inAttachProb θ s), sum_inAttachProb, mul_one]
  have hsc2_w : ∑ j : ↥s.vertexSet, ∑ k : ↥s.vertexSet,
      (stepWeight θ s (.sc2 j k) : ℝ) = θ.beta := by
    simp only [coe_stepWeight_sc2, mul_assoc, ← Finset.mul_sum]
    rw [Finset.sum_coe_sort s.vertexSet (inAttachProb θ s), sum_inAttachProb]
    simp only [mul_one]
    rw [Finset.sum_coe_sort s.vertexSet (outAttachProb θ s), sum_outAttachProb, mul_one]
  have hsc3_w : ∑ j : ↥s.vertexSet, (stepWeight θ s (.sc3 j) : ℝ) = θ.gamma := by
    simp only [coe_stepWeight_sc3, ← Finset.mul_sum]
    rw [Finset.sum_coe_sort s.vertexSet (outAttachProb θ s), sum_outAttachProb, mul_one]
  by_cases hle : i ≤ s.vertexCount
  · have hi_mem : i ∈ s.vertexSet := (HRNState.mem_vertexSet_iff s i).mpr ⟨hi, hle⟩
    have hnot_birth : s.vertexCount ≠ i - 1 := by omega
    have hite_sum : ∀ (g : ℕ → ℝ), ∑ k : ↥s.vertexSet, g k.1 * (if k.1 = i then 1 else 0) = g i :=
      fun g => by
        rw [Finset.sum_eq_single ⟨i, hi_mem⟩ (fun x _ hx => by
          have hne : x.1 ≠ i := fun h => hx (Subtype.ext h)
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero])
          (fun h => absurd (Finset.mem_univ _) h)]; simp
    have h1_att : ∑ k : ↥s.vertexSet,
        (stepWeight θ s (.sc1 k) : ℝ) * (if k.1 = i then 1 else 0) =
        θ.alpha * inAttachProb θ s i := by
      simp only [coe_stepWeight_sc1, mul_assoc, ← Finset.mul_sum, hite_sum]
    have h2_att : ∑ j : ↥s.vertexSet, ∑ k : ↥s.vertexSet,
        (stepWeight θ s (.sc2 j k) : ℝ) * (if k.1 = i then 1 else 0) =
        θ.beta * inAttachProb θ s i := by
      have hin : ∀ j : ↥s.vertexSet, ∑ k : ↥s.vertexSet,
          (stepWeight θ s (.sc2 j k) : ℝ) * (if k.1 = i then 1 else 0) =
          θ.beta * outAttachProb θ s j.1 * inAttachProb θ s i := fun j => by
        simp only [coe_stepWeight_sc2, mul_assoc, ← Finset.mul_sum, hite_sum]
      simp_rw [hin, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [Finset.sum_coe_sort s.vertexSet (outAttachProb θ s), sum_outAttachProb, mul_one]
    have h1_sum : ∑ k : ↥s.vertexSet, (stepWeight θ s (.sc1 k) : ℝ) *
        inDegNumState θ i (applyStep s (.sc1 k)) =
        θ.alpha * ((s.inDegree i : ℝ) + θ.deltaIn) + θ.alpha * inAttachProb θ s i := by
      have ht : ∀ k : ↥s.vertexSet, (stepWeight θ s (.sc1 k) : ℝ) *
          inDegNumState θ i (applyStep s (.sc1 k)) =
          (stepWeight θ s (.sc1 k) : ℝ) * ((s.inDegree i : ℝ) + θ.deltaIn) +
          (stepWeight θ s (.sc1 k) : ℝ) * (if k.1 = i then 1 else 0) := fun k => by
        have hk_le : i ≤ (applyStep s (.sc1 k)).vertexCount := by simp; omega
        rw [inDegNumState, ite_eq_left_iff.mpr (fun h => absurd hk_le h), mul_one,
          inDegree_applyStep_sc1, Nat.cast_add, mul_add]; split_ifs <;> ring
      simp_rw [ht]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsc1_w, h1_att]
    have h2_sum : ∑ j : ↥s.vertexSet, ∑ k : ↥s.vertexSet, (stepWeight θ s (.sc2 j k) : ℝ) *
        inDegNumState θ i (applyStep s (.sc2 j k)) =
        θ.beta * ((s.inDegree i : ℝ) + θ.deltaIn) + θ.beta * inAttachProb θ s i := by
      have hinner : ∀ j : ↥s.vertexSet, ∑ k : ↥s.vertexSet, (stepWeight θ s (.sc2 j k) : ℝ) *
          inDegNumState θ i (applyStep s (.sc2 j k)) =
          (∑ k : ↥s.vertexSet, (stepWeight θ s (.sc2 j k) : ℝ)) * ((s.inDegree i : ℝ) + θ.deltaIn) +
          (∑ k : ↥s.vertexSet,
            (stepWeight θ s (.sc2 j k) : ℝ) * (if k.1 = i then 1 else 0)) := fun j => by
        have ht : ∀ k : ↥s.vertexSet, (stepWeight θ s (.sc2 j k) : ℝ) *
            inDegNumState θ i (applyStep s (.sc2 j k)) =
            (stepWeight θ s (.sc2 j k) : ℝ) * ((s.inDegree i : ℝ) + θ.deltaIn) +
            (stepWeight θ s (.sc2 j k) : ℝ) * (if k.1 = i then 1 else 0) := fun k => by
          have hk_le : i ≤ (applyStep s (.sc2 j k)).vertexCount := by simp [hle]
          rw [inDegNumState, ite_eq_left_iff.mpr (fun h => absurd hk_le h), mul_one,
            inDegree_applyStep_sc2, Nat.cast_add, mul_add]; split_ifs <;> ring
        simp_rw [ht]; rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      simp_rw [hinner]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsc2_w, h2_att]
    have h3_sum : ∑ j : ↥s.vertexSet, (stepWeight θ s (.sc3 j) : ℝ) *
        inDegNumState θ i (applyStep s (.sc3 j)) = θ.gamma * ((s.inDegree i : ℝ) + θ.deltaIn) := by
      have hsc3 : ∀ j : ↥s.vertexSet, inDegNumState θ i (applyStep s (.sc3 j)) =
          (s.inDegree i : ℝ) + θ.deltaIn := fun j => by
        have hj_le : i ≤ (applyStep s (.sc3 j)).vertexCount := by simp; omega
        have hne_new : s.vertexCount + 1 ≠ i := by omega
        rw [inDegNumState, ite_eq_left_iff.mpr (fun h => absurd hj_le h), mul_one,
          inDegree_applyStep_sc3, ite_eq_right_iff.mpr (fun h => absurd h hne_new), add_zero]
      simp_rw [hsc3, ← Finset.sum_mul, hsc3_w]
    rw [sum_stepChoice_real, h1_sum, h2_sum, h3_sum, inDegNumState,
      ite_eq_left_iff.mpr (fun h => absurd hle h),
      ite_eq_right_iff.mpr (fun h => absurd h hnot_birth), mul_one, mul_zero, add_zero,
      inAttachProb_eq, hs_len, Nat.cast_add_one,
      show θ.gamma = 1 - θ.alpha - θ.beta by linarith [θ.sum_scenarios]]
    field_simp [hD_pos.ne', hv_pos.ne']; ring
  · by_cases hbirth : s.vertexCount = i - 1
    · have hi_eq : i = s.vertexCount + 1 := by omega
      have hnot_mem : i ∉ s.vertexSet := by rw [HRNState.mem_vertexSet_iff]; omega
      have hsc1 : ∀ k : ↥s.vertexSet,
          inDegNumState θ i (applyStep s (.sc1 k)) = θ.deltaIn := fun k => by
        have hne : k.1 ≠ i := fun h => hnot_mem (h ▸ k.2)
        have hk_le : i ≤ (applyStep s (.sc1 k)).vertexCount := by simp; omega
        rw [inDegNumState, ite_eq_left_iff.mpr (fun h => absurd hk_le h), mul_one,
          inDegree_applyStep_sc1, s.inDegree_eq_zero_of_not_mem hnot_mem,
          ite_eq_right_iff.mpr (fun h => absurd h hne), Nat.add_zero, Nat.cast_zero, zero_add]
      have hsc2 : ∀ j k : ↥s.vertexSet,
          inDegNumState θ i (applyStep s (.sc2 j k)) = 0 := fun j k => by
        have hnot_le : ¬ i ≤ (applyStep s (.sc2 j k)).vertexCount := by simp; omega
        rw [inDegNumState, ite_eq_right_iff.mpr (fun h => absurd h hnot_le), mul_zero]
      have hsc3 : ∀ j : ↥s.vertexSet,
          inDegNumState θ i (applyStep s (.sc3 j)) = 1 + θ.deltaIn := fun j => by
        have hj_le : i ≤ (applyStep s (.sc3 j)).vertexCount := by simp; omega
        rw [inDegNumState, ite_eq_left_iff.mpr (fun h => absurd hj_le h), mul_one,
          inDegree_applyStep_sc3, s.inDegree_eq_zero_of_not_mem hnot_mem,
          ite_eq_left_iff.mpr (fun h => absurd hi_eq.symm h), zero_add, Nat.cast_one]
      rw [sum_stepChoice_real]
      simp_rw [hsc1, hsc2, hsc3, mul_zero, Finset.sum_const_zero, add_zero, ← Finset.sum_mul,
        hsc1_w, hsc3_w]
      rw [inDegNumState, ite_eq_right_iff.mpr (fun h => absurd h hle),
        ite_eq_left_iff.mpr (fun h => absurd hbirth h)]; ring
    · have hsc0 : ∀ c : StepChoice s, inDegNumState θ i (applyStep s c) = 0 := fun c => by
        have hnot_le : ¬ i ≤ (applyStep s c).vertexCount := by cases c <;> simp <;> omega
        rw [inDegNumState, ite_eq_right_iff.mpr (fun h => absurd h hnot_le), mul_zero]
      simp_rw [hsc0, mul_zero, Finset.sum_const_zero]
      rw [inDegNumState, ite_eq_right_iff.mpr (fun h => absurd h hle),
        ite_eq_right_iff.mpr (fun h => absurd h hbirth)]; ring

/-- Exact one-step conditional expectation identity for `inDegSubmartingale θ i` with respect
to $\mathcal{F}_n$. -/
theorem condExp_inDegSubmartingale_succ_piLE (θ : HRNParams) {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    (hrnPathLaw θ)[inDegSubmartingale θ i (n + 1) | MeasureTheory.Filtration.piLE n]
      =ᵐ[hrnPathLaw θ]
      fun ω =>
        inDegSubmartingale θ i n ω +
          (1 / prodScaleIn θ (n + 1) ω) *
            ((θ.alpha + θ.beta) * (1 - θ.p) / ((ω n).vertexCount : ℝ) *
              (if i ≤ (ω n).vertexCount then 1 else 0) +
            (θ.alpha * θ.deltaIn + θ.gamma * (1 + θ.deltaIn)) *
              (if (ω n).vertexCount = i - 1 then 1 else 0)) := by
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)
  let invP : (ℕ → HRNState) → ℝ := fun ω => (prodScaleIn θ (n + 1) ω)⁻¹
  let num : (ℕ → HRNState) → ℝ := fun ω => inDegNumState θ i (ω (n + 1))
  have hinvP_meas : StronglyMeasurable[ℱ n] invP :=
    (measurable_piLE_prodScaleIn_succ θ n).inv.stronglyMeasurable
  have hnum_meas : Measurable num :=
    (measurable_of_countable (inDegNumState θ i)).comp (measurable_pi_apply (n + 1))
  have hnum_int : Integrable num (hrnPathLaw θ) := by
    refine (integrable_const ((n : ℝ) + 2 + θ.deltaIn)).mono' hnum_meas.aestronglyMeasurable ?_
    filter_upwards [ae_isHRNTraj θ] with ω hω
    rw [Real.norm_of_nonneg (inDegNumState_nonneg θ i (ω (n + 1)))]
    dsimp only [num, inDegNumState]
    have hdeg : ((ω (n + 1)).inDegree i : ℝ) ≤ (n : ℝ) + 2 := by
      have := hω.inDegree_le i (n + 1); exact_mod_cast this
    have hd := θ.deltaIn_pos; have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    split_ifs <;> linarith
  have hprod_eq : inDegSubmartingale θ i (n + 1) = invP * num := by
    funext ω; simp [invP, num, inDegNumState, div_eq_inv_mul]
  have hpull := condExp_mul_of_stronglyMeasurable_left (μ := hrnPathLaw θ) hinvP_meas
    (hprod_eq ▸ integrable_inDegSubmartingale θ i (n + 1)) hnum_int
  let g : HRNState → HRNState → ℝ := fun s s' =>
    if s.edges.length = n + 1 ∧ s'.edges.length = n + 2 then inDegNumState θ i s' else 0
  have hg_bdd : ∃ C : ℝ, ∀ s s', |g s s'| ≤ C := by
    refine ⟨(n : ℝ) + 2 + θ.deltaIn, fun s s' => ?_⟩
    dsimp only [g]
    split_ifs with h
    · rw [abs_of_nonneg (inDegNumState_nonneg θ i s')]; dsimp only [inDegNumState]
      have hdeg : (s'.inDegree i : ℝ) ≤ (n : ℝ) + 2 := by
        have := s'.inDegree_le_edges_length i; rw [h.2] at this; exact_mod_cast this
      have hd := θ.deltaIn_pos; have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      split_ifs <;> linarith
    · rw [abs_zero]; exact add_nonneg (by positivity) θ.deltaIn_pos.le
  have hce_g := condExp_piLE_step θ n g hg_bdd
  have hnum_ae : num =ᵐ[hrnPathLaw θ] fun ω => g (ω n) (ω (n + 1)) := by
    filter_upwards [ae_isHRNTraj θ] with ω hω
    dsimp only [num, g]
    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hω.edges_length n, hω.edges_length (n + 1)⟩ h)]
  have hce_num : (hrnPathLaw θ)[num | ℱ n] =ᵐ[hrnPathLaw θ]
      fun ω => ∑ c : StepChoice (ω n),
        (stepWeight θ (ω n) c : ℝ) * inDegNumState θ i (applyStep (ω n) c) := by
    refine (condExp_congr_ae hnum_ae).trans ?_
    filter_upwards [hce_g, ae_isHRNTraj θ] with ω hω_ce hω_traj
    refine hω_ce.trans (Finset.sum_congr rfl fun c _ => ?_)
    dsimp only [g]
    rw [ite_eq_left_iff.mpr (fun h => absurd
      ⟨hω_traj.edges_length n,
        (edges_length_applyStep (ω n) c).trans (by rw [hω_traj.edges_length n])⟩ h)]
  rw [hprod_eq]
  filter_upwards [hpull, hce_num, ae_isHRNTraj θ] with ω hω_pull hω_num hω_traj
  rw [hω_pull, Pi.mul_apply, hω_num,
    sum_stepWeight_inDegNumState θ hi n (ω n) (hω_traj.edges_length n)]
  dsimp only [invP]
  have hP_pos : 0 < prodScaleIn θ n ω := prodScaleIn_pos θ n ω
  rw [prodScaleIn_succ θ n ω]
  have hfac_pos : 0 < 1 + θ.p * (θ.alpha + θ.beta) /
      ((n : ℝ) + 1 + θ.deltaIn * ((ω n).vertexCount : ℝ)) := by
    linarith [one_le_prodScaleIn_factor θ n (ω n)]
  rw [inDegSubmartingale_def, inDegNumState]
  change (prodScaleIn θ n ω * (1 + θ.p * (θ.alpha + θ.beta) /
      ((n : ℝ) + 1 + θ.deltaIn * ((ω n).vertexCount : ℝ))))⁻¹ * _ = _
  field_simp [hP_pos.ne', hfac_pos.ne']; ring

/-- For every fixed node index $i \ge 1$, the normalized process
$(\overline{M}_n^{\mathrm{in}}(i))_{n \ge 0}$ is a submartingale with respect to the natural
filtration `MeasureTheory.Filtration.piLE` under `hrnPathLaw θ`. -/
theorem submartingale_inDegSubmartingale (θ : HRNParams) {i : ℕ} (hi : 1 ≤ i) :
    MeasureTheory.Submartingale (inDegSubmartingale θ i)
      (MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)) (hrnPathLaw θ) := by
  refine MeasureTheory.submartingale_nat (stronglyAdapted_inDegSubmartingale θ i)
    (integrable_inDegSubmartingale θ i) fun n => ?_
  filter_upwards [condExp_inDegSubmartingale_succ_piLE θ hi n] with ω hω
  rw [hω]
  have hP_nn : 0 ≤ 1 / prodScaleIn θ (n + 1) ω :=
    div_nonneg zero_le_one (prodScaleIn_pos θ (n + 1) ω).le
  have hv_pos : (0 : ℝ) < (ω n).vertexCount := Nat.cast_pos.mpr (ω n).vertexCount_pos
  have ht1 : 0 ≤ (θ.alpha + θ.beta) * (1 - θ.p) / ((ω n).vertexCount : ℝ) *
      (if i ≤ (ω n).vertexCount then 1 else 0) := by
    have hbase := div_nonneg (attachRemCoeff_nonneg θ) hv_pos.le; split_ifs <;> linarith
  have ht2 : 0 ≤ (θ.alpha * θ.deltaIn + θ.gamma * (1 + θ.deltaIn)) *
      (if (ω n).vertexCount = i - 1 then 1 else 0) := by
    have hbase := birthCoeff_nonneg θ; split_ifs <;> linarith
  linarith [mul_nonneg hP_nn (add_nonneg ht1 ht2)]

/-! ### Uniform $L^1$ Bound and Almost-Sure Martingale Convergence -/

private theorem log_one_add_ge_sub_sq {x : ℝ} (hx : 0 ≤ x) : x - x ^ 2 ≤ Real.log (1 + x) := by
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

private theorem log_add_two_le_sum_range_inv (n : ℕ) :
    Real.log ((n : ℝ) + 2) ≤ ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1)⁻¹ := by
  have hstep : ∀ k : ℕ, Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) ≤ ((k : ℝ) + 1)⁻¹ := by
    intro k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [← Real.log_div hk2.ne' hk1.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk2 hk1)
    have halg : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = ((k : ℝ) + 1)⁻¹ := by
      field_simp [hk1.ne']; ring
    linarith
  have htele : ∑ k ∈ Finset.range (n + 1), (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) =
      Real.log ((n : ℝ) + 2) := by
    have h := Finset.sum_range_sub (fun k : ℕ => Real.log ((k : ℝ) + 1)) (n + 1)
    have hcast : ∀ k : ℕ, Real.log (((k + 1 : ℕ) : ℝ) + 1) = Real.log ((k : ℝ) + 2) := by
      intro k; congr 1; push_cast; ring
    simp_rw [hcast] at h; rw [h]; simp
  calc
    Real.log ((n : ℝ) + 2) =
        ∑ k ∈ Finset.range (n + 1), (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) :=
      htele.symm
    _ ≤ ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1)⁻¹ := Finset.sum_le_sum fun k _ => hstep k

private theorem exists_const_prodScaleIn_ge_rpow (θ : HRNParams) (hp : 0 < θ.p)
    (hab : 0 < θ.alpha + θ.beta) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ {ω : ℕ → HRNState}, IsHRNTraj ω → ∀ n : ℕ,
      c₀ * ((n : ℝ) + 2) ^ c ≤ prodScaleIn θ (n + 1) ω := by
  let c : ℝ := θ.p * (θ.alpha + θ.beta) / (1 + θ.deltaIn)
  have hc_pos : 0 < c := div_pos (mul_pos hp hab) (by linarith [θ.deltaIn_pos])
  have hsum2 : Summable (fun k : ℕ => (((k : ℝ) + 1) ^ 2)⁻¹) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    simpa [Nat.cast_add_one] using h
  let B₀ : ℝ := ∑' k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹
  refine ⟨Real.exp (-B₀), Real.exp_pos _, c, hc_pos, fun {ω} hω n => ?_⟩
  have hlog_prod : Real.log (prodScaleIn θ (n + 1) ω) =
      ∑ k ∈ Finset.range (n + 1), Real.log (1 + stepRatioIn θ k (ω k)) := by
    rw [prodScaleIn_def]
    exact Real.log_prod fun k _ => by linarith [one_le_prodScaleIn_factor θ k (ω k)]
  have hterm_ge : ∀ k ∈ Finset.range (n + 1),
      c * ((k : ℝ) + 1)⁻¹ - (((k : ℝ) + 1) ^ 2)⁻¹ ≤
        Real.log (1 + stepRatioIn θ k (ω k)) := by
    intro k _
    have hx_nn := stepRatioIn_nonneg θ k (ω k)
    have hx_sq : (stepRatioIn θ k (ω k)) ^ 2 ≤ (((k : ℝ) + 1) ^ 2)⁻¹ := by
      rw [← inv_pow]; exact pow_le_pow_left₀ hx_nn (stepRatioIn_le_inv θ k (ω k)) 2
    linarith [stepRatioIn_ge_of_traj θ hω k, log_one_add_ge_sub_sq hx_nn]
  have hsum_ge : c * Real.log ((n : ℝ) + 2) - B₀ ≤ Real.log (prodScaleIn θ (n + 1) ω) := by
    rw [hlog_prod]
    have h1 := Finset.sum_le_sum hterm_ge
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    have h2 : c * Real.log ((n : ℝ) + 2) ≤ c * ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1)⁻¹ :=
      mul_le_mul_of_nonneg_left (log_add_two_le_sum_range_inv n) hc_pos.le
    have h3 : ∑ k ∈ Finset.range (n + 1), (((k : ℝ) + 1) ^ 2)⁻¹ ≤ B₀ :=
      hsum2.sum_le_tsum (Finset.range (n + 1)) (fun k _ => by positivity)
    linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  calc
    Real.exp (-B₀) * ((n : ℝ) + 2) ^ c
      = Real.exp (-B₀) * Real.exp (Real.log ((n : ℝ) + 2) * c) := by
          rw [Real.rpow_def_of_pos hn2_pos]
    _ = Real.exp (c * Real.log ((n : ℝ) + 2) - B₀) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (Real.log (prodScaleIn θ (n + 1) ω)) := Real.exp_le_exp.mpr hsum_ge
    _ = prodScaleIn θ (n + 1) ω := Real.exp_log (prodScaleIn_pos θ (n + 1) ω)

private lemma integrable_inv_prodScaleIn_mul (θ : HRNParams) (n : ℕ)
    {h : (ℕ → HRNState) → ℝ} (hh_int : Integrable h (hrnPathLaw θ)) :
    Integrable (fun ω => (1 / prodScaleIn θ (n + 1) ω) * h ω) (hrnPathLaw θ) := by
  have hm : AEStronglyMeasurable (fun ω => 1 / prodScaleIn θ (n + 1) ω) (hrnPathLaw θ) :=
    (measurable_const.div (measurable_prodScaleIn θ (n + 1))).aestronglyMeasurable
  refine hh_int.bdd_mul hm (c := 1) ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (div_nonneg zero_le_one (prodScaleIn_pos θ (n + 1) ω).le)]
  exact div_le_one_of_le₀ (one_le_prodScaleIn θ (n + 1) ω) (prodScaleIn_pos θ (n + 1) ω).le

private theorem sum_range_birth_prob_le (θ : HRNParams) (hβ : θ.beta < 1) {i : ℕ}
    (hi : 1 ≤ i) (N : ℕ) :
    ∑ n ∈ Finset.range N, (hrnPathLaw θ).real {ω | (ω n).vertexCount = i - 1} ≤
      (1 - θ.beta)⁻¹ := by
  have h1β : 0 < 1 - θ.beta := θ.one_sub_beta_pos hβ
  rcases eq_or_lt_of_le hi with rfl | hi2
  · have hzero : ∀ n ∈ Finset.range N, (hrnPathLaw θ).real {ω | (ω n).vertexCount = 1 - 1} = 0 := by
      intro n _
      have hemp : {ω : ℕ → HRNState | (ω n).vertexCount = 0} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        have := (ω n).vertexCount_pos; omega
      simp [hemp]
    rw [Finset.sum_eq_zero hzero]; positivity
  · exact sum_range_measureReal_vertexCount_eq_le θ hβ (i - 1) (by omega) N

private theorem integral_birth_term_le (θ : HRNParams) (i n : ℕ) :
    Integrable (fun ω : ℕ → HRNState =>
      (1 / prodScaleIn θ (n + 1) ω) *
        ((θ.alpha * θ.deltaIn + θ.gamma * (1 + θ.deltaIn)) *
          (if (ω n).vertexCount = i - 1 then 1 else 0))) (hrnPathLaw θ) ∧
    ∫ ω, (1 / prodScaleIn θ (n + 1) ω) *
        ((θ.alpha * θ.deltaIn + θ.gamma * (1 + θ.deltaIn)) *
          (if (ω n).vertexCount = i - 1 then 1 else 0)) ∂(hrnPathLaw θ) ≤
      (θ.alpha * θ.deltaIn + θ.gamma * (1 + θ.deltaIn)) *
        (hrnPathLaw θ).real {ω | (ω n).vertexCount = i - 1} := by
  let c_b : ℝ := θ.alpha * θ.deltaIn + θ.gamma * (1 + θ.deltaIn)
  have hcb_nn : 0 ≤ c_b := birthCoeff_nonneg θ
  let E : Set (ℕ → HRNState) := {ω | (ω n).vertexCount = i - 1}
  have hE_meas : MeasurableSet E :=
    (measurableSet_singleton (i - 1)).preimage
      ((measurable_of_countable HRNState.vertexCount).comp (measurable_pi_apply n))
  let g₂ : (ℕ → HRNState) → ℝ := fun ω => c_b * E.indicator (fun _ => (1 : ℝ)) ω
  have hg₂_int : Integrable g₂ (hrnPathLaw θ) :=
    ((integrable_const (1 : ℝ)).indicator hE_meas).const_mul c_b
  have hg₂_eq : ∀ ω, g₂ ω = c_b * (if (ω n).vertexCount = i - 1 then 1 else 0) := fun ω => by
    dsimp only [g₂, E]; rw [Set.indicator_apply]; simp only [Set.mem_ofPred_eq]
  have hf₂_int : Integrable (fun ω => (1 / prodScaleIn θ (n + 1) ω) *
      (c_b * (if (ω n).vertexCount = i - 1 then 1 else 0))) (hrnPathLaw θ) :=
    (integrable_inv_prodScaleIn_mul θ n hg₂_int).congr
      (Eventually.of_forall fun ω => by dsimp only; rw [← hg₂_eq])
  refine ⟨hf₂_int, ?_⟩
  have hpt : ∀ ω, (1 / prodScaleIn θ (n + 1) ω) *
      (c_b * (if (ω n).vertexCount = i - 1 then 1 else 0)) ≤ g₂ ω := by
    intro ω
    have h1P : 1 / prodScaleIn θ (n + 1) ω ≤ 1 :=
      div_le_one_of_le₀ (one_le_prodScaleIn θ (n + 1) ω) (prodScaleIn_pos θ (n + 1) ω).le
    rw [← hg₂_eq]
    have hg_nn : 0 ≤ g₂ ω := by rw [hg₂_eq]; split_ifs <;> linarith
    simpa using mul_le_mul_of_nonneg_right h1P hg_nn
  have hg₂_int_eq : ∫ ω, g₂ ω ∂(hrnPathLaw θ) = c_b * (hrnPathLaw θ).real E := by
    dsimp only [g₂]
    rw [integral_const_mul, integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
  exact (integral_mono hf₂_int hg₂_int hpt).trans_eq hg₂_int_eq

private theorem integral_attach_rem_le (θ : HRNParams) {i : ℕ} (C_inv : ℝ) (hCinv_pos : 0 < C_inv)
    (hCinv : ∀ n : ℕ, ∫ ω, ((ω n).vertexCount : ℝ)⁻¹ ∂(hrnPathLaw θ) ≤ C_inv / ((n : ℝ) + 1))
    (c₀ c : ℝ) (hc₀ : 0 < c₀)
    (hprod : ∀ {ω : ℕ → HRNState}, IsHRNTraj ω → ∀ n : ℕ,
      c₀ * ((n : ℝ) + 2) ^ c ≤ prodScaleIn θ (n + 1) ω) (n : ℕ) :
    Integrable (fun ω : ℕ → HRNState =>
      (1 / prodScaleIn θ (n + 1) ω) *
        ((θ.alpha + θ.beta) * (1 - θ.p) / ((ω n).vertexCount : ℝ) *
          (if i ≤ (ω n).vertexCount then 1 else 0))) (hrnPathLaw θ) ∧
    ∫ ω, (1 / prodScaleIn θ (n + 1) ω) *
        ((θ.alpha + θ.beta) * (1 - θ.p) / ((ω n).vertexCount : ℝ) *
          (if i ≤ (ω n).vertexCount then 1 else 0)) ∂(hrnPathLaw θ) ≤
      (2 * C_inv * (θ.alpha + θ.beta) * (1 - θ.p) * c₀⁻¹) / ((n : ℝ) + 2) ^ (1 + c) := by
  let h_raw : (ℕ → HRNState) → ℝ := fun ω =>
    (θ.alpha + θ.beta) * (1 - θ.p) / ((ω n).vertexCount : ℝ) *
      (if i ≤ (ω n).vertexCount then 1 else 0)
  have hh_meas : Measurable h_raw :=
    (measurable_of_countable (fun s : HRNState =>
      (θ.alpha + θ.beta) * (1 - θ.p) / (s.vertexCount : ℝ) *
        (if i ≤ s.vertexCount then 1 else 0))).comp (measurable_pi_apply n)
  have hh_nn : ∀ ω, 0 ≤ h_raw ω := fun ω => by
    dsimp only [h_raw]
    have hd := div_nonneg (attachRemCoeff_nonneg θ) (Nat.cast_nonneg (α := ℝ) (ω n).vertexCount)
    split_ifs <;> linarith
  have hh_int : Integrable h_raw (hrnPathLaw θ) := by
    refine (integrable_const ((θ.alpha + θ.beta) * (1 - θ.p))).mono' hh_meas.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (hh_nn ω)]
    have hv1 : (1 : ℝ) ≤ (ω n).vertexCount := by exact_mod_cast (ω n).vertexCount_pos
    have hd := div_le_self (attachRemCoeff_nonneg θ) hv1
    have hcoeff := attachRemCoeff_nonneg θ
    dsimp only [h_raw]; split_ifs <;> linarith
  have hf₁_int := integrable_inv_prodScaleIn_mul θ n hh_int
  refine ⟨hf₁_int, ?_⟩
  let c_n : ℝ := (θ.alpha + θ.beta) * (1 - θ.p) * c₀⁻¹ / ((n : ℝ) + 2) ^ c
  have hcn_nn : 0 ≤ c_n := div_nonneg (mul_nonneg (attachRemCoeff_nonneg θ) (by positivity))
    (by positivity)
  have hinv_meas : Measurable (fun ω : ℕ → HRNState => ((ω n).vertexCount : ℝ)⁻¹) :=
    (measurable_of_countable (fun s : HRNState => (s.vertexCount : ℝ)⁻¹)).comp
      (measurable_pi_apply n)
  have hinv_int : Integrable (fun ω : ℕ → HRNState => ((ω n).vertexCount : ℝ)⁻¹)
      (hrnPathLaw θ) := by
    refine (integrable_const (1 : ℝ)).mono' hinv_meas.aestronglyMeasurable ?_
    filter_upwards with ω
    have hv1 : (1 : ℝ) ≤ (ω n).vertexCount := by exact_mod_cast (ω n).vertexCount_pos
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact inv_le_one_of_one_le₀ hv1
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hae_f₁ : ∀ᵐ ω ∂(hrnPathLaw θ),
      (1 / prodScaleIn θ (n + 1) ω) * h_raw ω ≤ c_n * ((ω n).vertexCount : ℝ)⁻¹ := by
    filter_upwards [ae_isHRNTraj θ] with ω hω
    have h1P : 1 / prodScaleIn θ (n + 1) ω ≤ 1 / (c₀ * ((n : ℝ) + 2) ^ c) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (hprod hω n)
    have h2_le : h_raw ω ≤ (θ.alpha + θ.beta) * (1 - θ.p) * ((ω n).vertexCount : ℝ)⁻¹ := by
      have hnn := mul_nonneg (attachRemCoeff_nonneg θ)
        (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (ω n).vertexCount))
      dsimp only [h_raw]; rw [div_eq_mul_inv]; split_ifs <;> linarith
    calc
      (1 / prodScaleIn θ (n + 1) ω) * h_raw ω ≤
          (1 / (c₀ * ((n : ℝ) + 2) ^ c)) *
            ((θ.alpha + θ.beta) * (1 - θ.p) * ((ω n).vertexCount : ℝ)⁻¹) :=
        mul_le_mul h1P h2_le (hh_nn ω) (by positivity)
      _ = c_n * ((ω n).vertexCount : ℝ)⁻¹ := by
          dsimp only [c_n]; field_simp [hc₀.ne', (Real.rpow_pos_of_pos hn2_pos c).ne']
  have hdiv_n : C_inv / ((n : ℝ) + 1) ≤ (2 * C_inv) / ((n : ℝ) + 2) := by
    rw [div_le_div_iff₀ hn1_pos hn2_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) n, hCinv_pos]
  calc
    ∫ ω, (1 / prodScaleIn θ (n + 1) ω) * h_raw ω ∂(hrnPathLaw θ)
      ≤ ∫ ω, c_n * ((ω n).vertexCount : ℝ)⁻¹ ∂(hrnPathLaw θ) :=
        integral_mono_ae hf₁_int (hinv_int.const_mul c_n) hae_f₁
    _ = c_n * ∫ ω, ((ω n).vertexCount : ℝ)⁻¹ ∂(hrnPathLaw θ) := integral_const_mul c_n _
    _ ≤ c_n * (C_inv / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left (hCinv n) hcn_nn
    _ ≤ c_n * ((2 * C_inv) / ((n : ℝ) + 2)) := mul_le_mul_of_nonneg_left hdiv_n hcn_nn
    _ = (2 * C_inv * (θ.alpha + θ.beta) * (1 - θ.p) * c₀⁻¹) / ((n : ℝ) + 2) ^ (1 + c) := by
        dsimp only [c_n]; rw [Real.rpow_add hn2_pos, Real.rpow_one]
        field_simp [hc₀.ne', hn2_pos.ne', (Real.rpow_pos_of_pos hn2_pos c).ne']

private lemma le_of_step_diff_le {f g : ℕ → ℝ} {a : ℝ} (h0 : f 0 ≤ a)
    (hstep : ∀ n : ℕ, f (n + 1) - f n ≤ g n) (N : ℕ) :
    f N ≤ a + ∑ n ∈ Finset.range N, g n := by
  induction N with
  | zero => simpa using h0
  | succ N ih => rw [Finset.sum_range_succ]; linarith [hstep N]

/-- Uniform $L^1$ bound for the deterministic-time normalized in-degree submartingale
$\overline{M}_n^{\mathrm{in}}(i)$ whenever $p > 0$, $\beta < 1$, and $i \ge 1$. -/
theorem exists_bound_eLpNorm_inDegSubmartingale (θ : HRNParams) (hp : 0 < θ.p)
    (hβ : θ.beta < 1) {i : ℕ} (hi : 1 ≤ i) :
    ∃ R : ℝ≥0, ∀ n : ℕ,
      MeasureTheory.eLpNorm (inDegSubmartingale θ i n) 1 (hrnPathLaw θ) ≤ R := by
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ => HRNState)
  have h1β : 0 < 1 - θ.beta := θ.one_sub_beta_pos hβ
  have hcb_nn := birthCoeff_nonneg θ
  have hM0 : ∫ ω, inDegSubmartingale θ i 0 ω ∂(hrnPathLaw θ) ≤ 1 + θ.deltaIn := by
    have h1 : ∫ ω, inDegSubmartingale θ i 0 ω ∂(hrnPathLaw θ) ≤
        ∫ _, (1 + θ.deltaIn) ∂(hrnPathLaw θ) := by
      refine integral_mono_ae (integrable_inDegSubmartingale θ i 0) (integrable_const _) ?_
      filter_upwards [ae_isHRNTraj θ] with ω hω
      simpa using inDegSubmartingale_le_on_traj θ hω i 0
    simpa using h1
  have hexists_rem : ∃ (S_rem : ℝ) (f_rem : ℕ → ℝ), 0 ≤ S_rem ∧
      (∀ N, ∑ n ∈ Finset.range N, f_rem n ≤ S_rem) ∧
      (∀ n, (∫ ω, inDegSubmartingale θ i (n + 1) ω ∂(hrnPathLaw θ)) -
          (∫ ω, inDegSubmartingale θ i n ω ∂(hrnPathLaw θ)) ≤
        f_rem n + (θ.alpha * θ.deltaIn + θ.gamma * (1 + θ.deltaIn)) *
          (hrnPathLaw θ).real {ω | (ω n).vertexCount = i - 1}) := by
    by_cases hab : 0 < θ.alpha + θ.beta
    · obtain ⟨c₀, hc₀, c, hc, hprod⟩ := exists_const_prodScaleIn_ge_rpow θ hp hab
      obtain ⟨C_inv, hCinv_pos, hCinv⟩ := exists_const_integral_inv_vertexCount_le θ hβ
      let C₁ : ℝ := 2 * C_inv * (θ.alpha + θ.beta) * (1 - θ.p) * c₀⁻¹
      have hC₁_nn : 0 ≤ C₁ := by
        dsimp only [C₁]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) θ.alpha_add_beta_nonneg)
          θ.one_sub_p_nonneg) (by positivity)
      have hsum_rpow : Summable (fun n : ℕ => C₁ / ((n : ℝ) + 2) ^ (1 + c)) := by
        have hbase : Summable (fun n : ℕ => (((n + 2 : ℕ) : ℝ) ^ (1 + c))⁻¹) :=
          (summable_nat_add_iff 2).mpr
            (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + c))
        have heq : (fun n : ℕ => C₁ / ((n : ℝ) + 2) ^ (1 + c)) =
            fun n : ℕ => C₁ * (((n + 2 : ℕ) : ℝ) ^ (1 + c))⁻¹ := by
          funext n; rw [Nat.cast_add, Nat.cast_ofNat, div_eq_mul_inv]
        rw [heq]; exact hbase.mul_left C₁
      refine ⟨∑' n : ℕ, C₁ / ((n : ℝ) + 2) ^ (1 + c),
        fun n : ℕ => C₁ / ((n : ℝ) + 2) ^ (1 + c), tsum_nonneg fun n => by positivity,
        fun N => hsum_rpow.sum_le_tsum (Finset.range N) (fun n _ => by positivity), fun n => ?_⟩
      let f₁ : (ℕ → HRNState) → ℝ := fun ω => (1 / prodScaleIn θ (n + 1) ω) *
        ((θ.alpha + θ.beta) * (1 - θ.p) / ((ω n).vertexCount : ℝ) *
          (if i ≤ (ω n).vertexCount then 1 else 0))
      let f₂ : (ℕ → HRNState) → ℝ := fun ω => (1 / prodScaleIn θ (n + 1) ω) *
        ((θ.alpha * θ.deltaIn + θ.gamma * (1 + θ.deltaIn)) *
          (if (ω n).vertexCount = i - 1 then 1 else 0))
      obtain ⟨hf₁_int, hf₁_le⟩ :=
        integral_attach_rem_le (i := i) θ C_inv hCinv_pos hCinv c₀ c hc₀ hprod n
      obtain ⟨hf₂_int, hf₂_le⟩ := integral_birth_term_le θ i n
      have hce_ae : (hrnPathLaw θ)[inDegSubmartingale θ i (n + 1) | ℱ n] =ᵐ[hrnPathLaw θ]
          (inDegSubmartingale θ i n + f₁) + f₂ := by
        filter_upwards [condExp_inDegSubmartingale_succ_piLE θ hi n] with ω hω
        rw [hω]; dsimp only [Pi.add_apply, f₁, f₂]; ring
      have hce_int : ∫ ω, inDegSubmartingale θ i (n + 1) ω ∂(hrnPathLaw θ) =
          (∫ ω, inDegSubmartingale θ i n ω ∂(hrnPathLaw θ)) +
            (∫ ω, f₁ ω ∂(hrnPathLaw θ)) + (∫ ω, f₂ ω ∂(hrnPathLaw θ)) := by
        rw [← integral_condExp (ℱ.le n), integral_congr_ae hce_ae]
        have hadd1 := integral_add ((integrable_inDegSubmartingale θ i n).add hf₁_int) hf₂_int
        have hadd2 := integral_add (integrable_inDegSubmartingale θ i n) hf₁_int
        exact hadd1.trans (congrArg (· + ∫ ω, f₂ ω ∂(hrnPathLaw θ)) hadd2)
      linarith
    · have hab0 : θ.alpha + θ.beta = 0 := le_antisymm (not_lt.mp hab) θ.alpha_add_beta_nonneg
      refine ⟨0, fun _ => 0, le_rfl, fun N => by simp, fun n => ?_⟩
      obtain ⟨hf₂_int, hf₂_le⟩ := integral_birth_term_le θ i n
      have hce_int : ∫ ω, inDegSubmartingale θ i (n + 1) ω ∂(hrnPathLaw θ) =
          (∫ ω, inDegSubmartingale θ i n ω ∂(hrnPathLaw θ)) +
            ∫ ω, (1 / prodScaleIn θ (n + 1) ω) *
              ((θ.alpha * θ.deltaIn + θ.gamma * (1 + θ.deltaIn)) *
                (if (ω n).vertexCount = i - 1 then 1 else 0)) ∂(hrnPathLaw θ) := by
        rw [← integral_condExp (ℱ.le n),
          ← integral_add (integrable_inDegSubmartingale θ i n) hf₂_int]
        refine integral_congr_ae ?_
        filter_upwards [condExp_inDegSubmartingale_succ_piLE θ hi n] with ω hω
        rw [hω, hab0]; ring
      linarith
  obtain ⟨S_rem, f_rem, hS_nn, hS_le, hstep⟩ := hexists_rem
  let K : ℝ := (1 + θ.deltaIn) + S_rem +
    (θ.alpha * θ.deltaIn + θ.gamma * (1 + θ.deltaIn)) * (1 - θ.beta)⁻¹
  have hK_nn : 0 ≤ K := add_nonneg (add_nonneg (by linarith [θ.deltaIn_pos]) hS_nn)
    (mul_nonneg hcb_nn (by positivity))
  refine ⟨⟨K, hK_nn⟩, fun n => ?_⟩
  have hm : Measurable (inDegSubmartingale θ i n) :=
    (adapted_inDegSubmartingale θ i n).mono (ℱ.le n) le_rfl
  rw [eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable]
  simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (inDegSubmartingale_nonneg θ i n _)]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_inDegSubmartingale θ i n)
    (Eventually.of_forall (inDegSubmartingale_nonneg θ i n))]
  have hKn : ∫ ω, inDegSubmartingale θ i n ω ∂(hrnPathLaw θ) ≤ K := by
    have h1 := le_of_step_diff_le (f := fun m => ∫ ω, inDegSubmartingale θ i m ω ∂(hrnPathLaw θ))
      hM0 hstep n
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have h2 := hS_le n
    have h3 := mul_le_mul_of_nonneg_left (sum_range_birth_prob_le θ hβ hi n) hcb_nn
    dsimp only [K]; linarith
  exact (ENNReal.ofReal_le_ofReal hKn).trans_eq (ENNReal.ofReal_eq_coe_nnreal hK_nn)

/-- Almost-sure martingale convergence of $\overline{M}_n^{\mathrm{in}}(i)$ whenever $p > 0$,
$\beta < 1$, and $i \ge 1$. -/
theorem ae_tendsto_inDegSubmartingale (θ : HRNParams) (hp : 0 < θ.p)
    (hβ : θ.beta < 1) {i : ℕ} (hi : 1 ≤ i) :
    ∀ᵐ ω ∂(hrnPathLaw θ),
      Filter.Tendsto (fun n => inDegSubmartingale θ i n ω) Filter.atTop
        (nhds ((MeasureTheory.Filtration.piLE.limitProcess
          (inDegSubmartingale θ i) (hrnPathLaw θ)) ω)) := by
  obtain ⟨R, hR⟩ := exists_bound_eLpNorm_inDegSubmartingale θ hp hβ hi
  exact (submartingale_inDegSubmartingale θ hi).ae_tendsto_limitProcess
    (lt_of_le_of_lt (iSup_le hR) ENNReal.coe_lt_top)

/-! ### Growth-Exponent Monotonicity in $p$ and Conditional Increment Lower Bounds -/

/-- Adding uniform attachment ($p < 1$) strictly reduces the out-degree growth exponent compared
with pure preferential attachment ($p = 1$) whenever $\beta + \gamma > 0$. -/
theorem HRNParams.growthExpOut_strictMono_p (θ : HRNParams) (hbg : 0 < θ.beta + θ.gamma)
    (hp : θ.p < 1) :
    θ.growthExpOut <
      ({ θ with p := 1, p_nonneg := zero_le_one, p_le_one :=
        le_rfl } : HRNParams).growthExpOut := by
  rw [HRNParams.growthExpOut_eq_swapInOut, HRNParams.growthExpOut_eq_swapInOut]
  have hab : 0 < θ.swapInOut.alpha + θ.swapInOut.beta := by
    simp only [HRNParams.swapInOut_alpha, HRNParams.swapInOut_beta]; linarith
  have hp' : θ.swapInOut.p < 1 := by simpa using hp
  have heq : ({ θ with p := 1, p_nonneg := zero_le_one, p_le_one :=
    le_rfl } : HRNParams).swapInOut =
      ({ θ.swapInOut with p := 1, p_nonneg := zero_le_one, p_le_one := le_rfl } : HRNParams) := by
    ext <;> simp
  rw [heq]
  exact θ.swapInOut.growthExpIn_strictMono_p hab hp'

/-- One-step conditional probability lower bound for an in-degree increment of `1` at step `n + 1`
for any existing vertex $i \in V_n$ given $\mathcal{F}_n$:
$\mathbb{P}(D_i^{\mathrm{in}}(n + 1) - D_i^{\mathrm{in}}(n) = 1 \mid \mathcal{F}_n) \ge
\frac{p(D_i^{\mathrm{in}}(n) + \delta_{\mathrm{in}})(\alpha + \beta)}
{1 + n + \delta_{\mathrm{in}} |V_n|}$. -/
theorem condExp_indicator_inDegree_inc_ge_piLE (θ : HRNParams) (n i : ℕ) :
    ∀ᵐ ω ∂(hrnPathLaw θ), i ∈ (ω n).vertexSet →
      θ.p * (((ω n).inDegree i : ℝ) + θ.deltaIn) * (θ.alpha + θ.beta) /
        (1 + (n : ℝ) + θ.deltaIn * ((ω n).vertexCount : ℝ)) ≤
      (hrnPathLaw θ)[
          {ω : ℕ → HRNState | (ω (n + 1)).inDegree i - (ω n).inDegree i = 1}.indicator
            (fun _ => (1 : ℝ)) |
          MeasureTheory.Filtration.piLE n] ω := by
  filter_upwards [condExp_indicator_inDegree_inc_piLE θ n i, ae_isHRNTraj θ] with ω hω htraj hi
  rw [hω, ite_eq_left_iff.mpr (fun h => absurd hi h), (ω n).sum_inDegree_add_delta,
    htraj.edges_length n, Nat.cast_add_one]
  have hden : ((n : ℝ) + 1 + θ.deltaIn * ((ω n).vertexCount : ℝ)) =
      1 + (n : ℝ) + θ.deltaIn * ((ω n).vertexCount : ℝ) := by ring
  have hrem : 0 ≤ (θ.alpha + θ.beta) * ((1 - θ.p) * (1 / ((ω n).vertexCount : ℝ))) :=
    mul_nonneg θ.alpha_add_beta_nonneg
      (mul_nonneg θ.one_sub_p_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)))
  have hmain : (θ.alpha + θ.beta) * (θ.p * ((((ω n).inDegree i : ℝ) + θ.deltaIn) /
      (1 + (n : ℝ) + θ.deltaIn * ((ω n).vertexCount : ℝ)))) =
      θ.p * (((ω n).inDegree i : ℝ) + θ.deltaIn) * (θ.alpha + θ.beta) /
        (1 + (n : ℝ) + θ.deltaIn * ((ω n).vertexCount : ℝ)) := by ring
  rw [hden]
  linarith [hmain, hrem]

/-- One-step conditional probability lower bound for an out-degree increment of `1` at step `n + 1`
for any existing vertex $i \in V_n$ given $\mathcal{F}_n$:
$\mathbb{P}(D_i^{\mathrm{out}}(n + 1) - D_i^{\mathrm{out}}(n) = 1 \mid \mathcal{F}_n) \ge
\frac{p(D_i^{\mathrm{out}}(n) + \delta_{\mathrm{out}})(\beta + \gamma)}
{1 + n + \delta_{\mathrm{out}} |V_n|}$. -/
theorem condExp_indicator_outDegree_inc_ge_piLE (θ : HRNParams) (n i : ℕ) :
    ∀ᵐ ω ∂(hrnPathLaw θ), i ∈ (ω n).vertexSet →
      θ.p * (((ω n).outDegree i : ℝ) + θ.deltaOut) * (θ.beta + θ.gamma) /
        (1 + (n : ℝ) + θ.deltaOut * ((ω n).vertexCount : ℝ)) ≤
      (hrnPathLaw θ)[
          {ω : ℕ → HRNState | (ω (n + 1)).outDegree i - (ω n).outDegree i = 1}.indicator
            (fun _ => (1 : ℝ)) |
          MeasureTheory.Filtration.piLE n] ω := by
  filter_upwards [condExp_indicator_outDegree_inc_piLE θ n i, ae_isHRNTraj θ] with ω hω htraj hi
  rw [hω, ite_eq_left_iff.mpr (fun h => absurd hi h), (ω n).sum_outDegree_add_delta,
    htraj.edges_length n, Nat.cast_add_one]
  have hden : ((n : ℝ) + 1 + θ.deltaOut * ((ω n).vertexCount : ℝ)) =
      1 + (n : ℝ) + θ.deltaOut * ((ω n).vertexCount : ℝ) := by ring
  have hrem : 0 ≤ (θ.beta + θ.gamma) * ((1 - θ.p) * (1 / ((ω n).vertexCount : ℝ))) :=
    mul_nonneg θ.beta_add_gamma_nonneg
      (mul_nonneg θ.one_sub_p_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)))
  have hmain : (θ.beta + θ.gamma) * (θ.p * ((((ω n).outDegree i : ℝ) + θ.deltaOut) /
      (1 + (n : ℝ) + θ.deltaOut * ((ω n).vertexCount : ℝ)))) =
      θ.p * (((ω n).outDegree i : ℝ) + θ.deltaOut) * (θ.beta + θ.gamma) /
        (1 + (n : ℝ) + θ.deltaOut * ((ω n).vertexCount : ℝ)) := by ring
  rw [hden]
  linarith [hmain, hrem]

end

end Papers.arxiv_2101_04611
