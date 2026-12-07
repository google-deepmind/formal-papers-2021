module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congliang Chen, Li Shen, Fangyu Zou, Wei
   Liu, "Towards Practical Adam: Non-Convexity, Convergence Theory, and Mini-Batch
   Acceleration", arXiv:2101.05471 (v1), https://arxiv.org/abs/2101.05471. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05471.StochasticLemmas
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Convergence Theory of Generic Adam (`arXiv:2101.05471v2`)

This module formalizes the main convergence theorems and corollaries for Generic Adam
(Algorithm 1) in Sections 2 and 3 of Chen, Shen, Zou, and Liu (`arXiv:2101.05471v2`) under
standard Lean axioms:

1. Product-measure representation of the uniform random iterate `τ ~ Unif({1, ..., T})` and
   equivalence with `expectedUniformGradNorm` and `IsEpsStationary`.
2. Theorem 1 (`convergence_in_expectation`, Eq. `1-058`, `sample.tex:259-274, 1753-1816`).
3. Corollary 1 (`constant-theta`, `sample.tex:343-352`).
4. Corollary 2 (`convergence`, Sufficient Condition `(SC)`, `sample.tex:363-371`).
5. Corollary 3 (`poly-setting`, `sample.tex:377-396, 1819-1854`) and remark specializations for
   AdaEMA, AdamNC, and RMSProp (`sample.tex:398-428`).
6. Corollary 4 (`practical_adam`, `sample.tex:505-520, 1856-1874`) in both repaired
   (`constC5Repaired`) and literal (`constC5Literal`, for `θ ≤ 1`) forms.
-/

namespace Papers.arxiv_2101_05471

open MeasureTheory Filter Topology BigOperators
open scoped RealInnerProductSpace ENNReal

noncomputable section

public section

/-! ### Private Measure, Sum, and Positivity Helpers -/

private theorem Icc_one_succ (n : ℕ) :
    Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private theorem integrable_uniformOfFinset {s : Finset ℕ} (hs : s.Nonempty) (ψ : ℕ → ℝ) :
    Integrable ψ (Measure.uniformOfFinset s) := by
  rw [Measure.uniformOfFinset]
  refine integrable_finsetSum_measure.mpr fun a _ => (integrable_dirac (by simp)).smul_measure ?_
  exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hs.card_pos.ne')

private theorem integral_uniformOfFinset {s : Finset ℕ} (hs : s.Nonempty) (ψ : ℕ → ℝ) :
    ∫ t, ψ t ∂(Measure.uniformOfFinset s) = (s.card : ℝ)⁻¹ * ∑ t ∈ s, ψ t := by
  rw [Measure.uniformOfFinset, integral_finsetSum_measure]
  · simp_rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ← Finset.mul_sum]
  · intro a _
    exact (integrable_dirac (by simp)).smul_measure
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hs.card_pos.ne'))

private theorem ae_mem_uniformOfFinset (s : Finset ℕ) :
    ∀ᵐ t ∂(Measure.uniformOfFinset s), t ∈ s := by
  rw [ae_iff, Measure.uniformOfFinset_apply]; simp

private theorem rpow_neg_le_antideriv_diff {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≠ 1)
    {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ (-p) ≤
      (k : ℝ) ^ (1 - p) / (1 - p) - ((k - 1 : ℕ) : ℝ) ^ (1 - p) / (1 - p) := by
  let a : ℝ := ((k - 1 : ℕ) : ℝ)
  let b : ℝ := (k : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr (by omega)
  have hba : b - a = 1 := by
    dsimp only [a, b]; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
  have hab : a < b := by linarith
  let g : ℝ → ℝ := fun x => x ^ (1 - p) / (1 - p)
  have h1p_ne : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun x hx =>
    ((continuousAt_id.rpow_const (Or.inl (lt_of_lt_of_le ha_pos hx.1).ne')).div_const
      (1 - p)).continuousWithinAt
  have hg_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt g (x ^ (-p)) x := fun x hx => by
    have hd := (Real.hasDerivAt_rpow_const (p := 1 - p)
      (Or.inl (lt_trans ha_pos hx.1).ne')).div_const (1 - p)
    convert hd using 1
    rw [show (1 - p) - 1 = -p by ring, mul_div_cancel_left₀ _ h1p_ne]
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g (fun x => x ^ (-p)) hab hg_cont hg_deriv
  rw [hba, div_one] at hc_eq
  have hle := Real.rpow_le_rpow_of_nonpos (lt_trans ha_pos hc_mem.1) hc_mem.2.le
    (neg_nonpos.mpr hp0)
  rwa [hc_eq] at hle

private theorem sum_Icc_rpow_neg_le_div {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ (-p) ≤ (T : ℝ) ^ (1 - p) / (1 - p) := by
  induction T, hT using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow]
    exact (one_le_div (sub_pos.mpr hp1)).mpr (by linarith)
  | succ n hn ih =>
    rw [Icc_one_succ n, Finset.sum_insert (by simp)]
    have hstep := rpow_neg_le_antideriv_diff hp0 hp1.ne (by omega : 2 ≤ n + 1)
    rw [Nat.add_sub_cancel] at hstep
    linarith

private theorem sum_Icc_rpow_neg_le_of_one_lt {p : ℝ} (hp1 : 1 < p) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ (-p) ≤ 1 + 1 / (p - 1) := by
  have hsub : ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ (-p) ≤
      1 + ((T : ℝ) ^ (1 - p) / (1 - p) - 1 / (1 - p)) := by
    induction T, hT using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow, sub_self,
        add_zero, le_refl]
    | succ n hn ih =>
      rw [Icc_one_succ n, Finset.sum_insert (by simp)]
      have hstep := rpow_neg_le_antideriv_diff (by linarith) hp1.ne' (by omega : 2 ≤ n + 1)
      rw [Nat.add_sub_cancel] at hstep
      linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have h1p_neg : 1 - p < 0 := sub_neg.mpr hp1
  have hneg : (T : ℝ) ^ (1 - p) / (1 - p) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hT_pos _).le h1p_neg.le
  have heq : -(1 / (1 - p)) = 1 / (p - 1) := by
    have h1 : 1 - p ≠ 0 := h1p_neg.ne
    have h2 : p - 1 ≠ 0 := (sub_pos.mpr hp1).ne'
    field_simp; ring
  linarith

private theorem sum_Icc_inv_le_one_add_log {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, ((t : ℝ))⁻¹ ≤ 1 + Real.log T := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Icc_one_succ n, Finset.sum_insert (by simp)]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
    rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at hlog
    have hdiv : 1 - (n : ℝ) / ((n + 1 : ℕ) : ℝ) = (((n + 1 : ℕ) : ℝ))⁻¹ := by
      push_cast; have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    linarith

private theorem expectedUniformGradNorm_nonneg {d : ℕ} {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) (f : EuclideanSpace ℝ (Fin d) → ℝ) (α β θ : ℕ → ℝ) (ε : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    0 ≤ expectedUniformGradNorm μ f α β θ ε x₁ g T := by
  rw [expectedUniformGradNorm_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _)

private theorem constC3_nonneg {C₀ C₁ γ χ₁ L βMax θ₁ G : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hχ₁ : 0 ≤ χ₁) (hL : 0 ≤ L) (hβ0 : 0 ≤ βMax) (hβ1 : βMax < 1) (hθ₁ : 0 < θ₁)
    (hG : 0 ≤ G) :
    0 ≤ constC3 C₀ C₁ γ χ₁ L βMax θ₁ G := by
  rw [constC3_def, constC2_def, constC2'_def]
  have hsγ : 0 < 1 - Real.sqrt γ := by
    rw [sub_pos, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hγ0 hγ1
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1β : 0 < 1 - βMax := sub_pos.mpr hβ1
  positivity

private theorem constC_nonneg {d : ℕ} {C₀ C₃ C₄ G ε βMax χ₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (hε : 0 ≤ ε)
    (hβ1 : βMax < 1) (hχ₁ : 0 ≤ χ₁) :
    0 ≤ constC d C₀ C₃ C₄ G ε βMax χ₁ := by
  rw [constC_def]
  have hlog : 0 ≤ Real.log (1 + G ^ 2 / (ε * d)) := Real.log_nonneg (by
    have hnn : 0 ≤ G ^ 2 / (ε * d) := div_nonneg (sq_nonneg G) (mul_nonneg hε (Nat.cast_nonneg d))
    linarith)
  have h1β : 0 < 1 - βMax := sub_pos.mpr hβ1
  positivity

private theorem constC'_nonneg {d : ℕ} {C₀ C₃ G ε βMax θ₁ : ℝ}
    (hC₃ : 0 ≤ C₃) (hβ1 : βMax < 1) (hθ₁ : 0 < θ₁) :
    0 ≤ constC' d C₀ C₃ G ε βMax θ₁ := by
  rw [constC'_def]
  have h1β : 0 < 1 - βMax := sub_pos.mpr hβ1
  positivity

private theorem constC6_nonneg {α θVal L β γ G : ℝ}
    (hα : 0 ≤ α) (hθ : 0 < θVal) (hL : 0 ≤ L) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hG : 0 ≤ G) :
    0 ≤ constC6 α θVal L β γ G := by
  rw [constC6_def]
  have hsγ : 0 < 1 - Real.sqrt γ := by
    rw [sub_pos, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hγ0 hγ1
  positivity

private theorem constC5Repaired_nonneg {d : ℕ} {G ε α β C₄ C₆ θVal : ℝ}
    (hε : 0 ≤ ε) (hα : 0 < α) (hβ1 : β < 1) (hC₄ : 0 ≤ C₄) (hC₆ : 0 ≤ C₆) :
    0 ≤ constC5Repaired d G ε α β C₄ C₆ θVal := by
  rw [constC5Repaired_def]
  have hlog : 0 ≤ Real.log (1 + G ^ 2 / (ε * d)) := Real.log_nonneg (by
    have hnn : 0 ≤ G ^ 2 / (ε * d) := div_nonneg (sq_nonneg G) (mul_nonneg hε (Nat.cast_nonneg d))
    linarith)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  positivity

/-! ### 1. Uniform Random Index `τ` Bridge -/

section UniformIndex

variable {d : ℕ} {Ω : Type*} {m₀ : MeasurableSpace Ω}
variable {ℱ : Filtration ℕ m₀} {μ : Measure[m₀] Ω}
variable {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L G ε βMax θLim C₀ θ' : ℝ}
variable {α β θ a : ℕ → ℝ} {N : ℕ} {x₁ : EuclideanSpace ℝ (Fin d)}
variable {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

/-- The uniform measure on `{1, ..., T}` is a probability measure whenever `T ≥ 1`. -/
theorem isProbabilityMeasure_uniformOfFinset_Icc {T : ℕ} (hT : 1 ≤ T) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.Icc 1 T)) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp [Nat.card_Icc, show T + 1 - 1 = T by omega,
    ENNReal.div_self (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top T)]

/-- Expectation over `(ω, τ) ~ μ × Unif({1, ..., T})` equals `expectedUniformGradNorm`. -/
theorem integral_prod_uniformIndex_norm_grad [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {T : ℕ} (hT : 1 ≤ T) :
    ∫ p : Ω × ℕ, ‖gradient f (xSeq α β θ ε x₁ g p.2 p.1)‖
        ∂(μ.prod (Measure.uniformOfFinset (Finset.Icc 1 T))) =
      expectedUniformGradNorm μ f α β θ ε x₁ g T := by
  let ν : Measure ℕ := Measure.uniformOfFinset (Finset.Icc 1 T)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_uniformOfFinset_Icc hT
  let φ : Ω × ℕ → ℝ := fun p => ‖gradient f (xSeq α β θ ε x₁ g p.2 p.1)‖
  have hmeas : Measurable φ := by
    intro s hs
    have heq : φ ⁻¹' s =
        ⋃ t : ℕ, ((fun ω => ‖gradient f (xSeq α β θ ε x₁ g t ω)‖) ⁻¹' s) ×ˢ
          ({t} : Set ℕ) := by
      ext ⟨ω, t⟩; simp [φ, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    rw [heq]
    refine MeasurableSet.iUnion fun t => MeasurableSet.prod ?_ (measurableSet_singleton t)
    exact ((hA.lipschitz_grad.continuous_gradient.norm).comp_stronglyMeasurable
      ((stronglyMeasurable_xSeq hA.g_meas t).mono (ℱ.le (t - 1)))).measurable hs
  have hIcc_ne : (Finset.Icc 1 T).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  have hint_φ : Integrable φ (μ.prod ν) := by
    rw [integrable_prod_iff' hmeas.stronglyMeasurable.aestronglyMeasurable]
    refine ⟨?_, integrable_uniformOfFinset hIcc_ne _⟩
    filter_upwards [ae_mem_uniformOfFinset (Finset.Icc 1 T)] with t ht
    exact integrable_norm_grad_xSeq hR hC hA (Finset.mem_Icc.mp ht).1
  rw [integral_prod_symm φ hint_φ, integral_uniformOfFinset hIcc_ne, expectedUniformGradNorm_def]
  have hcard : ((Finset.Icc 1 T).card : ℝ) = (T : ℝ) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  rw [hcard]

/-- `ε`-stationarity of the uniformly sampled iterate `x_τ` in terms of
`expectedUniformGradNorm`. -/
theorem isEpsStationary_uniformIndex_iff [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {T : ℕ} (hT : 1 ≤ T)
    (εTarget : ℝ) :
    IsEpsStationary (μ.prod (Measure.uniformOfFinset (Finset.Icc 1 T))) f
        (fun p => xSeq α β θ ε x₁ g p.2 p.1) εTarget ↔
      expectedUniformGradNorm μ f α β θ ε x₁ g T ≤ εTarget := by
  rw [isEpsStationary_iff, integral_prod_uniformIndex_norm_grad hR hC hA hT]

end UniformIndex

/-! ### 2. Theorem 1: `convergence_in_expectation` (`sample.tex:259-274, 1753-1816`) -/

section Theorem1

variable {d : ℕ} {Ω : Type*} {m₀ : MeasurableSpace Ω}
variable {ℱ : Filtration ℕ m₀} {μ : Measure[m₀] Ω}
variable {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L G ε βMax θLim C₀ θ' : ℝ}
variable {α β θ a : ℕ → ℝ} {N : ℕ} {x₁ : EuclideanSpace ℝ (Fin d)}
variable {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

/-- Theorem 1 (`convergence_in_expectation`, Eq. `1-058`, `sample.tex:259-274, 1753-1816`):
non-asymptotic expected gradient norm bound for Generic Adam under (A1)–(A4) and (R1)–(R3). -/
theorem convergence_in_expectation (hd : 1 ≤ d) [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {T : ℕ} (hT : 1 ≤ T) :
    let C₁ := constC1 θ θ' N
    let γ := gammaVal βMax θ'
    let C₃ := constC3 C₀ C₁ γ (chiSeq α θ 1) L βMax (θ 1) G
    let C₄ := constC4 f x₁ fStar
    let C := constC d C₀ C₃ C₄ G ε βMax (chiSeq α θ 1)
    let C' := constC' d C₀ C₃ G ε βMax (θ 1)
    expectedUniformGradNorm μ f α β θ ε x₁ g T ≤ Real.sqrt (boundT C C' α θ T) := by
  intro C₁ γ C₃ C₄ C C'
  let W : ℝ := ∫ ω, (∑ t ∈ Finset.Icc 1 T,
    weightedNormSq (etaHatSeq ℱ μ α θ ε g t ω) (gradient f (xSeq α β θ ε x₁ g t ω))) ∂μ
  have hdesc := descent_sum_bound hR hC hA T
  have hM := sum_MVal_le_main hd hR hC hA hT
  dsimp only at hM
  change ∑ t ∈ Finset.Icc 1 T, MVal μ f L α β θ ε x₁ g t ≤
      -((1 - βMax) / 2) * W +
        (C₃ * C₀ * (d : ℝ) / θ 1) * ∑ t ∈ Finset.Icc 1 T, α t * Real.sqrt (1 - θ t) +
        C₃ * C₀ * (d : ℝ) * chiSeq α θ 1 * Real.log (1 + G ^ 2 / (ε * d)) at hM
  have h1β : 0 < 1 - βMax := sub_pos.mpr hR.betaMax_lt_one
  have hW_le : W ≤ (2 / (1 - βMax)) * (C₄ +
      C₃ * C₀ * (d : ℝ) * chiSeq α θ 1 * Real.log (1 + G ^ 2 / (ε * d)) +
      (C₃ * C₀ * (d : ℝ) / θ 1) * ∑ t ∈ Finset.Icc 1 T, α t * Real.sqrt (1 - θ t)) := by
    have hC₄_eq : C₄ = f x₁ - fStar := constC4_def f x₁ fStar
    have hrearr : ((1 - βMax) / 2) * W ≤
        C₄ + C₃ * C₀ * (d : ℝ) * chiSeq α θ 1 * Real.log (1 + G ^ 2 / (ε * d)) +
          (C₃ * C₀ * (d : ℝ) / θ 1) * ∑ t ∈ Finset.Icc 1 T, α t * Real.sqrt (1 - θ t) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hrearr (div_pos zero_lt_two h1β).le
    have hcancel : (2 / (1 - βMax)) * (((1 - βMax) / 2) * W) = W := by
      have hne : 1 - βMax ≠ 0 := h1β.ne'; field_simp
    rwa [hcancel] at hmul
  have heug := expectedUniformGradNorm_le hd hR hC hA hT
  change expectedUniformGradNorm μ f α β θ ε x₁ g T ≤
    Real.sqrt (C₀ * Real.sqrt (G ^ 2 + ε * d) / ((T : ℝ) * α T) * W) at heug
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hαT_pos : 0 < α T := hR.alpha_pos T hT
  have hpref_nn : 0 ≤ C₀ * Real.sqrt (G ^ 2 + ε * d) / ((T : ℝ) * α T) :=
    div_nonneg (mul_nonneg hR.C₀_pos.le (Real.sqrt_nonneg _)) (mul_pos hT_pos hαT_pos).le
  have hbound : C₀ * Real.sqrt (G ^ 2 + ε * d) / ((T : ℝ) * α T) * W ≤ boundT C C' α θ T := by
    have h1 := mul_le_mul_of_nonneg_left hW_le hpref_nn
    have heq : C₀ * Real.sqrt (G ^ 2 + ε * d) / ((T : ℝ) * α T) * ((2 / (1 - βMax)) * (C₄ +
        C₃ * C₀ * (d : ℝ) * chiSeq α θ 1 * Real.log (1 + G ^ 2 / (ε * d)) +
        (C₃ * C₀ * (d : ℝ) / θ 1) * ∑ t ∈ Finset.Icc 1 T, α t * Real.sqrt (1 - θ t))) =
        boundT C C' α θ T := by
      rw [boundT_def]; dsimp only [C, C']; rw [constC_def, constC'_def]
      have h1β_ne : 1 - βMax ≠ 0 := h1β.ne'
      have hθ1_ne : θ 1 ≠ 0 := (hR.theta_pos 1 le_rfl).ne'
      have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
      have hαT_ne : α T ≠ 0 := hαT_pos.ne'
      field_simp
    rwa [heq] at h1
  exact le_trans heug (Real.sqrt_le_sqrt hbound)

/-- Product-space form of Theorem 1 for `τ ~ Unif({1, ..., T})`. -/
theorem convergence_in_expectation_prod (hd : 1 ≤ d) [IsProbabilityMeasure μ]
    (hR : ParamRestrictions α β θ βMax θLim C₀ a) (hC : ThetaCutoff θ βMax θ' N)
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) {T : ℕ} (hT : 1 ≤ T) :
    let C₁ := constC1 θ θ' N
    let γ := gammaVal βMax θ'
    let C₃ := constC3 C₀ C₁ γ (chiSeq α θ 1) L βMax (θ 1) G
    let C₄ := constC4 f x₁ fStar
    let C := constC d C₀ C₃ C₄ G ε βMax (chiSeq α θ 1)
    let C' := constC' d C₀ C₃ G ε βMax (θ 1)
    ∫ p : Ω × ℕ, ‖gradient f (xSeq α β θ ε x₁ g p.2 p.1)‖
        ∂(μ.prod (Measure.uniformOfFinset (Finset.Icc 1 T))) ≤
      Real.sqrt (boundT C C' α θ T) := by
  rw [integral_prod_uniformIndex_norm_grad hR hC hA hT]
  exact convergence_in_expectation hd hR hC hA hT

end Theorem1

/-! ### 3. Corollary 1: Constant-`θ` Lower and Upper Bounds (`sample.tex:343-352`) -/

section Corollary1

/-- Corollary 1 (`constant-theta`, part 1, `sample.tex:343-347`): if `θ_t → θLim < 1`
monotonically and `α_t = η / t^s` with `0 ≤ s < 1`, then `Bound(T) ≥ C' √(1 - θLim)`. -/
theorem boundT_ge_of_tendsto_theta {η s θLim C C' : ℝ} {θ : ℕ → ℝ} {T : ℕ}
    (hη : 0 < η) (hs0 : 0 ≤ s) (_hs1 : s < 1)
    (_hθ_lt : ∀ t ≥ 1, θ t < 1) (hθ_mono : ∀ ⦃i j⦄, 1 ≤ i → i ≤ j → θ i ≤ θ j)
    (hθ_lim : Tendsto θ atTop (𝓝 θLim)) (hθLim : θLim < 1)
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hT : 1 ≤ T) :
    C' * Real.sqrt (1 - θLim) ≤ boundT C C' (fun t => η / (t : ℝ) ^ s) θ T := by
  let α : ℕ → ℝ := fun t => η / (t : ℝ) ^ s
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hαT_pos : 0 < α T := div_pos hη (Real.rpow_pos_of_pos hT_pos s)
  have hden_pos : 0 < (T : ℝ) * α T := mul_pos hT_pos hαT_pos
  have hsqrt_nn : 0 ≤ Real.sqrt (1 - θLim) := (Real.sqrt_pos.mpr (sub_pos.mpr hθLim)).le
  have hθ_le : ∀ t ≥ 1, θ t ≤ θLim := fun t ht =>
    ge_of_tendsto hθ_lim (Filter.eventually_ge_atTop t |>.mono fun n hn => hθ_mono ht hn)
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      α T * Real.sqrt (1 - θLim) ≤ α t * Real.sqrt (1 - θ t) := fun t ht => by
    obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have hα_ge : α T ≤ α t := div_le_div_of_nonneg_left hη.le (Real.rpow_pos_of_pos ht_pos s)
      (Real.rpow_le_rpow ht_pos.le (Nat.cast_le.mpr htT) hs0)
    exact mul_le_mul hα_ge (Real.sqrt_le_sqrt (by linarith [hθ_le t ht1])) hsqrt_nn
      (div_nonneg hη.le (by positivity))
  have hsum_ge : ((T : ℝ) * α T) * Real.sqrt (1 - θLim) ≤
      ∑ t ∈ Finset.Icc 1 T, α t * Real.sqrt (1 - θ t) := by
    have h1 := Finset.sum_le_sum hterm
    simpa only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_assoc]
      using h1
  rw [boundT_def, le_div_iff₀ hden_pos]
  nlinarith [mul_le_mul_of_nonneg_left hsum_ge hC']

/-- Corollary 1 (`constant-theta`, part 2, `sample.tex:348-352`): two-sided estimate for
`Bound(T)` when `θ_t = θLim < 1` and `α_t = η / t^s` (`0 ≤ s < 1`). -/
theorem boundT_const_theta_bounds {η s θLim C C' : ℝ} {T : ℕ}
    (hη : 0 < η) (hs0 : 0 ≤ s) (hs1 : s < 1) (hθLim : θLim < 1)
    (hC' : 0 ≤ C') (hT : 1 ≤ T) :
    C / (η * (T : ℝ) ^ (1 - s)) + C' * Real.sqrt (1 - θLim) ≤
        boundT C C' (fun t => η / (t : ℝ) ^ s) (fun _ => θLim) T ∧
      boundT C C' (fun t => η / (t : ℝ) ^ s) (fun _ => θLim) T ≤
        C / (η * (T : ℝ) ^ (1 - s)) + C' * Real.sqrt (1 - θLim) / (1 - s) := by
  let α : ℕ → ℝ := fun t => η / (t : ℝ) ^ s
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hTs_pos : 0 < (T : ℝ) ^ s := Real.rpow_pos_of_pos hT_pos s
  have hT1s_pos : 0 < (T : ℝ) ^ (1 - s) := Real.rpow_pos_of_pos hT_pos (1 - s)
  have hden_eq : (T : ℝ) * α T = η * (T : ℝ) ^ (1 - s) := by
    dsimp only [α]; rw [Real.rpow_sub hT_pos, Real.rpow_one]
    have hne : (T : ℝ) ^ s ≠ 0 := hTs_pos.ne'; field_simp
  have hsplit : boundT C C' α (fun _ => θLim) T =
      C / (η * (T : ℝ) ^ (1 - s)) +
        (C' * Real.sqrt (1 - θLim) * ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ (-s)) /
          (T : ℝ) ^ (1 - s) := by
    rw [boundT_def, hden_eq, add_div]; congr 1
    have hsum : ∑ t ∈ Finset.Icc 1 T, α t * Real.sqrt (1 - θLim) =
        η * Real.sqrt (1 - θLim) * ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ (-s) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [α]; rw [Real.rpow_neg (Nat.cast_nonneg t), div_eq_mul_inv]; ring
    rw [hsum]; have hη_ne : η ≠ 0 := hη.ne'; field_simp
  have hsum_lo : (T : ℝ) ^ (1 - s) ≤ ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ (-s) := by
    have h1 := Finset.sum_le_sum fun t (ht : t ∈ Finset.Icc 1 T) =>
      Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp ht).1; omega))
        (Nat.cast_le.mpr (Finset.mem_Icc.mp ht).2) (neg_nonpos.mpr hs0)
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
    rwa [show (T : ℝ) * (T : ℝ) ^ (-s) = (T : ℝ) ^ (1 - s) by
      rw [Real.rpow_sub hT_pos, Real.rpow_one, Real.rpow_neg hT_pos.le, div_eq_mul_inv]] at h1
  have hfac_nn : 0 ≤ C' * Real.sqrt (1 - θLim) :=
    mul_nonneg hC' (Real.sqrt_pos.mpr (sub_pos.mpr hθLim)).le
  rw [hsplit]
  refine ⟨?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hsum_lo hfac_nn
    have hlo := (le_div_iff₀ hT1s_pos).mpr h1
    linarith
  · have hhi1 := mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_le_div hs0 hs1 hT) hfac_nn
    have hhi2 : (C' * Real.sqrt (1 - θLim) * ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ (-s)) /
          (T : ℝ) ^ (1 - s) ≤ C' * Real.sqrt (1 - θLim) / (1 - s) := by
      rw [div_le_iff₀ hT1s_pos]
      have heq : C' * Real.sqrt (1 - θLim) / (1 - s) * (T : ℝ) ^ (1 - s) =
          C' * Real.sqrt (1 - θLim) * ((T : ℝ) ^ (1 - s) / (1 - s)) := by ring
      linarith
    linarith

end Corollary1

/-! ### 4. Corollary 2: Sufficient Condition `(SC)` (`sample.tex:363-371`) -/

section Corollary2

variable {d : ℕ} {Ω : Type*} {m₀ : MeasurableSpace Ω}
variable {ℱ : Filtration ℕ m₀} {μ : Measure[m₀] Ω}
variable {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L G ε βMax C₀ : ℝ}
variable {α β θ a : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
variable {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

/-- Corollary 2 (`convergence`, Sufficient Condition `(SC)`, `sample.tex:363-371`):
Generic Adam converges to a stationary point in expectation under conditions 1–4 of `(SC)`. -/
theorem sufficient_condition_convergence (hd : 1 ≤ d) [IsProbabilityMeasure μ]
    (hα : ∀ t ≥ 1, 0 < α t)
    (hβ0 : ∀ t ≥ 1, 0 ≤ β t) (hβ_le : ∀ t ≥ 1, β t ≤ βMax) (hβMax : βMax < 1)
    (hθ0 : ∀ t ≥ 1, 0 < θ t) (hθ1 : ∀ t ≥ 1, θ t < 1)
    (hθ_mono : ∀ ⦃i j⦄, 1 ≤ i → i ≤ j → θ i ≤ θ j)
    (hC₀ : 0 < C₀) (ha_anti : ∀ ⦃i j⦄, 1 ≤ i → i ≤ j → a j ≤ a i)
    (ha_le : ∀ t ≥ 1, a t ≤ chiSeq α θ t) (hχ_le : ∀ t ≥ 1, chiSeq α θ t ≤ C₀ * a t)
    (hSC4 : Tendsto
      (fun T : ℕ => (∑ t ∈ Finset.Icc 1 T, α t * Real.sqrt (1 - θ t)) / ((T : ℝ) * α T))
      atTop (𝓝 0))
    (hA : AdamAssumptions ℱ μ f fStar L G ε α β θ x₁ g) :
    Tendsto (fun T => expectedUniformGradNorm μ f α β θ ε x₁ g T) atTop (𝓝 0) := by
  let θShift : ℕ → ℝ := fun t => if t = 0 then θ 1 else θ t
  have hθShift_mono : Monotone θShift := fun i j hij => by
    dsimp only [θShift]
    split_ifs <;> first | omega | exact le_rfl | exact hθ_mono (by omega) (by omega)
  have hθShift_bdd : BddAbove (Set.range θShift) := by
    refine ⟨1, ?_⟩; rintro _ ⟨t, rfl⟩; dsimp only [θShift]
    split_ifs <;> [exact (hθ1 1 le_rfl).le; exact (hθ1 t (by omega)).le]
  let θLim : ℝ := ⨆ t : ℕ, θShift t
  have hθ_tend : Tendsto θ atTop (𝓝 θLim) := by
    refine (tendsto_atTop_ciSup hθShift_mono hθShift_bdd).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    dsimp only [θShift]
    split_ifs with h
    · exact absurd h (by omega)
    · rfl
  have hθ_le_lim : ∀ t ≥ 1, θ t ≤ θLim := fun t ht =>
    ge_of_tendsto hθ_tend (Filter.eventually_ge_atTop t |>.mono fun n hn => hθ_mono ht hn)
  have hθLim_le_one : θLim ≤ 1 :=
    le_of_tendsto hθ_tend (Filter.eventually_ge_atTop 1 |>.mono fun t ht => (hθ1 t ht).le)
  have hθLim_eq_one : θLim = 1 := by
    by_contra hne
    have hlt : θLim < 1 := lt_of_le_of_ne hθLim_le_one hne
    have hpos : 0 < Real.sqrt (1 - θLim) / C₀ :=
      div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hlt)) hC₀
    have hα_cmp : ∀ ⦃i t : ℕ⦄, 1 ≤ i → i ≤ t → α t ≤ C₀ * α i := fun i t hi hit => by
      have ht : 1 ≤ t := le_trans hi hit
      have h1t : 0 < Real.sqrt (1 - θ t) := Real.sqrt_pos.mpr (sub_pos.mpr (hθ1 t ht))
      have h1i : 0 < Real.sqrt (1 - θ i) := Real.sqrt_pos.mpr (sub_pos.mpr (hθ1 i hi))
      have hχ_cmp := le_trans (hχ_le t ht)
        (mul_le_mul_of_nonneg_left (le_trans (ha_anti hi hit) (ha_le i hi)) hC₀.le)
      rw [show α t = chiSeq α θ t * Real.sqrt (1 - θ t) by
            rw [chiSeq_def, div_mul_cancel₀ _ h1t.ne'],
          show α i = chiSeq α θ i * Real.sqrt (1 - θ i) by
            rw [chiSeq_def, div_mul_cancel₀ _ h1i.ne'], ← mul_assoc]
      exact mul_le_mul hχ_cmp (Real.sqrt_le_sqrt (by linarith [hθ_mono hi hit])) h1t.le
        (mul_nonneg hC₀.le (by rw [chiSeq_def]; exact div_nonneg (hα i hi).le h1i.le))
    have hlb : ∀ T ≥ 1,
        Real.sqrt (1 - θLim) / C₀ ≤
          (∑ t ∈ Finset.Icc 1 T, α t * Real.sqrt (1 - θ t)) / ((T : ℝ) * α T) := fun T hT => by
      have hden_pos : 0 < (T : ℝ) * α T := mul_pos (Nat.cast_pos.mpr (by omega)) (hα T hT)
      have hterm : ∀ t ∈ Finset.Icc 1 T,
          (α T / C₀) * Real.sqrt (1 - θLim) ≤ α t * Real.sqrt (1 - θ t) := fun t ht => by
        obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
        exact mul_le_mul ((div_le_iff₀ hC₀).mpr (by linarith [hα_cmp ht1 htT]))
          (Real.sqrt_le_sqrt (by linarith [hθ_le_lim t ht1])) (Real.sqrt_nonneg _) (hα t ht1).le
      have hsum_ge : (T : ℝ) * ((α T / C₀) * Real.sqrt (1 - θLim)) ≤
          ∑ t ∈ Finset.Icc 1 T, α t * Real.sqrt (1 - θ t) := by
        simpa only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] using
          Finset.sum_le_sum hterm
      rw [le_div_iff₀ hden_pos]
      calc Real.sqrt (1 - θLim) / C₀ * ((T : ℝ) * α T)
          = (T : ℝ) * ((α T / C₀) * Real.sqrt (1 - θLim)) := by ring
        _ ≤ ∑ t ∈ Finset.Icc 1 T, α t * Real.sqrt (1 - θ t) := hsum_ge
    have hge := ge_of_tendsto hSC4 (Filter.eventually_ge_atTop 1 |>.mono hlb)
    linarith
  have hβMax_nn : 0 ≤ βMax := le_trans (hβ0 1 le_rfl) (hβ_le 1 le_rfl)
  have hR : ParamRestrictions α β θ βMax 1 C₀ a :=
    ⟨hα, hβ0, hβ_le, hβMax, hθ0, hθ1, hθ_mono, hθLim_eq_one ▸ hθ_tend, by nlinarith, ha_anti, hC₀,
      ha_le, hχ_le⟩
  let θ' : ℝ := (βMax ^ 2 + 1) / 2
  obtain ⟨N, hC⟩ := exists_thetaCutoff_of_lt hR (θ' := θ') (by dsimp only [θ']; nlinarith)
    (by dsimp only [θ']; nlinarith)
  let C₃ := constC3 C₀ (constC1 θ θ' N) (gammaVal βMax θ') (chiSeq α θ 1) L βMax (θ 1) G
  let C := constC d C₀ C₃ (constC4 f x₁ fStar) G ε βMax (chiSeq α θ 1)
  let C' := constC' d C₀ C₃ G ε βMax (θ 1)
  have hc1_pos : 0 < α 1 * Real.sqrt (1 - θ 1) :=
    mul_pos (hα 1 le_rfl) (Real.sqrt_pos.mpr (sub_pos.mpr (hθ1 1 le_rfl)))
  have hinv_tend : Tendsto (fun T : ℕ => ((T : ℝ) * α T)⁻¹) atTop (𝓝 0) := by
    have hmul_tend : Tendsto (fun T : ℕ => (α 1 * Real.sqrt (1 - θ 1)) * ((T : ℝ) * α T)⁻¹)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSC4 ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with T hT
        exact mul_nonneg hc1_pos.le
          (inv_nonneg.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) (hα T hT)).le)
      · filter_upwards [Filter.eventually_ge_atTop 1] with T hT
        have hden_pos : 0 < (T : ℝ) * α T := mul_pos (Nat.cast_pos.mpr (by omega)) (hα T hT)
        have hsingle : α 1 * Real.sqrt (1 - θ 1) ≤
            ∑ t ∈ Finset.Icc 1 T, α t * Real.sqrt (1 - θ t) :=
          Finset.single_le_sum (fun t ht => mul_nonneg
            (hα t (Finset.mem_Icc.mp ht).1).le (Real.sqrt_nonneg (1 - θ t)))
            (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)
        rw [div_eq_mul_inv, mul_comm _ ((T : ℝ) * α T)⁻¹]; nth_rw 1 [mul_comm]
        exact mul_le_mul_of_nonneg_right hsingle (inv_nonneg.mpr hden_pos.le)
    have hres := hmul_tend.const_mul (α 1 * Real.sqrt (1 - θ 1))⁻¹
    rw [mul_zero] at hres
    refine hres.congr' (Filter.Eventually.of_forall fun T => ?_)
    rw [← mul_assoc, inv_mul_cancel₀ hc1_pos.ne', one_mul]
  have hbound_tend : Tendsto (fun T : ℕ => boundT C C' α θ T) atTop (𝓝 0) := by
    have heq : (fun T : ℕ => boundT C C' α θ T) = fun T : ℕ =>
        C * ((T : ℝ) * α T)⁻¹ +
          C' * ((∑ t ∈ Finset.Icc 1 T, α t * Real.sqrt (1 - θ t)) / ((T : ℝ) * α T)) := by
      funext T; rw [boundT_def]; ring
    rw [heq]
    simpa only [mul_zero, add_zero] using (hinv_tend.const_mul C).add (hSC4.const_mul C')
  have hsqrt_tend : Tendsto (fun T : ℕ => Real.sqrt (boundT C C' α θ T)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hbound_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_tend ?_ ?_
  · filter_upwards with T; exact expectedUniformGradNorm_nonneg μ f α β θ ε x₁ g T
  · filter_upwards [Filter.eventually_ge_atTop 1] with T hT
    exact convergence_in_expectation hd hR hC hA hT

end Corollary2

/-! ### 5. Corollary 3: Polynomial Family and Specializations (`sample.tex:377-428`) -/

section Corollary3

variable {d : ℕ} {Ω : Type*} {m₀ : MeasurableSpace Ω}
variable {ℱ : Filtration ℕ m₀} {μ : Measure[m₀] Ω}
variable {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L G ε : ℝ}
variable {x₁ : EuclideanSpace ℝ (Fin d)}
variable {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

/-- Polynomial learning-rate schedule `α_t = η / t^s` (`sample.tex:378`). -/
def polyAlpha (η s : ℝ) (t : ℕ) : ℝ :=
  η / (t : ℝ) ^ s

theorem polyAlpha_def (η s : ℝ) (t : ℕ) :
    polyAlpha η s t = η / (t : ℝ) ^ s := by rfl

/-- Polynomial second-moment decay schedule `θ_t` with cutoff `K` (`sample.tex:378-384`). -/
def polyTheta (αParam r : ℝ) (K : ℕ) (t : ℕ) : ℝ :=
  if t < K then 1 - αParam / (K : ℝ) ^ r else 1 - αParam / (t : ℝ) ^ r

theorem polyTheta_def (αParam r : ℝ) (K : ℕ) (t : ℕ) :
    polyTheta αParam r K t =
      if t < K then 1 - αParam / (K : ℝ) ^ r else 1 - αParam / (t : ℝ) ^ r := by rfl

private theorem polyTheta_eq_max {αParam r : ℝ} {K t : ℕ} :
    polyTheta αParam r K t = 1 - αParam / ((max K t : ℕ) : ℝ) ^ r := by
  rw [polyTheta_def]; split_ifs with h
  · rw [max_eq_left h.le]
  · rw [max_eq_right (Nat.le_of_not_lt h)]

/-- The polynomial family `(polyAlpha η s, β, polyTheta αParam r K)` satisfies `ParamRestrictions`
with `θLim = 1`, `C₀ = 1`, and `a = χ` when `0 < r ≤ 2 s` (`sample.tex:377-386`). -/
theorem paramRestrictions_poly {η s αParam r βMax : ℝ} {K : ℕ} {β : ℕ → ℝ}
    (hη : 0 < η) (hαP : 0 < αParam) (hK : 1 ≤ K) (hαK : αParam / (K : ℝ) ^ r < 1)
    (hr0 : 0 < r) (hr2s : r ≤ 2 * s)
    (hβ0 : ∀ t ≥ 1, 0 ≤ β t) (hβ_le : ∀ t ≥ 1, β t ≤ βMax) (hβMax : βMax < 1) :
    ParamRestrictions (polyAlpha η s) β (polyTheta αParam r K) βMax 1 1
      (chiSeq (polyAlpha η s) (polyTheta αParam r K)) := by
  have hs0 : 0 < s := by linarith
  have hα_pos : ∀ t ≥ 1, 0 < polyAlpha η s t := fun t ht => by
    rw [polyAlpha_def]; exact div_pos hη (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) s)
  have hθ_pos : ∀ t ≥ 1, 0 < polyTheta αParam r K t := fun t ht => by
    rw [polyTheta_eq_max]
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
    have hdiv := div_le_div_of_nonneg_left hαP.le (Real.rpow_pos_of_pos hK_pos r)
      (Real.rpow_le_rpow hK_pos.le (Nat.cast_le.mpr (le_max_left K t)) hr0.le)
    linarith
  have hθ_lt_one : ∀ t ≥ 1, polyTheta αParam r K t < 1 := fun t ht => by
    rw [polyTheta_eq_max]
    have hm_pos : (0 : ℝ) < ((max K t : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by omega : 0 < K) (le_max_left K t))
    linarith [div_pos hαP (Real.rpow_pos_of_pos hm_pos r)]
  have hθ_mono : ∀ ⦃i j⦄, 1 ≤ i → i ≤ j →
      polyTheta αParam r K i ≤ polyTheta αParam r K j := fun i j hi hij => by
    rw [polyTheta_eq_max, polyTheta_eq_max]
    have hmi_pos : (0 : ℝ) < ((max K i : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by omega : 0 < K) (le_max_left K i))
    have hdiv := div_le_div_of_nonneg_left hαP.le (Real.rpow_pos_of_pos hmi_pos r)
      (Real.rpow_le_rpow hmi_pos.le (Nat.cast_le.mpr (max_le_max_left K hij)) hr0.le)
    linarith
  have hθ_tend : Tendsto (polyTheta αParam r K) atTop (𝓝 (1 : ℝ)) := by
    have hbase : Tendsto (fun t : ℕ => 1 - αParam / (t : ℝ) ^ r) atTop (𝓝 (1 : ℝ)) := by
      have hrpow : Tendsto (fun t : ℕ => (t : ℝ) ^ r) atTop atTop :=
        (tendsto_rpow_atTop hr0).comp tendsto_natCast_atTop_atTop
      simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hrpow)
    refine hbase.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop K] with t ht
    rw [polyTheta_def, ite_eq_right_iff.mpr fun h => absurd h (Nat.not_lt.mpr ht)]
  have hβMax_nn : 0 ≤ βMax := le_trans (hβ0 1 le_rfl) (hβ_le 1 le_rfl)
  have hχ_formula : ∀ t ≥ 1, chiSeq (polyAlpha η s) (polyTheta αParam r K) t =
      (η / Real.sqrt αParam) *
        ((((max K t : ℕ) : ℝ) / (t : ℝ)) ^ (r / 2) * (t : ℝ) ^ (r / 2 - s)) := fun t ht => by
    rw [chiSeq_def, polyAlpha_def, polyTheta_eq_max, sub_sub_cancel]
    have hm_pos : (0 : ℝ) < ((max K t : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by omega : 0 < K) (le_max_left K t))
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_div : Real.sqrt (αParam / ((max K t : ℕ) : ℝ) ^ r) =
        Real.sqrt αParam / ((max K t : ℕ) : ℝ) ^ (r / 2) := by
      rw [Real.sqrt_div hαP.le]
      conv_lhs => rhs; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos.le]
      congr 2; ring
    rw [hsqrt_div, Real.div_rpow hm_pos.le ht_pos.le (r / 2), Real.rpow_sub ht_pos (r / 2) s]
    have h1 : Real.sqrt αParam ≠ 0 := (Real.sqrt_pos.mpr hαP).ne'
    have h2 : (t : ℝ) ^ (r / 2) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
    have h3 : (t : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
    have h4 : ((max K t : ℕ) : ℝ) ^ (r / 2) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
    field_simp
  have hχ_anti : ∀ ⦃i j⦄, 1 ≤ i → i ≤ j →
      chiSeq (polyAlpha η s) (polyTheta αParam r K) j ≤
        chiSeq (polyAlpha η s) (polyTheta αParam r K) i := fun i j hi hij => by
    have hj : 1 ≤ j := le_trans hi hij
    rw [hχ_formula i hi, hχ_formula j hj]
    have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have hratio_eq : ∀ t : ℕ, 1 ≤ t → ((max K t : ℕ) : ℝ) / (t : ℝ) = max ((K : ℝ) / t) 1 :=
      fun t ht => by
        have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
        by_cases h : K ≤ t
        · rw [max_eq_right h, div_self ht_pos.ne', max_eq_right ((div_le_one ht_pos).mpr
            (Nat.cast_le.mpr h))]
        · have hlt : t < K := Nat.lt_of_not_ge h
          rw [max_eq_left hlt.le, max_eq_left ((one_le_div ht_pos).mpr (Nat.cast_le.mpr hlt.le))]
    have h1 : (((max K j : ℕ) : ℝ) / (j : ℝ)) ^ (r / 2) ≤
        (((max K i : ℕ) : ℝ) / (i : ℝ)) ^ (r / 2) := by
      rw [hratio_eq i hi, hratio_eq j hj]
      exact Real.rpow_le_rpow (by positivity)
        (max_le_max_right 1 (div_le_div_of_nonneg_left (Nat.cast_nonneg K) hi_pos
          (Nat.cast_le.mpr hij))) (by linarith)
    have h2 : (j : ℝ) ^ (r / 2 - s) ≤ (i : ℝ) ^ (r / 2 - s) :=
      Real.rpow_le_rpow_of_nonpos hi_pos (Nat.cast_le.mpr hij) (by linarith)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul h1 h2 (Real.rpow_nonneg hj_pos.le _) (Real.rpow_nonneg (by positivity) _))
      (div_pos hη (Real.sqrt_pos.mpr hαP)).le
  exact ⟨hα_pos, hβ0, hβ_le, hβMax, hθ_pos, hθ_lt_one, hθ_mono, hθ_tend, by nlinarith, hχ_anti,
    one_pos, fun _ _ => le_rfl, fun _ _ => by rw [one_mul]⟩

private theorem boundT_poly_le {η s αParam r C C' : ℝ} {K T : ℕ}
    (hη : 0 < η) (hαP : 0 < αParam) (hr0 : 0 ≤ r) (hK : 1 ≤ K) (hC' : 0 ≤ C') (hT : 1 ≤ T) :
    boundT C C' (polyAlpha η s) (polyTheta αParam r K) T ≤
      C / (η * (T : ℝ) ^ (1 - s)) +
        (C' * Real.sqrt αParam / (T : ℝ) ^ (1 - s)) *
          ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ (-(r / 2 + s)) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT1s_pos : 0 < (T : ℝ) ^ (1 - s) := Real.rpow_pos_of_pos hT_pos (1 - s)
  have hden_eq : (T : ℝ) * polyAlpha η s T = η * (T : ℝ) ^ (1 - s) := by
    rw [polyAlpha_def, Real.rpow_sub hT_pos, Real.rpow_one]
    have hne : (T : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hT_pos s).ne'; field_simp
  have hsum_le : ∑ t ∈ Finset.Icc 1 T,
        polyAlpha η s t * Real.sqrt (1 - polyTheta αParam r K t) ≤
      η * Real.sqrt αParam * ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ (-(r / 2 + s)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht => ?_
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp ht).1; omega)
    have hm_pos : (0 : ℝ) < ((max K t : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by omega : 0 < K) (le_max_left K t))
    have hα_eq : polyAlpha η s t = η * (t : ℝ) ^ (-s) := by
      rw [polyAlpha_def, Real.rpow_neg ht_pos.le, div_eq_mul_inv]
    have hθ_eq : Real.sqrt (1 - polyTheta αParam r K t) =
        Real.sqrt αParam * ((max K t : ℕ) : ℝ) ^ (-(r / 2)) := by
      rw [polyTheta_eq_max, sub_sub_cancel, Real.sqrt_div hαP.le]
      conv_lhs => rhs; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos.le]
      rw [div_eq_mul_inv, ← Real.rpow_neg hm_pos.le]
      congr 1; congr 1; ring
    have hm_le := Real.rpow_le_rpow_of_nonpos ht_pos (Nat.cast_le.mpr (le_max_right K t))
      (by linarith : -(r / 2) ≤ 0)
    have hq_eq : (t : ℝ) ^ (-(r / 2 + s)) = (t : ℝ) ^ (-s) * (t : ℝ) ^ (-(r / 2)) := by
      rw [show -(r / 2 + s) = -s + -(r / 2) by ring, Real.rpow_add ht_pos]
    rw [hα_eq, hθ_eq, hq_eq]
    calc (η * (t : ℝ) ^ (-s)) * (Real.sqrt αParam * ((max K t : ℕ) : ℝ) ^ (-(r / 2)))
        = η * Real.sqrt αParam * ((t : ℝ) ^ (-s) * ((max K t : ℕ) : ℝ) ^ (-(r / 2))) := by ring
      _ ≤ η * Real.sqrt αParam * ((t : ℝ) ^ (-s) * (t : ℝ) ^ (-(r / 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hm_le (Real.rpow_nonneg ht_pos.le _))
            (mul_nonneg hη.le (Real.sqrt_nonneg _))
  rw [boundT_def, hden_eq, add_div]; refine add_le_add le_rfl ?_
  have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hC')
    (mul_pos hη hT1s_pos).le
  have heq : C' * (η * Real.sqrt αParam * ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ (-(r / 2 + s))) /
        (η * (T : ℝ) ^ (1 - s)) =
      C' * Real.sqrt αParam / (T : ℝ) ^ (1 - s) *
        ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ (-(r / 2 + s)) := by
    have h1 : η ≠ 0 := hη.ne'; have h2 : (T : ℝ) ^ (1 - s) ≠ 0 := hT1s_pos.ne'; field_simp
  rwa [heq] at hdiv

/-- Corollary 3 (`poly-setting`, `sample.tex:377-396, 1819-1854`):
asymptotic convergence and the three non-asymptotic rates for `0 < r ≤ 2 s < 2`. -/
theorem poly_setting_convergence (hd : 1 ≤ d) [IsProbabilityMeasure μ]
    {η s αParam r βMax : ℝ} {K : ℕ} {β : ℕ → ℝ}
    (hr0 : 0 < r) (hr2s : r ≤ 2 * s) (hs2 : 2 * s < 2)
    (hη : 0 < η) (hαP : 0 < αParam) (hK : 1 ≤ K) (hαK : αParam / (K : ℝ) ^ r < 1)
    (hβ0 : ∀ t ≥ 1, 0 ≤ β t) (hβ_le : ∀ t ≥ 1, β t ≤ βMax) (hβMax : βMax < 1)
    (hA : AdamAssumptions ℱ μ f fStar L G ε
      (polyAlpha η s) β (polyTheta αParam r K) x₁ g) :
    Tendsto (fun T => expectedUniformGradNorm μ f
        (polyAlpha η s) β (polyTheta αParam r K) ε x₁ g T) atTop (𝓝 0) ∧
      (r / 2 + s < 1 → ∃ M > 0, ∀ T ≥ 1,
        expectedUniformGradNorm μ f (polyAlpha η s) β (polyTheta αParam r K) ε x₁ g T ≤
          M * (T : ℝ) ^ (-(r / 4))) ∧
      (r / 2 + s = 1 → ∃ M > 0, ∀ T ≥ 2,
        expectedUniformGradNorm μ f (polyAlpha η s) β (polyTheta αParam r K) ε x₁ g T ≤
          M * Real.sqrt (Real.log T / (T : ℝ) ^ (1 - s))) ∧
      (1 < r / 2 + s → ∃ M > 0, ∀ T ≥ 1,
        expectedUniformGradNorm μ f (polyAlpha η s) β (polyTheta αParam r K) ε x₁ g T ≤
          M / (T : ℝ) ^ ((1 - s) / 2)) := by
  let α := polyAlpha η s
  let θ := polyTheta αParam r K
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := by linarith
  have hR := paramRestrictions_poly hη hαP hK hαK hr0 hr2s hβ0 hβ_le hβMax
  have hβMax_nn : 0 ≤ βMax := le_trans (hβ0 1 le_rfl) (hβ_le 1 le_rfl)
  let θ' : ℝ := (βMax ^ 2 + 1) / 2
  obtain ⟨N, hC⟩ := exists_thetaCutoff_of_lt hR (θ' := θ') (by dsimp only [θ']; nlinarith)
    (by dsimp only [θ']; nlinarith)
  let C₃ := constC3 1 (constC1 θ θ' N) (gammaVal βMax θ') (chiSeq α θ 1) L βMax (θ 1) G
  let C₄ := constC4 f x₁ fStar
  let C := constC d 1 C₃ C₄ G ε βMax (chiSeq α θ 1)
  let C' := constC' d 1 C₃ G ε βMax (θ 1)
  have hC₃_nn : 0 ≤ C₃ :=
    constC3_nonneg one_pos (hC.constC1_pos hR.theta_pos) hC.gammaVal_nonneg hC.gammaVal_lt_one
      (hR.chi_pos le_rfl).le hA.lipschitz_grad.nonneg hβMax_nn hβMax (hR.theta_pos 1 le_rfl)
      hA.G_nonneg
  have hC₄_nn : 0 ≤ C₄ := by dsimp only [C₄]; rw [constC4_def]; linarith [hA.lower_bound x₁]
  have hC_nn : 0 ≤ C :=
    constC_nonneg zero_le_one hC₃_nn hC₄_nn hA.eps_pos.le hβMax (hR.chi_pos le_rfl).le
  have hC'_nn : 0 ≤ C' := constC'_nonneg hC₃_nn hβMax (hR.theta_pos 1 le_rfl)
  let q : ℝ := r / 2 + s
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  have h1 : r / 2 + s < 1 → ∃ M > 0, ∀ T ≥ 1,
      expectedUniformGradNorm μ f α β θ ε x₁ g T ≤ M * (T : ℝ) ^ (-(r / 4)) := fun hq1 => by
    let A : ℝ := C / η + C' * Real.sqrt αParam / (1 - q)
    let M : ℝ := Real.sqrt A + 1
    have hA_nn : 0 ≤ A := add_nonneg (div_nonneg hC_nn hη.le)
      (div_nonneg (mul_nonneg hC'_nn (Real.sqrt_nonneg _)) (sub_pos.mpr hq1).le)
    refine ⟨M, by positivity, fun T hT => ?_⟩
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have hT1s_pos : 0 < (T : ℝ) ^ (1 - s) := Real.rpow_pos_of_pos hT_pos (1 - s)
    have hpow_cmp : (T : ℝ) ^ (-(1 - s)) ≤ (T : ℝ) ^ (-(r / 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hT) (by linarith)
    have hterm1 : C / (η * (T : ℝ) ^ (1 - s)) ≤ (C / η) * (T : ℝ) ^ (-(r / 2)) := by
      rw [show C / (η * (T : ℝ) ^ (1 - s)) = (C / η) * (T : ℝ) ^ (-(1 - s)) by
        rw [Real.rpow_neg hT_pos.le, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring]
      exact mul_le_mul_of_nonneg_left hpow_cmp (div_nonneg hC_nn hη.le)
    have hterm2 : (C' * Real.sqrt αParam / (T : ℝ) ^ (1 - s)) *
          ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ (-q) ≤
        (C' * Real.sqrt αParam / (1 - q)) * (T : ℝ) ^ (-(r / 2)) := by
      have hmul := mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_le_div hq_pos.le hq1 hT)
        (div_nonneg (mul_nonneg hC'_nn (Real.sqrt_nonneg αParam)) hT1s_pos.le)
      have hsub : (T : ℝ) ^ (1 - q) / (T : ℝ) ^ (1 - s) = (T : ℝ) ^ (-(r / 2)) := by
        rw [← Real.rpow_sub hT_pos]; congr 1; dsimp only [q]; ring
      rwa [show (C' * Real.sqrt αParam / (T : ℝ) ^ (1 - s)) * ((T : ℝ) ^ (1 - q) / (1 - q)) =
        (C' * Real.sqrt αParam / (1 - q)) * ((T : ℝ) ^ (1 - q) / (T : ℝ) ^ (1 - s)) by ring,
        hsub] at hmul
    have hboundT : boundT C C' α θ T ≤ A * (T : ℝ) ^ (-(r / 2)) := by
      have hle := le_trans (boundT_poly_le hη hαP hr0.le hK hC'_nn hT) (add_le_add hterm1 hterm2)
      rwa [show (C / η) * (T : ℝ) ^ (-(r / 2)) +
        (C' * Real.sqrt αParam / (1 - q)) * (T : ℝ) ^ (-(r / 2)) =
        A * (T : ℝ) ^ (-(r / 2)) by dsimp only [A]; ring] at hle
    have hsqrt_T : Real.sqrt ((T : ℝ) ^ (-(r / 2))) = (T : ℝ) ^ (-(r / 4)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le]; congr 1; ring
    calc expectedUniformGradNorm μ f α β θ ε x₁ g T
        ≤ Real.sqrt (boundT C C' α θ T) := convergence_in_expectation hd hR hC hA hT
      _ ≤ Real.sqrt (A * (T : ℝ) ^ (-(r / 2))) := Real.sqrt_le_sqrt hboundT
      _ = Real.sqrt A * (T : ℝ) ^ (-(r / 4)) := by rw [Real.sqrt_mul hA_nn, hsqrt_T]
      _ ≤ M * (T : ℝ) ^ (-(r / 4)) :=
          mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (Real.rpow_nonneg hT_pos.le _)
  have h2 : r / 2 + s = 1 → ∃ M > 0, ∀ T ≥ 2,
      expectedUniformGradNorm μ f α β θ ε x₁ g T ≤
        M * Real.sqrt (Real.log T / (T : ℝ) ^ (1 - s)) := fun hq1 => by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let A : ℝ := C / (η * Real.log 2) + C' * Real.sqrt αParam * (1 + (Real.log 2)⁻¹)
    let M : ℝ := Real.sqrt A + 1
    have hA_nn : 0 ≤ A := add_nonneg (div_nonneg hC_nn (mul_pos hη hlog2_pos).le)
      (mul_nonneg (mul_nonneg hC'_nn (Real.sqrt_nonneg _)) (by positivity))
    refine ⟨M, by positivity, fun T hT2 => ?_⟩
    have hT1 : 1 ≤ T := by omega
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have hT1s_pos : 0 < (T : ℝ) ^ (1 - s) := Real.rpow_pos_of_pos hT_pos (1 - s)
    have h1_le_log : 1 ≤ (Real.log 2)⁻¹ * Real.log T := by
      rw [inv_mul_eq_div, one_le_div hlog2_pos]
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hT2)
    have hsum_le : ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ (-q) ≤ (1 + (Real.log 2)⁻¹) * Real.log T := by
      rw [show ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ (-q) = ∑ t ∈ Finset.Icc 1 T, ((t : ℝ))⁻¹ from
        Finset.sum_congr rfl fun t _ => by rw [show q = 1 from hq1, Real.rpow_neg_one]]
      nlinarith [sum_Icc_inv_le_one_add_log hT1]
    have hterm1 : C / (η * (T : ℝ) ^ (1 - s)) ≤
        (C / (η * Real.log 2)) * (Real.log T / (T : ℝ) ^ (1 - s)) := by
      have hmul := mul_le_mul_of_nonneg_left h1_le_log (div_nonneg hC_nn (mul_pos hη hT1s_pos).le)
      rw [mul_one] at hmul
      rwa [show C / (η * (T : ℝ) ^ (1 - s)) * ((Real.log 2)⁻¹ * Real.log T) =
        (C / (η * Real.log 2)) * (Real.log T / (T : ℝ) ^ (1 - s)) by
        rw [inv_eq_one_div]; ring] at hmul
    have hterm2 : (C' * Real.sqrt αParam / (T : ℝ) ^ (1 - s)) *
          ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ (-q) ≤
        (C' * Real.sqrt αParam * (1 + (Real.log 2)⁻¹)) * (Real.log T / (T : ℝ) ^ (1 - s)) := by
      have hmul := mul_le_mul_of_nonneg_left hsum_le
        (div_nonneg (mul_nonneg hC'_nn (Real.sqrt_nonneg αParam)) hT1s_pos.le)
      rwa [show (C' * Real.sqrt αParam / (T : ℝ) ^ (1 - s)) * ((1 + (Real.log 2)⁻¹) * Real.log T) =
        (C' * Real.sqrt αParam * (1 + (Real.log 2)⁻¹)) *
          (Real.log T / (T : ℝ) ^ (1 - s)) by ring] at hmul
    have hboundT : boundT C C' α θ T ≤ A * (Real.log T / (T : ℝ) ^ (1 - s)) := by
      have hle := le_trans (boundT_poly_le hη hαP hr0.le hK hC'_nn hT1) (add_le_add hterm1 hterm2)
      rwa [show (C / (η * Real.log 2)) * (Real.log T / (T : ℝ) ^ (1 - s)) +
        (C' * Real.sqrt αParam * (1 + (Real.log 2)⁻¹)) * (Real.log T / (T : ℝ) ^ (1 - s)) =
        A * (Real.log T / (T : ℝ) ^ (1 - s)) by dsimp only [A]; ring] at hle
    calc expectedUniformGradNorm μ f α β θ ε x₁ g T
        ≤ Real.sqrt (boundT C C' α θ T) := convergence_in_expectation hd hR hC hA hT1
      _ ≤ Real.sqrt (A * (Real.log T / (T : ℝ) ^ (1 - s))) := Real.sqrt_le_sqrt hboundT
      _ = Real.sqrt A * Real.sqrt (Real.log T / (T : ℝ) ^ (1 - s)) := Real.sqrt_mul hA_nn _
      _ ≤ M * Real.sqrt (Real.log T / (T : ℝ) ^ (1 - s)) :=
          mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (Real.sqrt_nonneg _)
  have h3 : 1 < r / 2 + s → ∃ M > 0, ∀ T ≥ 1,
      expectedUniformGradNorm μ f α β θ ε x₁ g T ≤ M / (T : ℝ) ^ ((1 - s) / 2) := fun hq1 => by
    let A : ℝ := C / η + C' * Real.sqrt αParam * (1 + 1 / (q - 1))
    let M : ℝ := Real.sqrt A + 1
    have hA_nn : 0 ≤ A := add_nonneg (div_nonneg hC_nn hη.le)
      (mul_nonneg (mul_nonneg hC'_nn (Real.sqrt_nonneg _)) (by
        have : 0 < q - 1 := sub_pos.mpr hq1; positivity))
    refine ⟨M, by positivity, fun T hT => ?_⟩
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have hT1s_pos : 0 < (T : ℝ) ^ (1 - s) := Real.rpow_pos_of_pos hT_pos (1 - s)
    have hboundT : boundT C C' α θ T ≤ A / (T : ℝ) ^ (1 - s) := by
      have hmul := mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_le_of_one_lt hq1 hT)
        (div_nonneg (mul_nonneg hC'_nn (Real.sqrt_nonneg αParam)) hT1s_pos.le)
      have hle := le_trans (boundT_poly_le (C := C) hη hαP hr0.le hK hC'_nn hT)
        (add_le_add le_rfl hmul)
      rwa [show C / (η * (T : ℝ) ^ (1 - s)) +
        (C' * Real.sqrt αParam / (T : ℝ) ^ (1 - s)) * (1 + 1 / (q - 1)) =
        A / (T : ℝ) ^ (1 - s) by dsimp only [A]; ring] at hle
    have hsqrt_T : Real.sqrt ((T : ℝ) ^ (1 - s)) = (T : ℝ) ^ ((1 - s) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le]; congr 1; ring
    calc expectedUniformGradNorm μ f α β θ ε x₁ g T
        ≤ Real.sqrt (boundT C C' α θ T) := convergence_in_expectation hd hR hC hA hT
      _ ≤ Real.sqrt (A / (T : ℝ) ^ (1 - s)) := Real.sqrt_le_sqrt hboundT
      _ = Real.sqrt A / (T : ℝ) ^ ((1 - s) / 2) := by rw [Real.sqrt_div hA_nn, hsqrt_T]
      _ ≤ M / (T : ℝ) ^ ((1 - s) / 2) :=
          div_le_div_of_nonneg_right (by dsimp only [M]; linarith) (Real.rpow_nonneg hT_pos.le _)
  have hlim : Tendsto (fun T => expectedUniformGradNorm μ f α β θ ε x₁ g T) atTop (𝓝 0) := by
    rcases lt_trichotomy (r / 2 + s) 1 with hlt | heq | hgt
    · obtain ⟨M, _, hM⟩ := h1 hlt
      have hM_tend : Tendsto (fun T : ℕ => M * (T : ℝ) ^ (-(r / 4))) atTop (𝓝 0) := by
        simpa only [mul_zero, Function.comp_def] using
          ((tendsto_rpow_neg_atTop (by linarith : 0 < r / 4)).comp
            tendsto_natCast_atTop_atTop).const_mul M
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hM_tend
        (Filter.Eventually.of_forall (expectedUniformGradNorm_nonneg μ f α β θ ε x₁ g))
        (Filter.eventually_ge_atTop 1 |>.mono hM)
    · obtain ⟨M, _, hM⟩ := h2 heq
      have hlog_div : Tendsto (fun T : ℕ => Real.log T / (T : ℝ) ^ (1 - s)) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop (sub_pos.mpr hs1)).tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop
      have hM_tend : Tendsto (fun T : ℕ => M * Real.sqrt (Real.log T / (T : ℝ) ^ (1 - s)))
          atTop (𝓝 0) := by
        simpa only [Real.sqrt_zero, mul_zero, Function.comp_def] using
          (Real.continuous_sqrt.continuousAt.tendsto.comp hlog_div).const_mul M
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hM_tend
        (Filter.Eventually.of_forall (expectedUniformGradNorm_nonneg μ f α β θ ε x₁ g))
        (Filter.eventually_ge_atTop 2 |>.mono hM)
    · obtain ⟨M, _, hM⟩ := h3 hgt
      have hM_tend : Tendsto (fun T : ℕ => M / (T : ℝ) ^ ((1 - s) / 2)) atTop (𝓝 0) := by
        have h1' : Tendsto (fun T : ℕ => M * (T : ℝ) ^ (-((1 - s) / 2))) atTop (𝓝 (M * 0)) :=
          (((tendsto_rpow_neg_atTop (by linarith : 0 < (1 - s) / 2)).comp
            tendsto_natCast_atTop_atTop).const_mul M).congr
              fun _ => by simp only [Function.comp_apply]
        rw [mul_zero] at h1'
        refine h1'.congr fun T => ?_
        rw [Real.rpow_neg (Nat.cast_nonneg T), ← div_eq_mul_inv]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hM_tend
        (Filter.Eventually.of_forall (expectedUniformGradNorm_nonneg μ f α β θ ε x₁ g))
        (Filter.eventually_ge_atTop 1 |>.mono hM)
  exact ⟨hlim, h1, h2, h3⟩

private theorem poly_sqrtLog_rate {d : ℕ} {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m₀} {μ : Measure[m₀] Ω} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar L G ε η αParam βMax : ℝ} {K : ℕ} {β : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) [IsProbabilityMeasure μ]
    (hη : 0 < η) (hαP : 0 < αParam) (hK : 1 ≤ K) (hαK : αParam / (K : ℝ) < 1)
    (hβ0 : ∀ t ≥ 1, 0 ≤ β t) (hβ_le : ∀ t ≥ 1, β t ≤ βMax) (hβMax : βMax < 1)
    (hA : AdamAssumptions ℱ μ f fStar L G ε
      (polyAlpha η (1 / 2)) β (polyTheta αParam 1 K) x₁ g) :
    Tendsto (fun T => expectedUniformGradNorm μ f
        (polyAlpha η (1 / 2)) β (polyTheta αParam 1 K) ε x₁ g T) atTop (𝓝 0) ∧
      ∃ M > 0, ∀ T ≥ 2,
        expectedUniformGradNorm μ f (polyAlpha η (1 / 2)) β (polyTheta αParam 1 K) ε x₁ g T ≤
          M * Real.sqrt (Real.log T / Real.sqrt T) := by
  have hαK' : αParam / (K : ℝ) ^ (1 : ℝ) < 1 := by simpa only [Real.rpow_one] using hαK
  have hpoly := poly_setting_convergence hd (r := 1) (s := 1 / 2) one_pos (by norm_num)
    (by norm_num) hη hαP hK hαK' hβ0 hβ_le hβMax hA
  refine ⟨hpoly.1, ?_⟩
  obtain ⟨M, hM_pos, hM⟩ := hpoly.2.2.1 (by norm_num)
  refine ⟨M, hM_pos, fun T hT => ?_⟩
  have hrate := hM T hT
  rwa [show (T : ℝ) ^ (1 - (1 / 2 : ℝ)) = Real.sqrt T by
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]] at hrate

/-- Remark specialization (`sample.tex:401-405, 422`): AdaGrad with EMA momentum (`AdaEMA`),
taking `α_t = η / √t`, `β_t = βMax < 1`, and `θ_t = 1 - 1/t` for `t ≥ 2` (`θ_1 = 1/2`). -/
theorem adaEMA_convergence (hd : 1 ≤ d) [IsProbabilityMeasure μ]
    {η βMax : ℝ} (hη : 0 < η) (hβ0 : 0 ≤ βMax) (hβ1 : βMax < 1)
    (hA : AdamAssumptions ℱ μ f fStar L G ε
      (polyAlpha η (1 / 2)) (fun _ => βMax) (polyTheta 1 1 2) x₁ g) :
    Tendsto (fun T => expectedUniformGradNorm μ f
        (polyAlpha η (1 / 2)) (fun _ => βMax) (polyTheta 1 1 2) ε x₁ g T) atTop (𝓝 0) ∧
      ∃ M > 0, ∀ T ≥ 2,
        expectedUniformGradNorm μ f (polyAlpha η (1 / 2)) (fun _ => βMax)
            (polyTheta 1 1 2) ε x₁ g T ≤
          M * Real.sqrt (Real.log T / Real.sqrt T) :=
  poly_sqrtLog_rate hd hη one_pos (by omega) (by norm_num) (fun _ _ => hβ0)
    (fun _ _ => le_rfl) hβ1 hA

/-- Remark specialization (`sample.tex:406-409, 423`): AdamNC, taking `α_t = η / √t`,
`β_t = βMax λ^t` (`0 ≤ λ ≤ 1`), and `θ_t = 1 - 1/t` for `t ≥ 2` (`θ_1 = 1/2`). -/
theorem adamNC_convergence (hd : 1 ≤ d) [IsProbabilityMeasure μ]
    {η βMax lam : ℝ} (hη : 0 < η) (hβ0 : 0 ≤ βMax) (hβ1 : βMax < 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hA : AdamAssumptions ℱ μ f fStar L G ε
      (polyAlpha η (1 / 2)) (fun t => βMax * lam ^ t) (polyTheta 1 1 2) x₁ g) :
    Tendsto (fun T => expectedUniformGradNorm μ f
        (polyAlpha η (1 / 2)) (fun t => βMax * lam ^ t) (polyTheta 1 1 2) ε x₁ g T)
        atTop (𝓝 0) ∧
      ∃ M > 0, ∀ T ≥ 2,
        expectedUniformGradNorm μ f (polyAlpha η (1 / 2)) (fun t => βMax * lam ^ t)
            (polyTheta 1 1 2) ε x₁ g T ≤
          M * Real.sqrt (Real.log T / Real.sqrt T) :=
  poly_sqrtLog_rate hd hη one_pos (by omega) (by norm_num)
    (fun t _ => mul_nonneg hβ0 (pow_nonneg hlam0 t))
    (fun t _ => by have h1 : lam ^ t ≤ 1 := pow_le_one₀ hlam0 hlam1; nlinarith) hβ1 hA

/-- Remark specialization (`sample.tex:410-412, 424`): RMSProp, taking `α_t = η / √t`,
`β_t = 0`, and `θ_t = 1 - αParam / t` (`K ≤ t`, `αParam / K < 1`) for any `αParam > 0`. -/
theorem rmsProp_convergence (hd : 1 ≤ d) [IsProbabilityMeasure μ]
    {η αParam : ℝ} {K : ℕ} (hη : 0 < η) (hαP : 0 < αParam)
    (hK : 1 ≤ K) (hαK : αParam / (K : ℝ) < 1)
    (hA : AdamAssumptions ℱ μ f fStar L G ε
      (polyAlpha η (1 / 2)) (fun _ => (0 : ℝ)) (polyTheta αParam 1 K) x₁ g) :
    Tendsto (fun T => expectedUniformGradNorm μ f
        (polyAlpha η (1 / 2)) (fun _ => (0 : ℝ)) (polyTheta αParam 1 K) ε x₁ g T)
        atTop (𝓝 0) ∧
      ∃ M > 0, ∀ T ≥ 2,
        expectedUniformGradNorm μ f (polyAlpha η (1 / 2)) (fun _ => (0 : ℝ))
            (polyTheta αParam 1 K) ε x₁ g T ≤
          M * Real.sqrt (Real.log T / Real.sqrt T) :=
  poly_sqrtLog_rate hd hη hαP hK hαK (fun _ _ => le_rfl) (fun _ _ => le_rfl) zero_lt_one hA

end Corollary3

/-! ### 6. Corollary 4: `practical_adam` (`sample.tex:505-520, 1856-1874`) -/

section Corollary4

variable {d : ℕ} {Ω : Type*} {m₀ : MeasurableSpace Ω}
variable {ℱ : Filtration ℕ m₀} {μ : Measure[m₀] Ω}
variable {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L G ε : ℝ}
variable {x₁ : EuclideanSpace ℝ (Fin d)}
variable {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

private theorem paramRestrictions_const {T : ℕ} (hT : 1 ≤ T) {αVal βVal θVal : ℝ}
    (hα : 0 < αVal) (hβ0 : 0 ≤ βVal) (hβ1 : βVal < 1) (hθ : 0 < θVal)
    (hθ_pos : 0 < 1 - θVal / (T : ℝ)) (hγ : gammaVal βVal (1 - θVal / (T : ℝ)) < 1) :
    ParamRestrictions (fun _ => αVal / Real.sqrt T) (fun _ => βVal)
      (fun _ => 1 - θVal / (T : ℝ)) βVal (1 - θVal / (T : ℝ)) 1
      (fun _ => chiSeq (fun _ => αVal / Real.sqrt T) (fun _ => 1 - θVal / (T : ℝ)) 1) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hθ_lt : 1 - θVal / (T : ℝ) < 1 := by linarith [div_pos hθ hT_pos]
  have hβ_sq : βVal ^ 2 < 1 - θVal / (T : ℝ) := by
    rw [gammaVal_def] at hγ; exact (div_lt_one hθ_pos).mp hγ
  exact ⟨fun _ _ => div_pos hα (Real.sqrt_pos.mpr hT_pos), fun _ _ => hβ0, fun _ _ => le_rfl,
    hβ1, fun _ _ => hθ_pos, fun _ _ => hθ_lt, fun _ _ _ _ => le_rfl, tendsto_const_nhds,
    hβ_sq, fun _ _ _ _ => le_rfl, one_pos, fun _ _ => by rw [chiSeq_def, chiSeq_def],
    fun _ _ => by rw [one_mul, chiSeq_def, chiSeq_def]⟩

private theorem eps_stationary_of_C5_bound [IsProbabilityMeasure μ]
    {T : ℕ} (hT : 1 ≤ T) {αVal βVal θVal C₅ εTarget : ℝ}
    (hα : 0 < αVal) (hβ0 : 0 ≤ βVal) (hβ1 : βVal < 1) (hθ : 0 < θVal)
    (hθ_ge : 1 / 4 ≤ 1 - θVal / (T : ℝ)) (hγ : gammaVal βVal (1 - θVal / (T : ℝ)) < 1)
    (hC₅_nn : 0 ≤ C₅) (hεT : 0 < εTarget) (hT_ge : C₅ ^ 2 * εTarget ^ (-4 : ℝ) ≤ (T : ℝ))
    (hbound : expectedUniformGradNorm μ f
      (fun _ => αVal / Real.sqrt T) (fun _ => βVal) (fun _ => 1 - θVal / (T : ℝ)) ε x₁ g T ≤
      Real.sqrt (C₅ / Real.sqrt T))
    (hA : AdamAssumptions ℱ μ f fStar L G ε
      (fun _ => αVal / Real.sqrt T) (fun _ => βVal) (fun _ => 1 - θVal / (T : ℝ)) x₁ g) :
    IsEpsStationary (μ.prod (Measure.uniformOfFinset (Finset.Icc 1 T))) f
      (fun p => xSeq (fun _ => αVal / Real.sqrt T) (fun _ => βVal)
        (fun _ => 1 - θVal / (T : ℝ)) ε x₁ g p.2 p.1) εTarget := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hθ_pos : 0 < 1 - θVal / (T : ℝ) := by linarith
  have hR := paramRestrictions_const hT hα hβ0 hβ1 hθ hθ_pos hγ
  have hC : ThetaCutoff (fun _ => 1 - θVal / (T : ℝ)) βVal (1 - θVal / (T : ℝ)) 0 :=
    thetaCutoff_const hR.betaMax_sq_lt_thetaLim
  rw [isEpsStationary_uniformIndex_iff hR hC hA hT]
  have hε4 : εTarget ^ (-4 : ℝ) = (εTarget ^ (4 : ℕ))⁻¹ := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hεT.le, Real.rpow_natCast]
  have hsq_le : C₅ ^ 2 ≤ (T : ℝ) * εTarget ^ 4 := by
    rw [hε4] at hT_ge; exact (mul_inv_le_iff₀ (pow_pos hεT 4)).mp hT_ge
  have h1 : C₅ ≤ Real.sqrt T * εTarget ^ 2 := by
    have hrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq hC₅_nn, Real.sqrt_mul hT_pos.le,
      show εTarget ^ 4 = (εTarget ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)] at hrt
  have h2_div : C₅ / Real.sqrt T ≤ εTarget ^ 2 :=
    (div_le_iff₀ (Real.sqrt_pos.mpr hT_pos)).mpr (by linarith [h1])
  have h2 : Real.sqrt (C₅ / Real.sqrt T) ≤ εTarget := by
    have hrt := Real.sqrt_le_sqrt h2_div
    rwa [Real.sqrt_sq hεT.le] at hrt
  exact le_trans hbound h2

/-- Corollary 4 (`practical_adam`, repaired bound, `sample.tex:505-520, 1856-1874`):
holds for all `θVal > 0` with `1 - θVal / T ≥ 1/4` using `constC5Repaired`. -/
theorem practical_adam_repaired (hd : 1 ≤ d) [IsProbabilityMeasure μ]
    {T : ℕ} (hT : 1 ≤ T) {αVal βVal θVal : ℝ}
    (hα : 0 < αVal) (hβ0 : 0 ≤ βVal) (hβ1 : βVal < 1) (hθ : 0 < θVal)
    (hθ_ge : 1 / 4 ≤ 1 - θVal / (T : ℝ))
    (hγ : gammaVal βVal (1 - θVal / (T : ℝ)) < 1)
    (hA : AdamAssumptions ℱ μ f fStar L G ε
      (fun _ => αVal / Real.sqrt T) (fun _ => βVal) (fun _ => 1 - θVal / (T : ℝ)) x₁ g) :
    let γ := gammaVal βVal (1 - θVal / (T : ℝ))
    let C₄ := constC4 f x₁ fStar
    let C₆ := constC6 αVal θVal L βVal γ G
    expectedUniformGradNorm μ f
        (fun _ => αVal / Real.sqrt T) (fun _ => βVal) (fun _ => 1 - θVal / (T : ℝ)) ε x₁ g T ≤
      Real.sqrt (constC5Repaired d G ε αVal βVal C₄ C₆ θVal / Real.sqrt T) := by
  intro γ C₄ C₆
  let α : ℕ → ℝ := fun _ => αVal / Real.sqrt T
  let β : ℕ → ℝ := fun _ => βVal
  let θ : ℕ → ℝ := fun _ => 1 - θVal / (T : ℝ)
  let θLim : ℝ := 1 - θVal / (T : ℝ)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hθ_pos : 0 < θLim := by linarith
  have hR := paramRestrictions_const hT hα hβ0 hβ1 hθ hθ_pos hγ
  have hC : ThetaCutoff θ βVal θLim 0 := thetaCutoff_const hR.betaMax_sq_lt_thetaLim
  have hthm := convergence_in_expectation hd hR hC hA hT
  dsimp only at hthm
  have hC₁_eq : constC1 θ θLim 0 = 1 := constC1_zero θ θLim
  have hχ_eq : chiSeq α θ 1 = αVal / Real.sqrt θVal := by
    rw [chiSeq_def]; dsimp only [α, θ]; rw [sub_sub_cancel, Real.sqrt_div hθ.le]
    have h1 := (Real.sqrt_pos.mpr hT_pos).ne'; have h2 := (Real.sqrt_pos.mpr hθ).ne'; field_simp
  have hγ_nn : 0 ≤ γ := hC.gammaVal_nonneg
  have hγ_lt : γ < 1 := hC.gammaVal_lt_one
  have hsγ_pos : 0 < 1 - Real.sqrt γ := by
    rw [sub_pos, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hγ_nn hγ_lt
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt
  have hC₂_le : constC2 βVal 1 γ (θ 1) ≤
      2 * (2 * (βVal / (1 - βVal)) / Real.sqrt (1 - γ) + 1) ^ 2 := by
    rw [constC2_def, constC2'_def, one_mul]
    have hsθ_ge : 1 / 2 ≤ Real.sqrt θLim := by
      have h := Real.sqrt_le_sqrt hθ_ge
      rwa [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    have hsθ_pos : 0 < Real.sqrt θLim := by linarith
    have hsqrt_le : Real.sqrt ((1 - γ) * θLim)⁻¹ ≤ 2 / Real.sqrt (1 - γ) := by
      rw [← one_div, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul h1γ_pos.le]
      have hdiv : 1 / Real.sqrt θLim ≤ 2 := (div_le_iff₀ hsθ_pos).mpr (by linarith)
      calc 1 / (Real.sqrt (1 - γ) * Real.sqrt θLim)
          = (1 / Real.sqrt θLim) / Real.sqrt (1 - γ) := by ring
        _ ≤ 2 / Real.sqrt (1 - γ) := div_le_div_of_nonneg_right hdiv (Real.sqrt_nonneg _)
    have hβfrac_nn : 0 ≤ βVal / (1 - βVal) := div_nonneg hβ0 (sub_pos.mpr hβ1).le
    have hterm_le : βVal / (1 - βVal) / Real.sqrt ((1 - γ) * θLim) + 1 ≤
        2 * (βVal / (1 - βVal)) / Real.sqrt (1 - γ) + 1 := by
      have hmul := mul_le_mul_of_nonneg_left hsqrt_le hβfrac_nn
      calc βVal / (1 - βVal) / Real.sqrt ((1 - γ) * θLim) + 1
          = (βVal / (1 - βVal)) * Real.sqrt ((1 - γ) * θLim)⁻¹ + 1 := by
            rw [div_eq_mul_inv (βVal / (1 - βVal)), ← Real.sqrt_inv]
        _ ≤ (βVal / (1 - βVal)) * (2 / Real.sqrt (1 - γ)) + 1 := by linarith
        _ = 2 * (βVal / (1 - βVal)) / Real.sqrt (1 - γ) + 1 := by ring
    have hnn1 : 0 ≤ βVal / (1 - βVal) / Real.sqrt ((1 - γ) * θLim) + 1 := by positivity
    nlinarith
  let C₃Val := constC3 1 (constC1 θ θLim 0) (gammaVal βVal θLim) (chiSeq α θ 1) L βVal (θ 1) G
  have hC₃_le : C₃Val ≤ C₆ := by
    dsimp only [C₃Val, C₆]
    rw [hC₁_eq, constC3_def, constC6_def, hχ_eq]
    simp only [Real.sqrt_one, one_mul, one_pow]
    have h1 := mul_le_mul_of_nonneg_right hC₂_le hA.G_nonneg
    have hnum_le : (αVal / Real.sqrt θVal) * L / (1 - Real.sqrt γ) ^ 2 +
          constC2 βVal 1 γ (θ 1) * G ≤
        αVal * L / (Real.sqrt θVal * (1 - Real.sqrt γ) ^ 2) +
          2 * (2 * (βVal / (1 - βVal)) / Real.sqrt (1 - γ) + 1) ^ 2 * G := by
      rw [div_mul_eq_mul_div, div_div]
      linarith
    exact mul_le_mul_of_nonneg_left hnum_le (div_nonneg zero_le_one hsγ_pos.le)
  have hsum_eq : ∑ t ∈ Finset.Icc 1 T, α t * Real.sqrt (1 - θ t) = αVal * Real.sqrt θVal := by
    dsimp only [α, θ]
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    rw [sub_sub_cancel, Real.sqrt_div hθ.le]
    have h1 := (Real.sqrt_pos.mpr hT_pos).ne'; have h2 := Real.mul_self_sqrt hT_pos.le
    calc (T : ℝ) * (αVal / Real.sqrt T * (Real.sqrt θVal / Real.sqrt T))
        = (T : ℝ) * (αVal * Real.sqrt θVal / (Real.sqrt T * Real.sqrt T)) := by ring
      _ = αVal * Real.sqrt θVal := by rw [h2]; exact mul_div_cancel₀ _ hT_pos.ne'
  have hden_eq : (T : ℝ) * α T = αVal * Real.sqrt T := by
    dsimp only [α]; have h1 := (Real.sqrt_pos.mpr hT_pos).ne'
    calc (T : ℝ) * (αVal / Real.sqrt T)
        = Real.sqrt T * Real.sqrt T * (αVal / Real.sqrt T) := by rw [Real.mul_self_sqrt hT_pos.le]
      _ = αVal * Real.sqrt T := by field_simp
  have hbound_le : boundT (constC d 1 C₃Val C₄ G ε βVal (chiSeq α θ 1))
        (constC' d 1 C₃Val G ε βVal (θ 1)) α θ T ≤
      constC5Repaired d G ε αVal βVal C₄ C₆ θVal / Real.sqrt T := by
    rw [boundT_def, constC_def, constC'_def, constC5Repaired_def, hχ_eq, hsum_eq, hden_eq]
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hlog_nn : 0 ≤ Real.log (1 + G ^ 2 / (ε * d)) := Real.log_nonneg (by
      linarith [div_nonneg (sq_nonneg G) (mul_pos hA.eps_pos hd_pos).le])
    have h1β : 0 < 1 - βVal := sub_pos.mpr hβ1
    have hθLim_inv : (θLim)⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ hθ_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    have hC₃_nn : 0 ≤ C₃Val :=
      constC3_nonneg one_pos (hC.constC1_pos hR.theta_pos) hγ_nn hγ_lt (hR.chi_pos le_rfl).le
        hA.lipschitz_grad.nonneg hβ0 hβ1 hθ_pos hA.G_nonneg
    have hterm1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₃_le hd_pos.le)
        (div_nonneg hα.le (Real.sqrt_nonneg θVal))) hlog_nn
    have hterm2 : C₃Val * d * (αVal * Real.sqrt θVal) / θLim ≤
        4 * C₆ * d * αVal * Real.sqrt θVal := by
      rw [div_eq_mul_inv]
      calc C₃Val * d * (αVal * Real.sqrt θVal) * θLim⁻¹
          ≤ C₆ * d * (αVal * Real.sqrt θVal) * 4 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₃_le hd_pos.le)
              (mul_nonneg hα.le (Real.sqrt_nonneg _))) hθLim_inv (inv_nonneg.mpr hθ_pos.le)
              (mul_nonneg (mul_nonneg (le_trans hC₃_nn hC₃_le) hd_pos.le)
                (mul_nonneg hα.le (Real.sqrt_nonneg _)))
        _ = 4 * C₆ * d * αVal * Real.sqrt θVal := by ring
    have hbr_le : C₄ + C₃Val * 1 * d * (αVal / Real.sqrt θVal) * Real.log (1 + G ^ 2 / (ε * d)) +
          C₃Val * d * (αVal * Real.sqrt θVal) / θLim ≤
        C₄ + C₆ * d * (αVal / Real.sqrt θVal) * Real.log (1 + G ^ 2 / (ε * d)) +
          4 * C₆ * d * αVal * Real.sqrt θVal := by rw [mul_one]; linarith
    have h1 := h1β.ne'; have h2 := hα.ne'
    have h3 := (Real.sqrt_pos.mpr hT_pos).ne'; have h4 := hθ_pos.ne'
    rw [show (2 * 1 * Real.sqrt (G ^ 2 + ε * d) / (1 - βVal) *
          (C₄ + C₃Val * 1 * d * (αVal / Real.sqrt θVal) * Real.log (1 + G ^ 2 / (ε * d))) +
          2 * 1 ^ 2 * C₃Val * d * Real.sqrt (G ^ 2 + ε * d) / ((1 - βVal) * θLim) *
            (αVal * Real.sqrt θVal)) / (αVal * Real.sqrt T) =
        2 * Real.sqrt (G ^ 2 + ε * d) / ((1 - βVal) * (αVal * Real.sqrt T)) *
          (C₄ + C₃Val * 1 * d * (αVal / Real.sqrt θVal) * Real.log (1 + G ^ 2 / (ε * d)) +
            C₃Val * d * (αVal * Real.sqrt θVal) / θLim) by field_simp,
      show 2 * Real.sqrt (G ^ 2 + ε * d) / (αVal * (1 - βVal)) *
          (C₄ + C₆ * d * (αVal / Real.sqrt θVal) * Real.log (1 + G ^ 2 / (ε * d)) +
            4 * C₆ * d * αVal * Real.sqrt θVal) / Real.sqrt T =
        2 * Real.sqrt (G ^ 2 + ε * d) / ((1 - βVal) * (αVal * Real.sqrt T)) *
          (C₄ + C₆ * d * (αVal / Real.sqrt θVal) * Real.log (1 + G ^ 2 / (ε * d)) +
            4 * C₆ * d * αVal * Real.sqrt θVal) by field_simp]
    exact mul_le_mul_of_nonneg_left hbr_le (by positivity)
  exact le_trans hthm (Real.sqrt_le_sqrt hbound_le)

/-- Corollary 4 (`practical_adam`, `ε`-stationary sample complexity, `sample.tex:505-520`):
`T ≥ (constC5Repaired)^2 εTarget^{-4}` ensures `IsEpsStationary` of the uniform iterate `x_τ`. -/
theorem practical_adam_repaired_eps_stationary (hd : 1 ≤ d) [IsProbabilityMeasure μ]
    {T : ℕ} (hT : 1 ≤ T) {αVal βVal θVal εTarget : ℝ}
    (hα : 0 < αVal) (hβ0 : 0 ≤ βVal) (hβ1 : βVal < 1) (hθ : 0 < θVal)
    (hθ_ge : 1 / 4 ≤ 1 - θVal / (T : ℝ))
    (hγ : gammaVal βVal (1 - θVal / (T : ℝ)) < 1)
    (hεT : 0 < εTarget)
    (hT_ge :
      constC5Repaired d G ε αVal βVal (constC4 f x₁ fStar)
          (constC6 αVal θVal L βVal (gammaVal βVal (1 - θVal / (T : ℝ))) G) θVal ^ 2 *
        εTarget ^ (-4 : ℝ) ≤ (T : ℝ))
    (hA : AdamAssumptions ℱ μ f fStar L G ε
      (fun _ => αVal / Real.sqrt T) (fun _ => βVal) (fun _ => 1 - θVal / (T : ℝ)) x₁ g) :
    IsEpsStationary (μ.prod (Measure.uniformOfFinset (Finset.Icc 1 T))) f
      (fun p => xSeq (fun _ => αVal / Real.sqrt T) (fun _ => βVal)
        (fun _ => 1 - θVal / (T : ℝ)) ε x₁ g p.2 p.1) εTarget := by
  let γ := gammaVal βVal (1 - θVal / (T : ℝ))
  let C₄ := constC4 f x₁ fStar
  let C₆ := constC6 αVal θVal L βVal γ G
  have hθ_pos : 0 < 1 - θVal / (T : ℝ) := by linarith
  have hγ_nn : 0 ≤ γ := by
    dsimp only [γ]; rw [gammaVal_def]; exact div_nonneg (sq_nonneg _) hθ_pos.le
  have hC₄_nn : 0 ≤ C₄ := by dsimp only [C₄]; rw [constC4_def]; linarith [hA.lower_bound x₁]
  have hC₆_nn : 0 ≤ C₆ := constC6_nonneg hα.le hθ hA.lipschitz_grad.nonneg hγ_nn hγ hA.G_nonneg
  have hC₅_nn : 0 ≤ constC5Repaired d G ε αVal βVal C₄ C₆ θVal :=
    constC5Repaired_nonneg hA.eps_pos.le hα hβ1 hC₄_nn hC₆_nn
  exact eps_stationary_of_C5_bound hT hα hβ0 hβ1 hθ hθ_ge hγ hC₅_nn hεT hT_ge
    (practical_adam_repaired hd hT hα hβ0 hβ1 hθ hθ_ge hγ hA) hA

/-- Corollary 4 (`practical_adam`, literal `constC5Literal` form for `θVal ≤ 1`,
`sample.tex:505-520, 1856-1874`). -/
theorem practical_adam_literal (hd : 1 ≤ d) [IsProbabilityMeasure μ]
    {T : ℕ} (hT : 1 ≤ T) {αVal βVal θVal : ℝ}
    (hα : 0 < αVal) (hβ0 : 0 ≤ βVal) (hβ1 : βVal < 1) (hθ : 0 < θVal) (hθ1 : θVal ≤ 1)
    (hθ_ge : 1 / 4 ≤ 1 - θVal / (T : ℝ))
    (hγ : gammaVal βVal (1 - θVal / (T : ℝ)) < 1)
    (hA : AdamAssumptions ℱ μ f fStar L G ε
      (fun _ => αVal / Real.sqrt T) (fun _ => βVal) (fun _ => 1 - θVal / (T : ℝ)) x₁ g) :
    let γ := gammaVal βVal (1 - θVal / (T : ℝ))
    let C₄ := constC4 f x₁ fStar
    let C₆ := constC6 αVal θVal L βVal γ G
    expectedUniformGradNorm μ f
        (fun _ => αVal / Real.sqrt T) (fun _ => βVal) (fun _ => 1 - θVal / (T : ℝ)) ε x₁ g T ≤
      Real.sqrt (constC5Literal d G ε αVal βVal C₄ C₆ θVal / Real.sqrt T) ∧
      ∀ {εTarget : ℝ}, 0 < εTarget →
        constC5Literal d G ε αVal βVal C₄ C₆ θVal ^ 2 * εTarget ^ (-4 : ℝ) ≤ (T : ℝ) →
        IsEpsStationary (μ.prod (Measure.uniformOfFinset (Finset.Icc 1 T))) f
          (fun p => xSeq (fun _ => αVal / Real.sqrt T) (fun _ => βVal)
            (fun _ => 1 - θVal / (T : ℝ)) ε x₁ g p.2 p.1) εTarget := by
  intro γ C₄ C₆
  have hθ_pos : 0 < 1 - θVal / (T : ℝ) := by linarith
  have hγ_nn : 0 ≤ γ := by
    dsimp only [γ]; rw [gammaVal_def]; exact div_nonneg (sq_nonneg _) hθ_pos.le
  have hC₄_nn : 0 ≤ C₄ := by dsimp only [C₄]; rw [constC4_def]; linarith [hA.lower_bound x₁]
  have hC₆_nn : 0 ≤ C₆ := constC6_nonneg hα.le hθ hA.lipschitz_grad.nonneg hγ_nn hγ hA.G_nonneg
  have hC₅_rep_nn : 0 ≤ constC5Repaired d G ε αVal βVal C₄ C₆ θVal :=
    constC5Repaired_nonneg hA.eps_pos.le hα hβ1 hC₄_nn hC₆_nn
  have hC₅_le : constC5Repaired d G ε αVal βVal C₄ C₆ θVal ≤
      constC5Literal d G ε αVal βVal C₄ C₆ θVal := by
    rw [constC5Repaired_def, constC5Literal_def]
    have h1β : 0 < 1 - βVal := sub_pos.mpr hβ1
    have hsqrt_le : Real.sqrt θVal ≤ 1 / Real.sqrt θVal := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hθ), Real.mul_self_sqrt hθ.le]; exact hθ1
    have hterm : 4 * C₆ * d * αVal * Real.sqrt θVal ≤ 4 * C₆ * d * αVal / Real.sqrt θVal := by
      rw [div_eq_mul_inv, ← one_div]; exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hbound_lit := le_trans (practical_adam_repaired hd hT hα hβ0 hβ1 hθ hθ_ge hγ hA)
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hC₅_le (Real.sqrt_nonneg _)))
  refine ⟨hbound_lit, fun {εTarget} hεT hT_ge => ?_⟩
  exact eps_stationary_of_C5_bound hT hα hβ0 hβ1 hθ hθ_ge hγ (le_trans hC₅_rep_nn hC₅_le)
    hεT hT_ge hbound_lit hA

/-- `ε`-stationary form of `practical_adam_literal` for `θVal ≤ 1`. -/
theorem practical_adam_literal_eps_stationary (hd : 1 ≤ d) [IsProbabilityMeasure μ]
    {T : ℕ} (hT : 1 ≤ T) {αVal βVal θVal εTarget : ℝ}
    (hα : 0 < αVal) (hβ0 : 0 ≤ βVal) (hβ1 : βVal < 1) (hθ : 0 < θVal) (hθ1 : θVal ≤ 1)
    (hθ_ge : 1 / 4 ≤ 1 - θVal / (T : ℝ))
    (hγ : gammaVal βVal (1 - θVal / (T : ℝ)) < 1)
    (hεT : 0 < εTarget)
    (hT_ge :
      constC5Literal d G ε αVal βVal (constC4 f x₁ fStar)
          (constC6 αVal θVal L βVal (gammaVal βVal (1 - θVal / (T : ℝ))) G) θVal ^ 2 *
        εTarget ^ (-4 : ℝ) ≤ (T : ℝ))
    (hA : AdamAssumptions ℱ μ f fStar L G ε
      (fun _ => αVal / Real.sqrt T) (fun _ => βVal) (fun _ => 1 - θVal / (T : ℝ)) x₁ g) :
    IsEpsStationary (μ.prod (Measure.uniformOfFinset (Finset.Icc 1 T))) f
      (fun p => xSeq (fun _ => αVal / Real.sqrt T) (fun _ => βVal)
        (fun _ => 1 - θVal / (T : ℝ)) ε x₁ g p.2 p.1) εTarget :=
  (practical_adam_literal hd hT hα hβ0 hβ1 hθ hθ1 hθ_ge hγ hA).2 hεT hT_ge

end Corollary4

end

end

end Papers.arxiv_2101_05471
