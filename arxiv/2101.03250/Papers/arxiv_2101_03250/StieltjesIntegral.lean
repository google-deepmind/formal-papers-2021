module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giang T. Nguyen, Oscar Peralta, "Wong--Zakai approximations with convergence rate for stochastic
differential equations with regime switching", arXiv:2101.03250, https://arxiv.org/abs/2101.03250.
Original paper copyright (c) 2021 Giang T. Nguyen and Oscar Peralta, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.BigOperators.Fin

/-!
# Riemann--Stieltjes Integral for Continuous Bounded-Variation Paths

Jordan decomposition `jordanPosStieltjes - jordanNegStieltjes` of continuous bounded-variation
functions on `[a, b]` and the resulting Riemann--Stieltjes integral `riemannStieltjesBVIntegral`
with convergence of left Riemann--Stieltjes sums along vanishing-mesh monotone partitions,
interval additivity, integrator linearity, Lipschitz bounds, and agreement with Lebesgue integrals
for `C¹` integrators.

## Source correspondence

* `On_Wong_Zakai_approximations_for_MMSDE.tex`
  (`arXiv:2101.03250v2`): Section 2 (Remark 2.2 after Theorem 2.1, Theorem 2.3 / Eq. (2.1),
  Remark 2.4 / Eq. (2.4)) and Section 4 (Proposition 4.1 / Eq. (4.1)).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Finset
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2101_03250

/-! ### 1. Jordan Stieltjes Decomposition on Compact Intervals -/

section JordanStieltjes

/-- Continuous extension of `Z : ℝ → ℝ` outside `[a, b]` by clamping to `[a, b]`. -/
noncomputable def projIccExtend (Z : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (x : ℝ) : ℝ :=
  Z (Set.projIcc a b hab x)

lemma projIccExtend_eq_of_mem {Z : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) {x : ℝ} (hx : x ∈ Icc a b) :
    projIccExtend Z a b hab x = Z x := by
  simp [projIccExtend, projIcc_of_mem hab hx]

lemma continuous_projIccExtend {Z : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hZ : ContinuousOn Z (Icc a b)) : Continuous (projIccExtend Z a b hab) :=
  hZ.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.coe_prop _

lemma boundedVariationOn_projIccExtend {Z : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hZ : BoundedVariationOn Z (Icc a b)) : BoundedVariationOn (projIccExtend Z a b hab) univ := by
  refine ne_top_of_le_ne_top hZ (iSup_le ?_)
  rintro ⟨n, u, hu⟩
  let v : ℕ → ℝ := fun i ↦ (Set.projIcc a b hab (u i) : ℝ)
  have hv_mono : Monotone v :=
    fun _ _ hij ↦ Subtype.coe_le_coe.mpr (Set.monotone_projIcc (h := hab) (hu.1 hij))
  have hv_mem : ∀ i, v i ∈ Icc a b := fun _ ↦ Subtype.coe_prop _
  exact eVariationOn.sum_le (f := Z) hv_mono hv_mem

/-- Positive Jordan variation `StieltjesFunction ℝ` of a continuous bounded-variation function `Z`
on `[a, b]`. -/
noncomputable def jordanPosStieltjes (Z : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hZ_cont : ContinuousOn Z (Icc a b)) (hZ_bv : BoundedVariationOn Z (Icc a b)) :
    StieltjesFunction ℝ where
  toFun x := (variationOnFromTo (projIccExtend Z a b hab) univ a x +
    (projIccExtend Z a b hab x - projIccExtend Z a b hab a)) / 2
  mono' x y hxy := by
    have hadd := variationOnFromTo.add_self_monotoneOn
      (boundedVariationOn_projIccExtend hab hZ_bv).locallyBoundedVariationOn
      (mem_univ a) (mem_univ x) (mem_univ y) hxy
    simp only [Pi.add_apply] at hadd; linarith
  right_continuous' x := by
    have hc_var : ContinuousAt (variationOnFromTo (projIccExtend Z a b hab) univ a) x :=
      ((boundedVariationOn_projIccExtend hab hZ_bv).continuousAt_variationOnFromTo_iff a x).mpr
        (continuous_projIccExtend hab hZ_cont).continuousAt
    exact ((hc_var.add ((continuous_projIccExtend hab hZ_cont).continuousAt.sub
      continuousAt_const)).div_const 2).continuousWithinAt

/-- Negative Jordan variation `StieltjesFunction ℝ` of a continuous bounded-variation function `Z`
on `[a, b]`. -/
noncomputable def jordanNegStieltjes (Z : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hZ_cont : ContinuousOn Z (Icc a b)) (hZ_bv : BoundedVariationOn Z (Icc a b)) :
    StieltjesFunction ℝ where
  toFun x := (variationOnFromTo (projIccExtend Z a b hab) univ a x -
    (projIccExtend Z a b hab x - projIccExtend Z a b hab a)) / 2
  mono' x y hxy := by
    have hsub := variationOnFromTo.sub_self_monotoneOn
      (boundedVariationOn_projIccExtend hab hZ_bv).locallyBoundedVariationOn
      (mem_univ a) (mem_univ x) (mem_univ y) hxy
    simp only [Pi.sub_apply] at hsub; linarith
  right_continuous' x := by
    have hc_var : ContinuousAt (variationOnFromTo (projIccExtend Z a b hab) univ a) x :=
      ((boundedVariationOn_projIccExtend hab hZ_bv).continuousAt_variationOnFromTo_iff a x).mpr
        (continuous_projIccExtend hab hZ_cont).continuousAt
    exact ((hc_var.sub ((continuous_projIccExtend hab hZ_cont).continuousAt.sub
      continuousAt_const)).div_const 2).continuousWithinAt

lemma jordanPosStieltjes_sub_jordanNegStieltjes {Z : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hZ_cont : ContinuousOn Z (Icc a b)) (hZ_bv : BoundedVariationOn Z (Icc a b))
    {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    (jordanPosStieltjes Z a b hab hZ_cont hZ_bv v -
      jordanPosStieltjes Z a b hab hZ_cont hZ_bv u) -
    (jordanNegStieltjes Z a b hab hZ_cont hZ_bv v -
      jordanNegStieltjes Z a b hab hZ_cont hZ_bv u) = Z v - Z u := by
  dsimp only [jordanPosStieltjes, jordanNegStieltjes]
  rw [projIccExtend_eq_of_mem hab hu, projIccExtend_eq_of_mem hab hv]; ring

end JordanStieltjes

/-! ### 2. Riemann--Stieltjes Integral and Partition Convergence -/

section RiemannStieltjes

private lemma disjoint_Ioc_st {α : Type*} [Preorder α] (a b c : α) :
    Disjoint (Ioc a b) (Ioc b c) := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1

private lemma setIntegral_Ioc_partition {V : StieltjesFunction ℝ} {N : ℕ}
    {τ : Fin (N + 1) → ℝ} (hτ_mono : Monotone τ) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc (τ 0) (τ (Fin.last N))) V.measure) :
    ∑ i : Fin N, ∫ s in Ioc (τ i.castSucc) (τ i.succ), g s ∂V.measure =
      ∫ s in Ioc (τ 0) (τ (Fin.last N)), g s ∂V.measure := by
  have hp : ∀ (m : ℕ) (hm : m ≤ N),
      (∑ i : Fin m, ∫ s in Ioc (τ ⟨i.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.2 hm)⟩)
        (τ ⟨i.1 + 1, Nat.add_lt_add_right (Nat.lt_of_lt_of_le i.2 hm) 1⟩), g s ∂V.measure) =
      ∫ s in Ioc (τ 0) (τ ⟨m, Nat.lt_succ_of_le hm⟩), g s ∂V.measure := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h0m : τ 0 ≤ τ ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ :=
        hτ_mono (Fin.zero_le _)
      have hms : τ ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ ≤
          τ ⟨m + 1, Nat.lt_succ_of_le hm⟩ :=
        hτ_mono (Fin.mk_le_mk.mpr (Nat.le_succ m))
      have hst : τ ⟨m + 1, Nat.lt_succ_of_le hm⟩ ≤ τ (Fin.last N) :=
        hτ_mono (Fin.le_last _)
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih (Nat.le_of_succ_le hm)]
      rw [← setIntegral_union (disjoint_Ioc_st _ _ _) measurableSet_Ioc
        (hg.mono_set (Ioc_subset_Ioc le_rfl (hms.trans hst)))
        (hg.mono_set (Ioc_subset_Ioc h0m hst)),
        Ioc_union_Ioc_eq_Ioc h0m hms]
  exact hp N le_rfl

private lemma tendsto_leftStieltjesSum_of_continuousOn
    {V : StieltjesFunction ℝ} {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = a)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i : Fin (N k), g (τ k i.castSucc) * (V (τ k i.succ) - V (τ k i.castSucc)))
      l (𝓝 (∫ s in Ioc a b, g s ∂V.measure)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let L : ℝ := V b - V a + 1
  have hL_pos : 0 < L := by dsimp only [L]; linarith [V.mono hab]
  obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg)
    (ε / (2 * L)) (div_pos hε (by positivity))
  filter_upwards [hδ.eventually (Iio_mem_nhds hη)] with k hk
  have hmem (j : Fin (N k + 1)) : τ k j ∈ Icc a b :=
    ⟨hτ_zero k ▸ hτ_mono k (Fin.zero_le j), hτ_last k ▸ hτ_mono k (Fin.le_last j)⟩
  have hint_g : IntegrableOn g (Ioc a b) V.measure :=
    (hg.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hint_part : ∫ s in Ioc a b, g s ∂V.measure =
      ∑ i : Fin (N k), ∫ s in Ioc (τ k i.castSucc) (τ k i.succ), g s ∂V.measure := by
    have h1 := setIntegral_Ioc_partition (V := V) (hτ_mono k)
      (by rwa [hτ_zero k, hτ_last k])
    rw [hτ_zero k, hτ_last k] at h1; exact h1.symm
  rw [Real.dist_eq, hint_part, ← sum_sub_distrib]
  have hterm (i : Fin (N k)) :
      |g (τ k i.castSucc) * (V (τ k i.succ) - V (τ k i.castSucc)) -
        ∫ s in Ioc (τ k i.castSucc) (τ k i.succ), g s ∂V.measure| ≤
      (ε / (2 * L)) * (V (τ k i.succ) - V (τ k i.castSucc)) := by
    have : IsFiniteMeasure (V.measure.restrict (Ioc (τ k i.castSucc) (τ k i.succ))) :=
      ⟨by simp [StieltjesFunction.measure_Ioc]⟩
    have hsub_ioc : Ioc (τ k i.castSucc) (τ k i.succ) ⊆ Ioc a b :=
      Ioc_subset_Ioc (hmem i.castSucc).1 (hmem i.succ).2
    have hconst : g (τ k i.castSucc) * (V (τ k i.succ) - V (τ k i.castSucc)) =
        ∫ _ in Ioc (τ k i.castSucc) (τ k i.succ), g (τ k i.castSucc) ∂V.measure := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real, StieltjesFunction.measure_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (V.mono (hτ_mono k (Fin.castSucc_le_succ i))))]
    rw [hconst, ← integral_sub
        (integrableOn_const (hs := by simp [StieltjesFunction.measure_Ioc]))
        (hint_g.mono_set hsub_ioc), ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := ε / (2 * L))
      (by simp [StieltjesFunction.measure_Ioc]) fun s hs ↦ ?_).trans ?_
    · have hs_mem : s ∈ Icc a b :=
        ⟨(hmem i.castSucc).1.trans hs.1.le, hs.2.trans (hmem i.succ).2⟩
      have hdist : dist (τ k i.castSucc) s ≤ η := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hs.1)]
        exact ((sub_le_sub_right hs.2 _).trans (hmesh k i)).trans hk.le
      simpa only [Real.norm_eq_abs, Real.dist_eq] using hosc _ (hmem i.castSucc) _ hs_mem hdist
    · rw [Measure.real, StieltjesFunction.measure_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (V.mono (hτ_mono k (Fin.castSucc_le_succ i))))]
  calc
    |∑ i : Fin (N k), (g (τ k i.castSucc) * (V (τ k i.succ) - V (τ k i.castSucc)) -
        ∫ s in Ioc (τ k i.castSucc) (τ k i.succ), g s ∂V.measure)|
      ≤ ∑ i : Fin (N k), (ε / (2 * L)) * (V (τ k i.succ) - V (τ k i.castSucc)) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ hterm i)
    _ = (ε / (2 * L)) * (V b - V a) := by
        rw [← mul_sum]; congr 1
        simpa [hτ_zero k, hτ_last k] using Fin.sum_univ_succ_sub_castSucc (fun j ↦ V (τ k j))
    _ ≤ (ε / (2 * L)) * L :=
        mul_le_mul_of_nonneg_left (by dsimp only [L]; linarith) (div_nonneg hε.le (by positivity))
    _ < ε := by
        rw [show ε / (2 * L) * L = ε / 2 by field_simp]; exact half_lt_self hε

/-- Auxiliary ordered Riemann--Stieltjes integral `∫_a^b f(s) dZ(s)` for `a ≤ b`. -/
noncomputable def riemannStieltjesBVIntegralOn (f Z : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) : ℝ :=
  @dite ℝ (ContinuousOn Z (Icc a b) ∧ BoundedVariationOn Z (Icc a b)) (Classical.propDecidable _)
    (fun h ↦ (∫ s in Ioc a b, f s ∂(jordanPosStieltjes Z a b hab h.1 h.2).measure) -
      (∫ s in Ioc a b, f s ∂(jordanNegStieltjes Z a b hab h.1 h.2).measure))
    (fun _ ↦ 0)

/-- **Riemann--Stieltjes integral `∫_a^b f(s) dZ(s)`** for a continuous bounded-variation integrator
`Z` via its Jordan decomposition `jordanPosStieltjes - jordanNegStieltjes`. -/
noncomputable def riemannStieltjesBVIntegral (f Z : ℝ → ℝ) (a b : ℝ) : ℝ :=
  if hab : a ≤ b then riemannStieltjesBVIntegralOn f Z a b hab
  else -riemannStieltjesBVIntegralOn f Z b a (le_of_not_ge hab)

theorem riemannStieltjesBVIntegralOn_def (f Z : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) :
    riemannStieltjesBVIntegralOn f Z a b hab =
      @dite ℝ (ContinuousOn Z (Icc a b) ∧ BoundedVariationOn Z (Icc a b))
        (Classical.propDecidable _)
        (fun h ↦ (∫ s in Ioc a b, f s ∂(jordanPosStieltjes Z a b hab h.1 h.2).measure) -
          (∫ s in Ioc a b, f s ∂(jordanNegStieltjes Z a b hab h.1 h.2).measure))
        (fun _ ↦ 0) := by rfl

theorem riemannStieltjesBVIntegral_def (f Z : ℝ → ℝ) (a b : ℝ) :
    riemannStieltjesBVIntegral f Z a b =
      if hab : a ≤ b then riemannStieltjesBVIntegralOn f Z a b hab
      else -riemannStieltjesBVIntegralOn f Z b a (le_of_not_ge hab) := by rfl

@[simp]
theorem riemannStieltjesBVIntegral_self (f Z : ℝ → ℝ) (a : ℝ) :
    riemannStieltjesBVIntegral f Z a a = 0 := by
  simp [riemannStieltjesBVIntegral, riemannStieltjesBVIntegralOn]

/-- **Convergence of Riemann--Stieltjes sums to `riemannStieltjesBVIntegral`**: for `a ≤ b`,
`f` continuous on `[a, b]`, and `Z` continuous and of bounded variation on `[a, b]`, the left
Riemann–Stieltjes sums converge along any vanishing-mesh monotone partition family to
`riemannStieltjesBVIntegral f Z a b`. -/
theorem tendsto_riemannStieltjesBVIntegral_of_continuousOn
    {f Z : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hZ_cont : ContinuousOn Z (Icc a b))
    (hZ_bv : BoundedVariationOn Z (Icc a b))
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = a)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i : Fin (N k), f (τ k i.castSucc) * (Z (τ k i.succ) - Z (τ k i.castSucc)))
      l (𝓝 (riemannStieltjesBVIntegral f Z a b)) := by
  rw [riemannStieltjesBVIntegral, dite_eq_left hab, riemannStieltjesBVIntegralOn,
    dite_eq_left ⟨hZ_cont, hZ_bv⟩]
  have hmem (k : κ) (j : Fin (N k + 1)) : τ k j ∈ Icc a b :=
    ⟨hτ_zero k ▸ hτ_mono k (Fin.zero_le j), hτ_last k ▸ hτ_mono k (Fin.le_last j)⟩
  have hp := tendsto_leftStieltjesSum_of_continuousOn
    (V := jordanPosStieltjes Z a b hab hZ_cont hZ_bv) hab hf
    hτ_mono hτ_zero hτ_last hmesh hδ
  have hn := tendsto_leftStieltjesSum_of_continuousOn
    (V := jordanNegStieltjes Z a b hab hZ_cont hZ_bv) hab hf
    hτ_mono hτ_zero hτ_last hmesh hδ
  refine (hp.sub hn).congr fun k ↦ ?_
  rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sub, jordanPosStieltjes_sub_jordanNegStieltjes hab hZ_cont hZ_bv
    (hmem k i.castSucc) (hmem k i.succ)]

/-- Congruence of `riemannStieltjesBVIntegral` on `Ioc a b` for `a ≤ b`. -/
theorem riemannStieltjesBVIntegral_congr_Ioc {f₁ f₂ Z : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfg : ∀ s ∈ Ioc a b, f₁ s = f₂ s) :
    riemannStieltjesBVIntegral f₁ Z a b = riemannStieltjesBVIntegral f₂ Z a b := by
  simp only [riemannStieltjesBVIntegral, dite_eq_left hab, riemannStieltjesBVIntegralOn]
  split_ifs with h
  · congr 1 <;> exact setIntegral_congr_fun measurableSet_Ioc hfg
  · rfl

/-- Uniform grid nodes `a + j (b - a) / (m + 1)` on `[a, b]`. -/
noncomputable def uniformGridIcc (a b : ℝ) (m : ℕ) (j : Fin ((m + 1) + 1)) : ℝ :=
  a + (j : ℝ) * (b - a) / ((m + 1 : ℕ) : ℝ)

lemma uniformGridIcc_mono {a b : ℝ} (hab : a ≤ b) (m : ℕ) :
    Monotone (uniformGridIcc a b m) := fun _ _ hij ↦
  add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (sub_nonneg.mpr hab)) (Nat.cast_nonneg _)) a

lemma uniformGridIcc_zero (a b : ℝ) (m : ℕ) : uniformGridIcc a b m 0 = a := by
  simp [uniformGridIcc]

lemma uniformGridIcc_last (a b : ℝ) (m : ℕ) :
    uniformGridIcc a b m (Fin.last (m + 1)) = b := by
  have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  dsimp only [uniformGridIcc]; rw [Fin.val_last]; field_simp; ring

lemma uniformGridIcc_step (a b : ℝ) (m : ℕ) (i : Fin (m + 1)) :
    uniformGridIcc a b m i.succ - uniformGridIcc a b m i.castSucc =
      (b - a) / ((m + 1 : ℕ) : ℝ) := by
  dsimp only [uniformGridIcc]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring

lemma uniformGridIcc_mem {a b : ℝ} (hab : a ≤ b) (m : ℕ) (j : Fin ((m + 1) + 1)) :
    uniformGridIcc a b m j ∈ Icc a b := by
  refine ⟨?_, ?_⟩
  · have h := uniformGridIcc_mono hab m (Fin.zero_le j)
    rwa [uniformGridIcc_zero] at h
  · have h := uniformGridIcc_mono hab m (Fin.le_last j)
    rwa [uniformGridIcc_last] at h

lemma tendsto_uniformGridIcc_mesh (a b : ℝ) :
    Tendsto (fun m : ℕ ↦ (b - a) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  simpa [Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using
    tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- Linearity of `riemannStieltjesBVIntegral` under subtracting continuous bounded-variation
integrators `Z₁ - Z₂` on `[a, b]`. -/
theorem riemannStieltjesBVIntegral_sub {f Z₁ Z₂ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hZ₁_cont : ContinuousOn Z₁ (Icc a b)) (hZ₁_bv : BoundedVariationOn Z₁ (Icc a b))
    (hZ₂_cont : ContinuousOn Z₂ (Icc a b)) (hZ₂_bv : BoundedVariationOn Z₂ (Icc a b)) :
    riemannStieltjesBVIntegral f (fun x ↦ Z₁ x - Z₂ x) a b =
      riemannStieltjesBVIntegral f Z₁ a b - riemannStieltjesBVIntegral f Z₂ a b := by
  have h1 := tendsto_riemannStieltjesBVIntegral_of_continuousOn hab hf hZ₁_cont hZ₁_bv
    (uniformGridIcc_mono hab) (uniformGridIcc_zero a b) (uniformGridIcc_last a b)
    (fun m i ↦ (uniformGridIcc_step a b m i).le) (tendsto_uniformGridIcc_mesh a b)
  have h2 := tendsto_riemannStieltjesBVIntegral_of_continuousOn hab hf hZ₂_cont hZ₂_bv
    (uniformGridIcc_mono hab) (uniformGridIcc_zero a b) (uniformGridIcc_last a b)
    (fun m i ↦ (uniformGridIcc_step a b m i).le) (tendsto_uniformGridIcc_mesh a b)
  have hsub_bv : BoundedVariationOn (fun x ↦ Z₁ x - Z₂ x) (Icc a b) := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hZ₁_bv, hZ₂_bv⟩) (iSup_le ?_)
    rintro ⟨n, u, hu, hmem⟩
    calc
      ∑ i ∈ Finset.range n, edist (Z₁ (u (i + 1)) - Z₂ (u (i + 1))) (Z₁ (u i) - Z₂ (u i))
        ≤ ∑ i ∈ Finset.range n,
            (edist (Z₁ (u (i + 1))) (Z₁ (u i)) + edist (Z₂ (u (i + 1))) (Z₂ (u i))) := by
          refine sum_le_sum fun i _ ↦ ?_
          rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
          refine ENNReal.ofReal_le_ofReal ?_
          simpa only [Real.dist_eq, sub_sub_sub_comm, sub_zero, zero_sub, abs_neg] using
            abs_sub_le (Z₁ (u (i + 1)) - Z₁ (u i)) 0 (Z₂ (u (i + 1)) - Z₂ (u i))
      _ = (∑ i ∈ Finset.range n, edist (Z₁ (u (i + 1))) (Z₁ (u i))) +
            (∑ i ∈ Finset.range n, edist (Z₂ (u (i + 1))) (Z₂ (u i))) := sum_add_distrib
      _ ≤ eVariationOn Z₁ (Icc a b) + eVariationOn Z₂ (Icc a b) :=
          add_le_add (eVariationOn.sum_le hu hmem) (eVariationOn.sum_le hu hmem)
  have h12 := tendsto_riemannStieltjesBVIntegral_of_continuousOn hab hf
    (hZ₁_cont.sub hZ₂_cont) hsub_bv
    (uniformGridIcc_mono hab) (uniformGridIcc_zero a b) (uniformGridIcc_last a b)
    (fun m i ↦ (uniformGridIcc_step a b m i).le) (tendsto_uniformGridIcc_mesh a b)
  refine tendsto_nhds_unique h12 ((h1.sub h2).congr fun m ↦ ?_)
  rw [← sum_sub_distrib]; refine sum_congr rfl fun _ _ ↦ by simp only [Pi.sub_apply]; ring

private lemma boundedVariationOn_of_lipschitzOnWith_Icc {Z : ℝ → ℝ} {a b : ℝ}
    {K : ℝ≥0} (hL : LipschitzOnWith K Z (Icc a b)) :
    BoundedVariationOn Z (Icc a b) := by
  refine ne_top_of_le_ne_top (b := (K : ℝ≥0∞) * ENNReal.ofReal (b - a))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) (iSup_le ?_)
  rintro ⟨n, u, hu, hmem⟩
  calc
    ∑ i ∈ Finset.range n, edist (Z (u (i + 1))) (Z (u i))
      ≤ ∑ i ∈ Finset.range n, (K : ℝ≥0∞) * edist (u (i + 1)) (u i) :=
        sum_le_sum fun i _ ↦ hL (hmem (i + 1)) (hmem i)
    _ = (K : ℝ≥0∞) * ∑ i ∈ Finset.range n, ENNReal.ofReal (u (i + 1) - u i) := by
        rw [← mul_sum]; refine congrArg _ (sum_congr rfl fun i _ ↦ ?_)
        rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hu (Nat.le_succ i)))]
    _ = (K : ℝ≥0∞) * ENNReal.ofReal (∑ i ∈ Finset.range n, (u (i + 1) - u i)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sub_nonneg.mpr (hu (Nat.le_succ i))]
    _ = (K : ℝ≥0∞) * ENNReal.ofReal (u n - u 0) := by
        rw [Finset.sum_range_sub (fun i ↦ u i)]
    _ ≤ (K : ℝ≥0∞) * ENNReal.ofReal (b - a) :=
        mul_le_mul_of_nonneg_left
          (ENNReal.ofReal_le_ofReal (by linarith [(hmem n).2, (hmem 0).1])) zero_le

/-- Bound `|∫_a^b f(s) dZ(s)| ≤ M * L * (b - a)` when `|f| ≤ M` and `Z` is `L`-Lipschitz on
`[a, b]`. -/
theorem abs_riemannStieltjesBVIntegral_le_of_lipschitzOn {f Z : ℝ → ℝ} {a b M L : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M) (hL : 0 ≤ L) (hf : ContinuousOn f (Icc a b))
    (hfM : ∀ r ∈ Icc a b, |f r| ≤ M)
    (hZL : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |Z y - Z x| ≤ L * |y - x|) :
    |riemannStieltjesBVIntegral f Z a b| ≤ M * L * (b - a) := by
  let K : ℝ≥0 := ⟨L, hL⟩
  have hLip : LipschitzOnWith K Z (Icc a b) :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ by
      rw [Real.dist_eq, Real.dist_eq]; exact hZL y hy x hx
  have hlim := tendsto_riemannStieltjesBVIntegral_of_continuousOn hab hf hLip.continuousOn
    (boundedVariationOn_of_lipschitzOnWith_Icc hLip)
    (uniformGridIcc_mono hab) (uniformGridIcc_zero a b) (uniformGridIcc_last a b)
    (fun m i ↦ (uniformGridIcc_step a b m i).le) (tendsto_uniformGridIcc_mesh a b)
  refine le_of_tendsto' hlim.abs fun m ↦ ?_
  calc
    |∑ i : Fin (m + 1), f (uniformGridIcc a b m i.castSucc) *
        (Z (uniformGridIcc a b m i.succ) - Z (uniformGridIcc a b m i.castSucc))|
      ≤ ∑ i : Fin (m + 1),
          M * (L * (uniformGridIcc a b m i.succ - uniformGridIcc a b m i.castSucc)) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
        rw [abs_mul]
        have hstep_nn : 0 ≤ uniformGridIcc a b m i.succ - uniformGridIcc a b m i.castSucc :=
          sub_nonneg.mpr (uniformGridIcc_mono hab m (Fin.castSucc_le_succ i))
        refine mul_le_mul (hfM _ (uniformGridIcc_mem hab m i.castSucc)) ?_ (abs_nonneg _) hM
        simpa only [abs_of_nonneg hstep_nn] using
          hZL _ (uniformGridIcc_mem hab m i.castSucc) _ (uniformGridIcc_mem hab m i.succ)
    _ = M * L * (b - a) := by
        simp_rw [← mul_assoc]; rw [← mul_sum]; congr 1
        simpa [uniformGridIcc_zero, uniformGridIcc_last] using
          Fin.sum_univ_succ_sub_castSucc (uniformGridIcc a b m)

/-- Agreement of `riemannStieltjesBVIntegral f Z a b` with the Lebesgue integral
`∫ r in a..b, f r * Z' r` when `0 ≤ a ≤ b` and `Z` has continuous derivative `Z'` within
`Ici 0` on `[a, b]`. -/
theorem riemannStieltjesBVIntegral_eq_integral_mul_of_hasDerivWithinAt
    {f Z Z' : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hZ : ∀ r ∈ Icc a b, HasDerivWithinAt Z (Z' r) (Ici 0) r)
    (hZ' : ContinuousOn Z' (Icc a b)) :
    riemannStieltjesBVIntegral f Z a b = ∫ r in a..b, f r * Z' r := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hZ'
  let L : ℝ := max B 0
  have hZ_cont : ContinuousOn Z (Icc a b) := fun r hr ↦
    (hZ r hr).continuousWithinAt.mono fun x hx ↦ ha.trans hx.1
  have hZ_mvt : ∀ {u v : ℝ}, a ≤ u → u < v → v ≤ b →
      ∃ ξ ∈ Icc u v, Z v - Z u = Z' ξ * (v - u) := by
    intro u v hau huv hvb
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Z Z' huv
      (hZ_cont.mono (Icc_subset_Icc hau hvb)) fun x hx ↦
        (hZ x ⟨hau.trans hx.1.le, hx.2.le.trans hvb⟩).hasDerivAt
          (Ici_mem_nhds ((ha.trans hau).trans_lt hx.1))
    exact ⟨ξ, Ioo_subset_Icc_self hξ, by rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr huv.ne')]⟩
  have hZL : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |Z y - Z x| ≤ L * |y - x| := by
    intro x hx y hy
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · obtain ⟨ξ, hξ, hval⟩ := hZ_mvt hx.1 hxy hy.2
      have hξ_mem : ξ ∈ Icc a b := ⟨hx.1.trans hξ.1, hξ.2.trans hy.2⟩
      rw [hval, abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy.le)]
      exact mul_le_mul_of_nonneg_right
        ((by simpa [Real.norm_eq_abs] using hB ξ hξ_mem : |Z' ξ| ≤ B).trans (le_max_left _ _))
        (sub_nonneg.mpr hxy.le)
    · simp
    · obtain ⟨ξ, hξ, hval⟩ := hZ_mvt hy.1 hyx hx.2
      have hξ_mem : ξ ∈ Icc a b := ⟨hy.1.trans hξ.1, hξ.2.trans hx.2⟩
      dsimp only [L]
      rw [abs_sub_comm, hval, abs_mul, abs_of_nonneg (sub_nonneg.mpr hyx.le)]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx.le)]
      exact mul_le_mul_of_nonneg_right
        ((by simpa [Real.norm_eq_abs] using hB ξ hξ_mem : |Z' ξ| ≤ B).trans (le_max_left B 0))
        (sub_nonneg.mpr hyx.le)
  let K : ℝ≥0 := ⟨L, le_max_right _ _⟩
  have hLip : LipschitzOnWith K Z (Icc a b) :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ by
      rw [Real.dist_eq, Real.dist_eq]; exact hZL y hy x hx
  have h1 := tendsto_riemannStieltjesBVIntegral_of_continuousOn hab hf hZ_cont
    (boundedVariationOn_of_lipschitzOnWith_Icc hLip)
    (uniformGridIcc_mono hab) (uniformGridIcc_zero a b) (uniformGridIcc_last a b)
    (fun m i ↦ (uniformGridIcc_step a b m i).le) (tendsto_uniformGridIcc_mesh a b)
  have h2 : Tendsto (fun m : ℕ ↦
      ∑ i : Fin (m + 1),
        (f (uniformGridIcc a b m i.castSucc) * Z' (uniformGridIcc a b m i.castSucc)) *
        (uniformGridIcc a b m i.succ - uniformGridIcc a b m i.castSucc)) atTop
      (𝓝 (∫ r in a..b, f r * Z' r)) := by
    rw [intervalIntegral.integral_of_le hab, Real.volume_eq_stieltjes_id]
    simpa only [StieltjesFunction.id_apply, id_eq, Pi.mul_apply] using
      tendsto_leftStieltjesSum_of_continuousOn (V := StieltjesFunction.id) hab (hf.mul hZ')
        (uniformGridIcc_mono hab) (uniformGridIcc_zero a b) (uniformGridIcc_last a b)
        (fun m i ↦ (uniformGridIcc_step a b m i).le) (tendsto_uniformGridIcc_mesh a b)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let M0 : ℝ := max M 0
  have hM0 : 0 ≤ M0 := le_max_right M 0
  have hdiff : Tendsto (fun m : ℕ ↦
      (∑ i : Fin (m + 1), f (uniformGridIcc a b m i.castSucc) *
        (Z (uniformGridIcc a b m i.succ) - Z (uniformGridIcc a b m i.castSucc))) -
      (∑ i : Fin (m + 1),
        (f (uniformGridIcc a b m i.castSucc) * Z' (uniformGridIcc a b m i.castSucc)) *
        (uniformGridIcc a b m i.succ - uniformGridIcc a b m i.castSucc))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuousOn_iff_le.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hZ')
      (ε / (2 * (M0 + 1) * (b - a + 1))) (div_pos hε (by positivity))
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((b - a) / η)
    filter_upwards [eventually_ge_atTop m₀] with m hm
    have hstep_le : (b - a) / ((m + 1 : ℕ) : ℝ) ≤ η := by
      rw [div_le_iff₀ (by positivity)]
      have hm_gt : (b - a) / η < ((m + 1 : ℕ) : ℝ) :=
        hm₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hm)
      linarith [(div_lt_iff₀ hη).mp hm_gt]
    rw [Real.dist_eq, sub_zero, ← sum_sub_distrib]
    calc
      |∑ i : Fin (m + 1), (f (uniformGridIcc a b m i.castSucc) *
          (Z (uniformGridIcc a b m i.succ) - Z (uniformGridIcc a b m i.castSucc)) -
          (f (uniformGridIcc a b m i.castSucc) * Z' (uniformGridIcc a b m i.castSucc)) *
            (uniformGridIcc a b m i.succ - uniformGridIcc a b m i.castSucc))|
        ≤ ∑ i : Fin (m + 1), M0 * (ε / (2 * (M0 + 1) * (b - a + 1))) *
            (uniformGridIcc a b m i.succ - uniformGridIcc a b m i.castSucc) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
          have hstep_pos : 0 < uniformGridIcc a b m i.succ - uniformGridIcc a b m i.castSucc := by
            rw [uniformGridIcc_step]; exact div_pos (sub_pos.mpr hlt) (by positivity)
          obtain ⟨ξ, hξ, hval⟩ := hZ_mvt (uniformGridIcc_mem hab m i.castSucc).1
            (sub_pos.mp hstep_pos) (uniformGridIcc_mem hab m i.succ).2
          have hξ_mem : ξ ∈ Icc a b :=
            ⟨(uniformGridIcc_mem hab m i.castSucc).1.trans hξ.1,
             hξ.2.trans (uniformGridIcc_mem hab m i.succ).2⟩
          have hdist : dist ξ (uniformGridIcc a b m i.castSucc) ≤ η := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hξ.1)]
            exact (sub_le_sub_right hξ.2 _).trans
              ((uniformGridIcc_step a b m i).le.trans hstep_le)
          have heq : f (uniformGridIcc a b m i.castSucc) *
              (Z (uniformGridIcc a b m i.succ) - Z (uniformGridIcc a b m i.castSucc)) -
              (f (uniformGridIcc a b m i.castSucc) * Z' (uniformGridIcc a b m i.castSucc)) *
                (uniformGridIcc a b m i.succ - uniformGridIcc a b m i.castSucc) =
              f (uniformGridIcc a b m i.castSucc) *
                (Z' ξ - Z' (uniformGridIcc a b m i.castSucc)) *
                (uniformGridIcc a b m i.succ - uniformGridIcc a b m i.castSucc) := by
            rw [hval]; ring
          rw [heq, abs_mul, abs_mul, abs_of_nonneg hstep_pos.le]
          refine mul_le_mul_of_nonneg_right (mul_le_mul
            ((by simpa [Real.norm_eq_abs] using hM _ (uniformGridIcc_mem hab m i.castSucc) :
              |f (uniformGridIcc a b m i.castSucc)| ≤ M).trans (le_max_left _ _))
            (by simpa [Real.dist_eq] using
              hosc ξ hξ_mem _ (uniformGridIcc_mem hab m i.castSucc) hdist)
            (abs_nonneg _) (le_max_right _ _)) hstep_pos.le
      _ = M0 * (ε / (2 * (M0 + 1) * (b - a + 1))) * (b - a) := by
          rw [← mul_sum]; congr 1
          simpa [uniformGridIcc_zero, uniformGridIcc_last] using
            Fin.sum_univ_succ_sub_castSucc (uniformGridIcc a b m)
      _ ≤ (M0 + 1) * (ε / (2 * (M0 + 1) * (b - a + 1))) * (b - a + 1) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right zero_le_one) (div_nonneg hε.le (by positivity)))
            (le_add_of_nonneg_right zero_le_one) (sub_nonneg.mpr hab) (by positivity)
      _ < ε := by
          have : (M0 + 1) * (ε / (2 * (M0 + 1) * (b - a + 1))) * (b - a + 1) = ε / 2 := by
            field_simp
          rw [this]; exact half_lt_self hε
  have h1' : Tendsto (fun m : ℕ ↦
      ∑ i : Fin (m + 1),
        (f (uniformGridIcc a b m i.castSucc) * Z' (uniformGridIcc a b m i.castSucc)) *
        (uniformGridIcc a b m i.succ - uniformGridIcc a b m i.castSucc)) atTop
      (𝓝 (riemannStieltjesBVIntegral f Z a b)) := by
    simpa only [sub_sub_self, sub_zero] using h1.sub hdiff
  exact tendsto_nhds_unique h1' h2

lemma stieltjes_measure_restrict_Ioc_eq {V₁ V₂ : StieltjesFunction ℝ} {u v : ℝ}
    (heq : ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, V₁ y - V₁ x = V₂ y - V₂ x) :
    V₁.measure.restrict (Ioc u v) = V₂.measure.restrict (Ioc u v) := by
  refine Measure.ext_of_Ioc _ _ fun α β _ ↦ ?_
  simp only [Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Ioc]
  by_cases hle : min β v ≤ max α u
  · rw [Set.Ioc_eq_empty (not_lt.mpr hle), measure_empty, measure_empty]
  · push Not at hle
    have h1 : max α u ∈ Icc u v := ⟨le_max_right α u, hle.le.trans (min_le_right β v)⟩
    have h2 : min β v ∈ Icc u v := ⟨(le_max_right α u).trans hle.le, min_le_right β v⟩
    rw [StieltjesFunction.measure_Ioc, StieltjesFunction.measure_Ioc, heq _ h1 _ h2]

private lemma eVariationOn_projIcc_eq {Z : ℝ → ℝ} {a b u v : ℝ} (hab : a ≤ b) (huv : u ≤ v)
    (hau : a ≤ u) (hvb : v ≤ b) {x y : ℝ} (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) :
    eVariationOn (projIccExtend Z u v huv) (univ ∩ Icc x y) =
      eVariationOn (projIccExtend Z a b hab) (univ ∩ Icc x y) := by
  apply le_antisymm
  · refine iSup_le ?_; rintro ⟨n, w, hw, hmem⟩
    have hmem_uv (i : ℕ) : w i ∈ Icc u v := ⟨hx.1.trans (hmem i).2.1, (hmem i).2.2.trans hy.2⟩
    have hmem_ab (i : ℕ) : w i ∈ Icc a b := ⟨hau.trans (hmem_uv i).1, (hmem_uv i).2.trans hvb⟩
    have heq_sum : ∑ i ∈ Finset.range n,
        edist (projIccExtend Z u v huv (w (i + 1))) (projIccExtend Z u v huv (w i)) =
        ∑ i ∈ Finset.range n,
        edist (projIccExtend Z a b hab (w (i + 1))) (projIccExtend Z a b hab (w i)) :=
      sum_congr rfl fun i _ ↦ by
        rw [projIccExtend_eq_of_mem huv (hmem_uv (i + 1)), projIccExtend_eq_of_mem huv (hmem_uv i),
          projIccExtend_eq_of_mem hab (hmem_ab (i + 1)), projIccExtend_eq_of_mem hab (hmem_ab i)]
    rw [heq_sum]
    exact eVariationOn.sum_le (f := projIccExtend Z a b hab) hw hmem
  · refine iSup_le ?_; rintro ⟨n, w, hw, hmem⟩
    have hmem_uv (i : ℕ) : w i ∈ Icc u v := ⟨hx.1.trans (hmem i).2.1, (hmem i).2.2.trans hy.2⟩
    have hmem_ab (i : ℕ) : w i ∈ Icc a b := ⟨hau.trans (hmem_uv i).1, (hmem_uv i).2.trans hvb⟩
    have heq_sum : ∑ i ∈ Finset.range n,
        edist (projIccExtend Z a b hab (w (i + 1))) (projIccExtend Z a b hab (w i)) =
        ∑ i ∈ Finset.range n,
        edist (projIccExtend Z u v huv (w (i + 1))) (projIccExtend Z u v huv (w i)) :=
      sum_congr rfl fun i _ ↦ by
        rw [projIccExtend_eq_of_mem huv (hmem_uv (i + 1)), projIccExtend_eq_of_mem huv (hmem_uv i),
          projIccExtend_eq_of_mem hab (hmem_ab (i + 1)), projIccExtend_eq_of_mem hab (hmem_ab i)]
    rw [heq_sum]
    exact eVariationOn.sum_le (f := projIccExtend Z u v huv) hw hmem

lemma jordanPosStieltjes_sub_eq_of_Icc_subset {Z : ℝ → ℝ} {a b u v : ℝ}
    (hab : a ≤ b) (huv : u ≤ v) (hau : a ≤ u) (hvb : v ≤ b)
    (hZ_cont : ContinuousOn Z (Icc a b)) (hZ_bv : BoundedVariationOn Z (Icc a b))
    {x y : ℝ} (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) :
    jordanPosStieltjes Z u v huv (hZ_cont.mono (Icc_subset_Icc hau hvb))
      (hZ_bv.mono (Icc_subset_Icc hau hvb)) y -
    jordanPosStieltjes Z u v huv (hZ_cont.mono (Icc_subset_Icc hau hvb))
      (hZ_bv.mono (Icc_subset_Icc hau hvb)) x =
    jordanPosStieltjes Z a b hab hZ_cont hZ_bv y -
      jordanPosStieltjes Z a b hab hZ_cont hZ_bv x := by
  have hx_ab : x ∈ Icc a b := ⟨hau.trans hx.1, hx.2.trans hvb⟩
  have hy_ab : y ∈ Icc a b := ⟨hau.trans hy.1, hy.2.trans hvb⟩
  have hbv1 := boundedVariationOn_projIccExtend huv (hZ_bv.mono (Icc_subset_Icc hau hvb))
  have hbv2 := boundedVariationOn_projIccExtend hab hZ_bv
  have hvar1 := variationOnFromTo.sub_right hbv1.locallyBoundedVariationOn
    (mem_univ u) (mem_univ y) (mem_univ x)
  have hvar2 := variationOnFromTo.sub_right hbv2.locallyBoundedVariationOn
    (mem_univ a) (mem_univ y) (mem_univ x)
  have hvar_eq : variationOnFromTo (projIccExtend Z u v huv) univ x y =
      variationOnFromTo (projIccExtend Z a b hab) univ x y := by
    rcases le_total x y with hxy | hyx
    · rw [variationOnFromTo.eq_of_le _ _ hxy, variationOnFromTo.eq_of_le _ _ hxy,
        eVariationOn_projIcc_eq hab huv hau hvb hx hy]
    · rw [variationOnFromTo.eq_neg_swap, variationOnFromTo.eq_neg_swap (projIccExtend Z a b hab),
        variationOnFromTo.eq_of_le _ _ hyx, variationOnFromTo.eq_of_le _ _ hyx,
        eVariationOn_projIcc_eq hab huv hau hvb hy hx]
  dsimp only [jordanPosStieltjes]
  rw [projIccExtend_eq_of_mem huv hx, projIccExtend_eq_of_mem huv hy,
    projIccExtend_eq_of_mem hab hx_ab, projIccExtend_eq_of_mem hab hy_ab]
  linarith

lemma jordanNegStieltjes_sub_eq_of_Icc_subset {Z : ℝ → ℝ} {a b u v : ℝ}
    (hab : a ≤ b) (huv : u ≤ v) (hau : a ≤ u) (hvb : v ≤ b)
    (hZ_cont : ContinuousOn Z (Icc a b)) (hZ_bv : BoundedVariationOn Z (Icc a b))
    {x y : ℝ} (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) :
    jordanNegStieltjes Z u v huv (hZ_cont.mono (Icc_subset_Icc hau hvb))
      (hZ_bv.mono (Icc_subset_Icc hau hvb)) y -
    jordanNegStieltjes Z u v huv (hZ_cont.mono (Icc_subset_Icc hau hvb))
      (hZ_bv.mono (Icc_subset_Icc hau hvb)) x =
    jordanNegStieltjes Z a b hab hZ_cont hZ_bv y -
      jordanNegStieltjes Z a b hab hZ_cont hZ_bv x := by
  have hp := jordanPosStieltjes_sub_eq_of_Icc_subset hab huv hau hvb hZ_cont hZ_bv hx hy
  have hd1 := jordanPosStieltjes_sub_jordanNegStieltjes huv
    (hZ_cont.mono (Icc_subset_Icc hau hvb)) (hZ_bv.mono (Icc_subset_Icc hau hvb)) hx hy
  have hd2 := jordanPosStieltjes_sub_jordanNegStieltjes hab hZ_cont hZ_bv
    ⟨hau.trans hx.1, hx.2.trans hvb⟩ ⟨hau.trans hy.1, hy.2.trans hvb⟩
  linarith

/-- Express `riemannStieltjesBVIntegral f Z u v` on a subinterval `[u, v] ⊆ [a, b]` using the
global Jordan Stieltjes measures on `[a, b]`. -/
theorem riemannStieltjesBVIntegral_eq_setIntegral_sub {f Z : ℝ → ℝ} {a b u v : ℝ}
    (hab : a ≤ b) (huv : u ≤ v) (hau : a ≤ u) (hvb : v ≤ b)
    (hZ_cont : ContinuousOn Z (Icc a b)) (hZ_bv : BoundedVariationOn Z (Icc a b)) :
    riemannStieltjesBVIntegral f Z u v =
      (∫ s in Ioc u v, f s ∂(jordanPosStieltjes Z a b hab hZ_cont hZ_bv).measure) -
        (∫ s in Ioc u v, f s ∂(jordanNegStieltjes Z a b hab hZ_cont hZ_bv).measure) := by
  rw [riemannStieltjesBVIntegral, dite_eq_left huv, riemannStieltjesBVIntegralOn,
    dite_eq_left ⟨hZ_cont.mono (Icc_subset_Icc hau hvb), hZ_bv.mono (Icc_subset_Icc hau hvb)⟩,
    stieltjes_measure_restrict_Ioc_eq fun x hx y hy ↦
      jordanPosStieltjes_sub_eq_of_Icc_subset hab huv hau hvb hZ_cont hZ_bv hx hy,
    stieltjes_measure_restrict_Ioc_eq fun x hx y hy ↦
      jordanNegStieltjes_sub_eq_of_Icc_subset hab huv hau hvb hZ_cont hZ_bv hx hy]

/-- Continuity of the positive Jordan variation function `jordanPosStieltjes`. -/
lemma continuous_jordanPosStieltjes {Z : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hZ_cont : ContinuousOn Z (Icc a b)) (hZ_bv : BoundedVariationOn Z (Icc a b)) :
    Continuous (jordanPosStieltjes Z a b hab hZ_cont hZ_bv) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hc_var : ContinuousAt (variationOnFromTo (projIccExtend Z a b hab) univ a) x :=
    ((boundedVariationOn_projIccExtend hab hZ_bv).continuousAt_variationOnFromTo_iff a x).mpr
      (continuous_projIccExtend hab hZ_cont).continuousAt
  exact (hc_var.add ((continuous_projIccExtend hab hZ_cont).continuousAt.sub
    continuousAt_const)).div_const 2

/-- Continuity of the negative Jordan variation function `jordanNegStieltjes`. -/
lemma continuous_jordanNegStieltjes {Z : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hZ_cont : ContinuousOn Z (Icc a b)) (hZ_bv : BoundedVariationOn Z (Icc a b)) :
    Continuous (jordanNegStieltjes Z a b hab hZ_cont hZ_bv) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hc_var : ContinuousAt (variationOnFromTo (projIccExtend Z a b hab) univ a) x :=
    ((boundedVariationOn_projIccExtend hab hZ_bv).continuousAt_variationOnFromTo_iff a x).mpr
      (continuous_projIccExtend hab hZ_cont).continuousAt
  exact (hc_var.sub ((continuous_projIccExtend hab hZ_cont).continuousAt.sub
    continuousAt_const)).div_const 2

/-- Endpoint additivity `∫_u^w f dZ + ∫_w^v f dZ = ∫_u^v f dZ` for `u ≤ w ≤ v` in `[a, b]`. -/
theorem riemannStieltjesBVIntegral_add_adjacent {f Z : ℝ → ℝ} {a b u w v : ℝ}
    (hau : a ≤ u) (huw : u ≤ w) (hwv : w ≤ v) (hvb : v ≤ b)
    (hf : ContinuousOn f (Icc u v))
    (hZ_cont : ContinuousOn Z (Icc a b)) (hZ_bv : BoundedVariationOn Z (Icc a b)) :
    riemannStieltjesBVIntegral f Z u w + riemannStieltjesBVIntegral f Z w v =
      riemannStieltjesBVIntegral f Z u v := by
  have hab : a ≤ b := hau.trans (huw.trans (hwv.trans hvb))
  have huv : u ≤ v := huw.trans hwv
  let Vp := jordanPosStieltjes Z a b hab hZ_cont hZ_bv
  let Vn := jordanNegStieltjes Z a b hab hZ_cont hZ_bv
  have hint_V (V : StieltjesFunction ℝ) : IntegrableOn f (Ioc u v) V.measure :=
    (hf.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hsplit (V : StieltjesFunction ℝ) :
      (∫ s in Ioc u w, f s ∂V.measure) + (∫ s in Ioc w v, f s ∂V.measure) =
        ∫ s in Ioc u v, f s ∂V.measure := by
    rw [← setIntegral_union (disjoint_Ioc_st u w v) measurableSet_Ioc
      ((hint_V V).mono_set (Ioc_subset_Ioc le_rfl hwv))
      ((hint_V V).mono_set (Ioc_subset_Ioc huw le_rfl)), Ioc_union_Ioc_eq_Ioc huw hwv]
  rw [riemannStieltjesBVIntegral_eq_setIntegral_sub hab huw hau (hwv.trans hvb) hZ_cont hZ_bv,
    riemannStieltjesBVIntegral_eq_setIntegral_sub hab hwv (hau.trans huw) hvb hZ_cont hZ_bv,
    riemannStieltjesBVIntegral_eq_setIntegral_sub hab huv hau hvb hZ_cont hZ_bv]
  linarith [hsplit Vp, hsplit Vn]

/-- Constant-one evaluation `∫_a^b 1 dZ = Z b - Z a` for `a ≤ b`. -/
theorem riemannStieltjesBVIntegral_const_one {Z : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hZ_cont : ContinuousOn Z (Icc a b)) (hZ_bv : BoundedVariationOn Z (Icc a b)) :
    riemannStieltjesBVIntegral (fun _ ↦ 1) Z a b = Z b - Z a := by
  rw [riemannStieltjesBVIntegral, dite_eq_left hab, riemannStieltjesBVIntegralOn,
    dite_eq_left ⟨hZ_cont, hZ_bv⟩]
  simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real, StieltjesFunction.measure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ((jordanPosStieltjes Z a b hab hZ_cont hZ_bv).mono hab)),
    ENNReal.toReal_ofReal (sub_nonneg.mpr ((jordanNegStieltjes Z a b hab hZ_cont hZ_bv).mono hab))]
  exact jordanPosStieltjes_sub_jordanNegStieltjes hab hZ_cont hZ_bv
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)

/-- Variation-increment bound on `|∫_u^v f dZ|` for `[u, v] ⊆ [a, b]` when `|f| ≤ M` on `[u, v]`. -/
theorem abs_riemannStieltjesBVIntegral_le_variation {f Z : ℝ → ℝ} {a b u v M : ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    (hfM : ∀ r ∈ Icc u v, |f r| ≤ M)
    (hZ_cont : ContinuousOn Z (Icc a b)) (hZ_bv : BoundedVariationOn Z (Icc a b)) :
    |riemannStieltjesBVIntegral f Z u v| ≤
      M * ((jordanPosStieltjes Z a b (hau.trans (huv.trans hvb)) hZ_cont hZ_bv v -
          jordanPosStieltjes Z a b (hau.trans (huv.trans hvb)) hZ_cont hZ_bv u) +
        (jordanNegStieltjes Z a b (hau.trans (huv.trans hvb)) hZ_cont hZ_bv v -
          jordanNegStieltjes Z a b (hau.trans (huv.trans hvb)) hZ_cont hZ_bv u)) := by
  have hab : a ≤ b := hau.trans (huv.trans hvb)
  let Vp := jordanPosStieltjes Z a b hab hZ_cont hZ_bv
  let Vn := jordanNegStieltjes Z a b hab hZ_cont hZ_bv
  have hbnd (V : StieltjesFunction ℝ) :
      |∫ s in Ioc u v, f s ∂V.measure| ≤ M * (V v - V u) := by
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := M)
      (by simp [StieltjesFunction.measure_Ioc]) fun s hs ↦ ?_).trans ?_
    · rw [Real.norm_eq_abs]; exact hfM s (Ioc_subset_Icc_self hs)
    · rw [Measure.real, StieltjesFunction.measure_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (V.mono huv))]
  rw [riemannStieltjesBVIntegral_eq_setIntegral_sub hab huv hau hvb hZ_cont hZ_bv]
  have htri : |(∫ s in Ioc u v, f s ∂Vp.measure) - (∫ s in Ioc u v, f s ∂Vn.measure)| ≤
      |∫ s in Ioc u v, f s ∂Vp.measure| + |∫ s in Ioc u v, f s ∂Vn.measure| := by
    simpa [sub_eq_add_neg] using abs_add_le
      (∫ s in Ioc u v, f s ∂Vp.measure) (-(∫ s in Ioc u v, f s ∂Vn.measure))
  dsimp only [Vp, Vn] at hbnd htri ⊢
  linarith [hbnd Vp, hbnd Vn]

/-- Continuity and bounded variation on `[a, b]` of
`Z(r) = x₀ + ∫_a^r A(s) ds + ∫_a^r B(s) dF(s)` when `A, B, F` are continuous on `[a, b]` and `F`
has bounded variation on `[a, b]`. -/
theorem continuousOn_and_bv_integral_add_stieltjes {A B F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (x₀ : ℝ) (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (hF_cont : ContinuousOn F (Icc a b)) (hF_bv : BoundedVariationOn F (Icc a b)) :
    ContinuousOn (fun r ↦ x₀ + (∫ s in a..r, A s) + riemannStieltjesBVIntegral B F a r) (Icc a b) ∧
      BoundedVariationOn
        (fun r ↦ x₀ + (∫ s in a..r, A s) + riemannStieltjesBVIntegral B F a r) (Icc a b) := by
  let Z (r : ℝ) : ℝ := x₀ + (∫ s in a..r, A s) + riemannStieltjesBVIntegral B F a r
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  let MA : ℝ := max M1 0; let MB : ℝ := max M2 0
  have hMA : 0 ≤ MA := le_max_right M1 0; have hMB : 0 ≤ MB := le_max_right M2 0
  let Vp := jordanPosStieltjes F a b hab hF_cont hF_bv
  let Vn := jordanNegStieltjes F a b hab hF_cont hF_bv
  have hinc : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      |Z v - Z u| ≤ MA * (v - u) + MB * ((Vp v - Vp u) + (Vn v - Vn u)) := by
    intro u v hu hv huv
    have hadj_A : (∫ s in a..u, A s) + (∫ s in u..v, A s) = ∫ s in a..v, A s :=
      intervalIntegral.integral_add_adjacent_intervals
        ((uIcc_of_le hu.1 ▸ hA.mono (Icc_subset_Icc le_rfl hu.2)).intervalIntegrable)
        ((uIcc_of_le huv ▸ hA.mono (Icc_subset_Icc hu.1 hv.2)).intervalIntegrable)
    have hadj_B := riemannStieltjesBVIntegral_add_adjacent (a := a) (b := b) le_rfl hu.1 huv hv.2
      (hB.mono (Icc_subset_Icc le_rfl hv.2)) hF_cont hF_bv
    have hdiff : Z v - Z u = (∫ s in u..v, A s) + riemannStieltjesBVIntegral B F u v := by
      linarith
    have hbA : |∫ s in u..v, A s| ≤ MA * (v - u) := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := MA) fun s hs ↦ ?_).trans ?_
      · rw [uIoc_of_le huv] at hs
        rw [Real.norm_eq_abs]
        exact ((Real.norm_eq_abs _).symm.trans_le
          (hM1 s ⟨hu.1.trans hs.1.le, hs.2.trans hv.2⟩)).trans (le_max_left _ _)
      · simp [abs_of_nonneg (sub_nonneg.mpr huv)]
    have hbB := abs_riemannStieltjesBVIntegral_le_variation (M := MB) hu.1 huv hv.2
      (fun s hs ↦ ((Real.norm_eq_abs _).symm.trans_le
        (hM2 s ⟨hu.1.trans hs.1, hs.2.trans hv.2⟩)).trans (le_max_left _ _))
      hF_cont hF_bv
    rw [hdiff]; exact (abs_add_le _ _).trans (add_le_add hbA hbB)
  have hcont : ContinuousOn Z (Icc a b) := by
    let Φ (x : ℝ) : ℝ := MA * x + MB * (Vp x + Vn x)
    have hΦ_cont : Continuous Φ :=
      (continuous_const.mul continuous_id).add (continuous_const.mul
        ((continuous_jordanPosStieltjes hab hF_cont hF_bv).add
          (continuous_jordanNegStieltjes hab hF_cont hF_bv)))
    rw [Metric.continuousOn_iff]; intro x hx ε hε
    obtain ⟨δ, hδ, hΦ_δ⟩ := Metric.continuousAt_iff.mp (hΦ_cont.continuousAt (x := x)) ε hε
    refine ⟨δ, hδ, fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    rcases le_total x y with hle | hge
    · refine (hinc hx hy hle).trans_lt ?_
      have h1 := hΦ_δ (by rwa [Real.dist_eq])
      rw [Real.dist_eq] at h1
      have hnonneg : 0 ≤ Φ y - Φ x := by
        dsimp only [Φ]
        have := Vp.mono hle; have := Vn.mono hle; nlinarith
      rw [abs_of_nonneg hnonneg] at h1
      dsimp only [Φ] at h1; linarith
    · rw [abs_sub_comm]
      refine (hinc hy hx hge).trans_lt ?_
      have h1 := hΦ_δ (by rwa [Real.dist_eq])
      rw [Real.dist_eq, abs_sub_comm] at h1
      have hnonneg : 0 ≤ Φ x - Φ y := by
        dsimp only [Φ]
        have := Vp.mono hge; have := Vn.mono hge; nlinarith
      rw [abs_of_nonneg hnonneg] at h1
      dsimp only [Φ] at h1; linarith
  have hbv : BoundedVariationOn Z (Icc a b) := by
    refine ne_top_of_le_ne_top
      (b := ENNReal.ofReal (MA * (b - a) + MB * ((Vp b - Vp a) + (Vn b - Vn a))))
      ENNReal.ofReal_ne_top (iSup_le ?_)
    rintro ⟨n, u, hu, hmem⟩
    calc
      ∑ i ∈ Finset.range n, edist (Z (u (i + 1))) (Z (u i))
        ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal
            (MA * (u (i + 1) - u i) +
              MB * ((Vp (u (i + 1)) - Vp (u i)) + (Vn (u (i + 1)) - Vn (u i)))) := by
          refine sum_le_sum fun i _ ↦ ?_
          rw [edist_dist, Real.dist_eq]
          exact ENNReal.ofReal_le_ofReal (hinc (hmem i) (hmem (i + 1)) (hu (Nat.le_succ i)))
      _ = ENNReal.ofReal (∑ i ∈ Finset.range n,
            (MA * (u (i + 1) - u i) +
              MB * ((Vp (u (i + 1)) - Vp (u i)) + (Vn (u (i + 1)) - Vn (u i))))) := by
          symm; refine ENNReal.ofReal_sum_of_nonneg fun i _ ↦ ?_
          have h1 := sub_nonneg.mpr (hu (Nat.le_succ i))
          have h2 := sub_nonneg.mpr (Vp.mono (hu (Nat.le_succ i)))
          have h3 := sub_nonneg.mpr (Vn.mono (hu (Nat.le_succ i)))
          positivity
      _ = ENNReal.ofReal (MA * (u n - u 0) +
            MB * ((Vp (u n) - Vp (u 0)) + (Vn (u n) - Vn (u 0)))) := by
          congr 1
          rw [sum_add_distrib, ← mul_sum, Finset.sum_range_sub (fun i ↦ u i),
            ← mul_sum, sum_add_distrib, Finset.sum_range_sub (fun i ↦ Vp (u i)),
            Finset.sum_range_sub (fun i ↦ Vn (u i))]
      _ ≤ ENNReal.ofReal (MA * (b - a) + MB * ((Vp b - Vp a) + (Vn b - Vn a))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : u n - u 0 ≤ b - a := by linarith [(hmem n).2, (hmem 0).1]
          have h2 : Vp (u n) - Vp (u 0) ≤ Vp b - Vp a :=
            sub_le_sub (Vp.mono (hmem n).2) (Vp.mono (hmem 0).1)
          have h3 : Vn (u n) - Vn (u 0) ≤ Vn b - Vn a :=
            sub_le_sub (Vn.mono (hmem n).2) (Vn.mono (hmem 0).1)
          nlinarith
  exact ⟨hcont, hbv⟩

/-- **Substitution / chain rule for Riemann--Stieltjes integrals**: if
`Z(r) = x₀ + ∫_a^r A(s) ds + ∫_a^r B(s) dF(s)` on `[a, b]` (`a ≤ u ≤ v ≤ b`) with `A, B, F`
continuous and `F` of bounded variation on `[a, b]`, and `H` is continuous on `[u, v]`, then
`∫_u^v H(r) dZ(r) = ∫_u^v H(r) A(r) dr + ∫_u^v H(r) B(r) dF(r)`. -/
theorem riemannStieltjesBVIntegral_chain_integral_add {A B F H Z : ℝ → ℝ} {a b u v : ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (x₀ : ℝ)
    (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (hF_cont : ContinuousOn F (Icc a b)) (hF_bv : BoundedVariationOn F (Icc a b))
    (hH : ContinuousOn H (Icc u v))
    (hZ : ∀ r ∈ Icc a b, Z r = x₀ + (∫ s in a..r, A s) + riemannStieltjesBVIntegral B F a r) :
    riemannStieltjesBVIntegral H Z u v =
      (∫ r in u..v, H r * A r) + riemannStieltjesBVIntegral (fun r ↦ H r * B r) F u v := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  have hab : a ≤ b := hau.trans (huv.trans hvb)
  have hsub_uv : Icc u v ⊆ Icc a b := Icc_subset_Icc hau hvb
  obtain ⟨hZ0_cont, hZ0_bv⟩ := continuousOn_and_bv_integral_add_stieltjes hab x₀ hA hB hF_cont hF_bv
  have hZ_cont : ContinuousOn Z (Icc u v) :=
    (hZ0_cont.mono hsub_uv).congr fun r hr ↦ hZ r (hsub_uv hr)
  have hZ_bv : BoundedVariationOn Z (Icc u v) := by
    refine ne_top_of_le_ne_top (hZ0_bv.mono hsub_uv) ?_
    rw [eVariationOn.congr fun r hr ↦ (hZ r (hsub_uv hr)).symm]
  let Vp := jordanPosStieltjes F a b hab hF_cont hF_bv
  let Vn := jordanNegStieltjes F a b hab hF_cont hF_bv
  obtain ⟨MH, hMH⟩ := isCompact_Icc.exists_bound_of_continuousOn hH
  let M0 : ℝ := max MH 0
  have hM0 : 0 ≤ M0 := le_max_right MH 0
  have h1 := tendsto_riemannStieltjesBVIntegral_of_continuousOn huv hH hZ_cont hZ_bv
    (uniformGridIcc_mono huv) (uniformGridIcc_zero u v) (uniformGridIcc_last u v)
    (fun m i ↦ (uniformGridIcc_step u v m i).le) (tendsto_uniformGridIcc_mesh u v)
  have h2_A : Tendsto (fun m : ℕ ↦
      ∑ i : Fin (m + 1),
        (H (uniformGridIcc u v m i.castSucc) * A (uniformGridIcc u v m i.castSucc)) *
        (uniformGridIcc u v m i.succ - uniformGridIcc u v m i.castSucc)) atTop
      (𝓝 (∫ r in u..v, H r * A r)) := by
    rw [intervalIntegral.integral_of_le huv, Real.volume_eq_stieltjes_id]
    simpa only [StieltjesFunction.id_apply, id_eq, Pi.mul_apply] using
      tendsto_leftStieltjesSum_of_continuousOn (V := StieltjesFunction.id) huv
        (hH.mul (hA.mono hsub_uv))
        (uniformGridIcc_mono huv) (uniformGridIcc_zero u v) (uniformGridIcc_last u v)
        (fun m i ↦ (uniformGridIcc_step u v m i).le) (tendsto_uniformGridIcc_mesh u v)
  have h2_B := tendsto_riemannStieltjesBVIntegral_of_continuousOn huv
    (hH.mul (hB.mono hsub_uv)) (hF_cont.mono hsub_uv) (hF_bv.mono hsub_uv)
    (uniformGridIcc_mono huv) (uniformGridIcc_zero u v) (uniformGridIcc_last u v)
    (fun m i ↦ (uniformGridIcc_step u v m i).le) (tendsto_uniformGridIcc_mesh u v)
  have hdiff_A : Tendsto (fun m : ℕ ↦
      (∑ i : Fin (m + 1), H (uniformGridIcc u v m i.castSucc) *
        ∫ s in (uniformGridIcc u v m i.castSucc)..(uniformGridIcc u v m i.succ), A s) -
      (∑ i : Fin (m + 1),
        (H (uniformGridIcc u v m i.castSucc) * A (uniformGridIcc u v m i.castSucc)) *
        (uniformGridIcc u v m i.succ - uniformGridIcc u v m i.castSucc))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuousOn_iff_le.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (hA.mono hsub_uv))
      (ε / (2 * (M0 + 1) * (v - u + 1))) (div_pos hε (by positivity))
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((v - u) / η)
    filter_upwards [eventually_ge_atTop m₀] with m hm
    have hstep_le : (v - u) / ((m + 1 : ℕ) : ℝ) ≤ η := by
      rw [div_le_iff₀ (by positivity)]
      have hm_gt : (v - u) / η < ((m + 1 : ℕ) : ℝ) :=
        hm₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hm)
      linarith [(div_lt_iff₀ hη).mp hm_gt]
    rw [Real.dist_eq, sub_zero, ← sum_sub_distrib]
    calc
      |∑ i : Fin (m + 1), (H (uniformGridIcc u v m i.castSucc) *
          (∫ s in (uniformGridIcc u v m i.castSucc)..(uniformGridIcc u v m i.succ), A s) -
          (H (uniformGridIcc u v m i.castSucc) * A (uniformGridIcc u v m i.castSucc)) *
            (uniformGridIcc u v m i.succ - uniformGridIcc u v m i.castSucc))|
        ≤ ∑ i : Fin (m + 1), M0 * (ε / (2 * (M0 + 1) * (v - u + 1))) *
            (uniformGridIcc u v m i.succ - uniformGridIcc u v m i.castSucc) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
          have hle_i := uniformGridIcc_mono huv m (Fin.castSucc_le_succ i)
          have hconst : A (uniformGridIcc u v m i.castSucc) *
              (uniformGridIcc u v m i.succ - uniformGridIcc u v m i.castSucc) =
              ∫ _ in (uniformGridIcc u v m i.castSucc)..(uniformGridIcc u v m i.succ),
                A (uniformGridIcc u v m i.castSucc) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
          have hsub_i : (∫ s in (uniformGridIcc u v m i.castSucc)..(uniformGridIcc u v m i.succ),
              A s) - A (uniformGridIcc u v m i.castSucc) *
              (uniformGridIcc u v m i.succ - uniformGridIcc u v m i.castSucc) =
              ∫ s in (uniformGridIcc u v m i.castSucc)..(uniformGridIcc u v m i.succ),
                (A s - A (uniformGridIcc u v m i.castSucc)) := by
            rw [hconst, ← intervalIntegral.integral_sub
              ((uIcc_of_le hle_i ▸ hA.mono (Icc_subset_Icc
                (hau.trans (uniformGridIcc_mem huv m i.castSucc).1)
                ((uniformGridIcc_mem huv m i.succ).2.trans hvb))).intervalIntegrable)
              intervalIntegrable_const]
          rw [show H (uniformGridIcc u v m i.castSucc) *
              (∫ s in (uniformGridIcc u v m i.castSucc)..(uniformGridIcc u v m i.succ), A s) -
              (H (uniformGridIcc u v m i.castSucc) * A (uniformGridIcc u v m i.castSucc)) *
                (uniformGridIcc u v m i.succ - uniformGridIcc u v m i.castSucc) =
              H (uniformGridIcc u v m i.castSucc) *
                ((∫ s in (uniformGridIcc u v m i.castSucc)..(uniformGridIcc u v m i.succ), A s) -
                  A (uniformGridIcc u v m i.castSucc) *
                    (uniformGridIcc u v m i.succ - uniformGridIcc u v m i.castSucc)) by ring,
            hsub_i, abs_mul, mul_assoc]
          refine mul_le_mul
            ((by simpa [Real.norm_eq_abs] using hMH _ (uniformGridIcc_mem huv m i.castSucc) :
              |H (uniformGridIcc u v m i.castSucc)| ≤ MH).trans (le_max_left _ _))
            ?_ (abs_nonneg _) hM0
          rw [← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const
            (C := ε / (2 * (M0 + 1) * (v - u + 1))) fun s hs ↦ ?_).trans ?_
          · rw [uIoc_of_le hle_i] at hs
            have hs_mem : s ∈ Icc u v :=
              ⟨(uniformGridIcc_mem huv m i.castSucc).1.trans hs.1.le,
               hs.2.trans (uniformGridIcc_mem huv m i.succ).2⟩
            have hdist : dist s (uniformGridIcc u v m i.castSucc) ≤ η := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
              exact (sub_le_sub_right hs.2 _).trans
                ((uniformGridIcc_step u v m i).le.trans hstep_le)
            simpa [Real.norm_eq_abs, Real.dist_eq] using
              hosc s hs_mem _ (uniformGridIcc_mem huv m i.castSucc) hdist
          · simp [abs_of_nonneg (sub_nonneg.mpr hle_i)]
      _ = M0 * (ε / (2 * (M0 + 1) * (v - u + 1))) * (v - u) := by
          rw [← mul_sum]; congr 1
          simpa [uniformGridIcc_zero, uniformGridIcc_last] using
            Fin.sum_univ_succ_sub_castSucc (uniformGridIcc u v m)
      _ ≤ (M0 + 1) * (ε / (2 * (M0 + 1) * (v - u + 1))) * (v - u + 1) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right zero_le_one) (div_nonneg hε.le (by positivity)))
            (le_add_of_nonneg_right zero_le_one) (sub_nonneg.mpr huv) (by positivity)
      _ < ε := by
          have : (M0 + 1) * (ε / (2 * (M0 + 1) * (v - u + 1))) * (v - u + 1) = ε / 2 := by
            field_simp
          rw [this]; exact half_lt_self hε
  let L_V : ℝ := (Vp v - Vp u) + (Vn v - Vn u) + 1
  have hLV_pos : 0 < L_V := by
    dsimp only [L_V]; linarith [Vp.mono huv, Vn.mono huv]
  have hdiff_B : Tendsto (fun m : ℕ ↦
      (∑ i : Fin (m + 1), H (uniformGridIcc u v m i.castSucc) *
        riemannStieltjesBVIntegral B F
          (uniformGridIcc u v m i.castSucc) (uniformGridIcc u v m i.succ)) -
      (∑ i : Fin (m + 1),
        (H (uniformGridIcc u v m i.castSucc) * B (uniformGridIcc u v m i.castSucc)) *
        (F (uniformGridIcc u v m i.succ) - F (uniformGridIcc u v m i.castSucc)))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuousOn_iff_le.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (hB.mono hsub_uv))
      (ε / (2 * (M0 + 1) * L_V)) (div_pos hε (by positivity))
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((v - u) / η)
    filter_upwards [eventually_ge_atTop m₀] with m hm
    have hstep_le : (v - u) / ((m + 1 : ℕ) : ℝ) ≤ η := by
      rw [div_le_iff₀ (by positivity)]
      have hm_gt : (v - u) / η < ((m + 1 : ℕ) : ℝ) :=
        hm₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hm)
      linarith [(div_lt_iff₀ hη).mp hm_gt]
    rw [Real.dist_eq, sub_zero, ← sum_sub_distrib]
    calc
      |∑ i : Fin (m + 1), (H (uniformGridIcc u v m i.castSucc) *
          riemannStieltjesBVIntegral B F
            (uniformGridIcc u v m i.castSucc) (uniformGridIcc u v m i.succ) -
          (H (uniformGridIcc u v m i.castSucc) * B (uniformGridIcc u v m i.castSucc)) *
            (F (uniformGridIcc u v m i.succ) - F (uniformGridIcc u v m i.castSucc)))|
        ≤ ∑ i : Fin (m + 1), M0 * (ε / (2 * (M0 + 1) * L_V)) *
            ((Vp (uniformGridIcc u v m i.succ) - Vp (uniformGridIcc u v m i.castSucc)) +
              (Vn (uniformGridIcc u v m i.succ) - Vn (uniformGridIcc u v m i.castSucc))) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
          have hle_i := uniformGridIcc_mono huv m (Fin.castSucc_le_succ i)
          have hmem0 := uniformGridIcc_mem huv m i.castSucc
          have hmem1 := uniformGridIcc_mem huv m i.succ
          have hsub_i : riemannStieltjesBVIntegral B F
              (uniformGridIcc u v m i.castSucc) (uniformGridIcc u v m i.succ) -
              B (uniformGridIcc u v m i.castSucc) *
                (F (uniformGridIcc u v m i.succ) - F (uniformGridIcc u v m i.castSucc)) =
              riemannStieltjesBVIntegral
                (fun s ↦ B s - B (uniformGridIcc u v m i.castSucc)) F
                (uniformGridIcc u v m i.castSucc) (uniformGridIcc u v m i.succ) := by
            have h1_i := riemannStieltjesBVIntegral_const_one hle_i
              (hF_cont.mono (Icc_subset_Icc (hau.trans hmem0.1) (hmem1.2.trans hvb)))
              (hF_bv.mono (Icc_subset_Icc (hau.trans hmem0.1) (hmem1.2.trans hvb)))
            rw [riemannStieltjesBVIntegral_eq_setIntegral_sub hab hle_i
              (hau.trans hmem0.1) (hmem1.2.trans hvb) hF_cont hF_bv,
              riemannStieltjesBVIntegral_eq_setIntegral_sub hab hle_i
              (hau.trans hmem0.1) (hmem1.2.trans hvb) hF_cont hF_bv,
              ← h1_i, riemannStieltjesBVIntegral_eq_setIntegral_sub hab hle_i
              (hau.trans hmem0.1) (hmem1.2.trans hvb) hF_cont hF_bv]
            have hBi : ContinuousOn B (Icc (uniformGridIcc u v m i.castSucc)
                (uniformGridIcc u v m i.succ)) :=
              hB.mono (Icc_subset_Icc (hau.trans hmem0.1) (hmem1.2.trans hvb))
            have hint1 (V : StieltjesFunction ℝ) : IntegrableOn B
                (Ioc (uniformGridIcc u v m i.castSucc) (uniformGridIcc u v m i.succ)) V.measure :=
              (hBi.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
            have hint2 (V : StieltjesFunction ℝ) :
                IntegrableOn (fun _ ↦ B (uniformGridIcc u v m i.castSucc))
                (Ioc (uniformGridIcc u v m i.castSucc) (uniformGridIcc u v m i.succ)) V.measure :=
              integrableOn_const (hs := by simp [StieltjesFunction.measure_Ioc])
            rw [mul_sub, ← integral_const_mul, ← integral_const_mul, sub_sub_sub_comm]
            simp only [mul_one]
            rw [← integral_sub (hint1 _) (hint2 _), ← integral_sub (hint1 _) (hint2 _)]
          rw [show H (uniformGridIcc u v m i.castSucc) *
              riemannStieltjesBVIntegral B F
                (uniformGridIcc u v m i.castSucc) (uniformGridIcc u v m i.succ) -
              (H (uniformGridIcc u v m i.castSucc) * B (uniformGridIcc u v m i.castSucc)) *
                (F (uniformGridIcc u v m i.succ) - F (uniformGridIcc u v m i.castSucc)) =
              H (uniformGridIcc u v m i.castSucc) *
                (riemannStieltjesBVIntegral B F
                  (uniformGridIcc u v m i.castSucc) (uniformGridIcc u v m i.succ) -
                  B (uniformGridIcc u v m i.castSucc) *
                    (F (uniformGridIcc u v m i.succ) -
                      F (uniformGridIcc u v m i.castSucc))) by ring,
            hsub_i, abs_mul, mul_assoc]
          refine mul_le_mul
            ((by simpa [Real.norm_eq_abs] using hMH _ hmem0 :
              |H (uniformGridIcc u v m i.castSucc)| ≤ MH).trans (le_max_left _ _))
            ?_ (abs_nonneg _) hM0
          refine (abs_riemannStieltjesBVIntegral_le_variation (hau.trans hmem0.1) hle_i
            (hmem1.2.trans hvb) (fun s hs ↦ ?_) hF_cont hF_bv).trans_eq rfl
          have hs_mem : s ∈ Icc u v := ⟨hmem0.1.trans hs.1, hs.2.trans hmem1.2⟩
          have hdist : dist s (uniformGridIcc u v m i.castSucc) ≤ η := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
            exact (sub_le_sub_right hs.2 _).trans ((uniformGridIcc_step u v m i).le.trans hstep_le)
          simpa [Real.dist_eq] using hosc s hs_mem _ hmem0 hdist
      _ = M0 * (ε / (2 * (M0 + 1) * L_V)) * ((Vp v - Vp u) + (Vn v - Vn u)) := by
          rw [← mul_sum]; congr 1
          simp_rw [sum_add_distrib]
          rw [Fin.sum_univ_succ_sub_castSucc (fun j ↦ Vp (uniformGridIcc u v m j)),
            Fin.sum_univ_succ_sub_castSucc (fun j ↦ Vn (uniformGridIcc u v m j)),
            uniformGridIcc_zero, uniformGridIcc_last]
      _ ≤ (M0 + 1) * (ε / (2 * (M0 + 1) * L_V)) * L_V := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right zero_le_one) (div_nonneg hε.le (by positivity)))
            (by dsimp only [L_V]; linarith)
            (add_nonneg (sub_nonneg.mpr (Vp.mono huv)) (sub_nonneg.mpr (Vn.mono huv)))
            (by positivity)
      _ < ε := by
          have : (M0 + 1) * (ε / (2 * (M0 + 1) * L_V)) * L_V = ε / 2 := by field_simp
          rw [this]; exact half_lt_self hε
  have hsum_eq : ∀ m : ℕ,
      (∑ i : Fin (m + 1), H (uniformGridIcc u v m i.castSucc) *
        (Z (uniformGridIcc u v m i.succ) - Z (uniformGridIcc u v m i.castSucc))) =
      (∑ i : Fin (m + 1), H (uniformGridIcc u v m i.castSucc) *
        ∫ s in (uniformGridIcc u v m i.castSucc)..(uniformGridIcc u v m i.succ), A s) +
      (∑ i : Fin (m + 1), H (uniformGridIcc u v m i.castSucc) *
        riemannStieltjesBVIntegral B F
          (uniformGridIcc u v m i.castSucc) (uniformGridIcc u v m i.succ)) := by
    intro m; rw [← sum_add_distrib]; refine sum_congr rfl fun i _ ↦ ?_
    have hle_i := uniformGridIcc_mono huv m (Fin.castSucc_le_succ i)
    have hmem0 := uniformGridIcc_mem huv m i.castSucc
    have hmem1 := uniformGridIcc_mem huv m i.succ
    have hadj_A : (∫ s in a..(uniformGridIcc u v m i.castSucc), A s) +
        (∫ s in (uniformGridIcc u v m i.castSucc)..(uniformGridIcc u v m i.succ), A s) =
        ∫ s in a..(uniformGridIcc u v m i.succ), A s :=
      intervalIntegral.integral_add_adjacent_intervals
        ((uIcc_of_le (hau.trans hmem0.1) ▸ hA.mono
          (Icc_subset_Icc le_rfl (hmem0.2.trans hvb))).intervalIntegrable)
        ((uIcc_of_le hle_i ▸ hA.mono
          (Icc_subset_Icc (hau.trans hmem0.1) (hmem1.2.trans hvb))).intervalIntegrable)
    have hadj_B := riemannStieltjesBVIntegral_add_adjacent (a := a) (b := b)
      le_rfl (hau.trans hmem0.1) hle_i (hmem1.2.trans hvb)
      (hB.mono (Icc_subset_Icc le_rfl (hmem1.2.trans hvb))) hF_cont hF_bv
    have hz1 := hZ _ (hsub_uv hmem1); have hz0 := hZ _ (hsub_uv hmem0)
    have hdz : Z (uniformGridIcc u v m i.succ) - Z (uniformGridIcc u v m i.castSucc) =
        (∫ s in (uniformGridIcc u v m i.castSucc)..(uniformGridIcc u v m i.succ), A s) +
          riemannStieltjesBVIntegral B F
            (uniformGridIcc u v m i.castSucc) (uniformGridIcc u v m i.succ) := by
      linarith
    rw [hdz, mul_add]
  have h1' : Tendsto (fun m : ℕ ↦
      ∑ i : Fin (m + 1), H (uniformGridIcc u v m i.castSucc) *
        (Z (uniformGridIcc u v m i.succ) - Z (uniformGridIcc u v m i.castSucc))) atTop
      (𝓝 ((∫ r in u..v, H r * A r) + riemannStieltjesBVIntegral (fun r ↦ H r * B r) F u v)) := by
    simp_rw [hsum_eq]
    have hA_lim := (hdiff_A.add h2_A).congr fun m ↦ sub_add_cancel _ _
    have hB_lim := (hdiff_B.add h2_B).congr fun m ↦ sub_add_cancel _ _
    exact ((hA_lim.add hB_lim).trans_eq (by simp [Pi.mul_def]))
  exact tendsto_nhds_unique h1 h1'

end RiemannStieltjes

end Papers.arxiv_2101_03250
