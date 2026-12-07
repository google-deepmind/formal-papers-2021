module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria-Florina Balcan, Siddharth Prasad,
   Tuomas Sandholm, Ellen Vitercik, "Improved Sample Complexity Bounds for Branch-and-Cut",
   arXiv:2111.11207 (v2), https://arxiv.org/abs/2111.11207. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.PiecewisePseudoDim

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Probability.EmpiricalProcess.EmpiricalLpCovering
import PaperLib.Probability.EmpiricalProcess.RademacherGeneralization

/-!
# Empirical-$L^2$ Dudley Chaining Generalization Bounds

Distribution-free uniform generalization error bounds via Pollard–Haussler empirical-$L^2$
covering and Dudley entropy integration (`arxiv.tex`, Section 2.2 line 118 and Section 3 line 166),
achieving $\varepsilon_{\mathcal{F}}(N, \delta) = O\bigl(H \sqrt{(\mathrm{Pdim}(\mathcal{F}) +
\log(1/\delta)) / N}\bigr)$ without extraneous $\log(H/\varepsilon)$ or $\log(N/\mathrm{Pdim})$
factors.

## Main declarations

- `measurable_empiricalSupDiscrepancy_of_pointwiseDense`: Borel measurability of
  `empiricalSupDiscrepancy P ℱ` for bounded measurable pointwise-separable classes.
- `measureReal_empiricalSupDiscrepancy_chaining_rate_le` and
  `measureReal_empiricalSupDiscrepancy_le_chaining_rate_ge`: finite-sample tail and
  high-probability generalization bounds at rate $322 H \sqrt{(d_p + \log(1/\delta)) / N}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_11207

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-- Borel measurability of `empiricalSupDiscrepancy P ℱ` for any bounded measurable
pointwise-separable function class `ℱ`. -/
theorem measurable_empiricalSupDiscrepancy_of_pointwiseDense {Q : Type*} [MeasurableSpace Q]
    (P : Measure Q) [IsProbabilityMeasure P] {ℱ : Set (Q → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {H : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ q : Q, |f q| ≤ H) {N : ℕ} :
    Measurable (empiricalSupDiscrepancy P ℱ : (Fin N → Q) → ℝ) := by
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  have heq : (empiricalSupDiscrepancy P ℱ : (Fin N → Q) → ℝ) = empiricalSupDiscrepancy P ℱ₀ :=
    funext (empiricalSupDiscrepancy_eq_of_pointwiseDense P hsub hmeas hbdd hlim)
  rw [heq]
  exact measurable_empiricalSupDiscrepancy P hcnt fun f hf ↦ hmeas f (hsub hf)

private lemma one_sub_le_measureReal_of_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Measurable g) {r δ : ℝ}
    (h : μ.real {ω | r ≤ g ω} ≤ δ) :
    1 - δ ≤ μ.real {ω | g ω ≤ r} := by
  have hcompl : μ.real ({ω | r ≤ g ω}ᶜ) = 1 - μ.real {ω | r ≤ g ω} := by
    rw [measureReal_compl (measurableSet_le measurable_const hg), probReal_univ]
  have hsub : ({ω | r ≤ g ω}ᶜ : Set Ω) ⊆ {ω | g ω ≤ r} := fun ω hω ↦ by
    change g ω ≤ r
    exact le_of_lt (not_le.mp hω)
  linarith [measureReal_mono (μ := μ) hsub]

private lemma empiricalL2Dist_eq_empLpDist_two {α : Type*} {n : ℕ} (hn : 0 < n) (x : Fin n → α)
    (f g : α → ℝ) :
    empiricalL2Dist x f g = empLpDist 2 x f g := by
  rw [empiricalL2Dist_def, empLpDist_of_ne_zero hn.ne', empiricalExpectation_def, Fintype.card_fin]
  have hsum : ∑ i : Fin n, (f (x i) - g (x i)) ^ 2 =
      ∑ i : Fin n, |f (x i) - g (x i)| ^ (2 : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    norm_cast
    exact (sq_abs _).symm
  rw [hsum, Real.sqrt_eq_rpow]
  norm_num

private lemma coveringNumber_toEmpiricalL2_insert_zero_le {α : Type*} {n : ℕ} (hn : 0 < n)
    (x : Fin n → α) {ℱ : Set (α → ℝ)} {H β : ℝ} (hH : 0 < H)
    (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ H) {V : ℕ} (hpdim : HasPseudoDimLe ℱ V)
    (hβ0 : 0 < β) (hβH : β ≤ H) :
    ((Metric.coveringNumber (Real.toNNReal β)
      (toEmpiricalL2 x '' insert (0 : α → ℝ) ℱ)).toNat : ℝ) ≤
      9 * (96 * (H / β) ^ 2) ^ (2 * max V 1) := by
  classical
  have hcov := hpdim.empLpCoveringNumber_le hH hbdd (by norm_num : (1 : ℝ) ≤ 2)
    (half_pos hβ0) (by linarith) x
  obtain ⟨C, hC_cov, _, hC_card⟩ :=
    exists_isEmpLpCover_bdd_of_ne_top hcov.1 (by norm_num : (0 : ℝ) < 2) hH.le hbdd
  let P : Finset (α → ℝ) := C.filter (fun c ↦ ∃ f ∈ ℱ, empLpDist 2 x f c < β / 2)
  let rep : (α → ℝ) → (α → ℝ) := fun c ↦
    if hc : ∃ f ∈ ℱ, empLpDist 2 x f c < β / 2 then Classical.choose hc else 0
  have hrep_spec : ∀ c ∈ P, rep c ∈ ℱ ∧ empLpDist 2 x (rep c) c < β / 2 := fun c hcP ↦ by
    have hc : ∃ f ∈ ℱ, empLpDist 2 x f c < β / 2 := (Finset.mem_filter.mp hcP).2
    simpa [rep, hc] using Classical.choose_spec hc
  let M : Finset (EmpiricalL2 x) :=
    insert (toEmpiricalL2 x 0) (P.image (fun c ↦ toEmpiricalL2 x (rep c)))
  have hM_sub : (M : Set (EmpiricalL2 x)) ⊆ toEmpiricalL2 x '' insert (0 : α → ℝ) ℱ := by
    intro u hu
    simp only [M, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
      Set.mem_image, Finset.mem_coe] at hu
    rcases hu with rfl | ⟨c, hcP, rfl⟩
    · exact Set.mem_image_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_image_of_mem _ (Set.mem_insert_of_mem _ (hrep_spec c hcP).1)
  have hM_cov : Metric.IsCover (Real.toNNReal β) (toEmpiricalL2 x '' insert (0 : α → ℝ) ℱ)
      (M : Set (EmpiricalL2 x)) := by
    refine Metric.isCover_iff_subset_iUnion_closedBall.mpr ?_
    rintro _ ⟨f, hf, rfl⟩
    rcases Set.mem_insert_iff.mp hf with rfl | hfF
    · refine Set.mem_iUnion₂.mpr ⟨toEmpiricalL2 x 0, Finset.mem_coe.mpr (by simp [M]), ?_⟩
      simp
    · obtain ⟨c, hcC, hfc⟩ := hC_cov f hfF
      have hcP : c ∈ P := Finset.mem_filter.mpr ⟨hcC, f, hfF, hfc⟩
      refine Set.mem_iUnion₂.mpr ⟨toEmpiricalL2 x (rep c),
        Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hcP)), ?_⟩
      rw [Metric.mem_closedBall, dist_toEmpiricalL2, Real.coe_toNNReal β hβ0.le]
      have h1 : empiricalL2Dist x f c < β / 2 := by
        simpa [empiricalL2Dist_eq_empLpDist_two hn] using hfc
      have h2 : empiricalL2Dist x c (rep c) < β / 2 := by
        rw [empiricalL2Dist_comm, empiricalL2Dist_eq_empLpDist_two hn]
        exact (hrep_spec c hcP).2
      exact ((empiricalL2Dist_triangle x f c (rep c)).trans_lt (add_lt_add h1 h2)).le.trans_eq
        (add_halves β)
  have hcov_card : (Metric.coveringNumber (Real.toNNReal β)
      (toEmpiricalL2 x '' insert (0 : α → ℝ) ℱ)).toNat ≤ M.card :=
    ENat.toNat_le_of_le_natCast
      ((Metric.IsCover.coveringNumber_le_encard hM_sub hM_cov).trans (by
        rw [Set.encard_coe_eq_coe_finsetCard]))
  have hM_card : M.card ≤ 1 + (empLpCoveringNumber 2 (β / 2) ℱ x).toNat := by
    have h1 : M.card ≤ (P.image (fun c ↦ toEmpiricalL2 x (rep c))).card + 1 :=
      Finset.card_insert_le _ _
    have h2 : (P.image (fun c ↦ toEmpiricalL2 x (rep c))).card ≤ P.card := Finset.card_image_le
    have h3 : P.card ≤ C.card := Finset.card_filter_le _ _
    omega
  have hratio_eq : 6 * (2 * H / (β / 2)) ^ (2 : ℝ) = 96 * (H / β) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [hβ0.ne']
    ring
  have hHβ : 1 ≤ H / β := (one_le_div hβ0).mpr hβH
  have hbase1 : 1 ≤ 96 * (H / β) ^ 2 := by nlinarith
  have hpow1 : (1 : ℝ) ≤ (96 * (H / β) ^ 2) ^ (2 * max V 1) := one_le_pow₀ hbase1
  have hcast : ((Metric.coveringNumber (Real.toNNReal β)
      (toEmpiricalL2 x '' insert (0 : α → ℝ) ℱ)).toNat : ℝ) ≤
      1 + ((empLpCoveringNumber 2 (β / 2) ℱ x).toNat : ℝ) := by
    exact_mod_cast hcov_card.trans hM_card
  have hcov2 := hcov.2
  rw [hratio_eq] at hcov2
  linarith

private lemma empiricalRademacherComplexity_insert_zero_le {α : Type*} {n : ℕ} (hn : 0 < n)
    (x : Fin n → α) {ℱ : Set (α → ℝ)} {H : ℝ} (hH : 0 < H)
    (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ H) {V : ℕ} (hV : 1 ≤ V)
    (hpdim : HasPseudoDimLe ℱ V) :
    empiricalRademacherComplexity (insert (0 : α → ℝ) ℱ) x ≤
      80 * H * √((V : ℝ) / (n : ℝ)) := by
  let ℱ₀ : Set (α → ℝ) := insert (0 : α → ℝ) ℱ
  have hne : ℱ₀.Nonempty := ⟨0, Set.mem_insert _ _⟩
  have hbdd₀ : ∀ g ∈ ℱ₀, ∀ a : α, |g a| ≤ H := by
    rintro g (rfl | hg) a
    · simpa using hH.le
    · exact hbdd g hg a
  have hrad : ∀ g ∈ ℱ₀, empiricalL2Dist x g 0 ≤ H := fun g hg ↦ by
    rw [empiricalL2Dist_eq_empLpDist_two hn]
    exact empLpDist_le_of_forall_le (by norm_num) hH.le fun i ↦ by
      simpa using hbdd₀ g hg (x i)
  let Nenv : ℝ → ℝ := fun β ↦ 9 * (96 * (H / β) ^ 2) ^ (2 * V)
  have hN_anti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < H → Nenv b ≤ Nenv a := by
    intro a b ha hab _
    dsimp only [Nenv]
    gcongr
    exact div_nonneg hH.le (ha.trans_le hab).le
  have hN_ge : ∀ β ∈ Set.Ioo (0 : ℝ) H, 1 ≤ Nenv β := fun β hβ ↦ by
    have h1 : 1 ≤ H / β := (one_le_div hβ.1).mpr hβ.2.le
    have h2 : 1 ≤ 96 * (H / β) ^ 2 := by nlinarith
    have h3 : (1 : ℝ) ≤ (96 * (H / β) ^ 2) ^ (2 * V) := one_le_pow₀ h2
    dsimp only [Nenv]
    linarith
  have hN_cov : ∀ β ∈ Set.Ioo (0 : ℝ) H,
      ((Metric.coveringNumber (Real.toNNReal β) (toEmpiricalL2 x '' ℱ₀)).toNat : ℝ) ≤ Nenv β :=
    fun β hβ ↦ by
      have h := coveringNumber_toEmpiricalL2_insert_zero_le hn x hH hbdd hpdim hβ.1 hβ.2.le
      simpa only [Nenv, max_eq_left hV] using h
  have hexp_gt : (2.7 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hlog9 : Real.log 9 ≤ 3 := by
    have hle : (9 : ℝ) ≤ Real.exp 3 := by
      have h1 : (2.7 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := by gcongr
      rw [← Real.exp_nat_mul, mul_one] at h1
      linarith [show (9 : ℝ) ≤ (2.7 : ℝ) ^ 3 by norm_num]
    exact (Real.log_le_log (by norm_num) hle).trans_eq (Real.log_exp 3)
  have hlog96 : Real.log 96 ≤ 5 := by
    have hle : (96 : ℝ) ≤ Real.exp 5 := by
      have h1 : (2.7 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := by gcongr
      rw [← Real.exp_nat_mul, mul_one] at h1
      linarith [show (96 : ℝ) ≤ (2.7 : ℝ) ^ 5 by norm_num]
    exact (Real.log_le_log (by norm_num) hle).trans_eq (Real.log_exp 5)
  let M_const : ℝ := √(21 * (V : ℝ)) * H ^ ((1 : ℝ) / 4)
  let g_dom : ℝ → ℝ := fun β ↦ M_const * β ^ (-(1 : ℝ) / 4)
  have hpt_le : ∀ β ∈ Set.Ioc (0 : ℝ) H,
      √(Real.log (Nenv β)) ≤ g_dom β := fun β hβ ↦ by
    have hβ0 : 0 < β := hβ.1
    have hHβ1 : 1 ≤ H / β := (one_le_div hβ0).mpr hβ.2
    have hHβ_pos : 0 < H / β := div_pos hH hβ0
    have hlog_eq : Real.log (Nenv β) =
        Real.log 9 + ((2 * V : ℕ) : ℝ) * (Real.log 96 + 2 * Real.log (H / β)) := by
      dsimp only [Nenv]
      have hpow_ne : ((96 * (H / β) ^ 2) ^ (2 * V)) ≠ 0 := by positivity
      have hsq_ne : (H / β) ^ 2 ≠ 0 := by positivity
      rw [Real.log_mul (by norm_num) hpow_ne, Real.log_pow,
        Real.log_mul (by norm_num) hsq_ne, Real.log_pow]
      push_cast
      ring
    have hlog_Hβ : Real.log (H / β) ≤ 2 * √(H / β) := by
      have hsq : √(H / β) ^ 2 = H / β := Real.sq_sqrt hHβ_pos.le
      have h1 : Real.log (H / β) = 2 * Real.log (√(H / β)) := by
        nth_rw 1 [← hsq]
        rw [Real.log_pow]
        push_cast
        rfl
      have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hHβ_pos)
      linarith
    have hsqrt_ge1 : 1 ≤ √(H / β) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hHβ1
    have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast hV
    have hlog_bound : Real.log (Nenv β) ≤ 21 * (V : ℝ) * √(H / β) := by
      rw [hlog_eq]
      push_cast
      have h2log : 2 * Real.log (H / β) ≤ 4 * √(H / β) := by linarith
      have hlin1 : Real.log 9 + 2 * (V : ℝ) * (Real.log 96 + 2 * Real.log (H / β)) ≤
          3 + 2 * (V : ℝ) * (5 + 4 * √(H / β)) := by
        gcongr
      calc Real.log 9 + 2 * (V : ℝ) * (Real.log 96 + 2 * Real.log (H / β))
          ≤ 3 + 10 * (V : ℝ) + 8 * (V : ℝ) * √(H / β) := by linarith
        _ ≤ 13 * (V : ℝ) * √(H / β) + 8 * (V : ℝ) * √(H / β) := by nlinarith
        _ = 21 * (V : ℝ) * √(H / β) := by ring
    have hrpow_eq : √(H / β) ^ (1 / 2 : ℝ) = H ^ (1 / 4 : ℝ) * β ^ (-(1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hHβ_pos.le,
        show (1 / 2 : ℝ) * (1 / 2 : ℝ) = (1 / 4 : ℝ) by norm_num,
        Real.div_rpow hH.le hβ0.le, div_eq_mul_inv, ← Real.rpow_neg hβ0.le]
      norm_num
    calc √(Real.log (Nenv β))
        ≤ √(21 * (V : ℝ) * √(H / β)) := Real.sqrt_le_sqrt hlog_bound
      _ = √(21 * (V : ℝ)) * √(√(H / β)) := Real.sqrt_mul (by positivity) _
      _ = √(21 * (V : ℝ)) * (√(H / β) ^ (1 / 2 : ℝ)) := by rw [Real.sqrt_eq_rpow √(H / β)]
      _ = g_dom β := by rw [hrpow_eq]; dsimp only [g_dom, M_const]; ring
  have hg_int : IntervalIntegrable g_dom volume 0 H := by
    have hr : IntervalIntegrable (fun β : ℝ ↦ β ^ (-(1 : ℝ) / 4)) volume 0 H :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 4)
    exact hr.const_mul M_const
  have hm_env : Measurable (fun β : ℝ ↦ √(Real.log (Nenv β))) := by
    dsimp only [Nenv]
    fun_prop
  have hint : IntervalIntegrable (fun β ↦ √(Real.log (Nenv β))) volume 0 H := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hH.le]
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hH.le).mp hg_int).mono'
      hm_env.aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun β hβ ↦ ?_
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hpt_le β hβ
  have hdud := empiricalRademacherComplexity_le_dudley_empiricalL2_envelope hn x hne hH hrad
    hN_anti hN_ge hN_cov (ε := 0) (Set.left_mem_Icc.mpr hH.le) hint
  have hint_mono : ∫ β in (0 : ℝ)..H, √(Real.log (Nenv β)) ≤
      ∫ β in (0 : ℝ)..H, g_dom β := by
    refine intervalIntegral.integral_mono_on hH.le hint hg_int fun β hβ ↦ ?_
    rcases eq_or_lt_of_le hβ.1 with rfl | hβ0
    · have h2V : 2 * V ≠ 0 := by omega
      simp [Nenv, g_dom, h2V]
    · exact hpt_le β ⟨hβ0, hβ.2⟩
  have hg_eval : ∫ β in (0 : ℝ)..H, g_dom β = (4 / 3 : ℝ) * √(21 * (V : ℝ)) * H := by
    dsimp only [g_dom]
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 4))]
    have h0pow : (0 : ℝ) ^ (-(1 : ℝ) / 4 + 1) = 0 := by
      rw [Real.zero_rpow (by norm_num)]
    rw [h0pow, sub_zero]
    have hadd : H ^ ((1 : ℝ) / 4) * H ^ (-(1 : ℝ) / 4 + 1) = H := by
      rw [← Real.rpow_add hH]
      norm_num
    dsimp only [M_const]
    calc √(21 * (V : ℝ)) * H ^ ((1 : ℝ) / 4) * (H ^ (-(1 : ℝ) / 4 + 1) / (-(1 : ℝ) / 4 + 1))
        = (4 / 3 : ℝ) * √(21 * (V : ℝ)) * (H ^ ((1 : ℝ) / 4) * H ^ (-(1 : ℝ) / 4 + 1)) := by
          ring
      _ = (4 / 3 : ℝ) * √(21 * (V : ℝ)) * H := by rw [hadd]
  have hsqrt21 : √(21 : ℝ) ≤ 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hrad_calc : 4 * 0 + (12 / √(n : ℝ)) * ∫ β in (0 : ℝ)..H, √(Real.log (Nenv β)) ≤
      80 * H * √((V : ℝ) / (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [mul_zero, zero_add]
    calc (12 / √(n : ℝ)) * ∫ β in (0 : ℝ)..H, √(Real.log (Nenv β))
        ≤ (12 / √(n : ℝ)) * ((4 / 3 : ℝ) * √(21 * (V : ℝ)) * H) := by
          gcongr
          exact hint_mono.trans_eq hg_eval
      _ = 16 * √(21 : ℝ) * H * (√(V : ℝ) / √(n : ℝ)) := by
          rw [Real.sqrt_mul (by positivity)]; ring
      _ = 16 * √(21 : ℝ) * H * √((V : ℝ) / (n : ℝ)) := by
          rw [← Real.sqrt_div (Nat.cast_nonneg V)]
      _ ≤ 16 * 5 * H * √((V : ℝ) / (n : ℝ)) := by gcongr
      _ = 80 * H * √((V : ℝ) / (n : ℝ)) := by ring
  exact hdud.trans hrad_calc

/-- Tail probability bound for uniform generalization error $\varepsilon_{\mathcal{F}}(N, \delta)$
(`arxiv.tex` lines 118 & 166) via empirical-$L^2$ Dudley chaining, eliminating logarithmic factors
in $H / \varepsilon$ and $N / d_p$. -/
theorem measureReal_empiricalSupDiscrepancy_chaining_rate_le {Q : Type*} [MeasurableSpace Q]
    (P : Measure Q) [IsProbabilityMeasure P] {ℱ : Set (Q → ℝ)} {d_p N : ℕ}
    (hpdim : HasPseudoDimLe ℱ d_p) (hsep : HasCountablePointwiseDense ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {H δ : ℝ} (hH : 0 < H)
    (hbdd : ∀ f ∈ ℱ, ∀ q : Q, |f q| ≤ H) (hd : 1 ≤ d_p) (hN : 1 ≤ N)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin N ↦ P).real { x : Fin N → Q |
      322 * H * √(((d_p : ℝ) + Real.log (1 / δ)) / (N : ℝ)) ≤
        empiricalSupDiscrepancy P ℱ x } ≤ δ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlogδ_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  let r : ℝ := 322 * H * √(((d_p : ℝ) + Real.log (1 / δ)) / (N : ℝ))
  have hr_pos : 0 < r := by
    have hd_pos : (0 : ℝ) < d_p := Nat.cast_pos.mpr hd
    positivity
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · have hemp : { x : Fin N → Q | r ≤ empiricalSupDiscrepancy P (∅ : Set (Q → ℝ)) x } = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      simpa [empiricalSupDiscrepancy_def] using hr_pos
    rw [hemp, measureReal_empty]
    exact hδ0.le
  · let ℱ₀ : Set (Q → ℝ) := insert (0 : Q → ℝ) ℱ
    have h0 : (0 : Q → ℝ) ∈ ℱ₀ := Set.mem_insert _ _
    have hsep₀ : HasCountablePointwiseDense ℱ₀ :=
      (hasCountablePointwiseDense_singleton 0).union hsep
    have hmeas₀ : ∀ f ∈ ℱ₀, Measurable f := by
      rintro f (rfl | hf)
      · exact measurable_zero
      · exact hmeas f hf
    have hbdd₀ : ∀ f ∈ ℱ₀, ∀ q : Q, |f q| ≤ H := by
      rintro f (rfl | hf) q
      · simpa using hH.le
      · exact hbdd f hf q
    have hpop_one : populationRademacherComplexity (Fin N) P ℱ₀ ≤
        80 * H * √((d_p : ℝ) / (N : ℝ)) := by
      obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ := hsep₀
      rw [populationRademacherComplexity_eq_of_pointwiseDense P (Fin N) hsub hbdd₀ hlim,
        populationRademacherComplexity_def]
      refine (integral_mono
        (integrable_empiricalRademacherComplexity_of_bdd P hcnt
          (fun f hf ↦ hmeas₀ f (hsub hf)) hH.le (fun f hf ↦ hbdd₀ f (hsub hf)))
        (integrable_const (80 * H * √((d_p : ℝ) / (N : ℝ)))) fun x ↦ ?_).trans_eq (by simp)
      rw [← empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd₀ hlim x]
      exact empiricalRademacherComplexity_insert_zero_le hN x hH hbdd hd hpdim
    have hpop_abs : absPopulationRademacherComplexity (Fin N) P ℱ₀ ≤
        160 * H * √((d_p : ℝ) / (N : ℝ)) :=
      (absPopulationRademacherComplexity_le_two_mul_of_zero_mem
        P (Fin N) h0 hsep₀ hmeas₀ hbdd₀).trans (by linarith)
    have hsqrt_d : √((d_p : ℝ) / (N : ℝ)) ≤ √(((d_p : ℝ) + Real.log (1 / δ)) / (N : ℝ)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hN_pos.le)
    have hsqrt_δ : √(2 * Real.log (1 / δ) / (N : ℝ)) <
        2 * √(((d_p : ℝ) + Real.log (1 / δ)) / (N : ℝ)) := by
      have h1 : 2 * Real.log (1 / δ) / (N : ℝ) <
          4 * (((d_p : ℝ) + Real.log (1 / δ)) / (N : ℝ)) := by
        have hd_pos : (0 : ℝ) < d_p := Nat.cast_pos.mpr hd
        rw [← mul_div_assoc]
        refine div_lt_div_of_pos_right ?_ hN_pos
        linarith
      exact (Real.sqrt_lt_sqrt (by positivity) h1).trans_eq (by
        rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]])
    have hbound_lt : 2 * absPopulationRademacherComplexity (Fin N) P ℱ₀ +
        H * √(2 * Real.log (1 / δ) / (N : ℝ)) < r := by
      have h1 : 2 * absPopulationRademacherComplexity (Fin N) P ℱ₀ ≤
          320 * H * √(((d_p : ℝ) + Real.log (1 / δ)) / (N : ℝ)) := by
        calc 2 * absPopulationRademacherComplexity (Fin N) P ℱ₀
            ≤ 2 * (160 * H * √((d_p : ℝ) / (N : ℝ))) := by linarith
          _ = 320 * H * √((d_p : ℝ) / (N : ℝ)) := by ring
          _ ≤ 320 * H * √(((d_p : ℝ) + Real.log (1 / δ)) / (N : ℝ)) := by gcongr
      have h2 : H * √(2 * Real.log (1 / δ) / (N : ℝ)) <
          2 * H * √(((d_p : ℝ) + Real.log (1 / δ)) / (N : ℝ)) := by
        calc H * √(2 * Real.log (1 / δ) / (N : ℝ))
            < H * (2 * √(((d_p : ℝ) + Real.log (1 / δ)) / (N : ℝ))) :=
              mul_lt_mul_of_pos_left hsqrt_δ hH
          _ = 2 * H * √(((d_p : ℝ) + Real.log (1 / δ)) / (N : ℝ)) := by ring
      calc 2 * absPopulationRademacherComplexity (Fin N) P ℱ₀ +
            H * √(2 * Real.log (1 / δ) / (N : ℝ))
          < 320 * H * √(((d_p : ℝ) + Real.log (1 / δ)) / (N : ℝ)) +
            2 * H * √(((d_p : ℝ) + Real.log (1 / δ)) / (N : ℝ)) := by linarith
        _ = r := by dsimp only [r]; ring
    have hdisc_mono : ∀ x : Fin N → Q,
        empiricalSupDiscrepancy P ℱ x ≤ empiricalSupDiscrepancy P ℱ₀ x := fun x ↦ by
      rw [empiricalSupDiscrepancy_def, empiricalSupDiscrepancy_def]
      refine csSup_le_csSup ?_ (Set.Nonempty.image _ hne) (Set.image_mono (Set.subset_insert _ _))
      refine ⟨2 * H, ?_⟩
      rintro _ ⟨g, hg, rfl⟩
      have hm := hmeas₀ g hg
      have hb := hbdd₀ g hg
      have h1 : |empiricalExpectation x g| ≤ H := by
        rw [empiricalExpectation_def, Fintype.card_fin]
        have hsum : |∑ i : Fin N, g (x i)| ≤ N * H := by
          calc |∑ i : Fin N, g (x i)| ≤ ∑ i : Fin N, |g (x i)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin N, H := Finset.sum_le_sum fun i _ ↦ hb (x i)
            _ = N * H := by simp
        rw [abs_mul, abs_inv, Nat.abs_cast]
        calc (N : ℝ)⁻¹ * |∑ i : Fin N, g (x i)| ≤ (N : ℝ)⁻¹ * ((N : ℝ) * H) := by gcongr
          _ = H := by field_simp [hN_pos.ne']
      have h2 : |∫ z, g z ∂P| ≤ H := by
        refine (abs_integral_le_integral_abs).trans ?_
        exact (integral_mono_of_nonneg (ae_of_all P fun _ ↦ abs_nonneg _)
          (integrable_const H) (ae_of_all P fun z ↦ hb z)).trans_eq (by simp)
      linarith [abs_sub (empiricalExpectation x g) (∫ z, g z ∂P)]
    have hpac := measureReal_empiricalSupDiscrepancy_le_two_mul_absRad_add_ge P hN hsep₀ hmeas₀
      hH.le hbdd₀ hδ0 hδ1
    let S_good : Set (Fin N → Q) := { x : Fin N → Q | empiricalSupDiscrepancy P ℱ₀ x ≤
      2 * absPopulationRademacherComplexity (Fin N) P ℱ₀ +
        H * √(2 * Real.log (1 / δ) / (N : ℝ)) }
    have hS_meas : MeasurableSet S_good :=
      measurableSet_le (measurable_empiricalSupDiscrepancy_of_pointwiseDense P hsep₀ hmeas₀ hbdd₀)
        measurable_const
    have hsub_compl : { x : Fin N → Q | r ≤ empiricalSupDiscrepancy P ℱ x } ⊆ S_goodᶜ := by
      intro x hx hnot
      have h1 : r ≤ empiricalSupDiscrepancy P ℱ₀ x := hx.trans (hdisc_mono x)
      linarith [show empiricalSupDiscrepancy P ℱ₀ x ≤
        2 * absPopulationRademacherComplexity (Fin N) P ℱ₀ +
          H * √(2 * Real.log (1 / δ) / (N : ℝ)) from hnot]
    have hcompl_le : (Measure.pi fun _ : Fin N ↦ P).real S_goodᶜ ≤ δ := by
      rw [measureReal_compl hS_meas, probReal_univ]
      linarith
    exact (measureReal_mono hsub_compl).trans hcompl_le

/-- High-probability finite-sample generalization bound $\varepsilon_{\mathcal{F}}(N, \delta)$
(`arxiv.tex` lines 118 & 166) via empirical-$L^2$ Dudley chaining: for any measurable
pointwise-separable class `ℱ` bounded by `|f q| ≤ H` with `HasPseudoDimLe ℱ d_p` (`1 ≤ d_p`,
`1 ≤ N`), with probability at least `1 - δ`,
`empiricalSupDiscrepancy P ℱ x ≤ 322 * H * √((d_p + log (1 / δ)) / N)`. -/
theorem measureReal_empiricalSupDiscrepancy_le_chaining_rate_ge {Q : Type*} [MeasurableSpace Q]
    (P : Measure Q) [IsProbabilityMeasure P] {ℱ : Set (Q → ℝ)} {d_p N : ℕ}
    (hpdim : HasPseudoDimLe ℱ d_p) (hsep : HasCountablePointwiseDense ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {H δ : ℝ} (hH : 0 < H)
    (hbdd : ∀ f ∈ ℱ, ∀ q : Q, |f q| ≤ H) (hd : 1 ≤ d_p) (hN : 1 ≤ N)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real { x : Fin N → Q |
      empiricalSupDiscrepancy P ℱ x ≤
        322 * H * √(((d_p : ℝ) + Real.log (1 / δ)) / (N : ℝ)) } :=
  one_sub_le_measureReal_of_ge_le
    (measurable_empiricalSupDiscrepancy_of_pointwiseDense P hsep hmeas hbdd)
    (measureReal_empiricalSupDiscrepancy_chaining_rate_le P hpdim hsep hmeas hH hbdd hd hN hδ0 hδ1)

end Papers.arxiv_2111_11207
