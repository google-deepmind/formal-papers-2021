module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Renaudin, Matthieu Martin,
   "About evaluation metrics for contextual uplift modeling", arXiv:2107.00537 (v3),
   https://arxiv.org/abs/2107.00537v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00537.Lebesgue

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Basic

/-!
# Uplift Curve Equivalences, Discrete Atomic Counterexample, and General AUNUC Identity

This module formalizes, under standard Lean axioms, Appendix A.2–A.3 of
`arXiv:2107.00537v3`: the tail-probability function $T(u)$ and uplift sublevel sets
$\mathcal{O}_{\mathcal{X}}(r)$, the discrete atomic counterexample on uniform `Bool` refuting
pointwise $\mathrm{V_N}$ identities, the repaired exact-threshold and atomless connected-range
$\mathrm{V_N}$ equivalences, and the general Fubini equivalence
$\mathrm{AUNUC}(R(x)) = \mathrm{AUNUC^{\mathcal{X}}}(x)$ on arbitrary probability spaces.

## Main declarations

* `Papers.arxiv_2107_00537.tailProb`, `Papers.arxiv_2107_00537.upliftSublevel`,
  `Papers.arxiv_2107_00537.measureReal_upliftSublevel`: uplift tail probability $T(u)$ and
  sublevel sets $\mathcal{O}_{\mathcal{X}}(r)$ with exact probability $r$.
* `Papers.arxiv_2107_00537.exists_discrete_atomic_vn_discrepancy`: counterexample on uniform
  `Bool` refuting literal threshold and $\mathrm{V_N}$ identities when $\widehat{u}$ has atoms.
* `Papers.arxiv_2107_00537.exactThreshold`, `Papers.arxiv_2107_00537.normUpliftCurveExact`,
  `Papers.arxiv_2107_00537.normUpliftCurve_tailRank_eq_normUpliftCurveX_of_atomless_Icc`:
  repaired exact-fiber and atomless connected-range equivalences.
* `Papers.arxiv_2107_00537.aunuc_tailRank_eq_aunucX`,
  `Papers.arxiv_2107_00537.aunuc_eq_setIntegral_upliftSublevel`: general equality
  $\mathrm{AUNUC}(R(x)) = \mathrm{AUNUC^{\mathcal{X}}}(x)$ for every probability space and
  measurable uplift model, including distributions with atoms and ties.

## Source correspondence

* Appendix A.2–A.3 (`appendix_lebesgue.tex` lines 222–483): `tailProb`, `upliftSublevel`,
  Theorem A.3 (`minRank_upliftSublevel_eq_tailRank`), repaired Theorems A.4–A.8
  (`normUpliftCurveExact_eq_nextRank`, `normUpliftCurveExact_tailRank_eq_normUpliftCurveX`,
  `normUpliftCurve_tailRank_eq_normUpliftCurveX_of_atomless_Icc`), and general Theorem A.9
  (`aunuc_tailRank_eq_aunucX`, `aunuc_eq_setIntegral_upliftSublevel`).

## Formalization notes

* In `arXiv:2107.00537v3`, Appendix A.2 allows $\mathcal{U}^*$ to be any bounded union of closed
  intervals (explicitly permitting singletons in Section A.1), under which Theorems A.4, A.5, A.7,
  and A.8 (and Section 6.3 line 60, $\mathrm{V_N}(R(x)) = \mathrm{V_N^{\mathcal{X}}}(x)$) fail when
  $\widehat{u}$ has point-mass atoms (`exists_discrete_atomic_vn_discrepancy`). Both sharp repairs
  (using the exact fiber threshold $\xi_e$, and under atomless models with connected range and
  strictly decreasing tail probability) are proved here, while the main cumulative identity
  $\mathrm{AUNUC}(R(x)) = \mathrm{AUNUC^{\mathcal{X}}}(x)$ holds on arbitrary probability spaces
  even with atoms.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2107_00537

section UpliftLikeAndEquivalences

variable {X : Type*} [MeasurableSpace X]

/-- Upper-tail probability function $T(u) = \mathbb{P}(U(x) \ge u)$. -/
noncomputable def tailProb (μ : Measure X) (U : X → ℝ) (u : ℝ) : ℝ :=
  μ.real {x | u ≤ U x}

theorem tailProb_def (μ : Measure X) (U : X → ℝ) (u : ℝ) :
    tailProb μ U u = μ.real {x | u ≤ U x} := rfl

@[simp]
theorem tailProb_apply_self (μ : Measure X) (U : X → ℝ) (x : X) :
    tailProb μ U (U x) = tailRank μ U x := rfl

/-- The upper-tail probability $T(u)$ is antitone on any finite measure space. -/
theorem antitone_tailProb (μ : Measure X) [IsFiniteMeasure μ] (U : X → ℝ) :
    Antitone (tailProb μ U) :=
  fun _ _ hle ↦ measureReal_mono fun _ hx ↦ le_trans hle (Set.mem_ofPred_eq.mp hx)

/-- Borel measurability of $T(u)$ on any finite measure space. -/
theorem measurable_tailProb (μ : Measure X) [IsFiniteMeasure μ] (U : X → ℝ) :
    Measurable (tailProb μ U) :=
  (antitone_tailProb μ U).measurable

/-- Borel measurability of `tailRank` for measurable `U` on any finite measure space. -/
theorem measurable_tailRank (μ : Measure X) [IsFiniteMeasure μ] {U : X → ℝ} (hU : Measurable U) :
    Measurable (tailRank μ U) :=
  (measurable_tailProb μ U).comp hU

/-- When $U$ is measurable and atomless ($\mu(\{x : U(x) = u\}) = 0$ for all $u$), $T(u)$ is
continuous on $\mathbb{R}$. -/
theorem continuous_tailProb_of_atomless (μ : Measure X) [IsFiniteMeasure μ] {U : X → ℝ}
    (hU : Measurable U) (hatom : ∀ u : ℝ, μ {x | U x = u} = 0) :
    Continuous (tailProb μ U) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  let L : ℕ → Set X := fun n ↦ {x | u₀ - 1 / ((n : ℝ) + 1) ≤ U x}
  have hL_anti : Antitone L := fun m n hmn x hx ↦ by
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact le_trans (by linarith) (Set.mem_ofPred_eq.mp hx)
  have hL_inter : (⋂ n : ℕ, L n) = {x | u₀ ≤ U x} := by
    ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq, L]
    refine ⟨fun h ↦ ?_, fun h n ↦ ?_⟩
    · by_contra hlt; push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (u₀ - U x))
      have hdiv : 1 / ((n : ℝ) + 1) < u₀ - U x :=
        (one_div_lt (sub_pos.mpr hlt) (by positivity)).mp (by linarith)
      linarith [h n]
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have htendL : Tendsto (fun n : ℕ ↦ tailProb μ U (u₀ - 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (tailProb μ U u₀)) := by
    have h := tendsto_measure_iInter_atTop
      (fun n ↦ (hU measurableSet_Ici).nullMeasurableSet) hL_anti ⟨0, measure_ne_top μ _⟩
    change Tendsto (μ ∘ L) atTop (𝓝 (μ (⋂ n, L n))) at h
    rw [hL_inter] at h
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h
  let Rseq : ℕ → Set X := fun n ↦ {x | u₀ + 1 / ((n : ℝ) + 1) ≤ U x}
  have hR_mono : Monotone Rseq := fun m n hmn x hx ↦ by
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact le_trans (by linarith) (Set.mem_ofPred_eq.mp hx)
  have hR_union : (⋃ n : ℕ, Rseq n) = {x | u₀ < U x} := by
    ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Rseq]
    refine ⟨?_, fun hlt ↦ ?_⟩
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      change u₀ + 1 / ((n : ℝ) + 1) ≤ U x at hn
      linarith
    · obtain ⟨n, hn⟩ := exists_nat_gt (1 / (U x - u₀))
      have hdiv : 1 / ((n : ℝ) + 1) < U x - u₀ :=
        (one_div_lt (sub_pos.mpr hlt) (by positivity)).mp (by linarith)
      exact ⟨n, by linarith⟩
  have hgt_eq : μ {x | u₀ < U x} = μ {x | u₀ ≤ U x} := by
    refine measure_eq_measure_of_null_sdiff (fun _ hx ↦ (Set.mem_ofPred_eq.mp hx).le) ?_
    have hdiff : {x | u₀ ≤ U x} \ {x | u₀ < U x} = {x | U x = u₀} := by
      ext x; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.symm.le, h.le⟩⟩
    rw [hdiff, hatom u₀]
  have htendR : Tendsto (fun n : ℕ ↦ tailProb μ U (u₀ + 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (tailProb μ U u₀)) := by
    have h := tendsto_measure_iUnion_atTop (μ := μ) hR_mono
    change Tendsto (μ ∘ Rseq) atTop (𝓝 (μ (⋃ n, Rseq n))) at h
    rw [hR_union, hgt_eq] at h
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h
  rw [Metric.continuousAt_iff]
  intro ε hε
  rcases Metric.tendsto_atTop.mp htendL ε hε with ⟨m₁, hm₁⟩
  rcases Metric.tendsto_atTop.mp htendR ε hε with ⟨m₂, hm₂⟩
  let M := max m₁ m₂
  have hM₁ : |tailProb μ U (u₀ - 1 / ((M : ℝ) + 1)) - tailProb μ U u₀| < ε := by
    simpa [Real.dist_eq] using hm₁ M (le_max_left m₁ m₂)
  have hM₂ : |tailProb μ U (u₀ + 1 / ((M : ℝ) + 1)) - tailProb μ U u₀| < ε := by
    simpa [Real.dist_eq] using hm₂ M (le_max_right m₁ m₂)
  refine ⟨1 / ((M : ℝ) + 1), by positivity, fun u hu ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hu ⊢
  rw [abs_lt] at hM₁ hM₂
  have h1 : tailProb μ U (u₀ + 1 / ((M : ℝ) + 1)) ≤ tailProb μ U u :=
    antitone_tailProb μ U (by linarith)
  have h2 : tailProb μ U u ≤ tailProb μ U (u₀ - 1 / ((M : ℝ) + 1)) :=
    antitone_tailProb μ U (by linarith)
  constructor <;> linarith

/-- Uplift sublevel set $\mathcal{O}_{\mathcal{X}}(r) = \{x \in X : T(U(x)) \le r\}$. -/
noncomputable def upliftSublevel (μ : Measure X) (U : X → ℝ) (r : ℝ) : Set X :=
  {x | tailProb μ U (U x) ≤ r}

theorem upliftSublevel_def (μ : Measure X) (U : X → ℝ) (r : ℝ) :
    upliftSublevel μ U r = {x | tailProb μ U (U x) ≤ r} := rfl

@[simp, grind =]
theorem mem_upliftSublevel_iff {μ : Measure X} {U : X → ℝ} {r : ℝ} {x : X} :
    x ∈ upliftSublevel μ U r ↔ tailProb μ U (U x) ≤ r := Iff.rfl

/-- Monotonicity of the sublevel family $r \mapsto \mathcal{O}_{\mathcal{X}}(r)$. -/
theorem monotone_upliftSublevel (μ : Measure X) (U : X → ℝ) :
    Monotone (upliftSublevel μ U) :=
  fun _ _ hle _ hx ↦ le_trans hx hle

/-- Measurability of $\mathcal{O}_{\mathcal{X}}(r)$ for measurable $U$ on a finite measure space. -/
theorem measurableSet_upliftSublevel (μ : Measure X) [IsFiniteMeasure μ] {U : X → ℝ}
    (hU : Measurable U) (r : ℝ) :
    MeasurableSet (upliftSublevel μ U r) :=
  measurableSet_le (measurable_tailRank μ hU) measurable_const

/-- When $U$ is bounded below by $a \in \mathcal{U}$ and strictly bounded above by
$u_{\max} \in \mathcal{U}$, $\{0, 1\} \subseteq T(\mathcal{U})$. -/
theorem zero_one_subset_image_tailProb (μ : Measure X) [IsProbabilityMeasure μ] {U : X → ℝ}
    {Uset : Set ℝ} {a u_max : ℝ} (ha_mem : a ∈ Uset) (humax_mem : u_max ∈ Uset)
    (ha : ∀ x, a ≤ U x) (humax : ∀ x, U x < u_max) :
    ({0, 1} : Set ℝ) ⊆ tailProb μ U '' Uset := by
  intro r hr
  rcases Set.mem_insert_iff.mp hr with rfl | hr1
  · refine ⟨u_max, humax_mem, ?_⟩
    have hemp : {x | u_max ≤ U x} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact humax x
    simp [tailProb_def, hemp]
  · rw [Set.mem_singleton_iff.mp hr1]
    refine ⟨a, ha_mem, ?_⟩
    have huniv : {x | a ≤ U x} = Set.univ := Set.eq_univ_of_forall fun x ↦ ha x
    simp [tailProb_def, huniv]

private theorem measure_upliftSublevel_sdiff_eq_zero (μ : Measure X) [IsProbabilityMeasure μ]
    {U : X → ℝ} (hU : Measurable U) (u₀ : ℝ) :
    μ (upliftSublevel μ U (tailProb μ U u₀) \ {x | u₀ ≤ U x}) = 0 := by
  set r := tailProb μ U u₀
  rcases lt_or_ge r 1 with hr_lt | hr_ge
  · let Tset : Set ℝ := {u : ℝ | u < u₀ ∧ tailProb μ U u = r}
    by_cases hne : Tset.Nonempty
    · have hbdd : BddBelow Tset :=
        (upliftThresholdSet_bddBelow μ U hr_lt).mono fun u hu ↦ hu.2.le
      let u_inf := sInf Tset
      obtain ⟨u₁, hu₁⟩ := hne
      have hu_inf_lt : u_inf < u₀ := lt_of_le_of_lt (csInf_le hbdd hu₁) hu₁.1
      have hEn : ∀ n : ℕ, ∃ w ∈ Tset, w < u_inf + 1 / ((n : ℝ) + 1) := fun n ↦ by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact exists_lt_of_csInf_lt ⟨u₁, hu₁⟩ (lt_add_of_pos_right u_inf hpos)
      choose w hwT hw_lt using hEn
      let E : ℕ → Set X := fun n ↦ {x | w n ≤ U x} \ {x | u₀ ≤ U x}
      have hE_null : ∀ n : ℕ, μ (E n) = 0 := fun n ↦ by
        rw [← measureReal_eq_zero_iff]
        have hsub : {x | u₀ ≤ U x} ⊆ {x | w n ≤ U x} :=
          fun x hx ↦ le_trans (hwT n).1.le (Set.mem_ofPred_eq.mp hx)
        rw [measureReal_sdiff hsub (hU measurableSet_Ici)]
        change tailProb μ U (w n) - r = 0
        rw [(hwT n).2, sub_self]
      let F : Set X := {x | U x = u_inf ∧ u_inf ∈ Tset}
      have hF_null : μ F = 0 := by
        by_cases hmem : u_inf ∈ Tset
        · have hsub : F ⊆ {x | u_inf ≤ U x} \ {x | u₀ ≤ U x} :=
            fun x hx ↦ ⟨hx.1.symm.le, not_le.mpr (hx.1 ▸ hu_inf_lt)⟩
          refine measure_mono_null hsub ?_
          have hsub_u : {x | u₀ ≤ U x} ⊆ {x | u_inf ≤ U x} :=
            fun x hx ↦ le_trans hu_inf_lt.le (Set.mem_ofPred_eq.mp hx)
          rw [← measureReal_eq_zero_iff, measureReal_sdiff hsub_u (hU measurableSet_Ici)]
          change tailProb μ U u_inf - r = 0
          rw [hmem.2, sub_self]
        · have hemp : F = ∅ := by ext x; simp [F, hmem]
          simp [hemp]
      have hcover : upliftSublevel μ U r \ {x | u₀ ≤ U x} ⊆ F ∪ ⋃ n : ℕ, E n := by
        intro x ⟨hx_sub, hx_not⟩
        rw [Set.mem_ofPred_eq, not_le] at hx_not
        have hx_eq : tailProb μ U (U x) = r :=
          le_antisymm hx_sub (antitone_tailProb μ U hx_not.le)
        have hxT : U x ∈ Tset := ⟨hx_not, hx_eq⟩
        rcases eq_or_lt_of_le (csInf_le hbdd hxT) with heq | hlt
        · refine Set.mem_union_left _ ⟨heq.symm, ?_⟩
          have : u_inf = U x := heq
          rwa [this]
        · obtain ⟨n, hn⟩ := exists_nat_gt (1 / (U x - u_inf))
          have hdiv : 1 / ((n : ℝ) + 1) < U x - u_inf :=
            (one_div_lt (sub_pos.mpr hlt) (by positivity)).mp (by linarith)
          refine Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨n, ?_, not_le.mpr hx_not⟩)
          have hwn : w n < U x := by linarith [hw_lt n, hdiv]
          exact hwn.le
      exact measure_mono_null hcover (measure_union_null hF_null (measure_iUnion_null hE_null))
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hemp : upliftSublevel μ U r \ {x | u₀ ≤ U x} = ∅ := by
        ext x; simp only [Set.mem_sdiff, mem_upliftSublevel_iff, Set.mem_ofPred_eq, not_le,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hx_le hx_lt
        have hmem : U x ∈ Tset :=
          ⟨hx_lt, le_antisymm hx_le (antitone_tailProb μ U hx_lt.le)⟩
        rw [hne] at hmem; exact hmem
      simp [hemp]
  · have hr1 : r = 1 := le_antisymm
      (measureReal_mono (Set.subset_univ _) |>.trans_eq probReal_univ) hr_ge
    have hu₀_univ : μ {x | u₀ ≤ U x}ᶜ = 0 := by
      rw [← measureReal_eq_zero_iff]
      have hc := probReal_compl_eq_one_sub (μ := μ) (hU (measurableSet_Ici (a := u₀)))
      change μ.real {x | u₀ ≤ U x}ᶜ = 1 - r at hc
      rw [hc, hr1, sub_self]
    refine measure_mono_null (fun x hx ↦ hx.2) hu₀_univ

/-- Exact almost-everywhere equality $\mathcal{O}_{\mathcal{X}}(T(u_0)) =^{\text{a.e.}} \{x :
U(x) \ge u_0\}$ on any probability space. -/
theorem upliftSublevel_tailProb_ae_eq (μ : Measure X) [IsProbabilityMeasure μ]
    {U : X → ℝ} (hU : Measurable U) (u₀ : ℝ) :
    upliftSublevel μ U (tailProb μ U u₀) =ᵐ[μ] {x | u₀ ≤ U x} := by
  have hsub : {x | u₀ ≤ U x} ⊆ upliftSublevel μ U (tailProb μ U u₀) :=
    fun x hx ↦ antitone_tailProb μ U (Set.mem_ofPred_eq.mp hx)
  rw [ae_eq_set]
  have hemp : {x | u₀ ≤ U x} \ upliftSublevel μ U (tailProb μ U u₀) = ∅ :=
    Set.sdiff_eq_empty.mpr hsub
  exact ⟨measure_upliftSublevel_sdiff_eq_zero μ hU u₀, by simp [hemp]⟩

/-- Exact probability of uplift sublevel sets: for every $r \in \{0, 1\} \cup \mathrm{range}(T)$,
$\mu(\mathcal{O}_{\mathcal{X}}(r)) = r$. -/
theorem measureReal_upliftSublevel (μ : Measure X) [IsProbabilityMeasure μ] {U : X → ℝ}
    (hU : Measurable U) {r : ℝ} (hr : r ∈ ({0, 1} : Set ℝ) ∪ Set.range (tailProb μ U)) :
    μ.real (upliftSublevel μ U r) = r := by
  rcases hr with hr01 | ⟨u₀, rfl⟩
  · rcases Set.mem_insert_iff.mp hr01 with rfl | hr1
    · by_cases hne : (upliftSublevel μ U 0).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have h0 : tailProb μ U (U x₀) = 0 := le_antisymm hx₀ measureReal_nonneg
        conv_lhs => rw [← h0]
        rw [measureReal_congr (upliftSublevel_tailProb_ae_eq μ hU (U x₀)), ← tailProb_def, h0]
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measureReal_empty]
    · rw [Set.mem_singleton_iff.mp hr1]
      have huniv : upliftSublevel μ U 1 = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ tailRank_le_one μ U x
      rw [huniv, probReal_univ]
  · rw [measureReal_congr (upliftSublevel_tailProb_ae_eq μ hU u₀), tailProb_def]

/-- Whenever $\mathcal{R}$ is a closed subset of $\{0, 1\} \cup \mathrm{range}(T)$ containing
$0$, $1$, and $\mathrm{range}(T \circ U)$, `upliftSublevel μ U` forms an `IsGrowingMeasureFamily`.
-/
theorem isGrowingMeasureFamily_upliftSublevel (μ : Measure X) [IsProbabilityMeasure μ]
    {U : X → ℝ} (hU : Measurable U) {Rset : Set ℝ} (hcl : IsClosed Rset)
    (h0 : (0 : ℝ) ∈ Rset) (h1 : (1 : ℝ) ∈ Rset)
    (hsub_T : Rset ⊆ ({0, 1} : Set ℝ) ∪ Set.range (tailProb μ U))
    (hrange_sub : Set.range (fun x ↦ tailProb μ U (U x)) ⊆ Rset) :
    IsGrowingMeasureFamily μ Rset (upliftSublevel μ U) where
  isClosed_Rset := hcl
  subset_Icc r hr := by
    rcases hsub_T hr with hr01 | ⟨_, rfl⟩
    · rcases Set.mem_insert_iff.mp hr01 with rfl | hr1
      · exact ⟨le_rfl, zero_le_one⟩
      · rw [Set.mem_singleton_iff.mp hr1]; exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨measureReal_nonneg, measureReal_mono (Set.subset_univ _) |>.trans_eq probReal_univ⟩
  zero_mem := h0
  one_mem := h1
  monotoneOn_OX _ _ _ _ hle := monotone_upliftSublevel μ U hle
  measurableSet_OX _ _ := measurableSet_upliftSublevel μ hU _
  measureReal_OX _ hr := measureReal_upliftSublevel μ hU (hsub_T hr)
  minRank_attained x := minRank_tailRank_sublevel_attained μ U x (hrange_sub ⟨x, rfl⟩)

/-- Every finite-range measurable uplift model induces an `IsGrowingMeasureFamily` on
$\mathcal{R} = \{0, 1\} \cup \mathrm{range}(T \circ U)$. -/
theorem isGrowingMeasureFamily_upliftSublevel_of_finite_range (μ : Measure X)
    [IsProbabilityMeasure μ] {U : X → ℝ} (hU : Measurable U) (hfin : (Set.range U).Finite) :
    IsGrowingMeasureFamily μ (({0, 1} : Set ℝ) ∪ Set.range (fun x ↦ tailProb μ U (U x)))
      (upliftSublevel μ U) := by
  have hfin_R : (({0, 1} : Set ℝ) ∪ Set.range (fun x ↦ tailProb μ U (U x))).Finite := by
    refine Set.Finite.union (by simp) ?_
    have heq : (fun x ↦ tailProb μ U (U x)) = tailProb μ U ∘ U := rfl
    rw [heq, Set.range_comp]; exact hfin.image _
  exact isGrowingMeasureFamily_upliftSublevel μ hU hfin_R.isClosed
    (Set.mem_union_left _ (Set.mem_insert 0 _))
    (Set.mem_union_left _ (Set.mem_insert_of_mem 0 rfl))
    (Set.union_subset_union_right _ fun _ ⟨x, hx⟩ ↦ ⟨U x, hx⟩)
    Set.subset_union_right

/-- Every atomless measurable uplift model with compact range induces an `IsGrowingMeasureFamily`
on $\mathcal{R} = \{0, 1\} \cup \mathrm{range}(T \circ U)$. -/
theorem isGrowingMeasureFamily_upliftSublevel_of_compact_atomless (μ : Measure X)
    [IsProbabilityMeasure μ] {U : X → ℝ} (hU : Measurable U) (hcomp : IsCompact (Set.range U))
    (hatom : ∀ u : ℝ, μ {x | U x = u} = 0) :
    IsGrowingMeasureFamily μ (({0, 1} : Set ℝ) ∪ Set.range (fun x ↦ tailProb μ U (U x)))
      (upliftSublevel μ U) := by
  have hcl_img : IsClosed (Set.range (fun x ↦ tailProb μ U (U x))) := by
    have heq : (fun x ↦ tailProb μ U (U x)) = tailProb μ U ∘ U := rfl
    rw [heq, Set.range_comp]
    exact (hcomp.image (continuous_tailProb_of_atomless μ hU hatom)).isClosed
  have hcl : IsClosed (({0, 1} : Set ℝ) ∪ Set.range (fun x ↦ tailProb μ U (U x))) :=
    (Set.Finite.isClosed (by simp)).union hcl_img
  exact isGrowingMeasureFamily_upliftSublevel μ hU hcl
    (Set.mem_union_left _ (Set.mem_insert 0 _))
    (Set.mem_union_left _ (Set.mem_insert_of_mem 0 rfl))
    (Set.union_subset_union_right _ fun _ ⟨x, hx⟩ ↦ ⟨U x, hx⟩)
    Set.subset_union_right

/-- Relation between $T$, $U$, and $R$: whenever $\mathrm{range}(T \circ U) \subseteq \mathcal{R}$,
$R(x) = T(U(x)) = \mathrm{tailRank}_\mu(U, x)$ for every $x \in X$. -/
theorem minRank_upliftSublevel_eq_tailRank (μ : Measure X) (U : X → ℝ) {Rset : Set ℝ}
    (hrange : Set.range (fun x ↦ tailProb μ U (U x)) ⊆ Rset) (x : X) :
    minRank Rset (upliftSublevel μ U) x = tailRank μ U x ∧
      tailProb μ U (U x) = tailRank μ U x :=
  ⟨minRank_sublevel_eq x (hrange ⟨x, rfl⟩), rfl⟩

/-! #### Discrete Atomic Counterexample (`Bool` Uniform Probability Space) -/

/-- Exact fiber-quantile threshold $\xi_e(r) = \inf\{u \in \mathcal{U} : T(u) = r\}$. -/
noncomputable def exactThreshold (Uset : Set ℝ) (μ : Measure X) (U : X → ℝ) (r : ℝ) : ℝ :=
  sInf {u ∈ Uset | tailProb μ U u = r}

theorem exactThreshold_def (Uset : Set ℝ) (μ : Measure X) (U : X → ℝ) (r : ℝ) :
    exactThreshold Uset μ U r = sInf {u ∈ Uset | tailProb μ U u = r} := rfl

/-- Repaired normalized uplift curve defined via the exact fiber threshold $\xi_e(N(r))$. -/
noncomputable def normUpliftCurveExact (Rset Uset : Set ℝ) (μ : Measure X) (τ uHat : X → ℝ)
    (r : ℝ) : ℝ :=
  ∫ x, {x' | exactThreshold Uset μ uHat (nextRank Rset r) ≤ uHat x'}.indicator τ x ∂μ

theorem normUpliftCurveExact_def (Rset Uset : Set ℝ) (μ : Measure X) (τ uHat : X → ℝ) (r : ℝ) :
    normUpliftCurveExact Rset Uset μ τ uHat r =
      ∫ x, {x' | exactThreshold Uset μ uHat (nextRank Rset r) ≤ uHat x'}.indicator τ x ∂μ := rfl

private noncomputable def uniformBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private theorem isProbabilityMeasure_uniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure := by
  constructor
  simp only [uniformBoolMeasure, smul_apply, add_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul]
  rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, one_div, ENNReal.inv_mul_cancel] <;> norm_num

private theorem uniformBoolMeasure_real_apply (s : Set Bool) :
    uniformBoolMeasure.real s =
      (by classical exact if false ∈ s then (1 / 2 : ℝ) else 0) +
      (by classical exact if true ∈ s then (1 / 2 : ℝ) else 0) := by
  classical
  have hs : MeasurableSet s := trivial
  simp only [Measure.real, uniformBoolMeasure, smul_apply, add_apply,
    Measure.dirac_apply' _ hs, Set.indicator_apply, Pi.one_apply, smul_eq_mul]
  by_cases hf : false ∈ s <;> by_cases ht : true ∈ s
  · simp only [hf, ht, ↓reduceIte, mul_one, ← two_mul, ENNReal.toReal_mul]
    norm_num
  · simp only [hf, ht, ↓reduceIte, mul_one, add_zero, ENNReal.toReal_div]
    norm_num
  · simp only [hf, ht, ↓reduceIte, mul_one, zero_add, ENNReal.toReal_div]
    norm_num
  · simp [hf, ht]

private theorem integral_uniformBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂uniformBoolMeasure = (1 / 2 : ℝ) * (f false + f true) := by
  have h1 : Integrable f (Measure.dirac false) := integrable_dirac (by simp)
  have h2 : Integrable f (Measure.dirac true) := integrable_dirac (by simp)
  rw [uniformBoolMeasure, integral_smul_measure, integral_add_measure h1 h2,
    integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]

/-- Discrete atomic counterexample on uniform `Bool` (`1/2` on `false`, `1/2` on `true`), with
$\widehat{u}(\mathrm{false}) = -1$, $\widehat{u}(\mathrm{true}) = 1$, $\tau = \widehat{u}$,
$\mathcal{U} = \{-1, 1, 2\}$, and $\mathcal{R} = \{0, 1/2, 1\}$, refuting all four literal
identities $\xi(r) = \xi_e(r)$, $\xi(r) = \xi(N(r))$, $\mathrm{V_N}(r) = \mathrm{V_N}(N(r))$, and
$\mathrm{V_N}(R(x)) = \mathrm{V_N^{\mathcal{X}}}(x)$ when $\widehat{u}$ has atoms. -/
theorem exists_discrete_atomic_vn_discrepancy :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (uHat τ : Bool → ℝ)
      (Uset Rset : Set ℝ),
      μ.real {false} = 1 / 2 ∧
      μ.real {true} = 1 / 2 ∧
      uHat false = -1 ∧
      uHat true = 1 ∧
      τ = uHat ∧
      Set.range uHat = {-1, 1} ∧
      Uset = {-1, 1, 2} ∧
      Rset = {0, 1 / 2, 1} ∧
      IsGrowingMeasureFamily μ Rset (upliftSublevel μ uHat) ∧
      (upliftThreshold μ uHat (1 / 2) = -1 ∧
        exactThreshold Uset μ uHat (1 / 2) = 1 ∧
        upliftThreshold μ uHat (1 / 2) ≠ exactThreshold Uset μ uHat (1 / 2)) ∧
      (upliftThreshold μ uHat (1 / 4) = 1 ∧
        upliftThreshold μ uHat (nextRank Rset (1 / 4)) = -1 ∧
        upliftThreshold μ uHat (1 / 4) ≠ upliftThreshold μ uHat (nextRank Rset (1 / 4))) ∧
      (normUpliftCurve μ τ uHat (1 / 4) = 1 / 2 ∧
        normUpliftCurve μ τ uHat (nextRank Rset (1 / 4)) = 0 ∧
        normUpliftCurve μ τ uHat (1 / 4) ≠
          normUpliftCurve μ τ uHat (nextRank Rset (1 / 4))) ∧
      (normUpliftCurve μ τ uHat (tailRank μ uHat true) = 0 ∧
        normUpliftCurveX μ τ uHat true = 1 / 2 ∧
        normUpliftCurve μ τ uHat (tailRank μ uHat true) ≠
          normUpliftCurveX μ τ uHat true) := by
  let μ := uniformBoolMeasure
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformBoolMeasure
  let uHat : Bool → ℝ := fun b ↦ if b then 1 else -1
  let Uset : Set ℝ := {-1, 1, 2}
  let Rset : Set ℝ := {0, 1 / 2, 1}
  have hu_meas : Measurable uHat := measurable_of_finite uHat
  have htail : ∀ ξ : ℝ, μ.real {b : Bool | ξ ≤ uHat b} =
      if ξ ≤ -1 then 1 else if ξ ≤ 1 then 1 / 2 else 0 := by
    intro ξ; rw [uniformBoolMeasure_real_apply]
    simp only [Set.mem_ofPred_eq, uHat, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> linarith
  have hrange_uHat : Set.range uHat = {-1, 1} := by
    ext y; simp only [Set.mem_range, Bool.exists_bool, uHat, Bool.false_eq_true, ↓reduceIte,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hRset_eq : Rset = ({0, 1} : Set ℝ) ∪ Set.range (fun b ↦ tailProb μ uHat (uHat b)) := by
    ext r; simp only [Rset, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_range,
      Bool.exists_bool, tailProb_def, htail, uHat, Bool.false_eq_true, ↓reduceIte]
    norm_num; tauto
  have hgrow : IsGrowingMeasureFamily μ Rset (upliftSublevel μ uHat) := by
    rw [hRset_eq]
    exact isGrowingMeasureFamily_upliftSublevel_of_finite_range μ hu_meas (Set.toFinite _)
  have hxi_half : upliftThreshold μ uHat (1 / 2) = -1 := by
    have hset : {ξ : ℝ | μ.real {b | ξ ≤ uHat b} ≤ 1 / 2} = Set.Ioi (-1 : ℝ) := by
      ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, htail]
      split_ifs <;> constructor <;> intro h <;> linarith
    rw [upliftThreshold_def, hset, csInf_Ioi]
  have hxie_half : exactThreshold Uset μ uHat (1 / 2) = 1 := by
    have hset : {u ∈ Uset | tailProb μ uHat u = 1 / 2} = {1} := by
      ext u; simp only [Set.mem_ofPred_eq, Uset, Set.mem_insert_iff, Set.mem_singleton_iff,
        tailProb_def, htail]
      constructor
      · rintro ⟨rfl | rfl | rfl, h⟩ <;> norm_num at h
        rfl
      · rintro rfl; norm_num
    rw [exactThreshold_def, hset, csInf_singleton]
  have hxi_quarter : upliftThreshold μ uHat (1 / 4) = 1 := by
    have hset : {ξ : ℝ | μ.real {b | ξ ≤ uHat b} ≤ 1 / 4} = Set.Ioi (1 : ℝ) := by
      ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, htail]
      split_ifs <;> constructor <;> intro h <;> linarith
    rw [upliftThreshold_def, hset, csInf_Ioi]
  have hnext_quarter : nextRank Rset (1 / 4) = 1 / 2 := by
    have hset : {r' ∈ Rset | (1 / 4 : ℝ) ≤ r'} = {1 / 2, 1} := by
      ext r'; simp only [Set.mem_ofPred_eq, Rset, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, h⟩ <;> norm_num at h
        · left; rfl
        · right; rfl
      · rintro (rfl | rfl) <;> norm_num
    rw [nextRank_def, hset]
    exact le_antisymm
      (csInf_le ⟨0, fun x hx ↦ by rcases hx with rfl | rfl <;> norm_num⟩ (by simp))
      (le_csInf ⟨1 / 2, by simp⟩ fun x hx ↦ by rcases hx with rfl | rfl <;> norm_num)
  have hvn_quarter : normUpliftCurve μ uHat uHat (1 / 4) = 1 / 2 := by
    rw [normUpliftCurve_eq_real μ uHat hu_meas ⟨by norm_num, by norm_num⟩, hxi_quarter,
      integral_uniformBoolMeasure]; simp [uHat]
  have hvn_half : normUpliftCurve μ uHat uHat (1 / 2) = 0 := by
    rw [normUpliftCurve_eq_real μ uHat hu_meas ⟨by norm_num, by norm_num⟩, hxi_half,
      integral_uniformBoolMeasure]; simp [uHat]
  have hrank_true : tailRank μ uHat true = 1 / 2 := by
    simp only [tailRank_def, htail, uHat, ↓reduceIte]; norm_num
  have hvnx_true : normUpliftCurveX μ uHat uHat true = 1 / 2 := by
    rw [normUpliftCurveX_def, integral_uniformBoolMeasure]; simp [uHat]
  have hfalse_mass : μ.real {false} = 1 / 2 := by
    rw [show μ = uniformBoolMeasure from rfl, uniformBoolMeasure_real_apply]
    norm_num
  have htrue_mass : μ.real {true} = 1 / 2 := by
    rw [show μ = uniformBoolMeasure from rfl, uniformBoolMeasure_real_apply]
    norm_num
  refine ⟨μ, ‹_›, uHat, uHat, Uset, Rset, hfalse_mass, htrue_mass, rfl, rfl, rfl, hrange_uHat,
    rfl, rfl, hgrow, ⟨hxi_half, hxie_half, by linarith⟩,
    ⟨hxi_quarter, by rw [hnext_quarter, hxi_half], ?_⟩,
    ⟨hvn_quarter, by rw [hnext_quarter, hvn_half], ?_⟩,
    ⟨by rw [hrank_true, hvn_half], hvnx_true, by rw [hrank_true, hvn_half, hvnx_true]; norm_num⟩⟩
  · rw [hxi_quarter, hnext_quarter, hxi_half]; norm_num
  · rw [hvn_quarter, hnext_quarter, hvn_half]; norm_num

/-! #### Exact Fiber-Threshold Regime -/

private theorem upliftSublevel_eq_exactThreshold_le_of_mem {μ : Measure X} [IsFiniteMeasure μ]
    {U : X → ℝ} {Uset : Set ℝ} (hrange : Set.range U ⊆ Uset) (hbdd : BddBelow Uset) {r : ℝ}
    (hmem : exactThreshold Uset μ U r ∈ {u ∈ Uset | tailProb μ U u = r}) :
    upliftSublevel μ U r = {x | exactThreshold Uset μ U r ≤ U x} := by
  ext x; simp only [mem_upliftSublevel_iff, Set.mem_ofPred_eq]
  constructor
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · by_contra hgt; push Not at hgt
      have hge : r ≤ tailProb μ U (U x) := by rw [← hmem.2]; exact antitone_tailProb μ U hgt.le
      linarith
    · exact csInf_le (hbdd.mono fun _ hy ↦ hy.1) ⟨hrange ⟨x, rfl⟩, heq⟩
  · intro hge; exact (antitone_tailProb μ U hge).trans_eq hmem.2

/-- Exact sublevel representation via `exactThreshold` when $\mathcal{U}$ is compact, contains
$\mathrm{range}(U)$, and $T$ is continuous on $\mathcal{U}$. -/
theorem upliftSublevel_eq_exactThreshold_le (μ : Measure X) [IsFiniteMeasure μ] {U : X → ℝ}
    {Uset : Set ℝ} (hrange : Set.range U ⊆ Uset) (hcomp : IsCompact Uset)
    (hcont : ContinuousOn (tailProb μ U) Uset) {r : ℝ} (hr : r ∈ tailProb μ U '' Uset) :
    upliftSublevel μ U r = {x | exactThreshold Uset μ U r ≤ U x} := by
  obtain ⟨u₀, hu₀U, hu₀r⟩ := hr
  have hcl_fiber : IsClosed {u ∈ Uset | tailProb μ U u = r} :=
    hcont.preimage_isClosed_of_isClosed hcomp.isClosed isClosed_singleton
  have hmem : exactThreshold Uset μ U r ∈ {u ∈ Uset | tailProb μ U u = r} :=
    hcl_fiber.csInf_mem ⟨u₀, hu₀U, hu₀r⟩ (hcomp.bddBelow.mono fun _ hy ↦ hy.1)
  exact upliftSublevel_eq_exactThreshold_le_of_mem hrange hcomp.bddBelow hmem

/-- Finite-range specialization of `upliftSublevel_eq_exactThreshold_le`. -/
theorem upliftSublevel_eq_exactThreshold_le_of_finite_range (μ : Measure X) [IsFiniteMeasure μ]
    {U : X → ℝ} (hfin : (Set.range U).Finite) (u_max : ℝ) {r : ℝ}
    (hr : r ∈ tailProb μ U '' (Set.range U ∪ {u_max})) :
    upliftSublevel μ U r =
      {x | exactThreshold (Set.range U ∪ {u_max}) μ U r ≤ U x} := by
  have hfinU : (Set.range U ∪ {u_max}).Finite := hfin.union (Set.finite_singleton u_max)
  exact upliftSublevel_eq_exactThreshold_le μ Set.subset_union_left hfinU.isCompact
    (hfinU.continuousOn (tailProb μ U)) hr

/-- Repaired step-invariance $\mathrm{V_{N,e}}(r) = \mathrm{V_{N,e}}(N(r))$ for all $r \in [0, 1]$.
-/
theorem normUpliftCurveExact_eq_nextRank {Rset Uset : Set ℝ} (hcl : IsClosed Rset)
    (hsub : Rset ⊆ Set.Icc 0 1) (h1 : (1 : ℝ) ∈ Rset) (μ : Measure X) (τ uHat : X → ℝ)
    {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    normUpliftCurveExact Rset Uset μ τ uHat r =
      normUpliftCurveExact Rset Uset μ τ uHat (nextRank Rset r) := by
  have hmem : nextRank Rset r ∈ Rset := (nextRank_mem_of_le_one hcl hsub h1 hr.2).1
  rw [normUpliftCurveExact_def, normUpliftCurveExact_def, nextRank_eq_self hsub hmem]

/-- Repaired feature-indexed equivalence $\mathrm{V_{N,e}}(R(x)) = \mathrm{V_N^{\mathcal{X}}}(x)$
for compact $\mathcal{U}$ with $T$ continuous on $\mathcal{U}$. -/
theorem normUpliftCurveExact_tailRank_eq_normUpliftCurveX (μ : Measure X) [IsProbabilityMeasure μ]
    (τ : X → ℝ) {uHat : X → ℝ} (hu : Measurable uHat) {Uset Rset : Set ℝ}
    (hrange : Set.range uHat ⊆ Uset) (hcomp : IsCompact Uset)
    (hcont : ContinuousOn (tailProb μ uHat) Uset)
    (hRset_sub : Rset ⊆ Set.Icc 0 1) (hRset_eq : Rset = tailProb μ uHat '' Uset) (x : X) :
    normUpliftCurveExact Rset Uset μ τ uHat (tailRank μ uHat x) =
      normUpliftCurveX μ τ uHat x := by
  have hrx_img : tailRank μ uHat x ∈ tailProb μ uHat '' Uset :=
    ⟨uHat x, hrange ⟨x, rfl⟩, rfl⟩
  have hrx_R : tailRank μ uHat x ∈ Rset := hRset_eq ▸ hrx_img
  rw [normUpliftCurveExact_def, nextRank_eq_self hRset_sub hrx_R,
    ← upliftSublevel_eq_exactThreshold_le μ hrange hcomp hcont hrx_img, normUpliftCurveX_def]
  exact integral_congr_ae
    (indicator_ae_eq_of_ae_eq_set (upliftSublevel_tailProb_ae_eq μ hu (uHat x)))

/-- Repaired feature-indexed equivalence $\mathrm{V_{N,e}}(R(x)) = \mathrm{V_N^{\mathcal{X}}}(x)$
for any finite-range measurable uplift model. -/
theorem normUpliftCurveExact_tailRank_eq_normUpliftCurveX_of_finite_range (μ : Measure X)
    [IsProbabilityMeasure μ] (τ : X → ℝ) {uHat : X → ℝ} (hu : Measurable uHat)
    (hfin : (Set.range uHat).Finite) (u_max : ℝ) :
    let Uset := Set.range uHat ∪ {u_max}
    let Rset := tailProb μ uHat '' Uset
    ∀ x : X, normUpliftCurveExact Rset Uset μ τ uHat (tailRank μ uHat x) =
      normUpliftCurveX μ τ uHat x := by
  intro Uset Rset x
  have hfinU : Uset.Finite := hfin.union (Set.finite_singleton u_max)
  have hRsub : Rset ⊆ Set.Icc 0 1 := by
    rintro _ ⟨u, _, rfl⟩
    exact ⟨measureReal_nonneg, measureReal_mono (Set.subset_univ _) |>.trans_eq probReal_univ⟩
  exact normUpliftCurveExact_tailRank_eq_normUpliftCurveX μ τ hu Set.subset_union_left
    hfinU.isCompact (hfinU.continuousOn (tailProb μ uHat)) hRsub rfl x

/-! #### Atomless Connected-Range Regime -/

/-- On $[0, 1]$, `nextRank (Set.Icc 0 1)` is the identity. -/
theorem nextRank_Icc_zero_one {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    nextRank (Set.Icc 0 1) r = r :=
  nextRank_eq_self Set.Subset.rfl hr

private theorem atomless_Icc_lt {μ : Measure X} [IsProbabilityMeasure μ] {uHat : X → ℝ}
    (hatom : ∀ u : ℝ, μ {x | uHat x = u} = 0) {a b : ℝ} (hrange : Set.range uHat = Set.Icc a b) :
    a < b := by
  have hne : (Set.range uHat).Nonempty := by
    have huniv_ne : (Set.univ : Set X).Nonempty :=
      nonempty_of_measureReal_ne_zero (measureReal_univ_ne_zero (μ := μ))
    rw [← Set.image_univ]; exact huniv_ne.image uHat
  rw [hrange] at hne
  rcases lt_or_eq_of_le (Set.nonempty_Icc.mp hne) with hlt | rfl
  · exact hlt
  · exfalso
    have huniv : {x | uHat x = a} = Set.univ := by
      ext x
      have hx : uHat x ∈ Set.Icc a a := hrange ▸ Set.mem_range_self x
      simpa using hx
    have h1 : μ {x | uHat x = a} = 1 := by rw [huniv, measure_univ]
    rw [hatom a] at h1; exact zero_ne_one h1

private theorem tailProb_Icc_endpoints {μ : Measure X} [IsProbabilityMeasure μ] {uHat : X → ℝ}
    (hatom : ∀ u : ℝ, μ {x | uHat x = u} = 0) {a b : ℝ} (hrange : Set.range uHat = Set.Icc a b) :
    tailProb μ uHat a = 1 ∧ tailProb μ uHat b = 0 := by
  have hmem : ∀ x, uHat x ∈ Set.Icc a b := fun x ↦ hrange ▸ Set.mem_range_self x
  constructor
  · have huniv : {x | a ≤ uHat x} = Set.univ := Set.eq_univ_of_forall fun x ↦ (hmem x).1
    simp [tailProb_def, huniv]
  · have heq : {x | b ≤ uHat x} = {x | uHat x = b} := by
      ext x; exact ⟨fun h ↦ le_antisymm (hmem x).2 h, fun h ↦ h.symm.le⟩
    rw [tailProb_def, heq, (measureReal_eq_zero_iff (measure_ne_top μ _)).mpr (hatom b)]

private theorem image_tailProb_Icc_eq {μ : Measure X} [IsProbabilityMeasure μ] {uHat : X → ℝ}
    (hu : Measurable uHat) (hatom : ∀ u : ℝ, μ {x | uHat x = u} = 0) {a b : ℝ}
    (hrange : Set.range uHat = Set.Icc a b) :
    tailProb μ uHat '' Set.Icc a b = Set.Icc 0 1 := by
  have hab : a ≤ b := (atomless_Icc_lt hatom hrange).le
  obtain ⟨hta, htb⟩ := tailProb_Icc_endpoints hatom hrange
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_, _, rfl⟩
    exact ⟨measureReal_nonneg, measureReal_mono (Set.subset_univ _) |>.trans_eq probReal_univ⟩
  · have hivt := intermediate_value_Icc' hab
      (continuous_tailProb_of_atomless μ hu hatom).continuousOn
    rwa [htb, hta] at hivt

/-- In the atomless connected-range strictly-antitone regime, $\xi(r) = \xi_e(r)$ holds for all
$r \in [0, 1)$. -/
theorem upliftThreshold_eq_exactThreshold_of_atomless_Icc (μ : Measure X) [IsProbabilityMeasure μ]
    {uHat : X → ℝ} (hu : Measurable uHat) (hatom : ∀ u : ℝ, μ {x | uHat x = u} = 0)
    {a b u_max : ℝ} (humax : b < u_max) (hrange : Set.range uHat = Set.Icc a b)
    (hstrict : StrictAntiOn (tailProb μ uHat) (Set.Icc a b)) {r : ℝ} (hr : r ∈ Set.Ico 0 1) :
    upliftThreshold μ uHat r = exactThreshold (Set.Icc a b ∪ {u_max}) μ uHat r := by
  have hlt_ab : a < b := atomless_Icc_lt hatom hrange
  obtain ⟨hta, _⟩ := tailProb_Icc_endpoints hatom hrange
  have himg : r ∈ tailProb μ uHat '' Set.Icc a b := by
    rw [image_tailProb_Icc_eq hu hatom hrange]; exact ⟨hr.1, hr.2.le⟩
  obtain ⟨u_r, hu_r_mem, hu_r_eq⟩ := himg
  have ha_lt_ur : a < u_r := by
    refine lt_of_le_of_ne hu_r_mem.1 fun heq ↦ ?_
    have : r = 1 := by rw [← hu_r_eq, ← heq, hta]
    linarith [hr.2]
  have hexact : exactThreshold (Set.Icc a b ∪ {u_max}) μ uHat r = u_r := by
    rw [exactThreshold_def]
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨a, fun y hy ↦ by
        rcases hy.1 with hyIcc | hy_max
        · exact hyIcc.1
        · rw [Set.mem_singleton_iff.mp hy_max]; linarith⟩ ⟨Set.mem_union_left _ hu_r_mem, hu_r_eq⟩
    · refine le_csInf ⟨u_r, Set.mem_union_left _ hu_r_mem, hu_r_eq⟩ fun y hy ↦ ?_
      rcases hy.1 with hyIcc | hy_max
      · by_contra hlt; push Not at hlt
        linarith [hstrict hyIcc hu_r_mem hlt, hy.2, hu_r_eq]
      · rw [Set.mem_singleton_iff.mp hy_max]; exact le_trans hu_r_mem.2 humax.le
  have hset : {ξ : ℝ | μ.real {x | ξ ≤ uHat x} ≤ r} = Set.Ici u_r := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_Ici, ← tailProb_def]
    constructor
    · intro hle
      by_contra hlt; push Not at hlt
      let u' := max a ξ
      have hu'_mem : u' ∈ Set.Icc a b :=
        ⟨le_max_left a ξ, max_le hlt_ab.le (le_trans hlt.le hu_r_mem.2)⟩
      have hgt : r < tailProb μ uHat u' :=
        hu_r_eq ▸ hstrict hu'_mem hu_r_mem (max_lt ha_lt_ur hlt)
      linarith [antitone_tailProb μ uHat (le_max_right a ξ)]
    · intro hge; exact (antitone_tailProb μ uHat hge).trans_eq hu_r_eq
  rw [upliftThreshold_def, hset, csInf_Ici, hexact]

/-- In the connected-range strictly-antitone regime, $\xi_e(R(x)) = \widehat{u}(x)$. -/
theorem exactThreshold_tailRank_eq_of_Icc (μ : Measure X) {uHat : X → ℝ}
    {a b u_max : ℝ} (humax : b < u_max) (hrange : Set.range uHat = Set.Icc a b)
    (hstrict : StrictAntiOn (tailProb μ uHat) (Set.Icc a b)) (x : X) :
    exactThreshold (Set.Icc a b ∪ {u_max}) μ uHat (tailRank μ uHat x) = uHat x := by
  have hx_mem : uHat x ∈ Set.Icc a b := hrange ▸ Set.mem_range_self x
  rw [exactThreshold_def]
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨a, fun y hy ↦ by
      rcases hy.1 with hyIcc | hy_max
      · exact hyIcc.1
      · rw [Set.mem_singleton_iff.mp hy_max]; linarith [hx_mem.1, hx_mem.2]⟩
      ⟨Set.mem_union_left _ hx_mem, rfl⟩
  · refine le_csInf ⟨uHat x, Set.mem_union_left _ hx_mem, rfl⟩ fun y hy ↦ ?_
    rcases hy.1 with hyIcc | hy_max
    · by_contra hlt; push Not at hlt
      have hgt := hstrict hyIcc hx_mem hlt
      rw [tailProb_apply_self] at hgt; linarith [hy.2]
    · rw [Set.mem_singleton_iff.mp hy_max]; exact le_trans hx_mem.2 humax.le

/-- Equivalence of all five indicator functions in the atomless connected-range strictly-antitone
regime. -/
theorem indicator_sublevel_eq_of_atomless_Icc (μ : Measure X) [IsProbabilityMeasure μ]
    {uHat : X → ℝ} (hu : Measurable uHat) (hatom : ∀ u : ℝ, μ {x | uHat x = u} = 0)
    {a b u_max : ℝ} (humax : b < u_max) (hrange : Set.range uHat = Set.Icc a b)
    (hstrict : StrictAntiOn (tailProb μ uHat) (Set.Icc a b)) (f : X → ℝ) (x x' : X) :
    let Rset := Set.Icc (0 : ℝ) 1
    let Uset := Set.Icc a b ∪ {u_max}
    let OX := upliftSublevel μ uHat
    let rx := minRank Rset OX x
    (OX rx).indicator f x' = {x'' | minRank Rset OX x'' ≤ rx}.indicator f x' ∧
      {x'' | minRank Rset OX x'' ≤ rx}.indicator f x' =
        {x'' | exactThreshold Uset μ uHat rx ≤ uHat x''}.indicator f x' ∧
      {x'' | exactThreshold Uset μ uHat rx ≤ uHat x''}.indicator f x' =
        {x'' | upliftThresholdEReal μ uHat rx ≤ (uHat x'' : EReal)}.indicator f x' ∧
      {x'' | upliftThresholdEReal μ uHat rx ≤ (uHat x'' : EReal)}.indicator f x' =
        {x'' | uHat x ≤ uHat x''}.indicator f x' := by
  intro Rset Uset OX rx
  have hab : a ≤ b := (atomless_Icc_lt hatom hrange).le
  have hrange_R : Set.range (fun z ↦ tailProb μ uHat (uHat z)) ⊆ Rset :=
    fun _ ⟨z, hz⟩ ↦ hz ▸ tailRank_mem_Icc μ uHat z
  have hrx_eq : rx = tailRank μ uHat x := (minRank_upliftSublevel_eq_tailRank μ uHat hrange_R x).1
  have hrz_eq : ∀ z, minRank Rset OX z = tailRank μ uHat z :=
    fun z ↦ (minRank_upliftSublevel_eq_tailRank μ uHat hrange_R z).1
  have hexact_x : exactThreshold Uset μ uHat rx = uHat x := by
    rw [hrx_eq]; exact exactThreshold_tailRank_eq_of_Icc μ humax hrange hstrict x
  have hset1 : OX rx = {x'' | minRank Rset OX x'' ≤ rx} := by ext z; simp [OX, hrz_eq z]
  have hset2 : {x'' | minRank Rset OX x'' ≤ rx} = {x'' | uHat x ≤ uHat x''} := by
    ext z; simp only [Set.mem_ofPred_eq, hrz_eq z, hrx_eq, ← tailProb_apply_self]
    have hx_mem : uHat x ∈ Set.Icc a b := hrange ▸ Set.mem_range_self x
    have hz_mem : uHat z ∈ Set.Icc a b := hrange ▸ Set.mem_range_self z
    constructor
    · intro hle; by_contra hlt; push Not at hlt
      exact not_lt_of_ge hle (hstrict hz_mem hx_mem hlt)
    · exact fun hge ↦ antitone_tailProb μ uHat hge
  have hset3 : {x'' | exactThreshold Uset μ uHat rx ≤ uHat x''} = {x'' | uHat x ≤ uHat x''} := by
    simp_rw [hexact_x]
  have hset4 : {x'' | upliftThresholdEReal μ uHat rx ≤ (uHat x'' : EReal)} =
      {x'' | uHat x ≤ uHat x''} := by
    have hx_mem : uHat x ∈ Set.Icc a b := hrange ▸ Set.mem_range_self x
    rcases eq_or_lt_of_le hx_mem.1 with ha_eq | ha_lt
    · have hrx1 : rx = 1 := by
        rw [hrx_eq, ← tailProb_apply_self, ← ha_eq, (tailProb_Icc_endpoints hatom hrange).1]
      rw [hrx1, upliftThresholdEReal_one, ← ha_eq]; ext z
      have hz_mem : uHat z ∈ Set.Icc a b := hrange ▸ Set.mem_range_self z
      simp [hz_mem.1]
    · have hrx_lt1 : rx < 1 := by
        rw [hrx_eq, ← tailProb_apply_self, ← (tailProb_Icc_endpoints hatom hrange).1]
        exact hstrict ⟨le_rfl, hab⟩ hx_mem ha_lt
      have hrx_Ico : rx ∈ Set.Ico 0 1 := ⟨hrx_eq ▸ tailRank_nonneg μ uHat x, hrx_lt1⟩
      have hbdd : BddAbove (Set.range uHat) := by rw [hrange]; exact bddAbove_Icc
      rw [upliftThresholdEReal_eq_coe_of_bddAbove μ hbdd hrx_Ico,
        upliftThreshold_eq_exactThreshold_of_atomless_Icc μ hu hatom humax hrange hstrict hrx_Ico,
        hexact_x]
      simp_rw [EReal.coe_le_coe_iff]
  rw [hset1, hset2, hset3, hset4]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Repaired feature-indexed equivalence $\mathrm{V_N}(R(x)) = \mathrm{V_N^{\mathcal{X}}}(x)$ for
`normUpliftCurve` in the atomless connected-range strictly-antitone regime. -/
theorem normUpliftCurve_tailRank_eq_normUpliftCurveX_of_atomless_Icc (μ : Measure X)
    [IsProbabilityMeasure μ] (τ : X → ℝ) {uHat : X → ℝ} (hu : Measurable uHat)
    (hatom : ∀ u : ℝ, μ {x | uHat x = u} = 0) {a b : ℝ}
    (hrange : Set.range uHat = Set.Icc a b)
    (hstrict : StrictAntiOn (tailProb μ uHat) (Set.Icc a b)) (x : X) :
    normUpliftCurve μ τ uHat (tailRank μ uHat x) = normUpliftCurveX μ τ uHat x := by
  have hrange_R : Set.range (fun z ↦ tailProb μ uHat (uHat z)) ⊆ Set.Icc (0 : ℝ) 1 :=
    fun _ ⟨z, hz⟩ ↦ hz ▸ tailRank_mem_Icc μ uHat z
  have hrx : tailRank μ uHat x = minRank (Set.Icc 0 1) (upliftSublevel μ uHat) x :=
    (minRank_upliftSublevel_eq_tailRank μ uHat hrange_R x).1.symm
  rw [hrx, normUpliftCurve_def, normUpliftCurveX_def]
  congr 1; ext x'
  exact (indicator_sublevel_eq_of_atomless_Icc μ hu hatom (lt_add_one b) hrange
    hstrict τ x x').2.2.2

/-! #### Unconditional AUNUC Equivalence (Fubini + Threshold-Tail Identity) -/

private noncomputable def strictTail (μ : Measure X) (uHat : X → ℝ) (x : X) : ℝ :=
  μ.real {y | uHat x < uHat y}

private theorem measurable_strictTail (μ : Measure X) [IsFiniteMeasure μ] {uHat : X → ℝ}
    (hu : Measurable uHat) :
    Measurable (strictTail μ uHat) := by
  let g : ℝ → ℝ := fun u ↦ μ.real {y | u < uHat y}
  have hg_anti : Antitone g :=
    fun _ _ hle ↦ measureReal_mono fun _ hy ↦ lt_of_le_of_lt hle (Set.mem_ofPred_eq.mp hy)
  exact hg_anti.measurable.comp hu

/-- Universal Fubini representation of `aunuc` on $[0, 1]$: for every probability space, measurable
$\widehat{u}$, integrable $\tau$, and $p \in [0, 1]$,
$\mathrm{AUNUC}(p) = \int_X \max(0, p - \mathbb{P}(\widehat{u} > \widehat{u}(x')))\,\tau(x')\,
\mathrm{d}\mu(x')$. -/
theorem aunuc_eq_integral_max_sub_strictTail (μ : Measure X) [IsProbabilityMeasure μ]
    {τ uHat : X → ℝ} (hτ : Integrable τ μ) (hu : Measurable uHat) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) :
    aunuc μ τ uHat p =
      ∫ x', max 0 (p - μ.real {y | uHat x' < uHat y}) * τ x' ∂μ := by
  let ν := volume.restrict (Set.Ioo 0 p)
  have _ : IsFiniteMeasure ν := by
    constructor; rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top
  let S : Set (ℝ × X) := {q | strictTail μ uHat q.2 ≤ q.1}
  have hS_meas : MeasurableSet S :=
    measurableSet_le ((measurable_strictTail μ hu).comp measurable_snd) measurable_fst
  let F : ℝ × X → ℝ := S.indicator fun q ↦ τ q.2
  have hF_int : Integrable F (ν.prod μ) := (hτ.comp_snd ν).indicator hS_meas
  have hIoo_eq : aunuc μ τ uHat p = ∫ r, (∫ x', F (r, x') ∂μ) ∂ν := by
    rw [aunuc_def, ← setIntegral_congr_set Ioo_ae_eq_Icc]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr01 : r ∈ Set.Ioo 0 1 := ⟨hr.1, lt_of_lt_of_le hr.2 hp.2⟩
    rw [normUpliftCurve_eq_real μ τ hu hr01]
    congr 1; ext x'
    have hiff := upliftThreshold_le_uHat_iff μ hu hr01 x'
    by_cases hle : strictTail μ uHat x' ≤ r
    · rw [Set.indicator_of_mem (hiff.mpr hle)]
      have hm : (r, x') ∈ S := hle
      exact (Set.indicator_of_mem hm (fun q ↦ τ q.2)).symm
    · rw [Set.indicator_of_notMem (mt hiff.mp hle)]
      have hnm : (r, x') ∉ S := hle
      exact (Set.indicator_of_notMem hnm (fun q ↦ τ q.2)).symm
  rw [hIoo_eq, integral_integral_swap (f := fun r x' ↦ F (r, x')) hF_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_)
  change (∫ r, F (r, x') ∂ν) = max 0 (p - strictTail μ uHat x') * τ x'
  have hinner : (∫ r, F (r, x') ∂ν) =
      ∫ r in Set.Ioo 0 p, (Set.Ici (strictTail μ uHat x')).indicator (fun _ ↦ τ x') r := rfl
  rw [hinner, setIntegral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul]
  congr 1
  have hst_nonneg : 0 ≤ strictTail μ uHat x' := measureReal_nonneg
  rcases eq_or_lt_of_le hst_nonneg with hst0 | hst_pos
  · have hinter : Set.Ioo 0 p ∩ Set.Ici (strictTail μ uHat x') = Set.Ioo 0 p := by
      rw [← hst0]; exact Set.inter_eq_left.mpr fun _ hr ↦ hr.1.le
    rw [hinter, Real.volume_real_Ioo_of_le hp.1, ← hst0, sub_zero, max_eq_right hp.1]
  · rcases le_or_gt (strictTail μ uHat x') p with hle | hgt
    · have hinter : Set.Ioo 0 p ∩ Set.Ici (strictTail μ uHat x') =
          Set.Ico (strictTail μ uHat x') p := by
        ext r; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ico]
        exact ⟨fun ⟨⟨_, hrp⟩, hge⟩ ↦ ⟨hge, hrp⟩,
          fun ⟨hge, hrp⟩ ↦ ⟨⟨lt_of_lt_of_le hst_pos hge, hrp⟩, hge⟩⟩
      rw [hinter, Real.volume_real_Ico_of_le hle, max_eq_right (sub_nonneg.mpr hle)]
    · have hinter : Set.Ioo 0 p ∩ Set.Ici (strictTail μ uHat x') = ∅ := by
        ext r; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ici, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hr hge; linarith [hr.2]
      rw [hinter, measureReal_empty, max_eq_left (sub_nonpos.mpr hgt.le)]

/-- Unconditional equivalence $\mathrm{AUNUC}(R(x)) = \mathrm{AUNUC^{\mathcal{X}}}(x)$: for every
probability space $(X, \mu)$, every measurable $\widehat{u} : X \to \mathbb{R}$ (including laws
with atoms and ties), every $\mu$-integrable $\tau : X \to \mathbb{R}$, and every $x \in X$,
$\mathrm{AUNUC}(\mathrm{tailRank}_\mu(\widehat{u}, x)) = \mathrm{AUNUC^{\mathcal{X}}}(x)$. -/
theorem aunuc_tailRank_eq_aunucX (μ : Measure X) [IsProbabilityMeasure μ]
    {τ uHat : X → ℝ} (hτ : Integrable τ μ) (hu : Measurable uHat) (x : X) :
    aunuc μ τ uHat (tailRank μ uHat x) = aunucX μ τ uHat x := by
  rw [aunuc_eq_integral_max_sub_strictTail μ hτ hu (tailRank_mem_Icc μ uHat x)]
  let Tprod : Set (X × X) := {q | uHat x ≤ uHat q.1 ∧ uHat q.1 ≤ uHat q.2}
  have hT_meas : MeasurableSet Tprod :=
    (measurableSet_le measurable_const (hu.comp measurable_fst)).inter
      (measurableSet_le (hu.comp measurable_fst) (hu.comp measurable_snd))
  let G : X × X → ℝ := Tprod.indicator fun q ↦ τ q.2
  have hG_int : Integrable G (μ.prod μ) := (hτ.comp_snd μ).indicator hT_meas
  have haunucX_eq : aunucX μ τ uHat x = ∫ z, (∫ x', G (z, x') ∂μ) ∂μ := by
    rw [aunucX_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    change {x'' | uHat x ≤ uHat x''}.indicator (normUpliftCurveX μ τ uHat) z =
      ∫ x', G (z, x') ∂μ
    by_cases hz : uHat x ≤ uHat z
    · rw [Set.indicator_of_mem hz, normUpliftCurveX_def]
      congr 1; ext x'
      by_cases hx' : uHat z ≤ uHat x'
      · rw [Set.indicator_of_mem hx']
        have hm : (z, x') ∈ Tprod := ⟨hz, hx'⟩
        exact (Set.indicator_of_mem hm (fun q ↦ τ q.2)).symm
      · rw [Set.indicator_of_notMem hx']
        have hnm : (z, x') ∉ Tprod := fun h ↦ hx' h.2
        exact (Set.indicator_of_notMem hnm (fun q ↦ τ q.2)).symm
    · rw [Set.indicator_of_notMem hz]
      have h0 : ∀ x', G (z, x') = 0 := fun x' ↦
        Set.indicator_of_notMem (by intro h; exact hz h.1 : (z, x') ∉ Tprod) (fun q ↦ τ q.2)
      simp [h0]
  rw [haunucX_eq, integral_integral_swap (f := fun z x' ↦ G (z, x')) hG_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_)
  change max 0 (tailRank μ uHat x - μ.real {y | uHat x' < uHat y}) * τ x' =
    ∫ z, G (z, x') ∂μ
  have hinner : (∫ z, G (z, x') ∂μ) =
      ∫ z, {z' | uHat x ≤ uHat z' ∧ uHat z' ≤ uHat x'}.indicator (fun _ ↦ τ x') z ∂μ := rfl
  have hmeas_z : MeasurableSet {z' | uHat x ≤ uHat z' ∧ uHat z' ≤ uHat x'} :=
    (hu measurableSet_Ici).inter (hu measurableSet_Iic)
  rw [hinner, integral_indicator hmeas_z, setIntegral_const, smul_eq_mul]
  congr 1
  rcases le_or_gt (uHat x) (uHat x') with hle | hgt
  · have hsub : {y | uHat x' < uHat y} ⊆ {y | uHat x ≤ uHat y} :=
      fun y hy ↦ le_trans hle (Set.mem_ofPred_eq.mp hy).le
    have hdiff : {y | uHat x ≤ uHat y} \ {y | uHat x' < uHat y} =
        {z' | uHat x ≤ uHat z' ∧ uHat z' ≤ uHat x'} := by
      ext y; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
    have hst_le : μ.real {y | uHat x' < uHat y} ≤ tailRank μ uHat x := measureReal_mono hsub
    rw [← hdiff, measureReal_sdiff hsub (hu measurableSet_Ioi),
      max_eq_right (sub_nonneg.mpr hst_le), tailRank_def]
  · have hsub : {y | uHat x ≤ uHat y} ⊆ {y | uHat x' < uHat y} :=
      fun y hy ↦ lt_of_lt_of_le hgt (Set.mem_ofPred_eq.mp hy)
    have hemp : {z' | uHat x ≤ uHat z' ∧ uHat z' ≤ uHat x'} = ∅ := by
      ext z'; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; linarith
    have htr_le : tailRank μ uHat x ≤ μ.real {y | uHat x' < uHat y} := measureReal_mono hsub
    rw [hemp, measureReal_empty, max_eq_left (sub_nonpos.mpr htr_le)]

/-- Alternative sublevel-integral formulation of `aunuc`: for every
$r \in \mathrm{range}(\mathrm{tailRank}_\mu(\widehat{u})) \cup \{0, 1\}$,
$\mathrm{AUNUC}(r) = \int_{\mathcal{O}_{\mathcal{X}}(r)} \mathrm{V_N^{\mathcal{X}}}(x)\,
\mathrm{d}\mu(x)$. -/
theorem aunuc_eq_setIntegral_upliftSublevel (μ : Measure X) [IsProbabilityMeasure μ]
    {τ uHat : X → ℝ} (hτ : Integrable τ μ) (hu : Measurable uHat) {r : ℝ}
    (hr : r ∈ Set.range (tailRank μ uHat) ∪ ({0, 1} : Set ℝ)) :
    aunuc μ τ uHat r = ∫ x in upliftSublevel μ uHat r, normUpliftCurveX μ τ uHat x ∂μ := by
  rcases hr with ⟨x, rfl⟩ | hr01
  · rw [aunuc_tailRank_eq_aunucX μ hτ hu x, aunucX_eq_setIntegral μ τ hu x, ← tailProb_apply_self]
    exact (setIntegral_congr_set (upliftSublevel_tailProb_ae_eq μ hu (uHat x))).symm
  · rcases Set.mem_insert_iff.mp hr01 with rfl | hr1
    · rw [aunuc_zero]
      have h0 : μ (upliftSublevel μ uHat 0) = 0 := by
        rw [← measureReal_eq_zero_iff]
        exact measureReal_upliftSublevel μ hu (Set.mem_union_left _ (Set.mem_insert 0 _))
      rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure]
    · rw [Set.mem_singleton_iff.mp hr1]
      have huniv : upliftSublevel μ uHat 1 = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ tailRank_le_one μ uHat x
      rw [huniv, Measure.restrict_univ,
        aunuc_eq_integral_max_sub_strictTail μ hτ hu ⟨zero_le_one, le_rfl⟩]
      let T1 : Set (X × X) := {q | uHat q.1 ≤ uHat q.2}
      have hT1_meas : MeasurableSet T1 :=
        measurableSet_le (hu.comp measurable_fst) (hu.comp measurable_snd)
      let G1 : X × X → ℝ := T1.indicator fun q ↦ τ q.2
      have hG1_int : Integrable G1 (μ.prod μ) := (hτ.comp_snd μ).indicator hT1_meas
      have hrhs : (∫ z, normUpliftCurveX μ τ uHat z ∂μ) = ∫ z, (∫ x', G1 (z, x') ∂μ) ∂μ := rfl
      rw [hrhs, integral_integral_swap (f := fun z x' ↦ G1 (z, x')) hG1_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_)
      change max 0 (1 - μ.real {y | uHat x' < uHat y}) * τ x' = ∫ z, G1 (z, x') ∂μ
      have hinner : (∫ z, G1 (z, x') ∂μ) =
          ∫ z, (uHat ⁻¹' Set.Iic (uHat x')).indicator (fun _ ↦ τ x') z ∂μ := rfl
      rw [hinner, integral_indicator (hu measurableSet_Iic), setIntegral_const, smul_eq_mul]
      congr 1
      have hcompl : {y | uHat x' < uHat y}ᶜ = uHat ⁻¹' Set.Iic (uHat x') := by
        ext y; simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq,
          not_lt]
      have hIoi : MeasurableSet (Set.Ioi (uHat x')) := measurableSet_Ioi
      have hprob := probReal_compl_eq_one_sub (μ := μ) (hu hIoi)
      change μ.real {y | uHat x' < uHat y}ᶜ = 1 - μ.real {y | uHat x' < uHat y} at hprob
      rw [hcompl] at hprob
      rw [← hprob, max_eq_right measureReal_nonneg]

end UpliftLikeAndEquivalences

end Papers.arxiv_2107_00537
