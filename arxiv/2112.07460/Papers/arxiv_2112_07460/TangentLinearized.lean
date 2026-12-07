module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa M. Bednarczuk, Krzysztof W. Leśniewski,
   Krzysztof E. Rutkowski, "Abadie condition for infinite programming problems under Relaxed
   Constant Rank Constraint Qualification Plus", arXiv:2112.07460v5,
   https://arxiv.org/abs/2112.07460. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2112_07460.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Basis-Cone Counterexamples and Tangent / Linearized Cone Representations (`arXiv:2112.07460v5`)

This module formalizes Remark 1.2, Sergei Konyagin's `L^2([0, 1])` basis-cone counterexample
(Example 1.3, `\label{example:konyagin}`), the finite-dimensional orthant tangent cone calculation
(Example 2.4), Proposition 2.5 (`\label{proposition:representation_tangent}`), Fact 2.1
(`\label{fact:representation_bstar}`), Proposition 2.6
(`\label{proposition:representation_linearized}`), and the tangent-to-linearized inclusion and
finite-inactive `(H1)` bridge from Sections 1, 2, and 7 of Bednarczuk–Leśniewski–Rutkowski
(`arXiv:2112.07460v5`):

1. **Natural cones vs. basis cones (§1, Remark 1.2 & Example 1.3)**:
   `basisCone_ne_nonneg_cone_c` in `SequenceSpace.ConvergentSeq ℝ`, and Konyagin's theorem
   `konyagin_no_nonneg_cone_basis_Lp_Icc` with corollaries `basisCone_ne_nonneg_cone_Lp_Icc`,
   `basisCone_ne_nonpos_cone_Lp_Icc`, and `nonposBasisCone_ne_nonpos_cone_Lp_Icc` in `L^2([0, 1])`.
2. **Finite-dimensional nonpositive orthant (§2, Example 2.4)**:
   `posTangentConeAt_nonposOrthant_eq`, interior and frontier specializations, and `EuclideanSpace`.
3. **Tangent cone of a basis cone (§2, Prop. 2.5, `\label{proposition:representation_tangent}`)**:
   exact unconditional formula `posTangentConeAt_basisCone_eq` via `b.proj k z` and closedness.
4. **Coordinate-constraint derivatives (§2, Fact 2.1, `\label{fact:representation_bstar}`)**:
   `hasFDerivAt_coordConstraint`, `fderiv_coordConstraint`, and `hasSum_fderiv_coordConstraint`.
5. **Linearized cone representation and `(H1)` bridge (§2, Prop. 2.6 & §7)**:
   `linearizedCone_eq`, `linearizedCone_subset`, `linearizedCone_eq_of_union_eq_univ`,
   `posTangentConeAt_feasibleSet_subset_linearizedCone`, and `holdsConditionH1_of_finite_diff`.

## Source correspondence

Anchored to `atricle_arxiv.tex` (`arXiv:2112.07460v5`):
- Remark 1.2 (L217–224), Example 1.3 (`\label{example:konyagin}`, L228–233).
- Example 2.4 (L383–395), Proposition 2.5 (`\label{proposition:representation_tangent}`, L397–447).
- Fact 2.1 (`\label{fact:representation_bstar}`, L498–508), Proposition 2.6
  (`\label{proposition:representation_linearized}`, L595–621), §7 `(H1)` remark (L2058, L2268).

-/

@[expose] public section

namespace Papers.arxiv_2112_07460

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Remark 1.2 and Konyagin's `L^2([0, 1])` Counterexample (§1, Example 1.3) -/

section CounterexamplesToNaturalCones

/-- In `SequenceSpace.ConvergentSeq ℝ` (`c`), `{x | ∀ n, 0 ≤ x.1 n}` has nonempty interior. -/
theorem interior_nonneg_cone_c_nonempty :
    (interior {x : SequenceSpace.ConvergentSeq ℝ | ∀ n : ℕ, 0 ≤ x.1 n}).Nonempty := by
  refine ⟨SequenceSpace.cConstOne ℝ, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ?_)⟩
  refine ⟨1 / 2, by norm_num, fun y hy n ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hc : ‖(y - SequenceSpace.cConstOne ℝ).1 n‖ ≤ ‖y - SequenceSpace.cConstOne ℝ‖ :=
    lp.norm_apply_le_norm ENNReal.top_ne_zero (y - SequenceSpace.cConstOne ℝ).1 n
  have hsub : (y - SequenceSpace.cConstOne ℝ).1 n = y.1 n - 1 := by simp
  rw [hsub, Real.norm_eq_abs] at hc
  linarith [(abs_lt.mp (hc.trans_lt hy)).1]

/-- **Remark 1.2 (L217–224)**: in `SequenceSpace.ConvergentSeq ℝ`, no `basisCone b I₀ I₁` coincides
with the natural nonnegative cone `{x | ∀ n, 0 ≤ x.1 n}`. -/
theorem basisCone_ne_nonneg_cone_c
    (b : SchauderBasis ℝ (SequenceSpace.ConvergentSeq ℝ)) (I₀ I₁ : Set ℕ) :
    basisCone b I₀ I₁ ≠ {x : SequenceSpace.ConvergentSeq ℝ | ∀ n : ℕ, 0 ≤ x.1 n} := fun h ↦ by
  have hne := interior_nonneg_cone_c_nonempty
  rw [← h, interior_basisCone_eq_empty] at hne
  exact Set.not_nonempty_empty hne

private lemma sum_geometric_tenth_le_ninth (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 10 : ℝ≥0∞) ^ (k + 2) ≤ ENNReal.ofReal (1 / 9) := by
  have hreal : ∑ k ∈ Finset.range n, (1 / 10 : ℝ) ^ (k + 1) = (1 - (1 / 10 : ℝ) ^ n) / 9 := by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hle_real : ∑ k ∈ Finset.range n, (1 / 10 : ℝ) ^ (k + 2) ≤ 1 / 9 :=
    (Finset.sum_le_sum fun k _ ↦
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)).trans
      (hreal.trans_le (by linarith [show (0 : ℝ) ≤ (1 / 10 : ℝ) ^ n by positivity]))
  have hofReal : ENNReal.ofReal (∑ k ∈ Finset.range n, (1 / 10 : ℝ) ^ (k + 2)) =
      ∑ k ∈ Finset.range n, (1 / 10 : ℝ≥0∞) ^ (k + 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  exact hofReal ▸ ENNReal.ofReal_le_ofReal hle_real

private lemma exists_measurable_subset_small_measure {S : Set ℝ} (hS : MeasurableSet S)
    (hsub : S ⊆ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    ∃ M : Set ℝ, MeasurableSet M ∧ M ⊆ S ∧
      (volume.restrict (Set.Icc (0 : ℝ) 1) S ≠ 0 →
        0 < volume.restrict (Set.Icc (0 : ℝ) 1) M) ∧
      volume.restrict (Set.Icc (0 : ℝ) 1) M ≤ (1 / 10 : ℝ≥0∞) ^ (k + 2) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  by_cases h0 : μ S = 0
  · exact ⟨∅, MeasurableSet.empty, empty_subset _, fun h ↦ absurd h0 h, by simp⟩
  · let N : ℕ := 10 ^ (k + 2)
    have hN_pos : 0 < N := by positivity
    have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    let I : ℕ → Set ℝ := fun j ↦ Set.Icc ((j : ℝ) / (N : ℝ)) (((j : ℝ) + 1) / (N : ℝ))
    have hcover : S ⊆ ⋃ j ∈ Finset.range N, (S ∩ I j) := fun t ht ↦ by
      have htIcc := hsub ht
      rw [Set.mem_iUnion₂]
      by_cases ht1 : t = 1
      · refine ⟨N - 1, Finset.mem_range.mpr (Nat.sub_lt hN_pos zero_lt_one), ht, ?_⟩
        have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN_pos
        rw [ht1]
        exact ⟨(div_le_one hN_real).mpr (by linarith), by rw [hcast, div_self hN_real.ne']⟩
      · have ht_lt : t < 1 := lt_of_le_of_ne htIcc.2 ht1
        have hmul_nn : 0 ≤ t * (N : ℝ) := mul_nonneg htIcc.1 hN_real.le
        have hhi : t ≤ ((⌊t * (N : ℝ)⌋₊ : ℝ) + 1) / (N : ℝ) :=
          (le_div_iff₀ hN_real).mpr (Nat.lt_floor_add_one (t * (N : ℝ))).le
        exact ⟨⌊t * (N : ℝ)⌋₊, Finset.mem_range.mpr ((Nat.floor_lt hmul_nn).mpr (by nlinarith)),
          ht, (div_le_iff₀ hN_real).mpr (Nat.floor_le hmul_nn), hhi⟩
    have hex : ∃ j ∈ Finset.range N, μ (S ∩ I j) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : μ S ≤ ∑ j ∈ Finset.range N, μ (S ∩ I j) :=
        (measure_mono hcover).trans (measure_biUnion_finset_le (Finset.range N) fun j ↦ S ∩ I j)
      rw [Finset.sum_eq_zero hall, nonpos_iff_eq_zero] at hzero
      exact h0 hzero
    rcases hex with ⟨j, _, hj_ne⟩
    refine ⟨S ∩ I j, hS.inter isClosed_Icc.measurableSet, inter_subset_left,
      fun _ ↦ pos_iff_ne_zero.mpr hj_ne, ?_⟩
    calc μ (S ∩ I j)
        ≤ volume (I j) := (measure_mono inter_subset_right).trans (Measure.restrict_apply_le _ _)
      _ = ENNReal.ofReal ((((j : ℝ) + 1) / (N : ℝ)) - ((j : ℝ) / (N : ℝ))) := Real.volume_Icc
      _ = ENNReal.ofReal ((1 / 10 : ℝ) ^ (k + 2)) := by
          congr 1
          have hsub_eq : (((j : ℝ) + 1) / (N : ℝ)) - ((j : ℝ) / (N : ℝ)) = 1 / (N : ℝ) := by ring
          rw [hsub_eq]; simp [N, one_div, inv_pow]
      _ = (1 / 10 : ℝ≥0∞) ^ (k + 2) := by
          rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num

/-- **Example 1.3 (`\label{example:konyagin}`, Konyagin's observation, L228–233)**:
in `L^2([0, 1])` (`Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))`), there does not exist a sequence
`(f_k)_{k ∈ ℕ}` of nonnegative elements such that every `h ≥ 0` in `L^2([0, 1])` expands as a
convergent series `∑_{k ∈ ℕ} a_k f_k` with nonnegative scalar coefficients `a_k ≥ 0`. -/
theorem konyagin_no_nonneg_cone_basis_Lp_Icc :
    ¬ ∃ f : ℕ → Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∀ k : ℕ, 0 ≤ f k) ∧
      ∀ h : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)), 0 ≤ h →
        ∃ a : ℕ → ℝ, (∀ k : ℕ, 0 ≤ a k) ∧
          HasSum (fun k ↦ a k • f k) h (SummationFilter.conditional ℕ) := by
  rintro ⟨f, hf_nonneg, hexp⟩
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let g : ℕ → ℝ → ℝ := fun k ↦ (Lp.aestronglyMeasurable (f k)).mk (f k)
  have hg_meas : ∀ k, Measurable (g k) :=
    fun k ↦ (Lp.aestronglyMeasurable (f k)).stronglyMeasurable_mk.measurable
  have hg_ae : ∀ k, (f k : ℝ → ℝ) =ᵐ[μ] g k :=
    fun k ↦ (Lp.aestronglyMeasurable (f k)).ae_eq_mk
  have hg_nonneg : ∀ k, 0 ≤ᵐ[μ] g k := fun k ↦
    ((Lp.coeFn_nonneg (f k)).mpr (hf_nonneg k)).trans_eq (hg_ae k)
  let F : ℕ → Set ℝ := fun k ↦ {t ∈ Set.Icc (0 : ℝ) 1 | 0 < g k t}
  have hF_meas : ∀ k, MeasurableSet (F k) :=
    fun k ↦ isClosed_Icc.measurableSet.inter (measurableSet_lt measurable_const (hg_meas k))
  have hf_zero_of_F : ∀ k, μ (F k) = 0 → f k = 0 := fun k hFk ↦ by
    rw [Lp.ext_iff]
    refine (hg_ae k).trans ((Filter.eventuallyEq_iff_exists_mem.mpr ?_).trans
      (Lp.coeFn_zero ℝ 2 μ).symm)
    have hIcc_ae : Set.Icc (0 : ℝ) 1 ∈ ae μ := self_mem_ae_restrict isClosed_Icc.measurableSet
    have hF_compl : (F k)ᶜ ∈ ae μ := mem_ae_iff.mpr (by simpa using hFk)
    refine ⟨Set.Icc (0 : ℝ) 1 ∩ (F k)ᶜ ∩ {t | 0 ≤ g k t},
      Filter.inter_mem (Filter.inter_mem hIcc_ae hF_compl) (hg_nonneg k), fun t ht ↦ ?_⟩
    exact le_antisymm (not_lt.mp fun hpos ↦ ht.1.2 ⟨ht.1.1, hpos⟩) ht.2
  choose M hM_meas hM_sub hM_pos hM_bound using
    fun k ↦ exists_measurable_subset_small_measure (hF_meas k) (fun _ ht ↦ ht.1) k
  let U : Set ℝ := ⋃ k : ℕ, M k
  let M' : Set ℝ := Set.Icc (0 : ℝ) 1 \ U
  have hM'_meas : MeasurableSet M' := isClosed_Icc.measurableSet.diff (MeasurableSet.iUnion hM_meas)
  have hμU_lt : μ U < 1 := by
    have hle : μ U ≤ ENNReal.ofReal (1 / 9) :=
      (measure_iUnion_le M).trans (ENNReal.tsum_le_of_sum_range_le fun n ↦
        (Finset.sum_le_sum fun k _ ↦ hM_bound k).trans (sum_geometric_tenth_le_ninth n))
    refine hle.trans_lt ?_
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  have hμIcc : μ (Set.Icc (0 : ℝ) 1) = 1 := by simp [μ, Real.volume_Icc]
  have hM'_pos : μ M' ≠ 0 := fun h0 ↦ by
    have hcov : Set.Icc (0 : ℝ) 1 ⊆ M' ∪ U := fun t ht ↦ by
      by_cases htU : t ∈ U
      · exact Or.inr htU
      · exact Or.inl ⟨ht, htU⟩
    have h1 : (1 : ℝ≥0∞) ≤ μ M' + μ U :=
      hμIcc ▸ (measure_mono hcov).trans (measure_union_le M' U)
    rw [h0, zero_add] at h1
    exact not_lt_of_ge h1 hμU_lt
  have hM'_fin : μ M' ≠ (⊤ : ℝ≥0∞) :=
    ((measure_mono sdiff_subset).trans_eq hμIcc).trans_lt ENNReal.one_lt_top |>.ne
  let h : Lp ℝ 2 μ := indicatorConstLp 2 hM'_meas hM'_fin (1 : ℝ)
  have hh_nonneg : 0 ≤ h := (Lp.coeFn_nonneg h).mp (indicatorConstLp_coeFn.mono fun t ht ↦
    ht.symm ▸ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t)
  have hh_ne_zero : h ≠ 0 := fun hh0 ↦ by
    have hind0 : M'.indicator (fun _ : ℝ ↦ (1 : ℝ)) =ᵐ[μ] (0 : ℝ → ℝ) :=
      indicatorConstLp_coeFn.symm.trans (hh0 ▸ Lp.coeFn_zero ℝ 2 μ)
    have hsub0 : M' ⊆ {t : ℝ | M'.indicator (fun _ : ℝ ↦ (1 : ℝ)) t ≠ 0} :=
      fun t ht ↦ by simpa using ht
    exact hM'_pos (measure_mono_null hsub0 (ae_iff.mp hind0))
  rcases hexp h hh_nonneg with ⟨a, ha_nonneg, hsum⟩
  have hex_k : ∃ k : ℕ, a k ≠ 0 ∧ μ (F k) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hterm0 : (fun k : ℕ ↦ a k • f k) = fun _ ↦ 0 := funext fun k ↦
      if hak : a k = 0 then by simp [hak] else by rw [hf_zero_of_F k (hall k hak), smul_zero]
    rw [hterm0] at hsum
    exact hh_ne_zero (hsum.unique (hasSum_zero (L := SummationFilter.conditional ℕ)))
  rcases hex_k with ⟨k₀, hak₀_ne, hFk₀_ne⟩
  have hak₀_pos : 0 < a k₀ := lt_of_le_of_ne (ha_nonneg k₀) (Ne.symm hak₀_ne)
  have hterm_nn : ∀ k : ℕ, 0 ≤ a k • f k := fun k ↦ by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [Lp.coeFn_smul (a k) (f k), (Lp.coeFn_nonneg (f k)).mpr (hf_nonneg k)]
      with t hsmul hft
    rw [hsmul, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg (ha_nonneg k) hft
  have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a k • f k) atTop (𝓝 h) := by
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hsum
    exact hsum.congr fun _ ↦ rfl
  have hle_h : a k₀ • f k₀ ≤ h := ge_of_tendsto htend <| by
    filter_upwards [eventually_gt_atTop k₀] with N hN
    exact Finset.single_le_sum (fun k _ ↦ hterm_nn k) (Finset.mem_range.mpr hN)
  have hae_le : ∀ᵐ t ∂μ, a k₀ * g k₀ t ≤ M'.indicator (fun _ : ℝ ↦ (1 : ℝ)) t := by
    filter_upwards [(Lp.coeFn_le _ _).mpr hle_h, Lp.coeFn_smul (a k₀) (f k₀), hg_ae k₀,
      indicatorConstLp_coeFn (p := 2) (hs := hM'_meas) (hμs := hM'_fin) (c := (1 : ℝ))]
      with t hle hsmul hgk hind
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hgk] at hle
    exact hle.trans_eq hind
  have hsub_compl : M k₀ ⊆ {t : ℝ | ¬ (a k₀ * g k₀ t ≤ M'.indicator (fun _ : ℝ ↦ (1 : ℝ)) t)} :=
    fun t ht ↦ by
      have ht_notM' : t ∉ M' := fun hm ↦ hm.2 (Set.mem_iUnion.mpr ⟨k₀, ht⟩)
      change ¬ (a k₀ * g k₀ t ≤ M'.indicator (fun _ : ℝ ↦ (1 : ℝ)) t)
      rw [Set.indicator_of_notMem ht_notM', not_le]
      exact mul_pos hak₀_pos (hM_sub k₀ ht).2
  exact (hM_pos k₀ hFk₀_ne).ne' (measure_mono_null hsub_compl (ae_iff.mp hae_le))

private lemma neg_basis_mem_basisCone {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : SchauderBasis ℝ F) {I₀ I₁ : Set ℕ} {k : ℕ} (hk : k ∈ I₁ \ I₀) :
    -b k ∈ basisCone b I₀ I₁ := by
  rw [mem_basisCone_iff_coord]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i _ ↦ ?_⟩
  · have hik : i ≠ k := fun heq ↦ hi (Or.inr (heq ▸ hk.1)); simp [b.ortho, hik]
  · have hik : i ≠ k := fun heq ↦ hk.2 (heq ▸ hi); simp [b.ortho, hik]
  · by_cases hik : i = k
    · subst hik; simp [b.ortho]
    · simp [b.ortho, hik]

/-- **Example 1.3 consequence (`\label{cone:K}`, L226–233)**: in `L^2([0, 1])`, no basis cone
`basisCone b I₀ I₁` can represent the standard nonnegative cone `{y | 0 ≤ y}`. -/
theorem basisCone_ne_nonneg_cone_Lp_Icc
    (b : SchauderBasis ℝ (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))) (I₀ I₁ : Set ℕ) :
    basisCone b I₀ I₁ ≠ {y : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) | 0 ≤ y} := by
  intro hcone
  apply konyagin_no_nonneg_cone_basis_Lp_Icc
  classical
  refine ⟨fun k ↦ if k ∈ I₁ \ I₀ then -b k else 0, fun k ↦ ?_, fun h hh ↦ ?_⟩
  · dsimp only
    split_ifs with hk
    · have hm := neg_basis_mem_basisCone b hk; rwa [hcone] at hm
    · exact le_rfl
  · have hh_mem : h ∈ basisCone b I₀ I₁ := hcone.symm ▸ hh
    rw [mem_basisCone_iff_coord] at hh_mem
    refine ⟨fun k ↦ if k ∈ I₁ \ I₀ then -b.coord k h else 0, fun k ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with hk
      · linarith [hh_mem.2.2 k hk.1]
      · exact le_rfl
    · refine (b.expansion h).congr_fun fun k ↦ ?_
      by_cases hk : k ∈ I₁ \ I₀
      · simp [hk]
      · have h0 : b.coord k h = 0 :=
          if hk0 : k ∈ I₀ then hh_mem.2.1 k hk0
          else hh_mem.1 k (fun hu ↦ hu.elim hk0 fun h1 ↦ hk ⟨h1, hk0⟩)
        simp [hk, h0]

/-- **Example 1.3 consequence (nonpositive standard cone)**: in `L^2([0, 1])`, no basis cone
`basisCone b I₀ I₁` can represent the standard nonpositive cone `{y | y ≤ 0}`. -/
theorem basisCone_ne_nonpos_cone_Lp_Icc
    (b : SchauderBasis ℝ (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))) (I₀ I₁ : Set ℕ) :
    basisCone b I₀ I₁ ≠ {y : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) | y ≤ 0} := by
  intro hcone
  let b' : SchauderBasis ℝ (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
    { basis := fun i ↦ -b i
      coord := fun i ↦ -b.coord i
      ortho := fun i j ↦ by simp [b.ortho]
      expansion := fun x ↦ by simpa using b.expansion x }
  refine basisCone_ne_nonneg_cone_Lp_Icc b' I₀ I₁ ?_
  ext y
  have hneg : y ∈ basisCone b' I₀ I₁ ↔ -y ∈ basisCone b I₀ I₁ := by
    simp only [mem_basisCone_iff_coord, b', neg_apply, map_neg, neg_eq_zero]
  rw [hneg, hcone]
  exact neg_nonpos (a := y)

/-- In `L^2([0, 1])`, `nonposBasisCone b` never coincides with `{y | y ≤ 0}` (Remark 1.2 &
Example 1.3). -/
theorem nonposBasisCone_ne_nonpos_cone_Lp_Icc
    (b : SchauderBasis ℝ (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))) :
    nonposBasisCone b ≠ {y : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) | y ≤ 0} :=
  basisCone_empty_univ_eq b ▸ basisCone_ne_nonpos_cone_Lp_Icc b ∅ Set.univ

end CounterexamplesToNaturalCones

/-! ### 2. Finite-Dimensional Nonpositive Orthant Tangent Cone (§2, Example 2.4) -/

section FiniteNonposOrthant

/-- Finite-dimensional nonpositive orthant `ℝ_-^n := { y ∈ ℝ^n | ∀ i, y_i ≤ 0 }` (Example 2.4,
L384). -/
def nonposOrthant (n : ℕ) : Set (Fin n → ℝ) :=
  {y : Fin n → ℝ | ∀ i : Fin n, y i ≤ 0}

@[simp, grind =]
theorem mem_nonposOrthant_iff {n : ℕ} {y : Fin n → ℝ} :
    y ∈ nonposOrthant n ↔ ∀ i : Fin n, y i ≤ 0 := Iff.rfl

private lemma nonposOrthant_eq_pi_Iic (n : ℕ) :
    nonposOrthant n = Set.univ.pi fun _ : Fin n ↦ Set.Iic (0 : ℝ) := by
  ext z; simp [nonposOrthant, Pi.le_def]

theorem isClosed_nonposOrthant (n : ℕ) : IsClosed (nonposOrthant n) := by
  rw [nonposOrthant_eq_pi_Iic]; exact isClosed_set_pi fun _ _ ↦ isClosed_Iic

@[simp]
theorem closure_nonposOrthant (n : ℕ) : closure (nonposOrthant n) = nonposOrthant n :=
  (isClosed_nonposOrthant n).closure_eq

theorem mem_interior_nonposOrthant_iff {n : ℕ} {y : Fin n → ℝ} :
    y ∈ interior (nonposOrthant n) ↔ ∀ i : Fin n, y i < 0 := by
  rw [nonposOrthant_eq_pi_Iic, interior_pi_set Set.finite_univ, mem_univ_pi]
  simp

/-- **Example 2.4 tangent cone formula (L384–394)**: for every `y₀ ∈ nonposOrthant n`,
`T_{ℝ_-^n}(y₀) = { v ∈ ℝ^n | ∀ i, y₀ i = 0 → v i ≤ 0 }`. -/
theorem posTangentConeAt_nonposOrthant_eq {n : ℕ} {y₀ : Fin n → ℝ} (hy₀ : y₀ ∈ nonposOrthant n) :
    posTangentConeAt (nonposOrthant n) y₀ = {v : Fin n → ℝ | ∀ i : Fin n, y₀ i = 0 → v i ≤ 0} := by
  ext v
  constructor
  · intro hv i hy₀i
    rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hv with
      ⟨t, w, ht_pos, -, hw, hmem⟩
    refine isClosed_Iic.mem_of_tendsto ((continuous_apply i).tendsto v |>.comp hw)
      (Eventually.of_forall fun k ↦ ?_)
    have hk : y₀ i + t k * w k i ≤ 0 := hmem k i
    rw [hy₀i, zero_add] at hk
    exact nonpos_of_mul_nonpos_right hk (ht_pos k)
  · intro hv
    have hcoord : ∀ i ∈ (Set.univ : Set (Fin n)),
        ∀ᶠ t in 𝓝[>] (0 : ℝ), y₀ i + t * v i ≤ 0 := fun i _ ↦ by
      by_cases h0 : y₀ i = 0
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [h0, zero_add]; exact mul_nonpos_of_nonneg_of_nonpos ht.le (hv i h0)
      · have hneg : y₀ i + 0 * v i < 0 := by simpa using lt_of_le_of_ne (hy₀ i) h0
        have hcont : Continuous fun t : ℝ ↦ y₀ i + t * v i :=
          continuous_const.add (continuous_id.mul continuous_const)
        filter_upwards [(hcont.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually
          (Iio_mem_nhds hneg)] with t ht using ht.le
    refine VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi
      (ξ := fun t : ℝ ↦ y₀ + t • v) ?_ ?_
    · filter_upwards [Set.finite_univ.eventually_all.mpr hcoord] with t ht i
      exact ht i (mem_univ i)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-- **Example 2.4, Case 1 (L391)**: if `G x₀ ∈ interior (nonposOrthant n)`, then
`T_{ℝ_-^n}(G x₀) = ℝ^n`. -/
theorem posTangentConeAt_nonposOrthant_of_mem_interior {E : Type*} {n : ℕ} {G : E → Fin n → ℝ}
    {x₀ : E} (hx₀ : G x₀ ∈ interior (nonposOrthant n)) :
    posTangentConeAt (nonposOrthant n) (G x₀) = Set.univ := by
  rw [posTangentConeAt_nonposOrthant_eq (interior_subset hx₀), mem_interior_nonposOrthant_iff] at *
  ext v; simp [fun i ↦ (hx₀ i).ne]

/-- **Example 2.4, Case 2 (L392)**: if `G x₀ ∈ frontier (nonposOrthant n)`, then the active index
set `{i | G x₀ i = 0}` is nonempty and
`T_{ℝ_-^n}(G x₀) = { v ∈ ℝ^n | ∀ i ∈ {i | G x₀ i = 0}, v i ≤ 0 }`. -/
theorem posTangentConeAt_nonposOrthant_of_mem_frontier {E : Type*} {n : ℕ} {G : E → Fin n → ℝ}
    {x₀ : E} (hx₀ : G x₀ ∈ frontier (nonposOrthant n)) :
    {i : Fin n | G x₀ i = 0}.Nonempty ∧
      posTangentConeAt (nonposOrthant n) (G x₀) =
        {v : Fin n → ℝ | ∀ i ∈ {i : Fin n | G x₀ i = 0}, v i ≤ 0} := by
  have hmem : G x₀ ∈ nonposOrthant n := closure_nonposOrthant n ▸ hx₀.1
  refine ⟨?_, ?_⟩
  · by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    refine hx₀.2 (mem_interior_nonposOrthant_iff.mpr fun i ↦ lt_of_le_of_ne (hmem i) fun h0 ↦ ?_)
    have : i ∈ (∅ : Set (Fin n)) := hempty ▸ h0
    exact this
  · rw [posTangentConeAt_nonposOrthant_eq hmem]; rfl

/-- Euclidean `ℝ^n` (`EuclideanSpace ℝ (Fin n)`) formulation of Example 2.4. -/
theorem posTangentConeAt_euclidean_nonposOrthant_eq {n : ℕ} {y₀ : EuclideanSpace ℝ (Fin n)}
    (hy₀ : ∀ i : Fin n, y₀ i ≤ 0) :
    posTangentConeAt {y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, y i ≤ 0} y₀ =
      {v : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, y₀ i = 0 → v i ≤ 0} := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have hpre : {y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, y i ≤ 0} = e ⁻¹' nonposOrthant n := rfl
  rw [hpre, VariationalAnalysis.posTangentConeAt_preimage_continuousLinearEquiv e (nonposOrthant n)
    y₀, posTangentConeAt_nonposOrthant_eq (y₀ := e y₀) hy₀]
  rfl

end FiniteNonposOrthant

/-! ### 3. Tangent Cone of a Basis Cone (§2, Proposition 2.5) -/

section TangentConeBasisCone

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma coord_proj_nat_apply (b : SchauderBasis ℝ F) (k i : ℕ) (z : F) :
    b.coord i (b.proj k z) = if i < k then b.coord i z else 0 := by
  rw [b.proj_apply, map_sum]
  by_cases hik : i < k
  · rw [ite_eq_left hik, Finset.sum_eq_single i]
    · simp [b.ortho]
    · intro j _ hji; simp [b.ortho, hji.symm]
    · intro hi; exact absurd (Finset.mem_range.mpr hik) hi
  · rw [ite_eq_right hik]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hij : i ≠ j := fun heq ↦ hik (heq ▸ Finset.mem_range.mp hj)
    simp [b.ortho, hij]

/-- **Proposition 2.5 (`\label{proposition:representation_tangent}`, Eq. 2.3, L397–447)**:
for every `y₀ ∈ basisCone b I₀ I₁`, `posTangentConeAt (basisCone b I₀ I₁) y₀` equals
`{ z ∈ spanc{b_i : i ∈ I₀ ∪ I₁} | (∀ i ∈ I₀, b_i*(z) = 0) ∧ (∀ i ∈ I(y₀), b_i*(z) ≤ 0) }`. -/
theorem posTangentConeAt_basisCone_eq {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} {y₀ : F}
    (hy₀ : y₀ ∈ basisCone b I₀ I₁) :
    posTangentConeAt (basisCone b I₀ I₁) y₀ =
      {z : F | z ∈ closedBasisSpan b (I₀ ∪ I₁) ∧
        (∀ i ∈ I₀, b.coord i z = 0) ∧
        (∀ i ∈ coneActiveIndices b I₁ y₀, b.coord i z ≤ 0)} := by
  rw [mem_basisCone_iff] at hy₀
  refine Subset.antisymm (fun z hz ↦ ?_) (fun z ⟨hzS, hz0, hz1⟩ ↦ ?_)
  · rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hz with
      ⟨t, w, ht_pos, -, hw, hmem⟩
    have hzS : z ∈ closedBasisSpan b (I₀ ∪ I₁) := by
      have hsub : basisCone b I₀ I₁ ⊆ (closedBasisSpan b (I₀ ∪ I₁) : Set F) :=
        fun y hy ↦ (mem_basisCone_iff.mp hy).1
      have h : z ∈ posTangentConeAt (closedBasisSpan b (I₀ ∪ I₁) : Set F) y₀ :=
        tangentConeAt_mono hsub hz
      rwa [VariationalAnalysis.posTangentConeAt_submodule_of_isClosed _
        (isClosed_closedBasisSpan b (I₀ ∪ I₁)) hy₀.1] at h
    refine ⟨hzS, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · refine tendsto_nhds_unique (((b.coord i).continuous.tendsto z).comp hw)
        (tendsto_const_nhds.congr fun n ↦ ?_)
      have hn := (mem_basisCone_iff.mp (hmem n)).2.1 i hi
      rw [map_add, map_smul, hy₀.2.1 i hi, zero_add, smul_eq_mul, mul_eq_zero] at hn
      exact (hn.resolve_left (ht_pos n).ne').symm
    · rw [mem_coneActiveIndices_iff] at hi
      refine isClosed_Iic.mem_of_tendsto (((b.coord i).continuous.tendsto z).comp hw)
        (Eventually.of_forall fun n ↦ ?_)
      have hn := (mem_basisCone_iff.mp (hmem n)).2.2 i hi.1
      rw [map_add, map_smul, hi.2, zero_add, smul_eq_mul] at hn
      exact nonpos_of_mul_nonpos_right hn (ht_pos n)
  · refine (VariationalAnalysis.isClosed_posTangentConeAt (basisCone b I₀ I₁) y₀).mem_of_tendsto
      (b.tendsto_proj z) (Eventually.of_forall fun k ↦ ?_)
    have hstep : ∀ i ∈ (Finset.range k : Set ℕ),
        ∀ᶠ t in 𝓝[>] (0 : ℝ), i ∈ I₁ → b.coord i y₀ + t * b.coord i z ≤ 0 := fun i _ ↦ by
      by_cases hiI₁ : i ∈ I₁
      · by_cases hi0 : b.coord i y₀ = 0
        · have hzi := hz1 i (mem_coneActiveIndices_iff.mpr ⟨hiI₁, hi0⟩)
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) _
          rw [hi0, zero_add]; exact mul_nonpos_of_nonneg_of_nonpos ht.le hzi
        · have hneg : b.coord i y₀ + 0 * b.coord i z < 0 := by
            simpa using lt_of_le_of_ne (hy₀.2.2 i hiI₁) hi0
          have hcont : Continuous fun t : ℝ ↦ b.coord i y₀ + t * b.coord i z :=
            continuous_const.add (continuous_id.mul continuous_const)
          filter_upwards [(hcont.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually
            (Iio_mem_nhds hneg)] with t ht _ using ht.le
      · exact Eventually.of_forall fun _ h ↦ absurd h hiI₁
    refine VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi
      (ξ := fun t : ℝ ↦ y₀ + t • b.proj k z) ?_ ?_
    · filter_upwards [(Finset.range k).finite_toSet.eventually_all.mpr hstep] with t ht
      rw [mem_basisCone_iff_coord]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rw [map_add, map_smul, coord_proj_nat_apply,
          (mem_closedBasisSpan_iff b (I₀ ∪ I₁) y₀).mp hy₀.1 i hi,
          (mem_closedBasisSpan_iff b (I₀ ∪ I₁) z).mp hzS i hi]
        simp
      · rw [map_add, map_smul, coord_proj_nat_apply, hy₀.2.1 i hi, hz0 i hi]; simp
      · rw [map_add, map_smul, smul_eq_mul, coord_proj_nat_apply]
        split_ifs with hik
        · exact ht i (Finset.mem_coe.mpr (Finset.mem_range.mpr hik)) hi
        · rw [mul_zero, add_zero]; exact hy₀.2.2 i hi
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-- Membership equivalence for `posTangentConeAt (basisCone b I₀ I₁) y₀` (Proposition 2.5). -/
theorem mem_posTangentConeAt_basisCone_iff {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} {y₀ z : F}
    (hy₀ : y₀ ∈ basisCone b I₀ I₁) :
    z ∈ posTangentConeAt (basisCone b I₀ I₁) y₀ ↔
      z ∈ closedBasisSpan b (I₀ ∪ I₁) ∧
        (∀ i ∈ I₀, b.coord i z = 0) ∧
        (∀ i ∈ coneActiveIndices b I₁ y₀, b.coord i z ≤ 0) := by
  rw [posTangentConeAt_basisCone_eq hy₀]; rfl

/-- Unconditional coordinate inclusion for `posTangentConeAt (basisCone b I₀ I₁) y₀` (Prop. 2.6). -/
theorem posTangentConeAt_basisCone_subset {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} {y₀ : F}
    (hy₀ : y₀ ∈ basisCone b I₀ I₁) :
    posTangentConeAt (basisCone b I₀ I₁) y₀ ⊆
      {z : F | (∀ i ∈ I₀, b.coord i z = 0) ∧
        (∀ i ∈ coneActiveIndices b I₁ y₀, b.coord i z ≤ 0)} := by
  rw [posTangentConeAt_basisCone_eq hy₀]
  exact fun _ ⟨_, h0, h1⟩ ↦ ⟨h0, h1⟩

/-- **Proposition 2.5 under `I₀ ∪ I₁ = ℕ` (`\label{nonnegative_cone_formula}`, Eq. 2.3, L401)**. -/
theorem posTangentConeAt_basisCone_eq_of_union_eq_univ {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ}
    (hU : I₀ ∪ I₁ = Set.univ) {y₀ : F} (hy₀ : y₀ ∈ basisCone b I₀ I₁) :
    posTangentConeAt (basisCone b I₀ I₁) y₀ =
      {z : F | (∀ i ∈ I₀, b.coord i z = 0) ∧
        (∀ i ∈ coneActiveIndices b I₁ y₀, b.coord i z ≤ 0)} := by
  rw [posTangentConeAt_basisCone_eq hy₀, hU, closedBasisSpan_univ]; ext z; simp

/-- Tangent cone formula for `nonposBasisCone b` (`I₀ = ∅`, `I₁ = ℕ`). -/
theorem posTangentConeAt_nonposBasisCone_eq {b : SchauderBasis ℝ F} {y₀ : F}
    (hy₀ : y₀ ∈ nonposBasisCone b) :
    posTangentConeAt (nonposBasisCone b) y₀ =
      {z : F | ∀ i : ℕ, b.coord i y₀ = 0 → b.coord i z ≤ 0} := by
  rw [← basisCone_empty_univ_eq b] at hy₀ ⊢
  rw [posTangentConeAt_basisCone_eq_of_union_eq_univ (Set.empty_union Set.univ) hy₀]
  ext z; simp [mem_coneActiveIndices_iff]

end TangentConeBasisCone

/-! ### 4. Coordinate Constraint Differentiability (§2, Fact 2.1) -/

section FactRepresentationBStar

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Fact 2.1 (`\label{fact:representation_bstar}`, `HasFDerivAt` form, L498–508)**. -/
theorem hasFDerivAt_coordConstraint (b : SchauderBasis ℝ F) {G : E → F} {G' : E →L[ℝ] F}
    (i : ℕ) {x : E} (hG : HasFDerivAt G G' x) :
    HasFDerivAt (coordConstraint b G i) ((b.coord i).comp G') x :=
  (b.coord i).hasFDerivAt.comp x hG

/-- **Fact 2.1 (`DifferentiableAt` form, L506)**. -/
theorem differentiableAt_coordConstraint (b : SchauderBasis ℝ F) {G : E → F} (i : ℕ) {x : E}
    (hG : DifferentiableAt ℝ G x) :
    DifferentiableAt ℝ (coordConstraint b G i) x :=
  (hasFDerivAt_coordConstraint b i hG.hasFDerivAt).differentiableAt

/-- Global differentiability of `coordConstraint b G i` (Fact 2.1, L506). -/
theorem differentiable_coordConstraint (b : SchauderBasis ℝ F) {G : E → F} (i : ℕ)
    (hG : Differentiable ℝ G) :
    Differentiable ℝ (coordConstraint b G i) :=
  fun x ↦ differentiableAt_coordConstraint b i (hG x)

/-- **Fact 2.1 (`fderiv` identity, L507)**: `Dg_i(x) = b_i* ∘ DG(x)`. -/
theorem fderiv_coordConstraint (b : SchauderBasis ℝ F) {G : E → F} (i : ℕ) {x : E}
    (hG : DifferentiableAt ℝ G x) :
    fderiv ℝ (coordConstraint b G i) x = (b.coord i).comp (fderiv ℝ G x) :=
  (hasFDerivAt_coordConstraint b i hG.hasFDerivAt).fderiv

/-- Pointwise evaluation form `Dg_i(x) z = b_i*(DG(x) z)` of Fact 2.1 (L507). -/
theorem fderiv_coordConstraint_apply (b : SchauderBasis ℝ F) {G : E → F} (i : ℕ) {x : E}
    (hG : DifferentiableAt ℝ G x) (z : E) :
    fderiv ℝ (coordConstraint b G i) x z = b.coord i (fderiv ℝ G x z) := by
  rw [fderiv_coordConstraint b i hG, ContinuousLinearMap.comp_apply]

/-- `C^n` regularity of `coordConstraint b G i` on `U`. -/
theorem contDiffOn_coordConstraint (b : SchauderBasis ℝ F) {n : WithTop ℕ∞} {G : E → F}
    {U : Set E} (i : ℕ) (hG : ContDiffOn ℝ n G U) :
    ContDiffOn ℝ n (coordConstraint b G i) U :=
  (b.coord i).contDiff.comp_contDiffOn hG

/-- Basis series expansion `DG(x) z = ∑_{i ∈ ℕ} (Dg_i(x) z) b_i` from Fact 2.1 (L501–507). -/
theorem hasSum_fderiv_coordConstraint (b : SchauderBasis ℝ F) {G : E → F} {x : E}
    (hG : DifferentiableAt ℝ G x) (z : E) :
    HasSum (fun i : ℕ ↦ fderiv ℝ (coordConstraint b G i) x z • b i)
      (fderiv ℝ G x z) (SummationFilter.conditional ℕ) :=
  (b.expansion (fderiv ℝ G x z)).congr_fun fun i ↦ by rw [fderiv_coordConstraint_apply b i hG z]

end FactRepresentationBStar

/-! ### 5. Linearized Cone Representation, Tangent Inclusion, and Finite `(H1)` (§2, Prop. 2.6) -/

section LinearizedConeRepresentation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Exact coordinate and closed-span characterization of `linearizedCone b I₀ I₁ G x₀`. -/
theorem linearizedCone_eq {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} {G : E → F} {x₀ : E}
    (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G) (hG : DifferentiableAt ℝ G x₀) :
    linearizedCone b I₀ I₁ G x₀ =
      {d : E | fderiv ℝ G x₀ d ∈ closedBasisSpan b (I₀ ∪ I₁) ∧
        (∀ i ∈ I₀, fderiv ℝ (coordConstraint b G i) x₀ d = 0) ∧
        (∀ i ∈ activeIndices I₁ (coordConstraint b G) x₀,
          fderiv ℝ (coordConstraint b G i) x₀ d ≤ 0)} := by
  rw [mem_feasibleSet_iff] at hx₀
  ext d
  rw [mem_linearizedCone_iff, mem_posTangentConeAt_basisCone_iff hx₀,
    ← activeIndices_coordConstraint b I₁ G x₀]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · exact forall₂_congr fun i _ ↦ by rw [fderiv_coordConstraint_apply b i hG d]
  · exact forall₂_congr fun i _ ↦ by rw [fderiv_coordConstraint_apply b i hG d]

/-- Membership equivalence for `linearizedCone b I₀ I₁ G x₀`. -/
theorem mem_linearizedCone_iff_coord {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} {G : E → F}
    {x₀ d : E} (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G) (hG : DifferentiableAt ℝ G x₀) :
    d ∈ linearizedCone b I₀ I₁ G x₀ ↔
      fderiv ℝ G x₀ d ∈ closedBasisSpan b (I₀ ∪ I₁) ∧
        (∀ i ∈ I₀, fderiv ℝ (coordConstraint b G i) x₀ d = 0) ∧
        (∀ i ∈ activeIndices I₁ (coordConstraint b G) x₀,
          fderiv ℝ (coordConstraint b G i) x₀ d ≤ 0) := by
  rw [linearizedCone_eq hx₀ hG]; rfl

/-- **Proposition 2.6 (`\label{proposition:representation_linearized}`, Eq. 2.4, L595–621)**:
`Γ_ℱ(x₀) ⊆ { d ∈ E | (∀ i ∈ I₀, Dg_i(x₀) d = 0) ∧ (∀ i ∈ I(x₀), Dg_i(x₀) d ≤ 0) }`. -/
theorem linearizedCone_subset {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} {G : E → F} {x₀ : E}
    (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G) (hG : DifferentiableAt ℝ G x₀) :
    linearizedCone b I₀ I₁ G x₀ ⊆
      {d : E | (∀ i ∈ I₀, fderiv ℝ (coordConstraint b G i) x₀ d = 0) ∧
        (∀ i ∈ activeIndices I₁ (coordConstraint b G) x₀,
          fderiv ℝ (coordConstraint b G i) x₀ d ≤ 0)} := by
  rw [linearizedCone_eq hx₀ hG]
  exact fun _ ⟨_, h0, h1⟩ ↦ ⟨h0, h1⟩

/-- Equality in Proposition 2.6 when `G` maps a neighborhood of `x₀` into
`closedBasisSpan b (I₀ ∪ I₁)` (`\label{set:constraints}`, L238–248). -/
theorem linearizedCone_eq_of_eventually_mem_closedBasisSpan {b : SchauderBasis ℝ F}
    {I₀ I₁ : Set ℕ} {G : E → F} {x₀ : E} (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G)
    (hG : DifferentiableAt ℝ G x₀) (hspan : ∀ᶠ x in 𝓝 x₀, G x ∈ closedBasisSpan b (I₀ ∪ I₁)) :
    linearizedCone b I₀ I₁ G x₀ =
      {d : E | (∀ i ∈ I₀, fderiv ℝ (coordConstraint b G i) x₀ d = 0) ∧
        (∀ i ∈ activeIndices I₁ (coordConstraint b G) x₀,
          fderiv ℝ (coordConstraint b G i) x₀ d ≤ 0)} := by
  rw [linearizedCone_eq hx₀ hG]
  ext d
  suffices hmem : fderiv ℝ G x₀ d ∈ closedBasisSpan b (I₀ ∪ I₁) by
    exact ⟨fun ⟨_, h0, h1⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨hmem, h0, h1⟩⟩
  rw [mem_closedBasisSpan_iff]
  intro i hi
  rw [← fderiv_coordConstraint_apply b i hG d]
  have hev : coordConstraint b G i =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hspan] with x hx
    rw [coordConstraint_apply]
    exact (mem_closedBasisSpan_iff b (I₀ ∪ I₁) (G x)).mp hx i hi
  have hzero : HasFDerivAt (coordConstraint b G i) (0 : E →L[ℝ] ℝ) x₀ :=
    (hasFDerivAt_const (0 : ℝ) x₀).congr_of_eventuallyEq hev
  rw [hzero.fderiv, zero_apply]

/-- **Proposition 2.6 equality under `I₀ ∪ I₁ = ℕ` (L269, L595–605)**. -/
theorem linearizedCone_eq_of_union_eq_univ {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ}
    (hU : I₀ ∪ I₁ = Set.univ) {G : E → F} {x₀ : E}
    (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G) (hG : DifferentiableAt ℝ G x₀) :
    linearizedCone b I₀ I₁ G x₀ =
      {d : E | (∀ i ∈ I₀, fderiv ℝ (coordConstraint b G i) x₀ d = 0) ∧
        (∀ i ∈ activeIndices I₁ (coordConstraint b G) x₀,
          fderiv ℝ (coordConstraint b G i) x₀ d ≤ 0)} :=
  linearizedCone_eq_of_eventually_mem_closedBasisSpan hx₀ hG
    (Eventually.of_forall fun _ ↦ by simp [hU])

/-- **Immediate inclusion `T_ℱ(x₀) ⊆ Γ_ℱ(x₀)` (§7, Proof of Theorem 7.5, L2268)**. -/
theorem posTangentConeAt_feasibleSet_subset_linearizedCone {b : SchauderBasis ℝ F}
    {I₀ I₁ : Set ℕ} {G : E → F} {x₀ : E} (hG : DifferentiableAt ℝ G x₀) :
    posTangentConeAt (feasibleSet b I₀ I₁ G) x₀ ⊆ linearizedCone b I₀ I₁ G x₀ := by
  intro d hd
  rw [mem_linearizedCone_iff]
  rcases exists_fun_of_mem_tangentConeAt hd with ⟨_, l, hl, c, u, hu₀, hus, hcu⟩
  have hcu_real : Tendsto (fun n ↦ (c n : ℝ) • u n) l (𝓝 d) := by
    simpa only [NNReal.smul_def] using hcu
  have hlim : Tendsto (fun n ↦ (c n : ℝ) • (G (x₀ + u n) - G x₀)) l (𝓝 (fderiv ℝ G x₀ d)) :=
    hG.hasFDerivAt.hasFDerivWithinAt.lim hu₀ (Eventually.of_forall fun _ ↦ mem_univ _) hcu_real
  refine mem_tangentConeAt_of_seq l c (fun n ↦ G (x₀ + u n) - G x₀) ?_ ?_ ?_
  · have harg : Tendsto (fun n ↦ x₀ + u n) l (𝓝 x₀) := by
      simpa using tendsto_const_nhds.add hu₀
    have h0 := (hG.continuousAt.tendsto.comp harg).sub (tendsto_const_nhds (x := G x₀))
    rw [sub_self] at h0
    exact h0.congr fun _ ↦ rfl
  · filter_upwards [hus] with n hn
    rw [add_sub_cancel]; exact mem_feasibleSet_iff.mp hn
  · simpa only [NNReal.smul_def] using hlim

/-- **Finite-inactive sufficient condition for `(H1)` (`\label{assumption:lemma}`, §7, L2058)**:
if `x₀ ∈ feasibleSet b I₀ I₁ G`, `G` is Fréchet differentiable at `x₀`, and `I₁ \ I(x₀, d)` is
finite for every `d ∈ linearizedCone b I₀ I₁ G x₀`, then `HoldsConditionH1 b I₀ I₁ G x₀` holds. -/
theorem holdsConditionH1_of_finite_diff {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} {G : E → F}
    {x₀ : E} (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G) (hG : DifferentiableAt ℝ G x₀)
    (hfin : ∀ d ∈ linearizedCone b I₀ I₁ G x₀,
      (I₁ \ strictlyActiveIndices I₁ (coordConstraint b G) x₀ d).Finite) :
    HoldsConditionH1 b I₀ I₁ G x₀ := by
  rw [holdsConditionH1_iff]
  intro d hd r hr
  have hr_smul : Tendsto (fun t : ℝ ↦ t⁻¹ • r t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| hr.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, inv_mul_eq_div]
  have hcu : Tendsto (fun t : ℝ ↦ t⁻¹ • (t • d + r t)) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    have h1 : Tendsto (fun t : ℝ ↦ d + t⁻¹ • r t) (𝓝[>] (0 : ℝ)) (𝓝 (d + 0)) :=
      tendsto_const_nhds.add hr_smul
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [smul_add, inv_smul_smul₀ ht.ne']
  have hu₀ : Tendsto (fun t : ℝ ↦ t • d + r t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t • (t⁻¹ • (t • d + r t))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).smul hcu
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using smul_inv_smul₀ ht.ne' _
  have hcoord_ev : ∀ i ∈ I₁ \ strictlyActiveIndices I₁ (coordConstraint b G) x₀ d,
      ∀ᶠ t in 𝓝[>] (0 : ℝ), coordConstraint b G i (x₀ + t • d + r t) ≤ 0 := by
    rintro i ⟨hiI₁, hi_not⟩
    have hgi_diff := differentiableAt_coordConstraint b i hG
    have hgi_le : coordConstraint b G i x₀ ≤ 0 := coordConstraint_apply b G i x₀ ▸
      (mem_basisCone_iff.mp (mem_feasibleSet_iff.mp hx₀)).2.2 i hiI₁
    by_cases hgi0 : coordConstraint b G i x₀ = 0
    · have hdf_lt : fderiv ℝ (coordConstraint b G i) x₀ d < 0 :=
        lt_of_le_of_ne ((linearizedCone_subset hx₀ hG hd).2 i (mem_activeIndices_iff.mpr
          ⟨hiI₁, hgi0⟩)) fun h0 ↦ hi_not (mem_strictlyActiveIndices_iff.mpr ⟨⟨hiI₁, hgi0⟩, h0⟩)
      have hsec := hgi_diff.hasFDerivAt.hasFDerivWithinAt.lim hu₀
        (Eventually.of_forall fun _ ↦ mem_univ _) hcu
      filter_upwards [hsec.eventually (Iio_mem_nhds hdf_lt), self_mem_nhdsWithin]
        with t ht (ht_pos : 0 < t)
      rw [hgi0, sub_zero, smul_eq_mul, ← add_assoc] at ht
      have hmul := mul_neg_of_pos_of_neg ht_pos ht
      rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul; exact hmul.le
    · have hcont : Tendsto (fun t : ℝ ↦ coordConstraint b G i (x₀ + (t • d + r t)))
          (𝓝[>] (0 : ℝ)) (𝓝 (coordConstraint b G i x₀)) :=
        hgi_diff.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.add hu₀)
      filter_upwards [hcont.eventually (Iio_mem_nhds (lt_of_le_of_ne hgi_le hgi0))] with t ht
      rw [← add_assoc] at ht; exact ht.le
  rcases Metric.mem_nhdsWithin_iff.mp ((hfin d hd).eventually_all.mpr hcoord_ev) with
    ⟨ε₀, hε₀, hball⟩
  refine ⟨ε₀, hε₀, fun t ht i hi ↦ hball ⟨?_, ht.1⟩ i hi⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2

/-- When `I₁` is finite, Condition `(H1)` holds automatically at every feasible point `x₀` where
`G` is Fréchet differentiable (§7, L2058). -/
theorem holdsConditionH1_of_finite {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} (hI₁ : I₁.Finite)
    {G : E → F} {x₀ : E} (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G) (hG : DifferentiableAt ℝ G x₀) :
    HoldsConditionH1 b I₀ I₁ G x₀ :=
  holdsConditionH1_of_finite_diff hx₀ hG fun _ _ ↦ hI₁.subset sdiff_subset

end LinearizedConeRepresentation

end

end Papers.arxiv_2112_07460
