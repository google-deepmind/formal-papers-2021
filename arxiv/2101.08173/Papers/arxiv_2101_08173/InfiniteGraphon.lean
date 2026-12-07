module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Asaf Shapira and Mykhaylo Tyomkyn,
"Quasirandom Graphs and the Pantograph Equation", arXiv:2101.08173 (v2),
https://arxiv.org/abs/2101.08173. Original paper copyright (c) 2021 Asaf Shapira and
Mykhaylo Tyomkyn, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.ODE.Pantograph.Hadamard
public import Papers.arxiv_2101_08173.FiniteCliques

/-!
# Infinite-Partite Pantograph Graph and Graphon `W_p`

This module formalizes the infinite clique family `𝓚 = {K₂, K₃, …}`, the Hadamard factorization
summary (`` and Footnote 5), and the `[0, 1]`-graph and companion graphon
`W_p` (``, Lemma 4) from Section 2 and Section 3.2 of Shapira and Tyomkyn
(*Quasirandom Graphs and the Pantograph Equation*, `arXiv:2101.08173v2`, lines 160–178 and
251–295).

## Main declarations

- `Papers.arxiv_2101_08173.allCliquesFamily`,
  `Papers.arxiv_2101_08173.allCliquesFamily_def`,
  `Papers.arxiv_2101_08173.mem_allCliquesFamily_iff`,
  `Papers.arxiv_2101_08173.infinite_allCliquesFamily`,
  `Papers.arxiv_2101_08173.cliqueFamilyUpTo_subset_allCliquesFamily`,
  `Papers.arxiv_2101_08173.isForcing_allCliquesFamily_of_isForcing_cliqueFamilyUpTo`: the
  infinite family `𝓚 = {K₂, K₃, …}` of finite cliques and its relation to `𝓚_k`.
- `Papers.arxiv_2101_08173.deformedExp_order_zero_and_hadamard_product`: entirety, Levin
  order-zero limit, growth order `0`, and Hadamard infinite product of `f_p` for `0 < p < 1`.
- `Papers.arxiv_2101_08173.pantographInfinitePartOf`,
  `Papers.arxiv_2101_08173.measurableSet_preimage_pantographInfinitePartOf`,
  `Papers.arxiv_2101_08173.measurable_pantographInfinitePartOf`,
  `Papers.arxiv_2101_08173.volume_preimage_pantographInfinitePartOf`,
  `Papers.arxiv_2101_08173.volume_real_preimage_pantographInfinitePartOf`,
  `Papers.arxiv_2101_08173.pantographInfinitePartOf_zero_iff`,
  `Papers.arxiv_2101_08173.pantographInfiniteGraph`,
  `Papers.arxiv_2101_08173.pantographInfiniteGraph_def`,
  `Papers.arxiv_2101_08173.pantographInfiniteGraph_adj`,
  `Papers.arxiv_2101_08173.pantographGraphon`,
  `Papers.arxiv_2101_08173.pantographGraphon_apply`,
  `Papers.arxiv_2101_08173.pantographGraphon_apply_of_adj`,
  `Papers.arxiv_2101_08173.pantographGraphon_apply_of_not_adj`: measurable interval partition of
  `[0, 1]` of lengths `c_0, c_1, …` and the complete multipartite graph and `[0, 1]`-graphon `W_p`.
- `Papers.arxiv_2101_08173.pantographInfiniteGraph_clique_measure`,
  `Papers.arxiv_2101_08173.pantographInfiniteGraph_clique_prob`,
  `Papers.arxiv_2101_08173.homDensity_top_pantographGraphon`,
  `Papers.arxiv_2101_08173.pantographInfiniteGraph_indep_firstPart`,
  `Papers.arxiv_2101_08173.pantographInfiniteGraph_indep_interval`,
  `Papers.arxiv_2101_08173.exists_graph_unitInterval_clique_prob_and_indep_interval`,
  `Papers.arxiv_2101_08173.pantographInfiniteGraph_half_triangle_prob_and_indep`: uniform
  `k`-clique probability `p^{\binom{k}{2}}`, `(1 - p)`-length edgeless subinterval, and `p = 1 / 2`
  benchmark.

## Source correspondence

- Section 2 (`Quasirandom graphs and forcing families`, `main.tex`,
  `arXiv:2101.08173v2`, lines 160–162):
  - Infinite clique family `𝓚 = {K₂, K₃, …}` and Horn's question: `allCliquesFamily`,
    `allCliquesFamily_def`, `mem_allCliquesFamily_iff`, `infinite_allCliquesFamily`,
    `cliqueFamilyUpTo_subset_allCliquesFamily`,
    `isForcing_allCliquesFamily_of_isForcing_cliqueFamilyUpTo`.
- Section 3.2 (`The general case`, `main.tex`, lines 251–295):
  - `` (Lemma 4, lines 251–275): `pantographInfinitePartOf`,
    `measurableSet_preimage_pantographInfinitePartOf`, `measurable_pantographInfinitePartOf`,
    `volume_preimage_pantographInfinitePartOf`, `volume_real_preimage_pantographInfinitePartOf`,
    `pantographInfinitePartOf_zero_iff`, `pantographInfiniteGraph`, `pantographInfiniteGraph_def`,
    `pantographInfiniteGraph_adj`, `pantographGraphon`, `pantographGraphon_apply`,
    `pantographGraphon_apply_of_adj`, `pantographGraphon_apply_of_not_adj`,
    `pantographInfiniteGraph_clique_measure`, `pantographInfiniteGraph_clique_prob`,
    `homDensity_top_pantographGraphon`, `pantographInfiniteGraph_indep_firstPart`,
    `pantographInfiniteGraph_indep_interval`,
    `exists_graph_unitInterval_clique_prob_and_indep_interval`,
    `pantographInfiniteGraph_half_triangle_prob_and_indep`.
  - `` and Footnote 5 (entirety, Levin's order formula, order `0`, and Hadamard
    product of `f_p(z)`, lines 277–295): `deformedExp_order_zero_and_hadamard_product`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory PaperLib TauCeti.DenseGraphLimits
open scoped ENNReal Finset Topology unitInterval

namespace Papers.arxiv_2101_08173

/-! ### 1. The infinite family of all cliques and Hadamard factorization properties -/

section AllCliquesFamily

/-- The infinite family `𝓚 = {K₂, K₃, …}` of all finite complete graphs on at least `2` vertices,
represented inside `FinSimpleGraph`. -/
def allCliquesFamily : Set FinSimpleGraph := {F | ∃ j : ℕ, 2 ≤ j ∧ F = ⟨j, ⊤⟩}

/-- Defining equation of `allCliquesFamily`. -/
theorem allCliquesFamily_def :
    allCliquesFamily = {F : FinSimpleGraph | ∃ j : ℕ, 2 ≤ j ∧ F = ⟨j, ⊤⟩} := by rfl

@[simp, grind =] theorem mem_allCliquesFamily_iff {F : FinSimpleGraph} :
    F ∈ allCliquesFamily ↔ ∃ j : ℕ, 2 ≤ j ∧ F = ⟨j, ⊤⟩ := by rfl

/-- `allCliquesFamily` is an infinite family of finite graphs. -/
theorem infinite_allCliquesFamily : allCliquesFamily.Infinite :=
  Set.infinite_of_injective_forall_mem
    (f := fun j : ℕ ↦ (⟨j + 2, ⊤⟩ : FinSimpleGraph))
    (fun _ _ hab ↦ by have h1 := congrArg Sigma.fst hab; dsimp only at h1; omega)
    (fun j ↦ ⟨j + 2, by omega, rfl⟩)

/-- Every finite clique prefix `cliqueFamilyUpTo k` (`𝓚_k = {K₂, …, K_k}`) is contained in
`allCliquesFamily`. -/
theorem cliqueFamilyUpTo_subset_allCliquesFamily (k : ℕ) :
    cliqueFamilyUpTo k ⊆ allCliquesFamily := by
  rintro F hF; rcases mem_cliqueFamilyUpTo_iff.mp hF with ⟨j, hj, rfl⟩; exact ⟨j, hj.1, rfl⟩

/-- If some finite clique prefix `cliqueFamilyUpTo k` were forcing, then `allCliquesFamily` would
also be forcing. -/
theorem isForcing_allCliquesFamily_of_isForcing_cliqueFamilyUpTo {k : ℕ}
    (h : IsForcing (cliqueFamilyUpTo k)) : IsForcing allCliquesFamily :=
  h.mono (cliqueFamilyUpTo_subset_allCliquesFamily k)

end AllCliquesFamily

section DeformedExpHadamardSummary

/-- **Order-zero entirety and Hadamard factorization of Mahler's deformed exponential:** for
`0 < p < 1`, `Pantograph.deformedExp (p : ℂ)` is an entire function of growth order `0` whose
Taylor coefficients `a_n = p^{\binom{n}{2}} / n!` satisfy `(n * log n) / log (1 / a_n) → 0`, all of
whose complex zeros are real and strictly negative, and which admits the convergent infinite
product representations `∏' i, (1 - z / a_i) = f_p(z)` and `∏' i, (1 + c_i z) = f_p(z)`. -/
theorem deformedExp_order_zero_and_hadamard_product {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Differentiable ℂ (Pantograph.deformedExp (p : ℂ)) ∧
      Complex.growthOrder (Pantograph.deformedExp (p : ℂ)) = 0 ∧
      Tendsto (fun n : ℕ ↦
        (n : ℝ) * Real.log n / Real.log (1 / (p ^ n.choose 2 / (n.factorial : ℝ))))
        atTop (𝓝 0) ∧
      (∀ z : ℂ,
        (∏' i : ℕ, (1 - z / (Pantograph.deformedExpRoots p hp0 hp1 i : ℂ))) =
          Pantograph.deformedExp (p : ℂ) z) ∧
      (∀ z : ℂ,
        (∏' i : ℕ, (1 + (Pantograph.deformedExpReciprocals p hp0 hp1 i : ℂ) * z)) =
          Pantograph.deformedExp (p : ℂ) z) ∧
      (∀ z : ℂ, Pantograph.deformedExp (p : ℂ) z = 0 → z.im = 0 ∧ z.re < 0) := by
  have hp_lt : ‖(p : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp0]; exact hp1
  exact ⟨Pantograph.differentiable_deformedExp hp_lt.le,
    Pantograph.growthOrder_deformedExp_eq_zero hp_lt,
    Pantograph.tendsto_levin_coeff_order_deformedExp hp0 hp1,
    Pantograph.tprod_one_sub_div_deformedExpRoots_eq_deformedExp p hp0 hp1,
    Pantograph.tprod_one_add_deformedExpReciprocals_eq_deformedExp p hp0 hp1,
    fun z hz ↦ ⟨Pantograph.im_eq_zero_of_deformedExp_eq_zero hp0 hp1 hz,
      Pantograph.re_neg_of_deformedExp_eq_zero hp0 hp1 hz⟩⟩

end DeformedExpHadamardSummary

/-! ### 2. Interval partition of `[0, 1]` and the infinite multipartite graph `W_p` -/

section InfinitePartition

private def pantographRightThreshold (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) : ℝ :=
  1 - ∑ j ∈ Finset.range m, Pantograph.deformedExpReciprocals p hp0 hp1 (j + 1)

private lemma pantographRightThreshold_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    pantographRightThreshold p hp0 hp1 0 = 1 := by simp [pantographRightThreshold]

private lemma pantographRightThreshold_succ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    pantographRightThreshold p hp0 hp1 (m + 1) =
      pantographRightThreshold p hp0 hp1 m -
        Pantograph.deformedExpReciprocals p hp0 hp1 (m + 1) := by
  rw [pantographRightThreshold, pantographRightThreshold, Finset.sum_range_succ]; ring

private lemma strictAnti_pantographRightThreshold {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictAnti (pantographRightThreshold p hp0 hp1) :=
  strictAnti_nat_of_succ_lt fun m ↦ by
    rw [pantographRightThreshold_succ]
    linarith [Pantograph.deformedExpReciprocals_pos p hp0 hp1 (m + 1)]

private lemma pantographRightThreshold_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    pantographRightThreshold p hp0 hp1 m ≤ 1 :=
  ((strictAnti_pantographRightThreshold hp0 hp1).antitone (Nat.zero_le m)).trans_eq
    (pantographRightThreshold_zero hp0 hp1)

private lemma hasSum_shift_deformedExpReciprocals {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasSum (fun j : ℕ ↦ Pantograph.deformedExpReciprocals p hp0 hp1 (j + 1))
      (1 - Pantograph.deformedExpReciprocals p hp0 hp1 0) := by
  have hsum := Pantograph.summable_deformedExpReciprocals p hp0 hp1
  have hshift := hsum.comp_injective (add_left_injective 1)
  have hsplit : 1 = Pantograph.deformedExpReciprocals p hp0 hp1 0 +
      ∑' j : ℕ, Pantograph.deformedExpReciprocals p hp0 hp1 (j + 1) := by
    rw [← hsum.tsum_eq_zero_add, Pantograph.tsum_deformedExpReciprocals p hp0 hp1]
  have htsum : (∑' j : ℕ, Pantograph.deformedExpReciprocals p hp0 hp1 (j + 1)) =
      1 - Pantograph.deformedExpReciprocals p hp0 hp1 0 := by linarith
  exact htsum ▸ hshift.hasSum

private lemma c0_lt_pantographRightThreshold {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    Pantograph.deformedExpReciprocals p hp0 hp1 0 < pantographRightThreshold p hp0 hp1 m := by
  have hshift := hasSum_shift_deformedExpReciprocals hp0 hp1
  have hle : ∑ j ∈ Finset.range (m + 1),
      Pantograph.deformedExpReciprocals p hp0 hp1 (j + 1) ≤
      1 - Pantograph.deformedExpReciprocals p hp0 hp1 0 := by
    rw [← hshift.tsum_eq]
    exact hshift.summable.sum_le_tsum (Finset.range (m + 1)) fun j _ ↦
      (Pantograph.deformedExpReciprocals_pos p hp0 hp1 (j + 1)).le
  rw [Finset.sum_range_succ] at hle; rw [pantographRightThreshold]
  linarith [Pantograph.deformedExpReciprocals_pos p hp0 hp1 (m + 1)]

private lemma tendsto_pantographRightThreshold {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (pantographRightThreshold p hp0 hp1) atTop
      (𝓝 (Pantograph.deformedExpReciprocals p hp0 hp1 0)) := by
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (hasSum_shift_deformedExpReciprocals hp0 hp1).tendsto_sum_nat
  rw [sub_sub_cancel] at hlim; exact hlim.congr fun _ ↦ rfl

private lemma pantographRightThreshold_mem_I {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    pantographRightThreshold p hp0 hp1 m ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨((Pantograph.deformedExpReciprocals_pos p hp0 hp1 0).trans
    (c0_lt_pantographRightThreshold hp0 hp1 m)).le, pantographRightThreshold_le_one hp0 hp1 m⟩

private def pantographInterval (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : ℕ → Set I
  | 0 => Set.Iic ⟨Pantograph.deformedExpReciprocals p hp0 hp1 0,
      (Pantograph.deformedExpReciprocals_pos p hp0 hp1 0).le,
      (Pantograph.deformedExpReciprocals_lt_one p hp0 hp1 0).le⟩
  | m + 1 => Set.Ioc
      ⟨pantographRightThreshold p hp0 hp1 (m + 1), pantographRightThreshold_mem_I hp0 hp1 (m + 1)⟩
      ⟨pantographRightThreshold p hp0 hp1 m, pantographRightThreshold_mem_I hp0 hp1 m⟩

private lemma measurableSet_pantographInterval {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (i : ℕ) :
    MeasurableSet (pantographInterval p hp0 hp1 i) := by
  rcases i with _ | m
  · exact measurableSet_Iic
  · exact measurableSet_Ioc

private lemma volume_pantographInterval {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (i : ℕ) :
    (volume : Measure I) (pantographInterval p hp0 hp1 i) =
      ENNReal.ofReal (Pantograph.deformedExpReciprocals p hp0 hp1 i) := by
  rcases i with _ | m
  · simp [pantographInterval]
  · simp only [pantographInterval, unitInterval.volume_Ioc]
    congr 1; rw [pantographRightThreshold_succ]; ring

private lemma pairwise_disjoint_pantographInterval {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Pairwise (Function.onFun Disjoint (pantographInterval p hp0 hp1)) := by
  have haux : ∀ {a b : ℕ}, a < b →
      Disjoint (pantographInterval p hp0 hp1 a) (pantographInterval p hp0 hp1 b) := by
    intro a b hab; rw [Set.disjoint_left]; intro x hxa hxb
    rcases a with _ | m₁
    · rcases b with _ | m₂
      · omega
      · simp only [pantographInterval, Set.mem_Iic, Set.mem_Ioc, ← Subtype.coe_le_coe,
          ← Subtype.coe_lt_coe] at hxa hxb
        linarith [c0_lt_pantographRightThreshold hp0 hp1 (m₂ + 1), hxb.1]
    · rcases b with _ | m₂
      · omega
      · simp only [pantographInterval, Set.mem_Ioc, ← Subtype.coe_le_coe,
          ← Subtype.coe_lt_coe] at hxa hxb
        have hle := (strictAnti_pantographRightThreshold hp0 hp1).antitone (by omega : m₁ + 1 ≤ m₂)
        linarith [hxa.1, hxb.2]
  intro a b hab
  exact (lt_or_gt_of_ne hab).elim (fun h ↦ haux h) (fun h ↦ (haux h).symm)

private lemma exists_mem_pantographInterval {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : I) :
    ∃ i : ℕ, x ∈ pantographInterval p hp0 hp1 i := by
  classical
  by_cases hx0 : (x : ℝ) ≤ Pantograph.deformedExpReciprocals p hp0 hp1 0
  · exact ⟨0, hx0⟩
  · push Not at hx0
    have hex : ∃ k : ℕ, pantographRightThreshold p hp0 hp1 k < (x : ℝ) :=
      ((tendsto_pantographRightThreshold hp0 hp1).eventually_lt_const hx0).exists
    let k : ℕ := Nat.find hex
    have hk_spec : pantographRightThreshold p hp0 hp1 k < (x : ℝ) := Nat.find_spec hex
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
      rw [hk0, pantographRightThreshold_zero hp0 hp1] at hk_spec; linarith [x.2.2]
    have hk1_ge : (x : ℝ) ≤ pantographRightThreshold p hp0 hp1 (k - 1) :=
      not_lt.mp (Nat.find_min hex (Nat.sub_lt hk_pos Nat.zero_lt_one))
    refine ⟨(k - 1) + 1, ?_⟩
    simp only [pantographInterval, Set.mem_Ioc, ← Subtype.coe_le_coe, ← Subtype.coe_lt_coe]
    exact ⟨by simpa [Nat.sub_add_cancel hk_pos] using hk_spec, hk1_ge⟩

/-- The canonical measurable part-index map `unitInterval → ℕ` partitioning `[0, 1]` into intervals
`V_0 = [0, c_0]` and `V_{m+1} = (T_{m+1}, T_m]` of exact Lebesgue lengths `c_0, c_1, …`, where
`c = Pantograph.deformedExpReciprocals p hp0 hp1` (`0 < p < 1`). -/
def pantographInfinitePartOf (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (x : I) : ℕ :=
  Classical.choose (exists_mem_pantographInterval hp0 hp1 x)

private lemma pantographInfinitePartOf_mem {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : I) :
    x ∈ pantographInterval p hp0 hp1 (pantographInfinitePartOf p hp0 hp1 x) :=
  Classical.choose_spec (exists_mem_pantographInterval hp0 hp1 x)

private lemma pantographInfinitePartOf_eq_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : I)
    (i : ℕ) : pantographInfinitePartOf p hp0 hp1 x = i ↔ x ∈ pantographInterval p hp0 hp1 i := by
  refine ⟨fun h ↦ h ▸ pantographInfinitePartOf_mem hp0 hp1 x, fun hxi ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (pairwise_disjoint_pantographInterval hp0 hp1 hne)
    (pantographInfinitePartOf_mem hp0 hp1 x) hxi

private lemma preimage_pantographInfinitePartOf_singleton {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (i : ℕ) : pantographInfinitePartOf p hp0 hp1 ⁻¹' {i} = pantographInterval p hp0 hp1 i :=
  Set.ext fun x ↦ pantographInfinitePartOf_eq_iff hp0 hp1 x i

/-- Each fiber `pantographInfinitePartOf p hp0 hp1 ⁻¹' {i}` is a Borel-measurable subinterval of
`unitInterval`. -/
theorem measurableSet_preimage_pantographInfinitePartOf {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (i : ℕ) : MeasurableSet (pantographInfinitePartOf p hp0 hp1 ⁻¹' {i}) := by
  rw [preimage_pantographInfinitePartOf_singleton]; exact measurableSet_pantographInterval hp0 hp1 i

/-- The part-index map `pantographInfinitePartOf p hp0 hp1 : unitInterval → ℕ` is measurable. -/
theorem measurable_pantographInfinitePartOf {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Measurable (pantographInfinitePartOf p hp0 hp1) :=
  measurable_to_countable' (measurableSet_preimage_pantographInfinitePartOf hp0 hp1)

/-- The `i`-th part `V_i = pantographInfinitePartOf p hp0 hp1 ⁻¹' {i}` has `ENNReal` Lebesgue
measure `ENNReal.ofReal (Pantograph.deformedExpReciprocals p hp0 hp1 i)`. -/
theorem volume_preimage_pantographInfinitePartOf {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (i : ℕ) :
    (volume : Measure I) (pantographInfinitePartOf p hp0 hp1 ⁻¹' {i}) =
      ENNReal.ofReal (Pantograph.deformedExpReciprocals p hp0 hp1 i) := by
  rw [preimage_pantographInfinitePartOf_singleton, volume_pantographInterval]

/-- The `i`-th part `V_i = pantographInfinitePartOf p hp0 hp1 ⁻¹' {i}` has real Lebesgue measure
`Pantograph.deformedExpReciprocals p hp0 hp1 i`. -/
theorem volume_real_preimage_pantographInfinitePartOf {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (i : ℕ) :
    (volume : Measure I).real (pantographInfinitePartOf p hp0 hp1 ⁻¹' {i}) =
      Pantograph.deformedExpReciprocals p hp0 hp1 i := by
  rw [measureReal_def, volume_preimage_pantographInfinitePartOf,
    ENNReal.toReal_ofReal (Pantograph.deformedExpReciprocals_pos p hp0 hp1 i).le]

/-- A point `x ∈ unitInterval` belongs to part `0` of `pantographInfinitePartOf` if and only if
`(x : ℝ) ≤ c_0`. -/
@[simp, grind =] theorem pantographInfinitePartOf_zero_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (x : I) : pantographInfinitePartOf p hp0 hp1 x = 0 ↔
      (x : ℝ) ≤ Pantograph.deformedExpReciprocals p hp0 hp1 0 := by
  rw [pantographInfinitePartOf_eq_iff]; rfl

/-- **The infinite multipartite pantograph graph `W_p` on `[0, 1]`:** two points `x, y ∈ [0, 1]`
are adjacent if and only if they belong to distinct intervals of `pantographInfinitePartOf`. -/
def pantographInfiniteGraph (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : SimpleGraph I :=
  SimpleGraph.completeMultipartite (pantographInfinitePartOf p hp0 hp1)

/-- Defining equation of `pantographInfiniteGraph`. -/
theorem pantographInfiniteGraph_def (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    pantographInfiniteGraph p hp0 hp1 =
      SimpleGraph.completeMultipartite (pantographInfinitePartOf p hp0 hp1) := by rfl

@[simp, grind =] theorem pantographInfiniteGraph_adj {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (x y : I) : (pantographInfiniteGraph p hp0 hp1).Adj x y ↔
      pantographInfinitePartOf p hp0 hp1 x ≠ pantographInfinitePartOf p hp0 hp1 y := by
  rw [pantographInfiniteGraph_def, SimpleGraph.completeMultipartite_adj]

/-- **The companion pantograph `[0, 1]`-graphon `W_p`:** the `{0, 1}`-valued symmetric measurable
kernel on `(unitInterval, volume)` equal to `1` off the diagonal blocks of
`pantographInfinitePartOf` and `0` on each diagonal block `V_i × V_i`. -/
def pantographGraphon (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : Graphon I (volume : Measure I) where
  toFun x y :=
    if pantographInfinitePartOf p hp0 hp1 x ≠ pantographInfinitePartOf p hp0 hp1 y then 1 else 0
  symm' x y := by
    by_cases h : pantographInfinitePartOf p hp0 hp1 x ≠ pantographInfinitePartOf p hp0 hp1 y
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h h'.symm]
  meas' :=
    (measurable_of_countable fun q : ℕ × ℕ ↦ if q.1 ≠ q.2 then (1 : ℝ) else 0).comp
      (((measurable_pantographInfinitePartOf hp0 hp1).comp measurable_fst).prodMk
        ((measurable_pantographInfinitePartOf hp0 hp1).comp measurable_snd))
  bdd' := ⟨1, fun x y ↦ by split_ifs <;> simp⟩
  mem01' x y := by split_ifs <;> simp

@[simp, grind =] theorem pantographGraphon_apply {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x y : I) :
    pantographGraphon p hp0 hp1 x y =
      if pantographInfinitePartOf p hp0 hp1 x ≠ pantographInfinitePartOf p hp0 hp1 y then 1
      else 0 := by rfl

/-- `pantographGraphon` evaluates to `1` on adjacent vertices of `pantographInfiniteGraph`. -/
theorem pantographGraphon_apply_of_adj {p : ℝ} {hp0 : 0 < p} {hp1 : p < 1} {x y : I}
    (h : (pantographInfiniteGraph p hp0 hp1).Adj x y) :
    pantographGraphon p hp0 hp1 x y = 1 := by
  rw [pantographGraphon_apply, ite_eq_left ((pantographInfiniteGraph_adj hp0 hp1 x y).mp h)]

/-- `pantographGraphon` evaluates to `0` on non-adjacent vertices of `pantographInfiniteGraph`. -/
theorem pantographGraphon_apply_of_not_adj {p : ℝ} {hp0 : 0 < p} {hp1 : p < 1} {x y : I}
    (h : ¬ (pantographInfiniteGraph p hp0 hp1).Adj x y) :
    pantographGraphon p hp0 hp1 x y = 0 := by
  rw [pantographGraphon_apply,
    ite_eq_right fun hne ↦ h ((pantographInfiniteGraph_adj hp0 hp1 x y).mpr hne)]

end InfinitePartition

/-! ### 3. Uniform clique probability `p^{\binom{k}{2}}` and independent subinterval -/

section InfiniteGraphProperties

private lemma ofReal_tsum_of_nonneg {α : Type*} {f : α → ℝ} (hf_nonneg : ∀ a, 0 ≤ f a)
    (hf_sum : Summable f) :
    (∑' a : α, ENNReal.ofReal (f a)) = ENNReal.ofReal (∑' a : α, f a) := by
  have hcont : Tendsto ENNReal.ofReal (𝓝 (∑' a : α, f a)) (𝓝 (ENNReal.ofReal (∑' a : α, f a))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto
  have hhas : HasSum (fun a : α ↦ ENNReal.ofReal (f a)) (ENNReal.ofReal (∑' a : α, f a)) :=
    (hcont.comp hf_sum.hasSum).congr fun s ↦
      ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hf_nonneg a
  exact hhas.tsum_eq

private def embeddingImageEquiv {k : ℕ} (A : {A : Finset ℕ // A.card = k}) :
    {f : Fin k ↪ ℕ // (⟨Finset.univ.map f, by simp⟩ : {B : Finset ℕ // B.card = k}) = A} ≃
      (Fin k ≃ A.1) where
  toFun f :=
    Equiv.ofBijective
      (fun r ↦ ⟨f.1 r, by
        have hEq : Finset.univ.map f.1 = A.1 := congrArg Subtype.val f.2
        rw [← hEq]; exact Finset.mem_map_of_mem f.1 (Finset.mem_univ r)⟩)
      ⟨fun r₁ r₂ h ↦ f.1.injective (congrArg Subtype.val h), fun y ↦ by
        have hEq : Finset.univ.map f.1 = A.1 := congrArg Subtype.val f.2
        have hy : y.1 ∈ Finset.univ.map f.1 := hEq.symm ▸ y.2
        obtain ⟨r, -, hr⟩ := Finset.mem_map.mp hy
        exact ⟨r, Subtype.ext hr⟩⟩
  invFun π :=
    ⟨⟨fun r ↦ (π r).1, fun r₁ r₂ h ↦ π.injective (Subtype.ext h)⟩,
      Subtype.ext <| Finset.ext fun x ↦
        ⟨fun hx ↦ by obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp hx; exact (π r).2,
         fun hx ↦ Finset.mem_map.mpr
          ⟨π.symm ⟨x, hx⟩, Finset.mem_univ _,
            congrArg Subtype.val (π.apply_symm_apply ⟨x, hx⟩)⟩⟩⟩
  left_inv _ := Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl)
  right_inv _ := Equiv.ext fun _ ↦ rfl

private lemma cliqueEvent_eq_iUnion_boxes {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    {v : Fin k → I | ∀ i j : Fin k, i < j →
        (pantographInfiniteGraph p hp0 hp1).Adj (v i) (v j)} =
      ⋃ f : Fin k ↪ ℕ,
        Set.univ.pi fun r : Fin k ↦ pantographInfinitePartOf p hp0 hp1 ⁻¹' {f r} := by
  ext v
  simp only [Set.mem_ofPred_eq, pantographInfiniteGraph_adj, Set.mem_iUnion, Set.mem_pi,
    Set.mem_univ, Set.mem_preimage, Set.mem_singleton_iff, true_implies]
  refine ⟨fun hadj ↦ ?_, fun ⟨f, hf⟩ i j hij heq ↦ hij.ne (f.injective ((hf i).symm.trans
    (heq.trans (hf j))))⟩
  refine ⟨⟨fun r ↦ pantographInfinitePartOf p hp0 hp1 (v r), fun a b hab ↦ ?_⟩, fun _ ↦ rfl⟩
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim (hadj a b hlt hab)
  · exact heq
  · exact False.elim (hadj b a hgt hab.symm)

private lemma measurableSet_cliqueEvent {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    MeasurableSet {v : Fin k → I | ∀ i j : Fin k, i < j →
      (pantographInfiniteGraph p hp0 hp1).Adj (v i) (v j)} := by
  have : Countable (Fin k ↪ ℕ) := Function.Injective.countable DFunLike.coe_injective
  rw [cliqueEvent_eq_iUnion_boxes hp0 hp1 k]
  exact MeasurableSet.iUnion fun f ↦
    MeasurableSet.univ_pi fun r ↦ measurableSet_preimage_pantographInfinitePartOf hp0 hp1 (f r)

/-- **Uniform `k`-clique `ENNReal` measure in `pantographInfiniteGraph`:** for `0 < p < 1` and
every `k : ℕ`, the product Lebesgue measure on `unitInterval ^ k` of `k`-tuples forming a clique in
`pantographInfiniteGraph p hp0 hp1` equals `ENNReal.ofReal (p ^ k.choose 2)`. -/
theorem pantographInfiniteGraph_clique_measure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    (Measure.pi fun _ : Fin k ↦ (volume : Measure I))
        {v : Fin k → I | ∀ i j : Fin k, i < j →
          (pantographInfiniteGraph p hp0 hp1).Adj (v i) (v j)} =
      ENNReal.ofReal (p ^ k.choose 2) := by
  set c := Pantograph.deformedExpReciprocals p hp0 hp1
  have : Countable (Fin k ↪ ℕ) := Function.Injective.countable DFunLike.coe_injective
  let box : (Fin k ↪ ℕ) → Set (Fin k → I) := fun f ↦
    Set.univ.pi fun r : Fin k ↦ pantographInfinitePartOf p hp0 hp1 ⁻¹' {f r}
  have hbox_meas : ∀ f : Fin k ↪ ℕ, MeasurableSet (box f) := fun f ↦
    MeasurableSet.univ_pi fun r ↦ measurableSet_preimage_pantographInfinitePartOf hp0 hp1 (f r)
  have hbox_disj : Pairwise (Function.onFun Disjoint box) := fun f₁ f₂ hne ↦
    Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne <| DFunLike.ext _ _ fun r ↦
      (hv₁ r (Set.mem_univ r)).symm.trans (hv₂ r (Set.mem_univ r))
  have hbox_vol : ∀ f : Fin k ↪ ℕ,
      (Measure.pi fun _ : Fin k ↦ (volume : Measure I)) (box f) =
        ENNReal.ofReal (∏ r : Fin k, c (f r)) := fun f ↦ by
    rw [Measure.pi_pi]; simp_rw [volume_preimage_pantographInfinitePartOf hp0 hp1]
    exact (ENNReal.ofReal_prod_of_nonneg fun r _ ↦
      (Pantograph.deformedExpReciprocals_pos p hp0 hp1 (f r)).le).symm
  rw [cliqueEvent_eq_iUnion_boxes hp0 hp1 k, measure_iUnion hbox_disj hbox_meas]
  simp_rw [hbox_vol]
  let img : (Fin k ↪ ℕ) → {A : Finset ℕ // A.card = k} := fun f ↦ ⟨Finset.univ.map f, by simp⟩
  rw [← (Equiv.sigmaFiberEquiv img).tsum_eq]
  have hsig_eq : (fun x : Σ A : {A : Finset ℕ // A.card = k}, {f : Fin k ↪ ℕ // img f = A} ↦
        ENNReal.ofReal (∏ r : Fin k, c ((Equiv.sigmaFiberEquiv img x) r))) =
      fun x ↦ ENNReal.ofReal (∏ r : Fin k, c (x.2.1 r)) := rfl
  rw [hsig_eq,
    tsum_sigma (fun (A : {A : Finset ℕ // A.card = k}) (f : {f : Fin k ↪ ℕ // img f = A}) ↦
      ENNReal.ofReal (∏ r : Fin k, c (f.1 r)))]
  have hfiber : ∀ A : {A : Finset ℕ // A.card = k},
      (∑' f : {f : Fin k ↪ ℕ // img f = A}, ENNReal.ofReal (∏ r : Fin k, c (f.1 r))) =
        (k.factorial : ℝ≥0∞) * ENNReal.ofReal (∏ j ∈ A.1, c j) := fun A ↦ by
    have hconst : ∀ f : {f : Fin k ↪ ℕ // img f = A},
        (∏ r : Fin k, c (f.1 r)) = ∏ j ∈ A.1, c j := fun f ↦ by
      rw [← (congrArg Subtype.val f.2 : Finset.univ.map f.1 = A.1), Finset.prod_map]
    simp_rw [hconst]
    rw [← (embeddingImageEquiv A).symm.tsum_eq, tsum_fintype, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have hcardA : Fintype.card (Fin k) = Fintype.card A.1 := by
      rw [Fintype.card_fin, Fintype.card_coe, A.2]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hcardA), Fintype.card_fin]
  simp_rw [hfiber]
  rw [ENNReal.tsum_mul_left,
    ofReal_tsum_of_nonneg
      (fun A ↦ Finset.prod_nonneg fun j _ ↦
        (Pantograph.deformedExpReciprocals_pos p hp0 hp1 j).le)
      (Pantograph.summable_prod_deformedExpReciprocals_card p hp0 hp1 k),
    Pantograph.tsum_prod_deformedExpReciprocals_card p hp0 hp1 k,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k.factorial),
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

/-- **Uniform `k`-clique probability in `pantographInfiniteGraph`:** for `0 < p < 1` and every
`k : ℕ`, if `k` vertices `v 0, …, v (k - 1)` are chosen independently and Lebesgue-uniformly from
`unitInterval`, the probability that every pair `i < j` is adjacent in
`pantographInfiniteGraph p hp0 hp1` equals `p ^ k.choose 2`. -/
theorem pantographInfiniteGraph_clique_prob {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    ((Measure.pi fun _ : Fin k ↦ (volume : Measure I))
        {v : Fin k → I | ∀ i j : Fin k, i < j →
          (pantographInfiniteGraph p hp0 hp1).Adj (v i) (v j)}).toReal =
      p ^ k.choose 2 := by
  rw [pantographInfiniteGraph_clique_measure hp0 hp1 k,
    ENNReal.toReal_ofReal (pow_nonneg hp0.le _)]

/-- **Clique homomorphism densities of `pantographGraphon`:** for `0 < p < 1` and every `k : ℕ`,
`homDensity (⊤ : SimpleGraph (Fin k)) (pantographGraphon p hp0 hp1) = p ^ k.choose 2`. -/
theorem homDensity_top_pantographGraphon {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    homDensity (⊤ : SimpleGraph (Fin k)) (pantographGraphon p hp0 hp1) = p ^ k.choose 2 := by
  let E : Set (Fin k → I) :=
    {v : Fin k → I | ∀ i j : Fin k, i < j →
      (pantographInfiniteGraph p hp0 hp1).Adj (v i) (v j)}
  have hind : (fun v : Fin k → I ↦
        ∏ e ∈ (⊤ : SimpleGraph (Fin k)).edgeFinset,
          edgeFactor (pantographGraphon p hp0 hp1) v e) = E.indicator 1 := by
    ext v; by_cases hv : v ∈ E
    · rw [Set.indicator_of_mem hv, Pi.one_apply]
      refine Finset.prod_eq_one fun e he ↦ ?_
      induction e using Sym2.ind with | _ a b =>
        have hab : a ≠ b := by simpa [SimpleGraph.mem_edgeFinset] using he
        rw [edgeFactor_mk]
        exact (lt_or_gt_of_ne hab).elim
          (fun hlt ↦ pantographGraphon_apply_of_adj (hv a b hlt))
          (fun hgt ↦ pantographGraphon_apply_of_adj ((hv b a hgt).symm))
    · rw [Set.indicator_of_notMem hv]
      simp only [E, Set.mem_ofPred_eq, not_forall] at hv
      rcases hv with ⟨i, j, hij, hnot⟩
      have hmem : s(i, j) ∈ (⊤ : SimpleGraph (Fin k)).edgeFinset := by simp [hij.ne]
      exact Finset.prod_eq_zero hmem
        (by rw [edgeFactor_mk, pantographGraphon_apply_of_not_adj hnot])
  rw [homDensity_def, hind, integral_indicator_one (measurableSet_cliqueEvent hp0 hp1 k),
    measureReal_def, pantographInfiniteGraph_clique_prob hp0 hp1 k]

/-- The first partition interval `[0, c_0] ⊆ unitInterval` has Lebesgue length `c_0 ≥ 1 - p` and
contains no edges of `pantographInfiniteGraph p hp0 hp1`. -/
theorem pantographInfiniteGraph_indep_firstPart {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let c0 : I := ⟨Pantograph.deformedExpReciprocals p hp0 hp1 0,
      (Pantograph.deformedExpReciprocals_pos p hp0 hp1 0).le,
      (Pantograph.deformedExpReciprocals_lt_one p hp0 hp1 0).le⟩
    1 - p ≤ (c0 : ℝ) ∧
      (volume : Measure I).real (Set.Icc (0 : I) c0) = (c0 : ℝ) ∧
      (pantographInfiniteGraph p hp0 hp1).IsIndepSet (Set.Icc (0 : I) c0) ∧
      (∀ x ∈ Set.Icc (0 : I) c0, ∀ y ∈ Set.Icc (0 : I) c0,
        ¬ (pantographInfiniteGraph p hp0 hp1).Adj x y) := by
  let c0 : I := ⟨Pantograph.deformedExpReciprocals p hp0 hp1 0,
    (Pantograph.deformedExpReciprocals_pos p hp0 hp1 0).le,
    (Pantograph.deformedExpReciprocals_lt_one p hp0 hp1 0).le⟩
  have hno_adj : ∀ x ∈ Set.Icc (0 : I) c0, ∀ y ∈ Set.Icc (0 : I) c0,
      ¬ (pantographInfiniteGraph p hp0 hp1).Adj x y := fun x hx y hy hadj ↦
    (pantographInfiniteGraph_adj hp0 hp1 x y).mp hadj
      (((pantographInfinitePartOf_zero_iff hp0 hp1 x).mpr hx.2).trans
        ((pantographInfinitePartOf_zero_iff hp0 hp1 y).mpr hy.2).symm)
  refine ⟨Pantograph.one_sub_le_deformedExpReciprocals_zero p hp0 hp1, ?_,
    fun x hx y hy _ hadj ↦ hno_adj x hx y hy hadj, hno_adj⟩
  rw [measureReal_def, unitInterval.volume_Icc]
  change (ENNReal.ofReal ((c0 : ℝ) - 0)).toReal = (c0 : ℝ)
  rw [sub_zero, ENNReal.toReal_ofReal c0.2.1]

/-- **Edgeless subinterval of exact length `1 - p` in `pantographInfiniteGraph`:** for `0 < p < 1`,
the closed subinterval `[0, 1 - p] ⊆ unitInterval` has exact Lebesgue measure `1 - p` and contains
no edges of `pantographInfiniteGraph p hp0 hp1`. -/
theorem pantographInfiniteGraph_indep_interval {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let b : I := ⟨1 - p, by linarith, by linarith⟩
    (0 : I) ≤ b ∧
      (b : ℝ) - ((0 : I) : ℝ) = 1 - p ∧
      Subtype.val '' Set.Icc (0 : I) b = Set.Icc (0 : ℝ) (1 - p) ∧
      (volume : Measure I).real (Set.Icc (0 : I) b) = 1 - p ∧
      (pantographInfiniteGraph p hp0 hp1).IsIndepSet (Set.Icc (0 : I) b) ∧
      (∀ x ∈ Set.Icc (0 : I) b, ∀ y ∈ Set.Icc (0 : I) b,
        ¬ (pantographInfiniteGraph p hp0 hp1).Adj x y) := by
  let b : I := ⟨1 - p, by linarith, by linarith⟩
  have hb0 : (0 : I) ≤ b := Subtype.coe_le_coe.mp (by change (0 : ℝ) ≤ 1 - p; linarith)
  have hc0_ge := Pantograph.one_sub_le_deformedExpReciprocals_zero p hp0 hp1
  have hno_adj : ∀ x ∈ Set.Icc (0 : I) b, ∀ y ∈ Set.Icc (0 : I) b,
      ¬ (pantographInfiniteGraph p hp0 hp1).Adj x y := fun x hx y hy hadj ↦
    (pantographInfiniteGraph_adj hp0 hp1 x y).mp hadj
      (((pantographInfinitePartOf_zero_iff hp0 hp1 x).mpr
          ((Subtype.coe_le_coe.mpr hx.2).trans hc0_ge)).trans
        ((pantographInfinitePartOf_zero_iff hp0 hp1 y).mpr
          ((Subtype.coe_le_coe.mpr hy.2).trans hc0_ge)).symm)
  refine ⟨hb0, by simp, by simp [Set.image_subtype_val_Icc], ?_,
    fun x hx y hy _ hadj ↦ hno_adj x hx y hy hadj, hno_adj⟩
  rw [measureReal_def, unitInterval.volume_Icc]
  change (ENNReal.ofReal ((1 - p) - 0)).toReal = 1 - p
  rw [sub_zero, ENNReal.toReal_ofReal (by linarith)]

/-- **Existence of the `[0, 1]`-graph `W_p` with random clique densities and a `(1 - p)`-edgeless
interval:** for every `0 < p < 1`, there exists a simple graph `W` on `unitInterval` such that
1. for every `k ≥ 2`, `k` independent Lebesgue-uniform vertices in `[0, 1]` span a `k`-clique in
   `W` with probability `p ^ k.choose 2`; and
2. there exists a closed subinterval `[a, b] ⊆ [0, 1]` of length `1 - p` containing no edges of
   `W`. -/
theorem exists_graph_unitInterval_clique_prob_and_indep_interval {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∃ W : SimpleGraph I,
      (∀ k : ℕ, 2 ≤ k →
        ((Measure.pi fun _ : Fin k ↦ (volume : Measure I))
          {v : Fin k → I | ∀ i j : Fin k, i < j → W.Adj (v i) (v j)}).toReal =
          p ^ k.choose 2) ∧
      ∃ a b : I, a ≤ b ∧ (b : ℝ) - (a : ℝ) = 1 - p ∧
        (volume : Measure I).real (Set.Icc a b) = 1 - p ∧
        ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ¬ W.Adj x y := by
  have hind := pantographInfiniteGraph_indep_interval hp0 hp1
  exact ⟨pantographInfiniteGraph p hp0 hp1,
    fun k _ ↦ pantographInfiniteGraph_clique_prob hp0 hp1 k,
    0, ⟨1 - p, by linarith, by linarith⟩,
    hind.1, hind.2.1, hind.2.2.2.1, hind.2.2.2.2.2⟩

/-- **Concrete benchmark at `p = 1 / 2`:** in `pantographInfiniteGraph (1 / 2)`, uniform edges have
probability `1 / 2` and uniform triangles have probability `1 / 8`, while `[0, 1 / 2]` has Lebesgue
measure `1 / 2` and spans zero edges. -/
theorem pantographInfiniteGraph_half_triangle_prob_and_indep :
    let W := pantographInfiniteGraph (1 / 2) (by norm_num) (by norm_num)
    let halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩
    ((Measure.pi fun _ : Fin 2 ↦ (volume : Measure I))
        {v : Fin 2 → I | ∀ i j : Fin 2, i < j → W.Adj (v i) (v j)}).toReal = 1 / 2 ∧
      ((Measure.pi fun _ : Fin 3 ↦ (volume : Measure I))
        {v : Fin 3 → I | ∀ i j : Fin 3, i < j → W.Adj (v i) (v j)}).toReal = 1 / 8 ∧
      (volume : Measure I).real (Set.Icc (0 : I) halfI) = 1 / 2 ∧
      ∀ x ∈ Set.Icc (0 : I) halfI, ∀ y ∈ Set.Icc (0 : I) halfI, ¬ W.Adj x y := by
  have h2 := pantographInfiniteGraph_clique_prob (p := 1 / 2) (by norm_num) (by norm_num) 2
  have h3 := pantographInfiniteGraph_clique_prob (p := 1 / 2) (by norm_num) (by norm_num) 3
  have hind := pantographInfiniteGraph_indep_interval (p := 1 / 2) (by norm_num) (by norm_num)
  have hc2 : Nat.choose 2 2 = 1 := by decide
  have hc3 : Nat.choose 3 2 = 3 := by decide
  have hpow3 : (1 / 2 : ℝ) ^ 3 = 1 / 8 := by norm_num
  rw [hc2, pow_one] at h2; rw [hc3, hpow3] at h3
  have hhalf : (⟨1 - (1 / 2 : ℝ), by norm_num, by norm_num⟩ : I) =
      (⟨1 / 2, by norm_num, by norm_num⟩ : I) := Subtype.ext (by norm_num)
  refine ⟨h2, h3, ?_, fun x hx y hy ↦ ?_⟩
  · have hv := hind.2.2.2.1; rw [hhalf] at hv; linarith
  · have hadj := hind.2.2.2.2.2; rw [hhalf] at hadj; exact hadj x hx y hy

end InfiniteGraphProperties

end Papers.arxiv_2101_08173
