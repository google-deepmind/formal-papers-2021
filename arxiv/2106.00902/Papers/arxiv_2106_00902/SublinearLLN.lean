module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinpeng Li, Gaofeng Zong, "On the necessary
   and sufficient conditions for Peng's law of large numbers under sublinear expectations",
   arXiv:2106.00902, https://arxiv.org/abs/2106.00902. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00902.CanonicalPengLLN
public import Papers.arxiv_2106_00902.CredalRepresentation

import Papers.arxiv_2106_00902.Ottaviani

/-!
# Canonical Reduction and Necessary and Sufficient Conditions for Peng's LLN

This module formalizes Proposition 4.4 and Theorem 4.6 (eq. `(4.3)`) of Li and Zong
(`arXiv:2106.00902`), reducing finite-dimensional bounded Lipschitz distributions of an i.i.d.
sequence on a general sublinear expectation space `(Ω, ℋ, 𝔼)` to the kernel-generated i.i.d.
credal family `canonicalIIDLawSet 𝓟₀` on `CanonicalSpace := ℕ → ℝ`, and deriving the necessary
and sufficient conditions for Peng's weak law of large numbers on `(Ω, ℋ, 𝔼)`.

## Main declarations

* `Papers.arxiv_2106_00902.iid_sublinear_eq_canonical_upperExpectation`:
  Proposition 4.4, proving that for any i.i.d. sequence `X` on `(Ω, ℋ, 𝔼)` whose
  marginal sublinear distribution is represented by `𝓟₀`,
  `𝔼[φ(X₀, …, X_{n-1})] = 𝔼^{𝓟}[φ(Y₀, …, Y_{n-1})]` for every `n : ℕ` and
  `φ ∈ C_{b,Lip}(ℝⁿ)`.
* `Papers.arxiv_2106_00902.tendsto_exp_comp_sum_div_iff`:
  Theorem 4.6 (eq. `(4.3)` for `φ ∈ C_{b,Lip}(ℝ)`), proving without extra hypotheses beyond
  Definition 4.1 that for an i.i.d. sequence `X` on `(Ω, ℋ, 𝔼)` and `μ_lo ≤ μ_hi`,
  `∀ φ ∈ C_{b,Lip}(ℝ), 𝔼[φ(S_n / n)] → max_{μ_lo ≤ μ ≤ μ_hi} φ(μ)` if and only if:
  (i) `𝔼[ψ_n(X₀)] → 0`, (ii) `𝔼[(-n ∨ X₀) ∧ n] → μ_hi`, and
  (iii) `-𝔼[(-n ∨ -X₀) ∧ n] → μ_lo`.
* `Papers.arxiv_2106_00902.tendsto_exp_comp_sum_div_iff_boundedContinuous`:
  Theorem 4.6 (eq. `(4.3)` for all `φ ∈ C_b(ℝ)`) under the minimal well-posedness condition
  `∀ (φ : ℝ →ᵇ ℝ) (n : ℕ), (fun ω ↦ φ (S_n ω / n)) ∈ S.vars`.

## Source correspondence

Reference: `main.tex` (Section 4, lines 330–360 and 566–581).

* `Proposition 4.4`: `iid_sublinear_eq_canonical_upperExpectation`.
* `Theorem 4.6` (eq. `(4.3)`): `tendsto_exp_comp_sum_div_iff`,
  `tendsto_exp_comp_sum_div_iff_boundedContinuous`.

## Formalization Notes

None.
-/

public section

open Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
  Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2106_00902

/-! ### 1. Finite-Grid Step Kernels and Cylinder Integral Identities -/

section CanonicalReductionHelpers

private lemma nonempty_canonicalIIDLawSet {𝓟₀ : Set (Measure ℝ)} (hne : 𝓟₀.Nonempty)
    (hprob : ∀ ν ∈ 𝓟₀, IsProbabilityMeasure ν) :
    (canonicalIIDLawSet 𝓟₀).Nonempty := by
  rw [canonicalIIDLawSet_def]
  exact nonempty_canonicalLawSet (fun _ ↦ hne) (fun _ ↦ hprob)

private lemma isProbabilityMeasure_of_mem_canonicalIIDLawSet {𝓟₀ : Set (Measure ℝ)}
    {P : Measure CanonicalSpace} (hP : P ∈ canonicalIIDLawSet 𝓟₀) :
    IsProbabilityMeasure P := by
  rw [canonicalIIDLawSet_def] at hP
  exact isProbabilityMeasure_of_mem_canonicalLawSet hP

private noncomputable def listPiecewiseKernel {α : Type*} [MeasurableSpace α]
    {ι : Type*} (l : List ι)
    (B : ι → Set α) (hB : ∀ i ∈ l, MeasurableSet (B i))
    (ν : ι → Measure ℝ) (ν₀ : Measure ℝ) :
    ProbabilityTheory.Kernel α ℝ :=
  match l with
  | [] => ProbabilityTheory.Kernel.const α ν₀
  | a :: rest =>
    let _ : DecidablePred (· ∈ B a) := Classical.decPred _
    ProbabilityTheory.Kernel.piecewise (hB a (List.mem_cons_self ..))
      (ProbabilityTheory.Kernel.const α (ν a))
      (listPiecewiseKernel rest B (fun i hi ↦ hB i (List.mem_cons_of_mem a hi)) ν ν₀)

private lemma listPiecewiseKernel_isMarkovKernel {α : Type*} [MeasurableSpace α]
    {ι : Type*} (l : List ι)
    (B : ι → Set α) (hB : ∀ i ∈ l, MeasurableSet (B i))
    (ν : ι → Measure ℝ) (hν : ∀ i ∈ l, IsProbabilityMeasure (ν i))
    (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀] :
    ProbabilityTheory.IsMarkovKernel (listPiecewiseKernel l B hB ν ν₀) := by
  induction l with
  | nil =>
    dsimp only [listPiecewiseKernel]
    infer_instance
  | cons a rest ih =>
    have ha := hν a (List.mem_cons_self ..)
    have hrest := ih (fun i hi ↦ hB i (List.mem_cons_of_mem a hi))
      (fun i hi ↦ hν i (List.mem_cons_of_mem a hi))
    dsimp only [listPiecewiseKernel]
    infer_instance

private lemma listPiecewiseKernel_mem {α : Type*} [MeasurableSpace α]
    {ι : Type*} (l : List ι)
    (B : ι → Set α) (hB : ∀ i ∈ l, MeasurableSet (B i))
    (ν : ι → Measure ℝ) (ν₀ : Measure ℝ)
    {𝓟₀ : Set (Measure ℝ)} (hν₀_mem : ν₀ ∈ 𝓟₀) (hν_mem : ∀ i ∈ l, ν i ∈ 𝓟₀) (x : α) :
    listPiecewiseKernel l B hB ν ν₀ x ∈ 𝓟₀ := by
  induction l with
  | nil =>
    simpa [listPiecewiseKernel] using hν₀_mem
  | cons a rest ih =>
    dsimp only [listPiecewiseKernel]
    by_cases hxa : x ∈ B a
    · simp [ProbabilityTheory.Kernel.piecewise_apply, hxa, hν_mem a (List.mem_cons_self ..)]
    · simp only [ProbabilityTheory.Kernel.piecewise_apply, hxa, ↓reduceIte]
      exact ih _ (fun i hi ↦ hν_mem i (List.mem_cons_of_mem a hi))

private lemma listPiecewiseKernel_apply_of_pairwiseDisjoint {α : Type*} [MeasurableSpace α]
    {ι : Type*} (l : List ι)
    (B : ι → Set α) (hB : ∀ i ∈ l, MeasurableSet (B i))
    (hdisj : l.Pairwise (Disjoint on B))
    (ν : ι → Measure ℝ) (ν₀ : Measure ℝ)
    {a : ι} (ha : a ∈ l) {x : α} (hx : x ∈ B a) :
    listPiecewiseKernel l B hB ν ν₀ x = ν a := by
  induction l with
  | nil => cases ha
  | cons b rest ih =>
    dsimp only [listPiecewiseKernel]
    rw [List.pairwise_cons] at hdisj
    rcases List.mem_cons.mp ha with rfl | ha_rest
    · simp [ProbabilityTheory.Kernel.piecewise_apply, hx]
    · by_cases hxb : x ∈ B b
      · exfalso
        exact Set.disjoint_left.mp (hdisj.1 a ha_rest) hxb hx
      · simp only [ProbabilityTheory.Kernel.piecewise_apply, hxb, ↓reduceIte]
        exact ih _ hdisj.2 ha_rest

private noncomputable def gridPt (R M j : ℕ) : ℝ :=
  -(R : ℝ) + (j : ℝ) * (2 * (R : ℝ) / (M : ℝ))

private noncomputable def intervalCell (R M : ℕ) (j : Fin (M + 1)) : Set ℝ :=
  if j.1 < M then Set.Ico (gridPt R M j.1) (gridPt R M (j.1 + 1)) else {gridPt R M M}

private lemma measurableSet_intervalCell (R M : ℕ) (j : Fin (M + 1)) :
    MeasurableSet (intervalCell R M j) := by
  dsimp only [intervalCell]
  split_ifs
  · exact measurableSet_Ico
  · exact measurableSet_singleton _

private lemma gridPt_strictMono {R M : ℕ} (hR : 1 ≤ R) (hM : 1 ≤ M) :
    StrictMono (gridPt R M) := by
  intro a b hab
  have hstep : 0 < 2 * (R : ℝ) / (M : ℝ) := by positivity
  dsimp only [gridPt]
  have hab' : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  nlinarith

private lemma pairwiseDisjoint_intervalCell {R M : ℕ} (hR : 1 ≤ R) (hM : 1 ≤ M) :
    Pairwise (Disjoint on intervalCell R M) := by
  intro i j hij
  wlog hlt : i.1 < j.1
  · have hgt : j.1 < i.1 := lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hij).symm
    exact (this hR hM hij.symm hgt).symm
  have hi_lt_M : i.1 < M := lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp j.2)
  have hmono := gridPt_strictMono hR hM
  dsimp only [Function.onFun, intervalCell]
  simp only [hi_lt_M, ↓reduceIte]
  split_ifs with hj_lt_M
  · rw [Set.disjoint_left]
    intro x hxi hxj
    have h1 : gridPt R M (i.1 + 1) ≤ gridPt R M j.1 := hmono.monotone (by lia)
    linarith [hxi.2, hxj.1]
  · rw [Set.disjoint_singleton_right]
    intro hxi
    have h1 : gridPt R M (i.1 + 1) ≤ gridPt R M M := hmono.monotone (by lia)
    linarith [hxi.2]

private lemma iUnion_intervalCell_eq {R M : ℕ} (hR : 1 ≤ R) (hM : 1 ≤ M) :
    (⋃ j : Fin (M + 1), intervalCell R M j) = Set.Icc (-(R : ℝ)) (R : ℝ) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by lia)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by lia)
  have hgrid0 : gridPt R M 0 = -(R : ℝ) := by simp [gridPt]
  have hgridM : gridPt R M M = (R : ℝ) := by
    dsimp only [gridPt]
    field_simp [hM_pos.ne']
    ring
  ext x
  simp only [Set.mem_iUnion, Set.mem_Icc]
  constructor
  · rintro ⟨j, hj⟩
    dsimp only [intervalCell] at hj
    split_ifs at hj with hj_lt
    · have h0 : gridPt R M 0 ≤ gridPt R M j.1 := (gridPt_strictMono hR hM).monotone (Nat.zero_le _)
      have hM' : gridPt R M (j.1 + 1) ≤ gridPt R M M :=
        (gridPt_strictMono hR hM).monotone (by lia)
      exact ⟨by linarith [hj.1, hgrid0], by linarith [hj.2, hgridM]⟩
    · rw [Set.mem_singleton_iff] at hj
      rw [hj, hgridM]
      exact ⟨by linarith, le_rfl⟩
  · rintro ⟨hx1, hx2⟩
    rcases eq_or_lt_of_le hx2 with rfl | hx_lt
    · refine ⟨⟨M, Nat.lt_succ_self M⟩, ?_⟩
      simp [intervalCell, hgridM]
    · let step : ℝ := 2 * (R : ℝ) / (M : ℝ)
      have hstep_pos : 0 < step := by dsimp only [step]; positivity
      let k : ℕ := ⌊(x + (R : ℝ)) / step⌋₊
      have hk_lt_M : k < M := by
        rw [Nat.floor_lt (div_nonneg (by linarith) hstep_pos.le)]
        rw [div_lt_iff₀ hstep_pos]
        dsimp only [step]
        have hmul : (M : ℝ) * (2 * (R : ℝ) / (M : ℝ)) = 2 * (R : ℝ) := by
          field_simp [hM_pos.ne']
        linarith
      refine ⟨⟨k, Nat.lt_succ_of_lt hk_lt_M⟩, ?_⟩
      dsimp only [intervalCell]
      simp only [hk_lt_M, ↓reduceIte, Set.mem_Ico]
      have hk1 : (k : ℝ) ≤ (x + (R : ℝ)) / step :=
        Nat.floor_le (div_nonneg (by linarith) hstep_pos.le)
      have hk2 : (x + (R : ℝ)) / step < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [le_div_iff₀ hstep_pos] at hk1
      rw [div_lt_iff₀ hstep_pos] at hk2
      dsimp only [gridPt, step] at hk1 hk2 ⊢
      push_cast
      exact ⟨by linarith, by linarith⟩

private lemma abs_sub_le_of_mem_intervalCell {R M : ℕ} (hM : 1 ≤ M) {j : Fin (M + 1)}
    {x y : ℝ} (hx : x ∈ intervalCell R M j) (hy : y ∈ intervalCell R M j) :
    |x - y| ≤ 2 * (R : ℝ) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by lia)
  dsimp only [intervalCell] at hx hy
  split_ifs at hx hy with hj_lt
  · have hdiff : gridPt R M (j.1 + 1) - gridPt R M j.1 = 2 * (R : ℝ) / (M : ℝ) := by
      dsimp only [gridPt]; push_cast; ring
    rw [abs_le]
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  · rw [Set.mem_singleton_iff] at hx hy
    rw [hx, hy, sub_self, abs_zero]
    positivity

private noncomputable def cubeCell (m R M : ℕ) (α : Fin (m + 1) → Fin (M + 1)) :
    Set (Fin (m + 1) → ℝ) :=
  {x | ∀ i : Fin (m + 1), x i ∈ intervalCell R M (α i)}

private lemma measurableSet_cubeCell (m R M : ℕ) (α : Fin (m + 1) → Fin (M + 1)) :
    MeasurableSet (cubeCell m R M α) := by
  have heq : cubeCell m R M α = ⋂ i : Fin (m + 1), (fun x : Fin (m + 1) → ℝ ↦ x i) ⁻¹'
      intervalCell R M (α i) := by
    ext x; simp [cubeCell]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    (measurableSet_intervalCell R M (α i)).preimage (measurable_pi_apply i)

private lemma pairwiseDisjoint_cubeCell {m R M : ℕ} (hR : 1 ≤ R) (hM : 1 ≤ M) :
    Pairwise (Disjoint on cubeCell m R M) := by
  intro α β hαβ
  have hex : ∃ i : Fin (m + 1), α i ≠ β i := by
    by_contra hall
    push Not at hall
    exact hαβ (funext hall)
  obtain ⟨i, hi⟩ := hex
  rw [Function.onFun, Set.disjoint_left]
  intro x hxα hxβ
  exact Set.disjoint_left.mp (pairwiseDisjoint_intervalCell hR hM hi) (hxα i) (hxβ i)

private lemma iUnion_cubeCell_eq {m R M : ℕ} (hR : 1 ≤ R) (hM : 1 ≤ M) :
    (⋃ α : Fin (m + 1) → Fin (M + 1), cubeCell m R M α) =
      {x : Fin (m + 1) → ℝ | ∀ i : Fin (m + 1), |x i| ≤ (R : ℝ)} := by
  ext x
  simp only [cubeCell, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨α, hα⟩ i
    have hmem : x i ∈ Set.Icc (-(R : ℝ)) (R : ℝ) := by
      rw [← iUnion_intervalCell_eq hR hM]
      exact Set.mem_iUnion.mpr ⟨α i, hα i⟩
    exact abs_le.mpr hmem
  · intro hx
    have hex : ∀ i : Fin (m + 1), ∃ j : Fin (M + 1), x i ∈ intervalCell R M j := by
      intro i
      have hmem : x i ∈ Set.Icc (-(R : ℝ)) (R : ℝ) := abs_le.mp (hx i)
      rw [← iUnion_intervalCell_eq hR hM, Set.mem_iUnion] at hmem
      exact hmem
    choose α hα using hex
    exact ⟨α, hα⟩

private lemma dist_le_of_mem_cubeCell {m R M : ℕ} (hM : 1 ≤ M)
    {α : Fin (m + 1) → Fin (M + 1)}
    {x y : Fin (m + 1) → ℝ} (hx : x ∈ cubeCell m R M α) (hy : y ∈ cubeCell m R M α) :
    dist x y ≤ 2 * (R : ℝ) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by lia)
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [Real.dist_eq]
  exact abs_sub_le_of_mem_intervalCell hM (hx i) (hy i)

private lemma integral_map_frestrictLe_zero_trajMeasure
    (μ₀ : Measure ℝ)
    (κ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ)
    [∀ n, ProbabilityTheory.IsMarkovKernel (κ n)]
    (f : (Π _ : Finset.Iic 0, ℝ) →ᵇ ℝ) :
    ∫ y, f y ∂((ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ).map
      (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) 0)) =
      ∫ x₀, f (fun _ : Finset.Iic 0 ↦ x₀) ∂μ₀ := by
  rw [map_frestrictLe_trajMeasure_eq μ₀ κ 0,
    ProbabilityTheory.Kernel.partialTraj_self, Measure.id_comp,
    integral_map (MeasurableEquiv.measurable _).aemeasurable f.continuous.aestronglyMeasurable]
  rfl

private lemma integral_map_frestrictLe_succ_trajMeasure
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ)
    [∀ n, ProbabilityTheory.IsMarkovKernel (κ n)] (n : ℕ)
    (f : (Π _ : Finset.Iic (n + 1), ℝ) →ᵇ ℝ) :
    ∫ y, f y ∂((ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ).map
      (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) (n + 1))) =
      ∫ x, ∫ z, f (IicProdIoc (X := fun _ : ℕ ↦ ℝ) n (n + 1)
        (x, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) n z))
        ∂(κ n x) ∂((ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ).map
          (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) n)) := by
  let P := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ
  have : IsProbabilityMeasure P := inferInstance
  have hmeas_iic : Measurable (IicProdIoc (X := fun _ : ℕ ↦ ℝ) n (n + 1)) :=
    measurable_IicProdIoc
  have hcomp_eq : P.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) (n + 1)) =
      ((P.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) n)) ⊗ₘ
        ((κ n).map (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) n))).map
        (IicProdIoc (X := fun _ : ℕ ↦ ℝ) n (n + 1)) := by
    rw [map_frestrictLe_trajMeasure_eq μ₀ κ (n + 1),
      ProbabilityTheory.Kernel.partialTraj_succ_eq_comp (Nat.zero_le n),
      ← Measure.comp_assoc, ← map_frestrictLe_trajMeasure_eq μ₀ κ n,
      ProbabilityTheory.Kernel.partialTraj_succ_self,
      Measure.compProd_eq_comp_prod,
      Measure.map_comp _ _ hmeas_iic]
  rw [hcomp_eq, integral_map hmeas_iic.aemeasurable f.continuous.aestronglyMeasurable]
  let g_prod : (Π _ : Finset.Iic n, ℝ) × (Π _ : Finset.Ioc n (n + 1), ℝ) → ℝ :=
    fun z ↦ f (IicProdIoc (X := fun _ : ℕ ↦ ℝ) n (n + 1) z)
  have hint_prod : Integrable g_prod
      ((P.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) n)) ⊗ₘ
        ((κ n).map (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) n))) :=
    Integrable.of_bound (f.continuous.measurable.comp hmeas_iic).aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall fun z ↦ f.norm_coe_le_norm _)
  change ∫ z, g_prod z ∂_ = _
  rw [Measure.integral_compProd hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ProbabilityTheory.Kernel.map_apply _ (MeasurableEquiv.measurable _)]
  have hmeas_sing : Measurable (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) n) :=
    MeasurableEquiv.measurable _
  have haestr : AEStronglyMeasurable
      (fun y ↦ g_prod (x, y))
      ((κ n x).map (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) n)) :=
    (f.continuous.measurable.comp
      (hmeas_iic.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  rw [integral_map hmeas_sing.aemeasurable haestr]

private noncomputable def isBoundedLipToBCF {α : Type*} [PseudoMetricSpace α]
    {φ : α → ℝ} (hφ : IsBoundedLip φ) : α →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup φ hφ.continuous
    (Classical.choose hφ.bdd_nonneg)
    (fun x ↦ by
      rw [Real.norm_eq_abs]
      exact (Classical.choose_spec hφ.bdd_nonneg).2 x)

private lemma isBoundedLipToBCF_apply {α : Type*} [PseudoMetricSpace α]
    {φ : α → ℝ} (hφ : IsBoundedLip φ) (x : α) :
    isBoundedLipToBCF hφ x = φ x := rfl

private lemma isBoundedLip_snoc_right {n : ℕ} {φ : (Fin (n + 1) → ℝ) → ℝ}
    (hφ : IsBoundedLip φ) (x : Fin n → ℝ) :
    IsBoundedLip (fun y : ℝ ↦ φ (Fin.snoc x y)) := by
  obtain ⟨C, _, hC⟩ := hφ.bdd_nonneg
  obtain ⟨K, hK⟩ := (isBoundedLip_iff.mp hφ).2
  refine isBoundedLip_iff.mpr ⟨⟨C, fun y ↦ hC _⟩, ⟨K, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩⟩
  calc dist (φ (Fin.snoc x y₁)) (φ (Fin.snoc x y₂))
    _ ≤ (K : ℝ) * dist (Fin.snoc x y₁ : Fin (n + 1) → ℝ)
          (Fin.snoc x y₂ : Fin (n + 1) → ℝ) := hK.dist_le_mul _ _
    _ ≤ (K : ℝ) * dist y₁ y₂ := by
        refine mul_le_mul_of_nonneg_left ?_ K.coe_nonneg
        rw [dist_pi_le_iff dist_nonneg]
        intro i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp

private lemma isBoundedLip_upperExpectation_snoc
    {𝓟₀ : Set (Measure ℝ)} (hne : 𝓟₀.Nonempty)
    (hprob : ∀ ν ∈ 𝓟₀, IsProbabilityMeasure ν)
    {n : ℕ} {φ : (Fin (n + 1) → ℝ) → ℝ} (hφ : IsBoundedLip φ) :
    IsBoundedLip (fun x : Fin n → ℝ ↦
      ProbabilityTheory.upperExpectation 𝓟₀ (fun y ↦ φ (Fin.snoc x y))) := by
  obtain ⟨C, hC0, hC⟩ := hφ.bdd_nonneg
  obtain ⟨K, hK⟩ := (isBoundedLip_iff.mp hφ).2
  have hbdd_of : ∀ x : Fin n → ℝ, BddAbove ((fun ν : Measure ℝ ↦
      ∫ y, φ (Fin.snoc x y) ∂ν) '' 𝓟₀) := fun x ↦ by
    refine ⟨C, ?_⟩
    rintro _ ⟨ν, hν, rfl⟩
    dsimp only
    have := hprob ν hν
    let ψ := isBoundedLipToBCF (isBoundedLip_snoc_right hφ x)
    have h1 : ∫ y, φ (Fin.snoc x y) ∂ν = ∫ y, ψ y ∂ν := rfl
    rw [h1]
    exact (le_abs_self _).trans ((abs_integral_bcf_le_norm ν ψ).trans
      ((BoundedContinuousFunction.norm_le hC0).mpr fun y ↦ by
        simpa [ψ, isBoundedLipToBCF_apply, Real.norm_eq_abs] using hC (Fin.snoc x y)))
  refine isBoundedLip_iff.mpr
    ⟨⟨C, fun x ↦ abs_le.mpr ⟨?_, ?_⟩⟩, ⟨K, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩⟩
  · obtain ⟨ν₀, hν₀⟩ := hne
    have := hprob ν₀ hν₀
    have hint_ge : -C ≤ ∫ y, φ (Fin.snoc x y) ∂ν₀ := by
      calc -C = ∫ _ : ℝ, (-C) ∂ν₀ := by simp [probReal_univ]
        _ ≤ ∫ y, φ (Fin.snoc x y) ∂ν₀ :=
            integral_mono (integrable_const _)
              ((isBoundedLipToBCF (isBoundedLip_snoc_right hφ x)).integrable ν₀)
              fun y ↦ (abs_le.mp (hC _)).1
    exact hint_ge.trans (le_upperExpectation_of_mem (hbdd_of x) hν₀)
  · rw [ProbabilityTheory.upperExpectation_apply]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨ν, hν, rfl⟩
    have := hprob ν hν
    calc ∫ y, φ (Fin.snoc x y) ∂ν
      _ ≤ ∫ _ : ℝ, C ∂ν :=
          integral_mono ((isBoundedLipToBCF (isBoundedLip_snoc_right hφ x)).integrable ν)
            (integrable_const _) fun y ↦ (abs_le.mp (hC _)).2
      _ = C := by simp [probReal_univ]
  · rw [Real.dist_eq, abs_le]
    have hdiff : ∀ a b : Fin n → ℝ,
        ProbabilityTheory.upperExpectation 𝓟₀ (fun y ↦ φ (Fin.snoc a y)) -
        ProbabilityTheory.upperExpectation 𝓟₀ (fun y ↦ φ (Fin.snoc b y)) ≤
        (K : ℝ) * dist a b := by
      intro a b
      rw [sub_le_iff_le_add, ProbabilityTheory.upperExpectation_apply]
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨ν, hν, rfl⟩
      have := hprob ν hν
      have hint_le : ∫ y, φ (Fin.snoc a y) ∂ν ≤
          ∫ y, φ (Fin.snoc b y) ∂ν + (K : ℝ) * dist a b := by
        calc ∫ y, φ (Fin.snoc a y) ∂ν
          _ ≤ ∫ y, (φ (Fin.snoc b y) + (K : ℝ) * dist a b) ∂ν := by
              refine integral_mono ((isBoundedLipToBCF (isBoundedLip_snoc_right hφ a)).integrable ν)
                (((isBoundedLipToBCF (isBoundedLip_snoc_right hφ b)).integrable ν).add
                  (integrable_const _)) fun y ↦ ?_
              have hd : |φ (Fin.snoc a y) - φ (Fin.snoc b y)| ≤ (K : ℝ) * dist a b := by
                calc |φ (Fin.snoc a y) - φ (Fin.snoc b y)|
                  _ = dist (φ (Fin.snoc a y)) (φ (Fin.snoc b y)) := (Real.dist_eq _ _).symm
                  _ ≤ (K : ℝ) * dist (Fin.snoc a y : Fin (n + 1) → ℝ)
                        (Fin.snoc b y : Fin (n + 1) → ℝ) := hK.dist_le_mul _ _
                  _ ≤ (K : ℝ) * dist a b := by
                      refine mul_le_mul_of_nonneg_left ?_ K.coe_nonneg
                      rw [dist_pi_le_iff dist_nonneg]
                      intro i
                      refine Fin.lastCases ?_ ?_ i
                      · simp
                      · intro j
                        simp only [Fin.snoc_castSucc]
                        exact dist_le_pi_dist a b j
              linarith [(abs_le.mp hd).2]
          _ = (∫ y, φ (Fin.snoc b y) ∂ν) + (K : ℝ) * dist a b := by
              have hint_b : Integrable (fun y : ℝ ↦ φ (Fin.snoc b y)) ν :=
                (isBoundedLipToBCF (isBoundedLip_snoc_right hφ b)).integrable ν
              rw [integral_add hint_b (integrable_const _), integral_const]
              simp [probReal_univ]
      linarith [hint_le, le_upperExpectation_of_mem (hbdd_of b) hν]
    refine ⟨?_, hdiff x₁ x₂⟩
    have h2 := hdiff x₂ x₁
    rw [dist_comm] at h2
    linarith

private lemma upperExpectation_canonicalIIDLawSet_snoc
    {𝓟₀ : Set (Measure ℝ)} (hne : 𝓟₀.Nonempty)
    (hprob : ∀ ν ∈ 𝓟₀, IsProbabilityMeasure ν)
    (n : ℕ) {φ : (Fin (n + 1) → ℝ) → ℝ} (hφ : IsBoundedLip φ) :
    ProbabilityTheory.upperExpectation (canonicalIIDLawSet 𝓟₀)
      (fun ω ↦ φ (fun i : Fin (n + 1) ↦ canonicalRV i.1 ω)) =
    ProbabilityTheory.upperExpectation (canonicalIIDLawSet 𝓟₀)
      (fun ω ↦ ProbabilityTheory.upperExpectation 𝓟₀
        (fun y ↦ φ (Fin.snoc (fun i : Fin n ↦ canonicalRV i.1 ω) y))) := by
  let 𝓟 := canonicalIIDLawSet 𝓟₀
  have h𝓟_ne : 𝓟.Nonempty := nonempty_canonicalIIDLawSet hne hprob
  have h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P :=
    fun _ hP ↦ isProbabilityMeasure_of_mem_canonicalIIDLawSet hP
  let g : (Fin n → ℝ) → ℝ := fun x ↦
    ProbabilityTheory.upperExpectation 𝓟₀ (fun y ↦ φ (Fin.snoc x y))
  have hg_lip : IsBoundedLip g := isBoundedLip_upperExpectation_snoc hne hprob hφ
  obtain ⟨C_φ, hCφ0, hCφ⟩ := hφ.bdd_nonneg
  obtain ⟨C_g, hCg0, hCg⟩ := hg_lip.bdd_nonneg
  obtain ⟨K_φ, hKφ⟩ := (isBoundedLip_iff.mp hφ).2
  obtain ⟨K_g, hKg⟩ := (isBoundedLip_iff.mp hg_lip).2
  have hbdd_φ : BddAbove ((fun P : Measure CanonicalSpace ↦
      ∫ ω, φ (fun i : Fin (n + 1) ↦ canonicalRV i.1 ω) ∂P) '' 𝓟) := by
    refine ⟨C_φ, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    dsimp only
    have := h𝓟_prob P hP
    let ψ : CanonicalSpace →ᵇ ℝ :=
      (isBoundedLipToBCF hφ).compContinuous ⟨fun ω (i : Fin (n + 1)) ↦ canonicalRV i.1 ω,
        continuous_pi fun i ↦ by simp_rw [canonicalRV_apply]; exact continuous_apply i.1⟩
    have h1 : ∫ ω, φ (fun i : Fin (n + 1) ↦ canonicalRV i.1 ω) ∂P = ∫ ω, ψ ω ∂P := rfl
    rw [h1]
    exact (le_abs_self _).trans ((abs_integral_bcf_le_norm P ψ).trans
      ((BoundedContinuousFunction.norm_le hCφ0).mpr fun ω ↦ by
        simpa [ψ, isBoundedLipToBCF_apply, Real.norm_eq_abs] using hCφ _))
  have hbdd_g : BddAbove ((fun P : Measure CanonicalSpace ↦
      ∫ ω, g (fun i : Fin n ↦ canonicalRV i.1 ω) ∂P) '' 𝓟) := by
    refine ⟨C_g, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    dsimp only
    have := h𝓟_prob P hP
    let ψ : CanonicalSpace →ᵇ ℝ :=
      (isBoundedLipToBCF hg_lip).compContinuous ⟨fun ω (i : Fin n) ↦ canonicalRV i.1 ω,
        continuous_pi fun i ↦ by simp_rw [canonicalRV_apply]; exact continuous_apply i.1⟩
    have h1 : ∫ ω, g (fun i : Fin n ↦ canonicalRV i.1 ω) ∂P = ∫ ω, ψ ω ∂P := rfl
    rw [h1]
    exact (le_abs_self _).trans ((abs_integral_bcf_le_norm P ψ).trans
      ((BoundedContinuousFunction.norm_le hCg0).mpr fun ω ↦ by
        simpa [ψ, isBoundedLipToBCF_apply, Real.norm_eq_abs] using hCg _))
  have hbdd_slice : ∀ x : Fin n → ℝ, BddAbove ((fun ν : Measure ℝ ↦
      ∫ y, φ (Fin.snoc x y) ∂ν) '' 𝓟₀) := fun x ↦ by
    refine ⟨C_φ, ?_⟩
    rintro _ ⟨ν, hν, rfl⟩
    dsimp only
    have := hprob ν hν
    calc ∫ y, φ (Fin.snoc x y) ∂ν
      _ ≤ ∫ _ : ℝ, C_φ ∂ν :=
          integral_mono ((isBoundedLipToBCF (isBoundedLip_snoc_right hφ x)).integrable ν)
            (integrable_const _) fun y ↦ (abs_le.mp (hCφ _)).2
      _ = C_φ := by simp [probReal_univ]
  cases n with
  | zero =>
    have hg0 : ∀ ω : CanonicalSpace,
        g (fun i : Fin 0 ↦ canonicalRV i.1 ω) = g Fin.elim0 := fun ω ↦ by
      congr 1; ext i; exact Fin.elim0 i
    have hrhs_eq : ProbabilityTheory.upperExpectation 𝓟
        (fun ω ↦ g (fun i : Fin 0 ↦ canonicalRV i.1 ω)) = g Fin.elim0 := by
      simp_rw [hg0]
      rw [ProbabilityTheory.upperExpectation_apply]
      apply le_antisymm
      · refine csSup_le (h𝓟_ne.image _) ?_
        rintro _ ⟨P, hP, rfl⟩
        have := h𝓟_prob P hP
        simp [probReal_univ]
      · obtain ⟨P₀, hP₀⟩ := h𝓟_ne
        have := h𝓟_prob P₀ hP₀
        refine le_csSup_of_le hbdd_g ⟨P₀, hP₀, rfl⟩ ?_
        simp [probReal_univ]
    rw [hrhs_eq]
    apply le_antisymm
    · rw [ProbabilityTheory.upperExpectation_apply]
      refine csSup_le (h𝓟_ne.image _) ?_
      rintro _ ⟨P, hP, rfl⟩
      dsimp only
      rw [mem_canonicalIIDLawSet_iff, mem_canonicalLawSet_iff] at hP
      obtain ⟨μ₀, hμ₀_prob, κ, hκ_markov, hμ₀_mem, hκ_mem, rfl⟩ := hP
      let f₀ : (Π _ : Finset.Iic 0, ℝ) →ᵇ ℝ :=
        (isBoundedLipToBCF hφ).compContinuous
          ⟨fun y (i : Fin 1) ↦ y ⟨0, Finset.mem_Iic.mpr le_rfl⟩,
           continuous_pi fun _ ↦ continuous_apply _⟩
      have h1 : ∫ ω, φ (fun i : Fin 1 ↦ canonicalRV i.1 ω)
          ∂(ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ) =
          ∫ y, f₀ y ∂((ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ).map
            (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) 0)) := by
        rw [integral_map (Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ ℝ) 0).aemeasurable
          f₀.continuous.aestronglyMeasurable]
        congr 1 with ω; congr 1; ext i; fin_cases i; rw [canonicalRV_apply]; rfl
      rw [h1, integral_map_frestrictLe_zero_trajMeasure μ₀ κ f₀]
      have h2 : (fun x₀ : ℝ ↦ f₀ (fun _ : Finset.Iic 0 ↦ x₀)) =
          fun x₀ : ℝ ↦ φ (Fin.snoc Fin.elim0 x₀) := by
        ext x₀; change φ _ = φ _; congr 1
      rw [h2]
      exact le_upperExpectation_of_mem (hbdd_slice Fin.elim0) hμ₀_mem
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      dsimp only [g]
      rw [ProbabilityTheory.upperExpectation_apply]
      obtain ⟨_, ⟨ν₀, hν₀, rfl⟩, hlt⟩ :=
        exists_lt_of_lt_csSup (hne.image _)
          (sub_lt_self (sSup ((fun ν : Measure ℝ ↦ ∫ y, φ (Fin.snoc Fin.elim0 y) ∂ν) '' 𝓟₀)) hε)
      dsimp only at hlt
      have hν₀_prob : IsProbabilityMeasure ν₀ := hprob ν₀ hν₀
      let κ_const : (k : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic k, ℝ) ℝ :=
        fun k ↦ ProbabilityTheory.Kernel.const (Π _ : Finset.Iic k, ℝ) ν₀
      let P_ν₀ := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) ν₀ κ_const
      have hP_ν₀_mem : P_ν₀ ∈ 𝓟 := productMeasure_mem_canonicalIIDLawSet hν₀ hν₀_prob
      have hint_eq : ∫ y, φ (Fin.snoc Fin.elim0 y) ∂ν₀ =
          ∫ ω, φ (fun i : Fin 1 ↦ canonicalRV i.1 ω) ∂P_ν₀ := by
        have hcomp_rv : (fun ω : CanonicalSpace ↦ φ (fun i : Fin 1 ↦ canonicalRV i.1 ω)) =
            fun ω : CanonicalSpace ↦ φ (Fin.snoc Fin.elim0 (canonicalRV 0 ω)) := by
          ext ω; congr 1; ext i; fin_cases i; rfl
        rw [hcomp_rv, ← map_canonicalRV_trajMeasure_const ν₀ 0,
          integral_map (measurable_canonicalRV 0).aemeasurable
            (isBoundedLip_snoc_right hφ Fin.elim0).continuous.aestronglyMeasurable]
      have hle_sup : ∫ ω, φ (fun i : Fin 1 ↦ canonicalRV i.1 ω) ∂P_ν₀ ≤
          ProbabilityTheory.upperExpectation 𝓟
            (fun ω ↦ φ (fun i : Fin 1 ↦ canonicalRV i.1 ω)) :=
        le_upperExpectation_of_mem hbdd_φ hP_ν₀_mem
      rw [hint_eq] at hlt
      linarith
  | succ m =>
    classical
    let rest_Iic : (Π _ : Finset.Iic m, ℝ) → (Fin (m + 1) → ℝ) :=
      fun x i ↦ x ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩
    have hcont_rest : Continuous rest_Iic :=
      continuous_pi fun i ↦ continuous_apply _
    let full_Iic : (Π _ : Finset.Iic (m + 1), ℝ) → (Fin (m + 2) → ℝ) :=
      fun y i ↦ y ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩
    have hcont_full : Continuous full_Iic :=
      continuous_pi fun i ↦ continuous_apply _
    have hfull_iicProd : ∀ (x : Π _ : Finset.Iic m, ℝ) (z : ℝ),
        full_Iic (IicProdIoc (X := fun _ : ℕ ↦ ℝ) m (m + 1)
          (x, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) m z)) =
        Fin.snoc (rest_Iic x) z := by
      intro x z
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [full_Iic, IicProdIoc_def, MeasurableEquiv.piSingleton]
      · intro j
        have hj_le : j.1 ≤ m := Nat.lt_succ_iff.mp j.2
        simp [full_Iic, rest_Iic, IicProdIoc_def, hj_le]
    have hcont_iicProd : Continuous (IicProdIoc (X := fun _ : ℕ ↦ ℝ) m (m + 1)) :=
      continuous_pi fun k ↦ by
        dsimp only [IicProdIoc_def]
        split_ifs
        · exact (continuous_apply _).comp continuous_fst
        · exact (continuous_apply _).comp continuous_snd
    have hcont_piSing : Continuous (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) m) := by
      simp only [MeasurableEquiv.piSingleton, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      refine continuous_pi fun ⟨k_val, hk_mem⟩ ↦ ?_
      have hk_val : k_val = m + 1 := by
        rw [Finset.mem_Ioc] at hk_mem
        omega
      subst hk_val
      exact continuous_id
    apply le_antisymm
    · rw [ProbabilityTheory.upperExpectation_apply]
      refine csSup_le (h𝓟_ne.image _) ?_
      rintro _ ⟨P, hP, rfl⟩
      dsimp only
      rw [mem_canonicalIIDLawSet_iff, mem_canonicalLawSet_iff] at hP
      obtain ⟨μ₀, hμ₀_prob, κ, hκ_markov, hμ₀_mem, hκ_mem, rfl⟩ := hP
      let Q := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ
      have : IsProbabilityMeasure Q := inferInstance
      let f_full : (Π _ : Finset.Iic (m + 1), ℝ) →ᵇ ℝ :=
        (isBoundedLipToBCF hφ).compContinuous ⟨full_Iic, hcont_full⟩
      let f_rest : (Π _ : Finset.Iic m, ℝ) →ᵇ ℝ :=
        (isBoundedLipToBCF hg_lip).compContinuous ⟨rest_Iic, hcont_rest⟩
      have hQ_full : ∫ ω, φ (fun i : Fin (m + 2) ↦ canonicalRV i.1 ω) ∂Q =
          ∫ y, f_full y ∂(Q.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) (m + 1))) := by
        rw [integral_map (Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ ℝ) (m + 1)).aemeasurable
          f_full.continuous.aestronglyMeasurable]
        congr 1 with ω
        rw [BoundedContinuousFunction.compContinuous_apply, isBoundedLipToBCF_apply]
        congr 1; ext i; dsimp only [full_Iic]; rw [canonicalRV_apply]; rfl
      have hQ_rest : ∫ ω, g (fun i : Fin (m + 1) ↦ canonicalRV i.1 ω) ∂Q =
          ∫ x, f_rest x ∂(Q.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) m)) := by
        rw [integral_map (Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ ℝ) m).aemeasurable
          f_rest.continuous.aestronglyMeasurable]
        congr 1 with ω
        rw [BoundedContinuousFunction.compContinuous_apply, isBoundedLipToBCF_apply]
        congr 1; ext i; dsimp only [rest_Iic]; rw [canonicalRV_apply]; rfl
      rw [hQ_full, integral_map_frestrictLe_succ_trajMeasure μ₀ κ m f_full]
      have hinner_le : ∀ x : Π _ : Finset.Iic m, ℝ,
          ∫ z, f_full (IicProdIoc (X := fun _ : ℕ ↦ ℝ) m (m + 1)
            (x, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) m z)) ∂(κ m x) ≤ f_rest x := by
        intro x
        have heq_fn : (fun z : ℝ ↦ f_full (IicProdIoc (X := fun _ : ℕ ↦ ℝ) m (m + 1)
            (x, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) m z))) =
            fun z : ℝ ↦ φ (Fin.snoc (rest_Iic x) z) := by
          ext z
          rw [BoundedContinuousFunction.compContinuous_apply, isBoundedLipToBCF_apply]
          dsimp only [ContinuousMap.coe_mk]
          rw [hfull_iicProd]
        rw [heq_fn]
        exact le_upperExpectation_of_mem (hbdd_slice (rest_Iic x)) (hκ_mem m x)
      have hm_prob : IsProbabilityMeasure (Q.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) m)) :=
        (Measure.isProbabilityMeasure_map_iff
          (Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ ℝ) m).aemeasurable).mpr inferInstance
      have hint_lhs : Integrable (fun x : Π _ : Finset.Iic m, ℝ ↦
          ∫ z, f_full (IicProdIoc (X := fun _ : ℕ ↦ ℝ) m (m + 1)
            (x, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) m z)) ∂(κ m x))
          (Q.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) m)) := by
        have hstr : StronglyMeasurable (fun x : Π _ : Finset.Iic m, ℝ ↦
            ∫ z, f_full (IicProdIoc (X := fun _ : ℕ ↦ ℝ) m (m + 1)
              (x, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) m z)) ∂(κ m x)) := by
          have hcont2 : Continuous (fun p : (Π _ : Finset.Iic m, ℝ) × ℝ ↦
              f_full (IicProdIoc (X := fun _ : ℕ ↦ ℝ) m (m + 1)
                (p.1, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) m p.2))) :=
            f_full.continuous.comp (hcont_iicProd.comp
              (continuous_fst.prodMk (hcont_piSing.comp continuous_snd)))
          exact hcont2.stronglyMeasurable.integral_kernel_prod_right
        refine Integrable.of_bound hstr.aestronglyMeasurable C_φ
          (Filter.Eventually.of_forall fun x ↦ ?_)
        have := hprob (κ m x) (hκ_mem m x)
        have hmeas_z : Measurable (fun z : ℝ ↦
            f_full (IicProdIoc (X := fun _ : ℕ ↦ ℝ) m (m + 1)
              (x, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) m z))) :=
          f_full.continuous.measurable.comp
            (measurable_IicProdIoc.comp (measurable_const.prodMk (MeasurableEquiv.measurable _)))
        have hint_z : Integrable (fun z : ℝ ↦
            f_full (IicProdIoc (X := fun _ : ℕ ↦ ℝ) m (m + 1)
              (x, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) m z))) (κ m x) :=
          Integrable.of_bound hmeas_z.aestronglyMeasurable C_φ
            (Filter.Eventually.of_forall fun z ↦ by
              rw [Real.norm_eq_abs]; exact hCφ _)
        rw [Real.norm_eq_abs, abs_le]
        refine ⟨?_, ?_⟩
        · calc -C_φ = ∫ _ : ℝ, (-C_φ) ∂(κ m x) := by simp [probReal_univ]
            _ ≤ ∫ z, f_full (IicProdIoc (X := fun _ : ℕ ↦ ℝ) m (m + 1)
                  (x, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) m z)) ∂(κ m x) :=
                integral_mono (integrable_const _) hint_z fun z ↦ (abs_le.mp (hCφ _)).1
        · calc ∫ z, f_full (IicProdIoc (X := fun _ : ℕ ↦ ℝ) m (m + 1)
                (x, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) m z)) ∂(κ m x)
            _ ≤ ∫ _ : ℝ, C_φ ∂(κ m x) :=
                integral_mono hint_z (integrable_const _) fun z ↦ (abs_le.mp (hCφ _)).2
            _ = C_φ := by simp [probReal_univ]
      have hstep1 : ∫ x, ∫ z, f_full (IicProdIoc (X := fun _ : ℕ ↦ ℝ) m (m + 1)
          (x, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) m z)) ∂(κ m x)
          ∂(Q.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) m)) ≤
          ∫ x, f_rest x ∂(Q.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) m)) :=
        integral_mono hint_lhs (f_rest.integrable _) hinner_le
      rw [← hQ_rest] at hstep1
      have hQ_mem : Q ∈ 𝓟 := by
        dsimp only [𝓟]
        rw [canonicalIIDLawSet_def]
        exact trajMeasure_mem_canonicalLawSet (𝓟_seq := fun _ ↦ 𝓟₀) hμ₀_mem (fun k u ↦ hκ_mem k u)
      exact hstep1.trans (le_upperExpectation_of_mem hbdd_g hQ_mem)
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [ProbabilityTheory.upperExpectation_apply]
      refine csSup_le (h𝓟_ne.image _) ?_
      rintro _ ⟨P, hP, rfl⟩
      rw [mem_canonicalIIDLawSet_iff, mem_canonicalLawSet_iff] at hP
      obtain ⟨μ₀, hμ₀_prob, κ, hκ_markov, hμ₀_mem, hκ_mem, rfl⟩ := hP
      let Q := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ
      have : IsProbabilityMeasure Q := inferInstance
      let Qm := Q.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) m)
      have : IsProbabilityMeasure Qm :=
        (Measure.isProbabilityMeasure_map_iff
          (Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ ℝ) m).aemeasurable).mpr inferInstance
      let C_tot : ℝ := C_g + C_φ + 1
      have hC_tot_pos : 0 < C_tot := by positivity
      let η_tail : ℝ := ε / (4 * C_tot)
      have hη_tail_pos : 0 < η_tail := by positivity
      let boxSet : ℕ → Set (Π _ : Finset.Iic m, ℝ) := fun R ↦
        {x | ∀ i : Fin (m + 1), |rest_Iic x i| ≤ (R : ℝ)}
      have hbox_meas : ∀ R : ℕ, MeasurableSet (boxSet R) := fun R ↦ by
        have heq : boxSet R =
            ⋂ i : Fin (m + 1), {x : Π _ : Finset.Iic m, ℝ | |rest_Iic x i| ≤ (R : ℝ)} := by
          ext x; simp [boxSet]
        rw [heq]
        exact MeasurableSet.iInter fun i ↦
          measurableSet_le (continuous_norm.comp ((continuous_apply i).comp hcont_rest)).measurable
            measurable_const
      have hbox_mono : Monotone boxSet := by
        intro R₁ R₂ hR x hx i
        exact (hx i).trans (by exact_mod_cast hR)
      have hbox_iUnion : (⋃ R : ℕ, boxSet R) = Set.univ := by
        ext x
        simp only [boxSet, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        let R := Finset.univ.sup fun i : Fin (m + 1) ↦ ⌈|rest_Iic x i|⌉₊
        refine ⟨R, fun i ↦ (Nat.le_ceil _).trans ?_⟩
        exact_mod_cast Finset.le_sup (f := fun j : Fin (m + 1) ↦ ⌈|rest_Iic x j|⌉₊)
          (Finset.mem_univ i)
      have htend_box : Filter.Tendsto (fun R : ℕ ↦ Qm (boxSet R))
          Filter.atTop (𝓝 (Qm Set.univ)) := by
        rw [← hbox_iUnion]
        exact tendsto_measure_iUnion_atTop hbox_mono
      have hcompl_tend : Filter.Tendsto (fun R : ℕ ↦ Qm.real (boxSet R)ᶜ) Filter.atTop (𝓝 0) := by
        have h1 : (fun R : ℕ ↦ Qm.real (boxSet R)ᶜ) = fun R : ℕ ↦ 1 - (Qm (boxSet R)).toReal := by
          ext R
          have hsum := measureReal_add_measureReal_compl (hbox_meas R) (μ := Qm)
          rw [probReal_univ] at hsum
          rw [← Measure.real_def]
          linarith
        rw [h1]
        have h2 := (ENNReal.tendsto_toReal (measure_ne_top Qm Set.univ)).comp htend_box
        rw [measure_univ, ENNReal.toReal_one] at h2
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
      rw [Metric.tendsto_atTop] at hcompl_tend
      obtain ⟨R₀, hR₀⟩ := hcompl_tend η_tail hη_tail_pos
      let R : ℕ := max R₀ 1
      have hR_pos : 1 ≤ R := le_max_right R₀ 1
      have htail_le : Qm.real (boxSet R)ᶜ ≤ η_tail := by
        have hd := hR₀ R (le_max_left R₀ 1)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd
        exact hd.le
      let K_tot : ℝ := (K_g : ℝ) + (K_φ : ℝ) + 1
      have hK_tot_pos : 0 < K_tot := by positivity
      let δ : ℝ := ε / (4 * K_tot)
      have hδ_pos : 0 < δ := by positivity
      let M : ℕ := max 1 ⌈2 * (R : ℝ) / δ⌉₊
      have hM_pos : 1 ≤ M := le_max_left 1 _
      have hstep_le_δ : 2 * (R : ℝ) / (M : ℝ) ≤ δ := by
        have hM_ge_nat : ⌈2 * (R : ℝ) / δ⌉₊ ≤ M := le_max_right 1 _
        have hM_ge : 2 * (R : ℝ) / δ ≤ (M : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hM_ge_nat)
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))]
        rw [div_le_iff₀ hδ_pos] at hM_ge
        linarith
      let ι := Fin (m + 1) → Fin (M + 1)
      let B_cell : ι → Set (Π _ : Finset.Iic m, ℝ) :=
        fun α ↦ rest_Iic ⁻¹' cubeCell m R M α
      have hB_meas : ∀ α : ι, MeasurableSet (B_cell α) :=
        fun α ↦ (measurableSet_cubeCell m R M α).preimage hcont_rest.measurable
      have hB_disj : Pairwise (Disjoint on B_cell) := by
        intro α β hαβ
        rw [Function.onFun, Set.disjoint_left]
        intro x hxα hxβ
        exact Set.disjoint_left.mp (pairwiseDisjoint_cubeCell hR_pos hM_pos hαβ) hxα hxβ
      have hB_union : (⋃ α : ι, B_cell α) = boxSet R := by
        have h1 : (⋃ α : ι, rest_Iic ⁻¹' cubeCell m R M α) =
            rest_Iic ⁻¹' (⋃ α : ι, cubeCell m R M α) := (Set.preimage_iUnion).symm
        rw [h1, iUnion_cubeCell_eq hR_pos hM_pos]
        rfl
      let x_rep : ι → (Fin (m + 1) → ℝ) := fun α ↦
        if h : (cubeCell m R M α).Nonempty then h.some else 0
      have hx_rep_mem : ∀ α : ι, (cubeCell m R M α).Nonempty → x_rep α ∈ cubeCell m R M α := by
        intro α hne_c
        dsimp only [x_rep]
        simp only [hne_c, ↓reduceDIte]
        exact hne_c.some_mem
      have h_choice_ν : ∀ α : ι, ∃ ν ∈ 𝓟₀,
          g (x_rep α) ≤ (∫ y, φ (Fin.snoc (x_rep α) y) ∂ν) + ε / 4 := by
        intro α
        dsimp only [g]
        rw [ProbabilityTheory.upperExpectation_apply]
        obtain ⟨_, ⟨ν, hν, rfl⟩, hlt⟩ :=
          exists_lt_of_lt_csSup (hne.image _)
            (sub_lt_self (sSup ((fun ν : Measure ℝ ↦ ∫ y, φ (Fin.snoc (x_rep α) y) ∂ν) '' 𝓟₀))
              (by positivity : (0 : ℝ) < ε / 4))
        dsimp only at hlt
        exact ⟨ν, hν, by linarith⟩
      choose ν_cell hν_cell_mem hν_cell_ineq using h_choice_ν
      have hν_cell_prob : ∀ α : ι, IsProbabilityMeasure (ν_cell α) :=
        fun α ↦ hprob (ν_cell α) (hν_cell_mem α)
      let ν_def : Measure ℝ := hne.some
      have hν_def_mem : ν_def ∈ 𝓟₀ := hne.some_mem
      have hν_def_prob : IsProbabilityMeasure ν_def := hprob ν_def hν_def_mem
      let l_all : List ι := Finset.univ.toList
      have hl_nodup : l_all.Nodup := Finset.nodup_toList _
      have hl_disj : l_all.Pairwise (Disjoint on B_cell) :=
        hl_nodup.pairwise_of_forall_ne fun _ _ _ _ hne_ab ↦ hB_disj hne_ab
      let κ_step : ProbabilityTheory.Kernel (Π _ : Finset.Iic m, ℝ) ℝ :=
        listPiecewiseKernel l_all B_cell (fun α _ ↦ hB_meas α) ν_cell ν_def
      have hκ_step_markov : ProbabilityTheory.IsMarkovKernel κ_step :=
        listPiecewiseKernel_isMarkovKernel l_all B_cell (fun α _ ↦ hB_meas α)
          ν_cell (fun α _ ↦ hν_cell_prob α) ν_def
      have hκ_step_mem : ∀ u : Π _ : Finset.Iic m, ℝ, κ_step u ∈ 𝓟₀ :=
        listPiecewiseKernel_mem l_all B_cell (fun α _ ↦ hB_meas α) ν_cell ν_def
          hν_def_mem (fun α _ ↦ hν_cell_mem α)
      let κ' : (k : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic k, ℝ) ℝ :=
        fun k ↦ if hkm : k = m then hkm ▸ κ_step else κ k
      have hκ'_markov : ∀ k, ProbabilityTheory.IsMarkovKernel (κ' k) := by
        intro k
        dsimp only [κ']
        split_ifs with hkm
        · subst hkm; exact hκ_step_markov
        · exact hκ_markov k
      have hκ'_mem : ∀ (k : ℕ) (u : Π _ : Finset.Iic k, ℝ), κ' k u ∈ 𝓟₀ := by
        intro k u
        dsimp only [κ']
        split_ifs with hkm
        · subst hkm; exact hκ_step_mem u
        · exact hκ_mem k u
      let Q' := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ'
      have hQ'_mem : Q' ∈ 𝓟 := by
        dsimp only [𝓟, Q']
        rw [canonicalIIDLawSet_def]
        exact trajMeasure_mem_canonicalLawSet (𝓟_seq := fun _ ↦ 𝓟₀) hμ₀_mem (fun k u ↦ hκ'_mem k u)
      have hQ'_m_eq : Q'.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) m) = Qm := by
        have hpt_eq : ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ' 0 m =
            ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ 0 m := by
          induction m with
          | zero =>
            rw [ProbabilityTheory.Kernel.partialTraj_self,
              ProbabilityTheory.Kernel.partialTraj_self]
          | succ r ih =>
            have hlt_succ : ∀ (k : ℕ), k < r + 1 →
                ∀ (u : Π _ : Finset.Iic k, ℝ), κ' k u = κ k u := by
              intro k hk u
              dsimp only [κ']
              rw [dite_eq_right_iff.mpr fun h ↦ absurd h (by lia)]
            -- Build partialTraj 0 (r + 1) equality when κ' agrees with κ on indices < r + 1
            have hrec : ∀ l ≤ r + 1,
                ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ' 0 l =
                ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ 0 l := by
              intro l hl
              induction l with
              | zero =>
                rw [ProbabilityTheory.Kernel.partialTraj_self,
                  ProbabilityTheory.Kernel.partialTraj_self]
              | succ s ihs =>
                rw [ProbabilityTheory.Kernel.partialTraj_succ_eq_comp (Nat.zero_le s),
                  ProbabilityTheory.Kernel.partialTraj_succ_eq_comp (Nat.zero_le s),
                  ihs (by lia)]
                congr 1
                ext u S
                rw [ProbabilityTheory.Kernel.partialTraj_succ_self,
                  ProbabilityTheory.Kernel.partialTraj_succ_self]
                have hκs : κ' s = κ s := by
                  ext v T; rw [hlt_succ s (by lia) v]
                rw [hκs]
            exact hrec (r + 1) le_rfl
        dsimp only [Qm, Q', Q]
        rw [map_frestrictLe_trajMeasure_eq μ₀ κ' m, map_frestrictLe_trajMeasure_eq μ₀ κ m, hpt_eq]
      let f_full : (Π _ : Finset.Iic (m + 1), ℝ) →ᵇ ℝ :=
        (isBoundedLipToBCF hφ).compContinuous ⟨full_Iic, hcont_full⟩
      let f_rest : (Π _ : Finset.Iic m, ℝ) →ᵇ ℝ :=
        (isBoundedLipToBCF hg_lip).compContinuous ⟨rest_Iic, hcont_rest⟩
      have hκ'm_eq : κ' m = κ_step := by simp only [κ', ↓reduceDIte]
      have hQ'_full : ∫ ω, φ (fun i : Fin (m + 2) ↦ canonicalRV i.1 ω) ∂Q' =
          ∫ u, ∫ z, φ (Fin.snoc (rest_Iic u) z) ∂(κ_step u) ∂Qm := by
        have h1 : ∫ ω, φ (fun i : Fin (m + 2) ↦ canonicalRV i.1 ω) ∂Q' =
            ∫ y, f_full y ∂(Q'.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) (m + 1))) := by
          rw [integral_map
            (Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ ℝ) (m + 1)).aemeasurable
            f_full.continuous.aestronglyMeasurable]
          congr 1 with ω
          rw [BoundedContinuousFunction.compContinuous_apply, isBoundedLipToBCF_apply]
          congr 1; ext i; dsimp only [full_Iic]; rw [canonicalRV_apply]; rfl
        rw [h1, integral_map_frestrictLe_succ_trajMeasure μ₀ κ' m f_full, hQ'_m_eq, hκ'm_eq]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only [f_full]
        rw [BoundedContinuousFunction.compContinuous_apply, isBoundedLipToBCF_apply]
        dsimp only [ContinuousMap.coe_mk]
        rw [hfull_iicProd]
      have hQ_rest : ∫ ω, g (fun i : Fin (m + 1) ↦ canonicalRV i.1 ω) ∂Q =
          ∫ u, f_rest u ∂Qm := by
        rw [integral_map (Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ ℝ) m).aemeasurable
          f_rest.continuous.aestronglyMeasurable]
        congr 1 with ω
        rw [BoundedContinuousFunction.compContinuous_apply, isBoundedLipToBCF_apply]
        congr 1; ext i; dsimp only [rest_Iic]; rw [canonicalRV_apply]; rfl
      have hpt_u : ∀ u : Π _ : Finset.Iic m, ℝ,
          f_rest u - ∫ z, φ (Fin.snoc (rest_Iic u) z) ∂(κ_step u) ≤
            3 * ε / 4 + C_tot * (boxSet R)ᶜ.indicator 1 u := by
        intro u
        by_cases hu : u ∈ boxSet R
        · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hu), mul_zero, add_zero]
          have hu_union : u ∈ ⋃ α : ι, B_cell α := by rwa [hB_union]
          obtain ⟨α, huα⟩ := Set.mem_iUnion.mp hu_union
          have hκ_u : κ_step u = ν_cell α :=
            listPiecewiseKernel_apply_of_pairwiseDisjoint l_all B_cell (fun a _ ↦ hB_meas a)
              hl_disj ν_cell ν_def (Finset.mem_toList.mpr (Finset.mem_univ α)) huα
          rw [hκ_u]
          have hne_c : (cubeCell m R M α).Nonempty := ⟨rest_Iic u, huα⟩
          have hdist : dist (rest_Iic u) (x_rep α) ≤ δ :=
            (dist_le_of_mem_cubeCell hM_pos huα (hx_rep_mem α hne_c)).trans hstep_le_δ
          have hg_close : g (rest_Iic u) ≤ g (x_rep α) + ε / 4 := by
            have hd : |g (rest_Iic u) - g (x_rep α)| ≤ (K_g : ℝ) * dist (rest_Iic u) (x_rep α) := by
              rw [← Real.dist_eq]; exact hKg.dist_le_mul _ _
            have hKg_prod : (K_g : ℝ) * δ ≤ ε / 4 := by
              dsimp only [δ, K_tot]
              have : (K_g : ℝ) ≤ (K_g : ℝ) + (K_φ : ℝ) + 1 := by linarith [K_φ.coe_nonneg]
              calc (K_g : ℝ) * (ε / (4 * ((K_g : ℝ) + (K_φ : ℝ) + 1)))
                _ ≤ ((K_g : ℝ) + (K_φ : ℝ) + 1) *
                      (ε / (4 * ((K_g : ℝ) + (K_φ : ℝ) + 1))) :=
                    mul_le_mul_of_nonneg_right this (by positivity)
                _ = ε / 4 := by field_simp [show (K_g : ℝ) + (K_φ : ℝ) + 1 ≠ 0 by positivity]
            have h1 := (abs_le.mp hd).2
            have h2 : (K_g : ℝ) * dist (rest_Iic u) (x_rep α) ≤ (K_g : ℝ) * δ :=
              mul_le_mul_of_nonneg_left hdist K_g.coe_nonneg
            linarith
          have hφ_close : ∫ y, φ (Fin.snoc (x_rep α) y) ∂(ν_cell α) ≤
              (∫ y, φ (Fin.snoc (rest_Iic u) y) ∂(ν_cell α)) + ε / 4 := by
            have := hν_cell_prob α
            have hKφ_prod : (K_φ : ℝ) * δ ≤ ε / 4 := by
              dsimp only [δ, K_tot]
              have : (K_φ : ℝ) ≤ (K_g : ℝ) + (K_φ : ℝ) + 1 := by linarith [K_g.coe_nonneg]
              calc (K_φ : ℝ) * (ε / (4 * ((K_g : ℝ) + (K_φ : ℝ) + 1)))
                _ ≤ ((K_g : ℝ) + (K_φ : ℝ) + 1) *
                      (ε / (4 * ((K_g : ℝ) + (K_φ : ℝ) + 1))) :=
                    mul_le_mul_of_nonneg_right this (by positivity)
                _ = ε / 4 := by field_simp [show (K_g : ℝ) + (K_φ : ℝ) + 1 ≠ 0 by positivity]
            calc ∫ y, φ (Fin.snoc (x_rep α) y) ∂(ν_cell α)
              _ ≤ ∫ y, (φ (Fin.snoc (rest_Iic u) y) + ε / 4) ∂(ν_cell α) := by
                  refine integral_mono
                    ((isBoundedLipToBCF (isBoundedLip_snoc_right hφ (x_rep α))).integrable _)
                    (((isBoundedLipToBCF
                      (isBoundedLip_snoc_right hφ (rest_Iic u))).integrable _).add
                      (integrable_const _)) fun y ↦ ?_
                  have hd : |φ (Fin.snoc (x_rep α) y) - φ (Fin.snoc (rest_Iic u) y)| ≤
                      (K_φ : ℝ) * dist (x_rep α) (rest_Iic u) := by
                    calc |φ (Fin.snoc (x_rep α) y) - φ (Fin.snoc (rest_Iic u) y)|
                      _ = dist (φ (Fin.snoc (x_rep α) y)) (φ (Fin.snoc (rest_Iic u) y)) :=
                          (Real.dist_eq _ _).symm
                      _ ≤ (K_φ : ℝ) * dist (Fin.snoc (x_rep α) y : Fin (m + 2) → ℝ)
                            (Fin.snoc (rest_Iic u) y : Fin (m + 2) → ℝ) := hKφ.dist_le_mul _ _
                      _ ≤ (K_φ : ℝ) * dist (x_rep α) (rest_Iic u) := by
                          refine mul_le_mul_of_nonneg_left ?_ K_φ.coe_nonneg
                          rw [dist_pi_le_iff dist_nonneg]
                          intro i
                          refine Fin.lastCases ?_ ?_ i
                          · simp
                          · intro j
                            simp only [Fin.snoc_castSucc]
                            exact dist_le_pi_dist _ _ j
                  rw [dist_comm] at hd
                  have h1 := (abs_le.mp hd).2
                  have h2 : (K_φ : ℝ) * dist (rest_Iic u) (x_rep α) ≤ (K_φ : ℝ) * δ :=
                    mul_le_mul_of_nonneg_left hdist K_φ.coe_nonneg
                  linarith
              _ = (∫ y, φ (Fin.snoc (rest_Iic u) y) ∂(ν_cell α)) + ε / 4 := by
                  have hint_u : Integrable (fun y : ℝ ↦ φ (Fin.snoc (rest_Iic u) y)) (ν_cell α) :=
                    (isBoundedLipToBCF (isBoundedLip_snoc_right hφ (rest_Iic u))).integrable _
                  rw [integral_add hint_u (integrable_const _), integral_const]
                  simp [probReal_univ]
          have hcell_u := hν_cell_ineq α
          change g (rest_Iic u) - ∫ z, φ (Fin.snoc (rest_Iic u) z) ∂(ν_cell α) ≤ 3 * ε / 4
          linarith
        · rw [Set.indicator_of_mem (Set.mem_compl hu), Pi.one_apply, mul_one]
          have := hprob (κ_step u) (hκ_step_mem u)
          have h1 : f_rest u ≤ C_g := (abs_le.mp (hCg (rest_Iic u))).2
          have h2 : -C_φ ≤ ∫ z, φ (Fin.snoc (rest_Iic u) z) ∂(κ_step u) := by
            calc -C_φ = ∫ _ : ℝ, (-C_φ) ∂(κ_step u) := by simp [probReal_univ]
              _ ≤ ∫ z, φ (Fin.snoc (rest_Iic u) z) ∂(κ_step u) :=
                  integral_mono (integrable_const _)
                    ((isBoundedLipToBCF (isBoundedLip_snoc_right hφ (rest_Iic u))).integrable _)
                    fun z ↦ (abs_le.mp (hCφ _)).1
          dsimp only [C_tot]
          linarith
      have hint_step_outer : Integrable (fun u : Π _ : Finset.Iic m, ℝ ↦
          ∫ z, φ (Fin.snoc (rest_Iic u) z) ∂(κ_step u)) Qm := by
        have hstr : StronglyMeasurable (fun u : Π _ : Finset.Iic m, ℝ ↦
            ∫ z, φ (Fin.snoc (rest_Iic u) z) ∂(κ_step u)) := by
          have heq_f : (fun p : (Π _ : Finset.Iic m, ℝ) × ℝ ↦
              φ (Fin.snoc (rest_Iic p.1) p.2)) =
              fun p ↦ f_full (IicProdIoc (X := fun _ : ℕ ↦ ℝ) m (m + 1)
                (p.1, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) m p.2)) := by
            ext p
            rw [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
              isBoundedLipToBCF_apply, hfull_iicProd]
          have hcont2 : Continuous (fun p : (Π _ : Finset.Iic m, ℝ) × ℝ ↦
              φ (Fin.snoc (rest_Iic p.1) p.2)) := by
            rw [heq_f]
            exact f_full.continuous.comp (hcont_iicProd.comp
              (continuous_fst.prodMk (hcont_piSing.comp continuous_snd)))
          exact hcont2.stronglyMeasurable.integral_kernel_prod_right
        refine Integrable.of_bound hstr.aestronglyMeasurable C_φ
          (Filter.Eventually.of_forall fun u ↦ ?_)
        have := hprob (κ_step u) (hκ_step_mem u)
        rw [Real.norm_eq_abs, abs_le]
        refine ⟨?_, ?_⟩
        · calc -C_φ = ∫ _ : ℝ, (-C_φ) ∂(κ_step u) := by simp [probReal_univ]
            _ ≤ ∫ z, φ (Fin.snoc (rest_Iic u) z) ∂(κ_step u) :=
                integral_mono (integrable_const _)
                  ((isBoundedLipToBCF (isBoundedLip_snoc_right hφ (rest_Iic u))).integrable _)
                  fun z ↦ (abs_le.mp (hCφ _)).1
        · calc ∫ z, φ (Fin.snoc (rest_Iic u) z) ∂(κ_step u)
            _ ≤ ∫ _ : ℝ, C_φ ∂(κ_step u) :=
                integral_mono
                  ((isBoundedLipToBCF (isBoundedLip_snoc_right hφ (rest_Iic u))).integrable _)
                  (integrable_const _) fun z ↦ (abs_le.mp (hCφ _)).2
            _ = C_φ := by simp [probReal_univ]
      have hdiff_int : ∫ ω, g (fun i : Fin (m + 1) ↦ canonicalRV i.1 ω) ∂Q -
          ∫ ω, φ (fun i : Fin (m + 2) ↦ canonicalRV i.1 ω) ∂Q' ≤ ε := by
        rw [hQ_rest, hQ'_full]
        calc ∫ u, f_rest u ∂Qm - ∫ u, ∫ z, φ (Fin.snoc (rest_Iic u) z) ∂(κ_step u) ∂Qm
          _ = ∫ u, (f_rest u - ∫ z, φ (Fin.snoc (rest_Iic u) z) ∂(κ_step u)) ∂Qm :=
              (integral_sub (f_rest.integrable _) hint_step_outer).symm
          _ ≤ ∫ u, (3 * ε / 4 + C_tot * (boxSet R)ᶜ.indicator 1 u) ∂Qm :=
              integral_mono ((f_rest.integrable _).sub hint_step_outer)
                ((integrable_const _).add
                  (((integrable_const (1 : ℝ)).indicator (hbox_meas R).compl).const_mul C_tot))
                hpt_u
          _ = 3 * ε / 4 + C_tot * Qm.real (boxSet R)ᶜ := by
              have hint_ind : Integrable
                  (fun u : Π _ : Finset.Iic m, ℝ ↦
                    C_tot * (boxSet R)ᶜ.indicator (1 : (Π _ : Finset.Iic m, ℝ) → ℝ) u) Qm :=
                ((integrable_const (1 : ℝ)).indicator (hbox_meas R).compl).const_mul C_tot
              rw [integral_add (integrable_const _) hint_ind,
                integral_const, integral_const_mul, integral_indicator_one (hbox_meas R).compl]
              simp [probReal_univ]
          _ ≤ 3 * ε / 4 + C_tot * (ε / (4 * C_tot)) :=
              add_le_add_right (mul_le_mul_of_nonneg_left htail_le hC_tot_pos.le) _
          _ = 3 * ε / 4 + ε / 4 := by
              congr 1
              field_simp [hC_tot_pos.ne']
          _ = ε := by ring
      have h_le_eps : ∫ ω, g (fun i : Fin (m + 1) ↦ canonicalRV i.1 ω) ∂Q ≤
          ε + ∫ ω, φ (fun i : Fin (m + 2) ↦ canonicalRV i.1 ω) ∂Q' :=
        sub_le_iff_le_add.mp hdiff_int
      have h_sup := le_upperExpectation_of_mem hbdd_φ hQ'_mem
      linarith

end CanonicalReductionHelpers

/-! ### 2. Canonical Reduction (`Proposition 4.4`) -/

section CanonicalReductionSection

/-- **Proposition 4.4**:
Let `{X_i}_{i ∈ ℕ}` be an i.i.d. sequence on `(Ω, ℋ, 𝔼)` whose marginal sublinear distribution is
represented by a nonempty family `𝓟₀ : Set (Measure ℝ)` of Borel probability measures (`(4.1)`).
Then for every `n : ℕ` and `φ ∈ C_{b,Lip}(ℝⁿ)`,
`𝔼[φ(X₀, …, X_{n-1})] = 𝔼^𝓟[φ(Y₀, …, Y_{n-1})]` under `𝓟 = canonicalIIDLawSet 𝓟₀`. -/
theorem iid_sublinear_eq_canonical_upperExpectation
    {Ω : Type*} {S : SublinearExpectationSpace Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, X i ∈ S.vars) (hiid : IsIIDSeq S X)
    {𝓟₀ : Set (Measure ℝ)} (hne : 𝓟₀.Nonempty)
    (hprob : ∀ ν ∈ 𝓟₀, IsProbabilityMeasure ν)
    (hrep : ∀ φ : ℝ → ℝ, IsBoundedLip φ →
      S.exp (φ ∘ X 0) = ProbabilityTheory.upperExpectation 𝓟₀ φ)
    (n : ℕ) {φ : (Fin n → ℝ) → ℝ} (hφ : IsBoundedLip φ) :
    S.exp (fun ω ↦ φ (fun i : Fin n ↦ X i.1 ω)) =
      ProbabilityTheory.upperExpectation (canonicalIIDLawSet 𝓟₀)
        (fun ω ↦ φ (fun i : Fin n ↦ canonicalRV i.1 ω)) := by
  let 𝓟 := canonicalIIDLawSet 𝓟₀
  have h𝓟_ne : 𝓟.Nonempty := nonempty_canonicalIIDLawSet hne hprob
  have h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P :=
    fun _ hP ↦ isProbabilityMeasure_of_mem_canonicalIIDLawSet hP
  induction n with
  | zero =>
    have hconst_X : (fun ω : Ω ↦ φ (fun i : Fin 0 ↦ X i.1 ω)) = fun _ ↦ φ Fin.elim0 := by
      ext ω; congr 1; ext i; exact Fin.elim0 i
    have hconst_Y : (fun ω : CanonicalSpace ↦ φ (fun i : Fin 0 ↦ canonicalRV i.1 ω)) =
        fun _ ↦ φ Fin.elim0 := by
      ext ω; congr 1; ext i; exact Fin.elim0 i
    rw [hconst_X, hconst_Y, S.const_preserving, ProbabilityTheory.upperExpectation_apply]
    apply le_antisymm
    · obtain ⟨P₀, hP₀⟩ := h𝓟_ne
      have := h𝓟_prob P₀ hP₀
      have hbdd : BddAbove ((fun P : Measure CanonicalSpace ↦
          ∫ _ : CanonicalSpace, φ Fin.elim0 ∂P) '' 𝓟) := by
        refine ⟨|φ Fin.elim0|, ?_⟩
        rintro _ ⟨P, hP, rfl⟩
        have := h𝓟_prob P hP
        simp [probReal_univ, le_abs_self]
      refine le_csSup_of_le hbdd ⟨P₀, hP₀, rfl⟩ ?_
      simp [probReal_univ]
    · refine csSup_le (h𝓟_ne.image _) ?_
      rintro _ ⟨P, hP, rfl⟩
      have := h𝓟_prob P hP
      simp [probReal_univ]
  | succ k ih =>
    cases k with
    | zero =>
      let φ₁ : ℝ → ℝ := fun y ↦ φ (Fin.snoc Fin.elim0 y)
      have hφ₁ : IsBoundedLip φ₁ := isBoundedLip_snoc_right hφ Fin.elim0
      have hX_eq : (fun ω : Ω ↦ φ (fun i : Fin 1 ↦ X i.1 ω)) = φ₁ ∘ X 0 := by
        ext ω; dsimp only [Function.comp, φ₁]; congr 1; ext i; fin_cases i; rfl
      rw [hX_eq, hrep φ₁ hφ₁, upperExpectation_canonicalIIDLawSet_snoc hne hprob 0 hφ]
      have h0_eq : (fun ω : CanonicalSpace ↦
          ProbabilityTheory.upperExpectation 𝓟₀ (fun y ↦ φ (Fin.snoc
            (fun i : Fin 0 ↦ canonicalRV i.1 ω) y))) =
          fun _ ↦ ProbabilityTheory.upperExpectation 𝓟₀ φ₁ := by
        ext ω; congr 1
      rw [h0_eq]
      change ProbabilityTheory.upperExpectation 𝓟₀ φ₁ =
        ProbabilityTheory.upperExpectation 𝓟 (fun _ ↦ ProbabilityTheory.upperExpectation 𝓟₀ φ₁)
      conv_rhs => rw [ProbabilityTheory.upperExpectation_apply]
      apply le_antisymm
      · obtain ⟨P₀, hP₀⟩ := h𝓟_ne
        have := h𝓟_prob P₀ hP₀
        have hbdd : BddAbove ((fun P : Measure CanonicalSpace ↦
            ∫ _ : CanonicalSpace, ProbabilityTheory.upperExpectation 𝓟₀ φ₁ ∂P) '' 𝓟) := by
          refine ⟨|ProbabilityTheory.upperExpectation 𝓟₀ φ₁|, ?_⟩
          rintro _ ⟨P, hP, rfl⟩
          have := h𝓟_prob P hP
          simp [probReal_univ, le_abs_self]
        refine le_csSup_of_le hbdd ⟨P₀, hP₀, rfl⟩ ?_
        simp [probReal_univ]
      · refine csSup_le (h𝓟_ne.image _) ?_
        rintro _ ⟨P, hP, rfl⟩
        have := h𝓟_prob P hP
        simp [probReal_univ]
    | succ m =>
      let g : (Fin (m + 1) → ℝ) → ℝ := fun x ↦
        S.exp (fun ω' ↦ φ (Fin.snoc x (X (m + 1) ω')))
      have hg_lip : IsBoundedLip g := hφ.exp_snoc S (hX (m + 1))
      have hg_eq : g = fun x : Fin (m + 1) → ℝ ↦
          ProbabilityTheory.upperExpectation 𝓟₀ (fun y ↦ φ (Fin.snoc x y)) := by
        ext x
        have hslice_eq : (fun ω' : Ω ↦ φ (Fin.snoc x (X (m + 1) ω'))) =
            (fun y : ℝ ↦ φ (Fin.snoc x y)) ∘ X (m + 1) := rfl
        have hid : IsIdenticallyDistributed S (X (m + 1)) (X 0) :=
          (isIIDSeq_iff.mp hiid).2 (m + 1)
        dsimp only [g]
        rw [hslice_eq, isIdenticallyDistributed_iff.mp hid _ (isBoundedLip_snoc_right hφ x),
          hrep _ (isBoundedLip_snoc_right hφ x)]
      rw [isIndepNext_iff.mp (isIndepSeq_iff.mp (isIIDSeq_iff.mp hiid).1 m) φ hφ, ih hg_lip, hg_eq,
        ← upperExpectation_canonicalIIDLawSet_snoc hne hprob (m + 1) hφ]

end CanonicalReductionSection

/-! ### 3. Peng's LLN on Sublinear Expectation Spaces (`Theorem 4.6`) -/

section SublinearLLNSection

private lemma isBoundedLip_comp_sum_div {n : ℕ} {φ : ℝ → ℝ} (hφ : IsBoundedLip φ) :
    IsBoundedLip (fun x : Fin n → ℝ ↦ φ ((∑ i : Fin n, x i) / (n : ℝ))) := by
  obtain ⟨C, _, hC⟩ := hφ.bdd_nonneg
  obtain ⟨K, hK⟩ := (isBoundedLip_iff.mp hφ).2
  refine isBoundedLip_iff.mpr ⟨⟨C, fun x ↦ hC _⟩, ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩⟩
  calc dist (φ ((∑ i : Fin n, x i) / (n : ℝ))) (φ ((∑ i : Fin n, y i) / (n : ℝ)))
    _ ≤ (K : ℝ) * dist ((∑ i : Fin n, x i) / (n : ℝ)) ((∑ i : Fin n, y i) / (n : ℝ)) :=
        hK.dist_le_mul _ _
    _ ≤ (K : ℝ) * dist x y := by
        refine mul_le_mul_of_nonneg_left ?_ K.coe_nonneg
        cases n with
        | zero => simp
        | succ m =>
          have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast, div_le_iff₀ hn_pos]
          calc |∑ i : Fin (m + 1), x i - ∑ i : Fin (m + 1), y i|
            _ = |∑ i : Fin (m + 1), (x i - y i)| := by rw [Finset.sum_sub_distrib]
            _ ≤ ∑ i : Fin (m + 1), |x i - y i| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ : Fin (m + 1), dist x y :=
                Finset.sum_le_sum fun i _ ↦ by simpa [Real.dist_eq] using dist_le_pi_dist x y i
            _ = dist x y * ((m + 1 : ℕ) : ℝ) := by simp [mul_comm]

private lemma exp_comp_sum_div_eq_canonical_of_isBoundedLip
    {Ω : Type*} {S : SublinearExpectationSpace Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, X i ∈ S.vars) (hiid : IsIIDSeq S X)
    {𝓟₀ : Set (Measure ℝ)} (hne : 𝓟₀.Nonempty)
    (hprob : ∀ ν ∈ 𝓟₀, IsProbabilityMeasure ν)
    (hrep : ∀ φ : ℝ → ℝ, IsBoundedLip φ →
      S.exp (φ ∘ X 0) = ProbabilityTheory.upperExpectation 𝓟₀ φ)
    {φ : ℝ → ℝ} (hφ : IsBoundedLip φ) (n : ℕ) :
    S.exp (fun ω ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))) =
      ProbabilityTheory.upperExpectation (canonicalIIDLawSet 𝓟₀)
        (fun ω ↦ φ (canonicalPartialSum n ω / (n : ℝ))) := by
  let Φ : (Fin n → ℝ) → ℝ := fun x ↦ φ ((∑ i : Fin n, x i) / (n : ℝ))
  have hΦ : IsBoundedLip Φ := isBoundedLip_comp_sum_div hφ
  have hsum_X : (fun ω : Ω ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))) =
      fun ω ↦ Φ (fun i : Fin n ↦ X i.1 ω) := by
    ext ω; dsimp only [Φ]; rw [← Fin.sum_univ_eq_sum_range]
  have hsum_Y : (fun ω : CanonicalSpace ↦ φ (canonicalPartialSum n ω / (n : ℝ))) =
      fun ω ↦ Φ (fun i : Fin n ↦ canonicalRV i.1 ω) := by
    ext ω; dsimp only [Φ]; rw [canonicalPartialSum_def]; simp_rw [canonicalRV_apply]
    rw [Fin.sum_univ_eq_sum_range]
  rw [hsum_X, iid_sublinear_eq_canonical_upperExpectation hX hiid hne hprob hrep n hΦ, hsum_Y]

/-- **Theorem 4.6 (eq. `(4.3)`, `C_{b,Lip}(ℝ)` form)**:
Let `{X_i}_{i ∈ ℕ}` be an i.i.d. sequence on `(Ω, ℋ, 𝔼)`, and let `μ_lo ≤ μ_hi`. Then
`∀ φ ∈ C_{b,Lip}(ℝ), 𝔼[φ(S_n / n)] → max_{μ_lo ≤ μ ≤ μ_hi} φ(μ)` as `n → ∞` if and only if:
1. `𝔼[ψ_n(X₀)] → 0` as `n → ∞`;
2. `𝔼[(-n ∨ X₀) ∧ n] → μ_hi` as `n → ∞`;
3. `-𝔼[(-n ∨ -X₀) ∧ n] → μ_lo` as `n → ∞`. -/
theorem tendsto_exp_comp_sum_div_iff
    {Ω : Type*} {S : SublinearExpectationSpace Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, X i ∈ S.vars) (hiid : IsIIDSeq S X)
    {μ_lo μ_hi : ℝ} (hμ : μ_lo ≤ μ_hi) :
    (∀ φ : ℝ → ℝ, IsBoundedLip φ →
      Filter.Tendsto (fun n : ℕ ↦
          S.exp (fun ω ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))))
        Filter.atTop (𝓝 (sSup (φ '' Set.Icc μ_lo μ_hi)))) ↔
    (Filter.Tendsto (fun n : ℕ ↦ S.exp (psiCutoff n ∘ X 0)) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun n : ℕ ↦ S.exp (truncRV n ∘ X 0)) Filter.atTop (𝓝 μ_hi) ∧
      Filter.Tendsto (fun n : ℕ ↦ -S.exp (truncRV n ∘ fun ω ↦ -X 0 ω))
        Filter.atTop (𝓝 μ_lo)) := by
  obtain ⟨𝓟₀, ⟨hne, hconv, hprob, hcomp, hrep⟩, _⟩ :=
    exists_weaklyCompact_convex_credal_rep (hX 0)
  let 𝓟 := canonicalIIDLawSet 𝓟₀
  have h_red : ∀ (φ : ℝ → ℝ) (hφ : IsBoundedLip φ) (n : ℕ),
      S.exp (fun ω ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))) =
      ProbabilityTheory.upperExpectation 𝓟
        (fun ω ↦ φ (canonicalPartialSum n ω / (n : ℝ))) :=
    fun _ hφ n ↦ exp_comp_sum_div_eq_canonical_of_isBoundedLip hX hiid hne hprob hrep hφ n
  have h_up_eq : ∀ n : ℕ, S.exp (truncRV n ∘ X 0) = upperTruncMean 𝓟 n := by
    intro n
    rw [hrep (truncRV n) (truncRV_isBoundedLip n), upperTruncMean_apply]
    exact (upperExpectation_canonicalIIDLawSet_comp_canonicalRV hne hprob (truncRVBCF n) 0).symm
  have h_low_eq : ∀ n : ℕ,
      -S.exp (truncRV n ∘ fun ω ↦ -X 0 ω) = lowerTruncMean 𝓟 n := by
    intro n
    let ψ_neg : ℝ → ℝ := fun x ↦ truncRV n (-x)
    have hψ_neg : IsBoundedLip ψ_neg := by
      have h1 : ψ_neg = fun x ↦ -truncRV n x := funext (truncRV_neg n)
      rw [h1]; exact (truncRV_isBoundedLip n).neg
    have hcomp_eq : (truncRV n ∘ fun ω ↦ -X 0 ω) = ψ_neg ∘ X 0 := rfl
    rw [hcomp_eq, hrep ψ_neg hψ_neg, lowerTruncMean_apply]
    congr 1
    let ψ_bcf : ℝ →ᵇ ℝ := (truncRVBCF n).compContinuous ⟨Neg.neg, continuous_neg⟩
    exact (upperExpectation_canonicalIIDLawSet_comp_canonicalRV hne hprob ψ_bcf 0).symm
  have h_tail_iff :
      Filter.Tendsto (fun n : ℕ ↦ S.exp (psiCutoff n ∘ X 0)) Filter.atTop (𝓝 0) ↔
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) *
        ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) ≤ |canonicalRV 0 ω|})
        Filter.atTop (𝓝 0) := by
    have hexp_psi : ∀ n : ℕ, S.exp (psiCutoff n ∘ X 0) =
        ProbabilityTheory.upperExpectation 𝓟₀ (psiCutoff n) :=
      fun n ↦ hrep (psiCutoff n) (psiCutoff_isBoundedLip n)
    simp_rw [hexp_psi]
    have hE_ge : ∀ n : ℕ, MeasurableSet {x : ℝ | (n : ℝ) ≤ |x|} :=
      fun n ↦ measurableSet_le measurable_const measurable_norm
    have hcap_eq : ∀ n : ℕ,
        ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) ≤ |canonicalRV 0 ω|} =
          ProbabilityTheory.upperProb 𝓟₀ {x : ℝ | (n : ℝ) ≤ |x|} :=
      fun n ↦ upperProb_canonicalIIDLawSet_canonicalRV_mem hne hprob (hE_ge n) 0
    simp_rw [hcap_eq]
    have h_sand : ∀ n : ℕ, 1 ≤ n →
        (n : ℝ) * ProbabilityTheory.upperProb 𝓟₀ {x : ℝ | (n : ℝ) ≤ |x|} ≤
          ProbabilityTheory.upperExpectation 𝓟₀ (psiCutoff n) ∧
        ProbabilityTheory.upperExpectation 𝓟₀ (psiCutoff n) ≤
          (n : ℝ) * ProbabilityTheory.upperProb 𝓟₀ {x : ℝ | (n : ℝ) - 1 ≤ |x|} := by
      intro n hn
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      let hpsi_bcf := isBoundedLipToBCF (psiCutoff_isBoundedLip n)
      have hmul_sSup : ∀ (s : Set ℝ), s.Nonempty → BddAbove s →
          (n : ℝ) * sSup s = sSup ((fun y : ℝ ↦ (n : ℝ) * y) '' s) := fun s hs_ne hs_bdd ↦ by
        apply le_antisymm
        · rw [← le_div_iff₀' hn_pos]
          refine csSup_le hs_ne fun y hy ↦ (le_div_iff₀' hn_pos).mpr ?_
          obtain ⟨M, hM⟩ := hs_bdd
          exact le_csSup ⟨(n : ℝ) * M, by
            rintro _ ⟨z, hz, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hz) hn0⟩ ⟨y, hy, rfl⟩
        · refine csSup_le (hs_ne.image _) ?_
          rintro _ ⟨y, hy, rfl⟩; exact mul_le_mul_of_nonneg_left (le_csSup hs_bdd hy) hn0
      have hbdd_prob : ∀ (E : Set ℝ), BddAbove ((fun μ : Measure ℝ ↦ μ.real E) '' 𝓟₀) :=
        fun _ ↦ ⟨1, by
          rintro _ ⟨μ, hμ_m, rfl⟩; have := hprob μ hμ_m
          exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
      refine ⟨?_, ?_⟩
      · rw [ProbabilityTheory.upperProb_apply, ProbabilityTheory.upperExpectation_apply,
          hmul_sSup _ (hne.image _) (hbdd_prob _)]
        refine csSup_le ((hne.image _).image _) ?_
        rintro _ ⟨_, ⟨ν, hν, rfl⟩, rfl⟩
        have := hprob ν hν
        have hbdd_psi : BddAbove ((fun μ : Measure ℝ ↦ ∫ x, psiCutoff n x ∂μ) '' 𝓟₀) :=
          ⟨(n : ℝ), by
            rintro _ ⟨μ, hμ_m, rfl⟩; have := hprob μ hμ_m
            have hle : ∀ x : ℝ, psiCutoff n x ≤ (n : ℝ) := fun x ↦ by
              rw [psiCutoff_apply]; exact max_le hn0 (min_le_left _ _)
            exact (integral_mono (hpsi_bcf.integrable μ) (integrable_const (n : ℝ)) hle).trans_eq
              (by simp [probReal_univ])⟩
        calc (n : ℝ) * ν.real {x : ℝ | (n : ℝ) ≤ |x|}
          _ = ∫ x, (n : ℝ) * {z : ℝ | (n : ℝ) ≤ |z|}.indicator (1 : ℝ → ℝ) x ∂ν := by
              rw [integral_const_mul, integral_indicator_one (hE_ge n)]
          _ ≤ ∫ x, psiCutoff n x ∂ν :=
              integral_mono (((integrable_const (1 : ℝ)).indicator (hE_ge n)).const_mul _)
                (hpsi_bcf.integrable ν) fun x ↦ (indicator_le_psiCutoff_le_indicator hn x).1
          _ ≤ sSup ((fun μ : Measure ℝ ↦ ∫ x, psiCutoff n x ∂μ) '' 𝓟₀) :=
              le_csSup hbdd_psi ⟨ν, hν, rfl⟩
      · rw [ProbabilityTheory.upperExpectation_apply, ProbabilityTheory.upperProb_apply,
          hmul_sSup _ (hne.image _) (hbdd_prob _)]
        refine csSup_le (hne.image _) ?_
        rintro _ ⟨ν, hν, rfl⟩
        have := hprob ν hν
        have hset_sub : {z : ℝ | (n : ℝ) - 1 ≤ |z|} = {z : ℝ | ((n - 1 : ℕ) : ℝ) ≤ |z|} := by
          simp [Nat.cast_sub hn]
        have hbdd_cap : BddAbove ((fun y : ℝ ↦ (n : ℝ) * y) '' ((fun μ : Measure ℝ ↦
              μ.real {x : ℝ | (n : ℝ) - 1 ≤ |x|}) '' 𝓟₀)) :=
          ⟨(n : ℝ), by
            rintro _ ⟨_, ⟨μ, hμ_m, rfl⟩, rfl⟩; have := hprob μ hμ_m
            have hle1 : μ.real {x : ℝ | (n : ℝ) - 1 ≤ |x|} ≤ 1 :=
              (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
            nlinarith⟩
        calc ∫ x, psiCutoff n x ∂ν
          _ ≤ ∫ x, (n : ℝ) * {z : ℝ | (n : ℝ) - 1 ≤ |z|}.indicator (1 : ℝ → ℝ) x ∂ν :=
              integral_mono (hpsi_bcf.integrable ν)
                (by rw [hset_sub]; exact ((integrable_const (1 : ℝ)).indicator
                  (hE_ge (n - 1))).const_mul _)
                fun x ↦ (indicator_le_psiCutoff_le_indicator hn x).2
          _ = (n : ℝ) * ν.real {x : ℝ | (n : ℝ) - 1 ≤ |x|} := by
              rw [hset_sub, integral_const_mul, integral_indicator_one (hE_ge (n - 1))]
          _ ≤ sSup ((fun y : ℝ ↦ (n : ℝ) * y) '' ((fun μ : Measure ℝ ↦
                μ.real {x : ℝ | (n : ℝ) - 1 ≤ |x|}) '' 𝓟₀)) :=
              le_csSup hbdd_cap ⟨ν.real {x : ℝ | (n : ℝ) - 1 ≤ |x|}, ⟨ν, hν, rfl⟩, rfl⟩
    constructor
    · intro hpsi_lim
      refine squeeze_zero_norm' ?_ hpsi_lim
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnonneg : 0 ≤ (n : ℝ) * ProbabilityTheory.upperProb 𝓟₀ {x : ℝ | (n : ℝ) ≤ |x|} :=
        mul_nonneg (Nat.cast_nonneg n) (upperProb_nonneg hne hprob _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]; exact (h_sand n hn).1
    · intro hcap_lim
      have hshift : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) * (((n - 1 : ℕ) : ℝ) *
            ProbabilityTheory.upperProb 𝓟₀ {x : ℝ | ((n - 1 : ℕ) : ℝ) ≤ |x|}))
          Filter.atTop (𝓝 0) := by
        simpa using (hcap_lim.comp (Filter.tendsto_sub_atTop_nat 1)).const_mul (2 : ℝ)
      refine squeeze_zero_norm' ?_ hshift
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hnonneg : 0 ≤ ProbabilityTheory.upperExpectation 𝓟₀ (psiCutoff n) :=
        le_trans (mul_nonneg (Nat.cast_nonneg n) (upperProb_nonneg hne hprob _))
          (h_sand n (by omega)).1
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
      have hn_le_2 : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show n ≤ 2 * (n - 1) by omega)
      calc ProbabilityTheory.upperExpectation 𝓟₀ (psiCutoff n)
        _ ≤ (n : ℝ) * ProbabilityTheory.upperProb 𝓟₀ {x : ℝ | (n : ℝ) - 1 ≤ |x|} :=
            (h_sand n (by omega)).2
        _ = (n : ℝ) * ProbabilityTheory.upperProb 𝓟₀ {x : ℝ | ((n - 1 : ℕ) : ℝ) ≤ |x|} := by
            rw [hn_cast]
        _ ≤ (2 * ((n - 1 : ℕ) : ℝ)) *
              ProbabilityTheory.upperProb 𝓟₀ {x : ℝ | ((n - 1 : ℕ) : ℝ) ≤ |x|} :=
            mul_le_mul_of_nonneg_right hn_le_2 (upperProb_nonneg hne hprob _)
        _ = (2 : ℝ) * (((n - 1 : ℕ) : ℝ) *
              ProbabilityTheory.upperProb 𝓟₀ {x : ℝ | ((n - 1 : ℕ) : ℝ) ≤ |x|}) := by ring
  have h_can_iff :=
    tendsto_upperExpectation_canonicalPartialSum_div_iff_boundedLip hne hprob hconv hcomp hμ
  simp_rw [h_up_eq, h_low_eq]
  rw [h_tail_iff, ← h_can_iff]
  refine ⟨fun hS_lim φ hφ ↦ ?_, fun hcan_lim φ hφ ↦ ?_⟩
  · have h_eq_fn : (fun n : ℕ ↦
        ProbabilityTheory.upperExpectation 𝓟 (fun ω ↦ φ (canonicalPartialSum n ω / (n : ℝ)))) =
        fun n : ℕ ↦ S.exp (fun ω ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))) :=
      funext fun n ↦ (h_red φ hφ n).symm
    rw [h_eq_fn]; exact hS_lim φ hφ
  · simp_rw [h_red φ hφ]; exact hcan_lim φ hφ

/-- **Theorem 4.6 (eq. `(4.3)`, literal `C_b(ℝ)` form)**:
Let `{X_i}_{i ∈ ℕ}` be an i.i.d. sequence on `(Ω, ℋ, 𝔼)` such that `φ(S_n / n) ∈ ℋ` for all
`φ ∈ C_b(ℝ)` and `n : ℕ` (ensuring `𝔼[φ(S_n / n)]` is well-defined on `ℋ`), and let `μ_lo ≤ μ_hi`.
Then `∀ φ : ℝ →ᵇ ℝ, 𝔼[φ(S_n / n)] → max_{μ_lo ≤ μ ≤ μ_hi} φ(μ)` as `n → ∞` if and only if
conditions `(i)`–`(iii)` hold. -/
theorem tendsto_exp_comp_sum_div_iff_boundedContinuous
    {Ω : Type*} {S : SublinearExpectationSpace Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, X i ∈ S.vars) (hiid : IsIIDSeq S X)
    (hCb : ∀ (φ : ℝ →ᵇ ℝ) (n : ℕ),
      (fun ω ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))) ∈ S.vars)
    {μ_lo μ_hi : ℝ} (hμ : μ_lo ≤ μ_hi) :
    (∀ φ : ℝ →ᵇ ℝ,
      Filter.Tendsto (fun n : ℕ ↦
          S.exp (fun ω ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))))
        Filter.atTop (𝓝 (sSup ((⇑φ) '' Set.Icc μ_lo μ_hi)))) ↔
    (Filter.Tendsto (fun n : ℕ ↦ S.exp (psiCutoff n ∘ X 0)) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun n : ℕ ↦ S.exp (truncRV n ∘ X 0)) Filter.atTop (𝓝 μ_hi) ∧
      Filter.Tendsto (fun n : ℕ ↦ -S.exp (truncRV n ∘ fun ω ↦ -X 0 ω))
        Filter.atTop (𝓝 μ_lo)) := by
  constructor
  · intro hCb_lim
    exact (tendsto_exp_comp_sum_div_iff hX hiid hμ).mp fun φ hφ ↦ by
      have hcoe : (⇑(isBoundedLipToBCF hφ) : ℝ → ℝ) = φ := funext (isBoundedLipToBCF_apply hφ)
      simpa [hcoe] using hCb_lim (isBoundedLipToBCF hφ)
  · intro hcond φ
    obtain ⟨𝓟₀, ⟨hne, hconv, hprob, hcomp, hrep⟩, _⟩ :=
      exists_weaklyCompact_convex_credal_rep (hX 0)
    have hLip_lim := (tendsto_exp_comp_sum_div_iff hX hiid hμ).mpr hcond
    have hcan_lip : ∀ ψ : ℝ → ℝ, IsBoundedLip ψ →
        Filter.Tendsto (fun n : ℕ ↦
            ProbabilityTheory.upperExpectation (canonicalIIDLawSet 𝓟₀)
              (fun ω ↦ ψ (canonicalPartialSum n ω / (n : ℝ))))
          Filter.atTop (𝓝 (sSup (ψ '' Set.Icc μ_lo μ_hi))) := fun ψ hψ ↦ by
      have hfn : (fun n : ℕ ↦
          ProbabilityTheory.upperExpectation (canonicalIIDLawSet 𝓟₀)
            (fun ω ↦ ψ (canonicalPartialSum n ω / (n : ℝ)))) =
          fun n : ℕ ↦ S.exp (fun ω ↦ ψ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))) :=
        funext fun n ↦ (exp_comp_sum_div_eq_canonical_of_isBoundedLip
          hX hiid hne hprob hrep hψ n).symm
      rw [hfn]; exact hLip_lim ψ hψ
    have hcan_cb := (tendsto_upperExpectation_canonicalPartialSum_div_iff hne hprob hconv hcomp
      hμ).mpr ((tendsto_upperExpectation_canonicalPartialSum_div_iff_boundedLip hne hprob hconv
      hcomp hμ).mp hcan_lip) φ
    have h_eq : ∀ n : ℕ,
        S.exp (fun ω ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))) =
          ProbabilityTheory.upperExpectation (canonicalIIDLawSet 𝓟₀)
            (fun ω ↦ φ (canonicalPartialSum n ω / (n : ℝ))) := fun n ↦ by
      have hYn : (fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) ∈ S.vars := by
        have hsmul : (fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) =
            ((n : ℝ)⁻¹) • (∑ i ∈ Finset.range n, X i) := by
          ext ω; simp [Finset.sum_apply, div_eq_inv_mul]
        rw [hsmul]
        exact S.vars.smul_mem _ (S.vars.sum_mem fun i _ ↦ hX i)
      exact exp_comp_eq_upperExpectation_of_boundedLip_eq hYn
        (nonempty_canonicalIIDLawSet hne hprob)
        (fun _ hP ↦ isProbabilityMeasure_of_mem_canonicalIIDLawSet hP)
        ((measurable_canonicalPartialSum n).div_const (n : ℝ))
        (fun ψ hψ ↦ exp_comp_sum_div_eq_canonical_of_isBoundedLip hX hiid hne hprob hrep hψ n)
        φ (hCb φ n)
    simpa only [h_eq] using hcan_cb

end SublinearLLNSection

end Papers.arxiv_2106_00902

end
