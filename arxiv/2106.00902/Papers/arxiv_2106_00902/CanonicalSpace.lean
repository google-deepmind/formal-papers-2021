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

public import PaperLib.Probability.SublinearExpectation.Capacity
public import PaperLib.Probability.SublinearExpectation.TailBound
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Canonical Kernel-Generated Model and Conditional Expectation Bounds

This module formalizes Section 2.1–2.3 of Li and Zong (`arXiv:2106.00902`), constructing the
canonical sample space `CanonicalSpace := ℕ → ℝ`, canonical coordinate random variables
`canonicalRV`, partial sums `canonicalPartialSum`, the natural filtration `canonicalFiltration`,
and the kernel-generated credal family of probability laws `canonicalLawSet` (and its i.i.d.
specialization `canonicalIIDLawSet`) via Mathlib's Ionescu–Tulcea trajectory theorem
(`Kernel.trajMeasure`), together with Proposition 2.1 (eq. `(2.2)`).

## Main declarations

* `Papers.arxiv_2106_00902.CanonicalSpace`, `Papers.arxiv_2106_00902.canonicalRV`,
  `Papers.arxiv_2106_00902.canonicalPartialSum`, `Papers.arxiv_2106_00902.canonicalFiltration`:
  canonical coordinate space, coordinate projections, partial sums, and natural filtration.
* `Papers.arxiv_2106_00902.canonicalLawSet`, `Papers.arxiv_2106_00902.canonicalIIDLawSet`,
  `Papers.arxiv_2106_00902.isProbabilityMeasure_of_mem_canonicalLawSet`,
  `Papers.arxiv_2106_00902.nonempty_canonicalLawSet`,
  `Papers.arxiv_2106_00902.productMeasure_mem_canonicalIIDLawSet`,
  `Papers.arxiv_2106_00902.map_frestrictLe_trajMeasure_const`,
  `Papers.arxiv_2106_00902.map_canonicalRV_trajMeasure_const`,
  `Papers.arxiv_2106_00902.iIndepFun_canonicalRV_trajMeasure_const`,
  `Papers.arxiv_2106_00902.lintegral_map_frestrictLe_zero_trajMeasure`,
  `Papers.arxiv_2106_00902.lintegral_map_frestrictLe_succ_trajMeasure`,
  `Papers.arxiv_2106_00902.canonicalLawSet_cylinder_measure_zero`,
  `Papers.arxiv_2106_00902.canonicalLawSet_cylinder_measure_succ`,
  `Papers.arxiv_2106_00902.canonicalLawSet_cylinder_real_zero`,
  `Papers.arxiv_2106_00902.canonicalLawSet_cylinder_real_succ`: kernel-generated credal law sets,
  i.i.d. product realization, and cylinder iterated integrals.
* `Papers.arxiv_2106_00902.condExp_canonicalFiltration_zero_trajMeasure`,
  `Papers.arxiv_2106_00902.condExp_canonicalFiltration_succ_trajMeasure`,
  `Papers.arxiv_2106_00902.condExp_canonicalRV_le_upperExpectation`,
  `Papers.arxiv_2106_00902.neg_upperExpectation_neg_le_condExp_canonicalRV`: conditional
  expectation representation and two-sided credal bounds (`Proposition 2.1`).

## Source correspondence

Reference: `main.tex` (Section 2, lines 174–215).

* Eq. `(2.1)`: `canonicalLawSet`, `canonicalLawSet_def`, `mem_canonicalLawSet_iff`,
  `trajMeasure_mem_canonicalLawSet`, `canonicalIIDLawSet`, `canonicalIIDLawSet_def`,
  `mem_canonicalIIDLawSet_iff`, `isProbabilityMeasure_of_mem_canonicalLawSet`,
  `nonempty_canonicalLawSet`, `productMeasure_mem_canonicalIIDLawSet`,
  `map_frestrictLe_trajMeasure_const`, `map_canonicalRV_trajMeasure_const`,
  `iIndepFun_canonicalRV_trajMeasure_const`, `lintegral_map_frestrictLe_zero_trajMeasure`,
  `lintegral_map_frestrictLe_succ_trajMeasure`, `canonicalLawSet_cylinder_measure_zero`,
  `canonicalLawSet_cylinder_measure_succ`, `canonicalLawSet_cylinder_real_zero`,
  `canonicalLawSet_cylinder_real_succ`.
* `Proposition 2.1` (eq. `(2.2)`): `condExp_canonicalFiltration_zero_trajMeasure`,
  `condExp_canonicalFiltration_succ_trajMeasure`, `condExp_canonicalRV_le_upperExpectation`,
  `neg_upperExpectation_neg_le_condExp_canonicalRV`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
  Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2106_00902

/-! ### 1. Canonical Space, Random Variables, Partial Sums, and Filtration -/

section CanonicalObjects

/-- The canonical sample space `ℝ^ℕ` of real-valued sequences. -/
abbrev CanonicalSpace : Type := ℕ → ℝ

/-- The `i`-th canonical coordinate random variable `X_i(ω) = ω i` on `CanonicalSpace`. -/
def canonicalRV (i : ℕ) (ω : CanonicalSpace) : ℝ := ω i

/-- Function-level unfolding of `canonicalRV i`. -/
theorem canonicalRV_def (i : ℕ) : canonicalRV i = fun ω : CanonicalSpace ↦ ω i := by rfl

/-- Pointwise evaluation `canonicalRV i ω = ω i`. -/
@[simp, grind =] theorem canonicalRV_apply (i : ℕ) (ω : CanonicalSpace) :
    canonicalRV i ω = ω i := by rfl

/-- Each canonical coordinate projection `canonicalRV i` is Borel measurable. -/
@[fun_prop] theorem measurable_canonicalRV (i : ℕ) : Measurable (canonicalRV i) :=
  measurable_pi_apply i

/-- The `n`-th partial sum `S_n(ω) = ∑_{i < n} ω i` of canonical coordinates. -/
def canonicalPartialSum (n : ℕ) (ω : CanonicalSpace) : ℝ := ∑ i ∈ Finset.range n, ω i

/-- Function-level unfolding of `canonicalPartialSum n`. -/
theorem canonicalPartialSum_def (n : ℕ) :
    canonicalPartialSum n = fun ω : CanonicalSpace ↦ ∑ i ∈ Finset.range n, ω i := by rfl

/-- The `0`-th partial sum vanishes identically. -/
@[simp, grind =] theorem canonicalPartialSum_zero (ω : CanonicalSpace) :
    canonicalPartialSum 0 ω = 0 := by simp [canonicalPartialSum]

/-- Recurrence `canonicalPartialSum (n + 1) ω = canonicalPartialSum n ω + canonicalRV n ω`. -/
@[simp, grind =] theorem canonicalPartialSum_succ (n : ℕ) (ω : CanonicalSpace) :
    canonicalPartialSum (n + 1) ω = canonicalPartialSum n ω + canonicalRV n ω := by
  simp [canonicalPartialSum, canonicalRV, Finset.sum_range_succ]

/-- Representation of `canonicalPartialSum n ω` as `∑ i ∈ Finset.range n, canonicalRV i ω`. -/
theorem canonicalPartialSum_eq_sum_canonicalRV (n : ℕ) (ω : CanonicalSpace) :
    canonicalPartialSum n ω = ∑ i ∈ Finset.range n, canonicalRV i ω := by rfl

/-- For `k ≤ n`, `canonicalPartialSum n ω - canonicalPartialSum k ω = ∑ i ∈ Finset.Ico k n, ω i`. -/
theorem canonicalPartialSum_sub_eq_sum_Ico {k n : ℕ} (hkn : k ≤ n) (ω : CanonicalSpace) :
    canonicalPartialSum n ω - canonicalPartialSum k ω = ∑ i ∈ Finset.Ico k n, ω i := by
  rw [canonicalPartialSum, canonicalPartialSum, ← Finset.sum_range_add_sum_Ico _ hkn]
  ring

/-- For `k ≤ n`, `canonicalPartialSum n ω - canonicalPartialSum k ω` is the sum of `n - k` shifted
coordinates `ω (k + r)`. -/
theorem canonicalPartialSum_sub_eq_sum_range_add {k n : ℕ} (hkn : k ≤ n) (ω : CanonicalSpace) :
    canonicalPartialSum n ω - canonicalPartialSum k ω =
      ∑ r ∈ Finset.range (n - k), ω (k + r) := by
  rw [canonicalPartialSum_sub_eq_sum_Ico hkn]
  refine Finset.sum_bij (fun i _ ↦ i - k) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; lia
  · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Ico] at hi₁ hi₂; lia
  · intro r hr; rw [Finset.mem_range] at hr
    refine ⟨k + r, Finset.mem_Ico.mpr ⟨by lia, by lia⟩, by lia⟩
  · intro i hi; rw [Finset.mem_Ico] at hi; congr 1; lia

/-- Each partial sum `canonicalPartialSum n` is Borel measurable. -/
@[fun_prop] theorem measurable_canonicalPartialSum (n : ℕ) :
    Measurable (canonicalPartialSum n) := by
  unfold canonicalPartialSum; fun_prop

/-- The canonical filtration `{ℱ_n}_{n ∈ ℕ}` on `CanonicalSpace`: `ℱ_0 = ⊥` is the trivial
`σ`-algebra and `ℱ_{k+1} = σ(X_0, …, X_k)` (`Filtration.piLE k`). -/
@[instance_reducible]
noncomputable def canonicalFiltration (n : ℕ) : MeasurableSpace CanonicalSpace :=
  match n with
  | 0 => ⊥
  | k + 1 => MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℝ) k

/-- Definitional equation for `canonicalFiltration`. -/
theorem canonicalFiltration_def :
    canonicalFiltration = fun n ↦ match n with
      | 0 => ⊥
      | k + 1 => MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℝ) k := by
  rfl

/-- At `n = 0`, `canonicalFiltration 0 = ⊥`. -/
@[simp, grind =] theorem canonicalFiltration_zero : canonicalFiltration 0 = ⊥ := by rfl

/-- At `k + 1`, `canonicalFiltration (k + 1) = Filtration.piLE k`. -/
@[simp, grind =] theorem canonicalFiltration_succ (k : ℕ) :
    canonicalFiltration (k + 1) = MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℝ) k := by rfl

/-- Every level `canonicalFiltration n` is a sub-`σ`-algebra of the product Borel `σ`-algebra. -/
theorem canonicalFiltration_le (n : ℕ) : canonicalFiltration n ≤ MeasurableSpace.pi := by
  cases n with
  | zero => exact bot_le
  | succ k => exact (MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℝ)).le k

/-- The canonical filtration is monotone:
`m ≤ n → canonicalFiltration m ≤ canonicalFiltration n`. -/
theorem canonicalFiltration_mono : Monotone canonicalFiltration := by
  intro m n hmn
  cases m with
  | zero => exact bot_le
  | succ k =>
    cases n with
    | zero => lia
    | succ l =>
      exact (MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℝ)).mono
        (Nat.succ_le_succ_iff.mp hmn)

/-- The `i`-th canonical random variable is measurable with respect to
`canonicalFiltration (i + 1)`. -/
theorem measurable_canonicalRV_canonicalFiltration (i : ℕ) :
    Measurable[canonicalFiltration (i + 1)] (canonicalRV i) := by
  rw [canonicalFiltration_succ, MeasureTheory.Filtration.piLE_eq_comap_frestrictLe]
  have hcomp : canonicalRV i =
      (fun x : Π _ : Finset.Iic i, ℝ ↦ x ⟨i, Finset.mem_Iic.mpr le_rfl⟩) ∘
        Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) i := rfl
  rw [hcomp]
  exact (measurable_pi_apply (⟨i, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic i)).comp
    (Measurable.of_comap_le le_rfl)

/-- The `n`-th partial sum is measurable with respect to `canonicalFiltration n`. -/
theorem measurable_canonicalPartialSum_canonicalFiltration (n : ℕ) :
    Measurable[canonicalFiltration n] (canonicalPartialSum n) := by
  cases n with
  | zero =>
    rw [canonicalFiltration_zero]
    have h0 : canonicalPartialSum 0 = fun _ : CanonicalSpace ↦ (0 : ℝ) := by
      ext ω; exact canonicalPartialSum_zero ω
    rw [h0]
    exact measurable_const
  | succ k =>
    rw [canonicalPartialSum_def]
    refine Finset.measurable_sum (Finset.range (k + 1)) fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    exact (measurable_canonicalRV_canonicalFiltration i).mono
      (canonicalFiltration_mono (by lia)) le_rfl

/-- Characterization of sets measurable with respect to `canonicalFiltration (k + 1)` as
preimages under `Preorder.frestrictLe k`. -/
theorem measurableSet_canonicalFiltration_succ_iff (k : ℕ) (S : Set CanonicalSpace) :
    MeasurableSet[canonicalFiltration (k + 1)] S ↔
      ∃ E : Set (Π _ : Finset.Iic k, ℝ), MeasurableSet E ∧
        Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) k ⁻¹' E = S := by
  rw [canonicalFiltration_succ, MeasureTheory.Filtration.piLE_eq_comap_frestrictLe]
  rfl

end CanonicalObjects

/-! ### 2. Kernel-Generated Credal Law Family and I.I.D. Product Realization -/

section KernelGeneratedCredalLaws

/-- The kernel-generated credal family `𝓟` of joint laws on `CanonicalSpace` induced via
Ionescu–Tulcea (`Kernel.trajMeasure`) from a sequence of marginal uncertainty sets `𝓟_seq`. -/
def canonicalLawSet (𝓟_seq : ℕ → Set (Measure ℝ)) : Set (Measure CanonicalSpace) :=
  {P : Measure CanonicalSpace |
    ∃ (μ₀ : Measure ℝ) (_ : IsProbabilityMeasure μ₀)
      (κ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ)
      (_ : ∀ n, ProbabilityTheory.IsMarkovKernel (κ n)),
      μ₀ ∈ 𝓟_seq 0 ∧
      (∀ (n : ℕ) (x : Π _ : Finset.Iic n, ℝ), κ n x ∈ 𝓟_seq (n + 1)) ∧
      P = ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ}

/-- Definitional unfolding of `canonicalLawSet`. -/
theorem canonicalLawSet_def (𝓟_seq : ℕ → Set (Measure ℝ)) :
    canonicalLawSet 𝓟_seq =
      {P : Measure CanonicalSpace |
        ∃ (μ₀ : Measure ℝ) (_ : IsProbabilityMeasure μ₀)
          (κ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ)
          (_ : ∀ n, ProbabilityTheory.IsMarkovKernel (κ n)),
          μ₀ ∈ 𝓟_seq 0 ∧
          (∀ (n : ℕ) (x : Π _ : Finset.Iic n, ℝ), κ n x ∈ 𝓟_seq (n + 1)) ∧
          P = ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ} := by rfl

/-- Membership characterization for `canonicalLawSet`. -/
@[simp, grind =] theorem mem_canonicalLawSet_iff {𝓟_seq : ℕ → Set (Measure ℝ)}
    {P : Measure CanonicalSpace} :
    P ∈ canonicalLawSet 𝓟_seq ↔
      ∃ (μ₀ : Measure ℝ) (_ : IsProbabilityMeasure μ₀)
        (κ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ)
        (_ : ∀ n, ProbabilityTheory.IsMarkovKernel (κ n)),
        μ₀ ∈ 𝓟_seq 0 ∧
        (∀ (n : ℕ) (x : Π _ : Finset.Iic n, ℝ), κ n x ∈ 𝓟_seq (n + 1)) ∧
        P = ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ := by rfl

/-- Helper constructor showing `Kernel.trajMeasure μ₀ κ ∈ canonicalLawSet 𝓟_seq`. -/
theorem trajMeasure_mem_canonicalLawSet {𝓟_seq : ℕ → Set (Measure ℝ)}
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ ∈ 𝓟_seq 0)
    {κ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ}
    [∀ n, ProbabilityTheory.IsMarkovKernel (κ n)]
    (hκ : ∀ (n : ℕ) (x : Π _ : Finset.Iic n, ℝ), κ n x ∈ 𝓟_seq (n + 1)) :
    ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ ∈
      canonicalLawSet 𝓟_seq :=
  ⟨μ₀, inferInstance, κ, inferInstance, hμ₀, hκ, rfl⟩

/-- The i.i.d. kernel-generated credal law family generated by a single marginal uncertainty set
`𝓟₀ : Set (Measure ℝ)`. -/
def canonicalIIDLawSet (𝓟₀ : Set (Measure ℝ)) : Set (Measure CanonicalSpace) :=
  canonicalLawSet (fun _ ↦ 𝓟₀)

/-- Definitional unfolding of `canonicalIIDLawSet`. -/
theorem canonicalIIDLawSet_def (𝓟₀ : Set (Measure ℝ)) :
    canonicalIIDLawSet 𝓟₀ = canonicalLawSet (fun _ ↦ 𝓟₀) := by rfl

/-- Membership characterization for `canonicalIIDLawSet`. -/
@[simp, grind =] theorem mem_canonicalIIDLawSet_iff {𝓟₀ : Set (Measure ℝ)}
    {P : Measure CanonicalSpace} :
    P ∈ canonicalIIDLawSet 𝓟₀ ↔ P ∈ canonicalLawSet (fun _ ↦ 𝓟₀) := by rfl

/-- Every measure in `canonicalLawSet 𝓟_seq` is a probability measure on `CanonicalSpace`. -/
theorem isProbabilityMeasure_of_mem_canonicalLawSet {𝓟_seq : ℕ → Set (Measure ℝ)}
    {P : Measure CanonicalSpace} (hP : P ∈ canonicalLawSet 𝓟_seq) :
    IsProbabilityMeasure P := by
  obtain ⟨μ₀, _, κ, _, _, _, rfl⟩ := hP
  infer_instance

/-- If each marginal uncertainty set `𝓟_seq i` is nonempty and consists of probability measures,
then `canonicalLawSet 𝓟_seq` is nonempty (realized via constant Markov kernels). -/
theorem nonempty_canonicalLawSet {𝓟_seq : ℕ → Set (Measure ℝ)}
    (hne : ∀ i, (𝓟_seq i).Nonempty)
    (hprob : ∀ i, ∀ μ ∈ 𝓟_seq i, IsProbabilityMeasure μ) :
    (canonicalLawSet 𝓟_seq).Nonempty := by
  let μ : ℕ → Measure ℝ := fun i ↦ (hne i).some
  have hμ_mem : ∀ i, μ i ∈ 𝓟_seq i := fun i ↦ (hne i).some_mem
  have hμ_prob : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ hprob i (μ i) (hμ_mem i)
  let κ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ :=
    fun n ↦ ProbabilityTheory.Kernel.const (Π _ : Finset.Iic n, ℝ) (μ (n + 1))
  have hκ_markov : ∀ n, ProbabilityTheory.IsMarkovKernel (κ n) := fun n ↦ by
    have := hμ_prob (n + 1); dsimp only [κ]; infer_instance
  refine ⟨ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) (μ 0) κ, ?_⟩
  have := hμ_prob 0
  exact trajMeasure_mem_canonicalLawSet (hμ_mem 0) (fun n _ ↦ hμ_mem (n + 1))

/-- Given `ν ∈ 𝓟₀` with `IsProbabilityMeasure ν`, the i.i.d. product measure constructed from
constant kernels `Kernel.const _ ν` belongs to `canonicalIIDLawSet 𝓟₀`. -/
theorem productMeasure_mem_canonicalIIDLawSet {𝓟₀ : Set (Measure ℝ)}
    {ν : Measure ℝ} (hν : ν ∈ 𝓟₀) (hν_prob : IsProbabilityMeasure ν) :
    ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) ν
      (fun n ↦ ProbabilityTheory.Kernel.const (Π _ : Finset.Iic n, ℝ) ν) ∈
      canonicalIIDLawSet 𝓟₀ :=
  trajMeasure_mem_canonicalLawSet (𝓟_seq := fun _ ↦ 𝓟₀) hν (fun _ _ ↦ hν)

/-- Pushing forward `Kernel.trajMeasure μ₀ κ` along `Preorder.frestrictLe n` yields
`(partialTraj κ 0 n) ∘ₘ (μ₀.map (piUnique _).symm)`. -/
theorem map_frestrictLe_trajMeasure_eq
    (μ₀ : Measure ℝ)
    (κ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ)
    [∀ n, ProbabilityTheory.IsMarkovKernel (κ n)] (n : ℕ) :
    (ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ).map
      (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) n) =
      (ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ 0 n) ∘ₘ
        (μ₀.map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℝ)).symm) := by
  rw [ProbabilityTheory.Kernel.trajMeasure,
    MeasureTheory.Measure.map_comp _ _ (Preorder.measurable_frestrictLe n),
    ProbabilityTheory.Kernel.traj_map_frestrictLe]

/-- Bochner integral over a kernel-measure composition `κ ∘ₘ μ`. -/
theorem integral_comp_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ]
    (κ : ProbabilityTheory.Kernel α β) [ProbabilityTheory.IsMarkovKernel κ]
    {f : β → ℝ} (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ y, f y ∂(κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂(κ x) ∂μ := by
  rw [← Measure.snd_compProd] at hf ⊢
  have hf_prod : Integrable (fun z : α × β ↦ f z.2) (μ ⊗ₘ κ) :=
    (integrable_map_measure hf.aestronglyMeasurable measurable_snd.aemeasurable).mp hf
  rw [Measure.snd, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,
    Measure.integral_compProd hf_prod]

/-- Single-step transition `partialTraj κ k (k + 1) u S` as pushforward of `κ k u`. -/
theorem partialTraj_succ_apply_eq
    (κ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ)
    [∀ n, ProbabilityTheory.IsMarkovKernel (κ n)]
    (k : ℕ) (u : Π _ : Finset.Iic k, ℝ) (S : Set (Π _ : Finset.Iic (k + 1), ℝ))
    (hS : MeasurableSet S) :
    ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ k (k + 1) u S =
      ((κ k u).map (fun z : ℝ ↦ IicProdIoc (X := fun _ : ℕ ↦ ℝ) k (k + 1)
        (u, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) k z))) S := by
  have hm_iic : Measurable (IicProdIoc (X := fun _ : ℕ ↦ ℝ) k (k + 1)) :=
    measurable_IicProdIoc
  rw [ProbabilityTheory.Kernel.partialTraj_succ_self,
    ProbabilityTheory.Kernel.map_apply' _ hm_iic _ hS,
    ProbabilityTheory.Kernel.prod_apply' _ _ _ (hS.preimage hm_iic),
    ProbabilityTheory.Kernel.id_apply]
  have hmap_u : Measurable (fun z : ℝ ↦ IicProdIoc (X := fun _ : ℕ ↦ ℝ) k (k + 1)
      (u, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) k z)) :=
    hm_iic.comp (measurable_prodMk_left.comp (MeasurableEquiv.measurable _))
  rw [lintegral_dirac,
    ProbabilityTheory.Kernel.map_apply _ (MeasurableEquiv.measurable _),
    Measure.map_apply (MeasurableEquiv.measurable _)
      ((hS.preimage hm_iic).preimage measurable_prodMk_left),
    Measure.map_apply hmap_u hS]
  rfl

/-- Pushing forward the constant-kernel trajectory measure along `Preorder.frestrictLe n` yields
the finite product measure `Measure.pi (fun _ : Finset.Iic n ↦ ν)`. -/
theorem map_frestrictLe_trajMeasure_const
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    (ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) ν
      (fun m ↦ ProbabilityTheory.Kernel.const (Π _ : Finset.Iic m, ℝ) ν)).map
      (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) n) =
      Measure.pi (fun _ : Finset.Iic n ↦ ν) := by
  classical
  let κ : (m : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic m, ℝ) ℝ :=
    fun m ↦ ProbabilityTheory.Kernel.const (Π _ : Finset.Iic m, ℝ) ν
  induction n with
  | zero =>
    rw [map_frestrictLe_trajMeasure_eq ν κ 0,
      ProbabilityTheory.Kernel.partialTraj_self, Measure.id_comp]
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply (MeasurableEquiv.measurable _) (MeasurableSet.univ_pi hs)]
    have hpre : ((MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℝ)).symm) ⁻¹'
        (Set.univ.pi s) = s ⟨0, Finset.mem_Iic.mpr le_rfl⟩ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Subtype.forall,
        Finset.mem_Iic]
      refine ⟨fun h ↦ by simpa using h 0 le_rfl, fun hx i hi ↦ ?_⟩
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · simpa using hx
      · lia
    rw [hpre]
    have huniv : (Finset.univ : Finset (Finset.Iic 0)) = {⟨0, Finset.mem_Iic.mpr le_rfl⟩} := by
      ext ⟨i, hi⟩
      rw [Finset.mem_Iic] at hi
      simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      lia
    rw [huniv, Finset.prod_singleton]
  | succ m ih =>
    rw [map_frestrictLe_trajMeasure_eq ν κ (m + 1),
      ProbabilityTheory.Kernel.partialTraj_succ_eq_comp (Nat.zero_le m),
      ← Measure.comp_assoc, ← map_frestrictLe_trajMeasure_eq ν κ m, ih]
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    have hmeas_prod : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
    rw [Measure.bind_apply hmeas_prod (Kernel.aemeasurable _)]
    have hmeas_left : MeasurableSet
        (Set.univ.pi (Preorder.frestrictLe₂ (π := fun _ ↦ Set ℝ) m.le_succ s)) :=
      MeasurableSet.univ_pi fun _ ↦ hs _
    have hkernel_eval : ∀ x : Π _ : Finset.Iic m, ℝ,
        ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ m (m + 1) x (Set.univ.pi s) =
        (if x ∈ Set.univ.pi (Preorder.frestrictLe₂ (π := fun _ ↦ Set ℝ) m.le_succ s)
          then (1 : ℝ≥0∞) else 0) *
        ν (s ⟨m + 1, Finset.mem_Iic.mpr le_rfl⟩) := by
      intro x
      have hmap_m : Measurable (fun z : ℝ ↦ IicProdIoc (X := fun _ : ℕ ↦ ℝ) m (m + 1)
          (x, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) m z)) :=
        measurable_IicProdIoc.comp (measurable_prodMk_left.comp (MeasurableEquiv.measurable _))
      rw [partialTraj_succ_apply_eq κ m x (Set.univ.pi s) hmeas_prod,
        Measure.map_apply hmap_m hmeas_prod]
      have hpre : (fun z : ℝ ↦ IicProdIoc (X := fun _ : ℕ ↦ ℝ) m (m + 1)
          (x, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) m z)) ⁻¹' (Set.univ.pi s) =
          if x ∈ Set.univ.pi (Preorder.frestrictLe₂ (π := fun _ ↦ Set ℝ) m.le_succ s) then
            s ⟨m + 1, Finset.mem_Iic.mpr le_rfl⟩
          else ∅ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Subtype.forall,
          Finset.mem_Iic, IicProdIoc_def, MeasurableEquiv.piSingleton, MeasurableEquiv.coe_mk,
          Equiv.coe_fn_mk, Preorder.frestrictLe₂_apply]
        split_ifs with hx
        · refine ⟨fun h ↦ ?_, fun hz i hi ↦ ?_⟩
          · have h1 := h (m + 1) le_rfl
            have hnot : ¬ (m + 1 ≤ m) := by lia
            simpa [hnot] using h1
          · split_ifs with him
            · exact hx i him
            · obtain rfl : i = m + 1 := by lia
              exact hz
        · simp only [Set.mem_empty_iff_false, iff_false]
          intro h; apply hx
          intro i hi
          have h1 := h i (hi.trans m.le_succ)
          rw [dite_eq_left hi] at h1
          exact h1
      have hκ_val : κ m x = ν := rfl
      rw [hκ_val, hpre]
      split_ifs with hx <;> simp
    simp_rw [hkernel_eval]
    have hite : ∀ a : Π _ : Finset.Iic m, ℝ,
        (if a ∈ Set.univ.pi (Preorder.frestrictLe₂ (π := fun _ ↦ Set ℝ) m.le_succ s)
          then (1 : ℝ≥0∞) else 0) =
        (Set.univ.pi (Preorder.frestrictLe₂ (π := fun _ ↦ Set ℝ) m.le_succ s)).indicator 1 a := by
      intro a
      by_cases ha : a ∈ Set.univ.pi (Preorder.frestrictLe₂ (π := fun _ ↦ Set ℝ) m.le_succ s) <;>
        simp [ha]
    simp_rw [hite]
    rw [lintegral_mul_const' _ _ (measure_ne_top ν _),
      lintegral_indicator_one hmeas_left,
      Measure.pi_pi (fun _ : Finset.Iic m ↦ ν) _]
    let emb : Finset.Iic m ↪ Finset.Iic (m + 1) :=
      ⟨fun i ↦ ⟨i.1, Finset.mem_Iic.mpr
        (le_trans (Finset.mem_Iic.mp i.2) (Nat.le_succ m))⟩,
       fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have huniv_eq : (Finset.univ : Finset (Finset.Iic (m + 1))) =
        insert ⟨m + 1, Finset.mem_Iic.mpr le_rfl⟩ (Finset.univ.map emb) := by
      ext ⟨i, hi⟩
      rw [Finset.mem_Iic] at hi
      simp only [Finset.mem_univ, Finset.mem_insert, Subtype.mk.injEq, Finset.mem_map,
        true_and, emb]
      constructor
      · intro _
        rcases Nat.eq_or_lt_of_le hi with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨i, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp hlt)⟩, rfl⟩
      · intro _; trivial
    have hnotmem : (⟨m + 1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (m + 1)) ∉
        Finset.univ.map emb := by
      simp only [Finset.mem_map, Finset.mem_univ, true_and, emb, not_exists]
      intro ⟨i, hi⟩ h
      have hval : i = m + 1 := Subtype.mk.inj h
      rw [Finset.mem_Iic] at hi
      lia
    rw [huniv_eq, Finset.prod_insert hnotmem, Finset.prod_map, mul_comm]
    rfl

/-- Every coordinate random variable `canonicalRV i` has marginal distribution `ν` under the
constant-kernel trajectory measure `Kernel.trajMeasure ν (fun _ ↦ Kernel.const _ ν)`. -/
theorem map_canonicalRV_trajMeasure_const
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : ℕ) :
    (ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) ν
      (fun m ↦ ProbabilityTheory.Kernel.const (Π _ : Finset.Iic m, ℝ) ν)).map
      (canonicalRV i) = ν := by
  have hcomp : canonicalRV i =
      (fun x : Π _ : Finset.Iic i, ℝ ↦ x ⟨i, Finset.mem_Iic.mpr le_rfl⟩) ∘
        Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) i := rfl
  rw [hcomp,
    ← Measure.map_map (measurable_pi_apply (⟨i, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic i))
      (Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ ℝ) i),
    map_frestrictLe_trajMeasure_const ν i,
    (measurePreserving_eval (fun _ : Finset.Iic i ↦ ν) ⟨i, Finset.mem_Iic.mpr le_rfl⟩).map_eq]

/-- The canonical coordinate random variables `{canonicalRV i}_{i ∈ ℕ}` are mutually independent
under `Kernel.trajMeasure ν (fun _ ↦ Kernel.const _ ν)`. -/
theorem iIndepFun_canonicalRV_trajMeasure_const
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ProbabilityTheory.iIndepFun canonicalRV
      (ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) ν
        (fun m ↦ ProbabilityTheory.Kernel.const (Π _ : Finset.Iic m, ℝ) ν)) := by
  let P := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) ν
    (fun m ↦ ProbabilityTheory.Kernel.const (Π _ : Finset.Iic m, ℝ) ν)
  rw [ProbabilityTheory.iIndepFun_iff_finset]
  intro s
  let n : ℕ := s.sup id
  have hpi : P.map (fun ω (i : Finset.Iic n) ↦ canonicalRV i.1 ω) =
      Measure.pi (fun i : Finset.Iic n ↦ P.map (canonicalRV i.1)) := by
    have h1 : (fun ω (i : Finset.Iic n) ↦ canonicalRV i.1 ω) =
        Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) n := rfl
    rw [h1, map_frestrictLe_trajMeasure_const ν n]
    congr 1; funext i; exact (map_canonicalRV_trajMeasure_const ν i.1).symm
  have hindep_Iic : ProbabilityTheory.iIndepFun
      (fun i : Finset.Iic n ↦ canonicalRV i.1) P :=
    (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      (fun (i : Finset.Iic n) ↦ (measurable_canonicalRV i.1).aemeasurable)).mpr hpi
  let g : s → Finset.Iic n := fun i ↦
    ⟨i.1, Finset.mem_Iic.mpr (Finset.le_sup (f := id) i.2)⟩
  have hg_inj : Function.Injective g := fun a b h ↦ Subtype.ext (Subtype.mk.inj h)
  exact hindep_Iic.precomp (g := g) hg_inj

/-- Base cylinder `ℝ≥0∞`-integral identity at time `0` for `Kernel.trajMeasure μ₀ κ`. -/
theorem lintegral_map_frestrictLe_zero_trajMeasure
    (μ₀ : Measure ℝ)
    (κ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ)
    [∀ n, ProbabilityTheory.IsMarkovKernel (κ n)]
    {f : (Π _ : Finset.Iic 0, ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂((ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ).map
      (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) 0)) =
      ∫⁻ x₀, f (fun _ : Finset.Iic 0 ↦ x₀) ∂μ₀ := by
  rw [map_frestrictLe_trajMeasure_eq μ₀ κ 0,
    ProbabilityTheory.Kernel.partialTraj_self, Measure.id_comp,
    lintegral_map hf (MeasurableEquiv.measurable _)]
  rfl

/-- Step cylinder `ℝ≥0∞`-integral recurrence from time `n` to `n + 1` matching equation `(2.1)`. -/
theorem lintegral_map_frestrictLe_succ_trajMeasure
    (μ₀ : Measure ℝ)
    (κ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ)
    [∀ n, ProbabilityTheory.IsMarkovKernel (κ n)] (n : ℕ)
    {f : (Π _ : Finset.Iic (n + 1), ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂((ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ).map
      (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) (n + 1))) =
      ∫⁻ x, ∫⁻ z, f (IicProdIoc (X := fun _ : ℕ ↦ ℝ) n (n + 1)
        (x, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) n z))
        ∂(κ n x) ∂((ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ).map
          (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) n)) := by
  rw [map_frestrictLe_trajMeasure_eq μ₀ κ (n + 1),
    ProbabilityTheory.Kernel.partialTraj_succ_eq_comp (Nat.zero_le n),
    ← Measure.comp_assoc, ← map_frestrictLe_trajMeasure_eq μ₀ κ n,
    Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable,
    ProbabilityTheory.Kernel.partialTraj_succ_self]
  congr 1 with x
  rw [ProbabilityTheory.Kernel.map_apply
      (ProbabilityTheory.Kernel.id ×ₖ
        (κ n).map (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) n)) measurable_IicProdIoc x,
    lintegral_map hf measurable_IicProdIoc,
    ProbabilityTheory.Kernel.prod_apply,
    ProbabilityTheory.Kernel.id_apply,
    lintegral_prod (f := fun a ↦ f (IicProdIoc (X := fun _ : ℕ ↦ ℝ) n (n + 1) a))
      (hf.comp measurable_IicProdIoc).aemeasurable]
  have hmeas_x : Measurable (fun x_1 : Π _ : Finset.Iic n, ℝ ↦
      ∫⁻ y : Π _ : Finset.Ioc n (n + 1), ℝ,
        f (IicProdIoc (X := fun _ : ℕ ↦ ℝ) n (n + 1) (x_1, y))
        ∂(((κ n).map (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) n)) x)) :=
    (hf.comp measurable_IicProdIoc).lintegral_prod_right'
  rw [lintegral_dirac' x hmeas_x,
    ProbabilityTheory.Kernel.map_apply _ (MeasurableEquiv.measurable _),
    lintegral_map (f := fun y ↦ f (IicProdIoc (X := fun _ : ℕ ↦ ℝ) n (n + 1) (x, y)))
      (hf.comp (measurable_IicProdIoc.comp measurable_prodMk_left))
      (MeasurableEquiv.measurable _)]

/-- Base cylinder measure identity at time `0` (`ℝ≥0∞`-valued) for `Kernel.trajMeasure μ₀ κ`. -/
theorem canonicalLawSet_cylinder_measure_zero
    (μ₀ : Measure ℝ)
    (κ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ)
    [∀ n, ProbabilityTheory.IsMarkovKernel (κ n)]
    {A : Set (Π _ : Finset.Iic 0, ℝ)} (hA : MeasurableSet A) :
    (ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ)
      (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) 0 ⁻¹' A) =
      ∫⁻ x₀, A.indicator 1 (fun _ : Finset.Iic 0 ↦ x₀) ∂μ₀ := by
  rw [← Measure.map_apply (Preorder.measurable_frestrictLe 0) hA, ← lintegral_indicator_one hA]
  exact lintegral_map_frestrictLe_zero_trajMeasure μ₀ κ
    ((measurable_indicator_const_iff 1).mpr hA)

/-- Step cylinder measure recurrence (`ℝ≥0∞`-valued) matching equation `(2.1)`. -/
theorem canonicalLawSet_cylinder_measure_succ
    (μ₀ : Measure ℝ)
    (κ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ)
    [∀ n, ProbabilityTheory.IsMarkovKernel (κ n)] (n : ℕ)
    {A : Set (Π _ : Finset.Iic (n + 1), ℝ)} (hA : MeasurableSet A) :
    (ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ)
      (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) (n + 1) ⁻¹' A) =
      ∫⁻ x, ∫⁻ z, A.indicator 1 (IicProdIoc (X := fun _ : ℕ ↦ ℝ) n (n + 1)
        (x, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) n z))
        ∂(κ n x) ∂((ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ).map
          (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) n)) := by
  rw [← Measure.map_apply (Preorder.measurable_frestrictLe (n + 1)) hA,
    ← lintegral_indicator_one hA]
  exact lintegral_map_frestrictLe_succ_trajMeasure μ₀ κ n
    ((measurable_indicator_const_iff 1).mpr hA)

/-- Base real-valued cylinder probability formula at time `0` for `Kernel.trajMeasure μ₀ κ`. -/
theorem canonicalLawSet_cylinder_real_zero
    (μ₀ : Measure ℝ)
    (κ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ)
    [∀ n, ProbabilityTheory.IsMarkovKernel (κ n)]
    {A : Set (Π _ : Finset.Iic 0, ℝ)} (hA : MeasurableSet A) :
    (ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ).real
      (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) 0 ⁻¹' A) =
      ∫ x₀, A.indicator (1 : (Π _ : Finset.Iic 0, ℝ) → ℝ) (fun _ : Finset.Iic 0 ↦ x₀) ∂μ₀ := by
  rw [Measure.real_def, canonicalLawSet_cylinder_measure_zero μ₀ κ hA]
  set g : ℝ → ℝ := fun x₀ ↦ A.indicator (1 : (Π _ : Finset.Iic 0, ℝ) → ℝ) (fun _ ↦ x₀)
  have hmeas : Measurable g :=
    ((measurable_indicator_const_iff 1).mpr hA).comp (Measurable.of_eval fun _ ↦ measurable_id)
  have hlin : (∫⁻ x₀, A.indicator 1 (fun _ : Finset.Iic 0 ↦ x₀) ∂μ₀) =
      ∫⁻ x₀, ENNReal.ofReal (g x₀) ∂μ₀ := by
    refine lintegral_congr fun x₀ ↦ ?_
    by_cases hx : (fun _ : Finset.Iic 0 ↦ x₀) ∈ A <;> simp [g, hx]
  rw [hlin, ← integral_eq_lintegral_of_nonneg_ae (f := g)
    (Filter.Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    hmeas.aestronglyMeasurable]

/-- Step real-valued cylinder probability recurrence matching equation `(2.1)`. -/
theorem canonicalLawSet_cylinder_real_succ
    (μ₀ : Measure ℝ)
    (κ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ)
    [∀ n, ProbabilityTheory.IsMarkovKernel (κ n)] (n : ℕ)
    {A : Set (Π _ : Finset.Iic (n + 1), ℝ)} (hA : MeasurableSet A) :
    (ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ).real
      (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) (n + 1) ⁻¹' A) =
      ∫ x, ∫ z, A.indicator (1 : (Π _ : Finset.Iic (n + 1), ℝ) → ℝ)
        (IicProdIoc (X := fun _ : ℕ ↦ ℝ) n (n + 1)
          (x, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) n z))
        ∂(κ n x) ∂((ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ).map
          (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) n)) := by
  let P := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ
  have hreal_map : P.real (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) (n + 1) ⁻¹' A) =
      (P.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) (n + 1))).real A := by
    rw [Measure.real_def, Measure.real_def,
      Measure.map_apply (Preorder.measurable_frestrictLe (n + 1)) hA]
  have hcomp_eq : P.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) (n + 1)) =
      (ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ n (n + 1)) ∘ₘ
        (P.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) n)) := by
    rw [map_frestrictLe_trajMeasure_eq μ₀ κ (n + 1),
      ProbabilityTheory.Kernel.partialTraj_succ_eq_comp (Nat.zero_le n),
      ← Measure.comp_assoc, ← map_frestrictLe_trajMeasure_eq μ₀ κ n]
  rw [hreal_map, hcomp_eq, Measure.real_def, Measure.bind_apply hA (Kernel.aemeasurable _)]
  have hinner : ∀ x : Π _ : Finset.Iic n, ℝ,
      (ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ n (n + 1) x A).toReal =
        ∫ z, A.indicator (1 : (Π _ : Finset.Iic (n + 1), ℝ) → ℝ)
          (IicProdIoc (X := fun _ : ℕ ↦ ℝ) n (n + 1)
            (x, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) n z)) ∂(κ n x) := by
    intro x
    set φ_x : ℝ → Π _ : Finset.Iic (n + 1), ℝ := fun z ↦
      IicProdIoc (X := fun _ : ℕ ↦ ℝ) n (n + 1)
        (x, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) n z)
    have hmap_meas : Measurable φ_x :=
      measurable_IicProdIoc.comp (measurable_prodMk_left.comp (MeasurableEquiv.measurable _))
    set g_z : ℝ → ℝ := fun z ↦ A.indicator (1 : (Π _ : Finset.Iic (n + 1), ℝ) → ℝ) (φ_x z)
    rw [partialTraj_succ_apply_eq κ n x A hA, Measure.map_apply hmap_meas hA]
    have hlin : ((κ n x) (φ_x ⁻¹' A)) = ∫⁻ z, ENNReal.ofReal (g_z z) ∂(κ n x) := by
      rw [← lintegral_indicator_one (hA.preimage hmap_meas)]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : φ_x z ∈ A <;> simp [g_z, hz]
    rw [hlin, ← integral_eq_lintegral_of_nonneg_ae (f := g_z)
        (Filter.Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (((measurable_indicator_const_iff 1).mpr hA).comp hmap_meas).aestronglyMeasurable]
  set g_outer : (Π _ : Finset.Iic n, ℝ) → ℝ := fun x ↦
    (ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ n (n + 1) x A).toReal
  have hmeas_outer : Measurable g_outer :=
    ENNReal.measurable_toReal.comp (Kernel.measurable_coe _ hA)
  have hrhs : (∫ x, ∫ z, A.indicator (1 : (Π _ : Finset.Iic (n + 1), ℝ) → ℝ)
      (IicProdIoc (X := fun _ : ℕ ↦ ℝ) n (n + 1)
        (x, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) n z))
      ∂(κ n x) ∂(P.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) n))) =
      ∫ x, g_outer x ∂(P.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) n)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hinner x).symm)
  rw [hrhs, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hmeas_outer.aestronglyMeasurable]
  congr 2 with x
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

end KernelGeneratedCredalLaws

/-! ### 3. Conditional Expectation Bounds (Proposition 2.1, eq. `(2.2)`) -/

section ConditionalExpectationBounds

/-- Conditional expectation with respect to `canonicalFiltration 0 = ⊥` is the unconditional
expectation almost surely. -/
theorem condExp_canonicalFiltration_zero_trajMeasure
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ)
    [∀ n, ProbabilityTheory.IsMarkovKernel (κ n)] (φ : ℝ →ᵇ ℝ) :
    MeasureTheory.condExp (canonicalFiltration 0)
      (ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ)
      (fun ω ↦ φ (canonicalRV 0 ω)) =ᵐ[ProbabilityTheory.Kernel.trajMeasure
        (X := fun _ : ℕ ↦ ℝ) μ₀ κ]
      fun _ ↦ ∫ ω, φ (canonicalRV 0 ω) ∂(ProbabilityTheory.Kernel.trajMeasure
        (X := fun _ : ℕ ↦ ℝ) μ₀ κ) := by
  rw [canonicalFiltration_zero]
  exact Filter.Eventually.of_forall fun ω ↦ by
    rw [condExp_bot', probReal_univ, inv_one, one_smul]

/-- Conditional expectation of `φ (X_{m+1})` given `ℱ_{m+1} = σ(X_0, …, X_m)` equals
`ω ↦ ∫ y, φ y ∂(κ m (frestrictLe m ω))` almost surely under `Kernel.trajMeasure μ₀ κ`. -/
theorem condExp_canonicalFiltration_succ_trajMeasure
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ)
    [∀ n, ProbabilityTheory.IsMarkovKernel (κ n)] (φ : ℝ →ᵇ ℝ) (m : ℕ) :
    MeasureTheory.condExp (canonicalFiltration (m + 1))
      (ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ)
      (fun ω ↦ φ (canonicalRV (m + 1) ω)) =ᵐ[ProbabilityTheory.Kernel.trajMeasure
        (X := fun _ : ℕ ↦ ℝ) μ₀ κ]
      fun ω ↦ ∫ y, φ y ∂(κ m (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) m ω)) := by
  let P := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ
  have : IsProbabilityMeasure P := inferInstance
  let f : CanonicalSpace → ℝ := fun ω ↦ φ (canonicalRV (m + 1) ω)
  let g : (Π _ : Finset.Iic m, ℝ) → ℝ := fun x ↦ ∫ y, φ y ∂(κ m x)
  have hf_int : Integrable f P :=
    (φ.compContinuous ⟨canonicalRV (m + 1), continuous_apply (m + 1)⟩).integrable P
  have hφ_uncurry : StronglyMeasurable
      (Function.uncurry fun (_ : Π _ : Finset.Iic m, ℝ) (y : ℝ) ↦ φ y) :=
    (φ.continuous.comp continuous_snd).stronglyMeasurable
  have hg_meas : StronglyMeasurable g := hφ_uncurry.integral_kernel_prod_right
  have hg_comp_meas : StronglyMeasurable[canonicalFiltration (m + 1)]
      (fun ω ↦ g (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) m ω)) := by
    rw [canonicalFiltration_succ, MeasureTheory.Filtration.piLE_eq_comap_frestrictLe]
    exact hg_meas.comp_measurable (Measurable.of_comap_le le_rfl)
  have hg_bound : ∀ ω, ‖g (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) m ω)‖ ≤ ‖φ‖ := fun ω ↦ by
    have := ‹∀ n, ProbabilityTheory.IsMarkovKernel (κ n)› m
    dsimp only [g]
    exact φ.norm_integral_le_norm _
  have hg_intOn : ∀ s, MeasurableSet[canonicalFiltration (m + 1)] s → P s < ∞ →
      IntegrableOn (fun ω ↦ g (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) m ω)) s P := by
    intro s _ _
    exact (Integrable.of_bound (μ := P)
      (hg_comp_meas.mono (canonicalFiltration_le (m + 1))).aestronglyMeasurable ‖φ‖
      (Filter.Eventually.of_forall hg_bound)).integrableOn
  refine (ae_eq_condExp_of_forall_setIntegral_eq
    (hm := (canonicalFiltration_le (m + 1) :
      canonicalFiltration (m + 1) ≤ MeasurableSpace.pi))
    hf_int hg_intOn ?_ hg_comp_meas.aestronglyMeasurable).symm
  rintro s hs -
  obtain ⟨t, ht, rfl⟩ := (measurableSet_canonicalFiltration_succ_iff m s).mp hs
  rw [← setIntegral_map ht hg_meas.aestronglyMeasurable
    (Preorder.measurable_frestrictLe m).aemeasurable]
  have hcomp_prod :
      ∫ x in t, g x ∂(P.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) m)) =
        ∫ z in t ×ˢ Set.univ, φ z.2
          ∂((P.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) m)) ⊗ₘ (κ m)) := by
    have hint_cp : Integrable (fun z : (Π _ : Finset.Iic m, ℝ) × ℝ ↦ φ z.2)
        ((P.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) m)) ⊗ₘ (κ m)) :=
      (φ.compContinuous ⟨Prod.snd, continuous_snd⟩).integrable _
    rw [Measure.setIntegral_compProd (f := fun z : (Π _ : Finset.Iic m, ℝ) × ℝ ↦ φ z.2)
      ht MeasurableSet.univ hint_cp.integrableOn]
    refine setIntegral_congr_fun ht fun x _ ↦ ?_
    rw [setIntegral_univ]
  rw [hcomp_prod,
    ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    setIntegral_map (f := fun z : (Π _ : Finset.Iic m, ℝ) × ℝ ↦ φ z.2)
      (ht.prod MeasurableSet.univ)
      (φ.continuous.comp continuous_snd).aestronglyMeasurable
      (Measurable.prodMk (Preorder.measurable_frestrictLe m)
        (measurable_pi_apply (m + 1))).aemeasurable]
  have hpre : (fun ω : CanonicalSpace ↦
      (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) m ω, ω (m + 1))) ⁻¹'
      (t ×ˢ Set.univ) = Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) m ⁻¹' t := by ext ω; simp
  rw [hpre]; rfl

/-- **Proposition 2.1 (upper bound, eq. `(2.2)`)**: For every `P ∈ canonicalLawSet 𝓟_seq`,
`φ : ℝ →ᵇ ℝ`, and `i : ℕ`, `E_P[φ(X_i) | ℱ_{i-1}] ≤ 𝔼^𝓟[φ(X_i)]` `P`-almost surely. -/
theorem condExp_canonicalRV_le_upperExpectation
    {𝓟_seq : ℕ → Set (Measure ℝ)}
    (hne : ∀ j, (𝓟_seq j).Nonempty)
    (hprob : ∀ j, ∀ μ ∈ 𝓟_seq j, IsProbabilityMeasure μ)
    {P : Measure CanonicalSpace} (hP : P ∈ canonicalLawSet 𝓟_seq)
    (φ : ℝ →ᵇ ℝ) (i : ℕ) :
    MeasureTheory.condExp (canonicalFiltration i) P (fun ω ↦ φ (canonicalRV i ω)) ≤ᵐ[P]
      fun _ ↦ ProbabilityTheory.upperExpectation (canonicalLawSet 𝓟_seq)
        (fun ω ↦ φ (canonicalRV i ω)) := by
  have h𝓟_prob : ∀ Q ∈ canonicalLawSet 𝓟_seq, IsProbabilityMeasure Q :=
    fun _ hQ ↦ isProbabilityMeasure_of_mem_canonicalLawSet hQ
  have hbdd : BddAbove ((fun Q : Measure CanonicalSpace ↦
      ∫ ω, φ (canonicalRV i ω) ∂Q) '' canonicalLawSet 𝓟_seq) := by
    refine ⟨‖φ‖, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    dsimp only
    have := h𝓟_prob Q hQ
    let ψ : CanonicalSpace →ᵇ ℝ := φ.compContinuous ⟨canonicalRV i, continuous_apply i⟩
    have h1 : ∫ ω, φ (canonicalRV i ω) ∂Q = ∫ ω, ψ ω ∂Q := rfl
    rw [h1]
    exact (le_abs_self _).trans ((abs_integral_bcf_le_norm Q ψ).trans
      (BoundedContinuousFunction.norm_compContinuous_le φ ⟨canonicalRV i, continuous_apply i⟩))
  obtain ⟨μ₀, hμ₀_prob, κ, hκ_markov, hμ₀_mem, hκ_mem, rfl⟩ := hP
  cases i with
  | zero =>
    filter_upwards [condExp_canonicalFiltration_zero_trajMeasure μ₀ κ φ] with ω hω
    rw [hω]
    exact le_upperExpectation_of_mem hbdd (trajMeasure_mem_canonicalLawSet hμ₀_mem hκ_mem)
  | succ m =>
    filter_upwards [condExp_canonicalFiltration_succ_trajMeasure μ₀ κ φ m] with ω hω
    rw [hω]
    let ν := κ m (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) m ω)
    have hν_mem : ν ∈ 𝓟_seq (m + 1) := hκ_mem m _
    have hν_prob : IsProbabilityMeasure ν := hprob (m + 1) ν hν_mem
    let μ₀' : Measure ℝ := (hne 0).some
    have hμ₀'_mem : μ₀' ∈ 𝓟_seq 0 := (hne 0).some_mem
    have hμ₀'_prob : IsProbabilityMeasure μ₀' := hprob 0 μ₀' hμ₀'_mem
    let κ' : (j : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic j, ℝ) ℝ :=
      fun j ↦ ProbabilityTheory.Kernel.const (Π _ : Finset.Iic j, ℝ)
        (if j = m then ν else (hne (j + 1)).some)
    have hκ'_mem : ∀ (j : ℕ) (x : Π _ : Finset.Iic j, ℝ), κ' j x ∈ 𝓟_seq (j + 1) := by
      intro j x
      dsimp only [κ']
      rw [ProbabilityTheory.Kernel.const_apply]
      split_ifs with hjm
      · subst hjm; exact hν_mem
      · exact (hne (j + 1)).some_mem
    have hκ'_markov : ∀ j, ProbabilityTheory.IsMarkovKernel (κ' j) := fun j ↦ by
      have hprob_j : IsProbabilityMeasure (if j = m then ν else (hne (j + 1)).some) := by
        split_ifs with hjm
        · subst hjm; exact hν_prob
        · exact hprob (j + 1) _ (hne (j + 1)).some_mem
      dsimp only [κ']; infer_instance
    let Q := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀' κ'
    have hQ_mem : Q ∈ canonicalLawSet 𝓟_seq :=
      trajMeasure_mem_canonicalLawSet hμ₀'_mem hκ'_mem
    have hQ_marg : Q.map (canonicalRV (m + 1)) = ν := by
      have h1 : Q = (ProbabilityTheory.Kernel.traj (X := fun _ : ℕ ↦ ℝ) κ' 0) ∘ₘ
          (μ₀'.map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℝ)).symm) := rfl
      have h2 : canonicalRV (m + 1) = fun y : CanonicalSpace ↦ y (m + 1) := rfl
      rw [h1, h2, Measure.map_comp _ _ (measurable_pi_apply (m + 1)),
        ← ProbabilityTheory.Kernel.traj_comp_partialTraj (Nat.zero_le m),
        ProbabilityTheory.Kernel.map_comp, ProbabilityTheory.Kernel.map_traj_succ_self,
        ← Measure.comp_assoc]
      refine Measure.ext fun s hs ↦ ?_
      rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
      have hκ'm : ∀ x, κ' m x s = ν s := fun x ↦ by simp [κ']
      simp_rw [hκ'm]
      rw [lintegral_const, measure_univ, mul_one]
    have hint_eq : ∫ y, φ y ∂ν = ∫ ω', φ (canonicalRV (m + 1) ω') ∂Q := by
      rw [← hQ_marg, integral_map (measurable_canonicalRV (m + 1)).aemeasurable
        φ.continuous.aestronglyMeasurable]
    rw [hint_eq]
    exact le_upperExpectation_of_mem hbdd hQ_mem

/-- **Proposition 2.1 (lower bound, eq. `(2.2)`)**: For every `P ∈ canonicalLawSet 𝓟_seq`,
`φ : ℝ →ᵇ ℝ`, and `i : ℕ`, `-𝔼^𝓟[-φ(X_i)] ≤ E_P[φ(X_i) | ℱ_{i-1}]` `P`-almost surely. -/
theorem neg_upperExpectation_neg_le_condExp_canonicalRV
    {𝓟_seq : ℕ → Set (Measure ℝ)}
    (hne : ∀ j, (𝓟_seq j).Nonempty)
    (hprob : ∀ j, ∀ μ ∈ 𝓟_seq j, IsProbabilityMeasure μ)
    {P : Measure CanonicalSpace} (hP : P ∈ canonicalLawSet 𝓟_seq)
    (φ : ℝ →ᵇ ℝ) (i : ℕ) :
    (fun _ ↦ -ProbabilityTheory.upperExpectation (canonicalLawSet 𝓟_seq)
      (fun ω ↦ -φ (canonicalRV i ω))) ≤ᵐ[P]
      MeasureTheory.condExp (canonicalFiltration i) P (fun ω ↦ φ (canonicalRV i ω)) := by
  have hub := condExp_canonicalRV_le_upperExpectation hne hprob hP (-φ) i
  filter_upwards [hub, condExp_neg (fun ω ↦ φ (canonicalRV i ω)) (canonicalFiltration i)]
    with ω h1 h2
  have hneg_fn : (fun ω' ↦ (-φ) (canonicalRV i ω')) = -(fun ω' ↦ φ (canonicalRV i ω')) := rfl
  rw [hneg_fn, h2] at h1
  exact neg_le.mp h1

end ConditionalExpectationBounds

end Papers.arxiv_2106_00902

end
