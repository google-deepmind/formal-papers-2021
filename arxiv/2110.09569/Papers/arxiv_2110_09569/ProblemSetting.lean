module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodore P. Papalexopoulos, Christian
   Tjandraatmadja, Ross Anderson, Juan Pablo Vielma, and David Belanger, "Constrained Discrete
   Black-Box Optimization using Mixed-Integer Programming", arXiv:2110.09569 (v3),
   https://arxiv.org/abs/2110.09569. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Tactic.Linarith

/-!
# Black-Box Optimization Problem Setting, MILP Exactness, Primal Gap, and Hypercube Corners

Formalizes the discrete black-box optimization setting, model-based optimization (MBO) trajectory
properties, MILP acquisition exactness and dual-bound suboptimality guarantees, the MINLPLib primal
gap metric, and the extreme-point characterization of binary points as corners of the unit
hypercube from `arXiv:2110.09569v3`.

## Main declarations

- **Black-box optimization & MBO trajectory**: `Papers.arxiv_2110_09569.IsDomainIndicator`,
  `Papers.arxiv_2110_09569.domainOfIndicator`, `Papers.arxiv_2110_09569.IsBlackBoxOpt`,
  `Papers.arxiv_2110_09569.exists_isBlackBoxOpt_of_nonempty`,
  `Papers.arxiv_2110_09569.sampledSet`, `Papers.arxiv_2110_09569.dataset`,
  `Papers.arxiv_2110_09569.bestObservedReward`, `Papers.arxiv_2110_09569.IsAcquisitionOpt`,
  `Papers.arxiv_2110_09569.exists_isAcquisitionOpt_of_nonempty`,
  `Papers.arxiv_2110_09569.trajectory_noRepeat_of_budget`,
  `Papers.arxiv_2110_09569.trajectory_noRepeat`,
  `Papers.arxiv_2110_09569.trajectory_budget_le_card`,
  `Papers.arxiv_2110_09569.trajectory_budget_le_prod_card`,
  `Papers.arxiv_2110_09569.trajectory_noRepeat_fin_two_witness`.
- **MILP exactness & dual-bound guarantees**: `Papers.arxiv_2110_09569.IsExactMilpFormulation`,
  `Papers.arxiv_2110_09569.IsExactMilpFormulation.isMaxOn_of_milp_opt`,
  `Papers.arxiv_2110_09569.IsExactMilpFormulation.isMaxOn_of_milp_opt_of_eq`,
  `Papers.arxiv_2110_09569.IsExactMilpFormulation.suboptimality_le_dualGap`,
  `Papers.arxiv_2110_09569.IsExactMilpFormulation.suboptimality_le_lpRelaxationGap`,
  `Papers.arxiv_2110_09569.fin_two_optimal_with_strict_dualGap_witness`.
- **MINLPLib primal gap**: `Papers.arxiv_2110_09569.primalGap`,
  `Papers.arxiv_2110_09569.primalGap_nonneg`, `Papers.arxiv_2110_09569.primalGap_le_one`,
  `Papers.arxiv_2110_09569.primalGap_self`, `Papers.arxiv_2110_09569.primalGap_comm`,
  `Papers.arxiv_2110_09569.primalGap_eq_zero_iff`,
  `Papers.arxiv_2110_09569.primalGap_of_mul_neg`,
  `Papers.arxiv_2110_09569.primalGap_zero_left`,
  `Papers.arxiv_2110_09569.primalGap_zero_right`,
  `Papers.arxiv_2110_09569.primalGap_antitone_of_nonneg`,
  `Papers.arxiv_2110_09569.primalGap_witnesses`.
- **Hypercube corners**: `Papers.arxiv_2110_09569.extremePoints_Icc_zero_one`,
  `Papers.arxiv_2110_09569.extremePoints_unitBoxVec`,
  `Papers.arxiv_2110_09569.mem_extremePoints_unitBoxVec_iff`,
  `Papers.arxiv_2110_09569.hypercube_fin_two_corner_witnesses`.

## Source correspondence

Corresponds to `ms.tex` (`arXiv:2110.09569v3`):
- Algorithm 1 (`\label{alg:generic_MBO}`, Section 2.1), Section 3.1 (`\label{sec:problem_setting}`,
  `\label{eq:bb_problem}`), and Section 3.3 (`\label{eq:inner_problem}`): discrete black-box
  optimization domain `Ω`, Boolean domain indicator `hΩ`, global optimum `IsBlackBoxOpt`, sampled
  sets `sampledSet`, dataset `dataset`, guarded best observed reward `bestObservedReward`,
  acquisition optimality `IsAcquisitionOpt`, and the no-repeat trajectory theorems.
- Section 3.4 (`\label{sec:algo_guarantees}`): exact MILP formulation `IsExactMilpFormulation`,
  inner-loop global optimality `isMaxOn_of_milp_opt`, dual-bound suboptimality inequality
  `suboptimality_le_dualGap`, LP-relaxation dual bound `suboptimality_le_lpRelaxationGap`, and the
  `Fin 2` witness illustrating that a strict dual gap on timeout does not imply suboptimality.
- Section 5 (`\label{sec:minlp}`): MINLPLib `primalGap` and its basic metric/order properties.
- Appendix D (`\label{sec:appendix_binary_vs_integer}`): unit-hypercube corner characterization
  `extremePoints_unitBoxVec` and the `Fin 2` midpoint `(1 / 2, 1 / 2)` sharpness witness.
-/

@[expose] public section

open Optimization

namespace Papers.arxiv_2110_09569

/-! ### Black-box optimization & MBO trajectory -/

section ProblemSetting

/-- Compatibility predicate asserting that a Boolean indicator `hΩ` decides membership in `Ω`. -/
def IsDomainIndicator {ι : Type*} {α : ι → Type*} (Ω : Set (∀ i, α i))
    (hΩ : (∀ i, α i) → Bool) : Prop :=
  ∀ x, hΩ x = true ↔ x ∈ Ω

lemma isDomainIndicator_def {ι : Type*} {α : ι → Type*} (Ω : Set (∀ i, α i))
    (hΩ : (∀ i, α i) → Bool) :
    IsDomainIndicator Ω hΩ = (∀ x, hΩ x = true ↔ x ∈ Ω) := rfl

@[simp, grind =]
lemma isDomainIndicator_iff {ι : Type*} {α : ι → Type*} {Ω : Set (∀ i, α i)}
    {hΩ : (∀ i, α i) → Bool} :
    IsDomainIndicator Ω hΩ ↔ ∀ x, hΩ x = true ↔ x ∈ Ω := Iff.rfl

/-- The subset `{x | hΩ x = true}` cut out by a Boolean domain indicator `hΩ`. -/
def domainOfIndicator {ι : Type*} {α : ι → Type*} (hΩ : (∀ i, α i) → Bool) :
    Set (∀ i, α i) :=
  {x | hΩ x = true}

lemma domainOfIndicator_def {ι : Type*} {α : ι → Type*} (hΩ : (∀ i, α i) → Bool) :
    domainOfIndicator hΩ = {x | hΩ x = true} := rfl

@[simp, grind =]
lemma mem_domainOfIndicator_iff {ι : Type*} {α : ι → Type*} {hΩ : (∀ i, α i) → Bool}
    {x : ∀ i, α i} :
    x ∈ domainOfIndicator hΩ ↔ hΩ x = true := Iff.rfl

/-- Every Boolean indicator `hΩ` is compatible with `domainOfIndicator hΩ`. -/
theorem isDomainIndicator_domainOfIndicator {ι : Type*} {α : ι → Type*}
    (hΩ : (∀ i, α i) → Bool) :
    IsDomainIndicator (domainOfIndicator hΩ) hΩ :=
  fun _ ↦ Iff.rfl

/-- If `hΩ` is compatible with `Ω`, then `Ω = domainOfIndicator hΩ`. -/
theorem IsDomainIndicator.eq_domainOfIndicator {ι : Type*} {α : ι → Type*}
    {Ω : Set (∀ i, α i)} {hΩ : (∀ i, α i) → Bool} (h : IsDomainIndicator Ω hΩ) :
    Ω = domainOfIndicator hΩ :=
  Set.ext fun x ↦ (h x).symm

/-- Every subset `Ω` of `∀ i, α i` admits a (classical) compatible Boolean indicator `hΩ`. -/
theorem exists_isDomainIndicator {ι : Type*} {α : ι → Type*} (Ω : Set (∀ i, α i)) :
    ∃ hΩ : (∀ i, α i) → Bool, IsDomainIndicator Ω hΩ := by
  classical
  exact ⟨fun x ↦ decide (x ∈ Ω), fun x ↦ by simp⟩

/-- `xStar` is a global maximizer of `f` over `Ω`. -/
def IsBlackBoxOpt {X : Type*} (Ω : Set X) (f : X → ℝ) (xStar : X) : Prop :=
  xStar ∈ Ω ∧ ∀ x ∈ Ω, f x ≤ f xStar

lemma isBlackBoxOpt_def {X : Type*} (Ω : Set X) (f : X → ℝ) (xStar : X) :
    IsBlackBoxOpt Ω f xStar = (xStar ∈ Ω ∧ ∀ x ∈ Ω, f x ≤ f xStar) := rfl

@[simp, grind =]
lemma isBlackBoxOpt_iff {X : Type*} {Ω : Set X} {f : X → ℝ} {xStar : X} :
    IsBlackBoxOpt Ω f xStar ↔ xStar ∈ Ω ∧ ∀ x ∈ Ω, f x ≤ f xStar := Iff.rfl

/-- `IsBlackBoxOpt Ω f xStar` is equivalent to `xStar ∈ Ω ∧ IsMaxOn f Ω xStar`. -/
theorem isBlackBoxOpt_iff_mem_and_isMaxOn {X : Type*} {Ω : Set X} {f : X → ℝ} {xStar : X} :
    IsBlackBoxOpt Ω f xStar ↔ xStar ∈ Ω ∧ IsMaxOn f Ω xStar :=
  Iff.rfl

/-- Rewriting `IsBlackBoxOpt` in terms of a compatible Boolean indicator `hΩ`. -/
theorem IsDomainIndicator.isBlackBoxOpt_iff {ι : Type*} {α : ι → Type*}
    {Ω : Set (∀ i, α i)} {hΩ : (∀ i, α i) → Bool} (hInd : IsDomainIndicator Ω hΩ)
    {f : (∀ i, α i) → ℝ} {xStar : ∀ i, α i} :
    IsBlackBoxOpt Ω f xStar ↔ hΩ xStar = true ∧ ∀ x, hΩ x = true → f x ≤ f xStar := by
  constructor
  · rintro ⟨hxStar, hMax⟩
    exact ⟨(hInd xStar).mpr hxStar, fun x hx ↦ hMax x ((hInd x).mp hx)⟩
  · rintro ⟨hxStar, hMax⟩
    exact ⟨(hInd xStar).mp hxStar, fun x hx ↦ hMax x ((hInd x).mpr hx)⟩

/-- Every nonempty finite set `Ω` attains a global maximum of any real-valued objective `f`. -/
theorem exists_isBlackBoxOpt_of_finite {X : Type*} {Ω : Set X} (hFin : Ω.Finite)
    (hNe : Ω.Nonempty) (f : X → ℝ) :
    ∃ xStar, IsBlackBoxOpt Ω f xStar := by
  classical
  obtain ⟨xStar, hxMem, hxMax⟩ :=
    Finset.exists_max_image hFin.toFinset f (hFin.toFinset_nonempty.mpr hNe)
  exact ⟨xStar, hFin.mem_toFinset.mp hxMem, fun x hx ↦ hxMax x (hFin.mem_toFinset.mpr hx)⟩

/-- Every nonempty domain `Ω` in a finite product space `∀ i, α i` attains a global maximum of
any real-valued black-box objective `f`. -/
theorem exists_isBlackBoxOpt_of_nonempty {ι : Type*} {α : ι → Type*}
    [Finite ι] [∀ i, Finite (α i)] {Ω : Set (∀ i, α i)} (hNe : Ω.Nonempty)
    (f : (∀ i, α i) → ℝ) :
    ∃ xStar, IsBlackBoxOpt Ω f xStar :=
  exists_isBlackBoxOpt_of_finite (Set.toFinite Ω) hNe f

/-- The finite set of points queried by `xSeq` during the first `t` steps (`Finset.range t`). -/
noncomputable def sampledSet {ι : Type*} {α : ι → Type*}
    (xSeq : ℕ → ∀ i, α i) (t : ℕ) : Finset (∀ i, α i) :=
  @Finset.image ℕ (∀ i, α i) (Classical.decEq _) xSeq (Finset.range t)

lemma sampledSet_def {ι : Type*} {α : ι → Type*} (xSeq : ℕ → ∀ i, α i) (t : ℕ) :
    sampledSet xSeq t =
      @Finset.image ℕ (∀ i, α i) (Classical.decEq _) xSeq (Finset.range t) := rfl

@[simp, grind =]
lemma mem_sampledSet_iff {ι : Type*} {α : ι → Type*} {xSeq : ℕ → ∀ i, α i} {t : ℕ}
    {x : ∀ i, α i} :
    x ∈ sampledSet xSeq t ↔ ∃ k < t, xSeq k = x := by
  classical
  simp [sampledSet]

/-- At `t = 0`, no points have been queried yet. -/
@[simp]
lemma sampledSet_zero {ι : Type*} {α : ι → Type*} (xSeq : ℕ → ∀ i, α i) :
    sampledSet xSeq 0 = ∅ := by
  ext x; simp

/-- `sampledSet` is monotone in the step count `t`. -/
theorem sampledSet_mono {ι : Type*} {α : ι → Type*} (xSeq : ℕ → ∀ i, α i)
    {s t : ℕ} (hst : s ≤ t) :
    sampledSet xSeq s ⊆ sampledSet xSeq t := by
  intro x hx
  rcases mem_sampledSet_iff.mp hx with ⟨k, hks, rfl⟩
  exact mem_sampledSet_iff.mpr ⟨k, lt_of_lt_of_le hks hst, rfl⟩

/-- The cardinality of `sampledSet xSeq t` is at most `t`. -/
theorem sampledSet_card_le {ι : Type*} {α : ι → Type*} (xSeq : ℕ → ∀ i, α i) (t : ℕ) :
    (sampledSet xSeq t).card ≤ t := by
  classical
  simpa [sampledSet] using
    (Finset.card_image_le (f := xSeq) (s := Finset.range t)).trans_eq (Finset.card_range t)

/-- If `xSeq` is injective on `Finset.range t`, then `(sampledSet xSeq t).card = t`. -/
theorem sampledSet_card_eq_of_injOn {ι : Type*} {α : ι → Type*} {xSeq : ℕ → ∀ i, α i} {t : ℕ}
    (hInj : Set.InjOn xSeq (Finset.range t)) :
    (sampledSet xSeq t).card = t := by
  classical
  change (@Finset.image ℕ (∀ i, α i) (Classical.decEq _) xSeq (Finset.range t)).card = t
  rw [Finset.card_image_of_injOn hInj, Finset.card_range]

/-- The observed dataset of input-reward pairs `(x_k, f (x_k))` over `k ∈ Finset.range t`. -/
noncomputable def dataset {ι : Type*} {α : ι → Type*}
    (xSeq : ℕ → ∀ i, α i) (f : (∀ i, α i) → ℝ) (t : ℕ) : Finset ((∀ i, α i) × ℝ) :=
  @Finset.image ℕ ((∀ i, α i) × ℝ) (Classical.decEq _)
    (fun k ↦ (xSeq k, f (xSeq k))) (Finset.range t)

lemma dataset_def {ι : Type*} {α : ι → Type*} (xSeq : ℕ → ∀ i, α i)
    (f : (∀ i, α i) → ℝ) (t : ℕ) :
    dataset xSeq f t =
      @Finset.image ℕ ((∀ i, α i) × ℝ) (Classical.decEq _)
        (fun k ↦ (xSeq k, f (xSeq k))) (Finset.range t) := rfl

@[simp, grind =]
lemma mem_dataset_iff {ι : Type*} {α : ι → Type*} {xSeq : ℕ → ∀ i, α i}
    {f : (∀ i, α i) → ℝ} {t : ℕ} {p : (∀ i, α i) × ℝ} :
    p ∈ dataset xSeq f t ↔ ∃ k < t, (xSeq k, f (xSeq k)) = p := by
  classical
  simp [dataset]

/-- At `t = 0`, the observed dataset is empty. -/
@[simp]
lemma dataset_zero {ι : Type*} {α : ι → Type*} (xSeq : ℕ → ∀ i, α i)
    (f : (∀ i, α i) → ℝ) :
    dataset xSeq f 0 = ∅ := by
  ext p; simp

/-- `x` belongs to `sampledSet xSeq t` if and only if `(x, y)` appears in `dataset xSeq f t` for
some `y`. -/
theorem mem_sampledSet_iff_exists_mem_dataset {ι : Type*} {α : ι → Type*}
    {xSeq : ℕ → ∀ i, α i} {f : (∀ i, α i) → ℝ} {t : ℕ} {x : ∀ i, α i} :
    x ∈ sampledSet xSeq t ↔ ∃ y, (x, y) ∈ dataset xSeq f t := by
  simp only [mem_sampledSet_iff, mem_dataset_iff, Prod.mk.injEq]
  exact ⟨fun ⟨k, hk, hkx⟩ ↦ ⟨f (xSeq k), k, hk, hkx, rfl⟩,
    fun ⟨_, k, hk, hkx, _⟩ ↦ ⟨k, hk, hkx⟩⟩

/-- The maximum observed reward over the first `N` queries, explicitly guarded by `0 < N`. -/
noncomputable def bestObservedReward {ι : Type*} {α : ι → Type*}
    (xSeq : ℕ → ∀ i, α i) (f : (∀ i, α i) → ℝ) (N : ℕ) (hN : 0 < N) : ℝ :=
  (Finset.range N).sup' ⟨0, Finset.mem_range.mpr hN⟩ (fun k ↦ f (xSeq k))

lemma bestObservedReward_def {ι : Type*} {α : ι → Type*} (xSeq : ℕ → ∀ i, α i)
    (f : (∀ i, α i) → ℝ) (N : ℕ) (hN : 0 < N) :
    bestObservedReward xSeq f N hN =
      (Finset.range N).sup' ⟨0, Finset.mem_range.mpr hN⟩ (fun k ↦ f (xSeq k)) := rfl

@[simp, grind =]
lemma bestObservedReward_apply {ι : Type*} {α : ι → Type*} (xSeq : ℕ → ∀ i, α i)
    (f : (∀ i, α i) → ℝ) (N : ℕ) (hN : 0 < N) :
    bestObservedReward xSeq f N hN =
      (Finset.range N).sup' ⟨0, Finset.mem_range.mpr hN⟩ (fun k ↦ f (xSeq k)) := rfl

/-- Every queried value `f (xSeq k)` for `k < N` is bounded above by `bestObservedReward`. -/
theorem le_bestObservedReward_of_lt {ι : Type*} {α : ι → Type*} {xSeq : ℕ → ∀ i, α i}
    {f : (∀ i, α i) → ℝ} {N k : ℕ} (hN : 0 < N) (hk : k < N) :
    f (xSeq k) ≤ bestObservedReward xSeq f N hN :=
  Finset.le_sup' (fun j ↦ f (xSeq j)) (Finset.mem_range.mpr hk)

/-- `bestObservedReward` is attained at some step `k < N`. -/
theorem exists_lt_eq_bestObservedReward {ι : Type*} {α : ι → Type*} {xSeq : ℕ → ∀ i, α i}
    {f : (∀ i, α i) → ℝ} {N : ℕ} (hN : 0 < N) :
    ∃ k < N, f (xSeq k) = bestObservedReward xSeq f N hN := by
  obtain ⟨k, hkMem, hkEq⟩ :=
    Finset.exists_mem_eq_sup' ⟨0, Finset.mem_range.mpr hN⟩ (fun j ↦ f (xSeq j))
  exact ⟨k, Finset.mem_range.mp hkMem, hkEq.symm⟩

/-- `bestObservedReward ≤ b` holds if and only if every observed reward `f (xSeq k)` (`k < N`) is
at most `b`. -/
theorem bestObservedReward_le_iff {ι : Type*} {α : ι → Type*} {xSeq : ℕ → ∀ i, α i}
    {f : (∀ i, α i) → ℝ} {N : ℕ} (hN : 0 < N) {b : ℝ} :
    bestObservedReward xSeq f N hN ≤ b ↔ ∀ k < N, f (xSeq k) ≤ b := by
  rw [bestObservedReward_apply]
  exact ⟨fun h k hk ↦ (Finset.le_sup' (fun j ↦ f (xSeq j)) (Finset.mem_range.mpr hk)).trans h,
    fun h ↦ Finset.sup'_le _ _ fun k hk ↦ h k (Finset.mem_range.mp hk)⟩

/-- `bestObservedReward` is monotone nondecreasing in the query budget `N`. -/
theorem bestObservedReward_mono {ι : Type*} {α : ι → Type*} (xSeq : ℕ → ∀ i, α i)
    (f : (∀ i, α i) → ℝ) {N₁ N₂ : ℕ} (h1 : 0 < N₁) (h12 : N₁ ≤ N₂) :
    bestObservedReward xSeq f N₁ h1 ≤ bestObservedReward xSeq f N₂ (lt_of_lt_of_le h1 h12) :=
  (bestObservedReward_le_iff h1).mpr fun _ hk ↦
    le_bestObservedReward_of_lt (lt_of_lt_of_le h1 h12) (lt_of_lt_of_le hk h12)

/-- Every observed pair `(x, y) ∈ dataset xSeq f N` has reward `y ≤ bestObservedReward`. -/
theorem mem_dataset_le_bestObservedReward {ι : Type*} {α : ι → Type*} {xSeq : ℕ → ∀ i, α i}
    {f : (∀ i, α i) → ℝ} {N : ℕ} (hN : 0 < N) {p : (∀ i, α i) × ℝ}
    (hp : p ∈ dataset xSeq f N) :
    p.2 ≤ bestObservedReward xSeq f N hN := by
  rcases mem_dataset_iff.mp hp with ⟨k, hk, hkp⟩
  rw [← hkp]
  exact le_bestObservedReward_of_lt hN hk

/-- Some pair `(x, y) ∈ dataset xSeq f N` attains `y = bestObservedReward`. -/
theorem exists_mem_dataset_eq_bestObservedReward {ι : Type*} {α : ι → Type*}
    {xSeq : ℕ → ∀ i, α i} {f : (∀ i, α i) → ℝ} {N : ℕ} (hN : 0 < N) :
    ∃ p ∈ dataset xSeq f N, p.2 = bestObservedReward xSeq f N hN := by
  obtain ⟨k, hk, hEq⟩ := exists_lt_eq_bestObservedReward (xSeq := xSeq) (f := f) hN
  exact ⟨(xSeq k, f (xSeq k)), mem_dataset_iff.mpr ⟨k, hk, rfl⟩, hEq⟩

/-- Whenever all queried points `xSeq k` (`k < N`) are feasible in `Ω`, `bestObservedReward` is at
most any global optimum `f xStar`. -/
theorem bestObservedReward_le_of_isBlackBoxOpt {ι : Type*} {α : ι → Type*}
    {Ω : Set (∀ i, α i)} {xSeq : ℕ → ∀ i, α i} {f : (∀ i, α i) → ℝ} {N : ℕ} (hN : 0 < N)
    (hMem : ∀ k < N, xSeq k ∈ Ω) {xStar : ∀ i, α i} (hOpt : IsBlackBoxOpt Ω f xStar) :
    bestObservedReward xSeq f N hN ≤ f xStar :=
  (bestObservedReward_le_iff hN).mpr fun k hk ↦ hOpt.2 (xSeq k) (hMem k hk)

/-- `xNext` is an optimal solution to the acquisition problem over the unsampled feasible region
`Ω \ X`. -/
def IsAcquisitionOpt {XType : Type*} (Ω : Set XType) (X : Finset XType)
    (fHat : XType → ℝ) (xNext : XType) : Prop :=
  xNext ∈ Ω ∧ xNext ∉ X ∧ ∀ x ∈ Ω, x ∉ X → fHat x ≤ fHat xNext

lemma isAcquisitionOpt_def {XType : Type*} (Ω : Set XType) (X : Finset XType)
    (fHat : XType → ℝ) (xNext : XType) :
    IsAcquisitionOpt Ω X fHat xNext =
      (xNext ∈ Ω ∧ xNext ∉ X ∧ ∀ x ∈ Ω, x ∉ X → fHat x ≤ fHat xNext) := rfl

@[simp, grind =]
lemma isAcquisitionOpt_iff {XType : Type*} {Ω : Set XType} {X : Finset XType}
    {fHat : XType → ℝ} {xNext : XType} :
    IsAcquisitionOpt Ω X fHat xNext ↔
      xNext ∈ Ω ∧ xNext ∉ X ∧ ∀ x ∈ Ω, x ∉ X → fHat x ≤ fHat xNext := Iff.rfl

/-- Acquisition optimality on `Ω` avoiding `X` is global black-box optimality on `Ω \ ↑X`. -/
theorem isAcquisitionOpt_iff_isBlackBoxOpt_sdiff {XType : Type*} {Ω : Set XType}
    {X : Finset XType} {fHat : XType → ℝ} {xNext : XType} :
    IsAcquisitionOpt Ω X fHat xNext ↔ IsBlackBoxOpt (Ω \ (X : Set XType)) fHat xNext := by
  simp only [isAcquisitionOpt_iff, isBlackBoxOpt_iff, Set.mem_sdiff, Finset.mem_coe]
  constructor
  · rintro ⟨hxΩ, hxX, hMax⟩
    exact ⟨⟨hxΩ, hxX⟩, fun x ⟨hxΩ', hxX'⟩ ↦ hMax x hxΩ' hxX'⟩
  · rintro ⟨⟨hxΩ, hxX⟩, hMax⟩
    exact ⟨hxΩ, hxX, fun x hxΩ' hxX' ↦ hMax x ⟨hxΩ', hxX'⟩⟩

/-- Rewriting `IsAcquisitionOpt` in terms of a compatible Boolean indicator `hΩ`. -/
theorem IsDomainIndicator.isAcquisitionOpt_iff {ι : Type*} {α : ι → Type*}
    {Ω : Set (∀ i, α i)} {hΩ : (∀ i, α i) → Bool} (hInd : IsDomainIndicator Ω hΩ)
    {X : Finset (∀ i, α i)} {fHat : (∀ i, α i) → ℝ} {xNext : ∀ i, α i} :
    IsAcquisitionOpt Ω X fHat xNext ↔
      hΩ xNext = true ∧ xNext ∉ X ∧ ∀ x, hΩ x = true → x ∉ X → fHat x ≤ fHat xNext := by
  constructor
  · rintro ⟨hxNext, hxX, hMax⟩
    exact ⟨(hInd xNext).mpr hxNext, hxX, fun x hx hxX' ↦ hMax x ((hInd x).mp hx) hxX'⟩
  · rintro ⟨hxNext, hxX, hMax⟩
    exact ⟨(hInd xNext).mp hxNext, hxX, fun x hx hxX' ↦ hMax x ((hInd x).mpr hx) hxX'⟩

/-- Whenever unsampled feasible points exist (`(Ω \ ↑X).Nonempty`), the acquisition subproblem over
a finite product domain attains a global maximizer. -/
theorem exists_isAcquisitionOpt_of_nonempty {ι : Type*} {α : ι → Type*}
    [Finite ι] [∀ i, Finite (α i)] {Ω : Set (∀ i, α i)} {X : Finset (∀ i, α i)}
    (hNe : (Ω \ (X : Set (∀ i, α i))).Nonempty) (fHat : (∀ i, α i) → ℝ) :
    ∃ xNext, IsAcquisitionOpt Ω X fHat xNext := by
  obtain ⟨xNext, hx⟩ := exists_isBlackBoxOpt_of_nonempty hNe fHat
  exact ⟨xNext, isAcquisitionOpt_iff_isBlackBoxOpt_sdiff.mpr hx⟩

/-- Finite-budget no-repeat trajectory theorem: if the first `n` points `xSeq` are pairwise
distinct inside `Ω` and every acquisition step `t` with `n ≤ t < N` solves
`IsAcquisitionOpt Ω (sampledSet xSeq t) (fHat t) (xSeq t)`, then all `N` queried points lie in
`Ω`, `xSeq` is injective on `Finset.range N`, `(sampledSet xSeq N).card = N`, and whenever
`0 < N`, `bestObservedReward xSeq f N hN ≤ f xStar` for every global optimum `xStar`. -/
theorem trajectory_noRepeat_of_budget {ι : Type*} {α : ι → Type*}
    {Ω : Set (∀ i, α i)} {xSeq : ℕ → ∀ i, α i} {fHat : ℕ → (∀ i, α i) → ℝ}
    (f : (∀ i, α i) → ℝ) {n N : ℕ} (hnN : n ≤ N)
    (hInitMem : ∀ k < n, xSeq k ∈ Ω)
    (hInitInj : Set.InjOn xSeq (Finset.range n))
    (hStep : ∀ t, n ≤ t → t < N → IsAcquisitionOpt Ω (sampledSet xSeq t) (fHat t) (xSeq t)) :
    (∀ k < N, xSeq k ∈ Ω) ∧
      Set.InjOn xSeq (Finset.range N) ∧
      (sampledSet xSeq N).card = N ∧
      ∀ (hN : 0 < N) {xStar}, IsBlackBoxOpt Ω f xStar →
        bestObservedReward xSeq f N hN ≤ f xStar := by
  have hAux : ∀ d : ℕ, n + d ≤ N →
      (∀ k < n + d, xSeq k ∈ Ω) ∧ Set.InjOn xSeq (Finset.range (n + d)) := by
    intro d
    induction d with
    | zero =>
      intro _
      exact ⟨by simpa using hInitMem, by simpa using hInitInj⟩
    | succ d ih =>
      intro hdN
      obtain ⟨ihMem, ihInj⟩ := ih (Nat.le_of_succ_le hdN)
      have hOpt := hStep (n + d) (Nat.le_add_right n d) hdN
      have hMem' : ∀ k < n + d + 1, xSeq k ∈ Ω := by
        intro k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkLt | rfl
        · exact ihMem k hkLt
        · exact hOpt.1
      have hInj' : Set.InjOn xSeq (Finset.range (n + d + 1)) := by
        intro a ha b hb hab
        simp only [Finset.coe_range, Set.mem_Iio] at ha hb
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with haLt | rfl
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hbLt | rfl
          · exact ihInj (Finset.mem_coe.mpr (Finset.mem_range.mpr haLt))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr hbLt)) hab
          · exfalso
            exact hOpt.2.1 (mem_sampledSet_iff.mpr ⟨a, haLt, hab⟩)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hbLt | rfl
          · exfalso
            exact hOpt.2.1 (mem_sampledSet_iff.mpr ⟨b, hbLt, hab.symm⟩)
          · rfl
      exact ⟨hMem', hInj'⟩
  obtain ⟨hMem, hInj⟩ := hAux (N - n) (by omega)
  rw [Nat.add_sub_of_le hnN] at hMem hInj
  exact ⟨hMem, hInj, sampledSet_card_eq_of_injOn hInj,
    fun hN _ hOpt ↦ bestObservedReward_le_of_isBlackBoxOpt hN hMem hOpt⟩

/-- Unbounded-horizon no-repeat trajectory theorem: if the initial `n` points `xSeq` are pairwise
distinct inside `Ω` and every acquisition step `t ≥ n` satisfies
`IsAcquisitionOpt Ω (sampledSet xSeq t) (fHat t) (xSeq t)`, then for every `N ≥ n`, all `N`
queried points lie in `Ω`, `xSeq` is injective on `Finset.range N`,
`(sampledSet xSeq N).card = N`, and whenever `0 < N`, `bestObservedReward xSeq f N hN ≤ f xStar`
for any `IsBlackBoxOpt Ω f xStar`. -/
theorem trajectory_noRepeat {ι : Type*} {α : ι → Type*}
    {Ω : Set (∀ i, α i)} {xSeq : ℕ → ∀ i, α i} {fHat : ℕ → (∀ i, α i) → ℝ}
    (f : (∀ i, α i) → ℝ) {n : ℕ}
    (hInitMem : ∀ k < n, xSeq k ∈ Ω)
    (hInitInj : Set.InjOn xSeq (Finset.range n))
    (hStep : ∀ t ≥ n, IsAcquisitionOpt Ω (sampledSet xSeq t) (fHat t) (xSeq t))
    {N : ℕ} (hnN : n ≤ N) :
    (∀ k < N, xSeq k ∈ Ω) ∧
      Set.InjOn xSeq (Finset.range N) ∧
      (sampledSet xSeq N).card = N ∧
      ∀ (hN : 0 < N) {xStar}, IsBlackBoxOpt Ω f xStar →
        bestObservedReward xSeq f N hN ≤ f xStar :=
  trajectory_noRepeat_of_budget f hnN hInitMem hInitInj fun t hnt _ ↦ hStep t hnt

/-- On a finite product domain `∀ i, α i`, any no-repeat trajectory of budget `N ≥ n` satisfies
`N ≤ (Set.toFinite Ω).toFinset.card`. -/
theorem trajectory_budget_le_card {ι : Type*} {α : ι → Type*}
    [Finite ι] [∀ i, Finite (α i)] {Ω : Set (∀ i, α i)}
    {xSeq : ℕ → ∀ i, α i} {fHat : ℕ → (∀ i, α i) → ℝ} {n N : ℕ} (hnN : n ≤ N)
    (hInitMem : ∀ k < n, xSeq k ∈ Ω)
    (hInitInj : Set.InjOn xSeq (Finset.range n))
    (hStep : ∀ t, n ≤ t → t < N → IsAcquisitionOpt Ω (sampledSet xSeq t) (fHat t) (xSeq t)) :
    N ≤ (Set.toFinite Ω).toFinset.card := by
  have hTraj := trajectory_noRepeat_of_budget (fun _ ↦ (0 : ℝ)) hnN hInitMem hInitInj hStep
  have hSub : sampledSet xSeq N ⊆ (Set.toFinite Ω).toFinset := by
    intro x hx
    rcases mem_sampledSet_iff.mp hx with ⟨k, hk, rfl⟩
    exact (Set.toFinite Ω).mem_toFinset.mpr (hTraj.1 k hk)
  rw [← hTraj.2.2.1]
  exact Finset.card_le_card hSub

/-- On a finite product domain `∀ i, α i`, any no-repeat trajectory of budget `N ≥ n` satisfies
`N ≤ ∏ i, Fintype.card (α i)`. -/
theorem trajectory_budget_le_prod_card {ι : Type*} {α : ι → Type*}
    [Fintype ι] [∀ i, Fintype (α i)] {Ω : Set (∀ i, α i)}
    {xSeq : ℕ → ∀ i, α i} {fHat : ℕ → (∀ i, α i) → ℝ} {n N : ℕ} (hnN : n ≤ N)
    (hInitMem : ∀ k < n, xSeq k ∈ Ω)
    (hInitInj : Set.InjOn xSeq (Finset.range n))
    (hStep : ∀ t, n ≤ t → t < N → IsAcquisitionOpt Ω (sampledSet xSeq t) (fHat t) (xSeq t)) :
    N ≤ ∏ i : ι, Fintype.card (α i) := by
  classical
  have hTraj := trajectory_noRepeat_of_budget (fun _ ↦ (0 : ℝ)) hnN hInitMem hInitInj hStep
  rw [← hTraj.2.2.1, ← Fintype.card_pi]
  exact Finset.card_le_univ _

/-- Concrete non-vacuity witness on `Fin 2 → Bool` for `trajectory_noRepeat_of_budget` with `n = 1`
and `N = 3`. -/
theorem trajectory_noRepeat_fin_two_witness :
    let Ω : Set (Fin 2 → Bool) := {x | ¬ (x 0 = true ∧ x 1 = true)}
    let xSeq : ℕ → Fin 2 → Bool := fun k i ↦
      if k = 0 then false else if k = 1 then decide (i = 0) else decide (i = 1)
    let fHat : ℕ → (Fin 2 → Bool) → ℝ := fun t x ↦
      if t = 1 then (if x 0 then 2 else 0) else (if x 1 then 3 else 0)
    let f : (Fin 2 → Bool) → ℝ := fun x ↦ (if x 0 then 2 else 0) + (if x 1 then 1 else 0)
    (∀ k < 1, xSeq k ∈ Ω) ∧
      Set.InjOn xSeq (Finset.range 1) ∧
      (∀ t, 1 ≤ t → t < 3 → IsAcquisitionOpt Ω (sampledSet xSeq t) (fHat t) (xSeq t)) ∧
      (sampledSet xSeq 3).card = 3 ∧
      bestObservedReward xSeq f 3 (by decide) = 2 := by
  dsimp only
  let Ω : Set (Fin 2 → Bool) := {x | ¬ (x 0 = true ∧ x 1 = true)}
  let xSeq : ℕ → Fin 2 → Bool := fun k i ↦
    if k = 0 then false else if k = 1 then decide (i = 0) else decide (i = 1)
  let fHat : ℕ → (Fin 2 → Bool) → ℝ := fun t x ↦
    if t = 1 then (if x 0 then 2 else 0) else (if x 1 then 3 else 0)
  let f : (Fin 2 → Bool) → ℝ := fun x ↦ (if x 0 then 2 else 0) + (if x 1 then 1 else 0)
  have hInitMem : ∀ k < 1, xSeq k ∈ Ω := by
    intro k hk
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    simp [Ω, xSeq]
  have hInitInj : Set.InjOn xSeq (Finset.range 1) := by
    intro a ha b hb _
    simp only [Finset.coe_range, Set.mem_Iio, Nat.lt_one_iff] at ha hb
    rw [ha, hb]
  have hStep : ∀ t, 1 ≤ t → t < 3 → IsAcquisitionOpt Ω (sampledSet xSeq t) (fHat t) (xSeq t) := by
    intro t ht1 ht3
    have ht12 : t = 1 ∨ t = 2 := by omega
    rcases ht12 with rfl | rfl
    · refine ⟨by simp [Ω, xSeq], ?_, ?_⟩
      · simp only [mem_sampledSet_iff, Nat.lt_one_iff, not_exists, not_and]
        intro k hk hEq
        subst hk
        have h0 := congrFun hEq 0
        simp [xSeq] at h0
      · intro x hxΩ _
        simp only [fHat, ↓reduceIte, xSeq]
        by_cases hx0 : x 0 = true <;> simp [hx0]
    · refine ⟨by simp [Ω, xSeq], ?_, ?_⟩
      · simp only [mem_sampledSet_iff, not_exists, not_and]
        intro k hk hEq
        have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl
        · have h1 := congrFun hEq 1
          simp [xSeq] at h1
        · have h0 := congrFun hEq 0
          simp [xSeq] at h0
      · intro x hxΩ hxX
        simp only [fHat, OfNat.ofNat_ne_one, ↓reduceIte, xSeq]
        by_cases hx1 : x 1 = true <;> simp [hx1]
  have hTraj := trajectory_noRepeat_of_budget f (by decide : 1 ≤ 3) hInitMem hInitInj hStep
  refine ⟨hInitMem, hInitInj, hStep, hTraj.2.2.1, ?_⟩
  apply le_antisymm
  · rw [bestObservedReward_le_iff]
    intro k hk
    have hk012 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk012 with rfl | rfl | rfl <;> dsimp [f, xSeq] <;> norm_num
  · simpa [f, xSeq] using le_bestObservedReward_of_lt (xSeq := xSeq) (f := f)
      (N := 3) (k := 1) (by decide) (by decide)

end ProblemSetting

/-! ### MILP exactness & optimality / dual-bound guarantees -/

section MilpGuarantees

/-- Exactness of an MILP formulation `M ⊆ Z × Aux` with objective `milpObj` for maximizing
`obj` over `S ⊆ X` under encoding `enc : X → Z`:
1. `enc` is injective;
2. `x ∈ S` iff `(enc x, a) ∈ M` for some auxiliary vector `a`;
3. every feasible `(z, a) ∈ M` decodes to some `x` with `enc x = z`;
4. `milpObj (enc x, a) = obj x` whenever `(enc x, a) ∈ M`. -/
def IsExactMilpFormulation {X Z Aux : Type*} (S : Set X) (obj : X → ℝ)
    (M : Set (Z × Aux)) (enc : X → Z) (milpObj : Z × Aux → ℝ) : Prop :=
  Function.Injective enc ∧
    (∀ x, x ∈ S ↔ ∃ a, (enc x, a) ∈ M) ∧
    (∀ z a, (z, a) ∈ M → ∃ x, enc x = z) ∧
    (∀ x a, (enc x, a) ∈ M → milpObj (enc x, a) = obj x)

lemma isExactMilpFormulation_def {X Z Aux : Type*} (S : Set X) (obj : X → ℝ)
    (M : Set (Z × Aux)) (enc : X → Z) (milpObj : Z × Aux → ℝ) :
    IsExactMilpFormulation S obj M enc milpObj =
      (Function.Injective enc ∧
        (∀ x, x ∈ S ↔ ∃ a, (enc x, a) ∈ M) ∧
        (∀ z a, (z, a) ∈ M → ∃ x, enc x = z) ∧
        (∀ x a, (enc x, a) ∈ M → milpObj (enc x, a) = obj x)) := rfl

@[simp, grind =]
lemma isExactMilpFormulation_iff {X Z Aux : Type*} {S : Set X} {obj : X → ℝ}
    {M : Set (Z × Aux)} {enc : X → Z} {milpObj : Z × Aux → ℝ} :
    IsExactMilpFormulation S obj M enc milpObj ↔
      Function.Injective enc ∧
        (∀ x, x ∈ S ↔ ∃ a, (enc x, a) ∈ M) ∧
        (∀ z a, (z, a) ∈ M → ∃ x, enc x = z) ∧
        (∀ x a, (enc x, a) ∈ M → milpObj (enc x, a) = obj x) := Iff.rfl

/-- Decoding lemma: every feasible `(z, a) ∈ M` in an exact MILP formulation decodes uniquely to
some `x ∈ S` with `enc x = z` and `obj x = milpObj (z, a)`. -/
theorem IsExactMilpFormulation.existsUnique_decode {X Z Aux : Type*} {S : Set X} {obj : X → ℝ}
    {M : Set (Z × Aux)} {enc : X → Z} {milpObj : Z × Aux → ℝ}
    (hExact : IsExactMilpFormulation S obj M enc milpObj)
    {z : Z} {a : Aux} (hMem : (z, a) ∈ M) :
    ∃! x : X, x ∈ S ∧ enc x = z ∧ obj x = milpObj (z, a) := by
  obtain ⟨x, hxEnc⟩ := hExact.2.2.1 z a hMem
  have hxMemM : (enc x, a) ∈ M := by simpa [hxEnc] using hMem
  have hxS : x ∈ S := (hExact.2.1 x).mpr ⟨a, hxMemM⟩
  have hxObj : obj x = milpObj (z, a) := by
    simpa [hxEnc] using (hExact.2.2.2 x a hxMemM).symm
  refine ⟨x, ⟨hxS, hxEnc, hxObj⟩, fun y hy ↦ ?_⟩
  exact hExact.1 (hy.2.1.trans hxEnc.symm)

/-- If `(zStar, aStar) ∈ M` maximizes `milpObj` on an exact MILP formulation `M`, then its decoded
point `xStar` lies in `S`, maximizes `obj` over `S`, and satisfies
`obj xStar = milpObj (zStar, aStar)`. -/
theorem IsExactMilpFormulation.isMaxOn_of_milp_opt {X Z Aux : Type*} {S : Set X} {obj : X → ℝ}
    {M : Set (Z × Aux)} {enc : X → Z} {milpObj : Z × Aux → ℝ}
    (hExact : IsExactMilpFormulation S obj M enc milpObj)
    {zStar : Z} {aStar : Aux} (hMem : (zStar, aStar) ∈ M)
    (hMax : IsMaxOn milpObj M (zStar, aStar)) :
    ∃ xStar ∈ S, enc xStar = zStar ∧ IsMaxOn obj S xStar ∧ obj xStar = milpObj (zStar, aStar) := by
  obtain ⟨xStar, ⟨hxS, hxEnc, hxObj⟩, _⟩ := hExact.existsUnique_decode hMem
  refine ⟨xStar, hxS, hxEnc, fun x hx ↦ ?_, hxObj⟩
  obtain ⟨a, ha⟩ := (hExact.2.1 x).mp hx
  calc
    obj x = milpObj (enc x, a) := (hExact.2.2.2 x a ha).symm
    _ ≤ milpObj (zStar, aStar) := hMax ha
    _ = obj xStar := hxObj.symm

/-- Direct-decoding variant of `IsExactMilpFormulation.isMaxOn_of_milp_opt` when the decoded
point `xStar` is already given with `enc xStar = zStar`. -/
theorem IsExactMilpFormulation.isMaxOn_of_milp_opt_of_eq {X Z Aux : Type*} {S : Set X}
    {obj : X → ℝ} {M : Set (Z × Aux)} {enc : X → Z} {milpObj : Z × Aux → ℝ}
    (hExact : IsExactMilpFormulation S obj M enc milpObj)
    {zStar : Z} {aStar : Aux} (hMem : (zStar, aStar) ∈ M)
    {xStar : X} (hDec : enc xStar = zStar) (hMax : IsMaxOn milpObj M (zStar, aStar)) :
    xStar ∈ S ∧ IsMaxOn obj S xStar ∧ obj xStar = milpObj (zStar, aStar) := by
  obtain ⟨x', hxS, hxEnc, hxMax, hxObj⟩ := hExact.isMaxOn_of_milp_opt hMem hMax
  obtain rfl : x' = xStar := hExact.1 (hxEnc.trans hDec.symm)
  exact ⟨hxS, hxMax, hxObj⟩

/-- Dual-bound suboptimality guarantee: if `(zFeas, aFeas) ∈ M` decodes to `xFeas`
(`enc xFeas = zFeas`) and `UB` upper bounds `milpObj` on `M`, then `xFeas ∈ S`, `UB` upper bounds
`obj` on `S`, `0 ≤ UB - obj xFeas`, and for any optimal `xStar ∈ S` (`IsMaxOn obj S xStar`),
`obj xStar - obj xFeas ≤ UB - obj xFeas`. -/
theorem IsExactMilpFormulation.suboptimality_le_dualGap {X Z Aux : Type*} {S : Set X} {obj : X → ℝ}
    {M : Set (Z × Aux)} {enc : X → Z} {milpObj : Z × Aux → ℝ}
    (hExact : IsExactMilpFormulation S obj M enc milpObj)
    {zFeas : Z} {aFeas : Aux} (hFeas : (zFeas, aFeas) ∈ M)
    {xFeas : X} (hDec : enc xFeas = zFeas)
    {UB : ℝ} (hUB : ∀ p ∈ M, milpObj p ≤ UB) :
    xFeas ∈ S ∧ (∀ x ∈ S, obj x ≤ UB) ∧ 0 ≤ UB - obj xFeas ∧
      (∀ xStar ∈ S, IsMaxOn obj S xStar → obj xStar - obj xFeas ≤ UB - obj xFeas) := by
  have hFeas' : (enc xFeas, aFeas) ∈ M := by simpa [hDec] using hFeas
  have hxFeasS : xFeas ∈ S := (hExact.2.1 xFeas).mpr ⟨aFeas, hFeas'⟩
  have hxFeasObj : obj xFeas = milpObj (enc xFeas, aFeas) := (hExact.2.2.2 xFeas aFeas hFeas').symm
  have hBoundS : ∀ x ∈ S, obj x ≤ UB := by
    intro x hx
    obtain ⟨a, ha⟩ := (hExact.2.1 x).mp hx
    rw [← hExact.2.2.2 x a ha]
    exact hUB (enc x, a) ha
  have hGapNonneg : 0 ≤ UB - obj xFeas := by linarith [hBoundS xFeas hxFeasS]
  refine ⟨hxFeasS, hBoundS, hGapNonneg, fun xStar hxStarS _ ↦ ?_⟩
  linarith [hBoundS xStar hxStarS]

/-- LP-relaxation dual-bound corollary: if `RSet ⊇ M` is a relaxation whose maximum over `RSet`
is attained at `pRel`, then `hRelMax (hMR hp)` supplies the dual upper bound
`UB = milpObj pRel` in `IsExactMilpFormulation.suboptimality_le_dualGap`. -/
theorem IsExactMilpFormulation.suboptimality_le_lpRelaxationGap {X Z Aux : Type*} {S : Set X}
    {obj : X → ℝ} {M RSet : Set (Z × Aux)} {enc : X → Z} {milpObj : Z × Aux → ℝ}
    (hExact : IsExactMilpFormulation S obj M enc milpObj)
    (hMR : M ⊆ RSet) {pRel : Z × Aux} (hRelMax : IsMaxOn milpObj RSet pRel)
    {zFeas : Z} {aFeas : Aux} (hFeas : (zFeas, aFeas) ∈ M)
    {xFeas : X} (hDec : enc xFeas = zFeas) :
    xFeas ∈ S ∧ (∀ x ∈ S, obj x ≤ milpObj pRel) ∧ 0 ≤ milpObj pRel - obj xFeas ∧
      (∀ xStar ∈ S, IsMaxOn obj S xStar → obj xStar - obj xFeas ≤ milpObj pRel - obj xFeas) :=
  hExact.suboptimality_le_dualGap hFeas hDec fun _ hp ↦ hRelMax (hMR hp)

/-- Concrete `Fin 2` witness illustrating that a solver timing out with a positive dual gap
(`obj xFeas < UB`) does not imply suboptimality: here `xFeas` already attains the global optimum
`obj xStar = 2` while the unit-box relaxation gives the valid dual bound `UB = 3`. -/
theorem fin_two_optimal_with_strict_dualGap_witness :
    let S : Set (Fin 2 → Bool) := {x | ¬ (x 0 = true ∧ x 1 = true)}
    let obj : (Fin 2 → Bool) → ℝ := fun x ↦ (if x 0 then 2 else 0) + (if x 1 then 1 else 0)
    let enc : (Fin 2 → Bool) → (Fin 2 → ℝ) := fun x i ↦ if x i then 1 else 0
    let M : Set ((Fin 2 → ℝ) × ℝ) :=
      {p | IsBinaryVec p.1 ∧ p.1 0 + p.1 1 ≤ 1 ∧ p.2 = 2 * p.1 0 + p.1 1}
    let milpObj : (Fin 2 → ℝ) × ℝ → ℝ := fun p ↦ p.2
    let xFeas : Fin 2 → Bool := fun i ↦ decide (i = 0)
    let UB : ℝ := 3
    IsExactMilpFormulation S obj M enc milpObj ∧
      xFeas ∈ S ∧
      IsMaxOn obj S xFeas ∧
      (∀ p ∈ M, milpObj p ≤ UB) ∧
      obj xFeas < UB := by
  dsimp only
  let S : Set (Fin 2 → Bool) := {x | ¬ (x 0 = true ∧ x 1 = true)}
  let obj : (Fin 2 → Bool) → ℝ := fun x ↦ (if x 0 then 2 else 0) + (if x 1 then 1 else 0)
  let enc : (Fin 2 → Bool) → (Fin 2 → ℝ) := fun x i ↦ if x i then 1 else 0
  let M : Set ((Fin 2 → ℝ) × ℝ) :=
    {p | IsBinaryVec p.1 ∧ p.1 0 + p.1 1 ≤ 1 ∧ p.2 = 2 * p.1 0 + p.1 1}
  let RSet : Set ((Fin 2 → ℝ) × ℝ) :=
    {p | IsUnitIntervalVec p.1 ∧ p.2 = 2 * p.1 0 + p.1 1}
  let milpObj : (Fin 2 → ℝ) × ℝ → ℝ := fun p ↦ p.2
  let xFeas : Fin 2 → Bool := fun i ↦ decide (i = 0)
  have hEncInj : Function.Injective enc := by
    intro x y hxy
    ext i
    have hi := congrFun hxy i
    by_cases hx : x i = true <;> by_cases hy : y i = true <;> simp [enc, hx, hy] at hi ⊢
  have hExact : IsExactMilpFormulation S obj M enc milpObj := by
    refine ⟨hEncInj, ?_, ?_, ?_⟩
    · intro x
      constructor
      · intro hxS
        refine ⟨2 * enc x 0 + enc x 1, ?_, ?_, rfl⟩
        · intro i
          by_cases hxi : x i = true <;> simp [enc, isBinary_iff, hxi]
        · by_cases h0 : x 0 = true <;> by_cases h1 : x 1 = true
          · exact False.elim (hxS ⟨h0, h1⟩)
          all_goals simp [enc, h0, h1]
      · rintro ⟨a, _, hSum, _⟩ ⟨h0, h1⟩
        simp [enc, h0, h1] at hSum
        norm_num at hSum
    · intro z a ⟨hzBin, _, _⟩
      change IsBinaryVec z at hzBin
      refine ⟨fun i ↦ decide (z i = 1), ?_⟩
      ext i
      rcases (isBinaryVec_iff.mp hzBin) i with h0 | h1
      · simp [enc, h0]
      · simp [enc, h1]
    · intro x a ⟨_, _, ha⟩
      change a = 2 * enc x 0 + enc x 1 at ha
      dsimp only [milpObj]
      rw [ha]
      by_cases h0 : x 0 = true <;> by_cases h1 : x 1 = true <;> simp [obj, enc, h0, h1]
  have hMR : M ⊆ RSet := fun _ hp ↦ ⟨hp.1.isUnitIntervalVec, hp.2.2⟩
  have hRelMax : IsMaxOn milpObj RSet (1, 3) := by
    intro p hp
    change IsUnitIntervalVec p.1 ∧ p.2 = 2 * p.1 0 + p.1 1 at hp
    change p.2 ≤ 3
    have h0 := (isUnitIntervalVec_iff.mp hp.1 0).2
    have h1 := (isUnitIntervalVec_iff.mp hp.1 1).2
    linarith [hp.2]
  have hFeasM : (enc xFeas, 2) ∈ M := by
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · by_cases hi : i = 0 <;> simp [enc, xFeas, isBinary_iff, hi]
    · simp [enc, xFeas]
    · simp [enc, xFeas]
  have hSub := hExact.suboptimality_le_lpRelaxationGap hMR hRelMax hFeasM rfl
  have hMaxS : IsMaxOn obj S xFeas := by
    intro x hx
    dsimp only [obj, xFeas]
    by_cases h0 : x 0 = true <;> by_cases h1 : x 1 = true
    · exact False.elim (hx ⟨h0, h1⟩)
    all_goals simp [h0, h1]
  refine ⟨hExact, hSub.1, hMaxS, fun _ hp ↦ hRelMax (hMR hp),
    ?_⟩
  change obj xFeas < 3
  dsimp [obj, xFeas]
  norm_num

end MilpGuarantees

/-! ### MINLPLib primal gap -/

section PrimalGap

/-- MINLPLib primal gap between `v` and `vStar`:
- `0` if `v = 0 ∧ vStar = 0`;
- `1` if `v` and `vStar` have strictly opposite signs (`v * vStar < 0`);
- `|v - vStar| / max |v| |vStar|` otherwise. -/
noncomputable def primalGap (v vStar : ℝ) : ℝ :=
  if v = 0 ∧ vStar = 0 then 0
  else if v * vStar < 0 then 1
  else |v - vStar| / max |v| |vStar|

lemma primalGap_def (v vStar : ℝ) :
    primalGap v vStar =
      if v = 0 ∧ vStar = 0 then 0
      else if v * vStar < 0 then 1
      else |v - vStar| / max |v| |vStar| := rfl

@[simp, grind =]
lemma primalGap_apply (v vStar : ℝ) :
    primalGap v vStar =
      if v = 0 ∧ vStar = 0 then 0
      else if v * vStar < 0 then 1
      else |v - vStar| / max |v| |vStar| := rfl

/-- The primal gap is always nonnegative. -/
theorem primalGap_nonneg (v vStar : ℝ) : 0 ≤ primalGap v vStar := by
  rw [primalGap_apply]
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact div_nonneg (abs_nonneg _) (le_max_of_le_left (abs_nonneg _))

/-- The primal gap never exceeds `1`. -/
theorem primalGap_le_one (v vStar : ℝ) : primalGap v vStar ≤ 1 := by
  rw [primalGap_apply]
  split_ifs with h0 hNeg
  · exact zero_le_one
  · exact le_rfl
  · have hMulNonneg : 0 ≤ v * vStar := le_of_not_gt hNeg
    have hMaxPos : 0 < max |v| |vStar| := by
      by_cases hv : v = 0
      · have hvStar : vStar ≠ 0 := fun hs ↦ h0 ⟨hv, hs⟩
        exact lt_of_lt_of_le (abs_pos.mpr hvStar) (le_max_right _ _)
      · exact lt_of_lt_of_le (abs_pos.mpr hv) (le_max_left _ _)
    rw [div_le_one hMaxPos]
    rcases lt_trichotomy v 0 with hvNeg | rfl | hvPos
    · have hvStarNeg : vStar ≤ 0 := by
        by_contra hgt
        exact not_le_of_gt (mul_neg_of_neg_of_pos hvNeg (lt_of_not_ge hgt)) hMulNonneg
      rw [abs_of_neg hvNeg, abs_of_nonpos hvStarNeg, abs_le]
      exact ⟨by linarith [le_max_left (-v) (-vStar)], by linarith [le_max_right (-v) (-vStar)]⟩
    · simp
    · have hvStarPos : 0 ≤ vStar := nonneg_of_mul_nonneg_right hMulNonneg hvPos
      rw [abs_of_pos hvPos, abs_of_nonneg hvStarPos, abs_le]
      exact ⟨by linarith [le_max_right v vStar], by linarith [le_max_left v vStar]⟩

/-- The primal gap between `v` and itself is `0`. -/
theorem primalGap_self (v : ℝ) : primalGap v v = 0 := by
  rw [primalGap_apply]
  split_ifs with h0 hNeg
  · rfl
  · exact absurd hNeg (not_lt_of_ge (mul_self_nonneg v))
  · simp

/-- `primalGap` is symmetric in its two arguments. -/
theorem primalGap_comm (v vStar : ℝ) : primalGap v vStar = primalGap vStar v := by
  rw [primalGap_apply, primalGap_apply]
  have hAnd : (v = 0 ∧ vStar = 0) ↔ (vStar = 0 ∧ v = 0) := and_comm
  have hMul : v * vStar = vStar * v := mul_comm v vStar
  simp only [hAnd, hMul, abs_sub_comm v vStar, max_comm |v| |vStar|]

/-- `primalGap v vStar = 0` holds if and only if `v = vStar`. -/
theorem primalGap_eq_zero_iff {v vStar : ℝ} : primalGap v vStar = 0 ↔ v = vStar := by
  refine ⟨fun hGap ↦ ?_, fun hEq ↦ hEq ▸ primalGap_self vStar⟩
  rw [primalGap_apply] at hGap
  split_ifs at hGap with h0 hNeg
  · exact h0.1.trans h0.2.symm
  · norm_num at hGap
  · have hMaxNe : max |v| |vStar| ≠ 0 := by
      intro hMax
      have h1 : |v| ≤ 0 := hMax ▸ le_max_left _ _
      have h2 : |vStar| ≤ 0 := hMax ▸ le_max_right _ _
      exact h0 ⟨abs_nonpos_iff.mp h1, abs_nonpos_iff.mp h2⟩
    rw [div_eq_zero_iff] at hGap
    rcases hGap with hAbs | hMax
    · exact sub_eq_zero.mp (abs_eq_zero.mp hAbs)
    · exact absurd hMax hMaxNe

/-- Whenever `v` and `vStar` have strictly opposite signs (`v * vStar < 0`),
`primalGap v vStar = 1`. -/
theorem primalGap_of_mul_neg {v vStar : ℝ} (h : v * vStar < 0) : primalGap v vStar = 1 := by
  rw [primalGap_apply]
  split_ifs with h0
  · exact False.elim (by simp [h0.1] at h)
  · rfl

/-- When `v = 0` and `vStar ≠ 0`, `primalGap 0 vStar = 1`. -/
theorem primalGap_zero_left {vStar : ℝ} (h : vStar ≠ 0) : primalGap 0 vStar = 1 := by
  rw [primalGap_apply]
  split_ifs with h0 hNeg
  · exact False.elim (h h0.2)
  · rfl
  · simp [h]

/-- When `v ≠ 0` and `vStar = 0`, `primalGap v 0 = 1`. -/
theorem primalGap_zero_right {v : ℝ} (h : v ≠ 0) : primalGap v 0 = 1 := by
  rw [primalGap_comm, primalGap_zero_left h]

private lemma primalGap_of_nonneg_of_pos {v vStar : ℝ} (hv : 0 ≤ v) (hStar : 0 < vStar) :
    primalGap v vStar = |v - vStar| / max |v| |vStar| := by
  rw [primalGap_apply]
  split_ifs with h0 hNeg
  · exact False.elim (hStar.ne' h0.2)
  · exact False.elim (not_lt_of_ge (mul_nonneg hv hStar.le) hNeg)
  · rfl

/-- On nonnegative iterates below a positive optimum `0 < vStar`, improving `v₁ ≤ v₂ ≤ vStar`
monotonically decreases `primalGap`. -/
theorem primalGap_antitone_of_nonneg {v₁ v₂ vStar : ℝ} (h1 : 0 ≤ v₁) (h12 : v₁ ≤ v₂)
    (h2 : v₂ ≤ vStar) (hStar : 0 < vStar) :
    primalGap v₂ vStar ≤ primalGap v₁ vStar := by
  rw [primalGap_of_nonneg_of_pos (h1.trans h12) hStar, primalGap_of_nonneg_of_pos h1 hStar]
  rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h12.trans h2)),
    abs_of_nonneg h1, abs_of_nonneg (h1.trans h12), abs_of_pos hStar,
    max_eq_right (h12.trans h2), max_eq_right h2]
  exact div_le_div_of_nonneg_right (by linarith) hStar.le

/-- Concrete witnesses exercising every branch of `primalGap`: `(0, 0)`, opposite signs
`(2, -1)`, zero-left `(0, 5)`, and interior monotonicity `(2, 4)` vs `(3, 4)`. -/
theorem primalGap_witnesses :
    primalGap 0 0 = 0 ∧
      primalGap 2 (-1) = 1 ∧
      primalGap 0 5 = 1 ∧
      primalGap 3 4 = 1 / 4 ∧
      primalGap 3 4 ≤ primalGap 2 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact primalGap_self 0
  · exact primalGap_of_mul_neg (by norm_num)
  · exact primalGap_zero_left (by norm_num)
  · rw [primalGap_of_nonneg_of_pos (by norm_num) (by norm_num)]
    norm_num
  · exact primalGap_antitone_of_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end PrimalGap

/-! ### Hypercube corners -/

section HypercubeCorners

/-- The extreme points of the closed unit interval `[0, 1]` over `ℝ` are precisely `{0, 1}`,
i.e. `{t : ℝ | IsBinary t}`. -/
theorem extremePoints_Icc_zero_one :
    Set.extremePoints ℝ (Set.Icc (0 : ℝ) 1) = {t : ℝ | IsBinary t} := by
  ext t
  simp only [Set.mem_ofPred_eq, isBinary_iff]
  constructor
  · intro ht
    have htIcc : 0 ≤ t ∧ t ≤ 1 := ht.1
    by_contra hNotBin
    push Not at hNotBin
    have ht0 : 0 < t := lt_of_le_of_ne htIcc.1 (Ne.symm hNotBin.1)
    have ht1 : t < 1 := lt_of_le_of_ne htIcc.2 hNotBin.2
    let ε : ℝ := min t (1 - t)
    have hεPos : 0 < ε := lt_min ht0 (sub_pos.mpr ht1)
    have hx1 : t - ε ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [min_le_left t (1 - t)], by linarith⟩
    have hx2 : t + ε ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [min_le_right t (1 - t)]⟩
    have hSeg : t ∈ openSegment ℝ (t - ε) (t + ε) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp only [smul_eq_mul]; ring⟩
    have hEq := ht.2 hx1 hx2 hSeg
    linarith
  · rintro (rfl | rfl)
    · refine ⟨⟨le_rfl, zero_le_one⟩, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, _, hEq⟩ ↦ ?_⟩
      simp only [smul_eq_mul] at hEq
      have hx1Nonneg : 0 ≤ x₁ := hx₁.1
      have hx2Nonneg : 0 ≤ x₂ := hx₂.1
      nlinarith
    · refine ⟨⟨zero_le_one, le_rfl⟩, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hEq⟩ ↦ ?_⟩
      simp only [smul_eq_mul] at hEq
      have hx1Le : x₁ ≤ 1 := hx₁.2
      have hx2Le : x₂ ≤ 1 := hx₂.2
      nlinarith

/-- Every binary vector is a corner (extreme point) of the `[0, 1]` hypercube, and conversely
every extreme point of `{x : ι → ℝ | IsUnitIntervalVec x}` is a binary vector. -/
theorem extremePoints_unitBoxVec {ι : Type*} :
    Set.extremePoints ℝ {x : ι → ℝ | IsUnitIntervalVec x} = {x : ι → ℝ | IsBinaryVec x} := by
  have hBox : {x : ι → ℝ | IsUnitIntervalVec x} = Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, isUnitIntervalVec_iff, Set.mem_univ_pi, Set.mem_Icc]
  rw [hBox, extremePoints_pi]
  ext x
  simp only [Set.mem_univ_pi, extremePoints_Icc_zero_one, Set.mem_ofPred_eq, isBinaryVec_iff]

/-- Pointwise membership characterization for `extremePoints_unitBoxVec`. -/
theorem mem_extremePoints_unitBoxVec_iff {ι : Type*} {x : ι → ℝ} :
    x ∈ Set.extremePoints ℝ {y : ι → ℝ | IsUnitIntervalVec y} ↔ IsBinaryVec x := by
  rw [extremePoints_unitBoxVec]
  rfl

/-- Concrete `Fin 2` sharpness witness: `(1 / 2, 1 / 2)` belongs to the unit hypercube `[0, 1]²`,
is not binary, and is not an extreme point (lying on the open segment between `(0, 0)` and
`(1, 1)`), whereas `(0, 1)` is a binary extreme point. -/
theorem hypercube_fin_two_corner_witnesses :
    let mid : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let corner : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    IsUnitIntervalVec mid ∧
      ¬ IsBinaryVec mid ∧
      mid ∉ Set.extremePoints ℝ {x : Fin 2 → ℝ | IsUnitIntervalVec x} ∧
      mid ∈ openSegment ℝ (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) ∧
      IsBinaryVec corner ∧
      corner ∈ Set.extremePoints ℝ {x : Fin 2 → ℝ | IsUnitIntervalVec x} := by
  dsimp only
  let mid : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let corner : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hMidBox : IsUnitIntervalVec mid := fun _ ↦ by norm_num
  have hMidNotBin : ¬ IsBinaryVec mid := by
    intro h
    have h0 := (isBinaryVec_iff.mp h) 0
    simp [mid, isBinary_iff] at h0
  have hMidNotExt : mid ∉ Set.extremePoints ℝ {x : Fin 2 → ℝ | IsUnitIntervalVec x} := by
    rw [mem_extremePoints_unitBoxVec_iff]
    exact hMidNotBin
  have hMidSeg : mid ∈ openSegment ℝ (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    simp [mid]
  have hCornerBin : IsBinaryVec corner := by
    intro i
    by_cases hi : i = 0 <;> simp [corner, isBinary_iff, hi]
  refine ⟨hMidBox, hMidNotBin, hMidNotExt, hMidSeg, hCornerBin, ?_⟩
  exact mem_extremePoints_unitBoxVec_iff.mpr hCornerBin

end HypercubeCorners

end Papers.arxiv_2110_09569
