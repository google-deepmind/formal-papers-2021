module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jochen Schmid and Miltiadis Poursanidis, "Approximate solutions of convex semi-infinite
optimization problems in finitely many iterations", arXiv:2105.08417,
https://arxiv.org/abs/2105.08417. Original paper copyright (c) 2021 Jochen Schmid and
Miltiadis Poursanidis, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2105_08417.Preliminaries

/-!
# Core Adaptive Discretization Algorithm: Convergence and Finite Termination

Formalization of Section 3 of Jochen Schmid and Miltiadis Poursanidis, *Approximate solutions of
convex semi-infinite optimization problems in finitely many iterations* (`arXiv:2105.08417`),
built over `Papers.arxiv_2105_08417.Preliminaries`:

1. **Core discretization retention, step relation, and execution traces
   (`Papers.arxiv_2105_08417.coreRetainSet`, `Papers.arxiv_2105_08417.IsCoreAlgoStep`,
   `Papers.arxiv_2105_08417.IsCoreAlgoNontermSeq`, `Papers.arxiv_2105_08417.IsCoreAlgoTrace`)**:
   discretization update
   retaining near-active constraints within tolerance `ρ : WithTop ℝ≥0` plus a finite set `Y₂`
   containing a strongest violator `y k (iStar k)`, infinite non-terminating runs,
   finite-or-infinite execution traces indexed by `kEnd : ℕ∞`, and a concrete non-vacuity
   witness at `ε = 0`.
2. **Tolerance and retention parameter validity (`Papers.arxiv_2105_08417.IsCoreParamValid`)**:
   nonnegativity of `δBar` and `δUnder`, pointwise convergence `δUnder k i → 0`, and either
   eventual vanishing of `δBar` or summability of `δBar` with `ρ ≠ 0`, closed under index
   shifts and strictly monotone subsequences.
3. **Essential objective monotonicity and accumulation-point feasibility
   (`Papers.arxiv_2105_08417.coreAlgo_monotone_aux`,
   `Papers.arxiv_2105_08417.coreAlgo_monotone`,
   `Papers.arxiv_2105_08417.coreAlgo_acc_pts_aux`,
   `Papers.arxiv_2105_08417.mem_sipFeasibleSet_of_mapClusterPt_coreAlgo`,
   `Papers.arxiv_2105_08417.mem_sipFeasibleSet_of_subseq_coreAlgo`)**: under strict convexity and
   valid
   parameters, objective values satisfy
   `f (x k) ≤ f (lam • x k + (1 - lam) • x (k + 1)) + C * δBar k` and become monotone after
   adding a null sequence `ν k → 0`, forcing every cluster point of `(x k)` into
   `Optimization.sipFeasibleSet X g ε Set.univ`.
4. **Convergence at `ε = 0` and finite termination for `ε > 0`
   (`Papers.arxiv_2105_08417.tendsto_unique_min_of_coreAlgo_zero`,
   `Papers.arxiv_2105_08417.not_isCoreAlgoNontermSeq_of_pos`,
   `Papers.arxiv_2105_08417.isCoreAlgoTrace_finite_of_pos`)**:
   global convergence of non-terminating `ε = 0` runs to the unique SIP solution when `F₀(Y)` is
   nonempty, and impossibility of non-terminating runs when `ε > 0`.

## Main declarations

- `Papers.arxiv_2105_08417.coreRetainSet`, `Papers.arxiv_2105_08417.coreRetainSet_def`,
  `Papers.arxiv_2105_08417.mem_coreRetainSet_iff`, `Papers.arxiv_2105_08417.coreRetainSet_top`,
  `Papers.arxiv_2105_08417.mem_coreRetainSet_coe_iff`,
  `Papers.arxiv_2105_08417.coreRetainSet_subset`.
- `Papers.arxiv_2105_08417.IsCoreAlgoStep`, `Papers.arxiv_2105_08417.isCoreAlgoStep_def`,
  `Papers.arxiv_2105_08417.isCoreAlgoStep_iff`.
- `Papers.arxiv_2105_08417.IsCoreAlgoNontermSeq`,
  `Papers.arxiv_2105_08417.isCoreAlgoNontermSeq_def`,
  `Papers.arxiv_2105_08417.isCoreAlgoNontermSeq_iff`,
  `Papers.arxiv_2105_08417.IsCoreAlgoNontermSeq.approxSol`,
  `Papers.arxiv_2105_08417.IsCoreAlgoNontermSeq.auxMax`,
  `Papers.arxiv_2105_08417.IsCoreAlgoNontermSeq.iStar_max`,
  `Papers.arxiv_2105_08417.IsCoreAlgoNontermSeq.exists_violator`,
  `Papers.arxiv_2105_08417.IsCoreAlgoNontermSeq.update`,
  `Papers.arxiv_2105_08417.IsCoreAlgoNontermSeq.retain_subset`,
  `Papers.arxiv_2105_08417.IsCoreAlgoNontermSeq.violator_mem`.
- `Papers.arxiv_2105_08417.IsCoreAlgoTrace`, `Papers.arxiv_2105_08417.isCoreAlgoTrace_def`,
  `Papers.arxiv_2105_08417.isCoreAlgoTrace_iff`,
  `Papers.arxiv_2105_08417.isCoreAlgoTrace_top_iff`.
- `Papers.arxiv_2105_08417.IsCoreParamValid`, `Papers.arxiv_2105_08417.isCoreParamValid_def`,
  `Papers.arxiv_2105_08417.isCoreParamValid_iff`,
  `Papers.arxiv_2105_08417.IsCoreParamValid.deltaBar_nonneg`,
  `Papers.arxiv_2105_08417.IsCoreParamValid.deltaUnder_nonneg`,
  `Papers.arxiv_2105_08417.IsCoreParamValid.tendsto_deltaUnder_zero`,
  `Papers.arxiv_2105_08417.IsCoreParamValid.summable_deltaBar`,
  `Papers.arxiv_2105_08417.IsCoreParamValid.tendsto_deltaBar_zero`,
  `Papers.arxiv_2105_08417.IsCoreParamValid.shift`,
  `Papers.arxiv_2105_08417.IsCoreParamValid.comp_strictMono`.
- `Papers.arxiv_2105_08417.exists_isCoreAlgoNontermSeq_zero_witness`.
- `Papers.arxiv_2105_08417.coreAlgo_monotone_aux`, `Papers.arxiv_2105_08417.coreAlgo_monotone`.
- `Papers.arxiv_2105_08417.coreAlgo_acc_pts_aux`,
  `Papers.arxiv_2105_08417.mem_sipFeasibleSet_of_mapClusterPt_coreAlgo`,
  `Papers.arxiv_2105_08417.mem_sipFeasibleSet_of_subseq_coreAlgo`.
- `Papers.arxiv_2105_08417.tendsto_unique_min_of_coreAlgo_zero_aux`,
  `Papers.arxiv_2105_08417.tendsto_unique_min_of_coreAlgo_zero`.
- `Papers.arxiv_2105_08417.not_isCoreAlgoNontermSeq_of_pos`,
  `Papers.arxiv_2105_08417.isCoreAlgoTrace_finite_of_pos`.

## Source correspondence

Anchored to `main.tex` (Section 3, `arXiv:2105.08417v2`):
- Algorithm 3.1 (Eq. (3.1), Eq. (3.2), Eq. (3.3)):
  `Papers.arxiv_2105_08417.coreRetainSet`, `Papers.arxiv_2105_08417.IsCoreAlgoStep`,
  `Papers.arxiv_2105_08417.IsCoreAlgoNontermSeq`, `Papers.arxiv_2105_08417.IsCoreAlgoTrace`.
- Condition 3.2: `Papers.arxiv_2105_08417.IsCoreParamValid`.
- Lemma 3.3 (Eq. (3.7)):
  `Papers.arxiv_2105_08417.coreAlgo_monotone_aux`, `Papers.arxiv_2105_08417.coreAlgo_monotone`.
- Lemma 3.4:
  `Papers.arxiv_2105_08417.coreAlgo_acc_pts_aux`,
  `Papers.arxiv_2105_08417.mem_sipFeasibleSet_of_mapClusterPt_coreAlgo`,
  `Papers.arxiv_2105_08417.mem_sipFeasibleSet_of_subseq_coreAlgo`.
- Corollary 3.5:
  `Papers.arxiv_2105_08417.tendsto_unique_min_of_coreAlgo_zero_aux`,
  `Papers.arxiv_2105_08417.tendsto_unique_min_of_coreAlgo_zero`.
- Corollary 3.6 and Eq. (1.4):
  `Papers.arxiv_2105_08417.not_isCoreAlgoNontermSeq_of_pos`,
  `Papers.arxiv_2105_08417.isCoreAlgoTrace_finite_of_pos`,
  `Papers.arxiv_2105_08417.isCoreAlgoTrace_term_approxSol`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped NNReal

open PaperLib.Optimization

namespace Papers.arxiv_2105_08417

/-! ### 1. Core Algorithm Discretization, Step Relation, and Execution Traces -/

section CoreAlgorithmDefs

/-- Retained discretization subset `{y ∈ Yk | -ε - ρ ≤ g i x y for some i}`, keeping all of `Yk`
when `ρ = ⊤`. -/
@[expose]
noncomputable def coreRetainSet {I E Y : Type*} (g : I → E → Y → ℝ) (ε : ℝ)
    (ρ : WithTop ℝ≥0) (x : E) (Yk : Finset Y) : Finset Y :=
  @Finset.filter Y (fun y ↦ match ρ with
    | ⊤ => True
    | (r : ℝ≥0) => ∃ i, -ε - (r : ℝ) ≤ g i x y)
    (Classical.decPred _) Yk

/-- Definitional expansion of `Papers.arxiv_2105_08417.coreRetainSet`. -/
theorem coreRetainSet_def {I E Y : Type*} (g : I → E → Y → ℝ) (ε : ℝ)
    (ρ : WithTop ℝ≥0) (x : E) (Yk : Finset Y) :
    coreRetainSet g ε ρ x Yk =
      @Finset.filter Y (fun y ↦ match ρ with
        | ⊤ => True
        | (r : ℝ≥0) => ∃ i, -ε - (r : ℝ) ≤ g i x y)
        (Classical.decPred _) Yk := rfl

/-- Characterization of membership in `Papers.arxiv_2105_08417.coreRetainSet`. -/
@[simp, grind =]
theorem mem_coreRetainSet_iff {I E Y : Type*} {g : I → E → Y → ℝ} {ε : ℝ}
    {ρ : WithTop ℝ≥0} {x : E} {Yk : Finset Y} {y : Y} :
    y ∈ coreRetainSet g ε ρ x Yk ↔
      y ∈ Yk ∧ match ρ with
        | ⊤ => True
        | (r : ℝ≥0) => ∃ i, -ε - (r : ℝ) ≤ g i x y := by
  classical
  rw [coreRetainSet_def, Finset.mem_filter]

/-- When `ρ = ⊤`, `Papers.arxiv_2105_08417.coreRetainSet` retains the entire discretization `Yk`.
-/
@[simp]
theorem coreRetainSet_top {I E Y : Type*} {g : I → E → Y → ℝ} {ε : ℝ}
    {x : E} {Yk : Finset Y} :
    coreRetainSet g ε ⊤ x Yk = Yk := by
  ext y
  simp

/-- Membership characterization of `Papers.arxiv_2105_08417.coreRetainSet` for finite retention
tolerance
`r : ℝ≥0`. -/
theorem mem_coreRetainSet_coe_iff {I E Y : Type*} {g : I → E → Y → ℝ} {ε : ℝ}
    {r : ℝ≥0} {x : E} {Yk : Finset Y} {y : Y} :
    y ∈ coreRetainSet g ε (r : WithTop ℝ≥0) x Yk ↔
      y ∈ Yk ∧ ∃ i, -ε - (r : ℝ) ≤ g i x y := by
  rw [mem_coreRetainSet_iff]

/-- Every element of `Papers.arxiv_2105_08417.coreRetainSet g ε ρ x Yk` belongs to `Yk`. -/
theorem coreRetainSet_subset {I E Y : Type*} {g : I → E → Y → ℝ} {ε : ℝ}
    {ρ : WithTop ℝ≥0} {x : E} {Yk : Finset Y} :
    coreRetainSet g ε ρ x Yk ⊆ Yk :=
  fun _ hy ↦ (mem_coreRetainSet_iff.mp hy).1

/-- Single continuing iteration of the core adaptive discretization algorithm: `xk` is a
`δBar`-approximate solution of the restricted problem on `Yk`, each `yk i` is a
`δUnder i`-approximate maximizer of `g i xk` on `Set.univ`, `iStar` achieves the largest
approximate constraint value among `yk i`, some index violates `-δUnder i`, and `Ynext` unions
`Papers.arxiv_2105_08417.coreRetainSet g ε ρ xk Yk` with a finite set `Y₂` containing `yk iStar`.
-/
@[expose]
def IsCoreAlgoStep {E Y I : Type*} (X : Set E) (f : E → ℝ) (g : I → E → Y → ℝ)
    (ε : ℝ) (ρ : WithTop ℝ≥0) (δBar : ℝ) (δUnder : I → ℝ)
    (xk : E) (yk : I → Y) (iStar : I) (Yk Ynext : Finset Y) : Prop :=
  IsSipApproxSol X f g ε (Yk : Set Y) δBar xk ∧
    (∀ i, IsAuxApproxMax g Set.univ i xk (δUnder i) (yk i)) ∧
    (∀ i, g i xk (yk i) ≤ g iStar xk (yk iStar)) ∧
    (∃ i, -(δUnder i) < g i xk (yk i)) ∧
    (∃ Y₂ : Finset Y, yk iStar ∈ Y₂ ∧
      Ynext = (let _ : DecidableEq Y := Classical.decEq Y; coreRetainSet g ε ρ xk Yk ∪ Y₂))

/-- Definitional expansion of `Papers.arxiv_2105_08417.IsCoreAlgoStep`. -/
theorem isCoreAlgoStep_def {E Y I : Type*} (X : Set E) (f : E → ℝ) (g : I → E → Y → ℝ)
    (ε : ℝ) (ρ : WithTop ℝ≥0) (δBar : ℝ) (δUnder : I → ℝ)
    (xk : E) (yk : I → Y) (iStar : I) (Yk Ynext : Finset Y) :
    IsCoreAlgoStep X f g ε ρ δBar δUnder xk yk iStar Yk Ynext =
      (IsSipApproxSol X f g ε (Yk : Set Y) δBar xk ∧
        (∀ i, IsAuxApproxMax g Set.univ i xk (δUnder i) (yk i)) ∧
        (∀ i, g i xk (yk i) ≤ g iStar xk (yk iStar)) ∧
        (∃ i, -(δUnder i) < g i xk (yk i)) ∧
        (∃ Y₂ : Finset Y, yk iStar ∈ Y₂ ∧
          Ynext = (let _ : DecidableEq Y := Classical.decEq Y
            coreRetainSet g ε ρ xk Yk ∪ Y₂))) := rfl

/-- Characterization of `Papers.arxiv_2105_08417.IsCoreAlgoStep`. -/
@[simp, grind =]
theorem isCoreAlgoStep_iff {E Y I : Type*} {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ε : ℝ} {ρ : WithTop ℝ≥0} {δBar : ℝ} {δUnder : I → ℝ}
    {xk : E} {yk : I → Y} {iStar : I} {Yk Ynext : Finset Y} :
    IsCoreAlgoStep X f g ε ρ δBar δUnder xk yk iStar Yk Ynext ↔
      IsSipApproxSol X f g ε (Yk : Set Y) δBar xk ∧
        (∀ i, IsAuxApproxMax g Set.univ i xk (δUnder i) (yk i)) ∧
        (∀ i, g i xk (yk i) ≤ g iStar xk (yk iStar)) ∧
        (∃ i, -(δUnder i) < g i xk (yk i)) ∧
        (∃ Y₂ : Finset Y, yk iStar ∈ Y₂ ∧
          Ynext = (let _ : DecidableEq Y := Classical.decEq Y
            coreRetainSet g ε ρ xk Yk ∪ Y₂)) :=
  Iff.rfl

/-- Infinite non-terminating sequence generated by the core adaptive discretization algorithm
starting from initial finite discretization `Y₀`. -/
@[expose]
def IsCoreAlgoNontermSeq {E Y I : Type*} (X : Set E) (f : E → ℝ) (g : I → E → Y → ℝ)
    (ε : ℝ) (ρ : WithTop ℝ≥0) (δBar : ℕ → ℝ) (δUnder : ℕ → I → ℝ) (Y₀ : Finset Y)
    (x : ℕ → E) (y : ℕ → I → Y) (iStar : ℕ → I) (Yset : ℕ → Finset Y) : Prop :=
  Yset 0 = Y₀ ∧
    ∀ k : ℕ, IsCoreAlgoStep X f g ε ρ (δBar k) (δUnder k) (x k) (y k) (iStar k)
      (Yset k) (Yset (k + 1))

/-- Definitional expansion of `Papers.arxiv_2105_08417.IsCoreAlgoNontermSeq`. -/
theorem isCoreAlgoNontermSeq_def {E Y I : Type*} (X : Set E) (f : E → ℝ) (g : I → E → Y → ℝ)
    (ε : ℝ) (ρ : WithTop ℝ≥0) (δBar : ℕ → ℝ) (δUnder : ℕ → I → ℝ) (Y₀ : Finset Y)
    (x : ℕ → E) (y : ℕ → I → Y) (iStar : ℕ → I) (Yset : ℕ → Finset Y) :
    IsCoreAlgoNontermSeq X f g ε ρ δBar δUnder Y₀ x y iStar Yset =
      (Yset 0 = Y₀ ∧
        ∀ k : ℕ, IsCoreAlgoStep X f g ε ρ (δBar k) (δUnder k) (x k) (y k) (iStar k)
          (Yset k) (Yset (k + 1))) := rfl

/-- Characterization of `Papers.arxiv_2105_08417.IsCoreAlgoNontermSeq`. -/
@[simp, grind =]
theorem isCoreAlgoNontermSeq_iff {E Y I : Type*} {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ε : ℝ} {ρ : WithTop ℝ≥0} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ} {Y₀ : Finset Y}
    {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {Yset : ℕ → Finset Y} :
    IsCoreAlgoNontermSeq X f g ε ρ δBar δUnder Y₀ x y iStar Yset ↔
      Yset 0 = Y₀ ∧
        ∀ k : ℕ, IsCoreAlgoStep X f g ε ρ (δBar k) (δUnder k) (x k) (y k) (iStar k)
          (Yset k) (Yset (k + 1)) := Iff.rfl

/-- Approximate SIP solution property at step `k` of a non-terminating core algorithm run. -/
theorem IsCoreAlgoNontermSeq.approxSol {E Y I : Type*} {X : Set E} {f : E → ℝ}
    {g : I → E → Y → ℝ} {ε : ℝ} {ρ : WithTop ℝ≥0} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {Y₀ : Finset Y} {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {Yset : ℕ → Finset Y}
    (h : IsCoreAlgoNontermSeq X f g ε ρ δBar δUnder Y₀ x y iStar Yset) (k : ℕ) :
    IsSipApproxSol X f g ε (Yset k : Set Y) (δBar k) (x k) :=
  (h.2 k).1

/-- Auxiliary maximization property at step `k` of a non-terminating core algorithm run. -/
theorem IsCoreAlgoNontermSeq.auxMax {E Y I : Type*} {X : Set E} {f : E → ℝ}
    {g : I → E → Y → ℝ} {ε : ℝ} {ρ : WithTop ℝ≥0} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {Y₀ : Finset Y} {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {Yset : ℕ → Finset Y}
    (h : IsCoreAlgoNontermSeq X f g ε ρ δBar δUnder Y₀ x y iStar Yset) (k : ℕ) (i : I) :
    IsAuxApproxMax g Set.univ i (x k) (δUnder k i) (y k i) :=
  (h.2 k).2.1 i

/-- Strongest-violator index property at step `k` of a non-terminating core algorithm run. -/
theorem IsCoreAlgoNontermSeq.iStar_max {E Y I : Type*} {X : Set E} {f : E → ℝ}
    {g : I → E → Y → ℝ} {ε : ℝ} {ρ : WithTop ℝ≥0} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {Y₀ : Finset Y} {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {Yset : ℕ → Finset Y}
    (h : IsCoreAlgoNontermSeq X f g ε ρ δBar δUnder Y₀ x y iStar Yset) (k : ℕ) (i : I) :
    g i (x k) (y k i) ≤ g (iStar k) (x k) (y k (iStar k)) :=
  (h.2 k).2.2.1 i

/-- Non-termination violation witness at step `k` of a non-terminating core algorithm run. -/
theorem IsCoreAlgoNontermSeq.exists_violator {E Y I : Type*} {X : Set E} {f : E → ℝ}
    {g : I → E → Y → ℝ} {ε : ℝ} {ρ : WithTop ℝ≥0} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {Y₀ : Finset Y} {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {Yset : ℕ → Finset Y}
    (h : IsCoreAlgoNontermSeq X f g ε ρ δBar δUnder Y₀ x y iStar Yset) (k : ℕ) :
    ∃ i, -(δUnder k i) < g i (x k) (y k i) :=
  (h.2 k).2.2.2.1

/-- Discretization update rule at step `k` of a non-terminating core algorithm run. -/
theorem IsCoreAlgoNontermSeq.update {E Y I : Type*} {X : Set E} {f : E → ℝ}
    {g : I → E → Y → ℝ} {ε : ℝ} {ρ : WithTop ℝ≥0} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {Y₀ : Finset Y} {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {Yset : ℕ → Finset Y}
    (h : IsCoreAlgoNontermSeq X f g ε ρ δBar δUnder Y₀ x y iStar Yset) (k : ℕ) :
    ∃ Y₂ : Finset Y, y k (iStar k) ∈ Y₂ ∧
      Yset (k + 1) = (let _ : DecidableEq Y := Classical.decEq Y
        coreRetainSet g ε ρ (x k) (Yset k) ∪ Y₂) :=
  (h.2 k).2.2.2.2

/-- Retained subset inclusion `coreRetainSet g ε ρ (x k) (Yset k) ⊆ Yset (k + 1)` along a
non-terminating core algorithm run. -/
theorem IsCoreAlgoNontermSeq.retain_subset {E Y I : Type*} {X : Set E} {f : E → ℝ}
    {g : I → E → Y → ℝ} {ε : ℝ} {ρ : WithTop ℝ≥0} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {Y₀ : Finset Y} {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {Yset : ℕ → Finset Y}
    (h : IsCoreAlgoNontermSeq X f g ε ρ δBar δUnder Y₀ x y iStar Yset) (k : ℕ) :
    coreRetainSet g ε ρ (x k) (Yset k) ⊆ Yset (k + 1) := by
  classical
  obtain ⟨Y₂, _, hY₂⟩ := h.update k
  dsimp only at hY₂
  rw [hY₂]
  intro z hz
  exact Finset.mem_union_left Y₂ hz

/-- Inclusion of the strongest violator `y k (iStar k)` in `Yset (k + 1)` along a non-terminating
core algorithm run. -/
theorem IsCoreAlgoNontermSeq.violator_mem {E Y I : Type*} {X : Set E} {f : E → ℝ}
    {g : I → E → Y → ℝ} {ε : ℝ} {ρ : WithTop ℝ≥0} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {Y₀ : Finset Y} {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {Yset : ℕ → Finset Y}
    (h : IsCoreAlgoNontermSeq X f g ε ρ δBar δUnder Y₀ x y iStar Yset) (k : ℕ) :
    y k (iStar k) ∈ Yset (k + 1) := by
  classical
  obtain ⟨Y₂, hy₂, hY₂⟩ := h.update k
  dsimp only at hY₂
  rw [hY₂]
  exact Finset.mem_union_right (coreRetainSet g ε ρ (x k) (Yset k)) hy₂

/-- Execution trace of the core adaptive discretization algorithm up to stopping index `kEnd : ℕ∞`,
where `kEnd = ⊤` represents an infinite non-terminating run and `kEnd = (kStar : ℕ∞)` represents
finite termination at iteration `kStar` either via the sign test
`∀ i, g i (x kStar) (y kStar i) ≤ -(δUnder kStar i)` or via infeasibility of the updated
restricted subproblem `Optimization.sipFeasibleSet X g ε (Yset (kStar + 1) : Set Y) = ∅`. -/
@[expose]
def IsCoreAlgoTrace {E Y I : Type*} (X : Set E) (f : E → ℝ) (g : I → E → Y → ℝ)
    (ε : ℝ) (ρ : WithTop ℝ≥0) (δBar : ℕ → ℝ) (δUnder : ℕ → I → ℝ) (Y₀ : Finset Y)
    (x : ℕ → E) (y : ℕ → I → Y) (iStar : ℕ → I) (Yset : ℕ → Finset Y)
    (kEnd : ℕ∞) : Prop :=
  Yset 0 = Y₀ ∧
    (∀ k : ℕ, (k : ℕ∞) < kEnd →
      IsCoreAlgoStep X f g ε ρ (δBar k) (δUnder k) (x k) (y k) (iStar k)
        (Yset k) (Yset (k + 1))) ∧
    (∀ kStar : ℕ, kEnd = (kStar : ℕ∞) →
      IsSipApproxSol X f g ε (Yset kStar : Set Y) (δBar kStar) (x kStar) ∧
        (∀ i, IsAuxApproxMax g Set.univ i (x kStar) (δUnder kStar i) (y kStar i)) ∧
        (∀ i, g i (x kStar) (y kStar i) ≤ g (iStar kStar) (x kStar) (y kStar (iStar kStar))) ∧
        ((∀ i, g i (x kStar) (y kStar i) ≤ -(δUnder kStar i)) ∨
          ((∃ i, -(δUnder kStar i) < g i (x kStar) (y kStar i)) ∧
            (∃ Y₂ : Finset Y, y kStar (iStar kStar) ∈ Y₂ ∧
              Yset (kStar + 1) = (let _ : DecidableEq Y := Classical.decEq Y
                coreRetainSet g ε ρ (x kStar) (Yset kStar) ∪ Y₂)) ∧
            sipFeasibleSet X g ε (Yset (kStar + 1) : Set Y) = ∅)))

/-- Definitional expansion of `Papers.arxiv_2105_08417.IsCoreAlgoTrace`. -/
theorem isCoreAlgoTrace_def {E Y I : Type*} (X : Set E) (f : E → ℝ) (g : I → E → Y → ℝ)
    (ε : ℝ) (ρ : WithTop ℝ≥0) (δBar : ℕ → ℝ) (δUnder : ℕ → I → ℝ) (Y₀ : Finset Y)
    (x : ℕ → E) (y : ℕ → I → Y) (iStar : ℕ → I) (Yset : ℕ → Finset Y)
    (kEnd : ℕ∞) :
    IsCoreAlgoTrace X f g ε ρ δBar δUnder Y₀ x y iStar Yset kEnd =
      (Yset 0 = Y₀ ∧
        (∀ k : ℕ, (k : ℕ∞) < kEnd →
          IsCoreAlgoStep X f g ε ρ (δBar k) (δUnder k) (x k) (y k) (iStar k)
            (Yset k) (Yset (k + 1))) ∧
        (∀ kStar : ℕ, kEnd = (kStar : ℕ∞) →
          IsSipApproxSol X f g ε (Yset kStar : Set Y) (δBar kStar) (x kStar) ∧
            (∀ i, IsAuxApproxMax g Set.univ i (x kStar) (δUnder kStar i) (y kStar i)) ∧
            (∀ i, g i (x kStar) (y kStar i) ≤
              g (iStar kStar) (x kStar) (y kStar (iStar kStar))) ∧
            ((∀ i, g i (x kStar) (y kStar i) ≤ -(δUnder kStar i)) ∨
              ((∃ i, -(δUnder kStar i) < g i (x kStar) (y kStar i)) ∧
                (∃ Y₂ : Finset Y, y kStar (iStar kStar) ∈ Y₂ ∧
                  Yset (kStar + 1) = (let _ : DecidableEq Y := Classical.decEq Y
                    coreRetainSet g ε ρ (x kStar) (Yset kStar) ∪ Y₂)) ∧
                sipFeasibleSet X g ε (Yset (kStar + 1) : Set Y) = ∅)))) := rfl

/-- Characterization of `Papers.arxiv_2105_08417.IsCoreAlgoTrace`. -/
@[simp, grind =]
theorem isCoreAlgoTrace_iff {E Y I : Type*} {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ε : ℝ} {ρ : WithTop ℝ≥0} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ} {Y₀ : Finset Y}
    {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {Yset : ℕ → Finset Y} {kEnd : ℕ∞} :
    IsCoreAlgoTrace X f g ε ρ δBar δUnder Y₀ x y iStar Yset kEnd ↔
      Yset 0 = Y₀ ∧
        (∀ k : ℕ, (k : ℕ∞) < kEnd →
          IsCoreAlgoStep X f g ε ρ (δBar k) (δUnder k) (x k) (y k) (iStar k)
            (Yset k) (Yset (k + 1))) ∧
        (∀ kStar : ℕ, kEnd = (kStar : ℕ∞) →
          IsSipApproxSol X f g ε (Yset kStar : Set Y) (δBar kStar) (x kStar) ∧
            (∀ i, IsAuxApproxMax g Set.univ i (x kStar) (δUnder kStar i) (y kStar i)) ∧
            (∀ i, g i (x kStar) (y kStar i) ≤
              g (iStar kStar) (x kStar) (y kStar (iStar kStar))) ∧
            ((∀ i, g i (x kStar) (y kStar i) ≤ -(δUnder kStar i)) ∨
              ((∃ i, -(δUnder kStar i) < g i (x kStar) (y kStar i)) ∧
                (∃ Y₂ : Finset Y, y kStar (iStar kStar) ∈ Y₂ ∧
                  Yset (kStar + 1) = (let _ : DecidableEq Y := Classical.decEq Y
                    coreRetainSet g ε ρ (x kStar) (Yset kStar) ∪ Y₂)) ∧
                sipFeasibleSet X g ε (Yset (kStar + 1) : Set Y) = ∅))) := Iff.rfl

/-- Equivalence between an infinite core algorithm trace (`kEnd = ⊤`) and
`Papers.arxiv_2105_08417.IsCoreAlgoNontermSeq`. -/
theorem isCoreAlgoTrace_top_iff {E Y I : Type*} {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ε : ℝ} {ρ : WithTop ℝ≥0} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ} {Y₀ : Finset Y}
    {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {Yset : ℕ → Finset Y} :
    IsCoreAlgoTrace X f g ε ρ δBar δUnder Y₀ x y iStar Yset ⊤ ↔
      IsCoreAlgoNontermSeq X f g ε ρ δBar δUnder Y₀ x y iStar Yset := by
  simp

end CoreAlgorithmDefs

/-! ### 2. Parameter Validity Conditions and Non-Vacuity Witness -/

section ParamValidity

/-- Validity condition for core algorithm tolerances `(δBar, δUnder)` and retention parameter
`ρ : WithTop ℝ≥0`: nonnegativity of `δBar` and `δUnder`, pointwise convergence
`δUnder k i → 0` for each `i`, and either `(δBar k)` is eventually `0` or `(δBar k)` is summable
with `ρ ≠ 0`. -/
@[expose]
def IsCoreParamValid {I : Type*} (δBar : ℕ → ℝ) (δUnder : ℕ → I → ℝ)
    (ρ : WithTop ℝ≥0) : Prop :=
  (∀ k, 0 ≤ δBar k) ∧
    (∀ k i, 0 ≤ δUnder k i) ∧
    (∀ i, Tendsto (fun k ↦ δUnder k i) atTop (𝓝 0)) ∧
    ((∃ k₀, ∀ k ≥ k₀, δBar k = 0) ∨ (Summable δBar ∧ ρ ≠ 0))

/-- Definitional expansion of `Papers.arxiv_2105_08417.IsCoreParamValid`. -/
theorem isCoreParamValid_def {I : Type*} (δBar : ℕ → ℝ) (δUnder : ℕ → I → ℝ)
    (ρ : WithTop ℝ≥0) :
    IsCoreParamValid δBar δUnder ρ =
      ((∀ k, 0 ≤ δBar k) ∧
        (∀ k i, 0 ≤ δUnder k i) ∧
        (∀ i, Tendsto (fun k ↦ δUnder k i) atTop (𝓝 0)) ∧
        ((∃ k₀, ∀ k ≥ k₀, δBar k = 0) ∨ (Summable δBar ∧ ρ ≠ 0))) := rfl

/-- Characterization of `Papers.arxiv_2105_08417.IsCoreParamValid`. -/
@[simp, grind =]
theorem isCoreParamValid_iff {I : Type*} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {ρ : WithTop ℝ≥0} :
    IsCoreParamValid δBar δUnder ρ ↔
      (∀ k, 0 ≤ δBar k) ∧
        (∀ k i, 0 ≤ δUnder k i) ∧
        (∀ i, Tendsto (fun k ↦ δUnder k i) atTop (𝓝 0)) ∧
        ((∃ k₀, ∀ k ≥ k₀, δBar k = 0) ∨ (Summable δBar ∧ ρ ≠ 0)) := Iff.rfl

/-- Nonnegativity of `δBar k` from `Papers.arxiv_2105_08417.IsCoreParamValid`. -/
theorem IsCoreParamValid.deltaBar_nonneg {I : Type*} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {ρ : WithTop ℝ≥0} (h : IsCoreParamValid δBar δUnder ρ) (k : ℕ) :
    0 ≤ δBar k :=
  h.1 k

/-- Nonnegativity of `δUnder k i` from `Papers.arxiv_2105_08417.IsCoreParamValid`. -/
theorem IsCoreParamValid.deltaUnder_nonneg {I : Type*} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {ρ : WithTop ℝ≥0} (h : IsCoreParamValid δBar δUnder ρ) (k : ℕ) (i : I) :
    0 ≤ δUnder k i :=
  h.2.1 k i

/-- Pointwise convergence `δUnder k i → 0` from `Papers.arxiv_2105_08417.IsCoreParamValid`. -/
theorem IsCoreParamValid.tendsto_deltaUnder_zero {I : Type*} {δBar : ℕ → ℝ}
    {δUnder : ℕ → I → ℝ} {ρ : WithTop ℝ≥0} (h : IsCoreParamValid δBar δUnder ρ) (i : I) :
    Tendsto (fun k ↦ δUnder k i) atTop (𝓝 0) :=
  h.2.2.1 i

/-- Summability of `δBar` deduced from `Papers.arxiv_2105_08417.IsCoreParamValid` (both when
eventually zero
and when summable with `ρ ≠ 0`). -/
theorem IsCoreParamValid.summable_deltaBar {I : Type*} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {ρ : WithTop ℝ≥0} (h : IsCoreParamValid δBar δUnder ρ) :
    Summable δBar := by
  rcases h.2.2.2 with ⟨k₀, hk₀⟩ | ⟨hs, _⟩
  · refine summable_of_ne_finset_zero (s := Finset.range k₀) fun k hk ↦ ?_
    exact hk₀ k (not_lt.mp (Finset.mem_range.not.mp hk))
  · exact hs

/-- Convergence `δBar k → 0` deduced from `Papers.arxiv_2105_08417.IsCoreParamValid`. -/
theorem IsCoreParamValid.tendsto_deltaBar_zero {I : Type*} {δBar : ℕ → ℝ}
    {δUnder : ℕ → I → ℝ} {ρ : WithTop ℝ≥0} (h : IsCoreParamValid δBar δUnder ρ) :
    Tendsto δBar atTop (𝓝 0) :=
  h.summable_deltaBar.tendsto_atTop_zero

/-- Closure of `Papers.arxiv_2105_08417.IsCoreParamValid` under index shifts `k ↦ k₀ + k`. -/
theorem IsCoreParamValid.shift {I : Type*} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {ρ : WithTop ℝ≥0} (h : IsCoreParamValid δBar δUnder ρ) (k₀ : ℕ) :
    IsCoreParamValid (fun k ↦ δBar (k₀ + k)) (fun k i ↦ δUnder (k₀ + k) i) ρ := by
  refine ⟨fun k ↦ h.deltaBar_nonneg (k₀ + k), fun k i ↦ h.deltaUnder_nonneg (k₀ + k) i,
    fun i ↦ ?_, ?_⟩
  · simpa only [Function.comp_def, add_comm] using
      (h.tendsto_deltaUnder_zero i).comp (tendsto_add_atTop_nat k₀)
  rcases h.2.2.2 with ⟨k₁, hk₁⟩ | ⟨hs, hρ⟩
  · exact Or.inl ⟨k₁, fun k hk ↦ hk₁ (k₀ + k) (by omega)⟩
  · exact Or.inr ⟨hs.comp_injective (add_right_injective k₀), hρ⟩

/-- Closure of `Papers.arxiv_2105_08417.IsCoreParamValid` under composition with a strictly
monotone
subsequence index `φ : ℕ → ℕ`. -/
theorem IsCoreParamValid.comp_strictMono {I : Type*} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {ρ : WithTop ℝ≥0} (h : IsCoreParamValid δBar δUnder ρ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsCoreParamValid (δBar ∘ φ) (δUnder ∘ φ) ρ := by
  refine ⟨fun k ↦ h.deltaBar_nonneg (φ k), fun k i ↦ h.deltaUnder_nonneg (φ k) i,
    fun i ↦ (h.tendsto_deltaUnder_zero i).comp hφ.tendsto_atTop, ?_⟩
  rcases h.2.2.2 with ⟨k₀, hk₀⟩ | ⟨hs, hρ⟩
  · exact Or.inl ⟨k₀, fun k hk ↦ hk₀ (φ k) (hk.trans (hφ.id_le k))⟩
  · exact Or.inr ⟨hs.comp_injective hφ.injective, hρ⟩

/-- Non-vacuity witness at `ε = 0`: on `X = [0, 2]`, `Y = [0, 1]`, `I = Fin 2`, `f x = x ^ 2`,
and `g i x y = y - x`, the strict convexity and parameter validity conditions hold, `F₀(Y)` is
nonempty, and the core algorithm admits a concrete non-terminating sequence
`x k = 1 - (1 / 2) ^ k` with `ρ = 1` and `δUnder k i = (1 / 2) ^ (k + 1)`. -/
theorem exists_isCoreAlgoNontermSeq_zero_witness :
    ∃ (X : Set ℝ) (f : ℝ → ℝ) (g : Fin 2 → ℝ → ↥(Set.Icc (0 : ℝ) 1) → ℝ)
      (ρ : WithTop ℝ≥0) (δBar : ℕ → ℝ) (δUnder : ℕ → Fin 2 → ℝ)
      (Y₀ : Finset ↥(Set.Icc (0 : ℝ) 1)) (x : ℕ → ℝ)
      (y : ℕ → Fin 2 → ↥(Set.Icc (0 : ℝ) 1)) (iStar : ℕ → Fin 2)
      (Yset : ℕ → Finset ↥(Set.Icc (0 : ℝ) 1)),
      IsSipStrictlyConvex X f g ∧
        IsCoreParamValid δBar δUnder ρ ∧
        (sipFeasibleSet X g 0 Set.univ).Nonempty ∧
        IsCoreAlgoNontermSeq X f g 0 ρ δBar δUnder Y₀ x y iStar Yset := by
  classical
  let Ycarrier := ↥(Set.Icc (0 : ℝ) 1)
  let X : Set ℝ := Set.Icc (0 : ℝ) 2
  let f : ℝ → ℝ := fun x ↦ x ^ 2
  let g : Fin 2 → ℝ → Ycarrier → ℝ := fun _ x y ↦ (y : ℝ) - x
  let ρ : WithTop ℝ≥0 := ((1 : ℝ≥0) : WithTop ℝ≥0)
  let δBar : ℕ → ℝ := fun _ ↦ 0
  let δUnder : ℕ → Fin 2 → ℝ := fun k _ ↦ (1 / 2 : ℝ) ^ (k + 1)
  have hySeq_mem : ∀ j : ℕ, 1 - (1 / 2 : ℝ) ^ j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    have hpow_pos : 0 < (1 / 2 : ℝ) ^ j := by positivity
    have hpow_le : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨by linarith, by linarith⟩
  let ySeq : ℕ → Ycarrier := fun j ↦ ⟨1 - (1 / 2 : ℝ) ^ j, hySeq_mem j⟩
  let Yset : ℕ → Finset Ycarrier := fun k ↦ (Finset.range (k + 1)).image ySeq
  let Y₀ : Finset Ycarrier := Yset 0
  let x : ℕ → ℝ := fun k ↦ 1 - (1 / 2 : ℝ) ^ k
  let y : ℕ → Fin 2 → Ycarrier := fun k _ ↦ ySeq (k + 1)
  let iStar : ℕ → Fin 2 := fun _ ↦ 0
  have hsc : IsSipStrictlyConvex X f g := by
    have : CompactSpace Ycarrier := isCompact_iff_compactSpace.mp isCompact_Icc
    have : Nonempty Ycarrier := ⟨⟨0, le_rfl, zero_le_one⟩⟩
    refine ⟨⟨0, by norm_num, by norm_num⟩, isCompact_Icc, convex_Icc 0 2, inferInstance,
      inferInstance, inferInstance, inferInstance, (continuous_pow 2).continuousOn, ?_, ?_, ?_⟩
    · refine ⟨convex_Icc 0 2, fun x₁ _ x₂ _ hne a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul, f]
      have hpos : 0 < a * b * (x₁ - x₂) ^ 2 :=
        mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      have hid : a * x₁ ^ 2 + b * x₂ ^ 2 - (a * x₁ + b * x₂) ^ 2 = a * b * (x₁ - x₂) ^ 2 := by
        calc a * x₁ ^ 2 + b * x₂ ^ 2 - (a * x₁ + b * x₂) ^ 2
            = a * (1 - a) * x₁ ^ 2 + b * (1 - b) * x₂ ^ 2 - 2 * a * b * x₁ * x₂ := by ring
          _ = a * b * x₁ ^ 2 + b * a * x₂ ^ 2 - 2 * a * b * x₁ * x₂ := by
              rw [show 1 - a = b by linarith, show 1 - b = a by linarith]
          _ = a * b * (x₁ - x₂) ^ 2 := by ring
      linarith
    · intro _
      exact ((continuous_subtype_val.comp continuous_snd).sub continuous_fst).continuousOn
    · intro _ z
      refine ⟨convex_Icc 0 2, fun x₁ _ x₂ _ a b _ _ hab ↦ ?_⟩
      simp only [smul_eq_mul, g]
      have hz_eq : (z : ℝ) = a * (z : ℝ) + b * (z : ℝ) := by
        rw [← add_mul, hab, one_mul]
      linarith
  have hparam : IsCoreParamValid δBar δUnder ρ := by
    refine ⟨fun _ ↦ le_rfl, fun _ _ ↦ by dsimp [δUnder]; positivity, fun _ ↦ ?_,
      Or.inl ⟨0, fun _ _ ↦ rfl⟩⟩
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hne : (sipFeasibleSet X g 0 Set.univ).Nonempty := by
    refine ⟨1, mem_sipFeasibleSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩, fun z _ _ ↦ ?_⟩⟩
    dsimp [g]
    linarith [z.2.2]
  have hseq : IsCoreAlgoNontermSeq X f g 0 ρ δBar δUnder Y₀ x y iStar Yset := by
    refine ⟨rfl, fun k ↦ ?_⟩
    have hxk_Icc : x k ∈ Set.Icc (0 : ℝ) 1 := hySeq_mem k
    have hxk_X : x k ∈ X := ⟨hxk_Icc.1, hxk_Icc.2.trans (by norm_num)⟩
    have hxk_feas : x k ∈ sipFeasibleSet X g 0 (Yset k : Set Ycarrier) := by
      refine mem_sipFeasibleSet_iff.mpr ⟨hxk_X, fun z hz _ ↦ ?_⟩
      rw [Finset.mem_coe, Finset.mem_image] at hz
      obtain ⟨j, hj_lt, rfl⟩ := hz
      rw [Finset.mem_range] at hj_lt
      have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ j :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_lt_succ hj_lt)
      dsimp [g, ySeq, x]
      linarith
    have hsol : IsSipApproxSol X f g 0 (Yset k : Set Ycarrier) (δBar k) (x k) := by
      rw [isSipApproxSol_iff]
      refine ⟨hxk_feas, ?_⟩
      have hmin : f (x k) ≤ sInf (f '' sipFeasibleSet X g 0 (Yset k : Set Ycarrier)) := by
        refine le_csInf ⟨f (x k), mem_image_of_mem f hxk_feas⟩ ?_
        rintro _ ⟨z, hz, rfl⟩
        have hyk_mem : ySeq k ∈ (Yset k : Set Ycarrier) :=
          Finset.mem_coe.mpr
            (Finset.mem_image_of_mem ySeq (Finset.mem_range.mpr (Nat.lt_succ_self k)))
        have hzk := (mem_sipFeasibleSet_iff.mp hz).2 (ySeq k) hyk_mem 0
        dsimp [g, ySeq, x] at hzk ⊢
        have hle : x k ≤ z := by dsimp [x]; linarith
        have hx_nn : 0 ≤ x k := hxk_Icc.1
        dsimp [f]
        nlinarith
      dsimp [δBar]
      linarith
    have haux : ∀ i : Fin 2, IsAuxApproxMax g Set.univ i (x k) (δUnder k i) (y k i) := by
      intro i
      rw [isAuxApproxMax_iff]
      refine ⟨mem_univ _, ?_⟩
      have hinf : x k - 1 ≤ sInf ((fun z ↦ -g i (x k) z) '' Set.univ) := by
        refine le_csInf ⟨-g i (x k) (y k i), mem_image_of_mem _ (mem_univ _)⟩ ?_
        rintro _ ⟨z, -, rfl⟩
        dsimp [g]
        linarith [z.2.2]
      dsimp [g, y, ySeq, δUnder]
      have hpow_eq : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1) := rfl
      linarith [hpow_eq]
    have hiStar : ∀ i : Fin 2, g i (x k) (y k i) ≤ g (iStar k) (x k) (y k (iStar k)) :=
      fun _ ↦ le_rfl
    have hvio : ∃ i : Fin 2, -(δUnder k i) < g i (x k) (y k i) := by
      refine ⟨0, ?_⟩
      dsimp [g, x, y, ySeq, δUnder]
      have hpow_eq : (1 / 2 : ℝ) ^ k = 2 * (1 / 2 : ℝ) ^ (k + 1) := by ring
      have hpow_pos : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity
      linarith
    refine ⟨hsol, haux, hiStar, hvio, ⟨{y k 0}, Finset.mem_singleton_self _, ?_⟩⟩
    have hret : coreRetainSet g 0 ρ (x k) (Yset k) = Yset k := by
      ext z
      rw [mem_coreRetainSet_coe_iff]
      refine ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, ⟨0, ?_⟩⟩⟩
      dsimp [g]
      norm_num
      linarith [z.2.1, hxk_Icc.2]
    dsimp only
    rw [hret]
    ext z
    rw [@Finset.mem_union Ycarrier (Classical.decEq Ycarrier)]
    simp only [Yset, Finset.mem_image, Finset.mem_range, Finset.mem_singleton, y]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · exact Or.inl ⟨j, hj', rfl⟩
      · exact Or.inr rfl
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
      · exact ⟨k + 1, Nat.lt_succ_self _, rfl⟩
  exact ⟨X, f, g, ρ, δBar, δUnder, Y₀, x, y, iStar, Yset, hsc, hparam, hne, hseq⟩

end ParamValidity

/-! ### 3. Monotonicity and Accumulation-Point Feasibility -/

section CoreConvergenceLemmas

private lemma sip_uniform_upper_bound {E Y I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace Y] {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    (hsc : IsSipStrictlyConvex X f g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i, ∀ x ∈ X, ∀ y : Y, g i x y ≤ M := by
  have : CompactSpace Y := hsc.compactSpace_param
  have : Finite I := hsc.finite_index
  let _ : Fintype I := Fintype.ofFinite I
  have hbound_i : ∀ i : I, ∃ Mi : ℝ, 0 ≤ Mi ∧ ∀ x ∈ X, ∀ y : Y, g i x y ≤ Mi := by
    intro i
    have hcomp : IsCompact (X ×ˢ (Set.univ : Set Y)) := hsc.isCompact.prod isCompact_univ
    obtain ⟨m, hm⟩ := (hcomp.image_of_continuousOn (hsc.continuousOn_g i)).bddAbove
    refine ⟨max 0 m, le_max_left _ _, fun x hx y ↦ ?_⟩
    exact (hm ⟨(x, y), ⟨hx, mem_univ y⟩, rfl⟩).trans (le_max_right _ _)
  choose Mfn hMfn_nn hMfn_le using hbound_i
  obtain ⟨i₀⟩ := hsc.nonempty_index
  let M : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ Mfn
  refine ⟨M, (hMfn_nn i₀).trans (Finset.le_sup' Mfn (Finset.mem_univ i₀)), fun i x hx y ↦ ?_⟩
  exact (hMfn_le i x hx y).trans (Finset.le_sup' Mfn (Finset.mem_univ i))

private noncomputable def coreAlgoConstLamStar (ε : ℝ) (ρ : WithTop ℝ≥0) (M : ℝ) : ℝ :=
  match ρ with
  | ⊤ => 1 / 2
  | (r : ℝ≥0) => if r = 0 then 1 / 2 else 1 - min (1 / 2) ((r : ℝ) / (|-ε - (r : ℝ)| + M + 1))

private lemma coreAlgoConstLamStar_mem {ε : ℝ} {ρ : WithTop ℝ≥0} {M : ℝ} (hM : 0 ≤ M) :
    coreAlgoConstLamStar ε ρ M ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  cases ρ with
  | top =>
    simp [coreAlgoConstLamStar]
    norm_num
  | coe r =>
    dsimp [coreAlgoConstLamStar]
    split_ifs with hr
    · norm_num
    · have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
      have hB_pos : 0 < |-ε - (r : ℝ)| + M + 1 := by positivity
      have hdiv_pos : 0 < (r : ℝ) / (|-ε - (r : ℝ)| + M + 1) := div_pos hr_pos hB_pos
      have hmin_pos : 0 < min (1 / 2) ((r : ℝ) / (|-ε - (r : ℝ)| + M + 1)) :=
        lt_min (by norm_num) hdiv_pos
      have hmin_le : min (1 / 2) ((r : ℝ) / (|-ε - (r : ℝ)| + M + 1)) ≤ 1 / 2 := min_le_left _ _
      exact ⟨by linarith, by linarith⟩

private lemma coreAlgo_convex_combo_feasible_of_margin {E Y I : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MetricSpace Y] {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ε : ℝ} {ρ : WithTop ℝ≥0} {M rReal m lamStar : ℝ}
    (hM : 0 ≤ M)
    (hsc : IsSipStrictlyConvex X f g)
    (hg_le_M : ∀ i, ∀ x ∈ X, ∀ y : Y, g i x y ≤ M)
    {δBk δBnext : ℝ} {xk xnext : E} {Yk Ynext : Finset Y}
    (hxk : IsSipApproxSol X f g ε (Yk : Set Y) δBk xk)
    (hxnext : IsSipApproxSol X f g ε (Ynext : Set Y) δBnext xnext)
    (hY : coreRetainSet g ε ρ xk Yk ⊆ Ynext)
    (hlamStar : lamStar ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hdrop : ∀ y ∈ Yk, y ∉ coreRetainSet g ε ρ xk Yk → ∀ i,
      g i xk y < -ε - rReal ∧
        (1 - lamStar) * (|-ε - rReal| + M + 1) ≤ m ∧
        m ≤ rReal + (1 / 2 : ℝ) * ((-ε - rReal) - g i xk y)) :
    ∀ lam ∈ Set.Icc lamStar 1,
      lam • xk + (1 - lam) • xnext ∈ sipFeasibleSet X g ε (Yk : Set Y) := by
  intro lam hlam
  have hlam_Icc : lam ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hlamStar.1, hlam.1], hlam.2⟩
  have hxk_mem := hxk.mem
  have hxnext_mem := hxnext.mem
  have hx_comb_X : lam • xk + (1 - lam) • xnext ∈ X :=
    hsc.convex (sipFeasibleSet_subset hxk_mem) (sipFeasibleSet_subset hxnext_mem)
      hlam_Icc.1 (sub_nonneg.mpr hlam_Icc.2) (add_sub_cancel lam 1)
  refine mem_sipFeasibleSet_iff.mpr ⟨hx_comb_X, fun y hy i ↦ ?_⟩
  have hconv := (hsc.convexOn_g i y).2 (sipFeasibleSet_subset hxk_mem)
    (sipFeasibleSet_subset hxnext_mem) hlam_Icc.1 (sub_nonneg.mpr hlam_Icc.2)
    (add_sub_cancel lam 1)
  simp only [smul_eq_mul] at hconv
  refine hconv.trans ?_
  have hy_fin : y ∈ Yk := Finset.mem_coe.mp hy
  have hgk : g i xk y ≤ -ε := (mem_sipFeasibleSet_iff.mp hxk_mem).2 y hy i
  by_cases hy_ret : y ∈ coreRetainSet g ε ρ xk Yk
  · have hy_next : y ∈ (Ynext : Set Y) := Finset.mem_coe.mpr (hY hy_ret)
    have hgnext : g i xnext y ≤ -ε := (mem_sipFeasibleSet_iff.mp hxnext_mem).2 y hy_next i
    calc lam * g i xk y + (1 - lam) * g i xnext y
        ≤ lam * (-ε) + (1 - lam) * (-ε) :=
          add_le_add (mul_le_mul_of_nonneg_left hgk hlam_Icc.1)
            (mul_le_mul_of_nonneg_left hgnext (sub_nonneg.mpr hlam_Icc.2))
      _ = -ε := by ring
  · obtain ⟨hlt, hlam_bound, hm_le⟩ := hdrop y hy_fin hy_ret i
    let η : ℝ := -ε - rReal
    have hη_gt : 0 < η - g i xk y := sub_pos.mpr hlt
    have hgnext_M : g i xnext y ≤ M := hg_le_M i xnext (sipFeasibleSet_subset hxnext_mem) y
    have hdiff_le : g i xnext y - η ≤ |η| + M + 1 := by linarith [neg_le_abs η]
    have hid : lam * g i xk y + (1 - lam) * g i xnext y =
        η + (1 - lam) * (g i xnext y - η) - lam * (η - g i xk y) := by ring
    have hterm1 : (1 - lam) * (g i xnext y - η) ≤ (1 - lam) * (|η| + M + 1) :=
      mul_le_mul_of_nonneg_left hdiff_le (sub_nonneg.mpr hlam_Icc.2)
    have hB_nn : 0 ≤ |η| + M + 1 := by positivity
    have hterm2 : (1 - lam) * (|η| + M + 1) ≤ m :=
      (mul_le_mul_of_nonneg_right (by linarith [hlam.1]) hB_nn).trans hlam_bound
    have hterm3 : (1 / 2 : ℝ) * (η - g i xk y) ≤ lam * (η - g i xk y) :=
      mul_le_mul_of_nonneg_right (hlamStar.1.trans hlam.1) hη_gt.le
    linarith [hid, hterm1, hterm2, hterm3, hm_le]

private lemma coreAlgo_convex_combo_feasible_const {E Y I : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MetricSpace Y] {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ε : ℝ} {ρ : WithTop ℝ≥0} (hρ : ρ ≠ 0) {M : ℝ} (hM : 0 ≤ M)
    (hsc : IsSipStrictlyConvex X f g)
    (hg_le_M : ∀ i, ∀ x ∈ X, ∀ y : Y, g i x y ≤ M)
    {δBk δBnext : ℝ} {xk xnext : E} {Yk Ynext : Finset Y}
    (hxk : IsSipApproxSol X f g ε (Yk : Set Y) δBk xk)
    (hxnext : IsSipApproxSol X f g ε (Ynext : Set Y) δBnext xnext)
    (hY : coreRetainSet g ε ρ xk Yk ⊆ Ynext) :
    ∀ lam ∈ Set.Icc (coreAlgoConstLamStar ε ρ M) 1,
      lam • xk + (1 - lam) • xnext ∈ sipFeasibleSet X g ε (Yk : Set Y) := by
  have hlamStar := coreAlgoConstLamStar_mem (ε := ε) (ρ := ρ) hM
  cases ρ with
  | top =>
    refine coreAlgo_convex_combo_feasible_of_margin (rReal := 0) (m := 1) hM hsc hg_le_M hxk hxnext
      hY hlamStar fun y hy hy_ret ↦ ?_
    exfalso
    exact hy_ret (by simpa [coreRetainSet_top] using hy)
  | coe r =>
    have hr : r ≠ 0 := fun hz ↦ hρ (by simp [hz])
    have hB_pos : 0 < |-ε - (r : ℝ)| + M + 1 := by positivity
    have hlam_def : coreAlgoConstLamStar ε (r : WithTop ℝ≥0) M =
        1 - min (1 / 2) ((r : ℝ) / (|-ε - (r : ℝ)| + M + 1)) := by
      simp [coreAlgoConstLamStar, hr]
    refine coreAlgo_convex_combo_feasible_of_margin (rReal := (r : ℝ)) (m := (r : ℝ))
      hM hsc hg_le_M hxk hxnext hY hlamStar fun y hy hy_ret i ↦ ?_
    have hlt : g i xk y < -ε - (r : ℝ) := by
      by_contra hge
      push Not at hge
      exact hy_ret (mem_coreRetainSet_coe_iff.mpr ⟨hy, ⟨i, hge⟩⟩)
    have h1m : 1 - coreAlgoConstLamStar ε (r : WithTop ℝ≥0) M ≤
        (r : ℝ) / (|-ε - (r : ℝ)| + M + 1) := by
      rw [hlam_def]
      linarith [min_le_right (1 / 2 : ℝ) ((r : ℝ) / (|-ε - (r : ℝ)| + M + 1))]
    have hbound : (1 - coreAlgoConstLamStar ε (r : WithTop ℝ≥0) M) * (|-ε - (r : ℝ)| + M + 1) ≤
        (r : ℝ) := by
      calc (1 - coreAlgoConstLamStar ε (r : WithTop ℝ≥0) M) * (|-ε - (r : ℝ)| + M + 1)
          ≤ ((r : ℝ) / (|-ε - (r : ℝ)| + M + 1)) * (|-ε - (r : ℝ)| + M + 1) :=
            mul_le_mul_of_nonneg_right h1m hB_pos.le
        _ = (r : ℝ) := div_mul_cancel₀ _ hB_pos.ne'
    exact ⟨hlt, hbound, by linarith⟩

private lemma coreAlgo_convex_combo_feasible_exists {E Y I : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MetricSpace Y] {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ε : ℝ} {ρ : WithTop ℝ≥0} {M : ℝ} (hM : 0 ≤ M)
    (hsc : IsSipStrictlyConvex X f g)
    (hg_le_M : ∀ i, ∀ x ∈ X, ∀ y : Y, g i x y ≤ M)
    {δBk δBnext : ℝ} {xk xnext : E} {Yk Ynext : Finset Y}
    (hxk : IsSipApproxSol X f g ε (Yk : Set Y) δBk xk)
    (hxnext : IsSipApproxSol X f g ε (Ynext : Set Y) δBnext xnext)
    (hY : coreRetainSet g ε ρ xk Yk ⊆ Ynext) :
    ∃ lamStar ∈ Set.Ico (1 / 2 : ℝ) 1,
      ∀ lam ∈ Set.Icc lamStar 1,
        lam • xk + (1 - lam) • xnext ∈ sipFeasibleSet X g ε (Yk : Set Y) := by
  classical
  by_cases hρ : ρ ≠ 0
  · exact ⟨coreAlgoConstLamStar ε ρ M, coreAlgoConstLamStar_mem hM,
      coreAlgo_convex_combo_feasible_const hρ hM hsc hg_le_M hxk hxnext hY⟩
  · push Not at hρ
    subst hρ
    let S : Finset Y := Yk \ coreRetainSet g ε 0 xk Yk
    have hdrop_lt : ∀ y ∈ Yk, y ∉ coreRetainSet g ε 0 xk Yk → ∀ i, g i xk y < -ε := by
      intro y hy hy_ret i
      by_contra hge
      push Not at hge
      apply hy_ret
      rw [show (0 : WithTop ℝ≥0) = ((0 : ℝ≥0) : WithTop ℝ≥0) from rfl,
        mem_coreRetainSet_coe_iff]
      exact ⟨hy, ⟨i, by simpa using hge⟩⟩
    by_cases hS : S = ∅
    · refine ⟨1 / 2, ⟨le_rfl, by norm_num⟩,
        coreAlgo_convex_combo_feasible_of_margin (rReal := 0) (m := 1) hM hsc hg_le_M hxk hxnext hY
          ⟨le_rfl, by norm_num⟩ fun y hy hy_ret ↦ ?_⟩
      exfalso
      have hmemS : y ∈ S := Finset.mem_sdiff.mpr ⟨hy, hy_ret⟩
      rw [hS] at hmemS
      exact Finset.notMem_empty y hmemS
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
      have : Finite I := hsc.finite_index
      let _ : Fintype I := Fintype.ofFinite I
      obtain ⟨i₀⟩ := hsc.nonempty_index
      let pairs : Finset (Y × I) := S ×ˢ (Finset.univ : Finset I)
      have hpairs_ne : pairs.Nonempty := hSne.product ⟨i₀, Finset.mem_univ i₀⟩
      let m : ℝ := pairs.inf' hpairs_ne (fun p ↦ (1 / 2 : ℝ) * (-ε - g p.2 xk p.1))
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        rintro ⟨y, i⟩ hp
        rw [Finset.mem_product] at hp
        have hy_sdiff := Finset.mem_sdiff.mp hp.1
        linarith [hdrop_lt y hy_sdiff.1 hy_sdiff.2 i]
      let B : ℝ := |-ε - 0| + M + 1
      have hB_pos : 0 < B := by positivity
      let lamStar : ℝ := 1 - min (1 / 2) (m / B)
      have hlamStar : lamStar ∈ Set.Ico (1 / 2 : ℝ) 1 := by
        have hmin_pos : 0 < min (1 / 2) (m / B) := lt_min (by norm_num) (div_pos hm_pos hB_pos)
        have hmin_le : min (1 / 2) (m / B) ≤ 1 / 2 := min_le_left _ _
        exact ⟨by linarith, by linarith⟩
      refine ⟨lamStar, hlamStar, coreAlgo_convex_combo_feasible_of_margin (rReal := 0) (m := m)
        hM hsc hg_le_M hxk hxnext hY hlamStar fun y hy hy_ret i ↦ ?_⟩
      have h1m_le : 1 - lamStar ≤ m / B := by
        dsimp [lamStar]
        linarith [min_le_right (1 / 2 : ℝ) (m / B)]
      have hbound : (1 - lamStar) * (|-ε - 0| + M + 1) ≤ m := by
        calc (1 - lamStar) * (|-ε - 0| + M + 1)
            = (1 - lamStar) * B := rfl
          _ ≤ (m / B) * B := mul_le_mul_of_nonneg_right h1m_le hB_pos.le
          _ = m := div_mul_cancel₀ _ hB_pos.ne'
      have hy_S : y ∈ S := Finset.mem_sdiff.mpr ⟨hy, hy_ret⟩
      have hmem : (y, i) ∈ pairs := Finset.mem_product.mpr ⟨hy_S, Finset.mem_univ i⟩
      have hm_le : m ≤ (1 / 2 : ℝ) * (-ε - g i xk y) :=
        Finset.inf'_le (fun p : Y × I ↦ (1 / 2 : ℝ) * (-ε - g p.2 xk p.1)) hmem
      exact ⟨by linarith [hdrop_lt y hy hy_ret i], hbound, by linarith⟩

private lemma coreAlgo_step_secant_bound {E Y I : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MetricSpace Y] {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ε : ℝ} (hsc : IsSipStrictlyConvex X f g)
    {δBk : ℝ} (hδBk : 0 ≤ δBk) {xk xnext : E} {Yk : Finset Y}
    (hxk : IsSipApproxSol X f g ε (Yk : Set Y) δBk xk)
    (hxnext_X : xnext ∈ X)
    {lamStar : ℝ} (hlamStar : lamStar ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hfeas : ∀ lam ∈ Set.Icc lamStar 1,
      lam • xk + (1 - lam) • xnext ∈ sipFeasibleSet X g ε (Yk : Set Y)) :
    ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      f xk ≤ f (lam • xk + (1 - lam) • xnext) + (1 / (1 - lamStar)) * δBk := by
  have hcomp_Yk : IsCompact (sipFeasibleSet X g ε (Yk : Set Y)) :=
    isCompact_sipFeasibleSet hsc.isCompact
      fun i y _ ↦ hsc.to_isSipContinuousOn.continuousOn_g_left i y
  have hbdd : BddBelow (f '' sipFeasibleSet X g ε (Yk : Set Y)) :=
    (hcomp_Yk.image_of_continuousOn (hsc.continuousOn_f.mono sipFeasibleSet_subset)).bddBelow
  have h1m_pos : 0 < 1 - lamStar := sub_pos.mpr hlamStar.2
  have h1m_le_one : 1 - lamStar ≤ 1 := by linarith [hlamStar.1]
  intro lam hlam
  by_cases hge : lamStar ≤ lam
  · have hmem := hfeas lam ⟨hge, hlam.2⟩
    have hle := hxk.le_of_mem hbdd hmem
    have hδ_le : δBk ≤ (1 / (1 - lamStar)) * δBk := by
      calc δBk = (1 : ℝ) * δBk := (one_mul _).symm
        _ ≤ (1 / (1 - lamStar)) * δBk :=
          mul_le_mul_of_nonneg_right ((one_le_div h1m_pos).mpr h1m_le_one) hδBk
    linarith
  · push Not at hge
    have hmemStar := hfeas lamStar ⟨le_rfl, hlamStar.2.le⟩
    have hleStar := hxk.le_of_mem hbdd hmemStar
    let z : E := lam • xk + (1 - lam) • xnext
    let zStar : E := lamStar • xk + (1 - lamStar) • xnext
    have hz_X : z ∈ X :=
      hsc.convex (sipFeasibleSet_subset hxk.mem) hxnext_X hlam.1 (sub_nonneg.mpr hlam.2)
        (add_sub_cancel lam 1)
    have h1m_lam_pos : 0 < 1 - lam := by linarith [hlamStar.2]
    let a : ℝ := (1 - lamStar) / (1 - lam)
    let b : ℝ := (lamStar - lam) / (1 - lam)
    have ha_pos : 0 < a := div_pos h1m_pos h1m_lam_pos
    have hb_nn : 0 ≤ b := div_nonneg (by linarith) h1m_lam_pos.le
    have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
    have ha_lam : a * lam + b = lamStar := by dsimp [a, b]; field_simp; ring
    have ha_one : a * (1 - lam) = 1 - lamStar := by dsimp [a]; field_simp
    have hz_comb : a • z + b • xk = zStar := by
      calc a • z + b • xk
          = (a * lam + b) • xk + (a * (1 - lam)) • xnext := by dsimp [z]; module
        _ = zStar := by rw [ha_lam, ha_one]
    have hconv := hsc.strictConvexOn_f.convexOn.2 hz_X (sipFeasibleSet_subset hxk.mem)
      ha_pos.le hb_nn hab
    simp only [smul_eq_mul] at hconv
    rw [hz_comb] at hconv
    have hmul_a : a * (f xk - f z) ≤ δBk := by
      have h1 : f xk - f zStar ≤ δBk := by linarith
      have h2 : a * (f xk - f z) ≤ f xk - f zStar := by
        have hfx_eq : f xk = (a + b) * f xk := by rw [hab, one_mul]
        linarith
      exact h2.trans h1
    have hinv_pos : 0 < (1 - lam) / (1 - lamStar) := div_pos h1m_lam_pos h1m_pos
    have hprod : ((1 - lam) / (1 - lamStar)) * a = 1 := by dsimp [a]; field_simp
    have hdiff_le : f xk - f z ≤ ((1 - lam) / (1 - lamStar)) * δBk := by
      have h1 := mul_le_mul_of_nonneg_left hmul_a hinv_pos.le
      have h2 : ((1 - lam) / (1 - lamStar)) * (a * (f xk - f z)) = f xk - f z := by
        calc ((1 - lam) / (1 - lamStar)) * (a * (f xk - f z))
            = (((1 - lam) / (1 - lamStar)) * a) * (f xk - f z) := by ring
          _ = f xk - f z := by rw [hprod, one_mul]
      linarith
    have hfrac_le : (1 - lam) / (1 - lamStar) ≤ 1 / (1 - lamStar) :=
      div_le_div_of_nonneg_right (by linarith [hlam.1]) h1m_pos.le
    have hmul_le : ((1 - lam) / (1 - lamStar)) * δBk ≤ (1 / (1 - lamStar)) * δBk :=
      mul_le_mul_of_nonneg_right hfrac_le hδBk
    linarith

/-- Helper for essential objective monotonicity along a sequence satisfying the core algorithm
step conditions without requiring the non-termination violation check. -/
theorem coreAlgo_monotone_aux
    {E Y I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ε : ℝ} {ρ : WithTop ℝ≥0} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {x : ℕ → E} {Yset : ℕ → Finset Y}
    (hsc : IsSipStrictlyConvex X f g)
    (hparam : IsCoreParamValid δBar δUnder ρ)
    (hx : ∀ k : ℕ, IsSipApproxSol X f g ε (Yset k : Set Y) (δBar k) (x k))
    (hY : ∀ k : ℕ, coreRetainSet g ε ρ (x k) (Yset k) ⊆ Yset (k + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ k : ℕ, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        f (x k) ≤ f (lam • x k + (1 - lam) • x (k + 1)) + C * δBar k) ∧
      ∃ ν : ℕ → ℝ, Tendsto ν atTop (𝓝 0) ∧ Monotone (fun k ↦ f (x k) + ν k) := by
  obtain ⟨M, hM, hg_le_M⟩ := sip_uniform_upper_bound hsc
  have hstep_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      f (x k) ≤ f (lam • x k + (1 - lam) • x (k + 1)) + C * δBar k := by
    rcases hparam.2.2.2 with ⟨k₀, hk₀⟩ | ⟨_, hρ⟩
    · have hper : ∀ k : ℕ, ∃ lamStar ∈ Set.Ico (1 / 2 : ℝ) 1,
          ∀ lam ∈ Set.Icc (0 : ℝ) 1,
            f (x k) ≤ f (lam • x k + (1 - lam) • x (k + 1)) + (1 / (1 - lamStar)) * δBar k := by
        intro k
        obtain ⟨lamStar, hlamStar, hfeas⟩ := coreAlgo_convex_combo_feasible_exists hM hsc hg_le_M
          (hx k) (hx (k + 1)) (hY k)
        exact ⟨lamStar, hlamStar, coreAlgo_step_secant_bound hsc (hparam.deltaBar_nonneg k) (hx k)
          (sipFeasibleSet_subset (hx (k + 1)).mem) hlamStar hfeas⟩
      choose lamFn hlamFn hboundFn using hper
      let CFn : ℕ → ℝ := fun k ↦ 1 / (1 - lamFn k)
      have hCFn_nn : ∀ k, 0 ≤ CFn k := fun k ↦
        div_nonneg zero_le_one (sub_pos.mpr (hlamFn k).2).le
      let s₀ : Finset ℕ := Finset.range (k₀ + 1)
      have hs₀_ne : s₀.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k₀)⟩
      let C : ℝ := s₀.sup' hs₀_ne CFn
      have hC0 : CFn 0 ≤ C :=
        Finset.le_sup' CFn (Finset.mem_range.mpr (Nat.zero_lt_succ k₀))
      refine ⟨C, (hCFn_nn 0).trans hC0, fun k lam hlam ↦ ?_⟩
      by_cases hk : k < k₀ + 1
      · have hC_ge : CFn k ≤ C := Finset.le_sup' CFn (Finset.mem_range.mpr hk)
        have hmul : CFn k * δBar k ≤ C * δBar k :=
          mul_le_mul_of_nonneg_right hC_ge (hparam.deltaBar_nonneg k)
        exact (hboundFn k lam hlam).trans (add_le_add le_rfl hmul)
      · have hk_ge : k ≥ k₀ := by omega
        have hδ0 : δBar k = 0 := hk₀ k hk_ge
        simpa [hδ0] using hboundFn k lam hlam
    · let lamStar : ℝ := coreAlgoConstLamStar ε ρ M
      have hlamStar := coreAlgoConstLamStar_mem (ε := ε) (ρ := ρ) hM
      let C : ℝ := 1 / (1 - lamStar)
      refine ⟨C, div_nonneg zero_le_one (sub_pos.mpr hlamStar.2).le, fun k lam hlam ↦ ?_⟩
      have hfeas := coreAlgo_convex_combo_feasible_const hρ hM hsc hg_le_M
        (hx k) (hx (k + 1)) (hY k)
      exact coreAlgo_step_secant_bound hsc (hparam.deltaBar_nonneg k) (hx k)
        (sipFeasibleSet_subset (hx (k + 1)).mem) hlamStar hfeas lam hlam
  obtain ⟨C, hC_nn, hbound⟩ := hstep_bound
  let ν : ℕ → ℝ := fun k ↦ C * (∑ l ∈ Finset.range k, δBar l) - C * (∑' l : ℕ, δBar l)
  refine ⟨C, hC_nn, hbound, ν, ?_, ?_⟩
  · have hsum : Tendsto (fun k ↦ ∑ l ∈ Finset.range k, δBar l) atTop (𝓝 (∑' l : ℕ, δBar l)) :=
      hparam.summable_deltaBar.hasSum.tendsto_sum_nat
    simpa [ν, sub_self] using
      ((tendsto_const_nhds (x := C)).mul hsum).sub
        (tendsto_const_nhds (x := C * ∑' l : ℕ, δBar l))
  · refine monotone_nat_of_le_succ fun k ↦ ?_
    have h0 := hbound k 0 ⟨le_rfl, zero_le_one⟩
    simp only [zero_smul, sub_zero, one_smul, zero_add] at h0
    have hν_succ : ν (k + 1) = ν k + C * δBar k := by
      dsimp [ν]
      rw [Finset.sum_range_succ]
      ring
    linarith

/-- Essential monotonicity of `f (x k)` along any non-terminating sequence generated by the core
algorithm under strict convexity and valid algorithm parameters. -/
theorem coreAlgo_monotone
    {E Y I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ε : ℝ} {ρ : WithTop ℝ≥0} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ} {Y₀ : Finset Y}
    {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {Yset : ℕ → Finset Y}
    (hsc : IsSipStrictlyConvex X f g)
    (hparam : IsCoreParamValid δBar δUnder ρ)
    (hseq : IsCoreAlgoNontermSeq X f g ε ρ δBar δUnder Y₀ x y iStar Yset) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ k : ℕ, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        f (x k) ≤ f (lam • x k + (1 - lam) • x (k + 1)) + C * δBar k) ∧
      ∃ ν : ℕ → ℝ, Tendsto ν atTop (𝓝 0) ∧ Monotone (fun k ↦ f (x k) + ν k) :=
  coreAlgo_monotone_aux hsc hparam hseq.approxSol hseq.retain_subset

private lemma continuousOn_finset_sup' {E Y I : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    {S : Set (E × Y)} (s : Finset I) (hs : s.Nonempty) (g : I → E → Y → ℝ)
    (hg : ∀ i ∈ s, ContinuousOn (fun p : E × Y ↦ g i p.1 p.2) S) :
    ContinuousOn (fun p : E × Y ↦ s.sup' hs (fun i ↦ g i p.1 p.2)) S := by
  classical
  revert hs
  induction s using Finset.induction with
  | empty =>
    intro hs
    exact (Finset.not_nonempty_empty hs).elim
  | insert a s ha ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simpa using hg a (Finset.mem_singleton_self a)
    · have hfun : (fun p : E × Y ↦ (insert a s).sup' hs (fun i ↦ g i p.1 p.2)) =
          fun p : E × Y ↦ g a p.1 p.2 ⊔ s.sup' hs_ne (fun i ↦ g i p.1 p.2) := by
        ext p
        exact Finset.sup'_insert (f := fun i ↦ g i p.1 p.2) hs_ne
      rw [hfun]
      exact (hg a (Finset.mem_insert_self a s)).sup
        (ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) hs_ne)

private lemma tendsto_on_compact_continuousOn {E : Type*} [TopologicalSpace E]
    {X : Set E} {φ : ℕ → E} {xStar : E} {f : E → ℝ}
    (hf : ContinuousOn f X) (hx_mem : ∀ k, φ k ∈ X) (hxStar : xStar ∈ X)
    (htend : Tendsto φ atTop (𝓝 xStar)) :
    Tendsto (fun k ↦ f (φ k)) atTop (𝓝 (f xStar)) := by
  have htend_within : Tendsto φ atTop (𝓝[X] xStar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within φ htend
      (Filter.Eventually.of_forall hx_mem)
  exact (hf.continuousWithinAt hxStar).tendsto.comp htend_within

private lemma tendsto_pair_continuousOn {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    {X : Set E} {φ : ℕ → E} {ψ : ℕ → Y} {xStar : E} {yStar : Y} {h : E × Y → ℝ}
    (hh : ContinuousOn h (X ×ˢ Set.univ)) (hx_mem : ∀ k, φ k ∈ X) (hxStar : xStar ∈ X)
    (hx_tend : Tendsto φ atTop (𝓝 xStar)) (hy_tend : Tendsto ψ atTop (𝓝 yStar)) :
    Tendsto (fun k ↦ h (φ k, ψ k)) atTop (𝓝 (h (xStar, yStar))) := by
  have htend_within : Tendsto (fun k ↦ (φ k, ψ k)) atTop (𝓝[X ×ˢ Set.univ] (xStar, yStar)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun k ↦ (φ k, ψ k))
      (hx_tend.prodMk_nhds hy_tend) (Filter.Eventually.of_forall fun k ↦ ⟨hx_mem k, mem_univ _⟩)
  exact (hh.continuousWithinAt ⟨hxStar, mem_univ yStar⟩).tendsto.comp htend_within

private lemma exists_strictMono_tendsto_of_mapClusterPt {E : Type*} [PseudoMetricSpace E]
    {x : ℕ → E} {xStar : E} (hacc : MapClusterPt xStar atTop x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xStar) := by
  classical
  have hfreq : ∀ n : ℕ, ∀ m : ℕ, ∃ k > m, x k ∈ Metric.ball xStar (1 / ((n : ℝ) + 1)) := by
    intro n m
    have hball : Metric.ball xStar (1 / ((n : ℝ) + 1)) ∈ 𝓝 xStar :=
      Metric.ball_mem_nhds xStar (by positivity)
    have hfr := hacc.frequently hball
    rw [Filter.frequently_atTop] at hfr
    obtain ⟨k, hk_ge, hk_ball⟩ := hfr (m + 1)
    exact ⟨k, by omega, hk_ball⟩
  let step : ℕ → ℕ → ℕ := fun n m ↦ Nat.find (hfreq n m)
  have hstep_gt : ∀ n m : ℕ, m < step n m := fun n m ↦ (Nat.find_spec (hfreq n m)).1
  have hstep_ball : ∀ n m : ℕ, x (step n m) ∈ Metric.ball xStar (1 / ((n : ℝ) + 1)) :=
    fun n m ↦ (Nat.find_spec (hfreq n m)).2
  let φ : ℕ → ℕ := Nat.rec (step 0 0) (fun n prev ↦ step (n + 1) prev)
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ hstep_gt (n + 1) (φ n)
  have hφ_ball : ∀ n : ℕ, dist (x (φ n)) xStar < 1 / ((n : ℝ) + 1) := by
    intro n
    cases n with
    | zero => exact Metric.mem_ball.mp (hstep_ball 0 0)
    | succ m => exact Metric.mem_ball.mp (hstep_ball (m + 1) (φ m))
  refine ⟨φ, hφ_strict, Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn ↦ (hφ_ball n).trans_le ?_⟩
  calc (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    _ ≤ δ := hN.le

private lemma tendsto_mapClusterPt_of_subseq {E : Type*} [TopologicalSpace E]
    {x : ℕ → E} {φ : ℕ → ℕ} {xStar : E}
    (hφ : StrictMono φ) (htend : Tendsto (x ∘ φ) atTop (𝓝 xStar)) :
    MapClusterPt xStar atTop x := by
  have hle : map (x ∘ φ) atTop ≤ map x atTop := by
    change map x (map φ atTop) ≤ map x atTop
    exact map_mono hφ.tendsto_atTop
  exact (ClusterPt.of_le_nhds htend).mono hle

/-- Helper for accumulation-point feasibility without requiring the non-termination violation
check `∃ i, -(δUnder k i) < g i (x k) (y k i)`. -/
theorem coreAlgo_acc_pts_aux
    {E Y I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ε : ℝ} {ρ : WithTop ℝ≥0} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {Yset : ℕ → Finset Y}
    (hsc : IsSipStrictlyConvex X f g)
    (hparam : IsCoreParamValid δBar δUnder ρ)
    (hx : ∀ k : ℕ, IsSipApproxSol X f g ε (Yset k : Set Y) (δBar k) (x k))
    (hy : ∀ k : ℕ, ∀ i, IsAuxApproxMax g Set.univ i (x k) (δUnder k i) (y k i))
    (hiStar : ∀ k : ℕ, ∀ i, g i (x k) (y k i) ≤ g (iStar k) (x k) (y k (iStar k)))
    (hY_ret : ∀ k : ℕ, coreRetainSet g ε ρ (x k) (Yset k) ⊆ Yset (k + 1))
    (hY_vio : ∀ k : ℕ, y k (iStar k) ∈ Yset (k + 1))
    {xStar : E} (hacc : MapClusterPt xStar atTop x) :
    xStar ∈ sipFeasibleSet X g ε Set.univ := by
  have : CompactSpace Y := hsc.compactSpace_param
  have : Finite I := hsc.finite_index
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨i₀⟩ := hsc.nonempty_index
  have hIne : (Finset.univ : Finset I).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let gBar : E → Y → ℝ := fun z w ↦ Finset.univ.sup' hIne (fun i ↦ g i z w)
  let yBar : ℕ → Y := fun k ↦ y k (iStar k)
  have hgBar_cont : ContinuousOn (fun p : E × Y ↦ gBar p.1 p.2) (X ×ˢ Set.univ) :=
    continuousOn_finset_sup' Finset.univ hIne g fun i _ ↦ hsc.continuousOn_g i
  have hstep1a : ∀ k i z, g i (x k) z ≤ gBar (x k) (yBar k) + δUnder k i := by
    intro k i z
    have hcont_y : ContinuousOn (fun w ↦ g i (x k) w) Set.univ :=
      hsc.to_isSipContinuousOn.continuousOn_g_right (sipFeasibleSet_subset (hx k).mem) i
    have haux := (hy k i).le_add_of_isCompact isCompact_univ hcont_y (mem_univ z)
    have hmax : g i (x k) (y k i) ≤ g (iStar k) (x k) (yBar k) := hiStar k i
    have hsup : g (iStar k) (x k) (yBar k) ≤ gBar (x k) (yBar k) :=
      Finset.le_sup' (fun j ↦ g j (x k) (yBar k)) (Finset.mem_univ (iStar k))
    linarith
  have hstep1b : ∀ k, gBar (x (k + 1)) (yBar k) ≤ -ε := by
    intro k
    refine Finset.sup'_le hIne _ fun j _ ↦ ?_
    exact (mem_sipFeasibleSet_iff.mp (hx (k + 1)).mem).2 (yBar k)
      (Finset.mem_coe.mpr (hY_vio k)) j
  obtain ⟨φ₀, hφ₀_mono, hφ₀_tend⟩ := exists_strictMono_tendsto_of_mapClusterPt hacc
  have hxStar_mem : xStar ∈ X :=
    hsc.isCompact.isClosed.mem_of_tendsto hφ₀_tend
      (Filter.Eventually.of_forall fun l ↦ sipFeasibleSet_subset (hx (φ₀ l)).mem)
  obtain ⟨yStar, -, φ₁, hφ₁_mono, hy_tend⟩ :=
    isCompact_univ.tendsto_subseq (fun l ↦ mem_univ (yBar (φ₀ l)))
  let φ : ℕ → ℕ := φ₀ ∘ φ₁
  have hφ_mono : StrictMono φ := hφ₀_mono.comp hφ₁_mono
  have hx_tend : Tendsto (x ∘ φ) atTop (𝓝 xStar) := hφ₀_tend.comp hφ₁_mono.tendsto_atTop
  obtain ⟨C, _, hmon_lam, ν, hν_tend, hmon_u⟩ := coreAlgo_monotone_aux hsc hparam hx hY_ret
  obtain ⟨xStar2, hxStar2_mem, ψ, hψ_mono, hx2_tend⟩ :=
    hsc.isCompact.tendsto_subseq (fun l ↦ sipFeasibleSet_subset (hx (φ l + 1)).mem)
  let σ : ℕ → ℕ := φ ∘ ψ
  have hσ_mono : StrictMono σ := hφ_mono.comp hψ_mono
  have hxσ_tend : Tendsto (x ∘ σ) atTop (𝓝 xStar) := hx_tend.comp hψ_mono.tendsto_atTop
  have hx_eq : xStar = xStar2 := by
    by_contra hne
    let mid : E := (1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • xStar2
    have hmid_mem : mid ∈ X :=
      hsc.convex hxStar_mem hxStar2_mem (by norm_num) (by norm_num) (by norm_num)
    have hhalf_tend : Tendsto (fun j ↦ (1 / 2 : ℝ) • x (σ j) + (1 / 2 : ℝ) • x (σ j + 1))
        atTop (𝓝 mid) :=
      (tendsto_const_nhds.smul hxσ_tend).add (tendsto_const_nhds.smul hx2_tend)
    have hmid_X_mem : ∀ j, (1 / 2 : ℝ) • x (σ j) + (1 / 2 : ℝ) • x (σ j + 1) ∈ X := fun j ↦
      hsc.convex (sipFeasibleSet_subset (hx (σ j)).mem)
        (sipFeasibleSet_subset (hx (σ j + 1)).mem) (by norm_num) (by norm_num) (by norm_num)
    have hf_σ : Tendsto (fun j ↦ f (x (σ j))) atTop (𝓝 (f xStar)) :=
      tendsto_on_compact_continuousOn hsc.continuousOn_f
        (fun j ↦ sipFeasibleSet_subset (hx (σ j)).mem) hxStar_mem hxσ_tend
    have hf_mid : Tendsto (fun j ↦ f ((1 / 2 : ℝ) • x (σ j) + (1 / 2 : ℝ) • x (σ j + 1)))
        atTop (𝓝 (f mid)) :=
      tendsto_on_compact_continuousOn hsc.continuousOn_f hmid_X_mem hmid_mem hhalf_tend
    have hδ_tend : Tendsto (fun j ↦ C * δBar (σ j)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        tendsto_const_nhds.mul (hparam.tendsto_deltaBar_zero.comp hσ_mono.tendsto_atTop)
    have hle_mid : f xStar ≤ f mid := by
      refine le_of_tendsto_of_tendsto hf_σ (by simpa only [add_zero] using hf_mid.add hδ_tend)
        (Filter.Eventually.of_forall fun j ↦ ?_)
      have h12 := hmon_lam (σ j) (1 / 2) ⟨by norm_num, by norm_num⟩
      simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using h12
    have hf_2 : Tendsto (fun j ↦ f (x (σ j + 1))) atTop (𝓝 (f xStar2)) :=
      tendsto_on_compact_continuousOn hsc.continuousOn_f
        (fun j ↦ sipFeasibleSet_subset (hx (σ j + 1)).mem) hxStar2_mem hx2_tend
    have hu_σ : Tendsto (fun j ↦ f (x (σ j)) + ν (σ j)) atTop (𝓝 (f xStar)) := by
      simpa only [Function.comp_apply, add_zero] using
        hf_σ.add (hν_tend.comp hσ_mono.tendsto_atTop)
    have hu_2 : Tendsto (fun j ↦ f (x (σ j + 1)) + ν (σ j + 1)) atTop (𝓝 (f xStar2)) := by
      simpa only [Function.comp_apply, add_zero] using
        hf_2.add (hν_tend.comp ((tendsto_add_atTop_nat 1).comp hσ_mono.tendsto_atTop))
    have hf_le1 : f xStar ≤ f xStar2 :=
      le_of_tendsto_of_tendsto hu_σ hu_2
        (Filter.Eventually.of_forall fun j ↦ hmon_u (Nat.le_succ (σ j)))
    have hf_le2 : f xStar2 ≤ f xStar :=
      le_of_tendsto_of_tendsto hu_2
        (hu_σ.comp (tendsto_add_atTop_nat 1))
        (Filter.Eventually.of_forall fun j ↦ hmon_u (hσ_mono (Nat.lt_succ_self j)))
    have hf_eq : f xStar = f xStar2 := le_antisymm hf_le1 hf_le2
    have hstrict := hsc.strictConvexOn_f.2 hxStar_mem hxStar2_mem hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hstrict
    change f mid < (1 / 2 : ℝ) * f xStar + (1 / 2 : ℝ) * f xStar2 at hstrict
    linarith
  subst hx_eq
  have hyσ_tend : Tendsto (yBar ∘ σ) atTop (𝓝 yStar) := hy_tend.comp hψ_mono.tendsto_atTop
  have hgBar_le : gBar xStar yStar ≤ -ε := by
    have hgBar_tend : Tendsto (fun j ↦ gBar (x (σ j + 1)) (yBar (σ j))) atTop
        (𝓝 (gBar xStar yStar)) :=
      tendsto_pair_continuousOn hgBar_cont
        (fun j ↦ sipFeasibleSet_subset (hx (σ j + 1)).mem) hxStar_mem hx2_tend hyσ_tend
    exact le_of_tendsto hgBar_tend (Filter.Eventually.of_forall fun j ↦ hstep1b (σ j))
  refine mem_sipFeasibleSet_iff.mpr ⟨hxStar_mem, fun z _ i ↦ ?_⟩
  have hg_tend : Tendsto (fun j ↦ g i (x (σ j)) z) atTop (𝓝 (g i xStar z)) :=
    tendsto_on_compact_continuousOn (hsc.to_isSipContinuousOn.continuousOn_g_left i z)
      (fun j ↦ sipFeasibleSet_subset (hx (σ j)).mem) hxStar_mem hxσ_tend
  have hgBar_tend : Tendsto (fun j ↦ gBar (x (σ j)) (yBar (σ j))) atTop
      (𝓝 (gBar xStar yStar)) :=
    tendsto_pair_continuousOn hgBar_cont
      (fun j ↦ sipFeasibleSet_subset (hx (σ j)).mem) hxStar_mem hxσ_tend hyσ_tend
  have hδu_tend : Tendsto (fun j ↦ δUnder (σ j) i) atTop (𝓝 0) :=
    (hparam.tendsto_deltaUnder_zero i).comp hσ_mono.tendsto_atTop
  have hle_gBar : g i xStar z ≤ gBar xStar yStar := by
    refine le_of_tendsto_of_tendsto hg_tend
      (by simpa only [add_zero] using hgBar_tend.add hδu_tend)
      (Filter.Eventually.of_forall fun j ↦ hstep1a (σ j) i z)
  exact hle_gBar.trans hgBar_le

/-- Every cluster point of a non-terminating core algorithm sequence belongs to
`Optimization.sipFeasibleSet X g ε Set.univ`. -/
theorem mem_sipFeasibleSet_of_mapClusterPt_coreAlgo
    {E Y I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ε : ℝ} {ρ : WithTop ℝ≥0} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ} {Y₀ : Finset Y}
    {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {Yset : ℕ → Finset Y}
    (hsc : IsSipStrictlyConvex X f g)
    (hparam : IsCoreParamValid δBar δUnder ρ)
    (hseq : IsCoreAlgoNontermSeq X f g ε ρ δBar δUnder Y₀ x y iStar Yset)
    {xStar : E} (hacc : MapClusterPt xStar atTop x) :
    xStar ∈ sipFeasibleSet X g ε Set.univ :=
  coreAlgo_acc_pts_aux hsc hparam hseq.approxSol hseq.auxMax hseq.iStar_max
    hseq.retain_subset hseq.violator_mem hacc

/-- Every subsequential limit of a non-terminating core algorithm sequence belongs to
`Optimization.sipFeasibleSet X g ε Set.univ`. -/
theorem mem_sipFeasibleSet_of_subseq_coreAlgo
    {E Y I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ε : ℝ} {ρ : WithTop ℝ≥0} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ} {Y₀ : Finset Y}
    {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {Yset : ℕ → Finset Y}
    (hsc : IsSipStrictlyConvex X f g)
    (hparam : IsCoreParamValid δBar δUnder ρ)
    (hseq : IsCoreAlgoNontermSeq X f g ε ρ δBar δUnder Y₀ x y iStar Yset)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : E}
    (htend : Tendsto (x ∘ φ) atTop (𝓝 xStar)) :
    xStar ∈ sipFeasibleSet X g ε Set.univ :=
  mem_sipFeasibleSet_of_mapClusterPt_coreAlgo hsc hparam hseq
    (tendsto_mapClusterPt_of_subseq hφ htend)

end CoreConvergenceLemmas

/-! ### 4. Convergence for `ε = 0` and Finite Termination for `ε > 0` -/

section CoreMainCorollaries

/-- Helper for global convergence of `ε = 0` core algorithm sequences to the unique SIP solution,
without requiring the non-termination violation check. -/
theorem tendsto_unique_min_of_coreAlgo_zero_aux
    {E Y I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ρ : WithTop ℝ≥0} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {Yset : ℕ → Finset Y}
    (hsc : IsSipStrictlyConvex X f g)
    (hparam : IsCoreParamValid δBar δUnder ρ)
    (hne : (sipFeasibleSet X g 0 Set.univ).Nonempty)
    (hx : ∀ k : ℕ, IsSipApproxSol X f g 0 (Yset k : Set Y) (δBar k) (x k))
    (hy : ∀ k : ℕ, ∀ i, IsAuxApproxMax g Set.univ i (x k) (δUnder k i) (y k i))
    (hiStar : ∀ k : ℕ, ∀ i, g i (x k) (y k i) ≤ g (iStar k) (x k) (y k (iStar k)))
    (hY_ret : ∀ k : ℕ, coreRetainSet g 0 ρ (x k) (Yset k) ⊆ Yset (k + 1))
    (hY_vio : ∀ k : ℕ, y k (iStar k) ∈ Yset (k + 1)) :
    ∃ xStar, xStar ∈ sipFeasibleSet X g 0 Set.univ ∧
      IsMinOn f (sipFeasibleSet X g 0 Set.univ) xStar ∧
      (∀ z ∈ sipFeasibleSet X g 0 Set.univ,
        IsMinOn f (sipFeasibleSet X g 0 Set.univ) z → z = xStar) ∧
      Tendsto x atTop (𝓝 xStar) := by
  classical
  obtain ⟨xStar, ⟨hxStar_mem, hxStar_min⟩, hxStar_uniq⟩ :=
    existsUnique_isMinOn_sip_of_isSipStrictlyConvex hsc hne
  refine ⟨xStar, hxStar_mem, hxStar_min, fun z hz hz_min ↦ hxStar_uniq z ⟨hz, hz_min⟩, ?_⟩
  by_contra hnot_tend
  rw [(nhds_basis_opens xStar).tendsto_right_iff] at hnot_tend
  push Not at hnot_tend
  obtain ⟨V, ⟨hxStar_V, hV_open⟩, hfreq⟩ := hnot_tend
  rw [Filter.frequently_atTop] at hfreq
  let step : ℕ → ℕ := fun m ↦ Nat.find (hfreq m)
  have hstep_ge : ∀ m, m ≤ step m := fun m ↦ (Nat.find_spec (hfreq m)).1
  have hstep_not : ∀ m, x (step m) ∉ V := fun m ↦ (Nat.find_spec (hfreq m)).2
  let φ : ℕ → ℕ := Nat.rec (step 0) (fun _ prev ↦ step (prev + 1))
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun n ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ n)) (hstep_ge _)
  have hφ_not : ∀ n, x (φ n) ∉ V := by
    intro n
    cases n with
    | zero => exact hstep_not 0
    | succ m => exact hstep_not (φ m + 1)
  obtain ⟨xStar2, hxStar2_mem, ψ, hψ_mono, hx2_tend⟩ :=
    hsc.isCompact.tendsto_subseq (fun n ↦ sipFeasibleSet_subset (hx (φ n)).mem)
  have hx2_not_V : xStar2 ∉ V := by
    have hx2_closed : xStar2 ∈ Vᶜ := hV_open.isClosed_compl.mem_of_tendsto hx2_tend
      (Filter.Eventually.of_forall fun j ↦ hφ_not (ψ j))
    exact hx2_closed
  have hx2_feas : xStar2 ∈ sipFeasibleSet X g 0 Set.univ :=
    coreAlgo_acc_pts_aux hsc hparam hx hy hiStar hY_ret hY_vio
      (tendsto_mapClusterPt_of_subseq (hφ_strict.comp hψ_mono) hx2_tend)
  have hf_le1 : f xStar ≤ f xStar2 := hxStar_min hx2_feas
  have hf_le2 : f xStar2 ≤ f xStar := by
    have hf_sub_tend : Tendsto (fun j ↦ f (x (φ (ψ j)))) atTop (𝓝 (f xStar2)) :=
      tendsto_on_compact_continuousOn hsc.continuousOn_f
        (fun j ↦ sipFeasibleSet_subset (hx (φ (ψ j))).mem) hxStar2_mem hx2_tend
    have hδ_tend : Tendsto (fun j ↦ δBar (φ (ψ j))) atTop (𝓝 0) :=
      hparam.tendsto_deltaBar_zero.comp (hφ_strict.comp hψ_mono).tendsto_atTop
    have hupper : ∀ j : ℕ, f (x (φ (ψ j))) ≤ f xStar + δBar (φ (ψ j)) := by
      intro j
      have hcomp_k : IsCompact (sipFeasibleSet X g 0 (Yset (φ (ψ j)) : Set Y)) :=
        isCompact_sipFeasibleSet hsc.isCompact
          fun i y _ ↦ hsc.to_isSipContinuousOn.continuousOn_g_left i y
      have hbdd_k : BddBelow (f '' sipFeasibleSet X g 0 (Yset (φ (ψ j)) : Set Y)) :=
        (hcomp_k.image_of_continuousOn (hsc.continuousOn_f.mono sipFeasibleSet_subset)).bddBelow
      have hxStar_in_k : xStar ∈ sipFeasibleSet X g 0 (Yset (φ (ψ j)) : Set Y) :=
        sipFeasibleSet_anti_indexSet (subset_univ _) hxStar_mem
      exact (hx (φ (ψ j))).le_of_mem hbdd_k hxStar_in_k
    exact le_of_tendsto_of_tendsto hf_sub_tend
      (by simpa only [add_zero] using tendsto_const_nhds.add hδ_tend)
      (Filter.Eventually.of_forall hupper)
  have hx2_min : IsMinOn f (sipFeasibleSet X g 0 Set.univ) xStar2 := fun z hz ↦
    le_trans (le_antisymm hf_le1 hf_le2).symm.le (hxStar_min hz)
  have hx_eq : xStar2 = xStar := hxStar_uniq xStar2 ⟨hx2_feas, hx2_min⟩
  rw [hx_eq] at hx2_not_V
  exact hx2_not_V hxStar_V

/-- Under strict convexity, valid parameters, and feasibility of `F₀(Y)`, any non-terminating
sequence generated by the core algorithm with `ε = 0` converges to the unique SIP solution. -/
theorem tendsto_unique_min_of_coreAlgo_zero
    {E Y I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ρ : WithTop ℝ≥0} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ} {Y₀ : Finset Y}
    {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {Yset : ℕ → Finset Y}
    (hsc : IsSipStrictlyConvex X f g)
    (hparam : IsCoreParamValid δBar δUnder ρ)
    (hne : (sipFeasibleSet X g 0 Set.univ).Nonempty)
    (hseq : IsCoreAlgoNontermSeq X f g 0 ρ δBar δUnder Y₀ x y iStar Yset) :
    ∃ xStar, xStar ∈ sipFeasibleSet X g 0 Set.univ ∧
      IsMinOn f (sipFeasibleSet X g 0 Set.univ) xStar ∧
      (∀ z ∈ sipFeasibleSet X g 0 Set.univ,
        IsMinOn f (sipFeasibleSet X g 0 Set.univ) z → z = xStar) ∧
      Tendsto x atTop (𝓝 xStar) :=
  tendsto_unique_min_of_coreAlgo_zero_aux hsc hparam hne hseq.approxSol hseq.auxMax
    hseq.iStar_max hseq.retain_subset hseq.violator_mem

/-- Under strict convexity and valid parameters, no non-terminating sequence can be generated by
the core algorithm for any strictly positive restriction parameter `ε > 0`. -/
theorem not_isCoreAlgoNontermSeq_of_pos
    {E Y I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ε : ℝ} {ρ : WithTop ℝ≥0} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ} {Y₀ : Finset Y}
    {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {Yset : ℕ → Finset Y}
    (hsc : IsSipStrictlyConvex X f g)
    (hparam : IsCoreParamValid δBar δUnder ρ)
    (hε : 0 < ε) :
    ¬ IsCoreAlgoNontermSeq X f g ε ρ δBar δUnder Y₀ x y iStar Yset := by
  intro hseq
  have : CompactSpace Y := hsc.compactSpace_param
  have : Finite I := hsc.finite_index
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨i₀⟩ := hsc.nonempty_index
  have hIne : (Finset.univ : Finset I).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let gBar : E → Y → ℝ := fun z w ↦ Finset.univ.sup' hIne (fun i ↦ g i z w)
  let yBar : ℕ → Y := fun k ↦ y k (iStar k)
  have hgBar_cont : ContinuousOn (fun p : E × Y ↦ gBar p.1 p.2) (X ×ˢ Set.univ) :=
    continuousOn_finset_sup' Finset.univ hIne g fun i _ ↦ hsc.continuousOn_g i
  obtain ⟨xStar, hxStar_mem, φ₀, hφ₀_mono, hx₀_tend⟩ :=
    hsc.isCompact.tendsto_subseq (fun k ↦ sipFeasibleSet_subset (hseq.approxSol k).mem)
  obtain ⟨yStar, -, φ₁, hφ₁_mono, hy_tend⟩ :=
    isCompact_univ.tendsto_subseq (fun l ↦ mem_univ (yBar (φ₀ l)))
  let φ : ℕ → ℕ := φ₀ ∘ φ₁
  have hφ_mono : StrictMono φ := hφ₀_mono.comp hφ₁_mono
  have hx_tend : Tendsto (x ∘ φ) atTop (𝓝 xStar) := hx₀_tend.comp hφ₁_mono.tendsto_atTop
  have hxStar_feas : xStar ∈ sipFeasibleSet X g ε Set.univ :=
    mem_sipFeasibleSet_of_subseq_coreAlgo hsc hparam hseq hφ_mono hx_tend
  have hgBar_le_neg : gBar xStar yStar ≤ -ε :=
    Finset.sup'_le hIne _ fun i _ ↦ (mem_sipFeasibleSet_iff.mp hxStar_feas).2 yStar (mem_univ _) i
  have hlower : ∀ k : ℕ, -(∑ j : I, δUnder k j) ≤ gBar (x k) (yBar k) := by
    intro k
    obtain ⟨ik, hik⟩ := hseq.exists_violator k
    have hik_sum : δUnder k ik ≤ ∑ j : I, δUnder k j :=
      Finset.single_le_sum (fun j _ ↦ hparam.deltaUnder_nonneg k j) (Finset.mem_univ ik)
    have hmax : g ik (x k) (y k ik) ≤ g (iStar k) (x k) (yBar k) := hseq.iStar_max k ik
    have hsup : g (iStar k) (x k) (yBar k) ≤ gBar (x k) (yBar k) :=
      Finset.le_sup' (fun j ↦ g j (x k) (yBar k)) (Finset.mem_univ (iStar k))
    linarith
  have hsum_tend : Tendsto (fun l ↦ -(∑ j : I, δUnder (φ l) j)) atTop (𝓝 0) := by
    classical
    have hs : Tendsto (fun k ↦ ∑ j : I, δUnder k j) atTop (𝓝 0) := by
      have hs_gen : ∀ s : Finset I, Tendsto (fun k ↦ ∑ j ∈ s, δUnder k j) atTop (𝓝 0) := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          have hadd : Tendsto (fun k ↦ δUnder k a + ∑ j ∈ s, δUnder k j) atTop (𝓝 (0 + 0)) :=
            (hparam.tendsto_deltaUnder_zero a).add ih
          simpa only [Finset.sum_insert ha, zero_add] using hadd
      exact hs_gen Finset.univ
    simpa only [Function.comp_apply, neg_zero] using (hs.comp hφ_mono.tendsto_atTop).neg
  have hgBar_tend : Tendsto (fun l ↦ gBar (x (φ l)) (yBar (φ l))) atTop (𝓝 (gBar xStar yStar)) :=
    tendsto_pair_continuousOn hgBar_cont
      (fun l ↦ sipFeasibleSet_subset (hseq.approxSol (φ l)).mem) hxStar_mem hx_tend hy_tend
  have h0_le : 0 ≤ gBar xStar yStar :=
    le_of_tendsto_of_tendsto hsum_tend hgBar_tend (Filter.Eventually.of_forall fun l ↦ hlower (φ l))
  linarith

/-- Under strict convexity and valid parameters, any core algorithm execution trace for `ε > 0`
has a finite stopping index `kEnd ≠ ⊤`. -/
theorem isCoreAlgoTrace_finite_of_pos
    {E Y I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ε : ℝ} {ρ : WithTop ℝ≥0} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ} {Y₀ : Finset Y}
    {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {Yset : ℕ → Finset Y} {kEnd : ℕ∞}
    (hsc : IsSipStrictlyConvex X f g)
    (hparam : IsCoreParamValid δBar δUnder ρ)
    (hε : 0 < ε)
    (htrace : IsCoreAlgoTrace X f g ε ρ δBar δUnder Y₀ x y iStar Yset kEnd) :
    kEnd ≠ ⊤ := by
  intro htop
  rw [htop, isCoreAlgoTrace_top_iff] at htrace
  exact not_isCoreAlgoNontermSeq_of_pos hsc hparam hε htrace

/-- When a core algorithm execution trace terminates at `kEnd = (kStar : ℕ∞)` via the sign test
`∀ i, g i (x kStar) (y kStar i) ≤ -(δUnder kStar i)`, the terminal iterate `x kStar` is feasible
for the nominal SIP (`x kStar ∈ F₀(Y)`) and satisfies the restricted optimality bound
`f (x kStar) ≤ sInf (f '' F_{-ε}(Y)) + δBar kStar` whenever `F_{-ε}(Y)` is nonempty (equation
`(1.4)` of `arXiv:2105.08417v2`). -/
theorem isCoreAlgoTrace_term_approxSol
    {E Y I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ε : ℝ} {ρ : WithTop ℝ≥0} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ} {Y₀ : Finset Y}
    {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {Yset : ℕ → Finset Y} {kStar : ℕ}
    (hsc : IsSipStrictlyConvex X f g)
    (htrace : IsCoreAlgoTrace X f g ε ρ δBar δUnder Y₀ x y iStar Yset (kStar : ℕ∞))
    (hterm : ∀ i, g i (x kStar) (y kStar i) ≤ -(δUnder kStar i)) :
    x kStar ∈ sipFeasibleSet X g 0 Set.univ ∧
      ((sipFeasibleSet X g ε Set.univ).Nonempty →
        f (x kStar) ≤ sInf (f '' sipFeasibleSet X g ε Set.univ) + δBar kStar) ∧
      (∀ z ∈ sipFeasibleSet X g ε Set.univ, f (x kStar) ≤ f z + δBar kStar) := by
  have : CompactSpace Y := hsc.compactSpace_param
  obtain ⟨hx_sol, hy_aux, _, _⟩ := htrace.2.2 kStar rfl
  have hx_zero : x kStar ∈ sipFeasibleSet X g 0 Set.univ :=
    mem_sipFeasibleSet_iff.mpr ⟨sipFeasibleSet_subset hx_sol.mem, fun z _ i ↦ by
      have hadd := (hy_aux i).le_add_of_isCompact isCompact_univ
        (hsc.to_isSipContinuousOn.continuousOn_g_right (sipFeasibleSet_subset hx_sol.mem) i)
        (mem_univ z)
      linarith [hterm i]⟩
  have hcomp_Yk : IsCompact (sipFeasibleSet X g ε (Yset kStar : Set Y)) :=
    isCompact_sipFeasibleSet hsc.isCompact
      fun i w _ ↦ hsc.to_isSipContinuousOn.continuousOn_g_left i w
  have hbdd_Yk : BddBelow (f '' sipFeasibleSet X g ε (Yset kStar : Set Y)) :=
    (hcomp_Yk.image_of_continuousOn (hsc.continuousOn_f.mono sipFeasibleSet_subset)).bddBelow
  exact ⟨hx_zero, fun hne ↦ hx_sol.le_sInf_add_of_subset (subset_univ _) hbdd_Yk hne,
    fun z hz ↦ hx_sol.le_of_mem hbdd_Yk (sipFeasibleSet_anti_indexSet (subset_univ _) hz)⟩

end CoreMainCorollaries

end Papers.arxiv_2105_08417
