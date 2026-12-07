module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jochen Schmid and Miltiadis Poursanidis, "Approximate solutions of convex semi-infinite
optimization problems in finitely many iterations", arXiv:2105.08417,
https://arxiv.org/abs/2105.08417. Original paper copyright (c) 2021 Jochen Schmid and
Miltiadis Poursanidis, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2105_08417.CoreAlgorithm

/-!
# Sequential Adaptive Discretization Algorithm: Finite Termination and Convergence

Formalization of Section 4 of Jochen Schmid and Miltiadis Poursanidis, *Approximate solutions of
convex semi-infinite optimization problems in finitely many iterations* (`arXiv:2105.08417`),
built over `Papers.arxiv_2105_08417.CoreAlgorithm`:

1. **Feasible finite-termination inner loop (`Papers.arxiv_2105_08417.IsFeasFiniteTrace`)**:
   execution
   traces of the adaptive restriction-reduction core routine, reducing `εSeq` by `r > 1` on
   infeasible discretized subproblems and updating `Yset` via
   `Papers.arxiv_2105_08417.coreRetainSet` plus
   `{y k (iStar k)}` until the dual termination test holds, with positivity and monotonicity APIs.
2. **Finite termination of the inner loop (`Papers.arxiv_2105_08417.feasFinite_terminates`,
   `Papers.arxiv_2105_08417.exists_isFeasFiniteTrace`)**: under strict convexity, valid
   parameters, strict
   feasibility, `1 < r`, and `0 < ε₀`, every trace terminates at a finite index `kStar` yielding a
   nominal feasible point `x kStar ∈ F₀(Y)` satisfying the restricted optimality bound and
   `εSeq kStar ∈ (0, ε₀]`; moreover valid traces exist for any initial finite discretization.
3. **Sequential outer algorithm (`Papers.arxiv_2105_08417.IsSeqAlgoTrace`,
   `Papers.arxiv_2105_08417.exists_isSeqAlgoTrace`)**: execution traces iteratively calling the
   inner routine
   with shifted tolerances `k ↦ δBar (m + k)` and shrinking initial restrictions
   `εInit (m + 1) = εOut m / r`, with geometric decay `εInit m ≤ ε₀₀ / r ^ m` and non-vacuity
   for any stopping horizon `mEnd : ℕ∞`.
4. **Finite-iteration `δ`-approximation and asymptotic convergence
   (`Papers.arxiv_2105_08417.seqAlgo_approxSol`,
   `Papers.arxiv_2105_08417.exists_seqAlgo_stopping_index`,
   `Papers.arxiv_2105_08417.seqAlgo_explicit_stopping_index_of_lipschitzOnWith`,
   `Papers.arxiv_2105_08417.exists_seqAlgo_stopping_index_of_lipschitzOnWith`,
   `Papers.arxiv_2105_08417.tendsto_unique_min_of_seqAlgo`)**: finite termination at a
   `δ`-approximate
   solution for an explicit a priori iteration bound (including the closed-form logarithmic bound
   under Lipschitz continuity), and global convergence of infinite runs to the unique SIP solution.

## Main declarations

- `Papers.arxiv_2105_08417.IsFeasFiniteTrace`, `Papers.arxiv_2105_08417.isFeasFiniteTrace_def`,
  `Papers.arxiv_2105_08417.isFeasFiniteTrace_iff`,
  `Papers.arxiv_2105_08417.IsFeasFiniteTrace.εSeq_pos`,
  `Papers.arxiv_2105_08417.IsFeasFiniteTrace.εSeq_antitone`,
  `Papers.arxiv_2105_08417.IsFeasFiniteTrace.εSeq_le_init`.
- `Papers.arxiv_2105_08417.feasFinite_terminates`,
  `Papers.arxiv_2105_08417.exists_isFeasFiniteTrace`.
- `Papers.arxiv_2105_08417.IsSeqAlgoTrace`, `Papers.arxiv_2105_08417.isSeqAlgoTrace_def`,
  `Papers.arxiv_2105_08417.isSeqAlgoTrace_iff`,
  `Papers.arxiv_2105_08417.IsSeqAlgoTrace.εInit_pos`,
  `Papers.arxiv_2105_08417.IsSeqAlgoTrace.εOut_pos`,
  `Papers.arxiv_2105_08417.IsSeqAlgoTrace.εInit_le_div_pow`,
  `Papers.arxiv_2105_08417.IsSeqAlgoTrace.εOut_le_div_pow`,
  `Papers.arxiv_2105_08417.exists_isSeqAlgoTrace`.
- `Papers.arxiv_2105_08417.seqAlgo_approxSol`,
  `Papers.arxiv_2105_08417.exists_seqAlgo_stopping_index`,
  `Papers.arxiv_2105_08417.seqAlgo_explicit_stopping_index_of_lipschitzOnWith`,
  `Papers.arxiv_2105_08417.exists_seqAlgo_stopping_index_of_lipschitzOnWith`,
  `Papers.arxiv_2105_08417.tendsto_unique_min_of_seqAlgo`.

## Source correspondence

Anchored to `main.tex` (Section 4, `arXiv:2105.08417v2`):
- Algorithm 4.1: `Papers.arxiv_2105_08417.IsFeasFiniteTrace`.
- Algorithm 4.2 (Eq. (4.1)): `Papers.arxiv_2105_08417.IsSeqAlgoTrace`.
- Lemma 4.3 (Eq. (4.2), Eq. (4.3)): `Papers.arxiv_2105_08417.feasFinite_terminates`,
  `Papers.arxiv_2105_08417.exists_isFeasFiniteTrace`.
- Theorem 4.4 (Eq. (4.10)):
  `Papers.arxiv_2105_08417.seqAlgo_approxSol`,
  `Papers.arxiv_2105_08417.exists_seqAlgo_stopping_index`.
- Lipschitz stopping-index remark (lines 984–994):
  `Papers.arxiv_2105_08417.seqAlgo_explicit_stopping_index_of_lipschitzOnWith`,
  `Papers.arxiv_2105_08417.exists_seqAlgo_stopping_index_of_lipschitzOnWith`.
- Corollary 4.5: `Papers.arxiv_2105_08417.tendsto_unique_min_of_seqAlgo`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped NNReal

open PaperLib.Optimization

namespace Papers.arxiv_2105_08417

/-! ### 1. Inner Finitely Terminating Routine -/

section FeasFinite

/-- Execution trace of the inner finitely terminating adaptive discretization routine up to
stopping index `kEnd : ℕ∞`. Starting from `εSeq 0 = ε₀` and `Yset 0 = Y₀`, each step
`(k : ℕ∞) < kEnd` either detects infeasibility of `SIP_{-εSeq k}(Yset k)` and divides `εSeq` by
`r` while keeping `Yset` unchanged, or computes approximate SIP/auxiliary solutions, picks a
strongest violator `y k (iStar k)` exceeding `-δUnder k i` for some `i`, keeps `εSeq` unchanged,
and updates `Yset` to
`Papers.arxiv_2105_08417.coreRetainSet g (εSeq k) ρ (x k) (Yset k) ∪ {y k (iStar k)}`.
If `kEnd = (kStar : ℕ∞)`, step `kStar` is feasible and satisfies the dual termination condition
`∀ i, g i (x kStar) (y kStar i) ≤ -(δUnder kStar i)`. -/
@[expose]
def IsFeasFiniteTrace {E Y I : Type*} (X : Set E) (f : E → ℝ) (g : I → E → Y → ℝ)
    (ρ : WithTop ℝ≥0) (r ε₀ : ℝ) (δBar : ℕ → ℝ) (δUnder : ℕ → I → ℝ) (Y₀ : Finset Y)
    (x : ℕ → E) (y : ℕ → I → Y) (iStar : ℕ → I) (εSeq : ℕ → ℝ) (Yset : ℕ → Finset Y)
    (kEnd : ℕ∞) : Prop :=
  εSeq 0 = ε₀ ∧ Yset 0 = Y₀ ∧
    (∀ k : ℕ, (k : ℕ∞) < kEnd →
      (sipFeasibleSet X g (εSeq k) (Yset k : Set Y) = ∅ ∧
        εSeq (k + 1) = εSeq k / r ∧ Yset (k + 1) = Yset k) ∨
      (IsSipApproxSol X f g (εSeq k) (Yset k : Set Y) (δBar k) (x k) ∧
        (∀ i, IsAuxApproxMax g Set.univ i (x k) (δUnder k i) (y k i)) ∧
        (∀ i, g i (x k) (y k i) ≤ g (iStar k) (x k) (y k (iStar k))) ∧
        (∃ i, -(δUnder k i) < g i (x k) (y k i)) ∧ εSeq (k + 1) = εSeq k ∧
        Yset (k + 1) = (let _ : DecidableEq Y := Classical.decEq Y
          coreRetainSet g (εSeq k) ρ (x k) (Yset k) ∪ {y k (iStar k)}))) ∧
    (∀ kStar : ℕ, kEnd = (kStar : ℕ∞) →
      IsSipApproxSol X f g (εSeq kStar) (Yset kStar : Set Y) (δBar kStar) (x kStar) ∧
        (∀ i, IsAuxApproxMax g Set.univ i (x kStar) (δUnder kStar i) (y kStar i)) ∧
        ∀ i, g i (x kStar) (y kStar i) ≤ -(δUnder kStar i))

/-- Definitional expansion of `Papers.arxiv_2105_08417.IsFeasFiniteTrace`. -/
theorem isFeasFiniteTrace_def {E Y I : Type*} (X : Set E) (f : E → ℝ) (g : I → E → Y → ℝ)
    (ρ : WithTop ℝ≥0) (r ε₀ : ℝ) (δBar : ℕ → ℝ) (δUnder : ℕ → I → ℝ) (Y₀ : Finset Y)
    (x : ℕ → E) (y : ℕ → I → Y) (iStar : ℕ → I) (εSeq : ℕ → ℝ) (Yset : ℕ → Finset Y)
    (kEnd : ℕ∞) :
    IsFeasFiniteTrace X f g ρ r ε₀ δBar δUnder Y₀ x y iStar εSeq Yset kEnd =
      (εSeq 0 = ε₀ ∧ Yset 0 = Y₀ ∧
        (∀ k : ℕ, (k : ℕ∞) < kEnd →
          (sipFeasibleSet X g (εSeq k) (Yset k : Set Y) = ∅ ∧
            εSeq (k + 1) = εSeq k / r ∧ Yset (k + 1) = Yset k) ∨
          (IsSipApproxSol X f g (εSeq k) (Yset k : Set Y) (δBar k) (x k) ∧
            (∀ i, IsAuxApproxMax g Set.univ i (x k) (δUnder k i) (y k i)) ∧
            (∀ i, g i (x k) (y k i) ≤ g (iStar k) (x k) (y k (iStar k))) ∧
            (∃ i, -(δUnder k i) < g i (x k) (y k i)) ∧ εSeq (k + 1) = εSeq k ∧
            Yset (k + 1) = (let _ : DecidableEq Y := Classical.decEq Y
              coreRetainSet g (εSeq k) ρ (x k) (Yset k) ∪ {y k (iStar k)}))) ∧
        (∀ kStar : ℕ, kEnd = (kStar : ℕ∞) →
          IsSipApproxSol X f g (εSeq kStar) (Yset kStar : Set Y) (δBar kStar) (x kStar) ∧
            (∀ i, IsAuxApproxMax g Set.univ i (x kStar) (δUnder kStar i) (y kStar i)) ∧
            ∀ i, g i (x kStar) (y kStar i) ≤ -(δUnder kStar i))) := rfl

/-- Characterization of `Papers.arxiv_2105_08417.IsFeasFiniteTrace`. -/
@[simp, grind =]
theorem isFeasFiniteTrace_iff {E Y I : Type*} {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ρ : WithTop ℝ≥0} {r ε₀ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ} {Y₀ : Finset Y}
    {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {εSeq : ℕ → ℝ} {Yset : ℕ → Finset Y}
    {kEnd : ℕ∞} :
    IsFeasFiniteTrace X f g ρ r ε₀ δBar δUnder Y₀ x y iStar εSeq Yset kEnd ↔
      εSeq 0 = ε₀ ∧ Yset 0 = Y₀ ∧
        (∀ k : ℕ, (k : ℕ∞) < kEnd →
          (sipFeasibleSet X g (εSeq k) (Yset k : Set Y) = ∅ ∧
            εSeq (k + 1) = εSeq k / r ∧ Yset (k + 1) = Yset k) ∨
          (IsSipApproxSol X f g (εSeq k) (Yset k : Set Y) (δBar k) (x k) ∧
            (∀ i, IsAuxApproxMax g Set.univ i (x k) (δUnder k i) (y k i)) ∧
            (∀ i, g i (x k) (y k i) ≤ g (iStar k) (x k) (y k (iStar k))) ∧
            (∃ i, -(δUnder k i) < g i (x k) (y k i)) ∧ εSeq (k + 1) = εSeq k ∧
            Yset (k + 1) = (let _ : DecidableEq Y := Classical.decEq Y
              coreRetainSet g (εSeq k) ρ (x k) (Yset k) ∪ {y k (iStar k)}))) ∧
        (∀ kStar : ℕ, kEnd = (kStar : ℕ∞) →
          IsSipApproxSol X f g (εSeq kStar) (Yset kStar : Set Y) (δBar kStar) (x kStar) ∧
            (∀ i, IsAuxApproxMax g Set.univ i (x kStar) (δUnder kStar i) (y kStar i)) ∧
            ∀ i, g i (x kStar) (y kStar i) ≤ -(δUnder kStar i)) := Iff.rfl

private lemma coe_lt_of_add_one_coe_le {k : ℕ} {kEnd : ℕ∞}
    (hk : ((k + 1 : ℕ) : ℕ∞) ≤ kEnd) : (k : ℕ∞) < kEnd := by
  cases kEnd with
  | top => exact WithTop.coe_lt_top k
  | coe m => exact WithTop.coe_lt_coe.mpr (Nat.lt_of_succ_le (WithTop.coe_le_coe.mp hk))

private lemma IsFeasFiniteTrace.εSeq_nonneg {E Y I : Type*} {X : Set E} {f : E → ℝ}
    {g : I → E → Y → ℝ} {ρ : WithTop ℝ≥0} {r ε₀ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {Y₀ : Finset Y} {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {εSeq : ℕ → ℝ}
    {Yset : ℕ → Finset Y} {kEnd : ℕ∞}
    (htrace : IsFeasFiniteTrace X f g ρ r ε₀ δBar δUnder Y₀ x y iStar εSeq Yset kEnd)
    (hε₀ : 0 ≤ ε₀) (hr : 0 < r) {k : ℕ} (hk : (k : ℕ∞) ≤ kEnd) : 0 ≤ εSeq k := by
  induction k with
  | zero => simpa [htrace.1] using hε₀
  | succ k ih =>
    have hk_nn := ih (le_trans (WithTop.coe_le_coe.mpr (Nat.le_succ k)) hk)
    rcases htrace.2.2.1 k (coe_lt_of_add_one_coe_le hk) with ⟨_, hε1, _⟩ | ⟨_, _, _, _, hε1, _⟩
    · exact hε1 ▸ div_nonneg hk_nn hr.le
    · exact hε1 ▸ hk_nn

private lemma IsFeasFiniteTrace.εSeq_succ_le {E Y I : Type*} {X : Set E} {f : E → ℝ}
    {g : I → E → Y → ℝ} {ρ : WithTop ℝ≥0} {r ε₀ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {Y₀ : Finset Y} {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {εSeq : ℕ → ℝ}
    {Yset : ℕ → Finset Y} {kEnd : ℕ∞}
    (htrace : IsFeasFiniteTrace X f g ρ r ε₀ δBar δUnder Y₀ x y iStar εSeq Yset kEnd)
    (hε₀ : 0 ≤ ε₀) (hr : 1 ≤ r) {k : ℕ} (hk : ((k + 1 : ℕ) : ℕ∞) ≤ kEnd) :
    εSeq (k + 1) ≤ εSeq k := by
  have hk_nn := htrace.εSeq_nonneg hε₀ (lt_of_lt_of_le zero_lt_one hr)
    (le_trans (WithTop.coe_le_coe.mpr (Nat.le_succ k)) hk)
  rcases htrace.2.2.1 k (coe_lt_of_add_one_coe_le hk) with ⟨_, hε1, _⟩ | ⟨_, _, _, _, hε1, _⟩
  · exact hε1 ▸ div_le_self hk_nn hr
  · exact hε1.le

/-- Positivity of `εSeq k` along every valid step `(k : ℕ∞) ≤ kEnd` of
`Papers.arxiv_2105_08417.IsFeasFiniteTrace` when `0 < ε₀` and `0 < r`. -/
theorem IsFeasFiniteTrace.εSeq_pos {E Y I : Type*} {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ρ : WithTop ℝ≥0} {r ε₀ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ} {Y₀ : Finset Y}
    {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {εSeq : ℕ → ℝ} {Yset : ℕ → Finset Y}
    {kEnd : ℕ∞}
    (htrace : IsFeasFiniteTrace X f g ρ r ε₀ δBar δUnder Y₀ x y iStar εSeq Yset kEnd)
    (hε₀ : 0 < ε₀) (hr : 0 < r) {k : ℕ} (hk : (k : ℕ∞) ≤ kEnd) : 0 < εSeq k := by
  induction k with
  | zero => simpa [htrace.1] using hε₀
  | succ k ih =>
    have hk_pos := ih (le_trans (WithTop.coe_le_coe.mpr (Nat.le_succ k)) hk)
    rcases htrace.2.2.1 k (coe_lt_of_add_one_coe_le hk) with ⟨_, hε1, _⟩ | ⟨_, _, _, _, hε1, _⟩
    · exact hε1 ▸ div_pos hk_pos hr
    · exact hε1 ▸ hk_pos

/-- Antitonicity of `εSeq` on `{k : ℕ | (k : ℕ∞) ≤ kEnd}` along an
`Papers.arxiv_2105_08417.IsFeasFiniteTrace` when `0 ≤ ε₀` and `1 ≤ r`. -/
theorem IsFeasFiniteTrace.εSeq_antitone {E Y I : Type*} {X : Set E} {f : E → ℝ}
    {g : I → E → Y → ℝ} {ρ : WithTop ℝ≥0} {r ε₀ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {Y₀ : Finset Y} {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {εSeq : ℕ → ℝ}
    {Yset : ℕ → Finset Y} {kEnd : ℕ∞}
    (htrace : IsFeasFiniteTrace X f g ρ r ε₀ δBar δUnder Y₀ x y iStar εSeq Yset kEnd)
    (hε₀ : 0 ≤ ε₀) (hr : 1 ≤ r) : AntitoneOn εSeq {k : ℕ | (k : ℕ∞) ≤ kEnd} := by
  intro k₁ _ k₂ hk₂ hle
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih =>
    exact (htrace.εSeq_succ_le hε₀ hr hk₂).trans
      (ih (le_trans (WithTop.coe_le_coe.mpr (Nat.le_succ m)) hk₂))

/-- Initial upper bound `εSeq k ≤ ε₀` for all `(k : ℕ∞) ≤ kEnd` along an
`Papers.arxiv_2105_08417.IsFeasFiniteTrace` when `0 ≤ ε₀` and `1 ≤ r`. -/
theorem IsFeasFiniteTrace.εSeq_le_init {E Y I : Type*} {X : Set E} {f : E → ℝ}
    {g : I → E → Y → ℝ} {ρ : WithTop ℝ≥0} {r ε₀ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {Y₀ : Finset Y} {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {εSeq : ℕ → ℝ}
    {Yset : ℕ → Finset Y} {kEnd : ℕ∞}
    (htrace : IsFeasFiniteTrace X f g ρ r ε₀ δBar δUnder Y₀ x y iStar εSeq Yset kEnd)
    (hε₀ : 0 ≤ ε₀) (hr : 1 ≤ r) {k : ℕ} (hk : (k : ℕ∞) ≤ kEnd) : εSeq k ≤ ε₀ :=
  htrace.1 ▸ htrace.εSeq_antitone hε₀ hr
    (show (0 : ℕ) ∈ {j : ℕ | (j : ℕ∞) ≤ kEnd} from OrderBot.bot_le kEnd) hk (Nat.zero_le k)

end FeasFinite

/-! ### 2. Finite Termination and Non-Vacuity of the Inner Routine -/

section FeasFiniteTermination

private noncomputable def feasFiniteEmptyCount {E Y I : Type*} (X : Set E)
    (g : I → E → Y → ℝ) (εSeq : ℕ → ℝ) (Yset : ℕ → Finset Y) (k : ℕ) : ℕ :=
  (@Finset.filter ℕ (fun j ↦ sipFeasibleSet X g (εSeq j) (Yset j : Set Y) = ∅)
    (Classical.decPred _) (Finset.range k)).card

private lemma feasFinite_infeas_count_bound {E Y I : Type*} {X : Set E} {f : E → ℝ}
    {g : I → E → Y → ℝ} {ρ : WithTop ℝ≥0} {r ε₀ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {Y₀ : Finset Y} {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {εSeq : ℕ → ℝ}
    {Yset : ℕ → Finset Y} {kEnd : ℕ∞}
    (htrace : IsFeasFiniteTrace X f g ρ r ε₀ δBar δUnder Y₀ x y iStar εSeq Yset kEnd) :
    ∀ k : ℕ, (k : ℕ∞) ≤ kEnd →
      εSeq k = ε₀ / r ^ (feasFiniteEmptyCount X g εSeq Yset k) := by
  classical
  intro k hk
  induction k with
  | zero => simp [feasFiniteEmptyCount, htrace.1]
  | succ k ih =>
    have hk_le : (k : ℕ∞) ≤ kEnd := le_trans (WithTop.coe_le_coe.mpr (Nat.le_succ k)) hk
    have hk_lt : (k : ℕ∞) < kEnd := coe_lt_of_add_one_coe_le hk
    have hprev := ih hk_le
    dsimp only [feasFiniteEmptyCount] at hprev ⊢
    rw [Finset.range_add_one, Finset.filter_insert]
    rcases htrace.2.2.1 k hk_lt with ⟨hempty, hε1, _⟩ | ⟨hxk, _, _, _, hε1, _⟩
    · have hk_not : k ∉ @Finset.filter ℕ
          (fun j ↦ sipFeasibleSet X g (εSeq j) (Yset j : Set Y) = ∅)
          (Classical.decPred _) (Finset.range k) := by
        simp [Finset.mem_filter, Finset.mem_range]
      split_ifs
      rw [Finset.card_insert_of_notMem hk_not, hε1, hprev, pow_succ, div_div]
    · have hne : sipFeasibleSet X g (εSeq k) (Yset k : Set Y) ≠ ∅ :=
        Set.Nonempty.ne_empty ⟨x k, hxk.mem⟩
      split_ifs
      · contradiction
      · rw [hε1, hprev]

private lemma feasFinite_eventually_nonempty
    {E Y I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ρ : WithTop ℝ≥0} {r ε₀ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ} {Y₀ : Finset Y}
    {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {εSeq : ℕ → ℝ} {Yset : ℕ → Finset Y}
    {kEnd : ℕ∞}
    (hsc : IsSipStrictlyConvex X f g)
    (hstrict : (sipStrictFeasibleSet X g Set.univ).Nonempty)
    (hr : 1 < r)
    (htrace : IsFeasFiniteTrace X f g ρ r ε₀ δBar δUnder Y₀ x y iStar εSeq Yset kEnd) :
    ∃ k₀ : ℕ, (k₀ : ℕ∞) ≤ kEnd ∧
      ∀ k : ℕ, k₀ ≤ k → (k : ℕ∞) ≤ kEnd →
        (sipFeasibleSet X g (εSeq k) (Yset k : Set Y)).Nonempty := by
  classical
  have : CompactSpace Y := hsc.compactSpace_param
  have : Finite I := hsc.finite_index
  by_contra hnot
  push Not at hnot
  have hinf_empty : ∀ n : ℕ, ∃ k ≥ n, (k : ℕ∞) ≤ kEnd ∧
      sipFeasibleSet X g (εSeq k) (Yset k : Set Y) = ∅ := by
    intro n
    by_cases hn_le : (n : ℕ∞) ≤ kEnd
    · exact hnot n hn_le
    · exfalso
      cases kEnd with
      | top => exact hn_le le_top
      | coe m =>
        obtain ⟨k, hmk, hk_le, hk_empty⟩ := hnot m le_rfl
        have hkm : k = m := Nat.le_antisymm (WithTop.coe_le_coe.mp hk_le) hmk
        subst hkm
        exact Set.Nonempty.ne_empty ⟨x k, (htrace.2.2.2 k rfl).1.mem⟩ hk_empty
  have hkEnd_top : kEnd = ⊤ := by
    cases kEnd with
    | top => rfl
    | coe m =>
      exfalso
      obtain ⟨k, hkm, hk_le, _⟩ := hinf_empty (m + 1)
      have : k ≤ m := WithTop.coe_le_coe.mp hk_le
      omega
  let countEmpty : ℕ → ℕ := feasFiniteEmptyCount X g εSeq Yset
  have hcount_tend : Tendsto countEmpty atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    have hex : ∀ m : ℕ, ∃ k : ℕ, m ≤ countEmpty k := fun m ↦ by
      induction m with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ m ihm =>
        obtain ⟨k₁, hk₁⟩ := ihm
        obtain ⟨j, hj_ge, _, hj_empty⟩ := hinf_empty k₁
        refine ⟨j + 1, ?_⟩
        have hsub : @Finset.filter ℕ
              (fun i ↦ sipFeasibleSet X g (εSeq i) (Yset i : Set Y) = ∅)
              (Classical.decPred _) (Finset.range k₁) ⊂
            @Finset.filter ℕ
              (fun i ↦ sipFeasibleSet X g (εSeq i) (Yset i : Set Y) = ∅)
              (Classical.decPred _) (Finset.range (j + 1)) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self j),
              hj_empty⟩, ?_⟩
            simp [Finset.mem_filter, Finset.mem_range]
            omega
          · intro i hi
            rw [Finset.mem_filter, Finset.mem_range] at hi ⊢
            exact ⟨by omega, hi.2⟩
        exact Nat.succ_le_of_lt (lt_of_le_of_lt hk₁ (Finset.card_lt_card hsub))
    obtain ⟨k₀, hk₀⟩ := hex N
    exact ⟨k₀, fun k hk ↦ hk₀.trans
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hk)))⟩
  have hε_tend : Tendsto εSeq atTop (𝓝 0) := by
    have h1r_lt : 1 / r < 1 :=
      (one_div_lt (zero_lt_one.trans hr) one_pos).mpr (by simpa only [div_one] using hr)
    have hpow_tend : Tendsto (fun n : ℕ ↦ ε₀ * (1 / r) ^ n) atTop (𝓝 (ε₀ * 0)) :=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h1r_lt)
    rw [mul_zero] at hpow_tend
    have heq : εSeq = fun k ↦ ε₀ * (1 / r) ^ (countEmpty k) := by
      ext k
      rw [feasFinite_infeas_count_bound htrace k (hkEnd_top ▸ le_top),
        div_eq_mul_inv, one_div, inv_pow]
    rw [heq]
    exact hpow_tend.comp hcount_tend
  obtain ⟨εStar, hεStar_pos, hεStar_ne⟩ := exists_pos_nonempty_sipFeasibleSet_of_strict
    isCompact_univ (fun x hx i ↦ hsc.to_isSipContinuousOn.continuousOn_g_right hx i) hstrict
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (hε_tend.eventually (Iic_mem_nhds hεStar_pos))
  obtain ⟨k, hkk₀, _, hk_empty⟩ := hinf_empty k₀
  have hsub : sipFeasibleSet X g εStar Set.univ ⊆
      sipFeasibleSet X g (εSeq k) (Yset k : Set Y) :=
    (sipFeasibleSet_anti (hk₀ k hkk₀)).trans (sipFeasibleSet_anti_indexSet (subset_univ _))
  exact (hεStar_ne.mono hsub).ne_empty hk_empty

/-- Under `Papers.arxiv_2105_08417.IsSipStrictlyConvex`,
`Papers.arxiv_2105_08417.IsCoreParamValid`, strict feasibility,
`1 < r`, and `0 < ε₀`, every trace of `Papers.arxiv_2105_08417.IsFeasFiniteTrace` terminates at a
finite index
`kStar : ℕ` with `x kStar ∈ Optimization.sipFeasibleSet X g 0 Set.univ`,
`εSeq kStar ∈ Set.Ioc 0 ε₀`, the pointwise optimality bound
`∀ z ∈ F_{-εSeq kStar}(Y), f (x kStar) ≤ f z + δBar kStar`, and the `sInf` bound whenever
`F_{-εSeq kStar}(Y)` is nonempty (guarding Mathlib's totalized `sInf ∅ = 0`). -/
theorem feasFinite_terminates
    {E Y I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ρ : WithTop ℝ≥0} {r ε₀ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ} {Y₀ : Finset Y}
    {x : ℕ → E} {y : ℕ → I → Y} {iStar : ℕ → I} {εSeq : ℕ → ℝ} {Yset : ℕ → Finset Y}
    {kEnd : ℕ∞}
    (hsc : IsSipStrictlyConvex X f g)
    (hparam : IsCoreParamValid δBar δUnder ρ)
    (hstrict : (sipStrictFeasibleSet X g Set.univ).Nonempty)
    (hr : 1 < r) (hε₀ : 0 < ε₀)
    (htrace : IsFeasFiniteTrace X f g ρ r ε₀ δBar δUnder Y₀ x y iStar εSeq Yset kEnd) :
    ∃ kStar : ℕ, kEnd = (kStar : ℕ∞) ∧
      x kStar ∈ sipFeasibleSet X g 0 Set.univ ∧
      ((sipFeasibleSet X g (εSeq kStar) Set.univ).Nonempty →
        f (x kStar) ≤ sInf (f '' sipFeasibleSet X g (εSeq kStar) Set.univ) + δBar kStar) ∧
      (∀ z ∈ sipFeasibleSet X g (εSeq kStar) Set.univ, f (x kStar) ≤ f z + δBar kStar) ∧
      εSeq kStar ∈ Set.Ioc 0 ε₀ := by
  have : CompactSpace Y := hsc.compactSpace_param
  obtain ⟨k₀, hk₀_le, hk₀_ne⟩ := feasFinite_eventually_nonempty hsc hstrict hr htrace
  have hε_const : ∀ m : ℕ, ((k₀ + m : ℕ) : ℕ∞) ≤ kEnd → εSeq (k₀ + m) = εSeq k₀ := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have hm_le : ((k₀ + m : ℕ) : ℕ∞) ≤ kEnd :=
        le_trans (WithTop.coe_le_coe.mpr (by omega)) hm
      have hm_lt : ((k₀ + m : ℕ) : ℕ∞) < kEnd := coe_lt_of_add_one_coe_le hm
      have hne_m := hk₀_ne (k₀ + m) (Nat.le_add_right k₀ m) hm_le
      rcases htrace.2.2.1 (k₀ + m) hm_lt with ⟨hempty, _⟩ | ⟨_, _, _, _, hε1, _⟩
      · exact (hne_m.ne_empty hempty).elim
      · simpa [Nat.add_assoc] using hε1.trans (ih hm_le)
  have hεStar_pos : 0 < εSeq k₀ :=
    htrace.εSeq_pos hε₀ (zero_lt_one.trans hr) hk₀_le
  have hkEnd_ne_top : kEnd ≠ ⊤ := by
    intro hkEnd_top
    have hnonterm : IsCoreAlgoNontermSeq X f g (εSeq k₀) ρ
        (fun m ↦ δBar (k₀ + m)) (fun m i ↦ δUnder (k₀ + m) i) (Yset k₀)
        (fun m ↦ x (k₀ + m)) (fun m ↦ y (k₀ + m)) (fun m ↦ iStar (k₀ + m))
        (fun m ↦ Yset (k₀ + m)) := by
      refine ⟨rfl, fun m ↦ ?_⟩
      have hm_lt : ((k₀ + m : ℕ) : ℕ∞) < kEnd := hkEnd_top ▸ WithTop.coe_lt_top (k₀ + m)
      have hm_le : ((k₀ + m : ℕ) : ℕ∞) ≤ kEnd := hkEnd_top ▸ le_top
      have hεm : εSeq (k₀ + m) = εSeq k₀ := hε_const m hm_le
      have hne_m := hk₀_ne (k₀ + m) (Nat.le_add_right k₀ m) hm_le
      rcases htrace.2.2.1 (k₀ + m) hm_lt with ⟨hempty, _⟩ |
          ⟨hsol, haux, hiStar, hvio, _, hYnext⟩
      · exact (hne_m.ne_empty hempty).elim
      · rw [hεm] at hsol hYnext
        refine ⟨hsol, haux, hiStar, hvio, ⟨{y (k₀ + m) (iStar (k₀ + m))},
          Finset.mem_singleton_self _, ?_⟩⟩
        simpa [Nat.add_assoc] using hYnext
    exact not_isCoreAlgoNontermSeq_of_pos hsc (hparam.shift k₀) hεStar_pos hnonterm
  obtain ⟨kStar, rfl⟩ : ∃ kStar : ℕ, kEnd = (kStar : ℕ∞) :=
    WithTop.ne_top_iff_exists.mp hkEnd_ne_top |>.imp fun _ h ↦ h.symm
  obtain ⟨hx_sol, hy_aux, hy_le⟩ := htrace.2.2.2 kStar rfl
  have hx_zero : x kStar ∈ sipFeasibleSet X g 0 Set.univ :=
    mem_sipFeasibleSet_iff.mpr ⟨sipFeasibleSet_subset hx_sol.mem, fun z _ i ↦ by
      have hadd := (hy_aux i).le_add_of_isCompact isCompact_univ
        (hsc.to_isSipContinuousOn.continuousOn_g_right (sipFeasibleSet_subset hx_sol.mem) i)
        (mem_univ z)
      linarith [hy_le i]⟩
  have hcomp_Yk : IsCompact (sipFeasibleSet X g (εSeq kStar) (Yset kStar : Set Y)) :=
    isCompact_sipFeasibleSet hsc.isCompact
      fun i w _ ↦ hsc.to_isSipContinuousOn.continuousOn_g_left i w
  have hbdd_Yk : BddBelow (f '' sipFeasibleSet X g (εSeq kStar) (Yset kStar : Set Y)) :=
    (hcomp_Yk.image_of_continuousOn (hsc.continuousOn_f.mono sipFeasibleSet_subset)).bddBelow
  refine ⟨kStar, rfl, hx_zero, fun hne ↦ hx_sol.le_sInf_add_of_subset (subset_univ _) hbdd_Yk hne,
    fun z hz ↦ hx_sol.le_of_mem hbdd_Yk (sipFeasibleSet_anti_indexSet (subset_univ _) hz),
    htrace.εSeq_pos hε₀ (zero_lt_one.trans hr) le_rfl, htrace.εSeq_le_init hε₀.le hr.le le_rfl⟩

private def FeasFiniteStepRel {E Y I : Type*} (X : Set E) (f : E → ℝ) (g : I → E → Y → ℝ)
    (ρ : WithTop ℝ≥0) (r : ℝ) (δBar : ℕ → ℝ) (δUnder : ℕ → I → ℝ)
    (k : ℕ) (state : ℝ × Finset Y) (choice : E × (I → Y) × I)
    (nextState : ℝ × Finset Y) : Prop :=
  (sipFeasibleSet X g state.1 (state.2 : Set Y) = ∅ ∧
    nextState = (state.1 / r, state.2)) ∨
  (IsSipApproxSol X f g state.1 (state.2 : Set Y) (δBar k) choice.1 ∧
    (∀ i, IsAuxApproxMax g Set.univ i choice.1 (δUnder k i) (choice.2.1 i)) ∧
    (∀ i, g i choice.1 (choice.2.1 i) ≤ g choice.2.2 choice.1 (choice.2.1 choice.2.2)) ∧
    nextState = (state.1, (let _ : DecidableEq Y := Classical.decEq Y
      coreRetainSet g state.1 ρ choice.1 state.2 ∪ {choice.2.1 choice.2.2})))

private lemma exists_feasFiniteStepRel {E Y I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace Y] {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    (ρ : WithTop ℝ≥0) (r : ℝ) {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    (hsc : IsSipStrictlyConvex X f g) (hparam : IsCoreParamValid δBar δUnder ρ)
    (k : ℕ) (state : ℝ × Finset Y) :
    ∃ p : (E × (I → Y) × I) × (ℝ × Finset Y),
      FeasFiniteStepRel X f g ρ r δBar δUnder k state p.1 p.2 := by
  classical
  by_cases hne : (sipFeasibleSet X g state.1 (state.2 : Set Y)).Nonempty
  · obtain ⟨xk, hxk⟩ := exists_isSipApproxSol_of_isCompact hsc.isCompact hne hsc.continuousOn_f
      (fun i y _ ↦ hsc.to_isSipContinuousOn.continuousOn_g_left i y) (hparam.deltaBar_nonneg k)
    have hex_y : ∀ i : I, ∃ yki, IsAuxApproxMax g Set.univ i xk (δUnder k i) yki := fun i ↦ by
      have : CompactSpace Y := hsc.compactSpace_param
      exact exists_isAuxApproxMax_of_isCompact i xk isCompact_univ
        ⟨hsc.nonempty_param.some, mem_univ _⟩
        (hsc.to_isSipContinuousOn.continuousOn_g_right (sipFeasibleSet_subset hxk.mem) i)
        (hparam.deltaUnder_nonneg k i)
    choose yk hyk using hex_y
    let _ : Finite I := hsc.finite_index
    let _ : Fintype I := Fintype.ofFinite I
    obtain ⟨iStar, _, hiStar⟩ := Finset.exists_max_image (Finset.univ : Finset I)
      (fun i ↦ g i xk (yk i)) ⟨hsc.nonempty_index.some, Finset.mem_univ _⟩
    exact ⟨⟨(xk, yk, iStar), (state.1, coreRetainSet g state.1 ρ xk state.2 ∪ {yk iStar})⟩,
      Or.inr ⟨hxk, hyk, fun i ↦ hiStar i (Finset.mem_univ i), rfl⟩⟩
  · exact ⟨⟨(hsc.nonempty.some, fun _ ↦ hsc.nonempty_param.some, hsc.nonempty_index.some),
      (state.1 / r, state.2)⟩, Or.inl ⟨Set.not_nonempty_iff_eq_empty.mp hne, rfl⟩⟩

private noncomputable def feasFiniteSeq {E Y I : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MetricSpace Y] (X : Set E) (f : E → ℝ) (g : I → E → Y → ℝ)
    (ρ : WithTop ℝ≥0) (r ε₀ : ℝ) (δBar : ℕ → ℝ) (δUnder : ℕ → I → ℝ) (Y₀ : Finset Y)
    (hsc : IsSipStrictlyConvex X f g) (hparam : IsCoreParamValid δBar δUnder ρ) :
    ℕ → (E × (I → Y) × I) × (ℝ × Finset Y)
  | 0 => ((Classical.choose (exists_feasFiniteStepRel ρ r hsc hparam 0 (ε₀, Y₀))).1, (ε₀, Y₀))
  | k + 1 =>
    let prev := feasFiniteSeq X f g ρ r ε₀ δBar δUnder Y₀ hsc hparam k
    let nextState := (Classical.choose (exists_feasFiniteStepRel ρ r hsc hparam k prev.2)).2
    ((Classical.choose (exists_feasFiniteStepRel ρ r hsc hparam (k + 1) nextState)).1, nextState)

private lemma feasFiniteSeq_rel {E Y I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace Y] {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ρ : WithTop ℝ≥0} {r ε₀ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ} {Y₀ : Finset Y}
    {hsc : IsSipStrictlyConvex X f g} {hparam : IsCoreParamValid δBar δUnder ρ} (k : ℕ) :
    FeasFiniteStepRel X f g ρ r δBar δUnder k
      (feasFiniteSeq X f g ρ r ε₀ δBar δUnder Y₀ hsc hparam k).2
      (feasFiniteSeq X f g ρ r ε₀ δBar δUnder Y₀ hsc hparam k).1
      (feasFiniteSeq X f g ρ r ε₀ δBar δUnder Y₀ hsc hparam (k + 1)).2 := by
  have hspec := Classical.choose_spec (exists_feasFiniteStepRel ρ r hsc hparam k
    (feasFiniteSeq X f g ρ r ε₀ δBar δUnder Y₀ hsc hparam k).2)
  cases k <;> exact hspec

/-- Non-vacuity of `Papers.arxiv_2105_08417.IsFeasFiniteTrace`: under strict convexity, valid
parameters,
strict feasibility, `1 < r`, and `0 < ε₀`, for any initial finite discretization `Y₀` there exists
a finite-termination trace stopping at some `kStar : ℕ`. -/
theorem exists_isFeasFiniteTrace
    {E Y I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ρ : WithTop ℝ≥0} {r ε₀ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ} (Y₀ : Finset Y)
    (hsc : IsSipStrictlyConvex X f g)
    (hparam : IsCoreParamValid δBar δUnder ρ)
    (hstrict : (sipStrictFeasibleSet X g Set.univ).Nonempty)
    (hr : 1 < r) (hε₀ : 0 < ε₀) :
    ∃ (x : ℕ → E) (y : ℕ → I → Y) (iStar : ℕ → I) (εSeq : ℕ → ℝ) (Yset : ℕ → Finset Y)
      (kStar : ℕ),
      IsFeasFiniteTrace X f g ρ r ε₀ δBar δUnder Y₀ x y iStar εSeq Yset (kStar : ℕ∞) := by
  classical
  let seq := feasFiniteSeq X f g ρ r ε₀ δBar δUnder Y₀ hsc hparam
  let x : ℕ → E := fun k ↦ (seq k).1.1
  let y : ℕ → I → Y := fun k ↦ (seq k).1.2.1
  let iStar : ℕ → I := fun k ↦ (seq k).1.2.2
  let εSeq : ℕ → ℝ := fun k ↦ (seq k).2.1
  let Yset : ℕ → Finset Y := fun k ↦ (seq k).2.2
  let stopAt : ℕ → Prop := fun k ↦
    (sipFeasibleSet X g (εSeq k) (Yset k : Set Y)).Nonempty ∧
      ∀ i, g i (x k) (y k i) ≤ -(δUnder k i)
  have hrel_step : ∀ k : ℕ, ¬ stopAt k →
      (sipFeasibleSet X g (εSeq k) (Yset k : Set Y) = ∅ ∧
        εSeq (k + 1) = εSeq k / r ∧ Yset (k + 1) = Yset k) ∨
      (IsSipApproxSol X f g (εSeq k) (Yset k : Set Y) (δBar k) (x k) ∧
        (∀ i, IsAuxApproxMax g Set.univ i (x k) (δUnder k i) (y k i)) ∧
        (∀ i, g i (x k) (y k i) ≤ g (iStar k) (x k) (y k (iStar k))) ∧
        (∃ i, -(δUnder k i) < g i (x k) (y k i)) ∧
        εSeq (k + 1) = εSeq k ∧
        Yset (k + 1) = (let _ : DecidableEq Y := Classical.decEq Y
          coreRetainSet g (εSeq k) ρ (x k) (Yset k) ∪ {y k (iStar k)})) := by
    intro k hnot
    rcases feasFiniteSeq_rel (r := r) (ε₀ := ε₀) (Y₀ := Y₀) (hsc := hsc) (hparam := hparam) k with
        ⟨hempty, hnext⟩ | ⟨hsol, haux, hiStar, hnext⟩
    · obtain ⟨hnext1, hnext2⟩ := Prod.ext_iff.mp hnext
      exact Or.inl ⟨hempty, hnext1, hnext2⟩
    · have hne : (sipFeasibleSet X g (εSeq k) (Yset k : Set Y)).Nonempty := ⟨x k, hsol.mem⟩
      have hvio : ∃ i, -(δUnder k i) < g i (x k) (y k i) := by
        by_contra hle
        push Not at hle
        exact hnot ⟨hne, hle⟩
      obtain ⟨hnext1, hnext2⟩ := Prod.ext_iff.mp hnext
      exact Or.inr ⟨hsol, haux, hiStar, hvio, hnext1, hnext2⟩
  have hex_stop : ∃ k : ℕ, stopAt k := by
    by_contra hno
    push Not at hno
    have hinf : IsFeasFiniteTrace X f g ρ r ε₀ δBar δUnder Y₀ x y iStar εSeq Yset ⊤ :=
      ⟨rfl, rfl, fun k _ ↦ hrel_step k (hno k), fun _ htop ↦ (WithTop.top_ne_coe htop).elim⟩
    obtain ⟨kStar, htop, _⟩ := feasFinite_terminates hsc hparam hstrict hr hε₀ hinf
    exact WithTop.top_ne_coe htop
  let kStar : ℕ := Nat.find hex_stop
  have hstop_kStar : stopAt kStar := Nat.find_spec hex_stop
  refine ⟨x, y, iStar, εSeq, Yset, kStar, rfl, rfl, fun k hk ↦ ?_, fun m hm ↦ ?_⟩
  · exact hrel_step k (Nat.find_min hex_stop (WithTop.coe_lt_coe.mp hk))
  · have hmk : m = kStar := WithTop.coe_injective hm.symm
    subst hmk
    rcases feasFiniteSeq_rel (r := r) (ε₀ := ε₀) (Y₀ := Y₀) (hsc := hsc) (hparam := hparam) kStar
        with ⟨hempty, _⟩ | ⟨hsol, haux, _, _⟩
    · exact (hstop_kStar.1.ne_empty hempty).elim
    · exact ⟨hsol, haux, hstop_kStar.2⟩

end FeasFiniteTermination

/-! ### 3. Sequential Outer Algorithm -/

section SequentialTrace

private lemma isCoreParamValid_shift_deltaBar {I : Type*} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {ρ : WithTop ℝ≥0} (h : IsCoreParamValid δBar δUnder ρ) (k₀ : ℕ) :
    IsCoreParamValid (fun k ↦ δBar (k₀ + k)) δUnder ρ := by
  have hs := h.shift k₀
  rw [isCoreParamValid_iff] at hs ⊢
  exact ⟨hs.1, h.deltaUnder_nonneg, h.tendsto_deltaUnder_zero, hs.2.2.2⟩

/-- Execution trace of the sequential outer algorithm up to stopping horizon `mEnd : ℕ∞`.
Starting from `εInit 0 = ε₀₀` and `YInit 0 = Y₀₀`, at every outer iteration `(m : ℕ∞) ≤ mEnd`
the algorithm executes `Papers.arxiv_2105_08417.IsFeasFiniteTrace` with restriction `εInit m`,
shifted
objective tolerances `k ↦ δBar (m + k)`, auxiliary tolerances `δUnder`, and initial finite
discretization `YInit m`, terminating at step `kSeq m` with output `xOut m = x (kSeq m)` and
`εOut m = εSeq (kSeq m)`. Whenever `((m + 1 : ℕ) : ℕ∞) ≤ mEnd`, the next outer restriction is
`εInit (m + 1) = εOut m / r`. -/
@[expose]
def IsSeqAlgoTrace {E Y I : Type*} (X : Set E) (f : E → ℝ) (g : I → E → Y → ℝ)
    (ρ : WithTop ℝ≥0) (r ε₀₀ : ℝ) (δBar : ℕ → ℝ) (δUnder : ℕ → I → ℝ) (Y₀₀ : Finset Y)
    (mEnd : ℕ∞) (xOut : ℕ → E) (εOut εInit : ℕ → ℝ) (kSeq : ℕ → ℕ)
    (YInit : ℕ → Finset Y) : Prop :=
  εInit 0 = ε₀₀ ∧ YInit 0 = Y₀₀ ∧
    (∀ m : ℕ, (m : ℕ∞) ≤ mEnd → ∃ x y iStar εSeq Yset,
      IsFeasFiniteTrace X f g ρ r (εInit m) (fun k ↦ δBar (m + k)) δUnder (YInit m)
        x y iStar εSeq Yset (kSeq m : ℕ∞) ∧ xOut m = x (kSeq m) ∧ εOut m = εSeq (kSeq m)) ∧
    (∀ m : ℕ, ((m + 1 : ℕ) : ℕ∞) ≤ mEnd → εInit (m + 1) = εOut m / r)

/-- Definitional expansion of `Papers.arxiv_2105_08417.IsSeqAlgoTrace`. -/
theorem isSeqAlgoTrace_def {E Y I : Type*} (X : Set E) (f : E → ℝ) (g : I → E → Y → ℝ)
    (ρ : WithTop ℝ≥0) (r ε₀₀ : ℝ) (δBar : ℕ → ℝ) (δUnder : ℕ → I → ℝ) (Y₀₀ : Finset Y)
    (mEnd : ℕ∞) (xOut : ℕ → E) (εOut εInit : ℕ → ℝ) (kSeq : ℕ → ℕ)
    (YInit : ℕ → Finset Y) :
    IsSeqAlgoTrace X f g ρ r ε₀₀ δBar δUnder Y₀₀ mEnd xOut εOut εInit kSeq YInit =
      (εInit 0 = ε₀₀ ∧ YInit 0 = Y₀₀ ∧
        (∀ m : ℕ, (m : ℕ∞) ≤ mEnd → ∃ x y iStar εSeq Yset,
          IsFeasFiniteTrace X f g ρ r (εInit m) (fun k ↦ δBar (m + k)) δUnder (YInit m)
            x y iStar εSeq Yset (kSeq m : ℕ∞) ∧ xOut m = x (kSeq m) ∧ εOut m = εSeq (kSeq m)) ∧
        (∀ m : ℕ, ((m + 1 : ℕ) : ℕ∞) ≤ mEnd → εInit (m + 1) = εOut m / r)) := rfl

/-- Characterization of `Papers.arxiv_2105_08417.IsSeqAlgoTrace`. -/
@[simp, grind =]
theorem isSeqAlgoTrace_iff {E Y I : Type*} {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ρ : WithTop ℝ≥0} {r ε₀₀ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ} {Y₀₀ : Finset Y}
    {mEnd : ℕ∞} {xOut : ℕ → E} {εOut εInit : ℕ → ℝ} {kSeq : ℕ → ℕ}
    {YInit : ℕ → Finset Y} :
    IsSeqAlgoTrace X f g ρ r ε₀₀ δBar δUnder Y₀₀ mEnd xOut εOut εInit kSeq YInit ↔
      εInit 0 = ε₀₀ ∧ YInit 0 = Y₀₀ ∧
        (∀ m : ℕ, (m : ℕ∞) ≤ mEnd → ∃ x y iStar εSeq Yset,
          IsFeasFiniteTrace X f g ρ r (εInit m) (fun k ↦ δBar (m + k)) δUnder (YInit m)
            x y iStar εSeq Yset (kSeq m : ℕ∞) ∧ xOut m = x (kSeq m) ∧ εOut m = εSeq (kSeq m)) ∧
        (∀ m : ℕ, ((m + 1 : ℕ) : ℕ∞) ≤ mEnd → εInit (m + 1) = εOut m / r) := Iff.rfl

/-- Positivity of the initial restriction `εInit m` at every outer step `(m : ℕ∞) ≤ mEnd`
when `0 < ε₀₀` and `0 < r`. -/
theorem IsSeqAlgoTrace.εInit_pos {E Y I : Type*} {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ρ : WithTop ℝ≥0} {r ε₀₀ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ} {Y₀₀ : Finset Y}
    {mEnd : ℕ∞} {xOut : ℕ → E} {εOut εInit : ℕ → ℝ} {kSeq : ℕ → ℕ} {YInit : ℕ → Finset Y}
    (htrace : IsSeqAlgoTrace X f g ρ r ε₀₀ δBar δUnder Y₀₀ mEnd xOut εOut εInit kSeq YInit)
    (hε₀₀ : 0 < ε₀₀) (hr : 0 < r) {m : ℕ} (hm : (m : ℕ∞) ≤ mEnd) : 0 < εInit m := by
  induction m with
  | zero => simpa [htrace.1] using hε₀₀
  | succ m ih =>
    have hm_le : (m : ℕ∞) ≤ mEnd := le_trans (WithTop.coe_le_coe.mpr (Nat.le_succ m)) hm
    obtain ⟨_, _, _, εSeq, _, hfin, _, hεOut⟩ := htrace.2.2.1 m hm_le
    rw [htrace.2.2.2 m hm]
    exact div_pos (hεOut ▸ hfin.εSeq_pos (ih hm_le) hr le_rfl) hr

/-- Positivity of the output restriction `εOut m` at every outer step `(m : ℕ∞) ≤ mEnd`
when `0 < ε₀₀` and `0 < r`. -/
theorem IsSeqAlgoTrace.εOut_pos {E Y I : Type*} {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ρ : WithTop ℝ≥0} {r ε₀₀ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ} {Y₀₀ : Finset Y}
    {mEnd : ℕ∞} {xOut : ℕ → E} {εOut εInit : ℕ → ℝ} {kSeq : ℕ → ℕ} {YInit : ℕ → Finset Y}
    (htrace : IsSeqAlgoTrace X f g ρ r ε₀₀ δBar δUnder Y₀₀ mEnd xOut εOut εInit kSeq YInit)
    (hε₀₀ : 0 < ε₀₀) (hr : 0 < r) {m : ℕ} (hm : (m : ℕ∞) ≤ mEnd) : 0 < εOut m := by
  obtain ⟨_, _, _, εSeq, _, hfin, _, hεOut⟩ := htrace.2.2.1 m hm
  exact hεOut ▸ hfin.εSeq_pos (htrace.εInit_pos hε₀₀ hr hm) hr le_rfl

private lemma IsSeqAlgoTrace.εInit_nonneg_and_le_div_pow {E Y I : Type*} {X : Set E}
    {f : E → ℝ} {g : I → E → Y → ℝ} {ρ : WithTop ℝ≥0} {r ε₀₀ : ℝ} {δBar : ℕ → ℝ}
    {δUnder : ℕ → I → ℝ} {Y₀₀ : Finset Y} {mEnd : ℕ∞} {xOut : ℕ → E} {εOut εInit : ℕ → ℝ}
    {kSeq : ℕ → ℕ} {YInit : ℕ → Finset Y}
    (htrace : IsSeqAlgoTrace X f g ρ r ε₀₀ δBar δUnder Y₀₀ mEnd xOut εOut εInit kSeq YInit)
    (hε₀₀ : 0 ≤ ε₀₀) (hr : 1 ≤ r) {m : ℕ} (hm : (m : ℕ∞) ≤ mEnd) :
    0 ≤ εInit m ∧ εInit m ≤ ε₀₀ / r ^ m := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  induction m with
  | zero => rw [htrace.1, pow_zero, div_one]; exact ⟨hε₀₀, le_rfl⟩
  | succ m ih =>
    have hm_le : (m : ℕ∞) ≤ mEnd := le_trans (WithTop.coe_le_coe.mpr (Nat.le_succ m)) hm
    obtain ⟨hm_nn, hm_le_pow⟩ := ih hm_le
    obtain ⟨_, _, _, εSeq, _, hfin, _, hεOut⟩ := htrace.2.2.1 m hm_le
    have hεOut_le : εOut m ≤ εInit m := hεOut ▸ hfin.εSeq_le_init hm_nn hr le_rfl
    have hεOut_nn : 0 ≤ εOut m := hεOut ▸ hfin.εSeq_nonneg hm_nn hr_pos le_rfl
    rw [htrace.2.2.2 m hm]
    refine ⟨div_nonneg hεOut_nn hr_pos.le, ?_⟩
    calc εOut m / r
        ≤ εInit m / r := div_le_div_of_nonneg_right hεOut_le hr_pos.le
      _ ≤ (ε₀₀ / r ^ m) / r := div_le_div_of_nonneg_right hm_le_pow hr_pos.le
      _ = ε₀₀ / r ^ (m + 1) := by rw [div_div, pow_succ]

/-- Geometric decay bound `εInit m ≤ ε₀₀ / r ^ m` along `Papers.arxiv_2105_08417.IsSeqAlgoTrace`
for every
`(m : ℕ∞) ≤ mEnd` when `0 ≤ ε₀₀` and `1 ≤ r`. -/
theorem IsSeqAlgoTrace.εInit_le_div_pow {E Y I : Type*} {X : Set E} {f : E → ℝ}
    {g : I → E → Y → ℝ} {ρ : WithTop ℝ≥0} {r ε₀₀ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {Y₀₀ : Finset Y} {mEnd : ℕ∞} {xOut : ℕ → E} {εOut εInit : ℕ → ℝ} {kSeq : ℕ → ℕ}
    {YInit : ℕ → Finset Y}
    (htrace : IsSeqAlgoTrace X f g ρ r ε₀₀ δBar δUnder Y₀₀ mEnd xOut εOut εInit kSeq YInit)
    (hε₀₀ : 0 ≤ ε₀₀) (hr : 1 ≤ r) {m : ℕ} (hm : (m : ℕ∞) ≤ mEnd) : εInit m ≤ ε₀₀ / r ^ m :=
  (htrace.εInit_nonneg_and_le_div_pow hε₀₀ hr hm).2

/-- Geometric decay bound `εOut m ≤ ε₀₀ / r ^ m` along `Papers.arxiv_2105_08417.IsSeqAlgoTrace`
for every
`(m : ℕ∞) ≤ mEnd` when `0 ≤ ε₀₀` and `1 ≤ r`. -/
theorem IsSeqAlgoTrace.εOut_le_div_pow {E Y I : Type*} {X : Set E} {f : E → ℝ}
    {g : I → E → Y → ℝ} {ρ : WithTop ℝ≥0} {r ε₀₀ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {Y₀₀ : Finset Y} {mEnd : ℕ∞} {xOut : ℕ → E} {εOut εInit : ℕ → ℝ} {kSeq : ℕ → ℕ}
    {YInit : ℕ → Finset Y}
    (htrace : IsSeqAlgoTrace X f g ρ r ε₀₀ δBar δUnder Y₀₀ mEnd xOut εOut εInit kSeq YInit)
    (hε₀₀ : 0 ≤ ε₀₀) (hr : 1 ≤ r) {m : ℕ} (hm : (m : ℕ∞) ≤ mEnd) : εOut m ≤ ε₀₀ / r ^ m := by
  obtain ⟨hm_nn, hm_le_pow⟩ := htrace.εInit_nonneg_and_le_div_pow hε₀₀ hr hm
  obtain ⟨_, _, _, εSeq, _, hfin, _, hεOut⟩ := htrace.2.2.1 m hm
  exact (hεOut ▸ hfin.εSeq_le_init hm_nn hr le_rfl).trans hm_le_pow

/-- Non-vacuity of `Papers.arxiv_2105_08417.IsSeqAlgoTrace` for arbitrary stopping horizon
`mEnd : ℕ∞`
under strict convexity, valid parameters, strict feasibility, `1 < r`, and `0 < ε₀₀`. -/
theorem exists_isSeqAlgoTrace
    {E Y I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ρ : WithTop ℝ≥0} {r ε₀₀ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ} (Y₀₀ : Finset Y)
    (mEnd : ℕ∞) (hsc : IsSipStrictlyConvex X f g) (hparam : IsCoreParamValid δBar δUnder ρ)
    (hstrict : (sipStrictFeasibleSet X g Set.univ).Nonempty) (hr : 1 < r) (hε₀₀ : 0 < ε₀₀) :
    ∃ (xOut : ℕ → E) (εOut εInit : ℕ → ℝ) (kSeq : ℕ → ℕ) (YInit : ℕ → Finset Y),
      IsSeqAlgoTrace X f g ρ r ε₀₀ δBar δUnder Y₀₀ mEnd xOut εOut εInit kSeq YInit := by
  classical
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hstep : ∀ (m : ℕ) (ε : { v : ℝ // 0 < v }),
      ∃ p : (E × { v : ℝ // 0 < v } × ℕ), ∃ x y iStar εSeq Yset,
        IsFeasFiniteTrace X f g ρ r ε.1 (fun k ↦ δBar (m + k)) δUnder Y₀₀
          x y iStar εSeq Yset (p.2.2 : ℕ∞) ∧ p.1 = x p.2.2 ∧ p.2.1.1 = εSeq p.2.2 := by
    intro m ε
    obtain ⟨x, y, iStar, εSeq, Yset, kStar, hfin⟩ :=
      exists_isFeasFiniteTrace Y₀₀ hsc (isCoreParamValid_shift_deltaBar hparam m) hstrict hr ε.2
    exact ⟨(x kStar, ⟨εSeq kStar, hfin.εSeq_pos ε.2 hr_pos le_rfl⟩, kStar),
      x, y, iStar, εSeq, Yset, hfin, rfl, rfl⟩
  let εSub : ℕ → { v : ℝ // 0 < v } := Nat.rec ⟨ε₀₀, hε₀₀⟩ fun m cur ↦
    let out := Classical.choose (hstep m cur)
    ⟨out.2.1.1 / r, div_pos out.2.1.2 hr_pos⟩
  exact ⟨fun m ↦ (Classical.choose (hstep m (εSub m))).1,
    fun m ↦ (Classical.choose (hstep m (εSub m))).2.1.1,
    fun m ↦ (εSub m).1, fun m ↦ (Classical.choose (hstep m (εSub m))).2.2,
    fun _ ↦ Y₀₀, rfl, rfl, fun m _ ↦ Classical.choose_spec (hstep m (εSub m)), fun m _ ↦ rfl⟩

end SequentialTrace

/-! ### 4. Finite-Iteration `δ`-Approximate Solutions -/

section SeqAlgoApprox

private lemma seqAlgo_step_bound
    {E Y I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ρ : WithTop ℝ≥0} {r ε₀₀ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ} {Y₀₀ : Finset Y}
    {mEnd : ℕ∞} {xOut : ℕ → E} {εOut εInit : ℕ → ℝ} {kSeq : ℕ → ℕ}
    {YInit : ℕ → Finset Y}
    (hsc : IsSipStrictlyConvex X f g)
    (hparam : IsCoreParamValid δBar δUnder ρ)
    (hstrict : (sipStrictFeasibleSet X g Set.univ).Nonempty)
    (hε₀₀ : 0 < ε₀₀) (hr : 1 < r)
    {εStar : ℝ} (hεStar_pos : 0 < εStar)
    (hεStar_ne : (sipFeasibleSet X g εStar Set.univ).Nonempty)
    (htrace : IsSeqAlgoTrace X f g ρ r ε₀₀ δBar δUnder Y₀₀ mEnd xOut εOut εInit kSeq YInit)
    {m : ℕ} (hm : (m : ℕ∞) ≤ mEnd) (hm_le : ε₀₀ / r ^ m ≤ εStar) :
    xOut m ∈ sipFeasibleSet X g 0 Set.univ ∧
      f (xOut m) ≤ sInf (f '' sipFeasibleSet X g 0 Set.univ) +
        (sipModulus X f (Metric.diam X / εStar * (ε₀₀ / r ^ m)) + δBar (m + kSeq m)) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hεInit_pos : 0 < εInit m := htrace.εInit_pos hε₀₀ hr_pos hm
  obtain ⟨x, y, iStar, εSeq, Yset, hfin, hxOut_eq, hεOut_eq⟩ := htrace.2.2.1 m hm
  obtain ⟨kStar, hkStar_eq, hx_feas, hfin_inf, _, hε_ioc⟩ := feasFinite_terminates hsc
    (isCoreParamValid_shift_deltaBar hparam m) hstrict hr hεInit_pos hfin
  have hk_eq : kStar = kSeq m := WithTop.coe_injective hkStar_eq.symm
  subst hk_eq
  rw [← hxOut_eq] at hx_feas
  rw [← hxOut_eq, ← hεOut_eq] at hfin_inf
  have hεOut_pos : 0 < εOut m := hεOut_eq ▸ hε_ioc.1
  have hεOut_le_pow : εOut m ≤ ε₀₀ / r ^ m := htrace.εOut_le_div_pow hε₀₀.le hr.le hm
  have hεOut_le_star : εOut m ≤ εStar := hεOut_le_pow.trans hm_le
  have hne_out : (sipFeasibleSet X g (εOut m) Set.univ).Nonempty :=
    hεStar_ne.mono (sipFeasibleSet_anti hεOut_le_star)
  have hbound_out := hfin_inf hne_out
  have hrate := sInf_sipFeasibleSet_le_add_sipModulus_paper hsc.to_isSipContinuousOn hsc.convex
    hsc.convexOn_g hεStar_pos hεStar_ne ⟨hεOut_pos, hεOut_le_star⟩
  have harg_le : Metric.diam X * εOut m / εStar ≤ Metric.diam X / εStar * (ε₀₀ / r ^ m) := by
    have hcoeff_nn : 0 ≤ Metric.diam X / εStar := div_nonneg Metric.diam_nonneg hεStar_pos.le
    calc Metric.diam X * εOut m / εStar
        = (Metric.diam X / εStar) * εOut m := by ring
      _ ≤ (Metric.diam X / εStar) * (ε₀₀ / r ^ m) :=
        mul_le_mul_of_nonneg_left hεOut_le_pow hcoeff_nn
  have hmod_le : sipModulus X f (Metric.diam X * εOut m / εStar) ≤
      sipModulus X f (Metric.diam X / εStar * (ε₀₀ / r ^ m)) :=
    sipModulus_mono hsc.isCompact hsc.continuousOn_f harg_le
  refine ⟨hx_feas, ?_⟩
  linarith

/-- **Finite-iteration `δ`-approximation theorem for the sequential algorithm.** Under strict
convexity, valid tolerances and retention parameter, strict feasibility, `0 < δ`, `0 < ε₀₀`,
`1 < r`, `0 < εStar` with `F_{-εStar}(Y)` nonempty, and an index `mStar : ℕ` beyond which
`ε₀₀ / r ^ m ≤ εStar`, `sipModulus X f (Metric.diam X / εStar * (ε₀₀ / r ^ m)) ≤ δ / 2`, and
`δBar m ≤ δ / 2`, any outer trace stopping at `mEnd := (mStar : ℕ∞)` outputs a `δ`-approximate
solution `xOut mStar` of the semi-infinite optimization problem. -/
theorem seqAlgo_approxSol
    {E Y I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ρ : WithTop ℝ≥0} {r ε₀₀ δ εStar : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {Y₀₀ : Finset Y} {mStar : ℕ} {xOut : ℕ → E} {εOut εInit : ℕ → ℝ} {kSeq : ℕ → ℕ}
    {YInit : ℕ → Finset Y}
    (hsc : IsSipStrictlyConvex X f g)
    (hparam : IsCoreParamValid δBar δUnder ρ)
    (hstrict : (sipStrictFeasibleSet X g Set.univ).Nonempty)
    (hδ : 0 < δ) (hε₀₀ : 0 < ε₀₀) (hr : 1 < r)
    (hεStar_pos : 0 < εStar) (hεStar_ne : (sipFeasibleSet X g εStar Set.univ).Nonempty)
    (hmStar : ∀ m ≥ mStar,
      ε₀₀ / r ^ m ≤ εStar ∧
        sipModulus X f (Metric.diam X / εStar * (ε₀₀ / r ^ m)) ≤ δ / 2 ∧
        δBar m ≤ δ / 2)
    (htrace : IsSeqAlgoTrace X f g ρ r ε₀₀ δBar δUnder Y₀₀ (mStar : ℕ∞)
      xOut εOut εInit kSeq YInit) :
    IsSipApproxSol X f g 0 Set.univ δ (xOut mStar) := by
  obtain ⟨hm_eps, hm_mod, _⟩ := hmStar mStar le_rfl
  obtain ⟨_, _, hm_delta⟩ := hmStar (mStar + kSeq mStar) (Nat.le_add_right mStar (kSeq mStar))
  obtain ⟨hx_feas, hf_bound⟩ := seqAlgo_step_bound hsc hparam hstrict hε₀₀ hr hεStar_pos
    hεStar_ne htrace le_rfl hm_eps
  have hsum_le : sipModulus X f (Metric.diam X / εStar * (ε₀₀ / r ^ mStar)) +
      δBar (mStar + kSeq mStar) ≤ max 0 δ :=
    (add_le_add hm_mod hm_delta).trans ((add_halves δ).le.trans (le_max_right 0 δ))
  rw [max_eq_right hδ.le] at hsum_le
  rw [isSipApproxSol_iff]
  exact ⟨hx_feas, hf_bound.trans (add_le_add le_rfl hsum_le)⟩

private lemma log_bound_div_pow {ε₀₀ εStar r B : ℝ} (hε : 0 < εStar) (hr : 1 < r) (hB : 0 < B)
    (h1 : ε₀₀ / εStar ≤ B) {m : ℕ} (hm : Nat.ceil (Real.log B / Real.log r) ≤ m) :
    B ≤ r ^ m ∧ ε₀₀ / r ^ m ≤ εStar := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr
  have hpow_pos : 0 < r ^ m := pow_pos hr_pos m
  have hceil_le : Real.log B / Real.log r ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm)
  have hlog_le : Real.log B ≤ Real.log (r ^ m) := by
    simpa only [Real.log_pow] using (div_le_iff₀ hlogr_pos).mp hceil_le
  have hB_le_pow : B ≤ r ^ m := (Real.log_le_log_iff hB hpow_pos).mp hlog_le
  have heps_le : ε₀₀ / r ^ m ≤ εStar := (div_le_iff₀ hpow_pos).mpr
    ((div_le_iff₀ hε).mp (h1.trans hB_le_pow) |>.trans_eq (mul_comm _ _))
  exact ⟨hB_le_pow, heps_le⟩

/-- Unconditional existence of an a priori stopping index `mStar : ℕ` satisfying the hypotheses
of `Papers.arxiv_2105_08417.seqAlgo_approxSol` for any `δ > 0`, `ε₀₀ > 0`, `r > 1`, and
`εStar > 0`. -/
theorem exists_seqAlgo_stopping_index
    {E Y I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ρ : WithTop ℝ≥0} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    (hsc : IsSipStrictlyConvex X f g)
    (hparam : IsCoreParamValid δBar δUnder ρ)
    {δ ε₀₀ r εStar : ℝ}
    (hδ : 0 < δ) (hε₀₀ : 0 < ε₀₀) (hr : 1 < r) (hεStar : 0 < εStar) :
    ∃ mStar : ℕ, ∀ m ≥ mStar,
      ε₀₀ / r ^ m ≤ εStar ∧
        sipModulus X f (Metric.diam X / εStar * (ε₀₀ / r ^ m)) ≤ δ / 2 ∧
        δBar m ≤ δ / 2 := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  let m₁ : ℕ := Nat.ceil (Real.log (ε₀₀ / εStar) / Real.log r)
  have hm₁ : ∀ m ≥ m₁, ε₀₀ / r ^ m ≤ εStar := fun m hm ↦
    (log_bound_div_pow hεStar hr (div_pos hε₀₀ hεStar) le_rfl hm).2
  have h1r_lt : 1 / r < 1 := (one_div_lt hr_pos one_pos).mpr (by simpa only [div_one] using hr)
  have heps_tend : Tendsto (fun m : ℕ ↦ ε₀₀ / r ^ m) atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ ε₀₀ * (1 / r) ^ m) atTop (𝓝 (ε₀₀ * 0)) :=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h1r_lt)
    simpa only [mul_zero, div_eq_mul_inv, one_div, one_mul, inv_pow] using hpow
  have harg_tend : Tendsto (fun m : ℕ ↦ Metric.diam X / εStar * (ε₀₀ / r ^ m)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul heps_tend
  have hmod_tend : Tendsto
      (fun m : ℕ ↦ sipModulus X f (Metric.diam X / εStar * (ε₀₀ / r ^ m))) atTop (𝓝 0) :=
    (tendsto_sipModulus_zero hsc.isCompact hsc.continuousOn_f).comp harg_tend
  obtain ⟨m₂, hm₂⟩ := Filter.eventually_atTop.mp
    (hmod_tend.eventually (Iic_mem_nhds (half_pos hδ)))
  obtain ⟨m₃, hm₃⟩ := Filter.eventually_atTop.mp
    (hparam.tendsto_deltaBar_zero.eventually (Iic_mem_nhds (half_pos hδ)))
  exact ⟨max m₁ (max m₂ m₃), fun m hm ↦ ⟨hm₁ m (le_trans (le_max_left _ _) hm),
    hm₂ m (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm),
    hm₃ m (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm)⟩⟩

/-- Explicit closed-form stopping index on a bounded domain `X` (so `Metric.ediam X ≠ ⊤` and
`Metric.diam X` equals its genuine finite metric diameter) when `f` is `LStar`-Lipschitz on `X`:
given any `m₀ : ℕ` with `δBar m ≤ δ / 2` for all `m ≥ m₀`, the logarithmic threshold
`max m₀ ⌈Real.log (max (ε₀₀ / εStar) (2 * LStar * diam X * ε₀₀ / (δ * εStar))) / Real.log r⌉₊`
satisfies all stopping-index bounds for `Papers.arxiv_2105_08417.seqAlgo_approxSol`. -/
theorem seqAlgo_explicit_stopping_index_of_lipschitzOnWith
    {E : Type*} [PseudoMetricSpace E] {X : Set E} {f : E → ℝ} {LStar : ℝ≥0}
    (hX : Bornology.IsBounded X) (hf_lip : LipschitzOnWith LStar f X)
    {δBar : ℕ → ℝ} {δ ε₀₀ r εStar : ℝ}
    (hδ : 0 < δ) (hε₀₀ : 0 < ε₀₀) (hr : 1 < r) (hεStar : 0 < εStar)
    {m₀ : ℕ} (hm₀ : ∀ m ≥ m₀, δBar m ≤ δ / 2) :
    let B : ℝ := max (ε₀₀ / εStar) (2 * (LStar : ℝ) * Metric.diam X * ε₀₀ / (δ * εStar))
    let mStar : ℕ := max m₀ (Nat.ceil (Real.log B / Real.log r))
    ∀ m ≥ mStar,
      ε₀₀ / r ^ m ≤ εStar ∧
        Metric.ediam X ≠ ⊤ ∧
        sipModulus X f (Metric.diam X / εStar * (ε₀₀ / r ^ m)) ≤ δ / 2 ∧
        δBar m ≤ δ / 2 := by
  intro B mStar m hm
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hB_pos : 0 < B := lt_of_lt_of_le (div_pos hε₀₀ hεStar) (le_max_left _ _)
  obtain ⟨hB_le_pow, heps_le⟩ := log_bound_div_pow hεStar hr hB_pos (le_max_left _ _)
    (le_trans (le_max_right _ _) hm)
  have hpow_pos : 0 < r ^ m := pow_pos hr_pos m
  have hediam : Metric.ediam X ≠ ⊤ := hX.ediam_ne_top
  have hmod_le : sipModulus X f (Metric.diam X / εStar * (ε₀₀ / r ^ m)) ≤ δ / 2 := by
    let s : ℝ := Metric.diam X / εStar * (ε₀₀ / r ^ m)
    have hs_nn : 0 ≤ s :=
      mul_nonneg (div_nonneg Metric.diam_nonneg hεStar.le) (div_nonneg hε₀₀.le hpow_pos.le)
    have hlip_bound : sipModulus X f s ≤ (LStar : ℝ) * s :=
      sipModulus_le_of_lipschitzOnWith hf_lip hs_nn
    have hmul : 2 * (LStar : ℝ) * Metric.diam X * ε₀₀ ≤ r ^ m * (δ * εStar) :=
      (div_le_iff₀ (mul_pos hδ hεStar)).mp ((le_max_right _ _).trans hB_le_pow)
    have hlin : (LStar : ℝ) * s ≤ δ / 2 := by
      rw [show (LStar : ℝ) * s =
          ((LStar : ℝ) * Metric.diam X * ε₀₀) / (εStar * r ^ m) by dsimp [s]; ring,
        div_le_div_iff₀ (mul_pos hεStar hpow_pos) two_pos]
      linarith [hmul]
    exact hlip_bound.trans hlin
  exact ⟨heps_le, hediam, hmod_le, hm₀ m (le_trans (le_max_left _ _) hm)⟩

/-- Existential Lipschitz stopping-index corollary on a bounded domain `X`, combining
`Papers.arxiv_2105_08417.seqAlgo_explicit_stopping_index_of_lipschitzOnWith` with `δBar m → 0`. -/
theorem exists_seqAlgo_stopping_index_of_lipschitzOnWith
    {E I : Type*} [PseudoMetricSpace E] {X : Set E} {f : E → ℝ} {LStar : ℝ≥0}
    (hX : Bornology.IsBounded X) (hf_lip : LipschitzOnWith LStar f X)
    {ρ : WithTop ℝ≥0} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    (hparam : IsCoreParamValid δBar δUnder ρ) {δ ε₀₀ r εStar : ℝ}
    (hδ : 0 < δ) (hε₀₀ : 0 < ε₀₀) (hr : 1 < r) (hεStar : 0 < εStar) :
    ∃ mStar : ℕ, ∀ m ≥ mStar,
      ε₀₀ / r ^ m ≤ εStar ∧
        Metric.ediam X ≠ ⊤ ∧
        sipModulus X f (Metric.diam X / εStar * (ε₀₀ / r ^ m)) ≤ δ / 2 ∧
        δBar m ≤ δ / 2 := by
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp
    (hparam.tendsto_deltaBar_zero.eventually (Iic_mem_nhds (half_pos hδ)))
  exact ⟨_, seqAlgo_explicit_stopping_index_of_lipschitzOnWith hX hf_lip hδ hε₀₀ hr hεStar hm₀⟩

end SeqAlgoApprox

/-! ### 5. Convergence of Infinite Sequential Runs -/

section SeqAlgoConvergence

/-- **Convergence of infinite sequential runs.** Under strict convexity, valid parameters, strict
feasibility, `0 < ε₀₀`, and `1 < r`, any non-terminating execution trace (`mEnd = ⊤`) of
`Papers.arxiv_2105_08417.IsSeqAlgoTrace` converges to the unique exact solution of the
semi-infinite
optimization problem. -/
theorem tendsto_unique_min_of_seqAlgo
    {E Y I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
    {X : Set E} {f : E → ℝ} {g : I → E → Y → ℝ}
    {ρ : WithTop ℝ≥0} {r ε₀₀ : ℝ} {δBar : ℕ → ℝ} {δUnder : ℕ → I → ℝ}
    {Y₀₀ : Finset Y} {xOut : ℕ → E} {εOut εInit : ℕ → ℝ} {kSeq : ℕ → ℕ}
    {YInit : ℕ → Finset Y}
    (hsc : IsSipStrictlyConvex X f g)
    (hparam : IsCoreParamValid δBar δUnder ρ)
    (hstrict : (sipStrictFeasibleSet X g Set.univ).Nonempty)
    (hε₀₀ : 0 < ε₀₀) (hr : 1 < r)
    (htrace : IsSeqAlgoTrace X f g ρ r ε₀₀ δBar δUnder Y₀₀ ⊤ xOut εOut εInit kSeq YInit) :
    ∃ xStar, xStar ∈ sipFeasibleSet X g 0 Set.univ ∧
      IsMinOn f (sipFeasibleSet X g 0 Set.univ) xStar ∧
      (∀ z ∈ sipFeasibleSet X g 0 Set.univ,
        IsMinOn f (sipFeasibleSet X g 0 Set.univ) z → z = xStar) ∧
      Tendsto xOut atTop (𝓝 xStar) := by
  classical
  have : CompactSpace Y := hsc.compactSpace_param
  have : Finite I := hsc.finite_index
  have hne : (sipFeasibleSet X g 0 Set.univ).Nonempty :=
    hstrict.mono sipStrictFeasibleSet_subset_sipFeasibleSet
  obtain ⟨xStar, ⟨hxStar_mem, hxStar_min⟩, hxStar_uniq⟩ :=
    existsUnique_isMinOn_sip_of_isSipStrictlyConvex hsc hne
  refine ⟨xStar, hxStar_mem, hxStar_min, fun z hz hz_min ↦ hxStar_uniq z ⟨hz, hz_min⟩, ?_⟩
  obtain ⟨εStar, hεStar_pos, hεStar_ne⟩ := exists_pos_nonempty_sipFeasibleSet_of_strict
    isCompact_univ (fun x hx i ↦ hsc.to_isSipContinuousOn.continuousOn_g_right hx i) hstrict
  have hF0_comp : IsCompact (sipFeasibleSet X g 0 Set.univ) :=
    isCompact_sipFeasibleSet hsc.isCompact
      fun i w _ ↦ hsc.to_isSipContinuousOn.continuousOn_g_left i w
  have hbdd_F0 : BddBelow (f '' sipFeasibleSet X g 0 Set.univ) :=
    (hF0_comp.image_of_continuousOn (hsc.continuousOn_f.mono sipFeasibleSet_subset)).bddBelow
  have hinf_eq : sInf (f '' sipFeasibleSet X g 0 Set.univ) = f xStar :=
    le_antisymm (csInf_le hbdd_F0 (mem_image_of_mem f hxStar_mem))
      (le_csInf (hne.image f) (by rintro _ ⟨z, hz, rfl⟩; exact hxStar_min hz))
  have hxOut_feas : ∀ m : ℕ, xOut m ∈ sipFeasibleSet X g 0 Set.univ := fun m ↦ by
    have hεInit_pos : 0 < εInit m := htrace.εInit_pos hε₀₀ (zero_lt_one.trans hr) le_top
    obtain ⟨x, y, iStar, εSeq, Yset, hfin, hxOut_eq, _⟩ := htrace.2.2.1 m le_top
    obtain ⟨kStar, hkStar_eq, hx_feas, _⟩ := feasFinite_terminates hsc
      (isCoreParamValid_shift_deltaBar hparam m) hstrict hr hεInit_pos hfin
    obtain rfl : kStar = kSeq m := WithTop.coe_injective hkStar_eq.symm
    rwa [hxOut_eq]
  have hf_upper : ∀ δ > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀, f (xOut m) ≤ f xStar + δ := by
    intro δ hδ
    obtain ⟨mStar, hmStar⟩ := exists_seqAlgo_stopping_index hsc hparam hδ hε₀₀ hr hεStar_pos
    refine ⟨mStar, fun m hm ↦ ?_⟩
    obtain ⟨hm_eps, hm_mod, _⟩ := hmStar m hm
    obtain ⟨_, _, hm_delta⟩ := hmStar (m + kSeq m) (hm.trans (Nat.le_add_right m (kSeq m)))
    obtain ⟨_, hf_bound⟩ := seqAlgo_step_bound hsc hparam hstrict hε₀₀ hr hεStar_pos hεStar_ne
      htrace le_top hm_eps
    rw [hinf_eq] at hf_bound
    linarith
  by_contra hnot_tend
  rw [(nhds_basis_opens xStar).tendsto_right_iff] at hnot_tend
  push Not at hnot_tend
  obtain ⟨V, ⟨hxStar_V, hV_open⟩, hfreq⟩ := hnot_tend
  rw [Filter.frequently_atTop] at hfreq
  let step : ℕ → ℕ := fun n ↦ Nat.find (hfreq n)
  let φ : ℕ → ℕ := Nat.rec (step 0) (fun _ prev ↦ step (prev + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ n)) (Nat.find_spec (hfreq (φ n + 1))).1
  have hφ_not : ∀ n, xOut (φ n) ∉ V := fun n ↦ by
    cases n with
    | zero => exact (Nat.find_spec (hfreq 0)).2
    | succ m => exact (Nat.find_spec (hfreq (φ m + 1))).2
  obtain ⟨xStar2, hxStar2_mem, ψ, hψ_mono, hx2_tend⟩ :=
    hF0_comp.tendsto_subseq (fun n ↦ hxOut_feas (φ n))
  have hx2_not_V : xStar2 ∉ V := hV_open.isClosed_compl.mem_of_tendsto hx2_tend
    (Filter.Eventually.of_forall fun j ↦ hφ_not (ψ j))
  have hf_sub_tend : Tendsto (fun j ↦ f (xOut (φ (ψ j)))) atTop (𝓝 (f xStar2)) :=
    (hsc.continuousOn_f.continuousWithinAt (sipFeasibleSet_subset hxStar2_mem)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx2_tend
        (Filter.Eventually.of_forall fun j ↦ sipFeasibleSet_subset (hxOut_feas (φ (ψ j)))))
  have hf_le_star : f xStar2 ≤ f xStar := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨m₀, hm₀⟩ := hf_upper δ hδ
    exact le_of_tendsto hf_sub_tend (Filter.eventually_atTop.mpr
      ⟨m₀, fun j hj ↦ hm₀ _ (hj.trans ((hφ_strict.comp hψ_mono).id_le j))⟩)
  have hx_eq : xStar2 = xStar := hxStar_uniq xStar2 ⟨hxStar2_mem, fun z hz ↦
    hf_le_star.trans (hxStar_min hz)⟩
  exact hx2_not_V (hx_eq ▸ hxStar_V)

end SeqAlgoConvergence

end Papers.arxiv_2105_08417
