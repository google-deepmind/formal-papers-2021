module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Reza Feyzmahdavian, Mikael Johansson,
   "Asynchronous Iterations in Optimization: New Sequence Results and Sharper Algorithmic
   Guarantees", arXiv:2109.04522 (v1), https://arxiv.org/abs/2109.04522. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2109_04522.ProbTools

import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Moments.SampleMean

/-!
# ARock Iterates, Prefix Factorization, and Inconsistent-Read Error Bounds

Formalization of Euclidean pseudo-contractions, bounded asynchronous read-delay index sets,
constructive ARock asynchronous Krasnosel'skiĭ–Mann iterates and inconsistent-read vectors on a
block Hilbert space `PiLp 2 B`, deterministic finite-prefix factorization under mutually
independent uniformly distributed coordinate selections, and the expected squared read-error and
cross inner-product bounds.

## Main declarations

* `Papers.arxiv_2109_04522.IsEuclidPseudoContraction`,
  `Papers.arxiv_2109_04522.isEuclidPseudoContraction_def`,
  `Papers.arxiv_2109_04522.isEuclidPseudoContraction_iff`,
  `Papers.arxiv_2109_04522.neg_inner_sub_le_of_pseudoContraction`: Euclidean pseudo-contraction
  predicate (`0 ≤ c < 1`, fixed point `xStar`) and inner-product descent inequality.
* `Papers.arxiv_2109_04522.IsARockDelaySet`,
  `Papers.arxiv_2109_04522.isARockDelaySet_def`,
  `Papers.arxiv_2109_04522.isARockDelaySet_iff`,
  `Papers.arxiv_2109_04522.card_le_of_isARockDelaySet`,
  `Papers.arxiv_2109_04522.delaySet_zero_eq_empty`: bounded delay index sets `J k`, cardinality
  bound `(J k).card ≤ τ`, and vanishing when `τ = 0`.
* `Papers.arxiv_2109_04522.arockIter`, `Papers.arxiv_2109_04522.arockRead`,
  `Papers.arxiv_2109_04522.arockRead_def`, `Papers.arxiv_2109_04522.arockIter_def`,
  `Papers.arxiv_2109_04522.arockIter_zero`, `Papers.arxiv_2109_04522.arockIter_succ`,
  `Papers.arxiv_2109_04522.arockIter_succ_apply_self`,
  `Papers.arxiv_2109_04522.arockIter_succ_apply_of_ne`,
  `Papers.arxiv_2109_04522.arockIter_eq_read_add_sum`,
  `Papers.arxiv_2109_04522.arockRead_eq_arockIter_of_zero_delay`: constructive ARock iterates,
  blockwise update rules, and inconsistent-read vectors on `PiLp 2 B`.
* `Papers.arxiv_2109_04522.padPrefix`, `Papers.arxiv_2109_04522.padPrefix_def`,
  `Papers.arxiv_2109_04522.arockDet`, `Papers.arxiv_2109_04522.arockDet_def`,
  `Papers.arxiv_2109_04522.arockDetRead`, `Papers.arxiv_2109_04522.arockDetRead_def`,
  `Papers.arxiv_2109_04522.arockIter_eq_comp_prefix`,
  `Papers.arxiv_2109_04522.arockRead_eq_comp_prefix`,
  `Papers.arxiv_2109_04522.integrable_arock_prefix`,
  `Papers.arxiv_2109_04522.integrable_arockRead_sub_norm_sq`,
  `Papers.arxiv_2109_04522.integrable_arockRead_op_norm_sq`,
  `Papers.arxiv_2109_04522.integral_inner_piLp_single_of_indepFun`,
  `Papers.arxiv_2109_04522.integral_norm_piLp_single_sq_of_indepFun`: finite-prefix
  factorization, Bochner integrability, and single-block conditional expectation identities.
* `Papers.arxiv_2109_04522.arock_read_error_le`,
  `Papers.arxiv_2109_04522.arock_read_inner_le`: expected squared read-error and cross
  inner-product bounds under `ProbabilityTheory.uniformOn Set.univ`.

## Source correspondence

From `PIAG1.tex` (Subsection `` and Appendix E
``, `arXiv:2109.04522v2`):

* Assumption 4.18 (``): `IsEuclidPseudoContraction`, `IsARockDelaySet`.
* Equations `` and ``: `arockIter`, `arockRead`,
  `arockIter_succ`, `arockIter_succ_apply_self`, `arockIter_succ_apply_of_ne`,
  `arockIter_eq_read_add_sum`.
* Equation ``: `neg_inner_sub_le_of_pseudoContraction`.
* Lemma E.1 (``): `arock_read_error_le`.
* Lemma E.2 (``): `arock_read_inner_le` (with `0 < τ` guarding `1 / (τ : ℝ)`).

## Formalization Notes

None. (Note: `IsEuclidPseudoContraction` allows `0 ≤ c < 1`, strictly generalizing `c ∈ (0, 1)` so
that the condition-number specialization `Q = 1`, `c = 0` in asynchronous coordinate descent is
covered directly; `arock_read_inner_le` makes `0 < τ` explicit to guard `1 / (τ : ℝ)`.)
-/

@[expose] public section

namespace Papers.arxiv_2109_04522

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

section PseudoContraction

/-- An operator `T : E → E` on a normed additive commutative group is a Euclidean pseudo-contraction
at fixed point `xStar` with modulus `c` if `0 ≤ c < 1`, `T xStar = xStar`, and
`‖T x - xStar‖ ≤ c * ‖x - xStar‖` for all `x`. -/
def IsEuclidPseudoContraction {E : Type*} [NormedAddCommGroup E] (T : E → E) (xStar : E)
    (c : ℝ) : Prop :=
  0 ≤ c ∧ c < 1 ∧ T xStar = xStar ∧ ∀ x : E, ‖T x - xStar‖ ≤ c * ‖x - xStar‖

/-- Definitional unfolding of `IsEuclidPseudoContraction`. -/
theorem isEuclidPseudoContraction_def {E : Type*} [NormedAddCommGroup E] (T : E → E) (xStar : E)
    (c : ℝ) :
    IsEuclidPseudoContraction T xStar c =
      (0 ≤ c ∧ c < 1 ∧ T xStar = xStar ∧ ∀ x : E, ‖T x - xStar‖ ≤ c * ‖x - xStar‖) := rfl

/-- Characterization of `IsEuclidPseudoContraction`. -/
@[simp, grind =]
theorem isEuclidPseudoContraction_iff {E : Type*} [NormedAddCommGroup E] {T : E → E} {xStar : E}
    {c : ℝ} :
    IsEuclidPseudoContraction T xStar c ↔
      0 ≤ c ∧ c < 1 ∧ T xStar = xStar ∧ ∀ x : E, ‖T x - xStar‖ ≤ c * ‖x - xStar‖ := Iff.rfl

/-- Inner-product descent inequality for a Euclidean pseudo-contraction `T` at fixed point `xStar`
with modulus `c`:
`-⟪x - xStar, x - T x⟫_ℝ ≤ -((1 - c ^ 2) / 2) * ‖x - xStar‖ ^ 2 - (1 / 2) * ‖x - T x‖ ^ 2`. -/
theorem neg_inner_sub_le_of_pseudoContraction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E → E} {xStar : E} {c : ℝ}
    (hT : IsEuclidPseudoContraction T xStar c) (x : E) :
    -⟪x - xStar, x - T x⟫_ℝ ≤
      -((1 - c ^ 2) / 2) * ‖x - xStar‖ ^ 2 - (1 / 2) * ‖x - T x‖ ^ 2 := by
  have hsq : ‖T x - xStar‖ ^ 2 ≤ c ^ 2 * ‖x - xStar‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hT.2.2.2 x) 2
  have hexp := norm_sub_sq_real (x - xStar) (x - T x)
  rw [show (x - xStar) - (x - T x) = T x - xStar by abel] at hexp
  linarith

end PseudoContraction

section DelaySets

/-- Bounded-delay index-set condition for ARock: at every step `k`, every interfering update index
`j ∈ J k` satisfies `k - τ ≤ j` and `j < k`. -/
def IsARockDelaySet (τ : ℕ) (J : ℕ → Finset ℕ) : Prop :=
  ∀ k : ℕ, ∀ j ∈ J k, k - τ ≤ j ∧ j < k

/-- Definitional unfolding of `IsARockDelaySet`. -/
theorem isARockDelaySet_def (τ : ℕ) (J : ℕ → Finset ℕ) :
    IsARockDelaySet τ J = (∀ k : ℕ, ∀ j ∈ J k, k - τ ≤ j ∧ j < k) := rfl

/-- Characterization of `IsARockDelaySet`. -/
@[simp, grind =]
theorem isARockDelaySet_iff {τ : ℕ} {J : ℕ → Finset ℕ} :
    IsARockDelaySet τ J ↔ ∀ k : ℕ, ∀ j ∈ J k, k - τ ≤ j ∧ j < k := Iff.rfl

private lemma subset_Ico_of_isARockDelaySet {τ : ℕ} {J : ℕ → Finset ℕ}
    (hJ : IsARockDelaySet τ J) (k : ℕ) : J k ⊆ Finset.Ico (k - τ) k :=
  fun j hj ↦ Finset.mem_Ico.mpr (hJ k j hj)

/-- Under `IsARockDelaySet τ J`, each delay index set `J k` has cardinality at most `τ`. -/
theorem card_le_of_isARockDelaySet {τ : ℕ} {J : ℕ → Finset ℕ}
    (hJ : IsARockDelaySet τ J) (k : ℕ) : (J k).card ≤ τ := by
  have hsub := Finset.card_le_card (subset_Ico_of_isARockDelaySet hJ k)
  rw [Nat.card_Ico] at hsub
  omega

/-- Under zero delay bound (`IsARockDelaySet 0 J`), every interfering update set `J k` is empty. -/
theorem delaySet_zero_eq_empty {J : ℕ → Finset ℕ} (hJ : IsARockDelaySet 0 J) (k : ℕ) :
    J k = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
    have hbd := hJ k j hj
    omega

end DelaySets

section ARockIterates

variable {m : ℕ} {B : Fin m → Type*} [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)]

/-- Constructive ARock iterate sequence on `PiLp 2 B`, updating coordinate block `idx k ω` at step
`k` using the inconsistent read `arockRead S J γ x₀ idx k ω`. -/
noncomputable def arockIter {Ω : Type*} (S : PiLp 2 B → PiLp 2 B) (J : ℕ → Finset ℕ) (γ : ℝ)
    (x₀ : PiLp 2 B) (idx : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) : PiLp 2 B :=
  (Nat.rec (motive := fun _ ↦ ℕ → PiLp 2 B) (fun _ ↦ x₀)
    (fun n h ↦
      let xHatn := h n - ∑ j ∈ (J n).filter (· < n), (h (j + 1) - h j)
      let xSucc := h n - γ • PiLp.single 2 (idx n ω) (S xHatn (idx n ω))
      fun r ↦ if r ≤ n then h r else xSucc) k) k

/-- Inconsistent read vector `xHat k ω` evaluated at step `k` of ARock by subtracting the
interfering block updates indexed by `(J k).filter (· < k)` from `arockIter S J γ x₀ idx k ω`. -/
noncomputable def arockRead {Ω : Type*} (S : PiLp 2 B → PiLp 2 B) (J : ℕ → Finset ℕ) (γ : ℝ)
    (x₀ : PiLp 2 B) (idx : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) : PiLp 2 B :=
  arockIter S J γ x₀ idx k ω -
    ∑ j ∈ (J k).filter (· < k),
      (arockIter S J γ x₀ idx (j + 1) ω - arockIter S J γ x₀ idx j ω)

/-- Definitional formula for `arockRead`. -/
theorem arockRead_def {Ω : Type*} (S : PiLp 2 B → PiLp 2 B) (J : ℕ → Finset ℕ) (γ : ℝ)
    (x₀ : PiLp 2 B) (idx : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) :
    arockRead S J γ x₀ idx k ω =
      arockIter S J γ x₀ idx k ω -
        ∑ j ∈ (J k).filter (· < k),
          (arockIter S J γ x₀ idx (j + 1) ω - arockIter S J γ x₀ idx j ω) := rfl

private noncomputable def arockRecHist {Ω : Type*} (S : PiLp 2 B → PiLp 2 B) (J : ℕ → Finset ℕ)
    (γ : ℝ) (x₀ : PiLp 2 B) (idx : ℕ → Ω → Fin m) (ω : Ω) : ℕ → ℕ → PiLp 2 B :=
  Nat.rec (fun _ ↦ x₀) fun n h ↦
    let xHatn := h n - ∑ j ∈ (J n).filter (· < n), (h (j + 1) - h j)
    let xSucc := h n - γ • PiLp.single 2 (idx n ω) (S xHatn (idx n ω))
    fun r ↦ if r ≤ n then h r else xSucc

private lemma arockRecHist_eq_of_le {Ω : Type*} (S : PiLp 2 B → PiLp 2 B) (J : ℕ → Finset ℕ)
    (γ : ℝ) (x₀ : PiLp 2 B) (idx : ℕ → Ω → Fin m) (ω : Ω) :
    ∀ {k n : ℕ}, n ≤ k → arockRecHist S J γ x₀ idx ω k n = arockIter S J γ x₀ idx n ω := by
  intro k
  induction k with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    rfl
  | succ k ih =>
    intro n hn
    rcases eq_or_lt_of_le hn with rfl | hlt
    · rfl
    · have hle : n ≤ k := Nat.lt_succ_iff.mp hlt
      change (if n ≤ k then arockRecHist S J γ x₀ idx ω k n else _) = _
      simp only [hle, ↓reduceIte]
      exact ih hle

/-- Initial iterate of ARock: `arockIter S J γ x₀ idx 0 ω = x₀`. -/
@[simp]
theorem arockIter_zero {Ω : Type*} (S : PiLp 2 B → PiLp 2 B) (J : ℕ → Finset ℕ) (γ : ℝ)
    (x₀ : PiLp 2 B) (idx : ℕ → Ω → Fin m) (ω : Ω) :
    arockIter S J γ x₀ idx 0 ω = x₀ := rfl

/-- Single-step update rule of ARock:
`x (k + 1) ω = x k ω - γ • PiLp.single 2 (idx k ω) (S (xHat k ω) (idx k ω))`. -/
theorem arockIter_succ {Ω : Type*} (S : PiLp 2 B → PiLp 2 B) (J : ℕ → Finset ℕ) (γ : ℝ)
    (x₀ : PiLp 2 B) (idx : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) :
    arockIter S J γ x₀ idx (k + 1) ω =
      arockIter S J γ x₀ idx k ω -
        γ • PiLp.single 2 (idx k ω) (S (arockRead S J γ x₀ idx k ω) (idx k ω)) := by
  change (if k + 1 ≤ k then _ else _) = _
  simp only [Nat.not_succ_le_self, ↓reduceIte]
  have hk_eq : arockRecHist S J γ x₀ idx ω k k = arockIter S J γ x₀ idx k ω := rfl
  have hsum : ∑ j ∈ (J k).filter (· < k),
      (arockRecHist S J γ x₀ idx ω k (j + 1) - arockRecHist S J γ x₀ idx ω k j) =
    ∑ j ∈ (J k).filter (· < k),
      (arockIter S J γ x₀ idx (j + 1) ω - arockIter S J γ x₀ idx j ω) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hjk : j < k := (Finset.mem_filter.mp hj).2
      rw [arockRecHist_eq_of_le S J γ x₀ idx ω (by omega),
        arockRecHist_eq_of_le S J γ x₀ idx ω hjk.le]
  change arockRecHist S J γ x₀ idx ω k k - γ • PiLp.single 2 (idx k ω)
      (S (arockRecHist S J γ x₀ idx ω k k - ∑ j ∈ (J k).filter (· < k),
        (arockRecHist S J γ x₀ idx ω k (j + 1) - arockRecHist S J γ x₀ idx ω k j)) (idx k ω)) = _
  rw [hk_eq, hsum, ← arockRead_def]

/-- Active-block coordinate update of ARock at block `idx k ω`. -/
theorem arockIter_succ_apply_self {Ω : Type*} (S : PiLp 2 B → PiLp 2 B) (J : ℕ → Finset ℕ)
    (γ : ℝ) (x₀ : PiLp 2 B) (idx : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) :
    arockIter S J γ x₀ idx (k + 1) ω (idx k ω) =
      arockIter S J γ x₀ idx k ω (idx k ω) -
        γ • S (arockRead S J γ x₀ idx k ω) (idx k ω) := by
  rw [arockIter_succ, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_eq_same]

/-- Inactive-block preservation of ARock: blocks `j ≠ idx k ω` are unchanged at step `k`. -/
theorem arockIter_succ_apply_of_ne {Ω : Type*} (S : PiLp 2 B → PiLp 2 B) (J : ℕ → Finset ℕ)
    (γ : ℝ) (x₀ : PiLp 2 B) (idx : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) {j : Fin m}
    (hj : j ≠ idx k ω) :
    arockIter S J γ x₀ idx (k + 1) ω j = arockIter S J γ x₀ idx k ω j := by
  rw [arockIter_succ]
  simp [Pi.single_eq_of_ne hj]

/-- Recursive characterization of `arockIter`. -/
theorem arockIter_def {Ω : Type*} (S : PiLp 2 B → PiLp 2 B) (J : ℕ → Finset ℕ) (γ : ℝ)
    (x₀ : PiLp 2 B) (idx : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) :
    arockIter S J γ x₀ idx k ω =
      Nat.casesOn k x₀ (fun n ↦ arockIter S J γ x₀ idx n ω -
        γ • PiLp.single 2 (idx n ω) (S (arockRead S J γ x₀ idx n ω) (idx n ω))) := by
  cases k with
  | zero => exact arockIter_zero S J γ x₀ idx ω
  | succ n => exact arockIter_succ S J γ x₀ idx n ω

/-- Under `IsARockDelaySet τ J`, the shared-memory iterate equals the inconsistent read plus the
sum of all updates over `j ∈ J k`. -/
theorem arockIter_eq_read_add_sum {τ : ℕ} {Ω : Type*} (S : PiLp 2 B → PiLp 2 B)
    {J : ℕ → Finset ℕ} (hJ : IsARockDelaySet τ J) (γ : ℝ) (x₀ : PiLp 2 B)
    (idx : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) :
    arockIter S J γ x₀ idx k ω =
      arockRead S J γ x₀ idx k ω +
        ∑ j ∈ J k, (arockIter S J γ x₀ idx (j + 1) ω - arockIter S J γ x₀ idx j ω) := by
  rw [arockRead_def, Finset.filter_true_of_mem fun j hj ↦ (hJ k j hj).2]
  abel

private lemma arockIter_sub_arockRead_eq {τ : ℕ} {Ω : Type*} (S : PiLp 2 B → PiLp 2 B)
    {J : ℕ → Finset ℕ} (hJ : IsARockDelaySet τ J) (γ : ℝ) (x₀ : PiLp 2 B)
    (idx : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) :
    arockIter S J γ x₀ idx k ω - arockRead S J γ x₀ idx k ω =
      (-γ) • ∑ j ∈ J k, PiLp.single 2 (idx j ω) (S (arockRead S J γ x₀ idx j ω) (idx j ω)) := by
  have hsum : ∑ j ∈ J k, (arockIter S J γ x₀ idx (j + 1) ω - arockIter S J γ x₀ idx j ω) =
      ∑ j ∈ J k, (-(γ • PiLp.single 2 (idx j ω) (S (arockRead S J γ x₀ idx j ω) (idx j ω)))) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [arockIter_succ]; abel
  calc arockIter S J γ x₀ idx k ω - arockRead S J γ x₀ idx k ω
      = ∑ j ∈ J k, (arockIter S J γ x₀ idx (j + 1) ω - arockIter S J γ x₀ idx j ω) := by
        rw [arockIter_eq_read_add_sum S hJ γ x₀ idx k ω]; abel
    _ = ∑ j ∈ J k,
          (-(γ • PiLp.single 2 (idx j ω) (S (arockRead S J γ x₀ idx j ω) (idx j ω)))) := hsum
    _ = -(γ • ∑ j ∈ J k,
          PiLp.single 2 (idx j ω) (S (arockRead S J γ x₀ idx j ω) (idx j ω))) := by
        rw [Finset.sum_neg_distrib, Finset.smul_sum]
    _ = (-γ) • ∑ j ∈ J k,
          PiLp.single 2 (idx j ω) (S (arockRead S J γ x₀ idx j ω) (idx j ω)) := by rw [neg_smul]

/-- Under zero delay bound (`IsARockDelaySet 0 J`), the inconsistent read `arockRead` coincides
with the current iterate `arockIter`. -/
theorem arockRead_eq_arockIter_of_zero_delay {Ω : Type*} (S : PiLp 2 B → PiLp 2 B)
    {J : ℕ → Finset ℕ} (hJ : IsARockDelaySet 0 J) (γ : ℝ) (x₀ : PiLp 2 B)
    (idx : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) :
    arockRead S J γ x₀ idx k ω = arockIter S J γ x₀ idx k ω := by
  have hneg := arockIter_sub_arockRead_eq S hJ γ x₀ idx k ω
  rw [delaySet_zero_eq_empty hJ k, Finset.sum_empty, smul_zero, sub_eq_zero] at hneg
  exact hneg.symm

end ARockIterates

section PrefixFactorization

/-- Zero-padded extension of a finite coordinate-choice tuple `p : Fin k → Fin m` to `ℕ → Fin m`. -/
def padPrefix {m k : ℕ} [NeZero m] (p : Fin k → Fin m) (j : ℕ) : Fin m :=
  if hj : j < k then p ⟨j, hj⟩ else 0

/-- Definitional formula for `padPrefix`. -/
theorem padPrefix_def {m k : ℕ} [NeZero m] (p : Fin k → Fin m) (j : ℕ) :
    padPrefix p j = if hj : j < k then p ⟨j, hj⟩ else 0 := rfl

private lemma padPrefix_eq {m k : ℕ} [NeZero m] {Ω : Type*} (idx : ℕ → Ω → Fin m) (ω : Ω)
    {j : ℕ} (hj : j < k) : padPrefix (fun r : Fin k ↦ idx r.1 ω) j = idx j ω := by
  simp [padPrefix_def, hj]

/-- Deterministic ARock iterate evaluated along a fixed coordinate-index sequence `ξ : ℕ → Fin m`.
-/
noncomputable def arockDet {m : ℕ} {B : Fin m → Type*}
    [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)]
    (S : PiLp 2 B → PiLp 2 B) (J : ℕ → Finset ℕ) (γ : ℝ) (x₀ : PiLp 2 B)
    (ξ : ℕ → Fin m) (k : ℕ) : PiLp 2 B :=
  arockIter S J γ x₀ (fun j (_ : Unit) ↦ ξ j) k ()

/-- Definitional formula for `arockDet`. -/
theorem arockDet_def {m : ℕ} {B : Fin m → Type*}
    [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)]
    (S : PiLp 2 B → PiLp 2 B) (J : ℕ → Finset ℕ) (γ : ℝ) (x₀ : PiLp 2 B)
    (ξ : ℕ → Fin m) (k : ℕ) :
    arockDet S J γ x₀ ξ k = arockIter S J γ x₀ (fun j (_ : Unit) ↦ ξ j) k () := rfl

/-- Deterministic ARock inconsistent-read vector evaluated along a fixed coordinate-index sequence
`ξ : ℕ → Fin m`. -/
noncomputable def arockDetRead {m : ℕ} {B : Fin m → Type*}
    [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)]
    (S : PiLp 2 B → PiLp 2 B) (J : ℕ → Finset ℕ) (γ : ℝ) (x₀ : PiLp 2 B)
    (ξ : ℕ → Fin m) (k : ℕ) : PiLp 2 B :=
  arockRead S J γ x₀ (fun j (_ : Unit) ↦ ξ j) k ()

/-- Definitional formula for `arockDetRead`. -/
theorem arockDetRead_def {m : ℕ} {B : Fin m → Type*}
    [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)]
    (S : PiLp 2 B → PiLp 2 B) (J : ℕ → Finset ℕ) (γ : ℝ) (x₀ : PiLp 2 B)
    (ξ : ℕ → Fin m) (k : ℕ) :
    arockDetRead S J γ x₀ ξ k = arockRead S J γ x₀ (fun j (_ : Unit) ↦ ξ j) k () := rfl

private lemma arockIter_eq_of_eq_lt {m : ℕ} {B : Fin m → Type*}
    [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)]
    {Ω₁ Ω₂ : Type*} (S : PiLp 2 B → PiLp 2 B) (J : ℕ → Finset ℕ) (γ : ℝ) (x₀ : PiLp 2 B)
    {idx₁ : ℕ → Ω₁ → Fin m} {idx₂ : ℕ → Ω₂ → Fin m} {ω₁ : Ω₁} {ω₂ : Ω₂} {k : ℕ}
    (hξ : ∀ j < k, idx₁ j ω₁ = idx₂ j ω₂) :
    ∀ l ≤ k, arockIter S J γ x₀ idx₁ l ω₁ = arockIter S J γ x₀ idx₂ l ω₂ := by
  intro l hl
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    cases l with
    | zero => simp
    | succ n =>
      have hn_lt : n < k := Nat.lt_of_succ_le hl
      rw [arockIter_succ, arockIter_succ, ih n (Nat.lt_succ_self n) hn_lt.le, hξ n hn_lt]
      have hread : arockRead S J γ x₀ idx₁ n ω₁ = arockRead S J γ x₀ idx₂ n ω₂ := by
        rw [arockRead_def, arockRead_def, ih n (Nat.lt_succ_self n) hn_lt.le]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j < n := (Finset.mem_filter.mp hj).2
        rw [ih (j + 1) (by omega) (by omega), ih j (by omega) (by omega)]
      rw [hread]

/-- For `l ≤ k`, `arockIter S J γ x₀ idx l ω` factors deterministically through the finite prefix
`(idx 0 ω, ..., idx (k - 1) ω)`. -/
theorem arockIter_eq_comp_prefix {m : ℕ} [NeZero m] {B : Fin m → Type*}
    [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)]
    {Ω : Type*} (S : PiLp 2 B → PiLp 2 B) (J : ℕ → Finset ℕ) (γ : ℝ) (x₀ : PiLp 2 B)
    (idx : ℕ → Ω → Fin m) {l k : ℕ} (hl : l ≤ k) (ω : Ω) :
    arockIter S J γ x₀ idx l ω =
      arockDet S J γ x₀ (padPrefix (fun r : Fin k ↦ idx r.1 ω)) l :=
  arockIter_eq_of_eq_lt S J γ x₀ (fun _ hj ↦ (padPrefix_eq idx ω hj).symm) l hl

/-- For `l ≤ k`, `arockRead S J γ x₀ idx l ω` factors deterministically through the finite prefix
`(idx 0 ω, ..., idx (k - 1) ω)`. -/
theorem arockRead_eq_comp_prefix {m : ℕ} [NeZero m] {B : Fin m → Type*}
    [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)]
    {Ω : Type*} (S : PiLp 2 B → PiLp 2 B) (J : ℕ → Finset ℕ) (γ : ℝ) (x₀ : PiLp 2 B)
    (idx : ℕ → Ω → Fin m) {l k : ℕ} (hl : l ≤ k) (ω : Ω) :
    arockRead S J γ x₀ idx l ω =
      arockDetRead S J γ x₀ (padPrefix (fun r : Fin k ↦ idx r.1 ω)) l := by
  rw [arockDetRead_def, arockRead_def, arockRead_def,
    arockIter_eq_comp_prefix (k := k) S J γ x₀ idx hl ω, arockDet_def]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjl : j < l := (Finset.mem_filter.mp hj).2
  rw [arockIter_eq_comp_prefix (k := k) S J γ x₀ idx (by omega) ω,
    arockIter_eq_comp_prefix (k := k) S J γ x₀ idx (by omega) ω, arockDet_def, arockDet_def]

/-- Any random vector factoring through a finite measurable coordinate prefix
`(idx 0 ω, ..., idx (k - 1) ω)` on a probability space is Bochner integrable. -/
theorem integrable_arock_prefix {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup F]
    {m : ℕ} {idx : ℕ → Ω → Fin m} (hmeas : ∀ j, Measurable (idx j))
    (k : ℕ) (f : (Fin k → Fin m) → F) {g : Ω → F}
    (hg : ∀ ω, g ω = f (fun r : Fin k ↦ idx r.1 ω)) :
    Integrable g μ := by
  rw [show g = fun ω ↦ f (fun r : Fin k ↦ idx r.1 ω) from funext hg]
  exact Integrable.of_finite.comp_measurable (measurable_pi_iff.2 fun r ↦ hmeas r.1)

/-- Square-norm integrability of `arockRead S J γ x₀ idx l · - v` on a probability space. -/
theorem integrable_arockRead_sub_norm_sq {m : ℕ} [NeZero m] {B : Fin m → Type*}
    [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (S : PiLp 2 B → PiLp 2 B) (J : ℕ → Finset ℕ) (γ : ℝ) (x₀ v : PiLp 2 B)
    {idx : ℕ → Ω → Fin m} (hmeas : ∀ j, Measurable (idx j)) {l k : ℕ} (hl : l ≤ k) :
    Integrable (fun ω ↦ ‖arockRead S J γ x₀ idx l ω - v‖ ^ 2) μ :=
  integrable_arock_prefix hmeas k (fun p ↦ ‖arockDetRead S J γ x₀ (padPrefix p) l - v‖ ^ 2)
    fun ω ↦ by rw [arockRead_eq_comp_prefix S J γ x₀ idx hl ω]

/-- Square-norm integrability of `S (arockRead S J γ x₀ idx l ·)` on a probability space. -/
theorem integrable_arockRead_op_norm_sq {m : ℕ} [NeZero m] {B : Fin m → Type*}
    [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (S : PiLp 2 B → PiLp 2 B) (J : ℕ → Finset ℕ) (γ : ℝ) (x₀ : PiLp 2 B)
    {idx : ℕ → Ω → Fin m} (hmeas : ∀ j, Measurable (idx j)) {l k : ℕ} (hl : l ≤ k) :
    Integrable (fun ω ↦ ‖S (arockRead S J γ x₀ idx l ω)‖ ^ 2) μ :=
  integrable_arock_prefix hmeas k (fun p ↦ ‖S (arockDetRead S J γ x₀ (padPrefix p) l)‖ ^ 2)
    fun ω ↦ by rw [arockRead_eq_comp_prefix S J γ x₀ idx hl ω]

/-- Expectation of the inner product of a prefix-determined vector `f` with a uniformly sampled
single-block embedding `PiLp.single 2 (idx j ω) (v · (idx j ω))`. -/
theorem integral_inner_piLp_single_of_indepFun {m : ℕ} {B : Fin m → Type*}
    [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)]
    [∀ i, CompleteSpace (B i)] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {idx : ℕ → Ω → Fin m}
    (hind : iIndepFun idx μ) (hmeas : ∀ j, Measurable (idx j))
    (hmap : ∀ j, μ.map (idx j) = ProbabilityTheory.uniformOn (Set.univ : Set (Fin m)))
    (j : ℕ) (f v : (Fin j → Fin m) → PiLp 2 B) :
    ∫ ω, ⟪f (fun r : Fin j ↦ idx r.1 ω),
        PiLp.single 2 (idx j ω) (v (fun r : Fin j ↦ idx r.1 ω) (idx j ω))⟫_ℝ ∂μ =
      (m : ℝ)⁻¹ *
        ∫ ω, ⟪f (fun r : Fin j ↦ idx r.1 ω), v (fun r : Fin j ↦ idx r.1 ω)⟫_ℝ ∂μ := by
  let X : Ω → (Fin j → Fin m) := fun ω r ↦ idx r.1 ω
  have hXY : IndepFun X (idx j) μ := indepFun_past_self hind hmeas j
  have hX : AEMeasurable X μ := (measurable_pi_iff.2 fun r : Fin j ↦ hmeas r.1).aemeasurable
  have hY : AEMeasurable (idx j) μ := (hmeas j).aemeasurable
  have hint :
      Integrable (fun p : (Fin j → Fin m) × Fin m ↦ ⟪f p.1, PiLp.single 2 p.2 (v p.1 p.2)⟫_ℝ)
        ((μ.map X).prod (μ.map (idx j))) := Integrable.of_finite
  have hmean : ∀ a : Fin j → Fin m,
      ∫ b : Fin m, PiLp.single 2 b (v a b) ∂(μ.map (idx j)) = (m : ℝ)⁻¹ • v a := fun a ↦ by
    rw [hmap j, TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, sum_piLp_single_eq]
  rw [integral_inner_of_indepFun hXY hX hY hint (fun _ ↦ Integrable.of_finite) hmean]
  simp_rw [real_inner_smul_right, integral_const_mul]; rfl

/-- Expected squared norm of a uniformly sampled single-block embedding
`PiLp.single 2 (idx j ω) (v · (idx j ω))` equals `(m : ℝ)⁻¹` times `𝔼[‖v‖ ^ 2]`. -/
theorem integral_norm_piLp_single_sq_of_indepFun {m : ℕ} {B : Fin m → Type*}
    [∀ i, NormedAddCommGroup (B i)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {idx : ℕ → Ω → Fin m} (hind : iIndepFun idx μ) (hmeas : ∀ j, Measurable (idx j))
    (hmap : ∀ j, μ.map (idx j) = ProbabilityTheory.uniformOn (Set.univ : Set (Fin m)))
    (j : ℕ) (v : (Fin j → Fin m) → PiLp 2 B) :
    ∫ ω, ‖PiLp.single 2 (idx j ω) (v (fun r : Fin j ↦ idx r.1 ω) (idx j ω))‖ ^ 2 ∂μ =
      (m : ℝ)⁻¹ * ∫ ω, ‖v (fun r : Fin j ↦ idx r.1 ω)‖ ^ 2 ∂μ := by
  let X : Ω → (Fin j → Fin m) := fun ω r ↦ idx r.1 ω
  have hXY : IndepFun X (idx j) μ := indepFun_past_self hind hmeas j
  have hX : AEMeasurable X μ := (measurable_pi_iff.2 fun r : Fin j ↦ hmeas r.1).aemeasurable
  have hY : AEMeasurable (idx j) μ := (hmeas j).aemeasurable
  simp_rw [norm_piLp_single_sq]
  have hint : Integrable (fun p : (Fin j → Fin m) × Fin m ↦ ‖v p.1 p.2‖ ^ 2)
      ((μ.map X).prod (μ.map (idx j))) := Integrable.of_finite
  rw [integral_comp_prod_of_indepFun hXY hX hY hint]
  have hinner : ∀ a : Fin j → Fin m,
      ∫ b : Fin m, ‖v a b‖ ^ 2 ∂(μ.map (idx j)) = (m : ℝ)⁻¹ * ‖v a‖ ^ 2 := fun a ↦ by
    rw [hmap j, TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul,
      ← PiLp.norm_sq_eq_of_L2]
  simp_rw [hinner]
  rw [integral_const_mul,
    integral_map hX (measurable_of_finite (fun a : Fin j → Fin m ↦ ‖v a‖ ^ 2)).aestronglyMeasurable]

end PrefixFactorization

section ARockReadErrorBounds

variable {m : ℕ} [NeZero m] {B : Fin m → Type*}
  [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma arock_block_diff_orth (S : PiLp 2 B → PiLp 2 B) (J : ℕ → Finset ℕ)
    (γ : ℝ) (x₀ : PiLp 2 B) {idx : ℕ → Ω → Fin m} [∀ i, CompleteSpace (B i)]
    (hind : iIndepFun idx μ) (hmeas : ∀ j, Measurable (idx j))
    (hmap : ∀ j, μ.map (idx j) = ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))) (k : ℕ) :
    let xHat := arockRead S J γ x₀ idx
    let D : ℕ → Ω → PiLp 2 B := fun j ω ↦
      PiLp.single 2 (idx j ω) (S (xHat j ω) (idx j ω)) - (m : ℝ)⁻¹ • S (xHat j ω)
    ∀ j' ∈ J k, ∀ j ∈ J k, j' < j → ∫ ω, ⟪D j' ω, D j ω⟫_ℝ ∂μ = 0 := by
  intro xHat D j' _ j _ hj'j
  let X : Ω → (Fin j → Fin m) := fun ω r ↦ idx r.1 ω
  let f : (Fin j → Fin m) → PiLp 2 B := fun p ↦
    let xHatj' := arockDetRead S J γ x₀ (padPrefix p) j'
    PiLp.single 2 (p ⟨j', hj'j⟩) (S xHatj' (p ⟨j', hj'j⟩)) - (m : ℝ)⁻¹ • S xHatj'
  let v : (Fin j → Fin m) → PiLp 2 B := fun p ↦ S (arockDetRead S J γ x₀ (padPrefix p) j)
  have hf_eq : ∀ ω, D j' ω = f (X ω) := fun ω ↦ by
    change PiLp.single 2 (idx j' ω) (S (xHat j' ω) (idx j' ω)) - (m : ℝ)⁻¹ • S (xHat j' ω) = _
    dsimp only [xHat]; rw [arockRead_eq_comp_prefix S J γ x₀ idx hj'j.le ω]
  have hv_eq : ∀ ω, S (xHat j ω) = v (X ω) := fun ω ↦ by
    dsimp only [xHat, v, X]
    rw [arockRead_eq_comp_prefix S J γ x₀ idx le_rfl ω]
  have hsub : ∀ ω, ⟪D j' ω, D j ω⟫_ℝ =
      ⟪f (X ω), PiLp.single 2 (idx j ω) (v (X ω) (idx j ω))⟫_ℝ -
        ⟪f (X ω), (m : ℝ)⁻¹ • v (X ω)⟫_ℝ := fun ω ↦ by
    rw [hf_eq ω]
    dsimp only [D]
    rw [hv_eq ω, inner_sub_right]
  simp_rw [hsub]
  have hint₁ := integrable_arock_prefix (μ := μ) hmeas (j + 1)
    (fun p ↦ let p' : Fin j → Fin m := fun r ↦ p ⟨r.1, Nat.lt_succ_of_lt r.2⟩
      ⟪f p', PiLp.single 2 (p ⟨j, Nat.lt_succ_self j⟩)
        (v p' (p ⟨j, Nat.lt_succ_self j⟩))⟫_ℝ) fun _ ↦ rfl
  have hint₂ := integrable_arock_prefix (μ := μ) hmeas j
    (fun p ↦ ⟪f p, (m : ℝ)⁻¹ • v p⟫_ℝ) fun _ ↦ rfl
  rw [integral_sub hint₁ hint₂, integral_inner_piLp_single_of_indepFun hind hmeas hmap j f v]
  simp_rw [real_inner_smul_right]
  rw [integral_const_mul, sub_self]

private lemma arock_block_diff_norm_sq_le (S : PiLp 2 B → PiLp 2 B) (J : ℕ → Finset ℕ)
    (γ : ℝ) (x₀ : PiLp 2 B) {idx : ℕ → Ω → Fin m} [∀ i, CompleteSpace (B i)]
    (hind : iIndepFun idx μ) (hmeas : ∀ j, Measurable (idx j))
    (hmap : ∀ j, μ.map (idx j) = ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))) (j : ℕ) :
    let xHat := arockRead S J γ x₀ idx
    ∫ ω, ‖PiLp.single 2 (idx j ω) (S (xHat j ω) (idx j ω)) - (m : ℝ)⁻¹ • S (xHat j ω)‖ ^ 2 ∂μ ≤
      (m : ℝ)⁻¹ * ∫ ω, ‖S (xHat j ω)‖ ^ 2 ∂μ := by
  intro xHat
  let X : Ω → (Fin j → Fin m) := fun ω r ↦ idx r.1 ω
  let v : (Fin j → Fin m) → PiLp 2 B := fun p ↦ S (arockDetRead S J γ x₀ (padPrefix p) j)
  have hv_eq : ∀ ω, S (xHat j ω) = v (X ω) := fun ω ↦ by
    dsimp only [xHat, v, X]
    rw [arockRead_eq_comp_prefix S J γ x₀ idx le_rfl ω]
  simp_rw [hv_eq]
  have hint₁ : Integrable (fun ω ↦
      ‖PiLp.single 2 (idx j ω) (v (X ω) (idx j ω))‖ ^ 2) μ :=
    integrable_arock_prefix (μ := μ) hmeas (j + 1)
      (fun p ↦ let p' : Fin j → Fin m := fun r ↦ p ⟨r.1, Nat.lt_succ_of_lt r.2⟩
        ‖PiLp.single 2 (p ⟨j, Nat.lt_succ_self j⟩) (v p' (p ⟨j, Nat.lt_succ_self j⟩))‖ ^ 2)
      fun _ ↦ rfl
  have hint₂ : Integrable (fun ω ↦
      2 * ⟪(m : ℝ)⁻¹ • v (X ω), PiLp.single 2 (idx j ω) (v (X ω) (idx j ω))⟫_ℝ) μ :=
    integrable_arock_prefix (μ := μ) hmeas (j + 1)
      (fun p ↦ let p' : Fin j → Fin m := fun r ↦ p ⟨r.1, Nat.lt_succ_of_lt r.2⟩
        2 * ⟪(m : ℝ)⁻¹ • v p',
          PiLp.single 2 (p ⟨j, Nat.lt_succ_self j⟩) (v p' (p ⟨j, Nat.lt_succ_self j⟩))⟫_ℝ)
      fun _ ↦ rfl
  have hint₃ : Integrable (fun ω ↦ ‖(m : ℝ)⁻¹ • v (X ω)‖ ^ 2) μ :=
    integrable_arock_prefix (μ := μ) hmeas j (fun p ↦ ‖(m : ℝ)⁻¹ • v p‖ ^ 2) fun _ ↦ rfl
  have hint₁₂ : Integrable (fun ω ↦ ‖PiLp.single 2 (idx j ω) (v (X ω) (idx j ω))‖ ^ 2 -
      2 * ⟪(m : ℝ)⁻¹ • v (X ω), PiLp.single 2 (idx j ω) (v (X ω) (idx j ω))⟫_ℝ) μ :=
    hint₁.sub hint₂
  have hsq_eq : ∀ ω, ‖PiLp.single 2 (idx j ω) (v (X ω) (idx j ω)) - (m : ℝ)⁻¹ • v (X ω)‖ ^ 2 =
      (‖PiLp.single 2 (idx j ω) (v (X ω) (idx j ω))‖ ^ 2 -
        2 * ⟪(m : ℝ)⁻¹ • v (X ω), PiLp.single 2 (idx j ω) (v (X ω) (idx j ω))⟫_ℝ) +
        ‖(m : ℝ)⁻¹ • v (X ω)‖ ^ 2 := fun ω ↦ by rw [norm_sub_sq_real, real_inner_comm]
  rw [integral_congr_ae (ae_of_all _ hsq_eq), integral_add hint₁₂ hint₃,
    integral_sub hint₁ hint₂, integral_const_mul,
    integral_norm_piLp_single_sq_of_indepFun hind hmeas hmap j v,
    integral_inner_piLp_single_of_indepFun hind hmeas hmap j (fun p ↦ (m : ℝ)⁻¹ • v p) v]
  have hinner_eq :
      ∫ ω, ⟪(m : ℝ)⁻¹ • v (X ω), v (X ω)⟫_ℝ ∂μ = (m : ℝ)⁻¹ * ∫ ω, ‖v (X ω)‖ ^ 2 ∂μ := by
    simp_rw [real_inner_smul_left, real_inner_self_eq_norm_sq, integral_const_mul]
  have hnorm_eq :
      ∫ ω, ‖(m : ℝ)⁻¹ • v (X ω)‖ ^ 2 ∂μ = ((m : ℝ)⁻¹) ^ 2 * ∫ ω, ‖v (X ω)‖ ^ 2 ∂μ := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
    simp_rw [norm_smul, Real.norm_of_nonneg hm_nn, mul_pow, integral_const_mul]
  rw [hinner_eq, hnorm_eq]
  have hW_nn : 0 ≤ ∫ ω, ‖v (X ω)‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  linarith [mul_nonneg (sq_nonneg ((m : ℝ)⁻¹)) hW_nn]

private lemma arock_H1_integral_le {τ : ℕ} (S : PiLp 2 B → PiLp 2 B) {J : ℕ → Finset ℕ}
    (hJ : IsARockDelaySet τ J) (γ : ℝ) (x₀ : PiLp 2 B) {idx : ℕ → Ω → Fin m}
    [∀ i, CompleteSpace (B i)] (hind : iIndepFun idx μ) (hmeas : ∀ j, Measurable (idx j))
    (hmap : ∀ j, μ.map (idx j) = ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))) (k : ℕ) :
    let xHat := arockRead S J γ x₀ idx
    let D : ℕ → Ω → PiLp 2 B := fun j ω ↦
      PiLp.single 2 (idx j ω) (S (xHat j ω) (idx j ω)) - (m : ℝ)⁻¹ • S (xHat j ω)
    ∫ ω, ‖∑ j ∈ J k, D j ω‖ ^ 2 ∂μ ≤ (m : ℝ)⁻¹ * ∑ j ∈ J k, ∫ ω, ‖S (xHat j ω)‖ ^ 2 ∂μ := by
  intro xHat D
  have hcross : ∀ i ∈ J k, ∀ j ∈ J k, Integrable (fun ω ↦ ⟪D i ω, D j ω⟫_ℝ) μ := by
    intro i hi j hj
    have hik : i < k := (hJ k i hi).2
    have hjk : j < k := (hJ k j hj).2
    refine integrable_arock_prefix hmeas k
      (fun p ↦
        let xHi := arockDetRead S J γ x₀ (padPrefix p) i
        let xHj := arockDetRead S J γ x₀ (padPrefix p) j
        ⟪PiLp.single 2 (p ⟨i, hik⟩) (S xHi (p ⟨i, hik⟩)) - (m : ℝ)⁻¹ • S xHi,
          PiLp.single 2 (p ⟨j, hjk⟩) (S xHj (p ⟨j, hjk⟩)) - (m : ℝ)⁻¹ • S xHj⟫_ℝ)
      fun ω ↦ ?_
    have hi_eq : D i ω =
        let xHi := arockDetRead S J γ x₀ (padPrefix (fun r : Fin k ↦ idx r.1 ω)) i
        PiLp.single 2 (idx i ω) (S xHi (idx i ω)) - (m : ℝ)⁻¹ • S xHi := by
      dsimp only [D, xHat]
      rw [arockRead_eq_comp_prefix S J γ x₀ idx hik.le ω]
    have hj_eq : D j ω =
        let xHj := arockDetRead S J γ x₀ (padPrefix (fun r : Fin k ↦ idx r.1 ω)) j
        PiLp.single 2 (idx j ω) (S xHj (idx j ω)) - (m : ℝ)⁻¹ • S xHj := by
      dsimp only [D, xHat]
      rw [arockRead_eq_comp_prefix S J γ x₀ idx hjk.le ω]
    rw [hi_eq, hj_eq]
  have horth_lt := arock_block_diff_orth S J γ x₀ hind hmeas hmap k
  have horth : Set.Pairwise (J k : Set ℕ) fun i j ↦ ∫ ω, ⟪D i ω, D j ω⟫_ℝ ∂μ = 0 := by
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact horth_lt i hi j hj hlt
    · simp_rw [real_inner_comm (D j _)]
      exact horth_lt j hj i hi hgt
  rw [TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero hcross horth, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ arock_block_diff_norm_sq_le S J γ x₀ hind hmeas hmap j

private lemma arock_H2_integral_le {τ : ℕ} (S : PiLp 2 B → PiLp 2 B) {J : ℕ → Finset ℕ}
    (hJ : IsARockDelaySet τ J) (γ : ℝ) (x₀ : PiLp 2 B) {idx : ℕ → Ω → Fin m}
    (hmeas : ∀ j, Measurable (idx j)) (k : ℕ) :
    let xHat := arockRead S J γ x₀ idx
    let H2 : Ω → PiLp 2 B := fun ω ↦ (m : ℝ)⁻¹ • ∑ j ∈ J k, S (xHat j ω)
    ∫ ω, ‖H2 ω‖ ^ 2 ∂μ ≤ ((τ : ℝ) / (m : ℝ) ^ 2) * ∑ j ∈ J k, ∫ ω, ‖S (xHat j ω)‖ ^ 2 ∂μ := by
  intro xHat H2
  have hH2_pw : ∀ ω,
      ‖H2 ω‖ ^ 2 ≤ ((τ : ℝ) / (m : ℝ) ^ 2) * ∑ j ∈ J k, ‖S (xHat j ω)‖ ^ 2 := fun ω ↦ by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
    have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (J k) (fun j ↦ S (xHat j ω))
    have hcard : ((J k).card : ℝ) ≤ (τ : ℝ) := by exact_mod_cast card_le_of_isARockDelaySet hJ k
    have hbound := hcs.trans
      (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    calc ‖H2 ω‖ ^ 2 = ((m : ℝ)⁻¹) ^ 2 * ‖∑ j ∈ J k, S (xHat j ω)‖ ^ 2 := by
          dsimp only [H2]; rw [norm_smul, Real.norm_of_nonneg hm_nn, mul_pow]
      _ ≤ ((m : ℝ)⁻¹) ^ 2 * ((τ : ℝ) * ∑ j ∈ J k, ‖S (xHat j ω)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
      _ = ((τ : ℝ) / (m : ℝ) ^ 2) * ∑ j ∈ J k, ‖S (xHat j ω)‖ ^ 2 := by ring
  have hint_H2 : Integrable (fun ω ↦ ‖H2 ω‖ ^ 2) μ := by
    refine integrable_arock_prefix hmeas k
      (fun p ↦ ‖(m : ℝ)⁻¹ • ∑ j ∈ (J k).attach, S (arockDetRead S J γ x₀ (padPrefix p) j.1)‖ ^ 2)
      fun ω ↦ ?_
    have hs : ∑ j ∈ (J k).attach, S (xHat j.1 ω) =
        ∑ j ∈ (J k).attach,
          S (arockDetRead S J γ x₀ (padPrefix (fun r : Fin k ↦ idx r.1 ω)) j.1) :=
      Finset.sum_congr rfl fun j _ ↦
        congrArg S (arockRead_eq_comp_prefix S J γ x₀ idx (hJ k j.1 j.2).2.le ω)
    change ‖(m : ℝ)⁻¹ • ∑ j ∈ J k, S (xHat j ω)‖ ^ 2 = _
    rw [← Finset.sum_attach (J k), hs]
  have hint_S_j : ∀ j ∈ J k, Integrable (fun ω ↦ ‖S (xHat j ω)‖ ^ 2) μ := fun j hj ↦
    integrable_arockRead_op_norm_sq S J γ x₀ hmeas (hJ k j hj).2.le
  calc ∫ ω, ‖H2 ω‖ ^ 2 ∂μ
      ≤ ∫ ω, ((τ : ℝ) / (m : ℝ) ^ 2) * ∑ j ∈ J k, ‖S (xHat j ω)‖ ^ 2 ∂μ :=
        integral_mono hint_H2 ((integrable_finsetSum (J k) hint_S_j).const_mul _) hH2_pw
    _ = ((τ : ℝ) / (m : ℝ) ^ 2) * ∑ j ∈ J k, ∫ ω, ‖S (xHat j ω)‖ ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finsetSum (J k) hint_S_j]

private lemma arock_sqrt_comb_ident {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    (1 + Real.sqrt (τ / m)) * m⁻¹ + (1 + 1 / Real.sqrt (τ / m)) * (τ / m ^ 2) =
      (Real.sqrt m + Real.sqrt τ) ^ 2 / m ^ 2 := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  have hsτ : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  rw [Real.sqrt_div hτ.le]
  field_simp
  calc Real.sqrt τ * (Real.sqrt m + Real.sqrt τ) * m +
        Real.sqrt m * (Real.sqrt τ + Real.sqrt m) * τ
      = Real.sqrt τ * Real.sqrt m * (m + τ) + Real.sqrt τ ^ 2 * m + Real.sqrt m ^ 2 * τ := by ring
    _ = Real.sqrt τ * Real.sqrt m * (Real.sqrt m ^ 2 + Real.sqrt τ ^ 2) +
          Real.sqrt τ ^ 2 * Real.sqrt m ^ 2 + Real.sqrt m ^ 2 * Real.sqrt τ ^ 2 := by
        rw [Real.sq_sqrt hm.le, Real.sq_sqrt hτ.le]
    _ = Real.sqrt τ * Real.sqrt m * (Real.sqrt m + Real.sqrt τ) ^ 2 := by ring

private lemma arock_inner_eta_coefs {m τ γ : ℝ} (hm : 0 < m) (hτ : 0 < τ) (hγ : 0 < γ) :
    let η : ℝ := m / (γ * Real.sqrt τ * (Real.sqrt m + Real.sqrt τ))
    (η / 2) * (γ ^ 2 * (Real.sqrt m + Real.sqrt τ) ^ 2 / m ^ 2) =
        (γ / 2) * (τ / m + Real.sqrt (τ / m)) * (1 / τ) ∧
      1 / (2 * η) = (γ / 2) * (τ / m + Real.sqrt (τ / m)) := by
  intro η
  have hm_ne : m ≠ 0 := hm.ne'
  have hτ_ne : τ ≠ 0 := hτ.ne'
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  have hsτ : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  have hsum_ne : Real.sqrt m + Real.sqrt τ ≠ 0 := by positivity
  have hsqrt_prod :
      Real.sqrt τ * Real.sqrt m * (Real.sqrt m + Real.sqrt τ) =
        Real.sqrt m * τ + m * Real.sqrt τ := by
    calc Real.sqrt τ * Real.sqrt m * (Real.sqrt m + Real.sqrt τ)
        = Real.sqrt m * (Real.sqrt τ * Real.sqrt τ) +
            (Real.sqrt m * Real.sqrt m) * Real.sqrt τ := by ring
      _ = Real.sqrt m * τ + m * Real.sqrt τ := by
          rw [Real.mul_self_sqrt hm.le, Real.mul_self_sqrt hτ.le]
  rw [Real.sqrt_div hτ.le]
  dsimp only [η]
  constructor
  · field_simp
    calc Real.sqrt m * (Real.sqrt m + Real.sqrt τ) * τ
        = Real.sqrt m * Real.sqrt m * τ + Real.sqrt m * (Real.sqrt τ * τ) := by ring
      _ = m * τ + Real.sqrt m * (Real.sqrt τ * τ) := by rw [Real.mul_self_sqrt hm.le]
      _ = Real.sqrt τ * (Real.sqrt m * τ + m * Real.sqrt τ) := by
          calc m * τ + Real.sqrt m * (Real.sqrt τ * τ)
              = Real.sqrt m * (Real.sqrt τ * τ) + m * (Real.sqrt τ * Real.sqrt τ) := by
                  rw [Real.mul_self_sqrt hτ.le]; ring
            _ = Real.sqrt τ * (Real.sqrt m * τ + m * Real.sqrt τ) := by ring
  · field_simp
    exact hsqrt_prod

/-- Expected squared read-error bound for ARock: under bounded delays `IsARockDelaySet τ J`,
mutually independent uniformly distributed block indices `idx`, and any operator `S`,
`𝔼[‖x k - xHat k‖ ^ 2] ≤ γ ^ 2 * (√m + √τ) ^ 2 / m ^ 2 * ∑ l ∈ Ico (k - τ) k, 𝔼[‖S (xHat l)‖ ^ 2]`.
-/
theorem arock_read_error_le {τ : ℕ} (S : PiLp 2 B → PiLp 2 B) {J : ℕ → Finset ℕ}
    (hJ : IsARockDelaySet τ J) (γ : ℝ) (x₀ : PiLp 2 B) {idx : ℕ → Ω → Fin m}
    [∀ i, CompleteSpace (B i)] (hind : iIndepFun idx μ) (hmeas : ∀ j, Measurable (idx j))
    (hmap : ∀ j, μ.map (idx j) = ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))) (k : ℕ) :
    ∫ ω, ‖arockIter S J γ x₀ idx k ω - arockRead S J γ x₀ idx k ω‖ ^ 2 ∂μ ≤
      γ ^ 2 * (Real.sqrt m + Real.sqrt τ) ^ 2 / (m : ℝ) ^ 2 *
        ∑ l ∈ Finset.Ico (k - τ) k, ∫ ω, ‖S (arockRead S J γ x₀ idx l ω)‖ ^ 2 ∂μ := by
  let x := arockIter S J γ x₀ idx
  let xHat := arockRead S J γ x₀ idx
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp only [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, mul_zero]
    have h0 : ∀ ω, x k ω - xHat k ω = 0 := fun ω ↦
      sub_eq_zero.mpr (arockRead_eq_arockIter_of_zero_delay S hJ γ x₀ idx k ω).symm
    change ∫ ω, ‖x k ω - xHat k ω‖ ^ 2 ∂μ ≤ 0
    simp_rw [h0, norm_zero, zero_pow two_ne_zero, integral_zero]
    exact le_rfl
  · have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hτ)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
    let η : ℝ := Real.sqrt ((τ : ℝ) / m)
    have hη_pos : 0 < η := Real.sqrt_pos.mpr (div_pos hτ_pos hm_pos)
    let D : ℕ → Ω → PiLp 2 B := fun j ω ↦
      PiLp.single 2 (idx j ω) (S (xHat j ω) (idx j ω)) - (m : ℝ)⁻¹ • S (xHat j ω)
    let H1 : Ω → PiLp 2 B := fun ω ↦ ∑ j ∈ J k, D j ω
    let H2 : Ω → PiLp 2 B := fun ω ↦ (m : ℝ)⁻¹ • ∑ j ∈ J k, S (xHat j ω)
    have hsplit : ∀ ω,
        ∑ j ∈ J k, PiLp.single 2 (idx j ω) (S (xHat j ω) (idx j ω)) = H1 ω + H2 ω := fun ω ↦ by
      simp only [H1, H2, D, Finset.sum_sub_distrib, ← Finset.smul_sum, sub_add_cancel]
    have hdiff_norm : ∀ ω, ‖x k ω - xHat k ω‖ ^ 2 = γ ^ 2 * ‖H1 ω + H2 ω‖ ^ 2 := fun ω ↦ by
      rw [arockIter_sub_arockRead_eq S hJ γ x₀ idx k ω, ← hsplit ω, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
    have hint_lhs : Integrable (fun ω ↦ ‖H1 ω + H2 ω‖ ^ 2) μ := by
      refine integrable_arock_prefix hmeas k
        (fun p ↦ ‖∑ j ∈ (J k).attach,
          let hjk : j.1 < k := (hJ k j.1 j.2).2
          PiLp.single 2 (p ⟨j.1, hjk⟩)
            (S (arockDetRead S J γ x₀ (padPrefix p) j.1) (p ⟨j.1, hjk⟩))‖ ^ 2) fun ω ↦ ?_
      have hs : ∑ j ∈ (J k).attach, PiLp.single 2 (idx j.1 ω) (S (xHat j.1 ω) (idx j.1 ω)) =
          ∑ j ∈ (J k).attach, PiLp.single 2 (idx j.1 ω)
              (S (arockDetRead S J γ x₀ (padPrefix fun r : Fin k ↦ idx r.1 ω) j.1)
                (idx j.1 ω)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [xHat]
          rw [arockRead_eq_comp_prefix S J γ x₀ idx (hJ k j.1 j.2).2.le ω]
      rw [← hsplit ω, ← Finset.sum_attach (J k), hs]
    have hint_H1 : Integrable (fun ω ↦ ‖H1 ω‖ ^ 2) μ := by
      refine integrable_arock_prefix hmeas k
        (fun p ↦ ‖∑ j ∈ (J k).attach,
          let hjk : j.1 < k := (hJ k j.1 j.2).2
          let xHj := arockDetRead S J γ x₀ (padPrefix p) j.1
          PiLp.single 2 (p ⟨j.1, hjk⟩) (S xHj (p ⟨j.1, hjk⟩)) - (m : ℝ)⁻¹ • S xHj‖ ^ 2) fun ω ↦ ?_
      have hs : ∑ j ∈ (J k).attach, D j.1 ω =
          ∑ j ∈ (J k).attach,
            let xHj := arockDetRead S J γ x₀ (padPrefix fun r : Fin k ↦ idx r.1 ω) j.1
            PiLp.single 2 (idx j.1 ω) (S xHj (idx j.1 ω)) - (m : ℝ)⁻¹ • S xHj :=
        Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [D, xHat]
          rw [arockRead_eq_comp_prefix S J γ x₀ idx (hJ k j.1 j.2).2.le ω]
      change ‖∑ j ∈ J k, D j ω‖ ^ 2 = _
      rw [← Finset.sum_attach (J k), hs]
    have hint_H2 : Integrable (fun ω ↦ ‖H2 ω‖ ^ 2) μ := by
      refine integrable_arock_prefix hmeas k
        (fun p ↦ ‖(m : ℝ)⁻¹ • ∑ j ∈ (J k).attach,
          S (arockDetRead S J γ x₀ (padPrefix p) j.1)‖ ^ 2) fun ω ↦ ?_
      have hs : ∑ j ∈ (J k).attach, S (xHat j.1 ω) =
          ∑ j ∈ (J k).attach,
            S (arockDetRead S J γ x₀ (padPrefix fun r : Fin k ↦ idx r.1 ω) j.1) :=
        Finset.sum_congr rfl fun j _ ↦
          congrArg S (arockRead_eq_comp_prefix S J γ x₀ idx (hJ k j.1 j.2).2.le ω)
      change ‖(m : ℝ)⁻¹ • ∑ j ∈ J k, S (xHat j ω)‖ ^ 2 = _
      rw [← Finset.sum_attach (J k), hs]
    have hH12_int : ∫ ω, ‖H1 ω + H2 ω‖ ^ 2 ∂μ ≤
        (1 + η) * (∫ ω, ‖H1 ω‖ ^ 2 ∂μ) + (1 + 1 / η) * (∫ ω, ‖H2 ω‖ ^ 2 ∂μ) := by
      have hm := integral_mono hint_lhs ((hint_H1.const_mul (1 + η)).add
        (hint_H2.const_mul (1 + 1 / η))) fun ω ↦ norm_add_sq_le_young (H1 ω) (H2 ω) hη_pos
      have hr : (fun ω ↦ (1 + η) * ‖H1 ω‖ ^ 2 + (1 + 1 / η) * ‖H2 ω‖ ^ 2) =
          (fun ω ↦ (1 + η) * ‖H1 ω‖ ^ 2) + (fun ω ↦ (1 + 1 / η) * ‖H2 ω‖ ^ 2) := rfl
      rw [← hr, integral_add (hint_H1.const_mul _) (hint_H2.const_mul _),
        integral_const_mul, integral_const_mul] at hm
      exact hm
    have hsum_le_Ico : ∑ j ∈ J k, ∫ ω, ‖S (xHat j ω)‖ ^ 2 ∂μ ≤
        ∑ l ∈ Finset.Ico (k - τ) k, ∫ ω, ‖S (xHat l ω)‖ ^ 2 ∂μ :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_Ico_of_isARockDelaySet hJ k)
        fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hcomb : ∫ ω, ‖H1 ω + H2 ω‖ ^ 2 ∂μ ≤
        (Real.sqrt m + Real.sqrt τ) ^ 2 / (m : ℝ) ^ 2 *
          ∑ l ∈ Finset.Ico (k - τ) k, ∫ ω, ‖S (xHat l ω)‖ ^ 2 ∂μ := by
      have h1 := mul_le_mul_of_nonneg_left
        (arock_H1_integral_le S hJ γ x₀ hind hmeas hmap k) (by positivity : 0 ≤ 1 + η)
      have h2 := mul_le_mul_of_nonneg_left
        (arock_H2_integral_le (μ := μ) S hJ γ x₀ hmeas k) (by positivity : 0 ≤ 1 + 1 / η)
      calc ∫ ω, ‖H1 ω + H2 ω‖ ^ 2 ∂μ
          ≤ (1 + η) * ((m : ℝ)⁻¹ * ∑ j ∈ J k, ∫ ω, ‖S (xHat j ω)‖ ^ 2 ∂μ) +
              (1 + 1 / η) * (((τ : ℝ) / (m : ℝ) ^ 2) *
                ∑ j ∈ J k, ∫ ω, ‖S (xHat j ω)‖ ^ 2 ∂μ) := hH12_int.trans (add_le_add h1 h2)
        _ = (Real.sqrt m + Real.sqrt τ) ^ 2 / (m : ℝ) ^ 2 *
              ∑ j ∈ J k, ∫ ω, ‖S (xHat j ω)‖ ^ 2 ∂μ := by
            rw [← arock_sqrt_comb_ident hm_pos hτ_pos]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_le_Ico (by positivity)
    calc ∫ ω, ‖x k ω - xHat k ω‖ ^ 2 ∂μ
        = γ ^ 2 * ∫ ω, ‖H1 ω + H2 ω‖ ^ 2 ∂μ := by simp_rw [hdiff_norm, integral_const_mul]
      _ ≤ γ ^ 2 * ((Real.sqrt m + Real.sqrt τ) ^ 2 / (m : ℝ) ^ 2 *
            ∑ l ∈ Finset.Ico (k - τ) k, ∫ ω, ‖S (xHat l ω)‖ ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left hcomb (sq_nonneg γ)
      _ = _ := by ring

/-- Expected read cross-term bound for ARock: for positive delay bound `0 < τ`, step size `0 < γ`,
bounded delays `IsARockDelaySet τ J`, and mutually independent uniformly distributed block choices
`idx`, `𝔼[⟪xHat k - x k, S (xHat k)⟫]` is at most
`(γ / 2) * (τ / m + √(τ / m)) * ((1 / τ) * ∑ l ∈ Ico (k - τ) k, 𝔼[‖S (xHat l)‖ ^ 2]`
`+ 𝔼[‖S (xHat k)‖ ^ 2])`. -/
theorem arock_read_inner_le {τ : ℕ} (hτ_pos : 0 < τ) (S : PiLp 2 B → PiLp 2 B)
    {J : ℕ → Finset ℕ} (hJ : IsARockDelaySet τ J) {γ : ℝ} (hγ : 0 < γ) (x₀ : PiLp 2 B)
    {idx : ℕ → Ω → Fin m} [∀ i, CompleteSpace (B i)] (hind : iIndepFun idx μ)
    (hmeas : ∀ j, Measurable (idx j))
    (hmap : ∀ j, μ.map (idx j) = ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))) (k : ℕ) :
    ∫ ω, ⟪arockRead S J γ x₀ idx k ω - arockIter S J γ x₀ idx k ω,
        S (arockRead S J γ x₀ idx k ω)⟫_ℝ ∂μ ≤
      (γ / 2) * ((τ : ℝ) / m + Real.sqrt ((τ : ℝ) / m)) *
        ((1 / (τ : ℝ)) *
          (∑ l ∈ Finset.Ico (k - τ) k, ∫ ω, ‖S (arockRead S J γ x₀ idx l ω)‖ ^ 2 ∂μ) +
          ∫ ω, ‖S (arockRead S J γ x₀ idx k ω)‖ ^ 2 ∂μ) := by
  let x := arockIter S J γ x₀ idx
  let xHat := arockRead S J γ x₀ idx
  have hτ_real : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  let η : ℝ := (m : ℝ) / (γ * Real.sqrt τ * (Real.sqrt m + Real.sqrt τ))
  have hη_pos : 0 < η := by
    have hsm := Real.sqrt_pos.mpr hm_pos
    have hsτ := Real.sqrt_pos.mpr hτ_real
    positivity
  have hint_lhs : Integrable (fun ω ↦ ⟪xHat k ω - x k ω, S (xHat k ω)⟫_ℝ) μ :=
    integrable_arock_prefix hmeas k
      (fun p ↦ ⟪arockDetRead S J γ x₀ (padPrefix p) k - arockDet S J γ x₀ (padPrefix p) k,
        S (arockDetRead S J γ x₀ (padPrefix p) k)⟫_ℝ)
      fun ω ↦ by
        dsimp only [xHat, x]
        rw [arockRead_eq_comp_prefix S J γ x₀ idx le_rfl ω,
          arockIter_eq_comp_prefix S J γ x₀ idx le_rfl ω]
  have hint_diff : Integrable (fun ω ↦ ‖x k ω - xHat k ω‖ ^ 2) μ :=
    integrable_arock_prefix hmeas k
      (fun p ↦ ‖arockDet S J γ x₀ (padPrefix p) k - arockDetRead S J γ x₀ (padPrefix p) k‖ ^ 2)
      fun ω ↦ by
        dsimp only [xHat, x]
        rw [arockRead_eq_comp_prefix S J γ x₀ idx le_rfl ω,
          arockIter_eq_comp_prefix S J γ x₀ idx le_rfl ω]
  have hint_S : Integrable (fun ω ↦ ‖S (xHat k ω)‖ ^ 2) μ :=
    integrable_arockRead_op_norm_sq S J γ x₀ hmeas le_rfl
  have hbound := integral_mono hint_lhs ((hint_diff.const_mul (η / 2)).add
    (hint_S.const_mul (1 / (2 * η)))) fun ω ↦ by
    have hy := inner_le_young (xHat k ω - x k ω) (S (xHat k ω)) hη_pos
    rw [norm_sub_rev] at hy
    change _ ≤ (η / 2) * ‖x k ω - xHat k ω‖ ^ 2 + (1 / (2 * η)) * ‖S (xHat k ω)‖ ^ 2
    linarith [show η * ‖x k ω - xHat k ω‖ ^ 2 / 2 = (η / 2) * ‖x k ω - xHat k ω‖ ^ 2 by ring,
      show ‖S (xHat k ω)‖ ^ 2 / (2 * η) = (1 / (2 * η)) * ‖S (xHat k ω)‖ ^ 2 by ring]
  have hr : (fun ω ↦ (η / 2) * ‖x k ω - xHat k ω‖ ^ 2 + (1 / (2 * η)) * ‖S (xHat k ω)‖ ^ 2) =
      (fun ω ↦ (η / 2) * ‖x k ω - xHat k ω‖ ^ 2) + (fun ω ↦ (1 / (2 * η)) * ‖S (xHat k ω)‖ ^ 2) :=
    rfl
  rw [← hr, integral_add (hint_diff.const_mul _) (hint_S.const_mul _), integral_const_mul,
    integral_const_mul] at hbound
  obtain ⟨hcoef1, hcoef2⟩ := arock_inner_eta_coefs hm_pos hτ_real hγ
  have hmul1 := mul_le_mul_of_nonneg_left
    (arock_read_error_le S hJ γ x₀ hind hmeas hmap k) (by positivity : 0 ≤ η / 2)
  calc ∫ ω, ⟪xHat k ω - x k ω, S (xHat k ω)⟫_ℝ ∂μ
      ≤ (η / 2) * ∫ ω, ‖x k ω - xHat k ω‖ ^ 2 ∂μ +
          (1 / (2 * η)) * ∫ ω, ‖S (xHat k ω)‖ ^ 2 ∂μ := hbound
    _ ≤ (η / 2) * (γ ^ 2 * (Real.sqrt m + Real.sqrt τ) ^ 2 / (m : ℝ) ^ 2 *
            ∑ l ∈ Finset.Ico (k - τ) k, ∫ ω, ‖S (xHat l ω)‖ ^ 2 ∂μ) +
          (1 / (2 * η)) * ∫ ω, ‖S (xHat k ω)‖ ^ 2 ∂μ := by linarith
    _ = _ := by rw [← mul_assoc, hcoef1, hcoef2]; ring

end ARockReadErrorBounds

end Papers.arxiv_2109_04522
