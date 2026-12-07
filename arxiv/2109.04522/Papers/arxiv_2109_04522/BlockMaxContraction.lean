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

public import PaperLib.LinearAlgebra.Matrix.SmallGain
public import Papers.arxiv_2109_04522.Sequences

/-!
# Asynchronous Iterations for Block-Maximum Norm Pseudo-Contractions

This module formalizes convergence and explicit convergence-rate guarantees for totally and
partially asynchronous block iterations of pseudo-contractive mappings with respect to the weighted
block-maximum norm on arbitrary finite products of normed spaces.

## Main declarations

* `Papers.arxiv_2109_04522.blockMaxNorm`, `Papers.arxiv_2109_04522.blockMaxNorm_def`,
  `Papers.arxiv_2109_04522.mul_norm_le_blockMaxNorm`,
  `Papers.arxiv_2109_04522.blockMaxNorm_le_iff`,
  `Papers.arxiv_2109_04522.blockMaxNorm_eq_zero_iff`,
  `Papers.arxiv_2109_04522.tendsto_of_tendsto_blockMaxNorm`,
  `Papers.arxiv_2109_04522.blockMaxNorm_eq_weightedBlockMaxNorm_inv`: weighted block-maximum norm
  and its bridge to `Matrix.weightedBlockMaxNorm`.
* `Papers.arxiv_2109_04522.IsBlockMaxPseudoContraction`,
  `Papers.arxiv_2109_04522.fixedPoint_unique_of_blockMaxPseudoContraction`,
  `Papers.arxiv_2109_04522.synchronous_blockMax_rate`: pseudo-contractive mappings, fixed-point
  uniqueness, and synchronous linear convergence.
* `Papers.arxiv_2109_04522.IsAsyncBlockIter`, `Papers.arxiv_2109_04522.asyncBlockIter`,
  `Papers.arxiv_2109_04522.lastUpdateTime`, `Papers.arxiv_2109_04522.maxAge`,
  `Papers.arxiv_2109_04522.IsTotallyAsync`, `Papers.arxiv_2109_04522.IsPartiallyAsync`:
  asynchronous block iteration model, most recent update time, maximum information age, and total
  versus partial asynchronism assumptions.
* `Papers.arxiv_2109_04522.asyncBlockIter_succ_eq_lastUpdateTime`,
  `Papers.arxiv_2109_04522.blockMaxNorm_succ_le_delayedMax`: one-step delayed-maximum Lyapunov
  recurrence for asynchronous block iterations.
* `Papers.arxiv_2109_04522.tendsto_blockMaxNorm_zero_of_totallyAsync`,
  `Papers.arxiv_2109_04522.tendsto_fixedPoint_of_totallyAsync`: asymptotic convergence to the
  unique fixed point under total asynchronism.
* `Papers.arxiv_2109_04522.blockMaxNorm_le_rpow_of_partiallyAsync`,
  `Papers.arxiv_2109_04522.partiallyAsync_iteration_complexity`: geometric convergence rate and
  iteration complexity under partial asynchronism.
* `Papers.arxiv_2109_04522.blockMaxNorm_le_rate_of_async`,
  `Papers.arxiv_2109_04522.tendsto_fixedPoint_of_rate_async`,
  `Papers.arxiv_2109_04522.partiallyAsync_rate_satisfies_conditions`: general
  comparison-function rate bounds for intermediate asynchronous schedules.
* `Papers.arxiv_2109_04522.blockMaxNorm_le_poly_of_linear_commDelay`: polynomial convergence
  rate under unbounded linearly growing communication delays.
* `Papers.arxiv_2109_04522.blockMaxContraction_nonvacuity_witness`: concrete `Fin 2 → ℝ`
  non-vacuity instantiation covering both partially asynchronous (`B = 1, D = 1`) and linearly
  growing (`s i j k = k / 2`) schedules.

## Source correspondence

Formalizes Subsection 4.4 (``) and Appendix F
(``–``)
of arXiv:2109.04522v2:

* Definition 4.23 (`‖·‖_{b,∞}^w` and pseudo-contractions): `blockMaxNorm`,
  `IsBlockMaxPseudoContraction`, `fixedPoint_unique_of_blockMaxPseudoContraction`,
  `synchronous_blockMax_rate`.
* Eq. `` and ``:
  `IsAsyncBlockIter`, `asyncBlockIter`, `lastUpdateTime`, `maxAge`.
* Assumption 4.24 (``): `IsTotallyAsync`.
* Assumption 4.25 (``): `IsPartiallyAsync`.
* Lemma 4.26 (`` and
  ``): `asyncBlockIter_succ_eq_lastUpdateTime`,
  `blockMaxNorm_succ_le_delayedMax` (omitting the superfluous `w > 0` hypothesis in the
  single-step bound).
* Theorem 4.27 (``):
  `tendsto_blockMaxNorm_zero_of_totallyAsync`, `tendsto_fixedPoint_of_totallyAsync`.
* Theorem 4.28 (`` and iteration complexity):
  `blockMaxNorm_le_rpow_of_partiallyAsync`, `partiallyAsync_iteration_complexity`.
* Theorem 4.29 (``): `blockMaxNorm_le_rate_of_async`,
  `tendsto_fixedPoint_of_rate_async`, `partiallyAsync_rate_satisfies_conditions`.
* Example (``): `blockMaxNorm_le_poly_of_linear_commDelay`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_04522

/-! ### Block-maximum norm -/

section BlockMaxNorm

variable {m : ℕ} [NeZero m] {E : Fin m → Type*} [∀ i, SeminormedAddCommGroup (E i)]

/-- Weighted block-maximum norm `‖x‖_{b,∞}^w = max_i w_i * ‖x_i‖` on a finite product of
seminormed spaces. -/
noncomputable def blockMaxNorm (w : Fin m → ℝ) (x : ∀ i, E i) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ w i * ‖x i‖)

/-- Definitional expansion of `blockMaxNorm`. -/
theorem blockMaxNorm_def (w : Fin m → ℝ) (x : ∀ i, E i) :
    blockMaxNorm w x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ w i * ‖x i‖) := rfl

/-- Each weighted block norm `w i * ‖x i‖` is bounded above by `blockMaxNorm w x`. -/
theorem mul_norm_le_blockMaxNorm (w : Fin m → ℝ) (x : ∀ i, E i) (i : Fin m) :
    w i * ‖x i‖ ≤ blockMaxNorm w x :=
  Finset.le_sup' (fun j ↦ w j * ‖x j‖) (Finset.mem_univ i)

/-- Upper-bound characterization for `blockMaxNorm`: `blockMaxNorm w x ≤ r` iff every weighted
block norm satisfies `w i * ‖x i‖ ≤ r`. -/
theorem blockMaxNorm_le_iff (w : Fin m → ℝ) (x : ∀ i, E i) (r : ℝ) :
    blockMaxNorm w x ≤ r ↔ ∀ i, w i * ‖x i‖ ≤ r := by
  rw [blockMaxNorm_def, Finset.sup'_le_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- Nonnegativity of `blockMaxNorm` when all block weights are nonnegative. -/
theorem blockMaxNorm_nonneg {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (x : ∀ i, E i) :
    0 ≤ blockMaxNorm w x := by
  have hi₀ : (0 : Fin m) ∈ Finset.univ := Finset.mem_univ 0
  exact le_trans (mul_nonneg (hw 0) (norm_nonneg _))
    (Finset.le_sup' (fun i ↦ w i * ‖x i‖) hi₀)

@[simp]
theorem blockMaxNorm_zero (w : Fin m → ℝ) : blockMaxNorm w (0 : ∀ i, E i) = 0 := by
  simp [blockMaxNorm_def]

@[simp]
theorem blockMaxNorm_neg (w : Fin m → ℝ) (x : ∀ i, E i) :
    blockMaxNorm w (-x) = blockMaxNorm w x := by
  simp [blockMaxNorm_def]

/-- Symmetry of the block-maximum distance `blockMaxNorm w (x - y)`. -/
theorem blockMaxNorm_sub_rev (w : Fin m → ℝ) (x y : ∀ i, E i) :
    blockMaxNorm w (x - y) = blockMaxNorm w (y - x) := by
  simp [blockMaxNorm_def, norm_sub_rev]

/-- Bridge between `blockMaxNorm` and `Matrix.weightedBlockMaxNorm` with reciprocal weights:
`blockMaxNorm w x = Matrix.weightedBlockMaxNorm (fun i ↦ (w i)⁻¹) x`. -/
theorem blockMaxNorm_eq_weightedBlockMaxNorm_inv (w : Fin m → ℝ) (x : ∀ i, E i) :
    blockMaxNorm w x = Matrix.weightedBlockMaxNorm (fun i ↦ (w i)⁻¹) x := by
  rw [blockMaxNorm_def, Matrix.weightedBlockMaxNorm_def]
  congr 1
  ext i
  rw [div_inv_eq_mul, mul_comm]

end BlockMaxNorm

section BlockMaxNormDefinite

variable {m : ℕ} [NeZero m] {E : Fin m → Type*} [∀ i, NormedAddCommGroup (E i)]

/-- Definiteness of `blockMaxNorm` on finite products of normed spaces with strictly positive
weights `w > 0`. -/
theorem blockMaxNorm_eq_zero_iff {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) (x : ∀ i, E i) :
    blockMaxNorm w x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    ext i
    have hle := mul_norm_le_blockMaxNorm w x i
    rw [h0] at hle
    have hnn : 0 ≤ w i * ‖x i‖ := mul_nonneg (hw i).le (norm_nonneg _)
    have hmul : w i * ‖x i‖ = 0 := le_antisymm hle hnn
    rcases mul_eq_zero.mp hmul with hwi | hxi
    · linarith [hw i]
    · exact norm_eq_zero.mp hxi
  · rintro rfl
    exact blockMaxNorm_zero w

/-- Convergence to `0` in `blockMaxNorm` with positive weights implies convergence in the product
topology on `∀ i, E i`. -/
theorem tendsto_of_tendsto_blockMaxNorm {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {x : ℕ → ∀ i, E i} {xStar : ∀ i, E i}
    (hx : Filter.Tendsto (fun k ↦ blockMaxNorm w (x k - xStar)) Filter.atTop (nhds 0)) :
    Filter.Tendsto x Filter.atTop (nhds xStar) := by
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ k, ‖x k i - xStar i‖ ≤ (w i)⁻¹ * blockMaxNorm w (x k - xStar) := by
    intro k
    have hmul := mul_norm_le_blockMaxNorm w (x k - xStar) i
    calc ‖x k i - xStar i‖
        = (w i)⁻¹ * (w i * ‖(x k - xStar) i‖) := by
            rw [Pi.sub_apply, inv_mul_cancel_left₀ (hw i).ne']
      _ ≤ (w i)⁻¹ * blockMaxNorm w (x k - xStar) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (hw i).le)
  have htop : Filter.Tendsto (fun k ↦ (w i)⁻¹ * blockMaxNorm w (x k - xStar))
      Filter.atTop (nhds 0) := by
    simpa using hx.const_mul (w i)⁻¹
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
    (fun k ↦ norm_nonneg _) hle

end BlockMaxNormDefinite

/-! ### Block-maximum pseudo-contractions -/

section PseudoContraction

variable {m : ℕ} [NeZero m] {E : Fin m → Type*} [∀ i, SeminormedAddCommGroup (E i)]

/-- `T` is a pseudo-contraction with respect to `blockMaxNorm w` with fixed point `xStar` and
contraction modulus `c ∈ (0, 1)`. -/
def IsBlockMaxPseudoContraction (w : Fin m → ℝ) (T : (∀ i, E i) → (∀ i, E i))
    (xStar : ∀ i, E i) (c : ℝ) : Prop :=
  0 < c ∧ c < 1 ∧ T xStar = xStar ∧
    ∀ x, blockMaxNorm w (T x - xStar) ≤ c * blockMaxNorm w (x - xStar)

/-- Defining formula for `IsBlockMaxPseudoContraction`. -/
theorem isBlockMaxPseudoContraction_def (w : Fin m → ℝ) (T : (∀ i, E i) → (∀ i, E i))
    (xStar : ∀ i, E i) (c : ℝ) :
    IsBlockMaxPseudoContraction w T xStar c =
      (0 < c ∧ c < 1 ∧ T xStar = xStar ∧
        ∀ x, blockMaxNorm w (T x - xStar) ≤ c * blockMaxNorm w (x - xStar)) := rfl

/-- Characterization of `IsBlockMaxPseudoContraction`. -/
@[simp, grind =]
theorem isBlockMaxPseudoContraction_iff {w : Fin m → ℝ} {T : (∀ i, E i) → (∀ i, E i)}
    {xStar : ∀ i, E i} {c : ℝ} :
    IsBlockMaxPseudoContraction w T xStar c ↔
      0 < c ∧ c < 1 ∧ T xStar = xStar ∧
        ∀ x, blockMaxNorm w (T x - xStar) ≤ c * blockMaxNorm w (x - xStar) := Iff.rfl

/-- Synchronous linear convergence rate `‖T^[k] x₀ - xStar‖_{b,∞}^w ≤ c^k ‖x₀ - xStar‖_{b,∞}^w`
for a block-maximum pseudo-contraction. -/
theorem synchronous_blockMax_rate {w : Fin m → ℝ} {T : (∀ i, E i) → (∀ i, E i)}
    {xStar : ∀ i, E i} {c : ℝ} (hT : IsBlockMaxPseudoContraction w T xStar c)
    (x₀ : ∀ i, E i) (k : ℕ) :
    blockMaxNorm w (T^[k] x₀ - xStar) ≤ c ^ k * blockMaxNorm w (x₀ - xStar) := by
  rcases hT with ⟨hc0, _, _, hcontr⟩
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    calc blockMaxNorm w (T (T^[n] x₀) - xStar)
        ≤ c * blockMaxNorm w (T^[n] x₀ - xStar) := hcontr (T^[n] x₀)
      _ ≤ c * (c ^ n * blockMaxNorm w (x₀ - xStar)) :=
            mul_le_mul_of_nonneg_left ih hc0.le
      _ = c * c ^ n * blockMaxNorm w (x₀ - xStar) := by ring

end PseudoContraction

section PseudoContractionUnique

variable {m : ℕ} [NeZero m] {E : Fin m → Type*} [∀ i, NormedAddCommGroup (E i)]

/-- A block-maximum pseudo-contraction on a product of normed spaces with positive weights `w > 0`
has at most one fixed point. -/
theorem fixedPoint_unique_of_blockMaxPseudoContraction {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {T : (∀ i, E i) → (∀ i, E i)} {xStar : ∀ i, E i} {c : ℝ}
    (hT : IsBlockMaxPseudoContraction w T xStar c) {y : ∀ i, E i} (hy : T y = y) :
    y = xStar := by
  rcases hT with ⟨_, hc1, _, hcontr⟩
  have hle : blockMaxNorm w (y - xStar) ≤ c * blockMaxNorm w (y - xStar) := by
    simpa [hy] using hcontr y
  have hnn : 0 ≤ blockMaxNorm w (y - xStar) := blockMaxNorm_nonneg (fun i ↦ (hw i).le) _
  have hzero : blockMaxNorm w (y - xStar) = 0 := by nlinarith
  exact sub_eq_zero.mp ((blockMaxNorm_eq_zero_iff hw _).mp hzero)

end PseudoContractionUnique

/-! ### Asynchronous block iteration, last update time, and maximum age -/

section AsyncModel

variable {m : ℕ} {E : Fin m → Type*}

/-- Predicate characterizing an asynchronous block iteration `x` with operator `T`, agent update
sets `K i`, and communication time-index maps `s i j k`. -/
def IsAsyncBlockIter (T : (∀ i, E i) → (∀ i, E i)) (K : Fin m → Set ℕ)
    (s : Fin m → Fin m → ℕ → ℕ) (x : ℕ → ∀ i, E i) : Prop := by
  classical
  exact ∀ k i, x (k + 1) i = if k ∈ K i then T (fun j ↦ x (s i j k) j) i else x k i

/-- Definitional characterization of `IsAsyncBlockIter` using an explicit `Decidable` instance. -/
theorem isAsyncBlockIter_def (T : (∀ i, E i) → (∀ i, E i)) (K : Fin m → Set ℕ)
    (s : Fin m → Fin m → ℕ → ℕ) (x : ℕ → ∀ i, E i) [∀ k i, Decidable (k ∈ K i)] :
    IsAsyncBlockIter T K s x =
      (∀ k i, x (k + 1) i = if k ∈ K i then T (fun j ↦ x (s i j k) j) i else x k i) := by
  refine propext (forall₂_congr fun k i ↦ ?_)
  by_cases hk : k ∈ K i <;> simp [hk]

/-- Characterization of `IsAsyncBlockIter` in implication form. -/
@[simp, grind =]
theorem isAsyncBlockIter_iff {T : (∀ i, E i) → (∀ i, E i)} {K : Fin m → Set ℕ}
    {s : Fin m → Fin m → ℕ → ℕ} {x : ℕ → ∀ i, E i} :
    IsAsyncBlockIter T K s x ↔
      ∀ k i, (k ∈ K i → x (k + 1) i = T (fun j ↦ x (s i j k) j) i) ∧
        (k ∉ K i → x (k + 1) i = x k i) := by
  classical
  rw [isAsyncBlockIter_def]
  constructor
  · intro h k i
    exact ⟨fun hk ↦ by simpa [hk] using h k i, fun hk ↦ by simpa [hk] using h k i⟩
  · intro h k i
    by_cases hk : k ∈ K i
    · simp [(h k i).1 hk, hk]
    · simp [(h k i).2 hk, hk]

/-- Update equation for `IsAsyncBlockIter` when `k ∈ K i`. -/
theorem isAsyncBlockIter_apply_mem {T : (∀ i, E i) → (∀ i, E i)} {K : Fin m → Set ℕ}
    {s : Fin m → Fin m → ℕ → ℕ} {x : ℕ → ∀ i, E i} (hx : IsAsyncBlockIter T K s x)
    {k : ℕ} {i : Fin m} (hk : k ∈ K i) :
    x (k + 1) i = T (fun j ↦ x (s i j k) j) i :=
  ((isAsyncBlockIter_iff.mp hx) k i).1 hk

/-- Preservation equation for `IsAsyncBlockIter` when `k ∉ K i`. -/
theorem isAsyncBlockIter_apply_notMem {T : (∀ i, E i) → (∀ i, E i)} {K : Fin m → Set ℕ}
    {s : Fin m → Fin m → ℕ → ℕ} {x : ℕ → ∀ i, E i} (hx : IsAsyncBlockIter T K s x)
    {k : ℕ} {i : Fin m} (hk : k ∉ K i) :
    x (k + 1) i = x k i :=
  ((isAsyncBlockIter_iff.mp hx) k i).2 hk

/-- Constructive asynchronous block iteration starting from `x₀`, clamping `s i j k` at `k` so the
recursion terminates unconditionally. -/
noncomputable def asyncBlockIter (T : (∀ i, E i) → (∀ i, E i)) (K : Fin m → Set ℕ)
    (s : Fin m → Fin m → ℕ → ℕ) (x₀ : ∀ i, E i) : ℕ → ∀ i, E i
  | 0 => x₀
  | k + 1 => fun i ↦ by
      classical
      exact if k ∈ K i then
        T (fun j ↦ asyncBlockIter T K s x₀ (min (s i j k) k) j) i
      else asyncBlockIter T K s x₀ k i
termination_by n => n
decreasing_by all_goals omega

/-- Initial iterate of `asyncBlockIter`. -/
@[simp, grind =]
theorem asyncBlockIter_zero (T : (∀ i, E i) → (∀ i, E i)) (K : Fin m → Set ℕ)
    (s : Fin m → Fin m → ℕ → ℕ) (x₀ : ∀ i, E i) :
    asyncBlockIter T K s x₀ 0 = x₀ := by
  rw [asyncBlockIter]

/-- Recursive step of `asyncBlockIter` when `s i j k ≤ k` for all `j`. -/
theorem asyncBlockIter_succ_of_le (T : (∀ i, E i) → (∀ i, E i)) (K : Fin m → Set ℕ)
    (s : Fin m → Fin m → ℕ → ℕ) (x₀ : ∀ i, E i) {k : ℕ} {i : Fin m} [Decidable (k ∈ K i)]
    (hs : ∀ j, s i j k ≤ k) :
    asyncBlockIter T K s x₀ (k + 1) i =
      if k ∈ K i then T (fun j ↦ asyncBlockIter T K s x₀ (s i j k) j) i
      else asyncBlockIter T K s x₀ k i := by
  rw [asyncBlockIter]
  dsimp only
  classical
  by_cases hk : k ∈ K i
  · simp only [hk, ↓reduceIte]
    congr 1
    ext j
    rw [Nat.min_eq_left (hs j)]
  · simp [hk]

/-- When `s i j k ≤ k` everywhere, `asyncBlockIter` satisfies `IsAsyncBlockIter`. -/
theorem isAsyncBlockIter_asyncBlockIter (T : (∀ i, E i) → (∀ i, E i)) (K : Fin m → Set ℕ)
    (s : Fin m → Fin m → ℕ → ℕ) (x₀ : ∀ i, E i) (hs : ∀ i j k, s i j k ≤ k) :
    IsAsyncBlockIter T K s (asyncBlockIter T K s x₀) := by
  classical
  rw [isAsyncBlockIter_def]
  intro k i
  exact asyncBlockIter_succ_of_le T K s x₀ (hs i · k)

/-- Most recent update time `t_i(k) = max {κ ≤ k | κ ∈ K_i}` of agent `i` at time `k`, defaulting
to `0` when no update has occurred by time `k`. -/
noncomputable def lastUpdateTime (K : Fin m → Set ℕ) (i : Fin m) (k : ℕ) : ℕ := by
  classical
  exact if h : ((Finset.range (k + 1)).filter (· ∈ K i)).Nonempty then
    ((Finset.range (k + 1)).filter (· ∈ K i)).max' h else 0

/-- Definitional expansion of `lastUpdateTime` with an explicit decidability predicate. -/
theorem lastUpdateTime_def (K : Fin m → Set ℕ) (i : Fin m) (k : ℕ) [DecidablePred (· ∈ K i)] :
    lastUpdateTime K i k =
      if h : ((Finset.range (k + 1)).filter (· ∈ K i)).Nonempty then
        ((Finset.range (k + 1)).filter (· ∈ K i)).max' h
      else 0 := by
  dsimp only [lastUpdateTime]
  split_ifs
  · congr! 1; ext x; simp
  · exfalso; simp_all [Finset.Nonempty]
  · exfalso; simp_all [Finset.Nonempty]; grind
  · rfl

private lemma range_filter_nonempty_of_mem {K : Fin m → Set ℕ} {i : Fin m} {k κ : ℕ}
    (hκ_le : κ ≤ k) (hκ : κ ∈ K i) [DecidablePred (· ∈ K i)] :
    ((Finset.range (k + 1)).filter (· ∈ K i)).Nonempty :=
  ⟨κ, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hκ_le), hκ⟩⟩

/-- When `0 ∈ K i`, `lastUpdateTime K i k` belongs to `K i`. -/
theorem lastUpdateTime_mem {K : Fin m → Set ℕ} {i : Fin m} (hK0 : 0 ∈ K i) (k : ℕ) :
    lastUpdateTime K i k ∈ K i := by
  classical
  have hne := range_filter_nonempty_of_mem (Nat.zero_le k) hK0
  rw [lastUpdateTime_def]
  split_ifs
  exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2

/-- `lastUpdateTime K i k ≤ k` for every `k`. -/
theorem lastUpdateTime_le (K : Fin m → Set ℕ) (i : Fin m) (k : ℕ) :
    lastUpdateTime K i k ≤ k := by
  classical
  rw [lastUpdateTime_def]
  split_ifs with hne
  · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1)
  · exact Nat.zero_le k

/-- Any update index `κ ≤ k` in `K i` satisfies `κ ≤ lastUpdateTime K i k`. -/
theorem le_lastUpdateTime {K : Fin m → Set ℕ} {i : Fin m} {k κ : ℕ}
    (hκ_le : κ ≤ k) (hκ : κ ∈ K i) :
    κ ≤ lastUpdateTime K i k := by
  classical
  have hne := range_filter_nonempty_of_mem hκ_le hκ
  rw [lastUpdateTime_def]
  split_ifs
  exact Finset.le_max' _ κ
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hκ_le), hκ⟩)

/-- If `k ∈ K i`, then `lastUpdateTime K i k = k`. -/
theorem lastUpdateTime_of_mem {K : Fin m → Set ℕ} {i : Fin m} {k : ℕ} (hk : k ∈ K i) :
    lastUpdateTime K i k = k :=
  le_antisymm (lastUpdateTime_le K i k) (le_lastUpdateTime le_rfl hk)

/-- If `k + 1 ∉ K i`, then `lastUpdateTime K i (k + 1) = lastUpdateTime K i k`. -/
theorem lastUpdateTime_succ_of_notMem {K : Fin m → Set ℕ} {i : Fin m} {k : ℕ}
    (hk : k + 1 ∉ K i) :
    lastUpdateTime K i (k + 1) = lastUpdateTime K i k := by
  classical
  have hfilt : (Finset.range (k + 2)).filter (· ∈ K i) =
      (Finset.range (k + 1)).filter (· ∈ K i) := by
    rw [Finset.range_add_one, Finset.filter_insert]
    simp [hk]
  simp only [lastUpdateTime_def, hfilt]

/-- If `K i` is infinite, then `lastUpdateTime K i k → +∞` as `k → +∞`. -/
theorem tendsto_lastUpdateTime_atTop_of_infinite {K : Fin m → Set ℕ} {i : Fin m}
    (hKinf : (K i).Infinite) :
    Filter.Tendsto (lastUpdateTime K i) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro N
  rcases hKinf.exists_gt N with ⟨κ, hκ, hNκ⟩
  exact ⟨κ, fun k hk ↦ le_trans hNκ.le (le_lastUpdateTime hk hκ)⟩

/-- Total asynchronism assumption: every agent updates infinitely often (`(K i).Infinite`) and
all delayed time indices tend to `+∞` (`s i j k → +∞`). -/
def IsTotallyAsync (K : Fin m → Set ℕ) (s : Fin m → Fin m → ℕ → ℕ) : Prop :=
  (∀ i, (K i).Infinite) ∧ (∀ i j, Filter.Tendsto (s i j) Filter.atTop Filter.atTop)

/-- Defining condition for `IsTotallyAsync`. -/
theorem isTotallyAsync_def (K : Fin m → Set ℕ) (s : Fin m → Fin m → ℕ → ℕ) :
    IsTotallyAsync K s =
      ((∀ i, (K i).Infinite) ∧ (∀ i j, Filter.Tendsto (s i j) Filter.atTop Filter.atTop)) := rfl

/-- Characterization of `IsTotallyAsync`. -/
@[simp, grind =]
theorem isTotallyAsync_iff {K : Fin m → Set ℕ} {s : Fin m → Fin m → ℕ → ℕ} :
    IsTotallyAsync K s ↔
      (∀ i, (K i).Infinite) ∧ (∀ i j, Filter.Tendsto (s i j) Filter.atTop Filter.atTop) := Iff.rfl

/-- Partial asynchronism assumption with update-interval bound `B` and communication-delay bound
`D`: every window `[k, k + B]` contains an update in `K i`, delays satisfy `k - D ≤ s i j k ≤ k`
for `k ∈ K i`, and each agent uses its own current state (`s i i k = k` for `k ∈ K i`). -/
def IsPartiallyAsync (K : Fin m → Set ℕ) (s : Fin m → Fin m → ℕ → ℕ) (B D : ℕ) : Prop :=
  (∀ i k, ∃ κ ∈ Finset.Icc k (k + B), κ ∈ K i) ∧
    (∀ i j k, k ∈ K i → k - D ≤ s i j k ∧ s i j k ≤ k) ∧
    (∀ i k, k ∈ K i → s i i k = k)

/-- Defining condition for `IsPartiallyAsync`. -/
theorem isPartiallyAsync_def (K : Fin m → Set ℕ) (s : Fin m → Fin m → ℕ → ℕ) (B D : ℕ) :
    IsPartiallyAsync K s B D =
      ((∀ i k, ∃ κ ∈ Finset.Icc k (k + B), κ ∈ K i) ∧
        (∀ i j k, k ∈ K i → k - D ≤ s i j k ∧ s i j k ≤ k) ∧
        (∀ i k, k ∈ K i → s i i k = k)) := rfl

/-- Characterization of `IsPartiallyAsync`. -/
@[simp, grind =]
theorem isPartiallyAsync_iff {K : Fin m → Set ℕ} {s : Fin m → Fin m → ℕ → ℕ} {B D : ℕ} :
    IsPartiallyAsync K s B D ↔
      (∀ i k, ∃ κ ∈ Finset.Icc k (k + B), κ ∈ K i) ∧
        (∀ i j k, k ∈ K i → k - D ≤ s i j k ∧ s i j k ≤ k) ∧
        (∀ i k, k ∈ K i → s i i k = k) := Iff.rfl

/-- Rewriting an asynchronous block iteration in terms of the most recent update times
`lastUpdateTime K i k` when `0 ∈ K i` for every block `i`. -/
theorem asyncBlockIter_succ_eq_lastUpdateTime {T : (∀ i, E i) → (∀ i, E i)}
    {K : Fin m → Set ℕ} {s : Fin m → Fin m → ℕ → ℕ} {x : ℕ → ∀ i, E i}
    (hK0 : ∀ i, 0 ∈ K i) (hx : IsAsyncBlockIter T K s x) (k : ℕ) (i : Fin m) :
    x (k + 1) i = T (fun j ↦ x (s i j (lastUpdateTime K i k)) j) i := by
  induction k with
  | zero =>
    rw [lastUpdateTime_of_mem (hK0 i)]
    exact isAsyncBlockIter_apply_mem hx (hK0 i)
  | succ n ih =>
    by_cases hk : n + 1 ∈ K i
    · rw [lastUpdateTime_of_mem hk]
      exact isAsyncBlockIter_apply_mem hx hk
    · rw [lastUpdateTime_succ_of_notMem hk, isAsyncBlockIter_apply_notMem hx hk, ih]

end AsyncModel

section AsyncAge

variable {m : ℕ} [NeZero m]

/-- Maximum age `τ_k = k - min_i min_j s i j (lastUpdateTime K i k)` of outdated information used
to update blocks up to global time `k`. -/
noncomputable def maxAge (K : Fin m → Set ℕ) (s : Fin m → Fin m → ℕ → ℕ) (k : ℕ) : ℕ :=
  k - Finset.univ.inf' Finset.univ_nonempty
    (fun i : Fin m ↦ Finset.univ.inf' Finset.univ_nonempty
      (fun j : Fin m ↦ s i j (lastUpdateTime K i k)))

/-- Definitional expansion of `maxAge`. -/
theorem maxAge_def (K : Fin m → Set ℕ) (s : Fin m → Fin m → ℕ → ℕ) (k : ℕ) :
    maxAge K s k = k - Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin m ↦ Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin m ↦ s i j (lastUpdateTime K i k))) := rfl

/-- Every used delayed index `s i j (lastUpdateTime K i k)` is at least `k - maxAge K s k`. -/
theorem sub_maxAge_le (K : Fin m → Set ℕ) (s : Fin m → Fin m → ℕ → ℕ) (k : ℕ) (i j : Fin m) :
    k - maxAge K s k ≤ s i j (lastUpdateTime K i k) := by
  rw [maxAge_def]
  have h1 :
      Finset.univ.inf' Finset.univ_nonempty
        (fun i' : Fin m ↦ Finset.univ.inf' Finset.univ_nonempty
          (fun j' : Fin m ↦ s i' j' (lastUpdateTime K i' k))) ≤
        Finset.univ.inf' Finset.univ_nonempty (fun j' : Fin m ↦ s i j' (lastUpdateTime K i k)) :=
    Finset.inf'_le _ (Finset.mem_univ i)
  have h2 :
      Finset.univ.inf' Finset.univ_nonempty (fun j' : Fin m ↦ s i j' (lastUpdateTime K i k)) ≤
        s i j (lastUpdateTime K i k) :=
    Finset.inf'_le _ (Finset.mem_univ j)
  omega

/-- Under partial asynchronism with bounds `B` and `D` and `0 ∈ K i`, the maximum information age
satisfies `maxAge K s k ≤ B + D` for all `k`. -/
theorem maxAge_le_of_partiallyAsync {K : Fin m → Set ℕ} {s : Fin m → Fin m → ℕ → ℕ} {B D : ℕ}
    (hp : IsPartiallyAsync K s B D) (hK0 : ∀ i, 0 ∈ K i) (k : ℕ) :
    maxAge K s k ≤ B + D := by
  rcases hp with ⟨hwin, hdel, _⟩
  have hs_ge : ∀ i j : Fin m, k - (B + D) ≤ s i j (lastUpdateTime K i k) := by
    intro i j
    have ht_ge : k - B ≤ lastUpdateTime K i k := by
      by_cases hkB : B ≤ k
      · rcases hwin i (k - B) with ⟨κ, hκ_mem, hκ_K⟩
        rw [Finset.mem_Icc] at hκ_mem
        have hκ_le : κ ≤ k := by omega
        exact le_trans hκ_mem.1 (le_lastUpdateTime hκ_le hκ_K)
      · have hzero : k - B = 0 := by omega
        rw [hzero]
        exact Nat.zero_le _
    have hs_del := (hdel i j (lastUpdateTime K i k) (lastUpdateTime_mem (hK0 i) k)).1
    omega
  have hinf_ge :
      k - (B + D) ≤ Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin m ↦ Finset.univ.inf' Finset.univ_nonempty
          (fun j : Fin m ↦ s i j (lastUpdateTime K i k))) := by
    rw [Finset.le_inf'_iff]; intro i _
    rw [Finset.le_inf'_iff]; intro j _
    exact hs_ge i j
  rw [maxAge_def]; omega

end AsyncAge

/-! ### Convergence analysis for asynchronous block-maximum pseudo-contractions -/

section Convergence

variable {m : ℕ} [NeZero m] {E : Fin m → Type*} [∀ i, SeminormedAddCommGroup (E i)]

/-- One-step delayed-maximum Lyapunov recurrence for asynchronous iterations of a block-maximum
pseudo-contraction: `‖x (k + 1) - xStar‖_{b,∞}^w ≤ c * delayedMax V k (maxAge K s k)` where
`V l = ‖x l - xStar‖_{b,∞}^w`. -/
theorem blockMaxNorm_succ_le_delayedMax {w : Fin m → ℝ} {T : (∀ i, E i) → (∀ i, E i)}
    {xStar : ∀ i, E i} {c : ℝ} (hT : IsBlockMaxPseudoContraction w T xStar c)
    {K : Fin m → Set ℕ} {s : Fin m → Fin m → ℕ → ℕ} {x : ℕ → ∀ i, E i}
    (hK0 : ∀ i, 0 ∈ K i) (hs_le : ∀ i j k, s i j k ≤ k) (hx : IsAsyncBlockIter T K s x)
    (k : ℕ) :
    blockMaxNorm w (x (k + 1) - xStar) ≤
      c * delayedMax (fun l ↦ blockMaxNorm w (x l - xStar)) k (maxAge K s k) := by
  let V : ℕ → ℝ := fun l ↦ blockMaxNorm w (x l - xStar)
  rcases hT with ⟨hc0, _, _, hcontr⟩
  rw [blockMaxNorm_le_iff]
  intro i
  let z : ∀ j, E j := fun j ↦ x (s i j (lastUpdateTime K i k)) j
  have hcomp : (x (k + 1) - xStar) i = (T z - xStar) i := by
    simp only [Pi.sub_apply]
    rw [asyncBlockIter_succ_eq_lastUpdateTime hK0 hx k i]
  have hstep1 : w i * ‖(x (k + 1) - xStar) i‖ ≤ blockMaxNorm w (T z - xStar) := by
    rw [hcomp]
    exact mul_norm_le_blockMaxNorm w (T z - xStar) i
  have hstep2 : blockMaxNorm w (T z - xStar) ≤ c * blockMaxNorm w (z - xStar) := hcontr z
  have hstep3 : blockMaxNorm w (z - xStar) ≤ delayedMax V k (maxAge K s k) := by
    rw [blockMaxNorm_le_iff]
    intro j
    have hj_norm : w j * ‖(z - xStar) j‖ ≤ V (s i j (lastUpdateTime K i k)) :=
      mul_norm_le_blockMaxNorm w (x (s i j (lastUpdateTime K i k)) - xStar) j
    have hlow : k - maxAge K s k ≤ s i j (lastUpdateTime K i k) :=
      sub_maxAge_le K s k i j
    have hhigh : s i j (lastUpdateTime K i k) ≤ k :=
      le_trans (hs_le i j (lastUpdateTime K i k)) (lastUpdateTime_le K i k)
    exact le_trans hj_norm (le_delayedMax V hlow hhigh)
  exact le_trans hstep1 (le_trans hstep2 (mul_le_mul_of_nonneg_left hstep3 hc0.le))

/-- Under total asynchronism, the block-maximum error `blockMaxNorm w (x k - xStar)` tends to `0`
as `k → +∞`. -/
theorem tendsto_blockMaxNorm_zero_of_totallyAsync {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {T : (∀ i, E i) → (∀ i, E i)} {xStar : ∀ i, E i} {c : ℝ}
    (hT : IsBlockMaxPseudoContraction w T xStar c)
    {K : Fin m → Set ℕ} {s : Fin m → Fin m → ℕ → ℕ} {x : ℕ → ∀ i, E i}
    (htot : IsTotallyAsync K s) (hK0 : ∀ i, 0 ∈ K i) (hs_le : ∀ i j k, s i j k ≤ k)
    (hx : IsAsyncBlockIter T K s x) :
    Filter.Tendsto (fun k ↦ blockMaxNorm w (x k - xStar)) Filter.atTop (nhds 0) := by
  let V : ℕ → ℝ := fun k ↦ blockMaxNorm w (x k - xStar)
  have hV : ∀ k, 0 ≤ V k := fun k ↦ blockMaxNorm_nonneg (fun i ↦ (hw i).le) _
  have hc1 : 0 + c < 1 := by linarith [hT.2.1]
  have hrec : ∀ k, V (k + 1) ≤ 0 * V k + c * delayedMax V k (maxAge K s k) := fun k ↦ by
    simpa [V] using blockMaxNorm_succ_le_delayedMax hT hK0 hs_le hx k
  have hτ : Filter.Tendsto (fun k ↦ k - maxAge K s k) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro N
    have hev_ij : ∀ i j : Fin m, ∀ᶠ k in Filter.atTop, N ≤ s i j (lastUpdateTime K i k) := by
      intro i j
      have hcomp := (htot.2 i j).comp (tendsto_lastUpdateTime_atTop_of_infinite (htot.1 i))
      exact hcomp.eventually (Filter.eventually_ge_atTop N)
    have hev_all :
        ∀ᶠ k in Filter.atTop, N ≤ k ∧ ∀ i j : Fin m, N ≤ s i j (lastUpdateTime K i k) :=
      (Filter.eventually_ge_atTop N).and
        (Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ hev_ij i j)
    rcases Filter.eventually_atTop.mp hev_all with ⟨K₀, hK₀⟩
    refine ⟨K₀, fun k hk ↦ ?_⟩
    rcases hK₀ k hk with ⟨hNk, hNij⟩
    have hinf_ge :
        N ≤ Finset.univ.inf' Finset.univ_nonempty
          (fun i : Fin m ↦ Finset.univ.inf' Finset.univ_nonempty
            (fun j : Fin m ↦ s i j (lastUpdateTime K i k))) := by
      rw [Finset.le_inf'_iff]; intro i _
      rw [Finset.le_inf'_iff]; intro j _
      exact hNij i j
    rw [maxAge_def]; omega
  exact tendsto_zero_of_delayed_max hV le_rfl hT.1.le hc1 hrec hτ

/-- Under partial asynchronism with bounds `B` and `D`, the iterates satisfy the geometric rate
`blockMaxNorm w (x k - xStar) ≤ c ^ (k / (B + D + 1)) * blockMaxNorm w (x 0 - xStar)`. -/
theorem blockMaxNorm_le_rpow_of_partiallyAsync {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {T : (∀ i, E i) → (∀ i, E i)} {xStar : ∀ i, E i} {c : ℝ}
    (hT : IsBlockMaxPseudoContraction w T xStar c)
    {K : Fin m → Set ℕ} {s : Fin m → Fin m → ℕ → ℕ} {B D : ℕ} {x : ℕ → ∀ i, E i}
    (hp : IsPartiallyAsync K s B D) (hK0 : ∀ i, 0 ∈ K i) (hs_le : ∀ i j k, s i j k ≤ k)
    (hx : IsAsyncBlockIter T K s x) (k : ℕ) :
    blockMaxNorm w (x k - xStar) ≤
      c ^ ((k : ℝ) / ((B + D + 1 : ℕ) : ℝ)) * blockMaxNorm w (x 0 - xStar) := by
  let V : ℕ → ℝ := fun l ↦ blockMaxNorm w (x l - xStar)
  have hV : ∀ l, 0 ≤ V l := fun l ↦ blockMaxNorm_nonneg (fun i ↦ (hw i).le) _
  have hc1 : 0 + c < 1 := by linarith [hT.2.1]
  have hrec : ∀ l, V (l + 1) ≤ 0 * V l + c * delayedMax V l (maxAge K s l) := fun l ↦ by
    simpa [V] using blockMaxNorm_succ_le_delayedMax hT hK0 hs_le hx l
  have hseq := seq_le_rpow_mul_of_delayed_max hV le_rfl hT.1.le hc1
    (maxAge_le_of_partiallyAsync hp hK0) hrec k
  have hpow :
      ((0 + c) ^ (1 / ((1 + (B + D) : ℕ) : ℝ))) ^ k =
        c ^ ((k : ℝ) / ((B + D + 1 : ℕ) : ℝ)) := by
    rw [zero_add, ← Real.rpow_natCast _ k, ← Real.rpow_mul hT.1.le]
    congr 1
    rw [show 1 + (B + D) = B + D + 1 by omega, one_div_mul_eq_div]
  rwa [hpow] at hseq

/-- Iteration complexity under partial asynchronism: for `ε > 0`, any iterate index `k` with
`(B + D + 1) / (-log c) * log (‖x 0 - xStar‖_{b,∞}^w / ε) ≤ k` satisfies
`‖x k - xStar‖_{b,∞}^w ≤ ε`. -/
theorem partiallyAsync_iteration_complexity {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {T : (∀ i, E i) → (∀ i, E i)} {xStar : ∀ i, E i} {c : ℝ}
    (hT : IsBlockMaxPseudoContraction w T xStar c)
    {K : Fin m → Set ℕ} {s : Fin m → Fin m → ℕ → ℕ} {B D : ℕ} {x : ℕ → ∀ i, E i}
    (hp : IsPartiallyAsync K s B D) (hK0 : ∀ i, 0 ∈ K i) (hs_le : ∀ i j k, s i j k ≤ k)
    (hx : IsAsyncBlockIter T K s x) {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : ((B + D + 1 : ℕ) : ℝ) / (-Real.log c) *
      Real.log (blockMaxNorm w (x 0 - xStar) / ε) ≤ (k : ℝ)) :
    blockMaxNorm w (x k - xStar) ≤ ε := by
  have hrate := blockMaxNorm_le_rpow_of_partiallyAsync hw hT hp hK0 hs_le hx k
  set V₀ : ℝ := blockMaxNorm w (x 0 - xStar)
  have hV₀_nn : 0 ≤ V₀ := blockMaxNorm_nonneg (fun i ↦ (hw i).le) _
  rcases eq_or_lt_of_le hV₀_nn with hzero | hpos
  · have hle0 : blockMaxNorm w (x k - xStar) ≤ 0 := by simpa [← hzero] using hrate
    exact le_trans hle0 hε.le
  · have hc0 : 0 < c := hT.1
    have hc1 : c < 1 := hT.2.1
    have hlogc_neg : Real.log c < 0 := Real.log_neg hc0 hc1
    have hneg_logc_pos : 0 < -Real.log c := neg_pos.mpr hlogc_neg
    have hM_pos : (0 : ℝ) < ((B + D + 1 : ℕ) : ℝ) := by positivity
    have hlog_le : Real.log (V₀ / ε) ≤ -Real.log c * ((k : ℝ) / ((B + D + 1 : ℕ) : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hk (div_nonneg hneg_logc_pos.le hM_pos.le)
      have hcancel :
          (-Real.log c / ((B + D + 1 : ℕ) : ℝ)) *
              (((B + D + 1 : ℕ) : ℝ) / (-Real.log c) * Real.log (V₀ / ε)) =
            Real.log (V₀ / ε) := by
        field_simp [hM_pos.ne', hneg_logc_pos.ne', hlogc_neg.ne]
      have hrhs :
          (-Real.log c / ((B + D + 1 : ℕ) : ℝ)) * (k : ℝ) =
            -Real.log c * ((k : ℝ) / ((B + D + 1 : ℕ) : ℝ)) := by
        ring
      linarith
    rw [Real.log_div hpos.ne' hε.ne'] at hlog_le
    have hexp_le :
        Real.log c * ((k : ℝ) / ((B + D + 1 : ℕ) : ℝ)) + Real.log V₀ ≤ Real.log ε := by
      linarith
    have hprod_le : c ^ ((k : ℝ) / ((B + D + 1 : ℕ) : ℝ)) * V₀ ≤ ε := by
      have hmon := Real.exp_le_exp.mpr hexp_le
      rw [Real.exp_add, Real.exp_log hpos, Real.exp_log hε,
        ← Real.rpow_def_of_pos hc0] at hmon
      exact hmon
    exact le_trans hrate hprod_le

/-- General comparison-function convergence rate bound for asynchronous iterations of a
block-maximum pseudo-contraction. -/
theorem blockMaxNorm_le_rate_of_async {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {T : (∀ i, E i) → (∀ i, E i)} {xStar : ∀ i, E i} {c : ℝ}
    (hT : IsBlockMaxPseudoContraction w T xStar c)
    {K : Fin m → Set ℕ} {s : Fin m → Fin m → ℕ → ℕ} {x : ℕ → ∀ i, E i}
    (hK0 : ∀ i, 0 ∈ K i) (hs_le : ∀ i j k, s i j k ≤ k) (hx : IsAsyncBlockIter T K s x)
    {Λ : ℝ → ℝ} (hΛ₀ : Λ 0 = 1) (hΛ_anti : Antitone Λ)
    (hΛ_rec : ∀ k : ℕ, c * Λ ((k : ℝ) - (maxAge K s k : ℝ)) ≤ Λ ((k + 1 : ℕ) : ℝ))
    (k : ℕ) :
    blockMaxNorm w (x k - xStar) ≤ Λ (k : ℝ) * blockMaxNorm w (x 0 - xStar) := by
  let V : ℕ → ℝ := fun l ↦ blockMaxNorm w (x l - xStar)
  have hV : ∀ l, 0 ≤ V l := fun l ↦ blockMaxNorm_nonneg (fun i ↦ (hw i).le) _
  have hrec : ∀ l, V (l + 1) ≤ 0 * V l + c * delayedMax V l (maxAge K s l) := fun l ↦ by
    simpa [V] using blockMaxNorm_succ_le_delayedMax hT hK0 hs_le hx l
  have hΛ_rec' : ∀ l : ℕ, (0 + c) * Λ ((l : ℝ) - (maxAge K s l : ℝ)) ≤ Λ ((l + 1 : ℕ) : ℝ) := by
    simpa using hΛ_rec
  exact seq_le_rate_mul_of_delayed_max hV le_rfl hT.1.le hΛ₀ hΛ_anti hΛ_rec' hrec k

/-- Under partial asynchronism with bounds `B` and `D` and `0 ∈ K i`, the rate function
`Λ t = c ^ (t / (B + D + 1))` satisfies the initial condition, monotonicity, limit condition, and
one-step delayed inequality required by the general comparison-function rate theorem. -/
theorem partiallyAsync_rate_satisfies_conditions {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {K : Fin m → Set ℕ} {s : Fin m → Fin m → ℕ → ℕ} {B D : ℕ}
    (hp : IsPartiallyAsync K s B D) (hK0 : ∀ i, 0 ∈ K i) :
    let Λ : ℝ → ℝ := fun t ↦ c ^ (t / ((B + D + 1 : ℕ) : ℝ))
    Λ 0 = 1 ∧ Antitone Λ ∧
      Filter.Tendsto (fun k : ℕ ↦ Λ (k : ℝ)) Filter.atTop (nhds 0) ∧
      ∀ k : ℕ, c * Λ ((k : ℝ) - (maxAge K s k : ℝ)) ≤ Λ ((k + 1 : ℕ) : ℝ) := by
  intro Λ
  have hM_pos : (0 : ℝ) < ((B + D + 1 : ℕ) : ℝ) := by positivity
  refine ⟨by simp [Λ], ?_, ?_, ?_⟩
  · intro t₁ t₂ hle
    exact Real.rpow_le_rpow_of_exponent_ge hc0 hc1.le
      (div_le_div_of_nonneg_right hle hM_pos.le)
  · have heq : (fun k : ℕ ↦ Λ (k : ℝ)) =
        fun k : ℕ ↦ Real.exp (Real.log c * ((k : ℝ) / ((B + D + 1 : ℕ) : ℝ))) := by
      ext k
      simp only [Λ, Real.rpow_def_of_pos hc0]
    rw [heq]
    have hdiv : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) / ((B + D + 1 : ℕ) : ℝ))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const hM_pos tendsto_natCast_atTop_atTop
    have hmul : Filter.Tendsto (fun k : ℕ ↦ Real.log c * ((k : ℝ) / ((B + D + 1 : ℕ) : ℝ)))
        Filter.atTop Filter.atBot :=
      hdiv.const_mul_atTop_of_neg (Real.log_neg hc0 hc1)
    exact Real.tendsto_exp_atBot.comp hmul
  · intro k
    have hage : (maxAge K s k : ℝ) ≤ ((B + D : ℕ) : ℝ) := by
      exact_mod_cast maxAge_le_of_partiallyAsync hp hK0 k
    have hexp_ge : ((k : ℝ) - ((B + D : ℕ) : ℝ)) / ((B + D + 1 : ℕ) : ℝ) ≤
        ((k : ℝ) - (maxAge K s k : ℝ)) / ((B + D + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hM_pos.le
    have hΛ_le : Λ ((k : ℝ) - (maxAge K s k : ℝ)) ≤ Λ ((k : ℝ) - ((B + D : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hc0 hc1.le hexp_ge
    have hstep : c * Λ ((k : ℝ) - ((B + D : ℕ) : ℝ)) = Λ ((k + 1 : ℕ) : ℝ) := by
      simp only [Λ]
      calc c * c ^ (((k : ℝ) - ((B + D : ℕ) : ℝ)) / ((B + D + 1 : ℕ) : ℝ))
          = c ^ (1 : ℝ) * c ^ (((k : ℝ) - ((B + D : ℕ) : ℝ)) / ((B + D + 1 : ℕ) : ℝ)) := by
              rw [Real.rpow_one]
        _ = c ^ ((1 : ℝ) + ((k : ℝ) - ((B + D : ℕ) : ℝ)) / ((B + D + 1 : ℕ) : ℝ)) :=
              (Real.rpow_add hc0 _ _).symm
        _ = c ^ (((k + 1 : ℕ) : ℝ) / ((B + D + 1 : ℕ) : ℝ)) := by
              congr 1
              push_cast
              field_simp [hM_pos.ne']
              ring
    exact le_trans (mul_le_mul_of_nonneg_left hΛ_le hc0.le) hstep.le

/-- Polynomial convergence rate under unbounded linearly growing communication delays: if
`K i = Set.univ` and `(1 - α) * k - β ≤ s i j k ≤ k` with `α ∈ (0, 1)` and `β ≥ 0`, then
`‖x k - xStar‖_{b,∞}^w` is bounded by
`(α * k / (1 - α + β) + 1) ^ (-log c / log (1 - α)) * ‖x 0 - xStar‖_{b,∞}^w`. -/
theorem blockMaxNorm_le_poly_of_linear_commDelay {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {T : (∀ i, E i) → (∀ i, E i)} {xStar : ∀ i, E i} {c α β : ℝ}
    (hT : IsBlockMaxPseudoContraction w T xStar c)
    {K : Fin m → Set ℕ} {s : Fin m → Fin m → ℕ → ℕ} {x : ℕ → ∀ i, E i}
    (hK : ∀ i, K i = Set.univ) (hs_le : ∀ i j k, s i j k ≤ k)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 0 ≤ β)
    (hs_lower : ∀ (i j : Fin m) (k : ℕ), (1 - α) * (k : ℝ) - β ≤ (s i j k : ℝ))
    (hx : IsAsyncBlockIter T K s x) (k : ℕ) :
    blockMaxNorm w (x k - xStar) ≤
      (α * (k : ℝ) / (1 - α + β) + 1) ^ (-(Real.log c / Real.log (1 - α))) *
        blockMaxNorm w (x 0 - xStar) := by
  let V : ℕ → ℝ := fun l ↦ blockMaxNorm w (x l - xStar)
  have hV : ∀ l, 0 ≤ V l := fun l ↦ blockMaxNorm_nonneg (fun i ↦ (hw i).le) _
  have hK0 : ∀ i, 0 ∈ K i := fun i ↦ by rw [hK i]; trivial
  have hc0 : 0 < 0 + c := by linarith [hT.1]
  have hc1 : 0 + c < 1 := by linarith [hT.2.1]
  have hrec : ∀ l, V (l + 1) ≤ 0 * V l + c * delayedMax V l (maxAge K s l) := fun l ↦ by
    simpa [V] using blockMaxNorm_succ_le_delayedMax hT hK0 hs_le hx l
  have hτ : ∀ l : ℕ, (maxAge K s l : ℝ) ≤ α * (l : ℝ) + β := by
    intro l
    have ht : ∀ i : Fin m, lastUpdateTime K i l = l := fun i ↦
      lastUpdateTime_of_mem (by rw [hK i]; trivial)
    let f : Fin m → ℕ := fun i ↦
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin m ↦ s i j (lastUpdateTime K i l))
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j : Fin m ↦ s i₀ j (lastUpdateTime K i₀ l))
    have hinf_eq :
        Finset.univ.inf' Finset.univ_nonempty f = s i₀ j₀ l := by
      rw [hi₀]
      dsimp only [f]
      rw [hj₀, ht i₀]
    have hage_eq : maxAge K s l = l - s i₀ j₀ l := by
      rw [maxAge_def]
      exact congrArg (l - ·) hinf_eq
    rw [hage_eq, Nat.cast_sub (hs_le i₀ j₀ l)]
    linarith [hs_lower i₀ j₀ l]
  have hpoly := seq_le_poly_mul_of_linear_delay hV le_rfl hT.1.le hc0 hc1 hα₀ hα₁ hβ hτ hrec k
  simpa [V] using hpoly

end Convergence

section ConvergenceNormed

variable {m : ℕ} [NeZero m] {E : Fin m → Type*} [∀ i, NormedAddCommGroup (E i)]

/-- Under total asynchronism on a product of normed spaces with positive weights, the asynchronous
iterates converge in the product topology to the unique fixed point `xStar`. -/
theorem tendsto_fixedPoint_of_totallyAsync {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {T : (∀ i, E i) → (∀ i, E i)} {xStar : ∀ i, E i} {c : ℝ}
    (hT : IsBlockMaxPseudoContraction w T xStar c)
    {K : Fin m → Set ℕ} {s : Fin m → Fin m → ℕ → ℕ} {x : ℕ → ∀ i, E i}
    (htot : IsTotallyAsync K s) (hK0 : ∀ i, 0 ∈ K i) (hs_le : ∀ i j k, s i j k ≤ k)
    (hx : IsAsyncBlockIter T K s x) :
    Filter.Tendsto x Filter.atTop (nhds xStar) :=
  tendsto_of_tendsto_blockMaxNorm hw
    (tendsto_blockMaxNorm_zero_of_totallyAsync hw hT htot hK0 hs_le hx)

/-- Under a general comparison function `Λ` satisfying `Λ 0 = 1`, `Antitone Λ`,
`c * Λ (k - maxAge K s k) ≤ Λ (k + 1)`, and `Λ k → 0`, the asynchronous iterates converge in
the product topology to `xStar`. -/
theorem tendsto_fixedPoint_of_rate_async {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {T : (∀ i, E i) → (∀ i, E i)} {xStar : ∀ i, E i} {c : ℝ}
    (hT : IsBlockMaxPseudoContraction w T xStar c)
    {K : Fin m → Set ℕ} {s : Fin m → Fin m → ℕ → ℕ} {x : ℕ → ∀ i, E i}
    (hK0 : ∀ i, 0 ∈ K i) (hs_le : ∀ i j k, s i j k ≤ k) (hx : IsAsyncBlockIter T K s x)
    {Λ : ℝ → ℝ} (hΛ₀ : Λ 0 = 1) (hΛ_anti : Antitone Λ)
    (hΛ_rec : ∀ k : ℕ, c * Λ ((k : ℝ) - (maxAge K s k : ℝ)) ≤ Λ ((k + 1 : ℕ) : ℝ))
    (hΛ_lim : Filter.Tendsto (fun k : ℕ ↦ Λ (k : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto x Filter.atTop (nhds xStar) := by
  let V : ℕ → ℝ := fun k ↦ blockMaxNorm w (x k - xStar)
  have hV : ∀ k, 0 ≤ V k := fun k ↦ blockMaxNorm_nonneg (fun i ↦ (hw i).le) _
  have hrec : ∀ k, V (k + 1) ≤ 0 * V k + c * delayedMax V k (maxAge K s k) := fun k ↦ by
    simpa [V] using blockMaxNorm_succ_le_delayedMax hT hK0 hs_le hx k
  have hΛ_rec' : ∀ k : ℕ, (0 + c) * Λ ((k : ℝ) - (maxAge K s k : ℝ)) ≤ Λ ((k + 1 : ℕ) : ℝ) := by
    simpa using hΛ_rec
  exact tendsto_of_tendsto_blockMaxNorm hw
    (tendsto_zero_of_rate_delayed_max hV le_rfl hT.1.le hΛ₀ hΛ_anti hΛ_rec' hΛ_lim hrec)

end ConvergenceNormed

/-! ### Non-vacuity witness -/

section Witness

/-- Concrete intended-domain non-vacuity witness on `Fin 2 → ℝ`: for the 2-block affine
contraction `T x i = (1 / 4) * x 0 + (1 / 4) * x 1` (`c = 1 / 2`, `xStar = 0`, `w = 1`) starting at
`x₀ = 1 ≠ 0`, both the alternating partially asynchronous schedule (`B = 1, D = 1`) and the
unbounded linearly growing delay schedule (`s i j k = k / 2`) jointly satisfy all hypotheses and
conclusions of the total, partial, comparison-function, complexity, and polynomial-rate theorems. -/
theorem blockMaxContraction_nonvacuity_witness :
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x _ ↦ (1 / 4 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1
    let x₀ : Fin 2 → ℝ := fun _ ↦ 1
    let K₁ : Fin 2 → Set ℕ := fun i ↦ if i = 0 then {k | k % 2 = 0} else {k | k = 0 ∨ k % 2 = 1}
    let s₁ : Fin 2 → Fin 2 → ℕ → ℕ := fun i j k ↦ if i = j then k else k - 1
    let x₁ : ℕ → Fin 2 → ℝ := asyncBlockIter T K₁ s₁ x₀
    let K₂ : Fin 2 → Set ℕ := fun _ ↦ Set.univ
    let s₂ : Fin 2 → Fin 2 → ℕ → ℕ := fun _ _ k ↦ k / 2
    let x₂ : ℕ → Fin 2 → ℝ := asyncBlockIter T K₂ s₂ x₀
    x₀ ≠ 0 ∧
      blockMaxNorm w x₀ = Matrix.weightedBlockMaxNorm (fun i ↦ (w i)⁻¹) x₀ ∧
      IsBlockMaxPseudoContraction w T 0 (1 / 2) ∧
      IsPartiallyAsync K₁ s₁ 1 1 ∧
      IsTotallyAsync K₁ s₁ ∧
      Filter.Tendsto x₁ Filter.atTop (nhds 0) ∧
      (∀ k : ℕ,
        blockMaxNorm w (x₁ k - 0) ≤
          (1 / 2 : ℝ) ^ ((k : ℝ) / ((1 + 1 + 1 : ℕ) : ℝ)) * blockMaxNorm w (x₁ 0 - 0)) ∧
      (∀ {ε : ℝ} {k : ℕ}, 0 < ε →
        ((1 + 1 + 1 : ℕ) : ℝ) / (-Real.log (1 / 2)) *
            Real.log (blockMaxNorm w (x₁ 0 - 0) / ε) ≤ (k : ℝ) →
          blockMaxNorm w (x₁ k - 0) ≤ ε) ∧
      IsTotallyAsync K₂ s₂ ∧
      Filter.Tendsto x₂ Filter.atTop (nhds 0) ∧
      (∀ k : ℕ,
        blockMaxNorm w (x₂ k - 0) ≤
          ((1 / 2 : ℝ) * (k : ℝ) / (1 - 1 / 2 + 1 / 2) + 1) ^
            (-(Real.log (1 / 2) / Real.log (1 - 1 / 2))) * blockMaxNorm w (x₂ 0 - 0)) := by
  intro w T x₀ K₁ s₁ x₁ K₂ s₂ x₂
  have hx₀ : x₀ ≠ 0 := by
    intro h
    have h0 : x₀ 0 = 0 := congrArg (fun v : Fin 2 → ℝ ↦ v 0) h
    norm_num [x₀] at h0
  have hw : ∀ i : Fin 2, 0 < w i := fun _ ↦ zero_lt_one
  have hT : IsBlockMaxPseudoContraction w T 0 (1 / 2) := by
    rw [isBlockMaxPseudoContraction_iff]
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · ext i
      simp [T]
    · intro x
      rw [blockMaxNorm_le_iff]
      intro i
      have h0 : |x 0| ≤ blockMaxNorm w (x - 0) := by
        rw [sub_zero]; simpa [w, Real.norm_eq_abs] using mul_norm_le_blockMaxNorm w x 0
      have h1 : |x 1| ≤ blockMaxNorm w (x - 0) := by
        rw [sub_zero]; simpa [w, Real.norm_eq_abs] using mul_norm_le_blockMaxNorm w x 1
      have htri : |(1 / 4 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1| ≤
          (1 / 4 : ℝ) * |x 0| + (1 / 4 : ℝ) * |x 1| := by
        calc |(1 / 4 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1|
            ≤ |(1 / 4 : ℝ) * x 0| + |(1 / 4 : ℝ) * x 1| := abs_add_le _ _
          _ = (1 / 4 : ℝ) * |x 0| + (1 / 4 : ℝ) * |x 1| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
      have hnorm : w i * ‖(T x - 0) i‖ = |(1 / 4 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1| := by
        simp [w, T, Real.norm_eq_abs]
      rw [hnorm]; linarith
  have hK₁0 : ∀ i : Fin 2, 0 ∈ K₁ i := fun i ↦ by fin_cases i <;> simp [K₁]
  have hs₁_le : ∀ i j k, s₁ i j k ≤ k := fun i j k ↦ by dsimp only [s₁]; split_ifs <;> omega
  have hp₁ : IsPartiallyAsync K₁ s₁ 1 1 := by
    rw [isPartiallyAsync_iff]
    refine ⟨fun i k ↦ ?_, fun i j k _ ↦ ?_, fun i k _ ↦ ?_⟩
    · fin_cases i
      · by_cases hk : k % 2 = 0
        · exact ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp [K₁, hk]⟩
        · exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by simp [K₁]; omega⟩
      · by_cases hk : k % 2 = 1
        · exact ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp [K₁, hk]⟩
        · exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by simp [K₁]; omega⟩
    · dsimp only [s₁]; split_ifs <;> omega
    · simp [s₁]
  have htot₁ : IsTotallyAsync K₁ s₁ := by
    rw [isTotallyAsync_iff]
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i
      · exact Set.infinite_iff_exists_gt.mpr fun n ↦ ⟨2 * (n + 1), by simp [K₁], by omega⟩
      · exact Set.infinite_iff_exists_gt.mpr fun n ↦ ⟨2 * n + 1, by simp [K₁], by omega⟩
    · rw [Filter.tendsto_atTop_atTop]
      intro N; refine ⟨N + 1, fun k hk ↦ ?_⟩; dsimp only [s₁]; split_ifs <;> omega
  have hx₁ : IsAsyncBlockIter T K₁ s₁ x₁ :=
    isAsyncBlockIter_asyncBlockIter T K₁ s₁ x₀ hs₁_le
  have hK₂_univ : ∀ i : Fin 2, K₂ i = Set.univ := fun _ ↦ rfl
  have hK₂0 : ∀ i : Fin 2, 0 ∈ K₂ i := fun _ ↦ trivial
  have hs₂_le : ∀ i j k, s₂ i j k ≤ k := fun _ _ k ↦ Nat.div_le_self k 2
  have htot₂ : IsTotallyAsync K₂ s₂ := by
    rw [isTotallyAsync_iff]
    refine ⟨fun _ ↦ Set.infinite_univ, fun _ _ ↦ ?_⟩
    rw [Filter.tendsto_atTop_atTop]
    exact fun N ↦ ⟨2 * N, fun k hk ↦ by dsimp only [s₂]; omega⟩
  have hx₂ : IsAsyncBlockIter T K₂ s₂ x₂ :=
    isAsyncBlockIter_asyncBlockIter T K₂ s₂ x₀ hs₂_le
  have hs₂_lower :
      ∀ (i j : Fin 2) (k : ℕ), (1 - (1 / 2 : ℝ)) * (k : ℝ) - (1 / 2 : ℝ) ≤ (s₂ i j k : ℝ) := by
    intro _ _ k
    have hnat : k ≤ 2 * (k / 2) + 1 := by omega
    have hreal : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
    dsimp only [s₂]
    linarith
  have hrate₁ :=
    partiallyAsync_rate_satisfies_conditions (c := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      hp₁ hK₁0
  have hconv_rate₁ : ∀ k : ℕ,
      blockMaxNorm w (x₁ k - 0) ≤
        (1 / 2 : ℝ) ^ ((k : ℝ) / ((1 + 1 + 1 : ℕ) : ℝ)) * blockMaxNorm w (x₁ 0 - 0) :=
    blockMaxNorm_le_rate_of_async hw hT hK₁0 hs₁_le hx₁
      hrate₁.1 hrate₁.2.1 hrate₁.2.2.2
  refine ⟨hx₀, blockMaxNorm_eq_weightedBlockMaxNorm_inv w x₀, hT, hp₁, htot₁,
    tendsto_fixedPoint_of_totallyAsync hw hT htot₁ hK₁0 hs₁_le hx₁, hconv_rate₁,
    fun {ε k} hε hk ↦ partiallyAsync_iteration_complexity hw hT hp₁ hK₁0 hs₁_le hx₁ hε hk,
    htot₂, tendsto_fixedPoint_of_totallyAsync hw hT htot₂ hK₂0 hs₂_le hx₂,
    blockMaxNorm_le_poly_of_linear_commDelay hw hT hK₂_univ hs₂_le (by norm_num) (by norm_num)
      (by norm_num) hs₂_lower hx₂⟩

end Witness

end Papers.arxiv_2109_04522
