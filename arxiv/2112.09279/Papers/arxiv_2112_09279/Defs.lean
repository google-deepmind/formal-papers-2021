module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Xavier Boix, Kimberly
   Villalobos Carballo, Dick den Hertog, "Robust Upper Bounds for Adversarial Training",
   arXiv:2112.09279 (v1), https://arxiv.org/abs/2112.09279. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

/-!
# Feed-Forward ReLU Networks, Matrix Splittings, and Empirical Risk Objectives

Core algebraic and architectural definitions for feed-forward ReLU neural networks under input
uncertainty (`arXiv:2112.09279v2`, Section 3), proved under standard Lean axioms:

1. **Coordinatewise ReLU, matrix positive/negative parts, Hadamard product, and unit box**:
   `reluScalar`, `reluVec`, `posPartMatrix`, `negPartMatrix`, `hadamard`, `unitBox`, and
   `signGate`, together with decomposition, convexity, compactness, and unit-box linear
   maximization identities.
2. **Feed-forward `L`-layer ReLU networks on `TauCeti.Neuromanifold.MLPSpec`**:
   `reluMLPSpec`, layerwise `preActivation`, `networkOutput`, continuity in the input vector,
   and the `nominalEmpiricalLoss` and `robustEmpiricalLoss` empirical training objectives.

## Main declarations

* `reluScalar`, `reluVec`, `posPartMatrix`, `negPartMatrix`, `hadamard`, `unitBox`, `signGate`,
  `sSup_dotProduct_hadamard_unitBox`: ReLU activations, nonnegative matrix splittings, Hadamard
  product, unit hypercube, and `[sign(z)]^+` linear maximization on `[0, 1]^n`.
* `reluMLPSpec`, `preActivation`, `networkOutput`, `continuous_networkOutput`,
  `nominalEmpiricalLoss`, `robustEmpiricalLoss`: canonical `L`-layer ReLU MLP carrier on
  `TauCeti.Neuromanifold.MLPSpec`, layerwise recurrences, continuity, and nominal/adversarial
  empirical training losses.

## Source correspondence

Corresponds to `robustness.tex` (`arXiv:2112.09279v2`), Section 3
(`sec:optimization-problem`, lines 201–220, Eqs. `eq:nominal` and `minmax-problem`) and algebraic
primitives used in Sections 4–5 and Appendices A–B.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2112_09279

open Matrix

/-! ### Scalar, vector, and matrix positive parts, Hadamard product, and unit box -/

/-- Continuity of a finite sum of continuous real-valued functions. -/
private theorem continuous_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i : ι, f i a) := by
  classical
  suffices ∀ s : Finset ι, Continuous (fun a ↦ ∑ i ∈ s, f i a) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have heq : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [heq]
    exact (hf i).add ih

/-- Scalar ReLU activation `t ↦ max t 0`. -/
def reluScalar (t : ℝ) : ℝ :=
  max t 0

/-- Unapplied definition of `reluScalar`. -/
theorem reluScalar_def : reluScalar = fun t ↦ max t 0 := by rfl

/-- Evaluation of `reluScalar`. -/
@[simp, grind =]
theorem reluScalar_apply (t : ℝ) : reluScalar t = max t 0 := by rfl

/-- `reluScalar` is nonnegative everywhere. -/
theorem reluScalar_nonneg (t : ℝ) : 0 ≤ reluScalar t := by
  rw [reluScalar_apply]
  exact le_max_right t 0

/-- `reluScalar` dominates the identity function. -/
theorem le_reluScalar (t : ℝ) : t ≤ reluScalar t := by
  rw [reluScalar_apply]
  exact le_max_left t 0

/-- `reluScalar` is continuous on `ℝ`. -/
theorem continuous_reluScalar : Continuous reluScalar := by
  rw [reluScalar_def]
  exact continuous_id.max continuous_const

/-- Coordinatewise ReLU map `[x]^+` on real vectors `ι → ℝ`. -/
def reluVec {ι : Type*} (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ max (x i) 0

/-- Definition of `reluVec`. -/
theorem reluVec_def {ι : Type*} (x : ι → ℝ) : reluVec x = fun i ↦ max (x i) 0 := by rfl

/-- Coordinatewise evaluation of `reluVec`. -/
@[simp, grind =]
theorem reluVec_apply {ι : Type*} (x : ι → ℝ) (i : ι) : reluVec x i = max (x i) 0 := by rfl

/-- Every coordinate of `reluVec x` is nonnegative. -/
theorem reluVec_nonneg {ι : Type*} (x : ι → ℝ) (i : ι) : 0 ≤ reluVec x i := by
  rw [reluVec_apply]
  exact le_max_right (x i) 0

/-- Every coordinate of `x` is bounded above by `reluVec x`. -/
theorem le_reluVec {ι : Type*} (x : ι → ℝ) (i : ι) : x i ≤ reluVec x i := by
  rw [reluVec_apply]
  exact le_max_left (x i) 0

/-- Decomposition `x = [x]^+ - [-x]^+` for real vectors. -/
theorem reluVec_sub_reluVec_neg {ι : Type*} (x : ι → ℝ) :
    reluVec x - reluVec (-x) = x := by
  ext i
  simp only [Pi.sub_apply, Pi.neg_apply, reluVec_apply]
  rcases le_total 0 (x i) with hi | hi
  · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), sub_zero]
  · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), zero_sub, neg_neg]

/-- `reluVec` is continuous for the product topology on `ι → ℝ`. -/
theorem continuous_reluVec {ι : Type*} : Continuous (reluVec (ι := ι)) := by
  refine continuous_pi fun i ↦ ?_
  simpa only [reluVec_apply] using (continuous_apply i).max continuous_const

/-- Entrywise positive part `[W]^+` of a real matrix `W`. -/
def posPartMatrix {m n : Type*} (W : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ max (W i j) 0

/-- Definition of `posPartMatrix`. -/
theorem posPartMatrix_def {m n : Type*} (W : Matrix m n ℝ) :
    posPartMatrix W = Matrix.of fun i j ↦ max (W i j) 0 := by rfl

/-- Entrywise evaluation of `posPartMatrix`. -/
@[simp, grind =]
theorem posPartMatrix_apply {m n : Type*} (W : Matrix m n ℝ) (i : m) (j : n) :
    posPartMatrix W i j = max (W i j) 0 := by rfl

/-- Every entry of `posPartMatrix W` is nonnegative. -/
theorem posPartMatrix_nonneg {m n : Type*} (W : Matrix m n ℝ) (i : m) (j : n) :
    0 ≤ posPartMatrix W i j := by
  rw [posPartMatrix_apply]
  exact le_max_right (W i j) 0

/-- Entrywise negative part `[-W]^+` of a real matrix `W`. -/
def negPartMatrix {m n : Type*} (W : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ max (-W i j) 0

/-- Definition of `negPartMatrix`. -/
theorem negPartMatrix_def {m n : Type*} (W : Matrix m n ℝ) :
    negPartMatrix W = Matrix.of fun i j ↦ max (-W i j) 0 := by rfl

/-- Entrywise evaluation of `negPartMatrix`. -/
@[simp, grind =]
theorem negPartMatrix_apply {m n : Type*} (W : Matrix m n ℝ) (i : m) (j : n) :
    negPartMatrix W i j = max (-W i j) 0 := by rfl

/-- Every entry of `negPartMatrix W` is nonnegative. -/
theorem negPartMatrix_nonneg {m n : Type*} (W : Matrix m n ℝ) (i : m) (j : n) :
    0 ≤ negPartMatrix W i j := by
  rw [negPartMatrix_apply]
  exact le_max_right (-W i j) 0

/-- Positive part of `-W` equals the negative part of `W`. -/
@[simp]
theorem posPartMatrix_neg {m n : Type*} (W : Matrix m n ℝ) :
    posPartMatrix (-W) = negPartMatrix W := by
  ext i j
  simp

/-- Negative part of `-W` equals the positive part of `W`. -/
@[simp]
theorem negPartMatrix_neg {m n : Type*} (W : Matrix m n ℝ) :
    negPartMatrix (-W) = posPartMatrix W := by
  ext i j
  simp

/-- `posPartMatrix` commutes with matrix transposition. -/
@[simp]
theorem posPartMatrix_transpose {m n : Type*} (W : Matrix m n ℝ) :
    (posPartMatrix W).transpose = posPartMatrix W.transpose := by
  ext i j
  simp

/-- `negPartMatrix` commutes with matrix transposition. -/
@[simp]
theorem negPartMatrix_transpose {m n : Type*} (W : Matrix m n ℝ) :
    (negPartMatrix W).transpose = negPartMatrix W.transpose := by
  ext i j
  simp

/-- Entrywise decomposition `[W]^+ - [-W]^+ = W` of a real matrix into nonnegative parts. -/
theorem posPartMatrix_sub_negPartMatrix {m n : Type*} (W : Matrix m n ℝ) :
    posPartMatrix W - negPartMatrix W = W := by
  ext i j
  simp only [Matrix.sub_apply, posPartMatrix_apply, negPartMatrix_apply]
  rcases le_total 0 (W i j) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

/-- Entrywise (Hadamard) product `u ⊙ v` of two real vectors. -/
def hadamard {ι : Type*} (u v : ι → ℝ) : ι → ℝ :=
  fun i ↦ u i * v i

/-- Definition of `hadamard`. -/
theorem hadamard_def {ι : Type*} (u v : ι → ℝ) :
    hadamard u v = fun i ↦ u i * v i := by rfl

/-- Coordinatewise evaluation of `hadamard`. -/
@[simp, grind =]
theorem hadamard_apply {ι : Type*} (u v : ι → ℝ) (i : ι) :
    hadamard u v i = u i * v i := by rfl

/-- Commutativity of the Hadamard product. -/
theorem hadamard_comm {ι : Type*} (u v : ι → ℝ) : hadamard u v = hadamard v u := by
  ext i
  simp [mul_comm]

/-- Shifting a Hadamard factor across `dotProduct`: `(u ⊙ v) ⬝ᵥ w = u ⬝ᵥ (v ⊙ w)`. -/
theorem dotProduct_hadamard_comm {ι : Type*} [Fintype ι] (u v w : ι → ℝ) :
    dotProduct (hadamard u v) w = dotProduct u (hadamard v w) := by
  simp only [dotProduct, hadamard_apply, mul_assoc]

/-- Coordinatewise unit hypercube `{s : ι → ℝ | ∀ i, 0 ≤ s i ∧ s i ≤ 1}`. -/
def unitBox (ι : Type*) : Set (ι → ℝ) :=
  {s | ∀ i, 0 ≤ s i ∧ s i ≤ 1}

/-- Definition of `unitBox`. -/
theorem unitBox_def (ι : Type*) : unitBox ι = {s | ∀ i, 0 ≤ s i ∧ s i ≤ 1} := by rfl

/-- Membership characterization for `unitBox`. -/
@[simp, grind =]
theorem mem_unitBox_iff {ι : Type*} {s : ι → ℝ} :
    s ∈ unitBox ι ↔ ∀ i, 0 ≤ s i ∧ s i ≤ 1 := by rfl

/-- The zero vector belongs to `unitBox ι`. -/
theorem zero_mem_unitBox (ι : Type*) : (0 : ι → ℝ) ∈ unitBox ι := by
  rw [mem_unitBox_iff]
  exact fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- `unitBox ι` is nonempty. -/
theorem nonempty_unitBox (ι : Type*) : (unitBox ι).Nonempty :=
  ⟨0, zero_mem_unitBox ι⟩

/-- `unitBox ι` is convex over `ℝ`. -/
theorem convex_unitBox (ι : Type*) : Convex ℝ (unitBox ι) := by
  have heq : unitBox ι = Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1 := by
    ext s
    simp only [mem_unitBox_iff, Set.mem_univ_pi, Set.mem_Icc]
  rw [heq]
  exact convex_pi fun _ _ ↦ convex_Icc 0 1

/-- `unitBox ι` is compact in the product topology. -/
theorem isCompact_unitBox (ι : Type*) : IsCompact (unitBox ι) := by
  have heq : unitBox ι = Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1 := by
    ext s
    simp only [mem_unitBox_iff, Set.mem_univ_pi, Set.mem_Icc]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Magnitude bound `|Real.sign t| ≤ 1`. -/
theorem abs_real_sign_le_one (t : ℝ) : |Real.sign t| ≤ 1 := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [Real.sign_of_neg ht]; norm_num
  · simp
  · rw [Real.sign_of_pos ht]; norm_num

/-- Product identity `Real.sign t * t = |t|`. -/
theorem real_sign_mul_self (t : ℝ) : Real.sign t * t = |t| := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [Real.sign_of_neg ht, abs_of_neg ht]; ring
  · simp
  · rw [Real.sign_of_pos ht, abs_of_pos ht]; ring

/-- Coordinatewise positive-sign gate `[sign(z)]^+` taking values in `{0, 1} ⊆ [0, 1]`. -/
noncomputable def signGate {ι : Type*} (z : ι → ℝ) : ι → ℝ :=
  fun i ↦ max (Real.sign (z i)) 0

/-- Definition of `signGate`. -/
theorem signGate_def {ι : Type*} (z : ι → ℝ) :
    signGate z = fun i ↦ max (Real.sign (z i)) 0 := by rfl

/-- Coordinatewise evaluation of `signGate`. -/
@[simp, grind =]
theorem signGate_apply {ι : Type*} (z : ι → ℝ) (i : ι) :
    signGate z i = max (Real.sign (z i)) 0 := by rfl

/-- `signGate z` always lies in `unitBox ι`. -/
theorem signGate_mem_unitBox {ι : Type*} (z : ι → ℝ) : signGate z ∈ unitBox ι := by
  rw [mem_unitBox_iff]
  intro i
  rw [signGate_apply]
  refine ⟨le_max_right _ _, max_le ?_ zero_le_one⟩
  exact (le_abs_self _).trans (abs_real_sign_le_one (z i))

/-- Scalar identity `t * [sign(t)]^+ = [t]^+`. -/
theorem mul_signGate_eq_max (t : ℝ) : t * max (Real.sign t) 0 = max t 0 := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [Real.sign_of_neg ht, max_eq_right (by norm_num), mul_zero, max_eq_right ht.le]
  · simp
  · rw [Real.sign_of_pos ht, max_eq_left zero_le_one, mul_one, max_eq_left ht.le]

/-- Vector identity `z ⊙ [sign(z)]^+ = [z]^+`. -/
theorem hadamard_signGate_eq_reluVec {ι : Type*} (z : ι → ℝ) :
    hadamard z (signGate z) = reluVec z := by
  ext i
  rw [hadamard_apply, signGate_apply, reluVec_apply]
  exact mul_signGate_eq_max (z i)

/-- Maximizing `(p ⊙ s) ⬝ᵥ z` over `s ∈ unitBox ι` for `p ≥ 0` yields `p ⬝ᵥ [z]^+`, attained at
`signGate z`. -/
theorem sSup_dotProduct_hadamard_unitBox {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (z : ι → ℝ) :
    sSup ((fun s : ι → ℝ ↦ dotProduct (hadamard p s) z) '' unitBox ι) =
      dotProduct p (reluVec z) := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨signGate z, signGate_mem_unitBox z, ?_⟩, ?_⟩
  · dsimp only
    rw [dotProduct_hadamard_comm, hadamard_comm, hadamard_signGate_eq_reluVec]
  · rintro _ ⟨s, hs, rfl⟩
    dsimp only
    rw [mem_unitBox_iff] at hs
    rw [dotProduct_hadamard_comm]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hp i)
    rcases le_total (z i) 0 with hzi | hzi
    · rw [reluVec_apply, max_eq_right hzi, hadamard_apply]
      exact mul_nonpos_of_nonneg_of_nonpos (hs i).1 hzi
    · rw [reluVec_apply, max_eq_left hzi, hadamard_apply]
      nlinarith [(hs i).2]

/-! ### Feed-forward `L`-layer ReLU neural networks on `TauCeti.Neuromanifold.MLPSpec` -/

/-- Canonical `L`-layer ReLU multilayer perceptron specification on
`TauCeti.Neuromanifold.MLPSpec`, with layer widths `r : Fin (L + 1) → ℕ` and hidden activation
`t ↦ max t 0` (affine output layer). -/
abbrev reluMLPSpec {L : ℕ} (r : Fin (L + 1) → ℕ) : TauCeti.Neuromanifold.MLPSpec ℝ L where
  width := r
  activation _ t := max t 0

/-- Structural definition of `reluMLPSpec`. -/
theorem reluMLPSpec_def {L : ℕ} (r : Fin (L + 1) → ℕ) :
    reluMLPSpec r = { width := r, activation := fun _ t ↦ max t 0 } := rfl

/-- Layer widths of `reluMLPSpec r` equal `r`. -/
theorem reluMLPSpec_width {L : ℕ} (r : Fin (L + 1) → ℕ) :
    (reluMLPSpec r).width = r := rfl

/-- Every hidden layer of `reluMLPSpec r` applies `t ↦ max t 0`. -/
theorem reluMLPSpec_activation {L : ℕ} (r : Fin (L + 1) → ℕ) (j : Fin (L - 1)) (t : ℝ) :
    (reluMLPSpec r).activation j t = max t 0 := rfl

/-- Pre-activation vector `z^{i+1}(θ, x) = W^{i+1} h_i(θ, x) + b^{i+1}` at layer `i : Fin L` of
the `L`-layer ReLU network `reluMLPSpec r`. -/
def preActivation {L : ℕ} (r : Fin (L + 1) → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (i : Fin L) : Fin (r i.succ) → ℝ :=
  (θ i).1 *ᵥ (reluMLPSpec r).evalPrefix θ x i.castSucc + (θ i).2

/-- Vector-level definition of `preActivation`. -/
theorem preActivation_def {L : ℕ} (r : Fin (L + 1) → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (i : Fin L) :
    preActivation r θ x i =
      (θ i).1 *ᵥ (reluMLPSpec r).evalPrefix θ x i.castSucc + (θ i).2 := by rfl

/-- Coordinatewise evaluation of `preActivation`. -/
theorem preActivation_apply {L : ℕ} (r : Fin (L + 1) → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (i : Fin L) (j : Fin (r i.succ)) :
    preActivation r θ x i j =
      ((θ i).1 *ᵥ (reluMLPSpec r).evalPrefix θ x i.castSucc) j + (θ i).2 j := by rfl

/-- First-layer pre-activation identity `z^1(θ, x) = W^1 x + b^1`. -/
@[simp]
theorem preActivation_zero {L : ℕ} (r : Fin (L + 2) → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) :
    preActivation r θ x 0 = (θ 0).1 *ᵥ x + (θ 0).2 := by
  rw [preActivation_def]
  congr 2
  exact (reluMLPSpec r).evalPrefix_zero θ x

/-- Hidden-layer prefix evaluation equals `reluVec` of `preActivation` whenever `i + 1 < L`. -/
theorem evalPrefix_succ_eq_reluVec_preActivation {L : ℕ} (r : Fin (L + 1) → ℕ)
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ) (i : Fin L) (hi : i.val + 1 < L) :
    (reluMLPSpec r).evalPrefix θ x i.succ = reluVec (preActivation r θ x i) := by
  ext j
  rw [TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ,
    (reluMLPSpec r).layerActivation_of_lt i hi]
  dsimp only [reluMLPSpec]
  rw [reluVec_apply, preActivation_apply]

/-- Recursive pre-activation relation `z^{i+2}(θ, x) = W^{i+2} [z^{i+1}(θ, x)]^+ + b^{i+2}`. -/
theorem preActivation_succ {L : ℕ} (r : Fin (L + 3) → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (i : Fin (L + 1)) :
    preActivation r θ x i.succ =
      (θ i.succ).1 *ᵥ reluVec (preActivation r θ x i.castSucc) + (θ i.succ).2 := by
  rw [preActivation_def]
  change (θ i.succ).1 *ᵥ (reluMLPSpec r).evalPrefix θ x i.castSucc.succ + (θ i.succ).2 = _
  rw [evalPrefix_succ_eq_reluVec_preActivation r θ x i.castSucc (by simp; omega)]

/-- Realized output `z^L(θ, x)` of the `L`-layer ReLU network `reluMLPSpec r`. -/
def networkOutput {L : ℕ} (r : Fin (L + 1) → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) : Fin (r (Fin.last L)) → ℝ :=
  (reluMLPSpec r).realize θ x

/-- Definition of `networkOutput` via `MLPSpec.realize`. -/
theorem networkOutput_def {L : ℕ} (r : Fin (L + 1) → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) :
    networkOutput r θ x = (reluMLPSpec r).realize θ x := by rfl

/-- Coordinatewise evaluation of `networkOutput`. -/
@[simp, grind =]
theorem networkOutput_apply {L : ℕ} (r : Fin (L + 1) → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) (k : Fin (r (Fin.last L))) :
    networkOutput r θ x k = (reluMLPSpec r).realize θ x k := by rfl

/-- For positive depth `L + 1`, the network output coincides with the final pre-activation
`z^{L+1}(θ, x)`. -/
theorem networkOutput_eq_preActivation_last {L : ℕ} (r : Fin (L + 2) → ℕ)
    (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ) :
    networkOutput r θ x = preActivation r θ x (Fin.last L) := by
  rw [networkOutput_def, TauCeti.Neuromanifold.MLPSpec.realize_succ, preActivation_def]

/-- Explicit two-layer (`L = 2`) expansion `z^2(θ, x) = W^2 [z^1(θ, x)]^+ + b^2`. -/
theorem networkOutput_two (r : Fin 3 → ℕ) (θ : (reluMLPSpec r).Parameters)
    (x : Fin (r 0) → ℝ) :
    networkOutput r θ x = (θ 1).1 *ᵥ reluVec (preActivation r θ x 0) + (θ 1).2 := by
  rw [networkOutput_eq_preActivation_last (L := 1) r θ x]
  change preActivation r θ x ((0 : Fin 1).succ) = _
  simpa using preActivation_succ (L := 0) r θ x 0

/-- Prefix evaluation of `reluMLPSpec r` at any layer `i` is continuous in the input `x`. -/
theorem continuous_evalPrefix {L : ℕ} (r : Fin (L + 1) → ℕ) (θ : (reluMLPSpec r).Parameters)
    (i : Fin (L + 1)) :
    Continuous (fun x : Fin (r 0) → ℝ ↦ (reluMLPSpec r).evalPrefix θ x i) := by
  induction i using Fin.induction with
  | zero =>
    have h0 : (fun x : Fin (r 0) → ℝ ↦ (reluMLPSpec r).evalPrefix θ x 0) = fun x ↦ x :=
      funext fun x ↦ (reluMLPSpec r).evalPrefix_zero θ x
    rw [h0]
    exact continuous_id'
  | succ i ih =>
    have hact : Continuous ((reluMLPSpec r).layerActivation i) := by
      by_cases hi : i.val + 1 < L
      · rw [(reluMLPSpec r).layerActivation_of_lt i hi]
        exact continuous_id.max continuous_const
      · rw [(reluMLPSpec r).layerActivation_of_val_add_one_eq i (by omega)]
        exact continuous_id
    refine continuous_pi fun j ↦ ?_
    simp only [TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ]
    refine hact.comp ?_
    refine Continuous.add ?_ continuous_const
    simp only [mulVec, dotProduct]
    exact continuous_sum_univ fun m ↦
      continuous_const.mul ((continuous_apply m).comp ih)

/-- Pre-activation at any layer `i` is continuous in the input `x`. -/
theorem continuous_preActivation {L : ℕ} (r : Fin (L + 1) → ℕ) (θ : (reluMLPSpec r).Parameters)
    (i : Fin L) :
    Continuous (fun x : Fin (r 0) → ℝ ↦ preActivation r θ x i) := by
  refine continuous_pi fun j ↦ ?_
  simp only [preActivation_apply, mulVec, dotProduct]
  refine Continuous.add ?_ continuous_const
  exact continuous_sum_univ fun m ↦
    continuous_const.mul ((continuous_apply m).comp (continuous_evalPrefix r θ i.castSucc))

/-- The realized output `networkOutput r θ` is continuous in the input `x`. -/
theorem continuous_networkOutput {L : ℕ} (r : Fin (L + 1) → ℕ)
    (θ : (reluMLPSpec r).Parameters) :
    Continuous (fun x : Fin (r 0) → ℝ ↦ networkOutput r θ x) := by
  have heq : (fun x : Fin (r 0) → ℝ ↦ networkOutput r θ x) =
      fun x ↦ (reluMLPSpec r).evalPrefix θ x (Fin.last L) := by
    ext x k
    rw [networkOutput_def, TauCeti.Neuromanifold.MLPSpec.realize_def]
  rw [heq]
  exact continuous_evalPrefix r θ (Fin.last L)

/-- Nominal empirical risk `(1 / N) ∑ₙ L(yₙ, z^L(θ, xₙ))` over a finite dataset of `N` labeled
samples (Eq. `eq:nominal`). -/
noncomputable def nominalEmpiricalLoss {L N : ℕ} {Y : Type*} (r : Fin (L + 1) → ℕ)
    (loss : Y → (Fin (r (Fin.last L)) → ℝ) → ℝ)
    (data : Fin N → (Fin (r 0) → ℝ) × Y)
    (θ : (reluMLPSpec r).Parameters) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, loss (data n).2 (networkOutput r θ (data n).1)

/-- Unapplied definition of `nominalEmpiricalLoss`. -/
theorem nominalEmpiricalLoss_def {L N : ℕ} {Y : Type*} (r : Fin (L + 1) → ℕ)
    (loss : Y → (Fin (r (Fin.last L)) → ℝ) → ℝ)
    (data : Fin N → (Fin (r 0) → ℝ) × Y) :
    nominalEmpiricalLoss r loss data =
      fun θ ↦ (N : ℝ)⁻¹ * ∑ n : Fin N, loss (data n).2 (networkOutput r θ (data n).1) := by rfl

/-- Evaluation of `nominalEmpiricalLoss`. -/
@[simp, grind =]
theorem nominalEmpiricalLoss_apply {L N : ℕ} {Y : Type*} (r : Fin (L + 1) → ℕ)
    (loss : Y → (Fin (r (Fin.last L)) → ℝ) → ℝ)
    (data : Fin N → (Fin (r 0) → ℝ) × Y) (θ : (reluMLPSpec r).Parameters) :
    nominalEmpiricalLoss r loss data θ =
      (N : ℝ)⁻¹ * ∑ n : Fin N, loss (data n).2 (networkOutput r θ (data n).1) := by rfl

/-- Worst-case adversarial empirical risk `(1 / N) ∑ₙ sup_{δ ∈ U} L(yₙ, z^L(θ, xₙ + δ))` over an
input uncertainty set `U` (Eq. `minmax-problem`). -/
noncomputable def robustEmpiricalLoss {L N : ℕ} {Y : Type*} (r : Fin (L + 1) → ℕ)
    (loss : Y → (Fin (r (Fin.last L)) → ℝ) → ℝ)
    (U : Set (Fin (r 0) → ℝ))
    (data : Fin N → (Fin (r 0) → ℝ) × Y)
    (θ : (reluMLPSpec r).Parameters) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N,
    sSup ((fun δ ↦ loss (data n).2 (networkOutput r θ ((data n).1 + δ))) '' U)

/-- Unapplied definition of `robustEmpiricalLoss`. -/
theorem robustEmpiricalLoss_def {L N : ℕ} {Y : Type*} (r : Fin (L + 1) → ℕ)
    (loss : Y → (Fin (r (Fin.last L)) → ℝ) → ℝ)
    (U : Set (Fin (r 0) → ℝ))
    (data : Fin N → (Fin (r 0) → ℝ) × Y) :
    robustEmpiricalLoss r loss U data = fun θ ↦ (N : ℝ)⁻¹ * ∑ n : Fin N,
      sSup ((fun δ ↦ loss (data n).2 (networkOutput r θ ((data n).1 + δ))) '' U) := by rfl

/-- Evaluation of `robustEmpiricalLoss`. -/
@[simp, grind =]
theorem robustEmpiricalLoss_apply {L N : ℕ} {Y : Type*} (r : Fin (L + 1) → ℕ)
    (loss : Y → (Fin (r (Fin.last L)) → ℝ) → ℝ)
    (U : Set (Fin (r 0) → ℝ))
    (data : Fin N → (Fin (r 0) → ℝ) × Y) (θ : (reluMLPSpec r).Parameters) :
    robustEmpiricalLoss r loss U data θ = (N : ℝ)⁻¹ * ∑ n : Fin N,
      sSup ((fun δ ↦ loss (data n).2 (networkOutput r θ ((data n).1 + δ))) '' U) := by rfl

end Papers.arxiv_2112_09279
