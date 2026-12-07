module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiyao Luo, Yilei Wang, Ke Yi, "Frequency
   Estimation in the Shuffle Model with (Almost) a Single Message", arXiv:2111.06833v1,
   https://arxiv.org/abs/2111.06833v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06833.BallsIntoBins
public import Papers.arxiv_2111_06833.UniversalHash
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Domain Shuffle Frequency Estimation Protocol (`P^FE1`)

This module formalizes Section 2.3 of Qiyao Luo, Yilei Wang, and Ke Yi,
*Frequency Estimation in the Shuffle Model with (Almost) a Single Message* (`arXiv:2111.06833v1`):
Algorithms 4 and 5 (`algo:lr-fe1`, `algo:a-fe1`), Lemma 2.5 (`lem:prife1`), Lemma 2.6
(`lem:accfe1`), and Lemma 2.7 (`lem:efffe1`) (`main.tex:342-446`).

It also proves the counterexample (`fe1_literal_allQueryTime_counterexample`) showing that
the literal upper bound `(q / b) (n + b · 32 ln(2/δ) / ε²)` in Lemma 2.7(3) (`main.tex:437, 445`)
is strictly exceeded at `B = q = 7, b = 3` (since `|X(u, v, w)|` can reach `⌈q / b⌉ = 3 > 7 / 3`),
paired with the exact formula and sharp repaired `⌈q / b⌉` upper bound.

## Main definitions

* `Papers.arxiv_2111_06833.fe1Rho`: expected blanket-noise count `ρ = (32 ln(2/δ)/ε²) (b / n)`.
* `Papers.arxiv_2111_06833.MsgFE1`: message type `[q - 1] × [q] × Z_b`.
* `Papers.arxiv_2111_06833.localRandomizerFE1OfRho`,
  `Papers.arxiv_2111_06833.localRandomizerFE1`: local randomizer `R^FE1` (Algorithm 4).
* `Papers.arxiv_2111_06833.honestShuffleFE1OfRho`, `Papers.arxiv_2111_06833.shuffleFE1`:
  shuffled mechanisms for an honest subset and all `n` users.
* `Papers.arxiv_2111_06833.analyzerFE1`: unbiased frequency analyzer `A^FE1` (Algorithm 5).
* `Papers.arxiv_2111_06833.protocolFE1`: full large-domain protocol `P^FE1`.
* `Papers.arxiv_2111_06833.fe1Alpha`: error bound `α` from Lemma 2.6.

## Main results

* `Papers.arxiv_2111_06833.fe1_differentiallyPrivate`: Lemma 2.5 (`lem:prife1`).
* `Papers.arxiv_2111_06833.fe1_unbiased`: unbiasedness `E[ĝ(x)] = g(x)`.
* `Papers.arxiv_2111_06833.fe1_accurate`: Lemma 2.6 (`lem:accfe1`).
* `Papers.arxiv_2111_06833.fe1_expectedMessages`, `Papers.arxiv_2111_06833.fe1_messageBits`,
  `Papers.arxiv_2111_06833.fe1_expectedSingleQueryTime`,
  `Papers.arxiv_2111_06833.fe1_expectedAllQueryTime_exact`,
  `Papers.arxiv_2111_06833.fe1_expectedAllQueryTime_le_ceil`: Lemma 2.7 (`lem:efffe1`).
* `Papers.arxiv_2111_06833.fe1_literal_allQueryTime_counterexample`: counterexample
  for the literal `q / b` factor in Lemma 2.7(3).
-/

open scoped ENNReal BigOperators

public section

namespace Papers.arxiv_2111_06833

/-! ### Parameters and message space for `P^FE1` -/

/-- Expected blanket-noise count per user `ρ = (32 ln(2 / δ) / ε²) (b / n)` (`main.tex:350`). -/
noncomputable def fe1Rho (b n : ℕ) (ε δ : ℝ) : ℝ :=
  (32 * Real.log (2 / δ) / ε ^ 2) * ((b : ℝ) / (n : ℝ))

/-- Nonnegativity of `fe1Rho` for `0 < ε` and `0 < δ < 1`. -/
theorem fe1Rho_nonneg (b n : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 ≤ fe1Rho b n ε δ := by
  rw [fe1Rho]
  have hlog : 0 < Real.log (2 / δ) :=
    Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  positivity

/-- Upper bound on `fe1Rho` when `b ≤ f * (ε² n / ln(2 / δ))`. -/
theorem fe1Rho_le_of_b_le {b n : ℕ} (hn : 0 < n) {ε δ f : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hb : (b : ℝ) ≤ f * (ε ^ 2 * (n : ℝ) / Real.log (2 / δ))) :
    fe1Rho b n ε δ ≤ 32 * f := by
  have hlog : 0 < Real.log (2 / δ) :=
    Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hfac_nn : 0 ≤ (32 * Real.log (2 / δ) / ε ^ 2) / (n : ℝ) := by positivity
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  calc fe1Rho b n ε δ
      = (b : ℝ) * ((32 * Real.log (2 / δ) / ε ^ 2) / (n : ℝ)) := by
        rw [fe1Rho]; ring
    _ ≤ (f * (ε ^ 2 * (n : ℝ) / Real.log (2 / δ))) *
          ((32 * Real.log (2 / δ) / ε ^ 2) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hb hfac_nn
    _ = 32 * f := by field_simp [hnR, hε.ne', hlog.ne']

/-- Fractional part `ρ - ⌊ρ⌋ ∈ [0, 1]` of a nonnegative real `ρ`. -/
noncomputable def fracPart (ρ : ℝ) : ℝ :=
  ρ - (Nat.floor ρ : ℝ)

theorem fracPart_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ fracPart ρ :=
  sub_nonneg.mpr (Nat.floor_le hρ)

theorem fracPart_le_one (ρ : ℝ) : fracPart ρ ≤ 1 := by
  have h := Nat.lt_floor_add_one ρ
  dsimp only [fracPart]
  linarith

/-- Message space `[q - 1] × [q] × Z_b` for `P^FE1` (`main.tex:357`). -/
abbrev MsgFE1 (q b : ℕ) : Type := HashKey q × Fin b

/-- Nonemptiness of `MsgFE1 q b` whenever `q` is prime and `NeZero b`. -/
theorem nonempty_msgFE1 {q b : ℕ} (hq : q.Prime) [NeZero b] : Nonempty (MsgFE1 q b) :=
  let ⟨k⟩ := nonempty_hashKey hq
  ⟨(k, ⟨0, NeZero.pos b⟩)⟩

/-- Cardinality of the message space `MsgFE1 q b` equals `(q - 1) * q * b`. -/
theorem card_msgFE1 (q b : ℕ) : Fintype.card (MsgFE1 q b) = (q - 1) * q * b := by
  simp [MsgFE1]

/-- Coordinate index type for one user's randomness in `R^FE1`:
1 real message (`Sum.inl 0`), `⌊ρ⌋` fixed blanket noises (`Sum.inr (Sum.inl j)`), and
1 Bernoulli(`ρ - ⌊ρ⌋`) optional blanket noise (`Sum.inr (Sum.inr 0)`). -/
abbrev UserIdxFE1 (k₀ : ℕ) : Type := Fin 1 ⊕ Fin k₀ ⊕ Fin 1

/-- Joint index type for all `n` users' draws in `S ∘ (R^FE1)^n`. -/
abbrev AllIdxFE1 (n k₀ : ℕ) : Type := Fin n ⊕ (Fin n × Fin k₀) ⊕ Fin n

/-! ### Algorithms 4 & 5 (`algo:lr-fe1`, `algo:a-fe1`) -/

/-- Per-coordinate distribution for a single user in `R^FE1` with parameter `ρ ≥ 0`. -/
noncomputable def userCoordFE1 {B : ℕ} (q b : ℕ) [NeZero b]
    [Nonempty (HashKey q)] (ρ : ℝ) (hρ : 0 ≤ ρ) (x : Fin B) :
    UserIdxFE1 (Nat.floor ρ) → PMF (Option (MsgFE1 q b))
  | Sum.inl _ =>
    (Cslib.Probability.PMF.uniformOfFintype (HashKey q)).map fun k ↦ some (k, hashEval q b k x)
  | Sum.inr (Sum.inl _) =>
    (Cslib.Probability.PMF.uniformOfFintype (MsgFE1 q b)).map some
  | Sum.inr (Sum.inr _) =>
    optionalUniformPMF (MsgFE1 q b) (fracPart ρ) (fracPart_nonneg hρ) (fracPart_le_one ρ)

/-- Raw per-user product distribution for `R^FE1` with parameter `ρ ≥ 0`. -/
noncomputable def userRawPMF {B : ℕ} (q b : ℕ) [NeZero b]
    [Nonempty (HashKey q)] (ρ : ℝ) (hρ : 0 ≤ ρ) (x : Fin B) :
    PMF (UserIdxFE1 (Nat.floor ρ) → Option (MsgFE1 q b)) :=
  Cslib.Probability.PMF.pi (userCoordFE1 q b ρ hρ x)

/-- Convert one user's raw draws into the multiset of messages sent to the shuffler. -/
def userToMultiset {q b k₀ : ℕ} (u : UserIdxFE1 k₀ → Option (MsgFE1 q b)) :
    Multiset (MsgFE1 q b) :=
  ∑ t : UserIdxFE1 k₀, optionToMultiset (u t)

/-- Parametric local randomizer `R^FE1` for any blanket-noise rate `ρ ≥ 0`
(Algorithm 4, `algo:lr-fe1`, `main.tex:353-371`). -/
noncomputable def localRandomizerFE1OfRho {B : ℕ} (q b : ℕ) [NeZero b]
    [Nonempty (HashKey q)] (ρ : ℝ) (hρ : 0 ≤ ρ) (x : Fin B) :
    PMF (Multiset (MsgFE1 q b)) :=
  (userRawPMF q b ρ hρ x).map userToMultiset

/-- Shuffled multiset produced by a subset `H ⊆ Fin n` of honest users each running
`localRandomizerFE1OfRho` at blanket-noise rate `ρ ≥ 0`. -/
noncomputable def honestShuffleFE1OfRho {B n : ℕ} (q b : ℕ) [NeZero b]
    [Nonempty (HashKey q)] (H : Finset (Fin n)) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (D : Fin n → Fin B) : PMF (Multiset (MsgFE1 q b)) :=
  (Cslib.Probability.PMF.pi fun i : H ↦ userRawPMF q b ρ hρ (D i.1)).map
    fun U ↦ ∑ i : H, userToMultiset (U i)

/-- Standard local randomizer `R^FE1` with `ρ = fe1Rho b n ε δ` (Algorithm 4, `algo:lr-fe1`). -/
noncomputable def localRandomizerFE1 {B : ℕ} (q b n : ℕ) [NeZero b]
    [Nonempty (HashKey q)] (ε δ : ℝ) (hρ : 0 ≤ fe1Rho b n ε δ) (x : Fin B) :
    PMF (Multiset (MsgFE1 q b)) :=
  localRandomizerFE1OfRho q b (fe1Rho b n ε δ) hρ x

/-- Shuffled mechanism `S ∘ (R^FE1)^n` (`main.tex:389`). -/
noncomputable def shuffleFE1 {B : ℕ} (q b n : ℕ) [NeZero b]
    [Nonempty (HashKey q)] (ε δ : ℝ) (hρ : 0 ≤ fe1Rho b n ε δ) :
    (Fin n → Fin B) → PMF (Multiset (MsgFE1 q b)) :=
  shuffleMechanism (localRandomizerFE1 q b n ε δ hρ)

/-- Analyzer `A^FE1` (Algorithm 5, `algo:a-fe1`, `main.tex:376-385`):
counts tuples `(u, v, w) ∈ T` with `h_{u,v}(x) = w` and applies bias correction
`ĝ(x) = (X - n ρ / b - n p_col) / (1 - p_col)`. -/
noncomputable def analyzerFE1 {B : ℕ} (q b n : ℕ) [NeZero b]
    (ε δ : ℝ) (T : Multiset (MsgFE1 q b)) (x : Fin B) : ℝ :=
  let X : ℕ := (T.filter fun m ↦ hashEval q b m.1 x = m.2).card
  ((X : ℝ) - (n : ℝ) * fe1Rho b n ε δ / (b : ℝ) - (n : ℝ) * pCol q b) / (1 - pCol q b)

/-- Full large-domain frequency estimation protocol `P^FE1 = (R^FE1, S, A^FE1)`. -/
noncomputable def protocolFE1 (B q b n : ℕ) [NeZero b]
    [Nonempty (HashKey q)] (ε δ : ℝ) (hρ : 0 ≤ fe1Rho b n ε δ)
    (D : Fin n → Fin B) : PMF (Fin B → ℝ) :=
  (shuffleFE1 q b n ε δ hρ D).map fun T x ↦ analyzerFE1 q b n ε δ T x

/-- Accuracy error bound `α` for `P^FE1` from Lemma 2.6 (`main.tex:398`). -/
noncomputable def fe1Alpha (B b n : ℕ) (ε δ β : ℝ) : ℝ :=
  2 * max (3 * Real.log (2 * (B : ℝ) / β))
    (Real.sqrt (3 * Real.log (2 * (B : ℝ) / β) *
      ((n : ℝ) / (b : ℝ) + 32 * Real.log (2 / δ) / ε ^ 2)))

/-- Upper bound separating the logarithmic and square-root terms of `fe1Alpha`. -/
theorem fe1Alpha_le_add {B b n : ℕ} (hB : 0 < B) {ε δ β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    fe1Alpha B b n ε δ β ≤
      6 * Real.log (2 * (B : ℝ) / β) +
        2 * Real.sqrt (3 * Real.log (2 * (B : ℝ) / β) *
          ((n : ℝ) / (b : ℝ) + 32 * Real.log (2 / δ) / ε ^ 2)) := by
  rw [fe1Alpha]
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hlog : 0 ≤ Real.log (2 * (B : ℝ) / β) :=
    Real.log_nonneg ((one_le_div hβ0).mpr (by linarith))
  have hsqrt_nn : 0 ≤ Real.sqrt (3 * Real.log (2 * (B : ℝ) / β) *
      ((n : ℝ) / (b : ℝ) + 32 * Real.log (2 / δ) / ε ^ 2)) := Real.sqrt_nonneg _
  have hmax : max (3 * Real.log (2 * (B : ℝ) / β))
      (Real.sqrt (3 * Real.log (2 * (B : ℝ) / β) *
        ((n : ℝ) / (b : ℝ) + 32 * Real.log (2 / δ) / ε ^ 2))) ≤
      3 * Real.log (2 * (B : ℝ) / β) +
      Real.sqrt (3 * Real.log (2 * (B : ℝ) / β) *
        ((n : ℝ) / (b : ℝ) + 32 * Real.log (2 / δ) / ε ^ 2)) :=
    max_le (le_add_of_nonneg_right hsqrt_nn) (le_add_of_nonneg_left (by positivity))
  linarith

/-- Monotonicity of `fe1Alpha` with respect to an upper bound `M` on `n / b + 32 ln(2 / δ) / ε²`.
-/
theorem fe1Alpha_le_of_sum_le {B b n : ℕ} (hB : 0 < B) {ε δ β M : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hM : (n : ℝ) / (b : ℝ) + 32 * Real.log (2 / δ) / ε ^ 2 ≤ M) :
    fe1Alpha B b n ε δ β ≤
      2 * max (3 * Real.log (2 * (B : ℝ) / β))
        (Real.sqrt (3 * Real.log (2 * (B : ℝ) / β) * M)) := by
  rw [fe1Alpha]
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hlog : 0 ≤ Real.log (2 * (B : ℝ) / β) :=
    Real.log_nonneg ((one_le_div hβ0).mpr (by linarith))
  gcongr

/-! ### Flattened product distribution across all `n` users -/

/-- Per-coordinate distribution on `AllIdxFE1 n ⌊ρ⌋` across all `n` users. -/
noncomputable def allCoordFE1 {B n : ℕ} (q b : ℕ) [NeZero b]
    [Nonempty (HashKey q)] (ρ : ℝ) (hρ : 0 ≤ ρ) (D : Fin n → Fin B) :
    AllIdxFE1 n (Nat.floor ρ) → PMF (Option (MsgFE1 q b))
  | Sum.inl i =>
    (Cslib.Probability.PMF.uniformOfFintype (HashKey q)).map fun k ↦ some (k, hashEval q b k (D i))
  | Sum.inr (Sum.inl _) =>
    (Cslib.Probability.PMF.uniformOfFintype (MsgFE1 q b)).map some
  | Sum.inr (Sum.inr _) =>
    optionalUniformPMF (MsgFE1 q b) (fracPart ρ) (fracPart_nonneg hρ) (fracPart_le_one ρ)

/-- Flattened joint product distribution across all `n` users' draws. -/
noncomputable def allRawPMF {B n : ℕ} (q b : ℕ) [NeZero b]
    [Nonempty (HashKey q)] (ρ : ℝ) (hρ : 0 ≤ ρ) (D : Fin n → Fin B) :
    PMF (AllIdxFE1 n (Nat.floor ρ) → Option (MsgFE1 q b)) :=
  Cslib.Probability.PMF.pi (allCoordFE1 q b ρ hρ D)

/-- Convert a flattened joint outcome into the shuffled multiset of messages. -/
def allToMultiset {q b n k₀ : ℕ} (ω : AllIdxFE1 n k₀ → Option (MsgFE1 q b)) :
    Multiset (MsgFE1 q b) :=
  ∑ idx : AllIdxFE1 n k₀, optionToMultiset (ω idx)

/-! ### Auxiliary `Multiset` and `PMF.pi` helpers -/

private theorem multiset_filter_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → Multiset α)
    (p : α → Prop) [DecidablePred p] :
    (∑ i ∈ s, f i).filter p = ∑ i ∈ s, (f i).filter p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.filter_add, ih]

private theorem multiset_map_finset_sum {ι α β : Type*} (s : Finset ι) (f : ι → Multiset α)
    (g : α → β) :
    (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]

/-- Equivalence flattening `Fin n × UserIdxFE1 k₀` to `AllIdxFE1 n k₀`. -/
private def flattenIdxEquiv (n k₀ : ℕ) : Fin n × UserIdxFE1 k₀ ≃ AllIdxFE1 n k₀ :=
  { toFun := fun p ↦ match p.2 with
      | Sum.inl _ => Sum.inl p.1
      | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl (p.1, j))
      | Sum.inr (Sum.inr _) => Sum.inr (Sum.inr p.1)
    invFun := fun idx ↦ match idx with
      | Sum.inl i => (i, Sum.inl 0)
      | Sum.inr (Sum.inl (i, j)) => (i, Sum.inr (Sum.inl j))
      | Sum.inr (Sum.inr i) => (i, Sum.inr (Sum.inr 0))
    left_inv := fun ⟨i, t⟩ ↦ by
      cases t with
      | inl z => exact Prod.ext rfl (congrArg Sum.inl (Subsingleton.elim _ _))
      | inr t' => cases t' with
        | inl j => rfl
        | inr z => exact Prod.ext rfl (congrArg (Sum.inr ∘ Sum.inr) (Subsingleton.elim _ _))
    right_inv := fun idx ↦ by
      cases idx with
      | inl i => rfl
      | inr idx' => cases idx' with
        | inl ij => rfl
        | inr i => rfl }

/-- Reindexing an independent product PMF along an equivalence. -/
private theorem pi_map_equiv {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂] [Finite α]
    (e : ι₁ ≃ ι₂) (p : ι₂ → PMF α) :
    (Cslib.Probability.PMF.pi fun i ↦ p (e i)).map (fun f j ↦ f (e.symm j)) =
      Cslib.Probability.PMF.pi p := by
  let eFun : (ι₁ → α) ≃ (ι₂ → α) :=
    { toFun := fun f j ↦ f (e.symm j)
      invFun := fun g i ↦ g (e i)
      left_inv := fun f ↦ funext fun i ↦ by simp
      right_inv := fun g ↦ funext fun j ↦ by simp }
  ext g
  change ((Cslib.Probability.PMF.pi fun i ↦ p (e i)).map eFun) g = _
  rw [Cslib.Probability.PMF.map_equiv_apply]
  simp only [Cslib.Probability.PMF.pi_apply, eFun]
  exact Fintype.prod_equiv e (fun i ↦ p (e i) (g (e i))) (fun j ↦ p j (g j)) fun _ ↦ rfl

/-- Flattening a nested `PMF.pi` over `ι` and `κ` into a single `PMF.pi` over `ι × κ`. -/
private theorem pi_pi_map_uncurry {ι κ α : Type*} [Fintype ι] [Fintype κ] [Finite α]
    (p : ι → κ → PMF α) :
    (Cslib.Probability.PMF.pi fun i ↦ Cslib.Probability.PMF.pi fun j ↦ p i j).map
      Function.uncurry = Cslib.Probability.PMF.pi fun ij : ι × κ ↦ p ij.1 ij.2 := by
  let eFun : (ι → κ → α) ≃ (ι × κ → α) := Equiv.curry ι κ α |>.symm
  ext g
  change ((Cslib.Probability.PMF.pi fun i ↦ Cslib.Probability.PMF.pi fun j ↦ p i j).map eFun) g = _
  rw [Cslib.Probability.PMF.map_equiv_apply]
  simp only [Cslib.Probability.PMF.pi_apply, Fintype.prod_prod_type, eFun]
  rfl

/-- Exact bridge: `shuffleMechanism (localRandomizerFE1OfRho ...)` equals the pushforward of
`allRawPMF` via `allToMultiset`. -/
theorem shuffleFE1OfRho_eq_map_allRawPMF {B n : ℕ} (q b : ℕ) [NeZero b]
    [Nonempty (HashKey q)] (ρ : ℝ) (hρ : 0 ≤ ρ) (D : Fin n → Fin B) :
    shuffleMechanism (localRandomizerFE1OfRho q b ρ hρ) D =
      (allRawPMF q b ρ hρ D).map allToMultiset := by
  have hshuf : shuffleMechanism (localRandomizerFE1OfRho q b ρ hρ) D =
      shuffleMechanism (fun x ↦ (userRawPMF q b ρ hρ x).map userToMultiset) D := rfl
  rw [hshuf, shuffleMechanism_of_map]
  set k₀ := Nat.floor ρ
  let e := flattenIdxEquiv n k₀
  have hcoord : ∀ p : Fin n × UserIdxFE1 k₀,
      userCoordFE1 q b ρ hρ (D p.1) p.2 = allCoordFE1 q b ρ hρ D (e p) := by
    rintro ⟨i, t⟩
    cases t with
    | inl z => rfl
    | inr t' => cases t' with
      | inl j => rfl
      | inr z => rfl
  have hflat : (Cslib.Probability.PMF.pi fun i : Fin n ↦ userRawPMF q b ρ hρ (D i)).map
      (fun u idx ↦ Function.uncurry u (e.symm idx)) = allRawPMF q b ρ hρ D := by
    change (Cslib.Probability.PMF.pi fun i : Fin n ↦ userRawPMF q b ρ hρ (D i)).map
      ((fun f idx ↦ f (e.symm idx)) ∘ Function.uncurry) = _
    rw [← PMF.map_comp]
    have h1 : (Cslib.Probability.PMF.pi fun i : Fin n ↦ userRawPMF q b ρ hρ (D i)).map
        Function.uncurry =
        Cslib.Probability.PMF.pi fun p : Fin n × UserIdxFE1 k₀ ↦
          allCoordFE1 q b ρ hρ D (e p) := by
      have h' := pi_pi_map_uncurry (fun (i : Fin n) (t : UserIdxFE1 k₀) ↦
        userCoordFE1 q b ρ hρ (D i) t)
      refine h'.trans ?_
      congr 1
      funext p
      exact hcoord p
    rw [h1]
    exact pi_map_equiv e (allCoordFE1 q b ρ hρ D)
  rw [← hflat, PMF.map_comp]
  congr 1
  funext u
  simp only [Function.comp_apply, allToMultiset, userToMultiset]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  simp [Function.uncurry]

/-! ### Lemma 2.5 (`lem:prife1`) and general subset privacy reduction -/

/-- Equivalence between `MsgFE1 q b` and `Fin ((q - 1) * q * b)`. -/
private noncomputable def msgFE1Equiv (q b : ℕ) : MsgFE1 q b ≃ Fin ((q - 1) * q * b) :=
  Fintype.equivFinOfCardEq (card_msgFE1 q b)

/-- Special bin subset `S_x = {(u, v, h_{u,v}(x)) | (u, v) ∈ [q - 1] × [q]}` of size `(q - 1) q`
inside `Fin ((q - 1) * q * b)`. -/
private noncomputable def specialBinSet {B : ℕ} (q b : ℕ) [NeZero b] (x : Fin B) :
    {S : Finset (Fin ((q - 1) * q * b)) // S.card = (q - 1) * q} := by
  refine ⟨Finset.univ.image fun k : HashKey q ↦ msgFE1Equiv q b (k, hashEval q b k x), ?_⟩
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_univ, card_hashKey]
  · intro k₁ k₂ h
    exact congrArg Prod.fst ((msgFE1Equiv q b).injective h)

/-- Factoring a product over `(Unit ⊕ κ) ⊕ ν` into three independent stages and summing multisets.
-/
private theorem pi_three_way_sum {κ ν α : Type*} [Fintype κ] [Fintype ν] [Finite α]
    (p : (Unit ⊕ κ) ⊕ ν → PMF (Option α)) :
    (Cslib.Probability.PMF.pi p).map (fun ω ↦ ∑ s, optionToMultiset (ω s)) =
      (p (Sum.inl (Sum.inl ()))).bind fun r0 ↦
        (Cslib.Probability.PMF.pi fun idx : ν ↦ p (Sum.inr idx)).bind fun ωN ↦
          ((Cslib.Probability.PMF.pi fun j : κ ↦ p (Sum.inl (Sum.inr j))).map
            fun ωO ↦ ∑ j : κ, optionToMultiset (ωO j)).map
              fun R ↦ R + (optionToMultiset r0 + ∑ idx : ν, optionToMultiset (ωN idx)) := by
  have hfactor :
      Cslib.Probability.PMF.pi p =
        (p (Sum.inl (Sum.inl ()))).bind fun r0 ↦
          (Cslib.Probability.PMF.pi fun idx : ν ↦ p (Sum.inr idx)).bind fun ωN ↦
            (Cslib.Probability.PMF.pi fun j : κ ↦ p (Sum.inl (Sum.inr j))).map fun ωO s ↦
              match s with
              | Sum.inl (Sum.inl ()) => r0
              | Sum.inl (Sum.inr j) => ωO j
              | Sum.inr idx => ωN idx := by
    ext ω
    simp only [Cslib.Probability.PMF.pi_apply, Fintype.prod_sum_type, Fintype.prod_unique,
      PMF.bind_apply, PMF.map_apply]
    rw [tsum_eq_single (ω (Sum.inl (Sum.inl ())))]
    · rw [tsum_eq_single (fun idx ↦ ω (Sum.inr idx))]
      · rw [tsum_eq_single (fun j ↦ ω (Sum.inl (Sum.inr j)))]
        · have hfun : ω = fun s ↦ match s with
              | Sum.inl (Sum.inl ()) => ω (Sum.inl (Sum.inl ()))
              | Sum.inl (Sum.inr j) => ω (Sum.inl (Sum.inr j))
              | Sum.inr idx => ω (Sum.inr idx) := by
            funext s
            cases s with
            | inl u => cases u with
              | inl z => cases z; rfl
              | inr j => rfl
            | inr idx => rfl
          simp only [ite_eq_left hfun]
          ring
        · intro ωO hne
          refine ite_eq_right fun heq ↦ hne (funext fun j ↦ ?_)
          simpa using (congrFun heq (Sum.inl (Sum.inr j))).symm
      · intro ωN hne
        rw [tsum_eq_zero_iff.mpr, mul_zero]
        intro ωO
        refine ite_eq_right fun heq ↦ hne (funext fun idx ↦ ?_)
        simpa using (congrFun heq (Sum.inr idx)).symm
    · intro r0 hne
      rw [tsum_eq_zero_iff.mpr, mul_zero]
      intro ωN
      rw [tsum_eq_zero_iff.mpr, mul_zero]
      intro ωO
      refine ite_eq_right fun heq ↦ hne ?_
      simpa using (congrFun heq (Sum.inl (Sum.inl ()))).symm
  rw [hfactor]
  simp only [PMF.map_bind, PMF.map_comp]
  congr 1; funext r0; congr 1; funext ωN; congr 1; funext ωO
  simp only [Function.comp_apply, Fintype.sum_sum_type, Fintype.sum_unique]
  abel

/-- General privacy reduction for a subset `H ⊆ Fin n` of honest users running
`localRandomizerFE1OfRho` at blanket-noise rate `ρ ≥ 0`: if `|H| * ρ ≥ (32 ln(2/δ) / ε²) * b`,
then replacing any single honest user `i₀ ∈ H`'s input yields `(ε, δ)`-close shuffled distributions
(used for both Lemma 2.5 and Robust Shuffle-DP, `main.tex:387-394, 488`). -/
theorem fe1_honestSubset_differentiallyPrivate {B n : ℕ} {q b : ℕ}
    (hq : q.Prime) [NeZero b] [Nonempty (HashKey q)]
    {ρ ε δ : ℝ} (hρ : 0 ≤ ρ) (hε0 : 0 < ε) (hε3 : ε ≤ 3) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (H : Finset (Fin n)) (hH_noise : (32 * Real.log (2 / δ) / ε ^ 2) * (b : ℝ) ≤ (H.card : ℝ) * ρ)
    (i₀ : Fin n) (hi₀ : i₀ ∈ H)
    (D D' : Fin n → Fin B) (hagree : ∀ i ∈ H, i ≠ i₀ → D i = D' i)
    (extra : PMF (Multiset (MsgFE1 q b))) :
    ∀ E : Set (Multiset (MsgFE1 q b)),
      ((honestShuffleFE1OfRho q b H ρ hρ D).bind fun M ↦ extra.map (M + ·)).toOuterMeasure E ≤
      ENNReal.ofReal (Real.exp ε) *
        ((honestShuffleFE1OfRho q b H ρ hρ D').bind fun M ↦ extra.map (M + ·)).toOuterMeasure E +
      ENNReal.ofReal δ := by
  classical
  have : Nonempty (MsgFE1 q b) := nonempty_msgFE1 hq
  set m : ℕ := (q - 1) * q * b
  set s : ℕ := (q - 1) * q
  set k₀ : ℕ := Nat.floor ρ
  have hs_pos : 0 < s := mul_pos (Nat.sub_pos_of_lt hq.one_lt) hq.pos
  have hm_pos : 0 < m := mul_pos hs_pos (NeZero.pos b)
  have : NeZero m := ⟨hm_pos.ne'⟩
  let eMsg : MsgFE1 q b ≃ Fin m := msgFE1Equiv q b
  let eH : H ≃ Fin H.card := (H.orderIsoOfFin rfl).toEquiv.symm
  let otherReal (F : Fin n → Fin B) : PMF (Multiset (MsgFE1 q b)) :=
    (Cslib.Probability.PMF.pi fun i : H.erase i₀ ↦
      Cslib.Probability.PMF.uniformOfFintype (HashKey q)).map fun ks ↦
        ∑ i : H.erase i₀, {(ks i, hashEval q b (ks i) (F i.1))}
  have hother_eq : otherReal D = otherReal D' := by
    dsimp only [otherReal]
    congr 1
    funext ks
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := Finset.mem_erase.mp i.2
    rw [hagree i.1 hi.2 hi.1]
  have hdecomp : ∀ F : Fin n → Fin B,
      honestShuffleFE1OfRho q b H ρ hρ F =
        (bibMechanism m s (H.card * k₀) H.card (fracPart ρ)
          (fracPart_nonneg hρ) (fracPart_le_one ρ) hs_pos
          (specialBinSet q b (F i₀))).bind fun W ↦
            (otherReal F).map fun R ↦ R + W.map eMsg.symm := by
    intro F
    rw [honestShuffleFE1OfRho]
    let eNoiseLeft : H × Fin k₀ ≃ Fin (H.card * k₀) :=
      (Equiv.prodCongr eH (.refl _)).trans finProdFinEquiv
    let eRealSplit : H ≃ Unit ⊕ H.erase i₀ :=
      { toFun := fun i ↦ if h : i.1 = i₀ then Sum.inl ()
          else Sum.inr ⟨i.1, Finset.mem_erase.mpr ⟨h, i.2⟩⟩
        invFun := fun s ↦ match s with
          | Sum.inl () => ⟨i₀, hi₀⟩
          | Sum.inr j => ⟨j.1, (Finset.mem_erase.mp j.2).2⟩
        left_inv := fun i ↦ by
          by_cases h : i.1 = i₀
          · simp [h, Subtype.ext_iff]
          · simp [h]
        right_inv := fun s ↦ by
          cases s with
          | inl u => simp
          | inr j =>
            have hne : j.1 ≠ i₀ := (Finset.mem_erase.mp j.2).1
            simp [hne] }
    let eAll : H × UserIdxFE1 k₀ ≃ (Unit ⊕ H.erase i₀) ⊕ (Fin (H.card * k₀) ⊕ Fin H.card) :=
      { toFun := fun p ↦ match p.2 with
          | Sum.inl _ => Sum.inl (eRealSplit p.1)
          | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl (eNoiseLeft (p.1, j)))
          | Sum.inr (Sum.inr _) => Sum.inr (Sum.inr (eH p.1))
        invFun := fun s ↦ match s with
          | Sum.inl u => (eRealSplit.symm u, Sum.inl 0)
          | Sum.inr (Sum.inl t) => ((eNoiseLeft.symm t).1, Sum.inr (Sum.inl (eNoiseLeft.symm t).2))
          | Sum.inr (Sum.inr r) => (eH.symm r, Sum.inr (Sum.inr 0))
        left_inv := fun ⟨i, t⟩ ↦ by
          cases t with
          | inl z => simp [Subsingleton.elim z 0]
          | inr t' => cases t' with
            | inl j => simp
            | inr z => simp [Subsingleton.elim z 0]
        right_inv := fun s ↦ by
          cases s with
          | inl u => simp
          | inr s' => cases s' with
            | inl t => simp
            | inr r => simp }
    let splitCoord :
        (Unit ⊕ H.erase i₀) ⊕ (Fin (H.card * k₀) ⊕ Fin H.card) → PMF (Option (MsgFE1 q b))
      | Sum.inl (Sum.inl ()) =>
        (Cslib.Probability.PMF.uniformOfFintype (HashKey q)).map fun k ↦
          some (k, hashEval q b k (F i₀))
      | Sum.inl (Sum.inr j) =>
        (Cslib.Probability.PMF.uniformOfFintype (HashKey q)).map fun k ↦
          some (k, hashEval q b k (F j.1))
      | Sum.inr (Sum.inl _) =>
        (Cslib.Probability.PMF.uniformOfFintype (MsgFE1 q b)).map some
      | Sum.inr (Sum.inr _) =>
        optionalUniformPMF (MsgFE1 q b) (fracPart ρ) (fracPart_nonneg hρ) (fracPart_le_one ρ)
    have hcoord_eq : ∀ p : H × UserIdxFE1 k₀,
        userCoordFE1 q b ρ hρ (F p.1.1) p.2 = splitCoord (eAll p) := by
      rintro ⟨i, t⟩
      cases t with
      | inl z =>
        dsimp only [userCoordFE1, eAll, eRealSplit]
        by_cases h : i.1 = i₀
        · simp [h, splitCoord]
        · simp [h, splitCoord]
      | inr t' => cases t' with
        | inl j => rfl
        | inr z => rfl
    have hflat :
        (Cslib.Probability.PMF.pi fun i : H ↦ userRawPMF q b ρ hρ (F i.1)).map
          (fun U ↦ ∑ i : H, userToMultiset (U i)) =
        (Cslib.Probability.PMF.pi splitCoord).map
          (fun ω ↦ ∑ s, optionToMultiset (ω s)) := by
      have h1 :
          (Cslib.Probability.PMF.pi fun i : H ↦ userRawPMF q b ρ hρ (F i.1)).map
            (fun U s ↦ Function.uncurry U (eAll.symm s)) =
          Cslib.Probability.PMF.pi splitCoord := by
        change (Cslib.Probability.PMF.pi fun i : H ↦ userRawPMF q b ρ hρ (F i.1)).map
          ((fun f s ↦ f (eAll.symm s)) ∘ Function.uncurry) = _
        rw [← PMF.map_comp]
        have hu : (Cslib.Probability.PMF.pi fun i : H ↦ userRawPMF q b ρ hρ (F i.1)).map
            Function.uncurry =
            Cslib.Probability.PMF.pi fun p : H × UserIdxFE1 k₀ ↦ splitCoord (eAll p) := by
          have h' := pi_pi_map_uncurry (fun (i : H) (t : UserIdxFE1 k₀) ↦
            userCoordFE1 q b ρ hρ (F i.1) t)
          refine h'.trans ?_
          congr 1
          funext p
          exact hcoord_eq p
        rw [hu]
        exact pi_map_equiv eAll splitCoord
      rw [← h1, PMF.map_comp]
      congr 1
      funext U
      simp only [Function.comp_apply, userToMultiset]
      rw [← Equiv.sum_comp eAll, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      simp [Function.uncurry]
    have hreal0_eq :
        (Cslib.Probability.PMF.uniformOfFinset (specialBinSet q b (F i₀)).1
          (Finset.card_pos.mp (by rw [(specialBinSet q b (F i₀)).2]; exact hs_pos))).map
            (fun y ↦ some (eMsg.symm y)) = splitCoord (Sum.inl (Sum.inl ())) := by
      let f : HashKey q → Fin m := fun k ↦ eMsg (k, hashEval q b k (F i₀))
      have hfinj : Function.Injective f := fun k₁ k₂ h ↦
        congrArg Prod.fst (eMsg.injective h)
      have hunif_img :
          (Cslib.Probability.PMF.uniformOfFintype (HashKey q)).map f =
            Cslib.Probability.PMF.uniformOfFinset (specialBinSet q b (F i₀)).1
              (Finset.card_pos.mp (by rw [(specialBinSet q b (F i₀)).2]; exact hs_pos)) := by
        ext y
        rw [Cslib.Probability.PMF.uniformOfFinset_apply, (specialBinSet q b (F i₀)).2]
        by_cases hy : y ∈ (specialBinSet q b (F i₀)).1
        · rw [ite_eq_left hy]
          rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
          rw [Cslib.Probability.PMF.map_apply_of_injective _ hfinj,
            Cslib.Probability.PMF.uniformOfFintype_apply, card_hashKey]
        · rw [ite_eq_right hy, PMF.map_apply, tsum_eq_zero_iff.mpr]
          intro k
          refine ite_eq_right fun heq ↦ hy ?_
          subst heq
          exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
      rw [← hunif_img, PMF.map_comp]
      congr 1
      funext k
      simp [f]
    have hnoise_eq :
        (bibNoiseRawPMF m (H.card * k₀) H.card (fracPart ρ)
          (fracPart_nonneg hρ) (fracPart_le_one ρ)).map
            (fun ω idx ↦ (ω idx).map eMsg.symm) =
          Cslib.Probability.PMF.pi fun idx ↦ splitCoord (Sum.inr idx) := by
      have hcoordN : ∀ idx : Fin (H.card * k₀) ⊕ Fin H.card,
          (bibNoiseCoordPMF m (H.card * k₀) H.card (fracPart ρ)
            (fracPart_nonneg hρ) (fracPart_le_one ρ) idx).map (Option.map eMsg.symm) =
            splitCoord (Sum.inr idx) := by
        intro idx
        cases idx with
        | inl t =>
          simp only [bibNoiseCoordPMF_inl, splitCoord, PMF.map_comp]
          have hcomp : Option.map eMsg.symm ∘ some = some ∘ eMsg.symm := rfl
          rw [hcomp, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv eMsg.symm]
        | inr r =>
          simp only [bibNoiseCoordPMF_inr, splitCoord]
          ext o
          cases o with
          | none =>
            rw [PMF.map_apply, tsum_eq_single none]
            · simp [optionalUniformPMF_none]
            · intro a ha
              cases a with
              | none => exact absurd rfl ha
              | some y => simp
          | some msg =>
            rw [PMF.map_apply, tsum_eq_single (some (eMsg msg))]
            · simp [optionalUniformPMF_some, m]
            · intro a ha
              refine ite_eq_right fun heq ↦ ha ?_
              cases a with
              | none => simp at heq
              | some y =>
                simp only [Option.map_some, Option.some.injEq] at heq
                rw [heq, Equiv.apply_symm_apply]
      rw [bibNoiseRawPMF_eq_pi, ← Cslib.Probability.PMF.pi_map]
      congr 1
      funext idx
      exact hcoordN idx
    have hother_eq' :
        (Cslib.Probability.PMF.pi fun j : H.erase i₀ ↦ splitCoord (Sum.inl (Sum.inr j))).map
          (fun ωO ↦ ∑ j : H.erase i₀, optionToMultiset (ωO j)) = otherReal F := by
      simp only [splitCoord, otherReal, Cslib.Probability.PMF.pi_map, PMF.map_comp]
      congr 1
      funext ks
      simp [Function.comp_apply]
    rw [hflat, pi_three_way_sum splitCoord, hother_eq', ← hreal0_eq, ← hnoise_eq,
      bibMechanism_eq_bind_noiseRaw]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    congr 1; funext x; congr 1; funext ωN; congr 1; funext R
    congr 1
    simp only [optionToMultiset_some, bibNoiseToMultiset_eq_sum, Multiset.map_add,
      Multiset.map_singleton, multiset_map_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    cases ωN idx <;> simp
  rw [hdecomp D, hdecomp D', hother_eq]
  have hnoise_bib :
      (32 * Real.log (2 / δ) / ε ^ 2) * ((m : ℝ) / (s : ℝ)) ≤
        ((H.card * k₀ : ℕ) : ℝ) + (H.card : ℝ) * fracPart ρ := by
    have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
    have hms : (m : ℝ) / (s : ℝ) = (b : ℝ) := by
      dsimp only [m]
      rw [Nat.cast_mul]
      exact mul_div_cancel_left₀ (b : ℝ) hs0
    have hrhs : ((H.card * k₀ : ℕ) : ℝ) + (H.card : ℝ) * fracPart ρ = (H.card : ℝ) * ρ := by
      simp only [Nat.cast_mul, fracPart]
      ring
    rw [hms, hrhs]
    exact hH_noise
  have hdp := (bibMechanism_differentiallyPrivate_all
    (m := m) (s := s) (k := H.card * k₀) (n := H.card)
    (fracPart_nonneg hρ) (fracPart_le_one ρ) hs_pos hε0 hε3 hδ0 hδ1 hnoise_bib).bind
    (fun W ↦ ((otherReal D').map fun R ↦ R + W.map eMsg.symm).bind fun M ↦ extra.map (M + ·))
  intro E
  simpa only [PMF.bind_bind] using
    @hdp (specialBinSet q b (D i₀)) (specialBinSet q b (D' i₀)) trivial E

/-- **Lemma 2.5 (`lem:prife1`, `main.tex:387-390`)**:
For any `n, B, b ∈ ℕ` (`n > 0`, `b > 0`), prime `q`, `0 < ε ≤ 3`, and `0 < δ < 1`,
the mechanism `S ∘ (R^FE1)^n` is `(ε, δ)`-differentially private. -/
theorem fe1_differentiallyPrivate {B q b n : ℕ} (hq : q.Prime) (hn : 0 < n)
    [NeZero b] [Nonempty (HashKey q)]
    {ε δ : ℝ} (hε0 : 0 < ε) (hε3 : ε ≤ 3) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hρ : 0 ≤ fe1Rho b n ε δ) :
    Cslib.Privacy.DifferentiallyPrivate
      (Cslib.Privacy.HammingAdjacent (ι := Fin n) (X := Fin B))
      (shuffleFE1 q b n ε δ hρ) ε (ENNReal.ofReal δ) := by
  intro D D' hAdj E
  by_cases hEq : D = D'
  · subst hEq
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε0.le)
    calc (shuffleFE1 q b n ε δ hρ D).toOuterMeasure E
        = 1 * (shuffleFE1 q b n ε δ hρ D).toOuterMeasure E := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp ε) *
            (shuffleFE1 q b n ε δ hρ D).toOuterMeasure E := by gcongr
      _ ≤ ENNReal.ofReal (Real.exp ε) *
            (shuffleFE1 q b n ε δ hρ D).toOuterMeasure E + ENNReal.ofReal δ := le_self_add
  · have hex : ∃ i₀ : Fin n, D i₀ ≠ D' i₀ := by
      by_contra h
      push Not at h
      exact hEq (funext h)
    rcases hex with ⟨i₀, hi₀⟩
    have hupd : D' = Function.update D i₀ (D' i₀) := hAdj.eq_update hi₀
    have hagree : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ≠ i₀ → D i = D' i := fun i _ hi ↦ by
      rw [hupd, Function.update_of_ne hi]
    have hnoise : (32 * Real.log (2 / δ) / ε ^ 2) * (b : ℝ) ≤
        ((Finset.univ : Finset (Fin n)).card : ℝ) * fe1Rho b n ε δ := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp only [Finset.card_univ, Fintype.card_fin, fe1Rho]
      field_simp [hn0]
      exact le_rfl
    have hsub := fe1_honestSubset_differentiallyPrivate hq hρ hε0 hε3 hδ0 hδ1
      Finset.univ hnoise i₀ (Finset.mem_univ i₀) D D' hagree (PMF.pure 0) E
    have hbridge : ∀ F : Fin n → Fin B,
        ((honestShuffleFE1OfRho q b Finset.univ (fe1Rho b n ε δ) hρ F).bind
          fun M ↦ (PMF.pure 0).map (M + ·)) = shuffleFE1 q b n ε δ hρ F := by
      intro F
      simp only [PMF.map, PMF.pure_bind, add_zero, Function.comp_def, PMF.bind_pure]
      have hshuf : shuffleFE1 q b n ε δ hρ F =
          shuffleMechanism (fun x ↦ (userRawPMF q b (fe1Rho b n ε δ) hρ x).map userToMultiset) F :=
        rfl
      rw [hshuf, shuffleMechanism_of_map, honestShuffleFE1OfRho]
      let eU : Fin n ≃ (Finset.univ : Finset (Fin n)) :=
        { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
          invFun := Subtype.val
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hpi_eq := pi_map_equiv eU (fun i : (Finset.univ : Finset (Fin n)) ↦
        userRawPMF q b (fe1Rho b n ε δ) hρ (F i.1))
      rw [← hpi_eq, PMF.map_comp]
      congr 1
      funext ω
      simp only [Function.comp_apply]
      exact (Equiv.sum_comp eU fun i ↦ userToMultiset (ω i.1)).symm
    rwa [hbridge D, hbridge D'] at hsub

/-! ### Lemma 2.6 (`lem:accfe1`): Unbiasedness and accuracy of `P^FE1` -/

/-- Indicator score testing whether an optional message `(k, w)` matches `h_k(x) = w`. -/
private def fe1MatchScore {B : ℕ} (q b : ℕ) [NeZero b] (x : Fin B) :
    Option (MsgFE1 q b) → ℝ
  | none => 0
  | some m => if hashEval q b m.1 x = m.2 then 1 else 0

/-- Noise-only match score: zeroes out real messages from users holding `x` (whose match score is
deterministically `1`), keeping only the `n - g(x)` colliding real messages and all blanket noises.
-/
private def fe1NoiseScore {B n k₀ : ℕ} (q b : ℕ) [NeZero b]
    (D : Fin n → Fin B) (x : Fin B) :
    AllIdxFE1 n k₀ → Option (MsgFE1 q b) → ℝ
  | Sum.inl i, o => if D i = x then 0 else fe1MatchScore q b x o
  | Sum.inr _, o => fe1MatchScore q b x o

private theorem fe1MatchScore_mem_Icc {B : ℕ} (q b : ℕ) [NeZero b]
    (x : Fin B) (o : Option (MsgFE1 q b)) :
    fe1MatchScore q b x o ∈ Set.Icc (0 : ℝ) 1 := by
  cases o with
  | none => simp [fe1MatchScore]
  | some m => dsimp [fe1MatchScore]; split_ifs <;> norm_num

private theorem fe1NoiseScore_mem_Icc {B n k₀ : ℕ} (q b : ℕ) [NeZero b]
    (D : Fin n → Fin B) (x : Fin B) (idx : AllIdxFE1 n k₀) (o : Option (MsgFE1 q b)) :
    fe1NoiseScore q b D x idx o ∈ Set.Icc (0 : ℝ) 1 := by
  cases idx with
  | inl i =>
    dsimp [fe1NoiseScore]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact fe1MatchScore_mem_Icc q b x o
  | inr _ => exact fe1MatchScore_mem_Icc q b x o

/-- On the support of `allRawPMF`, every real-message draw `(Sum.inl i)` with `D i = x` matches
`h_k(x) = w` deterministically, so `X = g(x) + ∑ idx, fe1NoiseScore idx (ω idx)`. -/
private theorem count_fe1_eq_trueFreq_add_noise {B n : ℕ} (q b : ℕ) [NeZero b]
    [Nonempty (HashKey q)] (ρ : ℝ) (hρ : 0 ≤ ρ) (D : Fin n → Fin B) (x : Fin B)
    {ω : AllIdxFE1 n (Nat.floor ρ) → Option (MsgFE1 q b)}
    (hω : ω ∈ (allRawPMF q b ρ hρ D).support) :
    (((allToMultiset ω).filter fun m ↦ hashEval q b m.1 x = m.2).card : ℝ) =
      (trueFreq D x : ℝ) + ∑ idx, fe1NoiseScore q b D x idx (ω idx) := by
  have hcoord_supp : ∀ idx, ω idx ∈ (allCoordFE1 q b ρ hρ D idx).support :=
    (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hω
  have hfilter :
      (((allToMultiset ω).filter fun m ↦ hashEval q b m.1 x = m.2).card : ℝ) =
      ∑ idx, fe1MatchScore q b x (ω idx) := by
    rw [allToMultiset, multiset_filter_finset_sum, Multiset.card_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    cases h : ω idx with
    | none => simp [fe1MatchScore]
    | some m =>
      simp only [optionToMultiset_some, fe1MatchScore]
      by_cases hm : hashEval q b m.1 x = m.2
      · simp [Multiset.filter_singleton, hm]
      · simp [Multiset.filter_singleton, hm]
  rw [hfilter, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type (f := fun idx ↦ fe1NoiseScore q b D x idx (ω idx)),
    Fintype.sum_sum_type]
  have hreal_split :
      ∑ i : Fin n, fe1MatchScore q b x (ω (Sum.inl i)) =
        (trueFreq D x : ℝ) +
          ∑ i : Fin n, fe1NoiseScore (k₀ := Nat.floor ρ) q b D x (Sum.inl i) (ω (Sum.inl i)) := by
    rw [trueFreq_eq_card_filter, Finset.card_filter, Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hDi : D i = x
    · have hs := hcoord_supp (Sum.inl i)
      simp only [allCoordFE1, PMF.mem_support_map_iff] at hs
      rcases hs with ⟨k, _, hk⟩
      rw [← hk]
      simp [fe1MatchScore, fe1NoiseScore, hDi]
    · simp [fe1NoiseScore, hDi]
  rw [hreal_split]
  simp only [fe1NoiseScore, add_assoc]

/-- Exact expectation of `fe1NoiseScore` equals `(n - trueFreq D x) * pCol q b + n * ρ / b`. -/
private theorem mean_fe1NoiseScore {B n : ℕ} {q b : ℕ} (hq : q.Prime) (hBq : B ≤ q)
    [NeZero b] [Nonempty (HashKey q)]
    (ρ : ℝ) (hρ : 0 ≤ ρ) (D : Fin n → Fin B) (x : Fin B) :
    ∑ idx : AllIdxFE1 n (Nat.floor ρ),
      ∑ o : Option (MsgFE1 q b),
        (allCoordFE1 q b ρ hρ D idx o).toReal * fe1NoiseScore q b D x idx o =
      ((n : ℝ) - (trueFreq D x : ℝ)) * pCol q b + (n : ℝ) * ρ / (b : ℝ) := by
  classical
  have : Nonempty (MsgFE1 q b) := nonempty_msgFE1 hq
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hq1 : ((q - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hq.one_lt).ne'
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  -- 1. Real messages from users with `D i ≠ x` contribute `pCol q b` each.
  have hreal :
      ∑ i : Fin n, ∑ o : Option (MsgFE1 q b),
        (allCoordFE1 q b ρ hρ D (Sum.inl i) o).toReal *
          fe1NoiseScore (k₀ := Nat.floor ρ) q b D x (Sum.inl i) o =
      ((n : ℝ) - (trueFreq D x : ℝ)) * pCol q b := by
    have hterm : ∀ i : Fin n,
        ∑ o : Option (MsgFE1 q b),
          (allCoordFE1 q b ρ hρ D (Sum.inl i) o).toReal *
            fe1NoiseScore (k₀ := Nat.floor ρ) q b D x (Sum.inl i) o =
          if D i = x then 0 else pCol q b := by
      intro i
      by_cases hDi : D i = x
      · simp [fe1NoiseScore, hDi]
      · simp only [fe1NoiseScore, ite_eq_right hDi, allCoordFE1]
        have hmap := Cslib.Probability.PMF.sum_map_mul
          (Cslib.Probability.PMF.uniformOfFintype (HashKey q))
          (fun k ↦ some (k, hashEval q b k (D i))) (fe1MatchScore q b x)
        rw [hmap]
        have hcol := hashEval_collision_prob hq hBq (NeZero.pos b) (Ne.symm hDi)
        rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite] at hcol
        simpa [fe1MatchScore, Set.mem_ofPred_eq] using hcol
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
      nsmul_eq_mul]
    have hcard_ne : (Finset.univ.filter fun i : Fin n ↦ ¬D i = x).card = n - trueFreq D x := by
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ D i = x)
          (Finset.univ.filter fun i : Fin n ↦ ¬D i = x) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hunion : (Finset.univ.filter fun i : Fin n ↦ D i = x) ∪
          (Finset.univ.filter fun i : Fin n ↦ ¬D i = x) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em (D i = x)
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
      rw [trueFreq_eq_card_filter]
      omega
    rw [hcard_ne, Nat.cast_sub (trueFreq_le D x)]
  -- 2. Each uniform message in `MsgFE1 q b` matches `x` with probability `1 / b`.
  have hmatch_card :
      ∑ m : MsgFE1 q b, (if hashEval q b m.1 x = m.2 then (1 : ℝ) else 0) =
        ((q - 1 : ℕ) : ℝ) * (q : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ k : HashKey q,
        ∑ w : Fin b, (if hashEval q b k x = w then (1 : ℝ) else 0) = 1 := by
      intro k
      simp [Finset.sum_ite_eq]
    simp only [hinner, Finset.sum_const, Finset.card_univ, card_hashKey, nsmul_eq_mul, mul_one,
      Nat.cast_mul]
  have hfixed :
      ∑ p : Fin n × Fin (Nat.floor ρ), ∑ o : Option (MsgFE1 q b),
        (allCoordFE1 q b ρ hρ D (Sum.inr (Sum.inl p)) o).toReal *
          fe1NoiseScore (k₀ := Nat.floor ρ) q b D x (Sum.inr (Sum.inl p)) o =
      (n : ℝ) * (Nat.floor ρ : ℝ) / (b : ℝ) := by
    have hinner : ∑ o : Option (MsgFE1 q b),
        (((Cslib.Probability.PMF.uniformOfFintype (MsgFE1 q b)).map some) o).toReal *
          fe1MatchScore q b x o = 1 / (b : ℝ) := by
      rw [Cslib.Probability.PMF.sum_map_mul]
      simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, card_msgFE1, Nat.cast_mul, ← Finset.mul_sum, fe1MatchScore]
      rw [hmatch_card]
      field_simp [hq1, hq0, hb0]
    simp only [allCoordFE1, fe1NoiseScore, hinner, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    ring
  -- 3. Each optional blanket noise matches `x` with probability `fracPart ρ / b`.
  have hopt :
      ∑ i : Fin n, ∑ o : Option (MsgFE1 q b),
        (allCoordFE1 q b ρ hρ D (Sum.inr (Sum.inr i)) o).toReal *
          fe1NoiseScore (k₀ := Nat.floor ρ) q b D x (Sum.inr (Sum.inr i)) o =
      (n : ℝ) * fracPart ρ / (b : ℝ) := by
    have hinner : ∑ o : Option (MsgFE1 q b),
        (optionalUniformPMF (MsgFE1 q b) (fracPart ρ)
          (fracPart_nonneg hρ) (fracPart_le_one ρ) o).toReal * fe1MatchScore q b x o =
        fracPart ρ / (b : ℝ) := by
      rw [sum_optionalUniformPMF_toReal_mul _ _ _ _ rfl]
      simp only [fe1MatchScore, card_msgFE1, Nat.cast_mul, hmatch_card]
      field_simp [hq1, hq0, hb0]
    simp only [allCoordFE1, fe1NoiseScore, hinner, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hreal, hfixed, hopt, fracPart]
  ring

/-- Unbiasedness of `A^FE1` (`main.tex:408`): `E[ĝ(x)] = g(x)` for every `x ∈ [B]`. -/
theorem fe1_unbiased {B q b n : ℕ} (hq : q.Prime) (hBq : B ≤ q) (hb : 2 ≤ b)
    [NeZero b] [Nonempty (HashKey q)]
    {ε δ : ℝ} (hρ : 0 ≤ fe1Rho b n ε δ) (D : Fin n → Fin B) (x : Fin B) :
    ∑ ω : AllIdxFE1 n (Nat.floor (fe1Rho b n ε δ)) → Option (MsgFE1 q b),
      ((allRawPMF q b (fe1Rho b n ε δ) hρ D) ω).toReal *
        analyzerFE1 q b n ε δ (allToMultiset ω) x =
      (trueFreq D x : ℝ) := by
  set ρ := fe1Rho b n ε δ
  set P := allRawPMF q b ρ hρ D
  have hp_lt : pCol q b < 1 / 2 := pCol_lt_half hq hb
  have h1p : 1 - pCol q b ≠ 0 := by linarith
  have hcongr :
      ∑ ω, (P ω).toReal * analyzerFE1 q b n ε δ (allToMultiset ω) x =
      ∑ ω, (P ω).toReal *
        ((trueFreq D x : ℝ) +
          ((∑ idx, fe1NoiseScore q b D x idx (ω idx)) -
            (((n : ℝ) - (trueFreq D x : ℝ)) * pCol q b + (n : ℝ) * ρ / (b : ℝ))) /
            (1 - pCol q b)) := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : ω ∈ P.support
    · congr 1
      rw [analyzerFE1, count_fe1_eq_trueFreq_add_noise q b ρ hρ D x hω]
      field_simp [h1p]
      ring
    · rw [(P.apply_eq_zero_iff ω).mpr hω, ENNReal.toReal_zero, zero_mul, zero_mul]
  rw [hcongr]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal,
    one_mul, mul_div_assoc', ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Cslib.Probability.PMF.sum_toReal, one_mul]
  dsimp only [P, allRawPMF]
  rw [Cslib.Probability.PMF.sum_pi_mul_sum, mean_fe1NoiseScore hq hBq ρ hρ D x]
  simp

/-- **Lemma 2.6 (`lem:accfe1`, `main.tex:396-399`)**:
For any `n, B, b ∈ ℕ` (`n > 0`, `B > 0`, `b ≥ 2`), prime `q ≥ B`, `0 < ε`, `0 < δ < 1`, and
`β ∈ (0, 1]`, the protocol `P^FE1` is `(fe1Alpha B b n ε δ β, β)`-accurate. -/
theorem fe1_accurate {B q b n : ℕ} (hq : q.Prime) (hBq : B ≤ q) (hb : 2 ≤ b) (hn : 0 < n)
    [NeZero B] [NeZero b] [Nonempty (HashKey q)]
    {ε δ β : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hρ : 0 ≤ fe1Rho b n ε δ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    IsAccurate (protocolFE1 B q b n ε δ hρ) (fe1Alpha B b n ε δ β) β := by
  classical
  rw [isAccurate_iff]
  intro D
  set ρ := fe1Rho b n ε δ
  set P := allRawPMF q b ρ hρ D
  set toEst : (AllIdxFE1 n (Nat.floor ρ) → Option (MsgFE1 q b)) → Fin B → ℝ :=
    fun ω x ↦ analyzerFE1 q b n ε δ (allToMultiset ω) x
  have hprot : protocolFE1 B q b n ε δ hρ D = P.map toEst := by
    have hshuf : shuffleFE1 q b n ε δ hρ D =
        shuffleMechanism (localRandomizerFE1OfRho q b ρ hρ) D := rfl
    rw [protocolFE1, hshuf, shuffleFE1OfRho_eq_map_allRawPMF, PMF.map_comp]
    rfl
  rw [hprot, PMF.toOuterMeasure_map_apply]
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr (NeZero.pos B)
  have hB_ge1 : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.pos B
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hlogδ : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  set c : ℝ := 3 * Real.log (2 * (B : ℝ) / β)
  have hc_pos : 0 < c := by
    have hgt1 : 1 < 2 * (B : ℝ) / β := (one_lt_div hβ0).mpr (by linarith)
    exact mul_pos (by norm_num) (Real.log_pos hgt1)
  have hp_lt_b : pCol q b < 1 / (b : ℝ) := pCol_lt_inv_b hq hb
  have hp_lt_half : pCol q b < 1 / 2 := pCol_lt_half hq hb
  have hp_nonneg : 0 ≤ pCol q b := pCol_nonneg hq
  have h1p_pos : 0 < 1 - pCol q b := by linarith
  have hnρb : (n : ℝ) * ρ / (b : ℝ) = 32 * Real.log (2 / δ) / ε ^ 2 := by
    dsimp only [ρ, fe1Rho]
    field_simp [hb_pos.ne', hnR]
  -- Pointwise Chernoff bound for each `x ∈ Fin B`.
  have hpt : ∀ x : Fin B,
      (P.toOuterMeasure {ω | fe1Alpha B b n ε δ β < |toEst ω x - (trueFreq D x : ℝ)|}).toReal <
        β / (B : ℝ) := by
    intro x
    set μ : ℝ := ((n : ℝ) - (trueFreq D x : ℝ)) * pCol q b + (n : ℝ) * ρ / (b : ℝ)
    have hmean : ∑ idx, ∑ o, (allCoordFE1 q b ρ hρ D idx o).toReal *
        fe1NoiseScore q b D x idx o = μ :=
      mean_fe1NoiseScore hq hBq ρ hρ D x
    have hgx_le : (trueFreq D x : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (trueFreq_le D x)
    have hμ_pos : 0 < μ := by
      have h1 : 0 ≤ ((n : ℝ) - (trueFreq D x : ℝ)) * pCol q b :=
        mul_nonneg (sub_nonneg.mpr hgx_le) hp_nonneg
      have h2 : 0 < (n : ℝ) * ρ / (b : ℝ) := by rw [hnρb]; positivity
      linarith
    have hμ_le : μ ≤ (n : ℝ) / (b : ℝ) + 32 * Real.log (2 / δ) / ε ^ 2 := by
      have h1 : ((n : ℝ) - (trueFreq D x : ℝ)) * pCol q b ≤ (n : ℝ) * (1 / (b : ℝ)) := by
        have hdiff_le : (n : ℝ) - (trueFreq D x : ℝ) ≤ (n : ℝ) := by
          have : (0 : ℝ) ≤ trueFreq D x := Nat.cast_nonneg _
          linarith
        calc ((n : ℝ) - (trueFreq D x : ℝ)) * pCol q b
            ≤ (n : ℝ) * pCol q b := mul_le_mul_of_nonneg_right hdiff_le hp_nonneg
          _ ≤ (n : ℝ) * (1 / (b : ℝ)) := mul_le_mul_of_nonneg_left hp_lt_b.le (Nat.cast_nonneg n)
      dsimp only [μ]
      rw [hnρb]
      linarith [show (n : ℝ) * (1 / (b : ℝ)) = (n : ℝ) / (b : ℝ) by ring]
    have hsub :
        {ω | fe1Alpha B b n ε δ β < |toEst ω x - (trueFreq D x : ℝ)|} ∩ P.support ⊆
        {ω | max c (Real.sqrt (c * μ)) < |∑ idx, fe1NoiseScore q b D x idx (ω idx) - μ|} := by
      intro ω ⟨hω_ev, hω_supp⟩
      have hdiff : toEst ω x - (trueFreq D x : ℝ) =
          (∑ idx, fe1NoiseScore q b D x idx (ω idx) - μ) / (1 - pCol q b) := by
        dsimp only [toEst, analyzerFE1]
        rw [count_fe1_eq_trueFreq_add_noise q b ρ hρ D x hω_supp]
        dsimp only [μ]
        field_simp [h1p_pos.ne']
        ring
      rw [Set.mem_ofPred_eq, hdiff, abs_div, abs_of_pos h1p_pos] at hω_ev
      have hmax_le : max c (Real.sqrt (c * μ)) ≤
          max c (Real.sqrt (c * ((n : ℝ) / (b : ℝ) + 32 * Real.log (2 / δ) / ε ^ 2))) :=
        max_le_max_left c (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hμ_le hc_pos.le))
      have hmul : fe1Alpha B b n ε δ β * (1 - pCol q b) <
          |∑ idx, fe1NoiseScore q b D x idx (ω idx) - μ| :=
        (lt_div_iff₀ h1p_pos).mp hω_ev
      have hhalf : max c (Real.sqrt (c * μ)) ≤ fe1Alpha B b n ε δ β * (1 - pCol q b) := by
        have h1p_ge : (1 : ℝ) / 2 ≤ 1 - pCol q b := by linarith
        have hM_nn : 0 ≤ max c (Real.sqrt (c * ((n : ℝ) / (b : ℝ) +
            32 * Real.log (2 / δ) / ε ^ 2))) := le_trans hc_pos.le (le_max_left _ _)
        dsimp only [fe1Alpha]
        nlinarith [hmax_le]
      exact lt_of_le_of_lt hhalf hmul
    have hmeas_le :
        (P.toOuterMeasure {ω | fe1Alpha B b n ε δ β < |toEst ω x - (trueFreq D x : ℝ)|}).toReal ≤
        (P.toOuterMeasure
          {ω | max c (Real.sqrt (c * μ)) <
            |∑ idx, fe1NoiseScore q b D x idx (ω idx) - μ|}).toReal := by
      refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
      rw [← P.toOuterMeasure_apply_inter_support]
      exact MeasureTheory.measure_mono hsub
    have hch := pi_sum_abs_sub_mean_gt_max_lt (allCoordFE1 q b ρ hρ D)
      (fe1NoiseScore q b D x) (fun idx o _ ↦ fe1NoiseScore_mem_Icc q b D x idx o)
      hc_pos (by rwa [hmean])
    rw [hmean] at hch
    refine lt_of_le_of_lt hmeas_le (hch.trans_eq ?_)
    have harg : -c / 3 = -Real.log (2 * (B : ℝ) / β) := by dsimp only [c]; ring
    rw [harg, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp [hB_pos.ne']
  -- Union bound over all `x ∈ Fin B`.
  have hunion_set :
      toEst ⁻¹' {est | ∃ j : Fin B, fe1Alpha B b n ε δ β < |est j - (trueFreq D j : ℝ)|} =
      ⋃ j ∈ (Finset.univ : Finset (Fin B)),
        {ω | fe1Alpha B b n ε δ β < |toEst ω j - (trueFreq D j : ℝ)|} := by
    ext ω; simp
  rw [hunion_set]
  calc (P.toOuterMeasure (⋃ j ∈ (Finset.univ : Finset (Fin B)),
          {ω | fe1Alpha B b n ε δ β < |toEst ω j - (trueFreq D j : ℝ)|})).toReal
      ≤ ∑ j : Fin B, (P.toOuterMeasure
          {ω | fe1Alpha B b n ε δ β < |toEst ω j - (trueFreq D j : ℝ)|}).toReal :=
        Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le P Finset.univ _
    _ < ∑ _j : Fin B, β / (B : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hpt j
    _ = β := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ β hB_pos.ne'

/-! ### Lemma 2.7 (`lem:efffe1`): Efficiency of `P^FE1` and Query-Time Counterexample -/

/-- **Lemma 2.7(1) (`lem:efffe1`, `main.tex:435`) — Expected messages per user**:
Each user sends `1 + (b / n) * (32 ln(2 / δ) / ε²)` messages in expectation. -/
theorem fe1_expectedMessages {B q b n : ℕ} (hq : q.Prime) [NeZero b]
    [Nonempty (HashKey q)] {ε δ : ℝ} (hρ : 0 ≤ fe1Rho b n ε δ) (x : Fin B) :
    ∑ u : UserIdxFE1 (Nat.floor (fe1Rho b n ε δ)) → Option (MsgFE1 q b),
      ((userRawPMF q b (fe1Rho b n ε δ) hρ x) u).toReal * ((userToMultiset u).card : ℝ) =
      1 + ((b : ℝ) / (n : ℝ)) * (32 * Real.log (2 / δ) / ε ^ 2) := by
  have : Nonempty (MsgFE1 q b) := nonempty_msgFE1 hq
  set ρ := fe1Rho b n ε δ
  have hcard : ∀ u : UserIdxFE1 (Nat.floor ρ) → Option (MsgFE1 q b),
      ((userToMultiset u).card : ℝ) = ∑ t, ((optionToMultiset (u t)).card : ℝ) := by
    intro u
    rw [userToMultiset, Multiset.card_sum, Nat.cast_sum]
  simp_rw [hcard]
  rw [userRawPMF, Cslib.Probability.PMF.sum_pi_mul_sum
    (score := fun _ o ↦ ((optionToMultiset o).card : ℝ))]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ _z : Fin 1, ∑ o : Option (MsgFE1 q b),
      (userCoordFE1 q b ρ hρ x (Sum.inl _z) o).toReal * ((optionToMultiset o).card : ℝ) = 1 := by
    have hinner : ∑ o : Option (MsgFE1 q b),
        (((Cslib.Probability.PMF.uniformOfFintype (HashKey q)).map fun k ↦
          some (k, hashEval q b k x)) o).toReal * ((optionToMultiset o).card : ℝ) = 1 := by
      rw [Cslib.Probability.PMF.sum_map_mul]
      simp only [optionToMultiset_some, Multiset.card_singleton, Nat.cast_one, mul_one,
        Cslib.Probability.PMF.sum_toReal]
    simp only [userCoordFE1, hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_one]
  have h2 : ∑ _j : Fin (Nat.floor ρ), ∑ o : Option (MsgFE1 q b),
      (userCoordFE1 q b ρ hρ x (Sum.inr (Sum.inl _j)) o).toReal *
        ((optionToMultiset o).card : ℝ) = (Nat.floor ρ : ℝ) := by
    have hinner : ∑ o : Option (MsgFE1 q b),
        (((Cslib.Probability.PMF.uniformOfFintype (MsgFE1 q b)).map some) o).toReal *
          ((optionToMultiset o).card : ℝ) = 1 := by
      rw [Cslib.Probability.PMF.sum_map_mul]
      simp only [optionToMultiset_some, Multiset.card_singleton, Nat.cast_one, mul_one,
        Cslib.Probability.PMF.sum_toReal]
    simp only [userCoordFE1, hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have h3 : ∑ _z : Fin 1, ∑ o : Option (MsgFE1 q b),
      (userCoordFE1 q b ρ hρ x (Sum.inr (Sum.inr _z)) o).toReal *
        ((optionToMultiset o).card : ℝ) = fracPart ρ := by
    have hinner : ∑ o : Option (MsgFE1 q b),
        (optionalUniformPMF (MsgFE1 q b) (fracPart ρ)
          (fracPart_nonneg hρ) (fracPart_le_one ρ) o).toReal *
          ((optionToMultiset o).card : ℝ) = fracPart ρ := by
      rw [sum_optionalUniformPMF_toReal_mul _ _ _ _ (by simp)]
      have hc : (Fintype.card (MsgFE1 q b) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [optionToMultiset_some, Multiset.card_singleton, Nat.cast_one, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      field_simp [hc]
    simp [userCoordFE1, hinner]
  rw [h1, h2, h3]
  dsimp only [fracPart, ρ, fe1Rho]
  ring

/-- **Lemma 2.7(1) (`lem:efffe1`, `main.tex:435`) — Message bit length**:
The message space `[q - 1] × [q] × Z_b` has cardinality `(q - 1) q b < q² b`, so each message
carries strictly fewer than `2 log₂ q + log₂ b` bits. -/
theorem fe1_messageBits {q b : ℕ} (hq : q.Prime) (hb : 0 < b) :
    Real.logb 2 (Fintype.card (MsgFE1 q b) : ℝ) <
      2 * Real.logb 2 (q : ℝ) + Real.logb 2 (b : ℝ) := by
  rw [card_msgFE1]
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hpos_nat : 0 < (q - 1) * q * b :=
    mul_pos (mul_pos (Nat.sub_pos_of_lt hq.one_lt) hq.pos) hb
  have hpos_r : (0 : ℝ) < (((q - 1) * q * b : ℕ) : ℝ) := Nat.cast_pos.mpr hpos_nat
  have hlt_nat : (q - 1) * q * b < q ^ 2 * b := by
    have hlt1 : q - 1 < q := Nat.sub_lt hq.pos zero_lt_one
    have hlt2 : (q - 1) * q < q * q := Nat.mul_lt_mul_of_pos_right hlt1 hq.pos
    have hlt3 : (q - 1) * q * b < q * q * b := Nat.mul_lt_mul_of_pos_right hlt2 hb
    simpa [sq] using hlt3
  have hlt_r : (((q - 1) * q * b : ℕ) : ℝ) < (q : ℝ) ^ 2 * (b : ℝ) := by
    exact_mod_cast hlt_nat
  have hlog_lt : Real.logb 2 (((q - 1) * q * b : ℕ) : ℝ) < Real.logb 2 ((q : ℝ) ^ 2 * (b : ℝ)) :=
    Real.logb_lt_logb (by norm_num) hpos_r hlt_r
  refine hlog_lt.trans_eq ?_
  rw [Real.logb_mul (by positivity) hb0.ne', Real.logb_pow]
  norm_num

/-- **Lemma 2.7(2) (`lem:efffe1`, `main.tex:436`) — Expected single-element query time**:
The expected number of tuples scanned by `A^FE1` equals `n + b * (32 ln(2 / δ) / ε²)`. -/
theorem fe1_expectedSingleQueryTime {B q b n : ℕ} (hq : q.Prime) (hn : 0 < n)
    [NeZero b] [Nonempty (HashKey q)]
    {ε δ : ℝ} (hρ : 0 ≤ fe1Rho b n ε δ) (D : Fin n → Fin B) :
    ∑ ω : AllIdxFE1 n (Nat.floor (fe1Rho b n ε δ)) → Option (MsgFE1 q b),
      ((allRawPMF q b (fe1Rho b n ε δ) hρ D) ω).toReal * ((allToMultiset ω).card : ℝ) =
      (n : ℝ) + (b : ℝ) * (32 * Real.log (2 / δ) / ε ^ 2) := by
  have : Nonempty (MsgFE1 q b) := nonempty_msgFE1 hq
  set ρ := fe1Rho b n ε δ
  have hcard : ∀ ω : AllIdxFE1 n (Nat.floor ρ) → Option (MsgFE1 q b),
      ((allToMultiset ω).card : ℝ) = ∑ idx, ((optionToMultiset (ω idx)).card : ℝ) := by
    intro ω
    rw [allToMultiset, Multiset.card_sum, Nat.cast_sum]
  simp_rw [hcard]
  rw [allRawPMF, Cslib.Probability.PMF.sum_pi_mul_sum
    (score := fun _ o ↦ ((optionToMultiset o).card : ℝ))]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ i : Fin n, ∑ o : Option (MsgFE1 q b),
      (allCoordFE1 q b ρ hρ D (Sum.inl i) o).toReal * ((optionToMultiset o).card : ℝ) =
      (n : ℝ) := by
    have hinner : ∀ i : Fin n, ∑ o : Option (MsgFE1 q b),
        (allCoordFE1 q b ρ hρ D (Sum.inl i) o).toReal * ((optionToMultiset o).card : ℝ) = 1 := by
      intro i
      simp only [allCoordFE1]
      rw [Cslib.Probability.PMF.sum_map_mul]
      simp only [optionToMultiset_some, Multiset.card_singleton, Nat.cast_one, mul_one,
        Cslib.Probability.PMF.sum_toReal]
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h2 : ∑ _p : Fin n × Fin (Nat.floor ρ), ∑ o : Option (MsgFE1 q b),
      (allCoordFE1 q b ρ hρ D (Sum.inr (Sum.inl _p)) o).toReal *
        ((optionToMultiset o).card : ℝ) = (n : ℝ) * (Nat.floor ρ : ℝ) := by
    have hinner : ∑ o : Option (MsgFE1 q b),
        (((Cslib.Probability.PMF.uniformOfFintype (MsgFE1 q b)).map some) o).toReal *
          ((optionToMultiset o).card : ℝ) = 1 := by
      rw [Cslib.Probability.PMF.sum_map_mul]
      simp only [optionToMultiset_some, Multiset.card_singleton, Nat.cast_one, mul_one,
        Cslib.Probability.PMF.sum_toReal]
    simp only [allCoordFE1, hinner, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul]
  have h3 : ∑ _i : Fin n, ∑ o : Option (MsgFE1 q b),
      (allCoordFE1 q b ρ hρ D (Sum.inr (Sum.inr _i)) o).toReal *
        ((optionToMultiset o).card : ℝ) = (n : ℝ) * fracPart ρ := by
    have hinner : ∑ o : Option (MsgFE1 q b),
        (optionalUniformPMF (MsgFE1 q b) (fracPart ρ)
          (fracPart_nonneg hρ) (fracPart_le_one ρ) o).toReal *
          ((optionToMultiset o).card : ℝ) = fracPart ρ := by
      rw [sum_optionalUniformPMF_toReal_mul _ _ _ _ (by simp)]
      have hc : (Fintype.card (MsgFE1 q b) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [optionToMultiset_some, Multiset.card_singleton, Nat.cast_one, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      field_simp [hc]
    simp [allCoordFE1, hinner]
  rw [h1, h2, h3]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  dsimp only [fracPart, ρ, fe1Rho]
  field_simp [hn0]
  ring

/-- Total preimage work `∑_{(u,v,w) ∈ T} |X(u, v, w)|` for reporting all frequencies in `[B]`
(`main.tex:444-445`). -/
def allQueryWork (B q b : ℕ) [NeZero b] (T : Multiset (MsgFE1 q b)) : ℕ :=
  (T.map fun m ↦ (preimageSet B q b m.1 m.2).card).sum

private def optPreimageWork (B q b : ℕ) [NeZero b] : Option (MsgFE1 q b) → ℝ
  | none => 0
  | some m => ((preimageSet B q b m.1 m.2).card : ℝ)

/-- **Exact expected all-elements query work (`lem:efffe1` item 3, exact formula)**:
`E[∑_{(u,v,w) ∈ T} |X(u, v, w)|] = n (1 + (B - 1) p_col) + B (32 ln(2 / δ) / ε²)`. -/
theorem fe1_expectedAllQueryTime_exact {B q b n : ℕ} (hq : q.Prime) (hBq : B ≤ q) (hn : 0 < n)
    [NeZero b] [Nonempty (HashKey q)]
    {ε δ : ℝ} (hρ : 0 ≤ fe1Rho b n ε δ) (D : Fin n → Fin B) :
    ∑ ω : AllIdxFE1 n (Nat.floor (fe1Rho b n ε δ)) → Option (MsgFE1 q b),
      ((allRawPMF q b (fe1Rho b n ε δ) hρ D) ω).toReal *
        (allQueryWork B q b (allToMultiset ω) : ℝ) =
      (n : ℝ) * (1 + ((B : ℝ) - 1) * pCol q b) +
        (B : ℝ) * (32 * Real.log (2 / δ) / ε ^ 2) := by
  have : Nonempty (MsgFE1 q b) := nonempty_msgFE1 hq
  set ρ := fe1Rho b n ε δ
  have hwork : ∀ ω : AllIdxFE1 n (Nat.floor ρ) → Option (MsgFE1 q b),
      (allQueryWork B q b (allToMultiset ω) : ℝ) =
        ∑ idx, optPreimageWork B q b (ω idx) := by
    intro ω
    rw [allQueryWork, allToMultiset, multiset_map_finset_sum, Multiset.sum_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    cases ω idx <;> simp [optPreimageWork]
  simp_rw [hwork]
  rw [allRawPMF, Cslib.Probability.PMF.sum_pi_mul_sum
    (score := fun _ o ↦ optPreimageWork B q b o)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ i : Fin n, ∑ o : Option (MsgFE1 q b),
      (allCoordFE1 q b ρ hρ D (Sum.inl i) o).toReal * optPreimageWork B q b o =
      (n : ℝ) * (1 + ((B : ℝ) - 1) * pCol q b) := by
    have hinner : ∀ i : Fin n, ∑ o : Option (MsgFE1 q b),
        (allCoordFE1 q b ρ hρ D (Sum.inl i) o).toReal * optPreimageWork B q b o =
        1 + ((B : ℝ) - 1) * pCol q b := by
      intro i
      simp only [allCoordFE1]
      rw [Cslib.Probability.PMF.sum_map_mul]
      simpa [optPreimageWork] using expected_card_preimageSet_real hq hBq (NeZero.pos b) (D i)
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ∑ _p : Fin n × Fin (Nat.floor ρ), ∑ o : Option (MsgFE1 q b),
      (allCoordFE1 q b ρ hρ D (Sum.inr (Sum.inl _p)) o).toReal * optPreimageWork B q b o =
      (n : ℝ) * (Nat.floor ρ : ℝ) * ((B : ℝ) / (b : ℝ)) := by
    have hinner : ∑ o : Option (MsgFE1 q b),
        (((Cslib.Probability.PMF.uniformOfFintype (MsgFE1 q b)).map some) o).toReal *
          optPreimageWork B q b o = (B : ℝ) / (b : ℝ) := by
      rw [Cslib.Probability.PMF.sum_map_mul]
      simpa [optPreimageWork] using expected_card_preimageSet_uniform (B := B) (q := q) (b := b) hq
    simp only [allCoordFE1, hinner, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have h3 : ∑ _i : Fin n, ∑ o : Option (MsgFE1 q b),
      (allCoordFE1 q b ρ hρ D (Sum.inr (Sum.inr _i)) o).toReal * optPreimageWork B q b o =
      (n : ℝ) * fracPart ρ * ((B : ℝ) / (b : ℝ)) := by
    have hinner : ∑ o : Option (MsgFE1 q b),
        (optionalUniformPMF (MsgFE1 q b) (fracPart ρ)
          (fracPart_nonneg hρ) (fracPart_le_one ρ) o).toReal * optPreimageWork B q b o =
        fracPart ρ * ((B : ℝ) / (b : ℝ)) := by
      rw [sum_optionalUniformPMF_toReal_mul _ _ _ _ rfl]
      have hunif := expected_card_preimageSet_uniform (B := B) (q := q) (b := b) hq
      simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ← Finset.mul_sum] at hunif
      have hc : (Fintype.card (MsgFE1 q b) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hsum : ∑ m : MsgFE1 q b, ((preimageSet B q b m.1 m.2).card : ℝ) =
          (Fintype.card (MsgFE1 q b) : ℝ) * ((B : ℝ) / (b : ℝ)) := by
        calc ∑ m : MsgFE1 q b, ((preimageSet B q b m.1 m.2).card : ℝ)
            = (Fintype.card (MsgFE1 q b) : ℝ) *
                ((Fintype.card (MsgFE1 q b) : ℝ)⁻¹ *
                  ∑ m : MsgFE1 q b, ((preimageSet B q b m.1 m.2).card : ℝ)) := by
              rw [mul_inv_cancel_left₀ hc]
          _ = (Fintype.card (MsgFE1 q b) : ℝ) * ((B : ℝ) / (b : ℝ)) := by rw [hunif]
      simp only [optPreimageWork]
      rw [hsum]
      field_simp [hc]
    simp only [allCoordFE1, hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [h1, h2, h3]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  dsimp only [fracPart, ρ, fe1Rho]
  field_simp [hn0, hb0]
  ring

/-- **Repaired Lemma 2.7(3) (`lem:efffe1`, `main.tex:437, 445`)**:
The expected all-elements query work is at most `⌈q / b⌉ * (n + b * (32 ln(2 / δ) / ε²))`
(where `⌈q / b⌉ = (q + b - 1) / b`). -/
theorem fe1_expectedAllQueryTime_le_ceil {B q b n : ℕ} (hq : q.Prime) (hBq : B ≤ q)
    (hbq : b ≤ q) (hn : 0 < n) [NeZero b] [Nonempty (HashKey q)]
    {ε δ : ℝ} (hρ : 0 ≤ fe1Rho b n ε δ) (D : Fin n → Fin B) :
    ∑ ω : AllIdxFE1 n (Nat.floor (fe1Rho b n ε δ)) → Option (MsgFE1 q b),
      ((allRawPMF q b (fe1Rho b n ε δ) hρ D) ω).toReal *
        (allQueryWork B q b (allToMultiset ω) : ℝ) ≤
      (((q + b - 1) / b : ℕ) : ℝ) *
        ((n : ℝ) + (b : ℝ) * (32 * Real.log (2 / δ) / ε ^ 2)) := by
  have hpoint : ∀ ω : AllIdxFE1 n (Nat.floor (fe1Rho b n ε δ)) → Option (MsgFE1 q b),
      (allQueryWork B q b (allToMultiset ω) : ℝ) ≤
        (((q + b - 1) / b : ℕ) : ℝ) * ((allToMultiset ω).card : ℝ) := by
    intro ω
    have hnat : allQueryWork B q b (allToMultiset ω) ≤
        ((q + b - 1) / b) * (allToMultiset ω).card := by
      rw [allQueryWork]
      have hle : ∀ x ∈ (allToMultiset ω).map (fun m ↦ (preimageSet B q b m.1 m.2).card),
          x ≤ (q + b - 1) / b := by
        intro x hx
        rcases Multiset.mem_map.mp hx with ⟨m, _, rfl⟩
        exact card_preimageSet_le_ceil hq hBq hbq m.1 m.2
      calc ((allToMultiset ω).map fun m ↦ (preimageSet B q b m.1 m.2).card).sum
          ≤ ((allToMultiset ω).map fun m ↦ (preimageSet B q b m.1 m.2).card).card *
              ((q + b - 1) / b) := Multiset.sum_le_card_nsmul _ _ hle
        _ = ((q + b - 1) / b) * (allToMultiset ω).card := by rw [Multiset.card_map, mul_comm]
    exact_mod_cast hnat
  calc ∑ ω, ((allRawPMF q b (fe1Rho b n ε δ) hρ D) ω).toReal *
          (allQueryWork B q b (allToMultiset ω) : ℝ)
      ≤ ∑ ω, ((allRawPMF q b (fe1Rho b n ε δ) hρ D) ω).toReal *
          ((((q + b - 1) / b : ℕ) : ℝ) * ((allToMultiset ω).card : ℝ)) :=
        Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hpoint ω) ENNReal.toReal_nonneg
    _ = (((q + b - 1) / b : ℕ) : ℝ) *
          ∑ ω, ((allRawPMF q b (fe1Rho b n ε δ) hρ D) ω).toReal *
            ((allToMultiset ω).card : ℝ) := by
        simp_rw [mul_left_comm, ← Finset.mul_sum]
    _ = (((q + b - 1) / b : ℕ) : ℝ) *
          ((n : ℝ) + (b : ℝ) * (32 * Real.log (2 / δ) / ε ^ 2)) := by
        rw [fe1_expectedSingleQueryTime hq hn hρ D]

/-! ### Counterexample for the literal `q / b` bound in Lemma 2.7(3) (`main.tex:437, 445`) -/

/-- Counterexample to the intermediate claim `|X(u, v, w)| ≤ q / b` (`main.tex:445`):
at `B = 7`, `q = 7` (prime in `[B, 2B)`), `b = 3` (satisfying `2 ≤ b ≤ B / 2`), and key `(1, 0)`
with `w = 0`, `|X(1, 0, 0)| = 3 > 7 / 3`. -/
theorem preimageSet_literal_bound_counterexample :
    Nat.Prime 7 ∧ 7 ≤ 7 ∧ 7 < 2 * 7 ∧ 2 ≤ 3 ∧ 3 ≤ 7 / 2 ∧
    ((preimageSet 7 7 3 (⟨0, by decide⟩, ⟨0, by decide⟩) ⟨0, by decide⟩).card : ℝ) >
      (7 : ℝ) / (3 : ℝ) := by
  have hset : preimageSet 7 7 3 (⟨0, by decide⟩, ⟨0, by decide⟩) ⟨0, by decide⟩ =
      ({0, 3, 6} : Finset (Fin 7)) := by
    ext x
    rw [mem_preimageSet_iff, Fin.ext_iff, hashEval_val]
    fin_cases x <;> decide
  have hcard : (preimageSet 7 7 3 (⟨0, by decide⟩, ⟨0, by decide⟩) ⟨0, by decide⟩).card = 3 := by
    rw [hset]
    decide
  refine ⟨by decide, le_rfl, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hcard]
  norm_num

/-- **Counterexample to the literal inequality in Lemma 2.7(3) (`main.tex:437`)**:
at `B = 7`, `q = 7` (prime in `[B, 2B)`), `b = 3` (satisfying `2 ≤ b ≤ B / 2`), for every
`n ≥ 1`, `0 < ε ≤ 3`, `0 < δ < 1`, and every dataset `D : Fin n → Fin 7`, the exact expected
all-elements query work `E[∑_{(u,v,w) ∈ T} |X(u, v, w)|]` strictly exceeds
`(q / b) * (n + b * (32 ln(2 / δ) / ε²))` by `(2 / 21) * n > 0`. -/
theorem fe1_literal_allQueryTime_counterexample {n : ℕ} (hn : 0 < n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (D : Fin n → Fin 7) :
    let hq : Nat.Prime 7 := by decide
    let _ : Nonempty (HashKey 7) := nonempty_hashKey hq
    let hρ : 0 ≤ fe1Rho 3 n ε δ := fe1Rho_nonneg 3 n hε0 hδ0 hδ1
    ((7 : ℝ) / (3 : ℝ)) * ((n : ℝ) + (3 : ℝ) * (32 * Real.log (2 / δ) / ε ^ 2)) <
      ∑ ω : AllIdxFE1 n (Nat.floor (fe1Rho 3 n ε δ)) → Option (MsgFE1 7 3),
        ((allRawPMF 7 3 (fe1Rho 3 n ε δ) hρ D) ω).toReal *
          (allQueryWork 7 7 3 (allToMultiset ω) : ℝ) := by
  intro hq _ hρ
  rw [fe1_expectedAllQueryTime_exact hq le_rfl hn hρ D]
  have hpcol : 1 + (((7 : ℕ) : ℝ) - 1) * pCol 7 3 = (7 : ℝ) / 3 + (2 : ℝ) / 21 := by
    have h := one_add_pred_mul_pCol hq (by norm_num : 0 < 3)
    norm_num at h
    norm_num
    linarith
  rw [hpcol]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  norm_num
  linarith

end Papers.arxiv_2111_06833
