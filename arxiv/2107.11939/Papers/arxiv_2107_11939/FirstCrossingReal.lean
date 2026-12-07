module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keqin Liu, "Relaxed Indexability and Index
   Policy for Partially Observable Restless Bandits", arXiv:2107.11939 (v4),
   https://arxiv.org/abs/2107.11939, DOI: https://doi.org/10.1287/mnsc.2022.02831. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import «Papers».arxiv_2107_11939.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Crossing Time Formulas: Base Cases and Real Diagonalizable Case (Theorem 4, Case 1)

Formalizes the base cases (`eq:baseCase`) and all 23 real-diagonalizable subcases (Case 1.1–1.23)
of Theorem 4 (`thm: firstCross`) of Liu (2025), where $h(k) = (\omega \mathbf{P}^k) \cdot B =
a_1 b_1^k + a_2 b_2^k + c$ with $|b_1|, |b_2| < 1$, together with reusable parity-floor
(`floorEven`, `floorOdd`), `firstCrossing` bounding, and `Real.logb` helpers, plus compiling
3-state primitive row-stochastic counterexamples to the source formulas for Cases 1.3/1.5, 1.12,
and 1.17.

## Exported `Real.logb` helpers (reused in `FirstCrossingJordanComplex`)
`pow_lt_iff_logb_lt_of_lt_one`, `pow_le_iff_logb_le_of_lt_one`, `lt_pow_iff_lt_logb_of_lt_one`,
`le_pow_iff_le_logb_of_lt_one`, `pow_lt_iff_lt_logb_of_one_lt`, `pow_le_iff_le_logb_of_one_lt`,
`lt_pow_iff_logb_lt_of_one_lt`, `le_pow_iff_logb_le_of_one_lt`.

## Source correspondence
- `Liu22ArXiv_v2.tex` (`arXiv:2107.11939v4`), Section 4.3
  (Theorem `thm: firstCross`, eq. `eq:baseCase`, Case 1.1–1.23) and Appendix `proof:thmFC`.

## Formalization Notes
- Cases 1.3 & 1.5: source offset $+ 2$ repaired to $+ 1$ (`counterexample_case1_3`).
- Case 1.12: source base $b_1/b_2 < 0$ and $\lfloor \cdot \rfloor + 2$ repaired to $-b_1/b_2 > 1$
  and `floorEven` $+ 2$ (`counterexample_case1_12`).
- Case 1.13: source base $b_1/b_2 < 0$ repaired to $-b_1/b_2 \in (0, 1)$.
- Case 1.17: source $\lfloor \cdot \rfloor + 2$ repaired to `floorOdd` $+ 2$
  (`counterexample_case1_17`).
-/

@[expose] public section

namespace Papers.arxiv_2107_11939

open Filter
open scoped Matrix

/-! ### Helper Definitions and API -/

section ParityFloors

/-- Maximum even integer not exceeding `x`: $\lfloor x \rfloor_e = 2 \lfloor x / 2 \rfloor$. -/
noncomputable def floorEven (x : ℝ) : ℤ := 2 * ⌊x / 2⌋

lemma floorEven_even (x : ℝ) : Even (floorEven x) := ⟨⌊x / 2⌋, by unfold floorEven; ring⟩

lemma floorEven_le (x : ℝ) : (floorEven x : ℝ) ≤ x := by
  unfold floorEven; push_cast; linarith [Int.floor_le (x / 2)]

lemma le_floorEven {x : ℝ} {m : ℤ} (hm : Even m) (hmx : (m : ℝ) ≤ x) : m ≤ floorEven x := by
  rcases hm with ⟨k, rfl⟩
  have hk : k ≤ ⌊x / 2⌋ := Int.le_floor.mpr (by push_cast at hmx; linarith)
  unfold floorEven; omega

lemma lt_floorEven_add_two (x : ℝ) : x < (floorEven x : ℝ) + 2 := by
  unfold floorEven; push_cast; linarith [Int.lt_floor_add_one (x / 2)]

lemma floorEven_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ floorEven x := by
  have : (0 : ℤ) ≤ ⌊x / 2⌋ := Int.floor_nonneg.mpr (by linarith)
  unfold floorEven; omega

/-- Maximum odd integer not exceeding `x`:
$\lfloor x \rfloor_o = 2 \lfloor (x - 1) / 2 \rfloor + 1$. -/
noncomputable def floorOdd (x : ℝ) : ℤ := 2 * ⌊(x - 1) / 2⌋ + 1

lemma floorOdd_odd (x : ℝ) : Odd (floorOdd x) := ⟨⌊(x - 1) / 2⌋, rfl⟩

lemma floorOdd_le (x : ℝ) : (floorOdd x : ℝ) ≤ x := by
  unfold floorOdd; push_cast; linarith [Int.floor_le ((x - 1) / 2)]

lemma le_floorOdd {x : ℝ} {m : ℤ} (hm : Odd m) (hmx : (m : ℝ) ≤ x) : m ≤ floorOdd x := by
  rcases hm with ⟨k, rfl⟩
  have hk : k ≤ ⌊(x - 1) / 2⌋ := Int.le_floor.mpr (by push_cast at hmx; linarith)
  unfold floorOdd; omega

lemma lt_floorOdd_add_two (x : ℝ) : x < (floorOdd x : ℝ) + 2 := by
  unfold floorOdd; push_cast; linarith [Int.lt_floor_add_one ((x - 1) / 2)]

lemma one_le_floorOdd {x : ℝ} (hx : 1 ≤ x) : 1 ≤ floorOdd x := by
  have : (0 : ℤ) ≤ ⌊(x - 1) / 2⌋ := Int.floor_nonneg.mpr (by linarith)
  unfold floorOdd; omega

end ParityFloors

section FirstCrossingHelpers

variable {K : ℕ}

lemma firstCrossing_eq_top_of_forall_le {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    (hall : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B ≤ ωStar ⬝ᵥ B) :
    firstCrossing P B ω ωStar = (⊤ : ℕ∞) :=
  (firstCrossing_eq_top_iff P B ω ωStar).mpr hall

lemma firstCrossing_eq_of_bdd_below {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {N : ℕ} (hle : ∀ k < N, (ω ᵥ* P ^ k) ⬝ᵥ B ≤ ωStar ⬝ᵥ B)
    (hex : ∃ k : ℕ, ωStar ⬝ᵥ B < (ω ᵥ* P ^ k) ⬝ᵥ B) :
    ∃ n : ℕ, firstCrossing P B ω ωStar = (n : ℕ∞) ∧ N ≤ n := by
  classical
  refine ⟨Nat.find hex, (firstCrossing_eq_coe_iff P B ω ωStar _).mpr
    ⟨Nat.find_spec hex, fun k hk ↦ not_lt.mp (Nat.find_min hex hk)⟩,
    not_lt.mp fun hlt ↦ not_le.mpr (Nat.find_spec hex) (hle _ hlt)⟩

lemma firstCrossing_eq_of_bdd_above {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {M : ℕ} (hex : ∃ k ≤ M, ωStar ⬝ᵥ B < (ω ᵥ* P ^ k) ⬝ᵥ B) :
    ∃ n : ℕ, firstCrossing P B ω ωStar = (n : ℕ∞) ∧ n ≤ M := by
  classical
  rcases hex with ⟨k, hkM, hgt⟩
  have hex' : ∃ j : ℕ, ωStar ⬝ᵥ B < (ω ᵥ* P ^ j) ⬝ᵥ B := ⟨k, hgt⟩
  exact ⟨Nat.find hex', (firstCrossing_eq_coe_iff P B ω ωStar _).mpr
    ⟨Nat.find_spec hex', fun j hj ↦ not_lt.mp (Nat.find_min hex' hj)⟩,
    (Nat.find_min' hex' hgt).trans hkM⟩

lemma firstCrossing_eq_of_bounds {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {N M : ℕ} (hle : ∀ k < N, (ω ᵥ* P ^ k) ⬝ᵥ B ≤ ωStar ⬝ᵥ B)
    (hex : ∃ k ≤ M, ωStar ⬝ᵥ B < (ω ᵥ* P ^ k) ⬝ᵥ B) :
    ∃ n : ℕ, firstCrossing P B ω ωStar = (n : ℕ∞) ∧ N ≤ n ∧ n ≤ M := by
  rcases firstCrossing_eq_of_bdd_above hex with ⟨n, hn, hnM⟩
  have hspec := (firstCrossing_eq_coe_iff P B ω ωStar n).mp hn
  exact ⟨n, hn, not_lt.mp fun hlt ↦ not_le.mpr hspec.1 (hle n hlt), hnM⟩

lemma exists_lt_of_tendsto {f : ℕ → ℝ} {c r : ℝ} (htend : Tendsto f atTop (nhds c))
    (hrc : r < c) : ∃ k : ℕ, r < f k :=
  (htend.eventually (lt_mem_nhds hrc)).exists

end FirstCrossingHelpers

section LogbHelpers

lemma pow_lt_iff_logb_lt_of_lt_one {b y : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1) (hy : 0 < y) (k : ℕ) :
    b ^ k < y ↔ Real.logb b y < (k : ℝ) := by
  rw [← Real.rpow_natCast b k, Real.logb_lt_iff_lt_rpow_of_base_lt_one hb₀ hb₁ hy]

lemma pow_le_iff_logb_le_of_lt_one {b y : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1) (hy : 0 < y) (k : ℕ) :
    b ^ k ≤ y ↔ Real.logb b y ≤ (k : ℝ) := by
  rw [← Real.rpow_natCast b k, Real.logb_le_iff_le_rpow_of_base_lt_one hb₀ hb₁ hy]

lemma lt_pow_iff_lt_logb_of_lt_one {b y : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1) (hy : 0 < y) (k : ℕ) :
    y < b ^ k ↔ (k : ℝ) < Real.logb b y := by
  rw [← Real.rpow_natCast b k, Real.lt_logb_iff_rpow_lt_of_base_lt_one hb₀ hb₁ hy]

lemma le_pow_iff_le_logb_of_lt_one {b y : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1) (hy : 0 < y) (k : ℕ) :
    y ≤ b ^ k ↔ (k : ℝ) ≤ Real.logb b y := by
  rw [← Real.rpow_natCast b k, Real.le_logb_iff_rpow_le_of_base_lt_one hb₀ hb₁ hy]

lemma pow_lt_iff_lt_logb_of_one_lt {b y : ℝ} (hb : 1 < b) (hy : 0 < y) (k : ℕ) :
    b ^ k < y ↔ (k : ℝ) < Real.logb b y := by
  rw [← Real.rpow_natCast b k, Real.lt_logb_iff_rpow_lt hb hy]

lemma pow_le_iff_le_logb_of_one_lt {b y : ℝ} (hb : 1 < b) (hy : 0 < y) (k : ℕ) :
    b ^ k ≤ y ↔ (k : ℝ) ≤ Real.logb b y := by
  rw [← Real.rpow_natCast b k, Real.le_logb_iff_rpow_le hb hy]

lemma lt_pow_iff_logb_lt_of_one_lt {b y : ℝ} (hb : 1 < b) (hy : 0 < y) (k : ℕ) :
    y < b ^ k ↔ Real.logb b y < (k : ℝ) := by
  rw [← Real.rpow_natCast b k, Real.logb_lt_iff_lt_rpow hb hy]

lemma le_pow_iff_logb_le_of_one_lt {b y : ℝ} (hb : 1 < b) (hy : 0 < y) (k : ℕ) :
    y ≤ b ^ k ↔ Real.logb b y ≤ (k : ℝ) := by
  rw [← Real.rpow_natCast b k, Real.logb_le_iff_le_rpow hb hy]

end LogbHelpers

/-! ### Private Sequence-Monotonicity, Parity-Unimodality, and Power Helpers -/

section SequenceHelpers

private lemma sq_lt_one_of_abs_lt_one {b : ℝ} (hb : |b| < 1) : b ^ 2 < 1 := by
  nlinarith [sq_abs b, abs_nonneg b]

private lemma neg_pow_even (b : ℝ) (j : ℕ) : (-b) ^ (2 * j) = b ^ (2 * j) := by
  rw [pow_mul, pow_mul, neg_sq]

private lemma neg_pow_odd (b : ℝ) (j : ℕ) : (-b) ^ (2 * j + 1) = -(b ^ (2 * j + 1)) := by
  rw [pow_succ, neg_pow_even, pow_succ]; ring

private lemma tendsto_h {K : ℕ} {P : Matrix (Fin K) (Fin K) ℝ} {B ω : Fin K → ℝ}
    {a₁ b₁ a₂ b₂ c : ℝ} (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a₁ * b₁ ^ k + a₂ * b₂ ^ k + c)
    (hb₁ : |b₁| < 1) (hb₂ : |b₂| < 1) :
    Tendsto (fun k : ℕ ↦ (ω ᵥ* P ^ k) ⬝ᵥ B) atTop (nhds c) := by
  have h1 : Tendsto (fun k : ℕ ↦ a₁ * b₁ ^ k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hb₁).const_mul a₁
  have h2 : Tendsto (fun k : ℕ ↦ a₂ * b₂ ^ k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hb₂).const_mul a₂
  simpa only [hh, add_zero, zero_add] using (h1.add h2).add (tendsto_const_nhds (x := c))

private lemma tendsto_parity_subseq {f : ℕ → ℝ} {c : ℝ} (s : ℕ) (ht : Tendsto f atTop (nhds c)) :
    Tendsto (fun j : ℕ ↦ f (2 * j + s)) atTop (nhds c) :=
  ht.comp (tendsto_atTop_mono (fun j : ℕ ↦ by change j ≤ 2 * j + s; omega) tendsto_id)

private lemma step_le_trans {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ j, a ≤ j → j < b → f j ≤ f (j + 1)) : f a ≤ f b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
      exact (ih fun j h1 h2 ↦ hstep j h1 (Nat.lt_succ_of_lt h2)).trans
        (hstep m hm m.lt_succ_self)

private lemma step_ge_trans {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ j, a ≤ j → j < b → f (j + 1) ≤ f j) : f b ≤ f a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
      exact (hstep m hm m.lt_succ_self).trans
        (ih fun j h1 h2 ↦ hstep j h1 (Nat.lt_succ_of_lt h2))

private lemma le_zero_of_antitone {f : ℕ → ℝ} (hdec : ∀ i : ℕ, f (i + 1) ≤ f i) (j : ℕ) :
    f j ≤ f 0 :=
  step_ge_trans (Nat.zero_le j) fun i _ _ ↦ hdec i

private lemma unimodal_le_peak {f : ℕ → ℝ} (p : ℕ)
    (hinc : ∀ j < p, f j ≤ f (j + 1)) (hdec : ∀ j ≥ p, f (j + 1) ≤ f j) (j : ℕ) :
    f j ≤ f p := by
  rcases le_total j p with hjp | hpj
  · exact step_le_trans hjp fun i _ hip ↦ hinc i hip
  · exact step_ge_trans hpj fun i hip _ ↦ hdec i hip

private lemma limit_le_of_antitone_from {f : ℕ → ℝ} {c : ℝ} (p : ℕ)
    (hdec : ∀ j ≥ p, f (j + 1) ≤ f j) (htend : Tendsto f atTop (nhds c)) : c ≤ f p :=
  le_of_tendsto htend
    (eventually_atTop.mpr ⟨p, fun _ hj ↦ step_ge_trans hj fun i hip _ ↦ hdec i hip⟩)

private lemma le_limit_of_monotone_from {f : ℕ → ℝ} {c : ℝ} (p : ℕ)
    (hinc : ∀ j ≥ p, f j ≤ f (j + 1)) (htend : Tendsto f atTop (nhds c)) {j : ℕ} (hj : p ≤ j) :
    f j ≤ c :=
  ge_of_tendsto htend
    (eventually_atTop.mpr ⟨j, fun _ hm ↦ step_le_trans hm fun i hij _ ↦ hinc i (hj.trans hij)⟩)

private lemma vshaped_le_max {f : ℕ → ℝ} {c : ℝ} (p : ℕ)
    (hdec : ∀ j < p, f (j + 1) ≤ f j) (hinc : ∀ j ≥ p, f j ≤ f (j + 1))
    (htend : Tendsto f atTop (nhds c)) (j : ℕ) : f j ≤ max (f 0) c := by
  rcases le_total j p with hjp | hpj
  · exact (step_ge_trans (Nat.zero_le j) fun i _ hij ↦ hdec i (hij.trans_le hjp)).trans
      (le_max_left _ _)
  · exact (le_limit_of_monotone_from p hinc htend hpj).trans (le_max_right _ _)

private lemma neg_pow_le_one {b : ℝ} (hb : |b| < 1) (k : ℕ) : b ^ k ≤ 1 :=
  (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg b) hb.le)

private lemma neg_pow_ge_self {b : ℝ} (hb0 : b < 0) (hb1 : |b| < 1) {k : ℕ} (hk : 1 ≤ k) :
    b ≤ b ^ k := by
  have habs : |b| ^ k ≤ |b| := by
    simpa [pow_one] using pow_le_pow_of_le_one (abs_nonneg b) hb1.le hk
  have h1 : -|b| = b := by rw [abs_of_neg hb0, neg_neg]
  have h2 : -|b ^ k| ≤ b ^ k := neg_abs_le (b ^ k)
  rw [abs_pow] at h2; linarith

private lemma neg_pow_le_sq_of_neg {b : ℝ} (hb0 : b < 0) (hb1 : |b| < 1) {k : ℕ} (hk : 1 ≤ k) :
    b ^ k ≤ b ^ 2 := by
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h2 : 2 ≤ j + j := by omega
    have hev : b ^ (j + j) = |b| ^ (j + j) := by rw [← two_mul, pow_mul, pow_mul, ← sq_abs]
    rw [hev, ← sq_abs b]; exact pow_le_pow_of_le_one (abs_nonneg b) hb1.le h2
  · refine le_trans ?_ (sq_nonneg b)
    rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos (Even.pow_nonneg ⟨j, by ring⟩ b) hb0.le

/-- Unified unimodal peak bound for parity subsequences $j \mapsto f(2j + s)$ ($s \in \{0, 1\}$). -/
private lemma unimodal_parity_peak {f : ℕ → ℝ} {L c : ℝ} (s : ℕ) (hL : (s : ℝ) < L)
    (hinc : ∀ i : ℕ, ((2 * i + s : ℕ) : ℝ) ≤ L → f (2 * i + s) ≤ f (2 * (i + 1) + s))
    (hdec : ∀ i : ℕ, L ≤ ((2 * i + s : ℕ) : ℝ) → f (2 * (i + 1) + s) ≤ f (2 * i + s))
    (htend : Tendsto f atTop (nhds c)) :
    let p := ⌊(L - s) / 2⌋.toNat + 1
    (∀ j : ℕ, f (2 * j + s) ≤ f (2 * p + s)) ∧ c ≤ f (2 * p + s) := by
  intro p
  have hfl : 0 ≤ ⌊(L - s) / 2⌋ := Int.floor_nonneg.mpr (by linarith)
  have hinc' : ∀ i < p, f (2 * i + s) ≤ f (2 * (i + 1) + s) := fun i hi ↦ by
    have hiz : (i : ℤ) ≤ ⌊(L - s) / 2⌋ := by dsimp only [p] at hi; omega
    have hir : (i : ℝ) ≤ (L - s) / 2 := by exact_mod_cast Int.le_floor.mp hiz
    exact hinc i (by push_cast; linarith)
  have hdec' : ∀ i ≥ p, f (2 * (i + 1) + s) ≤ f (2 * i + s) := fun i hi ↦ by
    have hiz : ⌊(L - s) / 2⌋ + 1 ≤ (i : ℤ) := by dsimp only [p] at hi; omega
    have h2 : (⌊(L - s) / 2⌋ : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hiz
    exact hdec i (by push_cast; linarith [Int.lt_floor_add_one ((L - s) / 2)])
  exact ⟨fun j ↦ unimodal_le_peak (f := fun i ↦ f (2 * i + s)) p hinc' hdec' j,
    limit_le_of_antitone_from (f := fun i ↦ f (2 * i + s)) p hdec' (tendsto_parity_subseq s htend)⟩

private lemma unimodal_even_peak {f : ℕ → ℝ} {L c : ℝ} (hL : 0 < L)
    (hinc : ∀ i : ℕ, ((2 * i : ℕ) : ℝ) ≤ L → f (2 * i) ≤ f (2 * (i + 1)))
    (hdec : ∀ i : ℕ, L ≤ ((2 * i : ℕ) : ℝ) → f (2 * (i + 1)) ≤ f (2 * i))
    (htend : Tendsto f atTop (nhds c)) :
    (∀ j : ℕ, f (2 * j) ≤ f ((floorEven L).toNat + 2)) ∧ c ≤ f ((floorEven L).toNat + 2) := by
  have hfl : 0 ≤ ⌊L / 2⌋ := Int.floor_nonneg.mpr (by linarith)
  have hidx : 2 * (⌊(L - (0 : ℕ)) / 2⌋.toNat + 1) + 0 = (floorEven L).toNat + 2 := by
    simp only [Nat.cast_zero, sub_zero, add_zero]; unfold floorEven; omega
  have h := unimodal_parity_peak (f := f) 0 (by simpa using hL)
    (fun i hi ↦ by simpa only [add_zero] using hinc i (by simpa only [add_zero] using hi))
    (fun i hi ↦ by simpa only [add_zero] using hdec i (by simpa only [add_zero] using hi)) htend
  simpa only [hidx, add_zero] using h

private lemma unimodal_odd_peak {f : ℕ → ℝ} {L c : ℝ} (hL : 1 < L)
    (hinc : ∀ i : ℕ, ((2 * i + 1 : ℕ) : ℝ) ≤ L → f (2 * i + 1) ≤ f (2 * (i + 1) + 1))
    (hdec : ∀ i : ℕ, L ≤ ((2 * i + 1 : ℕ) : ℝ) → f (2 * (i + 1) + 1) ≤ f (2 * i + 1))
    (htend : Tendsto f atTop (nhds c)) :
    (∀ j : ℕ, f (2 * j + 1) ≤ f ((floorOdd L).toNat + 2)) ∧ c ≤ f ((floorOdd L).toNat + 2) := by
  have hfl : 0 ≤ ⌊(L - 1) / 2⌋ := Int.floor_nonneg.mpr (by linarith)
  have hidx : 2 * (⌊(L - (1 : ℕ)) / 2⌋.toNat + 1) + 1 = (floorOdd L).toNat + 2 := by
    simp only [Nat.cast_one]; unfold floorOdd; omega
  have h := unimodal_parity_peak (f := f) 1 (by simpa using hL) hinc hdec htend
  simpa only [hidx] using h

/-- V-shaped upper bound for parity subsequences $j \mapsto f(2j + s)$ ($s \in \{0, 1\}$). -/
private lemma vshaped_parity {f : ℕ → ℝ} {L c : ℝ} (s : ℕ)
    (hdec : ∀ i : ℕ, ((2 * i + s : ℕ) : ℝ) < L → f (2 * (i + 1) + s) ≤ f (2 * i + s))
    (hinc : ∀ i : ℕ, L ≤ ((2 * i + s : ℕ) : ℝ) → f (2 * i + s) ≤ f (2 * (i + 1) + s))
    (htend : Tendsto f atTop (nhds c)) :
    (∀ j : ℕ, f (2 * j + s) ≤ max (f s) c) ∧
      (∀ j : ℕ, ((2 * j + s : ℕ) : ℝ) < L →
        f (2 * (j + 1) + s) ≤ f (2 * j + s) ∧ f (2 * j + s) ≤ f s) := by
  set p := ⌈(L - s) / 2⌉.toNat
  have hdec' : ∀ i < p, f (2 * (i + 1) + s) ≤ f (2 * i + s) := fun i hi ↦ by
    have hir : (i : ℝ) < (L - s) / 2 := by simpa using Int.lt_ceil.mp (by omega : (i : ℤ) < _)
    exact hdec i (by push_cast; linarith)
  have hinc' : ∀ i ≥ p, f (2 * i + s) ≤ f (2 * (i + 1) + s) := fun i hi ↦ by
    have hir : (L - s) / 2 ≤ (i : ℝ) := by simpa using Int.ceil_le.mp (by omega : _ ≤ (i : ℤ))
    exact hinc i (by push_cast; linarith)
  refine ⟨fun j ↦ by
      simpa using vshaped_le_max (f := fun i ↦ f (2 * i + s)) p hdec' hinc'
        (tendsto_parity_subseq s htend) j,
    fun j hj ↦ ⟨hdec j hj, by
      simpa using step_ge_trans (f := fun i ↦ f (2 * i + s)) (Nat.zero_le j) fun i _ hij ↦
        hdec i (lt_trans (by exact_mod_cast (by omega : 2 * i + s < 2 * j + s)) hj)⟩⟩

end SequenceHelpers

/-! ### Part 1: Theorem 4 Base Cases (`eq:baseCase`) -/

section BaseCases

variable {K : ℕ}

/-- Theorem 4 (`eq:baseCase`), base case $0$: if $h(0) > r^*$, then $L(\omega, \omega^*) = 0$. -/
theorem firstCrossing_eq_zero {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    (h0 : ωStar ⬝ᵥ B < (ω ᵥ* P ^ 0) ⬝ᵥ B) :
    firstCrossing P B ω ωStar = (0 : ℕ∞) := by
  rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, firstCrossing_eq_coe_iff]
  exact ⟨h0, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩

/-- Theorem 4 (`eq:baseCase`), base case $1$: if $h(0) \le r^* < h(1)$, then
$L(\omega, \omega^*) = 1$. -/
theorem firstCrossing_eq_one {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    (h0 : (ω ᵥ* P ^ 0) ⬝ᵥ B ≤ ωStar ⬝ᵥ B) (h1 : ωStar ⬝ᵥ B < (ω ᵥ* P ^ 1) ⬝ᵥ B) :
    firstCrossing P B ω ωStar = (1 : ℕ∞) := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, firstCrossing_eq_coe_iff]
  exact ⟨h1, fun _ hk ↦ Nat.lt_one_iff.mp hk ▸ h0⟩

/-- Theorem 4 (`eq:baseCase`), base case $2$: if $\max\{h(0), h(1)\} \le r^* < h(2)$, then
$L(\omega, \omega^*) = 2$. -/
theorem firstCrossing_eq_two {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    (h01 : max ((ω ᵥ* P ^ 0) ⬝ᵥ B) ((ω ᵥ* P ^ 1) ⬝ᵥ B) ≤ ωStar ⬝ᵥ B)
    (h2 : ωStar ⬝ᵥ B < (ω ᵥ* P ^ 2) ⬝ᵥ B) :
    firstCrossing P B ω ωStar = (2 : ℕ∞) := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, firstCrossing_eq_coe_iff]
  refine ⟨h2, fun k hk ↦ ?_⟩
  rcases max_le_iff.mp h01 with ⟨h0, h1⟩
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · exact h0
  · exact h1

end BaseCases

/-! ### Part 2: Theorem 4, Case 1 (Real Diagonalizable $h(k) = a_1 b_1^k + a_2 b_2^k + c$) -/

section Case1

variable {K : ℕ}

/-- Theorem 4, Case 1.23 (symmetry): swapping $(a_1, b_1)$ and $(a_2, b_2)$ leaves the real
diagonalizable representation $h(k) = a_1 b_1^k + a_2 b_2^k + c$ invariant, reducing all remaining
sign and magnitude orderings to Cases 1.1–1.22. -/
theorem firstCrossing_case1_swap {P : Matrix (Fin K) (Fin K) ℝ} {B ω : Fin K → ℝ}
    {a₁ b₁ a₂ b₂ c : ℝ} :
    (∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a₁ * b₁ ^ k + a₂ * b₂ ^ k + c) ↔
      (∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a₂ * b₂ ^ k + a₁ * b₁ ^ k + c) := by
  constructor <;> intro hh k <;> rw [hh k] <;> ring

/-- Exact crossing time when $h(k) = a b^k + c$ for all $k \ge k_0$ with $0 < b < 1$ and $a < 0$. -/
private lemma firstCrossing_single_exp_eq {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a b c : ℝ} {k₀ : ℕ} (hge : ∀ k ≥ k₀, (ω ᵥ* P ^ k) ⬝ᵥ B = a * b ^ k + c)
    (hle0 : ∀ k < k₀, (ω ᵥ* P ^ k) ⬝ᵥ B ≤ ωStar ⬝ᵥ B)
    (hb₀ : 0 < b) (hb₁ : b < 1) (ha : a < 0)
    (hk₀ : (ω ᵥ* P ^ k₀) ⬝ᵥ B ≤ ωStar ⬝ᵥ B) (hrc : ωStar ⬝ᵥ B < c) :
    firstCrossing P B ω ωStar =
      ((⌊Real.logb b ((c - ωStar ⬝ᵥ B) / -a)⌋.toNat + 1 : ℕ) : ℕ∞) := by
  set y := (c - ωStar ⬝ᵥ B) / -a
  have hneg : 0 < -a := by linarith
  have hy_pos : 0 < y := div_pos (by linarith) hneg
  have hk₀' : a * b ^ k₀ + c ≤ ωStar ⬝ᵥ B := by rwa [hge k₀ le_rfl] at hk₀
  have hy_le : y ≤ b ^ k₀ := (div_le_iff₀ hneg).mpr (by linarith)
  have hlog_ge : (k₀ : ℝ) ≤ Real.logb b y :=
    (le_pow_iff_le_logb_of_lt_one hb₀ hb₁ hy_pos k₀).mp hy_le
  have hfl_ge : (k₀ : ℤ) ≤ ⌊Real.logb b y⌋ := Int.le_floor.mpr (by exact_mod_cast hlog_ge)
  have hiff : ∀ k ≥ k₀, (ωStar ⬝ᵥ B < (ω ᵥ* P ^ k) ⬝ᵥ B ↔ Real.logb b y < (k : ℝ)) := fun k hk ↦ by
    rw [hge k hk, ← pow_lt_iff_logb_lt_of_lt_one hb₀ hb₁ hy_pos k,
      show y = (c - ωStar ⬝ᵥ B) / -a from rfl, lt_div_iff₀ hneg]
    constructor <;> intro h <;> linarith
  rw [firstCrossing_eq_coe_iff]
  constructor
  · rw [hiff _ (by omega)]
    have htoNat : (⌊Real.logb b y⌋.toNat : ℝ) = (⌊Real.logb b y⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    push_cast; rw [htoNat]; exact Int.lt_floor_add_one _
  · intro k hk
    by_cases hlt : k < k₀
    · exact hle0 k hlt
    · rw [← not_lt, hiff k (not_lt.mp hlt), not_lt]
      have hkz : (k : ℤ) ≤ ⌊Real.logb b y⌋ := by omega
      exact (Int.cast_le.mpr hkz).trans (Int.floor_le _)

/-- Theorem 4, Case 1.1: $b_1 = b_2 > 0$, $|b_1| < 1$, and $a_1 + a_2 < 0$. -/
theorem firstCrossing_case1_1 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a₁ b₁ a₂ b₂ c : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a₁ * b₁ ^ k + a₂ * b₂ ^ k + c)
    (hb₁ : |b₁| < 1) (heq : b₁ = b₂) (hb₁_pos : 0 < b₁) (ha : a₁ + a₂ < 0) :
    ((ω ᵥ* P ^ 0) ⬝ᵥ B ≤ ωStar ⬝ᵥ B → ωStar ⬝ᵥ B < c →
      firstCrossing P B ω ωStar =
        ((⌊Real.logb b₁ ((c - ωStar ⬝ᵥ B) / -(a₁ + a₂))⌋.toNat + 1 : ℕ) : ℕ∞)) ∧
    (c ≤ ωStar ⬝ᵥ B → firstCrossing P B ω ωStar = (⊤ : ℕ∞)) := by
  subst heq
  have hsimp : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = (a₁ + a₂) * b₁ ^ k + c := fun k ↦ by rw [hh k]; ring
  refine ⟨fun h0 hrc ↦ firstCrossing_single_exp_eq (k₀ := 0) (fun k _ ↦ hsimp k)
      (fun k hk ↦ absurd hk (Nat.not_lt_zero k)) hb₁_pos (abs_lt.mp hb₁).2 ha h0 hrc,
    fun hcr ↦ firstCrossing_eq_top_of_forall_le fun k ↦ ?_⟩
  rw [hsimp k]; nlinarith [pow_pos hb₁_pos k]

/-- Theorem 4, Case 1.2: $b_1 = b_2$, $|b_1| < 1$, and $b_1 < 0$ or $a_1 + a_2 \ge 0$
(generalizes $b_1 \ne 0$). -/
theorem firstCrossing_case1_2 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a₁ b₁ a₂ b₂ c : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a₁ * b₁ ^ k + a₂ * b₂ ^ k + c)
    (hb₁ : |b₁| < 1) (heq : b₁ = b₂) (hcase : b₁ < 0 ∨ 0 ≤ a₁ + a₂)
    (h01 : max ((ω ᵥ* P ^ 0) ⬝ᵥ B) ((ω ᵥ* P ^ 1) ⬝ᵥ B) ≤ ωStar ⬝ᵥ B) :
    firstCrossing P B ω ωStar = (⊤ : ℕ∞) := by
  subst heq
  rcases max_le_iff.mp h01 with ⟨h0, h1⟩
  have hsimp : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = (a₁ + a₂) * b₁ ^ k + c := fun k ↦ by rw [hh k]; ring
  refine firstCrossing_eq_top_of_forall_le fun k ↦ ?_
  rcases le_or_gt 0 (a₁ + a₂) with ha | ha
  · refine le_trans ?_ h0; rw [hsimp k, hsimp 0, pow_zero, mul_one]
    linarith [mul_le_mul_of_nonneg_left (neg_pow_le_one hb₁ k) ha]
  · have hb_neg : b₁ < 0 := hcase.resolve_right (not_le.mpr ha)
    cases k with
    | zero => exact h0
    | succ k' =>
        refine le_trans ?_ h1; rw [hsimp (k' + 1), hsimp 1, pow_one]
        nlinarith [neg_pow_ge_self hb_neg hb₁ (by omega : 1 ≤ k' + 1)]

/-- Theorem 4, Case 1.3 (repaired): $a_1 b_1 = 0$, $b_2 > 0$, $|b_2| < 1$, and $a_2 < 0$.
Repairs the source formula's $+ 2$ offset to $+ 1$ (see `counterexample_case1_3`). -/
theorem firstCrossing_case1_3 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a₁ b₁ a₂ b₂ c : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a₁ * b₁ ^ k + a₂ * b₂ ^ k + c)
    (hb₂ : |b₂| < 1) (hzero : a₁ * b₁ = 0) (hb₂_pos : 0 < b₂) (ha₂ : a₂ < 0) :
    (max ((ω ᵥ* P ^ 0) ⬝ᵥ B) ((ω ᵥ* P ^ 1) ⬝ᵥ B) ≤ ωStar ⬝ᵥ B → ωStar ⬝ᵥ B < c →
      firstCrossing P B ω ωStar =
        ((⌊Real.logb b₂ ((c - ωStar ⬝ᵥ B) / -a₂)⌋.toNat + 1 : ℕ) : ℕ∞)) ∧
    (max ((ω ᵥ* P ^ 0) ⬝ᵥ B) c ≤ ωStar ⬝ᵥ B → firstCrossing P B ω ωStar = (⊤ : ℕ∞)) := by
  have hge1 : ∀ k ≥ 1, (ω ᵥ* P ^ k) ⬝ᵥ B = a₂ * b₂ ^ k + c := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [hh (m + 1), pow_succ', ← mul_assoc, hzero, zero_mul, zero_add]
  refine ⟨fun h01 hrc ↦ ?_, fun h0c ↦ ?_⟩
  · rcases max_le_iff.mp h01 with ⟨h0, h1⟩
    exact firstCrossing_single_exp_eq (k₀ := 1) hge1 (fun _ hk ↦ Nat.lt_one_iff.mp hk ▸ h0)
      hb₂_pos (abs_lt.mp hb₂).2 ha₂ h1 hrc
  · rcases max_le_iff.mp h0c with ⟨h0, hcr⟩
    refine firstCrossing_eq_top_of_forall_le fun k ↦ ?_
    cases k with
    | zero => exact h0
    | succ k' => rw [hge1 (k' + 1) (Nat.succ_pos k')]; nlinarith [pow_pos hb₂_pos (k' + 1)]

/-- Theorem 4, Case 1.4: $a_1 b_1 = 0$, $|b_2| < 1$, and $b_2 \le 0$ or $a_2 \ge 0$. -/
theorem firstCrossing_case1_4 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a₁ b₁ a₂ b₂ c : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a₁ * b₁ ^ k + a₂ * b₂ ^ k + c)
    (hb₂ : |b₂| < 1) (hzero : a₁ * b₁ = 0) (hcase : b₂ ≤ 0 ∨ 0 ≤ a₂)
    (h012 : max (max ((ω ᵥ* P ^ 0) ⬝ᵥ B) ((ω ᵥ* P ^ 1) ⬝ᵥ B)) ((ω ᵥ* P ^ 2) ⬝ᵥ B) ≤
      ωStar ⬝ᵥ B) :
    firstCrossing P B ω ωStar = (⊤ : ℕ∞) := by
  rcases max_le_iff.mp h012 with ⟨h01, h2⟩
  rcases max_le_iff.mp h01 with ⟨h0, h1⟩
  have hge1 : ∀ k ≥ 1, (ω ᵥ* P ^ k) ⬝ᵥ B = a₂ * b₂ ^ k + c := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [hh (m + 1), pow_succ', ← mul_assoc, hzero, zero_mul, zero_add]
  refine firstCrossing_eq_top_of_forall_le fun k ↦ ?_
  cases k with
  | zero => exact h0
  | succ k' =>
      have hk : 1 ≤ k' + 1 := Nat.succ_pos k'
      rcases lt_trichotomy b₂ 0 with hb_neg | rfl | hb_pos
      · rcases le_or_gt 0 a₂ with ha | ha
        · refine le_trans ?_ h2
          rw [hge1 _ hk, hge1 2 (by omega)]; nlinarith [neg_pow_le_sq_of_neg hb_neg hb₂ hk]
        · refine le_trans ?_ h1
          rw [hge1 _ hk, hge1 1 le_rfl, pow_one]; nlinarith [neg_pow_ge_self hb_neg hb₂ hk]
      · refine le_trans (le_of_eq ?_) h1
        rw [hge1 _ hk, hge1 1 le_rfl, zero_pow (Nat.succ_ne_zero k'), pow_one]
      · have ha : 0 ≤ a₂ := hcase.resolve_left (not_le.mpr hb_pos)
        refine le_trans ?_ h1; rw [hge1 _ hk, hge1 1 le_rfl, pow_one]
        nlinarith [show b₂ ^ (k' + 1) ≤ b₂ by
          simpa [pow_one] using pow_le_pow_of_le_one hb_pos.le (abs_lt.mp hb₂).2.le hk]

/-- Theorem 4, Case 1.5 (repaired): $a_2 b_2 = 0$, $b_1 > 0$, $|b_1| < 1$, and $a_1 < 0$.
Symmetric to Case 1.3 via `firstCrossing_case1_swap`. -/
theorem firstCrossing_case1_5 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a₁ b₁ a₂ b₂ c : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a₁ * b₁ ^ k + a₂ * b₂ ^ k + c)
    (hb₁ : |b₁| < 1) (hzero : a₂ * b₂ = 0) (hb₁_pos : 0 < b₁) (ha₁ : a₁ < 0) :
    (max ((ω ᵥ* P ^ 0) ⬝ᵥ B) ((ω ᵥ* P ^ 1) ⬝ᵥ B) ≤ ωStar ⬝ᵥ B → ωStar ⬝ᵥ B < c →
      firstCrossing P B ω ωStar =
        ((⌊Real.logb b₁ ((c - ωStar ⬝ᵥ B) / -a₁)⌋.toNat + 1 : ℕ) : ℕ∞)) ∧
    (max ((ω ᵥ* P ^ 0) ⬝ᵥ B) c ≤ ωStar ⬝ᵥ B → firstCrossing P B ω ωStar = (⊤ : ℕ∞)) :=
  firstCrossing_case1_3 ((firstCrossing_case1_swap (P := P) (B := B) (ω := ω)).mp hh)
    hb₁ hzero hb₁_pos ha₁

/-- Theorem 4, Case 1.6: $a_2 b_2 = 0$, $|b_1| < 1$, and $b_1 \le 0$ or $a_1 \ge 0$.
Symmetric to Case 1.4 via `firstCrossing_case1_swap`. -/
theorem firstCrossing_case1_6 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a₁ b₁ a₂ b₂ c : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a₁ * b₁ ^ k + a₂ * b₂ ^ k + c)
    (hb₁ : |b₁| < 1) (hzero : a₂ * b₂ = 0) (hcase : b₁ ≤ 0 ∨ 0 ≤ a₁)
    (h012 : max (max ((ω ᵥ* P ^ 0) ⬝ᵥ B) ((ω ᵥ* P ^ 1) ⬝ᵥ B)) ((ω ᵥ* P ^ 2) ⬝ᵥ B) ≤
      ωStar ⬝ᵥ B) :
    firstCrossing P B ω ωStar = (⊤ : ℕ∞) :=
  firstCrossing_case1_4 ((firstCrossing_case1_swap (P := P) (B := B) (ω := ω)).mp hh)
    hb₁ hzero hcase h012

/-- Theorem 4, Case 1.7: $a_1, a_2, b_1, b_2 > 0$ and $|b_1|, |b_2| < 1$. -/
theorem firstCrossing_case1_7 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a₁ b₁ a₂ b₂ c : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a₁ * b₁ ^ k + a₂ * b₂ ^ k + c)
    (hb₁ : |b₁| < 1) (hb₂ : |b₂| < 1) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hb₁_pos : 0 < b₁) (hb₂_pos : 0 < b₂) (h0 : (ω ᵥ* P ^ 0) ⬝ᵥ B ≤ ωStar ⬝ᵥ B) :
    firstCrossing P B ω ωStar = (⊤ : ℕ∞) := by
  refine firstCrossing_eq_top_of_forall_le fun k ↦ le_trans ?_ h0
  rw [hh k, hh 0, pow_zero, pow_zero, mul_one, mul_one]
  nlinarith [pow_le_one₀ hb₁_pos.le (abs_lt.mp hb₁).2.le (n := k),
    pow_le_one₀ hb₂_pos.le (abs_lt.mp hb₂).2.le (n := k)]

/-- 1-step difference and $z_0 > 0$ helpers for Cases 1.8–1.9 ($a_1 < 0 < a_2$, $b_1, b_2 > 0$). -/
private lemma case1_8_9_z0_pos {a₁ b₁ a₂ b₂ : ℝ} (hb₁ : |b₁| < 1) (hb₂ : |b₂| < 1)
    (ha₁ : a₁ < 0) (ha₂ : 0 < a₂) : 0 < -(a₂ * (1 - b₂)) / (a₁ * (1 - b₁)) :=
  div_pos_of_neg_of_neg (by nlinarith [(abs_lt.mp hb₂).2]) (by nlinarith [(abs_lt.mp hb₁).2])

private lemma case1_8_9_diff {a₁ b₁ a₂ b₂ c : ℝ} (hb₁ : |b₁| < 1) (ha₁ : a₁ < 0)
    (hb₂_pos : 0 < b₂) (k : ℕ) :
    (a₁ * b₁ ^ (k + 1) + a₂ * b₂ ^ (k + 1) + c) - (a₁ * b₁ ^ k + a₂ * b₂ ^ k + c) =
      (-a₁) * (1 - b₁) * b₂ ^ k * ((b₁ / b₂) ^ k - -(a₂ * (1 - b₂)) / (a₁ * (1 - b₁))) := by
  have h1mb1 : 1 - b₁ ≠ 0 := by linarith [(abs_lt.mp hb₁).2]
  have hb2ne : b₂ ^ k ≠ 0 := (pow_pos hb₂_pos k).ne'
  rw [pow_succ, pow_succ, div_pow]; field_simp [ha₁.ne, h1mb1, hb2ne]; ring

/-- Theorem 4, Case 1.8: $a_1 < 0 < a_2$ and $0 < b_2 < b_1 < 1$. -/
theorem firstCrossing_case1_8 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a₁ b₁ a₂ b₂ c : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a₁ * b₁ ^ k + a₂ * b₂ ^ k + c)
    (hb₁ : |b₁| < 1) (hb₂ : |b₂| < 1) (ha₁ : a₁ < 0) (ha₂ : 0 < a₂)
    (hb₂_pos : 0 < b₂) (hord : b₂ < b₁) :
    let z₀ := -(a₂ * (1 - b₂)) / (a₁ * (1 - b₁))
    let kLo := max ⌈Real.logb (b₁ / b₂) z₀⌉ 0
    ((ω ᵥ* P ^ 0) ⬝ᵥ B ≤ ωStar ⬝ᵥ B → ωStar ⬝ᵥ B < c →
      (∃ n : ℕ, firstCrossing P B ω ωStar = (n : ℕ∞) ∧ kLo < (n : ℤ)) ∧
        ∀ k ≤ kLo.toNat, (ω ᵥ* P ^ k) ⬝ᵥ B ≤ ωStar ⬝ᵥ B) ∧
    (max ((ω ᵥ* P ^ 0) ⬝ᵥ B) c ≤ ωStar ⬝ᵥ B → firstCrossing P B ω ωStar = (⊤ : ℕ∞)) := by
  intro z₀ kLo
  have hr : 1 < b₁ / b₂ := (one_lt_div hb₂_pos).mpr hord
  have hden : 0 < (-a₁) * (1 - b₁) := mul_pos (by linarith) (by linarith [(abs_lt.mp hb₁).2])
  have hz₀_pos : 0 < z₀ := case1_8_9_z0_pos hb₁ hb₂ ha₁ ha₂
  have hdiff : ∀ k : ℕ, (ω ᵥ* P ^ (k + 1)) ⬝ᵥ B - (ω ᵥ* P ^ k) ⬝ᵥ B =
      (-a₁) * (1 - b₁) * b₂ ^ k * ((b₁ / b₂) ^ k - z₀) := fun k ↦ by
    rw [hh (k + 1), hh k]; exact case1_8_9_diff hb₁ ha₁ hb₂_pos k
  have hdec : ∀ k < kLo.toNat, (ω ᵥ* P ^ (k + 1)) ⬝ᵥ B ≤ (ω ᵥ* P ^ k) ⬝ᵥ B := fun k hk ↦ by
    have hpow : (b₁ / b₂) ^ k < z₀ := (pow_lt_iff_lt_logb_of_one_lt hr hz₀_pos k).mpr
      (Int.lt_ceil.mp (by dsimp only [kLo] at hk; omega))
    linarith [hdiff k, mul_neg_of_pos_of_neg (mul_pos hden (pow_pos hb₂_pos k)) (sub_neg.mpr hpow)]
  have hinc : ∀ k ≥ kLo.toNat, (ω ᵥ* P ^ k) ⬝ᵥ B ≤ (ω ᵥ* P ^ (k + 1)) ⬝ᵥ B := fun k hk ↦ by
    have hpow : z₀ ≤ (b₁ / b₂) ^ k := (le_pow_iff_logb_le_of_one_lt hr hz₀_pos k).mpr
      (Int.ceil_le.mp (by dsimp only [kLo] at hk; omega))
    linarith [hdiff k, mul_nonneg (mul_pos hden (pow_pos hb₂_pos k)).le (sub_nonneg.mpr hpow)]
  have htend := tendsto_h hh hb₁ hb₂
  refine ⟨fun h0 hrc ↦ ?_, fun h0c ↦ firstCrossing_eq_top_of_forall_le fun k ↦
    (vshaped_le_max (f := fun i ↦ (ω ᵥ* P ^ i) ⬝ᵥ B) kLo.toNat hdec hinc htend k).trans h0c⟩
  have hle_prefix : ∀ k ≤ kLo.toNat, (ω ᵥ* P ^ k) ⬝ᵥ B ≤ ωStar ⬝ᵥ B := fun k hk ↦
    (step_ge_trans (f := fun i ↦ (ω ᵥ* P ^ i) ⬝ᵥ B) (Nat.zero_le k)
      fun i _ hik ↦ hdec i (hik.trans_le hk)).trans h0
  rcases firstCrossing_eq_of_bdd_below (N := kLo.toNat + 1)
      (fun k hk ↦ hle_prefix k (by omega)) (exists_lt_of_tendsto htend hrc) with ⟨n, hn, hnge⟩
  exact ⟨⟨n, hn, by have : 0 ≤ kLo := le_max_right _ _; omega⟩, hle_prefix⟩

/-- Theorem 4, Case 1.9: $a_1 < 0 < a_2$ and $0 < b_1 < b_2 < 1$. -/
theorem firstCrossing_case1_9 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a₁ b₁ a₂ b₂ c : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a₁ * b₁ ^ k + a₂ * b₂ ^ k + c)
    (hb₁ : |b₁| < 1) (hb₂ : |b₂| < 1) (ha₁ : a₁ < 0) (ha₂ : 0 < a₂)
    (hb₁_pos : 0 < b₁) (hord : b₁ < b₂) :
    let z₀ := -(a₂ * (1 - b₂)) / (a₁ * (1 - b₁))
    let kHi := ⌊Real.logb (b₁ / b₂) z₀⌋.toNat + 1
    (z₀ < 1 → (ω ᵥ* P ^ 0) ⬝ᵥ B ≤ ωStar ⬝ᵥ B → ωStar ⬝ᵥ B < (ω ᵥ* P ^ kHi) ⬝ᵥ B →
      ∃ n : ℕ, firstCrossing P B ω ωStar = (n : ℕ∞) ∧ 0 < n ∧ n ≤ kHi) ∧
    (((1 ≤ z₀ ∧ (ω ᵥ* P ^ 0) ⬝ᵥ B ≤ ωStar ⬝ᵥ B) ∨
      (z₀ < 1 ∧ (ω ᵥ* P ^ kHi) ⬝ᵥ B ≤ ωStar ⬝ᵥ B)) →
      firstCrossing P B ω ωStar = (⊤ : ℕ∞)) := by
  intro z₀ kHi
  have hb₂_pos : 0 < b₂ := hb₁_pos.trans hord
  have hr₀ : 0 < b₁ / b₂ := div_pos hb₁_pos hb₂_pos
  have hr₁ : b₁ / b₂ < 1 := (div_lt_one hb₂_pos).mpr hord
  have hden : 0 < (-a₁) * (1 - b₁) := mul_pos (by linarith) (by linarith [(abs_lt.mp hb₁).2])
  have hz₀_pos : 0 < z₀ := case1_8_9_z0_pos hb₁ hb₂ ha₁ ha₂
  have hdiff : ∀ k : ℕ, (ω ᵥ* P ^ (k + 1)) ⬝ᵥ B - (ω ᵥ* P ^ k) ⬝ᵥ B =
      (-a₁) * (1 - b₁) * b₂ ^ k * ((b₁ / b₂) ^ k - z₀) := fun k ↦ by
    rw [hh (k + 1), hh k]; exact case1_8_9_diff hb₁ ha₁ hb₂_pos k
  refine ⟨fun _ h0 hhi ↦ firstCrossing_eq_of_bounds (N := 1) (M := kHi)
      (fun _ hk ↦ Nat.lt_one_iff.mp hk ▸ h0) ⟨kHi, le_rfl, hhi⟩, ?_⟩
  rintro (⟨hz, h0⟩ | ⟨hz, hhi⟩)
  · refine firstCrossing_eq_top_of_forall_le fun k ↦
      (le_zero_of_antitone (f := fun i ↦ (ω ᵥ* P ^ i) ⬝ᵥ B) (fun j ↦ ?_) k).trans h0
    have hpow : (b₁ / b₂) ^ j ≤ z₀ := (pow_le_one₀ hr₀.le hr₁.le).trans hz
    linarith [hdiff j,
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hden (pow_pos hb₂_pos j)).le (sub_nonpos.mpr hpow)]
  · have hfl : 0 ≤ ⌊Real.logb (b₁ / b₂) z₀⌋ :=
      Int.floor_nonneg.mpr (Real.logb_pos_of_base_lt_one hr₀ hr₁ hz₀_pos hz).le
    refine firstCrossing_eq_top_of_forall_le fun k ↦
      (unimodal_le_peak (f := fun i ↦ (ω ᵥ* P ^ i) ⬝ᵥ B) kHi ?_ ?_ k).trans hhi
    · intro j hj
      have hpow : z₀ ≤ (b₁ / b₂) ^ j := (le_pow_iff_le_logb_of_lt_one hr₀ hr₁ hz₀_pos j).mpr
        ((Int.cast_le.mpr (by omega : (j : ℤ) ≤ _)).trans (Int.floor_le _))
      linarith [hdiff j, mul_nonneg (mul_pos hden (pow_pos hb₂_pos j)).le (sub_nonneg.mpr hpow)]
    · intro j hj
      have hpow : (b₁ / b₂) ^ j < z₀ := (pow_lt_iff_logb_lt_of_lt_one hr₀ hr₁ hz₀_pos j).mpr
        ((Int.lt_floor_add_one _).trans_le (by exact_mod_cast (by omega : _ + 1 ≤ (j : ℤ))))
      linarith [hdiff j,
        mul_neg_of_pos_of_neg (mul_pos hden (pow_pos hb₂_pos j)) (sub_neg.mpr hpow)]

/-- Theorem 4, Case 1.10: $a_1, a_2, b_2 > 0$ and $|b_1|, |b_2| < 1$ (generalizes $b_1 < 0$). -/
theorem firstCrossing_case1_10 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a₁ b₁ a₂ b₂ c : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a₁ * b₁ ^ k + a₂ * b₂ ^ k + c)
    (hb₁ : |b₁| < 1) (hb₂ : |b₂| < 1) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hb₂_pos : 0 < b₂) (h0 : (ω ᵥ* P ^ 0) ⬝ᵥ B ≤ ωStar ⬝ᵥ B) :
    firstCrossing P B ω ωStar = (⊤ : ℕ∞) := by
  refine firstCrossing_eq_top_of_forall_le fun k ↦ le_trans ?_ h0
  rw [hh k, hh 0, pow_zero, pow_zero, mul_one, mul_one]
  nlinarith [neg_pow_le_one hb₁ k, pow_le_one₀ hb₂_pos.le (abs_lt.mp hb₂).2.le (n := k)]

/-- Theorem 4, Case 1.11: $a_1, b_1 < 0 < a_2, b_2$ and $|b_1|, |b_2| < 1$. -/
theorem firstCrossing_case1_11 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a₁ b₁ a₂ b₂ c : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a₁ * b₁ ^ k + a₂ * b₂ ^ k + c)
    (hb₁ : |b₁| < 1) (hb₂ : |b₂| < 1) (ha₁ : a₁ < 0) (hb₁_neg : b₁ < 0)
    (ha₂ : 0 < a₂) (hb₂_pos : 0 < b₂)
    (h01 : max ((ω ᵥ* P ^ 0) ⬝ᵥ B) ((ω ᵥ* P ^ 1) ⬝ᵥ B) ≤ ωStar ⬝ᵥ B) :
    firstCrossing P B ω ωStar = (⊤ : ℕ∞) := by
  rcases max_le_iff.mp h01 with ⟨h0, h1⟩
  refine firstCrossing_eq_top_of_forall_le fun k ↦ ?_
  cases k with
  | zero => exact h0
  | succ k' =>
      refine le_trans ?_ h1; rw [hh (k' + 1), hh 1, pow_one, pow_one]
      nlinarith [neg_pow_ge_self hb₁_neg hb₁ (by omega : 1 ≤ k' + 1),
        show b₂ ^ (k' + 1) ≤ b₂ by
          simpa [pow_one] using
            pow_le_pow_of_le_one hb₂_pos.le (abs_lt.mp hb₂).2.le (Nat.succ_pos k')]

private lemma firstCrossing_eq_top_of_parity {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    (he : ∀ j : ℕ, (ω ᵥ* P ^ (2 * j)) ⬝ᵥ B ≤ ωStar ⬝ᵥ B)
    (ho : ∀ j : ℕ, (ω ᵥ* P ^ (2 * j + 1)) ⬝ᵥ B ≤ ωStar ⬝ᵥ B) :
    firstCrossing P B ω ωStar = (⊤ : ℕ∞) :=
  firstCrossing_eq_top_of_forall_le fun k ↦ by
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [← two_mul]; exact he j
    · exact ho j

/-- Step helpers for Cases 1.12–1.13 ($a_2, b_1 < 0 < a_1, b_2$): $h(2j+1) < h(2j+2)$ and
2-step even difference sign equivalences. -/
private lemma case1_12_13_odd_lt_even {a₁ b₁ a₂ b₂ c : ℝ}
    (hb₂ : |b₂| < 1) (ha₂ : a₂ < 0) (hb₁_neg : b₁ < 0) (ha₁ : 0 < a₁) (hb₂_pos : 0 < b₂)
    (j : ℕ) :
    a₁ * b₁ ^ (2 * j + 1) + a₂ * b₂ ^ (2 * j + 1) + c <
      a₁ * b₁ ^ (2 * j + 2) + a₂ * b₂ ^ (2 * j + 2) + c := by
  have hb₂_lt : b₂ < 1 := (abs_lt.mp hb₂).2
  have hodd : b₁ ^ (2 * j + 1) < 0 := by
    rw [pow_succ, pow_mul]; exact mul_neg_of_pos_of_neg (pow_pos (sq_pos_of_neg hb₁_neg) j) hb₁_neg
  have hev : 0 < b₁ ^ (2 * j + 2) := by
    rw [show 2 * j + 2 = 2 * (j + 1) by ring, pow_mul]
    exact pow_pos (sq_pos_of_neg hb₁_neg) (j + 1)
  have h2 : b₂ ^ (2 * j + 2) < b₂ ^ (2 * j + 1) := by
    rw [pow_succ]; nlinarith [pow_pos hb₂_pos (2 * j + 1)]
  nlinarith

private lemma case1_12_13_even_steps {a₁ b₁ a₂ b₂ c : ℝ}
    (hb₁ : |b₁| < 1) (ha₁ : 0 < a₁) (hb₂_pos : 0 < b₂) (j : ℕ) :
    let f : ℕ → ℝ := fun k ↦ a₁ * b₁ ^ k + a₂ * b₂ ^ k + c
    let z₁ := -(a₂ * (1 - b₂ ^ 2)) / (a₁ * (1 - b₁ ^ 2))
    ((-b₁ / b₂) ^ (2 * j) ≤ z₁ → f (2 * j) ≤ f (2 * (j + 1))) ∧
      (z₁ ≤ (-b₁ / b₂) ^ (2 * j) → f (2 * (j + 1)) ≤ f (2 * j)) := by
  intro f z₁
  have h1mb1 : 0 < 1 - b₁ ^ 2 := sub_pos.mpr (sq_lt_one_of_abs_lt_one hb₁)
  have hfac : 0 < a₁ * (1 - b₁ ^ 2) * b₂ ^ (2 * j) :=
    mul_pos (mul_pos ha₁ h1mb1) (pow_pos hb₂_pos _)
  have hdiff : f (2 * (j + 1)) - f (2 * j) =
      a₁ * (1 - b₁ ^ 2) * b₂ ^ (2 * j) * (z₁ - (-b₁ / b₂) ^ (2 * j)) := by
    dsimp only [f, z₁]
    have hb2ne : b₂ ^ (2 * j) ≠ 0 := (pow_pos hb₂_pos _).ne'
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, div_pow, neg_pow_even]
    field_simp [ha₁.ne', h1mb1.ne', hb2ne]; ring
  exact ⟨fun h ↦ by linarith [mul_nonneg hfac.le (sub_nonneg.mpr h)],
    fun h ↦ by linarith [mul_nonpos_of_nonneg_of_nonpos hfac.le (sub_nonpos.mpr h)]⟩

/-- Theorem 4, Case 1.12 (repaired): $a_2, b_1 < 0 < a_1, b_2$ and $b_2 < |b_1| < 1$.
Repairs the source's negative base $b_1 / b_2$ to $-b_1 / b_2 > 1$ and $\lfloor \cdot \rfloor$ to
`floorEven` (see `counterexample_case1_12`). -/
theorem firstCrossing_case1_12 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a₁ b₁ a₂ b₂ c : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a₁ * b₁ ^ k + a₂ * b₂ ^ k + c)
    (hb₁ : |b₁| < 1) (hb₂ : |b₂| < 1) (ha₂ : a₂ < 0) (hb₁_neg : b₁ < 0)
    (ha₁ : 0 < a₁) (hb₂_pos : 0 < b₂) (hord : b₂ < |b₁|) :
    let z₁ := -(a₂ * (1 - b₂ ^ 2)) / (a₁ * (1 - b₁ ^ 2))
    let kHi := (floorEven (Real.logb (-b₁ / b₂) z₁)).toNat + 2
    (1 < z₁ → (ω ᵥ* P ^ 0) ⬝ᵥ B ≤ ωStar ⬝ᵥ B → ωStar ⬝ᵥ B < (ω ᵥ* P ^ kHi) ⬝ᵥ B →
      ∃ n : ℕ, firstCrossing P B ω ωStar = (n : ℕ∞) ∧ 0 < n ∧ n ≤ kHi) ∧
    (((z₁ ≤ 1 ∧ (ω ᵥ* P ^ 0) ⬝ᵥ B ≤ ωStar ⬝ᵥ B) ∨
      (1 < z₁ ∧ (ω ᵥ* P ^ kHi) ⬝ᵥ B ≤ ωStar ⬝ᵥ B)) →
      firstCrossing P B ω ωStar = (⊤ : ℕ∞)) := by
  intro z₁ kHi
  have hr : 1 < -b₁ / b₂ := by rw [one_lt_div hb₂_pos]; rwa [abs_of_neg hb₁_neg] at hord
  have hodd_lt : ∀ j : ℕ, (ω ᵥ* P ^ (2 * j + 1)) ⬝ᵥ B < (ω ᵥ* P ^ (2 * (j + 1))) ⬝ᵥ B :=
    fun j ↦ by
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, hh (2 * j + 1), hh (2 * j + 2)]
      exact case1_12_13_odd_lt_even hb₂ ha₂ hb₁_neg ha₁ hb₂_pos j
  have hsteps := fun j ↦ case1_12_13_even_steps (a₂ := a₂) (c := c) hb₁ ha₁ hb₂_pos j
  refine ⟨fun _ h0 hhi ↦ firstCrossing_eq_of_bounds (N := 1) (M := kHi)
      (fun _ hk ↦ Nat.lt_one_iff.mp hk ▸ h0) ⟨kHi, le_rfl, hhi⟩, ?_⟩
  rintro (⟨hz, h0⟩ | ⟨hz, hhi⟩)
  · have hev_le : ∀ j : ℕ, (ω ᵥ* P ^ (2 * j)) ⬝ᵥ B ≤ (ω ᵥ* P ^ 0) ⬝ᵥ B :=
      le_zero_of_antitone fun i ↦ by
        rw [hh (2 * (i + 1)), hh (2 * i)]; exact (hsteps i).2 (hz.trans (one_le_pow₀ hr.le))
    exact firstCrossing_eq_top_of_parity (fun j ↦ (hev_le j).trans h0)
      (fun j ↦ (hodd_lt j).le.trans ((hev_le (j + 1)).trans h0))
  · have hz₀ : 0 < z₁ := zero_lt_one.trans hz
    have hpeak := unimodal_even_peak (f := fun k ↦ (ω ᵥ* P ^ k) ⬝ᵥ B) (Real.logb_pos hr hz)
      (fun i hi ↦ by
        rw [hh (2 * i), hh (2 * (i + 1))]
        exact (hsteps i).1 ((pow_le_iff_le_logb_of_one_lt hr hz₀ (2 * i)).mpr hi))
      (fun i hi ↦ by
        rw [hh (2 * i), hh (2 * (i + 1))]
        exact (hsteps i).2 ((le_pow_iff_logb_le_of_one_lt hr hz₀ (2 * i)).mpr hi))
      (tendsto_h hh hb₁ hb₂)
    exact firstCrossing_eq_top_of_parity (fun j ↦ (hpeak.1 j).trans hhi)
      (fun j ↦ (hodd_lt j).le.trans ((hpeak.1 (j + 1)).trans hhi))

/-- Theorem 4, Case 1.13 (repaired logarithm base): $a_2, b_1 < 0 < a_1, b_2$ and $|b_1| < b_2 < 1$.
Repairs the source's negative base $b_1 / b_2$ to $-b_1 / b_2 \in (0, 1)$. -/
theorem firstCrossing_case1_13 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a₁ b₁ a₂ b₂ c : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a₁ * b₁ ^ k + a₂ * b₂ ^ k + c)
    (hb₁ : |b₁| < 1) (hb₂ : |b₂| < 1) (ha₂ : a₂ < 0) (hb₁_neg : b₁ < 0)
    (ha₁ : 0 < a₁) (hb₂_pos : 0 < b₂) (hord : |b₁| < b₂) :
    let z₁ := -(a₂ * (1 - b₂ ^ 2)) / (a₁ * (1 - b₁ ^ 2))
    let kLo := max ⌈Real.logb (-b₁ / b₂) z₁⌉ 1
    ((ω ᵥ* P ^ 0) ⬝ᵥ B ≤ ωStar ⬝ᵥ B → ωStar ⬝ᵥ B < c →
      ∃ n : ℕ, firstCrossing P B ω ωStar = (n : ℕ∞) ∧ kLo ≤ (n : ℤ)) ∧
    (max ((ω ᵥ* P ^ 0) ⬝ᵥ B) c ≤ ωStar ⬝ᵥ B → firstCrossing P B ω ωStar = (⊤ : ℕ∞)) := by
  intro z₁ kLo
  have hr₀ : 0 < -b₁ / b₂ := div_pos (by linarith) hb₂_pos
  have hr₁ : -b₁ / b₂ < 1 := by rw [div_lt_one hb₂_pos]; rwa [abs_of_neg hb₁_neg] at hord
  have hz₁_pos : 0 < z₁ := div_pos (by nlinarith [sq_lt_one_of_abs_lt_one hb₂])
    (mul_pos ha₁ (sub_pos.mpr (sq_lt_one_of_abs_lt_one hb₁)))
  have hodd_lt : ∀ j : ℕ, (ω ᵥ* P ^ (2 * j + 1)) ⬝ᵥ B < (ω ᵥ* P ^ (2 * (j + 1))) ⬝ᵥ B :=
    fun j ↦ by
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, hh (2 * j + 1), hh (2 * j + 2)]
      exact case1_12_13_odd_lt_even hb₂ ha₂ hb₁_neg ha₁ hb₂_pos j
  have hsteps := fun j ↦ case1_12_13_even_steps (a₂ := a₂) (c := c) hb₁ ha₁ hb₂_pos j
  have htend := tendsto_h hh hb₁ hb₂
  have hv := vshaped_parity (f := fun k ↦ (ω ᵥ* P ^ k) ⬝ᵥ B) (L := Real.logb (-b₁ / b₂) z₁) 0
    (fun i hi ↦ by
      simp only [add_zero] at hi ⊢; rw [hh (2 * i), hh (2 * (i + 1))]
      exact (hsteps i).2 ((lt_pow_iff_lt_logb_of_lt_one hr₀ hr₁ hz₁_pos (2 * i)).mpr hi).le)
    (fun i hi ↦ by
      simp only [add_zero] at hi ⊢; rw [hh (2 * i), hh (2 * (i + 1))]
      exact (hsteps i).1 ((pow_le_iff_logb_le_of_lt_one hr₀ hr₁ hz₁_pos (2 * i)).mpr hi)) htend
  refine ⟨fun h0 hrc ↦ ?_, fun h0c ↦ firstCrossing_eq_top_of_parity
    (fun j ↦ le_trans (by simpa using hv.1 j) h0c)
    (fun j ↦ (hodd_lt j).le.trans (le_trans (by simpa using hv.1 (j + 1)) h0c))⟩
  have hle_prefix : ∀ k < kLo.toNat, (ω ᵥ* P ^ k) ⬝ᵥ B ≤ ωStar ⬝ᵥ B := by
    intro k hk
    cases k with
    | zero => exact h0
    | succ k' =>
        have hkz : ((k' + 1 : ℕ) : ℤ) < ⌈Real.logb (-b₁ / b₂) z₁⌉ := by
          dsimp only [kLo] at hk; omega
        rcases Nat.even_or_odd (k' + 1) with ⟨j, hj⟩ | ⟨j, hj⟩
        · rw [hj, ← two_mul]
          have h2j : ((2 * j + 0 : ℕ) : ℝ) < Real.logb (-b₁ / b₂) z₁ := Int.lt_ceil.mp (by omega)
          exact le_trans (by simpa using (hv.2 j h2j).2) h0
        · rw [hj]
          have h2j : ((2 * j + 0 : ℕ) : ℝ) < Real.logb (-b₁ / b₂) z₁ := Int.lt_ceil.mp (by omega)
          have hstep : (ω ᵥ* P ^ (2 * (j + 1))) ⬝ᵥ B ≤ (ω ᵥ* P ^ (2 * j)) ⬝ᵥ B := by
            simpa using (hv.2 j h2j).1
          exact ((hodd_lt j).le.trans hstep).trans (le_trans (by simpa using (hv.2 j h2j).2) h0)
  rcases firstCrossing_eq_of_bdd_below hle_prefix (exists_lt_of_tendsto htend hrc) with ⟨n, hn, hng⟩
  have hnn : 0 ≤ kLo := le_trans zero_le_one (le_max_right _ _)
  exact ⟨n, hn, by omega⟩

/-- Theorem 4, Case 1.14: $a_2, b_1 < 0 < a_1, b_2$ and $|b_1| = b_2 < 1$. -/
theorem firstCrossing_case1_14 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a₁ b₁ a₂ b₂ c : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a₁ * b₁ ^ k + a₂ * b₂ ^ k + c)
    (hb₁ : |b₁| < 1) (hb₂ : |b₂| < 1) (ha₂ : a₂ < 0) (hb₁_neg : b₁ < 0)
    (ha₁ : 0 < a₁) (hb₂_pos : 0 < b₂) (heq : |b₁| = b₂) :
    ((ω ᵥ* P ^ 0) ⬝ᵥ B ≤ ωStar ⬝ᵥ B → ωStar ⬝ᵥ B < c →
      ∃ n : ℕ, firstCrossing P B ω ωStar = (n : ℕ∞) ∧ 1 ≤ n) ∧
    (max ((ω ᵥ* P ^ 0) ⬝ᵥ B) c ≤ ωStar ⬝ᵥ B → firstCrossing P B ω ωStar = (⊤ : ℕ∞)) := by
  have hb1_eq : b₁ = -b₂ := by rw [abs_of_neg hb₁_neg] at heq; linarith
  have hb₂_lt : b₂ < 1 := (abs_lt.mp hb₂).2
  refine ⟨fun h0 hrc ↦ firstCrossing_eq_of_bdd_below (N := 1)
      (fun _ hk ↦ Nat.lt_one_iff.mp hk ▸ h0) (exists_lt_of_tendsto (tendsto_h hh hb₁ hb₂) hrc),
    fun h0c ↦ ?_⟩
  rcases max_le_iff.mp h0c with ⟨h0, hcr⟩
  refine firstCrossing_eq_top_of_parity (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [hh (2 * j), hb1_eq, neg_pow_even]
    have h0' : a₁ + a₂ + c ≤ ωStar ⬝ᵥ B := by
      have := h0; rw [hh 0, pow_zero, pow_zero, mul_one, mul_one] at this; exact this
    rcases le_or_gt 0 (a₁ + a₂) with ha | ha <;>
      nlinarith [pow_pos hb₂_pos (2 * j), pow_le_one₀ hb₂_pos.le hb₂_lt.le (n := 2 * j)]
  · rw [hh (2 * j + 1), hb1_eq, neg_pow_odd]; nlinarith [pow_pos hb₂_pos (2 * j + 1)]

/-- Theorem 4, Case 1.15: $a_1, a_2 > 0$ and $|b_1|, |b_2| < 1$ (generalizes $b_1, b_2 < 0$). -/
theorem firstCrossing_case1_15 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a₁ b₁ a₂ b₂ c : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a₁ * b₁ ^ k + a₂ * b₂ ^ k + c)
    (hb₁ : |b₁| < 1) (hb₂ : |b₂| < 1) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (h0 : (ω ᵥ* P ^ 0) ⬝ᵥ B ≤ ωStar ⬝ᵥ B) :
    firstCrossing P B ω ωStar = (⊤ : ℕ∞) := by
  refine firstCrossing_eq_top_of_forall_le fun k ↦ le_trans ?_ h0
  rw [hh k, hh 0, pow_zero, pow_zero, mul_one, mul_one]
  nlinarith [neg_pow_le_one hb₁ k, neg_pow_le_one hb₂ k]

/-- Theorem 4, Case 1.16: $a_1, a_2 < 0 < b_1, b_2$ and $|b_1|, |b_2| < 1$. -/
theorem firstCrossing_case1_16 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a₁ b₁ a₂ b₂ c : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a₁ * b₁ ^ k + a₂ * b₂ ^ k + c)
    (hb₁ : |b₁| < 1) (hb₂ : |b₂| < 1) (hb₁_pos : 0 < b₁) (hb₂_pos : 0 < b₂)
    (ha₁ : a₁ < 0) (ha₂ : a₂ < 0) :
    (ωStar ⬝ᵥ B < c → ∃ n : ℕ, firstCrossing P B ω ωStar = (n : ℕ∞)) ∧
    (c ≤ ωStar ⬝ᵥ B → firstCrossing P B ω ωStar = (⊤ : ℕ∞)) :=
  ⟨fun hrc ↦ by
      rcases firstCrossing_eq_of_bdd_below (N := 0) (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))
        (exists_lt_of_tendsto (tendsto_h hh hb₁ hb₂) hrc) with ⟨n, hn, _⟩
      exact ⟨n, hn⟩,
    fun hcr ↦ firstCrossing_eq_top_of_forall_le fun k ↦ by
      rw [hh k]; nlinarith [pow_pos hb₁_pos k, pow_pos hb₂_pos k]⟩

/-- Step helpers for Cases 1.17–1.18 ($a_1, a_2, b_1 < 0 < b_2$): $h(2j) < h(2j+1)$ and
2-step odd difference sign equivalences. -/
private lemma case1_17_18_even_lt_odd {a₁ b₁ a₂ b₂ c : ℝ}
    (hb₂ : |b₂| < 1) (ha₁ : a₁ < 0) (ha₂ : a₂ < 0) (hb₁_neg : b₁ < 0) (hb₂_pos : 0 < b₂)
    (j : ℕ) :
    a₁ * b₁ ^ (2 * j) + a₂ * b₂ ^ (2 * j) + c <
      a₁ * b₁ ^ (2 * j + 1) + a₂ * b₂ ^ (2 * j + 1) + c := by
  have hb₂_lt : b₂ < 1 := (abs_lt.mp hb₂).2
  have hev : 0 < b₁ ^ (2 * j) := by rw [pow_mul]; exact pow_pos (sq_pos_of_neg hb₁_neg) j
  have hodd : b₁ ^ (2 * j + 1) < 0 := by rw [pow_succ]; exact mul_neg_of_pos_of_neg hev hb₁_neg
  have h2 : b₂ ^ (2 * j + 1) < b₂ ^ (2 * j) := by rw [pow_succ]; nlinarith [pow_pos hb₂_pos (2 * j)]
  nlinarith

private lemma case1_17_18_odd_steps {a₁ b₁ a₂ b₂ c : ℝ}
    (hb₁ : |b₁| < 1) (ha₁ : a₁ < 0) (hb₂_pos : 0 < b₂) (j : ℕ) :
    let f : ℕ → ℝ := fun k ↦ a₁ * b₁ ^ k + a₂ * b₂ ^ k + c
    let z₂ := a₂ * (b₂ ^ 2 - 1) / (a₁ * (b₁ ^ 2 - 1))
    ((-b₁ / b₂) ^ (2 * j + 1) ≤ z₂ → f (2 * j + 1) ≤ f (2 * (j + 1) + 1)) ∧
      (z₂ ≤ (-b₁ / b₂) ^ (2 * j + 1) → f (2 * (j + 1) + 1) ≤ f (2 * j + 1)) := by
  intro f z₂
  have hb1sq : b₁ ^ 2 - 1 < 0 := sub_neg.mpr (sq_lt_one_of_abs_lt_one hb₁)
  have hfac : 0 < a₁ * (b₁ ^ 2 - 1) * b₂ ^ (2 * j + 1) :=
    mul_pos (mul_pos_of_neg_of_neg ha₁ hb1sq) (pow_pos hb₂_pos _)
  have hdiff : f (2 * (j + 1) + 1) - f (2 * j + 1) =
      a₁ * (b₁ ^ 2 - 1) * b₂ ^ (2 * j + 1) * (z₂ - (-b₁ / b₂) ^ (2 * j + 1)) := by
    dsimp only [f, z₂]
    have hb2ne : b₂ ^ (2 * j + 1) ≠ 0 := (pow_pos hb₂_pos _).ne'
    rw [show 2 * (j + 1) + 1 = 2 * j + 3 by ring, div_pow, neg_pow_odd]
    field_simp [ha₁.ne, hb1sq.ne, hb2ne]; ring
  exact ⟨fun h ↦ by linarith [mul_nonneg hfac.le (sub_nonneg.mpr h)],
    fun h ↦ by linarith [mul_nonpos_of_nonneg_of_nonpos hfac.le (sub_nonpos.mpr h)]⟩

/-- Theorem 4, Case 1.17 (repaired): $a_1, a_2, b_1 < 0 < b_2$ and $b_2 < |b_1| < 1$.
Repairs the source's $\lfloor \cdot \rfloor + 2$ to `floorOdd` $+ 2$ (see
`counterexample_case1_17`). -/
theorem firstCrossing_case1_17 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a₁ b₁ a₂ b₂ c : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a₁ * b₁ ^ k + a₂ * b₂ ^ k + c)
    (hb₁ : |b₁| < 1) (hb₂ : |b₂| < 1) (ha₁ : a₁ < 0) (ha₂ : a₂ < 0)
    (hb₁_neg : b₁ < 0) (hb₂_pos : 0 < b₂) (hord : b₂ < |b₁|) :
    let z₂ := a₂ * (b₂ ^ 2 - 1) / (a₁ * (b₁ ^ 2 - 1))
    let kHi := (floorOdd (Real.logb (-b₁ / b₂) z₂)).toNat + 2
    (-b₁ / b₂ < z₂ → (ω ᵥ* P ^ 0) ⬝ᵥ B ≤ ωStar ⬝ᵥ B → ωStar ⬝ᵥ B < (ω ᵥ* P ^ kHi) ⬝ᵥ B →
      ∃ n : ℕ, firstCrossing P B ω ωStar = (n : ℕ∞) ∧ 0 < n ∧ n ≤ kHi) ∧
    (((z₂ ≤ -b₁ / b₂ ∧ (ω ᵥ* P ^ 1) ⬝ᵥ B ≤ ωStar ⬝ᵥ B) ∨
      (-b₁ / b₂ < z₂ ∧ (ω ᵥ* P ^ kHi) ⬝ᵥ B ≤ ωStar ⬝ᵥ B)) →
      firstCrossing P B ω ωStar = (⊤ : ℕ∞)) := by
  intro z₂ kHi
  have hr : 1 < -b₁ / b₂ := by rw [one_lt_div hb₂_pos]; rwa [abs_of_neg hb₁_neg] at hord
  have hev_lt : ∀ j : ℕ, (ω ᵥ* P ^ (2 * j)) ⬝ᵥ B < (ω ᵥ* P ^ (2 * j + 1)) ⬝ᵥ B := fun j ↦ by
    rw [hh (2 * j), hh (2 * j + 1)]
    exact case1_17_18_even_lt_odd hb₂ ha₁ ha₂ hb₁_neg hb₂_pos j
  have hsteps := fun j ↦ case1_17_18_odd_steps (a₂ := a₂) (c := c) hb₁ ha₁ hb₂_pos j
  refine ⟨fun _ h0 hhi ↦ firstCrossing_eq_of_bounds (N := 1) (M := kHi)
      (fun _ hk ↦ Nat.lt_one_iff.mp hk ▸ h0) ⟨kHi, le_rfl, hhi⟩, ?_⟩
  rintro (⟨hz, h1⟩ | ⟨hz, hhi⟩)
  · have hodd_le : ∀ j : ℕ, (ω ᵥ* P ^ (2 * j + 1)) ⬝ᵥ B ≤ (ω ᵥ* P ^ 1) ⬝ᵥ B :=
      le_zero_of_antitone fun i ↦ by
        rw [hh (2 * (i + 1) + 1), hh (2 * i + 1)]
        exact (hsteps i).2 (hz.trans (by
          simpa [pow_one] using pow_le_pow_right₀ hr.le (by omega : 1 ≤ 2 * i + 1)))
    exact firstCrossing_eq_top_of_parity (fun j ↦ (hev_lt j).le.trans ((hodd_le j).trans h1))
      (fun j ↦ (hodd_le j).trans h1)
  · have hz₀ : 0 < z₂ := by linarith
    have hL : 1 < Real.logb (-b₁ / b₂) z₂ := by
      rw [← Real.logb_self_eq_one hr]; exact Real.logb_lt_logb hr (by linarith) hz
    have hpeak := unimodal_odd_peak (f := fun k ↦ (ω ᵥ* P ^ k) ⬝ᵥ B) hL
      (fun i hi ↦ by
        rw [hh (2 * i + 1), hh (2 * (i + 1) + 1)]
        exact (hsteps i).1 ((pow_le_iff_le_logb_of_one_lt hr hz₀ (2 * i + 1)).mpr hi))
      (fun i hi ↦ by
        rw [hh (2 * i + 1), hh (2 * (i + 1) + 1)]
        exact (hsteps i).2 ((le_pow_iff_logb_le_of_one_lt hr hz₀ (2 * i + 1)).mpr hi))
      (tendsto_h hh hb₁ hb₂)
    exact firstCrossing_eq_top_of_parity (fun j ↦ (hev_lt j).le.trans ((hpeak.1 j).trans hhi))
      (fun j ↦ (hpeak.1 j).trans hhi)

/-- Theorem 4, Case 1.18: $a_1, a_2, b_1 < 0 < b_2$ and $|b_1| < b_2 < 1$. -/
theorem firstCrossing_case1_18 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a₁ b₁ a₂ b₂ c : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a₁ * b₁ ^ k + a₂ * b₂ ^ k + c)
    (hb₁ : |b₁| < 1) (hb₂ : |b₂| < 1) (ha₁ : a₁ < 0) (ha₂ : a₂ < 0)
    (hb₁_neg : b₁ < 0) (hb₂_pos : 0 < b₂) (hord : |b₁| < b₂) :
    let z₂ := a₂ * (b₂ ^ 2 - 1) / (a₁ * (b₁ ^ 2 - 1))
    let kLo := max ⌈Real.logb (-b₁ / b₂) z₂⌉ 1
    ((ω ᵥ* P ^ 1) ⬝ᵥ B ≤ ωStar ⬝ᵥ B → ωStar ⬝ᵥ B < c →
      ∃ n : ℕ, firstCrossing P B ω ωStar = (n : ℕ∞) ∧ kLo ≤ (n : ℤ)) ∧
    (max ((ω ᵥ* P ^ 1) ⬝ᵥ B) c ≤ ωStar ⬝ᵥ B → firstCrossing P B ω ωStar = (⊤ : ℕ∞)) := by
  intro z₂ kLo
  have hr₀ : 0 < -b₁ / b₂ := div_pos (by linarith) hb₂_pos
  have hr₁ : -b₁ / b₂ < 1 := by rw [div_lt_one hb₂_pos]; rwa [abs_of_neg hb₁_neg] at hord
  have hz₂_pos : 0 < z₂ := div_pos
    (mul_pos_of_neg_of_neg ha₂ (sub_neg.mpr (sq_lt_one_of_abs_lt_one hb₂)))
    (mul_pos_of_neg_of_neg ha₁ (sub_neg.mpr (sq_lt_one_of_abs_lt_one hb₁)))
  have hev_lt : ∀ j : ℕ, (ω ᵥ* P ^ (2 * j)) ⬝ᵥ B < (ω ᵥ* P ^ (2 * j + 1)) ⬝ᵥ B := fun j ↦ by
    rw [hh (2 * j), hh (2 * j + 1)]
    exact case1_17_18_even_lt_odd hb₂ ha₁ ha₂ hb₁_neg hb₂_pos j
  have hsteps := fun j ↦ case1_17_18_odd_steps (a₂ := a₂) (c := c) hb₁ ha₁ hb₂_pos j
  have htend := tendsto_h hh hb₁ hb₂
  have hv := vshaped_parity (f := fun k ↦ (ω ᵥ* P ^ k) ⬝ᵥ B) (L := Real.logb (-b₁ / b₂) z₂) 1
    (fun i hi ↦ by
      rw [hh (2 * i + 1), hh (2 * (i + 1) + 1)]
      exact (hsteps i).2 ((lt_pow_iff_lt_logb_of_lt_one hr₀ hr₁ hz₂_pos (2 * i + 1)).mpr hi).le)
    (fun i hi ↦ by
      rw [hh (2 * i + 1), hh (2 * (i + 1) + 1)]
      exact (hsteps i).1 ((pow_le_iff_logb_le_of_lt_one hr₀ hr₁ hz₂_pos (2 * i + 1)).mpr hi)) htend
  refine ⟨fun h1 hrc ↦ ?_, fun h1c ↦ firstCrossing_eq_top_of_parity
    (fun j ↦ (hev_lt j).le.trans ((hv.1 j).trans h1c)) (fun j ↦ (hv.1 j).trans h1c)⟩
  have hle_prefix : ∀ k < kLo.toNat, (ω ᵥ* P ^ k) ⬝ᵥ B ≤ ωStar ⬝ᵥ B := by
    intro k hk
    cases k with
    | zero => exact (hev_lt 0).le.trans h1
    | succ k' =>
        have hkz : ((k' + 1 : ℕ) : ℤ) < ⌈Real.logb (-b₁ / b₂) z₂⌉ := by
          dsimp only [kLo] at hk; omega
        rcases Nat.even_or_odd (k' + 1) with ⟨j, hj⟩ | ⟨j, hj⟩
        · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          rw [hj, ← two_mul]
          have hodd : ((2 * j' + 1 : ℕ) : ℝ) < Real.logb (-b₁ / b₂) z₂ := Int.lt_ceil.mp (by omega)
          exact ((hev_lt (j' + 1)).le.trans (hv.2 j' hodd).1).trans ((hv.2 j' hodd).2.trans h1)
        · rw [hj]
          have hodd : ((2 * j + 1 : ℕ) : ℝ) < Real.logb (-b₁ / b₂) z₂ := Int.lt_ceil.mp (by omega)
          exact (hv.2 j hodd).2.trans h1
  rcases firstCrossing_eq_of_bdd_below hle_prefix (exists_lt_of_tendsto htend hrc) with ⟨n, hn, hng⟩
  have hnn : 0 ≤ kLo := le_trans zero_le_one (le_max_right _ _)
  exact ⟨n, hn, by omega⟩

/-- Theorem 4, Case 1.19: $a_1, a_2, b_1 < 0 < b_2$ and $|b_1| = b_2 < 1$. -/
theorem firstCrossing_case1_19 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a₁ b₁ a₂ b₂ c : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a₁ * b₁ ^ k + a₂ * b₂ ^ k + c)
    (hb₁ : |b₁| < 1) (hb₂ : |b₂| < 1) (ha₁ : a₁ < 0) (ha₂ : a₂ < 0)
    (hb₁_neg : b₁ < 0) (hb₂_pos : 0 < b₂) (heq : |b₁| = b₂) :
    ((ω ᵥ* P ^ 1) ⬝ᵥ B ≤ ωStar ⬝ᵥ B → ωStar ⬝ᵥ B < c →
      ∃ n : ℕ, firstCrossing P B ω ωStar = (n : ℕ∞) ∧ 1 < n) ∧
    (max ((ω ᵥ* P ^ 1) ⬝ᵥ B) c ≤ ωStar ⬝ᵥ B → firstCrossing P B ω ωStar = (⊤ : ℕ∞)) := by
  have hb1_eq : b₁ = -b₂ := by rw [abs_of_neg hb₁_neg] at heq; linarith
  have hb₂_lt : b₂ < 1 := (abs_lt.mp hb₂).2
  have h01_lt : (ω ᵥ* P ^ 0) ⬝ᵥ B < (ω ᵥ* P ^ 1) ⬝ᵥ B := by
    rw [hh 0, hh 1]; simpa using case1_17_18_even_lt_odd (c := c) hb₂ ha₁ ha₂ hb₁_neg hb₂_pos 0
  refine ⟨fun h1 hrc ↦ ?_, fun h1c ↦ ?_⟩
  · rcases firstCrossing_eq_of_bdd_below (N := 2) (fun k hk ↦ by
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · exact h01_lt.le.trans h1
        · exact h1) (exists_lt_of_tendsto (tendsto_h hh hb₁ hb₂) hrc) with ⟨n, hn, hng⟩
    exact ⟨n, hn, by omega⟩
  · rcases max_le_iff.mp h1c with ⟨h1, hcr⟩
    refine firstCrossing_eq_top_of_parity (fun j ↦ ?_) (fun j ↦ ?_)
    · rw [hh (2 * j), hb1_eq, neg_pow_even]; nlinarith [pow_pos hb₂_pos (2 * j)]
    · rw [hh (2 * j + 1), hb1_eq, neg_pow_odd]
      have hpow1 : b₂ ^ (2 * j + 1) ≤ b₂ := by
        simpa [pow_one] using pow_le_pow_of_le_one hb₂_pos.le hb₂_lt.le (Nat.succ_pos _)
      have h1' : (-a₁ + a₂) * b₂ + c ≤ ωStar ⬝ᵥ B := by
        have := h1; rw [hh 1, pow_one, pow_one, hb1_eq] at this; linarith
      rcases le_or_gt 0 (-a₁ + a₂) with ha | ha <;> nlinarith [pow_pos hb₂_pos (2 * j + 1)]

/-- Unified 2-step even and odd sign-implication helper for Cases 1.20–1.21 ($b_1, b_2 < 0$). -/
private lemma case1_20_21_steps {a₁ b₁ a₂ b₂ c : ℝ}
    (hb₁ : |b₁| < 1) (ha₁ : 0 < a₁) (hb₂_neg : b₂ < 0) (j : ℕ) :
    let f : ℕ → ℝ := fun k ↦ a₁ * b₁ ^ k + a₂ * b₂ ^ k + c
    let z₁ := -(a₂ * (1 - b₂ ^ 2)) / (a₁ * (1 - b₁ ^ 2))
    (((b₁ / b₂) ^ (2 * j) ≤ z₁ → f (2 * j) ≤ f (2 * (j + 1))) ∧
      (z₁ ≤ (b₁ / b₂) ^ (2 * j) → f (2 * (j + 1)) ≤ f (2 * j))) ∧
    (((b₁ / b₂) ^ (2 * j + 1) ≤ z₁ → f (2 * (j + 1) + 1) ≤ f (2 * j + 1)) ∧
      (z₁ ≤ (b₁ / b₂) ^ (2 * j + 1) → f (2 * j + 1) ≤ f (2 * (j + 1) + 1))) := by
  intro f z₁
  have h1mb1 : 0 < 1 - b₁ ^ 2 := sub_pos.mpr (sq_lt_one_of_abs_lt_one hb₁)
  have hnb2 : 0 < -b₂ := by linarith
  have hev_fac : 0 < a₁ * (1 - b₁ ^ 2) * (-b₂) ^ (2 * j) :=
    mul_pos (mul_pos ha₁ h1mb1) (pow_pos hnb2 _)
  have hodd_fac : 0 < a₁ * (1 - b₁ ^ 2) * (-b₂) ^ (2 * j + 1) :=
    mul_pos (mul_pos ha₁ h1mb1) (pow_pos hnb2 _)
  have hev_diff : f (2 * (j + 1)) - f (2 * j) =
      a₁ * (1 - b₁ ^ 2) * (-b₂) ^ (2 * j) * (z₁ - (b₁ / b₂) ^ (2 * j)) := by
    dsimp only [f, z₁]
    have hb2ne : b₂ ^ (2 * j) ≠ 0 := pow_ne_zero _ hb₂_neg.ne
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, div_pow, neg_pow_even]
    field_simp [ha₁.ne', h1mb1.ne', hb2ne]; ring
  have hodd_diff : f (2 * (j + 1) + 1) - f (2 * j + 1) =
      a₁ * (1 - b₁ ^ 2) * (-b₂) ^ (2 * j + 1) * ((b₁ / b₂) ^ (2 * j + 1) - z₁) := by
    dsimp only [f, z₁]
    have hb2ne : b₂ ^ (2 * j + 1) ≠ 0 := pow_ne_zero _ hb₂_neg.ne
    rw [show 2 * (j + 1) + 1 = 2 * j + 3 by ring, div_pow, neg_pow_odd]
    field_simp [ha₁.ne', h1mb1.ne', hb2ne]; ring
  exact ⟨⟨fun h ↦ by linarith [mul_nonneg hev_fac.le (sub_nonneg.mpr h)],
      fun h ↦ by linarith [mul_nonpos_of_nonneg_of_nonpos hev_fac.le (sub_nonpos.mpr h)]⟩,
    ⟨fun h ↦ by linarith [mul_nonpos_of_nonneg_of_nonpos hodd_fac.le (sub_nonpos.mpr h)],
      fun h ↦ by linarith [mul_nonneg hodd_fac.le (sub_nonneg.mpr h)]⟩⟩

/-- Theorem 4, Case 1.20: $a_2, b_1, b_2 < 0 < a_1$ and $|b_2| < |b_1| < 1$. -/
theorem firstCrossing_case1_20 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a₁ b₁ a₂ b₂ c : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a₁ * b₁ ^ k + a₂ * b₂ ^ k + c)
    (hb₁ : |b₁| < 1) (hb₂ : |b₂| < 1) (ha₂ : a₂ < 0) (hb₁_neg : b₁ < 0)
    (hb₂_neg : b₂ < 0) (ha₁ : 0 < a₁) (hord : |b₂| < |b₁|) :
    let z₁ := -(a₂ * (1 - b₂ ^ 2)) / (a₁ * (1 - b₁ ^ 2))
    let kHi := (floorEven (Real.logb (b₁ / b₂) z₁)).toNat + 2
    (1 < z₁ → (ω ᵥ* P ^ 0) ⬝ᵥ B ≤ ωStar ⬝ᵥ B → ωStar ⬝ᵥ B < (ω ᵥ* P ^ kHi) ⬝ᵥ B →
      ∃ n : ℕ, firstCrossing P B ω ωStar = (n : ℕ∞) ∧ 1 ≤ n ∧ n ≤ kHi) ∧
    (((1 < z₁ ∧
        max (max ((ω ᵥ* P ^ 0) ⬝ᵥ B) ((ω ᵥ* P ^ 1) ⬝ᵥ B)) ((ω ᵥ* P ^ kHi) ⬝ᵥ B) ≤ ωStar ⬝ᵥ B) ∨
      (z₁ ≤ 1 ∧ (ω ᵥ* P ^ 0) ⬝ᵥ B ≤ ωStar ⬝ᵥ B)) →
      firstCrossing P B ω ωStar = (⊤ : ℕ∞)) := by
  intro z₁ kHi
  have hr : 1 < b₁ / b₂ := by
    rw [show b₁ / b₂ = (-b₁) / (-b₂) by field_simp [hb₂_neg.ne], one_lt_div (by linarith : 0 < -b₂)]
    rwa [abs_of_neg hb₁_neg, abs_of_neg hb₂_neg] at hord
  have hz₁_pos : 0 < z₁ := div_pos (by nlinarith [sq_lt_one_of_abs_lt_one hb₂])
    (mul_pos ha₁ (sub_pos.mpr (sq_lt_one_of_abs_lt_one hb₁)))
  have hsteps := fun j ↦ case1_20_21_steps (a₂ := a₂) (c := c) hb₁ ha₁ hb₂_neg j
  have htend := tendsto_h hh hb₁ hb₂
  refine ⟨fun _ h0 hhi ↦ firstCrossing_eq_of_bounds (N := 1) (M := kHi)
      (fun _ hk ↦ Nat.lt_one_iff.mp hk ▸ h0) ⟨kHi, le_rfl, hhi⟩, ?_⟩
  rintro (⟨hz, h01hi⟩ | ⟨hz, h0⟩)
  · rcases max_le_iff.mp h01hi with ⟨h01, hhi⟩
    have h1 : (ω ᵥ* P ^ 1) ⬝ᵥ B ≤ ωStar ⬝ᵥ B := (le_max_right _ _).trans h01
    have hpeak := unimodal_even_peak (f := fun k ↦ (ω ᵥ* P ^ k) ⬝ᵥ B) (Real.logb_pos hr hz)
      (fun i hi ↦ by
        rw [hh (2 * i), hh (2 * (i + 1))]
        exact (hsteps i).1.1 ((pow_le_iff_le_logb_of_one_lt hr hz₁_pos (2 * i)).mpr hi))
      (fun i hi ↦ by
        rw [hh (2 * i), hh (2 * (i + 1))]
        exact (hsteps i).1.2 ((le_pow_iff_logb_le_of_one_lt hr hz₁_pos (2 * i)).mpr hi)) htend
    have hodd_v := (vshaped_parity (f := fun k ↦ (ω ᵥ* P ^ k) ⬝ᵥ B)
      (L := Real.logb (b₁ / b₂) z₁) 1
      (fun i hi ↦ by
        rw [hh (2 * i + 1), hh (2 * (i + 1) + 1)]
        exact (hsteps i).2.1 ((pow_lt_iff_lt_logb_of_one_lt hr hz₁_pos (2 * i + 1)).mpr hi).le)
      (fun i hi ↦ by
        rw [hh (2 * i + 1), hh (2 * (i + 1) + 1)]
        exact (hsteps i).2.2 ((le_pow_iff_logb_le_of_one_lt hr hz₁_pos (2 * i + 1)).mpr hi))
      htend).1
    exact firstCrossing_eq_top_of_parity (fun j ↦ (hpeak.1 j).trans hhi)
      (fun j ↦ (hodd_v j).trans (max_le h1 (hpeak.2.trans hhi)))
  · have hdec_ev : ∀ i : ℕ, (ω ᵥ* P ^ (2 * (i + 1))) ⬝ᵥ B ≤ (ω ᵥ* P ^ (2 * i)) ⬝ᵥ B := fun i ↦ by
      rw [hh (2 * (i + 1)), hh (2 * i)]; exact (hsteps i).1.2 (hz.trans (one_le_pow₀ hr.le))
    have hc_le : c ≤ (ω ᵥ* P ^ 0) ⬝ᵥ B := limit_le_of_antitone_from
      (f := fun i ↦ (ω ᵥ* P ^ (2 * i)) ⬝ᵥ B) 0 (fun i _ ↦ hdec_ev i)
      (by simpa using tendsto_parity_subseq 0 htend)
    exact firstCrossing_eq_top_of_parity
      (fun j ↦ (le_zero_of_antitone (f := fun i ↦ (ω ᵥ* P ^ (2 * i)) ⬝ᵥ B) hdec_ev j).trans h0)
      (fun j ↦ (le_limit_of_monotone_from (f := fun i ↦ (ω ᵥ* P ^ (2 * i + 1)) ⬝ᵥ B) 0
        (fun i _ ↦ by
          rw [hh (2 * i + 1), hh (2 * (i + 1) + 1)]
          exact (hsteps i).2.2 (hz.trans (one_le_pow₀ hr.le)))
        (tendsto_parity_subseq 1 htend) (Nat.zero_le j)).trans (hc_le.trans h0))

/-- Theorem 4, Case 1.21: $a_2, b_1, b_2 < 0 < a_1$ and $|b_1| < |b_2| < 1$. -/
theorem firstCrossing_case1_21 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a₁ b₁ a₂ b₂ c : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a₁ * b₁ ^ k + a₂ * b₂ ^ k + c)
    (hb₁ : |b₁| < 1) (hb₂ : |b₂| < 1) (ha₂ : a₂ < 0) (hb₁_neg : b₁ < 0)
    (hb₂_neg : b₂ < 0) (ha₁ : 0 < a₁) (hord : |b₁| < |b₂|) :
    let z₁ := -(a₂ * (1 - b₂ ^ 2)) / (a₁ * (1 - b₁ ^ 2))
    let kHi := (floorOdd (Real.logb (b₁ / b₂) z₁)).toNat + 2
    (z₁ < b₁ / b₂ → (ω ᵥ* P ^ 0) ⬝ᵥ B ≤ ωStar ⬝ᵥ B → ωStar ⬝ᵥ B < (ω ᵥ* P ^ kHi) ⬝ᵥ B →
      ∃ n : ℕ, firstCrossing P B ω ωStar = (n : ℕ∞) ∧ 1 ≤ n ∧ n ≤ kHi) ∧
    (((b₁ / b₂ ≤ z₁ ∧ max ((ω ᵥ* P ^ 0) ⬝ᵥ B) ((ω ᵥ* P ^ 1) ⬝ᵥ B) ≤ ωStar ⬝ᵥ B) ∨
      (z₁ < b₁ / b₂ ∧
        max (max ((ω ᵥ* P ^ 0) ⬝ᵥ B) ((ω ᵥ* P ^ 1) ⬝ᵥ B)) ((ω ᵥ* P ^ kHi) ⬝ᵥ B) ≤
          ωStar ⬝ᵥ B)) →
      firstCrossing P B ω ωStar = (⊤ : ℕ∞)) := by
  intro z₁ kHi
  have hnb2 : 0 < -b₂ := by linarith
  have hdiv : b₁ / b₂ = (-b₁) / (-b₂) := by field_simp [hb₂_neg.ne]
  have hr₀ : 0 < b₁ / b₂ := by rw [hdiv]; exact div_pos (by linarith) hnb2
  have hr₁ : b₁ / b₂ < 1 := by
    rw [hdiv, div_lt_one hnb2]; rwa [abs_of_neg hb₁_neg, abs_of_neg hb₂_neg] at hord
  have hz₁_pos : 0 < z₁ := div_pos (by nlinarith [sq_lt_one_of_abs_lt_one hb₂])
    (mul_pos ha₁ (sub_pos.mpr (sq_lt_one_of_abs_lt_one hb₁)))
  have hsteps := fun j ↦ case1_20_21_steps (a₂ := a₂) (c := c) hb₁ ha₁ hb₂_neg j
  have htend := tendsto_h hh hb₁ hb₂
  have hev_le : ∀ j : ℕ, (ω ᵥ* P ^ (2 * j)) ⬝ᵥ B ≤ max ((ω ᵥ* P ^ 0) ⬝ᵥ B) c := fun j ↦ by
    simpa using (vshaped_parity (f := fun k ↦ (ω ᵥ* P ^ k) ⬝ᵥ B) (L := Real.logb (b₁ / b₂) z₁) 0
      (fun i hi ↦ by
        simp only [add_zero] at hi ⊢; rw [hh (2 * i), hh (2 * (i + 1))]
        exact (hsteps i).1.2 ((lt_pow_iff_lt_logb_of_lt_one hr₀ hr₁ hz₁_pos (2 * i)).mpr hi).le)
      (fun i hi ↦ by
        simp only [add_zero] at hi ⊢; rw [hh (2 * i), hh (2 * (i + 1))]
        exact (hsteps i).1.1 ((pow_le_iff_logb_le_of_lt_one hr₀ hr₁ hz₁_pos (2 * i)).mpr hi))
      htend).1 j
  refine ⟨fun _ h0 hhi ↦ firstCrossing_eq_of_bounds (N := 1) (M := kHi)
      (fun _ hk ↦ Nat.lt_one_iff.mp hk ▸ h0) ⟨kHi, le_rfl, hhi⟩, ?_⟩
  rintro (⟨hz, h01⟩ | ⟨hz, h01hi⟩)
  · rcases max_le_iff.mp h01 with ⟨h0, h1⟩
    have hdec_odd : ∀ i : ℕ, (ω ᵥ* P ^ (2 * (i + 1) + 1)) ⬝ᵥ B ≤ (ω ᵥ* P ^ (2 * i + 1)) ⬝ᵥ B :=
      fun i ↦ by
        rw [hh (2 * (i + 1) + 1), hh (2 * i + 1)]
        exact (hsteps i).2.1 ((by
          simpa [pow_one] using pow_le_pow_of_le_one hr₀.le hr₁.le (by omega : 1 ≤ 2 * i + 1) :
            (b₁ / b₂) ^ (2 * i + 1) ≤ b₁ / b₂).trans hz)
    have hc_le : c ≤ (ω ᵥ* P ^ 1) ⬝ᵥ B := limit_le_of_antitone_from
      (f := fun i ↦ (ω ᵥ* P ^ (2 * i + 1)) ⬝ᵥ B) 0 (fun i _ ↦ hdec_odd i)
      (tendsto_parity_subseq 1 htend)
    exact firstCrossing_eq_top_of_parity
      (fun j ↦ (hev_le j).trans (max_le h0 (hc_le.trans h1)))
      (fun j ↦ (le_zero_of_antitone (f := fun i ↦ (ω ᵥ* P ^ (2 * i + 1)) ⬝ᵥ B) hdec_odd j).trans h1)
  · rcases max_le_iff.mp h01hi with ⟨h01, hhi⟩
    have h0 : (ω ᵥ* P ^ 0) ⬝ᵥ B ≤ ωStar ⬝ᵥ B := (le_max_left _ _).trans h01
    have hL : 1 < Real.logb (b₁ / b₂) z₁ := by
      rw [← Real.logb_self_eq_one_iff.mpr ⟨hr₀.ne', hr₁.ne, by linarith⟩]
      exact Real.logb_lt_logb_of_base_lt_one hr₀ hr₁ hz₁_pos hz
    have hpeak := unimodal_odd_peak (f := fun k ↦ (ω ᵥ* P ^ k) ⬝ᵥ B) hL
      (fun i hi ↦ by
        rw [hh (2 * i + 1), hh (2 * (i + 1) + 1)]
        exact (hsteps i).2.2 ((le_pow_iff_le_logb_of_lt_one hr₀ hr₁ hz₁_pos (2 * i + 1)).mpr hi))
      (fun i hi ↦ by
        rw [hh (2 * i + 1), hh (2 * (i + 1) + 1)]
        exact (hsteps i).2.1 ((pow_le_iff_logb_le_of_lt_one hr₀ hr₁ hz₁_pos (2 * i + 1)).mpr hi))
      htend
    exact firstCrossing_eq_top_of_parity
      (fun j ↦ (hev_le j).trans (max_le h0 (hpeak.2.trans hhi)))
      (fun j ↦ (hpeak.1 j).trans hhi)

/-- Theorem 4, Case 1.22: $a_1, a_2, b_1, b_2 < 0$ and $|b_1|, |b_2| < 1$. -/
theorem firstCrossing_case1_22 {P : Matrix (Fin K) (Fin K) ℝ} {B ω ωStar : Fin K → ℝ}
    {a₁ b₁ a₂ b₂ c : ℝ}
    (hh : ∀ k : ℕ, (ω ᵥ* P ^ k) ⬝ᵥ B = a₁ * b₁ ^ k + a₂ * b₂ ^ k + c)
    (hb₁ : |b₁| < 1) (hb₂ : |b₂| < 1) (ha₁ : a₁ < 0) (ha₂ : a₂ < 0)
    (hb₁_neg : b₁ < 0) (hb₂_neg : b₂ < 0) (h1 : (ω ᵥ* P ^ 1) ⬝ᵥ B ≤ ωStar ⬝ᵥ B) :
    firstCrossing P B ω ωStar = (⊤ : ℕ∞) := by
  refine firstCrossing_eq_top_of_forall_le fun k ↦ le_trans ?_ h1
  rw [hh k, hh 1, pow_one, pow_one]
  cases k with
  | zero => rw [pow_zero, pow_zero, mul_one, mul_one]; nlinarith
  | succ k' =>
      nlinarith [neg_pow_ge_self hb₁_neg hb₁ (by omega : 1 ≤ k' + 1),
        neg_pow_ge_self hb₂_neg hb₂ (by omega : 1 ≤ k' + 1)]

end Case1

/-! ### Part 3: Compiling 3-State Primitive Counterexamples (Cases 1.3/1.5, 1.12, 1.17) -/

section Counterexamples

/-- Primitive 3-state row-stochastic transition matrix for the Case 1.3 / 1.5 counterexample,
with real diagonalizable eigenvalues $1, 1/2, 0$. -/
noncomputable def counterexampleP13 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 3 / 4 | 0, 1 => 1 / 8 | 0, 2 => 1 / 8
    | 1, 0 => 3 / 4 | 1, 1 => 1 / 8 | 1, 2 => 1 / 8
    | 2, 0 => 1 / 4 | 2, 1 => 1 / 8 | 2, 2 => 5 / 8

/-- Strictly increasing reward vector $B_{13} = (0, 1/2, 1)$ for the Case 1.3 / 1.5 counterexample.
-/
noncomputable def counterexampleB13 : Fin 3 → ℝ := ![0, 1 / 2, 1]

lemma counterexampleP13_mem_rowStochastic :
    counterexampleP13 ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [counterexampleP13],
    fun i ↦ by fin_cases i <;> norm_num [counterexampleP13, Fin.sum_univ_three]⟩

lemma counterexampleP13_isPrimitive : counterexampleP13.IsPrimitive := by
  refine ⟨fun i j ↦ Matrix.nonneg_of_mem_rowStochastic counterexampleP13_mem_rowStochastic,
    ⟨1, Nat.one_pos, fun i j ↦ ?_⟩⟩
  rw [pow_one]
  fin_cases i <;> fin_cases j <;> norm_num [counterexampleP13]

/-- Counterexample refuting the un-repaired $+ 2$ offset in Theorem 4, Cases 1.3 and 1.5:
on the primitive 3-state chain `(counterexampleP13, counterexampleB13)` with
$\omega = (1, 0, 0)$ and $\omega^* = (3/4, 0, 1/4)$, the $k$-step reward equals
$(-\frac{1}{16}) \cdot 0^k + (-\frac{1}{4}) \cdot (\frac{1}{2})^k + \frac{5}{16}$,
the first-crossing time is $L(\omega, \omega^*) = 3$, whereas the un-repaired source formula
gives $\lfloor \log_{1/2}(\frac{5/16 - 1/4}{-(-1/4)}) \rfloor + 2 = 4 \ne 3$. -/
theorem counterexample_case1_3 :
    let ω : Fin 3 → ℝ := ![1, 0, 0]
    let ωStar : Fin 3 → ℝ := ![3 / 4, 0, 1 / 4]
    counterexampleP13 ∈ Matrix.rowStochastic ℝ (Fin 3) ∧
    counterexampleP13.IsPrimitive ∧
    (0 = counterexampleB13 0 ∧ counterexampleB13 0 < counterexampleB13 1 ∧
      counterexampleB13 1 < counterexampleB13 2) ∧
    ((∀ i, 0 ≤ ω i) ∧ ∑ i, ω i = 1) ∧
    ((∀ i, 0 ≤ ωStar i) ∧ ∑ i, ωStar i = 1) ∧
    (∀ k : ℕ, (ω ᵥ* counterexampleP13 ^ k) ⬝ᵥ counterexampleB13 =
      (-1 / 16 : ℝ) * 0 ^ k + (-1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k + 5 / 16) ∧
    max (max ((ω ᵥ* counterexampleP13 ^ 0) ⬝ᵥ counterexampleB13)
      ((ω ᵥ* counterexampleP13 ^ 1) ⬝ᵥ counterexampleB13))
      ((ω ᵥ* counterexampleP13 ^ 2) ⬝ᵥ counterexampleB13) ≤ ωStar ⬝ᵥ counterexampleB13 ∧
    ωStar ⬝ᵥ counterexampleB13 < 5 / 16 ∧
    firstCrossing counterexampleP13 counterexampleB13 ω ωStar = (3 : ℕ∞) ∧
    ((⌊Real.logb (1 / 2 : ℝ) ((5 / 16 - ωStar ⬝ᵥ counterexampleB13) / -(-1 / 4))⌋.toNat + 2 : ℕ) :
      ℕ∞) ≠ firstCrossing counterexampleP13 counterexampleB13 ω ωStar := by
  intro ω ωStar
  have hvec : ∀ k : ℕ, ω ᵥ* counterexampleP13 ^ k =
      ![5 / 8 + (1 / 8 : ℝ) * 0 ^ k + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k,
        1 / 8 - (1 / 8 : ℝ) * 0 ^ k,
        1 / 4 - (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k] := by
    intro k
    induction k with
    | zero => ext j; fin_cases j <;> norm_num [ω]
    | succ k ih =>
        rw [pow_succ, ← Matrix.vecMul_vecMul, ih]
        ext j
        fin_cases j <;>
          simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, counterexampleP13, pow_succ] <;>
          ring
  have hh : ∀ k : ℕ, (ω ᵥ* counterexampleP13 ^ k) ⬝ᵥ counterexampleB13 =
      (-1 / 16 : ℝ) * 0 ^ k + (-1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k + 5 / 16 := fun k ↦ by
    rw [hvec k]; simp [dotProduct, Fin.sum_univ_three, counterexampleB13]; ring
  have hr : ωStar ⬝ᵥ counterexampleB13 = 1 / 4 := by
    norm_num [dotProduct, Fin.sum_univ_three, ωStar, counterexampleB13]
  have hfc : firstCrossing counterexampleP13 counterexampleB13 ω ωStar = (3 : ℕ∞) := by
    rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, firstCrossing_eq_coe_iff]
    refine ⟨by rw [hh 3, hr]; norm_num, fun k hk ↦ ?_⟩
    interval_cases k <;> (rw [hh, hr]; norm_num)
  have hlog : Real.logb (1 / 2 : ℝ) ((5 / 16 - ωStar ⬝ᵥ counterexampleB13) / -(-1 / 4)) = 2 := by
    rw [hr, show (5 / 16 - 1 / 4 : ℝ) / -(-1 / 4) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)]
  refine ⟨counterexampleP13_mem_rowStochastic, counterexampleP13_isPrimitive,
    by norm_num [counterexampleB13],
    ⟨fun i ↦ by fin_cases i <;> norm_num [ω], by norm_num [Fin.sum_univ_three, ω]⟩,
    ⟨fun i ↦ by fin_cases i <;> norm_num [ωStar], by norm_num [Fin.sum_univ_three, ωStar]⟩,
    hh, by rw [hh 0, hh 1, hh 2, hr]; norm_num, by rw [hr]; norm_num, hfc,
    by rw [hlog, hfc]; norm_num⟩

/-- Primitive 3-state doubly-stochastic transition matrix for the Case 1.12 and Case 1.17
counterexamples (and joint intended-domain non-vacuity), with eigenvalues $1, -1/2, 1/4$. -/
noncomputable def counterexampleP12 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / 8 | 0, 1 => 5 / 8 | 0, 2 => 1 / 4
    | 1, 0 => 5 / 8 | 1, 1 => 1 / 8 | 1, 2 => 1 / 4
    | 2, 0 => 1 / 4 | 2, 1 => 1 / 4 | 2, 2 => 1 / 2

/-- Strictly increasing reward vector $B_{12} = (0, 1, 10)$ for `counterexampleP12`. -/
noncomputable def counterexampleB12 : Fin 3 → ℝ := ![0, 1, 10]

lemma counterexampleP12_mem_rowStochastic :
    counterexampleP12 ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [counterexampleP12],
    fun i ↦ by fin_cases i <;> norm_num [counterexampleP12, Fin.sum_univ_three]⟩

lemma counterexampleP12_isPrimitive : counterexampleP12.IsPrimitive := by
  refine ⟨fun i j ↦ Matrix.nonneg_of_mem_rowStochastic counterexampleP12_mem_rowStochastic,
    ⟨1, Nat.one_pos, fun i j ↦ ?_⟩⟩
  rw [pow_one]
  fin_cases i <;> fin_cases j <;> norm_num [counterexampleP12]

/-- Exact closed-form $k$-step evolution of any vector parameterized in the eigenbasis of
`counterexampleP12`. -/
lemma counterexampleP12_vecMul_pow (α β : ℝ) (k : ℕ) :
    (![1 / 3 + α + β, 1 / 3 - α + β, 1 / 3 - 2 * β] : Fin 3 → ℝ) ᵥ* counterexampleP12 ^ k =
      ![1 / 3 + α * (-1 / 2 : ℝ) ^ k + β * (1 / 4 : ℝ) ^ k,
        1 / 3 - α * (-1 / 2 : ℝ) ^ k + β * (1 / 4 : ℝ) ^ k,
        1 / 3 - 2 * β * (1 / 4 : ℝ) ^ k] := by
  induction k with
  | zero => ext j; fin_cases j <;> simp
  | succ k ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul, ih]
      ext j
      fin_cases j <;>
        simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, counterexampleP12, pow_succ] <;>
        ring

/-- Counterexample refuting the un-repaired $\lfloor \cdot \rfloor + 2$ formula in Theorem 4,
Case 1.12: on `(counterexampleP12, counterexampleB12)` with $\omega = (2/5, 3/5, 0)$ and
$\omega^* = (1/3, 1/3, 1/3)$, we have $z_1 = 475/12 > 1$, $\lfloor \log_2 z_1 \rfloor = 5$ (odd),
$h(5 + 2) < r^*$, yet $h(6) > r^*$ so $L(\omega, \omega^*) = 6 \ne \top$. -/
theorem counterexample_case1_12 :
    let ω : Fin 3 → ℝ := ![2 / 5, 3 / 5, 0]
    let ωStar : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let z₁ : ℝ := -((-19 / 6 : ℝ) * (1 - (1 / 4 : ℝ) ^ 2)) /
      ((1 / 10 : ℝ) * (1 - (-1 / 2 : ℝ) ^ 2))
    counterexampleP12 ∈ Matrix.rowStochastic ℝ (Fin 3) ∧
    counterexampleP12.IsPrimitive ∧
    (0 = counterexampleB12 0 ∧ counterexampleB12 0 < counterexampleB12 1 ∧
      counterexampleB12 1 < counterexampleB12 2) ∧
    ((∀ i, 0 ≤ ω i) ∧ ∑ i, ω i = 1) ∧
    ((∀ i, 0 ≤ ωStar i) ∧ ∑ i, ωStar i = 1) ∧
    (∀ k : ℕ, (ω ᵥ* counterexampleP12 ^ k) ⬝ᵥ counterexampleB12 =
      (1 / 10 : ℝ) * (-1 / 2 : ℝ) ^ k + (-19 / 6 : ℝ) * (1 / 4 : ℝ) ^ k + 11 / 3) ∧
    z₁ = 475 / 12 ∧ 1 < z₁ ∧
    ⌊Real.logb 2 z₁⌋ = 5 ∧
    (ω ᵥ* counterexampleP12 ^ (⌊Real.logb 2 z₁⌋.toNat + 2)) ⬝ᵥ counterexampleB12 <
      ωStar ⬝ᵥ counterexampleB12 ∧
    max (max ((ω ᵥ* counterexampleP12 ^ 0) ⬝ᵥ counterexampleB12)
      ((ω ᵥ* counterexampleP12 ^ 1) ⬝ᵥ counterexampleB12))
      ((ω ᵥ* counterexampleP12 ^ 2) ⬝ᵥ counterexampleB12) ≤ ωStar ⬝ᵥ counterexampleB12 ∧
    firstCrossing counterexampleP12 counterexampleB12 ω ωStar = (6 : ℕ∞) ∧
    firstCrossing counterexampleP12 counterexampleB12 ω ωStar ≠ (⊤ : ℕ∞) := by
  intro ω ωStar z₁
  have hω_eq : ω = ![1 / 3 + (-1 / 10 : ℝ) + (1 / 6 : ℝ),
      1 / 3 - (-1 / 10 : ℝ) + (1 / 6 : ℝ), 1 / 3 - 2 * (1 / 6 : ℝ)] := by
    ext j; fin_cases j <;> norm_num [ω]
  have hh : ∀ k : ℕ, (ω ᵥ* counterexampleP12 ^ k) ⬝ᵥ counterexampleB12 =
      (1 / 10 : ℝ) * (-1 / 2 : ℝ) ^ k + (-19 / 6 : ℝ) * (1 / 4 : ℝ) ^ k + 11 / 3 := fun k ↦ by
    rw [hω_eq, counterexampleP12_vecMul_pow]
    simp [dotProduct, Fin.sum_univ_three, counterexampleB12]; ring
  have hr : ωStar ⬝ᵥ counterexampleB12 = 11 / 3 := by
    norm_num [dotProduct, Fin.sum_univ_three, ωStar, counterexampleB12]
  have hz₁_eq : z₁ = 475 / 12 := by dsimp only [z₁]; norm_num
  have hfl : ⌊Real.logb 2 z₁⌋ = 5 := by
    rw [hz₁_eq, Int.floor_eq_iff]
    exact ⟨by rw [Int.cast_ofNat, Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]; norm_num,
      by rw [Int.cast_ofNat, Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num⟩
  have hfc : firstCrossing counterexampleP12 counterexampleB12 ω ωStar = (6 : ℕ∞) := by
    rw [show (6 : ℕ∞) = ((6 : ℕ) : ℕ∞) from rfl, firstCrossing_eq_coe_iff]
    refine ⟨by rw [hh 6, hr]; norm_num, fun k hk ↦ ?_⟩
    interval_cases k <;> (rw [hh, hr]; norm_num)
  refine ⟨counterexampleP12_mem_rowStochastic, counterexampleP12_isPrimitive,
    by norm_num [counterexampleB12],
    ⟨fun i ↦ by fin_cases i <;> norm_num [ω], by norm_num [Fin.sum_univ_three, ω]⟩,
    ⟨fun i ↦ by fin_cases i <;> norm_num [ωStar], by norm_num [Fin.sum_univ_three, ωStar]⟩,
    hh, hz₁_eq, by rw [hz₁_eq]; norm_num, hfl,
    by rw [hfl, show (5 : ℤ).toNat + 2 = 7 from rfl, hh 7, hr]; norm_num,
    by rw [hh 0, hh 1, hh 2, hr]; norm_num, hfc, by rw [hfc]; exact ENat.natCast_ne_top 6⟩

/-- Counterexample refuting the un-repaired $\lfloor \cdot \rfloor + 2$ formula in Theorem 4,
Case 1.17: on `(counterexampleP12, counterexampleB12)` with $\omega = (7/10, 3/10, 0)$ and
$\omega^* = (1/3, 1/3, 1/3)$, we have $z_2 = 475/24 > 2 = -b_1 / b_2$,
$\lfloor \log_2 z_2 \rfloor = 4$ (even), $h(4 + 2) < r^*$, yet $h(5) > r^*$ so
$L(\omega, \omega^*) = 5 \ne \top$. -/
theorem counterexample_case1_17 :
    let ω : Fin 3 → ℝ := ![7 / 10, 3 / 10, 0]
    let ωStar : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let z₂ : ℝ := ((-19 / 6 : ℝ) * ((1 / 4 : ℝ) ^ 2 - 1)) /
      ((-1 / 5 : ℝ) * ((-1 / 2 : ℝ) ^ 2 - 1))
    counterexampleP12 ∈ Matrix.rowStochastic ℝ (Fin 3) ∧
    counterexampleP12.IsPrimitive ∧
    (0 = counterexampleB12 0 ∧ counterexampleB12 0 < counterexampleB12 1 ∧
      counterexampleB12 1 < counterexampleB12 2) ∧
    ((∀ i, 0 ≤ ω i) ∧ ∑ i, ω i = 1) ∧
    ((∀ i, 0 ≤ ωStar i) ∧ ∑ i, ωStar i = 1) ∧
    (∀ k : ℕ, (ω ᵥ* counterexampleP12 ^ k) ⬝ᵥ counterexampleB12 =
      (-1 / 5 : ℝ) * (-1 / 2 : ℝ) ^ k + (-19 / 6 : ℝ) * (1 / 4 : ℝ) ^ k + 11 / 3) ∧
    z₂ = 475 / 24 ∧ 2 < z₂ ∧
    ⌊Real.logb 2 z₂⌋ = 4 ∧
    (ω ᵥ* counterexampleP12 ^ (⌊Real.logb 2 z₂⌋.toNat + 2)) ⬝ᵥ counterexampleB12 <
      ωStar ⬝ᵥ counterexampleB12 ∧
    max (max ((ω ᵥ* counterexampleP12 ^ 0) ⬝ᵥ counterexampleB12)
      ((ω ᵥ* counterexampleP12 ^ 1) ⬝ᵥ counterexampleB12))
      ((ω ᵥ* counterexampleP12 ^ 2) ⬝ᵥ counterexampleB12) ≤ ωStar ⬝ᵥ counterexampleB12 ∧
    firstCrossing counterexampleP12 counterexampleB12 ω ωStar = (5 : ℕ∞) ∧
    firstCrossing counterexampleP12 counterexampleB12 ω ωStar ≠ (⊤ : ℕ∞) := by
  intro ω ωStar z₂
  have hω_eq : ω = ![1 / 3 + (1 / 5 : ℝ) + (1 / 6 : ℝ),
      1 / 3 - (1 / 5 : ℝ) + (1 / 6 : ℝ), 1 / 3 - 2 * (1 / 6 : ℝ)] := by
    ext j; fin_cases j <;> norm_num [ω]
  have hh : ∀ k : ℕ, (ω ᵥ* counterexampleP12 ^ k) ⬝ᵥ counterexampleB12 =
      (-1 / 5 : ℝ) * (-1 / 2 : ℝ) ^ k + (-19 / 6 : ℝ) * (1 / 4 : ℝ) ^ k + 11 / 3 := fun k ↦ by
    rw [hω_eq, counterexampleP12_vecMul_pow]
    simp [dotProduct, Fin.sum_univ_three, counterexampleB12]; ring
  have hr : ωStar ⬝ᵥ counterexampleB12 = 11 / 3 := by
    norm_num [dotProduct, Fin.sum_univ_three, ωStar, counterexampleB12]
  have hz₂_eq : z₂ = 475 / 24 := by dsimp only [z₂]; norm_num
  have hfl : ⌊Real.logb 2 z₂⌋ = 4 := by
    rw [hz₂_eq, Int.floor_eq_iff]
    exact ⟨by rw [Int.cast_ofNat, Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]; norm_num,
      by rw [Int.cast_ofNat, Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num⟩
  have hfc : firstCrossing counterexampleP12 counterexampleB12 ω ωStar = (5 : ℕ∞) := by
    rw [show (5 : ℕ∞) = ((5 : ℕ) : ℕ∞) from rfl, firstCrossing_eq_coe_iff]
    refine ⟨by rw [hh 5, hr]; norm_num, fun k hk ↦ ?_⟩
    interval_cases k <;> (rw [hh, hr]; norm_num)
  refine ⟨counterexampleP12_mem_rowStochastic, counterexampleP12_isPrimitive,
    by norm_num [counterexampleB12],
    ⟨fun i ↦ by fin_cases i <;> norm_num [ω], by norm_num [Fin.sum_univ_three, ω]⟩,
    ⟨fun i ↦ by fin_cases i <;> norm_num [ωStar], by norm_num [Fin.sum_univ_three, ωStar]⟩,
    hh, hz₂_eq, by rw [hz₂_eq]; norm_num, hfl,
    by rw [hfl, show (4 : ℤ).toNat + 2 = 6 from rfl, hh 6, hr]; norm_num,
    by rw [hh 0, hh 1, hh 2, hr]; norm_num, hfc, by rw [hfc]; exact ENat.natCast_ne_top 5⟩

end Counterexamples

end Papers.arxiv_2107_11939
