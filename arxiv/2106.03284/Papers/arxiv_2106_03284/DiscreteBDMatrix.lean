module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Exactly solvable discrete time
   birth and death processes", arXiv:2106.03284, https://arxiv.org/abs/2106.03284, DOI:
   https://doi.org/10.1063/5.0079228. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03284.MarkovChain

/-!
# Tri-Diagonal Discrete-Time Birth-and-Death Transition Operators

Formalization under standard Lean axioms of the tri-diagonal random-walk / discrete-time
birth-and-death operators of Section 2 (`Markov chain`) of Ryu Sasaki, *Exactly solvable discrete
time birth and death processes*, `arXiv:2106.03284v1` (`main.tex`,
lines 217–272), on both finite lattices `Fin (N + 1)` (`{0, 1, ..., N}`) and the semi-infinite
lattice `ℕ` (`ℤ_{≥ 0}`):

1. **Finite discrete-time birth-and-death matrices**:
   `finDiscreteBDMatrix`, tri-diagonality `finDiscreteBDMatrix_eq_zero_of_two_le_abs_sub`,
   admissible rate conditions `IsFinDiscreteBDRates` (`\eqref{Lndef1}`–`\eqref{bdcond1}`), column
   stochasticity `IsFinDiscreteBDRates.isColStochasticMatrix`, and inner-point and endpoint
   one-step evolution equations (`\eqref{randomend}`).
2. **Semi-infinite discrete-time birth-and-death kernels**:
   `natDiscreteBDKernel`, tri-diagonality `natDiscreteBDKernel_eq_zero_of_two_le_abs_sub`,
   admissible rate conditions `IsNatDiscreteBDRates`, column stochasticity
   `IsNatDiscreteBDRates.isNatColStochastic`, and inner-point and left-endpoint one-step evolution
   equations.
3. **Intended-domain witnesses**:
   `finDiscreteBDRates_ehrenfest_witness` (lazy Ehrenfest / symmetric Krawtchouk chain on `Fin 3`)
   and `natDiscreteBDRates_const_witness` (constant-rate M/M/1 random walk on `ℕ`).

## Main declarations

* `Papers.arxiv_2106_03284.finDiscreteBDMatrix`,
  `Papers.arxiv_2106_03284.finDiscreteBDMatrix_eq_zero_of_two_le_abs_sub`,
  `Papers.arxiv_2106_03284.IsFinDiscreteBDRates`,
  `Papers.arxiv_2106_03284.IsFinDiscreteBDRates.isColStochasticMatrix`,
  `Papers.arxiv_2106_03284.finDiscreteBDMatrix_mulVec_inner`,
  `Papers.arxiv_2106_03284.finDiscreteBDMatrix_mulVec_zero`,
  `Papers.arxiv_2106_03284.finDiscreteBDMatrix_mulVec_last`.
* `Papers.arxiv_2106_03284.natDiscreteBDKernel`,
  `Papers.arxiv_2106_03284.natDiscreteBDKernel_eq_zero_of_two_le_abs_sub`,
  `Papers.arxiv_2106_03284.IsNatDiscreteBDRates`,
  `Papers.arxiv_2106_03284.IsNatDiscreteBDRates.isNatColStochastic`,
  `Papers.arxiv_2106_03284.natMarkovStep_natDiscreteBDKernel_succ`,
  `Papers.arxiv_2106_03284.natMarkovStep_natDiscreteBDKernel_zero`.
* `Papers.arxiv_2106_03284.finDiscreteBDRates_ehrenfest_witness`,
  `Papers.arxiv_2106_03284.natDiscreteBDRates_const_witness`.

## Source correspondence

`main.tex`, Section 2 (`\label{sec:Markov}`, lines 217–272):
* `\label{jacobi}`, `\label{randomend}` (`lines 217–272`):
  `finDiscreteBDMatrix`, `finDiscreteBDMatrix_eq_zero_of_two_le_abs_sub`, `IsFinDiscreteBDRates`,
  `IsFinDiscreteBDRates.isColStochasticMatrix`, `finDiscreteBDMatrix_mulVec_inner`,
  `finDiscreteBDMatrix_mulVec_zero`, `finDiscreteBDMatrix_mulVec_last`, `natDiscreteBDKernel`,
  `natDiscreteBDKernel_eq_zero_of_two_le_abs_sub`, `IsNatDiscreteBDRates`,
  `IsNatDiscreteBDRates.isNatColStochastic`, `natMarkovStep_natDiscreteBDKernel_succ`,
  `natMarkovStep_natDiscreteBDKernel_of_one_le`, `natMarkovStep_natDiscreteBDKernel_zero`,
  `finDiscreteBDRates_ehrenfest_witness`, `natDiscreteBDRates_const_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_03284

open Finset
open scoped BigOperators Matrix

/-! ### 1. Finite tri-diagonal discrete-time birth-and-death matrices -/

section FiniteDiscreteBD

variable {N : ℕ} {Bbar Dbar : ℕ → ℝ}

/-- Finite `(N + 1) × (N + 1)` tri-diagonal discrete-time birth-and-death transition matrix on
`Fin (N + 1)` with forward jump probabilities `Bbar` (`y → y + 1`), backward jump probabilities
`Dbar` (`y → y - 1`), and holding probabilities `1 - Bbar y - Dbar y` (`y → y`). -/
def finDiscreteBDMatrix (N : ℕ) (Bbar Dbar : ℕ → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun x y ↦
    if (x : ℕ) = (y : ℕ) then 1 - Bbar y - Dbar y
    else if (x : ℕ) = (y : ℕ) + 1 then Bbar y
    else if (x : ℕ) + 1 = (y : ℕ) then Dbar y
    else 0

lemma finDiscreteBDMatrix_def (N : ℕ) (Bbar Dbar : ℕ → ℝ) :
    finDiscreteBDMatrix N Bbar Dbar = Matrix.of fun (x y : Fin (N + 1)) ↦
      if (x : ℕ) = (y : ℕ) then 1 - Bbar y - Dbar y
      else if (x : ℕ) = (y : ℕ) + 1 then Bbar y
      else if (x : ℕ) + 1 = (y : ℕ) then Dbar y
      else 0 := by rfl

lemma finDiscreteBDMatrix_apply (N : ℕ) (Bbar Dbar : ℕ → ℝ) (x y : Fin (N + 1)) :
    finDiscreteBDMatrix N Bbar Dbar x y =
      if (x : ℕ) = (y : ℕ) then 1 - Bbar y - Dbar y
      else if (x : ℕ) = (y : ℕ) + 1 then Bbar y
      else if (x : ℕ) + 1 = (y : ℕ) then Dbar y
      else 0 := by rfl

@[simp, grind =]
lemma finDiscreteBDMatrix_diag (N : ℕ) (Bbar Dbar : ℕ → ℝ) (x : Fin (N + 1)) :
    finDiscreteBDMatrix N Bbar Dbar x x = 1 - Bbar x - Dbar x := by
  simp [finDiscreteBDMatrix_apply]

lemma finDiscreteBDMatrix_subdiag (N : ℕ) (Bbar Dbar : ℕ → ℝ) {x y : Fin (N + 1)}
    (h : (x : ℕ) = (y : ℕ) + 1) : finDiscreteBDMatrix N Bbar Dbar x y = Bbar y := by
  simp [finDiscreteBDMatrix_apply, h]

@[simp, grind =]
lemma finDiscreteBDMatrix_succ_castSucc (N : ℕ) (Bbar Dbar : ℕ → ℝ) (y : Fin N) :
    finDiscreteBDMatrix N Bbar Dbar y.succ y.castSucc = Bbar y :=
  finDiscreteBDMatrix_subdiag N Bbar Dbar (by simp [Fin.val_succ, Fin.val_castSucc])

lemma finDiscreteBDMatrix_superdiag (N : ℕ) (Bbar Dbar : ℕ → ℝ) {x y : Fin (N + 1)}
    (h : (x : ℕ) + 1 = (y : ℕ)) : finDiscreteBDMatrix N Bbar Dbar x y = Dbar y := by
  have h₀ : (x : ℕ) ≠ (y : ℕ) := by omega
  have h₁ : (x : ℕ) ≠ (y : ℕ) + 1 := by omega
  simp only [finDiscreteBDMatrix_apply, h₀, h₁, h, ↓reduceIte]

@[simp, grind =]
lemma finDiscreteBDMatrix_castSucc_succ (N : ℕ) (Bbar Dbar : ℕ → ℝ) (x : Fin N) :
    finDiscreteBDMatrix N Bbar Dbar x.castSucc x.succ = Dbar ((x : ℕ) + 1) :=
  finDiscreteBDMatrix_superdiag N Bbar Dbar (by simp [Fin.val_castSucc, Fin.val_succ])

lemma finDiscreteBDMatrix_eq_zero_of_ne (N : ℕ) (Bbar Dbar : ℕ → ℝ) {x y : Fin (N + 1)}
    (h₀ : (x : ℕ) ≠ (y : ℕ)) (h₁ : (x : ℕ) ≠ (y : ℕ) + 1) (h₂ : (x : ℕ) + 1 ≠ (y : ℕ)) :
    finDiscreteBDMatrix N Bbar Dbar x y = 0 := by
  simp only [finDiscreteBDMatrix_apply, h₀, h₁, h₂, ↓reduceIte]

/-- Tri-diagonality of `finDiscreteBDMatrix`: entries vanish whenever `2 ≤ |(x : ℤ) - (y : ℤ)|`. -/
theorem finDiscreteBDMatrix_eq_zero_of_two_le_abs_sub (N : ℕ) (Bbar Dbar : ℕ → ℝ)
    {x y : Fin (N + 1)} (h : 2 ≤ |(x : ℤ) - (y : ℤ)|) :
    finDiscreteBDMatrix N Bbar Dbar x y = 0 := by
  rcases abs_cases ((x : ℤ) - (y : ℤ)) with ⟨hab, _⟩ | ⟨hab, _⟩ <;>
    · rw [hab] at h
      exact finDiscreteBDMatrix_eq_zero_of_ne N Bbar Dbar (by omega) (by omega) (by omega)

private lemma finDiscreteBDMatrix_eq_add_three (N : ℕ) (Bbar Dbar : ℕ → ℝ) (x y : Fin (N + 1)) :
    finDiscreteBDMatrix N Bbar Dbar x y =
      (if x = y then 1 - Bbar y - Dbar y else 0) +
      (if (x : ℕ) = (y : ℕ) + 1 then Bbar y else 0) +
      (if (x : ℕ) + 1 = (y : ℕ) then Dbar y else 0) := by
  rw [finDiscreteBDMatrix_apply, if_congr Fin.ext_iff.symm rfl rfl]
  rcases eq_or_ne x y with rfl | hne
  · have h₁ : ¬ ((x : ℕ) = (x : ℕ) + 1) := by omega
    have h₂ : ¬ ((x : ℕ) + 1 = (x : ℕ)) := by omega
    simp only [↓reduceIte, h₁, h₂, add_zero]
  · simp only [hne, ↓reduceIte, zero_add]
    by_cases h₁ : (x : ℕ) = (y : ℕ) + 1
    · have h₂ : ¬ ((y : ℕ) + 1 + 1 = (y : ℕ)) := by omega
      simp only [h₁, h₂, ↓reduceIte, add_zero]
    · simp only [h₁, ↓reduceIte, zero_add]

private lemma sum_fin_ite_eq_of_val {P : Fin (N + 1) → Prop} [DecidablePred P]
    (f : Fin (N + 1) → ℝ) (u : Fin (N + 1)) (hu : ∀ z : Fin (N + 1), P z ↔ z = u) :
    ∑ z : Fin (N + 1), (if P z then f z else 0) = f u := by
  simp only [hu, sum_ite_eq', mem_univ, ↓reduceIte]

/-- Admissibility conditions for discrete-time birth-and-death rates `Bbar` and `Dbar` on the
finite lattice `{0, 1, ..., N}`: reflecting boundary conditions `Dbar 0 = 0` and `Bbar N = 0`,
positivity of interior jump probabilities, and `Bbar x + Dbar x < 1` on `{0, ..., N}`. -/
def IsFinDiscreteBDRates (N : ℕ) (Bbar Dbar : ℕ → ℝ) : Prop :=
  Dbar 0 = 0 ∧ Bbar N = 0 ∧ (∀ x < N, 0 < Bbar x) ∧
    (∀ x, 1 ≤ x → x ≤ N → 0 < Dbar x) ∧ ∀ x ≤ N, Bbar x + Dbar x < 1

lemma isFinDiscreteBDRates_def (N : ℕ) (Bbar Dbar : ℕ → ℝ) :
    IsFinDiscreteBDRates N Bbar Dbar =
      (Dbar 0 = 0 ∧ Bbar N = 0 ∧ (∀ x < N, 0 < Bbar x) ∧
        (∀ x, 1 ≤ x → x ≤ N → 0 < Dbar x) ∧ ∀ x ≤ N, Bbar x + Dbar x < 1) := by rfl

@[grind =] lemma isFinDiscreteBDRates_iff :
    IsFinDiscreteBDRates N Bbar Dbar ↔
      Dbar 0 = 0 ∧ Bbar N = 0 ∧ (∀ x < N, 0 < Bbar x) ∧
        (∀ x, 1 ≤ x → x ≤ N → 0 < Dbar x) ∧ ∀ x ≤ N, Bbar x + Dbar x < 1 := by rfl

lemma IsFinDiscreteBDRates.Dbar_zero (h : IsFinDiscreteBDRates N Bbar Dbar) : Dbar 0 = 0 := h.1
lemma IsFinDiscreteBDRates.Bbar_last (h : IsFinDiscreteBDRates N Bbar Dbar) : Bbar N = 0 := h.2.1
lemma IsFinDiscreteBDRates.Bbar_pos (h : IsFinDiscreteBDRates N Bbar Dbar) {x : ℕ} (hx : x < N) :
    0 < Bbar x := h.2.2.1 x hx
lemma IsFinDiscreteBDRates.Dbar_pos (h : IsFinDiscreteBDRates N Bbar Dbar) {x : ℕ} (hx₁ : 1 ≤ x)
    (hx₂ : x ≤ N) : 0 < Dbar x := h.2.2.2.1 x hx₁ hx₂
lemma IsFinDiscreteBDRates.add_lt_one (h : IsFinDiscreteBDRates N Bbar Dbar) {x : ℕ}
    (hx : x ≤ N) : Bbar x + Dbar x < 1 := h.2.2.2.2 x hx

lemma IsFinDiscreteBDRates.Bbar_nonneg (h : IsFinDiscreteBDRates N Bbar Dbar) {x : ℕ}
    (hx : x ≤ N) : 0 ≤ Bbar x := by
  rcases lt_or_eq_of_le hx with hlt | rfl
  · exact (h.Bbar_pos hlt).le
  · simp [h.Bbar_last]

lemma IsFinDiscreteBDRates.Dbar_nonneg (h : IsFinDiscreteBDRates N Bbar Dbar) {x : ℕ}
    (hx : x ≤ N) : 0 ≤ Dbar x := by
  rcases eq_or_ne x 0 with rfl | hne
  · simp [h.Dbar_zero]
  · exact (h.Dbar_pos (Nat.one_le_iff_ne_zero.mpr hne) hx).le

lemma IsFinDiscreteBDRates.Bbar_lt_one (h : IsFinDiscreteBDRates N Bbar Dbar) {x : ℕ}
    (hx : x ≤ N) : Bbar x < 1 :=
  lt_of_le_of_lt (le_add_of_nonneg_right (h.Dbar_nonneg hx)) (h.add_lt_one hx)

lemma IsFinDiscreteBDRates.Dbar_lt_one (h : IsFinDiscreteBDRates N Bbar Dbar) {x : ℕ}
    (hx : x ≤ N) : Dbar x < 1 :=
  lt_of_le_of_lt (le_add_of_nonneg_left (h.Bbar_nonneg hx)) (h.add_lt_one hx)

lemma IsFinDiscreteBDRates.diag_pos (h : IsFinDiscreteBDRates N Bbar Dbar) {x : ℕ} (hx : x ≤ N) :
    0 < 1 - Bbar x - Dbar x := by linarith [h.add_lt_one hx]

lemma IsFinDiscreteBDRates.add_pos (h : IsFinDiscreteBDRates N Bbar Dbar) (hN : 1 ≤ N) {x : ℕ}
    (hx : x ≤ N) : 0 < Bbar x + Dbar x := by
  rcases eq_or_ne x 0 with rfl | hne
  · linarith [h.Bbar_pos (show 0 < N by omega), h.Dbar_zero]
  · linarith [h.Bbar_nonneg hx, h.Dbar_pos (Nat.one_le_iff_ne_zero.mpr hne) hx]

lemma col_sum_finDiscreteBDMatrix (N : ℕ) (hD₀ : Dbar 0 = 0) (hB_N : Bbar N = 0)
    (y : Fin (N + 1)) : ∑ x : Fin (N + 1), finDiscreteBDMatrix N Bbar Dbar x y = 1 := by
  simp only [finDiscreteBDMatrix_eq_add_three, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  have hsub : ∑ x : Fin (N + 1), (if (x : ℕ) = (y : ℕ) + 1 then Bbar y else 0) = Bbar y := by
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ y.isLt) with hy | hy
    · exact sum_fin_ite_eq_of_val (fun _ ↦ Bbar y) ⟨(y : ℕ) + 1, by omega⟩
        fun x ↦ by rw [Fin.ext_iff]
    · simp [hy, hB_N]
  have hsup : ∑ x : Fin (N + 1), (if (x : ℕ) + 1 = (y : ℕ) then Dbar y else 0) = Dbar y := by
    rcases eq_or_ne (y : ℕ) 0 with hy | hy
    · simp [hy, hD₀]
    · exact sum_fin_ite_eq_of_val (fun _ ↦ Dbar y) ⟨(y : ℕ) - 1, by omega⟩
        fun x ↦ by rw [Fin.ext_iff]; dsimp; omega
  rw [hsub, hsup]; ring

/-- Every finite discrete-time birth-and-death matrix with admissible rates `IsFinDiscreteBDRates`
is column-stochastic. -/
theorem IsFinDiscreteBDRates.isColStochasticMatrix (h : IsFinDiscreteBDRates N Bbar Dbar) :
    IsColStochasticMatrix (finDiscreteBDMatrix N Bbar Dbar) := by
  refine isColStochasticMatrix_iff.mpr
    ⟨fun x y ↦ ?_, col_sum_finDiscreteBDMatrix N h.Dbar_zero h.Bbar_last⟩
  have hy : (y : ℕ) ≤ N := Nat.le_of_lt_succ y.isLt
  rw [finDiscreteBDMatrix_apply]
  split_ifs
  · exact (h.diag_pos hy).le
  · exact h.Bbar_nonneg hy
  · exact h.Dbar_nonneg hy
  · exact le_rfl

/-- Inner-point one-step evolution for `finDiscreteBDMatrix` at any interior lattice point
`1 ≤ (x : ℕ)` with `(x : ℕ) + 1 ≤ N`. -/
theorem finDiscreteBDMatrix_mulVec_inner (N : ℕ) (Bbar Dbar : ℕ → ℝ) (p : Fin (N + 1) → ℝ)
    {x : Fin (N + 1)} (hx₁ : 1 ≤ (x : ℕ)) (hx₂ : (x : ℕ) + 1 ≤ N) :
    (finDiscreteBDMatrix N Bbar Dbar).mulVec p x =
      (1 - Bbar x - Dbar x) * p x +
        Bbar ((x : ℕ) - 1) * p ⟨(x : ℕ) - 1, by omega⟩ +
        Dbar ((x : ℕ) + 1) * p ⟨(x : ℕ) + 1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, finDiscreteBDMatrix_eq_add_three, right_distrib,
    sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [sum_fin_ite_eq_of_val (fun y ↦ Bbar y * p y) ⟨(x : ℕ) - 1, by omega⟩
      (fun y ↦ by rw [Fin.ext_iff]; dsimp; omega),
    sum_fin_ite_eq_of_val (fun y ↦ Dbar y * p y) ⟨(x : ℕ) + 1, by omega⟩
      (fun y ↦ by rw [Fin.ext_iff]; dsimp; omega)]

/-- Left-endpoint (`0`) one-step evolution for `finDiscreteBDMatrix` when `1 ≤ N` and
`Dbar 0 = 0`. -/
theorem finDiscreteBDMatrix_mulVec_zero (hN : 1 ≤ N) (hD₀ : Dbar 0 = 0)
    (p : Fin (N + 1) → ℝ) :
    (finDiscreteBDMatrix N Bbar Dbar).mulVec p 0 =
      (1 - Bbar 0) * p 0 + Dbar 1 * p ⟨1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, finDiscreteBDMatrix_eq_add_three, right_distrib,
    sum_add_distrib, ite_mul, zero_mul]
  have hd : ∑ y : Fin (N + 1), (if (0 : Fin (N + 1)) = y then (1 - Bbar y - Dbar y) * p y else 0) =
      (1 - Bbar 0) * p 0 := by simp [hD₀]
  have hsub : ∑ y : Fin (N + 1),
      (if ((0 : Fin (N + 1)) : ℕ) = (y : ℕ) + 1 then Bbar y * p y else 0) = 0 := by simp
  rw [hd, hsub, add_zero, sum_fin_ite_eq_of_val (fun y ↦ Dbar y * p y) ⟨1, by omega⟩
    (fun y ↦ by rw [Fin.ext_iff]; dsimp; omega)]

/-- Right-endpoint (`Fin.last N`) one-step evolution for `finDiscreteBDMatrix` when `1 ≤ N` and
`Bbar N = 0`. -/
theorem finDiscreteBDMatrix_mulVec_last (hN : 1 ≤ N) (hB_N : Bbar N = 0)
    (p : Fin (N + 1) → ℝ) :
    (finDiscreteBDMatrix N Bbar Dbar).mulVec p (Fin.last N) =
      Bbar (N - 1) * p ⟨N - 1, by omega⟩ + (1 - Dbar N) * p (Fin.last N) := by
  simp only [Matrix.mulVec, dotProduct, finDiscreteBDMatrix_eq_add_three, right_distrib,
    sum_add_distrib, ite_mul, zero_mul]
  have hd : ∑ y : Fin (N + 1),
      (if Fin.last N = y then (1 - Bbar y - Dbar y) * p y else 0) =
        (1 - Dbar N) * p (Fin.last N) := by simp [hB_N]
  have hsup : ∑ y : Fin (N + 1),
      (if ((Fin.last N : Fin (N + 1)) : ℕ) + 1 = (y : ℕ) then Dbar y * p y else 0) = 0 :=
    sum_eq_zero fun y _ ↦ by
      have hy := y.isLt; simp only [Fin.val_last]; split_ifs <;> first | omega | rfl
  rw [hd, sum_fin_ite_eq_of_val (fun y ↦ Bbar y * p y) ⟨N - 1, by omega⟩
    (fun y ↦ by rw [Fin.ext_iff]; dsimp; omega), hsup, add_zero, add_comm]

lemma IsFinDiscreteBDRates.mulVec_zero (h : IsFinDiscreteBDRates N Bbar Dbar) (hN : 1 ≤ N)
    (p : Fin (N + 1) → ℝ) :
    (finDiscreteBDMatrix N Bbar Dbar).mulVec p 0 =
      (1 - Bbar 0) * p 0 + Dbar 1 * p ⟨1, by omega⟩ :=
  finDiscreteBDMatrix_mulVec_zero hN h.Dbar_zero p

lemma IsFinDiscreteBDRates.mulVec_last (h : IsFinDiscreteBDRates N Bbar Dbar) (hN : 1 ≤ N)
    (p : Fin (N + 1) → ℝ) :
    (finDiscreteBDMatrix N Bbar Dbar).mulVec p (Fin.last N) =
      Bbar (N - 1) * p ⟨N - 1, by omega⟩ + (1 - Dbar N) * p (Fin.last N) :=
  finDiscreteBDMatrix_mulVec_last hN h.Bbar_last p

end FiniteDiscreteBD

/-! ### 2. Semi-infinite tri-diagonal discrete-time birth-and-death kernels -/

section NatDiscreteBD

variable {Bbar Dbar : ℕ → ℝ}

/-- Semi-infinite tri-diagonal discrete-time birth-and-death transition kernel on `ℕ` with forward
jump probabilities `Bbar` (`y → y + 1`), backward jump probabilities `Dbar` (`y → y - 1`), and
holding probabilities `1 - Bbar y - Dbar y` (`y → y`). -/
def natDiscreteBDKernel (Bbar Dbar : ℕ → ℝ) (x y : ℕ) : ℝ :=
  if x = y then 1 - Bbar y - Dbar y
  else if x = y + 1 then Bbar y
  else if x + 1 = y then Dbar y
  else 0

lemma natDiscreteBDKernel_def (Bbar Dbar : ℕ → ℝ) :
    natDiscreteBDKernel Bbar Dbar = fun x y ↦
      if x = y then 1 - Bbar y - Dbar y
      else if x = y + 1 then Bbar y
      else if x + 1 = y then Dbar y
      else 0 := by rfl

lemma natDiscreteBDKernel_apply (Bbar Dbar : ℕ → ℝ) (x y : ℕ) :
    natDiscreteBDKernel Bbar Dbar x y =
      if x = y then 1 - Bbar y - Dbar y
      else if x = y + 1 then Bbar y
      else if x + 1 = y then Dbar y
      else 0 := by rfl

@[simp, grind =]
lemma natDiscreteBDKernel_diag (Bbar Dbar : ℕ → ℝ) (x : ℕ) :
    natDiscreteBDKernel Bbar Dbar x x = 1 - Bbar x - Dbar x := by simp [natDiscreteBDKernel_apply]

@[simp, grind =]
lemma natDiscreteBDKernel_succ_left (Bbar Dbar : ℕ → ℝ) (y : ℕ) :
    natDiscreteBDKernel Bbar Dbar (y + 1) y = Bbar y := by simp [natDiscreteBDKernel_apply]

@[simp, grind =]
lemma natDiscreteBDKernel_succ_right (Bbar Dbar : ℕ → ℝ) (x : ℕ) :
    natDiscreteBDKernel Bbar Dbar x (x + 1) = Dbar (x + 1) := by
  have h₀ : x ≠ x + 1 := by omega
  have h₁ : x ≠ x + 1 + 1 := by omega
  simp only [natDiscreteBDKernel_apply, h₀, h₁, ↓reduceIte]

lemma natDiscreteBDKernel_subdiag (Bbar Dbar : ℕ → ℝ) {x y : ℕ} (h : x = y + 1) :
    natDiscreteBDKernel Bbar Dbar x y = Bbar y := by
  subst h; exact natDiscreteBDKernel_succ_left _ _ y

lemma natDiscreteBDKernel_superdiag (Bbar Dbar : ℕ → ℝ) {x y : ℕ} (h : x + 1 = y) :
    natDiscreteBDKernel Bbar Dbar x y = Dbar y := by
  subst h; exact natDiscreteBDKernel_succ_right _ _ x

lemma natDiscreteBDKernel_eq_zero_of_ne (Bbar Dbar : ℕ → ℝ) {x y : ℕ}
    (h₀ : x ≠ y) (h₁ : x ≠ y + 1) (h₂ : x + 1 ≠ y) :
    natDiscreteBDKernel Bbar Dbar x y = 0 := by
  simp only [natDiscreteBDKernel_apply, h₀, h₁, h₂, ↓reduceIte]

/-- Tri-diagonality of `natDiscreteBDKernel`: entries vanish whenever `2 ≤ |(x : ℤ) - (y : ℤ)|`. -/
theorem natDiscreteBDKernel_eq_zero_of_two_le_abs_sub (Bbar Dbar : ℕ → ℝ) {x y : ℕ}
    (h : 2 ≤ |(x : ℤ) - (y : ℤ)|) : natDiscreteBDKernel Bbar Dbar x y = 0 := by
  rcases abs_cases ((x : ℤ) - (y : ℤ)) with ⟨hab, _⟩ | ⟨hab, _⟩ <;>
    · rw [hab] at h
      exact natDiscreteBDKernel_eq_zero_of_ne Bbar Dbar (by omega) (by omega) (by omega)

private lemma natDiscreteBDKernel_eq_add_three (Bbar Dbar : ℕ → ℝ) (x y : ℕ) :
    natDiscreteBDKernel Bbar Dbar x y =
      (if x = y then 1 - Bbar y - Dbar y else 0) +
      (if x = y + 1 then Bbar y else 0) +
      (if x + 1 = y then Dbar y else 0) := by
  rw [natDiscreteBDKernel_apply]
  rcases eq_or_ne x y with rfl | hne
  · have h₁ : ¬ (x = x + 1) := by omega
    have h₂ : ¬ (x + 1 = x) := by omega
    simp only [↓reduceIte, h₁, h₂, add_zero]
  · simp only [hne, ↓reduceIte, zero_add]
    by_cases h₁ : x = y + 1
    · have h₂ : ¬ (y + 1 + 1 = y) := by omega
      simp only [h₁, h₂, ↓reduceIte, add_zero]
    · simp only [h₁, ↓reduceIte, zero_add]

/-- Admissibility conditions for discrete-time birth-and-death rates `Bbar` and `Dbar` on the
semi-infinite lattice `ℕ`: reflecting boundary condition `Dbar 0 = 0`, strict positivity of
`Bbar x` for all `x` and `Dbar x` for `1 ≤ x`, and `Bbar x + Dbar x < 1` for all `x`. -/
def IsNatDiscreteBDRates (Bbar Dbar : ℕ → ℝ) : Prop :=
  Dbar 0 = 0 ∧ (∀ x, 0 < Bbar x) ∧ (∀ x, 1 ≤ x → 0 < Dbar x) ∧ ∀ x, Bbar x + Dbar x < 1

lemma isNatDiscreteBDRates_def (Bbar Dbar : ℕ → ℝ) :
    IsNatDiscreteBDRates Bbar Dbar =
      (Dbar 0 = 0 ∧ (∀ x, 0 < Bbar x) ∧ (∀ x, 1 ≤ x → 0 < Dbar x) ∧ ∀ x, Bbar x + Dbar x < 1) :=
  by rfl

@[grind =] lemma isNatDiscreteBDRates_iff :
    IsNatDiscreteBDRates Bbar Dbar ↔
      Dbar 0 = 0 ∧ (∀ x, 0 < Bbar x) ∧ (∀ x, 1 ≤ x → 0 < Dbar x) ∧ ∀ x, Bbar x + Dbar x < 1 :=
  by rfl

lemma IsNatDiscreteBDRates.Dbar_zero (h : IsNatDiscreteBDRates Bbar Dbar) : Dbar 0 = 0 := h.1
lemma IsNatDiscreteBDRates.Bbar_pos (h : IsNatDiscreteBDRates Bbar Dbar) (x : ℕ) :
    0 < Bbar x := h.2.1 x
lemma IsNatDiscreteBDRates.Dbar_pos (h : IsNatDiscreteBDRates Bbar Dbar) {x : ℕ} (hx : 1 ≤ x) :
    0 < Dbar x := h.2.2.1 x hx
lemma IsNatDiscreteBDRates.add_lt_one (h : IsNatDiscreteBDRates Bbar Dbar) (x : ℕ) :
    Bbar x + Dbar x < 1 := h.2.2.2 x
lemma IsNatDiscreteBDRates.Bbar_nonneg (h : IsNatDiscreteBDRates Bbar Dbar) (x : ℕ) :
    0 ≤ Bbar x := (h.Bbar_pos x).le

lemma IsNatDiscreteBDRates.Dbar_nonneg (h : IsNatDiscreteBDRates Bbar Dbar) (x : ℕ) :
    0 ≤ Dbar x := by
  rcases eq_or_ne x 0 with rfl | hne
  · simp [h.Dbar_zero]
  · exact (h.Dbar_pos (Nat.one_le_iff_ne_zero.mpr hne)).le

lemma IsNatDiscreteBDRates.Bbar_lt_one (h : IsNatDiscreteBDRates Bbar Dbar) (x : ℕ) : Bbar x < 1 :=
  lt_of_le_of_lt (le_add_of_nonneg_right (h.Dbar_nonneg x)) (h.add_lt_one x)

lemma IsNatDiscreteBDRates.Dbar_lt_one (h : IsNatDiscreteBDRates Bbar Dbar) (x : ℕ) : Dbar x < 1 :=
  lt_of_le_of_lt (le_add_of_nonneg_left (h.Bbar_nonneg x)) (h.add_lt_one x)

lemma IsNatDiscreteBDRates.diag_pos (h : IsNatDiscreteBDRates Bbar Dbar) (x : ℕ) :
    0 < 1 - Bbar x - Dbar x := by linarith [h.add_lt_one x]

lemma IsNatDiscreteBDRates.add_pos (h : IsNatDiscreteBDRates Bbar Dbar) (x : ℕ) :
    0 < Bbar x + Dbar x := add_pos_of_pos_of_nonneg (h.Bbar_pos x) (h.Dbar_nonneg x)

lemma hasSum_col_natDiscreteBDKernel (hD₀ : Dbar 0 = 0) (y : ℕ) :
    HasSum (fun x ↦ natDiscreteBDKernel Bbar Dbar x y) 1 := by
  have hd := hasSum_ite_eq y (1 - Bbar y - Dbar y)
  have hsub := hasSum_ite_eq (y + 1) (Bbar y)
  have hsup : HasSum (fun x ↦ if x + 1 = y then Dbar y else 0) (Dbar y) := by
    rcases y with _ | k
    · simp [hD₀]
    · have hiff : (fun x ↦ if x + 1 = k + 1 then Dbar (k + 1) else 0) =
          fun x ↦ if x = k then Dbar (k + 1) else 0 := by ext x; simp
      rw [hiff]; exact hasSum_ite_eq k (Dbar (k + 1))
  have hsum := (hd.add hsub).add hsup
  have hfn : (fun x ↦ (if x = y then 1 - Bbar y - Dbar y else 0) +
      (if x = y + 1 then Bbar y else 0) + (if x + 1 = y then Dbar y else 0)) =
      fun x ↦ natDiscreteBDKernel Bbar Dbar x y :=
    funext fun x ↦ (natDiscreteBDKernel_eq_add_three Bbar Dbar x y).symm
  have hval : 1 - Bbar y - Dbar y + Bbar y + Dbar y = 1 := by ring
  rwa [hfn, hval] at hsum

/-- Every semi-infinite discrete-time birth-and-death kernel with admissible rates
`IsNatDiscreteBDRates` is column-stochastic on `ℕ`. -/
theorem IsNatDiscreteBDRates.isNatColStochastic (h : IsNatDiscreteBDRates Bbar Dbar) :
    IsNatColStochastic (natDiscreteBDKernel Bbar Dbar) := by
  refine isNatColStochastic_iff.mpr ⟨fun x y ↦ ?_, hasSum_col_natDiscreteBDKernel h.Dbar_zero⟩
  rw [natDiscreteBDKernel_apply]
  split_ifs
  · exact (h.diag_pos y).le
  · exact h.Bbar_nonneg y
  · exact h.Dbar_nonneg y
  · exact le_rfl

/-- Inner-point one-step evolution for `natDiscreteBDKernel` at `x + 1`. -/
@[grind =]
theorem natMarkovStep_natDiscreteBDKernel_succ (Bbar Dbar p : ℕ → ℝ) (x : ℕ) :
    natMarkovStep (natDiscreteBDKernel Bbar Dbar) p (x + 1) =
      (1 - Bbar (x + 1) - Dbar (x + 1)) * p (x + 1) +
        Bbar x * p x + Dbar (x + 2) * p (x + 2) := by
  rw [natMarkovStep_apply]
  have hfn : (fun y ↦ natDiscreteBDKernel Bbar Dbar (x + 1) y * p y) =
      fun y ↦ (if y = x + 1 then (1 - Bbar (x + 1) - Dbar (x + 1)) * p (x + 1) else 0) +
        (if y = x then Bbar x * p x else 0) +
        (if y = x + 2 then Dbar (x + 2) * p (x + 2) else 0) := by
    ext y
    rw [natDiscreteBDKernel_eq_add_three, right_distrib, right_distrib]
    have hd : (if x + 1 = y then 1 - Bbar y - Dbar y else 0) * p y =
        if y = x + 1 then (1 - Bbar (x + 1) - Dbar (x + 1)) * p (x + 1) else 0 := by
      rcases eq_or_ne y (x + 1) with rfl | hne
      · simp
      · simp [hne, Ne.symm hne]
    have hsub : (if x + 1 = y + 1 then Bbar y else 0) * p y =
        if y = x then Bbar x * p x else 0 := by
      rcases eq_or_ne y x with rfl | hne
      · simp
      · simp [hne, Ne.symm hne]
    have hsup : (if x + 1 + 1 = y then Dbar y else 0) * p y =
        if y = x + 2 then Dbar (x + 2) * p (x + 2) else 0 := by
      rcases eq_or_ne y (x + 2) with rfl | hne
      · simp
      · have hne' : x + 1 + 1 ≠ y := by omega
        simp [hne, hne']
    rw [hd, hsub, hsup]
  rw [hfn]
  exact (((hasSum_ite_eq (x + 1) ((1 - Bbar (x + 1) - Dbar (x + 1)) * p (x + 1))).add
    (hasSum_ite_eq x (Bbar x * p x))).add
      (hasSum_ite_eq (x + 2) (Dbar (x + 2) * p (x + 2)))).tsum_eq

/-- Inner-point one-step evolution for `natDiscreteBDKernel` at any `x` with `1 ≤ x`. -/
theorem natMarkovStep_natDiscreteBDKernel_of_one_le (Bbar Dbar p : ℕ → ℝ) {x : ℕ} (hx : 1 ≤ x) :
    natMarkovStep (natDiscreteBDKernel Bbar Dbar) p x =
      (1 - Bbar x - Dbar x) * p x +
        Bbar (x - 1) * p (x - 1) + Dbar (x + 1) * p (x + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hx
  simpa using natMarkovStep_natDiscreteBDKernel_succ Bbar Dbar p k

/-- Left-endpoint (`0`) one-step evolution for `natDiscreteBDKernel` when `Dbar 0 = 0`. -/
theorem natMarkovStep_natDiscreteBDKernel_zero (hD₀ : Dbar 0 = 0) (p : ℕ → ℝ) :
    natMarkovStep (natDiscreteBDKernel Bbar Dbar) p 0 =
      (1 - Bbar 0) * p 0 + Dbar 1 * p 1 := by
  rw [natMarkovStep_apply]
  have hfn : (fun y ↦ natDiscreteBDKernel Bbar Dbar 0 y * p y) =
      fun y ↦ (if y = 0 then (1 - Bbar 0) * p 0 else 0) +
        (if y = 1 then Dbar 1 * p 1 else 0) := by
    ext y
    rw [natDiscreteBDKernel_eq_add_three, right_distrib, right_distrib]
    have hd : (if 0 = y then 1 - Bbar y - Dbar y else 0) * p y =
        if y = 0 then (1 - Bbar 0) * p 0 else 0 := by
      rcases eq_or_ne y 0 with rfl | hne
      · simp [hD₀]
      · simp [hne, Ne.symm hne]
    have hsub : (if 0 = y + 1 then Bbar y else 0) * p y = 0 := by simp
    have hsup : (if 0 + 1 = y then Dbar y else 0) * p y =
        if y = 1 then Dbar 1 * p 1 else 0 := by
      rcases eq_or_ne y 1 with rfl | hne
      · simp
      · simp [hne, Ne.symm hne]
    rw [hd, hsub, hsup, add_zero]
  rw [hfn]
  exact ((hasSum_ite_eq 0 ((1 - Bbar 0) * p 0)).add (hasSum_ite_eq 1 (Dbar 1 * p 1))).tsum_eq

lemma IsNatDiscreteBDRates.natMarkovStep_zero (h : IsNatDiscreteBDRates Bbar Dbar) (p : ℕ → ℝ) :
    natMarkovStep (natDiscreteBDKernel Bbar Dbar) p 0 =
      (1 - Bbar 0) * p 0 + Dbar 1 * p 1 :=
  natMarkovStep_natDiscreteBDKernel_zero h.Dbar_zero p

end NatDiscreteBD

/-! ### 3. Concrete intended-domain non-vacuity witnesses -/

section Witnesses

/-- Non-vacuous finite discrete-time birth-and-death witness on `N = 2` (`Fin 3`, lazy Ehrenfest /
symmetric Krawtchouk chain with `Bbar x = (2 - x) / 4` and `Dbar x = x / 4` on `{0, 1, 2}`),
exhibiting admissible rates, column stochasticity, stationary distribution `(1/4, 1/2, 1/4)`, and
a sign-changing eigenvector `(1, 0, -1)` with eigenvalue `1 / 2 ≠ 1`. -/
theorem finDiscreteBDRates_ehrenfest_witness :
    let Bbar : ℕ → ℝ := fun x ↦ if x ≤ 2 then (2 - (x : ℝ)) / 4 else 0
    let Dbar : ℕ → ℝ := fun x ↦ if x ≤ 2 then (x : ℝ) / 4 else 0
    let L := finDiscreteBDMatrix 2 Bbar Dbar
    let π : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
    let v₁ : Fin 3 → ℝ := ![1, 0, -1]
    IsFinDiscreteBDRates 2 Bbar Dbar ∧
      IsColStochasticMatrix L ∧
      IsFinProbDist π ∧
      L.mulVec π = π ∧
      L.mulVec v₁ = (1 / 2 : ℝ) • v₁ ∧
      (∃ x, 0 < v₁ x) ∧ (∃ y, v₁ y < 0) := by
  intro Bbar Dbar L π v₁
  have hBD : IsFinDiscreteBDRates 2 Bbar Dbar := by
    refine ⟨by norm_num [Dbar], by norm_num [Bbar], ?_, ?_, ?_⟩
    · intro x hx; interval_cases x <;> norm_num [Bbar]
    · intro x hx₁ hx₂; interval_cases x <;> norm_num [Dbar]
    · intro x hx; interval_cases x <;> norm_num [Bbar, Dbar]
  have hL : IsColStochasticMatrix L := hBD.isColStochasticMatrix
  have hπ : IsFinProbDist π := by
    refine isFinProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩
    · fin_cases x <;> norm_num [π]
    · simp [Fin.sum_univ_three, π]; norm_num
  have hstat : L.mulVec π = π := by
    ext x
    fin_cases x <;>
      simp [L, π, Bbar, Dbar, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        finDiscreteBDMatrix_apply] <;>
      norm_num
  have hv₁_eig : L.mulVec v₁ = (1 / 2 : ℝ) • v₁ := by
    ext x
    fin_cases x <;>
      simp [L, v₁, Bbar, Dbar, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        finDiscreteBDMatrix_apply] <;>
      norm_num
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ by have h00 := congr_fun h0 0; norm_num [v₁] at h00
  exact ⟨hBD, hL, hπ, hstat, hv₁_eig,
    hL.exists_pos_and_neg_of_mulVec_eq_smul hv₁_ne hv₁_eig (by norm_num)⟩

/-- Non-vacuous semi-infinite discrete-time birth-and-death witness on `ℕ` (constant-rate M/M/1
random walk with `Bbar x = 1 / 6` and `Dbar x = 1 / 3` for `x ≥ 1`, `Dbar 0 = 0`), exhibiting
admissible rates, column stochasticity, and the exact geometric stationary probability distribution
`π x = (1 / 2) ^ (x + 1)`. -/
theorem natDiscreteBDRates_const_witness :
    let Bbar : ℕ → ℝ := fun _ ↦ 1 / 6
    let Dbar : ℕ → ℝ := fun x ↦ if x = 0 then 0 else 1 / 3
    let L := natDiscreteBDKernel Bbar Dbar
    let π : ℕ → ℝ := fun x ↦ (1 / 2 : ℝ) ^ (x + 1)
    IsNatDiscreteBDRates Bbar Dbar ∧
      IsNatColStochastic L ∧
      IsNatProbDist π ∧
      ∀ x, natMarkovStep L π x = π x := by
  intro Bbar Dbar L π
  have hBD : IsNatDiscreteBDRates Bbar Dbar := by
    refine ⟨by simp [Dbar], fun _ ↦ by norm_num [Bbar], fun x hx ↦ ?_, fun x ↦ ?_⟩
    · have hne : x ≠ 0 := by omega
      norm_num [Dbar, hne]
    · rcases eq_or_ne x 0 with rfl | hne
      · norm_num [Bbar, Dbar]
      · norm_num [Bbar, Dbar, hne]
  have hL : IsNatColStochastic L := hBD.isNatColStochastic
  have hπ : IsNatProbDist π := by
    refine isNatProbDist_iff.mpr ⟨fun x ↦ by positivity, ?_⟩
    have hgeom : HasSum (fun x : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ x)
        ((1 / 2 : ℝ) * (1 - 1 / 2 : ℝ)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ)
    have hfn : (fun x : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ x) = π := by
      ext x; simp [π, pow_succ']
    have hval : (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ)⁻¹ = 1 := by norm_num
    rwa [hfn, hval] at hgeom
  refine ⟨hBD, hL, hπ, fun x ↦ ?_⟩
  rcases x with _ | k
  · rw [hBD.natMarkovStep_zero π]; norm_num [Bbar, Dbar, π]
  · rw [natMarkovStep_natDiscreteBDKernel_succ]
    have hk1 : k + 1 ≠ 0 := by omega
    have hk2 : k + 2 ≠ 0 := by omega
    simp only [Bbar, Dbar, hk1, hk2, ↓reduceIte, π]; ring

end Witnesses

end Papers.arxiv_2106_03284
