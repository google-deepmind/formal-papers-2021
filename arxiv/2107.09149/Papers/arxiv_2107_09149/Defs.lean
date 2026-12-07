module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faqruddin Ali Azam, Edward Richmond, "On
   the Generating Function for Intervals in Young's Lattice", arXiv:2107.09149,
   https://arxiv.org/abs/2107.09149, DOI: https://doi.org/10.37236/11407. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.FlagVarieties.GrassmannianCell
public import PaperLib.Combinatorics.Young.BoxGeneratingSeries
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Order.Interval.Finset.Basic
public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.RingTheory.MvPowerSeries.Substitution

import PaperLib.Combinatorics.Young.RowLens
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Intervals in Young's Lattice and Multivariate Generating Series

This module develops the foundational definitions, concrete examples, and multivariate /
infinite-variable generating series for rank generating polynomials of lower order ideals in
Young's lattice, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2107.09149».instLocallyFiniteOrderYoungDiagram`,
  `Papers.«arxiv-2107.09149».instLocallyFiniteOrderBotYoungDiagram`,
  `Papers.«arxiv-2107.09149».card_bot_youngDiagram`,
  `Papers.«arxiv-2107.09149».Icc_bot_left`: scoped locally finite order instances and bottom-ideal
  reductions on `YoungDiagram` enabling `Finset.Icc μ lam` and `Finset.Iic lam`.
- `Papers.«arxiv-2107.09149».skewIntervalPoly`, `Papers.«arxiv-2107.09149».intervalPoly`:
  rank generating polynomials $P_{\mu, \lambda}(y)$ and $P_\lambda(y)$ in `ℤ[X]`, evaluation
  bridges, the $(2, 1)$ example, and the Gaussian $q$-binomial identity and asymptotics for
  rectangular diagrams `rectDiagram k n`.
- `Papers.«arxiv-2107.09149».PartitionsOfLen`, `Papers.«arxiv-2107.09149».PartitionsOfLenLast`,
  `Papers.«arxiv-2107.09149».PartitionsOfLenLe`: length-filtered families $\Lambda(k)$,
  $\Lambda(k, m)$, and $\Lambda(\le k)$.
- `Papers.«arxiv-2107.09149».genSeries`, `Papers.«arxiv-2107.09149».genSeriesPoly`,
  `Papers.«arxiv-2107.09149».genSeriesLast`, `Papers.«arxiv-2107.09149».fullGenSeries`,
  `Papers.«arxiv-2107.09149».embedVars`, `Papers.«arxiv-2107.09149».squareFreeMonomial`,
  `Papers.«arxiv-2107.09149».polySquareFreeMonomial`: multivariate and infinite-variable generating
  series $Q_k$, $Q_{k, m}$, and $Q$, variable embeddings, and square-free monomials $p_r$.

## Source correspondence

Source file: `main_v3.tex` (`arXiv:2107.09149v1`):
- Section 1 (pp. 1–2, lines 189–235, `\label{Eq:Gaussian}`): `skewIntervalPoly`, `intervalPoly`,
  `rectDiagram`, `intervalPoly_two_one`, `intervalPoly_rectDiagram`,
  `intervalPoly_rectDiagram_mul_prod`, `card_Icc_bot_rectDiagram`, `isEquivalent_card_rectDiagram`.
- Section 2 (pp. 2–5, lines 241–318, `\label{S:main_results}`, `\label{Rem:At_most_k}`):
  `PartitionsOfLen`, `PartitionsOfLenLe`, `genSeries`, `genSeriesPoly`, `squareFreeMonomial`,
  `polySquareFreeMonomial`, `embedVars`, `fullGenSeries`, `hasSum_fullGenSeries`.
- Section 3 (pp. 5–7, lines 360–363, 464–466): `skewIntervalPoly`, `PartitionsOfLenLast`,
  `genSeriesLast`, `genSeriesLastPoly`.

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators Polynomial PowerSeries MvPowerSeries.WithPiTopology

namespace Papers.arxiv_2107_09149

/-! ### 1. Young's Lattice Intervals & Rank Generating Polynomials -/

/-- Scoped locally finite order on `YoungDiagram` derived from finiteness of principal ideals. -/
noncomputable scoped instance instLocallyFiniteOrderYoungDiagram :
    LocallyFiniteOrder YoungDiagram :=
  LocallyFiniteOrder.ofFiniteIcc fun _ lam ↦ (YoungDiagram.finite_Iic lam).subset fun _ h ↦ h.2

/-- Scoped locally finite order bounded below on `YoungDiagram`. -/
noncomputable scoped instance instLocallyFiniteOrderBotYoungDiagram :
    LocallyFiniteOrderBot YoungDiagram :=
  LocallyFiniteOrder.toLocallyFiniteOrderBot

/-- Helper lemma rewriting `(YoungDiagram.ofRowLensFin f hf).rowLen i` at `i : ℕ` (`i < n`)
without requiring `Antitone` proof syntactic matching. -/
theorem rowLen_ofRowLensFin_nat {n : ℕ} {f : Fin n → ℕ} {hf : Antitone f} {i : ℕ} (hi : i < n) :
    (YoungDiagram.ofRowLensFin f hf).rowLen i = f ⟨i, hi⟩ :=
  YoungDiagram.rowLen_ofRowLensFin f hf ⟨i, hi⟩

/-- The empty Young diagram has `0` cells. -/
@[scoped simp, scoped grind =]
theorem card_bot_youngDiagram : (⊥ : YoungDiagram).card = 0 := by
  simp [YoungDiagram.card]

/-- In Young's lattice, `[⊥, lam]` coincides with the lower ideal `Iic lam`. -/
@[scoped simp, scoped grind =]
theorem Icc_bot_left (lam : YoungDiagram) :
    Finset.Icc (⊥ : YoungDiagram) lam = Finset.Iic lam := by ext ν; simp

/-- Skew rank generating polynomial $P_{\mu, \lambda}(y) = \sum_{\nu \in [\mu, \lambda]} y^{|\nu|}$
in `ℤ[X]`. -/
noncomputable def skewIntervalPoly (μ lam : YoungDiagram) : ℤ[X] :=
  ∑ ν ∈ Finset.Icc μ lam, Polynomial.X ^ ν.card

theorem skewIntervalPoly_def (μ lam : YoungDiagram) :
    skewIntervalPoly μ lam = ∑ ν ∈ Finset.Icc μ lam, Polynomial.X ^ ν.card := rfl

/-- Rank generating polynomial $P_\lambda(y) = \sum_{\nu \in [\emptyset, \lambda]} y^{|\nu|}$
in `ℤ[X]`. -/
noncomputable def intervalPoly (lam : YoungDiagram) : ℤ[X] := skewIntervalPoly ⊥ lam

theorem intervalPoly_def (lam : YoungDiagram) : intervalPoly lam = skewIntervalPoly ⊥ lam := rfl

theorem intervalPoly_eq_sum (lam : YoungDiagram) :
    intervalPoly lam = ∑ ν ∈ Finset.Icc (⊥ : YoungDiagram) lam, Polynomial.X ^ ν.card := rfl

@[simp, grind =]
theorem skewIntervalPoly_bot_left (lam : YoungDiagram) :
    skewIntervalPoly ⊥ lam = intervalPoly lam := rfl

@[simp, grind =]
theorem skewIntervalPoly_self (lam : YoungDiagram) :
    skewIntervalPoly lam lam = Polynomial.X ^ lam.card := by simp [skewIntervalPoly_def]

@[simp]
theorem skewIntervalPoly_eq_zero_of_not_le {μ lam : YoungDiagram} (h : ¬ μ ≤ lam) :
    skewIntervalPoly μ lam = 0 := by
  rw [skewIntervalPoly_def, Finset.Icc_eq_empty h, Finset.sum_empty]

@[simp, grind =]
theorem intervalPoly_bot : intervalPoly ⊥ = 1 := by
  rw [intervalPoly_eq_sum]; simp

/-- Evaluation of `skewIntervalPoly μ lam` along `algebraMap ℤ R` at `y : R`. -/
@[grind =]
theorem eval₂_skewIntervalPoly {R : Type*} [CommRing R] (μ lam : YoungDiagram) (y : R) :
    (skewIntervalPoly μ lam).eval₂ (algebraMap ℤ R) y =
      ∑ ν ∈ Finset.Icc μ lam, y ^ ν.card := by
  rw [skewIntervalPoly_def, ← Polynomial.coe_eval₂RingHom, map_sum]; simp

/-- Evaluation of `intervalPoly lam` along `algebraMap ℤ R` at `y : R`. -/
@[grind =]
theorem eval₂_intervalPoly {R : Type*} [CommRing R] (lam : YoungDiagram) (y : R) :
    (intervalPoly lam).eval₂ (algebraMap ℤ R) y =
      ∑ ν ∈ Finset.Icc (⊥ : YoungDiagram) lam, y ^ ν.card := eval₂_skewIntervalPoly ⊥ lam y

@[simp]
theorem aeval_skewIntervalPoly {R : Type*} [CommRing R] (μ lam : YoungDiagram) (y : R) :
    Polynomial.aeval y (skewIntervalPoly μ lam) = ∑ ν ∈ Finset.Icc μ lam, y ^ ν.card := by
  rw [Polynomial.aeval_def, eval₂_skewIntervalPoly]

@[simp]
theorem aeval_intervalPoly {R : Type*} [CommRing R] (lam : YoungDiagram) (y : R) :
    Polynomial.aeval y (intervalPoly lam) = ∑ ν ∈ Finset.Icc (⊥ : YoungDiagram) lam, y ^ ν.card :=
  aeval_skewIntervalPoly ⊥ lam y

theorem eval_skewIntervalPoly (μ lam : YoungDiagram) (y : ℤ) :
    (skewIntervalPoly μ lam).eval y = ∑ ν ∈ Finset.Icc μ lam, y ^ ν.card := by
  simpa using eval₂_skewIntervalPoly μ lam y

theorem eval_intervalPoly (lam : YoungDiagram) (y : ℤ) :
    (intervalPoly lam).eval y = ∑ ν ∈ Finset.Icc (⊥ : YoungDiagram) lam, y ^ ν.card :=
  eval_skewIntervalPoly ⊥ lam y

theorem eval_map_skewIntervalPoly {R : Type*} [CommRing R] (μ lam : YoungDiagram) (y : R) :
    ((skewIntervalPoly μ lam).map (algebraMap ℤ R)).eval y =
      ∑ ν ∈ Finset.Icc μ lam, y ^ ν.card := by rw [Polynomial.eval_map, eval₂_skewIntervalPoly]

theorem eval_map_intervalPoly {R : Type*} [CommRing R] (lam : YoungDiagram) (y : R) :
    ((intervalPoly lam).map (algebraMap ℤ R)).eval y =
      ∑ ν ∈ Finset.Icc (⊥ : YoungDiagram) lam, y ^ ν.card := eval_map_skewIntervalPoly ⊥ lam y

theorem coeff_skewIntervalPoly (μ lam : YoungDiagram) (d : ℕ) :
    (skewIntervalPoly μ lam).coeff d =
      (((Finset.Icc μ lam).filter fun ν ↦ ν.card = d).card : ℤ) := by
  simp [skewIntervalPoly_def, Polynomial.coeff_X_pow, eq_comm]

theorem coeff_intervalPoly (lam : YoungDiagram) (d : ℕ) :
    (intervalPoly lam).coeff d =
      (((Finset.Icc (⊥ : YoungDiagram) lam).filter fun ν ↦ ν.card = d).card : ℤ) :=
  coeff_skewIntervalPoly ⊥ lam d

@[simp, grind =]
theorem eval_intervalPoly_one (lam : YoungDiagram) :
    (intervalPoly lam).eval 1 = ((Finset.Icc (⊥ : YoungDiagram) lam).card : ℤ) := by
  simp [eval_intervalPoly]

theorem aeval_intervalPoly_one {R : Type*} [CommRing R] (lam : YoungDiagram) :
    Polynomial.aeval (1 : R) (intervalPoly lam) = ((Finset.Icc (⊥ : YoungDiagram) lam).card : R) :=
  by simp [aeval_intervalPoly]

@[simp, grind =]
theorem eval_intervalPoly_zero (lam : YoungDiagram) : (intervalPoly lam).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_intervalPoly]
  have hf : ((Finset.Icc (⊥ : YoungDiagram) lam).filter fun ν ↦ ν.card = 0) = {⊥} := by
    ext ν; simp only [Finset.mem_filter, Finset.mem_Icc, bot_le, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨_, hc⟩ ↦ YoungDiagram.ext (Finset.card_eq_zero.mp hc), fun h ↦ by subst h; simp⟩
  rw [hf, Finset.card_singleton, Nat.cast_one]

@[simp]
theorem coeff_intervalPoly_zero (lam : YoungDiagram) : (intervalPoly lam).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_intervalPoly_zero]

theorem natDegree_intervalPoly_le (lam : YoungDiagram) :
    (intervalPoly lam).natDegree ≤ lam.card := by
  rw [intervalPoly_eq_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun ν hν ↦ ?_
  rw [Polynomial.natDegree_X_pow]; exact Finset.card_le_card (Finset.mem_Icc.mp hν).2

/-! #### Rectangular Diagrams `(n^k)` and the `(2, 1)` Example -/

/-- The rectangular Young diagram `(n^k)` having `k` rows of length `n`. -/
def rectDiagram (k n : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun _ : Fin k ↦ n) antitone_const

theorem rectDiagram_def (k n : ℕ) :
    rectDiagram k n = YoungDiagram.ofRowLensFin (fun _ : Fin k ↦ n) antitone_const := rfl

@[simp, grind =]
theorem rowLen_rectDiagram (k n i : ℕ) :
    (rectDiagram k n).rowLen i = if i < k then n else 0 := by
  rw [rectDiagram_def]; split_ifs with hi
  · exact rowLen_ofRowLensFin_nat hi
  · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)

@[simp, grind =]
theorem colLen_zero_rectDiagram (k n : ℕ) :
    (rectDiagram k n).colLen 0 = if n = 0 then 0 else k := by
  rw [rectDiagram_def, YoungDiagram.colLen_ofRowLensFin]
  split_ifs with hn
  · subst hn; simp
  · simp [Nat.pos_of_ne_zero hn]

@[simp, grind =]
theorem card_rectDiagram (k n : ℕ) : (rectDiagram k n).card = k * n := by simp [rectDiagram_def]

@[simp, grind =]
theorem rectDiagram_zero_left (n : ℕ) : rectDiagram 0 n = ⊥ :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by simp)

@[simp, grind =]
theorem rectDiagram_zero_right (k : ℕ) : rectDiagram k 0 = ⊥ :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by simp)

@[simp, grind =]
theorem le_rectDiagram_iff {k n : ℕ} {μ : YoungDiagram} :
    μ ≤ rectDiagram k n ↔ μ.FitsInBox k n := by
  rw [YoungDiagram.le_iff_forall_rowLen_le, YoungDiagram.fitsInBox_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hcol, hrow⟩ i ↦ ?_⟩
  · by_contra hcol
    have hrow : 0 < μ.rowLen k := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_le hcol))
    have hle := h k; rw [rowLen_rectDiagram, ite_eq_right (Nat.lt_irrefl k)] at hle; omega
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 := h 0; rw [rowLen_rectDiagram, ite_eq_right (Nat.lt_irrefl 0)] at h0; omega
    · have h0 := h 0; rwa [rowLen_rectDiagram, ite_eq_left hk] at h0
  · rw [rowLen_rectDiagram]; split_ifs with hi
    · exact (μ.rowLen_anti 0 i (Nat.zero_le i)).trans hrow
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol.trans (Nat.not_lt.mp hi))]

/-- Equivalence between `[⊥, rectDiagram k n]` and `YoungDiagram.BoxDiagram k n`. -/
def iccBotRectEquivBoxDiagram (k n : ℕ) :
    {μ : YoungDiagram // μ ∈ Finset.Icc (⊥ : YoungDiagram) (rectDiagram k n)} ≃
      YoungDiagram.BoxDiagram k n :=
  ⟨fun μ ↦ ⟨μ.1, le_rectDiagram_iff.mp (Finset.mem_Icc.mp μ.2).2⟩,
   fun ν ↦ ⟨ν.1, Finset.mem_Icc.mpr ⟨bot_le, le_rectDiagram_iff.mpr ν.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem antitone_two {a b : ℕ} (h : b ≤ a) : Antitone ![a, b] :=
  Fin.antitone_iff_succ_le.mpr fun i ↦ by fin_cases i; exact h

/-- Rank generating polynomial of `(2, 1)`: $P_{(2, 1)}(y) = 1 + y + 2 y^2 + y^3$. -/
theorem intervalPoly_two_one :
    intervalPoly (YoungDiagram.ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))) =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  set hf21 : Antitone (![2, 1] : Fin 2 → ℕ) := Fin.antitone_iff_succ_le.mpr (by decide)
  set lam := YoungDiagram.ofRowLensFin ![2, 1] hf21
  have hlam0 : lam.rowLen 0 = 2 := by
    dsimp only [lam]; rw [rowLen_ofRowLensFin_nat (n := 2) (i := 0) (by decide)]; rfl
  have hlam1 : lam.rowLen 1 = 1 := by
    dsimp only [lam]; rw [rowLen_ofRowLensFin_nat (n := 2) (i := 1) (by decide)]; rfl
  let mk2 : ℕ × ℕ → YoungDiagram := fun p ↦
    if hp : p.2 ≤ p.1 then YoungDiagram.ofRowLensFin ![p.1, p.2] (antitone_two hp) else ⊥
  let S : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (2, 0), (1, 1), (2, 1)}
  have hbij : ∑ ν ∈ Finset.Icc (⊥ : YoungDiagram) lam, (Polynomial.X : ℤ[X]) ^ ν.card =
      ∑ p ∈ S, (Polynomial.X : ℤ[X]) ^ (p.1 + p.2) := by
    refine Finset.sum_nbij' (fun ν ↦ (ν.rowLen 0, ν.rowLen 1)) mk2
      (fun ν hν ↦ ?_) (fun p hp ↦ ?_) (fun ν hν ↦ ?_) (fun p hp ↦ ?_) (fun ν hν ↦ ?_)
    · have hle := (Finset.mem_Icc.mp hν).2
      have h0 : ν.rowLen 0 ≤ 2 := hlam0 ▸ YoungDiagram.rowLen_le_of_le hle 0
      have h1 : ν.rowLen 1 ≤ 1 := le_trans (YoungDiagram.rowLen_le_of_le hle 1) hlam1.le
      have ha : ν.rowLen 1 ≤ ν.rowLen 0 := ν.rowLen_anti 0 1 (by decide)
      simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    · have hp' : p.2 ≤ p.1 ∧ p.1 ≤ 2 ∧ p.2 ≤ 1 := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
      dsimp only [mk2]; rw [dite_eq_left hp'.1, Finset.mem_Icc]
      refine ⟨bot_le, YoungDiagram.le_iff_forall_rowLen_le.mpr fun i ↦ ?_⟩
      rcases i with _ | _ | i
      · rw [rowLen_ofRowLensFin_nat (n := 2) (i := 0) (by decide), hlam0]; exact hp'.2.1
      · rw [rowLen_ofRowLensFin_nat (n := 2) (i := 1) (by decide), hlam1]; exact hp'.2.2
      · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]; exact Nat.zero_le _
    · have hcol : ν.colLen 0 ≤ 2 :=
        (YoungDiagram.colLen_le_of_le (Finset.mem_Icc.mp hν).2 0).trans
          (YoungDiagram.colLen_zero_ofRowLensFin_le _ _)
      dsimp only [mk2]; rw [dite_eq_left (ν.rowLen_anti 0 1 (by decide))]
      refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
      rcases i with _ | _ | i
      · exact rowLen_ofRowLensFin_nat (n := 2) (i := 0) (by decide)
      · exact rowLen_ofRowLensFin_nat (n := 2) (i := 1) (by decide)
      · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega),
          YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol.trans (by omega))]
    · have hp' : p.2 ≤ p.1 := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
      dsimp only [mk2]; rw [dite_eq_left hp']
      exact Prod.ext (rowLen_ofRowLensFin_nat (n := 2) (i := 0) (by decide))
        (rowLen_ofRowLensFin_nat (n := 2) (i := 1) (by decide))
    · have hcol : ν.colLen 0 ≤ 2 :=
        (YoungDiagram.colLen_le_of_le (Finset.mem_Icc.mp hν).2 0).trans
          (YoungDiagram.colLen_zero_ofRowLensFin_le _ _)
      rw [YoungDiagram.card_eq_sum_range_rowLen ν hcol]; simp [Finset.sum_range_succ]
  rw [intervalPoly_eq_sum, hbij]
  simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true, or_self,
    not_false_eq_true, Finset.sum_insert, Nat.reduceEqDiff, and_false, Finset.sum_singleton]
  ring

/-- **Gaussian polynomial formula for rectangular intervals**:
$P_{(n^k)}(y) = \binom{n + k}{k}_y$. -/
theorem intervalPoly_rectDiagram (k n : ℕ) :
    intervalPoly (rectDiagram k n) = QAnalogue.polyQBinom ℤ (n + k) k := by
  rw [intervalPoly_eq_sum, QAnalogue.polyQBinom_def,
    ← YoungDiagram.BoxDiagram.sum_pow_card_eq_qBinom (Polynomial.X : ℤ[X]) k n,
    ← Finset.sum_attach (Finset.Icc (⊥ : YoungDiagram) (rectDiagram k n))]
  exact Fintype.sum_equiv (iccBotRectEquivBoxDiagram k n)
    (fun μ ↦ (Polynomial.X : ℤ[X]) ^ μ.1.card)
    (fun ν ↦ (Polynomial.X : ℤ[X]) ^ ν.1.card) (fun _ ↦ rfl)

theorem eval_map_intervalPoly_rectDiagram {R : Type*} [CommRing R] (k n : ℕ) (y : R) :
    ((intervalPoly (rectDiagram k n)).map (algebraMap ℤ R)).eval y =
      QAnalogue.qBinom y (n + k) k := by
  rw [intervalPoly_rectDiagram, QAnalogue.map_polyQBinom, QAnalogue.eval_polyQBinom]

/-- Denominator-cleared product identity:
$P_{(n^k)}(y) \prod_{j=1}^k (1 - y^j) = \prod_{j=1}^k (1 - y^{n + j})$ in `ℤ[X]`. -/
theorem intervalPoly_rectDiagram_mul_prod (k n : ℕ) :
    intervalPoly (rectDiagram k n) * ∏ j ∈ Finset.Icc 1 k, (1 - (Polynomial.X : ℤ[X]) ^ j) =
      ∏ j ∈ Finset.Icc 1 k, (1 - (Polynomial.X : ℤ[X]) ^ (n + j)) := by
  rw [intervalPoly_rectDiagram, QAnalogue.polyQBinom_def]
  set X : ℤ[X] := Polynomial.X
  have hfn_ne : QAnalogue.qFactorial X n ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (Polynomial.eval 1) h0
    have hev : (QAnalogue.qFactorial X n).eval 1 = (n.factorial : ℤ) := by
      simpa [QAnalogue.polyQFactorial_def, X] using QAnalogue.eval_polyQFactorial (1 : ℤ) n
    rw [hev, Polynomial.eval_zero] at h1
    exact Nat.factorial_ne_zero n (Int.ofNat_eq_zero.mp h1)
  apply mul_right_cancel₀ hfn_ne
  have hprod_all : ∀ m : ℕ, ∏ j ∈ Finset.Icc 1 m, (1 - X ^ j) =
      (1 - X) ^ m * QAnalogue.qFactorial X m := fun m ↦ by
    rw [QAnalogue.qFactorial_eq_prod_Icc,
      Finset.prod_congr rfl fun j _ ↦ (QAnalogue.one_sub_mul_qInt X j).symm,
      Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  have hqb := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial X
    (n := n + k) (k := k) (Nat.le_add_left k n)
  rw [Nat.add_sub_cancel] at hqb
  rw [show QAnalogue.qBinom X (n + k) k * (∏ j ∈ Finset.Icc 1 k, (1 - X ^ j)) *
        QAnalogue.qFactorial X n = (1 - X) ^ k * QAnalogue.qFactorial X (n + k) by
      rw [hprod_all k, ← hqb]; ring]
  have hpow_ne : (1 - X) ^ n ≠ 0 := pow_ne_zero n fun h0 ↦ by
    have h1 := congrArg (Polynomial.eval 0) h0
    simp only [X, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_zero,
      Polynomial.eval_zero, one_ne_zero] at h1
  apply mul_left_cancel₀ hpow_ne
  rw [show (1 - X) ^ n * ((1 - X) ^ k * QAnalogue.qFactorial X (n + k)) =
      ∏ j ∈ Finset.Icc 1 (n + k), (1 - X ^ j) by rw [hprod_all (n + k), pow_add, mul_assoc],
    show (1 - X) ^ n * ((∏ j ∈ Finset.Icc 1 k, (1 - X ^ (n + j))) * QAnalogue.qFactorial X n) =
      (∏ j ∈ Finset.Icc 1 n, (1 - X ^ j)) * ∏ j ∈ Finset.Icc 1 k, (1 - X ^ (n + j)) by
      rw [hprod_all n]; ring]
  clear hqb
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 by omega,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ (n + k) + 1), ih,
      Finset.prod_Icc_succ_top (Nat.succ_pos k), mul_assoc, show n + k + 1 = n + (k + 1) by omega]

theorem eval_intervalPoly_rectDiagram_one (k n : ℕ) :
    (intervalPoly (rectDiagram k n)).eval 1 = (Nat.choose (n + k) k : ℤ) := by
  rw [intervalPoly_rectDiagram, QAnalogue.polyQBinom_eval_one]

/-- Cardinality of `[⊥, rectDiagram k n]` equals `Nat.choose (n + k) k`. -/
@[grind =]
theorem card_Icc_bot_rectDiagram (k n : ℕ) :
    (Finset.Icc (⊥ : YoungDiagram) (rectDiagram k n)).card = Nat.choose (n + k) k :=
  Int.ofNat_inj.mp (eval_intervalPoly_one _ ▸ eval_intervalPoly_rectDiagram_one k n)

@[simp, grind =]
theorem card_Iic_rectDiagram (k n : ℕ) :
    (Finset.Iic (rectDiagram k n)).card = Nat.choose (n + k) k := by
  rw [← Icc_bot_left, card_Icc_bot_rectDiagram]

/-- **Asymptotic cardinality of rectangular lower order ideals**:
`# [⊥, (n^k)] ~ n^k / k!` as `n → ∞` for every fixed `k : ℕ`. -/
theorem isEquivalent_card_rectDiagram (k : ℕ) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ ((Finset.Icc (⊥ : YoungDiagram) (rectDiagram k n)).card : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ k / (k.factorial : ℝ)) := by
  simp_rw [card_Icc_bot_rectDiagram]
  have hprod : Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ ∏ i ∈ Finset.range k, ((n : ℝ) + ((k - i : ℕ) : ℝ)))
      (fun n : ℕ ↦ ∏ _i ∈ Finset.range k, (n : ℝ)) := by
    refine Asymptotics.IsEquivalent.finsetProd fun i _ ↦ ?_
    rw [Asymptotics.isEquivalent_iff_tendsto_one]
    · have ht : Filter.Tendsto (fun n : ℕ ↦ 1 + ((k - i : ℕ) : ℝ) / (n : ℝ))
          Filter.atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at ht
      refine ht.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [Pi.div_apply]; field_simp
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact Nat.cast_ne_zero.mpr (by omega)
  have hdiv := hprod.div (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ (k.factorial : ℝ)))
  refine hdiv.congr_left ?_ |>.congr_right (by filter_upwards with n; simp [Finset.prod_const])
  filter_upwards [Filter.eventually_ge_atTop 0] with n _
  dsimp only [Pi.div_apply]
  have hdesc : ((n + k).choose k : ℝ) * (k.factorial : ℝ) = ((n + k).descFactorial k : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (n + k) k).symm |>
      Eq.trans (mul_comm _ _)
  have hfac0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [div_eq_iff hfac0, eq_comm, hdesc, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hik : i < k := Finset.mem_range.mp hi
  rw [show n + k - i = n + (k - i) by omega, Nat.cast_add]

/-! ### 2. Partition Families & Multivariate / Infinite-Variable Generating Series -/

/-- The set $\Lambda(k)$ of Young diagrams of length (`colLen 0`) exactly `k`. -/
def PartitionsOfLen (k : ℕ) : Set YoungDiagram := {lam | lam.colLen 0 = k}

theorem partitionsOfLen_def (k : ℕ) : PartitionsOfLen k = {lam | lam.colLen 0 = k} := rfl

@[simp, grind =]
theorem mem_partitionsOfLen_iff {k : ℕ} {lam : YoungDiagram} :
    lam ∈ PartitionsOfLen k ↔ lam.colLen 0 = k := Iff.rfl

@[simp]
theorem partitionsOfLen_zero : PartitionsOfLen 0 = {⊥} := by
  ext lam; simp only [mem_partitionsOfLen_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ YoungDiagram.rowLen_injective (funext fun i ↦ ?_), fun h ↦ by simp [h]⟩
  simpa using YoungDiagram.rowLen_eq_zero_of_colLen_le (h.trans_le (Nat.zero_le i))

theorem mem_partitionsOfLen_iff_rowLen {k : ℕ} {lam : YoungDiagram} :
    lam ∈ PartitionsOfLen k ↔
      (∀ i < k, 1 ≤ lam.rowLen i) ∧ ∀ i, k ≤ i → lam.rowLen i = 0 := by
  rw [mem_partitionsOfLen_iff]
  refine ⟨fun hk ↦ ?_, fun ⟨hpos, hzero⟩ ↦ le_antisymm ?_ ?_⟩
  · subst hk
    exact ⟨fun i hi ↦ YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi),
      fun _ hi ↦ YoungDiagram.rowLen_eq_zero_of_colLen_le hi⟩
  · by_contra hgt
    have := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_le hgt))
    have := hzero k le_rfl; omega
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Nat.zero_le _
    · have := YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (hpos (k - 1) (by omega))); omega

/-- The set $\Lambda(k, m)$ of Young diagrams of length `k` with `k`-th part `rowLen (k-1) = m`. -/
def PartitionsOfLenLast (k m : ℕ) : Set YoungDiagram :=
  {lam | lam.colLen 0 = k ∧ lam.rowLen (k - 1) = m}

theorem partitionsOfLenLast_def (k m : ℕ) :
    PartitionsOfLenLast k m = {lam | lam.colLen 0 = k ∧ lam.rowLen (k - 1) = m} := rfl

@[simp, grind =]
theorem mem_partitionsOfLenLast_iff {k m : ℕ} {lam : YoungDiagram} :
    lam ∈ PartitionsOfLenLast k m ↔ lam.colLen 0 = k ∧ lam.rowLen (k - 1) = m := Iff.rfl

instance instDecidableMemPartitionsOfLenLast (k m : ℕ) (lam : YoungDiagram) :
    Decidable (lam ∈ PartitionsOfLenLast k m) :=
  inferInstanceAs (Decidable (lam.colLen 0 = k ∧ lam.rowLen (k - 1) = m))

@[simp]
theorem partitionsOfLenLast_zero_right_of_pos {k : ℕ} (hk : 1 ≤ k) :
    PartitionsOfLenLast k 0 = ∅ := by
  ext lam; simp only [mem_partitionsOfLenLast_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hlen, hlast⟩; have := (mem_partitionsOfLen_iff_rowLen.mp hlen).1 (k - 1) (by omega); omega

theorem partitionsOfLen_eq_biUnion_last {k : ℕ} (hk : 1 ≤ k) :
    PartitionsOfLen k = ⋃ m ≥ 1, PartitionsOfLenLast k m := by
  ext lam; simp only [mem_partitionsOfLen_iff, Set.mem_iUnion, mem_partitionsOfLenLast_iff]
  exact ⟨fun hlen ↦ ⟨lam.rowLen (k - 1),
      (mem_partitionsOfLen_iff_rowLen.mp hlen).1 (k - 1) (by omega), hlen, rfl⟩,
    fun ⟨_, _, hlen, _⟩ ↦ hlen⟩

/-- The set $\Lambda(\le k)$ of Young diagrams of length at most `k`. -/
def PartitionsOfLenLe (k : ℕ) : Set YoungDiagram := {lam | lam.colLen 0 ≤ k}

theorem partitionsOfLenLe_def (k : ℕ) : PartitionsOfLenLe k = {lam | lam.colLen 0 ≤ k} := rfl

@[simp, grind =]
theorem mem_partitionsOfLenLe_iff {k : ℕ} {lam : YoungDiagram} :
    lam ∈ PartitionsOfLenLe k ↔ lam.colLen 0 ≤ k := Iff.rfl

theorem partitionsOfLenLe_eq_biUnion (k : ℕ) :
    PartitionsOfLenLe k = ⋃ j ≤ k, PartitionsOfLen j := by
  ext lam; simp only [mem_partitionsOfLenLe_iff, Set.mem_iUnion, mem_partitionsOfLen_iff]
  exact ⟨fun h ↦ ⟨lam.colLen 0, h, rfl⟩, fun ⟨_, hj, h⟩ ↦ h ▸ hj⟩

/-! #### Square-Free Monomials, Embeddings & Multivariate Generating Series -/

/-- Square-free monomial $p_r = x_1 \cdots x_r$ in `MvPolynomial (Fin (k + 1)) R`. -/
noncomputable def polySquareFreeMonomial (R : Type*) [CommRing R] (k r : ℕ) :
    MvPolynomial (Fin (k + 1)) R :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < r), MvPolynomial.X (Fin.castSucc i)

theorem polySquareFreeMonomial_def (R : Type*) [CommRing R] (k r : ℕ) :
    polySquareFreeMonomial R k r =
      ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < r), MvPolynomial.X (Fin.castSucc i) := rfl

@[simp, grind =]
theorem polySquareFreeMonomial_zero (R : Type*) [CommRing R] (k : ℕ) :
    polySquareFreeMonomial R k 0 = 1 := by simp [polySquareFreeMonomial_def]

/-- Square-free monomial $p_r = x_1 \cdots x_r$ in `MvPowerSeries (Fin (k + 1)) R`. -/
noncomputable def squareFreeMonomial (R : Type*) [CommRing R] (k r : ℕ) :
    MvPowerSeries (Fin (k + 1)) R :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < r), MvPowerSeries.X (Fin.castSucc i)

theorem squareFreeMonomial_def (R : Type*) [CommRing R] (k r : ℕ) :
    squareFreeMonomial R k r =
      ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < r), MvPowerSeries.X (Fin.castSucc i) := rfl

@[simp, grind =]
theorem coe_polySquareFreeMonomial (R : Type*) [CommRing R] (k r : ℕ) :
    ((polySquareFreeMonomial R k r : MvPolynomial (Fin (k + 1)) R) :
      MvPowerSeries (Fin (k + 1)) R) = squareFreeMonomial R k r := by
  change (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin (k + 1)) (R := R))
    (polySquareFreeMonomial R k r) = squareFreeMonomial R k r
  rw [polySquareFreeMonomial_def, map_prod, squareFreeMonomial_def]
  simp

@[simp, grind =]
theorem squareFreeMonomial_zero (R : Type*) [CommRing R] (k : ℕ) :
    squareFreeMonomial R k 0 = 1 := by simp [squareFreeMonomial_def]

@[simp]
theorem constantCoeff_squareFreeMonomial_of_pos (R : Type*) [CommRing R] {k r : ℕ}
    (hk : 1 ≤ k) (hr : 1 ≤ r) :
    MvPowerSeries.constantCoeff (squareFreeMonomial R k r) = 0 := by
  rw [squareFreeMonomial_def, map_prod]
  refine Finset.prod_eq_zero (i := ⟨0, hk⟩) ?_ (by simp)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hr

/-- Natural embedding of `(x_1, ..., x_i, y)` into `(x_1, ..., x_k, y)` for `i ≤ k`. -/
def embedVars {i k : ℕ} (hik : i ≤ k) : Fin (i + 1) ↪ Fin (k + 1) where
  toFun s := Fin.lastCases (Fin.last k) (fun j ↦ Fin.castSucc (Fin.castLE hik j)) s
  inj' s₁ s₂ h := by
    cases s₁ using Fin.lastCases with
    | last =>
      cases s₂ using Fin.lastCases with
      | last => rfl
      | cast _ =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact absurd h.symm (Fin.castSucc_lt_last _).ne
    | cast _ =>
      cases s₂ using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact absurd h (Fin.castSucc_lt_last _).ne
      | cast _ =>
        simp only [Fin.lastCases_castSucc] at h
        exact congrArg Fin.castSucc
          (Fin.ext (by simpa using congrArg Fin.val (Fin.castSucc_inj.mp h)))

@[simp, grind =]
theorem embedVars_castSucc {i k : ℕ} (hik : i ≤ k) (j : Fin i) :
    embedVars hik (Fin.castSucc j) = Fin.castSucc (Fin.castLE hik j) := by
  simp [embedVars]

@[simp, grind =]
theorem embedVars_last {i k : ℕ} (hik : i ≤ k) :
    embedVars hik (Fin.last i) = Fin.last k := by
  simp [embedVars]

@[simp]
theorem embedVars_rfl (k : ℕ) : (embedVars (le_rfl : k ≤ k) : Fin (k + 1) → Fin (k + 1)) = id := by
  funext s; cases s using Fin.lastCases <;> simp

@[simp]
theorem embedVars_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (embedVars hjk : Fin (j + 1) → Fin (k + 1)) ∘ (embedVars hij : Fin (i + 1) → Fin (j + 1)) =
      embedVars (hij.trans hjk) := by
  funext s; cases s using Fin.lastCases with
  | last => simp
  | cast r =>
    rw [Function.comp_apply, embedVars_castSucc, embedVars_castSucc, embedVars_castSucc]
    rfl

/-- Multi-index in `Fin k →₀ ℕ` encoding $x_1^{\lambda_1} \cdots x_k^{\lambda_k}$. -/
noncomputable def partExp (k : ℕ) (lam : YoungDiagram) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin k ↦ lam.rowLen i

@[simp, grind =]
theorem partExp_apply (k : ℕ) (lam : YoungDiagram) (i : Fin k) :
    partExp k lam i = lam.rowLen i := rfl

/-- Multi-index in `Fin (k + 1) →₀ ℕ` encoding $x_1^{\lambda_1} \cdots x_k^{\lambda_k} y^d$. -/
noncomputable def monomialExp (k : ℕ) (lam : YoungDiagram) (d : ℕ) : Fin (k + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm <| Fin.lastCases d (fun i : Fin k ↦ lam.rowLen i)

@[simp, grind =]
theorem monomialExp_castSucc (k : ℕ) (lam : YoungDiagram) (d : ℕ) (i : Fin k) :
    monomialExp k lam d (Fin.castSucc i) = lam.rowLen i := by
  simp [monomialExp]

@[simp, grind =]
theorem monomialExp_last (k : ℕ) (lam : YoungDiagram) (d : ℕ) :
    monomialExp k lam d (Fin.last k) = d := by
  simp [monomialExp]

theorem colLen_zero_ofRowLensFin_of_pos {k : ℕ} {f : Fin k → ℕ} (hf : Antitone f)
    (hpos : ∀ i : Fin k, 1 ≤ f i) :
    (YoungDiagram.ofRowLensFin f hf).colLen 0 = k := by
  rw [YoungDiagram.colLen_ofRowLensFin]
  have hfilt : (Finset.univ.filter fun i : Fin k ↦ 0 < f i) = Finset.univ := by
    ext i; simp [Nat.lt_of_lt_of_le Nat.zero_lt_one (hpos i)]
  simp [hfilt]

/-- Polynomial-coefficient multivariate generating series
$Q_k \in R[y]\llbracket x_1, \dots, x_k \rrbracket$. -/
noncomputable def genSeriesPoly (R : Type*) [CommRing R] (k : ℕ) : MvPowerSeries (Fin k) R[X] :=
  fun a ↦
    if h : Antitone (fun i : Fin k ↦ a i) ∧ ∀ i : Fin k, 1 ≤ a i then
      (intervalPoly (YoungDiagram.ofRowLensFin (fun i ↦ a i) h.1)).map (algebraMap ℤ R)
    else 0

theorem coeff_genSeriesPoly (R : Type*) [CommRing R] (k : ℕ) (a : Fin k →₀ ℕ) :
    MvPowerSeries.coeff a (genSeriesPoly R k) =
      if h : Antitone (fun i : Fin k ↦ a i) ∧ ∀ i : Fin k, 1 ≤ a i then
        (intervalPoly (YoungDiagram.ofRowLensFin (fun i ↦ a i) h.1)).map (algebraMap ℤ R)
      else 0 := rfl

@[simp, grind =]
theorem coeff_genSeriesPoly_partExp (R : Type*) [CommRing R] {k : ℕ} {lam : YoungDiagram}
    (hlam : lam ∈ PartitionsOfLen k) :
    MvPowerSeries.coeff (partExp k lam) (genSeriesPoly R k) =
      (intervalPoly lam).map (algebraMap ℤ R) := by
  have hv : Antitone (fun i : Fin k ↦ partExp k lam i) ∧ ∀ i : Fin k, 1 ≤ partExp k lam i :=
    ⟨fun ⦃i j⦄ hij ↦ lam.rowLen_anti i j hij,
      fun i ↦ (mem_partitionsOfLen_iff_rowLen.mp hlam).1 i i.isLt⟩
  rw [coeff_genSeriesPoly, dite_eq_left hv]
  congr 2; exact YoungDiagram.ofRowLensFin_rowLen lam (le_of_eq hlam)

/-- Multivariate generating series
$Q_k(x_1, \dots, x_k, y) = \sum_{\lambda \in \Lambda(k)} P_\lambda(y) \mathbf{x}^\lambda$
in `MvPowerSeries (Fin (k + 1)) R`. -/
noncomputable def genSeries (R : Type*) [CommRing R] (k : ℕ) : MvPowerSeries (Fin (k + 1)) R :=
  fun e ↦
    (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ e (Fin.castSucc i))
      (genSeriesPoly R k)).coeff (e (Fin.last k))

theorem coeff_genSeries (R : Type*) [CommRing R] (k : ℕ) (e : Fin (k + 1) →₀ ℕ) :
    MvPowerSeries.coeff e (genSeries R k) =
      let a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ e (Fin.castSucc i)
      if h : Antitone (fun i : Fin k ↦ a i) ∧ ∀ i : Fin k, 1 ≤ a i then
        algebraMap ℤ R
          ((intervalPoly (YoungDiagram.ofRowLensFin (fun i ↦ a i) h.1)).coeff (e (Fin.last k)))
      else 0 := by
  change (MvPowerSeries.coeff _ (genSeriesPoly R k)).coeff (e (Fin.last k)) = _
  rw [coeff_genSeriesPoly]; dsimp only; split_ifs <;> simp [Polynomial.coeff_map]

@[simp, grind =]
theorem coeff_genSeries_monomialExp (R : Type*) [CommRing R] {k : ℕ} {lam : YoungDiagram}
    (hlam : lam ∈ PartitionsOfLen k) (d : ℕ) :
    MvPowerSeries.coeff (monomialExp k lam d) (genSeries R k) =
      algebraMap ℤ R ((intervalPoly lam).coeff d) := by
  change (MvPowerSeries.coeff _ (genSeriesPoly R k)).coeff _ = _
  have ha : (Finsupp.equivFunOnFinite.symm fun i : Fin k ↦
      monomialExp k lam d (Fin.castSucc i)) = partExp k lam := by ext i; simp
  rw [ha, monomialExp_last, coeff_genSeriesPoly_partExp R hlam, Polynomial.coeff_map]

@[simp, grind =]
theorem genSeries_zero (R : Type*) [CommRing R] : genSeries R 0 = 1 := by
  ext e; rw [coeff_genSeries]; dsimp only
  have hv : Antitone (fun i : Fin 0 ↦ (Finsupp.equivFunOnFinite.symm fun i ↦ e (Fin.castSucc i)) i)
      ∧ ∀ i : Fin 0, 1 ≤ (Finsupp.equivFunOnFinite.symm fun i ↦ e (Fin.castSucc i)) i :=
    ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  rw [dite_eq_left hv]
  have hbot : YoungDiagram.ofRowLensFin
      (fun i : Fin 0 ↦ (Finsupp.equivFunOnFinite.symm fun i ↦ e (Fin.castSucc i)) i) hv.1 = ⊥ :=
    YoungDiagram.rowLen_injective (funext fun i ↦ by simp)
  rw [hbot, intervalPoly_bot, MvPowerSeries.coeff_one]
  have he0 : e = 0 ↔ e (Fin.last 0) = 0 :=
    ⟨fun h ↦ by simp [h], fun h ↦ Finsupp.ext fun s ↦ by fin_cases s; exact h⟩
  by_cases hd : e (Fin.last 0) = 0
  · rw [hd, Polynomial.coeff_one, ite_eq_left rfl, map_one, ite_eq_left (he0.mpr hd)]
  · rw [Polynomial.coeff_one, ite_eq_right hd, map_zero, ite_eq_right (mt he0.mp hd)]

@[simp, grind =]
theorem genSeriesPoly_zero (R : Type*) [CommRing R] : genSeriesPoly R 0 = 1 := by
  ext a n; rw [Subsingleton.elim a 0, coeff_genSeriesPoly]
  have hv : Antitone (fun i : Fin 0 ↦ (0 : Fin 0 →₀ ℕ) i) ∧ ∀ i : Fin 0, 1 ≤ (0 : Fin 0 →₀ ℕ) i :=
    ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  rw [dite_eq_left hv, MvPowerSeries.coeff_one, ite_eq_left rfl]
  have hbot : YoungDiagram.ofRowLensFin (fun i : Fin 0 ↦ (0 : Fin 0 →₀ ℕ) i) hv.1 = ⊥ :=
    YoungDiagram.rowLen_injective (funext fun i ↦ by simp)
  rw [hbot, intervalPoly_bot, Polynomial.map_one]

@[simp]
theorem constantCoeff_genSeries_of_pos (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    MvPowerSeries.constantCoeff (genSeries R k) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_genSeries]; dsimp only
  rw [dite_eq_right]; rintro ⟨_, hpos⟩
  have h0 : 1 ≤ (Finsupp.equivFunOnFinite.symm fun i : Fin k ↦
      (0 : Fin (k + 1) →₀ ℕ) (Fin.castSucc i)) ⟨0, hk⟩ := hpos ⟨0, hk⟩
  simp at h0

@[simp]
theorem map_genSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) :
    MvPowerSeries.map f (genSeries R k) = genSeries S k := by
  ext e; rw [MvPowerSeries.coeff_map, coeff_genSeries, coeff_genSeries]
  dsimp only; split_ifs <;> simp

/-- Last-part refined polynomial-coefficient generating series $Q_{k, m}$. -/
noncomputable def genSeriesLastPoly (R : Type*) [CommRing R] (k m : ℕ) :
    MvPowerSeries (Fin k) R[X] :=
  fun a ↦
    if h : Antitone (fun i : Fin k ↦ a i) ∧ ∀ i : Fin k, 1 ≤ a i then
      let lam := YoungDiagram.ofRowLensFin (fun i ↦ a i) h.1
      if lam ∈ PartitionsOfLenLast k m then (intervalPoly lam).map (algebraMap ℤ R) else 0
    else 0

/-- Last-part refined generating series $Q_{k, m}$ summing over $\lambda \in \Lambda(k, m)$. -/
noncomputable def genSeriesLast (R : Type*) [CommRing R] (k m : ℕ) :
    MvPowerSeries (Fin (k + 1)) R :=
  fun e ↦
    (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ e (Fin.castSucc i))
      (genSeriesLastPoly R k m)).coeff (e (Fin.last k))

theorem coeff_genSeriesLast (R : Type*) [CommRing R] (k m : ℕ) (e : Fin (k + 1) →₀ ℕ) :
    MvPowerSeries.coeff e (genSeriesLast R k m) =
      let a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ e (Fin.castSucc i)
      if h : Antitone (fun i : Fin k ↦ a i) ∧ ∀ i : Fin k, 1 ≤ a i then
        let lam := YoungDiagram.ofRowLensFin (fun i ↦ a i) h.1
        if lam ∈ PartitionsOfLenLast k m then
          algebraMap ℤ R ((intervalPoly lam).coeff (e (Fin.last k)))
        else 0
      else 0 := by
  change (MvPowerSeries.coeff _ (genSeriesLastPoly R k m)).coeff (e (Fin.last k)) = _
  simp only [genSeriesLastPoly, MvPowerSeries.coeff_apply]
  split_ifs <;> simp [Polynomial.coeff_map]

@[simp, grind =]
theorem coeff_genSeriesLast_monomialExp (R : Type*) [CommRing R] {k m : ℕ} {lam : YoungDiagram}
    (hlam : lam ∈ PartitionsOfLen k) (d : ℕ) :
    MvPowerSeries.coeff (monomialExp k lam d) (genSeriesLast R k m) =
      if lam.rowLen (k - 1) = m then algebraMap ℤ R ((intervalPoly lam).coeff d) else 0 := by
  rw [coeff_genSeriesLast]
  have ha : (Finsupp.equivFunOnFinite.symm fun i : Fin k ↦
      monomialExp k lam d (Fin.castSucc i)) = partExp k lam := by ext i; simp
  have hv : Antitone (fun i : Fin k ↦ partExp k lam i) ∧ ∀ i : Fin k, 1 ≤ partExp k lam i :=
    ⟨fun ⦃i j⦄ hij ↦ lam.rowLen_anti i j hij,
      fun i ↦ (mem_partitionsOfLen_iff_rowLen.mp hlam).1 i i.isLt⟩
  dsimp only; rw [ha, monomialExp_last, dite_eq_left hv]
  have hrec := YoungDiagram.ofRowLensFin_rowLen lam (le_of_eq hlam)
  have hlen : lam.colLen 0 = k := hlam
  simp [hrec, hlen]

@[simp]
theorem genSeriesLast_zero_right_of_pos (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    genSeriesLast R k 0 = 0 := by
  ext e; rw [coeff_genSeriesLast]; dsimp only
  split_ifs with hv hm
  · exact False.elim (by rw [partitionsOfLenLast_zero_right_of_pos hk] at hm; exact hm)
  · rfl
  · rfl

@[simp]
theorem map_genSeriesLast {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k m : ℕ) :
    MvPowerSeries.map f (genSeriesLast R k m) = genSeriesLast S k m := by
  ext e; rw [MvPowerSeries.coeff_map, coeff_genSeriesLast, coeff_genSeriesLast]
  dsimp only; split_ifs <;> simp

/-- Coefficientwise decomposition $Q_k = \sum_{m \ge 1} Q_{k, m}$ for `1 ≤ k`. -/
theorem coeff_genSeries_eq_finsum_genSeriesLast (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (e : Fin (k + 1) →₀ ℕ) :
    MvPowerSeries.coeff e (genSeries R k) =
      ∑ᶠ m : ℕ, MvPowerSeries.coeff e (genSeriesLast R k (m + 1)) := by
  rw [coeff_genSeries]; dsimp only
  set a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ e (Fin.castSucc i)
  by_cases hv : Antitone (fun i : Fin k ↦ a i) ∧ ∀ i : Fin k, 1 ≤ a i
  · rw [dite_eq_left hv]
    set lam := YoungDiagram.ofRowLensFin (fun i ↦ a i) hv.1
    have hlen : lam.colLen 0 = k := colLen_zero_ofRowLensFin_of_pos hv.1 hv.2
    have hpos : 1 ≤ lam.rowLen (k - 1) :=
      (mem_partitionsOfLen_iff_rowLen.mp hlen).1 (k - 1) (by omega)
    rw [finsum_eq_single _ (lam.rowLen (k - 1) - 1)]
    · rw [coeff_genSeriesLast]; dsimp only
      have hm : lam ∈ PartitionsOfLenLast k (lam.rowLen (k - 1) - 1 + 1) := ⟨hlen, by omega⟩
      rw [dite_eq_left hv, ite_eq_left hm]
    · intro m hm; rw [coeff_genSeriesLast]; dsimp only
      rw [dite_eq_left hv, ite_eq_right]; rintro ⟨_, hlast⟩
      change lam.rowLen (k - 1) = m + 1 at hlast; omega
  · rw [dite_eq_right hv]; symm
    refine finsum_eq_zero_of_forall_eq_zero fun m ↦ ?_
    rw [coeff_genSeriesLast]; dsimp only; rw [dite_eq_right hv]

/-! #### Infinite-Variable Generating Series $Q = \sum_{k=0}^\infty Q_k$ -/

/-- Embedding of `Fin (k + 1)` into `Option ℕ` (`Fin.castSucc i ↦ some i`, `Fin.last k ↦ none`). -/
def embedVarsInf (k : ℕ) : Fin (k + 1) ↪ Option ℕ where
  toFun s := Fin.lastCases none (fun i ↦ some i.1) s
  inj' s₁ s₂ h := by
    cases s₁ using Fin.lastCases with
    | last => cases s₂ using Fin.lastCases <;> simp at h ⊢
    | cast _ =>
      cases s₂ using Fin.lastCases with
      | last => simp at h
      | cast _ =>
        simp only [Fin.lastCases_castSucc, Option.some.injEq] at h
        exact congrArg Fin.castSucc (Fin.ext h)

@[simp, grind =]
theorem embedVarsInf_castSucc (k : ℕ) (i : Fin k) :
    embedVarsInf k (Fin.castSucc i) = some i.1 := by
  change Fin.lastCases none (fun j : Fin k ↦ some j.1) (Fin.castSucc i) = some i.1
  exact Fin.lastCases_castSucc i

@[simp, grind =]
theorem embedVarsInf_last (k : ℕ) : embedVarsInf k (Fin.last k) = none := by
  change Fin.lastCases none (fun j : Fin k ↦ some j.1) (Fin.last k) = none
  exact Fin.lastCases_last

@[simp]
theorem embedVarsInf_comp_embedVars {i k : ℕ} (hik : i ≤ k) :
    (embedVarsInf k : Fin (k + 1) → Option ℕ) ∘ (embedVars hik : Fin (i + 1) → Fin (k + 1)) =
      embedVarsInf i := by
  funext s; cases s using Fin.lastCases with
  | last => simp
  | cast r => simp only [Function.comp_apply, embedVars_castSucc, embedVarsInf_castSucc,
      Fin.val_castLE]

/-- Infinite-variable generating series $Q = \sum_{k=0}^\infty Q_k$. -/
noncomputable def fullGenSeries (R : Type*) [CommRing R] : MvPowerSeries (Option ℕ) R :=
  fun e ↦ ∑ᶠ k : ℕ, MvPowerSeries.coeff e (MvPowerSeries.rename (embedVarsInf k) (genSeries R k))

/-- Coefficientwise identity $Q = \sum_{k=0}^\infty Q_k$. -/
theorem coeff_fullGenSeries_eq_finsum (R : Type*) [CommRing R] (e : Option ℕ →₀ ℕ) :
    MvPowerSeries.coeff e (fullGenSeries R) =
      ∑ᶠ k : ℕ, MvPowerSeries.coeff e (MvPowerSeries.rename (embedVarsInf k) (genSeries R k)) := rfl

private theorem subsingleton_support_rename_genSeries (R : Type*) [CommRing R] (e : Option ℕ →₀ ℕ) :
    {k : ℕ | MvPowerSeries.coeff e (MvPowerSeries.rename (embedVarsInf k) (genSeries R k)) ≠ 0}
      |>.Subsingleton := by
  intro k₁ hk₁ k₂ hk₂
  simp only [Set.mem_ofPred_eq, ne_eq] at hk₁ hk₂
  have hchar : ∀ k,
      MvPowerSeries.coeff e (MvPowerSeries.rename (embedVarsInf k) (genSeries R k)) ≠ 0 →
        ∀ i : ℕ, 1 ≤ e (some i) ↔ i < k := by
    intro k hk i
    have hrange : e ∈ Set.range (Finsupp.mapDomain (embedVarsInf k)) := by
      by_contra hnr; exact hk (MvPowerSeries.coeff_rename_eq_zero _ _ hnr)
    obtain ⟨e₀, rfl⟩ := hrange
    rw [← Finsupp.embDomain_eq_mapDomain (embedVarsInf k)] at hk ⊢
    rw [MvPowerSeries.coeff_embDomain_rename, coeff_genSeries] at hk
    dsimp only at hk
    by_cases hv : Antitone (fun j : Fin k ↦
        (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ e₀ (Fin.castSucc j)) j) ∧
        ∀ j : Fin k, 1 ≤ (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ e₀ (Fin.castSucc j)) j
    · by_cases hik : i < k
      · rw [← embedVarsInf_castSucc k ⟨i, hik⟩, Finsupp.embDomain_apply_self]
        exact ⟨fun _ ↦ hik, fun _ ↦ hv.2 ⟨i, hik⟩⟩
      · rw [Finsupp.embDomain_of_notMem_range]
        · omega
        · rintro ⟨s, hs⟩; cases s using Fin.lastCases with
          | last => simp at hs
          | cast j => simp only [embedVarsInf_castSucc, Option.some.injEq] at hs; omega
    · rw [dite_eq_right hv] at hk; exact absurd rfl hk
  have hc₁ := hchar k₁ hk₁
  have hc₂ := hchar k₂ hk₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd ((hc₁ k₁).mp ((hc₂ k₁).mpr hlt)) (lt_irrefl k₁)
  · exact absurd ((hc₂ k₂).mp ((hc₁ k₂).mpr hgt)) (lt_irrefl k₂)

/-- Topological convergence $Q = \sum'_{k=0}^\infty Q_k$ in the product topology on
`MvPowerSeries (Option ℕ) R`. -/
theorem hasSum_fullGenSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun k : ℕ ↦ MvPowerSeries.rename (embedVarsInf k) (genSeries R k))
      (fullGenSeries R) := by
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro e
  rw [coeff_fullGenSeries_eq_finsum]
  have hfin : {k : ℕ | MvPowerSeries.coeff e
      (MvPowerSeries.rename (embedVarsInf k) (genSeries R k)) ≠ 0}.Finite :=
    (subsingleton_support_rename_genSeries R e).finite
  have hsum : HasSum (fun k : ℕ ↦
      MvPowerSeries.coeff e (MvPowerSeries.rename (embedVarsInf k) (genSeries R k)))
      (∑ k ∈ hfin.toFinset,
        MvPowerSeries.coeff e (MvPowerSeries.rename (embedVarsInf k) (genSeries R k))) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      by_contra hne; exact hk (hfin.mem_toFinset.mpr hne)
  rw [finsum_eq_sum _ hfin]
  exact hsum

/-- Multi-index in `Option ℕ →₀ ℕ` encoding $\mathbf{x}^\lambda y^d$ for `lam : YoungDiagram`. -/
noncomputable def infMonomialExp (lam : YoungDiagram) (d : ℕ) : Option ℕ →₀ ℕ :=
  Finsupp.embDomain (embedVarsInf (lam.colLen 0)) (monomialExp (lam.colLen 0) lam d)

/-- Coefficient of $\mathbf{x}^\lambda y^d$ in `fullGenSeries R` equals $[y^d] P_\lambda(y)$. -/
@[simp, grind =]
theorem coeff_fullGenSeries_infMonomialExp (R : Type*) [CommRing R] (lam : YoungDiagram) (d : ℕ) :
    MvPowerSeries.coeff (infMonomialExp lam d) (fullGenSeries R) =
      algebraMap ℤ R ((intervalPoly lam).coeff d) := by
  rw [coeff_fullGenSeries_eq_finsum, finsum_eq_single _ (lam.colLen 0)]
  · rw [infMonomialExp, MvPowerSeries.coeff_embDomain_rename,
      coeff_genSeries_monomialExp R rfl d]
  · intro k hk
    by_contra hne
    have hmem : ∀ i : ℕ, 1 ≤ infMonomialExp lam d (some i) ↔ i < lam.colLen 0 := fun i ↦ by
      rw [infMonomialExp]
      by_cases hi : i < lam.colLen 0
      · rw [← embedVarsInf_castSucc (lam.colLen 0) ⟨i, hi⟩,
          Finsupp.embDomain_apply_self, monomialExp_castSucc]
        exact ⟨fun _ ↦ hi, fun _ ↦ (mem_partitionsOfLen_iff_rowLen.mp rfl).1 i hi⟩
      · rw [Finsupp.embDomain_of_notMem_range]
        · omega
        · rintro ⟨s, hs⟩; cases s using Fin.lastCases with
          | last => simp at hs
          | cast j => simp only [embedVarsInf_castSucc, Option.some.injEq] at hs; omega
    have hrange : infMonomialExp lam d ∈ Set.range (Finsupp.mapDomain (embedVarsInf k)) := by
      by_contra hnr; exact hne (MvPowerSeries.coeff_rename_eq_zero _ _ hnr)
    obtain ⟨e₀, he₀⟩ := hrange
    rw [← Finsupp.embDomain_eq_mapDomain (embedVarsInf k)] at he₀
    rw [← he₀, MvPowerSeries.coeff_embDomain_rename, coeff_genSeries] at hne
    dsimp only at hne
    by_cases hv : Antitone (fun j : Fin k ↦
        (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ e₀ (Fin.castSucc j)) j) ∧
        ∀ j : Fin k, 1 ≤ (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ e₀ (Fin.castSucc j)) j
    · rcases lt_or_gt_of_ne hk with hlt | hgt
      · have h1 : 1 ≤ infMonomialExp lam d (some k) := (hmem k).mpr hlt
        rw [← he₀, Finsupp.embDomain_of_notMem_range] at h1
        · omega
        · rintro ⟨s, hs⟩; cases s using Fin.lastCases with
          | last => simp at hs
          | cast j => simp only [embedVarsInf_castSucc, Option.some.injEq] at hs; omega
      · have h1 : 1 ≤ infMonomialExp lam d (some (lam.colLen 0)) := by
          rw [← he₀, ← embedVarsInf_castSucc k ⟨lam.colLen 0, hgt⟩, Finsupp.embDomain_apply_self]
          exact hv.2 ⟨lam.colLen 0, hgt⟩
        exact absurd ((hmem (lam.colLen 0)).mp h1) (lt_irrefl _)
    · rw [dite_eq_right hv] at hne; exact hne rfl

end Papers.arxiv_2107_09149
