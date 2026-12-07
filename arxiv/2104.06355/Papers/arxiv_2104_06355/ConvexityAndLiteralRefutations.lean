module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Burnashev, "On Minimax Detection of
   Gaussian Stochastic Sequences and Gaussian Stationary Signals", arXiv:2104.06355 (v1),
   https://arxiv.org/abs/2104.06355. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06355.MinimaxInnerBounds
public import Papers.arxiv_2104_06355.OuterCounterexamples

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Convexity, Literal-Statement Counterexamples, and Example 1 for `arXiv:2104.06355v1`

This module completes the literal-statement counterexamples and Example 1 analysis from Sections
1, 3, and 5 of
M. V. Burnashev, *"On Minimax Detection of Gaussian Stochastic Sequences and Gaussian Stationary
Signals"* (`arXiv:2104.06355v1`):

* Refutation of Remarks 1 and 3 (non-convexity of non-commuting `{f ≤ 1}` and failure on
  `conv ℳ_n`), both in `Fin 2` and in the `2m`-block-diagonal sequence version.
* Refutation of literal Theorem 2 (with `≥` in place of `≤`) via `M_n = 10 I_n`
  and `V_n = 2 I_n`.
* Refutation of literal Proposition 1 (`M_n^{(0)} ∉ ℳ_n`, Eq. (31)) via `ℳ_n = {4 I_n}`
  and `M_n^{(0)} = 2 I_n`.
* Explicit Definition 2 (Eq. (16)) outer exponent failure for `M_n = 2 I_n` and
  `{2 I_n, ν₂ I_n}`.
* Positive Example 1 commuting coincidence (`example_1_commuting_coincidence`, Eq. (99)):
  for `M_n = c I_n` (`c > 0, c ≠ 1`), every `V` commutes with `M_n`, so `repairedCommClass` equals
  the unrestricted compatibility class and satisfies `LRTRateClass` and `MinimaxRateClass` (while
  the outer equality Eq. (99) remains refuted by
  `theorem_1_outer_and_example_1_refuted`).
* Joint non-vacuity witness `outerCounterexamples_nonvacuity`.

## Source correspondence

* `main.tex`, Sections 1, 3, and 5 (Eq. (16), Eq. (25), Remark 1, Theorem 2, Eq. (31),
  Proposition 1, Remark 3, Eq. (99)).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2104_06355

/-! ### 1. Counterexamples to Remarks 1 and 3 (non-convexity of non-commuting classes) -/

private def symm2 (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (if i.val = 0 then a else c) else b

private lemma posDef_symm2 {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    (symm2 a b c).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [symm2], fun x hx ↦ ?_⟩
  have hq : star x ⬝ᵥ (symm2 a b c).mulVec x =
      a * (x 0) ^ 2 + 2 * b * (x 0) * (x 1) + c * (x 1) ^ 2 := by
    simp only [symm2, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Fin.val_zero, Fin.val_one, ↓reduceIte]; norm_num; ring
  have hmul : 0 < a * (star x ⬝ᵥ (symm2 a b c).mulVec x) := by
    rw [show a * (star x ⬝ᵥ (symm2 a b c).mulVec x) =
        (a * x 0 + b * x 1) ^ 2 + (a * c - b ^ 2) * (x 1) ^ 2 from by rw [hq]; ring]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
      simpa [hx1] using sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx0)
    · linarith [sq_nonneg (a * x 0 + b * x 1), mul_pos hdet (sq_pos_of_ne_zero hx1)]
  exact pos_of_mul_pos_right hmul ha.le

/-- Reference `2 × 2` covariance matrix `M₀ = diag(1/2, 2)` for the Remark 1 / 3 counterexample. -/
def nonconvexM0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (fun i : Fin 2 ↦ if i.val = 0 then (1 / 2 : ℝ) else 2)

theorem nonconvexM0_def : nonconvexM0 =
    Matrix.diagonal (fun i : Fin 2 ↦ if i.val = 0 then (1 / 2 : ℝ) else 2) := by rfl

/-- First non-commuting `2 × 2` competitor `V₁ = [[1, 3/2], [3/2, 4]]`. -/
def nonconvexV1 : Matrix (Fin 2) (Fin 2) ℝ := symm2 1 (3 / 2) 4

theorem nonconvexV1_def : nonconvexV1 = Matrix.of fun i j : Fin 2 ↦
    if i = j then (if i.val = 0 then (1 : ℝ) else 4) else (3 / 2 : ℝ) := by rfl

/-- Second non-commuting `2 × 2` competitor `V₂ = [[1, -3/2], [-3/2, 4]]`. -/
def nonconvexV2 : Matrix (Fin 2) (Fin 2) ℝ := symm2 1 (-(3 / 2)) 4

theorem nonconvexV2_def : nonconvexV2 = Matrix.of fun i j : Fin 2 ↦
    if i = j then (if i.val = 0 then (1 : ℝ) else 4) else -(3 / 2 : ℝ) := by rfl

private lemma nonconvexM0_pos (i : Fin 2) : 0 < (if i.val = 0 then (1 / 2 : ℝ) else 2) := by
  split_ifs <;> norm_num

private lemma nonconvexM0_posDef : nonconvexM0.PosDef :=
  Matrix.posDef_diagonal_iff.mpr nonconvexM0_pos

private lemma symm2_nonconvex_props {s : ℝ} (hs : s ^ 2 = 9 / 4) :
    (symm2 1 s 4).PosDef ∧ (1 + (symm2 1 s 4)⁻¹ - nonconvexM0⁻¹).PosDef ∧
    fFactor nonconvexM0 (symm2 1 s 4) = √(8 / 9) ∧
    klDivOne (symm2 1 s 4) = (Real.log (7 / 4) + 6 / 7) / 2 := by
  have hpd : (symm2 1 s 4).PosDef := posDef_symm2 (by norm_num) (by linarith)
  have hinv : (symm2 1 s 4)⁻¹ = symm2 (16 / 7) (-(4 / 7) * s) (4 / 7) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [symm2, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hs]
  have hcomp : (1 + (symm2 1 s 4)⁻¹ - nonconvexM0⁻¹).PosDef := by
    rw [show 1 + (symm2 1 s 4)⁻¹ - nonconvexM0⁻¹ =
        symm2 (9 / 7) (-(4 / 7) * s) (15 / 14) from by
      rw [hinv, nonconvexM0_def, inv_diagonal (fun i ↦ (nonconvexM0_pos i).ne')]
      ext i j; fin_cases i <;> fin_cases j <;> simp [symm2] <;> norm_num]
    exact posDef_symm2 (by norm_num) (by nlinarith [hs])
  have hf : fFactor nonconvexM0 (symm2 1 s 4) = √(8 / 9) := by
    have hMdet : nonconvexM0.det = 1 := by
      rw [nonconvexM0_def, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
    have hBdet : (1 + symm2 1 s 4 * (1 - nonconvexM0⁻¹)).det = 9 / 8 := by
      rw [Matrix.det_fin_two, nonconvexM0_def, inv_diagonal (fun i ↦ (nonconvexM0_pos i).ne')]
      simp [symm2, Matrix.mul_apply, Fin.sum_univ_two]; nlinarith [hs]
    rw [fFactor_def, hMdet, hBdet, Real.one_rpow, one_div, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by norm_num), inv_div, ← Real.sqrt_div (by norm_num)]
  have hkl : klDivOne (symm2 1 s 4) = (Real.log (7 / 4) + 6 / 7) / 2 := by
    have hdet : (symm2 1 s 4).det = 7 / 4 := by rw [Matrix.det_fin_two]; simp [symm2]; linarith
    have htr : (symm2 1 s 4)⁻¹.trace = 20 / 7 := by
      rw [hinv, Matrix.trace, Fin.sum_univ_two]; simp [symm2]; norm_num
    rw [klDivOne_eq_closed_form hpd, hdet, htr]; ring
  exact ⟨hpd, hcomp, hf, hkl⟩

private lemma nonconvexV1_eq : nonconvexV1 = symm2 1 (3 / 2) 4 := rfl
private lemma nonconvexV2_eq : nonconvexV2 = symm2 1 (-(3 / 2)) 4 := rfl

/-- **Refutation of Remark 1 (`2 × 2` non-convexity of `{f ≤ 1}` without commutativity)**:
both `nonconvexV1` and `nonconvexV2` are positive definite, satisfy `1 + V⁻¹ - M₀⁻¹ > 0` and
`fFactor M₀ V = √(8 / 9) ≤ 1`, yet their midpoint `(1/2) • V₁ + (1/2) • V₂ = diag(1, 4)` fails
`1 + V⁻¹ - M₀⁻¹ > 0`, refuting convexity of `{V | V.PosDef ∧ (1 + V⁻¹ - M₀⁻¹).PosDef ∧ f ≤ 1}`. -/
theorem remark_1_nonconvex_fFactor_le_one :
    let S : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
      { V | V.PosDef ∧ (1 + V⁻¹ - nonconvexM0⁻¹).PosDef ∧ fFactor nonconvexM0 V ≤ 1 }
    let Vmid : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • nonconvexV1 + (1 / 2 : ℝ) • nonconvexV2
    nonconvexM0.PosDef ∧ nonconvexV1 ∈ S ∧ nonconvexV2 ∈ S ∧
    fFactor nonconvexM0 nonconvexV1 = √(8 / 9) ∧
    fFactor nonconvexM0 nonconvexV2 = √(8 / 9) ∧
    Vmid.PosDef ∧ ¬ (1 + Vmid⁻¹ - nonconvexM0⁻¹).PosDef ∧ ¬ Convex ℝ S := by
  intro S Vmid
  obtain ⟨hV1_pd, hV1_cp, hf1, _⟩ :=
    nonconvexV1_eq ▸ symm2_nonconvex_props (s := 3 / 2) (by norm_num)
  obtain ⟨hV2_pd, hV2_cp, hf2, _⟩ :=
    nonconvexV2_eq ▸ symm2_nonconvex_props (s := -(3 / 2)) (by norm_num)
  have hf_le : √(8 / 9 : ℝ) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
  have hV1 : nonconvexV1 ∈ S := ⟨hV1_pd, hV1_cp, hf1.symm ▸ hf_le⟩
  have hV2 : nonconvexV2 ∈ S := ⟨hV2_pd, hV2_cp, hf2.symm ▸ hf_le⟩
  have hmid_diag : Vmid = Matrix.diagonal (fun i : Fin 2 ↦ if i.val = 0 then (1 : ℝ) else 4) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Vmid, nonconvexV1_def, nonconvexV2_def] <;> norm_num
  have hmid_pos (i : Fin 2) : 0 < (if i.val = 0 then (1 : ℝ) else 4) := by split_ifs <;> norm_num
  have hmid_not : ¬ (1 + Vmid⁻¹ - nonconvexM0⁻¹).PosDef := by
    refine not_posDef_of_entry_nonpos 0 ?_
    rw [hmid_diag, nonconvexM0_def, inv_diagonal (fun i ↦ (hmid_pos i).ne'),
      inv_diagonal (fun i ↦ (nonconvexM0_pos i).ne')]; simp; norm_num
  exact ⟨nonconvexM0_posDef, hV1, hV2, hf1, hf2,
    hmid_diag ▸ Matrix.posDef_diagonal_iff.mpr hmid_pos, hmid_not,
    fun hconv ↦ hmid_not (hconv hV1 hV2 (by norm_num) (by norm_num) (by norm_num)).2.1⟩

private def e2 (n : ℕ) : Fin 2 ⊕ Fin n ≃ Fin (n + 2) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))

private def block2 (A : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) :
    (n : ℕ) → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | 1 => c • 1
  | n + 2 => Matrix.reindexAlgEquiv ℝ ℝ (e2 n) (Matrix.fromBlocks A 0 0 (block2 A c n))

private lemma posDef_fromBlocks {k : ℕ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    {D : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.fromBlocks hA.1 (by simp) hD.1, fun x hx ↦ ?_⟩
  let x₁ : Fin 2 → ℝ := x ∘ Sum.inl; let x₂ : Fin k → ℝ := x ∘ Sum.inr
  rw [show star x ⬝ᵥ (Matrix.fromBlocks A 0 0 D).mulVec x =
      star x₁ ⬝ᵥ A.mulVec x₁ + star x₂ ⬝ᵥ D.mulVec x₂ from by
    simp [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, x₁, x₂]]
  by_cases h1 : x₁ = 0
  · have h2 : x₂ ≠ 0 := fun h2 ↦ hx (funext fun u ↦ by
      cases u with | inl i => exact congrFun h1 i | inr j => exact congrFun h2 j)
    simpa [h1] using ((Matrix.posDef_iff_dotProduct_mulVec).mp hD).2 h2
  · have hq1 := ((Matrix.posDef_iff_dotProduct_mulVec).mp hA).2 h1
    have hq2 : 0 ≤ star x₂ ⬝ᵥ D.mulVec x₂ := by
      by_cases h2 : x₂ = 0
      · simp [h2]
      · exact (((Matrix.posDef_iff_dotProduct_mulVec).mp hD).2 h2).le
    linarith

private lemma block2_posDef {A : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hA : A.PosDef) (hc : 0 < c) : ∀ n, (block2 A c n).PosDef
  | 0 => Matrix.PosDef.one
  | 1 => Matrix.PosDef.one.smul hc
  | n + 2 => by
    rw [block2, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
    exact (posDef_fromBlocks hA (block2_posDef hA hc n)).submatrix (e2 n).symm.injective

private lemma block2_inv {A : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hA : A.PosDef) (hc : 0 < c) : ∀ n, (block2 A c n)⁻¹ = block2 A⁻¹ c⁻¹ n
  | 0 => by simp [block2]
  | 1 => inv_smul_one hc.ne'
  | n + 2 => by
    refine Matrix.inv_eq_right_inv ?_
    have hAinv := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
    have hBinv : block2 A c n * block2 A⁻¹ c⁻¹ n = 1 :=
      block2_inv hA hc n ▸ Matrix.mul_nonsing_inv _
        (isUnit_iff_ne_zero.mpr (block2_posDef hA hc n).det_pos.ne')
    simp only [block2, ← map_mul, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, hAinv, hBinv, Matrix.fromBlocks_one, map_one]

private lemma trace_reindex_fromBlocks {k : ℕ} (e : Fin 2 ⊕ Fin k ≃ Fin (k + 2))
    (A : Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix (Fin k) (Fin k) ℝ) :
    (Matrix.reindexAlgEquiv ℝ ℝ e (Matrix.fromBlocks A 0 0 D)).trace = A.trace + D.trace := by
  simp only [Matrix.coe_reindexAlgEquiv, Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rw [Fintype.sum_equiv e.symm (fun i ↦ (Matrix.fromBlocks A 0 0 D) (e.symm i) (e.symm i))
    (fun u ↦ (Matrix.fromBlocks A 0 0 D) u u) fun _ ↦ rfl]
  simp [Fintype.sum_sum_type]

private lemma block2_det {A : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ} (n : ℕ) :
    (block2 A c (n + 2)).det = A.det * (block2 A c n).det := by
  rw [block2, Matrix.coe_reindexAlgEquiv, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

private lemma block2_two_mul_klDivOne {A : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hA : A.PosDef) (hc : 0 < c) : ∀ n,
    2 * klDivOne (block2 A c n) = (n / 2 : ℕ) * (2 * klDivOne A) + (n % 2 : ℕ) * klScalarDiv c
  | 0 => by rw [block2, klDivOne_eq_closed_form Matrix.PosDef.one]; simp
  | 1 => by simpa [block2] using two_mul_klDivOne_smul_one 1 hc
  | n + 2 => by
    have ih := block2_two_mul_klDivOne hA hc n; have hpd := block2_posDef hA hc n
    rw [klDivOne_eq_closed_form hpd, klDivOne_eq_closed_form hA] at ih
    rw [klDivOne_eq_closed_form (block2_posDef hA hc (n + 2)), klDivOne_eq_closed_form hA]
    have htr : (block2 A c (n + 2))⁻¹.trace = A⁻¹.trace + (block2 A c n)⁻¹.trace := by
      rw [block2_inv hA hc (n + 2), block2, ← block2_inv hA hc n]
      exact trace_reindex_fromBlocks (e2 n) A⁻¹ (block2 A c n)⁻¹
    rw [block2_det, Real.log_mul hA.det_pos.ne' hpd.det_pos.ne', htr,
      show (n + 2) / 2 = n / 2 + 1 from by omega, show (n + 2) % 2 = n % 2 from by omega]
    push_cast; linarith

private lemma block2_eigInvSubOnePowerSum_two {A : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hA : A.PosDef) (hc : 0 < c) : ∀ n,
    eigInvSubOnePowerSum 2 (block2 A c n) =
      (n / 2 : ℕ) * eigInvSubOnePowerSum 2 A + (n % 2 : ℕ) * (c⁻¹ - 1) ^ 2
  | 0 => by rw [block2, eigInvSubOnePowerSum_two_eq_trace Matrix.PosDef.one]; simp
  | 1 => by simpa [block2] using eigInvSubOnePowerSum_two_smul_one 1 hc
  | n + 2 => by
    have ih := block2_eigInvSubOnePowerSum_two hA hc n; have hpd := block2_posDef hA hc n
    rw [eigInvSubOnePowerSum_two_eq_trace hpd, eigInvSubOnePowerSum_two_eq_trace hA] at ih
    rw [eigInvSubOnePowerSum_two_eq_trace (block2_posDef hA hc (n + 2)),
      eigInvSubOnePowerSum_two_eq_trace hA]
    have hsq : ((block2 A c (n + 2))⁻¹ - 1) ^ 2 = Matrix.reindexAlgEquiv ℝ ℝ (e2 n)
        (Matrix.fromBlocks ((A⁻¹ - 1) ^ 2) 0 0 (((block2 A c n)⁻¹ - 1) ^ 2)) := by
      rw [block2_inv hA hc (n + 2), block2, ← block2_inv hA hc n,
        ← map_one (Matrix.reindexAlgEquiv ℝ ℝ (e2 n)), ← Matrix.fromBlocks_one, ← map_sub, sq,
        ← map_mul]
      congr 1; rw [show Matrix.fromBlocks A⁻¹ 0 0 (block2 A c n)⁻¹ - Matrix.fromBlocks 1 0 0 1 =
        Matrix.fromBlocks (A⁻¹ - 1) 0 0 ((block2 A c n)⁻¹ - 1) from by
        ext (i | i) (j | j) <;> simp [Matrix.one_apply], Matrix.fromBlocks_multiply]; simp [sq]
    rw [hsq, trace_reindex_fromBlocks, show (n + 2) / 2 = n / 2 + 1 from by omega,
      show (n + 2) % 2 = n % 2 from by omega]; push_cast; linarith

private lemma assumptionI_block2_pair {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hc : 0 < c) (hL : 0 < klDivOne A₁)
    (hkl : klDivOne A₁ = klDivOne A₂) :
    AssumptionI (fun b : Bool ↦ fun n ↦ if b then block2 A₁ c n else block2 A₂ c n)
      (fun _ ↦ klDivOne A₁) := by
  rw [assumptionI_iff]
  refine ⟨fun _ ↦ hL, fun b n ↦ by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact block2_posDef hA₂ hc n
    · exact block2_posDef hA₁ hc n, fun ε hε ↦ ?_⟩
  obtain ⟨N0, hN0⟩ := exists_nat_gt (|klScalarDiv c - klDivOne A₁| / ε)
  refine ⟨max N0 1, fun n hn b hApd ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right N0 1) hn)
  have hK_lt : |klScalarDiv c - klDivOne A₁| < (n : ℝ) * ε := (div_lt_iff₀ hε).mp
    (lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_trans (le_max_left N0 1) hn)))
  have hkl_sum : ∑ i : Fin n, klScalarDiv (hApd.1.eigenvalues i) =
      2 * klDivOne (if b then block2 A₁ c n else block2 A₂ c n) := by
    rw [klDivOne_eq_sum_eigenvalues hApd]; ring
  rw [hkl_sum]
  have hmod_le : ((n % 2 : ℕ) : ℝ) ≤ 1 := by
    exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt n (by norm_num))
  have hdiv_cast : 2 * ((n / 2 : ℕ) : ℝ) + ((n % 2 : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.div_add_mod n 2
  have hstep : ∀ {X : Matrix (Fin 2) (Fin 2) ℝ}, X.PosDef → klDivOne X = klDivOne A₁ →
      |(n : ℝ)⁻¹ * (2 * klDivOne (block2 X c n)) - klDivOne A₁| < ε := fun {X} hX hXkl ↦ by
    rw [block2_two_mul_klDivOne hX hc n, hXkl,
      show (n : ℝ)⁻¹ * ((n / 2 : ℕ) * (2 * klDivOne A₁) + (n % 2 : ℕ) * klScalarDiv c) -
        klDivOne A₁ = (n : ℝ)⁻¹ * (((n % 2 : ℕ) : ℝ) * (klScalarDiv c - klDivOne A₁)) from by
      field_simp [hn_pos.ne']; rw [← hdiv_cast]; ring,
      abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hn_pos), abs_of_nonneg (Nat.cast_nonneg _)]
    exact ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hmod_le)
      (inv_nonneg.mpr hn_pos.le))).trans_lt ((inv_mul_lt_iff₀ hn_pos).mpr hK_lt)
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
  · exact hstep hA₂ hkl.symm
  · exact hstep hA₁ rfl

private lemma assumptionII_block2_pair {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hc : 0 < c) :
    AssumptionII (fun n ↦ {block2 A₁ c n, block2 A₂ c n}) := by
  rw [assumptionII_def]
  let C : ℝ := max (eigInvSubOnePowerSum 2 A₁) (eigInvSubOnePowerSum 2 A₂) + (c⁻¹ - 1) ^ 2
  refine ⟨1, one_pos, C, add_nonneg (le_max_of_le_left (eigInvSubOnePowerSum_nonneg hA₁))
    (sq_nonneg _), 1, fun n hn A hA ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [show (1 + 1 : ℝ) = 2 by norm_num]
  have hdiv_le : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.div_le_self n 2)
  have hmod_le : ((n % 2 : ℕ) : ℝ) ≤ (n : ℝ) := (show ((n % 2 : ℕ) : ℝ) ≤ 1 from by
    exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt n (by norm_num))).trans (by exact_mod_cast hn)
  have hstep : ∀ {X : Matrix (Fin 2) (Fin 2) ℝ}, X.PosDef →
      eigInvSubOnePowerSum 2 X ≤ max (eigInvSubOnePowerSum 2 A₁) (eigInvSubOnePowerSum 2 A₂) →
      (n : ℝ)⁻¹ * eigInvSubOnePowerSum 2 (block2 X c n) ≤ C := fun {X} hX hXle ↦ by
    rw [block2_eigInvSubOnePowerSum_two hX hc n]
    have hnum : ((n / 2 : ℕ) : ℝ) * eigInvSubOnePowerSum 2 X +
        ((n % 2 : ℕ) : ℝ) * (c⁻¹ - 1) ^ 2 ≤ (n : ℝ) * C := by
      nlinarith [mul_le_mul_of_nonneg_right hdiv_le (eigInvSubOnePowerSum_nonneg hX),
        mul_le_mul_of_nonneg_right hmod_le (sq_nonneg (c⁻¹ - 1))]
    exact (mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hn_pos.le)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul])
  rcases hA with rfl | rfl
  · exact hstep hA₁ (le_max_left _ _)
  · exact hstep hA₂ (le_max_right _ _)

private lemma block2_compat_and_fFactor {M V : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hM : M.PosDef) (hV : V.PosDef) (hc : 0 < c) (hcomp : (1 + V⁻¹ - M⁻¹).PosDef) :
    ∀ n, (1 + (block2 V c n)⁻¹ - (block2 M c n)⁻¹).PosDef ∧
      fFactor (block2 M c n) (block2 V c n) = fFactor M V ^ (n / 2)
  | 0 => ⟨by simp [block2, Matrix.PosDef.one], by simp [block2, fFactor_def]⟩
  | 1 => by
    refine ⟨by simp [block2, inv_smul_one hc.ne', Matrix.PosDef.one], ?_⟩
    have hmat : 1 + (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (1 - (c • 1)⁻¹) = c • 1 := by
      rw [inv_smul_one hc.ne']; ext i j; fin_cases i; fin_cases j
      simp [mul_sub]; field_simp [hc.ne']; ring
    rw [block2, block2, fFactor_def, hmat,
      div_self (Real.rpow_pos_of_pos ((Matrix.PosDef.one :
        (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef).smul hc).det_pos _).ne',
      show (1 / 2 : ℕ) = 0 from rfl, pow_zero]
  | n + 2 => by
    have ih := block2_compat_and_fFactor hM hV hc hcomp n
    have hMn := block2_posDef hM hc n; have hVn := block2_posDef hV hc n
    have hcomp_eq : 1 + (block2 V c (n + 2))⁻¹ - (block2 M c (n + 2))⁻¹ =
        Matrix.reindexAlgEquiv ℝ ℝ (e2 n) (Matrix.fromBlocks (1 + V⁻¹ - M⁻¹) 0 0
          (1 + (block2 V c n)⁻¹ - (block2 M c n)⁻¹)) := by
      rw [block2_inv hV hc (n + 2), block2_inv hM hc (n + 2), block2, block2,
        ← block2_inv hV hc n, ← block2_inv hM hc n,
        ← map_one (Matrix.reindexAlgEquiv ℝ ℝ (e2 n)), ← Matrix.fromBlocks_one, ← map_add,
        ← map_sub]; congr 1; ext (i | i) (j | j) <;> simp [Matrix.one_apply]
    have hcomp_pd : (1 + (block2 V c (n + 2))⁻¹ - (block2 M c (n + 2))⁻¹).PosDef := by
      rw [hcomp_eq, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
      exact (posDef_fromBlocks hcomp ih.1).submatrix (e2 n).symm.injective
    have hdetB : (1 + block2 V c (n + 2) * (1 - (block2 M c (n + 2))⁻¹)).det =
        (1 + V * (1 - M⁻¹)).det * (1 + block2 V c n * (1 - (block2 M c n)⁻¹)).det := by
      rw [one_add_mul_one_sub_inv_eq_mul (block2_posDef hV hc (n + 2)), Matrix.det_mul, block2_det,
        hcomp_eq, Matrix.coe_reindexAlgEquiv, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
        one_add_mul_one_sub_inv_eq_mul hV, one_add_mul_one_sub_inv_eq_mul hVn,
        Matrix.det_mul, Matrix.det_mul]; ring
    refine ⟨hcomp_pd, ?_⟩
    rw [fFactor_def, block2_det, hdetB, Real.mul_rpow hM.det_pos.le hMn.det_pos.le,
      Real.mul_rpow (det_one_add_mul_one_sub_inv_pos hV hcomp).le
        (det_one_add_mul_one_sub_inv_pos hVn ih.1).le,
      ← div_mul_div_comm, ← fFactor_def, ← fFactor_def, ih.2,
      show (n + 2) / 2 = n / 2 + 1 from by omega, pow_succ']

private lemma block2_convex_mid {V₁ V₂ : Matrix (Fin 2) (Fin 2) ℝ} (c : ℝ) :
    ∀ n, (1 / 2 : ℝ) • block2 V₁ c n + (1 / 2 : ℝ) • block2 V₂ c n =
      block2 ((1 / 2 : ℝ) • V₁ + (1 / 2 : ℝ) • V₂) c n
  | 0 => by ext i; exact Fin.elim0 i
  | 1 => by simp [block2, ← add_smul]; norm_num
  | n + 2 => by
    have ih := block2_convex_mid (V₁ := V₁) (V₂ := V₂) c n
    simp only [block2, ← map_smul, ← map_add, Matrix.fromBlocks_smul,
      Matrix.fromBlocks_add, smul_zero, add_zero, ih]

/-- Block-diagonal reference sequence `M_n^{(0)}` for the Remark 3 convex-hull counterexample. -/
def nonconvexSeqM0 (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := block2 nonconvexM0 2 n

/-- First block-diagonal competitor sequence `V_{1,n}` for the Remark 3 counterexample. -/
def nonconvexSeqV1 (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := block2 nonconvexV1 2 n

/-- Second block-diagonal competitor sequence `V_{2,n}` for the Remark 3 counterexample. -/
def nonconvexSeqV2 (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := block2 nonconvexV2 2 n

/-- **Refutation of Remark 3 (`conv ℳ_n` without commutativity)**:
both `{M_n^{(0)}}` and `ℳ_n = {V_{1,n}, V_{2,n}}` satisfy Assumptions I and II, every `V ∈ ℳ_n`
satisfies `1 + V⁻¹ - (M_n^{(0)})⁻¹ > 0` and `fFactor (M_n^{(0)}) V = √(8 / 9)^(n / 2) ≤ 1`, yet for
every `n ≥ 2` the midpoint `Vmid_n ∈ convexHull ℝ (ℳ_n)` is positive definite while failing
`1 + Vmid_n⁻¹ - (M_n^{(0)})⁻¹ > 0` and failing integrability of `p_{Vmid_n} / p_{M_n^{(0)}}`. -/
theorem remark_3_convexHull_refuted :
    let M0 := nonconvexSeqM0
    let ℳ : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ) := fun n ↦ {nonconvexSeqV1 n, nonconvexSeqV2 n}
    AssumptionI (fun _ : Unit ↦ M0) (fun _ ↦ (1 / 4 : ℝ)) ∧
    AssumptionII (fun n ↦ {M0 n}) ∧
    AssumptionI (fun b : Bool ↦ fun n ↦ if b then nonconvexSeqV1 n else nonconvexSeqV2 n)
      (fun _ ↦ (Real.log (7 / 4) + 6 / 7) / 2) ∧
    AssumptionII ℳ ∧
    (∀ n, ∀ V ∈ ℳ n, V.PosDef ∧ (1 + V⁻¹ - (M0 n)⁻¹).PosDef ∧
      fFactor (M0 n) V = √(8 / 9) ^ (n / 2) ∧ fFactor (M0 n) V ≤ 1) ∧
    (∀ n ≥ 2,
      let Vmid : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • nonconvexSeqV1 n +
        (1 / 2 : ℝ) • nonconvexSeqV2 n
      Vmid ∈ convexHull ℝ (ℳ n) ∧ Vmid.PosDef ∧
      ¬ (1 + Vmid⁻¹ - (M0 n)⁻¹).PosDef ∧
      ¬ Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        multivariateGaussianPDFReal 0 Vmid y / multivariateGaussianPDFReal 0 (M0 n) y)
          (noiseLaw n)) := by
  intro M0 ℳ
  obtain ⟨hV1_pd, hV1_cp, hf1, hV1_kl⟩ :=
    nonconvexV1_eq ▸ symm2_nonconvex_props (s := 3 / 2) (by norm_num)
  obtain ⟨hV2_pd, hV2_cp, hf2, hV2_kl⟩ :=
    nonconvexV2_eq ▸ symm2_nonconvex_props (s := -(3 / 2)) (by norm_num)
  have hM0_kl : klDivOne nonconvexM0 = 1 / 4 := by
    have h2 := two_mul_klDivOne_diagonal nonconvexM0_pos
    rw [← nonconvexM0_def, Fin.sum_univ_two] at h2
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, ↓reduceIte, klScalarDiv_def] at h2
    rw [one_div, Real.log_inv] at h2; norm_num at h2; linarith
  have hV1_kl_pos : 0 < klDivOne nonconvexV1 := by
    rw [hV1_kl]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 7 / 4)]
  have hV_ok : ∀ {X : Matrix (Fin 2) (Fin 2) ℝ}, X.PosDef →
      (1 + X⁻¹ - nonconvexM0⁻¹).PosDef → fFactor nonconvexM0 X = √(8 / 9) → ∀ n,
      (block2 X 2 n).PosDef ∧ (1 + (block2 X 2 n)⁻¹ - (M0 n)⁻¹).PosDef ∧
      fFactor (M0 n) (block2 X 2 n) = √(8 / 9) ^ (n / 2) ∧
      fFactor (M0 n) (block2 X 2 n) ≤ 1 := fun {X} hX hXcp hXf n ↦ by
    obtain ⟨hc, hf⟩ := block2_compat_and_fFactor nonconvexM0_posDef hX (by norm_num : (0 : ℝ) < 2)
      hXcp n
    rw [hXf] at hf
    exact ⟨block2_posDef hX (by norm_num) n, hc, hf, hf.symm ▸ pow_le_one₀
      (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (by norm_num))⟩
  refine ⟨?_, ?_, ?_, ?_, fun n V hV ↦ ?_, fun n hn ↦ ?_⟩
  · have hM0_I := assumptionI_comp (assumptionI_block2_pair nonconvexM0_posDef nonconvexM0_posDef
      (by norm_num : (0 : ℝ) < 2) (by linarith) rfl) (fun _ : Unit ↦ true)
    have hfn : (fun (_ : Unit) n ↦ block2 nonconvexM0 2 n) = fun _ ↦ M0 := rfl
    simpa only [↓reduceIte, hfn, hM0_kl] using hM0_I
  · simpa [M0, nonconvexSeqM0, Set.pair_eq_singleton] using
      assumptionII_block2_pair nonconvexM0_posDef nonconvexM0_posDef (by norm_num : (0 : ℝ) < 2)
  · have hV12 := assumptionI_block2_pair hV1_pd hV2_pd (by norm_num : (0 : ℝ) < 2)
      hV1_kl_pos (hV1_kl.trans hV2_kl.symm)
    simpa only [nonconvexSeqV1, nonconvexSeqV2, hV1_kl] using hV12
  · simpa [ℳ, nonconvexSeqV1, nonconvexSeqV2] using
      assumptionII_block2_pair hV1_pd hV2_pd (by norm_num : (0 : ℝ) < 2)
  · rcases hV with rfl | rfl
    · exact hV_ok hV1_pd hV1_cp hf1 n
    · exact hV_ok hV2_pd hV2_cp hf2 n
  · dsimp only
    let Vmid : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • nonconvexSeqV1 n +
      (1 / 2 : ℝ) • nonconvexSeqV2 n
    have hmem : Vmid ∈ convexHull ℝ (ℳ n) := segment_subset_convexHull
      (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl)
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    let Vmid2 : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • nonconvexV1 + (1 / 2 : ℝ) • nonconvexV2
    have hVmid2_pd : Vmid2.PosDef := remark_1_nonconvex_fFactor_le_one.2.2.2.2.2.1
    have hVmid_eq : Vmid = block2 Vmid2 2 n := block2_convex_mid 2 n
    have hVmid_pd : Vmid.PosDef := hVmid_eq ▸ block2_posDef hVmid2_pd (by norm_num) n
    have hnot : ¬ (1 + Vmid⁻¹ - (M0 n)⁻¹).PosDef := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      intro hpd; have hsub := hpd.submatrix ((e2 k).injective.comp Sum.inl_injective)
      have heq : (1 + Vmid⁻¹ - (M0 (k + 2))⁻¹).submatrix (e2 k ∘ Sum.inl) (e2 k ∘ Sum.inl) =
          1 + Vmid2⁻¹ - nonconvexM0⁻¹ := by
        rw [hVmid_eq, show M0 (k + 2) = block2 nonconvexM0 2 (k + 2) from rfl,
          block2_inv hVmid2_pd (by norm_num) (k + 2),
          block2_inv nonconvexM0_posDef (by norm_num) (k + 2)]
        ext i j; simp [block2, Matrix.coe_reindexAlgEquiv, Matrix.submatrix_apply,
          Matrix.reindex_apply, Matrix.one_apply]
      exact remark_1_nonconvex_fFactor_le_one.2.2.2.2.2.2.1 (heq ▸ hsub)
    exact ⟨hmem, hVmid_pd, hnot, not_integrable_pdfRatio_noiseLaw_of_not_posDef
      (block2_posDef nonconvexM0_posDef (by norm_num) n) hVmid_pd hnot⟩

/-! ### 2. Counterexample to literal Theorem 2 (with `≥` instead of `≤`) -/

/-- Reference covariance sequence `M_n = 10 I_n` for the literal Theorem 2 counterexample. -/
def litThm2M (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := (10 : ℝ) • 1

theorem litThm2M_def (n : ℕ) :
    litThm2M n = (10 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- Competitor covariance sequence `V_n = 2 I_n` satisfying `AssumptionI`, `AssumptionII`,
`I_n + V_n⁻¹ - M_n⁻¹ > 0`, and `1 ≤ fFactor (10 I_n) (2 I_n)` while failing `MinimaxRateClass`. -/
def litThm2V (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • 1

theorem litThm2V_def (n : ℕ) :
    litThm2V n = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- **Refutation of Literal Theorem 2 (with `≥` instead of `≤`)**:
`{10 I_n, 2 I_n}` satisfies `AssumptionI` (with strictly positive matrix-dependent limits
`klScalarDiv 10` and `klScalarDiv 2`) and `AssumptionII`, `V_n = 2 I_n` commutes with
`M_n = 10 I_n`, satisfies `I_n + V_n⁻¹ - M_n⁻¹ > 0` and `fFactor (10 I_n) (2 I_n) = (5 / √7)^n ≥ 1`
(hence `≥ e^{o(n)}`), yet `MinimaxRateClass α (fun n ↦ 10 I_n) (fun n ↦ {10 I_n, 2 I_n})` fails
for every `0 < α < 1`. -/
theorem literal_theorem_2_refuted {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    AssumptionI (fun b : Bool ↦ fun n ↦ if b then litThm2M n else litThm2V n)
      (fun b ↦ if b then klScalarDiv 10 else klScalarDiv 2) ∧
    AssumptionII (fun n ↦ {litThm2M n, litThm2V n}) ∧
    (∀ n, (litThm2M n).PosDef ∧ (litThm2V n).PosDef ∧ Commute (litThm2M n) (litThm2V n) ∧
      (1 + (litThm2V n)⁻¹ - (litThm2M n)⁻¹).PosDef ∧
      fFactor (litThm2M n) (litThm2V n) = (5 / √7) ^ n ∧
      1 ≤ fFactor (litThm2M n) (litThm2V n)) ∧
    ¬ MinimaxRateClass α litThm2M (fun n ↦ {litThm2M n, litThm2V n}) := by
  have hI : AssumptionI (fun b : Bool ↦ fun n ↦ if b then litThm2M n else litThm2V n)
      (fun b ↦ if b then klScalarDiv 10 else klScalarDiv 2) := by
    rw [assumptionI_iff]
    refine ⟨fun b ↦ by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact klScalarDiv_pos (by norm_num) (by norm_num)
        · exact klScalarDiv_pos (by norm_num) (by norm_num),
      fun b n ↦ by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact litThm2V_def n ▸ Matrix.PosDef.one.smul (by norm_num)
        · exact litThm2M_def n ▸ Matrix.PosDef.one.smul (by norm_num),
      fun ε hε ↦ ⟨1, fun n hn b hApd ↦ ?_⟩⟩
    have hkl : ∑ i : Fin n, klScalarDiv (hApd.1.eigenvalues i) =
        2 * klDivOne (if b then litThm2M n else litThm2V n) := by
      rw [klDivOne_eq_sum_eigenvalues hApd]; ring
    rw [hkl]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
    · rw [litThm2V_def, two_mul_klDivOne_smul_one n (by norm_num), ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul, sub_self, abs_zero]; exact hε
    · rw [litThm2M_def, two_mul_klDivOne_smul_one n (by norm_num), ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul, sub_self, abs_zero]; exact hε
  have hII : AssumptionII (fun n ↦ {litThm2M n, litThm2V n}) := by
    rw [assumptionII_def]
    refine ⟨1, one_pos, max (((10 : ℝ)⁻¹ - 1) ^ 2) (((2 : ℝ)⁻¹ - 1) ^ 2),
      le_max_of_le_left (sq_nonneg _), 1, fun n hn A hA ↦ ?_⟩
    rw [show (1 + 1 : ℝ) = 2 by norm_num]
    rcases hA with rfl | rfl
    · rw [litThm2M_def, eigInvSubOnePowerSum_two_smul_one n (by norm_num),
        ← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul]; exact le_max_left _ _
    · rw [litThm2V_def, eigInvSubOnePowerSum_two_smul_one n (by norm_num),
        ← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul]; exact le_max_right _ _
  have hI_M : AssumptionI (fun _ : Unit ↦ litThm2M) (fun _ ↦ klScalarDiv 10) :=
    assumptionI_comp hI (fun _ ↦ true)
  have hI_V : AssumptionI (fun _ : Unit ↦ litThm2V) (fun _ ↦ klScalarDiv 2) :=
    assumptionI_comp hI (fun _ ↦ false)
  have hII_M : AssumptionII (fun n ↦ {litThm2M n}) :=
    assumptionII_mono hII fun _ ↦ Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
  have hII_V : AssumptionII (fun n ↦ {litThm2V n}) :=
    assumptionII_mono hII fun _ _ h ↦ (Set.mem_singleton_iff.mp h) ▸ Set.mem_insert_of_mem _ rfl
  refine ⟨hI, hII, fun n ↦ ?_, fun hmm ↦ ?_⟩
  · have hcomp : (1 + (litThm2V n)⁻¹ - (litThm2M n)⁻¹).PosDef := by
      rw [litThm2M_def, litThm2V_def]
      exact posDef_one_add_smul_inv_sub (by norm_num) (by norm_num) (by norm_num)
    have hf : fFactor (litThm2M n) (litThm2V n) = (5 / √7) ^ n := by
      rw [litThm2M_def, litThm2V_def,
        fFactor_smul_one n (by norm_num : (0 : ℝ) < 10) (by norm_num),
        show (10 : ℝ) / (1 + 2 * (1 - 10⁻¹)) = 5 ^ 2 / 7 by norm_num,
        Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
    have h1 : 1 ≤ (5 / √7 : ℝ) := (one_le_div (Real.sqrt_pos.mpr (by norm_num))).mpr
      (by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]; exact Real.sqrt_le_sqrt (by norm_num))
    have hcomm : Commute (litThm2M n) (litThm2V n) := by
      rw [litThm2M_def, litThm2V_def]
      simp [Commute, SemiconjBy, smul_smul, mul_comm]
    exact ⟨litThm2M_def n ▸ (Matrix.PosDef.one.smul (by norm_num) :
        ((10 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef),
      litThm2V_def n ▸ (Matrix.PosDef.one.smul (by norm_num) :
        ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef),
      hcomm, hcomp, hf, hf ▸ one_le_pow₀ h1⟩
  · rw [minimaxRateClass_def] at hmm; rcases hmm with ⟨_, _, d, hlim_s, hlim_m⟩
    have hd_eq := tendsto_nhds_unique hlim_s (tendsto_log_simpleMissProb_div_n hI_M hII_M hα0 hα1)
    have hV_pd (n : ℕ) : (litThm2V n).PosDef :=
      litThm2V_def n ▸ Matrix.PosDef.one.smul (by norm_num)
    have hle_seq : ∀ n : ℕ,
        (n : ℝ)⁻¹ * Real.log (simpleMissProb α (litThm2V n)) ≤
        (n : ℝ)⁻¹ * Real.log (minimaxMissProb α {litThm2M n, litThm2V n}) := by
      intro n
      have hsm_pos := simpleMissProb_pos hα0.le hα1 (hV_pd n)
      have hle := simpleMissProb_le_minimaxMissProb hα0.le
        (show litThm2V n ∈ ({litThm2M n, litThm2V n} : Set _) from Set.mem_insert_of_mem _ rfl)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hsm_pos hle)
        (inv_nonneg.mpr (Nat.cast_nonneg n))
    have hd_ge := le_of_tendsto_of_tendsto'
      (tendsto_log_simpleMissProb_div_n hI_V hII_V hα0 hα1) hlim_m hle_seq
    have hexp1 : (1 : ℝ) < Real.log 5 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr
      (Real.exp_one_lt_three.trans (by norm_num))
    have hdiff : klScalarDiv 10 - klScalarDiv 2 = Real.log 5 - 2 / 5 := by
      rw [klScalarDiv_def, klScalarDiv_def,
        show (10 : ℝ) = 5 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      ring
    linarith [hd_eq, hd_ge, hexp1, hdiff]

/-! ### 3. Counterexample to literal Proposition 1 (`M_n^{(0)} ∉ ℳ_n`, Eq. (31)) -/

/-- Singleton alternative `V_n = 4 I_n` for the literal Proposition 1 counterexample. -/
def litProp1V (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := (4 : ℝ) • 1

theorem litProp1V_def (n : ℕ) :
    litProp1V n = (4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- Candidate covariance `M_n^{(0)} = 2 I_n ∉ {4 I_n}` violating Eq. (31). -/
def litProp1M0 (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • 1

theorem litProp1M0_def (n : ℕ) :
    litProp1M0 n = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- **Refutation of Literal Proposition 1 (`M_n^{(0)} ∉ ℳ_n`, Eq. (31))**:
`ℳ_n = {4 I_n}` and `{M_n^{(0)}} = {2 I_n}` both satisfy `AssumptionI` and `AssumptionII`,
`1 + V_n⁻¹ - (M_n^{(0)})⁻¹ > 0` and `fFactor (2 I_n) (4 I_n) = √(2 / 3)^n ≤ 1`, yet the simple,
composite, and enlarged minimax exponents in Eq. (31) converge to `-(klScalarDiv 2)/2`,
`-(klScalarDiv 4)/2`, and `-(klScalarDiv 2)/2` with `-(klScalarDiv 2)/2 ≠ -(klScalarDiv 4)/2`. -/
theorem literal_proposition_1_refuted {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let ℳ : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ) := fun n ↦ {litProp1V n}
    AssumptionI (fun _ : Unit ↦ litProp1V) (fun _ ↦ klScalarDiv 4) ∧ AssumptionII ℳ ∧
    AssumptionI (fun _ : Unit ↦ litProp1M0) (fun _ ↦ klScalarDiv 2) ∧
    AssumptionII (fun n ↦ {litProp1M0 n}) ∧
    (∀ n, (litProp1M0 n).PosDef ∧ (litProp1V n).PosDef ∧ Commute (litProp1M0 n) (litProp1V n) ∧
      (1 + (litProp1V n)⁻¹ - (litProp1M0 n)⁻¹).PosDef ∧
      fFactor (litProp1M0 n) (litProp1V n) = √(2 / 3) ^ n ∧
      fFactor (litProp1M0 n) (litProp1V n) ≤ 1) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (simpleMissProb α (litProp1M0 n)))
      atTop (𝓝 (-(klScalarDiv 2) / 2)) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (minimaxMissProb α (ℳ n)))
      atTop (𝓝 (-(klScalarDiv 4) / 2)) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (minimaxMissProb α (ℳ n ∪ {litProp1M0 n})))
      atTop (𝓝 (-(klScalarDiv 2) / 2)) ∧
    -(klScalarDiv 2) / 2 ≠ -(klScalarDiv 4) / 2 := by
  intro ℳ
  have hI_V : AssumptionI (fun _ : Unit ↦ litProp1V) (fun _ ↦ klScalarDiv 4) := by
    have hfn : (fun (_ : Unit) n ↦ (4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        fun _ ↦ litProp1V := rfl
    simpa only [hfn] using
      assumptionI_singleton_smul_one (by norm_num : (0 : ℝ) < 4) (by norm_num)
  have hII_V : AssumptionII ℳ := by
    simpa [ℳ, litProp1V_def] using assumptionII_singleton_smul_one (by norm_num : (0 : ℝ) < 4)
  have hI_M0 : AssumptionI (fun _ : Unit ↦ litProp1M0) (fun _ ↦ klScalarDiv 2) := by
    have hfn : (fun (_ : Unit) n ↦ (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        fun _ ↦ litProp1M0 := rfl
    simpa only [hfn] using
      assumptionI_singleton_smul_one (by norm_num : (0 : ℝ) < 2) (by norm_num)
  have hII_M0 : AssumptionII (fun n ↦ {litProp1M0 n}) := by
    simpa [litProp1M0_def] using assumptionII_singleton_smul_one (by norm_num : (0 : ℝ) < 2)
  have hM0_pd : ∀ n, (litProp1M0 n).PosDef := fun n ↦ litProp1M0_def n ▸
    (Matrix.PosDef.one.smul (by norm_num) : ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef)
  have hV_pd : ∀ n, (litProp1V n).PosDef := fun n ↦ litProp1V_def n ▸
    (Matrix.PosDef.one.smul (by norm_num) : ((4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef)
  have hprops : ∀ n, (litProp1M0 n).PosDef ∧ (litProp1V n).PosDef ∧
      Commute (litProp1M0 n) (litProp1V n) ∧ (1 + (litProp1V n)⁻¹ - (litProp1M0 n)⁻¹).PosDef ∧
      fFactor (litProp1M0 n) (litProp1V n) = √(2 / 3) ^ n ∧
      fFactor (litProp1M0 n) (litProp1V n) ≤ 1 := fun n ↦ by
    have hf : fFactor (litProp1M0 n) (litProp1V n) = √(2 / 3) ^ n := by
      rw [litProp1M0_def, litProp1V_def,
        fFactor_smul_one n (by norm_num : (0 : ℝ) < 2) (by norm_num),
        show (2 : ℝ) / (1 + 4 * (1 - 2⁻¹)) = 2 / 3 by norm_num]
    refine ⟨hM0_pd n, hV_pd n,
      by rw [litProp1M0_def, litProp1V_def]; simp [Commute, SemiconjBy, smul_smul, mul_comm],
      by rw [litProp1V_def, litProp1M0_def]
         exact posDef_one_add_smul_inv_sub (by norm_num) (by norm_num) (by norm_num),
      hf, hf ▸ pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (by norm_num))⟩
  have hlim_M0 := tendsto_log_simpleMissProb_div_n hI_M0 hII_M0 hα0 hα1
  have hlim_V : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (minimaxMissProb α (ℳ n)))
      atTop (𝓝 (-(klScalarDiv 4) / 2)) := by
    simpa [ℳ, simpleMissProb_singleton] using tendsto_log_simpleMissProb_div_n hI_V hII_V hα0 hα1
  have hlim_union : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * Real.log (minimaxMissProb α (ℳ n ∪ {litProp1M0 n})))
      atTop (𝓝 (-(klScalarDiv 2) / 2)) := by
    have hlim_up := (tendsto_stein_limit hI_M0 hII_M0).1.add
      (tendsto_mu0_div_n_zero hI_M0 hII_M0 hM0_pd hα0 hα1)
    rw [add_zero] at hlim_up
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_M0 hlim_up ?_ ?_
    · filter_upwards with n
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (simpleMissProb_pos hα0.le hα1 (hM0_pd n))
        (simpleMissProb_le_minimaxMissProb hα0.le (Set.mem_union_right _ rfl)))
        (inv_nonneg.mpr (Nat.cast_nonneg n))
    · filter_upwards with n
      let γ := klDivOne (litProp1M0 n) - mu0 α (litProp1M0 n)
      have hch := missProbMatrix_acceptRegion_le_chernoff (hM0_pd n) (hV_pd n) γ zero_le_one
        (by convert (hprops n).2.2.2.1 using 1; rw [one_smul]; abel)
      have hmat : 1 - (1 : ℝ) • (((litProp1M0 n)⁻¹ - 1) * litProp1V n) =
          1 + litProp1V n * (1 - (litProp1M0 n)⁻¹) := by
        rw [one_smul, litProp1M0_def, litProp1V_def, inv_smul_one (by norm_num)]
        ext i j; by_cases hij : i = j <;> simp [hij]; norm_num
      have hch' : missProbMatrix (acceptRegion (litProp1M0 n) γ) (litProp1V n) ≤
          Real.exp (-klDivOne (litProp1M0 n) + mu0 α (litProp1M0 n)) := by
        have hdet_pos := det_one_add_mul_one_sub_inv_pos (hV_pd n) (hprops n).2.2.2.1
        rw [hmat, show (-1 * γ : ℝ) = -klDivOne (litProp1M0 n) + mu0 α (litProp1M0 n) by
            dsimp [γ]; ring, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
          Real.rpow_neg hdet_pos.le, mul_assoc, ← div_eq_mul_inv, ← fFactor_def] at hch
        exact hch.trans (mul_le_of_le_one_right (Real.exp_pos _).le (hprops n).2.2.2.2.2)
      have hmm_le : minimaxMissProb α (ℳ n ∪ {litProp1M0 n}) ≤
          Real.exp (-klDivOne (litProp1M0 n) + mu0 α (litProp1M0 n)) := by
        refine (minimaxMissProb_le_missProb ⟨_, Set.mem_union_right _ rfl⟩
          (measurableSet_acceptRegion (litProp1M0 n) γ)
          (falseAlarmProb_acceptRegion_mu0_le hα0 hα1 (litProp1M0 n))).trans ?_
        rw [missProb_def]; refine csSup_le ⟨_, _, Set.mem_union_right _ rfl, rfl⟩ ?_
        rintro _ ⟨A, rfl | rfl, rfl⟩; exacts [hch', missProbMatrix_acceptRegion_le_exp (hM0_pd n) _]
      have hmul := mul_le_mul_of_nonneg_left ((Real.log_le_log
        ((simpleMissProb_pos hα0.le hα1 (hM0_pd n)).trans_le
          (simpleMissProb_le_minimaxMissProb hα0.le (Set.mem_union_right _ rfl))) hmm_le).trans_eq
        (Real.log_exp _)) (inv_nonneg.mpr (Nat.cast_nonneg n))
      rwa [mul_add, show (n : ℝ)⁻¹ * (-klDivOne (litProp1M0 n)) =
        -(n : ℝ)⁻¹ * klDivOne (litProp1M0 n) by ring] at hmul
  have hneq : -(klScalarDiv 2) / 2 ≠ -(klScalarDiv 4) / 2 := by
    have hdiff : klScalarDiv 4 - klScalarDiv 2 = Real.log 2 - 1 / 4 := by
      rw [klScalarDiv_def, klScalarDiv_def, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      norm_num; ring
    linarith [Real.log_two_gt_d9]
  exact ⟨hI_V, hII_V, hI_M0, hII_M0, hprops, hlim_M0, hlim_V, hlim_union, hneq⟩

/-! ### 4. Definition 2 (Eq. (16)) outer-inequality failure & Example 1 coincidence -/

/-- **Explicit Definition 2 (Eq. (16)) failure (`M_n = 2 I_n` vs `{2 I_n, ν₂ I_n}`)**:
for every `0 < α < 1` and every level-`α` LRT threshold sequence `γ`, the LRT miss exponent
under `{2 I_n, ν₂ I_n}` converges to `0 > -(klScalarDiv 2) / 2`, directly falsifying the outer
inequality Eq. (16) despite `MinimaxRateClass`. -/
theorem theorem_1_definition_2_outer_refuted {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {γ : ℕ → ℝ}
    (hγ : ∀ n, falseAlarmProb (acceptRegion (scalarCounterexampleM n) (γ n)) ≤ α) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (simpleMissProb α (scalarCounterexampleM n)))
      atTop (𝓝 (-(klScalarDiv 2) / 2)) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (missProb
      (acceptRegion (scalarCounterexampleM n) (γ n))
      {scalarCounterexampleM n, scalarCounterexampleV n})) atTop (𝓝 0) ∧
    -(klScalarDiv 2) / 2 < 0 := by
  obtain ⟨hI, hII, _⟩ := scalarCounterexample_assumptions
  have hI_M := assumptionI_comp hI (fun _ : Unit ↦ true)
  have hII_M := assumptionII_mono hII fun _ ↦ Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
  have hlim_s := tendsto_log_simpleMissProb_div_n hI_M hII_M hα0 hα1
  have hmiss_1 : Tendsto (fun n ↦ missProb (acceptRegion (scalarCounterexampleM n) (γ n))
      {scalarCounterexampleM n, scalarCounterexampleV n}) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (scalarCounterexample_lrt_missProbMatrix_tendsto_one hα1 hγ) tendsto_const_nhds
      (Eventually.of_forall fun _ ↦ missProbMatrix_le_missProb (Set.mem_insert_of_mem _ rfl))
      (Eventually.of_forall fun _ ↦ missProb_le_one _ _ ⟨_, Set.mem_insert _ _⟩)
  have hlog1 : Tendsto (fun n : ℕ ↦ Real.log (missProb (acceptRegion (scalarCounterexampleM n)
      (γ n)) {scalarCounterexampleM n, scalarCounterexampleV n})) atTop (𝓝 0) :=
    ((Real.continuousAt_log one_ne_zero).tendsto.comp hmiss_1).trans_eq (by simp)
  have hlim_D : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (missProb
      (acceptRegion (scalarCounterexampleM n) (γ n))
      {scalarCounterexampleM n, scalarCounterexampleV n})) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hlog1
  exact ⟨hlim_s, hlim_D,
    by linarith [klScalarDiv_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]⟩

/-- **Example 1 (Eq. (99) commuting inner coincidence)**:
when `M_n = c • 1` with `c > 0`, `M_n` is positive definite, every matrix `V` commutes with `M_n`,
and `repairedCommClass` coincides with the non-commuting Theorem 1 inner compatibility class. When
`c ≠ 1`, any family `𝒱` containing `c • 1` with `V > 0`, `1 + V⁻¹ - (c • 1)⁻¹ > 0`, and uniform
`fFactor (c • 1) V ≤ exp(o(n))` satisfies both the commuting Theorem 2 hypotheses and
`LRTRateClass` / `MinimaxRateClass` (whereas the outer equality Eq. (99) fails at
`c = 2` by `theorem_1_outer_and_example_1_refuted`). -/
theorem example_1_commuting_coincidence {n : ℕ} {c b : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef ∧
    (∀ V : Matrix (Fin n) (Fin n) ℝ, Commute (c • (1 : Matrix (Fin n) (Fin n) ℝ)) V) ∧
    repairedCommClass (c • (1 : Matrix (Fin n) (Fin n) ℝ)) b =
      { V | V.PosDef ∧ (1 + V⁻¹ - (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).PosDef ∧
        fFactor (c • (1 : Matrix (Fin n) (Fin n) ℝ)) V ≤ b } := by
  have hcomm : ∀ V : Matrix (Fin n) (Fin n) ℝ,
      Commute (c • (1 : Matrix (Fin n) (Fin n) ℝ)) V := fun V ↦ by
    rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  refine ⟨Matrix.PosDef.one.smul hc, hcomm, Set.ext fun V ↦ ?_⟩
  rw [repairedCommClass_def]
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, _, h3, h4⟩ ↦ ⟨h1, h3, h4⟩, fun ⟨h1, h3, h4⟩ ↦ ⟨h1, hcomm V, h3, h4⟩⟩

/-- **Example 1 inner equivalence under scalar covariance**: for `0 < c`, `c ≠ 1`, and `0 < α < 1`,
`{c I_n}` satisfies `AssumptionI` and `AssumptionII`, every `V` commutes with `c I_n`, and any
compatible family `𝒱` with `c I_n ∈ 𝒱 n` and `fFactor (c I_n) V ≤ exp(o(n))` achieves
`LRTRateClass` and `MinimaxRateClass`. -/
theorem example_1_inner_rateClass {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c)
    (hne : c ≠ 1) {𝒱 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)}
    (hmem : ∀ n, c • (1 : Matrix (Fin n) (Fin n) ℝ) ∈ 𝒱 n)
    (hcompat : ∀ n, ∀ V ∈ 𝒱 n, V.PosDef ∧
      (1 + V⁻¹ - (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).PosDef)
    (hf : ∀ δ > 0, ∀ᶠ n in atTop, ∀ V ∈ 𝒱 n,
      fFactor (c • (1 : Matrix (Fin n) (Fin n) ℝ)) V ≤ Real.exp (δ * (n : ℝ))) :
    AssumptionI (fun (_ : Unit) n ↦ c • (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ ↦ klScalarDiv c) ∧
    AssumptionII (fun n ↦ {c • (1 : Matrix (Fin n) (Fin n) ℝ)}) ∧
    LRTRateClass α (fun n ↦ c • (1 : Matrix (Fin n) (Fin n) ℝ)) 𝒱
      (fun n ↦ acceptRegion (c • (1 : Matrix (Fin n) (Fin n) ℝ))
        (klDivOne (c • (1 : Matrix (Fin n) (Fin n) ℝ)) -
          mu0 α (c • (1 : Matrix (Fin n) (Fin n) ℝ)))) ∧
    MinimaxRateClass α (fun n ↦ c • (1 : Matrix (Fin n) (Fin n) ℝ)) 𝒱 := by
  have hI := assumptionI_singleton_smul_one hc hne
  have hII := assumptionII_singleton_smul_one hc
  obtain ⟨hLRT, hMM⟩ := theorem_1_inner_bound hα0 hα1 hI hII hmem hcompat hf
  exact ⟨hI, hII, hLRT, hMM⟩

/-! ### 5. Joint non-vacuity witness for all literal-statement refutations -/

/-- Explicit joint non-vacuity witness instantiating `α = 1 / 4` and an explicit level-`α` LRT
threshold sequence `γ` satisfying every standing hypothesis across all literal-statement
refutations. -/
theorem outerCounterexamples_nonvacuity :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ γ : ℕ → ℝ,
      (∀ n, falseAlarmProb (acceptRegion (scalarCounterexampleM n) (γ n)) ≤ α) ∧
      ¬ LRTRateClass α scalarCounterexampleM
        (fun n ↦ {scalarCounterexampleM n, scalarCounterexampleV n})
        (fun n ↦ acceptRegion (scalarCounterexampleM n) (γ n)) ∧
      MinimaxRateClass α scalarCounterexampleM
        (fun n ↦ {scalarCounterexampleM n, scalarCounterexampleV n}) ∧
      LRTRateClass α diagCounterexampleM
        (fun n ↦ {diagCounterexampleM n, diagCounterexampleV n})
        (fun n ↦ acceptRegion (diagCounterexampleM n)
          (klDivOne (diagCounterexampleM n) - mu0 α (diagCounterexampleM n))) ∧
      (∀ n ≥ 2, ((1 / 2 : ℝ) • nonconvexSeqV1 n + (1 / 2 : ℝ) • nonconvexSeqV2 n).PosDef ∧
        ¬ (1 + ((1 / 2 : ℝ) • nonconvexSeqV1 n + (1 / 2 : ℝ) • nonconvexSeqV2 n)⁻¹ -
          (nonconvexSeqM0 n)⁻¹).PosDef) ∧
      AssumptionI (fun b : Bool ↦ fun n ↦ if b then litThm2M n else litThm2V n)
        (fun b ↦ if b then klScalarDiv 10 else klScalarDiv 2) ∧
      AssumptionII (fun n ↦ {litThm2M n, litThm2V n}) ∧
      ¬ MinimaxRateClass α litThm2M (fun n ↦ {litThm2M n, litThm2V n}) ∧
      -(klScalarDiv 2) / 2 ≠ -(klScalarDiv 4) / 2 := by
  have hα0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hα1 : (1 / 4 : ℝ) < 1 := by norm_num
  let γ : ℕ → ℝ := fun n ↦
    klDivOne (scalarCounterexampleM n) - mu0 (1 / 4) (scalarCounterexampleM n)
  have hγ : ∀ n, falseAlarmProb (acceptRegion (scalarCounterexampleM n) (γ n)) ≤ 1 / 4 := fun n ↦
    falseAlarmProb_acceptRegion_mu0_le hα0 hα1 (scalarCounterexampleM n)
  obtain ⟨_, _, _, hmm1, hlrt1, _⟩ := theorem_1_outer_and_example_1_refuted hα0 hα1
  obtain ⟨_, _, _, hlrt2, _, _⟩ := theorem_1_reverse_lrt_inclusion_refuted hα0 hα1
  obtain ⟨_, _, _, _, _, hrem3⟩ := remark_3_convexHull_refuted
  obtain ⟨hI_t2, hII_t2, _, hmm_t2⟩ := literal_theorem_2_refuted hα0 hα1
  obtain ⟨_, _, _, _, _, _, _, _, hneq_p1⟩ := literal_proposition_1_refuted hα0 hα1
  exact ⟨1 / 4, hα0, hα1, γ, hγ, hlrt1 γ hγ, hmm1, hlrt2,
    fun n hn ↦ ⟨(hrem3 n hn).2.1, (hrem3 n hn).2.2.1⟩, hI_t2, hII_t2, hmm_t2, hneq_p1⟩

end Papers.arxiv_2104_06355

end
