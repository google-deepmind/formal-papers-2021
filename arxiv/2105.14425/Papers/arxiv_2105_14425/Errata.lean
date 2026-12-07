module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erich Cavalcanti, "Feynman Amplitudes in Periodically Compactified Spaces -- Spin 0",
arXiv:2105.14425 (v2), https://arxiv.org/abs/2105.14425, DOI: 10.1103/PhysRevD.104.085019.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2105_14425.ExamplesBall1

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FinCases
import Papers.arxiv_2105_14425.ParametricRepresentation

/-!
# Counterexamples for Compiled Source Discrepancies

Formal, compiling genuine-carrier counterexamples under all standing hypotheses of
`arXiv:2105.14425v2` demonstrating each mathematical error identified in the compiled LaTeX
source `CompactifiedParametricRepresentation.tex`:

1. **Near-dimensional-reduction rounding (``, lines 460–463)**:
   For `L ≥ 2` with non-diagonal loop matrix `M(u)` (`ball1Graph`, `u = ![8, 2, 8, 2, 10]`,
   single-source `np = ![1, 0, 0]`, or sectorized `(s, t)`), componentwise rounding
   `Z̃_α = M⁻¹ B̃_α - round(M⁻¹ B̃_α) ∈ [-1/2, 1/2]^L` does not guarantee that `w = 0` minimizes
   `(w - Z̃_α)ᵀ M (w - Z̃_α)` (`erratum1_rounding_shift_not_minimizer`,
   `erratum1_barred_rounding_shift_not_minimizer`).
2. **Unsummed index `α` and product split (``, lines 468–480 and
   ``, lines 486–501)**:
   For `d ≥ 2` (`fishGraph`, `d = 2`), splitting `∏_α ∑_{w_α}` into zero-mode product plus
   nonzero-mode product omits mixed zero/nonzero modes (`erratum2_naive_product_split_lt`),
   retaining an unsummed `α₀` inside the joint sum diverges
   (`not_summable_nearRedDim_unsummed_alpha`), and restricting to a single compactified direction
   underestimates the true amplitude (`erratum2_single_direction_lt_amplitude`).
3. **Omitted `Ū^{D/2}` denominator in near-bulk Bessel-K term (``,
   lines 644–653)**:
   For `L ≥ 2` (`ball1Graph`, `Dnc = 1, d = 2`), `0 < Ū(t) < 1/2` on `(0, 1)^4`, so omitting
   `Ū(t)^{D/2}` from the denominator of the Bessel-K series term produces a strictly smaller
   integral than `nearBulkAmplitude` (`erratum3_nearBulk_missing_barredU_lt`).
4. **Ball-1 `(s, t)` coordinate typos (``, lines 722, 730, 738)**:
   Concrete evaluation at `s = 1`, `t = ![1/2, 1/2, 1/2, 1/2] ∈ unitCube 4` separates the written
   formulas from `symanzikV_ball1Graph_sectorCoord`, `loopMatrix_ball1Graph_sectorCoord`, and
   `adjugateLoopMatrix_ball1Graph_sectorCoord` (`erratum4_ball1_V_sectorCoord_ne`,
   `erratum4_ball1_M_sectorCoord_ne`, `erratum4_ball1_A_sectorCoord_ne`).

## Main declarations

- `Papers.arxiv_2105_14425.erratum1_rounding_shift_not_minimizer`,
  `Papers.arxiv_2105_14425.erratum1_barred_rounding_shift_not_minimizer`
- `Papers.arxiv_2105_14425.erratum2_naive_product_split_lt`,
  `Papers.arxiv_2105_14425.not_summable_nearRedDim_unsummed_alpha`,
  `Papers.arxiv_2105_14425.erratum2_single_direction_lt_amplitude`
- `Papers.arxiv_2105_14425.erratum3_nearBulk_missing_barredU_lt`
- `Papers.arxiv_2105_14425.erratum4_ball1_V_sectorCoord_ne`,
  `Papers.arxiv_2105_14425.erratum4_ball1_M_sectorCoord_ne`,
  `Papers.arxiv_2105_14425.erratum4_ball1_A_sectorCoord_ne`

## Source correspondence

`CompactifiedParametricRepresentation.tex` (`arXiv:2105.14425v2`),
lines 460–463, 468–501, 644–655, 722, 730, 738.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2105_14425

/-! ### 1. Componentwise Rounding Failure for `L ≥ 2` (`Sec:NearRedDim`, lines 460–463) -/

private lemma round_eq_of_abs_sub_lt_half {x : ℝ} {z : ℤ} (h : |x - (z : ℝ)| < 1 / 2) :
    round x = z := by
  have hr : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
  have hlt_real : |(round x : ℝ) - (z : ℝ)| < 1 := by
    calc |(round x : ℝ) - (z : ℝ)|
        = |(x - (z : ℝ)) - (x - (round x : ℝ))| := by ring_nf
      _ ≤ |x - (z : ℝ)| + |x - (round x : ℝ)| := abs_sub _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add_of_lt_of_le h hr
      _ = 1 := by norm_num
  have hlt_int : |round x - z| < 1 := by
    rw [← Int.cast_lt (R := ℝ), Int.cast_abs, Int.cast_sub, Int.cast_one]
    exact hlt_real
  rcases abs_lt.mp hlt_int with ⟨h1, h2⟩
  omega

/-- **Erratum 1 (`Sec:NearRedDim`, lines 460–463)**: on `ball1Graph` (`L = 2`) with positive
Schwinger parameters `u = ![8, 2, 8, 2, 10]` and single-source external Matsubara mode
`np = ![1, 0, 0]`, componentwise rounding gives `Z̃ = ![2/5, -2/5] ∈ [-1/2, 1/2]²`, yet
`w = ![1, 0]` achieves a strictly smaller quadratic value (`28/5 < 48/5`) than `w = 0`, and
correspondingly `w' = ![1, 1]` achieves a strictly smaller `nearRedDimObjective` than
`w₀ = ![0, 1]`. -/
theorem erratum1_rounding_shift_not_minimizer :
    let u : Fin 5 → ℝ := ![8, 2, 8, 2, 10]
    let np : Fin 3 → ℤ := ![1, 0, 0]
    let w : Fin 2 → ℤ := ![1, 0]
    (∀ i, 0 < u i) ∧
      nearRedDimShift ball1Graph u np = ![2 / 5, -2 / 5] ∧
      (∀ ℓ, nearRedDimShift ball1Graph u np ℓ ∈ Icc (-1 / 2 : ℝ) (1 / 2)) ∧
      dotProduct ((fun ℓ ↦ (w ℓ : ℝ)) - nearRedDimShift ball1Graph u np)
          (loopMatrix ball1Graph u *ᵥ
            ((fun ℓ ↦ (w ℓ : ℝ)) - nearRedDimShift ball1Graph u np)) <
        dotProduct (nearRedDimShift ball1Graph u np)
          (loopMatrix ball1Graph u *ᵥ nearRedDimShift ball1Graph u np) ∧
      nearRedDimObjective ball1Graph u np ![1, 1] <
        nearRedDimObjective ball1Graph u np ![0, 1] := by
  intro u np w
  have hu : ∀ i, 0 < u i := fun i ↦ by fin_cases i <;> norm_num [u]
  have hM : loopMatrix ball1Graph u = Matrix.of ![![20, -10], ![-10, 20]] := by
    rw [loopMatrix_ball1Graph]
    ext ℓ₁ ℓ₂
    fin_cases ℓ₁ <;> fin_cases ℓ₂ <;> simp [u] <;> norm_num
  have hB : loopLinearVec ball1Graph u (fun v ↦ (np v : ℝ)) = ![2, 8] := by
    have hnp : (fun v : Fin 3 ↦ (np v : ℝ)) = ![(1 : ℝ), 0, 0] := by
      ext v; fin_cases v <;> simp [np]
    rw [hnp, loopLinearVec_ball1Graph]
    ext ℓ; fin_cases ℓ <;> simp [u]
  have hMx : loopMatrix ball1Graph u *ᵥ ![2 / 5, 3 / 5] = ![2, 8] := by
    rw [hM]
    ext ℓ; fin_cases ℓ <;> simp [Matrix.mulVec, dotProduct] <;> norm_num
  have hinv_b : (loopMatrix ball1Graph u)⁻¹ *ᵥ ![2, 8] = ![2 / 5, 3 / 5] := by
    have hdet : (loopMatrix ball1Graph u).det ≠ 0 := (loopMatrix_det_pos ball1Graph hu).ne'
    have hmul := congrArg ((loopMatrix ball1Graph u)⁻¹ *ᵥ ·) hMx
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit hdet),
      Matrix.one_mulVec] at hmul
    exact hmul.symm
  have hshift : nearRedDimShift ball1Graph u np = ![2 / 5, -2 / 5] := by
    ext ℓ
    rw [nearRedDimShift_def, hB, hinv_b]
    fin_cases ℓ
    · have hr0 : round (2 / 5 : ℝ) = 0 :=
        round_eq_of_abs_sub_lt_half (by norm_num)
      simp [hr0]
    · have hr1 : round (3 / 5 : ℝ) = 1 :=
        round_eq_of_abs_sub_lt_half (by norm_num)
      simp [hr1]; norm_num
  have hIcc : ∀ ℓ, nearRedDimShift ball1Graph u np ℓ ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    intro ℓ; rw [hshift]; fin_cases ℓ <;> simp <;> norm_num
  have hq_w :
      dotProduct ((fun ℓ ↦ (w ℓ : ℝ)) - nearRedDimShift ball1Graph u np)
          (loopMatrix ball1Graph u *ᵥ
            ((fun ℓ ↦ (w ℓ : ℝ)) - nearRedDimShift ball1Graph u np)) = 28 / 5 := by
    rw [hshift, hM]
    simp [w, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  have hq_0 :
      dotProduct (nearRedDimShift ball1Graph u np)
          (loopMatrix ball1Graph u *ᵥ nearRedDimShift ball1Graph u np) = 48 / 5 := by
    rw [hshift, hM]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  have hobj_lt : nearRedDimObjective ball1Graph u np ![1, 1] <
      nearRedDimObjective ball1Graph u np ![0, 1] := by
    have hdiff_0 : (fun ℓ : Fin 2 ↦ ((![0, 1] : Fin 2 → ℤ) ℓ : ℝ) -
        ((loopMatrix ball1Graph u)⁻¹ *ᵥ loopLinearVec ball1Graph u (fun v ↦ (np v : ℝ))) ℓ) =
        ![-2 / 5, 2 / 5] := by
      rw [hB, hinv_b]; ext ℓ; fin_cases ℓ <;> simp <;> norm_num
    have hdiff_1 : (fun ℓ : Fin 2 ↦ ((![1, 1] : Fin 2 → ℤ) ℓ : ℝ) -
        ((loopMatrix ball1Graph u)⁻¹ *ᵥ loopLinearVec ball1Graph u (fun v ↦ (np v : ℝ))) ℓ) =
        ![3 / 5, 2 / 5] := by
      rw [hB, hinv_b]; ext ℓ; fin_cases ℓ <;> simp <;> norm_num
    rw [nearRedDimObjective_def, nearRedDimObjective_def, hdiff_0, hdiff_1, hM]
    have hq1 : dotProduct (![3 / 5, 2 / 5] : Fin 2 → ℝ)
        (Matrix.of ![![20, -10], ![-10, 20]] *ᵥ ![3 / 5, 2 / 5]) = 28 / 5 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
    have hq0' : dotProduct (![-2 / 5, 2 / 5] : Fin 2 → ℝ)
        (Matrix.of ![![20, -10], ![-10, 20]] *ᵥ ![-2 / 5, 2 / 5]) = 48 / 5 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
    rw [hq1, hq0']
    linarith
  exact ⟨hu, hshift, hIcc, by linarith, hobj_lt⟩

/-- **Erratum 1 (sectorized form)**: at `t = ![2/3, 9/10, 5/9, 4/5] ∈ unitCube 4` on
`ball1Graph`, `barredZtilde` equals `![2/5, -2/5]`, yet `w = ![1, 0]` achieves a strictly smaller
quadratic form against `barredM` than `w = 0` (`14/75 < 24/75`). -/
theorem erratum1_barred_rounding_shift_not_minimizer :
    let t : Fin 4 → ℝ := ![2 / 3, 9 / 10, 5 / 9, 4 / 5]
    let np : Fin 3 → ℤ := ![1, 0, 0]
    let w : Fin 2 → ℤ := ![1, 0]
    t ∈ unitCube 4 ∧
      barredZtilde (rfl : 2 + 3 = 4 + 1) ball1Graph np t = ![2 / 5, -2 / 5] ∧
      dotProduct ((fun ℓ ↦ (w ℓ : ℝ)) - barredZtilde (rfl : 2 + 3 = 4 + 1) ball1Graph np t)
          (barredM (rfl : 2 + 3 = 4 + 1) ball1Graph t *ᵥ
            ((fun ℓ ↦ (w ℓ : ℝ)) - barredZtilde (rfl : 2 + 3 = 4 + 1) ball1Graph np t)) <
        dotProduct (barredZtilde (rfl : 2 + 3 = 4 + 1) ball1Graph np t)
          (barredM (rfl : 2 + 3 = 4 + 1) ball1Graph t *ᵥ
            barredZtilde (rfl : 2 + 3 = 4 + 1) ball1Graph np t) := by
  intro t np w
  have ht : t ∈ unitCube 4 := by
    rw [mem_unitCube]
    intro i; fin_cases i <;> simp [t] <;> norm_num
  have hsc : sectorCoord 4 30 t = ![8, 2, 8, 2, 10] := by
    have h0 : sectorCoord 4 30 t 0 = 8 := by
      simp [sectorCoord_succ, sectorCoord_zero, Fin.snoc, t]; norm_num
    have h1 : sectorCoord 4 30 t 1 = 2 := by
      simp [sectorCoord_succ, Fin.snoc, t]; norm_num
    have h2 : sectorCoord 4 30 t 2 = 8 := by
      simp [sectorCoord_succ, Fin.snoc, t]; norm_num
    have h3 : sectorCoord 4 30 t 3 = 2 := by
      simp [sectorCoord_succ, Fin.snoc, t]; norm_num
    have h4 : sectorCoord 4 30 t 4 = 10 := by
      simp [sectorCoord_succ, Fin.snoc, t]; norm_num
    ext i
    fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4
  obtain ⟨_, hsh, _, hq_lt, _⟩ := erratum1_rounding_shift_not_minimizer
  have hZ : barredZtilde (rfl : 2 + 3 = 4 + 1) ball1Graph np t = ![2 / 5, -2 / 5] := by
    rw [← nearRedDimShift_sectorCoord (rfl : 2 + 3 = 4 + 1) ball1Graph
      (by norm_num : (0 : ℝ) < 30) ht np]
    change nearRedDimShift ball1Graph (sectorCoord 4 30 t) np = ![2 / 5, -2 / 5]
    rw [hsc]
    exact hsh
  have hM30 : loopMatrix ball1Graph (sectorCoord 4 30 t) =
      (30 : ℝ) • barredM (rfl : 2 + 3 = 4 + 1) ball1Graph t := by
    change loopMatrix ball1Graph (fun i ↦ sectorCoord 4 30 t (Fin.cast rfl i)) = _
    exact loopMatrix_sectorCoord (rfl : 2 + 3 = 4 + 1) ball1Graph 30 t
  have hq_w_scale :
      dotProduct ((fun ℓ ↦ (w ℓ : ℝ)) - barredZtilde (rfl : 2 + 3 = 4 + 1) ball1Graph np t)
          (barredM (rfl : 2 + 3 = 4 + 1) ball1Graph t *ᵥ
            ((fun ℓ ↦ (w ℓ : ℝ)) - barredZtilde (rfl : 2 + 3 = 4 + 1) ball1Graph np t)) =
        (1 / 30 : ℝ) * dotProduct
            ((fun ℓ ↦ (w ℓ : ℝ)) - nearRedDimShift ball1Graph ![8, 2, 8, 2, 10] np)
            (loopMatrix ball1Graph ![8, 2, 8, 2, 10] *ᵥ
              ((fun ℓ ↦ (w ℓ : ℝ)) - nearRedDimShift ball1Graph ![8, 2, 8, 2, 10] np)) := by
    rw [hZ, hsh, ← hsc, hM30, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  have hq_0_scale :
      dotProduct (barredZtilde (rfl : 2 + 3 = 4 + 1) ball1Graph np t)
          (barredM (rfl : 2 + 3 = 4 + 1) ball1Graph t *ᵥ
            barredZtilde (rfl : 2 + 3 = 4 + 1) ball1Graph np t) =
        (1 / 30 : ℝ) * dotProduct (nearRedDimShift ball1Graph ![8, 2, 8, 2, 10] np)
            (loopMatrix ball1Graph ![8, 2, 8, 2, 10] *ᵥ
              nearRedDimShift ball1Graph ![8, 2, 8, 2, 10] np) := by
    rw [hZ, hsh, ← hsc, hM30, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  refine ⟨ht, hZ, ?_⟩
  rw [hq_w_scale, hq_0_scale]
  exact mul_lt_mul_of_pos_left hq_lt (by norm_num)

/-! ### 2. Unsummed Index `α` and Product Split (`Sec:NearRedDim`, lines 468–501) -/

private lemma summable_fish_one_d_nonzero (Lα : ℝ) (hLα : 0 < Lα) (u : Fin 2 → ℝ)
    (hu : ∀ i, 0 < u i) :
    Summable fun w : {w : Fin 1 → ℤ // w ≠ 0} ↦
      Real.exp (-(4 * Real.pi ^ 2 / Lα ^ 2) *
        dotProduct (fun ℓ ↦ (w.1 ℓ : ℝ)) (loopMatrix fishGraph u *ᵥ fun ℓ ↦ (w.1 ℓ : ℝ))) := by
  have hu_mem : u ∈ posOrthant 2 := mem_posOrthant.mpr hu
  have hs := (summable_compactifiedLoopSum fishGraph hu_mem hLα 0).subtype
    (fun w : Fin 1 → ℤ ↦ w ≠ 0)
  refine hs.congr fun w ↦ ?_
  have hq : (fun v : Fin 1 ↦ ((0 : Fin 1 → ℤ) v : ℝ)) = 0 := funext fun _ ↦ Int.cast_zero
  rw [Function.comp_apply, hq, loopLinearVec_def, Matrix.mulVec_zero, Matrix.mulVec_zero,
    Matrix.mulVec_zero]
  simp only [Pi.zero_apply, sub_zero]

private lemma fish_nonzero_one_d_sum_pos (u : Fin 2 → ℝ) (hu : ∀ i, 0 < u i) :
    0 < ∑' w : {w : Fin 1 → ℤ // w ≠ 0},
      Real.exp (-(4 * Real.pi ^ 2 / (1 : ℝ) ^ 2) *
        dotProduct (fun ℓ ↦ (w.1 ℓ : ℝ)) (loopMatrix fishGraph u *ᵥ fun ℓ ↦ (w.1 ℓ : ℝ))) := by
  have hs := summable_fish_one_d_nonzero 1 one_pos u hu
  let w₁ : {w : Fin 1 → ℤ // w ≠ 0} :=
    ⟨(![1] : Fin 1 → ℤ), fun h ↦ by have := congrFun h 0; simp at this⟩
  exact lt_of_lt_of_le (Real.exp_pos _) (hs.le_tsum w₁ fun _ _ ↦ (Real.exp_pos _).le)

/-- **Erratum 2a (`Sec:NearRedDim`, Eqs. 468–480)**: for `d = 2` on `fishGraph`
(`Llen = ![1, 1]`, `np = 0`), splitting the product `∏_α ∑_{w_α}` into
`∏_α f_α(0) + ∏_α ∑'_{w_α ≠ 0} f_α(w_α)` drops the mixed `w_0 = 0, w_1 ≠ 0` and
`w_0 ≠ 0, w_1 = 0` terms, making the split strictly smaller than
`compactifiedSimplifiedIntegrand` on all of `posOrthant 2`. -/
theorem erratum2_naive_product_split_lt {u : Fin 2 → ℝ} (hu : u ∈ posOrthant 2) :
    let mass : Fin 2 → ℝ := ![1, 1]
    let Llen : Fin 2 → ℝ := ![1, 1]
    let prefactor : ℝ :=
      (1 : ℝ) * (Real.exp (- ∑ i : Fin 2, u i * (mass i) ^ 2) / (4 * Real.pi) ^ (1 * 1 / 2 : ℝ)) *
        (Real.exp (- (symanzikV fishGraph u (0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) /
          symanzikU fishGraph u)) / (symanzikU fishGraph u) ^ ((1 : ℝ) / 2))
    let pureNonzeroProd : ℝ := prefactor * ∏ α : Fin 2,
      ((1 / (Llen α) ^ 1) * ∑' w : {w : Fin 1 → ℤ // w ≠ 0},
        Real.exp (-(4 * Real.pi ^ 2 / (Llen α) ^ 2) *
          dotProduct (fun ℓ ↦ (w.1 ℓ : ℝ))
            (loopMatrix fishGraph u *ᵥ fun ℓ ↦ (w.1 ℓ : ℝ))))
    nearRedDimLeadingIntegrand 1 1 fishGraph mass Llen 0 0 u + pureNonzeroProd <
      compactifiedSimplifiedIntegrand 1 1 fishGraph mass Llen 0 0 u := by
  intro mass Llen prefactor pureNonzeroProd
  have hu_pos : ∀ i, 0 < u i := mem_posOrthant.mp hu
  let Z₁ : ℝ := ∑' w : {w : Fin 1 → ℤ // w ≠ 0},
    Real.exp (-(4 * Real.pi ^ 2 / (1 : ℝ) ^ 2) *
      dotProduct (fun ℓ ↦ (w.1 ℓ : ℝ)) (loopMatrix fishGraph u *ᵥ fun ℓ ↦ (w.1 ℓ : ℝ)))
  have hZ₁_pos : 0 < Z₁ := fish_nonzero_one_d_sum_pos u hu_pos
  have hq0 : (fun v : Fin 1 ↦ ((0 : Fin 1 → ℤ) v : ℝ)) = 0 := funext fun _ ↦ Int.cast_zero
  have hB0 : loopLinearVec fishGraph u (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := by
    rw [show (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 from rfl, loopLinearVec_def,
      Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hfull_eq : ∀ α : Fin 2,
      (∑' w : Fin 1 → ℤ,
        Real.exp (-(4 * Real.pi ^ 2 / (Llen α) ^ 2) *
          dotProduct
            (fun ℓ ↦ (w ℓ : ℝ) -
              ((loopMatrix fishGraph u)⁻¹ *ᵥ loopLinearVec fishGraph u (fun _ ↦ (0 : ℝ))) ℓ)
            (loopMatrix fishGraph u *ᵥ
              fun ℓ ↦ (w ℓ : ℝ) -
                ((loopMatrix fishGraph u)⁻¹ *ᵥ
                  loopLinearVec fishGraph u (fun _ ↦ (0 : ℝ))) ℓ))) = 1 + Z₁ := by
    intro α
    have hL : Llen α = 1 := by fin_cases α <;> rfl
    have hs : Summable fun w : Fin 1 → ℤ ↦
        Real.exp (-(4 * Real.pi ^ 2 / (1 : ℝ) ^ 2) *
          dotProduct (fun ℓ ↦ (w ℓ : ℝ)) (loopMatrix fishGraph u *ᵥ fun ℓ ↦ (w ℓ : ℝ))) := by
      have hs0 := summable_compactifiedLoopSum fishGraph hu one_pos (0 : Fin 1 → ℤ)
      refine hs0.congr fun w ↦ ?_
      rw [hq0, loopLinearVec_def, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
      simp only [Pi.zero_apply, sub_zero]
    rw [hL]
    have hcongr : (fun w : Fin 1 → ℤ ↦
        Real.exp (-(4 * Real.pi ^ 2 / (1 : ℝ) ^ 2) *
          dotProduct
            (fun ℓ ↦ (w ℓ : ℝ) -
              ((loopMatrix fishGraph u)⁻¹ *ᵥ loopLinearVec fishGraph u (fun _ ↦ (0 : ℝ))) ℓ)
            (loopMatrix fishGraph u *ᵥ
              fun ℓ ↦ (w ℓ : ℝ) -
                ((loopMatrix fishGraph u)⁻¹ *ᵥ
                  loopLinearVec fishGraph u (fun _ ↦ (0 : ℝ))) ℓ))) =
        fun w : Fin 1 → ℤ ↦ Real.exp (-(4 * Real.pi ^ 2 / (1 : ℝ) ^ 2) *
          dotProduct (fun ℓ ↦ (w ℓ : ℝ)) (loopMatrix fishGraph u *ᵥ fun ℓ ↦ (w ℓ : ℝ))) := by
      ext w; simp [hB0]
    rw [hcongr, ← hs.tsum_subtype_add_tsum_subtype_compl ({0} : Set (Fin 1 → ℤ))]
    congr 1
    rw [tsum_eq_single (⟨0, Set.mem_singleton 0⟩ : ↑({0} : Set (Fin 1 → ℤ)))
      (fun w hw ↦ False.elim (hw (Subtype.ext w.2)))]
    simp
  have hfull_prod : compactifiedSimplifiedIntegrand 1 1 fishGraph mass Llen 0 0 u =
      prefactor * (1 + Z₁) ^ 2 := by
    rw [compactifiedSimplifiedIntegrand_def]
    have hV0 :
        symanzikV fishGraph u
            (fullExternalMomentum Llen (0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) 0) =
          symanzikV fishGraph u (0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) := by
      rw [symanzikV_fullExternalMomentum]
      simp [symanzikV_def]
    rw [hV0]
    simp only [Fin.prod_univ_two, hfull_eq, Pi.zero_apply, Int.cast_zero]
    have hL0 : Llen 0 = 1 := rfl
    have hL1 : Llen 1 = 1 := rfl
    rw [hL0, hL1]
    dsimp only [prefactor]
    simp only [Nat.cast_one, pow_one, mul_one, one_mul, div_one]
    ring
  have hlead_eq : nearRedDimLeadingIntegrand 1 1 fishGraph mass Llen 0 0 u = prefactor * 1 := by
    rw [nearRedDimLeadingIntegrand_def]
    have hV0 :
        symanzikV fishGraph u
            (fullExternalMomentum Llen (0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) 0) =
          symanzikV fishGraph u (0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) := by
      rw [symanzikV_fullExternalMomentum]
      simp [symanzikV_def]
    have hsh0 : nearRedDimShift fishGraph u 0 = 0 := by
      ext ℓ
      rw [nearRedDimShift_def, hq0, loopLinearVec_def, Matrix.mulVec_zero, Matrix.mulVec_zero,
        Matrix.mulVec_zero]
      simp
    rw [hV0]
    simp only [Fin.prod_univ_two, Pi.zero_apply, hsh0, Matrix.mulVec_zero, dotProduct_zero,
      mul_zero, Real.exp_zero, mul_one]
    have hL0 : Llen 0 = 1 := rfl
    have hL1 : Llen 1 = 1 := rfl
    rw [hL0, hL1]
    dsimp only [prefactor]
    simp only [Nat.cast_one, pow_one, mul_one, one_mul, div_one]
  have hnz_eq : pureNonzeroProd = prefactor * Z₁ ^ 2 := by
    dsimp only [pureNonzeroProd]
    simp only [Fin.prod_univ_two]
    have hL0 : Llen 0 = 1 := rfl
    have hL1 : Llen 1 = 1 := rfl
    rw [hL0, hL1]
    change prefactor * ((1 / (1 : ℝ) ^ 1 * Z₁) * (1 / (1 : ℝ) ^ 1 * Z₁)) = prefactor * Z₁ ^ 2
    ring
  have hpref_pos : 0 < prefactor := by
    dsimp only [prefactor]
    have hU : symanzikU fishGraph u = u 0 + u 1 := symanzikU_fishGraph fun i ↦ (hu_pos i).ne'
    have hU_pos : 0 < symanzikU fishGraph u := by rw [hU]; linarith [hu_pos 0, hu_pos 1]
    positivity
  rw [hlead_eq, hnz_eq, hfull_prod]
  nlinarith

/-- **Erratum 2b (``, lines 496–499)**: for `d = 2` (`fishGraph`,
`Dnc = 1`), retaining an unsummed single direction `α₀ : Fin 2` inside the joint nonzero series
over `{w : Fin 2 → Fin 1 → ℤ // w ≠ 0}` is not even summable, since every vector with
`w α₀ = 0` and `w α₁ ≠ 0` produces the exact same positive constant term. -/
theorem not_summable_nearRedDim_unsummed_alpha (α₀ : Fin 2) :
    let mass : Fin 2 → ℝ := ![1, 1]
    let Llen : Fin 2 → ℝ := ![1, 1]
    let t : Fin 1 → ℝ := ![1 / 2]
    let ν : ℝ := ((1 + 1 : ℕ) : ℝ) - (1 : ℝ) * (1 : ℝ) / 2
    ¬ Summable fun w : {w : Fin 2 → Fin 1 → ℤ // w ≠ 0} ↦
      1 / (barredMassSq mass t +
        barredV fishGraph
          (fullExternalMomentum Llen (0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) 0) t /
          barredU fishGraph t +
        dotProduct
          ((fun ℓ ↦ matsubaraFreq (Llen α₀) (w.1 α₀ ℓ)) - barredZ rfl fishGraph (Llen α₀) 0 t)
          (barredM rfl fishGraph t *ᵥ
            ((fun ℓ ↦ matsubaraFreq (Llen α₀) (w.1 α₀ ℓ)) -
              barredZ rfl fishGraph (Llen α₀) 0 t))) ^ ν := by
  intro mass Llen t ν hsum
  have ht : t ∈ unitCube 1 := by
    rw [mem_unitCube]; intro i; fin_cases i; simp [t]; norm_num
  have hV :
      barredV fishGraph (fullExternalMomentum Llen (0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) 0) t =
        0 := by
    rw [barredV_def, symanzikV_fullExternalMomentum]
    simp [symanzikV_def]
  have hM : barredMassSq mass t = 1 := by
    rw [show mass = fun _ ↦ (1 : ℝ) from by ext i; fin_cases i <;> rfl, barredMassSq_const]
    norm_num
  have hZ : barredZ rfl fishGraph (Llen α₀) 0 t = 0 := by
    have hq : (fun v : Fin 1 ↦ ((0 : Fin 1 → ℤ) v : ℝ)) = 0 := funext fun _ ↦ Int.cast_zero
    ext ℓ
    rw [barredZ_def, barredZtilde_def, nearRedDimShift_def, hq, loopLinearVec_def,
      Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
    simp
  have htend : Tendsto (fun w : {w : Fin 2 → Fin 1 → ℤ // w ≠ 0} ↦
      1 / (barredMassSq mass t +
        barredV fishGraph
          (fullExternalMomentum Llen (0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) 0) t /
          barredU fishGraph t +
        dotProduct
          ((fun ℓ ↦ matsubaraFreq (Llen α₀) (w.1 α₀ ℓ)) - barredZ rfl fishGraph (Llen α₀) 0 t)
          (barredM rfl fishGraph t *ᵥ
            ((fun ℓ ↦ matsubaraFreq (Llen α₀) (w.1 α₀ ℓ)) -
              barredZ rfl fishGraph (Llen α₀) 0 t))) ^ ν) cofinite (nhds 0) :=
    hsum.tendsto_cofinite_zero
  let α₁ : Fin 2 := if α₀ = 0 then 1 else 0
  have hne_α : α₁ ≠ α₀ := by fin_cases α₀ <;> decide
  let emb : ℕ → {w : Fin 2 → Fin 1 → ℤ // w ≠ 0} := fun k ↦
    ⟨fun α _ ↦ if α = α₁ then (k + 1 : ℤ) else 0, fun h0 ↦ by
      have hk : ((k + 1 : ℤ) : ℤ) = 0 := by simpa [α₁] using congrFun (congrFun h0 α₁) 0
      omega⟩
  have hemb_inj : Function.Injective emb := by
    intro k₁ k₂ h
    have hk : ((k₁ + 1 : ℤ) : ℤ) = ((k₂ + 1 : ℤ) : ℤ) := by
      have := congrArg (fun x ↦ x.1 α₁ 0) h
      simpa [emb] using this
    omega
  have htend' : Tendsto ((fun w : {w : Fin 2 → Fin 1 → ℤ // w ≠ 0} ↦
      1 / (barredMassSq mass t +
        barredV fishGraph
          (fullExternalMomentum Llen (0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) 0) t /
          barredU fishGraph t +
        dotProduct
          ((fun ℓ ↦ matsubaraFreq (Llen α₀) (w.1 α₀ ℓ)) - barredZ rfl fishGraph (Llen α₀) 0 t)
          (barredM rfl fishGraph t *ᵥ
            ((fun ℓ ↦ matsubaraFreq (Llen α₀) (w.1 α₀ ℓ)) -
              barredZ rfl fishGraph (Llen α₀) 0 t))) ^ ν) ∘ emb) atTop (nhds 0) :=
    Nat.cofinite_eq_atTop ▸ (htend.comp hemb_inj.tendsto_cofinite)
  have hcomp : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 0) := by
    refine htend'.congr fun k ↦ ?_
    have hwa : (fun ℓ : Fin 1 ↦ matsubaraFreq (Llen α₀) ((emb k).1 α₀ ℓ)) = 0 := by
      ext ℓ; simp [emb, hne_α.symm]
    simp only [Function.comp_def, hM, hV, zero_div, add_zero, hwa, hZ, sub_zero,
      Matrix.mulVec_zero, dotProduct_zero, Real.one_rpow, div_one]
  exact one_ne_zero (tendsto_const_nhds_iff.mp hcomp)

/-- **Erratum 2c (``, lines 496–499)**: even if the nonzero sum is
restricted to a single compactified direction `α₀ : Fin 2` (`w : {v : Fin 1 → ℤ // v ≠ 0}`), the
resulting single-direction Epstein-zeta series omits the second direction's modes and mixed modes,
yielding an angular integrand strictly smaller than `nearRedDimAngularIntegrand` and a strictly
smaller amplitude than `compactifiedSimplifiedAmplitude`. -/
theorem erratum2_single_direction_lt_amplitude :
    let mass : Fin 2 → ℝ := ![1, 1]
    let Llen : Fin 2 → ℝ := ![1, 1]
    let ν : ℝ := (2 : ℝ) - (1 : ℝ) * (1 : ℝ) / 2
    let singleDirTerm (t : Fin 1 → ℝ) : ℝ :=
      (1 / (∏ α : Fin 2, Llen α) ^ 1) * (1 : ℝ) * sectorJacobian 1 t *
        (Real.Gamma ν / ((4 * Real.pi) ^ ((1 : ℝ) * 1 / 2) *
          (barredU fishGraph t) ^ ((1 : ℝ) / 2))) *
        ∑' v : {v : Fin 1 → ℤ // v ≠ 0},
          1 / (barredMassSq mass t +
            barredV fishGraph
              (fullExternalMomentum Llen (0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) 0) t /
              barredU fishGraph t +
            dotProduct (fun ℓ ↦ matsubaraFreq (Llen 0) (v.1 ℓ))
              (barredM rfl fishGraph t *ᵥ fun ℓ ↦ matsubaraFreq (Llen 0) (v.1 ℓ))) ^ ν
    (∀ t ∈ unitCube 1,
      nearRedDimZeroTerm 1 rfl 1 fishGraph mass Llen 0 0 t + singleDirTerm t <
        nearRedDimAngularIntegrand 1 rfl 1 fishGraph mass Llen 0 0 t) ∧
      (∫ t in unitCube 1,
          nearRedDimZeroTerm 1 rfl 1 fishGraph mass Llen 0 0 t + singleDirTerm t) <
        compactifiedSimplifiedAmplitude 1 1 fishGraph mass Llen 0 0 := by
  intro mass Llen ν singleDirTerm
  have hmass : ∀ i, 0 < mass i := fun i ↦ by fin_cases i <;> norm_num [mass]
  have hLlen : ∀ α, 0 < Llen α := fun α ↦ by fin_cases α <;> norm_num [Llen]
  have hD : ((1 + 2 : ℕ) : ℝ) / 2 < 2 := by norm_num
  have hν : ((1 + 2 : ℕ) : ℝ) * (1 : ℕ) / 2 < ((1 : ℕ) + 1 : ℝ) := by norm_num
  have hint := integrableOn_compactifiedSimplifiedIntegrand_fishGraph 1 1 hmass hLlen 0 0 hD
  have hamp := compactifiedSimplifiedAmplitude_eq_integral_nearRedDimAngularIntegrand 1 rfl 1
    fishGraph isTrailingSpanningTree_fishGraph hmass hLlen 0 0 hν hint
  have hang_int := integrableOn_nearRedDimAngularIntegrand 1 rfl 1 fishGraph
    isTrailingSpanningTree_fishGraph hmass hLlen 0 0 hν hint
  have hZ0_pos (t : Fin 1 → ℝ) (α : Fin 2) : barredZ rfl fishGraph (Llen α) 0 t = 0 := by
    have hq : (fun v : Fin 1 ↦ ((0 : Fin 1 → ℤ) v : ℝ)) = 0 := funext fun _ ↦ Int.cast_zero
    ext ℓ
    rw [barredZ_def, barredZtilde_def, nearRedDimShift_def, hq, loopLinearVec_def,
      Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
    simp
  let ι : {v : Fin 1 → ℤ // v ≠ 0} → {w : Fin 2 → Fin 1 → ℤ // w ≠ 0} := fun v ↦
    ⟨fun α ↦ if α = 0 then v.1 else 0, fun h0 ↦ v.2 (by
      have := congrFun h0 0; simpa using this)⟩
  have hι_inj : Function.Injective ι := by
    intro v₁ v₂ h
    exact Subtype.ext (by have := congrArg (fun x ↦ x.1 0) h; simpa [ι] using this)
  let wExtra : {w : Fin 2 → Fin 1 → ℤ // w ≠ 0} :=
    ⟨fun α _ ↦ if α = 1 then (1 : ℤ) else 0, fun h0 ↦ by
      have := congrFun (congrFun h0 1) 0; simp at this⟩
  have hwExtra_not_mem : wExtra ∉ Set.range ι := by
    rintro ⟨v, hv⟩
    have := congrFun (congrArg (fun x ↦ x.1 1) hv) 0
    simp [ι, wExtra] at this
  have hterm_pt (t : Fin 1 → ℝ) (ht : t ∈ unitCube 1) :
      nearRedDimZeroTerm 1 rfl 1 fishGraph mass Llen 0 0 t + singleDirTerm t <
        nearRedDimAngularIntegrand 1 rfl 1 fishGraph mass Llen 0 0 t := by
    rw [nearRedDimAngularIntegrand_def, add_lt_add_iff_left]
    have hsum_full := summable_nearRedDimSeriesTerm 1 rfl fishGraph isTrailingSpanningTree_fishGraph
      hmass hLlen 0 0 hν ht
    have hpref_pos :
        0 < (1 / (∏ α : Fin 2, Llen α) ^ 1) * (1 : ℝ) * sectorJacobian 1 t *
          (Real.Gamma ν / ((4 * Real.pi) ^ ((1 : ℝ) * 1 / 2) *
            (barredU fishGraph t) ^ ((1 : ℝ) / 2))) := by
      have hU : 0 < barredU fishGraph t := by rw [barredU_fishGraph ht]; positivity
      have hJ : sectorJacobian 1 t = 1 := by simp [sectorJacobian_def]
      have hG : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos (by norm_num [ν])
      have hL : ∏ α : Fin 2, Llen α = 1 := by simp [Llen]
      rw [hJ, hL]; positivity
    let f : {w : Fin 2 → Fin 1 → ℤ // w ≠ 0} → ℝ := fun w ↦
      1 / (barredMassSq (fun i ↦ mass (Fin.cast rfl i)) t +
        barredV fishGraph
          (fullExternalMomentum Llen (0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) 0) t /
          barredU fishGraph t +
        ∑ α : Fin 2,
          dotProduct
            ((fun ℓ ↦ matsubaraFreq (Llen α) (w.1 α ℓ)) - barredZ rfl fishGraph (Llen α) 0 t)
            (barredM rfl fishGraph t *ᵥ
              ((fun ℓ ↦ matsubaraFreq (Llen α) (w.1 α ℓ)) -
                barredZ rfl fishGraph (Llen α) 0 t))) ^ ν
    have hcastU : barredU (castEdges (rfl : 1 + 1 = 1 + 1) fishGraph) t = barredU fishGraph t := by
      rw [barredU_def, barredU_def, symanzikU_castEdges]; rfl
    have hcastV : barredV (castEdges (rfl : 1 + 1 = 1 + 1) fishGraph)
        (fullExternalMomentum Llen (0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) 0) t =
        barredV fishGraph
          (fullExternalMomentum Llen (0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) 0) t := by
      rw [barredV_def, barredV_def, symanzikV_castEdges]; rfl
    have hnu_eq : ((1 : ℕ) + 1 : ℝ) - ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / 2 = ν := by
      norm_num [ν]
    have hsum_f : Summable f := by
      refine hsum_full.congr fun w ↦ ?_
      dsimp only [f]
      rw [hcastU, hcastV, hnu_eq]
      rfl
    have hf_pos : ∀ w, 0 < f w := fun w ↦ by
      have ha := barredMassSq_add_barredV_div_barredU_pos (Dnc := 1) (rfl : 1 + 1 = 1 + 1) fishGraph
        isTrailingSpanningTree_fishGraph hmass Llen 0 0 ht
      rw [hcastU, hcastV] at ha
      have hM_pd : (barredM rfl fishGraph t).PosDef := by
        rw [barredM_def]
        exact posDef_loopMatrix fishGraph (unitSectorCoord_pos 1 (mem_unitCube.mp ht))
      have hq : 0 ≤ ∑ α : Fin 2, dotProduct
          ((fun ℓ ↦ matsubaraFreq (Llen α) (w.1 α ℓ)) - barredZ rfl fishGraph (Llen α) 0 t)
          (barredM rfl fishGraph t *ᵥ
            ((fun ℓ ↦ matsubaraFreq (Llen α) (w.1 α ℓ)) -
              barredZ rfl fishGraph (Llen α) 0 t)) := by
        refine Finset.sum_nonneg fun α _ ↦ ?_
        by_cases hx : (fun ℓ ↦ matsubaraFreq (Llen α) (w.1 α ℓ)) -
            barredZ rfl fishGraph (Llen α) 0 t = 0
        · rw [hx, Matrix.mulVec_zero, dotProduct_zero]
        · exact (hM_pd.dotProduct_mulVec_pos hx).le
      exact div_pos one_pos (Real.rpow_pos_of_pos (by linarith) _)
    have hcomp_eq : ∀ v : {v : Fin 1 → ℤ // v ≠ 0},
        1 / (barredMassSq mass t +
          barredV fishGraph
            (fullExternalMomentum Llen (0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) 0) t /
            barredU fishGraph t +
          dotProduct (fun ℓ ↦ matsubaraFreq (Llen 0) (v.1 ℓ))
            (barredM rfl fishGraph t *ᵥ fun ℓ ↦ matsubaraFreq (Llen 0) (v.1 ℓ))) ^ ν =
          f (ι v) := fun v ↦ by
      dsimp only [f, ι]
      have h0 := hZ0_pos t 0
      have h1 := hZ0_pos t 1
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Fin.sum_univ_two, ↓reduceIte, h10, Pi.zero_apply, h0, h1, sub_zero]
      have hfr0 : (fun _ : Fin 1 ↦ matsubaraFreq (Llen 1) (0 : ℤ)) = 0 := by
        ext ℓ; simp
      rw [hfr0, Matrix.mulVec_zero, dotProduct_zero, add_zero]
      rfl
    have hsingle_lt : (∑' v : {v : Fin 1 → ℤ // v ≠ 0}, f (ι v)) < ∑' w, f w := by
      have hsum_diff : (∑' w, f w) =
          (∑' w : Set.range ι, f w.1) + ∑' w : ↑(Set.range ι)ᶜ, f w.1 :=
        (hsum_f.tsum_subtype_add_tsum_subtype_compl (Set.range ι)).symm
      have hrange_eq : (∑' v, f (ι v)) = ∑' w : Set.range ι, f w.1 :=
        (Equiv.ofInjective ι hι_inj).tsum_eq (fun w : Set.range ι ↦ f w.1)
      rw [hsum_diff, hrange_eq]
      have hcompl_sum : Summable (fun w : ↑(Set.range ι)ᶜ ↦ f w.1) :=
        hsum_f.comp_injective Subtype.val_injective
      have hlt_0 : 0 < ∑' w : ↑(Set.range ι)ᶜ, f w.1 :=
        lt_of_lt_of_le (hf_pos wExtra)
          (hcompl_sum.le_tsum ⟨wExtra, hwExtra_not_mem⟩ fun _ _ ↦ (hf_pos _).le)
      linarith
    have hmatch :
        (1 / (∏ α : Fin 2, Llen α) ^ 1) * (1 : ℝ) * sectorJacobian 1 t *
          (Real.Gamma ν / ((4 * Real.pi) ^ ((1 : ℝ) * 1 / 2) *
            (barredU fishGraph t) ^ ((1 : ℝ) / 2))) *
          ∑' v : {v : Fin 1 → ℤ // v ≠ 0}, f (ι v) = singleDirTerm t := by
      dsimp only [singleDirTerm]
      congr 1; exact tsum_congr fun v ↦ (hcomp_eq v).symm
    have heq_s : (1 / (∏ α : Fin 2, Llen α) ^ 1) * (1 : ℝ) * sectorJacobian 1 t *
        (Real.Gamma ν / ((4 * Real.pi) ^ ((1 : ℝ) * 1 / 2) *
          (barredU fishGraph t) ^ ((1 : ℝ) / 2))) *
        ∑' w, f w = nearRedDimSeriesTerm 1 rfl 1 fishGraph mass Llen 0 0 t := by
      rw [nearRedDimSeriesTerm_def, hcastU, hcastV, hnu_eq]
      congr 1
      norm_num
    rw [← hmatch, ← heq_s]
    exact mul_lt_mul_of_pos_left hsingle_lt hpref_pos
  let cSingle : ℝ :=
    (Real.Gamma ν / (4 * Real.pi) ^ ((1 : ℝ) * 1 / 2)) *
      ((1 / (1 : ℝ) ^ ν) + ∑' v : {v : Fin 1 → ℤ // v ≠ 0},
        1 / (1 + (matsubaraFreq 1 (v.1 0)) ^ 2) ^ ν)
  let cFull : ℝ :=
    (Real.Gamma ν / (4 * Real.pi) ^ ((1 : ℝ) * 1 / 2)) *
      ((1 / (1 : ℝ) ^ ν) + ∑' w : {w : Fin 2 → Fin 1 → ℤ // w ≠ 0},
        1 / (1 + ∑ α : Fin 2, (matsubaraFreq 1 (w.1 α 0)) ^ 2) ^ ν)
  have hsingle_const : ∀ t ∈ unitCube 1,
      nearRedDimZeroTerm 1 rfl 1 fishGraph mass Llen 0 0 t + singleDirTerm t = cSingle := by
    intro t ht
    have hU : barredU fishGraph t = 1 := barredU_fishGraph ht
    have hU_cast : barredU (castEdges (rfl : 1 + 1 = 1 + 1) fishGraph) t = 1 := by
      rw [barredU_def, symanzikU_castEdges]; exact hU
    have hV :
        barredV fishGraph (fullExternalMomentum Llen (0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) 0) t =
          0 := by
      rw [barredV_def, symanzikV_fullExternalMomentum]; simp [symanzikV_def]
    have hV_cast :
        barredV (castEdges (rfl : 1 + 1 = 1 + 1) fishGraph)
            (fullExternalMomentum Llen (0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) 0) t =
          0 := by
      rw [barredV_def, symanzikV_castEdges, symanzikV_fullExternalMomentum]
      simp [symanzikV_def]
    have hMsq : barredMassSq (fun i ↦ mass (Fin.cast rfl i)) t = 1 := by
      rw [show (fun i : Fin 2 ↦ mass (Fin.cast rfl i)) = fun _ ↦ (1 : ℝ) from by
          ext i; fin_cases i <;> rfl, barredMassSq_const]
      norm_num
    have hMsq' : barredMassSq mass t = 1 := by
      rw [show mass = fun _ ↦ (1 : ℝ) from by ext i; fin_cases i <;> rfl, barredMassSq_const]
      norm_num
    have hM : barredM rfl fishGraph t = Matrix.of ![![1]] := barredM_fishGraph t
    have hJ : sectorJacobian 1 t = 1 := by simp [sectorJacobian_def]
    have hL : ∏ α : Fin 2, Llen α = 1 := by simp [Llen]
    rw [nearRedDimZeroTerm_def]
    dsimp only [singleDirTerm, cSingle]
    simp only [Pi.zero_apply, hZ0_pos t]
    rw [hU_cast, hU, hV_cast, hV, hMsq, hMsq', hM, hJ, hL]
    have hquad_v (v : {v : Fin 1 → ℤ // v ≠ 0}) :
        dotProduct (fun ℓ ↦ matsubaraFreq (Llen 0) (v.1 ℓ))
          (Matrix.of ![![(1 : ℝ)]] *ᵥ fun ℓ ↦ matsubaraFreq (Llen 0) (v.1 ℓ)) =
          (matsubaraFreq 1 (v.1 0)) ^ 2 := by
      have hL0 : Llen 0 = 1 := rfl
      rw [hL0]
      simp [dotProduct, Matrix.mulVec]
      ring
    simp_rw [hquad_v]
    simp only [Fin.sum_univ_two, Matrix.mulVec_zero, dotProduct_zero, add_zero,
      Real.one_rpow, mul_one, div_one, pow_one, one_div]
    norm_num [ν]
    ring
  have hfull_const : ∀ t ∈ unitCube 1,
      nearRedDimAngularIntegrand 1 rfl 1 fishGraph mass Llen 0 0 t = cFull := by
    intro t ht
    have hU : barredU (castEdges (rfl : 1 + 1 = 1 + 1) fishGraph) t = 1 := by
      rw [barredU_def, symanzikU_castEdges]; exact barredU_fishGraph ht
    have hV :
        barredV (castEdges (rfl : 1 + 1 = 1 + 1) fishGraph)
            (fullExternalMomentum Llen (0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) 0) t =
          0 := by
      rw [barredV_def, symanzikV_castEdges, symanzikV_fullExternalMomentum]
      simp [symanzikV_def]
    have hMsq : barredMassSq (fun i ↦ mass (Fin.cast rfl i)) t = 1 := by
      rw [show (fun i : Fin 2 ↦ mass (Fin.cast rfl i)) = fun _ ↦ (1 : ℝ) from by
          ext i; fin_cases i <;> rfl, barredMassSq_const]
      norm_num
    have hM : barredM rfl fishGraph t = Matrix.of ![![1]] := barredM_fishGraph t
    have hJ : sectorJacobian 1 t = 1 := by simp [sectorJacobian_def]
    have hL : ∏ α : Fin 2, Llen α = 1 := by simp [Llen]
    rw [nearRedDimAngularIntegrand_def, nearRedDimZeroTerm_def, nearRedDimSeriesTerm_def]
    dsimp only [cFull]
    simp only [Pi.zero_apply, hZ0_pos t]
    rw [hU, hV, hMsq, hM, hJ, hL]
    have hquad_w (w : {w : Fin 2 → Fin 1 → ℤ // w ≠ 0}) (α : Fin 2) :
        dotProduct
          ((fun ℓ ↦ matsubaraFreq (Llen α) (w.1 α ℓ)) - (0 : Fin 1 → ℝ))
          (Matrix.of ![![(1 : ℝ)]] *ᵥ
            ((fun ℓ ↦ matsubaraFreq (Llen α) (w.1 α ℓ)) - (0 : Fin 1 → ℝ))) =
          (matsubaraFreq 1 (w.1 α 0)) ^ 2 := by
      have hLa : Llen α = 1 := by fin_cases α <;> rfl
      rw [hLa]
      simp [dotProduct, Matrix.mulVec]
      ring
    simp only [Fin.sum_univ_two, hquad_w, Matrix.mulVec_zero, dotProduct_zero, add_zero,
      Real.one_rpow, mul_one, div_one, pow_one, one_div]
    norm_num [ν]
    ring
  have ht_half : (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∈ unitCube 1 := by
    rw [mem_unitCube]; intro i; simp; norm_num
  have hc_lt : cSingle < cFull := by
    rw [← hsingle_const _ ht_half, ← hfull_const _ ht_half]
    exact hterm_pt _ ht_half
  have hvol : volume.real (unitCube 1) = 1 := by
    let eu : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
    have heu_mp : MeasurePreserving eu volume volume := volume_preserving_funUnique (Fin 1) ℝ
    have heu_pre : eu ⁻¹' Ioo (0 : ℝ) 1 = unitCube 1 := by
      ext t
      simp only [mem_preimage, mem_unitCube, eu, MeasurableEquiv.funUnique_apply]
      exact ⟨fun h i ↦ by fin_cases i; exact h, fun h ↦ h 0⟩
    rw [← heu_pre, Measure.real_def,
      heu_mp.measure_preimage (measurableSet_Ioo.nullMeasurableSet), Real.volume_Ioo]
    norm_num
  have hint_single :
      (∫ t in unitCube 1, nearRedDimZeroTerm 1 rfl 1 fishGraph mass Llen 0 0 t +
        singleDirTerm t) = cSingle := by
    rw [setIntegral_congr_fun (measurableSet_unitCube 1) hsingle_const, setIntegral_const,
      hvol, smul_eq_mul, one_mul]
  have hint_full :
      (∫ t in unitCube 1, nearRedDimAngularIntegrand 1 rfl 1 fishGraph mass Llen 0 0 t) =
        cFull := by
    rw [setIntegral_congr_fun (measurableSet_unitCube 1) hfull_const, setIntegral_const,
      hvol, smul_eq_mul, one_mul]
  refine ⟨hterm_pt, ?_⟩
  rw [hamp, hint_single, hint_full]
  exact hc_lt

/-! ### 3. Omitted `Ū^{D/2}` Denominator in `` (lines 644–653) -/

private lemma barredU_ball1Graph_lt_half {t : Fin 4 → ℝ} (ht : t ∈ unitCube 4) :
    barredU ball1Graph t < 1 / 2 := by
  let u : Fin 5 → ℝ := unitSectorCoord 4 t
  have hu : ∀ i, 0 < u i := unitSectorCoord_pos 4 (mem_unitCube.mp ht)
  have hsum : ∑ i : Fin 5, u i = 1 := sum_unitSectorCoord 4 t
  have hsum' : u 0 + u 1 + u 2 + u 3 + u 4 = 1 := by
    simpa [Fin.sum_univ_five] using hsum
  have hU_eq : barredU ball1Graph t =
      u 4 * (u 0 + u 1 + u 2 + u 3) + (u 0 + u 3) * (u 1 + u 2) := by
    rw [barredU_def, symanzikU_ball1Graph fun i ↦ (hu i).ne']
  have hsq : 0 < u 4 ^ 2 + (u 0 + u 3) ^ 2 + (u 1 + u 2) ^ 2 := by
    positivity [hu 4]
  nlinarith

private def ball1BesselQuad (t : Fin 4 → ℝ) (w : {w : Fin 2 → Fin 2 → ℤ // w ≠ 0}) : ℝ :=
  ∑ α : Fin 2, ((![1, 1] : Fin 2 → ℝ) α) ^ 2 *
    dotProduct (fun ℓ ↦ (w.1 α ℓ : ℝ))
      (barredA (rfl : 2 + 3 = 4 + 1) ball1Graph t *ᵥ fun ℓ ↦ (w.1 α ℓ : ℝ))

private def ball1BesselSummand (t : Fin 4 → ℝ) (w : {w : Fin 2 → Fin 2 → ℤ // w ≠ 0}) : ℝ :=
  (ball1BesselQuad t w / (4 * barredU ball1Graph t * 1)) ^ ((2 : ℝ) / 2) *
    Real.besselK 2 (Real.sqrt (ball1BesselQuad t w / barredU ball1Graph t) * Real.sqrt 1)

private lemma ball1_fullExtMom_zero :
    fullExternalMomentum (![1, 1] : Fin 2 → ℝ) (0 : Fin 3 → EuclideanSpace ℝ (Fin 1)) 0 = 0 := by
  ext v μ
  rcases μ with μ | α <;> simp [fullExternalMomentum_def]

private lemma barredU_castEdges_ball1 (t : Fin 4 → ℝ) :
    barredU (castEdges (rfl : 2 + 3 = 4 + 1) ball1Graph) t = barredU ball1Graph t := by
  rw [barredU_def, barredU_def, symanzikU_castEdges]
  rfl

private lemma barredV_ball1_zero (t : Fin 4 → ℝ) :
    barredV ball1Graph
        (fullExternalMomentum (![1, 1] : Fin 2 → ℝ) (0 : Fin 3 → EuclideanSpace ℝ (Fin 1)) 0)
        t = 0 := by
  rw [ball1_fullExtMom_zero, barredV_def, symanzikV_def]
  simp

private lemma barredV_castEdges_ball1 (t : Fin 4 → ℝ) :
    barredV (castEdges (rfl : 2 + 3 = 4 + 1) ball1Graph)
        (fullExternalMomentum (![1, 1] : Fin 2 → ℝ) (0 : Fin 3 → EuclideanSpace ℝ (Fin 1)) 0)
        t = 0 := by
  rw [ball1_fullExtMom_zero, barredV_def, symanzikV_castEdges, symanzikV_def]
  simp

private lemma barredMassSq_ball1_one (t : Fin 4 → ℝ) :
    barredMassSq (fun _ : Fin 5 ↦ (1 : ℝ)) t = 1 := by
  rw [barredMassSq_const]
  norm_num

private lemma barredBtilde_ball1_zero (t : Fin 4 → ℝ) (α : Fin 2) :
    barredBtilde (rfl : 2 + 3 = 4 + 1) ball1Graph ((0 : Fin 2 → Fin 3 → ℤ) α) t = 0 := by
  have hq : (fun v : Fin 3 ↦ (((0 : Fin 2 → Fin 3 → ℤ) α v : ℝ))) = 0 :=
    funext fun _ ↦ Int.cast_zero
  rw [barredBtilde_def, hq, loopLinearVec_def, Matrix.mulVec_zero, Matrix.mulVec_zero]

private lemma ball1BesselQuad_pos {t : Fin 4 → ℝ} (ht : t ∈ unitCube 4)
    (w : {w : Fin 2 → Fin 2 → ℤ // w ≠ 0}) : 0 < ball1BesselQuad t w := by
  have hU_pos : 0 < barredU (castEdges (rfl : 2 + 3 = 4 + 1) ball1Graph) t :=
    barredU_castEdges_pos (rfl : 2 + 3 = 4 + 1) ball1Graph isTrailingSpanningTree_ball1Graph
      (mem_unitCube.mp ht)
  have hMinv : (barredM (rfl : 2 + 3 = 4 + 1) ball1Graph t)⁻¹.PosDef :=
    (posDef_barredM (rfl : 2 + 3 = 4 + 1) ball1Graph (mem_unitCube.mp ht)).inv
  have hA_eq : barredA (rfl : 2 + 3 = 4 + 1) ball1Graph t =
      barredU (castEdges (rfl : 2 + 3 = 4 + 1) ball1Graph) t •
        (barredM (rfl : 2 + 3 = 4 + 1) ball1Graph t)⁻¹ :=
    barredA_eq_barredU_smul_inv (rfl : 2 + 3 = 4 + 1) ball1Graph
      isTrailingSpanningTree_ball1Graph (mem_unitCube.mp ht)
  have hLlen : ∀ α : Fin 2, (0 : ℝ) < (![1, 1] : Fin 2 → ℝ) α := fun α ↦ by
    fin_cases α <;> norm_num
  have hw0 : ∃ α₀ : Fin 2, (fun ℓ ↦ (w.1 α₀ ℓ : ℝ)) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply w.2
    ext α ℓ
    exact Int.cast_eq_zero.mp (congrFun (hc α) ℓ)
  obtain ⟨α₀, hα₀⟩ := hw0
  dsimp only [ball1BesselQuad]
  simp_rw [hA_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine Finset.sum_pos' (fun α _ ↦ mul_nonneg (sq_nonneg _) (mul_nonneg hU_pos.le ?_))
    ⟨α₀, Finset.mem_univ _, mul_pos (sq_pos_of_pos (hLlen α₀))
      (mul_pos hU_pos (hMinv.dotProduct_mulVec_pos hα₀))⟩
  by_cases hx : (fun ℓ ↦ (w.1 α ℓ : ℝ)) = 0
  · simp [hx]
  · exact (hMinv.dotProduct_mulVec_pos hx).le

private lemma ball1BesselSummand_nonneg {t : Fin 4 → ℝ} (ht : t ∈ unitCube 4)
    (w : {w : Fin 2 → Fin 2 → ℤ // w ≠ 0}) : 0 ≤ ball1BesselSummand t w := by
  have hU : 0 < barredU ball1Graph t :=
    barredU_pos ball1Graph spanningTreeFinset_ball1Graph_nonempty (mem_unitCube.mp ht)
  have hQ : 0 < ball1BesselQuad t w := ball1BesselQuad_pos ht w
  have hK : 0 < Real.besselK 2
      (Real.sqrt (ball1BesselQuad t w / barredU ball1Graph t) * Real.sqrt 1) :=
    Real.besselK_pos _ (mul_pos (Real.sqrt_pos.mpr (div_pos hQ hU)) (Real.sqrt_pos.mpr one_pos))
  dsimp only [ball1BesselSummand]
  exact mul_nonneg (Real.rpow_nonneg (div_nonneg hQ.le (by positivity)) _) hK.le

private lemma nearBulkBesselSeriesTerm_ball1_eq_ofReal {t : Fin 4 → ℝ} (ht : t ∈ unitCube 4) :
    Summable (ball1BesselSummand t) ∧
      nearBulkBesselSeriesTerm 1 (rfl : 2 + 3 = 4 + 1) 1 ball1Graph (fun _ ↦ 1) ![1, 1] 0 0 t =
        (((2 * 1 * sectorJacobian 4 t /
            ((4 * Real.pi) ^ (((1 + 2 : ℕ) : ℝ) * (2 : ℝ) / 2) *
              (barredU ball1Graph t) ^ (((1 + 2 : ℕ) : ℝ) / 2))) *
          ∑' w : {w : Fin 2 → Fin 2 → ℤ // w ≠ 0}, ball1BesselSummand t w : ℝ) : ℂ) := by
  have hmass : ∀ i : Fin 5, (0 : ℝ) < (fun _ ↦ (1 : ℝ)) i := fun _ ↦ zero_lt_one
  have hLlen : ∀ α : Fin 2, (0 : ℝ) < (![1, 1] : Fin 2 → ℝ) α := fun α ↦ by
    fin_cases α <;> norm_num
  have hν : ((1 + 2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / 2 < ((4 : ℕ) + 1 : ℝ) := by norm_num
  have hs_c := summable_nearBulkBesselSeriesTerm 1 (m := 4) (rfl : 2 + 3 = 4 + 1) ball1Graph
    isTrailingSpanningTree_ball1Graph hmass hLlen 0 0 hν ht
  have hnu : ((4 : ℕ) + 1 : ℝ) - ((1 + 2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / 2 = 2 := by norm_num
  have hmass_cast :
      (fun i : Fin 5 ↦ (fun _ : Fin 5 ↦ (1 : ℝ)) (Fin.cast (rfl : 2 + 3 = 4 + 1).symm i)) =
        fun _ ↦ (1 : ℝ) := rfl
  have hsum_real : Summable (ball1BesselSummand t) := by
    refine (Complex.reCLM.summable hs_c).congr fun w ↦ ?_
    simp only [Complex.reCLM_apply, barredBtilde_ball1_zero, Matrix.mulVec_zero, dotProduct_zero,
      Finset.sum_const_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      Complex.ofReal_re, barredU_castEdges_ball1, barredV_castEdges_ball1, barredMassSq_ball1_one,
      zero_div, add_zero]
    dsimp only [ball1BesselSummand, ball1BesselQuad]
    rw [show (((4 : ℕ) : ℝ) + 1 - ((1 + 2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / 2) = 2 by norm_num]
  refine ⟨hsum_real, ?_⟩
  rw [nearBulkBesselSeriesTerm_def (m := 4), barredU_castEdges_ball1, hmass_cast,
    barredMassSq_ball1_one, barredV_castEdges_ball1, zero_div, add_zero, Complex.ofReal_mul,
    Complex.ofReal_tsum]
  congr 1
  refine tsum_congr fun w ↦ ?_
  simp only [barredBtilde_ball1_zero, Matrix.mulVec_zero, dotProduct_zero,
    Finset.sum_const_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  congr 1
  dsimp only [ball1BesselSummand, ball1BesselQuad]
  rw [show (((4 : ℕ) : ℝ) + 1 - ((1 + 2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / 2) = 2 by norm_num]

/-- **Erratum 3 (``, lines 644–653)**: on `ball1Graph` (`L = 2`) at
`Dnc = 1, d = 2`, `C_G = 1`, `mass = 1`, `Llen = ![1, 1]`, `p = 0, np = 0`, we have
`0 < Ū(t) < 1/2` throughout `(0, 1)^4`. Consequently, omitting `Ū(t)^{D/2}` from the denominator of
the finite-size Bessel-K term yields an integrable angular density whose `unitCube 4` integral is
strictly smaller in real part than `nearBulkAmplitude` (and `withDeltasAmplitude`). -/
theorem erratum3_nearBulk_missing_barredU_lt :
    let mass : Fin 5 → ℝ := fun _ ↦ 1
    let Llen : Fin 2 → ℝ := ![1, 1]
    let literalBesselTerm (t : Fin 4 → ℝ) : ℂ :=
      ((barredU ball1Graph t ^ (((1 + 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        nearBulkBesselSeriesTerm 1 (rfl : 2 + 3 = 4 + 1) 1 ball1Graph mass Llen 0 0 t
    let literalAngularIntegrand (t : Fin 4 → ℝ) : ℂ :=
      nearBulkZeroTerm 1 (rfl : 2 + 3 = 4 + 1) 1 ball1Graph mass Llen 0 0 t +
        literalBesselTerm t
    (∀ t ∈ unitCube 4, 0 < barredU ball1Graph t ∧ barredU ball1Graph t < 1 / 2) ∧
      IntegrableOn literalAngularIntegrand (unitCube 4) ∧
      (∫ t in unitCube 4, literalAngularIntegrand t).re <
        (nearBulkAmplitude 1 1 ball1Graph mass Llen 0 0).re ∧
      ∫ t in unitCube 4, literalAngularIntegrand t ≠
        (withDeltasAmplitude 1 1 ball1Graph mass Llen 0 0 : ℂ) := by
  intro mass Llen literalBesselTerm literalAngularIntegrand
  have hmass : ∀ i, 0 < mass i := fun _ ↦ zero_lt_one
  have hLlen : ∀ α, 0 < Llen α := fun α ↦ by fin_cases α <;> norm_num [Llen]
  have hD : ((1 + 2 : ℕ) : ℝ) / 2 < 2 := by norm_num
  have hν : ((1 + 2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / 2 < ((4 : ℕ) + 1 : ℝ) := by norm_num
  have hU_bds : ∀ t ∈ unitCube 4, 0 < barredU ball1Graph t ∧ barredU ball1Graph t < 1 / 2 :=
    fun t ht ↦ ⟨barredU_pos ball1Graph spanningTreeFinset_ball1Graph_nonempty (mem_unitCube.mp ht),
      barredU_ball1Graph_lt_half ht⟩
  have hamp_nb := nearBulkAmplitude_ball1Graph_eq_integral_angular 1 1 hmass hLlen 0 0 hD
  have hamp_wd := withDeltasAmplitude_ball1Graph_eq_integral_nearBulkAngularIntegrand
    1 1 hmass hLlen 0 0 hD
  have hint_pos := integrableOn_compactifiedSimplifiedIntegrand_ball1Graph 1 1 hmass hLlen 0 0 hD
  have hang_int := integrableOn_nearBulkAngularIntegrand 1 (m := 4) (rfl : 2 + 3 = 4 + 1) 1
    ball1Graph isTrailingSpanningTree_ball1Graph hmass hLlen 0 0 hν hint_pos
  have hZero_real : ∀ t ∈ unitCube 4,
      (nearBulkZeroTerm 1 (rfl : 2 + 3 = 4 + 1) 1 ball1Graph mass Llen 0 0 t).im = 0 ∧
      0 ≤ (nearBulkZeroTerm 1 (rfl : 2 + 3 = 4 + 1) 1 ball1Graph mass Llen 0 0 t).re := by
    intro t ht
    rw [nearBulkZeroTerm_def (m := 4), barredU_castEdges_ball1 t]
    refine ⟨Complex.ofReal_im _, ?_⟩
    have hU := (hU_bds t ht).1
    have hJ := sectorJacobian_pos ht
    have hnu : ((4 : ℕ) + 1 : ℝ) - ((1 + 2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / 2 = 2 := by norm_num
    have hG : 0 < Real.Gamma 2 := Real.Gamma_pos_of_pos (by norm_num)
    rw [hnu, barredMassSq_ball1_one t, barredV_castEdges_ball1 t, zero_div, add_zero,
      Complex.ofReal_re]
    positivity
  have hBessel_eq_ofReal : ∀ t ∈ unitCube 4,
      ∃ r : ℝ, 0 ≤ r ∧
        nearBulkBesselSeriesTerm 1 (rfl : 2 + 3 = 4 + 1) 1 ball1Graph mass Llen 0 0 t =
          (r : ℂ) := by
    intro t ht
    obtain ⟨_, heq⟩ := nearBulkBesselSeriesTerm_ball1_eq_ofReal ht
    have hU := (hU_bds t ht).1
    have hJ := sectorJacobian_pos ht
    refine ⟨_, mul_nonneg (by positivity) (tsum_nonneg fun w ↦ ball1BesselSummand_nonneg ht w),
      heq⟩
  let U₀ : (Fin 4 → ℝ) → ℝ := fun t ↦
    t 0 * (1 - t 0 + t 0 * t 1 * (1 - t 2 * t 3 - t 1 * (1 - t 2 * t 3) ^ 2))
  have hU₀_meas : Measurable U₀ := by fun_prop
  let Z₀ : (Fin 4 → ℝ) → ℂ := fun t ↦
    (((1 : ℝ) * sectorJacobian 4 t *
        (Real.Gamma 2 / ((4 * Real.pi) ^ (3 : ℝ) * (U₀ t) ^ ((3 : ℝ) / 2))) *
        (1 / (1 : ℝ) ^ (2 : ℝ)) : ℝ) : ℂ)
  have hJ_meas : Measurable (sectorJacobian 4) := by
    rw [show sectorJacobian 4 = fun t : Fin 4 → ℝ ↦ ∏ k : Fin 4, (t k) ^ (4 - 1 - k.1) from rfl]
    fun_prop
  have hZ₀_meas : Measurable Z₀ := by
    refine Complex.continuous_ofReal.measurable.comp ?_
    exact (((measurable_const.mul hJ_meas).mul
      (measurable_const.div (measurable_const.mul (hU₀_meas.pow_const _)))).mul
      measurable_const)
  have hZero_eq_Z₀ : ∀ t ∈ unitCube 4,
      nearBulkZeroTerm 1 (rfl : 2 + 3 = 4 + 1) 1 ball1Graph mass Llen 0 0 t = Z₀ t := by
    intro t ht
    rw [nearBulkZeroTerm_def (m := 4), barredU_castEdges_ball1 t, barredU_ball1Graph ht,
      barredMassSq_ball1_one t, barredV_castEdges_ball1 t, zero_div, add_zero]
    rw [show (((4 : ℕ) + 1 : ℝ) - ((1 + 2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / 2) = (2 : ℝ) by norm_num,
      show (((1 + 2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / 2) = (3 : ℝ) by norm_num,
      show (((1 + 2 : ℕ) : ℝ) / 2) = (3 : ℝ) / 2 by norm_num]
  have hZero_meas : AEStronglyMeasurable
      (nearBulkZeroTerm 1 (rfl : 2 + 3 = 4 + 1) 1 ball1Graph mass Llen 0 0)
      (volume.restrict (unitCube 4)) := by
    refine hZ₀_meas.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_unitCube 4)] with t ht
    exact (hZero_eq_Z₀ t ht).symm
  have hZero_int : IntegrableOn
      (nearBulkZeroTerm 1 (rfl : 2 + 3 = 4 + 1) 1 ball1Graph mass Llen 0 0) (unitCube 4) := by
    refine Integrable.mono hang_int hZero_meas ?_
    filter_upwards [ae_restrict_mem (measurableSet_unitCube 4)] with t ht
    obtain ⟨hz_im, hz_re⟩ := hZero_real t ht
    obtain ⟨r, hr_nn, hr_eq⟩ := hBessel_eq_ofReal t ht
    have hz_eq :
        nearBulkZeroTerm 1 (rfl : 2 + 3 = 4 + 1) 1 ball1Graph mass Llen 0 0 t =
          ((nearBulkZeroTerm 1 (rfl : 2 + 3 = 4 + 1) 1 ball1Graph mass Llen 0 0 t).re : ℂ) := by
      apply Complex.ext <;> simp [hz_im]
    have hang_eq :
        nearBulkAngularIntegrand 1 (rfl : 2 + 3 = 4 + 1) 1 ball1Graph mass Llen 0 0 t =
          (((nearBulkZeroTerm 1 (rfl : 2 + 3 = 4 + 1) 1 ball1Graph mass Llen 0 0 t).re +
            r : ℝ) : ℂ) := by
      rw [nearBulkAngularIntegrand_def, hr_eq, Complex.ofReal_add, ← hz_eq]
    rw [hz_eq, hang_eq, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hz_re,
      Real.norm_of_nonneg (add_nonneg hz_re hr_nn)]
    linarith
  have hBessel_int : IntegrableOn
      (nearBulkBesselSeriesTerm 1 (rfl : 2 + 3 = 4 + 1) 1 ball1Graph mass Llen 0 0)
      (unitCube 4) := by
    refine (hang_int.sub hZero_int).congr_fun (fun t _ ↦ ?_) (measurableSet_unitCube 4)
    dsimp only [Pi.sub_apply]
    rw [nearBulkAngularIntegrand_def, add_sub_cancel_left]
  have hU_pow_meas : AEStronglyMeasurable
      (fun t : Fin 4 → ℝ ↦ ((barredU ball1Graph t ^ (((1 + 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ))
      (volume.restrict (unitCube 4)) := by
    refine (Complex.continuous_ofReal.measurable.comp
      (hU₀_meas.pow_const (((1 + 2 : ℕ) : ℝ) / 2))).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_unitCube 4)] with t ht
    simp [barredU_ball1Graph ht, U₀]
  have hlitBessel_int : IntegrableOn literalBesselTerm (unitCube 4) := by
    refine Integrable.mono hBessel_int (hU_pow_meas.mul hBessel_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_unitCube 4)] with t ht
    dsimp only [literalBesselTerm]
    rw [norm_mul, Complex.norm_real]
    have hU_pos := (hU_bds t ht).1
    have hU_le1 : barredU ball1Graph t ^ (((1 + 2 : ℕ) : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one hU_pos.le (by linarith [(hU_bds t ht).2]) (by positivity)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hU_pos.le _)]
    exact mul_le_of_le_one_left (norm_nonneg _) hU_le1
  have hlit_int : IntegrableOn literalAngularIntegrand (unitCube 4) := hZero_int.add hlitBessel_int
  let diff : (Fin 4 → ℝ) → ℝ := fun t ↦
    (nearBulkAngularIntegrand 1 (rfl : 2 + 3 = 4 + 1) 1 ball1Graph mass Llen 0 0 t -
      literalAngularIntegrand t).re
  have hdiff_int : IntegrableOn diff (unitCube 4) :=
    Complex.reCLM.integrable_comp (hang_int.sub hlit_int)
  have hdiff_nn : ∀ t ∈ unitCube 4, 0 ≤ diff t := by
    intro t ht
    obtain ⟨r, hr_nn, hr_eq⟩ := hBessel_eq_ofReal t ht
    have hsub_eq :
        nearBulkAngularIntegrand 1 (rfl : 2 + 3 = 4 + 1) 1 ball1Graph mass Llen 0 0 t -
            literalAngularIntegrand t =
          (((1 - barredU ball1Graph t ^ (((1 + 2 : ℕ) : ℝ) / 2)) * r : ℝ) : ℂ) := by
      dsimp only [literalAngularIntegrand, literalBesselTerm]
      rw [nearBulkAngularIntegrand_def, hr_eq]
      push_cast; ring
    dsimp only [diff]
    rw [hsub_eq, Complex.ofReal_re]
    have hU_pos := (hU_bds t ht).1
    have hU_le1 : barredU ball1Graph t ^ (((1 + 2 : ℕ) : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one hU_pos.le (by linarith [(hU_bds t ht).2]) (by positivity)
    exact mul_nonneg (sub_nonneg.mpr hU_le1) hr_nn
  let B : Set (Fin 4 → ℝ) := Set.pi Set.univ fun _ : Fin 4 ↦ Ioo (1 / 4 : ℝ) (3 / 4)
  have hB_sub : B ⊆ unitCube 4 := by
    intro t ht
    rw [mem_unitCube]
    intro i
    have hi := ht i (Set.mem_univ i)
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hB_meas : MeasurableSet B := MeasurableSet.pi Set.countable_univ fun _ _ ↦ measurableSet_Ioo
  have hB_vol_eq : volume B = (ENNReal.ofReal (1 / 2 : ℝ)) ^ 4 := by
    simp only [B, volume_pi, Measure.pi_pi]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Real.volume_Ioo]
    norm_num
  have hB_ne_top : volume B ≠ ⊤ := by
    rw [hB_vol_eq]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hB_vol_pos : 0 < volume.real B := by
    rw [Measure.real_def, hB_vol_eq, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num)]
    positivity
  let c₀ : ℝ :=
    (1 / 2 : ℝ) * (2 * (1 / 4 : ℝ) ^ 6 / (4 * Real.pi) ^ 3) * ((1 / 8 : ℝ) * Real.besselK 2 50)
  have hc₀_pos : 0 < c₀ := by
    have hK := Real.besselK_pos 2 (by norm_num : (0 : ℝ) < 50)
    positivity
  let w₀ : {w : Fin 2 → Fin 2 → ℤ // w ≠ 0} :=
    ⟨![![1, 0], ![0, 0]], fun h ↦
      (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa using congrFun (congrFun h 0) 0)⟩
  have hdiff_B : ∀ t ∈ B, c₀ ≤ diff t := by
    intro t htB
    have ht : t ∈ unitCube 4 := hB_sub htB
    have hcoord : ∀ i : Fin 4, 1 / 4 < t i ∧ t i < 3 / 4 := fun i ↦ htB i (Set.mem_univ i)
    have hU_gt : (1 / 1024 : ℝ) < barredU ball1Graph t := by
      have hu := unitSectorCoord_pos 4 (mem_unitCube.mp ht)
      have h0 : 1 / 256 < unitSectorCoord 4 t 0 := by
        have ht0 := (hcoord 0).1
        have ht1 := (hcoord 1).1
        have ht2 := (hcoord 2).1
        have ht3 := (hcoord 3).1
        have heq0 : unitSectorCoord 4 t 0 = t 0 * t 1 * t 2 * t 3 := by
          simp [unitSectorCoord_def, sectorCoord_succ, sectorCoord_zero, Fin.snoc]
        rw [heq0]
        have hm1 : (1 / 4 : ℝ) * (1 / 4) < t 0 * t 1 := by nlinarith
        have hm2 : (1 / 16 : ℝ) * (1 / 4) < t 0 * t 1 * t 2 := by nlinarith
        have hm3 : (1 / 64 : ℝ) * (1 / 4) < t 0 * t 1 * t 2 * t 3 := by nlinarith
        linarith
      have h4 : 1 / 4 < unitSectorCoord 4 t 4 := by
        have ht0 := (hcoord 0).2
        have heq4 : unitSectorCoord 4 t 4 = 1 - t 0 := by
          simp [unitSectorCoord_def, sectorCoord_succ, Fin.snoc]
        rw [heq4]
        linarith
      rw [barredU_def, symanzikU_ball1Graph fun i ↦ (hu i).ne']
      have hp1 : 0 ≤ unitSectorCoord 4 t 4 *
          (unitSectorCoord 4 t 1 + unitSectorCoord 4 t 2 + unitSectorCoord 4 t 3) :=
        mul_nonneg (hu 4).le (by linarith [hu 1, hu 2, hu 3])
      have hp2 : 0 ≤ (unitSectorCoord 4 t 0 + unitSectorCoord 4 t 3) *
          (unitSectorCoord 4 t 1 + unitSectorCoord 4 t 2) :=
        mul_nonneg (by linarith [hu 0, hu 3]) (by linarith [hu 1, hu 2])
      nlinarith
    have hU_pos : 0 < barredU ball1Graph t := (hU_bds t ht).1
    have hU_lt : barredU ball1Graph t < 1 / 2 := (hU_bds t ht).2
    have hfactor1 : (1 / 2 : ℝ) ≤ 1 - barredU ball1Graph t ^ (((1 + 2 : ℕ) : ℝ) / 2) := by
      have hpow1 : barredU ball1Graph t ^ (((1 + 2 : ℕ) : ℝ) / 2) ≤
          (1 / 2 : ℝ) ^ (((1 + 2 : ℕ) : ℝ) / 2) :=
        Real.rpow_le_rpow hU_pos.le hU_lt.le (by positivity)
      have hpow2 : (1 / 2 : ℝ) ^ (((1 + 2 : ℕ) : ℝ) / 2) ≤ (1 / 2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      rw [Real.rpow_one] at hpow2
      linarith
    have hJ_ge : (1 / 4 : ℝ) ^ 6 ≤ sectorJacobian 4 t := by
      rw [sectorJacobian_def, Fin.prod_univ_four]
      have h0 : (1 / 4 : ℝ) ^ 3 ≤ t 0 ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (hcoord 0).1.le 3
      have h1 : (1 / 4 : ℝ) ^ 2 ≤ t 1 ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (hcoord 1).1.le 2
      have h2 : (1 / 4 : ℝ) ^ 1 ≤ t 2 ^ 1 :=
        pow_le_pow_left₀ (by norm_num) (hcoord 2).1.le 1
      have hp01 : (1 / 4 : ℝ) ^ 3 * (1 / 4) ^ 2 ≤ t 0 ^ 3 * t 1 ^ 2 :=
        mul_le_mul h0 h1 (by positivity) (by positivity)
      have hp012 : (1 / 4 : ℝ) ^ 5 * (1 / 4) ^ 1 ≤ t 0 ^ 3 * t 1 ^ 2 * t 2 ^ 1 :=
        mul_le_mul (by linarith) h2 (by positivity) (by positivity)
      calc (1 / 4 : ℝ) ^ 6 = ((1 / 4 : ℝ) ^ 5 * (1 / 4) ^ 1) * (t 3 ^ 0) := by simp; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right hp012 (by norm_num)
    have hU_pow_le1 : barredU ball1Graph t ^ (((1 + 2 : ℕ) : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one hU_pos.le (by linarith) (by positivity)
    have hpref_ge : 2 * (1 / 4 : ℝ) ^ 6 / (4 * Real.pi) ^ 3 ≤
        2 * 1 * sectorJacobian 4 t /
          ((4 * Real.pi) ^ (((1 + 2 : ℕ) : ℝ) * (2 : ℝ) / 2) *
            (barredU ball1Graph t) ^ (((1 + 2 : ℕ) : ℝ) / 2)) := by
      have hpi3 : ((4 * Real.pi) ^ (((1 + 2 : ℕ) : ℝ) * (2 : ℝ) / 2) : ℝ) = (4 * Real.pi) ^ 3 := by
        rw [show (((1 + 2 : ℕ) : ℝ) * (2 : ℝ) / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      have hU_rpow_pos : 0 < (barredU ball1Graph t) ^ (((1 + 2 : ℕ) : ℝ) / 2) :=
        Real.rpow_pos_of_pos hU_pos _
      have hden_le :
          (4 * Real.pi) ^ 3 * (barredU ball1Graph t) ^ (((1 + 2 : ℕ) : ℝ) / 2) ≤
            (4 * Real.pi) ^ 3 :=
        mul_le_of_le_one_right (by positivity) hU_pow_le1
      have hnum : 2 * (1 / 4 : ℝ) ^ 6 ≤ 2 * 1 * sectorJacobian 4 t := by linarith
      calc 2 * (1 / 4 : ℝ) ^ 6 / (4 * Real.pi) ^ 3
          ≤ (2 * 1 * sectorJacobian 4 t) / (4 * Real.pi) ^ 3 :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (2 * 1 * sectorJacobian 4 t) /
              ((4 * Real.pi) ^ 3 * (barredU ball1Graph t) ^ (((1 + 2 : ℕ) : ℝ) / 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
        _ = _ := by rw [hpi3]
    have hQ0_eq : ball1BesselQuad t w₀ = 1 - t 0 + t 0 * t 1 * (1 - t 2 * t 3) := by
      dsimp only [ball1BesselQuad]
      rw [barredA_ball1Graph t, Fin.sum_univ_two]
      simp [w₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have hQ0_gt : 1 / 4 < ball1BesselQuad t w₀ := by
      rw [hQ0_eq]
      have h23 : t 2 * t 3 < 1 := by nlinarith [hcoord 2, hcoord 3]
      have hp : 0 < t 0 * t 1 * (1 - t 2 * t 3) :=
        mul_pos (mul_pos (by linarith [(hcoord 0).1]) (by linarith [(hcoord 1).1]))
          (sub_pos.mpr h23)
      linarith [(hcoord 0).2]
    have hQ0_le : ball1BesselQuad t w₀ ≤ 2 := by
      rw [hQ0_eq]
      have h23 : 0 ≤ t 2 * t 3 := by nlinarith [hcoord 2, hcoord 3]
      have h123 : 1 - t 2 * t 3 ≤ 1 := by linarith
      have ht01 : 0 ≤ t 0 * t 1 := by nlinarith [hcoord 0, hcoord 1]
      have hp : t 0 * t 1 * (1 - t 2 * t 3) ≤ 1 := by nlinarith [hcoord 0, hcoord 1]
      linarith [(hcoord 0).1]
    have hnu_eq : (4 + 1 : ℝ) - ((1 + 2 : ℕ) : ℝ) * (2 : ℝ) / 2 = 2 := by norm_num
    have hpow_ge : (1 / 8 : ℝ) ≤
        (ball1BesselQuad t w₀ / (4 * barredU ball1Graph t * 1)) ^
          (((4 + 1 : ℝ) - ((1 + 2 : ℕ) : ℝ) * (2 : ℝ) / 2) / 2) := by
      rw [hnu_eq, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
      have h1 : 1 / 8 ≤ ball1BesselQuad t w₀ / (4 * (1 / 2 : ℝ)) := by linarith
      have h2 : ball1BesselQuad t w₀ / (4 * (1 / 2 : ℝ)) ≤
          ball1BesselQuad t w₀ / (4 * barredU ball1Graph t * 1) := by
        rw [mul_one]
        exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
      linarith
    have harg_le : Real.sqrt (ball1BesselQuad t w₀ / barredU ball1Graph t) * Real.sqrt 1 ≤ 50 := by
      rw [Real.sqrt_one, mul_one, Real.sqrt_le_left (by norm_num)]
      have hdiv : ball1BesselQuad t w₀ / barredU ball1Graph t ≤ 2 / (1 / 1024 : ℝ) :=
        div_le_div₀ (by positivity) hQ0_le (by norm_num) hU_gt.le
      linarith
    have hK_ge : Real.besselK 2 50 ≤
        Real.besselK 2
          (Real.sqrt (ball1BesselQuad t w₀ / barredU ball1Graph t) * Real.sqrt 1) := by
      exact Real.besselK_anti_right 2
        (mul_pos (Real.sqrt_pos.mpr (div_pos (by linarith) hU_pos)) (Real.sqrt_pos.mpr one_pos))
        harg_le
    have hK50_pos : 0 < Real.besselK 2 50 := Real.besselK_pos 2 (by norm_num)
    have hpow_ge' : (1 / 8 : ℝ) ≤
        (ball1BesselQuad t w₀ / (4 * barredU ball1Graph t * 1)) ^ ((2 : ℝ) / 2) := by
      rw [hnu_eq] at hpow_ge
      exact hpow_ge
    have hterm_ge : (1 / 8 : ℝ) * Real.besselK 2 50 ≤ ball1BesselSummand t w₀ :=
      mul_le_mul hpow_ge' hK_ge hK50_pos.le (by positivity)
    obtain ⟨hsum_real, hnb_eq⟩ := nearBulkBesselSeriesTerm_ball1_eq_ofReal ht
    have hdiff_eq :
        diff t = (1 - barredU ball1Graph t ^ (((1 + 2 : ℕ) : ℝ) / 2)) *
          ((2 * 1 * sectorJacobian 4 t /
              ((4 * Real.pi) ^ (((1 + 2 : ℕ) : ℝ) * (2 : ℝ) / 2) *
                (barredU ball1Graph t) ^ (((1 + 2 : ℕ) : ℝ) / 2))) *
            ∑' w : {w : Fin 2 → Fin 2 → ℤ // w ≠ 0}, ball1BesselSummand t w) := by
      set S : ℝ :=
        (2 * 1 * sectorJacobian 4 t /
            ((4 * Real.pi) ^ (((1 + 2 : ℕ) : ℝ) * (2 : ℝ) / 2) *
              (barredU ball1Graph t) ^ (((1 + 2 : ℕ) : ℝ) / 2))) *
          ∑' w : {w : Fin 2 → Fin 2 → ℤ // w ≠ 0}, ball1BesselSummand t w
      dsimp only [diff, literalAngularIntegrand, literalBesselTerm]
      rw [nearBulkAngularIntegrand_def, add_sub_add_left_eq_sub, hnb_eq]
      rw [show (S : ℂ) - ((barredU ball1Graph t ^ (((1 + 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * (S : ℂ) =
          (((1 - barredU ball1Graph t ^ (((1 + 2 : ℕ) : ℝ) / 2)) * S : ℝ) : ℂ) by
        push_cast; ring, Complex.ofReal_re]
    have hsum_ge_w0 : ball1BesselSummand t w₀ ≤
        ∑' w : {w : Fin 2 → Fin 2 → ℤ // w ≠ 0}, ball1BesselSummand t w :=
      hsum_real.le_tsum w₀ fun w _ ↦ ball1BesselSummand_nonneg ht w
    have hseries_ge : (1 / 8 : ℝ) * Real.besselK 2 50 ≤
        ∑' w : {w : Fin 2 → Fin 2 → ℤ // w ≠ 0}, ball1BesselSummand t w :=
      hterm_ge.trans hsum_ge_w0
    have hmul2 := mul_le_mul hpref_ge hseries_ge (by positivity)
      (by
        have hJ := sectorJacobian_pos ht
        positivity)
    rw [hdiff_eq]
    dsimp only [c₀]
    rw [mul_assoc]
    exact mul_le_mul hfactor1 hmul2 (by positivity) (by linarith)
  have hdiff_int_pos : 0 < ∫ t in unitCube 4, diff t := by
    have hc_int_B : IntegrableOn (fun _ : Fin 4 → ℝ ↦ c₀) B :=
      integrableOn_const (hs := hB_ne_top)
    have hB_int_ge : volume.real B * c₀ ≤ ∫ t in B, diff t := by
      have hc_eq : ∫ t in B, c₀ = volume.real B * c₀ := by
        rw [setIntegral_const, smul_eq_mul]
      rw [← hc_eq]
      exact setIntegral_mono_on hc_int_B (hdiff_int.mono_set hB_sub) hB_meas hdiff_B
    have hcube_ge_B : ∫ t in B, diff t ≤ ∫ t in unitCube 4, diff t := by
      refine setIntegral_mono_set hdiff_int ?_ hB_sub.eventuallySubset
      filter_upwards [ae_restrict_mem (measurableSet_unitCube 4)] with t ht
      exact hdiff_nn t ht
    linarith [mul_pos hB_vol_pos hc₀_pos]
  have hre_sub :
      (nearBulkAmplitude 1 1 ball1Graph mass Llen 0 0).re -
          (∫ t in unitCube 4, literalAngularIntegrand t).re =
        ∫ t in unitCube 4, diff t := by
    rw [hamp_nb, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hang_int,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hlit_int,
      ← integral_sub (Complex.reCLM.integrable_comp hang_int)
        (Complex.reCLM.integrable_comp hlit_int)]
    refine setIntegral_congr_fun (measurableSet_unitCube 4) fun t _ ↦ ?_
    simp [diff]
  have hre_lt : (∫ t in unitCube 4, literalAngularIntegrand t).re <
      (nearBulkAmplitude 1 1 ball1Graph mass Llen 0 0).re := by linarith
  refine ⟨hU_bds, hlit_int, hre_lt, ?_⟩
  intro heq
  have hre_eq := congrArg Complex.re heq
  rw [hamp_wd, ← hamp_nb] at hre_eq
  linarith

/-! ### 4. Ball-1 `(s, t)` Coordinate Typos (``, lines 722, 730, 738) -/

/-- **Erratum 4a (``, line 722)**: evaluating at `s = 1`,
`t = ![1/2, 1/2, 1/2, 1/2] ∈ unitCube 4`, and `Q = 1` gives `59 / 2048` for the true
sectorized second Symanzik polynomial `symanzikV_ball1Graph_sectorCoord`, whereas Eq. (722)
evaluates to `65 / 2048`. -/
theorem erratum4_ball1_V_sectorCoord_ne :
    let t : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
    let eq722Written : ℝ :=
      (1 : ℝ) ^ 3 * (t 0 * t 1 ^ 2 * t 2 *
        (1 - t 0 - t 1 * t 2 + t 0 * t 1 * t 2 +
          t 0 * t 3 * (1 - t 1) * (1 - t 2 * t 3) +
          t 0 ^ 2 * (1 - t 3) * (1 - t 2) * (1 - t 1 * (1 - t 2 * t 3))))
    t ∈ unitCube 4 ∧
      symanzikV ball1Graph (sectorCoord 4 1 t) ![(1 : ℝ), 0, 0] = 59 / 2048 ∧
      eq722Written = 65 / 2048 ∧
      symanzikV ball1Graph (sectorCoord 4 1 t) ![(1 : ℝ), 0, 0] ≠ eq722Written := by
  intro t eq722Written
  have ht : t ∈ unitCube 4 := by
    rw [mem_unitCube]; intro i; fin_cases i <;> simp [t] <;> norm_num
  have htrue : symanzikV ball1Graph (sectorCoord 4 1 t) ![(1 : ℝ), 0, 0] = 59 / 2048 := by
    rw [symanzikV_ball1Graph_sectorCoord zero_lt_one ht]
    simp [t]; norm_num
  have heq : eq722Written = 65 / 2048 := by
    dsimp only [eq722Written, t]; norm_num
  exact ⟨ht, htrue, heq, by rw [htrue, heq]; norm_num⟩

/-- **Erratum 4b (``, line 730)**: evaluating `loopMatrix ball1Graph` at `s = 1`
and `t = ![1/2, 1/2, 1/2, 1/2] ∈ unitCube 4` gives diagonal entries `(0, 0) = 13 / 16` and
`(1, 1) = 11 / 16`, whereas Eq. (730) omits factors of `t_1` and evaluates to `9 / 16` and
`7 / 8`. -/
theorem erratum4_ball1_M_sectorCoord_ne :
    let t : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
    let eq730Written : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 : ℝ) • Matrix.of
        ![![1 - t 1 + t 0 * t 1 * t 2 * t 3, -1 + t 0],
          ![-1 + t 0, 1 - t 0 + t 1 * (1 - t 2 * t 3)]]
    t ∈ unitCube 4 ∧
      loopMatrix ball1Graph (sectorCoord 4 1 t) 0 0 = 13 / 16 ∧
      eq730Written 0 0 = 9 / 16 ∧
      loopMatrix ball1Graph (sectorCoord 4 1 t) 1 1 = 11 / 16 ∧
      eq730Written 1 1 = 7 / 8 ∧
      loopMatrix ball1Graph (sectorCoord 4 1 t) ≠ eq730Written := by
  intro t eq730Written
  have ht : t ∈ unitCube 4 := by
    rw [mem_unitCube]; intro i; fin_cases i <;> simp [t] <;> norm_num
  have hM : loopMatrix ball1Graph (sectorCoord 4 1 t) =
      Matrix.of ![![13 / 16, -1 / 2], ![-1 / 2, 11 / 16]] := by
    rw [loopMatrix_ball1Graph_sectorCoord]
    ext i j; fin_cases i <;> fin_cases j <;> simp [t] <;> norm_num
  have h00 : loopMatrix ball1Graph (sectorCoord 4 1 t) 0 0 = 13 / 16 := by rw [hM]; rfl
  have h11 : loopMatrix ball1Graph (sectorCoord 4 1 t) 1 1 = 11 / 16 := by rw [hM]; rfl
  have hw00 : eq730Written 0 0 = 9 / 16 := by dsimp only [eq730Written, t]; simp; norm_num
  have hw11 : eq730Written 1 1 = 7 / 8 := by dsimp only [eq730Written, t]; simp; norm_num
  exact ⟨ht, h00, hw00, h11, hw11, fun h ↦ by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    rw [h00, hw00] at this; norm_num at this⟩

/-- **Erratum 4c (``, line 738)**: evaluating `adjugateLoopMatrix ball1Graph` at
`s = 1` and `t = ![1/2, 1/2, 1/2, 1/2] ∈ unitCube 4` gives diagonal entries `(0, 0) = 11 / 16`
and `(1, 1) = 13 / 16`, whereas Eq. (738) omits factors of `t_1` and evaluates to `7 / 8` and
`9 / 16`. -/
theorem erratum4_ball1_A_sectorCoord_ne :
    let t : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
    let eq738Written : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 : ℝ) • Matrix.of
        ![![1 - t 0 + t 1 * (1 - t 2 * t 3), 1 - t 0],
          ![1 - t 0, 1 - t 1 + t 0 * t 1 * t 2 * t 3]]
    t ∈ unitCube 4 ∧
      adjugateLoopMatrix ball1Graph (sectorCoord 4 1 t) 0 0 = 11 / 16 ∧
      eq738Written 0 0 = 7 / 8 ∧
      adjugateLoopMatrix ball1Graph (sectorCoord 4 1 t) 1 1 = 13 / 16 ∧
      eq738Written 1 1 = 9 / 16 ∧
      adjugateLoopMatrix ball1Graph (sectorCoord 4 1 t) ≠ eq738Written := by
  intro t eq738Written
  have ht : t ∈ unitCube 4 := by
    rw [mem_unitCube]; intro i; fin_cases i <;> simp [t] <;> norm_num
  have hA : adjugateLoopMatrix ball1Graph (sectorCoord 4 1 t) =
      Matrix.of ![![11 / 16, 1 / 2], ![1 / 2, 13 / 16]] := by
    rw [adjugateLoopMatrix_ball1Graph_sectorCoord]
    ext i j; fin_cases i <;> fin_cases j <;> simp [t] <;> norm_num
  have h00 : adjugateLoopMatrix ball1Graph (sectorCoord 4 1 t) 0 0 = 11 / 16 := by rw [hA]; rfl
  have h11 : adjugateLoopMatrix ball1Graph (sectorCoord 4 1 t) 1 1 = 13 / 16 := by rw [hA]; rfl
  have hw00 : eq738Written 0 0 = 7 / 8 := by dsimp only [eq738Written, t]; simp; norm_num
  have hw11 : eq738Written 1 1 = 9 / 16 := by dsimp only [eq738Written, t]; simp; norm_num
  exact ⟨ht, h00, hw00, h11, hw11, fun h ↦ by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    rw [h00, hw00] at this; norm_num at this⟩

end Papers.arxiv_2105_14425

end
