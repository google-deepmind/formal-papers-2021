module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiang Zhang, Kai Wan, Hua Sun, Mingyue Ji, and Giuseppe Caire, "A New Design of Cache-aided
Multiuser Private Information Retrieval with Uncoded Prefetching", arXiv:2102.01643 (v2),
https://arxiv.org/abs/2102.01643. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2102_01643.Defs
public import Papers.arxiv_2102_01643.LoadCurves
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section IV Examples: Explicit Schemes for `(K, Ku, N) = (2, 3, 2)`

Formalization of the two concrete $(2, 3, 2)$ cache-aided MuPIR schemes in Section IV of
Zhang, Wan, Sun, Ji, and Caire (`arXiv:2102.01643v2`), covering all demand vectors `θ`:

- Example 1 (``): `t = 1`, `L = 6`, `(M, R) = (1/3, 3/2)`.
- Example 2 (``): `t = 2`, `L = 4`, `(M, R) = (1, 3/4)`.

## Main declarations

- `Papers.arxiv_2102_01643.example1Scheme`, `Papers.arxiv_2102_01643.example1_corner_values`,
  `Papers.arxiv_2102_01643.example1_eq5_eq7_eq8`,
  `Papers.arxiv_2102_01643.example1_eq6_inversion`,
  `Papers.arxiv_2102_01643.example1_isExactAchievable`: full verification of the
  `(1/3, 3/2)` scheme.
- `Papers.arxiv_2102_01643.example2Scheme`, `Papers.arxiv_2102_01643.example2_corner_values`,
  `Papers.arxiv_2102_01643.example2_eq9`,
  `Papers.arxiv_2102_01643.example2_isExactAchievable`: full verification of the `(1, 3/4)`
  scheme.
- `Papers.arxiv_2102_01643.example2_eq10_repaired`,
  `Papers.arxiv_2102_01643.example2_eq10_omitted_answers_counterexample`: repaired decoding
  equation and discrepancy witness showing the literal printed RHS without
  `[A_1^{[\theta]}; A_{2,1}^{[\theta]}]` fails at `A_1 = 1` with all other bits `0`.

## Source correspondence

Corresponds to `Uncoded_MuPIR_ISIT_arXIV_v1.tex` (`arXiv:2102.01643v2`):
- Section IV (``, Eqs. (5)–(8), ``,
  ``, ``, ``,
  Eqs. (9)–(10)).

## Formalization Notes

In Section IV, Example 2 (``), Eq. (10) for `[A_1; A_4]` omits the answer
vector `[A_1^{[\theta]}; A_{2,1}^{[\theta]}]` inside the parentheses on the RHS. When `A_1 = 1`
and all other message bits are `0`, the literal printed RHS evaluates to `[0; 0]` for all random
query realizations (`example2_eq10_omitted_answers_counterexample`). Including
`+ [A_1^{[\theta]}; A_{2,1}^{[\theta]}]` restores exact decoding (`example2_eq10_repaired`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2102_01643

/-! ### 1. Binary Matrix and Uniform Answer Entropy Helpers -/

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod2_neg (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

private lemma zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  rw [sub_eq_add_neg, zmod2_neg]

/-- Binary `2 × 2` full-rank submatrix `[[c, 1], [c + 1, 1]]` over `ZMod 2`. -/
def binPairMatrix (c : ZMod 2) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => c
    | 0, 1 => 1
    | 1, 0 => c + 1
    | 1, 1 => 1

lemma binPairMatrix_apply (c : ZMod 2) (i j : Fin 2) :
    binPairMatrix c i j = match i, j with
      | 0, 0 => c
      | 0, 1 => 1
      | 1, 0 => c + 1
      | 1, 1 => 1 := (rfl)

lemma binPairMatrix_det (c : ZMod 2) : (binPairMatrix c).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [binPairMatrix_apply]
  fin_cases c <;> rfl

lemma binPairMatrix_isUnit (c : ZMod 2) : IsUnit (binPairMatrix c).det := by
  rw [binPairMatrix_det]
  exact isUnit_one

lemma binPairMatrix_inv_mulVec (c : ZMod 2) (v : Fin 2 → ZMod 2) :
    Matrix.mulVec (binPairMatrix c)⁻¹ (Matrix.mulVec (binPairMatrix c) v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (binPairMatrix_isUnit c), Matrix.one_mulVec]

private lemma binPairMatrix_recover (c y₁ y₂ v₀ v₁ : ZMod 2)
    (h0 : y₁ = c * v₀ + v₁) (h1 : y₂ = (c + 1) * v₀ + v₁) :
    Matrix.mulVec (binPairMatrix c)⁻¹ ![y₁, y₂] = ![v₀, v₁] := by
  have hy : ![y₁, y₂] = Matrix.mulVec (binPairMatrix c) ![v₀, v₁] := by
    ext i
    fin_cases i
    · change y₁ = Matrix.mulVec (binPairMatrix c) ![v₀, v₁] 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, binPairMatrix_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, h0]
      ring
    · change y₂ = Matrix.mulVec (binPairMatrix c) ![v₀, v₁] 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, binPairMatrix_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, h1]
      ring
  rw [hy, binPairMatrix_inv_mulVec]

private lemma map_answerRV_eq_uniform_of_equiv {K Ku N b : ℕ}
    (S : PrivateRetrievalScheme K Ku N) (n : Fin N)
    {R : Type}
    (eA : S.Answer n ≃ (Fin b → ZMod 2))
    (eW : (Fin K → Fin S.msgLen → ZMod 2) ≃ ((Fin b → ZMod 2) × R))
    (shift : (Fin Ku → Fin K) → S.QueryRand → R → (Fin b → ZMod 2))
    (hshift : ∀ θ r x rest,
      eA (S.answerFn n (S.queryFn θ r n) (eW.symm (x, rest))) = x + shift θ r rest)
    (demandPMF : PMF (Fin Ku → Fin K)) :
    (S.jointMeasure demandPMF).map (fun ω ↦ eA (S.answerRV n ω)) =
      (PMF.uniformFintype (Fin b → ZMod 2)).toMeasure := by
  classical
  let _ : Fintype R := Fintype.ofInjective (fun r : R ↦ eW.symm (0, r))
    fun r₁ r₂ h ↦ (Prod.mk.inj (eW.symm.injective h)).2
  let P := S.jointMeasure demandPMF
  let X : S.SampleSpace → (Fin b → ZMod 2) := fun ω ↦ eA (S.answerRV n ω)
  let unifW := PMF.uniformFintype (Fin K → Fin S.msgLen → ZMod 2)
  let unifB := PMF.uniformFintype (Fin b → ZMod 2)
  have hsingle : ∀ y : Fin b → ZMod 2, (P.map X) {y} = unifB.toMeasure {y} := by
    intro y
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton y),
      unifB.toMeasure_apply_singleton y (measurableSet_singleton y), PMF.uniformFintype_apply]
    have hpre : X ⁻¹' {y} =
        ((Finset.univ.filter fun ω : S.SampleSpace ↦ X ω = y :
          Finset S.SampleSpace) : Set S.SampleSpace) := by
      ext ω; simp
    rw [hpre, ← sum_measure_singleton (s := Finset.univ.filter fun ω ↦ X ω = y),
      Finset.sum_filter]
    simp_rw [Fintype.sum_prod_type]
    have hpt : ∀ (w : Fin K → Fin S.msgLen → ZMod 2) (θ : Fin Ku → Fin K) (r : S.QueryRand),
        (if X (w, θ, r) = y then P {(w, θ, r)} else 0) =
          if X (w, θ, r) = y then unifW w * (demandPMF θ * S.queryPMF r) else 0 := by
      intro w θ r
      split_ifs with h
      · dsimp only [P]
        rw [PrivateRetrievalScheme.jointMeasure_def, ← Set.singleton_prod_singleton,
          ← Set.singleton_prod_singleton, Measure.prod_prod, Measure.prod_prod,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      · rfl
    simp_rw [hpt]
    rw [Finset.sum_comm]
    have hswap : ∀ θ : Fin Ku → Fin K,
        (∑ w : Fin K → Fin S.msgLen → ZMod 2, ∑ r : S.QueryRand,
          if X (w, θ, r) = y then unifW w * (demandPMF θ * S.queryPMF r) else 0) =
          demandPMF θ * ∑ r : S.QueryRand, S.queryPMF r *
            (Fintype.card (Fin b → ZMod 2) : ℝ≥0∞)⁻¹ := by
      intro θ
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hW_sum :
          (∑ w : Fin K → Fin S.msgLen → ZMod 2,
            if X (w, θ, r) = y then unifW w * (demandPMF θ * S.queryPMF r) else 0) =
            (demandPMF θ * S.queryPMF r) *
              ∑ w : Fin K → Fin S.msgLen → ZMod 2, if X (w, θ, r) = y then unifW w else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        split_ifs <;> ring
      rw [hW_sum]
      have hinner :
          (∑ w : Fin K → Fin S.msgLen → ZMod 2, if X (w, θ, r) = y then unifW w else 0) =
            (Fintype.card (Fin b → ZMod 2) : ℝ≥0∞)⁻¹ := by
        have hstep :
            (∑ w : Fin K → Fin S.msgLen → ZMod 2, if X (w, θ, r) = y then unifW w else 0) =
              ∑ p : (Fin b → ZMod 2) × R,
                if p.1 + shift θ r p.2 = y then
                  (Fintype.card (Fin K → Fin S.msgLen → ZMod 2) : ℝ≥0∞)⁻¹ else 0 := by
          refine Fintype.sum_equiv eW _ _ fun w ↦ ?_
          have hXw : X (w, θ, r) = (eW w).1 + shift θ r (eW w).2 := by
            dsimp only [X]
            rw [PrivateRetrievalScheme.answerRV_apply]
            have hsym : eW.symm ((eW w).1, (eW w).2) = w := by simp
            simpa [hsym] using hshift θ r (eW w).1 (eW w).2
          rw [hXw, PMF.uniformFintype_apply]
        rw [hstep, Fintype.sum_prod_type, Finset.sum_comm]
        have hR : ∀ rest : R,
            (∑ x : Fin b → ZMod 2,
              if x + shift θ r rest = y then
                (Fintype.card (Fin K → Fin S.msgLen → ZMod 2) : ℝ≥0∞)⁻¹ else 0) =
              (Fintype.card (Fin K → Fin S.msgLen → ZMod 2) : ℝ≥0∞)⁻¹ := by
          intro rest
          rw [Finset.sum_eq_single (y - shift θ r rest)]
          · simp
          · intro x _ hne
            have hne' : x + shift θ r rest ≠ y := fun heq ↦ hne (eq_sub_of_add_eq heq)
            simp [hne']
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        simp_rw [hR, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcardW : Fintype.card (Fin K → Fin S.msgLen → ZMod 2) =
            Fintype.card (Fin b → ZMod 2) * Fintype.card R := by
          rw [Fintype.card_congr eW, Fintype.card_prod]
        have hcardR_ne : (Fintype.card R : ℝ≥0∞) ≠ 0 := by
          have : 0 < Fintype.card R := by
            have : Nonempty ((Fin b → ZMod 2) × R) := ⟨eW 0⟩
            exact Fintype.card_pos_iff.mpr ⟨this.some.2⟩
          exact Nat.cast_ne_zero.mpr this.ne'
        have hcardR_top : (Fintype.card R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        have hcardB_ne : (Fintype.card (Fin b → ZMod 2) : ℝ≥0∞) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
        have hcardB_top : (Fintype.card (Fin b → ZMod 2) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        rw [hcardW, Nat.cast_mul, ENNReal.mul_inv (Or.inl hcardB_ne) (Or.inl hcardB_top),
          mul_comm ((Fintype.card (Fin b → ZMod 2) : ℝ≥0∞)⁻¹),
          ← mul_assoc, ENNReal.mul_inv_cancel hcardR_ne hcardR_top, one_mul]
      rw [hinner]
      ring
    simp_rw [hswap]
    have hq_sum : (∑ r : S.QueryRand, S.queryPMF r *
        (Fintype.card (Fin b → ZMod 2) : ℝ≥0∞)⁻¹) =
        (Fintype.card (Fin b → ZMod 2) : ℝ≥0∞)⁻¹ := by
      rw [← Finset.sum_mul]
      have h1 : (∑ r : S.QueryRand, S.queryPMF r) = 1 :=
        (tsum_fintype fun r : S.QueryRand ↦ S.queryPMF r).symm.trans S.queryPMF.tsum_coe
      rw [h1, one_mul]
    simp_rw [hq_sum, ← Finset.sum_mul]
    have hd_sum : (∑ θ : Fin Ku → Fin K, demandPMF θ) = 1 :=
      (tsum_fintype fun θ : Fin Ku → Fin K ↦ demandPMF θ).symm.trans demandPMF.tsum_coe
    rw [hd_sum, one_mul]
  refine Measure.ext fun s _ ↦ ?_
  have hs_fin : s.Finite := Set.toFinite s
  rw [← hs_fin.coe_toFinset, ← sum_measure_singleton (s := hs_fin.toFinset),
    ← sum_measure_singleton (s := hs_fin.toFinset)]
  exact Finset.sum_congr rfl fun y _ ↦ hsingle y

private lemma answerRV_entropy_eq_of_equiv {K Ku N b : ℕ}
    (S : PrivateRetrievalScheme K Ku N) (n : Fin N)
    {R : Type}
    (eA : S.Answer n ≃ (Fin b → ZMod 2))
    (eW : (Fin K → Fin S.msgLen → ZMod 2) ≃ ((Fin b → ZMod 2) × R))
    (shift : (Fin Ku → Fin K) → S.QueryRand → R → (Fin b → ZMod 2))
    (hshift : ∀ θ r x rest,
      eA (S.answerFn n (S.queryFn θ r n) (eW.symm (x, rest))) = x + shift θ r rest)
    (demandPMF : PMF (Fin Ku → Fin K)) :
    InformationTheory.shannonEntropyRVReal (S.answerRV n) (S.jointMeasure demandPMF) /
      Real.log 2 = b := by
  let me : S.Answer n ≃ᵐ (Fin b → ZMod 2) :=
    ⟨eA, Measurable.of_discrete, Measurable.of_discrete⟩
  have heq : InformationTheory.shannonEntropyRVReal (fun ω ↦ me (S.answerRV n ω))
      (S.jointMeasure demandPMF) =
      InformationTheory.shannonEntropyRVReal (S.answerRV n) (S.jointMeasure demandPMF) :=
    InformationTheory.shannonEntropyRVReal_comp_equiv me AEMeasurable.of_discrete
  rw [← heq]
  exact shannonEntropyRVReal_div_log_two_eq_of_uniform (fun ω ↦ eA (S.answerRV n ω))
    (S.jointMeasure demandPMF) (map_answerRV_eq_uniform_of_equiv S n eA eW shift hshift demandPMF)

/-! ### 2. Example 1: `(K, Ku, N) = (2, 3, 2)`, `t = 1`, `L = 6`, `(1/3, 3/2)` -/

/-- The corner point `(M₁, R₁)` at `t = 1` for `(K, Ku, N) = (2, 3, 2)` is `(1/3, 3/2)`. -/
theorem example1_corner_values :
    cornerMemory 2 3 2 1 = 1 / 3 ∧ cornerLoad 2 3 2 1 = 3 / 2 := by
  rw [cornerMemory_def, cornerLoad_def, cornerMemory_def]
  norm_num

/-- User pair `(u₁, u₂)` for subset step `i ∈ Fin 3`: `{0, 1}`, `{0, 2}`, `{1, 2}`. -/
def ex1Pair (i : Fin 3) : Fin 3 × Fin 3 :=
  match i with | 0 => (0, 1) | 1 => (0, 2) | 2 => (1, 2)

/-- Cached bit index `0, 1, 2` inside `Fin 6` corresponding to user `u ∈ Fin 3`. -/
def ex1CacheBit (u : Fin 3) : Fin 6 := ⟨u.1, by omega⟩

/-- Uncached bit index `3, 4, 5` inside `Fin 6` corresponding to subset step `i ∈ Fin 3`. -/
def ex1UncachedBit (i : Fin 3) : Fin 6 := ⟨3 + i.1, by omega⟩

/-- The `3 × 6` binary encoding matrix for each two-user subset `S_i` in `example1Scheme`. -/
def ex1StepMatrix (u11 u12 v11 v12 g11 g12 g21 g22 : ZMod 2) :
    Matrix (Fin 3) (Fin 6) (ZMod 2) :=
  Matrix.of fun row col ↦ match row, col with
    | 0, 0 => u11 | 0, 1 => u12 | 0, 2 => 1 | 0, 3 => v11 | 0, 4 => v12 | 0, 5 => 1
    | 1, 0 => g11 | 1, 1 => g12 | 1, 2 => 1 | 1, 3 => 0 | 1, 4 => 0 | 1, 5 => 0
    | 2, 0 => 0   | 2, 1 => 0   | 2, 2 => 0 | 2, 3 => g21 | 2, 4 => g22 | 2, 5 => 1

/-- The `6`-bit message vector `[A_{(S_i)}, B_{(S_i)}]` for subset `S_i` in `example1Scheme`. -/
def ex1StepVec (w : Fin 2 → Fin 6 → ZMod 2) (i : Fin 3) (idx : Fin 6) : ZMod 2 :=
  match idx with
  | 0 => w 0 (ex1CacheBit (ex1Pair i).1)
  | 1 => w 0 (ex1CacheBit (ex1Pair i).2)
  | 2 => w 0 (ex1UncachedBit i)
  | 3 => w 1 (ex1CacheBit (ex1Pair i).1)
  | 4 => w 1 (ex1CacheBit (ex1Pair i).2)
  | 5 => w 1 (ex1UncachedBit i)

private def ex1QueryShift (θ : Fin 3 → Fin 2) (i : Fin 3) (j : Fin 4) : ZMod 2 :=
  match j with
  | 0 => if θ (ex1Pair i).2 = 0 then 1 else 0
  | 1 => if θ (ex1Pair i).1 = 0 then 1 else 0
  | 2 => if θ (ex1Pair i).2 = 1 then 1 else 0
  | 3 => if θ (ex1Pair i).1 = 1 then 1 else 0

private def ex1CacheFn (u : Fin 3) (w : Fin 2 → Fin 6 → ZMod 2) : Fin 2 → ZMod 2 :=
  fun k ↦ w k (ex1CacheBit u)

private def ex1QueryFn (θ : Fin 3 → Fin 2) (r : Fin 3 → Fin 4 → ZMod 2) :
    ∀ _ : Fin 2, Fin 3 → Fin 4 → ZMod 2
  | 0 => r
  | 1 => fun i j ↦ r i j + ex1QueryShift θ i j

private def ex1Answer0 (q : Fin 3 → Fin 4 → ZMod 2) (w : Fin 2 → Fin 6 → ZMod 2) :
    Fin 3 → ZMod 2 :=
  fun i ↦
    q i 0 * w 0 (ex1CacheBit (ex1Pair i).1) +
    q i 1 * w 0 (ex1CacheBit (ex1Pair i).2) +
    w 0 (ex1UncachedBit i) +
    q i 2 * w 1 (ex1CacheBit (ex1Pair i).1) +
    q i 3 * w 1 (ex1CacheBit (ex1Pair i).2) +
    w 1 (ex1UncachedBit i)

private def ex1Answer1 (q : Fin 3 → Fin 4 → ZMod 2) (w : Fin 2 → Fin 6 → ZMod 2) :
    Fin 3 → Fin 2 → ZMod 2 :=
  fun i k ↦ match k with
    | 0 => q i 0 * w 0 (ex1CacheBit (ex1Pair i).1) +
        q i 1 * w 0 (ex1CacheBit (ex1Pair i).2) + w 0 (ex1UncachedBit i)
    | 1 => q i 2 * w 1 (ex1CacheBit (ex1Pair i).1) +
        q i 3 * w 1 (ex1CacheBit (ex1Pair i).2) + w 1 (ex1UncachedBit i)

private def ex1EquivA1 : (Fin 3 → Fin 2 → ZMod 2) ≃ (Fin 6 → ZMod 2) where
  toFun a s := if h : s.1 < 3 then a ⟨s.1, h⟩ 0 else a ⟨s.1 - 3, by omega⟩ 1
  invFun f i k := match k with
    | 0 => f ⟨i.1, by omega⟩
    | 1 => f ⟨3 + i.1, by omega⟩
  left_inv a := by
    ext i k
    fin_cases k
    · simp
    · have hnot : ¬ (3 + i.1 < 3) := by omega
      simp [hnot]
  right_inv f := by
    ext s
    by_cases h : s.1 < 3
    · simp [h]
    · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by simp; omega)

/-- Explicit `(2, 3, 2)` MuPIR scheme at `t = 1`, `L = 6`, achieving `(M, R) = (1/3, 3/2)` across
all demand vectors `θ : Fin 3 → Fin 2`. -/
def example1Scheme : PrivateRetrievalScheme 2 3 2 where
  msgLen := 6
  Cache _ := Fin 2 → ZMod 2
  Query _ := Fin 3 → Fin 4 → ZMod 2
  Answer n := Fin ((n.1 + 1) * 3) → ZMod 2
  QueryRand := Fin 3 → Fin 4 → ZMod 2
  queryPMF := PMF.uniformFintype (Fin 3 → Fin 4 → ZMod 2)
  cacheFn := ex1CacheFn
  queryFn := ex1QueryFn
  answerFn n := match n with
    | 0 => ex1Answer0
    | 1 => fun q w ↦ ex1EquivA1 (ex1Answer1 q w)

lemma example1Scheme_msgLen : example1Scheme.msgLen = 6 := (rfl)
/-- Cache alphabet equivalence for `example1Scheme` at user `u`. -/
def example1SchemeCacheEquiv (u : Fin 3) : example1Scheme.Cache u ≃ (Fin 2 → ZMod 2) :=
  Equiv.refl (example1Scheme.Cache u)
/-- Query alphabet equivalence for `example1Scheme` at database `n`. -/
def example1SchemeQueryEquiv (n : Fin 2) :
    example1Scheme.Query n ≃ (Fin 3 → Fin 4 → ZMod 2) := Equiv.refl (example1Scheme.Query n)
/-- Answer alphabet equivalence for `example1Scheme` at database `0`. -/
def example1SchemeAnswer0Equiv : example1Scheme.Answer 0 ≃ (Fin 3 → ZMod 2) := Equiv.refl _
/-- Answer alphabet equivalence for `example1Scheme` at database `1`. -/
def example1SchemeAnswer1Equiv : example1Scheme.Answer 1 ≃ (Fin 3 → Fin 2 → ZMod 2) :=
  ex1EquivA1.symm
/-- Query randomness equivalence for `example1Scheme`. -/
def example1SchemeQueryRandEquiv :
    example1Scheme.QueryRand ≃ (Fin 3 → Fin 4 → ZMod 2) := Equiv.refl _

/-- For each two-user subset `S_i` (`i ∈ Fin 3`), the three downloaded bits of `example1Scheme`
equal the `3 × 6` matrix `ex1StepMatrix` applied to `ex1StepVec w i`. -/
theorem example1_eq5_eq7_eq8 (w : Fin 2 → Fin 6 → ZMod 2) (θ : Fin 3 → Fin 2)
    (r : Fin 3 → Fin 4 → ZMod 2) (i : Fin 3) :
    let eL : Fin 6 ≃ Fin example1Scheme.msgLen := finCongr example1Scheme_msgLen.symm
    let w' : Fin 2 → Fin example1Scheme.msgLen → ZMod 2 := fun k j ↦ w k (eL.symm j)
    let r' : example1Scheme.QueryRand := example1SchemeQueryRandEquiv.symm r
    let q0 := example1SchemeQueryEquiv 0 (example1Scheme.queryFn θ r' 0)
    let q1 := example1SchemeQueryEquiv 1 (example1Scheme.queryFn θ r' 1)
    ![example1SchemeAnswer0Equiv (example1Scheme.answerFn 0 (example1Scheme.queryFn θ r' 0) w') i,
      example1SchemeAnswer1Equiv
        (example1Scheme.answerFn 1 (example1Scheme.queryFn θ r' 1) w') i 0,
      example1SchemeAnswer1Equiv
        (example1Scheme.answerFn 1 (example1Scheme.queryFn θ r' 1) w') i 1] =
      Matrix.mulVec (ex1StepMatrix (u11 := q0 i 0) (u12 := q0 i 1)
        (v11 := q0 i 2) (v12 := q0 i 3) (g11 := q1 i 0) (g12 := q1 i 1)
        (g21 := q1 i 2) (g22 := q1 i 3))
        (ex1StepVec w i) := by
  intro eL w' r' q0 q1
  have hq0 : q0 = ex1QueryFn θ r 0 := rfl
  have hq1 : q1 = ex1QueryFn θ r 1 := rfl
  rw [hq0, hq1]
  ext row
  fin_cases row
  · change ex1Answer0 (ex1QueryFn θ r 0) (fun k j ↦ w k (eL.symm (eL j))) i = _
    simp only [Equiv.symm_apply_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six, ex1StepMatrix,
      ex1StepVec, Matrix.of_apply, ex1Answer0, ex1QueryFn]
    ring
  · change (ex1EquivA1.symm
        (ex1EquivA1 (ex1Answer1 (ex1QueryFn θ r 1) (fun k j ↦ w k (eL.symm (eL j)))))) i 0 = _
    rw [ex1EquivA1.symm_apply_apply]
    simp only [Equiv.symm_apply_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six, ex1StepMatrix,
      ex1StepVec, Matrix.of_apply, ex1Answer1, ex1QueryFn]
    ring
  · change (ex1EquivA1.symm
        (ex1EquivA1 (ex1Answer1 (ex1QueryFn θ r 1) (fun k j ↦ w k (eL.symm (eL j)))))) i 1 = _
    rw [ex1EquivA1.symm_apply_apply]
    simp only [Equiv.symm_apply_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six, ex1StepMatrix,
      ex1StepVec, Matrix.of_apply, ex1Answer1, ex1QueryFn]
    ring

/-- Explicit `2 × 2` matrix inversion for `θ = ![0, 0, 1]` on `S₁ = {0, 1}` (recovering
`[A_2; A_4]`) and explicit recovery of `A_6` from `A_{2, S_3, 1}` in `example1Scheme`. -/
theorem example1_eq6_inversion (w : Fin 2 → Fin 6 → ZMod 2) (r : Fin 3 → Fin 4 → ZMod 2) :
    let θ : Fin 3 → Fin 2 := ![0, 0, 1]
    let eL : Fin 6 ≃ Fin example1Scheme.msgLen := finCongr example1Scheme_msgLen.symm
    let w' : Fin 2 → Fin example1Scheme.msgLen → ZMod 2 := fun k j ↦ w k (eL.symm j)
    let r' : example1Scheme.QueryRand := example1SchemeQueryRandEquiv.symm r
    let q0 := example1SchemeQueryEquiv 0 (example1Scheme.queryFn θ r' 0)
    let q1 := example1SchemeQueryEquiv 1 (example1Scheme.queryFn θ r' 1)
    let a1S1 := example1SchemeAnswer0Equiv
      (example1Scheme.answerFn 0 (example1Scheme.queryFn θ r' 0) w') 0
    let a21S1 := example1SchemeAnswer1Equiv
      (example1Scheme.answerFn 1 (example1Scheme.queryFn θ r' 1) w') 0 0
    let a22S1 := example1SchemeAnswer1Equiv
      (example1Scheme.answerFn 1 (example1Scheme.queryFn θ r' 1) w') 0 1
    let a21S3 := example1SchemeAnswer1Equiv
      (example1Scheme.answerFn 1 (example1Scheme.queryFn θ r' 1) w') 2 0
    Matrix.mulVec (binPairMatrix (q0 0 1))⁻¹
      (![a1S1 - a22S1, a21S1] - w 0 0 • ![q0 0 0, q1 0 0]) = ![w 0 1, w 0 3] ∧
    w 0 5 = a21S3 - q1 2 0 * w 0 1 - q1 2 1 * w 0 2 := by
  intro θ eL w' r' q0 q1 a1S1 a21S1 a22S1 a21S3
  have ha1 : example1SchemeAnswer1Equiv
      (example1Scheme.answerFn 1 (example1Scheme.queryFn θ r' 1) w') =
      ex1Answer1 (ex1QueryFn θ r 1) (fun k j ↦ w k (eL.symm (eL j))) :=
    ex1EquivA1.symm_apply_apply _
  change Matrix.mulVec (binPairMatrix (ex1QueryFn θ r 0 0 1))⁻¹
      (![ex1Answer0 (ex1QueryFn θ r 0) (fun k j ↦ w k (eL.symm (eL j))) 0 -
          example1SchemeAnswer1Equiv
            (example1Scheme.answerFn 1 (example1Scheme.queryFn θ r' 1) w') 0 1,
        example1SchemeAnswer1Equiv
          (example1Scheme.answerFn 1 (example1Scheme.queryFn θ r' 1) w') 0 0] -
        w 0 0 • ![ex1QueryFn θ r 0 0 0, ex1QueryFn θ r 1 0 0]) = ![w 0 1, w 0 3] ∧
    w 0 5 = example1SchemeAnswer1Equiv
        (example1Scheme.answerFn 1 (example1Scheme.queryFn θ r' 1) w') 2 0 -
      ex1QueryFn θ r 1 2 0 * w 0 1 - ex1QueryFn θ r 1 2 1 * w 0 2
  rw [ha1]
  simp only [Equiv.symm_apply_apply]
  refine ⟨binPairMatrix_recover _ _ _ (w 0 1) (w 0 3) ?_ ?_, ?_⟩
  · simp [ex1Answer0, ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair,
      ex1CacheBit, ex1UncachedBit, θ]
    ring
  · simp [ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair, ex1CacheBit,
      ex1UncachedBit, θ]
    ring
  · simp [ex1Answer1, ex1QueryFn, ex1Pair, ex1CacheBit, ex1UncachedBit]
    ring

/-- `example1Scheme` uses uncoded prefetching. -/
theorem example1_isUncodedPrefetching : example1Scheme.IsUncodedPrefetching := by
  rw [PrivateRetrievalScheme.isUncodedPrefetching_def]
  intro u
  let eL : Fin 6 ≃ Fin example1Scheme.msgLen := finCongr example1Scheme_msgLen.symm
  let bU : Fin example1Scheme.msgLen := eL (ex1CacheBit u)
  let coords : Finset (Fin 2 × Fin example1Scheme.msgLen) := {(0, bU), (1, bU)}
  let toFun : example1Scheme.Cache u → (coords → ZMod 2) := fun z x ↦
    (example1SchemeCacheEquiv u z) x.1.1
  let invFun : (coords → ZMod 2) → example1Scheme.Cache u := fun f ↦
    (example1SchemeCacheEquiv u).symm fun k ↦ match k with
      | 0 => f ⟨(0, bU), by simp [coords]⟩
      | 1 => f ⟨(1, bU), by simp [coords]⟩
  refine ⟨coords, ⟨toFun, invFun, ?_, ?_⟩, fun w x ↦ ?_⟩
  · intro z
    apply (example1SchemeCacheEquiv u).injective
    ext k; fin_cases k <;> rfl
  · intro f
    ext ⟨⟨k, j⟩, hx⟩
    simp only [coords, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rcases x with ⟨⟨k, j⟩, hx⟩
    simp only [coords, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases u <;> rfl

/-- `example1Scheme` satisfies normalized cache memory budget `M ≤ 1 / 3`. -/
theorem example1_hasMemoryAtMost : example1Scheme.HasMemoryAtMost (1 / 3) := by
  refine PrivateRetrievalScheme.hasMemoryAtMost_of_cache_equiv_bits example1Scheme fun u ↦ ?_
  refine ⟨2, ?_, ⟨example1SchemeCacheEquiv u⟩⟩
  norm_num [example1Scheme_msgLen]

private def ex1Decode (u : Fin 3) (q : Fin 2 → Fin 3 → Fin 4 → ZMod 2)
    (a0 : Fin 3 → ZMod 2) (a1 : Fin 3 → Fin 2 → ZMod 2) (z : Fin 2 → ZMod 2) :
    Fin 6 → ZMod 2 :=
  match u with
  | 0 =>
    if q 1 0 3 = q 0 0 3 then
      let v1 := Matrix.mulVec (binPairMatrix (q 0 0 1))⁻¹
        ![a0 0 - a1 0 1 - (q 0 0 0 * z 0 + (q 0 0 2 - q 1 0 2) * z 1),
          a1 0 0 - q 1 0 0 * z 0]
      let v2 := Matrix.mulVec (binPairMatrix (q 0 1 1))⁻¹
        ![a0 1 - a1 1 1 - (q 0 1 0 * z 0 + (q 0 1 2 - q 1 1 2) * z 1),
          a1 1 0 - q 1 1 0 * z 0]
      ![z 0, v1 0, v2 0, v1 1, v2 1, a1 2 0 - q 1 2 0 * v1 0 - q 1 2 1 * v2 0]
    else
      let v1 := Matrix.mulVec (binPairMatrix (q 0 0 3))⁻¹
        ![a0 0 - a1 0 0 - ((q 0 0 0 - q 1 0 0) * z 0 + q 0 0 2 * z 1),
          a1 0 1 - q 1 0 2 * z 1]
      let v2 := Matrix.mulVec (binPairMatrix (q 0 1 3))⁻¹
        ![a0 1 - a1 1 0 - ((q 0 1 0 - q 1 1 0) * z 0 + q 0 1 2 * z 1),
          a1 1 1 - q 1 1 2 * z 1]
      ![z 1, v1 0, v2 0, v1 1, v2 1, a1 2 1 - q 1 2 2 * v1 0 - q 1 2 3 * v2 0]
  | 1 =>
    if q 1 0 2 = q 0 0 2 then
      let v0 := Matrix.mulVec (binPairMatrix (q 0 0 0))⁻¹
        ![a0 0 - a1 0 1 - (q 0 0 1 * z 0 + (q 0 0 3 - q 1 0 3) * z 1),
          a1 0 0 - q 1 0 1 * z 0]
      let v2 := Matrix.mulVec (binPairMatrix (q 0 2 1))⁻¹
        ![a0 2 - a1 2 1 - (q 0 2 0 * z 0 + (q 0 2 2 - q 1 2 2) * z 1),
          a1 2 0 - q 1 2 0 * z 0]
      ![v0 0, z 0, v2 0, v0 1, a1 1 0 - q 1 1 0 * v0 0 - q 1 1 1 * v2 0, v2 1]
    else
      let v0 := Matrix.mulVec (binPairMatrix (q 0 0 2))⁻¹
        ![a0 0 - a1 0 0 - ((q 0 0 1 - q 1 0 1) * z 0 + q 0 0 3 * z 1),
          a1 0 1 - q 1 0 3 * z 1]
      let v2 := Matrix.mulVec (binPairMatrix (q 0 2 3))⁻¹
        ![a0 2 - a1 2 0 - ((q 0 2 0 - q 1 2 0) * z 0 + q 0 2 2 * z 1),
          a1 2 1 - q 1 2 2 * z 1]
      ![v0 0, z 1, v2 0, v0 1, a1 1 1 - q 1 1 2 * v0 0 - q 1 1 3 * v2 0, v2 1]
  | 2 =>
    if q 1 1 2 = q 0 1 2 then
      let v0 := Matrix.mulVec (binPairMatrix (q 0 1 0))⁻¹
        ![a0 1 - a1 1 1 - (q 0 1 1 * z 0 + (q 0 1 3 - q 1 1 3) * z 1),
          a1 1 0 - q 1 1 1 * z 0]
      let v1 := Matrix.mulVec (binPairMatrix (q 0 2 0))⁻¹
        ![a0 2 - a1 2 1 - (q 0 2 1 * z 0 + (q 0 2 3 - q 1 2 3) * z 1),
          a1 2 0 - q 1 2 1 * z 0]
      ![v0 0, v1 0, z 0, a1 0 0 - q 1 0 0 * v0 0 - q 1 0 1 * v1 0, v0 1, v1 1]
    else
      let v0 := Matrix.mulVec (binPairMatrix (q 0 1 2))⁻¹
        ![a0 1 - a1 1 0 - ((q 0 1 1 - q 1 1 1) * z 0 + q 0 1 3 * z 1),
          a1 1 1 - q 1 1 3 * z 1]
      let v1 := Matrix.mulVec (binPairMatrix (q 0 2 2))⁻¹
        ![a0 2 - a1 2 0 - ((q 0 2 1 - q 1 2 1) * z 0 + q 0 2 3 * z 1),
          a1 2 1 - q 1 2 3 * z 1]
      ![v0 0, v1 0, z 1, a1 0 1 - q 1 0 2 * v0 0 - q 1 0 3 * v1 0, v0 1, v1 1]

private lemma ex1Decode_eq (u : Fin 3) (w : Fin 2 → Fin 6 → ZMod 2) (θ : Fin 3 → Fin 2)
    (r : Fin 3 → Fin 4 → ZMod 2) :
    ex1Decode u (ex1QueryFn θ r) (ex1Answer0 (ex1QueryFn θ r 0) w)
      (ex1Answer1 (ex1QueryFn θ r 1) w) (ex1CacheFn u w) = w (θ u) := by
  have h2z : (2 : ZMod 2) = 0 := rfl
  fin_cases u
  · have hx0 : θ 0 = 0 ∨ θ 0 = 1 := by generalize θ 0 = x; fin_cases x <;> simp
    rcases hx0 with h0 | h0
    · have hcond : ex1QueryFn θ r 1 0 3 = ex1QueryFn θ r 0 0 3 := by
        simp [ex1QueryFn, ex1QueryShift, ex1Pair, h0]
      dsimp only [ex1Decode]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
        binPairMatrix_recover (ex1QueryFn θ r 0 0 1) _ _ (w 0 1) (w 0 3)
          (by simp [ex1Answer0, ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair, ex1CacheFn,
                ex1CacheBit, ex1UncachedBit, h0]
              ring_nf
              simp only [h2z, mul_zero, sub_zero])
          (by simp [ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair, ex1CacheFn,
                ex1CacheBit, ex1UncachedBit, h0]
              ring),
        binPairMatrix_recover (ex1QueryFn θ r 0 1 1) _ _ (w 0 2) (w 0 4)
          (by simp [ex1Answer0, ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair, ex1CacheFn,
                ex1CacheBit, ex1UncachedBit, h0]
              ring_nf
              simp only [h2z, mul_zero, sub_zero])
          (by simp [ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair, ex1CacheFn,
                ex1CacheBit, ex1UncachedBit, h0]
              ring)]
      ext j; fin_cases j
      all_goals simp [ex1CacheFn, ex1Answer1, ex1QueryFn, ex1Pair, ex1CacheBit, ex1UncachedBit, h0]
      ring
    · have hcond : ex1QueryFn θ r 1 0 3 ≠ ex1QueryFn θ r 0 0 3 := by
        simp [ex1QueryFn, ex1QueryShift, ex1Pair, h0]
      dsimp only [ex1Decode]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
        binPairMatrix_recover (ex1QueryFn θ r 0 0 3) _ _ (w 1 1) (w 1 3)
          (by simp [ex1Answer0, ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair, ex1CacheFn,
                ex1CacheBit, ex1UncachedBit, h0]
              ring_nf
              simp only [h2z, mul_zero, neg_zero, zero_add])
          (by simp [ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair, ex1CacheFn,
                ex1CacheBit, ex1UncachedBit, h0]
              ring),
        binPairMatrix_recover (ex1QueryFn θ r 0 1 3) _ _ (w 1 2) (w 1 4)
          (by simp [ex1Answer0, ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair, ex1CacheFn,
                ex1CacheBit, ex1UncachedBit, h0]
              ring_nf
              simp only [h2z, mul_zero, neg_zero, zero_add])
          (by simp [ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair, ex1CacheFn,
                ex1CacheBit, ex1UncachedBit, h0]
              ring)]
      ext j; fin_cases j
      all_goals simp [ex1CacheFn, ex1Answer1, ex1QueryFn, ex1Pair, ex1CacheBit, ex1UncachedBit, h0]
      ring
  · have hx1 : θ 1 = 0 ∨ θ 1 = 1 := by generalize θ 1 = x; fin_cases x <;> simp
    rcases hx1 with h1 | h1
    · have hcond : ex1QueryFn θ r 1 0 2 = ex1QueryFn θ r 0 0 2 := by
        simp [ex1QueryFn, ex1QueryShift, ex1Pair, h1]
      dsimp only [ex1Decode]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
        binPairMatrix_recover (ex1QueryFn θ r 0 0 0) _ _ (w 0 0) (w 0 3)
          (by simp [ex1Answer0, ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair, ex1CacheFn,
                ex1CacheBit, ex1UncachedBit, h1]
              ring_nf
              simp only [h2z, mul_zero, sub_zero])
          (by simp [ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair, ex1CacheFn,
                ex1CacheBit, ex1UncachedBit, h1]
              ring),
        binPairMatrix_recover (ex1QueryFn θ r 0 2 1) _ _ (w 0 2) (w 0 5)
          (by simp [ex1Answer0, ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair, ex1CacheFn,
                ex1CacheBit, ex1UncachedBit, h1]
              ring_nf
              simp only [h2z, mul_zero, sub_zero])
          (by simp [ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair, ex1CacheFn,
                ex1CacheBit, ex1UncachedBit, h1]
              ring)]
      ext j; fin_cases j
      all_goals simp [ex1CacheFn, ex1Answer1, ex1QueryFn, ex1Pair, ex1CacheBit, ex1UncachedBit, h1]
      ring
    · have hcond : ex1QueryFn θ r 1 0 2 ≠ ex1QueryFn θ r 0 0 2 := by
        simp [ex1QueryFn, ex1QueryShift, ex1Pair, h1]
      dsimp only [ex1Decode]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
        binPairMatrix_recover (ex1QueryFn θ r 0 0 2) _ _ (w 1 0) (w 1 3)
          (by simp [ex1Answer0, ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair, ex1CacheFn,
                ex1CacheBit, ex1UncachedBit, h1]
              ring_nf
              simp only [h2z, mul_zero, neg_zero, zero_add])
          (by simp [ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair, ex1CacheFn,
                ex1CacheBit, ex1UncachedBit, h1]
              ring),
        binPairMatrix_recover (ex1QueryFn θ r 0 2 3) _ _ (w 1 2) (w 1 5)
          (by simp [ex1Answer0, ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair, ex1CacheFn,
                ex1CacheBit, ex1UncachedBit, h1]
              ring_nf
              simp only [h2z, mul_zero, neg_zero, zero_add])
          (by simp [ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair, ex1CacheFn,
                ex1CacheBit, ex1UncachedBit, h1]
              ring)]
      ext j; fin_cases j
      all_goals simp [ex1CacheFn, ex1Answer1, ex1QueryFn, ex1Pair, ex1CacheBit, ex1UncachedBit, h1]
      ring
  · have hx2 : θ 2 = 0 ∨ θ 2 = 1 := by generalize θ 2 = x; fin_cases x <;> simp
    rcases hx2 with h2 | h2
    · have hcond : ex1QueryFn θ r 1 1 2 = ex1QueryFn θ r 0 1 2 := by
        simp [ex1QueryFn, ex1QueryShift, ex1Pair, h2]
      dsimp only [ex1Decode]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
        binPairMatrix_recover (ex1QueryFn θ r 0 1 0) _ _ (w 0 0) (w 0 4)
          (by simp [ex1Answer0, ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair, ex1CacheFn,
                ex1CacheBit, ex1UncachedBit, h2]
              ring_nf
              simp only [h2z, mul_zero, sub_zero])
          (by simp [ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair, ex1CacheFn,
                ex1CacheBit, ex1UncachedBit, h2]
              ring),
        binPairMatrix_recover (ex1QueryFn θ r 0 2 0) _ _ (w 0 1) (w 0 5)
          (by simp [ex1Answer0, ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair, ex1CacheFn,
                ex1CacheBit, ex1UncachedBit, h2]
              ring_nf
              simp only [h2z, mul_zero, sub_zero])
          (by simp [ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair, ex1CacheFn,
                ex1CacheBit, ex1UncachedBit, h2]
              ring)]
      ext j; fin_cases j
      all_goals simp [ex1CacheFn, ex1Answer1, ex1QueryFn, ex1Pair, ex1CacheBit, ex1UncachedBit, h2]
      ring
    · have hcond : ex1QueryFn θ r 1 1 2 ≠ ex1QueryFn θ r 0 1 2 := by
        simp [ex1QueryFn, ex1QueryShift, ex1Pair, h2]
      dsimp only [ex1Decode]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
        binPairMatrix_recover (ex1QueryFn θ r 0 1 2) _ _ (w 1 0) (w 1 4)
          (by simp [ex1Answer0, ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair, ex1CacheFn,
                ex1CacheBit, ex1UncachedBit, h2]
              ring_nf
              simp only [h2z, mul_zero, neg_zero, zero_add])
          (by simp [ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair, ex1CacheFn,
                ex1CacheBit, ex1UncachedBit, h2]
              ring),
        binPairMatrix_recover (ex1QueryFn θ r 0 2 2) _ _ (w 1 1) (w 1 5)
          (by simp [ex1Answer0, ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair, ex1CacheFn,
                ex1CacheBit, ex1UncachedBit, h2]
              ring_nf
              simp only [h2z, mul_zero, neg_zero, zero_add])
          (by simp [ex1Answer1, ex1QueryFn, ex1QueryShift, ex1Pair, ex1CacheFn,
                ex1CacheBit, ex1UncachedBit, h2]
              ring)]
      ext j; fin_cases j
      all_goals simp [ex1CacheFn, ex1Answer1, ex1QueryFn, ex1Pair, ex1CacheBit, ex1UncachedBit, h2]
      ring

/-- `example1Scheme` is deterministically decodable for every demand distribution. -/
theorem example1_isDecodable (demandPMF : PMF (Fin 3 → Fin 2)) :
    example1Scheme.IsDecodable demandPMF := by
  let eL : Fin 6 ≃ Fin example1Scheme.msgLen := finCongr example1Scheme_msgLen.symm
  refine isDecodable_of_queryDecoder example1Scheme
    (fun u q a z j ↦ ex1Decode u (fun n ↦ example1SchemeQueryEquiv n (q n))
      (example1SchemeAnswer0Equiv (a 0)) (example1SchemeAnswer1Equiv (a 1))
      (example1SchemeCacheEquiv u z) (eL.symm j))
    (fun u w θ r ↦ ?_) demandPMF
  ext j
  have h := congrFun (ex1Decode_eq u (fun k i ↦ w k (eL i)) θ (example1SchemeQueryRandEquiv r))
    (eL.symm j)
  exact h.trans (by simp : w (θ u) (eL (eL.symm j)) = w (θ u) j)

/-- `example1Scheme` satisfies database-wise privacy for every demand distribution. -/
theorem example1_isPrivate (demandPMF : PMF (Fin 3 → Fin 2)) :
    example1Scheme.IsPrivate demandPMF := by
  refine isPrivate_of_marginal_query_eq example1Scheme
    (fun n ↦ (PMF.uniformFintype (Fin 3 → Fin 4 → ZMod 2)).map
      (example1SchemeQueryEquiv n).symm) ?_ demandPMF
  intro n θ; fin_cases n
  · ext q; rw [PMF.map_apply, tsum_fintype, PMF.map_apply, tsum_fintype]
    refine Fintype.sum_equiv example1SchemeQueryRandEquiv _ _ fun r ↦ ?_
    dsimp only [example1Scheme, example1SchemeQueryEquiv, example1SchemeQueryRandEquiv,
      Equiv.refl_apply, Equiv.refl_symm, id_eq, ex1QueryFn]
    rw [PMF.uniformFintype_apply]; split_ifs <;> rfl
  · ext q; rw [PMF.map_apply, tsum_fintype, PMF.map_apply, tsum_fintype]
    let q' : Fin 3 → Fin 4 → ZMod 2 := example1SchemeQueryEquiv 1 q
    let r0 : Fin 3 → Fin 4 → ZMod 2 := fun i j ↦ q' i j - ex1QueryShift θ i j
    rw [Finset.sum_eq_single ((example1SchemeQueryRandEquiv).symm r0), Finset.sum_eq_single q']
    · have h1 : example1Scheme.queryFn θ (example1SchemeQueryRandEquiv.symm r0) 1 = q := by
        apply (example1SchemeQueryEquiv 1).injective; ext i j
        exact (by dsimp only [ex1QueryFn, r0]; ring : ex1QueryFn θ r0 1 i j = q' i j)
      have h2 : example1Scheme.queryPMF (example1SchemeQueryRandEquiv.symm r0) =
          PMF.uniformFintype (Fin 3 → Fin 4 → ZMod 2) q' := by
        simp only [PMF.uniformFintype_apply]; rfl
      dsimp only [q']; simp [h1, h2]
    · intro x _ hne
      have hne' : q ≠ (example1SchemeQueryEquiv 1).symm x := fun heq ↦
        hne (by simpa [q'] using (congrArg (example1SchemeQueryEquiv 1) heq).symm)
      simp [hne']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro r _ hne
      have hne' : q ≠ example1Scheme.queryFn θ r 1 := by
        intro heq; apply hne; apply example1SchemeQueryRandEquiv.injective; ext i j
        have hij := congrArg (fun f ↦ example1SchemeQueryEquiv 1 f i j) heq
        change q' i j = ex1QueryFn θ (example1SchemeQueryRandEquiv r) 1 i j at hij
        dsimp only [ex1QueryFn] at hij; rw [Equiv.apply_symm_apply]; dsimp only [r0]; rw [hij]; ring
      simp [hne']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

private def ex1EquivW0 :
    (Fin 2 → Fin 6 → ZMod 2) ≃ ((Fin 3 → ZMod 2) × ((Fin 3 → ZMod 2) × (Fin 6 → ZMod 2))) where
  toFun w := (fun i ↦ w 0 (ex1UncachedBit i), (fun u ↦ w 0 (ex1CacheBit u), w 1))
  invFun p k j := match k with
    | 0 => if h : j.1 < 3 then p.2.1 ⟨j.1, h⟩ else p.1 ⟨j.1 - 3, by omega⟩
    | 1 => p.2.2 j
  left_inv w := by
    ext k j; fin_cases k
    · by_cases h : j.1 < 3
      · simp [h, ex1CacheBit]
      · simp only [h, ↓reduceDIte, ex1UncachedBit]; congr 1; exact Fin.ext (by simp; omega)
    · rfl
  right_inv p := by ext <;> [simp [ex1UncachedBit]; simp [ex1CacheBit]; rfl]

private def ex1EquivW1 :
    (Fin 2 → Fin 6 → ZMod 2) ≃ ((Fin 6 → ZMod 2) × (Fin 2 → Fin 3 → ZMod 2)) where
  toFun w :=
    (fun s ↦ if h : s.1 < 3 then w 0 (ex1UncachedBit ⟨s.1, h⟩)
        else w 1 (ex1UncachedBit ⟨s.1 - 3, by omega⟩),
      fun k u ↦ w k (ex1CacheBit u))
  invFun p k j :=
    if h : j.1 < 3 then p.2 k ⟨j.1, h⟩
    else match k with
      | 0 => p.1 ⟨j.1 - 3, by omega⟩
      | 1 => p.1 ⟨j.1, by omega⟩
  left_inv w := by
    ext k j; by_cases h : j.1 < 3
    · simp [h, ex1CacheBit]
    · fin_cases k <;> simp only [h, ↓reduceDIte, ex1UncachedBit]
      · have hlt : j.1 - 3 < 3 := by omega
        simp only [hlt, ↓reduceDIte]; congr 1; exact Fin.ext (by simp; omega)
      · congr 1; exact Fin.ext (by simp; omega)
  right_inv p := by
    ext
    · rename_i s; by_cases h : s.1 < 3
      · simp [h, ex1UncachedBit]
      · simp only [h, ↓reduceDIte]
        have hfin : ex1UncachedBit ⟨s.1 - 3, by omega⟩ = s := by ext; dsimp [ex1UncachedBit]; omega
        simp only [hfin, h, ↓reduceDIte]
    · simp [ex1CacheBit]

/-- Total download entropy of `example1Scheme` is `9` bits (`3` from DB `0` and `6` from DB `1`). -/
theorem example1_downloadBits (demandPMF : PMF (Fin 3 → Fin 2)) :
    example1Scheme.downloadBits demandPMF = 9 := by
  rw [PrivateRetrievalScheme.downloadBits_def, Fin.sum_univ_two, add_div]
  let eL : Fin 6 ≃ Fin example1Scheme.msgLen := finCongr example1Scheme_msgLen.symm
  let eMsg : (Fin 2 → Fin example1Scheme.msgLen → ZMod 2) ≃ (Fin 2 → Fin 6 → ZMod 2) :=
    Equiv.piCongrRight fun _ ↦ Equiv.piCongrLeft' _ eL.symm
  have h0 : InformationTheory.shannonEntropyRVReal (example1Scheme.answerRV 0)
      (example1Scheme.jointMeasure demandPMF) / Real.log 2 = (3 : ℕ) := by
    refine answerRV_entropy_eq_of_equiv example1Scheme 0 example1SchemeAnswer0Equiv
      (eMsg.trans ex1EquivW0)
      (fun θ r rest i ↦
        (example1SchemeQueryRandEquiv r) i 0 * rest.1 (ex1Pair i).1 +
        (example1SchemeQueryRandEquiv r) i 1 * rest.1 (ex1Pair i).2 +
        (example1SchemeQueryRandEquiv r) i 2 * rest.2 (ex1CacheBit (ex1Pair i).1) +
        (example1SchemeQueryRandEquiv r) i 3 * rest.2 (ex1CacheBit (ex1Pair i).2) +
        rest.2 (ex1UncachedBit i)) ?_ demandPMF
    intro θ r x rest; ext i
    have hsym : (eMsg.trans ex1EquivW0).symm (x, rest) =
        fun k j ↦ (ex1EquivW0.symm (x, rest)) k (eL.symm j) := rfl
    rw [hsym]; dsimp only [example1Scheme, example1SchemeAnswer0Equiv, Equiv.refl_apply]
    change ex1Answer0 (ex1QueryFn θ (example1SchemeQueryRandEquiv r) 0)
      (fun k j ↦ ex1EquivW0.symm (x, rest) k (eL.symm (eL j))) i = x i + _
    simp only [Equiv.symm_apply_apply]; generalize example1SchemeQueryRandEquiv r = q
    fin_cases i <;>
      (simp [ex1Answer0, ex1QueryFn, ex1EquivW0, ex1Pair, ex1CacheBit, ex1UncachedBit]; ring)
  have h1 : InformationTheory.shannonEntropyRVReal (example1Scheme.answerRV 1)
      (example1Scheme.jointMeasure demandPMF) / Real.log 2 = (6 : ℕ) := by
    refine answerRV_entropy_eq_of_equiv example1Scheme 1
      (example1SchemeAnswer1Equiv.trans ex1EquivA1) (eMsg.trans ex1EquivW1)
      (fun θ r rest s ↦
        if h : s.1 < 3 then
          (ex1QueryFn θ (example1SchemeQueryRandEquiv r) 1) ⟨s.1, h⟩ 0 *
            rest 0 (ex1Pair ⟨s.1, h⟩).1 +
          (ex1QueryFn θ (example1SchemeQueryRandEquiv r) 1) ⟨s.1, h⟩ 1 *
            rest 0 (ex1Pair ⟨s.1, h⟩).2
        else
          (ex1QueryFn θ (example1SchemeQueryRandEquiv r) 1) ⟨s.1 - 3, by omega⟩ 2 *
            rest 1 (ex1Pair ⟨s.1 - 3, by omega⟩).1 +
          (ex1QueryFn θ (example1SchemeQueryRandEquiv r) 1) ⟨s.1 - 3, by omega⟩ 3 *
            rest 1 (ex1Pair ⟨s.1 - 3, by omega⟩).2) ?_ demandPMF
    intro θ r x rest; ext s
    have hsym : (eMsg.trans ex1EquivW1).symm (x, rest) =
        fun k j ↦ (ex1EquivW1.symm (x, rest)) k (eL.symm j) := rfl
    rw [hsym, Equiv.trans_apply]
    change ex1EquivA1 (ex1EquivA1.symm (ex1EquivA1 (ex1Answer1
      (ex1QueryFn θ (example1SchemeQueryRandEquiv r) 1)
      (fun k j ↦ ex1EquivW1.symm (x, rest) k (eL.symm (eL j)))))) s = x s + _
    rw [ex1EquivA1.apply_symm_apply]; simp only [Equiv.symm_apply_apply]
    fin_cases s <;>
      (simp [ex1EquivA1, ex1Answer1, ex1EquivW1, ex1Pair, ex1CacheBit, ex1UncachedBit]; ring)
  rw [h0, h1]; norm_num

/-- Normalized download load of `example1Scheme` is `9 / 6 = 3 / 2`. -/
theorem example1_load (demandPMF : PMF (Fin 3 → Fin 2)) :
    example1Scheme.load demandPMF = 3 / 2 := by
  rw [PrivateRetrievalScheme.load_def, example1_downloadBits, example1Scheme_msgLen]; norm_num

/-- Exact finite-blocklength achievability of `(1 / 3, 3 / 2)` for `(K, Ku, N) = (2, 3, 2)` via
`example1Scheme`. -/
theorem example1_isExactAchievable : IsExactAchievable 2 3 2 (1 / 3) (3 / 2) := by
  rw [isExactAchievable_def]
  refine ⟨example1Scheme, by rw [example1Scheme_msgLen]; norm_num, example1_isUncodedPrefetching,
    example1_hasMemoryAtMost, fun demandPMF _ ↦
      ⟨example1_isDecodable demandPMF, example1_isPrivate demandPMF,
        (example1_load demandPMF).le⟩⟩

/-! ### 3. Example 2: `(K, Ku, N) = (2, 3, 2)`, `t = 2`, `L = 4`, `(1, 3/4)` -/

/-- The corner point `(M₂, R₂)` at `t = 2` for `(K, Ku, N) = (2, 3, 2)` is `(1, 3/4)`. -/
theorem example2_corner_values :
    cornerMemory 2 3 2 2 = 1 ∧ cornerLoad 2 3 2 2 = 3 / 4 := by
  rw [cornerMemory_def, cornerLoad_def, cornerMemory_def]
  norm_num

/-- Bit indices `Fin 4` cached by user `u ∈ Fin 3` in `example2Scheme`:
`{1, 2}`, `{0, 2}`, `{0, 1}`. -/
def ex2CacheIdx (u : Fin 3) (j : Fin 2) : Fin 4 :=
  match u, j with | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 2 | 2, 0 => 0 | 2, 1 => 1

/-- The `3 × 8` binary encoding matrix of `example2Scheme`. -/
def ex2Matrix (u11 u12 u13 v11 v12 v13 g11 g12 g13 g21 g22 g23 : ZMod 2) :
    Matrix (Fin 3) (Fin 8) (ZMod 2) :=
  Matrix.of fun row col ↦ match row, col with
    | 0, 0 => u11 | 0, 1 => u12 | 0, 2 => u13 | 0, 3 => 1
    | 0, 4 => v11 | 0, 5 => v12 | 0, 6 => v13 | 0, 7 => 1
    | 1, 0 => g11 | 1, 1 => g12 | 1, 2 => g13 | 1, 3 => 1
    | 1, 4 => 0   | 1, 5 => 0   | 1, 6 => 0   | 1, 7 => 0
    | 2, 0 => 0   | 2, 1 => 0   | 2, 2 => 0   | 2, 3 => 0
    | 2, 4 => g21 | 2, 5 => g22 | 2, 6 => g23 | 2, 7 => 1

/-- Stacked `8`-bit message vector `[A_{(1:4)}^T; B_{(1:4)}^T]` of `example2Scheme`. -/
def ex2MsgVec (w : Fin 2 → Fin 4 → ZMod 2) (idx : Fin 8) : ZMod 2 :=
  match idx with
  | 0 => w 0 0 | 1 => w 0 1 | 2 => w 0 2 | 3 => w 0 3
  | 4 => w 1 0 | 5 => w 1 1 | 6 => w 1 2 | 7 => w 1 3

private def ex2CacheFn (u : Fin 3) (w : Fin 2 → Fin 4 → ZMod 2) : Fin 2 → Fin 2 → ZMod 2 :=
  fun k j ↦ w k (ex2CacheIdx u j)

private def ex2QueryFn (θ : Fin 3 → Fin 2) (r : Fin 2 → Fin 3 → ZMod 2) :
    Fin 2 → Fin 2 → Fin 3 → ZMod 2
  | 0 => r
  | 1 => fun k u ↦ r k u + (if θ u = k then 1 else 0)

private def ex2Answer0 (q : Fin 2 → Fin 3 → ZMod 2) (w : Fin 2 → Fin 4 → ZMod 2) :
    Fin 1 → ZMod 2 :=
  fun _ ↦
    (∑ u : Fin 3, q 0 u * w 0 ⟨u.1, by omega⟩) + w 0 3 +
    (∑ u : Fin 3, q 1 u * w 1 ⟨u.1, by omega⟩) + w 1 3

private def ex2Answer1 (q : Fin 2 → Fin 3 → ZMod 2) (w : Fin 2 → Fin 4 → ZMod 2) :
    Fin 2 → ZMod 2 :=
  fun k ↦ (∑ u : Fin 3, q k u * w k ⟨u.1, by omega⟩) + w k 3

/-- Explicit `(2, 3, 2)` MuPIR scheme at `t = 2`, `L = 4`, achieving `(M, R) = (1, 3/4)` across
all demand vectors `θ : Fin 3 → Fin 2`. -/
def example2Scheme : PrivateRetrievalScheme 2 3 2 where
  msgLen := 4
  Cache _ := Fin 2 → Fin 2 → ZMod 2
  Query _ := Fin 2 → Fin 3 → ZMod 2
  Answer n := Fin (n.1 + 1) → ZMod 2
  QueryRand := Fin 2 → Fin 3 → ZMod 2
  queryPMF := PMF.uniformFintype (Fin 2 → Fin 3 → ZMod 2)
  cacheFn := ex2CacheFn
  queryFn := ex2QueryFn
  answerFn n := match n with
    | 0 => ex2Answer0
    | 1 => ex2Answer1

lemma example2Scheme_msgLen : example2Scheme.msgLen = 4 := (rfl)
/-- Cache alphabet equivalence for `example2Scheme` at user `u`. -/
def example2SchemeCacheEquiv (u : Fin 3) :
    example2Scheme.Cache u ≃ (Fin 2 → Fin 2 → ZMod 2) := Equiv.refl (example2Scheme.Cache u)
/-- Query alphabet equivalence for `example2Scheme` at database `n`. -/
def example2SchemeQueryEquiv (n : Fin 2) :
    example2Scheme.Query n ≃ (Fin 2 → Fin 3 → ZMod 2) := Equiv.refl (example2Scheme.Query n)
/-- Answer alphabet equivalence for `example2Scheme` at database `0`. -/
def example2SchemeAnswer0Equiv : example2Scheme.Answer 0 ≃ (Fin 1 → ZMod 2) := Equiv.refl _
/-- Answer alphabet equivalence for `example2Scheme` at database `1`. -/
def example2SchemeAnswer1Equiv : example2Scheme.Answer 1 ≃ (Fin 2 → ZMod 2) := Equiv.refl _
/-- Query randomness equivalence for `example2Scheme`. -/
def example2SchemeQueryRandEquiv :
    example2Scheme.QueryRand ≃ (Fin 2 → Fin 3 → ZMod 2) := Equiv.refl _

/-- Downloaded answers of `example2Scheme` equal the `3 × 8` matrix `ex2Matrix` applied to
`ex2MsgVec w`. -/
theorem example2_eq9 (w : Fin 2 → Fin 4 → ZMod 2) (θ : Fin 3 → Fin 2)
    (r : Fin 2 → Fin 3 → ZMod 2) :
    let eL : Fin 4 ≃ Fin example2Scheme.msgLen := finCongr example2Scheme_msgLen.symm
    let w' : Fin 2 → Fin example2Scheme.msgLen → ZMod 2 := fun k j ↦ w k (eL.symm j)
    let r' : example2Scheme.QueryRand := example2SchemeQueryRandEquiv.symm r
    ![example2SchemeAnswer0Equiv
        (example2Scheme.answerFn 0 (example2Scheme.queryFn θ r' 0) w') 0,
      example2SchemeAnswer1Equiv
        (example2Scheme.answerFn 1 (example2Scheme.queryFn θ r' 1) w') 0,
      example2SchemeAnswer1Equiv
        (example2Scheme.answerFn 1 (example2Scheme.queryFn θ r' 1) w') 1] =
      Matrix.mulVec (ex2Matrix (u11 := r 0 0) (u12 := r 0 1) (u13 := r 0 2)
        (v11 := r 1 0) (v12 := r 1 1) (v13 := r 1 2)
        (g11 := r 0 0 + if θ 0 = 0 then 1 else 0)
        (g12 := r 0 1 + if θ 1 = 0 then 1 else 0)
        (g13 := r 0 2 + if θ 2 = 0 then 1 else 0)
        (g21 := r 1 0 + if θ 0 = 1 then 1 else 0)
        (g22 := r 1 1 + if θ 1 = 1 then 1 else 0)
        (g23 := r 1 2 + if θ 2 = 1 then 1 else 0))
        (ex2MsgVec w) := by
  intro eL w' r'
  have hf0 : (⟨(0 : Fin 3).1, by omega⟩ : Fin 4) = 0 := rfl
  have hf1 : (⟨(1 : Fin 3).1, by omega⟩ : Fin 4) = 1 := rfl
  have hf2 : (⟨(2 : Fin 3).1, by omega⟩ : Fin 4) = 2 := rfl
  ext row; fin_cases row
  · change ex2Answer0 (ex2QueryFn θ r 0) (fun k j ↦ w k (eL.symm (eL j))) 0 = _
    simp only [Equiv.symm_apply_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, ex2Matrix,
      Matrix.of_apply, ex2Answer0, ex2QueryFn, Fin.sum_univ_three, ex2MsgVec, hf0, hf1, hf2]
    ring
  · change ex2Answer1 (ex2QueryFn θ r 1) (fun k j ↦ w k (eL.symm (eL j))) 0 = _
    simp only [Equiv.symm_apply_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, ex2Matrix,
      Matrix.of_apply, ex2Answer1, ex2QueryFn, Fin.sum_univ_three, ex2MsgVec, hf0, hf1, hf2]
    ring
  · change ex2Answer1 (ex2QueryFn θ r 1) (fun k j ↦ w k (eL.symm (eL j))) 1 = _
    simp only [Equiv.symm_apply_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, ex2Matrix,
      Matrix.of_apply, ex2Answer1, ex2QueryFn, Fin.sum_univ_three, ex2MsgVec, hf0, hf1, hf2]
    ring

/-- `example2Scheme` uses uncoded prefetching. -/
theorem example2_isUncodedPrefetching : example2Scheme.IsUncodedPrefetching := by
  rw [PrivateRetrievalScheme.isUncodedPrefetching_def]; intro u
  let eL : Fin 4 ≃ Fin example2Scheme.msgLen := finCongr example2Scheme_msgLen.symm
  let c0 : Fin example2Scheme.msgLen := eL (ex2CacheIdx u 0)
  let c1 : Fin example2Scheme.msgLen := eL (ex2CacheIdx u 1)
  let coords : Finset (Fin 2 × Fin example2Scheme.msgLen) :=
    {(0, c0), (0, c1), (1, c0), (1, c1)}
  let toFun : example2Scheme.Cache u → (coords → ZMod 2) := fun z x ↦
    (example2SchemeCacheEquiv u z) x.1.1 (if x.1.2 = c0 then 0 else 1)
  let invFun : (coords → ZMod 2) → example2Scheme.Cache u := fun f ↦
    (example2SchemeCacheEquiv u).symm fun k j ↦ match j with
      | 0 => f ⟨(k, c0), by fin_cases k <;> simp [coords]⟩
      | 1 => f ⟨(k, c1), by fin_cases k <;> simp [coords]⟩
  have hne : c0 ≠ c1 := fun heq ↦ by
    have hidx := eL.injective heq; fin_cases u <;> revert hidx <;> decide
  refine ⟨coords, ⟨toFun, invFun, ?_, ?_⟩, fun w x ↦ ?_⟩
  · intro z; apply (example2SchemeCacheEquiv u).injective; ext k j
    fin_cases j <;> simp [toFun, invFun, hne.symm]
  · intro f; ext ⟨⟨k, i⟩, hx⟩
    simp only [coords, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [toFun, invFun, hne.symm]
  · rcases x with ⟨⟨k, i⟩, hx⟩
    simp only [coords, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases u <;> rfl

/-- `example2Scheme` satisfies normalized cache memory budget `M ≤ 1`. -/
theorem example2_hasMemoryAtMost : example2Scheme.HasMemoryAtMost 1 := by
  refine PrivateRetrievalScheme.hasMemoryAtMost_of_cache_equiv_bits example2Scheme fun u ↦ ?_
  let e : (Fin 2 → Fin 2 → ZMod 2) ≃ (Fin 4 → ZMod 2) :=
    { toFun := fun z s ↦ match s with | 0 => z 0 0 | 1 => z 0 1 | 2 => z 1 0 | 3 => z 1 1
      invFun := fun f k j ↦ match k, j with
        | 0, 0 => f 0 | 0, 1 => f 1 | 1, 0 => f 2 | 1, 1 => f 3
      left_inv := fun z ↦ by ext k j; fin_cases k <;> fin_cases j <;> rfl
      right_inv := fun f ↦ by ext s; fin_cases s <;> rfl }
  exact ⟨4, by norm_num [example2Scheme_msgLen], ⟨(example2SchemeCacheEquiv u).trans e⟩⟩

private def ex2Decode (u : Fin 3) (q : Fin 2 → Fin 2 → Fin 3 → ZMod 2)
    (a0 : Fin 1 → ZMod 2) (a1 : Fin 2 → ZMod 2) (z : Fin 2 → Fin 2 → ZMod 2) :
    Fin 4 → ZMod 2 :=
  match u with
  | 0 =>
    if q 1 1 0 = q 0 1 0 then
      let v := Matrix.mulVec (binPairMatrix (q 0 0 0))⁻¹
        ![a0 0 - a1 1 - (q 0 0 1 * z 0 0 + q 0 0 2 * z 0 1 +
            (q 0 1 1 - q 1 1 1) * z 1 0 + (q 0 1 2 - q 1 1 2) * z 1 1),
          a1 0 - (q 1 0 1 * z 0 0 + q 1 0 2 * z 0 1)]
      ![v 0, z 0 0, z 0 1, v 1]
    else
      let v := Matrix.mulVec (binPairMatrix (q 0 1 0))⁻¹
        ![a0 0 - a1 0 - ((q 0 0 1 - q 1 0 1) * z 0 0 + (q 0 0 2 - q 1 0 2) * z 0 1 +
            q 0 1 1 * z 1 0 + q 0 1 2 * z 1 1),
          a1 1 - (q 1 1 1 * z 1 0 + q 1 1 2 * z 1 1)]
      ![v 0, z 1 0, z 1 1, v 1]
  | 1 =>
    if q 1 1 1 = q 0 1 1 then
      let v := Matrix.mulVec (binPairMatrix (q 0 0 1))⁻¹
        ![a0 0 - a1 1 - (q 0 0 0 * z 0 0 + q 0 0 2 * z 0 1 +
            (q 0 1 0 - q 1 1 0) * z 1 0 + (q 0 1 2 - q 1 1 2) * z 1 1),
          a1 0 - (q 1 0 0 * z 0 0 + q 1 0 2 * z 0 1)]
      ![z 0 0, v 0, z 0 1, v 1]
    else
      let v := Matrix.mulVec (binPairMatrix (q 0 1 1))⁻¹
        ![a0 0 - a1 0 - ((q 0 0 0 - q 1 0 0) * z 0 0 + (q 0 0 2 - q 1 0 2) * z 0 1 +
            q 0 1 0 * z 1 0 + q 0 1 2 * z 1 1),
          a1 1 - (q 1 1 0 * z 1 0 + q 1 1 2 * z 1 1)]
      ![z 1 0, v 0, z 1 1, v 1]
  | 2 =>
    if q 1 1 2 = q 0 1 2 then
      let v := Matrix.mulVec (binPairMatrix (q 0 0 2))⁻¹
        ![a0 0 - a1 1 - (q 0 0 0 * z 0 0 + q 0 0 1 * z 0 1 +
            (q 0 1 0 - q 1 1 0) * z 1 0 + (q 0 1 1 - q 1 1 1) * z 1 1),
          a1 0 - (q 1 0 0 * z 0 0 + q 1 0 1 * z 0 1)]
      ![z 0 0, z 0 1, v 0, v 1]
    else
      let v := Matrix.mulVec (binPairMatrix (q 0 1 2))⁻¹
        ![a0 0 - a1 0 - ((q 0 0 0 - q 1 0 0) * z 0 0 + (q 0 0 1 - q 1 0 1) * z 0 1 +
            q 0 1 0 * z 1 0 + q 0 1 1 * z 1 1),
          a1 1 - (q 1 1 0 * z 1 0 + q 1 1 1 * z 1 1)]
      ![z 1 0, z 1 1, v 0, v 1]

private lemma ex2Decode_eq (u : Fin 3) (w : Fin 2 → Fin 4 → ZMod 2) (θ : Fin 3 → Fin 2)
    (r : Fin 2 → Fin 3 → ZMod 2) :
    ex2Decode u (ex2QueryFn θ r) (ex2Answer0 (ex2QueryFn θ r 0) w)
      (ex2Answer1 (ex2QueryFn θ r 1) w) (ex2CacheFn u w) = w (θ u) := by
  have h2z : (2 : ZMod 2) = 0 := rfl
  fin_cases u
  · have hx0 : θ 0 = 0 ∨ θ 0 = 1 := by generalize θ 0 = x; fin_cases x <;> simp
    rcases hx0 with h0 | h0
    · have hcond : ex2QueryFn θ r 1 1 0 = ex2QueryFn θ r 0 1 0 := by simp [ex2QueryFn, h0]
      dsimp only [ex2Decode]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
        binPairMatrix_recover (ex2QueryFn θ r 0 0 0) _ _ (w 0 0) (w 0 3)
          (by simp [ex2Answer0, ex2Answer1, ex2QueryFn, ex2CacheFn, ex2CacheIdx,
            Fin.sum_univ_three, h0]; split_ifs <;> ring_nf <;>
              simp only [h2z, mul_zero, sub_zero])
          (by simp [ex2Answer1, ex2QueryFn, ex2CacheFn, ex2CacheIdx,
            Fin.sum_univ_three, h0]; ring)]
      ext j; fin_cases j <;> simp [ex2CacheFn, ex2CacheIdx, h0]
    · have hcond : ex2QueryFn θ r 1 1 0 ≠ ex2QueryFn θ r 0 1 0 := by simp [ex2QueryFn, h0]
      dsimp only [ex2Decode]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
        binPairMatrix_recover (ex2QueryFn θ r 0 1 0) _ _ (w 1 0) (w 1 3)
          (by simp [ex2Answer0, ex2Answer1, ex2QueryFn, ex2CacheFn, ex2CacheIdx,
            Fin.sum_univ_three, h0]; split_ifs <;> ring_nf <;>
              simp only [h2z, mul_zero, zero_sub, neg_zero, zero_add])
          (by simp [ex2Answer1, ex2QueryFn, ex2CacheFn, ex2CacheIdx,
            Fin.sum_univ_three, h0]; ring)]
      ext j; fin_cases j <;> simp [ex2CacheFn, ex2CacheIdx, h0]
  · have hx1 : θ 1 = 0 ∨ θ 1 = 1 := by generalize θ 1 = x; fin_cases x <;> simp
    rcases hx1 with h1 | h1
    · have hcond : ex2QueryFn θ r 1 1 1 = ex2QueryFn θ r 0 1 1 := by simp [ex2QueryFn, h1]
      dsimp only [ex2Decode]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
        binPairMatrix_recover (ex2QueryFn θ r 0 0 1) _ _ (w 0 1) (w 0 3)
          (by simp [ex2Answer0, ex2Answer1, ex2QueryFn, ex2CacheFn, ex2CacheIdx,
            Fin.sum_univ_three, h1]; split_ifs <;> ring_nf <;>
              simp only [h2z, mul_zero, sub_zero])
          (by simp [ex2Answer1, ex2QueryFn, ex2CacheFn, ex2CacheIdx,
            Fin.sum_univ_three, h1]; ring)]
      ext j; fin_cases j <;> simp [ex2CacheFn, ex2CacheIdx, h1]
    · have hcond : ex2QueryFn θ r 1 1 1 ≠ ex2QueryFn θ r 0 1 1 := by simp [ex2QueryFn, h1]
      dsimp only [ex2Decode]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
        binPairMatrix_recover (ex2QueryFn θ r 0 1 1) _ _ (w 1 1) (w 1 3)
          (by simp [ex2Answer0, ex2Answer1, ex2QueryFn, ex2CacheFn, ex2CacheIdx,
            Fin.sum_univ_three, h1]; split_ifs <;> ring_nf <;>
              simp only [h2z, mul_zero, zero_sub, neg_zero, zero_add])
          (by simp [ex2Answer1, ex2QueryFn, ex2CacheFn, ex2CacheIdx,
            Fin.sum_univ_three, h1]; ring)]
      ext j; fin_cases j <;> simp [ex2CacheFn, ex2CacheIdx, h1]
  · have hx2 : θ 2 = 0 ∨ θ 2 = 1 := by generalize θ 2 = x; fin_cases x <;> simp
    rcases hx2 with h2 | h2
    · have hcond : ex2QueryFn θ r 1 1 2 = ex2QueryFn θ r 0 1 2 := by simp [ex2QueryFn, h2]
      dsimp only [ex2Decode]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
        binPairMatrix_recover (ex2QueryFn θ r 0 0 2) _ _ (w 0 2) (w 0 3)
          (by simp [ex2Answer0, ex2Answer1, ex2QueryFn, ex2CacheFn, ex2CacheIdx,
            Fin.sum_univ_three, h2]; split_ifs <;> ring_nf <;>
              simp only [h2z, mul_zero, sub_zero])
          (by simp [ex2Answer1, ex2QueryFn, ex2CacheFn, ex2CacheIdx,
            Fin.sum_univ_three, h2]; ring)]
      ext j; fin_cases j <;> simp [ex2CacheFn, ex2CacheIdx, h2]
    · have hcond : ex2QueryFn θ r 1 1 2 ≠ ex2QueryFn θ r 0 1 2 := by simp [ex2QueryFn, h2]
      dsimp only [ex2Decode]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
        binPairMatrix_recover (ex2QueryFn θ r 0 1 2) _ _ (w 1 2) (w 1 3)
          (by simp [ex2Answer0, ex2Answer1, ex2QueryFn, ex2CacheFn, ex2CacheIdx,
            Fin.sum_univ_three, h2]; split_ifs <;> ring_nf <;>
              simp only [h2z, mul_zero, zero_sub, neg_zero, zero_add])
          (by simp [ex2Answer1, ex2QueryFn, ex2CacheFn, ex2CacheIdx,
            Fin.sum_univ_three, h2]; ring)]
      ext j; fin_cases j <;> simp [ex2CacheFn, ex2CacheIdx, h2]

/-- `example2Scheme` is deterministically decodable for every demand distribution. -/
theorem example2_isDecodable (demandPMF : PMF (Fin 3 → Fin 2)) :
    example2Scheme.IsDecodable demandPMF := by
  let eL : Fin 4 ≃ Fin example2Scheme.msgLen := finCongr example2Scheme_msgLen.symm
  refine isDecodable_of_queryDecoder example2Scheme
    (fun u q a z j ↦ ex2Decode u (fun n ↦ example2SchemeQueryEquiv n (q n))
      (example2SchemeAnswer0Equiv (a 0)) (example2SchemeAnswer1Equiv (a 1))
      (example2SchemeCacheEquiv u z) (eL.symm j))
    (fun u w θ r ↦ ?_) demandPMF
  ext j
  have h := congrFun (ex2Decode_eq u (fun k i ↦ w k (eL i)) θ (example2SchemeQueryRandEquiv r))
    (eL.symm j)
  exact h.trans (by simp : w (θ u) (eL (eL.symm j)) = w (θ u) j)

/-- `example2Scheme` satisfies database-wise privacy for every demand distribution. -/
theorem example2_isPrivate (demandPMF : PMF (Fin 3 → Fin 2)) :
    example2Scheme.IsPrivate demandPMF := by
  refine isPrivate_of_marginal_query_eq example2Scheme
    (fun n ↦ (PMF.uniformFintype (Fin 2 → Fin 3 → ZMod 2)).map
      (example2SchemeQueryEquiv n).symm) ?_ demandPMF
  intro n θ; fin_cases n
  · ext q; rw [PMF.map_apply, tsum_fintype, PMF.map_apply, tsum_fintype]
    refine Fintype.sum_equiv example2SchemeQueryRandEquiv _ _ fun r ↦ ?_
    dsimp only [example2Scheme, example2SchemeQueryEquiv, example2SchemeQueryRandEquiv,
      Equiv.refl_apply, Equiv.refl_symm, id_eq, ex2QueryFn]
    rw [PMF.uniformFintype_apply]; split_ifs <;> rfl
  · ext q; rw [PMF.map_apply, tsum_fintype, PMF.map_apply, tsum_fintype]
    let q' : Fin 2 → Fin 3 → ZMod 2 := example2SchemeQueryEquiv 1 q
    let r0 : Fin 2 → Fin 3 → ZMod 2 := fun k u ↦ q' k u - (if θ u = k then 1 else 0)
    rw [Finset.sum_eq_single ((example2SchemeQueryRandEquiv).symm r0), Finset.sum_eq_single q']
    · have h1 : example2Scheme.queryFn θ (example2SchemeQueryRandEquiv.symm r0) 1 = q := by
        apply (example2SchemeQueryEquiv 1).injective; ext k u
        change ex2QueryFn θ r0 1 k u = q' k u; dsimp only [ex2QueryFn, r0]; ring
      have h2 : example2Scheme.queryPMF (example2SchemeQueryRandEquiv.symm r0) =
          PMF.uniformFintype (Fin 2 → Fin 3 → ZMod 2) q' := by
        rw [PMF.uniformFintype_apply]; rfl
      dsimp only [q']; simp [h1, h2]
    · intro x _ hne
      have hne' : q ≠ (example2SchemeQueryEquiv 1).symm x := fun heq ↦
        hne (by simpa [q'] using (congrArg (example2SchemeQueryEquiv 1) heq).symm)
      simp [hne']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro r _ hne
      have hne' : q ≠ example2Scheme.queryFn θ r 1 := by
        intro heq; apply hne; apply example2SchemeQueryRandEquiv.injective; ext k u
        have hku := congrArg (fun f ↦ example2SchemeQueryEquiv 1 f k u) heq
        change q' k u = ex2QueryFn θ (example2SchemeQueryRandEquiv r) 1 k u at hku
        dsimp only [ex2QueryFn] at hku; rw [Equiv.apply_symm_apply]; dsimp only [r0]; rw [hku]; ring
      simp [hne']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

private def ex2EquivW0 :
    (Fin 2 → Fin 4 → ZMod 2) ≃ ((Fin 1 → ZMod 2) × ((Fin 3 → ZMod 2) × (Fin 4 → ZMod 2))) where
  toFun w := (fun _ ↦ w 0 3, (fun u ↦ w 0 ⟨u.1, by omega⟩, w 1))
  invFun p k j := match k with
    | 0 => if h : j.1 < 3 then p.2.1 ⟨j.1, h⟩ else p.1 0
    | 1 => p.2.2 j
  left_inv w := by ext k j; fin_cases k <;> [fin_cases j <;> rfl; rfl]
  right_inv p := by ext <;> [rename_i i; simp; rfl]; fin_cases i; rfl

private def ex2EquivW1 :
    (Fin 2 → Fin 4 → ZMod 2) ≃ ((Fin 2 → ZMod 2) × (Fin 2 → Fin 3 → ZMod 2)) where
  toFun w := (fun k ↦ w k 3, fun k u ↦ w k ⟨u.1, by omega⟩)
  invFun p k j := if h : j.1 < 3 then p.2 k ⟨j.1, h⟩ else p.1 k
  left_inv w := by ext k j; fin_cases j <;> rfl
  right_inv p := by ext <;> simp

/-- Total download entropy of `example2Scheme` is `3` bits (`1` from DB `0` and `2` from DB `1`). -/
theorem example2_downloadBits (demandPMF : PMF (Fin 3 → Fin 2)) :
    example2Scheme.downloadBits demandPMF = 3 := by
  rw [PrivateRetrievalScheme.downloadBits_def, Fin.sum_univ_two, add_div]
  let eL : Fin 4 ≃ Fin example2Scheme.msgLen := finCongr example2Scheme_msgLen.symm
  let eMsg : (Fin 2 → Fin example2Scheme.msgLen → ZMod 2) ≃ (Fin 2 → Fin 4 → ZMod 2) :=
    Equiv.piCongrRight fun _ ↦ Equiv.piCongrLeft' _ eL.symm
  have h0 : InformationTheory.shannonEntropyRVReal (example2Scheme.answerRV 0)
      (example2Scheme.jointMeasure demandPMF) / Real.log 2 = (1 : ℕ) := by
    refine answerRV_entropy_eq_of_equiv example2Scheme 0 example2SchemeAnswer0Equiv
      (eMsg.trans ex2EquivW0)
      (fun θ r rest _ ↦
        (∑ u : Fin 3, (example2SchemeQueryRandEquiv r) 0 u * rest.1 u) +
        (∑ u : Fin 3, (example2SchemeQueryRandEquiv r) 1 u * rest.2 ⟨u.1, by omega⟩) +
        rest.2 3) ?_ demandPMF
    intro θ r x rest; ext i; fin_cases i
    have hsym : (eMsg.trans ex2EquivW0).symm (x, rest) =
        fun k j ↦ (ex2EquivW0.symm (x, rest)) k (eL.symm j) := rfl
    rw [hsym]
    change ex2Answer0 (ex2QueryFn θ (example2SchemeQueryRandEquiv r) 0)
      (fun k j ↦ ex2EquivW0.symm (x, rest) k (eL.symm (eL j))) 0 = x 0 + _
    simp only [Equiv.symm_apply_apply, ex2Answer0, ex2QueryFn, Fin.sum_univ_three]
    have hw00 : ex2EquivW0.symm (x, rest) 0 ⟨(0 : Fin 3).1, by omega⟩ = rest.1 0 := rfl
    have hw01 : ex2EquivW0.symm (x, rest) 0 ⟨(1 : Fin 3).1, by omega⟩ = rest.1 1 := rfl
    have hw02 : ex2EquivW0.symm (x, rest) 0 ⟨(2 : Fin 3).1, by omega⟩ = rest.1 2 := rfl
    have hw03 : ex2EquivW0.symm (x, rest) 0 3 = x 0 := rfl
    have hw10 : ex2EquivW0.symm (x, rest) 1 ⟨(0 : Fin 3).1, by omega⟩ =
        rest.2 ⟨(0 : Fin 3).1, by omega⟩ := rfl
    have hw11 : ex2EquivW0.symm (x, rest) 1 ⟨(1 : Fin 3).1, by omega⟩ =
        rest.2 ⟨(1 : Fin 3).1, by omega⟩ := rfl
    have hw12 : ex2EquivW0.symm (x, rest) 1 ⟨(2 : Fin 3).1, by omega⟩ =
        rest.2 ⟨(2 : Fin 3).1, by omega⟩ := rfl
    have hw13 : ex2EquivW0.symm (x, rest) 1 3 = rest.2 3 := rfl
    rw [hw00, hw01, hw02, hw03, hw10, hw11, hw12, hw13]; ring
  have h1 : InformationTheory.shannonEntropyRVReal (example2Scheme.answerRV 1)
      (example2Scheme.jointMeasure demandPMF) / Real.log 2 = (2 : ℕ) := by
    refine answerRV_entropy_eq_of_equiv example2Scheme 1 example2SchemeAnswer1Equiv
      (eMsg.trans ex2EquivW1)
      (fun θ r rest k ↦ ∑ u : Fin 3, (ex2QueryFn θ (example2SchemeQueryRandEquiv r) 1) k u *
        rest k u) ?_ demandPMF
    intro θ r x rest; ext k
    have hsym : (eMsg.trans ex2EquivW1).symm (x, rest) =
        fun k j ↦ (ex2EquivW1.symm (x, rest)) k (eL.symm j) := rfl
    rw [hsym]
    change ex2Answer1 (ex2QueryFn θ (example2SchemeQueryRandEquiv r) 1)
      (fun k j ↦ ex2EquivW1.symm (x, rest) k (eL.symm (eL j))) k = x k + _
    simp only [Equiv.symm_apply_apply, ex2Answer1, Fin.sum_univ_three]
    have hw0 : ex2EquivW1.symm (x, rest) k ⟨(0 : Fin 3).1, by omega⟩ = rest k 0 := rfl
    have hw1 : ex2EquivW1.symm (x, rest) k ⟨(1 : Fin 3).1, by omega⟩ = rest k 1 := rfl
    have hw2 : ex2EquivW1.symm (x, rest) k ⟨(2 : Fin 3).1, by omega⟩ = rest k 2 := rfl
    have hw3 : ex2EquivW1.symm (x, rest) k 3 = x k := rfl
    rw [hw0, hw1, hw2, hw3]; ring
  rw [h0, h1]; norm_num

/-- Normalized download load of `example2Scheme` is `3 / 4`. -/
theorem example2_load (demandPMF : PMF (Fin 3 → Fin 2)) :
    example2Scheme.load demandPMF = 3 / 4 := by
  rw [PrivateRetrievalScheme.load_def, example2_downloadBits, example2Scheme_msgLen]; norm_num

/-- Exact finite-blocklength achievability of `(1, 3 / 4)` for `(K, Ku, N) = (2, 3, 2)` via
`example2Scheme`. -/
theorem example2_isExactAchievable : IsExactAchievable 2 3 2 1 (3 / 4) := by
  rw [isExactAchievable_def]
  refine ⟨example2Scheme, by rw [example2Scheme_msgLen]; norm_num, example2_isUncodedPrefetching,
    example2_hasMemoryAtMost, fun demandPMF _ ↦
      ⟨example2_isDecodable demandPMF, example2_isPrivate demandPMF,
        (example2_load demandPMF).le⟩⟩

/-- Candidate `example2Scheme` decoding expression for user `0` at `θ = ![0, 1, 1]` omitting the
downloaded answer vector `[A_1^{[\theta]}; A_{2,1}^{[\theta]}]`. -/
def ex2Eq10LiteralRHS (w : Fin 2 → Fin 4 → ZMod 2) (r : Fin 2 → Fin 3 → ZMod 2) :
    Fin 2 → ZMod 2 :=
  let θ : Fin 3 → Fin 2 := ![0, 1, 1]
  let q0 := ex2QueryFn θ r 0
  let q1 := ex2QueryFn θ r 1
  let a22 := ex2Answer1 q1 w 1
  let X : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => q0 0 1 | 0, 1 => q0 0 2 | 1, 0 => q1 0 1 | 1, 1 => q1 0 2
  let Xp : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => q0 1 1 | 0, 1 => q0 1 2 | 1, 0 => 0 | 1, 1 => 0
  let y : Fin 2 → ZMod 2 := ![a22 - q1 1 1 * w 1 1 - q1 1 2 * w 1 2, 0]
  Matrix.mulVec (binPairMatrix (q0 0 0))⁻¹
    (Matrix.mulVec X ![w 0 1, w 0 2] - Matrix.mulVec Xp ![w 1 1, w 1 2] - y)

/-- Repaired `example2Scheme` decoding expression for user `0` at `θ = ![0, 1, 1]` including the
downloaded answer vector `+ [A_1^{[\theta]}; A_{2,1}^{[\theta]}]`. -/
def ex2Eq10RepairedRHS (w : Fin 2 → Fin 4 → ZMod 2) (r : Fin 2 → Fin 3 → ZMod 2) :
    Fin 2 → ZMod 2 :=
  let θ : Fin 3 → Fin 2 := ![0, 1, 1]
  let q0 := ex2QueryFn θ r 0
  let q1 := ex2QueryFn θ r 1
  let a1 := ex2Answer0 q0 w 0
  let a21 := ex2Answer1 q1 w 0
  let a22 := ex2Answer1 q1 w 1
  let X : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => q0 0 1 | 0, 1 => q0 0 2 | 1, 0 => q1 0 1 | 1, 1 => q1 0 2
  let Xp : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => q0 1 1 | 0, 1 => q0 1 2 | 1, 0 => 0 | 1, 1 => 0
  let y : Fin 2 → ZMod 2 := ![a22 - q1 1 1 * w 1 1 - q1 1 2 * w 1 2, 0]
  Matrix.mulVec (binPairMatrix (q0 0 0))⁻¹
    (![a1, a21] + Matrix.mulVec X ![w 0 1, w 0 2] - Matrix.mulVec Xp ![w 1 1, w 1 2] - y)

/-- `ex2Eq10RepairedRHS` recovers `[A_1; A_4]` for all message bit assignments `w` and all query
randomness realizations `r`. -/
theorem example2_eq10_repaired (w : Fin 2 → Fin 4 → ZMod 2) (r : Fin 2 → Fin 3 → ZMod 2) :
    ex2Eq10RepairedRHS w r = ![w 0 0, w 0 3] := by
  dsimp only [ex2Eq10RepairedRHS]
  refine binPairMatrix_recover (ex2QueryFn ![0, 1, 1] r 0 0 0) _ _ (w 0 0) (w 0 3) ?_ ?_
  · simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, ex2Answer0, ex2Answer1, ex2QueryFn, Fin.sum_univ_three]
    have hc01 : (if (![0, 1, 1] : Fin 3 → Fin 2) 0 = 1 then (1 : ZMod 2) else 0) = 0 := rfl
    have hc11 : (if (![0, 1, 1] : Fin 3 → Fin 2) 1 = 1 then (1 : ZMod 2) else 0) = 1 := rfl
    have hc21 : (if (![0, 1, 1] : Fin 3 → Fin 2) 2 = 1 then (1 : ZMod 2) else 0) = 1 := rfl
    have hz2 : ∀ x : ZMod 2, x + x = 0 := zmod2_add_self
    have hsub : ∀ x y : ZMod 2, x - y = x + y := zmod2_sub_eq_add
    change (r 0 0 * w 0 0 + r 0 1 * w 0 1 + r 0 2 * w 0 2 + w 0 3 +
          (r 1 0 * w 1 0 + r 1 1 * w 1 1 + r 1 2 * w 1 2) + w 1 3) +
        (r 0 1 * w 0 1 + r 0 2 * w 0 2) -
        (r 1 1 * w 1 1 + r 1 2 * w 1 2) -
        ((r 1 0 + if (![0, 1, 1] : Fin 3 → Fin 2) 0 = 1 then 1 else 0) * w 1 0 +
          (r 1 1 + if (![0, 1, 1] : Fin 3 → Fin 2) 1 = 1 then 1 else 0) * w 1 1 +
          (r 1 2 + if (![0, 1, 1] : Fin 3 → Fin 2) 2 = 1 then 1 else 0) * w 1 2 + w 1 3 -
          (r 1 1 + if (![0, 1, 1] : Fin 3 → Fin 2) 1 = 1 then 1 else 0) * w 1 1 -
          (r 1 2 + if (![0, 1, 1] : Fin 3 → Fin 2) 2 = 1 then 1 else 0) * w 1 2) =
      r 0 0 * w 0 0 + w 0 3
    rw [hc01, hc11, hc21, hsub, hsub, hsub, hsub]
    calc
      r 0 0 * w 0 0 + r 0 1 * w 0 1 + r 0 2 * w 0 2 + w 0 3 +
          (r 1 0 * w 1 0 + r 1 1 * w 1 1 + r 1 2 * w 1 2) + w 1 3 +
        (r 0 1 * w 0 1 + r 0 2 * w 0 2) +
        (r 1 1 * w 1 1 + r 1 2 * w 1 2) +
        ((r 1 0 + 0) * w 1 0 + (r 1 1 + 1) * w 1 1 + (r 1 2 + 1) * w 1 2 + w 1 3 +
          (r 1 1 + 1) * w 1 1 + (r 1 2 + 1) * w 1 2)
        = r 0 0 * w 0 0 + w 0 3 +
            ((r 0 1 * w 0 1 + r 0 1 * w 0 1) + (r 0 2 * w 0 2 + r 0 2 * w 0 2) +
             (r 1 0 * w 1 0 + (r 1 0 + 0) * w 1 0) + (r 1 1 * w 1 1 + r 1 1 * w 1 1) +
             (r 1 2 * w 1 2 + r 1 2 * w 1 2) +
             ((r 1 1 + 1) * w 1 1 + (r 1 1 + 1) * w 1 1) +
             ((r 1 2 + 1) * w 1 2 + (r 1 2 + 1) * w 1 2) + (w 1 3 + w 1 3)) := by ring
      _ = r 0 0 * w 0 0 + w 0 3 := by simp [hz2]
  · simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, ex2Answer1, ex2QueryFn, Fin.sum_univ_three]
    have hc00 : (if (![0, 1, 1] : Fin 3 → Fin 2) 0 = 0 then (1 : ZMod 2) else 0) = 1 := rfl
    have hc10 : (if (![0, 1, 1] : Fin 3 → Fin 2) 1 = 0 then (1 : ZMod 2) else 0) = 0 := rfl
    have hc20 : (if (![0, 1, 1] : Fin 3 → Fin 2) 2 = 0 then (1 : ZMod 2) else 0) = 0 := rfl
    have hz2 : ∀ x : ZMod 2, x + x = 0 := zmod2_add_self
    change ((r 0 0 + if (![0, 1, 1] : Fin 3 → Fin 2) 0 = 0 then 1 else 0) * w 0 0 +
          (r 0 1 + if (![0, 1, 1] : Fin 3 → Fin 2) 1 = 0 then 1 else 0) * w 0 1 +
          (r 0 2 + if (![0, 1, 1] : Fin 3 → Fin 2) 2 = 0 then 1 else 0) * w 0 2 + w 0 3) +
        ((r 0 1 + if (![0, 1, 1] : Fin 3 → Fin 2) 1 = 0 then 1 else 0) * w 0 1 +
          (r 0 2 + if (![0, 1, 1] : Fin 3 → Fin 2) 2 = 0 then 1 else 0) * w 0 2) -
        (0 * w 1 1 + 0 * w 1 2) - 0 =
      (r 0 0 + 1) * w 0 0 + w 0 3
    rw [hc00, hc10, hc20]
    calc
      (r 0 0 + 1) * w 0 0 + (r 0 1 + 0) * w 0 1 + (r 0 2 + 0) * w 0 2 + w 0 3 +
          ((r 0 1 + 0) * w 0 1 + (r 0 2 + 0) * w 0 2) - (0 * w 1 1 + 0 * w 1 2) - 0
        = (r 0 0 + 1) * w 0 0 + w 0 3 +
            ((r 0 1 * w 0 1 + r 0 1 * w 0 1) + (r 0 2 * w 0 2 + r 0 2 * w 0 2)) := by ring
      _ = (r 0 0 + 1) * w 0 0 + w 0 3 := by simp [hz2]

/-- Counterexample witnessing that `ex2Eq10LiteralRHS` (which omits
`[A_1^{[\theta]}; A_{2,1}^{[\theta]}]`) fails to recover `[A_1; A_4]` when `A_1 = 1` and all
other bits are `0`. -/
theorem example2_eq10_omitted_answers_counterexample :
    let w₀ : Fin 2 → Fin 4 → ZMod 2 := fun k j ↦ if k = 0 ∧ j = 0 then 1 else 0
    ∀ r : Fin 2 → Fin 3 → ZMod 2,
      ex2Eq10LiteralRHS w₀ r = 0 ∧ ![w₀ 0 0, w₀ 0 3] = ![1, 0] ∧
        ex2Eq10LiteralRHS w₀ r ≠ ![w₀ 0 0, w₀ 0 3] := by
  intro w₀ r
  have hzero : ex2Eq10LiteralRHS w₀ r = 0 := by
    dsimp only [ex2Eq10LiteralRHS, w₀, ex2Answer1]
    suffices h : _ = (0 : Fin 2 → ZMod 2) from
      (congrArg (binPairMatrix (ex2QueryFn ![0, 1, 1] r 0 0 0))⁻¹.mulVec h).trans
        (Matrix.mulVec_zero _)
    ext i; fin_cases i <;> simp
  have htarget : ![w₀ 0 0, w₀ 0 3] = ![1, 0] := by ext i; fin_cases i <;> rfl
  refine ⟨hzero, htarget, ?_⟩
  rw [hzero, htarget]; intro h; have h0 := congrFun h 0; simp at h0

end Papers.arxiv_2102_01643
