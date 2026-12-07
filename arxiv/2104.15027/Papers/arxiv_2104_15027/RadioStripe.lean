module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Miretti, Emil Björnson, David
   Gesbert, "Team MMSE Precoding with Applications to Cell-free Massive MIMO", arXiv:2104.15027
   (v2), https://arxiv.org/abs/2104.15027. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Independence.Conditional
public import Papers.arxiv_2104_15027.CellFreeMIMO
public import Papers.arxiv_2104_15027.Defs
public import Papers.arxiv_2104_15027.LinearAlgebra
public import Papers.arxiv_2104_15027.QuadraticTeams
public import Papers.arxiv_2104_15027.QuadraticTeamsBounds
public import Papers.arxiv_2104_15027.QuadraticTeamsOpt

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Radio Stripe: Unidirectional Team MMSE Precoding

Formalizes Section IV-B and Appendix A-E of `arXiv:2104.15027v2` under standard Lean axioms:
the backward matrix recursion for unidirectional CSIT sharing (`th:teamMMSE_undirectional`,
`ms.tex:313-353`) and the forward sequential matrix and symbol-state recursions (`rem:recursive`,
`ms.tex:355-359`), noting the boundary index typo at `ms.tex:648` (`Π_{L-1} = 𝔼[P_{L-1}]` vs.
`Π_L = 0`).

## Main declarations

* `unidirectionalPi`, `unidirectionalV`, `unidirectionalVBar`, `unidirectionalTMMSEPrecoder`,
  `posSemidef_unidirectionalPi`, `isUnit_one_sub_unidirectionalPi_mul_proj`,
  `unidirectionalV_add_pi_mul_vbar`, `teamMMSE_unidirectional_isTeamOptimal`
* `unidirectionalStateMatrix`, `unidirectionalSymbolState`,
  `unidirectionalStateMatrix_eq_prefixLeftProd`, `unidirectionalTMMSEPrecoder_eq_stateMatrix`,
  `precodedSignal_unidirectional_eq_symbolState`
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder

namespace Papers.arxiv_2104_15027

/-! ### 0. Matrix Bounds, Product Identities, and Expectation Factorization -/

section Helpers

private lemma entry_le_l1Norm {K : ℕ} (A : Matrix (Fin K) (Fin K) ℂ) (i j : Fin K) :
    ‖A i j‖ ≤ ∑ a : Fin K, ∑ b : Fin K, ‖A a b‖ :=
  (Finset.single_le_sum (f := fun b ↦ ‖A i b‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun a ↦ ∑ b, ‖A a b‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))

private lemma norm_mul_entry_le_of_bounds {K : ℕ} {A B : Matrix (Fin K) (Fin K) ℂ}
    {BA BB : ℝ} (hBA : 0 ≤ BA) (hA : ∀ i j, ‖A i j‖ ≤ BA) (hB : ∀ i j, ‖B i j‖ ≤ BB)
    (i j : Fin K) : ‖(A * B) i j‖ ≤ (K : ℝ) * BA * BB := by
  rw [Matrix.mul_apply]
  calc ‖∑ c : Fin K, A i c * B c j‖ ≤ ∑ c : Fin K, ‖A i c * B c j‖ := norm_sum_le _ _
    _ ≤ ∑ _c : Fin K, BA * BB := Finset.sum_le_sum fun c _ ↦ by
        rw [norm_mul]; exact mul_le_mul (hA i c) (hB c j) (norm_nonneg _) hBA
    _ = (K : ℝ) * BA * BB := by simp [mul_assoc]

private lemma norm_matVec_le_of_entry_bound {K : ℕ} {M : Matrix (Fin K) (Fin K) ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hM : ∀ i j, ‖M i j‖ ≤ B) (u : EuclideanSpace ℂ (Fin K)) :
    ‖matVec M u‖ ≤ ((K : ℝ) * B) * ‖u‖ := by
  have hfrob : frobeniusNormSq M ≤ ((K : ℝ) * B) ^ 2 := by
    rw [frobeniusNormSq_def]
    calc ∑ i : Fin K, ∑ j : Fin K, ‖M i j‖ ^ 2
        ≤ ∑ _i : Fin K, ∑ _j : Fin K, B ^ 2 := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hM i j) 2
      _ = ((K : ℝ) * B) ^ 2 := by simp; ring
  exact le_of_sq_le_sq ((norm_sq_matVec_le_frobenius M u).trans
    ((mul_le_mul_of_nonneg_right hfrob (sq_nonneg _)).trans_eq (by ring)))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) (norm_nonneg _))

private lemma prefixLeftProd_succ_of_le {L : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (A : Fin L → Matrix m m ℂ) {l : ℕ} (hl : L ≤ l) :
    prefixLeftProd A (l + 1) = prefixLeftProd A l := by
  rw [prefixLeftProd_def, intervalLeftProd_succ_of_le _ (Nat.zero_le l)]
  simp only [Nat.not_lt.mpr hl, ↓reduceDIte, Matrix.one_mul, ← prefixLeftProd_def]

private lemma intervalLeftProd_eq_mul_of_le {m : Type*} [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix m m ℂ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    intervalLeftProd A a c = intervalLeftProd A b c * intervalLeftProd A a b := by
  induction c with
  | zero => obtain rfl := Nat.le_zero.mp hbc; obtain rfl := Nat.le_zero.mp hab; simp
  | succ c ih =>
      rcases Nat.eq_or_lt_of_le hbc with rfl | hlt
      · simp
      · have hbc' := Nat.lt_succ_iff.mp hlt
        rw [intervalLeftProd_succ_of_le A (hab.trans hbc'),
          intervalLeftProd_succ_of_le A hbc', ih hbc', Matrix.mul_assoc]

private lemma leftMatrixProd_pred_eq_intervalLeftProd {L : ℕ} {m : Type*} [Fintype m]
    [DecidableEq m] (A : Fin L → Matrix m m ℂ) {a j : ℕ} (_haj : a ≤ j) (hj : 0 < j) :
    leftMatrixProd A a (j - 1) =
      intervalLeftProd (fun i ↦ if hi : i < L then A ⟨i, hi⟩ else 1) a j := by
  by_cases h : j - 1 < a
  · rw [leftMatrixProd_of_lt A h, intervalLeftProd_of_le _ (by omega)]
  · rw [leftMatrixProd_eq_intervalLeftProd A (Nat.not_lt.mp h), Nat.sub_add_cancel hj]

private lemma leftMatrixProd_eq_mul_succ_of_lt {L : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (A : Fin L → Matrix m m ℂ) {a j : ℕ} (haj : a < j) (hj : j ≤ L) :
    leftMatrixProd A a (j - 1) =
      leftMatrixProd A (a + 1) (j - 1) * A ⟨a, haj.trans_le hj⟩ := by
  let A' : ℕ → Matrix m m ℂ := fun i ↦ if hi : i < L then A ⟨i, hi⟩ else 1
  rw [leftMatrixProd_pred_eq_intervalLeftProd A haj.le (Nat.zero_lt_of_lt haj)]
  change intervalLeftProd A' a j = _
  rw [intervalLeftProd_eq_mul_of_le A' (Nat.le_succ a) haj,
    intervalLeftProd_succ_of_le A' le_rfl, intervalLeftProd_self, Matrix.mul_one]
  simp only [A', haj.trans_le hj, ↓reduceDIte]
  rw [leftMatrixProd_pred_eq_intervalLeftProd A haj (Nat.zero_lt_of_lt haj)]

private lemma exists_bound_intervalLeftProd {Ω : Type*} {L K : ℕ}
    {A : Fin L → Ω → Matrix (Fin K) (Fin K) ℂ}
    (hBd : ∀ i, ∃ B : ℝ, 0 ≤ B ∧ ∀ ω r c, ‖A i ω r c‖ ≤ B) (a b : ℕ) :
    ∃ Bp : ℝ, 0 ≤ Bp ∧ ∀ ω r c,
      ‖intervalLeftProd (fun i ↦ if h : i < L then A ⟨i, h⟩ ω else 1) a b r c‖ ≤ Bp := by
  choose BA hBA0 hBA using hBd
  induction b with
  | zero =>
      refine ⟨1, zero_le_one, fun ω r c ↦ ?_⟩
      simp only [intervalLeftProd_zero]; by_cases hrc : r = c <;> simp [Matrix.one_apply, hrc]
  | succ b ih =>
      obtain ⟨Bp, hBp0, hBp⟩ := ih
      by_cases hba : b < a
      · refine ⟨1, zero_le_one, fun ω r c ↦ ?_⟩
        rw [intervalLeftProd_of_le _ (Nat.succ_le_of_lt hba)]
        by_cases hrc : r = c <;> simp [Matrix.one_apply, hrc]
      · simp_rw [intervalLeftProd_succ_of_le _ (Nat.not_lt.mp hba)]
        by_cases hbL : b < L
        · have hBA_b := hBA0 ⟨b, hbL⟩
          refine ⟨(K : ℝ) * BA ⟨b, hbL⟩ * Bp, by positivity, fun ω r c ↦ ?_⟩
          simp only [hbL, ↓reduceDIte]
          exact norm_mul_entry_le_of_bounds (hBA0 ⟨b, hbL⟩) (hBA ⟨b, hbL⟩ ω) (hBp ω) r c
        · refine ⟨Bp, hBp0, fun ω r c ↦ ?_⟩
          simp only [hbL, ↓reduceDIte, Matrix.one_mul]; exact hBp ω r c

/-- Backward matrix recursion unrolling `Π_l = ∑_{j > l} P_j V_j ∏_{l < i < j} V̄_i`. -/
theorem backwardRec_eq_sum_gt {L K : ℕ} (Pi PV VBar : Fin L → Matrix (Fin K) (Fin K) ℂ)
    (hlast : ∀ l : Fin L, l.1 + 1 = L → Pi l = 0)
    (hsucc : ∀ l : Fin L, ∀ hl : l.1 + 1 < L,
      Pi l = PV ⟨l.1 + 1, hl⟩ + Pi ⟨l.1 + 1, hl⟩ * VBar ⟨l.1 + 1, hl⟩) (l : Fin L) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ l.1 < j.1),
      PV j * leftMatrixProd VBar (l.1 + 1) (j.1 - 1) = Pi l := by
  suffices h : ∀ d (l' : Fin L), L - 1 - l'.1 = d →
      ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ l'.1 < j.1),
        PV j * leftMatrixProd VBar (l'.1 + 1) (j.1 - 1) = Pi l' from h (L - 1 - l.1) l rfl
  intro d; induction d with
  | zero =>
      intro l' hl'
      have hemp : Finset.univ.filter (fun j : Fin L ↦ l'.1 < j.1) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt]; omega
      rw [hemp, Finset.sum_empty, hlast l' (by omega)]
  | succ d ih =>
      intro l' hl'
      have hlt : l'.1 + 1 < L := by omega
      let l1 : Fin L := ⟨l'.1 + 1, hlt⟩
      have hset : (Finset.univ.filter fun j : Fin L ↦ l'.1 < j.1) =
          insert l1 (Finset.univ.filter fun j : Fin L ↦ l1.1 < j.1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, l1]; omega
      rw [hset, Finset.sum_insert (by simp [l1]), show l1.1 - 1 = l'.1 from by simp [l1],
        leftMatrixProd_of_lt VBar (Nat.lt_succ_self l'.1), Matrix.mul_one]
      have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin L ↦ l1.1 < j.1),
          PV j * leftMatrixProd VBar (l'.1 + 1) (j.1 - 1) =
            (PV j * leftMatrixProd VBar (l1.1 + 1) (j.1 - 1)) * VBar l1 := fun j hj ↦ by
        have hltj : l1.1 < j.1 := (Finset.mem_filter.mp hj).2
        have hl1_eq : (⟨l1.1, hltj.trans_le j.2.le⟩ : Fin L) = l1 := by ext; rfl
        rw [show l'.1 + 1 = l1.1 from rfl,
          leftMatrixProd_eq_mul_succ_of_lt VBar hltj j.2.le, hl1_eq, Matrix.mul_assoc]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ih l1 (by simp [l1]; omega), hsucc l' hlt]

private lemma split_erase_lt_gt {L : ℕ} (l : Fin L) :
    Finset.univ.erase l =
      (Finset.univ.filter fun j : Fin L ↦ j.1 < l.1) ∪
        (Finset.univ.filter fun j : Fin L ↦ l.1 < j.1) ∧
      Disjoint (Finset.univ.filter fun j : Fin L ↦ j.1 < l.1)
        (Finset.univ.filter fun j : Fin L ↦ l.1 < j.1) :=
  ⟨by ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and]; omega,
   Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega⟩

/-- Telescoping stationarity identity relating `F V_l ∏_{i<l} V̄_i` to forward/backward terms. -/
theorem unidirectional_stationarity_eq {L N K : ℕ}
    (F : Matrix (Fin N) (Fin K) ℂ) (P_mat V VBar Pi : Fin L → Matrix (Fin K) (Fin K) ℂ)
    (hVBar : ∀ i, VBar i = 1 - P_mat i * V i) (hVadd : ∀ i, V i + Pi i * VBar i = 1)
    (l : Fin L) (k : Fin K) :
    matVec (F * V l * prefixLeftProd VBar l.1) (stdBasisVec K k) =
      matVec F (stdBasisVec K k -
        ((∑ j ∈ Finset.univ.filter fun j : Fin L ↦ j.1 < l.1,
            matVec (P_mat j * V j * prefixLeftProd VBar j.1) (stdBasisVec K k)) +
          matVec (Pi l * (VBar l * prefixLeftProd VBar l.1)) (stdBasisVec K k))) := by
  have htele : prefixLeftProd VBar l.1 +
      ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 < l.1),
        P_mat j * V j * prefixLeftProd VBar j.1 = 1 := by
    have h_eq : (fun i : Fin L ↦ 1 - P_mat i * V i) = VBar := funext fun i ↦ (hVBar i).symm
    simpa only [h_eq] using prefixLeftProd_one_sub_add_sum P_mat V l.2.le
  rw [← matVec_sum_left, ← matVec_add_left,
    show stdBasisVec K k - matVec ((∑ j ∈ Finset.univ.filter fun j : Fin L ↦ j.1 < l.1,
        P_mat j * V j * prefixLeftProd VBar j.1) + Pi l * (VBar l * prefixLeftProd VBar l.1))
        (stdBasisVec K k) =
      matVec (1 - ((∑ j ∈ Finset.univ.filter fun j : Fin L ↦ j.1 < l.1,
        P_mat j * V j * prefixLeftProd VBar j.1) + Pi l * (VBar l * prefixLeftProd VBar l.1)))
        (stdBasisVec K k) from by rw [matVec_sub_left, matVec_one], ← matVec_mul]
  congr 1; rw [← htele]
  calc F * V l * prefixLeftProd VBar l.1
      = F * ((1 - Pi l * VBar l) * prefixLeftProd VBar l.1) := by
        rw [(eq_sub_of_add_eq (hVadd l)).symm, Matrix.mul_assoc]
    _ = F * ((prefixLeftProd VBar l.1 + ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 < l.1),
          P_mat j * V j * prefixLeftProd VBar j.1) -
        ((∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 < l.1),
            P_mat j * V j * prefixLeftProd VBar j.1) +
          Pi l * (VBar l * prefixLeftProd VBar l.1))) := by noncomm_ring

private lemma ae_ball_of_forall_ae {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} {s : Finset ι} {P : ι → Ω → Prop}
    (h : ∀ i ∈ s, ∀ᵐ ω ∂μ, P i ω) : ∀ᵐ ω ∂μ, ∀ i ∈ s, P i ω := by
  classical
  exact ae_all_iff.mpr fun i ↦ if hi : i ∈ s then (h i hi).mono fun _ hω _ ↦ hω
    else Eventually.of_forall fun _ h' ↦ (hi h').elim

private lemma matrixExpectation_one {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] :
    matrixExpectation μ (fun _ : Ω ↦ (1 : Matrix (Fin K) (Fin K) ℂ)) = 1 := by
  ext i j; by_cases hij : i = j <;> simp [matrixExpectation_apply, Matrix.one_apply, hij]

private lemma matrixExpectation_add_mul {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {μ : Measure Ω} (C : Matrix (Fin K) (Fin K) ℂ)
    {M₁ M₂ : Ω → Matrix (Fin K) (Fin K) ℂ}
    (h1 : ∀ i j, Integrable (fun ω ↦ M₁ ω i j) μ) (h2 : ∀ i j, Integrable (fun ω ↦ M₂ ω i j) μ) :
    matrixExpectation μ M₁ + C * matrixExpectation μ M₂ =
      matrixExpectation μ (fun ω ↦ M₁ ω + C * M₂ ω) := by
  ext i j; simp only [Matrix.add_apply, Matrix.mul_apply, matrixExpectation_apply]
  have hint2 : ∀ k, Integrable (fun ω ↦ C i k * M₂ ω k j) μ := fun k ↦ (h2 k j).const_mul _
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun k _ ↦ hint2 k,
    ← integral_add (h1 i j) (integrable_finsetSum _ fun k _ ↦ hint2 k)]

private lemma one_sub_matrixExpectation {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Ω → Matrix (Fin K) (Fin K) ℂ}
    (hM : ∀ i j, Integrable (fun ω ↦ M ω i j) μ) :
    (1 : Matrix (Fin K) (Fin K) ℂ) - matrixExpectation μ M =
      matrixExpectation μ (fun ω ↦ 1 - M ω) := by
  ext i j; simp only [Matrix.sub_apply, matrixExpectation_apply]
  rw [integral_sub (integrable_const _) (hM i j), integral_const, probReal_univ, one_smul]

private lemma matrixExpectation_mul_of_indep {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {K : ℕ} {μ : Measure Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (hind : Indep m₁ m₂ μ) {M₁ M₂ : Ω → Matrix (Fin K) (Fin K) ℂ}
    (hM₁ : Measurable[m₁] M₁) (hM₂ : Measurable[m₂] M₂)
    (hInt12 : ∀ i j k, Integrable (fun ω ↦ M₁ ω i k * M₂ ω k j) μ) :
    matrixExpectation μ (fun ω ↦ M₁ ω * M₂ ω) =
      matrixExpectation μ M₁ * matrixExpectation μ M₂ := by
  ext i j; simp only [matrixExpectation_apply, Matrix.mul_apply]
  rw [integral_finsetSum _ fun k _ ↦ hInt12 i j k]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1m := measurable_matrix_entry hM₁ i k
  have h2m := measurable_matrix_entry hM₂ k j
  have hind_k : IndepFun (fun ω ↦ M₁ ω i k) (fun ω ↦ M₂ ω k j) μ :=
    (IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le_left (indep_of_indep_of_le_right hind h2m.comap_le) h1m.comap_le)
  exact hind_k.integral_fun_mul_eq_mul_integral
    (h1m.mono hm₁ le_rfl).aestronglyMeasurable (h2m.mono hm₂ le_rfl).aestronglyMeasurable

private lemma integrable_matrix_entry_of_bound {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] {M : Ω → Matrix (Fin K) (Fin K) ℂ}
    (hM : Measurable M) {B : ℝ} (hB : ∀ ω i j, ‖M ω i j‖ ≤ B) (i j : Fin K) :
    Integrable (fun ω ↦ M ω i j) μ :=
  (integrable_const B).mono' (measurable_matrix_entry hM i j).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ hB ω i j)

/-- Integrability of `Ĥ_j t` for uniformly bounded `t` under `L²` channel estimation errors. -/
theorem integrable_matVec_Hhat_of_bound {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} {P : ℝ}
    (hest : HasLocalEstimationError μ H H_hat Sigma) (hQ : HasFiniteGramSecondMoment μ H P)
    (hP : 0 < P) {t : Ω → EuclideanSpace ℂ (Fin N)} (ht_sm : StronglyMeasurable t)
    {B : ℝ} (hB : ∀ ω, ‖t ω‖ ≤ B) (j : Fin L) :
    Integrable (fun ω ↦ matVec (H_hat j ω) (t ω)) μ := by
  have hH_hat := (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).1
  have hfp := hasFiniteFadingPower_of_hasFiniteGramSecondMoment μ H hP hQ
  rw [hasFiniteFadingPower_def] at hfp
  have hHhat_l2 : ∀ r c, MemLp (fun ω ↦ H_hat j ω r c) 2 μ := fun r c ↦ by
    rw [show (fun ω ↦ H_hat j ω r c) = fun ω ↦ H j ω r c - localEstError H H_hat j ω r c
      from by ext ω; simp [localEstError_apply]]
    exact (hfp.2 j r c).sub ((hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).2.2.2.2.1 j r c)
  have hnorm_le : ∀ x : EuclideanSpace ℂ (Fin K), ‖x‖ ≤ ∑ r : Fin K, ‖x r‖ := fun x ↦ by
    have hx : x = ∑ r : Fin K, x r • stdBasisVec K r := by
      ext i; simp [WithLp.ofLp_sum, stdBasisVec_apply]
    calc ‖x‖ = ‖∑ r : Fin K, x r • stdBasisVec K r‖ := congrArg norm hx
      _ ≤ ∑ r : Fin K, ‖x r • stdBasisVec K r‖ := norm_sum_le _ _
      _ = ∑ r : Fin K, ‖x r‖ := by simp [norm_smul, norm_stdBasisVec]
  let B' := max B 0
  refine (integrable_finsetSum Finset.univ fun r _ ↦ integrable_finsetSum Finset.univ fun c _ ↦
      ((hHhat_l2 r c).integrable one_le_two).norm.mul_const B').mono'
    (stronglyMeasurable_matVec (hH_hat j) ht_sm).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ (hnorm_le _).trans (Finset.sum_le_sum fun r _ ↦ ?_))
  rw [matVec_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le (t ω) c).trans
    ((hB ω).trans (le_max_left _ _))) (norm_nonneg _)

private lemma condExp_matVec_mul_of_indep {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {K : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hind : Indep m₁ m₂ μ)
    {M₁ M₂ : Ω → Matrix (Fin K) (Fin K) ℂ} (hM₁ : Measurable[m₁] M₁) (hM₂ : Measurable[m₂] M₂)
    {B₁ B₂ : ℝ} (hB₁0 : 0 ≤ B₁) (hB₂0 : 0 ≤ B₂)
    (hB₁ : ∀ ω i j, ‖M₁ ω i j‖ ≤ B₁) (hB₂ : ∀ ω i j, ‖M₂ ω i j‖ ≤ B₂)
    (v : EuclideanSpace ℂ (Fin K)) :
    μ[fun ω ↦ matVec (M₁ ω * M₂ ω) v | m₂] =ᵐ[μ]
      fun ω ↦ matVec (matrixExpectation μ M₁ * M₂ ω) v := by
  have hM₁' : Measurable M₁ := hM₁.mono hm₁ le_rfl
  have hM₂' : Measurable M₂ := hM₂.mono hm₂ le_rfl
  have hM12_int : Integrable (fun ω ↦ matVec (M₁ ω * M₂ ω) v) μ :=
    (integrable_const ((K : ℝ) * ((K : ℝ) * B₁ * B₂) * ‖v‖)).mono'
      (stronglyMeasurable_matVec (measurable_matrix_mul hM₁' hM₂')
        stronglyMeasurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_matVec_le_of_entry_bound (by positivity)
        (fun i j ↦ norm_mul_entry_le_of_bounds hB₁0 (hB₁ ω) (hB₂ ω) i j) v)
  have hcoord : ∀ r : Fin K, ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ matVec (M₁ ω' * M₂ ω') v | m₂] ω r =
        matVec (matrixExpectation μ M₁ * M₂ ω) v r := fun r ↦ by
    have hv2_sm : ∀ c : Fin K, StronglyMeasurable[m₂] (fun ω ↦ matVec (M₂ ω) v c) := fun c ↦ by
      simpa only [Function.comp_def, PiLp.proj_apply] using
        (EuclideanSpace.proj c).continuous.comp_stronglyMeasurable
          (stronglyMeasurable_matVec hM₂ stronglyMeasurable_const)
    have hint_c : ∀ c : Fin K, Integrable (fun ω' ↦ M₁ ω' r c * matVec (M₂ ω') v c) μ := fun c ↦
      (integrable_const (B₁ * (((K : ℝ) * B₂) * ‖v‖))).mono'
        ((measurable_matrix_entry hM₁' r c).mul
          ((hv2_sm c).mono hm₂).measurable).aestronglyMeasurable
        (Eventually.of_forall fun ω' ↦ by
          rw [norm_mul]
          exact mul_le_mul (hB₁ ω' r c) ((PiLp.norm_apply_le (matVec (M₂ ω') v) c).trans
            (norm_matVec_le_of_entry_bound hB₂0 (hB₂ ω') v)) (norm_nonneg _) hB₁0)
    have hpull_c : ∀ c : Fin K, μ[fun ω' ↦ M₁ ω' r c * matVec (M₂ ω') v c | m₂] =ᵐ[μ]
        fun ω ↦ (matrixExpectation μ M₁ r c) * matVec (M₂ ω) v c := fun c ↦ by
      filter_upwards [condExp_bilin_of_stronglyMeasurable_right (ContinuousLinearMap.mul ℝ ℂ)
          (hv2_sm c) (hint_c c) (integrable_matrix_entry_of_bound (μ := μ) hM₁' hB₁ r c)
          (m := m₂),
        condExp_indep_eq hm₁ hm₂ (measurable_matrix_entry hM₁ r c).stronglyMeasurable hind] with
        ω hpoω hciω
      simp only [ContinuousLinearMap.mul_apply'] at hpoω; rw [hpoω, hciω, matrixExpectation_apply]
    filter_upwards [((EuclideanSpace.proj r).restrictScalars ℝ).comp_condExp_comm (m := m₂)
        hM12_int, condExp_finsetSum (s := Finset.univ) (fun c _ ↦ hint_c c) m₂,
      ae_all_iff.mpr hpull_c] with ω hpω hsω hcω
    have hp' : μ[fun ω' ↦ matVec (M₁ ω' * M₂ ω') v | m₂] ω r =
        μ[fun ω' ↦ matVec (M₁ ω' * M₂ ω') v r | m₂] ω := by
      simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
        PiLp.proj_apply] using hpω
    rw [hp', show (fun ω' ↦ matVec (M₁ ω' * M₂ ω') v r) =
        ∑ c : Fin K, fun ω' ↦ M₁ ω' r c * matVec (M₂ ω') v c from by
      ext ω'; simp only [matVec_apply, Matrix.mul_apply, Finset.sum_apply, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]; exact Finset.sum_comm,
      hsω, Finset.sum_apply, Finset.sum_congr rfl fun c _ ↦ hcω c]
    simp only [matVec_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω; ext r; exact hω r

private lemma measurable_step_V {Ω : Type*} {m : MeasurableSpace Ω} {K : ℕ}
    {Pi P_mat : Ω → Matrix (Fin K) (Fin K) ℂ} (hPi : Measurable[m] Pi)
    (hP : Measurable[m] P_mat) :
    Measurable[m] (fun ω ↦ (1 - Pi ω * P_mat ω)⁻¹ * (1 - Pi ω)) :=
  measurable_matrix_mul (measurable_matrix_inv.comp (measurable_matrix_sub measurable_const
    (measurable_matrix_mul hPi hP))) (measurable_matrix_sub measurable_const hPi)

/-- Subfield measurability of the left matrix prefix product `∏_{i < n} A_i`. -/
theorem measurable_prefixLeftProd_of {Ω : Type*} {m : MeasurableSpace Ω} {L K : ℕ}
    {A : Fin L → Ω → Matrix (Fin K) (Fin K) ℂ} (hA : ∀ i, Measurable[m] (A i)) (n : ℕ) :
    Measurable[m] (fun ω ↦ prefixLeftProd (fun i ↦ A i ω) n) := by
  induction n with
  | zero => simp only [prefixLeftProd_zero]; exact measurable_const
  | succ n ih =>
      by_cases hn : n < L
      · simp_rw [prefixLeftProd_succ _ hn]; exact measurable_matrix_mul (hA ⟨n, hn⟩) ih
      · simp_rw [prefixLeftProd_succ_of_le _ (Nat.not_lt.mp hn)]; exact ih

end Helpers

/-! ### 1. Unidirectional Backward Recursion and Uniform Bounds (`ms.tex:318-325`) -/

section UnidirectionalDefs

variable {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}

/-- Auxiliary backward recursion for `Π_l` indexed by step count `d = L - 1 - l` from `L - 1`. -/
noncomputable def unidirectionalPiAux (μ : Measure Ω)
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) : ℕ → Matrix (Fin K) (Fin K) ℂ
  | 0 => 0
  | d + 1 =>
      if h : d + 1 < L then
        let Pi_next := unidirectionalPiAux μ H_hat Sigma P d
        let idx : Fin L := ⟨L - 1 - d, by omega⟩
        let V_next := fun ω ↦ (1 - Pi_next * localMMSEProj H_hat Sigma P idx ω)⁻¹ * (1 - Pi_next)
        let VBar_next := fun ω ↦ 1 - localMMSEProj H_hat Sigma P idx ω * V_next ω
        matrixExpectation μ (fun ω ↦ localMMSEProj H_hat Sigma P idx ω * V_next ω) +
          Pi_next * matrixExpectation μ VBar_next
      else 0

/-- Unidirectional backward recursion matrices `Π_l` (`ms.tex:323-325`). -/
noncomputable def unidirectionalPi (μ : Measure Ω)
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (P : ℝ) (l : Fin L) : Matrix (Fin K) (Fin K) ℂ :=
  unidirectionalPiAux μ H_hat Sigma P (L - 1 - l.1)

theorem unidirectionalPi_def (μ : Measure Ω) (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (l : Fin L) :
    unidirectionalPi μ H_hat Sigma P l =
      unidirectionalPiAux μ H_hat Sigma P (L - 1 - l.1) := by rfl

/-- Unidirectional combining matrix `V_l := (I - Π_l P_l)⁻¹ (I - Π_l)` (`ms.tex:320`). -/
noncomputable def unidirectionalV (μ : Measure Ω)
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (P : ℝ) (l : Fin L) (ω : Ω) : Matrix (Fin K) (Fin K) ℂ :=
  let Pi_l := unidirectionalPi μ H_hat Sigma P l
  (1 - Pi_l * localMMSEProj H_hat Sigma P l ω)⁻¹ * (1 - Pi_l)

theorem unidirectionalV_def (μ : Measure Ω) (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (l : Fin L) (ω : Ω) :
    unidirectionalV μ H_hat Sigma P l ω =
      (1 - unidirectionalPi μ H_hat Sigma P l * localMMSEProj H_hat Sigma P l ω)⁻¹ *
        (1 - unidirectionalPi μ H_hat Sigma P l) := by rfl

/-- Unidirectional complement matrix `V̄_l := I - P_l V_l` (`ms.tex:321`). -/
noncomputable def unidirectionalVBar (μ : Measure Ω)
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (P : ℝ) (l : Fin L) (ω : Ω) : Matrix (Fin K) (Fin K) ℂ :=
  1 - localMMSEProj H_hat Sigma P l ω * unidirectionalV μ H_hat Sigma P l ω

theorem unidirectionalVBar_def (μ : Measure Ω) (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (l : Fin L) (ω : Ω) :
    unidirectionalVBar μ H_hat Sigma P l ω =
      1 - localMMSEProj H_hat Sigma P l ω * unidirectionalV μ H_hat Sigma P l ω := by rfl

/-- Optimal unidirectional TMMSE precoder `t^\star_{l, k} = F_l V_l (∏_{i < l} V̄_i) e_k`
(`ms.tex:316`, Eq. (21)). -/
noncomputable def unidirectionalTMMSEPrecoder (μ : Measure Ω)
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (P : ℝ) (k : Fin K) (l : Fin L) (ω : Ω) : EuclideanSpace ℂ (Fin N) :=
  matVec (localMMSEStage H_hat Sigma P l ω * unidirectionalV μ H_hat Sigma P l ω *
    prefixLeftProd (fun i ↦ unidirectionalVBar μ H_hat Sigma P i ω) l.1) (stdBasisVec K k)

theorem unidirectionalTMMSEPrecoder_def (μ : Measure Ω)
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (P : ℝ) (k : Fin K) (l : Fin L) (ω : Ω) :
    unidirectionalTMMSEPrecoder μ H_hat Sigma P k l ω =
      matVec (localMMSEStage H_hat Sigma P l ω * unidirectionalV μ H_hat Sigma P l ω *
        prefixLeftProd (fun i ↦ unidirectionalVBar μ H_hat Sigma P i ω) l.1)
        (stdBasisVec K k) := by rfl

/-- Boundary condition `Π_{L-1} = 0` at the last transmitter (`ms.tex:324`). -/
theorem unidirectionalPi_last (μ : Measure Ω) (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) {l : Fin L} (hl : l.1 + 1 = L) :
    unidirectionalPi μ H_hat Sigma P l = 0 := by
  have hsub : L - 1 - l.1 = 0 := by omega
  rw [unidirectionalPi_def, hsub]; rfl

/-- Backward recurrence relation for `Π_l` (`ms.tex:323-324`). -/
theorem unidirectionalPi_succ (μ : Measure Ω) (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) {l : Fin L} (hl : l.1 + 1 < L) :
    unidirectionalPi μ H_hat Sigma P l =
      matrixExpectation μ (fun ω ↦ localMMSEProj H_hat Sigma P ⟨l.1 + 1, hl⟩ ω *
        unidirectionalV μ H_hat Sigma P ⟨l.1 + 1, hl⟩ ω) +
      unidirectionalPi μ H_hat Sigma P ⟨l.1 + 1, hl⟩ *
        matrixExpectation μ (unidirectionalVBar μ H_hat Sigma P ⟨l.1 + 1, hl⟩) := by
  let d := L - 1 - (l.1 + 1)
  have hd_eq : L - 1 - l.1 = d + 1 := by omega
  have hd_lt : d + 1 < L := by omega
  have hidx : (⟨L - 1 - d, by omega⟩ : Fin L) = ⟨l.1 + 1, hl⟩ := by ext; simp [d]; omega
  rw [unidirectionalPi_def, hd_eq]; simp only [unidirectionalPiAux, hd_lt, ↓reduceDIte]
  rw [hidx]; rfl

end UnidirectionalDefs

section UnidirectionalProperties

private lemma exists_bound_step_V {Ω : Type*} {L N K : ℕ}
    {H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (hP : 0 < P) {Pi : Matrix (Fin K) (Fin K) ℂ}
    (hPi0 : Pi.PosSemidef) (hPi1 : (1 - Pi).PosDef) (l : Fin L) :
    ∃ BV : ℝ, 0 ≤ BV ∧ ∀ ω i j,
      ‖((1 - Pi * localMMSEProj H_hat Sigma P l ω)⁻¹ * (1 - Pi)) i j‖ ≤ BV := by
  let S := CFC.sqrt ((1 : Matrix (Fin K) (Fin K) ℂ) - Pi)
  let B0 := ∑ a : Fin K, ∑ b : Fin K, ‖(1 - Pi) a b‖
  let B1 := ∑ a : Fin K, ∑ b : Fin K, ‖(Pi * S⁻¹) a b‖
  let BS := ∑ a : Fin K, ∑ b : Fin K, ‖S a b‖
  refine ⟨B0 + (K : ℝ) * ((K : ℝ) * B1 * 1) * BS, by positivity, fun ω i j ↦ ?_⟩
  let H_tilde := S * H_hat l ω
  let P_tilde := H_tilde *
    (H_tildeᴴ * H_tilde + Sigma l + ((P⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ *
    H_tildeᴴ
  have hV := unidirectionalStep_V_eq hPi0 hPi1 (hSigma l) hP (H_hat l ω)
  dsimp only at hV; rw [localMMSEProj_def, localMMSEStage_def, hV, Matrix.add_apply]
  have hP_le : ∀ a b, ‖P_tilde a b‖ ≤ 1 := fun a b ↦ norm_apply_of_posSemidef_of_one_sub_posSemidef
    (posSemidef_mmseProj H_tilde (hSigma l) (inv_pos.mpr hP))
    (posDef_one_sub_mmseProj H_tilde (hSigma l) (inv_pos.mpr hP)).posSemidef a b
  have hPMS := norm_mul_entry_le_of_bounds (by positivity)
    (norm_mul_entry_le_of_bounds (by positivity) (entry_le_l1Norm (Pi * S⁻¹)) hP_le)
    (entry_le_l1Norm S) i j
  simp only [P_tilde, H_tilde, S, Matrix.mul_assoc] at hPMS ⊢
  exact (norm_add_le _ _).trans (add_le_add (entry_le_l1Norm (1 - Pi) i j) hPMS)

variable {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}

private lemma posSemidef_unidirectionalPiAux {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_hat : ∀ l, Measurable (H_hat l))
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (hP : 0 < P) (d : ℕ) (hd : d < L) :
    (unidirectionalPiAux μ H_hat Sigma P d).PosSemidef ∧
      ((1 : Matrix (Fin K) (Fin K) ℂ) - unidirectionalPiAux μ H_hat Sigma P d).PosDef := by
  induction d with
  | zero =>
      simp only [unidirectionalPiAux, sub_zero]; exact ⟨Matrix.PosSemidef.zero, Matrix.PosDef.one⟩
  | succ d ih =>
      obtain ⟨hPi0, hPi1⟩ := ih (Nat.lt_of_succ_lt hd)
      simp only [unidirectionalPiAux, hd, ↓reduceDIte]
      let Pi_next := unidirectionalPiAux μ H_hat Sigma P d
      let idx : Fin L := ⟨L - 1 - d, by omega⟩
      let V_next : Ω → Matrix (Fin K) (Fin K) ℂ := fun ω ↦
        (1 - Pi_next * localMMSEProj H_hat Sigma P idx ω)⁻¹ * (1 - Pi_next)
      let VBar_next : Ω → Matrix (Fin K) (Fin K) ℂ := fun ω ↦
        1 - localMMSEProj H_hat Sigma P idx ω * V_next ω
      have hP_m : Measurable (localMMSEProj H_hat Sigma P idx) :=
        (measurable_localMMSEProj_comap H_hat Sigma P idx).mono
          (infoSubfield_le (hH_hat idx)) le_rfl
      obtain ⟨BV, _, hBV⟩ := exists_bound_step_V hSigma hP hPi0 hPi1 idx
      have hPV_int : ∀ i j, Integrable (fun ω ↦
          (localMMSEProj H_hat Sigma P idx ω * V_next ω) i j) μ := fun i j ↦
        integrable_matrix_entry_of_bound
          (measurable_matrix_mul hP_m (measurable_step_V measurable_const hP_m))
          (fun ω r c ↦ norm_mul_entry_le_of_bounds zero_le_one
            (norm_localMMSEProj_apply_le_one H_hat hSigma hP idx ω) (hBV ω) r c) i j
      have hVBar_int : ∀ i j, Integrable (fun ω ↦ VBar_next ω i j) μ := fun i j ↦
        (integrable_const _).sub (hPV_int i j)
      have hsum_int : ∀ i j, Integrable (fun ω ↦
          (localMMSEProj H_hat Sigma P idx ω * V_next ω + Pi_next * VBar_next ω) i j) μ :=
        fun i j ↦ by
          simp only [Matrix.add_apply, Matrix.mul_apply]
          exact (hPV_int i j).add (integrable_finsetSum _ fun c _ ↦ (hVBar_int c j).const_mul _)
      have hstep : ∀ ω,
          (localMMSEProj H_hat Sigma P idx ω * V_next ω + Pi_next * VBar_next ω).PosSemidef ∧
          ((1 : Matrix (Fin K) (Fin K) ℂ) -
            (localMMSEProj H_hat Sigma P idx ω * V_next ω + Pi_next * VBar_next ω)).PosDef :=
        fun ω ↦ by
          simpa only [V_next, VBar_next, localMMSEProj_def, localMMSEStage_def,
            ← Matrix.mul_assoc] using
            unidirectionalStep_nextPi_posSemidef hPi0 hPi1 (hSigma idx) hP (H_hat idx ω)
      rw [matrixExpectation_add_mul Pi_next hPV_int hVBar_int]
      refine ⟨posSemidef_matrixExpectation hsum_int (Eventually.of_forall fun ω ↦ (hstep ω).1), ?_⟩
      rw [one_sub_matrixExpectation hsum_int]
      exact posDef_matrixExpectation (fun i j ↦ (integrable_const _).sub (hsum_int i j))
        (fun ω ↦ (hstep ω).2)

/-- Each recursion matrix `Π_l` satisfies `0 ⪯ Π_l ≺ I` (`ms.tex:628-648`). -/
theorem posSemidef_unidirectionalPi {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_hat : ∀ l, Measurable (H_hat l))
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (hP : 0 < P) (l : Fin L) :
    (unidirectionalPi μ H_hat Sigma P l).PosSemidef ∧
      ((1 : Matrix (Fin K) (Fin K) ℂ) - unidirectionalPi μ H_hat Sigma P l).PosDef :=
  posSemidef_unidirectionalPiAux hH_hat hSigma hP (L - 1 - l.1) (by omega)

/-- Invertibility of `I - Π_l P_l(ω)` everywhere (`ms.tex:328, 639`). -/
theorem isUnit_one_sub_unidirectionalPi_mul_proj {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_hat : ∀ l, Measurable (H_hat l))
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (hP : 0 < P) (l : Fin L) (ω : Ω) :
    IsUnit ((1 : Matrix (Fin K) (Fin K) ℂ) -
      unidirectionalPi μ H_hat Sigma P l * localMMSEProj H_hat Sigma P l ω) := by
  have hPi1 := (posSemidef_unidirectionalPi (μ := μ) hH_hat hSigma hP l).2
  simpa only [localMMSEProj_def, localMMSEStage_def, ← Matrix.mul_assoc] using
    (unidirectionalStep_isUnit hPi1 (hSigma l) hP (H_hat l ω)).2

/-- Key pointwise algebraic identity `V_l(ω) + Π_l V̄_l(ω) = I` (`ms.tex:345`). -/
theorem unidirectionalV_add_pi_mul_vbar {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_hat : ∀ l, Measurable (H_hat l))
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (hP : 0 < P) (l : Fin L) (ω : Ω) :
    unidirectionalV μ H_hat Sigma P l ω +
      unidirectionalPi μ H_hat Sigma P l * unidirectionalVBar μ H_hat Sigma P l ω = 1 :=
  unidirectionalStep_V_add_mul_VBar
    (isUnit_one_sub_unidirectionalPi_mul_proj hH_hat hSigma hP l ω)

theorem measurable_unidirectionalV_comap (μ : Measure Ω)
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (P : ℝ) (l : Fin L) :
    Measurable[infoSubfield (H_hat l)] (unidirectionalV μ H_hat Sigma P l) :=
  measurable_step_V measurable_const (measurable_localMMSEProj_comap H_hat Sigma P l)

theorem measurable_unidirectionalVBar_comap (μ : Measure Ω)
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (P : ℝ) (l : Fin L) :
    Measurable[infoSubfield (H_hat l)] (unidirectionalVBar μ H_hat Sigma P l) :=
  measurable_matrix_sub measurable_const (measurable_matrix_mul
    (measurable_localMMSEProj_comap H_hat Sigma P l)
    (measurable_unidirectionalV_comap μ H_hat Sigma P l))

theorem exists_bound_unidirectionalV {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_hat : ∀ l, Measurable (H_hat l))
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (hP : 0 < P) (l : Fin L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ω i j, ‖unidirectionalV μ H_hat Sigma P l ω i j‖ ≤ B :=
  have hPi := posSemidef_unidirectionalPi (μ := μ) hH_hat hSigma hP l
  exists_bound_step_V hSigma hP hPi.1 hPi.2 l

theorem exists_bound_unidirectionalVBar {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_hat : ∀ l, Measurable (H_hat l))
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (hP : 0 < P) (l : Fin L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ω i j, ‖unidirectionalVBar μ H_hat Sigma P l ω i j‖ ≤ B := by
  obtain ⟨BV, _, hBV⟩ := exists_bound_unidirectionalV (μ := μ) hH_hat hSigma hP l
  refine ⟨1 + (K : ℝ) * 1 * BV, by positivity, fun ω i j ↦ ?_⟩
  rw [unidirectionalVBar_def, Matrix.sub_apply]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_mul_entry_le_of_bounds zero_le_one
    (norm_localMMSEProj_apply_le_one H_hat hSigma hP l ω) (hBV ω) i j))
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem exists_bound_unidirectionalTMMSEPrecoder {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_hat : ∀ l, Measurable (H_hat l))
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hSigma : ∀ l, (Sigma l).PosSemidef)
    {P : ℝ} (hP : 0 < P) (k : Fin K) (l : Fin L) :
    ∃ B : ℝ, ∀ ω, ‖unidirectionalTMMSEPrecoder μ H_hat Sigma P k l ω‖ ≤ B := by
  obtain ⟨BV, hBV0, hBV⟩ := exists_bound_unidirectionalV (μ := μ) hH_hat hSigma hP l
  obtain ⟨Bp, hBp0, hBp⟩ := exists_bound_intervalLeftProd
    (exists_bound_unidirectionalVBar (μ := μ) hH_hat hSigma hP) 0 l.1
  refine ⟨(Real.sqrt P / 2) * ((K : ℝ) * ((K : ℝ) * BV * Bp) * 1), fun ω ↦ ?_⟩
  rw [unidirectionalTMMSEPrecoder_def, Matrix.mul_assoc, matVec_mul, prefixLeftProd_def]
  refine (norm_matVec_localMMSEStage_le H_hat hSigma hP l ω _).trans
    (mul_le_mul_of_nonneg_left ((norm_matVec_le_of_entry_bound (by positivity)
      (fun r c ↦ norm_mul_entry_le_of_bounds hBV0 (hBV ω) (hBp ω) r c)
      (stdBasisVec K k)).trans (by rw [norm_stdBasisVec]))
      (div_nonneg (Real.sqrt_nonneg _) zero_le_two))

end UnidirectionalProperties

/-! ### 2. Theorem 5: Optimality Under Unidirectional CSIT (`ms.tex:313-353`) -/

section Theorem5Unidirectional

variable {Ω : Type*} {L N K : ℕ}

@[instance_reducible]
private noncomputable def supHhatSubfield (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (S : Finset (Fin L)) : MeasurableSpace Ω :=
  ⨆ i ∈ S, infoSubfield (H_hat i)

private lemma supHhatSubfield_le [mΩ : MeasurableSpace Ω]
    {H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH_hat : ∀ l, Measurable (H_hat l))
    (S : Finset (Fin L)) : supHhatSubfield H_hat S ≤ mΩ :=
  iSup₂_le fun i _ ↦ infoSubfield_le (hH_hat i)

private lemma supHhatSubfield_mono (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {S₁ S₂ : Finset (Fin L)} (h : S₁ ⊆ S₂) :
    supHhatSubfield H_hat S₁ ≤ supHhatSubfield H_hat S₂ :=
  iSup₂_le fun i hi ↦ le_iSup₂ (f := fun i _ ↦ infoSubfield (H_hat i)) i (h hi)

private lemma infoSubfield_unidirectionalCSIT_le_sup (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (l : Fin L) :
    infoSubfield (unidirectionalCSIT H_hat l) ≤
      supHhatSubfield H_hat (Finset.univ.filter fun i : Fin L ↦ i.1 ≤ l.1) := by
  rw [infoSubfield_def]
  refine Measurable.comap_le (@Measurable.of_eval _ _ _
    (supHhatSubfield H_hat (Finset.univ.filter fun i : Fin L ↦ i.1 ≤ l.1)) _ _ fun j ↦ ?_)
  have hj : (⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt l.2)⟩ : Fin L) ∈
      Finset.univ.filter fun i : Fin L ↦ i.1 ≤ l.1 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [show (fun ω ↦ unidirectionalCSIT H_hat l ω j) =
      H_hat ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt l.2)⟩ from by ext ω r c; simp]
  exact (measurable_of_infoSubfield _).mono
    (le_iSup₂ (f := fun i _ ↦ infoSubfield (H_hat i)) _ hj) le_rfl

private lemma indep_supHhatSubfield [MeasurableSpace Ω] {μ : Measure Ω}
    {H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hest : HasLocalEstimationError μ H H_hat Sigma)
    {S₁ S₂ : Finset (Fin L)} (hdisj : Disjoint S₁ S₂) :
    Indep (supHhatSubfield H_hat S₁) (supHhatSubfield H_hat S₂) μ := by
  have hH_hat := (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).1
  have hind_all : iIndep (fun i : Fin L ↦ infoSubfield (H_hat i)) μ := by
    have hfun : iIndepFun H_hat μ :=
      (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).2.2.2.2.2.2.comp
        (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
    simpa only [infoSubfield_def] using (iIndepFun_iff_iIndep _ _ _).mp hfun
  exact indep_iSup_of_disjoint (fun i ↦ infoSubfield_le (hH_hat i)) hind_all
    (by simpa [Finset.disjoint_coe] using hdisj)

private lemma measurable_intervalLeftProd_sup {A : Fin L → Ω → Matrix (Fin K) (Fin K) ℂ}
    {H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    (hA : ∀ i, Measurable[infoSubfield (H_hat i)] (A i)) (a b : ℕ) (hb : b ≤ L) :
    Measurable[supHhatSubfield H_hat (Finset.univ.filter fun i : Fin L ↦ a ≤ i.1 ∧ i.1 < b)]
      (fun ω ↦ intervalLeftProd (fun i ↦ if h : i < L then A ⟨i, h⟩ ω else 1) a b) := by
  induction b with
  | zero => simp only [intervalLeftProd_zero]; exact measurable_const
  | succ b ih =>
      by_cases hba : b < a
      · simp_rw [intervalLeftProd_of_le _ (Nat.succ_le_of_lt hba)]; exact measurable_const
      · have hsub : (Finset.univ.filter fun i : Fin L ↦ a ≤ i.1 ∧ i.1 < b) ⊆
            Finset.univ.filter fun i : Fin L ↦ a ≤ i.1 ∧ i.1 < b + 1 := fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
        have hbL : b < L := hb
        have hbmem : (⟨b, hbL⟩ : Fin L) ∈
            Finset.univ.filter fun i : Fin L ↦ a ≤ i.1 ∧ i.1 < b + 1 := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        simp_rw [intervalLeftProd_succ_of_le _ (Nat.not_lt.mp hba)]; simp only [hbL, ↓reduceDIte]
        exact measurable_matrix_mul
          ((hA ⟨b, hbL⟩).mono (le_iSup₂ (f := fun i _ ↦ infoSubfield (H_hat i)) _ hbmem) le_rfl)
          ((ih (Nat.le_of_succ_le hb)).mono (supHhatSubfield_mono H_hat hsub) le_rfl)

private lemma measurable_prefixLeftProd_unidirectionalCSIT
    {A : Fin L → Ω → Matrix (Fin K) (Fin K) ℂ}
    {H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    (hA : ∀ i, Measurable[infoSubfield (H_hat i)] (A i)) {j l : Fin L} (hjl : j.1 ≤ l.1) :
    Measurable[infoSubfield (unidirectionalCSIT H_hat l)]
      (fun ω ↦ prefixLeftProd (fun i ↦ A i ω) j.1) := by
  have hS : supHhatSubfield H_hat (Finset.univ.filter fun i : Fin L ↦ 0 ≤ i.1 ∧ i.1 < j.1) ≤
      infoSubfield (unidirectionalCSIT H_hat l) := iSup₂_le fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact infoSubfield_le_unidirectionalCSIT H_hat (hi.2.le.trans hjl)
  simp_rw [prefixLeftProd_def]
  exact (measurable_intervalLeftProd_sup hA 0 j.1 j.2.le).mono hS le_rfl

private lemma matrixExpectation_intervalLeftProd [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hest : HasLocalEstimationError μ H H_hat Sigma)
    {A : Fin L → Ω → Matrix (Fin K) (Fin K) ℂ}
    (hA : ∀ i, Measurable[infoSubfield (H_hat i)] (A i))
    (hBd : ∀ i, ∃ B : ℝ, 0 ≤ B ∧ ∀ ω r c, ‖A i ω r c‖ ≤ B) (a b : ℕ) (hb : b ≤ L) :
    matrixExpectation μ (fun ω ↦
        intervalLeftProd (fun i ↦ if h : i < L then A ⟨i, h⟩ ω else 1) a b) =
      intervalLeftProd (fun i ↦
        if h : i < L then matrixExpectation μ (A ⟨i, h⟩) else 1) a b := by
  have hH_hat := (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).1
  choose BA hBA0 hBA using hBd
  induction b with
  | zero => simp only [intervalLeftProd_zero]; exact matrixExpectation_one
  | succ b ih =>
      by_cases hba : b < a
      · simp_rw [intervalLeftProd_of_le _ (Nat.succ_le_of_lt hba)]; exact matrixExpectation_one
      · have hbL : b < L := hb
        simp_rw [intervalLeftProd_succ_of_le _ (Nat.not_lt.mp hba)]; simp only [hbL, ↓reduceDIte]
        let S₂ := Finset.univ.filter fun i : Fin L ↦ a ≤ i.1 ∧ i.1 < b
        have hind : Indep (infoSubfield (H_hat ⟨b, hbL⟩)) (supHhatSubfield H_hat S₂) μ := by
          have hs : supHhatSubfield H_hat ({⟨b, hbL⟩} : Finset (Fin L)) =
              infoSubfield (H_hat ⟨b, hbL⟩) := by simp [supHhatSubfield]
          rw [← hs]; exact indep_supHhatSubfield hest (by
            simp only [Finset.disjoint_singleton_left, Finset.mem_filter, Finset.mem_univ,
              true_and, S₂]; omega)
        obtain ⟨Bp, _, hBp⟩ := exists_bound_intervalLeftProd (fun i ↦ ⟨BA i, hBA0 i, hBA i⟩) a b
        have hm2 := measurable_intervalLeftProd_sup hA a b (Nat.le_of_succ_le hb)
        have hInt12 : ∀ r c m, Integrable (fun ω ↦ A ⟨b, hbL⟩ ω r m *
            intervalLeftProd (fun i ↦ if h : i < L then A ⟨i, h⟩ ω else 1) a b m c) μ :=
          fun r c m ↦ (integrable_const (BA ⟨b, hbL⟩ * Bp)).mono'
            (((measurable_matrix_entry ((hA ⟨b, hbL⟩).mono (infoSubfield_le (hH_hat _)) le_rfl)
              r m).mul (measurable_matrix_entry (hm2.mono (supHhatSubfield_le hH_hat _) le_rfl)
              m c)).aestronglyMeasurable)
            (Eventually.of_forall fun ω ↦ by
              rw [norm_mul]
              exact mul_le_mul (hBA ⟨b, hbL⟩ ω r m) (hBp ω m c) (norm_nonneg _) (hBA0 _))
        rw [matrixExpectation_mul_of_indep (infoSubfield_le (hH_hat _))
          (supHhatSubfield_le hH_hat _) hind (hA _) hm2 hInt12, ih (Nat.le_of_succ_le hb)]

private lemma unidirectionalPi_eq_sum_gt [MeasurableSpace Ω] {μ : Measure Ω}
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ) (P : ℝ) (l : Fin L) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ l.1 < j.1),
      matrixExpectation μ (fun ω ↦
        localMMSEProj H_hat Sigma P j ω * unidirectionalV μ H_hat Sigma P j ω) *
      leftMatrixProd (fun i ↦ matrixExpectation μ (unidirectionalVBar μ H_hat Sigma P i))
        (l.1 + 1) (j.1 - 1) =
      unidirectionalPi μ H_hat Sigma P l :=
  backwardRec_eq_sum_gt (unidirectionalPi μ H_hat Sigma P) _ _
    (fun _ hl' ↦ unidirectionalPi_last μ H_hat Sigma P hl')
    (fun _ hl' ↦ unidirectionalPi_succ μ H_hat Sigma P hl') l

private lemma condExp_unidirectional_offDiag [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} (hest : HasLocalEstimationError μ H H_hat Sigma)
    {P : ℝ} (hP : 0 < P) (k : Fin K) (l : Fin L) :
    ∀ j ∈ Finset.univ.filter (fun j : Fin L ↦ l.1 < j.1),
      μ[fun ω' ↦ matVec (H_hat j ω') (unidirectionalTMMSEPrecoder μ H_hat Sigma P k j ω') |
          infoSubfield (unidirectionalCSIT H_hat l)] =ᵐ[μ]
        fun ω ↦ matVec
          (matrixExpectation μ (fun ω' ↦
            localMMSEProj H_hat Sigma P j ω' * unidirectionalV μ H_hat Sigma P j ω') *
            leftMatrixProd (fun i ↦ matrixExpectation μ (unidirectionalVBar μ H_hat Sigma P i))
              (l.1 + 1) (j.1 - 1) *
            (unidirectionalVBar μ H_hat Sigma P l ω *
              prefixLeftProd (fun i ↦ unidirectionalVBar μ H_hat Sigma P i ω) l.1))
          (stdBasisVec K k) := by
  intro j hj
  have hlj : l.1 < j.1 := (Finset.mem_filter.mp hj).2
  have hH_hat := (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).1
  have hSigma := posSemidef_sigma_of_hasLocalEstimationError hest
  let P_mat := localMMSEProj H_hat Sigma P
  let V := unidirectionalV μ H_hat Sigma P
  let VBar := unidirectionalVBar μ H_hat Sigma P
  have hVBar_m : ∀ i, Measurable[infoSubfield (H_hat i)] (VBar i) :=
    measurable_unidirectionalVBar_comap μ H_hat Sigma P
  have hPV_m : ∀ i, Measurable[infoSubfield (H_hat i)] (fun ω ↦ P_mat i ω * V i ω) := fun i ↦
    measurable_matrix_mul (measurable_localMMSEProj_comap H_hat Sigma P i)
      (measurable_unidirectionalV_comap μ H_hat Sigma P i)
  choose BV hBV0 hBV using exists_bound_unidirectionalV (μ := μ) hH_hat hSigma hP
  choose BVBar hBVBar0 hBVBar using exists_bound_unidirectionalVBar (μ := μ) hH_hat hSigma hP
  let S_gt := Finset.univ.filter fun i : Fin L ↦ l.1 < i.1
  let S_mid := Finset.univ.filter fun i : Fin L ↦ l.1 + 1 ≤ i.1 ∧ i.1 < j.1
  have hsub : S_mid ⊆ S_gt := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_mid, S_gt] at hi ⊢; omega
  let M₁ : Ω → Matrix (Fin K) (Fin K) ℂ := fun ω ↦
    (P_mat j ω * V j ω) *
      intervalLeftProd (fun i ↦ if h : i < L then VBar ⟨i, h⟩ ω else 1) (l.1 + 1) j.1
  let M₂ : Ω → Matrix (Fin K) (Fin K) ℂ := fun ω ↦
    VBar l ω * prefixLeftProd (fun i ↦ VBar i ω) l.1
  have hrew : (fun ω' ↦ matVec (H_hat j ω') (unidirectionalTMMSEPrecoder μ H_hat Sigma P k j ω')) =
      fun ω' ↦ matVec (M₁ ω' * M₂ ω') (stdBasisVec K k) := by
    ext ω' : 1
    rw [unidirectionalTMMSEPrecoder_def, ← matVec_mul,
      show H_hat j ω' * (localMMSEStage H_hat Sigma P j ω' * V j ω' *
          prefixLeftProd (fun i ↦ VBar i ω') j.1) = M₁ ω' * M₂ ω' from by
        rw [prefixLeftProd_split (fun i ↦ VBar i ω') hlj j.2.le,
          leftMatrixProd_pred_eq_intervalLeftProd (fun i ↦ VBar i ω') hlj
            (Nat.zero_lt_of_lt hlj)]
        simp only [M₁, M₂, P_mat, localMMSEProj_def, Matrix.mul_assoc]]
  have hm_mid := measurable_intervalLeftProd_sup hVBar_m (l.1 + 1) j.1 j.2.le
  have hM₁_meas : Measurable[supHhatSubfield H_hat S_gt] M₁ := measurable_matrix_mul
    ((hPV_m j).mono (le_iSup₂ (f := fun i _ ↦ infoSubfield (H_hat i)) j
      (by simpa [S_gt] using hlj)) le_rfl)
    (hm_mid.mono (supHhatSubfield_mono H_hat hsub) le_rfl)
  have hM₂_meas : Measurable[infoSubfield (unidirectionalCSIT H_hat l)] M₂ := measurable_matrix_mul
    ((hVBar_m l).mono (infoSubfield_le_unidirectionalCSIT H_hat le_rfl) le_rfl)
    (measurable_prefixLeftProd_unidirectionalCSIT hVBar_m le_rfl)
  obtain ⟨BL, hBL0, hBL⟩ := exists_bound_intervalLeftProd
    (fun i ↦ ⟨BVBar i, hBVBar0 i, hBVBar i⟩) (l.1 + 1) j.1
  obtain ⟨BPref, hBPref0, hBPref⟩ := exists_bound_intervalLeftProd
    (fun i ↦ ⟨BVBar i, hBVBar0 i, hBVBar i⟩) 0 l.1
  let BPV : ℝ := (K : ℝ) * 1 * BV j
  have hBPV0 : 0 ≤ BPV := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) zero_le_one) (hBV0 j)
  have hBPV : ∀ ω r c, ‖(P_mat j ω * V j ω) r c‖ ≤ BPV := fun ω r c ↦
    norm_mul_entry_le_of_bounds zero_le_one (norm_localMMSEProj_apply_le_one H_hat hSigma hP j ω)
      (hBV j ω) r c
  have hBVBar_l := hBVBar0 l
  have hce := condExp_matVec_mul_of_indep (supHhatSubfield_le hH_hat S_gt)
    (infoSubfield_le (measurable_unidirectionalCSIT hH_hat l))
    (indep_of_indep_of_le_right
      (indep_supHhatSubfield hest (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega))
      (infoSubfield_unidirectionalCSIT_le_sup H_hat l))
    hM₁_meas hM₂_meas
    (B₁ := (K : ℝ) * BPV * BL) (B₂ := (K : ℝ) * BVBar l * BPref)
    (by positivity) (by positivity)
    (fun ω r c ↦ norm_mul_entry_le_of_bounds hBPV0 (hBPV ω) (hBL ω) r c)
    (fun ω r c ↦ norm_mul_entry_le_of_bounds hBVBar_l (hBVBar l ω)
      (by simpa only [prefixLeftProd_def] using hBPref ω) r c) (stdBasisVec K k)
  have hfac : matrixExpectation μ M₁ = matrixExpectation μ (fun ω ↦ P_mat j ω * V j ω) *
      leftMatrixProd (fun i ↦ matrixExpectation μ (VBar i)) (l.1 + 1) (j.1 - 1) := by
    have hind_j : Indep (infoSubfield (H_hat j)) (supHhatSubfield H_hat S_mid) μ := by
      have hs : supHhatSubfield H_hat ({j} : Finset (Fin L)) = infoSubfield (H_hat j) := by
        simp [supHhatSubfield]
      rw [← hs]; exact indep_supHhatSubfield hest (by
        simp only [Finset.disjoint_singleton_left, Finset.mem_filter, Finset.mem_univ,
          true_and, S_mid]; omega)
    have hInt_mul : ∀ r c m, Integrable (fun ω ↦ (P_mat j ω * V j ω) r m *
        intervalLeftProd (fun i ↦ if h : i < L then VBar ⟨i, h⟩ ω else 1) (l.1 + 1) j.1 m c)
        μ := fun r c m ↦
      (integrable_const (BPV * BL)).mono' (((measurable_matrix_entry ((hPV_m j).mono
        (infoSubfield_le (hH_hat j)) le_rfl) r m).mul (measurable_matrix_entry
        (hm_mid.mono (supHhatSubfield_le hH_hat S_mid) le_rfl) m c)).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          rw [norm_mul]; exact mul_le_mul (hBPV ω r m) (hBL ω m c) (norm_nonneg _) hBPV0)
    rw [show M₁ = fun ω ↦ (P_mat j ω * V j ω) *
        intervalLeftProd (fun i ↦ if h : i < L then VBar ⟨i, h⟩ ω else 1) (l.1 + 1) j.1 from rfl,
      matrixExpectation_mul_of_indep (infoSubfield_le (hH_hat j))
        (supHhatSubfield_le hH_hat S_mid) hind_j (hPV_m j) hm_mid hInt_mul,
      leftMatrixProd_pred_eq_intervalLeftProd (fun i ↦ matrixExpectation μ (VBar i))
        (Nat.succ_le_of_lt hlj) (Nat.zero_lt_of_lt hlj)]
    congr 1
    exact matrixExpectation_intervalLeftProd hest hVBar_m
      (fun i ↦ ⟨BVBar i, hBVBar0 i, hBVBar i⟩) (l.1 + 1) j.1 j.2.le
  rw [hfac] at hce; rw [hrew]; exact hce

/-- **Theorem 5** (`ms.tex:313-353`):
Under unidirectional CSIT sharing `S_l = (Ĥ_0, …, Ĥ_l)`, `unidirectionalTMMSEPrecoder` is the
almost-surely unique optimal team MMSE precoder (`unitWeights K`). -/
theorem teamMMSE_unidirectional_isTeamOptimal [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    {Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ} {P : ℝ}
    (hest : HasLocalEstimationError μ H H_hat Sigma)
    (hQ : HasFiniteGramSecondMoment μ H P) (hP : 0 < P) (k : Fin K) :
    let t_star := unidirectionalTMMSEPrecoder μ H_hat Sigma P k
    IsTeamPrecoder μ (unidirectionalCSIT H_hat) t_star ∧
      HasBlockGramL2 μ H t_star ∧
      IsStationaryLinear μ (unidirectionalCSIT H_hat) H P k t_star ∧
      IsTeamOptimal μ (unidirectionalCSIT H_hat) (unitWeights K) H P k t_star ∧
      (∀ t, IsTeamOptimal μ (unidirectionalCSIT H_hat) (unitWeights K) H P k t →
        ∀ l, t l =ᵐ[μ] t_star l) := by
  intro t_star
  have hH_hat := (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).1
  have hH := (hasLocalEstimationError_def μ H H_hat Sigma ▸ hest).2.1
  have hSigma := posSemidef_sigma_of_hasLocalEstimationError hest
  have hS := measurable_unidirectionalCSIT hH_hat
  have hmarkov := hasMarkovCSITSharing_unidirectionalCSIT hest
  have hbd : ∀ l, ∃ B : ℝ, ∀ᵐ ω ∂μ, ‖t_star l ω‖ ≤ B := fun l ↦ by
    obtain ⟨B, hB⟩ := exists_bound_unidirectionalTMMSEPrecoder (μ := μ) hH_hat hSigma hP k l
    exact ⟨B, Eventually.of_forall hB⟩
  have htp : IsTeamPrecoder μ (unidirectionalCSIT H_hat) t_star := by
    rw [isTeamPrecoder_iff]; intro l; rw [isLocalPrecoder_iff]
    have hsm : StronglyMeasurable[infoSubfield (unidirectionalCSIT H_hat l)] (t_star l) :=
      stronglyMeasurable_matVec (measurable_matrix_mul (measurable_matrix_mul
        ((measurable_localMMSEStage_comap H_hat Sigma P l).mono
          (infoSubfield_le_unidirectionalCSIT H_hat le_rfl) le_rfl)
        ((measurable_unidirectionalV_comap μ H_hat Sigma P l).mono
          (infoSubfield_le_unidirectionalCSIT H_hat le_rfl) le_rfl))
        (measurable_prefixLeftProd_unidirectionalCSIT
          (measurable_unidirectionalVBar_comap μ H_hat Sigma P) le_rfl))
        stronglyMeasurable_const
    obtain ⟨B, hBl⟩ := hbd l
    exact ⟨hsm, MemLp.of_bound (hsm.mono (infoSubfield_le (hS l))).aestronglyMeasurable B hBl⟩
  have hL2 := hasBlockGramL2_of_uniform_bound hS hQ htp hbd
  have hfin := hasFiniteMSE_of_hasBlockGramL2 hS hH hP k htp hL2
  have hstat : IsStationaryLinear μ (unidirectionalCSIT H_hat) H P k t_star := by
    rw [stationarity_imperfect_iff hest hS hmarkov hQ hP k htp hfin]; intro l
    let P_mat := localMMSEProj H_hat Sigma P
    let V := unidirectionalV μ H_hat Sigma P
    let VBar := unidirectionalVBar μ H_hat Sigma P
    obtain ⟨hsplit_set, hdisj⟩ := split_erase_lt_gt l
    have hj_lt_ce : ∀ j ∈ Finset.univ.filter fun j : Fin L ↦ j.1 < l.1,
        μ[fun ω' ↦ matVec (H_hat j ω') (t_star j ω') |
            infoSubfield (unidirectionalCSIT H_hat l)] =ᵐ[μ]
          fun ω ↦ matVec (P_mat j ω * V j ω * prefixLeftProd (fun i ↦ VBar i ω) j.1)
            (stdBasisVec K k) := fun j hj ↦ by
      have hjlt : j.1 < l.1 := (Finset.mem_filter.mp hj).2
      have hrew : (fun ω' ↦ matVec (H_hat j ω') (t_star j ω')) =
          fun ω' ↦ matVec (P_mat j ω' * V j ω' * prefixLeftProd (fun i ↦ VBar i ω') j.1)
            (stdBasisVec K k) := by
        ext ω' r; simp [t_star, unidirectionalTMMSEPrecoder_def, P_mat, localMMSEProj_def, V, VBar,
          matVec_mul, Matrix.mul_assoc]
      have hm_j := infoSubfield_le_unidirectionalCSIT H_hat (j := j) (l := l) hjlt.le
      have hsm_j : StronglyMeasurable[infoSubfield (unidirectionalCSIT H_hat l)]
          (fun ω' ↦ matVec (H_hat j ω') (t_star j ω')) := by
        rw [hrew]
        exact stronglyMeasurable_matVec (measurable_matrix_mul (measurable_matrix_mul
          ((measurable_localMMSEProj_comap H_hat Sigma P j).mono hm_j le_rfl)
          ((measurable_unidirectionalV_comap μ H_hat Sigma P j).mono hm_j le_rfl))
          (measurable_prefixLeftProd_unidirectionalCSIT
            (measurable_unidirectionalVBar_comap μ H_hat Sigma P) hjlt.le))
          stronglyMeasurable_const
      obtain ⟨Bj, hBj⟩ := exists_bound_unidirectionalTMMSEPrecoder (μ := μ) hH_hat hSigma hP k j
      exact (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (infoSubfield_le (hS l)) hsm_j
        (integrable_matVec_Hhat_of_bound hest hQ hP ((tp_sm htp j).mono (infoSubfield_le (hS j)))
          hBj j))).trans (Eventually.of_forall fun ω ↦ by rw [hrew])
    filter_upwards [ae_ball_of_forall_ae hj_lt_ce,
      ae_ball_of_forall_ae (condExp_unidirectional_offDiag hest hP k l)] with ω hltω hgtω
    rw [hsplit_set, Finset.sum_union hdisj, Finset.sum_congr rfl hltω, Finset.sum_congr rfl hgtω,
      show ∑ j ∈ Finset.univ.filter fun j : Fin L ↦ l.1 < j.1,
          matVec (matrixExpectation μ (fun ω' ↦ P_mat j ω' * V j ω') *
            leftMatrixProd (fun i ↦ matrixExpectation μ (VBar i)) (l.1 + 1) (j.1 - 1) *
            (VBar l ω * prefixLeftProd (fun i ↦ VBar i ω) l.1)) (stdBasisVec K k) =
        matVec (unidirectionalPi μ H_hat Sigma P l *
          (VBar l ω * prefixLeftProd (fun i ↦ VBar i ω) l.1)) (stdBasisVec K k) from by
        rw [← matVec_sum_left, ← Finset.sum_mul, unidirectionalPi_eq_sum_gt]]
    dsimp only [t_star]; rw [unidirectionalTMMSEPrecoder_def]
    simpa only [V, VBar] using unidirectional_stationarity_eq (localMMSEStage H_hat Sigma P l ω)
      (fun i ↦ P_mat i ω) (fun i ↦ V i ω) (fun i ↦ VBar i ω) (unidirectionalPi μ H_hat Sigma P)
      (fun _ ↦ rfl) (fun i ↦ unidirectionalV_add_pi_mul_vbar hH_hat hSigma hP i ω) l k
  have hopt := isTeamOptimal_of_isStationaryLinear hS hQ hP hstat hL2
  exact ⟨htp, hL2, hstat, hopt, fun t ht l ↦ ae_eq_of_isTeamOptimal hS hH hP ht hopt l⟩

end Theorem5Unidirectional

/-! ### 3. Remark 2: Forward Sequential Matrix and Symbol-State Realizations (`ms.tex:355-359`) -/

section Remark2Recursive

variable {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}

/-- Sequentially forwarded `K × K` aggregate information matrix `M_l = ∏_{i < l} V̄_i`
with `M_0 = I` and `M_{l+1} = V̄_l M_l` (`ms.tex:356`, Remark 2). -/
noncomputable def unidirectionalStateMatrix (μ : Measure Ω)
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (P : ℝ) : ℕ → Ω → Matrix (Fin K) (Fin K) ℂ
  | 0, _ => 1
  | l + 1, ω =>
      if h : l < L then
        unidirectionalVBar μ H_hat Sigma P ⟨l, h⟩ ω *
          unidirectionalStateMatrix μ H_hat Sigma P l ω
      else unidirectionalStateMatrix μ H_hat Sigma P l ω

@[simp]
theorem unidirectionalStateMatrix_zero (μ : Measure Ω)
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (P : ℝ) (ω : Ω) : unidirectionalStateMatrix μ H_hat Sigma P 0 ω = 1 := by rfl

theorem unidirectionalStateMatrix_succ (μ : Measure Ω)
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (P : ℝ) {l : ℕ} (hl : l < L) (ω : Ω) :
    unidirectionalStateMatrix μ H_hat Sigma P (l + 1) ω =
      unidirectionalVBar μ H_hat Sigma P ⟨l, hl⟩ ω *
        unidirectionalStateMatrix μ H_hat Sigma P l ω := by
  simp [unidirectionalStateMatrix, hl]

/-- Equivalence between `unidirectionalStateMatrix` and `prefixLeftProd` (`ms.tex:356`). -/
theorem unidirectionalStateMatrix_eq_prefixLeftProd (μ : Measure Ω)
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (P : ℝ) (l : ℕ) (ω : Ω) :
    unidirectionalStateMatrix μ H_hat Sigma P l ω =
      prefixLeftProd (fun i ↦ unidirectionalVBar μ H_hat Sigma P i ω) l := by
  induction l with
  | zero => simp
  | succ l ih =>
      by_cases hl : l < L
      · rw [unidirectionalStateMatrix_succ μ H_hat Sigma P hl ω, ih, prefixLeftProd_succ _ hl]
      · simp only [unidirectionalStateMatrix, hl, ↓reduceDIte]
        rw [ih, prefixLeftProd_succ_of_le _ (Nat.not_lt.mp hl)]

/-- Expression of the optimal unidirectional precoder via `unidirectionalStateMatrix`
(`ms.tex:356`, Remark 2). -/
theorem unidirectionalTMMSEPrecoder_eq_stateMatrix (μ : Measure Ω)
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (P : ℝ) (k : Fin K) (l : Fin L) (ω : Ω) :
    unidirectionalTMMSEPrecoder μ H_hat Sigma P k l ω =
      matVec (localMMSEStage H_hat Sigma P l ω * unidirectionalV μ H_hat Sigma P l ω *
        unidirectionalStateMatrix μ H_hat Sigma P l.1 ω) (stdBasisVec K k) := by
  rw [unidirectionalTMMSEPrecoder_def, unidirectionalStateMatrix_eq_prefixLeftProd]

/-- Sequentially forwarded `K`-dimensional precoded symbol vector `s_l = (∏_{i < l} V̄_i) u`
with `s_0 = u` and `s_{l+1} = V̄_l s_l` (`ms.tex:358`, Remark 2). -/
noncomputable def unidirectionalSymbolState (μ : Measure Ω)
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (P : ℝ) (u : Fin K → Ω → ℂ) : ℕ → Ω → EuclideanSpace ℂ (Fin K)
  | 0, ω => WithLp.toLp 2 (fun k ↦ u k ω)
  | l + 1, ω =>
      if h : l < L then
        matVec (unidirectionalVBar μ H_hat Sigma P ⟨l, h⟩ ω)
          (unidirectionalSymbolState μ H_hat Sigma P u l ω)
      else unidirectionalSymbolState μ H_hat Sigma P u l ω

@[simp]
theorem unidirectionalSymbolState_zero (μ : Measure Ω)
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (P : ℝ) (u : Fin K → Ω → ℂ) (ω : Ω) :
    unidirectionalSymbolState μ H_hat Sigma P u 0 ω = WithLp.toLp 2 (fun k ↦ u k ω) := by rfl

theorem unidirectionalSymbolState_succ (μ : Measure Ω)
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (P : ℝ) (u : Fin K → Ω → ℂ) {l : ℕ} (hl : l < L) (ω : Ω) :
    unidirectionalSymbolState μ H_hat Sigma P u (l + 1) ω =
      matVec (unidirectionalVBar μ H_hat Sigma P ⟨l, hl⟩ ω)
        (unidirectionalSymbolState μ H_hat Sigma P u l ω) := by
  simp [unidirectionalSymbolState, hl]

/-- Closed form `s_l = M_l u` for the sequential symbol state (`ms.tex:358`). -/
theorem unidirectionalSymbolState_eq_matVec_stateMatrix (μ : Measure Ω)
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (P : ℝ) (u : Fin K → Ω → ℂ) (l : ℕ) (ω : Ω) :
    unidirectionalSymbolState μ H_hat Sigma P u l ω =
      matVec (unidirectionalStateMatrix μ H_hat Sigma P l ω) (WithLp.toLp 2 (fun k ↦ u k ω)) := by
  induction l with
  | zero => simp
  | succ l ih =>
      by_cases hl : l < L
      · rw [unidirectionalSymbolState_succ μ H_hat Sigma P u hl ω,
          unidirectionalStateMatrix_succ μ H_hat Sigma P hl ω, ih, matVec_mul]
      · simp only [unidirectionalSymbolState, unidirectionalStateMatrix, hl, ↓reduceDIte]; exact ih

/-- **Remark 2** (`ms.tex:355-359`):
The transmitted signal under optimal unidirectional TMMSE precoding equals
`x_l = F_l V_l s_l`, requiring only sequential forwarding of the `K`-dimensional vector `s_l`. -/
theorem precodedSignal_unidirectional_eq_symbolState (μ : Measure Ω)
    (H_hat : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (Sigma : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (P : ℝ) (u : Fin K → Ω → ℂ) (l : Fin L) (ω : Ω) :
    precodedSignal (unidirectionalTMMSEPrecoder μ H_hat Sigma P) u l ω =
      matVec (localMMSEStage H_hat Sigma P l ω * unidirectionalV μ H_hat Sigma P l ω)
        (unidirectionalSymbolState μ H_hat Sigma P u l.1 ω) := by
  have hvec : ∑ k : Fin K, u k ω • stdBasisVec K k = WithLp.toLp 2 (fun k ↦ u k ω) := by
    ext j
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, stdBasisVec_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [precodedSignal_def]
  simp_rw [unidirectionalTMMSEPrecoder_eq_stateMatrix, ← matVec_smul, ← matVec_sum_right, hvec,
    unidirectionalSymbolState_eq_matVec_stateMatrix, ← matVec_mul]

end Remark2Recursive

end Papers.arxiv_2104_15027
