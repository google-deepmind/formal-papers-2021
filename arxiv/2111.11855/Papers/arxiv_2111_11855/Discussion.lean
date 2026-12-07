module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pourya Habib Zadeh, Suvrit Sra,
   "Introducing discrepancy values of matrices with application to bounding norms of
   commutators", arXiv:2111.11855v3, https://arxiv.org/abs/2111.11855v3, DOI:
   https://doi.org/10.1016/j.laa.2022.06.026. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11855.MinimaxDuality

/-!
# The Commutator Discrepancy Conjecture and the $2 \times 2$ Case

Section 7 of *Introducing discrepancy values of matrices with application to bounding norms of
commutators* by Pourya Habib Zadeh and Suvrit Sra (`arXiv:2111.11855v3`).

## Main declarations

* Conjecture 7.1: `CommutatorDiscrepancyConjecture`,
  `commutatorDiscrepancyConjecture_def`, `commutatorDiscrepancyConjecture_iff`.
* Unitary reformulation: `commutatorDiscrepancyConjecture_iff_forall_unitary`.
* Closed-form $2 \times 2$ discrepancy values and unconditional $n \le 2$ proof:
  `discrepancyValues_fin_two`, `discrepancyValues_real_fin_two`,
  `discrepancyValues_fin_two_complex_erratum_example`, `commutatorDiscrepancy_of_le_two`.

## Source correspondence

* `discussion.tex`:
  Conjecture 7.1 (`\label{conj:squareM}`, `lines 9-15`), unitary reformulation (`lines 16-19`),
  $2 \times 2$ formula and eq. (7.2) (`lines 20-28`).

## Formalization notes

* Equation (7.2) in `discussion.tex` (line 22) holds for real $2 \times 2$ matrices
  (`discrepancyValues_real_fin_two`), whereas $\boldsymbol{\delta}(A) =
  \boldsymbol{\sigma}(A - \frac{\mathrm{tr}(A)}{2} I_2)$ holds for all complex $2 \times 2$
  matrices (`discrepancyValues_fin_two`); literal eq. (7.2) produces a negative expression under
  the outer square root on $\mathrm{diag}(i, -i)$
  (`discrepancyValues_fin_two_complex_erratum_example`).
-/

public section
noncomputable section

open scoped Matrix BigOperators

namespace Papers.arxiv_2111_11855

open Matrix

section DiscussionConjecture

/-- **Conjecture 7.1** (`discussion.tex`, lines 9--15) of
Habib Zadeh and Sra (*Linear Algebra Appl.*, 2022, `arXiv:2111.11855v3`): for all $n \times n$
complex matrices $A$ and $B$,
$\boldsymbol{\sigma}([A, B]) \prec_w 2 \boldsymbol{\delta}(A) \boldsymbol{\delta}(B)$. -/
def CommutatorDiscrepancyConjecture : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ),
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec ⁅A, B⁆)
      ((2 : ℝ) • (discrepancyValues A * discrepancyValues B))

theorem commutatorDiscrepancyConjecture_def :
    CommutatorDiscrepancyConjecture =
      ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ),
        TauCeti.IsWeaklyMajorizedBy (singularValuesVec ⁅A, B⁆)
          ((2 : ℝ) • (discrepancyValues A * discrepancyValues B)) := by rfl

@[simp] theorem commutatorDiscrepancyConjecture_iff :
    CommutatorDiscrepancyConjecture ↔
      ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ),
        TauCeti.IsWeaklyMajorizedBy (singularValuesVec ⁅A, B⁆)
          ((2 : ℝ) • (discrepancyValues A * discrepancyValues B)) := Iff.rfl

/-- **Unitary reformulation of Conjecture 7.1** (`discussion.tex`, lines 16--19):
$\boldsymbol{\sigma}([A, B]) \prec_w 2 \boldsymbol{\delta}(A) \boldsymbol{\delta}(B)$ for all
$A, B$ if and only if
$\boldsymbol{\delta}(U [A, B]) \prec_w 2 \boldsymbol{\delta}(A) \boldsymbol{\delta}(B)$
for all $A, B$ and all unitary matrices $U \in \mathbf{U}(n)$. -/
theorem commutatorDiscrepancyConjecture_iff_forall_unitary :
    CommutatorDiscrepancyConjecture ↔
      ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (U : unitaryGroup (Fin n) ℂ),
        TauCeti.IsWeaklyMajorizedBy (discrepancyValues ((U : Matrix (Fin n) (Fin n) ℂ) * ⁅A, B⁆))
          ((2 : ℝ) • (discrepancyValues A * discrepancyValues B)) := by
  constructor
  · intro hconj n A B U
    have h1 := hconj n A B
    refine
      { antitone_left := antitone_discrepancyValues _
        antitone_right := h1.antitone_right
        nonneg_left := discrepancyValues_nonneg _
        nonneg_right := h1.nonneg_right
        prefixSum_le := fun k ↦ ?_ }
    have hleft : TauCeti.prefixSum k (discrepancyValues (U.1 * ⁅A, B⁆)) ≤
        TauCeti.prefixSum k (singularValuesVec ⁅A, B⁆) := by
      rcases le_or_gt k n with hkn | hnk
      · rw [prefixSum_discrepancyValues _ hkn, ← kyFanNorm_eq_prefixSum_singularValuesVec,
          ← kyFanNorm_unitary_mul U ⁅A, B⁆ k]
        exact discrepancyNorm_le_kyFanNorm _ k
      · rw [TauCeti.prefixSum_of_le hnk.le, TauCeti.prefixSum_of_le hnk.le,
          ← TauCeti.prefixSum_of_le (le_refl n), ← TauCeti.prefixSum_of_le (le_refl n),
          prefixSum_discrepancyValues _ le_rfl,
          ← kyFanNorm_eq_prefixSum_singularValuesVec, ← kyFanNorm_unitary_mul U ⁅A, B⁆ n]
        exact discrepancyNorm_le_kyFanNorm _ n
    exact hleft.trans (h1.prefixSum_le k)
  · intro hU n A B
    have hanti_r : Antitone ((2 : ℝ) • (discrepancyValues A * discrepancyValues B)) :=
      fun _ _ hij ↦ mul_le_mul_of_nonneg_left
        (mul_le_mul (antitone_discrepancyValues A hij) (antitone_discrepancyValues B hij)
          (discrepancyValues_nonneg B _) (discrepancyValues_nonneg A _)) zero_le_two
    have hnonneg_r : 0 ≤ (2 : ℝ) • (discrepancyValues A * discrepancyValues B) :=
      fun i ↦ mul_nonneg zero_le_two
        (mul_nonneg (discrepancyValues_nonneg A i) (discrepancyValues_nonneg B i))
    refine
      { antitone_left := antitone_singularValuesVec _
        antitone_right := hanti_r
        nonneg_left := singularValuesVec_nonneg _
        nonneg_right := hnonneg_r
        prefixSum_le := fun k ↦ ?_ }
    rcases lt_or_ge n 2 with hn2 | hn2
    · have hcomm0 : ⁅A, B⁆ = 0 := by
        rw [Ring.lie_def]
        ext i j
        rcases eq_or_ne n 0 with rfl | hn0
        · exact Fin.elim0 i
        · have hn1 : n = 1 := by omega
          subst hn1
          have hi : i = 0 := Subsingleton.elim _ _
          have hj : j = 0 := Subsingleton.elim _ _
          subst hi; subst hj
          simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero,
            Matrix.zero_apply]
          ring
      rw [hcomm0, singularValuesVec_zero, TauCeti.prefixSum_def, TauCeti.prefixSum_def]
      simp only [Pi.zero_apply, Finset.sum_const_zero]
      exact Finset.sum_nonneg fun i _ ↦ hnonneg_r i
    · have hkn_red (m : ℕ) (hm : m ≤ n) :
          TauCeti.prefixSum m (singularValuesVec ⁅A, B⁆) ≤
            TauCeti.prefixSum m ((2 : ℝ) • (discrepancyValues A * discrepancyValues B)) := by
        rw [← kyFanNorm_eq_prefixSum_singularValuesVec]
        obtain ⟨Q, -, hQ⟩ := (isGreatest_discrepancyNorm_mul_unitary ⁅A, B⁆ (Or.inl (by omega))
          (k := m)).1
        dsimp only at hQ
        rw [← hQ]
        have hconj_eq : discrepancyNorm (⁅A, B⁆ * Q.1) m = discrepancyNorm (Q.1 * ⁅A, B⁆) m := by
          have h1 : Q.1 * (⁅A, B⁆ * Q.1) * Q.1ᴴ = Q.1 * ⁅A, B⁆ := by
            have hQQ : Q.1 * Q.1ᴴ = 1 := by
              simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self Q
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hQQ, Matrix.mul_one]
          rw [← h1, discrepancyNorm_unitary_conj]
        rw [hconj_eq, ← prefixSum_discrepancyValues _ hm]
        exact (hU n A B Q).prefixSum_le m
      rcases le_or_gt k n with hkn | hnk
      · exact hkn_red k hkn
      · rw [TauCeti.prefixSum_of_le hnk.le, TauCeti.prefixSum_of_le hnk.le,
          ← TauCeti.prefixSum_of_le (le_refl n), ← TauCeti.prefixSum_of_le (le_refl n)]
        exact hkn_red n le_rfl

/-- **$2 \times 2$ exact discrepancy values** (`discussion.tex`, line 24): for every complex
$2 \times 2$ matrix $A \in M_2(\mathbb{C})$,
$\boldsymbol{\delta}(A) = \boldsymbol{\sigma}\!\left(A - \frac{\mathrm{tr}(A)}{2} I_2\right)$. -/
theorem discrepancyValues_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    discrepancyValues A = singularValuesVec (A - (A.trace / 2) • 1) := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := A - (A.trace / 2) • 1
  have hBtr : B.trace = 0 := by
    simp only [B, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    ring
  obtain ⟨U, hUdiag⟩ := exists_unitary_conj_diag_eq_zero hBtr
  let C : Matrix (Fin 2) (Fin 2) ℂ := U.1ᴴ * B * U.1
  have hC00 : C 0 0 = 0 := hUdiag 0
  have hC11 : C 1 1 = 0 := hUdiag 1
  let b : ℂ := C 0 1
  let c : ℂ := C 1 0
  let p : ℂ → ℂ := fun z ↦ if z = 0 then 1 else z / (‖z‖ : ℂ)
  have hp_norm (z : ℂ) : ‖p z‖ = 1 := by
    dsimp only [p]; split_ifs with hz
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz)]
  have hp_star (z : ℂ) : starRingEnd ℂ (p z) * z = (‖z‖ : ℂ) := by
    dsimp only [p]; split_ifs with hz
    · simp [hz]
    · have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
        ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      push_cast; rw [sq, mul_div_cancel_right₀ _ hn]
  have hp_unit (z : ℂ) : starRingEnd ℂ (p z) * p z = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      hp_norm z]; norm_num
  have hC_sv : singularValuesVec C = ![max ‖b‖ ‖c‖, min ‖b‖ ‖c‖] := by
    by_cases hbc : ‖c‖ ≤ ‖b‖
    · let P : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![p b, p c]
      let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
      have hP : P ∈ unitaryGroup (Fin 2) ℂ := by
        rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
          diagonal_mul_diagonal, ← diagonal_one]
        congr 1; ext i; fin_cases i <;> simp [hp_unit]
      have hQ : Q ∈ unitaryGroup (Fin 2) ℂ := by
        rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
      have hfac : C = (⟨P, hP⟩ : unitaryGroup (Fin 2) ℂ).1 *
          diagonal (fun i : Fin 2 ↦ ((![‖b‖, ‖c‖] i : ℝ) : ℂ)) *
          (⟨Q, hQ⟩ : unitaryGroup (Fin 2) ℂ).1 := by
        ext i j
        have hpb : p b * (‖b‖ : ℂ) = b := by
          dsimp only [p]; split_ifs with h
          · simp [h]
          · exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))
        have hpc : p c * (‖c‖ : ℂ) = c := by
          dsimp only [p]; split_ifs with h
          · simp [h]
          · exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))
        fin_cases i <;> fin_cases j <;>
          simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two, hC00, hC11, b, c, hpb, hpc]
      ext i
      rw [singularValuesVec_apply,
        singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary C ![‖b‖, ‖c‖]
          (fun j ↦ by fin_cases j <;> exact norm_nonneg _)
          (fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all)
          ⟨P, hP⟩ ⟨Q, hQ⟩ hfac i]
      fin_cases i <;> simp [max_eq_left hbc, min_eq_right hbc]
    · push Not at hbc
      let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, p b], ![p c, 0]]
      have hP : P ∈ unitaryGroup (Fin 2) ℂ := by
        rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [P, Matrix.mul_apply, Fin.sum_univ_two, hp_unit]
      have hfac : C = (⟨P, hP⟩ : unitaryGroup (Fin 2) ℂ).1 *
          diagonal (fun i : Fin 2 ↦ ((![‖c‖, ‖b‖] i : ℝ) : ℂ)) *
          (1 : unitaryGroup (Fin 2) ℂ).1 := by
        have hpb : p b * (‖b‖ : ℂ) = b := by
          dsimp only [p]; split_ifs with h
          · simp [h]
          · exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))
        have hpc : p c * (‖c‖ : ℂ) = c := by
          dsimp only [p]; split_ifs with h
          · simp [h]
          · exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))
        change C = P * diagonal (fun i : Fin 2 ↦ ((![‖c‖, ‖b‖] i : ℝ) : ℂ)) * 1
        rw [Matrix.mul_one]
        ext i j; rw [Matrix.mul_diagonal]
        fin_cases i <;> fin_cases j <;> simp [P, hC00, hC11, b, c, hpb, hpc]
      ext i
      rw [singularValuesVec_apply,
        singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary C ![‖c‖, ‖b‖]
          (fun j ↦ by fin_cases j <;> exact norm_nonneg _)
          (fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all [hbc.le])
          ⟨P, hP⟩ 1 hfac i]
      fin_cases i <;> simp [max_eq_right hbc.le, min_eq_left hbc.le]
  have hC_kf1 : kyFanNorm C 1 = max ‖b‖ ‖c‖ := by
    rw [kyFanNorm_eq_prefixSum_singularValuesVec, hC_sv,
      TauCeti.prefixSum_succ (by omega), TauCeti.prefixSum_zero]; simp
  have hC_kf2 : kyFanNorm C 2 = max ‖b‖ ‖c‖ + min ‖b‖ ‖c‖ := by
    rw [kyFanNorm_eq_prefixSum_singularValuesVec, hC_sv, TauCeti.prefixSum_of_le le_rfl,
      Fin.sum_univ_two]; simp
  have hC_disc1 : discrepancyNorm C 1 = kyFanNorm C 1 := by
    refine le_antisymm (discrepancyNorm_le_kyFanNorm C 1) ?_
    rw [hC_kf1, max_le_iff]
    let M₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![starRingEnd ℂ (p b), 0]]
    let M₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, starRingEnd ℂ (p c)], ![0, 0]]
    have hM1_mem : M₁ ∈ tracelessKyFanDualBall 2 1 := by
      let U₁ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
      let V₁ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![0], ![starRingEnd ℂ (p b)]]
      have hU1 : IsMatrixIsometry U₁ := by
        rw [isMatrixIsometry_iff]; ext i j; fin_cases i; fin_cases j
        simp [U₁, Matrix.mul_apply, Fin.sum_univ_two]
      have hV1 : IsMatrixIsometry V₁ := by
        rw [isMatrixIsometry_iff]; ext i j; fin_cases i; fin_cases j
        have hst : p b * starRingEnd ℂ (p b) = 1 := by
          simpa [RCLike.star_def, mul_comm] using hp_unit b
        simp [V₁, Matrix.mul_apply, Fin.sum_univ_two, hst]
      have hM1_eq : M₁ = V₁ * U₁ᴴ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M₁, U₁, V₁, Matrix.mul_apply]
      refine (mem_tracelessKyFanDualBall_iff).mpr
        ⟨partialIsometryOrderSet_subset_kyFanDualBall 2 1
          ((mem_partialIsometryOrderSet_iff).mpr ⟨U₁, V₁, hU1, hV1, hM1_eq⟩), ?_⟩
      simp [M₁, Matrix.trace, Fin.sum_univ_two]
    have hM2_mem : M₂ ∈ tracelessKyFanDualBall 2 1 := by
      let U₂ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![0], ![1]]
      let V₂ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![starRingEnd ℂ (p c)], ![0]]
      have hU2 : IsMatrixIsometry U₂ := by
        rw [isMatrixIsometry_iff]; ext i j; fin_cases i; fin_cases j
        simp [U₂, Matrix.mul_apply, Fin.sum_univ_two]
      have hV2 : IsMatrixIsometry V₂ := by
        rw [isMatrixIsometry_iff]; ext i j; fin_cases i; fin_cases j
        have hst : p c * starRingEnd ℂ (p c) = 1 := by
          simpa [RCLike.star_def, mul_comm] using hp_unit c
        simp [V₂, Matrix.mul_apply, Fin.sum_univ_two, hst]
      have hM2_eq : M₂ = V₂ * U₂ᴴ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M₂, U₂, V₂, Matrix.mul_apply]
      refine (mem_tracelessKyFanDualBall_iff).mpr
        ⟨partialIsometryOrderSet_subset_kyFanDualBall 2 1
          ((mem_partialIsometryOrderSet_iff).mpr ⟨U₂, V₂, hU2, hV2, hM2_eq⟩), ?_⟩
      simp [M₂, Matrix.trace, Fin.sum_univ_two]
    constructor
    · have hval : (C * M₁).trace.re = ‖b‖ := by
        have hmul : (C * M₁).trace = starRingEnd ℂ (p b) * b := by
          simp only [M₁, Matrix.trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_two, b,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Fin.isValue]
          ring
        rw [hmul, hp_star b, Complex.ofReal_re]
      exact hval ▸ (isGreatest_re_trace_tracelessKyFanDualBall C 1).2 ⟨M₁, hM1_mem, rfl⟩
    · have hval : (C * M₂).trace.re = ‖c‖ := by
        have hmul : (C * M₂).trace = starRingEnd ℂ (p c) * c := by
          simp only [M₂, Matrix.trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_two, c,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Fin.isValue]
          ring
        rw [hmul, hp_star c, Complex.ofReal_re]
      exact hval ▸ (isGreatest_re_trace_tracelessKyFanDualBall C 1).2 ⟨M₂, hM2_mem, rfl⟩
  have hC_disc2 : discrepancyNorm C 2 = kyFanNorm C 2 := by
    refine le_antisymm (discrepancyNorm_le_kyFanNorm C 2) ?_
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![0, starRingEnd ℂ (p c)], ![starRingEnd ℂ (p b), 0]]
    have hM_unit : M ∈ unitaryGroup (Fin 2) ℂ := by
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
      have h1 : p b * starRingEnd ℂ (p b) = 1 := by
        rw [mul_comm]; exact hp_unit b
      have h2 : p c * starRingEnd ℂ (p c) = 1 := by
        rw [mul_comm]; exact hp_unit c
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, Fin.sum_univ_two, h1, h2]
    have hM_mem : M ∈ tracelessKyFanDualBall 2 2 := by
      have hM_kf (r : ℕ) : kyFanNorm M r = kyFanNorm (1 : Matrix (Fin 2) (Fin 2) ℂ) r := by
        simpa using kyFanNorm_unitary_mul ⟨M, hM_unit⟩ (1 : Matrix (Fin 2) (Fin 2) ℂ) r
      refine (mem_tracelessKyFanDualBall_iff).mpr ⟨(mem_kyFanDualBall_iff).mpr ⟨?_, ?_⟩, ?_⟩
      · rw [hM_kf 1, kyFanNorm_eq_prefixSum_singularValuesVec, TauCeti.prefixSum_succ (by omega),
          TauCeti.prefixSum_zero, singularValuesVec_one]; simp
      · rw [hM_kf 2, kyFanNorm_eq_prefixSum_singularValuesVec, TauCeti.prefixSum_of_le le_rfl,
          singularValuesVec_one]; norm_num
      · simp [M, Matrix.trace, Fin.sum_univ_two]
    have hval : (C * M).trace.re = ‖b‖ + ‖c‖ := by
      have hmul : (C * M).trace = starRingEnd ℂ (p b) * b + starRingEnd ℂ (p c) * c := by
        simp only [M, Matrix.trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_two, b, c,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.isValue]
        ring
      rw [hmul, hp_star b, hp_star c, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
    have hsum_eq : max ‖b‖ ‖c‖ + min ‖b‖ ‖c‖ = ‖b‖ + ‖c‖ := max_add_min ‖b‖ ‖c‖
    rw [hC_kf2, hsum_eq, ← hval]
    exact (isGreatest_re_trace_tracelessKyFanDualBall C 2).2 ⟨M, hM_mem, rfl⟩
  have hC_eq : discrepancyValues C = singularValuesVec C := by
    rw [hC_sv]
    ext i; fin_cases i
    · simp [discrepancyValues_apply, hC_disc1, hC_kf1]
    · simp [discrepancyValues_apply, hC_disc2, hC_disc1, hC_kf2, hC_kf1]
      linarith [max_add_min ‖b‖ ‖c‖]
  have hB_disc : discrepancyValues B = discrepancyValues C := by
    have h1 := discrepancyValues_unitary_conj (star U) B
    simpa [C, Unitary.coe_star, star_eq_conjTranspose, conjTranspose_conjTranspose] using h1.symm
  have hB_sv : singularValuesVec B = singularValuesVec C := by
    dsimp only [C]
    rw [singularValuesVec_mul_unitary,
      show U.1ᴴ = ((star U : unitaryGroup (Fin 2) ℂ) : Matrix _ _ ℂ) by
        simp [Unitary.coe_star, star_eq_conjTranspose], singularValuesVec_unitary_mul]
  calc discrepancyValues A = discrepancyValues B := by
        dsimp only [B]; rw [discrepancyValues_sub_smul_one]
    _ = discrepancyValues C := hB_disc
    _ = singularValuesVec C := hC_eq
    _ = singularValuesVec B := hB_sv.symm

/-- **Equation (7.2) radical formula for real $2 \times 2$ matrices** (`discussion.tex`, line 22):
for any real $2 \times 2$ matrix $A \in M_2(\mathbb{R})$, the two discrepancy values of its
complexification are given by the closed-form square-root formula. -/
theorem discrepancyValues_real_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    discrepancyValues (A.map Complex.ofReal) 0 =
      Real.sqrt (((A 0 0 - A 1 1) ^ 2 / 2 + A 0 1 ^ 2 + A 1 0 ^ 2 +
        |A 0 1 - A 1 0| * Real.sqrt ((A 0 1 + A 1 0) ^ 2 + (A 0 0 - A 1 1) ^ 2)) / 2) ∧
    discrepancyValues (A.map Complex.ofReal) 1 =
      Real.sqrt (((A 0 0 - A 1 1) ^ 2 / 2 + A 0 1 ^ 2 + A 1 0 ^ 2 -
        |A 0 1 - A 1 0| * Real.sqrt ((A 0 1 + A 1 0) ^ 2 + (A 0 0 - A 1 1) ^ 2)) / 2) := by
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    A.map Complex.ofReal - ((A.map Complex.ofReal).trace / 2) • 1
  have hdisc : discrepancyValues (A.map Complex.ofReal) = singularValuesVec B :=
    discrepancyValues_fin_two (A.map Complex.ofReal)
  let d : ℝ := (A 0 0 - A 1 1) / 2
  let b : ℝ := A 0 1
  let c : ℝ := A 1 0
  let Br : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![d, b], ![c, -d]]
  have hB_eq : B = Br.map Complex.ofReal := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, Br, d, b, c, Matrix.trace, Fin.sum_univ_two] <;> ring
  let s₀ : ℝ := singularValuesVec B 0
  let s₁ : ℝ := singularValuesVec B 1
  have hs0_nonneg : 0 ≤ s₀ := singularValuesVec_nonneg B 0
  have hs1_nonneg : 0 ≤ s₁ := singularValuesVec_nonneg B 1
  have hs_anti : s₁ ≤ s₀ := antitone_singularValuesVec B (by decide : (0 : Fin 2) ≤ 1)
  obtain ⟨U, V, hSVD⟩ := exists_unitary_mul_diagonal_mul_unitary B
  have hU1 : U.1ᴴ * U.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have hV1 : V.1 * V.1ᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self V
  have hFrob : s₀ ^ 2 + s₁ ^ 2 = 2 * d ^ 2 + b ^ 2 + c ^ 2 := by
    have htr1 : (Bᴴ * B).trace.re = s₀ ^ 2 + s₁ ^ 2 := by
      have hm : Bᴴ * B = V.1ᴴ * diagonal (fun i : Fin 2 ↦
          ((singularValuesVec B i : ℂ) * (singularValuesVec B i : ℂ))) * V.1 := by
        conv_lhs => rw [hSVD]
        simp only [conjTranspose_mul, Matrix.mul_assoc, diagonal_conjTranspose,
          singularValuesVec_apply]
        rw [← Matrix.mul_assoc U.1ᴴ U.1, hU1, one_mul, ← Matrix.mul_assoc (diagonal _),
          diagonal_mul_diagonal]
        simp [Complex.conj_ofReal]
      rw [hm, trace_mul_cycle, hV1, one_mul, trace_diagonal, Complex.re_sum, Fin.sum_univ_two]
      simp [s₀, s₁, sq]
    have htr2 : (Bᴴ * B).trace.re = 2 * d ^ 2 + b ^ 2 + c ^ 2 := by
      rw [hB_eq]
      simp [Br, Matrix.trace, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two]
      ring
    linarith
  have hdet : s₀ * s₁ = |d ^ 2 + b * c| := by
    have hdet_U : ‖U.1.det‖ = 1 := by
      have h1 : (U.1ᴴ * U.1).det = 1 := by rw [hU1, det_one]
      rw [det_mul, det_conjTranspose, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq] at h1
      have hsq : ‖U.1.det‖ ^ 2 = 1 := by exact_mod_cast h1
      nlinarith [norm_nonneg U.1.det]
    have hdet_V : ‖V.1.det‖ = 1 := by
      have h1 : (V.1 * V.1ᴴ).det = 1 := by rw [hV1, det_one]
      rw [det_mul, det_conjTranspose, mul_comm, RCLike.star_def,
        ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq] at h1
      have hsq : ‖V.1.det‖ ^ 2 = 1 := by exact_mod_cast h1
      nlinarith [norm_nonneg V.1.det]
    have hdet1 : ‖B.det‖ = s₀ * s₁ := by
      conv_lhs => rw [hSVD]
      rw [det_mul, det_mul, norm_mul, norm_mul, hdet_U, hdet_V, one_mul, mul_one,
        Matrix.det_diagonal, Fin.prod_univ_two, norm_mul]
      simp only [← singularValuesVec_apply]
      change ‖(s₀ : ℂ)‖ * ‖(s₁ : ℂ)‖ = s₀ * s₁
      rw [Complex.norm_of_nonneg hs0_nonneg, Complex.norm_of_nonneg hs1_nonneg]
    have hdet2 : ‖B.det‖ = |d ^ 2 + b * c| := by
      rw [hB_eq, Matrix.det_fin_two]
      have hBr_det : (Br.map Complex.ofReal) 0 0 * (Br.map Complex.ofReal) 1 1 -
          (Br.map Complex.ofReal) 0 1 * (Br.map Complex.ofReal) 1 0 =
          ((-(d ^ 2 + b * c) : ℝ) : ℂ) := by
        simp [Br]; ring
      rw [hBr_det, Complex.ofReal_neg, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    linarith
  let P : ℝ := 2 * d ^ 2 + b ^ 2 + c ^ 2
  let Q : ℝ := |b - c| * Real.sqrt ((b + c) ^ 2 + (2 * d) ^ 2)
  have hQ_nonneg : 0 ≤ Q := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hQ_sq : Q ^ 2 = (s₀ ^ 2 - s₁ ^ 2) ^ 2 := by
    have hrad : 0 ≤ (b + c) ^ 2 + (2 * d) ^ 2 := by positivity
    have h1 : Q ^ 2 = (b - c) ^ 2 * ((b + c) ^ 2 + (2 * d) ^ 2) := by
      dsimp only [Q]; rw [mul_pow, sq_abs, Real.sq_sqrt hrad]
    have h2 : (s₀ ^ 2 - s₁ ^ 2) ^ 2 = P ^ 2 - 4 * (d ^ 2 + b * c) ^ 2 := by
      have h3 : (s₀ * s₁) ^ 2 = (d ^ 2 + b * c) ^ 2 := by rw [hdet, sq_abs]
      dsimp only [P]; nlinarith [hFrob, h3]
    rw [h1, h2]; dsimp only [P]; ring
  have hdiff_nonneg : 0 ≤ s₀ ^ 2 - s₁ ^ 2 := by nlinarith
  have hdiff : s₀ ^ 2 - s₁ ^ 2 = Q := by nlinarith
  have hP_eq : P = (A 0 0 - A 1 1) ^ 2 / 2 + A 0 1 ^ 2 + A 1 0 ^ 2 := by
    dsimp only [P, d, b, c]; ring
  have hQ_eq : Q = |A 0 1 - A 1 0| * Real.sqrt ((A 0 1 + A 1 0) ^ 2 + (A 0 0 - A 1 1) ^ 2) := by
    dsimp only [Q, d, b, c]; congr 2; ring
  have hs0_sq : s₀ ^ 2 = (P + Q) / 2 := by linarith [hFrob, hdiff]
  have hs1_sq : s₁ ^ 2 = (P - Q) / 2 := by linarith [hFrob, hdiff]
  rw [hdisc, ← hP_eq, ← hQ_eq]
  constructor
  · change s₀ = Real.sqrt ((P + Q) / 2)
    rw [← hs0_sq, Real.sqrt_sq hs0_nonneg]
  · change s₁ = Real.sqrt ((P - Q) / 2)
    rw [← hs1_sq, Real.sqrt_sq hs1_nonneg]

/-- **Complex counterexample to literal eq. (7.2)** (`discussion.tex`, line 22):
on the complex $2 \times 2$ matrix $A = \mathrm{diag}(i, -i)$, the discrepancy values are
$(1, 1)$, whereas the un-conjugated expression $\frac{1}{2}(A_{11} - A_{22})^2 + A_{12}^2 +
A_{21}^2$ in literal eq. (7.2) evaluates to $-2 < 0$. -/
theorem discrepancyValues_fin_two_complex_erratum_example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![Complex.I, -Complex.I]
    discrepancyValues A = ![1, 1] ∧
      ((A 0 0 - A 1 1) ^ 2 / 2 + A 0 1 ^ 2 + A 1 0 ^ 2) = (-2 : ℂ) := by
  intro A
  constructor
  · rw [discrepancyValues_fin_two]
    have htr : A.trace = 0 := by simp [A, Matrix.trace, Fin.sum_univ_two]
    rw [htr, zero_div, zero_smul, sub_zero]
    have hAU : A ∈ unitaryGroup (Fin 2) ℂ := by
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
        diagonal_mul_diagonal, ← diagonal_one]
      congr 1; ext i; fin_cases i <;> simp
    have h1 : singularValuesVec A = singularValuesVec (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simpa using singularValuesVec_unitary_mul ⟨A, hAU⟩ (1 : Matrix (Fin 2) (Fin 2) ℂ)
    rw [h1, singularValuesVec_one]
    ext i; fin_cases i <;> simp
  · simp only [A, diagonal_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    ring_nf
    simp [Complex.I_sq]
    norm_num

/-- **Unconditional proof of Conjecture 7.1 for $n \le 2$** (`discussion.tex`, lines 25--28):
for all $n \le 2$ and all $A, B \in M_n(\mathbb{C})$,
$\boldsymbol{\sigma}([A, B]) \prec_w 2 \boldsymbol{\delta}(A) \boldsymbol{\delta}(B)$. -/
theorem commutatorDiscrepancy_of_le_two {n : ℕ} (hn : n ≤ 2) (A B : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec ⁅A, B⁆)
      ((2 : ℝ) • (discrepancyValues A * discrepancyValues B)) := by
  rcases eq_or_ne n 2 with rfl | hn2
  · let A' : Matrix (Fin 2) (Fin 2) ℂ := A - (A.trace / 2) • 1
    let B' : Matrix (Fin 2) (Fin 2) ℂ := B - (B.trace / 2) • 1
    have hcomm : ⁅A, B⁆ = A' * B' + -(B' * A') := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Ring.lie_def, A', B', Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have h1 := isWeaklyMajorizedBy_singularValuesVec_add (A' * B') (-(B' * A'))
    have hneg : singularValuesVec (-(B' * A')) = singularValuesVec (B' * A') := by
      simpa using singularValuesVec_smul (-1 : ℂ) (B' * A')
    rw [← hcomm, hneg] at h1
    have h2 := isWeaklyMajorizedBy_singularValuesVec_mul A' B'
    have h3 := isWeaklyMajorizedBy_singularValuesVec_mul B' A'
    have hsum : TauCeti.IsWeaklyMajorizedBy
        (singularValuesVec (A' * B') + singularValuesVec (B' * A'))
        (singularValuesVec A' * singularValuesVec B' +
          singularValuesVec B' * singularValuesVec A') :=
      h2.add h3
    have hEq : singularValuesVec A' * singularValuesVec B' +
        singularValuesVec B' * singularValuesVec A' =
        (2 : ℝ) • (discrepancyValues A * discrepancyValues B) := by
      rw [← discrepancyValues_fin_two A, ← discrepancyValues_fin_two B,
        mul_comm (discrepancyValues B)]
      ext i; simp [two_mul]
    exact h1.trans (hEq ▸ hsum)
  · have hcomm0 : ⁅A, B⁆ = 0 := by
      rw [Ring.lie_def]
      ext i j
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Fin.elim0 i
      · have hn1 : n = 1 := by omega
        subst hn1
        have hi : i = 0 := Subsingleton.elim _ _
        have hj : j = 0 := Subsingleton.elim _ _
        subst hi; subst hj
        simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero,
          Matrix.zero_apply]
        ring
    rw [hcomm0, singularValuesVec_zero]
    have hanti_r : Antitone ((2 : ℝ) • (discrepancyValues A * discrepancyValues B)) :=
      fun _ _ hij ↦ mul_le_mul_of_nonneg_left
        (mul_le_mul (antitone_discrepancyValues A hij) (antitone_discrepancyValues B hij)
          (discrepancyValues_nonneg B _) (discrepancyValues_nonneg A _)) zero_le_two
    have hnonneg_r : 0 ≤ (2 : ℝ) • (discrepancyValues A * discrepancyValues B) :=
      fun i ↦ mul_nonneg zero_le_two
        (mul_nonneg (discrepancyValues_nonneg A i) (discrepancyValues_nonneg B i))
    refine
      { antitone_left := antitone_const
        antitone_right := hanti_r
        nonneg_left := fun _ ↦ le_rfl
        nonneg_right := hnonneg_r
        prefixSum_le := fun k ↦ ?_ }
    rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
    simp only [Pi.zero_apply, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun i _ ↦ hnonneg_r i

end DiscussionConjecture

end Papers.arxiv_2111_11855
