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

public import Papers.arxiv_2111_11855.HermitianClasses

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Unit-Discrepancy Sets $\Psi(n)$, Discrepancy-Rank, and $\Psi_k(n)$

Section 4.3 classes $\Psi(n)$, $r^\delta(A)$, and $\Psi_k(n)$ (`properties.tex`, lines 251--312)
of *Introducing discrepancy values of matrices with application to bounding norms of commutators*
(`arXiv:2111.11855v3`): Theorem 4.11, discrepancy-rank characterizations
at $r^\delta = 0, 1$, median-shift rank inequality, Definition 4.12 ($\Psi_k(n)$), and Lemma 4.13
($\mathcal{P}_k^0(n) \subseteq \Psi_k(n)$).

## Main declarations

* `unitDiscrepancySet`, `mem_unitDiscrepancySet_iff_exists_traceless_unitary_sub_smul`
  (Theorem 4.11), `unitDiscrepancySet_one_eq_empty`,
  `unitDiscrepancySet_nonempty_iff`, `re_trace_zero_unitary_not_mem_unitDiscrepancySet`
* `discrepancyValues_eq_zero_iff`, `discrepancyRank_eq_zero_iff`, `discrepancyRank_eq_one_iff`
* `rank_sub_smul_le_discrepancyRank`, `rank_sub_smul_lt_discrepancyRank_diag_one_zero_zero`
* `unitDiscrepancyRankSet` (Definition 4.12),
  `tracelessPartialIsometrySet_subset_unitDiscrepancyRankSet` (Lemma 4.13),
  `unitDiscrepancyRankSet_one_one_eq_empty`, `unitDiscrepancyRankSet_nonempty_of_le`,
  `diag_two_three_four_mem_unitDiscrepancyRankSet_diff`,
  `diag_one_three_four_not_mem_unitDiscrepancyRankSet`.
-/

public section
noncomputable section

open scoped Matrix BigOperators

namespace Papers.arxiv_2111_11855

open Matrix

section DiscrepancyClasses
variable {n k : ℕ}

private lemma kyFanNorm_eq_of_mem_partialIsometryOrderSet {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M ∈ partialIsometryOrderSet n k) (_ : k ≤ n) (m : ℕ) :
    kyFanNorm M m = (min m k : ℕ) := by
  obtain ⟨U, V, hU, hV, rfl⟩ := (mem_partialIsometryOrderSet_iff).mp hM
  let htoIso {W : Matrix (Fin n) (Fin k) ℂ} (hW : IsMatrixIsometry W) :
      EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
    { toLinearMap := toEuclideanLin W
      norm_map' := fun y ↦ by
        have h := Matrix.inner_toEuclideanLin_toEuclideanLin W (1 : Matrix (Fin n) (Fin n) ℂ) y
        rw [toLpLin_one, LinearMap.id_apply, Matrix.mul_one, (isMatrixIsometry_iff W).mp hW,
          toLpLin_one, LinearMap.id_apply] at h
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), h] }
  let fU := htoIso hU; let fV := htoIso hV
  have hcomp : toEuclideanLin (V * Uᴴ) =
      (fV.toLinearMap ∘ₗ toEuclideanLin (1 : Matrix (Fin k) (Fin k) ℂ)) ∘ₗ
        LinearMap.adjoint fU.toLinearMap := by
    ext y r
    simp only [LinearMap.comp_apply]
    rw [show fV.toLinearMap = toEuclideanLin V from rfl,
      show fU.toLinearMap = toEuclideanLin U from rfl,
      ← toEuclideanLin_conjTranspose_eq_adjoint U, toLpLin_one, LinearMap.id_apply]
    simp [toLpLin_apply, Matrix.mulVec_mulVec]
  rw [kyFanNorm_def, LinearMap.kyFanSum_def, hcomp,
    LinearMap.singularValues_comp_adjoint_linearIsometry,
    LinearMap.singularValues_linearIsometry_comp, ← LinearMap.kyFanSum_def, ← kyFanNorm_def,
    kyFanNorm_eq_prefixSum_singularValuesVec, singularValuesVec_one, Pi.one_def,
    TauCeti.prefixSum_eq_sum_range m (fun _ : ℕ ↦ (1 : ℝ)), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]

/-- The class $\Psi(n)$ of $n \times n$ complex matrices whose discrepancy values are all equal to
$1$ (`properties.tex`, line 251). -/
def unitDiscrepancySet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | ∀ i : Fin n, discrepancyValues A i = 1}

theorem unitDiscrepancySet_def (n : ℕ) :
    unitDiscrepancySet n = {A | ∀ i : Fin n, discrepancyValues A i = 1} := by rfl

@[simp, grind =] theorem mem_unitDiscrepancySet_iff {A : Matrix (Fin n) (Fin n) ℂ} :
    A ∈ unitDiscrepancySet n ↔ ∀ i : Fin n, discrepancyValues A i = 1 := Iff.rfl

/-- **Theorem 4.11** (`properties.tex`, lines 269--278):
$A \in \Psi(n)$ if and only if $A = M - \alpha I_n$ for a traceless unitary matrix
$M \in \mathbf{U}(n)$ (`M.trace = 0`) and $\alpha \in \mathbb{C}$. -/
theorem mem_unitDiscrepancySet_iff_exists_traceless_unitary_sub_smul
    {A : Matrix (Fin n) (Fin n) ℂ} :
    A ∈ unitDiscrepancySet n ↔
      ∃ (M : unitaryGroup (Fin n) ℂ) (α : ℂ),
        (M : Matrix (Fin n) (Fin n) ℂ).trace = 0 ∧
        A = (M : Matrix (Fin n) (Fin n) ℂ) - α • 1 := by
  constructor
  · intro hA
    rcases eq_or_ne n 0 with rfl | hn0
    · refine ⟨1, 0, by simp, Subsingleton.elim _ _⟩
    · obtain ⟨⟨α, hα⟩, _⟩ := isLeast_kyFanNorm_sub_smul (k := 1) A
      let B : Matrix (Fin n) (Fin n) ℂ := A - α • 1
      have hdisc_B : ∀ i : Fin n, discrepancyValues B i = 1 := by
        intro i; dsimp only [B]; rw [discrepancyValues_sub_smul_one]; exact hA i
      have hkf1 : kyFanNorm B 1 = 1 := by
        have hdn : discrepancyNorm A 1 = 1 := by
          have hps := prefixSum_discrepancyValues A (Nat.pos_of_ne_zero hn0)
          rw [TauCeti.prefixSum_succ (Nat.pos_of_ne_zero hn0), TauCeti.prefixSum_zero, zero_add,
            hA ⟨0, Nat.pos_of_ne_zero hn0⟩] at hps
          exact hps.symm
        exact hα.trans hdn
      have hsv_le_one (i : Fin n) : singularValuesVec B i ≤ 1 := by
        rw [singularValuesVec_apply]
        exact ((toEuclideanLin B).singularValues_antitone (Nat.zero_le (i : ℕ))).trans
          (by simpa [kyFanNorm_def, LinearMap.kyFanSum_def] using hkf1.le)
      have hsum_sv : ∑ i : Fin n, singularValuesVec B i ≥ n := by
        have h1 : kyFanNorm B n = ∑ i : Fin n, singularValuesVec B i := by
          rw [kyFanNorm_eq_prefixSum_singularValuesVec, TauCeti.prefixSum_of_le le_rfl]
        have h2 : discrepancyNorm B n = n := by
          rw [← prefixSum_discrepancyValues B le_rfl, TauCeti.prefixSum_of_le le_rfl]
          simp_rw [hdisc_B]; simp
        exact h1 ▸ h2 ▸ discrepancyNorm_le_kyFanNorm B n
      have hsv_eq_one (i : Fin n) : singularValuesVec B i = 1 := by
        refine le_antisymm (hsv_le_one i) ?_
        by_contra hlt; push Not at hlt
        have hlt_sum : ∑ j : Fin n, singularValuesVec B j < ∑ _j : Fin n, (1 : ℝ) :=
          Finset.sum_lt_sum (fun j _ ↦ hsv_le_one j) ⟨i, Finset.mem_univ i, hlt⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          at hlt_sum
        linarith
      have hdisc_eq_sv : discrepancyValues B = singularValuesVec B := by
        ext i; rw [hdisc_B i, hsv_eq_one i]
      obtain ⟨U, V, hSVD, hdiag⟩ := (discrepancyValues_eq_singularValuesVec_iff B).mp hdisc_eq_sv
      have hB_unit : B = U.1 * V.1ᴴ := by
        have hdiag1 : diagonal (fun i : Fin n ↦ (singularValuesVec B i : ℂ)) = 1 := by
          ext i j; simp only [diagonal_apply, Matrix.one_apply]
          split_ifs with hij
          · rw [hsv_eq_one]; simp
          · rfl
        rw [hSVD, hdiag1, mul_one]
      let M : unitaryGroup (Fin n) ℂ := U * star V
      have hM_eq : M.1 = B := by
        simp only [M, Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose, hB_unit]
      have htr : M.1.trace = 0 := by
        have hM_tr : M.1.trace = (V.1ᴴ * U.1).trace := by
          rw [hM_eq, hB_unit, trace_mul_comm]
        have hVU : (V.1ᴴ * U.1).trace = star ((U.1ᴴ * V.1).trace) := by
          rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
        have hUV_tr : (U.1ᴴ * V.1).trace = 0 :=
          Finset.sum_eq_zero fun i _ ↦ hdiag i (by rw [hsv_eq_one i]; exact one_ne_zero)
        rw [hM_tr, hVU, hUV_tr, star_zero]
      exact ⟨M, -α, htr, by rw [hM_eq]; simp [B, sub_eq_add_neg]⟩
  · rintro ⟨M, α, htr, rfl⟩ i
    have h := discrepancyValues_unitary_mul_conjTranspose_add_smul
      (U := M) (V := (1 : unitaryGroup (Fin n) ℂ)) (by simpa using htr) (-α)
    have heq : M.1 * (1 : unitaryGroup (Fin n) ℂ).1ᴴ + (-α) • 1 = M.1 - α • 1 := by
      simp [sub_eq_add_neg]
    rw [heq] at h
    exact congr_fun h i

/-- At $n = 1$, $\Psi(1) = \emptyset$. -/
theorem unitDiscrepancySet_one_eq_empty : unitDiscrepancySet 1 = ∅ := by
  ext A; simp only [Set.mem_empty_iff_false, iff_false]
  intro hA
  obtain ⟨M, _, htr, _⟩ := mem_unitDiscrepancySet_iff_exists_traceless_unitary_sub_smul.mp hA
  have h1 : ‖M.1 0 0‖ ^ 2 = 1 := by
    have hMM : M.1ᴴ * M.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self M
    have h := congrArg Complex.re (congr_fun (congr_fun hMM 0) 0)
    simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_one, Matrix.one_apply,
      ↓reduceIte, Complex.one_re, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h
    exact h
  have h0 : M.1 0 0 = 0 := by simpa [Matrix.trace, Fin.sum_univ_one] using htr
  rw [h0, norm_zero] at h1; norm_num at h1

/-- Sharp nonemptiness of $\Psi(n)$ (`properties.tex`, line 279): $\Psi(n)$ is nonempty if and only
if $n = 0$ or $2 \le n$. -/
theorem unitDiscrepancySet_nonempty_iff : (unitDiscrepancySet n).Nonempty ↔ n = 0 ∨ 2 ≤ n := by
  constructor
  · intro ⟨A, hA⟩
    by_contra h
    have hn1 : n = 1 := by omega
    subst hn1; exact Set.notMem_empty A (unitDiscrepancySet_one_eq_empty ▸ hA)
  · rintro (rfl | hn2)
    · exact ⟨0, fun i ↦ Fin.elim0 i⟩
    · let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
      let D : Matrix (Fin n) (Fin n) ℂ := diagonal fun i : Fin n ↦ ω ^ (i : ℕ)
      have hω_norm (j : ℕ) : ‖ω ^ j‖ = 1 := by
        have harg : 2 * (Real.pi : ℂ) * Complex.I / (n : ℂ) =
            ((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        dsimp only [ω]; rw [norm_pow, harg, Complex.norm_exp_ofReal_mul_I, one_pow]
      have hDU : D ∈ unitaryGroup (Fin n) ℂ := by
        rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
        dsimp only [D]; rw [diagonal_conjTranspose, diagonal_mul_diagonal]
        ext i j; simp only [diagonal_apply, Matrix.one_apply, Pi.star_apply, RCLike.star_def]
        split_ifs with hij
        · rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hω_norm, one_pow]; simp
        · rfl
      have htrD : D.trace = 0 := by
        dsimp only [D]; rw [trace_diagonal, Fin.sum_univ_eq_sum_range, geom_sum_eq]
        · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hωn : ω ^ n = 1 := by
            dsimp only [ω]; rw [← Complex.exp_nat_mul]
            rw [show (n : ℂ) * (2 * Real.pi * Complex.I / n) = 2 * Real.pi * Complex.I by
              field_simp [hn0], Complex.exp_two_pi_mul_I]
          simp [hωn]
        · intro hω1; dsimp only [ω] at hω1; obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hω1
          have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hm' : (1 : ℂ) = (m : ℂ) * (n : ℂ) := mul_right_cancel₀ h2pi <| by
            calc (1 : ℂ) * (2 * Real.pi * Complex.I)
                = (n : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) := by field_simp [hn0]
              _ = ((m : ℂ) * (n : ℂ)) * (2 * Real.pi * Complex.I) := by rw [hm]; ring
          have hint : (1 : ℤ) = m * (n : ℤ) := by exact_mod_cast hm'
          rcases Int.eq_one_or_neg_one_of_mul_eq_one' hint.symm with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      exact ⟨D, mem_unitDiscrepancySet_iff_exists_traceless_unitary_sub_smul.mpr
        ⟨⟨D, hDU⟩, 0, htrD, by simp⟩⟩

/-- Counterexample to the parenthetical `(real part of)` in Theorem 4.11 (`properties.tex`,
line 271): $M = i I_2 \in \mathbf{U}(2)$ satisfies $\mathrm{Re}\,\mathrm{tr}(M) = 0$, yet
$M \notin \Psi(2)$ because $\boldsymbol{\delta}(M) = 0$. -/
theorem re_trace_zero_unitary_not_mem_unitDiscrepancySet :
    let M : unitaryGroup (Fin 2) ℂ :=
      ⟨Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ), by
        rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one,
          RCLike.star_def, Complex.conj_I]
        simp [smul_smul]⟩
    (M : Matrix (Fin 2) (Fin 2) ℂ).trace.re = 0 ∧
      (M : Matrix (Fin 2) (Fin 2) ℂ) ∉ unitDiscrepancySet 2 := by
  intro M
  refine ⟨by simp [M, Matrix.trace], fun hM ↦ ?_⟩
  have h0 := hM 0
  have hd0 : discrepancyValues (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 = 0 := by
    rw [discrepancyValues_smul, discrepancyValues_one]; simp
  change discrepancyValues (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 = 1 at h0
  rw [hd0] at h0; norm_num at h0

/-- A square matrix has identically zero discrepancy values if and only if it is a scalar multiple
of the identity matrix. -/
theorem discrepancyValues_eq_zero_iff {A : Matrix (Fin n) (Fin n) ℂ} :
    discrepancyValues A = 0 ↔ ∃ α : ℂ, A = α • 1 := by
  constructor
  · intro h0
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨0, Subsingleton.elim _ _⟩
    · have hdn : discrepancyNorm A n = 0 := by
        rw [← prefixSum_discrepancyValues A le_rfl, TauCeti.prefixSum_of_le le_rfl, h0]; simp
      obtain ⟨⟨α, hα⟩, _⟩ := isLeast_kyFanNorm_sub_smul (k := n) A
      have hkf : kyFanNorm (A - α • 1) n = 0 := hα.trans hdn
      have hsum : ∑ i : Fin n, singularValuesVec (A - α • 1) i = 0 := by
        rwa [kyFanNorm_eq_prefixSum_singularValuesVec, TauCeti.prefixSum_of_le le_rfl] at hkf
      let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
      have hsv0 : singularValuesVec (A - α • 1) i₀ = 0 := by
        have h0le := Finset.single_le_sum (fun i _ ↦ singularValuesVec_nonneg (A - α • 1) i)
          (Finset.mem_univ i₀)
        linarith [singularValuesVec_nonneg (A - α • 1) i₀]
      obtain ⟨U, V, hSVD⟩ := exists_unitary_mul_diagonal_mul_unitary (A - α • 1)
      have hz_all (i : Fin n) : (toEuclideanLin (A - α • 1)).singularValues i = 0 := by
        have hle : (toEuclideanLin (A - α • 1)).singularValues i ≤
            singularValuesVec (A - α • 1) i₀ := by
          rw [singularValuesVec_apply]
          exact (toEuclideanLin (A - α • 1)).singularValues_antitone (Nat.zero_le (i : ℕ))
        linarith [(toEuclideanLin (A - α • 1)).singularValues_nonneg i]
      have hsub0 : A - α • 1 = 0 := by
        ext i j; rw [hSVD, Matrix.mul_apply]
        simp only [mul_diagonal, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [hz_all k]; simp
      exact ⟨α, sub_eq_zero.mp hsub0⟩
  · rintro ⟨α, rfl⟩; exact discrepancyValues_smul_one α

/-- Discrepancy-rank characterization at $r^\delta = 0$ (`properties.tex`, line 295):
$r^\delta(A) = 0 \iff \exists \alpha \in \mathbb{C},\; A = \alpha I_n$. -/
theorem discrepancyRank_eq_zero_iff {A : Matrix (Fin n) (Fin n) ℂ} :
    discrepancyRank A = 0 ↔ ∃ α : ℂ, A = α • 1 := by
  classical
  rw [← discrepancyValues_eq_zero_iff, discrepancyRank_eq_card, Fintype.card_eq_zero_iff,
    isEmpty_subtype]
  exact ⟨fun h ↦ funext fun i ↦ by simpa using h i, fun h i hi ↦ hi (congr_fun h i)⟩

/-- **The class $\Psi_k(n)$** (`properties.tex`, Def. 4.12, lines 297--299): $n \times n$ matrices
with discrepancy vector $\boldsymbol{\delta}(A) = \mathbf{1}_k$. -/
def unitDiscrepancyRankSet (n k : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | discrepancyValues A = indicatorVec n k}

theorem unitDiscrepancyRankSet_def (n k : ℕ) :
    unitDiscrepancyRankSet n k = {A | discrepancyValues A = indicatorVec n k} := by rfl

@[simp, grind =] theorem mem_unitDiscrepancyRankSet_iff {A : Matrix (Fin n) (Fin n) ℂ} :
    A ∈ unitDiscrepancyRankSet n k ↔ discrepancyValues A = indicatorVec n k := Iff.rfl

@[simp] theorem unitDiscrepancyRankSet_self (n : ℕ) :
    unitDiscrepancyRankSet n n = unitDiscrepancySet n := by
  ext A; simp only [mem_unitDiscrepancyRankSet_iff, mem_unitDiscrepancySet_iff, funext_iff,
    indicatorVec_apply]
  exact forall_congr' fun i ↦ by simp [i.isLt]

theorem unitDiscrepancyRankSet_one_one_eq_empty : unitDiscrepancyRankSet 1 1 = ∅ := by
  simpa using unitDiscrepancyRankSet_self 1 ▸ unitDiscrepancySet_one_eq_empty

/-- Characterization of $\Psi_k(n)$ via discrepancy rank $k$ and unit leading discrepancy
values ($k \le n$). -/
theorem mem_unitDiscrepancyRankSet_iff_discrepancyRank_and_eq_one {A : Matrix (Fin n) (Fin n) ℂ}
    (hk : k ≤ n) :
    A ∈ unitDiscrepancyRankSet n k ↔
      discrepancyRank A = k ∧ ∀ i : Fin n, (i : ℕ) < k → discrepancyValues A i = 1 := by
  classical
  constructor
  · intro hA
    rw [mem_unitDiscrepancyRankSet_iff] at hA
    refine ⟨?_, fun i hi ↦ by rw [hA, indicatorVec_apply]; simp [hi]⟩
    rw [discrepancyRank_eq_card, Fintype.card_subtype, hA]
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ indicatorVec n k i ≠ 0) =
        (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb hk) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, indicatorVec_apply,
        Finset.mem_map, Fin.castLEEmb_apply]
      constructor
      · intro hi; by_cases hik : (i : ℕ) < k
        · exact ⟨⟨i, hik⟩, rfl⟩
        · simp [hik] at hi
      · rintro ⟨r, rfl⟩; simp [r.isLt]
    rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · rintro ⟨hr, h1⟩
    ext i; rw [indicatorVec_apply]
    by_cases hik : (i : ℕ) < k
    · simp only [hik, ↓reduceIte]; exact h1 i hik
    · simp only [hik, ↓reduceIte]
      have hS_eq := filter_eq_lt_card_of_downward (P := fun j : Fin n ↦ discrepancyValues A j ≠ 0)
        fun a b hab hb ha0 ↦ hb (le_antisymm
          ((antitone_discrepancyValues A hab).trans_eq ha0) (discrepancyValues_nonneg A b))
      have hcard : (Finset.univ.filter fun j : Fin n ↦ discrepancyValues A j ≠ 0).card = k := by
        rwa [← Fintype.card_subtype, ← discrepancyRank_eq_card]
      by_contra hne
      have himem : i ∈ Finset.univ.filter (fun j : Fin n ↦ discrepancyValues A j ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hS_eq, hcard, Finset.mem_filter] at himem
      exact hik himem.2

/-- **Lemma 4.13** (`properties.tex`, lines 306--311): every traceless partial isometry of order
$k$ lies in $\Psi_k(n)$, i.e., $\mathcal{P}_k^0(n) \subseteq \Psi_k(n)$. -/
theorem tracelessPartialIsometrySet_subset_unitDiscrepancyRankSet (n k : ℕ) :
    tracelessPartialIsometrySet n k ⊆ unitDiscrepancyRankSet n k := by
  intro M hM
  rcases eq_or_ne k 0 with rfl | hk0
  · obtain ⟨hMp, _⟩ := (mem_tracelessPartialIsometrySet_iff).mp hM
    obtain ⟨U, V, _, _, rfl⟩ := (mem_partialIsometryOrderSet_iff).mp hMp
    rw [Subsingleton.elim U 0, Subsingleton.elim V 0, Matrix.zero_mul]
    ext i; simp [indicatorVec_apply]
  · have hne : (tracelessPartialIsometrySet n k).Nonempty := ⟨M, hM⟩
    have hkn : k ≤ n := (tracelessPartialIsometrySet_nonempty_iff.mp hne).resolve_left hk0 |>.2
    obtain ⟨hMp, htrM⟩ := (mem_tracelessPartialIsometrySet_iff).mp hM
    have hMh_tr : Mᴴ.trace = 0 := by rw [trace_conjTranspose, htrM, star_zero]
    have hMh_dual (m : ℕ) (hm : k ≤ m) : Mᴴ ∈ tracelessKyFanDualBall n m := by
      have hk1 : kyFanNorm Mᴴ 1 ≤ 1 := by
        rw [kyFanNorm_conjTranspose, kyFanNorm_eq_of_mem_partialIsometryOrderSet hMp hkn 1]
        exact_mod_cast min_le_left 1 k
      have hkm : kyFanNorm Mᴴ n ≤ (m : ℝ) := by
        rw [kyFanNorm_conjTranspose, kyFanNorm_eq_of_mem_partialIsometryOrderSet hMp hkn n,
          min_eq_right hkn]
        exact_mod_cast hm
      exact (mem_tracelessKyFanDualBall_iff).mpr ⟨(mem_kyFanDualBall_iff).mpr ⟨hk1, hkm⟩, hMh_tr⟩
    have htr_MMh : (M * Mᴴ).trace.re = (k : ℝ) := by
      obtain ⟨U, V, hU, hV, rfl⟩ := (mem_partialIsometryOrderSet_iff).mp hMp
      have hUU : Uᴴ * U = 1 := (isMatrixIsometry_iff U).mp hU
      have hVV : Vᴴ * V = 1 := (isMatrixIsometry_iff V).mp hV
      have hprod : (V * Uᴴ) * (V * Uᴴ)ᴴ = V * Vᴴ := by
        calc (V * Uᴴ) * (V * Uᴴ)ᴴ
            = V * ((Uᴴ * U) * Vᴴ) := by
              simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = V * Vᴴ := by rw [hUU, Matrix.one_mul]
      rw [hprod, trace_mul_comm, hVV, trace_one, Fintype.card_fin]; simp
    have hnorm_eq (m : ℕ) (hm : m ≤ n) : discrepancyNorm M m = (min m k : ℕ) := by
      refine le_antisymm ?_ ?_
      · exact (discrepancyNorm_le_kyFanNorm M m).trans_eq
          (kyFanNorm_eq_of_mem_partialIsometryOrderSet hMp hkn m)
      · by_cases hmk : m ≤ k
        · have hdn_k : discrepancyNorm M k = (k : ℝ) := by
            refine le_antisymm ?_ ?_
            · exact (discrepancyNorm_le_kyFanNorm M k).trans_eq
                (by rw [kyFanNorm_eq_of_mem_partialIsometryOrderSet hMp hkn k, min_self])
            · rw [← htr_MMh]
              exact (isGreatest_re_trace_tracelessKyFanDualBall M k).2 ⟨Mᴴ, hMh_dual k le_rfl, rfl⟩
          have hps_le : discrepancyNorm M m ≤ discrepancyNorm M k := monotone_discrepancyNorm M hmk
          have htail : discrepancyNorm M k - discrepancyNorm M m ≤ (k - m : ℕ) := by
            rw [← prefixSum_discrepancyValues M hkn, ← prefixSum_discrepancyValues M hm,
              prefixSum_eq_sum_fin_ite _ hkn, prefixSum_eq_sum_fin_ite _ hm,
              ← Finset.sum_sub_distrib]
            calc ∑ i : Fin n, ((if (i : ℕ) < k then discrepancyValues M i else 0) -
                    if (i : ℕ) < m then discrepancyValues M i else 0)
                ≤ ∑ i : Fin n, if m ≤ (i : ℕ) ∧ (i : ℕ) < k then (1 : ℝ) else 0 :=
                  Finset.sum_le_sum fun i _ ↦ by
                    by_cases hik : (i : ℕ) < k <;> by_cases him : (i : ℕ) < m
                    · simp only [hik, him, ↓reduceIte, sub_self]; split_ifs <;> norm_num
                    · have hle1 : discrepancyValues M i ≤ 1 := by
                        have hps1 : discrepancyValues M ⟨0, by omega⟩ = discrepancyNorm M 1 := by
                          rw [← prefixSum_discrepancyValues M (by omega : 1 ≤ n),
                            TauCeti.prefixSum_succ (by omega : 0 < n), TauCeti.prefixSum_zero,
                            zero_add]
                        have hd1 : discrepancyNorm M 1 ≤ 1 :=
                          (discrepancyNorm_le_kyFanNorm M 1).trans_eq
                            (by rw [kyFanNorm_eq_of_mem_partialIsometryOrderSet hMp hkn 1,
                                Nat.min_eq_left (Nat.pos_of_ne_zero hk0), Nat.cast_one])
                        exact (antitone_discrepancyValues M
                          (Fin.mk_le_mk.mpr (Nat.zero_le (i : ℕ)))).trans (hps1.symm ▸ hd1)
                      simp only [hik, ↓reduceIte, him, sub_zero, show m ≤ (i : ℕ) by omega,
                        and_self]
                      exact hle1
                    · omega
                    · simp only [hik, ↓reduceIte, him, sub_zero]; split_ifs <;> norm_num
              _ = ((Finset.univ.filter fun i : Fin n ↦ m ≤ (i : ℕ) ∧ (i : ℕ) < k).card : ℝ) := by
                  rw [Finset.sum_boole]
              _ ≤ (k - m : ℕ) := by
                  have hsub : Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ) ∧ (i : ℕ) < k) ⊆
                      (Finset.Ico m k).attach.image fun x ↦ ⟨x.1, by
                        have := Finset.mem_Ico.mp x.2; omega⟩ := by
                    intro i hi
                    obtain ⟨_, hm1, hk1⟩ := Finset.mem_filter.mp hi
                    exact Finset.mem_image.mpr ⟨⟨i, Finset.mem_Ico.mpr ⟨hm1, hk1⟩⟩,
                      Finset.mem_attach _ _, Fin.ext rfl⟩
                  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
                  simp only [Finset.card_attach, Nat.card_Ico] at hcard
                  exact_mod_cast hcard
          rw [min_eq_left hmk, hdn_k] at *
          have hkm : ((k : ℝ) - (m : ℝ)) = ((k - m : ℕ) : ℝ) := by rw [Nat.cast_sub hmk]
          linarith
        · have hkm : k ≤ m := le_of_not_ge hmk
          rw [min_eq_right hkm, ← htr_MMh]
          exact (isGreatest_re_trace_tracelessKyFanDualBall M m).2 ⟨Mᴴ, hMh_dual m hkm, rfl⟩
    change discrepancyValues M = indicatorVec n k
    ext i
    rw [discrepancyValues_apply, hnorm_eq ((i : ℕ) + 1) (by omega), hnorm_eq (i : ℕ) (by omega),
      indicatorVec_apply]
    by_cases hik : (i : ℕ) < k
    · have h1 : min ((i : ℕ) + 1) k = (i : ℕ) + 1 := Nat.min_eq_left hik
      have h2 : min (i : ℕ) k = i := Nat.min_eq_left hik.le
      rw [h1, h2]; simp [hik]
    · have h1 : min ((i : ℕ) + 1) k = k := Nat.min_eq_right (by omega)
      have h2 : min (i : ℕ) k = k := Nat.min_eq_right (not_lt.mp hik)
      rw [h1, h2]; simp [hik]

/-- Feasibility of $\Psi_k(n)$ whenever $k \le n$ and $(n, k) \ne (1, 1)$. -/
theorem unitDiscrepancyRankSet_nonempty_of_le (hk : k ≤ n) (hne : ¬ (n = 1 ∧ k = 1)) :
    (unitDiscrepancyRankSet n k).Nonempty := by
  have hpi : (tracelessPartialIsometrySet n k).Nonempty :=
    tracelessPartialIsometrySet_nonempty_iff.mpr (by
      rcases eq_or_ne k 0 with rfl | hk0
      · exact Or.inl rfl
      · exact Or.inr ⟨by omega, hk⟩)
  exact hpi.mono (tracelessPartialIsometrySet_subset_unitDiscrepancyRankSet n k)

/-- Discrepancy-rank characterization at $r^\delta = 1$ (`properties.tex`, line 295):
$r^\delta(A) = 1 \iff \exists \beta, \alpha \in \mathbb{C},\; u, v \in \mathbb{C}^n$ with
$\beta \ne 0$, $\|u\| = \|v\| = 1$, $\langle u, v \rangle = 0$, and
$A = \beta u v^* + \alpha I_n$. -/
theorem discrepancyRank_eq_one_iff {A : Matrix (Fin n) (Fin n) ℂ} :
    discrepancyRank A = 1 ↔
      ∃ (β α : ℂ) (u v : EuclideanSpace ℂ (Fin n)),
        β ≠ 0 ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℂ u v = 0 ∧
        A = β • (Matrix.of fun i j ↦ u.ofLp i * star (v.ofLp j)) + α • 1 := by
  classical
  constructor
  · intro hr1
    have hn2 : 2 ≤ n := by
      by_contra hn
      have hle : discrepancyRank A ≤ n := discrepancyRank_le A
      have hn1 : n = 1 := by omega
      subst hn1
      obtain ⟨α, hA⟩ : ∃ α : ℂ, A = α • 1 :=
        ⟨A 0 0, by ext i j; fin_cases i; fin_cases j; simp⟩
      have hr0 := discrepancyRank_eq_zero_iff.mpr ⟨α, hA⟩
      omega
    have hcard : Fintype.card {i : Fin n // discrepancyValues A i ≠ 0} = 1 :=
      (discrepancyRank_eq_card A).symm.trans hr1
    have hanti := antitone_discrepancyValues A
    have h0_ne : discrepancyValues A ⟨0, by omega⟩ ≠ 0 := by
      obtain ⟨⟨i₀, hi₀⟩⟩ := Fintype.card_pos_iff.mp (hcard ▸ Nat.one_pos)
      intro h0
      exact hi₀ (le_antisymm
        ((hanti (Fin.mk_le_mk.mpr (Nat.zero_le (i₀ : ℕ)))).trans_eq h0)
        (discrepancyValues_nonneg A _))
    have htail_zero (j : Fin n) (hj : 1 ≤ (j : ℕ)) : discrepancyValues A j = 0 := by
      by_contra hne
      have huniq : ({⟨0, by omega⟩, j} : Finset (Fin n)).card ≤ 1 := by
        have hsub : ∀ x ∈ ({⟨0, by omega⟩, j} : Finset (Fin n)), discrepancyValues A x ≠ 0 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        calc ({⟨0, by omega⟩, j} : Finset (Fin n)).card
            ≤ (Finset.univ.filter fun x : Fin n ↦ discrepancyValues A x ≠ 0).card :=
              Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub x hx⟩
          _ = 1 := by simpa [Fintype.card_subtype] using hcard
      have hne0 : (⟨0, by omega⟩ : Fin n) ≠ j := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [Finset.card_pair hne0] at huniq; omega
    obtain ⟨⟨α, hα⟩, _⟩ := isLeast_kyFanNorm_sub_smul (k := 2) A
    let B : Matrix (Fin n) (Fin n) ℂ := A - α • 1
    have hB_dn2 : discrepancyNorm A 2 = discrepancyValues A ⟨0, by omega⟩ := by
      rw [← prefixSum_discrepancyValues A hn2,
        TauCeti.prefixSum_succ (show 1 < n by omega),
        TauCeti.prefixSum_succ (show 0 < n by omega), TauCeti.prefixSum_zero, zero_add,
        htail_zero ⟨1, by omega⟩ le_rfl, add_zero]
    have hB_dn1 : discrepancyNorm A 1 = discrepancyValues A ⟨0, by omega⟩ := by
      rw [← prefixSum_discrepancyValues A (by omega : 1 ≤ n),
        TauCeti.prefixSum_succ (show 0 < n by omega), TauCeti.prefixSum_zero, zero_add]
    have hB_kf2 : kyFanNorm B 2 = discrepancyValues A ⟨0, by omega⟩ := hα.trans hB_dn2
    have hB_kf1_ge : discrepancyValues A ⟨0, by omega⟩ ≤ kyFanNorm B 1 :=
      hB_dn1 ▸ discrepancyNorm_le_kyFanNorm_sub_smul A α 1
    have hsv1_zero : (toEuclideanLin B).singularValues 1 = 0 := by
      have h2 := kyFanNorm_succ B 1
      have h1 : kyFanNorm B 1 ≤ kyFanNorm B 2 := monotone_kyFanNorm B (by omega)
      have hnn := (toEuclideanLin B).singularValues_nonneg 1
      linarith
    have hsv_tail (j : Fin n) (hj : 1 ≤ (j : ℕ)) : singularValuesVec B j = 0 := by
      rw [singularValuesVec_apply]
      exact le_antisymm (((toEuclideanLin B).singularValues_antitone hj).trans_eq hsv1_zero)
        ((toEuclideanLin B).singularValues_nonneg _)
    have hsv0_eq : singularValuesVec B ⟨0, by omega⟩ = discrepancyValues A ⟨0, by omega⟩ := by
      have h1 := kyFanNorm_succ B 0
      rw [kyFanNorm_zero_right, zero_add] at h1
      have hle : kyFanNorm B 1 ≤ kyFanNorm B 2 := monotone_kyFanNorm B (by omega)
      rw [singularValuesVec_apply]; change (toEuclideanLin B).singularValues 0 = _; linarith
    have hdiscB_eq_svB : discrepancyValues B = singularValuesVec B := by
      ext j
      by_cases hj : (j : ℕ) = 0
      · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [hj0]; dsimp only [B]; rw [discrepancyValues_sub_smul_one, hsv0_eq]
      · dsimp only [B]; rw [discrepancyValues_sub_smul_one, htail_zero j (by omega),
          hsv_tail j (by omega)]
    obtain ⟨U, V, hSVD, hdiag⟩ := (discrepancyValues_eq_singularValuesVec_iff B).mp hdiscB_eq_svB
    let u : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i ↦ U.1 i ⟨0, by omega⟩)
    let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i ↦ V.1 i ⟨0, by omega⟩)
    have hu : ‖u‖ = 1 := by
      have hUU : U.1ᴴ * U.1 = 1 := by
        simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U
      have hn : ‖u‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hre : (∑ x : Fin n, ‖U.1 x ⟨0, by omega⟩‖ ^ 2 : ℝ) =
            ((U.1ᴴ * U.1) ⟨0, by omega⟩ ⟨0, by omega⟩).re := by
          rw [Matrix.mul_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [conjTranspose_apply, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
            Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        simpa [u, hUU, Matrix.one_apply] using hre
      nlinarith [norm_nonneg u]
    have hv : ‖v‖ = 1 := by
      have hVV : V.1ᴴ * V.1 = 1 := by
        simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self V
      have hn : ‖v‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hre : (∑ x : Fin n, ‖V.1 x ⟨0, by omega⟩‖ ^ 2 : ℝ) =
            ((V.1ᴴ * V.1) ⟨0, by omega⟩ ⟨0, by omega⟩).re := by
          rw [Matrix.mul_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [conjTranspose_apply, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
            Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        simpa [v, hVV, Matrix.one_apply] using hre
      nlinarith [norm_nonneg v]
    have huv : inner ℂ u v = 0 := by
      have h00 := hdiag ⟨0, by omega⟩ (hsv0_eq ▸ h0_ne)
      simpa [u, v, PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, conjTranspose_apply,
        mul_comm] using h00
    have hB_rank1 : B = ((discrepancyValues A ⟨0, by omega⟩ : ℝ) : ℂ) •
        Matrix.of (fun i j ↦ u.ofLp i * star (v.ofLp j)) := by
      ext i j
      rw [hSVD, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.mul_apply,
        Finset.sum_eq_single ⟨0, by omega⟩]
      · simp only [u, v, mul_diagonal, conjTranspose_apply]
        rw [hsv0_eq]; ring
      · intro r _ hr
        have hr0 : 1 ≤ (r : ℕ) := by
          by_contra hr1; exact hr (Fin.ext (by dsimp; omega))
        have hzr : (toEuclideanLin B).singularValues r = 0 := by
          simpa [singularValuesVec_apply] using hsv_tail r hr0
        simp [mul_diagonal, hzr]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨(discrepancyValues A ⟨0, by omega⟩ : ℂ), α, u, v,
      Complex.ofReal_ne_zero.mpr h0_ne, hu, hv, huv, ?_⟩
    rw [← hB_rank1]; simp [B]
  · rintro ⟨β, α, u, v, hβ, hu, hv, huv, rfl⟩
    have hn1 : 1 ≤ n := by
      by_contra hn; have hn0 : n = 0 := by omega
      subst hn0
      have hu0 : u = 0 := Subsingleton.elim _ _
      rw [hu0, norm_zero] at hu; norm_num at hu
    let M₁ : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j ↦ u.ofLp i * star (v.ofLp j)
    let U₁ : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun i _ ↦ u.ofLp i
    let V₁ : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun i _ ↦ v.ofLp i
    have hU₁ : IsMatrixIsometry U₁ := by
      rw [isMatrixIsometry_iff]; ext i j; fin_cases i; fin_cases j
      change (U₁ᴴ * U₁) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
      rw [PiLp.norm_eq_of_L2] at hu
      have hu2 : ∑ x : Fin n, ‖u.ofLp x‖ ^ 2 = 1 := by
        have h := congrArg (· ^ 2) hu
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at h
      have h1 : (U₁ᴴ * U₁) 0 0 = ((∑ x : Fin n, ‖u.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
        simp only [U₁, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, RCLike.star_def,
          Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [h1, hu2]; simp
    have hV₁ : IsMatrixIsometry V₁ := by
      rw [isMatrixIsometry_iff]; ext i j; fin_cases i; fin_cases j
      change (V₁ᴴ * V₁) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
      rw [PiLp.norm_eq_of_L2] at hv
      have hv2 : ∑ x : Fin n, ‖v.ofLp x‖ ^ 2 = 1 := by
        have h := congrArg (· ^ 2) hv
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at h
      have h1 : (V₁ᴴ * V₁) 0 0 = ((∑ x : Fin n, ‖v.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
        simp only [V₁, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, RCLike.star_def,
          Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [h1, hv2]; simp
    have hM₁_eq : M₁ = U₁ * V₁ᴴ := by
      ext i j; simp [M₁, U₁, V₁, Matrix.mul_apply, conjTranspose_apply]
    have hM₁_tr : M₁.trace = 0 := by
      rw [hM₁_eq, trace_mul_comm]
      have htr : (V₁ᴴ * U₁).trace = inner ℂ v u := by
        simp [U₁, V₁, Matrix.trace, Matrix.mul_apply, conjTranspose_apply, PiLp.inner_apply,
          RCLike.inner_apply, mul_comm]
      rw [htr, ← inner_conj_symm, huv, map_zero]
    have hM₁_mem : M₁ ∈ tracelessPartialIsometrySet n 1 :=
      (mem_tracelessPartialIsometrySet_iff).mpr
        ⟨(mem_partialIsometryOrderSet_iff).mpr ⟨V₁, U₁, hV₁, hU₁, hM₁_eq⟩, hM₁_tr⟩
    have hM₁_psi : discrepancyValues M₁ = indicatorVec n 1 :=
      tracelessPartialIsometrySet_subset_unitDiscrepancyRankSet n 1 hM₁_mem
    have hdisc_eq : discrepancyValues (β • M₁ + α • 1) = ‖β‖ • indicatorVec n 1 := by
      rw [discrepancyValues_add_smul_one, discrepancyValues_smul, hM₁_psi]
    rw [discrepancyRank_eq_card, Fintype.card_subtype, hdisc_eq]
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ (‖β‖ • indicatorVec n 1) i ≠ 0) =
        {⟨0, hn1⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply, smul_eq_mul,
        indicatorVec_apply, Finset.mem_singleton]
      by_cases hi0 : (i : ℕ) = 0
      · simp [hi0, norm_ne_zero_iff.mpr hβ, Fin.ext_iff]
      · have hi1 : ¬ (i : ℕ) < 1 := by omega
        simp [hi1, Fin.ext_iff, hi0]
    rw [hfilt, Finset.card_singleton]

/-- Sharp discrepancy-rank inequality (`properties.tex`, line 294): for every minimizer
$\bar\alpha \in \mathbb{C}$ of $\|A - \alpha I_n\|_{(n)}$,
$\mathrm{rank}(A - \bar\alpha I_n) \le r^\delta(A)$. -/
theorem rank_sub_smul_le_discrepancyRank {A : Matrix (Fin n) (Fin n) ℂ} {α : ℂ}
    (hα : kyFanNorm (A - α • 1) n = discrepancyNorm A n) :
    (A - α • 1).rank ≤ discrepancyRank A := by
  classical
  let r : ℕ := discrepancyRank A
  have hr_le : r ≤ n := discrepancyRank_le A
  let S := Finset.univ.filter (fun i : Fin n ↦ discrepancyValues A i ≠ 0)
  have hS_card : S.card = r := by
    dsimp only [r, S]; rw [discrepancyRank_eq_card, Fintype.card_subtype]
  have hS_eq := filter_eq_lt_card_of_downward (P := fun i : Fin n ↦ discrepancyValues A i ≠ 0)
    fun i j hij hj hi0 ↦ hj (le_antisymm
      ((antitone_discrepancyValues A hij).trans_eq hi0) (discrepancyValues_nonneg A j))
  rw [hS_card] at hS_eq
  have htail_zero (i : Fin n) (hi : r ≤ (i : ℕ)) : discrepancyValues A i = 0 := by
    by_contra hne
    have himem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    dsimp only [S] at himem
    rw [hS_eq, Finset.mem_filter] at himem; omega
  have hdn_eq : discrepancyNorm A r = discrepancyNorm A n := by
    rw [← prefixSum_discrepancyValues A hr_le, ← prefixSum_discrepancyValues A le_rfl,
      prefixSum_eq_sum_fin_ite _ hr_le, prefixSum_eq_sum_fin_ite _ le_rfl]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hir : (i : ℕ) < r
    · simp only [hir, i.isLt, ↓reduceIte]
    · simp only [hir, i.isLt, ↓reduceIte, htail_zero i (not_lt.mp hir)]
  have hkf_eq : kyFanNorm (A - α • 1) r = kyFanNorm (A - α • 1) n :=
    le_antisymm (monotone_kyFanNorm (A - α • 1) hr_le)
      (hα ▸ hdn_eq ▸ discrepancyNorm_le_kyFanNorm_sub_smul A α r)
  have htail_sv :
      ∑ i : Fin n, (if r ≤ (i : ℕ) then singularValuesVec (A - α • 1) i else 0) = 0 := by
    have hdiff := congrArg (· - kyFanNorm (A - α • 1) r) hkf_eq
    rw [sub_self, kyFanNorm_eq_prefixSum_singularValuesVec,
      kyFanNorm_eq_prefixSum_singularValuesVec, prefixSum_eq_sum_fin_ite _ le_rfl,
      prefixSum_eq_sum_fin_ite _ hr_le, ← Finset.sum_sub_distrib] at hdiff
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hdiff.symm
    by_cases hir : (i : ℕ) < r
    · simp only [not_le.mpr hir, hir, i.isLt, ↓reduceIte, sub_self]
    · simp only [not_lt.mp hir, hir, i.isLt, ↓reduceIte, sub_zero]
  by_contra hgt; push Not at hgt
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin] at hgt
  have hpos : 0 < (toEuclideanLin (A - α • 1)).singularValues r := by
    by_contra hle
    have hz : (toEuclideanLin (A - α • 1)).singularValues r = 0 :=
      le_antisymm (not_lt.mp hle) ((toEuclideanLin (A - α • 1)).singularValues_nonneg r)
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range] at hz
    omega
  have hrn : r < n :=
    lt_of_lt_of_le hgt ((Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin)
  have hterm_le := Finset.single_le_sum
    (f := fun i : Fin n ↦ if r ≤ (i : ℕ) then singularValuesVec (A - α • 1) i else 0)
    (fun i _ ↦ by split_ifs <;> [exact singularValuesVec_nonneg _ _; exact le_rfl])
    (Finset.mem_univ (⟨r, hrn⟩ : Fin n))
  simp only [le_rfl, ↓reduceIte, singularValuesVec_apply] at hterm_le
  simp only [singularValuesVec_apply] at htail_sv
  linarith

/-- Counterexample showing strict inequality in `rank_sub_smul_le_discrepancyRank`
(`properties.tex`, line 294): for $A = \mathrm{diag}(1, 0, 0) \in M_3(\mathbb{C})$,
$\bar\alpha = 0$ is the unique minimizer of $\|A - \alpha I_3\|_{(3)}$, yet
$\mathrm{rank}(A - 0 \cdot I_3) = 1 < 2 = r^\delta(A)$. -/
theorem rank_sub_smul_lt_discrepancyRank_diag_one_zero_zero :
    let A : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, 0, 0]
    (kyFanNorm (A - (0 : ℂ) • 1) 3 = discrepancyNorm A 3 ∧
      ∀ α : ℂ, kyFanNorm (A - α • 1) 3 = discrepancyNorm A 3 → α = 0) ∧
      (A - (0 : ℂ) • 1).rank = 1 ∧ discrepancyRank A = 2 ∧
      (A - (0 : ℂ) • 1).rank < discrepancyRank A := by
  intro A
  have hdA : A = diagonal fun i : Fin 3 ↦ (![(1 : ℝ), 0, 0] i : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hanti : Antitone ![(1 : ℝ), 0, 0] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hdisc : discrepancyValues A = ![1 / 2, 1 / 2, 0] := by
    ext i; fin_cases i <;> (rw [hdA, discrepancyValues_diagonal_of_antitone hanti]; norm_num)
  have hdn3 : discrepancyNorm A 3 = 1 := by
    rw [← prefixSum_discrepancyValues A le_rfl, TauCeti.prefixSum_of_le le_rfl, hdisc,
      Fin.sum_univ_three]; norm_num
  have hkf_eval (α : ℂ) : kyFanNorm (A - α • 1) 3 = ‖1 - α‖ + ‖α‖ + ‖α‖ := by
    have hsub : A - α • 1 = diagonal ![1 - α, -α, -α] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    rw [hsub]
    obtain ⟨s, hscard, hsval⟩ :=
      (isGreatest_kyFanNorm_diagonal le_rfl (d := ![1 - α, -α, -α])).1
    rw [← hsval]; dsimp only; rw [Finset.eq_univ_of_card s (by simpa using hscard),
      Fin.sum_univ_three]; simp [norm_neg]
  have hkf0 : kyFanNorm (A - (0 : ℂ) • 1) 3 = discrepancyNorm A 3 := by
    rw [hkf_eval, hdn3]; simp
  have huniq (α : ℂ) (hα : kyFanNorm (A - α • 1) 3 = discrepancyNorm A 3) : α = 0 := by
    rw [hkf_eval, hdn3] at hα
    have htri : (1 : ℝ) ≤ ‖1 - α‖ + ‖α‖ := by simpa using norm_add_le (1 - α) α
    exact norm_eq_zero.mp (by linarith [norm_nonneg α])
  have hrank : (A - (0 : ℂ) • 1).rank = 1 := by
    classical
    rw [zero_smul, sub_zero, show A = diagonal ![1, 0, 0] from rfl, Matrix.rank_diagonal]
    have hcard : Fintype.card {i : Fin 3 // (![(1 : ℂ), 0, 0] i) ≠ 0} = 1 := by
      rw [Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ ![(1 : ℂ), 0, 0] i ≠ 0) = {0} := by
        ext i; fin_cases i <;> simp
      rw [hfilt]; decide
    exact hcard
  have hdrank : discrepancyRank A = 2 := by
    classical
    rw [discrepancyRank_eq_card, Fintype.card_subtype, hdisc]
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ ![(1 / 2 : ℝ), 1 / 2, 0] i ≠ 0) = {0, 1} := by
      ext i; fin_cases i <;> simp
    rw [hfilt]; decide
  exact ⟨⟨hkf0, huniq⟩, hrank, hdrank, by omega⟩

/-- Separation between $\Psi_2(3)$ and $\mathcal{P}_2^0(3)$ (`properties.tex`, line 304):
$\mathrm{diag}(2, 3, 4) \in \Psi_2(3) \setminus \mathcal{P}_2^0(3)$. -/
theorem diag_two_three_four_mem_unitDiscrepancyRankSet_diff :
    let A : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![2, 3, 4]
    A ∈ unitDiscrepancyRankSet 3 2 ∧ A ∉ tracelessPartialIsometrySet 3 2 := by
  intro A
  let P := permUnitary (Equiv.swap (0 : Fin 3) 2)
  have hs0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := Equiv.swap_apply_left 0 2
  have hs1 : Equiv.swap (0 : Fin 3) 2 1 = 1 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hs2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := Equiv.swap_apply_right 0 2
  have hconj : A = P.1 * diagonal (fun i : Fin 3 ↦ (![(4 : ℝ), 3, 2] i : ℂ)) * P.1ᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, P, permUnitary_apply, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three,
        hs0, hs1, hs2]
  have hanti : Antitone ![(4 : ℝ), 3, 2] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | (simp at hij ⊢; done) | (simp at hij ⊢; norm_num)
  have hmem : A ∈ unitDiscrepancyRankSet 3 2 := by
    rw [mem_unitDiscrepancyRankSet_iff, hconj, discrepancyValues_unitary_conj]
    ext i; fin_cases i <;>
      (rw [discrepancyValues_diagonal_of_antitone hanti, indicatorVec_apply]; norm_num)
  have hnot : A ∉ tracelessPartialIsometrySet 3 2 := fun h ↦ by
    have htr := ((mem_tracelessPartialIsometrySet_iff).mp h).2
    have htr_val : A.trace = 9 := by simp [A, Matrix.trace, Fin.sum_univ_three]; norm_num
    rw [htr_val] at htr; norm_num at htr
  exact ⟨hmem, hnot⟩

/-- Counterexample to the typo `diag(1, 3, 4)` in line 304 of `properties.tex`:
$\boldsymbol{\delta}(\mathrm{diag}(1, 3, 4)) = (3/2, 3/2, 0) \notin \Psi_2(3)$. -/
theorem diag_one_three_four_not_mem_unitDiscrepancyRankSet :
    let A : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, 3, 4]
    discrepancyValues A = ![3 / 2, 3 / 2, 0] ∧ A ∉ unitDiscrepancyRankSet 3 2 := by
  intro A
  let P := permUnitary (Equiv.swap (0 : Fin 3) 2)
  have hs0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := Equiv.swap_apply_left 0 2
  have hs1 : Equiv.swap (0 : Fin 3) 2 1 = 1 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hs2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := Equiv.swap_apply_right 0 2
  have hconj : A = P.1 * diagonal (fun i : Fin 3 ↦ (![(4 : ℝ), 3, 1] i : ℂ)) * P.1ᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, P, permUnitary_apply, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three,
        hs0, hs1, hs2]
  have hanti : Antitone ![(4 : ℝ), 3, 1] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | (simp at hij ⊢; done) | (simp at hij ⊢; norm_num)
  have hdisc : discrepancyValues A = ![3 / 2, 3 / 2, 0] := by
    rw [hconj, discrepancyValues_unitary_conj]
    ext i; fin_cases i <;> (rw [discrepancyValues_diagonal_of_antitone hanti]; norm_num)
  refine ⟨hdisc, fun hmem ↦ ?_⟩
  rw [mem_unitDiscrepancyRankSet_iff, hdisc] at hmem
  have h0 := congr_fun hmem 0; simp [indicatorVec_apply] at h0; norm_num at h0

end DiscrepancyClasses

end Papers.arxiv_2111_11855
