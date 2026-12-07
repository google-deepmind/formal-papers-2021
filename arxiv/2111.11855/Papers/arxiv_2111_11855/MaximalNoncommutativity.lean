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

public import Papers.arxiv_2111_11855.HermitianCommutator
public import TauCeti.Analysis.InnerProductSpace.FanDominance
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic

import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Fan's Dominance, Unitary Orbit Diameter, and Maximally Non-Commutative Hermitian Matrices

First half of Section 5.2 (`application.tex`, lines 307--461) of
*Introducing discrepancy values of matrices with application to bounding norms of commutators*
by Pourya Habib Zadeh and Suvrit Sra (`arXiv:2111.11855v3`):

* Fan's dominance theorem (`application.tex`, lines 310--312) for unitarily invariant seminorms
  and norms: `forall_unitarilyInvariantSeminorm_le_iff_isWeaklyMajorizedBy` and
  `forall_unitarilyInvariantNorm_le_iff_isWeaklyMajorizedBy`.
* Unitary orbit diameter $d_k(A)$ (`application.tex`, lines 313--327): `unitaryOrbitDiameter`,
  `unitaryOrbitDiameter_le_two_mul_discrepancyNorm`, `unitaryOrbitDiameter_of_isHermitian`, and
  exact attainment at $Q J_n Q^*$.
* Palindromic permutation sorting `pairPerm` (`decSort_eq_of_pairPerm`) and eq. (5.13)
  (`\label{wineq1}`, `application.tex`, lines 329--333).
* Paired block matrix algebra (`pairedBlock`, `lie_pairedBlock_left_diagonal`,
  `lie_pairedBlock_of_symm`), singular values of $R_n(\pi/4)\,\mathrm{diag}(d)\,R_n(\pi/4)^*$,
  Theorem `\label{thm1}` / `\label{opt11}` (`isMaxOn_pairedRotation_commutator`), and a
  non-diagonal $2 \times 2$ witness.
-/

public section
noncomputable section

open scoped Matrix BigOperators

namespace Papers.arxiv_2111_11855

open Matrix

/-! ### 1. Shared Diagonal, Spectral, and Palindromic Sorting Helpers -/

section Helpers
variable {n : ℕ}

private lemma exists_unitary_conj_diagonal_eigVal {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : ∃ Q : unitaryGroup (Fin n) ℂ,
      A = Q.1 * diagonal (fun i : Fin n ↦ (eigVal hA i : ℂ)) * Q.1ᴴ := by
  let π : Fin n ≃ Fin n :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm.trans
      (finCongr (Fintype.card_fin n))
  let P := permUnitary π.symm
  have hconj : P.1 * diagonal (fun i : Fin n ↦ (eigVal hA i : ℂ)) * P.1ᴴ =
      diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    ext i j
    change ∑ r : Fin n, (P.1 * diagonal fun s : Fin n ↦ (eigVal hA s : ℂ)) i r * (P.1ᴴ) r j = _
    rw [Finset.sum_eq_single (π i)]
    · simp only [P, permUnitary_apply, mul_diagonal, conjTranspose_apply, Equiv.symm_apply_apply,
        ↓reduceIte, one_mul, diagonal_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      by_cases hij : i = j
      · subst hij; simp [eigVal_apply, Matrix.IsHermitian.eigenvalues, π]
      · simp [hij, Ne.symm hij]
    · intro r _ hr; have : i ≠ π.symm r := fun h ↦ hr (by rw [h, Equiv.apply_symm_apply])
      simp [P, permUnitary_apply, mul_diagonal, this]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hspec := hA.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hspec
  refine ⟨hA.eigenvectorUnitary * P, ?_⟩
  conv_lhs => rw [hspec]
  simp only [Submonoid.coe_mul, star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc]
  rw [← hconj]; simp only [Matrix.mul_assoc]

/-- Singular values vector of any complex diagonal matrix equals the decreasing sort of entry
moduli. -/
theorem singularValuesVec_diagonal (d : Fin n → ℂ) :
    singularValuesVec (diagonal d) = TauCeti.decSort (fun i ↦ ‖d i‖) := by
  let a : Fin n → ℝ := fun i ↦ ‖d i‖
  let σ : Equiv.Perm (Fin n) := Tuple.sortDesc a
  let d' : Fin n → ℝ := fun i ↦ a (σ i)
  have hd'_anti : Antitone d' := Tuple.antitone_sortDesc a
  have hd'_nonneg : ∀ i, 0 ≤ d' i := fun i ↦ norm_nonneg _
  let P := permUnitary σ
  let Φ : Matrix (Fin n) (Fin n) ℂ :=
    diagonal fun j ↦ if d (σ j) = 0 then 1 else d (σ j) / (‖d (σ j)‖ : ℂ)
  have hΦ : Φ ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext i j
    simp only [Φ, diagonal_conjTranspose, diagonal_mul_diagonal, Matrix.one_apply, diagonal_apply,
      Pi.star_apply, RCLike.star_def]
    by_cases h1 : i = j
    · subst h1; simp only [↓reduceIte]
      by_cases h2 : d (σ i) = 0
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        have hn : (‖d (σ i)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h2)
        rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm,
          ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, sq]
        push_cast; field_simp [hn]
    · simp [h1]
  let Q : unitaryGroup (Fin n) ℂ := ⟨Φ, hΦ⟩ * star P
  have hSVD : diagonal d = P.1 * diagonal (fun j ↦ (d' j : ℂ)) * Q.1 := by
    ext i j
    have hmul1 : (P.1 * diagonal fun j ↦ (d' j : ℂ)) i (σ.symm i) = (‖d i‖ : ℂ) := by
      simp [P, permUnitary_apply, mul_diagonal, d', a]
    have hmul2 (r : Fin n) (hr : r ≠ σ.symm i) :
        (P.1 * diagonal fun j ↦ (d' j : ℂ)) i r = 0 := by
      have hne : i ≠ σ r := fun h ↦ hr (by rw [h, Equiv.symm_apply_apply])
      simp [P, permUnitary_apply, mul_diagonal, hne]
    have hmul3 (r : Fin n) : Q.1 r j =
        if j = σ r then (if d (σ r) = 0 then 1 else d (σ r) / (‖d (σ r)‖ : ℂ)) else 0 := by
      simp only [Q, Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose, Φ, P,
        permUnitary_apply, diagonal_mul, conjTranspose_apply]
      split_ifs <;> simp
    change diagonal d i j = ∑ r : Fin n, (P.1 * diagonal fun j ↦ (d' j : ℂ)) i r * Q.1 r j
    rw [Finset.sum_eq_single (σ.symm i) (fun r _ hr ↦ by rw [hmul2 r hr, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [hmul1, hmul3, Equiv.apply_symm_apply, diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      by_cases hd0 : d i = 0
      · simp [hd0]
      · simp only [hd0, ↓reduceIte]
        exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd0))).symm
    · simp [hij, Ne.symm hij]
  ext i
  rw [singularValuesVec_apply,
    singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary (diagonal d) d'
      hd'_nonneg hd'_anti P Q hSVD i, TauCeti.decSort_eq_comp_sortDesc]
  rfl

private def pairPermNat (n k : ℕ) : ℕ :=
  if n % 2 = 1 ∧ k = n - 1 then n / 2
  else if k % 2 = 0 then k / 2
  else n - 1 - k / 2

private def pairPermInvNat (n j : ℕ) : ℕ :=
  if j < n / 2 then 2 * j
  else if n - 1 - j < n / 2 then 2 * (n - 1 - j) + 1
  else n - 1

private lemma pairPermNat_lt {n k : ℕ} (hk : k < n) : pairPermNat n k < n := by
  dsimp only [pairPermNat]; split_ifs <;> omega

private lemma pairPermInvNat_lt {n j : ℕ} (hj : j < n) : pairPermInvNat n j < n := by
  dsimp only [pairPermInvNat]; split_ifs <;> omega

private lemma pairPermInvNat_pairPermNat {n k : ℕ} (hk : k < n) :
    pairPermInvNat n (pairPermNat n k) = k := by
  dsimp only [pairPermNat, pairPermInvNat]; split_ifs <;> omega

private lemma pairPermNat_pairPermInvNat {n j : ℕ} (hj : j < n) :
    pairPermNat n (pairPermInvNat n j) = j := by
  dsimp only [pairPermNat, pairPermInvNat]; split_ifs <;> omega

/-- Explicit pairing permutation mapping `2r ↦ r`, `2r + 1 ↦ n - 1 - r`, and (for odd `n`)
`n - 1 ↦ n / 2`. -/
def pairPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨pairPermNat n i, pairPermNat_lt i.isLt⟩
  invFun j := ⟨pairPermInvNat n j, pairPermInvNat_lt j.isLt⟩
  left_inv i := Fin.ext (pairPermInvNat_pairPermNat i.isLt)
  right_inv j := Fin.ext (pairPermNat_pairPermInvNat j.isLt)

@[simp] theorem pairPerm_even {r : Fin (n / 2)} :
    pairPerm n ⟨2 * (r : ℕ), by have := r.isLt; omega⟩ = ⟨r, by have := r.isLt; omega⟩ := by
  have hr := r.isLt
  ext; change pairPermNat n (2 * (r : ℕ)) = r; dsimp only [pairPermNat]; split_ifs <;> omega

@[simp] theorem pairPerm_odd {r : Fin (n / 2)} :
    pairPerm n ⟨2 * (r : ℕ) + 1, by have := r.isLt; omega⟩ =
      ⟨n - 1 - r, by have := r.isLt; omega⟩ := by
  have hr := r.isLt
  ext; change pairPermNat n (2 * (r : ℕ) + 1) = n - 1 - r
  dsimp only [pairPermNat]; split_ifs <;> omega

@[simp] theorem pairPerm_last (hodd : n % 2 = 1) :
    pairPerm n ⟨n - 1, by omega⟩ = ⟨n / 2, by omega⟩ := by
  ext; change pairPermNat n (n - 1) = n / 2; dsimp only [pairPermNat]; split_ifs <;> omega

/-- Identify `TauCeti.decSort φ` by matching `φ ∘ pairPerm n` with an antitone vector `y`. -/
theorem decSort_eq_of_pairPerm {φ y : Fin n → ℝ} (hy : Antitone y)
    (hmatch : ∀ i : Fin n, φ (pairPerm n i) = y i) :
    TauCeti.decSort φ = y := by
  rw [← TauCeti.decSort_comp_perm φ (pairPerm n), show φ ∘ pairPerm n = y from funext hmatch,
    TauCeti.decSort_eq_self_of_antitone hy]

/-- Evaluation of `|μ (pairPerm n i) - μ (pairPerm n i).rev|` for antitone `μ : Fin n → ℝ`. -/
theorem abs_sub_rev_pairPerm_of_antitone {μ : Fin n → ℝ} (hμ : Antitone μ) (i : Fin n) :
    |μ (pairPerm n i) - μ (pairPerm n i).rev| =
      2 * discrepancyValues (diagonal fun j : Fin n ↦ (μ j : ℂ)) i := by
  rw [discrepancyValues_diagonal_of_antitone hμ i]
  by_cases hlast : n % 2 = 1 ∧ (i : ℕ) = n - 1
  · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext hlast.2
    have hrev : (⟨n / 2, by omega⟩ : Fin n).rev = ⟨n / 2, by omega⟩ := by
      ext; simp [Fin.rev]; omega
    conv_lhs => rw [hi_eq, pairPerm_last hlast.1, hrev, sub_self, abs_zero]
    simp only [hlast.2]
    have hnot : ¬ (n - 1) / 2 < n / 2 := by omega
    simp [hnot]
  · have hhalf : (i : ℕ) / 2 < n / 2 := by omega
    simp only [hhalf, ↓reduceIte]
    let r : Fin (n / 2) := ⟨(i : ℕ) / 2, hhalf⟩
    have hge : μ ⟨n - 1 - (i : ℕ) / 2, by omega⟩ ≤ μ ⟨(i : ℕ) / 2, by omega⟩ :=
      hμ (Fin.mk_le_mk.mpr (by omega))
    by_cases hpar : (i : ℕ) % 2 = 0
    · have hi_eq : i = ⟨2 * (r : ℕ), by have := r.isLt; omega⟩ :=
        Fin.ext (by dsimp [r]; omega)
      have hrev : (⟨(r : ℕ), by have := r.isLt; omega⟩ : Fin n).rev =
          ⟨n - 1 - (i : ℕ) / 2, by omega⟩ := by ext; simp [Fin.rev, r]; omega
      conv_lhs =>
        rw [hi_eq, pairPerm_even, hrev,
          show (⟨(r : ℕ), by have := r.isLt; omega⟩ : Fin n) = ⟨(i : ℕ) / 2, by omega⟩ by
            ext; rfl, abs_of_nonneg (sub_nonneg.mpr hge)]
      ring
    · have hi_eq : i = ⟨2 * (r : ℕ) + 1, by have := r.isLt; omega⟩ :=
        Fin.ext (by dsimp [r]; omega)
      have hrev : (⟨n - 1 - (r : ℕ), by have := r.isLt; omega⟩ : Fin n).rev =
          ⟨(i : ℕ) / 2, by omega⟩ := by ext; simp [Fin.rev, r]; omega
      conv_lhs =>
        rw [hi_eq, pairPerm_odd, hrev,
          show (⟨n - 1 - (r : ℕ), by have := r.isLt; omega⟩ : Fin n) =
            ⟨n - 1 - (i : ℕ) / 2, by omega⟩ by ext; rfl,
          ← abs_neg, neg_sub, abs_of_nonneg (sub_nonneg.mpr hge)]
      ring

/-- Evaluation of `|eigVal hA (pairPerm n i) - eigVal hA (pairPerm n i).rev|` for Hermitian `A`. -/
theorem abs_eigVal_sub_rev_pairPerm {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (i : Fin n) :
    |eigVal hA (pairPerm n i) - eigVal hA (pairPerm n i).rev| = 2 * discrepancyValues A i := by
  obtain ⟨Q, hQ⟩ := exists_unitary_conj_diagonal_eigVal hA
  have h1 := abs_sub_rev_pairPerm_of_antitone (antitone_eigVal hA) i
  have hdisc : discrepancyValues (diagonal fun j : Fin n ↦ (eigVal hA j : ℂ)) =
      discrepancyValues A := by
    conv_rhs => rw [hQ]
    exact (discrepancyValues_unitary_conj Q _).symm
  rwa [hdisc] at h1

/-- Decreasing rearrangement of `|eigVal hA i - eigVal hA i.rev|` equals
`2 • discrepancyValues A`. -/
theorem decSort_abs_eigVal_sub_rev_eq {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    TauCeti.decSort (fun i : Fin n ↦ |eigVal hA i - eigVal hA i.rev|) =
      (2 : ℝ) • discrepancyValues A :=
  decSort_eq_of_pairPerm (fun _ _ hij ↦ mul_le_mul_of_nonneg_left
      (antitone_discrepancyValues A hij) zero_le_two) (abs_eigVal_sub_rev_pairPerm hA)

/-- Decreasing rearrangement of `|λ_i(A) - λ_{n-1-i}(A)| * |λ_i(B) - λ_{n-1-i}(B)| / 2` equals
`2 • (discrepancyValues A * discrepancyValues B)`. -/
theorem decSort_prod_abs_eigVal_sub_rev_eq {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    TauCeti.decSort (fun i : Fin n ↦
        |eigVal hA i - eigVal hA i.rev| * |eigVal hB i - eigVal hB i.rev| / 2) =
      (2 : ℝ) • (discrepancyValues A * discrepancyValues B) :=
  decSort_eq_of_pairPerm (fun _ _ hij ↦ mul_le_mul_of_nonneg_left
      (mul_le_mul (antitone_discrepancyValues A hij) (antitone_discrepancyValues B hij)
        (discrepancyValues_nonneg B _) (discrepancyValues_nonneg A _)) zero_le_two) fun i ↦ by
    rw [abs_eigVal_sub_rev_pairPerm hA i, abs_eigVal_sub_rev_pairPerm hB i]
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring

end Helpers

/-! ### 2. Fan's Dominance Theorem (`application.tex`, lines 310--312) -/

section FansDominance
variable {m n : ℕ}

/-- **Fan's dominance theorem** (`application.tex`, lines 310--312), unitarily invariant seminorm
form: $\vertiii{A} \le \vertiii{B}$ for every unitarily invariant seminorm on
$M_{m,n}(\mathbb{C})$ if and only if $\boldsymbol{\sigma}(A) \prec_w \boldsymbol{\sigma}(B)$. -/
theorem forall_unitarilyInvariantSeminorm_le_iff_isWeaklyMajorizedBy
    (A B : Matrix (Fin m) (Fin n) ℂ) :
    (∀ N : TauCeti.UnitarilyInvariantSeminorm ℂ
        (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin m)),
      N (toEuclideanLin A) ≤ N (toEuclideanLin B)) ↔
      TauCeti.IsWeaklyMajorizedBy (singularValuesVec A) (singularValuesVec B) := by
  constructor
  · intro hN
    refine ⟨antitone_singularValuesVec A, antitone_singularValuesVec B,
      singularValuesVec_nonneg A, singularValuesVec_nonneg B, fun k ↦ ?_⟩
    rw [← kyFanNorm_eq_prefixSum_singularValuesVec, ← kyFanNorm_eq_prefixSum_singularValuesVec,
      kyFanNorm_def, kyFanNorm_def]
    simpa [TauCeti.UnitarilyInvariantSeminorm.kyFan_apply] using
      hN (TauCeti.UnitarilyInvariantSeminorm.kyFan ℂ _ _ k)
  · intro hmaj N
    refine N.map_le_of_kyFanSum_le fun k ↦ ?_
    rw [← kyFanNorm_def, ← kyFanNorm_def, kyFanNorm_eq_prefixSum_singularValuesVec,
      kyFanNorm_eq_prefixSum_singularValuesVec]
    exact hmaj.prefixSum_le k

/-- **Fan's dominance theorem** (`application.tex`, lines 310--312), unitarily invariant norm
form: $\vertiii{A} \le \vertiii{B}$ for every positive-definite unitarily invariant norm on
$M_{m,n}(\mathbb{C})$ if and only if $\boldsymbol{\sigma}(A) \prec_w \boldsymbol{\sigma}(B)$. -/
theorem forall_unitarilyInvariantNorm_le_iff_isWeaklyMajorizedBy
    (A B : Matrix (Fin m) (Fin n) ℂ) :
    (∀ N : TauCeti.UnitarilyInvariantSeminorm ℂ
        (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin m)),
      (∀ T ≠ 0, N T ≠ 0) → N (toEuclideanLin A) ≤ N (toEuclideanLin B)) ↔
      TauCeti.IsWeaklyMajorizedBy (singularValuesVec A) (singularValuesVec B) := by
  constructor
  · intro hN
    refine ⟨antitone_singularValuesVec A, antitone_singularValuesVec B,
      singularValuesVec_nonneg A, singularValuesVec_nonneg B, fun k ↦ ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [← kyFanNorm_eq_prefixSum_singularValuesVec, ← kyFanNorm_eq_prefixSum_singularValuesVec,
        kyFanNorm_def, kyFanNorm_def]
      have hle := hN (TauCeti.UnitarilyInvariantSeminorm.kyFan ℂ _ _ k) fun T hT hzero ↦ ?_
      · simpa [TauCeti.UnitarilyInvariantSeminorm.kyFan_apply] using hle
      · have hclm : LinearMap.toContinuousLinearMap T ≠ 0 :=
          fun h ↦ hT (LinearMap.ext fun x ↦ DFunLike.congr_fun h x)
        have hpos : 0 < T.singularValues 0 := by
          rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
          exact norm_pos_iff.mpr hclm
        have hle' : T.singularValues 0 ≤
            TauCeti.UnitarilyInvariantSeminorm.kyFan ℂ _ _ k T := by
          rw [TauCeti.UnitarilyInvariantSeminorm.kyFan_apply,
            show T.singularValues 0 = T.kyFanSum 1 by simp [LinearMap.kyFanSum_succ]]
          exact T.kyFanSum_mono hk
        linarith
  · intro hmaj N _
    exact (forall_unitarilyInvariantSeminorm_le_iff_isWeaklyMajorizedBy A B).mpr hmaj N

end FansDominance

/-! ### 3. Unitary Orbit Diameter and Equation (5.13) (`application.tex`, lines 313--333) -/

section OrbitDiameterAndWeyl
variable {n : ℕ}

/-- Unitary orbit diameter $d_k(A) := \max_{U, V \in \mathbf{U}(n)} \|V A V^* - U A U^*\|_{(k)}$
(`application.tex`, line 315). -/
def unitaryOrbitDiameter (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : ℝ :=
  sSup ((fun p : unitaryGroup (Fin n) ℂ × unitaryGroup (Fin n) ℂ ↦
    kyFanNorm (p.1.1 * A * p.1.1ᴴ - p.2.1 * A * p.2.1ᴴ) k) '' Set.univ)

theorem unitaryOrbitDiameter_def (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    unitaryOrbitDiameter A k =
      sSup ((fun p : unitaryGroup (Fin n) ℂ × unitaryGroup (Fin n) ℂ ↦
        kyFanNorm (p.1.1 * A * p.1.1ᴴ - p.2.1 * A * p.2.1ᴴ) k) '' Set.univ) := by rfl

private lemma continuous_unitary_conj_sub_unitary_conj (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    Continuous (fun p : unitaryGroup (Fin n) ℂ × unitaryGroup (Fin n) ℂ ↦
      kyFanNorm (p.1.1 * A * p.1.1ᴴ - p.2.1 * A * p.2.1ᴴ) k) := by
  have h1 : Continuous (fun U : unitaryGroup (Fin n) ℂ ↦ U.1 * A * U.1ᴴ) :=
    ((continuous_subtype_val.matrix_mul continuous_const).matrix_mul
      (continuous_subtype_val.star))
  exact (continuous_kyFanNorm_rect k).comp ((h1.comp continuous_fst).sub (h1.comp continuous_snd))

/-- `unitaryOrbitDiameter A k` is attained on `unitaryGroup (Fin n) ℂ × unitaryGroup (Fin n) ℂ`.
-/
theorem isGreatest_unitaryOrbitDiameter (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    IsGreatest ((fun p : unitaryGroup (Fin n) ℂ × unitaryGroup (Fin n) ℂ ↦
        kyFanNorm (p.1.1 * A * p.1.1ᴴ - p.2.1 * A * p.2.1ᴴ) k) '' Set.univ)
      (unitaryOrbitDiameter A k) :=
  (isCompact_univ.image (continuous_unitary_conj_sub_unitary_conj A k)).isGreatest_sSup
    ⟨_, ⟨(1, 1), Set.mem_univ _, rfl⟩⟩

private lemma unitaryOrbitDiameter_image_eq (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    (fun p : unitaryGroup (Fin n) ℂ × unitaryGroup (Fin n) ℂ ↦
        kyFanNorm (p.1.1 * A * p.1.1ᴴ - p.2.1 * A * p.2.1ᴴ) k) '' Set.univ =
      (fun U : unitaryGroup (Fin n) ℂ ↦ kyFanNorm (A - U.1 * A * U.1ᴴ) k) '' Set.univ := by
  ext r; simp only [Set.mem_image, Set.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨V, U, rfl⟩
    refine ⟨star V * U, ?_⟩
    have hV : V.1 * V.1ᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self V
    have hconj : V.1 * A * V.1ᴴ - U.1 * A * U.1ᴴ =
        V.1 * (A - (star V * U).1 * A * (star V * U).1ᴴ) * (star V).1 := by
      simp only [Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose, conjTranspose_mul,
        conjTranspose_conjTranspose, mul_sub, sub_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V.1 V.1ᴴ, hV, one_mul, Matrix.mul_one]
    rw [hconj, kyFanNorm_mul_unitary, kyFanNorm_unitary_mul]
  · rintro ⟨U, rfl⟩
    exact ⟨1, U, by simp⟩

/-- Single-unitary representation $d_k(A) = \max_{U \in \mathbf{U}(n)} \|A - U A U^*\|_{(k)}$. -/
theorem unitaryOrbitDiameter_eq_sSup_sub_conj (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    unitaryOrbitDiameter A k =
      sSup ((fun U : unitaryGroup (Fin n) ℂ ↦ kyFanNorm (A - U.1 * A * U.1ᴴ) k) '' Set.univ) :=
  congrArg sSup (unitaryOrbitDiameter_image_eq A k)

/-- Attainment of `unitaryOrbitDiameter A k` as $\max_{U \in \mathbf{U}(n)} \|A - U A U^*\|_{(k)}$.
-/
theorem isGreatest_sub_conj_unitaryOrbitDiameter (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    IsGreatest ((fun U : unitaryGroup (Fin n) ℂ ↦ kyFanNorm (A - U.1 * A * U.1ᴴ) k) '' Set.univ)
      (unitaryOrbitDiameter A k) := by
  rw [← unitaryOrbitDiameter_image_eq A k]
  exact isGreatest_unitaryOrbitDiameter A k

/-- Upper bound $d_k(A) \le 2 \|A\|_{(k)}^\delta$ for every $A \in M_n(\mathbb{C})$
(`application.tex`, line 317). -/
theorem unitaryOrbitDiameter_le_two_mul_discrepancyNorm (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    unitaryOrbitDiameter A k ≤ 2 * discrepancyNorm A k := by
  rw [unitaryOrbitDiameter_eq_sSup_sub_conj]
  refine csSup_le ⟨_, ⟨1, Set.mem_univ _, rfl⟩⟩ ?_
  rintro _ ⟨U, -, rfl⟩
  have hU1 : U.1 * U.1ᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  have hdiff : A - U.1 * A * U.1ᴴ = ⁅A, U.1⁆ * (star U).1 := by
    rw [Ring.lie_def, Unitary.coe_star, star_eq_conjTranspose, sub_mul, Matrix.mul_assoc A, hU1,
      Matrix.mul_one, Matrix.mul_assoc]
  have hsvU : singularValuesVec U.1 = 1 := by
    simpa using singularValuesVec_unitary_mul U (1 : Matrix (Fin n) (Fin n) ℂ)
  have hmaj := isWeaklyMajorizedBy_singularValuesVec_commutator_left A U.1
  rw [hsvU, mul_one] at hmaj
  dsimp only
  rw [hdiff, kyFanNorm_mul_unitary, kyFanNorm_eq_prefixSum_singularValuesVec]
  calc TauCeti.prefixSum k (singularValuesVec ⁅A, U.1⁆)
      ≤ TauCeti.prefixSum k ((2 : ℝ) • discrepancyValues A) := hmaj.prefixSum_le k
    _ = 2 * discrepancyNorm A k := by
        rw [TauCeti.prefixSum_smul, prefixSum_discrepancyValues_eq, smul_eq_mul]

/-- Attainment of the Hermitian orbit diameter bound by $U = Q J_n Q^*$ (`application.tex`,
lines 322--326). -/
theorem kyFanNorm_sub_unitary_conj_exchangeMatrix_of_isHermitian
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (Q : unitaryGroup (Fin n) ℂ)
    (hQ : A = Q.1 * diagonal (fun i : Fin n ↦ (eigVal hA i : ℂ)) * Q.1ᴴ) (k : ℕ) :
    let J : unitaryGroup (Fin n) ℂ := ⟨exchangeMatrix n ℂ, exchangeMatrix_mem_unitaryGroup n ℂ⟩
    let U : unitaryGroup (Fin n) ℂ := Q * J * star Q
    kyFanNorm (A - U.1 * A * U.1ᴴ) k = 2 * discrepancyNorm A k := by
  intro J U
  let Λ : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i : Fin n ↦ (eigVal hA i : ℂ))
  have hQ1 : Q.1ᴴ * Q.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self Q
  have hJ1 : J.1ᴴ = J.1 := exchangeMatrix_conjTranspose n ℂ
  have hUAU : U.1 * A * U.1ᴴ = Q.1 * (J.1 * Λ * J.1) * Q.1ᴴ := by
    rw [hQ]
    simp only [U, Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose, conjTranspose_mul,
      conjTranspose_conjTranspose, hJ1, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q.1ᴴ Q.1, hQ1, one_mul, ← Matrix.mul_assoc Q.1ᴴ Q.1, hQ1, one_mul]
  have hJΛJ : J.1 * Λ * J.1 = diagonal (fun i : Fin n ↦ (eigVal hA i.rev : ℂ)) :=
    exchangeMatrix_mul_diagonal_mul_exchangeMatrix (fun i : Fin n ↦ (eigVal hA i : ℂ))
  have hsub : A - U.1 * A * U.1ᴴ =
      Q.1 * diagonal (fun i : Fin n ↦ ((eigVal hA i - eigVal hA i.rev : ℝ) : ℂ)) *
        (star Q).1 := by
    rw [hUAU]; conv_lhs => rw [hQ]
    rw [hJΛJ, ← sub_mul, ← mul_sub]
    simp only [Unitary.coe_star, star_eq_conjTranspose, diagonal_sub]
    congr 2; ext i j; simp [diagonal_apply]
  rw [hsub, kyFanNorm_mul_unitary, kyFanNorm_unitary_mul, kyFanNorm_eq_prefixSum_singularValuesVec,
    singularValuesVec_diagonal]
  simp_rw [Complex.norm_real, Real.norm_eq_abs]
  rw [decSort_abs_eigVal_sub_rev_eq hA, TauCeti.prefixSum_smul, prefixSum_discrepancyValues_eq,
    smul_eq_mul]

/-- **Proposition (`application.tex`, lines 319--327, generalizing Bhatia 1999 Thm. 1.2)**:
for every Hermitian matrix $A \in M_n(\mathbb{C})$, $d_k(A) = 2 \|A\|_{(k)}^\delta$. -/
theorem unitaryOrbitDiameter_of_isHermitian {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (k : ℕ) :
    unitaryOrbitDiameter A k = 2 * discrepancyNorm A k := by
  refine (unitaryOrbitDiameter_le_two_mul_discrepancyNorm A k).antisymm ?_
  obtain ⟨Q, hQ⟩ := exists_unitary_conj_diagonal_eigVal hA
  let J : unitaryGroup (Fin n) ℂ := ⟨exchangeMatrix n ℂ, exchangeMatrix_mem_unitaryGroup n ℂ⟩
  rw [← kyFanNorm_sub_unitary_conj_exchangeMatrix_of_isHermitian hA Q hQ k]
  exact (isGreatest_sub_conj_unitaryOrbitDiameter A k).2 ⟨Q * J * star Q, Set.mem_univ _, rfl⟩

/-- **Equation (5.13)** (`application.tex`, lines 329--333), weak majorization
form: for Hermitian $A, B \in M_n(\mathbb{C})$, $\boldsymbol{\sigma}(\lbrack A, B \rbrack) \prec_w
\bigl(|\boldsymbol{\lambda}^\downarrow(A) - \boldsymbol{\lambda}^\uparrow(A)|\,
|\boldsymbol{\lambda}^\downarrow(B) - \boldsymbol{\lambda}^\uparrow(B)| / 2\bigr)_\downarrow$. -/
theorem isWeaklyMajorizedBy_singularValuesVec_commutator_of_isHermitian_eigVal
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec ⁅A, B⁆)
      (TauCeti.decSort fun i : Fin n ↦
        |eigVal hA i - eigVal hA i.rev| * |eigVal hB i - eigVal hB i.rev| / 2) := by
  rw [decSort_prod_abs_eigVal_sub_rev_eq hA hB]
  exact isWeaklyMajorizedBy_singularValuesVec_commutator_of_isHermitian hA B

/-- **Equation (5.13)** (`application.tex`, lines 329--333),
weak submajorization form without external sorting on the right-hand side. -/
theorem weaklySubmajorizedBy_singularValuesVec_commutator_of_isHermitian_eigVal
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    TauCeti.WeaklySubmajorizedBy (singularValuesVec ⁅A, B⁆)
      (fun i : Fin n ↦
        |eigVal hA i - eigVal hA i.rev| * |eigVal hB i - eigVal hB i.rev| / 2) := by
  have h := (isWeaklyMajorizedBy_singularValuesVec_commutator_of_isHermitian_eigVal
    hA hB).weaklySubmajorizedBy
  rw [TauCeti.weaklySubmajorizedBy_iff] at h ⊢
  simpa [TauCeti.decSort_decSort] using h

end OrbitDiameterAndWeyl

/-! ### 4. Paired Block Algebra and Theorem `\label{thm1}` / `\label{opt11}` -/

section PairedBlockAndMaximizer
variable {n : ℕ}

/-- Matrix supported on the main diagonal `j = i` (values `α i`) and anti-diagonal `j = i.rev`
(values `β i`). -/
def pairedBlock (α β : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if i = j then α i else if j = i.rev then β i else 0

theorem pairedBlock_def (α β : Fin n → ℂ) :
    pairedBlock α β =
      Matrix.of fun i j ↦ if i = j then α i else if j = i.rev then β i else 0 := by rfl

@[simp, grind =] theorem pairedBlock_apply (α β : Fin n → ℂ) (i j : Fin n) :
    pairedBlock α β i j = if i = j then α i else if j = i.rev then β i else 0 := by rfl

@[simp] theorem pairedBlock_diagonal (α : Fin n → ℂ) :
    pairedBlock α 0 = diagonal α := by
  ext i j; simp only [pairedBlock_apply, Pi.zero_apply, diagonal_apply]; split_ifs <;> rfl

/-- Multiplication of paired block matrices closes inside `pairedBlock`. -/
theorem pairedBlock_mul (α₁ β₁ α₂ β₂ : Fin n → ℂ) :
    pairedBlock α₁ β₁ * pairedBlock α₂ β₂ =
      pairedBlock
        (fun i ↦ if i = i.rev then α₁ i * α₂ i else α₁ i * α₂ i + β₁ i * β₂ i.rev)
        (fun i ↦ α₁ i * β₂ i + β₁ i * α₂ i.rev) := by
  ext i j; rw [Matrix.mul_apply]
  by_cases hc : i = i.rev
  · rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp only [pairedBlock_apply, ↓reduceIte]; rw [← hc]; simp
      · have hrev : j ≠ i.rev := hc ▸ Ne.symm hij
        simp [hij, hrev]
    · intro k _ hki
      have hkrev : k ≠ i.rev := hc ▸ hki
      simp [Ne.symm hki, hkrev]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · have hne : i.rev ≠ i := Ne.symm hc
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i.rev⟩)]
    have hzero : ∑ k ∈ (Finset.univ.erase i).erase i.rev,
        pairedBlock α₁ β₁ i k * pairedBlock α₂ β₂ k j = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        obtain ⟨hkrev, hki⟩ := Finset.mem_erase.mp hk
        simp [Ne.symm (Finset.mem_erase.mp hki).1, hkrev]
    rw [hzero, add_zero]
    by_cases hij : i = j
    · subst hij; simp [hc, hne]
    · by_cases hjrev : j = i.rev
      · subst hjrev; simp [hc]
      · simp [hij, Ne.symm hij, hjrev, Ne.symm hjrev]

/-- Lie bracket of a diagonal matrix with a `pairedBlock`. -/
theorem lie_diagonal_pairedBlock (α γ β : Fin n → ℂ) :
    ⁅diagonal α, pairedBlock γ β⁆ =
      pairedBlock 0 (fun i ↦ (α i - α i.rev) * β i) := by
  rw [Ring.lie_def, ← pairedBlock_diagonal, pairedBlock_mul, pairedBlock_mul]
  ext i j
  simp only [Matrix.sub_apply, pairedBlock_apply, Pi.zero_apply]
  by_cases hij : i = j
  · subst hij; split_ifs <;> ring
  · by_cases hjrev : j = i.rev
    · subst hjrev; have hc : i ≠ i.rev := hij; simp only [hij, ↓reduceIte]; ring
    · simp [hij, hjrev]

/-- Lie bracket of a pair-symmetric `pairedBlock γ η` (`γ i.rev = γ i`, `η i.rev = η i`) with
an arbitrary `pairedBlock α β`. -/
theorem lie_pairedBlock_of_symm {γ η : Fin n → ℂ} (hγ : ∀ i, γ i.rev = γ i)
    (hη : ∀ i, η i.rev = η i) (α β : Fin n → ℂ) :
    ⁅pairedBlock γ η, pairedBlock α β⁆ =
      pairedBlock (fun i ↦ η i * (β i.rev - β i)) (fun i ↦ η i * (α i.rev - α i)) := by
  rw [Ring.lie_def, pairedBlock_mul, pairedBlock_mul]
  ext i j
  simp only [Matrix.sub_apply, pairedBlock_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    by_cases hc : i = i.rev
    · rw [← hc]; simp; ring
    · simp [hc, hη i]; ring
  · by_cases hjrev : j = i.rev
    · subst hjrev; simp only [hij, ↓reduceIte, hγ i]; ring
    · simp [hij, hjrev]

/-- Singular values vector of an anti-diagonal `pairedBlock 0 β`. -/
theorem singularValuesVec_pairedBlock_zero (β : Fin n → ℂ) :
    singularValuesVec (pairedBlock 0 β) =
      TauCeti.decSort (fun i : Fin n ↦ ‖if i = i.rev then 0 else β i‖) := by
  let β' : Fin n → ℂ := fun i ↦ if i = i.rev then 0 else β i
  let J : unitaryGroup (Fin n) ℂ := ⟨exchangeMatrix n ℂ, exchangeMatrix_mem_unitaryGroup n ℂ⟩
  have hfac : pairedBlock 0 β = diagonal β' * J.1 := by
    ext i j
    simp only [pairedBlock_apply, Pi.zero_apply, diagonal_mul, J, exchangeMatrix_apply, β']
    by_cases hij : i = j
    · subst hij; by_cases hc : i = i.rev
      · simp [← hc]
      · simp [hc]
    · by_cases hjrev : j = i.rev
      · subst hjrev; simp [hij]
      · simp [hij, hjrev]
  rw [hfac, singularValuesVec_mul_unitary, singularValuesVec_diagonal]

private lemma half_sqrt_two_mul_self :
    ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul]
  have hsq : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [hsq]; norm_num

/-- Conjugating a diagonal matrix by `pairedRotation n (π / 4)` yields a pair-symmetric
`pairedBlock`. -/
theorem pairedRotation_pi_div_four_mul_diagonal_mul_conjTranspose (d : Fin n → ℂ) :
    pairedRotation n (Real.pi / 4) * diagonal d * (pairedRotation n (Real.pi / 4))ᴴ =
      pairedBlock (fun i ↦ (d i + d i.rev) / 2)
        (fun i ↦ if i < i.rev then (d i - d i.rev) / 2 else (d i.rev - d i) / 2) := by
  let R := pairedRotation n (Real.pi / 4)
  let c : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  have hcc : c * c = 1 / 2 := half_sqrt_two_mul_self
  have hcs : starRingEnd ℂ c = c := Complex.conj_ofReal _
  have hcos : (Real.cos (Real.pi / 4) : ℂ) = c := by rw [Real.cos_pi_div_four]
  have hsin : (Real.sin (Real.pi / 4) : ℂ) = c := by rw [Real.sin_pi_div_four]
  ext i j
  change (R * diagonal d * Rᴴ) i j = _
  rw [Matrix.mul_apply]
  simp_rw [mul_diagonal, conjTranspose_apply, RCLike.star_def]
  by_cases hc : i = i.rev
  · rw [Finset.sum_eq_single i]
    · have hRi : R i i = 1 := by
        dsimp only [R]; rw [pairedRotation_apply]; simp only [↓reduceIte]
        split_ifs; rfl
      by_cases hij : i = j
      · subst hij
        simp only [hRi, map_one, mul_one, one_mul, pairedBlock_apply, ↓reduceIte]
        rw [← hc]; ring
      · have hrev : j ≠ i.rev := hc ▸ Ne.symm hij
        have hRj : R j i = 0 := by
          have h1 : j ≠ i := Ne.symm hij
          have h2 : i ≠ j.rev := fun h ↦ hrev (Fin.rev_eq_iff.mp h.symm)
          dsimp only [R]; rw [pairedRotation_apply]
          split_ifs <;> first | rfl | contradiction
        rw [hRj, map_zero, mul_zero]
        simp only [pairedBlock_apply, hij, hrev, ↓reduceIte]
    · intro k _ hki
      have hkrev : k ≠ i.rev := hc ▸ hki
      have hRik : R i k = 0 := by
        have h1 : i ≠ k := Ne.symm hki
        dsimp only [R]; rw [pairedRotation_apply]
        split_ifs <;> first | rfl | contradiction
      rw [hRik, zero_mul, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · have hne : i.rev ≠ i := Ne.symm hc
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i.rev⟩)]
    have hzero : ∑ k ∈ (Finset.univ.erase i).erase i.rev,
        R i k * d k * starRingEnd ℂ (R j k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        obtain ⟨hkrev, hki⟩ := Finset.mem_erase.mp hk
        have h1 : i ≠ k := Ne.symm (Finset.mem_erase.mp hki).1
        have hRik : R i k = 0 := by
          dsimp only [R]; rw [pairedRotation_apply]
          split_ifs <;> first | rfl | contradiction
        rw [hRik, zero_mul, zero_mul]
    rw [hzero, add_zero]
    have hrev_nc : i.rev ≠ i.rev.rev := by rwa [Fin.rev_rev]
    have hRii : R i i = c := by
      dsimp only [R]; rw [pairedRotation_apply]
      split_ifs <;> first | exact hcos | contradiction
    have hRirir : R i.rev i.rev = c := by
      dsimp only [R]; rw [pairedRotation_apply]
      split_ifs <;> first | exact hcos | contradiction
    by_cases hij : i = j
    · subst hij; simp only [pairedBlock_apply, ↓reduceIte, hRii, hcs]
      rcases lt_trichotomy i i.rev with hlt | heq | hgt
      · have h1 : i ≠ i.rev := hlt.ne
        have hR1 : R i i.rev = -c := by
          dsimp only [R]; rw [pairedRotation_apply]
          split_ifs <;> first | rw [hsin] | contradiction
        rw [hR1, map_neg, hcs]; calc c * d i * c + -c * d i.rev * -c =
            (d i + d i.rev) * (c * c) := by ring
          _ = (d i + d i.rev) / 2 := by rw [hcc]; ring
      · exact absurd heq hc
      · have h1 : i ≠ i.rev := hgt.ne'
        have hnl : ¬ i < i.rev := not_lt.mpr hgt.le
        have hR1 : R i i.rev = c := by
          dsimp only [R]; rw [pairedRotation_apply]
          split_ifs <;> first | rw [hsin] | contradiction
        rw [hR1, hcs]; calc c * d i * c + c * d i.rev * c =
            (d i + d i.rev) * (c * c) := by ring
          _ = (d i + d i.rev) / 2 := by rw [hcc]; ring
    · by_cases hjrev : j = i.rev
      · subst hjrev; simp only [pairedBlock_apply, hij, ↓reduceIte, hRii, hRirir, hcs]
        rcases lt_trichotomy i i.rev with hlt | heq | hgt
        · have h1ne : i ≠ i.rev := hlt.ne
          have h1 : R i i.rev = -c := by
            dsimp only [R]; rw [pairedRotation_apply]
            split_ifs <;> first | rw [hsin] | contradiction
          have hrev := (Fin.rev_rev i).symm
          have hnl : ¬ i.rev < i := not_lt.mpr hlt.le
          have h2 : R i.rev i = c := by
            dsimp only [R]; rw [pairedRotation_apply]
            split_ifs <;> first | rw [hsin] | contradiction
          rw [h1, h2, hcs]; simp only [hlt, ↓reduceIte]
          calc c * d i * c + -c * d i.rev * c = (d i - d i.rev) * (c * c) := by ring
            _ = (d i - d i.rev) / 2 := by rw [hcc]; ring
        · exact absurd heq hc
        · have h1ne : i ≠ i.rev := hgt.ne'
          have hnl : ¬ i < i.rev := not_lt.mpr hgt.le
          have h1 : R i i.rev = c := by
            dsimp only [R]; rw [pairedRotation_apply]
            split_ifs <;> first | rw [hsin] | contradiction
          have hrev := (Fin.rev_rev i).symm
          have h2 : R i.rev i = -c := by
            dsimp only [R]; rw [pairedRotation_apply]
            split_ifs <;> first | rw [hsin] | contradiction
          rw [h1, h2, map_neg, hcs]; simp only [hnl, ↓reduceIte]
          calc c * d i * -c + c * d i.rev * c = (d i.rev - d i) * (c * c) := by ring
            _ = (d i.rev - d i) / 2 := by rw [hcc]; ring
      · have hjrev' : i ≠ j.rev := fun h ↦ hjrev (Fin.rev_eq_iff.mp h.symm)
        have hRj1 : R j i = 0 := by
          have h1 : j ≠ i := Ne.symm hij
          dsimp only [R]; rw [pairedRotation_apply]
          split_ifs <;> first | rfl | contradiction
        have hRj2 : R j i.rev = 0 := by
          have h2 : i.rev ≠ j.rev := fun h ↦ hij (Fin.rev_injective h)
          dsimp only [R]; rw [pairedRotation_apply]
          split_ifs; rfl
        rw [hRj1, hRj2, map_zero, mul_zero, mul_zero, add_zero]
        simp only [pairedBlock_apply, hij, hjrev, ↓reduceIte]

/-- Exact singular values vector of the commutator at $U = Q R_n(\pi/4) V^*$. -/
theorem singularValuesVec_commutator_pairedRotation_pi_div_four
    (Q V : unitaryGroup (Fin n) ℂ) (lam d : Fin n → ℝ) (hlam : Antitone lam) (hd : Antitone d)
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA_eq : A = Q.1 * diagonal (fun i ↦ (lam i : ℂ)) * Q.1ᴴ)
    (hB_eq : B = V.1 * diagonal (fun i ↦ (d i : ℂ)) * V.1ᴴ) :
    let R : unitaryGroup (Fin n) ℂ :=
      ⟨pairedRotation n (Real.pi / 4), pairedRotation_mem_unitaryGroup n (Real.pi / 4)⟩
    let U : unitaryGroup (Fin n) ℂ := Q * R * star V
    singularValuesVec (A * U.1 * B * U.1ᴴ - U.1 * B * U.1ᴴ * A) =
      (2 : ℝ) • (discrepancyValues A * discrepancyValues B) := by
  intro R U
  have hQ1 : Q.1ᴴ * Q.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self Q
  have hV1 : V.1ᴴ * V.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self V
  have hUBU : U.1 * B * U.1ᴴ =
      Q.1 * (R.1 * diagonal (fun i ↦ (d i : ℂ)) * R.1ᴴ) * Q.1ᴴ := by
    rw [hB_eq]
    simp only [U, Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.1ᴴ V.1, hV1, one_mul, ← Matrix.mul_assoc V.1ᴴ V.1, hV1, one_mul]
  let ΛA : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i ↦ (lam i : ℂ))
  let dC : Fin n → ℂ := fun i ↦ (d i : ℂ)
  let β : Fin n → ℂ := fun i ↦
    ((lam i : ℂ) - (lam i.rev : ℂ)) *
      if i < i.rev then (dC i - dC i.rev) / 2 else (dC i.rev - dC i) / 2
  have hcomm : A * U.1 * B * U.1ᴴ - U.1 * B * U.1ᴴ * A =
      Q.1 * pairedBlock 0 β * (star Q).1 := by
    have hconj : A * U.1 * B * U.1ᴴ - U.1 * B * U.1ᴴ * A =
        Q.1 * ⁅ΛA, R.1 * diagonal dC * R.1ᴴ⁆ * Q.1ᴴ := by
      rw [Ring.lie_def, mul_sub, sub_mul]
      have h1 : A * (U.1 * B * U.1ᴴ) = Q.1 * (ΛA * (R.1 * diagonal dC * R.1ᴴ)) * Q.1ᴴ := by
        rw [hUBU]; conv_lhs => rw [hA_eq]
        simp only [ΛA, dC, Matrix.mul_assoc, ← Matrix.mul_assoc Q.1ᴴ Q.1, hQ1, one_mul]
      have h2 : (U.1 * B * U.1ᴴ) * A = Q.1 * ((R.1 * diagonal dC * R.1ᴴ) * ΛA) * Q.1ᴴ := by
        rw [hUBU]; conv_lhs => rw [hA_eq]
        simp only [ΛA, dC, Matrix.mul_assoc, ← Matrix.mul_assoc Q.1ᴴ Q.1, hQ1, one_mul]
      rw [← h1, ← h2]; simp only [Matrix.mul_assoc]
    rw [hconj, show R.1 * diagonal dC * R.1ᴴ = pairedRotation n (Real.pi / 4) * diagonal dC *
        (pairedRotation n (Real.pi / 4))ᴴ from rfl,
      pairedRotation_pi_div_four_mul_diagonal_mul_conjTranspose, lie_diagonal_pairedBlock]
    simp [Unitary.coe_star, star_eq_conjTranspose, β]
  rw [hcomm, singularValuesVec_mul_unitary, singularValuesVec_unitary_mul,
    singularValuesVec_pairedBlock_zero]
  have hnorm (i : Fin n) :
      ‖if i = i.rev then (0 : ℂ) else β i‖ =
        |lam i - lam i.rev| * |d i - d i.rev| / 2 := by
    have hβ_norm : ‖β i‖ = |lam i - lam i.rev| * |d i - d i.rev| / 2 := by
      dsimp only [β, dC]
      rw [norm_mul, show (lam i : ℂ) - (lam i.rev : ℂ) = ((lam i - lam i.rev : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc]
      congr 1
      split_ifs
      · rw [show ((d i : ℂ) - (d i.rev : ℂ)) / 2 = (((d i - d i.rev) / 2 : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
      · rw [show ((d i.rev : ℂ) - (d i : ℂ)) / 2 = (((d i.rev - d i) / 2 : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two,
          ← abs_neg, neg_sub]
    split_ifs with h
    · rw [← h, sub_self, abs_zero, zero_mul, zero_div, norm_zero]
    · exact hβ_norm
  simp_rw [hnorm]
  refine decSort_eq_of_pairPerm (fun _ _ hij ↦ mul_le_mul_of_nonneg_left
      (mul_le_mul (antitone_discrepancyValues A hij) (antitone_discrepancyValues B hij)
        (discrepancyValues_nonneg B _) (discrepancyValues_nonneg A _)) zero_le_two) fun i ↦ ?_
  have hdiscA : discrepancyValues (diagonal fun j : Fin n ↦ (lam j : ℂ)) = discrepancyValues A := by
    rw [hA_eq, discrepancyValues_unitary_conj]
  have hdiscB : discrepancyValues (diagonal fun j : Fin n ↦ (d j : ℂ)) = discrepancyValues B := by
    rw [hB_eq, discrepancyValues_unitary_conj]
  rw [abs_sub_rev_pairPerm_of_antitone hlam i, abs_sub_rev_pairPerm_of_antitone hd i,
    hdiscA, hdiscB]
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring

/-- **Theorem `\label{thm1}` / eq. `\label{opt11}`** (`application.tex`, lines 433--451):
for Hermitian $A = Q \Lambda Q^*$ and $B = V D V^*$ with nonincreasing eigenvalues
$\lambda_1 \ge \cdots \ge \lambda_n$ and $d_1 \ge \cdots \ge d_n$, the unitary
$\tilde{U} = Q R_n(\pi/4) V^*$ maximizes $\vertiii{A U B U^* - U B U^* A}$ over
$U \in \mathbf{U}(n)$ for every unitarily invariant seminorm $\vertiii{\cdot}$. -/
theorem isMaxOn_pairedRotation_commutator {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (Q V : unitaryGroup (Fin n) ℂ) (lam d : Fin n → ℝ)
    (hlam : Antitone lam) (hA_eq : A = Q.1 * diagonal (fun i ↦ (lam i : ℂ)) * Q.1ᴴ)
    (hd : Antitone d) (hB_eq : B = V.1 * diagonal (fun i ↦ (d i : ℂ)) * V.1ᴴ)
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ
      (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))) :
    let R : unitaryGroup (Fin n) ℂ :=
      ⟨pairedRotation n (Real.pi / 4), pairedRotation_mem_unitaryGroup n (Real.pi / 4)⟩
    IsMaxOn (fun U : unitaryGroup (Fin n) ℂ ↦
        N (toEuclideanLin (A * U.1 * B * U.1ᴴ - U.1 * B * U.1ᴴ * A)))
      Set.univ (Q * R * star V) := by
  intro R U _
  have hA_herm : A.IsHermitian := by
    rw [hA_eq, IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j; simp [diagonal_apply, Complex.conj_ofReal]
  have hB_herm : B.IsHermitian := by
    rw [hB_eq, IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j; simp [diagonal_apply, Complex.conj_ofReal]
  have hmaj_U := isWeaklyMajorizedBy_singularValuesVec_commutator_of_isHermitian hA_herm
    (U.1 * B * U.1ᴴ)
  have hsv := singularValuesVec_commutator_pairedRotation_pi_div_four Q V lam d hlam hd A B hA_eq
    hB_eq
  dsimp only at hsv
  rw [discrepancyValues_unitary_conj U B, ← hsv, Ring.lie_def] at hmaj_U
  have hle := (forall_unitarilyInvariantSeminorm_le_iff_isWeaklyMajorizedBy _ _).mpr hmaj_U N
  change _ ≤ _
  dsimp only [R]
  simpa only [Matrix.mul_assoc] using hle

/-- Non-diagonal $2 \times 2$ joint witness verifying `isMaxOn_pairedRotation_commutator` and
`unitaryOrbitDiameter_of_isHermitian` with all eigenbasis unitaries $Q, V \ne I_2$ and
non-diagonal $A, B$. -/
theorem witness_pairedRotation_commutator_two :
    let Q : unitaryGroup (Fin 2) ℂ :=
      ⟨pairedRotation 2 (Real.pi / 4), pairedRotation_mem_unitaryGroup 2 (Real.pi / 4)⟩
    let V : unitaryGroup (Fin 2) ℂ :=
      ⟨exchangeMatrix 2 ℂ, exchangeMatrix_mem_unitaryGroup 2 ℂ⟩
    let lam : Fin 2 → ℝ := ![3, 1]
    let d : Fin 2 → ℝ := ![4, 0]
    let A : Matrix (Fin 2) (Fin 2) ℂ := Q.1 * diagonal (fun i ↦ (lam i : ℂ)) * Q.1ᴴ
    let B : Matrix (Fin 2) (Fin 2) ℂ := V.1 * diagonal (fun i ↦ (d i : ℂ)) * V.1ᴴ
    let N : TauCeti.UnitarilyInvariantSeminorm ℂ
        (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) :=
      TauCeti.UnitarilyInvariantSeminorm.kyFan ℂ
        (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) 1
    let Utilde : unitaryGroup (Fin 2) ℂ := Q * Q * star V
    Q ≠ 1 ∧ V ≠ 1 ∧ A 0 1 ≠ 0 ∧ B = diagonal ![0, 4] ∧
      ⁅A, Utilde.1 * B * Utilde.1ᴴ⁆ ≠ 0 ∧
      unitaryOrbitDiameter A 1 = 2 * discrepancyNorm A 1 ∧
      IsMaxOn (fun U : unitaryGroup (Fin 2) ℂ ↦
          N (toEuclideanLin (A * U.1 * B * U.1ᴴ - U.1 * B * U.1ᴴ * A)))
        Set.univ Utilde := by
  intro Q V lam d A B N Utilde
  have hQ_ne : Q ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun U : unitaryGroup (Fin 2) ℂ ↦ U.1 0 0) h
    have hrev : (0 : Fin 2) ≠ Fin.rev 0 := by decide
    simp only [Q, OneMemClass.coe_one, Matrix.one_apply, ↓reduceIte, pairedRotation_apply, hrev]
      at h00
    have hre := congrArg Complex.re h00
    simp only [Real.cos_pi_div_four, Complex.ofReal_re, Complex.one_re] at hre
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hV_ne : V ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun U : unitaryGroup (Fin 2) ℂ ↦ U.1 0 0) h
    simp [V, exchangeMatrix_apply] at h00
  have hQ_eq : Q.1 = ((Real.sqrt 2 / 2 : ℝ) : ℂ) • !![(1 : ℂ), -1; 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, pairedRotation_apply, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hQh_eq : Q.1ᴴ = ((Real.sqrt 2 / 2 : ℝ) : ℂ) • !![(1 : ℂ), 1; -1, 1] := by
    rw [hQ_eq, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hA_val : A = !![(2 : ℂ), 1; 1, 2] := by
    change Q.1 * diagonal (fun i ↦ (lam i : ℂ)) * Q.1ᴴ = _
    rw [hQh_eq, hQ_eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, half_sqrt_two_mul_self]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply,
        Fin.isValue, lam, Matrix.of_apply] <;>
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hB_val : B = diagonal ![0, 4] := by
    change V.1 * diagonal (fun i ↦ (d i : ℂ)) * V.1ᴴ = _
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, d, exchangeMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hlam : Antitone lam := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [lam]
  have hd : Antitone d := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [d]
  have hA_herm : A.IsHermitian := by rw [hA_val]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hcomm_ne : ⁅A, Utilde.1 * B * Utilde.1ᴴ⁆ ≠ 0 := by
    have hsv :=
      singularValuesVec_commutator_pairedRotation_pi_div_four Q V lam d hlam hd A B rfl rfl
    dsimp only at hsv
    intro h0
    have h0' : A * Utilde.1 * B * Utilde.1ᴴ - Utilde.1 * B * Utilde.1ᴴ * A = 0 := by
      simpa [Ring.lie_def, Matrix.mul_assoc] using h0
    change singularValuesVec (A * Utilde.1 * B * Utilde.1ᴴ - Utilde.1 * B * Utilde.1ᴴ * A) = _
      at hsv
    rw [h0', singularValuesVec_zero] at hsv
    have h0val := congr_fun hsv 0
    have hA_d : discrepancyValues A 0 = 1 := by
      change discrepancyValues (Q.1 * diagonal (fun i ↦ (lam i : ℂ)) * Q.1ᴴ) 0 = 1
      rw [discrepancyValues_unitary_conj, discrepancyValues_diagonal_of_antitone hlam]
      norm_num [lam]
    have hB_d : discrepancyValues B 0 = 2 := by
      change discrepancyValues (V.1 * diagonal (fun i ↦ (d i : ℂ)) * V.1ᴴ) 0 = 2
      rw [discrepancyValues_unitary_conj, discrepancyValues_diagonal_of_antitone hd]
      norm_num [d]
    simp only [Pi.zero_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hA_d, hB_d] at h0val
    norm_num at h0val
  exact ⟨hQ_ne, hV_ne, by rw [hA_val]; norm_num, hB_val, hcomm_ne,
    unitaryOrbitDiameter_of_isHermitian hA_herm 1,
    isMaxOn_pairedRotation_commutator A B Q V lam d hlam rfl hd rfl N⟩

end PairedBlockAndMaximizer

end Papers.arxiv_2111_11855
