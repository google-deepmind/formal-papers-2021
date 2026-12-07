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

public import Papers.arxiv_2111_11855.CommutatorBounds

import PaperLib.Analysis.Matrix.SchurTriangular
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Hermitian Commutator Bounds, Projection Inequalities, and Source Notes

Second half of Section 5.1 (`application.tex`, lines 175--262) of
`arXiv:2111.11855v3`: orthogonal-projection discrepancy values and commutator bounds, Hermitian
discrepancy decomposition with its $n = 1$ and $Y = I + O$ notes and repairs, Theorem 5.9,
collinear-spectrum normal corollaries,
projection compression, quadratic bounds (`sq_mul_sq_sub_mul_sq`), and a
$3 \times 3$ witness.

## Formalization notes

* `application.tex:177-183` omits $n \ne 1$: at $n = 1$, no $X_0 \in M_1(\mathbb{C})$ has
  $\boldsymbol{\delta}(X_0) = \mathbf{1}_1$
  (`not_exists_hermitian_discrepancy_decomposition_fin_one`).
* `application.tex:191-194` uses $Y = I + O$ with a nonzero central entry for odd $n$, giving
  $\boldsymbol{\delta}(Y) \ne 0$ (`not_discrepancyValues_add_center_fin_three`). Taking $Y = I_n$
  and absorbing the central eigenvalue difference into $X_{n-2}$ repairs the lemma for all $n \ne 1$
  (`exists_hermitian_discrepancy_decomposition`).
-/

public section
noncomputable section

open scoped Matrix BigOperators

namespace Papers.arxiv_2111_11855

open Matrix

/-! ### 1. Private Spectral, Rank, and Majorization Helpers -/

section Helpers
variable {n : ℕ}

private lemma two_mul_add_one_lt {r : ℕ} (hr : r < n / 2) : 2 * r + 1 < n := by
  have := (Nat.mul_le_mul_left 2 hr).trans (Nat.mul_div_le n 2); omega

private lemma div_two_lt_of_mod_one {i : ℕ} (hi : i < n) (hm : i % 2 = 1) : i / 2 < n / 2 := by
  have := Nat.div_add_mod n 2; have := Nat.mod_lt n zero_lt_two
  have := Nat.div_add_mod i 2; exact Nat.div_lt_of_lt_mul (by omega)

private lemma isWeaklyMajorizedBy_zero {y : Fin n → ℝ} (hy_anti : Antitone y) (hy_nn : 0 ≤ y) :
    TauCeti.IsWeaklyMajorizedBy (0 : Fin n → ℝ) y :=
  ⟨antitone_const, hy_anti, fun _ ↦ le_rfl, hy_nn, fun m ↦ by
    rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
    simp only [Pi.zero_apply, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun i _ ↦ hy_nn i⟩

private lemma isWeaklyMajorizedBy_of_le {x y : Fin n → ℝ} (hx_anti : Antitone x)
    (hy_anti : Antitone y) (hx_nn : 0 ≤ x) (hy_nn : 0 ≤ y) (hle : x ≤ y) :
    TauCeti.IsWeaklyMajorizedBy x y :=
  ⟨hx_anti, hy_anti, hx_nn, hy_nn, fun m ↦ by
    rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; exact Finset.sum_le_sum fun i _ ↦ hle i⟩

private lemma isWeaklyMajorizedBy_sum {ι : Type*} (s : Finset ι) {x y : ι → Fin n → ℝ}
    (h : ∀ r ∈ s, TauCeti.IsWeaklyMajorizedBy (x r) (y r)) :
    TauCeti.IsWeaklyMajorizedBy (∑ r ∈ s, x r) (∑ r ∈ s, y r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact TauCeti.IsWeaklyMajorizedBy.refl antitone_const le_rfl
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun r hr ↦ h r (Finset.mem_insert_of_mem hr))

private lemma singularValuesVec_commutator_comm (A B : Matrix (Fin n) (Fin n) ℂ) :
    singularValuesVec ⁅A, B⁆ = singularValuesVec ⁅B, A⁆ := by
  rw [Ring.lie_def, Ring.lie_def, ← neg_sub (B * A)]
  simpa using singularValuesVec_smul (-1 : ℂ) (B * A - A * B)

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

private lemma unitary_conj_rank (U : unitaryGroup (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    (U.1 * M * U.1ᴴ).rank = M.rank := by
  have hU1 : U.1 * U.1ᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  have hU2 : U.1ᴴ * U.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have hdet := (isUnit_iff_isUnit_det U.1).mp
    (⟨U.1, U.1ᴴ, hU1, hU2⟩ : (Matrix (Fin n) (Fin n) ℂ)ˣ).isUnit
  have hdetH := (isUnit_iff_isUnit_det U.1ᴴ).mp
    (⟨U.1ᴴ, U.1, hU2, hU1⟩ : (Matrix (Fin n) (Fin n) ℂ)ˣ).isUnit
  rw [rank_mul_eq_left_of_isUnit_det _ _ hdetH, rank_mul_eq_right_of_isUnit_det _ _ hdet]

private lemma rank_diagonal_ite_lt {k : ℕ} (hk : k ≤ n) :
    (diagonal fun j : Fin n ↦ if (j : ℕ) < k then (1 : ℂ) else 0).rank = k := by
  rw [Matrix.rank_diagonal]
  have hc : Fintype.card {j : Fin n // (if (j : ℕ) < k then (1 : ℂ) else 0) ≠ 0} =
      (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k).card := by
    rw [← Fintype.card_coe]; refine Fintype.card_congr (Equiv.subtypeEquivRight fun j ↦ ?_)
    by_cases hlt : (j : ℕ) < k <;> simp [hlt]
  rw [hc, filter_lt_eq_map_castLE hk, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma isStarProjection_conj_prefix (Q : unitaryGroup (Fin n) ℂ)
    {k : ℕ} (hk : k ≤ n) :
    let P := Q.1 * diagonal (fun j : Fin n ↦ if (j : ℕ) < k then (1 : ℂ) else 0) * Q.1ᴴ
    IsStarProjection P ∧ P.rank = k := by
  intro P
  have hQ2 : Q.1ᴴ * Q.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self Q
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal fun j : Fin n ↦ if (j : ℕ) < k then 1 else 0
  have hDh : Dᴴ = D := by
    ext a b; by_cases hab : a = b <;> simp [D, conjTranspose_apply, hab, Ne.symm]
  have hDD : D * D = D := by
    dsimp only [D]; rw [diagonal_mul_diagonal]; ext a b; simp only [diagonal_apply]
    split_ifs <;> simp
  refine ⟨isStarProjection_iff'.mpr ⟨calc
    Q.1 * D * Q.1ᴴ * (Q.1 * D * Q.1ᴴ)
        = Q.1 * (D * ((Q.1ᴴ * Q.1) * D)) * Q.1ᴴ := by simp only [Matrix.mul_assoc]
      _ = Q.1 * D * Q.1ᴴ := by rw [hQ2, one_mul, hDD], by
    change (Q.1 * D * Q.1ᴴ)ᴴ = Q.1 * D * Q.1ᴴ
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hDh, Matrix.mul_assoc]⟩, ?_⟩
  rw [show P = Q.1 * D * Q.1ᴴ from rfl, unitary_conj_rank]; exact rank_diagonal_ite_lt hk

private lemma starProjection_spectral_form {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : IsStarProjection P) : ∃ Q : unitaryGroup (Fin n) ℂ,
      P = Q.1 * diagonal (fun i : Fin n ↦ if (i : ℕ) < P.rank then (1 : ℂ) else 0) * Q.1ᴴ := by
  obtain ⟨hPP, hPh⟩ := isStarProjection_iff'.mp hP
  rw [star_eq_conjTranspose] at hPh
  obtain ⟨Q, hQ⟩ := exists_unitary_conj_diagonal_eigVal hPh
  have hQ1 : Q.1 * Q.1ᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self Q
  have hQ2 : Q.1ᴴ * Q.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self Q
  let μ : Fin n → ℝ := eigVal hPh
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal fun i : Fin n ↦ (μ i : ℂ)
  have hD_eq : Q.1ᴴ * P * Q.1 = D := by
    rw [hQ]; simp only [Matrix.mul_assoc]; rw [hQ2, mul_one, ← Matrix.mul_assoc Q.1ᴴ, hQ2, one_mul]
  have hDD : D * D = D := by
    rw [← hD_eq]
    calc (Q.1ᴴ * P * Q.1) * (Q.1ᴴ * P * Q.1)
        = Q.1ᴴ * (P * (Q.1 * Q.1ᴴ) * P) * Q.1 := by simp only [Matrix.mul_assoc]
      _ = Q.1ᴴ * P * Q.1 := by rw [hQ1, mul_one, hPP]
  have hμ01 (i : Fin n) : μ i = 0 ∨ μ i = 1 := by
    have hii := congr_fun (congr_fun hDD i) i
    simp only [D, diagonal_mul_diagonal, diagonal_apply, ↓reduceIte] at hii
    have hre : μ i * μ i = μ i := by exact_mod_cast hii
    rcases mul_eq_zero.mp (show μ i * (μ i - 1) = 0 by linarith) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hrank : P.rank = (Finset.univ.filter fun i : Fin n ↦ μ i ≠ 0).card := by
    rw [hQ, unitary_conj_rank, Matrix.rank_diagonal, ← Fintype.card_coe (Finset.univ.filter _)]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by
      simp [μ, Finset.mem_filter, Complex.ofReal_eq_zero])
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ μ i ≠ 0) =
      Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < P.rank) := by
    rw [hrank]; refine filter_eq_lt_card_of_downward fun i j hij hj _ ↦ ?_
    rcases hμ01 j with hj0 | _
    · exact hj hj0
    · linarith [antitone_eigVal hPh hij]
  have hD_ind : D = diagonal (fun i : Fin n ↦ if (i : ℕ) < P.rank then (1 : ℂ) else 0) := by
    ext i j; simp only [D, diagonal_apply]; split_ifs with hij hlt
    · subst hij
      have hm : μ i ≠ 0 := by
        have hmem : i ∈ Finset.univ.filter (fun r : Fin n ↦ (r : ℕ) < P.rank) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
        rw [← hfilt] at hmem; exact (Finset.mem_filter.mp hmem).2
      rw [(hμ01 i).resolve_left hm, Complex.ofReal_one]
    · subst hij
      have hnm : i ∉ Finset.univ.filter (fun r : Fin n ↦ μ r ≠ 0) := by rw [hfilt]; simp [hlt]
      rw [show μ i = 0 by simpa [Finset.mem_filter] using hnm, Complex.ofReal_zero]
    · rfl
  exact ⟨Q, by rwa [← hD_ind]⟩

private lemma rank_one_sub_starProjection {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : IsStarProjection P) : P.rank ≤ n ∧ (1 - P).rank = n - P.rank := by
  obtain ⟨Q, hQ⟩ := starProjection_spectral_form hP
  have hQ1 : Q.1 * Q.1ᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self Q
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal fun i : Fin n ↦ if (i : ℕ) < P.rank then 1 else 0
  have hPr : P.rank ≤ n := by
    rw [hQ, unitary_conj_rank, Matrix.rank_diagonal]
    exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)
  refine ⟨hPr, ?_⟩
  have h1D : 1 - D = diagonal fun i : Fin n ↦ if ¬ (i : ℕ) < P.rank then (1 : ℂ) else 0 := by
    ext i j; simp only [Matrix.sub_apply, Matrix.one_apply, D, diagonal_apply]; split_ifs <;> simp
  have hcard1 : Fintype.card {i : Fin n // (if ¬ (i : ℕ) < P.rank then (1 : ℂ) else 0) ≠ 0} =
      (Finset.univ.filter fun i : Fin n ↦ ¬ (i : ℕ) < P.rank).card := by
    rw [← Fintype.card_coe]; refine Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
    by_cases hlt : (i : ℕ) < P.rank
    · simp [hlt]
    · simp [hlt, Nat.le_of_not_lt hlt]
  have hcard2 : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < P.rank).card = P.rank := by
    rw [filter_lt_eq_map_castLE hPr, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i : Fin n ↦ (i : ℕ) < P.rank)
  rw [Finset.card_univ, Fintype.card_fin, hcard2] at hsum
  rw [show 1 - P = Q.1 * (1 - D) * Q.1ᴴ by rw [hQ, mul_sub, sub_mul, mul_one, hQ1],
    unitary_conj_rank, h1D, Matrix.rank_diagonal, hcard1]; omega

private lemma kyFanNorm_min_rank (M : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    kyFanNorm M (min k M.rank) = kyFanNorm M k := by
  rw [kyFanNorm_def, kyFanNorm_def, Matrix.rank_eq_finrank_range_toEuclideanLin]
  exact LinearMap.kyFanSum_min_finrank_range (toEuclideanLin M) k

private lemma telescoping_diff_sum (σ : Fin n → ℝ) (r : Fin n) :
    let σ' : ℕ → ℝ := fun j ↦ if hj : j < n then σ ⟨j, hj⟩ else 0
    (∑ i : Fin n, if (r : ℕ) ≤ (i : ℕ) then σ' i - σ' (i + 1) else 0) = σ r := by
  intro σ'
  let f : ℕ → ℝ := fun i ↦ if (r : ℕ) ≤ i then σ' i - σ' (i + 1) else 0
  change (∑ i : Fin n, f i) = σ r
  rw [Fin.sum_univ_eq_sum_range f, ← Finset.sum_filter,
    show (Finset.range n).filter (fun i ↦ (r : ℕ) ≤ i) = Finset.Ico (r : ℕ) n by
      ext i; simp; omega, Finset.sum_Ico_eq_sum_range]
  simp_rw [add_assoc]
  rw [Finset.sum_range_sub' (fun x ↦ σ' ((r : ℕ) + x)) (n - (r : ℕ)), add_zero,
    Nat.add_sub_cancel' r.isLt.le]
  simp [σ', r.isLt]

end Helpers

/-! ### 2. Orthogonal Projection Discrepancy Values and Commutator Bounds -/

section OrthogonalProjectionBounds
variable {n : ℕ}

/-- Discrepancy values of an orthogonal projection (`IsStarProjection`) $P \in M_n(\mathbb{C})$:
$\boldsymbol{\delta}(P) =
\frac{1}{2} \mathbf{1}_{\min(2\,\mathrm{rank}(P),\, 2n - 2\,\mathrm{rank}(P))}$. -/
theorem discrepancyValues_of_isOrthogonalProjection {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : IsStarProjection P) : discrepancyValues P =
      (1 / 2 : ℝ) • indicatorVec n (min (2 * P.rank) (2 * n - 2 * P.rank)) := by
  obtain ⟨Q, hQ⟩ := starProjection_spectral_form hP
  have hPr : P.rank ≤ n := (rank_one_sub_starProjection hP).1
  let r : ℕ := P.rank
  let d : Fin n → ℝ := fun i ↦ if (i : ℕ) < r then 1 else 0
  have hd_anti : Antitone d := fun i j hij ↦ by
    dsimp only [d]; have := Fin.le_def.mp hij
    split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  have hP_eq : P = Q.1 * diagonal (fun i : Fin n ↦ (d i : ℂ)) * Q.1ᴴ := by
    convert hQ using 4; ext i; dsimp [d, r]; split_ifs <;> simp
  change discrepancyValues P = (1 / 2 : ℝ) • indicatorVec n (min (2 * r) (2 * n - 2 * r))
  rw [hP_eq, discrepancyValues_unitary_conj]; ext i
  rw [discrepancyValues_diagonal_of_antitone hd_anti i, Pi.smul_apply, smul_eq_mul,
    indicatorVec_apply]
  by_cases hi : (i : ℕ) / 2 < n / 2
  · simp only [hi, ↓reduceIte, d]
    by_cases hq : (i : ℕ) < min (2 * r) (2 * n - 2 * r)
    · have h1 : (i : ℕ) / 2 < r := by omega
      have h2 : ¬ n - 1 - (i : ℕ) / 2 < r := by omega
      simp [hq, h1, h2]
    · simp only [hq, ↓reduceIte, mul_zero]
      by_cases h1 : (i : ℕ) / 2 < r
      · have h2 : n - 1 - (i : ℕ) / 2 < r := by omega
        simp [h1, h2]
      · have h2 : ¬ n - 1 - (i : ℕ) / 2 < r := by omega
        simp [h1, h2]
  · have hnq : ¬ (i : ℕ) < min (2 * r) (2 * n - 2 * r) := by omega
    simp [hi, hnq]

/-- **Orthogonal projection commutator Ky Fan bound**: for any $A \in M_n(\mathbb{C})$ and any
orthogonal projection (`IsStarProjection`) $P \in M_n(\mathbb{C})$ with
$q = \min(2\,\mathrm{rank}(P),\, 2n - 2\,\mathrm{rank}(P))$,
$\|\lbrack A, P \rbrack\|_{(k)} = \|\lbrack A, P \rbrack\|_{(\min(q, k))} \le
\|A\|_{(\min(q, k))}^\delta = \sum_{i < \min(q, k)} \delta_i(A)$. -/
theorem kyFanNorm_commutator_isOrthogonalProjection_le (A : Matrix (Fin n) (Fin n) ℂ)
    {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsStarProjection P) (k : ℕ) :
    let q := min (2 * P.rank) (2 * n - 2 * P.rank)
    kyFanNorm ⁅A, P⁆ k = kyFanNorm ⁅A, P⁆ (min q k) ∧
      kyFanNorm ⁅A, P⁆ (min q k) ≤ discrepancyNorm A (min q k) ∧
      discrepancyNorm A (min q k) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < min q k), discrepancyValues A i := by
  intro q
  obtain ⟨hPP, hPh⟩ := isStarProjection_iff'.mp hP
  rw [star_eq_conjTranspose] at hPh
  obtain ⟨hPr, h1Pr⟩ := rank_one_sub_starProjection hP
  have hrank_two (Q : Matrix (Fin n) (Fin n) ℂ) : ⁅A, Q⁆.rank ≤ 2 * Q.rank := by
    rw [Ring.lie_def, sub_eq_add_neg]
    calc (A * Q + -(Q * A)).rank ≤ (A * Q).rank + (-(Q * A)).rank := Matrix.rank_add_le _ _
      _ = (A * Q).rank + (Q * A).rank := by rw [Matrix.rank_neg]
      _ ≤ Q.rank + Q.rank := add_le_add (Matrix.rank_mul_le_right A Q)
          (Matrix.rank_mul_le_left Q A)
      _ = 2 * Q.rank := by ring
  have hrank_le : ⁅A, P⁆.rank ≤ q := by
    refine le_min (hrank_two P) ?_
    have hcomm : ⁅A, P⁆ = -⁅A, 1 - P⁆ := by
      rw [Ring.lie_def, Ring.lie_def, mul_sub, sub_mul, mul_one, one_mul]; abel
    rw [hcomm, Matrix.rank_neg]
    exact (hrank_two (1 - P)).trans_eq (by rw [h1Pr]; omega)
  have hkf_eq : kyFanNorm ⁅A, P⁆ k = kyFanNorm ⁅A, P⁆ (min q k) := by
    rw [← kyFanNorm_min_rank ⁅A, P⁆ k, ← kyFanNorm_min_rank ⁅A, P⁆ (min q k)]; congr 1; omega
  have hqn : q ≤ n := by dsimp [q]; omega
  refine ⟨hkf_eq, ?_, ?_⟩
  · let U : Matrix (Fin n) (Fin n) ℂ := 1 - (2 : ℂ) • P
    have hUh : Uᴴ = U := by
      simp only [U, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hPh, RCLike.star_def,
        map_ofNat]
    have hUU : U * U = 1 := by
      simp only [U, mul_sub, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hPP]
      ext i j; simp; ring
    have hU_mem : U ∈ unitaryGroup (Fin n) ℂ := by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hUh, hUU]
    obtain ⟨⟨α, hα⟩, _⟩ := isLeast_kyFanNorm_sub_smul (k := min q k) A
    rw [← hα]; dsimp only
    have hid : (2 : ℂ) • ⁅A, P⁆ = U * ((A - α • 1) - U * (A - α • 1) * Uᴴ) := by
      rw [hUh, mul_sub, show U * (U * (A - α • 1) * U) = (A - α • 1) * U by
        calc U * (U * (A - α • 1) * U) = ((U * U) * (A - α • 1)) * U := by
              simp only [Matrix.mul_assoc]
          _ = (A - α • 1) * U := by rw [hUU, one_mul]]
      rw [show U * (A - α • 1) - (A - α • 1) * U = U * A - A * U by
        simpa [Ring.lie_def] using lie_sub_smul_one_right U A α]
      simp only [U, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
        Ring.lie_def, smul_sub]; abel
    have hkfU : kyFanNorm (U * (A - α • 1) * Uᴴ) (min q k) = kyFanNorm (A - α • 1) (min q k) := by
      rw [hUh]
      exact (kyFanNorm_mul_unitary (U * (A - α • 1)) ⟨U, hU_mem⟩ (min q k)).trans
        (kyFanNorm_unitary_mul ⟨U, hU_mem⟩ (A - α • 1) (min q k))
    have hkf2 := kyFanNorm_add_le (A - α • 1) (-(U * (A - α • 1) * Uᴴ)) (min q k)
    rw [← sub_eq_add_neg, kyFanNorm_neg, hkfU] at hkf2
    have hnorm : 2 * kyFanNorm ⁅A, P⁆ (min q k) ≤ 2 * kyFanNorm (A - α • 1) (min q k) := by
      calc 2 * kyFanNorm ⁅A, P⁆ (min q k)
          = kyFanNorm ((2 : ℂ) • ⁅A, P⁆) (min q k) := by rw [kyFanNorm_smul]; norm_num
        _ = kyFanNorm ((A - α • 1) - U * (A - α • 1) * Uᴴ) (min q k) := by
            rw [hid, show U * ((A - α • 1) - U * (A - α • 1) * Uᴴ) =
              (⟨U, hU_mem⟩ : unitaryGroup (Fin n) ℂ).1 * ((A - α • 1) - U * (A - α • 1) * Uᴴ)
              from rfl, kyFanNorm_unitary_mul]
        _ ≤ 2 * kyFanNorm (A - α • 1) (min q k) := by linarith
    linarith
  · have hmin_n : min q k ≤ n := (min_le_left q k).trans hqn
    rw [← prefixSum_discrepancyValues A hmin_n, prefixSum_eq_sum_fin_ite _ hmin_n,
      ← Finset.sum_filter]

/-- **Weak majorization commutator bound for orthogonal projections**: for any
$A \in M_n(\mathbb{C})$ and any orthogonal projection (`IsStarProjection`) $P \in M_n(\mathbb{C})$,
$\boldsymbol{\sigma}(\lbrack A, P \rbrack) \prec_w 2 \boldsymbol{\delta}(A) \boldsymbol{\delta}(P)$.
-/
theorem isWeaklyMajorizedBy_singularValuesVec_commutator_isOrthogonalProjection
    (A : Matrix (Fin n) (Fin n) ℂ) {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : IsStarProjection P) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec ⁅A, P⁆)
      ((2 : ℝ) • (discrepancyValues A * discrepancyValues P)) := by
  let q := min (2 * P.rank) (2 * n - 2 * P.rank)
  have hPr : P.rank ≤ n := (rank_one_sub_starProjection hP).1
  have hqn : q ≤ n := by dsimp [q]; omega
  rw [show (2 : ℝ) • (discrepancyValues A * discrepancyValues P) =
      discrepancyValues A * indicatorVec n q by
    rw [discrepancyValues_of_isOrthogonalProjection hP]
    ext i; simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring]
  refine ⟨antitone_singularValuesVec _, fun _ _ hij ↦ mul_le_mul
      (antitone_discrepancyValues A hij) (antitone_indicatorVec n q hij)
      (indicatorVec_nonneg n q _) (discrepancyValues_nonneg A _),
    singularValuesVec_nonneg _, fun i ↦ mul_nonneg (discrepancyValues_nonneg A i)
      (indicatorVec_nonneg n q i), fun k ↦ ?_⟩
  obtain ⟨hkf, hle, _⟩ := kyFanNorm_commutator_isOrthogonalProjection_le A hP k
  rw [← kyFanNorm_eq_prefixSum_singularValuesVec, hkf]
  refine hle.trans_eq ?_
  have hmin_n : min q k ≤ n := (min_le_left q k).trans hqn
  rw [← prefixSum_discrepancyValues A hmin_n, prefixSum_eq_sum_fin_ite _ hmin_n,
    ← TauCeti.prefixSum_min k, prefixSum_eq_sum_fin_ite _ (min_le_right k n)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.mul_apply, indicatorVec_apply]
  by_cases hi1 : (i : ℕ) < min q k <;> by_cases hi2 : (i : ℕ) < min k n <;>
    by_cases hi3 : (i : ℕ) < q <;> simp only [hi1, hi2, hi3, ↓reduceIte, mul_one, mul_zero] <;>
    (exfalso; omega)

end OrthogonalProjectionBounds

/-! ### 3. Hermitian Decomposition Lemma and Source Notes -/

section HermitianDecomposition
variable {n : ℕ}

/-- **Source note (`n = 1`)**: at $n = 1$, no matrix $X_0 \in M_1(\mathbb{C})$ satisfies
$\boldsymbol{\delta}(X_0) = \mathbf{1}_1$. -/
theorem not_exists_hermitian_discrepancy_decomposition_fin_one :
    ¬ ∃ X₀ : Matrix (Fin 1) (Fin 1) ℂ, discrepancyValues X₀ = indicatorVec 1 1 := by
  rintro ⟨X₀, hX₀⟩
  exact Set.eq_empty_iff_forall_notMem.mp unitDiscrepancyRankSet_one_one_eq_empty X₀
    ((mem_unitDiscrepancyRankSet_iff).mpr hX₀)

/-- **Source note (`Y = I + O` shift)**: on $A = \mathrm{diag}(3, 2, 0) \in M_3(\mathbb{C})$,
the literal $I + O$ shift $Y = \mathrm{diag}(1, 4/3, 1)$ satisfies
$\delta_0(Y) = 1/6 \ne 0$, and more generally $\boldsymbol{\delta}(I_3 + \mathrm{diag}(0, c, 0))
\ne 0$ for every $c \ne 0$. -/
theorem not_discrepancyValues_add_center_fin_three :
    let A : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![(3 : ℂ), 2, 0]
    let Y : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![(1 : ℂ), 4 / 3, 1]
    A = (3 / 2 : ℂ) • diagonal ![(1 : ℂ), 0, -1] + (3 / 2 : ℂ) • Y ∧
      discrepancyValues Y ⟨0, by decide⟩ = 1 / 6 ∧ discrepancyValues Y ≠ 0 ∧
      ∀ c : ℂ, c ≠ 0 → discrepancyValues (1 + diagonal ![0, c, 0]) ≠ 0 := by
  intro A Y
  have hdecomp : A = (3 / 2 : ℂ) • diagonal ![(1 : ℂ), 0, -1] + (3 / 2 : ℂ) • Y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Y]; ring
  have hd_anti : Antitone ![(4 / 3 : ℝ), 1, 1] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
  let P : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
  have hP : P ∈ unitaryGroup (Fin 3) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_three]
  have hconj : (⟨P, hP⟩ : unitaryGroup (Fin 3) ℂ).1 *
      diagonal (fun i : Fin 3 ↦ (![(4 / 3 : ℝ), 1, 1] i : ℂ)) *
      (⟨P, hP⟩ : unitaryGroup (Fin 3) ℂ).1ᴴ = Y := by
    change P * diagonal (fun i : Fin 3 ↦ (![(4 / 3 : ℝ), 1, 1] i : ℂ)) * Pᴴ = Y
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Y, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have hY0 : discrepancyValues Y ⟨0, by decide⟩ = 1 / 6 := by
    rw [← hconj, discrepancyValues_unitary_conj, discrepancyValues_diagonal_of_antitone hd_anti]
    norm_num
  refine ⟨hdecomp, hY0, fun h ↦ by
    have := congr_fun h ⟨0, by decide⟩; rw [hY0] at this; norm_num at this,
    fun c hc hzero ↦ ?_⟩
  obtain ⟨α, hα⟩ := (discrepancyValues_eq_zero_iff).mp hzero
  have h00 := congr_fun (congr_fun hα 0) 0
  have h11 := congr_fun (congr_fun hα 1) 1
  simp only [Matrix.add_apply, Matrix.one_apply, diagonal_apply, ↓reduceIte, Matrix.smul_apply,
    smul_eq_mul, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at h00 h11
  exact hc (by linear_combination h11 - h00)

private lemma hermitian_decomposition_data {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hn : 2 ≤ n) :
    ∃ (ω : ℂ) (β : Fin n → ℝ) (X : Fin n → Matrix (Fin n) (Fin n) ℂ)
      (P₁ P₂ : Fin (n / 2) → Matrix (Fin n) (Fin n) ℂ) (c : Fin (n / 2) → ℝ),
      (∀ i, 0 ≤ β i) ∧ (∀ i : Fin n, (i : ℕ) % 2 = 0 → β i = 0) ∧
      (∀ k : Fin n, (∑ i : Fin n, if (k : ℕ) ≤ (i : ℕ) then β i else 0) =
        discrepancyValues A k) ∧
      (∀ i : Fin n, discrepancyValues (X i) = indicatorVec n ((i : ℕ) + 1)) ∧
      (A = ω • 1 + ∑ i : Fin n, (β i : ℂ) • X i) ∧
      (∑ i : Fin n, β i • discrepancyValues (X i) = discrepancyValues A) ∧
      (∀ r : Fin (n / 2), IsStarProjection (P₁ r) ∧ IsStarProjection (P₂ r) ∧
        discrepancyValues (P₁ r) = (1 / 2 : ℝ) • indicatorVec n (2 * (r : ℕ) + 2) ∧
        discrepancyValues (P₂ r) = (1 / 2 : ℝ) • indicatorVec n (2 * (r : ℕ) + 2) ∧
        |c r| ≤ 1 ∧
        X ⟨2 * (r : ℕ) + 1,
            by have := (Nat.mul_le_mul_left 2 r.isLt).trans (Nat.mul_div_le n 2); omega⟩ =
          (((1 + c r) / 2 : ℝ) : ℂ) • ((2 : ℂ) • P₂ r - 1) +
            (((1 - c r) / 2 : ℝ) : ℂ) • ((2 : ℂ) • P₁ r - 1)) := by
  obtain ⟨Q, hQ⟩ := exists_unitary_conj_diagonal_eigVal hA
  have hQ1 : Q.1 * Q.1ᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self Q
  let μ : Fin n → ℝ := eigVal hA
  have hμ_anti : Antitone μ := antitone_eigVal hA
  let d' : ℕ → ℝ := fun r ↦
    if hr : r < n / 2 then (μ ⟨r, by omega⟩ - μ ⟨n - 1 - r, by omega⟩) / 2 else 0
  let α' : ℕ → ℝ := fun r ↦
    if hr : r < n / 2 then (μ ⟨r, by omega⟩ + μ ⟨n - 1 - r, by omega⟩) / 2
    else μ ⟨n / 2, by omega⟩
  let cNat : ℕ → ℝ := fun r ↦
    if d' r - d' (r + 1) = 0 then 0 else (α' (r + 1) - α' r) / (d' r - d' (r + 1))
  have hc_abs (r : ℕ) (hr : r < n / 2) :
      |cNat r| ≤ 1 ∧ (d' r - d' (r + 1)) * cNat r = α' (r + 1) - α' r := by
    have hdiff_le : |α' (r + 1) - α' r| ≤ d' r - d' (r + 1) := by
      by_cases hr1 : r + 1 < n / 2
      · have h1 := hμ_anti (Fin.mk_le_mk.mpr (by omega : r ≤ r + 1) :
            (⟨r, by omega⟩ : Fin n) ≤ ⟨r + 1, by omega⟩)
        have h2 := hμ_anti (Fin.mk_le_mk.mpr (by omega : n - 2 - r ≤ n - 1 - r) :
            (⟨n - 2 - r, by omega⟩ : Fin n) ≤ ⟨n - 1 - r, by omega⟩)
        have heq : (⟨n - 1 - (r + 1), by omega⟩ : Fin n) = ⟨n - 2 - r, by omega⟩ := by
          ext; dsimp; omega
        rw [show d' r - d' (r + 1) = ((μ ⟨r, by omega⟩ - μ ⟨r + 1, by omega⟩) +
            (μ ⟨n - 2 - r, by omega⟩ - μ ⟨n - 1 - r, by omega⟩)) / 2 by
          simp only [d', hr, hr1, ↓reduceDIte]; rw [heq]; ring,
          show α' (r + 1) - α' r = ((μ ⟨n - 2 - r, by omega⟩ - μ ⟨n - 1 - r, by omega⟩) -
            (μ ⟨r, by omega⟩ - μ ⟨r + 1, by omega⟩)) / 2 by
          simp only [α', hr, hr1, ↓reduceDIte]; rw [heq]; ring, abs_le]
        constructor <;> linarith
      · have h1 := hμ_anti (Fin.mk_le_mk.mpr (by omega : r ≤ n / 2) :
            (⟨r, by omega⟩ : Fin n) ≤ ⟨n / 2, by omega⟩)
        have h2 := hμ_anti (Fin.mk_le_mk.mpr (by omega : n / 2 ≤ n - 1 - r) :
            (⟨n / 2, by omega⟩ : Fin n) ≤ ⟨n - 1 - r, by omega⟩)
        rw [show d' r - d' (r + 1) = ((μ ⟨r, by omega⟩ - μ ⟨n / 2, by omega⟩) +
            (μ ⟨n / 2, by omega⟩ - μ ⟨n - 1 - r, by omega⟩)) / 2 by
          simp only [d', hr, hr1, ↓reduceDIte, sub_zero]; ring,
          show α' (r + 1) - α' r = ((μ ⟨n / 2, by omega⟩ - μ ⟨n - 1 - r, by omega⟩) -
            (μ ⟨r, by omega⟩ - μ ⟨n / 2, by omega⟩)) / 2 by
          simp only [α', hr, hr1, ↓reduceDIte]; ring, abs_le]
        constructor <;> linarith
    dsimp only [cNat]; split_ifs with h0
    · rw [h0, abs_zero, zero_mul]; rw [h0] at hdiff_le
      exact ⟨zero_le_one, (abs_eq_zero.mp (le_antisymm hdiff_le (abs_nonneg _))).symm⟩
    · have hpos : 0 < d' r - d' (r + 1) :=
        lt_of_le_of_ne ((abs_nonneg _).trans hdiff_le) (Ne.symm h0)
      rw [abs_div, abs_of_pos hpos, div_le_one hpos, mul_div_cancel₀ _ h0]
      exact ⟨hdiff_le, rfl⟩
  let δ' : ℕ → ℝ := fun k ↦ if hk : k < n then discrepancyValues A ⟨k, hk⟩ else 0
  have hδ'_eq (k : ℕ) : δ' k = d' (k / 2) := by
    dsimp only [δ', d']; split_ifs with hk hhalf
    · rw [discrepancyValues_of_isHermitian hA]; simp [hhalf, μ, eigVal_apply]
    · rw [discrepancyValues_of_isHermitian hA]; simp [hhalf]
    · exfalso; omega
    · rfl
  let β : Fin n → ℝ := fun i ↦ δ' i - δ' ((i : ℕ) + 1)
  have hβ_nn (i : Fin n) : 0 ≤ β i := by
    dsimp only [β, δ']; split_ifs with h1 h2
    · exact sub_nonneg.mpr (antitone_discrepancyValues A (Fin.mk_le_mk.mpr (Nat.le_succ _)))
    · rw [sub_zero]; exact discrepancyValues_nonneg A _
    · exact absurd i.isLt h1
    · rw [sub_self]
  have hβ_even (i : Fin n) (heven : (i : ℕ) % 2 = 0) : β i = 0 := by
    dsimp only [β]; rw [hδ'_eq, hδ'_eq, show ((i : ℕ) + 1) / 2 = (i : ℕ) / 2 by omega, sub_self]
  have hβ_odd (r : Fin (n / 2)) :
      β ⟨2 * (r : ℕ) + 1,
          by have := (Nat.mul_le_mul_left 2 r.isLt).trans (Nat.mul_div_le n 2); omega⟩ =
        d' r - d' ((r : ℕ) + 1) := by
    dsimp only [β]
    rw [hδ'_eq, hδ'_eq, show (2 * (r : ℕ) + 1) / 2 = r by rw [Nat.mul_add_div zero_lt_two]; simp,
      show (2 * (r : ℕ) + 1 + 1) / 2 = (r : ℕ) + 1 by
        rw [show 2 * (r : ℕ) + 1 + 1 = 2 * ((r : ℕ) + 1) by omega, Nat.mul_div_right _ zero_lt_two]]
  let P₁ : Fin (n / 2) → Matrix (Fin n) (Fin n) ℂ := fun r ↦
    Q.1 * diagonal (fun j : Fin n ↦ if (j : ℕ) < (r : ℕ) + 1 then (1 : ℂ) else 0) * Q.1ᴴ
  let P₂ : Fin (n / 2) → Matrix (Fin n) (Fin n) ℂ := fun r ↦
    Q.1 * diagonal (fun j : Fin n ↦ if (j : ℕ) < n - 1 - (r : ℕ) then (1 : ℂ) else 0) * Q.1ᴴ
  let xNat : ℕ → ℕ → ℝ := fun r k ↦
    if k ≤ r then 1 else if n - 1 - r ≤ k then -1 else cNat r
  let X_odd (r : Fin (n / 2)) : Matrix (Fin n) (Fin n) ℂ :=
    (((1 + cNat r) / 2 : ℝ) : ℂ) • ((2 : ℂ) • P₂ r - 1) +
      (((1 - cNat r) / 2 : ℝ) : ℂ) • ((2 : ℂ) • P₁ r - 1)
  let X_even (i : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
    Classical.choose (tracelessPartialIsometrySet_nonempty_iff.mpr (Or.inr ⟨hn, i.isLt⟩))
  have hX_even_mem (i : Fin n) : X_even i ∈ tracelessPartialIsometrySet n ((i : ℕ) + 1) :=
    Classical.choose_spec (tracelessPartialIsometrySet_nonempty_iff.mpr (Or.inr ⟨hn, i.isLt⟩))
  let X : Fin n → Matrix (Fin n) (Fin n) ℂ := fun i ↦
    if h : (i : ℕ) % 2 = 1 then
      X_odd ⟨(i : ℕ) / 2, by
        let qn := n / 2; have := Nat.div_add_mod n 2; have := Nat.mod_lt n zero_lt_two
        have := Nat.div_add_mod (i : ℕ) 2; have := i.isLt
        exact Nat.div_lt_of_lt_mul (by omega)⟩
    else X_even i
  have hX_odd_diag (r : Fin (n / 2)) :
      X_odd r = Q.1 * diagonal (fun j : Fin n ↦ (xNat r j : ℂ)) * Q.1ᴴ := by
    let D₁ : Matrix (Fin n) (Fin n) ℂ :=
      diagonal fun j : Fin n ↦ if (j : ℕ) < (r : ℕ) + 1 then 1 else 0
    let D₂ : Matrix (Fin n) (Fin n) ℂ :=
      diagonal fun j : Fin n ↦ if (j : ℕ) < n - 1 - (r : ℕ) then 1 else 0
    have hpull (z : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
        z • (Q.1 * M * Q.1ᴴ) = Q.1 * (z • M) * Q.1ᴴ := by
      rw [mul_smul_comm, smul_mul_assoc]
    have h1 : (2 : ℂ) • P₁ r - 1 = Q.1 * ((2 : ℂ) • D₁ - 1) * Q.1ᴴ := by
      simp only [P₁, D₁, sub_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm, hQ1]
    have h2 : (2 : ℂ) • P₂ r - 1 = Q.1 * ((2 : ℂ) • D₂ - 1) * Q.1ᴴ := by
      simp only [P₂, D₂, sub_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm, hQ1]
    dsimp only [X_odd]; rw [h1, h2, hpull, hpull, ← add_mul, ← mul_add]
    congr 2; ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, D₁, D₂,
      diagonal_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, xNat]; have hrn := r.isLt
      by_cases ha1 : (a : ℕ) ≤ (r : ℕ)
      · have hlt1 : (a : ℕ) < (r : ℕ) + 1 := by omega
        have hlt2 : (a : ℕ) < n - 1 - (r : ℕ) := by omega
        simp [ha1, hlt1, hlt2]; ring
      · by_cases ha2 : n - 1 - (r : ℕ) ≤ (a : ℕ)
        · have hlt1 : ¬ (a : ℕ) < (r : ℕ) + 1 := by omega
          have hlt2 : ¬ (a : ℕ) < n - 1 - (r : ℕ) := by omega
          simp [ha1, ha2, hlt1, hlt2]; ring
        · have hlt1 : ¬ (a : ℕ) < (r : ℕ) + 1 := by omega
          have hlt2 : (a : ℕ) < n - 1 - (r : ℕ) := by omega
          simp [ha1, ha2, hlt1, hlt2]; ring
    · simp [hab]
  have hX_disc (i : Fin n) : discrepancyValues (X i) = indicatorVec n ((i : ℕ) + 1) := by
    dsimp only [X]; split_ifs with hpar
    · let qi := (i : ℕ) / 2
      have hi_lt : qi < n / 2 := by
        let qn := n / 2; have := Nat.div_add_mod n 2; have := Nat.mod_lt n zero_lt_two
        have := Nat.div_add_mod (i : ℕ) 2; have := i.isLt
        exact Nat.div_lt_of_lt_mul (by omega)
      let r : Fin (n / 2) := ⟨qi, hi_lt⟩
      have hcr := abs_le.mp (hc_abs r r.isLt).1
      let x : Fin n → ℝ := fun j ↦ xNat r j
      have hx_anti : Antitone x := fun a b hab ↦ by
        dsimp only [x, xNat]; have hrn := r.isLt; have hab' := Fin.le_def.mp hab
        by_cases ha1 : (a : ℕ) ≤ (r : ℕ) <;> by_cases ha2 : n - 1 - (r : ℕ) ≤ (a : ℕ) <;>
          by_cases hb1 : (b : ℕ) ≤ (r : ℕ) <;> by_cases hb2 : n - 1 - (r : ℕ) ≤ (b : ℕ) <;>
          simp only [ha1, ha2, hb1, hb2, ↓reduceIte] <;>
          first | exact le_rfl | linarith
      rw [hX_odd_diag r, discrepancyValues_unitary_conj]; ext j
      rw [discrepancyValues_diagonal_of_antitone hx_anti j, indicatorVec_apply]
      have hrn := r.isLt
      rw [show (i : ℕ) + 1 = 2 * (r : ℕ) + 2 by
        dsimp [r, qi]; have := Nat.div_add_mod (i : ℕ) 2; omega]
      by_cases hj : (j : ℕ) / 2 < n / 2
      · simp only [hj, ↓reduceIte, x, xNat]
        by_cases hjr : (j : ℕ) < 2 * (r : ℕ) + 2
        · have h1 : (j : ℕ) / 2 ≤ (r : ℕ) := by omega
          have h2 : ¬ n - 1 - (j : ℕ) / 2 ≤ (r : ℕ) := by omega
          have h3 : n - 1 - (r : ℕ) ≤ n - 1 - (j : ℕ) / 2 := by omega
          simp [hjr, h1, h2, h3]
        · have h1 : ¬ (j : ℕ) / 2 ≤ (r : ℕ) := by omega
          have h2 : ¬ n - 1 - (r : ℕ) ≤ (j : ℕ) / 2 := by omega
          have h3 : ¬ n - 1 - (j : ℕ) / 2 ≤ (r : ℕ) := by omega
          have h4 : ¬ n - 1 - (r : ℕ) ≤ n - 1 - (j : ℕ) / 2 := by omega
          simp [hjr, h1, h2, h3, h4]
      · have h5 : ¬ (j : ℕ) < 2 * (r : ℕ) + 2 := by omega
        simp [hj, h5]
    · exact (mem_unitDiscrepancyRankSet_iff).mp
        (tracelessPartialIsometrySet_subset_unitDiscrepancyRankSet n ((i : ℕ) + 1) (hX_even_mem i))
  have hsumA : A = (α' 0 : ℂ) • 1 + ∑ i : Fin n, (β i : ℂ) • X i := by
    have hsum_odd : ∑ i : Fin n, (β i : ℂ) • X i =
        ∑ r : Fin (n / 2), ((d' r - d' ((r : ℕ) + 1) : ℝ) : ℂ) • X_odd r := by
      let f : Fin n → Matrix (Fin n) (Fin n) ℂ := fun i ↦ (β i : ℂ) • X i
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun i : Fin n ↦
          (i : ℕ) % 2 = 1)) (fun i _ hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact show (β i : ℂ) • X i = 0 by
          rw [hβ_even i (by omega), Complex.ofReal_zero, zero_smul])]
      refine (Finset.sum_bij (s := (Finset.univ : Finset (Fin (n / 2))))
        (fun r _ ↦ (⟨2 * (r : ℕ) + 1,
          by have := (Nat.mul_le_mul_left 2 r.isLt).trans (Nat.mul_div_le n 2); omega⟩ : Fin n))
        (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun r₁ _ r₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun i hi ↦ ?_) (fun r _ ↦ ?_)).symm
      · have hmod := (Finset.mem_filter.mp hi).2
        let qi := (i : ℕ) / 2
        have hlt : qi < n / 2 := by
          let qn := n / 2; have := Nat.div_add_mod n 2; have := Nat.mod_lt n zero_lt_two
          have := Nat.div_add_mod (i : ℕ) 2; have := i.isLt
          exact Nat.div_lt_of_lt_mul (by omega)
        exact ⟨⟨qi, hlt⟩, Finset.mem_univ _, Fin.ext (by
          dsimp [qi]; have := Nat.div_add_mod (i : ℕ) 2; omega)⟩
      · have hmod : (2 * (r : ℕ) + 1) % 2 = 1 := by omega
        have hdiv : (2 * (r : ℕ) + 1) / 2 = (r : ℕ) := by rw [Nat.mul_add_div zero_lt_two]; simp
        have hX_eq : X ⟨2 * (r : ℕ) + 1,
            by have := (Nat.mul_le_mul_left 2 r.isLt).trans (Nat.mul_div_le n 2); omega⟩ =
            X_odd r := by
          simp only [X, hmod, ↓reduceDIte]; congr 1; ext; exact hdiv
        exact show ((d' r - d' ((r : ℕ) + 1) : ℝ) : ℂ) • X_odd r =
            f ⟨2 * (r : ℕ) + 1, _⟩ by
          dsimp only [f]; rw [hX_eq, hβ_odd r]
    have hdiag_sum : (α' 0 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
        ∑ r : Fin (n / 2), ((d' r - d' ((r : ℕ) + 1) : ℝ) : ℂ) •
          diagonal (fun j : Fin n ↦ (xNat r j : ℂ)) =
        diagonal (fun j : Fin n ↦ (μ j : ℂ)) := by
      ext a b
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply,
        diagonal_apply, smul_eq_mul]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, mul_one]; norm_cast
        rw [Fin.sum_univ_eq_sum_range (f := fun r ↦ (d' r - d' (r + 1)) * xNat r a)]
        have h1_gen (k : ℕ) (hk1 : k ≤ n / 2) (hk2 : k ≤ (a : ℕ)) (hk3 : k ≤ n - 1 - (a : ℕ)) :
            ∑ r ∈ Finset.range k, (d' r - d' (r + 1)) * xNat r a = α' k - α' 0 := by
          calc ∑ r ∈ Finset.range k, (d' r - d' (r + 1)) * xNat r a
              = ∑ r ∈ Finset.range k, (d' r - d' (r + 1)) * cNat r :=
                Finset.sum_congr rfl fun r hr ↦ by
                  have hlt := Finset.mem_range.mp hr
                  have hc1 : ¬ (a : ℕ) ≤ r := by omega
                  have hc2 : ¬ n - 1 - r ≤ (a : ℕ) := by omega
                  simp only [xNat, hc1, hc2, ↓reduceIte]
            _ = ∑ r ∈ Finset.range k, (α' (r + 1) - α' r) :=
                Finset.sum_congr rfl fun r hr ↦ (hc_abs r ((Finset.mem_range.mp hr).trans_le hk1)).2
            _ = α' k - α' 0 := Finset.sum_range_sub α' k
        have hd_end (k : ℕ) (hk : k ≤ n / 2) :
            ∑ r ∈ Finset.Ico k (n / 2), (d' r - d' (r + 1)) = d' k := by
          rw [Finset.sum_Ico_eq_sum_range]; simp_rw [add_assoc]
          rw [Finset.sum_range_sub' (fun t ↦ d' (k + t)) (n / 2 - k), add_zero,
            Nat.add_sub_cancel' hk, show d' (n / 2) = 0 by simp [d'], sub_zero]
        by_cases ha1 : (a : ℕ) < n / 2
        · rw [← Finset.sum_range_add_sum_Ico _ ha1.le, h1_gen a ha1.le le_rfl (by omega)]
          have h2 : ∑ r ∈ Finset.Ico (a : ℕ) (n / 2), (d' r - d' (r + 1)) * xNat r a = d' a := by
            rw [← hd_end a ha1.le]
            exact Finset.sum_congr rfl fun r hr ↦ by
              simp only [xNat, (Finset.mem_Ico.mp hr).1, ↓reduceIte, mul_one]
          rw [h2]; dsimp only [α', d']; simp only [ha1, ↓reduceDIte]; ring
        · by_cases ha2 : n % 2 = 1 ∧ (a : ℕ) = n / 2
          · rw [h1_gen (n / 2) le_rfl (by omega) (by omega)]
            dsimp only [α']; simp only [lt_irrefl, ↓reduceDIte]
            rw [show (⟨n / 2, by omega⟩ : Fin n) = a by ext; exact ha2.2.symm]; ring
          · have ha_lt := a.isLt; let a' := n - 1 - (a : ℕ)
            have ha'_lt : a' < n / 2 := by dsimp [a']; omega
            rw [← Finset.sum_range_add_sum_Ico _ ha'_lt.le,
              h1_gen a' ha'_lt.le (by dsimp [a']; omega) le_rfl]
            have h2 : ∑ r ∈ Finset.Ico a' (n / 2), (d' r - d' (r + 1)) * xNat r a = -d' a' := by
              rw [← hd_end a' ha'_lt.le, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              have hge := (Finset.mem_Ico.mp hr).1; have hlt := (Finset.mem_Ico.mp hr).2
              have hc1 : ¬ (a : ℕ) ≤ r := by omega
              have hc2 : n - 1 - r ≤ (a : ℕ) := by dsimp [a'] at hge; omega
              simp only [xNat, hc1, hc2, ↓reduceIte, mul_neg, mul_one]
            rw [h2]; dsimp only [α', d']; simp only [ha'_lt, ↓reduceDIte]
            rw [show (⟨n - 1 - a', by omega⟩ : Fin n) = a by ext; dsimp [a']; omega]; ring
      · simp [hab]
    rw [hsum_odd]
    calc A = Q.1 * diagonal (fun j : Fin n ↦ (μ j : ℂ)) * Q.1ᴴ := hQ
      _ = Q.1 * ((α' 0 : ℂ) • 1 + ∑ r : Fin (n / 2), ((d' r - d' ((r : ℕ) + 1) : ℝ) : ℂ) •
            diagonal (fun j : Fin n ↦ (xNat r j : ℂ))) * Q.1ᴴ := by rw [hdiag_sum]
      _ = (α' 0 : ℂ) • 1 + ∑ r : Fin (n / 2), ((d' r - d' ((r : ℕ) + 1) : ℝ) : ℂ) • X_odd r := by
          simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
            mul_smul_comm, mul_one, hQ1]
          congr 1; exact Finset.sum_congr rfl fun r _ ↦ by rw [hX_odd_diag r]
  refine ⟨(α' 0 : ℂ), β, X, P₁, P₂, fun r ↦ cNat r, hβ_nn, hβ_even,
    fun k ↦ telescoping_diff_sum (discrepancyValues A) k, hX_disc, hsumA, ?_, fun r ↦ ?_⟩
  · ext r; rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, hX_disc, indicatorVec_apply]
    exact (Finset.sum_congr rfl fun i _ ↦ by
      by_cases hri : (r : ℕ) ≤ (i : ℕ) <;> simp [β, δ', hri]).trans
      (telescoping_diff_sum (discrepancyValues A) r)
  · have hr := r.isLt
    have hp₁ := isStarProjection_conj_prefix Q (show (r : ℕ) + 1 ≤ n by omega)
    have hp₂ := isStarProjection_conj_prefix Q (show n - 1 - (r : ℕ) ≤ n by omega)
    refine ⟨hp₁.1, hp₂.1, ?_, ?_, (hc_abs r hr).1, ?_⟩
    · rw [discrepancyValues_of_isOrthogonalProjection hp₁.1, hp₁.2]; congr 2; omega
    · rw [discrepancyValues_of_isOrthogonalProjection hp₂.1, hp₂.2]; congr 2; omega
    · have hmod : (2 * (r : ℕ) + 1) % 2 = 1 := by omega
      have hdiv : (2 * (r : ℕ) + 1) / 2 = (r : ℕ) := by rw [Nat.mul_add_div zero_lt_two]; simp
      simp only [X, hmod, ↓reduceDIte]; congr 1; ext; exact hdiv

/-- **Repaired Hermitian discrepancy decomposition**: for every Hermitian matrix
$A \in M_n(\mathbb{C})$ with $n \ne 1$, there exist $\omega \in \mathbb{C}$,
$Y \in M_n(\mathbb{C})$ with $\boldsymbol{\delta}(Y) = 0$, nonnegative weights $\beta_i \ge 0$, and
matrices $X_i \in M_n(\mathbb{C})$ with $\boldsymbol{\delta}(X_i) = \mathbf{1}_{i+1}$ such that
$\sum_{i \ge k} \beta_i = \delta_k(A)$, $A = \omega Y + \sum_i \beta_i X_i$, and
$\sum_i \beta_i \boldsymbol{\delta}(X_i) = \boldsymbol{\delta}(A)$. -/
theorem exists_hermitian_discrepancy_decomposition {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hn : n ≠ 1) :
    ∃ (ω : ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) (β : Fin n → ℝ)
      (X : Fin n → Matrix (Fin n) (Fin n) ℂ),
      discrepancyValues Y = 0 ∧ (∀ i, 0 ≤ β i) ∧
      (∀ k : Fin n, (∑ i : Fin n, if (k : ℕ) ≤ (i : ℕ) then β i else 0) =
        discrepancyValues A k) ∧
      (∀ i : Fin n, discrepancyValues (X i) = indicatorVec n ((i : ℕ) + 1)) ∧
      (A = ω • Y + ∑ i : Fin n, (β i : ℂ) • X i) ∧
      (∑ i : Fin n, β i • discrepancyValues (X i) = discrepancyValues A) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨0, 1, 0, 0, discrepancyValues_one, fun i ↦ Fin.elim0 i, fun k ↦ Fin.elim0 k,
      fun i ↦ Fin.elim0 i, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · obtain ⟨ω, β, X, _, _, _, hβ, _, htail, hXdisc, hsumA, hsumδ, _⟩ :=
      hermitian_decomposition_data hA (by omega)
    exact ⟨ω, 1, β, X, discrepancyValues_one, hβ, htail, hXdisc, hsumA, hsumδ⟩

end HermitianDecomposition

/-! ### 4. Theorem 5.9, Collinear Normal and Projection Corollaries, and Quadratic Bound -/

section MainTheoremsAndCorollaries
variable {n : ℕ}

/-- **Theorem 5.9**, left Hermitian form: for any Hermitian matrix
$A \in M_n(\mathbb{C})$ and any square matrix $B \in M_n(\mathbb{C})$,
$\boldsymbol{\sigma}(\lbrack A, B \rbrack) \prec_w 2 \boldsymbol{\delta}(A) \boldsymbol{\delta}(B)$.
-/
theorem isWeaklyMajorizedBy_singularValuesVec_commutator_of_isHermitian
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (B : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec ⁅A, B⁆)
      ((2 : ℝ) • (discrepancyValues A * discrepancyValues B)) := by
  have hanti_r : Antitone ((2 : ℝ) • (discrepancyValues A * discrepancyValues B)) :=
    fun _ _ hij ↦ mul_le_mul_of_nonneg_left (mul_le_mul (antitone_discrepancyValues A hij)
      (antitone_discrepancyValues B hij) (discrepancyValues_nonneg B _)
      (discrepancyValues_nonneg A _)) zero_le_two
  have hnn_r : 0 ≤ (2 : ℝ) • (discrepancyValues A * discrepancyValues B) := fun i ↦
    mul_nonneg zero_le_two
      (mul_nonneg (discrepancyValues_nonneg A i) (discrepancyValues_nonneg B i))
  rcases lt_or_ge n 2 with hn2 | hn2
  · have hcomm0 : ⁅A, B⁆ = 0 := by
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Subsingleton.elim _ _
      · have hn1 : n = 1 := by omega
        subst hn1; ext i j; fin_cases i; fin_cases j
        simp [Ring.lie_def, Matrix.mul_apply]; ring
    rw [hcomm0, singularValuesVec_zero]
    exact isWeaklyMajorizedBy_zero hanti_r hnn_r
  obtain ⟨ω, β, X, P₁, P₂, c, hβ, hβeven, _, hXdisc, hsumA, hsumδ, hodd⟩ :=
    hermitian_decomposition_data hA hn2
  have hcomm_neg : singularValuesVec ⁅A, B⁆ = singularValuesVec ⁅B, A⁆ := by
    rw [Ring.lie_def, Ring.lie_def, ← neg_sub (B * A)]
    simpa using singularValuesVec_smul (-1 : ℂ) (B * A - A * B)
  have hcomm_decomp : ⁅B, A⁆ = ∑ i : Fin n, (β i : ℂ) • ⁅B, X i⁆ := by
    rw [hsumA, Ring.lie_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
      Finset.mul_sum, Finset.sum_mul, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]
  have hterm (i : Fin n) :
      TauCeti.IsWeaklyMajorizedBy (singularValuesVec ((β i : ℂ) • ⁅B, X i⁆))
        (β i • ((2 : ℝ) • (discrepancyValues B * discrepancyValues (X i)))) := by
    by_cases hpar : (i : ℕ) % 2 = 0
    · rw [hβeven i hpar]
      simp only [Complex.ofReal_zero, zero_smul, singularValuesVec_zero]
      exact TauCeti.IsWeaklyMajorizedBy.refl antitone_const le_rfl
    · let qi := (i : ℕ) / 2
      have hlt : qi < n / 2 := by
        let qn := n / 2; have := Nat.div_add_mod n 2; have := Nat.mod_lt n zero_lt_two
        have := Nat.div_add_mod (i : ℕ) 2; have := i.isLt
        exact Nat.div_lt_of_lt_mul (by omega)
      let r : Fin (n / 2) := ⟨qi, hlt⟩
      have hieq : i = ⟨2 * (r : ℕ) + 1,
          by have := (Nat.mul_le_mul_left 2 r.isLt).trans (Nat.mul_div_le n 2); omega⟩ := by
        ext; dsimp [r, qi]; have := Nat.div_add_mod (i : ℕ) 2; omega
      obtain ⟨hP₁, hP₂, hdP₁, hdP₂, hcr, hXeq⟩ := hodd r
      rw [abs_le] at hcr
      have hlie_proj (P : Matrix (Fin n) (Fin n) ℂ) : ⁅B, (2 : ℂ) • P - 1⁆ = (2 : ℂ) • ⁅B, P⁆ := by
        rw [show (2 : ℂ) • P - 1 = (2 : ℂ) • P - (1 : ℂ) • 1 by simp, lie_sub_smul_one_right,
          Ring.lie_def, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← Ring.lie_def]
      have hlieX : ⁅B, X i⁆ =
          (((1 + c r) / 2 : ℝ) : ℂ) • ((2 : ℂ) • ⁅B, P₂ r⁆) +
            (((1 - c r) / 2 : ℝ) : ℂ) • ((2 : ℂ) • ⁅B, P₁ r⁆) := by
        rw [hieq, hXeq, Ring.lie_def, mul_add, add_mul, mul_smul_comm, mul_smul_comm,
          smul_mul_assoc, smul_mul_assoc, add_sub_add_comm, ← smul_sub, ← smul_sub,
          ← Ring.lie_def, ← Ring.lie_def, hlie_proj, hlie_proj]
      have hbp {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsStarProjection P)
          (hdP : discrepancyValues P = (1 / 2 : ℝ) • indicatorVec n (2 * (r : ℕ) + 2)) :
          TauCeti.IsWeaklyMajorizedBy (singularValuesVec ((2 : ℂ) • ⁅B, P⁆))
            ((2 : ℝ) • (discrepancyValues B * discrepancyValues (X i))) := by
        have h1 :=
          (isWeaklyMajorizedBy_singularValuesVec_commutator_isOrthogonalProjection B hP).smul
            zero_le_two
        rw [show (2 : ℝ) • singularValuesVec ⁅B, P⁆ = singularValuesVec ((2 : ℂ) • ⁅B, P⁆) by
            rw [singularValuesVec_smul]; norm_num, hdP] at h1
        rw [hXdisc i, show (i : ℕ) + 1 = 2 * (r : ℕ) + 2 by
          have := congrArg Fin.val hieq; dsimp at this; omega]
        rwa [show (2 : ℝ) • ((2 : ℝ) • (discrepancyValues B *
            ((1 / 2 : ℝ) • indicatorVec n (2 * (r : ℕ) + 2)))) =
            (2 : ℝ) • (discrepancyValues B * indicatorVec n (2 * (r : ℕ) + 2)) by
          ext j; simp] at h1
      have hw₂ : 0 ≤ (1 + c r) / 2 := by linarith
      have hw₁ : 0 ≤ (1 - c r) / 2 := by linarith
      have hsumX : TauCeti.IsWeaklyMajorizedBy (singularValuesVec ⁅B, X i⁆)
          ((2 : ℝ) • (discrepancyValues B * discrepancyValues (X i))) := by
        have hadd := isWeaklyMajorizedBy_singularValuesVec_add
          ((((1 + c r) / 2 : ℝ) : ℂ) • ((2 : ℂ) • ⁅B, P₂ r⁆))
          ((((1 - c r) / 2 : ℝ) : ℂ) • ((2 : ℂ) • ⁅B, P₁ r⁆))
        rw [← hlieX] at hadd
        simp only [singularValuesVec_smul, Complex.norm_real, Real.norm_of_nonneg hw₂,
          Real.norm_of_nonneg hw₁] at hadd
        have hcomb := ((hbp hP₂ hdP₂).smul hw₂).add ((hbp hP₁ hdP₁).smul hw₁)
        rw [show ((1 + c r) / 2) • ((2 : ℝ) • (discrepancyValues B * discrepancyValues (X i))) +
            ((1 - c r) / 2) • ((2 : ℝ) • (discrepancyValues B * discrepancyValues (X i))) =
            (2 : ℝ) • (discrepancyValues B * discrepancyValues (X i)) by
          ext j; simp; ring] at hcomb
        simp only [singularValuesVec_smul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hadd hcomb
        exact hadd.trans hcomb
      rw [singularValuesVec_smul, Complex.norm_real, Real.norm_of_nonneg (hβ i)]
      exact hsumX.smul (hβ i)
  have h1 := (isWeaklyMajorizedBy_singularValuesVec_sum Finset.univ
    (fun i : Fin n ↦ (β i : ℂ) • ⁅B, X i⁆)).trans
    (isWeaklyMajorizedBy_sum Finset.univ fun i _ ↦ hterm i)
  rw [← hcomm_decomp, ← hcomm_neg] at h1
  rwa [show ∑ i : Fin n, β i • ((2 : ℝ) • (discrepancyValues B * discrepancyValues (X i))) =
      (2 : ℝ) • (discrepancyValues A * discrepancyValues B) by
    rw [← hsumδ]; ext j; simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring] at h1

/-- **Theorem 5.9**, right Hermitian form: for any square matrix
$A \in M_n(\mathbb{C})$ and any Hermitian matrix $B \in M_n(\mathbb{C})$,
$\boldsymbol{\sigma}(\lbrack A, B \rbrack) \prec_w 2 \boldsymbol{\delta}(A) \boldsymbol{\delta}(B)$.
-/
theorem isWeaklyMajorizedBy_singularValuesVec_commutator_of_isHermitian_right
    (A : Matrix (Fin n) (Fin n) ℂ) {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.IsHermitian) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec ⁅A, B⁆)
      ((2 : ℝ) • (discrepancyValues A * discrepancyValues B)) := by
  have hneg : singularValuesVec ⁅A, B⁆ = singularValuesVec ⁅B, A⁆ := by
    rw [Ring.lie_def, Ring.lie_def, ← neg_sub (B * A)]
    simpa using singularValuesVec_smul (-1 : ℂ) (B * A - A * B)
  rw [hneg, mul_comm (discrepancyValues A) (discrepancyValues B)]
  exact isWeaklyMajorizedBy_singularValuesVec_commutator_of_isHermitian hB A

/-- **Corollary**, unitarily diagonalized collinear-spectrum form:
for a normal matrix $B = U\,\mathrm{diag}(\lambda)\,U^*$ whose eigenvalues $\lambda_i$ lie on a
line in $\mathbb{C}$,
$\boldsymbol{\sigma}(\lbrack B, A \rbrack) \prec_w 2 \boldsymbol{\delta}(B) \boldsymbol{\delta}(A)$.
-/
theorem isWeaklyMajorizedBy_singularValuesVec_commutator_of_collinearNormal
    {B : Matrix (Fin n) (Fin n) ℂ} (U : unitaryGroup (Fin n) ℂ) (lam : Fin n → ℂ)
    (hB : U.1ᴴ * B * U.1 = diagonal lam) (θ : ℝ) (z₀ : ℂ)
    (hcol : ∀ i : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) * (lam i - z₀)).im = 0)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec ⁅B, A⁆)
      ((2 : ℝ) • (discrepancyValues B * discrepancyValues A)) := by
  let u : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hu : ‖u‖ = 1 := by simp [u, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hU1 : U.1 * U.1ᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  have hB_eq : B = U.1 * diagonal lam * U.1ᴴ := by
    calc B = (U.1 * U.1ᴴ) * B * (U.1 * U.1ᴴ) := by rw [hU1, one_mul, mul_one]
      _ = U.1 * (U.1ᴴ * B * U.1) * U.1ᴴ := by simp only [Matrix.mul_assoc]
      _ = U.1 * diagonal lam * U.1ᴴ := by rw [hB]
  let H : Matrix (Fin n) (Fin n) ℂ := u • (B - z₀ • 1)
  have hH_diag : H = U.1 * diagonal (fun i ↦ u * (lam i - z₀)) * U.1ᴴ := by
    dsimp only [H]
    rw [show B - z₀ • 1 = U.1 * (diagonal lam - z₀ • 1) * U.1ᴴ by
      rw [hB_eq, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hU1]]
    rw [← smul_mul_assoc, ← mul_smul_comm]; congr 2; ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, diagonal_apply, smul_eq_mul]
    split_ifs <;> simp
  have hH : H.IsHermitian := by
    rw [IsHermitian, hH_diag, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j; simp only [diagonal_apply, Pi.star_apply, RCLike.star_def]
    split_ifs with hij
    · subst hij; exact Complex.conj_eq_iff_im.mpr (hcol i)
    · rfl
  have hlie : ⁅H, A⁆ = u • ⁅B, A⁆ := by
    dsimp only [H]; rw [Ring.lie_def, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← Ring.lie_def,
      lie_sub_smul_one_left]
  have hsv : singularValuesVec ⁅B, A⁆ = singularValuesVec ⁅H, A⁆ := by
    rw [hlie, singularValuesVec_smul, hu, one_smul]
  have hdisc : discrepancyValues H = discrepancyValues B := by
    dsimp only [H]; rw [discrepancyValues_smul, hu, one_smul, discrepancyValues_sub_smul_one]
  rw [hsv, ← hdisc]
  exact isWeaklyMajorizedBy_singularValuesVec_commutator_of_isHermitian hH A

/-- **Corollary**, affine-Hermitian form: if $B = z_0 I_n + u H$
with $H$ Hermitian, then
$\boldsymbol{\sigma}(\lbrack B, A \rbrack) \prec_w 2 \boldsymbol{\delta}(B) \boldsymbol{\delta}(A)$.
-/
theorem isWeaklyMajorizedBy_singularValuesVec_commutator_of_affineHermitian
    {B H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (z₀ u : ℂ)
    (hB : B = z₀ • 1 + u • H) (A : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec ⁅B, A⁆)
      ((2 : ℝ) • (discrepancyValues B * discrepancyValues A)) := by
  have hlie : ⁅B, A⁆ = u • ⁅H, A⁆ := by
    have hs := lie_sub_smul_one_left (u • H) A (-z₀)
    rw [neg_smul, sub_neg_eq_add, add_comm (u • H)] at hs
    rw [hB, hs, Ring.lie_def, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← Ring.lie_def]
  have hdisc : discrepancyValues B = ‖u‖ • discrepancyValues H := by
    rw [hB, add_comm, discrepancyValues_add_smul_one, discrepancyValues_smul]
  rw [hlie, singularValuesVec_smul, hdisc, show (2 : ℝ) • ((‖u‖ • discrepancyValues H) *
      discrepancyValues A) = ‖u‖ • ((2 : ℝ) • (discrepancyValues H * discrepancyValues A)) by
    ext i; simp; ring]
  exact (isWeaklyMajorizedBy_singularValuesVec_commutator_of_isHermitian hH A).smul (norm_nonneg u)

/-- **Corollary**, `IsStarNormal` spectral form: for any normal
matrix $B \in M_n(\mathbb{C})$ whose characteristic-polynomial roots lie on a straight line in
$\mathbb{C}$,
$\boldsymbol{\sigma}(\lbrack B, A \rbrack) \prec_w 2 \boldsymbol{\delta}(B) \boldsymbol{\delta}(A)$.
-/
theorem isWeaklyMajorizedBy_singularValuesVec_commutator_of_isStarNormal_collinear
    {B : Matrix (Fin n) (Fin n) ℂ} [IsStarNormal B] (θ : ℝ) (z₀ : ℂ)
    (hcol : ∀ μ ∈ B.charpoly.roots, (Complex.exp (Complex.I * (θ : ℂ)) * (μ - z₀)).im = 0)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec ⁅B, A⁆)
      ((2 : ℝ) • (discrepancyValues B * discrepancyValues A)) := by
  obtain ⟨U, hU, d, hB⟩ :=
    (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star B).mp ‹_›
  have hU1 : star U * U = 1 := by simpa using Unitary.coe_star_mul_self (⟨U, hU⟩ : unitaryGroup _ ℂ)
  have hconj : (⟨U, hU⟩ : unitaryGroup (Fin n) ℂ).1ᴴ * B *
      (⟨U, hU⟩ : unitaryGroup (Fin n) ℂ).1 = diagonal d := by
    change star U * B * U = diagonal d
    rw [hB]; simp only [Matrix.mul_assoc, mul_one, ← Matrix.mul_assoc (star U), hU1, one_mul]
  have hT : (star U * B * U).IsUpperTriangular := fun i j hij ↦ by
    rw [show star U * B * U = diagonal d from hconj]; exact diagonal_apply_ne d (Fin.ne_of_gt hij)
  have hroots := Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT
  refine isWeaklyMajorizedBy_singularValuesVec_commutator_of_collinearNormal
    ⟨U, hU⟩ d hconj θ z₀ (fun i ↦ hcol (d i) ?_) A
  rw [hroots, Multiset.mem_map]
  exact ⟨i, Finset.mem_univ i, by simp [show star U * B * U = diagonal d from hconj]⟩

/-- **Corollary** (`application.tex`, orthogonal projection compression): for
any $X \in M_n(\mathbb{C})$ and any orthogonal projection (`IsStarProjection`)
$P \in M_n(\mathbb{C})$, $\boldsymbol{\sigma}(P X (I_n - P)) \prec_w \boldsymbol{\delta}(X)$. -/
theorem isWeaklyMajorizedBy_singularValuesVec_proj_mul_sub_proj
    (X : Matrix (Fin n) (Fin n) ℂ) {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : IsStarProjection P) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec (P * X * (1 - P)))
      (discrepancyValues X) := by
  obtain ⟨hPP, _⟩ := isStarProjection_iff'.mp hP
  have hid : P * X * (1 - P) = -(P * ⁅X, P⁆ * (1 - P)) := by
    rw [Ring.lie_def]
    calc P * X * (1 - P) = P * X - P * X * P := by rw [mul_sub, mul_one]
      _ = -(P * X * P - P * X * (P * P) - P * P * X + P * P * X * P) := by
          rw [hPP]; noncomm_ring
      _ = -(P * (X * P - P * X) * (1 - P)) := by noncomm_ring
  have hsv_le {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : IsStarProjection Q) (i : Fin n) :
      singularValuesVec Q i ≤ 1 := by
    rcases (isPartialIsometry_iff_singularValuesVec Q).mp hQ.isPartialIsometry i with h0 | h1
    · rw [h0]; exact zero_le_one
    · rw [h1]
  have hmul_sv {M Q : Matrix (Fin n) (Fin n) ℂ} (hQ : ∀ i, singularValuesVec Q i ≤ 1) :
      TauCeti.IsWeaklyMajorizedBy (singularValuesVec M * singularValuesVec Q)
        (singularValuesVec M) :=
    isWeaklyMajorizedBy_of_le (fun _ _ hij ↦ mul_le_mul (antitone_singularValuesVec _ hij)
        (antitone_singularValuesVec _ hij) (singularValuesVec_nonneg _ _)
        (singularValuesVec_nonneg _ _)) (antitone_singularValuesVec _)
      (fun i ↦ mul_nonneg (singularValuesVec_nonneg _ i) (singularValuesVec_nonneg _ i))
      (singularValuesVec_nonneg _)
      fun i ↦ mul_le_of_le_one_right (singularValuesVec_nonneg _ i) (hQ i)
  have h1 : TauCeti.IsWeaklyMajorizedBy (singularValuesVec (P * X * (1 - P)))
      (singularValuesVec (P * ⁅X, P⁆)) := by
    rw [hid, show -(P * ⁅X, P⁆ * (1 - P)) = (-1 : ℂ) • (P * ⁅X, P⁆ * (1 - P)) by simp,
      singularValuesVec_smul, norm_neg, norm_one, one_smul]
    exact (isWeaklyMajorizedBy_singularValuesVec_mul (P * ⁅X, P⁆) (1 - P)).trans
      (hmul_sv (hsv_le hP.one_sub))
  have h2 : TauCeti.IsWeaklyMajorizedBy (singularValuesVec (P * ⁅X, P⁆))
      (singularValuesVec ⁅X, P⁆) := by
    refine (isWeaklyMajorizedBy_singularValuesVec_mul P ⁅X, P⁆).trans ?_
    rw [mul_comm (singularValuesVec P)]
    exact hmul_sv (hsv_le hP)
  have h3 := (h1.trans h2).trans
    (isWeaklyMajorizedBy_singularValuesVec_commutator_isOrthogonalProjection X hP)
  have h4 : TauCeti.IsWeaklyMajorizedBy ((2 : ℝ) • (discrepancyValues X * discrepancyValues P))
      (discrepancyValues X) := by
    rw [discrepancyValues_of_isOrthogonalProjection hP]
    refine isWeaklyMajorizedBy_of_le (fun _ _ hij ↦ mul_le_mul_of_nonneg_left
        (mul_le_mul (antitone_discrepancyValues X hij)
          (mul_le_mul_of_nonneg_left (antitone_indicatorVec _ _ hij) (by norm_num))
          (mul_nonneg (by norm_num) (indicatorVec_nonneg _ _ _))
          (discrepancyValues_nonneg X _)) zero_le_two)
      (antitone_discrepancyValues X) (fun i ↦ mul_nonneg zero_le_two
        (mul_nonneg (discrepancyValues_nonneg X i)
          (mul_nonneg (by norm_num) (indicatorVec_nonneg _ _ i))))
      (discrepancyValues_nonneg X) fun i ↦ ?_
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, indicatorVec_apply]
    split_ifs <;> linarith [discrepancyValues_nonneg X i]
  exact h3.trans h4

/-- Algebraic identity $A^2 B^2 - (A B)^2 = A \lbrack A, B \rbrack B$. -/
theorem sq_mul_sq_sub_mul_sq (A B : Matrix (Fin n) (Fin n) ℂ) :
    A ^ 2 * B ^ 2 - (A * B) ^ 2 = A * ⁅A, B⁆ * B := by
  rw [sq, sq, sq, Ring.lie_def]; noncomm_ring

private lemma isWeaklyMajorizedBy_singularValuesVec_sq_mul_sq_sub_mul_sq_of_commutator
    {A B : Matrix (Fin n) (Fin n) ℂ}
    (hcomm : TauCeti.IsWeaklyMajorizedBy (singularValuesVec ⁅A, B⁆)
      ((2 : ℝ) • (discrepancyValues A * discrepancyValues B))) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec (A ^ 2 * B ^ 2 - (A * B) ^ 2))
      ((2 : ℝ) • (discrepancyValues A * discrepancyValues B *
        singularValuesVec A * singularValuesVec B)) := by
  rw [sq_mul_sq_sub_mul_sq]
  have h1 := (isWeaklyMajorizedBy_singularValuesVec_mul (A * ⁅A, B⁆) B).trans
    (isWeaklyMajorizedBy_mul (isWeaklyMajorizedBy_singularValuesVec_mul A ⁅A, B⁆)
      (TauCeti.IsWeaklyMajorizedBy.refl (antitone_singularValuesVec B)
        (singularValuesVec_nonneg B)))
  have h2 := isWeaklyMajorizedBy_mul
    (isWeaklyMajorizedBy_mul
      (TauCeti.IsWeaklyMajorizedBy.refl (antitone_singularValuesVec A)
        (singularValuesVec_nonneg A)) hcomm)
    (TauCeti.IsWeaklyMajorizedBy.refl (antitone_singularValuesVec B)
      (singularValuesVec_nonneg B))
  rw [show singularValuesVec A * ((2 : ℝ) • (discrepancyValues A * discrepancyValues B)) *
      singularValuesVec B = (2 : ℝ) • (discrepancyValues A * discrepancyValues B *
        singularValuesVec A * singularValuesVec B) by ext i; simp; ring] at h2
  exact h1.trans h2

/-- Quadratic commutator bound, left Hermitian case: for Hermitian $A$ and arbitrary $B$,
$\boldsymbol{\sigma}(A^2 B^2 - (A B)^2) \prec_w
2 \boldsymbol{\delta}(A) \boldsymbol{\delta}(B) \boldsymbol{\sigma}(A) \boldsymbol{\sigma}(B)$.
-/
theorem isWeaklyMajorizedBy_singularValuesVec_sq_mul_sq_sub_mul_sq_of_isHermitian
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (B : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec (A ^ 2 * B ^ 2 - (A * B) ^ 2))
      ((2 : ℝ) • (discrepancyValues A * discrepancyValues B *
        singularValuesVec A * singularValuesVec B)) :=
  isWeaklyMajorizedBy_singularValuesVec_sq_mul_sq_sub_mul_sq_of_commutator
    (isWeaklyMajorizedBy_singularValuesVec_commutator_of_isHermitian hA B)

/-- Quadratic commutator bound, right Hermitian case: for arbitrary $A$ and Hermitian $B$,
$\boldsymbol{\sigma}(A^2 B^2 - (A B)^2) \prec_w
2 \boldsymbol{\delta}(A) \boldsymbol{\delta}(B) \boldsymbol{\sigma}(A) \boldsymbol{\sigma}(B)$.
-/
theorem isWeaklyMajorizedBy_singularValuesVec_sq_mul_sq_sub_mul_sq_of_isHermitian_right
    (A : Matrix (Fin n) (Fin n) ℂ) {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.IsHermitian) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec (A ^ 2 * B ^ 2 - (A * B) ^ 2))
      ((2 : ℝ) • (discrepancyValues A * discrepancyValues B *
        singularValuesVec A * singularValuesVec B)) :=
  isWeaklyMajorizedBy_singularValuesVec_sq_mul_sq_sub_mul_sq_of_commutator
    (isWeaklyMajorizedBy_singularValuesVec_commutator_of_isHermitian_right A hB)

/-- Quadratic commutator bound, collinear normal case: if $A$ is unitarily diagonalizable with
collinear eigenvalues, then
$\boldsymbol{\sigma}(A^2 B^2 - (A B)^2) \prec_w
2 \boldsymbol{\delta}(A) \boldsymbol{\delta}(B) \boldsymbol{\sigma}(A) \boldsymbol{\sigma}(B)$.
-/
theorem isWeaklyMajorizedBy_singularValuesVec_sq_mul_sq_sub_mul_sq_of_collinearNormal
    {A : Matrix (Fin n) (Fin n) ℂ} (U : unitaryGroup (Fin n) ℂ) (lam : Fin n → ℂ)
    (hA : U.1ᴴ * A * U.1 = diagonal lam) (θ : ℝ) (z₀ : ℂ)
    (hcol : ∀ i : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) * (lam i - z₀)).im = 0)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec (A ^ 2 * B ^ 2 - (A * B) ^ 2))
      ((2 : ℝ) • (discrepancyValues A * discrepancyValues B *
        singularValuesVec A * singularValuesVec B)) :=
  isWeaklyMajorizedBy_singularValuesVec_sq_mul_sq_sub_mul_sq_of_commutator
    (isWeaklyMajorizedBy_singularValuesVec_commutator_of_collinearNormal U lam hA θ z₀ hcol B)

/-- Conditional quadratic commutator bound under `CommutatorDiscrepancyConjecture`:
$\boldsymbol{\sigma}(A^2 B^2 - (A B)^2) \prec_w
2 \boldsymbol{\delta}(A) \boldsymbol{\delta}(B) \boldsymbol{\sigma}(A) \boldsymbol{\sigma}(B)$.
-/
theorem isWeaklyMajorizedBy_singularValuesVec_sq_mul_sq_sub_mul_sq_of_conjecture
    (hconj : CommutatorDiscrepancyConjecture) (A B : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec (A ^ 2 * B ^ 2 - (A * B) ^ 2))
      ((2 : ℝ) • (discrepancyValues A * discrepancyValues B *
        singularValuesVec A * singularValuesVec B)) :=
  isWeaklyMajorizedBy_singularValuesVec_sq_mul_sq_sub_mul_sq_of_commutator
    ((commutatorDiscrepancyConjecture_iff.mp hconj) n A B)

/-- Joint non-diagonal $3 \times 3$ non-vacuity witness certifying that Hermitian $A$,
non-Hermitian $B$, and rank-1 non-coordinate orthogonal projection $P$ satisfy all hypotheses
and nontrivial commutator, compression, and quadratic bounds simultaneously. -/
theorem hermitianCommutator_fin_three_witness :
    let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 2]]
    let B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
    let P : Matrix (Fin 3) (Fin 3) ℂ :=
      (1 / 2 : ℂ) • Matrix.of ![![1, 0, 1], ![0, 0, 0], ![1, 0, 1]]
    A.IsHermitian ∧ IsStarProjection P ∧ P.rank = 1 ∧
      A 0 1 ≠ 0 ∧ B 0 1 ≠ 0 ∧ P 0 2 ≠ 0 ∧
      ⁅A, B⁆ ≠ 0 ∧ ⁅A, P⁆ ≠ 0 ∧ P * B * (1 - P) ≠ 0 ∧ A ^ 2 * B ^ 2 - (A * B) ^ 2 ≠ 0 ∧
      TauCeti.IsWeaklyMajorizedBy (singularValuesVec ⁅A, B⁆)
        ((2 : ℝ) • (discrepancyValues A * discrepancyValues B)) ∧
      kyFanNorm ⁅A, P⁆ 1 ≤ discrepancyNorm A 1 ∧
      TauCeti.IsWeaklyMajorizedBy (singularValuesVec (P * B * (1 - P)))
        (discrepancyValues B) ∧
      TauCeti.IsWeaklyMajorizedBy (singularValuesVec (A ^ 2 * B ^ 2 - (A * B) ^ 2))
        ((2 : ℝ) • (discrepancyValues A * discrepancyValues B *
          singularValuesVec A * singularValuesVec B)) := by
  intro A B P
  have hA : A.IsHermitian := by
    rw [IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hc2 : c ^ 2 = (1 / 2 : ℂ) := by
    rw [sq]; simp only [c, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
    norm_num
  have hcs : starRingEnd ℂ c = c := Complex.conj_ofReal _
  let V : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![c, 0, c], ![0, 1, 0], ![c, 0, -c]]
  have hV : V ∈ unitaryGroup (Fin 3) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_three, hcs] <;>
      ring_nf <;> (rw [hc2]; norm_num)
  have hP_diag : P = (⟨V, hV⟩ : unitaryGroup (Fin 3) ℂ).1 * diagonal ![1, 0, 0] *
      (⟨V, hV⟩ : unitaryGroup (Fin 3) ℂ).1ᴴ := by
    have hcc : c * c = (1 / 2 : ℂ) := by rw [← sq, hc2]
    change P = V * diagonal ![1, 0, 0] * Vᴴ
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, V, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hcs] <;>
      simp only [hcc] <;> norm_num
  have hP : IsStarProjection P := by
    rw [isStarProjection_iff']; refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · rw [star_eq_conjTranspose]
      ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  have hPr : P.rank = 1 := by
    rw [hP_diag, unitary_conj_rank, Matrix.rank_diagonal]
    have heq : {i : Fin 3 // (![(1 : ℂ), 0, 0] i) ≠ 0} ≃ Fin 1 :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ ⟨0, by simp⟩
        left_inv := fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp at hi ⊢
        right_inv := fun i ↦ by fin_cases i; rfl }
    rw [Fintype.card_congr heq, Fintype.card_fin]
  have hAB : ⁅A, B⁆ ≠ 0 := fun h ↦ by
    have h02 := congr_fun (congr_fun h 0) 2; simp [A, B, Ring.lie_def] at h02
  have hAP : ⁅A, P⁆ ≠ 0 := fun h ↦ by
    have h12 := congr_fun (congr_fun h 1) 2; simp [A, P, Ring.lie_def] at h12
  have hPBP : P * B * (1 - P) ≠ 0 := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    simp [B, P, Matrix.mul_apply, Fin.sum_univ_three] at h01
  have hsq : A ^ 2 * B ^ 2 - (A * B) ^ 2 ≠ 0 := fun h ↦ by
    have h02 := congr_fun (congr_fun h 0) 2; simp [sq, A, B] at h02
  have hkf := (kyFanNorm_commutator_isOrthogonalProjection_le A hP 1).2.1
  rw [hPr, show min (min (2 * 1) (2 * 3 - 2 * 1)) 1 = 1 by decide] at hkf
  exact ⟨hA, hP, hPr, by simp [A], by simp [B], by simp [P], hAB, hAP, hPBP, hsq,
    isWeaklyMajorizedBy_singularValuesVec_commutator_of_isHermitian hA B, hkf,
    isWeaklyMajorizedBy_singularValuesVec_proj_mul_sub_proj B hP,
    isWeaklyMajorizedBy_singularValuesVec_sq_mul_sq_sub_mul_sq_of_isHermitian hA B⟩

end MainTheoremsAndCorollaries

end Papers.arxiv_2111_11855
