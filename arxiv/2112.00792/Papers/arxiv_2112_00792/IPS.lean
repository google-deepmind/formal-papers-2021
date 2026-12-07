module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00792.IPSGadgets
import Papers.arxiv_2112_00792.BorderLST
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower and Upper Bounds for the Ideal Proof System (IPS)

This module completes the formalization of Section 8 of Andrews–Forbes (`arXiv:2112.00792`):
* `rankCondenser_determinant_twoSided` (corrected two-sided
  **Lemma `lem:rank condenser determinant`**) and
  `rankCondenser_determinant_oneSided_counterexample` (a concrete compiling counterexample over
  `ℚ` to the literal one-sided statement `∀ E ∈ ℰ, det(E M Eᵀ) = 0 → rank(M) < r` via a
  skew-symmetric matrix `M`).
* `det_condenser_mem_determinantalIdeal`: Cauchy–Binet membership `det(A X Bᵀ) ∈ I^det_{n,2n,r}`.
* `ipsTwoSidedSystem_unsatisfiable`: unsatisfiability of the two-sided rank-condenser IPS system.
* `ips_vac0_lb` (**Theorem `thm:ips vac0 lb`**): conditional low-depth border circuit IPS lower
  bound from border circuit lower bounds for the determinant.
* `ips_vac0_lb_unconditional` (**Corollary `cor:ips vac0 lb`**): unconditional super-polynomial
  low-depth border circuit IPS lower bound over characteristic-zero fields.
* `ips_vf_lb` (**Theorem `thm:ips vf lb`**): conditional border formula IPS lower bound from border
  formula lower bounds for the determinant.
* `ips_ub` (**Proposition `prop:ips ub`**): depth-three `det_n`-oracle and `(det_n + O(ε))`-oracle
  circuits computing an IPS refutation of `{det_n(X) = 0, X Y - I_n = 0}`.
-/

public section

namespace Papers.arxiv_2112_00792

open MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic
open scoped LaurentSeries Matrix

/-! ### 1. Rank Condenser Determinant Characterization (`lem:rank condenser determinant`) -/

section RankCondenserDeterminant

/-- **Two-sided rank condenser determinant characterization** (corrected form of
`lem:rank condenser determinant`, Andrews–Forbes §8):
over any field `F`, if `E ⊆ F^{r × n}` is a weak `(r, L)`-lossless rank condenser with
`|E| ≥ L + 1`, then for every `M ∈ F^{n × n}`,
`rank(M) < r ↔ ∀ A ∈ E, ∀ B ∈ E, det(A M Bᵀ) = 0`. -/
theorem rankCondenser_determinant_twoSided {F : Type*} [Field F] {n r L : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (E : Finset (Matrix (Fin r) (Fin n) F))
    (hcond : IsWeakLosslessRankCondenser r L E) (hcard : L + 1 ≤ E.card) :
    M.rank < r ↔ ∀ A ∈ E, ∀ B ∈ E, (A * M * Bᵀ).det = 0 := by
  classical
  constructor
  · intro hlt A _ B _
    by_contra hdet
    have hfull : (A * M * Bᵀ).rank = r := by
      have hunit : IsUnit (A * M * Bᵀ).det := isUnit_iff_ne_zero.2 hdet
      rw [Matrix.rank_of_isUnit _ (Matrix.isUnit_iff_isUnit_det _ |>.2 hunit), Fintype.card_fin]
    have hle : (A * M * Bᵀ).rank ≤ M.rank :=
      (Matrix.rank_mul_le_left (A * M) Bᵀ).trans (Matrix.rank_mul_le_right A M)
    omega
  · intro hdet
    by_contra hge
    push Not at hge
    have hspan : r ≤ Module.finrank F (Submodule.span F (Set.range M.col)) := by
      rwa [← Matrix.rank_eq_finrank_span_cols]
    obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent F (Set.range M.col)
    have hs_fin : s.Finite := (Set.finite_range M.col).subset hs_sub
    have : Fintype s := hs_fin.fintype
    have hs_card_ge : r ≤ s.ncard := by
      have hfin : Module.finrank F (Submodule.span F s) =
          Module.finrank F (Submodule.span F (Set.range M.col)) := by
        rw [hs_span]
      have h1 : Module.finrank F (Submodule.span F s) = s.ncard := by
        conv_lhs => rw [← Subtype.range_coe (s := s)]
        rw [finrank_span_eq_card hs_li, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      omega
    obtain ⟨t, ht_sub, ht_card⟩ := Set.exists_subset_card_eq hs_card_ge
    have ht_fin : t.Finite := hs_fin.subset ht_sub
    have : Fintype t := ht_fin.fintype
    let eT : Fin r ≃ t := (Fintype.equivFinOfCardEq (by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ht_card])).symm
    have hcol_exists : ∀ k : Fin r, ∃ j : Fin n, M.col j = (eT k : Fin n → F) := fun k =>
      hs_sub (ht_sub (eT k).2)
    choose fCol hfCol using hcol_exists
    let MC : Matrix (Fin n) (Fin r) F := M.submatrix id fCol
    have hMC_rank : MC.rank = r := by
      have hMC_col : MC.col = fun k => (eT k : Fin n → F) := by
        funext k i; exact congrFun (hfCol k) i
      have hli_t : LinearIndependent F (fun k : Fin r => (eT k : Fin n → F)) :=
        (hs_li.comp (Set.inclusion ht_sub) (Set.inclusion_injective ht_sub)).comp eT eT.injective
      rw [Matrix.rank_eq_finrank_span_cols, hMC_col, finrank_span_eq_card hli_t, Fintype.card_fin]
    have hbadA := hcond MC hMC_rank
    have hgoodA : (E.filter fun A => ¬ (A * MC).rank < r).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : E ⊆ E.filter fun A => (A * MC).rank < r := by
        intro A hA
        rw [Finset.mem_filter]
        refine ⟨hA, ?_⟩
        by_contra hnot
        have : A ∈ E.filter fun A => ¬ (A * MC).rank < r := Finset.mem_filter.2 ⟨hA, hnot⟩
        rw [hempty] at this; exact Finset.notMem_empty _ this
      have := Finset.card_le_card hsub
      omega
    rcases hgoodA with ⟨A, hA_mem⟩
    rw [Finset.mem_filter] at hA_mem
    rcases hA_mem with ⟨hA_E, hA_ge⟩
    push Not at hA_ge
    have hAM_rank : (A * M)ᵀ.rank = r := by
      rw [Matrix.rank_transpose]
      have hle : (A * M).rank ≤ r := (Matrix.rank_le_height (A * M)).trans (by simp)
      have hge' : r ≤ (A * M).rank := by
        have hsub : (A * MC).rank ≤ (A * M).rank := by
          rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
          refine Submodule.finrank_mono (Submodule.span_mono ?_)
          rintro _ ⟨k, rfl⟩
          refine ⟨fCol k, ?_⟩
          funext i
          simp [MC, Matrix.mul_apply, Matrix.col]
        exact hA_ge.trans hsub
      omega
    have hbadB := hcond (A * M)ᵀ hAM_rank
    have hgoodB : (E.filter fun B => ¬ (B * (A * M)ᵀ).rank < r).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : E ⊆ E.filter fun B => (B * (A * M)ᵀ).rank < r := by
        intro B hB
        rw [Finset.mem_filter]
        refine ⟨hB, ?_⟩
        by_contra hnot
        have : B ∈ E.filter fun B => ¬ (B * (A * M)ᵀ).rank < r := Finset.mem_filter.2 ⟨hB, hnot⟩
        rw [hempty] at this; exact Finset.notMem_empty _ this
      have := Finset.card_le_card hsub
      omega
    rcases hgoodB with ⟨B, hB_mem⟩
    rw [Finset.mem_filter] at hB_mem
    rcases hB_mem with ⟨hB_E, hB_ge⟩
    push Not at hB_ge
    have hdet0 := hdet A hA_E B hB_E
    have hdetT : (B * (A * M)ᵀ).det = 0 := by
      have heq : (B * (A * M)ᵀ)ᵀ = A * M * Bᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [← Matrix.det_transpose, heq, hdet0]
    have hrank_lt : (B * (A * M)ᵀ).rank < r := by
      by_contra hnot
      push Not at hnot
      have hrank_eq : (B * (A * M)ᵀ).rank = r :=
        le_antisymm ((Matrix.rank_le_height _).trans (by simp)) hnot
      have hsurj : Function.Surjective (B * (A * M)ᵀ).mulVecLin := by
        rw [← LinearMap.range_eq_top]
        apply Submodule.eq_top_of_finrank_eq
        rw [← Matrix.rank, hrank_eq, Module.finrank_fin_fun]
      have hinj : Function.Injective (B * (A * M)ᵀ).mulVecLin :=
        LinearMap.injective_iff_surjective.2 hsurj
      obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetT
      have h0 : (B * (A * M)ᵀ).mulVecLin v = (B * (A * M)ᵀ).mulVecLin 0 := by
        rw [Matrix.mulVecLin_apply, hv0, map_zero]
      exact hv_ne (hinj h0)
    omega

/-- **Compiling counterexample to the literal one-sided statement of
`lem:rank condenser determinant`**: over `ℚ`, with `n = 2`, `r = 1`, `L = 1`, the skew-symmetric
matrix `M = ![![0, 1], ![-1, 0]]` has rank `2 ≥ 1`, yet for the weak `(1, 1)`-lossless rank
condenser `E = {![![1, 1]], ![![1, 2]], ![![1, 3]]}` of size `3 = 2 * L + 1`, every `A ∈ E`
satisfies `(A * M * Aᵀ).det = 0`. -/
theorem rankCondenser_determinant_oneSided_counterexample :
    let M : Matrix (Fin 2) (Fin 2) ℚ := ![![0, 1], ![-1, 0]]
    let E : Finset (Matrix (Fin 1) (Fin 2) ℚ) :=
      {![![1, 1]], ![![1, 2]], ![![1, 3]]}
    IsWeakLosslessRankCondenser 1 1 E ∧ 2 * 1 + 1 ≤ E.card ∧
      (∀ A ∈ E, (A * M * Aᵀ).det = 0) ∧ ¬ M.rank < 1 := by
  intro M E
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A hArank
    have hAne : A 0 0 ≠ 0 ∨ A 1 0 ≠ 0 := by
      by_contra h0
      push Not at h0
      have hA0 : A = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [h0]
      rw [hA0, Matrix.rank_zero] at hArank
      omega
    refine Finset.card_le_one.2 fun B₁ hB₁ B₂ hB₂ => ?_
    rw [Finset.mem_filter] at hB₁ hB₂
    have hzero : ∀ B : Matrix (Fin 1) (Fin 2) ℚ, (B * A).rank < 1 →
        B 0 0 * A 0 0 + B 0 1 * A 1 0 = 0 := by
      intro B hlt
      have hr0 : (B * A).rank = 0 := by omega
      have hbot : Submodule.span ℚ (Set.range (B * A).col) = ⊥ :=
        Submodule.finrank_eq_zero.1 (by rwa [← Matrix.rank_eq_finrank_span_cols])
      have hcol0 : (B * A).col 0 = 0 := by
        have hmem : (B * A).col 0 ∈ (⊥ : Submodule ℚ (Fin 1 → ℚ)) := by
          rw [← hbot]; exact Submodule.subset_span ⟨0, rfl⟩
        exact (Submodule.mem_bot ℚ).1 hmem
      have h00 := congrFun hcol0 0
      simpa [Matrix.col, Matrix.mul_apply, Fin.sum_univ_two] using h00
    have h1 := hzero B₁ hB₁.2
    have h2 := hzero B₂ hB₂.2
    have hB₁_cases : B₁ = ![![1, 1]] ∨ B₁ = ![![1, 2]] ∨ B₁ = ![![1, 3]] := by
      have hm : B₁ ∈ ({![![1, 1]], ![![1, 2]], ![![1, 3]]} :
          Finset (Matrix (Fin 1) (Fin 2) ℚ)) := hB₁.1
      rcases Finset.mem_insert.1 hm with h | hm
      · exact Or.inl h
      · rcases Finset.mem_insert.1 hm with h | hm
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Finset.mem_singleton.1 hm))
    have hB₂_cases : B₂ = ![![1, 1]] ∨ B₂ = ![![1, 2]] ∨ B₂ = ![![1, 3]] := by
      have hm : B₂ ∈ ({![![1, 1]], ![![1, 2]], ![![1, 3]]} :
          Finset (Matrix (Fin 1) (Fin 2) ℚ)) := hB₂.1
      rcases Finset.mem_insert.1 hm with h | hm
      · exact Or.inl h
      · rcases Finset.mem_insert.1 hm with h | hm
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Finset.mem_singleton.1 hm))
    rcases hB₁_cases with rfl | rfl | rfl <;> rcases hB₂_cases with rfl | rfl | rfl
    · rfl
    · exfalso; simp at h1 h2; rcases hAne with h | h <;> exact h (by linarith)
    · exfalso; simp at h1 h2; rcases hAne with h | h <;> exact h (by linarith)
    · exfalso; simp at h1 h2; rcases hAne with h | h <;> exact h (by linarith)
    · rfl
    · exfalso; simp at h1 h2; rcases hAne with h | h <;> exact h (by linarith)
    · exfalso; simp at h1 h2; rcases hAne with h | h <;> exact h (by linarith)
    · exfalso; simp at h1 h2; rcases hAne with h | h <;> exact h (by linarith)
    · rfl
  · decide
  · intro A _
    rw [Matrix.det_fin_one, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, M, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · intro hlt
    have hdet : M.det = 1 := by rw [Matrix.det_fin_two]; simp [M]
    have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 (by rw [hdet]; exact isUnit_one)
    have hrank : M.rank = 2 := by rw [Matrix.rank_of_isUnit M hunit, Fintype.card_fin]
    omega

private theorem det_mul_eq_sum_submatrix {R : Type*} [CommRing R] {r n : ℕ}
    (A : Matrix (Fin r) (Fin n) R) (B : Matrix (Fin n) (Fin r) R) :
    (A * B).det = ∑ f : Fin r → Fin n, (∏ i : Fin r, A i (f i)) * (B.submatrix f id).det := by
  rw [Matrix.det_apply]
  have h1 : ∀ σ : Equiv.Perm (Fin r),
      ∏ i : Fin r, (A * B) (σ i) i =
        ∑ f : Fin r → Fin n, (∏ j : Fin r, A j (f j)) * ∏ i : Fin r, B (f (σ i)) i := by
    intro σ
    simp_rw [Matrix.mul_apply]
    rw [Fintype.prod_sum]
    refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin n))) _ _ fun g => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    · refine Fintype.prod_equiv σ _ _ fun i => ?_
      simp
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp
  simp_rw [h1, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.submatrix_apply, id_eq]
  rw [mul_smul_comm]

/-- Cauchy–Binet membership: for any `A, B ∈ F^{r × n}`, `det_r(A X Bᵀ)` lies in the
determinantal ideal `determinantalIdeal F n (2 * n) r`. -/
theorem det_condenser_mem_determinantalIdeal {F : Type*} [CommRing F] {n r : ℕ}
    (A B : Matrix (Fin r) (Fin n) F) :
    ((A.map (MvPolynomial.C : F → MvPolynomial (Fin n × Fin (2 * n)) F)) *
      ipsXMat F n *
      (B.map (MvPolynomial.C : F → MvPolynomial (Fin n × Fin (2 * n)) F))ᵀ).det ∈
      determinantalIdeal F n (2 * n) r := by
  classical
  let AC := A.map (MvPolynomial.C : F → MvPolynomial (Fin n × Fin (2 * n)) F)
  let BC := B.map (MvPolynomial.C : F → MvPolynomial (Fin n × Fin (2 * n)) F)
  change (AC * ipsXMat F n * BCᵀ).det ∈ determinantalIdeal F n (2 * n) r
  rw [Matrix.mul_assoc, det_mul_eq_sum_submatrix]
  refine Ideal.sum_mem _ fun p _ => Ideal.mul_mem_left _ _ ?_
  have htrans : ((ipsXMat F n * BCᵀ).submatrix p id).det =
      (BC * ((ipsXMat F n).submatrix p id)ᵀ).det := by
    rw [← Matrix.det_transpose]
    congr 1; ext i j; simp [Matrix.mul_apply, mul_comm]
  rw [htrans, det_mul_eq_sum_submatrix]
  refine Ideal.sum_mem _ fun q _ => Ideal.mul_mem_left _ _ ?_
  have hminor : (((ipsXMat F n).submatrix p id)ᵀ.submatrix q id).det =
      rowMinor F (List.ofFn p) (List.ofFn fun k => Fin.castLE (by omega) (q k)) := by
    rw [← Matrix.det_transpose]
    simp only [rowMinor_def]
    have hlen : (List.ofFn p).length =
        (List.ofFn fun k : Fin r => Fin.castLE (by omega : n ≤ 2 * n) (q k)).length := by simp
    rw [dite_eq_left hlen]
    have hcard : (List.ofFn p).length = r := by simp
    let e : Fin (List.ofFn p).length ≃ Fin r := finCongr hcard
    rw [← Matrix.det_reindex_self e]
    congr 1; ext i j
    simp [ipsXMat_def, e]
  rw [hminor]
  exact rowMinor_mem_determinantalIdeal_of_ge _ _ (by simp)

/-- The two-sided condenser system `{det_r(A X Bᵀ) = 0 (A, B ∈ E₀), X Y - I_n = 0, ...}` is
unsatisfiable over every field `F` whenever `r ≤ n` and `E₀` is a weak `(r, L)`-lossless rank
condenser with `L + 1 ≤ E₀.card`. -/
theorem ipsTwoSidedSystem_unsatisfiable {F : Type*} [Field F] {n r L m : ℕ}
    (hrn : r ≤ n) (E₀ : Finset (Matrix (Fin r) (Fin n) F))
    (hcond : IsWeakLosslessRankCondenser r L E₀) (hcard : L + 1 ≤ E₀.card)
    (E : Fin m → Matrix (Fin r) (Fin n) F × Matrix (Fin r) (Fin n) F)
    (hsurj : ∀ A ∈ E₀, ∀ B ∈ E₀, ∃ ℓ : Fin m, E ℓ = (A, B)) :
    ¬ ∃ α : Fin n × Fin (2 * n) → F,
        (∀ ℓ, MvPolynomial.eval α (ipsCondenserEqs F E ℓ) = 0) ∧
        (∀ q, MvPolynomial.eval α (ipsInvBoolEqs F n q) = 0) := by
  rintro ⟨α, hcond_ev, hinv_ev⟩
  let M : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => α (i, Fin.castLE (by omega) j)
  let N : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => α (i, ⟨n + j.1, by omega⟩)
  have hMN : M * N = 1 := by
    ext i j
    have h := hinv_ev (.inl (i, j))
    simp only [ipsInvBoolEqs_inl, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, map_sub,
      map_sum, map_mul, ipsXMat_def, ipsYMat_def, Matrix.of_apply, eval_X] at h
    have heq : (∑ k : Fin n, α (i, Fin.castLE (by omega) k) * α (k, ⟨n + j.1, by omega⟩)) =
        if i = j then 1 else 0 := by
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte, map_one] at h ⊢; exact sub_eq_zero.1 h
      · simp only [hij, ↓reduceIte, map_zero, sub_zero] at h ⊢; exact h
    simpa [M, N, Matrix.mul_apply, Matrix.one_apply] using heq
  have hM_rank : M.rank = n := by
    have hdet1 : M.det * N.det = 1 := by
      rw [← Matrix.det_mul, hMN, Matrix.det_one]
    have hunit : IsUnit M :=
      (Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one hdet1))
    rw [Matrix.rank_of_isUnit M hunit, Fintype.card_fin]
  have hdet0 : ∀ A ∈ E₀, ∀ B ∈ E₀, (A * M * Bᵀ).det = 0 := by
    intro A hA B hB
    obtain ⟨ℓ, hℓ⟩ := hsurj A hA B hB
    have h := hcond_ev ℓ
    simp only [ipsCondenserEqs_def, hℓ] at h
    rw [RingHom.map_det] at h
    change ((A.map MvPolynomial.C * ipsXMat F n * (B.map MvPolynomial.C)ᵀ).map
      (MvPolynomial.eval α)).det = 0 at h
    have hmat : ((A.map MvPolynomial.C * ipsXMat F n * (B.map MvPolynomial.C)ᵀ).map
        (MvPolynomial.eval α)) = A * M * Bᵀ := by
      ext i j
      simp [Matrix.mul_apply, map_sum, map_mul, ipsXMat_def, M]
    rwa [hmat] at h
  have hlt := (rankCondenser_determinant_twoSided M E₀ hcond hcard).2 hdet0
  omega

end RankCondenserDeterminant

/-! ### 2. Theorems `thm:ips vac0 lb`, `cor:ips vac0 lb`, `thm:ips vf lb`, `prop:ips ub` -/

section IPSBounds

private noncomputable def ipsFstwPoly {F : Type*} [Field F] (n m : ℕ)
    (C : MvPolynomial ((Fin n × Fin (2 * n)) ⊕
      (Fin m ⊕ ((Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n)))) F) :
    MvPolynomial (Fin n × Fin (2 * n)) F :=
  1 - aeval (Sum.elim X (Sum.elim
    (fun _ : Fin m => (0 : MvPolynomial (Fin n × Fin (2 * n)) F))
    (ipsInvBoolEqs F n))) C

private theorem ips_fstw_det_ideal {F : Type*} [Field F] {n r m : ℕ}
    (E : Fin m → Matrix (Fin r) (Fin n) F × Matrix (Fin r) (Fin n) F)
    {C : MvPolynomial ((Fin n × Fin (2 * n)) ⊕
      (Fin m ⊕ ((Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n)))) F}
    (hC_ips : IsIPSRefutation (Sum.elim (ipsCondenserEqs F E) (ipsInvBoolEqs F n)) C) :
    ipsFstwPoly n m C ≠ 0 ∧ ipsFstwPoly n m C ∈ determinantalIdeal F n (2 * n) r := by
  obtain ⟨hf_ne, hf_span⟩ := general_fstw hC_ips (ipsInvBoolEqs_satisfiable F n)
  refine ⟨hf_ne, Ideal.span_le.2 ?_ hf_span⟩
  rintro _ ⟨ℓ, rfl⟩
  exact det_condenser_mem_determinantalIdeal (E ℓ).1 (E ℓ).2

/-- **Theorem `thm:ips vac0 lb`** (Andrews–Forbes §8):
conditional low-depth border circuit IPS lower bound. Suppose every simple product-depth-`(Δ + 1)`
border `ΣΠ` circuit computing `det_t(Z)` (in characteristic `0`) or `det_t(Z)^(p^k)` (in
characteristic `p > 0`) has size at least `lb`. Let `E : Fin m → F^{r × n} × F^{r × n}` be any
family of condenser matrix pairs (such as `E₀ ×ˢ E₀` for a weak `(r, L)`-lossless rank condenser
`E₀` with `|E₀| ≥ L + 1`, or the diagonal family `{(A, A) | A ∈ E₀}`), and let `C` be any IPS
refutation of `{det_r((E ℓ).1 X (E ℓ).2ᵀ) = 0, X Y - I_n = 0, X ⊙ X - X = 0, Y ⊙ Y - Y = 0}`.
If `t^3 + 2 ≤ r` and `D` is a simple product-depth-`Δ` border `ΣΠ` circuit for `C`, then
`lb ≤ D.size + (5 * n^2 + m) * (n + 4) + 6 * n^2 + 4`. -/
theorem ips_vac0_lb {F : Type*} [Field F] {n r m t Δ lb : ℕ}
    (htr : t ^ 3 + 2 ≤ r)
    (hlb : ∀ (k : ℕ) (P : SPCircuit F⸨X⸩ (t * t)),
      P.IsSimple → P.productDepth ≤ Δ + 1 →
      Approximates P.polynomial
        (if ringChar F = 0 then (genericMatrix F t).det
          else (genericMatrix F t).det ^ ((ringChar F) ^ k)) →
      lb ≤ P.size)
    (E : Fin m → Matrix (Fin r) (Fin n) F × Matrix (Fin r) (Fin n) F)
    {C : MvPolynomial ((Fin n × Fin (2 * n)) ⊕
      (Fin m ⊕ ((Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n)))) F}
    (hC_ips : IsIPSRefutation (Sum.elim (ipsCondenserEqs F E) (ipsInvBoolEqs F n)) C)
    {D : SPCircuit F⸨X⸩ (n * (2 * n) + (m + 3 * (n * n)))}
    (hD_simple : D.IsSimple) (hD_depth : D.productDepth ≤ Δ)
    (hD_approx : Approximates (rename (ipsVarEquiv n m) D.polynomial) C) :
    lb ≤ D.size + (n * (2 * n) + (m + 3 * (n * n))) * (n + 4) + 6 * (n * n) + 4 := by
  obtain ⟨hf_ne, hf_mem⟩ := ips_fstw_det_ideal E hC_ips
  let G := ipsGadgetSPCircuit F⸨X⸩ n m
  let D₁ : SPCircuit F⸨X⸩ (n * (2 * n)) := (oneSubSPCircuit F⸨X⸩).comp (D.comp G)
  have hD₁_simple : D₁.IsSimple := by
    have hDG : IsSimpleMulti (D.comp G) :=
      isSimpleMulti_comp hD_simple (isSimpleMulti_ipsGadgetSPCircuit F⸨X⸩ n m)
        (outputs_injective_ipsGadgetSPCircuit F⸨X⸩ n m)
    exact isSimpleMulti_comp (isSimpleMulti_oneSubSPCircuit F⸨X⸩) hDG
      (fun a b _ => by fin_cases a; fin_cases b; rfl)
  have hD₁_depth : D₁.productDepth ≤ Δ + 1 := by
    change Circuit.depthWith SigmaPiOp.mulCost ((oneSubSPCircuit F⸨X⸩).comp (D.comp G)) ≤ Δ + 1
    have h1 := Circuit.depthWith_comp_le SigmaPiOp.mulCost (oneSubSPCircuit F⸨X⸩) (D.comp G)
    have h2 := Circuit.depthWith_comp_le SigmaPiOp.mulCost D G
    have h3 : G.depthWith SigmaPiOp.mulCost ≤ 1 := productDepth_ipsGadgetSPCircuit_le F⸨X⸩ n m
    have h0 : (oneSubSPCircuit F⸨X⸩).depthWith SigmaPiOp.mulCost = 0 :=
      productDepth_oneSubSPCircuit F⸨X⸩
    have hD_depth' : D.depthWith SigmaPiOp.mulCost ≤ Δ := hD_depth
    omega
  have hD₁_size : D₁.size ≤ D.size + (n * (2 * n) + (m + 3 * (n * n))) * (n + 4) + 2 := by
    have h1 : D₁.size = G.size + D.size + 2 := by
      simp [D₁, Circuit.size_comp, size_oneSubSPCircuit]
    have h2 : G.size ≤ (n * (2 * n) + (m + 3 * (n * n))) * (n + 4) :=
      size_ipsGadgetSPCircuit_le F⸨X⸩ n m
    omega
  have hD₁_approx : Approximates (rename finProdFinEquiv.symm D₁.polynomial) (ipsFstwPoly n m C) :=
    approximates_oneSub_ipsGadget hD_approx
  obtain ⟨h, hh_eq, hh_approx⟩ := approximates_iff_exists_powerSeries.1 hD₁_approx
  obtain ⟨k, Φ, N, hN, _, hΦ_approx⟩ := proj_to_det hf_mem hf_ne hh_approx htr
  let D₁' : SPCircuit F⸨X⸩ (n * (2 * n)) := spCircuitMapConst (scaleLaurentSeries F N hN) D₁
  have hD₁'_simple : D₁'.IsSimple := isSimpleMulti_spCircuitMapConst _ hD₁_simple
  have hD₁'_poly : D₁'.polynomial =
      MvPolynomial.map (scaleLaurentSeries F N hN) D₁.polynomial := by
    change (spCircuitMapConst (scaleLaurentSeries F N hN) D₁).eval
        (sigmaPiInterpretationWith F⸨X⸩ MvPolynomial.C) X 0 = _
    exact eval_spCircuitMapConst (scaleLaurentSeries F N hN) D₁ 0
  have hscale_eq : MvPolynomial.map ((substDeltaPow F N hN).comp HahnSeries.C) h =
      rename finProdFinEquiv.symm D₁'.polynomial := by
    rw [substDeltaPow_comp_C_eq_scaleLaurentSeries N hN, ← MvPolynomial.map_map, hh_eq,
      MvPolynomial.map_rename, hD₁'_poly]
  obtain ⟨P, hP_simple, hP_depth, hP_size, hP_poly⟩ :=
    spCircuitComposeDepthThree Φ D₁' hD₁'_simple
  have hP_approx : Approximates P.polynomial
      (if ringChar F = 0 then (genericMatrix F t).det
        else (genericMatrix F t).det ^ ((ringChar F) ^ k)) := by
    rw [hP_poly, ← hscale_eq]
    exact hΦ_approx
  have hP_depth' : P.productDepth ≤ Δ + 1 := by
    have hD₁'_depth : D₁'.productDepth = D₁.productDepth :=
      depthWith_spCircuitMapConst (scaleLaurentSeries F N hN) D₁
    omega
  have hlbP := hlb k P hP_simple hP_depth' hP_approx
  have hD₁'_size : D₁'.size = D₁.size := size_spCircuitMapConst _ D₁
  have h3nm : 3 * (n * (2 * n)) = 6 * (n * n) := by ring
  omega

/-- **Corollary `cor:ips vac0 lb`** (Andrews–Forbes §8):
over any characteristic-zero field `F`, for any `r ≤ n` large enough that
`32 * (Δ + 1) * 4 ^ (Δ + 1) ≤ Nat.log 2 (Nat.log 2 r)`, there exists an explicit weak
`(r, r * (n - r))`-lossless rank condenser `E₀ ⊆ F^{r × n}` of size `r * (n - r) + 1` such that
the two-sided rank-condenser system of `m = (r * (n - r) + 1)^2` determinant equations plus
`3 * n^2` invertibility/booleanity equations is unsatisfiable, and every simple product-depth-`Δ`
border `ΣΠ` circuit `D` computing any IPS refutation `C` of this system satisfies
`2 ^ ((log_2 r) ^ (1 + exp(-5 * (Δ + 1)))) ≤ D.size + (5 * n^2 + m) * (n + 4) + 2 * n^2 + 3`. -/
theorem ips_vac0_lb_unconditional {F : Type*} [Field F] [CharZero F] {n r Δ : ℕ}
    (hrn : r ≤ n) (hr_large : 32 * (Δ + 1) * 4 ^ (Δ + 1) ≤ Nat.log 2 (Nat.log 2 r)) :
    ∃ (E₀ : Finset (Matrix (Fin r) (Fin n) F))
      (E : Fin ((r * (n - r) + 1) * (r * (n - r) + 1)) →
        Matrix (Fin r) (Fin n) F × Matrix (Fin r) (Fin n) F),
      IsWeakLosslessRankCondenser r (r * (n - r)) E₀ ∧
      E₀.card = r * (n - r) + 1 ∧
      (∀ A ∈ E₀, ∀ B ∈ E₀, ∃ ℓ, E ℓ = (A, B)) ∧
      (¬ ∃ α : Fin n × Fin (2 * n) → F,
        (∀ ℓ, MvPolynomial.eval α (ipsCondenserEqs F E ℓ) = 0) ∧
        (∀ q, MvPolynomial.eval α (ipsInvBoolEqs F n q) = 0)) ∧
      (∀ (C : MvPolynomial ((Fin n × Fin (2 * n)) ⊕
          (Fin ((r * (n - r) + 1) * (r * (n - r) + 1)) ⊕
            ((Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n)))) F),
        IsIPSRefutation (Sum.elim (ipsCondenserEqs F E) (ipsInvBoolEqs F n)) C →
        ∀ (D : SPCircuit F⸨X⸩
            (n * (2 * n) + ((r * (n - r) + 1) * (r * (n - r) + 1) + 3 * (n * n)))),
          D.IsSimple → D.productDepth ≤ Δ →
          Approximates
            (rename (ipsVarEquiv n ((r * (n - r) + 1) * (r * (n - r) + 1))) D.polynomial) C →
          (2 : ℝ) ^ ((Nat.log 2 r : ℝ) ^ (1 + Real.exp (-5 * ((Δ + 1 : ℕ) : ℝ)))) ≤
            ((D.size + (n * (2 * n) + ((r * (n - r) + 1) * (r * (n - r) + 1) + 3 * (n * n))) *
              (n + 4) + 2 + n * (2 * n) + 1 : ℕ) : ℝ)) := by
  classical
  set q := r * (n - r) + 1
  let S : Finset F := (Finset.range q).image (fun k : ℕ => ((k + 1 : ℕ) : F))
  have hS0 : (0 : F) ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro k _ hk
    exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero k) hk
  have hS_card : S.card = q := by
    rw [Finset.card_image_of_injective _ (fun a b hab => by
      have := Nat.cast_injective (R := F) hab; omega), Finset.card_range]
  have hω : Function.Injective (fun j : Fin n => (2 : F) ^ (j : ℕ)) := by
    intro a b hab
    have hnat : (2 : ℕ) ^ (a : ℕ) = 2 ^ (b : ℕ) :=
      Nat.cast_injective (R := F) (by simpa using hab)
    exact Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 2) hnat)
  let E₀ : Finset (Matrix (Fin r) (Fin n) F) := S.image (vandermondeCondenser r n (2 : F))
  have hcond : IsWeakLosslessRankCondenser r (r * (n - r)) E₀ :=
    rank_condenser_construction hrn hω S hS0
  have hr2 : 2 ≤ r := by
    have h4 : 4 ≤ 4 ^ (Δ + 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < 4) (Nat.succ_pos Δ)
    have hlog2 : 1 ≤ Nat.log 2 (Nat.log 2 r) := by nlinarith
    have hlog1 : 2 ≤ Nat.log 2 r := by
      have h0 : Nat.log 2 r ≠ 0 := by intro h; simp [h] at hlog2
      exact (by norm_num : 2 ≤ 2 ^ 1).trans ((Nat.pow_le_pow_right (by omega) hlog2).trans
        (Nat.pow_log_le_self 2 h0))
    have hr0 : r ≠ 0 := by intro h; simp [h] at hlog1
    exact (by norm_num : 2 ≤ 2 ^ 2).trans ((Nat.pow_le_pow_right (by omega) hlog1).trans
      (Nat.pow_log_le_self 2 hr0))
  have hE₀_card : E₀.card = q := by
    rw [← hS_card]
    refine Finset.card_image_of_injective _ fun α β hab => ?_
    have h01 := congrFun (congrFun hab ⟨0, by omega⟩) ⟨1, by omega⟩
    simpa [vandermondeCondenser_def] using h01
  let eE : Fin q ≃ E₀ := (Fintype.equivFinOfCardEq (by simp [hE₀_card])).symm
  let E : Fin (q * q) → Matrix (Fin r) (Fin n) F × Matrix (Fin r) (Fin n) F := fun ℓ =>
    let p := finProdFinEquiv.symm ℓ
    ((eE p.1).1, (eE p.2).1)
  have hsurj : ∀ A ∈ E₀, ∀ B ∈ E₀, ∃ ℓ, E ℓ = (A, B) := by
    intro A hA B hB
    refine ⟨finProdFinEquiv (eE.symm ⟨A, hA⟩, eE.symm ⟨B, hB⟩), ?_⟩
    dsimp only [E]
    rw [Equiv.symm_apply_apply]
    simp
  refine ⟨E₀, E, hcond, hE₀_card, hsurj,
    ipsTwoSidedSystem_unsatisfiable hrn E₀ hcond (by omega) E hsurj, ?_⟩
  intro C hC_ips D hD_simple hD_depth hD_approx
  let m := q * q
  obtain ⟨hf_ne, hf_mem⟩ := ips_fstw_det_ideal E hC_ips
  let G := ipsGadgetSPCircuit F⸨X⸩ n m
  let D₁ : SPCircuit F⸨X⸩ (n * (2 * n)) := (oneSubSPCircuit F⸨X⸩).comp (D.comp G)
  have hD₁_simple : D₁.IsSimple := by
    have hDG : IsSimpleMulti (D.comp G) :=
      isSimpleMulti_comp hD_simple (isSimpleMulti_ipsGadgetSPCircuit F⸨X⸩ n m)
        (outputs_injective_ipsGadgetSPCircuit F⸨X⸩ n m)
    exact isSimpleMulti_comp (isSimpleMulti_oneSubSPCircuit F⸨X⸩) hDG
      (fun a b _ => by fin_cases a; fin_cases b; rfl)
  have hD₁_depth : D₁.productDepth ≤ Δ + 1 := by
    change Circuit.depthWith SigmaPiOp.mulCost ((oneSubSPCircuit F⸨X⸩).comp (D.comp G)) ≤ Δ + 1
    have h1 := Circuit.depthWith_comp_le SigmaPiOp.mulCost (oneSubSPCircuit F⸨X⸩) (D.comp G)
    have h2 := Circuit.depthWith_comp_le SigmaPiOp.mulCost D G
    have h3 : G.depthWith SigmaPiOp.mulCost ≤ 1 := productDepth_ipsGadgetSPCircuit_le F⸨X⸩ n m
    have h0 : (oneSubSPCircuit F⸨X⸩).depthWith SigmaPiOp.mulCost = 0 :=
      productDepth_oneSubSPCircuit F⸨X⸩
    have hD_depth' : D.depthWith SigmaPiOp.mulCost ≤ Δ := hD_depth
    omega
  have hD₁_size : D₁.size ≤ D.size + (n * (2 * n) + (m + 3 * (n * n))) * (n + 4) + 2 := by
    have h1 : D₁.size = G.size + D.size + 2 := by
      simp [D₁, Circuit.size_comp, size_oneSubSPCircuit]
    have h2 : G.size ≤ (n * (2 * n) + (m + 3 * (n * n))) * (n + 4) :=
      size_ipsGadgetSPCircuit_le F⸨X⸩ n m
    omega
  have hD₁_approx : Approximates (rename finProdFinEquiv.symm D₁.polynomial) (ipsFstwPoly n m C) :=
    approximates_oneSub_ipsGadget hD_approx
  have hlb := const_depth_det_ideal_lb_circuit hf_mem hf_ne (Or.inl ringChar.eq_zero)
    (Nat.succ_pos Δ) hr_large hD₁_simple hD₁_depth hD₁_approx
  have hcast_le : ((D₁.size + n * (2 * n) + 1 : ℕ) : ℝ) ≤
      ((D.size + (n * (2 * n) + (m + 3 * (n * n))) * (n + 4) + 2 + n * (2 * n) + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show D₁.size + n * (2 * n) + 1 ≤
      D.size + (n * (2 * n) + (m + 3 * (n * n))) * (n + 4) + 2 + n * (2 * n) + 1 by omega)
  refine hlb.trans ?_
  simpa [m, Nat.cast_add, Nat.cast_mul, add_assoc] using hcast_le

/-- **Theorem `thm:ips vf lb`** (Andrews–Forbes §8):
conditional border formula IPS lower bound. Suppose every border `ΣΠ` formula computing `det_t(Z)`
(in characteristic `0`) or `det_t(Z)^(p^k)` (in characteristic `p > 0`) has node count at least
`lb`. Let `C` be any IPS refutation of `{det_r((E ℓ).1 X (E ℓ).2ᵀ) = 0, X Y - I_n = 0, ...}`, and
let `Ψ` be a border `ΣΠ` formula computing `C`. Whenever `t^3 + 2 ≤ r`, we have
`lb ≤ (Ψ.nodeCount * (3 * n + 7) + 2) * (t * t + 2) + 2`. -/
theorem ips_vf_lb {F : Type*} [Field F] {n r m t lb : ℕ}
    (htr : t ^ 3 + 2 ≤ r)
    (hlb : ∀ (k : ℕ) (Θ : SPFormula F⸨X⸩ (t * t)),
      Approximates Θ.polynomial
        (if ringChar F = 0 then (genericMatrix F t).det
          else (genericMatrix F t).det ^ ((ringChar F) ^ k)) →
      lb ≤ Θ.nodeCount)
    (E : Fin m → Matrix (Fin r) (Fin n) F × Matrix (Fin r) (Fin n) F)
    {C : MvPolynomial ((Fin n × Fin (2 * n)) ⊕
      (Fin m ⊕ ((Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n)))) F}
    (hC_ips : IsIPSRefutation (Sum.elim (ipsCondenserEqs F E) (ipsInvBoolEqs F n)) C)
    {Ψ : SPFormula F⸨X⸩ (n * (2 * n) + (m + 3 * (n * n)))}
    (hΨ_approx : Approximates (rename (ipsVarEquiv n m) Ψ.polynomial) C) :
    lb ≤ (Ψ.nodeCount * (3 * n + 7) + 2) * (t * t + 2) + 2 := by
  obtain ⟨hf_ne, hf_mem⟩ := ips_fstw_det_ideal E hC_ips
  let Ψ₁ : SPFormula F⸨X⸩ (n * (2 * n)) :=
    SPFormula.add ![(1 : F⸨X⸩), (-1 : F⸨X⸩)]
      ![SPFormula.const 1, Ψ.bind (ipsGadgetCoordFormula F⸨X⸩ n m)]
  have hΨ₁_size : Ψ₁.nodeCount ≤ Ψ.nodeCount * (3 * n + 7) + 2 := by
    have hbind := nodeCount_spFormula_bind_le (B := 3 * n + 7) (by omega) Ψ
      (ipsGadgetCoordFormula F⸨X⸩ n m) (nodeCount_ipsGadgetCoordFormula_le F⸨X⸩ n m)
    simp only [Ψ₁, SPFormula.add, SPFormula.const, Formula.nodeCount_gate, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_zero]
    omega
  have hΨ₁_approx : Approximates (rename finProdFinEquiv.symm Ψ₁.polynomial) (ipsFstwPoly n m C) :=
    approximates_oneSub_ipsGadgetFormula hΨ_approx
  obtain ⟨h, hh_eq, hh_approx⟩ := approximates_iff_exists_powerSeries.1 hΨ₁_approx
  obtain ⟨k, Φ, N, hN, _, hΦ_approx⟩ := proj_to_det hf_mem hf_ne hh_approx htr
  let Ψ₁' := spFormulaMapConst (scaleLaurentSeries F N hN) Ψ₁
  let Θ := spFormulaComposeDepthThree Φ Ψ₁'
  have hscale_eq : MvPolynomial.map ((substDeltaPow F N hN).comp HahnSeries.C) h =
      rename finProdFinEquiv.symm Ψ₁'.polynomial := by
    rw [substDeltaPow_comp_C_eq_scaleLaurentSeries N hN, ← MvPolynomial.map_map, hh_eq,
      MvPolynomial.map_rename, polynomial_spFormulaMapConst]
  have hΘ_approx : Approximates Θ.polynomial
      (if ringChar F = 0 then (genericMatrix F t).det
        else (genericMatrix F t).det ^ ((ringChar F) ^ k)) := by
    rw [polynomial_spFormulaComposeDepthThree, ← hscale_eq]
    exact hΦ_approx
  have hlbΘ := hlb k Θ hΘ_approx
  have hΘ_size : Θ.nodeCount ≤ Ψ₁.nodeCount * (t * t + 2) + 2 :=
    (nodeCount_spFormulaComposeDepthThree_le Φ Ψ₁').trans (by simp [Ψ₁'])
  calc lb ≤ Θ.nodeCount := hlbΘ
    _ ≤ Ψ₁.nodeCount * (t * t + 2) + 2 := hΘ_size
    _ ≤ (Ψ.nodeCount * (3 * n + 7) + 2) * (t * t + 2) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hΨ₁_size) 2

private def ipsUbVarEquiv (n : ℕ) :
    Fin (n * (2 * n) + (1 + n * n)) ≃ (Fin n × Fin (2 * n)) ⊕ (Unit ⊕ (Fin n × Fin n)) :=
  finSumFinEquiv.symm.trans
    (Equiv.sumCongr finProdFinEquiv.symm
      (finSumFinEquiv.symm.trans
        (Equiv.sumCongr
          { toFun := fun _ => (), invFun := fun _ => 0,
            left_inv := fun i => (Fin.eq_zero i).symm, right_inv := fun _ => rfl }
          finProdFinEquiv.symm)))

private noncomputable def ipsUbFormula (F : Type*) [Field F] (n : ℕ) :
    Formula (oracleSigmaPiSignature F⸨X⸩ (n * n)) (n * (2 * n) + (1 + n * n)) :=
  let N := n * (2 * n) + (1 + n * n)
  let eVar := ipsUbVarEquiv n
  let wIdx : Fin N := eVar.symm (Sum.inr (Sum.inl ()))
  let yIdx : Fin (n * n) → Fin N := fun k =>
    let p := finProdFinEquiv.symm k
    eVar.symm (Sum.inl (p.1, ⟨n + p.2.1, by omega⟩))
  let zIdx : Fin (n * n) → Fin N := fun k =>
    eVar.symm (Sum.inr (Sum.inr (finProdFinEquiv.symm k)))
  let cOne : Formula (oracleSigmaPiSignature F⸨X⸩ (n * n)) N :=
    Formula.gate (OracleSigmaPiOp.const 1) Fin.elim0
  let zEntry : Fin (n * n) → Formula (oracleSigmaPiSignature F⸨X⸩ (n * n)) N := fun k =>
    if (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm k).2 then
      Formula.gate (OracleSigmaPiOp.add 2 ![(1 : F⸨X⸩), 1]) ![Formula.input (zIdx k), cOne]
    else
      Formula.input (zIdx k)
  let zOracle : Formula (oracleSigmaPiSignature F⸨X⸩ (n * n)) N :=
    Formula.gate OracleSigmaPiOp.oracle zEntry
  let yOracle : Formula (oracleSigmaPiSignature F⸨X⸩ (n * n)) N :=
    Formula.gate OracleSigmaPiOp.oracle (fun k => Formula.input (yIdx k))
  let wMulY : Formula (oracleSigmaPiSignature F⸨X⸩ (n * n)) N :=
    Formula.gate (OracleSigmaPiOp.mul 2) ![Formula.input wIdx, yOracle]
  Formula.gate (OracleSigmaPiOp.add 3 ![(1 : F⸨X⸩), -1, 1]) ![cOne, zOracle, wMulY]

private theorem size_ipsUbFormula (F : Type*) [Field F] (n : ℕ) :
    (ipsUbFormula F n).size = 2 * n + 5 := by
  unfold ipsUbFormula
  dsimp only
  set N := n * (2 * n) + (1 + n * n)
  set eVar := ipsUbVarEquiv n
  let wIdx : Fin N := eVar.symm (Sum.inr (Sum.inl ()))
  let yIdx : Fin (n * n) → Fin N := fun k =>
    let p := finProdFinEquiv.symm k
    eVar.symm (Sum.inl (p.1, ⟨n + p.2.1, by omega⟩))
  let zIdx : Fin (n * n) → Fin N := fun k =>
    eVar.symm (Sum.inr (Sum.inr (finProdFinEquiv.symm k)))
  let cOne : Formula (oracleSigmaPiSignature F⸨X⸩ (n * n)) N :=
    Formula.gate (OracleSigmaPiOp.const 1) Fin.elim0
  let zEntry : Fin (n * n) → Formula (oracleSigmaPiSignature F⸨X⸩ (n * n)) N := fun k =>
    if (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm k).2 then
      Formula.gate (OracleSigmaPiOp.add 2 ![(1 : F⸨X⸩), 1]) ![Formula.input (zIdx k), cOne]
    else
      Formula.input (zIdx k)
  let zOracle : Formula (oracleSigmaPiSignature F⸨X⸩ (n * n)) N :=
    Formula.gate OracleSigmaPiOp.oracle zEntry
  let yOracle : Formula (oracleSigmaPiSignature F⸨X⸩ (n * n)) N :=
    Formula.gate OracleSigmaPiOp.oracle (fun k => Formula.input (yIdx k))
  let wMulY : Formula (oracleSigmaPiSignature F⸨X⸩ (n * n)) N :=
    Formula.gate (OracleSigmaPiOp.mul 2) ![Formula.input wIdx, yOracle]
  have hcOne_sz : cOne.size = 1 := by
    change (∑ j : Fin 0,
      (Fin.elim0 j : Formula (oracleSigmaPiSignature F⸨X⸩ (n * n)) N).size) + 1 = 1
    simp
  have hz_sum : ∑ k : Fin (n * n), (zEntry k).size = 2 * n := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [zEntry, Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    have hrow : ∀ i : Fin n,
        ∑ j : Fin n, (if i = j then
          Formula.gate (σ := oracleSigmaPiSignature F⸨X⸩ (n * n))
            (OracleSigmaPiOp.add 2 ![(1 : F⸨X⸩), 1])
            ![Formula.input (zIdx (finProdFinEquiv (i, j))), cOne]
        else Formula.input (zIdx (finProdFinEquiv (i, j)))).size = 2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        change (∑ u : Fin 2,
          (![Formula.input (zIdx (finProdFinEquiv (i, i))), cOne] u).size) + 1 = 2
        rw [Fin.sum_univ_two]
        simp [hcOne_sz]
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp [hrow, mul_comm]
  have hy_sum : ∑ k : Fin (n * n),
      (Formula.input (yIdx k) : Formula (oracleSigmaPiSignature F⸨X⸩ (n * n)) N).size = 0 := by
    simp
  have hzOr_sz : zOracle.size = 2 * n + 1 := by
    change (∑ k : Fin (n * n), (zEntry k).size) + 1 = 2 * n + 1
    rw [hz_sum]
  have hyOr_sz : yOracle.size = 1 := by
    change (∑ k : Fin (n * n),
      (Formula.input (yIdx k) : Formula (oracleSigmaPiSignature F⸨X⸩ (n * n)) N).size) + 1 = 1
    rw [hy_sum]
  have hwMul_sz : wMulY.size = 2 := by
    change (∑ u : Fin 2, (![Formula.input wIdx, yOracle] u).size) + 1 = 2
    rw [Fin.sum_univ_two]
    simp [hyOr_sz]
  change (∑ u : Fin 3, (![cOne, zOracle, wMulY] u).size) + 1 = 2 * n + 5
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, hcOne_sz, hzOr_sz, hwMul_sz]
  omega

private theorem depthWith_ipsUbFormula (F : Type*) [Field F] (n : ℕ) :
    let cost : (oracleSigmaPiSignature F⸨X⸩ (n * n)).Op → ℕ := OracleSigmaPiOp.mulCost
    (ipsUbFormula F n).depthWith cost ≤ 1 := by
  intro cost
  unfold ipsUbFormula
  dsimp only
  set N := n * (2 * n) + (1 + n * n)
  set eVar := ipsUbVarEquiv n
  let wIdx : Fin N := eVar.symm (Sum.inr (Sum.inl ()))
  let yIdx : Fin (n * n) → Fin N := fun k =>
    let p := finProdFinEquiv.symm k
    eVar.symm (Sum.inl (p.1, ⟨n + p.2.1, by omega⟩))
  let zIdx : Fin (n * n) → Fin N := fun k =>
    eVar.symm (Sum.inr (Sum.inr (finProdFinEquiv.symm k)))
  let cOne : Formula (oracleSigmaPiSignature F⸨X⸩ (n * n)) N :=
    Formula.gate (OracleSigmaPiOp.const 1) Fin.elim0
  let zEntry : Fin (n * n) → Formula (oracleSigmaPiSignature F⸨X⸩ (n * n)) N := fun k =>
    if (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm k).2 then
      Formula.gate (OracleSigmaPiOp.add 2 ![(1 : F⸨X⸩), 1]) ![Formula.input (zIdx k), cOne]
    else
      Formula.input (zIdx k)
  let zOracle : Formula (oracleSigmaPiSignature F⸨X⸩ (n * n)) N :=
    Formula.gate OracleSigmaPiOp.oracle zEntry
  let yOracle : Formula (oracleSigmaPiSignature F⸨X⸩ (n * n)) N :=
    Formula.gate OracleSigmaPiOp.oracle (fun k => Formula.input (yIdx k))
  let wMulY : Formula (oracleSigmaPiSignature F⸨X⸩ (n * n)) N :=
    Formula.gate (OracleSigmaPiOp.mul 2) ![Formula.input wIdx, yOracle]
  have hcOne_dp : cOne.depthWith cost = 0 := by
    change (Finset.univ.sup fun u : Fin 0 =>
      (Fin.elim0 u : Formula (oracleSigmaPiSignature F⸨X⸩ (n * n)) N).depthWith cost) + 0 = 0
    simp
  have hzEntry_dp : ∀ k, (zEntry k).depthWith cost = 0 := by
    intro k
    simp only [zEntry]
    split_ifs
    · change (Finset.univ.sup fun u : Fin 2 =>
        (![Formula.input (zIdx k), cOne] u).depthWith cost) + 0 = 0
      rw [add_zero]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun u _ => ?_)
      fin_cases u
      · exact (Formula.depthWith_input cost (zIdx k)).le
      · simpa using hcOne_dp.le
    · exact Formula.depthWith_input cost (zIdx k)
  have hzOr_dp : zOracle.depthWith cost = 0 := by
    change (Finset.univ.sup fun k : Fin (n * n) => (zEntry k).depthWith cost) + 0 = 0
    rw [add_zero]
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun k _ => (hzEntry_dp k).le)
  have hyOr_dp : yOracle.depthWith cost = 0 := by
    change (Finset.univ.sup fun k : Fin (n * n) =>
      (Formula.input (yIdx k) : Formula (oracleSigmaPiSignature F⸨X⸩ (n * n)) N).depthWith cost) +
      0 = 0
    rw [add_zero]
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun k _ => (Formula.depthWith_input cost _).le)
  have hwMul_dp : wMulY.depthWith cost ≤ 1 := by
    change (Finset.univ.sup fun u : Fin 2 =>
      (![Formula.input wIdx, yOracle] u).depthWith cost) + 1 ≤ 1
    have hsup : Finset.univ.sup (fun u : Fin 2 =>
        (![Formula.input wIdx, yOracle] u).depthWith cost) = 0 := by
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun u _ => ?_)
      fin_cases u
      · exact (Formula.depthWith_input cost wIdx).le
      · simpa using hyOr_dp.le
    rw [hsup]
  change (Finset.univ.sup fun u : Fin 3 =>
    (![cOne, zOracle, wMulY] u).depthWith cost) + 0 ≤ 1
  rw [add_zero]
  refine Finset.sup_le fun u _ => ?_
  fin_cases u
  · exact hcOne_dp.le.trans (by omega)
  · exact hzOr_dp.le.trans (by omega)
  · exact hwMul_dp

private theorem eval_ipsUbFormula (F : Type*) [Field F] (n : ℕ) :
    let eVar := ipsUbVarEquiv n
    let C : MvPolynomial ((Fin n × Fin (2 * n)) ⊕ (Unit ⊕ (Fin n × Fin n))) F :=
      1 - (Matrix.of fun i j => X (Sum.inr (Sum.inr (i, j))) + if i = j then 1 else 0).det +
        X (Sum.inr (Sum.inl ())) *
          (Matrix.of fun i j => X (Sum.inl (i, ⟨n + j.1, by omega⟩))).det
    (ipsUbFormula F n).eval
        (oracleSigmaPiInterpretation (MvPolynomial.map HahnSeries.C (genericMatrix F n).det)) X =
      MvPolynomial.map HahnSeries.C (rename eVar.symm C) := by
  intro eVar C
  have hdet_map : MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) (genericMatrix F n).det =
      (genericMatrix F⸨X⸩ n).det := by
    rw [← map_genericMatrix (HahnSeries.C : F →+* F⸨X⸩) n, RingHom.map_det]; rfl
  rw [hdet_map]
  let N := n * (2 * n) + (1 + n * n)
  let I := oracleSigmaPiInterpretation (N := N) (genericMatrix F⸨X⸩ n).det
  have htop_eval : (ipsUbFormula F n).eval I X =
      1 - (Matrix.of fun i j : Fin n =>
        (X (eVar.symm (Sum.inr (Sum.inr (i, j)))) : MvPolynomial (Fin N) F⸨X⸩) +
          if i = j then 1 else 0).det +
        X (eVar.symm (Sum.inr (Sum.inl ()))) * (Matrix.of fun i j : Fin n =>
          (X (eVar.symm (Sum.inl (i, ⟨n + j.1, by omega⟩))) :
            MvPolynomial (Fin N) F⸨X⸩)).det := by
    unfold ipsUbFormula
    dsimp only [Formula.eval, I, oracleSigmaPiInterpretation_add]
    refine (Fin.sum_univ_three _).trans ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, map_one, map_neg, one_mul, neg_mul, sub_eq_add_neg]
    dsimp only [Formula.eval, oracleSigmaPiInterpretation_const,
      oracleSigmaPiInterpretation_oracle, oracleSigmaPiInterpretation_mul]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (map_one _) (congrArg Neg.neg ?_))
      ((Fin.prod_univ_two _).trans ?_)
    · refine (RingHom.map_det (aeval (S₁ := MvPolynomial (Fin N) F⸨X⸩) _).toRingHom
          (genericMatrix F⸨X⸩ n)).trans
        (congrArg Matrix.det (Matrix.ext fun i j => ?_))
      dsimp only [Matrix.of_apply]
      refine (aeval_X _ (finProdFinEquiv (i, j))).trans ?_
      refine (congrArg (fun p : Fin n × Fin n =>
        (if p.1 = p.2 then
          Formula.gate (σ := oracleSigmaPiSignature F⸨X⸩ (n * n))
            (OracleSigmaPiOp.add 2 ![(1 : F⸨X⸩), 1])
            ![Formula.input ((ipsUbVarEquiv n).symm (Sum.inr (Sum.inr p))),
              Formula.gate (σ := oracleSigmaPiSignature F⸨X⸩ (n * n))
                (OracleSigmaPiOp.const (1 : F⸨X⸩)) Fin.elim0]
        else Formula.input ((ipsUbVarEquiv n).symm (Sum.inr (Sum.inr p)))).eval I X)
        (Equiv.symm_apply_apply finProdFinEquiv (i, j))).trans ?_
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        dsimp only [Formula.eval, I, oracleSigmaPiInterpretation_add]
        refine (Fin.sum_univ_two _).trans ?_
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_mul]
        dsimp only [Formula.eval, oracleSigmaPiInterpretation_const]
        exact congrArg (X _ + ·) (map_one _)
      · simp only [hij, ↓reduceIte, add_zero]
        rfl
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [Formula.eval, oracleSigmaPiInterpretation_oracle]
      refine congrArg (X (eVar.symm (Sum.inr (Sum.inl ()))) * ·)
        ((RingHom.map_det (aeval (S₁ := MvPolynomial (Fin N) F⸨X⸩) _).toRingHom
            (genericMatrix F⸨X⸩ n)).trans
          (congrArg Matrix.det (Matrix.ext fun i j => ?_)))
      dsimp only [Matrix.of_apply]
      refine (aeval_X _ (finProdFinEquiv (i, j))).trans ?_
      have hp := Equiv.symm_apply_apply finProdFinEquiv (i, j)
      refine congrArg (X : Fin N → MvPolynomial (Fin N) F⸨X⸩) (congrArg eVar.symm
        (congrArg Sum.inl (Prod.ext ?_ (Fin.ext ?_))))
      · dsimp only; rw [hp]
      · dsimp only; rw [hp]
  rw [htop_eval]
  simp only [C, map_add, map_sub, map_one, map_mul, rename_X, map_X,
    ← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  · congr 1
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      RingHom.coe_coe, map_add, rename_X, map_X]
    split_ifs <;> simp
  · congr 1
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    simp

/-- **Proposition `prop:ips ub`** (Andrews–Forbes §8):
for the unsatisfiable system `{det_n(X) = 0, X Y - I_n = 0}` over any field `F`:
1. The polynomial `C(X, Y, w, Z) := 1 - det_n(Z + I_n) + w * det_n(Y)` is an IPS refutation of
   `{det_n(X) = 0, X Y - I_n = 0}` computed by an exact `det_n`-oracle `SPOracleCircuit` of
   size `≤ 2 * n + 5` and product-depth `≤ 1` (depth-three oracle circuit).
2. For any power-series approximation `h(A, δ) = det_n(A) + O(δ)`, there exists `N ≥ 1` and a
   `(h(·, ε^N))`-oracle `SPOracleCircuit` of the same size `≤ 2 * n + 5` and product-depth `≤ 1`
   approximating `C(X, Y, w, Z)`. -/
theorem ips_ub (F : Type*) [Field F] (n : ℕ) :
    let fs : Unit ⊕ (Fin n × Fin n) → MvPolynomial (Fin n × Fin (2 * n)) F :=
      Sum.elim (fun _ => (ipsXMat F n).det) (fun ⟨i, j⟩ => (ipsXMat F n * ipsYMat F n - 1) i j)
    let eVar : Fin (n * (2 * n) + (1 + n * n)) ≃
        (Fin n × Fin (2 * n)) ⊕ (Unit ⊕ (Fin n × Fin n)) :=
      finSumFinEquiv.symm.trans
        (Equiv.sumCongr finProdFinEquiv.symm
          (finSumFinEquiv.symm.trans
            (Equiv.sumCongr
              { toFun := fun _ => (), invFun := fun _ => 0,
                left_inv := fun i => (Fin.eq_zero i).symm, right_inv := fun _ => rfl }
              finProdFinEquiv.symm)))
    let C : MvPolynomial ((Fin n × Fin (2 * n)) ⊕ (Unit ⊕ (Fin n × Fin n))) F :=
      1 - (Matrix.of fun i j => X (Sum.inr (Sum.inr (i, j))) + if i = j then 1 else 0).det +
        X (Sum.inr (Sum.inl ())) *
          (Matrix.of fun i j => X (Sum.inl (i, ⟨n + j.1, by omega⟩))).det
    IsIPSRefutation fs C ∧
    (∃ Φ : SPOracleCircuit F⸨X⸩ (n * (2 * n) + (1 + n * n)) (n * n),
      Φ.size ≤ 2 * n + 5 ∧ Φ.productDepth ≤ 1 ∧
      SPOracleCircuit.polynomial Φ (MvPolynomial.map HahnSeries.C (genericMatrix F n).det) =
        MvPolynomial.map HahnSeries.C (rename eVar.symm C)) ∧
    (∀ (h : MvPolynomial (Fin (n * n)) (PowerSeries F)),
      PowerSeriesApproximates h (genericMatrix F n).det →
      ∃ (N : ℕ) (hN : 1 ≤ N) (Φ' : SPOracleCircuit F⸨X⸩ (n * (2 * n) + (1 + n * n)) (n * n)),
        Φ'.size ≤ 2 * n + 5 ∧ Φ'.productDepth ≤ 1 ∧
        Approximates (SPOracleCircuit.polynomial Φ'
          (MvPolynomial.map ((substDeltaPow F N hN).comp HahnSeries.C) h))
          (rename eVar.symm C)) := by
  intro fs eVar C
  have hC_ips : IsIPSRefutation fs C := by
    constructor
    · simp only [C, map_add, map_sub, map_one, map_mul, aeval_X, Sum.elim_inr, zero_mul, add_zero]
      have hdet1 : aeval
          (Sum.elim X (fun _ : Unit ⊕ Fin n × Fin n =>
            (0 : MvPolynomial (Fin n × Fin (2 * n)) F)))
          (Matrix.of fun i j : Fin n =>
            (X (Sum.inr (Sum.inr (i, j))) : MvPolynomial _ F) + if i = j then 1 else 0).det =
            1 := by
        trans (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin (2 * n)) F)).det
        · rw [← AlgHom.coe_toRingHom, RingHom.map_det]
          refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
            RingHom.coe_coe, map_add, aeval_X, Sum.elim_inr, zero_add, Matrix.one_apply]
          split_ifs <;> simp
        · exact Matrix.det_one
      rw [hdet1, sub_self]
    · simp only [C, map_add, map_sub, map_one, map_mul, aeval_X, Sum.elim_inr, fs, Sum.elim_inl]
      have hdetXY : aeval (Sum.elim X (Sum.elim (fun _ : Unit => (ipsXMat F n).det)
          (fun p : Fin n × Fin n => (ipsXMat F n * ipsYMat F n - 1) p.1 p.2)))
          (Matrix.of fun i j : Fin n =>
            (X (Sum.inr (Sum.inr (i, j))) : MvPolynomial _ F) + if i = j then 1 else 0).det =
          (ipsXMat F n * ipsYMat F n).det := by
        rw [← AlgHom.coe_toRingHom, RingHom.map_det]
        refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
          RingHom.coe_coe, map_add, aeval_X, Sum.elim_inr, Matrix.sub_apply, Matrix.one_apply]
        split_ifs <;> simp
      have hdetY : aeval (Sum.elim X (Sum.elim (fun _ : Unit => (ipsXMat F n).det)
          (fun p : Fin n × Fin n => (ipsXMat F n * ipsYMat F n - 1) p.1 p.2)))
          (Matrix.of fun i j : Fin n =>
            (X (Sum.inl (i, ⟨n + j.1, by omega⟩)) : MvPolynomial _ F)).det =
          (ipsYMat F n).det := by
        rw [← AlgHom.coe_toRingHom, RingHom.map_det]
        refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
        simp [ipsYMat_def]
      rw [hdetXY, hdetY, Matrix.det_mul]
      ring
  have hΦ_ex : ∃ Φ : SPOracleCircuit F⸨X⸩ (n * (2 * n) + (1 + n * n)) (n * n),
      Φ.size ≤ 2 * n + 5 ∧ Φ.productDepth ≤ 1 ∧
      SPOracleCircuit.polynomial Φ (MvPolynomial.map HahnSeries.C (genericMatrix F n).det) =
        MvPolynomial.map HahnSeries.C (rename eVar.symm C) := by
    refine ⟨(ipsUbFormula F n).toCircuit, ?_, ?_, ?_⟩
    · rw [Formula.size_toCircuit, size_ipsUbFormula]
    · let cost : (oracleSigmaPiSignature F⸨X⸩ (n * n)).Op → ℕ := OracleSigmaPiOp.mulCost
      change (ipsUbFormula F n).toCircuit.depthWith cost ≤ 1
      exact (Formula.depthWith_toCircuit_le cost (ipsUbFormula F n)).trans
        (depthWith_ipsUbFormula F n)
    · simp only [SPOracleCircuit.polynomial_def]
      rw [Formula.eval_toCircuit]
      exact eval_ipsUbFormula F n
  refine ⟨hC_ips, hΦ_ex, ?_⟩
  intro h hh
  rcases hΦ_ex with ⟨Φ, hΦ_sz, hΦ_dp, hΦ_poly⟩
  have hΦ_approx : Approximates
      (SPOracleCircuit.polynomial Φ (MvPolynomial.map HahnSeries.C (genericMatrix F n).det))
      (rename eVar.symm C) := by
    rw [hΦ_poly]
    exact approximates_of_orderGe_sub (by rw [sub_self]; exact orderGe_zero 1)
  obtain ⟨N, hN, hsz', hdp', happrox⟩ := exact_to_approx_oracle hh Φ hΦ_approx
  exact ⟨N, hN, _, hsz'.le.trans hΦ_sz, hdp'.le.trans hΦ_dp, happrox⟩

end IPSBounds

end Papers.arxiv_2112_00792
