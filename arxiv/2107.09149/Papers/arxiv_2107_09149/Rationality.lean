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

public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2107_09149.SeriesRecursion

/-!
# Rational Recursion and Denominator Polynomials for $Q_k$

This module proves the main rational recursion for the interval generating series $Q_k$ over any
commutative ring (`genSeries_recursion_commRing`), any field (`genSeries_recursion`), and in the
multivariate rational function field `FractionRing (MvPolynomial (Fin (k + 1)) K)`
(`genRatFunc_recursion`), together with cleared-denominator polynomiality of $D_k \cdot Q_k$
(`genDenPoly_mul_genSeries_eq_genNumPoly`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2107.09149».genSeries_recursion_commRing`,
  `Papers.«arxiv-2107.09149».genSeries_recursion`: rational generating-series recursion for $Q_k$
  over any `CommRing R` and any `Field K`.
- `Papers.«arxiv-2107.09149».genDenPoly`, `Papers.«arxiv-2107.09149».genNumPoly`,
  `Papers.«arxiv-2107.09149».genDenPoly_mul_genSeries_eq_genNumPoly`: denominator polynomial $D_k$,
  numerator polynomial $N_k$, and cleared-denominator identity $D_k \cdot Q_k = N_k$.
- `Papers.«arxiv-2107.09149».genRatFunc`, `Papers.«arxiv-2107.09149».renameRatFunc`,
  `Papers.«arxiv-2107.09149».substParamZRatFunc`, `Papers.«arxiv-2107.09149».genRatFunc_recursion`:
  representation of $Q_k$ in `FractionRing (MvPolynomial (Fin (k + 1)) K)` and its rational
  recursion.

## Source correspondence

Source file: `main_v3.tex` (`arXiv:2107.09149v1`):
- Section 2, `\label{T:main1}` and `\label{Eq:main_recursion}` (p. 3, lines 244–250):
  `genSeries_recursion_commRing`, `genSeries_recursion`, `genRatFunc`, `genRatFunc_recursion`.
- Section 4, `\label{P:denominator}` (p. 9, lines 612–624): `genDenPoly`, `genNumPoly`,
  `genDenPoly_mul_genSeries_eq_genNumPoly`.

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators Polynomial PowerSeries MvPowerSeries.WithPiTopology

namespace Papers.arxiv_2107_09149


/-! ### 1. Proof of Theorem 2.1 (Formal Power Series Recursion) -/

private theorem coeff_genSeriesLast_eq_zero_of_lt {R : Type*} [CommRing R] {k m : ℕ}
    (hk : 1 ≤ k) (e : Fin (k + 1) →₀ ℕ) (hm : e (Fin.castSucc ⟨k - 1, by omega⟩) < m) :
    MvPowerSeries.coeff e (genSeriesLast R k m) = 0 := by
  rw [coeff_genSeriesLast]; dsimp only
  split_ifs with hv hmem
  · exfalso
    have hlast := (mem_partitionsOfLenLast_iff.mp hmem).2
    rw [rowLen_ofRowLensFin_nat (by omega : k - 1 < k), Finsupp.coe_equivFunOnFinite_symm] at hlast
    omega
  · rfl
  · rfl

private theorem coeff_genSeries_eq_sum_Icc {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (e : Fin (k + 1) →₀ ℕ) (M : ℕ) (hM : e (Fin.castSucc ⟨k - 1, by omega⟩) ≤ M) :
    MvPowerSeries.coeff e (genSeries R k) =
      ∑ m ∈ Finset.Icc 1 M, MvPowerSeries.coeff e (genSeriesLast R k m) := by
  rw [coeff_genSeries_eq_finsum_genSeriesLast R hk,
    finsum_eq_sum_of_support_subset _ (s := Finset.range M)]
  · symm
    refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
    · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
    · intro b hb; rw [Finset.mem_range] at hb
      exact ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm; rw [Finset.mem_Icc] at hm; congr 2; omega
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    exact hm (coeff_genSeriesLast_eq_zero_of_lt hk e (by omega))

/-- Rational generating-series recursion for $Q_k$ over any commutative ring `R` (`1 ≤ k`):
$$(1 - p_k) Q_k = x_k Q_{k-1} + \sum_{r=1}^k (1 - y^r p_r)^{-1} y^r p_k
\left(\sum_{i=0}^{r-1} Q_i\right) Q_{k-r}(Z_r).$$ -/
theorem genSeries_recursion_commRing (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (1 - squareFreeMonomial R k k) * genSeries R k =
      MvPowerSeries.X (Fin.castSucc ⟨k - 1, by omega⟩) *
          MvPowerSeries.rename (embedVars (Nat.sub_le k 1)) (genSeries R (k - 1)) +
        ∑ r ∈ Finset.Icc 1 k,
          invOneSubYRPow R k r *
            (MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial R k k *
              (∑ i ∈ Finset.range r,
                if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries R i) else 0) *
              MvPowerSeries.subst (substParamZ R k r) (genSeries R (k - r))) := by
  have hkm : k - 1 < k := by omega
  ext e
  set M := e (Fin.castSucc ⟨k - 1, hkm⟩) + 1
  have hM : e (Fin.castSucc ⟨k - 1, hkm⟩) < M := Nat.lt_succ_self _
  have hLHS1 : MvPowerSeries.coeff e (genSeries R k) =
      ∑ m ∈ Finset.Icc 1 M, MvPowerSeries.coeff e (genSeriesLast R k m) :=
    coeff_genSeries_eq_sum_Icc hk e M hM.le
  have hLHS2 : MvPowerSeries.coeff e (squareFreeMonomial R k k * genSeries R k) =
      ∑ m ∈ Finset.Icc 1 M,
        MvPowerSeries.coeff e (squareFreeMonomial R k k * genSeriesLast R k m) := by
    rw [squareFreeMonomial_eq_monomial, MvPowerSeries.coeff_monomial_mul, one_mul]
    simp_rw [MvPowerSeries.coeff_monomial_mul, one_mul]
    split_ifs with hle
    · refine coeff_genSeries_eq_sum_Icc hk _ M ?_
      rw [Finsupp.tsub_apply]; exact (lt_of_le_of_lt (Nat.sub_le _ _) hM).le
    · simp
  have hIcc_bot : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hstep_sum : ∑ m ∈ Finset.Icc 1 M, MvPowerSeries.coeff e (genSeriesLast R k m) =
      MvPowerSeries.coeff e (MvPowerSeries.X (Fin.castSucc ⟨k - 1, hkm⟩) *
          MvPowerSeries.rename (embedVars (Nat.sub_le k 1)) (genSeries R (k - 1))) +
        ∑ m ∈ Finset.Icc 1 (M - 1),
          MvPowerSeries.coeff e (squareFreeMonomial R k k * genSeriesLast R k m) +
        ∑ m ∈ Finset.Icc 1 M,
          MvPowerSeries.coeff e
            ((MvPowerSeries.X (Fin.last k) ^ k * squareFreeMonomial R k k) ^ m *
              ∑ i ∈ Finset.range k,
                if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries R i) else 0) +
        ∑ r ∈ Finset.Icc 1 (k - 1),
          ∑ m ∈ Finset.Icc 1 (M - 1),
            MvPowerSeries.coeff e (invOneSubYRPow R k r *
              (MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial R k k *
                (∑ i ∈ Finset.range r,
                  if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries R i) else 0) *
                MvPowerSeries.subst (substParamZ R k r) (genSeriesLast R (k - r) m))) := by
    rw [hIcc_bot, Finset.sum_insert (by simp), genSeriesLast_one R hk, map_add]
    have hsucc : ∑ m ∈ Finset.Icc 2 M, MvPowerSeries.coeff e (genSeriesLast R k m) =
        ∑ m ∈ Finset.Icc 1 (M - 1),
          MvPowerSeries.coeff e (squareFreeMonomial R k k * genSeriesLast R k m) +
        ∑ m ∈ Finset.Icc 2 M,
          MvPowerSeries.coeff e
            ((MvPowerSeries.X (Fin.last k) ^ k * squareFreeMonomial R k k) ^ m *
              ∑ i ∈ Finset.range k,
                if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries R i) else 0) +
        ∑ r ∈ Finset.Icc 1 (k - 1),
          ∑ m ∈ Finset.Icc 1 (M - 1),
            MvPowerSeries.coeff e (invOneSubYRPow R k r *
              (MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial R k k *
                (∑ i ∈ Finset.range r,
                  if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries R i) else 0) *
                MvPowerSeries.subst (substParamZ R k r) (genSeriesLast R (k - r) m))) := by
      have hcongr : ∀ m ∈ Finset.Icc 2 M, MvPowerSeries.coeff e (genSeriesLast R k m) =
          MvPowerSeries.coeff e (squareFreeMonomial R k k * genSeriesLast R k (m - 1)) +
          MvPowerSeries.coeff e
            ((MvPowerSeries.X (Fin.last k) ^ k * squareFreeMonomial R k k) ^ m *
              ∑ i ∈ Finset.range k,
                if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries R i) else 0) +
          ∑ r ∈ Finset.Icc 1 (k - 1),
            MvPowerSeries.coeff e (invOneSubYRPow R k r *
              (MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial R k k *
                (∑ i ∈ Finset.range r,
                  if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries R i) else 0) *
                MvPowerSeries.subst (substParamZ R k r) (genSeriesLast R (k - r) (m - 1)))) := by
        intro m hm
        rw [genSeriesLast_succ R hk (Finset.mem_Icc.mp hm).1, map_add, map_add, map_sum]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_comm]
      have hshift1 : (∑ m ∈ Finset.Icc 2 M,
            MvPowerSeries.coeff e (squareFreeMonomial R k k * genSeriesLast R k (m - 1))) =
          ∑ m ∈ Finset.Icc 1 (M - 1),
            MvPowerSeries.coeff e (squareFreeMonomial R k k * genSeriesLast R k m) :=
        Finset.sum_bij (fun m _ ↦ m - 1) (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
          (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega)
          (fun b hb ↦ ⟨b + 1, by rw [Finset.mem_Icc] at hb ⊢; omega, by omega⟩)
          (fun _ _ ↦ rfl)
      have hshift3 : ∀ r ∈ Finset.Icc 1 (k - 1),
          (∑ m ∈ Finset.Icc 2 M, MvPowerSeries.coeff e (invOneSubYRPow R k r *
            (MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial R k k *
              (∑ i ∈ Finset.range r,
                if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries R i) else 0) *
              MvPowerSeries.subst (substParamZ R k r) (genSeriesLast R (k - r) (m - 1))))) =
          ∑ m ∈ Finset.Icc 1 (M - 1), MvPowerSeries.coeff e (invOneSubYRPow R k r *
            (MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial R k k *
              (∑ i ∈ Finset.range r,
                if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries R i) else 0) *
              MvPowerSeries.subst (substParamZ R k r) (genSeriesLast R (k - r) m))) := by
        intro r _
        refine Finset.sum_bij (fun m _ ↦ m - 1) (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
          (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega)
          (fun b hb ↦ ⟨b + 1, by rw [Finset.mem_Icc] at hb ⊢; omega, by omega⟩)
          (fun _ _ ↦ rfl)
      rw [hshift1, Finset.sum_congr rfl hshift3]
    rw [hsucc, Finset.sum_insert (by simp)]
    simp only [pow_one]; ring
  have hM_zero1 : MvPowerSeries.coeff e (squareFreeMonomial R k k * genSeriesLast R k M) = 0 := by
    rw [squareFreeMonomial_eq_monomial, MvPowerSeries.coeff_monomial_mul, one_mul]
    split_ifs with hle
    · refine coeff_genSeriesLast_eq_zero_of_lt hk _ ?_
      rw [Finsupp.tsub_apply]; exact lt_of_le_of_lt (Nat.sub_le _ _) hM
    · rfl
  have hIcc_top : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hLHS2_sub : ∑ m ∈ Finset.Icc 1 (M - 1),
        MvPowerSeries.coeff e (squareFreeMonomial R k k * genSeriesLast R k m) =
      MvPowerSeries.coeff e (squareFreeMonomial R k k * genSeries R k) := by
    rw [hLHS2, hIcc_top, Finset.sum_insert (by simp; omega), hM_zero1, zero_add]
  have hk_term : MvPowerSeries.coeff e (invOneSubYRPow R k k *
      (MvPowerSeries.X (Fin.last k) ^ k * squareFreeMonomial R k k *
        (∑ i ∈ Finset.range k,
          if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries R i) else 0) *
        MvPowerSeries.subst (substParamZ R k k) (genSeries R (k - k)))) =
      ∑ m ∈ Finset.Icc 1 M,
        MvPowerSeries.coeff e
          ((MvPowerSeries.X (Fin.last k) ^ k * squareFreeMonomial R k k) ^ m *
            ∑ i ∈ Finset.range k,
              if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries R i) else 0) := by
    have hqk0 : genSeries R (k - k) = 1 := by
      ext d
      rw [coeff_genSeries, MvPowerSeries.coeff_one]; dsimp only
      by_cases hd0 : d = 0
      · subst hd0; rw [ite_eq_left rfl]
        have hv : Antitone (fun i : Fin (k - k) ↦
            (Finsupp.equivFunOnFinite.symm fun i : Fin (k - k) ↦
              (0 : Fin (k - k + 1) →₀ ℕ) i.castSucc) i) ∧
            ∀ i : Fin (k - k), 1 ≤
              (Finsupp.equivFunOnFinite.symm fun i : Fin (k - k) ↦
                (0 : Fin (k - k + 1) →₀ ℕ) i.castSucc) i :=
          ⟨fun i ↦ absurd i.isLt (by omega), fun i ↦ absurd i.isLt (by omega)⟩
        rw [dite_eq_left hv]
        have hbot : YoungDiagram.ofRowLensFin _ hv.1 = ⊥ :=
          YoungDiagram.rowLen_injective (funext fun i ↦ by
            rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega),
              YoungDiagram.rowLen_bot])
        rw [hbot, intervalPoly_bot, Finsupp.zero_apply, Polynomial.coeff_one,
          ite_eq_left rfl, map_one]
      · rw [ite_eq_right hd0]
        have hd_last : d (Fin.last (k - k)) ≠ 0 := by
          intro hz; apply hd0; ext s
          cases s using Fin.lastCases with
          | last => exact hz
          | cast i => exact absurd i.isLt (by omega)
        have hv : Antitone (fun i : Fin (k - k) ↦
            (Finsupp.equivFunOnFinite.symm fun i : Fin (k - k) ↦ d i.castSucc) i) ∧
            ∀ i : Fin (k - k), 1 ≤
              (Finsupp.equivFunOnFinite.symm fun i : Fin (k - k) ↦ d i.castSucc) i :=
          ⟨fun i ↦ absurd i.isLt (by omega), fun i ↦ absurd i.isLt (by omega)⟩
        rw [dite_eq_left hv]
        have hbot : YoungDiagram.ofRowLensFin _ hv.1 = ⊥ :=
          YoungDiagram.rowLen_injective (funext fun i ↦ by
            rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega),
              YoungDiagram.rowLen_bot])
        rw [hbot, intervalPoly_bot, Polynomial.coeff_one, ite_eq_right hd_last, map_zero]
    rw [hqk0, ← MvPowerSeries.substAlgHom_apply (hasSubst_substParamZ R k hk), map_one, mul_one]
    let S := ∑ i ∈ Finset.range k,
      if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries R i) else 0
    change MvPowerSeries.coeff e (invOneSubYRPow R k k *
        ((MvPowerSeries.X (Fin.last k) ^ k * squareFreeMonomial R k k) * S)) = _
    rw [MvPowerSeries.coeff_mul]
    have hcoeff_S : ∀ m ∈ Finset.Icc 1 M,
        MvPowerSeries.coeff e
          ((MvPowerSeries.X (Fin.last k) ^ k * squareFreeMonomial R k k) ^ m * S) =
          if m • yrMonomialExp k k ≤ e then MvPowerSeries.coeff (e - m • yrMonomialExp k k) S
          else 0 := by
      intro m _; rw [yrPow_mul_squareFreeMonomial_eq_monomial, monomial_one_pow,
        MvPowerSeries.coeff_monomial_mul, one_mul]
    rw [Finset.sum_congr rfl hcoeff_S]
    have h_zero_gt : ∀ s : ℕ, M ≤ s → ¬((s + 1) • yrMonomialExp k k ≤ e) := by
      intro s hs hle
      have := hle (Fin.castSucc ⟨k - 1, hkm⟩)
      rw [Finsupp.smul_apply, smul_eq_mul, yrMonomialExp_castSucc, ite_eq_left hkm] at this
      omega
    classical
    let f : ℕ → (Fin (k + 1) →₀ ℕ) × (Fin (k + 1) →₀ ℕ) :=
      fun m ↦ ((m - 1) • yrMonomialExp k k, e - (m - 1) • yrMonomialExp k k)
    have hf_inj : ∀ m₁ ∈ (Finset.Icc 1 M).filter (fun m ↦ m • yrMonomialExp k k ≤ e),
        ∀ m₂ ∈ (Finset.Icc 1 M).filter (fun m ↦ m • yrMonomialExp k k ≤ e),
          f m₁ = f m₂ → m₁ = m₂ := by
      intro m₁ hm₁ m₂ hm₂ heq
      have h1 := congrArg (fun p : (Fin (k + 1) →₀ ℕ) × (Fin (k + 1) →₀ ℕ) ↦
        p.1 (Fin.castSucc ⟨k - 1, hkm⟩)) heq
      simp only [f, Finsupp.smul_apply, smul_eq_mul, yrMonomialExp_castSucc,
        ite_eq_left hkm, mul_one] at h1
      have hm₁' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1).1
      have hm₂' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂).1).1
      omega
    have hf_mem : ∀ p ∈ ((Finset.Icc 1 M).filter (fun m ↦ m • yrMonomialExp k k ≤ e)).image f,
        p ∈ Finset.antidiagonal e := by
      intro p hp
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
      have hle := (Finset.mem_filter.mp hm).2
      rw [Finset.mem_antidiagonal]
      refine add_tsub_cancel_of_le (le_trans ?_ hle)
      intro x; rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    have hnonzero : ∀ p ∈ Finset.antidiagonal e,
        MvPowerSeries.coeff p.1 (invOneSubYRPow R k k) *
          MvPowerSeries.coeff p.2
            ((MvPowerSeries.X (Fin.last k) ^ k * squareFreeMonomial R k k) * S) ≠ 0 →
          p ∈ ((Finset.Icc 1 M).filter (fun m ↦ m • yrMonomialExp k k ≤ e)).image f := by
      rintro ⟨u, v⟩ hp hne
      rw [Finset.mem_antidiagonal] at hp; dsimp only at hp
      have hex : ∃ s : ℕ, s • yrMonomialExp k k = u := by
        by_contra hnot
        rw [not_exists] at hnot
        rw [coeff_invOneSubYRPow_eq_zero R k hk hnot, zero_mul] at hne
        exact hne rfl
      obtain ⟨s, rfl⟩ := hex
      dsimp only at hne
      rw [yrPow_mul_squareFreeMonomial_eq_monomial, MvPowerSeries.coeff_monomial_mul,
        one_mul] at hne
      split_ifs at hne with hle_yr
      · have hle_s1 : (s + 1) • yrMonomialExp k k ≤ e := by
          rw [← hp, add_smul, one_smul]
          exact add_le_add_right hle_yr _
        have hsM : s + 1 ≤ M := by
          by_contra hgt; exact h_zero_gt s (by omega) hle_s1
        refine Finset.mem_image.mpr ⟨s + 1, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, hsM⟩, hle_s1⟩, ?_⟩
        dsimp only [f]
        rw [Nat.add_sub_cancel]
        exact Prod.ext rfl (by rw [← hp, add_tsub_cancel_left])
      · exact absurd (mul_zero _) hne
    rw [← Finset.sum_subset hf_mem fun p hp hni ↦ by by_contra hne; exact hni (hnonzero p hp hne),
      Finset.sum_image hf_inj, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hle := (Finset.mem_filter.mp hm).2
    have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    rw [coeff_invOneSubYRPow_smul R k hk (m - 1), one_mul,
      yrPow_mul_squareFreeMonomial_eq_monomial, MvPowerSeries.coeff_monomial_mul, one_mul]
    have hle_sub : yrMonomialExp k k ≤ e - (m - 1) • yrMonomialExp k k := by
      intro x; rw [Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul]
      have hx := hle x; rw [Finsupp.smul_apply, smul_eq_mul] at hx
      have hmul : 1 * yrMonomialExp k k x + (m - 1) * yrMonomialExp k k x =
          m * yrMonomialExp k k x := by
        rw [← add_mul, Nat.add_sub_cancel' hm1]
      omega
    have hsmul_m : e - (m - 1) • yrMonomialExp k k - yrMonomialExp k k =
        e - m • yrMonomialExp k k := by
      ext x
      simp only [Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul]
      have hmul : (m - 1) * yrMonomialExp k k x + yrMonomialExp k k x =
          m * yrMonomialExp k k x := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hm1]
      omega
    rw [ite_eq_left hle_sub, hsmul_m]
  have hr_term : ∀ r ∈ Finset.Icc 1 (k - 1),
      MvPowerSeries.coeff e (invOneSubYRPow R k r *
          (MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial R k k *
            (∑ i ∈ Finset.range r,
              if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries R i) else 0) *
            MvPowerSeries.subst (substParamZ R k r) (genSeries R (k - r)))) =
        ∑ m ∈ Finset.Icc 1 (M - 1),
          MvPowerSeries.coeff e (invOneSubYRPow R k r *
            (MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial R k k *
              (∑ i ∈ Finset.range r,
                if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries R i) else 0) *
              MvPowerSeries.subst (substParamZ R k r) (genSeriesLast R (k - r) m))) := by
    intro r hr
    have hr1 := (Finset.mem_Icc.mp hr).1
    have hrk : r < k := by have := (Finset.mem_Icc.mp hr).2; omega
    set S_i : MvPowerSeries (Fin (k + 1)) R :=
      ∑ i ∈ Finset.range r,
        if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries R i) else 0
    let truncQ : MvPowerSeries (Fin (k - r + 1)) R :=
      ∑ m ∈ Finset.Icc 1 (M - 1), genSeriesLast R (k - r) m
    let A : MvPowerSeries (Fin (k + 1)) R :=
      invOneSubYRPow R k r * (MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial R k k * S_i)
    have hmul_assoc : ∀ X : MvPowerSeries (Fin (k + 1)) R,
        invOneSubYRPow R k r *
          (MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial R k k * S_i * X) = A * X :=
      fun X ↦ (mul_assoc _ _ X).symm
    simp_rw [hmul_assoc]
    have hlin : ∑ m ∈ Finset.Icc 1 (M - 1),
          MvPowerSeries.coeff e
            (A * MvPowerSeries.subst (substParamZ R k r) (genSeriesLast R (k - r) m)) =
        MvPowerSeries.coeff e (A * MvPowerSeries.subst (substParamZ R k r) truncQ) := by
      rw [← map_sum, ← Finset.mul_sum]
      congr 2
      simpa only [MvPowerSeries.substAlgHom_apply] using
        (map_sum (MvPowerSeries.substAlgHom (R := R) (hasSubst_substParamZ R k hr1))
          (fun m ↦ genSeriesLast R (k - r) m) (Finset.Icc 1 (M - 1))).symm
    have hsub_subst : MvPowerSeries.subst (substParamZ R k r) (genSeries R (k - r)) -
          MvPowerSeries.subst (substParamZ R k r) truncQ =
        MvPowerSeries.subst (substParamZ R k r) (genSeries R (k - r) - truncQ) := by
      simpa only [MvPowerSeries.substAlgHom_apply] using
        (map_sub (MvPowerSeries.substAlgHom (R := R) (hasSubst_substParamZ R k hr1))
          (genSeries R (k - r)) truncQ).symm
    rw [hlin, ← sub_eq_zero, ← map_sub, ← mul_sub, hsub_subst]
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ⟨u, v⟩ hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp; dsimp only at hp
    by_contra hne
    have hu0 : MvPowerSeries.coeff u A ≠ 0 := fun hz ↦ hne (by dsimp only; rw [hz, zero_mul])
    have hv0 : MvPowerSeries.coeff v
        (MvPowerSeries.subst (substParamZ R k r) (genSeries R (k - r) - truncQ)) ≠ 0 :=
      fun hz ↦ hne (by dsimp only; rw [hz, mul_zero])
    have hu_k : 1 ≤ u (Fin.castSucc ⟨k - 1, hkm⟩) := by
      dsimp only [A] at hu0
      rw [MvPowerSeries.coeff_mul] at hu0
      obtain ⟨⟨u₁, u₂⟩, hu_ant, hu_prod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu0
      rw [Finset.mem_antidiagonal] at hu_ant; dsimp only at hu_ant
      have hu₂0 : MvPowerSeries.coeff u₂
          (MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial R k k * S_i) ≠ 0 :=
        fun hz ↦ hu_prod (by dsimp only; rw [hz, mul_zero])
      rw [mul_assoc, MvPowerSeries.coeff_mul] at hu₂0
      obtain ⟨⟨w₁, w₂⟩, hw_ant, hw_prod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu₂0
      rw [Finset.mem_antidiagonal] at hw_ant; dsimp only at hw_ant
      have hw₂0 : MvPowerSeries.coeff w₂ (squareFreeMonomial R k k * S_i) ≠ 0 :=
        fun hz ↦ hw_prod (by dsimp only; rw [hz, mul_zero])
      rw [squareFreeMonomial_eq_monomial, MvPowerSeries.coeff_monomial_mul, one_mul] at hw₂0
      split_ifs at hw₂0 with hle_w
      · have h1 := hle_w (Fin.castSucc ⟨k - 1, hkm⟩)
        rw [Finsupp.finsetSum_apply, Finset.sum_eq_single ⟨k - 1, hkm⟩] at h1
        · rw [Finsupp.single_eq_same] at h1
          have hu_eq := congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f (Fin.castSucc ⟨k - 1, hkm⟩)) hu_ant
          have hw_eq := congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f (Fin.castSucc ⟨k - 1, hkm⟩)) hw_ant
          rw [Finsupp.add_apply] at hu_eq hw_eq; omega
        · intro i _ hij; exact Finsupp.single_eq_of_ne (Fin.castSucc_inj.ne.mpr hij.symm)
        · intro hni; exfalso; exact hni (by simp)
      · exact absurd rfl hw₂0
    have hv_k : M ≤ v (Fin.castSucc ⟨k - 1, hkm⟩) := by
      by_cases hex : v ∈ Set.range (paramZExpMap k r)
      · obtain ⟨d, rfl⟩ := hex
        rw [coeff_subst_substParamZ_apply R hr1 hrk.le] at hv0
        have hd_ge : M ≤ d (Fin.castSucc ⟨k - r - 1, by omega⟩) := by
          by_contra hlt
          have hM1 : 1 ≤ M := Nat.succ_pos _
          rw [map_sub, coeff_genSeries_eq_sum_Icc (by omega : 1 ≤ k - r) d (M - 1) (by omega),
            map_sum, sub_self] at hv0
          exact hv0 rfl
        by_cases hkr : r = k - 1
        · rw [paramZExpMap_castSucc_of_le hrk d (by dsimp; omega)]
          have h0eq : (⟨0, by omega⟩ : Fin (k - r)) = ⟨k - r - 1, by omega⟩ := Fin.ext (by omega)
          rw [h0eq]; exact hd_ge
        · rw [paramZExpMap_castSucc_of_gt hrk d (by dsimp; omega)]
          have hfin : (⟨(⟨k - 1, hkm⟩ : Fin k).1 - r, by omega⟩ : Fin (k - r)) =
              ⟨k - r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin]; exact hd_ge
      · exfalso; exact hv0 (coeff_subst_substParamZ_eq_zero R hr1 hrk.le _ hex)
    have he_k := congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f (Fin.castSucc ⟨k - 1, hkm⟩)) hp
    rw [Finsupp.add_apply] at he_k; omega
  rw [sub_mul, one_mul, map_sub, map_add, map_sum, hLHS1, hstep_sum, hLHS2_sub]
  have hIcc_split : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc_split, Finset.sum_insert (by simp; omega), hk_term, Finset.sum_congr rfl hr_term]
  ring

/-- Rational generating-series recursion for $Q_k$ over a field `K` (`1 ≤ k`):
$$(1 - p_k) Q_k = x_k Q_{k-1} + \sum_{r=1}^k \frac{y^r p_k}{1 - y^r p_r}
\left(\sum_{i=0}^{r-1} Q_i\right) Q_{k-r}(Z_r).$$ -/
theorem genSeries_recursion (K : Type*) [Field K] {k : ℕ} (hk : 1 ≤ k) :
    (1 - squareFreeMonomial K k k) * genSeries K k =
      MvPowerSeries.X (Fin.castSucc ⟨k - 1, by omega⟩) *
          MvPowerSeries.rename (embedVars (Nat.sub_le k 1)) (genSeries K (k - 1)) +
        ∑ r ∈ Finset.Icc 1 k,
          ((MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial K k k) /
              (1 - MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial K k r)) *
            (∑ i ∈ Finset.range r,
              if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries K i) else 0) *
            MvPowerSeries.subst (substParamZ K k r) (genSeries K (k - r)) := by
  rw [genSeries_recursion_commRing K hk]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr1 := (Finset.mem_Icc.mp hr).1
  rw [mvPowerSeries_div_eq_mul_inv, ← invOneSubYRPow_eq_inv K k hr1]
  ring

/-! ### 2. Denominator Polynomials $D_k$, Cleared-Denominator Polynomiality & Rationality -/

private theorem constantCoeff_toMvPowerSeries {σ R : Type*} [CommRing R] (p : MvPolynomial σ R) :
    MvPowerSeries.constantCoeff (p : MvPowerSeries σ R) = MvPolynomial.constantCoeff p := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]
  rfl

@[simp]
theorem constantCoeff_polySquareFreeMonomial (R : Type*) [CommRing R] {k m : ℕ}
    (hm : 1 ≤ m) (hmk : m ≤ k) :
    MvPolynomial.constantCoeff (polySquareFreeMonomial R k m) = 0 := by
  rw [polySquareFreeMonomial_def, map_prod]
  refine Finset.prod_eq_zero (i := ⟨0, by omega⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩) ?_
  simp

private theorem toMvPowerSeries_rename_embedVars {R : Type*} [CommRing R] {i k : ℕ} (hik : i ≤ k)
    (p : MvPolynomial (Fin (i + 1)) R) :
    (MvPolynomial.rename (embedVars hik) p : MvPowerSeries (Fin (k + 1)) R) =
      MvPowerSeries.rename (embedVars hik) (p : MvPowerSeries (Fin (i + 1)) R) := by
  let f : MvPolynomial (Fin (i + 1)) R →+* MvPowerSeries (Fin (k + 1)) R :=
    MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.rename (embedVars hik)).toRingHom
  let g : MvPolynomial (Fin (i + 1)) R →+* MvPowerSeries (Fin (k + 1)) R :=
    (MvPowerSeries.rename (embedVars hik)).toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom
  have hfg : f = g := MvPolynomial.ringHom_ext
    (fun r ↦ by simp [f, g, MvPolynomial.algebraMap_eq])
    (fun s ↦ by simp [f, g])
  exact DFunLike.congr_fun hfg p

private theorem toMvPowerSeries_aeval_polySubstParamZ {R : Type*} [CommRing R] {k r : ℕ}
    (hr : 1 ≤ r) (p : MvPolynomial (Fin (k - r + 1)) R) :
    (MvPolynomial.aeval (polySubstParamZ R k r) p : MvPowerSeries (Fin (k + 1)) R) =
      MvPowerSeries.subst (substParamZ R k r) (p : MvPowerSeries (Fin (k - r + 1)) R) := by
  let f : MvPolynomial (Fin (k - r + 1)) R →+* MvPowerSeries (Fin (k + 1)) R :=
    MvPolynomial.coeToMvPowerSeries.ringHom.comp
      (MvPolynomial.aeval (polySubstParamZ R k r)).toRingHom
  let g : MvPolynomial (Fin (k - r + 1)) R →+* MvPowerSeries (Fin (k + 1)) R :=
    (MvPowerSeries.substAlgHom (hasSubst_substParamZ R k hr)).toRingHom.comp
      MvPolynomial.coeToMvPowerSeries.ringHom
  have hfg : f = g := MvPolynomial.ringHom_ext
    (fun c ↦ by simp [f, g, MvPolynomial.algebraMap_eq])
    (fun s ↦ by
      dsimp only [f, g, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [MvPolynomial.aeval_X, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X,
        MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_X (hasSubst_substParamZ R k hr),
        coe_polySubstParamZ])
  simpa only [f, g, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPowerSeries.substAlgHom_apply] using
    DFunLike.congr_fun hfg p

/-- Denominator polynomial $D_k(x_1, \dots, x_k, y) = \prod_{m=1}^k \prod_{j=0}^m (1 - y^j p_m)$. -/
noncomputable def genDenPoly (R : Type*) [CommRing R] (k : ℕ) : MvPolynomial (Fin (k + 1)) R :=
  ∏ m ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc 0 m,
    (1 - MvPolynomial.X (Fin.last k) ^ j * polySquareFreeMonomial R k m)

theorem genDenPoly_def (R : Type*) [CommRing R] (k : ℕ) :
    genDenPoly R k =
      ∏ m ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc 0 m,
        (1 - MvPolynomial.X (Fin.last k) ^ j * polySquareFreeMonomial R k m) := rfl

@[simp, grind =]
theorem genDenPoly_zero (R : Type*) [CommRing R] : genDenPoly R 0 = 1 := by
  simp [genDenPoly_def]

@[simp, grind =]
theorem constantCoeff_genDenPoly (R : Type*) [CommRing R] (k : ℕ) :
    MvPolynomial.constantCoeff (genDenPoly R k) = 1 := by
  rw [genDenPoly_def, map_prod]
  refine Finset.prod_eq_one fun m hm ↦ ?_
  rw [map_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  have hm1 := (Finset.mem_Icc.mp hm).1
  have hmk := (Finset.mem_Icc.mp hm).2
  rw [map_sub, map_one, map_mul, constantCoeff_polySquareFreeMonomial R hm1 hmk, mul_zero,
    sub_zero]

theorem genDenPoly_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (k : ℕ) :
    genDenPoly R k ≠ 0 := by
  intro hz
  have := congrArg MvPolynomial.constantCoeff hz
  rw [constantCoeff_genDenPoly, map_zero] at this
  exact one_ne_zero this

theorem isUnit_toMvPowerSeries_genDenPoly (R : Type*) [CommRing R] (k : ℕ) :
    IsUnit (genDenPoly R k : MvPowerSeries (Fin (k + 1)) R) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_toMvPowerSeries,
    constantCoeff_genDenPoly]
  exact isUnit_one

private theorem rename_embedVars_polySquareFreeMonomial {R : Type*} [CommRing R] {i k m : ℕ}
    (hik : i ≤ k) (hmi : m ≤ i) :
    MvPolynomial.rename (embedVars hik) (polySquareFreeMonomial R i m) =
      polySquareFreeMonomial R k m := by
  rw [polySquareFreeMonomial_def, polySquareFreeMonomial_def, map_prod]
  refine Finset.prod_bij (fun s _ ↦ Fin.castLE hik s) ?_ ?_ ?_ ?_
  · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact hs
  · intro s₁ _ s₂ _ h; exact Fin.castLE_injective hik h
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact ⟨⟨t.1, lt_of_lt_of_le ht hmi⟩, by simp [ht], Fin.ext rfl⟩
  · intro s _; simp

private theorem rename_embedVars_genDenPoly {R : Type*} [CommRing R] {i k : ℕ} (hik : i ≤ k) :
    MvPolynomial.rename (embedVars hik) (genDenPoly R i) =
      ∏ m ∈ Finset.Icc 1 i, ∏ j ∈ Finset.Icc 0 m,
        (1 - MvPolynomial.X (Fin.last k) ^ j * polySquareFreeMonomial R k m) := by
  rw [genDenPoly_def, map_prod]
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_sub, map_one, map_mul, map_pow, MvPolynomial.rename_X, embedVars_last,
    rename_embedVars_polySquareFreeMonomial hik (Finset.mem_Icc.mp hm).2]

private theorem aeval_polySubstParamZ_polySquareFreeMonomial {R : Type*} [CommRing R]
    {k r m' : ℕ} (hrk : r ≤ k) (hm1 : 1 ≤ m') (hm' : m' ≤ k - r) :
    MvPolynomial.aeval (polySubstParamZ R k r) (polySquareFreeMonomial R (k - r) m') =
      MvPolynomial.X (Fin.last k) ^ r * polySquareFreeMonomial R k (r + m') := by
  rw [polySquareFreeMonomial_def, map_prod]
  let z0 : Fin (k - r) := ⟨0, by omega⟩
  have hz0_mem : z0 ∈ Finset.univ.filter (fun i : Fin (k - r) ↦ i.1 < m') :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩
  rw [← Finset.mul_prod_erase _ _ hz0_mem]
  have hz0_val :
      MvPolynomial.aeval (polySubstParamZ R k r) (MvPolynomial.X (R := R) (Fin.castSucc z0)) =
      MvPolynomial.X (Fin.last k) ^ r * polySquareFreeMonomial R k (r + 1) := by
    rw [MvPolynomial.aeval_X, polySubstParamZ_def, Fin.lastCases_castSucc]
    dsimp only [z0]; rw [ite_eq_left rfl]
  rw [hz0_val, mul_assoc]
  congr 1
  have hunion : (Finset.univ.filter (fun i : Fin k ↦ i.1 < r + 1)) ∪
      (((Finset.univ.filter (fun i : Fin (k - r) ↦ i.1 < m')).erase z0).image
        fun s : Fin (k - r) ↦ (⟨r + s.1, by have := s.isLt; omega⟩ : Fin k)) =
      Finset.univ.filter (fun i : Fin k ↦ i.1 < r + m') := by
    ext t
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_erase]
    constructor
    · rintro (ht | ⟨s, ⟨_, hsm⟩, rfl⟩)
      · omega
      · dsimp only; omega
    · intro ht
      by_cases htr : t.1 < r + 1
      · exact Or.inl htr
      · refine Or.inr ⟨⟨t.1 - r, by have := t.isLt; omega⟩, ⟨?_, ?_⟩, Fin.ext (by dsimp; omega)⟩
        · intro h0; have := congrArg Fin.val h0; dsimp [z0] at this; omega
        · dsimp only; omega
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin k ↦ i.1 < r + 1))
      (((Finset.univ.filter (fun i : Fin (k - r) ↦ i.1 < m')).erase z0).image
        fun s : Fin (k - r) ↦ (⟨r + s.1, by have := s.isLt; omega⟩ : Fin k)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Finset.mem_filter] at ht1
    rcases Finset.mem_image.mp ht2 with ⟨s, hs, rfl⟩
    have hs0 : s.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hs).1 (Fin.ext h0)
    dsimp only at ht1; omega
  rw [polySquareFreeMonomial_def, polySquareFreeMonomial_def, ← hunion, Finset.prod_union hdisj]
  congr 1
  rw [Finset.prod_image]
  · refine Finset.prod_congr rfl fun s hs ↦ ?_
    have hs0 : s.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hs).1 (Fin.ext h0)
    have hrs : r + s.1 < k := by have := s.isLt; omega
    rw [MvPolynomial.aeval_X (R := R)]
    simp [polySubstParamZ_def, hs0, hrs]
  · intro s₁ _ s₂ _ h
    have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega)

private theorem aeval_polySubstParamZ_genDenPoly {R : Type*} [CommRing R] {k r : ℕ}
    (hrk : r ≤ k) :
    MvPolynomial.aeval (polySubstParamZ R k r) (genDenPoly R (k - r)) =
      ∏ m ∈ Finset.Icc (r + 1) k, ∏ j ∈ Finset.Icc r m,
        (1 - MvPolynomial.X (Fin.last k) ^ j * polySquareFreeMonomial R k m) := by
  rw [genDenPoly_def, map_prod]
  refine Finset.prod_bij (fun m' _ ↦ r + m') ?_ ?_ ?_ ?_
  · intro m' hm'; rw [Finset.mem_Icc] at hm' ⊢; omega
  · intro m₁ _ m₂ _ h; omega
  · intro m hm; rw [Finset.mem_Icc] at hm
    exact ⟨m - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro m' hm'
    rw [Finset.mem_Icc] at hm'
    rw [map_prod]
    refine Finset.prod_bij (fun j' _ ↦ r + j') ?_ ?_ ?_ ?_
    · intro j' hj'; rw [Finset.mem_Icc] at hj' ⊢; omega
    · intro j₁ _ j₂ _ h; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨j - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j' _
      rw [map_sub, map_one, map_mul, map_pow, MvPolynomial.aeval_X (R := R),
        aeval_polySubstParamZ_polySquareFreeMonomial hrk hm'.1 hm'.2]
      simp only [polySubstParamZ_def, Fin.lastCases_last]
      rw [← mul_assoc, ← pow_add, add_comm j' r]

/-- Cofactor polynomial $\prod_{j=1}^k (1 - y^j p_k)$ dividing $D_k$ alongside
$D_{k-1} (1 - p_k)$. -/
noncomputable def firstDenCofactor (R : Type*) [CommRing R] (k : ℕ) :
    MvPolynomial (Fin (k + 1)) R :=
  ∏ j ∈ Finset.Icc 1 k, (1 - MvPolynomial.X (Fin.last k) ^ j * polySquareFreeMonomial R k k)

/-- Definitional unfolding of `firstDenCofactor`. -/
theorem firstDenCofactor_def (R : Type*) [CommRing R] (k : ℕ) :
    firstDenCofactor R k =
      ∏ j ∈ Finset.Icc 1 k,
        (1 - MvPolynomial.X (Fin.last k) ^ j * polySquareFreeMonomial R k k) := rfl

private theorem genDenPoly_eq_firstDenCofactor {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    genDenPoly R k =
      MvPolynomial.rename (embedVars (Nat.sub_le k 1)) (genDenPoly R (k - 1)) *
        (1 - polySquareFreeMonomial R k k) * firstDenCofactor R k := by
  have hsplit_m : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsplit_j : Finset.Icc 0 k = insert 0 (Finset.Icc 1 k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [genDenPoly_def, rename_embedVars_genDenPoly (Nat.sub_le k 1), hsplit_m,
    Finset.prod_insert (by simp; omega), hsplit_j, Finset.prod_insert (by simp),
    pow_zero, one_mul, firstDenCofactor]
  ring

/-- Cofactor polynomial dividing $D_k$ alongside
$D_i \cdot D_{k-r}(Z_r) \cdot (1 - p_k)(1 - y^r p_r)$. -/
noncomputable def secondDenCofactor (R : Type*) [CommRing R] (k i r : ℕ) :
    MvPolynomial (Fin (k + 1)) R :=
  let f : ℕ → ℕ → MvPolynomial (Fin (k + 1)) R := fun j m ↦
    1 - MvPolynomial.X (Fin.last k) ^ j * polySquareFreeMonomial R k m
  if r = k then
    (∏ m ∈ (Finset.Icc (i + 1) k).erase k, ∏ j ∈ Finset.Icc 0 m, f j m) *
      (∏ j ∈ ((Finset.Icc 0 k).erase 0).erase k, f j k)
  else
    (∏ m ∈ (Finset.Icc (i + 1) r).erase r, ∏ j ∈ Finset.Icc 0 m, f j m) *
      (∏ j ∈ (Finset.Icc 0 r).erase r, f j r) *
      (∏ m ∈ (Finset.Icc (r + 1) k).erase k, ∏ j ∈ Finset.Icc 0 (r - 1), f j m) *
      (∏ j ∈ (Finset.Icc 0 (r - 1)).erase 0, f j k)

/-- Definitional unfolding of `secondDenCofactor`. -/
theorem secondDenCofactor_def (R : Type*) [CommRing R] (k i r : ℕ) :
    secondDenCofactor R k i r =
      let f : ℕ → ℕ → MvPolynomial (Fin (k + 1)) R := fun j m ↦
        1 - MvPolynomial.X (Fin.last k) ^ j * polySquareFreeMonomial R k m
      if r = k then
        (∏ m ∈ (Finset.Icc (i + 1) k).erase k, ∏ j ∈ Finset.Icc 0 m, f j m) *
          (∏ j ∈ ((Finset.Icc 0 k).erase 0).erase k, f j k)
      else
        (∏ m ∈ (Finset.Icc (i + 1) r).erase r, ∏ j ∈ Finset.Icc 0 m, f j m) *
          (∏ j ∈ (Finset.Icc 0 r).erase r, f j r) *
          (∏ m ∈ (Finset.Icc (r + 1) k).erase k, ∏ j ∈ Finset.Icc 0 (r - 1), f j m) *
          (∏ j ∈ (Finset.Icc 0 (r - 1)).erase 0, f j k) := rfl

private theorem genDenPoly_eq_secondDenCofactor {R : Type*} [CommRing R] {k i r : ℕ}
    (hir : i < r) (hrk : r ≤ k) :
    genDenPoly R k =
      MvPolynomial.rename (embedVars (hir.le.trans hrk)) (genDenPoly R i) *
        MvPolynomial.aeval (polySubstParamZ R k r) (genDenPoly R (k - r)) *
        (1 - polySquareFreeMonomial R k k) *
        (1 - MvPolynomial.X (Fin.last k) ^ r * polySquareFreeMonomial R k r) *
        secondDenCofactor R k i r := by
  let f : ℕ → ℕ → MvPolynomial (Fin (k + 1)) R := fun j m ↦
    1 - MvPolynomial.X (Fin.last k) ^ j * polySquareFreeMonomial R k m
  have hsplit1 : Finset.Icc 1 r = Finset.Icc 1 i ∪ Finset.Icc (i + 1) r := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj1 : Disjoint (Finset.Icc 1 i) (Finset.Icc (i + 1) r) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2; rw [Finset.mem_Icc] at hm1 hm2; omega
  have hsplit2 : Finset.Icc 1 k = Finset.Icc 1 r ∪ Finset.Icc (r + 1) k := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj2 : Disjoint (Finset.Icc 1 r) (Finset.Icc (r + 1) k) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2; rw [Finset.mem_Icc] at hm1 hm2; omega
  have hstep : genDenPoly R k =
      MvPolynomial.rename (embedVars (hir.le.trans hrk)) (genDenPoly R i) *
        MvPolynomial.aeval (polySubstParamZ R k r) (genDenPoly R (k - r)) *
        (∏ m ∈ Finset.Icc (i + 1) r, ∏ j ∈ Finset.Icc 0 m, f j m) *
        (∏ m ∈ Finset.Icc (r + 1) k, ∏ j ∈ Finset.Icc 0 (r - 1), f j m) := by
    rw [genDenPoly_def, rename_embedVars_genDenPoly (hir.le.trans hrk),
      aeval_polySubstParamZ_genDenPoly hrk]
    change (∏ m ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc 0 m, f j m) =
      (∏ m ∈ Finset.Icc 1 i, ∏ j ∈ Finset.Icc 0 m, f j m) *
        (∏ m ∈ Finset.Icc (r + 1) k, ∏ j ∈ Finset.Icc r m, f j m) *
        (∏ m ∈ Finset.Icc (i + 1) r, ∏ j ∈ Finset.Icc 0 m, f j m) *
        (∏ m ∈ Finset.Icc (r + 1) k, ∏ j ∈ Finset.Icc 0 (r - 1), f j m)
    rw [hsplit2, Finset.prod_union hdisj2, hsplit1, Finset.prod_union hdisj1]
    have hinner : (∏ m ∈ Finset.Icc (r + 1) k, ∏ j ∈ Finset.Icc 0 m, f j m) =
        (∏ m ∈ Finset.Icc (r + 1) k, ∏ j ∈ Finset.Icc 0 (r - 1), f j m) *
          (∏ m ∈ Finset.Icc (r + 1) k, ∏ j ∈ Finset.Icc r m, f j m) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      have hju : Finset.Icc 0 m = Finset.Icc 0 (r - 1) ∪ Finset.Icc r m := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hjd : Disjoint (Finset.Icc 0 (r - 1)) (Finset.Icc r m) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2; rw [Finset.mem_Icc] at hj1 hj2; omega
      rw [hju, Finset.prod_union hjd]
    rw [hinner]; ring
  rw [hstep, secondDenCofactor]; dsimp only
  by_cases hr_eq : r = k
  · subst hr_eq
    rw [ite_eq_left rfl]
    have hempty : Finset.Icc (r + 1) r = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.prod_empty, mul_one]
    have hmr : r ∈ Finset.Icc (i + 1) r := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hj0 : 0 ∈ Finset.Icc 0 r := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hjk : r ∈ (Finset.Icc 0 r).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
    rw [← Finset.mul_prod_erase (Finset.Icc (i + 1) r) _ hmr,
      ← Finset.mul_prod_erase (Finset.Icc 0 r) _ hj0,
      ← Finset.mul_prod_erase ((Finset.Icc 0 r).erase 0) _ hjk]
    dsimp only [f]
    rw [pow_zero, one_mul]; ring
  · rw [ite_eq_right hr_eq]
    have hmr : r ∈ Finset.Icc (i + 1) r := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hjr : r ∈ Finset.Icc 0 r := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hmk : k ∈ Finset.Icc (r + 1) k := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hj0 : 0 ∈ Finset.Icc 0 (r - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rw [← Finset.mul_prod_erase (Finset.Icc (i + 1) r) _ hmr,
      ← Finset.mul_prod_erase (Finset.Icc 0 r) _ hjr,
      ← Finset.mul_prod_erase (Finset.Icc (r + 1) k) _ hmk,
      ← Finset.mul_prod_erase (Finset.Icc 0 (r - 1)) _ hj0]
    dsimp only [f]
    rw [pow_zero, one_mul]; ring

/-- Numerator polynomial $N_k = D_k \cdot Q_k \in R[x_1, \dots, x_k, y]$, defined by strong
recursion on `k`. -/
noncomputable def genNumPoly (R : Type*) [CommRing R] : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) R
  | 0 => 1
  | k + 1 =>
    MvPolynomial.X (Fin.castSucc ⟨k, Nat.lt_succ_self k⟩) *
        MvPolynomial.rename (embedVars (Nat.le_succ k)) (genNumPoly R k) *
        firstDenCofactor R (k + 1) +
      ∑ r ∈ (Finset.Icc 1 (k + 1)).attach,
        have hr1 : 1 ≤ r.1 := (Finset.mem_Icc.mp r.2).1
        have hrk : r.1 ≤ k + 1 := (Finset.mem_Icc.mp r.2).2
        ∑ i ∈ (Finset.range r.1).attach,
          have hir : i.1 < r.1 := Finset.mem_range.mp i.2
          MvPolynomial.X (Fin.last (k + 1)) ^ r.1 *
            polySquareFreeMonomial R (k + 1) (k + 1) *
            MvPolynomial.rename (embedVars (hir.le.trans hrk)) (genNumPoly R i.1) *
            MvPolynomial.aeval (polySubstParamZ R (k + 1) r.1)
              (genNumPoly R (k + 1 - r.1)) *
            secondDenCofactor R (k + 1) i.1 r.1
termination_by k => k
decreasing_by
  · exact Nat.lt_succ_self k
  · exact lt_of_lt_of_le hir hrk
  · omega

@[simp, grind =]
theorem genNumPoly_zero (R : Type*) [CommRing R] : genNumPoly R 0 = 1 := by
  simp [genNumPoly]

/-- Recursive step unfolding of `genNumPoly R (k + 1)`. -/
theorem genNumPoly_succ (R : Type*) [CommRing R] (k : ℕ) :
    genNumPoly R (k + 1) =
      MvPolynomial.X (Fin.castSucc ⟨k, Nat.lt_succ_self k⟩) *
          MvPolynomial.rename (embedVars (Nat.le_succ k)) (genNumPoly R k) *
          firstDenCofactor R (k + 1) +
        ∑ r ∈ (Finset.Icc 1 (k + 1)).attach,
          ∑ i ∈ (Finset.range r.1).attach,
            MvPolynomial.X (Fin.last (k + 1)) ^ r.1 *
              polySquareFreeMonomial R (k + 1) (k + 1) *
              MvPolynomial.rename (embedVars ((Finset.mem_range.mp i.2).le.trans
                (Finset.mem_Icc.mp r.2).2)) (genNumPoly R i.1) *
              MvPolynomial.aeval (polySubstParamZ R (k + 1) r.1)
                (genNumPoly R (k + 1 - r.1)) *
              secondDenCofactor R (k + 1) i.1 r.1 := by
  rw [genNumPoly]

/-- Cleared-denominator polynomiality: for every commutative ring `R` and
every `k : ℕ`, the product $D_k \cdot Q_k$ in `MvPowerSeries (Fin (k + 1)) R` equals the polynomial
`genNumPoly R k`. -/
theorem genDenPoly_mul_genSeries_eq_genNumPoly (R : Type*) [CommRing R] (k : ℕ) :
    (genDenPoly R k : MvPowerSeries (Fin (k + 1)) R) * genSeries R k =
      (genNumPoly R k : MvPowerSeries (Fin (k + 1)) R) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp
    · let K1 := k + 1
      have hK1 : 1 ≤ K1 := Nat.succ_pos k
      have hunit : IsUnit (1 - squareFreeMonomial R K1 K1) := by
        rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one,
          ← coe_polySquareFreeMonomial, constantCoeff_toMvPowerSeries,
          constantCoeff_polySquareFreeMonomial R hK1 le_rfl, sub_zero]
        exact isUnit_one
      refine hunit.mul_left_cancel ?_
      rw [← mul_assoc, mul_comm (1 - squareFreeMonomial R K1 K1), mul_assoc,
        genSeries_recursion_commRing R hK1, mul_add,
        ← Finset.sum_attach (Finset.Icc 1 K1), Finset.mul_sum]
      have ht1 : (genDenPoly R K1 : MvPowerSeries (Fin (K1 + 1)) R) *
          (MvPowerSeries.X (Fin.castSucc ⟨K1 - 1, by omega⟩) *
            MvPowerSeries.rename (embedVars (Nat.sub_le K1 1)) (genSeries R (K1 - 1))) =
          (1 - squareFreeMonomial R K1 K1) *
            ((MvPolynomial.X (Fin.castSucc ⟨k, Nat.lt_succ_self k⟩) *
              MvPolynomial.rename (embedVars (Nat.le_succ k)) (genNumPoly R k) *
              firstDenCofactor R K1 : MvPolynomial (Fin (K1 + 1)) R) :
              MvPowerSeries (Fin (K1 + 1)) R) := by
        rw [genDenPoly_eq_firstDenCofactor hK1]
        change MvPolynomial.coeToMvPowerSeries.ringHom _ * _ =
          _ * MvPolynomial.coeToMvPowerSeries.ringHom _
        simp only [map_mul, map_sub, map_one,
          MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X,
          coe_polySquareFreeMonomial]
        have hih := congrArg (MvPowerSeries.rename (embedVars (Nat.le_succ k)))
          (ih k (Nat.lt_succ_self k))
        rw [map_mul, ← toMvPowerSeries_rename_embedVars, ← toMvPowerSeries_rename_embedVars] at hih
        calc ((MvPolynomial.rename (embedVars (Nat.le_succ k)) (genDenPoly R k) :
                MvPowerSeries (Fin (K1 + 1)) R) *
              (1 - squareFreeMonomial R K1 K1) *
              (firstDenCofactor R K1 : MvPowerSeries (Fin (K1 + 1)) R)) *
            (MvPowerSeries.X (Fin.castSucc ⟨k, Nat.lt_succ_self k⟩) *
              MvPowerSeries.rename (embedVars (Nat.le_succ k)) (genSeries R k))
            = (1 - squareFreeMonomial R K1 K1) *
              (MvPowerSeries.X (Fin.castSucc ⟨k, Nat.lt_succ_self k⟩) *
                ((MvPolynomial.rename (embedVars (Nat.le_succ k)) (genDenPoly R k) :
                    MvPowerSeries (Fin (K1 + 1)) R) *
                  MvPowerSeries.rename (embedVars (Nat.le_succ k)) (genSeries R k)) *
                (firstDenCofactor R K1 : MvPowerSeries (Fin (K1 + 1)) R)) := by ring
          _ = _ := by rw [hih]
      have htsum : ∀ r ∈ (Finset.Icc 1 K1).attach,
          (genDenPoly R K1 : MvPowerSeries (Fin (K1 + 1)) R) *
            (invOneSubYRPow R K1 r.1 *
              (MvPowerSeries.X (Fin.last K1) ^ r.1 * squareFreeMonomial R K1 K1 *
                (∑ i ∈ Finset.range r.1,
                  if hik : i ≤ K1 then MvPowerSeries.rename (embedVars hik) (genSeries R i)
                  else 0) *
                MvPowerSeries.subst (substParamZ R K1 r.1) (genSeries R (K1 - r.1)))) =
          (1 - squareFreeMonomial R K1 K1) *
            ((∑ i ∈ (Finset.range r.1).attach,
              have hrk : r.1 ≤ K1 := (Finset.mem_Icc.mp r.2).2
              have hir : i.1 < r.1 := Finset.mem_range.mp i.2
              MvPolynomial.X (Fin.last K1) ^ r.1 *
                polySquareFreeMonomial R K1 K1 *
                MvPolynomial.rename (embedVars (hir.le.trans hrk)) (genNumPoly R i.1) *
                MvPolynomial.aeval (polySubstParamZ R K1 r.1) (genNumPoly R (K1 - r.1)) *
                secondDenCofactor R K1 i.1 r.1 : MvPolynomial (Fin (K1 + 1)) R) :
              MvPowerSeries (Fin (K1 + 1)) R) := by
        rintro ⟨r, hr⟩ _
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrk : r ≤ K1 := (Finset.mem_Icc.mp hr).2
        rw [← Finset.sum_attach (Finset.range r), Finset.mul_sum, Finset.sum_mul,
          Finset.mul_sum, Finset.mul_sum]
        change ∑ x ∈ (Finset.range r).attach, _ =
          (1 - squareFreeMonomial R K1 K1) *
            MvPolynomial.coeToMvPowerSeries.ringHom (∑ x ∈ (Finset.range r).attach, _)
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
        have hir : i < r := Finset.mem_range.mp hi
        have hik : i ≤ K1 := hir.le.trans hrk
        rw [dite_eq_left hik, genDenPoly_eq_secondDenCofactor hir hrk]
        change MvPolynomial.coeToMvPowerSeries.ringHom _ * _ =
          (1 - squareFreeMonomial R K1 K1) * MvPolynomial.coeToMvPowerSeries.ringHom _
        simp only [map_mul, map_sub, map_one, map_pow,
          MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X,
          coe_polySquareFreeMonomial]
        have hih_i := congrArg (MvPowerSeries.rename (embedVars hik))
          (ih i (lt_of_lt_of_le hir hrk))
        rw [map_mul, ← toMvPowerSeries_rename_embedVars,
          ← toMvPowerSeries_rename_embedVars] at hih_i
        have hih_zr := congrArg
          (MvPowerSeries.substAlgHom (R := R) (hasSubst_substParamZ R K1 hr1))
          (ih (K1 - r) (by omega))
        rw [map_mul, MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply,
          MvPowerSeries.substAlgHom_apply, ← toMvPowerSeries_aeval_polySubstParamZ hr1,
          ← toMvPowerSeries_aeval_polySubstParamZ hr1] at hih_zr
        have hinv := one_sub_yrPow_mul_invOneSubYRPow R K1 hr1
        calc ((MvPolynomial.rename (embedVars hik) (genDenPoly R i) :
                MvPowerSeries (Fin (K1 + 1)) R) *
              (MvPolynomial.aeval (polySubstParamZ R K1 r) (genDenPoly R (K1 - r)) :
                MvPowerSeries (Fin (K1 + 1)) R) *
              (1 - squareFreeMonomial R K1 K1) *
              (1 - MvPowerSeries.X (Fin.last K1) ^ r * squareFreeMonomial R K1 r) *
              (secondDenCofactor R K1 i r : MvPowerSeries (Fin (K1 + 1)) R)) *
            (invOneSubYRPow R K1 r *
              (MvPowerSeries.X (Fin.last K1) ^ r * squareFreeMonomial R K1 K1 *
                MvPowerSeries.rename (embedVars hik) (genSeries R i) *
                MvPowerSeries.subst (substParamZ R K1 r) (genSeries R (K1 - r))))
            = (1 - squareFreeMonomial R K1 K1) *
              ((1 - MvPowerSeries.X (Fin.last K1) ^ r * squareFreeMonomial R K1 r) *
                invOneSubYRPow R K1 r) *
              (MvPowerSeries.X (Fin.last K1) ^ r * squareFreeMonomial R K1 K1 *
                ((MvPolynomial.rename (embedVars hik) (genDenPoly R i) :
                    MvPowerSeries (Fin (K1 + 1)) R) *
                  MvPowerSeries.rename (embedVars hik) (genSeries R i)) *
                ((MvPolynomial.aeval (polySubstParamZ R K1 r) (genDenPoly R (K1 - r)) :
                    MvPowerSeries (Fin (K1 + 1)) R) *
                  MvPowerSeries.subst (substParamZ R K1 r) (genSeries R (K1 - r))) *
                (secondDenCofactor R K1 i r : MvPowerSeries (Fin (K1 + 1)) R)) := by ring
          _ = _ := by rw [hinv, mul_one, hih_i, hih_zr]
      rw [genNumPoly, ht1, Finset.sum_congr rfl htsum, ← Finset.mul_sum, ← mul_add]
      congr 1
      change _ = MvPolynomial.coeToMvPowerSeries.ringHom (_ + _)
      rw [map_add, map_sum]; rfl

/-- Over any field `K`, $Q_k = N_k / D_k$ in `MvPowerSeries (Fin (k + 1)) K`. -/
theorem genSeries_eq_genNumPoly_div_genDenPoly (K : Type*) [Field K] (k : ℕ) :
    genSeries K k =
      (genNumPoly K k : MvPowerSeries (Fin (k + 1)) K) /
        (genDenPoly K k : MvPowerSeries (Fin (k + 1)) K) := by
  have hunit := isUnit_toMvPowerSeries_genDenPoly K k
  have hc : MvPowerSeries.constantCoeff (genDenPoly K k : MvPowerSeries (Fin (k + 1)) K) ≠ 0 := by
    rw [constantCoeff_toMvPowerSeries, constantCoeff_genDenPoly]; exact one_ne_zero
  refine hunit.mul_left_cancel ?_
  rw [genDenPoly_mul_genSeries_eq_genNumPoly, mul_comm,
    mvPowerSeries_div_mul_cancel _ hc]

/-- Representation of $Q_k$ as a genuine multivariate rational function in
`FractionRing (MvPolynomial (Fin (k + 1)) K)`. -/
noncomputable def genRatFunc (K : Type*) [Field K] (k : ℕ) :
    FractionRing (MvPolynomial (Fin (k + 1)) K) :=
  algebraMap _ _ (genNumPoly K k) / algebraMap _ _ (genDenPoly K k)

theorem genRatFunc_def (K : Type*) [Field K] (k : ℕ) :
    genRatFunc K k =
      algebraMap (MvPolynomial (Fin (k + 1)) K) (FractionRing (MvPolynomial (Fin (k + 1)) K))
        (genNumPoly K k) /
      algebraMap (MvPolynomial (Fin (k + 1)) K) (FractionRing (MvPolynomial (Fin (k + 1)) K))
        (genDenPoly K k) := rfl

@[simp, grind =]
theorem genRatFunc_zero (K : Type*) [Field K] : genRatFunc K 0 = 1 := by
  simp [genRatFunc_def]

/-- Variable-inclusion field homomorphism `FractionRing (MvPolynomial (Fin (i + 1)) K) →+*
FractionRing (MvPolynomial (Fin (k + 1)) K)` induced by `embedVars hik`. -/
noncomputable def renameRatFunc (K : Type*) [Field K] {i k : ℕ} (hik : i ≤ k) :
    FractionRing (MvPolynomial (Fin (i + 1)) K) →+*
      FractionRing (MvPolynomial (Fin (k + 1)) K) :=
  have hinj : Function.Injective
      ((algebraMap (MvPolynomial (Fin (k + 1)) K)
          (FractionRing (MvPolynomial (Fin (k + 1)) K))).comp
        (MvPolynomial.rename (embedVars hik)).toRingHom) :=
    (IsFractionRing.injective (MvPolynomial (Fin (k + 1)) K)
      (FractionRing (MvPolynomial (Fin (k + 1)) K))).comp
      (MvPolynomial.rename_injective _ (embedVars hik).injective)
  IsFractionRing.lift hinj

@[simp]
theorem renameRatFunc_algebraMap (K : Type*) [Field K] {i k : ℕ} (hik : i ≤ k)
    (p : MvPolynomial (Fin (i + 1)) K) :
    renameRatFunc K hik (algebraMap _ _ p) =
      algebraMap _ _ (MvPolynomial.rename (embedVars hik) p) := by
  unfold renameRatFunc
  exact IsFractionRing.lift_algebraMap _ p

/-- Parameter-substitution field homomorphism `Q_{k - r} ↦ Q_{k - r}(Z_r)` on
`FractionRing (MvPolynomial ...)` induced by `polySubstParamZ K k r`. -/
noncomputable def substParamZRatFunc (K : Type*) [Field K] {k r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) :
    FractionRing (MvPolynomial (Fin (k - r + 1)) K) →+*
      FractionRing (MvPolynomial (Fin (k + 1)) K) :=
  have hinj : Function.Injective
      ((algebraMap (MvPolynomial (Fin (k + 1)) K)
          (FractionRing (MvPolynomial (Fin (k + 1)) K))).comp
        (MvPolynomial.aeval (polySubstParamZ K k r)).toRingHom) :=
    (IsFractionRing.injective (MvPolynomial (Fin (k + 1)) K)
      (FractionRing (MvPolynomial (Fin (k + 1)) K))).comp
      (injective_aeval_polySubstParamZ K hr hrk)
  IsFractionRing.lift hinj

@[simp]
theorem substParamZRatFunc_algebraMap (K : Type*) [Field K] {k r : ℕ}
    (hr : 1 ≤ r) (hrk : r ≤ k) (p : MvPolynomial (Fin (k - r + 1)) K) :
    substParamZRatFunc K hr hrk (algebraMap _ _ p) =
      algebraMap _ _ (MvPolynomial.aeval (polySubstParamZ K k r) p) := by
  unfold substParamZRatFunc
  exact IsFractionRing.lift_algebraMap _ p

private theorem one_sub_yrPow_poly_ne_zero (K : Type*) [Field K] {k j m : ℕ}
    (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    (1 - MvPolynomial.X (Fin.last k) ^ j * polySquareFreeMonomial K k m :
      MvPolynomial (Fin (k + 1)) K) ≠ 0 := by
  intro hz
  have := congrArg MvPolynomial.constantCoeff hz
  rw [map_sub, map_one, map_mul, constantCoeff_polySquareFreeMonomial K hm1 hmk, mul_zero,
    sub_zero, map_zero] at this
  exact one_ne_zero this

/-- Rational recursion in `FractionRing (MvPolynomial (Fin (k + 1)) K)`:
`genRatFunc K k` satisfies the main rational recursion in the field of multivariate rational
functions over `K`. -/
theorem genRatFunc_recursion (K : Type*) [Field K] {k : ℕ} (hk : 1 ≤ k) :
    let alg := algebraMap (MvPolynomial (Fin (k + 1)) K)
      (FractionRing (MvPolynomial (Fin (k + 1)) K))
    (1 - alg (polySquareFreeMonomial K k k)) * genRatFunc K k =
      alg (MvPolynomial.X (Fin.castSucc ⟨k - 1, by omega⟩)) *
          renameRatFunc K (Nat.sub_le k 1) (genRatFunc K (k - 1)) +
        ∑ r ∈ Finset.Icc 1 k,
          if h : 1 ≤ r ∧ r ≤ k then
            (alg (MvPolynomial.X (Fin.last k) ^ r * polySquareFreeMonomial K k k) /
                alg (1 - MvPolynomial.X (Fin.last k) ^ r * polySquareFreeMonomial K k r)) *
              (∑ i ∈ Finset.range r,
                if hik : i ≤ k then renameRatFunc K hik (genRatFunc K i) else 0) *
              substParamZRatFunc K h.1 h.2 (genRatFunc K (k - r))
          else 0 := by
  rcases k with _ | k
  · omega
  · let K1 := k + 1
    dsimp only
    set alg := algebraMap (MvPolynomial (Fin (K1 + 1)) K)
      (FractionRing (MvPolynomial (Fin (K1 + 1)) K))
    have hD_ne : alg (genDenPoly K K1) ≠ 0 :=
      (IsFractionRing.to_map_eq_zero_iff
        (K := FractionRing (MvPolynomial (Fin (K1 + 1)) K))).not.mpr
        (genDenPoly_ne_zero K K1)
    refine mul_right_cancel₀ hD_ne ?_
    have hLHS : (1 - alg (polySquareFreeMonomial K K1 K1)) * genRatFunc K K1 *
        alg (genDenPoly K K1) =
        (1 - alg (polySquareFreeMonomial K K1 K1)) * alg (genNumPoly K K1) := by
      rw [genRatFunc_def, mul_assoc, div_mul_cancel₀ _ hD_ne]
    rw [hLHS, add_mul, ← Finset.sum_attach (Finset.Icc 1 K1), Finset.sum_mul]
    have ht1 : alg (MvPolynomial.X (Fin.castSucc ⟨k + 1 - 1, by omega⟩)) *
        renameRatFunc K (Nat.sub_le (k + 1) 1) (genRatFunc K (k + 1 - 1)) * alg (genDenPoly K K1) =
        (1 - alg (polySquareFreeMonomial K K1 K1)) *
          alg (MvPolynomial.X (Fin.castSucc ⟨k, Nat.lt_succ_self k⟩) *
            MvPolynomial.rename (embedVars (Nat.le_succ k)) (genNumPoly K k) *
            firstDenCofactor K K1) := by
      change alg (MvPolynomial.X (Fin.castSucc ⟨k, Nat.lt_succ_self k⟩)) *
        renameRatFunc K (Nat.le_succ k) (genRatFunc K k) * alg (genDenPoly K K1) = _
      rw [genRatFunc_def, map_div₀, renameRatFunc_algebraMap, renameRatFunc_algebraMap,
        genDenPoly_eq_firstDenCofactor (Nat.succ_pos k)]
      have hrenD_ne : alg (MvPolynomial.rename (embedVars (Nat.le_succ k)) (genDenPoly K k)) ≠ 0 :=
        (IsFractionRing.to_map_eq_zero_iff
          (K := FractionRing (MvPolynomial (Fin (K1 + 1)) K))).not.mpr
          ((map_ne_zero_iff _ (MvPolynomial.rename_injective _ (embedVars _).injective)).mpr
            (genDenPoly_ne_zero K k))
      simp only [map_mul, map_sub, map_one]
      calc alg (MvPolynomial.X (Fin.castSucc ⟨k, Nat.lt_succ_self k⟩)) *
            (alg (MvPolynomial.rename (embedVars (Nat.le_succ k)) (genNumPoly K k)) /
              alg (MvPolynomial.rename (embedVars (Nat.le_succ k)) (genDenPoly K k))) *
            (alg (MvPolynomial.rename (embedVars (Nat.le_succ k)) (genDenPoly K k)) *
              (1 - alg (polySquareFreeMonomial K K1 K1)) * alg (firstDenCofactor K K1))
          = (1 - alg (polySquareFreeMonomial K K1 K1)) *
            (alg (MvPolynomial.X (Fin.castSucc ⟨k, Nat.lt_succ_self k⟩)) *
              ((alg (MvPolynomial.rename (embedVars (Nat.le_succ k)) (genNumPoly K k)) /
                alg (MvPolynomial.rename (embedVars (Nat.le_succ k)) (genDenPoly K k))) *
                alg (MvPolynomial.rename (embedVars (Nat.le_succ k)) (genDenPoly K k))) *
              alg (firstDenCofactor K K1)) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hrenD_ne]
    have htsum : ∀ r ∈ (Finset.Icc 1 K1).attach,
        (if h : 1 ≤ r.1 ∧ r.1 ≤ K1 then
          (alg (MvPolynomial.X (Fin.last K1) ^ r.1 * polySquareFreeMonomial K K1 K1) /
              alg (1 - MvPolynomial.X (Fin.last K1) ^ r.1 * polySquareFreeMonomial K K1 r.1)) *
            (∑ i ∈ Finset.range r.1,
              if hik : i ≤ K1 then renameRatFunc K hik (genRatFunc K i) else 0) *
            substParamZRatFunc K h.1 h.2 (genRatFunc K (K1 - r.1))
        else 0) * alg (genDenPoly K K1) =
        (1 - alg (polySquareFreeMonomial K K1 K1)) *
          alg (∑ i ∈ (Finset.range r.1).attach,
            have hrk : r.1 ≤ K1 := (Finset.mem_Icc.mp r.2).2
            have hir : i.1 < r.1 := Finset.mem_range.mp i.2
            MvPolynomial.X (Fin.last K1) ^ r.1 *
              polySquareFreeMonomial K K1 K1 *
              MvPolynomial.rename (embedVars (hir.le.trans hrk)) (genNumPoly K i.1) *
              MvPolynomial.aeval (polySubstParamZ K K1 r.1) (genNumPoly K (K1 - r.1)) *
              secondDenCofactor K K1 i.1 r.1) := by
      rintro ⟨r, hr⟩ _
      have hr1 := (Finset.mem_Icc.mp hr).1
      have hrk := (Finset.mem_Icc.mp hr).2
      rw [dite_eq_left ⟨hr1, hrk⟩, ← Finset.sum_attach (Finset.range r),
        Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
      have hir : i < r := Finset.mem_range.mp hi
      have hik : i ≤ K1 := hir.le.trans hrk
      rw [dite_eq_left hik, genRatFunc_def, genRatFunc_def,
        map_div₀, map_div₀, renameRatFunc_algebraMap, renameRatFunc_algebraMap,
        substParamZRatFunc_algebraMap, substParamZRatFunc_algebraMap,
        genDenPoly_eq_secondDenCofactor hir hrk]
      have hlin_ne : alg (1 - MvPolynomial.X (Fin.last K1) ^ r * polySquareFreeMonomial K K1 r) ≠
          0 :=
        (IsFractionRing.to_map_eq_zero_iff
          (K := FractionRing (MvPolynomial (Fin (K1 + 1)) K))).not.mpr
          (one_sub_yrPow_poly_ne_zero K hr1 hrk)
      have hDi_ne : alg (MvPolynomial.rename (embedVars hik) (genDenPoly K i)) ≠ 0 :=
        (IsFractionRing.to_map_eq_zero_iff
          (K := FractionRing (MvPolynomial (Fin (K1 + 1)) K))).not.mpr
          ((map_ne_zero_iff _ (MvPolynomial.rename_injective _ (embedVars _).injective)).mpr
            (genDenPoly_ne_zero K i))
      have hDZr_ne :
          alg (MvPolynomial.aeval (polySubstParamZ K K1 r) (genDenPoly K (K1 - r))) ≠ 0 :=
        (IsFractionRing.to_map_eq_zero_iff
          (K := FractionRing (MvPolynomial (Fin (K1 + 1)) K))).not.mpr
          ((map_ne_zero_iff _ (injective_aeval_polySubstParamZ K hr1 hrk)).mpr
            (genDenPoly_ne_zero K (K1 - r)))
      simp only [map_mul, map_sub, map_one, map_pow] at hlin_ne ⊢
      calc (alg (MvPolynomial.X (Fin.last K1)) ^ r * alg (polySquareFreeMonomial K K1 K1) /
              (1 - alg (MvPolynomial.X (Fin.last K1)) ^ r * alg (polySquareFreeMonomial K K1 r)) *
            (alg (MvPolynomial.rename (embedVars hik) (genNumPoly K i)) /
              alg (MvPolynomial.rename (embedVars hik) (genDenPoly K i))) *
            (alg (MvPolynomial.aeval (polySubstParamZ K K1 r) (genNumPoly K (K1 - r))) /
              alg (MvPolynomial.aeval (polySubstParamZ K K1 r) (genDenPoly K (K1 - r))))) *
            (alg (MvPolynomial.rename (embedVars hik) (genDenPoly K i)) *
              alg (MvPolynomial.aeval (polySubstParamZ K K1 r) (genDenPoly K (K1 - r))) *
              (1 - alg (polySquareFreeMonomial K K1 K1)) *
              (1 - alg (MvPolynomial.X (Fin.last K1)) ^ r * alg (polySquareFreeMonomial K K1 r)) *
              alg (secondDenCofactor K K1 i r))
          = (1 - alg (polySquareFreeMonomial K K1 K1)) *
            (((alg (MvPolynomial.X (Fin.last K1)) ^ r * alg (polySquareFreeMonomial K K1 K1) /
                (1 - alg (MvPolynomial.X (Fin.last K1)) ^ r *
                  alg (polySquareFreeMonomial K K1 r))) *
              (1 - alg (MvPolynomial.X (Fin.last K1)) ^ r * alg (polySquareFreeMonomial K K1 r))) *
              ((alg (MvPolynomial.rename (embedVars hik) (genNumPoly K i)) /
                  alg (MvPolynomial.rename (embedVars hik) (genDenPoly K i))) *
                alg (MvPolynomial.rename (embedVars hik) (genDenPoly K i))) *
              ((alg (MvPolynomial.aeval (polySubstParamZ K K1 r) (genNumPoly K (K1 - r))) /
                  alg (MvPolynomial.aeval (polySubstParamZ K K1 r) (genDenPoly K (K1 - r)))) *
                alg (MvPolynomial.aeval (polySubstParamZ K K1 r) (genDenPoly K (K1 - r)))) *
              alg (secondDenCofactor K K1 i r)) := by ring
        _ = _ := by
          rw [div_mul_cancel₀ _ hlin_ne, div_mul_cancel₀ _ hDi_ne, div_mul_cancel₀ _ hDZr_ne]
    rw [ht1, Finset.sum_congr rfl htsum, ← Finset.mul_sum, ← mul_add, ← map_sum, ← map_add,
      genNumPoly]

end Papers.arxiv_2107_09149
