module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guillermo Gallego and Gerardo Berbeglia, "Bounds and Heuristics for Multi-Product Personalized
Pricing", arXiv:2102.03038 (v2), https://arxiv.org/abs/2102.03038. Original paper copyright (c)
2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.Optimization.Complementarity.PositivelyBounded
public import Papers.arxiv_2102_03038.Basic

import PaperLib.LinearAlgebra.Matrix.PMatrixScaling
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Multi-Product Personalized Pricing: Substitute Conditions, Jacobians, and Robust Factor

Formalization of Section 2 (lines 159–195) and the Appendix proof (lines 383–399) of
Guillermo Gallego and Gerardo Berbeglia, "Bounds and Heuristics for Multi-Product Personalized
Pricing" (`arXiv:2102.03038v2`):

1. **Weak substitutes and aggregate monotonicity (Proposition 1, ``)**:
   coordinatewise cross-price monotonicity `IsWeakSubstitutesOn` (`P1`) and weighted demand
   antitonicity `IsAggregateMonotoneAlongOn` (`P2`), proving `filteredDemand ≤ factorDemand`
   (`A1`) both on `nonnegPriceSet N` and globally on `N → ℝ`, and deducing the single-factor
   performance bound under `P1` and `P2`.
2. **Diagonal rescaling, differentiable Jacobian remark, and Gale–Nikaido repair**:
   diagonal rescaling invariance `diagScaledDemand` reducing general `f > 0` to `f = e`,
   concrete `2 × 2` linear counterexample
   `exists_weakSubstitutes_aggregateMonotone_not_injective` showing weak `P1` and `P2` do not
   imply Jacobian invertibility or injectivity (and that `∇d(p)` has non-negative rather than
   non-positive off-diagonal entries), general entrywise inverse nonnegativity
   `inv_nonneg_of_isNonsingularMMatrix` for nonsingular M-matrices, and the repaired
   strict-monotonicity theorem (`neg_jacobian_isNonsingularMMatrix_of_strictAggregateMonotone`,
   `inv_jacobian_nonpos_of_strictAggregateMonotone`, and
   `injectiveOn_Icc_of_strictAggregateMonotone`) via
   `Matrix.isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos` and Gale–Nikaido
   (`Complementarity.exists_mul_sub_pos_of_isPMatrix_jacobian`).
3. **Economic factor, robust factor, and Theorem 2 (``)**: revenue-weighted
   economic factor `economicFactor`, geometric-mean robust factor
   `robustFactor i = √(pMin i * pMax i)`, minimax ratio spread
   `robustPriceSpread = max_i pMax i / pMin i`, proof that `robustPriceSpread ≤ priceRatioSpread`
   for every positive factor `f`, exact attainment at `robustFactor`, and the resulting minimax
   single-factor profit guarantee.

## Main declarations

- `Papers.arxiv_2102_03038.IsWeakSubstitutesOn`,
  `Papers.arxiv_2102_03038.IsWeakSubstitutes`,
  `Papers.arxiv_2102_03038.IsAggregateMonotoneAlongOn`,
  `Papers.arxiv_2102_03038.IsAggregateMonotoneAlong`,
  `Papers.arxiv_2102_03038.filteredDemand_le_factorDemand_on_nonneg`,
  `Papers.arxiv_2102_03038.filteredDemand_le_factorDemand`,
  `Papers.arxiv_2102_03038.optPersonalizedProfit_le_singleFactorBound_of_substitutes`.
- `Papers.arxiv_2102_03038.diagScaledDemand`,
  `Papers.arxiv_2102_03038.isWeakSubstitutes_diagScaledDemand_iff`,
  `Papers.arxiv_2102_03038.isAggregateMonotoneAlong_one_diagScaledDemand_iff`,
  `Papers.arxiv_2102_03038.exists_weakSubstitutes_aggregateMonotone_not_injective`,
  `Papers.arxiv_2102_03038.mulVec_nonneg_of_isZMatrix_of_isPMatrix`,
  `Papers.arxiv_2102_03038.inv_nonneg_of_isNonsingularMMatrix`,
  `Papers.arxiv_2102_03038.neg_jacobian_isNonsingularMMatrix_of_strictAggregateMonotone`,
  `Papers.arxiv_2102_03038.inv_jacobian_nonpos_of_strictAggregateMonotone`,
  `Papers.arxiv_2102_03038.injectiveOn_Icc_of_strictAggregateMonotone`.
- `Papers.arxiv_2102_03038.economicFactor`,
  `Papers.arxiv_2102_03038.sum_economicWeight_eq_one`,
  `Papers.arxiv_2102_03038.economicFactor_mem_Icc_productMinMax`,
  `Papers.arxiv_2102_03038.productMaxPrice`,
  `Papers.arxiv_2102_03038.productMinPrice`,
  `Papers.arxiv_2102_03038.robustFactor`,
  `Papers.arxiv_2102_03038.productPriceSpread`,
  `Papers.arxiv_2102_03038.robustPriceSpread`,
  `Papers.arxiv_2102_03038.robustPriceSpread_le_priceRatioSpread`,
  `Papers.arxiv_2102_03038.priceRatioSpread_robustFactor_eq`,
  `Papers.arxiv_2102_03038.singleFactorBoundFactor_robustFactor_le`,
  `Papers.arxiv_2102_03038.optPersonalizedProfit_le_robustBound_mul`.

## Source correspondence

- `PPV9.tex` (`arXiv:2102.03038v2`), Section 2 (lines 159–195) &
  Appendix (lines 383–399):
  - Proposition 1 (``, lines 159–166) and Appendix proof (lines 383–399):
    `IsWeakSubstitutesOn`, `IsAggregateMonotoneAlongOn`,
    `filteredDemand_le_factorDemand_on_nonneg`, `filteredDemand_le_factorDemand`,
    `optPersonalizedProfit_le_singleFactorBound_of_substitutes`.
  - Differentiable Jacobian remark and diagonal scaling (line 169): `diagScaledDemand`,
    `exists_weakSubstitutes_aggregateMonotone_not_injective`,
    `neg_jacobian_isNonsingularMMatrix_of_strictAggregateMonotone`,
    `inv_jacobian_nonpos_of_strictAggregateMonotone`,
    `injectiveOn_Icc_of_strictAggregateMonotone`.
  - Economic factor, robust factor, and Theorem 2 (``, lines 177–195):
    `economicFactor`, `sum_economicWeight_eq_one`, `economicFactor_mem_Icc_productMinMax`,
    `robustFactor`, `robustPriceSpread`, `robustPriceSpread_le_priceRatioSpread`,
    `priceRatioSpread_robustFactor_eq`, `singleFactorBoundFactor_robustFactor_le`,
    `optPersonalizedProfit_le_robustBound_mul`.

## Formalization Notes

- Section 2, line 169: claims `∂d_i(p)/∂p_k ≤ 0` for `i ≠ k` and that weak `P1` and `P2` imply
  `∇d(p)` is a P-matrix with nonnegative inverse and injective `d`. By `P1`, `∂d_i(p)/∂p_k ≥ 0`
  (`-∇d(p)` is a Z-matrix), and weak `P1` + `P2` admit singular non-injective linear examples
  (`exists_weakSubstitutes_aggregateMonotone_not_injective`); under strict aggregate monotonicity
  `∑ i, f i * ∂d_i/∂p_k < 0`, `-∇d(p)` is a nonsingular M-matrix with `(-∇d(p))⁻¹ ≥ 0` and `d`
  is globally injective on coordinate rectangles (`injectiveOn_Icc_of_strictAggregateMonotone`).
- Section 2, line 177: in `α_j = θ_j R^j / R̄`, `R^j` denotes `R^*_j` (already written `R^*_j` on
  line 79).
- Section 2, lines 189–191: in the proof of Theorem 2 (``), `p_{kj}` and
  `p^*_{kj}` denote the personalized optimal price `p̄_{kj}` from line 177.
-/

@[expose] public section

namespace Papers.arxiv_2102_03038

open Finset Matrix Set

/-! ### 1. Sufficient Conditions P1 and P2 for A1 (Proposition 1) -/

section SubstituteConditions

variable {N : Type*} [DecidableEq N]

/-- Property `P1` on `S`: `d i p` is weakly increasing in every other price coordinate `p k`
(`k ≠ i`). -/
def IsWeakSubstitutesOn (S : Set (N → ℝ)) (d : N → (N → ℝ) → ℝ) : Prop :=
  ∀ i k : N, k ≠ i → ∀ p ∈ S, ∀ t : ℝ, p k ≤ t → Function.update p k t ∈ S →
    d i p ≤ d i (Function.update p k t)

/-- Global weak-substitutes property `P1` on `N → ℝ`. -/
def IsWeakSubstitutes (d : N → (N → ℝ) → ℝ) : Prop :=
  IsWeakSubstitutesOn Set.univ d

/-- Definitional expansion of `IsWeakSubstitutes`. -/
theorem isWeakSubstitutes_def (d : N → (N → ℝ) → ℝ) :
    IsWeakSubstitutes d ↔
      ∀ i k : N, k ≠ i → ∀ (p : N → ℝ) (t : ℝ), p k ≤ t → d i p ≤ d i (Function.update p k t) := by
  simp [IsWeakSubstitutes, IsWeakSubstitutesOn]

/-- Unfolding lemma for `IsWeakSubstitutes`. -/
@[simp, grind =]
theorem isWeakSubstitutes_iff {d : N → (N → ℝ) → ℝ} :
    IsWeakSubstitutes d ↔
      ∀ i k : N, k ≠ i → ∀ (p : N → ℝ) (t : ℝ), p k ≤ t → d i p ≤ d i (Function.update p k t) :=
  isWeakSubstitutes_def d

/-- Property `P2` on `S`: the `f`-weighted demand `∑ l, f l * d l p` is weakly decreasing in each
coordinate `p i`. -/
def IsAggregateMonotoneAlongOn [Fintype N] (S : Set (N → ℝ)) (d : N → (N → ℝ) → ℝ)
    (f : N → ℝ) : Prop :=
  ∀ i : N, ∀ p ∈ S, ∀ t : ℝ, p i ≤ t → Function.update p i t ∈ S →
    ∑ l : N, f l * d l (Function.update p i t) ≤ ∑ l : N, f l * d l p

/-- Global `f`-weighted demand antitonicity `P2` on `N → ℝ`. -/
def IsAggregateMonotoneAlong [Fintype N] (d : N → (N → ℝ) → ℝ) (f : N → ℝ) : Prop :=
  IsAggregateMonotoneAlongOn Set.univ d f

/-- Definitional expansion of `IsAggregateMonotoneAlong`. -/
theorem isAggregateMonotoneAlong_def [Fintype N] (d : N → (N → ℝ) → ℝ) (f : N → ℝ) :
    IsAggregateMonotoneAlong d f ↔
      ∀ (i : N) (p : N → ℝ) (t : ℝ), p i ≤ t →
        ∑ l : N, f l * d l (Function.update p i t) ≤ ∑ l : N, f l * d l p := by
  simp [IsAggregateMonotoneAlong, IsAggregateMonotoneAlongOn]

/-- Unfolding lemma for `IsAggregateMonotoneAlong`. -/
@[simp, grind =]
theorem isAggregateMonotoneAlong_iff [Fintype N] {d : N → (N → ℝ) → ℝ} {f : N → ℝ} :
    IsAggregateMonotoneAlong d f ↔
      ∀ (i : N) (p : N → ℝ) (t : ℝ), p i ≤ t →
        ∑ l : N, f l * d l (Function.update p i t) ≤ ∑ l : N, f l * d l p :=
  isAggregateMonotoneAlong_def d f

omit [DecidableEq N] in
private def coordHybrid [Fintype N] (e : N ≃ Fin (Fintype.card N)) (u v : N → ℝ) (m : ℕ)
    (r : N) : ℝ :=
  if (e r).1 < m then v r else u r

omit [DecidableEq N] in
private lemma coordHybrid_zero [Fintype N] (e : N ≃ Fin (Fintype.card N)) (u v : N → ℝ) :
    coordHybrid e u v 0 = u := by
  ext r
  simp [coordHybrid]

omit [DecidableEq N] in
private lemma coordHybrid_card [Fintype N] (e : N ≃ Fin (Fintype.card N)) (u v : N → ℝ) :
    coordHybrid e u v (Fintype.card N) = v := by
  ext r
  simp [coordHybrid, (e r).isLt]

private lemma coordHybrid_succ [Fintype N] (e : N ≃ Fin (Fintype.card N))
    (u v : N → ℝ) {m : ℕ} (hm : m < Fintype.card N) :
    coordHybrid e u v (m + 1) =
      Function.update (coordHybrid e u v m) (e.symm ⟨m, hm⟩) (v (e.symm ⟨m, hm⟩)) := by
  ext r
  by_cases hr : r = e.symm ⟨m, hm⟩
  · subst hr
    simp [coordHybrid]
  · rw [Function.update_of_ne hr]
    have hne : (e r).1 ≠ m := fun h ↦ hr (e.symm_apply_eq.mpr (Fin.ext h).symm).symm
    dsimp [coordHybrid]
    by_cases hlt : (e r).1 < m
    · have hlt1 : (e r).1 < m + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt1]
    · have hnot : ¬((e r).1 < m + 1) := by omega
      simp [hlt, hnot]

omit [DecidableEq N] in
private lemma coordHybrid_nonneg [Fintype N] (e : N ≃ Fin (Fintype.card N)) {u v : N → ℝ}
    (hu : ∀ r, 0 ≤ u r) (hv : ∀ r, 0 ≤ v r) (m : ℕ) (r : N) :
    0 ≤ coordHybrid e u v m r := by
  dsimp [coordHybrid]
  split_ifs
  · exact hv r
  · exact hu r

private lemma sum_mul_antitone_of_nonneg [Fintype N] {d : N → (N → ℝ) → ℝ} {f : N → ℝ}
    (hP2 : IsAggregateMonotoneAlongOn (nonnegPriceSet N) d f)
    {u v : N → ℝ} (hu : u ∈ nonnegPriceSet N) (hv : v ∈ nonnegPriceSet N) (huv : ∀ r, u r ≤ v r) :
    ∑ l : N, f l * d l v ≤ ∑ l : N, f l * d l u := by
  let e := Fintype.equivFin N
  have hstep : ∀ m ≤ Fintype.card N,
      ∑ l : N, f l * d l (coordHybrid e u v m) ≤ ∑ l : N, f l * d l u := by
    intro m hm
    induction m with
    | zero =>
      rw [coordHybrid_zero]
    | succ m ih =>
      have hm_lt : m < Fintype.card N := hm
      let k := e.symm ⟨m, hm_lt⟩
      have hle_k : coordHybrid e u v m k ≤ v k := by
        dsimp [coordHybrid, k]
        simp [huv _]
      have hmem1 : coordHybrid e u v m ∈ nonnegPriceSet N := coordHybrid_nonneg e hu hv m
      have hmem2 : Function.update (coordHybrid e u v m) k (v k) ∈ nonnegPriceSet N := by
        rw [← coordHybrid_succ e u v hm_lt]
        exact coordHybrid_nonneg e hu hv (m + 1)
      calc ∑ l : N, f l * d l (coordHybrid e u v (m + 1))
          = ∑ l : N, f l * d l (Function.update (coordHybrid e u v m) k (v k)) := by
              rw [coordHybrid_succ e u v hm_lt]
        _ ≤ ∑ l : N, f l * d l (coordHybrid e u v m) := hP2 k _ hmem1 (v k) hle_k hmem2
        _ ≤ ∑ l : N, f l * d l u := ih (Nat.le_of_succ_le hm)
  simpa only [coordHybrid_card] using hstep (Fintype.card N) le_rfl

private lemma apply_le_of_eq_of_le_of_nonneg [Finite N] {d : N → (N → ℝ) → ℝ}
    (hP1 : IsWeakSubstitutesOn (nonnegPriceSet N) d)
    {u v : N → ℝ} (hu : u ∈ nonnegPriceSet N) (hv : v ∈ nonnegPriceSet N)
    (huv : ∀ r, u r ≤ v r) {i : N} (hi : u i = v i) :
    d i u ≤ d i v := by
  let _ := Fintype.ofFinite N
  let e := Fintype.equivFin N
  have hstep : ∀ m ≤ Fintype.card N, d i u ≤ d i (coordHybrid e u v m) := by
    intro m hm
    induction m with
    | zero =>
      rw [coordHybrid_zero]
    | succ m ih =>
      have hm_lt : m < Fintype.card N := hm
      let k := e.symm ⟨m, hm_lt⟩
      have hind := ih (Nat.le_of_succ_le hm)
      rw [coordHybrid_succ e u v hm_lt]
      by_cases hki : k = i
      · subst hki
        have hnoop : Function.update (coordHybrid e u v m) k (v k) = coordHybrid e u v m := by
          ext r
          by_cases hr : r = k
          · subst hr
            dsimp [coordHybrid]
            simp [hi]
          · exact Function.update_of_ne hr _ _
        rwa [hnoop]
      · have hle_k : coordHybrid e u v m k ≤ v k := by
          dsimp [coordHybrid, k]
          simp [huv _]
        have hmem1 : coordHybrid e u v m ∈ nonnegPriceSet N := coordHybrid_nonneg e hu hv m
        have hmem2 : Function.update (coordHybrid e u v m) k (v k) ∈ nonnegPriceSet N := by
          rw [← coordHybrid_succ e u v hm_lt]
          exact coordHybrid_nonneg e hu hv (m + 1)
        exact hind.trans (hP1 i k hki _ hmem1 (v k) hle_k hmem2)
  simpa only [coordHybrid_card] using hstep (Fintype.card N) le_rfl

/-- **Proposition 1 (``, nonnegative orthant version)**: if `f ≥ 0`, `θ ≥ 0`,
`d ≥ 0` on `nonnegPriceSet N`, `pBar j ∈ nonnegPriceSet N`, and every segment `j` satisfies `P1`
(`IsWeakSubstitutesOn (nonnegPriceSet N)`) and `P2`
(`IsAggregateMonotoneAlongOn (nonnegPriceSet N) · f`), then `A1` holds:
`filteredDemand d pBar θ f q ≤ factorDemand d θ f q` for all `q ≥ 0`. -/
theorem filteredDemand_le_factorDemand_on_nonneg {M : Type*} [Fintype N] [Fintype M]
    {d : M → N → (N → ℝ) → ℝ} {θ : M → ℝ} {pBar : M → N → ℝ} {f : N → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hθ : ∀ j, 0 ≤ θ j)
    (hd : ∀ j i p, p ∈ nonnegPriceSet N → 0 ≤ d j i p)
    (hpBar : ∀ j, pBar j ∈ nonnegPriceSet N)
    (hP1 : ∀ j, IsWeakSubstitutesOn (nonnegPriceSet N) (d j))
    (hP2 : ∀ j, IsAggregateMonotoneAlongOn (nonnegPriceSet N) (d j) f)
    {q : ℝ} (hq : 0 ≤ q) :
    filteredDemand d pBar θ f q ≤ factorDemand d θ f q := by
  rw [filteredDemand_def, factorDemand_def]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hθ j)
  let qf : N → ℝ := fun i ↦ q * f i
  let w : N → ℝ := fun i ↦ max (pBar j i) (qf i)
  have hqf_mem : qf ∈ nonnegPriceSet N := fun i ↦ mul_nonneg hq (hf i)
  have hw_mem : w ∈ nonnegPriceSet N := fun i ↦ le_max_of_le_left (hpBar j i)
  have hqf_le_w : ∀ i, qf i ≤ w i := fun i ↦ le_max_right _ _
  have hpBar_le_w : ∀ i, pBar j i ≤ w i := fun i ↦ le_max_left _ _
  have hP2_w : ∑ i : N, f i * d j i w ≤ ∑ i : N, f i * d j i qf :=
    sum_mul_antitone_of_nonneg (hP2 j) hqf_mem hw_mem hqf_le_w
  have hcomplement :
      ∑ i : N, f i * d j i qf * (1 - filterIndicator pBar f j i q) ≤
        ∑ i : N, f i * d j i w * (1 - filterIndicator pBar f j i q) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hfi0 : f i = 0
    · simp [hfi0]
    · have hfi_pos : 0 < f i := lt_of_le_of_ne (hf i) (Ne.symm hfi0)
      rw [filterIndicator_def]
      split_ifs with hqi
      · simp
      · rw [sub_zero, mul_one, mul_one]
        have hlt : pBar j i < qf i := (div_lt_iff₀ hfi_pos).mp (not_le.mp hqi)
        have hwi_eq : qf i = w i := (max_eq_right hlt.le).symm
        exact mul_le_mul_of_nonneg_left
          (apply_le_of_eq_of_le_of_nonneg (hP1 j) hqf_mem hw_mem hqf_le_w hwi_eq) (hf i)
  have hmid :
      ∑ i : N, f i * d j i w * filterIndicator pBar f j i q ≤
        ∑ i : N, f i * d j i qf * filterIndicator pBar f j i q := by
    have h1 :
        (∑ i : N, f i * d j i w * filterIndicator pBar f j i q) +
          ∑ i : N, f i * d j i w * (1 - filterIndicator pBar f j i q) =
          ∑ i : N, f i * d j i w := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have h2 :
        (∑ i : N, f i * d j i qf * filterIndicator pBar f j i q) +
          ∑ i : N, f i * d j i qf * (1 - filterIndicator pBar f j i q) =
          ∑ i : N, f i * d j i qf := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith
  have hpBar_to_w :
      filteredSegmentDemand d pBar f j q ≤
        ∑ i : N, f i * d j i w * filterIndicator pBar f j i q := by
    rw [filteredSegmentDemand_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [filterIndicator_def]
    split_ifs with hqi
    · rw [mul_one, mul_one]
      have hle : qf i ≤ pBar j i := by
        by_cases hfi0 : f i = 0
        · simp only [qf, hfi0, mul_zero]
          exact hpBar j i
        · have hfi_pos : 0 < f i := lt_of_le_of_ne (hf i) (Ne.symm hfi0)
          exact (le_div_iff₀ hfi_pos).mp hqi
      have hwi_eq : pBar j i = w i := (max_eq_left hle).symm
      exact mul_le_mul_of_nonneg_left
        (apply_le_of_eq_of_le_of_nonneg (hP1 j) (hpBar j) hw_mem hpBar_le_w hwi_eq) (hf i)
    · simp
  have hdrop :
      ∑ i : N, f i * d j i qf * filterIndicator pBar f j i q ≤ ∑ i : N, f i * d j i qf := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hnonneg : 0 ≤ f i * d j i qf := mul_nonneg (hf i) (hd j i qf hqf_mem)
    rw [filterIndicator_def]
    split_ifs
    · rw [mul_one]
    · simpa only [mul_zero] using hnonneg
  exact hpBar_to_w.trans (hmid.trans hdrop)

/-- **Proposition 1 (``, global version)**: if `P1` and `P2` hold on all of
`N → ℝ`, then `A1` holds for all `q ≥ 0`. -/
theorem filteredDemand_le_factorDemand {M : Type*} [Fintype N] [Fintype M]
    {d : M → N → (N → ℝ) → ℝ} {θ : M → ℝ} {pBar : M → N → ℝ} {f : N → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hθ : ∀ j, 0 ≤ θ j)
    (hd : ∀ j i p, p ∈ nonnegPriceSet N → 0 ≤ d j i p)
    (hpBar : ∀ j, pBar j ∈ nonnegPriceSet N)
    (hP1 : ∀ j, IsWeakSubstitutes (d j))
    (hP2 : ∀ j, IsAggregateMonotoneAlong (d j) f)
    {q : ℝ} (hq : 0 ≤ q) :
    filteredDemand d pBar θ f q ≤ factorDemand d θ f q :=
  filteredDemand_le_factorDemand_on_nonneg hf hθ hd hpBar
    (fun j i k hki p _ t ht _ ↦ hP1 j i k hki p (Set.mem_univ p) t ht (Set.mem_univ _))
    (fun j i p _ t ht _ ↦ hP2 j i p (Set.mem_univ p) t ht (Set.mem_univ _)) hq

/-- Combined Theorem 1 + Proposition 1 single-factor performance guarantee under `P1` and `P2`. -/
theorem optPersonalizedProfit_le_singleFactorBound_of_substitutes {M : Type*}
    [Fintype N] [Nonempty N] [Fintype M] [Nonempty M]
    {d : M → N → (N → ℝ) → ℝ} {θ : M → ℝ} {pBar : M → N → ℝ} {f : N → ℝ}
    (hf : ∀ i, 0 < f i) (hθ : ∀ j, 0 ≤ θ j)
    (hd : ∀ j i p, p ∈ nonnegPriceSet N → 0 ≤ d j i p)
    (hpBar_pos : ∀ j i, 0 < pBar j i)
    (hmax : ∀ j, IsMaxOn (segmentProfit d j) (nonnegPriceSet N) (pBar j))
    (hP1 : ∀ j, IsWeakSubstitutesOn (nonnegPriceSet N) (d j))
    (hP2 : ∀ j, IsAggregateMonotoneAlongOn (nonnegPriceSet N) (d j) f)
    (hbdd : BddAbove ((fun q : ℝ ↦ aggregateProfit d θ (fun i ↦ q * f i)) '' Ioi 0)) :
    optPersonalizedProfit d θ ≤ singleFactorBoundFactor pBar f * singleFactorProfit d θ f :=
  optPersonalizedProfit_le_singleFactorBoundFactor_mul hf hpBar_pos hmax
    (fun _ hq ↦ filteredDemand_le_factorDemand_on_nonneg
      (fun i ↦ (hf i).le) hθ hd (fun j i ↦ (hpBar_pos j i).le) hP1 hP2 hq)
    hbdd

end SubstituteConditions

/-! ### 2. Diagonal Rescaling, Differentiable Jacobian Remark, and Gale–Nikaido Repair -/

section JacobianAndRescaling

/-- Diagonally rescaled demand `d̃_i(p) = f_i * d_i(diag(f)⁻¹ p)` mapping a positive factor `f`
to the uniform vector `e = (fun _ ↦ 1)`. -/
noncomputable def diagScaledDemand {N : Type*} (f : N → ℝ) (d : N → (N → ℝ) → ℝ)
    (i : N) (p : N → ℝ) : ℝ :=
  f i * d i (fun k ↦ p k / f k)

/-- Definitional formula for `diagScaledDemand`. -/
theorem diagScaledDemand_def {N : Type*} (f : N → ℝ) (d : N → (N → ℝ) → ℝ)
    (i : N) (p : N → ℝ) :
    diagScaledDemand f d i p = f i * d i (fun k ↦ p k / f k) :=
  rfl

private lemma update_div_eq {N : Type*} [DecidableEq N] (f p : N → ℝ) (k : N) (t : ℝ) :
    (fun r ↦ Function.update p k t r / f r) =
      Function.update (fun r ↦ p r / f r) k (t / f k) := by
  ext r
  by_cases hr : r = k
  · subst hr
    simp
  · simp [Function.update_of_ne hr]

/-- Equivalence of `P1` (`IsWeakSubstitutes`) under positive diagonal rescaling
`diagScaledDemand`. -/
theorem isWeakSubstitutes_diagScaledDemand_iff {N : Type*} [DecidableEq N] {f : N → ℝ}
    (hf : ∀ i, 0 < f i) (d : N → (N → ℝ) → ℝ) :
    IsWeakSubstitutes (diagScaledDemand f d) ↔ IsWeakSubstitutes d := by
  simp only [isWeakSubstitutes_iff, diagScaledDemand_def, update_div_eq]
  constructor
  · intro h i k hki p t hpt
    have h' := h i k hki (fun r ↦ p r * f r) (t * f k)
      (mul_le_mul_of_nonneg_right hpt (hf k).le)
    have hfun : (fun r ↦ (p r * f r) / f r) = p :=
      funext fun r ↦ mul_div_cancel_right₀ (p r) (hf r).ne'
    rw [hfun, mul_div_cancel_right₀ t (hf k).ne'] at h'
    exact (mul_le_mul_iff_right₀ (hf i)).mp h'
  · intro h i k hki p t hpt
    exact mul_le_mul_of_nonneg_left
      (h i k hki (fun r ↦ p r / f r) (t / f k) (div_le_div_of_nonneg_right hpt (hf k).le))
      (hf i).le

/-- Equivalence of `P2` (`IsAggregateMonotoneAlong`) under positive diagonal rescaling
`diagScaledDemand`: `P2` along `f` for `d` holds iff `P2` along `e = (fun _ ↦ 1)` holds for
`diagScaledDemand f d`. -/
theorem isAggregateMonotoneAlong_one_diagScaledDemand_iff {N : Type*} [Fintype N] [DecidableEq N]
    {f : N → ℝ} (hf : ∀ i, 0 < f i) (d : N → (N → ℝ) → ℝ) :
    IsAggregateMonotoneAlong (diagScaledDemand f d) (fun _ ↦ 1) ↔
      IsAggregateMonotoneAlong d f := by
  simp only [isAggregateMonotoneAlong_iff, diagScaledDemand_def, update_div_eq, one_mul]
  constructor
  · intro h i p t hpt
    have h' := h i (fun r ↦ p r * f r) (t * f i) (mul_le_mul_of_nonneg_right hpt (hf i).le)
    have hfun : (fun r ↦ (p r * f r) / f r) = p :=
      funext fun r ↦ mul_div_cancel_right₀ (p r) (hf r).ne'
    rwa [hfun, mul_div_cancel_right₀ t (hf i).ne'] at h'
  · intro h i p t hpt
    exact h i (fun r ↦ p r / f r) (t / f i) (div_le_div_of_nonneg_right hpt (hf i).le)

/-- Counterexample refuting the remark in Section 2 (line 169): the linear demand
`d(p₀, p₁) = (2 - p₀ + p₁, 2 + p₀ - p₁)` satisfies `d ≥ 1 > 0` on `[0, 1]²`, `P1`, and `P2`
(for `f = e`), yet `∂d₀/∂p₁ = 1 > 0` (so `∇d(p)` does not have nonpositive off-diagonal entries),
`det(-∇d(p)) = 0` (so `-∇d(p)` is not a P-matrix or invertible), and `d(0, 0) = d(1, 1)` (so `d` is
not injective on `[0, 1]²`). -/
theorem exists_weakSubstitutes_aggregateMonotone_not_injective :
    let d : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun p i ↦ if i = 0 then 2 - p 0 + p 1 else 2 + p 0 - p 1
    (∀ p ∈ Set.Icc (0 : Fin 2 → ℝ) 1, ∀ i, 1 ≤ d p i) ∧
      IsWeakSubstitutes (fun i p ↦ d p i) ∧
      IsAggregateMonotoneAlong (fun i p ↦ d p i) (fun _ ↦ 1) ∧
      (∀ p, 0 < Complementarity.jacobianMatrix d p 0 1) ∧
      (∀ p, (-Complementarity.jacobianMatrix d p).det = 0) ∧
      (∀ p, ¬ (-Complementarity.jacobianMatrix d p).IsPMatrix) ∧
      (d 0 = d 1 ∧ (0 : Fin 2 → ℝ) ≠ 1) := by
  intro d
  have hpos : ∀ p ∈ Set.Icc (0 : Fin 2 → ℝ) 1, ∀ i, 1 ≤ d p i := by
    intro p hp i
    have hp00 : 0 ≤ p 0 := hp.1 0
    have hp01 : p 0 ≤ 1 := hp.2 0
    have hp10 : 0 ≤ p 1 := hp.1 1
    have hp11 : p 1 ≤ 1 := hp.2 1
    fin_cases i
    · change 1 ≤ (if (0 : Fin 2) = 0 then 2 - p 0 + p 1 else 2 + p 0 - p 1)
      simp only [↓reduceIte]
      linarith
    · change 1 ≤ (if (1 : Fin 2) = 0 then 2 - p 0 + p 1 else 2 + p 0 - p 1)
      simp only [Fin.reduceEq, ↓reduceIte]
      linarith
  have hP1 : IsWeakSubstitutes (fun i p ↦ d p i) := by
    rw [isWeakSubstitutes_iff]
    intro i k hki p t hpt
    fin_cases i <;> fin_cases k
    · exact absurd rfl hki
    · dsimp at hpt ⊢
      change 2 - p 0 + p 1 ≤ 2 - Function.update p 1 t 0 + Function.update p 1 t 1
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      linarith
    · dsimp at hpt ⊢
      change 2 + p 0 - p 1 ≤ 2 + Function.update p 0 t 0 - Function.update p 0 t 1
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      linarith
    · exact absurd rfl hki
  have hP2 : IsAggregateMonotoneAlong (fun i p ↦ d p i) (fun _ ↦ 1) := by
    rw [isAggregateMonotoneAlong_iff]
    intro i p t _
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i
    · change 1 * (2 - Function.update p 0 t 0 + Function.update p 0 t 1) +
        1 * (2 + Function.update p 0 t 0 - Function.update p 0 t 1) ≤
        1 * (2 - p 0 + p 1) + 1 * (2 + p 0 - p 1)
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      linarith
    · change 1 * (2 - Function.update p 1 t 0 + Function.update p 1 t 1) +
        1 * (2 + Function.update p 1 t 0 - Function.update p 1 t 1) ≤
        1 * (2 - p 0 + p 1) + 1 * (2 + p 0 - p 1)
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      linarith
  let L₀ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v i ↦ if i = 0 then -v 0 + v 1 else v 0 - v 1
      map_add' := fun u v ↦ funext fun i ↦ by fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ funext fun i ↦ by fin_cases i <;> simp <;> ring }
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := L₀.toContinuousLinearMap
  have hd_eq : d = fun p ↦ L p + fun _ ↦ 2 := funext fun p ↦ funext fun i ↦ by
    fin_cases i <;> simp [d, L, L₀] <;> ring
  have hfderiv : ∀ p, fderiv ℝ d p = L := fun p ↦ by
    rw [hd_eq]
    exact (L.hasFDerivAt.add_const (fun _ : Fin 2 ↦ (2 : ℝ))).fderiv
  have hjac : ∀ p : Fin 2 → ℝ, ∀ i j : Fin 2,
      Complementarity.jacobianMatrix d p i j =
        if i = 0 then (if j = 0 then -1 else 1) else (if j = 0 then 1 else -1) := by
    intro p i j
    rw [Complementarity.jacobianMatrix_apply, hfderiv p]
    fin_cases i <;> fin_cases j <;> simp [L, L₀]
  have hjac01 : ∀ p, 0 < Complementarity.jacobianMatrix d p 0 1 := fun p ↦ by
    rw [hjac p 0 1]
    norm_num
  have hdet0 : ∀ p, (-Complementarity.jacobianMatrix d p).det = 0 := fun p ↦ by
    rw [Matrix.det_fin_two]
    simp only [Matrix.neg_apply, hjac p]
    norm_num
  have hnotP : ∀ p, ¬ (-Complementarity.jacobianMatrix d p).IsPMatrix := fun p hP ↦ by
    have hpos_det := hP.det_pos
    rw [hdet0 p] at hpos_det
    exact lt_irrefl 0 hpos_det
  have hinj_fail : d 0 = d 1 ∧ (0 : Fin 2 → ℝ) ≠ 1 := by
    refine ⟨funext fun i ↦ ?_, fun h ↦ by simpa using congrFun h 0⟩
    fin_cases i <;> simp [d]
  exact ⟨hpos, hP1, hP2, hjac01, hdet0, hnotP, hinj_fail⟩

/-- Entrywise monotonicity for Z-matrices that are P-matrices: if `A` is a Z-matrix and a P-matrix
and `0 ≤ (A *ᵥ x) i` for all `i`, then `0 ≤ x i` for all `i`. -/
theorem mulVec_nonneg_of_isZMatrix_of_isPMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) (hP : A.IsPMatrix) {x : ι → ℝ}
    (hAx : ∀ i, 0 ≤ (A *ᵥ x) i) : ∀ i, 0 ≤ x i := by
  by_contra hneg
  push Not at hneg
  obtain ⟨i₀, hi₀⟩ := hneg
  let xPos : ι → ℝ := fun i ↦ max (x i) 0
  let xNeg : ι → ℝ := fun i ↦ max (-x i) 0
  have hx_eq : ∀ i, x i = xPos i - xNeg i := fun i ↦ by
    dsimp [xPos, xNeg]
    rcases le_total (x i) 0 with hxi | hxi
    · rw [max_eq_right hxi, max_eq_left (neg_nonneg.mpr hxi), zero_sub, neg_neg]
    · rw [max_eq_left hxi, max_eq_right (neg_nonpos.mpr hxi), sub_zero]
  have hxNeg_ne : xNeg ≠ 0 := by
    intro h0
    have hi₀' : xNeg i₀ = 0 := congrFun h0 i₀
    dsimp [xNeg] at hi₀'
    linarith [le_max_left (-x i₀) 0]
  obtain ⟨i, hi⟩ := hP.exists_mul_mulVec_pos hxNeg_ne
  have hxNeg_pos : 0 < xNeg i := by
    have hnonneg : 0 ≤ xNeg i := le_max_right (-x i) 0
    rcases eq_or_lt_of_le hnonneg with h0 | hpos
    · rw [← h0, zero_mul] at hi
      exact absurd hi (lt_irrefl 0)
    · exact hpos
  have hxPos_zero : xPos i = 0 := by
    dsimp [xPos, xNeg] at hxNeg_pos ⊢
    rcases le_total (x i) 0 with hxi | hxi
    · exact max_eq_right hxi
    · rw [max_eq_right (neg_nonpos.mpr hxi)] at hxNeg_pos
      exact absurd hxNeg_pos (lt_irrefl 0)
  have hAxPos_nonpos : (A *ᵥ xPos) i ≤ 0 := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_nonpos fun k _ ↦ ?_
    by_cases hki : k = i
    · subst hki
      rw [hxPos_zero, mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (Matrix.isZMatrix_iff.mp hZ (Ne.symm hki))
        (le_max_right (x k) 0)
  have hAx_split : (A *ᵥ x) i = (A *ᵥ xPos) i - (A *ᵥ xNeg) i := by
    have hx_fun : x = xPos - xNeg := funext hx_eq
    rw [hx_fun, Matrix.mulVec_sub]
    rfl
  have hAxNeg_nonpos : (A *ᵥ xNeg) i ≤ 0 := by
    linarith [hAx i]
  have hprod_nonpos : xNeg i * (A *ᵥ xNeg) i ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hxNeg_pos.le hAxNeg_nonpos
  linarith

/-- Every nonsingular M-matrix `A` has an entrywise nonnegative inverse (`0 ≤ A⁻¹ i j`). -/
theorem inv_nonneg_of_isNonsingularMMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) (i j : ι) : 0 ≤ A⁻¹ i j := by
  have hmul : (A *ᵥ (A⁻¹ *ᵥ Pi.single j (1 : ℝ))) = Pi.single j (1 : ℝ) := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A (IsUnit.map Matrix.detMonoidHom hA.isUnit), Matrix.one_mulVec]
  have hnonneg : ∀ r, 0 ≤ (A⁻¹ *ᵥ Pi.single j (1 : ℝ)) r := by
    refine mulVec_nonneg_of_isZMatrix_of_isPMatrix hA.isZMatrix hA.isPMatrix fun r ↦ ?_
    rw [hmul]
    by_cases hrj : r = j
    · subst hrj
      simp
    · simp [hrj]
  have hcol : (A⁻¹ *ᵥ Pi.single j (1 : ℝ)) i = A⁻¹ i j := by
    rw [Matrix.mulVec, dotProduct]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  exact hcol ▸ hnonneg i

/-- **Repaired Differentiable Jacobian Theorem (Nonsingular M-Matrix)**: if `d` is differentiable
at `z` with `∂d_i/∂p_k ≥ 0` (`k ≠ i`) and strict `f`-weighted row/column negativity
`∑ i, f i * ∂d_i/∂p_k < 0` for positive weights `f > 0`, then `-Complementarity.jacobianMatrix d z`
is a nonsingular M-matrix. -/
theorem neg_jacobian_isNonsingularMMatrix_of_strictAggregateMonotone {n : ℕ}
    {d : (Fin n → ℝ) → (Fin n → ℝ)} {f z : Fin n → ℝ} (hf : ∀ i, 0 < f i)
    (hP1 : ∀ i k, k ≠ i → 0 ≤ Complementarity.jacobianMatrix d z i k)
    (hP2_strict : ∀ k, ∑ i : Fin n, f i * Complementarity.jacobianMatrix d z i k < 0) :
    (-Complementarity.jacobianMatrix d z).IsNonsingularMMatrix := by
  let J := Complementarity.jacobianMatrix d z
  let A : Matrix (Fin n) (Fin n) ℝ := -J
  have hZ : A.IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro i k hik
    simp only [A, Matrix.neg_apply, neg_nonpos]
    exact hP1 i k hik.symm
  let B : Matrix (Fin n) (Fin n) ℝ := Aᵀ * Matrix.diagonal f
  have hB_entry : ∀ k i, B k i = -(f i * J i k) := by
    intro k i
    dsimp [B]
    rw [Matrix.mul_apply, Finset.sum_eq_single i
      (fun j _ hj ↦ by simp [hj]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp [A]
    ring
  have hB_diag_pos : ∀ k, 0 < B k k := by
    intro k
    have hle_sum : 0 ≤ ∑ i ∈ Finset.univ.erase k, f i * J i k :=
      Finset.sum_nonneg fun i hi ↦
        mul_nonneg (hf i).le (hP1 i k (Finset.ne_of_mem_erase hi).symm)
    have hsplit : (∑ i : Fin n, f i * J i k) =
        f k * J k k + ∑ i ∈ Finset.univ.erase k, f i * J i k :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ f i * J i k) (Finset.mem_univ k)).symm
    rw [hB_entry k k]
    linarith [hP2_strict k]
  have hB_dom : B.IsStrictlyRowDiagDominant := by
    intro k
    rw [Matrix.offDiagRowSum_def, Real.norm_of_nonneg (hB_diag_pos k).le]
    have hsum_abs : (∑ i ∈ Finset.univ.erase k, ‖B k i‖) =
        ∑ i ∈ Finset.univ.erase k, f i * J i k := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≠ k := Finset.ne_of_mem_erase hi
      rw [hB_entry k i, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (mul_nonneg (hf i).le (hP1 i k hik.symm))]
    have hsplit : (∑ i : Fin n, f i * J i k) =
        f k * J k k + ∑ i ∈ Finset.univ.erase k, f i * J i k :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ f i * J i k) (Finset.mem_univ k)).symm
    rw [hsum_abs, hB_entry k k]
    linarith [hP2_strict k]
  have hB_P : B.IsPMatrix :=
    Matrix.isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hB_dom hB_diag_pos
  have hAT_P : Aᵀ.IsPMatrix := by
    have hinv_diag : B * Matrix.diagonal (fun i ↦ (f i)⁻¹) = Aᵀ := by
      ext i j
      simp [B, (hf j).ne']
    rw [← hinv_diag]
    exact hB_P.mul_diagonal fun i ↦ inv_pos.mpr (hf i)
  exact Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hZ, hAT_P.transpose⟩

/-- Under `P1` and strict `P2`, the inverse Jacobian `(∇d(z))⁻¹` has all entries `≤ 0`. -/
theorem inv_jacobian_nonpos_of_strictAggregateMonotone {n : ℕ}
    {d : (Fin n → ℝ) → (Fin n → ℝ)} {f z : Fin n → ℝ} (hf : ∀ i, 0 < f i)
    (hP1 : ∀ i k, k ≠ i → 0 ≤ Complementarity.jacobianMatrix d z i k)
    (hP2_strict : ∀ k, ∑ i : Fin n, f i * Complementarity.jacobianMatrix d z i k < 0)
    (i j : Fin n) :
    (Complementarity.jacobianMatrix d z)⁻¹ i j ≤ 0 := by
  let J := Complementarity.jacobianMatrix d z
  have hM := neg_jacobian_isNonsingularMMatrix_of_strictAggregateMonotone hf hP1 hP2_strict
  have hinv_neg : (-J)⁻¹ = -J⁻¹ := by
    have hJ_unit : IsUnit J.det := by
      have hdet_eq : (-J).det = (-1 : ℝ) ^ n * J.det := by
        simpa using (Matrix.det_neg J)
      have hunit_neg : IsUnit (-J).det := IsUnit.map Matrix.detMonoidHom hM.isUnit
      have hdet_ne : J.det ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hdet_eq
        exact hunit_neg.ne_zero hdet_eq
      exact Ne.isUnit hdet_ne
    refine Matrix.inv_eq_right_inv ?_
    rw [neg_mul_neg, Matrix.mul_nonsing_inv J hJ_unit]
  have hinv := inv_nonneg_of_isNonsingularMMatrix hM i j
  change 0 ≤ (-J)⁻¹ i j at hinv
  rw [hinv_neg, Matrix.neg_apply, Left.nonneg_neg_iff] at hinv
  exact hinv

/-- **Repaired Global Injectivity Theorem (Gale–Nikaido)**: if `d : (Fin n → ℝ) → (Fin n → ℝ)`
is differentiable on a closed coordinate box `Set.Icc a b` and satisfies `P1` (`∂d_i/∂p_k ≥ 0`,
`k ≠ i`) and strict `P2` (`∑ i, f i * ∂d_i/∂p_k < 0`) everywhere on `Set.Icc a b` for some
positive vector `f > 0`, then `d` is injective on `Set.Icc a b`. -/
theorem injectiveOn_Icc_of_strictAggregateMonotone {n : ℕ} {a b : Fin n → ℝ}
    {d : (Fin n → ℝ) → (Fin n → ℝ)} {f : Fin n → ℝ} (hf : ∀ i, 0 < f i)
    (hdiff : ∀ z ∈ Set.Icc a b, DifferentiableAt ℝ d z)
    (hP1 : ∀ z ∈ Set.Icc a b, ∀ i k, k ≠ i → 0 ≤ Complementarity.jacobianMatrix d z i k)
    (hP2_strict : ∀ z ∈ Set.Icc a b, ∀ k,
      ∑ i : Fin n, f i * Complementarity.jacobianMatrix d z i k < 0) :
    Set.InjOn d (Set.Icc a b) := by
  intro x hx y hy hxy
  by_contra hne
  have hneg_P : ∀ z ∈ Set.Icc a b,
      DifferentiableAt ℝ (fun w ↦ -d w) z ∧
        (Complementarity.jacobianMatrix (fun w ↦ -d w) z).IsPMatrix := by
    intro z hz
    refine ⟨(hdiff z hz).neg, ?_⟩
    have hJ_neg : Complementarity.jacobianMatrix (fun w ↦ -d w) z =
        -Complementarity.jacobianMatrix d z := by
      ext i k
      rw [Complementarity.jacobianMatrix_apply, Matrix.neg_apply,
        Complementarity.jacobianMatrix_apply]
      have hfneg : fderiv ℝ (fun w ↦ -d w) z = -(fderiv ℝ d z) := by
        simpa only [Pi.neg_def] using (hdiff z hz).hasFDerivAt.neg.fderiv
      rw [hfneg]
      simp
    rw [hJ_neg]
    exact (neg_jacobian_isNonsingularMMatrix_of_strictAggregateMonotone
      hf (hP1 z hz) (hP2_strict z hz)).isPMatrix
  obtain ⟨i, hi⟩ := Complementarity.exists_mul_sub_pos_of_isPMatrix_jacobian hneg_P hx hy hne
  have hd_eq : d y i = d x i := congrFun hxy.symm i
  simp [hd_eq] at hi

end JacobianAndRescaling

/-! ### 3. Economic Factor, Robust Factor, and Theorem 2 -/

section EconomicAndRobustFactors

section EconomicFactor

variable {N M : Type*} [Fintype N] [Fintype M]

/-- Economically motivated single factor `f_i = ∑ j, (θ_j R^*_j / R̄) * pBar j i` (line 177). -/
noncomputable def economicFactor (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ) (pBar : M → N → ℝ)
    (i : N) : ℝ :=
  ∑ j : M, (θ j * optPersonalizedSegmentProfit d j / optPersonalizedProfit d θ) * pBar j i

/-- Definitional formula for `economicFactor`. -/
theorem economicFactor_def (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ) (pBar : M → N → ℝ) (i : N) :
    economicFactor d θ pBar i =
      ∑ j : M, (θ j * optPersonalizedSegmentProfit d j / optPersonalizedProfit d θ) * pBar j i :=
  rfl

/-- Positivity of `economicFactor` when weights `θ`, optimal segment profits `R^*_j`, and prices
`pBar j i` are positive. -/
theorem economicFactor_pos [Nonempty M] {d : M → N → (N → ℝ) → ℝ} {θ : M → ℝ}
    {pBar : M → N → ℝ} (hθ : ∀ j, 0 < θ j)
    (hR : ∀ j, 0 < optPersonalizedSegmentProfit d j)
    (hpBar : ∀ j i, 0 < pBar j i) (i : N) :
    0 < economicFactor d θ pBar i := by
  have hRbar_pos : 0 < optPersonalizedProfit d θ := by
    rw [optPersonalizedProfit_def]
    exact Finset.sum_pos (fun j _ ↦ mul_pos (hθ j) (hR j)) Finset.univ_nonempty
  rw [economicFactor_def]
  exact Finset.sum_pos
    (fun j _ ↦ mul_pos (div_pos (mul_pos (hθ j) (hR j)) hRbar_pos) (hpBar j i))
    Finset.univ_nonempty

/-- The revenue-share weights `α_j = θ_j R^*_j / R̄` in `economicFactor` sum to `1` whenever
`optPersonalizedProfit d θ ≠ 0`. -/
theorem sum_economicWeight_eq_one {d : M → N → (N → ℝ) → ℝ} {θ : M → ℝ}
    (hRbar : optPersonalizedProfit d θ ≠ 0) :
    ∑ j : M, θ j * optPersonalizedSegmentProfit d j / optPersonalizedProfit d θ = 1 := by
  rw [← Finset.sum_div, ← optPersonalizedProfit_def, div_self hRbar]

end EconomicFactor

section ProductPriceExtrema

variable {N M : Type*} [Fintype M] [Nonempty M]

/-- Product-wise maximum personalized optimal price `p^H_i = max_{j ∈ M} pBar j i`. -/
noncomputable def productMaxPrice (pBar : M → N → ℝ) (i : N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ pBar j i

/-- Product-wise minimum personalized optimal price `p^L_i = min_{j ∈ M} pBar j i`. -/
noncomputable def productMinPrice (pBar : M → N → ℝ) (i : N) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j ↦ pBar j i

/-- `productMinPrice pBar i ≤ pBar j i` for every `j`. -/
theorem productMinPrice_le (pBar : M → N → ℝ) (j : M) (i : N) :
    productMinPrice pBar i ≤ pBar j i :=
  Finset.inf'_le (fun m ↦ pBar m i) (Finset.mem_univ j)

/-- `pBar j i ≤ productMaxPrice pBar i` for every `j`. -/
theorem le_productMaxPrice (pBar : M → N → ℝ) (j : M) (i : N) :
    pBar j i ≤ productMaxPrice pBar i :=
  Finset.le_sup' (fun m ↦ pBar m i) (Finset.mem_univ j)

/-- `economicFactor d θ pBar i` lies in `[productMinPrice pBar i, productMaxPrice pBar i]` when
`θ ≥ 0` and segment optimal profits are positive. -/
theorem economicFactor_mem_Icc_productMinMax [Fintype N] {d : M → N → (N → ℝ) → ℝ}
    {θ : M → ℝ} {pBar : M → N → ℝ} (hθ : ∀ j, 0 < θ j)
    (hR : ∀ j, 0 < optPersonalizedSegmentProfit d j) (i : N) :
    productMinPrice pBar i ≤ economicFactor d θ pBar i ∧
      economicFactor d θ pBar i ≤ productMaxPrice pBar i := by
  have hRbar_pos : 0 < optPersonalizedProfit d θ := by
    rw [optPersonalizedProfit_def]
    exact Finset.sum_pos (fun j _ ↦ mul_pos (hθ j) (hR j)) Finset.univ_nonempty
  have hw_nn : ∀ j : M,
      0 ≤ θ j * optPersonalizedSegmentProfit d j / optPersonalizedProfit d θ := fun j ↦
    div_nonneg (mul_nonneg (hθ j).le (hR j).le) hRbar_pos.le
  have hw_sum :
      ∑ j : M, θ j * optPersonalizedSegmentProfit d j / optPersonalizedProfit d θ = 1 :=
    sum_economicWeight_eq_one hRbar_pos.ne'
  constructor
  · calc productMinPrice pBar i
        = (∑ j : M, θ j * optPersonalizedSegmentProfit d j / optPersonalizedProfit d θ) *
            productMinPrice pBar i := by rw [hw_sum, one_mul]
      _ = ∑ j : M, (θ j * optPersonalizedSegmentProfit d j / optPersonalizedProfit d θ) *
            productMinPrice pBar i := Finset.sum_mul _ _ _
      _ ≤ economicFactor d θ pBar i := by
          rw [economicFactor_def]
          exact Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (productMinPrice_le pBar j i) (hw_nn j)
  · calc economicFactor d θ pBar i
        ≤ ∑ j : M, (θ j * optPersonalizedSegmentProfit d j / optPersonalizedProfit d θ) *
            productMaxPrice pBar i := by
          rw [economicFactor_def]
          exact Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (le_productMaxPrice pBar j i) (hw_nn j)
      _ = (∑ j : M, θ j * optPersonalizedSegmentProfit d j / optPersonalizedProfit d θ) *
            productMaxPrice pBar i := (Finset.sum_mul _ _ _).symm
      _ = productMaxPrice pBar i := by rw [hw_sum, one_mul]

/-- Existence of a customer segment attaining `productMinPrice pBar i`. -/
theorem exists_eq_productMinPrice (pBar : M → N → ℝ) (i : N) :
    ∃ j : M, pBar j i = productMinPrice pBar i := by
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ (fun m ↦ pBar m i) Finset.univ_nonempty
  exact ⟨j, le_antisymm (Finset.le_inf' Finset.univ_nonempty _ hj) (productMinPrice_le pBar j i)⟩

/-- Existence of a customer segment attaining `productMaxPrice pBar i`. -/
theorem exists_eq_productMaxPrice (pBar : M → N → ℝ) (i : N) :
    ∃ j : M, pBar j i = productMaxPrice pBar i := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun m ↦ pBar m i) Finset.univ_nonempty
  exact ⟨j, le_antisymm (le_productMaxPrice pBar j i) (Finset.sup'_le Finset.univ_nonempty _ hj)⟩

/-- Positivity of `productMinPrice pBar i` when `pBar > 0`. -/
theorem productMinPrice_pos {pBar : M → N → ℝ} (hpBar : ∀ j i, 0 < pBar j i) (i : N) :
    0 < productMinPrice pBar i :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hpBar j i

/-- `productMinPrice pBar i ≤ productMaxPrice pBar i`. -/
theorem productMinPrice_le_productMaxPrice (pBar : M → N → ℝ) (i : N) :
    productMinPrice pBar i ≤ productMaxPrice pBar i := by
  obtain ⟨j₀⟩ := ‹Nonempty M›
  exact (productMinPrice_le pBar j₀ i).trans (le_productMaxPrice pBar j₀ i)

/-- Positivity of `productMaxPrice pBar i` when `pBar > 0`. -/
theorem productMaxPrice_pos {pBar : M → N → ℝ} (hpBar : ∀ j i, 0 < pBar j i) (i : N) :
    0 < productMaxPrice pBar i :=
  (productMinPrice_pos hpBar i).trans_le (productMinPrice_le_productMaxPrice pBar i)

/-- Robust single factor `f^*_i = √(p^L_i * p^H_i)` (line 177). -/
noncomputable def robustFactor (pBar : M → N → ℝ) (i : N) : ℝ :=
  Real.sqrt (productMinPrice pBar i * productMaxPrice pBar i)

/-- Definitional formula for `robustFactor`. -/
theorem robustFactor_def (pBar : M → N → ℝ) (i : N) :
    robustFactor pBar i = Real.sqrt (productMinPrice pBar i * productMaxPrice pBar i) :=
  rfl

/-- Positivity of `robustFactor pBar i` when `pBar > 0`. -/
theorem robustFactor_pos {pBar : M → N → ℝ} (hpBar : ∀ j i, 0 < pBar j i) (i : N) :
    0 < robustFactor pBar i :=
  Real.sqrt_pos.mpr (mul_pos (productMinPrice_pos hpBar i) (productMaxPrice_pos hpBar i))

/-- Product-level spread `ρ_i = p^H_i / p^L_i`. -/
noncomputable def productPriceSpread (pBar : M → N → ℝ) (i : N) : ℝ :=
  productMaxPrice pBar i / productMinPrice pBar i

end ProductPriceExtrema

section RobustSpreadTheorem

variable {N M : Type*} [Fintype N] [Nonempty N] [Fintype M] [Nonempty M]

/-- Minimum achievable spread `ρ^* = max_{i ∈ N} p^H_i / p^L_i` over all positive factors `f`. -/
noncomputable def robustPriceSpread (pBar : M → N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (productPriceSpread pBar)

/-- Definitional formula for `robustPriceSpread`. -/
theorem robustPriceSpread_def (pBar : M → N → ℝ) :
    robustPriceSpread pBar =
      Finset.univ.sup' Finset.univ_nonempty
        fun i ↦ productMaxPrice pBar i / productMinPrice pBar i :=
  rfl

/-- `1 ≤ robustPriceSpread pBar` when `pBar > 0`. -/
theorem one_le_robustPriceSpread {pBar : M → N → ℝ} (hpBar : ∀ j i, 0 < pBar j i) :
    1 ≤ robustPriceSpread pBar := by
  obtain ⟨i₀⟩ := ‹Nonempty N›
  have h1 : 1 ≤ productPriceSpread pBar i₀ :=
    (one_le_div (productMinPrice_pos hpBar i₀)).mpr (productMinPrice_le_productMaxPrice pBar i₀)
  exact h1.trans (Finset.le_sup' (productPriceSpread pBar) (Finset.mem_univ i₀))

/-- **Theorem 2 (``, Part 1 — Lower Bound)**: for every positive factor `f`,
`robustPriceSpread pBar ≤ priceRatioSpread pBar f`. -/
theorem robustPriceSpread_le_priceRatioSpread {pBar : M → N → ℝ} {f : N → ℝ}
    (hpBar : ∀ j i, 0 < pBar j i) (hf : ∀ i, 0 < f i) :
    robustPriceSpread pBar ≤ priceRatioSpread pBar f := by
  rw [robustPriceSpread_def, priceRatioSpread_def]
  have hqmin_pos : 0 < minPriceRatio pBar f := minPriceRatio_pos hpBar hf
  refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
  obtain ⟨jH, hjH⟩ := exists_eq_productMaxPrice pBar k
  obtain ⟨jL, hjL⟩ := exists_eq_productMinPrice pBar k
  have hkL_pos : 0 < productMinPrice pBar k := productMinPrice_pos hpBar k
  have h1 : productMaxPrice pBar k / f k ≤ maxPriceRatio pBar f := by
    rw [← hjH]
    exact le_maxPriceRatio pBar f jH k
  have h2 : minPriceRatio pBar f ≤ productMinPrice pBar k / f k := by
    rw [← hjL]
    exact minPriceRatio_le pBar f jL k
  have h2_pos : 0 < productMinPrice pBar k / f k := div_pos hkL_pos (hf k)
  have hmax_nn : 0 ≤ maxPriceRatio pBar f :=
    (div_nonneg (productMaxPrice_pos hpBar k).le (hf k).le).trans h1
  have hdiv : (productMaxPrice pBar k / f k) / (productMinPrice pBar k / f k) ≤
      maxPriceRatio pBar f / minPriceRatio pBar f :=
    (div_le_div_of_nonneg_right h1 h2_pos.le).trans
      (div_le_div_of_nonneg_left hmax_nn hqmin_pos h2)
  have hcancel : (productMaxPrice pBar k / f k) / (productMinPrice pBar k / f k) =
      productMaxPrice pBar k / productMinPrice pBar k :=
    div_div_div_cancel_right₀ (hf k).ne' _ _
  exact hcancel ▸ hdiv

/-- **Theorem 2 (``, Part 2 — Attainment by `robustFactor`)**: the minimax spread
`robustPriceSpread pBar` is attained by `robustFactor pBar`. -/
theorem priceRatioSpread_robustFactor_eq {pBar : M → N → ℝ} (hpBar : ∀ j i, 0 < pBar j i) :
    priceRatioSpread pBar (robustFactor pBar) = robustPriceSpread pBar := by
  have hf_pos : ∀ i, 0 < robustFactor pBar i := robustFactor_pos hpBar
  refine le_antisymm ?_ (robustPriceSpread_le_priceRatioSpread hpBar hf_pos)
  set ρStar := robustPriceSpread pBar
  have hρStar_pos : 0 < ρStar := lt_of_lt_of_le zero_lt_one (one_le_robustPriceSpread hpBar)
  have hsqrt_pos : 0 < Real.sqrt ρStar := Real.sqrt_pos.mpr hρStar_pos
  have hbound : ∀ j i,
      (Real.sqrt ρStar)⁻¹ ≤ pBar j i / robustFactor pBar i ∧
        pBar j i / robustFactor pBar i ≤ Real.sqrt ρStar := by
    intro j i
    have hL_pos : 0 < productMinPrice pBar i := productMinPrice_pos hpBar i
    have hH_pos : 0 < productMaxPrice pBar i := productMaxPrice_pos hpBar i
    have hρi : productMaxPrice pBar i / productMinPrice pBar i ≤ ρStar :=
      Finset.le_sup' (productPriceSpread pBar) (Finset.mem_univ i)
    have hH_le : productMaxPrice pBar i ≤ ρStar * productMinPrice pBar i :=
      (div_le_iff₀ hL_pos).mp hρi
    have hf_eq :
        robustFactor pBar i = Real.sqrt (productMinPrice pBar i * productMaxPrice pBar i) := rfl
    constructor
    · rw [inv_eq_one_div, div_le_div_iff₀ hsqrt_pos (hf_pos i), one_mul]
      calc robustFactor pBar i
          = Real.sqrt (productMinPrice pBar i * productMaxPrice pBar i) := hf_eq
        _ ≤ Real.sqrt (productMinPrice pBar i * (ρStar * productMinPrice pBar i)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hH_le hL_pos.le)
        _ = Real.sqrt (ρStar * (productMinPrice pBar i * productMinPrice pBar i)) := by ring_nf
        _ = Real.sqrt ρStar * Real.sqrt (productMinPrice pBar i * productMinPrice pBar i) :=
            Real.sqrt_mul hρStar_pos.le _
        _ = Real.sqrt ρStar * productMinPrice pBar i := by
            rw [Real.sqrt_mul_self hL_pos.le]
        _ ≤ Real.sqrt ρStar * pBar j i :=
            mul_le_mul_of_nonneg_left (productMinPrice_le pBar j i) hsqrt_pos.le
        _ = pBar j i * Real.sqrt ρStar := mul_comm _ _
    · rw [div_le_iff₀ (hf_pos i)]
      have hL_ge : productMaxPrice pBar i / ρStar ≤ productMinPrice pBar i :=
        (div_le_iff₀' hρStar_pos).mpr hH_le
      calc pBar j i
          ≤ productMaxPrice pBar i := le_productMaxPrice pBar j i
        _ = Real.sqrt ρStar *
              Real.sqrt ((productMaxPrice pBar i / ρStar) * productMaxPrice pBar i) := by
            have hcalc : (productMaxPrice pBar i / ρStar) * productMaxPrice pBar i =
                (productMaxPrice pBar i * productMaxPrice pBar i) / ρStar := by ring
            rw [hcalc, Real.sqrt_div (mul_self_nonneg _), Real.sqrt_mul_self hH_pos.le,
              mul_div_cancel₀ _ hsqrt_pos.ne']
        _ ≤ Real.sqrt ρStar *
              Real.sqrt (productMinPrice pBar i * productMaxPrice pBar i) :=
            mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hL_ge hH_pos.le))
              hsqrt_pos.le
        _ = Real.sqrt ρStar * robustFactor pBar i := rfl
  have hqmin_ge : (Real.sqrt ρStar)⁻¹ ≤ minPriceRatio pBar (robustFactor pBar) :=
    (Finset.le_inf'_iff _ _).mpr fun ji _ ↦ (hbound ji.1 ji.2).1
  have hqmax_le : maxPriceRatio pBar (robustFactor pBar) ≤ Real.sqrt ρStar :=
    Finset.sup'_le _ _ fun ji _ ↦ (hbound ji.1 ji.2).2
  have hqmin_pos : 0 < minPriceRatio pBar (robustFactor pBar) :=
    minPriceRatio_pos hpBar hf_pos
  rw [priceRatioSpread_def]
  calc maxPriceRatio pBar (robustFactor pBar) / minPriceRatio pBar (robustFactor pBar)
      ≤ Real.sqrt ρStar / minPriceRatio pBar (robustFactor pBar) :=
        div_le_div_of_nonneg_right hqmax_le hqmin_pos.le
    _ ≤ Real.sqrt ρStar / (Real.sqrt ρStar)⁻¹ :=
        div_le_div_of_nonneg_left hsqrt_pos.le (inv_pos.mpr hsqrt_pos) hqmin_ge
    _ = Real.sqrt ρStar * Real.sqrt ρStar := div_inv_eq_mul _ _
    _ = ρStar := Real.mul_self_sqrt hρStar_pos.le

/-- **Theorem 2 (``, Part 3 — Optimal Single-Factor Bound)**: for every positive
factor `f`, `singleFactorBoundFactor pBar (robustFactor pBar) ≤ singleFactorBoundFactor pBar f`. -/
theorem singleFactorBoundFactor_robustFactor_le {pBar : M → N → ℝ} {f : N → ℝ}
    (hpBar : ∀ j i, 0 < pBar j i) (hf : ∀ i, 0 < f i) :
    singleFactorBoundFactor pBar (robustFactor pBar) ≤ singleFactorBoundFactor pBar f := by
  simp only [singleFactorBoundFactor_def, priceRatioSpread_robustFactor_eq hpBar]
  exact add_le_add_right
    (Real.log_le_log (lt_of_lt_of_le zero_lt_one (one_le_robustPriceSpread hpBar))
      (robustPriceSpread_le_priceRatioSpread hpBar hf)) 1

/-- Combined Theorem 1 + Theorem 2 minimax performance guarantee using `robustFactor pBar`:
`R̄ ≤ (1 + Real.log ρ*) * R^{f*}`. -/
theorem optPersonalizedProfit_le_robustBound_mul {d : M → N → (N → ℝ) → ℝ}
    {θ : M → ℝ} {pBar : M → N → ℝ} (hpBar_pos : ∀ j i, 0 < pBar j i)
    (hmax : ∀ j, IsMaxOn (segmentProfit d j) (nonnegPriceSet N) (pBar j))
    (hA1 : ∀ q, 0 ≤ q →
      filteredDemand d pBar θ (robustFactor pBar) q ≤
        factorDemand d θ (robustFactor pBar) q)
    (hbdd : BddAbove
      ((fun q : ℝ ↦ aggregateProfit d θ (fun i ↦ q * robustFactor pBar i)) '' Ioi 0)) :
    optPersonalizedProfit d θ ≤
      (1 + Real.log (robustPriceSpread pBar)) * singleFactorProfit d θ (robustFactor pBar) := by
  have h := optPersonalizedProfit_le_singleFactorBoundFactor_mul
    (robustFactor_pos hpBar_pos) hpBar_pos hmax hA1 hbdd
  rwa [singleFactorBoundFactor_def, priceRatioSpread_robustFactor_eq hpBar_pos] at h

end RobustSpreadTheorem

end EconomicAndRobustFactors

end Papers.arxiv_2102_03038
