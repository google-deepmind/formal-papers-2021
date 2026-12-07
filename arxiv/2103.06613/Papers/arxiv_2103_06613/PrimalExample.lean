module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Löhne, Fangyuan Zhao, Lizhen Shao,
   "On the approximation error for approximating convex bodies using multiobjective
   optimization", arXiv:2103.06613, https://arxiv.org/abs/2103.06613, DOI:
   https://doi.org/10.23952/asvao.3.2021.3.08. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06613.PrimalAlgorithm

import Mathlib.Analysis.Convex.Combination

/-!
# Tightness Example for the Primal Convex Projection Error Bound

Formalization of Example `` (and Figure ``) in Section 3
(``) of Löhne–Zhao–Shao (`arXiv:2103.06613v2`), showing that the convex-projection
Hausdorff error bound `d_H(Y_outer, Y) ≤ ε √(q^2 + q - 1)` of Theorem `prop_primaldis` is tight in
every dimension `2 ≤ q`:

- Simplex feasible region `Y = cppFeasible (primalExConstraints q hq) ⊆ ℝ^q` with top vertex
  `u = primalExTopVertex q hq`, proved to be a full-dimensional convex body with explicit simplex
  V-representation `convexHull ℝ (insert 0 (insert u {e^i | i ≠ lastIdx hq}))`.
- Associated upper image V-representation `mocpUpperImage 1 (primalExConstraints q hq)`.
- Execution of the simplified primal Benson-type algorithm (`IsPrimalBensonResult`) with tolerance
  `ε = 1 / (q + 2)`: initialization at `P₀ = upperImage {-e^{q+1}}`, a single cutting-plane step
  `(P₀, ∅) → (P₁, ∅)` at `v = -e^{q+1}` with value `z = 1 / (q + 1) > ε`, and acceptance of every
  vertex of `P₁ = primalExOuter q`.
- Projection `Y_outer = dropLast q '' (P₁ ∩ zeroSumHyperplane q)` onto the standard unit simplex
  `convexHull ℝ (insert 0 (Set.range (fun i : Fin q ↦ EuclideanSpace.single i 1)))` and exact
  Hausdorff distance `d_H(Y_outer, Y) = ‖e^q - u‖ = (1 / (q + 2)) √(q^2 + q - 1)`.

## Main declarations

- `Papers.arxiv_2103_06613.lastIdx`
- `Papers.arxiv_2103_06613.primalExConstraints`,
  `Papers.arxiv_2103_06613.isExtendedConvex_primalExConstraints`,
  `Papers.arxiv_2103_06613.cppFeasible_primalExConstraints`,
  `Papers.arxiv_2103_06613.cppImage_one_primalExConstraints`,
  `Papers.arxiv_2103_06613.isConvexBody_primalExConstraints`
- `Papers.arxiv_2103_06613.primalExTopVertex`,
  `Papers.arxiv_2103_06613.cppFeasible_primalExConstraints_eq_convexHull`,
  `Papers.arxiv_2103_06613.mocpUpperImage_primalExConstraints_eq`
- `Papers.arxiv_2103_06613.primalExOuter`,
  `Papers.arxiv_2103_06613.extremePoints_primalExOuter`,
  `Papers.arxiv_2103_06613.isPrimalBensonResult_primalEx`,
  `Papers.arxiv_2103_06613.dropLast_primalExOuter_inter_zeroSumHyperplane`
- `Papers.arxiv_2103_06613.dist_single_lastIdx_primalExTopVertex`,
  `Papers.arxiv_2103_06613.hausdorffDist_primalEx`,
  `Papers.arxiv_2103_06613.ex_p`

## Source correspondence

- `main.tex` §3 (`L391-507`): `` and Figure
  ``.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_06613

open Set
open scoped BigOperators Pointwise RealInnerProductSpace

/-! ### Coordinate helpers, convex-hull combinations, and scalarization optimality -/

section Helpers

/-- The last coordinate index `q - 1` in `Fin q` (representing `x_q` in 1-based indexing) for
`2 ≤ q`. -/
def lastIdx {q : ℕ} (hq : 2 ≤ q) : Fin q :=
  ⟨q - 1, by omega⟩

/-- Definitional equality for `lastIdx`. -/
theorem lastIdx_def {q : ℕ} (hq : 2 ≤ q) :
    lastIdx hq = ⟨q - 1, by omega⟩ := by rfl

@[simp]
theorem val_lastIdx {q : ℕ} (hq : 2 ≤ q) :
    (lastIdx hq).val = q - 1 := by rfl

private lemma add_sum_erase_lastIdx {q : ℕ} (hq : 2 ≤ q) (f : Fin q → ℝ) :
    f (lastIdx hq) + ∑ i ∈ Finset.univ.erase (lastIdx hq), f i = ∑ i : Fin q, f i :=
  Finset.add_sum_erase Finset.univ f (Finset.mem_univ (lastIdx hq))

private lemma sum_erase_lastIdx_const {q : ℕ} (hq : 2 ≤ q) (c : ℝ) :
    ∑ _ ∈ Finset.univ.erase (lastIdx hq), c = ((q : ℝ) - 1) * c := by
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (lastIdx hq)), Finset.card_fin,
    nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]

private lemma sum_apply_fin {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

private lemma toEuclideanLin_one_apply {q : ℕ} (x : EuclideanSpace ℝ (Fin q)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin q) (Fin q) ℝ) x = x := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin]

private lemma mocpLift_one_apply {q : ℕ} (x : EuclideanSpace ℝ (Fin q)) :
    mocpLift (1 : Matrix (Fin q) (Fin q) ℝ) x = liftToZeroSum q x := by
  rw [mocpLift_def, toEuclideanLin_one_apply]

private lemma inner_single_one_left {d : ℕ} (k : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    ⟪EuclideanSpace.single k (1 : ℝ), z⟫ = z k := by
  simp [PiLp.inner_apply, RCLike.inner_apply, PiLp.single_apply]

private lemma sum_smul_mem_convexHull {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (t : Finset ι) {w : ι → ℝ} {z : ι → E} {S : Set E}
    (hw0 : ∀ i ∈ t, 0 ≤ w i) (hsum : ∑ i ∈ t, w i = 1) (hz : ∀ i ∈ t, z i ∈ S) :
    ∑ i ∈ t, w i • z i ∈ convexHull ℝ S := by
  have hcm : t.centerMass w z ∈ convexHull ℝ S :=
    t.centerMass_mem_convexHull hw0 (by linarith) hz
  rwa [Finset.centerMass_eq_of_sum_1 _ _ hsum] at hcm

private lemma isOptimalP2_and_isOptimalD2_of_eq_dualObj2 {q n m : ℕ}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (q + 1))}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    {v : EuclideanSpace ℝ (Fin (q + 1))} {x : EuclideanSpace ℝ (Fin n)} {z : ℝ}
    {u : EuclideanSpace ℝ (Fin m)} {w : EuclideanSpace ℝ (Fin (q + 1))}
    (hP2 : IsFeasibleP2 Γ g v x z) (hD2 : IsFeasibleD2 u w)
    (hgap : (z : EReal) = dualObj2 Γ g v u w) :
    IsOptimalP2 Γ g v x z ∧ IsOptimalD2 Γ g v u w :=
  ⟨(isOptimalP2_def Γ g v x z).mpr ⟨hP2, fun _ _ hP2' ↦
      EReal.coe_le_coe_iff.mp (hgap.trans_le (weakDuality_P2_D2 Γ g hP2' hD2))⟩,
    isOptimalD2_iff.mpr ⟨hD2, fun _ _ hD2' ↦
      (weakDuality_P2_D2 Γ g hP2 hD2').trans_eq hgap⟩⟩

private lemma extremePoints_upperImage_singleton {q : ℕ}
    (y₀ : EuclideanSpace ℝ (Fin (q + 1))) :
    (upperImage {y₀}).extremePoints ℝ = {y₀} := by
  ext y
  constructor
  · intro hy
    rw [Set.mem_singleton_iff]
    by_contra hne
    have hy_ge : ∀ i, y₀ i ≤ y i := by
      have hyP := hy.1
      rw [mem_upperImage_iff] at hyP
      obtain ⟨_, rfl, hle⟩ := hyP
      exact hle
    let r : EuclideanSpace ℝ (Fin (q + 1)) := y - y₀
    have hy0_mem : y₀ ∈ upperImage {y₀} := subset_upperImage {y₀} (Set.mem_singleton y₀)
    have hy2_mem : y₀ + (2 : ℝ) • r ∈ upperImage {y₀} := by
      rw [mem_upperImage_iff]
      refine ⟨y₀, Set.mem_singleton y₀, fun i ↦ ?_⟩
      have hr_nn : 0 ≤ r i := sub_nonneg.mpr (hy_ge i)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    have hseg : y ∈ openSegment ℝ y₀ (y₀ + (2 : ℝ) • r) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      dsimp [r]; module
    have heq := hy.2 hy0_mem hy2_mem hseg
    have h2r : (2 : ℝ) • r = 0 := by simpa using (congrArg (· - y₀) heq).symm
    have hr0 : r = 0 := (smul_eq_zero.mp h2r).resolve_left (by norm_num)
    exact hne (sub_eq_zero.mp hr0)
  · intro hy_mem
    have hy_eq : y = y₀ := Set.mem_singleton_iff.mp hy_mem
    rw [hy_eq]
    refine ⟨subset_upperImage {y₀} (Set.mem_singleton y₀), fun a ha b hb hab ↦ ?_⟩
    rw [mem_upperImage_iff] at ha hb
    obtain ⟨z₁, hz₁, ha_ge⟩ := ha
    obtain ⟨z₂, hz₂, hb_ge⟩ := hb
    rw [Set.mem_singleton_iff] at hz₁ hz₂
    rw [hz₁] at ha_ge
    rw [hz₂] at hb_ge
    rcases hab with ⟨t₁, t₂, ht₁, ht₂, ht_sum, hab_eq⟩
    ext i
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin (q + 1)) ↦ z i) hab_eq
    have hcomb : t₁ * (a i - y₀ i) + t₂ * (b i - y₀ i) = 0 := by
      have h' : t₁ * a i + t₂ * b i = y₀ i := by simpa using hcoord
      calc t₁ * (a i - y₀ i) + t₂ * (b i - y₀ i)
          = (t₁ * a i + t₂ * b i) - (t₁ + t₂) * y₀ i := by ring
        _ = y₀ i - 1 * y₀ i := by rw [h', ht_sum]
        _ = 0 := by ring
    have ha_nn : 0 ≤ t₁ * (a i - y₀ i) := mul_nonneg ht₁.le (sub_nonneg.mpr (ha_ge i))
    have hb_nn : 0 ≤ t₂ * (b i - y₀ i) := mul_nonneg ht₂.le (sub_nonneg.mpr (hb_ge i))
    have hzero : t₁ * (a i - y₀ i) = 0 := by linarith
    rcases mul_eq_zero.mp hzero with ht10 | hdiff0
    · exact False.elim (ht₁.ne' ht10)
    · exact sub_eq_zero.mp hdiff0

end Helpers

/-! ### Simplex `(CPP)` formulation, convex-body property, and V-representation -/

section SimplexFormulation

/-- The `q + 1` affine constraints in `ℝ^q` (`2 ≤ q`) defining the simplex
`Y = {x ∈ ℝ^q | 0 ≤ x_q, ∀ i < q, x_q ≤ 2 x_i, ∑_{i < q} x_i + (3 / 2) x_q ≤ 1}`. -/
noncomputable def primalExConstraints (q : ℕ) (hq : 2 ≤ q) :
    Fin (q + 1) → EuclideanSpace ℝ (Fin q) → WithTop ℝ := fun j x ↦
  if h : j.val < q - 1 then
    ((x (lastIdx hq) - 2 * x ⟨j.val, by omega⟩ : ℝ) : WithTop ℝ)
  else if j.val = q - 1 then
    ((-x (lastIdx hq) : ℝ) : WithTop ℝ)
  else
    (((∑ i ∈ Finset.univ.erase (lastIdx hq), x i) + (3 / 2) * x (lastIdx hq) - 1 : ℝ) :
      WithTop ℝ)

/-- Definitional equality for `primalExConstraints`. -/
theorem primalExConstraints_def (q : ℕ) (hq : 2 ≤ q) (j : Fin (q + 1))
    (x : EuclideanSpace ℝ (Fin q)) :
    primalExConstraints q hq j x =
      if h : j.val < q - 1 then
        ((x (lastIdx hq) - 2 * x ⟨j.val, by omega⟩ : ℝ) : WithTop ℝ)
      else if j.val = q - 1 then
        ((-x (lastIdx hq) : ℝ) : WithTop ℝ)
      else
        (((∑ i ∈ Finset.univ.erase (lastIdx hq), x i) + (3 / 2) * x (lastIdx hq) - 1 : ℝ) :
          WithTop ℝ) := by rfl

@[simp]
theorem primalExConstraints_castSucc (q : ℕ) (hq : 2 ≤ q) (i : Fin q)
    (x : EuclideanSpace ℝ (Fin q)) :
    primalExConstraints q hq i.castSucc x =
      if i = lastIdx hq then ((-x (lastIdx hq) : ℝ) : WithTop ℝ)
      else ((x (lastIdx hq) - 2 * x i : ℝ) : WithTop ℝ) := by
  rw [primalExConstraints_def]
  by_cases hi : i = lastIdx hq
  · subst hi
    have h2 : ((lastIdx hq).castSucc).val = q - 1 := by
      simp only [Fin.val_castSucc, val_lastIdx]
    simp only [h2, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
  · have hne : i.val ≠ q - 1 := fun h ↦ hi (Fin.ext h)
    have hlt : i.val < q - 1 := by have := i.isLt; omega
    simp only [Fin.val_castSucc, hlt, ↓reduceDIte, hi, ↓reduceIte]

@[simp]
theorem primalExConstraints_last (q : ℕ) (hq : 2 ≤ q) (x : EuclideanSpace ℝ (Fin q)) :
    primalExConstraints q hq (Fin.last q) x =
      (((∑ i ∈ Finset.univ.erase (lastIdx hq), x i) + (3 / 2) * x (lastIdx hq) - 1 : ℝ) :
        WithTop ℝ) := by
  rw [primalExConstraints_def]
  have h1 : ¬ (Fin.last q).val < q - 1 := by simp
  have h2 : (Fin.last q).val ≠ q - 1 := by simp; omega
  simp only [h1, ↓reduceDIte, h2, ↓reduceIte]

/-- Every constraint in `primalExConstraints q hq` is extended-real convex. -/
theorem isExtendedConvex_primalExConstraints (q : ℕ) (hq : 2 ≤ q) (j : Fin (q + 1)) :
    IsExtendedConvex (primalExConstraints q hq j) := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · have heq : primalExConstraints q hq (Fin.last q) = fun x ↦
        (((∑ k ∈ Finset.univ.erase (lastIdx hq), x k) + (3 / 2) * x (lastIdx hq) - 1 : ℝ) :
          WithTop ℝ) :=
      funext (primalExConstraints_last q hq)
    rw [heq]
    refine isExtendedConvex_coe ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    exact (calc
      a * (∑ k ∈ Finset.univ.erase (lastIdx hq), x k) +
          b * (∑ k ∈ Finset.univ.erase (lastIdx hq), y k) +
          3 / 2 * (a * x (lastIdx hq) + b * y (lastIdx hq)) - 1
        = a * (∑ k ∈ Finset.univ.erase (lastIdx hq), x k) +
            b * (∑ k ∈ Finset.univ.erase (lastIdx hq), y k) +
            3 / 2 * (a * x (lastIdx hq) + b * y (lastIdx hq)) - (a + b) * 1 := by
              rw [hab, one_mul]
      _ = a * ((∑ k ∈ Finset.univ.erase (lastIdx hq), x k) + 3 / 2 * x (lastIdx hq) - 1) +
            b * ((∑ k ∈ Finset.univ.erase (lastIdx hq), y k) + 3 / 2 * y (lastIdx hq) - 1) := by
              ring).le
  · by_cases hi : i = lastIdx hq
    · have heq : primalExConstraints q hq i.castSucc =
          fun x ↦ ((-x (lastIdx hq) : ℝ) : WithTop ℝ) := by
        ext x; simp [hi]
      rw [heq]
      refine isExtendedConvex_coe ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
    · have heq : primalExConstraints q hq i.castSucc =
          fun x ↦ ((x (lastIdx hq) - 2 * x i : ℝ) : WithTop ℝ) := by
        ext x; simp [hi]
      rw [heq]
      refine isExtendedConvex_coe ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith

/-- Explicit inequality description of `cppFeasible (primalExConstraints q hq)`. -/
theorem cppFeasible_primalExConstraints (q : ℕ) (hq : 2 ≤ q) :
    cppFeasible (primalExConstraints q hq) =
      {x : EuclideanSpace ℝ (Fin q) |
        0 ≤ x (lastIdx hq) ∧
        (∀ i : Fin q, i ≠ lastIdx hq → x (lastIdx hq) ≤ 2 * x i) ∧
        (∑ i ∈ Finset.univ.erase (lastIdx hq), x i) + (3 / 2) * x (lastIdx hq) ≤ 1} := by
  ext x
  simp only [mem_cppFeasible_iff, Fin.forall_fin_succ', primalExConstraints_castSucc,
    primalExConstraints_last, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hcast, hlast⟩
    refine ⟨?_, fun i hi ↦ ?_, ?_⟩
    · have h := hcast (lastIdx hq)
      simp only [↓reduceIte, WithTop.coe_le_zero, neg_nonpos] at h
      exact h
    · have h := hcast i
      simp only [hi, ↓reduceIte, WithTop.coe_le_zero, sub_nonpos] at h
      exact h
    · simp only [WithTop.coe_le_zero, sub_nonpos] at hlast
      exact hlast
  · rintro ⟨hnn, hle2, hsum⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : i = lastIdx hq
      · simp only [hi, ↓reduceIte, WithTop.coe_le_zero]; linarith
      · simp only [hi, ↓reduceIte, WithTop.coe_le_zero]; linarith [hle2 i hi]
    · rw [WithTop.coe_le_zero]; linarith

private lemma nonneg_and_sum_le_one_of_mem_primalEx {q : ℕ} {hq : 2 ≤ q}
    {x : EuclideanSpace ℝ (Fin q)} (hx : x ∈ cppFeasible (primalExConstraints q hq)) :
    (∀ i : Fin q, 0 ≤ x i) ∧ ∑ i : Fin q, x i ≤ 1 := by
  rw [cppFeasible_primalExConstraints] at hx
  rcases hx with ⟨hlast_nn, hle2, hsum⟩
  have hcoord_nn : ∀ i : Fin q, 0 ≤ x i := fun i ↦ by
    by_cases hi : i = lastIdx hq
    · rwa [hi]
    · linarith [hle2 i hi]
  refine ⟨hcoord_nn, ?_⟩
  rw [← add_sum_erase_lastIdx hq]
  linarith

/-- Under the identity projection `G = 1` (which has full row rank `q`), the projected target set
`cppImage 1 (primalExConstraints q hq)` coincides with `cppFeasible (primalExConstraints q hq)`. -/
theorem cppImage_one_primalExConstraints (q : ℕ) (hq : 2 ≤ q) :
    (1 : Matrix (Fin q) (Fin q) ℝ).rank = q ∧
      cppImage (1 : Matrix (Fin q) (Fin q) ℝ) (primalExConstraints q hq) =
        cppFeasible (primalExConstraints q hq) := by
  refine ⟨by rw [Matrix.rank_one, Fintype.card_fin], ?_⟩
  ext y
  simp [mem_cppImage_iff]

/-- The feasible simplex `cppFeasible (primalExConstraints q hq)` is a full-dimensional convex
body in `ℝ^q` for every `2 ≤ q`. -/
theorem isConvexBody_primalExConstraints (q : ℕ) (hq : 2 ≤ q) :
    Convex.IsConvexBody (cppFeasible (primalExConstraints q hq)) := by
  let X := cppFeasible (primalExConstraints q hq)
  have hX_conv : Convex ℝ X := convex_cppFeasible (isExtendedConvex_primalExConstraints q hq)
  have hX_closed : IsClosed X := by
    rw [show X = cppFeasible (primalExConstraints q hq) from rfl,
      cppFeasible_primalExConstraints]
    have heq : {x : EuclideanSpace ℝ (Fin q) |
        0 ≤ x (lastIdx hq) ∧
        (∀ i : Fin q, i ≠ lastIdx hq → x (lastIdx hq) ≤ 2 * x i) ∧
        (∑ i ∈ Finset.univ.erase (lastIdx hq), x i) + (3 / 2) * x (lastIdx hq) ≤ 1} =
        {x | 0 ≤ x (lastIdx hq)} ∩
        (⋂ (i : Fin q) (_ : i ≠ lastIdx hq), {x | x (lastIdx hq) ≤ 2 * x i}) ∩
        {x | (∑ i ∈ Finset.univ.erase (lastIdx hq), x i) + (3 / 2) * x (lastIdx hq) ≤ 1} := by
      ext x; simp [and_assoc]
    rw [heq]
    have hc : ∀ i : Fin q, Continuous (fun x : EuclideanSpace ℝ (Fin q) ↦ x i) :=
      fun i ↦ PiLp.continuous_apply 2 _ i
    refine ((isClosed_le continuous_const (hc _)).inter ?_).inter ?_
    · refine isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ ?_
      exact isClosed_le (hc _) (continuous_const.mul (hc i))
    · refine isClosed_le ?_ continuous_const
      fun_prop
  have hX_bdd : Bornology.IsBounded X := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨(q : ℝ), fun x hx ↦ ?_⟩
    obtain ⟨hnn, hsum1⟩ := nonneg_and_sum_le_one_of_mem_primalEx hx
    have hx_le1 : ∀ i : Fin q, x i ≤ 1 := fun i ↦
      (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)).trans hsum1
    have hsq : ‖x‖ ^ 2 ≤ (q : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin q, ‖x i‖ ^ 2 ≤ 1 := fun i ↦ by
        rw [Real.norm_of_nonneg (hnn i)]; nlinarith [hnn i, hx_le1 i]
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      calc ∑ i : Fin q, ‖x i‖ ^ 2
          ≤ ∑ _ : Fin q, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (q : ℝ) := by simp
        _ ≤ (q : ℝ) ^ 2 := by nlinarith
    exact le_of_sq_le_sq hsq (Nat.cast_nonneg _)
  have hX_int : (interior X).Nonempty := by
    let Q : ℝ := (q : ℝ)
    have hQ_ge2 : 2 ≤ Q := by dsimp [Q]; exact_mod_cast hq
    have hQ_pos : 0 < Q := by linarith
    let x₀ : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (fun i : Fin q ↦
      if i = lastIdx hq then 1 / (8 * Q) else 1 / (4 * Q))
    let r : ℝ := 1 / (32 * Q)
    have hr_pos : 0 < r := by positivity
    have hball : Metric.ball x₀ r ⊆ interior X := by
      refine interior_maximal (fun x hx ↦ ?_) Metric.isOpen_ball
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hcoord : ∀ i : Fin q, |x i - x₀ i| < r := fun i ↦
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x - x₀) i).trans_lt hx
      have hlast_abs := abs_lt.mp (hcoord (lastIdx hq))
      have hx₀_last : x₀ (lastIdx hq) = 1 / (8 * Q) := by simp [x₀]
      have h18 : 1 / (8 * Q) = 4 * r := by dsimp [r]; field_simp [hQ_pos.ne']; ring
      have h14 : 1 / (4 * Q) = 8 * r := by dsimp [r]; field_simp [hQ_pos.ne']; ring
      rw [show X = cppFeasible (primalExConstraints q hq) from rfl,
        cppFeasible_primalExConstraints]
      refine ⟨?_, fun i hi ↦ ?_, ?_⟩
      · linarith
      · have hi_abs := abs_lt.mp (hcoord i)
        have hx₀_i : x₀ i = 1 / (4 * Q) := by simp [x₀, hi]
        linarith
      · have hsum_le : ∑ i ∈ Finset.univ.erase (lastIdx hq), x i ≤
            ∑ _ ∈ Finset.univ.erase (lastIdx hq), (9 * r) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_ne : i ≠ lastIdx hq := Finset.ne_of_mem_erase hi
          have hi_abs := abs_lt.mp (hcoord i)
          have hx₀_i : x₀ i = 1 / (4 * Q) := by simp [x₀, hi_ne]
          linarith
        rw [sum_erase_lastIdx_const hq] at hsum_le
        have hQr : Q * r = 1 / 32 := by dsimp [r]; field_simp [hQ_pos.ne']
        have h1 : (Q - 1) * (9 * r) ≤ 9 / 32 := by nlinarith
        have h2 : (3 / 2) * x (lastIdx hq) ≤ 15 / 64 := by
          have hx_last_ub : x (lastIdx hq) ≤ 5 * r := by linarith
          have hr_ub : r ≤ 1 / 64 := by
            dsimp [r]
            exact one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        linarith
    exact ⟨x₀, hball (Metric.mem_ball_self hr_pos)⟩
  exact ⟨hX_conv, Metric.isCompact_of_isClosed_isBounded hX_closed hX_bdd, hX_int⟩

/-- The apex vertex `u = (1 / (q + 2), ..., 1 / (q + 2), 2 / (q + 2))` of the simplex `Y`. -/
noncomputable def primalExTopVertex (q : ℕ) (hq : 2 ≤ q) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 (fun i : Fin q ↦
    if i = lastIdx hq then 2 / ((q : ℝ) + 2) else 1 / ((q : ℝ) + 2))

/-- Definitional equality for `primalExTopVertex`. -/
theorem primalExTopVertex_def (q : ℕ) (hq : 2 ≤ q) :
    primalExTopVertex q hq = WithLp.toLp 2 (fun i : Fin q ↦
      if i = lastIdx hq then 2 / ((q : ℝ) + 2) else 1 / ((q : ℝ) + 2)) := by rfl

@[simp]
theorem primalExTopVertex_apply (q : ℕ) (hq : 2 ≤ q) (i : Fin q) :
    primalExTopVertex q hq i =
      if i = lastIdx hq then 2 / ((q : ℝ) + 2) else 1 / ((q : ℝ) + 2) := by rfl

theorem sum_primalExTopVertex (q : ℕ) (hq : 2 ≤ q) :
    ∑ i : Fin q, primalExTopVertex q hq i = ((q : ℝ) + 1) / ((q : ℝ) + 2) := by
  rw [← add_sum_erase_lastIdx hq]
  have hsum : ∑ i ∈ Finset.univ.erase (lastIdx hq), primalExTopVertex q hq i =
      ∑ _ ∈ Finset.univ.erase (lastIdx hq), (1 / ((q : ℝ) + 2)) :=
    Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  rw [hsum, sum_erase_lastIdx_const hq]
  simp only [primalExTopVertex_apply, ↓reduceIte]
  ring

theorem primalExTopVertex_mem_cppFeasible (q : ℕ) (hq : 2 ≤ q) :
    primalExTopVertex q hq ∈ cppFeasible (primalExConstraints q hq) := by
  have hq2_pos : (0 : ℝ) < (q : ℝ) + 2 := by positivity
  rw [cppFeasible_primalExConstraints]
  refine ⟨by simp only [primalExTopVertex_apply, ↓reduceIte]; positivity, fun i hi ↦ ?_, ?_⟩
  · simp only [primalExTopVertex_apply, ↓reduceIte, hi]
    ring_nf
    exact le_rfl
  · have hsum : ∑ i ∈ Finset.univ.erase (lastIdx hq), primalExTopVertex q hq i =
        ((q : ℝ) - 1) * (1 / ((q : ℝ) + 2)) := by
      rw [← sum_erase_lastIdx_const hq]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
    rw [hsum]
    simp only [primalExTopVertex_apply, ↓reduceIte]
    have heq : ((q : ℝ) - 1) * (1 / ((q : ℝ) + 2)) + 3 / 2 * (2 / ((q : ℝ) + 2)) = 1 := by
      field_simp [hq2_pos.ne']; ring
    exact heq.le

private lemma zero_mem_primalEx (q : ℕ) (hq : 2 ≤ q) :
    (0 : EuclideanSpace ℝ (Fin q)) ∈ cppFeasible (primalExConstraints q hq) := by
  rw [cppFeasible_primalExConstraints]
  simp

private lemma single_mem_primalEx_of_ne {q : ℕ} {hq : 2 ≤ q} {i : Fin q}
    (hi : i ≠ lastIdx hq) :
    EuclideanSpace.single i (1 : ℝ) ∈ cppFeasible (primalExConstraints q hq) := by
  rw [cppFeasible_primalExConstraints]
  have hlast0 : EuclideanSpace.single i (1 : ℝ) (lastIdx hq) = 0 := by
    simp [hi.symm]
  refine ⟨by rw [hlast0], fun j _ ↦ ?_, ?_⟩
  · rw [hlast0]
    simp only [PiLp.single_apply]
    split_ifs <;> norm_num
  · rw [hlast0, mul_zero, add_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro hmem
      exact False.elim (hmem (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))

/-- Explicit simplex V-representation of `cppFeasible (primalExConstraints q hq)` as the convex
hull of `0`, `primalExTopVertex q hq`, and the coordinate vectors `e^i` (`i ≠ lastIdx hq`). -/
theorem cppFeasible_primalExConstraints_eq_convexHull (q : ℕ) (hq : 2 ≤ q) :
    cppFeasible (primalExConstraints q hq) =
      convexHull ℝ (insert (0 : EuclideanSpace ℝ (Fin q))
        (insert (primalExTopVertex q hq)
          {EuclideanSpace.single i (1 : ℝ) | i ≠ lastIdx hq})) := by
  let u := primalExTopVertex q hq
  let V : Set (EuclideanSpace ℝ (Fin q)) :=
    insert 0 (insert u {EuclideanSpace.single i (1 : ℝ) | i ≠ lastIdx hq})
  apply Subset.antisymm
  · intro x hx
    have hq2_pos : (0 : ℝ) < (q : ℝ) + 2 := by positivity
    rw [cppFeasible_primalExConstraints] at hx
    rcases hx with ⟨hx_nn, hx_le2, hx_sum⟩
    let z : Option (Fin q) → EuclideanSpace ℝ (Fin q)
      | none => 0
      | some i => if i = lastIdx hq then u else EuclideanSpace.single i (1 : ℝ)
    let w : Option (Fin q) → ℝ
      | none => 1 - ((∑ i ∈ Finset.univ.erase (lastIdx hq), x i) + (3 / 2) * x (lastIdx hq))
      | some i => if i = lastIdx hq then (((q : ℝ) + 2) / 2) * x (lastIdx hq)
          else x i - x (lastIdx hq) / 2
    have hw0 : ∀ k ∈ (Finset.univ : Finset (Option (Fin q))), 0 ≤ w k := by
      rintro (_ | i) _
      · dsimp [w]; linarith
      · dsimp [w]
        split_ifs with hi
        · exact mul_nonneg (by positivity) hx_nn
        · linarith [hx_le2 i hi]
    have hw_sum : ∑ k : Option (Fin q), w k = 1 := by
      rw [Fintype.sum_option, ← add_sum_erase_lastIdx hq (fun i ↦ w (some i))]
      have herase : ∑ i ∈ Finset.univ.erase (lastIdx hq), w (some i) =
          (∑ i ∈ Finset.univ.erase (lastIdx hq), x i) -
            ((q : ℝ) - 1) * (x (lastIdx hq) / 2) := by
        have hcongr : ∑ i ∈ Finset.univ.erase (lastIdx hq), w (some i) =
            ∑ i ∈ Finset.univ.erase (lastIdx hq), (x i - x (lastIdx hq) / 2) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [w, Finset.ne_of_mem_erase hi]
        rw [hcongr, Finset.sum_sub_distrib, sum_erase_lastIdx_const hq]
      rw [herase]
      simp only [w, ↓reduceIte]
      ring
    have hz_mem : ∀ k ∈ (Finset.univ : Finset (Option (Fin q))), z k ∈ V := by
      rintro (_ | i) _
      · exact Set.mem_insert 0 _
      · dsimp [z]
        by_cases hi : i = lastIdx hq
        · simp only [hi, ↓reduceIte]
          exact Set.mem_insert_of_mem 0 (Set.mem_insert u _)
        · simp only [hi, ↓reduceIte]
          exact Set.mem_insert_of_mem 0 (Set.mem_insert_of_mem u ⟨i, hi, rfl⟩)
    have hcomb : ∑ k : Option (Fin q), w k • z k = x := by
      rw [Fintype.sum_option]
      have hnone : w none • z none = 0 := by simp [z]
      rw [hnone, zero_add, ← Finset.add_sum_erase Finset.univ
        (fun i ↦ w (some i) • z (some i)) (Finset.mem_univ (lastIdx hq))]
      ext j
      simp only [PiLp.add_apply, sum_apply_fin, PiLp.smul_apply, smul_eq_mul]
      have htop : w (some (lastIdx hq)) * z (some (lastIdx hq)) j =
          if j = lastIdx hq then x (lastIdx hq) else x (lastIdx hq) / 2 := by
        simp only [w, z, ↓reduceIte, u, primalExTopVertex_apply]
        split_ifs <;> field_simp [hq2_pos.ne']
      rw [htop]
      by_cases hj : j = lastIdx hq
      · subst hj
        simp only [↓reduceIte]
        have hzero : ∑ i ∈ Finset.univ.erase (lastIdx hq), w (some i) * z (some i) (lastIdx hq) =
            0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hne := Finset.ne_of_mem_erase hi
            simp [z, hne]
        rw [hzero, add_zero]
      · simp only [hj, ↓reduceIte]
        have hsingle : ∑ i ∈ Finset.univ.erase (lastIdx hq), w (some i) * z (some i) j =
            x j - x (lastIdx hq) / 2 := by
          rw [Finset.sum_eq_single j]
          · simp [w, z, hj]
          · intro i hi hij
            have hne := Finset.ne_of_mem_erase hi
            simp [z, hne, hij.symm]
          · intro hmem
            exact False.elim (hmem (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
        rw [hsingle]; ring
    rw [← hcomb]
    exact sum_smul_mem_convexHull Finset.univ hw0 hw_sum hz_mem
  · refine convexHull_min ?_ (convex_cppFeasible (isExtendedConvex_primalExConstraints q hq))
    rintro x (rfl | rfl | ⟨i, hi, rfl⟩)
    · exact zero_mem_primalEx q hq
    · exact primalExTopVertex_mem_cppFeasible q hq
    · exact single_mem_primalEx_of_ne hi

/-- Explicit V-representation of the upper image `mocpUpperImage 1 (primalExConstraints q hq)` as
the sum of the convex hull of `0`, `(u, -e^T u)`, and `(e^i, -1)` (`i ≠ lastIdx hq`) with the
nonnegative orthant `ℝ^{q+1}_+`. -/
theorem mocpUpperImage_primalExConstraints_eq (q : ℕ) (hq : 2 ≤ q) :
    mocpUpperImage (1 : Matrix (Fin q) (Fin q) ℝ) (primalExConstraints q hq) =
      convexHull ℝ (insert (0 : EuclideanSpace ℝ (Fin (q + 1)))
        (insert (liftToZeroSum q (primalExTopVertex q hq))
          {liftToZeroSum q (EuclideanSpace.single i (1 : ℝ)) | i ≠ lastIdx hq})) +
        nonnegOrthant (q + 1) := by
  rw [mocpUpperImage_def, upperImage_def, cppFeasible_primalExConstraints_eq_convexHull q hq]
  have himg_conv : ⇑(mocpLift (1 : Matrix (Fin q) (Fin q) ℝ)) ''
      convexHull ℝ (insert (0 : EuclideanSpace ℝ (Fin q))
        (insert (primalExTopVertex q hq)
          {EuclideanSpace.single i (1 : ℝ) | i ≠ lastIdx hq})) =
      (liftToZeroSum q : EuclideanSpace ℝ (Fin q) →ₗ[ℝ] EuclideanSpace ℝ (Fin (q + 1))) ''
        convexHull ℝ (insert (0 : EuclideanSpace ℝ (Fin q))
          (insert (primalExTopVertex q hq)
            {EuclideanSpace.single i (1 : ℝ) | i ≠ lastIdx hq})) := by
    ext y; simp [mocpLift_one_apply]
  rw [himg_conv, LinearMap.image_convexHull]
  congr 2
  ext y
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, rfl | rfl | ⟨i, hi, rfl⟩, rfl⟩
    · left; simp
    · right; left; rfl
    · right; right; exact ⟨i, hi, rfl⟩
  · rintro (rfl | rfl | ⟨i, hi, rfl⟩)
    · exact ⟨0, Or.inl rfl, by simp⟩
    · exact ⟨primalExTopVertex q hq, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨EuclideanSpace.single i 1, Or.inr (Or.inr ⟨i, hi, rfl⟩), rfl⟩

end SimplexFormulation

/-! ### Execution of the primal Benson-type algorithm (`alg:primal`) on `(MOCP)` -/

section PrimalAlgorithmExecution

/-- The terminal outer approximation `P₁` produced after one cutting-plane iteration, generated by
`0` and `(e^i, -1)` (`i : Fin q`) plus the nonnegative orthant `ℝ^{q+1}_+`. -/
noncomputable def primalExOuter (q : ℕ) : Set (EuclideanSpace ℝ (Fin (q + 1))) :=
  upperImage (convexHull ℝ
    (insert (0 : EuclideanSpace ℝ (Fin (q + 1)))
      (Set.range (fun i : Fin q ↦ liftToZeroSum q (EuclideanSpace.single i (1 : ℝ))))))

/-- Definitional equality for `primalExOuter`. -/
theorem primalExOuter_def (q : ℕ) :
    primalExOuter q =
      upperImage (convexHull ℝ
        (insert (0 : EuclideanSpace ℝ (Fin (q + 1)))
          (Set.range (fun i : Fin q ↦ liftToZeroSum q (EuclideanSpace.single i (1 : ℝ)))))) := by
  rfl

/-- Initial `(P₁(e^k))` optimality yielding the initial point `y₀ = -e^{q+1}`. -/
theorem exists_isOptimalP1_primalEx_init (q : ℕ) (hq : 2 ≤ q) :
    ∃ xk : Fin (q + 1) → EuclideanSpace ℝ (Fin q),
      (∀ k, IsOptimalP1 (mocpLift (1 : Matrix (Fin q) (Fin q) ℝ))
        (primalExConstraints q hq) (EuclideanSpace.single k (1 : ℝ)) (xk k)) ∧
      (∀ k, (-EuclideanSpace.single (Fin.last q) (1 : ℝ) : EuclideanSpace ℝ (Fin (q + 1))) k =
        mocpLift (1 : Matrix (Fin q) (Fin q) ℝ) (xk k) k) := by
  let i₀ : Fin q := ⟨0, by omega⟩
  have hi₀_ne : i₀ ≠ lastIdx hq := by
    intro h
    have hv := congrArg Fin.val h
    simp only [i₀, val_lastIdx] at hv
    omega
  let xk : Fin (q + 1) → EuclideanSpace ℝ (Fin q) :=
    Fin.lastCases (EuclideanSpace.single i₀ (1 : ℝ)) (fun _ ↦ 0)
  refine ⟨xk, fun k ↦ ?_, fun k ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · refine isOptimalP1_iff.mpr ⟨?_, fun x' hx' ↦ ?_⟩
      · simpa [xk] using single_mem_primalEx_of_ne hi₀_ne
      · obtain ⟨_, hsum1⟩ := nonneg_and_sum_le_one_of_mem_primalEx hx'
        simp only [xk, Fin.lastCases_last, inner_single_one_left, mocpLift_one_apply,
          liftToZeroSum_apply_last]
        have hsum_single : ∑ j : Fin q, EuclideanSpace.single i₀ (1 : ℝ) j = 1 := by
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro j _ hj; simp [hj]
          · intro hm; exact False.elim (hm (Finset.mem_univ i₀))
        rw [hsum_single]
        linarith
    · refine isOptimalP1_iff.mpr ⟨?_, fun x' hx' ↦ ?_⟩
      · simpa [xk] using zero_mem_primalEx q hq
      · obtain ⟨hnn, _⟩ := nonneg_and_sum_le_one_of_mem_primalEx hx'
        simp only [xk, Fin.lastCases_castSucc, inner_single_one_left, mocpLift_one_apply,
          map_zero, PiLp.zero_apply, liftToZeroSum_apply_castSucc]
        exact hnn i
  · refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp only [xk, Fin.lastCases_last, PiLp.neg_apply, PiLp.single_eq_same, mocpLift_one_apply,
        liftToZeroSum_apply_last]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj; simp [hj]
      · intro hm; exact False.elim (hm (Finset.mem_univ i₀))
    · simp [xk, Fin.castSucc_ne_last]

private lemma lagrangian_allOnes_zero {q : ℕ} (hq : 2 ≤ q)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin q)) :
    lagrangian (mocpLift (1 : Matrix (Fin q) (Fin q) ℝ)) (primalExConstraints q hq)
      (c • allOnes (q + 1)) 0 x = 0 := by
  rw [lagrangian_def]
  have hinner : ⟪c • allOnes (q + 1), mocpLift (1 : Matrix (Fin q) (Fin q) ℝ) x⟫ = 0 := by
    rw [real_inner_smul_left, inner_allOnes_left, mocpLift_one_apply, sum_liftToZeroSum, mul_zero]
  simp [hinner]

private lemma dualObj1_allOnes_zero {q : ℕ} (hq : 2 ≤ q) (c : ℝ) :
    dualObj1 (mocpLift (1 : Matrix (Fin q) (Fin q) ℝ)) (primalExConstraints q hq)
      (c • allOnes (q + 1)) 0 = 0 := by
  rw [dualObj1_def]
  simp_rw [lagrangian_allOnes_zero hq c]
  exact ciInf_const

private lemma upperImage_neg_single_inter_sum_nonneg_eq_primalExOuter (q : ℕ) :
    upperImage {-EuclideanSpace.single (Fin.last q) (1 : ℝ)} ∩
      {y : EuclideanSpace ℝ (Fin (q + 1)) | 0 ≤ ∑ k : Fin (q + 1), y k} =
      primalExOuter q := by
  let y₀ : EuclideanSpace ℝ (Fin (q + 1)) := -EuclideanSpace.single (Fin.last q) (1 : ℝ)
  let V₁ : Set (EuclideanSpace ℝ (Fin (q + 1))) :=
    insert 0 (Set.range (fun i : Fin q ↦ liftToZeroSum q (EuclideanSpace.single i (1 : ℝ))))
  apply Subset.antisymm
  · rintro y ⟨hy₀, hsum⟩
    rw [mem_upperImage_iff] at hy₀
    obtain ⟨_, rfl, hy_ge⟩ := hy₀
    have hy_cast : ∀ i : Fin q, 0 ≤ y i.castSucc := fun i ↦ by
      have h := hy_ge i.castSucc
      simpa [y₀, Fin.castSucc_ne_last] using h
    have hy_last : -1 ≤ y (Fin.last q) := by
      have h := hy_ge (Fin.last q)
      simpa [y₀] using h
    change 0 ≤ ∑ k : Fin (q + 1), y k at hsum
    rw [Fin.sum_univ_castSucc] at hsum
    let S : ℝ := ∑ i : Fin q, y i.castSucc
    rw [primalExOuter_def, mem_upperImage_iff]
    by_cases hS1 : 1 ≤ S
    · have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS1
      let w : Fin q → ℝ := fun i ↦ y i.castSucc / S
      let z : Fin q → EuclideanSpace ℝ (Fin (q + 1)) :=
        fun i ↦ liftToZeroSum q (EuclideanSpace.single i (1 : ℝ))
      have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin q)), 0 ≤ w i :=
        fun i _ ↦ div_nonneg (hy_cast i) hS_pos.le
      have hw_sum : ∑ i : Fin q, w i = 1 := by
        dsimp [w]
        rw [← Finset.sum_div]
        exact div_self hS_pos.ne'
      have hz_mem : ∀ i ∈ (Finset.univ : Finset (Fin q)), z i ∈ V₁ :=
        fun i _ ↦ Set.mem_insert_of_mem 0 ⟨i, rfl⟩
      refine ⟨∑ i : Fin q, w i • z i, sum_smul_mem_convexHull Finset.univ hw0 hw_sum hz_mem,
        fun k ↦ ?_⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp only [sum_apply_fin, PiLp.smul_apply, smul_eq_mul, z,
          liftToZeroSum_apply_last]
        have h1 : ∀ i : Fin q, ∑ m : Fin q, EuclideanSpace.single i (1 : ℝ) m = 1 := fun i ↦ by
          rw [Finset.sum_eq_single i]
          · simp
          · intro m _ hm; simp [hm]
          · intro hm; exact False.elim (hm (Finset.mem_univ i))
        simp_rw [h1, mul_neg, mul_one, Finset.sum_neg_distrib, hw_sum]
        exact hy_last
      · simp only [sum_apply_fin, PiLp.smul_apply, smul_eq_mul, z,
          liftToZeroSum_apply_castSucc]
        rw [Finset.sum_eq_single j]
        · simp only [PiLp.single_eq_same, mul_one, w]
          exact div_le_self (hy_cast j) hS1
        · intro i _ hij; simp [hij.symm]
        · intro hm; exact False.elim (hm (Finset.mem_univ j))
    · push Not at hS1
      let w : Option (Fin q) → ℝ
        | none => 1 - S
        | some i => y i.castSucc
      let z : Option (Fin q) → EuclideanSpace ℝ (Fin (q + 1))
        | none => 0
        | some i => liftToZeroSum q (EuclideanSpace.single i (1 : ℝ))
      have hw0 : ∀ k ∈ (Finset.univ : Finset (Option (Fin q))), 0 ≤ w k := by
        rintro (_ | i) _
        · dsimp [w]; linarith
        · exact hy_cast i
      have hw_sum : ∑ k : Option (Fin q), w k = 1 := by
        rw [Fintype.sum_option]
        dsimp [w, S]; ring
      have hz_mem : ∀ k ∈ (Finset.univ : Finset (Option (Fin q))), z k ∈ V₁ := by
        rintro (_ | i) _
        · exact Set.mem_insert 0 _
        · exact Set.mem_insert_of_mem 0 ⟨i, rfl⟩
      refine ⟨∑ k : Option (Fin q), w k • z k,
        sum_smul_mem_convexHull Finset.univ hw0 hw_sum hz_mem, fun k ↦ ?_⟩
      rw [Fintype.sum_option]
      have hnone : w none • z none = 0 := by simp [z]
      rw [hnone, zero_add]
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp only [sum_apply_fin, PiLp.smul_apply, smul_eq_mul, z,
          liftToZeroSum_apply_last, w]
        have h1 : ∀ i : Fin q, ∑ m : Fin q, EuclideanSpace.single i (1 : ℝ) m = 1 := fun i ↦ by
          rw [Finset.sum_eq_single i]
          · simp
          · intro m _ hm; simp [hm]
          · intro hm; exact False.elim (hm (Finset.mem_univ i))
        simp_rw [h1, mul_neg, mul_one, Finset.sum_neg_distrib]
        change -S ≤ y (Fin.last q)
        linarith
      · simp only [sum_apply_fin, PiLp.smul_apply, smul_eq_mul, z,
          liftToZeroSum_apply_castSucc, w]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij.symm]
        · intro hm; exact False.elim (hm (Finset.mem_univ j))
  · rintro y hy
    rw [primalExOuter_def, upperImage_def, Set.mem_add] at hy
    obtain ⟨p, hp, r, hr, rfl⟩ := hy
    rw [mem_nonnegOrthant_iff] at hr
    let T : Set (EuclideanSpace ℝ (Fin (q + 1))) :=
      upperImage {y₀} ∩ {z | 0 ≤ ∑ k : Fin (q + 1), z k}
    have hT_conv : Convex ℝ T := by
      refine (convex_upperImage_of_convex (convex_singleton y₀)).inter ?_
      intro a ha b hb t₁ t₂ ht₁ ht₂ _
      change 0 ≤ ∑ k : Fin (q + 1), (t₁ • a + t₂ • b) k
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      exact add_nonneg (mul_nonneg ht₁ ha) (mul_nonneg ht₂ hb)
    have hV_sub : V₁ ⊆ T := by
      rintro s (rfl | ⟨i, rfl⟩)
      · refine ⟨mem_upperImage_iff.mpr ⟨y₀, Set.mem_singleton y₀, fun k ↦ ?_⟩, by simp⟩
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simp [y₀]
        · simp [y₀, Fin.castSucc_ne_last]
      · refine ⟨mem_upperImage_iff.mpr ⟨y₀, Set.mem_singleton y₀, fun k ↦ ?_⟩, ?_⟩
        · refine Fin.lastCases ?_ (fun j ↦ ?_) k
          · simp only [y₀, PiLp.neg_apply, PiLp.single_eq_same, liftToZeroSum_apply_last]
            rw [Finset.sum_eq_single i]
            · simp
            · intro m _ hm; simp [hm]
            · intro hm; exact False.elim (hm (Finset.mem_univ i))
          · simp only [y₀, PiLp.neg_apply, PiLp.single_apply, Fin.castSucc_ne_last, ↓reduceIte,
              neg_zero, liftToZeroSum_apply_castSucc]
            split_ifs <;> norm_num
        · change 0 ≤ ∑ k : Fin (q + 1), liftToZeroSum q (EuclideanSpace.single i (1 : ℝ)) k
          rw [sum_liftToZeroSum]
    obtain ⟨hp_up, hp_sum⟩ := convexHull_min hV_sub hT_conv hp
    refine ⟨?_, ?_⟩
    · rw [mem_upperImage_iff] at hp_up ⊢
      obtain ⟨_, rfl, hp_ge⟩ := hp_up
      exact ⟨y₀, Set.mem_singleton y₀, fun k ↦ (hp_ge k).trans (by simpa using hr k)⟩
    · change 0 ≤ ∑ k : Fin (q + 1), (p + r) k
      simp only [PiLp.add_apply, Finset.sum_add_distrib]
      exact add_nonneg hp_sum (Finset.sum_nonneg fun k _ ↦ hr k)

/-- One cutting-plane step of `alg:primal` transitions `(upperImage {-e^{q+1}}, ∅)` to
`(primalExOuter q, ∅)` at `v = -e^{q+1}` with optimal value `z = 1 / (q + 1) > 1 / (q + 2)`. -/
theorem primalStep_cut_primalEx (q : ℕ) (hq : 2 ≤ q) :
    PrimalStep (mocpLift (1 : Matrix (Fin q) (Fin q) ℝ)) (primalExConstraints q hq)
      (1 / ((q : ℝ) + 2))
      (upperImage {-EuclideanSpace.single (Fin.last q) (1 : ℝ)}, ∅)
      (primalExOuter q, ∅) := by
  let g := primalExConstraints q hq
  let Γ := mocpLift (1 : Matrix (Fin q) (Fin q) ℝ)
  let y₀ : EuclideanSpace ℝ (Fin (q + 1)) := -EuclideanSpace.single (Fin.last q) (1 : ℝ)
  let P₀ := upperImage {y₀}
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hq2_pos : (0 : ℝ) < (q : ℝ) + 2 := by positivity
  let z : ℝ := 1 / ((q : ℝ) + 1)
  let xStar : EuclideanSpace ℝ (Fin q) := z • allOnes q
  let w : EuclideanSpace ℝ (Fin (q + 1)) := z • allOnes (q + 1)
  have hv_mem : y₀ ∈ P₀.extremePoints ℝ \ ∅ := by
    rw [extremePoints_upperImage_singleton y₀]
    exact ⟨Set.mem_singleton y₀, Set.notMem_empty y₀⟩
  have hxStar_feas : xStar ∈ cppFeasible g := by
    rw [cppFeasible_primalExConstraints]
    refine ⟨?_, fun i _ ↦ ?_, ?_⟩
    · simp [xStar, z, hq1_pos.le]
    · simp only [xStar, PiLp.smul_apply, smul_eq_mul, allOnes_apply, mul_one]
      have hz_nn : 0 ≤ z := div_nonneg zero_le_one hq1_pos.le
      linarith
    · have hsum : ∑ i ∈ Finset.univ.erase (lastIdx hq), xStar i = ((q : ℝ) - 1) * z := by
        rw [← sum_erase_lastIdx_const hq]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [xStar]
      rw [hsum]
      simp only [xStar, PiLp.smul_apply, smul_eq_mul, allOnes_apply, mul_one]
      have h1 : (((q : ℝ) - 1) + 3 / 2) * z ≤ 1 := by
        dsimp [z]
        rw [mul_one_div, div_le_iff₀ hq1_pos]
        linarith
      linarith
  have hP2_feas : IsFeasibleP2 Γ g y₀ xStar z := by
    refine isFeasibleP2_iff.mpr ⟨hxStar_feas, fun k ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp only [Γ, mocpLift_one_apply, liftToZeroSum_apply_last, xStar, PiLp.smul_apply,
        smul_eq_mul, allOnes_apply, mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        y₀, PiLp.neg_apply, PiLp.single_eq_same]
      have hqz : -(q : ℝ) * z = -1 + z := by dsimp [z]; field_simp [hq1_pos.ne']; ring
      linarith
    · simp [Γ, mocpLift_one_apply, xStar, y₀, Fin.castSucc_ne_last]
  have hD2_feas : IsFeasibleD2 (0 : EuclideanSpace ℝ (Fin (q + 1))) w := by
    refine isFeasibleD2_iff.mpr ⟨fun _ ↦ le_rfl, fun _ ↦ ?_, ?_⟩
    · simp [w, z, hq1_pos.le]
    · simp only [w, PiLp.smul_apply, smul_eq_mul, allOnes_apply, mul_one, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
      push_cast; dsimp [z]; field_simp [hq1_pos.ne']
  have hgap : (z : EReal) = dualObj2 Γ g y₀ 0 w := by
    rw [dualObj2_def, dualObj1_allOnes_zero hq z]
    have hwy₀ : ⟪w, y₀⟫ = -z := by
      simp only [w, y₀, real_inner_smul_left, inner_allOnes_left, PiLp.neg_apply,
        Finset.sum_neg_distrib]
      rw [Finset.sum_eq_single (Fin.last q)]
      · simp
      · intro k _ hk; simp [hk]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hwy₀, EReal.coe_neg, zero_sub, neg_neg]
  obtain ⟨hP2, hD2⟩ := isOptimalP2_and_isOptimalD2_of_eq_dualObj2 hP2_feas hD2_feas hgap
  have hz_gt : 1 / ((q : ℝ) + 2) < z :=
    one_div_lt_one_div_of_lt hq1_pos (by linarith)
  have hcut_eq : P₀ ∩ {y | 0 ≤ coupling q y (dualObj (Γ '' cppFeasible g) w)} =
      primalExOuter q := by
    have hw_sum : ∑ k : Fin (q + 1), w k = 1 := (isFeasibleD2_iff.mp hD2_feas).2.2
    have hdw : dualWeight q w = w := dualWeight_eq_self_of_sum_eq_one hw_sum
    have hinf0 : sInf {⟪dualWeight q w, s⟫ | s ∈ Γ '' cppFeasible g} = 0 := by
      have hset : {⟪dualWeight q w, s⟫ | s ∈ Γ '' cppFeasible g} = {0} := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, ⟨x, _, rfl⟩, rfl⟩
          rw [hdw]
          simp [w, Γ, real_inner_smul_left, inner_allOnes_left, mocpLift_one_apply]
        · rintro rfl
          refine ⟨Γ 0, ⟨0, zero_mem_primalEx q hq, rfl⟩, ?_⟩
          rw [hdw]
          simp [w, Γ, mocpLift_one_apply]
      rw [hset, csInf_singleton]
    rw [hdw] at hinf0
    have hhalf : {y | 0 ≤ coupling q y (dualObj (Γ '' cppFeasible g) w)} =
        {y : EuclideanSpace ℝ (Fin (q + 1)) | 0 ≤ ∑ k : Fin (q + 1), y k} := by
      ext y
      simp only [Set.mem_ofPred_eq]
      rw [coupling_dualObj, hdw, hinf0, sub_zero]
      have hwy : ⟪w, y⟫ = z * ∑ k : Fin (q + 1), y k := by
        simp [w, real_inner_smul_left, inner_allOnes_left]
      rw [hwy]
      have hz_pos : 0 < z := div_pos zero_lt_one hq1_pos
      exact mul_nonneg_iff_of_pos_left hz_pos
    rw [hhalf]
    exact upperImage_neg_single_inter_sum_nonneg_eq_primalExOuter q
  rw [← hcut_eq]
  exact PrimalStep.cut P₀ ∅ y₀ hv_mem xStar z 0 w hP2 hD2 hgap hz_gt

/-- The extreme points of `primalExOuter q` are precisely `0` and `(e^i, -1)` (`i : Fin q`). -/
theorem extremePoints_primalExOuter (q : ℕ) :
    (primalExOuter q).extremePoints ℝ =
      insert (0 : EuclideanSpace ℝ (Fin (q + 1)))
        (Set.range (fun i : Fin q ↦ liftToZeroSum q (EuclideanSpace.single i (1 : ℝ)))) := by
  let V₁ : Set (EuclideanSpace ℝ (Fin (q + 1))) :=
    insert 0 (Set.range (fun i : Fin q ↦ liftToZeroSum q (EuclideanSpace.single i (1 : ℝ))))
  let K₀ := convexHull ℝ V₁
  apply Subset.antisymm
  · intro p hp
    have hp_mem := hp.1
    rw [primalExOuter_def, upperImage_def, Set.mem_add] at hp_mem
    obtain ⟨k, hk, r, hr, hkr⟩ := hp_mem
    have hr0 : r = 0 := by
      by_contra hne
      have hkP : k ∈ primalExOuter q := by
        rw [primalExOuter_def, upperImage_def]
        exact Set.mem_add.mpr ⟨k, hk, 0, zero_mem_nonnegOrthant (q + 1), add_zero k⟩
      have h2rP : k + (2 : ℝ) • r ∈ primalExOuter q := by
        rw [primalExOuter_def, upperImage_def]
        exact Set.mem_add.mpr ⟨k, hk, (2 : ℝ) • r, smul_mem_nonnegOrthant (by norm_num) hr, rfl⟩
      have hseg : p ∈ openSegment ℝ k (k + (2 : ℝ) • r) := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        rw [← hkr]; module
      have hkeq := hp.2 hkP h2rP hseg
      have : k + r = k := by rw [hkr]; exact hkeq.symm
      exact hne (left_eq_add.mp this.symm)
    have hpK : p ∈ K₀ := by rwa [← hkr, hr0, add_zero]
    have hK_sub : K₀ ⊆ primalExOuter q := subset_upperImage K₀
    have hp_extK : p ∈ K₀.extremePoints ℝ :=
      ⟨hpK, fun a ha b hb hseg ↦ hp.2 (hK_sub ha) (hK_sub hb) hseg⟩
    exact extremePoints_convexHull_subset hp_extK
  · have hP₁_bounds : ∀ y ∈ primalExOuter q,
        (∀ j : Fin q, 0 ≤ y j.castSucc) ∧ -1 ≤ y (Fin.last q) ∧
          0 ≤ ∑ k : Fin (q + 1), y k := by
      intro y hy
      rw [← upperImage_neg_single_inter_sum_nonneg_eq_primalExOuter q] at hy
      rcases hy with ⟨hy₀, hsum⟩
      rw [mem_upperImage_iff] at hy₀
      obtain ⟨_, rfl, hge⟩ := hy₀
      exact ⟨fun j ↦ by simpa [Fin.castSucc_ne_last] using hge j.castSucc,
        by simpa using hge (Fin.last q), hsum⟩
    rintro v (rfl | ⟨i, rfl⟩)
    · refine ⟨subset_upperImage K₀ (subset_convexHull ℝ V₁ (Set.mem_insert 0 _)),
        fun a ha b hb hab ↦ ?_⟩
      obtain ⟨ha_nn, _, ha_sum⟩ := hP₁_bounds a ha
      obtain ⟨hb_nn, _, hb_sum⟩ := hP₁_bounds b hb
      rcases hab with ⟨t₁, t₂, ht₁, ht₂, _, hab_eq⟩
      have ha_cast : ∀ j : Fin q, a j.castSucc = 0 := fun j ↦ by
        have hc : t₁ * a j.castSucc + t₂ * b j.castSucc = 0 := by
          simpa using congrArg (fun z : EuclideanSpace ℝ (Fin (q + 1)) ↦ z j.castSucc) hab_eq
        have h1 := mul_nonneg ht₁.le (ha_nn j)
        have h2 := mul_nonneg ht₂.le (hb_nn j)
        exact (mul_eq_zero.mp (by linarith : t₁ * a j.castSucc = 0)).resolve_left ht₁.ne'
      have hb_cast : ∀ j : Fin q, b j.castSucc = 0 := fun j ↦ by
        have hc : t₁ * a j.castSucc + t₂ * b j.castSucc = 0 := by
          simpa using congrArg (fun z : EuclideanSpace ℝ (Fin (q + 1)) ↦ z j.castSucc) hab_eq
        have h1 := mul_nonneg ht₁.le (ha_nn j)
        have h2 := mul_nonneg ht₂.le (hb_nn j)
        exact (mul_eq_zero.mp (by linarith : t₂ * b j.castSucc = 0)).resolve_left ht₂.ne'
      have ha_last_nn : 0 ≤ a (Fin.last q) := by
        rw [Fin.sum_univ_castSucc] at ha_sum
        simp_rw [ha_cast, Finset.sum_const_zero, zero_add] at ha_sum
        exact ha_sum
      have hb_last_nn : 0 ≤ b (Fin.last q) := by
        rw [Fin.sum_univ_castSucc] at hb_sum
        simp_rw [hb_cast, Finset.sum_const_zero, zero_add] at hb_sum
        exact hb_sum
      have ha_last0 : a (Fin.last q) = 0 := by
        have hc : t₁ * a (Fin.last q) + t₂ * b (Fin.last q) = 0 := by
          simpa using congrArg (fun z : EuclideanSpace ℝ (Fin (q + 1)) ↦ z (Fin.last q)) hab_eq
        have h1 := mul_nonneg ht₁.le ha_last_nn
        have h2 := mul_nonneg ht₂.le hb_last_nn
        exact (mul_eq_zero.mp (by linarith : t₁ * a (Fin.last q) = 0)).resolve_left ht₁.ne'
      ext k
      refine Fin.lastCases ha_last0 ha_cast k
    · let vi := liftToZeroSum q (EuclideanSpace.single i (1 : ℝ))
      have hvi_last : vi (Fin.last q) = -1 := by
        simp only [vi, liftToZeroSum_apply_last]
        rw [Finset.sum_eq_single i]
        · simp
        · intro m _ hm; simp [hm]
        · intro hm; exact False.elim (hm (Finset.mem_univ i))
      refine ⟨subset_upperImage K₀ (subset_convexHull ℝ V₁ (Set.mem_insert_of_mem 0 ⟨i, rfl⟩)),
        fun a ha b hb hab ↦ ?_⟩
      obtain ⟨ha_nn, ha_last_ge, ha_sum⟩ := hP₁_bounds a ha
      obtain ⟨hb_nn, hb_last_ge, hb_sum⟩ := hP₁_bounds b hb
      rcases hab with ⟨t₁, t₂, ht₁, ht₂, ht_sum, hab_eq⟩
      have ha_last : a (Fin.last q) = -1 := by
        have hc : t₁ * a (Fin.last q) + t₂ * b (Fin.last q) = -1 := by
          have h := congrArg (fun z : EuclideanSpace ℝ (Fin (q + 1)) ↦ z (Fin.last q)) hab_eq
          simpa [hvi_last] using h
        have hcomb : t₁ * (a (Fin.last q) + 1) + t₂ * (b (Fin.last q) + 1) = 0 := by
          calc t₁ * (a (Fin.last q) + 1) + t₂ * (b (Fin.last q) + 1)
              = (t₁ * a (Fin.last q) + t₂ * b (Fin.last q)) + (t₁ + t₂) := by ring
            _ = -1 + 1 := by rw [hc, ht_sum]
            _ = 0 := by ring
        have h1 : 0 ≤ t₁ * (a (Fin.last q) + 1) := mul_nonneg ht₁.le (by linarith)
        have h2 : 0 ≤ t₂ * (b (Fin.last q) + 1) := mul_nonneg ht₂.le (by linarith)
        have hz : a (Fin.last q) + 1 = 0 :=
          (mul_eq_zero.mp (by linarith : t₁ * (a (Fin.last q) + 1) = 0)).resolve_left ht₁.ne'
        linarith
      have ha_other : ∀ j : Fin q, j ≠ i → a j.castSucc = 0 := fun j hij ↦ by
        have hc : t₁ * a j.castSucc + t₂ * b j.castSucc = 0 := by
          have h := congrArg (fun z : EuclideanSpace ℝ (Fin (q + 1)) ↦ z j.castSucc) hab_eq
          simpa [vi, PiLp.single_apply, hij.symm] using h
        have h1 := mul_nonneg ht₁.le (ha_nn j)
        have h2 := mul_nonneg ht₂.le (hb_nn j)
        exact (mul_eq_zero.mp (by linarith : t₁ * a j.castSucc = 0)).resolve_left ht₁.ne'
      have ha_sum0 : ∑ k : Fin (q + 1), a k = 0 := by
        have hvi_sum : ∑ k : Fin (q + 1), vi k = 0 := sum_liftToZeroSum q _
        have hcomb_sum : t₁ * (∑ k : Fin (q + 1), a k) + t₂ * (∑ k : Fin (q + 1), b k) = 0 := by
          calc t₁ * (∑ k : Fin (q + 1), a k) + t₂ * (∑ k : Fin (q + 1), b k)
              = ∑ k : Fin (q + 1), (t₁ • a + t₂ • b) k := by
                  simp [Finset.sum_add_distrib, Finset.mul_sum]
            _ = ∑ k : Fin (q + 1), vi k := by rw [hab_eq]
            _ = 0 := hvi_sum
        have h1 := mul_nonneg ht₁.le ha_sum
        have h2 := mul_nonneg ht₂.le hb_sum
        exact (mul_eq_zero.mp
          (by linarith : t₁ * (∑ k : Fin (q + 1), a k) = 0)).resolve_left ht₁.ne'
      have ha_i : a i.castSucc = 1 := by
        rw [Fin.sum_univ_castSucc, ha_last] at ha_sum0
        have hsum_cast : ∑ j : Fin q, a j.castSucc = a i.castSucc := by
          rw [Finset.sum_eq_single i]
          · intro j _ hj; exact ha_other j hj
          · intro hm; exact False.elim (hm (Finset.mem_univ i))
        linarith
      ext k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · rw [ha_last, hvi_last]
      · by_cases hj : j = i
        · subst hj; simp [ha_i]
        · rw [ha_other j hj]; simp [Ne.symm hj]

private lemma exists_accept_witness_primalExOuter {q : ℕ} (hq : 2 ≤ q)
    {v : EuclideanSpace ℝ (Fin (q + 1))}
    (hv : v ∈ (primalExOuter q).extremePoints ℝ) :
    ∃ (x : EuclideanSpace ℝ (Fin q)) (z : ℝ)
      (u_dual : EuclideanSpace ℝ (Fin (q + 1))) (w : EuclideanSpace ℝ (Fin (q + 1))),
      IsOptimalP2 (mocpLift (1 : Matrix (Fin q) (Fin q) ℝ)) (primalExConstraints q hq) v x z ∧
      IsOptimalD2 (mocpLift (1 : Matrix (Fin q) (Fin q) ℝ)) (primalExConstraints q hq)
        v u_dual w ∧
      (z : EReal) = dualObj2 (mocpLift (1 : Matrix (Fin q) (Fin q) ℝ))
        (primalExConstraints q hq) v u_dual w ∧
      z ≤ 1 / ((q : ℝ) + 2) := by
  let g := primalExConstraints q hq
  let Γ := mocpLift (1 : Matrix (Fin q) (Fin q) ℝ)
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hq2_pos : (0 : ℝ) < (q : ℝ) + 2 := by positivity
  let ε : ℝ := 1 / ((q : ℝ) + 2)
  have hε_nn : 0 ≤ ε := div_nonneg zero_le_one hq2_pos.le
  let w₀ : EuclideanSpace ℝ (Fin (q + 1)) := (1 / ((q : ℝ) + 1)) • allOnes (q + 1)
  have hD2_w₀ : IsFeasibleD2 (0 : EuclideanSpace ℝ (Fin (q + 1))) w₀ := by
    refine isFeasibleD2_iff.mpr ⟨fun _ ↦ le_rfl, fun _ ↦ ?_, ?_⟩
    · simp only [w₀, PiLp.smul_apply, smul_eq_mul, allOnes_apply, mul_one]
      exact div_nonneg zero_le_one hq1_pos.le
    · simp only [w₀, PiLp.smul_apply, smul_eq_mul, allOnes_apply, mul_one, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
      push_cast; field_simp [hq1_pos.ne']
  rw [extremePoints_primalExOuter] at hv
  rcases hv with rfl | ⟨i, rfl⟩
  · have hP2_feas : IsFeasibleP2 Γ g 0 0 0 :=
      isFeasibleP2_iff.mpr ⟨zero_mem_primalEx q hq, fun _ ↦ by simp [Γ]⟩
    have hgap : ((0 : ℝ) : EReal) = dualObj2 Γ g 0 0 w₀ := by
      rw [dualObj2_def, dualObj1_allOnes_zero hq (1 / ((q : ℝ) + 1))]
      simp
    obtain ⟨hP2, hD2⟩ := isOptimalP2_and_isOptimalD2_of_eq_dualObj2 hP2_feas hD2_w₀ hgap
    exact ⟨0, 0, 0, w₀, hP2, hD2, hgap, hε_nn⟩
  · by_cases hi : i = lastIdx hq
    · subst hi
      let v := liftToZeroSum q (EuclideanSpace.single (lastIdx hq) (1 : ℝ))
      let u := primalExTopVertex q hq
      have hP2_feas : IsFeasibleP2 Γ g v u ε := by
        refine isFeasibleP2_iff.mpr ⟨primalExTopVertex_mem_cppFeasible q hq, fun k ↦ ?_⟩
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simp only [Γ, mocpLift_one_apply, liftToZeroSum_apply_last, v]
          have h1 : ∑ m : Fin q, EuclideanSpace.single (lastIdx hq) (1 : ℝ) m = 1 := by
            rw [Finset.sum_eq_single (lastIdx hq)]
            · simp
            · intro m _ hm; simp [hm]
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
          rw [h1]
          dsimp [u]
          rw [sum_primalExTopVertex]
          have heq : -(((q : ℝ) + 1) / ((q : ℝ) + 2)) = -1 + ε := by
            dsimp [ε]; field_simp [hq2_pos.ne']; ring
          exact heq.le
        · simp only [Γ, mocpLift_one_apply, liftToZeroSum_apply_castSucc, u,
            primalExTopVertex_apply, v]
          by_cases hj : j = lastIdx hq
          · subst hj
            simp only [↓reduceIte, PiLp.single_eq_same]
            have h2 : 2 / ((q : ℝ) + 2) ≤ 1 + ε := by
              dsimp [ε]; rw [div_le_iff₀ hq2_pos]; nlinarith
            exact h2
          · simp [hj, ε]
      let u_dual : EuclideanSpace ℝ (Fin (q + 1)) :=
        (2 * ε) • EuclideanSpace.single (Fin.last q) (1 : ℝ)
      let w : EuclideanSpace ℝ (Fin (q + 1)) :=
        WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
          (fun j : Fin q ↦ if j = lastIdx hq then 0 else ε) (3 * ε))
      have hw_cast : ∀ j : Fin q, w j.castSucc = if j = lastIdx hq then 0 else ε :=
        fun j ↦ by simp [w, Fin.snoc_castSucc]
      have hw_last : w (Fin.last q) = 3 * ε := by simp [w, Fin.snoc_last]
      have hD2_feas : IsFeasibleD2 u_dual w := by
        refine isFeasibleD2_iff.mpr ⟨fun j ↦ ?_, fun k ↦ ?_, ?_⟩
        · simp only [u_dual, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
          split_ifs <;> positivity
        · refine Fin.lastCases ?_ (fun j ↦ ?_) k
          · rw [hw_last]; positivity
          · rw [hw_cast]; split_ifs <;> positivity
        · rw [Fin.sum_univ_castSucc, hw_last, ← add_sum_erase_lastIdx hq (fun j ↦ w j.castSucc)]
          have herase : ∑ j ∈ Finset.univ.erase (lastIdx hq), w j.castSucc =
              ((q : ℝ) - 1) * ε := by
            rw [← sum_erase_lastIdx_const hq]
            exact Finset.sum_congr rfl fun j hj ↦ by
              simp [hw_cast, Finset.ne_of_mem_erase hj]
          rw [hw_cast]
          simp only [↓reduceIte, zero_add, herase]
          dsimp [ε]; field_simp [hq2_pos.ne']; ring
      have hlag : ∀ x' : EuclideanSpace ℝ (Fin q),
          lagrangian Γ g w u_dual x' = ((-2 * ε : ℝ) : EReal) := fun x' ↦ by
        rw [lagrangian_def]
        have hsum_u : ∑ j : Fin (q + 1), (u_dual j : EReal) * (g j x').toEReal =
            ((2 * ε * ((∑ m ∈ Finset.univ.erase (lastIdx hq), x' m) +
              (3 / 2) * x' (lastIdx hq) - 1) : ℝ) : EReal) := by
          rw [Finset.sum_eq_single (Fin.last q)]
          · simp only [u_dual, PiLp.smul_apply, smul_eq_mul, PiLp.single_eq_same, mul_one, g,
              primalExConstraints_last, WithTop.toEReal_coe, ← EReal.coe_mul]
          · intro j _ hj
            have huj : u_dual j = 0 := by simp [u_dual, hj]
            rw [huj, EReal.coe_zero, zero_mul]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        have hinner_w : ⟪w, Γ x'⟫ =
            ε * (∑ m ∈ Finset.univ.erase (lastIdx hq), x' m) -
              3 * ε * (x' (lastIdx hq) + ∑ m ∈ Finset.univ.erase (lastIdx hq), x' m) := by
          rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
          simp only [RCLike.inner_apply, conj_trivial, Γ, mocpLift_one_apply,
            liftToZeroSum_apply_castSucc, liftToZeroSum_apply_last, hw_last]
          rw [← add_sum_erase_lastIdx hq (fun m ↦ x' m * w m.castSucc),
            ← add_sum_erase_lastIdx hq x']
          have hfirst : x' (lastIdx hq) * w (lastIdx hq).castSucc = 0 := by
            simp [hw_cast]
          have herase : ∑ m ∈ Finset.univ.erase (lastIdx hq), x' m * w m.castSucc =
              ε * ∑ m ∈ Finset.univ.erase (lastIdx hq), x' m := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            simp [hw_cast, Finset.ne_of_mem_erase hm, mul_comm]
          rw [hfirst, zero_add, herase]
          ring
        rw [hsum_u, hinner_w, ← EReal.coe_add]
        congr 1; ring
      have hdual1 : dualObj1 Γ g w u_dual = ((-2 * ε : ℝ) : EReal) := by
        rw [dualObj1_def]
        simp_rw [hlag]
        exact ciInf_const
      have hgap : (ε : EReal) = dualObj2 Γ g v u_dual w := by
        rw [dualObj2_def, hdual1]
        have hwv : ⟪w, v⟫ = -3 * ε := by
          rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
          have hcast0 : ∑ j : Fin q, ⟪w j.castSucc, v j.castSucc⟫ = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              simp only [RCLike.inner_apply, conj_trivial, hw_cast, v,
                liftToZeroSum_apply_castSucc, PiLp.single_apply]
              split_ifs <;> ring
          rw [hcast0, zero_add]
          simp only [RCLike.inner_apply, conj_trivial, hw_last, v, liftToZeroSum_apply_last]
          rw [Finset.sum_eq_single (lastIdx hq)]
          · simp
          · intro m _ hm; simp [hm]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        rw [hwv, ← EReal.coe_sub]
        congr 1; ring
      obtain ⟨hP2, hD2⟩ := isOptimalP2_and_isOptimalD2_of_eq_dualObj2 hP2_feas hD2_feas hgap
      exact ⟨u, ε, u_dual, w, hP2, hD2, hgap, le_rfl⟩
    · let v := liftToZeroSum q (EuclideanSpace.single i (1 : ℝ))
      have hP2_feas : IsFeasibleP2 Γ g v (EuclideanSpace.single i (1 : ℝ)) 0 :=
        isFeasibleP2_iff.mpr ⟨single_mem_primalEx_of_ne hi,
          fun _ ↦ by simp [Γ, mocpLift_one_apply, v]⟩
      have hgap : ((0 : ℝ) : EReal) = dualObj2 Γ g v 0 w₀ := by
        rw [dualObj2_def, dualObj1_allOnes_zero hq (1 / ((q : ℝ) + 1))]
        have hwv : ⟪w₀, v⟫ = 0 := by
          simp [w₀, v, real_inner_smul_left, inner_allOnes_left]
        simp [hwv]
      obtain ⟨hP2, hD2⟩ := isOptimalP2_and_isOptimalD2_of_eq_dualObj2 hP2_feas hD2_w₀ hgap
      exact ⟨EuclideanSpace.single i 1, 0, 0, w₀, hP2, hD2, hgap, hε_nn⟩

/-- The simplified primal Benson-type algorithm (`alg:primal`) with tolerance `ε = 1 / (q + 2)`
terminates at `primalExOuter q` on the `(MOCP)` associated with `primalExConstraints q hq`. -/
theorem isPrimalBensonResult_primalEx (q : ℕ) (hq : 2 ≤ q) :
    IsPrimalBensonResult (mocpLift (1 : Matrix (Fin q) (Fin q) ℝ))
      (primalExConstraints q hq) (1 / ((q : ℝ) + 2)) (primalExOuter q) := by
  classical
  let g := primalExConstraints q hq
  let Γ := mocpLift (1 : Matrix (Fin q) (Fin q) ℝ)
  let ε : ℝ := 1 / ((q : ℝ) + 2)
  let y₀ : EuclideanSpace ℝ (Fin (q + 1)) := -EuclideanSpace.single (Fin.last q) (1 : ℝ)
  obtain ⟨xk, hP1, hy₀⟩ := exists_isOptimalP1_primalEx_init q hq
  have hcut : PrimalStep Γ g ε (upperImage {y₀}, ∅) (primalExOuter q, ∅) :=
    primalStep_cut_primalEx q hq
  have hext_fin : ((primalExOuter q).extremePoints ℝ).Finite := by
    rw [extremePoints_primalExOuter]
    exact (Set.finite_range _).insert 0
  let F : Finset (EuclideanSpace ℝ (Fin (q + 1))) := hext_fin.toFinset
  have haccept_loop : ∀ S : Finset (EuclideanSpace ℝ (Fin (q + 1))), S ⊆ F →
      Relation.ReflTransGen (PrimalStep Γ g ε)
        (primalExOuter q, (∅ : Set _)) (primalExOuter q, (S : Set _)) := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · intro _; simpa using Relation.ReflTransGen.refl
    · intro v T hvT ih hsub
      have hT_sub : T ⊆ F := (Finset.subset_insert v T).trans hsub
      have hv_F : v ∈ F := hsub (Finset.mem_insert_self v T)
      have hv_ext : v ∈ (primalExOuter q).extremePoints ℝ := hext_fin.mem_toFinset.mp hv_F
      have hv_diff : v ∈ (primalExOuter q).extremePoints ℝ \ (T : Set _) :=
        ⟨hv_ext, by simpa using hvT⟩
      obtain ⟨x, z, u_dual, w, hP2, hD2, hgap, hz⟩ :=
        exists_accept_witness_primalExOuter hq hv_ext
      have hstep : PrimalStep Γ g ε
          (primalExOuter q, (T : Set _)) (primalExOuter q, insert v (T : Set _)) :=
        PrimalStep.accept (primalExOuter q) (T : Set _) v hv_diff x z u_dual w hP2 hD2 hgap hz
      rw [Finset.coe_insert]
      exact (ih hT_sub).tail hstep
  have hsteps : Relation.ReflTransGen (PrimalStep Γ g ε)
      (upperImage {y₀}, ∅) (primalExOuter q, (F : Set _)) :=
    Relation.ReflTransGen.head hcut (haccept_loop F Finset.Subset.rfl)
  exact isPrimalBensonResult_iff.mpr ⟨xk, y₀, (F : Set _), hP1, hy₀, hsteps,
    fun v hv ↦ Finset.mem_coe.mpr (hext_fin.mem_toFinset.mpr hv)⟩

end PrimalAlgorithmExecution

/-! ### Outer approximation `Y_outer` and exact Hausdorff distance -/

section OuterProjectionAndHausdorff

/-- Projecting `primalExOuter q ∩ zeroSumHyperplane q` via `dropLast q` yields the standard unit
simplex `convexHull ℝ ({0} ∪ {e^i | i : Fin q})` in `ℝ^q`. -/
theorem dropLast_primalExOuter_inter_zeroSumHyperplane (q : ℕ) :
    dropLast q '' (primalExOuter q ∩ zeroSumHyperplane q) =
      convexHull ℝ (insert (0 : EuclideanSpace ℝ (Fin q))
        (Set.range (fun i : Fin q ↦ EuclideanSpace.single i (1 : ℝ)))) := by
  let V_std : Set (EuclideanSpace ℝ (Fin q)) :=
    insert 0 (Set.range (fun i : Fin q ↦ EuclideanSpace.single i (1 : ℝ)))
  have himg : (liftToZeroSum q).toLinearMap '' V_std =
      insert (0 : EuclideanSpace ℝ (Fin (q + 1)))
        (Set.range (fun i : Fin q ↦ liftToZeroSum q (EuclideanSpace.single i (1 : ℝ)))) := by
    ext y
    simp only [Set.mem_image, V_std, Set.mem_insert_iff, Set.mem_range,
      ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨x, rfl | ⟨i, rfl⟩, rfl⟩
      · left; simp
      · right; exact ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, Or.inl rfl, by simp⟩
      · exact ⟨EuclideanSpace.single i 1, Or.inr ⟨i, rfl⟩, rfl⟩
  have hP₁_eq : primalExOuter q =
      ((liftToZeroSum q).toLinearMap '' convexHull ℝ V_std) + nonnegOrthant (q + 1) := by
    rw [primalExOuter_def, upperImage_def, ← himg, LinearMap.image_convexHull]
  ext y
  rw [mem_dropLast_inter_zeroSumHyperplane_iff, hP₁_eq, Set.mem_add]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, r, hr, heq⟩
    rw [mem_nonnegOrthant_iff] at hr
    have hsum_r : ∑ k : Fin (q + 1), r k = 0 := by
      have h1 := sum_liftToZeroSum q y
      have h2 := sum_liftToZeroSum q x
      simp only [ContinuousLinearMap.coe_coe] at heq
      rw [← heq] at h1
      simp only [PiLp.add_apply, Finset.sum_add_distrib, h2, zero_add] at h1
      exact h1
    have hr0 : r = 0 := by
      ext k
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hr j)).mp hsum_r k (Finset.mem_univ k)
    simp only [ContinuousLinearMap.coe_coe, hr0, add_zero] at heq
    have hxy : x = y := by
      simpa using congrArg (dropLast q) heq
    rwa [← hxy]
  · intro hy
    exact ⟨liftToZeroSum q y, ⟨y, hy, rfl⟩, 0, zero_mem_nonnegOrthant (q + 1), add_zero _⟩

/-- The Euclidean distance between the standard vertex `e^q` and `primalExTopVertex q hq` equals
`(1 / (q + 2)) * √(q^2 + q - 1)`. -/
theorem dist_single_lastIdx_primalExTopVertex (q : ℕ) (hq : 2 ≤ q) :
    dist (EuclideanSpace.single (lastIdx hq) (1 : ℝ)) (primalExTopVertex q hq) =
      (1 / ((q : ℝ) + 2)) * √((q : ℝ) ^ 2 + q - 1) := by
  let ε : ℝ := 1 / ((q : ℝ) + 2)
  let e_last := EuclideanSpace.single (lastIdx hq) (1 : ℝ)
  let u := primalExTopVertex q hq
  have hq2_pos : (0 : ℝ) < (q : ℝ) + 2 := by positivity
  have hε_nn : 0 ≤ ε := div_nonneg zero_le_one hq2_pos.le
  have hrad_nn : 0 ≤ (q : ℝ) ^ 2 + q - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  rw [dist_eq_norm']
  have hsq : ‖u - e_last‖ ^ 2 = (ε * √((q : ℝ) ^ 2 + q - 1)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hrad_nn,
      ← add_sum_erase_lastIdx hq (fun i ↦ ‖(u - e_last) i‖ ^ 2)]
    have hlast_sq : ‖(u - e_last) (lastIdx hq)‖ ^ 2 = ((q : ℝ) * ε) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      simp only [PiLp.sub_apply, u, primalExTopVertex_apply, ↓reduceIte, e_last,
        PiLp.single_eq_same]
      dsimp [ε]; field_simp [hq2_pos.ne']; ring
    have herase_sq : ∑ i ∈ Finset.univ.erase (lastIdx hq), ‖(u - e_last) i‖ ^ 2 =
        ((q : ℝ) - 1) * ε ^ 2 := by
      rw [← sum_erase_lastIdx_const hq]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne := Finset.ne_of_mem_erase hi
      rw [Real.norm_eq_abs, sq_abs]
      simp [PiLp.sub_apply, u, hne, e_last, ε]
    rw [hlast_sq, herase_sq]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hε_nn (Real.sqrt_nonneg _))).mp hsq

private lemma inner_topVertex_sub_single_nonneg {q : ℕ} (hq : 2 ≤ q)
    {x : EuclideanSpace ℝ (Fin q)} (hx : x ∈ cppFeasible (primalExConstraints q hq)) :
    0 ≤ ⟪primalExTopVertex q hq - EuclideanSpace.single (lastIdx hq) (1 : ℝ),
          x - primalExTopVertex q hq⟫ := by
  let ε : ℝ := 1 / ((q : ℝ) + 2)
  let e_last := EuclideanSpace.single (lastIdx hq) (1 : ℝ)
  let u := primalExTopVertex q hq
  have hq2_pos : (0 : ℝ) < (q : ℝ) + 2 := by positivity
  have hε_nn : 0 ≤ ε := div_nonneg zero_le_one hq2_pos.le
  rw [cppFeasible_primalExConstraints] at hx
  rcases hx with ⟨_, hx_le2, hx_sum⟩
  let S_x : ℝ := ∑ i ∈ Finset.univ.erase (lastIdx hq), x i
  have hS_lb : ((q : ℝ) - 1) * (x (lastIdx hq) / 2) ≤ S_x := by
    rw [← sum_erase_lastIdx_const hq]
    exact Finset.sum_le_sum fun i hi ↦ by linarith [hx_le2 i (Finset.ne_of_mem_erase hi)]
  have hx_last_ub : x (lastIdx hq) ≤ 2 * ε := by
    have h1 : ((q : ℝ) + 2) * (x (lastIdx hq) / 2) ≤ 1 := by linarith
    have h2 : ((q : ℝ) + 2) * ε = 1 := by dsimp [ε]; field_simp [hq2_pos.ne']
    have h3 : ((q : ℝ) + 2) * (x (lastIdx hq) / 2) ≤ ((q : ℝ) + 2) * ε := h1.trans_eq h2.symm
    have h4 : x (lastIdx hq) / 2 ≤ ε := le_of_mul_le_mul_left h3 hq2_pos
    linarith
  rw [PiLp.inner_apply, ← add_sum_erase_lastIdx hq]
  have hlast_term : ⟪(u - e_last) (lastIdx hq), (x - u) (lastIdx hq)⟫ =
      (-(q : ℝ) * ε) * (x (lastIdx hq) - 2 * ε) := by
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, u, primalExTopVertex_apply,
      ↓reduceIte, e_last, PiLp.single_eq_same]
    have hdiff : 2 / ((q : ℝ) + 2) - 1 = -(q : ℝ) * ε := by
      dsimp [ε]; field_simp [hq2_pos.ne']; ring
    rw [hdiff]; dsimp [ε]; ring
  have herase_term : ∑ i ∈ Finset.univ.erase (lastIdx hq), ⟪(u - e_last) i, (x - u) i⟫ =
      ε * (S_x - ((q : ℝ) - 1) * ε) := by
    have hcongr : ∑ i ∈ Finset.univ.erase (lastIdx hq), ⟪(u - e_last) i, (x - u) i⟫ =
        ∑ i ∈ Finset.univ.erase (lastIdx hq), ε * (x i - ε) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hne := Finset.ne_of_mem_erase hi
        simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, u, primalExTopVertex_apply,
          hne, ↓reduceIte, e_last, PiLp.single_apply, ε]
        ring
    rw [hcongr, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_erase_lastIdx_const hq]
  rw [hlast_term, herase_term]
  have hcore : 0 ≤ S_x - (q : ℝ) * x (lastIdx hq) + ((q : ℝ) + 1) * ε := by
    have hq_pos : (0 : ℝ) ≤ (q : ℝ) + 1 := by positivity
    have h5 : 0 ≤ ((q : ℝ) + 1) * (ε - x (lastIdx hq) / 2) :=
      mul_nonneg hq_pos (by linarith)
    linarith
  have hid : (-(q : ℝ) * ε) * (x (lastIdx hq) - 2 * ε) + ε * (S_x - ((q : ℝ) - 1) * ε) =
      ε * (S_x - (q : ℝ) * x (lastIdx hq) + ((q : ℝ) + 1) * ε) := by ring
  rw [hid]
  exact mul_nonneg hε_nn hcore

/-- Exact Hausdorff distance `d_H(Y_outer, Y) = (1 / (q + 2)) * √(q^2 + q - 1)` between the outer
approximation `Y_outer = dropLast q '' (primalExOuter q ∩ zeroSumHyperplane q)` and the target
simplex `Y = cppImage 1 (primalExConstraints q hq)`. -/
theorem hausdorffDist_primalEx (q : ℕ) (hq : 2 ≤ q) :
    let Y_outer := dropLast q '' (primalExOuter q ∩ zeroSumHyperplane q)
    Metric.hausdorffDist Y_outer
      (cppImage (1 : Matrix (Fin q) (Fin q) ℝ) (primalExConstraints q hq)) =
      (1 / ((q : ℝ) + 2)) * √((q : ℝ) ^ 2 + q - 1) := by
  intro Y_outer
  let g := primalExConstraints q hq
  let G : Matrix (Fin q) (Fin q) ℝ := 1
  let ε : ℝ := 1 / ((q : ℝ) + 2)
  have hε_pos : 0 < ε := div_pos zero_lt_one (by positivity)
  have hX : Convex.IsConvexBody (cppFeasible g) := isConvexBody_primalExConstraints q hq
  have hres : IsPrimalBensonResult (mocpLift G) g ε (primalExOuter q) :=
    isPrimalBensonResult_primalEx q hq
  have hle : Metric.hausdorffDist Y_outer (cppImage G g) ≤ ε * √((q : ℝ) ^ 2 + q - 1) :=
    (prop_primaldis (by omega) hX hε_pos hres).2
  let e_last := EuclideanSpace.single (lastIdx hq) (1 : ℝ)
  let u := primalExTopVertex q hq
  have hYouter_eq : Y_outer = convexHull ℝ (insert (0 : EuclideanSpace ℝ (Fin q))
      (Set.range (fun i : Fin q ↦ EuclideanSpace.single i (1 : ℝ)))) :=
    dropLast_primalExOuter_inter_zeroSumHyperplane q
  have he_mem : e_last ∈ Y_outer := by
    rw [hYouter_eq]
    exact subset_convexHull ℝ _ (Set.mem_insert_of_mem 0 ⟨lastIdx hq, rfl⟩)
  have hY_eq : cppImage G g = cppFeasible g := (cppImage_one_primalExConstraints q hq).2
  have hY_ne : (cppImage G g).Nonempty := hY_eq ▸ hX.nonempty
  have hed_ne_top : Metric.hausdorffEDist Y_outer (cppImage G g) ≠ ⊤ := by
    have hcomp_outer : IsCompact Y_outer := by
      rw [hYouter_eq]
      exact ((Set.finite_range _).insert 0).isCompact_convexHull (𝕜 := ℝ)
    have hcomp_Y : IsCompact (cppImage G g) := hY_eq ▸ hX.isCompact
    have hed_le := Metric.hausdorffEDist_le_ediam ⟨e_last, he_mem⟩ hY_ne
    exact ne_top_of_le_ne_top (hcomp_outer.union hcomp_Y).isBounded.ediam_ne_top hed_le
  have hge : ε * √((q : ℝ) ^ 2 + q - 1) ≤ Metric.hausdorffDist Y_outer (cppImage G g) := by
    refine le_hausdorffDist_of_mem_forall_le he_mem hY_ne hed_ne_top fun x hx ↦ ?_
    rw [hY_eq] at hx
    have hvi := inner_topVertex_sub_single_nonneg hq hx
    have hvi_comm : 0 ≤ ⟪x - u, u - e_last⟫ := by rwa [real_inner_comm]
    have hdecomp : x - e_last = (x - u) + (u - e_last) := by abel
    have hsq_le : ‖u - e_last‖ ^ 2 ≤ ‖x - e_last‖ ^ 2 := by
      rw [hdecomp, norm_add_sq_real]
      have hnn : 0 ≤ ‖x - u‖ ^ 2 := sq_nonneg _
      linarith
    have hnorm_le : ‖u - e_last‖ ≤ dist e_last x := by
      rw [dist_eq_norm']
      exact le_of_sq_le_sq hsq_le (norm_nonneg _)
    have hdist_u : ‖u - e_last‖ = ε * √((q : ℝ) ^ 2 + q - 1) := by
      rw [← dist_eq_norm']
      exact dist_single_lastIdx_primalExTopVertex q hq
    exact hdist_u.symm.le.trans hnorm_le
  exact le_antisymm hle hge

/-- Complete summary of the primal tightness construction for every dimension `2 ≤ q`: with
tolerance `ε = 1 / (q + 2)`, the primal Benson-type algorithm on `(MOCP)` terminates at
`P₁ = primalExOuter q`, projects onto the standard unit simplex `Y_outer`, and attains the exact
worst-case Hausdorff error `d_H(Y_outer, Y) = ‖e^q - u‖ = (1 / (q + 2)) * √(q^2 + q - 1)`. -/
theorem ex_p {q : ℕ} (hq : 2 ≤ q) :
    let ε : ℝ := 1 / ((q : ℝ) + 2)
    let g := primalExConstraints q hq
    let G : Matrix (Fin q) (Fin q) ℝ := 1
    let u := primalExTopVertex q hq
    let P₁ := primalExOuter q
    let Y_outer := dropLast q '' (P₁ ∩ zeroSumHyperplane q)
    IsPrimalBensonResult (mocpLift G) g ε P₁ ∧
      Y_outer = convexHull ℝ (insert (0 : EuclideanSpace ℝ (Fin q))
        (Set.range (fun i : Fin q ↦ EuclideanSpace.single i (1 : ℝ)))) ∧
      dist (EuclideanSpace.single (lastIdx hq) (1 : ℝ)) u = ε * √((q : ℝ) ^ 2 + q - 1) ∧
      Metric.hausdorffDist Y_outer (cppImage G g) = ε * √((q : ℝ) ^ 2 + q - 1) :=
  ⟨isPrimalBensonResult_primalEx q hq,
    dropLast_primalExOuter_inter_zeroSumHyperplane q,
    dist_single_lastIdx_primalExTopVertex q hq,
    hausdorffDist_primalEx q hq⟩

end OuterProjectionAndHausdorff

end Papers.arxiv_2103_06613
