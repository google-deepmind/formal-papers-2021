/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Dubois-Taine, Sharan Vaswani, Reza
   Babanezhad, Mark Schmidt, Simon Lacoste-Julien, "SVRG Meets AdaGrad: Painless Variance
   Reduction", arXiv:2102.09645 (v2), https://arxiv.org/abs/2102.09645. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09645.HelperLemmas

/-!
# Convergence of Fixed-Loop and Multi-Stage AdaSVRG

Formalization of feasibility preservation, single-outer-loop convergence
(`lemma:adasvrg-outerloop`, `lemma:adasvrg-outerloop-general`), multi-outer-loop convergence
(`apdx:prop:adasvrg`, `thm:adasvrg-main`, `thm:adasvrg-main-general`), fixed-size complexity
corollary, and multi-stage doubling AdaSVRG (`thm:adasvrg-doubling`) from Section 3 and
Appendices C–G (`AdaSVRG.tex`, `Proofs-AdaSVRG.tex`) of *SVRG Meets AdaGrad: Painless Variance
Reduction* (`arXiv:2102.09645v2`).

## Main declarations

* `Papers.arxiv_2102_09645.adaRhoRange`, `adaRhoPrimeRange`: step-size-range rate constants.
* `Papers.arxiv_2102_09645.adaSVRGInnerScalar_mem`, `adaSVRGInnerMatrix_mem`,
  `adaSVRGOuter_mem`, `adaSVRGOuterSeq_mem`, `adaSVRGAvg_mem`, `multiStageSeq_mem`,
  `multiStageAdaSVRG_mem`: feasibility preservation on closed convex `X`.
* `Papers.arxiv_2102_09645.lemma_adasvrg_outerloop_scalar`,
  `lemma_adasvrg_outerloop_matrix`: single outer-loop bounds (`lemma:adasvrg-outerloop`,
  `lemma:adasvrg-outerloop-general`, with the repaired `ρ'` factor from `Proofs-AdaSVRG.tex`).
* `Papers.arxiv_2102_09645.apdx_prop_adasvrg_scalar`, `apdx_prop_adasvrg_matrix_sharp`,
  `apdx_prop_adasvrg_matrix`: fixed-inner-loop multi-outer-loop bounds (`apdx:prop:adasvrg`).
* `Papers.arxiv_2102_09645.thm_adasvrg_main_scalar`, `thm_adasvrg_main_matrix`,
  `cor_adasvrg_main_complexity_scalar`, `cor_adasvrg_main_complexity_matrix`: main `m = n` rates
  and complexity corollaries (`thm:adasvrg-main`, `thm:adasvrg-main-general`).
* `Papers.arxiv_2102_09645.thm_adasvrg_doubling_scalar`, `thm_adasvrg_doubling_matrix`:
  multi-stage doubling AdaSVRG suboptimality and gradient complexity (`thm:adasvrg-doubling`).
-/

public section

noncomputable section

open MeasureTheory Set PaperLib
open scoped ENNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2102_09645

/-! ### Step-Size-Range Rate Constants -/

/-- Step-size-range convergence constant `ρ = (D^2 / η_min + 2 * η_max) * √L_max` for scalar
AdaSVRG. -/
def adaRhoRange (D ηMin ηMax Lmax : ℝ) : ℝ :=
  (D ^ 2 / ηMin + 2 * ηMax) * Real.sqrt Lmax

/-- Defining formula for `adaRhoRange`. -/
theorem adaRhoRange_def (D ηMin ηMax Lmax : ℝ) :
    adaRhoRange D ηMin ηMax Lmax = (D ^ 2 / ηMin + 2 * ηMax) * Real.sqrt Lmax := by rfl

/-- Step-size-range convergence constant `ρ' = (D^2 / η_min + 2 * η_max) * √(d * L_max)` for
diagonal and full-matrix AdaSVRG. -/
def adaRhoPrimeRange (D ηMin ηMax : ℝ) (d : ℕ) (Lmax : ℝ) : ℝ :=
  (D ^ 2 / ηMin + 2 * ηMax) * Real.sqrt ((d : ℝ) * Lmax)

/-- Defining formula for `adaRhoPrimeRange`. -/
theorem adaRhoPrimeRange_def (D ηMin ηMax : ℝ) (d : ℕ) (Lmax : ℝ) :
    adaRhoPrimeRange D ηMin ηMax d Lmax =
      (D ^ 2 / ηMin + 2 * ηMax) * Real.sqrt ((d : ℝ) * Lmax) := by rfl

/-- Nonnegativity of `adaRhoRange`. -/
theorem adaRhoRange_nonneg {D ηMin ηMax Lmax : ℝ} (hηMin : 0 < ηMin) (hη : ηMin ≤ ηMax) :
    0 ≤ adaRhoRange D ηMin ηMax Lmax := by
  have hηMax : 0 < ηMax := hηMin.trans_le hη
  rw [adaRhoRange_def]; positivity

/-- Nonnegativity of `adaRhoPrimeRange`. -/
theorem adaRhoPrimeRange_nonneg {D ηMin ηMax : ℝ} (hηMin : 0 < ηMin) (hη : ηMin ≤ ηMax)
    (d : ℕ) (Lmax : ℝ) : 0 ≤ adaRhoPrimeRange D ηMin ηMax d Lmax := by
  have hηMax : 0 < ηMax := hηMin.trans_le hη
  rw [adaRhoPrimeRange_def]; positivity

/-- Positivity of `adaRhoRange` when `0 < ηMin ≤ ηMax` and `0 < Lmax`. -/
theorem adaRhoRange_pos {D ηMin ηMax Lmax : ℝ} (hηMin : 0 < ηMin) (hη : ηMin ≤ ηMax)
    (hL : 0 < Lmax) : 0 < adaRhoRange D ηMin ηMax Lmax := by
  have hηMax : 0 < ηMax := hηMin.trans_le hη
  rw [adaRhoRange_def]; positivity

/-- Positivity of `adaRhoPrimeRange` when `0 < d`, `0 < ηMin ≤ ηMax`, and `0 < Lmax`. -/
theorem adaRhoPrimeRange_pos {D ηMin ηMax : ℝ} {d : ℕ} (hd : 0 < d) (hηMin : 0 < ηMin)
    (hη : ηMin ≤ ηMax) {Lmax : ℝ} (hL : 0 < Lmax) :
    0 < adaRhoPrimeRange D ηMin ηMax d Lmax := by
  have hηMax : 0 < ηMax := hηMin.trans_le hη
  rw [adaRhoPrimeRange_def]; positivity

/-- Monotonicity bound `adaRho D η Lmax ≤ adaRhoRange D ηMin ηMax Lmax` for `η ∈ [ηMin, ηMax]`. -/
theorem adaRho_le_adaRhoRange {D η ηMin ηMax Lmax : ℝ} (hηMin : 0 < ηMin)
    (hη : η ∈ Icc ηMin ηMax) : adaRho D η Lmax ≤ adaRhoRange D ηMin ηMax Lmax := by
  rw [adaRho_def, adaRhoRange_def]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (div_le_div_of_nonneg_left (sq_nonneg D) hηMin hη.1) (by linarith [hη.2]))
    (Real.sqrt_nonneg _)

/-- Monotonicity bound `adaRhoPrime D η d Lmax ≤ adaRhoPrimeRange D ηMin ηMax d Lmax` for
`η ∈ [ηMin, ηMax]`. -/
theorem adaRhoPrime_le_adaRhoPrimeRange {D η ηMin ηMax : ℝ} (hηMin : 0 < ηMin)
    (hη : η ∈ Icc ηMin ηMax) (d : ℕ) (Lmax : ℝ) :
    adaRhoPrime D η d Lmax ≤ adaRhoPrimeRange D ηMin ηMax d Lmax := by
  rw [adaRhoPrime_def, adaRhoPrimeRange_def]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (div_le_div_of_nonneg_left (sq_nonneg D) hηMin hη.1) (by linarith [hη.2]))
    (Real.sqrt_nonneg _)

/-! ### Feasibility Preservation -/

/-- Scalar AdaSVRG inner iterates remain in `X`. -/
theorem adaSVRGInnerScalar_mem {d n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ X) (ω : Fin m → Fin n) :
    ∀ t ≤ m, (adaSVRGInnerScalar X g η w ω t).1 ∈ X := by
  intro t ht
  induction t with
  | zero => simpa using hw
  | succ t _ =>
    rw [adaSVRGInnerScalar_succ_of_lt _ _ _ _ _ ht, scalarAdaStep_def]
    exact Optimization.convexProj_mem ⟨w, hw⟩ hXcl hXconv _

/-- Matrix/diagonal AdaSVRG inner iterates remain in `X` and maintain positive definite
accumulators when `0 < δ`. -/
theorem adaSVRGInnerMatrix_mem {d n m : ℕ} (full : Bool) {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) {δ : ℝ} (hδ : 0 < δ) {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ X)
    (ω : Fin m → Fin n) :
    ∀ t ≤ m, (adaSVRGInnerMatrix full X g η δ w ω t).1 ∈ X ∧
      (adaSVRGInnerMatrix full X g η δ w ω t).2.PosDef := by
  intro t ht
  induction t with
  | zero => rw [adaSVRGInnerMatrix_zero]; exact ⟨hw, Matrix.PosDef.one.smul hδ⟩
  | succ t ih =>
    have htm : t < m := ht
    have ih' := ih htm.le
    set st := adaSVRGInnerMatrix full X g η δ w ω t
    set Gnext := st.2 + adaOuterProd full (svrgGrad g w st.1 (ω ⟨t, htm⟩))
    rw [adaSVRGInnerMatrix_succ_of_lt _ _ _ _ _ _ _ htm, matrixAdaStep_def]
    have hGnext : Gnext.PosDef := by
      dsimp only [Gnext]; rw [add_comm]
      exact Matrix.PosDef.posSemidef_add (posSemidef_adaOuterProd full _) ih'.2
    have hAnext : (CFC.sqrt Gnext).PosDef := by rw [CFC.sqrt_eq_rpow]; exact hGnext.rpow_posDef _
    exact ⟨Optimization.weightedProj_mem ⟨w, hw⟩ hXcl hXconv hAnext _, hGnext⟩

private lemma convex_fin_avg_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}
    (hXconv : Convex ℝ X) {k : ℕ} (hk : 0 < k) {x : Fin k → E} (hx : ∀ j, x j ∈ X) :
    (k : ℝ)⁻¹ • ∑ j : Fin k, x j ∈ X := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hsum_w : ∑ _j : Fin k, (k : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hk_pos.ne']
  rw [Finset.smul_sum]
  exact hXconv.sum_mem (fun _ _ ↦ inv_nonneg.2 hk_pos.le) hsum_w (fun j _ ↦ hx j)

/-- Single outer-loop AdaSVRG output remains in `X`. -/
theorem adaSVRGOuter_mem {d n m : ℕ} (v : AdaVariant) {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η δ : ℝ) (hδ : v ≠ .scalar → 0 < δ) {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ X)
    (ω : Fin m → Fin n) :
    adaSVRGOuter v X g η δ w ω ∈ X := by
  by_cases hm : m = 0
  · subst hm; simp [hw]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    rw [adaSVRGOuter_def, ite_eq_right_iff.2 (fun h ↦ absurd h hm)]
    cases v with
    | scalar =>
      exact convex_fin_avg_mem hXconv hm_pos fun t ↦
        adaSVRGInnerScalar_mem hXcl hXconv g η hw ω t.1 t.2.le
    | diag =>
      exact convex_fin_avg_mem hXconv hm_pos fun t ↦
        (adaSVRGInnerMatrix_mem false hXcl hXconv g η (hδ (by decide)) hw ω t.1 t.2.le).1
    | full =>
      exact convex_fin_avg_mem hXconv hm_pos fun t ↦
        (adaSVRGInnerMatrix_mem true hXcl hXconv g η (hδ (by decide)) hw ω t.1 t.2.le).1

/-- All outer-loop snapshots `w_k` of AdaSVRG remain in `X`. -/
theorem adaSVRGOuterSeq_mem {d n K m : ℕ} (v : AdaVariant) {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (δ : ℝ) (hδ : v ≠ .scalar → 0 < δ)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X) (ω : Fin K → Fin m → Fin n) :
    ∀ k ≤ K, adaSVRGOuterSeq v X g η δ w₀ ω k ∈ X := by
  intro k hk
  induction k with
  | zero => simpa using hw₀
  | succ k ih =>
    have hkK : k < K := hk
    rw [adaSVRGOuterSeq_succ_of_lt _ _ _ _ _ _ _ hkK]
    exact adaSVRGOuter_mem v hXcl hXconv g (η k) δ hδ (ih hkK.le) _

/-- Averaged AdaSVRG output `w̄_K` remains in `X` when `0 < K`. -/
theorem adaSVRGAvg_mem {d n K m : ℕ} (v : AdaVariant) {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (δ : ℝ) (hδ : v ≠ .scalar → 0 < δ) (hK : 0 < K)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X) (ω : Fin K → Fin m → Fin n) :
    adaSVRGAvg v X g η δ w₀ ω ∈ X := by
  rw [adaSVRGAvg_def]
  exact convex_fin_avg_mem hXconv hK fun k ↦
    adaSVRGOuterSeq_mem v hXcl hXconv g η δ hδ hw₀ ω (k.1 + 1) k.2

/-- All stage outputs `w̄^i` of multi-stage AdaSVRG remain in `X` when `0 < K`. -/
theorem multiStageSeq_mem {d n K I : ℕ} (v : AdaVariant) {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℕ → ℝ) (δ : ℝ) (hδ : v ≠ .scalar → 0 < δ) (hK : 0 < K)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X)
    (ω : (i : Fin I) → Fin K → Fin (multiStageInnerLen i.1) → Fin n) :
    ∀ i ≤ I, multiStageSeq v X g η δ w₀ ω i ∈ X := by
  intro i hi
  induction i with
  | zero => simpa using hw₀
  | succ i ih =>
    have hiI : i < I := hi
    rw [multiStageSeq_succ_of_lt _ _ _ _ _ _ _ hiI]
    exact adaSVRGAvg_mem v hXcl hXconv g (η i) δ hδ hK (ih hiI.le) _

/-- Final output `w̄^I` of multi-stage AdaSVRG remains in `X` when `0 < K`. -/
theorem multiStageAdaSVRG_mem {d n K I : ℕ} (v : AdaVariant)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℕ → ℝ) (δ : ℝ) (hδ : v ≠ .scalar → 0 < δ) (hK : 0 < K)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X)
    (ω : (i : Fin I) → Fin K → Fin (multiStageInnerLen i.1) → Fin n) :
    multiStageAdaSVRG v X g η δ w₀ ω ∈ X := by
  rw [multiStageAdaSVRG_def]
  exact multiStageSeq_mem v hXcl hXconv g η δ hδ hK hw₀ ω I le_rfl

/-! ### Single Outer-Loop Convergence (`lemma:adasvrg-outerloop`,
`lemma:adasvrg-outerloop-general`) -/

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h3 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have h4 : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
  nlinarith

private def adaInnerPoint {d n m : ℕ} (v : AdaVariant) (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η δ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : Fin m → Fin n) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  match v with
  | .scalar => (adaSVRGInnerScalar X g η w ω t).1
  | .diag => (adaSVRGInnerMatrix false X g η δ w ω t).1
  | .full => (adaSVRGInnerMatrix true X g η δ w ω t).1

private lemma adaInnerPoint_update_of_le {d n m : ℕ} (v : AdaVariant)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η δ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : Fin m → Fin n) (j : Fin m) (i : Fin n)
    {r : ℕ} (hr : r ≤ j.1) :
    adaInnerPoint v X g η δ w (Function.update ω j i) r =
      adaInnerPoint v X g η δ w ω r := by
  cases v <;> simp only [adaInnerPoint]
  · rw [adaSVRGInnerScalar_update_of_le _ _ _ _ _ _ _ r hr]
  · rw [adaSVRGInnerMatrix_update_of_le _ _ _ _ _ _ _ _ _ r hr]
  · rw [adaSVRGInnerMatrix_update_of_le _ _ _ _ _ _ _ _ _ r hr]

private lemma adaSVRGOuter_eq_avg_adaInnerPoint {d n m : ℕ} (hm : 0 < m) (v : AdaVariant)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η δ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : Fin m → Fin n) :
    adaSVRGOuter v X g η δ w ω =
      (m : ℝ)⁻¹ • ∑ t : Fin m, adaInnerPoint v X g η δ w ω t.1 := by
  rw [adaSVRGOuter_def, ite_eq_right_iff.2 (fun h ↦ absurd h hm.ne')]
  cases v <;> rfl

private lemma integral_unif_sum {α ι : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset ι) (F : ι → α → ℝ) :
    ∫ ω, (∑ i ∈ s, F i ω) ∂(unifMeasure α) = ∑ i ∈ s, ∫ ω, F i ω ∂(unifMeasure α) := by
  simp_rw [integral_unifMeasure_eq_avg, Finset.mul_sum]
  exact Finset.sum_comm

private lemma adaInnerPoint_inner_sum_le {d n m : ℕ} (v : AdaVariant)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ X)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {η : ℝ} (hη : 0 < η) (δ : ℝ) (hδ : v ≠ .scalar → 0 < δ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ X) (ω : Fin m → Fin n) :
    let a' : ℝ :=
      if v = .scalar then (1 / 2 : ℝ) * (D ^ 2 / η + 2 * η)
      else (1 / 2 : ℝ) * (D ^ 2 / η + 2 * η) * Real.sqrt (d : ℝ)
    let b : ℝ := if v = .scalar then 0 else (d : ℝ) * δ
    ∑ t : Fin m, ⟪svrgGrad g w (adaInnerPoint v X g η δ w ω t.1) (ω t),
        adaInnerPoint v X g η δ w ω t.1 - wStar⟫ ≤
      a' * Real.sqrt (∑ t : Fin m,
        ‖svrgGrad g w (adaInnerPoint v X g η δ w ω t.1) (ω t)‖ ^ 2 + b) := by
  intro a' b
  let xPt : ℕ → EuclideanSpace ℝ (Fin d) := adaInnerPoint v X g η δ w ω
  let gVec : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦
    if ht : t < m then svrgGrad g w (xPt t) (ω ⟨t, ht⟩) else 0
  have hsum1 : ∑ t : Fin m, ⟪svrgGrad g w (xPt t.1) (ω t), xPt t.1 - wStar⟫ =
      ∑ t ∈ Finset.range m, ⟪gVec t, xPt t - wStar⟫ := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [gVec, t.2]
  have hsum2 : ∑ t : Fin m, ‖svrgGrad g w (xPt t.1) (ω t)‖ ^ 2 =
      ∑ t ∈ Finset.range m, ‖gVec t‖ ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [gVec, t.2]
  rw [hsum1, hsum2]
  cases v with
  | scalar =>
    have htraj := scalarAdaTrajectory_inner_sum_le hXcl hXconv hdiam hwStar hη gVec
      (adaSVRGInnerScalar X g η w ω) (by simpa using hw) (by simp) fun t ht ↦ by
        rw [adaSVRGInnerScalar_succ_of_lt _ _ _ _ _ ht]
        simp [gVec, ht, xPt, adaInnerPoint]
    simpa [a', b, xPt, adaInnerPoint] using htraj.2.2.2
  | diag =>
    have htraj := matrixAdaTrajectory_inner_sum_le false hXcl hXconv hdiam hwStar hη
      (hδ (by decide)) gVec (adaSVRGInnerMatrix false X g η δ w ω)
      (by simpa using hw) (by simp) fun t ht ↦ by
        rw [adaSVRGInnerMatrix_succ_of_lt _ _ _ _ _ _ _ ht]
        simp [gVec, ht, xPt, adaInnerPoint]
    simpa [a', b, xPt, adaInnerPoint, mul_assoc] using htraj.2.2.2
  | full =>
    have htraj := matrixAdaTrajectory_inner_sum_le true hXcl hXconv hdiam hwStar hη
      (hδ (by decide)) gVec (adaSVRGInnerMatrix true X g η δ w ω)
      (by simpa using hw) (by simp) fun t ht ↦ by
        rw [adaSVRGInnerMatrix_succ_of_lt _ _ _ _ _ _ _ ht]
        simp [gVec, ht, xPt, adaInnerPoint]
    simpa [a', b, xPt, adaInnerPoint, mul_assoc] using htraj.2.2.2

private lemma adaSVRG_outerloop_core {d n m : ℕ} (hn : 0 < n) (hm : 0 < m) (v : AdaVariant)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η δ : ℝ} (hη : 0 < η) (hδ : v ≠ .scalar → 0 < δ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ X) :
    let τ : ℝ := if v = .scalar then adaRho D η Lmax else adaRhoPrime D η d Lmax
    let b : ℝ := if v = .scalar then 0 else (d : ℝ) * δ
    let fObj := TauCeti.finiteSumObj f
    ∫ ω : Fin m → Fin n, (fObj (adaSVRGOuter v X g η δ w ω) - fObj wStar)
        ∂(unifMeasure (Fin m → Fin n)) ≤
      (τ ^ 2 + τ * Real.sqrt (b / (4 * Lmax))) / m +
        τ * Real.sqrt (fObj w - fObj wStar) / Real.sqrt m := by
  intro τ b fObj
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin m → Fin n) := inferInstance
  have : IsProbabilityMeasure (unifMeasure (Fin m → Fin n)) :=
    isProbabilityMeasure_unifMeasure _
  let μ : Measure (Fin m → Fin n) := unifMeasure (Fin m → Fin n)
  let a' : ℝ :=
    if v = .scalar then (1 / 2 : ℝ) * (D ^ 2 / η + 2 * η)
    else (1 / 2 : ℝ) * (D ^ 2 / η + 2 * η) * Real.sqrt (d : ℝ)
  have hb_nn : 0 ≤ b := by
    by_cases hv : v = .scalar <;> simp only [b, hv, ↓reduceIte]
    · exact le_rfl
    · have := hδ hv; positivity
  have ha'_nn : 0 ≤ a' := by
    have hD : 0 ≤ D := (norm_nonneg (wStar - wStar)).trans (hdiam wStar hwStar wStar hwStar)
    by_cases hv : v = .scalar <;> simp only [a', hv, ↓reduceIte] <;> positivity
  have h4 : Real.sqrt (4 * Lmax) = 2 * Real.sqrt Lmax := by
    rw [show (4 : ℝ) * Lmax = 2 ^ 2 * Lmax by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hτ_eq : τ = a' * Real.sqrt (4 * Lmax) := by
    by_cases hv : v = .scalar <;>
      simp only [τ, a', hv, ↓reduceIte, adaRho_def, adaRhoPrime_def, h4]
    · ring
    · rw [Real.sqrt_mul (Nat.cast_nonneg d) Lmax]; ring
  have hτ_nn : 0 ≤ τ := by rw [hτ_eq]; positivity
  have hF_conv : ConvexOn ℝ univ fObj := TauCeti.convexOn_finiteSumObj hconv
  have hF_smooth : TauCeti.HasLipschitzGrad Lmax fObj (TauCeti.finiteSumGrad g) :=
    TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth
  let xPt : (Fin m → Fin n) → ℕ → EuclideanSpace ℝ (Fin d) :=
    fun ω t ↦ adaInnerPoint v X g η δ w ω t
  have hstep_inner : ∀ t : Fin m,
      ∫ ω, (fObj (xPt ω t.1) - fObj wStar) ∂μ ≤
        ∫ ω, ⟪svrgGrad g w (xPt ω t.1) (ω t), xPt ω t.1 - wStar⟫ ∂μ := by
    intro t
    have heq := integral_unifMeasure_step_eq (fun ω ↦ xPt ω t.1) t
      (fun ω i ↦ adaInnerPoint_update_of_le v X g η δ w ω t i le_rfl)
      (fun x i ↦ ⟪svrgGrad g w x i, x - wStar⟫)
    rw [heq]
    refine MeasureTheory.integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ ?_
    simp only [Fintype.card_fin]
    have havg : (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪svrgGrad g w (xPt ω t.1) i, xPt ω t.1 - wStar⟫ =
        ⟪TauCeti.finiteSumGrad g (xPt ω t.1), xPt ω t.1 - wStar⟫ := by
      rw [← sum_inner, ← real_inner_smul_left]; congr 1
      simp_rw [svrgGrad_def]; exact TauCeti.katyushaGradEst_avg_eq hn g w (xPt ω t.1)
    rw [havg]
    have htan := hF_conv.add_inner_le_of_hasFDerivAt (hF_smooth.hasFDerivAt (xPt ω t.1)) wStar
    have hneg : ⟪TauCeti.finiteSumGrad g (xPt ω t.1), wStar - xPt ω t.1⟫ =
        -⟪TauCeti.finiteSumGrad g (xPt ω t.1), xPt ω t.1 - wStar⟫ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  let SE : ℝ := ∑ t : Fin m, ∫ ω, (fObj (xPt ω t.1) - fObj wStar) ∂μ
  have hSE_nn : 0 ≤ SE := Finset.sum_nonneg fun t _ ↦
    integral_nonneg fun ω ↦ sub_nonneg.2 (hmin (Set.mem_univ _))
  have hSE_le_sum : SE ≤
      ∫ ω, (∑ t : Fin m, ⟪svrgGrad g w (xPt ω t.1) (ω t), xPt ω t.1 - wStar⟫) ∂μ :=
    (Finset.sum_le_sum fun t _ ↦ hstep_inner t).trans_eq (integral_unif_sum _ _).symm
  have hSE_le_sqrt : SE ≤
      a' * Real.sqrt (∫ ω, (∑ t : Fin m, ‖svrgGrad g w (xPt ω t.1) (ω t)‖ ^ 2 + b) ∂μ) := by
    have htraj : ∫ ω, (∑ t : Fin m, ⟪svrgGrad g w (xPt ω t.1) (ω t), xPt ω t.1 - wStar⟫) ∂μ ≤
        ∫ ω, a' * Real.sqrt (∑ t : Fin m,
          ‖svrgGrad g w (xPt ω t.1) (ω t)‖ ^ 2 + b) ∂μ :=
      MeasureTheory.integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦
        adaInnerPoint_inner_sum_le v hXcl hXconv hdiam hwStar g hη δ hδ hw ω
    rw [integral_const_mul] at htraj
    have hjens := integral_sqrt_le_sqrt_integral
      (Z := fun ω ↦ ∑ t : Fin m, ‖svrgGrad g w (xPt ω t.1) (ω t)‖ ^ 2 + b)
      fun ω ↦ add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hb_nn
    exact hSE_le_sum.trans (htraj.trans (mul_le_mul_of_nonneg_left hjens ha'_nn))
  have hvar_step : ∀ t : Fin m,
      ∫ ω, ‖svrgGrad g w (xPt ω t.1) (ω t)‖ ^ 2 ∂μ ≤
        4 * Lmax * (fObj w - fObj wStar) +
          4 * Lmax * ∫ ω, (fObj (xPt ω t.1) - fObj wStar) ∂μ := by
    intro t
    rw [integral_unifMeasure_step_eq (fun ω ↦ xPt ω t.1) t
      (fun ω i ↦ adaInnerPoint_update_of_le v X g η δ w ω t i le_rfl)
      (fun x i ↦ ‖svrgGrad g w x i‖ ^ 2)]
    refine (MeasureTheory.integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ by
      simpa only [Fintype.card_fin] using
        svrgGrad_expected_norm_sq_le hn hconv hsmooth hmin w (xPt ω t.1)).trans_eq ?_
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const, smul_eq_mul,
      probReal_univ, one_mul, integral_const_mul]
  have hsum_var :
      ∫ ω, (∑ t : Fin m, ‖svrgGrad g w (xPt ω t.1) (ω t)‖ ^ 2 + b) ∂μ ≤
        4 * Lmax * SE + 4 * Lmax * (m : ℝ) * (fObj w - fObj wStar) + b := by
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_unif_sum,
      integral_const, smul_eq_mul, probReal_univ, one_mul]
    have hsum_le := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hvar_step t
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum_le
    linarith
  have hfw_nn : 0 ≤ fObj w - fObj wStar := sub_nonneg.2 (hmin (Set.mem_univ _))
  have hSE_sq : SE ^ 2 ≤
      τ ^ 2 * (SE + ((m : ℝ) * (fObj w - fObj wStar) + b / (4 * Lmax))) := by
    have hle := hSE_le_sqrt.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_var) ha'_nn)
    have hsq := pow_le_pow_left₀ hSE_nn hle 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hτ_sq : τ ^ 2 = a' ^ 2 * (4 * Lmax) := by
      rw [hτ_eq, mul_pow, Real.sq_sqrt (by positivity)]
    refine hsq.trans_eq ?_; rw [hτ_sq]; field_simp [hL.ne']; ring
  have hquad := lem_quad_ineq_le (sq_nonneg τ) (by positivity :
    0 ≤ (m : ℝ) * (fObj w - fObj wStar) + b / (4 * Lmax)) hSE_sq
  have hSE_final : SE ≤
      τ ^ 2 + τ * Real.sqrt (b / (4 * Lmax)) +
        τ * Real.sqrt (m : ℝ) * Real.sqrt (fObj w - fObj wStar) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hτ_nn] at hquad
    have h2 : Real.sqrt ((m : ℝ) * (fObj w - fObj wStar) + b / (4 * Lmax)) ≤
        Real.sqrt (m : ℝ) * Real.sqrt (fObj w - fObj wStar) + Real.sqrt (b / (4 * Lmax)) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg m)]
      exact sqrt_add_le (mul_nonneg (Nat.cast_nonneg m) hfw_nn) (div_nonneg hb_nn (by positivity))
    have h4 := mul_le_mul_of_nonneg_left h2 hτ_nn
    linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have houter :
      ∫ ω, (fObj (adaSVRGOuter v X g η δ w ω) - fObj wStar) ∂μ ≤ (m : ℝ)⁻¹ * SE := by
    have hpt : ∀ ω : Fin m → Fin n, fObj (adaSVRGOuter v X g η δ w ω) - fObj wStar ≤
        (m : ℝ)⁻¹ * ∑ t : Fin m, (fObj (xPt ω t.1) - fObj wStar) := fun ω ↦ by
      rw [adaSVRGOuter_eq_avg_adaInnerPoint hm]
      have hcv := convexOn_avg_le hm hF_conv (fun t : Fin m ↦ xPt ω t.1)
      have hconst : (m : ℝ)⁻¹ * ∑ _t : Fin m, fObj wStar = fObj wStar := by
        simp [Finset.sum_const, nsmul_eq_mul, hm_pos.ne']
      rw [Finset.sum_sub_distrib, mul_sub, hconst]; linarith
    refine (MeasureTheory.integral_mono Integrable.of_finite Integrable.of_finite hpt).trans_eq ?_
    rw [integral_const_mul, integral_unif_sum]
  refine houter.trans ((mul_le_mul_of_nonneg_left hSE_final (inv_nonneg.2 hm_pos.le)).trans_eq ?_)
  have hsqrt_m : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.2 hm_pos).ne'
  field_simp [hm_pos.ne', hsqrt_m]; ring_nf; rw [Real.sq_sqrt hm_pos.le]; ring

/-- **Lemma `lemma:adasvrg-outerloop` (scalar variant)** (`AdaSVRG.tex:56-62`,
`Proofs-AdaSVRG.tex:36-40`). -/
theorem lemma_adasvrg_outerloop_scalar {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η : ℝ} (hη : 0 < η) (δ : ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ X) :
    ∫ ω : Fin m → Fin n,
        (TauCeti.finiteSumObj f (adaSVRGOuter .scalar X g η δ w ω) -
          TauCeti.finiteSumObj f wStar) ∂(unifMeasure (Fin m → Fin n)) ≤
      (adaRho D η Lmax) ^ 2 / m +
        adaRho D η Lmax * Real.sqrt (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f wStar) /
          Real.sqrt m := by
  simpa using adaSVRG_outerloop_core hn hm .scalar hXcl hXconv hdiam hL hconv hsmooth hmin
    hwStar hη (δ := δ) (fun hne ↦ absurd rfl hne) hw

/-- **Lemma `lemma:adasvrg-outerloop-general` (diagonal and full-matrix variants)**
(`Proofs-AdaSVRG.tex:41-45, 116`, restoring the missing `ρ'` factor before `√(dδ/(4L_max))`). -/
theorem lemma_adasvrg_outerloop_matrix {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {v : AdaVariant} (hv : v ≠ .scalar)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ X) :
    ∫ ω : Fin m → Fin n,
        (TauCeti.finiteSumObj f (adaSVRGOuter v X g η δ w ω) -
          TauCeti.finiteSumObj f wStar) ∂(unifMeasure (Fin m → Fin n)) ≤
      ((adaRhoPrime D η d Lmax) ^ 2 +
          adaRhoPrime D η d Lmax * Real.sqrt ((d : ℝ) * δ / (4 * Lmax))) / m +
        adaRhoPrime D η d Lmax *
          Real.sqrt (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f wStar) / Real.sqrt m := by
  simpa [hv] using adaSVRG_outerloop_core hn hm v hXcl hXconv hdiam hL hconv hsmooth hmin
    hwStar hη (fun _ ↦ hδ) hw

private lemma adaSVRGOuterSeq_step_expected_le_core {d n K m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (v : AdaVariant) {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X)
    (hXconv : Convex ℝ X) {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η : ℕ → ℝ} {ηMin ηMax δ : ℝ} (hηMin : 0 < ηMin)
    (hη_le : ηMin ≤ ηMax) (hη : ∀ k < K, η k ∈ Icc ηMin ηMax)
    (hδ : v ≠ .scalar → 0 < δ) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X)
    (k : Fin K) :
    let τ : ℝ :=
      if v = .scalar then adaRhoRange D ηMin ηMax Lmax
      else adaRhoPrimeRange D ηMin ηMax d Lmax
    let b : ℝ := if v = .scalar then 0 else (d : ℝ) * δ
    let fObj := TauCeti.finiteSumObj f
    let μ := unifMeasure (Fin K → Fin m → Fin n)
    ∫ ω, (fObj (adaSVRGOuterSeq v X g η δ w₀ ω (k.1 + 1)) - fObj wStar) ∂μ ≤
      (τ ^ 2 + τ * Real.sqrt (b / (4 * Lmax))) / m +
        τ * Real.sqrt (∫ ω, (fObj (adaSVRGOuterSeq v X g η δ w₀ ω k.1) - fObj wStar) ∂μ) /
          Real.sqrt m := by
  intro τ b fObj μ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin m → Fin n) := inferInstance
  have : Nonempty (Fin K → Fin m → Fin n) := inferInstance
  have : IsProbabilityMeasure μ := isProbabilityMeasure_unifMeasure _
  let S : (Fin K → Fin m → Fin n) → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ adaSVRGOuterSeq v X g η δ w₀ ω k.1
  have hS : ∀ ω ω', S (Function.update ω k ω') = S ω :=
    fun ω ω' ↦ adaSVRGOuterSeq_update_of_le v X g η δ w₀ ω k ω' k.1 le_rfl
  simp_rw [fun ω : Fin K → Fin m → Fin n ↦ adaSVRGOuterSeq_succ_of_lt v X g η δ w₀ ω k.2]
  rw [integral_unifMeasure_step_eq S k hS (fun w ω_k ↦ fObj (adaSVRGOuter v X g (η k.1) δ w ω_k) -
    fObj wStar)]
  have hk_mem := hη k.1 k.2
  have hηk_pos : 0 < η k.1 := lt_of_lt_of_le hηMin hk_mem.1
  have hτ_nn : 0 ≤ τ := by
    by_cases hv : v = .scalar <;> simp only [τ, hv, ↓reduceIte]
    · exact adaRhoRange_nonneg hηMin hη_le
    · exact adaRhoPrimeRange_nonneg hηMin hη_le d Lmax
  have hpt : ∀ ω : Fin K → Fin m → Fin n,
      (Fintype.card (Fin m → Fin n) : ℝ)⁻¹ *
          ∑ ω_k : Fin m → Fin n, (fObj (adaSVRGOuter v X g (η k.1) δ (S ω) ω_k) - fObj wStar) ≤
        (τ ^ 2 + τ * Real.sqrt (b / (4 * Lmax))) / m +
          τ * Real.sqrt (fObj (S ω) - fObj wStar) / Real.sqrt m := by
    intro ω
    rw [← integral_unifMeasure_eq_avg]
    have hSw : S ω ∈ X := adaSVRGOuterSeq_mem v hXcl hXconv g η δ hδ hw₀ ω k.1 k.2.le
    have hcore := adaSVRG_outerloop_core hn hm v hXcl hXconv hdiam hL hconv hsmooth hmin hwStar
      hηk_pos hδ hSw
    let τk : ℝ := if v = .scalar then adaRho D (η k.1) Lmax else adaRhoPrime D (η k.1) d Lmax
    have hτk_le : τk ≤ τ := by
      by_cases hv : v = .scalar <;> simp only [τk, τ, hv, ↓reduceIte]
      · exact adaRho_le_adaRhoRange hηMin hk_mem
      · exact adaRhoPrime_le_adaRhoPrimeRange hηMin hk_mem d Lmax
    have hτk_nn : 0 ≤ τk := by
      by_cases hv : v = .scalar <;> simp only [τk, hv, ↓reduceIte]
      · exact adaRho_nonneg hηk_pos
      · exact adaRhoPrime_nonneg hηk_pos d Lmax
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
    refine hcore.trans (add_le_add
      (div_le_div_of_nonneg_right (add_le_add (pow_le_pow_left₀ hτk_nn hτk_le 2)
        (mul_le_mul_of_nonneg_right hτk_le (Real.sqrt_nonneg _))) hm_pos.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hτk_le (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)))
  have hint := MeasureTheory.integral_mono (μ := unifMeasure (Fin K → Fin m → Fin n))
    Integrable.of_finite Integrable.of_finite hpt
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const, smul_eq_mul,
    probReal_univ, one_mul] at hint
  conv_rhs at hint => rw [MeasureTheory.integral_div, integral_const_mul]
  have hjens := integral_sqrt_le_sqrt_integral
    (Z := fun ω ↦ fObj (S ω) - fObj wStar) fun ω ↦ sub_nonneg.2 (hmin (Set.mem_univ _))
  have hfinal := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hjens hτ_nn)
    (Real.sqrt_nonneg (m : ℝ))
  change _ ≤ _
  dsimp only [μ, S] at hint hfinal ⊢
  linarith

/-- Outer-sequence expectation step bound for scalar AdaSVRG. -/
theorem adaSVRGOuterSeq_step_expected_le_scalar {d n K m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η : ℕ → ℝ} {ηMin ηMax : ℝ} (δ : ℝ)
    (hηMin : 0 < ηMin) (hη_le : ηMin ≤ ηMax) (hη : ∀ k < K, η k ∈ Icc ηMin ηMax)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X) (k : Fin K) :
    let ρ := adaRhoRange D ηMin ηMax Lmax
    let fObj := TauCeti.finiteSumObj f
    let μ := unifMeasure (Fin K → Fin m → Fin n)
    ∫ ω, (fObj (adaSVRGOuterSeq .scalar X g η δ w₀ ω (k.1 + 1)) - fObj wStar) ∂μ ≤
      ρ ^ 2 / m +
        ρ * Real.sqrt (∫ ω, (fObj (adaSVRGOuterSeq .scalar X g η δ w₀ ω k.1) - fObj wStar) ∂μ) /
          Real.sqrt m := by
  have h := adaSVRGOuterSeq_step_expected_le_core hn hm .scalar hXcl hXconv hdiam hL hconv
    hsmooth hmin hwStar hηMin hη_le hη (δ := δ) (fun hne ↦ absurd rfl hne) hw₀ k
  simpa using h

/-- Outer-sequence expectation step bound for diagonal and full-matrix AdaSVRG. -/
theorem adaSVRGOuterSeq_step_expected_le_matrix {d n K m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {v : AdaVariant} (hv : v ≠ .scalar)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η : ℕ → ℝ} {ηMin ηMax δ : ℝ}
    (hηMin : 0 < ηMin) (hη_le : ηMin ≤ ηMax) (hη : ∀ k < K, η k ∈ Icc ηMin ηMax)
    (hδ : 0 < δ) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X) (k : Fin K) :
    let ρ' := adaRhoPrimeRange D ηMin ηMax d Lmax
    let fObj := TauCeti.finiteSumObj f
    let μ := unifMeasure (Fin K → Fin m → Fin n)
    ∫ ω, (fObj (adaSVRGOuterSeq v X g η δ w₀ ω (k.1 + 1)) - fObj wStar) ∂μ ≤
      (ρ' ^ 2 + ρ' * Real.sqrt ((d : ℝ) * δ / (4 * Lmax))) / m +
        ρ' * Real.sqrt (∫ ω, (fObj (adaSVRGOuterSeq v X g η δ w₀ ω k.1) - fObj wStar) ∂μ) /
          Real.sqrt m := by
  have h := adaSVRGOuterSeq_step_expected_le_core hn hm v hXcl hXconv hdiam hL hconv
    hsmooth hmin hwStar hηMin hη_le hη (fun _ ↦ hδ) hw₀ k
  simpa [hv] using h

/-! ### Fixed-Inner-Loop Multi-Outer-Loop Convergence (`apdx:prop:adasvrg`, `thm:adasvrg-main`) -/

private lemma finset_sum_avg_le_sqrt_avg_sq {K : ℕ} (hK : 0 < K) (z : ℕ → ℝ) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, z k ≤
      Real.sqrt ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, z k ^ 2) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K) (fun _ ↦ (1 : ℝ)) z
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_pos hK_pos)]
  refine hcs.trans_eq ?_
  field_simp [hK_pos.ne']

private lemma apdx_prop_adasvrg_core {d n K m : ℕ} (hn : 0 < n) (hm : 0 < m) (hK : 0 < K)
    (v : AdaVariant) {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X)
    (hXconv : Convex ℝ X) {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η : ℕ → ℝ} {ηMin ηMax δ : ℝ} (hηMin : 0 < ηMin)
    (hη_le : ηMin ≤ ηMax) (hη : ∀ k < K, η k ∈ Icc ηMin ηMax)
    (hδ : v ≠ .scalar → 0 < δ) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X) :
    let τ : ℝ :=
      if v = .scalar then adaRhoRange D ηMin ηMax Lmax
      else adaRhoPrimeRange D ηMin ηMax d Lmax
    let b : ℝ := if v = .scalar then 0 else (d : ℝ) * δ
    let fObj := TauCeti.finiteSumObj f
    let μ := unifMeasure (Fin K → Fin m → Fin n)
    ∫ ω, (fObj (adaSVRGAvg v X g η δ w₀ ω) - fObj wStar) ∂μ ≤
      (τ ^ 2 * (1 + Real.sqrt 5) + τ * Real.sqrt (b / Lmax)) / m +
        τ * Real.sqrt (2 * (fObj w₀ - fObj wStar)) / Real.sqrt (m * K) := by
  intro τ b fObj μ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin m → Fin n) := inferInstance
  have : Nonempty (Fin K → Fin m → Fin n) := inferInstance
  have : IsProbabilityMeasure μ := isProbabilityMeasure_unifMeasure _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hb_nn : 0 ≤ b := by
    by_cases hv : v = .scalar <;> simp only [b, hv, ↓reduceIte]
    · exact le_rfl
    · have := hδ hv; positivity
  have hτ_nn : 0 ≤ τ := by
    by_cases hv : v = .scalar <;> simp only [τ, hv, ↓reduceIte]
    · exact adaRhoRange_nonneg hηMin hη_le
    · exact adaRhoPrimeRange_nonneg hηMin hη_le d Lmax
  let Δ : ℕ → ℝ := fun k ↦ ∫ ω, (fObj (adaSVRGOuterSeq v X g η δ w₀ ω k) - fObj wStar) ∂μ
  have hΔ_nn : ∀ k, 0 ≤ Δ k := fun k ↦
    integral_nonneg fun ω ↦ sub_nonneg.2 (hmin (Set.mem_univ _))
  have hΔ0 : Δ 0 = fObj w₀ - fObj wStar := by
    simp only [Δ, adaSVRGOuterSeq_zero]
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hstep_sq : ∀ k < K, (Δ (k + 1) - τ ^ 2 / m) ^ 2 ≤
      (5 * τ ^ 4 + τ ^ 2 * b / Lmax) / m ^ 2 + 2 * (τ ^ 2 / m) * (Δ k - Δ (k + 1)) := by
    intro k hk
    have hstep := adaSVRGOuterSeq_step_expected_le_core hn hm v hXcl hXconv hdiam hL hconv
      hsmooth hmin hwStar hηMin hη_le hη hδ hw₀ ⟨k, hk⟩
    change Δ (k + 1) ≤ (τ ^ 2 + τ * Real.sqrt (b / (4 * Lmax))) / m +
      τ * Real.sqrt (Δ k) / Real.sqrt m at hstep
    set A : ℝ := (τ ^ 2 + τ * Real.sqrt (b / (4 * Lmax))) / m
    set B : ℝ := τ * Real.sqrt (Δ k) / Real.sqrt m
    have hsq : Δ (k + 1) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 :=
      (pow_le_pow_left₀ (hΔ_nn (k + 1)) hstep 2).trans (by nlinarith [sq_nonneg (A - B)])
    have hB_sq : 2 * B ^ 2 = 2 * (τ ^ 2 / m) * Δ k := by
      dsimp only [B]; rw [div_pow, mul_pow, Real.sq_sqrt (hΔ_nn k), Real.sq_sqrt hm_pos.le]; ring
    have hA_sq : 2 * A ^ 2 ≤ 4 * τ ^ 4 / m ^ 2 + τ ^ 2 * b / (Lmax * m ^ 2) := by
      let w : ℝ := τ * Real.sqrt (b / (4 * Lmax))
      have hw_sq : 4 * w ^ 2 = τ ^ 2 * b / Lmax := by
        dsimp only [w]; rw [mul_pow, Real.sq_sqrt (div_nonneg hb_nn (by positivity))]
        field_simp [hL.ne']
      calc 2 * A ^ 2 = (2 / m ^ 2) * (τ ^ 2 + w) ^ 2 := by dsimp only [A, w]; ring
        _ ≤ (2 / m ^ 2) * (2 * (τ ^ 2) ^ 2 + 2 * w ^ 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (τ ^ 2 - w)]) (by positivity)
        _ = 4 * τ ^ 4 / m ^ 2 + (4 * w ^ 2) / m ^ 2 := by ring
        _ = 4 * τ ^ 4 / m ^ 2 + τ ^ 2 * b / (Lmax * m ^ 2) := by
            rw [hw_sq]; field_simp [hL.ne', hm_pos.ne']
    have hid : (Δ (k + 1) - τ ^ 2 / m) ^ 2 =
        Δ (k + 1) ^ 2 - 2 * (τ ^ 2 / m) * Δ (k + 1) + τ ^ 4 / m ^ 2 := by ring
    have hexp : 2 * (τ ^ 2 / m) * (Δ k - Δ (k + 1)) =
        2 * (τ ^ 2 / m) * Δ k - 2 * (τ ^ 2 / m) * Δ (k + 1) := by ring
    have hrearr : (5 * τ ^ 4 + τ ^ 2 * b / Lmax) / m ^ 2 =
        5 * τ ^ 4 / m ^ 2 + τ ^ 2 * b / (Lmax * m ^ 2) := by field_simp [hL.ne', hm_pos.ne']
    have h5 : 4 * τ ^ 4 / m ^ 2 + τ ^ 4 / m ^ 2 = 5 * τ ^ 4 / m ^ 2 := by ring
    rw [hid, hexp, hrearr]; linarith
  have hsum_sq : ∑ k ∈ Finset.range K, (Δ (k + 1) - τ ^ 2 / m) ^ 2 ≤
      (5 * τ ^ 4 + τ ^ 2 * b / Lmax) * K / m ^ 2 + 2 * (τ ^ 2 / m) * Δ 0 := by
    have h1 := Finset.sum_le_sum fun k hk ↦ hstep_sq k (Finset.mem_range.mp hk)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_range_sub' Δ K] at h1
    have hΔK_nn : 0 ≤ 2 * (τ ^ 2 / m) * Δ K := mul_nonneg (by positivity) (hΔ_nn K)
    linarith [show (K : ℝ) * ((5 * τ ^ 4 + τ ^ 2 * b / Lmax) / m ^ 2) =
        (5 * τ ^ 4 + τ ^ 2 * b / Lmax) * K / m ^ 2 by ring,
      show 2 * (τ ^ 2 / m) * (Δ 0 - Δ K) = 2 * (τ ^ 2 / m) * Δ 0 - 2 * (τ ^ 2 / m) * Δ K by ring]
  have havg_sq : (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (Δ (k + 1) - τ ^ 2 / m) ^ 2 ≤
      5 * τ ^ 4 / m ^ 2 + τ ^ 2 * b / (Lmax * m ^ 2) + 2 * τ ^ 2 * Δ 0 / (m * K) := by
    refine (mul_le_mul_of_nonneg_left hsum_sq (inv_nonneg.2 hK_pos.le)).trans_eq ?_
    field_simp [hK_pos.ne', hm_pos.ne', hL.ne']
  have havg_le := (finset_sum_avg_le_sqrt_avg_sq hK (fun k ↦ Δ (k + 1) - τ ^ 2 / m)).trans
    (Real.sqrt_le_sqrt havg_sq)
  have hsqrt_split :
      Real.sqrt (5 * τ ^ 4 / m ^ 2 + τ ^ 2 * b / (Lmax * m ^ 2) + 2 * τ ^ 2 * Δ 0 / (m * K)) ≤
        τ ^ 2 * Real.sqrt 5 / m + τ * Real.sqrt (b / Lmax) / m +
          τ * Real.sqrt (2 * Δ 0) / Real.sqrt (m * K) := by
    have h1 := sqrt_add_le (a := 5 * τ ^ 4 / m ^ 2 + τ ^ 2 * b / (Lmax * m ^ 2))
      (b := 2 * τ ^ 2 * Δ 0 / (m * K)) (by positivity)
      (div_nonneg (mul_nonneg (by positivity) (hΔ_nn 0)) (by positivity))
    have h2 := sqrt_add_le (a := 5 * τ ^ 4 / m ^ 2) (b := τ ^ 2 * b / (Lmax * m ^ 2))
      (by positivity) (by positivity)
    have hs1 : Real.sqrt (5 * τ ^ 4 / m ^ 2) = τ ^ 2 * Real.sqrt 5 / m := by
      rw [show (5 : ℝ) * τ ^ 4 / m ^ 2 = (τ ^ 2 / m) ^ 2 * 5 by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
    have hs2 : Real.sqrt (τ ^ 2 * b / (Lmax * m ^ 2)) = τ * Real.sqrt (b / Lmax) / m := by
      rw [show τ ^ 2 * b / (Lmax * m ^ 2) = (τ / m) ^ 2 * (b / Lmax) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
    have hs3 : Real.sqrt (2 * τ ^ 2 * Δ 0 / (m * K)) =
        τ * Real.sqrt (2 * Δ 0) / Real.sqrt (m * K) := by
      rw [show 2 * τ ^ 2 * Δ 0 / (m * K) = τ ^ 2 * ((2 * Δ 0) / (m * K)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hτ_nn, Real.sqrt_div (by linarith [hΔ_nn 0])]
      ring
    linarith
  have hsum_Δ : (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, Δ (k + 1) ≤
      (τ ^ 2 * (1 + Real.sqrt 5) + τ * Real.sqrt (b / Lmax)) / m +
        τ * Real.sqrt (2 * Δ 0) / Real.sqrt (m * K) := by
    have hsub : (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (Δ (k + 1) - τ ^ 2 / m) =
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, Δ (k + 1) - τ ^ 2 / m := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
      congr 1; field_simp [hK_pos.ne']
    have hcomb := havg_le.trans hsqrt_split; rw [hsub] at hcomb
    linarith [show (τ ^ 2 * (1 + Real.sqrt 5) + τ * Real.sqrt (b / Lmax)) / m =
      τ ^ 2 / m + τ ^ 2 * Real.sqrt 5 / m + τ * Real.sqrt (b / Lmax) / m by ring]
  have houter :
      ∫ ω, (fObj (adaSVRGAvg v X g η δ w₀ ω) - fObj wStar) ∂μ ≤
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, Δ (k + 1) := by
    have hF_conv : ConvexOn ℝ univ fObj := TauCeti.convexOn_finiteSumObj hconv
    have hpt : ∀ ω : Fin K → Fin m → Fin n, fObj (adaSVRGAvg v X g η δ w₀ ω) - fObj wStar ≤
        (K : ℝ)⁻¹ * ∑ k : Fin K, (fObj (adaSVRGOuterSeq v X g η δ w₀ ω (k.1 + 1)) -
          fObj wStar) := fun ω ↦ by
      rw [adaSVRGAvg_def]
      have hcv := convexOn_avg_le hK hF_conv
        (fun k : Fin K ↦ adaSVRGOuterSeq v X g η δ w₀ ω (k.1 + 1))
      have hconst : (K : ℝ)⁻¹ * ∑ _k : Fin K, fObj wStar = fObj wStar := by
        simp [Finset.sum_const, nsmul_eq_mul, hK_pos.ne']
      rw [Finset.sum_sub_distrib, mul_sub, hconst]; linarith
    refine (MeasureTheory.integral_mono Integrable.of_finite Integrable.of_finite hpt).trans_eq ?_
    rw [integral_const_mul, integral_unif_sum]
    congr 1; exact Fin.sum_univ_eq_sum_range (fun k ↦ Δ (k + 1)) K
  rw [← hΔ0]; exact houter.trans hsum_Δ

/-- **Proposition `apdx:prop:adasvrg` (scalar variant)** (`Proofs-AdaSVRG.tex:130-135`). -/
theorem apdx_prop_adasvrg_scalar {d n K m : ℕ} (hn : 0 < n) (hm : 0 < m) (hK : 0 < K)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η : ℕ → ℝ} {ηMin ηMax : ℝ} (δ : ℝ)
    (hηMin : 0 < ηMin) (hη_le : ηMin ≤ ηMax) (hη : ∀ k < K, η k ∈ Icc ηMin ηMax)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X) :
    let ρ := adaRhoRange D ηMin ηMax Lmax
    let fObj := TauCeti.finiteSumObj f
    let μ := unifMeasure (Fin K → Fin m → Fin n)
    ∫ ω, (fObj (adaSVRGAvg .scalar X g η δ w₀ ω) - fObj wStar) ∂μ ≤
      (ρ ^ 2 * (1 + Real.sqrt 5)) / m +
        ρ * Real.sqrt (2 * (fObj w₀ - fObj wStar)) / Real.sqrt (m * K) := by
  simpa using apdx_prop_adasvrg_core hn hm hK .scalar hXcl hXconv hdiam hL hconv hsmooth hmin
    hwStar hηMin hη_le hη (δ := δ) (fun hne ↦ absurd rfl hne) hw₀

/-- **Proposition `apdx:prop:adasvrg` (sharp diagonal and full-matrix variant)**
(`Proofs-AdaSVRG.tex:164, 281`, keeping the exact `4 * (b / (4 L_max)) = b / L_max`
cancellation without the factor-2 inflation). -/
theorem apdx_prop_adasvrg_matrix_sharp {d n K m : ℕ} (hn : 0 < n) (hm : 0 < m) (hK : 0 < K)
    {v : AdaVariant} (hv : v ≠ .scalar)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η : ℕ → ℝ} {ηMin ηMax δ : ℝ}
    (hηMin : 0 < ηMin) (hη_le : ηMin ≤ ηMax) (hη : ∀ k < K, η k ∈ Icc ηMin ηMax)
    (hδ : 0 < δ) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X) :
    let ρ' := adaRhoPrimeRange D ηMin ηMax d Lmax
    let fObj := TauCeti.finiteSumObj f
    let μ := unifMeasure (Fin K → Fin m → Fin n)
    ∫ ω, (fObj (adaSVRGAvg v X g η δ w₀ ω) - fObj wStar) ∂μ ≤
      (ρ' ^ 2 * (1 + Real.sqrt 5) + ρ' * Real.sqrt ((d : ℝ) * δ / Lmax)) / m +
        ρ' * Real.sqrt (2 * (fObj w₀ - fObj wStar)) / Real.sqrt (m * K) := by
  simpa [hv] using apdx_prop_adasvrg_core hn hm hK v hXcl hXconv hdiam hL hconv hsmooth hmin
    hwStar hηMin hη_le hη (fun _ ↦ hδ) hw₀

/-- **Proposition `apdx:prop:adasvrg` (diagonal and full-matrix variant as stated in paper)**
(`Proofs-AdaSVRG.tex:137-139`, derived from `apdx_prop_adasvrg_matrix_sharp` via `1 ≤ 2`). -/
theorem apdx_prop_adasvrg_matrix {d n K m : ℕ} (hn : 0 < n) (hm : 0 < m) (hK : 0 < K)
    {v : AdaVariant} (hv : v ≠ .scalar)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η : ℕ → ℝ} {ηMin ηMax δ : ℝ}
    (hηMin : 0 < ηMin) (hη_le : ηMin ≤ ηMax) (hη : ∀ k < K, η k ∈ Icc ηMin ηMax)
    (hδ : 0 < δ) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X) :
    let ρ' := adaRhoPrimeRange D ηMin ηMax d Lmax
    let fObj := TauCeti.finiteSumObj f
    let μ := unifMeasure (Fin K → Fin m → Fin n)
    ∫ ω, (fObj (adaSVRGAvg v X g η δ w₀ ω) - fObj wStar) ∂μ ≤
      (ρ' ^ 2 * (1 + Real.sqrt 5) + 2 * ρ' * Real.sqrt ((d : ℝ) * δ / Lmax)) / m +
        ρ' * Real.sqrt (2 * (fObj w₀ - fObj wStar)) / Real.sqrt (m * K) := by
  have hsharp := apdx_prop_adasvrg_matrix_sharp hn hm hK hv hXcl hXconv hdiam hL hconv hsmooth
    hmin hwStar hηMin hη_le hη hδ hw₀
  have hρ'_nn := adaRhoPrimeRange_nonneg (D := D) hηMin hη_le d Lmax
  have hterm : 0 ≤ adaRhoPrimeRange D ηMin ηMax d Lmax * Real.sqrt ((d : ℝ) * δ / Lmax) :=
    mul_nonneg hρ'_nn (Real.sqrt_nonneg _)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hdiv : (adaRhoPrimeRange D ηMin ηMax d Lmax ^ 2 * (1 + Real.sqrt 5) +
      adaRhoPrimeRange D ηMin ηMax d Lmax * Real.sqrt ((d : ℝ) * δ / Lmax)) / m ≤
    (adaRhoPrimeRange D ηMin ηMax d Lmax ^ 2 * (1 + Real.sqrt 5) +
      2 * adaRhoPrimeRange D ηMin ηMax d Lmax * Real.sqrt ((d : ℝ) * δ / Lmax)) / m :=
    div_le_div_of_nonneg_right (by linarith) hm_pos.le
  linarith

/-- **Theorem `thm:adasvrg-main` (scalar variant)** (`AdaSVRG.tex:70-77`,
`Proofs-AdaSVRG.tex:212-217`). -/
theorem thm_adasvrg_main_scalar {d n K : ℕ} (hK : 0 < K) (hKn : K ≤ n)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η : ℕ → ℝ} {ηMin ηMax : ℝ} (δ : ℝ)
    (hηMin : 0 < ηMin) (hη_le : ηMin ≤ ηMax) (hη : ∀ k < K, η k ∈ Icc ηMin ηMax)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X) :
    let ρ := adaRhoRange D ηMin ηMax Lmax
    let fObj := TauCeti.finiteSumObj f
    let μ := unifMeasure (Fin K → Fin n → Fin n)
    ∫ ω, (fObj (adaSVRGAvg .scalar X g η δ w₀ ω) - fObj wStar) ∂μ ≤
      (ρ ^ 2 * (1 + Real.sqrt 5) + ρ * Real.sqrt (2 * (fObj w₀ - fObj wStar))) / K := by
  have hn : 0 < n := lt_of_lt_of_le hK hKn
  have hprop := apdx_prop_adasvrg_scalar hn hn hK hXcl hXconv hdiam hL hconv hsmooth hmin hwStar
    δ hηMin hη_le hη hw₀
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hKn_real : (K : ℝ) ≤ n := Nat.cast_le.2 hKn
  have hρ := adaRhoRange_nonneg (D := D) (Lmax := Lmax) hηMin hη_le
  have h1 := div_le_div_of_nonneg_left
    (show 0 ≤ adaRhoRange D ηMin ηMax Lmax ^ 2 * (1 + Real.sqrt 5) by positivity) hK_pos hKn_real
  have h2 := div_le_div_of_nonneg_left (mul_nonneg hρ (Real.sqrt_nonneg
    (2 * (TauCeti.finiteSumObj f w₀ - TauCeti.finiteSumObj f wStar)))) hK_pos
    (Real.le_sqrt_of_sq_le (by nlinarith) : (K : ℝ) ≤ Real.sqrt ((n : ℝ) * K))
  exact hprop.trans ((add_le_add h1 h2).trans_eq (by ring))

/-- **Theorem `thm:adasvrg-main-general` (diagonal and full-matrix variants)**
(`Proofs-AdaSVRG.tex:212-223`). -/
theorem thm_adasvrg_main_matrix {d n K : ℕ} (hK : 0 < K) (hKn : K ≤ n)
    {v : AdaVariant} (hv : v ≠ .scalar)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η : ℕ → ℝ} {ηMin ηMax δ : ℝ}
    (hηMin : 0 < ηMin) (hη_le : ηMin ≤ ηMax) (hη : ∀ k < K, η k ∈ Icc ηMin ηMax)
    (hδ : 0 < δ) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X) :
    let ρ' := adaRhoPrimeRange D ηMin ηMax d Lmax
    let fObj := TauCeti.finiteSumObj f
    let μ := unifMeasure (Fin K → Fin n → Fin n)
    ∫ ω, (fObj (adaSVRGAvg v X g η δ w₀ ω) - fObj wStar) ∂μ ≤
      (ρ' ^ 2 * (1 + Real.sqrt 5) + 2 * ρ' * Real.sqrt ((d : ℝ) * δ / Lmax) +
        ρ' * Real.sqrt (2 * (fObj w₀ - fObj wStar))) / K := by
  have hn : 0 < n := lt_of_lt_of_le hK hKn
  have hprop := apdx_prop_adasvrg_matrix hn hn hK hv hXcl hXconv hdiam hL hconv hsmooth
    hmin hwStar hηMin hη_le hη hδ hw₀
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hKn_real : (K : ℝ) ≤ n := Nat.cast_le.2 hKn
  have hρ' := adaRhoPrimeRange_nonneg (D := D) hηMin hη_le d Lmax
  have h1 := div_le_div_of_nonneg_left (show 0 ≤ adaRhoPrimeRange D ηMin ηMax d Lmax ^ 2 *
    (1 + Real.sqrt 5) + 2 * adaRhoPrimeRange D ηMin ηMax d Lmax * Real.sqrt ((d : ℝ) * δ / Lmax)
    by positivity) hK_pos hKn_real
  have h2 := div_le_div_of_nonneg_left (mul_nonneg hρ' (Real.sqrt_nonneg
    (2 * (TauCeti.finiteSumObj f w₀ - TauCeti.finiteSumObj f wStar)))) hK_pos
    (Real.le_sqrt_of_sq_le (by nlinarith) : (K : ℝ) ≤ Real.sqrt ((n : ℝ) * K))
  exact hprop.trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma complexity_ceil_core {c ε : ℝ} {n : ℕ} (hn : 0 < n) (hε : 0 < ε) (hc : 0 < c)
    (hcn : c / n ≤ ε) :
    let K : ℕ := Nat.ceil (c / ε)
    1 ≤ K ∧ K ≤ n ∧ c / K ≤ ε ∧
      ((K * (n + 2 * n) : ℕ) : ℝ) ≤ 3 * n * (c / ε + 1) ∧
      (ε ≤ c → ((K * (n + 2 * n) : ℕ) : ℝ) ≤ 6 * c * n / ε) := by
  intro K
  have hcε_pos : 0 < c / ε := div_pos hc hε
  have hK_ge1 : 1 ≤ K := Nat.ceil_pos.2 hcε_pos
  have hK_le_n : K ≤ n := Nat.ceil_le.2 ((div_le_iff₀ hε).2
    (by have := (div_le_iff₀ (Nat.cast_pos.2 hn)).1 hcn; linarith))
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK_ge1
  have hcK : c / K ≤ ε := (div_le_iff₀ hK_pos).2
    (by have := (div_le_iff₀ hε).1 (Nat.le_ceil (c / ε)); linarith)
  have hK_lt : (K : ℝ) < c / ε + 1 := Nat.ceil_lt_add_one hcε_pos.le
  have hcalls_1 : ((K * (n + 2 * n) : ℕ) : ℝ) ≤ 3 * n * (c / ε + 1) := by
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [show ((K * (n + 2 * n) : ℕ) : ℝ) = 3 * (n : ℝ) * (K : ℝ) by push_cast; ring]
    nlinarith
  have hcalls_2 : ε ≤ c → ((K * (n + 2 * n) : ℕ) : ℝ) ≤ 6 * c * n / ε := fun hεc ↦ by
    have h2 : c / ε + 1 ≤ 2 * (c / ε) := by linarith [(one_le_div hε).2 hεc]
    have h3 : 3 * (n : ℝ) * (c / ε + 1) ≤ 6 * c * n / ε := by
      calc 3 * (n : ℝ) * (c / ε + 1) ≤ 3 * (n : ℝ) * (2 * (c / ε)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 6 * c * n / ε := by ring
    exact hcalls_1.trans h3
  exact ⟨hK_ge1, hK_le_n, hcK, hcalls_1, hcalls_2⟩

/-- **Fixed-size complexity corollary (scalar variant)** (`Proofs-AdaSVRG.tex:244-258`). -/
theorem cor_adasvrg_main_complexity_scalar {d n : ℕ} (hn : 0 < n)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η : ℕ → ℝ} {ηMin ηMax : ℝ} (δ : ℝ)
    (hηMin : 0 < ηMin) (hη_le : ηMin ≤ ηMax) (hη : ∀ k, η k ∈ Icc ηMin ηMax)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X) {ε : ℝ} (hε : 0 < ε)
    (hcn : (adaRhoRange D ηMin ηMax Lmax ^ 2 * (1 + Real.sqrt 5) +
      adaRhoRange D ηMin ηMax Lmax *
        Real.sqrt (2 * (TauCeti.finiteSumObj f w₀ - TauCeti.finiteSumObj f wStar))) / n ≤ ε) :
    let ρ := adaRhoRange D ηMin ηMax Lmax
    let fObj := TauCeti.finiteSumObj f
    let c := ρ ^ 2 * (1 + Real.sqrt 5) + ρ * Real.sqrt (2 * (fObj w₀ - fObj wStar))
    let K := Nat.ceil (c / ε)
    1 ≤ K ∧ K ≤ n ∧
      ∫ ω : Fin K → Fin n → Fin n,
          (fObj (adaSVRGAvg .scalar X g η δ w₀ ω) - fObj wStar)
            ∂(unifMeasure (Fin K → Fin n → Fin n)) ≤ ε ∧
      ((K * (n + 2 * n) : ℕ) : ℝ) ≤ 3 * n * (c / ε + 1) ∧
      (ε ≤ c → ((K * (n + 2 * n) : ℕ) : ℝ) ≤ 6 * c * n / ε) := by
  intro ρ fObj c K
  have hρ_pos : 0 < ρ := adaRhoRange_pos hηMin hη_le hL
  have hc_pos : 0 < c := by
    have h1 : 0 < ρ ^ 2 * (1 + Real.sqrt 5) := by positivity
    have h2 : 0 ≤ ρ * Real.sqrt (2 * (fObj w₀ - fObj wStar)) := by positivity
    linarith
  obtain ⟨hK1, hKn, hcK, hc1, hc2⟩ := complexity_ceil_core hn hε hc_pos hcn
  have hmain := thm_adasvrg_main_scalar hK1 hKn hXcl hXconv hdiam hL hconv hsmooth hmin hwStar
    δ hηMin hη_le (fun k _ ↦ hη k) hw₀
  exact ⟨hK1, hKn, hmain.trans hcK, hc1, hc2⟩

/-- **Fixed-size complexity corollary (diagonal and full-matrix variants)**
(`Proofs-AdaSVRG.tex:244-260`). -/
theorem cor_adasvrg_main_complexity_matrix {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {v : AdaVariant} (hv : v ≠ .scalar)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η : ℕ → ℝ} {ηMin ηMax δ : ℝ}
    (hηMin : 0 < ηMin) (hη_le : ηMin ≤ ηMax) (hη : ∀ k, η k ∈ Icc ηMin ηMax)
    (hδ : 0 < δ) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X) {ε : ℝ} (hε : 0 < ε)
    (hcn : (adaRhoPrimeRange D ηMin ηMax d Lmax ^ 2 * (1 + Real.sqrt 5) +
      2 * adaRhoPrimeRange D ηMin ηMax d Lmax * Real.sqrt ((d : ℝ) * δ / Lmax) +
      adaRhoPrimeRange D ηMin ηMax d Lmax *
        Real.sqrt (2 * (TauCeti.finiteSumObj f w₀ - TauCeti.finiteSumObj f wStar))) / n ≤ ε) :
    let ρ' := adaRhoPrimeRange D ηMin ηMax d Lmax
    let fObj := TauCeti.finiteSumObj f
    let c := ρ' ^ 2 * (1 + Real.sqrt 5) + 2 * ρ' * Real.sqrt ((d : ℝ) * δ / Lmax) +
      ρ' * Real.sqrt (2 * (fObj w₀ - fObj wStar))
    let K := Nat.ceil (c / ε)
    1 ≤ K ∧ K ≤ n ∧
      ∫ ω : Fin K → Fin n → Fin n,
          (fObj (adaSVRGAvg v X g η δ w₀ ω) - fObj wStar)
            ∂(unifMeasure (Fin K → Fin n → Fin n)) ≤ ε ∧
      ((K * (n + 2 * n) : ℕ) : ℝ) ≤ 3 * n * (c / ε + 1) ∧
      (ε ≤ c → ((K * (n + 2 * n) : ℕ) : ℝ) ≤ 6 * c * n / ε) := by
  intro ρ' fObj c K
  have hρ'_pos : 0 < ρ' := adaRhoPrimeRange_pos hd hηMin hη_le hL
  have hc_pos : 0 < c := by
    have h1 : 0 < ρ' ^ 2 * (1 + Real.sqrt 5) := by positivity
    have h2 : 0 ≤ 2 * ρ' * Real.sqrt ((d : ℝ) * δ / Lmax) := by positivity
    have h3 : 0 ≤ ρ' * Real.sqrt (2 * (fObj w₀ - fObj wStar)) := by positivity
    linarith
  obtain ⟨hK1, hKn, hcK, hc1, hc2⟩ := complexity_ceil_core hn hε hc_pos hcn
  have hmain := thm_adasvrg_main_matrix hK1 hKn hv hXcl hXconv hdiam hL hconv hsmooth hmin hwStar
    hηMin hη_le (fun k _ ↦ hη k) hδ hw₀
  exact ⟨hK1, hKn, hmain.trans hcK, hc1, hc2⟩

/-! ### Multi-Stage Doubling AdaSVRG (`thm:adasvrg-doubling`) -/

private lemma integral_unifMeasure_dep_step_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)]
    [MeasurableSpace ((i : ι) → β i)] [MeasurableSingletonClass ((i : ι) → β i)]
    {α : Type*} (S : ((i : ι) → β i) → α) (j : ι)
    (hS : ∀ σ (b : β j), S (Function.update σ j b) = S σ) (F : α → β j → ℝ) :
    ∫ σ, F (S σ) (σ j) ∂(unifMeasure ((i : ι) → β i)) =
      ∫ σ, ((Fintype.card (β j) : ℝ)⁻¹ * ∑ b : β j, F (S σ) b)
        ∂(unifMeasure ((i : ι) → β i)) := by
  have hb_pos : (0 : ℝ) < Fintype.card (β j) := Nat.cast_pos.2 Fintype.card_pos
  rw [integral_unifMeasure_eq_avg, integral_unifMeasure_eq_avg]
  congr 1
  have hinv : ∀ p : ((i : ι) → β i) × β j,
      (Function.update (Function.update p.1 j p.2) j (p.1 j),
        Function.update p.1 j p.2 j) = p := fun ⟨σ, b⟩ ↦ by
    refine Prod.ext (funext fun k ↦ ?_) (by simp)
    by_cases hk : k = j <;> simp [hk]
  let e : (((i : ι) → β i) × β j) ≃ (((i : ι) → β i) × β j) :=
    ⟨fun p ↦ (Function.update p.1 j p.2, p.1 j),
      fun p ↦ (Function.update p.1 j p.2, p.1 j), hinv, hinv⟩
  have hsum : ∑ σ : (i : ι) → β i, ∑ b : β j, F (S σ) b =
      (Fintype.card (β j) : ℝ) * ∑ σ : (i : ι) → β i, F (S σ) (σ j) := calc
    ∑ σ, ∑ b, F (S σ) b
      = ∑ p : ((i : ι) → β i) × β j, F (S p.1) p.2 :=
          (Fintype.sum_prod_type (fun p : ((i : ι) → β i) × β j ↦ F (S p.1) p.2)).symm
    _ = ∑ p : ((i : ι) → β i) × β j, F (S (e p).1) ((e p).1 j) := by
          refine Finset.sum_congr rfl fun ⟨σ, b⟩ _ ↦ ?_
          change F (S σ) b = F (S (Function.update σ j b)) (Function.update σ j b j)
          rw [Function.update_self, hS σ b]
    _ = ∑ p : ((i : ι) → β i) × β j, F (S p.1) (p.1 j) := Fintype.sum_equiv e _ _ fun _ ↦ rfl
    _ = ∑ σ : (i : ι) → β i, ∑ _b : β j, F (S σ) (σ j) := Fintype.sum_prod_type _
    _ = (Fintype.card (β j) : ℝ) * ∑ σ : (i : ι) → β i, F (S σ) (σ j) := by
          simp [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  rw [← Finset.mul_sum, hsum]; field_simp [hb_pos.ne']

private lemma multiStageSeq_update_of_le {d n K I : ℕ} (v : AdaVariant)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℕ → ℝ) (δ : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ω : (i : Fin I) → Fin K → Fin (multiStageInnerLen i.1) → Fin n)
    (j : Fin I) (ω' : Fin K → Fin (multiStageInnerLen j.1) → Fin n) :
    ∀ r : ℕ, r ≤ j.1 →
      multiStageSeq v X g η δ w₀ (Function.update ω j ω') r =
        multiStageSeq v X g η δ w₀ ω r := by
  intro r; induction r with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have hiI : i < I := lt_of_lt_of_le (by omega) j.2.le
    have hij : (⟨i, hiI⟩ : Fin I) ≠ j := fun h ↦ by
      have : i = j.1 := congrArg Fin.val h; omega
    rw [multiStageSeq_succ_of_lt _ _ _ _ _ _ _ hiI,
      multiStageSeq_succ_of_lt _ _ _ _ _ _ _ hiI, ih (by omega), Function.update_of_ne hij]

private lemma sub_le_c_of_base {d n : ℕ} (hn : 0 < n) {X : Set (EuclideanSpace ℝ (Fin d))}
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax) (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X)
    {ηMin ηMax : ℝ} (hηMin : 0 < ηMin) (hη_le : ηMin ≤ ηMax) :
    TauCeti.finiteSumObj f w₀ - TauCeti.finiteSumObj f wStar ≤
      adaRhoRange D ηMin ηMax Lmax ^ 2 * (1 + Real.sqrt 5) := by
  have hF_smooth := TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth
  have hsub := hF_smooth.sub_le_half_mul_norm_sub_sq_of_isMin hmin w₀
  have hnorm : ‖w₀ - wStar‖ ^ 2 ≤ D ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hdiam w₀ hw₀ wStar hwStar) 2
  have hηMax_pos : 0 < ηMax := hηMin.trans_le hη_le
  have hdiff : (D ^ 2 / ηMax + 2 * ηMax) ^ 2 - 8 * D ^ 2 = (D ^ 2 / ηMax - 2 * ηMax) ^ 2 := by
    field_simp [hηMax_pos.ne']; ring
  have hamgm1 : 8 * D ^ 2 ≤ (D ^ 2 / ηMax + 2 * ηMax) ^ 2 := by
    linarith [sq_nonneg (D ^ 2 / ηMax - 2 * ηMax)]
  have hamgm3 : (D ^ 2 / ηMax + 2 * ηMax) ^ 2 ≤ (D ^ 2 / ηMin + 2 * ηMax) ^ 2 :=
    pow_le_pow_left₀ (by positivity)
      (by linarith [div_le_div_of_nonneg_left (sq_nonneg D) hηMin hη_le]) 2
  have hρ_sq : 8 * Lmax * D ^ 2 ≤ adaRhoRange D ηMin ηMax Lmax ^ 2 := by
    rw [adaRhoRange_def, mul_pow, Real.sq_sqrt hL.le]; nlinarith [hL.le]
  have hstep1 : Lmax / 2 * ‖w₀ - wStar‖ ^ 2 ≤ 8 * Lmax * D ^ 2 := by nlinarith [hL.le]
  have hstep2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + Real.sqrt 5 by
    linarith [Real.sqrt_nonneg 5]) (sq_nonneg (adaRhoRange D ηMin ηMax Lmax))
  linarith

private lemma multiStage_gradCalls_le {n K : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let I := multiStageHorizon ε
    (2 ^ I : ℝ)⁻¹ ≤ ε ∧
      ((multiStageGradCalls n K I : ℕ) : ℝ) ≤
        K * n * (Real.log (1 / ε) / Real.log 2 + 1) + 16 * K / ε := by
  intro I
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx_nn : 0 ≤ Real.log (1 / ε) / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((one_le_div hε).2 hε1)) hlog2.le
  have hI_ge : Real.log (1 / ε) / Real.log 2 ≤ I := by
    dsimp only [I]; rw [multiStageHorizon_def]; exact Nat.le_ceil _
  have h2pow : 1 / ε ≤ (2 : ℝ) ^ I := by
    have hlog : Real.log (1 / ε) ≤ (I : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).1 hI_ge
    rw [← Real.log_pow] at hlog
    have hexp := Real.exp_le_exp.2 hlog
    rwa [Real.exp_log (div_pos one_pos hε), Real.exp_log (by positivity)] at hexp
  have hinv_le : (2 ^ I : ℝ)⁻¹ ≤ ε := by
    rw [inv_le_comm₀ (by positivity) hε]; rwa [one_div] at h2pow
  have hsum_pow : ∀ M : ℕ, ∑ i : Fin M, 2 ^ i.1 + 1 = 2 ^ M := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih => simp [Fin.sum_univ_castSucc, pow_succ]; linarith
  have hcalls_eq : (multiStageGradCalls n K I : ℝ) + 8 * K = K * n * I + 8 * K * (2 : ℝ) ^ I := by
    have hnat : multiStageGradCalls n K I + 8 * K = K * n * I + 8 * K * 2 ^ I := by
      rw [multiStageGradCalls_def]
      have h2 : ∑ i : Fin I, K * (2 * 2 ^ (i.1 + 2)) = 8 * K * ∑ i : Fin I, 2 ^ i.1 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [pow_add]; ring
      have h1 : ∑ i : Fin I, K * (n + 2 * multiStageInnerLen i.1) =
          K * n * I + 8 * K * ∑ i : Fin I, 2 ^ i.1 := by
        simp_rw [multiStageInnerLen_def, mul_add, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [h2]; ring
      rw [h1, ← hsum_pow I]; ring
    exact_mod_cast hnat
  have hI_lt : (I : ℝ) ≤ Real.log (1 / ε) / Real.log 2 + 1 := by
    dsimp only [I]; rw [multiStageHorizon_def]; exact (Nat.ceil_lt_add_one hx_nn).le
  have hpow_le : 8 * (K : ℝ) * ((2 : ℝ) ^ I - 1) ≤ 16 * K / ε := by
    by_cases hI0 : I = 0
    · rw [hI0]; simp only [pow_zero, sub_self, mul_zero]; positivity
    · have hI_pos : 0 < I := Nat.pos_of_ne_zero hI0
      have hsub_lt : ((I - 1 : ℕ) : ℝ) ≤ Real.log (1 / ε) / Real.log 2 := by
        rw [Nat.cast_sub hI_pos, Nat.cast_one]; linarith
      have hlog1 : ((I - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (1 / ε) :=
        (le_div_iff₀ hlog2).1 hsub_lt
      rw [← Real.log_pow] at hlog1
      have hpow1 : (2 : ℝ) ^ (I - 1) ≤ 1 / ε := by
        have hexp := Real.exp_le_exp.2 hlog1
        rwa [Real.exp_log (by positivity), Real.exp_log (div_pos one_pos hε)] at hexp
      have hpowI : (2 : ℝ) ^ I ≤ 2 / ε := by
        calc (2 : ℝ) ^ I = 2 * (2 : ℝ) ^ (I - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hI_pos, pow_succ']
          _ ≤ 2 * (1 / ε) := by linarith
          _ = 2 / ε := by ring
      have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      have h16 : 8 * (K : ℝ) * (2 / ε) = 16 * K / ε := by ring
      nlinarith
  have hmul := mul_le_mul_of_nonneg_left hI_lt (by positivity : 0 ≤ (K : ℝ) * (n : ℝ))
  exact ⟨hinv_le, by linarith⟩

private lemma thm_adasvrg_doubling_core {d n K : ℕ} (hn : 0 < n) (hK : 3 ≤ K) (v : AdaVariant)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η : ℕ → ℕ → ℝ} {ηMin ηMax δ : ℝ}
    (hηMin : 0 < ηMin) (hη_le : ηMin ≤ ηMax)
    (hδ : v ≠ .scalar → 0 < δ) (hd : v ≠ .scalar → 0 < d)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hη : ∀ i < multiStageHorizon ε, ∀ k < K, η i k ∈ Icc ηMin ηMax) :
    let τ : ℝ :=
      if v = .scalar then adaRhoRange D ηMin ηMax Lmax
      else adaRhoPrimeRange D ηMin ηMax d Lmax
    let b : ℝ := if v = .scalar then 0 else (d : ℝ) * δ
    let c : ℝ := τ ^ 2 * (1 + Real.sqrt 5) + τ * Real.sqrt (b / Lmax)
    let fObj := TauCeti.finiteSumObj f
    let I := multiStageHorizon ε
    let Ω := (i : Fin I) → Fin K → Fin (multiStageInnerLen i.1) → Fin n
    ∫ ω : Ω, (fObj (multiStageAdaSVRG v X g η δ w₀ ω) - fObj wStar) ∂(unifMeasure Ω) ≤
        c * ε ∧
      ((multiStageGradCalls n K I : ℕ) : ℝ) ≤
        K * n * (Real.log (1 / ε) / Real.log 2 + 1) + 16 * K / ε := by
  intro τ b c fObj I Ω
  have hK_pos : 0 < K := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : ∀ i : Fin I, Nonempty (Fin K → Fin (multiStageInnerLen i.1) → Fin n) :=
    fun _ ↦ inferInstance
  have : Nonempty Ω := inferInstance
  have : IsProbabilityMeasure (unifMeasure Ω) := isProbabilityMeasure_unifMeasure _
  let μ := unifMeasure Ω
  have hτ_nn : 0 ≤ τ := by
    by_cases hv : v = .scalar <;> simp only [τ, hv, ↓reduceIte]
    · exact adaRhoRange_nonneg hηMin hη_le
    · exact adaRhoPrimeRange_nonneg hηMin hη_le d Lmax
  have hb_nn : 0 ≤ b := by
    by_cases hv : v = .scalar <;> simp only [b, hv, ↓reduceIte]
    · exact le_rfl
    · have := hδ hv; positivity
  have hc_ge : τ ^ 2 * (1 + Real.sqrt 5) ≤ c := by
    have : 0 ≤ τ * Real.sqrt (b / Lmax) := mul_nonneg hτ_nn (Real.sqrt_nonneg _)
    linarith
  have hc_nn : 0 ≤ c := le_trans (by positivity) hc_ge
  let Δ : ℕ → ℝ := fun i ↦ ∫ ω : Ω, (fObj (multiStageSeq v X g η δ w₀ ω i) - fObj wStar) ∂μ
  have hΔ0 : Δ 0 ≤ c := by
    have heq : Δ 0 = fObj w₀ - fObj wStar := by
      simp only [Δ, multiStageSeq_zero]
      rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
    rw [heq]
    have hbase := sub_le_c_of_base hn hdiam hL hsmooth hmin hwStar hw₀ hηMin hη_le
    by_cases hv : v = .scalar
    · have : τ = adaRhoRange D ηMin ηMax Lmax := by simp [τ, hv]
      rw [this] at hc_ge; linarith
    · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd hv
      have h1 : 0 ≤ D ^ 2 / ηMin + 2 * ηMax := by
        have := div_nonneg (sq_nonneg D) hηMin.le; linarith
      have hρ_le : adaRhoRange D ηMin ηMax Lmax ≤ τ := by
        simp only [τ, hv, ↓reduceIte, adaRhoRange_def, adaRhoPrimeRange_def]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith [hL.le])) h1
      have hsq := pow_le_pow_left₀
        (adaRhoRange_nonneg (D := D) (Lmax := Lmax) hηMin hη_le) hρ_le 2
      have hmul := mul_le_mul_of_nonneg_right hsq
        (by positivity : 0 ≤ 1 + Real.sqrt 5)
      linarith
  have h5 : (8 : ℝ) ≤ (1 + Real.sqrt 5) * K := by
    have hsqrt5 : (5 / 3 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
    have hK3 : (3 : ℝ) ≤ K := by exact_mod_cast hK
    nlinarith
  have hΔ_ind : ∀ i ≤ I, Δ i ≤ c / 2 ^ i := by
    intro i hi
    induction i with
    | zero => simpa using hΔ0
    | succ i ih =>
      have hiI : i < I := hi
      have ih' := ih hiI.le
      let j : Fin I := ⟨i, hiI⟩
      let S : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ multiStageSeq v X g η δ w₀ ω i
      have hS : ∀ ω ω', S (Function.update ω j ω') = S ω :=
        fun ω ω' ↦ multiStageSeq_update_of_le v X g η δ w₀ ω j ω' i le_rfl
      have hsucc : ∀ ω : Ω,
          multiStageSeq v X g η δ w₀ ω (i + 1) = adaSVRGAvg v X g (η i) δ (S ω) (ω j) :=
        fun ω ↦ multiStageSeq_succ_of_lt v X g η δ w₀ ω hiI
      have hdep := integral_unifMeasure_dep_step_eq S j hS
        (fun w ω_i ↦ fObj (adaSVRGAvg v X g (η i) δ w ω_i) - fObj wStar)
      dsimp only [j] at hdep
      have hm_pos : 0 < multiStageInnerLen i := by rw [multiStageInnerLen_def]; positivity
      have hm_real : (multiStageInnerLen i : ℝ) = (2 : ℝ) ^ (i + 2) := by
        rw [multiStageInnerLen_def]; push_cast; rfl
      have hpt : ∀ ω : Ω,
          (Fintype.card (Fin K → Fin (multiStageInnerLen i) → Fin n) : ℝ)⁻¹ *
              ∑ ω_i : Fin K → Fin (multiStageInnerLen i) → Fin n,
                (fObj (adaSVRGAvg v X g (η i) δ (S ω) ω_i) - fObj wStar) ≤
            c / 2 ^ (i + 2) +
              τ * Real.sqrt (2 * (fObj (S ω) - fObj wStar)) /
                Real.sqrt ((2 : ℝ) ^ (i + 2) * K) := fun ω ↦ by
        rw [← integral_unifMeasure_eq_avg]
        have hSw : S ω ∈ X := multiStageSeq_mem v hXcl hXconv g η δ hδ hK_pos hw₀ ω i hiI.le
        simpa only [c, τ, b, hm_real] using apdx_prop_adasvrg_core hn hm_pos hK_pos v hXcl
          hXconv hdiam hL hconv hsmooth hmin hwStar hηMin hη_le (hη i hiI) hδ hSw
      have hint := MeasureTheory.integral_mono (μ := μ)
        Integrable.of_finite Integrable.of_finite hpt
      rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const, smul_eq_mul,
        probReal_univ, one_mul] at hint
      have hpull :
          ∫ ω : Ω, τ * Real.sqrt (2 * (fObj (S ω) - fObj wStar)) /
              Real.sqrt ((2 : ℝ) ^ (i + 2) * K) ∂μ =
            τ * Real.sqrt 2 *
              (∫ ω : Ω, Real.sqrt (fObj (S ω) - fObj wStar) ∂μ) /
              Real.sqrt ((2 : ℝ) ^ (i + 2) * K) := by
        rw [MeasureTheory.integral_div]
        have hsq2 : ∀ ω : Ω, Real.sqrt (2 * (fObj (S ω) - fObj wStar)) =
            Real.sqrt 2 * Real.sqrt (fObj (S ω) - fObj wStar) :=
          fun ω ↦ Real.sqrt_mul (by norm_num) _
        simp_rw [hsq2, ← mul_assoc]; rw [integral_const_mul]
      rw [hpull] at hint
      have hjens := integral_sqrt_le_sqrt_integral
        (Z := fun ω : Ω ↦ fObj (S ω) - fObj wStar) fun ω ↦ sub_nonneg.2 (hmin (Set.mem_univ _))
      have hterm1 : τ * Real.sqrt 2 * (∫ ω : Ω, Real.sqrt (fObj (S ω) - fObj wStar) ∂μ) /
            Real.sqrt ((2 : ℝ) ^ (i + 2) * K) ≤
          τ * Real.sqrt 2 * Real.sqrt (c / 2 ^ i) / Real.sqrt ((2 : ℝ) ^ (i + 2) * K) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hjens.trans (Real.sqrt_le_sqrt ih')) (mul_nonneg hτ_nn (Real.sqrt_nonneg 2)))
          (Real.sqrt_nonneg _)
      have hterm3 : τ * Real.sqrt 2 * Real.sqrt (c / 2 ^ i) /
            Real.sqrt ((2 : ℝ) ^ (i + 2) * K) ≤ c / 2 ^ (i + 2) := by
        have hLHS_nn : 0 ≤ τ * Real.sqrt 2 * Real.sqrt (c / 2 ^ i) /
            Real.sqrt ((2 : ℝ) ^ (i + 2) * K) := by positivity
        have hRHS_nn : 0 ≤ c / (2 : ℝ) ^ (i + 2) := by positivity
        rw [← abs_of_nonneg hLHS_nn, ← abs_of_nonneg hRHS_nn, ← sq_le_sq, div_pow, mul_pow,
          mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity), div_pow]
        have hτc : 8 * τ ^ 2 ≤ c * (K : ℝ) := by
          have h1 : τ ^ 2 * ((1 + Real.sqrt 5) * K) ≤ c * K := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc_ge (Nat.cast_nonneg K)
          have h2 : 8 * τ ^ 2 ≤ τ ^ 2 * ((1 + Real.sqrt 5) * K) := by
            rw [mul_comm 8 (τ ^ 2)]; exact mul_le_mul_of_nonneg_left h5 (sq_nonneg τ)
          linarith
        have hK_real : (0 : ℝ) < K := Nat.cast_pos.2 hK_pos
        have h2i_pos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
        have h2i2_eq : (2 : ℝ) ^ (i + 2) = 4 * (2 : ℝ) ^ i := by rw [pow_add]; ring
        rw [h2i2_eq]
        calc τ ^ 2 * 2 * (c / (2 : ℝ) ^ i) / (4 * (2 : ℝ) ^ i * K)
            = (8 * τ ^ 2) * c / (16 * ((2 : ℝ) ^ i) ^ 2 * K) := by ring
          _ ≤ (c * K) * c / (16 * ((2 : ℝ) ^ i) ^ 2 * K) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hτc hc_nn) (by positivity)
          _ = c ^ 2 / (4 * (2 : ℝ) ^ i) ^ 2 := by field_simp [hK_real.ne', h2i_pos.ne']; ring
      have hΔ_eq : Δ (i + 1) =
          ∫ ω : Ω, ((Fintype.card (Fin K → Fin (multiStageInnerLen i) → Fin n) : ℝ)⁻¹ *
            ∑ ω_i : Fin K → Fin (multiStageInnerLen i) → Fin n,
              (fObj (adaSVRGAvg v X g (η i) δ (S ω) ω_i) - fObj wStar)) ∂μ := by
        have h1 : Δ (i + 1) =
            ∫ ω : Ω, (fObj (adaSVRGAvg v X g (η i) δ (S ω) (ω j)) - fObj wStar) ∂μ := by
          dsimp only [Δ]; simp_rw [hsucc]
        exact h1.trans hdep
      have hcomb : Δ (i + 1) ≤ c / 2 ^ (i + 2) + c / 2 ^ (i + 2) := by rw [hΔ_eq]; linarith
      refine hcomb.trans_eq ?_; rw [pow_succ (2 : ℝ) (i + 1)]; ring
  obtain ⟨hinv_le, hcalls_le⟩ := multiStage_gradCalls_le (n := n) (K := K) hε hε1
  have hI_bound : Δ I ≤ c * ε := by
    have h1 := hΔ_ind I le_rfl
    have h2 : c / (2 : ℝ) ^ I = c * ((2 : ℝ) ^ I)⁻¹ := div_eq_mul_inv _ _
    have h3 := mul_le_mul_of_nonneg_left hinv_le hc_nn
    linarith
  exact ⟨by simpa [multiStageAdaSVRG_def, Δ] using hI_bound, hcalls_le⟩

/-- **Theorem `thm:adasvrg-doubling` (scalar variant)** (`AdaSVRG.tex:85-88`,
`Proofs-AdaSVRG.tex:283-319`). -/
theorem thm_adasvrg_doubling_scalar {d n K : ℕ} (hn : 0 < n) (hK : 3 ≤ K)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η : ℕ → ℕ → ℝ} {ηMin ηMax : ℝ} (δ : ℝ)
    (hηMin : 0 < ηMin) (hη_le : ηMin ≤ ηMax)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hη : ∀ i < multiStageHorizon ε, ∀ k < K, η i k ∈ Icc ηMin ηMax) :
    let ρ := adaRhoRange D ηMin ηMax Lmax
    let fObj := TauCeti.finiteSumObj f
    let I := multiStageHorizon ε
    let Ω := (i : Fin I) → Fin K → Fin (multiStageInnerLen i.1) → Fin n
    ∫ ω : Ω, (fObj (multiStageAdaSVRG .scalar X g η δ w₀ ω) - fObj wStar)
          ∂(unifMeasure Ω) ≤
        (ρ ^ 2 * (1 + Real.sqrt 5)) * ε ∧
      ((multiStageGradCalls n K I : ℕ) : ℝ) ≤
        K * n * (Real.log (1 / ε) / Real.log 2 + 1) + 16 * K / ε := by
  simpa using thm_adasvrg_doubling_core hn hK .scalar hXcl hXconv hdiam hL hconv hsmooth hmin
    hwStar hηMin hη_le (δ := δ) (fun hne ↦ absurd rfl hne) (fun hne ↦ absurd rfl hne)
    hw₀ hε hε1 hη

/-- **Theorem `thm:adasvrg-doubling` (diagonal and full-matrix variants)**
(`Proofs-AdaSVRG.tex:280-282, 320-335`). -/
theorem thm_adasvrg_doubling_matrix {d n K : ℕ} (hd : 0 < d) (hn : 0 < n) (hK : 3 ≤ K)
    {v : AdaVariant} (hv : v ≠ .scalar)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η : ℕ → ℕ → ℝ} {ηMin ηMax δ : ℝ}
    (hηMin : 0 < ηMin) (hη_le : ηMin ≤ ηMax) (hδ : 0 < δ)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hη : ∀ i < multiStageHorizon ε, ∀ k < K, η i k ∈ Icc ηMin ηMax) :
    let ρ' := adaRhoPrimeRange D ηMin ηMax d Lmax
    let fObj := TauCeti.finiteSumObj f
    let I := multiStageHorizon ε
    let Ω := (i : Fin I) → Fin K → Fin (multiStageInnerLen i.1) → Fin n
    ∫ ω : Ω, (fObj (multiStageAdaSVRG v X g η δ w₀ ω) - fObj wStar) ∂(unifMeasure Ω) ≤
        (ρ' ^ 2 * (1 + Real.sqrt 5) + ρ' * Real.sqrt ((d : ℝ) * δ / Lmax)) * ε ∧
      ((multiStageGradCalls n K I : ℕ) : ℝ) ≤
        K * n * (Real.log (1 / ε) / Real.log 2 + 1) + 16 * K / ε := by
  simpa [hv] using thm_adasvrg_doubling_core hn hK v hXcl hXconv hdiam hL hconv hsmooth hmin
    hwStar hηMin hη_le (fun _ ↦ hδ) (fun _ ↦ hd) hw₀ hε hε1 hη

end Papers.arxiv_2102_09645
