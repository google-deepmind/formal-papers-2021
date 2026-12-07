module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Emmanuel Frion,
   Jean-Pierre Gazeau, "Quantum Description of Angles in the Plane", arXiv:2111.11501 (v2),
   https://arxiv.org/abs/2111.11501, DOI: https://doi.org/10.14311/AP.2022.62.0008. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11501.POVMsAndHolevo

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Dimensional Matrix Holevo Bijection

This module formalizes the one-to-one Holevo correspondence for matrix-valued POVMs in
Section 2.1 of Beneduci, Frion, and Gazeau, *Quantum Description of Angles in the Plane*
(`arXiv:2111.11501v2`), under standard Lean axioms.

## Main declarations

- `holevoEquiv`, `holevoEquiv_apply_real`: explicit bijection between normalized matrix POVMs
  `Set Ω → Matrix m m 𝕜` (vanishing on non-measurable sets) and affine maps
  `IsAffineStateMeasure` from finite-dimensional density matrices to probability measures on `Ω`
  over `[RCLike 𝕜]`.
- `exists_isMatrixPOVM_and_affineStateMeasure_witness`: non-vacuity witness on `Fin 2`.

## Source correspondence

`QuantumAnglesPlane.tex` (`arXiv:2111.11501v2`), Section 2.1,
lines 258–259 (Holevo bijection `F ↔ (ρ ↦ μ_ρ)` with `μ_ρ(Δ) = Re Tr(ρ F(Δ))`).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ComplexOrder ENNReal Matrix

namespace Papers.arxiv_2111_11501

section MatrixHolevoBijection

variable {Ω m 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]

private noncomputable def holevoMatrixToMeasure [Fintype m] [DecidableEq m]
    (F : {G : Set Ω → Matrix m m 𝕜 // IsMatrixPOVM G ∧ ∀ Δ, ¬ MeasurableSet Δ → G Δ = 0})
    (ρ : {M : Matrix m m 𝕜 // M.IsDensityMatrix}) : Measure Ω :=
  Measure.ofMeasurable
    (fun Δ _ ↦ ENNReal.ofReal (RCLike.re (ρ.1 * F.1 Δ).trace))
    (by simp [isMatrixPOVM_empty F.2.1])
    (fun Δ hΔ hdisj ↦ by
      let trCLM : Matrix m m 𝕜 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ RCLike.re (ρ.1 * M).trace
          map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun c A ↦ by
            simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
              RCLike.smul_re] }
      have hs : HasSum (fun n ↦ RCLike.re (ρ.1 * F.1 (Δ n)).trace)
          (RCLike.re (ρ.1 * F.1 (⋃ n, Δ n)).trace) :=
        trCLM.hasSum (F.2.1.hasSum hΔ hdisj)
      rw [← hs.tsum_eq]
      exact ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ posSemidef_re_trace_mul_nonneg ρ.2.posSemidef (F.2.1.posSemidef (hΔ n)))
        hs.summable)

private lemma holevoMatrixToMeasure_apply_real [Fintype m] [DecidableEq m]
    (F : {G : Set Ω → Matrix m m 𝕜 // IsMatrixPOVM G ∧ ∀ Δ, ¬ MeasurableSet Δ → G Δ = 0})
    (ρ : {M : Matrix m m 𝕜 // M.IsDensityMatrix}) {Δ : Set Ω} (hΔ : MeasurableSet Δ) :
    (holevoMatrixToMeasure F ρ).real Δ = RCLike.re (ρ.1 * F.1 Δ).trace := by
  rw [measureReal_def, holevoMatrixToMeasure, Measure.ofMeasurable_apply Δ hΔ,
    ENNReal.toReal_ofReal (posSemidef_re_trace_mul_nonneg ρ.2.posSemidef (F.2.1.posSemidef hΔ))]

private lemma holevoMatrixToMeasure_isAffine [Fintype m] [DecidableEq m]
    (F : {G : Set Ω → Matrix m m 𝕜 // IsMatrixPOVM G ∧ ∀ Δ, ¬ MeasurableSet Δ → G Δ = 0}) :
    IsAffineStateMeasure (holevoMatrixToMeasure F) := by
  rw [isAffineStateMeasure_iff]
  refine ⟨fun ρ ↦ ⟨?_⟩, fun ρ₁ ρ₂ t ht0 ht1 Δ hΔ ↦ ?_⟩
  · rw [holevoMatrixToMeasure, Measure.ofMeasurable_apply Set.univ MeasurableSet.univ,
      F.2.1.univ, Matrix.mul_one, ρ.2.re_trace, ENNReal.ofReal_one]
  · rw [holevoMatrixToMeasure_apply_real F _ hΔ, holevoMatrixToMeasure_apply_real F ρ₁ hΔ,
      holevoMatrixToMeasure_apply_real F ρ₂ hΔ]
    simp [Matrix.add_mul, Matrix.trace_add, Matrix.trace_smul, RCLike.smul_re]

private lemma trace_eq_ofReal_re_of_posSemidef [Fintype m] {A : Matrix m m 𝕜}
    (hA : A.PosSemidef) : A.trace = (RCLike.re A.trace : 𝕜) := by
  calc A.trace = ∑ i, A i i := rfl
    _ = ∑ i, (RCLike.re (A i i) : 𝕜) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hdiag : star (A i i) = A i i := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.isHermitian.eq i) i
        have him : RCLike.im (A i i) = 0 := RCLike.conj_eq_iff_im.mp hdiag
        exact (RCLike.re_add_im (A i i)).symm.trans (by simp [him])
    _ = (RCLike.re A.trace : 𝕜) := by simp [Matrix.trace, map_sum]

private lemma isDensityMatrix_inv_re_trace_smul [Fintype m] {A : Matrix m m 𝕜}
    (hA : A.PosSemidef) (htr : RCLike.re A.trace ≠ 0) :
    ((RCLike.re A.trace)⁻¹ • A).IsDensityMatrix := by
  classical
  have hpos : 0 < RCLike.re A.trace :=
    lt_of_le_of_ne (by simpa using posSemidef_re_trace_mul_nonneg hA Matrix.PosSemidef.one)
      (Ne.symm htr)
  refine Matrix.isDensityMatrix_iff.mpr ⟨hA.smul (inv_nonneg.mpr hpos.le), ?_⟩
  rw [Matrix.trace_smul, RCLike.real_smul_eq_coe_mul, trace_eq_ofReal_re_of_posSemidef hA]
  exact_mod_cast inv_mul_cancel₀ htr

private noncomputable def posFunctional [Fintype m]
    (Φ : {Ψ : {ρ : Matrix m m 𝕜 // ρ.IsDensityMatrix} → Measure Ω // IsAffineStateMeasure Ψ})
    (Δ : Set Ω) (A : Matrix m m 𝕜) : ℝ := by
  classical
  exact if hA : A.PosSemidef then
    if htr : RCLike.re A.trace = 0 then 0
    else RCLike.re A.trace * (Φ.1 ⟨(RCLike.re A.trace)⁻¹ • A,
      isDensityMatrix_inv_re_trace_smul hA htr⟩).real Δ
  else 0

private lemma posFunctional_nonneg [Fintype m]
    (Φ : {Ψ : {ρ : Matrix m m 𝕜 // ρ.IsDensityMatrix} → Measure Ω // IsAffineStateMeasure Ψ})
    (Δ : Set Ω) (A : Matrix m m 𝕜) : 0 ≤ posFunctional Φ Δ A := by
  classical
  dsimp only [posFunctional]
  split_ifs with hA htr
  · exact le_rfl
  · exact mul_nonneg (by simpa using posSemidef_re_trace_mul_nonneg hA Matrix.PosSemidef.one)
      measureReal_nonneg
  · exact le_rfl

private lemma posFunctional_eq_density [Fintype m]
    (Φ : {Ψ : {ρ : Matrix m m 𝕜 // ρ.IsDensityMatrix} → Measure Ω // IsAffineStateMeasure Ψ})
    (Δ : Set Ω) (ρ : {M : Matrix m m 𝕜 // M.IsDensityMatrix}) :
    posFunctional Φ Δ ρ.1 = (Φ.1 ρ).real Δ := by
  classical
  simp [posFunctional, ρ.2.posSemidef, ρ.2.re_trace]

private lemma posFunctional_add [Fintype m]
    (Φ : {Ψ : {ρ : Matrix m m 𝕜 // ρ.IsDensityMatrix} → Measure Ω // IsAffineStateMeasure Ψ})
    {Δ : Set Ω} (hΔ : MeasurableSet Δ) {A B : Matrix m m 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    posFunctional Φ Δ (A + B) = posFunctional Φ Δ A + posFunctional Φ Δ B := by
  classical
  have hAB : (A + B).PosSemidef := hA.add hB
  by_cases hA0 : RCLike.re A.trace = 0
  · have hAz : A = 0 := (Matrix.PosSemidef.re_trace_eq_zero_iff hA).mp hA0
    subst hAz; simp [posFunctional]
  · by_cases hB0 : RCLike.re B.trace = 0
    · have hBz : B = 0 := (Matrix.PosSemidef.re_trace_eq_zero_iff hB).mp hB0
      subst hBz; simp [posFunctional]
    · have htA : 0 < RCLike.re A.trace :=
        Matrix.PosSemidef.re_trace_pos_of_ne_zero hA (fun h ↦ hA0 (by simp [h]))
      have htB : 0 < RCLike.re B.trace :=
        Matrix.PosSemidef.re_trace_pos_of_ne_zero hB (fun h ↦ hB0 (by simp [h]))
      have htAB : RCLike.re (A + B).trace = RCLike.re A.trace + RCLike.re B.trace := by
        simp [Matrix.trace_add]
      have htAB_pos : 0 < RCLike.re (A + B).trace := by linarith
      let t := RCLike.re B.trace / RCLike.re (A + B).trace
      have ht0 : 0 ≤ t := div_nonneg htB.le htAB_pos.le
      have ht1 : t ≤ 1 := (div_le_one htAB_pos).mpr (by linarith)
      let ρ₁ : {M : Matrix m m 𝕜 // M.IsDensityMatrix} :=
        ⟨(RCLike.re A.trace)⁻¹ • A, isDensityMatrix_inv_re_trace_smul hA hA0⟩
      let ρ₂ : {M : Matrix m m 𝕜 // M.IsDensityMatrix} :=
        ⟨(RCLike.re B.trace)⁻¹ • B, isDensityMatrix_inv_re_trace_smul hB hB0⟩
      have h1t : 1 - t = RCLike.re A.trace / RCLike.re (A + B).trace := by
        dsimp only [t]; field_simp [htAB_pos.ne']; linarith
      have hcomb : (RCLike.re (A + B).trace)⁻¹ • (A + B) = (1 - t) • ρ₁.1 + t • ρ₂.1 := by
        rw [h1t]
        simp only [ρ₁, ρ₂, smul_add, smul_smul]
        congr 1
        · rw [div_eq_mul_inv, mul_comm, ← mul_assoc, inv_mul_cancel₀ hA0, one_mul]
        · dsimp only [t]; rw [div_eq_mul_inv, mul_comm, ← mul_assoc, inv_mul_cancel₀ hB0, one_mul]
      have haff := Φ.2.affine ρ₁ ρ₂ ht0 ht1 hΔ
      have hsub : (⟨(1 - t) • ρ₁.1 + t • ρ₂.1,
          Matrix.convex_setOf_isDensityMatrix ρ₁.2 ρ₂.2 (sub_nonneg.mpr ht1) ht0
            (sub_add_cancel 1 t)⟩ : {M : Matrix m m 𝕜 // M.IsDensityMatrix}) =
          ⟨(RCLike.re (A + B).trace)⁻¹ • (A + B),
            isDensityMatrix_inv_re_trace_smul hAB htAB_pos.ne'⟩ := Subtype.ext hcomb.symm
      rw [hsub] at haff
      simp only [posFunctional, hAB, hA, hB, htAB_pos.ne', hA0, hB0, ↓reduceDIte]
      rw [haff, h1t]
      dsimp only [t, ρ₁, ρ₂]
      field_simp [htAB_pos.ne']

private lemma posFunctional_smul [Fintype m]
    (Φ : {Ψ : {ρ : Matrix m m 𝕜 // ρ.IsDensityMatrix} → Measure Ω // IsAffineStateMeasure Ψ})
    (Δ : Set Ω) {A : Matrix m m 𝕜} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    posFunctional Φ Δ (c • A) = c * posFunctional Φ Δ A := by
  classical
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [posFunctional, Matrix.PosSemidef.zero]
  · by_cases hA0 : RCLike.re A.trace = 0
    · have hAz : A = 0 := (Matrix.PosSemidef.re_trace_eq_zero_iff hA).mp hA0
      subst hAz; simp [posFunctional]
    · have hcA : (c • A).PosSemidef := hA.smul hc
      have htr : RCLike.re (c • A).trace = c * RCLike.re A.trace := by
        simp [Matrix.trace_smul, RCLike.smul_re]
      have htr_ne : RCLike.re (c • A).trace ≠ 0 := by rw [htr]; exact mul_ne_zero hc_pos.ne' hA0
      have hsm : (RCLike.re (c • A).trace)⁻¹ • (c • A) = (RCLike.re A.trace)⁻¹ • A := by
        rw [htr, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc_pos.ne', mul_one]
      simp only [posFunctional, hcA, hA, htr_ne, hA0, ↓reduceDIte]
      have hsub : (⟨(RCLike.re (c • A).trace)⁻¹ • (c • A),
          isDensityMatrix_inv_re_trace_smul hcA htr_ne⟩ :
          {M : Matrix m m 𝕜 // M.IsDensityMatrix}) =
          ⟨(RCLike.re A.trace)⁻¹ • A, isDensityMatrix_inv_re_trace_smul hA hA0⟩ :=
        Subtype.ext hsm
      rw [hsub, htr, mul_assoc]

private noncomputable def hermFunLinear [Fintype m] [DecidableEq m]
    (Φ : {Ψ : {ρ : Matrix m m 𝕜 // ρ.IsDensityMatrix} → Measure Ω // IsAffineStateMeasure Ψ})
    {Δ : Set Ω} (hΔ : MeasurableSet Δ) : selfAdjoint (Matrix m m 𝕜) →ₗ[ℝ] ℝ where
  toFun B :=
    let hB : B.1.IsHermitian := B.2
    posFunctional Φ Δ hB.posSemidefPart - posFunctional Φ Δ hB.neg.posSemidefPart
  map_add' B₁ B₂ := by
    dsimp only
    have hB1 : B₁.1.IsHermitian := B₁.2
    have hB2 : B₂.1.IsHermitian := B₂.2
    have hB12 : (B₁ + B₂).1.IsHermitian := (B₁ + B₂).2
    have heq : hB12.posSemidefPart + (hB1.neg.posSemidefPart + hB2.neg.posSemidefPart) =
        (hB1.posSemidefPart + hB2.posSemidefPart) + hB12.neg.posSemidefPart := by
      have h1 : hB12.posSemidefPart + hB1.neg.posSemidefPart + hB2.neg.posSemidefPart =
          hB1.posSemidefPart + hB2.posSemidefPart + hB12.neg.posSemidefPart := by
        have hsub12 : hB12.posSemidefPart - hB12.neg.posSemidefPart = B₁.1 + B₂.1 :=
          hB12.posSemidefPart_sub_neg.trans (AddSubgroup.coe_add _ B₁ B₂)
        calc hB12.posSemidefPart + hB1.neg.posSemidefPart + hB2.neg.posSemidefPart
            = (hB12.posSemidefPart - hB12.neg.posSemidefPart) + hB12.neg.posSemidefPart +
                hB1.neg.posSemidefPart + hB2.neg.posSemidefPart := by abel
          _ = (B₁.1 + B₂.1) + hB12.neg.posSemidefPart + hB1.neg.posSemidefPart +
                hB2.neg.posSemidefPart := by rw [hsub12]
          _ = ((hB1.posSemidefPart - hB1.neg.posSemidefPart) +
                (hB2.posSemidefPart - hB2.neg.posSemidefPart)) + hB12.neg.posSemidefPart +
                hB1.neg.posSemidefPart + hB2.neg.posSemidefPart := by
              rw [hB1.posSemidefPart_sub_neg, hB2.posSemidefPart_sub_neg]
          _ = hB1.posSemidefPart + hB2.posSemidefPart + hB12.neg.posSemidefPart := by abel
      simpa only [add_assoc] using h1
    have hp := congrArg (posFunctional Φ Δ) heq
    rw [posFunctional_add Φ hΔ hB12.posSemidef_posSemidefPart
          (hB1.neg.posSemidef_posSemidefPart.add hB2.neg.posSemidef_posSemidefPart),
      posFunctional_add Φ hΔ hB1.neg.posSemidef_posSemidefPart hB2.neg.posSemidef_posSemidefPart,
      posFunctional_add Φ hΔ (hB1.posSemidef_posSemidefPart.add hB2.posSemidef_posSemidefPart)
        hB12.neg.posSemidef_posSemidefPart,
      posFunctional_add Φ hΔ hB1.posSemidef_posSemidefPart hB2.posSemidef_posSemidefPart] at hp
    linarith
  map_smul' c B := by
    dsimp only [RingHom.id_apply]; simp only [smul_eq_mul]
    have hB : B.1.IsHermitian := B.2
    have hcB : (c • B).1.IsHermitian := (c • B).2
    rcases le_total 0 c with hc | hc
    · have heq : hcB.posSemidefPart + c • hB.neg.posSemidefPart =
          c • hB.posSemidefPart + hcB.neg.posSemidefPart := by
        have h1 : hcB.posSemidefPart - hcB.neg.posSemidefPart =
            c • (hB.posSemidefPart - hB.neg.posSemidefPart) :=
          hcB.posSemidefPart_sub_neg.trans (congrArg (c • ·) hB.posSemidefPart_sub_neg.symm)
        rwa [smul_sub, sub_eq_sub_iff_add_eq_add] at h1
      have hp := congrArg (posFunctional Φ Δ) heq
      rw [posFunctional_add Φ hΔ hcB.posSemidef_posSemidefPart
            (hB.neg.posSemidef_posSemidefPart.smul hc),
        posFunctional_add Φ hΔ (hB.posSemidef_posSemidefPart.smul hc)
          hcB.neg.posSemidef_posSemidefPart,
        posFunctional_smul Φ Δ hB.neg.posSemidef_posSemidefPart hc,
        posFunctional_smul Φ Δ hB.posSemidef_posSemidefPart hc] at hp
      linarith
    · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
      have heq : hcB.posSemidefPart + (-c) • hB.posSemidefPart =
          (-c) • hB.neg.posSemidefPart + hcB.neg.posSemidefPart := by
        have h1 : hcB.posSemidefPart - hcB.neg.posSemidefPart =
            c • (hB.posSemidefPart - hB.neg.posSemidefPart) :=
          hcB.posSemidefPart_sub_neg.trans (congrArg (c • ·) hB.posSemidefPart_sub_neg.symm)
        rw [smul_sub] at h1
        have hneg : c • hB.posSemidefPart - c • hB.neg.posSemidefPart =
            (-c) • hB.neg.posSemidefPart - (-c) • hB.posSemidefPart := by
          simp only [neg_smul]; abel
        rwa [hneg, sub_eq_sub_iff_add_eq_add] at h1
      have hp := congrArg (posFunctional Φ Δ) heq
      rw [posFunctional_add Φ hΔ hcB.posSemidef_posSemidefPart
            (hB.posSemidef_posSemidefPart.smul hnc),
        posFunctional_add Φ hΔ (hB.neg.posSemidef_posSemidefPart.smul hnc)
          hcB.neg.posSemidef_posSemidefPart,
        posFunctional_smul Φ Δ hB.posSemidef_posSemidefPart hnc,
        posFunctional_smul Φ Δ hB.neg.posSemidef_posSemidefPart hnc] at hp
      linarith

private lemma hermFunLinear_apply_posSemidef [Fintype m] [DecidableEq m]
    (Φ : {Ψ : {ρ : Matrix m m 𝕜 // ρ.IsDensityMatrix} → Measure Ω // IsAffineStateMeasure Ψ})
    {Δ : Set Ω} (hΔ : MeasurableSet Δ) {A : Matrix m m 𝕜} (hA : A.PosSemidef) :
    hermFunLinear Φ hΔ ⟨A, hA.isHermitian⟩ = posFunctional Φ Δ A := by
  have h1 := Matrix.IsHermitian.posSemidefPart_eq_self_of_posSemidef hA
  have h2 : hA.isHermitian.neg.posSemidefPart = 0 := by
    have hs : hA.isHermitian.posSemidefPart - hA.isHermitian.neg.posSemidefPart = A :=
      hA.isHermitian.posSemidefPart_sub_neg
    rw [h1] at hs
    calc hA.isHermitian.neg.posSemidefPart
        = A - (A - hA.isHermitian.neg.posSemidefPart) := by abel
      _ = 0 := by rw [hs, sub_self]
  change posFunctional Φ Δ hA.isHermitian.posSemidefPart -
      posFunctional Φ Δ hA.isHermitian.neg.posSemidefPart = posFunctional Φ Δ A
  rw [h1, h2]
  simp [posFunctional, Matrix.PosSemidef.zero]

private lemma isHermitian_symmBasis [DecidableEq m] (i j : m) :
    (Matrix.single i j (1 : 𝕜) + Matrix.single j i (1 : 𝕜)).IsHermitian := by
  ext a b
  have hc : ∀ x y : m, star (if x = b ∧ y = a then (1 : 𝕜) else 0) =
      if y = a ∧ x = b then 1 else 0 := fun x y ↦ by
    by_cases h : y = a ∧ x = b
    · simp [h]
    · simp [h, show ¬(x = b ∧ y = a) from fun ⟨hx, hy⟩ ↦ h ⟨hy, hx⟩]
  simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.single_apply, star_add, hc]
  exact add_comm _ _

private lemma isHermitian_skewBasis [DecidableEq m] (i j : m) :
    ((RCLike.I : 𝕜) • Matrix.single i j (1 : 𝕜) -
      (RCLike.I : 𝕜) • Matrix.single j i (1 : 𝕜)).IsHermitian := by
  ext a b
  have h1 : (if j = b ∧ i = a then (1 : 𝕜) else 0) = if i = a ∧ j = b then 1 else 0 := by
    simp [and_comm]
  have h2 : (if i = b ∧ j = a then (1 : 𝕜) else 0) = if j = a ∧ i = b then 1 else 0 := by
    simp [and_comm]
  simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply,
    smul_eq_mul, map_sub, map_mul, RCLike.star_def, RCLike.conj_I,
    apply_ite (starRingEnd 𝕜), map_one, map_zero, h1, h2]
  ring

private noncomputable def holevoMatrix [Fintype m] [DecidableEq m]
    (Φ : {Ψ : {ρ : Matrix m m 𝕜 // ρ.IsDensityMatrix} → Measure Ω // IsAffineStateMeasure Ψ})
    (Δ : Set Ω) : Matrix m m 𝕜 := by
  classical
  exact if hΔ : MeasurableSet Δ then
    Matrix.of fun i j ↦
      ((hermFunLinear Φ hΔ ⟨Matrix.single i j 1 + Matrix.single j i 1,
        isHermitian_symmBasis i j⟩ / 2 : ℝ) : 𝕜) +
      ((hermFunLinear Φ hΔ ⟨(RCLike.I : 𝕜) • Matrix.single i j 1 -
        (RCLike.I : 𝕜) • Matrix.single j i 1,
        isHermitian_skewBasis i j⟩ / 2 : ℝ) : 𝕜) * RCLike.I
  else 0

private lemma holevoMatrix_isHermitian [Fintype m] [DecidableEq m]
    (Φ : {Ψ : {ρ : Matrix m m 𝕜 // ρ.IsDensityMatrix} → Measure Ω // IsAffineStateMeasure Ψ})
    (Δ : Set Ω) : (holevoMatrix Φ Δ).IsHermitian := by
  classical
  dsimp only [holevoMatrix]
  split_ifs with hΔ
  · ext j i
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    have hs : (⟨Matrix.single i j (1 : 𝕜) + Matrix.single j i 1,
        isHermitian_symmBasis i j⟩ : selfAdjoint (Matrix m m 𝕜)) =
        ⟨Matrix.single j i 1 + Matrix.single i j 1, isHermitian_symmBasis j i⟩ :=
      Subtype.ext (add_comm _ _)
    have ha : (⟨(RCLike.I : 𝕜) • Matrix.single i j 1 - (RCLike.I : 𝕜) • Matrix.single j i 1,
        isHermitian_skewBasis i j⟩ : selfAdjoint (Matrix m m 𝕜)) =
        -⟨(RCLike.I : 𝕜) • Matrix.single j i 1 - (RCLike.I : 𝕜) • Matrix.single i j 1,
          isHermitian_skewBasis j i⟩ := by
      ext a b; simp [sub_eq_add_neg]
    rw [hs, ha, map_neg]
    simp only [map_add, map_mul, RCLike.star_def, RCLike.conj_ofReal, RCLike.conj_I]
    push_cast; ring
  · exact Matrix.isHermitian_zero

private lemma trace_mul_holevoMatrix [Fintype m] [DecidableEq m]
    (Φ : {Ψ : {ρ : Matrix m m 𝕜 // ρ.IsDensityMatrix} → Measure Ω // IsAffineStateMeasure Ψ})
    {Δ : Set Ω} (hΔ : MeasurableSet Δ) (B : selfAdjoint (Matrix m m 𝕜)) :
    RCLike.re (B.1 * holevoMatrix Φ Δ).trace = hermFunLinear Φ hΔ B := by
  let L := hermFunLinear Φ hΔ
  let M := holevoMatrix Φ Δ
  let S : m → m → selfAdjoint (Matrix m m 𝕜) :=
    fun i j ↦ ⟨Matrix.single i j 1 + Matrix.single j i 1, isHermitian_symmBasis i j⟩
  let A : m → m → selfAdjoint (Matrix m m 𝕜) :=
    fun i j ↦ ⟨(RCLike.I : 𝕜) • Matrix.single i j 1 - (RCLike.I : 𝕜) • Matrix.single j i 1,
      isHermitian_skewBasis i j⟩
  have hM : ∀ i j, M i j =
      ((L (S i j) / 2 : ℝ) : 𝕜) + ((L (A i j) / 2 : ℝ) : 𝕜) * RCLike.I := fun i j ↦ by
    simp [M, holevoMatrix, hΔ, L, S, A]
  have hdecomp_mat : B.1 = ∑ i : m, ∑ j : m,
      ((RCLike.re (B.1 i j) / 2) • (S i j).1 + (RCLike.im (B.1 i j) / 2) • (A i j).1) := by
    ext a b
    have hB : B.1ᴴ = B.1 := B.2
    have hba : B.1 b a = star (B.1 a b) := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hB.symm b) a
    have hre_ba : RCLike.re (B.1 b a) = RCLike.re (B.1 a b) := by
      rw [hba, RCLike.star_def, RCLike.conj_re]
    have him_ba : RCLike.im (B.1 b a) = -RCLike.im (B.1 a b) := by
      rw [hba, RCLike.star_def, RCLike.conj_im]
    simp only [S, A, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.single_apply, RCLike.real_smul_eq_coe_mul, smul_eq_mul]
    have hterm : ∀ i j : m,
        (((RCLike.re (B.1 i j) / 2 : ℝ) : 𝕜) *
            ((if i = a ∧ j = b then (1 : 𝕜) else 0) +
              (if j = a ∧ i = b then (1 : 𝕜) else 0)) +
          ((RCLike.im (B.1 i j) / 2 : ℝ) : 𝕜) *
            (RCLike.I * (if i = a ∧ j = b then (1 : 𝕜) else 0) -
              RCLike.I * (if j = a ∧ i = b then (1 : 𝕜) else 0))) =
        (if i = a ∧ j = b then
          ((RCLike.re (B.1 a b) / 2 : ℝ) : 𝕜) +
            ((RCLike.im (B.1 a b) / 2 : ℝ) : 𝕜) * RCLike.I else 0) +
        (if i = b ∧ j = a then
          ((RCLike.re (B.1 b a) / 2 : ℝ) : 𝕜) -
            ((RCLike.im (B.1 b a) / 2 : ℝ) : 𝕜) * RCLike.I else 0) := by
      intro i j
      by_cases h1 : i = a ∧ j = b <;> by_cases h2 : j = a ∧ i = b
      · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, _⟩; simp; ring
      · rcases h1 with ⟨rfl, rfl⟩
        have hn : ¬(i = j ∧ j = i) := fun h ↦ h2 ⟨h.2, h.1⟩
        simp [h2, hn]
      · rcases h2 with ⟨rfl, rfl⟩; simp [h1]; ring
      · have hn : ¬(i = b ∧ j = a) := fun ⟨hi, hj⟩ ↦ h2 ⟨hj, hi⟩
        simp [h1, h2, hn]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs1 : (∑ i : m, ∑ j : m, if i = a ∧ j = b then
        ((RCLike.re (B.1 a b) / 2 : ℝ) : 𝕜) + ((RCLike.im (B.1 a b) / 2 : ℝ) : 𝕜) * RCLike.I
        else 0) = ((RCLike.re (B.1 a b) / 2 : ℝ) : 𝕜) +
          ((RCLike.im (B.1 a b) / 2 : ℝ) : 𝕜) * RCLike.I := by
      rw [Finset.sum_eq_single a (fun _ _ hi ↦ by simp [hi]) (fun h ↦ absurd (Finset.mem_univ a) h),
        Finset.sum_eq_single b] <;> simp +contextual
    have hs2 : (∑ i : m, ∑ j : m, if i = b ∧ j = a then
        ((RCLike.re (B.1 b a) / 2 : ℝ) : 𝕜) - ((RCLike.im (B.1 b a) / 2 : ℝ) : 𝕜) * RCLike.I
        else 0) = ((RCLike.re (B.1 b a) / 2 : ℝ) : 𝕜) -
          ((RCLike.im (B.1 b a) / 2 : ℝ) : 𝕜) * RCLike.I := by
      rw [Finset.sum_eq_single b (fun _ _ hi ↦ by simp [hi]) (fun h ↦ absurd (Finset.mem_univ b) h),
        Finset.sum_eq_single a] <;> simp +contextual
    rw [hs1, hs2, hre_ba, him_ba]
    have hadd : (((RCLike.re (B.1 a b) / 2 : ℝ) : 𝕜) +
        ((RCLike.im (B.1 a b) / 2 : ℝ) : 𝕜) * RCLike.I) +
        (((RCLike.re (B.1 a b) / 2 : ℝ) : 𝕜) -
        ((-RCLike.im (B.1 a b) / 2 : ℝ) : 𝕜) * RCLike.I) =
        (RCLike.re (B.1 a b) : 𝕜) + (RCLike.im (B.1 a b) : 𝕜) * RCLike.I := by
      push_cast; ring
    rw [hadd, RCLike.re_add_im]
  have coe_sum : ∀ (s : Finset m) (f : m → selfAdjoint (Matrix m m 𝕜)),
      ((∑ x ∈ s, f x : selfAdjoint (Matrix m m 𝕜)) : Matrix m m 𝕜) =
        ∑ x ∈ s, (f x : Matrix m m 𝕜) := fun s f ↦ by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, AddSubgroup.coe_add, ih]
  have hdecomp : B = ∑ i : m, ∑ j : m,
      ((RCLike.re (B.1 i j) / 2) • S i j + (RCLike.im (B.1 i j) / 2) • A i j) := by
    apply Subtype.ext
    rw [coe_sum]
    simp_rw [coe_sum, AddSubgroup.coe_add]
    exact hdecomp_mat
  have hS : ∀ i j, RCLike.re ((S i j).1 * M).trace = L (S i j) := by
    intro i j
    have htr : ((S i j).1 * M).trace = M j i + M i j := by
      rw [Matrix.trace]
      have h1 : ∀ a : m, (((Matrix.single i j (1 : 𝕜) + Matrix.single j i (1 : 𝕜)) * M) a a) =
          (if a = i then M j i else 0) + (if a = j then M i j else 0) := fun a ↦ by
        simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.single_apply, add_mul,
          ite_mul, one_mul, zero_mul, Finset.sum_add_distrib]
        congr 1 <;> [rw [Finset.sum_eq_single j]; rw [Finset.sum_eq_single i]] <;>
          simp +contextual [eq_comm]
      change ∑ a : m, ((Matrix.single i j (1 : 𝕜) + Matrix.single j i (1 : 𝕜)) * M) a a =
        M j i + M i j
      simp_rw [h1, Finset.sum_add_distrib]; simp
    rw [htr, hM j i, hM i j]
    have hs : S j i = S i j := Subtype.ext (add_comm _ _)
    have ha : A j i = -A i j := by ext x y; simp [A, sub_eq_add_neg]
    simp only [hs, ha, map_neg]
    rcases RCLike.I_mul_I (K := 𝕜) with hI | _
    · simp only [hI, mul_zero, add_zero, ← RCLike.ofReal_add, RCLike.ofReal_re]; ring
    · have hsum : ((L (S i j) / 2 : ℝ) : 𝕜) + ((-(L (A i j)) / 2 : ℝ) : 𝕜) * RCLike.I +
          (((L (S i j) / 2 : ℝ) : 𝕜) + ((L (A i j) / 2 : ℝ) : 𝕜) * RCLike.I) =
          (L (S i j) : 𝕜) := by push_cast; ring
      rw [hsum, RCLike.ofReal_re]
  have hA : ∀ i j, RCLike.re ((A i j).1 * M).trace = L (A i j) := by
    intro i j
    have htr : ((A i j).1 * M).trace = RCLike.I * M j i - RCLike.I * M i j := by
      rw [Matrix.trace]
      have h1 : ∀ a : m, ((((RCLike.I : 𝕜) • Matrix.single i j (1 : 𝕜) -
          (RCLike.I : 𝕜) • Matrix.single j i (1 : 𝕜)) * M) a a) =
          (if a = i then RCLike.I * M j i else 0) -
            (if a = j then RCLike.I * M i j else 0) := fun a ↦ by
        simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply,
          smul_eq_mul, sub_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
          Finset.sum_sub_distrib]
        congr 1 <;> [rw [Finset.sum_eq_single j]; rw [Finset.sum_eq_single i]] <;>
          simp +contextual [eq_comm]
      change ∑ a : m, (((RCLike.I : 𝕜) • Matrix.single i j (1 : 𝕜) -
        (RCLike.I : 𝕜) • Matrix.single j i (1 : 𝕜)) * M) a a = RCLike.I * M j i - RCLike.I * M i j
      simp_rw [h1, Finset.sum_sub_distrib]; simp
    rw [htr, hM j i, hM i j]
    have hs : S j i = S i j := Subtype.ext (add_comm _ _)
    have ha : A j i = -A i j := by ext x y; simp [A, sub_eq_add_neg]
    simp only [hs, ha, map_neg]
    rcases RCLike.I_mul_I (K := 𝕜) with hI | hI2
    · have hA0 : A i j = 0 := by ext x y; simp [A, hI]
      simp [hI, hA0]
    · have hcalc : RCLike.I * (((L (S i j) / 2 : ℝ) : 𝕜) +
          ((-(L (A i j)) / 2 : ℝ) : 𝕜) * RCLike.I) -
          RCLike.I * (((L (S i j) / 2 : ℝ) : 𝕜) +
          ((L (A i j) / 2 : ℝ) : 𝕜) * RCLike.I) =
          -(RCLike.I * RCLike.I) * (L (A i j) : 𝕜) := by push_cast; ring
      rw [hcalc, hI2, neg_neg, one_mul, RCLike.ofReal_re]
  let trM : selfAdjoint (Matrix m m 𝕜) →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ RCLike.re (X.1 * M).trace
      map_add' := fun X Y ↦ by simp [Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun c X ↦ by
        change RCLike.re ((c • X.1) * M).trace = c * RCLike.re (X.1 * M).trace
        simp [Matrix.trace_smul, RCLike.smul_re] }
  change trM B = L B
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hSi : trM (S i j) = L (S i j) := hS i j
  have hAi : trM (A i j) = L (A i j) := hA i j
  rw [hSi, hAi]

private lemma vecMulVec_star_posSemidef [Finite m] (v : m → 𝕜) :
    (Matrix.vecMulVec v (star v)).PosSemidef := by
  have := Fintype.ofFinite m
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w ↦ ?_
  · ext a b; simp [Matrix.vecMulVec_apply, mul_comm]
  · have hdot : (star w) ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ w) =
        star (star v ⬝ᵥ w) * (star v ⬝ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul, star_sum, star_mul, star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hdot]; exact star_mul_self_nonneg _

private lemma trace_vecMulVec_mul [Fintype m] (v w : m → 𝕜) (X : Matrix m m 𝕜) :
    (Matrix.vecMulVec v w * X).trace = w ⬝ᵥ (X *ᵥ v) := by
  have hL : (Matrix.vecMulVec v w * X).trace = ∑ a, ∑ b, (v a * w b) * X b a := by
    rw [Matrix.trace]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    change (Matrix.vecMulVec v w * X) a a = _; rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [Matrix.vecMulVec_apply]
  have hR : w ⬝ᵥ (X *ᵥ v) = ∑ b, ∑ a, w b * (X b a * v a) := by
    rw [dotProduct]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

private lemma im_dotProduct_mulVec_eq_zero_of_isHermitian [Fintype m] {M : Matrix m m 𝕜}
    (hM : M.IsHermitian) (v : m → 𝕜) : RCLike.im (star v ⬝ᵥ (M *ᵥ v)) = 0 := by
  have hstar : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ v) := by
    calc star (star v ⬝ᵥ (M *ᵥ v))
        = star (M *ᵥ v) ⬝ᵥ v := (Matrix.star_dotProduct (M *ᵥ v) v).symm
      _ = (star v ᵥ* Mᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
      _ = (star v ᵥ* M) ⬝ᵥ v := by rw [hM.eq]
      _ = star v ⬝ᵥ (M *ᵥ v) := (Matrix.dotProduct_mulVec (star v) M v).symm
  exact RCLike.conj_eq_iff_im.mp (by simpa [RCLike.star_def] using hstar)

private lemma holevoMatrix_posSemidef [Fintype m] [DecidableEq m]
    (Φ : {Ψ : {ρ : Matrix m m 𝕜 // ρ.IsDensityMatrix} → Measure Ω // IsAffineStateMeasure Ψ})
    (Δ : Set Ω) : (holevoMatrix Φ Δ).PosSemidef := by
  by_cases hΔ : MeasurableSet Δ
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (holevoMatrix_isHermitian Φ Δ) fun v ↦ ?_
    have hv := vecMulVec_star_posSemidef v
    have hre := trace_mul_holevoMatrix Φ hΔ ⟨Matrix.vecMulVec v (star v), hv.isHermitian⟩
    rw [hermFunLinear_apply_posSemidef Φ hΔ hv, trace_vecMulVec_mul] at hre
    have hnn : 0 ≤ RCLike.re (star v ⬝ᵥ (holevoMatrix Φ Δ *ᵥ v)) :=
      hre ▸ posFunctional_nonneg Φ Δ (Matrix.vecMulVec v (star v))
    have him := im_dotProduct_mulVec_eq_zero_of_isHermitian (holevoMatrix_isHermitian Φ Δ) v
    exact RCLike.le_iff_re_im.mpr ⟨by simpa using hnn, by simpa using him.symm⟩
  · simp [holevoMatrix, hΔ, Matrix.PosSemidef.zero]

private lemma hermFunLinear_hasSum [Fintype m] [DecidableEq m]
    (Φ : {Ψ : {ρ : Matrix m m 𝕜 // ρ.IsDensityMatrix} → Measure Ω // IsAffineStateMeasure Ψ})
    {Δ : ℕ → Set Ω} (hΔ : ∀ n, MeasurableSet (Δ n)) (hdisj : Pairwise (Disjoint on Δ))
    (B : selfAdjoint (Matrix m m 𝕜)) :
    HasSum (fun n ↦ hermFunLinear Φ (hΔ n) B)
      (hermFunLinear Φ (MeasurableSet.iUnion hΔ) B) := by
  have hpos : ∀ (A : Matrix m m 𝕜) (hA : A.PosSemidef),
      HasSum (fun n ↦ posFunctional Φ (Δ n) A) (posFunctional Φ (⋃ n, Δ n) A) := by
    intro A hA
    by_cases htr : RCLike.re A.trace = 0
    · simp [posFunctional, hA, htr, hasSum_zero]
    · simp only [posFunctional, hA, htr, ↓reduceDIte]
      let ρ : {M : Matrix m m 𝕜 // M.IsDensityMatrix} :=
        ⟨(RCLike.re A.trace)⁻¹ • A, isDensityMatrix_inv_re_trace_smul hA htr⟩
      have := Φ.2.isProbabilityMeasure ρ
      have hμ : (∑' n, Φ.1 ρ (Δ n)) = Φ.1 ρ (⋃ n, Δ n) := (measure_iUnion hdisj hΔ).symm
      have hne : (∑' n, Φ.1 ρ (Δ n)) ≠ ⊤ := hμ ▸ measure_ne_top (Φ.1 ρ) _
      have hs : Summable fun n ↦ (Φ.1 ρ).real (Δ n) := ENNReal.summable_toReal hne
      have hhas : HasSum (fun n ↦ (Φ.1 ρ).real (Δ n)) ((Φ.1 ρ).real (⋃ n, Δ n)) := by
        rw [measureReal_def, ← hμ, ENNReal.tsum_toReal_eq (fun n ↦ measure_ne_top (Φ.1 ρ) (Δ n))]
        exact hs.hasSum
      exact hhas.mul_left (RCLike.re A.trace)
  have hB : B.1.IsHermitian := B.2
  exact (hpos hB.posSemidefPart hB.posSemidef_posSemidefPart).sub
    (hpos hB.neg.posSemidefPart hB.neg.posSemidef_posSemidefPart)

private lemma matrix_eq_of_re_trace_mul_eq [Fintype m] {M₁ M₂ : Matrix m m 𝕜}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian)
    (heq : ∀ ρ : {M : Matrix m m 𝕜 // M.IsDensityMatrix},
      RCLike.re (ρ.1 * M₁).trace = RCLike.re (ρ.1 * M₂).trace) : M₁ = M₂ := by
  classical
  let D := M₁ - M₂
  have hD : D.IsHermitian := hM₁.sub hM₂
  have hdiag : ∀ v : m → 𝕜, RCLike.re (star v ⬝ᵥ (D *ᵥ v)) = 0 := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · have hv_psd := vecMulVec_star_posSemidef v
      have htr_pos : 0 < RCLike.re (Matrix.vecMulVec v (star v)).trace := by
        refine Matrix.PosSemidef.re_trace_pos_of_ne_zero hv_psd fun h0 ↦ hv ?_
        ext a; have haa := congrFun (congrFun h0 a) a
        simp only [Matrix.vecMulVec_apply, Matrix.zero_apply, Pi.star_apply] at haa
        exact (mul_eq_zero.mp haa).elim id star_eq_zero.mp
      let ρ : {M : Matrix m m 𝕜 // M.IsDensityMatrix} :=
        ⟨(RCLike.re (Matrix.vecMulVec v (star v)).trace)⁻¹ • Matrix.vecMulVec v (star v),
          isDensityMatrix_inv_re_trace_smul hv_psd htr_pos.ne'⟩
      have hsub : RCLike.re (ρ.1 * D).trace = 0 := by
        rw [show ρ.1 * D = ρ.1 * M₁ - ρ.1 * M₂ by simp [D, Matrix.mul_sub],
          Matrix.trace_sub, map_sub, heq ρ, sub_self]
      have hmul0 : (RCLike.re (Matrix.vecMulVec v (star v)).trace)⁻¹ *
          RCLike.re (star v ⬝ᵥ (D *ᵥ v)) = 0 := by
        simpa [ρ, Matrix.smul_mul, Matrix.trace_smul, RCLike.smul_re,
          trace_vecMulVec_mul] using hsub
      exact (mul_eq_zero.mp hmul0).resolve_left (inv_ne_zero htr_pos.ne')
  have hquad : ∀ v : m → 𝕜, star v ⬝ᵥ (D *ᵥ v) = 0 := fun v ↦ by
    rw [← RCLike.re_add_im (star v ⬝ᵥ (D *ᵥ v)), hdiag v,
      im_dotProduct_mulVec_eq_zero_of_isHermitian hD v]; simp
  have hsingle : ∀ a b : m, star (Pi.single a (1 : 𝕜)) ⬝ᵥ (D *ᵥ Pi.single b 1) = D a b :=
    fun a b ↦ by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hquad_add : ∀ u w : m → 𝕜, star u ⬝ᵥ (D *ᵥ w) + star w ⬝ᵥ (D *ᵥ u) = 0 := fun u w ↦ by
    have h := hquad (u + w)
    have h1 : star (u + w) ⬝ᵥ (D *ᵥ (u + w)) = star u ⬝ᵥ (D *ᵥ u) + star u ⬝ᵥ (D *ᵥ w) +
        star w ⬝ᵥ (D *ᵥ u) + star w ⬝ᵥ (D *ᵥ w) := by
      simp only [star_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct]; ring
    rw [h1, hquad u, hquad w] at h; linear_combination h
  have hD0 : D = 0 := by
    ext i j
    have hsum : D i j + D j i = 0 := by
      have h := hquad_add (Pi.single i 1) (Pi.single j 1); rwa [hsingle i j, hsingle j i] at h
    rcases RCLike.I_mul_I (K := 𝕜) with hI | hI2
    · have hji : D j i = D i j := by
        have h := congrFun (congrFun hD.eq j) i
        have hs : star (D i j) = D i j := by
          rw [← RCLike.re_add_im (D i j), hI, mul_zero, add_zero, RCLike.star_def,
            RCLike.conj_ofReal]
        simpa [Matrix.conjTranspose_apply, hs] using h.symm
      rw [hji] at hsum
      exact (mul_eq_zero.mp (by linear_combination hsum : (2 : 𝕜) * D i j = 0)).resolve_left
        two_ne_zero
    · have hdiff : RCLike.I * D i j - RCLike.I * D j i = 0 := by
        have h := hquad_add (Pi.single i 1) ((RCLike.I : 𝕜) • Pi.single j 1)
        have hsl : star ((RCLike.I : 𝕜) • Pi.single j (1 : 𝕜)) =
            (-RCLike.I : 𝕜) • star (Pi.single j (1 : 𝕜)) := by
          ext x; by_cases hx : x = j <;> simp [hx, RCLike.star_def, RCLike.conj_I]
        rw [Matrix.mulVec_smul, dotProduct_smul, hsl, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          hsingle i j, hsingle j i] at h; linear_combination h
      have hsub : D i j - D j i = 0 := by
        have hmul := congrArg (RCLike.I * ·) hdiff
        have hc : RCLike.I * (RCLike.I * D i j - RCLike.I * D j i) =
            -(RCLike.I * RCLike.I) * (D j i - D i j) := by ring
        rw [hc, hI2, neg_neg, one_mul, mul_zero] at hmul
        exact neg_eq_zero.mp (by linear_combination hmul)
      exact (mul_eq_zero.mp (by linear_combination hsum + hsub :
        (2 : 𝕜) * D i j = 0)).resolve_left two_ne_zero
  exact sub_eq_zero.mp hD0

private lemma holevoMatrix_isMatrixPOVM [Fintype m] [DecidableEq m]
    (Φ : {Ψ : {ρ : Matrix m m 𝕜 // ρ.IsDensityMatrix} → Measure Ω // IsAffineStateMeasure Ψ}) :
    IsMatrixPOVM (holevoMatrix Φ) := by
  rw [isMatrixPOVM_iff]
  refine ⟨fun Δ _ ↦ holevoMatrix_posSemidef Φ Δ, ?_, fun Δ hΔ hdisj ↦ ?_⟩
  · refine matrix_eq_of_re_trace_mul_eq (holevoMatrix_isHermitian Φ Set.univ)
      Matrix.isHermitian_one fun ρ ↦ ?_
    have h := trace_mul_holevoMatrix Φ MeasurableSet.univ ⟨ρ.1, ρ.2.isHermitian⟩
    rw [hermFunLinear_apply_posSemidef Φ MeasurableSet.univ ρ.2.posSemidef,
      posFunctional_eq_density] at h
    have := Φ.2.isProbabilityMeasure ρ
    rw [h, measureReal_def, measure_univ, ENNReal.toReal_one, Matrix.mul_one, ρ.2.re_trace]
  · have hsum : ∀ i j : m, HasSum (fun n ↦ (holevoMatrix Φ (Δ n) i j) • Matrix.single i j (1 : 𝕜))
        ((holevoMatrix Φ (⋃ n, Δ n) i j) • Matrix.single i j (1 : 𝕜)) := by
      intro i j
      let E : ℝ × ℝ →L[ℝ] Matrix m m 𝕜 := LinearMap.toContinuousLinearMap
        { toFun := fun p ↦ (((p.1 / 2 : ℝ) : 𝕜) + ((p.2 / 2 : ℝ) : 𝕜) * RCLike.I) •
            Matrix.single i j (1 : 𝕜)
          map_add' := fun p q ↦ by
            simp only [Prod.fst_add, Prod.snd_add, ← add_smul]; congr 1; push_cast; ring
          map_smul' := fun c p ↦ by
            ext a b
            simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul,
              Matrix.smul_apply, Matrix.single_apply, RCLike.real_smul_eq_coe_mul]
            split_ifs <;> [ (simp only [mul_one]; push_cast; ring); simp only [mul_zero] ] }
      let Sij : selfAdjoint (Matrix m m 𝕜) :=
        ⟨Matrix.single i j 1 + Matrix.single j i 1, isHermitian_symmBasis i j⟩
      let Aij : selfAdjoint (Matrix m m 𝕜) :=
        ⟨(RCLike.I : 𝕜) • Matrix.single i j 1 - (RCLike.I : 𝕜) • Matrix.single j i 1,
          isHermitian_skewBasis i j⟩
      have hhs := E.hasSum ((hermFunLinear_hasSum Φ hΔ hdisj Sij).prodMk
        (hermFunLinear_hasSum Φ hΔ hdisj Aij))
      have hfun : (fun n ↦ (holevoMatrix Φ (Δ n) i j) • Matrix.single i j (1 : 𝕜)) =
          fun n ↦ E (hermFunLinear Φ (hΔ n) Sij, hermFunLinear Φ (hΔ n) Aij) := by
        ext n a b; simp [E, holevoMatrix, hΔ n, Sij, Aij, Matrix.single_apply]
      have hlim : (holevoMatrix Φ (⋃ n, Δ n) i j) • Matrix.single i j (1 : 𝕜) =
          E (hermFunLinear Φ (MeasurableSet.iUnion hΔ) Sij,
            hermFunLinear Φ (MeasurableSet.iUnion hΔ) Aij) := by
        ext a b; simp [E, holevoMatrix, MeasurableSet.iUnion hΔ, Sij, Aij, Matrix.single_apply]
      rwa [hfun, hlim]
    have hdecomp : ∀ M : Matrix m m 𝕜,
        ∑ i : m, ∑ j : m, M i j • Matrix.single i j (1 : 𝕜) = M := fun M ↦ by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_eq_single a (fun _ _ hi ↦ by simp [hi]) (fun h ↦ absurd (Finset.mem_univ a) h),
        Finset.sum_eq_single b] <;> simp +contextual
    have hsum_all := hasSum_sum (s := Finset.univ) fun i _ ↦
      hasSum_sum (s := Finset.univ) fun j _ ↦ hsum i j
    simpa only [hdecomp] using hsum_all

private lemma holevoMatrix_nonMeas [Fintype m] [DecidableEq m]
    (Φ : {Ψ : {ρ : Matrix m m 𝕜 // ρ.IsDensityMatrix} → Measure Ω // IsAffineStateMeasure Ψ})
    {Δ : Set Ω} (hΔ : ¬ MeasurableSet Δ) : holevoMatrix Φ Δ = 0 := by simp [holevoMatrix, hΔ]

/-- The Holevo bijection (Section 2.1): one-to-one correspondence between matrix-valued
normalized POVMs (vanishing on non-measurable sets) and affine maps from density matrices to
probability measures. -/
noncomputable def holevoEquiv [Fintype m] [DecidableEq m] :
    {G : Set Ω → Matrix m m 𝕜 // IsMatrixPOVM G ∧ ∀ Δ, ¬ MeasurableSet Δ → G Δ = 0} ≃
      {Ψ : {ρ : Matrix m m 𝕜 // ρ.IsDensityMatrix} → Measure Ω // IsAffineStateMeasure Ψ} where
  toFun F := ⟨holevoMatrixToMeasure F, holevoMatrixToMeasure_isAffine F⟩
  invFun Φ := ⟨holevoMatrix Φ, holevoMatrix_isMatrixPOVM Φ, fun _ hΔ ↦ holevoMatrix_nonMeas Φ hΔ⟩
  left_inv F := by
    refine Subtype.ext (funext fun Δ ↦ ?_)
    change holevoMatrix _ Δ = F.1 Δ
    by_cases hΔ : MeasurableSet Δ
    · refine matrix_eq_of_re_trace_mul_eq (holevoMatrix_isHermitian _ Δ)
        (F.2.1.posSemidef hΔ).isHermitian fun ρ ↦ ?_
      have h := trace_mul_holevoMatrix ⟨holevoMatrixToMeasure F, holevoMatrixToMeasure_isAffine F⟩
        hΔ ⟨ρ.1, ρ.2.isHermitian⟩
      rw [hermFunLinear_apply_posSemidef _ hΔ ρ.2.posSemidef, posFunctional_eq_density] at h
      rw [h, holevoMatrixToMeasure_apply_real F ρ hΔ]
    · rw [holevoMatrix_nonMeas _ hΔ, F.2.2 Δ hΔ]
  right_inv Φ := by
    refine Subtype.ext (funext fun ρ ↦ Measure.ext fun Δ hΔ ↦ ?_)
    change holevoMatrixToMeasure _ ρ Δ = Φ.1 ρ Δ
    have h := trace_mul_holevoMatrix Φ hΔ ⟨ρ.1, ρ.2.isHermitian⟩
    rw [hermFunLinear_apply_posSemidef Φ hΔ ρ.2.posSemidef, posFunctional_eq_density] at h
    have := Φ.2.isProbabilityMeasure ρ
    dsimp only [holevoMatrixToMeasure]
    rw [Measure.ofMeasurable_apply Δ hΔ, h, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top (Φ.1 ρ) Δ)]

@[simp]
theorem holevoEquiv_apply_real [Fintype m] [DecidableEq m]
    (F : {G : Set Ω → Matrix m m 𝕜 // IsMatrixPOVM G ∧ ∀ Δ, ¬ MeasurableSet Δ → G Δ = 0})
    (ρ : {M : Matrix m m 𝕜 // M.IsDensityMatrix}) {Δ : Set Ω} (hΔ : MeasurableSet Δ) :
    ((holevoEquiv F).1 ρ).real Δ = RCLike.re (ρ.1 * F.1 Δ).trace :=
  holevoMatrixToMeasure_apply_real F ρ hΔ

/-- Non-vacuity witness for `IsMatrixPOVM`, `IsAffineStateMeasure`, and `holevoEquiv`. -/
theorem exists_isMatrixPOVM_and_affineStateMeasure_witness :
    ∃ (F : {G : Set Bool → Matrix (Fin 2) (Fin 2) ℝ //
        IsMatrixPOVM G ∧ ∀ Δ, ¬ MeasurableSet Δ → G Δ = 0})
      (ρ : {M : Matrix (Fin 2) (Fin 2) ℝ // M.IsDensityMatrix}),
      ((holevoEquiv F).1 ρ).real {true} = 1 / 2 ∧
        ((holevoEquiv F).1 ρ).real {false} = 1 / 2 := by
  classical
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
  let P₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 1 1 1
  let G : Set Bool → Matrix (Fin 2) (Fin 2) ℝ :=
    fun Δ ↦ (if true ∈ Δ then P₀ else 0) + (if false ∈ Δ then P₁ else 0)
  have h0 : P₀ = Matrix.vecMulVec (Pi.single 0 (1 : ℝ)) (star (Pi.single 0 1)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₀, Matrix.vecMulVec_apply]
  have h1 : P₁ = Matrix.vecMulVec (Pi.single 1 (1 : ℝ)) (star (Pi.single 1 1)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₁, Matrix.vecMulVec_apply]
  have hP₀ : P₀.PosSemidef := h0 ▸ vecMulVec_star_posSemidef _
  have hP₁ : P₁.PosSemidef := h1 ▸ vecMulVec_star_posSemidef _
  have hG : IsMatrixPOVM G := by
    rw [isMatrixPOVM_iff]
    refine ⟨fun Δ _ ↦ ?_, ?_, fun Δ _ hdisj ↦ ?_⟩
    · have ha : (if true ∈ Δ then P₀ else 0).PosSemidef := by
        split_ifs <;> simp [hP₀, Matrix.PosSemidef.zero]
      have hb : (if false ∈ Δ then P₁ else 0).PosSemidef := by
        split_ifs <;> simp [hP₁, Matrix.PosSemidef.zero]
      exact ha.add hb
    · ext i j; fin_cases i <;> fin_cases j <;> simp [G, P₀, P₁]
    · have hsum_pt : ∀ (b : Bool) (P : Matrix (Fin 2) (Fin 2) ℝ),
          HasSum (fun n ↦ if b ∈ Δ n then P else 0) (if b ∈ ⋃ n, Δ n then P else 0) := by
        intro b P; by_cases hb : b ∈ ⋃ n, Δ n
        · rcases Set.mem_iUnion.mp hb with ⟨k, hk⟩
          have hne : ∀ n ≠ k, (if b ∈ Δ n then P else 0) = 0 := fun n hn ↦
            ite_eq_right fun h ↦ Set.disjoint_left.mp (hdisj hn) h hk
          simpa [hb, hk] using hasSum_single k hne
        · have hzero : ∀ n, (if b ∈ Δ n then P else 0) = 0 := fun n ↦
            ite_eq_right fun h ↦ hb (Set.mem_iUnion.mpr ⟨n, h⟩)
          simp [hb, hzero]
      exact (hsum_pt true P₀).add (hsum_pt false P₁)
  let ρ : {M : Matrix (Fin 2) (Fin 2) ℝ // M.IsDensityMatrix} :=
    ⟨(1 / 2 : ℝ) • 1, Matrix.isDensityMatrix_iff.mpr ⟨Matrix.PosSemidef.one.smul (by norm_num), by
      rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]; norm_num⟩⟩
  refine ⟨⟨G, hG, fun Δ hΔ ↦ absurd MeasurableSet.of_discrete hΔ⟩, ρ, ?_, ?_⟩
  · rw [holevoEquiv_apply_real _ ρ (MeasurableSet.singleton true)]; simp [ρ, G, P₀, P₁]
  · rw [holevoEquiv_apply_real _ ρ (MeasurableSet.singleton false)]; simp [ρ, G, P₀, P₁]

end MatrixHolevoBijection
end Papers.arxiv_2111_11501
end
