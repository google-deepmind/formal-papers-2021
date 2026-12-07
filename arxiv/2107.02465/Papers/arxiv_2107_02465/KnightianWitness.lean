module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingshang Hu, Xiaojuan Li, Xinpeng Li, "A
   note on the convergence rate of Peng's law of large numbers under sublinear expectations",
   arXiv:2107.02465, https://arxiv.org/abs/2107.02465. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02465.KnightianSpace

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Concrete Complete Sublinear Expectation Space Witness

This module instantiates the complete sublinear expectation space `knightianSpace` with the
Rademacher coordinate sequence `{rad i}` and proves `exists_sublinearExpectation_witness`,
demonstrating joint non-vacuity of the hypotheses in Theorem 3.1,
Corollary 3.1, and Remark 3.1 of Hu, Li, and Li
(`arXiv:2107.02465`) on a non-degenerate space with distinct lower and upper means
`μ_lo = -1/2 < 1/2 = μ_hi`, upper variance `σ̄^2 = 1`, and quadratic uniform integrability.

## Main declarations

* `Papers.«arxiv-2107.02465».exists_sublinearExpectation_witness`: joint non-vacuity witness for
  Theorem 3.1, Corollary 3.1, and Remark 3.1.

## Source correspondence

* Theorem 3.1, Corollary 3.1, Remark 3.1:
  `exists_sublinearExpectation_witness`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2107_02465

section KnightianWitness

private lemma rad_mem_knightianSpace (i : ℕ) : rad i ∈ knightianSpace.carrier := by
  refine mem_knightianSpace_of_bounded (measurable_rad i).aestronglyMeasurable 1 fun ω ↦ ?_
  rw [rad_apply, abs_boolBit (ω i)]

private lemma rad_upperMean (i : ℕ) :
    knightianSpace.expect ⟨rad i, rad_mem_knightianSpace i⟩ = 1 / 2 := by
  have hmem : (fun ω ↦ (fun x : Fin (i + 1) → Bool ↦
      boolBit (x ⟨i, Nat.lt_succ_self i⟩)) (restrictFin (i + 1) ω)) ∈ knightianSpace.carrier :=
    rad_mem_knightianSpace i
  have h1 := knightianExpect_fin_eq_dpExpect (i + 1)
    (fun x : Fin (i + 1) → Bool ↦ boolBit (x ⟨i, Nat.lt_succ_self i⟩)) hmem
  rw [dpExpect_single_coord (f := boolBit)] at h1
  have hstep : stepExpect boolBit = 1 / 2 := by
    rw [stepExpect_apply, boolBit_true, boolBit_false]
    norm_num
  exact h1.trans hstep

private lemma rad_lowerMean (i : ℕ) :
    -knightianSpace.expect
      ⟨fun ω ↦ -rad i ω, knightianSpace.carrier.neg_mem (rad_mem_knightianSpace i)⟩ = -1 / 2 := by
  have hmem : (fun ω ↦ (fun x : Fin (i + 1) → Bool ↦
      -boolBit (x ⟨i, Nat.lt_succ_self i⟩)) (restrictFin (i + 1) ω)) ∈ knightianSpace.carrier :=
    knightianSpace.carrier.neg_mem (rad_mem_knightianSpace i)
  have h1 := knightianExpect_fin_eq_dpExpect (i + 1)
    (fun x : Fin (i + 1) → Bool ↦ -boolBit (x ⟨i, Nat.lt_succ_self i⟩)) hmem
  rw [dpExpect_single_coord (f := fun b ↦ -boolBit b)] at h1
  have hstep : stepExpect (fun b ↦ -boolBit b) = 1 / 2 := by
    rw [stepExpect_apply, boolBit_true, boolBit_false]
    norm_num
  have hexp : knightianSpace.expect
      ⟨fun ω ↦ -rad i ω, knightianSpace.carrier.neg_mem (rad_mem_knightianSpace i)⟩ = 1 / 2 :=
    h1.trans hstep
  rw [hexp]
  ring

private lemma rad_identicallyDistributed (i : ℕ) :
    IdenticallyDistributed knightianSpace (rad i) (rad 0) := by
  intro φ _ hmem_i hmem_0
  have h1 := knightianExpect_fin_eq_dpExpect (i + 1)
    (fun x : Fin (i + 1) → Bool ↦ φ (boolBit (x ⟨i, Nat.lt_succ_self i⟩))) hmem_i
  have h2 := knightianExpect_fin_eq_dpExpect 1
    (fun x : Fin 1 → Bool ↦ φ (boolBit (x ⟨0, Nat.lt_succ_self 0⟩))) hmem_0
  rw [dpExpect_single_coord (f := fun b ↦ φ (boolBit b))] at h1 h2
  exact h1.trans h2.symm

private lemma rad_isSeqIndependent : IsSeqIndependent knightianSpace rad := by
  intro n _ φ hφ
  have hS := isSublinearExpectationSpace_knightianSpace
  have hSlice : ∀ x : Fin n → ℝ,
      (fun ω ↦ φ (x, rad n ω)) ∈ knightianSpace.carrier :=
    fun x ↦ hS.comp_one_mem (IsBoundedLipschitz.slice_right hφ _) (rad_mem_knightianSpace n)
  have hSliceBool : ∀ x : Fin n → Bool,
      (fun ω ↦ φ (fun i : Fin n ↦ boolBit (x i), rad n ω)) ∈ knightianSpace.carrier :=
    fun x ↦ hSlice (fun i : Fin n ↦ boolBit (x i))
  have hJoint : (fun ω ↦ φ (fun i : Fin n ↦ rad i.1 ω, rad n ω)) ∈ knightianSpace.carrier := by
    let ψ : (Fin (n + 1) → ℝ) → ℝ := fun v ↦ φ (fun i : Fin n ↦ v i.castSucc, v (Fin.last n))
    have hψ : IsBoundedLipschitz ψ := by
      obtain ⟨⟨B, hB⟩, ⟨L, hL0, hL⟩⟩ := hφ
      refine ⟨⟨B, fun v ↦ hB _⟩, ⟨L, hL0, fun u v ↦ ?_⟩⟩
      refine (hL _ _).trans (mul_le_mul_of_nonneg_left ?_ hL0)
      rw [Prod.dist_eq, max_le_iff]
      refine ⟨(dist_pi_le_iff dist_nonneg).mpr fun i ↦ dist_le_pi_dist u v i.castSucc,
        dist_le_pi_dist u v (Fin.last n)⟩
    have heq : (fun ω ↦ φ (fun i : Fin n ↦ rad i.1 ω, rad n ω)) =
        fun ω ↦ ψ (fun i : Fin (n + 1) ↦ rad i.1 ω) := by
      ext ω; rfl
    rw [heq]
    exact hS.comp_mem hψ fun i ↦ rad_mem_knightianSpace i.1
  have hIter_bl := hS.isBoundedLipschitz_iteratedSlice φ hφ (rad_mem_knightianSpace n)
  have hIter : (fun ω ↦ knightianSpace.expect
      ⟨fun ω' ↦ φ (fun i : Fin n ↦ rad i.1 ω, rad n ω'),
        hS.comp_one_mem (IsBoundedLipschitz.slice_right hφ _) (rad_mem_knightianSpace n)⟩) ∈
      knightianSpace.carrier :=
    hS.comp_mem hIter_bl fun i : Fin n ↦ rad_mem_knightianSpace i.1
  refine ⟨hSlice, hJoint, hIter, ?_⟩
  let G : (Fin (n + 1) → Bool) → ℝ := fun x ↦
    φ (fun i : Fin n ↦ boolBit (x i.castSucc), boolBit (x (Fin.last n)))
  have hleft : knightianSpace.expect ⟨fun ω ↦ φ (fun i : Fin n ↦ rad i.1 ω, rad n ω), hJoint⟩ =
      dpExpect (n + 1) G :=
    knightianExpect_fin_eq_dpExpect (n + 1) G hJoint
  have hslice_dp : ∀ x : Fin n → Bool,
      knightianSpace.expect ⟨fun ω' ↦ φ (fun i : Fin n ↦ boolBit (x i), rad n ω'), hSliceBool x⟩ =
        stepExpect (fun b : Bool ↦ G (Fin.snoc (α := fun _ ↦ Bool) x b)) := fun x ↦ by
    let g₁ : (Fin (n + 1) → Bool) → ℝ := fun z ↦
      φ (fun i : Fin n ↦ boolBit (x i), boolBit (z (Fin.last n)))
    have h1 := knightianExpect_fin_eq_dpExpect (n + 1) g₁ (hSliceBool x)
    rw [dpExpect_single_coord (f := fun b ↦ φ (fun i : Fin n ↦ boolBit (x i), boolBit b))] at h1
    refine h1.trans (congrArg stepExpect (funext fun b ↦ ?_))
    dsimp only [G]
    congr 1
    ext i
    · simp only [Fin.snoc_castSucc]
    · simp only [Fin.snoc_last]
  have hright : knightianSpace.expect ⟨fun ω ↦ knightianSpace.expect
        ⟨fun ω' ↦ φ (fun i : Fin n ↦ rad i.1 ω, rad n ω'),
          hS.comp_one_mem (IsBoundedLipschitz.slice_right hφ _)
            (rad_mem_knightianSpace n)⟩, hIter⟩ =
      dpExpect (n + 1) G := by
    let H : (Fin n → Bool) → ℝ :=
      fun x ↦ stepExpect (fun b : Bool ↦ G (Fin.snoc (α := fun _ ↦ Bool) x b))
    have hpt : (fun ω ↦ knightianSpace.expect
          ⟨fun ω' ↦ φ (fun i : Fin n ↦ rad i.1 ω, rad n ω'),
            hS.comp_one_mem (IsBoundedLipschitz.slice_right hφ _) (rad_mem_knightianSpace n)⟩) =
        fun ω ↦ H (restrictFin n ω) := funext fun ω ↦ hslice_dp (restrictFin n ω)
    have hmemH : (fun ω ↦ H (restrictFin n ω)) ∈ knightianSpace.carrier := hpt ▸ hIter
    have hcongr : knightianSpace.expect ⟨fun ω ↦ knightianSpace.expect
          ⟨fun ω' ↦ φ (fun i : Fin n ↦ rad i.1 ω, rad n ω'),
            hS.comp_one_mem (IsBoundedLipschitz.slice_right hφ _)
              (rad_mem_knightianSpace n)⟩, hIter⟩ =
        knightianSpace.expect ⟨fun ω ↦ H (restrictFin n ω), hmemH⟩ := by
      congr 1; exact Subtype.ext hpt
    exact hcongr.trans (knightianExpect_fin_eq_dpExpect n H hmemH)
  exact hleft.trans hright.symm

private lemma rad_sq_mem (i : ℕ) :
    (fun ω ↦ |rad i ω| ^ (2 : ℝ)) ∈ knightianSpace.carrier := by
  have heq : (fun ω ↦ |rad i ω| ^ (2 : ℝ)) = fun _ ↦ (1 : ℝ) := by
    ext ω
    rw [Real.rpow_two, sq_abs, rad_sq]
  rw [heq]
  exact isSublinearExpectationSpace_knightianSpace.const_mem 1

private lemma rad_walleyUpperVariance :
    walleyUpperVariance isSublinearExpectationSpace_knightianSpace
      (rad_mem_knightianSpace 0) (rad_sq_mem 0) = 1 := by
  rw [walleyUpperVariance_def, rad_lowerMean 0, rad_upperMean 0]
  have heq : (fun μ : ℝ ↦ knightianSpace.expect ⟨fun ω ↦ |rad 0 ω - μ| ^ (2 : ℝ),
        sq_sub_const_mem isSublinearExpectationSpace_knightianSpace
          (rad_mem_knightianSpace 0) (rad_sq_mem 0) μ⟩) '' Set.Icc (-1 / 2 : ℝ) (1 / 2) =
      (fun μ : ℝ ↦ 1 + μ ^ 2 + |μ|) '' Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    refine Set.image_congr fun μ _ ↦ ?_
    have hfin : (fun ω ↦ |rad 0 ω - μ| ^ (2 : ℝ)) =
        fun ω ↦ (fun x : Fin 1 → Bool ↦ (boolBit (x 0) - μ) ^ 2) (restrictFin 1 ω) := by
      ext ω; rw [Real.rpow_two, sq_abs]; rfl
    have hmem : (fun ω ↦ (fun x : Fin 1 → Bool ↦ (boolBit (x 0) - μ) ^ 2)
        (restrictFin 1 ω)) ∈ knightianSpace.carrier :=
      hfin ▸ sq_sub_const_mem isSublinearExpectationSpace_knightianSpace
        (rad_mem_knightianSpace 0) (rad_sq_mem 0) μ
    have hcongr : knightianSpace.expect ⟨fun ω ↦ |rad 0 ω - μ| ^ (2 : ℝ),
          sq_sub_const_mem isSublinearExpectationSpace_knightianSpace
            (rad_mem_knightianSpace 0) (rad_sq_mem 0) μ⟩ =
        knightianSpace.expect ⟨fun ω ↦ (fun x : Fin 1 → Bool ↦
          (boolBit (x 0) - μ) ^ 2) (restrictFin 1 ω), hmem⟩ := by
      congr 1; exact Subtype.ext hfin
    have hdp : dpExpect 1 (fun x : Fin 1 → Bool ↦ (boolBit (x 0) - μ) ^ 2) =
        1 + μ ^ 2 + |μ| := by
      have h0 : (0 : Fin 1) = Fin.last 0 := rfl
      rw [dpExpect_succ, dpExpect_zero, stepExpect_apply]
      have ht : (Fin.snoc (α := fun _ ↦ Bool) Fin.elim0 true 0) = true := by
        rw [h0, Fin.snoc_last]
      have hf : (Fin.snoc (α := fun _ ↦ Bool) Fin.elim0 false 0) = false := by
        rw [h0, Fin.snoc_last]
      rw [ht, hf, boolBit_true, boolBit_false]
      rcases le_total 0 μ with hμ | hμ
      · rw [abs_of_nonneg hμ, max_eq_right (by nlinarith)]
        ring
      · rw [abs_of_nonpos hμ, max_eq_left (by nlinarith)]
        ring
    exact hcongr.trans ((knightianExpect_fin_eq_dpExpect 1
      (fun x : Fin 1 → Bool ↦ (boolBit (x 0) - μ) ^ 2) hmem).trans hdp)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have h1_mem : (1 : ℝ) ∈ (fun μ : ℝ ↦ 1 + μ ^ 2 + |μ|) '' Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
    ⟨0, h0_mem, by norm_num⟩
  rw [heq]
  exact le_antisymm
    (csInf_le ⟨1, by rintro _ ⟨μ, _, rfl⟩; linarith [sq_nonneg μ, abs_nonneg μ]⟩ h1_mem)
    (le_csInf ⟨1, h1_mem⟩ (by rintro _ ⟨μ, _, rfl⟩; linarith [sq_nonneg μ, abs_nonneg μ]))

private lemma rad_credalUpperVariance :
    credalUpperVariance knightianSpace (rad 0) = 1 := by
  have hle : credalUpperVariance knightianSpace (rad 0) ≤ 1 :=
    (credalUpperVariance_le_walleyUpperVariance isSublinearExpectationSpace_knightianSpace
      (rad_mem_knightianSpace 0) (rad_sq_mem 0)).trans_eq rad_walleyUpperVariance
  let f : (ℕ → Bool) → (Fin 1 → ℝ) := fun ω _ ↦ rad 0 ω
  have hf_meas : Measurable f := measurable_pi_iff.mpr fun _ ↦ measurable_rad 0
  let P₀Prob : ProbabilityMeasure (ℕ → Bool) := ⟨fairProd, inferInstance⟩
  let Pstar : ProbabilityMeasure (Fin 1 → ℝ) := P₀Prob.map f
  have hPstar_mem : Pstar ∈ credalSet knightianSpace (fun _ : Fin 1 ↦ rad 0) := by
    intro φ hφ hmem
    have hpt : (fun ω ↦ φ (f ω)) =
        fun ω ↦ (fun x : Fin 1 → Bool ↦ φ (fun _ ↦ boolBit (x 0))) (restrictFin 1 ω) := rfl
    have hint_eq : ∫ ω, φ (f ω) ∂fairProd =
        fairFinSum 1 (fun x : Fin 1 → Bool ↦ φ (fun _ ↦ boolBit (x 0))) := by
      rw [hpt]
      exact integral_restrictFin_eq_fairFinSum 1 (fun x : Fin 1 → Bool ↦ φ (fun _ ↦ boolBit (x 0)))
    rw [MeasureTheory.ProbabilityMeasure.toMeasure_map,
      show (P₀Prob : Measure (ℕ → Bool)) = fairProd from rfl,
      MeasureTheory.integral_map hf_meas.aemeasurable
        (IsBoundedLipschitz.continuous hφ).aestronglyMeasurable,
      hint_eq, fairFinSum_succ]
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    have hconst1 : fairFinSum 0
        (fun x : Fin 0 → Bool ↦ φ fun _ ↦ boolBit (Fin.snoc (α := fun _ ↦ Bool) x true 0)) =
        φ (fun _ ↦ 1) := by rw [h0]; rfl
    have hconst0 : fairFinSum 0
        (fun x : Fin 0 → Bool ↦ φ fun _ ↦ boolBit (Fin.snoc (α := fun _ ↦ Bool) x false 0)) =
        φ (fun _ ↦ -1) := by rw [h0]; rfl
    rw [hconst1, hconst0]
    have hdp : knightianSpace.expect ⟨fun ω ↦ φ (fun _ : Fin 1 ↦ rad 0 ω), hmem⟩ =
        max ((3 / 4 : ℝ) * φ (fun _ ↦ 1) + (1 / 4 : ℝ) * φ (fun _ ↦ -1))
          ((1 / 4 : ℝ) * φ (fun _ ↦ 1) + (3 / 4 : ℝ) * φ (fun _ ↦ -1)) := by
      have hfin : (fun ω ↦ φ (fun _ : Fin 1 ↦ rad 0 ω)) =
          fun ω ↦ (fun x : Fin 1 → Bool ↦ φ (fun _ ↦ boolBit (x 0))) (restrictFin 1 ω) := rfl
      have hmem' : (fun ω ↦ (fun x : Fin 1 → Bool ↦ φ (fun _ ↦ boolBit (x 0)))
          (restrictFin 1 ω)) ∈ knightianSpace.carrier := hfin ▸ hmem
      have h1 := knightianExpect_fin_eq_dpExpect 1
        (fun x : Fin 1 → Bool ↦ φ (fun _ ↦ boolBit (x 0))) hmem'
      rw [dpExpect_succ, dpExpect_zero, stepExpect_apply] at h1
      have ht : (Fin.snoc (α := fun _ ↦ Bool) Fin.elim0 true 0) = true := by
        rw [h0, Fin.snoc_last]
      have hf : (Fin.snoc (α := fun _ ↦ Bool) Fin.elim0 false 0) = false := by
        rw [h0, Fin.snoc_last]
      rw [ht, hf, boolBit_true, boolBit_false] at h1
      exact h1
    rw [hdp]
    linarith [le_max_left ((3 / 4 : ℝ) * φ (fun _ ↦ 1) + (1 / 4 : ℝ) * φ (fun _ ↦ -1))
        ((1 / 4 : ℝ) * φ (fun _ ↦ 1) + (3 / 4 : ℝ) * φ (fun _ ↦ -1)),
      le_max_right ((3 / 4 : ℝ) * φ (fun _ ↦ 1) + (1 / 4 : ℝ) * φ (fun _ ↦ -1))
        ((1 / 4 : ℝ) * φ (fun _ ↦ 1) + (3 / 4 : ℝ) * φ (fun _ ↦ -1))]
  have hmean0 : ∫ x : Fin 1 → ℝ, x 0 ∂(Pstar : Measure (Fin 1 → ℝ)) = 0 := by
    have hpt : (fun ω ↦ f ω 0) =
        fun ω ↦ (fun x : Fin 1 → Bool ↦ boolBit (x 0)) (restrictFin 1 ω) := rfl
    rw [MeasureTheory.ProbabilityMeasure.toMeasure_map,
      show (P₀Prob : Measure (ℕ → Bool)) = fairProd from rfl,
      MeasureTheory.integral_map hf_meas.aemeasurable (measurable_pi_apply 0).aestronglyMeasurable,
      hpt]
    exact (integral_restrictFin_eq_fairFinSum 1
      (fun x : Fin 1 → Bool ↦ boolBit (x 0))).trans (fairFinSum_zero_coord 1 0)
  have hvar1 : ∫ x : Fin 1 → ℝ, (x 0 - ∫ y : Fin 1 → ℝ, y 0 ∂(Pstar : Measure (Fin 1 → ℝ))) ^ 2
      ∂(Pstar : Measure (Fin 1 → ℝ)) = 1 := by
    rw [hmean0]
    have hmeas_sq : AEStronglyMeasurable (fun x : Fin 1 → ℝ ↦ (x 0 - 0) ^ 2)
        (Measure.map f fairProd) :=
      ((measurable_pi_apply 0).sub_const 0 |>.pow_const 2).aestronglyMeasurable
    rw [MeasureTheory.ProbabilityMeasure.toMeasure_map,
      show (P₀Prob : Measure (ℕ → Bool)) = fairProd from rfl,
      MeasureTheory.integral_map hf_meas.aemeasurable hmeas_sq]
    have hpt : (fun ω ↦ (f ω 0 - 0) ^ 2) = fun ω ↦ (1 : ℝ) := by
      ext ω; rw [sub_zero]; exact rad_sq 0 ω
    rw [hpt, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
      ENNReal.toReal_one, one_mul]
  have hcred_bdd : BddAbove ((fun R : ProbabilityMeasure (Fin 1 → ℝ) ↦
      ∫ z : Fin 1 → ℝ, (z 0 - ∫ w : Fin 1 → ℝ, w 0 ∂(R : Measure (Fin 1 → ℝ))) ^ 2
        ∂(R : Measure (Fin 1 → ℝ))) '' credalSet knightianSpace (fun _ : Fin 1 ↦ rad 0)) := by
    refine ⟨knightianSpace.expect ⟨fun ω ↦ |rad 0 ω| ^ (2 : ℝ), rad_sq_mem 0⟩, ?_⟩
    rintro _ ⟨R, hR, rfl⟩
    have hS := isSublinearExpectationSpace_knightianSpace
    have hR_rpow := (integrable_abs_coordRV_rpow_of_mem_credalSet hS (X := fun _ : Fin 1 ↦ rad 0)
      (fun _ ↦ rad_mem_knightianSpace 0) hR 0 (by norm_num) (rad_sq_mem 0)).1
    have hR_int := (integrable_and_integral_le_of_isLipschitz hS (X := fun _ : Fin 1 ↦ rad 0)
      (fun _ ↦ rad_mem_knightianSpace 0) hR (by norm_num : (1 : ℝ) < 2) (fun _ ↦ rad_sq_mem 0)
      ⟨1, zero_le_one, fun x y ↦ by rw [one_mul]; exact dist_le_pi_dist x y 0⟩
      (rad_mem_knightianSpace 0)).1
    set mR : ℝ := ∫ w : Fin 1 → ℝ, w 0 ∂(R : Measure (Fin 1 → ℝ))
    have exp_eq : (fun z : Fin 1 → ℝ ↦ (z 0 - mR) ^ 2) =
        fun z : Fin 1 → ℝ ↦ (|z 0| ^ (2 : ℝ) - 2 * mR * z 0) + mR ^ 2 := by
      ext z; rw [Real.rpow_two, sq_abs]; ring
    have hint : Integrable (fun z : Fin 1 → ℝ ↦ |z 0| ^ (2 : ℝ) - 2 * mR * z 0)
        (R : Measure (Fin 1 → ℝ)) := hR_rpow.sub (hR_int.const_mul (2 * mR))
    have hvar_le : ∫ z : Fin 1 → ℝ, (z 0 - mR) ^ 2 ∂(R : Measure (Fin 1 → ℝ)) ≤
        ∫ z : Fin 1 → ℝ, |z 0| ^ (2 : ℝ) ∂(R : Measure (Fin 1 → ℝ)) := by
      rw [exp_eq, MeasureTheory.integral_add hint (integrable_const (mR ^ 2)),
        MeasureTheory.integral_sub hR_rpow (hR_int.const_mul (2 * mR)),
        integral_const_mul, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
        ENNReal.toReal_one, one_mul]
      have hmR : ∫ z : Fin 1 → ℝ, z 0 ∂(R : Measure (Fin 1 → ℝ)) = mR := rfl
      rw [hmR]
      linarith [sq_nonneg mR]
    exact hvar_le.trans (integrable_abs_coordRV_rpow_of_mem_credalSet hS
      (X := fun _ : Fin 1 ↦ rad 0) (fun _ ↦ rad_mem_knightianSpace 0) hR 0 (by norm_num)
      (rad_sq_mem 0)).2
  have hge : 1 ≤ credalUpperVariance knightianSpace (rad 0) := by
    rw [credalUpperVariance_def, ← hvar1]
    exact le_csSup hcred_bdd ⟨Pstar, hPstar_mem, rfl⟩
  exact le_antisymm hle hge

private lemma rad_ui (i : ℕ) :
    Tendsto (fun lam : ℝ ↦ knightianSpace.expect
      ⟨fun ω ↦ max (|rad i ω| ^ (2 : ℝ) - lam) 0,
        max_zero_mem isSublinearExpectationSpace_knightianSpace
          (knightianSpace.carrier.sub_mem (rad_sq_mem i)
            (isSublinearExpectationSpace_knightianSpace.const_mem lam))⟩)
      atTop (𝓝 0) := by
  refine tendsto_atTop_of_eventually_const (i₀ := 1) fun lam hlam ↦ ?_
  have hpt : (fun ω ↦ max (|rad i ω| ^ (2 : ℝ) - lam) 0) = fun _ ↦ (0 : ℝ) := by
    ext ω
    rw [Real.rpow_two, sq_abs, rad_sq]
    exact max_eq_right (by linarith)
  have hcongr : knightianSpace.expect ⟨fun ω ↦ max (|rad i ω| ^ (2 : ℝ) - lam) 0,
        max_zero_mem isSublinearExpectationSpace_knightianSpace
          (knightianSpace.carrier.sub_mem (rad_sq_mem i)
            (isSublinearExpectationSpace_knightianSpace.const_mem lam))⟩ =
      knightianSpace.expect
        ⟨fun _ ↦ 0, isSublinearExpectationSpace_knightianSpace.const_mem 0⟩ := by
    congr 1; exact Subtype.ext hpt
  exact hcongr.trans (isSublinearExpectationSpace_knightianSpace.expect_const 0 _)

/-- **Joint Non-Vacuity Witness**: There exists a complete sublinear expectation space
`(Ω, ℋ, 𝔼̂)` (realized by adaptive Knightian coin-flip strategies on `Ω = ℕ → Bool`) and an
i.i.d. sequence `{X_i}` with non-degenerate mean uncertainty `μ_lo = -1/2 < 1/2 = μ_hi`, upper
variance `σ̄^2 = 1`, and quadratic uniform integrability, witnessing the joint consistency of all
hypotheses in Theorem 3.1, Corollary 3.1, and Remark 3.1. -/
theorem exists_sublinearExpectation_witness :
    ∃ (Ω : Type) (S : SublinearExpectationSpace Ω) (X : ℕ → Ω → ℝ)
      (hS : IsSublinearExpectationSpace S) (hX : ∀ i, X i ∈ S.carrier)
      (hX2 : ∀ i, (fun ω ↦ |X i ω| ^ (2 : ℝ)) ∈ S.carrier),
      IsComplete S ∧
      IsSeqIndependent S X ∧
      (∀ i, IdenticallyDistributed S (X i) (X 0)) ∧
      -S.expect ⟨fun ω ↦ -X 0 ω, S.carrier.neg_mem (hX 0)⟩ = -1 / 2 ∧
      S.expect ⟨X 0, hX 0⟩ = 1 / 2 ∧
      walleyUpperVariance hS (hX 0) (hX2 0) = 1 ∧
      credalUpperVariance S (X 0) = 1 ∧
      (∀ i, Tendsto (fun lam : ℝ ↦
        S.expect ⟨fun ω ↦ max (|X i ω| ^ (2 : ℝ) - lam) 0,
          max_zero_mem hS (S.carrier.sub_mem (hX2 i) (hS.const_mem lam))⟩) atTop (𝓝 0)) :=
  ⟨ℕ → Bool, knightianSpace, rad, isSublinearExpectationSpace_knightianSpace,
    rad_mem_knightianSpace, rad_sq_mem, isComplete_knightianSpace, rad_isSeqIndependent,
    rad_identicallyDistributed, rad_lowerMean 0, rad_upperMean 0, rad_walleyUpperVariance,
    rad_credalUpperVariance, rad_ui⟩

end KnightianWitness

end Papers.arxiv_2107_02465
