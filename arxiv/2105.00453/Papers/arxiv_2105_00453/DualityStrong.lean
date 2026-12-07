module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amélie Lambert, "A tight compact
   quadratically constrained convex relaxation of the Optimal Power Flow problem",
   arXiv:2105.00453v1, https://arxiv.org/abs/2105.00453. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00453.DualityWeak

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part 2): Unconditional Strong SDP Duality and Theorem 1

Formalizes strong duality between `(SDP)` and `(D)` and **Theorem 1** (`v(P) = v(SDP)`) from
Section 4 of Amélie Lambert, *A tight compact quadratically constrained convex relaxation of the
Optimal Power Flow problem* (`arXiv:2105.00453v1`), inside `namespace Papers.arxiv_2105_00453`:

1. **Dual feasibility & box-empty divergence**: constructs an explicit `(D)`-feasible dual
   solution whenever `∀ i, 0 ≤ C_{i,i}`, and proves `sdpDualOptVal = ⊤` whenever any generation
   or voltage-magnitude box is empty (`pMax < pMin`, `qMax < qMin`, `vMax < vMin`, or `vMax < 0`).
2. **1D quadratic and PSD box dualizers**: explicit closed-form dualization over `[pMin, pMax]`
   and `[qMin, qMax]`, plus `SymmSDP` dual Slater strong duality on the voltage-box slice `K_X`.
3. **Strong duality & Theorem 1**: compactifies the reduced feasible domain `K_dom`, proves
   closedness of the constraint-objective epigraph, separates `0` via Hahn–Banach
   (`geometric_hahn_banach_point_closed`), and proves unconditionally under `∀ i, 0 ≤ C_{i,i}`:
   `sdpDualOptVal = sdpOptVal` and `bestRelaxOptVal = sdpOptVal` (Theorem 1).

## Source correspondence

- Section 4 (`CompactRelaxationsOfOPF.tex:409-491`):
  `OPFProblem.exists_isSDPDualFeasible_of_costQuad_nonneg`,
  `OPFProblem.sdpDualOptVal_eq_top_of_pMax_lt_pMin`,
  `OPFProblem.sdpDualOptVal_eq_top_of_qMax_lt_qMin`,
  `OPFProblem.sdpDualOptVal_eq_top_of_vMax_lt_vMin`,
  `OPFProblem.sdpDualOptVal_eq_top_of_vMax_lt_zero`,
  `OPFProblem.sdpDualOptVal_eq_reducedSDPOptVal`,
  `OPFProblem.sdpDualOptVal_eq_sdpOptVal`,
  `OPFProblem.bestRelaxOptVal_eq_sdpOptVal`,
  `OPFProblem.bestRelaxOptVal_eq_sdpDualOptVal`.

## Formalization Notes

Unconditional `v(D) = v(SDP)` holds even when `(OPF)`/`(SDP)` is infeasible or fails Slater
regularity, provided the nonnegative multiplier constraints on `(γ̄, γ̲, θ̄^p, θ̲^p, θ̄^q, θ̲^q)`
omitted from `CompactRelaxationsOfOPF.tex:471` are enforced as in `IsSDPDualFeasible`.
-/

public section

open Matrix

namespace Papers.arxiv_2105_00453

section BaseFeasibilityAndBoxEmpty

variable {Ng Nd : Type*} [Fintype Ng] [Fintype Nd]

/-- Base `(D)`-feasible dual solution whenever generation quadratic costs are nonnegative. -/
theorem OPFProblem.exists_isSDPDualFeasible_of_costQuad_nonneg (P : OPFProblem Ng Nd)
    (hC : ∀ i : Ng, 0 ≤ P.costQuad i) :
    ∃ d : OPFDualVars Ng Nd, P.IsSDPDualFeasible d := by
  let d : OPFDualVars Ng Nd :=
    { phi := 0
      gammaBar := 0
      gammaUnderline := 0
      thetaBarP := fun i ↦ max (-P.costLin i) 0
      thetaUnderlineP := fun i ↦ max (P.costLin i) 0
      thetaBarQ := 0
      thetaUnderlineQ := 0
      rho := 0 }
  have hslack_inl : ∀ i : Ng, P.dualLinSlack d (Sum.inl i) = 0 := fun i ↦ by
    rw [P.dualLinSlack_inl]
    simp only [d, Pi.zero_apply, add_zero]
    rcases le_total (P.costLin i) 0 with h | h
    · rw [max_eq_left (neg_nonneg.mpr h), max_eq_right h]; ring
    · rw [max_eq_right (neg_nonpos.mpr h), max_eq_left h]; ring
  have hslack_inr : ∀ i : Ng, P.dualLinSlack d (Sum.inr i) = 0 := fun i ↦ by
    rw [P.dualLinSlack_inr]
    simp [d]
  have hslack0 : P.dualLinSlack d = 0 := by
    ext (i | i) <;> [exact hslack_inl i; exact hslack_inr i]
  have htop : (P.dualTopBlock d).PosSemidef := by
    rw [P.dualTopBlock_posSemidef_iff d hC]
    intro y
    rw [hslack0, zero_dotProduct, add_zero]
    change 0 ≤ ∑ i : Ng, P.costQuad i * y (Sum.inl i) ^ 2 + 0
    rw [add_zero]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC i) (sq_nonneg _)
  have hbot : (P.dualBotBlock d).PosSemidef := by
    classical
    have hgp : d.gammaPrime = 0 := by
      ext (b | b) <;> simp [OPFDualVars.gammaPrime_inl, OPFDualVars.gammaPrime_inr, d]
    have hz : P.dualBotBlock d = 0 := by
      rw [OPFProblem.dualBotBlock_def, hgp]
      ext a b
      simp [d, diagMatrix_eq_diagonal]
    rw [hz]
    exact Matrix.PosSemidef.zero
  refine ⟨d, ?_⟩
  rw [OPFProblem.isSDPDualFeasible_iff, OPFProblem.dualBlockMatrix_def,
    Matrix.posSemidef_fromBlocks_zero_iff]
  refine ⟨⟨htop, hbot⟩, fun _ ↦ ⟨le_rfl, le_rfl⟩, fun i ↦ ⟨?_, ?_, le_rfl, le_rfl⟩⟩
  · exact le_max_right _ _
  · exact le_max_right _ _

/-- Dual feasibility under `∀ i, 0 ≤ C_{i,i}` guarantees `⊥ < P.sdpDualOptVal`. -/
theorem OPFProblem.bot_lt_sdpDualOptVal_of_costQuad_nonneg (P : OPFProblem Ng Nd)
    (hC : ∀ i : Ng, 0 ≤ P.costQuad i) : ⊥ < P.sdpDualOptVal := by
  obtain ⟨d, hd⟩ := P.exists_isSDPDualFeasible_of_costQuad_nonneg hC
  exact (EReal.bot_lt_coe _).trans_le (P.le_sdpDualOptVal_of_feasible hd)

private lemma dualLinSlack_congr (P : OPFProblem Ng Nd) {d d₀ : OPFDualVars Ng Nd}
    (hphi : d.phi = d₀.phi) (htbp : d.thetaBarP = d₀.thetaBarP)
    (htup : d.thetaUnderlineP = d₀.thetaUnderlineP) (htbq : d.thetaBarQ = d₀.thetaBarQ)
    (htuq : d.thetaUnderlineQ = d₀.thetaUnderlineQ) :
    P.dualLinSlack d = P.dualLinSlack d₀ := by
  ext (i | i)
  · simp only [OPFProblem.dualLinSlack_inl, hphi, htbp, htup]
  · simp only [OPFProblem.dualLinSlack_inr, hphi, htbq, htuq]

private lemma dualTopBlock_congr (P : OPFProblem Ng Nd) {d d₀ : OPFDualVars Ng Nd}
    (hslack : P.dualLinSlack d = P.dualLinSlack d₀) (hrho : d.rho = d₀.rho) :
    P.dualTopBlock d = P.dualTopBlock d₀ := by
  ext (u | i) (v | j)
  · simp [hrho]
  · rw [OPFProblem.dualTopBlock_inl_inr, OPFProblem.dualTopBlock_inl_inr, hslack]
  · rw [OPFProblem.dualTopBlock_inr_inl, OPFProblem.dualTopBlock_inr_inl, hslack]
  · simp

private lemma dualBotBlock_congr (P : OPFProblem Ng Nd) {d d₀ : OPFDualVars Ng Nd}
    (hphi : d.phi = d₀.phi) (hgp : d.gammaPrime = d₀.gammaPrime) :
    P.dualBotBlock d = P.dualBotBlock d₀ := by
  rw [OPFProblem.dualBotBlock_def, OPFProblem.dualBotBlock_def, hphi, hgp]

private lemma mul_max_div_ge {a b : ℝ} (hb : 0 < b) : a ≤ max (a / b) 0 * b := by
  have h1 := mul_le_mul_of_nonneg_right (le_max_left (a / b) 0) hb.le
  rwa [div_mul_cancel₀ _ hb.ne'] at h1

private lemma sdpDualOptVal_eq_top_of_unbounded (P : OPFProblem Ng Nd)
    (h : ∀ M : ℝ, ∃ d : OPFDualVars Ng Nd, P.IsSDPDualFeasible d ∧ M ≤ P.sdpDualObjective d) :
    P.sdpDualOptVal = ⊤ := by
  by_contra htop
  have hbot : ⊥ < P.sdpDualOptVal := by
    obtain ⟨d₀, hd₀, _⟩ := h 0
    exact (EReal.bot_lt_coe _).trans_le (P.le_sdpDualOptVal_of_feasible hd₀)
  let r : ℝ := P.sdpDualOptVal.toReal
  have hr : P.sdpDualOptVal = (r : EReal) := (EReal.coe_toReal htop hbot.ne').symm
  obtain ⟨d, hd, hle⟩ := h (r + 1)
  have hle' := (EReal.coe_le_coe_iff.mpr hle).trans (P.le_sdpDualOptVal_of_feasible hd)
  rw [hr, EReal.coe_le_coe_iff] at hle'
  linarith

/-- When any active generation box `pMax i < pMin i` is empty, `v(D) = ⊤`. -/
theorem OPFProblem.sdpDualOptVal_eq_top_of_pMax_lt_pMin (P : OPFProblem Ng Nd)
    (hC : ∀ i : Ng, 0 ≤ P.costQuad i) (h : ∃ i : Ng, P.pMax i < P.pMin i) :
    P.sdpDualOptVal = ⊤ := by
  classical
  obtain ⟨i₀, hi₀⟩ := h
  obtain ⟨d₀, hd₀⟩ := P.exists_isSDPDualFeasible_of_costQuad_nonneg hC
  refine sdpDualOptVal_eq_top_of_unbounded P fun M ↦ ?_
  let t : ℝ := max ((M - P.sdpDualObjective d₀) / (P.pMin i₀ - P.pMax i₀)) 0
  let d : OPFDualVars Ng Nd :=
    { d₀ with
      thetaBarP := fun i ↦ d₀.thetaBarP i + if i = i₀ then t else 0
      thetaUnderlineP := fun i ↦ d₀.thetaUnderlineP i + if i = i₀ then t else 0 }
  have hslack : P.dualLinSlack d = P.dualLinSlack d₀ := by
    ext (i | i)
    · rw [P.dualLinSlack_inl, P.dualLinSlack_inl]; dsimp [d]; ring
    · rw [P.dualLinSlack_inr, P.dualLinSlack_inr]
  have htop_eq : P.dualTopBlock d = P.dualTopBlock d₀ := dualTopBlock_congr P hslack rfl
  have hgp : d.gammaPrime = d₀.gammaPrime := by
    ext (b | b) <;> simp [OPFDualVars.gammaPrime_inl, OPFDualVars.gammaPrime_inr, d]
  have hbot_eq : P.dualBotBlock d = P.dualBotBlock d₀ := dualBotBlock_congr P rfl hgp
  have hfeas : P.IsSDPDualFeasible d := by
    rw [OPFProblem.isSDPDualFeasible_iff, OPFProblem.dualBlockMatrix_def,
      Matrix.posSemidef_fromBlocks_zero_iff] at hd₀ ⊢
    refine ⟨⟨htop_eq ▸ hd₀.1.1, hbot_eq ▸ hd₀.1.2⟩, hd₀.2.1, fun i ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hd₀.2.2 i
    have ht0 : 0 ≤ t := le_max_right _ _
    refine ⟨?_, ?_, h3, h4⟩ <;> dsimp [d] <;> split_ifs <;> linarith
  have hobj : P.sdpDualObjective d = P.sdpDualObjective d₀ + t * (P.pMin i₀ - P.pMax i₀) := by
    rw [OPFProblem.sdpDualObjective_def, OPFProblem.sdpDualObjective_def]
    have hsum : ∑ i : Ng, ((d.thetaUnderlineP i * P.pMin i + d.thetaUnderlineQ i * P.qMin i -
          d.thetaBarP i * P.pMax i - d.thetaBarQ i * P.qMax i) -
          (d₀.thetaUnderlineP i * P.pMin i + d₀.thetaUnderlineQ i * P.qMin i -
          d₀.thetaBarP i * P.pMax i - d₀.thetaBarQ i * P.qMax i)) =
        t * (P.pMin i₀ - P.pMax i₀) := by
      have hterm : ∀ i : Ng, (d.thetaUnderlineP i * P.pMin i + d.thetaUnderlineQ i * P.qMin i -
            d.thetaBarP i * P.pMax i - d.thetaBarQ i * P.qMax i) -
            (d₀.thetaUnderlineP i * P.pMin i + d₀.thetaUnderlineQ i * P.qMin i -
            d₀.thetaBarP i * P.pMax i - d₀.thetaBarQ i * P.qMax i) =
          if i = i₀ then t * (P.pMin i₀ - P.pMax i₀) else 0 := fun i ↦ by
        dsimp [d]; split_ifs with hi <;> [subst hi; skip] <;> ring
      simp_rw [hterm]; simp [Finset.sum_ite_eq']
    rw [Finset.sum_sub_distrib] at hsum
    have : d.phi = d₀.phi ∧ d.gammaBar = d₀.gammaBar ∧
        d.gammaUnderline = d₀.gammaUnderline ∧ d.rho = d₀.rho := ⟨rfl, rfl, rfl, rfl⟩
    rw [this.1, this.2.1, this.2.2.1, this.2.2.2]; linarith
  exact ⟨d, hfeas, by linarith [mul_max_div_ge (a := M - P.sdpDualObjective d₀) (sub_pos.mpr hi₀)]⟩

/-- When any reactive generation box `qMax i < qMin i` is empty, `v(D) = ⊤`. -/
theorem OPFProblem.sdpDualOptVal_eq_top_of_qMax_lt_qMin (P : OPFProblem Ng Nd)
    (hC : ∀ i : Ng, 0 ≤ P.costQuad i) (h : ∃ i : Ng, P.qMax i < P.qMin i) :
    P.sdpDualOptVal = ⊤ := by
  classical
  obtain ⟨i₀, hi₀⟩ := h
  obtain ⟨d₀, hd₀⟩ := P.exists_isSDPDualFeasible_of_costQuad_nonneg hC
  refine sdpDualOptVal_eq_top_of_unbounded P fun M ↦ ?_
  let t : ℝ := max ((M - P.sdpDualObjective d₀) / (P.qMin i₀ - P.qMax i₀)) 0
  let d : OPFDualVars Ng Nd :=
    { d₀ with
      thetaBarQ := fun i ↦ d₀.thetaBarQ i + if i = i₀ then t else 0
      thetaUnderlineQ := fun i ↦ d₀.thetaUnderlineQ i + if i = i₀ then t else 0 }
  have hslack : P.dualLinSlack d = P.dualLinSlack d₀ := by
    ext (i | i)
    · rw [P.dualLinSlack_inl, P.dualLinSlack_inl]
    · rw [P.dualLinSlack_inr, P.dualLinSlack_inr]; dsimp [d]; ring
  have htop_eq : P.dualTopBlock d = P.dualTopBlock d₀ := dualTopBlock_congr P hslack rfl
  have hgp : d.gammaPrime = d₀.gammaPrime := by
    ext (b | b) <;> simp [OPFDualVars.gammaPrime_inl, OPFDualVars.gammaPrime_inr, d]
  have hbot_eq : P.dualBotBlock d = P.dualBotBlock d₀ := dualBotBlock_congr P rfl hgp
  have hfeas : P.IsSDPDualFeasible d := by
    rw [OPFProblem.isSDPDualFeasible_iff, OPFProblem.dualBlockMatrix_def,
      Matrix.posSemidef_fromBlocks_zero_iff] at hd₀ ⊢
    refine ⟨⟨htop_eq ▸ hd₀.1.1, hbot_eq ▸ hd₀.1.2⟩, hd₀.2.1, fun i ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hd₀.2.2 i
    have ht0 : 0 ≤ t := le_max_right _ _
    refine ⟨h1, h2, ?_, ?_⟩ <;> dsimp [d] <;> split_ifs <;> linarith
  have hobj : P.sdpDualObjective d = P.sdpDualObjective d₀ + t * (P.qMin i₀ - P.qMax i₀) := by
    rw [OPFProblem.sdpDualObjective_def, OPFProblem.sdpDualObjective_def]
    have hsum : ∑ i : Ng, ((d.thetaUnderlineP i * P.pMin i + d.thetaUnderlineQ i * P.qMin i -
          d.thetaBarP i * P.pMax i - d.thetaBarQ i * P.qMax i) -
          (d₀.thetaUnderlineP i * P.pMin i + d₀.thetaUnderlineQ i * P.qMin i -
          d₀.thetaBarP i * P.pMax i - d₀.thetaBarQ i * P.qMax i)) =
        t * (P.qMin i₀ - P.qMax i₀) := by
      have hterm : ∀ i : Ng, (d.thetaUnderlineP i * P.pMin i + d.thetaUnderlineQ i * P.qMin i -
            d.thetaBarP i * P.pMax i - d.thetaBarQ i * P.qMax i) -
            (d₀.thetaUnderlineP i * P.pMin i + d₀.thetaUnderlineQ i * P.qMin i -
            d₀.thetaBarP i * P.pMax i - d₀.thetaBarQ i * P.qMax i) =
          if i = i₀ then t * (P.qMin i₀ - P.qMax i₀) else 0 := fun i ↦ by
        dsimp [d]; split_ifs with hi <;> [subst hi; skip] <;> ring
      simp_rw [hterm]; simp [Finset.sum_ite_eq']
    rw [Finset.sum_sub_distrib] at hsum
    have : d.phi = d₀.phi ∧ d.gammaBar = d₀.gammaBar ∧
        d.gammaUnderline = d₀.gammaUnderline ∧ d.rho = d₀.rho := ⟨rfl, rfl, rfl, rfl⟩
    rw [this.1, this.2.1, this.2.2.1, this.2.2.2]; linarith
  exact ⟨d, hfeas, by linarith [mul_max_div_ge (a := M - P.sdpDualObjective d₀) (sub_pos.mpr hi₀)]⟩

/-- When any voltage-magnitude box `vMax b < vMin b` is empty, `v(D) = ⊤`. -/
theorem OPFProblem.sdpDualOptVal_eq_top_of_vMax_lt_vMin (P : OPFProblem Ng Nd)
    (hC : ∀ i : Ng, 0 ≤ P.costQuad i) (h : ∃ b : Bus Ng Nd, P.vMax b < P.vMin b) :
    P.sdpDualOptVal = ⊤ := by
  classical
  obtain ⟨b₀, hb₀⟩ := h
  obtain ⟨d₀, hd₀⟩ := P.exists_isSDPDualFeasible_of_costQuad_nonneg hC
  refine sdpDualOptVal_eq_top_of_unbounded P fun M ↦ ?_
  let t : ℝ := max ((M - P.sdpDualObjective d₀) / (P.vMin b₀ - P.vMax b₀)) 0
  let d : OPFDualVars Ng Nd :=
    { d₀ with
      gammaBar := fun b ↦ d₀.gammaBar b + if b = b₀ then t else 0
      gammaUnderline := fun b ↦ d₀.gammaUnderline b + if b = b₀ then t else 0 }
  have hgp : d.gammaPrime = d₀.gammaPrime := by
    ext (b | b) <;> simp [OPFDualVars.gammaPrime_inl, OPFDualVars.gammaPrime_inr, d]
  have htop_eq : P.dualTopBlock d = P.dualTopBlock d₀ :=
    dualTopBlock_congr P (dualLinSlack_congr P rfl rfl rfl rfl rfl) rfl
  have hbot_eq : P.dualBotBlock d = P.dualBotBlock d₀ := dualBotBlock_congr P rfl hgp
  have hfeas : P.IsSDPDualFeasible d := by
    rw [OPFProblem.isSDPDualFeasible_iff, OPFProblem.dualBlockMatrix_def,
      Matrix.posSemidef_fromBlocks_zero_iff] at hd₀ ⊢
    have ht0 : 0 ≤ t := le_max_right _ _
    refine ⟨⟨htop_eq ▸ hd₀.1.1, hbot_eq ▸ hd₀.1.2⟩, fun b ↦ ?_, hd₀.2.2⟩
    obtain ⟨h1, h2⟩ := hd₀.2.1 b
    refine ⟨?_, ?_⟩ <;> dsimp [d] <;> split_ifs <;> linarith
  have hobj : P.sdpDualObjective d = P.sdpDualObjective d₀ + t * (P.vMin b₀ - P.vMax b₀) := by
    rw [OPFProblem.sdpDualObjective_def, OPFProblem.sdpDualObjective_def]
    have hsum : ∑ b : Bus Ng Nd, ((d.gammaUnderline b * P.vMin b - d.gammaBar b * P.vMax b) -
          (d₀.gammaUnderline b * P.vMin b - d₀.gammaBar b * P.vMax b)) =
        t * (P.vMin b₀ - P.vMax b₀) := by
      have hterm : ∀ b : Bus Ng Nd, (d.gammaUnderline b * P.vMin b - d.gammaBar b * P.vMax b) -
            (d₀.gammaUnderline b * P.vMin b - d₀.gammaBar b * P.vMax b) =
          if b = b₀ then t * (P.vMin b₀ - P.vMax b₀) else 0 := fun b ↦ by
        dsimp [d]; split_ifs with hb <;> [subst hb; skip] <;> ring
      simp_rw [hterm]; simp [Finset.sum_ite_eq']
    rw [Finset.sum_sub_distrib] at hsum
    have : d.thetaBarP = d₀.thetaBarP ∧ d.thetaUnderlineP = d₀.thetaUnderlineP ∧
        d.thetaBarQ = d₀.thetaBarQ ∧ d.thetaUnderlineQ = d₀.thetaUnderlineQ ∧
        d.phi = d₀.phi ∧ d.rho = d₀.rho := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2]; linarith
  exact ⟨d, hfeas, by linarith [mul_max_div_ge (a := M - P.sdpDualObjective d₀) (sub_pos.mpr hb₀)]⟩

/-- When any upper voltage-magnitude bound satisfies `vMax b < 0`, `v(D) = ⊤`. -/
theorem OPFProblem.sdpDualOptVal_eq_top_of_vMax_lt_zero (P : OPFProblem Ng Nd)
    (hC : ∀ i : Ng, 0 ≤ P.costQuad i) (h : ∃ b : Bus Ng Nd, P.vMax b < 0) :
    P.sdpDualOptVal = ⊤ := by
  classical
  obtain ⟨b₀, hb₀⟩ := h
  obtain ⟨d₀, hd₀⟩ := P.exists_isSDPDualFeasible_of_costQuad_nonneg hC
  refine sdpDualOptVal_eq_top_of_unbounded P fun M ↦ ?_
  let t : ℝ := max ((M - P.sdpDualObjective d₀) / (-P.vMax b₀)) 0
  let d : OPFDualVars Ng Nd :=
    { d₀ with gammaBar := fun b ↦ d₀.gammaBar b + if b = b₀ then t else 0 }
  let shift : XVar Ng Nd → ℝ := fun k ↦ if busOfXVar k = b₀ then t else 0
  have hbot_eq : P.dualBotBlock d = P.dualBotBlock d₀ + diagMatrix shift := by
    rw [OPFProblem.dualBotBlock_def, OPFProblem.dualBotBlock_def]
    have hdiag : diagMatrix d.gammaPrime = diagMatrix d₀.gammaPrime + diagMatrix shift := by
      ext i j
      simp only [Matrix.add_apply, diagMatrix_eq_diagonal, Matrix.diagonal_apply]
      split_ifs with hij
      · subst hij
        rcases i with b | b <;> simp only [OPFDualVars.gammaPrime_inl,
          OPFDualVars.gammaPrime_inr, d, shift] <;> ring
      · simp
    change _ + diagMatrix d.gammaPrime = _ + diagMatrix d₀.gammaPrime + diagMatrix shift
    rw [hdiag, add_assoc]
  have hfeas : P.IsSDPDualFeasible d := by
    rw [OPFProblem.isSDPDualFeasible_iff, OPFProblem.dualBlockMatrix_def,
      Matrix.posSemidef_fromBlocks_zero_iff] at hd₀ ⊢
    have htop_eq : P.dualTopBlock d = P.dualTopBlock d₀ :=
      dualTopBlock_congr P (dualLinSlack_congr P rfl rfl rfl rfl rfl) rfl
    have ht0 : 0 ≤ t := le_max_right _ _
    have hshift : (diagMatrix shift).PosSemidef := by
      rw [diagMatrix_eq_diagonal]
      refine Matrix.PosSemidef.diagonal fun k ↦ ?_
      dsimp [shift]; split_ifs <;> [exact ht0; exact le_rfl]
    refine ⟨⟨htop_eq ▸ hd₀.1.1, hbot_eq ▸ hd₀.1.2.add hshift⟩, fun b ↦ ?_, hd₀.2.2⟩
    obtain ⟨h1, h2⟩ := hd₀.2.1 b
    refine ⟨?_, h2⟩; dsimp [d]; split_ifs <;> linarith
  have hobj : P.sdpDualObjective d = P.sdpDualObjective d₀ + t * (-P.vMax b₀) := by
    rw [OPFProblem.sdpDualObjective_def, OPFProblem.sdpDualObjective_def]
    have hsum : ∑ b : Bus Ng Nd, ((d.gammaUnderline b * P.vMin b - d.gammaBar b * P.vMax b) -
          (d₀.gammaUnderline b * P.vMin b - d₀.gammaBar b * P.vMax b)) =
        t * (-P.vMax b₀) := by
      have hterm : ∀ b : Bus Ng Nd, (d.gammaUnderline b * P.vMin b - d.gammaBar b * P.vMax b) -
            (d₀.gammaUnderline b * P.vMin b - d₀.gammaBar b * P.vMax b) =
          if b = b₀ then t * (-P.vMax b₀) else 0 := fun b ↦ by
        dsimp [d]; split_ifs with hb <;> [subst hb; skip] <;> ring
      simp_rw [hterm]; simp [Finset.sum_ite_eq']
    rw [Finset.sum_sub_distrib] at hsum
    have : d.thetaBarP = d₀.thetaBarP ∧ d.thetaUnderlineP = d₀.thetaUnderlineP ∧
        d.thetaBarQ = d₀.thetaBarQ ∧ d.thetaUnderlineQ = d₀.thetaUnderlineQ ∧
        d.phi = d₀.phi ∧ d.rho = d₀.rho := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2]; linarith
  have hmul : M - P.sdpDualObjective d₀ ≤ t * (-P.vMax b₀) :=
    mul_max_div_ge (neg_pos.mpr hb₀)
  exact ⟨d, hfeas, by linarith⟩

end BaseFeasibilityAndBoxEmpty

section DualSubproblems

private lemma exists_quad1d_dualizer {C c l u w : ℝ} (hC : 0 ≤ C) (hlu : l ≤ u) :
    ∃ (θBar θUnder r pStar : ℝ),
      0 ≤ θBar ∧ 0 ≤ θUnder ∧ (l ≤ pStar ∧ pStar ≤ u) ∧
      (∀ p : ℝ, 0 ≤ C * p ^ 2 + (c + θBar - θUnder + w) * p + r) ∧
      θUnder * l - θBar * u - r = C * pStar ^ 2 + (c + w) * pStar := by
  rcases hC.eq_or_lt with rfl | hCpos
  · by_cases hc : 0 ≤ c + w
    · refine ⟨0, c + w, 0, l, le_rfl, hc, ⟨le_rfl, hlu⟩, fun p ↦ ?_, by ring⟩
      linarith [show 0 * p ^ 2 + (c + 0 - (c + w) + w) * p + 0 = 0 by ring]
    · push Not at hc
      refine ⟨-(c + w), 0, 0, u, by linarith, le_rfl, ⟨hlu, le_rfl⟩, fun p ↦ ?_, by ring⟩
      linarith [show 0 * p ^ 2 + (c + -(c + w) - 0 + w) * p + 0 = 0 by ring]
  · let p₀ : ℝ := -(c + w) / (2 * C)
    by_cases hleft : p₀ < l
    · have hnn : 0 ≤ 2 * C * l + c + w := by
        have hmul := mul_lt_mul_of_pos_left hleft (by positivity : 0 < 2 * C)
        have heq : 2 * C * p₀ = -(c + w) := by
          dsimp [p₀]; field_simp [hCpos.ne']
        linarith
      refine ⟨0, 2 * C * l + c + w, C * l ^ 2, l, le_rfl, hnn, ⟨le_rfl, hlu⟩, fun p ↦ ?_, by ring⟩
      have hsq : C * p ^ 2 + (c + 0 - (2 * C * l + c + w) + w) * p + C * l ^ 2 =
          C * (p - l) ^ 2 := by ring
      rw [hsq]
      exact mul_nonneg hCpos.le (sq_nonneg _)
    · by_cases hright : u < p₀
      · have hnn : 0 ≤ -(2 * C * u + c + w) := by
          have hmul := mul_lt_mul_of_pos_left hright (by positivity : 0 < 2 * C)
          have heq : 2 * C * p₀ = -(c + w) := by
            dsimp [p₀]; field_simp [hCpos.ne']
          linarith
        refine ⟨-(2 * C * u + c + w), 0, C * u ^ 2, u, hnn, le_rfl, ⟨hlu, le_rfl⟩,
          fun p ↦ ?_, by ring⟩
        have hsq : C * p ^ 2 + (c + -(2 * C * u + c + w) - 0 + w) * p + C * u ^ 2 =
            C * (p - u) ^ 2 := by ring
        rw [hsq]
        exact mul_nonneg hCpos.le (sq_nonneg _)
      · push Not at hleft hright
        refine ⟨0, 0, (c + w) ^ 2 / (4 * C), p₀, le_rfl, le_rfl, ⟨hleft, hright⟩, fun p ↦ ?_, ?_⟩
        · have hsq : C * p ^ 2 + (c + 0 - 0 + w) * p + (c + w) ^ 2 / (4 * C) =
              C * (p + (c + w) / (2 * C)) ^ 2 := by
            field_simp [hCpos.ne']; ring
          rw [hsq]
          exact mul_nonneg hCpos.le (sq_nonneg _)
        · dsimp [p₀]; field_simp [hCpos.ne']; ring

private lemma exists_y_quad_dualizer {Ng Nd : Type*} [Fintype Ng] [Fintype Nd]
    (P : OPFProblem Ng Nd) (hC : ∀ i : Ng, 0 ≤ P.costQuad i)
    (hp : ∀ i : Ng, P.pMin i ≤ P.pMax i) (hq : ∀ i : Ng, P.qMin i ≤ P.qMax i)
    (φ : Constr Ng Nd → ℝ) :
    ∃ (θBarP θUnderP θBarQ θUnderQ : Ng → ℝ) (ρ : ℝ) (yStar : YVar Ng → ℝ),
      (∀ i : Ng, 0 ≤ θBarP i ∧ 0 ≤ θUnderP i ∧ 0 ≤ θBarQ i ∧ 0 ≤ θUnderQ i) ∧
      (∀ i : Ng, P.pMin i ≤ yStar (Sum.inl i) ∧ yStar (Sum.inl i) ≤ P.pMax i) ∧
      (∀ i : Ng, P.qMin i ≤ yStar (Sum.inr i) ∧ yStar (Sum.inr i) ≤ P.qMax i) ∧
      (∀ y : YVar Ng → ℝ,
        0 ≤ (∑ i : Ng, P.costQuad i * y (Sum.inl i) ^ 2) +
          (P.costVec + Sum.elim θBarP θBarQ - Sum.elim θUnderP θUnderQ +
            ∑ r : Constr Ng Nd, φ r • P.linVec r) ⬝ᵥ y + ρ) ∧
      ∑ i : Ng, (θUnderP i * P.pMin i + θUnderQ i * P.qMin i -
          θBarP i * P.pMax i - θBarQ i * P.qMax i) - ρ =
        P.opfObjective (yStar ∘ Sum.inl) + ∑ r : Constr Ng Nd, φ r * (P.linVec r ⬝ᵥ yStar) := by
  choose θBarP θUnderP rp pStar hp1 hp2 hp3 hp4 hp5 using fun i : Ng ↦
    exists_quad1d_dualizer (hC i) (hp i) (c := P.costLin i) (w := φ (Sum.inl (Sum.inl i)))
  choose θBarQ θUnderQ rq qStar hq1 hq2 hq3 hq4 hq5 using fun i : Ng ↦
    exists_quad1d_dualizer (C := 0) (c := 0) (w := φ (Sum.inr (Sum.inl i))) le_rfl (hq i)
  let ρ : ℝ := ∑ i : Ng, (rp i + rq i)
  let yStar : YVar Ng → ℝ := Sum.elim pStar qStar
  refine ⟨θBarP, θUnderP, θBarQ, θUnderQ, ρ, yStar,
    fun i ↦ ⟨hp1 i, hp2 i, hq1 i, hq2 i⟩, fun i ↦ hp3 i, fun i ↦ hq3 i, fun y ↦ ?_, ?_⟩
  · have hdot : (P.costVec + Sum.elim θBarP θBarQ - Sum.elim θUnderP θUnderQ +
          ∑ r : Constr Ng Nd, φ r • P.linVec r) ⬝ᵥ y =
        ∑ i : Ng, (P.costLin i + θBarP i - θUnderP i + φ (Sum.inl (Sum.inl i))) * y (Sum.inl i) +
          ∑ i : Ng, (0 + θBarQ i - θUnderQ i + φ (Sum.inr (Sum.inl i))) * y (Sum.inr i) := by
      rw [dotProduct, Fintype.sum_sum_type]
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        OPFProblem.costVec_inl, OPFProblem.costVec_inr, Sum.elim_inl, Sum.elim_inr]
      have hl1 : ∀ i : Ng, ∑ r : Constr Ng Nd, φ r * P.linVec r (Sum.inl i) =
          φ (Sum.inl (Sum.inl i)) := P.sum_mul_linVec_inl φ
      have hl2 : ∀ i : Ng, ∑ r : Constr Ng Nd, φ r * P.linVec r (Sum.inr i) =
          φ (Sum.inr (Sum.inl i)) := P.sum_mul_linVec_inr φ
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [hl1 i]
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [hl2 i]
    rw [hdot]
    have hsplit : (∑ i : Ng, P.costQuad i * y (Sum.inl i) ^ 2) +
          (∑ i : Ng, (P.costLin i + θBarP i - θUnderP i + φ (Sum.inl (Sum.inl i))) *
            y (Sum.inl i) +
            ∑ i : Ng, (0 + θBarQ i - θUnderQ i + φ (Sum.inr (Sum.inl i))) *
              y (Sum.inr i)) + ρ =
        ∑ i : Ng, (P.costQuad i * y (Sum.inl i) ^ 2 +
          (P.costLin i + θBarP i - θUnderP i + φ (Sum.inl (Sum.inl i))) * y (Sum.inl i) + rp i) +
        ∑ i : Ng, (0 * y (Sum.inr i) ^ 2 +
          (0 + θBarQ i - θUnderQ i + φ (Sum.inr (Sum.inl i))) * y (Sum.inr i) + rq i) := by
      dsimp [ρ]
      simp only [Finset.sum_add_distrib, zero_mul, zero_add]
      ring
    rw [hsplit]
    exact add_nonneg (Finset.sum_nonneg fun i _ ↦ hp4 i (y (Sum.inl i)))
      (Finset.sum_nonneg fun i _ ↦ hq4 i (y (Sum.inr i)))
  · have hlin := P.sum_mul_linVec_dotProduct φ yStar
    have hlhs : ∑ i : Ng, (θUnderP i * P.pMin i + θUnderQ i * P.qMin i -
          θBarP i * P.pMax i - θBarQ i * P.qMax i) - ρ =
        ∑ i : Ng, (θUnderP i * P.pMin i - θBarP i * P.pMax i - rp i) +
          ∑ i : Ng, (θUnderQ i * P.qMin i - θBarQ i * P.qMax i - rq i) := by
      dsimp [ρ]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    have hrhs : P.opfObjective (yStar ∘ Sum.inl) + ∑ r : Constr Ng Nd, φ r * (P.linVec r ⬝ᵥ yStar) =
        ∑ i : Ng, (P.costQuad i * pStar i ^ 2 + (P.costLin i + φ (Sum.inl (Sum.inl i))) * pStar i) +
          ∑ i : Ng, (0 * qStar i ^ 2 + (0 + φ (Sum.inr (Sum.inl i))) * qStar i) := by
      rw [OPFProblem.opfObjective_apply, hlin]
      simp only [Function.comp_def, yStar, Sum.elim_inl, Sum.elim_inr, zero_mul, zero_add,
        Finset.sum_add_distrib]
      have hc : ∑ i : Ng, P.costLin i * pStar i + ∑ i : Ng, φ (Sum.inl (Sum.inl i)) * pStar i =
          ∑ i : Ng, (P.costLin i + φ (Sum.inl (Sum.inl i))) * pStar i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hq' : ∑ i : Ng, φ (Sum.inr (Sum.inl i)) * qStar i =
          ∑ i : Ng, (0 + φ (Sum.inr (Sum.inl i))) * qStar i := by
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    rw [hlhs, hrhs]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ hp5 i
    · exact Finset.sum_congr rfl fun i _ ↦ hq5 i

section XSubSDP

private lemma posDef_fromBlocks_zero_iff {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} :
    (Matrix.fromBlocks A (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) D).PosDef ↔
      A.PosDef ∧ D.PosDef := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hA, hD⟩ ↦ ?_⟩
  · have hsub := h.submatrix Sum.inl_injective
    rwa [show (Matrix.fromBlocks A (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) D).submatrix
      Sum.inl Sum.inl = A by ext i j; rfl] at hsub
  · have hsub := h.submatrix Sum.inr_injective
    rwa [show (Matrix.fromBlocks A (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) D).submatrix
      Sum.inr Sum.inr = D by ext i j; rfl] at hsub
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_fromBlocks_iff.mpr ⟨hA.isHermitian, conjTranspose_zero,
        conjTranspose_zero, hD.isHermitian⟩) fun x hx ↦ ?_
    rw [← Sum.elim_comp_inl_inr x, star_trivial, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simp only [Matrix.zero_mulVec, add_zero, zero_add]
    change 0 < (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) + (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr))
    have hne : x ∘ Sum.inl ≠ 0 ∨ x ∘ Sum.inr ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hx
      ext (i | j)
      · exact congrFun hboth.1 i
      · exact congrFun hboth.2 j
    have h1nn := hA.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have h2nn := hD.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    rw [star_trivial] at h1nn h2nn
    rcases hne with h1 | h2
    · have h1p := hA.dotProduct_mulVec_pos h1
      rw [star_trivial] at h1p
      linarith
    · have h2p := hD.dotProduct_mulVec_pos h2
      rw [star_trivial] at h2p
      linarith

private lemma symmTraceInner_fromBlocks_zero {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (D : Matrix n n ℝ) (Z : Matrix (m ⊕ n) (m ⊕ n) ℝ) :
    Matrix.symmTraceInner (Matrix.fromBlocks A 0 0 D) Z =
      Matrix.symmTraceInner A Z.toBlocks₁₁ + Matrix.symmTraceInner D Z.toBlocks₂₂ := by
  simp only [Matrix.symmTraceInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂,
    Matrix.of_apply]

private lemma symmTraceInner_diagonal_left {n : Type*} [Fintype n] (d : n → ℝ)
    (X : Matrix n n ℝ) :
    Matrix.symmTraceInner (diagMatrix d) X = ∑ i : n, d i * X i i := by
  classical
  simp only [Matrix.symmTraceInner_def, diagMatrix_eq_diagonal, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

section XSubSDPDecEq

variable {Ng Nd : Type*} [DecidableEq Ng] [DecidableEq Nd]

private noncomputable def xSubSDP (P : OPFProblem Ng Nd)
    (M : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ) :
    Optimization.SymmSDP (Bus Ng Nd ⊕ Bus Ng Nd) (XVar Ng Nd ⊕ (Bus Ng Nd ⊕ Bus Ng Nd)) where
  cost := Matrix.fromBlocks M 0 0 0
  constraint
    | Sum.inl b =>
      let top := diagMatrix fun k : XVar Ng Nd ↦
        if busOfXVar k = b then (-1 : ℝ) else 0
      let bot := diagMatrix fun s : Bus Ng Nd ⊕ Bus Ng Nd ↦
        if s = Sum.inl b then (-1 : ℝ) else 0
      Matrix.fromBlocks top 0 0 bot
    | Sum.inr b =>
      let top := diagMatrix fun k : XVar Ng Nd ↦
        if busOfXVar k = b then (1 : ℝ) else 0
      let bot := diagMatrix fun s : Bus Ng Nd ⊕ Bus Ng Nd ↦
        if s = Sum.inr b then (-1 : ℝ) else 0
      Matrix.fromBlocks top 0 0 bot
  rhs
    | Sum.inl b => -P.vMax b
    | Sum.inr b => P.vMin b

private lemma symm_diagMatrix' {ι : Type*} (d : ι → ℝ) : (diagMatrix d).IsSymm := by
  classical
  rw [diagMatrix_eq_diagonal]
  exact Matrix.isSymm_diagonal d

private lemma xSubSDP_isSymm (P : OPFProblem Ng Nd)
    {M : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ} (hM : M.IsSymm) :
    (xSubSDP P M).IsSymm := by
  rw [Optimization.SymmSDP.isSymm_iff]
  refine ⟨?_, fun s ↦ ?_⟩
  · dsimp [xSubSDP]
    rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero, hM.eq]
  · rcases s with b | b <;>
    · dsimp [xSubSDP]
      rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
        (symm_diagMatrix' _).eq, (symm_diagMatrix' _).eq]

end XSubSDPDecEq

section XSubSDPFintype

variable {Ng Nd : Type*} [Fintype Ng] [Fintype Nd]

private lemma xSubSDP_primalFeasible_of_box [DecidableEq Ng] [DecidableEq Nd]
    (P : OPFProblem Ng Nd) (M : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ)
    {X : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ} (hXpsd : X.PosSemidef)
    (hXbox : ∀ b : Bus Ng Nd, P.vMin b ≤ X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b) ∧
      X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b) ≤ P.vMax b) :
    let slacks : Bus Ng Nd ⊕ Bus Ng Nd → ℝ := Sum.elim
      (fun b ↦ P.vMax b - (X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b)))
      (fun b ↦ (X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b)) - P.vMin b)
    let Z := Matrix.fromBlocks X 0 0 (diagMatrix slacks)
    (xSubSDP P M).IsPrimalFeasible Z ∧
      (xSubSDP P M).primalObjective Z = Matrix.symmTraceInner M X := by
  intro slacks Z
  have hSpsd : (diagMatrix slacks).PosSemidef := by
    rw [diagMatrix_eq_diagonal]
    refine Matrix.PosSemidef.diagonal fun s ↦ ?_
    rcases s with b | b
    · exact sub_nonneg.mpr (hXbox b).2
    · exact sub_nonneg.mpr (hXbox b).1
  have hZpsd : Z.PosSemidef := posSemidef_fromBlocks_zero_iff.mpr ⟨hXpsd, hSpsd⟩
  refine ⟨⟨hZpsd, fun s ↦ ?_⟩, ?_⟩
  · rcases s with b | b <;>
    · dsimp [xSubSDP, Z]
      rw [symmTraceInner_fromBlocks_zero, symmTraceInner_diagonal_left,
        symmTraceInner_diagonal_left]
      have h1 : Z.toBlocks₁₁ = X := by ext i j; rfl
      have h2 : Z.toBlocks₂₂ = diagMatrix slacks := by ext i j; rfl
      rw [h1, h2, Fintype.sum_sum_type]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        diagMatrix_apply_same, slacks, Sum.elim_inl, Sum.elim_inr]
      ring
  · rw [Optimization.SymmSDP.primalObjective_def]
    dsimp [xSubSDP, Z]
    rw [symmTraceInner_fromBlocks_zero]
    simp

private lemma xSubSDP_of_isPrimalFeasible [DecidableEq Ng] [DecidableEq Nd]
    (P : OPFProblem Ng Nd) (M : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ)
    {Z : Matrix (XVar Ng Nd ⊕ (Bus Ng Nd ⊕ Bus Ng Nd))
      (XVar Ng Nd ⊕ (Bus Ng Nd ⊕ Bus Ng Nd)) ℝ}
    (hZ : (xSubSDP P M).IsPrimalFeasible Z) :
    Z.toBlocks₁₁.PosSemidef ∧
      (∀ b : Bus Ng Nd, P.vMin b ≤ Z.toBlocks₁₁ (Sum.inl b) (Sum.inl b) +
        Z.toBlocks₁₁ (Sum.inr b) (Sum.inr b) ∧
        Z.toBlocks₁₁ (Sum.inl b) (Sum.inl b) + Z.toBlocks₁₁ (Sum.inr b) (Sum.inr b) ≤ P.vMax b) ∧
      (xSubSDP P M).primalObjective Z = Matrix.symmTraceInner M Z.toBlocks₁₁ := by
  have hXpsd : Z.toBlocks₁₁.PosSemidef := by
    have hsub := hZ.1.submatrix Sum.inl
    rwa [show Z.submatrix Sum.inl Sum.inl = Z.toBlocks₁₁ by ext i j; rfl] at hsub
  refine ⟨hXpsd, fun b ↦ ?_, ?_⟩
  · have h1 := hZ.2 (Sum.inl b)
    have h2 := hZ.2 (Sum.inr b)
    dsimp [xSubSDP] at h1 h2
    rw [symmTraceInner_fromBlocks_zero, symmTraceInner_diagonal_left,
      symmTraceInner_diagonal_left, Fintype.sum_sum_type] at h1 h2
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      at h1 h2
    have hn1 : 0 ≤ Z.toBlocks₂₂ (Sum.inl b) (Sum.inl b) := hZ.1.diag_nonneg
    have hn2 : 0 ≤ Z.toBlocks₂₂ (Sum.inr b) (Sum.inr b) := hZ.1.diag_nonneg
    exact ⟨by linarith, by linarith⟩
  · rw [Optimization.SymmSDP.primalObjective_def]
    dsimp [xSubSDP]
    rw [symmTraceInner_fromBlocks_zero, Matrix.symmTraceInner_zero_left, add_zero]

private lemma xSubSDP_dualSlack_eq [DecidableEq Ng] [DecidableEq Nd]
    (P : OPFProblem Ng Nd) (M : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ)
    (γBar γUnder : Bus Ng Nd → ℝ) :
    (xSubSDP P M).dualSlack (Sum.elim γBar γUnder) =
      Matrix.fromBlocks (M + diagMatrix (Sum.elim (γBar - γUnder) (γBar - γUnder))) 0 0
        (diagMatrix (Sum.elim γBar γUnder)) := by
  rw [Optimization.SymmSDP.dualSlack_def]
  ext (k₁ | s₁) (k₂ | s₂)
  · rw [Matrix.sub_apply, Matrix.sum_apply, Fintype.sum_sum_type]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, xSubSDP, Sum.elim_inl,
      Sum.elim_inr, Matrix.fromBlocks_apply₁₁]
    by_cases hkk : k₁ = k₂
    · subst hkk
      rcases k₁ with b₀ | b₀ <;> simp [diagMatrix_apply_same, mul_ite] <;> ring
    · simp [diagMatrix_apply_ne _ hkk]
  · rw [Matrix.sub_apply, Matrix.sum_apply, Fintype.sum_sum_type]
    simp [xSubSDP]
  · rw [Matrix.sub_apply, Matrix.sum_apply, Fintype.sum_sum_type]
    simp [xSubSDP]
  · rw [Matrix.sub_apply, Matrix.sum_apply, Fintype.sum_sum_type]
    simp only [Matrix.smul_apply, smul_eq_mul, xSubSDP, Sum.elim_inl, Sum.elim_inr,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_sub]
    by_cases hss : s₁ = s₂
    · subst hss
      rcases s₁ with b₀ | b₀ <;>
        simp [diagMatrix_apply_same, mul_ite]
    · simp [diagMatrix_apply_ne _ hss]

private lemma xSubSDP_dualObjective_eq [DecidableEq Ng] [DecidableEq Nd]
    (P : OPFProblem Ng Nd) (M : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ)
    (γBar γUnder : Bus Ng Nd → ℝ) :
    (xSubSDP P M).dualObjective (Sum.elim γBar γUnder) =
      ∑ b : Bus Ng Nd, (γUnder b * P.vMin b - γBar b * P.vMax b) := by
  rw [Optimization.SymmSDP.dualObjective_def, Fintype.sum_sum_type]
  dsimp [xSubSDP]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma abs_dotProduct_mulVec_le {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (v : ι → ℝ) :
    |v ⬝ᵥ (M *ᵥ v)| ≤ ∑ k : ι, (∑ l : ι, |M k l|) * v k ^ 2 := by
  have hexp : v ⬝ᵥ (M *ᵥ v) = ∑ k : ι, ∑ l : ι, M k l * (v k * v l) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hexp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k : ι, |∑ l : ι, M k l * (v k * v l)|
      ≤ ∑ k : ι, ∑ l : ι, |M k l * (v k * v l)| :=
          Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : ι, ∑ l : ι, |M k l| * ((v k ^ 2 + v l ^ 2) / 2) := by
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
        rw [abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hsq : 0 ≤ (|v k| - |v l|) ^ 2 := sq_nonneg _
        rw [sub_sq, sq_abs, sq_abs] at hsq
        linarith
    _ = (1 / 2 : ℝ) * ∑ k : ι, ∑ l : ι, |M k l| * v k ^ 2 +
          (1 / 2 : ℝ) * ∑ k : ι, ∑ l : ι, |M k l| * v l ^ 2 := by
        simp only [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ k : ι, (∑ l : ι, |M k l|) * v k ^ 2 := by
        have hswap : ∑ k : ι, ∑ l : ι, |M k l| * v l ^ 2 =
            ∑ l : ι, ∑ k : ι, |M l k| * v l ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hM.apply l k]
        rw [hswap, ← two_mul, ← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul]
        exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm

private lemma xSubSDP_hasDualSlater [DecidableEq Ng] [DecidableEq Nd] (P : OPFProblem Ng Nd)
    {M : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ} (hM : M.IsSymm) :
    ∃ y₀ : Bus Ng Nd ⊕ Bus Ng Nd → ℝ, (xSubSDP P M).IsStrictlyDualFeasible y₀ := by
  let gammaUnder : Bus Ng Nd → ℝ := fun _ ↦ 1
  let gammaBar : Bus Ng Nd → ℝ := fun b ↦
    2 + ∑ k : XVar Ng Nd, |M (Sum.inl b) k| + ∑ k : XVar Ng Nd, |M (Sum.inr b) k|
  refine ⟨Sum.elim gammaBar gammaUnder, ?_⟩
  rw [Optimization.SymmSDP.isStrictlyDualFeasible_iff, xSubSDP_dualSlack_eq,
    posDef_fromBlocks_zero_iff]
  refine ⟨?_, ?_⟩
  · have hH : (M + diagMatrix (Sum.elim (gammaBar - gammaUnder)
        (gammaBar - gammaUnder))).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (hM.add (symm_diagMatrix' _))
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_
    rw [star_trivial, Matrix.add_mulVec, dotProduct_add, diagMatrix_eq_diagonal]
    have hdiag : v ⬝ᵥ (Matrix.diagonal
          (Sum.elim (gammaBar - gammaUnder) (gammaBar - gammaUnder)) *ᵥ v) =
        ∑ k : XVar Ng Nd,
          Sum.elim (gammaBar - gammaUnder) (gammaBar - gammaUnder) k * v k ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hbd := (abs_le.mp (abs_dotProduct_mulVec_le hM v)).1
    have hvne : ∃ k₀ : XVar Ng Nd, v k₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hv (funext h0)
    obtain ⟨k₀, hk₀⟩ := hvne
    have hsum_pos : 0 < ∑ k : XVar Ng Nd, v k ^ 2 :=
      Finset.sum_pos' (fun k _ ↦ sq_nonneg (v k)) ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero hk₀⟩
    have hdom : ∑ k : XVar Ng Nd, (1 + ∑ l : XVar Ng Nd, |M k l|) * v k ^ 2 ≤
        ∑ k : XVar Ng Nd, Sum.elim (gammaBar - gammaUnder) (gammaBar - gammaUnder) k * v k ^ 2 := by
      refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rcases k with b | b
      · simp only [Sum.elim_inl, Pi.sub_apply, gammaBar, gammaUnder]
        linarith [Finset.sum_nonneg (fun l (_ : l ∈ Finset.univ) ↦ abs_nonneg (M (Sum.inr b) l))]
      · simp only [Sum.elim_inr, Pi.sub_apply, gammaBar, gammaUnder]
        linarith [Finset.sum_nonneg (fun l (_ : l ∈ Finset.univ) ↦ abs_nonneg (M (Sum.inl b) l))]
    have hexpand : ∑ k : XVar Ng Nd, (1 + ∑ l : XVar Ng Nd, |M k l|) * v k ^ 2 =
        ∑ k : XVar Ng Nd, v k ^ 2 + ∑ k : XVar Ng Nd, (∑ l : XVar Ng Nd, |M k l|) * v k ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  · rw [diagMatrix_eq_diagonal]
    refine Matrix.PosDef.diagonal fun s ↦ ?_
    rcases s with b | b
    · have h1 : 0 ≤ ∑ k : XVar Ng Nd, |M (Sum.inl b) k| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have h2 : 0 ≤ ∑ k : XVar Ng Nd, |M (Sum.inr b) k| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      dsimp [gammaBar]; linarith
    · dsimp [gammaUnder]; norm_num

private lemma exists_x_dualizer (P : OPFProblem Ng Nd)
    (hv_box : ∀ b : Bus Ng Nd, P.vMin b ≤ P.vMax b) (hv_nn : ∀ b : Bus Ng Nd, 0 ≤ P.vMax b)
    {M : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ} (hM : M.IsSymm) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (γBar γUnder : Bus Ng Nd → ℝ) (XStar : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ),
      (∀ b : Bus Ng Nd, 0 ≤ γBar b ∧ 0 ≤ γUnder b) ∧
      (M + diagMatrix (Sum.elim (γBar - γUnder) (γBar - γUnder))).PosSemidef ∧
      XStar.PosSemidef ∧
      (∀ b : Bus Ng Nd, P.vMin b ≤ XStar (Sum.inl b) (Sum.inl b) +
        XStar (Sum.inr b) (Sum.inr b) ∧
        XStar (Sum.inl b) (Sum.inl b) + XStar (Sum.inr b) (Sum.inr b) ≤ P.vMax b) ∧
      Matrix.symmTraceInner M XStar - δ <
        ∑ b : Bus Ng Nd, (γUnder b * P.vMin b - γBar b * P.vMax b) := by
  let _ := Classical.decEq Ng
  let _ := Classical.decEq Nd
  let X₀ : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ :=
    diagMatrix (Sum.elim (fun b ↦ max (P.vMin b) 0) 0)
  have hX₀_psd : X₀.PosSemidef := by
    dsimp [X₀]
    rw [diagMatrix_eq_diagonal]
    refine Matrix.PosSemidef.diagonal fun s ↦ ?_
    rcases s with b | b
    · simp
    · simp
  have hX₀_box : ∀ b : Bus Ng Nd,
      P.vMin b ≤ X₀ (Sum.inl b) (Sum.inl b) + X₀ (Sum.inr b) (Sum.inr b) ∧
      X₀ (Sum.inl b) (Sum.inl b) + X₀ (Sum.inr b) (Sum.inr b) ≤ P.vMax b := fun b ↦ by
    simp only [X₀, diagMatrix_apply_same, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero]
    exact ⟨le_max_left _ _, max_le (hv_box b) (hv_nn b)⟩
  obtain ⟨hZ₀, _⟩ := xSubSDP_primalFeasible_of_box P M hX₀_psd hX₀_box
  obtain ⟨y₀, hy₀⟩ := xSubSDP_hasDualSlater P hM
  obtain ⟨heq, ZStar, hZStar_feas, hZStar_obj⟩ :=
    Optimization.SymmSDP.dualValue_eq_primalValue_of_slater (xSubSDP_isSymm P hM) hZ₀ hy₀
  have hlt_sup : (xSubSDP P M).primalValue - δ < (xSubSDP P M).dualValue := by
    rw [heq]; linarith
  have hne : (xSubSDP P M).dualObjectiveSet.Nonempty :=
    ⟨(xSubSDP P M).dualObjective y₀, y₀, hy₀.isDualFeasible, rfl⟩
  rw [Optimization.SymmSDP.dualValue_def] at hlt_sup
  obtain ⟨_, ⟨y_dual, hy_feas, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne hlt_sup
  change (xSubSDP P M).IsDualFeasible y_dual at hy_feas
  let γBar : Bus Ng Nd → ℝ := y_dual ∘ Sum.inl
  let γUnder : Bus Ng Nd → ℝ := y_dual ∘ Sum.inr
  have hy_eq : Sum.elim γBar γUnder = y_dual := by ext (b | b) <;> rfl
  rw [← hy_eq, Optimization.SymmSDP.isDualFeasible_iff, xSubSDP_dualSlack_eq,
    posSemidef_fromBlocks_zero_iff] at hy_feas
  have hgam_nn : ∀ b : Bus Ng Nd, 0 ≤ γBar b ∧ 0 ≤ γUnder b := by
    have hd := hy_feas.2
    rw [diagMatrix_eq_diagonal] at hd
    intro b
    exact ⟨by simpa using hd.diag_nonneg (i := Sum.inl b),
      by simpa using hd.diag_nonneg (i := Sum.inr b)⟩
  obtain ⟨hXStar_psd, hXStar_box, hZStar_tr⟩ := xSubSDP_of_isPrimalFeasible P M hZStar_feas
  rw [← hy_eq, xSubSDP_dualObjective_eq] at hgt
  refine ⟨γBar, γUnder, ZStar.toBlocks₁₁, hgam_nn, hy_feas.1, hXStar_psd, hXStar_box, ?_⟩
  linarith

private lemma exists_sdpDual_of_phi (P : OPFProblem Ng Nd)
    (hC : ∀ i : Ng, 0 ≤ P.costQuad i)
    (hp_box : ∀ i : Ng, P.pMin i ≤ P.pMax i) (hq_box : ∀ i : Ng, P.qMin i ≤ P.qMax i)
    (hv_box : ∀ b : Bus Ng Nd, P.vMin b ≤ P.vMax b) (hv_nn : ∀ b : Bus Ng Nd, 0 ≤ P.vMax b)
    (φ : Constr Ng Nd → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (d : OPFDualVars Ng Nd) (yStar : YVar Ng → ℝ)
      (XStar : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ),
      P.IsSDPDualFeasible d ∧
      (∀ i : Ng, P.pMin i ≤ yStar (Sum.inl i) ∧ yStar (Sum.inl i) ≤ P.pMax i) ∧
      (∀ i : Ng, P.qMin i ≤ yStar (Sum.inr i) ∧ yStar (Sum.inr i) ≤ P.qMax i) ∧
      XStar.PosSemidef ∧
      (∀ b : Bus Ng Nd, P.vMin b ≤ XStar (Sum.inl b) (Sum.inl b) +
        XStar (Sum.inr b) (Sum.inr b) ∧
        XStar (Sum.inl b) (Sum.inl b) + XStar (Sum.inr b) (Sum.inr b) ≤ P.vMax b) ∧
      P.opfObjective (yStar ∘ Sum.inl) +
        ∑ r : Constr Ng Nd, φ r * (Matrix.symmTraceInner (P.quadMat r) XStar +
          P.linVec r ⬝ᵥ yStar - P.rhsVal r) - δ < P.sdpDualObjective d := by
  obtain ⟨θBarP, θUnderP, θBarQ, θUnderQ, ρ, yStar, hθ_nn, hy_p, hy_q, hquad_nn, hy_eq⟩ :=
    exists_y_quad_dualizer P hC hp_box hq_box φ
  let M : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ := ∑ r : Constr Ng Nd, φ r • P.quadMat r
  have hM : M.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Matrix.transpose_smul, (P.isSymm_quadMat r).eq]
  obtain ⟨γBar, γUnder, XStar, hγ_nn, hM_psd, hX_psd, hX_box, hX_lt⟩ :=
    exists_x_dualizer P hv_box hv_nn hM hδ
  let d : OPFDualVars Ng Nd :=
    { phi := φ
      gammaBar := γBar
      gammaUnderline := γUnder
      thetaBarP := θBarP
      thetaUnderlineP := θUnderP
      thetaBarQ := θBarQ
      thetaUnderlineQ := θUnderQ
      rho := ρ }
  have hslack : P.dualLinSlack d = P.costVec + Sum.elim θBarP θBarQ -
      Sum.elim θUnderP θUnderQ + ∑ r : Constr Ng Nd, φ r • P.linVec r := by
    ext (i | i)
    · rw [P.dualLinSlack_inl]
      simp only [Pi.add_apply, Pi.sub_apply, OPFProblem.costVec_inl, Sum.elim_inl,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, P.sum_mul_linVec_inl, d]
    · rw [P.dualLinSlack_inr]
      simp only [Pi.add_apply, Pi.sub_apply, OPFProblem.costVec_inr, zero_add, Sum.elim_inr,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, P.sum_mul_linVec_inr, d]
  have htop : (P.dualTopBlock d).PosSemidef := by
    rw [P.dualTopBlock_posSemidef_iff d hC, hslack]
    exact hquad_nn
  have hgp : d.gammaPrime = Sum.elim (γBar - γUnder) (γBar - γUnder) := by
    ext (b | b) <;> simp [OPFDualVars.gammaPrime_inl, OPFDualVars.gammaPrime_inr, d]
  have hbot : (P.dualBotBlock d).PosSemidef := by
    rw [OPFProblem.dualBotBlock_def, hgp]
    exact hM_psd
  have hfeas : P.IsSDPDualFeasible d := by
    rw [OPFProblem.isSDPDualFeasible_iff, OPFProblem.dualBlockMatrix_def,
      Matrix.posSemidef_fromBlocks_zero_iff]
    exact ⟨⟨htop, hbot⟩, hγ_nn, hθ_nn⟩
  have hM_tr : Matrix.symmTraceInner M XStar =
      ∑ r : Constr Ng Nd, φ r * Matrix.symmTraceInner (P.quadMat r) XStar := by
    dsimp [M]
    rw [Matrix.symmTraceInner_sum_left]
    exact Finset.sum_congr rfl fun r _ ↦ Matrix.symmTraceInner_smul_left _ _ _
  have hobj_eq : P.sdpDualObjective d =
      P.opfObjective (yStar ∘ Sum.inl) + ∑ r : Constr Ng Nd, φ r * (P.linVec r ⬝ᵥ yStar) +
        ∑ b : Bus Ng Nd, (γUnder b * P.vMin b - γBar b * P.vMax b) -
        ∑ r : Constr Ng Nd, φ r * P.rhsVal r := by
    rw [OPFProblem.sdpDualObjective_def]
    dsimp [d]
    linarith [hy_eq]
  have hsum_split : ∑ r : Constr Ng Nd, φ r * (Matrix.symmTraceInner (P.quadMat r) XStar +
        P.linVec r ⬝ᵥ yStar - P.rhsVal r) =
      Matrix.symmTraceInner M XStar + ∑ r : Constr Ng Nd, φ r * (P.linVec r ⬝ᵥ yStar) -
        ∑ r : Constr Ng Nd, φ r * P.rhsVal r := by
    rw [hM_tr, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  refine ⟨d, yStar, XStar, hfeas, hy_p, hy_q, hX_psd, hX_box, ?_⟩
  linarith [hX_lt, hobj_eq, hsum_split]

end XSubSDPFintype

end XSubSDP

end DualSubproblems

section CompactSeparationStrongDuality

private lemma psd_offDiag_sq_le {ι : Type*} [Finite ι] {X : Matrix ι ι ℝ} (hX : X.PosSemidef)
    (k l : ι) : X k l ^ 2 ≤ X k k * X l l := by
  classical
  let _ := Fintype.ofFinite ι
  rcases eq_or_ne k l with rfl | hkl
  · rw [sq]
  have hsym : X l k = X k l := ((Matrix.isHermitian_iff_isSymm.mp hX.isHermitian).apply l k).symm
  have hdiag : 0 ≤ X l l := hX.diag_nonneg
  rcases hdiag.eq_or_lt with h0 | hpos
  · by_contra! hgt
    have hne : X k l ≠ 0 := fun hkl0 ↦ by
      have hnn : 0 ≤ X k k * X l l := mul_nonneg hX.diag_nonneg hX.diag_nonneg
      nlinarith [sq_nonneg (X k l)]
    let s : ℝ := -(X k k + 1) / (2 * X k l)
    let v : ι → ℝ := fun m ↦ (if m = k then 1 else 0) + (if m = l then s else 0)
    have hnn := hX.dotProduct_mulVec_nonneg v
    rw [star_trivial] at hnn
    have hmv : ∀ m : ι, (X *ᵥ v) m = X m k + s * X m l := fun m ↦ by
      simp only [Matrix.mulVec, dotProduct, v, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
      ring
    have hquad : v ⬝ᵥ (X *ᵥ v) = X k k + 2 * s * X k l + s ^ 2 * X l l := by
      simp only [dotProduct, v, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hmv, hsym]
      ring
    have heval : X k k + 2 * s * X k l + s ^ 2 * X l l = -1 := by
      rw [← h0]; dsimp [s]; field_simp [hne]; ring
    linarith
  · let v : ι → ℝ := fun m ↦ (if m = k then X l l else 0) + (if m = l then -X k l else 0)
    have hnn := hX.dotProduct_mulVec_nonneg v
    rw [star_trivial] at hnn
    have hmv : ∀ m : ι, (X *ᵥ v) m = X m k * X l l - X m l * X k l := fun m ↦ by
      simp only [Matrix.mulVec, dotProduct, v, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hquad : v ⬝ᵥ (X *ᵥ v) = X l l * (X k k * X l l - X k l ^ 2) := by
      simp only [dotProduct, v, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hmv, hsym]
      ring
    rw [hquad] at hnn
    nlinarith

variable {Ng Nd : Type*} [Fintype Ng] [Fintype Nd]

private def reducedDomSet (P : OPFProblem Ng Nd) :
    Set (EuclideanSpace ℝ (YVar Ng) × Matrix.SymmFrobenius (XVar Ng Nd)) :=
  { p | (∀ b : Bus Ng Nd, P.vMin b ≤ p.2.toMatrix (Sum.inl b) (Sum.inl b) +
          p.2.toMatrix (Sum.inr b) (Sum.inr b) ∧
          p.2.toMatrix (Sum.inl b) (Sum.inl b) + p.2.toMatrix (Sum.inr b) (Sum.inr b) ≤
            P.vMax b) ∧
        (∀ i : Ng, P.pMin i ≤ p.1.ofLp (Sum.inl i) ∧ p.1.ofLp (Sum.inl i) ≤ P.pMax i) ∧
        (∀ i : Ng, P.qMin i ≤ p.1.ofLp (Sum.inr i) ∧ p.1.ofLp (Sum.inr i) ≤ P.qMax i) ∧
        p.2.toMatrix.PosSemidef }

private lemma isCompact_reducedDomSet (P : OPFProblem Ng Nd) :
    IsCompact (reducedDomSet P) := by
  let My : ℝ := ∑ i : Ng, (max |P.pMin i| |P.pMax i| + max |P.qMin i| |P.qMax i|)
  let Mv : ℝ := ∑ b : Bus Ng Nd, max (P.vMax b) 0
  let R : ℝ := max My ((Fintype.card (XVar Ng Nd) : ℝ) * Mv)
  have hclosed : IsClosed (reducedDomSet P) := by
    have heq : reducedDomSet P =
        (⋂ b : Bus Ng Nd,
          { p | P.vMin b ≤ p.2.toMatrix (Sum.inl b) (Sum.inl b) +
            p.2.toMatrix (Sum.inr b) (Sum.inr b) } ∩
          { p | p.2.toMatrix (Sum.inl b) (Sum.inl b) +
            p.2.toMatrix (Sum.inr b) (Sum.inr b) ≤ P.vMax b }) ∩
        (⋂ i : Ng, { p | P.pMin i ≤ p.1.ofLp (Sum.inl i) } ∩
          { p | p.1.ofLp (Sum.inl i) ≤ P.pMax i }) ∩
        (⋂ i : Ng, { p | P.qMin i ≤ p.1.ofLp (Sum.inr i) } ∩
          { p | p.1.ofLp (Sum.inr i) ≤ P.qMax i }) ∩
        { p : EuclideanSpace ℝ (YVar Ng) × Matrix.SymmFrobenius (XVar Ng Nd) |
          p.2 ∈ ProperCone.psdCone (XVar Ng Nd) } := by
      ext p
      simp only [reducedDomSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        ProperCone.mem_psdCone_iff]
      tauto
    rw [heq]
    have hc_y : ∀ y : YVar Ng,
        Continuous fun p : EuclideanSpace ℝ (YVar Ng) × Matrix.SymmFrobenius (XVar Ng Nd) ↦
          p.1.ofLp y := fun y ↦ (PiLp.continuous_apply 2 (fun _ ↦ ℝ) y).comp continuous_fst
    have hc_X : ∀ u v : XVar Ng Nd,
        Continuous fun p : EuclideanSpace ℝ (YVar Ng) × Matrix.SymmFrobenius (XVar Ng Nd) ↦
          p.2.toMatrix u v :=
      fun u v ↦ (Matrix.SymmFrobenius.continuous_toMatrix_apply u v).comp continuous_snd
    refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_
    · exact isClosed_iInter fun b ↦ IsClosed.inter
        (isClosed_le continuous_const ((hc_X (Sum.inl b) (Sum.inl b)).add
          (hc_X (Sum.inr b) (Sum.inr b))))
        (isClosed_le ((hc_X (Sum.inl b) (Sum.inl b)).add (hc_X (Sum.inr b) (Sum.inr b)))
          continuous_const)
    · exact isClosed_iInter fun i ↦ IsClosed.inter
        (isClosed_le continuous_const (hc_y (Sum.inl i)))
        (isClosed_le (hc_y (Sum.inl i)) continuous_const)
    · exact isClosed_iInter fun i ↦ IsClosed.inter
        (isClosed_le continuous_const (hc_y (Sum.inr i)))
        (isClosed_le (hc_y (Sum.inr i)) continuous_const)
    · exact (ProperCone.psdCone (XVar Ng Nd)).isClosed.preimage continuous_snd
  have hsub : reducedDomSet P ⊆ Metric.closedBall 0 R := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    have hy_norm : ‖p.1‖ ≤ My := by
      have hMy : 0 ≤ My := Finset.sum_nonneg fun i _ ↦
        add_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))
          (le_trans (abs_nonneg _) (le_max_left _ _))
      have hsq : ‖p.1‖ ^ 2 ≤ My ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
        simp only [Real.norm_eq_abs, sq_abs]
        have hsum_le : ∑ i : Ng, p.1.ofLp (Sum.inl i) ^ 2 + ∑ i : Ng, p.1.ofLp (Sum.inr i) ^ 2 ≤
            (∑ i : Ng, (|p.1.ofLp (Sum.inl i)| + |p.1.ofLp (Sum.inr i)|)) ^ 2 := by
          have hnn : ∀ i : Ng, 0 ≤ |p.1.ofLp (Sum.inl i)| + |p.1.ofLp (Sum.inr i)| := fun i ↦
            add_nonneg (abs_nonneg _) (abs_nonneg _)
          have h1 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
            (f := fun i : Ng ↦ |p.1.ofLp (Sum.inl i)| + |p.1.ofLp (Sum.inr i)|) fun i _ ↦ hnn i
          have h2 : ∑ i : Ng, (p.1.ofLp (Sum.inl i) ^ 2 + p.1.ofLp (Sum.inr i) ^ 2) ≤
              ∑ i : Ng, (|p.1.ofLp (Sum.inl i)| + |p.1.ofLp (Sum.inr i)|) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [add_sq, sq_abs, sq_abs]
            linarith [mul_nonneg (abs_nonneg (p.1.ofLp (Sum.inl i)))
              (abs_nonneg (p.1.ofLp (Sum.inr i)))]
          rw [Finset.sum_add_distrib] at h2
          exact h2.trans h1
        have hbox : ∑ i : Ng, (|p.1.ofLp (Sum.inl i)| + |p.1.ofLp (Sum.inr i)|) ≤ My := by
          refine Finset.sum_le_sum fun i _ ↦ add_le_add ?_ ?_
          · obtain ⟨hl, hu⟩ := hp.2.1 i
            rw [abs_le]
            exact ⟨by linarith [neg_abs_le (P.pMin i), le_max_left |P.pMin i| |P.pMax i|],
              by linarith [le_abs_self (P.pMax i), le_max_right |P.pMin i| |P.pMax i|]⟩
          · obtain ⟨hl, hu⟩ := hp.2.2.1 i
            rw [abs_le]
            exact ⟨by linarith [neg_abs_le (P.qMin i), le_max_left |P.qMin i| |P.qMax i|],
              by linarith [le_abs_self (P.qMax i), le_max_right |P.qMin i| |P.qMax i|]⟩
        exact hsum_le.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦
          add_nonneg (abs_nonneg _) (abs_nonneg _)) hbox 2)
      exact (sq_le_sq₀ (norm_nonneg _) hMy).mp hsq
    have hX_norm : ‖p.2‖ ≤ (Fintype.card (XVar Ng Nd) : ℝ) * Mv := by
      have hMv : 0 ≤ Mv := Finset.sum_nonneg fun b _ ↦ le_max_right _ _
      have hdiag : ∀ k : XVar Ng Nd, 0 ≤ p.2.toMatrix k k ∧ p.2.toMatrix k k ≤ Mv := fun k ↦ by
        refine ⟨hp.2.2.2.diag_nonneg, ?_⟩
        rcases k with b | b
        · have hb : p.2.toMatrix (Sum.inl b) (Sum.inl b) ≤ P.vMax b := by
            linarith [(hp.1 b).2, hp.2.2.2.diag_nonneg (i := Sum.inr b)]
          have hb' : P.vMax b ≤ Mv :=
            Finset.single_le_sum (fun b' _ ↦ le_max_right (P.vMax b') 0) (Finset.mem_univ b)
              |>.trans' (le_max_left _ _)
          exact hb.trans hb'
        · have hb : p.2.toMatrix (Sum.inr b) (Sum.inr b) ≤ P.vMax b := by
            linarith [(hp.1 b).2, hp.2.2.2.diag_nonneg (i := Sum.inl b)]
          have hb' : P.vMax b ≤ Mv :=
            Finset.single_le_sum (fun b' _ ↦ le_max_right (P.vMax b') 0) (Finset.mem_univ b)
              |>.trans' (le_max_left _ _)
          exact hb.trans hb'
      have hentry : ∀ k l : XVar Ng Nd, p.2.toMatrix k l ^ 2 ≤ Mv ^ 2 := fun k l ↦ by
        have hpsd := psd_offDiag_sq_le hp.2.2.2 k l
        have hk := hdiag k
        have hl := hdiag l
        calc p.2.toMatrix k l ^ 2 ≤ p.2.toMatrix k k * p.2.toMatrix l l := hpsd
          _ ≤ Mv * Mv := mul_le_mul hk.2 hl.2 hl.1 hMv
          _ = Mv ^ 2 := (sq Mv).symm
      have hsq : ‖p.2‖ ^ 2 ≤ ((Fintype.card (XVar Ng Nd) : ℝ) * Mv) ^ 2 := by
        rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
        calc ∑ k : XVar Ng Nd, ∑ l : XVar Ng Nd, p.2.toMatrix k l ^ 2
            ≤ ∑ _k : XVar Ng Nd, ∑ _l : XVar Ng Nd, Mv ^ 2 :=
                Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hentry k l
          _ = ((Fintype.card (XVar Ng Nd) : ℝ) * Mv) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hMv)).mp hsq
    exact ⟨hy_norm.trans (le_max_left _ _), hX_norm.trans (le_max_right _ _)⟩
  exact IsCompact.of_isClosed_subset (isCompact_closedBall 0 R) hclosed hsub

private noncomputable def eqResidual (P : OPFProblem Ng Nd)
    (p : EuclideanSpace ℝ (YVar Ng) × Matrix.SymmFrobenius (XVar Ng Nd)) (r : Constr Ng Nd) : ℝ :=
  Matrix.symmTraceInner (P.quadMat r) p.2.toMatrix + P.linVec r ⬝ᵥ p.1.ofLp - P.rhsVal r

private lemma continuous_eqResidual (P : OPFProblem Ng Nd) (r : Constr Ng Nd) :
    Continuous (fun p ↦ eqResidual P p r) := by
  have hc_tr : Continuous
      (fun p : EuclideanSpace ℝ (YVar Ng) × Matrix.SymmFrobenius (XVar Ng Nd) ↦
        Matrix.symmTraceInner (P.quadMat r) p.2.toMatrix) := by
    simp only [Matrix.symmTraceInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((Matrix.SymmFrobenius.continuous_toMatrix_apply j i).comp
        continuous_snd)
  have hc_lin : Continuous
      (fun p : EuclideanSpace ℝ (YVar Ng) × Matrix.SymmFrobenius (XVar Ng Nd) ↦
        P.linVec r ⬝ᵥ p.1.ofLp) := by
    simp only [dotProduct]
    exact continuous_finsetSum _ fun y _ ↦
      continuous_const.mul ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) y).comp continuous_fst)
  exact (hc_tr.add hc_lin).sub continuous_const

private lemma continuous_objMap (P : OPFProblem Ng Nd) :
    Continuous (fun p : EuclideanSpace ℝ (YVar Ng) × Matrix.SymmFrobenius (XVar Ng Nd) ↦
      P.opfObjective (p.1.ofLp ∘ Sum.inl)) := by
  simp only [OPFProblem.opfObjective_apply, Function.comp_def]
  exact continuous_finsetSum _ fun i _ ↦
    (continuous_const.mul (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) (Sum.inl i)).comp
      continuous_fst).pow 2)).add
    (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) (Sum.inl i)).comp continuous_fst))

private def epigraphSet (P : OPFProblem Ng Nd) (v : ℝ) :
    Set (EuclideanSpace ℝ (Constr Ng Nd ⊕ Unit)) :=
  { z | ∃ p ∈ reducedDomSet P,
    P.opfObjective (p.1.ofLp ∘ Sum.inl) - v ≤ z.ofLp (Sum.inr ()) ∧
    ∀ r : Constr Ng Nd, z.ofLp (Sum.inl r) = eqResidual P p r }

private lemma convex_epigraphSet (P : OPFProblem Ng Nd) (hC : ∀ i : Ng, 0 ≤ P.costQuad i)
    (v : ℝ) : Convex ℝ (epigraphSet P v) := by
  rintro z₁ ⟨p₁, hp₁, ht₁, heq₁⟩ z₂ ⟨p₂, hp₂, ht₂, heq₂⟩ a b ha hb hab
  have hp_conv : Convex ℝ (reducedDomSet P) := by
    rintro q₁ hq₁ q₂ hq₂ u v' hu hv' huv
    refine ⟨fun b' ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · simp only [Prod.snd_add, Prod.smul_snd, map_add, map_smul, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      have hsum : (u * q₁.2.toMatrix (Sum.inl b') (Sum.inl b') +
            v' * q₂.2.toMatrix (Sum.inl b') (Sum.inl b')) +
            (u * q₁.2.toMatrix (Sum.inr b') (Sum.inr b') +
            v' * q₂.2.toMatrix (Sum.inr b') (Sum.inr b')) =
          u * (q₁.2.toMatrix (Sum.inl b') (Sum.inl b') +
            q₁.2.toMatrix (Sum.inr b') (Sum.inr b')) +
          v' * (q₂.2.toMatrix (Sum.inl b') (Sum.inl b') +
            q₂.2.toMatrix (Sum.inr b') (Sum.inr b')) := by ring
      rw [hsum]
      exact ⟨by linarith [mul_le_mul_of_nonneg_left (hq₁.1 b').1 hu,
          mul_le_mul_of_nonneg_left (hq₂.1 b').1 hv',
          show u * P.vMin b' + v' * P.vMin b' = P.vMin b' by rw [← add_mul, huv, one_mul]],
        by linarith [mul_le_mul_of_nonneg_left (hq₁.1 b').2 hu,
          mul_le_mul_of_nonneg_left (hq₂.1 b').2 hv',
          show u * P.vMax b' + v' * P.vMax b' = P.vMax b' by rw [← add_mul, huv, one_mul]]⟩
    · simp only [Prod.fst_add, Prod.smul_fst, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      exact ⟨by linarith [mul_le_mul_of_nonneg_left (hq₁.2.1 i).1 hu,
          mul_le_mul_of_nonneg_left (hq₂.2.1 i).1 hv',
          show u * P.pMin i + v' * P.pMin i = P.pMin i by rw [← add_mul, huv, one_mul]],
        by linarith [mul_le_mul_of_nonneg_left (hq₁.2.1 i).2 hu,
          mul_le_mul_of_nonneg_left (hq₂.2.1 i).2 hv',
          show u * P.pMax i + v' * P.pMax i = P.pMax i by rw [← add_mul, huv, one_mul]]⟩
    · simp only [Prod.fst_add, Prod.smul_fst, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      exact ⟨by linarith [mul_le_mul_of_nonneg_left (hq₁.2.2.1 i).1 hu,
          mul_le_mul_of_nonneg_left (hq₂.2.2.1 i).1 hv',
          show u * P.qMin i + v' * P.qMin i = P.qMin i by rw [← add_mul, huv, one_mul]],
        by linarith [mul_le_mul_of_nonneg_left (hq₁.2.2.1 i).2 hu,
          mul_le_mul_of_nonneg_left (hq₂.2.2.1 i).2 hv',
          show u * P.qMax i + v' * P.qMax i = P.qMax i by rw [← add_mul, huv, one_mul]]⟩
    · simp only [Prod.snd_add, Prod.smul_snd, map_add, map_smul]
      exact (hq₁.2.2.2.smul hu).add (hq₂.2.2.2.smul hv')
  refine ⟨a • p₁ + b • p₂, hp_conv hp₁ hp₂ ha hb hab, ?_, fun r ↦ ?_⟩
  · have hobj := (P.convexOn_opfObjective hC).2 (Set.mem_univ (p₁.1.ofLp ∘ Sum.inl))
      (Set.mem_univ (p₂.1.ofLp ∘ Sum.inl)) ha hb hab
    have hcomp : a • (p₁.1.ofLp ∘ Sum.inl) + b • (p₂.1.ofLp ∘ Sum.inl) =
        ((a • p₁ + b • p₂).1.ofLp ∘ Sum.inl) := rfl
    rw [hcomp, smul_eq_mul, smul_eq_mul] at hobj
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left ht₁ ha, mul_le_mul_of_nonneg_left ht₂ hb,
      show a * v + b * v = v by rw [← add_mul, hab, one_mul]]
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      heq₁ r, heq₂ r, eqResidual, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      map_add, map_smul, Matrix.symmTraceInner_add_right, Matrix.symmTraceInner_smul_right,
      dotProduct_add, dotProduct_smul]
    calc a * (Matrix.symmTraceInner (P.quadMat r) p₁.2.toMatrix +
          P.linVec r ⬝ᵥ p₁.1.ofLp - P.rhsVal r) +
          b * (Matrix.symmTraceInner (P.quadMat r) p₂.2.toMatrix +
          P.linVec r ⬝ᵥ p₂.1.ofLp - P.rhsVal r)
        = a * Matrix.symmTraceInner (P.quadMat r) p₁.2.toMatrix +
            b * Matrix.symmTraceInner (P.quadMat r) p₂.2.toMatrix +
            (a * (P.linVec r ⬝ᵥ p₁.1.ofLp) + b * (P.linVec r ⬝ᵥ p₂.1.ofLp)) -
            (a + b) * P.rhsVal r := by ring
      _ = _ := by rw [hab, one_mul]

private lemma isClosed_epigraphSet (P : OPFProblem Ng Nd) (v : ℝ) :
    IsClosed (epigraphSet P v) := by
  refine IsSeqClosed.isClosed fun u z humem huz ↦ ?_
  choose p hp ht heq using humem
  have hcomp := isCompact_reducedDomSet P
  have hmap : Filter.map p Filter.atTop ≤ Filter.principal (reducedDomSet P) :=
    Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall hp))
  obtain ⟨pStar, hpStar, hclust⟩ := hcomp.exists_clusterPt hmap
  let G : Filter ℕ := Filter.comap p (nhds pStar) ⊓ Filter.atTop
  have hG_ne : G.NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    rw [Filter.inf_eq_bot_iff] at hbot
    obtain ⟨A, hA, B, hB, hAB⟩ := hbot
    obtain ⟨U, hU, hUp⟩ := Filter.mem_comap.mp hA
    have hdisj : U ∩ p '' B = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_and]
      rintro hx ⟨n, hnB, rfl⟩
      have hmem : n ∈ A ∩ B := ⟨hUp hx, hnB⟩
      rw [hAB] at hmem
      exact hmem
    have hbot2 := hclust.ne
    have hm1 : U ∈ nhds pStar ⊓ Filter.map p Filter.atTop := Filter.mem_inf_of_left hU
    have hm2 : p '' B ∈ nhds pStar ⊓ Filter.map p Filter.atTop :=
      Filter.mem_inf_of_right (Filter.image_mem_map hB)
    have hempty : ∅ ∈ nhds pStar ⊓ Filter.map p Filter.atTop := hdisj ▸ Filter.inter_mem hm1 hm2
    exact hbot2 (Filter.empty_mem_iff_bot.mp hempty)
  have hp_tend : Filter.Tendsto p G (nhds pStar) :=
    Filter.tendsto_inf_left Filter.tendsto_comap
  have hu_tend : Filter.Tendsto u G (nhds z) :=
    huz.mono_left inf_le_right
  refine ⟨pStar, hpStar, ?_, fun r ↦ ?_⟩
  · have hobj_tend : Filter.Tendsto (fun n ↦ P.opfObjective ((p n).1.ofLp ∘ Sum.inl) - v)
        G (nhds (P.opfObjective (pStar.1.ofLp ∘ Sum.inl) - v)) :=
      ((continuous_objMap P).sub continuous_const).continuousAt.tendsto.comp hp_tend
    have hut_tend : Filter.Tendsto (fun n ↦ (u n).ofLp (Sum.inr ())) G
        (nhds (z.ofLp (Sum.inr ()))) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (Sum.inr ())).continuousAt.tendsto.comp hu_tend
    exact le_of_tendsto_of_tendsto' hobj_tend hut_tend ht
  · have hr_tend : Filter.Tendsto (fun n ↦ eqResidual P (p n) r) G
        (nhds (eqResidual P pStar r)) :=
      (continuous_eqResidual P r).continuousAt.tendsto.comp hp_tend
    have hur_tend : Filter.Tendsto (fun n ↦ (u n).ofLp (Sum.inl r)) G
        (nhds (z.ofLp (Sum.inl r))) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (Sum.inl r)).continuousAt.tendsto.comp hu_tend
    exact tendsto_nhds_unique hur_tend (hr_tend.congr fun n ↦ (heq n r).symm)

private lemma zero_not_mem_epigraphSet (P : OPFProblem Ng Nd) {v : ℝ}
    (hv : (v : EReal) < P.reducedSDPOptVal) :
    (0 : EuclideanSpace ℝ (Constr Ng Nd ⊕ Unit)) ∉ epigraphSet P v := by
  rintro ⟨p, hp, ht, heq⟩
  have h0_inr : (0 : EuclideanSpace ℝ (Constr Ng Nd ⊕ Unit)).ofLp (Sum.inr ()) = 0 := rfl
  have h0_inl : ∀ r, (0 : EuclideanSpace ℝ (Constr Ng Nd ⊕ Unit)).ofLp (Sum.inl r) = 0 :=
    fun _ ↦ rfl
  rw [h0_inr] at ht
  have hfeas : P.IsReducedSDPFeasible p.1.ofLp p.2.toMatrix := by
    rw [OPFProblem.isReducedSDPFeasible_iff]
    refine ⟨fun r ↦ ?_, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
    have hr := (heq r).symm
    rw [h0_inl r, eqResidual] at hr
    linarith
  have hle := P.reducedSDPOptVal_le_of_feasible hfeas
  have hlt := lt_of_lt_of_le hv hle
  rw [EReal.coe_lt_coe_iff] at hlt
  linarith

private lemma strict_duality_cut (P : OPFProblem Ng Nd) (hC : ∀ i : Ng, 0 ≤ P.costQuad i)
    (hp_box : ∀ i : Ng, P.pMin i ≤ P.pMax i) (hq_box : ∀ i : Ng, P.qMin i ≤ P.qMax i)
    (hv_box : ∀ b : Bus Ng Nd, P.vMin b ≤ P.vMax b) (hv_nn : ∀ b : Bus Ng Nd, 0 ≤ P.vMax b)
    {v : ℝ} (hv : (v : EReal) < P.reducedSDPOptVal) :
    ∃ d : OPFDualVars Ng Nd, P.IsSDPDualFeasible d ∧ v < P.sdpDualObjective d := by
  classical
  obtain ⟨f, u, hfu0, hfu⟩ := geometric_hahn_banach_point_closed (convex_epigraphSet P hC v)
    (isClosed_epigraphSet P v) (zero_not_mem_epigraphSet P hv)
  rw [map_zero] at hfu0
  let w : EuclideanSpace ℝ (Constr Ng Nd ⊕ Unit) := (InnerProductSpace.toDual ℝ _).symm f
  have hw_gt : ∀ z ∈ epigraphSet P v, u < inner ℝ w z := fun z hz ↦ by
    rw [InnerProductSpace.toDual_symm_apply]
    exact hfu z hz
  let ψ : Constr Ng Nd → ℝ := fun r ↦ w.ofLp (Sum.inl r)
  let α : ℝ := w.ofLp (Sum.inr ())
  have hsep : ∀ p ∈ reducedDomSet P, ∀ t : ℝ, P.opfObjective (p.1.ofLp ∘ Sum.inl) - v ≤ t →
      u < ∑ r : Constr Ng Nd, ψ r * eqResidual P p r + α * t := by
    intro p hp t ht
    let z : EuclideanSpace ℝ (Constr Ng Nd ⊕ Unit) :=
      WithLp.toLp 2 (Sum.elim (eqResidual P p) (fun _ ↦ t))
    have hz : z ∈ epigraphSet P v := ⟨p, hp, ht, fun _ ↦ rfl⟩
    have hlt := hw_gt z hz
    rw [PiLp.inner_apply, Fintype.sum_sum_type] at hlt
    have hunit : (∑ a : Unit, inner ℝ (w.ofLp (Sum.inr a)) (z.ofLp (Sum.inr a))) =
        inner ℝ (w.ofLp (Sum.inr ())) (z.ofLp (Sum.inr ())) := Fintype.sum_unique _
    rw [hunit] at hlt
    simp only [z, Sum.elim_inl, Sum.elim_inr, RCLike.inner_apply, conj_trivial] at hlt
    have heq_sum : ∑ r : Constr Ng Nd, eqResidual P p r * w.ofLp (Sum.inl r) +
          t * w.ofLp (Sum.inr ()) =
        ∑ r : Constr Ng Nd, ψ r * eqResidual P p r + α * t := by
      congr 1
      · exact Finset.sum_congr rfl fun r _ ↦ by dsimp [ψ]; ring
      · dsimp [α]; ring
    linarith
  let y₀ : EuclideanSpace ℝ (YVar Ng) := WithLp.toLp 2 (Sum.elim P.pMin P.qMin)
  let X₀ : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ :=
    diagMatrix (Sum.elim (fun b ↦ max (P.vMin b) 0) 0)
  have hX₀_symm : X₀.IsSymm := symm_diagMatrix' _
  let p₀ : EuclideanSpace ℝ (YVar Ng) × Matrix.SymmFrobenius (XVar Ng Nd) :=
    (y₀, Matrix.SymmFrobenius.ofIsSymm X₀ hX₀_symm)
  have hp₀ : p₀ ∈ reducedDomSet P := by
    refine ⟨fun b ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · simp only [p₀, Matrix.SymmFrobenius.toMatrix_ofIsSymm, X₀, diagMatrix_apply_same,
        Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero]
      exact ⟨le_max_left _ _, max_le (hv_box b) (hv_nn b)⟩
    · simp [p₀, y₀, hp_box i]
    · simp [p₀, y₀, hq_box i]
    · rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, show X₀ = diagMatrix _ from rfl,
        diagMatrix_eq_diagonal]
      refine Matrix.PosSemidef.diagonal fun s ↦ ?_
      rcases s with b | b <;> simp
  have hα_nn : 0 ≤ α := by
    by_contra hneg
    push Not at hneg
    let B : ℝ := ∑ r : Constr Ng Nd, ψ r * eqResidual P p₀ r
    let t : ℝ := max (P.opfObjective (p₀.1.ofLp ∘ Sum.inl) - v) ((u - B) / α)
    have ht1 : P.opfObjective (p₀.1.ofLp ∘ Sum.inl) - v ≤ t := le_max_left _ _
    have ht2 : (u - B) / α ≤ t := le_max_right _ _
    have hlt := hsep p₀ hp₀ t ht1
    have hmul := mul_le_mul_of_nonpos_left ht2 hneg.le
    rw [mul_div_cancel₀ _ hneg.ne] at hmul
    linarith
  rcases hα_nn.eq_or_lt with hα0 | hα_pos
  · have hsep0 : ∀ p ∈ reducedDomSet P, u < ∑ r : Constr Ng Nd, ψ r * eqResidual P p r :=
      fun p hp ↦ by
      have hlt := hsep p hp (P.opfObjective (p.1.ofLp ∘ Sum.inl) - v) le_rfl
      rw [← hα0, zero_mul, add_zero] at hlt
      exact hlt
    let M₀ : ℝ := ∑ i : Ng, -(|P.costLin i| * max |P.pMin i| |P.pMax i|)
    let K : ℝ := max ((v - M₀ + 2) / u) 0
    have hK_nn : 0 ≤ K := le_max_right _ _
    let φ : Constr Ng Nd → ℝ := fun r ↦ K * ψ r
    obtain ⟨d, yStar, XStar, hd_feas, hy_p, hy_q, hX_psd, hX_box, hd_lt⟩ :=
      exists_sdpDual_of_phi P hC hp_box hq_box hv_box hv_nn φ zero_lt_one
    let pStar : EuclideanSpace ℝ (YVar Ng) × Matrix.SymmFrobenius (XVar Ng Nd) :=
      (WithLp.toLp 2 yStar,
        Matrix.SymmFrobenius.ofIsSymm XStar (Matrix.isHermitian_iff_isSymm.mp hX_psd.isHermitian))
    have hpStar : pStar ∈ reducedDomSet P := ⟨hX_box, hy_p, hy_q, hX_psd⟩
    have hpsi_gt := hsep0 pStar hpStar
    have hK_prod : v - M₀ + 2 ≤ K * u := by
      have h1 := le_max_left ((v - M₀ + 2) / u) 0
      have h2 := mul_le_mul_of_nonneg_right h1 hfu0.le
      rwa [div_mul_cancel₀ _ hfu0.ne'] at h2
    have hsum_eq : ∑ r : Constr Ng Nd, φ r * (Matrix.symmTraceInner (P.quadMat r) XStar +
          P.linVec r ⬝ᵥ yStar - P.rhsVal r) =
        K * ∑ r : Constr Ng Nd, ψ r * eqResidual P pStar r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp [φ, eqResidual, pStar]; ring
    have hobj_ge : M₀ ≤ P.opfObjective (yStar ∘ Sum.inl) := by
      rw [OPFProblem.opfObjective_apply]
      dsimp [M₀]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hq_nn : 0 ≤ P.costQuad i * yStar (Sum.inl i) ^ 2 := mul_nonneg (hC i) (sq_nonneg _)
      have habs : |yStar (Sum.inl i)| ≤ max |P.pMin i| |P.pMax i| := by
        obtain ⟨hl, hu⟩ := hy_p i
        rw [abs_le]
        exact ⟨by linarith [neg_abs_le (P.pMin i), le_max_left |P.pMin i| |P.pMax i|],
          by linarith [le_abs_self (P.pMax i), le_max_right |P.pMin i| |P.pMax i|]⟩
      have hlin_bd : -(|P.costLin i| * max |P.pMin i| |P.pMax i|) ≤
          P.costLin i * yStar (Sum.inl i) := by
        have h1 :
            |P.costLin i * yStar (Sum.inl i)| ≤ |P.costLin i| * max |P.pMin i| |P.pMax i| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        exact (abs_le.mp h1).1
      linarith
    have hK_mul : K * u ≤ K * ∑ r : Constr Ng Nd, ψ r * eqResidual P pStar r :=
      mul_le_mul_of_nonneg_left hpsi_gt.le hK_nn
    refine ⟨d, hd_feas, by linarith⟩
  · let φ : Constr Ng Nd → ℝ := fun r ↦ ψ r / α
    let δ : ℝ := u / (2 * α)
    have hδ : 0 < δ := div_pos hfu0 (by positivity)
    obtain ⟨d, yStar, XStar, hd_feas, hy_p, hy_q, hX_psd, hX_box, hd_lt⟩ :=
      exists_sdpDual_of_phi P hC hp_box hq_box hv_box hv_nn φ hδ
    let pStar : EuclideanSpace ℝ (YVar Ng) × Matrix.SymmFrobenius (XVar Ng Nd) :=
      (WithLp.toLp 2 yStar,
        Matrix.SymmFrobenius.ofIsSymm XStar (Matrix.isHermitian_iff_isSymm.mp hX_psd.isHermitian))
    have hpStar : pStar ∈ reducedDomSet P := ⟨hX_box, hy_p, hy_q, hX_psd⟩
    have hlt := hsep pStar hpStar (P.opfObjective (yStar ∘ Sum.inl) - v) le_rfl
    have hdiv := div_lt_div_of_pos_right hlt hα_pos
    have hsum_eq : ∑ r : Constr Ng Nd, φ r * (Matrix.symmTraceInner (P.quadMat r) XStar +
          P.linVec r ⬝ᵥ yStar - P.rhsVal r) =
        (∑ r : Constr Ng Nd, ψ r * eqResidual P pStar r) / α := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp [φ, eqResidual, pStar]; ring
    have hcomb : u / α < P.opfObjective (yStar ∘ Sum.inl) - v +
        ∑ r : Constr Ng Nd, φ r * (Matrix.symmTraceInner (P.quadMat r) XStar +
          P.linVec r ⬝ᵥ yStar - P.rhsVal r) := by
      rw [hsum_eq]
      have hcancel : (∑ r : Constr Ng Nd, ψ r * eqResidual P pStar r +
            α * (P.opfObjective (yStar ∘ Sum.inl) - v)) / α =
          (∑ r : Constr Ng Nd, ψ r * eqResidual P pStar r) / α +
            (P.opfObjective (yStar ∘ Sum.inl) - v) := by
        field_simp [hα_pos.ne']
      linarith
    have h2δ : u / α - δ = δ := by dsimp [δ]; ring
    refine ⟨d, hd_feas, by linarith⟩

/-- Unconditional strong duality `v(D) = v(reducedSDP)` under `∀ i, 0 ≤ C_{i,i}`. -/
theorem OPFProblem.sdpDualOptVal_eq_reducedSDPOptVal (P : OPFProblem Ng Nd)
    (hC : ∀ i : Ng, 0 ≤ P.costQuad i) :
    P.sdpDualOptVal = P.reducedSDPOptVal := by
  have hle : P.sdpDualOptVal ≤ P.reducedSDPOptVal :=
    P.sdpDualOptVal_le_sdpOptVal.trans_eq (P.sdpOptVal_eq_reducedSDPOptVal hC)
  by_cases hp : ∀ i : Ng, P.pMin i ≤ P.pMax i
  swap
  · push Not at hp
    rw [P.sdpDualOptVal_eq_top_of_pMax_lt_pMin hC hp] at hle ⊢
    exact (top_le_iff.mp hle).symm
  by_cases hq : ∀ i : Ng, P.qMin i ≤ P.qMax i
  swap
  · push Not at hq
    rw [P.sdpDualOptVal_eq_top_of_qMax_lt_qMin hC hq] at hle ⊢
    exact (top_le_iff.mp hle).symm
  by_cases hv : ∀ b : Bus Ng Nd, P.vMin b ≤ P.vMax b
  swap
  · push Not at hv
    rw [P.sdpDualOptVal_eq_top_of_vMax_lt_vMin hC hv] at hle ⊢
    exact (top_le_iff.mp hle).symm
  by_cases hvnn : ∀ b : Bus Ng Nd, 0 ≤ P.vMax b
  swap
  · push Not at hvnn
    rw [P.sdpDualOptVal_eq_top_of_vMax_lt_zero hC hvnn] at hle ⊢
    exact (top_le_iff.mp hle).symm
  refine le_antisymm hle ?_
  by_contra! hlt
  have hbot := P.bot_lt_sdpDualOptVal_of_costQuad_nonneg hC
  obtain ⟨v, hv1, hv2⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨d, hd, hgt⟩ := strict_duality_cut P hC hp hq hv hvnn hv2
  have hle_opt := (EReal.coe_lt_coe_iff.mpr hgt).trans_le (P.le_sdpDualOptVal_of_feasible hd)
  exact (lt_asymm hv1 hle_opt).elim

/-- Unconditional strong SDP duality `v(D) = v(SDP)` under `∀ i, 0 ≤ C_{i,i}`
(`CompactRelaxationsOfOPF.tex:457`). -/
theorem OPFProblem.sdpDualOptVal_eq_sdpOptVal (P : OPFProblem Ng Nd)
    (hC : ∀ i : Ng, 0 ≤ P.costQuad i) :
    P.sdpDualOptVal = P.sdpOptVal :=
  (P.sdpDualOptVal_eq_reducedSDPOptVal hC).trans (P.sdpOptVal_eq_reducedSDPOptVal hC).symm

/-- **Theorem 1**: the supremum value of the compact quadratic convex relaxation family `(P)`
equals the rank-relaxation value `v(SDP)` whenever `∀ i, 0 ≤ C_{i,i}`
(`CompactRelaxationsOfOPF.tex:409-412`, Theorem 1). -/
theorem OPFProblem.bestRelaxOptVal_eq_sdpOptVal [Nonempty (Bus Ng Nd)] (P : OPFProblem Ng Nd)
    (hC : ∀ i : Ng, 0 ≤ P.costQuad i) :
    P.bestRelaxOptVal = P.sdpOptVal :=
  le_antisymm (P.bestRelaxOptVal_le_sdpOptVal hC)
    ((P.sdpDualOptVal_eq_sdpOptVal hC).symm.trans_le P.sdpDualOptVal_le_bestRelaxOptVal)

/-- Equivalence `v(P) = v(D)` linking `(P)` to the dual SDP `(D)` under `∀ i, 0 ≤ C_{i,i}`. -/
theorem OPFProblem.bestRelaxOptVal_eq_sdpDualOptVal [Nonempty (Bus Ng Nd)] (P : OPFProblem Ng Nd)
    (hC : ∀ i : Ng, 0 ≤ P.costQuad i) :
    P.bestRelaxOptVal = P.sdpDualOptVal :=
  (P.bestRelaxOptVal_eq_sdpOptVal hC).trans (P.sdpDualOptVal_eq_sdpOptVal hC).symm

end CompactSeparationStrongDuality

end Papers.arxiv_2105_00453
