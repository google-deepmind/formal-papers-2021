module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adrián Esteban-Pérez and Juan M. Morales, "Distributionally Robust Optimal Power Flow with
Contextual Information", arXiv:2109.07896v3 (2021), https://arxiv.org/abs/2109.07896.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Optimization.ChanceConstrained.TrimmingMinimax
public import Papers.arxiv_2109_07896.ObjectiveReformulation

/-!
# CVaR Approximation and Exact LP Reformulation of Distributionally Robust OPF Chance Constraints

Formalization of Section 3 of Adrián Esteban-Pérez and Juan M. Morales,
*Distributionally Robust Optimal Power Flow with Contextual Information* (`arXiv:2109.07896v3`),
together with its integration with the Section 2 DRCC-OPF model, the Section 4 objective LP
reformulation, and the Appendix B real-time re-dispatch model (all inside
`namespace Papers.arxiv_2109_07896.DCOPF`):

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2109_07896.DCOPF`:

- **Part 1 — Affine decomposition of OPF joint chance constraints**: `opfAffineCoeff`,
  `opfAffineConst`, `dotProduct_opfAffineCoeff_add_opfAffineConst`, `opfJointLoss`,
  `continuous_opfJointLoss`, `opfJointLoss_le_zero_iff`,
  `isOPFChanceFeasible_iff_forall_opfJointLoss_le_zero`, `nonempty_G_of_isDeterministicFeasible`.
- **Part 2 — CVaR approximation, conservativeness, and minimax exchange**: `opfWorstCaseCVaR`,
  `IsOPFCVaRFeasible`, `bddAbove_opfWorstCaseCVaR`,
  `isOPFCVaRFeasible_iff_opfWorstCaseCVaR_le_zero`,
  `isOPFChanceFeasible_of_isOPFCVaRFeasible`, `isDRCCOPFFeasible_of_isOPFCVaRFeasible`,
  `opfWorstCaseCVaR_eq_sInf_cvar`, `isOPFCVaRFeasible_iff_sInf_cvar_le_zero`.
- **Part 3 — Proposition 1 finite-LP reformulation**: `IsOPFCVaRDualFeasible`, `opfCVaRDualObj`,
  `isOPFCVaRDualFeasible_iff_trimmingsAffine`, `isOPFCVaRDualFeasible_iff_closedForm`,
  `opfWorstCaseCVaR_eq_sInf_cvar_dual`, `exists_isLeast_opfCVaRDualObj`,
  `opfWorstCaseCVaR_eq_sInf_dual`, `isOPFCVaRFeasible_iff_sInf_dual_le_zero`,
  `isOPFCVaRFeasible_iff_exists_dual_le_zero`, `isDRCCOPFFeasible_of_exists_cvarDual_le_zero`.
- **Part 4 — Integrated DRCC-OPF certificate and Appendix B zero-curtailment bridge**:
  `prob_isRealTimeFeasible_zero_curtailment_ge_of_isOPFCVaRFeasible`,
  `drccOPF_cvar_tractable_certificate`, `drccOPF_cvar_tractable_certificate_of_aligned`.
- **Part 5 — Non-degenerate three-bus Proposition 1 witnesses**:
  `isOPFCVaRDualFeasible_threeBus_witness`, `not_isOPFCVaRFeasible_threeBus_shrunk_witness`.

## Source correspondence

Corresponds to `arxiv_new.tex`:

- Section 3: `opfAffineCoeff`, `opfAffineConst`,
  `dotProduct_opfAffineCoeff_add_opfAffineConst`, `opfJointLoss`, `opfJointLoss_le_zero_iff`,
  `isOPFChanceFeasible_iff_forall_opfJointLoss_le_zero`.
- Section 3: `opfWorstCaseCVaR`, `IsOPFCVaRFeasible`,
  `isOPFChanceFeasible_of_isOPFCVaRFeasible`, `isDRCCOPFFeasible_of_isOPFCVaRFeasible`,
  `opfWorstCaseCVaR_eq_sInf_cvar`, `isOPFCVaRFeasible_iff_sInf_cvar_le_zero`.
- Section 3 (Proposition 1, `arxiv_new.tex:558-573`):
  `IsOPFCVaRDualFeasible`, `opfCVaRDualObj`, `isOPFCVaRDualFeasible_iff_trimmingsAffine`,
  `isOPFCVaRDualFeasible_iff_closedForm`, `opfWorstCaseCVaR_eq_sInf_cvar_dual`,
  `exists_isLeast_opfCVaRDualObj`, `opfWorstCaseCVaR_eq_sInf_dual`,
  `isOPFCVaRFeasible_iff_sInf_dual_le_zero`, `isOPFCVaRFeasible_iff_exists_dual_le_zero`,
  `isDRCCOPFFeasible_of_exists_cvarDual_le_zero`.
- Sections 2, 4, and Appendix B:
  `prob_isRealTimeFeasible_zero_curtailment_ge_of_isOPFCVaRFeasible`,
  `drccOPF_cvar_tractable_certificate`, `drccOPF_cvar_tractable_certificate_of_aligned`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_07896.DCOPF

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

/-! ### 1. Affine decomposition of OPF joint chance constraints -/

section AffineConstraints

/-- Affine wind-error coefficient vector `a_{1k} : W → ℝ` for OPF constraint index
`idx : Fin 2 × (G ⊕ L)` (`Sum.inl j` for downward/upward reserve limits, `Sum.inr l` for
lower/upper DC transmission line flow limits). -/
@[expose] def opfAffineCoeff {B L G W : Type*} [Fintype G] (grid : PowerGrid B L G W)
    (x : DispatchDecision G) (idx : Fin 2 × (G ⊕ L)) : W → ℝ :=
  match idx.2 with
  | Sum.inl j => fun _ ↦ if idx.1 = 0 then x.beta j else -x.beta j
  | Sum.inr l => fun m ↦
      if idx.1 = 0 then (grid.ptdfGen *ᵥ x.beta) l - grid.ptdfWind l m
      else grid.ptdfWind l m - (grid.ptdfGen *ᵥ x.beta) l

/-- Definitional unfolding of `opfAffineCoeff`. -/
theorem opfAffineCoeff_def {B L G W : Type*} [Fintype G] (grid : PowerGrid B L G W)
    (x : DispatchDecision G) (idx : Fin 2 × (G ⊕ L)) :
    opfAffineCoeff grid x idx =
      match idx.2 with
      | Sum.inl j => fun _ ↦ if idx.1 = 0 then x.beta j else -x.beta j
      | Sum.inr l => fun m ↦
          if idx.1 = 0 then (grid.ptdfGen *ᵥ x.beta) l - grid.ptdfWind l m
          else grid.ptdfWind l m - (grid.ptdfGen *ᵥ x.beta) l := rfl

/-- Coordinatewise evaluation of `opfAffineCoeff`. -/
@[simp, grind =]
theorem opfAffineCoeff_apply {B L G W : Type*} [Fintype G] (grid : PowerGrid B L G W)
    (x : DispatchDecision G) (idx : Fin 2 × (G ⊕ L)) (m : W) :
    opfAffineCoeff grid x idx m =
      match idx.2 with
      | Sum.inl j => if idx.1 = 0 then x.beta j else -x.beta j
      | Sum.inr l =>
          if idx.1 = 0 then (grid.ptdfGen *ᵥ x.beta) l - grid.ptdfWind l m
          else grid.ptdfWind l m - (grid.ptdfGen *ᵥ x.beta) l := by
  rcases idx with ⟨s, j | l⟩ <;> rfl

/-- Affine constant term `a_{2k} : ℝ` for OPF constraint index `idx : Fin 2 × (G ⊕ L)`. -/
@[expose] def opfAffineConst {B L G W : Type*} [Fintype B] [Fintype G] [Fintype W]
    (grid : PowerGrid B L G W) (f : W → ℝ) (x : DispatchDecision G)
    (idx : Fin 2 × (G ⊕ L)) : ℝ :=
  match idx.2 with
  | Sum.inl j => if idx.1 = 0 then -x.rDown j else -x.rUp j
  | Sum.inr l =>
      let baseFlow :=
        (grid.ptdfGen *ᵥ x.g) l + (grid.ptdfWind *ᵥ f) l - (grid.ptdfBus *ᵥ grid.load) l
      if idx.1 = 0 then -grid.lineCap l - baseFlow else baseFlow - grid.lineCap l

/-- Definitional unfolding of `opfAffineConst`. -/
theorem opfAffineConst_def {B L G W : Type*} [Fintype B] [Fintype G] [Fintype W]
    (grid : PowerGrid B L G W) (f : W → ℝ) (x : DispatchDecision G)
    (idx : Fin 2 × (G ⊕ L)) :
    opfAffineConst grid f x idx =
      match idx.2 with
      | Sum.inl j => if idx.1 = 0 then -x.rDown j else -x.rUp j
      | Sum.inr l =>
          let baseFlow :=
            (grid.ptdfGen *ᵥ x.g) l + (grid.ptdfWind *ᵥ f) l - (grid.ptdfBus *ᵥ grid.load) l
          if idx.1 = 0 then -grid.lineCap l - baseFlow else baseFlow - grid.lineCap l := rfl

/-- Evaluation of `opfAffineConst`. -/
@[simp, grind =]
theorem opfAffineConst_apply {B L G W : Type*} [Fintype B] [Fintype G] [Fintype W]
    (grid : PowerGrid B L G W) (f : W → ℝ) (x : DispatchDecision G)
    (idx : Fin 2 × (G ⊕ L)) :
    opfAffineConst grid f x idx =
      match idx.2 with
      | Sum.inl j => if idx.1 = 0 then -x.rDown j else -x.rUp j
      | Sum.inr l =>
          let baseFlow :=
            (grid.ptdfGen *ᵥ x.g) l + (grid.ptdfWind *ᵥ f) l - (grid.ptdfBus *ᵥ grid.load) l
          if idx.1 = 0 then -grid.lineCap l - baseFlow else baseFlow - grid.lineCap l := rfl

/-- Exact affine representation of every OPF constraint `opfConstraintAt grid f idx x p` as
`⟨a_{1k}, ω⟩ + a_{2k}`. -/
theorem dotProduct_opfAffineCoeff_add_opfAffineConst {B L G W : Type*} [Fintype B] [Fintype G]
    [Fintype W] (grid : PowerGrid B L G W) (f : PiLp 1 (fun _ : W ↦ ℝ))
    (idx : Fin 2 × (G ⊕ L)) (x : DispatchDecision G) (p : JointSpace W) :
    dotProduct (opfAffineCoeff grid x idx) (WithLp.ofLp p.snd) +
        opfAffineConst grid (WithLp.ofLp f) x idx =
      opfConstraintAt grid f idx x p := by
  let ω : W → ℝ := WithLp.ofLp p.snd
  rw [opfConstraintAt_def]
  rcases idx with ⟨s, j | l⟩
  · by_cases hs : s = 0
    · simp only [opfAffineCoeff_apply, opfAffineConst_apply, hs, ↓reduceIte,
        deployedReserve_apply, aggWindError_def, dotProduct, ← Finset.mul_sum]
      ring
    · simp only [opfAffineCoeff_apply, opfAffineConst_apply, hs, ↓reduceIte,
        deployedReserve_apply, aggWindError_def, dotProduct, neg_mul, Finset.sum_neg_distrib,
        ← Finset.mul_sum]
      ring
  · have hflow :
        (grid.ptdfGen *ᵥ actualGen x ω + grid.ptdfWind *ᵥ (WithLp.ofLp f + ω) -
            grid.ptdfBus *ᵥ grid.load) l =
          (grid.ptdfGen *ᵥ x.g) l + (grid.ptdfWind *ᵥ WithLp.ofLp f) l -
            (grid.ptdfBus *ᵥ grid.load) l +
            ∑ m : W, (grid.ptdfWind l m - (grid.ptdfGen *ᵥ x.beta) l) * ω m := by
      simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct, actualGen_apply,
        deployedReserve_apply, aggWindError_def]
      have hgen : ∑ j : G, grid.ptdfGen l j * (x.g j + -x.beta j * ∑ m : W, ω m) =
          (∑ j : G, grid.ptdfGen l j * x.g j) -
            (∑ j : G, grid.ptdfGen l j * x.beta j) * ∑ m : W, ω m := by
        simp_rw [mul_add, Finset.sum_add_distrib, show ∀ j : G, grid.ptdfGen l j *
            (-x.beta j * ∑ m : W, ω m) = -(grid.ptdfGen l j * x.beta j) * ∑ m : W, ω m by
          intro j; ring, ← Finset.sum_mul, Finset.sum_neg_distrib]
        ring
      have hwind : ∑ m : W, grid.ptdfWind l m * (WithLp.ofLp f m + ω m) =
          (∑ m : W, grid.ptdfWind l m * WithLp.ofLp f m) + ∑ m : W, grid.ptdfWind l m * ω m := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      have hsum : ∑ m : W, (grid.ptdfWind l m - ∑ j : G, grid.ptdfGen l j * x.beta j) * ω m =
          (∑ m : W, grid.ptdfWind l m * ω m) -
            (∑ j : G, grid.ptdfGen l j * x.beta j) * ∑ m : W, ω m := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hgen, hwind, hsum]
      ring
    by_cases hs : s = 0
    · simp only [opfAffineCoeff_apply, opfAffineConst_apply, hs, ↓reduceIte, dotProduct]
      rw [hflow]
      have hneg : ∑ m : W, ((grid.ptdfGen *ᵥ x.beta) l - grid.ptdfWind l m) * ω m =
          -∑ m : W, (grid.ptdfWind l m - (grid.ptdfGen *ᵥ x.beta) l) * ω m := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hneg]
      ring
    · simp only [opfAffineCoeff_apply, opfAffineConst_apply, hs, ↓reduceIte, dotProduct]
      rw [hflow]
      ring

/-- Joint OPF constraint loss `\max_{k ≤ K} (⟨a_{1k}, ω⟩ + a_{2k})` as a function of the
wind forecast error `ω : PiLp 1 (fun _ : W ↦ ℝ)`. -/
@[expose] noncomputable def opfJointLoss {B L G W : Type*} [Fintype B] [Fintype L]
    [Fintype G] [Fintype W]
    [Nonempty (G ⊕ L)] (grid : PowerGrid B L G W) (f : PiLp 1 (fun _ : W ↦ ℝ))
    (x : DispatchDecision G) (ω : PiLp 1 (fun _ : W ↦ ℝ)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin 2 × (G ⊕ L) ↦
    dotProduct (opfAffineCoeff grid x k) (WithLp.ofLp ω) +
      opfAffineConst grid (WithLp.ofLp f) x k

/-- Definitional unfolding of `opfJointLoss`. -/
theorem opfJointLoss_def {B L G W : Type*} [Fintype B] [Fintype L] [Fintype G] [Fintype W]
    [Nonempty (G ⊕ L)] (grid : PowerGrid B L G W) (f : PiLp 1 (fun _ : W ↦ ℝ))
    (x : DispatchDecision G) (ω : PiLp 1 (fun _ : W ↦ ℝ)) :
    opfJointLoss grid f x ω =
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin 2 × (G ⊕ L) ↦
        dotProduct (opfAffineCoeff grid x k) (WithLp.ofLp ω) +
          opfAffineConst grid (WithLp.ofLp f) x k := rfl

/-- Continuity of `opfJointLoss grid f x` on `PiLp 1 (fun _ : W ↦ ℝ)`. -/
@[continuity, fun_prop]
theorem continuous_opfJointLoss {B L G W : Type*} [Fintype B] [Fintype L] [Fintype G] [Fintype W]
    [Nonempty (G ⊕ L)] (grid : PowerGrid B L G W) (f : PiLp 1 (fun _ : W ↦ ℝ))
    (x : DispatchDecision G) :
    Continuous (opfJointLoss grid f x) := by
  have heq : opfJointLoss grid f x = fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
      fun k : Fin 2 × (G ⊕ L) ↦
        dotProduct (opfAffineCoeff grid x k) (WithLp.ofLp ω) +
          opfAffineConst grid (WithLp.ofLp f) x k := funext (opfJointLoss_def grid f x)
  rw [heq]
  refine Continuous.finset_sup'_apply Finset.univ_nonempty fun k _ ↦ ?_
  refine (continuous_finsetSum Finset.univ fun m _ ↦ continuous_const.mul ?_).add
    continuous_const
  exact (continuous_apply m).comp (PiLp.continuous_ofLp 1 (fun _ : W ↦ ℝ))

/-- Simultaneous satisfaction of reserve limits and DC line flow limits is equivalent to
`opfJointLoss grid f x ω ≤ 0`. -/
theorem opfJointLoss_le_zero_iff {B L G W : Type*} [Fintype B] [Fintype L] [Fintype G]
    [Fintype W] [Nonempty (G ⊕ L)] (grid : PowerGrid B L G W) (f : PiLp 1 (fun _ : W ↦ ℝ))
    (x : DispatchDecision G) (ω : PiLp 1 (fun _ : W ↦ ℝ)) :
    opfJointLoss grid f x ω ≤ 0 ↔
      ReserveWithinLimits x (WithLp.ofLp ω) ∧
        LineFlowsWithinLimits grid (WithLp.ofLp f) x (WithLp.ofLp ω) := by
  have heq : (∀ k : Fin 2 × (G ⊕ L),
      dotProduct (opfAffineCoeff grid x k) (WithLp.ofLp ω) +
        opfAffineConst grid (WithLp.ofLp f) x k ≤ 0) ↔
      ChanceConstrained.JointSatisfied (opfJointConstraintFun grid f) x
        (WithLp.toLp 1 (0, ω)) := by
    rw [ChanceConstrained.jointSatisfied_iff]
    refine ⟨fun h k ↦ ?_, fun h idx ↦ ?_⟩
    · rw [opfJointConstraintFun_def]
      dsimp only
      rw [← dotProduct_opfAffineCoeff_add_opfAffineConst grid f _ x (WithLp.toLp 1 (0, ω)),
        WithLp.toLp_snd]
      exact h _
    · have h' := h (Fintype.equivFin (Fin 2 × (G ⊕ L)) idx)
      rw [opfJointConstraintFun_equivFin,
        ← dotProduct_opfAffineCoeff_add_opfAffineConst grid f idx x (WithLp.toLp 1 (0, ω)),
        WithLp.toLp_snd] at h'
      exact h'
  rw [opfJointLoss_def, Finset.sup'_le_iff]
  simp_rw [Finset.mem_univ, true_implies]
  rw [heq, jointSatisfied_opfJointConstraintFun_iff]
  rfl

/-- Single-chance-constraint reformulation: `IsOPFChanceFeasible` is equivalent to
`1 - ε ≤ Q.real {p | opfJointLoss grid f x p.snd ≤ 0}` for all `Q` in `opfAmbiguitySet`. -/
theorem isOPFChanceFeasible_iff_forall_opfJointLoss_le_zero {B L G W : Type*} [Fintype B]
    [Fintype L] [Fintype G] [Fintype W] [Nonempty (G ⊕ L)] {N : ℕ} (grid : PowerGrid B L G W)
    (x : DispatchDecision G) (zStar f : PiLp 1 (fun _ : W ↦ ℝ))
    (ξ : Fin N → JointSpace W) (α ρ ε : ℝ) :
    IsOPFChanceFeasible grid x zStar f ξ α ρ ε ↔
      ∀ Q ∈ opfAmbiguitySet grid zStar f ξ α ρ,
        1 - ε ≤ Q.real {p : JointSpace W | opfJointLoss grid f x p.snd ≤ 0} := by
  rw [isOPFChanceFeasible_iff_forall_prob_ge]
  refine forall₂_congr fun Q _ ↦ ?_
  have heq : {p : JointSpace W | opfJointLoss grid f x p.snd ≤ 0} =
      {p : JointSpace W | ReserveWithinLimits x (WithLp.ofLp p.snd) ∧
        LineFlowsWithinLimits grid (WithLp.ofLp f) x (WithLp.ofLp p.snd)} := by
    ext p; exact opfJointLoss_le_zero_iff grid f x p.snd
  rw [heq]

/-- Any deterministically feasible dispatch decision forces `Nonempty G`, since the participation
factors must sum to `1`. -/
theorem nonempty_G_of_isDeterministicFeasible {B L G W : Type*} [Fintype B] [Fintype G]
    [Fintype W] {grid : PowerGrid B L G W} {f : W → ℝ} {x : DispatchDecision G}
    (hx : IsDeterministicFeasible grid f x) : Nonempty G := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hsum := hx.sum_beta_eq_one
  simp at hsum

end AffineConstraints

/-! ### 2. CVaR approximation, conservativeness, and minimax exchange -/

section CVaRApproximation

private lemma contextEvent_eq_boxSupport {W : Type*} (zStar f : PiLp 1 (fun _ : W ↦ ℝ))
    (windCap : W → ℝ) :
    contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) windCap =
      {p : JointSpace W | p.fst = zStar ∧
        WithLp.ofLp p.snd ∈ Set.pi Set.univ fun m ↦
          Set.Icc (-WithLp.ofLp f m) (windCap m - WithLp.ofLp f m)} := by
  ext p
  simp only [mem_contextEvent_iff, mem_condWindSupport_iff, Set.mem_ofPred_eq,
    Set.mem_univ_pi, Set.mem_Icc, WithLp.toLp_ofLp]

private lemma integrable_opfJointLoss_of_mem_opfAmbiguitySet {B L G W : Type*} [Fintype B]
    [Fintype L] [Fintype G] [Fintype W] [Nonempty (G ⊕ L)] {N : ℕ} {grid : PowerGrid B L G W}
    {x : DispatchDecision G} {zStar f : PiLp 1 (fun _ : W ↦ ℝ)} {ξ : Fin N → JointSpace W}
    {α ρ : ℝ} {Q : Measure (JointSpace W)} (hQ : Q ∈ opfAmbiguitySet grid zStar f ξ α ρ) :
    Integrable (fun p : JointSpace W ↦ opfJointLoss grid f x p.snd) Q := by
  have hQ_prob : IsProbabilityMeasure Q := hQ.2.1
  let S := contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hcompl : Q Sᶜ = 1 := by rw [hne, Set.compl_empty]; exact hQ_prob.measure_univ
    exact zero_ne_one (hQ.2.2.1.symm.trans hcompl)
  have hcont : Continuous (fun p : JointSpace W ↦ opfJointLoss grid f x p.snd) :=
    (continuous_opfJointLoss grid f x).comp
      (WithLp.continuous_snd 1 (PiLp 1 (fun _ : W ↦ ℝ)) (PiLp 1 (fun _ : W ↦ ℝ)))
  obtain ⟨pM, _, hpM⟩ :=
    (isCompact_contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap).exists_isMaxOn
      hSne (continuous_abs.comp hcont).continuousOn
  refine Integrable.of_bound hcont.measurable.aestronglyMeasurable |opfJointLoss grid f x pM.snd| ?_
  filter_upwards [mem_ae_iff.mpr hQ.2.2.1] with p hp
  simpa [Real.norm_eq_abs] using hpM hp

/-- Worst-case Conditional Value-at-Risk at level `1 - ε` of the joint OPF loss over
`opfAmbiguitySet`. -/
@[expose] noncomputable def opfWorstCaseCVaR {B L G W : Type*} [Fintype B] [Fintype L]
    [Fintype G] [Fintype W] [Nonempty (G ⊕ L)] {N : ℕ} (grid : PowerGrid B L G W)
    (x : DispatchDecision G) (zStar f : PiLp 1 (fun _ : W ↦ ℝ))
    (ξ : Fin N → JointSpace W) (α ρ ε : ℝ) : ℝ :=
  sSup ((fun Q ↦ ProbabilityTheory.rvExpectedShortfall Q (1 - ε)
    (fun p ↦ opfJointLoss grid f x p.snd)) '' opfAmbiguitySet grid zStar f ξ α ρ)

/-- Definitional unfolding of `opfWorstCaseCVaR`. -/
theorem opfWorstCaseCVaR_def {B L G W : Type*} [Fintype B] [Fintype L] [Fintype G] [Fintype W]
    [Nonempty (G ⊕ L)] {N : ℕ} (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α ρ ε : ℝ) :
    opfWorstCaseCVaR grid x zStar f ξ α ρ ε =
      sSup ((fun Q ↦ ProbabilityTheory.rvExpectedShortfall Q (1 - ε)
        (fun p ↦ opfJointLoss grid f x p.snd)) '' opfAmbiguitySet grid zStar f ξ α ρ) := rfl

/-- CVaR-based distributionally robust joint chance-constraint feasibility: every `Q` in
`opfAmbiguitySet` has `(1 - ε)`-Expected Shortfall at most `0`. -/
@[expose] def IsOPFCVaRFeasible {B L G W : Type*} [Fintype B] [Fintype L] [Fintype G] [Fintype W]
    [Nonempty (G ⊕ L)] {N : ℕ} (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α ρ ε : ℝ) : Prop :=
  ∀ Q ∈ opfAmbiguitySet grid zStar f ξ α ρ,
    ProbabilityTheory.rvExpectedShortfall Q (1 - ε) (fun p ↦ opfJointLoss grid f x p.snd) ≤ 0

/-- Definitional unfolding of `IsOPFCVaRFeasible`. -/
theorem isOPFCVaRFeasible_def {B L G W : Type*} [Fintype B] [Fintype L] [Fintype G] [Fintype W]
    [Nonempty (G ⊕ L)] {N : ℕ} (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α ρ ε : ℝ) :
    IsOPFCVaRFeasible grid x zStar f ξ α ρ ε =
      (∀ Q ∈ opfAmbiguitySet grid zStar f ξ α ρ,
        ProbabilityTheory.rvExpectedShortfall Q (1 - ε)
          (fun p ↦ opfJointLoss grid f x p.snd) ≤ 0) := rfl

/-- Characterization of `IsOPFCVaRFeasible`. -/
@[grind =]
theorem isOPFCVaRFeasible_iff {B L G W : Type*} [Fintype B] [Fintype L] [Fintype G] [Fintype W]
    [Nonempty (G ⊕ L)] {N : ℕ} {grid : PowerGrid B L G W} {x : DispatchDecision G}
    {zStar f : PiLp 1 (fun _ : W ↦ ℝ)} {ξ : Fin N → JointSpace W} {α ρ ε : ℝ} :
    IsOPFCVaRFeasible grid x zStar f ξ α ρ ε ↔
      ∀ Q ∈ opfAmbiguitySet grid zStar f ξ α ρ,
        ProbabilityTheory.rvExpectedShortfall Q (1 - ε)
          (fun p ↦ opfJointLoss grid f x p.snd) ≤ 0 := Iff.rfl

/-- Boundedness from above of the Expected Shortfall image set defining
`opfWorstCaseCVaR` for `0 < ε < 1`. -/
theorem bddAbove_opfWorstCaseCVaR {B L G W : Type*} [Fintype B] [Fintype L] [Fintype G]
    [Fintype W] [Nonempty (G ⊕ L)] {N : ℕ} (grid : PowerGrid B L G W)
    (x : DispatchDecision G) (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W)
    (α ρ : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    BddAbove ((fun Q ↦ ProbabilityTheory.rvExpectedShortfall Q (1 - ε)
      (fun p ↦ opfJointLoss grid f x p.snd)) '' opfAmbiguitySet grid zStar f ξ α ρ) := by
  by_cases hne : (opfAmbiguitySet grid zStar f ξ α ρ).Nonempty
  · obtain ⟨Q₀, hQ₀⟩ := hne
    let S := contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap
    have hSne : S.Nonempty := by
      have hQ₀_prob : IsProbabilityMeasure Q₀ := hQ₀.2.1
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have hcompl : Q₀ Sᶜ = 1 := by rw [h, Set.compl_empty]; exact hQ₀_prob.measure_univ
      exact zero_ne_one (hQ₀.2.2.1.symm.trans hcompl)
    have hcont : Continuous (fun p : JointSpace W ↦ opfJointLoss grid f x p.snd) :=
      (continuous_opfJointLoss grid f x).comp
        (WithLp.continuous_snd 1 (PiLp 1 (fun _ : W ↦ ℝ)) (PiLp 1 (fun _ : W ↦ ℝ)))
    obtain ⟨pM, _, hpM⟩ :=
      (isCompact_contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap).exists_isMaxOn
        hSne hcont.continuousOn
    let M : ℝ := opfJointLoss grid f x pM.snd
    refine ⟨M, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    have hQ_prob : IsProbabilityMeasure Q := hQ.2.1
    let X : JointSpace W → ℝ := fun p ↦ opfJointLoss grid f x p.snd
    have hXm : Measurable X := hcont.measurable
    let _ : IsProbabilityMeasure (Q.map X) :=
      (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).mpr hQ_prob
    have hP : Integrable id (Q.map X) :=
      (integrable_map_measure aestronglyMeasurable_id hXm.aemeasurable).mpr
        (integrable_opfJointLoss_of_mem_opfAmbiguitySet hQ)
    have hle := ProbabilityTheory.expectedShortfall_le_rockafellarUryasevObj hP
      ⟨sub_pos.mpr hε1, sub_lt_self 1 hε0⟩ M
    have hint_eq : ∫ y, max (y - M) 0 ∂(Q.map X) = ∫ p, max (X p - M) 0 ∂Q :=
      integral_map hXm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))
    have hzero : ∫ p, max (X p - M) 0 ∂Q = 0 := by
      have hae : (fun p ↦ max (X p - M) 0) =ᵐ[Q] 0 := by
        filter_upwards [mem_ae_iff.mpr hQ.2.2.1] with p hp
        exact max_eq_right (sub_nonpos.mpr (hpM hp))
      simp [integral_congr_ae hae]
    dsimp only
    rw [ProbabilityTheory.rvExpectedShortfall_apply]
    rw [ProbabilityTheory.rockafellarUryasevObj_apply, hint_eq, hzero, mul_zero, add_zero] at hle
    exact hle
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Equivalence between `IsOPFCVaRFeasible` and `opfWorstCaseCVaR ≤ 0` when the
ambiguity set is nonempty (`0 < N`, `0 < α ≤ 1`, `0 < ε < 1`, physical grid, and
`opfMinTransportBudget ≤ ρ`). -/
theorem isOPFCVaRFeasible_iff_opfWorstCaseCVaR_le_zero {B L G W : Type*} [Fintype B] [Fintype L]
    [Fintype G] [Fintype W] [Nonempty (G ⊕ L)] {N : ℕ} (hN : 0 < N) {α ρ ε : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1) {grid : PowerGrid B L G W}
    (hgrid : IsPhysicalGrid grid) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W)
    (hbudget : opfMinTransportBudget grid zStar f ξ α ≤ ρ) :
    IsOPFCVaRFeasible grid x zStar f ξ α ρ ε ↔
      opfWorstCaseCVaR grid x zStar f ξ α ρ ε ≤ 0 := by
  have hball : (opfAmbiguitySet grid zStar f ξ α ρ).Nonempty :=
    (opfAmbiguitySet_nonempty_iff hN hα0 hα1 hgrid zStar f ξ ρ).mpr hbudget
  rw [isOPFCVaRFeasible_iff, opfWorstCaseCVaR_def,
    csSup_le_iff (bddAbove_opfWorstCaseCVaR grid x zStar f ξ α ρ hε0 hε1) (hball.image _)]
  exact ⟨fun h _ ⟨Q, hQ, hEq⟩ ↦ hEq ▸ h Q hQ, fun h Q hQ ↦ h _ ⟨Q, hQ, rfl⟩⟩

/-- **Conservativeness of CVaR approximation**: worst-case CVaR feasibility of the joint affine
loss implies distributionally robust joint chance-constraint feasibility. -/
theorem isOPFChanceFeasible_of_isOPFCVaRFeasible {B L G W : Type*} [Fintype B] [Fintype L]
    [Fintype G] [Fintype W] [Nonempty (G ⊕ L)] {N : ℕ} {grid : PowerGrid B L G W}
    {x : DispatchDecision G} {zStar f : PiLp 1 (fun _ : W ↦ ℝ)} {ξ : Fin N → JointSpace W}
    {α ρ ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (h : IsOPFCVaRFeasible grid x zStar f ξ α ρ ε) :
    IsOPFChanceFeasible grid x zStar f ξ α ρ ε := by
  let _ : PolishSpace (PiLp 1 (fun _ : W ↦ ℝ)) :=
    (PiLp.homeomorph 1 (fun _ : W ↦ ℝ)).isClosedEmbedding.polishSpace
  rw [isOPFChanceFeasible_iff_forall_opfJointLoss_le_zero]
  rw [isOPFCVaRFeasible_iff] at h
  simp only [opfAmbiguitySet_def] at h ⊢
  exact ChanceConstrained.forall_measureReal_le_of_sSup_rvExpectedShortfall_le_zero
    (isCompact_contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap) ξ
    (continuous_opfJointLoss grid f x) hε0 hε1 h

/-- Full DRCC-OPF feasibility from deterministic feasibility and CVaR feasibility. -/
theorem isDRCCOPFFeasible_of_isOPFCVaRFeasible {B L G W : Type*} [Fintype B] [Fintype L]
    [Fintype G] [Fintype W] [Nonempty (G ⊕ L)] {N : ℕ} {grid : PowerGrid B L G W}
    {x : DispatchDecision G} {zStar f : PiLp 1 (fun _ : W ↦ ℝ)} {ξ : Fin N → JointSpace W}
    {α ρ ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hx : IsDeterministicFeasible grid (WithLp.ofLp f) x)
    (hcvar : IsOPFCVaRFeasible grid x zStar f ξ α ρ ε) :
    IsDRCCOPFFeasible grid x zStar f ξ α ρ ε :=
  ⟨hx, isOPFChanceFeasible_of_isOPFCVaRFeasible hε0 hε1 hcvar⟩

/-- **CVaR minimax exchange**: worst-case Expected Shortfall over `opfAmbiguitySet` equals
the infimum over `τ` of `τ + ε⁻¹ * sSup_Q E_Q[(φ - τ)_+]`. -/
theorem opfWorstCaseCVaR_eq_sInf_cvar {B L G W : Type*} [Fintype B] [Fintype L] [Fintype G]
    [Fintype W] [Nonempty (G ⊕ L)] {N : ℕ} (hN : 0 < N) {α ρ ε : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1) {grid : PowerGrid B L G W}
    (hgrid : IsPhysicalGrid grid) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W)
    (hbudget : opfMinTransportBudget grid zStar f ξ α ≤ ρ) :
    opfWorstCaseCVaR grid x zStar f ξ α ρ ε =
      sInf (Set.range fun τ : ℝ ↦
        τ + ε⁻¹ * sSup ((fun Q ↦ ∫ p, max (opfJointLoss grid f x p.snd - τ) 0 ∂Q) ''
          opfAmbiguitySet grid zStar f ξ α ρ)) := by
  let _ : PolishSpace (PiLp 1 (fun _ : W ↦ ℝ)) :=
    (PiLp.homeomorph 1 (fun _ : W ↦ ℝ)).isClosedEmbedding.polishSpace
  have hball : (opfAmbiguitySet grid zStar f ξ α ρ).Nonempty :=
    (opfAmbiguitySet_nonempty_iff hN hα0 hα1 hgrid zStar f ξ ρ).mpr hbudget
  rw [opfWorstCaseCVaR_def]
  simp only [opfAmbiguitySet_def] at hball ⊢
  exact ChanceConstrained.sSup_rvExpectedShortfall_eq_sInf_cvar
    (isCompact_contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap)
    (nonempty_contextEvent (WithLp.ofLp zStar) hgrid.windCap_nonneg) ξ
    (continuous_opfJointLoss grid f x) hε0 hε1 hball

/-- Equivalence between `IsOPFCVaRFeasible` and the minimax CVaR threshold `≤ 0`. -/
theorem isOPFCVaRFeasible_iff_sInf_cvar_le_zero {B L G W : Type*} [Fintype B] [Fintype L]
    [Fintype G] [Fintype W] [Nonempty (G ⊕ L)] {N : ℕ} (hN : 0 < N) {α ρ ε : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1) {grid : PowerGrid B L G W}
    (hgrid : IsPhysicalGrid grid) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W)
    (hbudget : opfMinTransportBudget grid zStar f ξ α ≤ ρ) :
    IsOPFCVaRFeasible grid x zStar f ξ α ρ ε ↔
      sInf (Set.range fun τ : ℝ ↦
        τ + ε⁻¹ * sSup ((fun Q ↦ ∫ p, max (opfJointLoss grid f x p.snd - τ) 0 ∂Q) ''
          opfAmbiguitySet grid zStar f ξ α ρ)) ≤ 0 := by
  rw [isOPFCVaRFeasible_iff_opfWorstCaseCVaR_le_zero hN hα0 hα1 hε0 hε1 hgrid x zStar f ξ hbudget,
    opfWorstCaseCVaR_eq_sInf_cvar hN hα0 hα1 hε0 hε1 hgrid x zStar f ξ hbudget]

end CVaRApproximation

/-! ### 3. Proposition 1 finite-LP reformulation -/

section Proposition1

/-- Dual feasibility predicate for the finite-LP CVaR reformulation, indexing the `K + 1`
excess-loss pieces via `Option (Fin 2 × (G ⊕ L))`. -/
@[expose] def IsOPFCVaRDualFeasible {B L G W : Type*} [Fintype B] [Fintype G] [Fintype W] {N : ℕ}
    (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W)
    (τ lam2 θ2 : ℝ) (mu : Fin N → ℝ)
    (gamma v : Fin N → Option (Fin 2 × (G ⊕ L)) → W → ℝ) : Prop :=
  0 ≤ lam2 ∧ (∀ i, 0 ≤ mu i) ∧
    (∀ i k, Option.elim k 0 (fun idx ↦ opfAffineConst grid (WithLp.ofLp f) x idx - τ) +
        ChanceConstrained.setSupportFun
          (WithLp.ofLp '' condWindSupport (WithLp.ofLp f) grid.windCap) (v i k) -
        dotProduct (gamma i k) (WithLp.ofLp (ξ i).snd) ≤
      mu i + θ2 + lam2 * ‖zStar - (ξ i).fst‖) ∧
    (∀ i k, gamma i k - v i k = -Option.elim k 0 (opfAffineCoeff grid x)) ∧
    (∀ i k, ‖WithLp.toLp ⊤ (gamma i k)‖ ≤ lam2)

/-- Definitional unfolding of `IsOPFCVaRDualFeasible`. -/
theorem isOPFCVaRDualFeasible_def {B L G W : Type*} [Fintype B] [Fintype G] [Fintype W]
    {N : ℕ} (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W)
    (τ lam2 θ2 : ℝ) (mu : Fin N → ℝ)
    (gamma v : Fin N → Option (Fin 2 × (G ⊕ L)) → W → ℝ) :
    IsOPFCVaRDualFeasible grid x zStar f ξ τ lam2 θ2 mu gamma v =
      (0 ≤ lam2 ∧ (∀ i, 0 ≤ mu i) ∧
        (∀ i k, Option.elim k 0 (fun idx ↦ opfAffineConst grid (WithLp.ofLp f) x idx - τ) +
            ChanceConstrained.setSupportFun
              (WithLp.ofLp '' condWindSupport (WithLp.ofLp f) grid.windCap) (v i k) -
            dotProduct (gamma i k) (WithLp.ofLp (ξ i).snd) ≤
          mu i + θ2 + lam2 * ‖zStar - (ξ i).fst‖) ∧
        (∀ i k, gamma i k - v i k = -Option.elim k 0 (opfAffineCoeff grid x)) ∧
        (∀ i k, ‖WithLp.toLp ⊤ (gamma i k)‖ ≤ lam2)) := rfl

/-- Characterization of `IsOPFCVaRDualFeasible`. -/
@[grind =]
theorem isOPFCVaRDualFeasible_iff {B L G W : Type*} [Fintype B] [Fintype G] [Fintype W]
    {N : ℕ} {grid : PowerGrid B L G W} {x : DispatchDecision G}
    {zStar f : PiLp 1 (fun _ : W ↦ ℝ)} {ξ : Fin N → JointSpace W}
    {τ lam2 θ2 : ℝ} {mu : Fin N → ℝ}
    {gamma v : Fin N → Option (Fin 2 × (G ⊕ L)) → W → ℝ} :
    IsOPFCVaRDualFeasible grid x zStar f ξ τ lam2 θ2 mu gamma v ↔
      0 ≤ lam2 ∧ (∀ i, 0 ≤ mu i) ∧
        (∀ i k, Option.elim k 0 (fun idx ↦ opfAffineConst grid (WithLp.ofLp f) x idx - τ) +
            ChanceConstrained.setSupportFun
              (WithLp.ofLp '' condWindSupport (WithLp.ofLp f) grid.windCap) (v i k) -
            dotProduct (gamma i k) (WithLp.ofLp (ξ i).snd) ≤
          mu i + θ2 + lam2 * ‖zStar - (ξ i).fst‖) ∧
        (∀ i k, gamma i k - v i k = -Option.elim k 0 (opfAffineCoeff grid x)) ∧
        (∀ i k, ‖WithLp.toLp ⊤ (gamma i k)‖ ≤ lam2) := Iff.rfl

section Projections
variable {B L G W : Type*} [Fintype B] [Fintype G] [Fintype W] {N : ℕ}
  {grid : PowerGrid B L G W} {x : DispatchDecision G} {zStar f : PiLp 1 (fun _ : W ↦ ℝ)}
  {ξ : Fin N → JointSpace W} {τ lam2 θ2 : ℝ} {mu : Fin N → ℝ}
  {gamma v : Fin N → Option (Fin 2 × (G ⊕ L)) → W → ℝ}

/-- Dual Wasserstein multiplier `λ₂` is nonnegative. -/
theorem IsOPFCVaRDualFeasible.lam2_nonneg
    (h : IsOPFCVaRDualFeasible grid x zStar f ξ τ lam2 θ2 mu gamma v) : 0 ≤ lam2 := h.1

/-- Dual trimming multipliers `μᵢ` are nonnegative. -/
theorem IsOPFCVaRDualFeasible.mu_nonneg
    (h : IsOPFCVaRDualFeasible grid x zStar f ξ τ lam2 θ2 mu gamma v) (i : Fin N) : 0 ≤ mu i :=
  h.2.1 i

/-- Dual epigraph inequality for sample `i` and piece `k`. -/
theorem IsOPFCVaRDualFeasible.epigraph_le
    (h : IsOPFCVaRDualFeasible grid x zStar f ξ τ lam2 θ2 mu gamma v) (i : Fin N)
    (k : Option (Fin 2 × (G ⊕ L))) :
    Option.elim k 0 (fun idx ↦ opfAffineConst grid (WithLp.ofLp f) x idx - τ) +
        ChanceConstrained.setSupportFun
          (WithLp.ofLp '' condWindSupport (WithLp.ofLp f) grid.windCap) (v i k) -
        dotProduct (gamma i k) (WithLp.ofLp (ξ i).snd) ≤
      mu i + θ2 + lam2 * ‖zStar - (ξ i).fst‖ := h.2.2.1 i k

/-- Dual gradient balance `γ_{ik} - v_{ik} = -a_{1k}`. -/
theorem IsOPFCVaRDualFeasible.sub_eq
    (h : IsOPFCVaRDualFeasible grid x zStar f ξ τ lam2 θ2 mu gamma v) (i : Fin N)
    (k : Option (Fin 2 × (G ⊕ L))) :
    gamma i k - v i k = -Option.elim k 0 (opfAffineCoeff grid x) := h.2.2.2.1 i k

/-- Dual `ℓ∞` norm constraint `‖γ_{ik}‖_∞ ≤ λ₂`. -/
theorem IsOPFCVaRDualFeasible.norm_le
    (h : IsOPFCVaRDualFeasible grid x zStar f ξ τ lam2 θ2 mu gamma v) (i : Fin N)
    (k : Option (Fin 2 × (G ⊕ L))) :
    ‖WithLp.toLp ⊤ (gamma i k)‖ ≤ lam2 := h.2.2.2.2 i k

end Projections

/-- Objective value `τ + ε⁻¹ * (λ₂ ρ + θ₂ + (N α)⁻¹ ∑ᵢ μᵢ)` of the finite-LP CVaR dual. -/
@[expose] noncomputable def opfCVaRDualObj (N : ℕ) (α ρ ε τ lam2 θ2 : ℝ) (mu : Fin N → ℝ) : ℝ :=
  τ + ε⁻¹ * (lam2 * ρ + θ2 + ((N : ℝ) * α)⁻¹ * ∑ i, mu i)

/-- Definitional unfolding of `opfCVaRDualObj`. -/
theorem opfCVaRDualObj_def (N : ℕ) (α ρ ε τ lam2 θ2 : ℝ) (mu : Fin N → ℝ) :
    opfCVaRDualObj N α ρ ε τ lam2 θ2 mu =
      τ + ε⁻¹ * (lam2 * ρ + θ2 + ((N : ℝ) * α)⁻¹ * ∑ i, mu i) := rfl

/-- Evaluation of `opfCVaRDualObj`. -/
@[simp, grind =]
theorem opfCVaRDualObj_apply (N : ℕ) (α ρ ε τ lam2 θ2 : ℝ) (mu : Fin N → ℝ) :
    opfCVaRDualObj N α ρ ε τ lam2 θ2 mu =
      τ + ε⁻¹ * (lam2 * ρ + θ2 + ((N : ℝ) * α)⁻¹ * ∑ i, mu i) := rfl

/-- Decomposition of `opfCVaRDualObj` via `ChanceConstrained.trimmingsAffineDualObj`. -/
theorem opfCVaRDualObj_eq_trimmingsAffine (N : ℕ) (α ρ ε τ lam2 θ2 : ℝ) (mu : Fin N → ℝ) :
    opfCVaRDualObj N α ρ ε τ lam2 θ2 mu =
      τ + ε⁻¹ * ChanceConstrained.trimmingsAffineDualObj N α ρ lam2 θ2 mu := by
  rw [opfCVaRDualObj_def, ChanceConstrained.trimmingsAffineDualObj_def]

private lemma image_ofLp_condWindSupport_eq {W : Type*} (f windCap : W → ℝ) :
    WithLp.ofLp '' condWindSupport f windCap =
      Set.pi Set.univ fun m ↦ Set.Icc (-f m) (windCap m - f m) := by
  ext b
  simp only [Set.mem_image, mem_condWindSupport_iff, Set.mem_univ_pi, Set.mem_Icc]
  exact ⟨fun ⟨ω, hω, hEq⟩ ↦ hEq ▸ hω,
    fun hb ↦ ⟨WithLp.toLp 1 b, fun m ↦ hb m, rfl⟩⟩

/-- Exact equivalence between `IsOPFCVaRDualFeasible` and
`ChanceConstrained.IsTrimmingsAffineDualFeasible` instantiated with the OPF affine constraint
coefficients. -/
theorem isOPFCVaRDualFeasible_iff_trimmingsAffine {B L G W : Type*} [Fintype B] [Fintype G]
    [Fintype W] {N : ℕ} (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W)
    (τ lam2 θ2 : ℝ) (mu : Fin N → ℝ)
    (gamma v : Fin N → Option (Fin 2 × (G ⊕ L)) → W → ℝ) :
    IsOPFCVaRDualFeasible grid x zStar f ξ τ lam2 θ2 mu gamma v ↔
      ChanceConstrained.IsTrimmingsAffineDualFeasible zStar ξ (-WithLp.ofLp f)
        (fun m ↦ grid.windCap m - WithLp.ofLp f m) (Option.elim · 0 (opfAffineCoeff grid x))
        (Option.elim · 0 fun idx ↦ opfAffineConst grid (WithLp.ofLp f) x idx - τ)
        lam2 θ2 mu gamma v := by
  rw [isOPFCVaRDualFeasible_iff (grid := grid) (x := x),
    ChanceConstrained.isTrimmingsAffineDualFeasible_iff, image_ofLp_condWindSupport_eq]
  simp_rw [dist_eq_norm, Pi.neg_apply]

/-- Closed-form LP expansion of `IsOPFCVaRDualFeasible` on a physical grid, evaluating
the conditional wind-support function `S_{\widetilde{Ξ}_ω}(v_{ik})` via
`ChanceConstrained.setSupportFun_box_eq_posPart` and the dual `ℓ∞` norm constraint via
coordinatewise inequalities over `W`. -/
theorem isOPFCVaRDualFeasible_iff_closedForm {B L G W : Type*} [Fintype B] [Fintype G]
    [Fintype W] {N : ℕ} {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid)
    (x : DispatchDecision G) (zStar f : PiLp 1 (fun _ : W ↦ ℝ))
    (ξ : Fin N → JointSpace W) (τ lam2 θ2 : ℝ) (mu : Fin N → ℝ)
    (gamma v : Fin N → Option (Fin 2 × (G ⊕ L)) → W → ℝ) :
    IsOPFCVaRDualFeasible grid x zStar f ξ τ lam2 θ2 mu gamma v ↔
      0 ≤ lam2 ∧ (∀ i, 0 ≤ mu i) ∧
        (∀ i k, Option.elim k 0 (fun idx ↦ opfAffineConst grid (WithLp.ofLp f) x idx - τ) +
            ∑ m : W, ((grid.windCap m - WithLp.ofLp f m) * max (v i k m) 0 +
              WithLp.ofLp f m * max (-v i k m) 0) -
            dotProduct (gamma i k) (WithLp.ofLp (ξ i).snd) ≤
          mu i + θ2 + lam2 * ‖zStar - (ξ i).fst‖) ∧
        (∀ i k m, gamma i k m - v i k m = -Option.elim k 0 (opfAffineCoeff grid x) m) ∧
        (∀ i k m, -lam2 ≤ gamma i k m ∧ gamma i k m ≤ lam2) := by
  have hlu : ∀ m : W, -WithLp.ofLp f m ≤ grid.windCap m - WithLp.ofLp f m := fun m ↦ by
    linarith [hgrid.windCap_nonneg m]
  have hsupp : ∀ i k,
      ChanceConstrained.setSupportFun
        (WithLp.ofLp '' condWindSupport (WithLp.ofLp f) grid.windCap) (v i k) =
        ∑ m : W, ((grid.windCap m - WithLp.ofLp f m) * max (v i k m) 0 +
          WithLp.ofLp f m * max (-v i k m) 0) := fun i k ↦ by
    rw [image_ofLp_condWindSupport_eq, ChanceConstrained.setSupportFun_box_eq_posPart hlu]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [isOPFCVaRDualFeasible_iff]
  simp_rw [hsupp]
  refine and_congr_right fun hlam ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine and_congr ?_ ?_
  · exact ⟨fun h i k m ↦ congrFun (h i k) m, fun h i k ↦ funext (h i k)⟩
  · constructor
    · intro h i k m
      have hnorm := h i k
      rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg hlam] at hnorm
      simpa [Real.norm_eq_abs, abs_le] using hnorm m
    · intro h i k
      rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg hlam]
      intro m
      simpa [Real.norm_eq_abs, abs_le] using h i k m

private lemma cvarTauDualSet_eq {B L G W : Type*} [Fintype B] [Fintype G] [Fintype W] {N : ℕ}
    (grid : PowerGrid B L G W) (x : DispatchDecision G) (zStar f : PiLp 1 (fun _ : W ↦ ℝ))
    (ξ : Fin N → JointSpace W) (α ρ τ : ℝ) :
    {val : ℝ | ∃ (lam2 θ2 : ℝ) (mu : Fin N → ℝ)
      (gamma v : Fin N → Option (Fin 2 × (G ⊕ L)) → W → ℝ),
        IsOPFCVaRDualFeasible grid x zStar f ξ τ lam2 θ2 mu gamma v ∧
        val = ChanceConstrained.trimmingsAffineDualObj N α ρ lam2 θ2 mu} =
      {val : ℝ | ∃ lam θ μ γ v,
        ChanceConstrained.IsTrimmingsAffineDualFeasible zStar ξ (-WithLp.ofLp f)
          (fun m ↦ grid.windCap m - WithLp.ofLp f m) (Option.elim · 0 (opfAffineCoeff grid x))
          (Option.elim · 0 fun idx ↦ opfAffineConst grid (WithLp.ofLp f) x idx - τ)
          lam θ μ γ v ∧
        val = ChanceConstrained.trimmingsAffineDualObj N α ρ lam θ μ} := by
  ext val
  simp only [Set.mem_ofPred_eq, isOPFCVaRDualFeasible_iff_trimmingsAffine]

/-- Two-stage minimax + finite-LP dual representation of `opfWorstCaseCVaR`. -/
theorem opfWorstCaseCVaR_eq_sInf_cvar_dual {B L G W : Type*} [Fintype B] [Fintype L] [Fintype G]
    [Fintype W] [Nonempty (G ⊕ L)] {N : ℕ} (hN : 0 < N) {α ρ ε : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1) {grid : PowerGrid B L G W}
    (hgrid : IsPhysicalGrid grid) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W)
    (hbudget : opfMinTransportBudget grid zStar f ξ α ≤ ρ) :
    opfWorstCaseCVaR grid x zStar f ξ α ρ ε =
      sInf (Set.range fun τ : ℝ ↦ τ + ε⁻¹ * sInf {val : ℝ | ∃ (lam2 θ2 : ℝ) (mu : Fin N → ℝ)
        (gamma v : Fin N → Option (Fin 2 × (G ⊕ L)) → W → ℝ),
          IsOPFCVaRDualFeasible grid x zStar f ξ τ lam2 θ2 mu gamma v ∧
          val = ChanceConstrained.trimmingsAffineDualObj N α ρ lam2 θ2 mu}) := by
  let _ : PolishSpace (PiLp 1 (fun _ : W ↦ ℝ)) :=
    (PiLp.homeomorph 1 (fun _ : W ↦ ℝ)).isClosedEmbedding.polishSpace
  have hlu : ∀ m : W, (-WithLp.ofLp f) m ≤ grid.windCap m - WithLp.ofLp f m := fun m ↦ by
    rw [Pi.neg_apply]; linarith [hgrid.windCap_nonneg m]
  have hbudget' : ChanceConstrained.minTransportBudget α ξ
      {p : JointSpace W | p.fst = zStar ∧ WithLp.ofLp p.snd ∈ Set.pi Set.univ fun m ↦
        Set.Icc ((-WithLp.ofLp f) m) (grid.windCap m - WithLp.ofLp f m)} ≤ ρ := by
    rw [opfMinTransportBudget_def, contextEvent_eq_boxSupport] at hbudget
    simpa only [Pi.neg_apply] using hbudget
  have heq := ChanceConstrained.sSup_rvExpectedShortfall_max_affine_eq_sInf_dual hN hα0 hα1 hε0 hε1
    zStar ξ hlu (opfAffineCoeff grid x) (opfAffineConst grid (WithLp.ofLp f) x) hbudget'
  rw [opfWorstCaseCVaR_def, opfAmbiguitySet_def, contextEvent_eq_boxSupport]
  have hloss : (fun Q ↦ ProbabilityTheory.rvExpectedShortfall Q (1 - ε)
      (fun p : JointSpace W ↦ opfJointLoss grid f x p.snd)) =
      fun Q ↦ ProbabilityTheory.rvExpectedShortfall Q (1 - ε)
        (fun p : JointSpace W ↦ Finset.univ.sup' Finset.univ_nonempty fun k : Fin 2 × (G ⊕ L) ↦
          dotProduct (opfAffineCoeff grid x k) (WithLp.ofLp p.snd) +
            opfAffineConst grid (WithLp.ofLp f) x k) := rfl
  simp_rw [Pi.neg_apply] at heq hloss ⊢
  rw [hloss]
  refine heq.trans ?_
  congr 1; ext y; simp only [Set.mem_range]; refine exists_congr fun τ ↦ ?_
  rw [cvarTauDualSet_eq]

private lemma sup'_sub_const {α : Type*} (s : Finset α) (hs : s.Nonempty) (g : α → ℝ) (c : ℝ) :
    s.sup' hs (fun k ↦ g k - c) = s.sup' hs g - c := by
  refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ sub_le_sub_right (Finset.le_sup' g hk) c) ?_
  rw [sub_le_iff_le_add]
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  have hle := Finset.le_sup' (fun j ↦ g j - c) hk
  linarith

/-- **Attainment and exact finite-LP strong duality for the CVaR dual reformulation**:
the joint infimum of `opfCVaRDualObj` over `(τ, λ₂, θ₂, μ, γ, v)` subject to
`IsOPFCVaRDualFeasible` is attained and equals `opfWorstCaseCVaR`. -/
theorem exists_isLeast_opfCVaRDualObj {B L G W : Type*} [Fintype B] [Fintype L] [Fintype G]
    [Fintype W] [Nonempty (G ⊕ L)] {N : ℕ} (hN : 0 < N) {α ρ ε : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1) {grid : PowerGrid B L G W}
    (hgrid : IsPhysicalGrid grid) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W)
    (hbudget : opfMinTransportBudget grid zStar f ξ α ≤ ρ) :
    ∃ (τ lam2 θ2 : ℝ) (mu : Fin N → ℝ)
      (gamma v : Fin N → Option (Fin 2 × (G ⊕ L)) → W → ℝ),
      IsOPFCVaRDualFeasible grid x zStar f ξ τ lam2 θ2 mu gamma v ∧
      IsLeast {val : ℝ | ∃ (τ' lam2' θ2' : ℝ) (mu' : Fin N → ℝ)
        (gamma' v' : Fin N → Option (Fin 2 × (G ⊕ L)) → W → ℝ),
          IsOPFCVaRDualFeasible grid x zStar f ξ τ' lam2' θ2' mu' gamma' v' ∧
          val = opfCVaRDualObj N α ρ ε τ' lam2' θ2' mu'}
        (opfCVaRDualObj N α ρ ε τ lam2 θ2 mu) ∧
      opfWorstCaseCVaR grid x zStar f ξ α ρ ε = opfCVaRDualObj N α ρ ε τ lam2 θ2 mu := by
  let _ : PolishSpace (PiLp 1 (fun _ : W ↦ ℝ)) :=
    (PiLp.homeomorph 1 (fun _ : W ↦ ℝ)).isClosedEmbedding.polishSpace
  let l : W → ℝ := -WithLp.ofLp f
  let u : W → ℝ := fun m ↦ grid.windCap m - WithLp.ofLp f m
  have hlu : ∀ m : W, l m ≤ u m := fun m ↦ by
    dsimp only [l, u]; rw [Pi.neg_apply]; linarith [hgrid.windCap_nonneg m]
  let a₁ : Fin 2 × (G ⊕ L) → W → ℝ := opfAffineCoeff grid x
  let a₂ : Fin 2 × (G ⊕ L) → ℝ := opfAffineConst grid (WithLp.ofLp f) x
  let S : Set (JointSpace W) :=
    {p | p.fst = zStar ∧ WithLp.ofLp p.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)}
  have hS_eq : S = contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap := by
    rw [contextEvent_eq_boxSupport]; rfl
  have hbudget' : ChanceConstrained.minTransportBudget α ξ S ≤ ρ := by
    rwa [hS_eq, ← opfMinTransportBudget_def]
  have hball : (opfAmbiguitySet grid zStar f ξ α ρ).Nonempty :=
    (opfAmbiguitySet_nonempty_iff hN hα0 hα1 hgrid zStar f ξ ρ).mpr hbudget
  let c : ℝ := opfWorstCaseCVaR grid x zStar f ξ α ρ ε
  have hbdd_cvar := bddAbove_opfWorstCaseCVaR grid x zStar f ξ α ρ hε0 hε1
  have hweak : ∀ (τ' lam2' θ2' : ℝ) (mu' : Fin N → ℝ)
      (gamma' v' : Fin N → Option (Fin 2 × (G ⊕ L)) → W → ℝ),
      IsOPFCVaRDualFeasible grid x zStar f ξ τ' lam2' θ2' mu' gamma' v' →
        c ≤ opfCVaRDualObj N α ρ ε τ' lam2' θ2' mu' := by
    intro τ' lam2' θ2' mu' gamma' v' hfeas
    have hfeas' := (isOPFCVaRDualFeasible_iff_trimmingsAffine grid x zStar f ξ
      τ' lam2' θ2' mu' gamma' v').mp hfeas
    obtain ⟨Vτ', hMaxτ', hMinτ'⟩ :=
      ChanceConstrained.exists_isGreatest_trimmingsWassersteinBall_and_isLeast_dual hN hα0 hα1
        zStar ξ hlu (Option.elim · 0 a₁) (Option.elim · 0 fun idx ↦ a₂ idx - τ') hbudget'
    have hV_le : Vτ' ≤ ChanceConstrained.trimmingsAffineDualObj N α ρ lam2' θ2' mu' :=
      hMinτ'.2 ⟨lam2', θ2', mu', gamma', v', hfeas', rfl⟩
    have hV_eq : Vτ' = sInf {val : ℝ | ∃ (lam2 θ2 : ℝ) (mu : Fin N → ℝ)
        (gamma v : Fin N → Option (Fin 2 × (G ⊕ L)) → W → ℝ),
          IsOPFCVaRDualFeasible grid x zStar f ξ τ' lam2 θ2 mu gamma v ∧
          val = ChanceConstrained.trimmingsAffineDualObj N α ρ lam2 θ2 mu} := by
      rw [cvarTauDualSet_eq, hMinτ'.csInf_eq]
    obtain ⟨Q₀, hQ₀⟩ := hball
    let X : JointSpace W → ℝ := fun p ↦ opfJointLoss grid f x p.snd
    have hX_int : Integrable X Q₀ := integrable_opfJointLoss_of_mem_opfAmbiguitySet hQ₀
    have hQ₀_prob : IsProbabilityMeasure Q₀ := hQ₀.2.1
    have hXm : Measurable X :=
      ((continuous_opfJointLoss grid f x).comp
        (WithLp.continuous_snd 1 (PiLp 1 (fun _ : W ↦ ℝ))
          (PiLp 1 (fun _ : W ↦ ℝ)))).measurable
    let _ : IsProbabilityMeasure (Q₀.map X) :=
      (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).mpr hQ₀_prob
    have hP₀ : Integrable id (Q₀.map X) :=
      (integrable_map_measure aestronglyMeasurable_id hXm.aemeasurable).mpr hX_int
    have hbdd_outer : BddBelow (Set.range fun τ : ℝ ↦ τ + ε⁻¹ * sInf {val : ℝ |
        ∃ (lam2 θ2 : ℝ) (mu : Fin N → ℝ)
          (gamma v : Fin N → Option (Fin 2 × (G ⊕ L)) → W → ℝ),
          IsOPFCVaRDualFeasible grid x zStar f ξ τ lam2 θ2 mu gamma v ∧
          val = ChanceConstrained.trimmingsAffineDualObj N α ρ lam2 θ2 mu}) := by
      refine ⟨ProbabilityTheory.rvExpectedShortfall Q₀ (1 - ε) X, ?_⟩
      rintro _ ⟨τ, rfl⟩
      have hru := ProbabilityTheory.expectedShortfall_le_rockafellarUryasevObj hP₀
        ⟨sub_pos.mpr hε1, sub_lt_self 1 hε0⟩ τ
      have hint_eq : ∫ y, max (y - τ) 0 ∂(Q₀.map X) = ∫ p, max (X p - τ) 0 ∂Q₀ :=
        integral_map hXm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))
      rw [ProbabilityTheory.rvExpectedShortfall_apply]
      rw [ProbabilityTheory.rockafellarUryasevObj_apply, hint_eq, sub_sub_cancel] at hru
      have hmax_le : ∫ p, max (X p - τ) 0 ∂Q₀ ≤
          sInf {val : ℝ | ∃ (lam2 θ2 : ℝ) (mu : Fin N → ℝ)
            (gamma v : Fin N → Option (Fin 2 × (G ⊕ L)) → W → ℝ),
              IsOPFCVaRDualFeasible grid x zStar f ξ τ lam2 θ2 mu gamma v ∧
              val = ChanceConstrained.trimmingsAffineDualObj N α ρ lam2 θ2 mu} := by
        obtain ⟨Vτ, hMaxτ, hMinτ⟩ :=
          ChanceConstrained.exists_isGreatest_trimmingsWassersteinBall_and_isLeast_dual hN hα0 hα1
            zStar ξ hlu (Option.elim · 0 a₁) (Option.elim · 0 fun idx ↦ a₂ idx - τ) hbudget'
        rw [cvarTauDualSet_eq, hMinτ.csInf_eq]
        have hQ₀' : Q₀ ∈ ChanceConstrained.trimmingsWassersteinBall α S ξ ρ := by
          simpa [opfAmbiguitySet_def, hS_eq] using hQ₀
        have hint_sup : ∫ p, max (X p - τ) 0 ∂Q₀ =
            ∫ p, (Finset.univ.sup' Finset.univ_nonempty fun k' : Option (Fin 2 × (G ⊕ L)) ↦
              dotProduct (Option.elim k' 0 a₁) (WithLp.ofLp p.snd) +
                Option.elim k' 0 fun idx ↦ a₂ idx - τ) ∂Q₀ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
          dsimp only [X, opfJointLoss]
          refine le_antisymm
            (max_le (sub_le_iff_le_add.mpr (Finset.sup'_le _ _ fun k _ ↦ ?_)) ?_) ?_
          · have h1 := Finset.le_sup' (fun k' : Option (Fin 2 × (G ⊕ L)) ↦
                dotProduct (Option.elim k' 0 a₁) (WithLp.ofLp p.snd) +
                  Option.elim k' 0 fun idx ↦ a₂ idx - τ) (Finset.mem_univ (some k))
            dsimp only [Option.elim_some] at h1; linarith
          · exact le_trans (by simp) (Finset.le_sup' (fun k' : Option (Fin 2 × (G ⊕ L)) ↦
              dotProduct (Option.elim k' 0 a₁) (WithLp.ofLp p.snd) +
                Option.elim k' 0 fun idx ↦ a₂ idx - τ) (Finset.mem_univ none))
          · refine Finset.sup'_le _ _ fun k' _ ↦ ?_; cases k' with
            | none => simp
            | some k =>
                dsimp only [Option.elim_some]
                exact le_max_iff.mpr (Or.inl (by
                  linarith [Finset.le_sup' (fun j ↦ dotProduct (a₁ j) (WithLp.ofLp p.snd) + a₂ j)
                    (Finset.mem_univ k)]))
        rw [hint_sup]
        exact hMaxτ.2 ⟨Q₀, hQ₀', rfl⟩
      exact hru.trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmax_le (inv_nonneg.mpr hε0.le)))
    have hinf_le := csInf_le hbdd_outer ⟨τ', rfl⟩
    dsimp only at hinf_le
    rw [← opfWorstCaseCVaR_eq_sInf_cvar_dual hN hα0 hα1 hε0 hε1
      hgrid x zStar f ξ hbudget] at hinf_le
    rw [← hV_eq] at hinf_le
    rw [opfCVaRDualObj_eq_trimmingsAffine]
    exact hinf_le.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hV_le (inv_nonneg.mpr hε0.le)))
  let a₂' : Fin 2 × (G ⊕ L) → ℝ := fun idx ↦ a₂ idx - c
  have hshift_le : sSup ((fun Q ↦ ProbabilityTheory.rvExpectedShortfall Q (1 - ε)
      (fun p : JointSpace W ↦ Finset.univ.sup' Finset.univ_nonempty fun k : Fin 2 × (G ⊕ L) ↦
        dotProduct (a₁ k) (WithLp.ofLp p.snd) + a₂' k)) ''
      ChanceConstrained.trimmingsWassersteinBall α S ξ ρ) ≤ 0 := by
    have hball' : (ChanceConstrained.trimmingsWassersteinBall α S ξ ρ).Nonempty := by
      simpa [opfAmbiguitySet_def, hS_eq] using hball
    refine csSup_le (hball'.image _) ?_
    rintro _ ⟨Q, hQ', rfl⟩
    have hQ : Q ∈ opfAmbiguitySet grid zStar f ξ α ρ := by
      simpa [opfAmbiguitySet_def, hS_eq] using hQ'
    have hQ_prob : IsProbabilityMeasure Q := hQ.2.1
    have heq_loss : (fun p : JointSpace W ↦ Finset.univ.sup' Finset.univ_nonempty
        fun k : Fin 2 × (G ⊕ L) ↦ dotProduct (a₁ k) (WithLp.ofLp p.snd) + a₂' k) =
        fun p ↦ opfJointLoss grid f x p.snd + (-c) := by
      ext p
      simp only [a₂', show ∀ k, dotProduct (a₁ k) (WithLp.ofLp p.snd) + (a₂ k - c) =
          (dotProduct (a₁ k) (WithLp.ofLp p.snd) + a₂ k) - c from fun _ ↦ by ring]
      rw [sup'_sub_const Finset.univ Finset.univ_nonempty]
      rfl
    dsimp only
    rw [heq_loss, ProbabilityTheory.rvExpectedShortfall_add_const
      ⟨sub_pos.mpr hε1, sub_lt_self 1 hε0⟩
      (integrable_opfJointLoss_of_mem_opfAmbiguitySet hQ) (-c)]
    have hle_c : ProbabilityTheory.rvExpectedShortfall Q (1 - ε)
        (fun p ↦ opfJointLoss grid f x p.snd) ≤ c := le_csSup hbdd_cvar ⟨Q, hQ, rfl⟩
    linarith
  have hdual_ex := (ChanceConstrained.sInf_cvar_max_affine_dual_le_zero_iff_exists
    hN hα0 hα1 hε0 hε1 zStar ξ hlu a₁ a₂' hbudget').mp
    ((ChanceConstrained.sSup_rvExpectedShortfall_max_affine_le_zero_iff_sInf_dual
      hN hα0 hα1 hε0 hε1 zStar ξ hlu a₁ a₂' hbudget').mp hshift_le)
  obtain ⟨τ', lam2, θ2, mu, gamma, v, hfeas', hobj'⟩ := hdual_ex
  let τ : ℝ := τ' + c
  have hfeas : IsOPFCVaRDualFeasible grid x zStar f ξ τ lam2 θ2 mu gamma v := by
    rw [isOPFCVaRDualFeasible_iff_trimmingsAffine]
    have hconst : (Option.elim · 0 fun idx ↦ opfAffineConst grid (WithLp.ofLp f) x idx - τ) =
        (Option.elim · 0 fun idx ↦ a₂' idx - τ') := by
      ext k; cases k with
      | none => rfl
      | some idx => simp only [Option.elim_some, a₂', a₂, τ]; ring
    rw [hconst]
    exact hfeas'
  have hle_c : opfCVaRDualObj N α ρ ε τ lam2 θ2 mu ≤ c := by
    rw [opfCVaRDualObj_eq_trimmingsAffine]; dsimp only [τ]; linarith
  have hc_eq : c = opfCVaRDualObj N α ρ ε τ lam2 θ2 mu :=
    le_antisymm (hweak τ lam2 θ2 mu gamma v hfeas) hle_c
  refine ⟨τ, lam2, θ2, mu, gamma, v, hfeas,
    ⟨⟨τ, lam2, θ2, mu, gamma, v, hfeas, rfl⟩, ?_⟩, hc_eq⟩
  rintro _ ⟨τ₀, lam2₀, θ2₀, mu₀, gamma₀, v₀, hfeas₀, rfl⟩
  exact hc_eq.symm.trans_le (hweak τ₀ lam2₀ θ2₀ mu₀ gamma₀ v₀ hfeas₀)

/-- **CVaR finite-LP dual exact value equality**: `opfWorstCaseCVaR` equals the joint
infimum of `opfCVaRDualObj` over all CVaR dual feasible variables. -/
theorem opfWorstCaseCVaR_eq_sInf_dual {B L G W : Type*} [Fintype B] [Fintype L] [Fintype G]
    [Fintype W] [Nonempty (G ⊕ L)] {N : ℕ} (hN : 0 < N) {α ρ ε : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1) {grid : PowerGrid B L G W}
    (hgrid : IsPhysicalGrid grid) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W)
    (hbudget : opfMinTransportBudget grid zStar f ξ α ≤ ρ) :
    opfWorstCaseCVaR grid x zStar f ξ α ρ ε =
      sInf {val : ℝ | ∃ (τ lam2 θ2 : ℝ) (mu : Fin N → ℝ)
        (gamma v : Fin N → Option (Fin 2 × (G ⊕ L)) → W → ℝ),
          IsOPFCVaRDualFeasible grid x zStar f ξ τ lam2 θ2 mu gamma v ∧
          val = opfCVaRDualObj N α ρ ε τ lam2 θ2 mu} := by
  obtain ⟨_, _, _, _, _, _, _, hLeast, hEq⟩ :=
    exists_isLeast_opfCVaRDualObj hN hα0 hα1 hε0 hε1 hgrid x zStar f ξ hbudget
  exact hEq.trans hLeast.csInf_eq.symm

/-- Equivalence between `IsOPFCVaRFeasible` and the infimal CVaR dual LP value `≤ 0`. -/
theorem isOPFCVaRFeasible_iff_sInf_dual_le_zero {B L G W : Type*} [Fintype B] [Fintype L]
    [Fintype G] [Fintype W] [Nonempty (G ⊕ L)] {N : ℕ} (hN : 0 < N) {α ρ ε : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1) {grid : PowerGrid B L G W}
    (hgrid : IsPhysicalGrid grid) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W)
    (hbudget : opfMinTransportBudget grid zStar f ξ α ≤ ρ) :
    IsOPFCVaRFeasible grid x zStar f ξ α ρ ε ↔
      sInf {val : ℝ | ∃ (τ lam2 θ2 : ℝ) (mu : Fin N → ℝ)
        (gamma v : Fin N → Option (Fin 2 × (G ⊕ L)) → W → ℝ),
          IsOPFCVaRDualFeasible grid x zStar f ξ τ lam2 θ2 mu gamma v ∧
          val = opfCVaRDualObj N α ρ ε τ lam2 θ2 mu} ≤ 0 := by
  rw [isOPFCVaRFeasible_iff_opfWorstCaseCVaR_le_zero hN hα0 hα1 hε0 hε1 hgrid x zStar f ξ hbudget,
    opfWorstCaseCVaR_eq_sInf_dual hN hα0 hα1 hε0 hε1 hgrid x zStar f ξ hbudget]

/-- **Existential finite-LP characterization of CVaR feasibility**: `IsOPFCVaRFeasible` holds
if and only if there exists a feasible dual tuple `(τ, λ₂, θ₂, μ, γ, v)` with
`opfCVaRDualObj N α ρ ε τ lam2 θ2 mu ≤ 0`. -/
theorem isOPFCVaRFeasible_iff_exists_dual_le_zero {B L G W : Type*} [Fintype B] [Fintype L]
    [Fintype G] [Fintype W] [Nonempty (G ⊕ L)] {N : ℕ} (hN : 0 < N) {α ρ ε : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1) {grid : PowerGrid B L G W}
    (hgrid : IsPhysicalGrid grid) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W)
    (hbudget : opfMinTransportBudget grid zStar f ξ α ≤ ρ) :
    IsOPFCVaRFeasible grid x zStar f ξ α ρ ε ↔
      ∃ (τ lam2 θ2 : ℝ) (mu : Fin N → ℝ)
        (gamma v : Fin N → Option (Fin 2 × (G ⊕ L)) → W → ℝ),
        IsOPFCVaRDualFeasible grid x zStar f ξ τ lam2 θ2 mu gamma v ∧
          opfCVaRDualObj N α ρ ε τ lam2 θ2 mu ≤ 0 := by
  rw [isOPFCVaRFeasible_iff_opfWorstCaseCVaR_le_zero hN hα0 hα1 hε0 hε1 hgrid x zStar f ξ hbudget]
  obtain ⟨τStar, lam2Star, θ2Star, muStar, gammaStar, vStar, hfeasStar, hLeast, hEq⟩ :=
    exists_isLeast_opfCVaRDualObj hN hα0 hα1 hε0 hε1 hgrid x zStar f ξ hbudget
  refine ⟨fun hc ↦ ⟨τStar, lam2Star, θ2Star, muStar, gammaStar, vStar, hfeasStar, hEq ▸ hc⟩,
    ?_⟩
  rintro ⟨τ, lam2, θ2, mu, gamma, v, hfeas, hle⟩
  exact hEq.trans_le ((hLeast.2 ⟨τ, lam2, θ2, mu, gamma, v, hfeas, rfl⟩).trans hle)

/-- **DRCC-OPF feasibility from a CVaR dual LP certificate**: any deterministically feasible
dispatch `x` possessing a finite-LP CVaR dual feasible tuple with `opfCVaRDualObj ≤ 0` is
`IsDRCCOPFFeasible`. -/
theorem isDRCCOPFFeasible_of_exists_cvarDual_le_zero {B L G W : Type*} [Fintype B] [Fintype L]
    [Fintype G] [Fintype W] {N : ℕ} (hN : 0 < N) {α ρ ε : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid)
    {x : DispatchDecision G} (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W)
    (hx : IsDeterministicFeasible grid (WithLp.ofLp f) x)
    (hbudget : opfMinTransportBudget grid zStar f ξ α ≤ ρ)
    (hcert : ∃ (τ lam2 θ2 : ℝ) (mu : Fin N → ℝ)
      (gamma v : Fin N → Option (Fin 2 × (G ⊕ L)) → W → ℝ),
      IsOPFCVaRDualFeasible grid x zStar f ξ τ lam2 θ2 mu gamma v ∧
        opfCVaRDualObj N α ρ ε τ lam2 θ2 mu ≤ 0) :
    IsDRCCOPFFeasible grid x zStar f ξ α ρ ε := by
  obtain ⟨j₀⟩ := nonempty_G_of_isDeterministicFeasible hx
  let _ : Nonempty (G ⊕ L) := ⟨Sum.inl j₀⟩
  exact isDRCCOPFFeasible_of_isOPFCVaRFeasible hε0 hε1 hx
    ((isOPFCVaRFeasible_iff_exists_dual_le_zero hN hα0 hα1 hε0 hε1 hgrid x zStar f ξ hbudget).mpr
      hcert)

end Proposition1

/-! ### 4. Integrated DRCC-OPF certificate and Appendix B zero-curtailment bridge -/

section IntegratedCertificate

/-- **Zero-curtailment real-time probabilistic guarantee from CVaR feasibility**: for any
deterministically feasible dispatch `x` satisfying `IsOPFCVaRFeasible`, under every
distribution `Q` in `opfAmbiguitySet`, the affine recourse `⟨deployedReserve x ω, 0, 0⟩`
satisfies `IsRealTimeFeasible` with zero load shedding, zero wind spillage, and
`realTimeCost = dispatchOpCost` with `Q`-probability at least `1 - ε`. -/
theorem prob_isRealTimeFeasible_zero_curtailment_ge_of_isOPFCVaRFeasible
    {B L G W : Type*} [Fintype B] [Fintype L] [Fintype G] [Fintype W] [Nonempty (G ⊕ L)]
    {N : ℕ} {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid)
    {x : DispatchDecision G} {zStar f : PiLp 1 (fun _ : W ↦ ℝ)}
    {ξ : Fin N → JointSpace W} {α ρ ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hx : IsDeterministicFeasible grid (WithLp.ofLp f) x)
    (hcvar : IsOPFCVaRFeasible grid x zStar f ξ α ρ ε) :
    ∀ Q ∈ opfAmbiguitySet grid zStar f ξ α ρ,
      1 - ε ≤ Q.real {p : JointSpace W |
        IsRealTimeFeasible grid (WithLp.ofLp f) x (WithLp.ofLp p.snd)
          ⟨deployedReserve x (WithLp.ofLp p.snd), 0, 0⟩ ∧
        realTimeCost grid x ⟨deployedReserve x (WithLp.ofLp p.snd), 0, 0⟩ =
          dispatchOpCost grid x (WithLp.ofLp p.snd)} := by
  have hchance := isOPFChanceFeasible_of_isOPFCVaRFeasible hε0 hε1 hcvar
  rw [isOPFChanceFeasible_iff_forall_prob_ge] at hchance
  intro Q hQ
  have hQ_prob : IsProbabilityMeasure Q := hQ.2.1
  let S : Set (JointSpace W) :=
    contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) grid.windCap
  let E₁ : Set (JointSpace W) :=
    {p | ReserveWithinLimits x (WithLp.ofLp p.snd) ∧
      LineFlowsWithinLimits grid (WithLp.ofLp f) x (WithLp.ofLp p.snd)}
  let E₂ : Set (JointSpace W) :=
    {p | IsRealTimeFeasible grid (WithLp.ofLp f) x (WithLp.ofLp p.snd)
        ⟨deployedReserve x (WithLp.ofLp p.snd), 0, 0⟩ ∧
      realTimeCost grid x ⟨deployedReserve x (WithLp.ofLp p.snd), 0, 0⟩ =
        dispatchOpCost grid x (WithLp.ofLp p.snd)}
  have hsub1 : E₁ ⊆ (E₁ ∩ S) ∪ Sᶜ := fun p hp ↦ by
    by_cases hpS : p ∈ S
    · exact Or.inl ⟨hp, hpS⟩
    · exact Or.inr hpS
  have hsub2 : E₁ ∩ S ⊆ E₂ := fun p ⟨hp1, hpS⟩ ↦ by
    rw [mem_contextEvent_iff] at hpS
    have hsupp : WithLp.toLp 1 (WithLp.ofLp p.snd) ∈
        condWindSupport (WithLp.ofLp f) grid.windCap := by
      simpa only [WithLp.toLp_ofLp] using hpS.2
    exact ⟨isRealTimeFeasible_zero_curtailment_of_mem_condWindSupport hgrid hx hsupp
        hp1.1 hp1.2,
      realTimeCost_affine_eq_dispatchOpCost grid x (WithLp.ofLp p.snd)⟩
  have hm_le : Q E₁ ≤ Q E₂ := by
    calc Q E₁ ≤ Q ((E₁ ∩ S) ∪ Sᶜ) := measure_mono hsub1
      _ ≤ Q (E₁ ∩ S) + Q Sᶜ := measure_union_le _ _
      _ = Q (E₁ ∩ S) := by rw [hQ.2.2.1, add_zero]
      _ ≤ Q E₂ := measure_mono hsub2
  have hreal_le : Q.real E₁ ≤ Q.real E₂ := by
    rw [Measure.real, Measure.real]
    exact ENNReal.toReal_mono (measure_ne_top Q E₂) hm_le
  exact (hchance Q hQ).trans hreal_le

/-- **Integrated DRCC-OPF tractable certificate**: combining deterministic feasibility `x ∈ X`, a
CVaR dual certificate `(τ, λ₂, θ₂, μ, γ, v)` with `opfCVaRDualObj ≤ 0`, and any objective dual
feasible tuple `(λ, θ, μ̄, t, tLo, tHi, tHat)` certifies full `IsDRCCOPFFeasible` together
with the worst-case expected cost upper bounds
`opfWorstCaseExpectedCost ≤ opfAggWorstCaseExpectedCost ≤ opfObjectiveDualObj`. -/
theorem drccOPF_cvar_tractable_certificate {B L G W : Type*} [Fintype B] [Fintype L]
    [Fintype G] [Fintype W] {N : ℕ} (hN : 0 < N) {α ρ ε : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid)
    {x : DispatchDecision G} (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W)
    (hx : IsDeterministicFeasible grid (WithLp.ofLp f) x)
    (hbudget : opfMinTransportBudget grid zStar f ξ α ≤ ρ)
    {τ lam2 θ2 : ℝ} {mu : Fin N → ℝ}
    {gamma v : Fin N → Option (Fin 2 × (G ⊕ L)) → W → ℝ}
    (hcvar : IsOPFCVaRDualFeasible grid x zStar f ξ τ lam2 θ2 mu gamma v)
    (hobj_cvar : opfCVaRDualObj N α ρ ε τ lam2 θ2 mu ≤ 0)
    {lam θ : ℝ} {muBar t : Fin N → ℝ} {tLo tHi tHat : Fin N → G → ℝ}
    (hobj_dual : IsOPFObjectiveDualFeasible grid x zStar f ξ lam θ muBar t tLo tHi tHat) :
    IsDRCCOPFFeasible grid x zStar f ξ α ρ ε ∧
      opfWorstCaseExpectedCost grid x zStar f ξ α ρ ≤
        opfAggWorstCaseExpectedCost grid x zStar f ξ α ρ ∧
      opfAggWorstCaseExpectedCost grid x zStar f ξ α ρ ≤
        opfObjectiveDualObj grid x N α ρ lam θ muBar ∧
      opfWorstCaseExpectedCost grid x zStar f ξ α ρ ≤
        opfObjectiveDualObj grid x N α ρ lam θ muBar := by
  have hdrcc := isDRCCOPFFeasible_of_exists_cvarDual_le_zero hN hα0 hα1 hε0 hε1 hgrid zStar f ξ
    hx hbudget ⟨τ, lam2, θ2, mu, gamma, v, hcvar, hobj_cvar⟩
  have hball : (opfAmbiguitySet grid zStar f ξ α ρ).Nonempty :=
    (opfAmbiguitySet_nonempty_iff hN hα0 hα1 hgrid zStar f ξ ρ).mpr hbudget
  have h1 := opfWorstCaseExpectedCost_le_opfAggWorstCaseExpectedCost grid x zStar f ξ α ρ hball
  have hbudget_agg : opfAggMinTransportBudget grid zStar f ξ α ≤ ρ :=
    (opfAggMinTransportBudget_le hN hα0 hα1 hgrid zStar f ξ).trans hbudget
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hMax, hMin, hEq⟩ :=
    exists_isGreatest_opfAggWorstCaseExpectedCost_and_isLeast_dual hN hα0 hα1 hgrid x zStar f ξ
      hbudget_agg
  have h2 : opfAggWorstCaseExpectedCost grid x zStar f ξ α ρ ≤
      opfObjectiveDualObj grid x N α ρ lam θ muBar := by
    rw [opfAggWorstCaseExpectedCost_def, hMax.csSup_eq, hEq]
    exact hMin.2 ⟨lam, θ, muBar, t, tLo, tHi, tHat, hobj_dual, rfl⟩
  exact ⟨hdrcc, h1, h2, h1.trans h2⟩

/-- **Boundary-aligned integrated DRCC-OPF certificate**: when every training sample satisfies
boundary alignment around `f`, `opfWorstCaseExpectedCost` equals `opfAggWorstCaseExpectedCost`
and is bounded above by any objective dual feasible tuple (attaining exact equality at an optimal
objective dual solution). -/
theorem drccOPF_cvar_tractable_certificate_of_aligned {B L G W : Type*} [Fintype B] [Fintype L]
    [Fintype G] [Fintype W] {N : ℕ} (hN : 0 < N) {α ρ ε : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid)
    {x : DispatchDecision G} (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W)
    (hx : IsDeterministicFeasible grid (WithLp.ofLp f) x)
    (halign : ∀ i, (ξ i).snd ∈ condWindSupport (WithLp.ofLp f) grid.windCap ∨
      (∀ m, (ξ i).snd m ≤ -WithLp.ofLp f m) ∨
      (∀ m, grid.windCap m - WithLp.ofLp f m ≤ (ξ i).snd m))
    (hbudget : opfMinTransportBudget grid zStar f ξ α ≤ ρ)
    {τ lam2 θ2 : ℝ} {mu : Fin N → ℝ}
    {gamma v : Fin N → Option (Fin 2 × (G ⊕ L)) → W → ℝ}
    (hcvar : IsOPFCVaRDualFeasible grid x zStar f ξ τ lam2 θ2 mu gamma v)
    (hobj_cvar : opfCVaRDualObj N α ρ ε τ lam2 θ2 mu ≤ 0)
    {lam θ : ℝ} {muBar t : Fin N → ℝ} {tLo tHi tHat : Fin N → G → ℝ}
    (hobj_dual : IsOPFObjectiveDualFeasible grid x zStar f ξ lam θ muBar t tLo tHi tHat) :
    IsDRCCOPFFeasible grid x zStar f ξ α ρ ε ∧
      opfWorstCaseExpectedCost grid x zStar f ξ α ρ =
        opfAggWorstCaseExpectedCost grid x zStar f ξ α ρ ∧
      opfWorstCaseExpectedCost grid x zStar f ξ α ρ ≤
        opfObjectiveDualObj grid x N α ρ lam θ muBar := by
  have hcert := drccOPF_cvar_tractable_certificate hN hα0 hα1 hε0 hε1 hgrid zStar f ξ hx hbudget
    hcvar hobj_cvar hobj_dual
  have heq := opfWorstCaseExpectedCost_eq_opfAggWorstCaseExpectedCost_of_aligned hgrid x zStar f ξ
    α ρ halign
  exact ⟨hcert.1, heq, hcert.2.2.2⟩

end IntegratedCertificate

/-! ### 5. Non-degenerate three-bus Proposition 1 witnesses -/

section Witness

private lemma sampleThreeBusGrid_ptdfGen_eq :
    sampleThreeBusGrid.ptdfGen =
      Matrix.of fun l j : Fin 2 ↦ if l = 0 then (if j = 0 then 1 else 0) else 1 := rfl
private lemma sampleThreeBusGrid_ptdfWind_eq :
    sampleThreeBusGrid.ptdfWind =
      Matrix.of fun l m : Fin 2 ↦ if l = 0 then (if m = 0 then 1 else 0) else 1 := rfl
private lemma sampleThreeBusGrid_ptdfBus_eq :
    sampleThreeBusGrid.ptdfBus =
      Matrix.of fun l : Fin 2 ↦ fun b : Fin 3 ↦
        if l = 0 then (if b = 0 then 1 else 0) else (if b = 2 then 0 else 1) := rfl
private lemma sampleThreeBusGrid_load_eq : sampleThreeBusGrid.load = ![20, 30, 50] := rfl
private lemma sampleThreeBusGrid_lineCap_eq : sampleThreeBusGrid.lineCap = ![40, 60] := rfl
private lemma sampleThreeBusGrid_windCap_eq : sampleThreeBusGrid.windCap = ![30, 40] := rfl
private lemma sampleForecast_eq : sampleForecast = ![15, 25] := rfl
private lemma sampleWindError_eq : sampleWindError = ![-4, 2] := rfl
private lemma sampleDispatch_g_eq : sampleDispatch.g = ![25, 35] := rfl
private lemma sampleDispatch_beta_eq : sampleDispatch.beta = ![1 / 2, 1 / 2] := rfl
private lemma sampleDispatch_rDown_eq : sampleDispatch.rDown = ![10, 10] := rfl
private lemma sampleDispatch_rUp_eq : sampleDispatch.rUp = ![15, 15] := rfl
private lemma threeBusTrainSample_zero_fst :
    (threeBusTrainSample 0).fst = WithLp.toLp 1 ![14, 25] := rfl
private lemma threeBusTrainSample_zero_snd :
    (threeBusTrainSample 0).snd = WithLp.toLp 1 ![-4, 2] := rfl
private lemma threeBusTrainSample_one_fst :
    (threeBusTrainSample 1).fst = WithLp.toLp 1 ![5, 15] := rfl
private lemma threeBusTrainSample_one_snd :
    (threeBusTrainSample 1).snd = WithLp.toLp 1 ![12, 12] := rfl

private lemma threeBus_opfAffineCoeff_norm_le_one (k : Option (Fin 2 × (Fin 2 ⊕ Fin 2)))
    (m : Fin 2) :
    -1 ≤ -Option.elim k 0 (opfAffineCoeff sampleThreeBusGrid sampleDispatch) m ∧
      -Option.elim k 0 (opfAffineCoeff sampleThreeBusGrid sampleDispatch) m ≤ 1 := by
  rcases k with _ | ⟨s, j | l⟩
  · simp
  · fin_cases s <;> fin_cases j <;> fin_cases m <;>
      norm_num [opfAffineCoeff_apply, sampleDispatch_beta_eq]
  · fin_cases s <;> fin_cases l <;> fin_cases m <;>
      norm_num [opfAffineCoeff_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        sampleThreeBusGrid_ptdfGen_eq, sampleThreeBusGrid_ptdfWind_eq, sampleDispatch_beta_eq]

private lemma threeBus_opfAffine_eval_zero (k : Option (Fin 2 × (Fin 2 ⊕ Fin 2))) :
    Option.elim k 0 (fun idx ↦ opfAffineConst sampleThreeBusGrid sampleForecast
          sampleDispatch idx - (-10)) -
        dotProduct (-Option.elim k 0 (opfAffineCoeff sampleThreeBusGrid sampleDispatch))
          (WithLp.ofLp (threeBusTrainSample 0).snd) ≤ 0 := by
  rcases k with _ | ⟨s, j | l⟩
  · simp [dotProduct]
  · fin_cases s <;> fin_cases j <;>
      norm_num [opfAffineConst_apply, opfAffineCoeff_apply, dotProduct, Fin.sum_univ_two,
        threeBusTrainSample_zero_snd, sampleDispatch_beta_eq, sampleDispatch_rDown_eq,
        sampleDispatch_rUp_eq]
  · fin_cases s <;> fin_cases l <;>
      norm_num [opfAffineConst_apply, opfAffineCoeff_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_three, threeBusTrainSample_zero_snd,
        sampleThreeBusGrid_ptdfGen_eq, sampleThreeBusGrid_ptdfWind_eq,
        sampleThreeBusGrid_ptdfBus_eq, sampleThreeBusGrid_load_eq, sampleThreeBusGrid_lineCap_eq,
        sampleForecast_eq, sampleDispatch_g_eq, sampleDispatch_beta_eq]

private lemma threeBus_opfAffine_eval_one (k : Option (Fin 2 × (Fin 2 ⊕ Fin 2))) :
    Option.elim k 0 (fun idx ↦ opfAffineConst sampleThreeBusGrid sampleForecast
          sampleDispatch idx - (-10)) -
        dotProduct (-Option.elim k 0 (opfAffineCoeff sampleThreeBusGrid sampleDispatch))
          (WithLp.ofLp (threeBusTrainSample 1).snd) ≤ 19 := by
  rcases k with _ | ⟨s, j | l⟩
  · simp [dotProduct]
  · fin_cases s <;> fin_cases j <;>
      norm_num [opfAffineConst_apply, opfAffineCoeff_apply, dotProduct, Fin.sum_univ_two,
        threeBusTrainSample_one_snd, sampleDispatch_beta_eq, sampleDispatch_rDown_eq,
        sampleDispatch_rUp_eq]
  · fin_cases s <;> fin_cases l <;>
      norm_num [opfAffineConst_apply, opfAffineCoeff_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_three, threeBusTrainSample_one_snd,
        sampleThreeBusGrid_ptdfGen_eq, sampleThreeBusGrid_ptdfWind_eq,
        sampleThreeBusGrid_ptdfBus_eq, sampleThreeBusGrid_load_eq, sampleThreeBusGrid_lineCap_eq,
        sampleForecast_eq, sampleDispatch_g_eq, sampleDispatch_beta_eq]

private lemma threeBus_dirac_mem :
    let zStar : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 sampleForecast
    let pt : JointSpace (Fin 2) := WithLp.toLp 1 (zStar, WithLp.toLp 1 sampleWindError)
    Measure.dirac pt ∈ opfAmbiguitySet sampleThreeBusGrid zStar zStar threeBusTrainSample
      (1 / 2) 1 := by
  intro zStar pt
  have hpt_mem : pt ∈ contextEvent (WithLp.ofLp zStar) (WithLp.ofLp zStar)
      sampleThreeBusGrid.windCap := by
    rw [mem_contextEvent_iff, mem_condWindSupport_iff]
    refine ⟨rfl, fun m ↦ ?_⟩
    fin_cases m <;> norm_num [pt, zStar, sampleForecast_eq, sampleWindError_eq,
      sampleThreeBusGrid_windCap_eq, PiLp.toLp_apply]
  rw [mem_opfAmbiguitySet_iff]
  refine ⟨by norm_num, inferInstance, ?_, Measure.dirac (threeBusTrainSample 0), ?_, ?_⟩
  · rw [Measure.dirac_apply' _ (isClosed_contextEvent _ _ _).measurableSet.compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hpt_mem)]
  · rw [mem_opfTrimmingSet_iff]
    refine ⟨![1, 0], ⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_two]
    · rw [finiteProbMeasure_def, Fin.sum_univ_two]; simp
  · rw [opfWassersteinDist_def, TauCeti.wassersteinEDist_dirac_dirac (by simp),
      ENNReal.ofReal_one, edist_dist, jointSpace_dist_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, threeBusTrainSample_zero_fst,
      threeBusTrainSample_zero_snd, pt, zStar, WithLp.toLp_fst, WithLp.toLp_snd,
      PiLp.toLp_apply, sampleForecast_eq, sampleWindError_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num

private lemma threeBus_opfJointLoss_sampleWindError :
    opfJointLoss sampleThreeBusGrid (WithLp.toLp 1 sampleForecast) sampleDispatch
      (WithLp.toLp 1 sampleWindError) = -10 := by
  rw [opfJointLoss_def]
  refine le_antisymm (Finset.sup'_le _ _ fun idx _ ↦ ?_) ?_
  · rcases idx with ⟨s, j | l⟩
    · fin_cases s <;> fin_cases j <;>
        norm_num [opfAffineCoeff_apply, opfAffineConst_apply, dotProduct, Fin.sum_univ_two,
          sampleWindError_eq, sampleDispatch_beta_eq, sampleDispatch_rDown_eq,
          sampleDispatch_rUp_eq]
    · fin_cases s <;> fin_cases l <;>
        norm_num [opfAffineCoeff_apply, opfAffineConst_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Fin.sum_univ_three, sampleWindError_eq,
          sampleThreeBusGrid_ptdfGen_eq, sampleThreeBusGrid_ptdfWind_eq,
          sampleThreeBusGrid_ptdfBus_eq, sampleThreeBusGrid_load_eq,
          sampleThreeBusGrid_lineCap_eq, sampleForecast_eq, sampleDispatch_g_eq,
          sampleDispatch_beta_eq]
  · have h11 : dotProduct (opfAffineCoeff sampleThreeBusGrid sampleDispatch (1, Sum.inr 1))
        (WithLp.ofLp (WithLp.toLp 1 sampleWindError)) +
        opfAffineConst sampleThreeBusGrid (WithLp.ofLp (WithLp.toLp 1 sampleForecast))
          sampleDispatch (1, Sum.inr 1) = -10 := by
      norm_num [opfAffineCoeff_apply, opfAffineConst_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_three, sampleWindError_eq,
        sampleThreeBusGrid_ptdfGen_eq, sampleThreeBusGrid_ptdfWind_eq,
        sampleThreeBusGrid_ptdfBus_eq, sampleThreeBusGrid_load_eq,
        sampleThreeBusGrid_lineCap_eq, sampleForecast_eq, sampleDispatch_g_eq,
        sampleDispatch_beta_eq]
    exact h11.symm.le.trans (Finset.le_sup' (f := fun k : Fin 2 × (Fin 2 ⊕ Fin 2) ↦
        dotProduct (opfAffineCoeff sampleThreeBusGrid sampleDispatch k)
          (WithLp.ofLp (WithLp.toLp 1 sampleWindError)) +
        opfAffineConst sampleThreeBusGrid (WithLp.ofLp (WithLp.toLp 1 sampleForecast))
          sampleDispatch k)
      (Finset.mem_univ (1, Sum.inr 1)))

/-- **Positive CVaR dual LP three-bus witness**: on `sampleThreeBusGrid` with `sampleDispatch`
and `threeBusTrainSample` at `α = 1 / 2`, `ρ = 1`, `ε = 1 / 10`, the explicit dual tuple
`τ = -10`, `λ₂ = 1`, `θ₂ = -1`, `μ = 0`, `γ_{ik} = -a_{1k}`, `v_{ik} = 0` satisfies
`IsOPFCVaRDualFeasible`, attains `opfCVaRDualObj = -10 ≤ 0`, certifies `IsOPFCVaRFeasible`, and
matches `opfWorstCaseCVaR = -10`. -/
theorem isOPFCVaRDualFeasible_threeBus_witness :
    let zStar : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 sampleForecast
    let gamma : Fin 2 → Option (Fin 2 × (Fin 2 ⊕ Fin 2)) → Fin 2 → ℝ :=
      fun _ k ↦ -Option.elim k 0 (opfAffineCoeff sampleThreeBusGrid sampleDispatch)
    let v : Fin 2 → Option (Fin 2 × (Fin 2 ⊕ Fin 2)) → Fin 2 → ℝ := fun _ _ ↦ 0
    IsOPFCVaRDualFeasible sampleThreeBusGrid sampleDispatch zStar zStar threeBusTrainSample
        (-10) 1 (-1) 0 gamma v ∧
      opfCVaRDualObj 2 (1 / 2) 1 (1 / 10) (-10) 1 (-1) 0 = -10 ∧
      opfCVaRDualObj 2 (1 / 2) 1 (1 / 10) (-10) 1 (-1) 0 ≤ 0 ∧
      IsOPFCVaRFeasible sampleThreeBusGrid sampleDispatch zStar zStar threeBusTrainSample
        (1 / 2) 1 (1 / 10) ∧
      opfWorstCaseCVaR sampleThreeBusGrid sampleDispatch zStar zStar threeBusTrainSample
        (1 / 2) 1 (1 / 10) = -10 := by
  intro zStar gamma v
  have hnorm0 : ‖zStar - (threeBusTrainSample 0).fst‖ = 1 := by
    rw [threeBusTrainSample_zero_fst, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    norm_num [zStar, sampleForecast_eq, PiLp.toLp_apply]
  have hnorm1 : ‖zStar - (threeBusTrainSample 1).fst‖ = 20 := by
    rw [threeBusTrainSample_one_fst, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    norm_num [zStar, sampleForecast_eq, PiLp.toLp_apply]
  have hfeas : IsOPFCVaRDualFeasible sampleThreeBusGrid sampleDispatch zStar zStar
      threeBusTrainSample (-10) 1 (-1) 0 gamma v := by
    rw [isOPFCVaRDualFeasible_iff_closedForm isPhysicalGrid_sampleThreeBusGrid]
    refine ⟨by norm_num, fun _ ↦ le_rfl, fun i k ↦ ?_,
      fun _ _ _ ↦ by simp [gamma, v], fun _ k m ↦ threeBus_opfAffineCoeff_norm_le_one k m⟩
    have hzero_sum : ∑ m : Fin 2, ((sampleThreeBusGrid.windCap m - (WithLp.ofLp zStar) m) *
          max (v i k m) 0 + (WithLp.ofLp zStar) m * max (-v i k m) 0) = 0 := by
      simp [v]
    rw [hzero_sum, add_zero]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.zero_apply]
    · have h0 := threeBus_opfAffine_eval_zero k
      rw [hnorm0]
      simp only [gamma, zStar] at h0 ⊢
      linarith
    · have h1 := threeBus_opfAffine_eval_one k
      rw [hnorm1]
      simp only [gamma, zStar] at h1 ⊢
      linarith
  have hobj : opfCVaRDualObj 2 (1 / 2) 1 (1 / 10) (-10) 1 (-1) 0 = -10 := by
    simp only [opfCVaRDualObj_apply, Pi.zero_apply, Finset.sum_const_zero]
    norm_num
  have hobj_le : opfCVaRDualObj 2 (1 / 2) 1 (1 / 10) (-10) 1 (-1) 0 ≤ 0 := by linarith
  have hbudget : opfMinTransportBudget sampleThreeBusGrid zStar zStar threeBusTrainSample (1 / 2) ≤
      1 := by
    rw [opfMinTransportBudget_threeBus_witness]
  have hcvar_feas : IsOPFCVaRFeasible sampleThreeBusGrid sampleDispatch zStar zStar
      threeBusTrainSample (1 / 2) 1 (1 / 10) :=
    (isOPFCVaRFeasible_iff_exists_dual_le_zero (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) isPhysicalGrid_sampleThreeBusGrid sampleDispatch zStar zStar
      threeBusTrainSample hbudget).mpr ⟨-10, 1, -1, 0, gamma, v, hfeas, hobj_le⟩
  have hcvar_le : opfWorstCaseCVaR sampleThreeBusGrid sampleDispatch zStar zStar
      threeBusTrainSample (1 / 2) 1 (1 / 10) ≤ -10 := by
    obtain ⟨_, _, _, _, _, _, _, hLeast, hEq⟩ :=
      exists_isLeast_opfCVaRDualObj (ε := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) isPhysicalGrid_sampleThreeBusGrid sampleDispatch zStar zStar
        threeBusTrainSample hbudget
    rw [hEq]
    exact (hLeast.2 ⟨-10, 1, -1, 0, gamma, v, hfeas, rfl⟩).trans_eq hobj
  let pt : JointSpace (Fin 2) := WithLp.toLp 1 (zStar, WithLp.toLp 1 sampleWindError)
  have hpt_ae : ∀ᵐ p ∂Measure.dirac pt, p = pt :=
    (MeasureTheory.ae_dirac_iff (isClosed_eq continuous_id continuous_const).measurableSet).mpr rfl
  have hae : (fun p : JointSpace (Fin 2) ↦
      opfJointLoss sampleThreeBusGrid zStar sampleDispatch p.snd) =ᵐ[Measure.dirac pt]
      fun _ ↦ -10 := by
    filter_upwards [hpt_ae] with p hp
    rw [hp]
    exact threeBus_opfJointLoss_sampleWindError
  have hdirac_cvar : ProbabilityTheory.rvExpectedShortfall (Measure.dirac pt) (1 - 1 / 10)
      (fun p : JointSpace (Fin 2) ↦ opfJointLoss sampleThreeBusGrid zStar sampleDispatch p.snd) =
      -10 := by
    rw [ProbabilityTheory.rvExpectedShortfall_congr_ae hae,
      ProbabilityTheory.rvExpectedShortfall_const (by constructor <;> norm_num)]
  have hcvar_ge : -10 ≤ opfWorstCaseCVaR sampleThreeBusGrid sampleDispatch zStar zStar
      threeBusTrainSample (1 / 2) 1 (1 / 10) := by
    rw [opfWorstCaseCVaR_def, ← hdirac_cvar]
    exact le_csSup (bddAbove_opfWorstCaseCVaR sampleThreeBusGrid sampleDispatch zStar zStar
      threeBusTrainSample (1 / 2) 1 (by norm_num) (by norm_num))
      ⟨Measure.dirac pt, threeBus_dirac_mem, rfl⟩
  exact ⟨hfeas, hobj, hobj_le, hcvar_feas, le_antisymm hcvar_le hcvar_ge⟩

/-- **Negative CVaR dual infeasibility witness**: `threeBusShrunkDispatch` fails
`IsOPFCVaRFeasible` at `α = 1 / 2`, `ρ = 1`, `ε = 1 / 10`, and admits no CVaR dual feasible
certificate with `opfCVaRDualObj ≤ 0`. -/
theorem not_isOPFCVaRFeasible_threeBus_shrunk_witness :
    let zStar : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 sampleForecast
    ¬ IsOPFCVaRFeasible sampleThreeBusGrid threeBusShrunkDispatch zStar zStar threeBusTrainSample
        (1 / 2) 1 (1 / 10) ∧
      ¬ ∃ (τ lam2 θ2 : ℝ) (mu : Fin 2 → ℝ)
          (gamma v : Fin 2 → Option (Fin 2 × (Fin 2 ⊕ Fin 2)) → Fin 2 → ℝ),
        IsOPFCVaRDualFeasible sampleThreeBusGrid threeBusShrunkDispatch zStar zStar
          threeBusTrainSample τ lam2 θ2 mu gamma v ∧
          opfCVaRDualObj 2 (1 / 2) 1 (1 / 10) τ lam2 θ2 mu ≤ 0 := by
  intro zStar
  obtain ⟨hdet, hnot⟩ := not_isDRCCOPFFeasible_threeBus_shrunk_witness
  rw [opfMinTransportBudget_threeBus_witness] at hnot
  have hnot_cvar : ¬ IsOPFCVaRFeasible sampleThreeBusGrid threeBusShrunkDispatch zStar zStar
      threeBusTrainSample (1 / 2) 1 (1 / 10) := fun hcvar ↦
    hnot (isDRCCOPFFeasible_of_isOPFCVaRFeasible (by norm_num) (by norm_num) hdet hcvar)
  have hbudget : opfMinTransportBudget sampleThreeBusGrid zStar zStar threeBusTrainSample (1 / 2) ≤
      1 := by
    rw [opfMinTransportBudget_threeBus_witness]
  refine ⟨hnot_cvar, ?_⟩
  rwa [← isOPFCVaRFeasible_iff_exists_dual_le_zero (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) isPhysicalGrid_sampleThreeBusGrid threeBusShrunkDispatch zStar zStar
    threeBusTrainSample hbudget]

end Witness

end Papers.arxiv_2109_07896.DCOPF
