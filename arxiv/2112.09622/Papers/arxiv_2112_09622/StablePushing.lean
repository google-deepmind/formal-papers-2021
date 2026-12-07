module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Hennings, Milena Petkovic, Tom
   Streubel, "On the Numerical Treatment of Interlaced Target Values -- Modeling, Optimization
   and Simulation of Regulating Valves in Gas Networks", arXiv:2112.09622,
   https://arxiv.org/abs/2112.09622. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2112_09622.TargetValues

/-!
# Basic Regulator MILP Model and Perfect-Control State Characterization

Formalizes the four-mode basic regulator MILP model with Big-M indicator reformulations, continuous
monotone opening-degree response curves, perfect-control adjustment, and the regulator state
characterization theorem together with the concrete check-valve (`p_ℓ < p_r`) counterexample and
admissible response-curve witnesses.

## Main declarations

- **Indicator Big-M & basic regulator MILP**: `indicatorBigM`, `indicator_one_le_iff_bigM`,
  `indicator_zero_le_iff_bigM`, `BasicRegulatorPoint`, `BasicRegulatorPoint.ofMode`,
  `IsBasicRegulatorFeasible`, `IsBasicRegulatorFeasible.{isPhysical, eq_one_cases, of_mode}`,
  `IsBasicRegulatorFeasible.pRight_le_pLeft_of_active_or_open`,
  `IsBasicRegulatorFeasible.pLeft_le_pRight_of_open_or_cv`,
  `IsBasicRegulatorFeasible.pLeft_eq_pRight_of_open`,
  `IsBasicRegulatorFeasible.flow_eq_zero_of_closed_or_cv`.
- **Response curves & state characterization**: `RegulatorResponse`,
  `RegulatorResponse.{IsContinuousMonotone, HasBoundaryModes, IsAdmissible}`,
  `RegulatorResponse.IsAdmissible.isNotCheckValveClosed`,
  `isTVSatisfied_preserved_of_same_direction`, `IsPerfectlyAdjusted`,
  `regulatorStateCharacterization_of_not_checkValve`,
  `regulatorStateCharacterization_modes_of_not_checkValve`,
  `regulatorStateCharacterization_lt_counterexample`, `regulatorStateCharacterization_witnesses`.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2112.09622v1`, 2021-12-17):
- Section 5 (lines 505--511): indicator-constraint Big-M reformulation (`indicatorBigM`,
  `indicator_one_le_iff_bigM`, `indicator_zero_le_iff_bigM`).
- Section 5.1 (Equations `(14a)`–`(14e)`, lines 512--531): `BasicRegulatorPoint` and
  `IsBasicRegulatorFeasible`.
- Section 5.2 (Assumption 5.1, Theorem 5.3, lines 532--573): `IsPerfectlyAdjusted` and
  `regulatorStateCharacterization_of_not_checkValve`.

## Formalization Notes

- In `main_arxiv.tex` line 551, Theorem 5.3 writes *"not closed due to its check valve, i.e.,
  `p_ℓ < p_r`"*, reversing the inequality from Section 3.3 (`p_ℓ ≥ p_r`, line 421). Under
  `p_ℓ < p_r`, the check valve closes the regulator (`q = 0`) independently of target values and
  all three conclusions fail simultaneously (`regulatorStateCharacterization_lt_counterexample`).
-/

public section

namespace Papers.arxiv_2112_09622

/-! ### Basic regulator MILP model -/

section BasicRegulatorModel

/-- Exact Big-M upper bound `∑_j max(a_j lb_j, a_j ub_j) - a₀` on `a^T x - a₀` over a box
`x_j ∈ [lb_j, ub_j]`. -/
def indicatorBigM {ι : Type*} [Fintype ι] (a lb ub : ι → ℝ) (a₀ : ℝ) : ℝ :=
  (∑ j : ι, max (a j * lb j) (a j * ub j)) - a₀

/-- Unfolding lemma for `indicatorBigM`. -/
lemma indicatorBigM_def {ι : Type*} [Fintype ι] (a lb ub : ι → ℝ) (a₀ : ℝ) :
    indicatorBigM a lb ub a₀ = (∑ j : ι, max (a j * lb j) (a j * ub j)) - a₀ := by rfl

private lemma sum_mul_sub_le_indicatorBigM {ι : Type*} [Fintype ι] {a lb ub x : ι → ℝ} {a₀ : ℝ}
    (hx : ∀ j, x j ∈ Set.Icc (lb j) (ub j)) :
    (∑ j : ι, a j * x j) - a₀ ≤ indicatorBigM a lb ub a₀ := by
  rw [indicatorBigM_def]
  refine sub_le_sub_right (Finset.sum_le_sum fun j _ ↦ ?_) a₀
  rcases le_total 0 (a j) with ha | ha
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_left (hx j).2 ha)
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_left (hx j).1 ha)

/-- Linear Big-M reformulation of the indicator constraint `y = 1 → a^T x ≤ a₀` for a binary
variable `y ∈ {0, 1}` and box-bounded variables `x_j ∈ [lb_j, ub_j]`. -/
theorem indicator_one_le_iff_bigM {ι : Type*} [Fintype ι] {y a₀ : ℝ} {a lb ub x : ι → ℝ}
    (hy : Optimization.IsBinary y) (hx : ∀ j, x j ∈ Set.Icc (lb j) (ub j)) :
    (y = 1 → ∑ j : ι, a j * x j ≤ a₀) ↔
      (∑ j : ι, a j * x j) - a₀ ≤ indicatorBigM a lb ub a₀ * (1 - y) := by
  have hM := sum_mul_sub_le_indicatorBigM (a₀ := a₀) (a := a) hx
  rcases (Optimization.isBinary_iff y).mp hy with rfl | rfl
  · exact ⟨fun _ ↦ by simpa using hM, fun _ h ↦ by norm_num at h⟩
  · exact ⟨fun h ↦ by linarith [h rfl], fun h _ ↦ by linarith⟩

/-- Linear Big-M reformulation of the indicator constraint `y = 0 → a^T x ≤ a₀` for a binary
variable `y ∈ {0, 1}` and box-bounded variables `x_j ∈ [lb_j, ub_j]`. -/
theorem indicator_zero_le_iff_bigM {ι : Type*} [Fintype ι] {y a₀ : ℝ} {a lb ub x : ι → ℝ}
    (hy : Optimization.IsBinary y) (hx : ∀ j, x j ∈ Set.Icc (lb j) (ub j)) :
    (y = 0 → ∑ j : ι, a j * x j ≤ a₀) ↔
      (∑ j : ι, a j * x j) - a₀ ≤ indicatorBigM a lb ub a₀ * y := by
  have hM := sum_mul_sub_le_indicatorBigM (a₀ := a₀) (a := a) hx
  rcases (Optimization.isBinary_iff y).mp hy with rfl | rfl
  · exact ⟨fun h ↦ by linarith [h rfl], fun h _ ↦ by linarith⟩
  · exact ⟨fun _ ↦ by simpa using hM, fun _ h ↦ by norm_num at h⟩

/-- Operation point and binary mode indicator variables for the four-mode MILP regulator. -/
@[ext]
structure BasicRegulatorPoint where
  /-- Binary mode indicator for active mode (`m_ac`). -/
  mAc : ℝ
  /-- Binary mode indicator for open mode (`m_op`). -/
  mOp : ℝ
  /-- Binary mode indicator for closed mode (`m_cl`). -/
  mCl : ℝ
  /-- Binary mode indicator for check-valve-closed mode (`m_cvcl`). -/
  mCv : ℝ
  /-- Local operation point `(p_ℓ, p_r, q)` of the regulator. -/
  state : OperationPoint

namespace BasicRegulatorPoint
/-- Canonical `BasicRegulatorPoint` induced by a discrete `RegulatorMode` and state `s`. -/
@[expose] def ofMode (m : RegulatorMode) (s : OperationPoint) : BasicRegulatorPoint :=
  ⟨m.indicator .active, m.indicator .open, m.indicator .closed,
    m.indicator .checkValveClosed, s⟩
/-- Unfolding lemma for `BasicRegulatorPoint.ofMode`. -/
lemma ofMode_def (m : RegulatorMode) (s : OperationPoint) :
    ofMode m s = ⟨m.indicator .active, m.indicator .open, m.indicator .closed,
      m.indicator .checkValveClosed, s⟩ := by rfl
@[simp, grind =] lemma ofMode_mAc (m : RegulatorMode) (s : OperationPoint) :
    (ofMode m s).mAc = m.indicator .active := by rfl
@[simp, grind =] lemma ofMode_mOp (m : RegulatorMode) (s : OperationPoint) :
    (ofMode m s).mOp = m.indicator .open := by rfl
@[simp, grind =] lemma ofMode_mCl (m : RegulatorMode) (s : OperationPoint) :
    (ofMode m s).mCl = m.indicator .closed := by rfl
@[simp, grind =] lemma ofMode_mCv (m : RegulatorMode) (s : OperationPoint) :
    (ofMode m s).mCv = m.indicator .checkValveClosed := by rfl
@[simp, grind =] lemma ofMode_state (m : RegulatorMode) (s : OperationPoint) :
    (ofMode m s).state = s := by rfl
end BasicRegulatorPoint

/-- Feasibility of a basic four-mode regulator assignment `v` under binary mode indicators, mode
exclusivity, and indicator-coupled pressure and flow inequalities. -/
def IsBasicRegulatorFeasible (v : BasicRegulatorPoint) : Prop :=
  0 ≤ v.state.pLeft ∧ 0 ≤ v.state.pRight ∧
    Optimization.IsBinary v.mAc ∧ Optimization.IsBinary v.mOp ∧
    Optimization.IsBinary v.mCl ∧ Optimization.IsBinary v.mCv ∧
    v.mAc + v.mOp + v.mCl + v.mCv = 1 ∧
    (v.mOp + v.mCv = 1 → v.state.pLeft ≤ v.state.pRight) ∧
    (v.mAc + v.mOp = 1 → v.state.pLeft ≥ v.state.pRight) ∧
    (v.mCl + v.mCv = 1 → v.state.flow ≤ 0) ∧ 0 ≤ v.state.flow

/-- Unfolding lemma for `IsBasicRegulatorFeasible`. -/
lemma isBasicRegulatorFeasible_def (v : BasicRegulatorPoint) :
    IsBasicRegulatorFeasible v = (0 ≤ v.state.pLeft ∧ 0 ≤ v.state.pRight ∧
      Optimization.IsBinary v.mAc ∧ Optimization.IsBinary v.mOp ∧ Optimization.IsBinary v.mCl ∧
      Optimization.IsBinary v.mCv ∧ v.mAc + v.mOp + v.mCl + v.mCv = 1 ∧
      (v.mOp + v.mCv = 1 → v.state.pLeft ≤ v.state.pRight) ∧
      (v.mAc + v.mOp = 1 → v.state.pLeft ≥ v.state.pRight) ∧
      (v.mCl + v.mCv = 1 → v.state.flow ≤ 0) ∧ 0 ≤ v.state.flow) := by rfl

@[simp, grind =]
lemma isBasicRegulatorFeasible_iff (v : BasicRegulatorPoint) :
    IsBasicRegulatorFeasible v ↔ 0 ≤ v.state.pLeft ∧ 0 ≤ v.state.pRight ∧
      Optimization.IsBinary v.mAc ∧ Optimization.IsBinary v.mOp ∧ Optimization.IsBinary v.mCl ∧
      Optimization.IsBinary v.mCv ∧ v.mAc + v.mOp + v.mCl + v.mCv = 1 ∧
      (v.mOp + v.mCv = 1 → v.state.pLeft ≤ v.state.pRight) ∧
      (v.mAc + v.mOp = 1 → v.state.pLeft ≥ v.state.pRight) ∧
      (v.mCl + v.mCv = 1 → v.state.flow ≤ 0) ∧ 0 ≤ v.state.flow := by rfl

/-- Any feasible basic regulator assignment has a physical operation point. -/
theorem IsBasicRegulatorFeasible.isPhysical {v : BasicRegulatorPoint}
    (hv : IsBasicRegulatorFeasible v) : v.state.IsPhysical := by
  rw [isBasicRegulatorFeasible_iff] at hv
  exact (OperationPoint.isPhysical_iff _).mpr ⟨hv.1, hv.2.1, hv.2.2.2.2.2.2.2.2.2.2⟩

/-- In any feasible basic regulator assignment, exactly one of the four mode variables equals `1`
and the remaining three equal `0`. -/
theorem IsBasicRegulatorFeasible.eq_one_cases {v : BasicRegulatorPoint}
    (hv : IsBasicRegulatorFeasible v) :
    (v.mAc = 1 ∧ v.mOp = 0 ∧ v.mCl = 0 ∧ v.mCv = 0) ∨
    (v.mAc = 0 ∧ v.mOp = 1 ∧ v.mCl = 0 ∧ v.mCv = 0) ∨
    (v.mAc = 0 ∧ v.mOp = 0 ∧ v.mCl = 1 ∧ v.mCv = 0) ∨
    (v.mAc = 0 ∧ v.mOp = 0 ∧ v.mCl = 0 ∧ v.mCv = 1) := by
  rw [isBasicRegulatorFeasible_iff] at hv
  rcases hv with ⟨_, _, hAc, hOp, hCl, hCv, hSum, _⟩
  rw [Optimization.isBinary_iff] at hAc hOp hCl hCv
  rcases hAc with hAc | hAc <;> rcases hOp with hOp | hOp <;>
    rcases hCl with hCl | hCl <;> rcases hCv with hCv | hCv <;>
    simp only [hAc, hOp, hCl, hCv] at hSum <;>
    first | (exfalso; linarith) | simp [hAc, hOp, hCl, hCv]

/-- A physical operation point `s` and discrete mode `m` satisfying the mode-specific pressure and
flow conditions induce a feasible `BasicRegulatorPoint` via `BasicRegulatorPoint.ofMode m s`. -/
theorem IsBasicRegulatorFeasible.of_mode {m : RegulatorMode} {s : OperationPoint}
    (hs : s.IsPhysical)
    (hAc : m = .active → s.pRight ≤ s.pLeft) (hOp : m = .open → s.pLeft = s.pRight)
    (hCl : m = .closed → s.flow = 0)
    (hCv : m = .checkValveClosed → s.pLeft ≤ s.pRight ∧ s.flow = 0) :
    IsBasicRegulatorFeasible (BasicRegulatorPoint.ofMode m s) := by
  rw [OperationPoint.isPhysical_iff] at hs; rw [isBasicRegulatorFeasible_iff]
  refine ⟨hs.1, hs.2.1, RegulatorMode.isBinary_indicator m .active,
    RegulatorMode.isBinary_indicator m .open, RegulatorMode.isBinary_indicator m .closed,
    RegulatorMode.isBinary_indicator m .checkValveClosed, m.indicator_sum_eq_one,
    ?_, ?_, ?_, hs.2.2⟩
  · intro h; cases m
    · simp at h
    · exact (hOp rfl).le
    · simp at h
    · exact (hCv rfl).1
  · intro h; cases m
    · exact hAc rfl
    · exact (hOp rfl).ge
    · simp at h
    · simp at h
  · intro h; cases m
    · simp at h
    · simp at h
    · exact (hCl rfl).le
    · exact (hCv rfl).2.le

/-- In active or open mode (`mAc = 1 ∨ mOp = 1`), `p_r ≤ p_ℓ`. -/
theorem IsBasicRegulatorFeasible.pRight_le_pLeft_of_active_or_open {v : BasicRegulatorPoint}
    (hv : IsBasicRegulatorFeasible v) (h : v.mAc = 1 ∨ v.mOp = 1) :
    v.state.pRight ≤ v.state.pLeft := by
  rcases hv.eq_one_cases with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ |
    ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ <;>
    [exact ((isBasicRegulatorFeasible_iff v).mp hv).2.2.2.2.2.2.2.2.1 (by linarith);
     exact ((isBasicRegulatorFeasible_iff v).mp hv).2.2.2.2.2.2.2.2.1 (by linarith);
     (rcases h with hAc | hOp <;> linarith); (rcases h with hAc | hOp <;> linarith)]

/-- In open or check-valve-closed mode (`mOp = 1 ∨ mCv = 1`), `p_ℓ ≤ p_r`. -/
theorem IsBasicRegulatorFeasible.pLeft_le_pRight_of_open_or_cv {v : BasicRegulatorPoint}
    (hv : IsBasicRegulatorFeasible v) (h : v.mOp = 1 ∨ v.mCv = 1) :
    v.state.pLeft ≤ v.state.pRight := by
  rcases hv.eq_one_cases with ⟨_, h2, _, h4⟩ | ⟨_, h2, _, h4⟩ |
    ⟨_, h2, _, h4⟩ | ⟨_, h2, _, h4⟩ <;>
    [(rcases h with hOp | hCv <;> linarith);
     exact ((isBasicRegulatorFeasible_iff v).mp hv).2.2.2.2.2.2.2.1 (by linarith);
     (rcases h with hOp | hCv <;> linarith);
     exact ((isBasicRegulatorFeasible_iff v).mp hv).2.2.2.2.2.2.2.1 (by linarith)]

/-- In open mode (`mOp = 1`), the left and right pressures coincide (`p_ℓ = p_r`). -/
theorem IsBasicRegulatorFeasible.pLeft_eq_pRight_of_open {v : BasicRegulatorPoint}
    (hv : IsBasicRegulatorFeasible v) (hOp : v.mOp = 1) :
    v.state.pLeft = v.state.pRight :=
  le_antisymm (hv.pLeft_le_pRight_of_open_or_cv (Or.inl hOp))
    (hv.pRight_le_pLeft_of_active_or_open (Or.inr hOp))

/-- In closed or check-valve-closed mode (`mCl = 1 ∨ mCv = 1`), the mass flow vanishes (`q = 0`). -/
theorem IsBasicRegulatorFeasible.flow_eq_zero_of_closed_or_cv {v : BasicRegulatorPoint}
    (hv : IsBasicRegulatorFeasible v) (h : v.mCl = 1 ∨ v.mCv = 1) :
    v.state.flow = 0 := by
  have hle : v.state.flow ≤ 0 := by
    rcases hv.eq_one_cases with ⟨_, _, h3, h4⟩ | ⟨_, _, h3, h4⟩ |
      ⟨_, _, h3, h4⟩ | ⟨_, _, h3, h4⟩ <;>
      [(rcases h with hCl | hCv <;> linarith); (rcases h with hCl | hCv <;> linarith);
       exact ((isBasicRegulatorFeasible_iff v).mp hv).2.2.2.2.2.2.2.2.2.1 (by linarith);
       exact ((isBasicRegulatorFeasible_iff v).mp hv).2.2.2.2.2.2.2.2.2.1 (by linarith)]
  exact le_antisymm hle ((isBasicRegulatorFeasible_iff v).mp hv).2.2.2.2.2.2.2.2.2.2

end BasicRegulatorModel

/-! ### Response curves, perfect control, and state characterization -/

section RegulatorStateCharacterization

/-- Regulator operation point parameterized by opening degree `o ∈ [0, 1]`. -/
@[ext]
structure RegulatorResponse where
  /-- Mapping from opening degree `o` to local regulator state `(p_ℓ(o), p_r(o), q(o))`. -/
  curve : ℝ → OperationPoint

namespace RegulatorResponse

/-- Continuity, physical nonnegativity, and directional monotonicity of a response curve on
`[0, 1]`: `p_ℓ` is nonincreasing while `p_r` and `q` are nondecreasing in `o`. -/
def IsContinuousMonotone (R : RegulatorResponse) : Prop :=
  ContinuousOn (fun o ↦ (R.curve o).pLeft) (Set.Icc 0 1) ∧
    ContinuousOn (fun o ↦ (R.curve o).pRight) (Set.Icc 0 1) ∧
    ContinuousOn (fun o ↦ (R.curve o).flow) (Set.Icc 0 1) ∧
    (∀ o ∈ Set.Icc 0 1, (R.curve o).IsPhysical) ∧
    (∀ ⦃o₁ o₂ : ℝ⦄, 0 ≤ o₁ → o₁ ≤ o₂ → o₂ ≤ 1 →
      (R.curve o₂).pLeft ≤ (R.curve o₁).pLeft ∧
      (R.curve o₁).pRight ≤ (R.curve o₂).pRight ∧ (R.curve o₁).flow ≤ (R.curve o₂).flow)

/-- Unfolding lemma for `RegulatorResponse.IsContinuousMonotone`. -/
lemma isContinuousMonotone_def (R : RegulatorResponse) :
    R.IsContinuousMonotone = (ContinuousOn (fun o ↦ (R.curve o).pLeft) (Set.Icc 0 1) ∧
      ContinuousOn (fun o ↦ (R.curve o).pRight) (Set.Icc 0 1) ∧
      ContinuousOn (fun o ↦ (R.curve o).flow) (Set.Icc 0 1) ∧
      (∀ o ∈ Set.Icc 0 1, (R.curve o).IsPhysical) ∧
      (∀ ⦃o₁ o₂ : ℝ⦄, 0 ≤ o₁ → o₁ ≤ o₂ → o₂ ≤ 1 → (R.curve o₂).pLeft ≤ (R.curve o₁).pLeft ∧
        (R.curve o₁).pRight ≤ (R.curve o₂).pRight ∧
        (R.curve o₁).flow ≤ (R.curve o₂).flow)) := by rfl

@[simp, grind =]
lemma isContinuousMonotone_iff (R : RegulatorResponse) :
    R.IsContinuousMonotone ↔ ContinuousOn (fun o ↦ (R.curve o).pLeft) (Set.Icc 0 1) ∧
      ContinuousOn (fun o ↦ (R.curve o).pRight) (Set.Icc 0 1) ∧
      ContinuousOn (fun o ↦ (R.curve o).flow) (Set.Icc 0 1) ∧
      (∀ o ∈ Set.Icc 0 1, (R.curve o).IsPhysical) ∧
      (∀ ⦃o₁ o₂ : ℝ⦄, 0 ≤ o₁ → o₁ ≤ o₂ → o₂ ≤ 1 → (R.curve o₂).pLeft ≤ (R.curve o₁).pLeft ∧
        (R.curve o₁).pRight ≤ (R.curve o₂).pRight ∧
        (R.curve o₁).flow ≤ (R.curve o₂).flow) := Iff.rfl

/-- Boundary mode conditions for a response curve: fully open at `o = 1` (`p_ℓ = p_r`) and fully
closed at `o = 0` (`q = 0`). -/
def HasBoundaryModes (R : RegulatorResponse) : Prop :=
  (R.curve 1).pLeft = (R.curve 1).pRight ∧ (R.curve 0).flow = 0

/-- Unfolding lemma for `RegulatorResponse.HasBoundaryModes`. -/
lemma hasBoundaryModes_def (R : RegulatorResponse) :
    R.HasBoundaryModes = ((R.curve 1).pLeft = (R.curve 1).pRight ∧ (R.curve 0).flow = 0) := by rfl

@[simp, grind =]
lemma hasBoundaryModes_iff (R : RegulatorResponse) :
    R.HasBoundaryModes ↔ (R.curve 1).pLeft = (R.curve 1).pRight ∧ (R.curve 0).flow = 0 := Iff.rfl

/-- Admissibility of a regulator response curve: continuous, physical, monotone, and attaining open
and closed modes at `o = 1` and `o = 0`. -/
def IsAdmissible (R : RegulatorResponse) : Prop := R.IsContinuousMonotone ∧ R.HasBoundaryModes

/-- Unfolding lemma for `RegulatorResponse.IsAdmissible`. -/
lemma isAdmissible_def (R : RegulatorResponse) :
    R.IsAdmissible = (R.IsContinuousMonotone ∧ R.HasBoundaryModes) := by rfl

@[simp, grind =]
lemma isAdmissible_iff (R : RegulatorResponse) :
    R.IsAdmissible ↔ R.IsContinuousMonotone ∧ R.HasBoundaryModes := Iff.rfl

/-- Every state along an admissible response curve on `[0, 1]` satisfies `p_r ≤ p_ℓ`. -/
theorem IsAdmissible.isNotCheckValveClosed {R : RegulatorResponse} (hAdm : R.IsAdmissible)
    {o : ℝ} (ho : o ∈ Set.Icc 0 1) : (R.curve o).IsNotCheckValveClosed := by
  rw [isAdmissible_iff, isContinuousMonotone_iff, hasBoundaryModes_iff] at hAdm
  have hMono := hAdm.1.2.2.2.2 ho.1 ho.2 le_rfl
  rw [OperationPoint.isNotCheckValveClosed_iff]; linarith [hAdm.2.1, hMono.1, hMono.2.1]

end RegulatorResponse

private lemma continuousOn_eval {R : RegulatorResponse} (hCM : R.IsContinuousMonotone)
    (x : TargetValueType) : ContinuousOn (fun o ↦ (R.curve o).eval x) (Set.Icc 0 1) := by
  rw [RegulatorResponse.isContinuousMonotone_iff] at hCM
  cases x <;> simp only [OperationPoint.eval_minPin, OperationPoint.eval_maxPin,
    OperationPoint.eval_minPout, OperationPoint.eval_maxPout, OperationPoint.eval_minQ,
    OperationPoint.eval_maxQ]
  exacts [hCM.1, hCM.2.1, hCM.1, hCM.2.1, hCM.2.2.1, hCM.2.2.1]

private lemma coe_sat {tv : TargetValueType → WithTop ℝ} {s : OperationPoint}
    {x : TargetValueType} {a : ℝ} (htv : tv x = (a : ℝ))
    (hle : if x.isLowerBound then a ≤ s.eval x else s.eval x ≤ a) : IsTVSatisfied tv s x := by
  rw [isTVSatisfied_iff, htv]
  cases hx : x.isLowerBound <;>
    simp only [hx, Bool.false_eq_true, ↓reduceIte] at hle ⊢ <;> exact WithTop.coe_le_coe.mpr hle

private lemma coe_viol {tv : TargetValueType → WithTop ℝ} {s : OperationPoint}
    {x : TargetValueType} {a b : ℝ} (htv : tv x = (a : ℝ)) (hs : s.eval x = b)
    (hlt : if x.isLowerBound then b < a else a < b) : IsTVViolated tv s x := by
  rw [isTVViolated_iff_lt, htv, hs]
  cases hx : x.isLowerBound <;>
    simp only [hx, Bool.false_eq_true, ↓reduceIte] at hlt ⊢ <;> exact WithTop.coe_lt_coe.mpr hlt

private lemma isPushing_minQ_of_others_sat {tv : TargetValueType → WithTop ℝ}
    {s : OperationPoint} (hViol : IsTVViolated tv s .minQ)
    (hSat : ∀ x : TargetValueType, x ≠ .minQ → IsTVSatisfied tv s x) :
    IsPushingTargetValue targetValueFinset tv s .minQ := by
  rw [isPushingTargetValue_iff]
  refine ⟨mem_targetValueFinset .minQ, hViol, fun x _ hxV ↦ ?_⟩
  rcases eq_or_ne x .minQ with rfl | hne
  · exact le_rfl
  · exact absurd (hSat x hne) ((isTVViolated_iff _ _ _).mp hxV)

/-- Moving along a continuous monotone response curve in the control direction `x.direction`
preserves satisfaction of target value `x`. -/
theorem isTVSatisfied_preserved_of_same_direction {R : RegulatorResponse}
    {tv : TargetValueType → WithTop ℝ} {o₀ o : ℝ} {x : TargetValueType}
    (hCM : R.IsContinuousMonotone) (ho₀ : o₀ ∈ Set.Icc 0 1) (ho : o ∈ Set.Icc 0 1)
    (hSat : IsTVSatisfied tv (R.curve o₀) x)
    (hDir : (x.direction = .opening ∧ o₀ ≤ o) ∨ (x.direction = .closing ∧ o ≤ o₀)) :
    IsTVSatisfied tv (R.curve o) x := by
  rw [RegulatorResponse.isContinuousMonotone_iff] at hCM; rw [isTVSatisfied_iff] at hSat ⊢
  cases x
  · rcases hDir with ⟨h, _⟩ | ⟨_, h⟩; { exact absurd h (by decide) }
    simpa using le_trans hSat (WithTop.coe_le_coe.mpr (hCM.2.2.2.2 ho.1 h ho₀.2).1)
  · rcases hDir with ⟨h, _⟩ | ⟨_, h⟩; { exact absurd h (by decide) }
    simpa using le_trans (WithTop.coe_le_coe.mpr (hCM.2.2.2.2 ho.1 h ho₀.2).2.1) hSat
  · rcases hDir with ⟨_, h⟩ | ⟨h, _⟩; swap; { exact absurd h (by decide) }
    simpa using le_trans (WithTop.coe_le_coe.mpr (hCM.2.2.2.2 ho₀.1 h ho.2).1) hSat
  · rcases hDir with ⟨_, h⟩ | ⟨h, _⟩; swap; { exact absurd h (by decide) }
    simpa using le_trans hSat (WithTop.coe_le_coe.mpr (hCM.2.2.2.2 ho₀.1 h ho.2).2.1)
  · rcases hDir with ⟨h, _⟩ | ⟨_, h⟩; { exact absurd h (by decide) }
    simpa using le_trans (WithTop.coe_le_coe.mpr (hCM.2.2.2.2 ho.1 h ho₀.2).2.2) hSat
  · rcases hDir with ⟨_, h⟩ | ⟨h, _⟩; swap; { exact absurd h (by decide) }
    simpa using le_trans hSat (WithTop.coe_le_coe.mpr (hCM.2.2.2.2 ho₀.1 h ho.2).2.2)

/-- Perfect-control adjustment at opening degree `o₀ ∈ [0, 1]`: `pPush` is pushing at
`R.curve o₀`, and whenever the check valve is not closed (`p_r ≤ p_ℓ`), any strict move from `o₀`
in `pPush.direction` violates a target value of strictly higher priority in `existing`. -/
def IsPerfectlyAdjusted (R : RegulatorResponse) (existing : Finset TargetValueType)
    (tv : TargetValueType → WithTop ℝ) (o₀ : ℝ) (pPush : TargetValueType) : Prop :=
  o₀ ∈ Set.Icc 0 1 ∧ IsPushingTargetValue existing tv (R.curve o₀) pPush ∧
    ((R.curve o₀).IsNotCheckValveClosed → pPush.direction = .opening → o₀ < 1 →
      ∀ o ∈ Set.Ioo o₀ 1,
        ∃ x ∈ existing, pPush.priority < x.priority ∧ IsTVViolated tv (R.curve o) x) ∧
    ((R.curve o₀).IsNotCheckValveClosed → pPush.direction = .closing → 0 < o₀ →
      ∀ o ∈ Set.Ioo 0 o₀,
        ∃ x ∈ existing, pPush.priority < x.priority ∧ IsTVViolated tv (R.curve o) x)

/-- Unfolding lemma for `IsPerfectlyAdjusted`. -/
lemma isPerfectlyAdjusted_def (R : RegulatorResponse) (existing : Finset TargetValueType)
    (tv : TargetValueType → WithTop ℝ) (o₀ : ℝ) (pPush : TargetValueType) :
    IsPerfectlyAdjusted R existing tv o₀ pPush = (o₀ ∈ Set.Icc 0 1 ∧
      IsPushingTargetValue existing tv (R.curve o₀) pPush ∧
      ((R.curve o₀).IsNotCheckValveClosed → pPush.direction = .opening → o₀ < 1 →
        ∀ o ∈ Set.Ioo o₀ 1, ∃ x ∈ existing, pPush.priority < x.priority ∧
          IsTVViolated tv (R.curve o) x) ∧
      ((R.curve o₀).IsNotCheckValveClosed → pPush.direction = .closing → 0 < o₀ →
        ∀ o ∈ Set.Ioo 0 o₀, ∃ x ∈ existing, pPush.priority < x.priority ∧
          IsTVViolated tv (R.curve o) x)) := by rfl

@[simp, grind =]
lemma isPerfectlyAdjusted_iff (R : RegulatorResponse) (existing : Finset TargetValueType)
    (tv : TargetValueType → WithTop ℝ) (o₀ : ℝ) (pPush : TargetValueType) :
    IsPerfectlyAdjusted R existing tv o₀ pPush ↔ o₀ ∈ Set.Icc 0 1 ∧
      IsPushingTargetValue existing tv (R.curve o₀) pPush ∧
      ((R.curve o₀).IsNotCheckValveClosed → pPush.direction = .opening → o₀ < 1 →
        ∀ o ∈ Set.Ioo o₀ 1, ∃ x ∈ existing, pPush.priority < x.priority ∧
          IsTVViolated tv (R.curve o) x) ∧
      ((R.curve o₀).IsNotCheckValveClosed → pPush.direction = .closing → 0 < o₀ →
        ∀ o ∈ Set.Ioo 0 o₀, ∃ x ∈ existing, pPush.priority < x.priority ∧
          IsTVViolated tv (R.curve o) x) := Iff.rfl

private lemma div_add_two_bounds {c : ℝ} (hc : 0 < c) (n : ℕ) :
    0 < c / ((n : ℝ) + 2) ∧ c / ((n : ℝ) + 2) < c :=
  ⟨div_pos hc (by positivity),
    div_lt_self hc (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < (n : ℝ) + 2)⟩

private lemma tendsto_div_add_two_zero (c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop
    (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)

private lemma exists_stable_tight_of_tendsto {R : RegulatorResponse}
    {existing : Finset TargetValueType} {tv : TargetValueType → WithTop ℝ}
    {o₀ : ℝ} {pPush : TargetValueType} (hCM : R.IsContinuousMonotone)
    (ho₀ : o₀ ∈ Set.Icc 0 1) (hPush : IsPushingTargetValue existing tv (R.curve o₀) pPush)
    {o : ℕ → ℝ} (hoMem : ∀ n, o n ∈ Set.Icc 0 1)
    (hTend : Filter.Tendsto o Filter.atTop (nhds o₀))
    (hDir : ∀ n, (pPush.direction = .opening ∧ o₀ ≤ o n) ∨
      (pPush.direction = .closing ∧ o n ≤ o₀))
    (hStep : ∀ n, ∃ x ∈ existing, pPush.priority < x.priority ∧ IsTVViolated tv (R.curve (o n)) x) :
    ∃ τ ∈ existing, pPush.priority < τ.priority ∧ τ.direction ≠ pPush.direction ∧
      IsTVTight tv (R.curve o₀) τ := by
  classical
  let x : ℕ → TargetValueType := fun n ↦ (hStep n).choose
  have hxSpec : ∀ n, x n ∈ existing ∧ pPush.priority < (x n).priority ∧
      IsTVViolated tv (R.curve (o n)) (x n) := fun n ↦ (hStep n).choose_spec
  obtain ⟨τ, hInf⟩ := Finite.exists_infinite_fiber x
  obtain ⟨n₀, hn₀⟩ := hInf.nonempty
  have hτMem : τ ∈ existing := hn₀ ▸ (hxSpec n₀).1
  have hτPrio : pPush.priority < τ.priority := hn₀ ▸ (hxSpec n₀).2.1
  have hSat₀ : IsTVSatisfied tv (R.curve o₀) τ :=
    hPush.higher_priority_isTVSatisfied hτMem hτPrio
  have hNeDir : τ.direction ≠ pPush.direction := fun hEqDir ↦ by
    have hSame : (τ.direction = .opening ∧ o₀ ≤ o n₀) ∨
        (τ.direction = .closing ∧ o n₀ ≤ o₀) := by
      rcases hDir n₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hEqDir.trans h1, h2⟩
      · exact Or.inr ⟨hEqDir.trans h1, h2⟩
    exact ((isTVViolated_iff _ _ _).mp (hn₀ ▸ (hxSpec n₀).2.2))
      (isTVSatisfied_preserved_of_same_direction hCM ho₀ (hoMem n₀) hSat₀ hSame)
  refine ⟨τ, hτMem, hτPrio, hNeDir, ?_⟩
  rw [isTVTight_iff]
  cases htv : tv τ with
  | top =>
    cases hlb : τ.isLowerBound
    · have hub : τ.isUpperBound = true := by
        rw [TargetValueType.isUpperBound_eq_not_isLowerBound, hlb]; rfl
      exact absurd (isTVSatisfied_top_of_isUpperBound hub htv)
        ((isTVViolated_iff _ _ _).mp (hn₀ ▸ (hxSpec n₀).2.2))
    · exact absurd hSat₀ ((isTVViolated_iff _ _ _).mp (isTVViolated_top_of_isLowerBound hlb htv))
  | coe r =>
    have hFreq : ∃ᶠ n in Filter.atTop, x n = τ := Filter.frequently_atTop.mpr fun N ↦ by
      by_contra hNo; push Not at hNo
      exact Set.not_infinite.mpr ((Finset.finite_toSet (Finset.range N)).subset fun n hn ↦
        Finset.mem_range.mpr (lt_of_not_ge fun hge ↦ hNo n hge hn)) (Set.infinite_coe_iff.mp hInf)
    have hLim : Filter.Tendsto (fun n ↦ (R.curve (o n)).eval τ) Filter.atTop
        (nhds ((R.curve o₀).eval τ)) :=
      ((continuousOn_eval hCM τ).continuousWithinAt ho₀).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hTend
          (Filter.Eventually.of_forall hoMem))
    rw [isTVSatisfied_iff, htv] at hSat₀
    have hEqVal : (R.curve o₀).eval τ = r := by
      cases hlb : τ.isLowerBound
      · simp only [hlb, Bool.false_eq_true, ↓reduceIte, WithTop.coe_le_coe] at hSat₀
        exact le_antisymm hSat₀ <| isClosed_Ici.mem_of_frequently_of_tendsto
          (hFreq.mono fun n hn ↦ by
            have hV := hn ▸ (hxSpec n).2.2; rw [isTVViolated_iff_lt, htv, hlb] at hV
            simp only [Bool.false_eq_true, ↓reduceIte, WithTop.coe_lt_coe] at hV; exact hV.le) hLim
      · simp only [hlb, ↓reduceIte, WithTop.coe_le_coe] at hSat₀
        exact le_antisymm (isClosed_Iic.mem_of_frequently_of_tendsto
          (hFreq.mono fun n hn ↦ by
            have hV := hn ▸ (hxSpec n).2.2; rw [isTVViolated_iff_lt, htv, hlb] at hV
            simp only [↓reduceIte, WithTop.coe_lt_coe] at hV; exact hV.le) hLim) hSat₀
    rw [hEqVal]

/-- Repaired regulator state characterization: on a continuous monotone response curve `R`, if `o₀`
is perfectly adjusted for `pPush` and the regulator is not closed by its check valve (`p_r ≤ p_ℓ`),
then either some strictly higher-priority target value of opposing direction is tight at `o₀`, or
`o₀ = 1` with opening `pPush`, or `o₀ = 0` with closing `pPush`. -/
theorem regulatorStateCharacterization_of_not_checkValve
    {R : RegulatorResponse} {existing : Finset TargetValueType}
    {tv : TargetValueType → WithTop ℝ} {o₀ : ℝ} {pPush : TargetValueType}
    (hCM : R.IsContinuousMonotone) (hPerf : IsPerfectlyAdjusted R existing tv o₀ pPush)
    (hNotCv : (R.curve o₀).IsNotCheckValveClosed) :
    (∃ τ ∈ existing, pPush.priority < τ.priority ∧ τ.direction ≠ pPush.direction ∧
      IsTVTight tv (R.curve o₀) τ) ∨
    (o₀ = 1 ∧ pPush.direction = .opening) ∨ (o₀ = 0 ∧ pPush.direction = .closing) := by
  rw [isPerfectlyAdjusted_iff] at hPerf
  rcases hPerf with ⟨ho₀, hPush, hOpen, hClose⟩
  cases hDir : pPush.direction
  · rcases eq_or_lt_of_le ho₀.2 with rfl | hlt
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · left; let o : ℕ → ℝ := fun n ↦ o₀ + (1 - o₀) / ((n : ℝ) + 2)
      have hoIoo : ∀ n, o n ∈ Set.Ioo o₀ 1 := fun n ↦
        let hb := div_add_two_bounds (sub_pos.mpr hlt) n; ⟨by linarith, by linarith⟩
      simpa [hDir] using exists_stable_tight_of_tendsto hCM ho₀ hPush
        (fun n ↦ ⟨by linarith [ho₀.1, (hoIoo n).1], (hoIoo n).2.le⟩)
        (by simpa [o] using tendsto_const_nhds.add (tendsto_div_add_two_zero (1 - o₀)))
        (fun n ↦ Or.inl ⟨hDir, (hoIoo n).1.le⟩) (fun n ↦ hOpen hNotCv hDir hlt (o n) (hoIoo n))
  · rcases eq_or_lt_of_le ho₀.1 with hzero | hlt
    · exact Or.inr (Or.inr ⟨hzero.symm, rfl⟩)
    · left; let o : ℕ → ℝ := fun n ↦ o₀ - o₀ / ((n : ℝ) + 2)
      have hoIoo : ∀ n, o n ∈ Set.Ioo 0 o₀ := fun n ↦
        let hb := div_add_two_bounds hlt n; ⟨by linarith, by linarith⟩
      simpa [hDir] using exists_stable_tight_of_tendsto hCM ho₀ hPush
        (fun n ↦ ⟨(hoIoo n).1.le, by linarith [ho₀.2, (hoIoo n).2]⟩)
        (by simpa [o] using tendsto_const_nhds.sub (tendsto_div_add_two_zero o₀))
        (fun n ↦ Or.inr ⟨hDir, (hoIoo n).2.le⟩) (fun n ↦ hClose hNotCv hDir hlt (o n) (hoIoo n))

/-- Mode-equation version of the regulator state characterization on an admissible response curve:
in the two boundary cases, `o₀ = 1` yields `p_ℓ = p_r` (open mode) and `o₀ = 0` yields `q = 0`
(closed mode). -/
theorem regulatorStateCharacterization_modes_of_not_checkValve
    {R : RegulatorResponse} {existing : Finset TargetValueType}
    {tv : TargetValueType → WithTop ℝ} {o₀ : ℝ} {pPush : TargetValueType}
    (hAdm : R.IsAdmissible) (hPerf : IsPerfectlyAdjusted R existing tv o₀ pPush) :
    (∃ τ ∈ existing, pPush.priority < τ.priority ∧ τ.direction ≠ pPush.direction ∧
      IsTVTight tv (R.curve o₀) τ) ∨
    (o₀ = 1 ∧ (R.curve o₀).pLeft = (R.curve o₀).pRight ∧ pPush.direction = .opening) ∨
    (o₀ = 0 ∧ (R.curve o₀).flow = 0 ∧ pPush.direction = .closing) := by
  have hNotCv := hAdm.isNotCheckValveClosed ((isPerfectlyAdjusted_iff _ _ _ _ _).mp hPerf).1
  rw [RegulatorResponse.isAdmissible_iff, RegulatorResponse.hasBoundaryModes_iff] at hAdm
  have hChar := regulatorStateCharacterization_of_not_checkValve hAdm.1 hPerf hNotCv
  rcases hChar with hSt | ⟨rfl, hOp⟩ | ⟨rfl, hCl⟩
  · exact Or.inl hSt
  · exact Or.inr (Or.inl ⟨rfl, hAdm.2.1, hOp⟩)
  · exact Or.inr (Or.inr ⟨rfl, hAdm.2.2, hCl⟩)

/-- Concrete counterexample to the reversed check-valve condition `p_ℓ < p_r`: at the physical
check-valve-closed operation point `⟨40, 50, 0⟩`, constant response curve `R`, opening degree `0`,
controllable target value set `targetValueFinset` with `tv .minQ = ⊤`, and opening pushing target
value `.minQ`, all hypotheses of `regulatorStateCharacterization_of_not_checkValve` except
`p_r ≤ p_ℓ` (as well as basic MILP feasibility in `checkValveClosed` mode) hold while all three
characterization conclusions fail simultaneously. -/
theorem regulatorStateCharacterization_lt_counterexample :
    let s : OperationPoint := ⟨40, 50, 0⟩
    let R : RegulatorResponse := ⟨fun _ ↦ s⟩
    let tv : TargetValueType → WithTop ℝ := fun
      | .minPin => (35 : ℝ) | .maxPout => (55 : ℝ) | .maxPin => (100 : ℝ)
      | .minPout => (40 : ℝ) | .maxQ => (10 : ℝ) | .minQ => ⊤
    s.IsCheckValveClosed ∧ s.IsPhysical ∧
      HasControllableTargetValues targetValueFinset ∧ tv .minQ = ⊤ ∧
      IsBasicRegulatorFeasible (BasicRegulatorPoint.ofMode .checkValveClosed s) ∧
      R.IsContinuousMonotone ∧ (R.curve 0).flow = 0 ∧
      IsPerfectlyAdjusted R targetValueFinset tv 0 .minQ ∧
      ¬ (∃ τ ∈ targetValueFinset, TargetValueType.minQ.priority < τ.priority ∧
        τ.direction ≠ TargetValueType.minQ.direction ∧ IsTVTight tv (R.curve 0) τ) ∧
      ¬ ((0 : ℝ) = 1 ∧ TargetValueType.minQ.direction = .opening) ∧
      ¬ ((0 : ℝ) = 0 ∧ TargetValueType.minQ.direction = .closing) := by
  intro s R tv
  have hsCv : s.IsCheckValveClosed := by rw [OperationPoint.isCheckValveClosed_iff]; norm_num [s]
  have hsNotCv : ¬ (R.curve 0).IsNotCheckValveClosed := by
    rw [OperationPoint.isCheckValveClosed_iff] at hsCv
    rw [OperationPoint.isNotCheckValveClosed_iff]; exact not_le_of_gt hsCv
  have hsPhys : s.IsPhysical := by rw [OperationPoint.isPhysical_iff]; norm_num [s]
  have hvFeas : IsBasicRegulatorFeasible (BasicRegulatorPoint.ofMode .checkValveClosed s) :=
    IsBasicRegulatorFeasible.of_mode hsPhys (fun h ↦ by cases h) (fun h ↦ by cases h)
      (fun h ↦ by cases h) (fun _ ↦ ⟨by norm_num [s], rfl⟩)
  have hCM : R.IsContinuousMonotone := by
    rw [RegulatorResponse.isContinuousMonotone_iff]
    exact ⟨continuousOn_const, continuousOn_const, continuousOn_const, fun _ _ ↦ hsPhys,
      fun _ _ _ _ _ ↦ ⟨le_rfl, le_rfl, le_rfl⟩⟩
  have hPush : IsPushingTargetValue targetValueFinset tv (R.curve 0) .minQ :=
    isPushing_minQ_of_others_sat
      (isTVViolated_top_of_isLowerBound TargetValueType.isLowerBound_minQ rfl)
      fun x hx ↦ by cases x <;> first | exact absurd rfl hx |
        exact coe_sat rfl (by simp only [OperationPoint.eval_minPin, OperationPoint.eval_maxPout,
          OperationPoint.eval_maxPin, OperationPoint.eval_minPout, OperationPoint.eval_maxQ,
          TargetValueType.isLowerBound_minPin, TargetValueType.isLowerBound_maxPout,
          TargetValueType.isLowerBound_maxPin, TargetValueType.isLowerBound_minPout,
          TargetValueType.isLowerBound_maxQ, Bool.false_eq_true, ↓reduceIte, R, s]; norm_num)
  have hAdj : IsPerfectlyAdjusted R targetValueFinset tv 0 .minQ := by
    rw [isPerfectlyAdjusted_iff]
    exact ⟨⟨le_rfl, zero_le_one⟩, hPush, fun h _ ↦ absurd h hsNotCv, fun h _ ↦ absurd h hsNotCv⟩
  refine ⟨hsCv, hsPhys, targetValueFinset_hasControllableTargetValues, rfl, hvFeas, hCM, rfl,
    hAdj, ?_, by norm_num, by simp⟩
  rintro ⟨τ, _, hPrio, _, hTight⟩
  rw [isTVTight_iff] at hTight
  cases τ <;> simp only [TargetValueType.priority_minPin, TargetValueType.priority_maxPout,
    TargetValueType.priority_maxPin, TargetValueType.priority_minPout,
    TargetValueType.priority_maxQ, TargetValueType.priority_minQ,
    OperationPoint.eval_minPin, OperationPoint.eval_maxPout, OperationPoint.eval_maxPin,
    OperationPoint.eval_minPout, OperationPoint.eval_maxQ, OperationPoint.eval_minQ]
    at hPrio hTight
  all_goals first | omega | (simp only [tv, R, s, WithTop.coe_inj] at hTight; norm_num at hTight)

end RegulatorStateCharacterization

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Non-vacuity witnesses for `regulatorStateCharacterization_of_not_checkValve` using a strictly
monotone linear admissible response curve `o ↦ ⟨50 - 5 * o, 40 + 5 * o, 10 * o⟩`: interior
active stable-pushing equilibrium at `o₀ = 1 / 2`, open boundary at `o₀ = 1`, and closed boundary
at `o₀ = 0`. -/
theorem regulatorStateCharacterization_witnesses :
    let R : RegulatorResponse := ⟨fun o ↦ ⟨50 - 5 * o, 40 + 5 * o, 10 * o⟩⟩
    let tvInt : TargetValueType → WithTop ℝ := fun
      | .minPin => (40 : ℝ) | .maxPout => (50 : ℝ) | .maxPin => (50 : ℝ)
      | .minPout => (40 : ℝ) | .maxQ => (5 : ℝ) | .minQ => (10 : ℝ)
    R.IsAdmissible ∧
      ((R.curve (1 / 2)).IsNotCheckValveClosed ∧
        IsPerfectlyAdjusted R targetValueFinset tvInt (1 / 2) .minQ ∧
        ∃ τ ∈ targetValueFinset, TargetValueType.minQ.priority < τ.priority ∧
          τ.direction ≠ TargetValueType.minQ.direction ∧ IsTVTight tvInt (R.curve (1 / 2)) τ) ∧
      ((R.curve 1).IsNotCheckValveClosed ∧
        IsPerfectlyAdjusted R targetValueFinset openModeTargetValues 1 .minQ ∧
        (R.curve 1).pLeft = (R.curve 1).pRight) ∧
      ((R.curve 0).IsNotCheckValveClosed ∧
        IsPerfectlyAdjusted R targetValueFinset closedModeTargetValues 0 .minPin ∧
        (R.curve 0).flow = 0) := by
  intro R tvInt
  have hPhys : ∀ o ∈ Set.Icc (0 : ℝ) 1, (R.curve o).IsPhysical := fun o ho ↦ by
    rw [OperationPoint.isPhysical_iff]
    exact ⟨by linarith [ho.2], by linarith [ho.1], by linarith [ho.1]⟩
  have hAdm : R.IsAdmissible := by
    rw [RegulatorResponse.isAdmissible_iff, RegulatorResponse.isContinuousMonotone_iff,
      RegulatorResponse.hasBoundaryModes_iff]
    refine ⟨⟨by dsimp only [R]; fun_prop, by dsimp only [R]; fun_prop,
      by dsimp only [R]; fun_prop, hPhys,
      fun o₁ o₂ _ ho _ ↦ ⟨by linarith, by linarith, by linarith⟩⟩,
      ⟨by norm_num [R], by norm_num [R]⟩⟩
  have hIntPush : IsPushingTargetValue targetValueFinset tvInt (R.curve (1 / 2)) .minQ :=
    isPushing_minQ_of_others_sat (coe_viol rfl (OperationPoint.eval_minQ _) (by norm_num [R]))
      fun x hx ↦ by cases x <;> first | exact absurd rfl hx |
        exact coe_sat rfl (by simp only [OperationPoint.eval_minPin, OperationPoint.eval_maxPout,
          OperationPoint.eval_maxPin, OperationPoint.eval_minPout, OperationPoint.eval_maxQ,
          TargetValueType.isLowerBound_minPin, TargetValueType.isLowerBound_maxPout,
          TargetValueType.isLowerBound_maxPin, TargetValueType.isLowerBound_minPout,
          TargetValueType.isLowerBound_maxQ, Bool.false_eq_true, ↓reduceIte, R]; norm_num)
  have hIntAdj : IsPerfectlyAdjusted R targetValueFinset tvInt (1 / 2) .minQ := by
    rw [isPerfectlyAdjusted_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, hIntPush, fun _ _ _ o ho ↦ ?_, fun _ h _ ↦ by simp at h⟩
    refine ⟨.maxQ, mem_targetValueFinset .maxQ, by decide, coe_viol rfl (OperationPoint.eval_maxQ _)
      (by simp only [TargetValueType.isLowerBound_maxQ, Bool.false_eq_true, ↓reduceIte, R];
          linarith [ho.1])⟩
  have hOpenAdj : IsPerfectlyAdjusted R targetValueFinset openModeTargetValues 1 .minQ := by
    rw [isPerfectlyAdjusted_iff]
    exact ⟨⟨zero_le_one, le_rfl⟩,
      ((hPhys 1 ⟨zero_le_one, le_rfl⟩).openMode_isPushingTargetValue_iff .minQ).mpr rfl,
      fun _ _ hlt ↦ absurd hlt (lt_irrefl 1), fun _ h _ ↦ by simp at h⟩
  have hClosedAdj : IsPerfectlyAdjusted R targetValueFinset closedModeTargetValues 0 .minPin := by
    rw [isPerfectlyAdjusted_iff]
    exact ⟨⟨le_rfl, zero_le_one⟩,
      closedMode_isPushingTargetValue_minPin (mem_targetValueFinset .minPin) _,
      fun _ h _ ↦ by simp at h, fun _ _ hlt ↦ absurd hlt (lt_irrefl 0)⟩
  refine ⟨hAdm, ⟨hAdm.isNotCheckValveClosed ⟨by norm_num, by norm_num⟩, hIntAdj,
    .maxQ, mem_targetValueFinset .maxQ, by decide, by decide, ?_⟩,
    ⟨hAdm.isNotCheckValveClosed ⟨zero_le_one, le_rfl⟩, hOpenAdj, by norm_num [R]⟩,
    ⟨hAdm.isNotCheckValveClosed ⟨le_rfl, zero_le_one⟩, hClosedAdj, by norm_num [R]⟩⟩
  rw [isTVTight_iff]; simp only [tvInt, OperationPoint.eval_maxQ, R]; norm_num

end Witnesses

end Papers.arxiv_2112_09622

end
