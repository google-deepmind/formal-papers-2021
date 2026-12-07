module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navneet Garg, Tharmalingam Ratnarajah,
   "Low-complexity Rank-Efficient Tensor Completion For Prediction And Online Wireless Edge
   Caching", arXiv:2101.12146 (v3), https://arxiv.org/abs/2101.12146. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_12146.ModifiedFrankWolfe

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank-Efficient Tensor Completion Algorithm, β-Invariance, and Complexity

Algorithm 1 (`TCA`), Proposition 1 (β-invariance), the Algorithm 1 `\Ensure` nuclear-norm
discrepancy with sharp bounds, and Section III.A.5 time and space complexity bounds from
Sections III.A.4–III.A.5 of Navneet Garg and Tharmalingam Ratnarajah, *"Low-complexity
Rank-Efficient Tensor Completion For Prediction And Online Wireless Edge Caching"*
(`arXiv:2101.12146v3`), proved under standard Lean axioms.

## Main declarations

* `TCAState`, `tcaInit`, `tcaTensor`, `tcaSelectMode`, `tcaStep`, `tcaRun`,
  `tcaStep_tcaRun_eq_self_of_le`, `completionObjective_tcaRun_antitone`,
  `relativeSquareError_tcaRun_antitone`, `relativeSquareError_tcaRun_le_one`.
* `tca_generic_step_indep_beta`, `tcaStep_indep_beta`, `tcaRun_indep_beta`,
  `tcaTensor_tcaRun_indep_beta`: β-invariance of Algorithm 1 (Proposition 1).
* `trLatentNuclearNorm_tcaStep_le`, `trLatentNuclearNorm_convexCombo_le`,
  `exists_fourthOrder_tcaRun_exceeds_beta`: sharp nuclear-norm bounds and `\Ensure` counterexample.
* `tcaSVDOps`, `tcaSVDOps_eq_pow`, `modeFactorSpace`, `tcaTotalSpace`,
  `tcaTotalSpace_tcaRun_uniform_le`: SVD time complexity and factor/observation space bounds.

## Source correspondence

* Section III.A.4 (`newfile4TNSEreject.tex`, lines 715–804, Algorithm 1 / ``,
  Proposition 1 / ``):
  `TCAState`–`exists_fourthOrder_tcaRun_exceeds_beta`.
* Section III.A.5 (`newfile4TNSEreject.tex`, lines 807–816): `tcaSVDOps`–
  `tcaTotalSpace_tcaRun_uniform_le`.

## Formalization Notes

* Algorithm 1 (`arXiv:2101.12146v3`, line 759) states `\Ensure` `‖X‖_{TR} ≤ β`, contradicting
  Proposition 1 (`tcaRun_indep_beta`); `exists_fourthOrder_tcaRun_exceeds_beta` gives an explicit
  fourth-order counterexample, while `trLatentNuclearNorm_tcaStep_le` and
  `trLatentNuclearNorm_convexCombo_le` establish the valid bounds.
-/

public section

namespace Papers.arxiv_2101_12146

open scoped BigOperators Matrix

/-! ### Section III.A.4: Algorithm 1 (`TCA`), Invariants, and Monotonicity -/

section TensorCompletionAlgorithm

/-- State of the tensor completion iteration (`TCA`), tracking per-mode compact SVD factors and
the active mode set $\mathcal{N} \subseteq \{0, \dots, N-1\}$. -/
@[ext]
structure TCAState {N : ℕ} (I : Fin N → ℕ) {d : ℕ} (hd : d ≤ N) where
  /-- Current per-mode compact SVD factor family $(\mathbf{U}_k, \boldsymbol{\Sigma}_k,
  \mathbf{V}_k, R_k)$. -/
  factors : ModeFactorFamily I hd
  /-- Active modes $\mathcal{N}$ whose rank budget is below $\min\{\bar{I}_k, \bar{J}_k\}$. -/
  active : Finset (Fin N)

variable {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N)

/-- Initial state of `TCA` with zero factors and $\mathcal{N} = \{0, \dots, N-1\}$. -/
def tcaInit (I : Fin N → ℕ) (hd : d ≤ N) : TCAState I hd :=
  ⟨zeroModeFactorFamily I hd, Finset.univ⟩

theorem tcaInit_def (I : Fin N → ℕ) (hd : d ≤ N) :
    tcaInit I hd = ⟨zeroModeFactorFamily I hd, Finset.univ⟩ := by rfl

@[simp, grind =] theorem tcaInit_factors (I : Fin N → ℕ) (hd : d ≤ N) :
    (tcaInit I hd).factors = zeroModeFactorFamily I hd := by rfl

@[simp, grind =] theorem tcaInit_active (I : Fin N → ℕ) (hd : d ≤ N) :
    (tcaInit I hd).active = Finset.univ := by rfl

/-- Tensor $\mathcal{X} = \sum_{k=1}^N \llbracket \mathbf{U}_k \boldsymbol{\Sigma}_k
\mathbf{V}_k^T \rrbracket_{(k,d)}$ represented by a `TCAState`. -/
def tcaTensor (st : TCAState I hd) : OrderTensor I :=
  evalModeFactorFamily st.factors

theorem tcaTensor_def (st : TCAState I hd) :
    tcaTensor hd st = evalModeFactorFamily st.factors := by rfl

@[simp, grind =] theorem tcaTensor_apply (st : TCAState I hd) (idx : TensorIndex I) :
    tcaTensor hd st idx = evalModeFactorFamily st.factors idx := by rfl

@[simp, grind =] theorem tcaTensor_tcaInit (I : Fin N → ℕ) (hd : d ≤ N) :
    tcaTensor hd (tcaInit I hd) = 0 := by
  rw [tcaTensor_def, tcaInit_factors, evalModeFactorFamily_zeroModeFactorFamily]

/-- Rank-budget and saturation invariant for `TCAState`. -/
def IsValidTCAState (R : ℕ) (st : TCAState I hd) : Prop :=
  (∀ k : Fin N, st.factors.modeRank k ≤ circularMinDim I k hd) ∧
    (∑ k : Fin N, st.factors.modeRank k) ≤ R

theorem isValidTCAState_def (R : ℕ) (st : TCAState I hd) :
    IsValidTCAState hd R st =
      ((∀ k : Fin N, st.factors.modeRank k ≤ circularMinDim I k hd) ∧
        (∑ k : Fin N, st.factors.modeRank k) ≤ R) := by rfl

@[simp, grind =] theorem isValidTCAState_iff (R : ℕ) (st : TCAState I hd) :
    IsValidTCAState hd R st ↔
      (∀ k : Fin N, st.factors.modeRank k ≤ circularMinDim I k hd) ∧
        (∑ k : Fin N, st.factors.modeRank k) ≤ R := Iff.rfl

theorem isValidTCAState_tcaInit (I : Fin N → ℕ) (hd : d ≤ N) (R : ℕ) :
    IsValidTCAState hd R (tcaInit I hd) := by
  simp [isValidTCAState_iff]

/-- Deterministic selection of an active mode maximizing $\sigma_{\max}[(\nabla F)_{(k,d)}]$. -/
noncomputable def tcaSelectMode (active : Finset (Fin N)) (hAct : active.Nonempty)
    (G : OrderTensor I) : Fin N :=
  Classical.choose (exists_isMaxSingularValueMode hd hAct G)

theorem tcaSelectMode_def (active : Finset (Fin N)) (hAct : active.Nonempty) (G : OrderTensor I) :
    tcaSelectMode hd active hAct G =
      Classical.choose (exists_isMaxSingularValueMode hd hAct G) := by rfl

theorem isMaxSingularValueMode_tcaSelectMode (active : Finset (Fin N)) (hAct : active.Nonempty)
    (G : OrderTensor I) :
    IsMaxSingularValueMode hd active G (tcaSelectMode hd active hAct G) :=
  Classical.choose_spec (exists_isMaxSingularValueMode hd hAct G)

theorem tcaSelectMode_mem (active : Finset (Fin N)) (hAct : active.Nonempty) (G : OrderTensor I) :
    tcaSelectMode hd active hAct G ∈ active :=
  ((isMaxSingularValueMode_iff hd active G (tcaSelectMode hd active hAct G)).mp
    (isMaxSingularValueMode_tcaSelectMode hd active hAct G)).1

/-- One iteration of `TCA`, breaking cleanly (returning `st`) when `st.active` is empty or
`availableModeRank` reaches zero. -/
noncomputable def tcaStep (mask T : OrderTensor I) (β : ℝ) (R : ℕ) (st : TCAState I hd) :
    TCAState I hd := by
  classical
  exact if hAct : st.active.Nonempty then
    let G := completionGradient mask T (tcaTensor hd st)
    let kStar := tcaSelectMode hd st.active hAct G
    let r := availableModeRank I hd R st.factors.modeRank kStar
    if 0 < r then
      let Dtilde := Matrix.canonicalThinSVD (circularUnfold hd kStar G)
      let hr := availableModeRank_le_min_dim I hd R st.factors.modeRank kStar
      let S := multiRankFWDirection hd kStar β Dtilde hr
      let γ := exactLineSearchStep mask T (tcaTensor hd st) S
      let F' := updateModeFactorFamily st.factors kStar Dtilde hr γ β
      let active' := if F'.modeRank kStar = circularMinDim I kStar hd then
        st.active.erase kStar else st.active
      ⟨F', active'⟩
    else st
  else st

theorem tcaStep_def (mask T : OrderTensor I) (β : ℝ) (R : ℕ) (st : TCAState I hd) :
    tcaStep hd mask T β R st =
      (by classical
        exact if hAct : st.active.Nonempty then
          let G := completionGradient mask T (tcaTensor hd st)
          let kStar := tcaSelectMode hd st.active hAct G
          let r := availableModeRank I hd R st.factors.modeRank kStar
          if 0 < r then
            let Dtilde := Matrix.canonicalThinSVD (circularUnfold hd kStar G)
            let hr := availableModeRank_le_min_dim I hd R st.factors.modeRank kStar
            let S := multiRankFWDirection hd kStar β Dtilde hr
            let γ := exactLineSearchStep mask T (tcaTensor hd st) S
            let F' := updateModeFactorFamily st.factors kStar Dtilde hr γ β
            let active' := if F'.modeRank kStar = circularMinDim I kStar hd then
              st.active.erase kStar else st.active
            ⟨F', active'⟩
          else st
        else st) := by rfl

theorem tcaStep_of_not_active_nonempty (mask T : OrderTensor I) (β : ℝ) (R : ℕ)
    {st : TCAState I hd} (hAct : ¬st.active.Nonempty) :
    tcaStep hd mask T β R st = st := by
  classical
  rw [tcaStep_def, dite_eq_right_of_eq_false (eq_false hAct)]

theorem tcaStep_of_availableModeRank_zero (mask T : OrderTensor I) (β : ℝ) (R : ℕ)
    {st : TCAState I hd} (hAct : st.active.Nonempty)
    (hr : availableModeRank I hd R st.factors.modeRank
      (tcaSelectMode hd st.active hAct (completionGradient mask T (tcaTensor hd st))) = 0) :
    tcaStep hd mask T β R st = st := by
  classical
  rw [tcaStep_def, dite_eq_left_of_eq_true (eq_true hAct)]
  dsimp only
  have hnot : ¬0 < availableModeRank I hd R st.factors.modeRank
      (tcaSelectMode hd st.active hAct (completionGradient mask T (tcaTensor hd st))) := by
    rw [hr]; exact Nat.lt_irrefl 0
  simp only [hnot, ↓reduceIte]

theorem tcaStep_of_pos (mask T : OrderTensor I) (β : ℝ) (R : ℕ) {st : TCAState I hd}
    (hAct : st.active.Nonempty)
    (hr0 : 0 < availableModeRank I hd R st.factors.modeRank
      (tcaSelectMode hd st.active hAct (completionGradient mask T (tcaTensor hd st)))) :
    let G := completionGradient mask T (tcaTensor hd st)
    let kStar := tcaSelectMode hd st.active hAct G
    let Dtilde := Matrix.canonicalThinSVD (circularUnfold hd kStar G)
    let hr := availableModeRank_le_min_dim I hd R st.factors.modeRank kStar
    let S := multiRankFWDirection hd kStar β Dtilde hr
    let γ := exactLineSearchStep mask T (tcaTensor hd st) S
    let F' := updateModeFactorFamily st.factors kStar Dtilde hr γ β
    tcaStep hd mask T β R st =
      ⟨F', if F'.modeRank kStar = circularMinDim I kStar hd then
        st.active.erase kStar else st.active⟩ := by
  classical
  rw [tcaStep_def, dite_eq_left_of_eq_true (eq_true hAct)]
  dsimp only
  simp only [hr0, ↓reduceIte]

/-- Bounded execution of `TCA` for `nMax` outer iterations. -/
noncomputable def tcaRun (mask T : OrderTensor I) (β : ℝ) (R : ℕ) (nMax : ℕ) : TCAState I hd :=
  Nat.iterate (tcaStep hd mask T β R) nMax (tcaInit I hd)

theorem tcaRun_def (mask T : OrderTensor I) (β : ℝ) (R : ℕ) (nMax : ℕ) :
    tcaRun hd mask T β R nMax = Nat.iterate (tcaStep hd mask T β R) nMax (tcaInit I hd) := by rfl

@[simp, grind =] theorem tcaRun_zero (mask T : OrderTensor I) (β : ℝ) (R : ℕ) :
    tcaRun hd mask T β R 0 = tcaInit I hd := by rfl

@[simp, grind =] theorem tcaRun_succ (mask T : OrderTensor I) (β : ℝ) (R n : ℕ) :
    tcaRun hd mask T β R (n + 1) = tcaStep hd mask T β R (tcaRun hd mask T β R n) := by
  rw [tcaRun_def, Function.iterate_succ_apply', ← tcaRun_def]

theorem isTensorSumDecomposition_tcaTensor (st : TCAState I hd) :
    IsTensorSumDecomposition (tcaTensor hd st)
      fun k ↦ circularFold hd k (st.factors.factor k).eval :=
  isTensorSumDecomposition_evalModeFactorFamily st.factors

theorem isValidTCAState_tcaStep (mask T : OrderTensor I) (β : ℝ) {R : ℕ} {st : TCAState I hd}
    (hst : IsValidTCAState hd R st) : IsValidTCAState hd R (tcaStep hd mask T β R st) := by
  by_cases hAct : st.active.Nonempty
  · by_cases hr0 : 0 < availableModeRank I hd R st.factors.modeRank
        (tcaSelectMode hd st.active hAct (completionGradient mask T (tcaTensor hd st)))
    · rw [tcaStep_of_pos hd mask T β R hAct hr0]
      have hst' := (isValidTCAState_iff hd R st).mp hst
      simpa [isValidTCAState_iff, updateModeFactorFamily_modeRank] using
        update_modeRank_preserves_bounds hd hst'.1 hst'.2
          (tcaSelectMode hd st.active hAct (completionGradient mask T (tcaTensor hd st)))
    · rw [tcaStep_of_availableModeRank_zero hd mask T β R hAct (Nat.eq_zero_of_not_pos hr0)]
      exact hst
  · rw [tcaStep_of_not_active_nonempty hd mask T β R hAct]
    exact hst

theorem isValidTCAState_tcaRun (mask T : OrderTensor I) (β : ℝ) (R nMax : ℕ) :
    IsValidTCAState hd R (tcaRun hd mask T β R nMax) := by
  induction nMax with
  | zero => exact isValidTCAState_tcaInit I hd R
  | succ n ih => rw [tcaRun_succ]; exact isValidTCAState_tcaStep hd mask T β ih

theorem tcaRun_modeRank_le (mask T : OrderTensor I) (β : ℝ) (R nMax : ℕ) (k : Fin N) :
    (tcaRun hd mask T β R nMax).factors.modeRank k ≤ circularMinDim I k hd :=
  (isValidTCAState_tcaRun hd mask T β R nMax).1 k

theorem tcaRun_sum_modeRank_le (mask T : OrderTensor I) (β : ℝ) (R nMax : ℕ) :
    (∑ k : Fin N, (tcaRun hd mask T β R nMax).factors.modeRank k) ≤ R :=
  (isValidTCAState_tcaRun hd mask T β R nMax).2

private lemma sum_modeRank_tcaStep_ge (mask T : OrderTensor I) (β : ℝ) (R : ℕ)
    (st : TCAState I hd) :
    (∑ k : Fin N, st.factors.modeRank k) ≤
      ∑ k : Fin N, (tcaStep hd mask T β R st).factors.modeRank k := by
  by_cases hAct : st.active.Nonempty
  · by_cases hr0 : 0 < availableModeRank I hd R st.factors.modeRank
        (tcaSelectMode hd st.active hAct (completionGradient mask T (tcaTensor hd st)))
    · rw [tcaStep_of_pos hd mask T β R hAct hr0]
      dsimp only
      set kStar := tcaSelectMode hd st.active hAct (completionGradient mask T (tcaTensor hd st))
      rw [updateModeFactorFamily_modeRank,
        ← Finset.add_sum_erase _ st.factors.modeRank (Finset.mem_univ kStar),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ kStar), Function.update_self]
      have hrest : (∑ x ∈ Finset.univ.erase kStar, Function.update st.factors.modeRank kStar
          (st.factors.modeRank kStar + availableModeRank I hd R st.factors.modeRank kStar) x) =
          ∑ x ∈ Finset.univ.erase kStar, st.factors.modeRank x :=
        Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _
      rw [hrest]
      omega
    · rw [tcaStep_of_availableModeRank_zero hd mask T β R hAct (Nat.eq_zero_of_not_pos hr0)]
  · rw [tcaStep_of_not_active_nonempty hd mask T β R hAct]

private lemma tcaStep_eq_self_or_sum_modeRank_lt (mask T : OrderTensor I) (β : ℝ) (R : ℕ)
    (st : TCAState I hd) :
    tcaStep hd mask T β R st = st ∨
      (∑ k : Fin N, st.factors.modeRank k) + 1 ≤
        ∑ k : Fin N, (tcaStep hd mask T β R st).factors.modeRank k := by
  by_cases hAct : st.active.Nonempty
  · by_cases hr0 : 0 < availableModeRank I hd R st.factors.modeRank
        (tcaSelectMode hd st.active hAct (completionGradient mask T (tcaTensor hd st)))
    · right
      rw [tcaStep_of_pos hd mask T β R hAct hr0]
      dsimp only
      set kStar := tcaSelectMode hd st.active hAct (completionGradient mask T (tcaTensor hd st))
      rw [updateModeFactorFamily_modeRank,
        ← Finset.add_sum_erase _ st.factors.modeRank (Finset.mem_univ kStar),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ kStar), Function.update_self]
      have hrest : (∑ x ∈ Finset.univ.erase kStar, Function.update st.factors.modeRank kStar
          (st.factors.modeRank kStar + availableModeRank I hd R st.factors.modeRank kStar) x) =
          ∑ x ∈ Finset.univ.erase kStar, st.factors.modeRank x :=
        Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _
      rw [hrest]
      omega
    · left
      exact tcaStep_of_availableModeRank_zero hd mask T β R hAct (Nat.eq_zero_of_not_pos hr0)
  · left
    exact tcaStep_of_not_active_nonempty hd mask T β R hAct

private lemma tcaRun_step_halted_of_le (mask T : OrderTensor I) (β : ℝ) (R : ℕ) :
    ∀ n : ℕ, n ≤ ∑ k : Fin N, (tcaRun hd mask T β R n).factors.modeRank k ∨
      tcaStep hd mask T β R (tcaRun hd mask T β R n) = tcaRun hd mask T β R n
  | 0 => Or.inl (by simp)
  | n + 1 => by
      rcases tcaRun_step_halted_of_le mask T β R n with hrank | hhalt
      · rcases tcaStep_eq_self_or_sum_modeRank_lt hd mask T β R (tcaRun hd mask T β R n) with
          heq | hlt
        · right; rw [tcaRun_succ, heq]; exact heq
        · left; rw [tcaRun_succ]; omega
      · right; rw [tcaRun_succ, hhalt]; exact hhalt

/-- Once `R ≤ n`, `tcaStep` leaves `tcaRun hd mask T β R n` fixed, so `tcaRun` stabilizes by
iteration `R`. -/
theorem tcaStep_tcaRun_eq_self_of_le (mask T : OrderTensor I) (β : ℝ) {R n : ℕ} (hn : R ≤ n) :
    tcaStep hd mask T β R (tcaRun hd mask T β R n) = tcaRun hd mask T β R n := by
  rcases tcaRun_step_halted_of_le hd mask T β R n with hrank | hhalt
  · have hsum : (∑ k : Fin N, (tcaRun hd mask T β R n).factors.modeRank k) = R :=
      le_antisymm (tcaRun_sum_modeRank_le hd mask T β R n) (hn.trans hrank)
    by_cases hAct : (tcaRun hd mask T β R n).active.Nonempty
    · have hzero : availableModeRank I hd R (tcaRun hd mask T β R n).factors.modeRank
          (tcaSelectMode hd (tcaRun hd mask T β R n).active hAct
            (completionGradient mask T (tcaTensor hd (tcaRun hd mask T β R n)))) = 0 := by
        rw [availableModeRank_apply, hsum, Nat.sub_self, min_zero]
      exact tcaStep_of_availableModeRank_zero hd mask T β R hAct hzero
    · exact tcaStep_of_not_active_nonempty hd mask T β R hAct
  · exact hhalt

theorem tcaRun_eq_of_ge_rank (mask T : OrderTensor I) (β : ℝ) {R n : ℕ} (hn : R ≤ n) :
    tcaRun hd mask T β R n = tcaRun hd mask T β R R := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.add_succ, tcaRun_succ, ih (Nat.le_add_right R k)]
      exact tcaStep_tcaRun_eq_self_of_le hd mask T β le_rfl

/-- Monotonicity of `completionObjective` under `tcaStep` and `tcaRun`, plus `RSE ≤ 1`. -/
theorem completionObjective_tcaStep_le (mask T : OrderTensor I) (β : ℝ) (R : ℕ)
    (st : TCAState I hd) :
    completionObjective mask T (tcaTensor hd (tcaStep hd mask T β R st)) ≤
      completionObjective mask T (tcaTensor hd st) := by
  by_cases hAct : st.active.Nonempty
  · by_cases hr0 : 0 < availableModeRank I hd R st.factors.modeRank
        (tcaSelectMode hd st.active hAct (completionGradient mask T (tcaTensor hd st)))
    · rw [tcaStep_of_pos hd mask T β R hAct hr0]
      rw [tcaTensor_def, evalModeFactorFamily_updateModeFactorFamily]
      exact completionObjective_exactLineSearchStep_le_self mask T _ _
    · rw [tcaStep_of_availableModeRank_zero hd mask T β R hAct (Nat.eq_zero_of_not_pos hr0)]
  · rw [tcaStep_of_not_active_nonempty hd mask T β R hAct]

theorem completionObjective_tcaRun_antitone (mask T : OrderTensor I) (β : ℝ) (R : ℕ) :
    Antitone fun n ↦ completionObjective mask T (tcaTensor hd (tcaRun hd mask T β R n)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [tcaRun_succ]
  exact completionObjective_tcaStep_le hd mask T β R (tcaRun hd mask T β R n)

theorem relativeSquareError_tcaRun_antitone (mask T : OrderTensor I) (β : ℝ) (R : ℕ) :
    Antitone fun n ↦ relativeSquareError mask T (tcaTensor hd (tcaRun hd mask T β R n)) := by
  intro m n hmn
  rcases eq_or_ne (maskedTensor mask T) 0 with hT0 | hTne
  · simp [relativeSquareError_def, hT0]
  · have hnormPos : 0 < Matrix.frobeniusNorm (maskedTensor mask T) ^ 2 :=
      sq_pos_of_pos (lt_of_le_of_ne (Matrix.frobeniusNorm_nonneg _)
        (Ne.symm ((Matrix.frobeniusNorm_eq_zero _).not.mpr hTne)))
    refine (sq_le_sq₀ (relativeSquareError_nonneg _ _ _) (relativeSquareError_nonneg _ _ _)).mp ?_
    rw [← mul_le_mul_iff_left₀ hnormPos,
      sq_relativeSquareError_mul_eq_two_mul_completionObjective hTne,
      sq_relativeSquareError_mul_eq_two_mul_completionObjective hTne]
    exact mul_le_mul_of_nonneg_left (completionObjective_tcaRun_antitone hd mask T β R hmn)
      (by norm_num)

theorem relativeSquareError_tcaRun_le_one (mask T : OrderTensor I) (β : ℝ) (R nMax : ℕ) :
    relativeSquareError mask T (tcaTensor hd (tcaRun hd mask T β R nMax)) ≤ 1 := by
  rcases eq_or_ne (maskedTensor mask T) 0 with hT0 | hTne
  · simp [relativeSquareError_def, hT0]
  · calc relativeSquareError mask T (tcaTensor hd (tcaRun hd mask T β R nMax))
        ≤ relativeSquareError mask T (tcaTensor hd (tcaRun hd mask T β R 0)) :=
          relativeSquareError_tcaRun_antitone hd mask T β R (Nat.zero_le nMax)
      _ = 1 := by rw [tcaRun_zero, tcaTensor_tcaInit, relativeSquareError_zero hTne]

end TensorCompletionAlgorithm

/-! ### Proposition 1: $\beta$-Invariance and `\Ensure` Nuclear-Norm Counterexample -/

section BetaInvarianceAndNotes

variable {N : ℕ} {I : Fin N → ℕ} {d : ℕ} (hd : d ≤ N)

/-- Choice-independent single-step $\beta$-invariance for arbitrary mode `kStar` and SVD factor
`Dtilde` whenever `0 < β₁` and `0 < β₂`. -/
theorem tca_generic_step_indep_beta (mask T : OrderTensor I) (F : ModeFactorFamily I hd)
    (kStar : Fin N) {q r : ℕ} (Dtilde : CircularModeSVD I kStar hd q) (hr : r ≤ q)
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    let X := evalModeFactorFamily F
    let γ₁ := exactLineSearchStep mask T X (multiRankFWDirection hd kStar β₁ Dtilde hr)
    let γ₂ := exactLineSearchStep mask T X (multiRankFWDirection hd kStar β₂ Dtilde hr)
    updateModeFactorFamily F kStar Dtilde hr γ₁ β₁ =
      updateModeFactorFamily F kStar Dtilde hr γ₂ β₂ ∧
      evalModeFactorFamily (updateModeFactorFamily F kStar Dtilde hr γ₁ β₁) =
        evalModeFactorFamily (updateModeFactorFamily F kStar Dtilde hr γ₂ β₂) := by
  dsimp only
  have heq :=
    (updateModeFactorFamily_exactLineSearchStep_eq_one mask T (evalModeFactorFamily F) F kStar
      Dtilde hr hβ₁).trans
      (updateModeFactorFamily_exactLineSearchStep_eq_one mask T (evalModeFactorFamily F) F kStar
        Dtilde hr hβ₂).symm
  exact ⟨heq, congrArg evalModeFactorFamily heq⟩

/-- Single-step $\beta$-invariance: for all $\beta > 0$, `tcaStep` equals the $\beta = 1$ step. -/
theorem tcaStep_eq_one (mask T : OrderTensor I) {β : ℝ} (hβ : 0 < β) (R : ℕ)
    (st : TCAState I hd) :
    tcaStep hd mask T β R st = tcaStep hd mask T 1 R st := by
  by_cases hAct : st.active.Nonempty
  · set G := completionGradient mask T (tcaTensor hd st)
    set kStar := tcaSelectMode hd st.active hAct G
    by_cases hr0 : 0 < availableModeRank I hd R st.factors.modeRank kStar
    · rw [tcaStep_of_pos hd mask T β R hAct hr0, tcaStep_of_pos hd mask T 1 R hAct hr0]
      set Dtilde := Matrix.canonicalThinSVD (circularUnfold hd kStar G)
      set hr := availableModeRank_le_min_dim I hd R st.factors.modeRank kStar
      have hF :
          updateModeFactorFamily st.factors kStar Dtilde hr
            (exactLineSearchStep mask T (tcaTensor hd st)
              (multiRankFWDirection hd kStar β Dtilde hr)) β =
          updateModeFactorFamily st.factors kStar Dtilde hr
            (exactLineSearchStep mask T (tcaTensor hd st)
              (multiRankFWDirection hd kStar 1 Dtilde hr)) 1 :=
        updateModeFactorFamily_exactLineSearchStep_eq_one mask T (tcaTensor hd st) st.factors
          kStar Dtilde hr hβ
      rw [hF]
    · have hzero := Nat.eq_zero_of_not_pos hr0
      rw [tcaStep_of_availableModeRank_zero hd mask T β R hAct hzero,
        tcaStep_of_availableModeRank_zero hd mask T 1 R hAct hzero]
  · rw [tcaStep_of_not_active_nonempty hd mask T β R hAct,
      tcaStep_of_not_active_nonempty hd mask T 1 R hAct]

theorem tcaStep_indep_beta (mask T : OrderTensor I) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (R : ℕ) (st : TCAState I hd) :
    tcaStep hd mask T β₁ R st = tcaStep hd mask T β₂ R st :=
  (tcaStep_eq_one hd mask T hβ₁ R st).trans (tcaStep_eq_one hd mask T hβ₂ R st).symm

/-- State invariance across bounded iterations: for fixed `R` and any `β₁, β₂ > 0`, `tcaRun`
produces identical factor states and output tensors. -/
theorem tcaRun_eq_one (mask T : OrderTensor I) {β : ℝ} (hβ : 0 < β) (R nMax : ℕ) :
    tcaRun hd mask T β R nMax = tcaRun hd mask T 1 R nMax := by
  induction nMax with
  | zero => rfl
  | succ n ih => rw [tcaRun_succ, tcaRun_succ, ih, tcaStep_eq_one hd mask T hβ R]

theorem tcaRun_indep_beta (mask T : OrderTensor I) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (R nMax : ℕ) :
    tcaRun hd mask T β₁ R nMax = tcaRun hd mask T β₂ R nMax :=
  (tcaRun_eq_one hd mask T hβ₁ R nMax).trans (tcaRun_eq_one hd mask T hβ₂ R nMax).symm

theorem tcaTensor_tcaRun_indep_beta (mask T : OrderTensor I) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (R nMax : ℕ) :
    tcaTensor hd (tcaRun hd mask T β₁ R nMax) = tcaTensor hd (tcaRun hd mask T β₂ R nMax) :=
  congrArg (tcaTensor hd) (tcaRun_indep_beta hd mask T hβ₁ hβ₂ R nMax)

/-- True per-step TR-latent nuclear norm upper bound for `tcaStep` with `0 ≤ β`. -/
theorem trLatentNuclearNorm_tcaStep_le [NeZero N] (mask T : OrderTensor I) {β : ℝ} (hβ : 0 ≤ β)
    (R : ℕ) (st : TCAState I hd) :
    let G := completionGradient mask T (tcaTensor hd st)
    let st' := tcaStep hd mask T β R st
    trLatentNuclearNorm hd (tcaTensor hd st') ≤ trLatentNuclearNorm hd (tcaTensor hd st) +
      if hAct : st.active.Nonempty then
        let kStar := tcaSelectMode hd st.active hAct G
        let Dtilde := Matrix.canonicalThinSVD (circularUnfold hd kStar G)
        let hr := availableModeRank_le_min_dim I hd R st.factors.modeRank kStar
        exactLineSearchStep mask T (tcaTensor hd st)
          (multiRankFWDirection hd kStar β Dtilde hr) * β
      else 0 := by
  dsimp only
  by_cases hAct : st.active.Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true hAct)]
    set G := completionGradient mask T (tcaTensor hd st)
    set kStar := tcaSelectMode hd st.active hAct G
    set Dtilde := Matrix.canonicalThinSVD (circularUnfold hd kStar G)
    set hr := availableModeRank_le_min_dim I hd R st.factors.modeRank kStar
    set S := multiRankFWDirection hd kStar β Dtilde hr
    set γ := exactLineSearchStep mask T (tcaTensor hd st) S
    by_cases hr0 : 0 < availableModeRank I hd R st.factors.modeRank kStar
    · rw [tcaStep_of_pos hd mask T β R hAct hr0]
      have hγ : 0 ≤ γ := exactLineSearchStep_nonneg mask T (tcaTensor hd st) S
      have hS : trLatentNuclearNorm hd S ≤ β := (isFWConstraintFeasible_iff hd β S).mp <|
        isFWConstraintFeasible_multiRankFWDirection hd kStar hβ
          ((Matrix.CompactSVD.isOrderedThinSVD_iff _ _).mp
            (Matrix.isOrderedThinSVD_canonicalThinSVD _)).1 hr
      rw [tcaTensor_def, evalModeFactorFamily_updateModeFactorFamily, sub_eq_add_neg,
        ← tcaTensor_def]
      calc trLatentNuclearNorm hd (tcaTensor hd st + -(γ • S))
          ≤ trLatentNuclearNorm hd (tcaTensor hd st) + trLatentNuclearNorm hd (-(γ • S)) :=
            trLatentNuclearNorm_add_le hd _ _
        _ = trLatentNuclearNorm hd (tcaTensor hd st) + γ * trLatentNuclearNorm hd S := by
            rw [trLatentNuclearNorm_neg, trLatentNuclearNorm_smul, abs_of_nonneg hγ]
        _ ≤ trLatentNuclearNorm hd (tcaTensor hd st) + γ * β := by
            gcongr
    · rw [tcaStep_of_availableModeRank_zero hd mask T β R hAct (Nat.eq_zero_of_not_pos hr0)]
      have h0 : 0 ≤ γ * β := mul_nonneg (exactLineSearchStep_nonneg _ _ _ _) hβ
      linarith
  · rw [dite_eq_right_of_eq_false (eq_false hAct),
      tcaStep_of_not_active_nonempty hd mask T β R hAct, add_zero]

/-- Under standard convex-combination Frank-Wolfe `X' = (1 - η) • X + η • S` with `η ∈ [0, 1]`,
TR-norm feasibility `‖X'‖_TR ≤ β` IS preserved. -/
theorem trLatentNuclearNorm_convexCombo_le [NeZero N] {β η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {X S : OrderTensor I} (hX : IsFWConstraintFeasible hd β X)
    (hS : IsFWConstraintFeasible hd β S) :
    IsFWConstraintFeasible hd β ((1 - η) • X + η • S) := by
  rw [isFWConstraintFeasible_iff] at hX hS ⊢
  calc trLatentNuclearNorm hd ((1 - η) • X + η • S)
      ≤ trLatentNuclearNorm hd ((1 - η) • X) + trLatentNuclearNorm hd (η • S) :=
        trLatentNuclearNorm_add_le hd _ _
    _ = (1 - η) * trLatentNuclearNorm hd X + η * trLatentNuclearNorm hd S := by
        rw [trLatentNuclearNorm_smul, trLatentNuclearNorm_smul,
          abs_of_nonneg (sub_nonneg.mpr hη1), abs_of_nonneg hη0]
    _ ≤ (1 - η) * β + η * β := by
        exact add_le_add (mul_le_mul_of_nonneg_left hX (sub_nonneg.mpr hη1))
          (mul_le_mul_of_nonneg_left hS hη0)
    _ = β := by ring

private lemma single_nonzero_maxSingularValue_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (r₀ : Fin m) (c₀ : Fin n) (v : ℝ) (hv : |v| = 1)
    (hA : ∀ r c, A r c = if r = r₀ ∧ c = c₀ then v else 0) :
    maxSingularValue A = 1 := by
  have hsum : (∑ r : Fin m, ∑ c : Fin n, A r c ^ 2) = 1 := by
    rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ Finset.sum_eq_zero fun c _ ↦ by simp [hA, hr])
      (fun h ↦ (h (Finset.mem_univ r₀)).elim),
      Finset.sum_eq_single c₀ (fun c _ hc ↦ by simp [hA, hc])
      (fun h ↦ (h (Finset.mem_univ c₀)).elim)]
    simp [hA, ← sq_abs, hv]
  apply le_antisymm
  · rw [maxSingularValue_def]
    exact (Matrix.l2_opNorm_le_sqrt_sum_sq_entries A).trans_eq (by rw [hsum, Real.sqrt_one])
  · let e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single c₀ 1)
    have he : ‖e‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single c₀ (fun c _ hc ↦ by simp [e, hc])
        (fun h ↦ (h (Finset.mem_univ c₀)).elim)]
      simp [e]
    have hAe : (A.toEuclideanLin e).ofLp r₀ = v := by
      simp only [e, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        WithLp.ofLp_toLp]
      rw [Finset.sum_eq_single c₀ (fun c _ hc ↦ by simp [hc])
        (fun h ↦ (h (Finset.mem_univ c₀)).elim)]
      simp [hA]
    have hle : 1 ≤ ‖A.toEuclideanLin e‖ := by
      have h1 := PiLp.norm_apply_le (A.toEuclideanLin e) r₀
      simpa [hAe, Real.norm_eq_abs, hv] using h1
    simpa [maxSingularValue_def, he] using
      hle.trans (A.toEuclideanLin.toContinuousLinearMap.le_opNorm e)

/-- Fourth-order counterexample showing unconstrained line search can violate `‖X_out‖_TR ≤ β`:
on `I = (2, 2, 2, 2)`, `d = 1`, `R = 1`, `nMax = 1`, and any `0 < β < 1`, `tcaRun` recovers `T`
with `‖tcaTensor hd st‖_TR ≥ 1 > β`. -/
theorem exists_fourthOrder_tcaRun_exceeds_beta :
    let I : Fin 4 → ℕ := fun _ ↦ 2
    let hd : 1 ≤ 4 := by decide
    ∃ (T mask : OrderTensor I),
      mask = observedIndicatorTensor T ∧ IsBinaryIndicatorTensor mask ∧ T ≠ 0 ∧
        ∀ {β : ℝ}, 0 < β → β < 1 →
          let st := tcaRun hd mask T β 1 1
          tcaTensor hd st = T ∧ β < trLatentNuclearNorm hd (tcaTensor hd st) := by
  dsimp only
  let I : Fin 4 → ℕ := fun _ ↦ 2
  let hd : 1 ≤ 4 := by decide
  let idx₀ : TensorIndex I := fun _ ↦ 0
  let T : OrderTensor I := fun idx ↦ if idx = idx₀ then 1 else 0
  let mask := observedIndicatorTensor T
  have hTne : T ≠ 0 := fun h ↦ by simpa [T] using congrFun h idx₀
  refine ⟨T, mask, rfl, isBinaryIndicatorTensor_observedIndicatorTensor T, hTne,
    fun {β} hβ hβ1 ↦ ?_⟩
  have hst : tcaTensor hd (tcaRun hd mask T β 1 1) = T := by
    rw [tcaRun_succ, tcaRun_zero]
    have hAct : (tcaInit I hd).active.Nonempty := by rw [tcaInit_active]; exact Finset.univ_nonempty
    set G := completionGradient mask T (tcaTensor hd (tcaInit I hd))
    set kStar := tcaSelectMode hd (tcaInit I hd).active hAct G
    have hG : G = -T := by
      rw [show G = completionGradient mask T (tcaTensor hd (tcaInit I hd)) from rfl,
        completionGradient_def, tcaTensor_tcaInit, maskedTensor_zero, zero_sub]
      dsimp only [mask]
      rw [maskedTensor_observedIndicatorTensor_self]
    have hrow2 : circularRowDim I kStar hd = 2 := by simp [I]
    have hcol8 : circularColDim I kStar hd = 8 := by simp [I]
    have hmin : circularMinDim I kStar hd = 2 := by
      change min (circularRowDim I kStar hd) (circularColDim I kStar hd) = 2
      rw [hrow2, hcol8]
      decide
    have hr : availableModeRank I hd 1 (tcaInit I hd).factors.modeRank kStar = 1 := by
      rw [availableModeRank_apply, tcaInit_factors]
      simp only [zeroModeFactorFamily_modeRank, Nat.sub_zero, Finset.sum_const_zero]
      rw [hrow2, hcol8]
      decide
    have hr0 : 0 < availableModeRank I hd 1 (tcaInit I hd).factors.modeRank kStar := by
      rw [hr]; exact zero_lt_one
    rw [tcaStep_of_pos hd mask T β 1 hAct hr0]
    set Dtilde := Matrix.canonicalThinSVD (circularUnfold hd kStar G)
    set hrle := availableModeRank_le_min_dim I hd 1 (tcaInit I hd).factors.modeRank kStar
    have hD := Matrix.isOrderedThinSVD_canonicalThinSVD (circularUnfold hd kStar G)
    have hC := (Matrix.CompactSVD.isOrderedThinSVD_iff _ _).mp hD
    have h0 : 0 < circularMinDim I kStar hd := by rw [hmin]; exact zero_lt_two
    have hflat : ∀ r c, circularUnfold hd kStar G r c =
        if r = (circularFlatIndexEquiv I kStar hd idx₀).1 ∧
          c = (circularFlatIndexEquiv I kStar hd idx₀).2 then (-1 : ℝ) else 0 := by
      intro r c
      rw [circularUnfold_apply, hG, Pi.neg_apply]
      dsimp only [T]
      have heq : (circularFlatIndexEquiv I kStar hd).symm (r, c) = idx₀ ↔
          r = (circularFlatIndexEquiv I kStar hd idx₀).1 ∧
            c = (circularFlatIndexEquiv I kStar hd idx₀).2 := by
        rw [Equiv.symm_apply_eq, Prod.ext_iff]
      simp only [heq]
      split_ifs <;> norm_num
    have hmax : maxSingularValue (circularUnfold hd kStar G) = 1 :=
      single_nonzero_maxSingularValue_eq _ _ _ (-1) (by norm_num) hflat
    have hs0 : Dtilde.s ⟨0, h0⟩ = 1 :=
      (maxSingularValue_eq_of_isOrderedThinSVD hD h0).symm.trans hmax
    have hsum_sq : (∑ l : Fin (circularMinDim I kStar hd), Dtilde.s l ^ 2) = 1 := by
      rw [hC.1.sum_sq_eq_sum_sq_entries]
      simp_rw [sq]
      rw [← Matrix.frobeniusBilin_apply,
        frobeniusBilin_self_circularUnfold, hG, Matrix.frobeniusNorm_neg, Matrix.sq_frobeniusNorm,
        Matrix.frobeniusInner_def, Finset.sum_eq_single idx₀
          (fun idx _ hidx ↦ by simp [T, hidx]) (fun h ↦ (h (Finset.mem_univ idx₀)).elim)]
      simp [T]
    have hrest0 : ∀ l : Fin (circularMinDim I kStar hd), l ≠ ⟨0, h0⟩ → Dtilde.s l = 0 := by
      intro l hl
      have hsub : Dtilde.s ⟨0, h0⟩ ^ 2 + Dtilde.s l ^ 2 ≤
          ∑ j : Fin (circularMinDim I kStar hd), Dtilde.s j ^ 2 := by
        have hpair : ∑ j ∈ ({⟨0, h0⟩, l} : Finset _), Dtilde.s j ^ 2 =
            Dtilde.s ⟨0, h0⟩ ^ 2 + Dtilde.s l ^ 2 := Finset.sum_pair hl.symm
        rw [← hpair]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      rw [hs0, hsum_sq] at hsub
      nlinarith [sq_nonneg (Dtilde.s l)]
    have hsing : truncatedSingularSum Dtilde hrle = 1 := by
      rw [truncatedSingularSum_def]
      have h1 : ∀ l : Fin (availableModeRank I hd 1 (tcaInit I hd).factors.modeRank kStar),
          l = ⟨0, hr0⟩ := fun l ↦ Fin.ext (by rw [hr] at l; omega)
      rw [Finset.sum_eq_single ⟨0, hr0⟩ (fun l _ hl ↦ (hl (h1 l)).elim)
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      exact hs0
    have heval : (truncatedSVD Dtilde hrle).eval = circularUnfold hd kStar G := by
      ext r c
      rw [Matrix.CompactSVD.eval_apply]
      have h1 : ∀ l : Fin (availableModeRank I hd 1 (tcaInit I hd).factors.modeRank kStar),
          l = ⟨0, hr0⟩ := fun l ↦ Fin.ext (by rw [hr] at l; omega)
      rw [Finset.sum_eq_single ⟨0, hr0⟩ (fun l _ hl ↦ (hl (h1 l)).elim)
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      have hDeval :
          Dtilde.eval r c = Dtilde.U r ⟨0, h0⟩ * Dtilde.s ⟨0, h0⟩ * Dtilde.V c ⟨0, h0⟩ := by
        rw [Matrix.CompactSVD.eval_apply]
        exact Finset.sum_eq_single (⟨0, h0⟩ : Fin (circularMinDim I kStar hd))
          (fun l _ hl ↦ by simp only [hrest0 l hl, mul_zero, zero_mul])
          (fun h ↦ (h (Finset.mem_univ _)).elim)
      have hidx0 : Fin.castLE hrle ⟨0, hr0⟩ = ⟨0, h0⟩ := rfl
      rw [← hC.1.2.2.2] at hDeval
      simp only [truncatedSVD_U, truncatedSVD_s, truncatedSVD_V, Matrix.submatrix_apply, id_eq,
        hidx0]
      exact hDeval.symm
    have hdir : multiRankFWDirection hd kStar β Dtilde hrle = β • (-T) := by
      rw [multiRankFWDirection_def, multiRankFWMatrix_def, hsing, div_one, heval, ← hG,
        circularFold_smul, circularFold_circularUnfold]
    have hquadA : lineSearchQuadA mask (multiRankFWDirection hd kStar β Dtilde hrle) = β ^ 2 := by
      rw [hdir, lineSearchQuadA_smul, lineSearchQuadA_def, maskedTensor_neg,
        Matrix.frobeniusNorm_neg]
      dsimp only [mask]
      rw [maskedTensor_observedIndicatorTensor_self, Matrix.sq_frobeniusNorm,
        Matrix.frobeniusInner_def, Finset.sum_eq_single idx₀
          (fun idx _ hidx ↦ by simp [T, hidx]) (fun h ↦ (h (Finset.mem_univ idx₀)).elim)]
      simp [T]
    have hquadB : lineSearchQuadB mask T (tcaTensor hd (tcaInit I hd))
        (multiRankFWDirection hd kStar β Dtilde hrle) = β := by
      rw [hdir, lineSearchQuadB_smul, lineSearchQuadB_def, completionGradient_def,
        tcaTensor_tcaInit, maskedTensor_zero, zero_sub, maskedTensor_neg]
      dsimp only [mask]
      rw [maskedTensor_observedIndicatorTensor_self, Matrix.frobeniusInner_neg_left,
        Matrix.frobeniusInner_neg_right, neg_neg, Matrix.frobeniusInner_def,
        Finset.sum_eq_single idx₀ (fun idx _ hidx ↦ by simp [T, hidx])
          (fun h ↦ (h (Finset.mem_univ idx₀)).elim)]
      simp [T]
    have hstep : exactLineSearchStep mask T (tcaTensor hd (tcaInit I hd))
        (multiRankFWDirection hd kStar β Dtilde hrle) = β⁻¹ := by
      rw [exactLineSearchStep_def, hquadB, hquadA, sq, div_mul_eq_div_div, div_self hβ.ne',
        one_div, max_eq_left (inv_nonneg.mpr hβ.le)]
    rw [tcaTensor_def, evalModeFactorFamily_updateModeFactorFamily, ← tcaTensor_def]
    change tcaTensor hd (tcaInit I hd) -
        exactLineSearchStep mask T (tcaTensor hd (tcaInit I hd))
          (multiRankFWDirection hd kStar β Dtilde hrle) •
          multiRankFWDirection hd kStar β Dtilde hrle = T
    rw [hstep, hdir, tcaTensor_tcaInit, zero_sub, smul_neg, smul_neg, neg_neg,
      inv_smul_smul₀ hβ.ne']
  have hnorm : 1 ≤ trLatentNuclearNorm hd T := by
    have hfrob : Matrix.frobeniusNorm T = 1 := by
      refine (sq_eq_sq₀ (Matrix.frobeniusNorm_nonneg T) zero_le_one).mp ?_
      rw [Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def,
        Finset.sum_eq_single idx₀ (fun idx _ hidx ↦ by simp [T, hidx])
          (fun h ↦ (h (Finset.mem_univ idx₀)).elim)]
      simp [T]
    exact hfrob ▸ frobeniusNorm_le_trLatentNuclearNorm hd T
  exact ⟨hst, by rw [hst]; linarith⟩

end BetaInvarianceAndNotes

/-! ### Section III.A.5: Time and Space Complexity -/

section ComplexityBounds

/-- Matrix SVD operation count $I_0^{2d} I_0^{N-d}$ for an $I_0^d \times I_0^{N-d}$ circular
unfolding. -/
def tcaSVDOps (I₀ N d : ℕ) : ℕ := (I₀ ^ d) ^ 2 * I₀ ^ (N - d)

theorem tcaSVDOps_def (I₀ N d : ℕ) : tcaSVDOps I₀ N d = (I₀ ^ d) ^ 2 * I₀ ^ (N - d) := by rfl

/-- Exact exponent simplification $I_0^{2d} I_0^{N-d} = I_0^{N+d}$ whenever $d \le N$. -/
theorem tcaSVDOps_eq_pow (I₀ : ℕ) {N d : ℕ} (hd : d ≤ N) : tcaSVDOps I₀ N d = I₀ ^ (N + d) := by
  rw [tcaSVDOps_def, ← pow_mul, ← pow_add, show d * 2 + (N - d) = N + d by omega]

theorem min_tcaSVDOps_eq_pow {I₀ N d : ℕ} (hI : 1 ≤ I₀) (h2d : 2 * d ≤ N) :
    min ((I₀ ^ d) ^ 2 * I₀ ^ (N - d)) (I₀ ^ d * (I₀ ^ (N - d)) ^ 2) = I₀ ^ (N + d) := by
  have hd : d ≤ N := by omega
  have hpow : I₀ ^ d ≤ I₀ ^ (N - d) := Nat.pow_le_pow_right hI (by omega)
  have hle : (I₀ ^ d) ^ 2 * I₀ ^ (N - d) ≤ I₀ ^ d * (I₀ ^ (N - d)) ^ 2 := by
    calc (I₀ ^ d) ^ 2 * I₀ ^ (N - d)
        = (I₀ ^ d * I₀ ^ (N - d)) * I₀ ^ d := by ring
      _ ≤ (I₀ ^ d * I₀ ^ (N - d)) * I₀ ^ (N - d) := by gcongr
      _ = I₀ ^ d * (I₀ ^ (N - d)) ^ 2 := by ring
  rw [min_eq_left hle, ← tcaSVDOps_def, tcaSVDOps_eq_pow I₀ hd]

/-- Real-scalar storage count $\sum_k (\bar{I}_k R_k + \bar{J}_k R_k + R_k)$ for
`ModeFactorFamily`. -/
def modeFactorSpace {N : ℕ} (I : Fin N → ℕ) {d : ℕ} (hd : d ≤ N) (F : ModeFactorFamily I hd) : ℕ :=
  ∑ k : Fin N, (circularRowDim I k hd * F.modeRank k + circularColDim I k hd * F.modeRank k +
    F.modeRank k)

theorem modeFactorSpace_def {N : ℕ} (I : Fin N → ℕ) {d : ℕ} (hd : d ≤ N)
    (F : ModeFactorFamily I hd) :
    modeFactorSpace I hd F = ∑ k : Fin N, (circularRowDim I k hd * F.modeRank k +
      circularColDim I k hd * F.modeRank k + F.modeRank k) := by rfl

/-- Total storage count including observed entries $|\mathcal{I}|$. -/
noncomputable def tcaTotalSpace {N : ℕ} (I : Fin N → ℕ) {d : ℕ} (hd : d ≤ N)
    (mask : OrderTensor I) (F : ModeFactorFamily I hd) : ℕ :=
  modeFactorSpace I hd F + indicatorNonzeroCount mask

theorem tcaTotalSpace_def {N : ℕ} (I : Fin N → ℕ) {d : ℕ} (hd : d ≤ N)
    (mask : OrderTensor I) (F : ModeFactorFamily I hd) :
    tcaTotalSpace I hd mask F = modeFactorSpace I hd F + indicatorNonzeroCount mask := by rfl

theorem modeFactorSpace_uniform_eq {N : ℕ} (I₀ : ℕ) {d : ℕ} (hd : d ≤ N)
    (F : ModeFactorFamily (fun _ : Fin N ↦ I₀) hd) :
    modeFactorSpace (fun _ : Fin N ↦ I₀) hd F =
      (I₀ ^ d + I₀ ^ (N - d) + 1) * ∑ k : Fin N, F.modeRank k := by
  rw [modeFactorSpace_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [circularRowDim_const, circularColDim_const]
  ring

theorem tcaTotalSpace_uniform_le {N : ℕ} (I₀ : ℕ) {d : ℕ} (hd : d ≤ N)
    (mask : OrderTensor (fun _ : Fin N ↦ I₀)) {R : ℕ}
    {F : ModeFactorFamily (fun _ : Fin N ↦ I₀) hd} (hR : (∑ k : Fin N, F.modeRank k) ≤ R) :
    tcaTotalSpace (fun _ : Fin N ↦ I₀) hd mask F ≤
      I₀ ^ d * R + I₀ ^ (N - d) * R + R + indicatorNonzeroCount mask := by
  rw [tcaTotalSpace_def, modeFactorSpace_uniform_eq]
  calc (I₀ ^ d + I₀ ^ (N - d) + 1) * (∑ k : Fin N, F.modeRank k) + indicatorNonzeroCount mask
      ≤ (I₀ ^ d + I₀ ^ (N - d) + 1) * R + indicatorNonzeroCount mask := by gcongr
    _ = I₀ ^ d * R + I₀ ^ (N - d) * R + R + indicatorNonzeroCount mask := by ring

theorem tcaTotalSpace_tcaRun_uniform_le {N : ℕ} (I₀ : ℕ) {d : ℕ} (hd : d ≤ N)
    (mask T : OrderTensor (fun _ : Fin N ↦ I₀)) (β : ℝ) (R nMax : ℕ) :
    tcaTotalSpace (fun _ : Fin N ↦ I₀) hd mask (tcaRun hd mask T β R nMax).factors ≤
      I₀ ^ d * R + I₀ ^ (N - d) * R + R + indicatorNonzeroCount mask :=
  tcaTotalSpace_uniform_le I₀ hd mask (tcaRun_sum_modeRank_le hd mask T β R nMax)

end ComplexityBounds

end Papers.arxiv_2101_12146
