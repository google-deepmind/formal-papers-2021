/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirudh Subramanyam, Taner Cokyasar,
   Jeffrey Larson, Monique Stinson, "Joint Routing of Conventional and Range-Extended Electric
   Vehicles in a Large Metropolitan Network", arXiv:2112.12769v2,
   https://arxiv.org/abs/2112.12769, DOI: https://doi.org/10.1016/j.trc.2022.103830. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_12769.ConstructionPerturb
public import PaperLib.Optimization.Combinatorial.VariableNeighborhoodSearch
public import PaperLib.Optimization.IntegerProgramming.BlockFixing

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# REEVRP Iterated Tabu Search Metaheuristic, VNS/GVNS Bridges, and Section 6.2 Metrics

Formalization of Section 5.2 (tabu search with aspiration), Algorithm 1 (`\label{alg:its}`,
iterated tabu search), VND/GVNS convergence and sandwich bridges
(`VariableNeighborhoodSearch`), Section 6.2 optimality-gap/multi-run metrics (`BlockFixing`), and
concrete `baselineDemoNetwork` convergence witnesses from Subramanyam, Cokyasar, Larson, and
Stinson, *Joint Routing of Conventional and Range-Extended Electric Vehicles in a Large
Metropolitan Network* (`arXiv:2112.12769v2`, `content.tex`).

## Main declarations

- **Section 5.2 Tabu Search (`content.tex:601-616`)**: `defaultTabuTenure`,
  `defaultTabuMaxIter`, `TabuIterate`, `isTabuAdmissible`,
  `tabuStep`, `tabuLoop`, `tabuSearch`,
  `tabuStep_preserves_isSemiFeasible`, `tabuSearch_isSemiFeasible`,
  `tabuSearch_best_penalizedCost_le`, `tabuSearch_aspiration_improves`.
- **Algorithm 1 ITS, VNS/GVNS Bridges, and Section 6.2 Metrics**: `ItsIterate`,
  `itsInnerStep`, `itsInnerLoop`, `itsRun`, `itsRun_isSemiFeasible`,
  `itsRun_none_isSemiFeasible`, `itsRun_penalizedCost_le_of_some`,
  `itsRun_penalizedCost_le_of_none`, `reevrpNeighborhoodOps`,
  `reevrp_exists_vndLoop_converged`, `optReevrpCost_le_schedPenalizedCost`,
  `reevrp_gvnsRun_sandwich`, `relGapPct`, `runsBest`, `runsAvg`,
  `runsAvgDevPct`, `runsBest_le_runsAvg`, `runsAvgDevPct_nonneg`,
  `relGapPct_runsBest_le_runsAvg`, `runsAvgDevPct_eq_optimalityGap`.
- **Chicago demo ITS witnesses**: `demo_constructGreedySched_isReevrpSolution`,
  `demo_tabuSearch_strict_improve`, `demo_itsRun_isReevrpSolution`.

## Source correspondence

- `content.tex`:
  - Section 5, Algorithm 1 (`\label{alg:its}`, lines 536–570);
  - Section 5.2 (lines 601–616);
  - Section 6.2 (`\label{sec:performance}`, lines 747, 792–803).
-/

@[expose] public section

namespace Papers.arxiv_2112_12769

/-! ### Section 5.2: Tabu search with aspiration criterion -/

section TabuSearch

variable {n : ℕ}

/-- Default short-term tabu tenure `tenure = 20` (`content.tex:608`). -/
def defaultTabuTenure : ℕ := 20
/-- Definitional unfolding of `defaultTabuTenure`. -/
lemma defaultTabuTenure_def : defaultTabuTenure = 20 := rfl

/-- Default non-improving iteration limit `maxiter = 100` (`content.tex:608`). -/
def defaultTabuMaxIter : ℕ := 100
/-- Definitional unfolding of `defaultTabuMaxIter`. -/
lemma defaultTabuMaxIter_def : defaultTabuMaxIter = 100 := rfl

/-- State maintained by Section 5.2 tabu search. -/
@[ext] structure TabuIterate (n : ℕ) where
  /-- Current schedule `(R, κ)`. -/
  current : ReevrpSchedule n
  /-- Best schedule encountered during the current tabu search call. -/
  best : ReevrpSchedule n
  /-- Short-term FIFO memory of recently visited tabu schedules. -/
  tabuList : List (ReevrpSchedule n)
  /-- Consecutive iterations without improving `best`. -/
  noImproveCount : ℕ

/-- Admissibility with aspiration (`content.tex:606`): `s'` is admissible iff `s' ∉ st.tabuList`
or `s'` strictly improves `schedPenalizedCost` over `st.best`. -/
def isTabuAdmissible (N : ReevrpNetwork n) (φQ φT : ℝ) (st : TabuIterate n)
    (s' : ReevrpSchedule n) : Prop :=
  s' ∉ st.tabuList ∨ schedPenalizedCost N φQ φT s' < schedPenalizedCost N φQ φT st.best

/-- Definitional unfolding of `isTabuAdmissible`. -/
lemma isTabuAdmissible_def (N : ReevrpNetwork n) (φQ φT : ℝ) (st : TabuIterate n)
    (s' : ReevrpSchedule n) :
    isTabuAdmissible N φQ φT st s' =
      (s' ∉ st.tabuList ∨ schedPenalizedCost N φQ φT s' < schedPenalizedCost N φQ φT st.best) :=
  rfl

/-- Logical equivalence for `isTabuAdmissible`. -/
@[simp, grind =] theorem isTabuAdmissible_iff (N : ReevrpNetwork n) (φQ φT : ℝ)
    (st : TabuIterate n) (s' : ReevrpSchedule n) :
    isTabuAdmissible N φQ φT st s' ↔
      s' ∉ st.tabuList ∨ schedPenalizedCost N φQ φT s' < schedPenalizedCost N φQ φT st.best :=
  Iff.rfl

/-- Finset of tabu-admissible neighbors of `st.current` in `reevrpNeighborhood N`. -/
noncomputable def admissibleNeighbors (N : ReevrpNetwork n) (φQ φT : ℝ)
    (st : TabuIterate n) : Finset (ReevrpSchedule n) :=
  @Finset.filter (ReevrpSchedule n) (isTabuAdmissible N φQ φT st) (Classical.decPred _)
    (reevrpNeighborhood N st.current)

/-- Definitional unfolding of `admissibleNeighbors`. -/
lemma admissibleNeighbors_def (N : ReevrpNetwork n) (φQ φT : ℝ) (st : TabuIterate n) :
    admissibleNeighbors N φQ φT st =
      @Finset.filter (ReevrpSchedule n) (isTabuAdmissible N φQ φT st) (Classical.decPred _)
        (reevrpNeighborhood N st.current) := rfl

private lemma mem_admissibleNeighbors_iff {N : ReevrpNetwork n} {φQ φT : ℝ}
    {st : TabuIterate n} {s' : ReevrpSchedule n} :
    s' ∈ admissibleNeighbors N φQ φT st ↔
      s' ∈ reevrpNeighborhood N st.current ∧ isTabuAdmissible N φQ φT st s' := by
  rw [admissibleNeighbors_def]
  exact @Finset.mem_filter (ReevrpSchedule n) (isTabuAdmissible N φQ φT st)
    (Classical.decPred _) _ s'

/-- Selects a minimum `schedPenalizedCost` schedule from `admissibleNeighbors`, if nonempty. -/
noncomputable def selectBestAdmissible (N : ReevrpNetwork n) (φQ φT : ℝ)
    (st : TabuIterate n) : Option (ReevrpSchedule n) := by
  classical
  exact if h : (admissibleNeighbors N φQ φT st).Nonempty then
    some (Classical.choose ((admissibleNeighbors N φQ φT st).exists_min_image
      (schedPenalizedCost N φQ φT) h))
  else none

private lemma selectBestAdmissible_spec {N : ReevrpNetwork n} {φQ φT : ℝ}
    {st : TabuIterate n} {s' : ReevrpSchedule n}
    (hs' : selectBestAdmissible N φQ φT st = some s') :
    s' ∈ reevrpNeighborhood N st.current ∧ isTabuAdmissible N φQ φT st s' ∧
      ∀ y ∈ admissibleNeighbors N φQ φT st,
        schedPenalizedCost N φQ φT s' ≤ schedPenalizedCost N φQ φT y := by
  classical rw [selectBestAdmissible] at hs'; split_ifs at hs' with h
  simp only [Option.some.injEq] at hs'
  have hspec := Classical.choose_spec
    ((admissibleNeighbors N φQ φT st).exists_min_image (schedPenalizedCost N φQ φT) h)
  rw [hs'] at hspec
  exact ⟨(mem_admissibleNeighbors_iff.mp hspec.1).1,
    (mem_admissibleNeighbors_iff.mp hspec.1).2, hspec.2⟩

private lemma selectBestAdmissible_some_of_mem {N : ReevrpNetwork n} {φQ φT : ℝ}
    {st : TabuIterate n} {y : ReevrpSchedule n} (hy : y ∈ admissibleNeighbors N φQ φT st) :
    ∃ s', selectBestAdmissible N φQ φT st = some s' ∧
      schedPenalizedCost N φQ φT s' ≤ schedPenalizedCost N φQ φT y := by
  classical
  have hne : (admissibleNeighbors N φQ φT st).Nonempty := ⟨y, hy⟩
  rw [selectBestAdmissible]; split_ifs
  exact ⟨_, rfl, (Classical.choose_spec ((admissibleNeighbors N φQ φT st).exists_min_image
    (schedPenalizedCost N φQ φT) hne)).2 y hy⟩

/-- Inserts `s` at the head of FIFO `tabuList` truncated to at most `tenure` entries. -/
def pushTabu (tenure : ℕ) (s : ReevrpSchedule n) (tabuList : List (ReevrpSchedule n)) :
    List (ReevrpSchedule n) := (s :: tabuList).take tenure

/-- Definitional unfolding of `pushTabu`. -/
lemma pushTabu_def (tenure : ℕ) (s : ReevrpSchedule n) (tabuList : List (ReevrpSchedule n)) :
    pushTabu tenure s tabuList = (s :: tabuList).take tenure := rfl

/-- State update given the chosen admissible neighbor (if any). -/
noncomputable def tabuTransition (N : ReevrpNetwork n) (φQ φT : ℝ) (tenure : ℕ)
    (st : TabuIterate n) : Option (ReevrpSchedule n) → TabuIterate n
  | none => { st with noImproveCount := st.noImproveCount + 1 }
  | some s' => by
    classical
    exact if schedPenalizedCost N φQ φT s' < schedPenalizedCost N φQ φT st.best then
      { current := s', best := s', tabuList := pushTabu tenure s' st.tabuList, noImproveCount := 0 }
    else
      { current := s', best := st.best, tabuList := pushTabu tenure s' st.tabuList,
        noImproveCount := st.noImproveCount + 1 }

/-- One iteration of Section 5.2 tabu search (`content.tex:603-613`). -/
noncomputable def tabuStep (N : ReevrpNetwork n) (φQ φT : ℝ) (tenure : ℕ)
    (st : TabuIterate n) : TabuIterate n :=
  tabuTransition N φQ φT tenure st (selectBestAdmissible N φQ φT st)

/-- Definitional unfolding of `tabuStep`. -/
lemma tabuStep_def (N : ReevrpNetwork n) (φQ φT : ℝ) (tenure : ℕ) (st : TabuIterate n) :
    tabuStep N φQ φT tenure st =
      tabuTransition N φQ φT tenure st (selectBestAdmissible N φQ φT st) := rfl

/-- Bounded-fuel tabu search loop terminating when `noImproveCount ≥ maxIter` or `stepCap = 0`. -/
noncomputable def tabuLoop (N : ReevrpNetwork n) (φQ φT : ℝ) (tenure maxIter : ℕ) :
    ℕ → TabuIterate n → TabuIterate n
  | 0, st => st
  | stepCap + 1, st =>
    if st.noImproveCount < maxIter then
      tabuLoop N φQ φT tenure maxIter stepCap (tabuStep N φQ φT tenure st)
    else st

/-- Zero-fuel base equation for `tabuLoop`. -/
@[simp, grind =] theorem tabuLoop_zero (N : ReevrpNetwork n) (φQ φT : ℝ) (tenure maxIter : ℕ)
    (st : TabuIterate n) : tabuLoop N φQ φT tenure maxIter 0 st = st := rfl

/-- Step equation for `tabuLoop`. -/
theorem tabuLoop_succ (N : ReevrpNetwork n) (φQ φT : ℝ) (tenure maxIter stepCap : ℕ)
    (st : TabuIterate n) :
    tabuLoop N φQ φT tenure maxIter (stepCap + 1) st =
      if st.noImproveCount < maxIter then
        tabuLoop N φQ φT tenure maxIter stepCap (tabuStep N φQ φT tenure st)
      else st := rfl

/-- Section 5.2 tabu search procedure returning the best schedule found from `s₀`. -/
noncomputable def tabuSearch (N : ReevrpNetwork n) (φQ φT : ℝ) (tenure maxIter stepCap : ℕ)
    (s₀ : ReevrpSchedule n) : ReevrpSchedule n :=
  (tabuLoop N φQ φT tenure maxIter stepCap ⟨s₀, s₀, [], 0⟩).best

/-- Definitional unfolding of `tabuSearch`. -/
lemma tabuSearch_def (N : ReevrpNetwork n) (φQ φT : ℝ) (tenure maxIter stepCap : ℕ)
    (s₀ : ReevrpSchedule n) :
    tabuSearch N φQ φT tenure maxIter stepCap s₀ =
      (tabuLoop N φQ φT tenure maxIter stepCap ⟨s₀, s₀, [], 0⟩).best := rfl

/-- `tabuStep` preserves semi-feasibility of both `current` and `best`. -/
theorem tabuStep_preserves_isSemiFeasible {N : ReevrpNetwork n} (φQ φT : ℝ) (tenure : ℕ)
    {st : TabuIterate n} (hc : N.IsSemiFeasible st.current) (hb : N.IsSemiFeasible st.best) :
    N.IsSemiFeasible (tabuStep N φQ φT tenure st).current ∧
      N.IsSemiFeasible (tabuStep N φQ φT tenure st).best := by
  classical rw [tabuStep_def]
  rcases hsel : selectBestAdmissible N φQ φT st with _ | s'
  · exact ⟨hc, hb⟩
  · have hs' := isSemiFeasible_of_mem_reevrpNeighborhood hc (selectBestAdmissible_spec hsel).1
    dsimp only [tabuTransition]; split_ifs; exacts [⟨hs', hs'⟩, ⟨hs', hb⟩]

/-- `tabuStep` never worsens the penalized cost of `best`. -/
theorem tabuStep_best_penalizedCost_le (N : ReevrpNetwork n) (φQ φT : ℝ) (tenure : ℕ)
    (st : TabuIterate n) :
    schedPenalizedCost N φQ φT (tabuStep N φQ φT tenure st).best ≤
      schedPenalizedCost N φQ φT st.best := by
  classical rw [tabuStep_def]
  rcases hsel : selectBestAdmissible N φQ φT st with _ | s'
  · exact le_rfl
  · dsimp only [tabuTransition]; split_ifs with hlt; exacts [hlt.le, le_rfl]

/-- `tabuStep` keeps the tabu list length bounded by `tenure`. -/
theorem tabuStep_tabuList_length_le (N : ReevrpNetwork n) (φQ φT : ℝ) (tenure : ℕ)
    {st : TabuIterate n} (hlen : st.tabuList.length ≤ tenure) :
    (tabuStep N φQ φT tenure st).tabuList.length ≤ tenure := by
  classical rw [tabuStep_def]
  rcases hsel : selectBestAdmissible N φQ φT st with _ | s'
  · exact hlen
  · dsimp only [tabuTransition]; split_ifs <;> simp [pushTabu_def, List.length_take]

/-- Aspiration override (`content.tex:606`): if any neighbor `y ∈ reevrpNeighborhood` strictly
improves `st.best`, `tabuStep` strictly improves `best` and resets `noImproveCount` to `0`. -/
theorem tabuStep_aspiration_improves {N : ReevrpNetwork n} {φQ φT : ℝ} (tenure : ℕ)
    {st : TabuIterate n} {y : ReevrpSchedule n} (hy : y ∈ reevrpNeighborhood N st.current)
    (hlt : schedPenalizedCost N φQ φT y < schedPenalizedCost N φQ φT st.best) :
    schedPenalizedCost N φQ φT (tabuStep N φQ φT tenure st).best <
        schedPenalizedCost N φQ φT st.best ∧
      (tabuStep N φQ φT tenure st).noImproveCount = 0 := by
  classical
  obtain ⟨s', hs', hle⟩ := selectBestAdmissible_some_of_mem
    (mem_admissibleNeighbors_iff.mpr ⟨hy, Or.inr hlt⟩)
  have hs'_lt : schedPenalizedCost N φQ φT s' < schedPenalizedCost N φQ φT st.best :=
    hle.trans_lt hlt
  rw [tabuStep_def, hs']; dsimp only [tabuTransition]
  split_ifs
  exact ⟨hs'_lt, rfl⟩

/-- `tabuLoop` preserves semi-feasibility of both `current` and `best`. -/
theorem tabuLoop_preserves_isSemiFeasible {N : ReevrpNetwork n} (φQ φT : ℝ)
    (tenure maxIter : ℕ) :
    ∀ (stepCap : ℕ) {st : TabuIterate n},
      N.IsSemiFeasible st.current → N.IsSemiFeasible st.best →
      N.IsSemiFeasible (tabuLoop N φQ φT tenure maxIter stepCap st).current ∧
        N.IsSemiFeasible (tabuLoop N φQ φT tenure maxIter stepCap st).best
  | 0, _, hc, hb => ⟨hc, hb⟩
  | stepCap + 1, st, hc, hb => by
    rw [tabuLoop_succ]; split_ifs
    · obtain ⟨hc', hb'⟩ := tabuStep_preserves_isSemiFeasible φQ φT tenure hc hb
      exact tabuLoop_preserves_isSemiFeasible φQ φT tenure maxIter stepCap hc' hb'
    · exact ⟨hc, hb⟩

/-- `tabuLoop` never worsens the penalized cost of `best`. -/
theorem tabuLoop_best_penalizedCost_le (N : ReevrpNetwork n) (φQ φT : ℝ)
    (tenure maxIter : ℕ) :
    ∀ (stepCap : ℕ) (st : TabuIterate n),
      schedPenalizedCost N φQ φT (tabuLoop N φQ φT tenure maxIter stepCap st).best ≤
        schedPenalizedCost N φQ φT st.best
  | 0, _ => le_rfl
  | stepCap + 1, st => by
    rw [tabuLoop_succ]; split_ifs
    · exact (tabuLoop_best_penalizedCost_le N φQ φT tenure maxIter stepCap _).trans
        (tabuStep_best_penalizedCost_le N φQ φT tenure st)
    · exact le_rfl

/-- `tabuSearch` preserves semi-feasibility from any semi-feasible starting schedule `s₀`. -/
theorem tabuSearch_isSemiFeasible {N : ReevrpNetwork n} (φQ φT : ℝ)
    (tenure maxIter stepCap : ℕ) {s₀ : ReevrpSchedule n} (hs₀ : N.IsSemiFeasible s₀) :
    N.IsSemiFeasible (tabuSearch N φQ φT tenure maxIter stepCap s₀) := by
  rw [tabuSearch_def]
  exact (tabuLoop_preserves_isSemiFeasible φQ φT tenure maxIter stepCap hs₀ hs₀).2

/-- `tabuSearch` never worsens penalized cost relative to `s₀`. -/
theorem tabuSearch_best_penalizedCost_le (N : ReevrpNetwork n) (φQ φT : ℝ)
    (tenure maxIter stepCap : ℕ) (s₀ : ReevrpSchedule n) :
    schedPenalizedCost N φQ φT (tabuSearch N φQ φT tenure maxIter stepCap s₀) ≤
      schedPenalizedCost N φQ φT s₀ :=
  tabuLoop_best_penalizedCost_le N φQ φT tenure maxIter stepCap ⟨s₀, s₀, [], 0⟩

private lemma tabuStep_best_eq_of_lt {N : ReevrpNetwork n} {φQ φT : ℝ} (tenure : ℕ)
    {st : TabuIterate n} {y : ReevrpSchedule n} (hy : y ∈ reevrpNeighborhood N st.current)
    (hlt : schedPenalizedCost N φQ φT y < schedPenalizedCost N φQ φT st.best) :
    ∃ s', (tabuStep N φQ φT tenure st).best = s' ∧
      schedPenalizedCost N φQ φT s' ≤ schedPenalizedCost N φQ φT y ∧
      schedPenalizedCost N φQ φT s' < schedPenalizedCost N φQ φT st.best := by
  classical
  obtain ⟨s', hs', hle_y⟩ := selectBestAdmissible_some_of_mem
    (mem_admissibleNeighbors_iff.mpr ⟨hy, Or.inr hlt⟩)
  have hs'_lt : schedPenalizedCost N φQ φT s' < schedPenalizedCost N φQ φT st.best :=
    hle_y.trans_lt hlt
  refine ⟨s', ?_, hle_y, hs'_lt⟩
  rw [tabuStep_def, hs']; dsimp only [tabuTransition]; split_ifs; rfl

/-- If `s₀` has a strictly improving neighbor `y ∈ reevrpNeighborhood N s₀`, then for `0 < maxIter`
and `0 < stepCap`, `tabuSearch` strictly improves `s₀` and achieves cost at most `y`'s cost. -/
theorem tabuSearch_aspiration_improves {N : ReevrpNetwork n} {φQ φT : ℝ}
    (tenure : ℕ) {maxIter stepCap : ℕ} (hmax : 0 < maxIter) (hcap : 0 < stepCap)
    {s₀ y : ReevrpSchedule n} (hy : y ∈ reevrpNeighborhood N s₀)
    (hlt : schedPenalizedCost N φQ φT y < schedPenalizedCost N φQ φT s₀) :
    schedPenalizedCost N φQ φT (tabuSearch N φQ φT tenure maxIter stepCap s₀) ≤
        schedPenalizedCost N φQ φT y ∧
      schedPenalizedCost N φQ φT (tabuSearch N φQ φT tenure maxIter stepCap s₀) <
        schedPenalizedCost N φQ φT s₀ := by
  obtain ⟨k, rfl⟩ : ∃ k, stepCap = k + 1 := ⟨stepCap - 1, by omega⟩
  rw [tabuSearch_def, tabuLoop_succ]
  have hpos : (⟨s₀, s₀, [], 0⟩ : TabuIterate n).noImproveCount < maxIter := hmax
  simp only [hpos, ↓reduceIte]
  obtain ⟨s', hstep_eq, hle_y, hs'_lt⟩ :=
    tabuStep_best_eq_of_lt tenure (st := ⟨s₀, s₀, [], 0⟩) hy hlt
  have hle_step : schedPenalizedCost N φQ φT
      (tabuLoop N φQ φT tenure maxIter k (tabuStep N φQ φT tenure ⟨s₀, s₀, [], 0⟩)).best ≤
      schedPenalizedCost N φQ φT s' := by
    calc schedPenalizedCost N φQ φT
          (tabuLoop N φQ φT tenure maxIter k (tabuStep N φQ φT tenure ⟨s₀, s₀, [], 0⟩)).best
        ≤ schedPenalizedCost N φQ φT (tabuStep N φQ φT tenure ⟨s₀, s₀, [], 0⟩).best :=
          tabuLoop_best_penalizedCost_le N φQ φT tenure maxIter k _
      _ = schedPenalizedCost N φQ φT s' := by rw [hstep_eq]
  exact ⟨hle_step.trans hle_y, hle_step.trans_lt hs'_lt⟩

end TabuSearch


/-! ### Algorithm 1 ITS, VNS/GVNS bridges, and Section 6.2 metrics -/

section Algorithm1AndVnsBridges

variable {n : ℕ}

/-- State of the inner perturbation-and-tabu loop in Algorithm 1 (`content.tex:546-559`). -/
@[ext] structure ItsIterate (n : ℕ) where
  /-- Current working schedule `(R, κ)`. -/
  current : ReevrpSchedule n
  /-- Best schedule found in the current restart phase `(R', κ')`. -/
  temp : ReevrpSchedule n
  /-- Global best schedule found `(R*, κ*)`. -/
  best : ReevrpSchedule n
  /-- Non-improving perturbation counter compared against `restart`. -/
  noImproveRestart : ℕ

/-- State update of Algorithm 1 after perturbation and tabu search (`content.tex:550-558`). -/
noncomputable def itsAdvance (N : ReevrpNetwork n) (φQ φT : ℝ)
    (st : ItsIterate n) (improved : ReevrpSchedule n) : ItsIterate n := by
  classical
  let best' := if schedPenalizedCost N φQ φT improved < schedPenalizedCost N φQ φT st.best then
    improved else st.best
  exact if schedPenalizedCost N φQ φT improved < schedPenalizedCost N φQ φT st.temp then
    { current := improved, temp := improved, best := best', noImproveRestart := 0 }
  else
    { current := improved, temp := st.temp, best := best',
      noImproveRestart := st.noImproveRestart + 1 }

/-- One inner perturbation + tabu-search step of Algorithm 1 (`content.tex:548-558`). -/
noncomputable def itsInnerStep (N : ReevrpNetwork n) (φQ φT perturbFactor : ℝ)
    (rcl tenure maxIter tabuStepCap : ℕ) (wCost wCap wDur : ℝ) (pick : ℕ → ℕ)
    (st : ItsIterate n) (seed : ℕ) : ItsIterate n :=
  itsAdvance N φQ φT st (tabuSearch N φQ φT tenure maxIter tabuStepCap
    (perturbSched N perturbFactor rcl wCost wCap wDur (fun k ↦ pick (seed + k)) st.current))

/-- Definitional unfolding of `itsInnerStep`. -/
lemma itsInnerStep_def (N : ReevrpNetwork n) (φQ φT perturbFactor : ℝ)
    (rcl tenure maxIter tabuStepCap : ℕ) (wCost wCap wDur : ℝ) (pick : ℕ → ℕ)
    (st : ItsIterate n) (seed : ℕ) :
    itsInnerStep N φQ φT perturbFactor rcl tenure maxIter tabuStepCap wCost wCap wDur pick
        st seed =
      itsAdvance N φQ φT st (tabuSearch N φQ φT tenure maxIter tabuStepCap
        (perturbSched N perturbFactor rcl wCost wCap wDur
          (fun k ↦ pick (seed + k)) st.current)) := rfl

/-- Bounded inner perturbation loop of Algorithm 1 (`content.tex:547-559`). -/
noncomputable def itsInnerLoop (N : ReevrpNetwork n) (φQ φT perturbFactor : ℝ)
    (rcl tenure maxIter restart tabuStepCap : ℕ) (wCost wCap wDur : ℝ) (pick : ℕ → ℕ) :
    ℕ → ℕ → ItsIterate n → ItsIterate n
  | 0, _, st => st
  | innerCap + 1, seed, st =>
    if st.noImproveRestart < restart then
      itsInnerLoop N φQ φT perturbFactor rcl tenure maxIter restart tabuStepCap
        wCost wCap wDur pick innerCap (seed + 1)
        (itsInnerStep N φQ φT perturbFactor rcl tenure maxIter tabuStepCap
          wCost wCap wDur pick st seed)
    else st

/-- Zero-fuel base equation for `itsInnerLoop`. -/
@[simp, grind =] theorem itsInnerLoop_zero (N : ReevrpNetwork n) (φQ φT perturbFactor : ℝ)
    (rcl tenure maxIter restart tabuStepCap : ℕ) (wCost wCap wDur : ℝ) (pick : ℕ → ℕ)
    (seed : ℕ) (st : ItsIterate n) :
    itsInnerLoop N φQ φT perturbFactor rcl tenure maxIter restart tabuStepCap
      wCost wCap wDur pick 0 seed st = st := rfl

/-- Step equation for `itsInnerLoop`. -/
theorem itsInnerLoop_succ (N : ReevrpNetwork n) (φQ φT perturbFactor : ℝ)
    (rcl tenure maxIter restart tabuStepCap innerCap seed : ℕ) (wCost wCap wDur : ℝ)
    (pick : ℕ → ℕ) (st : ItsIterate n) :
    itsInnerLoop N φQ φT perturbFactor rcl tenure maxIter restart tabuStepCap
        wCost wCap wDur pick (innerCap + 1) seed st =
      if st.noImproveRestart < restart then
        itsInnerLoop N φQ φT perturbFactor rcl tenure maxIter restart tabuStepCap
          wCost wCap wDur pick innerCap (seed + 1)
          (itsInnerStep N φQ φT perturbFactor rcl tenure maxIter tabuStepCap
            wCost wCap wDur pick st seed)
      else st := rfl

/-- Full Algorithm 1 (`\label{alg:its}`, `content.tex:544-560`): constructs an initial schedule,
applies tabu search, runs `itsInnerLoop`, and repeats for `outerRounds` restarts. -/
noncomputable def itsRun (N : ReevrpNetwork n) (φQ φT perturbFactor : ℝ)
    (rcl tenure maxIter restart tabuStepCap innerCap : ℕ) (wCost wCap wDur : ℝ)
    (pick : ℕ → ℕ) : ℕ → ℕ → Option (ReevrpSchedule n) → ReevrpSchedule n
  | 0, _, bestOpt => bestOpt.getD (emptySchedule n)
  | outerRounds + 1, seed, bestOpt =>
    let sInit := constructGreedySched N rcl wCost wCap wDur (fun k ↦ pick (seed + k))
    let sTabu := tabuSearch N φQ φT tenure maxIter tabuStepCap sInit
    let best0 := match bestOpt with
      | none => sTabu
      | some b => by classical exact
          if schedPenalizedCost N φQ φT sTabu < schedPenalizedCost N φQ φT b then sTabu else b
    let stEnd := itsInnerLoop N φQ φT perturbFactor rcl tenure maxIter restart tabuStepCap
      wCost wCap wDur pick innerCap (seed + 1) ⟨sTabu, sTabu, best0, 0⟩
    itsRun N φQ φT perturbFactor rcl tenure maxIter restart tabuStepCap innerCap
      wCost wCap wDur pick outerRounds (seed + innerCap + 1) (some stEnd.best)

/-- Zero-round base equation for `itsRun`. -/
@[simp, grind =] theorem itsRun_zero (N : ReevrpNetwork n) (φQ φT perturbFactor : ℝ)
    (rcl tenure maxIter restart tabuStepCap innerCap seed : ℕ) (wCost wCap wDur : ℝ)
    (pick : ℕ → ℕ) (bestOpt : Option (ReevrpSchedule n)) :
    itsRun N φQ φT perturbFactor rcl tenure maxIter restart tabuStepCap innerCap wCost wCap wDur
      pick 0 seed bestOpt = bestOpt.getD (emptySchedule n) := rfl

/-- Step equation for `itsRun`. -/
theorem itsRun_succ (N : ReevrpNetwork n) (φQ φT perturbFactor : ℝ)
    (rcl tenure maxIter restart tabuStepCap innerCap outerRounds seed : ℕ)
    (wCost wCap wDur : ℝ) (pick : ℕ → ℕ) (bestOpt : Option (ReevrpSchedule n)) :
    itsRun N φQ φT perturbFactor rcl tenure maxIter restart tabuStepCap innerCap wCost wCap wDur
        pick (outerRounds + 1) seed bestOpt =
      let sInit := constructGreedySched N rcl wCost wCap wDur (fun k ↦ pick (seed + k))
      let sTabu := tabuSearch N φQ φT tenure maxIter tabuStepCap sInit
      let best0 := match bestOpt with
        | none => sTabu
        | some b => by classical exact
            if schedPenalizedCost N φQ φT sTabu < schedPenalizedCost N φQ φT b then sTabu else b
      let stEnd := itsInnerLoop N φQ φT perturbFactor rcl tenure maxIter restart tabuStepCap
        wCost wCap wDur pick innerCap (seed + 1) ⟨sTabu, sTabu, best0, 0⟩
      itsRun N φQ φT perturbFactor rcl tenure maxIter restart tabuStepCap innerCap
        wCost wCap wDur pick outerRounds (seed + innerCap + 1) (some stEnd.best) := rfl

/-- `itsInnerStep` preserves semi-feasibility of `current`, `temp`, and `best`. -/
theorem itsInnerStep_preserves_isSemiFeasible {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n)
    (hfleet : 0 < n → 0 < N.fleetAvail .hybrid + N.fleetAvail .conventional)
    (φQ φT perturbFactor : ℝ) (rcl tenure maxIter tabuStepCap : ℕ)
    (wCost wCap wDur : ℝ) (pick : ℕ → ℕ) {st : ItsIterate n}
    (hc : N.IsSemiFeasible st.current) (ht : N.IsSemiFeasible st.temp)
    (hb : N.IsSemiFeasible st.best) (seed : ℕ) :
    let st' := itsInnerStep N φQ φT perturbFactor rcl tenure maxIter tabuStepCap
      wCost wCap wDur pick st seed
    N.IsSemiFeasible st'.current ∧ N.IsSemiFeasible st'.temp ∧ N.IsSemiFeasible st'.best := by
  classical rw [itsInnerStep_def]
  have hi := tabuSearch_isSemiFeasible φQ φT tenure maxIter tabuStepCap
    (perturbSched_isSemiFeasible hgraph hfleet hc perturbFactor rcl wCost wCap wDur
      (fun k ↦ pick (seed + k)))
  dsimp only [itsAdvance]; split_ifs <;> refine ⟨hi, ?_, ?_⟩ <;> assumption

/-- `itsInnerStep` never worsens `best`'s penalized cost. -/
theorem itsInnerStep_best_penalizedCost_le (N : ReevrpNetwork n) (φQ φT perturbFactor : ℝ)
    (rcl tenure maxIter tabuStepCap : ℕ) (wCost wCap wDur : ℝ) (pick : ℕ → ℕ)
    (st : ItsIterate n) (seed : ℕ) :
    schedPenalizedCost N φQ φT
        (itsInnerStep N φQ φT perturbFactor rcl tenure maxIter tabuStepCap
          wCost wCap wDur pick st seed).best ≤
      schedPenalizedCost N φQ φT st.best := by
  classical rw [itsInnerStep_def]; dsimp only [itsAdvance]
  split_ifs <;> first | exact le_rfl | exact le_of_lt ‹_ < schedPenalizedCost N φQ φT st.best›

/-- `itsInnerLoop` preserves semi-feasibility of `current`, `temp`, and `best`. -/
theorem itsInnerLoop_preserves_isSemiFeasible {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n)
    (hfleet : 0 < n → 0 < N.fleetAvail .hybrid + N.fleetAvail .conventional)
    (φQ φT perturbFactor : ℝ) (rcl tenure maxIter restart tabuStepCap : ℕ)
    (wCost wCap wDur : ℝ) (pick : ℕ → ℕ) :
    ∀ (innerCap seed : ℕ) {st : ItsIterate n},
      N.IsSemiFeasible st.current → N.IsSemiFeasible st.temp → N.IsSemiFeasible st.best →
      let st' := itsInnerLoop N φQ φT perturbFactor rcl tenure maxIter restart tabuStepCap
        wCost wCap wDur pick innerCap seed st
      N.IsSemiFeasible st'.current ∧ N.IsSemiFeasible st'.temp ∧ N.IsSemiFeasible st'.best
  | 0, _, _, hc, ht, hb => ⟨hc, ht, hb⟩
  | innerCap + 1, seed, st, hc, ht, hb => by
    rw [itsInnerLoop_succ]; split_ifs
    · obtain ⟨hc', ht', hb'⟩ := itsInnerStep_preserves_isSemiFeasible hgraph hfleet
        φQ φT perturbFactor rcl tenure maxIter tabuStepCap wCost wCap wDur pick hc ht hb seed
      exact itsInnerLoop_preserves_isSemiFeasible hgraph hfleet φQ φT perturbFactor
        rcl tenure maxIter restart tabuStepCap wCost wCap wDur pick innerCap (seed + 1)
        hc' ht' hb'
    · exact ⟨hc, ht, hb⟩

/-- `itsInnerLoop` never worsens `best`'s penalized cost. -/
theorem itsInnerLoop_best_penalizedCost_le (N : ReevrpNetwork n) (φQ φT perturbFactor : ℝ)
    (rcl tenure maxIter restart tabuStepCap : ℕ) (wCost wCap wDur : ℝ) (pick : ℕ → ℕ) :
    ∀ (innerCap seed : ℕ) (st : ItsIterate n),
      schedPenalizedCost N φQ φT
          (itsInnerLoop N φQ φT perturbFactor rcl tenure maxIter restart tabuStepCap
            wCost wCap wDur pick innerCap seed st).best ≤
        schedPenalizedCost N φQ φT st.best
  | 0, _, _ => le_rfl
  | innerCap + 1, seed, st => by
    rw [itsInnerLoop_succ]; split_ifs
    · exact (itsInnerLoop_best_penalizedCost_le N φQ φT perturbFactor rcl tenure maxIter restart
        tabuStepCap wCost wCap wDur pick innerCap (seed + 1) _).trans
        (itsInnerStep_best_penalizedCost_le N φQ φT perturbFactor rcl tenure maxIter tabuStepCap
          wCost wCap wDur pick st seed)
    · exact le_rfl

/-- `itsRun` preserves semi-feasibility whenever every seed in `bestOpt` is semi-feasible and
either `0 < outerRounds` or `bestOpt.isSome`. -/
theorem itsRun_isSemiFeasible {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n)
    (hfleet : 0 < n → 0 < N.fleetAvail .hybrid + N.fleetAvail .conventional)
    (φQ φT perturbFactor : ℝ) (rcl tenure maxIter restart tabuStepCap innerCap : ℕ)
    (wCost wCap wDur : ℝ) (pick : ℕ → ℕ) :
    ∀ (outerRounds seed : ℕ) (bestOpt : Option (ReevrpSchedule n)),
      (∀ b, bestOpt = some b → N.IsSemiFeasible b) → (0 < outerRounds ∨ bestOpt.isSome) →
      N.IsSemiFeasible (itsRun N φQ φT perturbFactor rcl tenure maxIter restart tabuStepCap
        innerCap wCost wCap wDur pick outerRounds seed bestOpt)
  | 0, _, none, _, hne => by simp at hne
  | 0, _, some b, hbest, _ => hbest b rfl
  | outerRounds + 1, seed, bestOpt, hbest, _ => by
    rw [itsRun_succ]
    have hsTabu := tabuSearch_isSemiFeasible φQ φT tenure maxIter tabuStepCap
      (constructGreedySched_isSemiFeasible hgraph hfleet rcl wCost wCap wDur
        (fun k ↦ pick (seed + k)))
    refine itsRun_isSemiFeasible hgraph hfleet φQ φT perturbFactor rcl tenure maxIter restart
      tabuStepCap innerCap wCost wCap wDur pick outerRounds (seed + innerCap + 1) _
      (fun b' hb' ↦ ?_) (Or.inr rfl)
    injection hb' with heq
    rw [← heq]
    refine (itsInnerLoop_preserves_isSemiFeasible hgraph hfleet φQ φT perturbFactor
      rcl tenure maxIter restart tabuStepCap wCost wCap wDur pick innerCap (seed + 1)
      hsTabu hsTabu ?_).2.2
    cases bestOpt with
    | none => exact hsTabu
    | some b => classical dsimp only; split_ifs; exacts [hsTabu, hbest b rfl]

/-- Unseeded `itsRun` (`bestOpt = none`, `0 < outerRounds`) outputs a semi-feasible schedule. -/
theorem itsRun_none_isSemiFeasible {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n)
    (hfleet : 0 < n → 0 < N.fleetAvail .hybrid + N.fleetAvail .conventional)
    (φQ φT perturbFactor : ℝ) (rcl tenure maxIter restart tabuStepCap innerCap : ℕ)
    (wCost wCap wDur : ℝ) (pick : ℕ → ℕ) {outerRounds : ℕ} (hout : 0 < outerRounds)
    (seed : ℕ) :
    N.IsSemiFeasible (itsRun N φQ φT perturbFactor rcl tenure maxIter restart tabuStepCap
      innerCap wCost wCap wDur pick outerRounds seed none) :=
  itsRun_isSemiFeasible hgraph hfleet φQ φT perturbFactor rcl tenure maxIter restart tabuStepCap
    innerCap wCost wCap wDur pick outerRounds seed none (fun _ h ↦ by simp at h) (Or.inl hout)

/-- `itsRun` starting from seed `some b` never worsens `b`'s penalized cost. -/
theorem itsRun_penalizedCost_le_of_some (N : ReevrpNetwork n) (φQ φT perturbFactor : ℝ)
    (rcl tenure maxIter restart tabuStepCap innerCap : ℕ) (wCost wCap wDur : ℝ)
    (pick : ℕ → ℕ) :
    ∀ (outerRounds seed : ℕ) (b : ReevrpSchedule n),
      schedPenalizedCost N φQ φT (itsRun N φQ φT perturbFactor rcl tenure maxIter restart
        tabuStepCap innerCap wCost wCap wDur pick outerRounds seed (some b)) ≤
      schedPenalizedCost N φQ φT b
  | 0, _, _ => le_rfl
  | outerRounds + 1, seed, b => by
    classical
    rw [itsRun_succ]
    refine (itsRun_penalizedCost_le_of_some N φQ φT perturbFactor rcl tenure maxIter restart
      tabuStepCap innerCap wCost wCap wDur pick outerRounds (seed + innerCap + 1) _).trans ?_
    refine (itsInnerLoop_best_penalizedCost_le N φQ φT perturbFactor rcl tenure maxIter restart
      tabuStepCap wCost wCap wDur pick innerCap (seed + 1) _).trans ?_
    dsimp only; split_ifs with hlt; exacts [hlt.le, le_rfl]

/-- `itsRun` starting from `none` with `outerRounds + 1` never worsens the penalized cost of the
first constructed schedule. -/
theorem itsRun_penalizedCost_le_of_none (N : ReevrpNetwork n) (φQ φT perturbFactor : ℝ)
    (rcl tenure maxIter restart tabuStepCap innerCap : ℕ) (wCost wCap wDur : ℝ)
    (pick : ℕ → ℕ) (outerRounds seed : ℕ) :
    schedPenalizedCost N φQ φT (itsRun N φQ φT perturbFactor rcl tenure maxIter restart
        tabuStepCap innerCap wCost wCap wDur pick (outerRounds + 1) seed none) ≤
      schedPenalizedCost N φQ φT (constructGreedySched N rcl wCost wCap wDur
        (fun k ↦ pick (seed + k))) := by
  rw [itsRun_succ]
  refine (itsRun_penalizedCost_le_of_some N φQ φT perturbFactor rcl tenure maxIter restart
    tabuStepCap innerCap wCost wCap wDur pick outerRounds (seed + innerCap + 1) _).trans ?_
  refine (itsInnerLoop_best_penalizedCost_le N φQ φT perturbFactor rcl tenure maxIter restart
    tabuStepCap wCost wCap wDur pick innerCap (seed + 1) _).trans ?_
  exact tabuSearch_best_penalizedCost_le N φQ φT tenure maxIter tabuStepCap _

/-- Individual elementary move finset for neighborhood index `k : Fin 6`. -/
def familyFinset (s : ReevrpSchedule n) : Fin 6 → Finset (ReevrpSchedule n)
  | ⟨0, _⟩ => intraFinset s (relocateIntra s)
  | ⟨1, _⟩ => interFinset s 0 1 (relocateInter s)
  | ⟨2, _⟩ => intraFinset s (exchangeIntra s)
  | ⟨3, _⟩ => interFinset s 0 0 (exchangeInter s)
  | ⟨4, _⟩ => intraFinset s (twoOptIntra s)
  | ⟨5, _⟩ => interFinset s 1 1 (twoOptInter s)

private lemma mem_reevrpNeighborhood_of_familyFinset {N : ReevrpNetwork n}
    {s s' : ReevrpSchedule n} {k : Fin 6} (hm : s' ∈ familyFinset s k)
    (hchain : ∀ f : Fin s'.fleetSize, (s'.routes f).IsChain N.graph.Adj) :
    s' ∈ reevrpNeighborhood N s := by
  rw [reevrpNeighborhood_def]
  refine (@Finset.mem_filter (ReevrpSchedule n)
    (fun x ↦ ∀ f : Fin x.fleetSize, (x.routes f).IsChain N.graph.Adj)
    (Classical.decPred _) _ s').mpr ⟨?_, hchain⟩
  fin_cases k
  · iterate 5 apply Finset.mem_union_left
    exact hm
  · iterate 4 apply Finset.mem_union_left
    exact Finset.mem_union_right _ hm
  · iterate 3 apply Finset.mem_union_left
    exact Finset.mem_union_right _ hm
  · iterate 2 apply Finset.mem_union_left
    exact Finset.mem_union_right _ hm
  · apply Finset.mem_union_left
    exact Finset.mem_union_right _ hm
  · exact Finset.mem_union_right _ hm

/-- Six best-neighbor VRP neighborhood operators (`Fin 6 → ReevrpSchedule n → ReevrpSchedule n`)
bridging `TabuMoves` to `Optimization.vndLoop` and `Optimization.gvnsRun`. -/
noncomputable def reevrpNeighborhoodOps (N : ReevrpNetwork n) (φQ φT : ℝ)
    (k : Fin 6) (s : ReevrpSchedule n) : ReevrpSchedule n := by
  classical
  let cands := @Finset.filter (ReevrpSchedule n)
    (fun s' ↦ ∀ f : Fin s'.fleetSize, (s'.routes f).IsChain N.graph.Adj)
    (Classical.decPred _) (familyFinset s k)
  exact if h : cands.Nonempty then
    Classical.choose (cands.exists_min_image (schedPenalizedCost N φQ φT) h)
  else s

/-- Every operator in `reevrpNeighborhoodOps` preserves semi-feasibility. -/
theorem reevrpNeighborhoodOps_preserves_isSemiFeasible (N : ReevrpNetwork n) (φQ φT : ℝ)
    (k : Fin 6) (s : ReevrpSchedule n) (hs : N.IsSemiFeasible s) :
    N.IsSemiFeasible (reevrpNeighborhoodOps N φQ φT k s) := by
  classical
  rw [reevrpNeighborhoodOps]
  split_ifs with h
  · have hm := (Classical.choose_spec (Finset.exists_min_image _ (schedPenalizedCost N φQ φT) h)).1
    rcases (@Finset.mem_filter (ReevrpSchedule n)
      (fun s' ↦ ∀ f : Fin s'.fleetSize, (s'.routes f).IsChain N.graph.Adj)
      (Classical.decPred _) _ _).mp hm with ⟨hfam, hch⟩
    exact isSemiFeasible_of_mem_reevrpNeighborhood hs
      (mem_reevrpNeighborhood_of_familyFinset hfam hch)
  · exact hs

section
open PaperLib

/-- VND preserves semi-feasibility on REEVRP schedules. -/
theorem reevrp_vndLoop_preserves_isSemiFeasible (N : ReevrpNetwork n) (φQ φT : ℝ)
    (fuel : ℕ) {s : ReevrpSchedule n} (hs : N.IsSemiFeasible s) :
    N.IsSemiFeasible
      (Optimization.vndLoop (schedPenalizedCost N φQ φT) (reevrpNeighborhoodOps N φQ φT)
        fuel s).2 :=
  Optimization.vndLoop_preserves (reevrpNeighborhoodOps_preserves_isSemiFeasible N φQ φT) fuel hs

/-- VND finite-image convergence (`Optimization.exists_vndLoop_converged_of_finite`)
for REEVRP schedules under `schedPenalizedCost`. -/
theorem reevrp_exists_vndLoop_converged (N : ReevrpNetwork n) (φQ φT : ℝ)
    {s : ReevrpSchedule n} (hs : N.IsSemiFeasible s) :
    ∃ fuel ≤ ((schedPenalizedCost N φQ φT) '' {y | N.IsSemiFeasible y}).ncard,
      (Optimization.vndLoop (schedPenalizedCost N φQ φT)
        (reevrpNeighborhoodOps N φQ φT) fuel s).1 = true ∧
      N.IsSemiFeasible (Optimization.vndLoop (schedPenalizedCost N φQ φT)
        (reevrpNeighborhoodOps N φQ φT) fuel s).2 ∧
      schedPenalizedCost N φQ φT (Optimization.vndLoop (schedPenalizedCost N φQ φT)
        (reevrpNeighborhoodOps N φQ φT) fuel s).2 ≤ schedPenalizedCost N φQ φT s ∧
      Optimization.IsLocalMinimum (schedPenalizedCost N φQ φT)
        (reevrpNeighborhoodOps N φQ φT) (Optimization.vndLoop (schedPenalizedCost N φQ φT)
          (reevrpNeighborhoodOps N φQ φT) fuel s).2 :=
  Optimization.exists_vndLoop_converged_of_finite
    ((finite_isSemiFeasible_set N).image (schedPenalizedCost N φQ φT))
    (reevrpNeighborhoodOps_preserves_isSemiFeasible N φQ φT) hs

end

/-- Dual-bound bridge for `gvnsRun_sandwich`: whenever `N` is feasible and `φQ, φT` exceed the
penalty threshold `Φ₀` from `exists_feas_lt_infeas_penaltyThreshold N`, `optReevrpCost N`
lower-bounds `schedPenalizedCost N φQ φT s` on every semi-feasible schedule `s`. -/
theorem optReevrpCost_le_schedPenalizedCost {N : ReevrpNetwork n}
    (hfeas : ∃ F R κ, N.IsReevrpSolution F R κ) :
    ∃ Φ₀ : ℝ, 0 < Φ₀ ∧
      ∀ φQ φT : ℝ, Φ₀ ≤ φQ → Φ₀ ≤ φT →
        ∀ s : ReevrpSchedule n, N.IsSemiFeasible s →
          optReevrpCost N ≤ schedPenalizedCost N φQ φT s := by
  obtain ⟨Φ₀, hΦ₀_pos, hthresh⟩ := exists_feas_lt_infeas_penaltyThreshold N
  obtain ⟨Fopt, Ropt, κopt, hsolOpt, hoptEq⟩ := exists_optimal_reevrpSolution hfeas
  refine ⟨Φ₀, hΦ₀_pos, fun φQ φT hQ hT s hs ↦ ?_⟩
  rcases eq_or_lt_of_le (schedTotalViolation_nonneg N s) with hv0 | hvPos
  · rw [schedPenalizedCost_eq_reevrpCost_of_zero N φQ φT hv0.symm]
    exact optReevrpCost_le_of_isReevrpSolution (hs.isReevrpSolution_of_totalViolation_zero hv0.symm)
  · have hlt := hthresh φQ φT hQ hT ⟨Fopt, Ropt, κopt⟩ s hsolOpt hs hvPos
    rw [hsolOpt.schedPenalizedCost_eq φQ φT, hoptEq] at hlt
    exact hlt.le

/-- GVNS (`Optimization.gvnsRun`) dual-bound sandwich theorem for REEVRP: for any
semi-feasibility-preserving shake family `shake` and penalties `φQ, φT ≥ Φ₀`, GVNS output stays
semi-feasible and is sandwiched in `[optReevrpCost N, schedPenalizedCost N φQ φT s₀]`. -/
theorem reevrp_gvnsRun_sandwich {N : ReevrpNetwork n} {m : ℕ}
    (hfeas : ∃ F R κ, N.IsReevrpSolution F R κ)
    {shake : Fin m → ReevrpSchedule n → ReevrpSchedule n}
    (hShake : ∀ j : Fin m, ∀ y, N.IsSemiFeasible y → N.IsSemiFeasible (shake j y))
    (vndFuel maxRounds : ℕ) {s₀ : ReevrpSchedule n} (hs₀ : N.IsSemiFeasible s₀) :
    ∃ Φ₀ : ℝ, 0 < Φ₀ ∧
      ∀ φQ φT : ℝ, Φ₀ ≤ φQ → Φ₀ ≤ φT →
        let out := PaperLib.Optimization.gvnsRun (schedPenalizedCost N φQ φT) shake
          (reevrpNeighborhoodOps N φQ φT) vndFuel maxRounds s₀
        N.IsSemiFeasible out ∧
          optReevrpCost N ≤ schedPenalizedCost N φQ φT out ∧
          schedPenalizedCost N φQ φT out ≤ schedPenalizedCost N φQ φT s₀ := by
  obtain ⟨Φ₀, hΦ₀_pos, hlb⟩ := optReevrpCost_le_schedPenalizedCost hfeas
  refine ⟨Φ₀, hΦ₀_pos, fun φQ φT hQ hT ↦ ?_⟩
  have hpres := PaperLib.Optimization.gvnsRun_preserves (maxRounds := maxRounds)
    (vndFuel := vndFuel) (f := schedPenalizedCost N φQ φT) hShake
    (reevrpNeighborhoodOps_preserves_isSemiFeasible N φQ φT) hs₀
  have hsand := PaperLib.Optimization.gvnsRun_sandwich (maxRounds := maxRounds)
    (vndFuel := vndFuel) hShake (reevrpNeighborhoodOps_preserves_isSemiFeasible N φQ φT)
    (hlb φQ φT hQ hT) hs₀
  exact ⟨hpres, hsand.1, hsand.2⟩

/-- GVNS sandwich specialization using Section 5.3 `perturbSched` as the shaking operator. -/
theorem reevrp_gvnsRun_perturb_sandwich {N : ReevrpNetwork n}
    (hgraph : N.graph = completeReevrpGraph n)
    (hfleet : 0 < n → 0 < N.fleetAvail .hybrid + N.fleetAvail .conventional)
    (hfeas : ∃ F R κ, N.IsReevrpSolution F R κ)
    (factor : ℝ) (rcl : ℕ) (wCost wCap wDur : ℝ) (pick : ℕ → ℕ)
    (vndFuel maxRounds : ℕ) {s₀ : ReevrpSchedule n} (hs₀ : N.IsSemiFeasible s₀) :
    let shake : Fin 1 → ReevrpSchedule n → ReevrpSchedule n :=
      fun _ ↦ perturbSched N factor rcl wCost wCap wDur pick
    ∃ Φ₀ : ℝ, 0 < Φ₀ ∧
      ∀ φQ φT : ℝ, Φ₀ ≤ φQ → Φ₀ ≤ φT →
        let out := PaperLib.Optimization.gvnsRun (schedPenalizedCost N φQ φT) shake
          (reevrpNeighborhoodOps N φQ φT) vndFuel maxRounds s₀
        N.IsSemiFeasible out ∧
          optReevrpCost N ≤ schedPenalizedCost N φQ φT out ∧
          schedPenalizedCost N φQ φT out ≤ schedPenalizedCost N φQ φT s₀ :=
  reevrp_gvnsRun_sandwich hfeas
    (fun _ _ hy ↦ perturbSched_isSemiFeasible hgraph hfleet hy factor rcl wCost wCap wDur pick)
    vndFuel maxRounds hs₀

/-- Relative percentage optimality gap `(z - lb) / z * 100` (`content.tex:747, 793-795`),
expressed via `Optimization.relativeOptimalityGap`. -/
noncomputable def relGapPct (z lb : ℝ) : ℝ :=
  100 * Optimization.relativeOptimalityGap z lb

/-- Definitional unfolding of `relGapPct`. -/
lemma relGapPct_def (z lb : ℝ) :
    relGapPct z lb = 100 * Optimization.relativeOptimalityGap z lb := rfl

/-- Best objective `z_best = min {z₁, ..., zₘ}` across `m > 0` runs (`content.tex:796`). -/
noncomputable def runsBest {m : ℕ} (hm : 0 < m) (z : Fin m → ℝ) : ℝ :=
  (Finset.univ.image z).min' (Finset.Nonempty.image ⟨⟨0, hm⟩, Finset.mem_univ _⟩ _)

/-- Definitional unfolding of `runsBest`. -/
lemma runsBest_def {m : ℕ} (hm : 0 < m) (z : Fin m → ℝ) :
    runsBest hm z =
      (Finset.univ.image z).min' (Finset.Nonempty.image ⟨⟨0, hm⟩, Finset.mem_univ _⟩ _) := rfl

/-- Average objective `z_avg = (∑ k, z k) / m` across `m` runs (`content.tex:798`). -/
noncomputable def runsAvg {m : ℕ} (z : Fin m → ℝ) : ℝ := (∑ k : Fin m, z k) / (m : ℝ)

/-- Definitional unfolding of `runsAvg`. -/
lemma runsAvg_def {m : ℕ} (z : Fin m → ℝ) : runsAvg z = (∑ k : Fin m, z k) / (m : ℝ) := rfl

/-- Average percentage deviation from best `(1/m) ∑ k, (z k - z_best) / z_best * 100`
(`content.tex:802`). -/
noncomputable def runsAvgDevPct {m : ℕ} (hm : 0 < m) (z : Fin m → ℝ) : ℝ :=
  (∑ k : Fin m, (z k - runsBest hm z) / runsBest hm z * 100) / (m : ℝ)

/-- Definitional unfolding of `runsAvgDevPct`. -/
lemma runsAvgDevPct_def {m : ℕ} (hm : 0 < m) (z : Fin m → ℝ) :
    runsAvgDevPct hm z = (∑ k : Fin m, (z k - runsBest hm z) / runsBest hm z * 100) / (m : ℝ) :=
  rfl

/-- Every run's objective is at least `runsBest hm z`. -/
theorem runsBest_le {m : ℕ} (hm : 0 < m) (z : Fin m → ℝ) (k : Fin m) :
    runsBest hm z ≤ z k :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))

/-- `runsBest` never exceeds `runsAvg` (`z_best ≤ z_avg`). -/
theorem runsBest_le_runsAvg {m : ℕ} (hm : 0 < m) (z : Fin m → ℝ) :
    runsBest hm z ≤ runsAvg z := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [runsAvg_def, le_div_iff₀ hm_pos]
  calc runsBest hm z * (m : ℝ)
      = ∑ _k : Fin m, runsBest hm z := by simp [mul_comm]
    _ ≤ ∑ k : Fin m, z k := Finset.sum_le_sum fun k _ ↦ runsBest_le hm z k

/-- Whenever `0 < runsBest hm z`, the average percentage deviation is nonnegative. -/
theorem runsAvgDevPct_nonneg {m : ℕ} (hm : 0 < m) {z : Fin m → ℝ} (hb : 0 < runsBest hm z) :
    0 ≤ runsAvgDevPct hm z := by
  rw [runsAvgDevPct_def]
  refine div_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (by norm_num))
    (Nat.cast_nonneg m)
  exact div_nonneg (sub_nonneg.mpr (runsBest_le hm z k)) hb.le

namespace Optimization

noncomputable def optimalityGap (z lb : ℝ) : ℝ := (z - lb) / lb

lemma optimalityGap_def (z lb : ℝ) : optimalityGap z lb = (z - lb) / lb := rfl

noncomputable def objectiveRatio (lb z : ℝ) : ℝ := lb / z

lemma objectiveRatio_def (lb z : ℝ) : objectiveRatio lb z = lb / z := rfl

end Optimization

/-- Exact bridge between `runsAvgDevPct` and `Optimization.optimalityGap`. -/
theorem runsAvgDevPct_eq_optimalityGap {m : ℕ} (hm : 0 < m) {z : Fin m → ℝ}
    (hb : runsBest hm z ≠ 0) :
    runsAvgDevPct hm z = 100 * Optimization.optimalityGap (runsAvg z) (runsBest hm z) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [runsAvgDevPct_def, runsAvg_def, Optimization.optimalityGap_def]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  field_simp [hm_ne, hb]

/-- `relGapPct (runsBest hm z) lb ≤ relGapPct (runsAvg z) lb` whenever `0 < lb` and
`0 < runsBest hm z`. -/
theorem relGapPct_runsBest_le_runsAvg {m : ℕ} (hm : 0 < m) {z : Fin m → ℝ} {lb : ℝ}
    (hlb : 0 < lb) (hb : 0 < runsBest hm z) :
    relGapPct (runsBest hm z) lb ≤ relGapPct (runsAvg z) lb := by
  have hba := runsBest_le_runsAvg hm z
  have ha : 0 < runsAvg z := lt_of_lt_of_le hb hba
  rw [relGapPct_def, relGapPct_def, Optimization.relativeOptimalityGap_def,
    Optimization.relativeOptimalityGap_def]
  have h1 : (runsBest hm z - lb) / runsBest hm z = 1 - lb / runsBest hm z := by
    rw [sub_div, div_self hb.ne']
  have h2 : (runsAvg z - lb) / runsAvg z = 1 - lb / runsAvg z := by
    rw [sub_div, div_self ha.ne']
  rw [h1, h2]
  have hdiv : lb / runsAvg z ≤ lb / runsBest hm z :=
    div_le_div_of_nonneg_left hlb.le hb hba
  linarith

/-- Bridge from `relGapPct` to `Optimization.objectiveRatio` for nonzero `z`. -/
theorem relGapPct_eq_100_mul_one_sub_objectiveRatio {z lb : ℝ} (hz : z ≠ 0) :
    relGapPct z lb = 100 * (1 - Optimization.objectiveRatio lb z) := by
  rw [relGapPct_def, Optimization.relativeOptimalityGap_def,
    Optimization.objectiveRatio_def, sub_div, div_self hz]

/-- Comparison between `relGapPct` (denominator `z`) and `100 * Optimization.optimalityGap`
(denominator `lb`) when `0 < lb ≤ z`. -/
theorem relGapPct_le_100_mul_optimalityGap {z lb : ℝ} (hlb : 0 < lb) (hle : lb ≤ z) :
    relGapPct z lb ≤ 100 * Optimization.optimalityGap z lb := by
  have hz : 0 < z := lt_of_lt_of_le hlb hle
  rw [relGapPct_def, Optimization.relativeOptimalityGap_def, Optimization.optimalityGap_def]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sub_nonneg.mpr hle) hlb hle)
    (by norm_num)

end Algorithm1AndVnsBridges


/-! ### Concrete `baselineDemoNetwork` ITS convergence witnesses -/

section BaselineDemoItsWitnesses

private lemma baselineDemo_graph_eq : baselineDemoNetwork.graph = completeReevrpGraph 4 := rfl

private lemma baselineDemo_singleton_feas :
    ∀ c ∈ customerNodes 4,
      pathDemand baselineDemoNetwork (mkDepotRoute 4 [c]) ≤ baselineDemoNetwork.capacity ∧
        pathDuration baselineDemoNetwork (mkDepotRoute 4 [c]) ≤
          baselineDemoNetwork.maxWorkTime := by
  intro c hc
  have hc0 : c ≠ 0 := by simpa [originDepot_def] using (mem_customerNodes_iff.mp hc).1
  have hc5 : c ≠ 5 := by simpa [destDepot_def, Fin.last] using (mem_customerNodes_iff.mp hc).2
  fin_cases c
  · exact absurd rfl hc0
  · change pathDemand baselineDemoNetwork [0, 1, 5] ≤ 120 ∧
        pathDuration baselineDemoNetwork [0, 1, 5] ≤ 10
    simp only [pathDemand_cons, pathDemand_nil, pathDuration_cons_cons, pathDuration_singleton]
    change (0 + (10 + (0 + 0)) : ℝ) ≤ 120 ∧
      ((|(0 : ℝ) - 6| + |(0 : ℝ) - 2|) / 30 + 0 * (4 / 60)) +
        (((|(6 : ℝ) - 1| + |(2 : ℝ) - 0|) / 30 + 10 * (4 / 60)) + 0) ≤ 10
    constructor <;> norm_num
  · change pathDemand baselineDemoNetwork [0, 2, 5] ≤ 120 ∧
        pathDuration baselineDemoNetwork [0, 2, 5] ≤ 10
    simp only [pathDemand_cons, pathDemand_nil, pathDuration_cons_cons, pathDuration_singleton]
    change (0 + (15 + (0 + 0)) : ℝ) ≤ 120 ∧
      ((|(0 : ℝ) - 12| + |(0 : ℝ) - 6|) / 30 + 0 * (4 / 60)) +
        (((|(12 : ℝ) - 1| + |(6 : ℝ) - 0|) / 30 + 15 * (4 / 60)) + 0) ≤ 10
    constructor <;> norm_num
  · change pathDemand baselineDemoNetwork [0, 3, 5] ≤ 120 ∧
        pathDuration baselineDemoNetwork [0, 3, 5] ≤ 10
    simp only [pathDemand_cons, pathDemand_nil, pathDuration_cons_cons, pathDuration_singleton]
    change (0 + (20 + (0 + 0)) : ℝ) ≤ 120 ∧
      ((|(0 : ℝ) - 15| + |(0 : ℝ) - 11|) / 30 + 0 * (4 / 60)) +
        (((|(15 : ℝ) - 1| + |(11 : ℝ) - 0|) / 30 + 20 * (4 / 60)) + 0) ≤ 10
    constructor <;> norm_num
  · change pathDemand baselineDemoNetwork [0, 4, 5] ≤ 120 ∧
        pathDuration baselineDemoNetwork [0, 4, 5] ≤ 10
    simp only [pathDemand_cons, pathDemand_nil, pathDuration_cons_cons, pathDuration_singleton]
    change (0 + (12 + (0 + 0)) : ℝ) ≤ 120 ∧
      ((|(0 : ℝ) - 8| + |(0 : ℝ) - 14|) / 30 + 0 * (4 / 60)) +
        (((|(8 : ℝ) - 1| + |(14 : ℝ) - 0|) / 30 + 12 * (4 / 60)) + 0) ≤ 10
    constructor <;> norm_num
  · exact absurd rfl hc5

/-- Section 5.1 `constructGreedySched` constructs a genuine feasible `IsReevrpSolution` on
`baselineDemoNetwork` without needing fallback insertions. -/
theorem demo_constructGreedySched_isReevrpSolution (rcl : ℕ) (wCost wCap wDur : ℝ)
    (pick : ℕ → ℕ) :
    let s := constructGreedySched baselineDemoNetwork rcl wCost wCap wDur pick
    baselineDemoNetwork.IsReevrpSolution s.fleetSize s.routes s.fleetType :=
  constructGreedySched_isReevrpSolution_of_singletons baselineDemo_graph_eq
    (by change 4 ≤ 25 + 25; omega) baselineDemo_singleton_feas rcl wCost wCap wDur pick

/-- Starting from the suboptimal 2-opt neighbor `sBad = twoOptIntra demoSchedule 1 0 1` on
`baselineDemoNetwork`, `tabuSearch` strictly improves `schedPenalizedCost` via `demoSchedule`,
achieving cost at most `demoSchedule` while preserving semi-feasibility. -/
theorem demo_tabuSearch_strict_improve {φQ φT : ℝ} (hQ : 0 ≤ φQ) (hT : 0 ≤ φT)
    (tenure : ℕ) {maxIter stepCap : ℕ} (hmax : 0 < maxIter) (hcap : 0 < stepCap) :
    let sBad := twoOptIntra demoSchedule ⟨1, by decide⟩ 0 1
    let sOut := tabuSearch baselineDemoNetwork φQ φT tenure maxIter stepCap sBad
    baselineDemoNetwork.IsSemiFeasible sOut ∧
      schedPenalizedCost baselineDemoNetwork φQ φT sOut ≤
        schedPenalizedCost baselineDemoNetwork φQ φT demoSchedule ∧
      schedPenalizedCost baselineDemoNetwork φQ φT demoSchedule <
        schedPenalizedCost baselineDemoNetwork φQ φT sBad := by
  intro sBad sOut
  have hsBad_semi : baselineDemoNetwork.IsSemiFeasible sBad :=
    twoOptIntra_isSemiFeasible_complete baselineDemo_graph_eq demoSchedule_isSemiFeasible _ 0 1
  have hrev : twoOptIntra sBad ⟨1, by decide⟩ 0 1 = demoSchedule := by
    refine ReevrpSchedule.ext rfl (fun f ↦ ?_) (fun f ↦ ?_)
    · fin_cases f <;> decide
    · fin_cases f <;> decide
  have hmem : demoSchedule ∈ reevrpNeighborhood baselineDemoNetwork sBad := by
    rw [← hrev]
    exact twoOptIntra_mem_reevrpNeighborhood_complete baselineDemo_graph_eq hsBad_semi
      ⟨1, by decide⟩ (by decide) (by decide)
  have hlt : schedPenalizedCost baselineDemoNetwork φQ φT demoSchedule <
      schedPenalizedCost baselineDemoNetwork φQ φT sBad := by
    have hv0 : schedTotalViolation baselineDemoNetwork demoSchedule = 0 :=
      demoSchedule_schedTotalViolation
    have hcost_lt : reevrpCost baselineDemoNetwork demoSchedule.routes demoSchedule.fleetType <
        reevrpCost baselineDemoNetwork sBad.routes sBad.fleetType := by
      have hr0 : demoSchedule.routes (0 : Fin 2) = [0, 1, 5] := demoSchedule_routes_zero
      have hr1 : demoSchedule.routes (1 : Fin 2) = [0, 2, 3, 4, 5] := demoSchedule_routes_one
      have h0 : sBad.routes (0 : Fin 2) = [0, 1, 5] := by decide
      have h1 : sBad.routes (1 : Fin 2) = [0, 3, 2, 4, 5] := by decide
      have hf0 : sBad.fleetType (0 : Fin 2) = .hybrid := by decide
      have hf1 : sBad.fleetType (1 : Fin 2) = .conventional := by decide
      have hd0 : demoSchedule.fleetType (0 : Fin 2) = .hybrid := rfl
      have hd1 : demoSchedule.fleetType (1 : Fin 2) = .conventional := rfl
      rw [reevrpCost_def, reevrpCost_def]
      change (∑ f : Fin 2, pathCost baselineDemoNetwork
          (demoSchedule.routes f) (demoSchedule.fleetType f)) <
        ∑ f : Fin 2, pathCost baselineDemoNetwork (sBad.routes f) (sBad.fleetType f)
      rw [Fin.sum_univ_two, Fin.sum_univ_two, hr0, hr1, h0, h1, hf0, hf1, hd0, hd1,
        pathCost_conventional, pathCost_conventional]
      have hd_good : pathDist baselineDemoNetwork [0, 2, 3, 4, 5] = 57 := by
        simp only [pathDist_cons_cons, pathDist_singleton]
        change (|(0 : ℝ) - 12| + |(0 : ℝ) - 6|) + ((|(12 : ℝ) - 15| + |(6 : ℝ) - 11|) +
          ((|(15 : ℝ) - 8| + |(11 : ℝ) - 14|) + ((|(8 : ℝ) - 1| + |(14 : ℝ) - 0|) + 0))) = 57
        norm_num
      have hd_bad : pathDist baselineDemoNetwork [0, 3, 2, 4, 5] = 67 := by
        simp only [pathDist_cons_cons, pathDist_singleton]
        change (|(0 : ℝ) - 15| + |(0 : ℝ) - 11|) + ((|(15 : ℝ) - 12| + |(11 : ℝ) - 6|) +
          ((|(12 : ℝ) - 8| + |(6 : ℝ) - 14|) + ((|(8 : ℝ) - 1| + |(14 : ℝ) - 0|) + 0))) = 67
        norm_num
      have hcv_pos : 0 < baselineDemoNetwork.costCV := by
        change (0 : ℝ) < 3.36 / 9.0
        norm_num
      rw [hd_good, hd_bad]
      nlinarith
    have hpen_demo := schedPenalizedCost_eq_reevrpCost_of_zero baselineDemoNetwork φQ φT hv0
    rw [hpen_demo, schedPenalizedCost_def]
    have hc_nn := mul_nonneg hQ (schedCapViolation_nonneg baselineDemoNetwork sBad)
    have hd_nn := mul_nonneg hT (schedDurViolation_nonneg baselineDemoNetwork sBad)
    linarith
  have himp := tabuSearch_aspiration_improves tenure hmax hcap hmem hlt
  exact ⟨tabuSearch_isSemiFeasible φQ φT tenure maxIter stepCap hsBad_semi, himp.1, hlt⟩

/-- For penalties `φQ, φT ≥ Φ₀`, Algorithm 1 `itsRun` on `baselineDemoNetwork` produces a fully
feasible `IsReevrpSolution` whose cost lies in `[optReevrpCost baselineDemoNetwork, c_init]`. -/
theorem demo_itsRun_isReevrpSolution (perturbFactor : ℝ)
    (rcl tenure maxIter restart tabuStepCap innerCap outerRounds seed : ℕ)
    (wCost wCap wDur : ℝ) (pick : ℕ → ℕ) :
    ∃ Φ₀ : ℝ, 0 < Φ₀ ∧
      ∀ φQ φT : ℝ, Φ₀ ≤ φQ → Φ₀ ≤ φT →
        let sInit := constructGreedySched baselineDemoNetwork rcl wCost wCap wDur
          (fun k ↦ pick (seed + k))
        let sOut := itsRun baselineDemoNetwork φQ φT perturbFactor rcl tenure maxIter restart
          tabuStepCap innerCap wCost wCap wDur pick (outerRounds + 1) seed none
        baselineDemoNetwork.IsReevrpSolution sOut.fleetSize sOut.routes sOut.fleetType ∧
          optReevrpCost baselineDemoNetwork ≤
            reevrpCost baselineDemoNetwork sOut.routes sOut.fleetType ∧
          reevrpCost baselineDemoNetwork sOut.routes sOut.fleetType ≤
            reevrpCost baselineDemoNetwork sInit.routes sInit.fleetType := by
  obtain ⟨Φ₀, hΦ₀_pos, hthresh⟩ := exists_feas_lt_infeas_penaltyThreshold baselineDemoNetwork
  refine ⟨Φ₀, hΦ₀_pos, fun φQ φT hQ hT ↦ ?_⟩
  intro sInit sOut
  have hsol_init := demo_constructGreedySched_isReevrpSolution rcl wCost wCap wDur
    (fun k ↦ pick (seed + k))
  have hsOut_semi : baselineDemoNetwork.IsSemiFeasible sOut :=
    itsRun_none_isSemiFeasible baselineDemo_graph_eq (fun _ ↦ by change 0 < 25 + 25; omega)
      φQ φT perturbFactor rcl tenure maxIter restart tabuStepCap innerCap wCost wCap wDur
      pick (Nat.succ_pos outerRounds) seed
  have hpen_le := itsRun_penalizedCost_le_of_none baselineDemoNetwork φQ φT perturbFactor rcl tenure
    maxIter restart tabuStepCap innerCap wCost wCap wDur pick outerRounds seed
  have hv0 : schedTotalViolation baselineDemoNetwork sOut = 0 := by
    by_contra hne
    have hvPos := schedTotalViolation_pos_iff.mpr hne
    have hlt := hthresh φQ φT hQ hT sInit sOut hsol_init hsOut_semi hvPos
    linarith
  have hsol_out := hsOut_semi.isReevrpSolution_of_totalViolation_zero hv0
  have hpen_out := schedPenalizedCost_eq_reevrpCost_of_zero baselineDemoNetwork φQ φT hv0
  have hpen_init := hsol_init.schedPenalizedCost_eq φQ φT
  refine ⟨hsol_out, optReevrpCost_le_of_isReevrpSolution hsol_out, ?_⟩
  linarith

end BaselineDemoItsWitnesses

end Papers.arxiv_2112_12769
