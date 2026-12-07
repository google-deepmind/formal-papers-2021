module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Black, Philipp Schulze, Benjamin
   Unger, "Decomposition of flow data via gradient-based transport optimization",
   arXiv:2107.03481 (v1), https://arxiv.org/abs/2107.03481. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2107_03481.Defs
import all Papers.arxiv_2107_03481.Defs

import PaperLib.Analysis.BallCovering.BasisConstants
import PaperLib.Analysis.Sobolev.Duality.Basic
import PaperLib.Analysis.Sobolev.OneDimensionalHigher
import PaperLib.Analysis.Sobolev.WkpReflexive
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Existence of Minimizers and Convergence of the Penalty Method

Existence of constrained minimizers on `𝒜_C`, verification of the canonical penalty functional
`Λ_C`, existence of unconstrained penalized minimizers, and convergence of limit points of the
penalty method as `λ_k → ∞` from Section 3 of Black–Schulze–Unger (`arXiv:2107.03481v2`), proved
under standard Lean axioms.

## Main declarations

- `coeffSpace_surjective_inclusionInDoubleDual`, `dataSpace_surjective_inclusionInDoubleDual`,
  `piLp_two_surjective_inclusionInDoubleDual`, `pathSpace_surjective_inclusionInDoubleDual`,
  `modeSpace_surjective_inclusionInDoubleDual`, `combinedSpace_surjective_inclusionInDoubleDual`:
  reflexivity of the function spaces forming `𝒵`.
- `locallyOpNormBounded_of_continuous_apply_all`: strong operator continuity on all of `X` implies
  `LocallyOpNormBounded` by Banach–Steinhaus.
- `continuous_betaMap`, `continuous_costFunctional`: strong continuity of `β` and `J` on `𝒵` for
  any Banach space `Y` via Banach–Steinhaus.
- `weakSeqLsc_costFunctional_on_bounded`, `isWeakSeqLowerSemicontinuous_costFunctional`: weak
  sequential lower semicontinuity of `J` under `LocallyOpNormBounded`.
- `exists_minimizer_admissibleSet`: existence of a minimizer on `𝒜_C` for `C > 0`.
- `canonicalPenalty_satisfies_assumption`: `Λ_C` satisfies `PenaltyFunctionalAssumption`.
- `exists_minimizer_penalizedCost`: existence of a global minimizer of the penalized cost.
- `limit_point_of_penalized_minimizers_is_minimizer`,
  `mapClusterPt_of_penalized_minimizers_is_minimizer`: sequential and topological strong limit
  points of penalized minimizers for `λ_k → ∞` solve the constrained problem on `𝒜_C`.

## Source correspondence

- Compiled source `BlaSU21c.tex` (`arXiv:2107.03481v2`): Section 3 (`sec:mainResults`, L256–415),
  `thm:existenceMinimizingSolution` (`exists_minimizer_admissibleSet`), Example 1 at L343–349
  (`canonicalPenalty_satisfies_assumption`), `cor:existenceRegularizedMinimization`
  (`exists_minimizer_penalizedCost`), and `thm:convergencePenaltyMethod`
  (`limit_point_of_penalized_minimizers_is_minimizer`,
  `mapClusterPt_of_penalized_minimizers_is_minimizer`).

## Formalization notes

- In Theorem 3.1 (`BlaSU21c.tex` L256–321) and Corollary 1 (`BlaSU21c.tex` L363–370), existence of
  a minimizer requires local uniform operator-norm boundedness `LocallyOpNormBounded T_op` on
  compact parameter intervals (which is automatic on finite-dimensional `X`, under strong operator
  continuity on all of `X`, or under `UniformlyOpNormBounded` noted at L223 and L549–555, but
  fails in general on infinite-dimensional `X` under strong continuity on `ι(Y)` alone; see
  `ErrataWitnesses.lean` for counterexamples to both results). By contrast, Theorem 3.3
  (`limit_point_of_penalized_minimizers_is_minimizer`,
  `mapClusterPt_of_penalized_minimizers_is_minimizer`) holds without `LocallyOpNormBounded` via
  Banach–Steinhaus on `Y`.
-/

public section

namespace Papers.arxiv_2107_03481

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

universe u v

section Reflexivity

/-- The coefficient space `L²(0, T; ℝʳ)` is reflexive. -/
theorem coeffSpace_surjective_inclusionInDoubleDual (r : ℕ) (T : ℝ) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (CoeffSpace r T)) :=
  TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace

/-- The Hilbert data space `L²(0, T; X)` is reflexive when `X` is a real Hilbert space. -/
theorem dataSpace_surjective_inclusionInDoubleDual {X : Type u}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] (T : ℝ) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (DataSpace X T)) :=
  TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace

private noncomputable def piLpFinSuccEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) :
    PiLp 2 (fun _ : Fin (r + 1) ↦ E) ≃L[ℝ] E × PiLp 2 (fun _ : Fin r ↦ E) where
  toFun f := (f 0, (WithLp.equiv 2 (Fin r → E)).symm fun j ↦ f j.succ)
  invFun p := (WithLp.equiv 2 (Fin (r + 1) → E)).symm (Fin.cons p.1 fun j ↦ p.2 j)
  map_add' f g := by
    ext i
    · rfl
    · rfl
  map_smul' c f := by
    ext i
    · rfl
    · rfl
  left_inv f := by
    ext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      rfl
  right_inv p := by
    ext i
    · rfl
    · rfl
  continuous_toFun := by
    refine (PiLp.continuous_apply 2 (fun _ : Fin (r + 1) ↦ E) 0).prodMk ?_
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r ↦ E)).symm.continuous.comp
      (continuous_pi fun j ↦ PiLp.continuous_apply 2 (fun _ : Fin (r + 1) ↦ E) j.succ)
  continuous_invFun := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (r + 1) ↦ E)).symm.continuous.comp ?_
    refine continuous_pi fun i ↦ ?_
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cons_zero]
      exact continuous_fst
    · intro j
      simp only [Fin.cons_succ]
      exact (PiLp.continuous_apply 2 (fun _ : Fin r ↦ E) j).comp continuous_snd

/-- The `ℓ²`-product `PiLp 2 (fun _ : Fin r ↦ E)` of a reflexive real normed space `E` is
reflexive. -/
theorem piLp_two_surjective_inclusionInDoubleDual {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) (r : ℕ) :
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (PiLp 2 (fun _ : Fin r ↦ E))) := by
  induction r with
  | zero =>
    exact TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  | succ r ih =>
    exact (piLpFinSuccEquiv E r).surjective_inclusionInDoubleDual_iff.mpr
      (Prod.surjective_inclusionInDoubleDual hE ih)

/-- The path space `H¹(0, T; ℝʳ)` is reflexive. -/
theorem pathSpace_surjective_inclusionInDoubleDual (r : ℕ) (T : ℝ) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (PathSpace r T)) :=
  piLp_two_surjective_inclusionInDoubleDual
    (TauCeti.W1p.surjective_inclusionInDoubleDual (p := 2) (by norm_num) (by norm_num)) r

/-- The mode product space `Yʳ` is reflexive whenever `Y` is reflexive. -/
theorem modeSpace_surjective_inclusionInDoubleDual {Y : Type v}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)) (r : ℕ) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (ModeSpace Y r)) :=
  piLp_two_surjective_inclusionInDoubleDual hY r

/-- The combined optimization space `𝒵 = L²(0, T; ℝʳ) × H¹(0, T; ℝʳ) × Yʳ` is reflexive
whenever `Y` is reflexive. -/
theorem combinedSpace_surjective_inclusionInDoubleDual {Y : Type v}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)) (r : ℕ) (T : ℝ) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (CombinedSpace Y r T)) :=
  Prod.surjective_inclusionInDoubleDual
    (coeffSpace_surjective_inclusionInDoubleDual r T)
    (Prod.surjective_inclusionInDoubleDual
      (pathSpace_surjective_inclusionInDoubleDual r T)
      (modeSpace_surjective_inclusionInDoubleDual hY r))

end Reflexivity

section ContinuityAndWeakLsc

private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    have heq : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a :=
      funext fun a ↦ Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_sum_finset {β ι : Type*} [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → ℕ → β) (g : ι → β)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    have heq : (fun n ↦ ∑ j ∈ insert i s, f j n) = fun n ↦ f i n + ∑ j ∈ s, f j n :=
      funext fun n ↦ Finset.sum_insert hi
    rw [heq, Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma betaTerm_sub_coeff {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (i : Fin r) (a₁ a₂ : CoeffScalarSpace T) (p : PathScalarSpace T) (φ : Y) :
    betaTerm hT ι T_op hL2 i a₁ p φ - betaTerm hT ι T_op hL2 i a₂ p φ =
      betaTerm hT ι T_op hL2 i (a₁ - a₂) p φ := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (betaTerm hT ι T_op hL2 i a₁ p φ)
      (betaTerm hT ι T_op hL2 i a₂ p φ),
    betaTerm_apply_ae hT ι T_op hL2 i a₁ p φ,
    betaTerm_apply_ae hT ι T_op hL2 i a₂ p φ,
    betaTerm_apply_ae hT ι T_op hL2 i (a₁ - a₂) p φ,
    Lp.coeFn_sub a₁ a₂] with t hsub h1 h2 h12 ha
  rw [hsub, Pi.sub_apply, h1, h2, h12, ha, Pi.sub_apply, sub_smul]

private lemma betaTerm_sub_mode {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (i : Fin r) (a : CoeffScalarSpace T) (p : PathScalarSpace T) (φ₁ φ₂ : Y) :
    betaTerm hT ι T_op hL2 i a p φ₁ - betaTerm hT ι T_op hL2 i a p φ₂ =
      betaTerm hT ι T_op hL2 i a p (φ₁ - φ₂) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (betaTerm hT ι T_op hL2 i a p φ₁)
      (betaTerm hT ι T_op hL2 i a p φ₂),
    betaTerm_apply_ae hT ι T_op hL2 i a p φ₁,
    betaTerm_apply_ae hT ι T_op hL2 i a p φ₂,
    betaTerm_apply_ae hT ι T_op hL2 i a p (φ₁ - φ₂)] with t hsub h1 h2 h12
  rw [hsub, Pi.sub_apply, h1, h2, h12, map_sub, map_sub, smul_sub]

/-- Strong operator continuity on all of `X` implies `LocallyOpNormBounded` via the
Uniform Boundedness Principle (`banach_steinhaus`). -/
theorem locallyOpNormBounded_of_continuous_apply_all {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {r : ℕ} {T_op : Fin r → ℝ → (X →L[ℝ] X)}
    (hcont : ∀ (i : Fin r) (x : X), Continuous (fun q ↦ T_op i q x)) :
    LocallyOpNormBounded T_op := by
  intro i R
  obtain ⟨M, hM⟩ := banach_steinhaus (g := fun q : Icc (-R) R ↦ T_op i q.1) fun x ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont i x).continuousOn
    exact ⟨C, fun q ↦ hC q.1 q.2⟩
  exact ⟨M, fun q hq ↦ hM ⟨q, hq⟩⟩

private lemma exists_comp_opNorm_le_on_Icc {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {r : ℕ} (ι : Y →L[ℝ] X) (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hA : TransformationAssumption ι T_op) (i : Fin r) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ Icc (-R) R, ‖(T_op i q).comp ι‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := banach_steinhaus (g := fun q : Icc (-R) R ↦ (T_op i q.1).comp ι) fun φ ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hA.continuous_apply i φ).continuousOn
    exact ⟨C, fun q ↦ hC q.1 q.2⟩
  exact ⟨max M₀ 0, le_max_right M₀ 0, fun q hq ↦ (hM₀ ⟨q, hq⟩).trans (le_max_left M₀ 0)⟩

private lemma norm_betaTerm_le_of_comp_opNorm_le {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hL2 : TransformedModesInL2 hT ι T_op)
    (i : Fin r) (a : CoeffScalarSpace T) (p : PathScalarSpace T) (φ : Y)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ t : ℝ, ‖(T_op i (pathRep hT p t)).comp ι‖ ≤ M) :
    ‖betaTerm hT ι T_op hL2 i a p φ‖ ≤ M * ‖φ‖ * ‖a‖ := by
  have hle := MeasureTheory.Lp.norm_le_add_of_ae_norm_le
    (f := betaTerm hT ι T_op hL2 i a p φ) (g := a) (h := a)
    (a := M * ‖φ‖) (b := 0) (by positivity) le_rfl ?_
  · simpa [zero_mul, add_zero] using hle
  · filter_upwards [betaTerm_apply_ae hT ι T_op hL2 i a p φ] with t ht
    rw [ht, norm_smul]
    have h1 : ‖T_op i (pathRep hT p t) (ι φ)‖ ≤ M * ‖φ‖ :=
      (((T_op i (pathRep hT p t)).comp ι).le_opNorm φ).trans
        (mul_le_mul_of_nonneg_right (hM t) (norm_nonneg φ))
    calc ‖a t‖ * ‖T_op i (pathRep hT p t) (ι φ)‖
        ≤ ‖a t‖ * (M * ‖φ‖) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = M * ‖φ‖ * ‖a t‖ + 0 * ‖a t‖ := by ring

private lemma continuous_betaTerm {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hA : TransformationAssumption ι T_op)
    (hL2 : TransformedModesInL2 hT ι T_op) (i : Fin r) :
    Continuous (fun q : CoeffScalarSpace T × PathScalarSpace T × Y ↦
      betaTerm hT ι T_op hL2 i q.1 q.2.1 q.2.2) := by
  refine continuous_iff_seqContinuous.mpr fun u q hu ↦ ?_
  rcases q with ⟨a, p, φ⟩
  let a_n : ℕ → CoeffScalarSpace T := fun n ↦ (u n).1
  let p_n : ℕ → PathScalarSpace T := fun n ↦ (u n).2.1
  let φ_n : ℕ → Y := fun n ↦ (u n).2.2
  have ha : Tendsto a_n atTop (𝓝 a) := continuous_fst.continuousAt.tendsto.comp hu
  have hp : Tendsto p_n atTop (𝓝 p) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hu
  have hφ : Tendsto φ_n atTop (𝓝 φ) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hu
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hp 1 zero_lt_one
  let R : ℝ := TauCeti.sobolevIntervalConst T * (‖p‖ + 1)
  obtain ⟨M, hM_nonneg, hM_mem⟩ := exists_comp_opNorm_le_on_Icc ι T_op hA i R
  have hC_nonneg : 0 ≤ TauCeti.sobolevIntervalConst T := TauCeti.sobolevIntervalConst_nonneg T
  have hp_mem : ∀ t : ℝ, pathRep hT p t ∈ Icc (-R) R := fun t ↦ by
    have hle : |pathRep hT p t| ≤ R := by
      calc |pathRep hT p t| ≤ TauCeti.sobolevIntervalConst T * ‖p‖ := abs_pathRep_le hT p t
        _ ≤ TauCeti.sobolevIntervalConst T * (‖p‖ + 1) := by gcongr; linarith
    exact abs_le.mp hle
  have hpn_mem : ∀ n ≥ N, ∀ t : ℝ, pathRep hT (p_n n) t ∈ Icc (-R) R := fun n hn t ↦ by
    have hnorm : ‖p_n n‖ ≤ ‖p‖ + 1 := by
      have hdist : ‖p_n n - p‖ < 1 := by simpa [dist_eq_norm] using hN n hn
      have htri : ‖p_n n‖ ≤ ‖p‖ + ‖p_n n - p‖ := by
        calc ‖p_n n‖ = ‖(p_n n - p) + p‖ := by rw [sub_add_cancel]
          _ ≤ ‖p_n n - p‖ + ‖p‖ := norm_add_le _ _
          _ = ‖p‖ + ‖p_n n - p‖ := add_comm _ _
      linarith
    have hle : |pathRep hT (p_n n) t| ≤ R :=
      (abs_pathRep_le hT (p_n n) t).trans (mul_le_mul_of_nonneg_left hnorm hC_nonneg)
    exact abs_le.mp hle
  have hterm1 : Tendsto (fun n ↦
      ‖betaTerm hT ι T_op hL2 i (a_n n) (p_n n) (φ_n n) -
        betaTerm hT ι T_op hL2 i a (p_n n) (φ_n n)‖) atTop (𝓝 0) := by
    have hφ_bdd : ∀ᶠ n in atTop, ‖φ_n n‖ ≤ ‖φ‖ + 1 := by
      obtain ⟨Nφ, hNφ⟩ := Metric.tendsto_atTop.mp hφ 1 zero_lt_one
      refine eventually_atTop.mpr ⟨Nφ, fun n hn ↦ ?_⟩
      have hdist : ‖φ_n n - φ‖ < 1 := by simpa [dist_eq_norm] using hNφ n hn
      have htri : ‖φ_n n‖ ≤ ‖φ‖ + ‖φ_n n - φ‖ := by
        calc ‖φ_n n‖ = ‖(φ_n n - φ) + φ‖ := by rw [sub_add_cancel]
          _ ≤ ‖φ_n n - φ‖ + ‖φ‖ := norm_add_le _ _
          _ = ‖φ‖ + ‖φ_n n - φ‖ := add_comm _ _
      linarith
    have hlim : Tendsto (fun n ↦ M * (‖φ‖ + 1) * ‖a_n n - a‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp ha))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop N, hφ_bdd] with n hn hφn
    rw [betaTerm_sub_coeff]
    have hle := norm_betaTerm_le_of_comp_opNorm_le hT ι T_op hL2 i (a_n n - a) (p_n n) (φ_n n)
      hM_nonneg fun t ↦ hM_mem _ (hpn_mem n hn t)
    exact hle.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hφn hM_nonneg) (norm_nonneg _))
  have hterm2 : Tendsto (fun n ↦
      ‖betaTerm hT ι T_op hL2 i a (p_n n) (φ_n n) -
        betaTerm hT ι T_op hL2 i a (p_n n) φ‖) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n ↦ M * ‖φ_n n - φ‖ * ‖a‖) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul
        (tendsto_iff_norm_sub_tendsto_zero.mp hφ)).mul tendsto_const_nhds)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [betaTerm_sub_mode]
    exact norm_betaTerm_le_of_comp_opNorm_le hT ι T_op hL2 i a (p_n n) (φ_n n - φ)
      hM_nonneg fun t ↦ hM_mem _ (hpn_mem n hn t)
  have hterm3 : Tendsto (fun n ↦
      ‖betaTerm hT ι T_op hL2 i a (p_n n) φ -
        betaTerm hT ι T_op hL2 i a p φ‖) atTop (𝓝 0) := by
    let μ : Measure ℝ := volume.restrict (Ioo 0 T)
    let D : ℕ → DataSpace X T := fun n ↦
      betaTerm hT ι T_op hL2 i a (p_n n) φ - betaTerm hT ι T_op hL2 i a p φ
    have hD_ae : ∀ᵐ t ∂μ, ∀ n : ℕ,
        D n t = a t • (T_op i (pathRep hT (p_n n) t) (ι φ) -
          T_op i (pathRep hT p t) (ι φ)) := by
      refine ae_all_iff.mpr fun n ↦ ?_
      filter_upwards [Lp.coeFn_sub (betaTerm hT ι T_op hL2 i a (p_n n) φ)
          (betaTerm hT ι T_op hL2 i a p φ),
        betaTerm_apply_ae hT ι T_op hL2 i a (p_n n) φ,
        betaTerm_apply_ae hT ι T_op hL2 i a p φ] with t hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2, ← smul_sub]
    let F : ℕ → ℝ → ℝ := fun n t ↦ ‖D (n + N) t‖ ^ 2
    let bound : ℝ → ℝ := fun t ↦ (2 * M * ‖φ‖) ^ 2 * ‖a t‖ ^ 2
    have hF_meas : ∀ n, AEStronglyMeasurable (F n) μ :=
      fun n ↦ ((Lp.aestronglyMeasurable (D (n + N))).norm).pow 2
    have hbound_int : Integrable bound μ := by
      simpa only [bound, Real.norm_eq_abs, sq_abs] using
        ((Lp.memLp a).integrable_sq).const_mul ((2 * M * ‖φ‖) ^ 2)
    have hF_bound : ∀ n, ∀ᵐ t ∂μ, ‖F n t‖ ≤ bound t := fun n ↦ by
      filter_upwards [hD_ae] with t ht
      have ht' := ht (n + N)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hnorm : ‖D (n + N) t‖ ≤ (2 * M * ‖φ‖) * ‖a t‖ := by
        rw [ht', norm_smul]
        have hdiff : ‖T_op i (pathRep hT (p_n (n + N)) t) (ι φ) -
            T_op i (pathRep hT p t) (ι φ)‖ ≤ 2 * M * ‖φ‖ := by
          have h1 : ‖T_op i (pathRep hT (p_n (n + N)) t) (ι φ)‖ ≤ M * ‖φ‖ :=
            (((T_op i _).comp ι).le_opNorm φ).trans
              (mul_le_mul_of_nonneg_right (hM_mem _ (hpn_mem (n + N) (Nat.le_add_left N n) t))
                (norm_nonneg φ))
          have h2 : ‖T_op i (pathRep hT p t) (ι φ)‖ ≤ M * ‖φ‖ :=
            (((T_op i _).comp ι).le_opNorm φ).trans
              (mul_le_mul_of_nonneg_right (hM_mem _ (hp_mem t)) (norm_nonneg φ))
          linarith [norm_sub_le (T_op i (pathRep hT (p_n (n + N)) t) (ι φ))
            (T_op i (pathRep hT p t) (ι φ))]
        calc ‖a t‖ * ‖T_op i (pathRep hT (p_n (n + N)) t) (ι φ) -
              T_op i (pathRep hT p t) (ι φ)‖
            ≤ ‖a t‖ * (2 * M * ‖φ‖) := mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)
          _ = (2 * M * ‖φ‖) * ‖a t‖ := mul_comm _ _
      calc ‖D (n + N) t‖ ^ 2
          ≤ ((2 * M * ‖φ‖) * ‖a t‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = bound t := by ring
    have hF_lim : ∀ᵐ t ∂μ, Tendsto (fun n ↦ F n t) atTop (𝓝 0) := by
      filter_upwards [hD_ae] with t ht
      have hpath : Tendsto (fun n ↦ pathRep hT (p_n (n + N)) t) atTop (𝓝 (pathRep hT p t)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hp_shift : Tendsto (fun n ↦ TauCeti.sobolevIntervalConst T * ‖p_n (n + N) - p‖)
            atTop (𝓝 0) := by
          have hpn_sub := (tendsto_iff_norm_sub_tendsto_zero.mp hp).comp
            (tendsto_add_atTop_nat N)
          simpa using tendsto_const_nhds.mul hpn_sub
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hp_shift
        simpa [Real.norm_eq_abs, pathRep_sub] using abs_pathRep_le hT (p_n (n + N) - p) t
      have hTop : Tendsto (fun n ↦ T_op i (pathRep hT (p_n (n + N)) t) (ι φ))
          atTop (𝓝 (T_op i (pathRep hT p t) (ι φ))) :=
        ((hA.continuous_apply i φ).tendsto (pathRep hT p t)).comp hpath
      have hsub : Tendsto (fun n ↦ D (n + N) t) atTop (𝓝 0) := by
        have hsmul : Tendsto (fun n ↦ a t • (T_op i (pathRep hT (p_n (n + N)) t) (ι φ) -
            T_op i (pathRep hT p t) (ι φ))) atTop (𝓝 (a t • (0 : X))) :=
          tendsto_const_nhds.smul (by simpa using hTop.sub_const (T_op i (pathRep hT p t) (ι φ)))
        simpa [ht, smul_zero] using hsmul
      simpa [F] using (hsub.norm.pow 2)
    have h_int_lim : Tendsto (fun n ↦ ∫ t, F n t ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) :=
      tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
    rw [integral_zero] at h_int_lim
    have hsq_shift : Tendsto (fun n ↦ ‖D (n + N)‖ ^ 2) atTop (𝓝 0) := by
      simpa only [F, MeasureTheory.Lp.integral_norm_sq_eq_norm_sq] using h_int_lim
    have hsq : Tendsto (fun n ↦ ‖D n‖ ^ 2) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat N).mp hsq_shift
    simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum : Tendsto (fun n ↦
      ‖betaTerm hT ι T_op hL2 i (a_n n) (p_n n) (φ_n n) -
        betaTerm hT ι T_op hL2 i a (p_n n) (φ_n n)‖ +
      ‖betaTerm hT ι T_op hL2 i a (p_n n) (φ_n n) -
        betaTerm hT ι T_op hL2 i a (p_n n) φ‖ +
      ‖betaTerm hT ι T_op hL2 i a (p_n n) φ -
        betaTerm hT ι T_op hL2 i a p φ‖) atTop (𝓝 0) := by
    simpa using (hterm1.add hterm2).add hterm3
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum
  calc ‖betaTerm hT ι T_op hL2 i (a_n n) (p_n n) (φ_n n) -
        betaTerm hT ι T_op hL2 i a p φ‖
      ≤ ‖betaTerm hT ι T_op hL2 i (a_n n) (p_n n) (φ_n n) -
          betaTerm hT ι T_op hL2 i a (p_n n) (φ_n n)‖ +
        ‖betaTerm hT ι T_op hL2 i a (p_n n) (φ_n n) -
          betaTerm hT ι T_op hL2 i a p φ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖betaTerm hT ι T_op hL2 i (a_n n) (p_n n) (φ_n n) -
          betaTerm hT ι T_op hL2 i a (p_n n) (φ_n n)‖ +
        (‖betaTerm hT ι T_op hL2 i a (p_n n) (φ_n n) -
          betaTerm hT ι T_op hL2 i a (p_n n) φ‖ +
        ‖betaTerm hT ι T_op hL2 i a (p_n n) φ -
          betaTerm hT ι T_op hL2 i a p φ‖) := by
      gcongr; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = _ := by ring

/-- Strong continuity of the reconstruction map `β : 𝒵 → L²(0, T; X)` for any Banach space `Y`
under `TransformationAssumption` and `TransformedModesInL2`. -/
theorem continuous_betaMap {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hA : TransformationAssumption ι T_op)
    (hL2 : TransformedModesInL2 hT ι T_op) :
    Continuous (betaMap hT ι T_op hL2) := by
  have heq : betaMap hT ι T_op hL2 = fun w ↦
      ∑ i : Fin r, betaTerm hT ι T_op hL2 i (coeffCompL r T i w.1) (w.2.1 i) (w.2.2 i) := by
    ext w
    rw [betaMap_def]
    simp [coeffCompL_apply]
  rw [heq]
  refine continuous_sum_finset (Finset.univ : Finset (Fin r)) _ fun i _ ↦ ?_
  have hcomp : Continuous (fun w : CombinedSpace Y r T ↦
      ((coeffCompL r T i w.1, w.2.1 i, w.2.2 i) :
        CoeffScalarSpace T × PathScalarSpace T × Y)) :=
    ((coeffCompL r T i).continuous.comp continuous_fst).prodMk
      (((PiLp.continuous_apply 2 (fun _ : Fin r ↦ PathScalarSpace T) i).comp
        (continuous_fst.comp continuous_snd)).prodMk
        ((PiLp.continuous_apply 2 (fun _ : Fin r ↦ Y) i).comp
          (continuous_snd.comp continuous_snd)))
  exact (continuous_betaTerm hT ι T_op hA hL2 i).comp hcomp

/-- Strong continuity of the cost functional `J : 𝒵 → ℝ` for any Banach space `Y` under
`TransformationAssumption` and `TransformedModesInL2`. -/
theorem continuous_costFunctional {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hA : TransformationAssumption ι T_op)
    (hL2 : TransformedModesInL2 hT ι T_op)
    (z : DataSpace X T) :
    Continuous (costFunctional hT ι T_op hL2 z) := by
  have heq : costFunctional hT ι T_op hL2 z =
      fun w ↦ (1 / 2 : ℝ) * ‖z - betaMap hT ι T_op hL2 w‖ ^ 2 :=
    funext (costFunctional_def hT ι T_op hL2 z)
  rw [heq]
  exact continuous_const.mul
    ((continuous_const.sub (continuous_betaMap hT ι T_op hA hL2)).norm.pow 2)

private lemma tendsto_toWeakSpace_comp_clm {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {u : ℕ → E} {x : E}
    (hu : Tendsto (fun k ↦ toWeakSpace ℝ E (u k)) atTop (𝓝 (toWeakSpace ℝ E x))) :
    Tendsto (fun k ↦ toWeakSpace ℝ F (L (u k))) atTop (𝓝 (toWeakSpace ℝ F (L x))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢
  intro f
  exact hu (f.comp L)

private lemma tendsto_toWeakSpace_sub {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {x : E}
    (hu : Tendsto (fun k ↦ toWeakSpace ℝ E (u k)) atTop (𝓝 (toWeakSpace ℝ E x))) :
    Tendsto (fun k ↦ toWeakSpace ℝ E (u k - x)) atTop (𝓝 (toWeakSpace ℝ E 0)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢
  intro f
  simpa using (hu f).sub_const (f x)

private lemma tendsto_toWeakSpace_betaMap_subseq {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (hι : IsCompactOperator ι)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hA : TransformationAssumption ι T_op)
    (hL2 : TransformedModesInL2 hT ι T_op)
    (hBdd : LocallyOpNormBounded T_op)
    {u : ℕ → CombinedSpace Y r T}
    (hu_bdd : ∃ B : ℝ, ∀ k : ℕ, ‖u k‖ ≤ B)
    {u_star : CombinedSpace Y r T}
    (hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ (CombinedSpace Y r T) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (CombinedSpace Y r T) u_star)))
    {φ : ℕ → ℕ} (hφ_top : Tendsto φ atTop atTop)
    (hpath_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ i : Fin r,
      Tendsto (fun n ↦ pathRep hT ((u (φ n)).2.1 i) t) atTop
        (𝓝 (pathRep hT (u_star.2.1 i) t))) :
    Tendsto (fun n ↦ toWeakSpace ℝ (DataSpace X T) (betaMap hT ι T_op hL2 (u (φ n))))
      atTop (𝓝 (toWeakSpace ℝ (DataSpace X T) (betaMap hT ι T_op hL2 u_star))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro Φ
  let f : DataSpace X T := (InnerProductSpace.toDual ℝ (DataSpace X T)).symm Φ
  have hΦ : ∀ g : DataSpace X T, Φ g = ⟪f, g⟫_ℝ := fun g ↦ by
    simp [f]
  simp_rw [hΦ]
  have hweak_sub := hu_weak.comp hφ_top
  obtain ⟨B, hB⟩ := hu_bdd
  have hB_nonneg : 0 ≤ B := (norm_nonneg (u 0)).trans (hB 0)
  let R : ℝ := TauCeti.sobolevIntervalConst T * max B ‖u_star‖
  have hC_nonneg : 0 ≤ TauCeti.sobolevIntervalConst T := TauCeti.sobolevIntervalConst_nonneg T
  have hpath_bd_u : ∀ k (i : Fin r) (t : ℝ),
      pathRep hT ((u k).2.1 i) t ∈ Icc (-R) R := fun k i t ↦ by
    have hnorm : ‖(u k).2.1 i‖ ≤ max B ‖u_star‖ :=
      (norm_path_apply_le _ i).trans ((le_max_left _ _).trans ((norm_snd_le (u k)).trans
        ((hB k).trans (le_max_left B ‖u_star‖))))
    have hle : |pathRep hT ((u k).2.1 i) t| ≤ R :=
      (abs_pathRep_le hT _ t).trans (mul_le_mul_of_nonneg_left hnorm hC_nonneg)
    exact abs_le.mp hle
  have hpath_bd_star : ∀ (i : Fin r) (t : ℝ),
      pathRep hT (u_star.2.1 i) t ∈ Icc (-R) R := fun i t ↦ by
    have hnorm : ‖u_star.2.1 i‖ ≤ max B ‖u_star‖ :=
      (norm_path_apply_le _ i).trans ((le_max_left _ _).trans ((norm_snd_le u_star).trans
        (le_max_right B ‖u_star‖)))
    have hle : |pathRep hT (u_star.2.1 i) t| ≤ R :=
      (abs_pathRep_le hT _ t).trans (mul_le_mul_of_nonneg_left hnorm hC_nonneg)
    exact abs_le.mp hle
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hterm : ∀ i : Fin r, Tendsto (fun n ↦
      ⟪f, betaTerm hT ι T_op hL2 i (coeffComp (u (φ n)).1 i)
        ((u (φ n)).2.1 i) ((u (φ n)).2.2 i)⟫_ℝ) atTop
      (𝓝 ⟪f, betaTerm hT ι T_op hL2 i (coeffComp u_star.1 i)
        (u_star.2.1 i) (u_star.2.2 i)⟫_ℝ) := by
    intro i
    obtain ⟨M₀, hM₀⟩ := hBdd i R
    let M : ℝ := max M₀ 0
    have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
    have hM_mem : ∀ q ∈ Icc (-R) R, ‖T_op i q‖ ≤ M :=
      fun q hq ↦ (hM₀ q hq).trans (le_max_left M₀ 0)
    let L_mode : CombinedSpace Y r T →L[ℝ] Y :=
      (PiLp.proj 2 (fun _ : Fin r ↦ Y) i).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    have hmode_weak : Tendsto (fun n ↦ toWeakSpace ℝ Y ((u (φ n)).2.2 i - u_star.2.2 i))
        atTop (𝓝 (toWeakSpace ℝ Y 0)) :=
      tendsto_toWeakSpace_sub (tendsto_toWeakSpace_comp_clm L_mode hweak_sub)
    have hmode_bdd : ∃ C : ℝ, ∀ n : ℕ, ‖(u (φ n)).2.2 i - u_star.2.2 i‖ ≤ C :=
      ⟨B + ‖u_star‖, fun n ↦ (norm_sub_le _ _).trans (add_le_add
        ((norm_mode_apply_le _ i).trans ((le_max_right _ _).trans
          ((norm_snd_le (u (φ n))).trans (hB (φ n)))))
        ((norm_mode_apply_le _ i).trans ((le_max_right _ _).trans (norm_snd_le u_star))))⟩
    have hι_lim : Tendsto (fun n ↦ ‖ι ((u (φ n)).2.2 i - u_star.2.2 i)‖) atTop (𝓝 0) :=
      hι.tendsto_norm_zero_of_weak_null hmode_bdd
        (fun ψ ↦ by simpa only [map_zero] using
          TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hmode_weak ψ)
    let g_n : ℕ → ℝ → ℝ := fun n t ↦
      ⟪f t, T_op i (pathRep hT ((u (φ n)).2.1 i) t) (ι ((u (φ n)).2.2 i))⟫_ℝ
    let g_star : ℝ → ℝ := fun t ↦
      ⟪f t, T_op i (pathRep hT (u_star.2.1 i) t) (ι (u_star.2.2 i))⟫_ℝ
    have hg_n_memLp : ∀ n : ℕ, MemLp (g_n n) 2 μ := fun n ↦ by
      have hcont : Continuous (fun t ↦
          T_op i (pathRep hT ((u (φ n)).2.1 i) t) (ι ((u (φ n)).2.2 i))) :=
        (hA.continuous_apply i _).comp (continuous_pathRep hT _)
      have hmeas : AEStronglyMeasurable (g_n n) μ :=
        continuous_inner.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable f).prodMk hcont.aestronglyMeasurable)
      have hbd : ∀ᵐ t ∂μ, ‖g_n n t‖ ≤ (M * ‖ι ((u (φ n)).2.2 i)‖) * ‖f t‖ :=
        Eventually.of_forall fun t ↦ by
          have hTle : ‖T_op i (pathRep hT ((u (φ n)).2.1 i) t) (ι ((u (φ n)).2.2 i))‖ ≤
              M * ‖ι ((u (φ n)).2.2 i)‖ :=
            ((T_op i _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
              (hM_mem _ (hpath_bd_u (φ n) i t)) (norm_nonneg _))
          calc ‖g_n n t‖
              ≤ ‖f t‖ * ‖T_op i (pathRep hT ((u (φ n)).2.1 i) t) (ι ((u (φ n)).2.2 i))‖ :=
                norm_inner_le_norm _ _
            _ ≤ ‖f t‖ * (M * ‖ι ((u (φ n)).2.2 i)‖) :=
              mul_le_mul_of_nonneg_left hTle (norm_nonneg _)
            _ = (M * ‖ι ((u (φ n)).2.2 i)‖) * ‖f t‖ := mul_comm _ _
      exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas hbd 2).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f))
    have hg_star_memLp : MemLp g_star 2 μ := by
      have hcont : Continuous (fun t ↦
          T_op i (pathRep hT (u_star.2.1 i) t) (ι (u_star.2.2 i))) :=
        (hA.continuous_apply i _).comp (continuous_pathRep hT _)
      have hmeas : AEStronglyMeasurable g_star μ :=
        continuous_inner.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable f).prodMk hcont.aestronglyMeasurable)
      have hbd : ∀ᵐ t ∂μ, ‖g_star t‖ ≤ (M * ‖ι (u_star.2.2 i)‖) * ‖f t‖ :=
        Eventually.of_forall fun t ↦ by
          have hTle : ‖T_op i (pathRep hT (u_star.2.1 i) t) (ι (u_star.2.2 i))‖ ≤
              M * ‖ι (u_star.2.2 i)‖ :=
            ((T_op i _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
              (hM_mem _ (hpath_bd_star i t)) (norm_nonneg _))
          calc ‖g_star t‖
              ≤ ‖f t‖ * ‖T_op i (pathRep hT (u_star.2.1 i) t) (ι (u_star.2.2 i))‖ :=
                norm_inner_le_norm _ _
            _ ≤ ‖f t‖ * (M * ‖ι (u_star.2.2 i)‖) :=
              mul_le_mul_of_nonneg_left hTle (norm_nonneg _)
            _ = (M * ‖ι (u_star.2.2 i)‖) * ‖f t‖ := mul_comm _ _
      exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas hbd 2).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f))
    let G_n : ℕ → CoeffScalarSpace T := fun n ↦ (hg_n_memLp n).toLp (g_n n)
    let G_star : CoeffScalarSpace T := hg_star_memLp.toLp g_star
    have hG_tendsto : Tendsto G_n atTop (𝓝 G_star) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      let F : ℕ → ℝ → ℝ := fun n t ↦ ‖(G_n n - G_star) t‖ ^ 2
      have hG_ae : ∀ᵐ t ∂μ, ∀ n : ℕ, (G_n n - G_star) t = g_n n t - g_star t := by
        refine ae_all_iff.mpr fun n ↦ ?_
        filter_upwards [Lp.coeFn_sub (G_n n) G_star, (hg_n_memLp n).coeFn_toLp,
          hg_star_memLp.coeFn_toLp] with t hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2]
      have hF_meas : ∀ n, AEStronglyMeasurable (F n) μ :=
        fun n ↦ ((Lp.aestronglyMeasurable (G_n n - G_star)).norm).pow 2
      let bound : ℝ → ℝ := fun t ↦ (M * ‖ι‖ * (B + ‖u_star‖)) ^ 2 * ‖f t‖ ^ 2
      have hbound_int : Integrable bound μ :=
        ((Lp.memLp f).norm.integrable_sq).const_mul ((M * ‖ι‖ * (B + ‖u_star‖)) ^ 2)
      have hF_bound : ∀ n, ∀ᵐ t ∂μ, ‖F n t‖ ≤ bound t := fun n ↦ by
        filter_upwards [hG_ae] with t ht
        rw [Real.norm_of_nonneg (sq_nonneg _), ht n]
        have h1 : |g_n n t| ≤ M * ‖ι‖ * B * ‖f t‖ := by
          have hnorm_mode : ‖(u (φ n)).2.2 i‖ ≤ B :=
            (norm_mode_apply_le _ i).trans ((le_max_right _ _).trans
              ((norm_snd_le (u (φ n))).trans (hB (φ n))))
          have hT1 : ‖T_op i (pathRep hT ((u (φ n)).2.1 i) t) (ι ((u (φ n)).2.2 i))‖ ≤
              M * ‖ι‖ * B := by
            calc ‖T_op i (pathRep hT ((u (φ n)).2.1 i) t) (ι ((u (φ n)).2.2 i))‖
                ≤ ‖T_op i (pathRep hT ((u (φ n)).2.1 i) t)‖ * ‖ι ((u (φ n)).2.2 i)‖ :=
                  (T_op i _).le_opNorm _
              _ ≤ M * (‖ι‖ * B) := mul_le_mul (hM_mem _ (hpath_bd_u (φ n) i t))
                  ((ι.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnorm_mode (norm_nonneg _)))
                  (norm_nonneg _) hM_nonneg
              _ = M * ‖ι‖ * B := (mul_assoc _ _ _).symm
          calc |g_n n t| = ‖g_n n t‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖f t‖ * ‖T_op i (pathRep hT ((u (φ n)).2.1 i) t) (ι ((u (φ n)).2.2 i))‖ :=
              norm_inner_le_norm _ _
            _ ≤ ‖f t‖ * (M * ‖ι‖ * B) := mul_le_mul_of_nonneg_left hT1 (norm_nonneg _)
            _ = M * ‖ι‖ * B * ‖f t‖ := mul_comm _ _
        have h2 : |g_star t| ≤ M * ‖ι‖ * ‖u_star‖ * ‖f t‖ := by
          have hnorm_mode : ‖u_star.2.2 i‖ ≤ ‖u_star‖ :=
            (norm_mode_apply_le _ i).trans ((le_max_right _ _).trans (norm_snd_le u_star))
          have hT2 : ‖T_op i (pathRep hT (u_star.2.1 i) t) (ι (u_star.2.2 i))‖ ≤
              M * ‖ι‖ * ‖u_star‖ := by
            calc ‖T_op i (pathRep hT (u_star.2.1 i) t) (ι (u_star.2.2 i))‖
                ≤ ‖T_op i (pathRep hT (u_star.2.1 i) t)‖ * ‖ι (u_star.2.2 i)‖ :=
                  (T_op i _).le_opNorm _
              _ ≤ M * (‖ι‖ * ‖u_star‖) := mul_le_mul (hM_mem _ (hpath_bd_star i t))
                  ((ι.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnorm_mode (norm_nonneg _)))
                  (norm_nonneg _) hM_nonneg
              _ = M * ‖ι‖ * ‖u_star‖ := (mul_assoc _ _ _).symm
          calc |g_star t| = ‖g_star t‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖f t‖ * ‖T_op i (pathRep hT (u_star.2.1 i) t) (ι (u_star.2.2 i))‖ :=
              norm_inner_le_norm _ _
            _ ≤ ‖f t‖ * (M * ‖ι‖ * ‖u_star‖) := mul_le_mul_of_nonneg_left hT2 (norm_nonneg _)
            _ = M * ‖ι‖ * ‖u_star‖ * ‖f t‖ := mul_comm _ _
        have hdiff : ‖g_n n t - g_star t‖ ≤ M * ‖ι‖ * (B + ‖u_star‖) * ‖f t‖ := by
          rw [Real.norm_eq_abs]
          calc |g_n n t - g_star t| ≤ |g_n n t| + |g_star t| := abs_sub _ _
            _ ≤ M * ‖ι‖ * B * ‖f t‖ + M * ‖ι‖ * ‖u_star‖ * ‖f t‖ := add_le_add h1 h2
            _ = M * ‖ι‖ * (B + ‖u_star‖) * ‖f t‖ := by ring
        calc ‖g_n n t - g_star t‖ ^ 2
            ≤ (M * ‖ι‖ * (B + ‖u_star‖) * ‖f t‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hdiff 2
          _ = bound t := by ring
      have hF_lim : ∀ᵐ t ∂μ, Tendsto (fun n ↦ F n t) atTop (𝓝 0) := by
        filter_upwards [hG_ae, hpath_ae] with t ht hpt
        have hTop_diff : Tendsto (fun n ↦
            ‖T_op i (pathRep hT ((u (φ n)).2.1 i) t) (ι ((u (φ n)).2.2 i)) -
              T_op i (pathRep hT (u_star.2.1 i) t) (ι (u_star.2.2 i))‖) atTop (𝓝 0) := by
          have hbound_norm : ∀ n,
              ‖T_op i (pathRep hT ((u (φ n)).2.1 i) t) (ι ((u (φ n)).2.2 i)) -
                T_op i (pathRep hT (u_star.2.1 i) t) (ι (u_star.2.2 i))‖ ≤
                M * ‖ι ((u (φ n)).2.2 i - u_star.2.2 i)‖ +
                  ‖T_op i (pathRep hT ((u (φ n)).2.1 i) t) (ι (u_star.2.2 i)) -
                    T_op i (pathRep hT (u_star.2.1 i) t) (ι (u_star.2.2 i))‖ := fun n ↦ by
            have hdecomp :
                T_op i (pathRep hT ((u (φ n)).2.1 i) t) (ι ((u (φ n)).2.2 i)) -
                  T_op i (pathRep hT (u_star.2.1 i) t) (ι (u_star.2.2 i)) =
                T_op i (pathRep hT ((u (φ n)).2.1 i) t) (ι ((u (φ n)).2.2 i - u_star.2.2 i)) +
                  (T_op i (pathRep hT ((u (φ n)).2.1 i) t) (ι (u_star.2.2 i)) -
                    T_op i (pathRep hT (u_star.2.1 i) t) (ι (u_star.2.2 i))) := by
              rw [map_sub, map_sub]
              abel
            rw [hdecomp]
            refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
            exact ((T_op i _).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hM_mem _ (hpath_bd_u (φ n) i t)) (norm_nonneg _))
          have hlim_sum : Tendsto (fun n ↦
              M * ‖ι ((u (φ n)).2.2 i - u_star.2.2 i)‖ +
                ‖T_op i (pathRep hT ((u (φ n)).2.1 i) t) (ι (u_star.2.2 i)) -
                  T_op i (pathRep hT (u_star.2.1 i) t) (ι (u_star.2.2 i))‖)
              atTop (𝓝 0) := by
            have h1 : Tendsto (fun n ↦ M * ‖ι ((u (φ n)).2.2 i - u_star.2.2 i)‖)
                atTop (𝓝 0) := by
              simpa using tendsto_const_nhds.mul hι_lim
            have h2 : Tendsto (fun n ↦
                ‖T_op i (pathRep hT ((u (φ n)).2.1 i) t) (ι (u_star.2.2 i)) -
                  T_op i (pathRep hT (u_star.2.1 i) t) (ι (u_star.2.2 i))‖) atTop (𝓝 0) :=
              tendsto_iff_norm_sub_tendsto_zero.mp
                (((hA.continuous_apply i (u_star.2.2 i)).tendsto
                  (pathRep hT (u_star.2.1 i) t)).comp (hpt i))
            simpa using h1.add h2
          exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound_norm hlim_sum
        have hTop_conv : Tendsto (fun n ↦
            T_op i (pathRep hT ((u (φ n)).2.1 i) t) (ι ((u (φ n)).2.2 i))) atTop
            (𝓝 (T_op i (pathRep hT (u_star.2.1 i) t) (ι (u_star.2.2 i)))) :=
          tendsto_iff_norm_sub_tendsto_zero.mpr hTop_diff
        have hg_conv : Tendsto (fun n ↦ g_n n t) atTop (𝓝 (g_star t)) :=
          (tendsto_const_nhds (x := f t)).inner hTop_conv
        have hsq_g : Tendsto (fun n ↦ ‖g_n n t - g_star t‖ ^ 2) atTop (𝓝 0) := by
          simpa using (hg_conv.sub_const (g_star t)).norm.pow 2
        exact hsq_g.congr fun n ↦ by simp only [F, ht n]
      have h_int_lim := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int
        hF_bound hF_lim
      rw [integral_zero] at h_int_lim
      have hsq : Tendsto (fun n ↦ ‖G_n n - G_star‖ ^ 2) atTop (𝓝 0) := by
        simpa only [F, MeasureTheory.Lp.integral_norm_sq_eq_norm_sq] using h_int_lim
      simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto 0).comp hsq
    have hinner_eq_n : ∀ n : ℕ,
        ⟪f, betaTerm hT ι T_op hL2 i (coeffComp (u (φ n)).1 i)
          ((u (φ n)).2.1 i) ((u (φ n)).2.2 i)⟫_ℝ =
        ⟪coeffComp (u (φ n)).1 i, G_n n⟫_ℝ := fun n ↦ by
      rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_toLp _ (hg_n_memLp n)]
      refine integral_congr_ae ?_
      filter_upwards [betaTerm_apply_ae hT ι T_op hL2 i (coeffComp (u (φ n)).1 i)
        ((u (φ n)).2.1 i) ((u (φ n)).2.2 i)] with t ht
      rw [ht, real_inner_smul_right, RCLike.inner_apply, conj_trivial, mul_comm]
    have hinner_eq_star :
        ⟪f, betaTerm hT ι T_op hL2 i (coeffComp u_star.1 i)
          (u_star.2.1 i) (u_star.2.2 i)⟫_ℝ =
        ⟪coeffComp u_star.1 i, G_star⟫_ℝ := by
      rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_toLp _ hg_star_memLp]
      refine integral_congr_ae ?_
      filter_upwards [betaTerm_apply_ae hT ι T_op hL2 i (coeffComp u_star.1 i)
        (u_star.2.1 i) (u_star.2.2 i)] with t ht
      rw [ht, real_inner_smul_right, RCLike.inner_apply, conj_trivial, mul_comm]
    simp_rw [hinner_eq_n, hinner_eq_star]
    let L_coeff : CombinedSpace Y r T →L[ℝ] CoeffScalarSpace T :=
      (coeffCompL r T i).comp (ContinuousLinearMap.fst ℝ _ _)
    have hcoeff_weak : Tendsto (fun n ↦
        toWeakSpace ℝ (CoeffScalarSpace T) (coeffComp (u (φ n)).1 i)) atTop
        (𝓝 (toWeakSpace ℝ (CoeffScalarSpace T) (coeffComp u_star.1 i))) := by
      simpa [L_coeff, coeffCompL_apply] using tendsto_toWeakSpace_comp_clm L_coeff hweak_sub
    have hdual_lim : Tendsto (fun n ↦ ⟪coeffComp (u (φ n)).1 i, G_star⟫_ℝ) atTop
        (𝓝 ⟪coeffComp u_star.1 i, G_star⟫_ℝ) := by
      have h1 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hcoeff_weak)
        (innerSL ℝ G_star)
      simpa [innerSL_apply_apply, real_inner_comm] using h1
    have hdiff_lim : Tendsto (fun n ↦
        ‖⟪coeffComp (u (φ n)).1 i, G_n n⟫_ℝ - ⟪coeffComp u_star.1 i, G_star⟫_ℝ‖)
        atTop (𝓝 0) := by
      have hlim_sum : Tendsto (fun n ↦
          B * ‖G_n n - G_star‖ +
            ‖⟪coeffComp (u (φ n)).1 i, G_star⟫_ℝ - ⟪coeffComp u_star.1 i, G_star⟫_ℝ‖)
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hG_tendsto)).add
          (tendsto_iff_norm_sub_tendsto_zero.mp hdual_lim)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim_sum
      have hdecomp : ⟪coeffComp (u (φ n)).1 i, G_n n⟫_ℝ - ⟪coeffComp u_star.1 i, G_star⟫_ℝ =
          ⟪coeffComp (u (φ n)).1 i, G_n n - G_star⟫_ℝ +
            (⟪coeffComp (u (φ n)).1 i, G_star⟫_ℝ - ⟪coeffComp u_star.1 i, G_star⟫_ℝ) := by
        rw [inner_sub_right]
        ring
      rw [hdecomp]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      have hAn : ‖coeffComp (u (φ n)).1 i‖ ≤ B :=
        (norm_coeffComp_le _ i).trans ((norm_fst_le (u (φ n))).trans (hB (φ n)))
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hAn (norm_nonneg _))
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hdiff_lim
  have hsum_lim : Tendsto (fun n ↦ ∑ i : Fin r,
      ⟪f, betaTerm hT ι T_op hL2 i (coeffComp (u (φ n)).1 i)
        ((u (φ n)).2.1 i) ((u (φ n)).2.2 i)⟫_ℝ) atTop
      (𝓝 (∑ i : Fin r, ⟪f, betaTerm hT ι T_op hL2 i (coeffComp u_star.1 i)
        (u_star.2.1 i) (u_star.2.2 i)⟫_ℝ)) :=
    tendsto_sum_finset Finset.univ _ _ fun i _ ↦ hterm i
  simpa only [betaMap_def, inner_sum] using hsum_lim

/-- Sequential weak lower semicontinuity of `J` on norm-bounded sequences under
`LocallyOpNormBounded` and compact embedding `ι`. -/
theorem weakSeqLsc_costFunctional_on_bounded {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (hι : IsCompactOperator ι)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hA : TransformationAssumption ι T_op)
    (hL2 : TransformedModesInL2 hT ι T_op)
    (hBdd : LocallyOpNormBounded T_op)
    (z : DataSpace X T)
    (u : ℕ → CombinedSpace Y r T)
    (hu_bdd : ∃ B : ℝ, ∀ k : ℕ, ‖u k‖ ≤ B)
    (u_star : CombinedSpace Y r T)
    (hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ (CombinedSpace Y r T) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (CombinedSpace Y r T) u_star))) :
    (costFunctional hT ι T_op hL2 z u_star : EReal) ≤
      liminf (fun k ↦ (costFunctional hT ι T_op hL2 z (u k) : EReal)) atTop := by
  set L : EReal := liminf (fun k ↦ (costFunctional hT ι T_op hL2 z (u k) : EReal)) atTop
  obtain ⟨σ₀, hσ₀_lim, hσ₀_top⟩ := exists_seq_tendsto_liminf
    (f := atTop) (u := fun k ↦ (costFunctional hT ι T_op hL2 z (u k) : EReal))
  let P_vec : ℕ → CoeffSpace r T := fun n ↦
    coeffOfComps (fun i ↦ TauCeti.W1p.valueL ((u (σ₀ n)).2.1 i))
  let P_star : CoeffSpace r T :=
    coeffOfComps (fun i ↦ TauCeti.W1p.valueL (u_star.2.1 i))
  have hP_lim : Tendsto P_vec atTop (𝓝 P_star) := by
    have hcomp_lim : ∀ i : Fin r,
        Tendsto (fun n ↦ TauCeti.W1p.valueL ((u (σ₀ n)).2.1 i)) atTop
          (𝓝 (TauCeti.W1p.valueL (u_star.2.1 i))) := by
      intro i
      obtain ⟨B, hB⟩ := hu_bdd
      let L_path : CombinedSpace Y r T →L[ℝ] PathScalarSpace T :=
        (PiLp.proj 2 (fun _ : Fin r ↦ PathScalarSpace T) i).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
      have hpath_weak : Tendsto (fun n ↦
          toWeakSpace ℝ (PathScalarSpace T) ((u (σ₀ n)).2.1 i - u_star.2.1 i)) atTop
          (𝓝 (toWeakSpace ℝ (PathScalarSpace T) 0)) :=
        tendsto_toWeakSpace_sub (tendsto_toWeakSpace_comp_clm L_path (hu_weak.comp hσ₀_top))
      have hpath_bdd : ∃ C : ℝ, ∀ n : ℕ, ‖(u (σ₀ n)).2.1 i - u_star.2.1 i‖ ≤ C :=
        ⟨B + ‖u_star‖, fun n ↦ (norm_sub_le _ _).trans (add_le_add
          ((norm_path_apply_le _ i).trans ((le_max_left _ _).trans
            ((norm_snd_le (u (σ₀ n))).trans (hB (σ₀ n)))))
          ((norm_path_apply_le _ i).trans ((le_max_left _ _).trans (norm_snd_le u_star))))⟩
      have hval_sub := (TauCeti.W1p.isCompactOperator_valueL_interval (p := 2)
        (by norm_num) hT).tendsto_norm_zero_of_weak_null hpath_bdd
        (fun f ↦ by simpa only [map_zero] using
          TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hpath_weak f)
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      simpa [map_sub] using hval_sub
    have hpi : Tendsto (fun n (i : Fin r) ↦ TauCeti.W1p.valueL ((u (σ₀ n)).2.1 i)) atTop
        (𝓝 (fun i ↦ TauCeti.W1p.valueL (u_star.2.1 i))) :=
      tendsto_pi_nhds.mpr hcomp_lim
    have heq_vec : P_vec = fun n ↦
        coeffOfCompsL r T (fun i ↦ TauCeti.W1p.valueL ((u (σ₀ n)).2.1 i)) :=
      funext fun n ↦ coeffOfComps_def _
    have heq_star : P_star =
        coeffOfCompsL r T (fun i ↦ TauCeti.W1p.valueL (u_star.2.1 i)) :=
      coeffOfComps_def _
    rw [heq_vec, heq_star]
    exact ((coeffOfCompsL r T).continuous.tendsto _).comp hpi
  obtain ⟨τ, hτ_mono, hτ_ae⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hP_lim).exists_seq_tendsto_ae
  let φ : ℕ → ℕ := σ₀ ∘ τ
  have hφ_top : Tendsto φ atTop atTop := hσ₀_top.comp hτ_mono.tendsto_atTop
  have hpath_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ i : Fin r,
      Tendsto (fun n ↦ pathRep hT ((u (φ n)).2.1 i) t) atTop
        (𝓝 (pathRep hT (u_star.2.1 i) t)) := by
    let μ : Measure ℝ := volume.restrict (Ioo 0 T)
    have hcoe_n : ∀ᵐ t ∂μ, ∀ n : ℕ,
        P_vec (τ n) t = (WithLp.equiv 2 (Fin r → ℝ)).symm
          fun i ↦ TauCeti.W1p.valueL ((u (φ n)).2.1 i) t :=
      ae_all_iff.mpr fun n ↦ coeffOfComps_apply_ae _
    have hcoe_star : ∀ᵐ t ∂μ,
        P_star t = (WithLp.equiv 2 (Fin r → ℝ)).symm
          fun i ↦ TauCeti.W1p.valueL (u_star.2.1 i) t :=
      coeffOfComps_apply_ae _
    have hrep_n : ∀ᵐ t ∂μ, ∀ (n : ℕ) (i : Fin r),
        TauCeti.W1p.valueL ((u (φ n)).2.1 i) t = pathRep hT ((u (φ n)).2.1 i) t :=
      ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun i ↦ by
        filter_upwards [value_ae_eq_pathRep hT ((u (φ n)).2.1 i)] with t ht
        rw [TauCeti.W1p.valueL_apply]
        exact ht
    have hrep_star : ∀ᵐ t ∂μ, ∀ i : Fin r,
        TauCeti.W1p.valueL (u_star.2.1 i) t = pathRep hT (u_star.2.1 i) t :=
      ae_all_iff.mpr fun i ↦ by
        filter_upwards [value_ae_eq_pathRep hT (u_star.2.1 i)] with t ht
        rw [TauCeti.W1p.valueL_apply]
        exact ht
    filter_upwards [hτ_ae, hcoe_n, hcoe_star, hrep_n, hrep_star] with t ht hcn hcs hrn hrs i
    have hproj := ((EuclideanSpace.proj i :
      StrongDual ℝ (EuclideanSpace ℝ (Fin r))).continuous.tendsto (P_star t)).comp ht
    dsimp only [Function.comp_def] at hproj
    have heq_rhs : (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin r))) (P_star t) =
        pathRep hT (u_star.2.1 i) t := by
      rw [hcs]
      simp [hrs i]
    rw [heq_rhs] at hproj
    refine hproj.congr fun n ↦ ?_
    rw [hcn n]
    simp [hrn n i]
  have hbeta_weak := tendsto_toWeakSpace_betaMap_subseq hT ι hι T_op hA hL2 hBdd
    hu_bdd hu_weak hφ_top hpath_ae
  have hdiff_weak : Tendsto (fun n ↦
      toWeakSpace ℝ (DataSpace X T) (z - betaMap hT ι T_op hL2 (u (φ n)))) atTop
      (𝓝 (toWeakSpace ℝ (DataSpace X T) (z - betaMap hT ι T_op hL2 u_star))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hbeta_weak ⊢
    intro f
    simpa [map_sub] using (tendsto_const_nhds (x := f z)).sub (hbeta_weak f)
  have hnorm_lsc : ‖z - betaMap hT ι T_op hL2 u_star‖ ^ 2 ≤
      liminf (fun n ↦ ‖z - betaMap hT ι T_op hL2 (u (φ n))‖ ^ 2) atTop := by
    simpa only [Real.rpow_two] using
      TauCeti.rpow_norm_le_liminf_of_tendsto_toWeakSpace (p := 2) (by norm_num) hdiff_weak
  have hJ_lim : Tendsto (fun n ↦ (costFunctional hT ι T_op hL2 z (u (φ n)) : EReal))
      atTop (𝓝 L) := hσ₀_lim.comp hτ_mono.tendsto_atTop
  cases hL : L with
  | bot =>
    exfalso
    have h0le : (0 : EReal) ≤ L := le_liminf_of_le (by isBoundedDefault)
      (Eventually.of_forall fun k ↦ EReal.coe_nonneg.mpr
        (costFunctional_nonneg hT ι T_op hL2 z (u k)))
    rw [hL] at h0le
    exact not_lt_of_ge h0le EReal.bot_lt_zero
  | top =>
    exact le_top
  | coe rL =>
    rw [hL] at hJ_lim
    have hJ_real : Tendsto (fun n ↦ costFunctional hT ι T_op hL2 z (u (φ n)))
        atTop (𝓝 rL) := EReal.tendsto_coe.mp hJ_lim
    have hnorm_lim : Tendsto (fun n ↦ ‖z - betaMap hT ι T_op hL2 (u (φ n))‖ ^ 2)
        atTop (𝓝 (2 * rL)) := by
      have h2 := tendsto_const_nhds (x := (2 : ℝ)) |>.mul hJ_real
      refine h2.congr fun n ↦ ?_
      rw [costFunctional_def]
      ring
    rw [hnorm_lim.liminf_eq] at hnorm_lsc
    refine EReal.coe_le_coe_iff.mpr ?_
    rw [costFunctional_def]
    linarith

/-- Global sequential weak lower semicontinuity of `costFunctional` under `LocallyOpNormBounded`
and compact embedding `ι`. -/
theorem isWeakSeqLowerSemicontinuous_costFunctional {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T) (ι : Y →L[ℝ] X)
    (hι : IsCompactOperator ι)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hA : TransformationAssumption ι T_op)
    (hL2 : TransformedModesInL2 hT ι T_op)
    (hBdd : LocallyOpNormBounded T_op)
    (z : DataSpace X T) :
    TauCeti.IsWeakSeqLowerSemicontinuous
      (fun w : CombinedSpace Y r T ↦ (costFunctional hT ι T_op hL2 z w : EReal)) := by
  rw [TauCeti.isWeakSeqLowerSemicontinuous_iff]
  intro u_star u hu_weak
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
    hu_weak.isBounded_range_of_toWeakSpace
  exact weakSeqLsc_costFunctional_on_bounded hT ι hι T_op hA hL2 hBdd z u
    ⟨B, fun k ↦ hB (u k) (mem_range_self k)⟩ u_star hu_weak

end ContinuityAndWeakLsc

section ExistenceAndPenalty

/-- Existence of a minimizer for the constrained optimization problem over `𝒜_C` (`C > 0`) under
reflexivity of `Y`, compact embedding `ι : Y →L[ℝ] X`, `TransformationAssumption`,
`TransformedModesInL2`, and `LocallyOpNormBounded`. -/
theorem exists_minimizer_admissibleSet {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY_ref : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {r : ℕ} {T : ℝ} (hT : 0 < T)
    (ι : Y →L[ℝ] X) (hι : IsCompactOperator ι)
    (z : DataSpace Y T)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hA : TransformationAssumption ι T_op)
    (hL2 : TransformedModesInL2 hT ι T_op)
    (hBdd : LocallyOpNormBounded T_op)
    {C : ℝ} (hC : 0 < C) :
    ∃ w_star ∈ admissibleSet Y r T C,
      IsMinOn (costFunctional hT ι T_op hL2 (embedData ι T z))
        (admissibleSet Y r T C) w_star := by
  obtain ⟨w_star, hw_mem, hw_min, -⟩ :=
    TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
      (combinedSpace_surjective_inclusionInDoubleDual hY_ref r T)
      ⟨0, zero_mem_admissibleSet hC.le⟩
      ((isClosed_admissibleSet Y r T C).isWeakSeqClosed_of_convex
        (convex_admissibleSet Y r T C))
      ((isWeakSeqLowerSemicontinuous_costFunctional hT ι hι T_op hA hL2 hBdd
        (embedData ι T z)).isWeakSeqLowerSemicontinuousOn (admissibleSet Y r T C))
      (Or.inl (isBounded_admissibleSet Y r T C))
  refine ⟨w_star, hw_mem, isMinOn_iff.mpr fun w hw ↦ ?_⟩
  exact EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hw_min w hw)

private lemma convexOn_norm_clm {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) :
    ConvexOn ℝ Set.univ (fun x : E ↦ ‖L x‖) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc ‖L (a • x + b • y)‖
      = ‖a • L x + b • L y‖ := by simp [map_add, map_smul]
    _ ≤ ‖a • L x‖ + ‖b • L y‖ := norm_add_le _ _
    _ = a * ‖L x‖ + b * ‖L y‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

private lemma convexOn_max_univ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f g : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g) :
    ConvexOn ℝ Set.univ (fun x ↦ max (f x) (g x)) :=
  ⟨convex_univ, fun x _ y _ _a _b ha hb hab ↦ max_le
    ((hf.2 (mem_univ x) (mem_univ y) ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)))
    ((hg.2 (mem_univ x) (mem_univ y) ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)))⟩

private lemma convexOn_sub_const_univ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x ↦ f x - c) :=
  ⟨convex_univ, fun x _ y _ _a _b ha hb hab ↦ by
    have h := hf.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    linear_combination h + c * hab⟩

/-- For every `C : ℝ` (generalizing `C > 0`), the canonical penalty functional `Λ_C` satisfies
`PenaltyFunctionalAssumption`. -/
theorem canonicalPenalty_satisfies_assumption (Y : Type v)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (r : ℕ) (T C : ℝ) :
    PenaltyFunctionalAssumption Y r T C (canonicalPenalty Y r T C) := by
  let term : Fin r → CombinedSpace Y r T → ℝ := fun i w ↦
    max 0 (max (‖coeffComp w.1 i‖) (max (‖w.2.1 i‖) (‖w.2.2 i‖)) - C)
  have hpen : canonicalPenalty Y r T C = fun w ↦ ∑ i : Fin r, term i w :=
    funext (canonicalPenalty_def Y r T C)
  have hcont : Continuous (canonicalPenalty Y r T C) := by
    rw [hpen]
    refine continuous_sum_finset (Finset.univ : Finset (Fin r)) _ fun i _ ↦ ?_
    have h1 : Continuous (fun w : CombinedSpace Y r T ↦ ‖coeffComp w.1 i‖) := by
      have h1' : Continuous (fun w : CombinedSpace Y r T ↦ ‖coeffCompL r T i w.1‖) :=
        ((coeffCompL r T i).continuous.comp continuous_fst).norm
      simpa only [coeffCompL_apply] using h1'
    have h2 : Continuous (fun w : CombinedSpace Y r T ↦ ‖w.2.1 i‖) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin r ↦ PathScalarSpace T) i).comp
        (continuous_fst.comp continuous_snd)).norm
    have h3 : Continuous (fun w : CombinedSpace Y r T ↦ ‖w.2.2 i‖) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin r ↦ Y) i).comp
        (continuous_snd.comp continuous_snd)).norm
    exact continuous_const.max ((h1.max (h2.max h3)).sub continuous_const)
  have hconv : ConvexOn ℝ Set.univ (canonicalPenalty Y r T C) := by
    rw [hpen]
    have hterm_conv : ∀ i : Fin r, ConvexOn ℝ Set.univ (term i) := fun i ↦ by
      let L1 : CombinedSpace Y r T →L[ℝ] CoeffScalarSpace T :=
        (coeffCompL r T i).comp (ContinuousLinearMap.fst ℝ _ _)
      let L2 : CombinedSpace Y r T →L[ℝ] PathScalarSpace T :=
        (PiLp.proj 2 (fun _ : Fin r ↦ PathScalarSpace T) i).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
      let L3 : CombinedSpace Y r T →L[ℝ] Y :=
        (PiLp.proj 2 (fun _ : Fin r ↦ Y) i).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
      have hc1 : ConvexOn ℝ Set.univ (fun w : CombinedSpace Y r T ↦ ‖coeffComp w.1 i‖) := by
        have heq1 : (fun w : CombinedSpace Y r T ↦ ‖coeffComp w.1 i‖) = fun w ↦ ‖L1 w‖ :=
          funext fun w ↦ by simp [L1]
        rw [heq1]
        exact convexOn_norm_clm L1
      have hc2 : ConvexOn ℝ Set.univ (fun w : CombinedSpace Y r T ↦ ‖w.2.1 i‖) := by
        have heq2 : (fun w : CombinedSpace Y r T ↦ ‖w.2.1 i‖) = fun w ↦ ‖L2 w‖ := rfl
        rw [heq2]
        exact convexOn_norm_clm L2
      have hc3 : ConvexOn ℝ Set.univ (fun w : CombinedSpace Y r T ↦ ‖w.2.2 i‖) := by
        have heq3 : (fun w : CombinedSpace Y r T ↦ ‖w.2.2 i‖) = fun w ↦ ‖L3 w‖ := rfl
        rw [heq3]
        exact convexOn_norm_clm L3
      have hmax := convexOn_sub_const_univ (convexOn_max_univ hc1 (convexOn_max_univ hc2 hc3)) C
      exact convexOn_max_univ (convexOn_const 0 convex_univ) hmax
    have hsum : ∀ s : Finset (Fin r),
        ConvexOn ℝ Set.univ (fun w ↦ ∑ i ∈ s, term i w) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simpa using convexOn_const (0 : ℝ) convex_univ
      | @insert i s hi ih =>
        have heq : (fun w ↦ ∑ j ∈ insert i s, term j w) =
            (fun w ↦ term i w + ∑ j ∈ s, term j w) := by
          ext w
          exact Finset.sum_insert hi
        rw [heq]
        exact (hterm_conv i).add ih
    exact hsum Finset.univ
  have hweak : TauCeti.IsWeakSeqLowerSemicontinuous
      (fun w : CombinedSpace Y r T ↦ (canonicalPenalty Y r T C w : EReal)) :=
    TauCeti.isWeakSeqLowerSemicontinuousOn_univ.mp
      (hconv.isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
        (hcont.lowerSemicontinuous.lowerSemicontinuousOn Set.univ))
  have hnonneg : ∀ w : CombinedSpace Y r T, 0 ≤ canonicalPenalty Y r T C w := fun w ↦ by
    rw [canonicalPenalty_def]
    exact Finset.sum_nonneg fun i _ ↦ le_max_left _ _
  have heq_zero : ∀ w : CombinedSpace Y r T,
      canonicalPenalty Y r T C w = 0 ↔ w ∈ admissibleSet Y r T C := fun w ↦ by
    rw [canonicalPenalty_def, mem_admissibleSet_iff]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ le_max_left _ _)]
    simp only [Finset.mem_univ, forall_true_left, max_eq_left_iff, sub_nonpos, max_le_iff]
    constructor
    · intro h i
      exact ⟨(h i).2.2, (h i).1, (h i).2.1⟩
    · intro h i
      exact ⟨(h i).2.1, (h i).2.2, (h i).1⟩
  have hcoerc : ∀ u : ℕ → CombinedSpace Y r T,
      Tendsto (fun k ↦ ‖u k‖) atTop atTop →
        Tendsto (fun k ↦ canonicalPenalty Y r T C (u k)) atTop atTop := by
    intro u hu
    have hbound : ∀ w : CombinedSpace Y r T,
        ‖w‖ - (r : ℝ) * C ≤ canonicalPenalty Y r T C w := fun w ↦ by
      let m : Fin r → ℝ := fun i ↦
        max (‖coeffComp w.1 i‖) (max (‖w.2.1 i‖) (‖w.2.2 i‖))
      have hm_nonneg : ∀ i : Fin r, 0 ≤ m i :=
        fun i ↦ (norm_nonneg _).trans (le_max_left _ _)
      have hsq_le : ∀ (f : Fin r → ℝ), (∀ i, 0 ≤ f i) →
          ∑ i : Fin r, f i ^ 2 ≤ (∑ i : Fin r, f i) ^ 2 := by
        intro f hf
        have hsum_nonneg : ∀ (s : Finset (Fin r)),
            ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
          classical
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert i s hi ih =>
            rw [Finset.sum_insert hi, Finset.sum_insert hi, add_sq]
            have hcross : 0 ≤ 2 * f i * ∑ j ∈ s, f j :=
              mul_nonneg (mul_nonneg zero_le_two (hf i))
                (Finset.sum_nonneg fun j _ ↦ hf j)
            linarith
        exact hsum_nonneg Finset.univ
      have hsum_m_nonneg : 0 ≤ ∑ i : Fin r, m i :=
        Finset.sum_nonneg fun i _ ↦ hm_nonneg i
      have hw1 : ‖w.1‖ ≤ ∑ i : Fin r, m i := by
        have hsq : ‖w.1‖ ^ 2 ≤ (∑ i : Fin r, m i) ^ 2 := by
          rw [norm_sq_coeffSpace]
          calc ∑ i : Fin r, ‖coeffComp w.1 i‖ ^ 2
              ≤ ∑ i : Fin r, m i ^ 2 := Finset.sum_le_sum fun i _ ↦
                pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
            _ ≤ (∑ i : Fin r, m i) ^ 2 := hsq_le m hm_nonneg
        exact le_of_sq_le_sq hsq hsum_m_nonneg
      have hw2 : ‖w.2.1‖ ≤ ∑ i : Fin r, m i := by
        have hsq : ‖w.2.1‖ ^ 2 ≤ (∑ i : Fin r, m i) ^ 2 := by
          rw [norm_sq_pathSpace]
          calc ∑ i : Fin r, ‖w.2.1 i‖ ^ 2
              ≤ ∑ i : Fin r, m i ^ 2 := Finset.sum_le_sum fun i _ ↦
                pow_le_pow_left₀ (norm_nonneg _)
                  ((le_max_left _ _).trans (le_max_right _ _)) 2
            _ ≤ (∑ i : Fin r, m i) ^ 2 := hsq_le m hm_nonneg
        exact le_of_sq_le_sq hsq hsum_m_nonneg
      have hw3 : ‖w.2.2‖ ≤ ∑ i : Fin r, m i := by
        have hsq : ‖w.2.2‖ ^ 2 ≤ (∑ i : Fin r, m i) ^ 2 := by
          rw [norm_sq_modeSpace]
          calc ∑ i : Fin r, ‖w.2.2 i‖ ^ 2
              ≤ ∑ i : Fin r, m i ^ 2 := Finset.sum_le_sum fun i _ ↦
                pow_le_pow_left₀ (norm_nonneg _)
                  ((le_max_right _ _).trans (le_max_right _ _)) 2
            _ ≤ (∑ i : Fin r, m i) ^ 2 := hsq_le m hm_nonneg
        exact le_of_sq_le_sq hsq hsum_m_nonneg
      have hw_le : ‖w‖ ≤ ∑ i : Fin r, m i := max_le hw1 (max_le hw2 hw3)
      have hpen_ge : ∑ i : Fin r, (m i - C) ≤ canonicalPenalty Y r T C w := by
        rw [canonicalPenalty_def]
        exact Finset.sum_le_sum fun i _ ↦ le_max_right 0 (m i - C)
      have hsum_sub : ∑ i : Fin r, (m i - C) = (∑ i : Fin r, m i) - (r : ℝ) * C := by
        simp [Finset.sum_sub_distrib]
      linarith
    have hshift : Tendsto (fun k ↦ ‖u k‖ - (r : ℝ) * C) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ by
        obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hu (b + (r : ℝ) * C)
        exact ⟨N, fun k hk ↦ by linarith [hN k hk]⟩
    exact tendsto_atTop_mono (fun k ↦ hbound (u k)) hshift
  exact ⟨hcont, hweak, hnonneg, heq_zero, hcoerc⟩

/-- Existence of a global minimizer over `𝒵` for the penalized cost functional with any `C : ℝ`
(generalizing `C > 0`), any penalty functional `Λ` satisfying `PenaltyFunctionalAssumption`, and
any `λ > 0`, under `LocallyOpNormBounded`. -/
theorem exists_minimizer_penalizedCost {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY_ref : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {r : ℕ} {T : ℝ} (hT : 0 < T)
    (ι : Y →L[ℝ] X) (hι : IsCompactOperator ι)
    (z : DataSpace Y T)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hA : TransformationAssumption ι T_op)
    (hL2 : TransformedModesInL2 hT ι T_op)
    (hBdd : LocallyOpNormBounded T_op)
    {C : ℝ}
    (Λ : CombinedSpace Y r T → ℝ)
    (hΛ : PenaltyFunctionalAssumption Y r T C Λ)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ w_star : CombinedSpace Y r T,
      IsMinOn (fun w ↦ penalizedCost hT ι T_op hL2 (embedData ι T z) Λ w lam)
        Set.univ w_star := by
  have hpen_weak : TauCeti.IsWeakSeqLowerSemicontinuous
      (fun w : CombinedSpace Y r T ↦
        (penalizedCost hT ι T_op hL2 (embedData ι T z) Λ w lam : EReal)) := by
    have heq : (fun w : CombinedSpace Y r T ↦
        (penalizedCost hT ι T_op hL2 (embedData ι T z) Λ w lam : EReal)) =
        fun w ↦ (costFunctional hT ι T_op hL2 (embedData ι T z) w : EReal) +
          (lam : EReal) * (Λ w : EReal) := by
      ext w
      rw [penalizedCost_def, EReal.coe_add, EReal.coe_mul]
    rw [heq]
    exact (isWeakSeqLowerSemicontinuous_costFunctional hT ι hι T_op hA hL2 hBdd
      (embedData ι T z)).add (hΛ.isWeakSeqLsc.const_mul hlam.le)
  have hpen_coerc : TauCeti.IsNormCoercive
      (fun w : CombinedSpace Y r T ↦
        (penalizedCost hT ι T_op hL2 (embedData ι T z) Λ w lam : EReal)) := by
    rw [TauCeti.isNormCoercive_iff]
    intro t
    by_contra hnot
    rw [isBounded_iff_forall_norm_le] at hnot
    push Not at hnot
    choose u hu_mem hu_norm using hnot
    let v : ℕ → CombinedSpace Y r T := fun k ↦ u (k : ℝ)
    have hv_top : Tendsto (fun n : ℕ ↦ ‖v n‖) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt b
        exact ⟨N, fun n hn ↦ hN.le.trans ((Nat.cast_le.mpr hn).trans (hu_norm n).le)⟩
    have hΛ_top := hΛ.coercive v hv_top
    obtain ⟨n, hn⟩ := eventually_atTop.mp (hΛ_top.eventually_ge_atTop (t / lam + 1))
    have hle : penalizedCost hT ι T_op hL2 (embedData ι T z) Λ (v n) lam ≤ t :=
      EReal.coe_le_coe_iff.mp (hu_mem n)
    rw [penalizedCost_def] at hle
    have hJ0 := costFunctional_nonneg hT ι T_op hL2 (embedData ι T z) (v n)
    have hΛ_le : Λ (v n) ≤ t / lam := (le_div_iff₀ hlam).mpr (by
      rw [mul_comm]
      linarith)
    linarith [hn n le_rfl]
  obtain ⟨w_star, -, hw_min, -⟩ :=
    TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
      (combinedSpace_surjective_inclusionInDoubleDual hY_ref r T)
      Set.univ_nonempty
      TauCeti.isWeakSeqClosed_univ
      (hpen_weak.isWeakSeqLowerSemicontinuousOn Set.univ)
      (Or.inr (hpen_coerc.isNormCoerciveOn Set.univ))
  refine ⟨w_star, isMinOn_iff.mpr fun w hw ↦ ?_⟩
  exact EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hw_min w hw)

/-- Every strong limit point of minimizers of the penalized problems along a non-decreasing
positive sequence `λ_k → ∞` belongs to `𝒜_C` and solves the constrained minimization problem on
`𝒜_C`. -/
theorem limit_point_of_penalized_minimizers_is_minimizer {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T)
    (ι : Y →L[ℝ] X)
    (z : DataSpace Y T)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hA : TransformationAssumption ι T_op)
    (hL2 : TransformedModesInL2 hT ι T_op)
    {C : ℝ} (hC : 0 ≤ C)
    (Λ : CombinedSpace Y r T → ℝ)
    (hΛ : PenaltyFunctionalAssumption Y r T C Λ)
    (lam : ℕ → ℝ) (hlam_mono : Monotone lam) (hlam_pos : ∀ k : ℕ, 0 < lam k)
    (hlam_top : Tendsto lam atTop atTop)
    (w : ℕ → CombinedSpace Y r T)
    (hw_min : ∀ k : ℕ,
      IsMinOn (fun u ↦ penalizedCost hT ι T_op hL2 (embedData ι T z) Λ u (lam k))
        Set.univ (w k))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {w_dag : CombinedSpace Y r T}
    (hw_lim : Tendsto (w ∘ φ) atTop (𝓝 w_dag)) :
    w_dag ∈ admissibleSet Y r T C ∧
      IsMinOn (costFunctional hT ι T_op hL2 (embedData ι T z))
        (admissibleSet Y r T C) w_dag := by
  let zX := embedData ι T z
  let J := costFunctional hT ι T_op hL2 zX
  let J_pen : ℕ → ℝ := fun k ↦ penalizedCost hT ι T_op hL2 zX Λ (w k) (lam k)
  have hJ_pen_mono : Monotone J_pen := monotone_nat_of_le_succ fun k ↦ by
    have h1 : penalizedCost hT ι T_op hL2 zX Λ (w k) (lam k) ≤
        penalizedCost hT ι T_op hL2 zX Λ (w (k + 1)) (lam k) :=
      isMinOn_iff.mp (hw_min k) (w (k + 1)) (mem_univ _)
    have h2 : penalizedCost hT ι T_op hL2 zX Λ (w (k + 1)) (lam k) ≤
        penalizedCost hT ι T_op hL2 zX Λ (w (k + 1)) (lam (k + 1)) := by
      rw [penalizedCost_def, penalizedCost_def]
      gcongr
      · exact hΛ.nonneg (w (k + 1))
      · exact hlam_mono (Nat.le_succ k)
    exact h1.trans h2
  have hJ_pen_le : ∀ v ∈ admissibleSet Y r T C, ∀ k : ℕ, J_pen k ≤ J v := fun v hv k ↦ by
    have hΛ_v : Λ v = 0 := (hΛ.eq_zero_iff v).mpr hv
    have hle := isMinOn_iff.mp (hw_min k) v (mem_univ _)
    simpa [J_pen, penalizedCost_def, hΛ_v, J] using hle
  have hJ_le_pen : ∀ k : ℕ, J (w k) ≤ J_pen k := fun k ↦ by
    have h0 : 0 ≤ lam k * Λ (w k) := mul_nonneg (hlam_pos k).le (hΛ.nonneg (w k))
    change costFunctional hT ι T_op hL2 zX (w k) ≤
      penalizedCost hT ι T_op hL2 zX Λ (w k) (lam k)
    rw [penalizedCost_def]
    linarith
  have hbdd : BddAbove (range J_pen) :=
    ⟨J 0, by rintro _ ⟨k, rfl⟩; exact hJ_pen_le 0 (zero_mem_admissibleSet hC) k⟩
  let J_tilde_star : ℝ := ⨆ k : ℕ, J_pen k
  have hJ_tilde_lim : Tendsto J_pen atTop (𝓝 J_tilde_star) :=
    tendsto_atTop_ciSup hJ_pen_mono hbdd
  have hJ_cont : Continuous J := continuous_costFunctional hT ι T_op hA hL2 zX
  have hJ_dag_lim : Tendsto (fun n ↦ J (w (φ n))) atTop (𝓝 (J w_dag)) :=
    (hJ_cont.tendsto w_dag).comp hw_lim
  have hpen_term_lim : Tendsto (fun n ↦ lam (φ n) * Λ (w (φ n))) atTop
      (𝓝 (J_tilde_star - J w_dag)) := by
    have hdiff := (hJ_tilde_lim.comp hφ.tendsto_atTop).sub hJ_dag_lim
    refine hdiff.congr fun n ↦ ?_
    simp only [Function.comp_apply, J_pen, penalizedCost_def, J]
    ring
  have hlam_inv_lim : Tendsto (fun n ↦ (lam (φ n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hlam_top.comp hφ.tendsto_atTop)
  have hΛ_zero_lim : Tendsto (fun n ↦ Λ (w (φ n))) atTop (𝓝 0) := by
    have hprod := hlam_inv_lim.mul hpen_term_lim
    rw [zero_mul] at hprod
    refine hprod.congr fun n ↦ ?_
    have hne : lam (φ n) ≠ 0 := (hlam_pos (φ n)).ne'
    field_simp [hne]
  have hΛ_dag_lim : Tendsto (fun n ↦ Λ (w (φ n))) atTop (𝓝 (Λ w_dag)) :=
    (hΛ.continuous.tendsto w_dag).comp hw_lim
  have hΛ_dag : Λ w_dag = 0 := tendsto_nhds_unique hΛ_dag_lim hΛ_zero_lim
  have hw_dag_mem : w_dag ∈ admissibleSet Y r T C := (hΛ.eq_zero_iff w_dag).mp hΛ_dag
  have hle_tilde : J w_dag ≤ J_tilde_star :=
    le_of_tendsto_of_tendsto hJ_dag_lim (hJ_tilde_lim.comp hφ.tendsto_atTop)
      (Eventually.of_forall fun n ↦ hJ_le_pen (φ n))
  refine ⟨hw_dag_mem, isMinOn_iff.mpr fun v hv ↦ ?_⟩
  exact hle_tilde.trans (ciSup_le (hJ_pen_le v hv))

/-- Every topological cluster point (`MapClusterPt`) of minimizers of the penalized problems along
a non-decreasing positive sequence `λ_k → ∞` belongs to `𝒜_C` and solves the constrained
minimization problem on `𝒜_C`. -/
theorem mapClusterPt_of_penalized_minimizers_is_minimizer {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {r : ℕ} {T : ℝ} (hT : 0 < T)
    (ι : Y →L[ℝ] X)
    (z : DataSpace Y T)
    (T_op : Fin r → ℝ → (X →L[ℝ] X))
    (hA : TransformationAssumption ι T_op)
    (hL2 : TransformedModesInL2 hT ι T_op)
    {C : ℝ} (hC : 0 ≤ C)
    (Λ : CombinedSpace Y r T → ℝ)
    (hΛ : PenaltyFunctionalAssumption Y r T C Λ)
    (lam : ℕ → ℝ) (hlam_mono : Monotone lam) (hlam_pos : ∀ k : ℕ, 0 < lam k)
    (hlam_top : Tendsto lam atTop atTop)
    (w : ℕ → CombinedSpace Y r T)
    (hw_min : ∀ k : ℕ,
      IsMinOn (fun u ↦ penalizedCost hT ι T_op hL2 (embedData ι T z) Λ u (lam k))
        Set.univ (w k))
    {w_dag : CombinedSpace Y r T}
    (hw_cluster : MapClusterPt w_dag atTop w) :
    w_dag ∈ admissibleSet Y r T C ∧
      IsMinOn (costFunctional hT ι T_op hL2 (embedData ι T z))
        (admissibleSet Y r T C) w_dag := by
  obtain ⟨φ, hφ, hw_lim⟩ := subseq_tendsto_of_neBot hw_cluster
  exact limit_point_of_penalized_minimizers_is_minimizer hT ι z T_op hA hL2 hC Λ hΛ lam
    hlam_mono hlam_pos hlam_top w hw_min hφ hw_lim

end ExistenceAndPenalty

end Papers.arxiv_2107_03481
