module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Jiang, Xianlin Zeng, Jian Sun, Jie
   Chen, Lihua Xie, "Distributed stochastic proximal algorithm with random reshuffling for
   non-smooth finite-sum optimization", arXiv:2111.03820, https://arxiv.org/abs/2111.03820.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import Papers.arxiv_2111_03820.AppendixLemmas
public import Papers.arxiv_2111_03820.Defs
public import Papers.arxiv_2111_03820.NetworkConsensus

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples for Source Discrepancies in DPG-RR (`arXiv:2111.03820v2`)

Provides self-contained, machine-checked multi-agent (`m = 2`) counterexamples on canonical
carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) backing
`README.md#formalization-notes` for Xia Jiang, Xianlin Zeng, Jian Sun, Jie Chen, and Lihua Xie,
*Distributed stochastic proximal algorithm with random reshuffling for non-smooth finite-sum
optimization* (`arXiv:2111.03820v2`).

## Main declarations

* `Papers.arxiv_2111_03820.trivialTwoAgentNetwork`,
  `Papers.arxiv_2111_03820.assumption2_trivialTwoAgentNetwork`:
  `2`-agent uniform-averaging doubly stochastic network (`B = 1`, `η = 1 / 4`) satisfying
  `Assumption2` in the genuine `2 ≤ m` multi-agent regime.
* `Papers.arxiv_2111_03820.nonConvexCosProblem`,
  `Papers.arxiv_2111_03820.assumption1_nonConvexCosProblem`,
  `Papers.arxiv_2111_03820.exists_assumption1_not_in_V_lem`,
  `Papers.arxiv_2111_03820.exists_assumption1_not_in_V_lem_dpgRRMeasure`:
  `2`-agent, `2`-sample counterexample showing that under literal `Assumption1` and `Assumption2`
  without componentwise convexity, the literal right-hand side of `Lemma \ref{in_V_lem}` at `t = 0`
  (with genuine multi-agent `seqBe` and `seqBeps` terms) can be strictly negative while
  `\mathbb{E}[\mathcal{V}_0] ≥ 0`.
* `Papers.arxiv_2111_03820.linearAbsProblem`,
  `Papers.arxiv_2111_03820.assumption1_linearAbsProblem`,
  `Papers.arxiv_2111_03820.linearAbsProblem_not_sumnablaf_Gf`,
  `Papers.arxiv_2111_03820.exists_convex_not_sumnablaf_Gf`:
  `2`-agent, `2`-sample convex counterexample showing `(3n/4) G_f^2 + (n^2/4) σ_*^2 = 363/200 < 5`
  against the uniform-permutation tail-sum second moment `5`.
* `Papers.arxiv_2111_03820.one_lt_two_mul_netGamma_mul_polyGeoSum_one`,
  `Papers.arxiv_2111_03820.qbound_proof_inequality_impossible`,
  `Papers.arxiv_2111_03820.qbound_proof_denom_pos_and_unsolvable`:
  proof that `1 < 2 m Γ S_1^Ξ` for every `2 ≤ m` and `Assumption2 N`, refuting the sign-flipped
  constant-term comparison in the source proof of `Lemma \ref{qbound_lemma}`.

## Source correspondence

Read against `TNNLS-2021-P-19414.R1.tex` (`arXiv:2111.03820v2`):

* `Lemma \ref{in_V_lem}` & `\eqref{fnablf}` (L740, L762–772, L1360):
  `nonConvexCosProblem`, `exists_assumption1_not_in_V_lem`,
  `exists_assumption1_not_in_V_lem_dpgRRMeasure`.
* Appendix D `\eqref{sumnablaf}` (L1375–1381): `linearAbsProblem`,
  `linearAbsProblem_not_sumnablaf_Gf`, `exists_convex_not_sumnablaf_Gf`.
* Appendix C `Lemma \ref{qbound_lemma}` proof step (L1291–1302):
  `qbound_proof_inequality_impossible`, `qbound_proof_denom_pos_and_unsolvable`.

## Formalization Notes

Documents Items 1 and 2 of `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2111_03820

open Filter MeasureTheory PaperLib Set Topology
open scoped BigOperators Matrix RealInnerProductSpace Gradient

/-! ### 1-D Euclidean helper lemmas, `Fin 2` permutation averaging, and 2-agent network -/

section Helpers

private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private def e1 (c : ℝ) : E1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ c)

@[simp] private lemma e1_apply (c : ℝ) (i : Fin 1) : e1 c i = c := rfl
@[simp] private lemma e1_zero : e1 0 = 0 := by ext i; rfl
private lemma e1_add (a b : ℝ) : e1 a + e1 b = e1 (a + b) := by ext i; rfl
private lemma e1_sub (a b : ℝ) : e1 a - e1 b = e1 (a - b) := by ext i; rfl
private lemma e1_smul (r c : ℝ) : r • e1 c = e1 (r * c) := by ext i; simp [e1]

private lemma inner_e1_right (x : E1) (c : ℝ) : ⟪e1 c, x⟫ = c * x 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm]

private lemma norm_eq_abs_apply_zero (x : E1) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]; simp [sq]
  rw [← Real.sqrt_sq (norm_nonneg x), hsq, Real.sqrt_sq_eq_abs]

private lemma norm_sq_eq_sq_apply_zero (x : E1) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [norm_eq_abs_apply_zero, sq_abs]

private lemma norm_e1 (c : ℝ) : ‖e1 c‖ = |c| := by rw [norm_eq_abs_apply_zero, e1_apply]

private lemma hasDerivAt_neg_cos (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -Real.cos s) (Real.sin t) t := by
  have h := (Real.hasDerivAt_cos t).neg; rwa [neg_neg] at h

private lemma hasFDerivAt_comp_eval_zero {g : ℝ → ℝ} {g' : ℝ} (x : E1)
    (hg : HasDerivAt g g' (x 0)) :
    HasFDerivAt (fun y : E1 ↦ g (y 0)) (innerSL ℝ (e1 g')) x := by
  have hproj : HasFDerivAt (fun y : E1 ↦ y 0) (innerSL ℝ (e1 1)) x :=
    ((innerSL ℝ (e1 1)).hasFDerivAt (x := x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [innerSL_apply_apply, inner_e1_right])
  refine (hg.hasFDerivAt.comp x hproj).congr_fderiv ?_
  ext v; simp [innerSL_apply_apply, inner_e1_right, mul_comm]

private lemma gradient_comp_eval_zero {g : ℝ → ℝ} {g' : ℝ} (x : E1)
    (hg : HasDerivAt g g' (x 0)) :
    gradient (fun y : E1 ↦ g (y 0)) x = e1 g' := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  refine (hasFDerivAt_comp_eval_zero x hg).congr_fderiv ?_
  ext v; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

private lemma sum_perm_fin_two {M : Type*} [AddCommMonoid M] (g : Equiv.Perm (Fin 2) → M) :
    ∑ σ : Equiv.Perm (Fin 2), g σ = g 1 + g (Equiv.swap 0 1) := by
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h; have h0 := Equiv.congr_fun h 0; revert h0; decide
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    fin_cases σ <;> decide
  rw [huniv, Finset.sum_pair hne]

private lemma integral_dpgRRMeasure_eval_zero {n : ℕ} (g : Equiv.Perm (Fin n) → ℝ) :
    ∫ ω, g (ω 0) ∂dpgRRMeasure n =
      ((Nat.factorial n : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin n), g σ := by
  have hmeas_g : Measurable g := Measurable.of_discrete
  have hmap : (dpgRRMeasure n).map (fun ω : ℕ → Equiv.Perm (Fin n) ↦ ω 0) =
      (ProbabilityTheory.uniformPermPMF n).toMeasure := by
    rw [dpgRRMeasure_def]; exact Measure.infinitePi_map_eval _ (0 : ℕ)
  rw [← MeasureTheory.integral_map (measurable_pi_apply 0).aemeasurable
    hmeas_g.aestronglyMeasurable, hmap, integral_uniformPermPMF_real]

/-- Concrete 2-agent uniform-averaging network `A(t) = [[1/2, 1/2], [1/2, 1/2]]`, `B = 1`,
`η = 1 / 4`, witnessing non-vacuity in the genuine multi-agent regime `2 ≤ m`. -/
noncomputable def trivialTwoAgentNetwork : TimeVaryingNetwork 2 :=
  { adj := fun _ ↦ Matrix.of fun _ _ ↦ 1 / 2, B := 1, η := 1 / 4 }

/-- Definitional formula for `trivialTwoAgentNetwork`. -/
theorem trivialTwoAgentNetwork_def :
    trivialTwoAgentNetwork =
      { adj := fun _ ↦ Matrix.of fun _ _ ↦ 1 / 2, B := 1, η := 1 / 4 } := by rfl

/-- `trivialTwoAgentNetwork` satisfies `Assumption2`. -/
theorem assumption2_trivialTwoAgentNetwork : Assumption2 trivialTwoAgentNetwork where
  doublyStochastic _ := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun _ _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
      norm_num [trivialTwoAgentNetwork_def, Fin.sum_univ_two]
  η_pos := by norm_num [trivialTwoAgentNetwork_def]
  η_lt_one := by norm_num [trivialTwoAgentNetwork_def]
  diag_ge _ _ := by norm_num [trivialTwoAgentNetwork_def]
  pos_ge _ _ _ _ := by norm_num [trivialTwoAgentNetwork_def]
  B_pos := by simp [trivialTwoAgentNetwork_def]
  uniformlyConnected _ := Digraph.isStronglyConnected_iff_forall_reflTransGen.mpr fun u v ↦ by
    refine Relation.ReflTransGen.single ?_
    simp only [Digraph.ofArcSet_adj, Set.mem_ofPred_eq, trivialTwoAgentNetwork_def,
      Finset.mem_range]
    exact ⟨0, Nat.zero_lt_one, by norm_num⟩

end Helpers

/-! ### 1. Refutation of literal `Lemma \ref{in_V_lem}` under `Assumption \ref{f_assump}` -/

section NonConvexComponentsCounterexample

/-- Two-agent, two-sample, 1-D finite-sum problem with canceling non-convex smooth components
`f_{j,0}(x) = cos(x_0)` and `f_{j,1}(x) = -cos(x_0)`, `φ = 0`, and minimizer `x_* = (R)`. -/
noncomputable def nonConvexCosProblem (R : ℝ) : FiniteSumProblem 2 2 1 where
  fLoc _ i x := if i.val = 0 then Real.cos (x 0) else -Real.cos (x 0)
  φ _ := 0
  L := 1
  Gφ := 1
  Gf := 2
  FStar := 0
  xStar := WithLp.toLp 2 (fun _ : Fin 1 ↦ R)

/-- Definitional formula for `nonConvexCosProblem`. -/
theorem nonConvexCosProblem_def (R : ℝ) :
    nonConvexCosProblem R =
      { fLoc := fun _ i x ↦ if i.val = 0 then Real.cos (x 0) else -Real.cos (x 0)
        φ := fun _ ↦ 0, L := 1, Gφ := 1, Gf := 2, FStar := 0
        xStar := WithLp.toLp 2 (fun _ : Fin 1 ↦ R) } := by rfl

private lemma nonConvexCosProblem_sampleAvgFun (R : ℝ) (i : Fin 2) (x : E1) :
    (nonConvexCosProblem R).sampleAvgFun i x =
      if i.val = 0 then Real.cos (x 0) else -Real.cos (x 0) := by
  rw [FiniteSumProblem.sampleAvgFun_def, Fin.sum_univ_two]
  simp only [nonConvexCosProblem_def]
  ring

private lemma nonConvexCosProblem_globalSmooth (R : ℝ) (x : E1) :
    (nonConvexCosProblem R).globalSmooth x = 0 := by
  simp [FiniteSumProblem.globalSmooth_def, nonConvexCosProblem_def, Fin.sum_univ_two]

private lemma nonConvexCosProblem_objective (R : ℝ) (x : E1) :
    (nonConvexCosProblem R).objective x = 0 := by
  rw [FiniteSumProblem.objective_def, nonConvexCosProblem_globalSmooth]
  simp [nonConvexCosProblem_def]

private lemma gradient_nonConvexCosProblem_fLoc (R : ℝ) (j : Fin 2) (i : Fin 2) (x : E1) :
    gradient ((nonConvexCosProblem R).fLoc j i) x =
      e1 (if i.val = 0 then -Real.sin (x 0) else Real.sin (x 0)) := by
  fin_cases i
  · exact gradient_comp_eval_zero x (Real.hasDerivAt_cos (x 0))
  · exact gradient_comp_eval_zero x (hasDerivAt_neg_cos (x 0))

/-- For every `R : ℝ`, `nonConvexCosProblem R` satisfies literal `Assumption1`. -/
theorem assumption1_nonConvexCosProblem (R : ℝ) : Assumption1 (nonConvexCosProblem R) where
  hm := Nat.zero_lt_two
  hn := Nat.zero_lt_two
  f_convex := by
    rw [funext (nonConvexCosProblem_globalSmooth R)]; exact convexOn_const 0 convex_univ
  φ_convex := convexOn_const 0 convex_univ
  L_pos := by norm_num [nonConvexCosProblem_def]
  smooth_loc j i := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num [nonConvexCosProblem_def], fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [gradient_nonConvexCosProblem_fLoc]
      fin_cases i
      · exact hasFDerivAt_comp_eval_zero x (Real.hasDerivAt_cos (x 0))
      · exact hasFDerivAt_comp_eval_zero x (hasDerivAt_neg_cos (x 0))
    · rw [gradient_nonConvexCosProblem_fLoc, gradient_nonConvexCosProblem_fLoc, e1_sub, norm_e1,
        show (nonConvexCosProblem R).L = 1 from rfl, one_mul, norm_eq_abs_apply_zero (x - y)]
      fin_cases i
      · simp only [↓reduceIte, PiLp.sub_apply]
        rw [show -Real.sin (x 0) - -Real.sin (y 0) = -(Real.sin (x 0) - Real.sin (y 0)) by ring,
          abs_neg]
        exact Real.abs_sin_sub_sin_le (x 0) (y 0)
      · exact Real.abs_sin_sub_sin_le (x 0) (y 0)
  subgrad_bound x z hz := by
    have hzz := mem_subdiff_real_iff.mp hz (x + z)
    simp only [nonConvexCosProblem_def, add_sub_cancel_left, sub_self,
      real_inner_self_eq_norm_sq] at hzz
    have hz0 : ‖z‖ = 0 := by nlinarith [norm_nonneg z]
    rw [hz0]; norm_num [nonConvexCosProblem_def]
  grad_bound j i x := by
    rw [gradient_nonConvexCosProblem_fLoc, norm_e1]
    have hle : |if i.val = 0 then -Real.sin (x 0) else Real.sin (x 0)| ≤ 1 := by
      fin_cases i <;> simp [Real.abs_sin_le_one]
    linarith [show (nonConvexCosProblem R).Gf = 2 from rfl]
  lower_bound x := by rw [nonConvexCosProblem_objective]; simp [nonConvexCosProblem_def]
  isMin_xStar x _ := by
    change (nonConvexCosProblem R).objective _ ≤ (nonConvexCosProblem R).objective x
    rw [nonConvexCosProblem_objective, nonConvexCosProblem_objective]

private lemma epochInnerMean_nonConvexCos_zero (R γ : ℝ) (c : ℝ)
    (ω : ℕ → Equiv.Perm (Fin 2)) :
    epochInnerMean (nonConvexCosProblem R) trivialTwoAgentNetwork γ
        (fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ c)) ω 0 0 =
      e1 c := by
  rw [epochInnerMean_def, agentMean_def, Fin.sum_univ_two]
  simp only [epochInner_def, outerIterates_zero, innerIterates_zero]
  ext k; fin_cases k; simp [e1]; ring

private lemma epochInnerMean_nonConvexCos_one (R γ : ℝ) (c : ℝ)
    (ω : ℕ → Equiv.Perm (Fin 2)) :
    epochInnerMean (nonConvexCosProblem R) trivialTwoAgentNetwork γ
        (fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ c)) ω 0 1 =
      e1 (c - γ * (if (ω 0 0).val = 0 then -Real.sin c else Real.sin c)) := by
  have hstep : ∀ j : Fin 2,
      epochInner (nonConvexCosProblem R) trivialTwoAgentNetwork γ
          (fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ c)) ω 0 1 j =
        e1 (c - γ * (if (ω 0 0).val = 0 then -Real.sin c else Real.sin c)) := fun j ↦ by
    rw [epochInner_def, outerIterates_zero,
      innerIterates_succ_of_lt _ _ _ _ (by decide : 0 < 2) j, innerIterates_zero,
      gradient_nonConvexCosProblem_fLoc]
    ext k; fin_cases k; simp [e1]
  rw [epochInnerMean_def, agentMean_def, Fin.sum_univ_two, hstep 0, hstep 1]
  ext k; fin_cases k; simp [e1]; ring

private lemma bregman_sampleAvgFun_nonConvexCos (R : ℝ) (i : Fin 2) (u : E1) :
    bregmanDivergence ((nonConvexCosProblem R).sampleAvgFun i)
        (nonConvexCosProblem R).xStar u =
      if i.val = 0 then Real.cos R - Real.cos (u 0) + Real.sin (u 0) * (R - u 0)
      else -Real.cos R + Real.cos (u 0) - Real.sin (u 0) * (R - u 0) := by
  rw [funext (nonConvexCosProblem_sampleAvgFun R i)]
  have hx : ((nonConvexCosProblem R).xStar - u) 0 = R - u 0 := rfl
  have hx0 : (nonConvexCosProblem R).xStar 0 = R := rfl
  fin_cases i
  · simp only [Fin.isValue, ↓reduceIte]
    rw [(hasFDerivAt_comp_eval_zero u (Real.hasDerivAt_cos (u 0))).bregmanDivergence_eq,
      innerSL_apply_apply, inner_e1_right, hx, hx0]; ring
  · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    rw [(hasFDerivAt_comp_eval_zero u (hasDerivAt_neg_cos (u 0))).bregmanDivergence_eq,
      innerSL_apply_apply, inner_e1_right, hx, hx0]; ring

private lemma perm_avg_bregman_nonConvexCos (R : ℝ) :
    let P := nonConvexCosProblem R
    let x₀ : Fin 2 → E1 := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.pi / 4)
    let aPlus : ℝ := Real.pi / 4 + (1 / 12 : ℝ) * Real.sin (Real.pi / 4)
    let aMinus : ℝ := Real.pi / 4 - (1 / 12 : ℝ) * Real.sin (Real.pi / 4)
    (∑ i : Fin 2, ((Nat.factorial 2 : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin 2),
      bregmanDivergence (P.sampleAvgFun (σ i)) P.xStar
        (epochInnerMean P trivialTwoAgentNetwork (1 / 12) x₀ (fun _ ↦ σ) 0 i.val)) =
      (1 / 2 : ℝ) * (Real.cos aPlus - Real.cos aMinus +
        Real.sin aPlus * aPlus - Real.sin aMinus * aMinus) -
        (1 / 2 : ℝ) * (Real.sin aPlus - Real.sin aMinus) * R := by
  dsimp only
  set x₀ : Fin 2 → E1 := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.pi / 4)
  set aPlus : ℝ := Real.pi / 4 + (1 / 12 : ℝ) * Real.sin (Real.pi / 4)
  set aMinus : ℝ := Real.pi / 4 - (1 / 12 : ℝ) * Real.sin (Real.pi / 4)
  rw [Fin.sum_univ_two, sum_perm_fin_two, sum_perm_fin_two]
  have h0_id : epochInnerMean (nonConvexCosProblem R) trivialTwoAgentNetwork (1 / 12) x₀
      (fun _ ↦ 1) 0 0 = e1 (Real.pi / 4) := epochInnerMean_nonConvexCos_zero R _ (Real.pi / 4) _
  have h0_sw : epochInnerMean (nonConvexCosProblem R) trivialTwoAgentNetwork (1 / 12) x₀
      (fun _ ↦ Equiv.swap 0 1) 0 0 = e1 (Real.pi / 4) :=
    epochInnerMean_nonConvexCos_zero R _ (Real.pi / 4) _
  have h1_id : epochInnerMean (nonConvexCosProblem R) trivialTwoAgentNetwork (1 / 12) x₀
      (fun _ ↦ 1) 0 1 = e1 aPlus := by
    rw [epochInnerMean_nonConvexCos_one]; simp [aPlus]
  have h1_sw : epochInnerMean (nonConvexCosProblem R) trivialTwoAgentNetwork (1 / 12) x₀
      (fun _ ↦ Equiv.swap 0 1) 0 1 = e1 aMinus := by
    rw [epochInnerMean_nonConvexCos_one]; simp [aMinus, sub_eq_add_neg]
  simp only [Fin.val_zero, Fin.val_one, h0_id, h0_sw, h1_id, h1_sw, Equiv.Perm.one_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right, bregman_sampleAvgFun_nonConvexCos,
    Fin.isValue, ↓reduceIte, one_ne_zero, e1_apply, Nat.factorial_two, Nat.cast_ofNat]
  ring

private lemma sigmaStarSq_nonConvexCos_le_one (R : ℝ) :
    (2 : ℝ)⁻¹ * ∑ i : Fin 2,
      ‖gradient ((nonConvexCosProblem R).sampleAvgFun i) (nonConvexCosProblem R).xStar -
        (2 : ℝ)⁻¹ • gradient (nonConvexCosProblem R).globalSmooth
          (nonConvexCosProblem R).xStar‖ ^ 2 ≤ 1 := by
  have hA := assumption1_nonConvexCosProblem R
  have hg_avg : ∀ i : Fin 2, gradient ((nonConvexCosProblem R).sampleAvgFun i)
      (nonConvexCosProblem R).xStar =
        e1 (if i.val = 0 then -Real.sin ((nonConvexCosProblem R).xStar 0)
          else Real.sin ((nonConvexCosProblem R).xStar 0)) := fun i ↦ by
    rw [hA.gradient_sampleAvgFun_eq, Fin.sum_univ_two, gradient_nonConvexCosProblem_fLoc,
      gradient_nonConvexCosProblem_fLoc, e1_add, e1_smul]
    congr 1; ring
  have hg_glob : gradient (nonConvexCosProblem R).globalSmooth (nonConvexCosProblem R).xStar =
      0 := by
    rw [hA.gradient_globalSmooth_eq, Fin.sum_univ_two, hg_avg 0, hg_avg 1]
    simp [e1_add]
  rw [hg_glob, smul_zero, Fin.sum_univ_two, sub_zero, sub_zero, hg_avg 0, hg_avg 1]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, norm_e1, abs_neg, sq_abs]
  linarith [Real.sin_sq_le_one ((nonConvexCosProblem R).xStar 0)]

private lemma seqBe_nonConvexCos_eq_zero_param (R γ : ℝ) (x₀ : Fin 2 → E1) (t : ℕ) :
    seqBe (nonConvexCosProblem R) trivialTwoAgentNetwork γ x₀ t =
      seqBe (nonConvexCosProblem 0) trivialTwoAgentNetwork γ x₀ t := by
  simp only [seqBe_def, Cq_def, Cq1_def, Cq2_def, nonConvexCosProblem_def]

private lemma seqBeps_nonConvexCos_eq_zero_param (R γ γMax : ℝ) (x₀ : Fin 2 → E1) (t : ℕ) :
    seqBeps (nonConvexCosProblem R) trivialTwoAgentNetwork γ γMax x₀ t =
      seqBeps (nonConvexCosProblem 0) trivialTwoAgentNetwork γ γMax x₀ t := by
  simp only [seqBeps_def, Cq_def, Cq1_def, Cq2_def, nonConvexCosProblem_def]

/-- Multi-agent (`m = 2`) counterexample to the unguarded forward-deviation bound (`Equiv.Perm
(Fin 2)` expectation form): there exists `R : ℝ` such that `P := nonConvexCosProblem R` and
`N := trivialTwoAgentNetwork` satisfy `Assumption1 P` and `Assumption2 N` with valid step size
`γ = 1 / 12 ≤ √3 / (6 L n)`, yet the unguarded Bregman upper bound at epoch `t = 0` (including the
positive multi-agent `seqBe` and `seqBeps` consensus terms) is strictly negative (`< 0`) and hence
strictly smaller than the expected forward deviation `\mathbb{E}[\mathcal{V}_0] ≥ 0`. -/
theorem exists_assumption1_not_in_V_lem :
    ∃ R : ℝ,
      let P := nonConvexCosProblem R
      let N := trivialTwoAgentNetwork
      let γ : ℝ := 1 / 12
      let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
        fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.pi / 4)
      let sigmaSq : ℝ := (2 : ℝ)⁻¹ * ∑ i : Fin 2,
        ‖gradient (P.sampleAvgFun i) P.xStar - (2 : ℝ)⁻¹ • gradient P.globalSmooth P.xStar‖ ^ 2
      let rhs : ℝ :=
        24 * γ ^ 2 * P.L * (2 : ℝ) ^ 2 *
            (∑ i : Fin 2, ((Nat.factorial 2 : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin 2),
              bregmanDivergence (P.sampleAvgFun (σ i)) P.xStar
                (epochInnerMean P N γ x₀ (fun _ ↦ σ) 0 i.val)) +
          3 * γ ^ 2 * (2 : ℝ) ^ 2 * sigmaSq + 9 * γ ^ 2 * 2 * P.Gf ^ 2 +
          6 * γ ^ 2 * 2 * P.Gφ ^ 2 +
          12 * (2 : ℝ) ^ 3 * (γ ^ 2 * seqBe P N γ x₀ 0 ^ 2 + γ ^ 4 * (2 * P.L * 2 * P.Gf) ^ 2) +
          4 * 2 * γ * seqBeps P N γ γ x₀ 0
      Assumption1 P ∧ Assumption2 N ∧ 0 < γ ∧ γ ≤ Real.sqrt 3 / (6 * P.L * 2) ∧
        rhs < 0 ∧
        rhs < ((Nat.factorial 2 : ℝ))⁻¹ *
          ∑ σ : Equiv.Perm (Fin 2), forwardDeviation P N γ x₀ (fun _ ↦ σ) 0 := by
  set γ : ℝ := 1 / 12
  let x₀ : Fin 2 → E1 := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.pi / 4)
  set aPlus : ℝ := Real.pi / 4 + γ * Real.sin (Real.pi / 4)
  set aMinus : ℝ := Real.pi / 4 - γ * Real.sin (Real.pi / 4)
  set cBreg : ℝ := (1 / 2 : ℝ) *
    (Real.cos aPlus - Real.cos aMinus + Real.sin aPlus * aPlus - Real.sin aMinus * aMinus)
  set δ : ℝ := (1 / 2 : ℝ) * (Real.sin aPlus - Real.sin aMinus)
  have hsin_q : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  have hcos_q : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  have harg_pos : 0 < γ * Real.sin (Real.pi / 4) := mul_pos (by norm_num [γ]) hsin_q
  have harg_lt_pi : γ * Real.sin (Real.pi / 4) < Real.pi := by
    linarith [Real.sin_le_one (Real.pi / 4), Real.two_le_pi, show γ = 1 / 12 from rfl]
  have hδ_pos : 0 < δ := by
    have hs1 : (aPlus - aMinus) / 2 = γ * Real.sin (Real.pi / 4) := by dsimp [aPlus, aMinus]; ring
    have hs2 : (aPlus + aMinus) / 2 = Real.pi / 4 := by dsimp [aPlus, aMinus]; ring
    dsimp [δ]; rw [Real.sin_sub_sin, hs1, hs2]
    have := Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt_pi; positivity
  set α : ℝ := (2 / 3 : ℝ) * δ
  have hα_pos : 0 < α := by positivity
  set be0 : ℝ := seqBe (nonConvexCosProblem 0) trivialTwoAgentNetwork γ x₀ 0
  set beps0 : ℝ := seqBeps (nonConvexCosProblem 0) trivialTwoAgentNetwork γ γ x₀ 0
  set M₀ : ℝ := (2 / 3 : ℝ) * cBreg + 3 * γ ^ 2 * 4 * 1 + 9 * γ ^ 2 * 2 * 2 ^ 2 +
    6 * γ ^ 2 * 2 * 1 ^ 2 + 12 * 8 * (γ ^ 2 * be0 ^ 2 + γ ^ 4 * (2 * 1 * 2 * 2) ^ 2) +
    4 * 2 * γ * beps0
  let R : ℝ := (|M₀| + 1) / α
  have hstep : (1 / 12 : ℝ) ≤ Real.sqrt 3 / (6 * (nonConvexCosProblem R).L * 2) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    simp only [nonConvexCosProblem_def]; linarith
  have hbreg : (∑ i : Fin 2, ((Nat.factorial 2 : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin 2),
      bregmanDivergence ((nonConvexCosProblem R).sampleAvgFun (σ i))
        (nonConvexCosProblem R).xStar
        (epochInnerMean (nonConvexCosProblem R) trivialTwoAgentNetwork (1 / 12)
          x₀ (fun _ ↦ σ) 0 i.val)) =
      cBreg - δ * R := perm_avg_bregman_nonConvexCos R
  have hsig := sigmaStarSq_nonConvexCos_le_one R
  have hbe : seqBe (nonConvexCosProblem R) trivialTwoAgentNetwork (1 / 12) x₀ 0 = be0 :=
    seqBe_nonConvexCos_eq_zero_param R (1 / 12) x₀ 0
  have hbeps : seqBeps (nonConvexCosProblem R) trivialTwoAgentNetwork (1 / 12) (1 / 12) x₀ 0 =
      beps0 :=
    seqBeps_nonConvexCos_eq_zero_param R (1 / 12) (1 / 12) x₀ 0
  have hcoeff : 24 * (1 / 12 : ℝ) ^ 2 * (nonConvexCosProblem R).L * (2 : ℝ) ^ 2 = 2 / 3 := by
    norm_num [nonConvexCosProblem_def]
  have hR : α * R = |M₀| + 1 := by dsimp [R]; field_simp [hα_pos.ne']
  have hfd_nn : 0 ≤ ((Nat.factorial 2 : ℝ))⁻¹ *
      ∑ σ : Equiv.Perm (Fin 2),
        forwardDeviation (nonConvexCosProblem R) trivialTwoAgentNetwork (1 / 12)
          x₀ (fun _ ↦ σ) 0 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by
      rw [forwardDeviation_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hL : (nonConvexCosProblem R).L = 1 := rfl
  have hGf : (nonConvexCosProblem R).Gf = 2 := rfl
  have hGφ : (nonConvexCosProblem R).Gφ = 1 := rfl
  have hle_abs := le_abs_self M₀
  dsimp [M₀, α, γ] at hR hle_abs
  refine ⟨R, assumption1_nonConvexCosProblem R, assumption2_trivialTwoAgentNetwork,
    by norm_num, hstep, ?_, ?_⟩
  · dsimp only; rw [hbreg, hbe, hbeps, hcoeff, hL, hGf, hGφ]
    linarith [hle_abs, hR, mul_le_mul_of_nonneg_left hsig
      (by positivity : (0 : ℝ) ≤ 3 * (1 / 12 : ℝ) ^ 2 * 2 ^ 2)]
  · refine lt_of_lt_of_le ?_ hfd_nn
    dsimp only; rw [hbreg, hbe, hbeps, hcoeff, hL, hGf, hGφ]
    linarith [hle_abs, hR, mul_le_mul_of_nonneg_left hsig
      (by positivity : (0 : ℝ) ≤ 3 * (1 / 12 : ℝ) ^ 2 * 2 ^ 2)]

/-- Canonical `dpgRRMeasure 2` Bochner-integral form of `exists_assumption1_not_in_V_lem` at
epoch `t = 0` in the multi-agent (`m = 2`) regime. -/
theorem exists_assumption1_not_in_V_lem_dpgRRMeasure :
    ∃ R : ℝ,
      let P := nonConvexCosProblem R
      let N := trivialTwoAgentNetwork
      let γ : ℝ := 1 / 12
      let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
        fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.pi / 4)
      let sigmaSq : ℝ := (2 : ℝ)⁻¹ * ∑ i : Fin 2,
        ‖gradient (P.sampleAvgFun i) P.xStar - (2 : ℝ)⁻¹ • gradient P.globalSmooth P.xStar‖ ^ 2
      let rhs : ℝ :=
        24 * γ ^ 2 * P.L * (2 : ℝ) ^ 2 *
            (∑ i : Fin 2, ∫ ω,
              bregmanDivergence (P.sampleAvgFun (ω 0 i)) P.xStar
                (epochInnerMean P N γ x₀ ω 0 i.val) ∂dpgRRMeasure 2) +
          3 * γ ^ 2 * (2 : ℝ) ^ 2 * sigmaSq + 9 * γ ^ 2 * 2 * P.Gf ^ 2 +
          6 * γ ^ 2 * 2 * P.Gφ ^ 2 +
          12 * (2 : ℝ) ^ 3 * (γ ^ 2 * seqBe P N γ x₀ 0 ^ 2 + γ ^ 4 * (2 * P.L * 2 * P.Gf) ^ 2) +
          4 * 2 * γ * seqBeps P N γ γ x₀ 0
      Assumption1 P ∧ Assumption2 N ∧ 0 < γ ∧ γ ≤ Real.sqrt 3 / (6 * P.L * 2) ∧
        rhs < 0 ∧
        rhs < ∫ ω, forwardDeviation P N γ x₀ ω 0 ∂dpgRRMeasure 2 := by
  obtain ⟨R, hA, hN, hγ0, hγ1, hrhs0, hrhs_fd⟩ := exists_assumption1_not_in_V_lem
  let P := nonConvexCosProblem R; let N := trivialTwoAgentNetwork; let γ : ℝ := 1 / 12
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.pi / 4)
  have hint_b : (∑ i : Fin 2, ∫ ω,
        bregmanDivergence (P.sampleAvgFun (ω 0 i)) P.xStar
          (epochInnerMean P N γ x₀ ω 0 i.val) ∂dpgRRMeasure 2) =
      ∑ i : Fin 2, ((Nat.factorial 2 : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin 2),
        bregmanDivergence (P.sampleAvgFun (σ i)) P.xStar
          (epochInnerMean P N γ x₀ (fun _ ↦ σ) 0 i.val) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hcongr : ∀ ω : ℕ → Equiv.Perm (Fin 2), epochInnerMean P N γ x₀ ω 0 i.val =
          epochInnerMean P N γ x₀ (fun _ ↦ ω 0) 0 i.val := fun _ ↦ by
        simp [epochInnerMean_def, epochInner_def]
      simp_rw [hcongr]
      exact integral_dpgRRMeasure_eval_zero fun σ ↦ bregmanDivergence (P.sampleAvgFun (σ i))
        P.xStar (epochInnerMean P N γ x₀ (fun _ ↦ σ) 0 i.val)
  have hint_fd : ∫ ω, forwardDeviation P N γ x₀ ω 0 ∂dpgRRMeasure 2 =
      ((Nat.factorial 2 : ℝ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin 2), forwardDeviation P N γ x₀ (fun _ ↦ σ) 0 := by
    have hcongr : ∀ ω : ℕ → Equiv.Perm (Fin 2),
        forwardDeviation P N γ x₀ ω 0 = forwardDeviation P N γ x₀ (fun _ ↦ ω 0) 0 := fun ω ↦ by
      have ho1 : outerIterates P N γ x₀ ω 1 = outerIterates P N γ x₀ (fun _ ↦ ω 0) 1 :=
        outerIterates_congr P N γ x₀ fun s hs ↦ by
          have : s = 0 := by omega
          subst this; rfl
      simp [forwardDeviation_def, epochInnerMean_def, epochInner_def, epochMean_def, ho1]
    simp_rw [hcongr]
    exact integral_dpgRRMeasure_eval_zero fun σ ↦ forwardDeviation P N γ x₀ (fun _ ↦ σ) 0
  refine ⟨R, hA, hN, hγ0, hγ1, ?_, ?_⟩
  · rwa [hint_b]
  · rwa [hint_b, hint_fd]

end NonConvexComponentsCounterexample

/-! ### 2. Refutation of `\eqref{sumnablaf}` even under componentwise convexity -/

section SumNablaFCounterexample

/-- Two-agent, two-sample, 1-D convex problem with linear smooth components `f_{j,i}(x) = x_0`,
non-smooth regularizer `φ(x) = 2 |x_0|`, `G_f = 11 / 10`, `G_φ = 3`, and minimizer `x_* = 0`. -/
noncomputable def linearAbsProblem : FiniteSumProblem 2 2 1 :=
  { fLoc := fun _ _ x ↦ x 0, φ := fun x ↦ 2 * |x 0|, L := 1, Gφ := 3, Gf := 11 / 10,
    FStar := 0, xStar := 0 }

/-- Definitional formula for `linearAbsProblem`. -/
theorem linearAbsProblem_def :
    linearAbsProblem =
      { fLoc := fun _ _ x ↦ x 0, φ := fun x ↦ 2 * |x 0|, L := 1, Gφ := 3, Gf := 11 / 10,
        FStar := 0, xStar := 0 } := by rfl

private lemma gradient_linearAbsProblem_fLoc (j : Fin 2) (i : Fin 2) (x : E1) :
    gradient (linearAbsProblem.fLoc j i) x = e1 1 :=
  gradient_comp_eval_zero x (hasDerivAt_id (x 0))

/-- Every sample-averaged component `linearAbsProblem.sampleAvgFun r` is globally convex. -/
theorem convexOn_sampleAvgFun_linearAbsProblem (r : Fin 2) :
    ConvexOn ℝ Set.univ (linearAbsProblem.sampleAvgFun r) := by
  have hfun : linearAbsProblem.sampleAvgFun r = fun x : E1 ↦ (EuclideanSpace.proj 0) x := by
    ext x; simp [FiniteSumProblem.sampleAvgFun_def, linearAbsProblem_def]
  rw [hfun]; exact (EuclideanSpace.proj (0 : Fin 1)).toLinearMap.convexOn convex_univ

/-- `linearAbsProblem` satisfies `Assumption1`. -/
theorem assumption1_linearAbsProblem : Assumption1 linearAbsProblem where
  hm := Nat.zero_lt_two
  hn := Nat.zero_lt_two
  f_convex := by
    have hfun : linearAbsProblem.globalSmooth =
        fun x : E1 ↦ ((2 : ℝ) • (EuclideanSpace.proj (0 : Fin 1)).toLinearMap) x := by
      ext x; simp [FiniteSumProblem.globalSmooth_def, linearAbsProblem_def]
    rw [hfun]
    exact ((2 : ℝ) • (EuclideanSpace.proj (0 : Fin 1)).toLinearMap).convexOn convex_univ
  φ_convex := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [linearAbsProblem_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith [(abs_add_le (a * x 0) (b * y 0)).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])]
  L_pos := by norm_num [linearAbsProblem_def]
  smooth_loc j i := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num [linearAbsProblem_def], fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [gradient_linearAbsProblem_fLoc]
      exact hasFDerivAt_comp_eval_zero x (hasDerivAt_id (x 0))
    · rw [gradient_linearAbsProblem_fLoc, gradient_linearAbsProblem_fLoc, sub_self, norm_zero]
      exact mul_nonneg (by norm_num [linearAbsProblem_def]) (norm_nonneg _)
  subgrad_bound x z hz := by
    have hq := mem_subdiff_real_iff.mp hz (x + z)
    simp only [linearAbsProblem_def, add_sub_cancel_left, real_inner_self_eq_norm_sq,
      PiLp.add_apply] at hq
    have htri : |x 0 + z 0| - |x 0| ≤ |z 0| := by linarith [abs_add_le (x 0) (z 0)]
    have hz_abs : |z 0| = ‖z‖ := (norm_eq_abs_apply_zero z).symm
    have hle2 : ‖z‖ ≤ 2 := by nlinarith [norm_nonneg z]
    linarith [show linearAbsProblem.Gφ = 3 from rfl]
  grad_bound j i x := by
    rw [gradient_linearAbsProblem_fLoc, norm_e1]; norm_num [linearAbsProblem_def]
  lower_bound x := by
    simp only [FiniteSumProblem.objective_def, FiniteSumProblem.globalSmooth_def,
      linearAbsProblem_def, Fin.sum_univ_two]
    linarith [neg_abs_le (x 0)]
  isMin_xStar x _ := by
    change linearAbsProblem.objective linearAbsProblem.xStar ≤ linearAbsProblem.objective x
    simp only [FiniteSumProblem.objective_def, FiniteSumProblem.globalSmooth_def,
      linearAbsProblem_def, Fin.sum_univ_two, PiLp.zero_apply, add_zero, abs_zero, mul_zero]
    linarith [neg_abs_le (x 0)]

/-- Concrete evaluation on `linearAbsProblem` (`m = 2`) showing `‖∇ f(x_*)‖ = 2`, `σ_*^2 = 0`, and
that the uniform-permutation tail-sum expectation equals `5` while `(3n/4) G_f^2 + (n^2/4) σ_*^2`
equals `363 / 200 < 5`. -/
theorem linearAbsProblem_not_sumnablaf_Gf :
    let P := linearAbsProblem
    let sigmaSq : ℝ := (2 : ℝ)⁻¹ * ∑ i : Fin 2,
      ‖gradient (P.sampleAvgFun i) P.xStar - (2 : ℝ)⁻¹ • gradient P.globalSmooth P.xStar‖ ^ 2
    let lhs : ℝ := ∑ k ∈ Finset.range 2, ((Nat.factorial 2 : ℝ))⁻¹ *
      ∑ σ : Equiv.Perm (Fin 2),
        ‖∑ i : Fin 2, if k ≤ i.val then gradient (P.sampleAvgFun (σ i)) P.xStar else 0‖ ^ 2
    let rhs : ℝ := (3 * (2 : ℝ) / 4) * P.Gf ^ 2 + ((2 : ℝ) ^ 2 / 4) * sigmaSq
    ‖gradient P.globalSmooth P.xStar‖ = 2 ∧
      sigmaSq = 0 ∧ lhs = 5 ∧ rhs = 363 / 200 ∧ rhs < lhs := by
  intro P sigmaSq lhs rhs
  have hA := assumption1_linearAbsProblem
  have hg_avg : ∀ r : Fin 2, gradient (P.sampleAvgFun r) P.xStar = e1 1 := fun r ↦ by
    rw [hA.gradient_sampleAvgFun_eq, Fin.sum_univ_two, gradient_linearAbsProblem_fLoc,
      gradient_linearAbsProblem_fLoc, e1_add, e1_smul]
    congr 1; norm_num
  have hg_glob : gradient P.globalSmooth P.xStar = e1 2 := by
    rw [hA.gradient_globalSmooth_eq, Fin.sum_univ_two, hg_avg 0, hg_avg 1, e1_add]; norm_num
  have hnorm_glob : ‖gradient P.globalSmooth P.xStar‖ = 2 := by rw [hg_glob, norm_e1]; norm_num
  have hsig : sigmaSq = 0 := by
    dsimp [sigmaSq]; rw [hg_glob, Fin.sum_univ_two, hg_avg 0, hg_avg 1, e1_smul, e1_sub]; norm_num
  have hlhs : lhs = 5 := by
    dsimp [lhs]; rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp_rw [sum_perm_fin_two, Fin.sum_univ_two, hg_avg, Fin.val_zero, Fin.val_one]
    have h2 : ‖e1 1 + e1 1‖ ^ 2 = 4 := by
      rw [e1_add, norm_sq_eq_sq_apply_zero, e1_apply]; norm_num
    have h1 : ‖(0 : E1) + e1 1‖ ^ 2 = 1 := by
      rw [zero_add, norm_sq_eq_sq_apply_zero, e1_apply]; norm_num
    simp only [le_refl, ↓reduceIte, Nat.zero_le, Nat.not_le_of_gt Nat.zero_lt_one, h2, h1]
    norm_num [Nat.factorial_two]
  have hrhs : rhs = 363 / 200 := by dsimp [rhs, P]; rw [hsig, linearAbsProblem_def]; norm_num
  exact ⟨hnorm_glob, hsig, hlhs, hrhs, by linarith⟩

/-- Existential multi-agent (`m = 2`) counterexample under componentwise convexity: there exists a
`2`-agent finite-sum problem satisfying `Assumption1` with globally convex sample-averaged
components for which `(3n/4) G_f^2 + (n^2/4) σ_*^2` is strictly smaller than the
uniform-permutation tail-sum second moment. -/
theorem exists_convex_not_sumnablaf_Gf :
    ∃ P : FiniteSumProblem 2 2 1,
      Assumption1 P ∧
      (∀ r : Fin 2, ConvexOn ℝ Set.univ (P.sampleAvgFun r)) ∧
      let sigmaSq : ℝ := (2 : ℝ)⁻¹ * ∑ i : Fin 2,
        ‖gradient (P.sampleAvgFun i) P.xStar - (2 : ℝ)⁻¹ • gradient P.globalSmooth P.xStar‖ ^ 2
      (3 * (2 : ℝ) / 4) * P.Gf ^ 2 + ((2 : ℝ) ^ 2 / 4) * sigmaSq <
        ∑ k ∈ Finset.range 2, ((Nat.factorial 2 : ℝ))⁻¹ *
          ∑ σ : Equiv.Perm (Fin 2),
            ‖∑ i : Fin 2,
              if k ≤ i.val then gradient (P.sampleAvgFun (σ i)) P.xStar else 0‖ ^ 2 :=
  ⟨linearAbsProblem, assumption1_linearAbsProblem, convexOn_sampleAvgFun_linearAbsProblem,
    linearAbsProblem_not_sumnablaf_Gf.2.2.2.2⟩

end SumNablaFCounterexample

/-! ### 3. Refutation of the sign/formula in the proof of `Lemma \ref{qbound_lemma}` -/

section QBoundProofCounterexample

/-- For any `0 ≤ ζ < 1` and `r : ℕ`, `polyGeoSum r ζ` is at least its `k = 0` term `ζ`. -/
theorem le_polyGeoSum_self (r : ℕ) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) :
    ζ ≤ polyGeoSum r ζ := by
  rw [polyGeoSum_def]
  simpa using (summable_succ_natPow_mul_geometric r hζ0 hζ1).le_tsum (0 : ℕ)
    fun _ _ ↦ by positivity

/-- For every `2 ≤ m`, `Assumption2 N`, and `r : ℕ`,
`4 ≤ 2 * m * netGamma m N * polyGeoSum r Ξ`. -/
theorem four_le_two_mul_netGamma_mul_polyGeoSum {m : ℕ} (hm : 2 ≤ m) {N : TimeVaryingNetwork m}
    (hN : Assumption2 N) (r : ℕ) :
    4 ≤ 2 * (m : ℝ) * netGamma m N * polyGeoSum r (netXi m N) := by
  have hgx : 1 ≤ netGamma m N * polyGeoSum r (netXi m N) :=
    (one_le_netGamma_mul_netXi hm hN).trans
      (mul_le_mul_of_nonneg_left (le_polyGeoSum_self r (netXi_nonneg hN) (netXi_lt_one hm hN))
        (netGamma_nonneg hN))
  nlinarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]

/-- For every `2 ≤ m` and `Assumption2 N`,
`1 < 2 * m * netGamma m N * polyGeoSum 1 (netXi m N)`. -/
theorem one_lt_two_mul_netGamma_mul_polyGeoSum_one {m : ℕ} (hm : 2 ≤ m)
    {N : TimeVaryingNetwork m} (hN : Assumption2 N) :
    1 < 2 * (m : ℝ) * netGamma m N * polyGeoSum 1 (netXi m N) :=
  lt_of_lt_of_le (by norm_num) (four_le_two_mul_netGamma_mul_polyGeoSum hm hN 1)

/-- Impossibility of the constant-term comparison `2 m Γ (Cq S_0^Ξ + Cq1 S_1^Ξ + Cq2 S_2^Ξ) ≤
Cq1 + Cq2`: for any `2 ≤ m`, `Assumption2 N`, and `Cq, Cq2 ≥ 0` with `0 < Cq + Cq2`, no `Cq1 ≥ 0`
satisfies the inequality. -/
theorem qbound_proof_inequality_impossible {m : ℕ} (hm : 2 ≤ m) {N : TimeVaryingNetwork m}
    (hN : Assumption2 N) {Cq Cq2 : ℝ} (hCq : 0 ≤ Cq) (hCq2 : 0 ≤ Cq2) (hpos : 0 < Cq + Cq2) :
    ¬ ∃ Cq1 : ℝ, 0 ≤ Cq1 ∧
      2 * (m : ℝ) * netGamma m N *
        (Cq * polyGeoSum 0 (netXi m N) + Cq1 * polyGeoSum 1 (netXi m N) +
          Cq2 * polyGeoSum 2 (netXi m N)) ≤ Cq1 + Cq2 := by
  rintro ⟨Cq1, hCq1, hineq⟩
  nlinarith [four_le_two_mul_netGamma_mul_polyGeoSum hm hN 0,
    four_le_two_mul_netGamma_mul_polyGeoSum hm hN 1,
    four_le_two_mul_netGamma_mul_polyGeoSum hm hN 2]

/-- Sign-flip analysis of `(a0 * Cq + (a2 - 1) * Cq2) / (a1 - 1)`: for any `2 ≤ m`,
`Assumption2 N`, and `Cq, Cq2 ≥ 0` with `0 < Cq + Cq2`, the denominator `2 * m * Γ * S_1^Ξ - 1` is
strictly positive, any solution `c` of the linear equation is strictly negative, and the negated
formula strictly violates the constant-term comparison. -/
theorem qbound_proof_denom_pos_and_unsolvable {m : ℕ} (hm : 2 ≤ m) {N : TimeVaryingNetwork m}
    (hN : Assumption2 N) {Cq Cq2 : ℝ} (hCq : 0 ≤ Cq) (hCq2 : 0 ≤ Cq2) (hpos : 0 < Cq + Cq2) :
    let a0 := 2 * (m : ℝ) * netGamma m N * polyGeoSum 0 (netXi m N)
    let a1 := 2 * (m : ℝ) * netGamma m N * polyGeoSum 1 (netXi m N)
    let a2 := 2 * (m : ℝ) * netGamma m N * polyGeoSum 2 (netXi m N)
    let cq1Paper := (a0 * Cq + (a2 - 1) * Cq2) / (a1 - 1)
    0 < a1 - 1 ∧
      (∀ c : ℝ, 2 * (m : ℝ) * netGamma m N *
          (Cq * polyGeoSum 0 (netXi m N) + c * polyGeoSum 1 (netXi m N) +
            Cq2 * polyGeoSum 2 (netXi m N)) = c + Cq2 → c < 0) ∧
      0 < cq1Paper ∧
      cq1Paper + Cq2 < 2 * (m : ℝ) * netGamma m N *
        (Cq * polyGeoSum 0 (netXi m N) + cq1Paper * polyGeoSum 1 (netXi m N) +
          Cq2 * polyGeoSum 2 (netXi m N)) := by
  intro a0 a1 a2 cq1Paper
  have h0 : 4 ≤ a0 := four_le_two_mul_netGamma_mul_polyGeoSum hm hN 0
  have h1 : 4 ≤ a1 := four_le_two_mul_netGamma_mul_polyGeoSum hm hN 1
  have h2 : 4 ≤ a2 := four_le_two_mul_netGamma_mul_polyGeoSum hm hN 2
  have hden : 0 < a1 - 1 := by linarith
  have hpaper_pos : 0 < cq1Paper := div_pos (by nlinarith) hden
  refine ⟨hden, fun c hc ↦ ?_, hpaper_pos, ?_⟩
  · by_contra hc_nn; push Not at hc_nn
    exact qbound_proof_inequality_impossible hm hN hCq hCq2 hpos ⟨c, hc_nn, hc.le⟩
  · by_contra hle; push Not at hle
    exact qbound_proof_inequality_impossible hm hN hCq hCq2 hpos ⟨cq1Paper, hpaper_pos.le, hle⟩

end QBoundProofCounterexample

end Papers.arxiv_2111_03820
