module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Jun Liu, "Under-Approximate
   Reachability Analysis for a Class of Linear Systems with Inputs", arXiv:2112.13503 (v5),
   https://arxiv.org/abs/2112.13503. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import Papers.arxiv_2112_13503.SetMetrics

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Basic.Real.Pointwise
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reachability Analysis, Semigroup Property, Zonotopes, and Double Integrator

This module formalizes set-valued Bochner integrals, continuous-time LTI solutions, forward and
backward reachable sets and tubes, Remark 1 (`rem:Applications`), Lemma 5
(`lem:TheoreticalRecursiveRelation`), Lemma 10' (`lem:SemiGroup`), Section V zonotopes and their
operations, and the Section VI-A 2-D double integrator reachable set from Mohamed Serry and
Jun Liu, *"Under-Approximate Reachability Analysis for a Class of Linear Systems with Inputs"*
(`arXiv:2112.13503v5`), under standard Lean axioms.

## Main declarations

- `setValuedIntegral`, `intervalIntegrable_mulVec_of_continuousOn`, `setValuedIntegral_nonempty`,
  `setValuedIntegral_isBounded`, `setValuedIntegral_singleton_zero`,
  `setValuedIntegral_add_adjacent`, `image_mulVec_setValuedIntegral`,
  `setValuedIntegral_exp_shift`, `setValuedIntegral_const_eq_smul`: set-valued Bochner integral
  and calculus.
- `ltiSolution`, `homogReachSet`, `inputReachSet`, `reachSet`, `reachTube`,
  `mem_reachSet_iff_exists_ltiSolution`, `setNorm_inputReachSet_le`, `setNorm_reachSet_le`:
  LTI trajectories, reachable sets/tubes, and norm bounds (`eq:K`).
- `falsification_of_subset_reachTube`, `backwardReachSet`,
  `exists_ltiSolution_mem_of_mem_backwardReachSet`: Remark 1 (`rem:Applications`).
- `exactSeqS`, `exactSeqV`, `exactSeqW`, `exactSeqGamma`, `exactSeqS_eq`, `exactSeqV_eq`,
  `exactSeqW_eq`, `exactSeqGamma_eq`, `iUnion_exactSeqGamma_subset_reachTube`: Lemma 5.
- `reachSet_semigroup`: Lemma 10' (`lem:SemiGroup`).
- `linftyBall`, `zonotopeSet`, `zonotopeSet_eq_vadd_convex_zonotope`, `image_mulVec_zonotopeSet`,
  `zonotopeSet_add_zonotopeSet`: Section V zonotopes.
- `doubleIntegratorA`, `doubleIntegratorX0`, `doubleIntegratorU`, `doubleIntegratorReachSet_eq`:
  Section VI-A 2-D double integrator reachable set.
-/

public section

namespace Papers.arxiv_2112_13503

open MeasureTheory
open scoped Matrix Pointwise

noncomputable section

/-! ### Private matrix-exponential and integrability helpers -/

open scoped Matrix.Norms.Operator in
private lemma continuous_exp_smul {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

private lemma continuous_mulVec_uncurry {n m : Type*} [Fintype m] :
    Continuous fun p : Matrix n m ℝ × (m → ℝ) ↦ p.1 *ᵥ p.2 :=
  continuous_pi fun i ↦ by
    change Continuous fun p : Matrix n m ℝ × (m → ℝ) ↦ ∑ j : m, p.1 i j * p.2 j
    fun_prop

private lemma exp_smul_add_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute (s • A) (t • A) (((Commute.refl A).smul_left s).smul_right t)

private lemma exp_smul_mul_exp_neg_smul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) :
    NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
  rw [← exp_smul_add_mul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

private lemma intervalIntegrable_real_of_measurable_bounded {f : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hm : Measurable f) (hb : ∀ t ∈ Set.Icc a b, |f t| ≤ C) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hm.aestronglyMeasurable (M := C) ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
    by simpa [Real.norm_eq_abs] using hb t (Set.Ioc_subset_Icc_self ht)

private lemma exists_bound_mulVec_of_continuousOn {n m : Type*} [Fintype n] [Fintype m]
    {F : ℝ → Matrix n m ℝ} {W : Set (m → ℝ)} {a b : ℝ} (hF : ContinuousOn F (Set.Icc a b))
    (hW : Bornology.IsBounded W) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (w : ℝ → m → ℝ), (∀ t ∈ Set.Icc a b, w t ∈ W) →
      ∀ t ∈ Set.Icc a b, ‖F t *ᵥ w t‖ ≤ M := by
  open scoped Matrix.Norms.Operator in
  obtain ⟨CF₀, hCF₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  obtain ⟨R₀, hR₀⟩ := hW.subset_closedBall 0
  refine ⟨max CF₀ 0 * max R₀ 0, mul_nonneg (le_max_right _ _) (le_max_right _ _),
    fun w hw t ht ↦ ?_⟩
  have hwt : ‖w t‖ ≤ max R₀ 0 := by
    have hmem := hR₀ (hw t ht); rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left _ _)
  exact (Matrix.linfty_opNorm_mulVec (F t) (w t)).trans
    (mul_le_mul ((hCF₀ t ht).trans (le_max_left _ _)) hwt (norm_nonneg _) (le_max_right _ _))

/-! ### Set-valued Bochner integral -/

section SetValuedIntegral

/-- Set-valued Bochner integral $\int_a^b F(t) W\,\mathrm{d}t$. -/
def setValuedIntegral {n m : Type*} [Fintype n] [Fintype m]
    (F : ℝ → Matrix n m ℝ) (W : Set (m → ℝ)) (a b : ℝ) : Set (n → ℝ) :=
  {y : n → ℝ | ∃ w : ℝ → m → ℝ, Measurable w ∧ (∀ t ∈ Set.Icc a b, w t ∈ W) ∧
    IntervalIntegrable (fun t ↦ F t *ᵥ w t) volume a b ∧ y = ∫ t in a..b, F t *ᵥ w t}

/-- Definitional unfolding of `setValuedIntegral`. -/
theorem setValuedIntegral_def {n m : Type*} [Fintype n] [Fintype m]
    (F : ℝ → Matrix n m ℝ) (W : Set (m → ℝ)) (a b : ℝ) :
    setValuedIntegral F W a b =
      {y : n → ℝ | ∃ w : ℝ → m → ℝ, Measurable w ∧ (∀ t ∈ Set.Icc a b, w t ∈ W) ∧
        IntervalIntegrable (fun t ↦ F t *ᵥ w t) volume a b ∧
        y = ∫ t in a..b, F t *ᵥ w t} := by rfl

/-- Membership characterization for `setValuedIntegral`. -/
@[simp]
theorem mem_setValuedIntegral_iff {n m : Type*} [Fintype n] [Fintype m]
    {F : ℝ → Matrix n m ℝ} {W : Set (m → ℝ)} {a b : ℝ} {y : n → ℝ} :
    y ∈ setValuedIntegral F W a b ↔
      ∃ w : ℝ → m → ℝ, Measurable w ∧ (∀ t ∈ Set.Icc a b, w t ∈ W) ∧
        IntervalIntegrable (fun t ↦ F t *ᵥ w t) volume a b ∧ y = ∫ t in a..b, F t *ᵥ w t :=
  Iff.rfl

/-- Bochner interval integrability of $t \mapsto F(t) w(t)$ for continuous $F$ on $[a, b]$,
bounded $W$, and measurable $w$ taking values in $W$ on $[a, b]$. -/
theorem intervalIntegrable_mulVec_of_continuousOn {n m : Type*} [Fintype n] [Fintype m]
    {F : ℝ → Matrix n m ℝ} {W : Set (m → ℝ)} {w : ℝ → m → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Set.Icc a b)) (hW : Bornology.IsBounded W)
    (hw_meas : Measurable w) (hw_mem : ∀ t ∈ Set.Icc a b, w t ∈ W) :
    IntervalIntegrable (fun t ↦ F t *ᵥ w t) volume a b := by
  classical
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  obtain ⟨M, _, hM⟩ := exists_bound_mulVec_of_continuousOn hF hW
  have hmeas : AEStronglyMeasurable (fun t ↦ F t *ᵥ w t) (volume.restrict (Set.Ioc a b)) := by
    have heq : (fun t ↦ F t *ᵥ w t) = fun t ↦
        ∑ i : n, ∑ j : m, (F t i j * w t j) • Pi.single (M := fun _ : n ↦ ℝ) i 1 := by
      ext t i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
    have hFij : ContinuousOn (fun t ↦ F t i j) (Set.Icc a b) :=
      ((continuous_apply j).comp
        (continuous_apply i : Continuous fun M : Matrix n m ℝ ↦ M i)).comp_continuousOn hF
    have h_scalar : AEStronglyMeasurable (fun t ↦ F t i j * w t j)
        (volume.restrict (Set.Ioc a b)) :=
      ((hFij.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self).mul
        ((measurable_pi_apply j).comp hw_meas).aestronglyMeasurable
    exact h_scalar.smul aestronglyMeasurable_const
  refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas M ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
    hM w hw_mem t (Set.Ioc_subset_Icc_self ht)

/-- Nonemptiness of `setValuedIntegral` when $a \le b$, $F$ is continuous on $[a, b]$, and $W$ is
nonempty and bounded. -/
theorem setValuedIntegral_nonempty {n m : Type*} [Fintype n] [Fintype m]
    {F : ℝ → Matrix n m ℝ} {W : Set (m → ℝ)} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Set.Icc a b)) (hW : W.Nonempty) (hW_bdd : Bornology.IsBounded W) :
    (setValuedIntegral F W a b).Nonempty := by
  obtain ⟨u₀, hu₀⟩ := hW
  exact ⟨∫ t in a..b, F t *ᵥ u₀, fun _ ↦ u₀, measurable_const, fun _ _ ↦ hu₀,
    intervalIntegrable_mulVec_of_continuousOn hab hF hW_bdd measurable_const fun _ _ ↦ hu₀, rfl⟩

/-- Boundedness of `setValuedIntegral` when $a \le b$, $F$ is continuous on $[a, b]$, and $W$ is
bounded. -/
theorem setValuedIntegral_isBounded {n m : Type*} [Fintype n] [Fintype m]
    {F : ℝ → Matrix n m ℝ} {W : Set (m → ℝ)} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Set.Icc a b)) (hW : Bornology.IsBounded W) :
    Bornology.IsBounded (setValuedIntegral F W a b) := by
  obtain ⟨M, _, hM⟩ := exists_bound_mulVec_of_continuousOn hF hW
  refine (Metric.isBounded_closedBall (x := 0) (r := M * (b - a))).subset fun y hy ↦ ?_
  obtain ⟨w, _, hw_mem, hw_int, rfl⟩ := mem_setValuedIntegral_iff.mp hy
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hab
    (f := fun t ↦ F t *ᵥ w t)
  have h2 := intervalIntegral.integral_mono_on hab hw_int.norm intervalIntegrable_const
    (fun t ht ↦ hM w hw_mem t ht)
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1.trans h2

/-- Over $[a, a]$, `setValuedIntegral F W a a = {0}` whenever $W$ is nonempty. -/
@[simp]
theorem setValuedIntegral_singleton_zero {n m : Type*} [Fintype n] [Fintype m]
    (F : ℝ → Matrix n m ℝ) {W : Set (m → ℝ)} (hW : W.Nonempty) (a : ℝ) :
    setValuedIntegral F W a a = {0} := by
  ext y; simp only [mem_setValuedIntegral_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, _, _, _, h⟩ ↦ by simp [h], ?_⟩
  rintro rfl; obtain ⟨u₀, hu₀⟩ := hW
  exact ⟨fun _ ↦ u₀, measurable_const, fun _ _ ↦ hu₀, IntervalIntegrable.refl, by simp⟩

/-- Additivity of `setValuedIntegral` over adjacent intervals $[a, b]$ and $[b, c]$. -/
theorem setValuedIntegral_add_adjacent {n m : Type*} [Fintype n] [Fintype m]
    {F : ℝ → Matrix n m ℝ} {W : Set (m → ℝ)} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hF : ContinuousOn F (Set.Icc a c))
    (hW : Bornology.IsBounded W) :
    setValuedIntegral F W a c = setValuedIntegral F W a b + setValuedIntegral F W b c := by
  classical
  have hsub1 : Set.uIcc a b ⊆ Set.uIcc a c := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (hab.trans hbc)]; exact Set.Icc_subset_Icc_right hbc
  have hsub2 : Set.uIcc b c ⊆ Set.uIcc a c := by
    rw [Set.uIcc_of_le hbc, Set.uIcc_of_le (hab.trans hbc)]; exact Set.Icc_subset_Icc_left hab
  ext y; simp only [Set.mem_add, mem_setValuedIntegral_iff]
  constructor
  · rintro ⟨w, hw_meas, hw_mem, hw_int, rfl⟩
    have h1 := hw_int.mono_set hsub1; have h2 := hw_int.mono_set hsub2
    exact ⟨_, ⟨w, hw_meas, fun t ht ↦ hw_mem t ⟨ht.1, ht.2.trans hbc⟩, h1, rfl⟩,
      _, ⟨w, hw_meas, fun t ht ↦ hw_mem t ⟨hab.trans ht.1, ht.2⟩, h2, rfl⟩,
      intervalIntegral.integral_add_adjacent_intervals h1 h2⟩
  · rintro ⟨_, ⟨w₁, hw₁_meas, hw₁_mem, _, rfl⟩, _, ⟨w₂, hw₂_meas, hw₂_mem, _, rfl⟩, rfl⟩
    let w : ℝ → m → ℝ := fun t ↦ if t ≤ b then w₁ t else w₂ t
    have hw_meas : Measurable w := Measurable.ite measurableSet_Iic hw₁_meas hw₂_meas
    have hw_mem : ∀ t ∈ Set.Icc a c, w t ∈ W := fun t ht ↦ by
      dsimp [w]; split_ifs with htb
      · exact hw₁_mem t ⟨ht.1, htb⟩
      · exact hw₂_mem t ⟨(not_le.mp htb).le, ht.2⟩
    have hw_int := intervalIntegrable_mulVec_of_continuousOn (hab.trans hbc) hF hW hw_meas hw_mem
    have hint1 : (∫ t in a..b, F t *ᵥ w t) = ∫ t in a..b, F t *ᵥ w₁ t := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp [w, ht.2]
    have hint2 : (∫ t in b..c, F t *ᵥ w t) = ∫ t in b..c, F t *ᵥ w₂ t := by
      rw [intervalIntegral.integral_of_le hbc, intervalIntegral.integral_of_le hbc]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp [w, not_le.mpr ht.1]
    refine ⟨w, hw_meas, hw_mem, hw_int, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (hw_int.mono_set hsub1)
      (hw_int.mono_set hsub2), hint1, hint2]

/-- Linear image of `setValuedIntegral` under left multiplication by a matrix `L`. -/
theorem image_mulVec_setValuedIntegral {p n m : Type*} [Fintype p] [Fintype n] [Fintype m]
    (L : Matrix p n ℝ) {F : ℝ → Matrix n m ℝ} {W : Set (m → ℝ)} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Set.Icc a b)) (hW : Bornology.IsBounded W) :
    L.mulVec '' setValuedIntegral F W a b = setValuedIntegral (fun t ↦ L * F t) W a b := by
  let T : (n → ℝ) →L[ℝ] (p → ℝ) := L.mulVecLin.toContinuousLinearMap
  have hcomm : ∀ w : ℝ → m → ℝ, IntervalIntegrable (fun t ↦ F t *ᵥ w t) volume a b →
      L *ᵥ (∫ t in a..b, F t *ᵥ w t) = ∫ t in a..b, (L * F t) *ᵥ w t := fun w hw ↦ by
    change T (∫ t in a..b, F t *ᵥ w t) = ∫ t in a..b, (L * F t) *ᵥ w t
    rw [← T.intervalIntegral_comp_comm hw]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      change L *ᵥ (F t *ᵥ w t) = _; rw [← Matrix.mulVec_mulVec]
  ext y; simp only [Set.mem_image, mem_setValuedIntegral_iff]
  constructor
  · rintro ⟨_, ⟨w, hm, hmem, hi, rfl⟩, rfl⟩
    refine ⟨w, hm, hmem, IntervalIntegrable.congr (fun t _ ↦ ?_)
      ⟨T.integrable_comp hi.1, T.integrable_comp hi.2⟩, hcomm w hi⟩
    change L *ᵥ (F t *ᵥ w t) = _; rw [← Matrix.mulVec_mulVec]
  · rintro ⟨w, hm, hmem, _, rfl⟩
    have hi := intervalIntegrable_mulVec_of_continuousOn hab hF hW hm hmem
    exact ⟨_, ⟨w, hm, hmem, hi, rfl⟩, hcomm w hi⟩

private lemma setValuedIntegral_exp_shift_subset {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (W : Set (n → ℝ)) (a b d : ℝ) :
    (NormedSpace.exp (d • A)).mulVec ''
        setValuedIntegral (fun s ↦ NormedSpace.exp (s • A)) W a b ⊆
      setValuedIntegral (fun s ↦ NormedSpace.exp (s • A)) W (a + d) (b + d) := by
  let Td : (n → ℝ) →L[ℝ] (n → ℝ) := (NormedSpace.exp (d • A)).mulVecLin.toContinuousLinearMap
  rintro _ ⟨_, ⟨w, hw_meas, hw_mem, hw_int, rfl⟩, rfl⟩
  have heq : (fun s ↦ NormedSpace.exp ((s + d) • A) *ᵥ w s) =
      fun s ↦ Td (NormedSpace.exp (s • A) *ᵥ w s) := by
    ext s i; change (NormedSpace.exp ((s + d) • A) *ᵥ w s) i =
      (NormedSpace.exp (d • A) *ᵥ (NormedSpace.exp (s • A) *ᵥ w s)) i
    rw [add_comm s d, exp_smul_add_mul, Matrix.mulVec_mulVec]
  have hshift : IntervalIntegrable (fun s ↦ NormedSpace.exp ((s + d) • A) *ᵥ w s) volume a b := by
    rw [heq]; exact ⟨Td.integrable_comp hw_int.1, Td.integrable_comp hw_int.2⟩
  refine ⟨fun u ↦ w (u - d), hw_meas.comp (measurable_id.sub_const d),
    fun u hu ↦ hw_mem (u - d) ⟨by linarith [hu.1], by linarith [hu.2]⟩,
    (IntervalIntegrable.comp_add_right_iff (c := d)).mp (by simpa using hshift), ?_⟩
  change Td (∫ s in a..b, NormedSpace.exp (s • A) *ᵥ w s) = _
  rw [← Td.intervalIntegral_comp_comm hw_int, ← intervalIntegral.integral_comp_add_right]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    change NormedSpace.exp (d • A) *ᵥ (NormedSpace.exp (s • A) *ᵥ w s) =
      NormedSpace.exp ((s + d) • A) *ᵥ w (s + d - d)
    rw [add_sub_cancel_right, Matrix.mulVec_mulVec, ← exp_smul_add_mul, add_comm d s]

/-- Exponential time-shift identity for `setValuedIntegral`:
$\e^{d A} \int_a^b \e^{s A} W\,\mathrm{d}s = \int_{a+d}^{b+d} \e^{s A} W\,\mathrm{d}s$. -/
theorem setValuedIntegral_exp_shift {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (W : Set (n → ℝ)) (a b d : ℝ) :
    (NormedSpace.exp (d • A)).mulVec ''
        setValuedIntegral (fun s ↦ NormedSpace.exp (s • A)) W a b =
      setValuedIntegral (fun s ↦ NormedSpace.exp (s • A)) W (a + d) (b + d) := by
  refine Set.Subset.antisymm (setValuedIntegral_exp_shift_subset A W a b d) fun y hy ↦ ?_
  have hy' := setValuedIntegral_exp_shift_subset A W (a + d) (b + d) (-d) ⟨y, hy, rfl⟩
  rw [add_neg_cancel_right, add_neg_cancel_right] at hy'
  refine ⟨NormedSpace.exp ((-d) • A) *ᵥ y, hy', ?_⟩
  rw [Matrix.mulVec_mulVec, exp_smul_mul_exp_neg_smul, Matrix.one_mulVec]

/-- Constant-integrand formula $\int_0^t B W\,\mathrm{d}s = t (B W)$ for convex compact nonempty
$W$ and $0 \le t$, via `Convex.set_average_mem` (`Convex.integral_mem`). -/
theorem setValuedIntegral_const_eq_smul {n m : Type*} [Fintype n] [Fintype m]
    (B : Matrix n m ℝ) {W : Set (m → ℝ)} (hW_conv : Convex ℝ W)
    (hW_comp : IsCompact W) (hW_ne : W.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    setValuedIntegral (fun _ ↦ B) W 0 t = t • (B.mulVec '' W) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [setValuedIntegral_singleton_zero _ hW_ne, Set.zero_smul_set (hW_ne.image _)]; rfl
  · ext y; simp only [mem_setValuedIntegral_iff, Set.mem_smul_set]
    constructor
    · rintro ⟨w, _, hw_mem, hw_int, rfl⟩
      have havg := (hW_conv.linear_image B.mulVecLin).set_average_mem
        (hW_comp.image B.mulVecLin.toContinuousLinearMap.continuous).isClosed
        (by simp [Real.volume_Ioc, ht_pos]) measure_Ioc_lt_top.ne
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
          ⟨w s, hw_mem s (Set.Ioc_subset_Icc_self hs), rfl⟩)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp hw_int)
      rw [setAverage_eq, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht_pos.le,
        ← intervalIntegral.integral_of_le ht_pos.le] at havg
      change t⁻¹ • ∫ s in 0..t, B *ᵥ w s ∈ B.mulVecLin '' W at havg
      exact ⟨_, havg, by rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨fun _ ↦ u, measurable_const, fun _ _ ↦ hu, intervalIntegrable_const,
        by simp [intervalIntegral.integral_const]⟩

end SetValuedIntegral

/-! ### LTI solutions, reachable sets, tubes, and norm bounds -/

section Reachability

/-- Unique solution $\varphi(t, x_0, v)$ to $\dot{x} = A x + v$ on $[0, T]$, bridged via
`Matrix.linearVariationOfConstants`. -/
def ltiSolution {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (x₀ : n → ℝ) (v : ℝ → n → ℝ) (t : ℝ) : n → ℝ :=
  Matrix.linearVariationOfConstants A v 0 x₀ t

/-- Definitional unfolding of `ltiSolution`. -/
theorem ltiSolution_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (x₀ : n → ℝ) (v : ℝ → n → ℝ) (t : ℝ) :
    ltiSolution A x₀ v t = Matrix.linearVariationOfConstants A v 0 x₀ t := by rfl

/-- At `t = 0`, `ltiSolution` equals the initial state `x₀`. -/
@[simp]
theorem ltiSolution_eq_zero {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (x₀ : n → ℝ) (v : ℝ → n → ℝ) : ltiSolution A x₀ v 0 = x₀ :=
  Matrix.linearVariationOfConstants_self A v 0 x₀

/-- For continuous forcing `v`, `ltiSolution A x₀ v` satisfies $\dot{x}(t) = A x(t) + v(t)$ at
every $t \in \mathbb{R}$. -/
theorem ltiSolution_hasDerivAt_of_continuous {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x₀ : n → ℝ) {v : ℝ → n → ℝ} (hv : Continuous v) (t : ℝ) :
    HasDerivAt (ltiSolution A x₀ v) (A *ᵥ ltiSolution A x₀ v t + v t) t := by
  open scoped Matrix.Norms.Operator in
  let g : ℝ → n → ℝ := fun r ↦ NormedSpace.exp ((-r) • A) *ᵥ v r
  have hg_cont : Continuous g :=
    continuous_mulVec_uncurry.comp (((continuous_exp_smul A).comp continuous_neg).prodMk hv)
  let Y : ℝ → n → ℝ := fun s ↦ x₀ + ∫ r in (0 : ℝ)..s, g r
  have hY : HasDerivAt Y (g t) t := by
    simpa only [zero_add] using
      (hasDerivAt_const t x₀).fun_add (hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  let toCLM : Matrix n n ℝ →ₗ[ℝ] ((n → ℝ) →L[ℝ] (n → ℝ)) :=
    { toFun := fun M ↦ M.mulVecLin.toContinuousLinearMap
      map_add' := fun M₁ M₂ ↦ by ext w i; simp
      map_smul' := fun c M ↦ by ext w i; simp }
  have hM : HasDerivAt (fun s : ℝ ↦ toCLM (NormedSpace.exp (s • A)))
      (toCLM (A * NormedSpace.exp (t • A))) t :=
    toCLM.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)
  have heq : ltiSolution A x₀ v = fun s ↦ (toCLM (NormedSpace.exp (s • A))) (Y s) := by
    funext s
    have hcomm : NormedSpace.exp (s • A) *ᵥ ∫ r in (0 : ℝ)..s, g r =
        ∫ r in (0 : ℝ)..s, NormedSpace.exp (s • A) *ᵥ g r :=
      ((toCLM (NormedSpace.exp (s • A))).intervalIntegral_comp_comm
        (hg_cont.intervalIntegrable (μ := volume) 0 s)).symm
    rw [ltiSolution_def, Matrix.linearVariationOfConstants_def, sub_zero]
    change NormedSpace.exp (s • A) *ᵥ x₀ + ∫ r in (0 : ℝ)..s, _ =
      NormedSpace.exp (s • A) *ᵥ Y s
    rw [Matrix.mulVec_add, hcomm]; congr 1
    exact intervalIntegral.integral_congr fun r _ ↦ by
      rw [Matrix.mulVec_mulVec, ← exp_smul_add_mul, ← sub_eq_add_neg]
  rw [heq]
  refine (hM.clm_apply hY).congr_deriv ?_
  change (A * NormedSpace.exp (t • A)) *ᵥ Y t + NormedSpace.exp (t • A) *ᵥ g t =
    A *ᵥ (NormedSpace.exp (t • A) *ᵥ Y t) + v t
  rw [← Matrix.mulVec_mulVec, show NormedSpace.exp (t • A) *ᵥ g t = v t from by
    dsimp [g]; rw [Matrix.mulVec_mulVec, exp_smul_mul_exp_neg_smul, Matrix.one_mulVec]]

/-- Homogeneous reachable set $\mathcal{R}_h(t) = \e^{t A} X_0$. -/
def homogReachSet {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (X₀ : Set (n → ℝ)) (t : ℝ) : Set (n → ℝ) := (NormedSpace.exp (t • A)).mulVec '' X₀

/-- Definitional unfolding of `homogReachSet`. -/
theorem homogReachSet_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (X₀ : Set (n → ℝ)) (t : ℝ) :
    homogReachSet A X₀ t = (NormedSpace.exp (t • A)).mulVec '' X₀ := by rfl

/-- At `t = 0`, `homogReachSet A X₀ 0 = X₀`. -/
@[simp] theorem homogReachSet_zero {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (X₀ : Set (n → ℝ)) : homogReachSet A X₀ 0 = X₀ := by simp [homogReachSet_def]

/-- Input reachable set $\mathcal{R}_u(t) = \int_0^t \e^{s A} U\,\mathrm{d}s$. -/
def inputReachSet {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (U : Set (n → ℝ)) (t : ℝ) : Set (n → ℝ) :=
  setValuedIntegral (fun s ↦ NormedSpace.exp (s • A)) U 0 t

/-- Definitional unfolding of `inputReachSet`. -/
theorem inputReachSet_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (U : Set (n → ℝ)) (t : ℝ) :
    inputReachSet A U t = setValuedIntegral (fun s ↦ NormedSpace.exp (s • A)) U 0 t := by rfl

/-- At `t = 0`, `inputReachSet A U 0 = {0}` when `U` is nonempty. -/
@[simp] theorem inputReachSet_zero {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    {U : Set (n → ℝ)} (hU : U.Nonempty) : inputReachSet A U 0 = {0} :=
  setValuedIntegral_singleton_zero _ hU 0

/-- Forward reachable set $\mathcal{R}(t) = \mathcal{R}_h(t) + \mathcal{R}_u(t)$. -/
def reachSet {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (X₀ U : Set (n → ℝ)) (t : ℝ) : Set (n → ℝ) := homogReachSet A X₀ t + inputReachSet A U t

/-- Definitional unfolding of `reachSet`. -/
theorem reachSet_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (X₀ U : Set (n → ℝ)) (t : ℝ) :
    reachSet A X₀ U t = homogReachSet A X₀ t + inputReachSet A U t := by rfl

/-- At `t = 0`, `reachSet A X₀ U 0 = X₀` when `U` is nonempty. -/
@[simp] theorem reachSet_zero {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (X₀ : Set (n → ℝ)) {U : Set (n → ℝ)} (hU : U.Nonempty) :
    reachSet A X₀ U 0 = X₀ := by simp [reachSet_def, inputReachSet_zero A hU]

/-- Forward reachable tube $\mathcal{R}(S) = \bigcup_{t \in S} \mathcal{R}(t)$. -/
def reachTube {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (X₀ U : Set (n → ℝ)) (S : Set ℝ) : Set (n → ℝ) := ⋃ t ∈ S, reachSet A X₀ U t

/-- Definitional unfolding of `reachTube`. -/
theorem reachTube_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (X₀ U : Set (n → ℝ)) (S : Set ℝ) :
    reachTube A X₀ U S = ⋃ t ∈ S, reachSet A X₀ U t := by rfl

/-- Trajectory characterization of `reachSet` for $0 \le t$ and bounded $U$. -/
theorem mem_reachSet_iff_exists_ltiSolution {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (X₀ : Set (n → ℝ)) {U : Set (n → ℝ)} (hU_bdd : Bornology.IsBounded U)
    {t : ℝ} (ht : 0 ≤ t) {x : n → ℝ} :
    x ∈ reachSet A X₀ U t ↔
      ∃ x₀ ∈ X₀, ∃ v : ℝ → n → ℝ,
        Measurable v ∧ (∀ s ∈ Set.Icc 0 t, v s ∈ U) ∧ ltiSolution A x₀ v t = x := by
  rw [reachSet_def, Set.mem_add]
  constructor
  · rintro ⟨_, ⟨x₀, hx₀, rfl⟩, _, ⟨w, hw_meas, hw_mem, _, rfl⟩, rfl⟩
    refine ⟨x₀, hx₀, fun s ↦ w (t - s), hw_meas.comp (measurable_const.sub measurable_id),
      fun s hs ↦ hw_mem (t - s) ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩, ?_⟩
    rw [ltiSolution_def, Matrix.linearVariationOfConstants_def, sub_zero]
    have hrev := intervalIntegral.integral_comp_sub_left
      (fun s ↦ NormedSpace.exp (s • A) *ᵥ w s) t (a := 0) (b := t)
    rw [sub_self, sub_zero] at hrev; rw [hrev]
  · rintro ⟨x₀, hx₀, v, hv_meas, hv_mem, rfl⟩
    let w : ℝ → n → ℝ := fun s ↦ v (t - s)
    have hw_meas : Measurable w := hv_meas.comp (measurable_const.sub measurable_id)
    have hw_mem : ∀ s ∈ Set.Icc 0 t, w s ∈ U :=
      fun s hs ↦ hv_mem (t - s) ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩
    have hw_int := intervalIntegrable_mulVec_of_continuousOn ht
      (continuous_exp_smul A).continuousOn hU_bdd hw_meas hw_mem
    refine ⟨_, ⟨x₀, hx₀, rfl⟩, _, ⟨w, hw_meas, hw_mem, hw_int, rfl⟩, ?_⟩
    rw [ltiSolution_def, Matrix.linearVariationOfConstants_def, sub_zero]
    have hrev := intervalIntegral.integral_comp_sub_left
      (fun s ↦ NormedSpace.exp (s • A) *ᵥ w s) t (a := 0) (b := t)
    rw [sub_self, sub_zero] at hrev
    simpa [w] using hrev.symm

/-- `homogReachSet` is nonempty when `X₀` is nonempty. -/
theorem homogReachSet_nonempty {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    {X₀ : Set (n → ℝ)} (hX₀ : X₀.Nonempty) (t : ℝ) : (homogReachSet A X₀ t).Nonempty :=
  hX₀.image _

/-- `homogReachSet` is bounded when `X₀` is bounded. -/
theorem homogReachSet_isBounded {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    {X₀ : Set (n → ℝ)} (hX₀ : Bornology.IsBounded X₀) (t : ℝ) :
    Bornology.IsBounded (homogReachSet A X₀ t) := by
  obtain ⟨R, hR⟩ := hX₀.subset_closedBall 0
  let T := (NormedSpace.exp (t • A)).mulVecLin.toContinuousLinearMap
  refine (Metric.isBounded_closedBall (x := 0) (r := ‖T‖ * max R 0)).subset fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := hy
  have hxR : ‖x‖ ≤ max R 0 := by
    have hmem := hR hx; rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left _ _)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (T.le_opNorm x).trans (mul_le_mul_of_nonneg_left hxR (norm_nonneg T))

/-- `inputReachSet` is nonempty for `0 ≤ t` when `U` is nonempty and bounded. -/
theorem inputReachSet_nonempty {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    {U : Set (n → ℝ)} (hU : U.Nonempty) (hU_bdd : Bornology.IsBounded U) {t : ℝ}
    (ht : 0 ≤ t) : (inputReachSet A U t).Nonempty :=
  setValuedIntegral_nonempty ht (continuous_exp_smul A).continuousOn hU hU_bdd

/-- `inputReachSet` is bounded for `0 ≤ t` when `U` is bounded. -/
theorem inputReachSet_isBounded {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    {U : Set (n → ℝ)} (hU_bdd : Bornology.IsBounded U) {t : ℝ} (ht : 0 ≤ t) :
    Bornology.IsBounded (inputReachSet A U t) :=
  setValuedIntegral_isBounded ht (continuous_exp_smul A).continuousOn hU_bdd

/-- `reachSet` is nonempty for `0 ≤ t` when `X₀`, `U` are nonempty and `U` is bounded. -/
theorem reachSet_nonempty {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    {X₀ U : Set (n → ℝ)} (hX₀ : X₀.Nonempty) (hU : U.Nonempty)
    (hU_bdd : Bornology.IsBounded U) {t : ℝ} (ht : 0 ≤ t) :
    (reachSet A X₀ U t).Nonempty :=
  (homogReachSet_nonempty A hX₀ t).add (inputReachSet_nonempty A hU hU_bdd ht)

/-- `reachSet` is bounded for `0 ≤ t` when `X₀`, `U` are bounded. -/
theorem reachSet_isBounded {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    {X₀ U : Set (n → ℝ)} (hX₀ : Bornology.IsBounded X₀) (hU : Bornology.IsBounded U)
    {t : ℝ} (ht : 0 ≤ t) : Bornology.IsBounded (reachSet A X₀ U t) :=
  (homogReachSet_isBounded A hX₀ t).add (inputReachSet_isBounded A hU ht)

/-- `reachTube` over `[0, T]` (`0 ≤ T`) is nonempty when `X₀`, `U` are nonempty and `U` is
bounded. -/
theorem reachTube_Icc_nonempty {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    {X₀ U : Set (n → ℝ)} (hX₀ : X₀.Nonempty) (hU : U.Nonempty)
    (hU_bdd : Bornology.IsBounded U) {T : ℝ} (hT : 0 ≤ T) :
    (reachTube A X₀ U (Set.Icc 0 T)).Nonempty :=
  ⟨_, Set.mem_biUnion (Set.left_mem_Icc.mpr hT)
    (reachSet_nonempty A hX₀ hU hU_bdd le_rfl).some_mem⟩

/-- Submultiplicative exponential norm bound $\|\e^{t A}\| \le \e^{|t| \|A\|}$. -/
theorem inducedMatrixNorm_exp_smul_le {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (hν : ν.IsDefinite) (A : Matrix n n ℝ) (t : ℝ) :
    inducedMatrixNorm ν ν (NormedSpace.exp (t • A)) ≤
      Real.exp (|t| * inducedMatrixNorm ν ν A) := by
  open scoped Matrix.Norms.Operator in
  obtain ⟨c, C, hc, hC, hbd⟩ :=
    Seminorm.exists_pos_le_le (Seminorm.isDefinite_normSeminorm ℝ (n → ℝ)) hν
  have hnorm_bound : ∀ M : Matrix n n ℝ, inducedMatrixNorm ν ν M ≤ C * c⁻¹ * ‖M‖ := fun M ↦
    inducedMatrixNorm_le_of_mulVec_le ν ν M (by positivity) fun x ↦ by
      have h1 : ν (M *ᵥ x) ≤ C * ‖M *ᵥ x‖ := by simpa using (hbd (M *ᵥ x)).2
      have h2 : c * ‖x‖ ≤ ν x := by simpa using (hbd x).1
      calc ν (M *ᵥ x) ≤ C * (‖M‖ * ‖x‖) :=
            h1.trans (mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec M x) hC.le)
        _ = C * ‖M‖ * (c⁻¹ * (c * ‖x‖)) := by field_simp [hc.ne']
        _ ≤ C * c⁻¹ * ‖M‖ * ν x := by
            have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C * ‖M‖ * c⁻¹); linarith
  have hcont : Continuous fun M : Matrix n n ℝ ↦ inducedMatrixNorm ν ν M := by
    refine continuous_iff_continuousAt.mpr fun M₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    let K : ℝ := C * c⁻¹ + 1
    refine ⟨ε / K, div_pos hε (by positivity), fun {M} hM ↦ ?_⟩
    have h1 := inducedMatrixNorm_add_le ν hν M₀ (M - M₀)
    have h2 := inducedMatrixNorm_add_le ν hν M (M₀ - M)
    rw [add_sub_cancel] at h1 h2
    rw [show M₀ - M = -(M - M₀) by rw [neg_sub], inducedMatrixNorm_neg] at h2
    have hdiff : |inducedMatrixNorm ν ν M - inducedMatrixNorm ν ν M₀| ≤
        inducedMatrixNorm ν ν (M - M₀) := abs_le.mpr ⟨by linarith, by linarith⟩
    have hdist : ‖M - M₀‖ < ε / K := by simpa [dist_eq_norm] using hM
    calc |inducedMatrixNorm ν ν M - inducedMatrixNorm ν ν M₀|
        ≤ C * c⁻¹ * ‖M - M₀‖ := hdiff.trans (hnorm_bound _)
      _ ≤ K * ‖M - M₀‖ := by gcongr; linarith
      _ < ε := (mul_lt_mul_of_pos_left hdist (by positivity)).trans_eq
          (mul_div_cancel₀ ε (by positivity))
  let S : ℕ → Matrix n n ℝ :=
    fun N ↦ ∑ k ∈ Finset.range N, (Nat.factorial k : ℝ)⁻¹ • (t • A) ^ k
  have htend : Filter.Tendsto (fun N ↦ inducedMatrixNorm ν ν (S N)) Filter.atTop
      (nhds (inducedMatrixNorm ν ν (NormedSpace.exp (t • A)))) :=
    hcont.continuousAt.tendsto.comp
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).tendsto_sum_nat
  have hsum_le : ∀ N : ℕ, inducedMatrixNorm ν ν (S N) ≤
      ∑ k ∈ Finset.range N, (|t| * inducedMatrixNorm ν ν A) ^ k / (Nat.factorial k : ℝ) := by
    intro N; induction N with
    | zero => simp [S]
    | succ N ih =>
      dsimp [S]; rw [Finset.sum_range_succ, Finset.sum_range_succ]
      refine (inducedMatrixNorm_add_le ν hν _ _).trans (add_le_add ih ?_)
      rw [inducedMatrixNorm_smul, abs_of_nonneg (by positivity)]
      calc (Nat.factorial N : ℝ)⁻¹ * inducedMatrixNorm ν ν ((t • A) ^ N)
          ≤ (Nat.factorial N : ℝ)⁻¹ * inducedMatrixNorm ν ν (t • A) ^ N :=
            mul_le_mul_of_nonneg_left (inducedMatrixNorm_pow_le hν (t • A) N) (by positivity)
        _ = (|t| * inducedMatrixNorm ν ν A) ^ N / (Nat.factorial N : ℝ) := by
            rw [inducedMatrixNorm_smul]; ring
  exact le_of_tendsto htend (Filter.Eventually.of_forall fun N ↦
    (hsum_le N).trans (Real.sum_le_exp_of_nonneg
      (mul_nonneg (abs_nonneg t) (inducedMatrixNorm_nonneg ν ν A)) N))

/-- Norm bound for `inputReachSet`:
$\|\mathcal{R}_u(t)\| \le t \e^{t \|A\|} \|U\|$ for $0 \le t$ and nonempty bounded $U$. -/
theorem setNorm_inputReachSet_le {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (hν : ν.IsDefinite) (A : Matrix n n ℝ) {U : Set (n → ℝ)}
    (hU : U.Nonempty) (hU_bdd : Bornology.IsBounded U) {t : ℝ} (ht : 0 ≤ t) :
    setNorm ν (inputReachSet A U t) ≤
      t * Real.exp (t * inducedMatrixNorm ν ν A) * setNorm ν U := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [inputReachSet_zero A hU]
  · rw [setNorm_def]; refine csSup_le ((inputReachSet_nonempty A hU hU_bdd ht).image ν) ?_
    rintro _ ⟨_, ⟨w, _, hw_mem, hw_int, rfl⟩, rfl⟩
    let M : ℝ := Real.exp (t * inducedMatrixNorm ν ν A) * setNorm ν U
    have hball_closed : IsClosed (ν.closedBall 0 M) := by
      simpa [Seminorm.closedBall_zero_eq] using
        isClosed_le (continuous_seminorm ν) continuous_const
    have hfs : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t),
        NormedSpace.exp (s • A) *ᵥ w s ∈ ν.closedBall 0 M :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
        rw [Seminorm.mem_closedBall_zero]
        calc ν (NormedSpace.exp (s • A) *ᵥ w s)
            ≤ inducedMatrixNorm ν ν (NormedSpace.exp (s • A)) * ν (w s) :=
              apply_mulVec_le_inducedMatrixNorm ν hν _ _
          _ ≤ Real.exp (|s| * inducedMatrixNorm ν ν A) * setNorm ν U :=
              mul_le_mul (inducedMatrixNorm_exp_smul_le ν hν A s)
                (le_setNorm_of_mem hU_bdd (hw_mem s (Set.Ioc_subset_Icc_self hs)))
                (apply_nonneg ν _) (Real.exp_pos _).le
          _ ≤ M := by
              rw [abs_of_nonneg hs.1.le]
              exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_right hs.2 (inducedMatrixNorm_nonneg _ _ _)))
                (setNorm_nonneg ν U)
    have havg := (ν.convex_closedBall 0 M).set_average_mem hball_closed
      (by simp [Real.volume_Ioc, ht_pos]) measure_Ioc_lt_top.ne hfs
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp hw_int)
    rw [setAverage_eq, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht_pos.le,
      ← intervalIntegral.integral_of_le ht_pos.le, Seminorm.mem_closedBall_zero, map_smul_eq_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), inv_mul_le_iff₀ ht_pos] at havg
    exact havg.trans_eq (by ring)

/-- Equation (`eq:K`) norm bound: for $t \in [0, T]$,
$\|\mathcal{R}(t)\| \le \e^{T \|A\|} (\|X_0\| + T \|U\|)$. -/
theorem setNorm_reachSet_le {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (hν : ν.IsDefinite) (A : Matrix n n ℝ) {X₀ U : Set (n → ℝ)}
    (hX₀ : X₀.Nonempty) (hU : U.Nonempty) (hX₀_bdd : Bornology.IsBounded X₀)
    (hU_bdd : Bornology.IsBounded U) {T t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    setNorm ν (reachSet A X₀ U t) ≤
      Real.exp (T * inducedMatrixNorm ν ν A) * (setNorm ν X₀ + T * setNorm ν U) := by
  have h1 : setNorm ν (homogReachSet A X₀ t) ≤ Real.exp (T * inducedMatrixNorm ν ν A) *
      setNorm ν X₀ :=
    (setNorm_image_mulVec_le ν hν _ hX₀ hX₀_bdd).trans
      (mul_le_mul_of_nonneg_right ((inducedMatrixNorm_exp_smul_le ν hν A t).trans (by
        rw [abs_of_nonneg ht.1]; exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right ht.2 (inducedMatrixNorm_nonneg _ _ _))))
        (setNorm_nonneg ν X₀))
  have h2 : setNorm ν (inputReachSet A U t) ≤
      Real.exp (T * inducedMatrixNorm ν ν A) * (T * setNorm ν U) := by
    have hexp : Real.exp (t * inducedMatrixNorm ν ν A) ≤ Real.exp (T * inducedMatrixNorm ν ν A) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 (inducedMatrixNorm_nonneg _ _ _))
    have hT : 0 ≤ T := ht.1.trans ht.2
    calc setNorm ν (inputReachSet A U t)
        ≤ t * Real.exp (t * inducedMatrixNorm ν ν A) * setNorm ν U :=
          setNorm_inputReachSet_le ν hν A hU hU_bdd ht.1
      _ ≤ T * Real.exp (T * inducedMatrixNorm ν ν A) * setNorm ν U :=
          mul_le_mul (mul_le_mul ht.2 hexp (Real.exp_pos _).le hT) le_rfl
            (setNorm_nonneg _ _) (by positivity)
      _ = Real.exp (T * inducedMatrixNorm ν ν A) * (T * setNorm ν U) := by ring
  calc setNorm ν (reachSet A X₀ U t)
      ≤ setNorm ν (homogReachSet A X₀ t) + setNorm ν (inputReachSet A U t) :=
        setNorm_add_le (homogReachSet_nonempty A hX₀ t) (inputReachSet_nonempty A hU hU_bdd ht.1)
          (homogReachSet_isBounded A hX₀_bdd t) (inputReachSet_isBounded A hU_bdd ht.1)
    _ ≤ _ := (add_le_add h1 h2).trans_eq (by ring)

/-- `reachTube` over `[0, T]` (`0 ≤ T`) is bounded when `X₀` and `U` are bounded. -/
theorem reachTube_Icc_isBounded {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    {X₀ U : Set (n → ℝ)} (hX₀_bdd : Bornology.IsBounded X₀)
    (hU_bdd : Bornology.IsBounded U) {T : ℝ} :
    Bornology.IsBounded (reachTube A X₀ U (Set.Icc 0 T)) := by
  rcases X₀.eq_empty_or_nonempty with rfl | hX₀
  · simp [reachTube, reachSet, homogReachSet]
  rcases U.eq_empty_or_nonempty with rfl | hU
  · have htube : reachTube A X₀ ∅ (Set.Icc 0 T) = ∅ := by
      ext x; simp only [reachTube_def, Set.mem_iUnion, exists_prop, reachSet_def, Set.mem_add,
        inputReachSet_def, mem_setValuedIntegral_iff, Set.mem_empty_iff_false, iff_false,
        not_exists, not_and]
      rintro t ht _ _ _ ⟨w, _, hw_mem, _, _⟩ _; exact hw_mem 0 ⟨le_rfl, ht.1⟩
    rw [htube]; exact Bornology.isBounded_empty
  · let ν := normSeminorm ℝ (n → ℝ)
    refine (Metric.isBounded_closedBall (x := 0)
      (r := Real.exp (T * inducedMatrixNorm ν ν A) * (setNorm ν X₀ + T * setNorm ν U))).subset
      fun x hx ↦ ?_
    rw [reachTube_def, Set.mem_iUnion₂] at hx; obtain ⟨t, ht, hxt⟩ := hx
    rw [Metric.mem_closedBall, dist_zero_right, ← coe_normSeminorm ℝ (n → ℝ)]
    exact (le_setNorm_of_mem (reachSet_isBounded A hX₀_bdd hU_bdd ht.1) hxt).trans
      (setNorm_reachSet_le ν (Seminorm.isDefinite_normSeminorm ℝ _) A hX₀ hU hX₀_bdd hU_bdd ht)

end Reachability

/-! ### Remark 1 (`rem:Applications`): Falsification and backward reachability -/

section RemarkApplications

/-- **Remark 1(a) (`rem:Applications`)**: if an under-approximation $\Lambda \subseteq
\mathcal{R}([0, T])$ intersects an unsafe set $X_{\mathrm{US}}$, there exists an admissible
trajectory hitting $X_{\mathrm{US}}$ at some $t \in [0, T]$. -/
theorem falsification_of_subset_reachTube {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {X₀ U Λ X_US : Set (n → ℝ)} (hU_bdd : Bornology.IsBounded U) {T : ℝ}
    (hsub : Λ ⊆ reachTube A X₀ U (Set.Icc 0 T)) (hinter : (Λ ∩ X_US).Nonempty) :
    ∃ t ∈ Set.Icc 0 T, ∃ x₀ ∈ X₀, ∃ v : ℝ → n → ℝ,
      Measurable v ∧ (∀ s ∈ Set.Icc 0 t, v s ∈ U) ∧ ltiSolution A x₀ v t ∈ X_US := by
  obtain ⟨x, hxΛ, hxUS⟩ := hinter
  have hx_tube := hsub hxΛ; rw [reachTube_def, Set.mem_iUnion₂] at hx_tube
  obtain ⟨t, ht, hxt⟩ := hx_tube
  obtain ⟨x₀, hx₀, v, hv_meas, hv_mem, rfl⟩ :=
    (mem_reachSet_iff_exists_ltiSolution A X₀ hU_bdd ht.1).mp hxt
  exact ⟨t, ht, x₀, hx₀, v, hv_meas, hv_mem, hxUS⟩

/-- Backward reachable set $\mathcal{R}_{\mathrm{bw}}(X_{\mathrm{target}}, T) :=
\e^{T (-A)} X_{\mathrm{target}} + \e^{T (-A)} (-\mathcal{R}_u(T))$. -/
def backwardReachSet {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (U X_target : Set (n → ℝ)) (T : ℝ) : Set (n → ℝ) :=
  (NormedSpace.exp (T • (-A))).mulVec '' X_target +
    (NormedSpace.exp (T • (-A))).mulVec '' (-inputReachSet A U T)

/-- Definitional unfolding of `backwardReachSet`. -/
theorem backwardReachSet_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (U X_target : Set (n → ℝ)) (T : ℝ) :
    backwardReachSet A U X_target T =
      (NormedSpace.exp (T • (-A))).mulVec '' X_target +
        (NormedSpace.exp (T • (-A))).mulVec '' (-inputReachSet A U T) := by rfl

/-- **Remark 1(b) (`rem:Applications`)**: any $x_0 \in \mathcal{R}_{\mathrm{bw}}
(X_{\mathrm{target}}, T)$ admits a measurable control $v : [0, T] \to U$ steering $x_0$ into
$X_{\mathrm{target}}$ at time $T$. -/
theorem exists_ltiSolution_mem_of_mem_backwardReachSet {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (U X_target : Set (n → ℝ)) (T : ℝ) {x₀ : n → ℝ}
    (hx₀ : x₀ ∈ backwardReachSet A U X_target T) :
    ∃ v : ℝ → n → ℝ, Measurable v ∧ (∀ s ∈ Set.Icc 0 T, v s ∈ U) ∧
      ltiSolution A x₀ v T ∈ X_target := by
  rw [backwardReachSet_def, Set.mem_add] at hx₀
  obtain ⟨_, ⟨x_f, hx_f, rfl⟩, _, ⟨ny, hy, rfl⟩, hx₀_eq⟩ := hx₀
  rw [Set.mem_neg, inputReachSet_def, mem_setValuedIntegral_iff] at hy
  obtain ⟨w, hw_meas, hw_mem, _, hy_eq⟩ := hy
  refine ⟨fun s ↦ w (T - s), hw_meas.comp (measurable_const.sub measurable_id),
    fun s hs ↦ hw_mem (T - s) ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩, ?_⟩
  rw [ltiSolution_def, Matrix.linearVariationOfConstants_def, sub_zero]
  have h1 : NormedSpace.exp (T • A) *ᵥ x₀ = x_f - (-ny) := by
    rw [← hx₀_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, smul_neg,
      ← neg_smul, exp_smul_mul_exp_neg_smul, Matrix.one_mulVec, Matrix.one_mulVec]; abel
  have hrev := intervalIntegral.integral_comp_sub_left
    (fun s ↦ NormedSpace.exp (s • A) *ᵥ w s) T (a := 0) (b := T)
  rw [sub_self, sub_zero] at hrev
  rw [h1, hrev, ← hy_eq, sub_add_cancel]
  exact hx_f

end RemarkApplications

/-! ### Lemma 5 (`lem:TheoreticalRecursiveRelation`) -/

section TheoreticalRecursiveRelation

/-- Sequence $S_i^N$ in Lemma 5: $S_0^N = X_0$, $S_i^N = \e^{\tau A} S_{i-1}^N$. -/
def exactSeqS {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (X₀ : Set (n → ℝ)) (τ : ℝ) : ℕ → Set (n → ℝ)
  | 0 => X₀
  | i + 1 => (NormedSpace.exp (τ • A)).mulVec '' exactSeqS A X₀ τ i

/-- Base case `exactSeqS A X₀ τ 0 = X₀`. -/
@[simp] theorem exactSeqS_zero {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (X₀ : Set (n → ℝ)) (τ : ℝ) : exactSeqS A X₀ τ 0 = X₀ := by rfl

/-- Step case `exactSeqS A X₀ τ (i + 1) = exp(τ A) '' exactSeqS A X₀ τ i`. -/
@[simp] theorem exactSeqS_succ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (X₀ : Set (n → ℝ)) (τ : ℝ) (i : ℕ) :
    exactSeqS A X₀ τ (i + 1) = (NormedSpace.exp (τ • A)).mulVec '' exactSeqS A X₀ τ i := by rfl

/-- Sequence $V_i^N$ in Lemma 5: $V_0^N = \mathcal{R}_u(\tau)$,
$V_i^N = \e^{\tau A} V_{i-1}^N$. -/
def exactSeqV {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (U : Set (n → ℝ)) (τ : ℝ) : ℕ → Set (n → ℝ)
  | 0 => inputReachSet A U τ
  | i + 1 => (NormedSpace.exp (τ • A)).mulVec '' exactSeqV A U τ i

/-- Base case `exactSeqV A U τ 0 = inputReachSet A U τ`. -/
@[simp] theorem exactSeqV_zero {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (U : Set (n → ℝ)) (τ : ℝ) : exactSeqV A U τ 0 = inputReachSet A U τ := by rfl

/-- Step case `exactSeqV A U τ (i + 1) = exp(τ A) '' exactSeqV A U τ i`. -/
@[simp] theorem exactSeqV_succ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (U : Set (n → ℝ)) (τ : ℝ) (i : ℕ) :
    exactSeqV A U τ (i + 1) = (NormedSpace.exp (τ • A)).mulVec '' exactSeqV A U τ i := by rfl

/-- Sequence $W_i^N$ in Lemma 5: $W_0^N = \{0\}$, $W_i^N = W_{i-1}^N + V_{i-1}^N$. -/
def exactSeqW {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (U : Set (n → ℝ)) (τ : ℝ) : ℕ → Set (n → ℝ)
  | 0 => {0}
  | i + 1 => exactSeqW A U τ i + exactSeqV A U τ i

/-- Base case `exactSeqW A U τ 0 = {0}`. -/
@[simp] theorem exactSeqW_zero {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (U : Set (n → ℝ)) (τ : ℝ) : exactSeqW A U τ 0 = {0} := by rfl

/-- Step case `exactSeqW A U τ (i + 1) = exactSeqW A U τ i + exactSeqV A U τ i`. -/
@[simp] theorem exactSeqW_succ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (U : Set (n → ℝ)) (τ : ℝ) (i : ℕ) :
    exactSeqW A U τ (i + 1) = exactSeqW A U τ i + exactSeqV A U τ i := by rfl

/-- Sequence $\Gamma_i^N = S_i^N + W_i^N$ in Lemma 5. -/
def exactSeqGamma {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (X₀ U : Set (n → ℝ)) (τ : ℝ) (i : ℕ) : Set (n → ℝ) :=
  exactSeqS A X₀ τ i + exactSeqW A U τ i

/-- Definitional unfolding of `exactSeqGamma`. -/
theorem exactSeqGamma_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (X₀ U : Set (n → ℝ)) (τ : ℝ) (i : ℕ) :
    exactSeqGamma A X₀ U τ i = exactSeqS A X₀ τ i + exactSeqW A U τ i := by rfl

/-- **Lemma 5 (homogeneous part)**: $S_i^N = \mathcal{R}_h(i \tau)$. -/
theorem exactSeqS_eq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (X₀ : Set (n → ℝ)) (τ : ℝ) (i : ℕ) :
    exactSeqS A X₀ τ i = homogReachSet A X₀ (i * τ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [exactSeqS_succ, ih, homogReachSet_def, homogReachSet_def, Set.image_image]
    ext y; simp only [Set.mem_image, Matrix.mulVec_mulVec, ← exp_smul_add_mul]
    congr! 2; push_cast; ring_nf

/-- **Lemma 5 (step-input part)**: $V_i^N = \e^{i \tau A} \mathcal{R}_u(\tau)$. -/
theorem exactSeqV_eq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (U : Set (n → ℝ)) (τ : ℝ) (i : ℕ) :
    exactSeqV A U τ i = (NormedSpace.exp (((i : ℝ) * τ) • A)).mulVec '' inputReachSet A U τ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [exactSeqV_succ, ih, Set.image_image]
    ext y; simp only [Set.mem_image, Matrix.mulVec_mulVec, ← exp_smul_add_mul]
    congr! 2; push_cast; ring_nf

/-- **Lemma 5 (input part)**: $W_i^N = \mathcal{R}_u(i \tau)$ for $\tau \ge 0$ and nonempty
bounded $U$. -/
theorem exactSeqW_eq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    {U : Set (n → ℝ)} (hU : U.Nonempty) (hU_bdd : Bornology.IsBounded U) {τ : ℝ}
    (hτ : 0 ≤ τ) (i : ℕ) :
    exactSeqW A U τ i = inputReachSet A U (i * τ) := by
  induction i with
  | zero => simp [inputReachSet_zero A hU]
  | succ i ih =>
    rw [exactSeqW_succ, ih, exactSeqV_eq, inputReachSet_def, inputReachSet_def,
      setValuedIntegral_exp_shift, zero_add, ← setValuedIntegral_add_adjacent
      (mul_nonneg (Nat.cast_nonneg i) hτ) (by nlinarith)
      (continuous_exp_smul A).continuousOn hU_bdd]
    congr 2; push_cast; ring

/-- **Lemma 5 (total reachable set)**: $\Gamma_i^N = \mathcal{R}(i \tau)$ for $\tau \ge 0$ and
nonempty bounded $U$. -/
theorem exactSeqGamma_eq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (X₀ : Set (n → ℝ)) {U : Set (n → ℝ)} (hU : U.Nonempty) (hU_bdd : Bornology.IsBounded U)
    {τ : ℝ} (hτ : 0 ≤ τ) (i : ℕ) :
    exactSeqGamma A X₀ U τ i = reachSet A X₀ U (i * τ) := by
  rw [exactSeqGamma_def, exactSeqS_eq, exactSeqW_eq A hU hU_bdd hτ i, reachSet_def]

/-- **Lemma 5 (tube inclusion)**: $\bigcup_{i=0}^N \Gamma_i^N \subseteq \mathcal{R}([0, T])$ for
$T \ge 0$, $N > 0$, $\tau = T / N$. -/
theorem iUnion_exactSeqGamma_subset_reachTube {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (X₀ : Set (n → ℝ)) {U : Set (n → ℝ)} (hU : U.Nonempty)
    (hU_bdd : Bornology.IsBounded U) {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 0 < N) :
    (⋃ i ≤ N, exactSeqGamma A X₀ U (T / N) i) ⊆ reachTube A X₀ U (Set.Icc 0 T) := by
  have hτ : 0 ≤ T / N := div_nonneg hT (Nat.cast_nonneg N)
  intro x hx; rw [Set.mem_iUnion₂] at hx; obtain ⟨i, hi, hxi⟩ := hx
  rw [exactSeqGamma_eq A X₀ hU hU_bdd hτ i] at hxi; rw [reachTube_def, Set.mem_iUnion₂]
  have hmem : (i : ℝ) * (T / N) ∈ Set.Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg i) hτ,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hτ).trans_eq
      (mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne'))⟩
  exact ⟨(i : ℝ) * (T / N), hmem, hxi⟩

end TheoreticalRecursiveRelation

/-! ### Lemma 10' (`lem:SemiGroup`) -/

section Semigroup

/-- **Lemma 10' (`lem:SemiGroup`)**: for $0 \le a \le b$ and bounded $U$,
$\mathcal{R}(b) = \e^{(b - a) A} \mathcal{R}(a) + \mathcal{R}_u(b - a)$. -/
theorem reachSet_semigroup {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (X₀ : Set (n → ℝ)) {U : Set (n → ℝ)} (hU_bdd : Bornology.IsBounded U)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    reachSet A X₀ U b =
      (NormedSpace.exp ((b - a) • A)).mulVec '' reachSet A X₀ U a +
        inputReachSet A U (b - a) := by
  have himage_add : ∀ (M : Matrix n n ℝ) (S₁ S₂ : Set (n → ℝ)),
      M.mulVec '' (S₁ + S₂) = M.mulVec '' S₁ + M.mulVec '' S₂ := fun M S₁ S₂ ↦ by
    ext y; simp only [Set.mem_image, Set.mem_add]
    constructor
    · rintro ⟨_, ⟨x₁, hx₁, x₂, hx₂, rfl⟩, rfl⟩
      exact ⟨M *ᵥ x₁, ⟨x₁, hx₁, rfl⟩, M *ᵥ x₂, ⟨x₂, hx₂, rfl⟩, (Matrix.mulVec_add M x₁ x₂).symm⟩
    · rintro ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩
      exact ⟨x₁ + x₂, ⟨x₁, hx₁, x₂, hx₂, rfl⟩, Matrix.mulVec_add M x₁ x₂⟩
  have hhom : (NormedSpace.exp ((b - a) • A)).mulVec '' homogReachSet A X₀ a =
      homogReachSet A X₀ b := by
    rw [homogReachSet_def, homogReachSet_def, Set.image_image]
    ext y; simp only [Set.mem_image, Matrix.mulVec_mulVec, ← exp_smul_add_mul, sub_add_cancel]
  have hinp : (NormedSpace.exp ((b - a) • A)).mulVec '' inputReachSet A U a +
      inputReachSet A U (b - a) = inputReachSet A U b := by
    rw [inputReachSet_def, setValuedIntegral_exp_shift, zero_add, add_sub_cancel, add_comm,
      inputReachSet_def, ← setValuedIntegral_add_adjacent (sub_nonneg.mpr hab)
      (sub_le_self b ha) (continuous_exp_smul A).continuousOn hU_bdd]; rfl
  rw [reachSet_def, reachSet_def, himage_add, hhom, add_assoc, hinp]

end Semigroup

/-! ### Section V: Zonotopes -/

section Zonotopes

/-- The $p$-dimensional closed unit $\ell^\infty$ ball $\mathbf{B}_p^\infty$. -/
def linftyBall (p : ℕ) : Set (Fin p → ℝ) := (normSeminorm ℝ (Fin p → ℝ)).closedBall 0 1

/-- Definitional unfolding of `linftyBall`. -/
theorem linftyBall_def (p : ℕ) :
    linftyBall p = (normSeminorm ℝ (Fin p → ℝ)).closedBall 0 1 := by rfl

/-- Membership characterization for `linftyBall`. -/
@[simp] theorem mem_linftyBall_iff {p : ℕ} {b : Fin p → ℝ} :
    b ∈ linftyBall p ↔ ∀ j : Fin p, |b j| ≤ 1 := by
  rw [linftyBall_def, Seminorm.mem_closedBall_zero, coe_normSeminorm,
    pi_norm_le_iff_of_nonneg zero_le_one]; simp [Real.norm_eq_abs]

/-- Centered zonotope $\mathcal{Z}(c, G) = c + G \mathbf{B}_p^\infty$. -/
def zonotopeSet {n : Type*} {p : ℕ} (c : n → ℝ) (G : Matrix n (Fin p) ℝ) : Set (n → ℝ) :=
  c +ᵥ (G.mulVec '' linftyBall p)

/-- Definitional unfolding of `zonotopeSet`. -/
theorem zonotopeSet_def {n : Type*} {p : ℕ} (c : n → ℝ) (G : Matrix n (Fin p) ℝ) :
    zonotopeSet c G = c +ᵥ (G.mulVec '' linftyBall p) := by rfl

/-- Membership characterization for `zonotopeSet`. -/
@[simp] theorem mem_zonotopeSet_iff {n : Type*} {p : ℕ} {c : n → ℝ} {G : Matrix n (Fin p) ℝ}
    {x : n → ℝ} :
    x ∈ zonotopeSet c G ↔ ∃ b : Fin p → ℝ, (∀ j : Fin p, |b j| ≤ 1) ∧ c + G *ᵥ b = x := by
  rw [zonotopeSet_def, Set.mem_vadd_set]; simp [vadd_eq_add]

/-- Bridge between `zonotopeSet` and `Convex.zonotope`. -/
theorem zonotopeSet_eq_vadd_convex_zonotope {n : Type*} {p : ℕ} (c : n → ℝ)
    (G : Matrix n (Fin p) ℝ) :
    zonotopeSet c G =
      (c - ∑ j : Fin p, G.col j) +ᵥ Convex.zonotope Finset.univ (fun j ↦ (2 : ℝ) • G.col j) := by
  have hmulVec_sum : ∀ b : Fin p → ℝ, G *ᵥ b = ∑ j : Fin p, b j • G.col j := fun b ↦ by
    ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
  ext x; rw [mem_zonotopeSet_iff, Set.mem_vadd_set]
  simp only [Convex.mem_zonotope_iff, Finset.mem_univ, forall_true_left, vadd_eq_add]
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨_, ⟨fun j ↦ (b j + 1) / 2, fun j ↦ ?_, rfl⟩, ?_⟩
    · obtain ⟨h1, h2⟩ := abs_le.mp (hb j); exact ⟨by linarith, by linarith⟩
    · rw [hmulVec_sum]
      have hsum : ∑ j : Fin p, ((b j + 1) / 2) • ((2 : ℝ) • G.col j) =
          (∑ j : Fin p, b j • G.col j) + ∑ j : Fin p, G.col j := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul, show (b j + 1) / 2 * 2 = b j + 1 by ring, add_smul, one_smul]
      rw [hsum]; abel
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨fun j ↦ 2 * a j - 1, fun j ↦ abs_le.mpr ?_, ?_⟩
    · obtain ⟨h0, h1⟩ := ha j; exact ⟨by linarith, by linarith⟩
    · rw [hmulVec_sum]
      have hsum : ∑ j : Fin p, (2 * a j - 1) • G.col j =
          (∑ j : Fin p, a j • ((2 : ℝ) • G.col j)) - ∑ j : Fin p, G.col j := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sub_smul, one_smul, smul_smul, mul_comm (a j) 2]
      rw [hsum]; abel

/-- Linear image of a zonotope: $L \mathcal{Z}(c, G) = \mathcal{Z}(L c, L G)$. -/
theorem image_mulVec_zonotopeSet {m n : Type*} [Fintype n] {p : ℕ} (L : Matrix m n ℝ)
    (c : n → ℝ) (G : Matrix n (Fin p) ℝ) :
    L.mulVec '' zonotopeSet c G = zonotopeSet (L *ᵥ c) (L * G) := by
  ext y; simp only [Set.mem_image, mem_zonotopeSet_iff]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨b, hb, by rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨c + G *ᵥ b, ⟨b, hb, rfl⟩, by rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]⟩

/-- Minkowski sum of zonotopes: $\mathcal{Z}(c_1, G_1) + \mathcal{Z}(c_2, G_2) =
\mathcal{Z}(c_1 + c_2, [G_1, G_2])$. -/
theorem zonotopeSet_add_zonotopeSet {n : Type*} {p₁ p₂ : ℕ} (c₁ c₂ : n → ℝ)
    (G₁ : Matrix n (Fin p₁) ℝ) (G₂ : Matrix n (Fin p₂) ℝ) :
    zonotopeSet c₁ G₁ + zonotopeSet c₂ G₂ =
      zonotopeSet (c₁ + c₂) (Matrix.of fun i k ↦ (finSumFinEquiv.symm k).elim (G₁ i) (G₂ i)) := by
  let G : Matrix n (Fin (p₁ + p₂)) ℝ :=
    Matrix.of fun i k ↦ (finSumFinEquiv.symm k).elim (G₁ i) (G₂ i)
  have hG_mulVec : ∀ b : Fin (p₁ + p₂) → ℝ,
      G *ᵥ b = G₁ *ᵥ (fun j₁ ↦ b (finSumFinEquiv (Sum.inl j₁))) +
        G₂ *ᵥ (fun j₂ ↦ b (finSumFinEquiv (Sum.inr j₂))) := fun b ↦ by
    ext i; simp only [G, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [← finSumFinEquiv.sum_comp]; simp [Fintype.sum_sum_type]
  ext x; simp only [Set.mem_add, mem_zonotopeSet_iff]
  constructor
  · rintro ⟨_, ⟨b₁, hb₁, rfl⟩, _, ⟨b₂, hb₂, rfl⟩, rfl⟩
    let b : Fin (p₁ + p₂) → ℝ := fun k ↦ (finSumFinEquiv.symm k).elim b₁ b₂
    refine ⟨b, fun k ↦ ?_, ?_⟩
    · rcases h : finSumFinEquiv.symm k with j₁ | j₂ <;> simp [b, h, hb₁, hb₂]
    · rw [hG_mulVec]; simp only [b, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]; abel
  · rintro ⟨b, hb, rfl⟩
    refine ⟨c₁ + G₁ *ᵥ (fun j₁ ↦ b (finSumFinEquiv (Sum.inl j₁))),
      ⟨fun j₁ ↦ b (finSumFinEquiv (Sum.inl j₁)), fun j₁ ↦ hb _, rfl⟩,
      c₂ + G₂ *ᵥ (fun j₂ ↦ b (finSumFinEquiv (Sum.inr j₂))),
      ⟨fun j₂ ↦ b (finSumFinEquiv (Sum.inr j₂)), fun j₂ ↦ hb _, rfl⟩, ?_⟩
    rw [hG_mulVec]; abel

end Zonotopes

/-! ### Section VI-A: 2-D Double Integrator reachable set -/

section DoubleIntegrator

/-- System matrix $A = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$ of the Section VI-A 2-D
double integrator. -/
def doubleIntegratorA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

/-- Definitional unfolding of `doubleIntegratorA`. -/
theorem doubleIntegratorA_def : doubleIntegratorA = !![0, 0; 1, 0] := by rfl

/-- Initial set $X_0 = \{(0, 0)^\top\}$ of the Section VI-A 2-D double integrator. -/
def doubleIntegratorX0 : Set (Fin 2 → ℝ) := {0}

/-- Definitional unfolding of `doubleIntegratorX0`. -/
theorem doubleIntegratorX0_def : doubleIntegratorX0 = ({0} : Set (Fin 2 → ℝ)) := by rfl

/-- Input set $U = [0, 1] \times [0, 1]$ of the Section VI-A 2-D double integrator. -/
def doubleIntegratorU : Set (Fin 2 → ℝ) :=
  {u : Fin 2 → ℝ | u 0 ∈ Set.Icc 0 1 ∧ u 1 ∈ Set.Icc 0 1}

/-- Definitional unfolding of `doubleIntegratorU`. -/
theorem doubleIntegratorU_def :
    doubleIntegratorU = {u : Fin 2 → ℝ | u 0 ∈ Set.Icc 0 1 ∧ u 1 ∈ Set.Icc 0 1} := by rfl

private lemma exp_smul_doubleIntegratorA (s : ℝ) :
    NormedSpace.exp (s • doubleIntegratorA) = !![1, 0; s, 1] := by
  have hA2 : doubleIntegratorA ^ 2 = 0 := by
    rw [sq, doubleIntegratorA_def]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hexp : NormedSpace.exp (s • doubleIntegratorA) =
      ∑ k ∈ Finset.range 2, (Nat.factorial k : ℝ)⁻¹ • (s • doubleIntegratorA) ^ k := by
    open scoped Matrix.Norms.Operator in
    rw [NormedSpace.exp_eq_tsum ℝ]; refine tsum_eq_sum fun k hk ↦ ?_
    have hk2 : 2 ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
    rw [smul_pow, ← Nat.sub_add_cancel hk2, pow_add doubleIntegratorA (k - 2) 2, hA2,
      mul_zero, smul_zero, smul_zero]
  rw [hexp, Finset.sum_range_succ, Finset.sum_range_one]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [doubleIntegratorA_def]

private lemma interval_chi_props {a : ℝ} (ha : a ∈ Set.Icc 0 1) :
    let χ : ℝ → ℝ := fun s ↦ if a ≤ s then 1 else 0
    Measurable χ ∧ IntervalIntegrable χ volume 0 1 ∧
      IntervalIntegrable (fun s ↦ s * χ s) volume 0 1 ∧
      (∫ s in (0 : ℝ)..1, χ s) = 1 - a ∧
      (∫ s in (0 : ℝ)..1, s * χ s) = (1 - a ^ 2) / 2 := by
  intro χ
  have hχ_m : Measurable χ := Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hsχ_m : Measurable (fun s ↦ s * χ s) := measurable_id.mul hχ_m
  have hb1 : ∀ s ∈ Set.Icc 0 1, |χ s| ≤ 1 := fun s _ ↦ by dsimp [χ]; split_ifs <;> norm_num
  have hb2 : ∀ s ∈ Set.Icc 0 1, |s * χ s| ≤ 1 := fun s hs ↦ by
    dsimp [χ]; split_ifs <;> simp [abs_of_nonneg hs.1, hs.2]
  have hae1 : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 a → χ s = 0 := by
    rw [Set.uIoc_of_le ha.1]
    filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬s ≠ a} = 0)] with s hsne hs
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (lt_of_le_of_ne hs.2 hsne))
  have hae2 : ∀ s ∈ Set.uIoc a 1, χ s = 1 := fun s hs ↦ by
    rw [Set.uIoc_of_le ha.2] at hs; exact ite_eq_left_iff.mpr fun h ↦ absurd hs.1.le h
  have hi1 := intervalIntegrable_real_of_measurable_bounded (C := 1) ha.1 hχ_m
    (fun s hs ↦ hb1 s ⟨hs.1, hs.2.trans ha.2⟩)
  have hi2 := intervalIntegrable_real_of_measurable_bounded (C := 1) ha.2 hχ_m
    (fun s hs ↦ hb1 s ⟨ha.1.trans hs.1, hs.2⟩)
  have his1 := intervalIntegrable_real_of_measurable_bounded (C := 1) ha.1 hsχ_m
    (fun s hs ↦ hb2 s ⟨hs.1, hs.2.trans ha.2⟩)
  have his2 := intervalIntegrable_real_of_measurable_bounded (C := 1) ha.2 hsχ_m
    (fun s hs ↦ hb2 s ⟨ha.1.trans hs.1, hs.2⟩)
  have hs_id : (∫ s in (0 : ℝ)..a, s * χ s) = 0 := by
    rw [intervalIntegral.integral_congr_ae (f := fun s ↦ s * χ s) (g := fun _ ↦ (0 : ℝ))
      (by filter_upwards [hae1] with s hs h; simp [hs h])]; simp
  have hs_id2 : (∫ s in a..1, s * χ s) = ∫ s in a..1, s :=
    intervalIntegral.integral_congr_ae (f := fun s ↦ s * χ s) (g := fun s ↦ s)
      (Filter.Eventually.of_forall fun s hs ↦ by simp [hae2 s hs])
  refine ⟨hχ_m, intervalIntegrable_real_of_measurable_bounded (C := 1) zero_le_one hχ_m hb1,
    intervalIntegrable_real_of_measurable_bounded (C := 1) zero_le_one hsχ_m hb2, ?_, ?_⟩
  · rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_congr_ae hae1,
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hae2)]; simp
  · rw [← intervalIntegral.integral_add_adjacent_intervals his1 his2, hs_id, hs_id2, zero_add,
      integral_id]; ring

private lemma interval_phi_props {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    let φ : ℝ → ℝ := fun s ↦ 1 - (if x ≤ s then 1 else 0)
    Measurable φ ∧ IntervalIntegrable φ volume 0 1 ∧
      IntervalIntegrable (fun s ↦ s * φ s) volume 0 1 ∧
      (∫ s in (0 : ℝ)..1, φ s) = x ∧ (∫ s in (0 : ℝ)..1, s * φ s) = x ^ 2 / 2 := by
  intro φ; obtain ⟨hm, hi, hsi, h1, h2⟩ := interval_chi_props hx
  have hid : IntervalIntegrable (fun s : ℝ ↦ s) volume 0 1 := continuous_id.intervalIntegrable 0 1
  refine ⟨measurable_const.sub hm, intervalIntegrable_const.sub hi, ?_, ?_, ?_⟩
  · have hsub : (fun s ↦ s * φ s) = fun s ↦ s - s * (if x ≤ s then 1 else 0) := by
      ext s; dsimp [φ]; ring
    rw [hsub]; exact hid.sub hsi
  · dsimp [φ]; rw [intervalIntegral.integral_sub intervalIntegrable_const hi, h1]; simp
  · have hsub : (fun s ↦ s * φ s) = fun s ↦ s - s * (if x ≤ s then 1 else 0) := by
      ext s; dsimp [φ]; ring
    rw [hsub, intervalIntegral.integral_sub hid hsi, h2, integral_id]; ring

/-- **Section VI-A closed-form reachable set** for the 2-D double integrator:
$\mathcal{R}(1) = \{ (x, y)^\top \in \mathbb{R}^2 \mid x \in [0, 1],\, x^2 / 2 \le y \le
x - x^2 / 2 + 1 \}$. -/
theorem doubleIntegratorReachSet_eq :
    reachSet doubleIntegratorA doubleIntegratorX0 doubleIntegratorU 1 =
      {p : Fin 2 → ℝ | p 0 ∈ Set.Icc 0 1 ∧ p 0 ^ 2 / 2 ≤ p 1 ∧ p 1 ≤ p 0 - p 0 ^ 2 / 2 + 1} := by
  have hreach_eq : reachSet doubleIntegratorA doubleIntegratorX0 doubleIntegratorU 1 =
      inputReachSet doubleIntegratorA doubleIntegratorU 1 := by
    rw [reachSet_def, homogReachSet_def, doubleIntegratorX0_def]
    simp [Set.image_singleton, Matrix.mulVec_zero]
  have hexp_mulVec : ∀ (w : ℝ → Fin 2 → ℝ) (s : ℝ),
      (NormedSpace.exp (s • doubleIntegratorA) *ᵥ w s) 0 = w s 0 ∧
      (NormedSpace.exp (s • doubleIntegratorA) *ᵥ w s) 1 = s * w s 0 + w s 1 := fun w s ↦ by
    simp [exp_smul_doubleIntegratorA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  let L₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let L₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have hL₀ : ∀ v : Fin 2 → ℝ, L₀ v = v 0 := ContinuousLinearMap.proj_apply (R := ℝ) 0
  have hL₁ : ∀ v : Fin 2 → ℝ, L₁ v = v 1 := ContinuousLinearMap.proj_apply (R := ℝ) 1
  rw [hreach_eq]; ext p; rw [inputReachSet_def, mem_setValuedIntegral_iff]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw_meas, hw_mem, hw_int, rfl⟩
    have h0_int : IntervalIntegrable (fun s ↦ w s 0) volume 0 1 :=
      IntervalIntegrable.congr (fun s _ ↦ by rw [hL₀, (hexp_mulVec w s).1])
        ⟨L₀.integrable_comp hw_int.1, L₀.integrable_comp hw_int.2⟩
    have hw1_int : IntervalIntegrable (fun s ↦ w s 1) volume 0 1 :=
      intervalIntegrable_real_of_measurable_bounded (C := 1) zero_le_one
        ((measurable_pi_apply (1 : Fin 2)).comp hw_meas) fun s hs ↦ by
          rw [abs_of_nonneg (hw_mem s hs).2.1]; exact (hw_mem s hs).2.2
    have h1_int : IntervalIntegrable (fun s ↦ s * w s 0 + w s 1) volume 0 1 :=
      IntervalIntegrable.congr (fun s _ ↦ by rw [hL₁, (hexp_mulVec w s).2])
        ⟨L₁.integrable_comp hw_int.1, L₁.integrable_comp hw_int.2⟩
    have hsw0_int : IntervalIntegrable (fun s ↦ s * w s 0) volume 0 1 := by
      simpa using h1_int.sub hw1_int
    have hp0 : (∫ s in (0 : ℝ)..1, NormedSpace.exp (s • doubleIntegratorA) *ᵥ w s) 0 =
        ∫ s in (0 : ℝ)..1, w s 0 := (hL₀ _).symm.trans <| by
      rw [← L₀.intervalIntegral_comp_comm hw_int]
      exact intervalIntegral.integral_congr fun s _ ↦ by rw [hL₀, (hexp_mulVec w s).1]
    have hp1 : (∫ s in (0 : ℝ)..1, NormedSpace.exp (s • doubleIntegratorA) *ᵥ w s) 1 =
        (∫ s in (0 : ℝ)..1, s * w s 0) + ∫ s in (0 : ℝ)..1, w s 1 := (hL₁ _).symm.trans <| by
      rw [← L₁.intervalIntegral_comp_comm hw_int,
        ← intervalIntegral.integral_add hsw0_int hw1_int]
      exact intervalIntegral.integral_congr fun s _ ↦ by rw [hL₁, (hexp_mulVec w s).2]
    set x : ℝ := ∫ s in (0 : ℝ)..1, w s 0
    have hx_mem : x ∈ Set.Icc 0 1 :=
      ⟨intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ (hw_mem s hs).1.1, by
        simpa using intervalIntegral.integral_mono_on zero_le_one h0_int intervalIntegrable_const
          fun s hs ↦ (hw_mem s hs).1.2⟩
    have hy2_ge : 0 ≤ ∫ s in (0 : ℝ)..1, w s 1 :=
      intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ (hw_mem s hs).2.1
    have hy2_le : (∫ s in (0 : ℝ)..1, w s 1) ≤ 1 := by
      simpa using intervalIntegral.integral_mono_on zero_le_one hw1_int intervalIntegrable_const
        fun s hs ↦ (hw_mem s hs).2.2
    obtain ⟨_, hφ_i, hsφ_i, hφ_1, hφ_2⟩ := interval_phi_props hx_mem
    obtain ⟨_, hψ_i, hsψ_i, hψ_1, hψ_2⟩ :=
      interval_chi_props ⟨sub_nonneg.mpr hx_mem.2, sub_le_self 1 hx_mem.1⟩
    let φ : ℝ → ℝ := fun s ↦ 1 - (if x ≤ s then 1 else 0)
    let ψ : ℝ → ℝ := fun s ↦ if 1 - x ≤ s then 1 else 0
    have hlow_int : 0 ≤ ∫ s in (0 : ℝ)..1, (s - x) * (w s 0 - φ s) :=
      intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ by
        dsimp [φ]; split_ifs with hsx
        · exact mul_nonneg (sub_nonneg.mpr hsx) (by linarith [(hw_mem s hs).1.1])
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (not_le.mp hsx).le)
            (by linarith [(hw_mem s hs).1.2])
    have hupp_neg : 0 ≤ ∫ s in (0 : ℝ)..1, -((s - (1 - x)) * (w s 0 - ψ s)) :=
      intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ neg_nonneg.mpr <| by
        dsimp [ψ]; split_ifs with hsx
        · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hsx)
            (by linarith [(hw_mem s hs).1.2])
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_le.mp hsx).le)
            (by linarith [(hw_mem s hs).1.1])
    have hupp_int : (∫ s in (0 : ℝ)..1, (s - (1 - x)) * (w s 0 - ψ s)) ≤ 0 := by
      rw [intervalIntegral.integral_neg] at hupp_neg; linarith
    have hlow_eq : (∫ s in (0 : ℝ)..1, (s - x) * (w s 0 - φ s)) =
        (∫ s in (0 : ℝ)..1, s * w s 0) - x ^ 2 / 2 := by
      have hdec : (fun s ↦ (s - x) * (w s 0 - φ s)) =
          fun s ↦ s * w s 0 - x * w s 0 - (s * φ s - x * φ s) := by ext s; ring
      rw [hdec, intervalIntegral.integral_sub (hsw0_int.sub (h0_int.const_mul x))
        (hsφ_i.sub (hφ_i.const_mul x)),
        intervalIntegral.integral_sub hsw0_int (h0_int.const_mul x),
        intervalIntegral.integral_sub hsφ_i (hφ_i.const_mul x),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hφ_1, hφ_2,
        show (∫ s in (0 : ℝ)..1, w s 0) = x from rfl]; ring
    have hupp_eq : (∫ s in (0 : ℝ)..1, (s - (1 - x)) * (w s 0 - ψ s)) =
        (∫ s in (0 : ℝ)..1, s * w s 0) - (x - x ^ 2 / 2) := by
      have hdec : (fun s ↦ (s - (1 - x)) * (w s 0 - ψ s)) =
          fun s ↦ s * w s 0 - (1 - x) * w s 0 - (s * ψ s - (1 - x) * ψ s) := by ext s; ring
      rw [hdec, intervalIntegral.integral_sub (hsw0_int.sub (h0_int.const_mul _))
        (hsψ_i.sub (hψ_i.const_mul _)),
        intervalIntegral.integral_sub hsw0_int (h0_int.const_mul _),
        intervalIntegral.integral_sub hsψ_i (hψ_i.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hψ_1, hψ_2,
        show (∫ s in (0 : ℝ)..1, w s 0) = x from rfl]; ring
    rw [hp0, hp1]; exact ⟨hx_mem, by linarith, by linarith⟩
  · rintro ⟨hx_mem, hlow, hupp⟩
    let x : ℝ := p 0
    have hmid_le : x ^ 2 / 2 ≤ x - x ^ 2 / 2 := by
      have := mul_nonneg hx_mem.1 (sub_nonneg.mpr hx_mem.2); linarith
    let y₁ : ℝ := min (max (p 1) (x ^ 2 / 2)) (x - x ^ 2 / 2)
    let y₂ : ℝ := p 1 - y₁
    have hy₁_ge : x ^ 2 / 2 ≤ y₁ := le_min (le_max_right _ _) hmid_le
    have hy₁_le : y₁ ≤ x - x ^ 2 / 2 := min_le_right _ _
    have hy₂_mem : y₂ ∈ Set.Icc 0 1 := by
      dsimp [y₂, y₁]; rcases le_total (p 1) (x - x ^ 2 / 2) with hle | hge
      · rw [max_eq_left hlow, min_eq_left hle, sub_self]; exact ⟨le_rfl, zero_le_one⟩
      · rw [max_eq_left hlow, min_eq_right hge]; exact ⟨sub_nonneg.mpr hge, by linarith⟩
    let θ : ℝ := if x * (1 - x) = 0 then 0 else (y₁ - x ^ 2 / 2) / (x * (1 - x))
    have hθ_mem : θ ∈ Set.Icc 0 1 := by
      dsimp [θ]; split_ifs with h0
      · exact ⟨le_rfl, zero_le_one⟩
      · have hpos : 0 < x * (1 - x) :=
          lt_of_le_of_ne (mul_nonneg hx_mem.1 (sub_nonneg.mpr hx_mem.2)) (Ne.symm h0)
        exact ⟨div_nonneg (sub_nonneg.mpr hy₁_ge) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
    obtain ⟨hφ_m, hφ_i, hsφ_i, hφ_1, hφ_2⟩ := interval_phi_props hx_mem
    obtain ⟨hψ_m, hψ_i, hsψ_i, hψ_1, hψ_2⟩ :=
      interval_chi_props ⟨sub_nonneg.mpr hx_mem.2, sub_le_self 1 hx_mem.1⟩
    let φ : ℝ → ℝ := fun s ↦ 1 - (if x ≤ s then 1 else 0)
    let ψ : ℝ → ℝ := fun s ↦ if 1 - x ≤ s then 1 else 0
    let w₀ : ℝ → ℝ := fun s ↦ (1 - θ) * φ s + θ * ψ s
    let w : ℝ → Fin 2 → ℝ := fun s ↦ ![w₀ s, y₂]
    have hw₀_m : Measurable w₀ := (hφ_m.const_mul (1 - θ)).add (hψ_m.const_mul θ)
    have hw_meas : Measurable w :=
      measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> [exact hw₀_m; exact measurable_const]
    have hw_mem : ∀ s ∈ Set.Icc 0 1, w s ∈ doubleIntegratorU := fun s _ ↦ by
      have hφ_b : φ s ∈ Set.Icc 0 1 := by dsimp [φ]; split_ifs <;> norm_num
      have hψ_b : ψ s ∈ Set.Icc 0 1 := by dsimp [ψ]; split_ifs <;> norm_num
      refine ⟨⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hθ_mem.2) hφ_b.1)
        (mul_nonneg hθ_mem.1 hψ_b.1), ?_⟩, hy₂_mem⟩
      calc w₀ s ≤ (1 - θ) * 1 + θ * 1 := add_le_add
            (mul_le_mul_of_nonneg_left hφ_b.2 (sub_nonneg.mpr hθ_mem.2))
            (mul_le_mul_of_nonneg_left hψ_b.2 hθ_mem.1)
        _ = 1 := by ring
    have hU_bdd : Bornology.IsBounded doubleIntegratorU :=
      (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun u hu ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; fin_cases i
        · simpa using abs_le.mpr ⟨by linarith [hu.1.1], hu.1.2⟩
        · simpa using abs_le.mpr ⟨by linarith [hu.2.1], hu.2.2⟩
    have hw_int := intervalIntegrable_mulVec_of_continuousOn zero_le_one
      (continuous_exp_smul doubleIntegratorA).continuousOn hU_bdd hw_meas hw_mem
    have hw₀_int : (∫ s in (0 : ℝ)..1, w₀ s) = x := by
      change (∫ s in (0 : ℝ)..1, (1 - θ) * φ s + θ * ψ s) = x
      rw [intervalIntegral.integral_add (hφ_i.const_mul _) (hψ_i.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hφ_1, hψ_1]
      ring
    have hsw₀_int : (∫ s in (0 : ℝ)..1, s * w₀ s) = y₁ := by
      have hfun : (fun s ↦ s * w₀ s) = fun s ↦ (1 - θ) * (s * φ s) + θ * (s * ψ s) := by
        ext s; dsimp [w₀]; ring
      rw [hfun, intervalIntegral.integral_add (hsφ_i.const_mul _) (hsψ_i.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hφ_2, hψ_2]
      dsimp [θ]; split_ifs with h0
      · have heq : x ^ 2 / 2 = x - x ^ 2 / 2 := by linarith
        rw [le_antisymm (hy₁_le.trans_eq heq.symm) hy₁_ge]; ring
      · have h0' : x ≠ 0 := left_ne_zero_of_mul h0
        have h1' : 1 - x ≠ 0 := right_ne_zero_of_mul h0
        field_simp [h0, h0', h1']; ring
    refine ⟨w, hw_meas, hw_mem, hw_int, ?_⟩
    ext i; fin_cases i
    · have hcomm := L₀.intervalIntegral_comp_comm hw_int
      have heq0 : L₀ (∫ s in (0 : ℝ)..1, NormedSpace.exp (s • doubleIntegratorA) *ᵥ w s) =
          p 0 := by
        rw [← hcomm, intervalIntegral.integral_congr (f := fun s ↦
          L₀ (NormedSpace.exp (s • doubleIntegratorA) *ᵥ w s)) (g := w₀)
          fun s _ ↦ by dsimp only; rw [hL₀]; simpa [w] using (hexp_mulVec w s).1, hw₀_int]
      exact (hL₀ _ ▸ heq0).symm
    · have hcomm := L₁.intervalIntegral_comp_comm hw_int
      have hsw₀_i : IntervalIntegrable (fun s ↦ s * w₀ s) volume 0 1 := by
        have hfun : (fun s ↦ s * w₀ s) = fun s ↦ (1 - θ) * (s * φ s) + θ * (s * ψ s) := by
          ext s; dsimp [w₀]; ring
        rw [hfun]; exact (hsφ_i.const_mul _).add (hsψ_i.const_mul _)
      have heq1 : L₁ (∫ s in (0 : ℝ)..1, NormedSpace.exp (s • doubleIntegratorA) *ᵥ w s) =
          p 1 := by
        rw [← hcomm, intervalIntegral.integral_congr (f := fun s ↦
          L₁ (NormedSpace.exp (s • doubleIntegratorA) *ᵥ w s))
          (g := fun s ↦ s * w₀ s + y₂) fun s _ ↦ by
            dsimp only; rw [hL₁]; simpa [w] using (hexp_mulVec w s).2,
          intervalIntegral.integral_add hsw₀_i intervalIntegrable_const, hsw₀_int]
        simp [y₂]
      exact (hL₁ _ ▸ heq1).symm

end DoubleIntegrator

end

end Papers.arxiv_2112_13503
