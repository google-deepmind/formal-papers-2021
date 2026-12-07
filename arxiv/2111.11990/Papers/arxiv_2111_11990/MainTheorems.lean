module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiannis Galanos, "Genericity of a result in
   Nevanlinna Theory", arXiv:2111.11990, https://arxiv.org/abs/2111.11990. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11990.BaireCategory
public import Papers.arxiv_2111_11990.Defs
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Baire.Lemmas

import Papers.arxiv_2111_11990.LacunaryCounterexample
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Generic Unboundedness of Derivative Arc Integrals in the Disk Algebra

This module proves the main results of Yiannis Galanos's paper *"Genericity of a result in
Nevanlinna Theory"* (`arXiv:2111.11990v2`) under standard Lean axioms. Starting from the
explicit lacunary function $f \in A(\mathbb{D})$ with $f' \notin N^+$, it localizes the failure
of bounded characteristic to an arbitrary open arc around a singular angle $\theta_0$, transports
this singularity to any nontrivial arc $(A, B)$ via the rotation action $g(z) = f(z e^{iw})$,
establishes that functions with unbounded arc integral $\sup_{0 < r < 1} T_{A,B}(g)(r) = +\infty$
form a dense $G_\delta$ subset of $A(\mathbb{D})$, and takes a countable intersection over
rational endpoints to conclude that the generic function in $A(\mathbb{D})$ has unbounded
derivative arc integrals on every nontrivial arc $(A, B)$.

## Main declarations

* `Papers.«arxiv-2111.11990».iSup_ereal_arcLogDerivIntegral_eq_top_iff_not_bddAbove`,
  `Papers.«arxiv-2111.11990».not_isBounded_range_arcLogDerivIntegral_iff_iSup_eq_top`:
  equivalences between $\sup_{0 < r < 1} T_{A,B}(g)(r) = +\infty$ in `EReal` and unboundedness of
  $r \mapsto T_{A,B}(g)(r)$ on $(0, 1)$.
* `Papers.«arxiv-2111.11990».exists_angle_iSup_arcLogDerivIntegral_eq_top`: existence of an angle
  $\theta_0 \in \mathbb{R}$ such that $\sup_{0 < r < 1} T_{A,B}(f)(r) = +\infty$ for every
  open interval $(A, B)$ containing $\theta_0$ whenever $f' \notin N^+$.
* `Papers.«arxiv-2111.11990».diskRotate`,
  `Papers.«arxiv-2111.11990».diskRotate_def`,
  `Papers.«arxiv-2111.11990».coe_diskRotate_apply`,
  `Papers.«arxiv-2111.11990».diskDeriv_diskRotate`,
  `Papers.«arxiv-2111.11990».arcLogDerivIntegral_diskRotate`,
  `Papers.«arxiv-2111.11990».exists_diskAlgebra_iSup_arcLogDerivIntegral_eq_top`:
  rotation action $f \mapsto (z \mapsto f(z e^{iw}))$ on $A(\mathbb{D})$ and unconditional
  existence of $g \in A(\mathbb{D})$ with $\sup_{0 < r < 1} T_{A,B}(g)(r) = +\infty$ for every
  $A < B$.
* `Papers.«arxiv-2111.11990».boundedArcLogDerivSubmodule`,
  `Papers.«arxiv-2111.11990».boundedArcLogDerivSubmodule_def`,
  `Papers.«arxiv-2111.11990».mem_boundedArcLogDerivSubmodule_iff`,
  `Papers.«arxiv-2111.11990».isGδ_and_dense_unbounded_arcLogDerivIntegral`:
  complex linear subspace of bounded-arc functions and proof that the unbounded-arc locus is
  dense $G_\delta$ in $A(\mathbb{D})$ for fixed $A < B$.
* `Papers.«arxiv-2111.11990».genericUnboundedArcDerivSet`,
  `Papers.«arxiv-2111.11990».genericUnboundedArcDerivSet_def`,
  `Papers.«arxiv-2111.11990».mem_genericUnboundedArcDerivSet_iff`,
  `Papers.«arxiv-2111.11990».isGδ_and_dense_genericUnboundedArcDerivSet`,
  `Papers.«arxiv-2111.11990».nonempty_genericUnboundedArcDerivSet`,
  `Papers.«arxiv-2111.11990».exists_diskAlgebra_forall_iSup_arcLogDerivIntegral_eq_top`,
  `Papers.«arxiv-2111.11990».eventually_residual_genericUnboundedArcDerivSet`:
  main genericity theorem showing that the set of functions in $A(\mathbb{D})$ with
  $\sup_{0 < r < 1} T_{A,B}(f)(r) = +\infty$ for all $A < B$ is dense $G_\delta$, nonempty, and
  residual.

## Source correspondence

* `arXiv:2111.11990v2`, Section 3, Proposition 3.1:
  `exists_angle_iSup_arcLogDerivIntegral_eq_top`.
* `arXiv:2111.11990v2`, Section 3, Proposition 3.2:
  `diskRotate`, `diskDeriv_diskRotate`, `arcLogDerivIntegral_diskRotate`,
  `exists_diskAlgebra_iSup_arcLogDerivIntegral_eq_top`.
* `arXiv:2111.11990v2`, Section 3, item 2 and Remark 3.2:
  `boundedArcLogDerivSubmodule`, `isGδ_and_dense_unbounded_arcLogDerivIntegral`.
* `arXiv:2111.11990v2`, Section 3, Theorem 3.1:
  `genericUnboundedArcDerivSet`, `isGδ_and_dense_genericUnboundedArcDerivSet`,
  `nonempty_genericUnboundedArcDerivSet`,
  `exists_diskAlgebra_forall_iSup_arcLogDerivIntegral_eq_top`,
  `eventually_residual_genericUnboundedArcDerivSet`.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2111_11990

section SupremumEquivalence

/-- The `EReal` supremum of `arcLogDerivIntegral A B g r` over `r ∈ Set.Ioo 0 1` equals `⊤` if and
only if the image `arcLogDerivIntegral A B g '' Set.Ioo 0 1` is not bounded above in `ℝ`. -/
theorem iSup_ereal_arcLogDerivIntegral_eq_top_iff_not_bddAbove
    (A B : ℝ) (g : Complex.DiskAlgebra) :
    (⨆ r : Set.Ioo (0 : ℝ) 1, (arcLogDerivIntegral A B g r.1 : EReal)) = ⊤ ↔
      ¬ BddAbove (arcLogDerivIntegral A B g '' Set.Ioo (0 : ℝ) 1) := by
  constructor
  · intro htop hbdd
    obtain ⟨M, hM⟩ := hbdd
    have hle : (⨆ r : Set.Ioo (0 : ℝ) 1, (arcLogDerivIntegral A B g r.1 : EReal)) ≤ (M : EReal) :=
      iSup_le fun r ↦ EReal.coe_le_coe_iff.mpr (hM ⟨r.1, r.2, rfl⟩)
    rw [htop] at hle
    exact not_le_of_gt (EReal.coe_lt_top M) hle
  · intro hunb
    rw [iSup_eq_top]
    intro b hb
    induction b using EReal.rec with
    | bot =>
      exact ⟨⟨1 / 2, by norm_num⟩, EReal.bot_lt_coe _⟩
    | coe M =>
      obtain ⟨y, ⟨r, hr, rfl⟩, hy⟩ := not_bddAbove_iff.mp hunb M
      exact ⟨⟨r, hr⟩, EReal.coe_lt_coe_iff.mpr hy⟩
    | top =>
      exact absurd hb (lt_irrefl ⊤)

/-- For `A ≤ B`, the complex-valued range `r ↦ (arcLogDerivIntegral A B g r : ℂ)` on
`Set.Ioo 0 1` is unbounded if and only if its `EReal` supremum equals `⊤`. -/
theorem not_isBounded_range_arcLogDerivIntegral_iff_iSup_eq_top
    {A B : ℝ} (hAB : A ≤ B) (g : Complex.DiskAlgebra) :
    ¬ Bornology.IsBounded
        (Set.range fun r : Set.Ioo (0 : ℝ) 1 ↦ (arcLogDerivIntegral A B g r.1 : ℂ)) ↔
      (⨆ r : Set.Ioo (0 : ℝ) 1, (arcLogDerivIntegral A B g r.1 : EReal)) = ⊤ := by
  rw [iSup_ereal_arcLogDerivIntegral_eq_top_iff_not_bddAbove,
    isBounded_range_iff_exists_norm_le]
  refine not_congr ?_
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have h := hM ⟨r, hr⟩
    rwa [Complex.norm_real, Real.norm_of_nonneg (arcLogDerivIntegral_nonneg hAB g r)] at h
  · rintro ⟨M, hM⟩
    refine ⟨M, fun r ↦ ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (arcLogDerivIntegral_nonneg hAB g r.1)]
    exact hM ⟨r.1, r.2, rfl⟩

end SupremumEquivalence

section SingularAngleLocalization

private lemma setIntegral_finset_biUnion_le_of_nonneg
    {φ : ℝ → ℝ} (hφ_nn : ∀ t : ℝ, 0 ≤ φ t)
    {ι : Type*} (s : Finset ι) (E : ι → Set ℝ)
    (hE_meas : ∀ i ∈ s, MeasurableSet (E i))
    (hE_int : ∀ i ∈ s, IntegrableOn φ (E i) volume) :
    ∫ t in (⋃ i ∈ s, E i), φ t ≤ ∑ i ∈ s, ∫ t in E i, φ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert his]
    have hi_meas : MeasurableSet (E i) := hE_meas i (Finset.mem_insert_self i s)
    have hs_meas : MeasurableSet (⋃ j ∈ s, E j) :=
      Finset.measurableSet_biUnion s fun j hj ↦ hE_meas j (Finset.mem_insert_of_mem hj)
    have hi_int : IntegrableOn φ (E i) volume := hE_int i (Finset.mem_insert_self i s)
    have hs_int : IntegrableOn φ (⋃ j ∈ s, E j) volume :=
      integrableOn_finset_iUnion.mpr fun j hj ↦ hE_int j (Finset.mem_insert_of_mem hj)
    have hdiff_int : IntegrableOn φ ((⋃ j ∈ s, E j) \ E i) volume :=
      hs_int.mono_set Set.sdiff_subset
    have hunion :
        ∫ t in (E i ∪ ⋃ j ∈ s, E j), φ t =
          (∫ t in E i, φ t) + ∫ t in ((⋃ j ∈ s, E j) \ E i), φ t := by
      rw [← Set.union_sdiff_self]
      exact setIntegral_union disjoint_sdiff_self_right (hs_meas.diff hi_meas)
        hi_int hdiff_int
    have hmono :
        ∫ t in ((⋃ j ∈ s, E j) \ E i), φ t ≤ ∫ t in (⋃ j ∈ s, E j), φ t :=
      setIntegral_mono_set hs_int (Filter.Eventually.of_forall hφ_nn)
        Set.sdiff_subset.eventuallySubset
    have ih' := ih (fun j hj ↦ hE_meas j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hE_int j (Finset.mem_insert_of_mem hj))
    linarith

private lemma intervalIntegral_le_finset_sum_of_nonneg
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_nn : ∀ t : ℝ, 0 ≤ φ t)
    {a b : ℝ} (hab : a ≤ b) {ι : Type*} (s : Finset ι) (A B : ι → ℝ)
    (hAB : ∀ i ∈ s, A i ≤ B i)
    (hcov : Set.Icc a b ⊆ ⋃ i ∈ s, Set.Ioo (A i) (B i)) :
    ∫ t in a..b, φ t ≤ ∑ i ∈ s, ∫ t in A i..B i, φ t := by
  rw [intervalIntegral.integral_of_le hab]
  have hrhs : (∑ i ∈ s, ∫ t in A i..B i, φ t) = ∑ i ∈ s, ∫ t in Set.Ioc (A i) (B i), φ t :=
    Finset.sum_congr rfl fun i hi ↦ intervalIntegral.integral_of_le (hAB i hi)
  rw [hrhs]
  have hsub : Set.Ioc a b ⊆ ⋃ i ∈ s, Set.Ioc (A i) (B i) :=
    Set.Ioc_subset_Icc_self.trans (hcov.trans (Set.iUnion₂_mono fun _ _ ↦ Set.Ioo_subset_Ioc_self))
  have hint_union : IntegrableOn φ (⋃ i ∈ s, Set.Ioc (A i) (B i)) volume :=
    integrableOn_finset_iUnion.mpr fun _ _ ↦ hφ_cont.integrableOn_Ioc
  have h1 : ∫ t in Set.Ioc a b, φ t ≤ ∫ t in (⋃ i ∈ s, Set.Ioc (A i) (B i)), φ t :=
    setIntegral_mono_set hint_union (Filter.Eventually.of_forall hφ_nn) hsub.eventuallySubset
  have h2 : ∫ t in (⋃ i ∈ s, Set.Ioc (A i) (B i)), φ t ≤
      ∑ i ∈ s, ∫ t in Set.Ioc (A i) (B i), φ t :=
    setIntegral_finset_biUnion_le_of_nonneg hφ_nn s (fun i ↦ Set.Ioc (A i) (B i))
      (fun _ _ ↦ measurableSet_Ioc) (fun _ _ ↦ hφ_cont.integrableOn_Ioc)
  exact h1.trans h2

/-- If $f \in A(\mathbb{D})$ satisfies $f' \notin N^+$, then there exists an angle
$\theta_0 \in \mathbb{R}$ such that $\sup_{0 < r < 1} T_{A, B}(f)(r) = +\infty$ for every open
interval $(A, B)$ containing $\theta_0$. -/
theorem exists_angle_iSup_arcLogDerivIntegral_eq_top
    (f : Complex.DiskAlgebra) (hf : ¬ InNevanlinnaClass (diskDeriv f)) :
    ∃ θ₀ : ℝ, ∀ A B : ℝ, A < θ₀ → θ₀ < B →
      (⨆ r : Set.Ioo (0 : ℝ) 1, (arcLogDerivIntegral A B f r.1 : EReal)) = ⊤ := by
  classical
  by_contra! hno
  let A : ℝ → ℝ := fun θ ↦ (hno θ).choose
  let B : ℝ → ℝ := fun θ ↦ (hno θ).choose_spec.choose
  have hA : ∀ θ : ℝ, A θ < θ := fun θ ↦ (hno θ).choose_spec.choose_spec.1
  have hB : ∀ θ : ℝ, θ < B θ := fun θ ↦ (hno θ).choose_spec.choose_spec.2.1
  have hne : ∀ θ : ℝ,
      (⨆ r : Set.Ioo (0 : ℝ) 1, (arcLogDerivIntegral (A θ) (B θ) f r.1 : EReal)) ≠ ⊤ :=
    fun θ ↦ (hno θ).choose_spec.choose_spec.2.2
  have hbdd : ∀ θ : ℝ, ∃ M : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      arcLogDerivIntegral (A θ) (B θ) f r ≤ M := by
    intro θ
    have hb := (iSup_ereal_arcLogDerivIntegral_eq_top_iff_not_bddAbove (A θ) (B θ) f).not.mp
      (hne θ)
    rw [not_not] at hb
    obtain ⟨M, hM⟩ := hb
    exact ⟨M, fun r hr ↦ hM ⟨r, hr, rfl⟩⟩
  let M : ℝ → ℝ := fun θ ↦ (hbdd θ).choose
  have hM : ∀ θ : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, arcLogDerivIntegral (A θ) (B θ) f r ≤ M θ :=
    fun θ ↦ (hbdd θ).choose_spec
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
    (fun θ : ℝ ↦ Set.Ioo (A θ) (B θ)) (fun _ ↦ isOpen_Ioo)
    (fun θ _ ↦ Set.mem_iUnion.mpr ⟨θ, hA θ, hB θ⟩)
  have hchar_bound : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      nevanlinnaChar (diskDeriv f) r ≤ (2 * Real.pi)⁻¹ * ∑ θ ∈ s, M θ := by
    intro r hr
    let φ : ℝ → ℝ := fun t ↦
      logPlus ‖diskDeriv f ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖
    have hpath : Continuous (fun t : ℝ ↦ (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
      fun_prop
    have hmem : ∀ t : ℝ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := by
      intro t
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr.2
    have hφ_cont : Continuous φ :=
      continuous_logPlus.comp ((continuousOn_diskDeriv f).comp_continuous hpath hmem).norm
    have hint_le :
        ∫ t in (0 : ℝ)..2 * Real.pi, φ t ≤ ∑ θ ∈ s, arcLogDerivIntegral (A θ) (B θ) f r :=
      intervalIntegral_le_finset_sum_of_nonneg hφ_cont (fun _ ↦ logPlus_nonneg _)
        Real.two_pi_pos.le s A B (fun θ _ ↦ ((hA θ).trans (hB θ)).le) hs
    have hsum_le : ∑ θ ∈ s, arcLogDerivIntegral (A θ) (B θ) f r ≤ ∑ θ ∈ s, M θ :=
      Finset.sum_le_sum fun θ _ ↦ hM θ r hr
    rw [nevanlinnaChar_def]
    exact mul_le_mul_of_nonneg_left (hint_le.trans hsum_le) (inv_nonneg.mpr Real.two_pi_pos.le)
  exact hf ((inNevanlinnaClass_iff (diskDeriv f)).mpr
    ⟨differentiableOn_diskDeriv f, (2 * Real.pi)⁻¹ * ∑ θ ∈ s, M θ, hchar_bound⟩)

end SingularAngleLocalization

section RotationAction

/-- Multiplying a point of `Metric.closedBall (0 : ℂ) 1` by $e^{i w}$ stays in
`Metric.closedBall (0 : ℂ) 1`. -/
lemma mul_exp_ofReal_mul_I_mem_closedBall {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) (w : ℝ) :
    z * Complex.exp ((w : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact mem_closedBall_zero_iff.mp hz

private lemma mul_exp_ofReal_mul_I_mem_ball {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (w : ℝ) :
    z * Complex.exp ((w : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact mem_ball_zero_iff.mp hz

/-- Rotation action $f \mapsto (z \mapsto f(z e^{i w}))$ on `Complex.DiskAlgebra` for
$w \in \mathbb{R}$. -/
noncomputable def diskRotate (w : ℝ) : Complex.DiskAlgebra →ₐ[ℂ] Complex.DiskAlgebra where
  toFun f :=
    ⟨⟨fun z : Metric.closedBall (0 : ℂ) 1 ↦
        f.1 ⟨z.1 * Complex.exp ((w : ℂ) * Complex.I),
          mul_exp_ofReal_mul_I_mem_closedBall z.2 w⟩,
      f.1.continuous.comp
        ((continuous_subtype_val.mul continuous_const).subtype_mk fun z ↦
          mul_exp_ofReal_mul_I_mem_closedBall z.2 w)⟩, by
      rw [Complex.mem_diskAlgebra_iff]
      let ζ : ℂ := Complex.exp ((w : ℂ) * Complex.I)
      have hcomp : DifferentiableOn ℂ
          (fun z : ℂ ↦ Complex.diskZeroExtend f.1 (z * ζ)) (Metric.ball (0 : ℂ) 1) :=
        (differentiableOn_diskZeroExtend f).comp
          (differentiableOn_id.mul (differentiableOn_const ζ))
          fun z hz ↦ mul_exp_ofReal_mul_I_mem_ball hz w
      refine hcomp.congr fun z hz ↦ ?_
      have hzc : z ∈ Metric.closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
      rw [Complex.diskZeroExtend_of_mem _ hzc,
        Complex.diskZeroExtend_of_mem f.1 (mul_exp_ofReal_mul_I_mem_closedBall hzc w)]
      rfl⟩
  map_one' := by apply Subtype.ext; ext z; rfl
  map_mul' _ _ := by apply Subtype.ext; ext z; rfl
  map_zero' := by apply Subtype.ext; ext z; rfl
  map_add' _ _ := by apply Subtype.ext; ext z; rfl
  commutes' c := by
    apply Subtype.ext; ext z
    simp [Algebra.algebraMap_eq_smul_one]

/-- Definitional formula for `diskRotate`. -/
lemma diskRotate_def (w : ℝ) (f : Complex.DiskAlgebra) :
    ((diskRotate w f).1 : Metric.closedBall (0 : ℂ) 1 → ℂ) =
      fun z ↦ f.1 ⟨z.1 * Complex.exp ((w : ℂ) * Complex.I),
        mul_exp_ofReal_mul_I_mem_closedBall z.2 w⟩ :=
  rfl

/-- Pointwise evaluation of `diskRotate`. -/
@[simp, grind =]
lemma coe_diskRotate_apply (w : ℝ) (f : Complex.DiskAlgebra)
    (z : Metric.closedBall (0 : ℂ) 1) :
    (diskRotate w f).1 z =
      f.1 ⟨z.1 * Complex.exp ((w : ℂ) * Complex.I),
        mul_exp_ofReal_mul_I_mem_closedBall z.2 w⟩ :=
  rfl

/-- Chain rule for `diskDeriv` under the rotation action `diskRotate`. -/
theorem diskDeriv_diskRotate (w : ℝ) (f : Complex.DiskAlgebra) (z : ℂ) :
    diskDeriv (diskRotate w f) z =
      Complex.exp ((w : ℂ) * Complex.I) *
        diskDeriv f (z * Complex.exp ((w : ℂ) * Complex.I)) := by
  let ζ : ℂ := Complex.exp ((w : ℂ) * Complex.I)
  have hζ : ζ ≠ 0 := Complex.exp_ne_zero _
  have hext : Complex.diskZeroExtend (diskRotate w f).1 =
      fun x : ℂ ↦ Complex.diskZeroExtend f.1 (x * ζ) := by
    ext x
    by_cases hx : x ∈ Metric.closedBall (0 : ℂ) 1
    · have hx' : x * ζ ∈ Metric.closedBall (0 : ℂ) 1 :=
        mul_exp_ofReal_mul_I_mem_closedBall hx w
      rw [Complex.diskZeroExtend_of_mem _ hx, Complex.diskZeroExtend_of_mem _ hx',
        coe_diskRotate_apply]
    · have hx' : x * ζ ∉ Metric.closedBall (0 : ℂ) 1 := by
        intro hmem
        apply hx
        have hback := mul_exp_ofReal_mul_I_mem_closedBall hmem (-w)
        have hid : (x * ζ) * Complex.exp (((-w : ℝ) : ℂ) * Complex.I) = x := by
          dsimp only [ζ]
          rw [mul_assoc, ← Complex.exp_add]
          push_cast
          simp
        rwa [hid] at hback
      rw [Complex.diskZeroExtend_of_notMem _ hx, Complex.diskZeroExtend_of_notMem _ hx']
  rw [diskDeriv_def, diskDeriv_def, hext]
  by_cases hd : DifferentiableAt ℂ (Complex.diskZeroExtend f.1) (z * ζ)
  · have hderiv : HasDerivAt (fun x : ℂ ↦ Complex.diskZeroExtend f.1 (x * ζ))
        (deriv (Complex.diskZeroExtend f.1) (z * ζ) * (1 * ζ)) z := by
      simpa [Function.comp_def] using hd.hasDerivAt.comp z ((hasDerivAt_id z).mul_const ζ)
    rw [hderiv.deriv]
    ring
  · have hnot : ¬ DifferentiableAt ℂ (fun x : ℂ ↦ Complex.diskZeroExtend f.1 (x * ζ)) z := by
      intro hdiff
      have hdiff' : DifferentiableAt ℂ (fun x : ℂ ↦ Complex.diskZeroExtend f.1 (x * ζ))
          ((z * ζ) * ζ⁻¹) := by
        rwa [mul_assoc, mul_inv_cancel₀ hζ, mul_one]
      have hcomp : DifferentiableAt ℂ
          ((fun x : ℂ ↦ Complex.diskZeroExtend f.1 (x * ζ)) ∘ (fun u : ℂ ↦ u * ζ⁻¹)) (z * ζ) :=
        hdiff'.comp (z * ζ) (differentiableAt_id.mul_const ζ⁻¹)
      have heq : ((fun x : ℂ ↦ Complex.diskZeroExtend f.1 (x * ζ)) ∘ (fun u : ℂ ↦ u * ζ⁻¹)) =
          Complex.diskZeroExtend f.1 := by
        ext u
        simp [mul_assoc, inv_mul_cancel₀ hζ]
      rw [heq] at hcomp
      exact hd hcomp
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hd, mul_zero]

/-- Translation identity for `arcLogDerivIntegral` under `diskRotate`. -/
theorem arcLogDerivIntegral_diskRotate (A B w : ℝ) (f : Complex.DiskAlgebra) (r : ℝ) :
    arcLogDerivIntegral A B (diskRotate w f) r = arcLogDerivIntegral (A + w) (B + w) f r := by
  rw [arcLogDerivIntegral_def, arcLogDerivIntegral_def]
  have hcongr : (fun θ : ℝ ↦
      logPlus ‖diskDeriv (diskRotate w f) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) =
      fun θ : ℝ ↦
        logPlus ‖diskDeriv f ((r : ℂ) * Complex.exp (((θ + w : ℝ) : ℂ) * Complex.I))‖ := by
    ext θ
    rw [diskDeriv_diskRotate, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hexp : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp ((w : ℂ) * Complex.I) =
        (r : ℂ) * Complex.exp (((θ + w : ℝ) : ℂ) * Complex.I) := by
      rw [mul_assoc, ← Complex.exp_add]
      push_cast
      ring_nf
    rw [hexp]
  rw [hcongr]
  exact intervalIntegral.integral_comp_add_right
    (fun t : ℝ ↦ logPlus ‖diskDeriv f ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖) w

/-- For every nontrivial arc $(A, B)$ with $A < B$, there exists $g \in A(\mathbb{D})$
satisfying $\sup_{0 < r < 1} T_{A, B}(g)(r) = +\infty$. -/
theorem exists_diskAlgebra_iSup_arcLogDerivIntegral_eq_top
    {A B : ℝ} (hAB : A < B) :
    ∃ g : Complex.DiskAlgebra,
      (⨆ r : Set.Ioo (0 : ℝ) 1, (arcLogDerivIntegral A B g r.1 : EReal)) = ⊤ := by
  obtain ⟨f, hf⟩ := exists_diskAlgebra_deriv_not_inNevanlinnaClass
  obtain ⟨θ₀, hθ₀⟩ := exists_angle_iSup_arcLogDerivIntegral_eq_top f hf
  refine ⟨diskRotate (θ₀ - (A + B) / 2) f, ?_⟩
  have hAw : A + (θ₀ - (A + B) / 2) < θ₀ := by linarith
  have hwB : θ₀ < B + (θ₀ - (A + B) / 2) := by linarith
  simpa only [arcLogDerivIntegral_diskRotate] using
    hθ₀ (A + (θ₀ - (A + B) / 2)) (B + (θ₀ - (A + B) / 2)) hAw hwB

end RotationAction

section BoundedArcSubmodule

/-- Complex linear subspace of functions $g \in A(\mathbb{D})$ whose arc integral
$r \mapsto T_{A, B}(g)(r)$ is bounded on $(0, 1)$. -/
noncomputable def boundedArcLogDerivSubmodule (A B : ℝ) (hAB : A ≤ B) :
    Submodule ℂ Complex.DiskAlgebra where
  carrier := {g : Complex.DiskAlgebra |
    Bornology.IsBounded (Set.range fun r : Set.Ioo (0 : ℝ) 1 ↦
      (arcLogDerivIntegral A B g r.1 : ℂ))}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, isBounded_range_iff_exists_norm_le]
    refine ⟨0, fun r ↦ ?_⟩
    have h0 : arcLogDerivIntegral A B 0 r.1 = 0 := by
      simp [arcLogDerivIntegral_def]
    rw [h0, Complex.ofReal_zero, norm_zero]
  add_mem' {g h} hg hh := by
    rw [Set.mem_ofPred_eq, isBounded_range_iff_exists_norm_le] at hg hh ⊢
    obtain ⟨Mg, hMg⟩ := hg
    obtain ⟨Mh, hMh⟩ := hh
    refine ⟨Mg + Mh + (B - A) * Real.log 2, fun r ↦ ?_⟩
    have hnn : 0 ≤ arcLogDerivIntegral A B (g + h) r.1 :=
      arcLogDerivIntegral_nonneg hAB (g + h) r.1
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    have hadd := arcLogDerivIntegral_add_smul_le hAB g h 1 r.2
    rw [one_smul, norm_one, logPlus_one, zero_add] at hadd
    have hg_le : arcLogDerivIntegral A B g r.1 ≤ Mg := by
      have hg_bd := hMg r
      rwa [Complex.norm_real, Real.norm_of_nonneg (arcLogDerivIntegral_nonneg hAB g r.1)] at hg_bd
    have hh_le : arcLogDerivIntegral A B h r.1 ≤ Mh := by
      have hh_bd := hMh r
      rwa [Complex.norm_real, Real.norm_of_nonneg (arcLogDerivIntegral_nonneg hAB h r.1)] at hh_bd
    linarith
  smul_mem' c {g} hg := by
    rw [Set.mem_ofPred_eq, isBounded_range_iff_exists_norm_le] at hg ⊢
    obtain ⟨Mg, hMg⟩ := hg
    refine ⟨Mg + (B - A) * (logPlus ‖c‖ + Real.log 2), fun r ↦ ?_⟩
    have hnn : 0 ≤ arcLogDerivIntegral A B (c • g) r.1 :=
      arcLogDerivIntegral_nonneg hAB (c • g) r.1
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    have hsmul := arcLogDerivIntegral_add_smul_le hAB 0 g c r.2
    have h0 : arcLogDerivIntegral A B 0 r.1 = 0 := by
      simp [arcLogDerivIntegral_def]
    rw [zero_add, h0, zero_add] at hsmul
    have hg_le : arcLogDerivIntegral A B g r.1 ≤ Mg := by
      have hg_bd := hMg r
      rwa [Complex.norm_real, Real.norm_of_nonneg (arcLogDerivIntegral_nonneg hAB g r.1)] at hg_bd
    linarith

/-- Definitional carrier formula for `boundedArcLogDerivSubmodule`. -/
lemma boundedArcLogDerivSubmodule_def (A B : ℝ) (hAB : A ≤ B) :
    (boundedArcLogDerivSubmodule A B hAB : Set Complex.DiskAlgebra) =
      {g : Complex.DiskAlgebra |
        Bornology.IsBounded (Set.range fun r : Set.Ioo (0 : ℝ) 1 ↦
          (arcLogDerivIntegral A B g r.1 : ℂ))} :=
  rfl

/-- Membership characterization for `boundedArcLogDerivSubmodule`. -/
@[simp]
lemma mem_boundedArcLogDerivSubmodule_iff (A B : ℝ) (hAB : A ≤ B)
    (g : Complex.DiskAlgebra) :
    g ∈ boundedArcLogDerivSubmodule A B hAB ↔
      Bornology.IsBounded (Set.range fun r : Set.Ioo (0 : ℝ) 1 ↦
        (arcLogDerivIntegral A B g r.1 : ℂ)) :=
  Iff.rfl

/-- For fixed $A < B$, the set of functions $g \in A(\mathbb{D})$ satisfying
$\sup_{0 < r < 1} T_{A, B}(g)(r) = +\infty$ is a dense $G_\delta$ subset of $A(\mathbb{D})$. -/
theorem isGδ_and_dense_unbounded_arcLogDerivIntegral {A B : ℝ} (hAB : A < B) :
    IsGδ {g : Complex.DiskAlgebra |
      (⨆ r : Set.Ioo (0 : ℝ) 1, (arcLogDerivIntegral A B g r.1 : EReal)) = ⊤} ∧
    Dense {g : Complex.DiskAlgebra |
      (⨆ r : Set.Ioo (0 : ℝ) 1, (arcLogDerivIntegral A B g r.1 : EReal)) = ⊤} := by
  let T : Complex.DiskAlgebra → Set.Ioo (0 : ℝ) 1 → ℂ :=
    fun g r ↦ (arcLogDerivIntegral A B g r.1 : ℂ)
  have hcont : ∀ r : Set.Ioo (0 : ℝ) 1, Continuous (fun g : Complex.DiskAlgebra ↦ T g r) :=
    fun r ↦ Complex.continuous_ofReal.comp (continuous_arcLogDerivIntegral hAB r.2)
  have hsub : ∃ S : Submodule ℂ Complex.DiskAlgebra,
      (S : Set Complex.DiskAlgebra) =
        {g : Complex.DiskAlgebra | Bornology.IsBounded (Set.range (T g))} :=
    ⟨boundedArcLogDerivSubmodule A B hAB.le, rfl⟩
  have hne : {g : Complex.DiskAlgebra | ¬ Bornology.IsBounded (Set.range (T g))}.Nonempty := by
    obtain ⟨g, hg⟩ := exists_diskAlgebra_iSup_arcLogDerivIntegral_eq_top hAB
    exact ⟨g, (not_isBounded_range_arcLogDerivIntegral_iff_iSup_eq_top hAB.le g).mpr hg⟩
  have hset : {g : Complex.DiskAlgebra | ¬ Bornology.IsBounded (Set.range (T g))} =
      {g : Complex.DiskAlgebra |
        (⨆ r : Set.Ioo (0 : ℝ) 1, (arcLogDerivIntegral A B g r.1 : EReal)) = ⊤} := by
    ext g
    exact not_isBounded_range_arcLogDerivIntegral_iff_iSup_eq_top hAB.le g
  simpa only [hset] using dense_and_isGδ_unbounded_of_subspace T hcont hsub hne

end BoundedArcSubmodule

section MainGenericityTheorem

private lemma arcLogDerivIntegral_mono_interval {A A' B' B : ℝ}
    (hAA' : A ≤ A') (hA'B' : A' ≤ B') (hB'B : B' ≤ B)
    (f : Complex.DiskAlgebra) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    arcLogDerivIntegral A' B' f r ≤ arcLogDerivIntegral A B f r := by
  have hAB : A ≤ B := hAA'.trans (hA'B'.trans hB'B)
  rw [arcLogDerivIntegral_def, arcLogDerivIntegral_def,
    intervalIntegral.integral_of_le hA'B', intervalIntegral.integral_of_le hAB]
  have hint : IntegrableOn
      (fun θ : ℝ ↦ logPlus ‖diskDeriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)
      (Set.Ioc A B) volume := by
    simpa only [Set.uIoc_of_le hAB] using (intervalIntegrable_logPlus_norm_diskDeriv A B f hr).1
  exact setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ ↦ logPlus_nonneg _)
    (Set.Ioc_subset_Ioc hAA' hB'B).eventuallySubset

private lemma iSup_arcLogDerivIntegral_eq_top_of_subset {A A' B' B : ℝ}
    (hAA' : A ≤ A') (hA'B' : A' ≤ B') (hB'B : B' ≤ B) (f : Complex.DiskAlgebra)
    (h : (⨆ r : Set.Ioo (0 : ℝ) 1, (arcLogDerivIntegral A' B' f r.1 : EReal)) = ⊤) :
    (⨆ r : Set.Ioo (0 : ℝ) 1, (arcLogDerivIntegral A B f r.1 : EReal)) = ⊤ := by
  refine top_unique (h ▸ iSup_mono fun r ↦ ?_)
  exact EReal.coe_le_coe_iff.mpr
    (arcLogDerivIntegral_mono_interval hAA' hA'B' hB'B f r.2)

/-- The set of functions $f \in A(\mathbb{D})$ satisfying
$\sup_{0 < r < 1} T_{A, B}(f)(r) = +\infty$ for all real $A < B$. -/
def genericUnboundedArcDerivSet : Set Complex.DiskAlgebra :=
  {f : Complex.DiskAlgebra | ∀ A B : ℝ, A < B →
    (⨆ r : Set.Ioo (0 : ℝ) 1, (arcLogDerivIntegral A B f r.1 : EReal)) = ⊤}

/-- Definitional formula for `genericUnboundedArcDerivSet`. -/
lemma genericUnboundedArcDerivSet_def :
    genericUnboundedArcDerivSet =
      {f : Complex.DiskAlgebra | ∀ A B : ℝ, A < B →
        (⨆ r : Set.Ioo (0 : ℝ) 1, (arcLogDerivIntegral A B f r.1 : EReal)) = ⊤} :=
  rfl

/-- Membership characterization for `genericUnboundedArcDerivSet`. -/
@[simp]
lemma mem_genericUnboundedArcDerivSet_iff (f : Complex.DiskAlgebra) :
    f ∈ genericUnboundedArcDerivSet ↔
      ∀ A B : ℝ, A < B →
        (⨆ r : Set.Ioo (0 : ℝ) 1, (arcLogDerivIntegral A B f r.1 : EReal)) = ⊤ :=
  Iff.rfl

/-- The set `genericUnboundedArcDerivSet` of functions $f \in A(\mathbb{D})$ whose derivative arc
integrals are unbounded on every nontrivial arc $(A, B)$ is a dense $G_\delta$ subset of
$A(\mathbb{D})$. -/
theorem isGδ_and_dense_genericUnboundedArcDerivSet :
    IsGδ genericUnboundedArcDerivSet ∧ Dense genericUnboundedArcDerivSet := by
  let QIdx := {q : ℚ × ℚ // q.1 < q.2}
  let U : QIdx → Set Complex.DiskAlgebra := fun q ↦
    {f : Complex.DiskAlgebra |
      (⨆ r : Set.Ioo (0 : ℝ) 1,
        (arcLogDerivIntegral (q.1.1 : ℝ) (q.1.2 : ℝ) f r.1 : EReal)) = ⊤}
  have hEq : genericUnboundedArcDerivSet = ⋂ q : QIdx, U q := by
    ext f
    simp only [mem_genericUnboundedArcDerivSet_iff, Set.mem_iInter, Set.mem_ofPred_eq, U]
    constructor
    · intro hf q
      exact hf q.1.1 q.1.2 (Rat.cast_lt.mpr q.2)
    · intro hq A B hAB
      obtain ⟨q₁, hAq₁, hq₁B⟩ := exists_rat_btwn hAB
      obtain ⟨q₂, hq₁q₂, hq₂B⟩ := exists_rat_btwn hq₁B
      have hqlt : q₁ < q₂ := Rat.cast_lt.mp hq₁q₂
      exact iSup_arcLogDerivIntegral_eq_top_of_subset hAq₁.le hq₁q₂.le hq₂B.le f
        (hq ⟨(q₁, q₂), hqlt⟩)
  have hGδ : ∀ q : QIdx, IsGδ (U q) := fun q ↦
    (isGδ_and_dense_unbounded_arcLogDerivIntegral (Rat.cast_lt.mpr q.2)).1
  have hDense : ∀ q : QIdx, Dense (U q) := fun q ↦
    (isGδ_and_dense_unbounded_arcLogDerivIntegral (Rat.cast_lt.mpr q.2)).2
  rw [hEq]
  exact ⟨IsGδ.iInter hGδ, dense_iInter_of_Gδ hGδ hDense⟩

/-- The set `genericUnboundedArcDerivSet` is nonempty. -/
theorem nonempty_genericUnboundedArcDerivSet :
    genericUnboundedArcDerivSet.Nonempty :=
  isGδ_and_dense_genericUnboundedArcDerivSet.2.nonempty

/-- There exists $f \in A(\mathbb{D})$ satisfying
$\sup_{0 < r < 1} \int_A^B \log^+ |f'(r e^{i\theta})| \, d\theta = +\infty$ for all real $A < B$. -/
theorem exists_diskAlgebra_forall_iSup_arcLogDerivIntegral_eq_top :
    ∃ f : Complex.DiskAlgebra, ∀ A B : ℝ, A < B →
      (⨆ r : Set.Ioo (0 : ℝ) 1, (arcLogDerivIntegral A B f r.1 : EReal)) = ⊤ :=
  nonempty_genericUnboundedArcDerivSet

/-- For a generic (residual) function $f \in A(\mathbb{D})$,
$\sup_{0 < r < 1} \int_A^B \log^+ |f'(r e^{i\theta})| \, d\theta = +\infty$ for all real $A < B$. -/
theorem eventually_residual_genericUnboundedArcDerivSet :
    ∀ᶠ f in residual Complex.DiskAlgebra, ∀ A B : ℝ, A < B →
      (⨆ r : Set.Ioo (0 : ℝ) 1, (arcLogDerivIntegral A B f r.1 : EReal)) = ⊤ := by
  have hres : genericUnboundedArcDerivSet ∈ residual Complex.DiskAlgebra :=
    residual_of_dense_Gδ isGδ_and_dense_genericUnboundedArcDerivSet.1
      isGδ_and_dense_genericUnboundedArcDerivSet.2
  exact hres

end MainGenericityTheorem

end Papers.arxiv_2111_11990
