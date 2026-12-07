module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Faustino, "On fractional
   semidiscrete Dirac operators of L\'evy-Leblond type", arXiv:2105.00355,
   https://arxiv.org/abs/2105.00355, DOI: https://doi.org/10.1002/mana.202100234. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00355.DiscreteFourier
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Smooth
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Schwartz--Brillouin Fourier Equivalence and Distribution Duality

Locally convex $C^\infty$ Fréchet topology on `SmoothPeriodicBrillouin`, topological isomorphism
$\mathcal{F}_h : \mathcal{S}(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})
\simeq_L C^\infty(Q_h; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$, Clifford-anti-linear
Brillouin distributions $C^\infty(Q_h; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})'$, smooth
embedding, and Parseval Fourier duality equivalence
$C^\infty(Q_h)' \simeq \mathcal{S}'(h\mathbb{Z}^n)$ from Sections 2.2 and 5.2 of Nelson Faustino,
*On fractional semidiscrete Dirac operators of Lévy-Leblond type* (`arXiv:2105.00355v2`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_00355.smoothPeriodicSeminorm`, `smoothPeriodic_withSeminorms`,
  `smoothPeriodicSeminorm_eq_iSup_univ`: $C^k$ supremum seminorm family on
  `SmoothPeriodicBrillouin n h E`, locally convex `WithSeminorms` topology, and equivalence with
  the global derivative supremum for $h > 0$.
* `Papers.arxiv_2105_00355.discreteFourierSchwartzEquiv`,
  `discreteFourierSchwartz_eq_discreteFourier_of_mem`: topological $\mathbb{C}$-linear
  isomorphism $\mathcal{S}(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})
  \simeq_L C^\infty(Q_h; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$ when $h > 0$.
* `Papers.arxiv_2105_00355.DistBrillouin`, `smoothToDistBrillouin`,
  `smoothToDistBrillouin_injective`, `isRapidDecayLattice_discreteFourierInv_of_smooth`,
  `temperedGrowth_discreteFourierInv_of_smooth`, `discreteFourierDistEquiv`,
  `discreteFourierDistEquiv_smooth`, `discreteFourierDistEquiv_symm_temperedGrowth`:
  Brillouin-zone distribution space, smooth embedding, rapid decay of Fourier coefficients of smooth
  periodic functions, and Parseval duality isomorphism.

## Source correspondence

* Section 2.2 & Section 5.2 (`LevyLeblond_Preprint.tex:374-383,1041`):
  `smoothPeriodicSeminorm`, `smoothPeriodic_withSeminorms`, `discreteFourierSchwartzEquiv`,
  `DistBrillouin`, `smoothToDistBrillouin`, `temperedGrowth_discreteFourierInv_of_smooth`,
  `discreteFourierDistEquiv`, `discreteFourierDistEquiv_smooth`,
  `discreteFourierDistEquiv_symm_temperedGrowth`.

## Formalization Notes

None.
-/

public section
open scoped ComplexConjugate Topology ENNReal NNReal ContDiff
namespace Papers.arxiv_2105_00355

open MeasureTheory Filter

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev ClN (n : ℕ) := ClComplex n n
private abbrev Lat (n : ℕ) (h : ℝ) := latticeSubgroup n h
private abbrev BladeIdx (n : ℕ) := Finset (Fin (n + n))

/-! ### 1. Locally Convex Fréchet Topology on `SmoothPeriodicBrillouin` -/

private noncomputable def bladeCoordCLM (n : ℕ) (J : BladeIdx n) : ClN n →L[ℂ] ℂ :=
  ((clBladeBasis n n).coord J).toContinuousLinearMap

private theorem bladeCoordCLM_apply (n : ℕ) (J : BladeIdx n) (a : ClN n) :
    bladeCoordCLM n J a = (clBladeBasis n n).repr a J := rfl

private theorem norm_bladeCoordCLM_apply_le (n : ℕ) (J : BladeIdx n) (a : ClN n) :
    ‖bladeCoordCLM n J a‖ ≤ ‖a‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_clComplex_eq, bladeCoordCLM_apply]
    exact Finset.single_le_sum (f := fun K ↦ ‖(clBladeBasis n n).repr a K‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ J)

private theorem norm_clBladeBasis (n : ℕ) (J : BladeIdx n) : ‖clBladeBasis n n J‖ = 1 := by
  have hsq : ‖clBladeBasis n n J‖ ^ 2 = 1 := by
    rw [norm_sq_clComplex_eq, Finset.sum_eq_single J]
    · simp
    · intro K _ hKJ; simp [hKJ]
    · simp
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (clBladeBasis n n J)])

private noncomputable def brillouinFundCube (n : ℕ) (h : ℝ) : Set (Rn n) :=
  {ξ | ∀ j : Fin n, ξ.ofLp j ∈ Set.Icc (-|Real.pi / h|) |Real.pi / h|}

private theorem brillouinFundCube_nonempty (n : ℕ) (h : ℝ) : (brillouinFundCube n h).Nonempty :=
  ⟨0, fun _ ↦ ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩⟩

private theorem isCompact_brillouinFundCube (n : ℕ) (h : ℝ) :
    IsCompact (brillouinFundCube n h) := by
  have heq : brillouinFundCube n h = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)) ⁻¹'
      Set.pi Set.univ (fun _ ↦ Set.Icc (-|Real.pi / h|) |Real.pi / h|) := by
    ext ξ; simp only [brillouinFundCube, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi,
      Set.mem_univ, forall_true_left]; rfl
  rw [heq]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

private theorem brillouinZone_subset_fundCube {n : ℕ} {h : ℝ} :
    brillouinZone n h ⊆ brillouinFundCube n h := fun _ hξ j ↦
  ⟨(neg_le_neg (le_abs_self _)).trans (mem_brillouinZone_iff.mp hξ j).1.le,
    (mem_brillouinZone_iff.mp hξ j).2.trans (le_abs_self _)⟩

private theorem periodic_iteratedFDeriv_smooth {n : ℕ} {h : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (g : SmoothPeriodicBrillouin n h E) (j : ℕ) (k : Fin n → ℤ) :
    Function.Periodic (iteratedFDeriv ℝ j ⇑g)
      (WithLp.toLp 2 (fun i ↦ (2 * Real.pi / h) * (k i : ℝ))) :=
  Function.Periodic.iteratedFDeriv (fun ξ ↦ g.periodic' k ξ) j

private theorem exists_translate_mem_brillouinFundCube {n : ℕ} {h : ℝ} (hh : 0 < h) (ξ : Rn n) :
    ∃ k : Fin n → ℤ,
      ξ + WithLp.toLp 2 (fun j ↦ (2 * Real.pi / h) * (k j : ℝ)) ∈ brillouinFundCube n h := by
  let P : ℝ := 2 * Real.pi / h
  have hP : 0 < P := by positivity
  refine ⟨fun j ↦ -round (ξ.ofLp j / P), fun j ↦ ?_⟩
  have hbd : |ξ.ofLp j / P - (round (ξ.ofLp j / P) : ℝ)| ≤ 1 / 2 := abs_sub_round _
  have hmul : |P * (ξ.ofLp j / P - (round (ξ.ofLp j / P) : ℝ))| ≤ P * (1 / 2) := by
    rw [abs_mul, abs_of_pos hP]; exact mul_le_mul_of_nonneg_left hbd hP.le
  have heq : P * (ξ.ofLp j / P - (round (ξ.ofLp j / P) : ℝ)) =
      (ξ + WithLp.toLp 2 (fun i ↦ (2 * Real.pi / h) * ((-round (ξ.ofLp i / P) : ℤ) : ℝ))).ofLp
        j := by
    simp only [PiLp.add_apply, Int.cast_neg]; dsimp [P]; field_simp [hh.ne']; ring
  have hhalf : P * (1 / 2) = |Real.pi / h| := by
    rw [abs_of_pos (div_pos Real.pi_pos hh)]; dsimp [P]; ring
  rw [heq, hhalf] at hmul; exact abs_le.mp hmul

private theorem smoothPeriodic_norm_iteratedFDeriv_bddAbove_cube {n : ℕ} {h : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (g : SmoothPeriodicBrillouin n h E) (j : ℕ) :
    BddAbove ((fun ξ : Rn n ↦ ‖iteratedFDeriv ℝ j ⇑g ξ‖) '' brillouinFundCube n h) :=
  (isCompact_brillouinFundCube n h).bddAbove_image
    ((g.smooth'.continuous_iteratedFDeriv (mod_cast le_top)).norm.continuousOn)

private theorem smoothPeriodic_norm_iteratedFDeriv_bddAbove {n : ℕ} {h : ℝ} (hh : 0 < h)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (g : SmoothPeriodicBrillouin n h E) (j : ℕ) :
    BddAbove (Set.range fun ξ : Rn n ↦ ‖iteratedFDeriv ℝ j ⇑g ξ‖) := by
  obtain ⟨M, hM⟩ := smoothPeriodic_norm_iteratedFDeriv_bddAbove_cube g j
  refine ⟨M, ?_⟩; rintro _ ⟨ξ, rfl⟩
  obtain ⟨k, hk⟩ := exists_translate_mem_brillouinFundCube hh ξ
  change ‖iteratedFDeriv ℝ j ⇑g ξ‖ ≤ M
  rw [← periodic_iteratedFDeriv_smooth g j k ξ]
  exact hM ⟨_, hk, rfl⟩

private noncomputable def smoothPeriodicDerivNorm {n : ℕ} {h : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] (j : ℕ)
    (g : SmoothPeriodicBrillouin n h E) : ℝ :=
  sSup ((fun ξ : Rn n ↦ ‖iteratedFDeriv ℝ j ⇑g ξ‖) '' brillouinFundCube n h)

private theorem norm_iteratedFDeriv_le_smoothPeriodicDerivNorm_of_mem {n : ℕ} {h : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] (j : ℕ)
    (g : SmoothPeriodicBrillouin n h E) {ξ : Rn n} (hξ : ξ ∈ brillouinFundCube n h) :
    ‖iteratedFDeriv ℝ j ⇑g ξ‖ ≤ smoothPeriodicDerivNorm j g :=
  le_csSup (smoothPeriodic_norm_iteratedFDeriv_bddAbove_cube g j) ⟨ξ, hξ, rfl⟩

private theorem norm_iteratedFDeriv_le_smoothPeriodicDerivNorm {n : ℕ} {h : ℝ} (hh : 0 < h)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] (j : ℕ)
    (g : SmoothPeriodicBrillouin n h E) (ξ : Rn n) :
    ‖iteratedFDeriv ℝ j ⇑g ξ‖ ≤ smoothPeriodicDerivNorm j g := by
  obtain ⟨k, hk⟩ := exists_translate_mem_brillouinFundCube hh ξ
  rw [← periodic_iteratedFDeriv_smooth g j k ξ]
  exact norm_iteratedFDeriv_le_smoothPeriodicDerivNorm_of_mem j g hk

private noncomputable def smoothPeriodicDerivSeminorm (n : ℕ) (h : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (j : ℕ) :
    Seminorm ℂ (SmoothPeriodicBrillouin n h E) :=
  Seminorm.ofSMulLE (smoothPeriodicDerivNorm j)
    (by
      rw [smoothPeriodicDerivNorm]
      refine le_antisymm (csSup_le ((brillouinFundCube_nonempty n h).image _) ?_) ?_
      · rintro _ ⟨ξ, _, rfl⟩
        have hz : (⇑(0 : SmoothPeriodicBrillouin n h E)) = fun _ ↦ (0 : E) := by
          rw [SmoothPeriodicBrillouin.coe_zero]; rfl
        have h0 : ‖iteratedFDeriv ℝ j (fun _ : Rn n ↦ (0 : E)) ξ‖ = 0 := by
          rcases eq_or_ne j 0 with rfl | hj
          · rw [norm_iteratedFDeriv_zero, norm_zero]
          · rw [iteratedFDeriv_const_of_ne hj]; simp
        dsimp only; rw [hz, h0]
      · obtain ⟨ξ₀, hξ₀⟩ := brillouinFundCube_nonempty n h
        exact (norm_nonneg _).trans
          (le_csSup (smoothPeriodic_norm_iteratedFDeriv_bddAbove_cube 0 j) ⟨ξ₀, hξ₀, rfl⟩))
    (fun f g ↦ by
      refine csSup_le ((brillouinFundCube_nonempty n h).image _) ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      dsimp only
      have hadd : (⇑(f + g) : Rn n → E) = f.toFun + g.toFun :=
        SmoothPeriodicBrillouin.coe_add f g
      rw [hadd, iteratedFDeriv_add_apply
        (f.smooth'.contDiffAt.of_le (mod_cast le_top))
        (g.smooth'.contDiffAt.of_le (mod_cast le_top))]
      exact (norm_add_le _ _).trans (add_le_add
        (norm_iteratedFDeriv_le_smoothPeriodicDerivNorm_of_mem j f hξ)
        (norm_iteratedFDeriv_le_smoothPeriodicDerivNorm_of_mem j g hξ)))
    (fun z f ↦ by
      refine csSup_le ((brillouinFundCube_nonempty n h).image _) ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      dsimp only
      have hsm : (⇑(z • f) : Rn n → E) = z • f.toFun := SmoothPeriodicBrillouin.coe_smul z f
      rw [hsm, iteratedFDeriv_const_smul_apply
        (f.smooth'.contDiffAt.of_le (mod_cast le_top)), norm_smul]
      exact mul_le_mul_of_nonneg_left
        (norm_iteratedFDeriv_le_smoothPeriodicDerivNorm_of_mem j f hξ) (norm_nonneg z))

/-- Family of $C^k$ supremum seminorms
$p_k(g) = \sup_{j \le k} \sup_{\xi \in [-|\pi/h|, |\pi/h|]^n} \|D^j g(\xi)\|$
on `SmoothPeriodicBrillouin n h E`. For $h > 0$, periodicity makes this equal to the global
supremum $\sup_{j \le k} \sup_{\xi \in \mathbb{R}^n} \|D^j g(\xi)\|$. -/
noncomputable def smoothPeriodicSeminorm (n : ℕ) (h : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] :
    SeminormFamily ℂ (SmoothPeriodicBrillouin n h E) ℕ :=
  fun k ↦ (Finset.Iic k).sup (smoothPeriodicDerivSeminorm n h E)

/-- Evaluation formula for `smoothPeriodicSeminorm` on the compact fundamental cube. -/
@[simp, grind =] theorem smoothPeriodicSeminorm_apply (n : ℕ) (h : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (k : ℕ)
    (g : SmoothPeriodicBrillouin n h E) :
    smoothPeriodicSeminorm n h E k g =
      ⨆ j : Fin (k + 1), sSup ((fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ‖iteratedFDeriv ℝ (j : ℕ) ⇑g ξ‖) ''
        {ξ | ∀ i : Fin n, ξ.ofLp i ∈ Set.Icc (-|Real.pi / h|) |Real.pi / h|}) := by
  change ((Finset.Iic k).sup (smoothPeriodicDerivSeminorm n h E)) g = _
  refine le_antisymm ?_ ?_
  · refine Seminorm.finset_sup_apply_le (le_ciSup_of_le (Finite.bddAbove_range _) (0 : Fin (k + 1))
      (norm_nonneg _ |>.trans (le_csSup (smoothPeriodic_norm_iteratedFDeriv_bddAbove_cube g 0)
        ⟨(brillouinFundCube_nonempty n h).some,
          (brillouinFundCube_nonempty n h).some_mem, rfl⟩))) fun j hj ↦ ?_
    exact le_ciSup (Finite.bddAbove_range (fun j' : Fin (k + 1) ↦ sSup
      ((fun ξ : Rn n ↦ ‖iteratedFDeriv ℝ (j' : ℕ) ⇑g ξ‖) '' brillouinFundCube n h)))
      (⟨j, Nat.lt_succ_of_le (Finset.mem_Iic.mp hj)⟩ : Fin (k + 1))
  · refine ciSup_le fun j ↦ ?_
    exact Seminorm.le_finset_sup_apply (p := smoothPeriodicDerivSeminorm n h E)
      (Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.2))

/-- For $h > 0$, `smoothPeriodicSeminorm n h E k g` equals the global supremum
$\sup_{j \le k} \sup_{\xi \in \mathbb{R}^n} \|D^j g(\xi)\|$. -/
theorem smoothPeriodicSeminorm_eq_iSup_univ {n : ℕ} {h : ℝ} (hh : 0 < h) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    (k : ℕ) (g : SmoothPeriodicBrillouin n h E) :
    smoothPeriodicSeminorm n h E k g =
      ⨆ j : Fin (k + 1), ⨆ ξ : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ (j : ℕ) ⇑g ξ‖ := by
  rw [smoothPeriodicSeminorm_apply]
  refine iSup_congr fun j ↦ le_antisymm ?_ ?_
  · refine csSup_le ((brillouinFundCube_nonempty n h).image _) ?_
    rintro _ ⟨ξ, _, rfl⟩
    exact le_ciSup (smoothPeriodic_norm_iteratedFDeriv_bddAbove hh g (j : ℕ)) ξ
  · refine ciSup_le fun ξ ↦ ?_
    exact norm_iteratedFDeriv_le_smoothPeriodicDerivNorm hh (j : ℕ) g ξ

/-- Every iterated derivative of order $j \le k$ of $g \in C^\infty(Q_h; E)$ ($h > 0$) is
uniformly bounded by `smoothPeriodicSeminorm n h E k g`. -/
theorem norm_iteratedFDeriv_le_smoothPeriodicSeminorm {n : ℕ} {h : ℝ} (hh : 0 < h) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {j k : ℕ} (hjk : j ≤ k) (g : SmoothPeriodicBrillouin n h E)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ j ⇑g ξ‖ ≤ smoothPeriodicSeminorm n h E k g := by
  have h1 : ‖iteratedFDeriv ℝ j ⇑g ξ‖ ≤ smoothPeriodicDerivSeminorm n h E j g :=
    norm_iteratedFDeriv_le_smoothPeriodicDerivNorm hh j g ξ
  have h2 : smoothPeriodicDerivSeminorm n h E j g ≤ smoothPeriodicSeminorm n h E k g := by
    change smoothPeriodicDerivSeminorm n h E j g ≤
      ((Finset.Iic k).sup (smoothPeriodicDerivSeminorm n h E)) g
    exact Seminorm.le_finset_sup_apply (p := smoothPeriodicDerivSeminorm n h E)
      (Finset.mem_Iic.mpr hjk)
  exact h1.trans h2

/-- Pointwise norm bound $\|g(\xi)\| \le p_k(g)$ for $g \in C^\infty(Q_h; E)$ ($h > 0$). -/
theorem norm_apply_le_smoothPeriodicSeminorm {n : ℕ} {h : ℝ} (hh : 0 < h) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    (g : SmoothPeriodicBrillouin n h E) (k : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖g ξ‖ ≤ smoothPeriodicSeminorm n h E k g := by
  simpa [norm_iteratedFDeriv_zero] using
    norm_iteratedFDeriv_le_smoothPeriodicSeminorm hh (Nat.zero_le k) g ξ

/-- Seminorm upper bound criterion for `smoothPeriodicSeminorm n h E k g`. -/
theorem smoothPeriodicSeminorm_le_bound {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (k : ℕ)
    (g : SmoothPeriodicBrillouin n h E) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ j ≤ k, ∀ ξ : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ j ⇑g ξ‖ ≤ M) :
    smoothPeriodicSeminorm n h E k g ≤ M := by
  change ((Finset.Iic k).sup (smoothPeriodicDerivSeminorm n h E)) g ≤ M
  refine Seminorm.finset_sup_apply_le hM0 fun j hj ↦ ?_
  change sSup ((fun ξ : Rn n ↦ ‖iteratedFDeriv ℝ j ⇑g ξ‖) '' brillouinFundCube n h) ≤ M
  refine csSup_le ((brillouinFundCube_nonempty n h).image _) ?_
  rintro _ ⟨ξ, _, rfl⟩
  exact hM j (Finset.mem_Iic.mp hj) ξ

/-- Monotonicity of `smoothPeriodicSeminorm` in the derivative order $k$. -/
theorem smoothPeriodicSeminorm_mono {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (g : SmoothPeriodicBrillouin n h E) :
    smoothPeriodicSeminorm n h E k₁ g ≤ smoothPeriodicSeminorm n h E k₂ g := by
  change ((Finset.Iic k₁).sup (smoothPeriodicDerivSeminorm n h E)) g ≤
    ((Finset.Iic k₂).sup (smoothPeriodicDerivSeminorm n h E)) g
  exact (Finset.sup_mono (f := smoothPeriodicDerivSeminorm n h E)
    (Finset.Iic_subset_Iic.mpr hk) : _ ≤ _) g

namespace SmoothPeriodicBrillouin
section Topology
variable (n : ℕ) (h : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- `WithSeminorms` locally convex topology on `SmoothPeriodicBrillouin n h E`. -/
noncomputable scoped instance instTopologicalSpace :
    TopologicalSpace (SmoothPeriodicBrillouin n h E) :=
  (smoothPeriodicSeminorm n h E).moduleFilterBasis.topology

/-- Topological additive group structure on `SmoothPeriodicBrillouin n h E`. -/
scoped instance instIsTopologicalAddGroup :
    IsTopologicalAddGroup (SmoothPeriodicBrillouin n h E) :=
  (smoothPeriodicSeminorm n h E).addGroupFilterBasis.isTopologicalAddGroup

/-- Continuity of complex scalar multiplication on `SmoothPeriodicBrillouin n h E`. -/
scoped instance instContinuousSMulComplex : ContinuousSMul ℂ (SmoothPeriodicBrillouin n h E) :=
  (smoothPeriodicSeminorm n h E).moduleFilterBasis.continuousSMul
end Topology
end SmoothPeriodicBrillouin

section TopologyAPI
open SmoothPeriodicBrillouin

/-- The topology on `SmoothPeriodicBrillouin n h E` is generated by `smoothPeriodicSeminorm`. -/
theorem smoothPeriodic_withSeminorms (n : ℕ) (h : ℝ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] :
    WithSeminorms (smoothPeriodicSeminorm n h E) :=
  ⟨rfl⟩

/-- `SmoothPeriodicBrillouin n h E` is Hausdorff ($T_2$) whenever $h > 0$. -/
theorem smoothPeriodic_t2Space {n : ℕ} {h : ℝ} (hh : 0 < h) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] :
    T2Space (SmoothPeriodicBrillouin n h E) := by
  have ht1 : T1Space (SmoothPeriodicBrillouin n h E) := by
    refine (smoothPeriodic_withSeminorms n h E).T1_of_separating fun g hg ↦ ?_
    by_contra h0
    simp only [not_exists, not_ne_iff] at h0
    exact hg (DFunLike.ext _ _ fun ξ ↦ by
      by_contra hne
      have hpos : 0 < smoothPeriodicSeminorm n h E 0 g :=
        lt_of_lt_of_le (norm_pos_iff.mpr hne) (norm_apply_le_smoothPeriodicSeminorm hh g 0 ξ)
      exact hpos.ne' (h0 0))
  exact inferInstance

private noncomputable def smoothPeriodicSeminormReal (n : ℕ) (h : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] :
    SeminormFamily ℝ (SmoothPeriodicBrillouin n h E) ℕ := fun k ↦
  { toFun := fun g ↦ smoothPeriodicSeminorm n h E k g
    map_zero' := map_zero (smoothPeriodicSeminorm n h E k)
    add_le' := map_add_le_add (smoothPeriodicSeminorm n h E k)
    neg' := map_neg_eq_map (smoothPeriodicSeminorm n h E k)
    smul' := fun r g ↦ by
      have hr : r • g = (r : ℂ) • g := DFunLike.ext _ _ fun x ↦ by
        rw [SmoothPeriodicBrillouin.coe_real_smul, SmoothPeriodicBrillouin.coe_smul,
          Pi.smul_apply, Pi.smul_apply]
        exact (algebraMap_smul ℂ r (g x)).symm
      rw [hr, map_smul_eq_mul, Complex.norm_real] }

private theorem smoothPeriodic_withSeminorms_real (n : ℕ) (h : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] :
    WithSeminorms (smoothPeriodicSeminormReal n h E) := by
  have hwsC := smoothPeriodic_withSeminorms n h E
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf] at hwsC ⊢
  exact hwsC

private noncomputable def SmoothPeriodicBrillouin.compCLM {n : ℕ} {h : ℝ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] (L : E →L[ℂ] F)
    (g : SmoothPeriodicBrillouin n h E) : SmoothPeriodicBrillouin n h F where
  toFun ξ := L (g ξ)
  smooth' := (L.restrictScalars ℝ).contDiff.comp g.smooth'
  periodic' k ξ := congrArg L (g.periodic' k ξ)

/-! ### 2. Topological Isomorphism $\mathcal{F}_h : \mathcal{S}(h\mathbb{Z}^n)
\simeq_L C^\infty(Q_h)$ -/

private noncomputable def torusScaleCLE (n : ℕ) {h : ℝ} (hh : 0 < h) :
    (Fin n → ℝ) ≃L[ℝ] Rn n :=
  (Units.mk0 (2 * Real.pi / h) (by positivity) • ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)).trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm

private theorem torusScaleCLE_apply (n : ℕ) {h : ℝ} (hh : 0 < h) (u : Fin n → ℝ) (j : Fin n) :
    (torusScaleCLE n hh u).ofLp j = (2 * Real.pi / h) * u j := rfl

private theorem torusScaleCLE_symm_apply (n : ℕ) {h : ℝ} (hh : 0 < h) (ξ : Rn n) (j : Fin n) :
    (torusScaleCLE n hh).symm ξ j = (h / (2 * Real.pi)) * ξ.ofLp j := by
  have h1 := congrArg (fun y : Rn n ↦ y.ofLp j) ((torusScaleCLE n hh).apply_symm_apply ξ)
  dsimp only [torusScaleCLE_apply] at h1
  calc (torusScaleCLE n hh).symm ξ j
      = (h / (2 * Real.pi)) * ((2 * Real.pi / h) * (torusScaleCLE n hh).symm ξ j) := by
        field_simp [hh.ne']
    _ = (h / (2 * Real.pi)) * ξ.ofLp j := by rw [h1]

private noncomputable def toTorus (n : ℕ) (h : ℝ) (ξ : Rn n) : UnitAddTorus (Fin n) :=
  fun j ↦ (((h / (2 * Real.pi)) * ξ.ofLp j : ℝ) : UnitAddCircle)

private theorem cexp_inner_eq_mFourier {n : ℕ} {h : ℝ} (hh : 0 < h)
    (k : Fin n → ℤ) (ξ : Rn n) :
    Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (latticeEquiv n hh k : Rn n) ξ : ℂ)) =
      UnitAddTorus.mFourier k (toTorus n h ξ) := by
  change _ = UnitAddTorus.mFourier k (fun j ↦ (((h / (2 * Real.pi)) * ξ.ofLp j : ℝ) :
    UnitAddCircle))
  rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
  congr 1
  rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, latticeEquiv_apply, latticePoint_ofLp,
    Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_div, Complex.ofReal_ofNat]
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hh0, hpi0]

private theorem norm_cexp_inner {n : ℕ} (x ξ : Rn n) :
    ‖Complex.exp (Complex.I * (@inner ℝ (Rn n) _ x ξ : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, Complex.I_mul_re, Complex.ofReal_im, neg_zero, Real.exp_zero]

private noncomputable def fourierModePhase {n : ℕ} (x : Rn n) : Rn n →L[ℝ] ℂ :=
  (Complex.I • Complex.ofRealCLM) ∘L (innerSL ℝ x)

private theorem fourierModePhase_apply {n : ℕ} (x ξ : Rn n) :
    fourierModePhase x ξ = Complex.I * (@inner ℝ (Rn n) _ x ξ : ℂ) := by
  simp [fourierModePhase]

private theorem norm_fourierModePhase_le {n : ℕ} (x : Rn n) : ‖fourierModePhase x‖ ≤ ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun ξ ↦ ?_
  rw [fourierModePhase_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  exact abs_real_inner_le_norm x ξ

private theorem contDiff_fourierMode {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (x : Rn n) (a : E) :
    ContDiff ℝ ∞ (fun ξ : Rn n ↦
      Complex.exp (Complex.I * (@inner ℝ (Rn n) _ x ξ : ℂ)) • a) := by
  have heq : (fun ξ : Rn n ↦ Complex.exp (Complex.I * (@inner ℝ (Rn n) _ x ξ : ℂ)) • a) =
      fun ξ ↦ ((ContinuousLinearMap.id ℂ ℂ).smulRight a).restrictScalars ℝ
        (Complex.exp (fourierModePhase x ξ)) := by
    ext ξ; simp [fourierModePhase_apply]
  rw [heq]
  exact (((ContinuousLinearMap.id ℂ ℂ).smulRight a).restrictScalars ℝ).contDiff.comp
    (Complex.contDiff_exp.comp (fourierModePhase x).contDiff)

private theorem norm_iteratedFDeriv_fourierMode_le {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    (x : Rn n) (a : E) (j : ℕ) (ξ : Rn n) :
    ‖iteratedFDeriv ℝ j (fun η : Rn n ↦
      Complex.exp (Complex.I * (@inner ℝ (Rn n) _ x η : ℂ)) • a) ξ‖ ≤
      ‖x‖ ^ j * ‖a‖ := by
  let L : ℂ →L[ℝ] E := ((ContinuousLinearMap.id ℂ ℂ).smulRight a).restrictScalars ℝ
  have hL_norm : ‖L‖ ≤ ‖a‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun z ↦ ?_
    change ‖z • a‖ ≤ ‖a‖ * ‖z‖
    rw [norm_smul, mul_comm]
  have heq : (fun η : Rn n ↦ Complex.exp (Complex.I * (@inner ℝ (Rn n) _ x η : ℂ)) • a) =
      L ∘ (fun η ↦ Complex.exp (fourierModePhase x η)) := by
    ext η; simp [L, fourierModePhase_apply]
  rw [heq]
  have hcomp := L.iteratedFDeriv_comp_left
    ((Complex.contDiff_exp.comp (fourierModePhase x).contDiff).contDiffAt (x := ξ))
    (i := j) (mod_cast le_top)
  change iteratedFDeriv ℝ j (⇑L ∘ fun η ↦ Complex.exp (fourierModePhase x η)) ξ =
    L.compContinuousMultilinearMap
      (iteratedFDeriv ℝ j (fun η ↦ Complex.exp (fourierModePhase x η)) ξ) at hcomp
  rw [hcomp]
  refine (L.norm_compContinuousMultilinearMap_le _).trans ?_
  have hcexp := (fourierModePhase x).norm_iteratedFDeriv_cexp_comp_le j ξ
  rw [fourierModePhase_apply, norm_cexp_inner, one_mul] at hcexp
  calc ‖L‖ * ‖iteratedFDeriv ℝ j (fun y ↦ Complex.exp (fourierModePhase x y)) ξ‖
      ≤ ‖a‖ * (‖fourierModePhase x‖ ^ j) :=
        mul_le_mul hL_norm hcexp (norm_nonneg _) (norm_nonneg a)
    _ ≤ ‖a‖ * ‖x‖ ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          (norm_fourierModePhase_le x) j) (norm_nonneg a)
    _ = ‖x‖ ^ j * ‖a‖ := mul_comm _ _

private theorem summable_norm_pow_mul_schwartz {n : ℕ} {h : ℝ} (hh : 0 < h)
    (Φ : SchwartzLattice n h (ClN n)) (j : ℕ) :
    Summable (fun x : Lat n h ↦ ‖(x : Rn n)‖ ^ j * ‖Φ x‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_)
    (Φ.2.summable_weight_mul_norm hh j)
  have h1 : ‖(x : Rn n)‖ ≤ 1 + ‖(x : Rn n)‖ ^ 2 := by
    nlinarith [norm_nonneg (x : Rn n), sq_nonneg (‖(x : Rn n)‖ - 1 / 2)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 j) (norm_nonneg _)

private theorem discreteFourierPeriodic_smooth_of_schwartz {n : ℕ} {h : ℝ} (hh : 0 < h)
    (Φ : SchwartzLattice n h (ClN n)) :
    ContDiff ℝ ∞ (discreteFourierPeriodic h Φ) := by
  have heq : discreteFourierPeriodic h Φ = fun ξ ↦
      ((h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) • ∑' x : Lat n h,
        Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) • Φ x :=
    funext (discreteFourierPeriodic_def h Φ)
  rw [heq]
  have hsum_cd : ContDiff ℝ ∞ (fun ξ : Rn n ↦ ∑' x : Lat n h,
      Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) • Φ x) :=
    contDiff_tsum (fun x ↦ contDiff_fourierMode (x : Rn n) (Φ x))
      (fun j _ ↦ summable_norm_pow_mul_schwartz hh Φ j)
      (fun j x ξ _ ↦ norm_iteratedFDeriv_fourierMode_le (x : Rn n) (Φ x) j ξ)
  exact hsum_cd.const_smul _

private theorem discreteFourierPeriodic_periodic {n : ℕ} {h : ℝ} (hh : 0 < h)
    {Φ : Lat n h → ClN n} (k : Fin n → ℤ) (ξ : Rn n) :
    discreteFourierPeriodic h Φ (ξ + WithLp.toLp 2 (fun j ↦ (2 * Real.pi / h) * (k j : ℝ))) =
      discreteFourierPeriodic h Φ ξ := by
  rw [discreteFourierPeriodic_def, discreteFourierPeriodic_def]
  refine congrArg _ (tsum_congr fun x ↦ ?_)
  refine congrArg (fun z : ℂ ↦ z • Φ x) ?_
  obtain ⟨m, rfl⟩ : ∃ m : Fin n → ℤ, x = latticeEquiv n hh m :=
    ⟨(latticeEquiv n hh).symm x, ((latticeEquiv n hh).apply_symm_apply x).symm⟩
  have hinner :
      (@inner ℝ (Rn n) _ (latticeEquiv n hh m : Rn n)
        (ξ + WithLp.toLp 2 (fun j ↦ (2 * Real.pi / h) * (k j : ℝ))) : ℝ) =
      (@inner ℝ (Rn n) _ (latticeEquiv n hh m : Rn n) ξ : ℝ) +
        ((∑ j : Fin n, m j * k j : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [inner_add_right, PiLp.inner_apply, Int.cast_sum, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, latticeEquiv_apply, latticePoint_ofLp,
      Int.cast_mul]
    field_simp [hh.ne']
  rw [hinner, Complex.ofReal_add, mul_add, Complex.exp_add, Complex.ofReal_mul,
    Complex.ofReal_intCast, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_left_comm,
    show Complex.I * (2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) * Complex.I by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Forward continuous $\mathbb{C}$-linear map
$\mathcal{F}_h : \mathcal{S}(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})
\to C^\infty(Q_h; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$ ($h > 0$). -/
noncomputable def discreteFourierSchwartzCLM (n : ℕ) {h : ℝ} (hh : 0 < h) :
    SchwartzLattice n h (ClComplex n n) →L[ℂ] SmoothPeriodicBrillouin n h (ClComplex n n) :=
  let c₀ : ℝ := h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)
  let S : ℝ := ∑' x : Lat n h, ((1 + ‖(x : Rn n)‖ ^ 2) ^ (n + 1))⁻¹
  let lin : SchwartzLattice n h (ClN n) →ₗ[ℂ] SmoothPeriodicBrillouin n h (ClN n) :=
    { toFun := fun Φ ↦ ⟨discreteFourierPeriodic h Φ,
        discreteFourierPeriodic_smooth_of_schwartz hh Φ,
        fun k ξ ↦ discreteFourierPeriodic_periodic hh k ξ⟩
      map_add' := fun Φ Ψ ↦ DFunLike.ext _ _ fun ξ ↦ by
        have hsum (u : SchwartzLattice n h (ClN n)) : Summable (fun x : Lat n h ↦
            Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) • u x) :=
          Summable.of_norm_bounded (u.2.summable_norm hh) fun x ↦ by
            rw [norm_smul, norm_cexp_inner, one_mul]; exact le_rfl
        change discreteFourierPeriodic h (⇑(Φ + Ψ)) ξ =
          discreteFourierPeriodic h Φ ξ + discreteFourierPeriodic h Ψ ξ
        rw [discreteFourierPeriodic_def, discreteFourierPeriodic_def, discreteFourierPeriodic_def,
          ← smul_add, ← (hsum Φ).tsum_add (hsum Ψ)]
        congr 1; exact tsum_congr fun x ↦ by
          rw [SchwartzLattice.coe_add, Pi.add_apply, smul_add]
      map_smul' := fun z Φ ↦ by
        rw [RingHom.id_apply]; refine DFunLike.ext _ _ fun ξ ↦ ?_
        change discreteFourierPeriodic h (⇑(z • Φ)) ξ = z • discreteFourierPeriodic h Φ ξ
        rw [discreteFourierPeriodic_def, discreteFourierPeriodic_def, smul_comm z,
          ← tsum_const_smul'' z]
        refine congrArg _ (tsum_congr fun x ↦ ?_)
        rw [SchwartzLattice.coe_smul, Pi.smul_apply, smul_comm] }
  ContinuousLinearMap.mk lin <| by
    refine (schwartzLattice_withSeminorms n h (ClN n)).continuous_of_isBounded
      (smoothPeriodic_withSeminorms n h (ClN n)) lin fun k ↦ ?_
    let C : ℝ := c₀ * S
    have hC0 : 0 ≤ C := mul_nonneg (by positivity)
      (tsum_nonneg fun _ ↦ inv_nonneg.mpr (by positivity))
    refine ⟨{k + (n + 1)}, (⟨C, hC0⟩ : ℝ≥0), fun Φ ↦ ?_⟩
    simp only [Seminorm.comp_apply, Finset.sup_singleton]
    change smoothPeriodicSeminorm n h (ClN n) k (lin Φ) ≤
      C * schwartzLatticeSeminorm n h (ClN n) (k + (n + 1)) Φ
    set pΦ := schwartzLatticeSeminorm n h (ClN n) (k + (n + 1)) Φ
    have hpΦ : 0 ≤ pΦ := apply_nonneg _ Φ
    refine smoothPeriodicSeminorm_le_bound k (lin Φ) (mul_nonneg hC0 hpΦ) fun j hj ξ ↦ ?_
    have hscale : (⇑(lin Φ) : Rn n → ClN n) =
        fun η ↦ (c₀ : ℂ) • ∑' x : Lat n h,
          Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) η : ℂ)) • Φ x :=
      funext (discreteFourierPeriodic_def h Φ)
    have hsum_cd : ContDiff ℝ ∞ (fun η : Rn n ↦ ∑' x : Lat n h,
        Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) η : ℂ)) • Φ x) :=
      contDiff_tsum (fun x ↦ contDiff_fourierMode (x : Rn n) (Φ x))
        (fun m _ ↦ summable_norm_pow_mul_schwartz hh Φ m)
        (fun m x η _ ↦ norm_iteratedFDeriv_fourierMode_le (x : Rn n) (Φ x) m η)
    rw [hscale, iteratedFDeriv_const_smul_apply' (hsum_cd.contDiffAt.of_le (mod_cast le_top)),
      norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have htsum_d := iteratedFDeriv_tsum_apply (𝕜 := ℝ) (N := (⊤ : ℕ∞)) (k := j)
      (f := fun (x : Lat n h) (η : Rn n) ↦
        Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) η : ℂ)) • Φ x)
      (v := fun m x ↦ ‖(x : Rn n)‖ ^ m * ‖Φ x‖)
      (fun x ↦ contDiff_fourierMode (x : Rn n) (Φ x))
      (fun m _ ↦ summable_norm_pow_mul_schwartz hh Φ m)
      (fun m x η _ ↦ norm_iteratedFDeriv_fourierMode_le (x : Rn n) (Φ x) m η)
      le_top ξ
    rw [htsum_d]
    have hnorm_sum : ‖∑' x : Lat n h, iteratedFDeriv ℝ j (fun η : Rn n ↦
        Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) η : ℂ)) • Φ x) ξ‖ ≤
        ∑' x : Lat n h, ‖(x : Rn n)‖ ^ j * ‖Φ x‖ :=
      (norm_tsum_le_tsum_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun x : Lat n h ↦ norm_iteratedFDeriv_fourierMode_le (x : Rn n) (Φ x) j ξ)
        (summable_norm_pow_mul_schwartz hh Φ j)).trans
        (Summable.tsum_le_tsum
          (fun x : Lat n h ↦ norm_iteratedFDeriv_fourierMode_le (x : Rn n) (Φ x) j ξ)
          (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (fun x : Lat n h ↦ norm_iteratedFDeriv_fourierMode_le (x : Rn n) (Φ x) j ξ)
            (summable_norm_pow_mul_schwartz hh Φ j))
          (summable_norm_pow_mul_schwartz hh Φ j))
    have hle_dom : ∑' x : Lat n h, ‖(x : Rn n)‖ ^ j * ‖Φ x‖ ≤ S * pΦ := by
      refine (Summable.tsum_le_tsum (fun x ↦ ?_) (summable_norm_pow_mul_schwartz hh Φ j)
        ((summable_inv_one_add_norm_sq_pow_lattice hh).mul_left pΦ)).trans_eq
        (by rw [tsum_mul_left]; dsimp [S]; ring)
      have hb : 1 ≤ 1 + ‖(x : Rn n)‖ ^ 2 := by nlinarith [sq_nonneg ‖(x : Rn n)‖]
      have hx1 : ‖(x : Rn n)‖ ^ j ≤ (1 + ‖(x : Rn n)‖ ^ 2) ^ k :=
        (pow_le_pow_left₀ (norm_nonneg _)
          (by nlinarith [norm_nonneg (x : Rn n), sq_nonneg (‖(x : Rn n)‖ - 1 / 2)]) j).trans
          (pow_le_pow_right₀ hb hj)
      have hsem : (1 + ‖(x : Rn n)‖ ^ 2) ^ (k + (n + 1)) * ‖Φ x‖ ≤ pΦ := by
        dsimp [pΦ]; rw [schwartzLatticeSeminorm_apply]
        exact le_ciSup (schwartzLattice_range_bddAbove (k + (n + 1)) Φ) x
      calc ‖(x : Rn n)‖ ^ j * ‖Φ x‖
          ≤ (1 + ‖(x : Rn n)‖ ^ 2) ^ k * ‖Φ x‖ := mul_le_mul_of_nonneg_right hx1 (norm_nonneg _)
        _ = ((1 + ‖(x : Rn n)‖ ^ 2) ^ (k + (n + 1)) * ‖Φ x‖) *
              ((1 + ‖(x : Rn n)‖ ^ 2) ^ (n + 1))⁻¹ := by
            rw [pow_add]; field_simp
        _ ≤ pΦ * ((1 + ‖(x : Rn n)‖ ^ 2) ^ (n + 1))⁻¹ :=
            mul_le_mul_of_nonneg_right hsem (inv_nonneg.mpr (by positivity))
    calc c₀ * ‖∑' x : Lat n h, iteratedFDeriv ℝ j (fun η : Rn n ↦
          Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) η : ℂ)) • Φ x) ξ‖
        ≤ c₀ * ∑' x : Lat n h, ‖(x : Rn n)‖ ^ j * ‖Φ x‖ :=
          mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
      _ ≤ c₀ * (S * pΦ) := mul_le_mul_of_nonneg_left hle_dom (by positivity)
      _ = C * pΦ := by dsimp [C]; ring

@[simp, grind =] theorem discreteFourierSchwartzCLM_apply (n : ℕ) {h : ℝ} (hh : 0 < h)
    (Φ : SchwartzLattice n h (ClComplex n n)) (ξ : EuclideanSpace ℝ (Fin n)) :
    discreteFourierSchwartzCLM n hh Φ ξ = discreteFourierPeriodic h Φ ξ := by rfl

private noncomputable def smoothPeriodicTorusLift {n : ℕ} {h : ℝ} (hh : 0 < h)
    (g : SmoothPeriodicBrillouin n h (ClN n)) (J : BladeIdx n) (z : UnitAddTorus (Fin n)) : ℂ :=
  bladeCoordCLM n J (g (torusScaleCLE n hh (fun i ↦ (z i).out)))

private theorem smoothPeriodicTorusLift_coe {n : ℕ} {h : ℝ} (hh : 0 < h)
    (g : SmoothPeriodicBrillouin n h (ClN n)) (J : BladeIdx n) (u : Fin n → ℝ) :
    smoothPeriodicTorusLift hh g J (fun i ↦ (u i : UnitAddCircle)) =
      bladeCoordCLM n J (g (torusScaleCLE n hh u)) := by
  have hdiff : ∀ i : Fin n, ∃ m : ℤ, ((u i : UnitAddCircle)).out = u i + (m : ℝ) := fun i ↦ by
    have hq : (((u i : UnitAddCircle)).out : UnitAddCircle) = (u i : UnitAddCircle) := by simp
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp hq)
    simp only [zsmul_eq_mul, mul_one] at hm
    exact ⟨m, by linarith⟩
  choose m hm using hdiff
  have hvec : torusScaleCLE n hh (fun i ↦ ((u i : UnitAddCircle)).out) =
      torusScaleCLE n hh u + WithLp.toLp 2 (fun i ↦ (2 * Real.pi / h) * (m i : ℝ)) := by
    apply PiLp.ext; intro i
    simp only [PiLp.add_apply, torusScaleCLE_apply, hm i, mul_add]
  change bladeCoordCLM n J (g (torusScaleCLE n hh (fun i ↦ ((u i : UnitAddCircle)).out))) = _
  rw [hvec]
  change bladeCoordCLM n J (g.toFun _) = _
  rw [g.periodic' m _]
  rfl

private theorem smoothPeriodic_comp_torusScale_mem_smoothFunctions {n : ℕ} {h : ℝ} (hh : 0 < h)
    (g : SmoothPeriodicBrillouin n h (ClN n)) (J : BladeIdx n) :
    smoothPeriodicTorusLift hh g J ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) := by
  rw [TauCeti.UnitAddTorus.mem_smoothFunctions]
  have heq : (fun u : Fin n → ℝ ↦
      smoothPeriodicTorusLift hh g J (fun i ↦ (u i : UnitAddCircle))) =
      ((bladeCoordCLM n J).restrictScalars ℝ) ∘ (⇑g ∘ ⇑(torusScaleCLE n hh)) := by
    ext u; exact smoothPeriodicTorusLift_coe hh g J u
  rw [heq]
  exact ((bladeCoordCLM n J).restrictScalars ℝ).contDiff.comp
    (g.smooth'.comp (torusScaleCLE n hh).contDiff)

private theorem norm_iteratedFDeriv_torusLift_le {n : ℕ} {h : ℝ} (hh : 0 < h)
    (g : SmoothPeriodicBrillouin n h (ClN n)) (J : BladeIdx n) (j : ℕ) (u : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ j (fun x : Fin n → ℝ ↦
      smoothPeriodicTorusLift hh g J (fun i ↦ (x i : UnitAddCircle))) u‖ ≤
      ‖(torusScaleCLE n hh : (Fin n → ℝ) →L[ℝ] Rn n)‖ ^ j *
        smoothPeriodicSeminorm n h (ClN n) j g := by
  have heq : (fun x : Fin n → ℝ ↦
      smoothPeriodicTorusLift hh g J (fun i ↦ (x i : UnitAddCircle))) =
      ((bladeCoordCLM n J).restrictScalars ℝ) ∘ (⇑g ∘ ⇑(torusScaleCLE n hh)) := by
    ext x; exact smoothPeriodicTorusLift_coe hh g J x
  rw [heq]
  have hL : ContDiff ℝ ∞ (⇑g ∘ ⇑(torusScaleCLE n hh)) :=
    g.smooth'.comp (torusScaleCLE n hh).contDiff
  have hleft := ((bladeCoordCLM n J).restrictScalars ℝ).iteratedFDeriv_comp_left
    (hL.contDiffAt (x := u)) (i := j) (mod_cast le_top)
  change iteratedFDeriv ℝ j
      (⇑((bladeCoordCLM n J).restrictScalars ℝ) ∘ ⇑g ∘ ⇑(torusScaleCLE n hh)) u =
    ((bladeCoordCLM n J).restrictScalars ℝ).compContinuousMultilinearMap
      (iteratedFDeriv ℝ j (⇑g ∘ ⇑(torusScaleCLE n hh)) u) at hleft
  rw [hleft]
  refine (((bladeCoordCLM n J).restrictScalars ℝ).norm_compContinuousMultilinearMap_le _).trans ?_
  have hLnorm : ‖(bladeCoordCLM n J).restrictScalars ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
      simpa using norm_bladeCoordCLM_apply_le n J a
  have hright := (torusScaleCLE n hh).norm_iteratedFDeriv_comp_right_le (⇑g) u j
  calc ‖(bladeCoordCLM n J).restrictScalars ℝ‖ *
        ‖iteratedFDeriv ℝ j (⇑g ∘ ⇑(torusScaleCLE n hh)) u‖
      ≤ 1 * (‖(torusScaleCLE n hh : (Fin n → ℝ) →L[ℝ] Rn n)‖ ^ j *
          ‖iteratedFDeriv ℝ j ⇑g (torusScaleCLE n hh u)‖) :=
        mul_le_mul hLnorm hright (norm_nonneg _) zero_le_one
    _ ≤ ‖(torusScaleCLE n hh : (Fin n → ℝ) →L[ℝ] Rn n)‖ ^ j *
          smoothPeriodicSeminorm n h (ClN n) j g := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left
          (norm_iteratedFDeriv_le_smoothPeriodicSeminorm hh le_rfl g _) (by positivity)

private theorem discreteFourierInv_eq_mFourierCoeff_torusLift {n : ℕ} {h : ℝ} (hh : 0 < h)
    (g : SmoothPeriodicBrillouin n h (ClN n)) (J : BladeIdx n) (k : Fin n → ℤ) :
    bladeCoordCLM n J (discreteFourierInv h g (latticeEquiv n hh k)) =
      (((2 * Real.pi) ^ ((n : ℝ) / 2) / h ^ n : ℝ) : ℂ) *
        UnitAddTorus.mFourierCoeff (smoothPeriodicTorusLift hh g J) k := by
  let c : ℝ := h / (2 * Real.pi)
  have hc : 0 < c := by positivity
  let e_smul : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    (Homeomorph.smulOfNeZero c hc.ne').toMeasurableEquiv
  let e : Rn n ≃ᵐ (Fin n → ℝ) := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.trans e_smul
  have he_apply (ξ : Rn n) : e ξ = (torusScaleCLE n hh).symm ξ := by
    ext j; simp [e, e_smul, c, torusScaleCLE_symm_apply n hh]
  let torusCube : Set (Fin n → ℝ) := {u | ∀ j : Fin n, u j ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)}
  have hpre : e.symm ⁻¹' brillouinZone n h = torusCube := by
    ext u; simp only [Set.mem_preimage, torusCube, Set.mem_ofPred_eq, mem_brillouinZone_iff,
      Set.mem_Ioc]
    have h2 : e.symm u = torusScaleCLE n hh u :=
      e.injective (by rw [e.apply_symm_apply, he_apply, ContinuousLinearEquiv.symm_apply_apply])
    rw [h2]
    refine forall_congr' fun j ↦ ?_
    rw [torusScaleCLE_apply]
    constructor <;> rintro ⟨h1, h2'⟩ <;> constructor
    · have := mul_lt_mul_of_pos_left h1 (by positivity : 0 < h / (2 * Real.pi))
      have h1' : (h / (2 * Real.pi)) * -(Real.pi / h) = -1 / 2 := by field_simp [hh.ne']
      have h2'' : (h / (2 * Real.pi)) * ((2 * Real.pi / h) * u j) = u j := by field_simp [hh.ne']
      linarith
    · have := mul_le_mul_of_nonneg_left h2' (by positivity : 0 ≤ h / (2 * Real.pi))
      have h1' : (h / (2 * Real.pi)) * (Real.pi / h) = -1 / 2 + 1 := by field_simp [hh.ne']; ring
      have h2'' : (h / (2 * Real.pi)) * ((2 * Real.pi / h) * u j) = u j := by field_simp [hh.ne']
      linarith
    · have := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 * Real.pi / h)
      linarith [show (2 * Real.pi / h) * (-1 / 2) = -(Real.pi / h) by field_simp [hh.ne']]
    · have := mul_le_mul_of_nonneg_left h2' (by positivity : 0 ≤ 2 * Real.pi / h)
      linarith [show (2 * Real.pi / h) * (-1 / 2 + 1) = Real.pi / h by field_simp [hh.ne']; ring]
  have hmap : Measure.map e (volume : Measure (Rn n)) =
      ENNReal.ofReal ((2 * Real.pi / h) ^ n) • (volume : Measure (Fin n → ℝ)) := by
    change Measure.map (e_smul ∘ (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm) volume = _
    rw [← Measure.map_map e_smul.measurable (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable,
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).map_eq,
      show (⇑e_smul : (Fin n → ℝ) → (Fin n → ℝ)) = fun x ↦ c • x from rfl,
      Measure.map_addHaar_smul volume hc.ne', Module.finrank_fin_fun,
      abs_of_pos (inv_pos.mpr (pow_pos hc n)), ← inv_pow, inv_div]
  have hcont_phase : Continuous (fun ξ : Rn n ↦
      Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ (latticeEquiv n hh k : Rn n) ξ : ℂ)) •
        g ξ) :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).smul
      g.smooth'.continuous
  have hint_exp : IntegrableOn (fun ξ : Rn n ↦
      Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ (latticeEquiv n hh k : Rn n) ξ : ℂ)) •
        g ξ) (brillouinZone n h) :=
    (hcont_phase.continuousOn.integrableOn_compact (isCompact_brillouinFundCube n h)).mono_set
      brillouinZone_subset_fundCube
  have hcomm : bladeCoordCLM n J (discreteFourierInv h (⇑g) (latticeEquiv n hh k)) =
      discreteFourierInv h (fun ξ ↦ bladeCoordCLM n J (g ξ)) (latticeEquiv n hh k) := by
    rw [discreteFourierInv_def, discreteFourierInv_def, (bladeCoordCLM n J).map_smul]
    congr 1
    change ((bladeCoordCLM n J).restrictScalars ℝ) (∫ ξ in brillouinZone n h, _) = _
    rw [← ((bladeCoordCLM n J).restrictScalars ℝ).integral_comp_comm hint_exp]
    refine setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦ ?_
    change (bladeCoordCLM n J) (_ • g ξ) = _
    exact (bladeCoordCLM n J).map_smul _ _
  rw [hcomm, discreteFourierInv_def]
  have hneg : -(latticeEquiv n hh k : Rn n) = (latticeEquiv n hh (-k) : Rn n) := by
    rw [map_neg]; rfl
  have hint_eq : ∫ ξ in brillouinZone n h,
      Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ (latticeEquiv n hh k : Rn n) ξ : ℂ)) •
        bladeCoordCLM n J (g ξ) =
      ((2 * Real.pi / h) ^ n : ℝ) •
        UnitAddTorus.mFourierCoeff (smoothPeriodicTorusLift hh g J) k := by
    let F : UnitAddTorus (Fin n) → ℂ := fun z ↦
      UnitAddTorus.mFourier (-k) z * smoothPeriodicTorusLift hh g J z
    have hcomp_eq : ∀ ξ : Rn n,
        Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ (latticeEquiv n hh k : Rn n) ξ : ℂ)) •
          bladeCoordCLM n J (g ξ) = F (toTorus n h ξ) := fun ξ ↦ by
      have hexp : Complex.exp (-Complex.I *
          (@inner ℝ (Rn n) _ (latticeEquiv n hh k : Rn n) ξ : ℂ)) =
          UnitAddTorus.mFourier (-k) (toTorus n h ξ) := by
        rw [show -Complex.I * (@inner ℝ (Rn n) _ (latticeEquiv n hh k : Rn n) ξ : ℂ) =
            Complex.I * (@inner ℝ (Rn n) _ (latticeEquiv n hh (-k) : Rn n) ξ : ℂ) by
          rw [← hneg, inner_neg_left, Complex.ofReal_neg]; ring]
        exact cexp_inner_eq_mFourier hh (-k) ξ
      have hlft : smoothPeriodicTorusLift hh g J (toTorus n h ξ) = bladeCoordCLM n J (g ξ) := by
        have he1 : toTorus n h ξ = fun i ↦ ((torusScaleCLE n hh).symm ξ i : UnitAddCircle) := by
          ext i; simp [toTorus, torusScaleCLE_symm_apply n hh]
        rw [he1, smoothPeriodicTorusLift_coe hh g J, ContinuousLinearEquiv.apply_symm_apply]
      change Complex.exp (-Complex.I *
          (@inner ℝ (Rn n) _ (latticeEquiv n hh k : Rn n) ξ : ℂ)) *
          bladeCoordCLM n J (g ξ) =
        UnitAddTorus.mFourier (-k) (toTorus n h ξ) * smoothPeriodicTorusLift hh g J (toTorus n h ξ)
      rw [hexp, hlft]
    simp_rw [hcomp_eq]
    have hto : ∀ ξ : Rn n, (fun j ↦ (e ξ j : UnitAddCircle)) = toTorus n h ξ := fun ξ ↦ by
      ext j; simp [e, e_smul, c, toTorus]
    have hint := (integral_map_equiv e (μ := volume.restrict (brillouinZone n h))
      (fun u : Fin n → ℝ ↦ F (fun j ↦ (u j : UnitAddCircle)))).symm
    simp_rw [hto] at hint
    have hpre_map : Measure.map (⇑e) (volume.restrict (brillouinZone n h)) =
        (Measure.map (⇑e) volume).restrict (⇑e.symm ⁻¹' brillouinZone n h) :=
      Measure.ext fun t ht ↦ by
        rw [Measure.map_apply e.measurable ht,
          Measure.restrict_apply (e.measurable ht), Measure.restrict_apply ht,
          Measure.map_apply e.measurable
            (ht.inter (e.symm.measurable (measurableSet_brillouinZone n h)))]
        congr 1; ext ξ; simp
    rw [hint, hpre_map, hpre, hmap, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity)]
    congr 1
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact (UnitAddTorus.integral_preimage F (fun _ ↦ -1 / 2)).symm
  rw [hint_eq, ← algebraMap_smul ℂ ((2 * Real.pi / h) ^ n) _, Complex.coe_algebraMap, smul_smul,
    ← Complex.ofReal_mul, smul_eq_mul]
  congr 2
  rw [div_pow, mul_div_assoc', ← Real.rpow_natCast (2 * Real.pi) n,
    ← Real.rpow_add Real.two_pi_pos]
  congr 2; ring

private theorem smoothPeriodic_fourierInv_bound {n : ℕ} {h : ℝ} (hh : 0 < h)
    (g : SmoothPeriodicBrillouin n h (ClN n)) (M : ℕ) (x : Lat n h) :
    (1 + ‖(x : Rn n)‖ ^ 2) ^ M * ‖discreteFourierInv h g x‖ ≤
      ((1 + (n : ℝ) * h ^ 2) ^ M * (2 ^ (n + n) *
        ((2 * Real.pi) ^ ((n : ℝ) / 2) / h ^ n) * (2 ^ (2 * M + 1) *
          (1 + ‖(torusScaleCLE n hh : (Fin n → ℝ) →L[ℝ] Rn n)‖) ^ (2 * M)))) *
        smoothPeriodicSeminorm n h (ClN n) (2 * M) g := by
  let k := (latticeEquiv n hh).symm x
  have hpow_le : (1 + ‖(x : Rn n)‖ ^ 2) ^ M ≤
      (1 + (n : ℝ) * h ^ 2) ^ M * (1 + ‖k‖) ^ (2 * M) := by
    have hlat : ‖(x : Rn n)‖ ^ 2 ≤ (n : ℝ) * h ^ 2 * ‖k‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ j : Fin n, ((x : Rn n).ofLp j) ^ 2
          = ∑ j : Fin n, (h * ((k j : ℤ) : ℝ)) ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ by rw [mul_latticeEquiv_symm]
        _ ≤ ∑ _j : Fin n, (h * ‖k‖) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [mul_pow, mul_pow]
            refine mul_le_mul_of_nonneg_left (sq_le_sq.mpr ?_) (sq_nonneg h)
            simpa [Real.norm_eq_abs, Int.norm_eq_abs] using norm_le_pi_norm k j
        _ = (n : ℝ) * h ^ 2 * ‖k‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    have hk0 : 0 ≤ ‖k‖ := norm_nonneg _
    have h1 : 1 + ‖(x : Rn n)‖ ^ 2 ≤ (1 + (n : ℝ) * h ^ 2) * (1 + ‖k‖) ^ 2 := by
      have hn0 : 0 ≤ (n : ℝ) * h ^ 2 := by positivity
      nlinarith [sq_nonneg ‖k‖]
    calc (1 + ‖(x : Rn n)‖ ^ 2) ^ M
        ≤ ((1 + (n : ℝ) * h ^ 2) * (1 + ‖k‖) ^ 2) ^ M :=
          pow_le_pow_left₀ (by positivity) h1 M
      _ = (1 + (n : ℝ) * h ^ 2) ^ M * (1 + ‖k‖) ^ (2 * M) := by
          rw [mul_pow, ← pow_mul]
  have hnorm_sum : ‖discreteFourierInv h g x‖ ≤
      ∑ J : BladeIdx n, ‖bladeCoordCLM n J (discreteFourierInv h g x)‖ := by
    have hr := (clBladeBasis n n).sum_repr (discreteFourierInv h g x)
    conv_lhs => rw [← hr]
    refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun J _ ↦ ?_)
    rw [norm_smul, ← bladeCoordCLM_apply, norm_clBladeBasis, mul_one]
  let c₀ : ℝ := (2 * Real.pi) ^ ((n : ℝ) / 2) / h ^ n
  let R : ℝ := ‖(torusScaleCLE n hh : (Fin n → ℝ) →L[ℝ] Rn n)‖
  have hJ (J : BladeIdx n) :
      (1 + ‖k‖) ^ (2 * M) * ‖bladeCoordCLM n J (discreteFourierInv h g x)‖ ≤
        c₀ * (2 ^ (2 * M + 1) * ((1 + R) ^ (2 * M) *
          smoothPeriodicSeminorm n h (ClN n) (2 * M) g)) := by
    have hx_eq : x = latticeEquiv n hh k := ((latticeEquiv n hh).apply_symm_apply x).symm
    rw [hx_eq, discreteFourierInv_eq_mFourierCoeff_torusLift hh g J k, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hMbd : TauCeti.UnitAddTorus.DerivBound (2 * M)
        ((1 + R) ^ (2 * M) * smoothPeriodicSeminorm n h (ClN n) (2 * M) g)
        (smoothPeriodicTorusLift hh g J) :=
      TauCeti.UnitAddTorus.derivBound_iff.mpr fun j hj u ↦ by
        refine (norm_iteratedFDeriv_torusLift_le hh g J j u).trans ?_
        have hR : R ^ j ≤ (1 + R) ^ (2 * M) :=
          (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) j).trans
            (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hj)
        exact mul_le_mul hR (smoothPeriodicSeminorm_mono hj g) (apply_nonneg _ g) (by positivity)
    have hcd : ContDiff ℝ ((2 * M : ℕ) : ℕ∞ω) (fun u : Fin n → ℝ ↦
        smoothPeriodicTorusLift hh g J (fun i ↦ (u i : UnitAddCircle))) :=
      (TauCeti.UnitAddTorus.mem_smoothFunctions.mp
        (smoothPeriodic_comp_torusScale_mem_smoothFunctions hh g J)).of_le
        (WithTop.coe_le_coe.mpr (le_top : ((2 * M : ℕ) : ℕ∞) ≤ ⊤))
    have hcoeff := TauCeti.UnitAddTorus.one_add_norm_pow_mul_norm_mFourierCoeff_le hcd hMbd k
    calc (1 + ‖k‖) ^ (2 * M) *
          (c₀ * ‖UnitAddTorus.mFourierCoeff (smoothPeriodicTorusLift hh g J) k‖)
        = c₀ * ((1 + ‖k‖) ^ (2 * M) *
            ‖UnitAddTorus.mFourierCoeff (smoothPeriodicTorusLift hh g J) k‖) := by ring
      _ ≤ c₀ * (2 ^ (2 * M + 1) *
            ((1 + R) ^ (2 * M) * smoothPeriodicSeminorm n h (ClN n) (2 * M) g)) :=
          mul_le_mul_of_nonneg_left hcoeff (by positivity)
  have hsumJ : (1 + ‖k‖) ^ (2 * M) * ‖discreteFourierInv h g x‖ ≤
      2 ^ (n + n) * (c₀ * (2 ^ (2 * M + 1) *
        ((1 + R) ^ (2 * M) * smoothPeriodicSeminorm n h (ClN n) (2 * M) g))) := by
    calc (1 + ‖k‖) ^ (2 * M) * ‖discreteFourierInv h g x‖
        ≤ (1 + ‖k‖) ^ (2 * M) *
            ∑ J : BladeIdx n, ‖bladeCoordCLM n J (discreteFourierInv h g x)‖ :=
          mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
      _ = ∑ J : BladeIdx n,
            (1 + ‖k‖) ^ (2 * M) * ‖bladeCoordCLM n J (discreteFourierInv h g x)‖ :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ _J : BladeIdx n, c₀ * (2 ^ (2 * M + 1) *
            ((1 + R) ^ (2 * M) * smoothPeriodicSeminorm n h (ClN n) (2 * M) g)) :=
          Finset.sum_le_sum fun J _ ↦ hJ J
      _ = 2 ^ (n + n) * (c₀ * (2 ^ (2 * M + 1) *
            ((1 + R) ^ (2 * M) * smoothPeriodicSeminorm n h (ClN n) (2 * M) g))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast; ring
  calc (1 + ‖(x : Rn n)‖ ^ 2) ^ M * ‖discreteFourierInv h g x‖
      ≤ ((1 + (n : ℝ) * h ^ 2) ^ M * (1 + ‖k‖) ^ (2 * M)) * ‖discreteFourierInv h g x‖ :=
        mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
    _ = (1 + (n : ℝ) * h ^ 2) ^ M * ((1 + ‖k‖) ^ (2 * M) * ‖discreteFourierInv h g x‖) := by ring
    _ ≤ (1 + (n : ℝ) * h ^ 2) ^ M * (2 ^ (n + n) * (c₀ * (2 ^ (2 * M + 1) *
          ((1 + R) ^ (2 * M) * smoothPeriodicSeminorm n h (ClN n) (2 * M) g)))) :=
        mul_le_mul_of_nonneg_left hsumJ (by positivity)
    _ = ((1 + (n : ℝ) * h ^ 2) ^ M * (2 ^ (n + n) * c₀ * (2 ^ (2 * M + 1) *
          (1 + R) ^ (2 * M)))) * smoothPeriodicSeminorm n h (ClN n) (2 * M) g := by ring

/-- Rapid decay of the inverse discrete Fourier transform $\mathcal{F}_h^{-1} g$ of any smooth
periodic function $g \in C^\infty(Q_h; \mathbb{C}\otimes\mathcal{C}\ell_{n,n})$ ($h > 0$). -/
theorem isRapidDecayLattice_discreteFourierInv_of_smooth {n : ℕ} {h : ℝ} (hh : 0 < h)
    (g : SmoothPeriodicBrillouin n h (ClComplex n n)) :
    IsRapidDecayLattice (discreteFourierInv h g) := by
  rw [isRapidDecayLattice_iff_nat]; intro M
  refine ⟨_, mul_nonneg (by positivity) (apply_nonneg _ g), fun x ↦
    smoothPeriodic_fourierInv_bound hh g M x⟩

/-- Tempered polynomial growth of $\mathcal{F}_h^{-1} g$ for
$g \in C^\infty(Q_h; \mathbb{C}\otimes\mathcal{C}\ell_{n,n})$ ($h > 0$). -/
theorem temperedGrowth_discreteFourierInv_of_smooth {n : ℕ} {h : ℝ} (hh : 0 < h)
    (g : SmoothPeriodicBrillouin n h (ClComplex n n)) :
    IsTemperedGrowthLattice (discreteFourierInv h g) := by
  obtain ⟨C, _, hC⟩ := isRapidDecayLattice_iff_nat.mp
    (isRapidDecayLattice_discreteFourierInv_of_smooth hh g) 0
  refine isTemperedGrowthLattice_iff_nat.mpr ⟨0, C, ?_, fun x ↦ ?_⟩
  · exact (norm_nonneg _).trans (by simpa using hC 0)
  · simpa using hC x

private noncomputable def discreteFourierInvSchwartzCLM (n : ℕ) {h : ℝ} (hh : 0 < h) :
    SmoothPeriodicBrillouin n h (ClN n) →L[ℂ] SchwartzLattice n h (ClN n) :=
  let lin : SmoothPeriodicBrillouin n h (ClN n) →ₗ[ℂ] SchwartzLattice n h (ClN n) :=
    { toFun := fun g ↦
        ⟨discreteFourierInv h g, isRapidDecayLattice_discreteFourierInv_of_smooth hh g⟩
      map_add' := fun g₁ g₂ ↦ DFunLike.ext _ _ fun x ↦ by
        have hint (u : SmoothPeriodicBrillouin n h (ClN n)) : IntegrableOn (fun ξ : Rn n ↦
            Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) • u ξ)
            (brillouinZone n h) :=
          (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.inner continuous_id)))).smul
            u.smooth'.continuous).continuousOn.integrableOn_compact
            (isCompact_brillouinFundCube n h)).mono_set brillouinZone_subset_fundCube
        change discreteFourierInv h (⇑(g₁ + g₂)) x =
          discreteFourierInv h g₁ x + discreteFourierInv h g₂ x
        rw [discreteFourierInv_def, discreteFourierInv_def, discreteFourierInv_def, ← smul_add,
          ← integral_add (hint g₁) (hint g₂)]
        congr 1; refine setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦ ?_
        rw [SmoothPeriodicBrillouin.coe_add, Pi.add_apply, smul_add]
      map_smul' := fun z g ↦ by
        rw [RingHom.id_apply]; refine DFunLike.ext _ _ fun x ↦ ?_
        change discreteFourierInv h (⇑(z • g)) x = z • discreteFourierInv h g x
        rw [discreteFourierInv_def, discreteFourierInv_def, smul_comm z, ← integral_smul z]
        refine congrArg _ (setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦ ?_)
        rw [SmoothPeriodicBrillouin.coe_smul, Pi.smul_apply, smul_comm] }
  ContinuousLinearMap.mk lin <| by
    refine (smoothPeriodic_withSeminorms n h (ClN n)).continuous_of_isBounded
      (schwartzLattice_withSeminorms n h (ClN n)) lin fun M ↦ ?_
    let c₀ : ℝ := (2 * Real.pi) ^ ((n : ℝ) / 2) / h ^ n
    let R : ℝ := ‖(torusScaleCLE n hh : (Fin n → ℝ) →L[ℝ] Rn n)‖
    let C : ℝ := (1 + (n : ℝ) * h ^ 2) ^ M *
      (2 ^ (n + n) * c₀ * (2 ^ (2 * M + 1) * (1 + R) ^ (2 * M)))
    refine ⟨{2 * M}, ⟨C, by positivity⟩, fun g ↦ ?_⟩
    simp only [Seminorm.comp_apply, Finset.sup_singleton, schwartzLatticeSeminorm_apply]
    change _ ≤ C * smoothPeriodicSeminorm n h (ClN n) (2 * M) g
    exact ciSup_le fun x ↦ smoothPeriodic_fourierInv_bound hh g M x

private theorem discreteFourierPeriodic_discreteFourierInv_of_smooth {n : ℕ} {h : ℝ} (hh : 0 < h)
    (g : SmoothPeriodicBrillouin n h (ClN n)) (ξ : Rn n) :
    discreteFourierPeriodic h (discreteFourierInv h g) ξ = g ξ := by
  have hsum : Summable (fun x : Lat n h ↦
      Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) •
        discreteFourierInv h g x) :=
    Summable.of_norm_bounded
      ((isRapidDecayLattice_discreteFourierInv_of_smooth hh g).summable_norm hh)
      fun x ↦ by rw [norm_smul, norm_cexp_inner, one_mul]
  refine (clBladeBasis n n).repr.injective (Finsupp.ext fun J ↦ ?_)
  rw [← bladeCoordCLM_apply, ← bladeCoordCLM_apply, discreteFourierPeriodic_def,
    (bladeCoordCLM n J).map_smul, (bladeCoordCLM n J).map_tsum hsum]
  have hterm (k : Fin n → ℤ) :
      bladeCoordCLM n J (Complex.exp (Complex.I *
        (@inner ℝ (Rn n) _ (latticeEquiv n hh k : Rn n) ξ : ℂ)) •
        discreteFourierInv h g (latticeEquiv n hh k)) =
      (((2 * Real.pi) ^ ((n : ℝ) / 2) / h ^ n : ℝ) : ℂ) *
        (UnitAddTorus.mFourierCoeff (smoothPeriodicTorusLift hh g J) k *
          UnitAddTorus.mFourier k (toTorus n h ξ)) := by
    rw [(bladeCoordCLM n J).map_smul, cexp_inner_eq_mFourier hh k ξ,
      discreteFourierInv_eq_mFourierCoeff_torusLift hh g J k, smul_eq_mul]; ring
  have hs : HasSum (fun k : Fin n → ℤ ↦
      UnitAddTorus.mFourierCoeff (smoothPeriodicTorusLift hh g J) k *
        UnitAddTorus.mFourier k (toTorus n h ξ))
      (smoothPeriodicTorusLift hh g J (toTorus n h ξ)) := by
    have hhas := (TauCeti.UnitAddTorus.hasSum_mFourierCoeff_smul_mFourier
      (smoothPeriodic_comp_torusScale_mem_smoothFunctions hh g J)).map
      (ContinuousLinearMap.proj (R := ℂ) (toTorus n h ξ))
      (ContinuousLinearMap.proj (R := ℂ) (toTorus n h ξ)).continuous
    change HasSum (fun k : Fin n → ℤ ↦
      (UnitAddTorus.mFourierCoeff (smoothPeriodicTorusLift hh g J) k •
        ⇑(UnitAddTorus.mFourier k)) (toTorus n h ξ))
      (smoothPeriodicTorusLift hh g J (toTorus n h ξ)) at hhas
    simpa [smul_eq_mul] using hhas
  rw [← (latticeEquiv n hh).toEquiv.tsum_eq]
  change _ • ∑' k : Fin n → ℤ, bladeCoordCLM n J (Complex.exp (Complex.I *
      (@inner ℝ (Rn n) _ (latticeEquiv n hh k : Rn n) ξ : ℂ)) •
      discreteFourierInv h g (latticeEquiv n hh k)) = _
  simp_rw [hterm]
  rw [tsum_mul_left, hs.tsum_eq, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
  have hconst : (h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)) *
      ((2 * Real.pi) ^ ((n : ℝ) / 2) / h ^ n) = 1 := by
    have hh0 : h ^ n ≠ 0 := pow_ne_zero n hh.ne'
    have hpi0 : (2 * Real.pi) ^ ((n : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos Real.two_pi_pos _).ne'
    field_simp [hh0, hpi0]
  rw [hconst, Complex.ofReal_one, one_mul]
  have he1 : toTorus n h ξ = fun i ↦ ((torusScaleCLE n hh).symm ξ i : UnitAddCircle) := by
    ext i; simp [toTorus, torusScaleCLE_symm_apply n hh]
  rw [he1, smoothPeriodicTorusLift_coe hh g J, ContinuousLinearEquiv.apply_symm_apply]

/-- Topological $\mathbb{C}$-linear isomorphism
$\mathcal{F}_h : \mathcal{S}(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})
\simeq_L C^\infty(Q_h; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$ when $h > 0$. -/
noncomputable def discreteFourierSchwartzEquiv (n : ℕ) {h : ℝ} (hh : 0 < h) :
    SchwartzLattice n h (ClComplex n n) ≃L[ℂ] SmoothPeriodicBrillouin n h (ClComplex n n) where
  toLinearEquiv :=
    { toFun := discreteFourierSchwartzCLM n hh
      map_add' := (discreteFourierSchwartzCLM n hh).map_add
      map_smul' := (discreteFourierSchwartzCLM n hh).map_smul
      invFun := discreteFourierInvSchwartzCLM n hh
      left_inv := fun Φ ↦ DFunLike.ext _ _ fun x ↦ by
        change discreteFourierInv h (discreteFourierPeriodic h Φ) x = Φ x
        exact discreteFourierInv_discreteFourierPeriodic hh (Φ.2.summable_norm hh) x
      right_inv := fun g ↦ DFunLike.ext _ _ fun ξ ↦ by
        change discreteFourierPeriodic h (discreteFourierInv h g) ξ = g ξ
        exact discreteFourierPeriodic_discreteFourierInv_of_smooth hh g ξ }
  continuous_toFun := (discreteFourierSchwartzCLM n hh).continuous
  continuous_invFun := (discreteFourierInvSchwartzCLM n hh).continuous

@[simp, grind =] theorem discreteFourierSchwartzEquiv_apply (n : ℕ) {h : ℝ} (hh : 0 < h)
    (Φ : SchwartzLattice n h (ClComplex n n)) (ξ : EuclideanSpace ℝ (Fin n)) :
    discreteFourierSchwartzEquiv n hh Φ ξ = discreteFourierPeriodic h Φ ξ := by rfl

@[simp, grind =] theorem discreteFourierSchwartzEquiv_symm_apply (n : ℕ) {h : ℝ} (hh : 0 < h)
    (g : SmoothPeriodicBrillouin n h (ClComplex n n)) (x : latticeSubgroup n h) :
    (discreteFourierSchwartzEquiv n hh).symm g x = discreteFourierInv h g x := by rfl

/-- On the Brillouin zone $Q_h$, `discreteFourierSchwartzEquiv n hh Φ` agrees pointwise with
`discreteFourier h Φ`. -/
theorem discreteFourierSchwartz_eq_discreteFourier_of_mem {n : ℕ} {h : ℝ} (hh : 0 < h)
    (Φ : SchwartzLattice n h (ClComplex n n)) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ brillouinZone n h) :
    discreteFourierSchwartzEquiv n hh Φ ξ = discreteFourier h Φ ξ := by
  rw [discreteFourierSchwartzEquiv_apply, discreteFourier_of_mem Φ hξ]

/-! ### 3. Brillouin-Zone Distributions $C^\infty(Q_h)'$ and Parseval Duality Equivalence -/

/-- Right Clifford multiplication $f \mapsto (\xi \mapsto f(\xi) b)$ on
`SmoothPeriodicBrillouin n h (ClComplex p q)`. -/
noncomputable def smoothMulRight {n p q : ℕ} {h : ℝ}
    (f : SmoothPeriodicBrillouin n h (ClComplex p q)) (b : ClComplex p q) :
    SmoothPeriodicBrillouin n h (ClComplex p q) :=
  SmoothPeriodicBrillouin.compCLM (clMulRightCLM b) f

@[simp, grind =] theorem smoothMulRight_apply {n p q : ℕ} {h : ℝ}
    (f : SmoothPeriodicBrillouin n h (ClComplex p q)) (b : ClComplex p q)
    (ξ : EuclideanSpace ℝ (Fin n)) : smoothMulRight f b ξ = f ξ * b := by
  change (clMulRightCLM b) (f ξ) = f ξ * b
  rw [clMulRightCLM_apply]

/-- Space $C^\infty(Q_h; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})'$ of continuous
right-Clifford-anti-linear functionals on `SmoothPeriodicBrillouin n h (ClComplex n n)`. -/
@[ext] structure DistBrillouin (n : ℕ) (h : ℝ) where
  /-- Action on a smooth periodic test function. -/
  toFun : SmoothPeriodicBrillouin n h (ClComplex n n) → ClComplex n n
  /-- Additivity in the test function. -/
  map_add' : ∀ f₁ f₂, toFun (f₁ + f₂) = toFun f₁ + toFun f₂
  /-- Right Clifford sesquilinearity $\Lambda(f b) = b^\dagger \Lambda(f)$. -/
  map_mul_right' : ∀ (f : SmoothPeriodicBrillouin n h (ClComplex n n)) (b : ClComplex n n),
    toFun (smoothMulRight f b) = dagConj b * toFun f
  /-- Continuity for the `WithSeminorms` topology on `SmoothPeriodicBrillouin`. -/
  continuous' : Continuous toFun

namespace DistBrillouin
variable {n : ℕ} {h : ℝ}

instance instFunLike : FunLike (DistBrillouin n h)
    (SmoothPeriodicBrillouin n h (ClComplex n n)) (ClComplex n n) where
  coe := toFun; coe_injective := by rintro ⟨⟩ ⟨⟩ hfg; congr

@[simp] theorem map_add (Λ : DistBrillouin n h)
    (f₁ f₂ : SmoothPeriodicBrillouin n h (ClComplex n n)) : Λ (f₁ + f₂) = Λ f₁ + Λ f₂ :=
  Λ.map_add' f₁ f₂

@[simp] theorem map_zero (Λ : DistBrillouin n h) : Λ 0 = 0 := by
  have h0 : Λ 0 + 0 = Λ 0 + Λ 0 := by
    rw [add_zero]; exact (by rw [zero_add] : Λ (0 + 0) = Λ 0).symm.trans (Λ.map_add 0 0)
  exact (add_left_cancel h0).symm

@[simp] theorem map_mul_right (Λ : DistBrillouin n h)
    (f : SmoothPeriodicBrillouin n h (ClComplex n n)) (b : ClComplex n n) :
    Λ (smoothMulRight f b) = dagConj b * Λ f := Λ.map_mul_right' f b

@[simp] theorem map_smul_conj (Λ : DistBrillouin n h) (z : ℂ)
    (f : SmoothPeriodicBrillouin n h (ClComplex n n)) :
    Λ (z • f) = starRingEnd ℂ z • Λ f := by
  have heq : z • f = smoothMulRight f (algebraMap ℂ (ClN n) z) := DFunLike.ext _ _ fun ξ ↦ by
    rw [SmoothPeriodicBrillouin.coe_smul, Pi.smul_apply, smoothMulRight_apply,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  rw [heq, Λ.map_mul_right, dagConj_algebraMap, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]

/-- Continuity of `Λ : DistBrillouin n h` on `SmoothPeriodicBrillouin`. -/
theorem continuous (Λ : DistBrillouin n h) : Continuous Λ := Λ.continuous'

noncomputable instance instZero : Zero (DistBrillouin n h) :=
  ⟨⟨0, fun _ _ ↦ by simp, fun _ _ ↦ by simp, continuous_const⟩⟩

noncomputable instance instAdd : Add (DistBrillouin n h) :=
  ⟨fun Λ₁ Λ₂ ↦ ⟨⇑Λ₁ + ⇑Λ₂, fun _ _ ↦ by simp only [Pi.add_apply, map_add]; abel,
    fun _ _ ↦ by simp only [Pi.add_apply, map_mul_right, mul_add],
    Λ₁.continuous.add Λ₂.continuous⟩⟩

noncomputable instance instNeg : Neg (DistBrillouin n h) :=
  ⟨fun Λ ↦ ⟨-⇑Λ, fun _ _ ↦ by simp only [Pi.neg_apply, map_add]; abel,
    fun _ _ ↦ by simp only [Pi.neg_apply, map_mul_right, mul_neg], Λ.continuous.neg⟩⟩

noncomputable instance instSub : Sub (DistBrillouin n h) :=
  ⟨fun Λ₁ Λ₂ ↦ ⟨⇑Λ₁ - ⇑Λ₂, fun _ _ ↦ by simp only [Pi.sub_apply, map_add]; abel,
    fun _ _ ↦ by simp only [Pi.sub_apply, map_mul_right, mul_sub],
    Λ₁.continuous.sub Λ₂.continuous⟩⟩

noncomputable instance instSMulComplex : SMul ℂ (DistBrillouin n h) :=
  ⟨fun z Λ ↦ ⟨z • ⇑Λ, fun _ _ ↦ by simp only [Pi.smul_apply, map_add, smul_add],
    fun _ _ ↦ by simp only [Pi.smul_apply, map_mul_right, mul_smul_comm],
    Λ.continuous.const_smul z⟩⟩

noncomputable instance instSMulNat : SMul ℕ (DistBrillouin n h) :=
  ⟨fun m Λ ↦ ⟨m • ⇑Λ, fun _ _ ↦ by simp only [Pi.smul_apply, map_add, nsmul_add],
    fun f b ↦ by
      simp only [Pi.smul_apply, map_mul_right, ← Nat.cast_smul_eq_nsmul ℂ, mul_smul_comm],
    by
      have h1 : m • ⇑Λ = (m : ℂ) • ⇑Λ := funext fun _ ↦ (Nat.cast_smul_eq_nsmul ℂ m _).symm
      rw [h1]; exact Λ.continuous.const_smul (m : ℂ)⟩⟩

noncomputable instance instSMulInt : SMul ℤ (DistBrillouin n h) :=
  ⟨fun m Λ ↦ ⟨m • ⇑Λ, fun _ _ ↦ by simp only [Pi.smul_apply, map_add, zsmul_add],
    fun f b ↦ by
      simp only [Pi.smul_apply, map_mul_right, ← Int.cast_smul_eq_zsmul ℂ, mul_smul_comm],
    by
      have h1 : m • ⇑Λ = (m : ℂ) • ⇑Λ := funext fun _ ↦ (Int.cast_smul_eq_zsmul ℂ m _).symm
      rw [h1]; exact Λ.continuous.const_smul (m : ℂ)⟩⟩

@[simp] theorem coe_zero : ⇑(0 : DistBrillouin n h) = 0 := by rfl
@[simp] theorem coe_add (Λ₁ Λ₂ : DistBrillouin n h) : ⇑(Λ₁ + Λ₂) = ⇑Λ₁ + ⇑Λ₂ := by rfl
@[simp] theorem coe_neg (Λ : DistBrillouin n h) : ⇑(-Λ) = -⇑Λ := by rfl
@[simp] theorem coe_sub (Λ₁ Λ₂ : DistBrillouin n h) : ⇑(Λ₁ - Λ₂) = ⇑Λ₁ - ⇑Λ₂ := by rfl
@[simp] theorem coe_smul (z : ℂ) (Λ : DistBrillouin n h) : ⇑(z • Λ) = z • ⇑Λ := by rfl
@[simp, grind =] theorem zero_apply (f : SmoothPeriodicBrillouin n h (ClComplex n n)) :
    (0 : DistBrillouin n h) f = 0 := by rfl
@[simp, grind =] theorem add_apply (Λ₁ Λ₂ : DistBrillouin n h)
    (f : SmoothPeriodicBrillouin n h (ClComplex n n)) : (Λ₁ + Λ₂) f = Λ₁ f + Λ₂ f := by rfl
@[simp, grind =] theorem neg_apply (Λ : DistBrillouin n h)
    (f : SmoothPeriodicBrillouin n h (ClComplex n n)) : (-Λ) f = -Λ f := by rfl
@[simp, grind =] theorem sub_apply (Λ₁ Λ₂ : DistBrillouin n h)
    (f : SmoothPeriodicBrillouin n h (ClComplex n n)) : (Λ₁ - Λ₂) f = Λ₁ f - Λ₂ f := by rfl
@[simp, grind =] theorem smul_apply (z : ℂ) (Λ : DistBrillouin n h)
    (f : SmoothPeriodicBrillouin n h (ClComplex n n)) : (z • Λ) f = z • Λ f := by rfl

noncomputable instance instAddCommGroup : AddCommGroup (DistBrillouin n h) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModuleComplex : Module ℂ (DistBrillouin n h) :=
  DFunLike.coe_injective.module ℂ
    (AddMonoidHom.mk' (fun Λ : DistBrillouin n h ↦ ⇑Λ) coe_add) coe_smul
end DistBrillouin

private theorem integrableOn_dagConj_mul_smooth {n : ℕ} {h : ℝ}
    (f g : SmoothPeriodicBrillouin n h (ClN n)) :
    IntegrableOn (fun ξ ↦ dagConj (f ξ) * g ξ) (brillouinZone n h) := by
  have hcont : Continuous (fun ξ : Rn n ↦ dagConj (f ξ) * g ξ) := by
    have hf : Continuous (fun ξ : Rn n ↦ dagConj (f ξ)) := by
      rw [show (fun ξ : Rn n ↦ dagConj (f ξ)) = (dagConjRealCLE n n) ∘ ⇑f from
        funext fun ξ ↦ (dagConjRealCLE_apply n n (f ξ)).symm]
      exact (dagConjRealCLE n n).continuous.comp f.smooth'.continuous
    exact hf.mul g.smooth'.continuous
  exact (hcont.continuousOn.integrableOn_compact (isCompact_brillouinFundCube n h)).mono_set
    brillouinZone_subset_fundCube

private theorem qhInner_add_smooth {n : ℕ} {h : ℝ}
    (f₁ f₂ g : SmoothPeriodicBrillouin n h (ClN n)) :
    qhInner h (⇑(f₁ + f₂)) g = qhInner h f₁ g + qhInner h f₂ g := by
  rw [qhInner_def, qhInner_def, qhInner_def,
    ← integral_add (integrableOn_dagConj_mul_smooth f₁ g) (integrableOn_dagConj_mul_smooth f₂ g)]
  refine setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦ ?_
  rw [SmoothPeriodicBrillouin.coe_add, Pi.add_apply, map_add, add_mul]

private theorem smoothToDistBrillouin_continuous_apply {n : ℕ} {h : ℝ} (hh : 0 < h)
    (g : SmoothPeriodicBrillouin n h (ClN n)) :
    Continuous (fun f : SmoothPeriodicBrillouin n h (ClN n) ↦ qhInner h f g) := by
  let realLin : SmoothPeriodicBrillouin n h (ClN n) →ₗ[ℝ] ClN n :=
    { toFun := fun f ↦ qhInner h f g
      map_add' := fun f₁ f₂ ↦ qhInner_add_smooth f₁ f₂ g
      map_smul' := fun r f ↦ by
        change qhInner h (⇑(r • f)) g = r • qhInner h f g
        rw [qhInner_def, qhInner_def, clComplex_real_smul r, ← integral_smul]
        refine setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦ ?_
        rw [SmoothPeriodicBrillouin.coe_real_smul, Pi.smul_apply, ← clComplex_real_smul r,
          ← dagConjRealCLE_apply, map_smul, dagConjRealCLE_apply, clComplex_real_smul r,
          smul_mul_assoc, clComplex_real_smul r] }
  let Mg : ℝ := smoothPeriodicSeminorm n h (ClN n) 0 g
  let volQ : ℝ := (2 * Real.pi / h) ^ n
  let C : ℝ := volQ * Real.sqrt (2 ^ (n + n)) * Mg
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (apply_nonneg _ g)
  refine (smoothPeriodic_withSeminorms_real n h (ClN n)).continuous_normedSpace_rng (ClN n)
    realLin ⟨{0}, ⟨C, hC⟩, fun f ↦ ?_⟩
  simp only [Seminorm.comp_apply, coe_normSeminorm, Finset.sup_singleton]
  change ‖qhInner h f g‖ ≤ C * smoothPeriodicSeminorm n h (ClN n) 0 f
  rw [qhInner_def]
  have hpt : ∀ ξ ∈ brillouinZone n h, ‖dagConj (f ξ) * g ξ‖ ≤
      (Real.sqrt (2 ^ (n + n)) * Mg) * smoothPeriodicSeminorm n h (ClN n) 0 f := fun ξ _ ↦ by
    calc ‖dagConj (f ξ) * g ξ‖
        ≤ Real.sqrt (2 ^ (n + n)) * ‖f ξ‖ * ‖g ξ‖ := by
          simpa [norm_dagConj] using norm_mul_le (dagConj (f ξ)) (g ξ)
      _ ≤ Real.sqrt (2 ^ (n + n)) * smoothPeriodicSeminorm n h (ClN n) 0 f * Mg :=
          mul_le_mul (mul_le_mul_of_nonneg_left (norm_apply_le_smoothPeriodicSeminorm hh f 0 ξ)
            (Real.sqrt_nonneg _)) (norm_apply_le_smoothPeriodicSeminorm hh g 0 ξ)
            (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (apply_nonneg _ f))
      _ = (Real.sqrt (2 ^ (n + n)) * Mg) * smoothPeriodicSeminorm n h (ClN n) 0 f := by ring
  refine (norm_setIntegral_le_of_norm_le_const ?_ hpt).trans_eq ?_
  · exact (measure_mono brillouinZone_subset_fundCube).trans_lt
      (isCompact_brillouinFundCube n h).measure_lt_top
  · rw [Measure.real_def, volume_brillouinZone n hh, ENNReal.toReal_ofReal (by positivity)]
    dsimp [C, volQ]; ring

/-- Canonical injective $\mathbb{C}$-linear embedding
$C^\infty(Q_h; \mathbb{C} \otimes \mathcal{C}\ell_{n,n}) \hookrightarrow
C^\infty(Q_h; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})'$ via
$g \mapsto (f \mapsto \langle f, g \rangle_{Q_h})$ ($h > 0$). -/
noncomputable def smoothToDistBrillouin (n : ℕ) {h : ℝ} (hh : 0 < h) :
    SmoothPeriodicBrillouin n h (ClComplex n n) →ₗ[ℂ] DistBrillouin n h where
  toFun g :=
    { toFun := fun f ↦ qhInner h f g
      map_add' := fun f₁ f₂ ↦ qhInner_add_smooth f₁ f₂ g
      map_mul_right' := fun f b ↦ by
        rw [show ⇑(smoothMulRight f b) = fun ξ ↦ f ξ * b by ext ξ; simp]
        exact qhInner_mul_left_dagConj h (integrableOn_dagConj_mul_smooth f g) b
      continuous' := smoothToDistBrillouin_continuous_apply hh g }
  map_add' g₁ g₂ := DFunLike.ext _ _ fun f ↦ by
    rw [DistBrillouin.add_apply]
    change qhInner h f (⇑(g₁ + g₂)) = qhInner h f g₁ + qhInner h f g₂
    rw [qhInner_def, qhInner_def, qhInner_def,
      ← integral_add (integrableOn_dagConj_mul_smooth f g₁)
        (integrableOn_dagConj_mul_smooth f g₂)]
    refine setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦ ?_
    rw [SmoothPeriodicBrillouin.coe_add, Pi.add_apply, mul_add]
  map_smul' z g := by
    rw [RingHom.id_apply]; refine DFunLike.ext _ _ fun f ↦ ?_
    rw [DistBrillouin.smul_apply]
    change qhInner h f (⇑(z • g)) = z • qhInner h f g
    rw [qhInner_def, qhInner_def, ← integral_smul z]
    refine setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦ ?_
    rw [SmoothPeriodicBrillouin.coe_smul, Pi.smul_apply, mul_smul_comm]

@[simp, grind =] theorem smoothToDistBrillouin_apply (n : ℕ) {h : ℝ} (hh : 0 < h)
    (g f : SmoothPeriodicBrillouin n h (ClComplex n n)) :
    smoothToDistBrillouin n hh g f = qhInner h f g := by rfl

/-- Injectivity of `smoothToDistBrillouin` when $h > 0$. -/
theorem smoothToDistBrillouin_injective (n : ℕ) {h : ℝ} (hh : 0 < h) :
    Function.Injective (smoothToDistBrillouin n hh) := by
  intro g₁ g₂ hfg
  have hzero : qhInner h (⇑(g₁ - g₂)) (⇑(g₁ - g₂)) = 0 := by
    have h1 := congrArg (fun Λ : DistBrillouin n h ↦ Λ (g₁ - g₂)) hfg
    simp only [smoothToDistBrillouin_apply] at h1
    have hsub : qhInner h (⇑(g₁ - g₂)) (⇑(g₁ - g₂)) =
        qhInner h (⇑(g₁ - g₂)) g₁ - qhInner h (⇑(g₁ - g₂)) g₂ := by
      rw [qhInner_def, qhInner_def, qhInner_def,
        ← integral_sub (integrableOn_dagConj_mul_smooth (g₁ - g₂) g₁)
          (integrableOn_dagConj_mul_smooth (g₁ - g₂) g₂)]
      refine setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦ ?_
      rw [SmoothPeriodicBrillouin.coe_sub, Pi.sub_apply, mul_sub]
    rw [hsub, h1, sub_self]
  have hmem : MemLp (⇑(g₁ - g₂)) 2 (Measure.restrict volume (brillouinZone n h)) := by
    have hcont : Continuous (fun ξ : Rn n ↦ (g₁ - g₂) ξ) := (g₁ - g₂).smooth'.continuous
    have hm2 : MemLp (fun ξ : Rn n ↦ ‖(g₁ - g₂) ξ‖ ^ 2) 1
        (Measure.restrict volume (brillouinZone n h)) :=
      memLp_one_iff_integrable.mpr <|
        ((hcont.norm.pow 2).continuousOn.integrableOn_compact
          (isCompact_brillouinFundCube n h)).mono_set brillouinZone_subset_fundCube
    exact (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr
      (memLp_one_iff_integrable.mp hm2)
  have hL2 : hmem.toLp (⇑(g₁ - g₂)) = 0 := by
    have hsp : scalarPart (qhInner h (hmem.toLp (⇑(g₁ - g₂))) (hmem.toLp (⇑(g₁ - g₂)))) = 0 := by
      have hae : (hmem.toLp (⇑(g₁ - g₂)) : Rn n → ClN n) =ᵐ[
          Measure.restrict volume (brillouinZone n h)] ⇑(g₁ - g₂) := MemLp.coeFn_toLp hmem
      rw [qhInner_congr_ae hae hae, hzero, map_zero]
    rw [scalarPart_qhInner_eq_inner, inner_self_eq_zero] at hsp
    exact hsp
  have hae0 : (⇑(g₁ - g₂) : Rn n → ClN n) =ᵐ[Measure.restrict volume (brillouinZone n h)] 0 := by
    have h1 := (MemLp.coeFn_toLp hmem).symm
    have h2 : (hmem.toLp (⇑(g₁ - g₂)) : Rn n → ClN n) =ᵐ[
        Measure.restrict volume (brillouinZone n h)] 0 := by
      rw [hL2]; exact Lp.coeFn_zero _ _ _
    exact h1.trans h2
  let openBox : Set (Rn n) :=
    {ξ | ∀ j : Fin n, ξ.ofLp j ∈ Set.Ioo (-(Real.pi / h)) (Real.pi / h)}
  have hopen_sub : openBox ⊆ brillouinZone n h := fun ξ hξ ↦
    mem_brillouinZone_iff.mpr fun j ↦ ⟨(hξ j).1, (hξ j).2.le⟩
  have hisOpen : IsOpen openBox := by
    rw [show openBox = ⋂ j : Fin n, (fun ξ : Rn n ↦ ξ.ofLp j) ⁻¹'
        Set.Ioo (-(Real.pi / h)) (Real.pi / h) by ext ξ; simp [openBox]]
    exact isOpen_iInter_of_finite fun j ↦
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j)
  have hzero_open : ∀ ξ ∈ openBox, (g₁ - g₂) ξ = 0 := by
    have hae_box : (⇑(g₁ - g₂) : Rn n → ClN n) =ᵐ[Measure.restrict volume openBox] 0 :=
      ae_mono (Measure.restrict_mono hopen_sub le_rfl) hae0
    have heqOn := Measure.eqOn_of_ae_eq (μ := volume) (s := openBox) hae_box
      (g₁ - g₂).smooth'.continuous.continuousOn continuousOn_const
      (by rw [hisOpen.interior_eq]; exact subset_closure)
    exact fun ξ hξ ↦ heqOn hξ
  have hzero_cube : ∀ ξ ∈ brillouinFundCube n h, (g₁ - g₂) ξ = 0 := by
    have hclos : brillouinFundCube n h ⊆ closure openBox := by
      let eL : Rn n ≃ₜ (Fin n → ℝ) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toHomeomorph
      have h1 : openBox = eL ⁻¹'
          Set.pi Set.univ (fun _ ↦ Set.Ioo (-(Real.pi / h)) (Real.pi / h)) := by
        ext ξ; simp only [openBox, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi,
          Set.mem_univ, forall_true_left]; rfl
      have h2 : brillouinFundCube n h = eL ⁻¹'
          Set.pi Set.univ (fun _ ↦ Set.Icc (-(Real.pi / h)) (Real.pi / h)) := by
        ext ξ; simp only [brillouinFundCube, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi,
          Set.mem_univ, forall_true_left, abs_of_pos (div_pos Real.pi_pos hh)]; rfl
      rw [h1, h2, ← eL.preimage_closure, closure_pi_set,
        closure_Ioo (neg_lt_self (div_pos Real.pi_pos hh)).ne]
    have hclosed : IsClosed {η : Rn n | (g₁ - g₂) η = 0} :=
      isClosed_eq (g₁ - g₂).smooth'.continuous continuous_const
    exact fun ξ hξ ↦ hclosed.closure_subset_iff.mpr hzero_open (hclos hξ)
  refine sub_eq_zero.mp (DFunLike.ext _ _ fun ξ ↦ ?_)
  obtain ⟨k, hk⟩ := exists_translate_mem_brillouinFundCube hh ξ
  change (g₁ - g₂) ξ = 0
  have hper := (g₁ - g₂).periodic' k ξ
  change (g₁ - g₂) (ξ + WithLp.toLp 2 fun j ↦ 2 * Real.pi / h * ↑(k j)) = (g₁ - g₂) ξ at hper
  rw [← hper]
  exact hzero_cube _ hk

/-- Parseval Fourier duality isomorphism
$C^\infty(Q_h; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})' \simeq_{\mathbb{C}}
\mathcal{S}'(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$ ($h > 0$). -/
noncomputable def discreteFourierDistEquiv (n : ℕ) {h : ℝ} (hh : 0 < h) :
    DistBrillouin n h ≃ₗ[ℂ] TemperedDistLattice n h where
  toFun Λ :=
    { toFun := fun Φ ↦ Λ (discreteFourierSchwartzEquiv n hh Φ)
      map_add' := fun Φ₁ Φ₂ ↦ by rw [map_add, Λ.map_add]
      map_mul_right' := fun Φ b ↦ by
        have hmul : discreteFourierSchwartzEquiv n hh (schwartzMulRight Φ b) =
            smoothMulRight (discreteFourierSchwartzEquiv n hh Φ) b :=
          DFunLike.ext _ _ fun ξ ↦ by
            rw [discreteFourierSchwartzEquiv_apply, smoothMulRight_apply,
              discreteFourierSchwartzEquiv_apply, discreteFourierPeriodic_def,
              discreteFourierPeriodic_def]
            have hsum_exp : Summable (fun x : Lat n h ↦
                Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) • Φ x) :=
              Summable.of_norm_bounded (Φ.2.summable_norm hh) fun x ↦ by
                rw [norm_smul, norm_cexp_inner, one_mul]; exact le_rfl
            rw [← clMulRightCLM_apply b (((h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) •
              ∑' x : Lat n h, Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) •
                Φ x)]
            rw [(clMulRightCLM b).map_smul, (clMulRightCLM b).map_tsum hsum_exp]
            refine congrArg _ (tsum_congr fun x ↦ ?_)
            rw [clMulRightCLM_apply, schwartzMulRight_apply, smul_mul_assoc]
        rw [hmul, Λ.map_mul_right]
      continuous' := Λ.continuous.comp (discreteFourierSchwartzEquiv n hh).continuous }
  map_add' _ _ := DFunLike.ext _ _ fun _ ↦ rfl
  map_smul' _ _ := DFunLike.ext _ _ fun _ ↦ rfl
  invFun T :=
    { toFun := fun f ↦ T ((discreteFourierSchwartzEquiv n hh).symm f)
      map_add' := fun f₁ f₂ ↦ by rw [map_add, T.map_add]
      map_mul_right' := fun f b ↦ by
        have hmul : (discreteFourierSchwartzEquiv n hh).symm (smoothMulRight f b) =
            schwartzMulRight ((discreteFourierSchwartzEquiv n hh).symm f) b := by
          apply (discreteFourierSchwartzEquiv n hh).injective
          rw [ContinuousLinearEquiv.apply_symm_apply]
          refine DFunLike.ext _ _ fun ξ ↦ ?_
          rw [smoothMulRight_apply, discreteFourierSchwartzEquiv_apply]
          set hg := (discreteFourierSchwartzEquiv n hh).symm f
          have hsum_exp : Summable (fun x : Lat n h ↦
              Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) • hg x) :=
            Summable.of_norm_bounded (hg.2.summable_norm hh) fun x ↦ by
              rw [norm_smul, norm_cexp_inner, one_mul]; exact le_rfl
          have hrhs : discreteFourierPeriodic h (⇑(schwartzMulRight hg b)) ξ =
              discreteFourierPeriodic h hg ξ * b := by
            rw [discreteFourierPeriodic_def, discreteFourierPeriodic_def]
            rw [← clMulRightCLM_apply b (((h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) •
              ∑' x : Lat n h, Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) •
                hg x)]
            rw [(clMulRightCLM b).map_smul, (clMulRightCLM b).map_tsum hsum_exp]
            refine congrArg _ (tsum_congr fun x ↦ ?_)
            rw [clMulRightCLM_apply, schwartzMulRight_apply, smul_mul_assoc]
          have happly : discreteFourierPeriodic h hg ξ = f ξ := by
            have h1 := congrArg (fun u : SmoothPeriodicBrillouin n h (ClN n) ↦ u ξ)
              ((discreteFourierSchwartzEquiv n hh).apply_symm_apply f)
            simpa only [discreteFourierSchwartzEquiv_apply] using h1
          change f ξ * b = discreteFourierPeriodic h (⇑(schwartzMulRight hg b)) ξ
          rw [hrhs, happly]
        rw [hmul, T.map_mul_right]
      continuous' := T.continuous.comp (discreteFourierSchwartzEquiv n hh).symm.continuous }
  left_inv Λ := DFunLike.ext _ _ fun f ↦ by
    change Λ (discreteFourierSchwartzEquiv n hh ((discreteFourierSchwartzEquiv n hh).symm f)) = Λ f
    rw [ContinuousLinearEquiv.apply_symm_apply]
  right_inv T := DFunLike.ext _ _ fun Φ ↦ by
    change T ((discreteFourierSchwartzEquiv n hh).symm
      (discreteFourierSchwartzEquiv n hh Φ)) = T Φ
    rw [ContinuousLinearEquiv.symm_apply_apply]

@[simp, grind =] theorem discreteFourierDistEquiv_apply (n : ℕ) {h : ℝ} (hh : 0 < h)
    (Λ : DistBrillouin n h) (Φ : SchwartzLattice n h (ClComplex n n)) :
    discreteFourierDistEquiv n hh Λ Φ = Λ (discreteFourierSchwartzEquiv n hh Φ) := by rfl

@[simp, grind =] theorem discreteFourierDistEquiv_symm_apply (n : ℕ) {h : ℝ} (hh : 0 < h)
    (T : TemperedDistLattice n h) (f : SmoothPeriodicBrillouin n h (ClComplex n n)) :
    (discreteFourierDistEquiv n hh).symm T f =
      T ((discreteFourierSchwartzEquiv n hh).symm f) := by rfl

/-- Parseval duality on smooth momentum functions:
$\mathcal{F}_h(\Lambda_g)(\Phi) = \langle \mathcal{F}_h \Phi, g \rangle_{Q_h}
= \langle \Phi, \mathcal{F}_h^{-1} g \rangle_h$ for $g \in C^\infty(Q_h)$ ($h > 0$). -/
theorem discreteFourierDistEquiv_smooth (n : ℕ) {h : ℝ} (hh : 0 < h)
    (g : SmoothPeriodicBrillouin n h (ClComplex n n))
    (Φ : SchwartzLattice n h (ClComplex n n)) :
    discreteFourierDistEquiv n hh (smoothToDistBrillouin n hh g) Φ =
      lpInner h Φ (discreteFourierInv h g) := by
  rw [discreteFourierDistEquiv_apply, smoothToDistBrillouin_apply]
  have hae : (⇑(discreteFourierSchwartzEquiv n hh Φ) : Rn n → ClN n) =ᵐ[
      Measure.restrict volume (brillouinZone n h)] discreteFourier h Φ := by
    filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h)] with ξ hξ
    exact discreteFourierSchwartz_eq_discreteFourier_of_mem hh Φ hξ
  rw [qhInner_congr_ae hae EventuallyEq.rfl]
  exact qhInner_discreteFourier_schwartz_eq_lpInner hh Φ
    ((g.smooth'.continuous.continuousOn.integrableOn_compact
      (isCompact_brillouinFundCube n h)).mono_set brillouinZone_subset_fundCube)

/-- Identification of `(discreteFourierDistEquiv n hh) (smoothToDistBrillouin n hh g)` with
the tempered distribution induced by `discreteFourierInv h g` via `temperedDistEquiv`. -/
theorem discreteFourierDistEquiv_smooth_eq_temperedDistEquiv (n : ℕ) {h : ℝ} (hh : 0 < h)
    (g : SmoothPeriodicBrillouin n h (ClComplex n n)) :
    discreteFourierDistEquiv n hh (smoothToDistBrillouin n hh g) =
      temperedDistEquiv n hh
        ⟨discreteFourierInv h g, temperedGrowth_discreteFourierInv_of_smooth hh g⟩ :=
  DFunLike.ext _ _ fun Φ ↦ by
    rw [discreteFourierDistEquiv_smooth n hh g Φ, temperedDistEquiv_apply]; rfl

/-- Inverse Parseval duality on tempered-growth lattice sequences:
`(discreteFourierDistEquiv n hh).symm (temperedDistEquiv n hh Ψ) f =
  lpInner h (discreteFourierInv h f) Ψ` for any $\Psi \in \mathcal{S}'$ and
$f \in C^\infty(Q_h)$ ($h > 0$). -/
theorem discreteFourierDistEquiv_symm_temperedGrowth (n : ℕ) {h : ℝ} (hh : 0 < h)
    (Ψ : TemperedGrowthLattice n h (ClComplex n n))
    (f : SmoothPeriodicBrillouin n h (ClComplex n n)) :
    (discreteFourierDistEquiv n hh).symm (temperedDistEquiv n hh Ψ) f =
      lpInner h (discreteFourierInv h f) Ψ := by
  rw [discreteFourierDistEquiv_symm_apply, temperedDistEquiv_apply]
  refine congrArg (fun u ↦ lpInner h u Ψ) (funext fun x ↦ ?_)
  exact discreteFourierSchwartzEquiv_symm_apply n hh f x

end TopologyAPI
end Papers.arxiv_2105_00355
