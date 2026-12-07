module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhishuai Guo, Yi Xu, Wotao Yin, Rong Jin, and Tianbao Yang, "A Novel Convergence Analysis for
Algorithms of the Adam Family and Beyond", arXiv:2104.14840 (v7),
https://arxiv.org/abs/2104.14840. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Probability.StochasticApproximation.RandomizedStopping

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder

/-!
# Stochastic Exponential Moving Average (SEMA) Preliminaries and Variance Recursion

Formalizes Section 3 (Notations and Preliminaries, Definitions 1–3, SEMA update, and Lemma 1
on variance recursion of SEMA) and Appendix A (equivalence between SEMA and the Stochastic
Heavy-Ball method) of Guo–Xu–Yin–Jin–Yang (`arXiv:2104.14840v7`), together with reusable
Young-inequality and geometric-decay telescoping helpers on complete real inner product spaces
and probability spaces.

## Main declarations

* **Algebraic and telescoping helpers**: `Papers.«arxiv-2104.14840».norm_add_sq_young`,
  `Papers.«arxiv-2104.14840».weighted_sum_le_of_one_step_geom_decay`,
  `Papers.«arxiv-2104.14840».sum_le_of_one_step_geom_decay`.
* **Stationarity and Polyak–Łojasiewicz conditions (Definitions 1–3)**:
  `Papers.«arxiv-2104.14840».IsEpsStationary`,
  `Papers.«arxiv-2104.14840».isEpsStationary_def`,
  `Papers.«arxiv-2104.14840».isEpsStationary_iff`,
  `Papers.«arxiv-2104.14840».isEpsStationary_of_integral_sq_le`,
  `Papers.«arxiv-2104.14840».isEpsStationary_uniform_of_avg_sq_le`,
  `Papers.«arxiv-2104.14840».isPolyakLojasiewicz_sInf_iff`,
  `Papers.«arxiv-2104.14840».isPolyakLojasiewicz_isMinOn_iff`,
  `Papers.«arxiv-2104.14840».isPolyakLojasiewicz_sInf_eq_isMinOn`,
  `Papers.«arxiv-2104.14840».IsYPolyakLojasiewicz`,
  `Papers.«arxiv-2104.14840».isYPolyakLojasiewicz_def`,
  `Papers.«arxiv-2104.14840».isYPolyakLojasiewicz_iff`,
  `Papers.«arxiv-2104.14840».IsYPolyakLojasiewicz.pos`,
  `Papers.«arxiv-2104.14840».IsYPolyakLojasiewicz.bddAbove`,
  `Papers.«arxiv-2104.14840».IsYPolyakLojasiewicz.le_sSup`,
  `Papers.«arxiv-2104.14840».IsYPolyakLojasiewicz.sSup_sub_nonneg`,
  `Papers.«arxiv-2104.14840».IsYPolyakLojasiewicz.two_mul_sub_le_norm_sq`,
  `Papers.«arxiv-2104.14840».IsYPolyakLojasiewicz.two_mul_sub_le_norm_sq_of_isMaxOn`,
  `Papers.«arxiv-2104.14840».isYPolyakLojasiewicz_iff_bddAbove`,
  `Papers.«arxiv-2104.14840».isYPolyakLojasiewicz_of_forall_isMaxOn`.
* **SEMA and SHB sequences and equivalence**: `Papers.«arxiv-2104.14840».smaSeq`,
  `Papers.«arxiv-2104.14840».smaSeq_def`, `Papers.«arxiv-2104.14840».smaSeq_zero`,
  `Papers.«arxiv-2104.14840».smaSeq_succ`, `Papers.«arxiv-2104.14840».smaSeq_succ_fst`,
  `Papers.«arxiv-2104.14840».smaSeq_succ_snd`,
  `Papers.«arxiv-2104.14840».smaSeq_fst_succ`, `Papers.«arxiv-2104.14840».shbSeq`,
  `Papers.«arxiv-2104.14840».shbSeq_def`, `Papers.«arxiv-2104.14840».shbSeq_zero`,
  `Papers.«arxiv-2104.14840».shbSeq_succ`, `Papers.«arxiv-2104.14840».shbSeq_succ_fst`,
  `Papers.«arxiv-2104.14840».shbSeq_succ_snd`,
  `Papers.«arxiv-2104.14840».shbSeq_fst_succ`,
  `Papers.«arxiv-2104.14840».smaSeq_x_succ_succ_eq`,
  `Papers.«arxiv-2104.14840».shbSeq_x_succ_succ_eq`,
  `Papers.«arxiv-2104.14840».smaSeq_eq_shbSeq`.
* **Variance recursion of SEMA (Lemma 1)**:
  `Papers.«arxiv-2104.14840».condExp_sema_step_le_sharp`,
  `Papers.«arxiv-2104.14840».condExp_sema_step_le`,
  `Papers.«arxiv-2104.14840».integral_sema_step_le_sharp`,
  `Papers.«arxiv-2104.14840».integral_sema_step_le`,
  `Papers.«arxiv-2104.14840».integral_sema_seq_le`.
* **Non-vacuity and sharpness witnesses**:
  `Papers.«arxiv-2104.14840».exists_isEpsStationary_and_not_isEpsStationary`,
  `Papers.«arxiv-2104.14840».exists_isYPolyakLojasiewicz_quadratic`,
  `Papers.«arxiv-2104.14840».exists_nontrivial_sema_step_witness`,
  `Papers.«arxiv-2104.14840».exists_sema_step_violating_bound_of_gt_one`.

## Source correspondence

From `main.tex` (`arXiv:2104.14840v7`):

* Section 3, Definition 1 (`lines 411–413`): `Papers.«arxiv-2104.14840».IsEpsStationary`,
  `Papers.«arxiv-2104.14840».isEpsStationary_of_integral_sq_le`,
  `Papers.«arxiv-2104.14840».isEpsStationary_uniform_of_avg_sq_le`.
* Section 3, Definition 2 (`lines 415–417`): `TauCeti.IsPolyakLojasiewicz` together with
  `Papers.«arxiv-2104.14840».isPolyakLojasiewicz_sInf_iff`,
  `Papers.«arxiv-2104.14840».isPolyakLojasiewicz_isMinOn_iff`,
  `Papers.«arxiv-2104.14840».isPolyakLojasiewicz_sInf_eq_isMinOn`.
* Section 3, Definition 3 (`lines 420–422`):
  `Papers.«arxiv-2104.14840».IsYPolyakLojasiewicz`,
  `Papers.«arxiv-2104.14840».IsYPolyakLojasiewicz.two_mul_sub_le_norm_sq`,
  `Papers.«arxiv-2104.14840».IsYPolyakLojasiewicz.two_mul_sub_le_norm_sq_of_isMaxOn`,
  `Papers.«arxiv-2104.14840».isYPolyakLojasiewicz_of_forall_isMaxOn`.
* Section 3, Equation `\label{eqn:sma}` (`lines 432–437`) and Appendix A `\label{appendix:SMM}`
  / `\label{eqn:hb2}` (`lines 842–856`):
  `Papers.«arxiv-2104.14840».smaSeq`, `Papers.«arxiv-2104.14840».shbSeq`,
  `Papers.«arxiv-2104.14840».smaSeq_x_succ_succ_eq`,
  `Papers.«arxiv-2104.14840».shbSeq_x_succ_succ_eq`,
  `Papers.«arxiv-2104.14840».smaSeq_eq_shbSeq`.
* Section 3, Lemma 1 (`\label{lem:sema_mengdi}`, `lines 439–448`):
  `Papers.«arxiv-2104.14840».condExp_sema_step_le_sharp`,
  `Papers.«arxiv-2104.14840».condExp_sema_step_le`,
  `Papers.«arxiv-2104.14840».integral_sema_step_le_sharp`,
  `Papers.«arxiv-2104.14840».integral_sema_step_le`,
  `Papers.«arxiv-2104.14840».integral_sema_seq_le`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2104_14840

/-! ### Young's inequality and geometric-decay telescoping helpers -/

section Helpers

/-- **Young's norm-squared inequality:** for `0 < a` and `u, v : H` in any seminormed additive
commutative group, `‖u + v‖ ^ 2 ≤ (1 + a) * ‖u‖ ^ 2 + (1 + a⁻¹) * ‖v‖ ^ 2`. -/
theorem norm_add_sq_young {H : Type*} [SeminormedAddCommGroup H] {a : ℝ} (ha : 0 < a)
    (u v : H) :
    ‖u + v‖ ^ 2 ≤ (1 + a) * ‖u‖ ^ 2 + (1 + a⁻¹) * ‖v‖ ^ 2 := by
  have htri : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := by
    nlinarith [norm_add_le u v, norm_nonneg (u + v), norm_nonneg u, norm_nonneg v]
  have hsq : 0 ≤ (a * ‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
  have hmul : 0 ≤ a * (a * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + a⁻¹ * ‖v‖ ^ 2) := by
    have heq : a * (a * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + a⁻¹ * ‖v‖ ^ 2) = (a * ‖u‖ - ‖v‖) ^ 2 := by
      field_simp [ha.ne']
      ring
    rw [heq]
    exact hsq
  have hyoung : 2 * ‖u‖ * ‖v‖ ≤ a * ‖u‖ ^ 2 + a⁻¹ * ‖v‖ ^ 2 := by
    linarith [nonneg_of_mul_nonneg_right hmul ha]
  linarith [htri]

/-- **Time-varying geometric-decay telescoping:** if `0 ≤ a (T + 1)` and
`a (t + 1) ≤ (1 - γ t) * a t + b t` for all `t ≤ T`, then
`∑ t ∈ Finset.range (T + 1), γ t * a t ≤ a 0 + ∑ t ∈ Finset.range (T + 1), b t`. -/
theorem weighted_sum_le_of_one_step_geom_decay {a b γ : ℕ → ℝ} {T : ℕ}
    (haT : 0 ≤ a (T + 1)) (hstep : ∀ t ≤ T, a (t + 1) ≤ (1 - γ t) * a t + b t) :
    ∑ t ∈ Finset.range (T + 1), γ t * a t ≤ a 0 + ∑ t ∈ Finset.range (T + 1), b t := by
  have hsum :
      ∑ t ∈ Finset.range (T + 1), γ t * a t ≤
        ∑ t ∈ Finset.range (T + 1), ((a t - a (t + 1)) + b t) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    linarith [hstep t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]
  rw [Finset.sum_add_distrib, Finset.sum_range_sub' a (T + 1)] at hsum
  linarith

/-- **Constant-rate geometric-decay telescoping:** if `0 < γ`, `0 ≤ a (T + 1)`, and
`a (t + 1) ≤ (1 - γ) * a t + b t` for all `t ≤ T`, then
`∑ t ∈ Finset.range (T + 1), a t ≤ a 0 / γ + (1 / γ) * ∑ t ∈ Finset.range (T + 1), b t`. -/
theorem sum_le_of_one_step_geom_decay {a b : ℕ → ℝ} {γ : ℝ} {T : ℕ}
    (hγ : 0 < γ) (haT : 0 ≤ a (T + 1))
    (hstep : ∀ t ≤ T, a (t + 1) ≤ (1 - γ) * a t + b t) :
    ∑ t ∈ Finset.range (T + 1), a t ≤ a 0 / γ + (1 / γ) * ∑ t ∈ Finset.range (T + 1), b t := by
  have hw := weighted_sum_le_of_one_step_geom_decay (γ := fun _ ↦ γ) haT hstep
  rw [← Finset.mul_sum] at hw
  have hmul := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hγ.le)
  rw [inv_mul_cancel_left₀ hγ.ne'] at hmul
  refine hmul.trans_eq ?_
  ring

end Helpers

/-! ### Stationarity and Polyak–Łojasiewicz conditions (Definitions 1–3) -/

section StationarityAndPL

/-- Expected-gradient-norm `ε`-stationarity: a randomized point `x : Ω → E` is `ε`-stationary
for gradient field `gradF : E → E` under measure `P` if `∫ ω, ‖gradF (x ω)‖ ∂P ≤ ε`. -/
def IsEpsStationary {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (gradF : E → E) (x : Ω → E) (ε : ℝ) : Prop :=
  ∫ ω, ‖gradF (x ω)‖ ∂P ≤ ε

/-- Defining condition for `Papers.«arxiv-2104.14840».IsEpsStationary`. -/
theorem isEpsStationary_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (gradF : E → E) (x : Ω → E) (ε : ℝ) :
    IsEpsStationary P gradF x ε = (∫ ω, ‖gradF (x ω)‖ ∂P ≤ ε) := rfl

/-- Characterization of `Papers.«arxiv-2104.14840».IsEpsStationary` as
`∫ ω, ‖gradF (x ω)‖ ∂P ≤ ε`. -/
@[simp, grind =]
theorem isEpsStationary_iff {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {gradF : E → E} {x : Ω → E} {ε : ℝ} :
    IsEpsStationary P gradF x ε ↔ ∫ ω, ‖gradF (x ω)‖ ∂P ≤ ε := Iff.rfl

/-- Second-moment criterion for `IsEpsStationary`: on a probability space, if `0 ≤ ε`,
`ω ↦ gradF (x ω)` lies in `L²(P)`, and `∫ ω, ‖gradF (x ω)‖ ^ 2 ∂P ≤ ε ^ 2`, then
`IsEpsStationary P gradF x ε`. -/
theorem isEpsStationary_of_integral_sq_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P]
    {gradF : E → E} {x : Ω → E} {ε : ℝ} (hε : 0 ≤ ε)
    (hL2 : MemLp (fun ω ↦ gradF (x ω)) 2 P)
    (hsq : ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂P ≤ ε ^ 2) :
    IsEpsStationary P gradF x ε := by
  rw [isEpsStationary_iff]
  set g : Ω → ℝ := fun ω ↦ ‖gradF (x ω)‖
  set m : ℝ := ∫ ω, g ω ∂P
  have hg_int : Integrable g P := (hL2.integrable one_le_two).norm
  have hg2_int : Integrable (fun ω ↦ g ω ^ 2) P := hL2.integrable_norm_pow (by norm_num)
  have hvar_nonneg : 0 ≤ ∫ ω, (g ω - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hvar_eq :
      ∫ ω, (g ω - m) ^ 2 ∂P = (∫ ω, g ω ^ 2 ∂P) - m ^ 2 := by
    have hfun : (fun ω ↦ (g ω - m) ^ 2) = fun ω ↦ (g ω ^ 2 - 2 * m * g ω) + m ^ 2 := by
      ext ω
      ring
    rw [hfun, integral_add (f := fun ω ↦ g ω ^ 2 - 2 * m * g ω) (g := fun _ ↦ m ^ 2)
        (hg2_int.sub (hg_int.const_mul (2 * m))) (integrable_const _),
      integral_sub hg2_int (hg_int.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change (∫ ω, g ω ^ 2 ∂P) - 2 * m * m + m ^ 2 = (∫ ω, g ω ^ 2 ∂P) - m ^ 2
    ring
  have hm_sq : m ^ 2 ≤ ε ^ 2 := by linarith
  have hm_nonneg : 0 ≤ m := integral_nonneg fun _ ↦ norm_nonneg _
  nlinarith

private lemma memLp_prod_fin {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {N : ℕ} {μ : Measure (Fin N)} [IsProbabilityMeasure μ]
    {f : ℕ → Ω → E} (hf : ∀ k < N, MemLp (f k) 2 P) :
    MemLp (fun p : Ω × Fin N ↦ f p.2 p.1) 2 (P.prod μ) := by
  have hsum_eq : (fun p : Ω × Fin N ↦ f p.2 p.1) =
      fun p ↦ ∑ k : Fin N, (Set.univ ×ˢ ({k} : Set (Fin N))).indicator (fun q ↦ f k q.1) p := by
    ext ⟨ω, j⟩
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hsum_eq]
  refine memLp_finsetSum Finset.univ fun k _ ↦ ?_
  have hfst : MemLp (fun q : Ω × Fin N ↦ f k q.1) 2 (P.prod μ) :=
    (hf k k.isLt).comp_measurePreserving MeasureTheory.measurePreserving_fst
  exact hfst.indicator (MeasurableSet.univ.prod (measurableSet_singleton k)).nullMeasurableSet

/-- Uniform randomized-iterate `ε`-stationarity criterion: if `0 ≤ ε`, `ω ↦ gradF (x t ω)` lies
in `L²(P)` for every `t ≤ T`, and
`(T + 1)⁻¹ * ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P ≤ ε ^ 2`,
then `(ω, t) ↦ x t ω` is `ε`-stationary under `P.prod (uniformFinMeasure (T + 1) _)`. -/
theorem isEpsStationary_uniform_of_avg_sq_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P]
    {gradF : E → E} {x : ℕ → Ω → E} {T : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hL2 : ∀ t ≤ T, MemLp (fun ω ↦ gradF (x t ω)) 2 P)
    (havg : ((T + 1 : ℝ)⁻¹ * ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P) ≤
      ε ^ 2) :
    IsEpsStationary
      (P.prod (ProbabilityTheory.uniformFinMeasure (T + 1) (Nat.le_add_left 1 T)))
      gradF (fun p : Ω × Fin (T + 1) ↦ x p.2 p.1) ε := by
  have hL2_lt : ∀ t < T + 1, MemLp (fun ω ↦ gradF (x t ω)) 2 P :=
    fun t ht ↦ hL2 t (Nat.lt_succ_iff.mp ht)
  have hprod_L2 :
      MemLp (fun p : Ω × Fin (T + 1) ↦ gradF (x p.2 p.1)) 2
        (P.prod (ProbabilityTheory.uniformFinMeasure (T + 1) (Nat.le_add_left 1 T))) :=
    memLp_prod_fin hL2_lt
  have hV_int : ∀ t < T + 1, Integrable (fun ω ↦ ‖gradF (x t ω)‖ ^ 2) P :=
    fun t ht ↦ (hL2_lt t ht).integrable_norm_pow (by norm_num)
  have hprod_eq := ProbabilityTheory.integral_prod_uniformFinMeasure
    (P := P) (N := T + 1) (Nat.le_add_left 1 T) (V := fun t ω ↦ ‖gradF (x t ω)‖ ^ 2) hV_int
  rw [Nat.cast_add, Nat.cast_one] at hprod_eq
  exact isEpsStationary_of_integral_sq_le hε hprod_L2 (hprod_eq.le.trans havg)

private lemma isLeast_range_of_isMinOn {E : Type*} {F : E → ℝ} {xStar : E}
    (hmin : IsMinOn F Set.univ xStar) : IsLeast (Set.range F) (F xStar) :=
  ⟨Set.mem_range_self xStar, fun _ ⟨x, hx⟩ ↦ hx ▸ hmin (Set.mem_univ x)⟩

/-- Infimum characterization of `TauCeti.IsPolyakLojasiewicz`: when `F` attains a global minimum
at `xStar`, `TauCeti.IsPolyakLojasiewicz μ (sInf (Set.range F)) F gradF` is equivalent to `0 < μ`
and `∀ x, 2 * μ * (F x - sInf (Set.range F)) ≤ ‖gradF x‖ ^ 2`. -/
theorem isPolyakLojasiewicz_sInf_iff {E : Type*} [SeminormedAddCommGroup E]
    {μ : ℝ} {F : E → ℝ} {gradF : E → E} {xStar : E} (hmin : IsMinOn F Set.univ xStar) :
    TauCeti.IsPolyakLojasiewicz μ (sInf (Set.range F)) F gradF ↔
      0 < μ ∧ ∀ x : E, 2 * μ * (F x - sInf (Set.range F)) ≤ ‖gradF x‖ ^ 2 := by
  have hleast := isLeast_range_of_isMinOn hmin
  rw [TauCeti.isPolyakLojasiewicz_iff]
  refine ⟨fun ⟨hμ, h⟩ ↦ ⟨hμ, fun x ↦ (h x).2⟩, fun ⟨hμ, h⟩ ↦ ⟨hμ, fun x ↦ ⟨?_, h x⟩⟩⟩
  exact csInf_le hleast.bddBelow (Set.mem_range_self x)

/-- Minimizer characterization of `TauCeti.IsPolyakLojasiewicz`: when `F` attains a global minimum
at `xStar`, `TauCeti.IsPolyakLojasiewicz μ (F xStar) F gradF` is equivalent to `0 < μ` and
`∀ x, 2 * μ * (F x - F xStar) ≤ ‖gradF x‖ ^ 2`. -/
theorem isPolyakLojasiewicz_isMinOn_iff {E : Type*} [SeminormedAddCommGroup E]
    {μ : ℝ} {F : E → ℝ} {gradF : E → E} {xStar : E} (hmin : IsMinOn F Set.univ xStar) :
    TauCeti.IsPolyakLojasiewicz μ (F xStar) F gradF ↔
      0 < μ ∧ ∀ x : E, 2 * μ * (F x - F xStar) ≤ ‖gradF x‖ ^ 2 := by
  rw [TauCeti.isPolyakLojasiewicz_iff]
  exact ⟨fun ⟨hμ, h⟩ ↦ ⟨hμ, fun x ↦ (h x).2⟩,
    fun ⟨hμ, h⟩ ↦ ⟨hμ, fun x ↦ ⟨hmin (Set.mem_univ x), h x⟩⟩⟩

/-- Equivalence between `TauCeti.IsPolyakLojasiewicz μ (sInf (Set.range F)) F gradF` and
`TauCeti.IsPolyakLojasiewicz μ (F xStar) F gradF` when `IsMinOn F Set.univ xStar`. -/
theorem isPolyakLojasiewicz_sInf_eq_isMinOn {E : Type*} [SeminormedAddCommGroup E]
    {μ : ℝ} {F : E → ℝ} {gradF : E → E} {xStar : E} (hmin : IsMinOn F Set.univ xStar) :
    TauCeti.IsPolyakLojasiewicz μ (sInf (Set.range F)) F gradF ↔
      TauCeti.IsPolyakLojasiewicz μ (F xStar) F gradF := by
  rw [(isLeast_range_of_isMinOn hmin).csInf_eq]

/-- Dual-side `μ`-Polyak–Łojasiewicz condition: `0 < μ` and for every `x : E`, `f x` is bounded
above and `-f x` satisfies the `μ`-Polyak–Łojasiewicz condition around `-sSup (Set.range (f x))`
with gradient `-gy x`. -/
def IsYPolyakLojasiewicz {E F : Type*} [SeminormedAddCommGroup F]
    (μ : ℝ) (f : E → F → ℝ) (gy : E → F → F) : Prop :=
  0 < μ ∧ ∀ x : E, BddAbove (Set.range (f x)) ∧
    TauCeti.IsPolyakLojasiewicz μ (-sSup (Set.range (f x))) (fun y ↦ -f x y) (fun y ↦ -gy x y)

/-- Defining condition for `Papers.«arxiv-2104.14840».IsYPolyakLojasiewicz`. -/
theorem isYPolyakLojasiewicz_def {E F : Type*} [SeminormedAddCommGroup F]
    (μ : ℝ) (f : E → F → ℝ) (gy : E → F → F) :
    IsYPolyakLojasiewicz μ f gy =
      (0 < μ ∧ ∀ x : E, BddAbove (Set.range (f x)) ∧
        TauCeti.IsPolyakLojasiewicz μ (-sSup (Set.range (f x)))
          (fun y ↦ -f x y) (fun y ↦ -gy x y)) := rfl

/-- Characterization of `Papers.«arxiv-2104.14840».IsYPolyakLojasiewicz`. -/
@[simp, grind =]
theorem isYPolyakLojasiewicz_iff {E F : Type*} [SeminormedAddCommGroup F]
    {μ : ℝ} {f : E → F → ℝ} {gy : E → F → F} :
    IsYPolyakLojasiewicz μ f gy ↔
      0 < μ ∧ ∀ x : E, BddAbove (Set.range (f x)) ∧
        TauCeti.IsPolyakLojasiewicz μ (-sSup (Set.range (f x)))
          (fun y ↦ -f x y) (fun y ↦ -gy x y) := Iff.rfl

namespace IsYPolyakLojasiewicz

/-- The dual-side PL parameter `μ` is strictly positive. -/
theorem pos {E F : Type*} [SeminormedAddCommGroup F] {μ : ℝ} {f : E → F → ℝ} {gy : E → F → F}
    (h : IsYPolyakLojasiewicz μ f gy) : 0 < μ := h.1

/-- For every `x : E`, `Set.range (f x)` is bounded above. -/
theorem bddAbove {E F : Type*} [SeminormedAddCommGroup F] {μ : ℝ} {f : E → F → ℝ} {gy : E → F → F}
    (h : IsYPolyakLojasiewicz μ f gy) (x : E) : BddAbove (Set.range (f x)) := (h.2 x).1

/-- For every `x : E` and `y : F`, `f x y ≤ sSup (Set.range (f x))`. -/
theorem le_sSup {E F : Type*} [SeminormedAddCommGroup F] {μ : ℝ} {f : E → F → ℝ} {gy : E → F → F}
    (h : IsYPolyakLojasiewicz μ f gy) (x : E) (y : F) : f x y ≤ sSup (Set.range (f x)) :=
  le_csSup (h.bddAbove x) (Set.mem_range_self y)

/-- Dual suboptimality `sSup (Set.range (f x)) - f x y` is nonnegative for all `x, y`. -/
theorem sSup_sub_nonneg {E F : Type*} [SeminormedAddCommGroup F] {μ : ℝ} {f : E → F → ℝ}
    {gy : E → F → F} (h : IsYPolyakLojasiewicz μ f gy) (x : E) (y : F) :
    0 ≤ sSup (Set.range (f x)) - f x y :=
  _root_.sub_nonneg.2 (h.le_sSup x y)

/-- **Dual-side PL gradient dominance inequality:**
`2 * μ * (sSup (Set.range (f x)) - f x y) ≤ ‖gy x y‖ ^ 2`. -/
theorem two_mul_sub_le_norm_sq {E F : Type*} [SeminormedAddCommGroup F] {μ : ℝ} {f : E → F → ℝ}
    {gy : E → F → F} (h : IsYPolyakLojasiewicz μ f gy) (x : E) (y : F) :
    2 * μ * (sSup (Set.range (f x)) - f x y) ≤ ‖gy x y‖ ^ 2 := by
  have hpl := (h.2 x).2.two_mul_sub_le_norm_sq y
  simpa only [neg_sub_neg, norm_neg] using hpl

/-- Dual-side PL gradient dominance inequality at an explicit maximizer `IsMaxOn (f x) univ yStar`:
`2 * μ * (f x yStar - f x y) ≤ ‖gy x y‖ ^ 2`. -/
theorem two_mul_sub_le_norm_sq_of_isMaxOn {E F : Type*} [SeminormedAddCommGroup F] {μ : ℝ}
    {f : E → F → ℝ} {gy : E → F → F} (h : IsYPolyakLojasiewicz μ f gy) {x : E} {yStar : F}
    (hmax : IsMaxOn (f x) Set.univ yStar) (y : F) :
    2 * μ * (f x yStar - f x y) ≤ ‖gy x y‖ ^ 2 := by
  have hgr : IsGreatest (Set.range (f x)) (f x yStar) :=
    ⟨Set.mem_range_self yStar, fun _ ⟨y', hy'⟩ ↦ hy' ▸ hmax (Set.mem_univ y')⟩
  simpa only [hgr.csSup_eq] using h.two_mul_sub_le_norm_sq x y

end IsYPolyakLojasiewicz

/-- Characterization of `IsYPolyakLojasiewicz` in terms of `BddAbove` and the supremum gap
inequality `2 * μ * (sSup (Set.range (f x)) - f x y) ≤ ‖gy x y‖ ^ 2`. -/
theorem isYPolyakLojasiewicz_iff_bddAbove {E F : Type*} [SeminormedAddCommGroup F]
    {μ : ℝ} {f : E → F → ℝ} {gy : E → F → F} :
    IsYPolyakLojasiewicz μ f gy ↔
      0 < μ ∧ ∀ x : E, BddAbove (Set.range (f x)) ∧
        ∀ y : F, 2 * μ * (sSup (Set.range (f x)) - f x y) ≤ ‖gy x y‖ ^ 2 := by
  rw [isYPolyakLojasiewicz_iff]
  refine ⟨fun ⟨hμ, h⟩ ↦ ⟨hμ, fun x ↦ ⟨(h x).1, fun y ↦ ?_⟩⟩,
    fun ⟨hμ, h⟩ ↦ ⟨hμ, fun x ↦ ⟨(h x).1, ?_⟩⟩⟩
  · have hpl := ((TauCeti.isPolyakLojasiewicz_iff.mp (h x).2).2 y).2
    simpa only [neg_sub_neg, norm_neg] using hpl
  · rw [TauCeti.isPolyakLojasiewicz_iff]
    refine ⟨hμ, fun y ↦ ⟨neg_le_neg (le_csSup (h x).1 (Set.mem_range_self y)), ?_⟩⟩
    simpa only [neg_sub_neg, norm_neg] using (h x).2 y

/-- Construct `IsYPolyakLojasiewicz` from pointwise maximizers `yStar` satisfying
`2 * μ * (f x yStar - f x y) ≤ ‖gy x y‖ ^ 2` for all `x, y`. -/
theorem isYPolyakLojasiewicz_of_forall_isMaxOn {E F : Type*} [SeminormedAddCommGroup F]
    {μ : ℝ} {f : E → F → ℝ} {gy : E → F → F} (hμ : 0 < μ)
    (hmax : ∀ x : E, ∃ yStar : F,
      IsMaxOn (f x) Set.univ yStar ∧ ∀ y : F, 2 * μ * (f x yStar - f x y) ≤ ‖gy x y‖ ^ 2) :
    IsYPolyakLojasiewicz μ f gy := by
  refine ⟨hμ, fun x ↦ ?_⟩
  obtain ⟨yStar, hmx, hpl⟩ := hmax x
  have hgr : IsGreatest (Set.range (f x)) (f x yStar) :=
    ⟨Set.mem_range_self yStar, fun _ ⟨y', hy'⟩ ↦ hy' ▸ hmx (Set.mem_univ y')⟩
  refine ⟨hgr.bddAbove, ?_⟩
  rw [TauCeti.isPolyakLojasiewicz_iff, hgr.csSup_eq]
  refine ⟨hμ, fun y ↦ ⟨neg_le_neg (hmx (Set.mem_univ y)), ?_⟩⟩
  simpa only [neg_sub_neg, norm_neg] using hpl y

end StationarityAndPL

/-! ### SEMA and SHB sequences and Appendix A equivalence -/

section SemaAndShb

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Stochastic exponential moving average (SEMA) momentum trajectory:
`v (t + 1) = (1 - γ) • v t + γ • O t` and `x (t + 1) = x t - η • v (t + 1)`, returning
`(x t, v t)`. -/
def smaSeq (x₀ v₀ : E) (γ η : ℝ) (O : ℕ → E) : ℕ → E × E
  | 0 => (x₀, v₀)
  | t + 1 =>
    let p := smaSeq x₀ v₀ γ η O t
    let vNext := (1 - γ) • p.2 + γ • O t
    (p.1 - η • vNext, vNext)

/-- Defining recurrence for `Papers.«arxiv-2104.14840».smaSeq`. -/
theorem smaSeq_def (x₀ v₀ : E) (γ η : ℝ) (O : ℕ → E) (t : ℕ) :
    smaSeq x₀ v₀ γ η O t =
      Nat.casesOn t (x₀, v₀) fun s ↦
        let p := smaSeq x₀ v₀ γ η O s
        let vNext := (1 - γ) • p.2 + γ • O s
        (p.1 - η • vNext, vNext) := by
  cases t <;> rfl

/-- Initial state `(x₀, v₀)` of `smaSeq`. -/
@[simp, grind =]
theorem smaSeq_zero (x₀ v₀ : E) (γ η : ℝ) (O : ℕ → E) :
    smaSeq x₀ v₀ γ η O 0 = (x₀, v₀) := rfl

/-- Full one-step transition of `smaSeq`. -/
theorem smaSeq_succ (x₀ v₀ : E) (γ η : ℝ) (O : ℕ → E) (t : ℕ) :
    smaSeq x₀ v₀ γ η O (t + 1) =
      let p := smaSeq x₀ v₀ γ η O t
      let vNext := (1 - γ) • p.2 + γ • O t
      (p.1 - η • vNext, vNext) := rfl

/-- Momentum velocity recurrence `(smaSeq x₀ v₀ γ η O (t + 1)).2`. -/
@[simp, grind =]
theorem smaSeq_succ_snd (x₀ v₀ : E) (γ η : ℝ) (O : ℕ → E) (t : ℕ) :
    (smaSeq x₀ v₀ γ η O (t + 1)).2 =
      (1 - γ) • (smaSeq x₀ v₀ γ η O t).2 + γ • O t := rfl

/-- Iterate recurrence `(smaSeq x₀ v₀ γ η O (t + 1)).1` in terms of step `t`. -/
@[simp, grind =]
theorem smaSeq_succ_fst (x₀ v₀ : E) (γ η : ℝ) (O : ℕ → E) (t : ℕ) :
    (smaSeq x₀ v₀ γ η O (t + 1)).1 =
      (smaSeq x₀ v₀ γ η O t).1 - η • ((1 - γ) • (smaSeq x₀ v₀ γ η O t).2 + γ • O t) := rfl

/-- Iterate update `x (t + 1) = x t - η • v (t + 1)` expressed via the updated velocity. -/
theorem smaSeq_fst_succ (x₀ v₀ : E) (γ η : ℝ) (O : ℕ → E) (t : ℕ) :
    (smaSeq x₀ v₀ γ η O (t + 1)).1 =
      (smaSeq x₀ v₀ γ η O t).1 - η • (smaSeq x₀ v₀ γ η O (t + 1)).2 := rfl

/-- Stochastic heavy-ball (SHB) trajectory:
`v' (t + 1) = β' • v' t - η' • O t` and `x (t + 1) = x t + v' (t + 1)`, returning
`(x t, v' t)`. -/
def shbSeq (x₀ v₀' : E) (β' η' : ℝ) (O : ℕ → E) : ℕ → E × E
  | 0 => (x₀, v₀')
  | t + 1 =>
    let p := shbSeq x₀ v₀' β' η' O t
    let vNext := β' • p.2 - η' • O t
    (p.1 + vNext, vNext)

/-- Defining recurrence for `Papers.«arxiv-2104.14840».shbSeq`. -/
theorem shbSeq_def (x₀ v₀' : E) (β' η' : ℝ) (O : ℕ → E) (t : ℕ) :
    shbSeq x₀ v₀' β' η' O t =
      Nat.casesOn t (x₀, v₀') fun s ↦
        let p := shbSeq x₀ v₀' β' η' O s
        let vNext := β' • p.2 - η' • O s
        (p.1 + vNext, vNext) := by
  cases t <;> rfl

/-- Initial state `(x₀, v₀')` of `shbSeq`. -/
@[simp, grind =]
theorem shbSeq_zero (x₀ v₀' : E) (β' η' : ℝ) (O : ℕ → E) :
    shbSeq x₀ v₀' β' η' O 0 = (x₀, v₀') := rfl

/-- Full one-step transition of `shbSeq`. -/
theorem shbSeq_succ (x₀ v₀' : E) (β' η' : ℝ) (O : ℕ → E) (t : ℕ) :
    shbSeq x₀ v₀' β' η' O (t + 1) =
      let p := shbSeq x₀ v₀' β' η' O t
      let vNext := β' • p.2 - η' • O t
      (p.1 + vNext, vNext) := rfl

/-- Heavy-ball velocity recurrence `(shbSeq x₀ v₀' β' η' O (t + 1)).2`. -/
@[simp, grind =]
theorem shbSeq_succ_snd (x₀ v₀' : E) (β' η' : ℝ) (O : ℕ → E) (t : ℕ) :
    (shbSeq x₀ v₀' β' η' O (t + 1)).2 =
      β' • (shbSeq x₀ v₀' β' η' O t).2 - η' • O t := rfl

/-- Heavy-ball iterate recurrence `(shbSeq x₀ v₀' β' η' O (t + 1)).1` in terms of step `t`. -/
@[simp, grind =]
theorem shbSeq_succ_fst (x₀ v₀' : E) (β' η' : ℝ) (O : ℕ → E) (t : ℕ) :
    (shbSeq x₀ v₀' β' η' O (t + 1)).1 =
      (shbSeq x₀ v₀' β' η' O t).1 + (β' • (shbSeq x₀ v₀' β' η' O t).2 - η' • O t) := rfl

/-- Heavy-ball iterate update `x (t + 1) = x t + v' (t + 1)` expressed via the updated velocity. -/
theorem shbSeq_fst_succ (x₀ v₀' : E) (β' η' : ℝ) (O : ℕ → E) (t : ℕ) :
    (shbSeq x₀ v₀' β' η' O (t + 1)).1 =
      (shbSeq x₀ v₀' β' η' O t).1 + (shbSeq x₀ v₀' β' η' O (t + 1)).2 := rfl

/-- Two-step single-sequence form of SEMA with `γ = 1 - β`:
`x (t + 2) = x (t + 1) - (η * (1 - β)) • O (t + 1) + β • (x (t + 1) - x t)`. -/
theorem smaSeq_x_succ_succ_eq (x₀ v₀ : E) (β η : ℝ) (O : ℕ → E) (t : ℕ) :
    (smaSeq x₀ v₀ (1 - β) η O (t + 2)).1 =
      (smaSeq x₀ v₀ (1 - β) η O (t + 1)).1 - (η * (1 - β)) • O (t + 1) +
        β • ((smaSeq x₀ v₀ (1 - β) η O (t + 1)).1 - (smaSeq x₀ v₀ (1 - β) η O t).1) := by
  simp only [smaSeq_succ_fst, smaSeq_succ_snd]
  module

/-- Two-step single-sequence form of SHB:
`x (t + 2) = x (t + 1) - η' • O (t + 1) + β' • (x (t + 1) - x t)`. -/
theorem shbSeq_x_succ_succ_eq (x₀ v₀' : E) (β' η' : ℝ) (O : ℕ → E) (t : ℕ) :
    (shbSeq x₀ v₀' β' η' O (t + 2)).1 =
      (shbSeq x₀ v₀' β' η' O (t + 1)).1 - η' • O (t + 1) +
        β' • ((shbSeq x₀ v₀' β' η' O (t + 1)).1 - (shbSeq x₀ v₀' β' η' O t).1) := by
  simp only [shbSeq_succ_fst, shbSeq_succ_snd]
  module

/-- **Equivalence between SEMA and SHB:** under `γ = 1 - β`, `β' = β`,
`η' = η * (1 - β)`, and `v₀' = -(η • v₀)`, the SEMA and SHB iterates coincide identically for all
`t : ℕ`, with velocities related by `v' t = -(η • v t)`. -/
theorem smaSeq_eq_shbSeq (x₀ v₀ : E) (β η : ℝ) (O : ℕ → E) (t : ℕ) :
    (smaSeq x₀ v₀ (1 - β) η O t).1 =
        (shbSeq x₀ (-(η • v₀)) β (η * (1 - β)) O t).1 ∧
      (shbSeq x₀ (-(η • v₀)) β (η * (1 - β)) O t).2 =
        -(η • (smaSeq x₀ v₀ (1 - β) η O t).2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨ihx, ihv⟩ := ih
    constructor
    · simp only [smaSeq_succ_fst, shbSeq_succ_fst, ihx, ihv]
      module
    · simp only [shbSeq_succ_snd, smaSeq_succ_snd, ihv]
      module

end SemaAndShb

/-! ### Variance recursion of SEMA (Lemma 1) -/

section SemaHelpers

private lemma continuous_of_lipschitz {H : Type*} [NormedAddCommGroup H] {h : H → H} {L : ℝ}
    (hL : 0 ≤ L) (hlip : ∀ a b : H, ‖h a - h b‖ ≤ L * ‖a - b‖) : Continuous h :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun a b ↦ by
    simpa only [dist_eq_norm, Real.coe_toNNReal L hL] using hlip a b).continuous

private lemma memLp_lipschitz_comp {Ω H : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup H]
    {P : Measure Ω} [IsFiniteMeasure P] {h : H → H} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ a b : H, ‖h a - h b‖ ≤ L * ‖a - b‖) {x : Ω → H} (hx : MemLp x 2 P) :
    MemLp (fun ω ↦ h (x ω)) 2 P := by
  have hcont := continuous_of_lipschitz hL hlip
  have hbd : MemLp (fun ω ↦ ‖h 0‖ + L * ‖x ω‖) 2 P :=
    (memLp_const ‖h 0‖).add (hx.norm.const_mul L)
  refine hbd.mono' (hcont.comp_aestronglyMeasurable hx.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  have h0 := hlip (x ω) 0
  rw [sub_zero] at h0
  linarith [norm_le_insert' (h (x ω)) (h 0)]

private lemma norm_sq_one_sub_mul_le {H : Type*} [NormedAddCommGroup H] {h : H → H} {γ L : ℝ}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)
    (hlip : ∀ a b : H, ‖h a - h b‖ ≤ L * ‖a - b‖)
    (x_prev x_curr z_curr : H) :
    (1 - γ) ^ 2 * ‖z_curr - h x_curr‖ ^ 2 ≤
      (1 - γ) * ‖z_curr - h x_prev‖ ^ 2 + L ^ 2 * ‖x_curr - x_prev‖ ^ 2 / γ := by
  rcases hγ_le.eq_or_lt with rfl | hγ_lt
  · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      div_one, zero_add]
    positivity
  · have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt
    have ha : 0 < γ / (1 - γ) := div_pos hγ_pos h1γ_pos
    have hy := norm_add_sq_young ha (z_curr - h x_prev) (h x_prev - h x_curr)
    rw [sub_add_sub_cancel] at hy
    have h1 : 1 + γ / (1 - γ) = (1 - γ)⁻¹ := by field_simp [h1γ_pos.ne']; ring
    have h2 : 1 + (γ / (1 - γ))⁻¹ = γ⁻¹ := by field_simp [hγ_pos.ne', h1γ_pos.ne']; ring
    rw [h1, h2] at hy
    have hmul := mul_le_mul_of_nonneg_left hy (sq_nonneg (1 - γ))
    have hc1 : (1 - γ) ^ 2 * (1 - γ)⁻¹ = 1 - γ := by field_simp [h1γ_pos.ne']
    have hc2 : (1 - γ) ^ 2 * γ⁻¹ ≤ γ⁻¹ :=
      mul_le_of_le_one_left (inv_nonneg.mpr hγ_pos.le) (by nlinarith)
    have hlip_sq : ‖h x_prev - h x_curr‖ ^ 2 ≤ L ^ 2 * ‖x_curr - x_prev‖ ^ 2 := by
      have h0 : ‖h x_prev - h x_curr‖ ≤ L * ‖x_curr - x_prev‖ := by
        simpa only [norm_sub_rev] using hlip x_prev x_curr
      have hsq : ‖h x_prev - h x_curr‖ ^ 2 ≤ (L * ‖x_curr - x_prev‖) ^ 2 := by
        nlinarith [norm_nonneg (h x_prev - h x_curr)]
      simpa only [mul_pow] using hsq
    calc
      (1 - γ) ^ 2 * ‖z_curr - h x_curr‖ ^ 2
        ≤ (1 - γ) ^ 2 * ((1 - γ)⁻¹ * ‖z_curr - h x_prev‖ ^ 2 +
            γ⁻¹ * ‖h x_prev - h x_curr‖ ^ 2) := hmul
      _ = (1 - γ) * ‖z_curr - h x_prev‖ ^ 2 +
            ((1 - γ) ^ 2 * γ⁻¹) * ‖h x_prev - h x_curr‖ ^ 2 := by
          rw [mul_add, ← mul_assoc, hc1]; ring
      _ ≤ (1 - γ) * ‖z_curr - h x_prev‖ ^ 2 + γ⁻¹ * (L ^ 2 * ‖x_curr - x_prev‖ ^ 2) := by gcongr
      _ = (1 - γ) * ‖z_curr - h x_prev‖ ^ 2 + L ^ 2 * ‖x_curr - x_prev‖ ^ 2 / γ := by
          rw [div_eq_inv_mul]

end SemaHelpers

section SemaVarianceRecursion

variable {Ω H : Type*} {m : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Sharp conditional variance recursion of SEMA:** with `0 < γ ≤ 1`, `0 ≤ L`, `L`-Lipschitz
`h`, `ℱ t`-measurable `x_curr, z_curr ∈ L²(P)`, `O_curr ∈ L²(P)` satisfying
`P[O_curr | ℱ t] =ᵐ[P] fun ω ↦ h (x_curr ω)`, and
`z_next =ᵐ[P] fun ω ↦ (1 - γ) • z_curr ω + γ • O_curr ω`,
`P[‖z_next - h (x_curr)‖ ^ 2 | ℱ t]` is a.e. bounded by
`(1 - γ) * ‖z_curr - h (x_prev)‖ ^ 2 + γ ^ 2 * P[‖O_curr - h (x_curr)‖ ^ 2 | ℱ t] +
L ^ 2 * ‖x_curr - x_prev‖ ^ 2 / γ`. -/
theorem condExp_sema_step_le_sharp
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m} {t : ℕ} {γ L : ℝ} {h : H → H}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)
    (hL : 0 ≤ L) (hlip : ∀ a b : H, ‖h a - h b‖ ≤ L * ‖a - b‖)
    {x_prev x_curr z_curr z_next O_curr : Ω → H}
    (hx_curr_meas : StronglyMeasurable[ℱ t] x_curr)
    (hz_curr_meas : StronglyMeasurable[ℱ t] z_curr)
    (hx_curr_L2 : MemLp x_curr 2 P)
    (hz_curr_L2 : MemLp z_curr 2 P)
    (hO_curr_L2 : MemLp O_curr 2 P)
    (hO_cond : P[O_curr | ℱ t] =ᵐ[P] fun ω ↦ h (x_curr ω))
    (hz_next : z_next =ᵐ[P] fun ω ↦ (1 - γ) • z_curr ω + γ • O_curr ω) :
    P[fun ω ↦ ‖z_next ω - h (x_curr ω)‖ ^ 2 | ℱ t] ≤ᵐ[P]
      fun ω ↦ (1 - γ) * ‖z_curr ω - h (x_prev ω)‖ ^ 2 +
        γ ^ 2 * P[fun ω' ↦ ‖O_curr ω' - h (x_curr ω')‖ ^ 2 | ℱ t] ω +
        L ^ 2 * ‖x_curr ω - x_prev ω‖ ^ 2 / γ := by
  have hcont := continuous_of_lipschitz hL hlip
  have hh_meas : StronglyMeasurable[ℱ t] (fun ω ↦ h (x_curr ω)) :=
    hcont.comp_stronglyMeasurable hx_curr_meas
  have hh_L2 : MemLp (fun ω ↦ h (x_curr ω)) 2 P :=
    memLp_lipschitz_comp hL hlip hx_curr_L2
  let A : Ω → H := fun ω ↦ (1 - γ) • (z_curr ω - h (x_curr ω))
  let D : Ω → H := fun ω ↦ O_curr ω - h (x_curr ω)
  let B : Ω → H := fun ω ↦ γ • D ω
  have hA_meas : StronglyMeasurable[ℱ t] A := (hz_curr_meas.sub hh_meas).const_smul (1 - γ)
  have hA_L2 : MemLp A 2 P := (hz_curr_L2.sub hh_L2).const_smul (1 - γ)
  have hD_L2 : MemLp D 2 P := hO_curr_L2.sub hh_L2
  have hB_L2 : MemLp B 2 P := hD_L2.const_smul γ
  have hA_sq_int : Integrable (fun ω ↦ ‖A ω‖ ^ 2) P := hA_L2.integrable_norm_pow (by norm_num)
  have hB_sq_int : Integrable (fun ω ↦ ‖B ω‖ ^ 2) P := hB_L2.integrable_norm_pow (by norm_num)
  have hD_sq_int : Integrable (fun ω ↦ ‖D ω‖ ^ 2) P := hD_L2.integrable_norm_pow (by norm_num)
  have hAD_int : Integrable (fun ω ↦ ⟪A ω, D ω⟫) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hA_L2 hD_L2)
  have h2AB_int : Integrable (fun ω ↦ 2 * ⟪A ω, B ω⟫) P := by
    have hfun : (fun ω ↦ 2 * ⟪A ω, B ω⟫) = fun ω ↦ (2 * γ) * ⟪A ω, D ω⟫ := by
      ext ω
      simp only [B, real_inner_smul_right]
      ring
    rw [hfun]
    exact hAD_int.const_mul (2 * γ)
  have hD_cond : P[D | ℱ t] =ᵐ[P] 0 := by
    have hcond_h : P[fun ω ↦ h (x_curr ω) | ℱ t] = fun ω ↦ h (x_curr ω) :=
      condExp_of_stronglyMeasurable (ℱ.le t) hh_meas (hh_L2.integrable one_le_two)
    filter_upwards [condExp_sub (hO_curr_L2.integrable one_le_two) (hh_L2.integrable one_le_two)
        (ℱ t), hO_cond] with ω hsub hO
    change P[D | ℱ t] ω = (P[O_curr | ℱ t] - P[fun ω ↦ h (x_curr ω) | ℱ t]) ω at hsub
    rw [hsub, Pi.sub_apply, hO, hcond_h, sub_self, Pi.zero_apply]
  have hcross_zero : P[fun ω ↦ 2 * ⟪A ω, B ω⟫ | ℱ t] =ᵐ[P] 0 := by
    have hfun : (fun ω ↦ 2 * ⟪A ω, B ω⟫) = (2 * γ) • fun ω ↦ ⟪A ω, D ω⟫ := by
      ext ω
      simp only [B, Pi.smul_apply, smul_eq_mul, real_inner_smul_right]
      ring
    have hpull : P[fun ω ↦ ⟪A ω, D ω⟫ | ℱ t] =ᵐ[P] fun ω ↦ ⟪A ω, P[D | ℱ t] ω⟫ :=
      condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hA_meas hAD_int
        (hD_L2.integrable one_le_two)
    rw [hfun]
    filter_upwards [condExp_smul (2 * γ) (fun ω ↦ ⟪A ω, D ω⟫) (ℱ t), hpull, hD_cond] with
      ω hs hp hz
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hs hz ⊢
    rw [hs, hp, hz, inner_zero_right, mul_zero]
  have hcond_A : P[fun ω ↦ ‖A ω‖ ^ 2 | ℱ t] = fun ω ↦ ‖A ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le t) (hA_meas.norm.pow 2) hA_sq_int
  have hcond_B :
      P[fun ω ↦ ‖B ω‖ ^ 2 | ℱ t] =ᵐ[P] fun ω ↦ γ ^ 2 * P[fun ω' ↦ ‖D ω'‖ ^ 2 | ℱ t] ω := by
    have hfun : (fun ω ↦ ‖B ω‖ ^ 2) = (γ ^ 2) • fun ω ↦ ‖D ω‖ ^ 2 := by
      ext ω
      simp only [B, Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hfun]
    filter_upwards [condExp_smul (γ ^ 2) (fun ω ↦ ‖D ω‖ ^ 2) (ℱ t)] with ω hsm
    simpa only [Pi.smul_apply, smul_eq_mul] using hsm
  have hsplit_ae :
      (fun ω ↦ ‖z_next ω - h (x_curr ω)‖ ^ 2) =ᵐ[P]
        ((fun ω ↦ ‖A ω‖ ^ 2) + fun ω ↦ 2 * ⟪A ω, B ω⟫) + fun ω ↦ ‖B ω‖ ^ 2 := by
    filter_upwards [hz_next] with ω hω
    have hdiff : z_next ω - h (x_curr ω) = A ω + B ω := by
      rw [hω]
      dsimp only [A, B, D]
      module
    simp only [Pi.add_apply, hdiff, norm_add_sq_real]
  have hcond_eq :
      P[fun ω ↦ ‖z_next ω - h (x_curr ω)‖ ^ 2 | ℱ t] =ᵐ[P]
        fun ω ↦ (1 - γ) ^ 2 * ‖z_curr ω - h (x_curr ω)‖ ^ 2 +
          γ ^ 2 * P[fun ω' ↦ ‖O_curr ω' - h (x_curr ω')‖ ^ 2 | ℱ t] ω := by
    filter_upwards [condExp_congr_ae hsplit_ae (m := ℱ t),
      condExp_add (hA_sq_int.add h2AB_int) hB_sq_int (ℱ t),
      condExp_add hA_sq_int h2AB_int (ℱ t),
      hcross_zero, hcond_B] with ω hcg ha1 ha2 hcr hB
    simp only [Pi.add_apply, Pi.zero_apply] at ha1 ha2 hcr
    rw [hcg, ha1, ha2, hcond_A, hcr, hB, add_zero]
    have hA_sq : ‖A ω‖ ^ 2 = (1 - γ) ^ 2 * ‖z_curr ω - h (x_curr ω)‖ ^ 2 := by
      simp only [A, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp only [D]
    rw [hA_sq]
  filter_upwards [hcond_eq] with ω hω
  rw [hω]
  have halg := norm_sq_one_sub_mul_le hγ_pos hγ_le hlip (x_prev ω) (x_curr ω) (z_curr ω)
  linarith

/-- **Conditional variance recursion of SEMA (factor `2 * γ ^ 2`):** with `0 < γ ≤ 1`,
`0 ≤ L`, `L`-Lipschitz `h`, `ℱ t`-measurable `x_curr, z_curr ∈ L²(P)`, `O_curr ∈ L²(P)` satisfying
`P[O_curr | ℱ t] =ᵐ[P] fun ω ↦ h (x_curr ω)`, and
`z_next =ᵐ[P] fun ω ↦ (1 - γ) • z_curr ω + γ • O_curr ω`,
`P[‖z_next - h (x_curr)‖ ^ 2 | ℱ t]` is a.e. bounded by
`(1 - γ) * ‖z_curr - h (x_prev)‖ ^ 2 + 2 * γ ^ 2 * P[‖O_curr - h (x_curr)‖ ^ 2 | ℱ t] +
L ^ 2 * ‖x_curr - x_prev‖ ^ 2 / γ`. -/
theorem condExp_sema_step_le
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m} {t : ℕ} {γ L : ℝ} {h : H → H}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)
    (hL : 0 ≤ L) (hlip : ∀ a b : H, ‖h a - h b‖ ≤ L * ‖a - b‖)
    {x_prev x_curr z_curr z_next O_curr : Ω → H}
    (hx_curr_meas : StronglyMeasurable[ℱ t] x_curr)
    (hz_curr_meas : StronglyMeasurable[ℱ t] z_curr)
    (hx_curr_L2 : MemLp x_curr 2 P)
    (hz_curr_L2 : MemLp z_curr 2 P)
    (hO_curr_L2 : MemLp O_curr 2 P)
    (hO_cond : P[O_curr | ℱ t] =ᵐ[P] fun ω ↦ h (x_curr ω))
    (hz_next : z_next =ᵐ[P] fun ω ↦ (1 - γ) • z_curr ω + γ • O_curr ω) :
    P[fun ω ↦ ‖z_next ω - h (x_curr ω)‖ ^ 2 | ℱ t] ≤ᵐ[P]
      fun ω ↦ (1 - γ) * ‖z_curr ω - h (x_prev ω)‖ ^ 2 +
        2 * γ ^ 2 * P[fun ω' ↦ ‖O_curr ω' - h (x_curr ω')‖ ^ 2 | ℱ t] ω +
        L ^ 2 * ‖x_curr ω - x_prev ω‖ ^ 2 / γ := by
  have hsharp := condExp_sema_step_le_sharp (x_prev := x_prev) hγ_pos hγ_le hL hlip
    hx_curr_meas hz_curr_meas hx_curr_L2 hz_curr_L2 hO_curr_L2 hO_cond hz_next
  have hnonneg :
      0 ≤ᵐ[P] P[fun ω' ↦ ‖O_curr ω' - h (x_curr ω')‖ ^ 2 | ℱ t] :=
    condExp_nonneg (Eventually.of_forall fun ω' ↦ sq_nonneg _)
  filter_upwards [hsharp, hnonneg] with ω hω hnn
  simp only [Pi.zero_apply] at hnn
  have hvar : γ ^ 2 * P[fun ω' ↦ ‖O_curr ω' - h (x_curr ω')‖ ^ 2 | ℱ t] ω ≤
      2 * γ ^ 2 * P[fun ω' ↦ ‖O_curr ω' - h (x_curr ω')‖ ^ 2 | ℱ t] ω := by
    nlinarith [sq_nonneg γ]
  linarith

/-- **Sharp unconditional variance recursion of SEMA:** expectation form of
`Papers.«arxiv-2104.14840».condExp_sema_step_le_sharp`. -/
theorem integral_sema_step_le_sharp
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m} {t : ℕ} {γ L : ℝ} {h : H → H}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)
    (hL : 0 ≤ L) (hlip : ∀ a b : H, ‖h a - h b‖ ≤ L * ‖a - b‖)
    {x_prev x_curr z_curr z_next O_curr : Ω → H}
    (hx_curr_meas : StronglyMeasurable[ℱ t] x_curr)
    (hz_curr_meas : StronglyMeasurable[ℱ t] z_curr)
    (hx_prev_L2 : MemLp x_prev 2 P)
    (hx_curr_L2 : MemLp x_curr 2 P)
    (hz_curr_L2 : MemLp z_curr 2 P)
    (hO_curr_L2 : MemLp O_curr 2 P)
    (hO_cond : P[O_curr | ℱ t] =ᵐ[P] fun ω ↦ h (x_curr ω))
    (hz_next : z_next =ᵐ[P] fun ω ↦ (1 - γ) • z_curr ω + γ • O_curr ω) :
    ∫ ω, ‖z_next ω - h (x_curr ω)‖ ^ 2 ∂P ≤
      (1 - γ) * ∫ ω, ‖z_curr ω - h (x_prev ω)‖ ^ 2 ∂P +
        γ ^ 2 * ∫ ω, ‖O_curr ω - h (x_curr ω)‖ ^ 2 ∂P +
        L ^ 2 * (∫ ω, ‖x_curr ω - x_prev ω‖ ^ 2 ∂P) / γ := by
  have hcond := condExp_sema_step_le_sharp (x_prev := x_prev) hγ_pos hγ_le hL hlip
    hx_curr_meas hz_curr_meas hx_curr_L2 hz_curr_L2 hO_curr_L2 hO_cond hz_next
  have hh_prev_L2 : MemLp (fun ω ↦ h (x_prev ω)) 2 P :=
    memLp_lipschitz_comp hL hlip hx_prev_L2
  have h1_int : Integrable (fun ω ↦ (1 - γ) * ‖z_curr ω - h (x_prev ω)‖ ^ 2) P :=
    ((hz_curr_L2.sub hh_prev_L2).integrable_norm_pow (by norm_num)).const_mul (1 - γ)
  have h2_int :
      Integrable (fun ω ↦ γ ^ 2 * P[fun ω' ↦ ‖O_curr ω' - h (x_curr ω')‖ ^ 2 | ℱ t] ω) P :=
    integrable_condExp.const_mul (γ ^ 2)
  have h3_int : Integrable (fun ω ↦ L ^ 2 * ‖x_curr ω - x_prev ω‖ ^ 2 / γ) P := by
    have hbase : Integrable (fun ω ↦ L ^ 2 * ‖x_curr ω - x_prev ω‖ ^ 2) P :=
      ((hx_curr_L2.sub hx_prev_L2).integrable_norm_pow (by norm_num)).const_mul (L ^ 2)
    exact hbase.div_const γ
  have hrhs_int :
      Integrable (fun ω ↦ (1 - γ) * ‖z_curr ω - h (x_prev ω)‖ ^ 2 +
        γ ^ 2 * P[fun ω' ↦ ‖O_curr ω' - h (x_curr ω')‖ ^ 2 | ℱ t] ω +
        L ^ 2 * ‖x_curr ω - x_prev ω‖ ^ 2 / γ) P :=
    (h1_int.add h2_int).add h3_int
  have hint := integral_mono_ae integrable_condExp hrhs_int hcond
  rw [integral_condExp (ℱ.le t)] at hint
  refine hint.trans_eq ?_
  have hsplit :
      ∫ ω, ((1 - γ) * ‖z_curr ω - h (x_prev ω)‖ ^ 2 +
          γ ^ 2 * P[fun ω' ↦ ‖O_curr ω' - h (x_curr ω')‖ ^ 2 | ℱ t] ω +
          L ^ 2 * ‖x_curr ω - x_prev ω‖ ^ 2 / γ) ∂P =
        ∫ ω, (1 - γ) * ‖z_curr ω - h (x_prev ω)‖ ^ 2 ∂P +
          ∫ ω, γ ^ 2 * P[fun ω' ↦ ‖O_curr ω' - h (x_curr ω')‖ ^ 2 | ℱ t] ω ∂P +
          ∫ ω, L ^ 2 * ‖x_curr ω - x_prev ω‖ ^ 2 / γ ∂P := by
    rw [integral_add (f := fun ω ↦ (1 - γ) * ‖z_curr ω - h (x_prev ω)‖ ^ 2 +
            γ ^ 2 * P[fun ω' ↦ ‖O_curr ω' - h (x_curr ω')‖ ^ 2 | ℱ t] ω)
          (g := fun ω ↦ L ^ 2 * ‖x_curr ω - x_prev ω‖ ^ 2 / γ) (h1_int.add h2_int) h3_int,
      integral_add (f := fun ω ↦ (1 - γ) * ‖z_curr ω - h (x_prev ω)‖ ^ 2)
          (g := fun ω ↦ γ ^ 2 * P[fun ω' ↦ ‖O_curr ω' - h (x_curr ω')‖ ^ 2 | ℱ t] ω)
          h1_int h2_int]
  rw [hsplit, integral_const_mul, integral_const_mul, integral_condExp (ℱ.le t),
    integral_div, integral_const_mul]

/-- **Unconditional variance recursion of SEMA (factor `2 * γ ^ 2`):** expectation form of
`Papers.«arxiv-2104.14840».condExp_sema_step_le`. -/
theorem integral_sema_step_le
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m} {t : ℕ} {γ L : ℝ} {h : H → H}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)
    (hL : 0 ≤ L) (hlip : ∀ a b : H, ‖h a - h b‖ ≤ L * ‖a - b‖)
    {x_prev x_curr z_curr z_next O_curr : Ω → H}
    (hx_curr_meas : StronglyMeasurable[ℱ t] x_curr)
    (hz_curr_meas : StronglyMeasurable[ℱ t] z_curr)
    (hx_prev_L2 : MemLp x_prev 2 P)
    (hx_curr_L2 : MemLp x_curr 2 P)
    (hz_curr_L2 : MemLp z_curr 2 P)
    (hO_curr_L2 : MemLp O_curr 2 P)
    (hO_cond : P[O_curr | ℱ t] =ᵐ[P] fun ω ↦ h (x_curr ω))
    (hz_next : z_next =ᵐ[P] fun ω ↦ (1 - γ) • z_curr ω + γ • O_curr ω) :
    ∫ ω, ‖z_next ω - h (x_curr ω)‖ ^ 2 ∂P ≤
      (1 - γ) * ∫ ω, ‖z_curr ω - h (x_prev ω)‖ ^ 2 ∂P +
        2 * γ ^ 2 * ∫ ω, ‖O_curr ω - h (x_curr ω)‖ ^ 2 ∂P +
        L ^ 2 * (∫ ω, ‖x_curr ω - x_prev ω‖ ^ 2 ∂P) / γ := by
  have hsharp := integral_sema_step_le_sharp (x_prev := x_prev) hγ_pos hγ_le hL hlip
    hx_curr_meas hz_curr_meas hx_prev_L2 hx_curr_L2 hz_curr_L2 hO_curr_L2 hO_cond hz_next
  have hnonneg : 0 ≤ ∫ ω, ‖O_curr ω - h (x_curr ω)‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  nlinarith [sq_nonneg γ]

/-- **Sequence form of SEMA variance recursion:** for an adapted sequence `(x t, z (t + 1))`
updated by `z (t + 2) =ᵐ[P] (1 - γ (t + 1)) • z (t + 1) + γ (t + 1) • O (t + 1)` with
unbiased oracle `P[O (t + 1) | ℱ (t + 1)] =ᵐ[P] fun ω ↦ h (x (t + 1) ω)` on `t ≤ T`,
`∫ ‖z (t + 2) - h (x (t + 1))‖ ^ 2 ∂P` satisfies the one-step SEMA variance recursion for all
`t ≤ T`. -/
theorem integral_sema_seq_le
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m} {h : H → H} {L : ℝ}
    (hL : 0 ≤ L) (hlip : ∀ a b : H, ‖h a - h b‖ ≤ L * ‖a - b‖)
    {x z O : ℕ → Ω → H} {γ : ℕ → ℝ} {T : ℕ}
    (hγ_pos : ∀ t ≤ T, 0 < γ (t + 1))
    (hγ_le : ∀ t ≤ T, γ (t + 1) ≤ 1)
    (hx_meas : ∀ t ≤ T, StronglyMeasurable[ℱ (t + 1)] (x (t + 1)))
    (hz_meas : ∀ t ≤ T, StronglyMeasurable[ℱ (t + 1)] (z (t + 1)))
    (hx_L2 : ∀ t ≤ T + 1, MemLp (x t) 2 P)
    (hz_L2 : ∀ t ≤ T, MemLp (z (t + 1)) 2 P)
    (hO_L2 : ∀ t ≤ T, MemLp (O (t + 1)) 2 P)
    (hO_cond : ∀ t ≤ T, P[O (t + 1) | ℱ (t + 1)] =ᵐ[P] fun ω ↦ h (x (t + 1) ω))
    (hz_step : ∀ t ≤ T,
      z (t + 2) =ᵐ[P] fun ω ↦ (1 - γ (t + 1)) • z (t + 1) ω + γ (t + 1) • O (t + 1) ω) :
    ∀ t ≤ T,
      ∫ ω, ‖z (t + 2) ω - h (x (t + 1) ω)‖ ^ 2 ∂P ≤
        (1 - γ (t + 1)) * ∫ ω, ‖z (t + 1) ω - h (x t ω)‖ ^ 2 ∂P +
          2 * γ (t + 1) ^ 2 * ∫ ω, ‖O (t + 1) ω - h (x (t + 1) ω)‖ ^ 2 ∂P +
          L ^ 2 * (∫ ω, ‖x (t + 1) ω - x t ω‖ ^ 2 ∂P) / γ (t + 1) :=
  fun t ht ↦
    integral_sema_step_le (hγ_pos t ht) (hγ_le t ht) hL hlip
      (hx_meas t ht) (hz_meas t ht) (hx_L2 t (Nat.le_succ_of_le ht))
      (hx_L2 (t + 1) (Nat.succ_le_succ ht)) (hz_L2 t ht) (hO_L2 t ht)
      (hO_cond t ht) (hz_step t ht)

end SemaVarianceRecursion

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

open scoped ENNReal

private noncomputable def fairCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private noncomputable def fairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_fairCoinMeasure : IsProbabilityMeasure fairCoinMeasure where
  measure_univ := by simp [fairCoinMeasure, ENNReal.inv_two_add_inv_two]

private lemma integral_fairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂fairCoinMeasure = (f true + f false) / 2 := by
  have hinv : (2⁻¹ : ℝ≥0∞) ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have h1 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure hinv
  have h2 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure hinv
  rw [fairCoinMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private lemma condExp_bot_fairCoin (f : Bool → ℝ) :
    fairCoinMeasure[f | fairCoinFiltration 0] = fun _ ↦ (f true + f false) / 2 := by
  have hprob := isProbabilityMeasure_fairCoinMeasure
  change fairCoinMeasure[f | ⊥] = _
  rw [condExp_bot' (f := f)]
  ext _
  simp only [integral_fairCoinMeasure, measureReal_def, hprob.measure_univ,
    ENNReal.toReal_one, inv_one, one_smul]

/-- **Non-tautology witness for `IsEpsStationary`:** on the fair-coin probability space over
`Bool`, the point `x = 1` is `1`-stationary for `gradF = id` but not `(1 / 2)`-stationary. -/
theorem exists_isEpsStationary_and_not_isEpsStationary :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (x : Bool → ℝ),
      IsEpsStationary P id x 1 ∧ ¬ IsEpsStationary P id x (1 / 2) := by
  refine ⟨fairCoinMeasure, isProbabilityMeasure_fairCoinMeasure, fun _ ↦ 1,
    by rw [isEpsStationary_iff, integral_fairCoinMeasure]; norm_num,
    by rw [isEpsStationary_iff, integral_fairCoinMeasure]; norm_num⟩

/-- **Non-vacuity witness for `IsYPolyakLojasiewicz`:** on any seminormed additive commutative
group `E`, `(x, y) ↦ -‖y‖ ^ 2 / 2` satisfies `IsYPolyakLojasiewicz 1`. -/
theorem exists_isYPolyakLojasiewicz_quadratic (E : Type*) [SeminormedAddCommGroup E] :
    IsYPolyakLojasiewicz (E := E) (F := E) 1 (fun _ y ↦ -(‖y‖ ^ 2 / 2)) (fun _ y ↦ -y) := by
  refine isYPolyakLojasiewicz_of_forall_isMaxOn one_pos fun _ ↦ ⟨0, fun y _ ↦ ?_, fun y ↦ ?_⟩
  · change -(‖y‖ ^ 2 / 2) ≤ -(‖(0 : E)‖ ^ 2 / 2)
    rw [norm_zero, zero_pow two_ne_zero, zero_div, neg_zero, neg_nonpos]
    positivity
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      neg_zero, zero_sub, neg_neg, norm_neg]
    ring_nf
    exact le_rfl

/-- **Positive non-vacuity witness for SEMA variance recursion:** on `Bool` with `H = ℝ`,
`h = id` (`L = 1`), `γ = 1 / 2`, and zero-mean Rademacher oracle noise `O_curr = x_curr ± 1`,
every hypothesis of `condExp_sema_step_le_sharp` holds with exact variance `1` and strictly positive
conditional error. -/
theorem exists_nontrivial_sema_step_witness :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℕ inferInstance)
      (x_prev x_curr z_curr z_next O_curr : Bool → ℝ),
      StronglyMeasurable[ℱ 0] x_curr ∧ StronglyMeasurable[ℱ 0] z_curr ∧
      MemLp x_prev 2 P ∧ MemLp x_curr 2 P ∧ MemLp z_curr 2 P ∧ MemLp O_curr 2 P ∧
      (P[O_curr | ℱ 0] =ᵐ[P] fun b ↦ id (x_curr b)) ∧
      (z_next =ᵐ[P] fun b ↦ (1 / 2 : ℝ) • z_curr b + (1 / 2 : ℝ) • O_curr b) ∧
      0 < ∫ b, ‖O_curr b - id (x_curr b)‖ ^ 2 ∂P ∧
      P[fun b ↦ ‖z_next b - id (x_curr b)‖ ^ 2 | ℱ 0] ≤ᵐ[P]
        fun b ↦ (1 - (1 / 2 : ℝ)) * ‖z_curr b - id (x_prev b)‖ ^ 2 +
          (1 / 2 : ℝ) ^ 2 * P[fun b' ↦ ‖O_curr b' - id (x_curr b')‖ ^ 2 | ℱ 0] b +
          (1 : ℝ) ^ 2 * ‖x_curr b - x_prev b‖ ^ 2 / (1 / 2 : ℝ) := by
  have hprob := isProbabilityMeasure_fairCoinMeasure
  let x_prev : Bool → ℝ := fun _ ↦ 0
  let x_curr : Bool → ℝ := fun _ ↦ 1
  let z_curr : Bool → ℝ := fun _ ↦ 0
  let O_curr : Bool → ℝ := fun b ↦ if b then 2 else 0
  let z_next : Bool → ℝ := fun b ↦ (1 / 2 : ℝ) • z_curr b + (1 / 2 : ℝ) • O_curr b
  have hO_L2 : MemLp O_curr 2 fairCoinMeasure :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 2
      (Eventually.of_forall fun b ↦ by cases b <;> norm_num [O_curr])
  have hO_cond : fairCoinMeasure[O_curr | fairCoinFiltration 0] =ᵐ[fairCoinMeasure]
      fun b ↦ id (x_curr b) := by
    rw [condExp_bot_fairCoin]
    exact Eventually.of_forall fun b ↦ by norm_num [O_curr, x_curr]
  have hbound := condExp_sema_step_le_sharp (P := fairCoinMeasure) (ℱ := fairCoinFiltration)
    (t := 0) (γ := 1 / 2) (L := 1) (h := id) (by norm_num) (by norm_num) zero_le_one
    (fun a b ↦ by simp) (x_prev := x_prev) (z_next := z_next) stronglyMeasurable_const
    stronglyMeasurable_const (memLp_const 1) (memLp_const 0) hO_L2 hO_cond
    (Eventually.of_forall fun _ ↦ by simp only [z_next]; norm_num)
  refine ⟨fairCoinMeasure, hprob, fairCoinFiltration, x_prev, x_curr, z_curr, z_next, O_curr,
    stronglyMeasurable_const, stronglyMeasurable_const, memLp_const 0, memLp_const 1,
    memLp_const 0, hO_L2, hO_cond, Eventually.of_forall fun _ ↦ rfl, ?_, ?_⟩
  · simp only [O_curr, id_eq, x_curr, Real.norm_eq_abs, sq_abs, integral_fairCoinMeasure]
    norm_num
  · simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hbound

/-- **Sharpness witness for `γ ≤ 1` in SEMA variance recursion:** dropping `γ ≤ 1` (taking
`γ = 2`) invalidates `condExp_sema_step_le` even deterministically with `h = 0` and
`O_curr = 0`. -/
theorem exists_sema_step_violating_bound_of_gt_one :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℕ inferInstance)
      (x_prev x_curr z_curr z_next O_curr : Bool → ℝ),
      StronglyMeasurable[ℱ 0] x_curr ∧ StronglyMeasurable[ℱ 0] z_curr ∧
      MemLp x_curr 2 P ∧ MemLp z_curr 2 P ∧ MemLp O_curr 2 P ∧
      (P[O_curr | ℱ 0] =ᵐ[P] fun _ ↦ (0 : ℝ)) ∧
      (z_next =ᵐ[P] fun b ↦ (1 - (2 : ℝ)) • z_curr b + (2 : ℝ) • O_curr b) ∧
      ¬ (P[fun b ↦ ‖z_next b - (0 : ℝ)‖ ^ 2 | ℱ 0] ≤ᵐ[P]
          fun b ↦ (1 - (2 : ℝ)) * ‖z_curr b - (0 : ℝ)‖ ^ 2 +
            2 * (2 : ℝ) ^ 2 * P[fun b' ↦ ‖O_curr b' - (0 : ℝ)‖ ^ 2 | ℱ 0] b +
            (0 : ℝ) ^ 2 * ‖x_curr b - x_prev b‖ ^ 2 / (2 : ℝ)) := by
  have hprob := isProbabilityMeasure_fairCoinMeasure
  let z_curr : Bool → ℝ := fun _ ↦ 1
  let z_next : Bool → ℝ := fun _ ↦ -1
  refine ⟨fairCoinMeasure, hprob, fairCoinFiltration, fun _ ↦ 0, fun _ ↦ 0, z_curr, z_next,
    fun _ ↦ 0, stronglyMeasurable_const, stronglyMeasurable_const, memLp_const 0, memLp_const 1,
    memLp_const 0,
    by rw [condExp_bot_fairCoin]; exact Eventually.of_forall fun _ ↦ by norm_num,
    Eventually.of_forall fun _ ↦ by norm_num [z_next, z_curr], fun hle ↦ ?_⟩
  rw [condExp_bot_fairCoin, condExp_bot_fairCoin] at hle
  obtain ⟨b, hb⟩ := hle.exists
  simp only [z_next, z_curr] at hb
  norm_num at hb

end Witnesses

end Papers.arxiv_2104_14840

end
