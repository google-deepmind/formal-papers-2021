module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dario Benedetto, Emanuele Caglioti, Stefano
   Rossi, "Mean-field limit for particle systems with topological interactions",
   arXiv:2110.08099 (v1, 2021-10-15), https://arxiv.org/abs/2110.08099. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2110_08099.ThreeAgentDiscontinuity
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# One-Dimensional Iso-Rank Counterexample

This module formalizes the one-dimensional ($d = 1$, $N = 3$) open-box counterexample to the
literal statement of Lemma 3.2 (``) in Benedetto–Caglioti–Rossi
(arXiv:2110.08099v2, Section 3):

For the positive, strictly decreasing, globally Lipschitz communication kernel `erratumKernel`
($K(z) = 2 - z / 10$), there exists a nonempty open box `erratumInitialBox` of positive
$6$-dimensional Lebesgue measure inside $\mathcal{R}$ from which every unique particle trajectory
first exits $\mathcal{R}$ at $t_* > 0$ via a transverse two-agent crossing
$X_1(t_*) = X_2(t_*) \ne X_3(t_*)$ belonging to $\mathcal{S} \setminus \mathcal{S}_r$ while
lying in the extended iso-rank regular locus $\mathcal{S}_r^*$.

## Main declarations

* `erratumKernel`, `erratumKernel_def`, `erratumKernel_pos_on_Icc`, `strictAnti_erratumKernel`,
  `lipschitzWith_erratumKernel`.
* `erratumInitialBox`, `erratumInitialBox_def`, `mem_erratumInitialBox_iff`,
  `isOpen_erratumInitialBox`, `erratumInitialBox_nonempty`, `volume_erratumInitialBox_pos`.
* `erratumInitialBox_reaches_isoRank_singular`,
  `exists_open_box_pos_volume_hitting_isoRank_singular_dim_one`.

## Source correspondence

* Section 3 (``):
  `Papers.arxiv_2110_08099.erratumKernel`, `Papers.arxiv_2110_08099.erratumInitialBox`,
  `Papers.arxiv_2110_08099.volume_erratumInitialBox_pos`,
  `Papers.arxiv_2110_08099.erratumInitialBox_reaches_isoRank_singular`,
  `Papers.arxiv_2110_08099.exists_open_box_pos_volume_hitting_isoRank_singular_dim_one`.

## Formalization Notes

* Statement discrepancy in Section 3 (``, arXiv:2110.08099v2) for $d = 1$:
  Definition 3.1 requires $x_i$, $x_j$, $x_k$ to be pairwise distinct on $\mathcal{S}_r$. When
  $d \ge 2$, pairwise collisions $x_i = x_j$ have codimension $d \ge 2$, whereas for $d = 1$ a
  transverse two-agent crossing $x_1 = x_2 \ne x_3$ has codimension $1$ and automatically satisfies
  $|x_1 - x_3| = |x_2 - x_3|$. Consequently, `erratumInitialBox` gives an open set of positive
  $6$-dimensional Lebesgue measure in $\mathcal{R}$ whose trajectories hit
  $\mathcal{S} \setminus \mathcal{S}_r$ at their first exit time $t_* > 0$. Dropping $x_i \ne x_j$
  while retaining $x_i \ne x_k$ and $x_j \ne x_k$ (`isIsoRankRegularStateExt`, $\mathcal{S}_r^*$)
  places these crossings in the regular iso-rank locus across all dimensions $d \ge 1$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace Papers.arxiv_2110_08099

section Helpers1D

private lemma fin3_forall {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i; exacts [h0, h1, h2]⟩

private lemma eq_single0 (v : EuclideanSpace ℝ (Fin 1)) :
    v = EuclideanSpace.single 0 (v 0) := by
  ext i; rw [Subsingleton.elim i 0]; simp

private lemma single0_apply (x : ℝ) : (EuclideanSpace.single (0 : Fin 1) x) 0 = x := by simp

private lemma dist_fin1 (u v : EuclideanSpace ℝ (Fin 1)) : dist u v = |u 0 - v 0| := by
  conv_lhs => rw [eq_single0 u, eq_single0 v]
  rw [dist_eq_norm, ← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs]

private lemma inner_fin1 (u v : EuclideanSpace ℝ (Fin 1)) : inner ℝ u v = u 0 * v 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm]

private lemma dist_fin3_ordered {X : Fin 3 → EuclideanSpace ℝ (Fin 1)}
    (h01 : (X 0) 0 < (X 1) 0) (h12 : (X 1) 0 < (X 2) 0) :
    dist (X 0) (X 1) = (X 1) 0 - (X 0) 0 ∧ dist (X 1) (X 0) = (X 1) 0 - (X 0) 0 ∧
    dist (X 0) (X 2) = (X 2) 0 - (X 0) 0 ∧ dist (X 2) (X 0) = (X 2) 0 - (X 0) 0 ∧
    dist (X 1) (X 2) = (X 2) 0 - (X 1) 0 ∧ dist (X 2) (X 1) = (X 2) 0 - (X 1) 0 := by
  have h0 : dist (X 0) (X 1) = (X 1) 0 - (X 0) 0 := by
    rw [dist_fin1, abs_of_neg (by linarith)]; ring
  have h1 : dist (X 0) (X 2) = (X 2) 0 - (X 0) 0 := by
    rw [dist_fin1, abs_of_neg (by linarith)]; ring
  have h2 : dist (X 1) (X 2) = (X 2) 0 - (X 1) 0 := by
    rw [dist_fin1, abs_of_neg (by linarith)]; ring
  exact ⟨h0, (dist_comm _ _).trans h0, h1, (dist_comm _ _).trans h1, h2, (dist_comm _ _).trans h2⟩

end Helpers1D

section DimOneErratumCounterexample

/-- Strictly positive, strictly decreasing, Lipschitz communication kernel $K(z) = 2 - z / 10$
satisfying all standing assumptions of the model on $[0, 1]$. -/
def erratumKernel (z : ℝ) : ℝ := 2 - z / 10

/-- Defining equation for `erratumKernel`. -/
theorem erratumKernel_def (z : ℝ) : erratumKernel z = 2 - z / 10 := rfl

/-- `erratumKernel` is strictly positive on `[0, 1]`. -/
theorem erratumKernel_pos_on_Icc {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) : 0 < erratumKernel z := by
  rw [erratumKernel_def]; linarith [hz.2]

/-- `erratumKernel` is strictly decreasing (`StrictAnti`) on `ℝ`. -/
theorem strictAnti_erratumKernel : StrictAnti erratumKernel := fun _ _ hxy ↦ by
  rw [erratumKernel_def, erratumKernel_def]; linarith

/-- `erratumKernel` is globally `1`-Lipschitz. -/
theorem lipschitzWith_erratumKernel : LipschitzWith 1 erratumKernel := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [erratumKernel_def, Real.dist_eq, NNReal.coe_one, one_mul]
  rw [show 2 - x / 10 - (2 - y / 10) = -(x - y) / 10 by ring, abs_div, abs_neg]
  have : (0 : ℝ) ≤ |x - y| := abs_nonneg _
  norm_num; linarith

/-- Nonempty open 6-dimensional phase-space box in
`(Fin 3 → EuclideanSpace ℝ (Fin 1)) × (Fin 3 → EuclideanSpace ℝ (Fin 1))` whose trajectories all
reach a transverse two-agent crossing in $\mathcal{S} \setminus \mathcal{S}_r$. -/
def erratumInitialBox :
    Set ((Fin 3 → EuclideanSpace ℝ (Fin 1)) × (Fin 3 → EuclideanSpace ℝ (Fin 1))) :=
  (Set.univ.pi ![{v | v 0 ∈ Set.Ioo (-2 / 10 : ℝ) (-1 / 10)},
      {v | v 0 ∈ Set.Ioo (1 / 10 : ℝ) (2 / 10)}, {v | v 0 ∈ Set.Ioo (9 : ℝ) 11}]) ×ˢ
    (Set.univ.pi ![{v | v 0 ∈ Set.Ioo (9 / 10 : ℝ) (11 / 10)},
      {v | v 0 ∈ Set.Ioo (-11 / 10 : ℝ) (-9 / 10)}, {v | v 0 ∈ Set.Ioo (-1 / 10 : ℝ) (1 / 10)}])

/-- Defining equation for `erratumInitialBox`. -/
theorem erratumInitialBox_def :
    erratumInitialBox =
      (Set.univ.pi ![{v : EuclideanSpace ℝ (Fin 1) | v 0 ∈ Set.Ioo (-2 / 10 : ℝ) (-1 / 10)},
          {v | v 0 ∈ Set.Ioo (1 / 10 : ℝ) (2 / 10)}, {v | v 0 ∈ Set.Ioo (9 : ℝ) 11}]) ×ˢ
        (Set.univ.pi ![{v : EuclideanSpace ℝ (Fin 1) | v 0 ∈ Set.Ioo (9 / 10 : ℝ) (11 / 10)},
          {v | v 0 ∈ Set.Ioo (-11 / 10 : ℝ) (-9 / 10)},
          {v | v 0 ∈ Set.Ioo (-1 / 10 : ℝ) (1 / 10)}]) := rfl

theorem mem_erratumInitialBox_iff {X₀ V₀ : Fin 3 → EuclideanSpace ℝ (Fin 1)} :
    (X₀, V₀) ∈ erratumInitialBox ↔
      (X₀ 0) 0 ∈ Set.Ioo (-2 / 10 : ℝ) (-1 / 10) ∧
      (X₀ 1) 0 ∈ Set.Ioo (1 / 10 : ℝ) (2 / 10) ∧
      (X₀ 2) 0 ∈ Set.Ioo (9 : ℝ) 11 ∧
      (V₀ 0) 0 ∈ Set.Ioo (9 / 10 : ℝ) (11 / 10) ∧
      (V₀ 1) 0 ∈ Set.Ioo (-11 / 10 : ℝ) (-9 / 10) ∧
      (V₀ 2) 0 ∈ Set.Ioo (-1 / 10 : ℝ) (1 / 10) := by
  rw [erratumInitialBox_def, Set.mem_prod, Set.mem_univ_pi, Set.mem_univ_pi, fin3_forall,
    fin3_forall]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Set.mem_ofPred_eq]
  tauto

/-- `erratumInitialBox` is open in the 6-dimensional 3-agent phase space. -/
theorem isOpen_erratumInitialBox : IsOpen erratumInitialBox := by
  have hcoord : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) := PiLp.continuous_apply 2 _ 0
  rw [erratumInitialBox_def]
  refine (isOpen_set_pi Set.finite_univ ?_).prod (isOpen_set_pi Set.finite_univ ?_) <;>
    (rw [fin3_forall]; exact ⟨fun _ ↦ isOpen_Ioo.preimage hcoord,
      fun _ ↦ isOpen_Ioo.preimage hcoord, fun _ ↦ isOpen_Ioo.preimage hcoord⟩)

/-- `erratumInitialBox` is nonempty. -/
theorem erratumInitialBox_nonempty : erratumInitialBox.Nonempty := by
  refine ⟨(![EuclideanSpace.single 0 (-3 / 20), EuclideanSpace.single 0 (3 / 20),
      EuclideanSpace.single 0 10],
    ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 (-1), EuclideanSpace.single 0 0]), ?_⟩
  rw [mem_erratumInitialBox_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, single0_apply,
    Set.mem_Ioo]; norm_num

/-- `erratumInitialBox` has strictly positive 6-dimensional Lebesgue measure. -/
theorem volume_erratumInitialBox_pos :
    0 < (volume : Measure
      ((Fin 3 → EuclideanSpace ℝ (Fin 1)) × (Fin 3 → EuclideanSpace ℝ (Fin 1))))
      erratumInitialBox := by
  have hcoord : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) := PiLp.continuous_apply 2 _ 0
  have h1d {a b : ℝ} (hab : a < b) :
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) {v | v 0 ∈ Set.Ioo a b} ≠ 0 :=
    ((isOpen_Ioo.preimage hcoord).measure_pos volume ⟨EuclideanSpace.single 0 ((a + b) / 2),
      by simp [Set.mem_Ioo]; constructor <;> linarith⟩).ne'
  rw [erratumInitialBox_def, Measure.volume_eq_prod, Measure.prod_prod, volume_pi_pi, volume_pi_pi,
    Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ENNReal.mul_pos
    (mul_ne_zero (mul_ne_zero (h1d (by norm_num)) (h1d (by norm_num))) (h1d (by norm_num)))
    (mul_ne_zero (mul_ne_zero (h1d (by norm_num)) (h1d (by norm_num))) (h1d (by norm_num)))

private lemma isRegularAgentState_of_left_chamber {X V : Fin 3 → EuclideanSpace ℝ (Fin 1)}
    (h01 : (X 0) 0 < (X 1) 0) (hgap : (X 1) 0 - (X 0) 0 < (X 2) 0 - (X 1) 0) :
    isRegularAgentState X V := by
  rw [isRegularAgentState_iff]
  obtain ⟨hd01, hd10, hd02, hd20, hd12, hd21⟩ := dist_fin3_ordered h01 (by linarith)
  simp only [fin3_forall]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩, ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩,
    ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩⟩ <;> intro hij hik hjk <;>
    (try exact absurd rfl hij) <;> (try exact absurd rfl hik) <;> (try exact absurd rfl hjk) <;>
    linarith

private def erratumRateA : ℝ := (3 : ℝ)⁻¹ * erratumKernel (2 / 3)
private def erratumRateB : ℝ := (3 : ℝ)⁻¹ * erratumKernel 1
private def erratumEig1 : ℝ := 2 * erratumRateA + erratumRateB
private def erratumEig2 : ℝ := erratumRateA + 2 * erratumRateB

private lemma erratum_rates_eq :
    erratumRateA = 29 / 45 ∧ erratumRateB = 19 / 30 ∧
    erratumEig1 = 173 / 90 ∧ erratumEig2 = 172 / 90 := by
  simp only [erratumRateA, erratumRateB, erratumEig1, erratumEig2, erratumKernel_def]; norm_num

private def erratumSolVel (V₀ : Fin 3 → EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    Fin 3 → EuclideanSpace ℝ (Fin 1) :=
  let w12 := V₀ 0 - V₀ 1
  let w13 := V₀ 0 - V₀ 2
  let v0 := V₀ 0 - (erratumRateA / erratumEig1 * (1 - Real.exp (-erratumEig1 * t))) • w12 -
    (erratumRateB / erratumEig2 * (1 - Real.exp (-erratumEig2 * t))) • w13
  ![v0, v0 - Real.exp (-erratumEig1 * t) • w12, v0 - Real.exp (-erratumEig2 * t) • w13]

private def erratumSolPos (X₀ V₀ : Fin 3 → EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    Fin 3 → EuclideanSpace ℝ (Fin 1) :=
  let w12 := V₀ 0 - V₀ 1
  let w13 := V₀ 0 - V₀ 2
  let φ1 := (1 - Real.exp (-erratumEig1 * t)) / erratumEig1
  let φ2 := (1 - Real.exp (-erratumEig2 * t)) / erratumEig2
  let dx0 := t • V₀ 0 - (erratumRateA / erratumEig1 * (t - φ1)) • w12 -
    (erratumRateB / erratumEig2 * (t - φ2)) • w13
  ![X₀ 0 + dx0, X₀ 1 + dx0 - φ1 • w12, X₀ 2 + dx0 - φ2 • w13]

private def erratumExitTime (X₀ V₀ : Fin 3 → EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -erratumEig1⁻¹ * Real.log (1 - erratumEig1 * ((X₀ 1) 0 - (X₀ 0) 0) / ((V₀ 0) 0 - (V₀ 1) 0))

private lemma hasDerivAt_erratumSol (X₀ V₀ : Fin 3 → EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    (∀ i, HasDerivAt (fun s ↦ erratumSolPos X₀ V₀ s i) (erratumSolVel V₀ t i) t) ∧
    HasDerivAt (fun s ↦ erratumSolVel V₀ s 0)
      (erratumRateA • (erratumSolVel V₀ t 1 - erratumSolVel V₀ t 0) +
        erratumRateB • (erratumSolVel V₀ t 2 - erratumSolVel V₀ t 0)) t ∧
    HasDerivAt (fun s ↦ erratumSolVel V₀ s 1)
      (erratumRateA • (erratumSolVel V₀ t 0 - erratumSolVel V₀ t 1) +
        erratumRateB • (erratumSolVel V₀ t 2 - erratumSolVel V₀ t 1)) t ∧
    HasDerivAt (fun s ↦ erratumSolVel V₀ s 2)
      (erratumRateA • (erratumSolVel V₀ t 1 - erratumSolVel V₀ t 2) +
        erratumRateB • (erratumSolVel V₀ t 0 - erratumSolVel V₀ t 2)) t := by
  obtain ⟨ha, hb, heig1, heig2⟩ := erratum_rates_eq
  have heig1_ne : erratumEig1 ≠ 0 := by linarith
  have heig2_ne : erratumEig2 ≠ 0 := by linarith
  have he1 : HasDerivAt (fun s ↦ Real.exp (-erratumEig1 * s))
      (-erratumEig1 * Real.exp (-erratumEig1 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-erratumEig1)).exp
  have he2 : HasDerivAt (fun s ↦ Real.exp (-erratumEig2 * s))
      (-erratumEig2 * Real.exp (-erratumEig2 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-erratumEig2)).exp
  have hφ1 : HasDerivAt (fun s ↦ (1 - Real.exp (-erratumEig1 * s)) / erratumEig1)
      (Real.exp (-erratumEig1 * t)) t := by
    rw [show Real.exp (-erratumEig1 * t) =
      (0 - -erratumEig1 * Real.exp (-erratumEig1 * t)) / erratumEig1 by field_simp; ring]
    exact (((hasDerivAt_const t (1 : ℝ)).fun_sub he1).div_const erratumEig1)
  have hφ2 : HasDerivAt (fun s ↦ (1 - Real.exp (-erratumEig2 * s)) / erratumEig2)
      (Real.exp (-erratumEig2 * t)) t := by
    rw [show Real.exp (-erratumEig2 * t) =
      (0 - -erratumEig2 * Real.exp (-erratumEig2 * t)) / erratumEig2 by field_simp; ring]
    exact (((hasDerivAt_const t (1 : ℝ)).fun_sub he2).div_const erratumEig2)
  have hψ1 := (hasDerivAt_id t).fun_sub hφ1
  have hψ2 := (hasDerivAt_id t).fun_sub hφ2
  have hv0 : HasDerivAt (fun s ↦ erratumSolVel V₀ s 0)
      (0 - (erratumRateA * Real.exp (-erratumEig1 * t)) • (V₀ 0 - V₀ 1) -
        (erratumRateB * Real.exp (-erratumEig2 * t)) • (V₀ 0 - V₀ 2)) t := by
    simp only [erratumSolVel, Matrix.cons_val_zero]
    have hc1 : HasDerivAt (fun s ↦ erratumRateA / erratumEig1 * (1 - Real.exp (-erratumEig1 * s)))
        (erratumRateA * Real.exp (-erratumEig1 * t)) t := by
      rw [show erratumRateA * Real.exp (-erratumEig1 * t) = erratumRateA / erratumEig1 *
        (0 - -erratumEig1 * Real.exp (-erratumEig1 * t)) by field_simp; ring]
      exact (((hasDerivAt_const t (1 : ℝ)).fun_sub he1).const_mul (erratumRateA / erratumEig1))
    have hc2 : HasDerivAt (fun s ↦ erratumRateB / erratumEig2 * (1 - Real.exp (-erratumEig2 * s)))
        (erratumRateB * Real.exp (-erratumEig2 * t)) t := by
      rw [show erratumRateB * Real.exp (-erratumEig2 * t) = erratumRateB / erratumEig2 *
        (0 - -erratumEig2 * Real.exp (-erratumEig2 * t)) by field_simp; ring]
      exact (((hasDerivAt_const t (1 : ℝ)).fun_sub he2).const_mul (erratumRateB / erratumEig2))
    exact (((hasDerivAt_const t (V₀ 0)).fun_sub (hc1.smul_const (V₀ 0 - V₀ 1))).fun_sub
      (hc2.smul_const (V₀ 0 - V₀ 2)))
  have hdx0 : HasDerivAt (fun s ↦ s • V₀ 0 -
        (erratumRateA / erratumEig1 * (s - (1 - Real.exp (-erratumEig1 * s)) / erratumEig1)) •
          (V₀ 0 - V₀ 1) -
        (erratumRateB / erratumEig2 * (s - (1 - Real.exp (-erratumEig2 * s)) / erratumEig2)) •
          (V₀ 0 - V₀ 2)) (erratumSolVel V₀ t 0) t := by
    simp only [erratumSolVel, Matrix.cons_val_zero]
    rw [show V₀ 0 - (erratumRateA / erratumEig1 * (1 - Real.exp (-erratumEig1 * t))) • (V₀ 0 - V₀ 1)
      - (erratumRateB / erratumEig2 * (1 - Real.exp (-erratumEig2 * t))) • (V₀ 0 - V₀ 2) =
      (1 : ℝ) • V₀ 0 -
        (erratumRateA / erratumEig1 * (1 - Real.exp (-erratumEig1 * t))) • (V₀ 0 - V₀ 1) -
        (erratumRateB / erratumEig2 * (1 - Real.exp (-erratumEig2 * t))) • (V₀ 0 - V₀ 2) by
      rw [one_smul]]
    exact (((hasDerivAt_id t).smul_const (V₀ 0)).fun_sub
      ((hψ1.const_mul (erratumRateA / erratumEig1)).smul_const (V₀ 0 - V₀ 1))).fun_sub
      ((hψ2.const_mul (erratumRateB / erratumEig2)).smul_const (V₀ 0 - V₀ 2))
  rw [fin3_forall]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa [erratumSolPos] using (hasDerivAt_const t (X₀ 0)).fun_add hdx0
  · simpa [erratumSolPos, erratumSolVel] using
      ((hasDerivAt_const t (X₀ 1)).fun_add hdx0).fun_sub (hφ1.smul_const (V₀ 0 - V₀ 1))
  · simpa [erratumSolPos, erratumSolVel] using
      ((hasDerivAt_const t (X₀ 2)).fun_add hdx0).fun_sub (hφ2.smul_const (V₀ 0 - V₀ 2))
  · rw [show erratumRateA • (erratumSolVel V₀ t 1 - erratumSolVel V₀ t 0) +
        erratumRateB • (erratumSolVel V₀ t 2 - erratumSolVel V₀ t 0) =
      0 - (erratumRateA * Real.exp (-erratumEig1 * t)) • (V₀ 0 - V₀ 1) -
        (erratumRateB * Real.exp (-erratumEig2 * t)) • (V₀ 0 - V₀ 2) by
      ext k; rw [Subsingleton.elim k 0]; simp [erratumSolVel]; ring]
    exact hv0
  · have hv1 : HasDerivAt (fun s ↦ erratumSolVel V₀ s 1) _ t :=
      hv0.fun_sub (he1.smul_const (V₀ 0 - V₀ 1))
    rw [show erratumRateA • (erratumSolVel V₀ t 0 - erratumSolVel V₀ t 1) +
          erratumRateB • (erratumSolVel V₀ t 2 - erratumSolVel V₀ t 1) =
        0 - (erratumRateA * Real.exp (-erratumEig1 * t)) • (V₀ 0 - V₀ 1) -
          (erratumRateB * Real.exp (-erratumEig2 * t)) • (V₀ 0 - V₀ 2) -
          (-erratumEig1 * Real.exp (-erratumEig1 * t)) • (V₀ 0 - V₀ 1) by
      ext k; rw [Subsingleton.elim k 0]; simp [erratumSolVel, erratumEig1]; ring]
    exact hv1
  · have hv2 : HasDerivAt (fun s ↦ erratumSolVel V₀ s 2) _ t :=
      hv0.fun_sub (he2.smul_const (V₀ 0 - V₀ 2))
    rw [show erratumRateA • (erratumSolVel V₀ t 1 - erratumSolVel V₀ t 2) +
          erratumRateB • (erratumSolVel V₀ t 0 - erratumSolVel V₀ t 2) =
        0 - (erratumRateA * Real.exp (-erratumEig1 * t)) • (V₀ 0 - V₀ 1) -
          (erratumRateB * Real.exp (-erratumEig2 * t)) • (V₀ 0 - V₀ 2) -
          (-erratumEig2 * Real.exp (-erratumEig2 * t)) • (V₀ 0 - V₀ 2) by
      ext k; rw [Subsingleton.elim k 0]; simp [erratumSolVel, erratumEig2]; ring]
    exact hv2

private lemma eq_const_of_hasDerivAt_zero {f : ℝ → ℝ} {τ : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 τ))
    (hf_deriv : ∀ s ∈ Set.Ioo 0 τ, HasDerivAt f 0 s) :
    ∀ t ∈ Set.Icc 0 τ, f t = f 0 := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ (0 : ℝ)) ht_pos
      (hf_cont.mono (Set.Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hf_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
    have hsub : f t - f 0 = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right (by linarith)
    linarith

private lemma erratum_linear_unique_on_Icc {X₀ V₀ : Fin 3 → EuclideanSpace ℝ (Fin 1)}
    {Y W : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 1)} {τ : ℝ}
    (hY0 : Y 0 = X₀) (hW0 : W 0 = V₀)
    (hY_cont : ∀ i, ContinuousOn (fun s ↦ Y s i) (Set.Icc 0 τ))
    (hW_cont : ∀ i, ContinuousOn (fun s ↦ W s i) (Set.Icc 0 τ))
    (hY_deriv : ∀ i, ∀ s ∈ Set.Ioo 0 τ, HasDerivAt (fun u ↦ Y u i) (W s i) s)
    (hW0_deriv : ∀ s ∈ Set.Ioo 0 τ, HasDerivAt (fun u ↦ W u 0)
      (erratumRateA • (W s 1 - W s 0) + erratumRateB • (W s 2 - W s 0)) s)
    (hW1_deriv : ∀ s ∈ Set.Ioo 0 τ, HasDerivAt (fun u ↦ W u 1)
      (erratumRateA • (W s 0 - W s 1) + erratumRateB • (W s 2 - W s 1)) s)
    (hW2_deriv : ∀ s ∈ Set.Ioo 0 τ, HasDerivAt (fun u ↦ W u 2)
      (erratumRateA • (W s 1 - W s 2) + erratumRateB • (W s 0 - W s 2)) s) :
    ∀ t ∈ Set.Icc 0 τ, Y t = erratumSolPos X₀ V₀ t ∧ W t = erratumSolVel V₀ t := by
  have coord_deriv {g : ℝ → EuclideanSpace ℝ (Fin 1)} {g' : EuclideanSpace ℝ (Fin 1)} {s : ℝ}
      (hg : HasDerivAt g g' s) : HasDerivAt (fun u ↦ (g u) 0) (g' 0) s :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt s hg
  have coord_cont {g : ℝ → EuclideanSpace ℝ (Fin 1)} (hg : ContinuousOn g (Set.Icc 0 τ)) :
      ContinuousOn (fun u ↦ (g u) 0) (Set.Icc 0 τ) :=
    (PiLp.continuous_apply 2 _ 0).comp_continuousOn hg
  let δV : ℝ → Fin 3 → ℝ := fun s i ↦ (W s i - erratumSolVel V₀ s i) 0
  let δX : ℝ → Fin 3 → ℝ := fun s i ↦ (Y s i - erratumSolPos X₀ V₀ s i) 0
  have hX_sol_diff : ∀ i, Differentiable ℝ (fun s ↦ erratumSolPos X₀ V₀ s i) :=
    fun i s ↦ ((hasDerivAt_erratumSol X₀ V₀ s).1 i).differentiableAt
  have hV_sol_diff : ∀ i, Differentiable ℝ (fun s ↦ erratumSolVel V₀ s i) := by
    rw [fin3_forall]
    exact ⟨fun s ↦ (hasDerivAt_erratumSol X₀ V₀ s).2.1.differentiableAt,
      fun s ↦ (hasDerivAt_erratumSol X₀ V₀ s).2.2.1.differentiableAt,
      fun s ↦ (hasDerivAt_erratumSol X₀ V₀ s).2.2.2.differentiableAt⟩
  have hδV_cont : ∀ i, ContinuousOn (fun s ↦ δV s i) (Set.Icc 0 τ) := fun i ↦
    coord_cont ((hW_cont i).sub (hV_sol_diff i).continuous.continuousOn)
  have hδX_cont : ∀ i, ContinuousOn (fun s ↦ δX s i) (Set.Icc 0 τ) := fun i ↦
    coord_cont ((hY_cont i).sub (hX_sol_diff i).continuous.continuousOn)
  have hδV0_init : ∀ i, δV 0 i = 0 := by rw [fin3_forall]; simp [δV, hW0, erratumSolVel]
  have hδX0_init : ∀ i, δX 0 i = 0 := by rw [fin3_forall]; simp [δX, hY0, erratumSolPos]
  have hδV_deriv : ∀ s ∈ Set.Ioo 0 τ,
      HasDerivAt (fun u ↦ δV u 0)
        (erratumRateA * (δV s 1 - δV s 0) + erratumRateB * (δV s 2 - δV s 0)) s ∧
      HasDerivAt (fun u ↦ δV u 1)
        (erratumRateA * (δV s 0 - δV s 1) + erratumRateB * (δV s 2 - δV s 1)) s ∧
      HasDerivAt (fun u ↦ δV u 2)
        (erratumRateA * (δV s 1 - δV s 2) + erratumRateB * (δV s 0 - δV s 2)) s := by
    intro s hs
    obtain ⟨_, d0, d1, d2⟩ := hasDerivAt_erratumSol X₀ V₀ s
    refine ⟨?_, ?_, ?_⟩
    · have h := coord_deriv ((hW0_deriv s hs).fun_sub d0)
      rw [show erratumRateA * (δV s 1 - δV s 0) + erratumRateB * (δV s 2 - δV s 0) =
        ((erratumRateA • (W s 1 - W s 0) + erratumRateB • (W s 2 - W s 0)) -
          (erratumRateA • (erratumSolVel V₀ s 1 - erratumSolVel V₀ s 0) +
            erratumRateB • (erratumSolVel V₀ s 2 - erratumSolVel V₀ s 0))) 0 by simp [δV]; ring]
      exact h
    · have h := coord_deriv ((hW1_deriv s hs).fun_sub d1)
      rw [show erratumRateA * (δV s 0 - δV s 1) + erratumRateB * (δV s 2 - δV s 1) =
        ((erratumRateA • (W s 0 - W s 1) + erratumRateB • (W s 2 - W s 1)) -
          (erratumRateA • (erratumSolVel V₀ s 0 - erratumSolVel V₀ s 1) +
            erratumRateB • (erratumSolVel V₀ s 2 - erratumSolVel V₀ s 1))) 0 by simp [δV]; ring]
      exact h
    · have h := coord_deriv ((hW2_deriv s hs).fun_sub d2)
      rw [show erratumRateA * (δV s 1 - δV s 2) + erratumRateB * (δV s 0 - δV s 2) =
        ((erratumRateA • (W s 1 - W s 2) + erratumRateB • (W s 0 - W s 2)) -
          (erratumRateA • (erratumSolVel V₀ s 1 - erratumSolVel V₀ s 2) +
            erratumRateB • (erratumSolVel V₀ s 0 - erratumSolVel V₀ s 2))) 0 by simp [δV]; ring]
      exact h
  have hm12 : ∀ t ∈ Set.Icc 0 τ, δV t 0 - δV t 1 = 0 := by
    have hconst := eq_const_of_hasDerivAt_zero
      (f := fun u ↦ Real.exp (erratumEig1 * u) * (δV u 0 - δV u 1))
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        ((hδV_cont 0).sub (hδV_cont 1)))
      (fun s hs ↦ by
        obtain ⟨d0, d1, _⟩ := hδV_deriv s hs
        have he : HasDerivAt (fun u ↦ Real.exp (erratumEig1 * u))
            (erratumEig1 * Real.exp (erratumEig1 * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul erratumEig1).exp
        have hmul := he.fun_mul (d0.fun_sub d1)
        rw [show (0 : ℝ) = erratumEig1 * Real.exp (erratumEig1 * s) * (δV s 0 - δV s 1) +
            Real.exp (erratumEig1 * s) *
              (erratumRateA * (δV s 1 - δV s 0) + erratumRateB * (δV s 2 - δV s 0) -
                (erratumRateA * (δV s 0 - δV s 1) + erratumRateB * (δV s 2 - δV s 1))) by
          simp only [erratumEig1]; ring]
        exact hmul)
    intro t ht; have h0 := hconst t ht
    simp only [mul_zero, Real.exp_zero, hδV0_init 0, hδV0_init 1, sub_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
  have hm13 : ∀ t ∈ Set.Icc 0 τ, δV t 0 - δV t 2 = 0 := by
    have hconst := eq_const_of_hasDerivAt_zero
      (f := fun u ↦ Real.exp (erratumEig2 * u) * (δV u 0 - δV u 2))
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        ((hδV_cont 0).sub (hδV_cont 2)))
      (fun s hs ↦ by
        obtain ⟨d0, _, d2⟩ := hδV_deriv s hs
        have he : HasDerivAt (fun u ↦ Real.exp (erratumEig2 * u))
            (erratumEig2 * Real.exp (erratumEig2 * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul erratumEig2).exp
        have hmul := he.fun_mul (d0.fun_sub d2)
        rw [show (0 : ℝ) = erratumEig2 * Real.exp (erratumEig2 * s) * (δV s 0 - δV s 2) +
            Real.exp (erratumEig2 * s) *
              (erratumRateA * (δV s 1 - δV s 0) + erratumRateB * (δV s 2 - δV s 0) -
                (erratumRateA * (δV s 1 - δV s 2) + erratumRateB * (δV s 0 - δV s 2))) by
          simp only [erratumEig2]; ring]
        exact hmul)
    intro t ht; have h0 := hconst t ht
    simp only [mul_zero, Real.exp_zero, hδV0_init 0, hδV0_init 2, sub_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
  have hδV_zero : ∀ i, ∀ t ∈ Set.Icc 0 τ, δV t i = 0 := by
    have h0 : ∀ t ∈ Set.Icc 0 τ, δV t 0 = 0 := by
      have hconst := eq_const_of_hasDerivAt_zero (hδV_cont 0) (fun s hs ↦ by
        obtain ⟨d0, _, _⟩ := hδV_deriv s hs
        have h12 : δV s 1 - δV s 0 = 0 := by linarith [hm12 s ⟨hs.1.le, hs.2.le⟩]
        have h13 : δV s 2 - δV s 0 = 0 := by linarith [hm13 s ⟨hs.1.le, hs.2.le⟩]
        simpa [h12, h13] using d0)
      exact fun t ht ↦ (hconst t ht).trans (hδV0_init 0)
    rw [fin3_forall]
    exact ⟨fun t ht ↦ h0 t ht, fun t ht ↦ by linarith [h0 t ht, hm12 t ht],
      fun t ht ↦ by linarith [h0 t ht, hm13 t ht]⟩
  have hδX_zero : ∀ i, ∀ t ∈ Set.Icc 0 τ, δX t i = 0 := fun i ↦ by
    have hconst := eq_const_of_hasDerivAt_zero (hδX_cont i) (fun s hs ↦ by
      have hd := coord_deriv ((hY_deriv i s hs).fun_sub ((hasDerivAt_erratumSol X₀ V₀ s).1 i))
      have hv0 := hδV_zero i s ⟨hs.1.le, hs.2.le⟩
      simpa [δX, δV] using (hv0 ▸ hd))
    exact fun t ht ↦ (hconst t ht).trans (hδX0_init i)
  intro t ht
  constructor
  · ext i k; rw [Subsingleton.elim k 0]
    have hx := hδX_zero i t ht; simp only [δX, PiLp.sub_apply] at hx; linarith
  · ext i k; rw [Subsingleton.elim k 0]
    have hv := hδV_zero i t ht; simp only [δV, PiLp.sub_apply] at hv; linarith

/-- Every initial state `(X₀, V₀) ∈ erratumInitialBox` lies in $\mathcal{R}$ and its unique
particle trajectory first exits $\mathcal{R}$ at $t_* > 0$ at a two-agent crossing
$X_1(t_*) = X_2(t_*) \ne X_3(t_*)$ belonging to $\mathcal{S} \setminus \mathcal{S}_r$ while
belonging to $\mathcal{S}_r^*$. -/
theorem erratumInitialBox_reaches_isoRank_singular
    {X₀ V₀ : Fin 3 → EuclideanSpace ℝ (Fin 1)} (hmem : (X₀, V₀) ∈ erratumInitialBox) :
    isRegularAgentState X₀ V₀ ∧
      ∃ (X V : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 1)) (t_star : ℝ),
        0 < t_star ∧ X 0 = X₀ ∧ V 0 = V₀ ∧
        (∀ i, Continuous (fun t ↦ X t i) ∧ Continuous (fun t ↦ V t i)) ∧
        (∀ i t, HasDerivAt (fun s ↦ X s i) (V t i) t) ∧
        (∀ i, ∀ t ∈ Set.Ico 0 t_star,
          let μt := (TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ (X t j, V t j) :
            Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
          HasDerivAt (fun s ↦ V s i)
            (topCuckerSmaleField erratumKernel (spatialMarginal μt) μt (X t i) (V t i)) t) ∧
        (∀ Y W : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 1),
          Y 0 = X₀ → W 0 = V₀ →
          (∀ i, ContinuousOn (fun t ↦ Y t i) (Set.Icc 0 t_star)) →
          (∀ i, ContinuousOn (fun t ↦ W t i) (Set.Icc 0 t_star)) →
          (∀ i, ∀ t ∈ Set.Ioo 0 t_star, HasDerivAt (fun s ↦ Y s i) (W t i) t) →
          (∀ i, ∀ t ∈ Set.Ioo 0 t_star,
            let μt := (TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ (Y t j, W t j) :
              Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
            HasDerivAt (fun s ↦ W s i)
              (topCuckerSmaleField erratumKernel (spatialMarginal μt) μt (Y t i) (W t i)) t) →
          ∀ t ∈ Set.Icc 0 t_star, Y t = X t ∧ W t = V t) ∧
        (∀ t ∈ Set.Ico 0 t_star, isRegularAgentState (X t) (V t)) ∧
        X t_star 0 = X t_star 1 ∧
        dist (X t_star 0) (X t_star 2) = dist (X t_star 1) (X t_star 2) ∧
        isIsoRankState (X t_star) (V t_star) ∧
        ¬ isIsoRankRegularState (X t_star) (V t_star) ∧
        isIsoRankRegularStateExt (X t_star) (V t_star) := by
  obtain ⟨hx0, hx1, hx2, hv0, hv1, hv2⟩ := mem_erratumInitialBox_iff.mp hmem
  obtain ⟨ha, hb, heig1, heig2⟩ := erratum_rates_eq
  let d0 : ℝ := (X₀ 1) 0 - (X₀ 0) 0
  let w0 : ℝ := (V₀ 0) 0 - (V₀ 1) 0
  have hd0_bounds : 1 / 5 < d0 ∧ d0 < 2 / 5 := ⟨by linarith [hx0.2, hx1.1],
    by linarith [hx0.1, hx1.2]⟩
  have hw0_bounds : 9 / 5 < w0 ∧ w0 < 11 / 5 := ⟨by linarith [hv0.1, hv1.2],
    by linarith [hv0.2, hv1.1]⟩
  have hθ_lt : erratumEig1 * d0 / w0 < 1 / 2 := by
    rw [div_lt_iff₀ (by linarith), heig1]; linarith [hd0_bounds.2, hw0_bounds.1]
  have h1mθ_pos : 0 < 1 - erratumEig1 * d0 / w0 := by linarith
  have h1mθ_lt : 1 - erratumEig1 * d0 / w0 < 1 := by
    have : 0 < erratumEig1 * d0 / w0 := div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    linarith
  let t_star := erratumExitTime X₀ V₀
  have ht_star_pos : 0 < t_star := by
    dsimp only [t_star, erratumExitTime]
    have hlog_neg : Real.log (1 - erratumEig1 * d0 / w0) < 0 := Real.log_neg h1mθ_pos h1mθ_lt
    have hinv_pos : 0 < erratumEig1⁻¹ := inv_pos.mpr (by linarith)
    nlinarith
  have hexp_star : Real.exp (-erratumEig1 * t_star) = 1 - erratumEig1 * d0 / w0 := by
    dsimp only [t_star, erratumExitTime]
    rw [show -erratumEig1 * (-erratumEig1⁻¹ * Real.log (1 - erratumEig1 * d0 / w0)) =
      Real.log (1 - erratumEig1 * d0 / w0) by field_simp [show erratumEig1 ≠ 0 by linarith]]
    exact Real.exp_log h1mθ_pos
  let X := erratumSolPos X₀ V₀
  let V := erratumSolVel V₀
  have hX0 : X 0 = X₀ := by ext i k; revert i; rw [fin3_forall]; simp [X, erratumSolPos]
  have hV0 : V 0 = V₀ := by ext i k; revert i; rw [fin3_forall]; simp [V, erratumSolVel]
  have hdiff01 (t : ℝ) : (X t 1) 0 - (X t 0) 0 =
      d0 - w0 * (1 - Real.exp (-erratumEig1 * t)) / erratumEig1 := by
    simp only [X, erratumSolPos, d0, w0, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h02_lower {t : ℝ} (ht : 0 ≤ t) : 7 < (X t 2) 0 - (X t 0) 0 := by
    have hdiff02 : (X t 2) 0 - (X t 0) 0 = ((X₀ 2) 0 - (X₀ 0) 0) -
        ((V₀ 0) 0 - (V₀ 2) 0) * (1 - Real.exp (-erratumEig2 * t)) / erratumEig2 := by
      simp only [X, erratumSolPos, Matrix.cons_val_zero, Matrix.cons_val, PiLp.add_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hdiff02]
    have hv02_pos : 0 < (V₀ 0) 0 - (V₀ 2) 0 := by linarith [hv0.1, hv2.2]
    have hv02_lt : (V₀ 0) 0 - (V₀ 2) 0 < 6 / 5 := by linarith [hv0.2, hv2.1]
    have h1me_lt : 1 - Real.exp (-erratumEig2 * t) < 1 := by
      linarith [Real.exp_pos (-erratumEig2 * t)]
    have h1me_nonneg : 0 ≤ 1 - Real.exp (-erratumEig2 * t) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [ht, heig2]))
    have hfrac_lt :
        ((V₀ 0) 0 - (V₀ 2) 0) * (1 - Real.exp (-erratumEig2 * t)) / erratumEig2 < 2 := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith [heig2, hv02_pos, hv02_lt, h1me_lt, h1me_nonneg]
    linarith [hx2.1, hx0.2]
  have hchamber : ∀ t ∈ Set.Ico 0 t_star,
      (X t 0) 0 < (X t 1) 0 ∧ (X t 1) 0 - (X t 0) 0 < (X t 2) 0 - (X t 1) 0 := by
    intro t ht
    have hexp_gt : 1 - erratumEig1 * d0 / w0 < Real.exp (-erratumEig1 * t) := by
      rw [← hexp_star]; exact Real.exp_lt_exp.mpr (by nlinarith [ht.2, heig1])
    have h01_pos : 0 < (X t 1) 0 - (X t 0) 0 := by
      rw [hdiff01, sub_pos, div_lt_iff₀ (by linarith)]
      have h1 : 1 - Real.exp (-erratumEig1 * t) < erratumEig1 * d0 / w0 := by linarith
      have h2 := (lt_div_iff₀ (by linarith : 0 < w0)).mp h1
      linarith
    have h01_upper : (X t 1) 0 - (X t 0) 0 ≤ d0 := by
      rw [hdiff01]
      have h1me : 0 ≤ 1 - Real.exp (-erratumEig1 * t) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [ht.1, heig1]))
      have : 0 ≤ w0 * (1 - Real.exp (-erratumEig1 * t)) / erratumEig1 :=
        div_nonneg (mul_nonneg (by linarith) h1me) (by linarith)
      linarith
    exact ⟨by linarith, by linarith [h02_lower ht.1, hd0_bounds.2]⟩
  have hcol : X t_star 0 = X t_star 1 := by
    have hc0 : (X t_star 1) 0 - (X t_star 0) 0 = 0 := by
      rw [hdiff01, hexp_star]
      field_simp [show erratumEig1 ≠ 0 by linarith, show w0 ≠ 0 by linarith]; ring
    ext k; rw [Subsingleton.elim k 0]; linarith
  have hreg0 : isRegularAgentState X₀ V₀ := by
    obtain ⟨h01, hgap⟩ := hchamber 0 ⟨le_rfl, ht_star_pos⟩
    rw [← hX0, ← hV0]; exact isRegularAgentState_of_left_chamber h01 hgap
  refine ⟨hreg0, X, V, t_star, ht_star_pos, hX0, hV0, ?_, ?_, ?_, ?_, ?_, hcol, by rw [hcol],
    ?_, ?_, ?_⟩
  · have hXd : ∀ i, Differentiable ℝ (fun t ↦ X t i) :=
      fun i t ↦ ((hasDerivAt_erratumSol X₀ V₀ t).1 i).differentiableAt
    have hVd : ∀ i, Differentiable ℝ (fun t ↦ V t i) := by
      rw [fin3_forall]
      exact ⟨fun t ↦ (hasDerivAt_erratumSol X₀ V₀ t).2.1.differentiableAt,
        fun t ↦ (hasDerivAt_erratumSol X₀ V₀ t).2.2.1.differentiableAt,
        fun t ↦ (hasDerivAt_erratumSol X₀ V₀ t).2.2.2.differentiableAt⟩
    exact fun i ↦ ⟨(hXd i).continuous, (hVd i).continuous⟩
  · exact fun i t ↦ (hasDerivAt_erratumSol X₀ V₀ t).1 i
  · intro i t ht μt
    dsimp only [μt]
    obtain ⟨h01, hgap⟩ := hchamber t ht
    obtain ⟨hf0, hf1, hf2⟩ := topCuckerSmaleField_fin3_left erratumKernel (X t) (V t) h01 hgap
    obtain ⟨_, dv0, dv1, dv2⟩ := hasDerivAt_erratumSol X₀ V₀ t
    revert i; rw [fin3_forall]
    exact ⟨by rw [hf0, smul_add, smul_smul, smul_smul]; exact dv0,
      by rw [hf1, smul_add, smul_smul, smul_smul]; exact dv1,
      by rw [hf2, smul_add, smul_smul, smul_smul]; exact dv2⟩
  · intro Y W hY0 hW0 hYc hWc hYd hWd
    let Cset : Set (Fin 3 → EuclideanSpace ℝ (Fin 1)) :=
      {Z | (Z 0) 0 < (Z 1) 0 ∧ (Z 1) 0 - (Z 0) 0 < (Z 2) 0 - (Z 1) 0}
    have hC_open : IsOpen Cset := by
      have hc : ∀ i : Fin 3, Continuous (fun Z : Fin 3 → EuclideanSpace ℝ (Fin 1) ↦ (Z i) 0) :=
        fun i ↦ (PiLp.continuous_apply 2 _ 0).comp (continuous_apply i)
      exact (isOpen_lt (hc 0) (hc 1)).inter (isOpen_lt ((hc 1).sub (hc 0)) ((hc 2).sub (hc 1)))
    have hlin_of_C {s : ℝ} (hs : s ∈ Set.Ioo 0 t_star) (hYs : Y s ∈ Cset) :
        HasDerivAt (fun u ↦ W u 0)
          (erratumRateA • (W s 1 - W s 0) + erratumRateB • (W s 2 - W s 0)) s ∧
        HasDerivAt (fun u ↦ W u 1)
          (erratumRateA • (W s 0 - W s 1) + erratumRateB • (W s 2 - W s 1)) s ∧
        HasDerivAt (fun u ↦ W u 2)
          (erratumRateA • (W s 1 - W s 2) + erratumRateB • (W s 0 - W s 2)) s := by
      obtain ⟨hf0, hf1, hf2⟩ := topCuckerSmaleField_fin3_left erratumKernel (Y s) (W s) hYs.1 hYs.2
      exact ⟨by simpa only [hf0, smul_add, smul_smul, erratumRateA, erratumRateB] using hWd 0 s hs,
        by simpa only [hf1, smul_add, smul_smul, erratumRateA, erratumRateB] using hWd 1 s hs,
        by simpa only [hf2, smul_add, smul_smul, erratumRateA, erratumRateB] using hWd 2 s hs⟩
    have hY_in_C : ∀ s ∈ Set.Ioo 0 t_star, Y s ∈ Cset := by
      intro τ hτ
      by_contra hnot
      let B : Set ℝ := {s ∈ Set.Icc 0 τ | Y s ∉ Cset}
      have hB_closed : IsClosed B := by
        have hY_cont_pi : ContinuousOn Y (Set.Icc 0 τ) :=
          continuousOn_pi.mpr fun i ↦ (hYc i).mono (Set.Icc_subset_Icc_right hτ.2.le)
        have hBeq : B = Set.Icc 0 τ ∩ Y ⁻¹' Csetᶜ := by ext s; simp [B]
        rw [hBeq]
        exact hY_cont_pi.preimage_isClosed_of_isClosed isClosed_Icc hC_open.isClosed_compl
      have hB_ne : B.Nonempty := ⟨τ, ⟨hτ.1.le, le_rfl⟩, hnot⟩
      have hB_bdd : BddBelow B := ⟨0, fun s hs ↦ hs.1.1⟩
      let σ := sInf B
      have hσ_mem : σ ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
      have h0_in_C : Y 0 ∈ Cset := by rw [hY0, ← hX0]; exact hchamber 0 ⟨le_rfl, ht_star_pos⟩
      have hσ_pos : 0 < σ := lt_of_le_of_ne hσ_mem.1.1 fun h0 ↦ hσ_mem.2 (h0 ▸ h0_in_C)
      have h_before : ∀ s ∈ Set.Ioo 0 σ, Y s ∈ Cset := fun s hs ↦ by
        by_contra hsnot
        exact hs.2.not_ge (csInf_le hB_bdd ⟨⟨hs.1.le, hs.2.le.trans hσ_mem.1.2⟩, hsnot⟩)
      have hsub_σ := hσ_mem.1.2.trans hτ.2.le
      have heq_σ := erratum_linear_unique_on_Icc hY0 hW0
        (fun i ↦ (hYc i).mono (Set.Icc_subset_Icc_right hsub_σ))
        (fun i ↦ (hWc i).mono (Set.Icc_subset_Icc_right hsub_σ))
        (fun i s hs ↦ hYd i s ⟨hs.1, hs.2.trans_le hsub_σ⟩)
        (fun s hs ↦ (hlin_of_C ⟨hs.1, hs.2.trans_le hsub_σ⟩ (h_before s hs)).1)
        (fun s hs ↦ (hlin_of_C ⟨hs.1, hs.2.trans_le hsub_σ⟩ (h_before s hs)).2.1)
        (fun s hs ↦ (hlin_of_C ⟨hs.1, hs.2.trans_le hsub_σ⟩ (h_before s hs)).2.2)
        σ ⟨hσ_pos.le, le_rfl⟩
      exact hσ_mem.2 (heq_σ.1 ▸ hchamber σ ⟨hσ_pos.le, hσ_mem.1.2.trans_lt hτ.2⟩)
    exact erratum_linear_unique_on_Icc hY0 hW0 hYc hWc hYd
      (fun s hs ↦ (hlin_of_C hs (hY_in_C s hs)).1)
      (fun s hs ↦ (hlin_of_C hs (hY_in_C s hs)).2.1)
      (fun s hs ↦ (hlin_of_C hs (hY_in_C s hs)).2.2)
  · exact fun t ht ↦ isRegularAgentState_of_left_chamber (hchamber t ht).1 (hchamber t ht).2
  · rw [isIsoRankState_iff]
    exact ⟨0, 1, 2, by decide, by decide, by decide, by rw [hcol]⟩
  · intro hsr
    exact (hsr.2 0 1 2 (by decide) (by decide) (by decide) (by rw [hcol])).1 hcol
  · have h02_gt := h02_lower ht_star_pos.le
    have hd02_pos : 0 < dist (X t_star 0) (X t_star 2) := by
      rw [dist_fin1, abs_of_neg (by linarith)]; linarith
    have hne02 : X t_star 0 ≠ X t_star 2 := dist_pos.mp hd02_pos
    have hne12 : X t_star 1 ≠ X t_star 2 := hcol ▸ hne02
    have hvdiff_pos : 0 < (V t_star 0 - V t_star 1) 0 := by
      have hv_eq : (V t_star 0 - V t_star 1) 0 = Real.exp (-erratumEig1 * t_star) * w0 := by
        simp [V, erratumSolVel, w0]
      rw [hv_eq]; exact mul_pos (Real.exp_pos _) (by linarith)
    have hn_neg : (((dist (X t_star 0) (X t_star 2))⁻¹ • (X t_star 0 - X t_star 2)) 0) < 0 := by
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hd02_pos) (by linarith)
    have hinner01 :
        inner ℝ (V t_star 0 - V t_star 2)
          ((dist (X t_star 0) (X t_star 2))⁻¹ • (X t_star 0 - X t_star 2)) ≠
        inner ℝ (V t_star 1 - V t_star 2)
          ((dist (X t_star 1) (X t_star 2))⁻¹ • (X t_star 1 - X t_star 2)) := by
      rw [← hcol]
      intro h_in
      have hsub : inner ℝ ((V t_star 0 - V t_star 2) - (V t_star 1 - V t_star 2))
          ((dist (X t_star 0) (X t_star 2))⁻¹ • (X t_star 0 - X t_star 2)) = 0 := by
        rw [inner_sub_left, h_in, sub_self]
      rw [show (V t_star 0 - V t_star 2) - (V t_star 1 - V t_star 2) =
        V t_star 0 - V t_star 1 by abel, inner_fin1] at hsub
      nlinarith
    rw [isIsoRankRegularStateExt_iff]
    refine ⟨⟨0, 1, 2, by decide, by decide, by decide, by rw [hcol]⟩, ?_⟩
    simp only [fin3_forall]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩, ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩,
      ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩⟩ <;> intro hij hik hjk hdist <;>
      (try exact absurd rfl hij) <;> (try exact absurd rfl hik) <;> (try exact absurd rfl hjk)
    · exact ⟨hne02, hne12, hinner01⟩
    · rw [← hcol, dist_self, dist_comm] at hdist; exact absurd hdist hd02_pos.ne
    · exact ⟨hne12, hne02, hinner01.symm⟩
    · rw [hcol, dist_self, dist_comm] at hdist; rw [hcol] at hd02_pos
      exact absurd hdist hd02_pos.ne
    · rw [← hcol, dist_self, dist_comm] at hdist; exact absurd hdist hd02_pos.ne'
    · rw [hcol, dist_self, dist_comm] at hdist; rw [hcol] at hd02_pos
      exact absurd hdist hd02_pos.ne'

/-- Existential summary of the one-dimensional ($d = 1$, $N = 3$) iso-rank counterexample: there
exists a nonempty open phase-space box `U` of strictly positive Lebesgue measure inside
$\mathcal{R}$ such that for every `(X₀, V₀) ∈ U`, the unique particle ODE trajectory first exits
$\mathcal{R}$ at $t_* > 0$ into $\mathcal{S} \setminus \mathcal{S}_r$ via $X_1(t_*) = X_2(t_*)$,
while landing inside $\mathcal{S}_r^*$. -/
theorem exists_open_box_pos_volume_hitting_isoRank_singular_dim_one :
    ∃ U : Set ((Fin 3 → EuclideanSpace ℝ (Fin 1)) × (Fin 3 → EuclideanSpace ℝ (Fin 1))),
      IsOpen U ∧ U.Nonempty ∧ 0 < volume U ∧
      (∀ p ∈ U, isRegularAgentState p.1 p.2) ∧
      ∀ p ∈ U, ∃ (X V : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 1)) (t_star : ℝ),
        0 < t_star ∧ X 0 = p.1 ∧ V 0 = p.2 ∧
        (∀ i, Continuous (fun t ↦ X t i) ∧ Continuous (fun t ↦ V t i)) ∧
        (∀ i t, HasDerivAt (fun s ↦ X s i) (V t i) t) ∧
        (∀ i, ∀ t ∈ Set.Ico 0 t_star,
          let μt := (TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ (X t j, V t j) :
            Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
          HasDerivAt (fun s ↦ V s i)
            (topCuckerSmaleField erratumKernel (spatialMarginal μt) μt (X t i) (V t i)) t) ∧
        (∀ Y W : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 1),
          Y 0 = p.1 → W 0 = p.2 →
          (∀ i, ContinuousOn (fun t ↦ Y t i) (Set.Icc 0 t_star)) →
          (∀ i, ContinuousOn (fun t ↦ W t i) (Set.Icc 0 t_star)) →
          (∀ i, ∀ t ∈ Set.Ioo 0 t_star, HasDerivAt (fun s ↦ Y s i) (W t i) t) →
          (∀ i, ∀ t ∈ Set.Ioo 0 t_star,
            let μt := (TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ (Y t j, W t j) :
              Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
            HasDerivAt (fun s ↦ W s i)
              (topCuckerSmaleField erratumKernel (spatialMarginal μt) μt (Y t i) (W t i)) t) →
          ∀ t ∈ Set.Icc 0 t_star, Y t = X t ∧ W t = V t) ∧
        (∀ t ∈ Set.Ico 0 t_star, isRegularAgentState (X t) (V t)) ∧
        X t_star 0 = X t_star 1 ∧
        dist (X t_star 0) (X t_star 2) = dist (X t_star 1) (X t_star 2) ∧
        isIsoRankState (X t_star) (V t_star) ∧
        ¬ isIsoRankRegularState (X t_star) (V t_star) ∧
        isIsoRankRegularStateExt (X t_star) (V t_star) :=
  ⟨erratumInitialBox, isOpen_erratumInitialBox, erratumInitialBox_nonempty,
    volume_erratumInitialBox_pos,
    fun ⟨_, _⟩ hp ↦ (erratumInitialBox_reaches_isoRank_singular hp).1,
    fun ⟨_, _⟩ hp ↦ (erratumInitialBox_reaches_isoRank_singular hp).2⟩

end DimOneErratumCounterexample

end Papers.arxiv_2110_08099
