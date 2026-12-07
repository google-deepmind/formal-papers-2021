module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen G. Hart, Kevin R. Olding, A. M. G.
   Cox, Olga Isupova, J. H. P. Dawes, "Using Echo State Networks to Approximate Value Functions
   for Control", arXiv:2102.06258 (v2), https://arxiv.org/abs/2102.06258. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2102_06258.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.MeasureTheory.Constructions.CylinderApproximation
import TauCeti.MeasureTheory.Measure.ZeroOne

/-!
# Convergence-in-Distribution Counterexamples to Theorem 3.5

This module proves two convergence-in-distribution (`TendstoInDistribution`) counterexamples
showing that the literal Central Limit Theorem statement of Theorem 3.5 (`main.tex:608-618`) fails
whenever either independence/mixing or finite second moment (`MemLp 2`) is omitted:

1. **Bounded stationary ergodic process without independence/mixing**
   (`counterexample_clt_ergodic_bounded_not_tendstoInDistribution`,
   `counterexample_clt_ergodic_bounded_not_gaussian`): an irrational Liouville circle rotation on
   `AddCircle 1` observed through the zero-mean `±1/2` step function yields a compactly supported,
   admissible, stationary, ergodic, square-integrable process whose `1 / √ℓ`-normalized partial
   sums fail to converge in distribution to any probability measure.
2. **Stationary ergodic i.i.d. integrable process with infinite variance**
   (`counterexample_clt_iid_infinite_variance_not_tendstoInDistribution`,
   `counterexample_clt_iid_infinite_variance_not_gaussian`): a two-sided i.i.d. symmetric discrete
   heavy-tailed process on `SeqSpace 1` (stationary, ergodic, integrable with mean `0`, outside
   `L²`) whose `1 / √ℓ`-normalized partial sums escape to infinity with probability `≥ 1/4` along
   `ℓ = 8^m` and therefore fail to converge in distribution to any probability measure.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace Papers.arxiv_2102_06258

public section

/-! ### Shared helpers -/

private def oneVec (c : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ c)
private lemma neg_oneVec (c : ℝ) : -(oneVec c) = oneVec (-c) := by ext i; simp [oneVec]
private lemma norm_oneVec (c : ℝ) : ‖oneVec c‖ = |c| := by
  rw [EuclideanSpace.norm_eq]; simp only [oneVec, PiLp.toLp_apply, Real.norm_eq_abs,
    Fin.sum_univ_one]; exact Real.sqrt_sq (abs_nonneg c)

private def mkUnitBCF (f : C(EuclideanSpace ℝ (Fin 1), ℝ))
    (h0 : ∀ u, 0 ≤ f u) (h1 : ∀ u, f u ≤ 1) :
    BoundedContinuousFunction (EuclideanSpace ℝ (Fin 1)) ℝ :=
  BoundedContinuousFunction.mkOfBound f 1 fun u v ↦ by
    rw [Real.dist_eq, abs_le]; constructor <;> linarith [h0 u, h1 u, h0 v, h1 v]

private lemma integrable_comp_unit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin 1)) ℝ}
    (h0 : ∀ u, 0 ≤ g u) (h1 : ∀ u, g u ≤ 1)
    {f : α → EuclideanSpace ℝ (Fin 1)} (hf : Measurable f) : Integrable (fun a ↦ g (f a)) μ :=
  Integrable.of_bound (g.continuous.measurable.comp hf).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]; exact h1 _)

private lemma eq_zero_of_eq_neg {E : Type*} [AddCommGroup E] [Module ℝ E] {v : E} (h : v = -v) :
    v = 0 :=
  (smul_eq_zero.mp (by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h : (2 : ℝ) • v = 0)
    ).resolve_left (by norm_num)

private lemma aemeasurable_normedPartialSum (μ : Measure (SeqSpace 1)) (ℓ : ℕ) :
    AEMeasurable (fun z : SeqSpace 1 ↦
      (Real.sqrt (ℓ : ℝ))⁻¹ • ∑ k ∈ Finset.range ℓ, (z (k : ℤ) - ∫ y, y 0 ∂μ)) μ :=
  ((Finset.measurable_sum (Finset.range ℓ) fun k _ ↦
    (measurable_pi_apply (k : ℤ)).sub measurable_const).const_smul
      (Real.sqrt (ℓ : ℝ))⁻¹).aemeasurable

/-! ### Part 1: Compactly-Supported Stationary Ergodic Counterexample (Liouville Rotation) -/

private noncomputable def liouvilleAlpha : ℝ := ∑' j : ℕ, ((3 : ℝ) ^ (j + 1).factorial)⁻¹
private def liouvilleQ (n : ℕ) : ℕ := 3 ^ n.factorial
private def liouvilleP (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, 3 ^ (n.factorial - (j + 1).factorial)

private lemma summable_liouvilleTerm :
    Summable (fun j : ℕ ↦ ((3 : ℝ) ^ (j + 1).factorial)⁻¹) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
    (summable_geometric_of_lt_one (by positivity) (by norm_num : (3 : ℝ)⁻¹ < 1))
  rw [inv_pow]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num)
    (le_trans (Nat.le_succ j) (Nat.self_le_factorial (j + 1))))

private lemma factorial_add_ge (n k : ℕ) : (n + 1).factorial + k ≤ (k + n + 1).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    conv_rhs => rw [show k + 1 + n + 1 = (k + n + 1) + 1 by omega, Nat.factorial_succ]
    have := Nat.factorial_pos (n + 1); nlinarith

private lemma liouville_approx_bounds (n : ℕ) :
    0 < (liouvilleQ n : ℝ) * liouvilleAlpha - (liouvilleP n : ℝ) ∧
    (liouvilleQ n : ℝ) * liouvilleAlpha - (liouvilleP n : ℝ) ≤
      (3 / 2 : ℝ) * ((3 : ℝ) ^ (n * n.factorial))⁻¹ := by
  have hmul : (liouvilleQ n : ℝ) * liouvilleAlpha = (liouvilleP n : ℝ) +
      ∑' k : ℕ, (liouvilleQ n : ℝ) * ((3 : ℝ) ^ (k + n + 1).factorial)⁻¹ := by
    rw [liouvilleAlpha, ← summable_liouvilleTerm.sum_add_tsum_nat_add n, mul_add,
      Finset.mul_sum, tsum_mul_left]
    congr 1; dsimp only [liouvilleP, liouvilleQ]; push_cast
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle := Nat.factorial_le (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    rw [← div_eq_mul_inv, div_eq_iff (by positivity : ((3 : ℝ) ^ (j + 1).factorial) ≠ 0),
      ← pow_add, Nat.sub_add_cancel hle]
  rw [show (liouvilleQ n : ℝ) * liouvilleAlpha - (liouvilleP n : ℝ) =
      ∑' k : ℕ, (liouvilleQ n : ℝ) * ((3 : ℝ) ^ (k + n + 1).factorial)⁻¹ by linarith]
  have hsum_tail := ((summable_nat_add_iff n).mpr summable_liouvilleTerm).mul_left
    (liouvilleQ n : ℝ)
  constructor
  · exact lt_of_lt_of_le (by dsimp only [liouvilleQ]; positivity)
      (hsum_tail.le_tsum 0 fun _ _ ↦ by dsimp only [liouvilleQ]; positivity)
  · have hdom : Summable (fun k : ℕ ↦ ((3 : ℝ) ^ (n * n.factorial))⁻¹ * ((3 : ℝ)⁻¹) ^ k) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    have hle_term : ∀ k : ℕ, (liouvilleQ n : ℝ) * ((3 : ℝ) ^ (k + n + 1).factorial)⁻¹ ≤
        ((3 : ℝ) ^ (n * n.factorial))⁻¹ * ((3 : ℝ)⁻¹) ^ k := fun k ↦ by
      dsimp only [liouvilleQ]
      have hexp : n.factorial + (n * n.factorial + k) ≤ (k + n + 1).factorial := by
        have : n.factorial + n * n.factorial = (n + 1).factorial := by rw [Nat.factorial_succ]; ring
        have := factorial_add_ge n k; omega
      have hpow : (3 : ℝ) ^ n.factorial * ((3 : ℝ) ^ (n * n.factorial) * (3 : ℝ) ^ k) ≤
          (3 : ℝ) ^ (k + n + 1).factorial := by
        rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) hexp
      push_cast; rw [inv_pow, ← mul_inv, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      calc (3 : ℝ) ^ n.factorial
          = (3 : ℝ) ^ n.factorial * ((3 : ℝ) ^ (n * n.factorial) * (3 : ℝ) ^ k) *
              ((3 : ℝ) ^ (n * n.factorial) * (3 : ℝ) ^ k)⁻¹ := by
                rw [mul_inv_cancel_right₀ (by positivity)]
        _ ≤ (3 : ℝ) ^ (k + n + 1).factorial *
              ((3 : ℝ) ^ (n * n.factorial) * (3 : ℝ) ^ k)⁻¹ := by gcongr
        _ = _ := mul_comm _ _
    have hgeom : (∑' k : ℕ, ((3 : ℝ) ^ (n * n.factorial))⁻¹ * ((3 : ℝ)⁻¹) ^ k) =
        (3 / 2 : ℝ) * ((3 : ℝ) ^ (n * n.factorial))⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]; ring
    linarith [hsum_tail.tsum_le_tsum hle_term hdom]

private lemma addOrderOf_liouvilleAlpha_eq_zero :
    addOrderOf (liouvilleAlpha : AddCircle (1 : ℝ)) = 0 := by
  by_contra hne; set m : ℕ := addOrderOf (liouvilleAlpha : AddCircle (1 : ℝ))
  have hm_coe : ((0 : ℝ) : AddCircle (1 : ℝ)) = ((m : ℝ) * liouvilleAlpha : AddCircle (1 : ℝ)) := by
    have h0 := addOrderOf_nsmul_eq_zero (liouvilleAlpha : AddCircle (1 : ℝ))
    rw [← nsmul_eq_mul, QuotientAddGroup.mk_nsmul]; exact h0.symm
  obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp hm_coe
  simp only [zsmul_eq_mul, mul_one, neg_zero, zero_add] at hk
  set n : ℕ := m + 2; obtain ⟨hpos, hle⟩ := liouville_approx_bounds n
  have hint : (m : ℝ) * ((liouvilleQ n : ℝ) * liouvilleAlpha - (liouvilleP n : ℝ)) =
      (((liouvilleQ n : ℤ) * k - (m : ℤ) * (liouvilleP n : ℤ) : ℤ) : ℝ) := by
    push_cast; rw [mul_sub, ← mul_assoc, mul_comm (m : ℝ), mul_assoc, ← hk]
  have hge1 : (1 : ℝ) ≤ (m : ℝ) * ((liouvilleQ n : ℝ) * liouvilleAlpha - (liouvilleP n : ℝ)) := by
    have hpos_m := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) hpos
    rw [hint] at hpos_m ⊢; exact_mod_cast (Int.add_one_le_iff.mpr (Int.cast_pos.mp hpos_m))
  have h3n : ∀ t : ℕ, 2 * t < 3 ^ t := fun t ↦ by
    induction t with
    | zero => norm_num
    | succ t ih => rw [pow_succ]; cases t with | zero => norm_num | succ _ => omega
  have hpow_ge : (2 * (m : ℝ)) < (3 : ℝ) ^ (n * n.factorial) := by
    exact_mod_cast lt_trans (by omega : 2 * m < 2 * n) (lt_of_lt_of_le (h3n n)
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right n (Nat.factorial_pos n))))
  have h1 := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg m)
  have h3 : (m : ℝ) * ((3 / 2 : ℝ) * ((3 : ℝ) ^ (n * n.factorial))⁻¹) < 1 := by
    rw [← mul_assoc, ← div_eq_mul_inv, div_lt_one (by positivity)]; linarith
  linarith

private lemma coprime_liouvilleP_liouvilleQ {n : ℕ} (hn : 2 ≤ n) :
    Nat.Coprime (liouvilleP n) (liouvilleQ n) := by
  dsimp only [liouvilleQ]
  rw [Nat.coprime_pow_right_iff (Nat.factorial_pos n), Nat.coprime_comm,
    Nat.Prime.coprime_iff_not_dvd Nat.prime_three, Nat.dvd_iff_mod_eq_zero]; dsimp only [liouvilleP]
  have hrange : Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.range_add_one]
  rw [hrange, Finset.sum_insert Finset.notMem_range_self,
    show n.factorial - (n - 1 + 1).factorial = 0 by rw [show n - 1 + 1 = n by omega, Nat.sub_self],
    pow_zero, Nat.add_mod]
  have hdvd : 3 ∣ ∑ j ∈ Finset.range (n - 1), 3 ^ (n.factorial - (j + 1).factorial) := by
    refine Finset.dvd_sum fun j hj ↦ dvd_pow_self 3 ?_
    have hjlt := Finset.mem_range.mp hj
    have hle1 : (j + 1).factorial ≤ (n - 1).factorial := Nat.factorial_le (by omega)
    have hlt2 : (n - 1).factorial < n.factorial := by
      conv_rhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
      have := Nat.factorial_pos (n - 1); nlinarith
    omega
  rw [Nat.dvd_iff_mod_eq_zero.mp hdvd]; norm_num

private noncomputable def circleHalfObs (x : AddCircle (1 : ℝ)) : ℝ :=
  if ((AddCircle.equivIco (1 : ℝ) 0 x : ℝ) < (1 / 2 : ℝ)) then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

private lemma abs_circleHalfObs (x : AddCircle (1 : ℝ)) : |circleHalfObs x| = 1 / 2 := by
  dsimp only [circleHalfObs]; split_ifs <;> norm_num

private lemma circleHalfObs_coe_eq_even_floor (y : ℝ) :
    circleHalfObs (y : AddCircle (1 : ℝ)) = if Even ⌊2 * y⌋ then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
  dsimp only [circleHalfObs]
  rw [show (AddCircle.equivIco (1 : ℝ) 0 (y : AddCircle (1 : ℝ)) : ℝ) = Int.fract y by
    simp [AddCircle.coe_equivIco_mk_apply]]
  have := Int.fract_nonneg y; have := Int.fract_lt_one y; have := (Int.floor_add_fract y).symm
  by_cases hlt : Int.fract y < 1 / 2
  · have hfl : ⌊2 * y⌋ = 2 * ⌊y⌋ := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), hfl,
      ite_eq_left_iff.mpr (fun h ↦ absurd (even_two_mul ⌊y⌋) h)]
  · have hfl : ⌊2 * y⌋ = 2 * ⌊y⌋ + 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hne : ¬ Even (2 * ⌊y⌋ + 1) := Int.not_even_iff_odd.mpr ⟨⌊y⌋, by ring⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), hfl,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]

private lemma circleHalfObs_add_half (x : AddCircle (1 : ℝ)) :
    circleHalfObs (x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) = -circleHalfObs x := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← QuotientAddGroup.mk_add, circleHalfObs_coe_eq_even_floor, circleHalfObs_coe_eq_even_floor,
    show ⌊2 * (y + 1 / 2)⌋ = ⌊2 * y⌋ + 1 by
      rw [show 2 * (y + 1 / 2) = 2 * y + ((1 : ℤ) : ℝ) by norm_num; ring, Int.floor_add_intCast]]
  by_cases he : Even ⌊2 * y⌋
  · obtain ⟨k, hk⟩ := he
    have ho : ¬ Even (⌊2 * y⌋ + 1) := Int.not_even_iff_odd.mpr ⟨k, by omega⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ho), ite_eq_left_iff.mpr (fun h ↦ absurd ⟨k, hk⟩ h)]
  · obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp he
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨k + 1, by omega⟩ h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h he), neg_neg]

private lemma measurable_circleHalfObs : Measurable circleHalfObs := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  exact measurable_const.ite (measurableSet_lt (measurable_subtype_coe.comp
    (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0).measurable) measurable_const) measurable_const

private noncomputable def circleOrbitMap (x : AddCircle (1 : ℝ)) : SeqSpace 1 :=
  fun k ↦ oneVec (circleHalfObs (x + k • (liouvilleAlpha : AddCircle (1 : ℝ))))

private lemma measurable_circleOrbitMap : Measurable circleOrbitMap :=
  Measurable.of_eval fun _ ↦ (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun _ ↦ measurable_circleHalfObs.comp (measurable_id.add measurable_const))

private noncomputable def liouvilleSeqMeasure : Measure (SeqSpace 1) :=
  (volume : Measure (AddCircle (1 : ℝ))).map circleOrbitMap

private lemma isProbabilityMeasure_volume_unitCircle :
    IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have h := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  simp only [ENNReal.ofReal_one, one_smul] at h; rw [h]; infer_instance

private lemma isProbabilityMeasure_liouvilleSeqMeasure :
    IsProbabilityMeasure liouvilleSeqMeasure := by
  have := isProbabilityMeasure_volume_unitCircle
  exact (Measure.isProbabilityMeasure_map_iff measurable_circleOrbitMap.aemeasurable).mpr
    inferInstance

private lemma integral_eval_zero_liouvilleSeqMeasure :
    ∫ z : SeqSpace 1, z 0 ∂liouvilleSeqMeasure = 0 := by
  rw [liouvilleSeqMeasure, integral_map measurable_circleOrbitMap.aemeasurable
    (measurable_pi_apply (0 : ℤ)).aestronglyMeasurable]
  have hshift := (integral_add_right_eq_self (μ := (volume : Measure (AddCircle (1 : ℝ))))
    (fun x : AddCircle (1 : ℝ) ↦ circleOrbitMap x 0) ((1 / 2 : ℝ) : AddCircle (1 : ℝ))).symm
  rw [show (fun x : AddCircle (1 : ℝ) ↦
        circleOrbitMap (x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) 0) = fun x ↦ -(circleOrbitMap x 0)
      by ext x i; simp only [circleOrbitMap, oneVec, zero_smul, add_zero, PiLp.neg_apply,
        PiLp.toLp_apply, circleHalfObs_add_half], integral_neg] at hshift
  exact eq_zero_of_eq_neg hshift

private lemma addCircle_mk_eq_of_sub_int {a b : ℝ} {z : ℤ} (h : a - b = (z : ℝ)) :
    (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ)) :=
  QuotientAddGroup.eq.mpr ⟨-z, by simp only [zsmul_eq_mul, mul_one, Int.cast_neg]; linarith⟩

private lemma periodic_sum_abs_eq_half {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    |∑ k ∈ Finset.range (liouvilleQ n),
        circleHalfObs ((t + (k : ℝ) * (liouvilleP n : ℝ) / (liouvilleQ n : ℝ) : ℝ) :
          AddCircle (1 : ℝ))| = 1 / 2 := by
  set q := liouvilleQ n; set p := liouvilleP n
  have hq_pos : 0 < q := by dsimp only [q, liouvilleQ]; positivity
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have : NeZero q := ⟨hq_pos.ne'⟩
  let s : ℤ := ⌊(q : ℝ) * t⌋; let t' : ℝ := Int.fract ((q : ℝ) * t) / (q : ℝ)
  have ht_eq : t = t' + (s : ℝ) / (q : ℝ) := by
    dsimp only [t', s]; rw [← add_div, add_comm, Int.floor_add_fract, mul_div_cancel_left₀ _ hq_ne]
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime p (coprime_liouvilleP_liouvilleQ hn)
  let e : ZMod q ≃ ZMod q :=
    { toFun := fun x ↦ x * (u : ZMod q) + (s : ZMod q)
      invFun := fun y ↦ (y - (s : ZMod q)) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)
      left_inv := fun x ↦ by simp [mul_assoc]
      right_inv := fun y ↦ by simp [mul_assoc] }
  have hstep :
      ∑ k ∈ Finset.range q,
          circleHalfObs ((t + (k : ℝ) * (p : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
        ∑ j ∈ Finset.range q,
          circleHalfObs ((t' + (j : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
    refine Finset.sum_bij (fun k _ ↦ (e (k : ZMod q)).val)
      (fun _ _ ↦ Finset.mem_range.mpr (ZMod.val_lt _))
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have hz : e (k₁ : ZMod q) = e (k₂ : ZMod q) := by
          rw [← ZMod.natCast_zmod_val (e (k₁ : ZMod q)),
            ← ZMod.natCast_zmod_val (e (k₂ : ZMod q)), heq]
        rw [← ZMod.val_natCast_of_lt (Finset.mem_range.mp hk₁),
          ← ZMod.val_natCast_of_lt (Finset.mem_range.mp hk₂), e.injective hz])
      (fun j hj ↦ ⟨(e.symm (j : ZMod q)).val, Finset.mem_range.mpr (ZMod.val_lt _), by
        rw [ZMod.natCast_zmod_val, e.apply_symm_apply,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)]⟩)
      (fun k _ ↦ by
        congr 1
        have hmod : (((k : ℤ) * (p : ℤ) + s : ℤ) : ZMod q) =
            (((e (k : ZMod q)).val : ℤ) : ZMod q) := by
          rw [Int.cast_natCast, ZMod.natCast_zmod_val]; simp [e, u]
        rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
        obtain ⟨c, hc⟩ := hmod; refine addCircle_mk_eq_of_sub_int (z := c) ?_
        have hcR : ((k : ℝ) * (p : ℝ) + (s : ℝ)) - ((e (k : ZMod q)).val : ℝ) =
            (q : ℝ) * (c : ℝ) := by exact_mod_cast hc
        rw [ht_eq]; field_simp [hq_ne]; linarith)
  rw [hstep]
  obtain ⟨r, hr⟩ : Odd q := Odd.pow (by decide : Odd 3)
  have ht'_nn : 0 ≤ t' := div_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg q)
  have ht'_lt : t' < 1 / (q : ℝ) :=
    div_lt_div_of_pos_right (Int.fract_lt_one _) (Nat.cast_pos.mpr hq_pos)
  have hqR : (q : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hr
  conv_lhs => arg 1; arg 1; rw [show q = (r + 1) + r by omega]
  rw [Finset.sum_range_add, Finset.sum_range_succ]
  have hlow : ∀ j ∈ Finset.range r,
      circleHalfObs ((t' + (j : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 1 / 2 := fun j hj ↦ by
    have hj1 : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have h1 : 2 * (t' + (j : ℝ) / (q : ℝ)) < 1 := by
      have : ((j : ℝ) + 1) / (q : ℝ) < 1 / 2 :=
        (div_lt_div_iff₀ (Nat.cast_pos.mpr hq_pos) zero_lt_two).mpr (by linarith)
      rw [add_div] at this; linarith
    rw [circleHalfObs_coe_eq_even_floor,
      show ⌊2 * (t' + (j : ℝ) / (q : ℝ))⌋ = 0 by
        rw [Int.floor_eq_iff]; norm_num; constructor <;> [positivity; linarith]]; simp
  have hhigh : ∀ j ∈ Finset.range r,
      circleHalfObs ((t' + ((r + 1 + j : ℕ) : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
        -(1 / 2) := fun j hj ↦ by
    have hjlt := Finset.mem_range.mp hj
    have hge : (1 / 2 : ℝ) ≤ t' + ((r + 1 + j : ℕ) : ℝ) / (q : ℝ) := by
      have : (1 / 2 : ℝ) ≤ ((r + 1 + j : ℕ) : ℝ) / (q : ℝ) :=
        (div_le_div_iff₀ zero_lt_two (Nat.cast_pos.mpr hq_pos)).mpr (by push_cast; linarith)
      linarith
    have hlt : t' + ((r + 1 + j : ℕ) : ℝ) / (q : ℝ) < 1 := by
      have hj1R : (((r + 1 + j : ℕ) : ℝ) + 1) / (q : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr hq_pos)).mpr (by
          have : ((r + 1 + j + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : _ ≤ q)
          push_cast at this ⊢; linarith)
      rw [add_div] at hj1R; linarith
    rw [circleHalfObs_coe_eq_even_floor,
      show ⌊2 * (t' + ((r + 1 + j : ℕ) : ℝ) / (q : ℝ))⌋ = 1 by
        rw [Int.floor_eq_iff]; push_cast at hge hlt ⊢; constructor <;> linarith]; simp
  rw [Finset.sum_congr rfl hlow, Finset.sum_congr rfl hhigh]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  convert abs_circleHalfObs ((t' + (r : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) using 2; ring

private lemma volume_goodSet_fract_mul (M : ℕ) (hM : 0 < M) {η : ℝ} (hη0 : 0 ≤ η) :
    MeasurableSet {t ∈ Set.Ico (0 : ℝ) 1 | Int.fract ((M : ℝ) * t) < 1 - η} ∧
    (volume : Measure ℝ) {t ∈ Set.Ico (0 : ℝ) 1 | Int.fract ((M : ℝ) * t) < 1 - η} =
      ENNReal.ofReal (1 - η) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hset : {t ∈ Set.Ico (0 : ℝ) 1 | Int.fract ((M : ℝ) * t) < 1 - η} =
      ⋃ j ∈ Finset.range M, Set.Ico ((j : ℝ) / (M : ℝ)) (((j : ℝ) + (1 - η)) / (M : ℝ)) := by
    ext t; simp only [Set.mem_Ico, Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨⟨ht0, ht1⟩, hfr⟩
      have hmt0 : 0 ≤ (M : ℝ) * t := mul_nonneg hMpos.le ht0
      refine ⟨⌊(M : ℝ) * t⌋₊, (Nat.floor_lt hmt0).mpr (by nlinarith),
        (div_le_iff₀ hMpos).mpr ((Nat.floor_le hmt0).trans_eq (mul_comm _ _)),
        (lt_div_iff₀ hMpos).mpr ?_⟩
      have hfl := Int.floor_add_fract ((M : ℝ) * t)
      rw [← Int.natCast_floor_eq_floor hmt0] at hfl; push_cast at hfl; linarith
    · rintro ⟨j, hjlt, hlo, hhi⟩
      have hj_le := (div_le_iff₀ hMpos).mp hlo; have hj_lt := (lt_div_iff₀ hMpos).mp hhi
      have hfl : ⌊(M : ℝ) * t⌋ = (j : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      have hj1 : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hjlt)
      refine ⟨⟨le_trans (div_nonneg (Nat.cast_nonneg j) hMpos.le) hlo, by nlinarith⟩,
        by rw [Int.fract, hfl]; push_cast; linarith⟩
  rw [hset]
  refine ⟨Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ico, ?_⟩
  rw [measure_biUnion_finset _ (fun _ _ ↦ measurableSet_Ico)]
  · simp only [Real.volume_Ico]
    rw [show (∑ x ∈ Finset.range M,
          ENNReal.ofReal (((x : ℝ) + (1 - η)) / (M : ℝ) - (x : ℝ) / (M : ℝ))) =
        ∑ _x ∈ Finset.range M, ENNReal.ofReal ((1 - η) / (M : ℝ)) from
          Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg M), mul_div_cancel₀ _ hMpos.ne']
  · intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Set.disjoint_left]; intro t ht1 ht2
    have h1 := (div_lt_div_iff_of_pos_right hMpos).mp (lt_of_le_of_lt ht1.1 ht2.2)
    have h2 := (div_lt_div_iff_of_pos_right hMpos).mp (lt_of_le_of_lt ht2.1 ht1.2)
    have : j₁ < j₂ + 1 := by exact_mod_cast (by linarith : (j₁ : ℝ) < (j₂ : ℝ) + 1)
    have : j₂ < j₁ + 1 := by exact_mod_cast (by linarith : (j₂ : ℝ) < (j₁ : ℝ) + 1)
    omega

private lemma circleHalfObs_eq_periodic_on_goodSet {n : ℕ} {t : ℝ}
    (hfr : Int.fract (2 * (liouvilleQ n : ℝ) * t) <
      1 - 2 * (liouvilleQ n : ℝ) ^ 2 *
        ((liouvilleQ n : ℝ) * liouvilleAlpha - (liouvilleP n : ℝ)))
    {k : ℕ} (hk : k < (liouvilleQ n) ^ 2) :
    circleHalfObs ((t + (k : ℝ) * liouvilleAlpha : ℝ) : AddCircle (1 : ℝ)) =
      circleHalfObs ((t + (k : ℝ) * (liouvilleP n : ℝ) / (liouvilleQ n : ℝ) : ℝ) :
        AddCircle (1 : ℝ)) := by
  set q := liouvilleQ n; set p := liouvilleP n; set ε := (q : ℝ) * liouvilleAlpha - (p : ℝ)
  have hq_ne : (q : ℝ) ≠ 0 := by dsimp only [q, liouvilleQ]; positivity
  have hε_pos : 0 < ε := (liouville_approx_bounds n).1
  rw [circleHalfObs_coe_eq_even_floor, circleHalfObs_coe_eq_even_floor]
  let m : ℤ := ⌊2 * (q : ℝ) * t⌋; let u : ℝ := Int.fract (2 * (q : ℝ) * t)
  have hu_nn := Int.fract_nonneg (2 * (q : ℝ) * t)
  have h2qt := (Int.floor_add_fract (2 * (q : ℝ) * t)).symm
  have hk_le : (k : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast hk.le
  have hflA : ⌊2 * (q : ℝ) * (t + (k : ℝ) * liouvilleAlpha)⌋ = m + 2 * (k : ℤ) * (p : ℤ) := by
    rw [show 2 * (q : ℝ) * (t + (k : ℝ) * liouvilleAlpha) =
        ((m + 2 * (k : ℤ) * (p : ℤ) : ℤ) : ℝ) + (u + 2 * (k : ℝ) * ε) by
          push_cast; dsimp only [ε]; linarith, Int.floor_eq_iff]
    constructor <;> nlinarith
  have hflB : ⌊2 * (q : ℝ) * (t + (k : ℝ) * (p : ℝ) / (q : ℝ))⌋ = m + 2 * (k : ℤ) * (p : ℤ) := by
    have hdiv : 2 * (q : ℝ) * ((k : ℝ) * (p : ℝ) / (q : ℝ)) = 2 * (k : ℝ) * (p : ℝ) := by
      field_simp [hq_ne]
    rw [show 2 * (q : ℝ) * (t + (k : ℝ) * (p : ℝ) / (q : ℝ)) =
        ((m + 2 * (k : ℤ) * (p : ℤ) : ℤ) : ℝ) + u by push_cast; linarith, Int.floor_eq_iff]
    have := Int.fract_lt_one (2 * (q : ℝ) * t); constructor <;> linarith
  rw [show 2 * (t + (k : ℝ) * liouvilleAlpha) =
        (2 * (q : ℝ) * (t + (k : ℝ) * liouvilleAlpha)) / (q : ℝ) by field_simp [hq_ne],
      show 2 * (t + (k : ℝ) * (p : ℝ) / (q : ℝ)) =
        (2 * (q : ℝ) * (t + (k : ℝ) * (p : ℝ) / (q : ℝ))) / (q : ℝ) by field_simp [hq_ne],
      Int.floor_div_natCast, Int.floor_div_natCast, hflA, hflB]

private lemma liouville_goodSet_props {n : ℕ} (hn : 3 ≤ n) :
    let q := liouvilleQ n
    let η := 2 * (q : ℝ) ^ 2 * ((q : ℝ) * liouvilleAlpha - (liouvilleP n : ℝ))
    let G : Set ℝ := {t ∈ Set.Ico (0 : ℝ) 1 | Int.fract (2 * (q : ℝ) * t) < 1 - η}
    0 < q ∧ 0 ≤ η ∧ η ≤ 3 / (q : ℝ) ∧ η ≤ 1 / 2 ∧
    MeasurableSet G ∧ volume G = ENNReal.ofReal (1 - η) ∧
    volume (Set.Ico (0 : ℝ) 1 \ G) = ENNReal.ofReal η := by
  intro q η G
  have hfac : 6 ≤ n.factorial := by simpa [Nat.factorial] using Nat.factorial_le hn
  have hq729 : 729 ≤ q := by
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) hfac; dsimp only [q, liouvilleQ]; omega
  have hq_pos : 0 < q := by omega
  have hη_nn : 0 ≤ η := mul_nonneg (by positivity) (liouville_approx_bounds n).1.le
  have hη_le_3q : η ≤ 3 / (q : ℝ) := by
    have hpow : (q : ℝ) ^ 3 ≤ (3 : ℝ) ^ (n * n.factorial) := by
      dsimp only [q, liouvilleQ]; push_cast; rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    calc η ≤ 2 * (q : ℝ) ^ 2 * ((3 / 2 : ℝ) * ((3 : ℝ) ^ (n * n.factorial))⁻¹) :=
            mul_le_mul_of_nonneg_left (liouville_approx_bounds n).2 (by positivity)
      _ ≤ 2 * (q : ℝ) ^ 2 * ((3 / 2 : ℝ) * ((q : ℝ) ^ 3)⁻¹) := by gcongr
      _ = 3 / (q : ℝ) := by field_simp [Nat.cast_ne_zero.mpr hq_pos.ne']
  have hη_half : η ≤ 1 / 2 := by
    have hqR : (729 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq729
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) (by norm_num) hqR; linarith
  obtain ⟨hG_meas, hG_vol⟩ := volume_goodSet_fract_mul (2 * q) (by omega) hη_nn
  have hG_eq : {t ∈ Set.Ico (0 : ℝ) 1 | Int.fract (((2 * q : ℕ) : ℝ) * t) < 1 - η} = G := by
    ext t; simp [G, mul_assoc]
  rw [hG_eq] at hG_meas hG_vol
  have hB_vol : volume (Set.Ico (0 : ℝ) 1 \ G) = ENNReal.ofReal η := by
    rw [measure_sdiff (Set.sep_subset _ _) hG_meas.nullMeasurableSet
        (by rw [hG_vol]; exact ENNReal.ofReal_ne_top),
      Real.volume_Ico, sub_zero, hG_vol, ← ENNReal.ofReal_sub _ (by linarith)]; ring_nf
  exact ⟨hq_pos, hη_nn, hη_le_3q, hη_half, hG_meas, hG_vol, hB_vol⟩

private noncomputable def liouvilleNormSum (ℓ : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (Real.sqrt (ℓ : ℝ))⁻¹ • oneVec (∑ k ∈ Finset.range ℓ,
    circleHalfObs ((t + (k : ℝ) * liouvilleAlpha : ℝ) : AddCircle (1 : ℝ)))

private lemma integral_liouville_partialSum_eq (ℓ : ℕ)
    (g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin 1)) ℝ) :
    ∫ z : SeqSpace 1,
        g ((Real.sqrt (ℓ : ℝ))⁻¹ • ∑ k ∈ Finset.range ℓ,
          (z (k : ℤ) - ∫ y, y 0 ∂liouvilleSeqMeasure))
        ∂liouvilleSeqMeasure =
      ∫ t in Set.Ico (0 : ℝ) 1, g (liouvilleNormSum ℓ t) ∂volume := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  simp_rw [integral_eval_zero_liouvilleSeqMeasure, sub_zero]
  have hmeas_z : Measurable (fun z : SeqSpace 1 ↦
      g ((Real.sqrt (ℓ : ℝ))⁻¹ • ∑ k ∈ Finset.range ℓ, z (k : ℤ))) :=
    g.continuous.measurable.comp ((Finset.measurable_sum (Finset.range ℓ) fun k _ ↦
      measurable_pi_apply (k : ℤ)).const_smul (Real.sqrt (ℓ : ℝ))⁻¹)
  rw [liouvilleSeqMeasure, integral_map measurable_circleOrbitMap.aemeasurable
    hmeas_z.aestronglyMeasurable]
  have hmp : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
      (volume.restrict (Set.Ico (0 : ℝ) 1)) volume := by
    have h0 := AddCircle.measurePreserving_mk (T := (1 : ℝ)) 0
    rwa [zero_add, Measure.restrict_congr_set Ico_ae_eq_Ioc.symm] at h0
  have hmeas_c : Measurable (fun x : AddCircle (1 : ℝ) ↦
      g ((Real.sqrt (ℓ : ℝ))⁻¹ • ∑ k ∈ Finset.range ℓ, circleOrbitMap x (k : ℤ))) :=
    hmeas_z.comp measurable_circleOrbitMap
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas_c.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  refine congr_arg g (congr_arg ((Real.sqrt (ℓ : ℝ))⁻¹ • ·) ?_)
  ext i; simp only [circleOrbitMap, oneVec, WithLp.ofLp_sum, Finset.sum_apply, PiLp.toLp_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add, zsmul_eq_mul,
    Int.cast_natCast]

private lemma measurable_liouvilleNormSum (ℓ : ℕ) : Measurable (liouvilleNormSum ℓ) :=
  ((PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun _ : Fin 1 ↦
    Finset.measurable_sum (Finset.range ℓ) fun _ _ ↦
      measurable_circleHalfObs.comp ((AddCircle.continuous_mk' (1 : ℝ)).measurable.comp
        (measurable_id.add measurable_const)))).const_smul (Real.sqrt (ℓ : ℝ))⁻¹

/-- Counterexample showing that omitting independence/mixing in Theorem 3.5 (`main.tex:608-618`)
makes even convergence in distribution (`TendstoInDistribution`) to any probability measure fail:
there exists a compactly supported, admissible, stationary, ergodic, square-integrable process on
`SeqSpace 1` whose `1 / √ℓ`-normalized centered partial sums do not converge in distribution to
any probability measure on `ℝ¹`. -/
theorem counterexample_clt_ergodic_bounded_not_tendstoInDistribution :
    ∃ (μ : Measure (SeqSpace 1)) (_ : IsProbabilityMeasure μ),
      (∃ D : Set (EuclideanSpace ℝ (Fin 1)), IsCompact D ∧ SupportedInSet μ D) ∧
      IsAdmissibleProcess μ ∧ IsErgodicProcess μ ∧ MemLp (fun z : SeqSpace 1 ↦ z 0) 2 μ ∧
      ∀ (ν : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure ν],
        ¬ TendstoInDistribution
            (fun (ℓ : ℕ) (z : SeqSpace 1) ↦
              (Real.sqrt (ℓ : ℝ))⁻¹ • ∑ k ∈ Finset.range ℓ, (z (k : ℤ) - ∫ y, y 0 ∂μ))
            atTop id (fun _ ↦ μ) ν := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have := isProbabilityMeasure_volume_unitCircle
  have hprob : IsProbabilityMeasure liouvilleSeqMeasure := isProbabilityMeasure_liouvilleSeqMeasure
  have hsupp : SupportedInSet liouvilleSeqMeasure
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)) := by
    rw [supportedInSet_iff]; intro k
    have hmeas : MeasurableSet
        ((fun z : SeqSpace 1 ↦ z k) ⁻¹' Metric.closedBall 0 (1 / 2)) :=
      Metric.isClosed_closedBall.measurableSet.preimage (measurable_pi_apply k)
    rw [liouvilleSeqMeasure, ae_map_iff measurable_circleOrbitMap.aemeasurable hmeas]
    exact Filter.Eventually.of_forall fun x ↦ by
      simp only [Metric.mem_closedBall, dist_zero_right, circleOrbitMap,
        norm_oneVec, abs_circleHalfObs, le_rfl]
  have hadm := isAdmissibleProcess_of_supportedIn_isCompact (isCompact_closedBall _ _) hsupp
  have herg : IsErgodicProcess liouvilleSeqMeasure := by
    rw [isErgodicProcess_iff]
    have hrot := AddCircle.ergodic_add_right.mpr addOrderOf_liouvilleAlpha_eq_zero
    have hsemi : Function.Semiconj circleOrbitMap
        (· + (liouvilleAlpha : AddCircle (1 : ℝ))) (timeShift 1) := fun x ↦ by
      ext k i; simp only [circleOrbitMap, timeShift_apply, oneVec, PiLp.toLp_apply]; congr 1
      rw [add_assoc, show (liouvilleAlpha : AddCircle (1 : ℝ)) +
          k • (liouvilleAlpha : AddCircle (1 : ℝ)) =
          (k + 1) • (liouvilleAlpha : AddCircle (1 : ℝ)) by rw [add_zsmul, one_zsmul, add_comm]]
    exact (⟨measurable_circleOrbitMap, rfl⟩ :
      MeasurePreserving circleOrbitMap volume liouvilleSeqMeasure).ergodic_of_ergodic_semiconj
      hrot (timeShift 1).continuous.measurable hsemi
  have hLp : MemLp (fun z : SeqSpace 1 ↦ z 0) 2 liouvilleSeqMeasure :=
    MemLp.of_bound (measurable_pi_apply (0 : ℤ)).aestronglyMeasurable (1 / 2)
      ((supportedInSet_iff.mp hsupp 0).mono fun _ hz ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz)
  refine ⟨liouvilleSeqMeasure, hprob,
    ⟨Metric.closedBall 0 (1 / 2), isCompact_closedBall _ _, hsupp⟩, hadm, herg, hLp, ?_⟩
  intro ν hν hTend
  let g := mkUnitBCF ⟨fun u ↦ min ‖u‖ 1, continuous_norm.min continuous_const⟩
    (fun u ↦ le_min (norm_nonneg u) zero_le_one) (fun u ↦ min_le_right ‖u‖ 1)
  have hg_apply : ∀ u, g u = min ‖u‖ 1 := fun _ ↦ rfl
  have hg0 : ∀ u, 0 ≤ g u := fun u ↦ le_min (norm_nonneg u) zero_le_one
  have hg1 : ∀ u, g u ≤ 1 := fun u ↦ min_le_right ‖u‖ 1
  have hlim := ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (aemeasurable_normedPartialSum liouvilleSeqMeasure) aemeasurable_id).mp hTend) g
  have hq_tend : Tendsto liouvilleQ atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_trans (Nat.self_le_factorial n)
      (Nat.le_of_lt (Nat.lt_pow_self (by norm_num)))) tendsto_id
  have hq2_tend : Tendsto (fun n ↦ (liouvilleQ n) ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_self_pow (by norm_num) (liouvilleQ n)) hq_tend
  have hsub1_zero : ∫ u, g u ∂ν = 0 := by
    have hbound : ∀ᶠ n : ℕ in atTop,
        0 ≤ (∫ t in Set.Ico (0 : ℝ) 1, g (liouvilleNormSum (liouvilleQ n) t) ∂volume) ∧
        (∫ t in Set.Ico (0 : ℝ) 1, g (liouvilleNormSum (liouvilleQ n) t) ∂volume) ≤
          (2 * Real.sqrt (liouvilleQ n : ℝ))⁻¹ + 3 / (liouvilleQ n : ℝ) := by
      filter_upwards [eventually_ge_atTop 3] with n hn
      obtain ⟨_, hη_nn, hη_le_3q, _, hG_meas, _, hB_vol⟩ := liouville_goodSet_props hn
      set q := liouvilleQ n
      set η := 2 * (q : ℝ) ^ 2 * ((q : ℝ) * liouvilleAlpha - (liouvilleP n : ℝ))
      let G : Set ℝ := {t ∈ Set.Ico (0 : ℝ) 1 | Int.fract (2 * (q : ℝ) * t) < 1 - η}
      refine ⟨setIntegral_nonneg measurableSet_Ico fun _ _ ↦ hg0 _, ?_⟩
      have hle_pt : ∀ t ∈ Set.Ico (0 : ℝ) 1, g (liouvilleNormSum q t) ≤
          (2 * Real.sqrt (q : ℝ))⁻¹ + (Set.Ico (0 : ℝ) 1 \ G).indicator (fun _ ↦ (1 : ℝ)) t := by
        intro t ht; by_cases htG : t ∈ G
        · rw [Set.indicator_of_notMem (s := Set.Ico (0 : ℝ) 1 \ G) (fun h ↦ h.2 htG),
            add_zero, hg_apply]
          have hsum_eq : ∑ k ∈ Finset.range q,
                circleHalfObs ((t + (k : ℝ) * liouvilleAlpha : ℝ) : AddCircle (1 : ℝ)) =
              ∑ k ∈ Finset.range q,
                circleHalfObs ((t + (k : ℝ) * (liouvilleP n : ℝ) / (q : ℝ) : ℝ) :
                  AddCircle (1 : ℝ)) :=
            Finset.sum_congr rfl fun k hk ↦ circleHalfObs_eq_periodic_on_goodSet htG.2
              (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.le_self_pow (by norm_num) q))
          refine (min_le_left _ _).trans_eq ?_
          rw [liouvilleNormSum, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), norm_oneVec, hsum_eq,
            periodic_sum_abs_eq_half (n := n) (by omega) t]; ring
        · rw [Set.indicator_of_mem (s := Set.Ico (0 : ℝ) 1 \ G) ⟨ht, htG⟩]
          have : 0 ≤ (2 * Real.sqrt (q : ℝ))⁻¹ := by positivity
          linarith [hg1 (liouvilleNormSum q t)]
      have hRHS_int : IntegrableOn (fun t ↦ (2 * Real.sqrt (q : ℝ))⁻¹ +
          (Set.Ico (0 : ℝ) 1 \ G).indicator (fun _ ↦ (1 : ℝ)) t) (Set.Ico 0 1) volume :=
        (integrableOn_const (by simp)).add
          ((integrableOn_const (by simp)).indicator (measurableSet_Ico.diff hG_meas))
      have hint_le := setIntegral_mono_on
        (integrable_comp_unit hg0 hg1 (measurable_liouvilleNormSum q)) hRHS_int
        measurableSet_Ico hle_pt
      rw [integral_add (integrableOn_const (by simp))
        ((integrableOn_const (by simp)).indicator (measurableSet_Ico.diff hG_meas)),
        integral_indicator (measurableSet_Ico.diff hG_meas),
        Measure.restrict_restrict (measurableSet_Ico.diff hG_meas),
        Set.inter_eq_left.mpr Set.sdiff_subset] at hint_le
      simp only [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ico,
        sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul, hB_vol,
        ENNReal.toReal_ofReal hη_nn] at hint_le; linarith
    have hupper_tend :
        Tendsto (fun n : ℕ ↦ (2 * Real.sqrt (liouvilleQ n : ℝ))⁻¹ + 3 / (liouvilleQ n : ℝ))
          atTop (𝓝 0) := by
      have hqR_tend : Tendsto (fun n ↦ (liouvilleQ n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hq_tend
      have h1 := tendsto_inv_atTop_zero.comp
        (Tendsto.const_mul_atTop zero_lt_two (Real.tendsto_sqrt_atTop.comp hqR_tend))
      have h2 : Tendsto (fun n : ℕ ↦ 3 / (liouvilleQ n : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := (3 : ℝ))).mul (tendsto_inv_atTop_zero.comp hqR_tend)
      simpa using h1.add h2
    exact tendsto_nhds_unique
      ((hlim.comp hq_tend).congr fun n ↦ integral_liouville_partialSum_eq (liouvilleQ n) g)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend
        (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2))
  have hsub2_ge : (1 / 4 : ℝ) ≤ ∫ u, g u ∂ν := by
    refine ge_of_tendsto ((hlim.comp hq2_tend).congr fun n ↦
      integral_liouville_partialSum_eq ((liouvilleQ n) ^ 2) g) ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    obtain ⟨hq_pos, _, _, hη_half, hG_meas, hG_vol, _⟩ := liouville_goodSet_props hn
    set q := liouvilleQ n
    set η := 2 * (q : ℝ) ^ 2 * ((q : ℝ) * liouvilleAlpha - (liouvilleP n : ℝ))
    let G : Set ℝ := {t ∈ Set.Ico (0 : ℝ) 1 | Int.fract (2 * (q : ℝ) * t) < 1 - η}
    have hF_on_G : ∀ t ∈ G, g (liouvilleNormSum (q ^ 2) t) = 1 / 2 := fun t htG ↦ by
      let φ : ℕ → ℝ := fun k ↦
        circleHalfObs ((t + (k : ℝ) * (liouvilleP n : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))
      have hprod : ∀ m : ℕ, ∑ k ∈ Finset.range (m * q), φ k =
          ∑ b ∈ Finset.range m, ∑ r ∈ Finset.range q, φ (b * q + r) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
      have hblock : ∀ b r : ℕ, φ (b * q + r) = φ r := fun b r ↦ by
        dsimp only [φ]; congr 1
        refine addCircle_mk_eq_of_sub_int (z := (b * liouvilleP n : ℕ)) ?_
        have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
        push_cast; field_simp [hqne]; ring
      have hsum_eq : ∑ k ∈ Finset.range (q ^ 2),
            circleHalfObs ((t + (k : ℝ) * liouvilleAlpha : ℝ) : AddCircle (1 : ℝ)) =
          (q : ℝ) * ∑ r ∈ Finset.range q, φ r := by
        rw [Finset.sum_congr rfl fun k hk ↦
          circleHalfObs_eq_periodic_on_goodSet htG.2 (Finset.mem_range.mp hk), sq]
        change ∑ k ∈ Finset.range (q * q), φ k = _
        rw [hprod q, Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun r _ ↦ hblock b r,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hg_apply, liouvilleNormSum, hsum_eq, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), norm_oneVec, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg q), periodic_sum_abs_eq_half (n := n) (by omega) t,
        show Real.sqrt ((q ^ 2 : ℕ) : ℝ) = (q : ℝ) by
          push_cast; exact Real.sqrt_sq (Nat.cast_nonneg q),
        ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq_pos.ne'), one_mul]; norm_num
    have hlow_int : ∫ _t in G, (1 / 2 : ℝ) ∂volume ≤
        ∫ t in Set.Ico (0 : ℝ) 1, g (liouvilleNormSum (q ^ 2) t) ∂volume :=
      (setIntegral_congr_fun hG_meas fun t ht ↦ (hF_on_G t ht).symm).le.trans
        (setIntegral_mono_set (integrable_comp_unit hg0 hg1 (measurable_liouvilleNormSum (q ^ 2)))
          (Filter.Eventually.of_forall fun _ ↦ hg0 _) (Filter.Eventually.of_forall fun _ ht ↦ ht.1))
    rw [setIntegral_const, smul_eq_mul, measureReal_def, hG_vol,
      ENNReal.toReal_ofReal (by linarith)] at hlow_int; linarith
  linarith

/-- Specialization of `counterexample_clt_ergodic_bounded_not_tendstoInDistribution` to centered
multivariate Gaussian limits `ProbabilityTheory.multivariateGaussian 0 S`. -/
theorem counterexample_clt_ergodic_bounded_not_gaussian :
    ∃ (μ : Measure (SeqSpace 1)) (_ : IsProbabilityMeasure μ),
      (∃ D : Set (EuclideanSpace ℝ (Fin 1)), IsCompact D ∧ SupportedInSet μ D) ∧
      IsAdmissibleProcess μ ∧ IsErgodicProcess μ ∧ MemLp (fun z : SeqSpace 1 ↦ z 0) 2 μ ∧
      ∀ (S : Matrix (Fin 1) (Fin 1) ℝ), S.PosSemidef →
        ¬ TendstoInDistribution
            (fun (ℓ : ℕ) (z : SeqSpace 1) ↦
              (Real.sqrt (ℓ : ℝ))⁻¹ • ∑ k ∈ Finset.range ℓ, (z (k : ℤ) - ∫ y, y 0 ∂μ))
            atTop id (fun _ ↦ μ) (ProbabilityTheory.multivariateGaussian 0 S) := by
  obtain ⟨μ, hμ, hcomp, hadm, herg, hLp, hnot⟩ :=
    counterexample_clt_ergodic_bounded_not_tendstoInDistribution
  exact ⟨μ, hμ, hcomp, hadm, herg, hLp, fun S _ ↦ hnot (ProbabilityTheory.multivariateGaussian 0 S)⟩

/-! ### Part 2: Stationary Ergodic i.i.d. Integrable Infinite-Variance Counterexample -/

private noncomputable def heavyTailAtom (m : ℕ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  ENNReal.ofReal ((7 / 16 : ℝ) * ((8 : ℝ)⁻¹) ^ m) •
    (Measure.dirac (oneVec ((4 : ℝ) ^ m)) + Measure.dirac (oneVec (-((4 : ℝ) ^ m))))

private noncomputable def heavyTailOneMeasure : Measure (EuclideanSpace ℝ (Fin 1)) :=
  Measure.sum heavyTailAtom

private lemma lintegral_heavyTailAtom_even (m : ℕ) {f : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞}
    (heven : f (oneVec (-((4 : ℝ) ^ m))) = f (oneVec ((4 : ℝ) ^ m))) :
    ∫⁻ x, f x ∂heavyTailAtom m =
      ENNReal.ofReal ((7 / 8 : ℝ) * ((8 : ℝ)⁻¹) ^ m) * f (oneVec ((4 : ℝ) ^ m)) := by
  dsimp only [heavyTailAtom]
  rw [lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac, smul_eq_mul,
    heven, ← two_mul, ← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring

private lemma isProbabilityMeasure_heavyTailOneMeasure :
    IsProbabilityMeasure heavyTailOneMeasure := by
  constructor; rw [heavyTailOneMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ m : ℕ, heavyTailAtom m Set.univ =
      ENNReal.ofReal ((7 / 8 : ℝ) * ((8 : ℝ)⁻¹) ^ m) := fun m ↦ by
    simpa [lintegral_one] using lintegral_heavyTailAtom_even m (f := fun _ ↦ (1 : ℝ≥0∞)) rfl
  simp_rw [hterm]
  have hsum : Summable (fun m : ℕ ↦ (7 / 8 : ℝ) * ((8 : ℝ)⁻¹) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum, tsum_mul_left,
    tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num

private lemma map_neg_heavyTailOneMeasure :
    heavyTailOneMeasure.map (fun x : EuclideanSpace ℝ (Fin 1) ↦ -x) = heavyTailOneMeasure := by
  rw [heavyTailOneMeasure, Measure.map_sum measurable_neg.aemeasurable]
  congr 1; ext m : 1; dsimp only [heavyTailAtom]
  rw [Measure.map_smul, Measure.map_add _ _ measurable_neg, Measure.map_dirac' measurable_neg,
    Measure.map_dirac' measurable_neg, neg_oneVec, neg_oneVec, neg_neg, add_comm]
  exact measurable_neg.aemeasurable

private lemma integrable_id_heavyTailOneMeasure :
    Integrable (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) heavyTailOneMeasure := by
  refine ⟨aestronglyMeasurable_id, ?_⟩
  rw [HasFiniteIntegral, heavyTailOneMeasure, lintegral_sum_measure]
  have hterm : ∀ m : ℕ, ∫⁻ x, ‖x‖ₑ ∂heavyTailAtom m =
      ENNReal.ofReal ((7 / 8 : ℝ) * ((2 : ℝ)⁻¹) ^ m) := fun m ↦ by
    rw [lintegral_heavyTailAtom_even m (by simp [← ofReal_norm, norm_oneVec]),
      ← ofReal_norm, norm_oneVec, abs_of_nonneg (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [mul_assoc, ← mul_pow]; norm_num
  simp_rw [id_eq, hterm]
  have hsum : Summable (fun m : ℕ ↦ (7 / 8 : ℝ) * ((2 : ℝ)⁻¹) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]; exact ENNReal.ofReal_lt_top

private lemma integral_id_heavyTailOneMeasure :
    ∫ x : EuclideanSpace ℝ (Fin 1), x ∂heavyTailOneMeasure = 0 := by
  refine eq_zero_of_eq_neg ?_
  rw [← integral_neg]; conv_lhs => rw [← map_neg_heavyTailOneMeasure]
  exact integral_map measurable_neg.aemeasurable aestronglyMeasurable_id

private lemma not_memLp_two_id_heavyTailOneMeasure :
    ¬ MemLp (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 2 heavyTailOneMeasure := by
  intro hLp
  have hfin : ∫⁻ x : EuclideanSpace ℝ (Fin 1), ‖x‖ₑ ^ (2 : ℝ) ∂heavyTailOneMeasure < ⊤ := by
    have hlt := hLp.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      aestronglyMeasurable_id] at hlt
    simp only [ENNReal.toReal_ofNat, one_div, id_eq] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)).mp hlt
  have hge : ∀ N : ℕ, ENNReal.ofReal ((7 / 8 : ℝ) * (N : ℝ)) ≤
      ∫⁻ x : EuclideanSpace ℝ (Fin 1), ‖x‖ₑ ^ (2 : ℝ) ∂heavyTailOneMeasure := fun N ↦ by
    rw [heavyTailOneMeasure, lintegral_sum_measure]
    have hterm : ∀ m : ℕ, ENNReal.ofReal (7 / 8 : ℝ) ≤
        ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂heavyTailAtom m := fun m ↦ by
      rw [lintegral_heavyTailAtom_even m (by simp [← ofReal_norm, norm_oneVec]),
        ← ofReal_norm, norm_oneVec, abs_of_nonneg (by positivity), ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow : ((8 : ℝ)⁻¹) ^ m * ((4 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ m := by
        rw [← pow_mul, mul_comm m 2, pow_mul, ← mul_pow]; norm_num
      have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      rw [mul_assoc, hpow]; linarith
    calc ENNReal.ofReal ((7 / 8 : ℝ) * (N : ℝ))
        = ∑ _m ∈ Finset.range N, ENNReal.ofReal (7 / 8 : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N), mul_comm]
      _ ≤ ∑ m ∈ Finset.range N, ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂heavyTailAtom m :=
            Finset.sum_le_sum fun m _ ↦ hterm m
      _ ≤ ∑' m : ℕ, ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂heavyTailAtom m := sum_le_tsum _
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂heavyTailOneMeasure).toReal * (8 / 7))
  have hle := ENNReal.toReal_mono hfin.ne (hge N)
  rw [ENNReal.toReal_ofReal (by positivity)] at hle; linarith

private lemma tail_heavyTailOneMeasure_ge (m : ℕ) :
    ENNReal.ofReal ((7 / 8 : ℝ) * ((8 : ℝ)⁻¹) ^ m) ≤
      heavyTailOneMeasure {x : EuclideanSpace ℝ (Fin 1) | (4 : ℝ) ^ m ≤ ‖x‖} := by
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | (4 : ℝ) ^ m ≤ ‖x‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  rw [heavyTailOneMeasure, Measure.sum_apply _ hmeas]; refine le_trans ?_ (le_tsum _ m)
  dsimp only [heavyTailAtom]
  rw [smul_apply, add_apply, Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hmeas,
    smul_eq_mul]
  have h1 : oneVec ((4 : ℝ) ^ m) ∈ {x : EuclideanSpace ℝ (Fin 1) | (4 : ℝ) ^ m ≤ ‖x‖} := by
    simp [norm_oneVec, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ m)]
  have h2 : oneVec (-((4 : ℝ) ^ m)) ∈ {x : EuclideanSpace ℝ (Fin 1) | (4 : ℝ) ^ m ≤ ‖x‖} := by
    simp [norm_oneVec, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ m)]
  simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply, one_add_one_eq_two]
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (by congr 1; ring)

private noncomputable def heavyTailSeqMeasure : Measure (SeqSpace 1) :=
  Measure.infinitePi (fun _ : ℤ ↦ heavyTailOneMeasure)

private lemma isProbabilityMeasure_heavyTailSeqMeasure :
    IsProbabilityMeasure heavyTailSeqMeasure := by
  have := isProbabilityMeasure_heavyTailOneMeasure; rw [heavyTailSeqMeasure]; infer_instance

private lemma isErgodicProcess_infinitePi (ρ : Measure (EuclideanSpace ℝ (Fin 1)))
    [IsProbabilityMeasure ρ] : IsErgodicProcess (Measure.infinitePi (fun _ : ℤ ↦ ρ)) := by
  set μ : Measure (SeqSpace 1) := Measure.infinitePi (fun _ : ℤ ↦ ρ)
  have hmp : MeasurePreserving (timeShift 1) μ μ := by
    refine ⟨(timeShift 1).continuous.measurable, ?_⟩
    rw [show (⇑(timeShift 1) : SeqSpace 1 → SeqSpace 1) = fun z k ↦ z (k + 1) by ext z k i; simp]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ ↦ ρ) (add_left_injective (1 : ℤ))
  rw [isErgodicProcess_iff]; refine Ergodic.of_preimage_eq hmp fun s hs hinv ↦ ?_
  have hiter_inv : ∀ m : ℕ, ((⇑(timeShift 1))^[m]) ⁻¹' s = s := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hinv]
  have hindep : iIndepFun (fun i (z : SeqSpace 1) ↦ z i) μ :=
    iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id
  have h01 : μ s = 0 ∨ μ s = 1 :=
    TauCeti.MeasureTheory.measure_eq_zero_or_one_of_forall_exists_symmDiff_lt_inter_eq_mul
      fun ε hε ↦ by
    obtain ⟨I, S, hS_meas, hlt⟩ := TauCeti.MeasureTheory.exists_cylinder_measure_symmDiff_lt
      (ρ := μ) hs.nullMeasurableSet (ENNReal.ofReal_pos.mpr hε)
    let m : ℕ := 2 * I.sup Int.natAbs + 1; let t : Set (SeqSpace 1) := cylinder I S
    let t' : Set (SeqSpace 1) := ((⇑(timeShift 1))^[m]) ⁻¹' t
    have ht_lt : μ.real (symmDiff t s) < ε := by
      rw [measureReal_def]
      exact ((ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr
        hlt).trans_eq (ENNReal.toReal_ofReal hε.le)
    have ht'_eq : μ.real (symmDiff t' s) = μ.real (symmDiff t s) := by
      have hpre : symmDiff t' s = ((⇑(timeShift 1))^[m]) ⁻¹' symmDiff t s := by
        ext z; simp only [t', Set.mem_symmDiff, Set.mem_preimage]
        have hz : z ∈ s ↔ ((⇑(timeShift 1))^[m]) z ∈ s := by rw [← Set.mem_preimage, hiter_inv m]
        tauto
      rw [hpre, measureReal_def,
        (hmp.iterate m).measure_preimage ((hS_meas.cylinder I).symmDiff hs).nullMeasurableSet,
        ← measureReal_def]
    let mS (A : Set ℤ) : MeasurableSpace (SeqSpace 1) :=
      ⨆ i ∈ A, MeasurableSpace.comap (fun z : SeqSpace 1 ↦ z i) inferInstance
    have hdisj : Disjoint (I : Set ℤ) ((fun k : ℤ ↦ k + (m : ℤ)) '' (I : Set ℤ)) := by
      rw [Set.disjoint_left]; rintro x hxI ⟨y, hyI, hxy⟩
      have := Finset.le_sup (f := Int.natAbs) hxI; have := Finset.le_sup (f := Int.natAbs) hyI
      dsimp only [m] at hxy; omega
    have hind_m := indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le)
      hindep.iIndep hdisj
    have ht_m1 : MeasurableSet[mS (I : Set ℤ)] t :=
      hS_meas.preimage ((@measurable_pi_iff _ _ _ (mS (I : Set ℤ)) _ _).mpr fun i ↦
        (Measurable.of_comap_le le_rfl).mono (le_iSup₂_of_le (i : ℤ) i.2 le_rfl) le_rfl)
    have ht'_m2 : MeasurableSet[mS ((fun k : ℤ ↦ k + (m : ℤ)) '' (I : Set ℤ))] t' := by
      rw [show t' = (fun z : SeqSpace 1 ↦ fun i : I ↦ z ((i : ℤ) + (m : ℤ))) ⁻¹' S by
        ext z; simp only [t', t, Set.mem_preimage, mem_cylinder]
        rw [show I.restrict (((⇑(timeShift 1))^[m]) z) = fun i : I ↦ z ((i : ℤ) + (m : ℤ)) by
          ext i j; simp [Finset.restrict]]]
      exact hS_meas.preimage ((@measurable_pi_iff _ _ _
        (mS ((fun k : ℤ ↦ k + (m : ℤ)) '' (I : Set ℤ))) _ _).mpr fun i ↦
          (Measurable.of_comap_le le_rfl).mono
            (le_iSup₂_of_le ((i : ℤ) + (m : ℤ)) ⟨(i : ℤ), i.2, rfl⟩ le_rfl) le_rfl)
    have hinter := (Indep_iff _ _ _).mp hind_m _ _ ht_m1 ht'_m2
    refine ⟨t, t', ht_lt, ht'_eq.trans_lt ht_lt, ?_⟩
    rw [measureReal_def, hinter, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  rcases h01 with h0 | h1
  · exact eventuallyEmptyOrUniv_iff.mpr (Or.inr (ae_iff.mpr (by simpa using h0)))
  · exact eventuallyEmptyOrUniv_iff.mpr (Or.inl ((mem_ae_iff_prob_eq_one hs).mpr h1))

private lemma measurePreserving_flipCoord (k : ℤ) :
    MeasurePreserving (fun (z : SeqSpace 1) (j : ℤ) ↦ if j = k then -(z j) else z j)
      heavyTailSeqMeasure heavyTailSeqMeasure := by
  have := isProbabilityMeasure_heavyTailOneMeasure
  let f : ℤ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun j x ↦ if j = k then -x else x
  have hf_meas : ∀ j : ℤ, Measurable (f j) := fun j ↦ by
    dsimp only [f]; split_ifs; exacts [measurable_neg, measurable_id]
  refine ⟨Measurable.of_eval fun j ↦ (hf_meas j).comp (measurable_pi_apply j), ?_⟩
  change heavyTailSeqMeasure.map (fun z j ↦ f j (z j)) = heavyTailSeqMeasure
  rw [heavyTailSeqMeasure, Measure.infinitePi_map_pi (fun _ : ℤ ↦ heavyTailOneMeasure) hf_meas]
  congr 1; ext j : 1; dsimp only [f]; split_ifs
  exacts [map_neg_heavyTailOneMeasure, Measure.map_id]

private lemma heavyTail_partialSum_tail_lower (m : ℕ) :
    (1 / 4 : ℝ) ≤ heavyTailSeqMeasure.real
      {z : SeqSpace 1 | (4 : ℝ) ^ m ≤ ‖∑ k ∈ Finset.range (8 ^ m), z (k : ℤ)‖} := by
  have := isProbabilityMeasure_heavyTailOneMeasure; have := isProbabilityMeasure_heavyTailSeqMeasure
  set ℓ : ℕ := 8 ^ m
  set E : Set (SeqSpace 1) := {z : SeqSpace 1 | (4 : ℝ) ^ m ≤ ‖∑ k ∈ Finset.range ℓ, z (k : ℤ)‖}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const
    (continuous_norm.measurable.comp
      (Finset.measurable_sum (Finset.range ℓ) fun k _ ↦ measurable_pi_apply (k : ℤ)))
  let F : ℕ → Set (SeqSpace 1) := fun k ↦
    {z : SeqSpace 1 | (∀ j < k, ‖z (j : ℤ)‖ < (4 : ℝ) ^ m) ∧ (4 : ℝ) ^ m ≤ ‖z (k : ℤ)‖}
  have hF_meas : ∀ k : ℕ, MeasurableSet (F k) := fun k ↦ by
    have h1 : MeasurableSet {z : SeqSpace 1 | ∀ j < k, ‖z (j : ℤ)‖ < (4 : ℝ) ^ m} := by
      rw [show {z : SeqSpace 1 | ∀ j < k, ‖z (j : ℤ)‖ < (4 : ℝ) ^ m} =
          ⋂ j ∈ Finset.range k, {z : SeqSpace 1 | ‖z (j : ℤ)‖ < (4 : ℝ) ^ m} by ext z; simp]
      exact Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_lt
        (continuous_norm.comp (continuous_apply (j : ℤ))).measurable measurable_const
    exact h1.inter (measurableSet_le measurable_const
      (continuous_norm.comp (continuous_apply (k : ℤ))).measurable)
  have hF_disj : Set.PairwiseDisjoint (Finset.range ℓ : Set ℕ) F := by
    intro k₁ _ k₂ _ hne; change Disjoint (F k₁) (F k₂); rw [Set.disjoint_left]; intro z hz1 hz2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact not_lt_of_ge hz1.2 (hz2.1 k₁ hlt)
    · exact not_lt_of_ge hz2.2 (hz1.1 k₂ hlt)
  have hsymm : ∀ k ∈ Finset.range ℓ,
      heavyTailSeqMeasure.real (F k) ≤ 2 * heavyTailSeqMeasure.real (F k ∩ E) := fun k hk ↦ by
    let σ : SeqSpace 1 → SeqSpace 1 := fun z j ↦ if j = (k : ℤ) then -(z j) else z j
    have hsub : F k ⊆ (F k ∩ E) ∪ σ ⁻¹' (F k ∩ E) := fun z hz ↦ by
      have hσ_mem : σ z ∈ F k := ⟨fun j hj ↦ by
        dsimp only [σ]; have hne : (j : ℤ) ≠ (k : ℤ) := by omega
        simpa [hne] using hz.1 j hj, by dsimp only [σ]; simpa using hz.2⟩
      have hdiff : (∑ j ∈ Finset.range ℓ, z (j : ℤ)) - (∑ j ∈ Finset.range ℓ, σ z (j : ℤ)) =
          (2 : ℝ) • z (k : ℤ) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
        · dsimp only [σ]; simp [sub_neg_eq_add, two_smul]
        · intro j _ hjk; dsimp only [σ]; have hne : (j : ℤ) ≠ (k : ℤ) := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), sub_self]
        · exact fun hnot ↦ absurd hk hnot
      have htri : 2 * (4 : ℝ) ^ m ≤
          ‖∑ j ∈ Finset.range ℓ, z (j : ℤ)‖ + ‖∑ j ∈ Finset.range ℓ, σ z (j : ℤ)‖ := by
        have h1 : 2 * (4 : ℝ) ^ m ≤ ‖(2 : ℝ) • z (k : ℤ)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          exact mul_le_mul_of_nonneg_left hz.2 (by norm_num)
        rw [← hdiff] at h1; exact h1.trans (norm_sub_le _ _)
      by_cases hzE : z ∈ E
      · exact Or.inl ⟨hz, hzE⟩
      · right; refine ⟨hσ_mem, ?_⟩
        dsimp only [E] at hzE ⊢; simp only [Set.mem_ofPred_eq, not_le] at hzE ⊢; linarith
    have hle1 := (measureReal_mono (μ := heavyTailSeqMeasure) hsub).trans (measureReal_union_le _ _)
    have hpre :
        heavyTailSeqMeasure.real (σ ⁻¹' (F k ∩ E)) = heavyTailSeqMeasure.real (F k ∩ E) := by
      rw [measureReal_def, (measurePreserving_flipCoord (k : ℤ)).measure_preimage
        ((hF_meas k).inter hE_meas).nullMeasurableSet, ← measureReal_def]
    linarith
  have hunion_le :
      heavyTailSeqMeasure.real (⋃ k ∈ Finset.range ℓ, F k) ≤ 2 * heavyTailSeqMeasure.real E := by
    have h1 := measureReal_biUnion_finset (μ := heavyTailSeqMeasure) hF_disj fun k _ ↦ hF_meas k
    have h2 : ∑ k ∈ Finset.range ℓ, heavyTailSeqMeasure.real (F k) ≤
        2 * ∑ k ∈ Finset.range ℓ, heavyTailSeqMeasure.real (F k ∩ E) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hsymm
    have hdisjE : Set.PairwiseDisjoint (Finset.range ℓ : Set ℕ) (fun k ↦ F k ∩ E) :=
      fun _ hk₁ _ hk₂ hne ↦ (hF_disj hk₁ hk₂ hne).mono Set.inter_subset_left Set.inter_subset_left
    have h3 := (measureReal_biUnion_finset (μ := heavyTailSeqMeasure) hdisjE
      fun k _ ↦ (hF_meas k).inter hE_meas).symm
    have h4 : heavyTailSeqMeasure.real (⋃ k ∈ Finset.range ℓ, (F k ∩ E)) ≤
        heavyTailSeqMeasure.real E :=
      measureReal_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right)
    linarith
  let A : Set (EuclideanSpace ℝ (Fin 1)) := {x | (4 : ℝ) ^ m ≤ ‖x‖}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const continuous_norm.measurable
  have hunion_eq : (⋃ k ∈ Finset.range ℓ, F k)ᶜ =
      Set.pi ((Finset.range ℓ).image (fun k : ℕ ↦ (k : ℤ)) : Set ℤ) (fun _ ↦ Aᶜ) := by
    ext z; simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_pi,
      Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, A, Set.mem_ofPred_eq, not_le]
    constructor
    · intro hnot k hk; by_contra hge; push Not at hge; classical
      have hex : ∃ k' : ℕ, k' < ℓ ∧ (4 : ℝ) ^ m ≤ ‖z (k' : ℤ)‖ := ⟨k, hk, hge⟩
      let k0 := Nat.find hex; have hk0 := Nat.find_spec hex
      exact hnot ⟨k0, hk0.1, fun j hj ↦ by
        by_contra hle; push Not at hle; exact Nat.find_min hex hj ⟨lt_trans hj hk0.1, hle⟩, hk0.2⟩
    · rintro hall ⟨k, hk, _, hge⟩; exact not_lt_of_ge hge (hall k hk)
  have hunion_real : heavyTailSeqMeasure.real (⋃ k ∈ Finset.range ℓ, F k) =
      1 - (1 - heavyTailOneMeasure.real A) ^ ℓ := by
    have hU_meas := Finset.measurableSet_biUnion (Finset.range ℓ) fun k _ ↦ hF_meas k
    have hcompl_real : heavyTailSeqMeasure.real (⋃ k ∈ Finset.range ℓ, F k)ᶜ =
        (1 - heavyTailOneMeasure.real A) ^ ℓ := by
      rw [measureReal_def, hunion_eq, heavyTailSeqMeasure,
        Measure.infinitePi_pi (fun _ : ℤ ↦ heavyTailOneMeasure) (fun _ _ ↦ hA_meas.compl),
        Finset.prod_const, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range,
        ENNReal.toReal_pow, ← measureReal_def, probReal_compl_eq_one_sub hA_meas]
    linarith [probReal_compl_eq_one_sub (μ := heavyTailSeqMeasure) hU_meas]
  have hA_real_ge : (7 / 8 : ℝ) * ((8 : ℝ)⁻¹) ^ m ≤ heavyTailOneMeasure.real A := by
    have hle := ENNReal.toReal_mono (measure_ne_top heavyTailOneMeasure A)
      (tail_heavyTailOneMeasure_ge m)
    rwa [ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at hle
  have hpow_le : (1 - heavyTailOneMeasure.real A) ^ ℓ ≤ Real.exp (-(7 / 8 : ℝ)) := by
    have hbase_nn : 0 ≤ 1 - heavyTailOneMeasure.real A := by
      have : heavyTailOneMeasure.real A ≤ 1 := by simp
      linarith
    have hbase_le : 1 - heavyTailOneMeasure.real A ≤
        Real.exp (-((7 / 8 : ℝ) * ((8 : ℝ)⁻¹) ^ m)) := by
      linarith [Real.add_one_le_exp (-((7 / 8 : ℝ) * ((8 : ℝ)⁻¹) ^ m))]
    calc (1 - heavyTailOneMeasure.real A) ^ ℓ
        ≤ (Real.exp (-((7 / 8 : ℝ) * ((8 : ℝ)⁻¹) ^ m))) ^ ℓ := pow_le_pow_left₀ hbase_nn hbase_le ℓ
      _ = Real.exp ((ℓ : ℝ) * (-((7 / 8 : ℝ) * ((8 : ℝ)⁻¹) ^ m))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-(7 / 8 : ℝ)) := by
            congr 1; dsimp only [ℓ]; push_cast; rw [inv_pow]
            field_simp [(by positivity : ((8 : ℝ) ^ m) ≠ 0)]
  have hexp_le_half : Real.exp (-(7 / 8 : ℝ)) ≤ 1 / 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (7 / 8 : ℝ)) (by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by norm_num at hsum; linarith)
  linarith

/-- Counterexample showing that omitting finite second moment (`MemLp 2`) in Theorem 3.5
(`main.tex:608-618`) makes convergence in distribution (`TendstoInDistribution`) fail even for a
stationary, ergodic, i.i.d., integrable (zero-mean) process on `SeqSpace 1`. -/
theorem counterexample_clt_iid_infinite_variance_not_tendstoInDistribution :
    ∃ (μ : Measure (SeqSpace 1)) (_ : IsProbabilityMeasure μ),
      IsErgodicProcess μ ∧ iIndepFun (fun (k : ℤ) (z : SeqSpace 1) ↦ z k) μ ∧
      Integrable (fun z : SeqSpace 1 ↦ z 0) μ ∧ ¬ MemLp (fun z : SeqSpace 1 ↦ z 0) 2 μ ∧
      ∀ (ν : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure ν],
        ¬ TendstoInDistribution
            (fun (ℓ : ℕ) (z : SeqSpace 1) ↦
              (Real.sqrt (ℓ : ℝ))⁻¹ • ∑ k ∈ Finset.range ℓ, (z (k : ℤ) - ∫ y, y 0 ∂μ))
            atTop id (fun _ ↦ μ) ν := by
  have := isProbabilityMeasure_heavyTailOneMeasure
  have hprob : IsProbabilityMeasure heavyTailSeqMeasure := isProbabilityMeasure_heavyTailSeqMeasure
  have hmap0 : heavyTailSeqMeasure.map (fun z : SeqSpace 1 ↦ z 0) = heavyTailOneMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℤ ↦ heavyTailOneMeasure) (0 : ℤ)
  have hint : Integrable (fun z : SeqSpace 1 ↦ z 0) heavyTailSeqMeasure :=
    (integrable_map_measure (μ := heavyTailSeqMeasure)
      (aestronglyMeasurable_id (α := EuclideanSpace ℝ (Fin 1)))
      (measurable_pi_apply (0 : ℤ)).aemeasurable).mp
      (by rw [hmap0]; exact integrable_id_heavyTailOneMeasure)
  have hnotL2 : ¬ MemLp (fun z : SeqSpace 1 ↦ z 0) 2 heavyTailSeqMeasure := fun hLp ↦
    not_memLp_two_id_heavyTailOneMeasure (by
      rw [← hmap0]; exact (memLp_map_measure_iff (μ := heavyTailSeqMeasure)
        (aestronglyMeasurable_id (α := EuclideanSpace ℝ (Fin 1)))
        (measurable_pi_apply (0 : ℤ)).aemeasurable).mpr hLp)
  have hmean0 : ∫ y : SeqSpace 1, y 0 ∂heavyTailSeqMeasure = 0 := by
    have hm := integral_map (μ := heavyTailSeqMeasure) (φ := fun y : SeqSpace 1 ↦ y 0)
      (f := fun x : EuclideanSpace ℝ (Fin 1) ↦ x)
      (measurable_pi_apply (0 : ℤ)).aemeasurable aestronglyMeasurable_id
    rw [hmap0, integral_id_heavyTailOneMeasure] at hm; exact hm.symm
  refine ⟨heavyTailSeqMeasure, hprob, isErgodicProcess_infinitePi heavyTailOneMeasure,
    iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id, hint, hnotL2, ?_⟩
  intro ν hν hTend
  have htail_nu : ∀ M : ℕ,
      (1 / 4 : ℝ) ≤ ν.real {u : EuclideanSpace ℝ (Fin 1) | (M : ℝ) ≤ ‖u‖} := fun M ↦ by
    let gM := mkUnitBCF
      ⟨fun u ↦ min (max (‖u‖ - (M : ℝ)) 0) 1,
        ((continuous_norm.sub continuous_const).max continuous_const).min continuous_const⟩
      (fun u ↦ le_min (le_max_right _ _) zero_le_one) (fun u ↦ min_le_right _ _)
    have hgM0 : ∀ u, 0 ≤ gM u := fun _ ↦ le_min (le_max_right _ _) zero_le_one
    have hgM1 : ∀ u, gM u ≤ 1 := fun _ ↦ min_le_right _ _
    have hlim := ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (aemeasurable_normedPartialSum heavyTailSeqMeasure) aemeasurable_id).mp hTend) gM
    have hsub := hlim.comp (tendsto_atTop_mono
      (fun m ↦ Nat.le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 8))) tendsto_id)
    have hint_ge : (1 / 4 : ℝ) ≤ ∫ u, gM u ∂ν := by
      refine ge_of_tendsto hsub ?_
      filter_upwards [eventually_ge_atTop (2 * (M + 1))] with m hm
      dsimp only [Function.comp_apply]; simp_rw [hmean0, sub_zero]
      set E : Set (SeqSpace 1) :=
        {z : SeqSpace 1 | (4 : ℝ) ^ m ≤ ‖∑ k ∈ Finset.range (8 ^ m), z (k : ℤ)‖}
      have hE_meas : MeasurableSet E := measurableSet_le measurable_const
        (continuous_norm.measurable.comp
          (Finset.measurable_sum (Finset.range (8 ^ m)) fun k _ ↦ measurable_pi_apply (k : ℤ)))
      have hscale : (M + 1 : ℝ) ≤ (Real.sqrt ((8 ^ m : ℕ) : ℝ))⁻¹ * (4 : ℝ) ^ m := by
        have h2mR : ((M + 1 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ m := by
          exact_mod_cast le_trans
            (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 2))) 2)
            ((show (2 ^ (M + 1)) ^ 2 = 2 ^ (2 * (M + 1)) by rw [← pow_mul, mul_comm]) ▸
              Nat.pow_le_pow_right (by norm_num) hm)
        rw [← div_eq_inv_mul, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, Real.sq_sqrt (by positivity)]; push_cast
        rw [show ((4 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ m * (8 : ℝ) ^ m by
          rw [← pow_mul, mul_comm m 2, pow_mul, ← mul_pow]; norm_num]
        exact mul_le_mul_of_nonneg_right h2mR (by positivity)
      have hF_int := integrable_comp_unit (μ := heavyTailSeqMeasure) hgM0 hgM1
        ((Finset.measurable_sum (Finset.range (8 ^ m)) fun k _ ↦
          measurable_pi_apply (k : ℤ)).const_smul (Real.sqrt ((8 ^ m : ℕ) : ℝ))⁻¹)
      have hF_ge_ind : ∀ z : SeqSpace 1, E.indicator (fun _ ↦ (1 : ℝ)) z ≤
          gM ((Real.sqrt ((8 ^ m : ℕ) : ℝ))⁻¹ • ∑ k ∈ Finset.range (8 ^ m), z (k : ℤ)) := fun z ↦ by
        by_cases hz : z ∈ E
        · rw [Set.indicator_of_mem hz]
          have hnorm_ge : (M + 1 : ℝ) ≤
              ‖(Real.sqrt ((8 ^ m : ℕ) : ℝ))⁻¹ • ∑ k ∈ Finset.range (8 ^ m), z (k : ℤ)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
            exact hscale.trans (mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr (Real.sqrt_nonneg _)))
          exact le_min (le_trans (by linarith) (le_max_left _ _)) le_rfl
        · rw [Set.indicator_of_notMem hz]; exact hgM0 _
      calc (1 / 4 : ℝ) ≤ heavyTailSeqMeasure.real E := heavyTail_partialSum_tail_lower m
        _ = ∫ z, E.indicator (fun _ ↦ (1 : ℝ)) z ∂heavyTailSeqMeasure := by
              rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ _ := integral_mono ((integrable_const (1 : ℝ)).indicator hE_meas) hF_int hF_ge_ind
    set B : Set (EuclideanSpace ℝ (Fin 1)) := {u | (M : ℝ) ≤ ‖u‖}
    have hB_meas : MeasurableSet B := measurableSet_le measurable_const continuous_norm.measurable
    have hgM_le : ∀ u, gM u ≤ B.indicator (fun _ ↦ (1 : ℝ)) u := fun u ↦ by
      by_cases hu : u ∈ B
      · rw [Set.indicator_of_mem hu]; exact hgM1 u
      · rw [Set.indicator_of_notMem hu]
        have hlt : ‖u‖ < (M : ℝ) := lt_of_not_ge hu
        change min (max (‖u‖ - (M : ℝ)) 0) 1 ≤ 0; rw [max_eq_right (by linarith)]; norm_num
    have hle := integral_mono (integrable_comp_unit (μ := ν) hgM0 hgM1 measurable_id)
      ((integrable_const (1 : ℝ)).indicator hB_meas) hgM_le
    rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_one] at hle
    exact hint_ge.trans hle
  let B : ℕ → Set (EuclideanSpace ℝ (Fin 1)) := fun M ↦ {u | (M : ℝ) ≤ ‖u‖}
  have hB_iInter : (⋂ M : ℕ, B M) = ∅ := by
    ext u; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, B,
      Set.mem_ofPred_eq, not_le]; exact exists_nat_gt ‖u‖
  have hB_tend : Tendsto (fun M : ℕ ↦ ν.real (B M)) atTop (𝓝 0) := by
    have hB_anti : Antitone B := fun _ _ hM _ hu ↦ by
      simp only [B, Set.mem_ofPred_eq] at hu ⊢; exact le_trans (Nat.cast_le.mpr hM) hu
    have h := tendsto_measure_iInter_atTop (s := B)
      (fun M ↦ (measurableSet_le measurable_const continuous_norm.measurable).nullMeasurableSet)
      hB_anti ⟨0, measure_ne_top ν _⟩
    rw [hB_iInter, measure_empty] at h
    exact ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).congr fun _ ↦ rfl
  linarith [ge_of_tendsto hB_tend (Filter.Eventually.of_forall htail_nu)]

/-- Specialization of `counterexample_clt_iid_infinite_variance_not_tendstoInDistribution` to
centered multivariate Gaussian limits `ProbabilityTheory.multivariateGaussian 0 S`. -/
theorem counterexample_clt_iid_infinite_variance_not_gaussian :
    ∃ (μ : Measure (SeqSpace 1)) (_ : IsProbabilityMeasure μ),
      IsErgodicProcess μ ∧ iIndepFun (fun (k : ℤ) (z : SeqSpace 1) ↦ z k) μ ∧
      Integrable (fun z : SeqSpace 1 ↦ z 0) μ ∧ ¬ MemLp (fun z : SeqSpace 1 ↦ z 0) 2 μ ∧
      ∀ (S : Matrix (Fin 1) (Fin 1) ℝ), S.PosSemidef →
        ¬ TendstoInDistribution
            (fun (ℓ : ℕ) (z : SeqSpace 1) ↦
              (Real.sqrt (ℓ : ℝ))⁻¹ • ∑ k ∈ Finset.range ℓ, (z (k : ℤ) - ∫ y, y 0 ∂μ))
            atTop id (fun _ ↦ μ) (ProbabilityTheory.multivariateGaussian 0 S) := by
  obtain ⟨μ, hμ, herg, hindep, hint, hnotL2, hnot⟩ :=
    counterexample_clt_iid_infinite_variance_not_tendstoInDistribution
  exact ⟨μ, hμ, herg, hindep, hint, hnotL2,
    fun S _ ↦ hnot (ProbabilityTheory.multivariateGaussian 0 S)⟩

end

end Papers.arxiv_2102_06258
