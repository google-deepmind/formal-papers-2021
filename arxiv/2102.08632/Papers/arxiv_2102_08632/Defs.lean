module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Goyal, Dhiraj Patel, Sivananthan
   Sampath, "Random Sampling in Reproducing Kernel Subspace of Mixed Lebesgue Spaces",
   arXiv:2102.08632 (v2), https://arxiv.org/abs/2102.08632, DOI: https://doi.org/10.1002/mma.8821.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.MixedLp
public import TauCeti.MeasureTheory.Function.LpSeminorm.Count
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Definitions and Canonical Carriers for Mixed-Lebesgue Reproducing Kernel Sampling

Core definitions for `arXiv:2102.08632v2` ("Random Sampling in Reproducing Kernel Subspace of
Mixed Lebesgue Spaces"), stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`MeasureTheory.eMixedLpNorm`, `MeasureTheory.mixedLpNorm`, `MeasureTheory.MemMixedLp`).

## Main declarations

* `Papers.«arxiv-2102.08632».conjExp`, `Papers.«arxiv-2102.08632».holderConjugate_conjExp`:
  conjugate Hölder exponent in `ℝ≥0∞` covering endpoints `1` and `∞`.
* `Papers.«arxiv-2102.08632».l1Norm`, `Papers.«arxiv-2102.08632».boxSpace`,
  `Papers.«arxiv-2102.08632».boxTime`, `Papers.«arxiv-2102.08632».cube`:
  `ℓ¹` spatial norm and compact cubes `C_{R, S} = [-R/2, R/2]^n × [-S/2, S/2]`.
* `Papers.«arxiv-2102.08632».eMixedSeqNorm`, `Papers.«arxiv-2102.08632».mixedSeqNorm`,
  `Papers.«arxiv-2102.08632».eMixedFunNorm`, `Papers.«arxiv-2102.08632».mixedFunNorm`,
  `Papers.«arxiv-2102.08632».mixedFunNormOn`, `Papers.«arxiv-2102.08632».mixedCubeNorm`:
  mixed-norm sequence and Lebesgue norms specialized from `MeasureTheory.MixedLp`.
* `Papers.«arxiv-2102.08632».eW0Norm`, `Papers.«arxiv-2102.08632».eWnorm`,
  `Papers.«arxiv-2102.08632».wNorm`, `Papers.«arxiv-2102.08632».kernelOsc`:
  amalgam Wiener kernel norm `‖·‖_W` and modulus of continuity `w_ε(K)`.
* `Papers.«arxiv-2102.08632».integralOp`, `Papers.«arxiv-2102.08632».HasKernelDecay`,
  `Papers.«arxiv-2102.08632».IsRegularKernel`, `Papers.«arxiv-2102.08632».IsIdempotentKernel`,
  `Papers.«arxiv-2102.08632».reproducingSubspace`, `Papers.«arxiv-2102.08632».concentratedSet`,
  `Papers.«arxiv-2102.08632».unitConcentratedSet`:
  idempotent integral operator `T`, range subspace `V`, and `δ`-concentrated sets `V^\star` and `V`.
* `Papers.«arxiv-2102.08632».IsRelSeparated`, `Papers.«arxiv-2102.08632».HasGap`,
  `Papers.«arxiv-2102.08632».relSepBoundA`, `Papers.«arxiv-2102.08632».relSepBoundB`,
  `Papers.«arxiv-2102.08632».frameAtom`, `Papers.«arxiv-2102.08632».finiteDimSubspace`:
  relatively separated lattices, frame atoms, and finite-dimensional subspaces `V_N`.

## Source correspondence

* Section 2 (`Random.tex:112-173`): mixed sequence/function spaces, decay eq. (1),
  regularity eq. (2), `V`, `V^\star(R, S, δ)`,
  Definition 2.2 (`IsRelSeparated`, `HasGap`), and `V_N`.
* Unnumbered atom formula (`Random.tex:209`): explicit box-averaged frame atom `frameAtom`.
* Section 3 (`Random.tex:290`): normalized concentrated set `unitConcentratedSet` (`V(R, S, δ)`).

## Formalization notes

None in this definitions module.
-/

public section

namespace Papers.arxiv_2102_08632

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

section ConjugateExponents

/-- The Hölder conjugate of `p : ℝ≥0∞` (with `1 ≤ p`), equal to `(1 - p⁻¹)⁻¹`. -/
@[expose] noncomputable def conjExp (p : ℝ≥0∞) : ℝ≥0∞ :=
  (1 - p⁻¹)⁻¹

theorem conjExp_def (p : ℝ≥0∞) : conjExp p = (1 - p⁻¹)⁻¹ := by rfl

@[simp]
theorem conjExp_one : conjExp 1 = ∞ := by
  simp [conjExp_def]

@[simp]
theorem conjExp_top : conjExp ∞ = 1 := by
  simp [conjExp_def]

/-- For any `p ≥ 1` in `ℝ≥0∞`, `p` and `conjExp p` form a Hölder conjugate pair. -/
theorem holderConjugate_conjExp {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ENNReal.HolderConjugate p (conjExp p) := by
  rw [ENNReal.holderConjugate_iff, conjExp_def, inv_inv]
  have hp_inv : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp
  exact add_tsub_cancel_of_le hp_inv

theorem inv_add_inv_conjExp {p : ℝ≥0∞} (hp : 1 ≤ p) :
    p⁻¹ + (conjExp p)⁻¹ = 1 :=
  (holderConjugate_conjExp hp).inv_add_inv_eq_one

theorem one_le_conjExp {p : ℝ≥0∞} (hp : 1 ≤ p) : 1 ≤ conjExp p :=
  (holderConjugate_conjExp hp).symm.one_le

theorem conjExp_ne_top {p : ℝ≥0∞} (hp : 1 < p) : conjExp p ≠ ∞ := by
  have hp_inv : p⁻¹ < 1 := ENNReal.inv_lt_one.2 hp
  rw [conjExp_def, ne_eq, ENNReal.inv_eq_top]
  exact (tsub_pos_of_lt hp_inv).ne'

theorem one_lt_conjExp {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) : 1 < conjExp p :=
  (holderConjugate_conjExp hp).lt_top_iff_one_lt.1 (lt_top_iff_ne_top.2 hptop)

@[simp]
theorem conjExp_conjExp {p : ℝ≥0∞} (hp : 1 ≤ p) : conjExp (conjExp p) = p := by
  have h1 : ENNReal.HolderConjugate (conjExp p) p := (holderConjugate_conjExp hp).symm
  have h2 : ENNReal.HolderConjugate (conjExp p) (conjExp (conjExp p)) :=
    holderConjugate_conjExp (one_le_conjExp hp)
  exact @ENNReal.HolderConjugate.unique (conjExp p) (conjExp (conjExp p)) h2 p h1

theorem inv_toReal_add_conjExp {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (p⁻¹).toReal + ((conjExp p)⁻¹).toReal = 1 := by
  have h1 : p⁻¹ ≠ ∞ := (ENNReal.inv_le_one.mpr hp).trans_lt ENNReal.one_lt_top |>.ne
  have h2 : (conjExp p)⁻¹ ≠ ∞ :=
    (ENNReal.inv_le_one.mpr (one_le_conjExp hp)).trans_lt ENNReal.one_lt_top |>.ne
  rw [← ENNReal.toReal_add h1 h2, inv_add_inv_conjExp hp, ENNReal.toReal_one]

end ConjugateExponents

section CubesAndNorms

/-- The `ℓ¹` norm `∑ i, |x i|` on `Fin n → ℝ`. -/
@[expose] noncomputable def l1Norm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |x i|

theorem l1Norm_def {n : ℕ} (x : Fin n → ℝ) : l1Norm x = ∑ i : Fin n, |x i| := by rfl

@[simp]
theorem l1Norm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp]
theorem l1Norm_zero (n : ℕ) : l1Norm (0 : Fin n → ℝ) = 0 := by
  simp [l1Norm_def]

@[simp]
theorem l1Norm_neg {n : ℕ} (x : Fin n → ℝ) : l1Norm (-x) = l1Norm x := by
  simp [l1Norm_def, abs_neg]

theorem l1Norm_sub_comm {n : ℕ} (x y : Fin n → ℝ) : l1Norm (x - y) = l1Norm (y - x) := by
  simpa [l1Norm_def] using Finset.sum_congr rfl fun i _ ↦ abs_sub_comm (x i) (y i)

theorem l1Norm_add_le {n : ℕ} (x y : Fin n → ℝ) : l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  simp only [l1Norm_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)

theorem norm_le_l1Norm {n : ℕ} (x : Fin n → ℝ) : ‖x‖ ≤ l1Norm x := by
  rw [pi_norm_le_iff_of_nonneg (l1Norm_nonneg x)]
  intro i
  rw [Real.norm_eq_abs, l1Norm_def]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)

theorem l1Norm_le_mul_norm {n : ℕ} (x : Fin n → ℝ) : l1Norm x ≤ (n : ℝ) * ‖x‖ := by
  calc
    l1Norm x = ∑ _i : Fin n, |x _i| := by rfl
    _ ≤ ∑ _i : Fin n, ‖x‖ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
    _ = (n : ℝ) * ‖x‖ := by simp

theorem continuous_l1Norm (n : ℕ) : Continuous (l1Norm (n := n)) := by
  rw [show l1Norm (n := n) = fun x ↦ ∑ i : Fin n, |x i| from funext fun x ↦ l1Norm_def x]
  fun_prop

theorem measurable_l1Norm (n : ℕ) : Measurable (l1Norm (n := n)) :=
  (continuous_l1Norm n).measurable

/-- Spatial cube `[-R / 2, R / 2]^n` in `Fin n → ℝ`. -/
@[expose] noncomputable def boxSpace (n : ℕ) (R : ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (-R / 2) (R / 2)

/-- Temporal interval `[-S / 2, S / 2]` in `ℝ`. -/
@[expose] noncomputable def boxTime (S : ℝ) : Set ℝ :=
  Set.Icc (-S / 2) (S / 2)

/-- Compact sampling cube `C_{R, S} = [-R / 2, R / 2]^n × [-S / 2, S / 2]` in `(Fin n → ℝ) × ℝ`. -/
@[expose] noncomputable def cube (n : ℕ) (R S : ℝ) : Set ((Fin n → ℝ) × ℝ) :=
  boxSpace n R ×ˢ boxTime S

theorem boxSpace_def (n : ℕ) (R : ℝ) :
    boxSpace n R = Set.pi Set.univ fun _ ↦ Set.Icc (-R / 2) (R / 2) := by rfl

theorem boxTime_def (S : ℝ) : boxTime S = Set.Icc (-S / 2) (S / 2) := by rfl

theorem cube_def (n : ℕ) (R S : ℝ) : cube n R S = boxSpace n R ×ˢ boxTime S := by rfl

@[simp]
theorem mem_boxSpace_iff {n : ℕ} {R : ℝ} {x : Fin n → ℝ} :
    x ∈ boxSpace n R ↔ ∀ i : Fin n, x i ∈ Set.Icc (-R / 2) (R / 2) := by
  rw [boxSpace_def, Set.mem_univ_pi]

@[simp]
theorem mem_boxTime_iff {S : ℝ} {y : ℝ} :
    y ∈ boxTime S ↔ y ∈ Set.Icc (-S / 2) (S / 2) := by rfl

@[simp]
theorem mem_cube_iff {n : ℕ} {R S : ℝ} {z : (Fin n → ℝ) × ℝ} :
    z ∈ cube n R S ↔ z.1 ∈ boxSpace n R ∧ z.2 ∈ boxTime S := by rfl

theorem boxSpace_eq_Icc (n : ℕ) (R : ℝ) :
    boxSpace n R = Set.Icc (fun _ : Fin n ↦ -R / 2) (fun _ : Fin n ↦ R / 2) := by
  ext x
  simp only [mem_boxSpace_iff, Set.mem_Icc, Pi.le_def]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun h i ↦ ⟨h.1 i, h.2 i⟩⟩

theorem measurableSet_boxSpace (n : ℕ) (R : ℝ) : MeasurableSet (boxSpace n R) := by
  rw [boxSpace_eq_Icc]
  exact measurableSet_Icc

theorem measurableSet_boxTime (S : ℝ) : MeasurableSet (boxTime S) := by
  rw [boxTime_def]
  exact measurableSet_Icc

theorem measurableSet_cube (n : ℕ) (R S : ℝ) : MeasurableSet (cube n R S) := by
  rw [cube_def]
  exact (measurableSet_boxSpace n R).prod (measurableSet_boxTime S)

theorem isCompact_boxSpace (n : ℕ) (R : ℝ) : IsCompact (boxSpace n R) := by
  simpa only [boxSpace_def] using isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem isCompact_boxTime (S : ℝ) : IsCompact (boxTime S) := by
  rw [boxTime_def]
  exact isCompact_Icc

theorem isCompact_cube (n : ℕ) (R S : ℝ) : IsCompact (cube n R S) := by
  rw [cube_def]
  exact (isCompact_boxSpace n R).prod (isCompact_boxTime S)

theorem isClosed_cube (n : ℕ) (R S : ℝ) : IsClosed (cube n R S) :=
  (isCompact_cube n R S).isClosed

@[simp]
theorem volume_boxSpace {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure (Fin n → ℝ)) (boxSpace n R) = ENNReal.ofReal (R ^ n) := by
  rw [boxSpace_eq_Icc, Real.volume_Icc_pi]
  have hsub : R / 2 - (-R / 2) = R := by ring
  simp [hsub, ENNReal.ofReal_pow hR]

@[simp]
theorem volume_boxTime (S : ℝ) :
    (volume : Measure ℝ) (boxTime S) = ENNReal.ofReal S := by
  rw [boxTime_def, Real.volume_Icc]
  have hsub : S / 2 - (-S / 2) = S := by ring
  rw [hsub]

@[simp]
theorem volume_cube {n : ℕ} {R S : ℝ} (hR : 0 ≤ R) :
    ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) (cube n R S) =
      ENNReal.ofReal (R ^ n * S) := by
  rw [cube_def, Measure.prod_prod, volume_boxSpace hR, volume_boxTime S,
    ← ENNReal.ofReal_mul (pow_nonneg hR n)]

theorem boxSpace_eq_closedBall {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    boxSpace n R = Metric.closedBall (0 : Fin n → ℝ) (R / 2) := by
  ext x
  simp only [mem_boxSpace_iff, Set.mem_Icc, Metric.mem_closedBall, dist_zero_right]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  simp_rw [Real.norm_eq_abs, abs_le]
  constructor
  · intro h i
    exact ⟨by linarith [(h i).1], (h i).2⟩
  · intro h i
    exact ⟨by linarith [(h i).1], (h i).2⟩

theorem cube_eq_closedBall_of_eq (n : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    cube n N N = Metric.closedBall (0 : (Fin n → ℝ) × ℝ) (N / 2) := by
  ext ⟨x, y⟩
  simp only [mem_cube_iff, boxSpace_eq_closedBall hN, mem_boxTime_iff, Set.mem_Icc,
    Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le]
  exact ⟨fun ⟨hx, hy1, hy2⟩ ↦ ⟨hx, by linarith, hy2⟩,
    fun ⟨hx, hy1, hy2⟩ ↦ ⟨hx, by linarith, hy2⟩⟩

end CubesAndNorms

section MixedNorms

/-- Extended mixed sequence norm `‖c‖_{ℓ^{p, q}}` over counting measures. -/
@[expose] noncomputable def eMixedSeqNorm {ι₁ ι₂ : Type*} [MeasurableSpace ι₁] [MeasurableSpace ι₂]
    (c : ι₁ × ι₂ → ℝ) (p q : ℝ≥0∞) : ℝ≥0∞ :=
  eMixedLpNorm c p q Measure.count Measure.count

/-- Real-valued mixed sequence norm `‖c‖_{ℓ^{p, q}}` over counting measures. -/
@[expose] noncomputable def mixedSeqNorm {ι₁ ι₂ : Type*} [MeasurableSpace ι₁] [MeasurableSpace ι₂]
    (c : ι₁ × ι₂ → ℝ) (p q : ℝ≥0∞) : ℝ :=
  mixedLpNorm c p q Measure.count Measure.count

/-- Membership in the mixed sequence space `ℓ^{p, q}(ι₁ × ι₂)`. -/
@[expose] def MemMixedSeq {ι₁ ι₂ : Type*} [MeasurableSpace ι₁] [MeasurableSpace ι₂]
    (c : ι₁ × ι₂ → ℝ) (p q : ℝ≥0∞) : Prop :=
  MemMixedLp c p q Measure.count Measure.count

theorem eMixedSeqNorm_def {ι₁ ι₂ : Type*} [MeasurableSpace ι₁] [MeasurableSpace ι₂]
    (c : ι₁ × ι₂ → ℝ) (p q : ℝ≥0∞) :
    eMixedSeqNorm c p q = eMixedLpNorm c p q Measure.count Measure.count := by rfl

theorem mixedSeqNorm_def {ι₁ ι₂ : Type*} [MeasurableSpace ι₁] [MeasurableSpace ι₂]
    (c : ι₁ × ι₂ → ℝ) (p q : ℝ≥0∞) :
    mixedSeqNorm c p q = mixedLpNorm c p q Measure.count Measure.count := by rfl

@[simp, grind =]
theorem memMixedSeq_iff {ι₁ ι₂ : Type*} [MeasurableSpace ι₁] [MeasurableSpace ι₂]
    (c : ι₁ × ι₂ → ℝ) (p q : ℝ≥0∞) :
    MemMixedSeq c p q ↔ MemMixedLp c p q Measure.count Measure.count := by rfl

@[simp]
theorem mixedSeqNorm_nonneg {ι₁ ι₂ : Type*} [MeasurableSpace ι₁] [MeasurableSpace ι₂]
    (c : ι₁ × ι₂ → ℝ) (p q : ℝ≥0∞) : 0 ≤ mixedSeqNorm c p q := by
  rw [mixedSeqNorm_def]
  exact mixedLpNorm_nonneg _ _ _ _ _

/-- Extended mixed Lebesgue norm `‖f‖_{L^{p, q}(ℝ^{n+1})}` on `(Fin n → ℝ) × ℝ`. -/
@[expose] noncomputable def eMixedFunNorm (n : ℕ) (f : (Fin n → ℝ) × ℝ → ℝ) (p q : ℝ≥0∞) : ℝ≥0∞ :=
  eMixedLpNorm f p q volume volume

/-- Real-valued mixed Lebesgue norm `‖f‖_{L^{p, q}(ℝ^{n+1})}` on `(Fin n → ℝ) × ℝ`. -/
@[expose] noncomputable def mixedFunNorm (n : ℕ) (f : (Fin n → ℝ) × ℝ → ℝ) (p q : ℝ≥0∞) : ℝ :=
  mixedLpNorm f p q volume volume

/-- Membership in `L^{p, q}((Fin n → ℝ) × ℝ)`. -/
@[expose] def MemMixedFun (n : ℕ) (f : (Fin n → ℝ) × ℝ → ℝ) (p q : ℝ≥0∞) : Prop :=
  MemMixedLp f p q volume volume

/-- Extended mixed Lebesgue norm of `f` restricted to an arbitrary subset `A ⊆ (Fin n → ℝ) × ℝ`. -/
@[expose] noncomputable def eMixedFunNormOn (n : ℕ) (A : Set ((Fin n → ℝ) × ℝ))
    (f : (Fin n → ℝ) × ℝ → ℝ) (p q : ℝ≥0∞) : ℝ≥0∞ :=
  eMixedLpNorm (A.indicator f) p q volume volume

/-- Real-valued mixed Lebesgue norm of `f` restricted to an arbitrary subset
`A ⊆ (Fin n → ℝ) × ℝ`. -/
@[expose] noncomputable def mixedFunNormOn (n : ℕ) (A : Set ((Fin n → ℝ) × ℝ))
    (f : (Fin n → ℝ) × ℝ → ℝ) (p q : ℝ≥0∞) : ℝ :=
  mixedLpNorm (A.indicator f) p q volume volume

/-- Real-valued mixed Lebesgue norm `‖f‖_{L^{p, q}(C_{R, S})}` on the cube `C_{R, S}`. -/
@[expose] noncomputable def mixedCubeNorm (n : ℕ) (R S : ℝ) (f : (Fin n → ℝ) × ℝ → ℝ)
    (p q : ℝ≥0∞) : ℝ :=
  mixedLpNorm f p q (volume.restrict (boxSpace n R)) (volume.restrict (boxTime S))

/-- Extended mixed Lebesgue norm `‖f‖_{L^{p, q}(C_{R, S})}` on the cube `C_{R, S}`. -/
@[expose] noncomputable def eMixedCubeNorm (n : ℕ) (R S : ℝ) (f : (Fin n → ℝ) × ℝ → ℝ)
    (p q : ℝ≥0∞) : ℝ≥0∞ :=
  eMixedLpNorm f p q (volume.restrict (boxSpace n R)) (volume.restrict (boxTime S))

theorem eMixedFunNorm_def (n : ℕ) (f : (Fin n → ℝ) × ℝ → ℝ) (p q : ℝ≥0∞) :
    eMixedFunNorm n f p q = eMixedLpNorm f p q volume volume := by rfl

theorem mixedFunNorm_def (n : ℕ) (f : (Fin n → ℝ) × ℝ → ℝ) (p q : ℝ≥0∞) :
    mixedFunNorm n f p q = mixedLpNorm f p q volume volume := by rfl

@[simp, grind =]
theorem memMixedFun_iff (n : ℕ) (f : (Fin n → ℝ) × ℝ → ℝ) (p q : ℝ≥0∞) :
    MemMixedFun n f p q ↔ MemMixedLp f p q volume volume := by rfl

theorem eMixedFunNormOn_def (n : ℕ) (A : Set ((Fin n → ℝ) × ℝ))
    (f : (Fin n → ℝ) × ℝ → ℝ) (p q : ℝ≥0∞) :
    eMixedFunNormOn n A f p q = eMixedLpNorm (A.indicator f) p q volume volume := by rfl

theorem mixedFunNormOn_def (n : ℕ) (A : Set ((Fin n → ℝ) × ℝ))
    (f : (Fin n → ℝ) × ℝ → ℝ) (p q : ℝ≥0∞) :
    mixedFunNormOn n A f p q = mixedLpNorm (A.indicator f) p q volume volume := by rfl

theorem mixedCubeNorm_def (n : ℕ) (R S : ℝ) (f : (Fin n → ℝ) × ℝ → ℝ) (p q : ℝ≥0∞) :
    mixedCubeNorm n R S f p q =
      mixedLpNorm f p q (volume.restrict (boxSpace n R)) (volume.restrict (boxTime S)) := by rfl

theorem eMixedCubeNorm_def (n : ℕ) (R S : ℝ) (f : (Fin n → ℝ) × ℝ → ℝ) (p q : ℝ≥0∞) :
    eMixedCubeNorm n R S f p q =
      eMixedLpNorm f p q (volume.restrict (boxSpace n R)) (volume.restrict (boxTime S)) := by rfl

@[simp]
theorem mixedFunNorm_nonneg (n : ℕ) (f : (Fin n → ℝ) × ℝ → ℝ) (p q : ℝ≥0∞) :
    0 ≤ mixedFunNorm n f p q := by
  rw [mixedFunNorm_def]
  exact mixedLpNorm_nonneg _ _ _ _ _

@[simp]
theorem mixedCubeNorm_nonneg (n : ℕ) (R S : ℝ) (f : (Fin n → ℝ) × ℝ → ℝ) (p q : ℝ≥0∞) :
    0 ≤ mixedCubeNorm n R S f p q := by
  rw [mixedCubeNorm_def]
  exact mixedLpNorm_nonneg _ _ _ _ _

@[simp]
theorem mixedFunNormOn_nonneg (n : ℕ) (A : Set ((Fin n → ℝ) × ℝ))
    (f : (Fin n → ℝ) × ℝ → ℝ) (p q : ℝ≥0∞) :
    0 ≤ mixedFunNormOn n A f p q := by
  rw [mixedFunNormOn_def]
  exact mixedLpNorm_nonneg _ _ _ _ _

/-- On any measurable rectangle `A ×ˢ B`, the restricted mixed norm agrees with the mixed norm
of the indicator `(A ×ˢ B).indicator f`. -/
theorem eMixedFunNormOn_prod_eq (n : ℕ) {A : Set (Fin n → ℝ)} {B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (f : (Fin n → ℝ) × ℝ → ℝ) (p q : ℝ≥0∞) :
    eMixedFunNormOn n (A ×ˢ B) f p q =
      eMixedLpNorm f p q (volume.restrict A) (volume.restrict B) := by
  classical
  rw [eMixedFunNormOn_def, eMixedLpNorm_def, eMixedLpNorm_def]
  have hsec : (fun y ↦ eLpNorm (fun x ↦ ((A ×ˢ B).indicator f) (x, y)) p volume) =
      B.indicator (fun y ↦ eLpNorm (fun x ↦ f (x, y)) p (volume.restrict A)) := by
    ext y
    by_cases hy : y ∈ B
    · have hslice : (fun x ↦ ((A ×ˢ B).indicator f) (x, y)) = A.indicator (fun x ↦ f (x, y)) := by
        ext x
        by_cases hx : x ∈ A <;> simp [hx, hy]
      rw [Set.indicator_of_mem hy, hslice,
        eLpNorm_indicator_eq_eLpNorm_restrict hA.nullMeasurableSet]
    · have hslice : (fun x ↦ ((A ×ˢ B).indicator f) (x, y)) = 0 := by
        ext x
        simp [hy]
      rw [Set.indicator_of_notMem hy, hslice, eLpNorm_zero]
  rw [hsec, eLpNorm_indicator_eq_eLpNorm_restrict hB.nullMeasurableSet]

theorem eMixedFunNormOn_cube_eq (n : ℕ) (R S : ℝ) (f : (Fin n → ℝ) × ℝ → ℝ) (p q : ℝ≥0∞) :
    eMixedFunNormOn n (cube n R S) f p q = eMixedCubeNorm n R S f p q := by
  rw [eMixedCubeNorm_def, ← eMixedFunNormOn_prod_eq n (measurableSet_boxSpace n R)
    (measurableSet_boxTime S) f p q, cube_def]

theorem mixedFunNormOn_cube_eq (n : ℕ) (R S : ℝ) (f : (Fin n → ℝ) × ℝ → ℝ) (p q : ℝ≥0∞) :
    mixedFunNormOn n (cube n R S) f p q = mixedCubeNorm n R S f p q := by
  simp only [mixedFunNormOn_def, mixedCubeNorm_def, mixedLpNorm_def,
    ← eMixedFunNormOn_def, ← eMixedCubeNorm_def, eMixedFunNormOn_cube_eq]

/-- `L^{∞, ∞}(ℝ^{n+1})` coincides with `L^∞(ℝ^{n+1})` for a.e. strongly measurable functions. -/
theorem eMixedFunNorm_top_top (n : ℕ) {f : (Fin n → ℝ) × ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.prod volume)) :
    eMixedFunNorm n f ∞ ∞ = eLpNorm f ∞ (volume.prod volume) := by
  rw [eMixedFunNorm_def]
  exact eMixedLpNorm_eq_eLpNorm_prod hf ∞

/-- `ℓ^{∞, ∞}(ι₁ × ι₂)` coincides with `ℓ^∞(ι₁ × ι₂)` on countable measurable spaces. -/
theorem eMixedSeqNorm_top_top {ι₁ ι₂ : Type*} [MeasurableSpace ι₁] [MeasurableSpace ι₂]
    [MeasurableSingletonClass ι₁] [MeasurableSingletonClass ι₂] [Countable ι₁] [Countable ι₂]
    (c : ι₁ × ι₂ → ℝ) :
    eMixedSeqNorm c ∞ ∞ = ⨆ z : ι₁ × ι₂, ‖c z‖ₑ := by
  rw [eMixedSeqNorm_def, eMixedLpNorm_def]
  have hrow : (fun j : ι₂ ↦ eLpNorm (fun i : ι₁ ↦ c (i, j)) ∞ Measure.count) =
      fun j : ι₂ ↦ ⨆ i : ι₁, ‖c (i, j)‖ₑ :=
    funext fun j ↦ eLpNorm_count_top (fun i ↦ c (i, j))
  rw [hrow, eLpNorm_count_top]
  simp only [eNorm_eq_self]
  rw [iSup_comm]
  exact (iSup_prod (f := fun (z : ι₁ × ι₂) ↦ ‖c z‖ₑ)).symm

/-- Explicit `tsum` formula for `eMixedSeqNorm` at finite positive exponents `p, q ∈ [1, ∞)`. -/
theorem eMixedSeqNorm_eq_tsum {ι₁ ι₂ : Type*} [MeasurableSpace ι₁] [MeasurableSpace ι₂]
    [MeasurableSingletonClass ι₁] [MeasurableSingletonClass ι₂] [Countable ι₁] [Countable ι₂]
    (c : ι₁ × ι₂ → ℝ) {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (hq0 : q ≠ 0) (hq : q ≠ ∞) :
    eMixedSeqNorm c p q =
      (∑' j : ι₂, (∑' i : ι₁, ‖c (i, j)‖ₑ ^ p.toReal) ^ (q.toReal / p.toReal)) ^
        (1 / q.toReal) := by
  rw [eMixedSeqNorm_def, eMixedLpNorm_def]
  have hrow : (fun j : ι₂ ↦ eLpNorm (fun i : ι₁ ↦ c (i, j)) p Measure.count) =
      fun j : ι₂ ↦ (∑' i : ι₁, ‖c (i, j)‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
    funext fun j ↦ eLpNorm_count_eq_tsum hp0 hp (fun i ↦ c (i, j))
  rw [hrow, eLpNorm_count_eq_tsum hq0 hq]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [eNorm_eq_self, ← ENNReal.rpow_mul, one_div_mul_eq_div]

end MixedNorms

section KernelAndSubspace

/-- Amalgam `W⁰` kernel norm `max (sup_x ∫ |K₁ x s|, sup_s ∫ |K₁ x s|)` in `ℝ≥0∞`. -/
@[expose] noncomputable def eW0Norm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (K₁ : α → α → ℝ≥0∞) : ℝ≥0∞ :=
  max (⨆ x, ∫⁻ s, K₁ x s ∂μ) (⨆ s, ∫⁻ x, K₁ x s ∂μ)

/-- Mixed amalgam Wiener kernel norm `‖ ‖K‖_{W⁰_{x,s}} ‖_{W⁰_{y,t}}` in `ℝ≥0∞`. -/
@[expose] noncomputable def eWnorm (n : ℕ)
    (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  eW0Norm (volume : Measure ℝ) fun y t ↦
    eW0Norm (volume : Measure (Fin n → ℝ)) fun x s ↦ K (x, y) (s, t)

/-- Real-valued Wiener kernel norm `‖K‖_W`. -/
@[expose] noncomputable def wNorm (n : ℕ)
    (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ) : ℝ :=
  (eWnorm n fun z w ↦ ‖K z w‖ₑ).toReal

/-- Oscillation modulus `w_ε(K)(z, w) = sup_{‖z'‖ < ε, ‖w'‖ < ε} |K (z + z') (w + w') - K z w|`.
Since the product norm on `(Fin n → ℝ) × ℝ` is `max ‖x'‖_∞ |y'|`, `‖z'‖ < ε` matches
`‖(x', y')‖_∞ < ε`. -/
@[expose] noncomputable def kernelOsc (n : ℕ)
    (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ) (ε : ℝ)
    (z w : (Fin n → ℝ) × ℝ) : ℝ≥0∞ :=
  ⨆ z' : {u : (Fin n → ℝ) × ℝ // ‖u‖ < ε},
    ⨆ w' : {v : (Fin n → ℝ) × ℝ // ‖v‖ < ε},
      ‖K (z + z'.1) (w + w'.1) - K z w‖ₑ

theorem eW0Norm_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (K₁ : α → α → ℝ≥0∞) :
    eW0Norm μ K₁ = max (⨆ x, ∫⁻ s, K₁ x s ∂μ) (⨆ s, ∫⁻ x, K₁ x s ∂μ) := by rfl

theorem eWnorm_def (n : ℕ) (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ≥0∞) :
    eWnorm n K = eW0Norm (volume : Measure ℝ) fun y t ↦
      eW0Norm (volume : Measure (Fin n → ℝ)) fun x s ↦ K (x, y) (s, t) := by rfl

theorem wNorm_def (n : ℕ) (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ) :
    wNorm n K = (eWnorm n fun z w ↦ ‖K z w‖ₑ).toReal := by rfl

theorem kernelOsc_def (n : ℕ) (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ) (ε : ℝ)
    (z w : (Fin n → ℝ) × ℝ) :
    kernelOsc n K ε z w =
      ⨆ z' : {u : (Fin n → ℝ) × ℝ // ‖u‖ < ε},
        ⨆ w' : {v : (Fin n → ℝ) × ℝ // ‖v‖ < ε},
          ‖K (z + z'.1) (w + w'.1) - K z w‖ₑ := by rfl

@[simp]
theorem wNorm_nonneg (n : ℕ) (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ) :
    0 ≤ wNorm n K := by
  rw [wNorm_def]
  exact ENNReal.toReal_nonneg

theorem enorm_sub_le_kernelOsc {n : ℕ} {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {ε : ℝ} {z w z₁ w₁ : (Fin n → ℝ) × ℝ} (hz : ‖z₁ - z‖ < ε) (hw : ‖w₁ - w‖ < ε) :
    ‖K z₁ w₁ - K z w‖ₑ ≤ kernelOsc n K ε z w := by
  rw [kernelOsc_def]
  have h1 := le_iSup (fun (v : {v : (Fin n → ℝ) × ℝ // ‖v‖ < ε}) ↦
    ‖K (z + (z₁ - z)) (w + v.1) - K z w‖ₑ) ⟨w₁ - w, hw⟩
  have h2 := le_iSup (fun (u : {u : (Fin n → ℝ) × ℝ // ‖u‖ < ε}) ↦
    ⨆ v : {v : (Fin n → ℝ) × ℝ // ‖v‖ < ε}, ‖K (z + u.1) (w + v.1) - K z w‖ₑ) ⟨z₁ - z, hz⟩
  have hgoal := h1.trans h2
  simpa only [add_sub_cancel] using hgoal

/-- Integral operator `T_K f z = ∫ w, K z w * f w` against product Lebesgue measure on
`(Fin n → ℝ) × ℝ`. -/
@[expose] noncomputable def integralOp (n : ℕ) (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ)
    (f : (Fin n → ℝ) × ℝ → ℝ) (z : (Fin n → ℝ) × ℝ) : ℝ :=
  ∫ w, K z w * f w ∂((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ))

theorem integralOp_def (n : ℕ) (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ)
    (f : (Fin n → ℝ) × ℝ → ℝ) (z : (Fin n → ℝ) × ℝ) :
    integralOp n K f z =
      ∫ w, K z w * f w ∂((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) := by rfl

/-- Symmetry condition `K (x, y) (s, t) = K (s, t) (x, y)`. -/
@[expose] def IsSymmetricKernel (n : ℕ) (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ) : Prop :=
  ∀ z w, K z w = K w z

@[simp, grind =]
theorem isSymmetricKernel_iff (n : ℕ) (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ) :
    IsSymmetricKernel n K ↔ ∀ z w, K z w = K w z := by rfl

/-- Anisotropic decay condition on kernel `K` with exponent thresholds
`α > n / p' + n + 2 + 1 / q'` and `β > 1 / q' + n + 2 + n / q'`. -/
@[expose] def HasKernelDecay (n : ℕ) (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ)
    (p q : ℝ≥0∞) (c α β : ℝ) : Prop :=
  0 < c ∧
    (n : ℝ) * ((conjExp p)⁻¹).toReal + n + 2 + ((conjExp q)⁻¹).toReal < α ∧
    ((conjExp q)⁻¹).toReal + n + 2 + (n : ℝ) * ((conjExp q)⁻¹).toReal < β ∧
    ∀ (x : Fin n → ℝ) (y : ℝ) (s : Fin n → ℝ) (t : ℝ),
      |K (x, y) (s, t)| ≤ c / ((1 + l1Norm (x - s)) ^ α * (1 + |y - t|) ^ β)

/-- Regularity condition on kernel `K`: joint measurability of `K` and `w_ε(K)` together with
`lim_{ε → 0⁺} ‖w_ε(K)‖_W = 0`. -/
@[expose] def IsRegularKernel (n : ℕ) (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ) : Prop :=
  AEStronglyMeasurable (Function.uncurry K)
      (((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)).prod
        ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ))) ∧
    (∀ ε > 0, AEMeasurable (Function.uncurry (kernelOsc n K ε))
      (((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)).prod
        ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)))) ∧
    Filter.Tendsto (fun ε : ℝ ↦ eWnorm n (kernelOsc n K ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

/-- Idempotency `T^2 = T` on `L^{p, q}(ℝ^{n+1})` for the integral operator `T = integralOp n K`. -/
@[expose] def IsIdempotentKernel (n : ℕ) (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ)
    (p q : ℝ≥0∞) : Prop :=
  ∀ f : (Fin n → ℝ) × ℝ → ℝ, MemMixedFun n f p q →
    MemMixedFun n (integralOp n K f) p q ∧
      ∀ z, integralOp n K (integralOp n K f) z = integralOp n K f z

/-- The reproducing kernel subspace `V = {f ∈ L^{p, q} : T f = f}`. -/
@[expose] def reproducingSubspace (n : ℕ) (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ)
    (p q : ℝ≥0∞) : Set ((Fin n → ℝ) × ℝ → ℝ) :=
  {f | MemMixedFun n f p q ∧ ∀ z, integralOp n K f z = f z}

@[simp, grind =]
theorem mem_reproducingSubspace_iff (n : ℕ)
    (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ) (p q : ℝ≥0∞)
    {f : (Fin n → ℝ) × ℝ → ℝ} :
    f ∈ reproducingSubspace n K p q ↔
      MemMixedFun n f p q ∧ ∀ z, integralOp n K f z = f z := by rfl

/-- The set `V^\star(R, S, δ)` of `δ`-concentrated functions on `C_{R, S}`. -/
@[expose] def concentratedSet (n : ℕ) (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ)
    (p q : ℝ≥0∞) (R S δ : ℝ) : Set ((Fin n → ℝ) × ℝ → ℝ) :=
  {f ∈ reproducingSubspace n K p q |
    (1 - δ) * mixedFunNorm n f p q ≤ mixedCubeNorm n R S f p q}

@[simp, grind =]
theorem mem_concentratedSet_iff (n : ℕ)
    (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ) (p q : ℝ≥0∞)
    (R S δ : ℝ) {f : (Fin n → ℝ) × ℝ → ℝ} :
    f ∈ concentratedSet n K p q R S δ ↔
      f ∈ reproducingSubspace n K p q ∧
        (1 - δ) * mixedFunNorm n f p q ≤ mixedCubeNorm n R S f p q := by rfl

/-- Normalized set `V(R, S, δ) = {f ∈ V^\star(R, S, δ) : ‖f‖_{L^{p, q}} = 1}`. -/
@[expose] def unitConcentratedSet (n : ℕ) (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ)
    (p q : ℝ≥0∞) (R S δ : ℝ) : Set ((Fin n → ℝ) × ℝ → ℝ) :=
  {f ∈ concentratedSet n K p q R S δ | mixedFunNorm n f p q = 1}

@[simp, grind =]
theorem mem_unitConcentratedSet_iff (n : ℕ)
    (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ) (p q : ℝ≥0∞)
    (R S δ : ℝ) {f : (Fin n → ℝ) × ℝ → ℝ} :
    f ∈ unitConcentratedSet n K p q R S δ ↔
      f ∈ concentratedSet n K p q R S δ ∧ mixedFunNorm n f p q = 1 := by rfl

end KernelAndSubspace

section FrameAndSubspaceVN

/-- Relative separation bound `A_Γ(η) = sup_x ∑_i χ_{B_n(x_i; η)}(x)` in `ℝ≥0∞`. -/
@[expose] noncomputable def eRelSepBoundA (n : ℕ) (x : (Fin n → ℤ) → (Fin n → ℝ)) (η : ℝ) : ℝ≥0∞ :=
  ⨆ z : Fin n → ℝ, ∑' i : Fin n → ℤ, Set.indicator (Metric.ball (x i) η) (fun _ ↦ 1) z

/-- Relative separation bound `B_Γ(η) = sup_y ∑_j χ_{B_1(y_j; η)}(y)` in `ℝ≥0∞`. -/
@[expose] noncomputable def eRelSepBoundB (y : ℤ → ℝ) (η : ℝ) : ℝ≥0∞ :=
  ⨆ w : ℝ, ∑' j : ℤ, Set.indicator (Metric.ball (y j) η) (fun _ ↦ 1) w

/-- Real-valued relative separation constant `A_Γ(η)`. -/
@[expose] noncomputable def relSepBoundA (n : ℕ) (x : (Fin n → ℤ) → (Fin n → ℝ)) (η : ℝ) : ℝ :=
  (eRelSepBoundA n x η).toReal

/-- Real-valued relative separation constant `B_Γ(η)`. -/
@[expose] noncomputable def relSepBoundB (y : ℤ → ℝ) (η : ℝ) : ℝ :=
  (eRelSepBoundB y η).toReal

/-- Relatively separated product family `Γ = {(x_i, y_j)}` at scale `η > 0`. -/
@[expose] def IsRelSeparated (n : ℕ) (x : (Fin n → ℤ) → (Fin n → ℝ)) (y : ℤ → ℝ) (η : ℝ) : Prop :=
  0 < η ∧ eRelSepBoundA n x η < ∞ ∧ eRelSepBoundB y η < ∞

/-- Gap condition `C_Γ(η) > 1` and `D_Γ(η) > 1` for a lattice `Γ = {(x_i, y_j)}`. -/
@[expose] def HasGap (n : ℕ) (x : (Fin n → ℤ) → (Fin n → ℝ)) (y : ℤ → ℝ) (η : ℝ) : Prop :=
  1 < (⨅ z : Fin n → ℝ, ∑' i : Fin n → ℤ,
      Set.indicator (Metric.ball (x i) η) (fun _ ↦ (1 : ℝ≥0∞)) z) ∧
    1 < (⨅ w : ℝ, ∑' j : ℤ,
      Set.indicator (Metric.ball (y j) η) (fun _ ↦ (1 : ℝ≥0∞)) w)

/-- Box-density constant `N_0(Γ) = sup_{k ∈ ℤ^{n+1}} #( (k + [-1/2, 1/2]^{n+1}) ∩ Γ )`. -/
@[expose] noncomputable def gridDensity (n : ℕ) (x : (Fin n → ℤ) → (Fin n → ℝ)) (y : ℤ → ℝ) : ℝ :=
  (⨆ k : (Fin n → ℤ) × ℤ, ∑' p : (Fin n → ℤ) × ℤ,
    Set.indicator (Metric.closedBall (fun i ↦ (k.1 i : ℝ), (k.2 : ℝ)) (1 / 2 : ℝ))
      (fun _ ↦ (1 : ℝ≥0∞)) (x p.1, y p.2)).toReal

/-- Frame atom `φ_γ(z) = η^{-1/q - n/p} ∫_{γ + [-η/2, η/2]^{n+1}} K(w, z) dw`. -/
@[expose] noncomputable def frameAtom (n : ℕ) (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ)
    (p q : ℝ≥0∞) (η : ℝ) (γ z : (Fin n → ℝ) × ℝ) : ℝ :=
  η ^ (-(1 / q.toReal) - (n : ℝ) / p.toReal) *
    ∫ w in Metric.closedBall γ (η / 2), K w z ∂((volume : Measure (Fin n → ℝ)).prod volume)

theorem frameAtom_def (n : ℕ) (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ)
    (p q : ℝ≥0∞) (η : ℝ) (γ z : (Fin n → ℝ) × ℝ) :
    frameAtom n K p q η γ z =
      η ^ (-(1 / q.toReal) - (n : ℝ) / p.toReal) *
        ∫ w in Metric.closedBall γ (η / 2),
          K w z ∂((volume : Measure (Fin n → ℝ)).prod volume) := by rfl

/-- Finite-dimensional approximating subspace `V_N` spanned by `{φ_{γ_{i, j}}}` with
`(x_i, y_j) ∈ [-N / 2, N / 2]^{n+1}`. -/
@[expose] noncomputable def finiteDimSubspace (n : ℕ)
    (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ)
    (p q : ℝ≥0∞) (η N : ℝ) (x : (Fin n → ℤ) → (Fin n → ℝ)) (y : ℤ → ℝ) :
    Submodule ℝ ((Fin n → ℝ) × ℝ → ℝ) :=
  Submodule.span ℝ
    {f : (Fin n → ℝ) × ℝ → ℝ |
      ∃ i : Fin n → ℤ, ∃ j : ℤ,
        (x i, y j) ∈ cube n N N ∧ f = frameAtom n K p q η (x i, y j)}

end FrameAndSubspaceVN

end Papers.arxiv_2102_08632
