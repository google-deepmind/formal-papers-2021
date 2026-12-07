module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Yalçın Kaya, "Observer Path Planning for
   Maximum Information", arXiv:2103.02059v2, https://arxiv.org/abs/2103.02059, DOI:
   https://doi.org/10.1080/02331934.2021.2011868. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02059.Model

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Observer Path Planning: Optimal Control Formulations `(P1)`, `(P2)`, and `(P3)`

This module builds on `Papers.arxiv_2103_02059.Model` to formalize the optimal control
formulations `(P1)`, `(P2)`, and `(P3)`, projections between admissible trajectories, and the
Fisher determinant identity on admissible trajectories from C. Yalçın Kaya,
*Observer Path Planning for Maximum Information* (`arXiv:2103.02059v2`, Section 2).

## Main declarations

* `Papers.arxiv_2103_02059.dynP1`, `Papers.arxiv_2103_02059.dynP3`,
  `Papers.arxiv_2103_02059.mayerObjective`, `Papers.arxiv_2103_02059.mayerObjectiveP1`,
  `Papers.arxiv_2103_02059.mayerObjectiveP3`: dynamics and terminal Mayer objectives.
* `Papers.arxiv_2103_02059.IsAdmissibleP1`, `Papers.arxiv_2103_02059.IsOptimalP1`,
  `Papers.arxiv_2103_02059.IsAdmissibleP2`, `Papers.arxiv_2103_02059.IsOptimalP2`,
  `Papers.arxiv_2103_02059.IsAdmissibleP3`, `Papers.arxiv_2103_02059.IsOptimalP3`:
  admissibility and optimality predicates for problems `(P1)`, `(P2)`, and `(P3)`.
* `Papers.arxiv_2103_02059.isAdmissibleP2_of_isAdmissibleP3`,
  `Papers.arxiv_2103_02059.isAdmissibleP1_of_isAdmissibleP2`,
  `Papers.arxiv_2103_02059.det_fisherMatrix_eq_aux`,
  `Papers.arxiv_2103_02059.det_fisherMatrix_eq_P2`,
  `Papers.arxiv_2103_02059.det_fisherMatrix_eq_P3`,
  `Papers.arxiv_2103_02059.isOptimalP1_iff_max_det_fisherMatrix`,
  `Papers.arxiv_2103_02059.isOptimalP3_iff_max_det_fisherMatrix`,
  `Papers.arxiv_2103_02059.bddBelow_mayerObjectiveP1_of_lt_initial_range`,
  `Papers.arxiv_2103_02059.nonempty_admissible_P1_of_lt_initial_range`: projections, Fisher
  determinant optimality equivalences, and well-posedness bounds.

## Source correspondence

* `bot6.tex`, Section 2 (formulations `(P1)`, `(P2)`, `(P3)`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Polynomial Topology

namespace Papers.arxiv_2103_02059

/-! ### Section 3: Dynamics and optimal control formulations `(P1)`, `(P2)`, `(P3)` -/

section OptimalControlProblems

/-- Vector field for Problem `(P1)` on state `(x, y, z1, z2, z3)` and course angle `θ`. -/
def dynP1 (v : ℝ) (st : EuclideanSpace ℝ (Fin 5)) (θ : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  !₂[v * Real.cos θ,
     v * Real.sin θ,
     st 0 ^ 2 / (st 0 ^ 2 + st 1 ^ 2) ^ 2,
     st 1 ^ 2 / (st 0 ^ 2 + st 1 ^ 2) ^ 2,
     st 0 * st 1 / (st 0 ^ 2 + st 1 ^ 2) ^ 2]

/-- Definitional unfolding of `dynP1`. -/
theorem dynP1_def (v : ℝ) (st : EuclideanSpace ℝ (Fin 5)) (θ : ℝ) :
    dynP1 v st θ =
      !₂[v * Real.cos θ,
         v * Real.sin θ,
         st 0 ^ 2 / (st 0 ^ 2 + st 1 ^ 2) ^ 2,
         st 1 ^ 2 / (st 0 ^ 2 + st 1 ^ 2) ^ 2,
         st 0 * st 1 / (st 0 ^ 2 + st 1 ^ 2) ^ 2] := rfl

@[simp] theorem dynP1_0 (v : ℝ) (st : EuclideanSpace ℝ (Fin 5)) (θ : ℝ) :
    dynP1 v st θ 0 = v * Real.cos θ := rfl
@[simp] theorem dynP1_1 (v : ℝ) (st : EuclideanSpace ℝ (Fin 5)) (θ : ℝ) :
    dynP1 v st θ 1 = v * Real.sin θ := rfl
@[simp] theorem dynP1_2 (v : ℝ) (st : EuclideanSpace ℝ (Fin 5)) (θ : ℝ) :
    dynP1 v st θ 2 = st 0 ^ 2 / (st 0 ^ 2 + st 1 ^ 2) ^ 2 := rfl
@[simp] theorem dynP1_3 (v : ℝ) (st : EuclideanSpace ℝ (Fin 5)) (θ : ℝ) :
    dynP1 v st θ 3 = st 1 ^ 2 / (st 0 ^ 2 + st 1 ^ 2) ^ 2 := rfl
@[simp] theorem dynP1_4 (v : ℝ) (st : EuclideanSpace ℝ (Fin 5)) (θ : ℝ) :
    dynP1 v st θ 4 = st 0 * st 1 / (st 0 ^ 2 + st 1 ^ 2) ^ 2 := rfl

/-- Vector field for Problems `(P2)` and `(P3)` on state `(x, y, θ, z1, z2, z3)` and turning
control `u`. -/
def dynP3 (v : ℝ) (s : EuclideanSpace ℝ (Fin 6)) (u : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  !₂[v * Real.cos (s 2),
     v * Real.sin (s 2),
     u / v,
     s 0 ^ 2 / (s 0 ^ 2 + s 1 ^ 2) ^ 2,
     s 1 ^ 2 / (s 0 ^ 2 + s 1 ^ 2) ^ 2,
     s 0 * s 1 / (s 0 ^ 2 + s 1 ^ 2) ^ 2]

/-- Definitional unfolding of `dynP3`. -/
theorem dynP3_def (v : ℝ) (s : EuclideanSpace ℝ (Fin 6)) (u : ℝ) :
    dynP3 v s u =
      !₂[v * Real.cos (s 2),
         v * Real.sin (s 2),
         u / v,
         s 0 ^ 2 / (s 0 ^ 2 + s 1 ^ 2) ^ 2,
         s 1 ^ 2 / (s 0 ^ 2 + s 1 ^ 2) ^ 2,
         s 0 * s 1 / (s 0 ^ 2 + s 1 ^ 2) ^ 2] := rfl

@[simp] theorem dynP3_0 (v : ℝ) (s : EuclideanSpace ℝ (Fin 6)) (u : ℝ) :
    dynP3 v s u 0 = v * Real.cos (s 2) := rfl
@[simp] theorem dynP3_1 (v : ℝ) (s : EuclideanSpace ℝ (Fin 6)) (u : ℝ) :
    dynP3 v s u 1 = v * Real.sin (s 2) := rfl
@[simp] theorem dynP3_2 (v : ℝ) (s : EuclideanSpace ℝ (Fin 6)) (u : ℝ) :
    dynP3 v s u 2 = u / v := rfl
@[simp] theorem dynP3_3 (v : ℝ) (s : EuclideanSpace ℝ (Fin 6)) (u : ℝ) :
    dynP3 v s u 3 = s 0 ^ 2 / (s 0 ^ 2 + s 1 ^ 2) ^ 2 := rfl
@[simp] theorem dynP3_4 (v : ℝ) (s : EuclideanSpace ℝ (Fin 6)) (u : ℝ) :
    dynP3 v s u 4 = s 1 ^ 2 / (s 0 ^ 2 + s 1 ^ 2) ^ 2 := rfl
@[simp] theorem dynP3_5 (v : ℝ) (s : EuclideanSpace ℝ (Fin 6)) (u : ℝ) :
    dynP3 v s u 5 = s 0 * s 1 / (s 0 ^ 2 + s 1 ^ 2) ^ 2 := rfl

/-- Mayer objective `z3 ^ 2 - z1 * z2` (equal to `-σ⁴ det F`). -/
def mayerObjective (z1 z2 z3 : ℝ) : ℝ :=
  z3 ^ 2 - z1 * z2

/-- Definitional unfolding of `mayerObjective`. -/
theorem mayerObjective_def (z1 z2 z3 : ℝ) :
    mayerObjective z1 z2 z3 = z3 ^ 2 - z1 * z2 := rfl

/-- Terminal Mayer cost evaluated on a `(P1)` state trajectory. -/
def mayerObjectiveP1 (tf : ℝ) (st : Fin 5 → W12Interval tf) : ℝ :=
  if htf : 0 < tf then
    mayerObjective (w12VecRep htf st tf 2) (w12VecRep htf st tf 3) (w12VecRep htf st tf 4)
  else 0

@[simp]
theorem mayerObjectiveP1_of_pos {tf : ℝ} (htf : 0 < tf) (st : Fin 5 → W12Interval tf) :
    mayerObjectiveP1 tf st =
      mayerObjective (w12VecRep htf st tf 2) (w12VecRep htf st tf 3)
        (w12VecRep htf st tf 4) :=
  dite_eq_left htf

@[simp]
theorem mayerObjectiveP1_of_nonpos {tf : ℝ} (htf : ¬ 0 < tf) (st : Fin 5 → W12Interval tf) :
    mayerObjectiveP1 tf st = 0 :=
  dite_eq_right htf

/-- Terminal Mayer cost evaluated on a `(P2)` or `(P3)` state trajectory. -/
def mayerObjectiveP3 (tf : ℝ) (s : Fin 6 → W12Interval tf) : ℝ :=
  if htf : 0 < tf then
    mayerObjective (w12VecRep htf s tf 3) (w12VecRep htf s tf 4) (w12VecRep htf s tf 5)
  else 0

@[simp]
theorem mayerObjectiveP3_of_pos {tf : ℝ} (htf : 0 < tf) (s : Fin 6 → W12Interval tf) :
    mayerObjectiveP3 tf s =
      mayerObjective (w12VecRep htf s tf 3) (w12VecRep htf s tf 4) (w12VecRep htf s tf 5) :=
  dite_eq_left htf

@[simp]
theorem mayerObjectiveP3_of_nonpos {tf : ℝ} (htf : ¬ 0 < tf) (s : Fin 6 → W12Interval tf) :
    mayerObjectiveP3 tf s = 0 :=
  dite_eq_right htf

/-- Admissibility for Problem `(P1)`: `(st, θ) ∈ W^{1,2}(0, tf)^5 × L²([0, tf])` with `0 < tf`,
`0 < v`, initial state `(x0, y0, 0, 0, 0)`, non-collision on `[0, tf]`, and the `(P1)` ODE
almost everywhere. -/
def IsAdmissibleP1 (tf v x0 y0 : ℝ) (st : Fin 5 → W12Interval tf) (θ : L2Interval tf) : Prop :=
  ∃ htf : 0 < tf,
    0 < v ∧
    w12VecRep htf st 0 = !₂[x0, y0, 0, 0, 0] ∧
    (∀ t ∈ Icc 0 tf, w12VecRep htf st t 0 ^ 2 + w12VecRep htf st t 1 ^ 2 ≠ 0) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 tf),
      HasDerivAt (w12VecRep htf st) (dynP1 v (w12VecRep htf st t) (θ t)) t

/-- Definitional unfolding of `IsAdmissibleP1`. -/
theorem isAdmissibleP1_def (tf v x0 y0 : ℝ) (st : Fin 5 → W12Interval tf)
    (θ : L2Interval tf) :
    IsAdmissibleP1 tf v x0 y0 st θ =
      (∃ htf : 0 < tf,
        0 < v ∧
        w12VecRep htf st 0 = !₂[x0, y0, 0, 0, 0] ∧
        (∀ t ∈ Icc 0 tf, w12VecRep htf st t 0 ^ 2 + w12VecRep htf st t 1 ^ 2 ≠ 0) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 tf),
          HasDerivAt (w12VecRep htf st) (dynP1 v (w12VecRep htf st t) (θ t)) t) := rfl

@[simp, grind =]
theorem isAdmissibleP1_iff (tf v x0 y0 : ℝ) (st : Fin 5 → W12Interval tf)
    (θ : L2Interval tf) :
    IsAdmissibleP1 tf v x0 y0 st θ ↔
      ∃ htf : 0 < tf,
        0 < v ∧
        w12VecRep htf st 0 = !₂[x0, y0, 0, 0, 0] ∧
        (∀ t ∈ Icc 0 tf, w12VecRep htf st t 0 ^ 2 + w12VecRep htf st t 1 ^ 2 ≠ 0) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 tf),
          HasDerivAt (w12VecRep htf st) (dynP1 v (w12VecRep htf st t) (θ t)) t := Iff.rfl

/-- Weak-gradient characterization of `IsAdmissibleP1`. -/
theorem isAdmissibleP1_iff_gradient (tf v x0 y0 : ℝ) (st : Fin 5 → W12Interval tf)
    (θ : L2Interval tf) :
    IsAdmissibleP1 tf v x0 y0 st θ ↔
      ∃ htf : 0 < tf,
        0 < v ∧
        w12VecRep htf st 0 = !₂[x0, y0, 0, 0, 0] ∧
        (∀ t ∈ Icc 0 tf, w12VecRep htf st t 0 ^ 2 + w12VecRep htf st t 1 ^ 2 ≠ 0) ∧
        ∀ i : Fin 5, (TauCeti.W1p.gradient (st i) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 tf)]
          fun t ↦ dynP1 v (w12VecRep htf st t) (θ t) i := by
  refine exists_congr fun htf ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  have hd : ∀ᵐ t ∂volume.restrict (Ioo 0 tf),
      HasDerivAt (w12VecRep htf st) (WithLp.toLp 2 fun i ↦ TauCeti.W1p.gradient (st i) t) t :=
    ae_mono (le_of_eq restrict_Ioo_eq_restrict_Icc) (w12VecRep_ae_hasDerivAt htf st)
  constructor
  · intro hode i
    have hode' : ∀ᵐ t ∂volume.restrict (Ioo 0 tf),
        HasDerivAt (w12VecRep htf st) (dynP1 v (w12VecRep htf st t) (θ t)) t :=
      ae_mono (le_of_eq restrict_Ioo_eq_restrict_Icc) hode
    filter_upwards [hd, hode'] with t hdt hode_t
    exact congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z i) (hdt.unique hode_t)
  · intro hgrad
    refine ae_mono (le_of_eq restrict_Ioo_eq_restrict_Icc.symm) ?_
    filter_upwards [hd, ae_all_iff.mpr hgrad] with t hdt ht
    refine hdt.congr_deriv ?_
    ext i
    exact ht i

/-- Integrability of the `(P1)` dynamics vector field along any non-colliding `W^{1,2}` state
trajectory and `L²` course control on `[0, tf]`. -/
theorem integrableOn_dynP1 {tf : ℝ} (htf : 0 < tf) (v : ℝ)
    (st : Fin 5 → W12Interval tf) (θ : L2Interval tf)
    (hnc : ∀ t ∈ Icc 0 tf, w12VecRep htf st t 0 ^ 2 + w12VecRep htf st t 1 ^ 2 ≠ 0) :
    IntegrableOn (fun t ↦ dynP1 v (w12VecRep htf st t) (θ t)) (Icc 0 tf) := by
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 tf)) := ⟨by simp⟩
  have hrep := w12VecRep_continuousOn htf st
  have hx : ContinuousOn (fun t ↦ w12VecRep htf st t 0) (Icc 0 tf) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).continuous.comp_continuousOn hrep
  have hy : ContinuousOn (fun t ↦ w12VecRep htf st t 1) (Icc 0 tf) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)).continuous.comp_continuousOn hrep
  have hden : ContinuousOn
      (fun t ↦ (w12VecRep htf st t 0 ^ 2 + w12VecRep htf st t 1 ^ 2) ^ 2) (Icc 0 tf) :=
    ((hx.pow 2).add (hy.pow 2)).pow 2
  have hden_ne : ∀ t ∈ Icc 0 tf,
      (w12VecRep htf st t 0 ^ 2 + w12VecRep htf st t 1 ^ 2) ^ 2 ≠ 0 :=
    fun t ht ↦ pow_ne_zero 2 (hnc t ht)
  rw [IntegrableOn, integrable_piLp_iff]
  intro i
  fin_cases i
  · refine Integrable.const_mul ?_ v
    have hmeas : AEStronglyMeasurable (fun t ↦ Real.cos (θ t)) (volume.restrict (Icc 0 tf)) :=
      Real.continuous_cos.comp_aestronglyMeasurable (Lp.aestronglyMeasurable θ)
    exact Integrable.mono' (integrable_const (1 : ℝ))
      hmeas (Eventually.of_forall fun t ↦ Real.abs_cos_le_one _)
  · refine Integrable.const_mul ?_ v
    have hmeas : AEStronglyMeasurable (fun t ↦ Real.sin (θ t)) (volume.restrict (Icc 0 tf)) :=
      Real.continuous_sin.comp_aestronglyMeasurable (Lp.aestronglyMeasurable θ)
    exact Integrable.mono' (integrable_const (1 : ℝ))
      hmeas (Eventually.of_forall fun t ↦ Real.abs_sin_le_one _)
  · exact ((hx.pow 2).div hden hden_ne).integrableOn_Icc
  · exact ((hy.pow 2).div hden hden_ne).integrableOn_Icc
  · exact ((hx.mul hy).div hden hden_ne).integrableOn_Icc

/-- Integral characterization of `IsAdmissibleP1`. -/
theorem isAdmissibleP1_iff_integral (tf v x0 y0 : ℝ) (st : Fin 5 → W12Interval tf)
    (θ : L2Interval tf) :
    IsAdmissibleP1 tf v x0 y0 st θ ↔
      ∃ htf : 0 < tf,
        0 < v ∧
        w12VecRep htf st 0 = !₂[x0, y0, 0, 0, 0] ∧
        (∀ t ∈ Icc 0 tf, w12VecRep htf st t 0 ^ 2 + w12VecRep htf st t 1 ^ 2 ≠ 0) ∧
        ∀ t ∈ Icc 0 tf,
          w12VecRep htf st t = !₂[x0, y0, 0, 0, 0] +
            ∫ τ in (0 : ℝ)..t, dynP1 v (w12VecRep htf st τ) (θ τ) := by
  refine exists_congr fun htf ↦ and_congr_right fun _ ↦ and_congr_right fun h0 ↦
    and_congr_right fun hnc ↦ ?_
  have hint := integrableOn_dynP1 htf v st θ hnc
  have hac := w12VecRep_absolutelyContinuousOnInterval_vec htf st
  have heq := ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    htf.le hint (x := w12VecRep htf st)
  rw [h0] at heq
  exact ⟨fun hode ↦ heq.mp ⟨hac, hode⟩, fun hsol ↦ (heq.mpr hsol).2⟩

/-- Optimality for Problem `(P1)`: admissible and minimizing `mayerObjective`. -/
def IsOptimalP1 (tf v x0 y0 : ℝ) (st : Fin 5 → W12Interval tf) (θ : L2Interval tf) : Prop :=
  IsAdmissibleP1 tf v x0 y0 st θ ∧
    ∀ st' θ', IsAdmissibleP1 tf v x0 y0 st' θ' →
      mayerObjectiveP1 tf st ≤ mayerObjectiveP1 tf st'

/-- Definitional unfolding of `IsOptimalP1`. -/
theorem isOptimalP1_def (tf v x0 y0 : ℝ) (st : Fin 5 → W12Interval tf) (θ : L2Interval tf) :
    IsOptimalP1 tf v x0 y0 st θ =
      (IsAdmissibleP1 tf v x0 y0 st θ ∧
        ∀ st' θ', IsAdmissibleP1 tf v x0 y0 st' θ' →
          mayerObjectiveP1 tf st ≤ mayerObjectiveP1 tf st') := rfl

@[simp, grind =]
theorem isOptimalP1_iff (tf v x0 y0 : ℝ) (st : Fin 5 → W12Interval tf) (θ : L2Interval tf) :
    IsOptimalP1 tf v x0 y0 st θ ↔
      IsAdmissibleP1 tf v x0 y0 st θ ∧
        ∀ st' θ', IsAdmissibleP1 tf v x0 y0 st' θ' →
          mayerObjectiveP1 tf st ≤ mayerObjectiveP1 tf st' := Iff.rfl

/-- Admissibility for Problem `(P2)`: `(s, u) ∈ W^{1,2}(0, tf)^6 × L^∞([0, tf])` with `0 < tf`,
`0 < v`, initial state `(x0, y0, θ0, 0, 0, 0)`, non-collision on `[0, tf]`, and the `(P2)/(P3)`
ODE almost everywhere. -/
def IsAdmissibleP2 (tf v x0 y0 θ0 : ℝ) (s : Fin 6 → W12Interval tf)
    (u : LinfInterval tf) : Prop :=
  ∃ htf : 0 < tf,
    0 < v ∧
    w12VecRep htf s 0 = !₂[x0, y0, θ0, 0, 0, 0] ∧
    (∀ t ∈ Icc 0 tf, w12VecRep htf s t 0 ^ 2 + w12VecRep htf s t 1 ^ 2 ≠ 0) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 tf),
      HasDerivAt (w12VecRep htf s) (dynP3 v (w12VecRep htf s t) (u t)) t

/-- Definitional unfolding of `IsAdmissibleP2`. -/
theorem isAdmissibleP2_def (tf v x0 y0 θ0 : ℝ) (s : Fin 6 → W12Interval tf)
    (u : LinfInterval tf) :
    IsAdmissibleP2 tf v x0 y0 θ0 s u =
      (∃ htf : 0 < tf,
        0 < v ∧
        w12VecRep htf s 0 = !₂[x0, y0, θ0, 0, 0, 0] ∧
        (∀ t ∈ Icc 0 tf, w12VecRep htf s t 0 ^ 2 + w12VecRep htf s t 1 ^ 2 ≠ 0) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 tf),
          HasDerivAt (w12VecRep htf s) (dynP3 v (w12VecRep htf s t) (u t)) t) := rfl

@[simp, grind =]
theorem isAdmissibleP2_iff (tf v x0 y0 θ0 : ℝ) (s : Fin 6 → W12Interval tf)
    (u : LinfInterval tf) :
    IsAdmissibleP2 tf v x0 y0 θ0 s u ↔
      ∃ htf : 0 < tf,
        0 < v ∧
        w12VecRep htf s 0 = !₂[x0, y0, θ0, 0, 0, 0] ∧
        (∀ t ∈ Icc 0 tf, w12VecRep htf s t 0 ^ 2 + w12VecRep htf s t 1 ^ 2 ≠ 0) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 tf),
          HasDerivAt (w12VecRep htf s) (dynP3 v (w12VecRep htf s t) (u t)) t := Iff.rfl

/-- Optimality for Problem `(P2)`. -/
def IsOptimalP2 (tf v x0 y0 θ0 : ℝ) (s : Fin 6 → W12Interval tf)
    (u : LinfInterval tf) : Prop :=
  IsAdmissibleP2 tf v x0 y0 θ0 s u ∧
    ∀ s' u', IsAdmissibleP2 tf v x0 y0 θ0 s' u' →
      mayerObjectiveP3 tf s ≤ mayerObjectiveP3 tf s'

/-- Definitional unfolding of `IsOptimalP2`. -/
theorem isOptimalP2_def (tf v x0 y0 θ0 : ℝ) (s : Fin 6 → W12Interval tf)
    (u : LinfInterval tf) :
    IsOptimalP2 tf v x0 y0 θ0 s u =
      (IsAdmissibleP2 tf v x0 y0 θ0 s u ∧
        ∀ s' u', IsAdmissibleP2 tf v x0 y0 θ0 s' u' →
          mayerObjectiveP3 tf s ≤ mayerObjectiveP3 tf s') := rfl

@[simp, grind =]
theorem isOptimalP2_iff (tf v x0 y0 θ0 : ℝ) (s : Fin 6 → W12Interval tf)
    (u : LinfInterval tf) :
    IsOptimalP2 tf v x0 y0 θ0 s u ↔
      IsAdmissibleP2 tf v x0 y0 θ0 s u ∧
        ∀ s' u', IsAdmissibleP2 tf v x0 y0 θ0 s' u' →
          mayerObjectiveP3 tf s ≤ mayerObjectiveP3 tf s' := Iff.rfl

/-- Admissibility for Problem `(P3)`: `(P2)` admissibility together with `0 ≤ a` and the control
curvature bound `|u t| ≤ v * a` a.e. on `[0, tf]`. -/
def IsAdmissibleP3 (tf v x0 y0 θ0 a : ℝ) (s : Fin 6 → W12Interval tf)
    (u : LinfInterval tf) : Prop :=
  IsAdmissibleP2 tf v x0 y0 θ0 s u ∧
    0 ≤ a ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 tf), |u t| ≤ v * a

/-- Definitional unfolding of `IsAdmissibleP3`. -/
theorem isAdmissibleP3_def (tf v x0 y0 θ0 a : ℝ) (s : Fin 6 → W12Interval tf)
    (u : LinfInterval tf) :
    IsAdmissibleP3 tf v x0 y0 θ0 a s u =
      (IsAdmissibleP2 tf v x0 y0 θ0 s u ∧
        0 ≤ a ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 tf), |u t| ≤ v * a) := rfl

@[simp, grind =]
theorem isAdmissibleP3_iff (tf v x0 y0 θ0 a : ℝ) (s : Fin 6 → W12Interval tf)
    (u : LinfInterval tf) :
    IsAdmissibleP3 tf v x0 y0 θ0 a s u ↔
      IsAdmissibleP2 tf v x0 y0 θ0 s u ∧
        0 ≤ a ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 tf), |u t| ≤ v * a := Iff.rfl

/-- Optimality for Problem `(P3)`. -/
def IsOptimalP3 (tf v x0 y0 θ0 a : ℝ) (s : Fin 6 → W12Interval tf)
    (u : LinfInterval tf) : Prop :=
  IsAdmissibleP3 tf v x0 y0 θ0 a s u ∧
    ∀ s' u', IsAdmissibleP3 tf v x0 y0 θ0 a s' u' →
      mayerObjectiveP3 tf s ≤ mayerObjectiveP3 tf s'

/-- Definitional unfolding of `IsOptimalP3`. -/
theorem isOptimalP3_def (tf v x0 y0 θ0 a : ℝ) (s : Fin 6 → W12Interval tf)
    (u : LinfInterval tf) :
    IsOptimalP3 tf v x0 y0 θ0 a s u =
      (IsAdmissibleP3 tf v x0 y0 θ0 a s u ∧
        ∀ s' u', IsAdmissibleP3 tf v x0 y0 θ0 a s' u' →
          mayerObjectiveP3 tf s ≤ mayerObjectiveP3 tf s') := rfl

@[simp, grind =]
theorem isOptimalP3_iff (tf v x0 y0 θ0 a : ℝ) (s : Fin 6 → W12Interval tf)
    (u : LinfInterval tf) :
    IsOptimalP3 tf v x0 y0 θ0 a s u ↔
      IsAdmissibleP3 tf v x0 y0 θ0 a s u ∧
        ∀ s' u', IsAdmissibleP3 tf v x0 y0 θ0 a s' u' →
          mayerObjectiveP3 tf s ≤ mayerObjectiveP3 tf s' := Iff.rfl

/-- Every `(P3)`-admissible pair is `(P2)`-admissible. -/
theorem isAdmissibleP2_of_isAdmissibleP3 {tf v x0 y0 θ0 a : ℝ} {s : Fin 6 → W12Interval tf}
    {u : LinfInterval tf} (h : IsAdmissibleP3 tf v x0 y0 θ0 a s u) :
    IsAdmissibleP2 tf v x0 y0 θ0 s u := h.1

/-- Every `(P2)`-admissible pair projects to a `(P1)`-admissible pair with identical trajectory
components `(x, y, z1, z2, z3)` and identical terminal Mayer objective. -/
theorem isAdmissibleP1_of_isAdmissibleP2 {tf v x0 y0 θ0 : ℝ} {s : Fin 6 → W12Interval tf}
    {u : LinfInterval tf} (h : IsAdmissibleP2 tf v x0 y0 θ0 s u) :
    ∃ (st : Fin 5 → W12Interval tf) (θ : L2Interval tf),
      IsAdmissibleP1 tf v x0 y0 st θ ∧
      mayerObjectiveP1 tf st = mayerObjectiveP3 tf s ∧
      ∀ t, w12VecRep h.1 st t =
        !₂[w12VecRep h.1 s t 0, w12VecRep h.1 s t 1,
           w12VecRep h.1 s t 3, w12VecRep h.1 s t 4, w12VecRep h.1 s t 5] := by
  obtain ⟨htf, hv, h0, hnc, hode⟩ := h
  let st : Fin 5 → W12Interval tf := ![s 0, s 1, s 3, s 4, s 5]
  have hθ_cont : ContinuousOn (fun t ↦ w12VecRep htf s t 2) (Icc 0 tf) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 6)).continuous.comp_continuousOn
      (w12VecRep_continuousOn htf s)
  have hθ_memLp : MemLp (fun t ↦ w12VecRep htf s t 2) 2 (volume.restrict (Icc 0 tf)) :=
    hθ_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc Subset.rfl 2
  let θ : L2Interval tf := hθ_memLp.toLp (fun t ↦ w12VecRep htf s t 2)
  have hrep_eq : ∀ t, w12VecRep htf st t =
      !₂[w12VecRep htf s t 0, w12VecRep htf s t 1,
         w12VecRep htf s t 3, w12VecRep htf s t 4, w12VecRep htf s t 5] := fun t ↦ by
    ext i; fin_cases i <;> rfl
  refine ⟨st, θ, ⟨htf, hv, ?_, fun t ht ↦ by simpa [hrep_eq t] using hnc t ht, ?_⟩, ?_, hrep_eq⟩
  · rw [hrep_eq 0]; ext i
    have hi := fun j ↦ congrArg (fun z : EuclideanSpace ℝ (Fin 6) ↦ z j) h0
    fin_cases i <;> first | exact hi 0 | exact hi 1 | exact hi 3 | exact hi 4 | exact hi 5
  · filter_upwards [hode, hθ_memLp.coeFn_toLp] with t ht hθt
    rw [hasDerivAt_euclideanSpace_iff] at ht ⊢
    intro i
    have hcomp : ∀ j : Fin 5,
        (fun r ↦ w12VecRep htf st r j) =
          fun r ↦ w12VecRep htf s r (![0, 1, 3, 4, 5] j) := fun j ↦ by
      ext r; fin_cases j <;> rfl
    rw [hcomp i]
    have hθ_eq : TauCeti.W1p.intervalRepresentativeL htf (s 2) (projIcc 0 tf htf.le t) = θ t :=
      hθt.symm
    fin_cases i
    · simpa [hθ_eq] using ht 0
    · simpa [hθ_eq] using ht 1
    · simpa [hrep_eq t] using ht 3
    · simpa [hrep_eq t] using ht 4
    · simpa [hrep_eq t] using ht 5
  · simp [mayerObjectiveP1_of_pos htf, mayerObjectiveP3_of_pos htf, hrep_eq tf]

/-- Equivalence between the Fisher information matrix of a `(P1)`-admissible trajectory and its
auxiliary state variables `(z1, z2, z3)`. -/
theorem det_fisherMatrix_eq_aux {tf v x0 y0 σ : ℝ} {st : Fin 5 → W12Interval tf}
    {θ : L2Interval tf} (h : IsAdmissibleP1 tf v x0 y0 st θ) :
    let rep := w12VecRep h.1 st
    let x := fun t ↦ rep t 0
    let y := fun t ↦ rep t 1
    fisherMatrix tf σ x y 0 0 = (σ ^ 2)⁻¹ * rep tf 3 ∧
      fisherMatrix tf σ x y 1 1 = (σ ^ 2)⁻¹ * rep tf 2 ∧
      fisherMatrix tf σ x y 0 1 = -((σ ^ 2)⁻¹ * rep tf 4) ∧
      fisherMatrix tf σ x y 1 0 = -((σ ^ 2)⁻¹ * rep tf 4) ∧
      (fisherMatrix tf σ x y).det =
        (σ ^ 4)⁻¹ * (rep tf 2 * rep tf 3 - rep tf 4 ^ 2) ∧
      (σ ≠ 0 → σ ^ 4 * (fisherMatrix tf σ x y).det =
        -mayerObjective (rep tf 2) (rep tf 3) (rep tf 4)) := by
  obtain ⟨htf, -, h0, -, hode⟩ := h
  set rep := w12VecRep htf st
  set x := fun t ↦ rep t 0
  set y := fun t ↦ rep t 1
  have hgrad := ((isAdmissibleP1_iff_gradient tf v x0 y0 st θ).mp ⟨htf, ‹_›, h0, ‹_›, hode⟩).2.2.2.2
  have hz_int : ∀ (i : Fin 5) (f : ℝ → ℝ), rep 0 i = 0 →
      (∀ t, dynP1 v (rep t) (θ t) i = f t) →
      rep tf i = ∫ t in (0 : ℝ)..tf, f t := fun i f h0i hf ↦ by
    rw [w12VecRep_eq_add_intervalIntegral htf st i (right_mem_Icc.mpr htf.le), h0i, zero_add,
      intervalIntegral.integral_of_le htf.le, intervalIntegral.integral_of_le htf.le,
      restrict_Ioc_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hgrad i] with t ht
    exact ht.trans (hf t)
  have hz1 : rep tf 2 = ∫ t in (0 : ℝ)..tf, fisherIntegrand22 x y t :=
    hz_int 2 _ (by simpa [rep] using congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z 2) h0)
      fun t ↦ by simp [rep, x, y, fisherIntegrand22_def]
  have hz2 : rep tf 3 = ∫ t in (0 : ℝ)..tf, fisherIntegrand11 x y t :=
    hz_int 3 _ (by simpa [rep] using congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z 3) h0)
      fun t ↦ by simp [rep, x, y, fisherIntegrand11_def]
  have hz3 : rep tf 4 = ∫ t in (0 : ℝ)..tf, -fisherIntegrand12 x y t :=
    hz_int 4 _ (by simpa [rep] using congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z 4) h0)
      fun t ↦ by simp [rep, x, y, fisherIntegrand12_def, neg_div]
  have hz3' : ∫ t in (0 : ℝ)..tf, fisherIntegrand12 x y t = -rep tf 4 := by
    rw [hz3, intervalIntegral.integral_neg, neg_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun hσ ↦ ?_⟩
  · change fisherMatrix tf σ x y 0 0 = _; simp [fisherMatrix_00, hz2]
  · change fisherMatrix tf σ x y 1 1 = _; simp [fisherMatrix_11, hz1]
  · change fisherMatrix tf σ x y 0 1 = _; simp [fisherMatrix_01, hz3']
  · change fisherMatrix tf σ x y 1 0 = _; simp [fisherMatrix_10, hz3']
  · change (fisherMatrix tf σ x y).det = _; rw [det_fisherMatrix_eq, ← hz1, ← hz2, hz3']; ring
  · change σ ^ 4 * (fisherMatrix tf σ x y).det = _
    rw [det_fisherMatrix_eq, ← hz1, ← hz2, hz3']
    have hσ4 : σ ^ 4 ≠ 0 := pow_ne_zero 4 hσ
    simp only [mayerObjective]
    field_simp [hσ4]
    ring

/-- Fisher information matrix determinant identity for `(P2)`-admissible pairs. -/
theorem det_fisherMatrix_eq_P2 {tf v x0 y0 θ0 σ : ℝ} {s : Fin 6 → W12Interval tf}
    {u : LinfInterval tf} (h : IsAdmissibleP2 tf v x0 y0 θ0 s u) :
    let rep := w12VecRep h.1 s
    let x := fun t ↦ rep t 0
    let y := fun t ↦ rep t 1
    fisherMatrix tf σ x y 0 0 = (σ ^ 2)⁻¹ * rep tf 4 ∧
      fisherMatrix tf σ x y 1 1 = (σ ^ 2)⁻¹ * rep tf 3 ∧
      fisherMatrix tf σ x y 0 1 = -((σ ^ 2)⁻¹ * rep tf 5) ∧
      fisherMatrix tf σ x y 1 0 = -((σ ^ 2)⁻¹ * rep tf 5) ∧
      (fisherMatrix tf σ x y).det =
        (σ ^ 4)⁻¹ * (rep tf 3 * rep tf 4 - rep tf 5 ^ 2) ∧
      (σ ≠ 0 → σ ^ 4 * (fisherMatrix tf σ x y).det =
        -mayerObjective (rep tf 3) (rep tf 4) (rep tf 5)) := by
  obtain ⟨st, θ, hp1, -, hrep⟩ := isAdmissibleP1_of_isAdmissibleP2 h
  have haux := det_fisherMatrix_eq_aux (σ := σ) hp1
  have hx : (fun t ↦ w12VecRep hp1.1 st t 0) = fun t ↦ w12VecRep h.1 s t 0 := by
    ext t; simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z 0) (hrep t)
  have hy : (fun t ↦ w12VecRep hp1.1 st t 1) = fun t ↦ w12VecRep h.1 s t 1 := by
    ext t; simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z 1) (hrep t)
  have hz1 : w12VecRep hp1.1 st tf 2 = w12VecRep h.1 s tf 3 := by
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z 2) (hrep tf)
  have hz2 : w12VecRep hp1.1 st tf 3 = w12VecRep h.1 s tf 4 := by
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z 3) (hrep tf)
  have hz3 : w12VecRep hp1.1 st tf 4 = w12VecRep h.1 s tf 5 := by
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z 4) (hrep tf)
  simpa only [hx, hy, hz1, hz2, hz3] using haux

/-- Fisher information matrix determinant identity for `(P3)`-admissible pairs. -/
theorem det_fisherMatrix_eq_P3 {tf v x0 y0 θ0 a σ : ℝ} {s : Fin 6 → W12Interval tf}
    {u : LinfInterval tf} (h : IsAdmissibleP3 tf v x0 y0 θ0 a s u) :
    let rep := w12VecRep h.1.1 s
    let x := fun t ↦ rep t 0
    let y := fun t ↦ rep t 1
    fisherMatrix tf σ x y 0 0 = (σ ^ 2)⁻¹ * rep tf 4 ∧
      fisherMatrix tf σ x y 1 1 = (σ ^ 2)⁻¹ * rep tf 3 ∧
      fisherMatrix tf σ x y 0 1 = -((σ ^ 2)⁻¹ * rep tf 5) ∧
      fisherMatrix tf σ x y 1 0 = -((σ ^ 2)⁻¹ * rep tf 5) ∧
      (fisherMatrix tf σ x y).det =
        (σ ^ 4)⁻¹ * (rep tf 3 * rep tf 4 - rep tf 5 ^ 2) ∧
      (σ ≠ 0 → σ ^ 4 * (fisherMatrix tf σ x y).det =
        -mayerObjective (rep tf 3) (rep tf 4) (rep tf 5)) :=
  det_fisherMatrix_eq_P2 (isAdmissibleP2_of_isAdmissibleP3 h)

/-- Optimality for Problem `(P1)` is equivalent to maximizing the determinant of the Fisher
information matrix over all `(P1)`-admissible trajectories. -/
theorem isOptimalP1_iff_max_det_fisherMatrix {tf v x0 y0 σ : ℝ} (hσ : σ ≠ 0)
    (st : Fin 5 → W12Interval tf) (θ : L2Interval tf) :
    IsOptimalP1 tf v x0 y0 st θ ↔
      ∃ h : IsAdmissibleP1 tf v x0 y0 st θ,
        ∀ (st' : Fin 5 → W12Interval tf) (θ' : L2Interval tf)
          (h' : IsAdmissibleP1 tf v x0 y0 st' θ'),
          (fisherMatrix tf σ (fun t ↦ w12VecRep h'.1 st' t 0)
              (fun t ↦ w12VecRep h'.1 st' t 1)).det ≤
            (fisherMatrix tf σ (fun t ↦ w12VecRep h.1 st t 0)
              (fun t ↦ w12VecRep h.1 st t 1)).det := by
  have hσ4 : 0 < σ ^ 4 := by have := sq_pos_of_ne_zero hσ; positivity
  refine ⟨fun ⟨h, hopt⟩ ↦ ⟨h, fun st' θ' h' ↦ ?_⟩, fun ⟨h, hmax⟩ ↦ ⟨h, fun st' θ' h' ↦ ?_⟩⟩
  · have hd := (det_fisherMatrix_eq_aux (σ := σ) h).2.2.2.2.2 hσ
    have hd' := (det_fisherMatrix_eq_aux (σ := σ) h').2.2.2.2.2 hσ
    have hle := hopt st' θ' h'
    rw [mayerObjectiveP1_of_pos h.1, mayerObjectiveP1_of_pos h'.1] at hle
    nlinarith
  · have hd := (det_fisherMatrix_eq_aux (σ := σ) h).2.2.2.2.2 hσ
    have hd' := (det_fisherMatrix_eq_aux (σ := σ) h').2.2.2.2.2 hσ
    have hle := hmax st' θ' h'
    rw [mayerObjectiveP1_of_pos h.1, mayerObjectiveP1_of_pos h'.1]
    nlinarith

/-- Optimality for Problem `(P3)` is equivalent to maximizing the determinant of the Fisher
information matrix over all `(P3)`-admissible trajectories. -/
theorem isOptimalP3_iff_max_det_fisherMatrix {tf v x0 y0 θ0 a σ : ℝ} (hσ : σ ≠ 0)
    (s : Fin 6 → W12Interval tf) (u : LinfInterval tf) :
    IsOptimalP3 tf v x0 y0 θ0 a s u ↔
      ∃ h : IsAdmissibleP3 tf v x0 y0 θ0 a s u,
        ∀ (s' : Fin 6 → W12Interval tf) (u' : LinfInterval tf)
          (h' : IsAdmissibleP3 tf v x0 y0 θ0 a s' u'),
          (fisherMatrix tf σ (fun t ↦ w12VecRep h'.1.1 s' t 0)
              (fun t ↦ w12VecRep h'.1.1 s' t 1)).det ≤
            (fisherMatrix tf σ (fun t ↦ w12VecRep h.1.1 s t 0)
              (fun t ↦ w12VecRep h.1.1 s t 1)).det := by
  have hσ4 : 0 < σ ^ 4 := by have := sq_pos_of_ne_zero hσ; positivity
  refine ⟨fun ⟨h, hopt⟩ ↦ ⟨h, fun s' u' h' ↦ ?_⟩, fun ⟨h, hmax⟩ ↦ ⟨h, fun s' u' h' ↦ ?_⟩⟩
  · have hd := (det_fisherMatrix_eq_P3 (σ := σ) h).2.2.2.2.2 hσ
    have hd' := (det_fisherMatrix_eq_P3 (σ := σ) h').2.2.2.2.2 hσ
    have hle := hopt s' u' h'
    rw [mayerObjectiveP3_of_pos h.1.1, mayerObjectiveP3_of_pos h'.1.1] at hle
    nlinarith
  · have hd := (det_fisherMatrix_eq_P3 (σ := σ) h).2.2.2.2.2 hσ
    have hd' := (det_fisherMatrix_eq_P3 (σ := σ) h').2.2.2.2.2 hσ
    have hle := hmax s' u' h'
    rw [mayerObjectiveP3_of_pos h.1.1, mayerObjectiveP3_of_pos h'.1.1]
    nlinarith

private lemma euclid2_norm_eq (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ = √(a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp

/-- Whenever the maximum travel distance `v * tf` is strictly smaller than the initial range
`√(x0 ^ 2 + y0 ^ 2)`, the Mayer objective of Problem `(P1)` is bounded below over all
`(P1)`-admissible trajectories. -/
theorem bddBelow_mayerObjectiveP1_of_lt_initial_range {tf v x0 y0 : ℝ}
    (htf : 0 < tf) (hv : 0 < v) (hr : v * tf < √(x0 ^ 2 + y0 ^ 2)) :
    BddBelow {r : ℝ | ∃ st θ, IsAdmissibleP1 tf v x0 y0 st θ ∧ r = mayerObjectiveP1 tf st} := by
  set m : ℝ := √(x0 ^ 2 + y0 ^ 2) - v * tf
  have hm : 0 < m := sub_pos.mpr hr
  refine ⟨-(tf / m ^ 2) ^ 2, ?_⟩
  rintro r ⟨st, θ, hst, rfl⟩
  obtain ⟨_, _, _, hnc, hsol⟩ := (isAdmissibleP1_iff_integral tf v x0 y0 st θ).mp hst
  set rep := w12VecRep htf st
  have hdyn_int := integrableOn_dynP1 htf v st θ hnc
  let vel : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun τ ↦ !₂[v * Real.cos (θ τ), v * Real.sin (θ τ)]
  have hvel_int : IntegrableOn vel (Icc 0 tf) := by
    rw [IntegrableOn, integrable_piLp_iff]; intro i; fin_cases i
    · simpa [vel, IntegrableOn] using
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).integrable_comp hdyn_int
    · simpa [vel, IntegrableOn] using
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)).integrable_comp hdyn_int
  have hvel_norm : ∀ τ, ‖vel τ‖ ≤ v := fun τ ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) hv.le, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [vel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_pow]
    nlinarith [Real.sin_sq_add_cos_sq (θ τ)]
  have hrange : ∀ t ∈ Icc 0 tf, m ^ 2 ≤ rep t 0 ^ 2 + rep t 1 ^ 2 := by
    intro t ht
    have hint_vel : IntervalIntegrable vel volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hvel_int.mono_set (Icc_subset_Icc_right ht.2))
    have hint_dyn : IntervalIntegrable (fun τ ↦ dynP1 v (rep τ) (θ τ)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hdyn_int.mono_set (Icc_subset_Icc_right ht.2))
    have hdiff_eq : (!₂[rep t 0, rep t 1] : EuclideanSpace ℝ (Fin 2)) - !₂[x0, y0] =
        ∫ τ in (0 : ℝ)..t, vel τ := by
      ext i
      have hpv := ContinuousLinearMap.intervalIntegral_comp_comm
        (EuclideanSpace.proj (𝕜 := ℝ) i) hint_vel
      simp only [PiLp.sub_apply, EuclideanSpace.proj, PiLp.proj_apply] at hpv ⊢
      rw [← hpv]
      fin_cases i
      · have hpd := ContinuousLinearMap.intervalIntegral_comp_comm
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)) hint_dyn
        have hst0 := congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z 0) (hsol t ht)
        simp only [EuclideanSpace.proj, PiLp.proj_apply, PiLp.add_apply, dynP1_0] at hpd hst0
        rw [← hpd] at hst0
        have h0' : rep t 0 = x0 + ∫ τ in (0 : ℝ)..t, v * Real.cos (θ τ) := by simpa using hst0
        change rep t 0 - x0 = ∫ τ in (0 : ℝ)..t, v * Real.cos (θ τ); linarith
      · have hpd := ContinuousLinearMap.intervalIntegral_comp_comm
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)) hint_dyn
        have hst1 := congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z 1) (hsol t ht)
        simp only [EuclideanSpace.proj, PiLp.proj_apply, PiLp.add_apply, dynP1_1] at hpd hst1
        rw [← hpd] at hst1
        have h1' : rep t 1 = y0 + ∫ τ in (0 : ℝ)..t, v * Real.sin (θ τ) := by simpa using hst1
        change rep t 1 - y0 = ∫ τ in (0 : ℝ)..t, v * Real.sin (θ τ); linarith
    have hnorm_le : ‖(!₂[rep t 0, rep t 1] : EuclideanSpace ℝ (Fin 2)) - !₂[x0, y0]‖ ≤ v * tf := by
      rw [hdiff_eq]
      calc ‖∫ τ in (0 : ℝ)..t, vel τ‖
        _ ≤ v * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ hvel_norm τ
        _ = v * t := by rw [sub_zero, abs_of_nonneg ht.1]
        _ ≤ v * tf := mul_le_mul_of_nonneg_left ht.2 hv.le
    have hrev := norm_sub_norm_le (!₂[x0, y0] : EuclideanSpace ℝ (Fin 2)) !₂[rep t 0, rep t 1]
    rw [norm_sub_rev, euclid2_norm_eq, euclid2_norm_eq] at hrev
    have hm_sqrt : m ≤ √(rep t 0 ^ 2 + rep t 1 ^ 2) := by linarith
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ rep t 0 ^ 2 + rep t 1 ^ 2)]
  have hrep_c := w12VecRep_continuousOn htf st
  have hxc : ContinuousOn (fun t ↦ rep t 0) (Icc 0 tf) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).continuous.comp_continuousOn hrep_c
  have hyc : ContinuousOn (fun t ↦ rep t 1) (Icc 0 tf) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)).continuous.comp_continuousOn hrep_c
  have hdenc : ContinuousOn (fun t ↦ (rep t 0 ^ 2 + rep t 1 ^ 2) ^ 2) (Icc 0 tf) :=
    ((hxc.pow 2).add (hyc.pow 2)).pow 2
  have hden_ne : ∀ t ∈ Icc 0 tf, (rep t 0 ^ 2 + rep t 1 ^ 2) ^ 2 ≠ 0 :=
    fun t ht ↦ pow_ne_zero 2 (hnc t ht)
  have haux := det_fisherMatrix_eq_aux (σ := 1) hst
  have hz_bd : ∀ {w : ℝ → ℝ}, ContinuousOn w (Icc 0 tf) →
      (∀ t ∈ Icc 0 tf, w t ^ 2 ≤ rep t 0 ^ 2 + rep t 1 ^ 2) →
      0 ≤ (∫ t in (0 : ℝ)..tf, w t ^ 2 / (rep t 0 ^ 2 + rep t 1 ^ 2) ^ 2) ∧
        (∫ t in (0 : ℝ)..tf, w t ^ 2 / (rep t 0 ^ 2 + rep t 1 ^ 2) ^ 2) ≤ tf / m ^ 2 := by
    intro w hwc hw_le
    refine ⟨intervalIntegral.integral_nonneg htf.le fun t _ ↦
      div_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩
    have hi : IntervalIntegrable
        (fun t ↦ w t ^ 2 / (rep t 0 ^ 2 + rep t 1 ^ 2) ^ 2) volume 0 tf :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le htf.le).mpr
        ((hwc.pow 2).div hdenc hden_ne).integrableOn_Icc
    calc (∫ t in (0 : ℝ)..tf, w t ^ 2 / (rep t 0 ^ 2 + rep t 1 ^ 2) ^ 2)
      _ ≤ ∫ _ in (0 : ℝ)..tf, 1 / m ^ 2 := by
        refine intervalIntegral.integral_mono_on htf.le hi _root_.intervalIntegrable_const
          fun t ht ↦ ?_
        have hD := hrange t ht
        have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
        rw [div_le_div_iff₀ (pow_pos (hm2.trans_le hD) 2) hm2]
        nlinarith [hw_le t ht]
      _ = tf / m ^ 2 := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one_div]
  have hz1_eq : rep tf 2 = ∫ t in (0 : ℝ)..tf, rep t 0 ^ 2 / (rep t 0 ^ 2 + rep t 1 ^ 2) ^ 2 := by
    simpa [rep, fisherIntegrand22_def, fisherMatrix_11] using haux.2.1.symm
  have hz2_eq : rep tf 3 = ∫ t in (0 : ℝ)..tf, rep t 1 ^ 2 / (rep t 0 ^ 2 + rep t 1 ^ 2) ^ 2 := by
    simpa [rep, fisherIntegrand11_def, fisherMatrix_00] using haux.1.symm
  obtain ⟨_, hz1_le⟩ := hz1_eq ▸ hz_bd hxc fun t _ ↦ le_add_of_nonneg_right (sq_nonneg _)
  obtain ⟨hz2_nn, hz2_le⟩ := hz2_eq ▸ hz_bd hyc fun t _ ↦ le_add_of_nonneg_left (sq_nonneg _)
  rw [mayerObjectiveP1_of_pos htf, mayerObjective_def]
  have hprod : rep tf 2 * rep tf 3 ≤ (tf / m ^ 2) ^ 2 := by
    rw [sq]; exact mul_le_mul hz1_le hz2_le hz2_nn (by positivity)
  nlinarith [sq_nonneg (rep tf 4)]

/-- Whenever the maximum travel distance `v * tf` is strictly smaller than the initial range
`√(x0 ^ 2 + y0 ^ 2)`, the set of `(P1)`-admissible trajectories is nonempty. -/
theorem nonempty_admissible_P1_of_lt_initial_range {tf v x0 y0 : ℝ}
    (htf : 0 < tf) (hv : 0 < v) (hr : v * tf < √(x0 ^ 2 + y0 ^ 2)) :
    ∃ st θ, IsAdmissibleP1 tf v x0 y0 st θ := by
  let x : ℝ → ℝ := fun t ↦ x0 + v * t
  let y : ℝ → ℝ := fun _ ↦ y0
  have hnc : ∀ t ∈ Icc 0 tf, x t ^ 2 + y t ^ 2 ≠ 0 := by
    intro t ht
    have hrev := norm_sub_norm_le (!₂[x0, y0] : EuclideanSpace ℝ (Fin 2)) !₂[x t, y t]
    have hdiff : ‖(!₂[x0, y0] : EuclideanSpace ℝ (Fin 2)) - !₂[x t, y t]‖ = v * t := by
      have heq : (!₂[x0, y0] : EuclideanSpace ℝ (Fin 2)) - !₂[x t, y t] = !₂[-(v * t), 0] := by
        ext i; fin_cases i <;> simp [x, y]
      rw [heq, euclid2_norm_eq, neg_sq, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq (mul_nonneg hv.le ht.1)]
    rw [euclid2_norm_eq, euclid2_norm_eq, hdiff] at hrev
    have hvt : v * t ≤ v * tf := mul_le_mul_of_nonneg_left ht.2 hv.le
    exact (Real.sqrt_pos.mp (by linarith : 0 < √(x t ^ 2 + y t ^ 2))).ne'
  let G : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦
    !₂[v, 0, x t ^ 2 / (x t ^ 2 + y t ^ 2) ^ 2, y t ^ 2 / (x t ^ 2 + y t ^ 2) ^ 2,
       x t * y t / (x t ^ 2 + y t ^ 2) ^ 2]
  have hxc : ContinuousOn x (Icc 0 tf) :=
    continuousOn_const.add (continuousOn_const.mul continuousOn_id)
  have hyc : ContinuousOn y (Icc 0 tf) := continuousOn_const
  have hdenc : ContinuousOn (fun t ↦ (x t ^ 2 + y t ^ 2) ^ 2) (Icc 0 tf) :=
    ((hxc.pow 2).add (hyc.pow 2)).pow 2
  have hden_ne : ∀ t ∈ Icc 0 tf, (x t ^ 2 + y t ^ 2) ^ 2 ≠ 0 :=
    fun t ht ↦ pow_ne_zero 2 (hnc t ht)
  have hG_cont : ContinuousOn G (Icc 0 tf) := by
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)
    refine e.symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_)
    fin_cases i <;> first
      | exact continuousOn_const
      | exact (hxc.pow 2).div hdenc hden_ne
      | exact (hyc.pow 2).div hdenc hden_ne
      | exact (hxc.mul hyc).div hdenc hden_ne
  have hG_memLp : MemLp G 2 (volume.restrict (Icc 0 tf)) :=
    hG_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc Subset.rfl 2
  let traj : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦
    !₂[x0, y0, 0, 0, 0] + ∫ τ in (0 : ℝ)..t, G τ
  have htraj0 : traj 0 = !₂[x0, y0, 0, 0, 0] := by simp [traj]
  have htraj_sol : ∀ t ∈ Icc 0 tf, traj t = traj 0 + ∫ τ in (0 : ℝ)..t, G τ := by
    intro t _; simp [traj]
  obtain ⟨st, hst_rep, hst_grad⟩ :=
    exists_w12Vec_of_eq_add_intervalIntegral htf hG_memLp htraj_sol
  have htraj_xy : ∀ t ∈ Icc 0 tf, traj t 0 = x t ∧ traj t 1 = y t := by
    intro t ht
    have hint_t : IntervalIntegrable G volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hG_cont.integrableOn_Icc.mono_set (Icc_subset_Icc_right ht.2))
    have hp0 := ContinuousLinearMap.intervalIntegral_comp_comm
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)) hint_t
    have hp1 := ContinuousLinearMap.intervalIntegral_comp_comm
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)) hint_t
    simp only [EuclideanSpace.proj, PiLp.proj_apply] at hp0 hp1
    constructor
    · simp only [traj, PiLp.add_apply, Matrix.cons_val_zero]
      rw [← hp0]; simp [G, x, mul_comm]
    · simp only [traj, PiLp.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← hp1]; simp [G, y]
  refine ⟨st, 0, (isAdmissibleP1_iff_gradient tf v x0 y0 st 0).mpr ⟨htf, hv, ?_, ?_, ?_⟩⟩
  · rw [hst_rep 0 (left_mem_Icc.mpr htf.le), htraj0]
  · intro t ht
    rw [hst_rep t ht, (htraj_xy t ht).1, (htraj_xy t ht).2]
    exact hnc t ht
  · intro i
    have h0_ae : ((0 : L2Interval tf) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 tf)] 0 :=
      ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
        (Lp.coeFn_zero ℝ 2 (volume.restrict (Icc 0 tf)))
    filter_upwards [hst_grad i, h0_ae, ae_restrict_mem measurableSet_Ioo] with t hgt h0t ht
    have htIcc := Ioo_subset_Icc_self ht
    have h0t' : ((0 : L2Interval tf) : ℝ → ℝ) t = 0 := h0t
    rw [hgt, hst_rep t htIcc, h0t']
    have hxy := htraj_xy t htIcc
    fin_cases i <;> simp [G, dynP1, hxy.1, hxy.2]

end OptimalControlProblems

end Papers.arxiv_2103_02059
