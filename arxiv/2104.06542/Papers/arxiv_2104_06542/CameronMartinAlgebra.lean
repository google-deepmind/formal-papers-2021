module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Gil Choi, "Cameron-Storvick theorem
   associated with Gaussian paths on function space", arXiv:2104.06542,
   https://arxiv.org/abs/2104.06542. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_06542.CameronMartin

import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Hadamard Algebra `C^*_{a,b}[0, T]` and Monoid `\mathrm{Supp}_{C^*_{a,b}}[0, T]`

This module formalizes the bounded-variation piecewise-continuous Cameron--Martin subalgebra
`C^*_{a,b}[0, T]`, its almost-everywhere nonvanishing submonoid `\mathrm{Supp}_{C^*_{a,b}}[0, T]`
with multiplicative identity `b`, and the Hadamard multiplication `w ⊙ k = D⁻¹(Dw · Dk)`
(including Remark 2.1(i) and Lebesgue--Stieltjes norm/drift identities) from Sections 1 and 2 of
Jae Gil Choi, *Cameron--Storvick theorem associated with Gaussian paths on function space*
(`arXiv:2104.06542v2`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2104.06542».GBMPParams.IsPiecewiseContBVOn`: bounded variation and piecewise
  continuity on `[0, T]`.
* `Papers.«arxiv-2104.06542».GBMPParams.CameronMartinStar`: the class `C^*_{a,b}[0, T]`.
* `Papers.«arxiv-2104.06542».GBMPParams.hadamardProd`: Hadamard product `w ⊙ k = D⁻¹(Dw · Dk)`.
* `Papers.«arxiv-2104.06542».GBMPParams.SuppStar`,
  `Papers.«arxiv-2104.06542».GBMPParams.SuppStar.instCommMonoid`:
  `\mathrm{Supp}_{C^*_{a,b}}[0, T]` and its commutative monoid structure with identity `b`
  (Remark 2.1(i)).

## Source correspondence

* `main.tex` (`arXiv:2104.06542v2`), Sections 1--2 (lines 352--370,
  lines 381--486, Remark 2.1(i)).
-/

public section

namespace Papers.arxiv_2104_06542

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace GBMPParams

variable (P : GBMPParams)

/-- A function `g : ℝ → ℝ` is of bounded variation and continuous except for finitely many jump
discontinuities on `[0, T]` (defining condition for `Dk` when `k ∈ C^*_{a,b}[0, T]`). -/
def IsPiecewiseContBVOn (g : ℝ → ℝ) : Prop :=
  BoundedVariationOn g (Icc 0 P.T) ∧ ∃ S : Finset ℝ, ContinuousOn g (Icc 0 P.T \ ↑S)

theorem isPiecewiseContBVOn_def (g : ℝ → ℝ) :
    P.IsPiecewiseContBVOn g =
      (BoundedVariationOn g (Icc 0 P.T) ∧ ∃ S : Finset ℝ, ContinuousOn g (Icc 0 P.T \ ↑S)) := by
  rfl

@[simp, grind =]
theorem isPiecewiseContBVOn_iff {g : ℝ → ℝ} :
    P.IsPiecewiseContBVOn g ↔
      BoundedVariationOn g (Icc 0 P.T) ∧ ∃ S : Finset ℝ, ContinuousOn g (Icc 0 P.T \ ↑S) := by
  rfl

/-- Every `g` satisfying `IsPiecewiseContBVOn P g` is bounded on `[0, T]`. -/
theorem exists_bound_of_isPiecewiseContBVOn {g : ℝ → ℝ} (hg : P.IsPiecewiseContBVOn g) :
    ∃ M ≥ 0, ∀ t ∈ Icc 0 P.T, |g t| ≤ M := by
  obtain ⟨hbv, _⟩ := (isPiecewiseContBVOn_iff (P := P)).mp hg
  have h0 : (0 : ℝ) ∈ Icc 0 P.T := left_mem_Icc.mpr P.hT.le
  refine ⟨|g 0| + (eVariationOn g (Icc 0 P.T)).toReal, by positivity, fun t ht ↦ ?_⟩
  have hdist : |g t - g 0| ≤ (eVariationOn g (Icc 0 P.T)).toReal := by
    simpa [Real.dist_eq] using hbv.dist_le ht h0
  linarith [abs_sub_abs_le_abs_sub (g t) (g 0)]

/-- Every `g` satisfying `IsPiecewiseContBVOn P g` is `AEStronglyMeasurable` on `[0, T]`. -/
theorem aestronglyMeasurable_of_isPiecewiseContBVOn {g : ℝ → ℝ} (hg : P.IsPiecewiseContBVOn g) :
    AEStronglyMeasurable g (volume.restrict (Icc 0 P.T)) := by
  obtain ⟨_, S, hcont⟩ := (isPiecewiseContBVOn_iff (P := P)).mp hg
  have hnull : volume (↑S : Set ℝ) = 0 := S.finite_toSet.measure_zero volume
  have hae : Measure.restrict volume (Icc 0 P.T \ ↑S) = Measure.restrict volume (Icc 0 P.T) := by
    apply Measure.restrict_congr_set
    exact sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hnull)
  rw [← hae]
  exact hcont.aestronglyMeasurable (measurableSet_Icc.diff S.measurableSet)

/-- Every `g` satisfying `IsPiecewiseContBVOn P g` belongs to `L²_{a,b}[0, T]`. -/
theorem isMemL2ab_of_isPiecewiseContBVOn {g : ℝ → ℝ} (hg : P.IsPiecewiseContBVOn g) :
    P.IsMemL2ab g := by
  obtain ⟨M, _, hM⟩ := P.exists_bound_of_isPiecewiseContBVOn hg
  exact P.isMemL2ab_of_bdd (P.aestronglyMeasurable_of_isPiecewiseContBVOn hg) hM

/-- Pointwise product closure of `IsPiecewiseContBVOn`. -/
theorem isPiecewiseContBVOn_mul {g₁ g₂ : ℝ → ℝ}
    (hg₁ : P.IsPiecewiseContBVOn g₁) (hg₂ : P.IsPiecewiseContBVOn g₂) :
    P.IsPiecewiseContBVOn (fun t ↦ g₁ t * g₂ t) := by
  classical
  obtain ⟨hbv₁, S₁, hc₁⟩ := (isPiecewiseContBVOn_iff (P := P)).mp hg₁
  obtain ⟨hbv₂, S₂, hc₂⟩ := (isPiecewiseContBVOn_iff (P := P)).mp hg₂
  refine (isPiecewiseContBVOn_iff (P := P)).mpr ⟨hbv₁.mul hbv₂, ⟨S₁ ∪ S₂, ?_⟩⟩
  refine (hc₁.mono ?_).mul (hc₂.mono ?_)
  · exact sdiff_subset_sdiff_right (Finset.coe_subset.mpr Finset.subset_union_left)
  · exact sdiff_subset_sdiff_right (Finset.coe_subset.mpr Finset.subset_union_right)

/-- Constant function closure of `IsPiecewiseContBVOn`. -/
theorem isPiecewiseContBVOn_const (c : ℝ) : P.IsPiecewiseContBVOn (fun _ : ℝ ↦ c) := by
  refine (isPiecewiseContBVOn_iff (P := P)).mpr ⟨?_, ⟨∅, by simp [continuousOn_const]⟩⟩
  unfold BoundedVariationOn
  rw [eVariationOn.constant_on (fun _ hx _ hy ↦ by
    rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩; rfl)]
  exact ENNReal.zero_ne_top

/-- Scalar multiplication closure of `IsPiecewiseContBVOn`. -/
theorem isPiecewiseContBVOn_const_mul (c : ℝ) {g : ℝ → ℝ} (hg : P.IsPiecewiseContBVOn g) :
    P.IsPiecewiseContBVOn (fun t ↦ c * g t) :=
  P.isPiecewiseContBVOn_mul (P.isPiecewiseContBVOn_const c) hg

/-- Addition closure of `IsPiecewiseContBVOn`. -/
theorem isPiecewiseContBVOn_add {g₁ g₂ : ℝ → ℝ}
    (hg₁ : P.IsPiecewiseContBVOn g₁) (hg₂ : P.IsPiecewiseContBVOn g₂) :
    P.IsPiecewiseContBVOn (fun t ↦ g₁ t + g₂ t) := by
  classical
  obtain ⟨hbv₁, S₁, hc₁⟩ := (isPiecewiseContBVOn_iff (P := P)).mp hg₁
  obtain ⟨hbv₂, S₂, hc₂⟩ := (isPiecewiseContBVOn_iff (P := P)).mp hg₂
  refine (isPiecewiseContBVOn_iff (P := P)).mpr ⟨hbv₁.add hbv₂, ⟨S₁ ∪ S₂, ?_⟩⟩
  refine (hc₁.mono ?_).add (hc₂.mono ?_)
  · exact sdiff_subset_sdiff_right (Finset.coe_subset.mpr Finset.subset_union_left)
  · exact sdiff_subset_sdiff_right (Finset.coe_subset.mpr Finset.subset_union_right)

/-- The space `C^*_{a,b}[0, T]` of functions `k ∈ C'_{a,b}[0, T]` admitting a canonical
bounded-variation, piecewise-continuous representative `Dk` on `[0, T]`. -/
structure CameronMartinStar where
  /-- Underlying Cameron--Martin function `k ∈ C'_{a,b}[0, T]`. -/
  toCM : P.CameronMartinSpace
  /-- Canonical bounded-variation piecewise-continuous representative of `Dk`. -/
  dk : ℝ → ℝ
  /-- Bounded variation and piecewise continuity of `dk` on `[0, T]`. -/
  hdk : P.IsPiecewiseContBVOn dk
  /-- Integral representation `k(t) = ∫_0^t dk(s) db(s)` on `[0, T]`. -/
  eval_eq : ∀ t : P.TimeInterval,
    PathSpace.eval t toCM.toPath = ∫ s in (0 : ℝ)..t.1, dk s * P.bDeriv s

namespace CameronMartinStar

variable {P}

/-- Almost everywhere on `[0, T]`, `k.dk` agrees with `k.toCM.derivOp` (`Dk`). -/
theorem dk_ae_eq_derivOp (k : P.CameronMartinStar) :
    k.dk =ᵐ[volume.restrict (Icc 0 P.T)] k.toCM.derivOp :=
  (k.toCM.derivOp_ae_eq_of_eq_integral (P.isMemL2ab_of_isPiecewiseContBVOn k.hdk) k.eval_eq).symm

/-- Construct an element of `C^*_{a,b}[0, T]` from a piecewise-continuous BV kernel `g`. -/
noncomputable def ofKernel (g : ℝ → ℝ) (hg : P.IsPiecewiseContBVOn g) : P.CameronMartinStar where
  toCM := CameronMartinSpace.ofDensity (P.isMemL2ab_of_isPiecewiseContBVOn hg)
  dk := g
  hdk := hg
  eval_eq t := by
    rw [CameronMartinSpace.toPath_ofDensity]
    exact P.eval_integralOp (P.isMemL2ab_of_isPiecewiseContBVOn hg) t

@[simp, grind =]
theorem dk_ofKernel (g : ℝ → ℝ) (hg : P.IsPiecewiseContBVOn g) :
    (ofKernel g hg).dk = g := by
  rfl

/-- Variance function `b` as the multiplicative identity in `C^*_{a,b}[0, T]`. -/
def varStar (P : GBMPParams) : P.CameronMartinStar where
  toCM := CameronMartinSpace.varElem P
  dk := fun _ ↦ 1
  hdk := P.isPiecewiseContBVOn_const 1
  eval_eq t := by
    rw [CameronMartinSpace.toPath_varElem, PathSpace.eval_varPath]
    simp only [one_mul, P.integral_bDeriv (left_mem_Icc.mpr P.hT.le) t.2 t.2.1, P.hb_zero, sub_zero]

@[simp, grind =]
theorem toCM_varStar : (varStar P).toCM = CameronMartinSpace.varElem P := by
  rfl

@[simp, grind =]
theorem dk_varStar (t : ℝ) : (varStar P).dk t = 1 := by
  rfl

/-- Scalar multiple `c • k` in `C^*_{a,b}[0, T]`. -/
noncomputable instance instSMul : SMul ℝ P.CameronMartinStar where
  smul c k :=
    { toCM := c • k.toCM
      dk := fun t ↦ c * k.dk t
      hdk := P.isPiecewiseContBVOn_const_mul c k.hdk
      eval_eq := fun t ↦ by
        rw [CameronMartinSpace.toPath_smul, PathSpace.eval_smul, k.eval_eq t,
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        ring }

@[simp, grind =]
theorem toCM_smul (c : ℝ) (k : P.CameronMartinStar) : (c • k).toCM = c • k.toCM := by
  rfl

@[simp, grind =]
theorem dk_smul (c : ℝ) (k : P.CameronMartinStar) (t : ℝ) : (c • k).dk t = c * k.dk t := by
  rfl

end CameronMartinStar

/-- If `w ∈ C'_{a,b}[0, T]` and `k ∈ C^*_{a,b}[0, T]`, then `Dw · Dk ∈ L²_{a,b}[0, T]`. -/
theorem isMemL2ab_derivOp_mul_dk (w : P.CameronMartinSpace) (k : P.CameronMartinStar) :
    P.IsMemL2ab (fun t ↦ w.derivOp t * k.dk t) := by
  obtain ⟨M, _, hM⟩ := P.exists_bound_of_isPiecewiseContBVOn k.hdk
  have hb_ac : P.bMeasure ≪ volume.restrict (Icc 0 P.T) := by
    rw [bMeasure_def]; exact withDensity_absolutelyContinuous _ _
  have ha_ac : P.varAMeasure ≪ volume.restrict (Icc 0 P.T) := by
    rw [varAMeasure_def]; exact withDensity_absolutelyContinuous _ _
  have hbd_b : ∀ᵐ t ∂P.bMeasure, ‖k.dk t‖ ≤ M := by
    refine hb_ac.ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs]; exact hM t ht
  have hbd_a : ∀ᵐ t ∂P.varAMeasure, ‖k.dk t‖ ≤ M := by
    refine ha_ac.ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs]; exact hM t ht
  have hw : MemLp w.derivOp 2 P.bMeasure ∧ MemLp w.derivOp 2 P.varAMeasure :=
    (isMemL2ab_iff (P := P)).mp w.isMemL2ab_derivOp
  have hm_b : AEStronglyMeasurable k.dk P.bMeasure :=
    (P.aestronglyMeasurable_of_isPiecewiseContBVOn k.hdk).mono_ac hb_ac
  have hm_a : AEStronglyMeasurable k.dk P.varAMeasure :=
    (P.aestronglyMeasurable_of_isPiecewiseContBVOn k.hdk).mono_ac ha_ac
  exact (isMemL2ab_iff (P := P)).mpr
    ⟨hw.1.mul (memLp_top_of_bound hm_b M hbd_b),
     hw.2.mul (memLp_top_of_bound hm_a M hbd_a)⟩

/-- The Hadamard multiplication `w ⊙ k = D⁻¹(Dw · Dk)` between `w ∈ C'_{a,b}[0, T]` and
`k ∈ C^*_{a,b}[0, T]`. -/
noncomputable def hadamardProd (w : P.CameronMartinSpace) (k : P.CameronMartinStar) :
    P.CameronMartinSpace :=
  CameronMartinSpace.ofDensity (P.isMemL2ab_derivOp_mul_dk w k)

theorem hadamardProd_def (w : P.CameronMartinSpace) (k : P.CameronMartinStar) :
    P.hadamardProd w k = CameronMartinSpace.ofDensity (P.isMemL2ab_derivOp_mul_dk w k) := by
  rfl

/-- Defining differential relation `D(w ⊙ k) = Dw · Dk` almost everywhere on `[0, T]`. -/
theorem derivOp_hadamardProd_ae_eq (w : P.CameronMartinSpace) (k : P.CameronMartinStar) :
    (P.hadamardProd w k).derivOp =ᵐ[volume.restrict (Icc 0 P.T)]
      fun t ↦ w.derivOp t * k.dk t :=
  CameronMartinSpace.derivOp_ofDensity_ae_eq (P.isMemL2ab_derivOp_mul_dk w k)

/-- Integral evaluation `(w ⊙ k)(t) = ∫_0^t Dw(s) Dk(s) b'(s) ds` for `t ∈ [0, T]`. -/
theorem eval_hadamardProd (w : P.CameronMartinSpace) (k : P.CameronMartinStar)
    (t : P.TimeInterval) :
    PathSpace.eval t (P.hadamardProd w k).toPath =
      ∫ s in (0 : ℝ)..t.1, w.derivOp s * k.dk s * P.bDeriv s := by
  rw [hadamardProd_def, CameronMartinSpace.toPath_ofDensity]
  exact P.eval_integralOp (P.isMemL2ab_derivOp_mul_dk w k) t

/-- Identity law `w ⊙ b = w` for `w ∈ C'_{a,b}[0, T]`. -/
@[simp, grind =]
theorem hadamardProd_varStar (w : P.CameronMartinSpace) :
    P.hadamardProd w (CameronMartinStar.varStar P) = w := by
  ext t
  rw [P.eval_hadamardProd w (CameronMartinStar.varStar P) t, w.eval_eq_integral_derivOp t]
  simp

/-- Left linearity `(c • w) ⊙ k = c • (w ⊙ k)` of `hadamardProd`. -/
theorem hadamardProd_smul_left (c : ℝ) (w : P.CameronMartinSpace) (k : P.CameronMartinStar) :
    P.hadamardProd (c • w) k = c • P.hadamardProd w k := by
  ext t
  rw [CameronMartinSpace.toPath_smul, PathSpace.eval_smul, P.eval_hadamardProd,
    P.eval_hadamardProd, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  have hsub : uIoc 0 t.1 ⊆ Icc 0 P.T := by
    rw [uIoc_of_le t.2.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2)
  have hae : ∀ᵐ s ∂volume, s ∈ Icc 0 P.T → (c • w).derivOp s = c * w.derivOp s :=
    (ae_restrict_iff' measurableSet_Icc).mp (w.derivOp_smul_ae_eq c)
  filter_upwards [hae] with s hs hs_mem
  rw [hs (hsub hs_mem)]; ring

@[simp, grind =]
theorem hadamardProd_zero_left (k : P.CameronMartinStar) :
    P.hadamardProd 0 k = 0 := by
  have hz : (0 : P.CameronMartinSpace) = (0 : ℝ) • (0 : P.CameronMartinSpace) := by
    ext t; simp
  conv_lhs => rw [hz]
  rw [P.hadamardProd_smul_left, zero_smul]

/-- Right scalar linearity `w ⊙ (c • k) = c • (w ⊙ k)` of `hadamardProd`. -/
theorem hadamardProd_smul_right (c : ℝ) (w : P.CameronMartinSpace) (k : P.CameronMartinStar) :
    P.hadamardProd w (c • k) = c • P.hadamardProd w k := by
  ext t
  rw [CameronMartinSpace.toPath_smul, PathSpace.eval_smul, P.eval_hadamardProd,
    P.eval_hadamardProd, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [CameronMartinStar.dk_smul]; ring

/-- Left additivity `(w₁ + w₂) ⊙ k = w₁ ⊙ k + w₂ ⊙ k` of `hadamardProd`. -/
theorem hadamardProd_add_left (w₁ w₂ : P.CameronMartinSpace) (k : P.CameronMartinStar) :
    P.hadamardProd (w₁ + w₂) k = P.hadamardProd w₁ k + P.hadamardProd w₂ k := by
  ext t
  rw [CameronMartinSpace.toPath_add, PathSpace.eval_add, P.eval_hadamardProd,
    P.eval_hadamardProd, P.eval_hadamardProd]
  obtain ⟨M, _, hM⟩ := P.exists_bound_of_isPiecewiseContBVOn k.hdk
  have hsub : uIoc 0 t.1 ⊆ Icc 0 P.T := by
    rw [uIoc_of_le t.2.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2)
  have hint_prod (u : P.CameronMartinSpace) :
      IntervalIntegrable (fun s ↦ u.derivOp s * k.dk s * P.bDeriv s) volume 0 t.1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1]
    have hmul := P.integrableOn_mul_bDeriv_of_isMemL2ab u.isMemL2ab_derivOp
    refine (hmul.mono_set (Icc_subset_Icc_right t.2.2)).norm.const_mul M |>.mono'
      ?_.symm ?_
    · have hmeas_dk : AEStronglyMeasurable k.dk (volume.restrict (Icc 0 t.1)) :=
        (P.aestronglyMeasurable_of_isPiecewiseContBVOn k.hdk).mono_measure
          (Measure.restrict_mono (Icc_subset_Icc_right t.2.2) le_rfl)
      have hmeas_ub : AEStronglyMeasurable (fun s ↦ u.derivOp s * P.bDeriv s)
          (volume.restrict (Icc 0 t.1)) :=
        (hmul.mono_set (Icc_subset_Icc_right t.2.2)).aestronglyMeasurable
      have heq_f : (fun s ↦ u.derivOp s * k.dk s * P.bDeriv s) =
          fun s ↦ k.dk s * (u.derivOp s * P.bDeriv s) := by ext s; ring
      rw [heq_f]
      exact hmeas_dk.mul hmeas_ub
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, show u.derivOp s * k.dk s * P.bDeriv s =
          k.dk s * (u.derivOp s * P.bDeriv s) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (hM s ⟨hs.1, hs.2.trans t.2.2⟩) (abs_nonneg _)
  rw [← intervalIntegral.integral_add (hint_prod w₁) (hint_prod w₂)]
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ s ∂volume, s ∈ Icc 0 P.T → (w₁ + w₂).derivOp s = w₁.derivOp s + w₂.derivOp s :=
    (ae_restrict_iff' measurableSet_Icc).mp (w₁.derivOp_add_ae_eq w₂)
  filter_upwards [hae] with s hs hs_mem
  rw [hs (hsub hs_mem)]; ring

/-- Internal Hadamard multiplication `k₁ ⊙ k₂` on `C^*_{a,b}[0, T]`. -/
noncomputable def starMul (k₁ k₂ : P.CameronMartinStar) : P.CameronMartinStar where
  toCM := P.hadamardProd k₁.toCM k₂
  dk := fun t ↦ k₁.dk t * k₂.dk t
  hdk := P.isPiecewiseContBVOn_mul k₁.hdk k₂.hdk
  eval_eq t := by
    rw [P.eval_hadamardProd]
    refine intervalIntegral.integral_congr_ae ?_
    have hsub : uIoc 0 t.1 ⊆ Icc 0 P.T := by
      rw [uIoc_of_le t.2.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2)
    have hae : ∀ᵐ s ∂volume, s ∈ Icc 0 P.T → k₁.dk s = k₁.toCM.derivOp s :=
      (ae_restrict_iff' measurableSet_Icc).mp k₁.dk_ae_eq_derivOp
    filter_upwards [hae] with s hs hs_mem
    rw [hs (hsub hs_mem)]

@[simp, grind =]
theorem toCM_starMul (k₁ k₂ : P.CameronMartinStar) :
    (P.starMul k₁ k₂).toCM = P.hadamardProd k₁.toCM k₂ := by
  rfl

@[simp, grind =]
theorem dk_starMul (k₁ k₂ : P.CameronMartinStar) (t : ℝ) :
    (P.starMul k₁ k₂).dk t = k₁.dk t * k₂.dk t := by
  rfl

/-- Associativity `(w ⊙ k₁) ⊙ k₂ = w ⊙ (k₁ ⊙ k₂)`. -/
theorem hadamardProd_starMul (w : P.CameronMartinSpace) (k₁ k₂ : P.CameronMartinStar) :
    P.hadamardProd (P.hadamardProd w k₁) k₂ = P.hadamardProd w (P.starMul k₁ k₂) := by
  ext t
  rw [P.eval_hadamardProd, P.eval_hadamardProd]
  refine intervalIntegral.integral_congr_ae ?_
  have hsub : uIoc 0 t.1 ⊆ Icc 0 P.T := by
    rw [uIoc_of_le t.2.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2)
  have hae : ∀ᵐ s ∂volume, s ∈ Icc 0 P.T →
      (P.hadamardProd w k₁).derivOp s = w.derivOp s * k₁.dk s :=
    (ae_restrict_iff' measurableSet_Icc).mp (P.derivOp_hadamardProd_ae_eq w k₁)
  filter_upwards [hae] with s hs hs_mem
  rw [hs (hsub hs_mem), dk_starMul]; ring

/-- Symmetry `k₁ ⊙ k₂ = k₂ ⊙ k₁` on `C_{a,b}'[0, T]` for `k₁, k₂ ∈ C^*_{a,b}[0, T]`. -/
theorem hadamardProd_comm_star (k₁ k₂ : P.CameronMartinStar) :
    P.hadamardProd k₁.toCM k₂ = P.hadamardProd k₂.toCM k₁ := by
  ext t
  rw [P.eval_hadamardProd, P.eval_hadamardProd]
  refine intervalIntegral.integral_congr_ae ?_
  have hsub : uIoc 0 t.1 ⊆ Icc 0 P.T := by
    rw [uIoc_of_le t.2.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2)
  have hae₁ : ∀ᵐ s ∂volume, s ∈ Icc 0 P.T → k₁.dk s = k₁.toCM.derivOp s :=
    (ae_restrict_iff' measurableSet_Icc).mp k₁.dk_ae_eq_derivOp
  have hae₂ : ∀ᵐ s ∂volume, s ∈ Icc 0 P.T → k₂.dk s = k₂.toCM.derivOp s :=
    (ae_restrict_iff' measurableSet_Icc).mp k₂.dk_ae_eq_derivOp
  filter_upwards [hae₁, hae₂] with s hs₁ hs₂ hs_mem
  rw [← hs₁ (hsub hs_mem), ← hs₂ (hsub hs_mem)]
  ring

/-- The class `\mathrm{Supp}_{C^*_{a,b}}[0, T]` of functions `k ∈ C^*_{a,b}[0, T]` with
`Dk ≠ 0` Lebesgue-almost-everywhere on `[0, T]`. -/
structure SuppStar extends P.CameronMartinStar where
  /-- Lebesgue-a.e. nonvanishing of `Dk` on `[0, T]`. -/
  dk_ae_ne_zero : ∀ᵐ t ∂volume.restrict (Icc 0 P.T), dk t ≠ 0

namespace SuppStar

variable {P}

@[ext]
theorem ext {k₁ k₂ : P.SuppStar} (h : k₁.toCameronMartinStar = k₂.toCameronMartinStar) :
    k₁ = k₂ := by
  cases k₁; cases k₂; congr

/-- Variance function `b` belongs to `\mathrm{Supp}_{C^*_{a,b}}[0, T]` and serves as its identity
(Remark 2.1(i)). -/
def varSupp (P : GBMPParams) : P.SuppStar where
  toCameronMartinStar := CameronMartinStar.varStar P
  dk_ae_ne_zero := Eventually.of_forall fun _ ↦ one_ne_zero

@[simp, grind =]
theorem toStar_varSupp : (varSupp P).toCameronMartinStar = CameronMartinStar.varStar P := by
  rfl

/-- Multiplication `k₁ ⊙ k₂` on `\mathrm{Supp}_{C^*_{a,b}}[0, T]` (Remark 2.1(i)). -/
noncomputable instance instMul : Mul P.SuppStar where
  mul k₁ k₂ :=
    { toCameronMartinStar := P.starMul k₁.toCameronMartinStar k₂.toCameronMartinStar
      dk_ae_ne_zero := by
        filter_upwards [k₁.dk_ae_ne_zero, k₂.dk_ae_ne_zero] with t h₁ h₂
        exact mul_ne_zero h₁ h₂ }

/-- Identity element `1 = b` on `\mathrm{Supp}_{C^*_{a,b}}[0, T]`. -/
instance instOne : One P.SuppStar where
  one := varSupp P

@[simp, grind =]
theorem one_eq_varSupp : (1 : P.SuppStar) = varSupp P := by
  rfl

@[grind =]
theorem mul_def (k₁ k₂ : P.SuppStar) :
    (k₁ * k₂).toCameronMartinStar = P.starMul k₁.toCameronMartinStar k₂.toCameronMartinStar := by
  rfl

@[simp, grind =]
theorem dk_mul (k₁ k₂ : P.SuppStar) (t : ℝ) : (k₁ * k₂).dk t = k₁.dk t * k₂.dk t := by
  rfl

@[simp, grind =]
theorem toCM_mul (k₁ k₂ : P.SuppStar) :
    (k₁ * k₂).toCM = P.hadamardProd k₁.toCM k₂.toCameronMartinStar := by
  rfl

/-- Remark 2.1(i) (`main.tex` lines 461--465): `(\mathrm{Supp}_{C^*_{a,b}}[0, T], ⊙)` forms a
commutative monoid (up to canonical kernel equality) with identity `b`. -/
noncomputable instance instCommMonoid : CommMonoid P.SuppStar where
  mul_assoc k₁ k₂ k₃ := by
    ext : 1
    cases k₁ with | mk s₁ _ =>
    cases k₂ with | mk s₂ _ =>
    cases k₃ with | mk s₃ _ =>
    cases s₁; cases s₂; cases s₃
    simp only [mul_def, starMul, P.hadamardProd_starMul]
    congr 1; funext t; ring
  one_mul k := by
    ext : 1
    rw [mul_def, one_eq_varSupp, toStar_varSupp]
    cases k with | mk s _ =>
    cases s with | mk cm dk hdk heval =>
    simp only [starMul, CameronMartinStar.toCM_varStar, CameronMartinStar.dk_varStar, one_mul]
    congr 1
    ext t
    rw [P.eval_hadamardProd, heval t]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le t.2.1] at hs
    rw [CameronMartinSpace.derivOp_varElem_eq_one ⟨hs.1, hs.2.trans t.2.2⟩, one_mul]
  mul_one k := by
    ext : 1
    rw [mul_def, one_eq_varSupp, toStar_varSupp]
    cases k with | mk s _ =>
    cases s with | mk cm dk hdk heval =>
    simp only [starMul, CameronMartinStar.dk_varStar, mul_one, P.hadamardProd_varStar]
  mul_comm k₁ k₂ := by
    ext : 1
    simp only [mul_def, starMul, P.hadamardProd_comm_star]
    congr 1; funext t; exact mul_comm _ _

end SuppStar

/-- Lebesgue--Stieltjes formula `‖w ⊙ k‖²_{C'_{a,b}} = ∫_0^T (Dw(t))² (Dk(t))² db(t)`
(`main.tex` line 475). -/
theorem cameronMartinNormSq_hadamardProd (w : P.CameronMartinSpace) (k : P.CameronMartinStar) :
    P.cameronMartinNormSq (P.hadamardProd w k) =
      ∫ t, (w.derivOp t) ^ 2 * (k.dk t) ^ 2 ∂P.bMeasure := by
  rw [cameronMartinNormSq_def, cameronMartinInner_def]
  have hb_ac : P.bMeasure ≪ volume.restrict (Icc 0 P.T) := by
    rw [bMeasure_def]; exact withDensity_absolutelyContinuous _ _
  refine integral_congr_ae ?_
  filter_upwards [hb_ac.ae_eq (P.derivOp_hadamardProd_ae_eq w k)] with t ht
  rw [ht]; ring

/-- Lebesgue--Stieltjes drift pairing
`(w ⊙ k, a)_{C'_{a,b}} = ∫_0^T Dw(t) Dk(t) a'(t) dt` (`main.tex` line 481). -/
theorem driftInner_hadamardProd (w : P.CameronMartinSpace) (k : P.CameronMartinStar) :
    P.cameronMartinInner (P.hadamardProd w k) (CameronMartinSpace.driftElem P) =
      ∫ t in Icc 0 P.T, w.derivOp t * k.dk t * deriv P.a t := by
  rw [P.cameronMartinInner_driftElem]
  refine setIntegral_congr_ae measurableSet_Icc ?_
  have hae : ∀ᵐ t ∂volume, t ∈ Icc 0 P.T →
      (P.hadamardProd w k).derivOp t = w.derivOp t * k.dk t :=
    (ae_restrict_iff' measurableSet_Icc).mp (P.derivOp_hadamardProd_ae_eq w k)
  filter_upwards [hae] with t ht ht_mem
  rw [ht ht_mem]

namespace CameronMartinStar

variable {P}

@[ext]
theorem ext {k₁ k₂ : P.CameronMartinStar} (h : k₁.dk = k₂.dk) : k₁ = k₂ := by
  have hcm : k₁.toCM = k₂.toCM := by
    ext t
    rw [k₁.eval_eq t, k₂.eval_eq t, h]
  cases k₁; cases k₂; congr

noncomputable instance instZero : Zero P.CameronMartinStar where
  zero :=
    { toCM := 0
      dk := fun _ ↦ 0
      hdk := P.isPiecewiseContBVOn_const 0
      eval_eq := fun t ↦ by simp }

@[simp, grind =]
theorem toCM_zero : (0 : P.CameronMartinStar).toCM = 0 := by
  rfl

@[simp, grind =]
theorem dk_zero (t : ℝ) : (0 : P.CameronMartinStar).dk t = 0 := by
  rfl

noncomputable instance instOne : One P.CameronMartinStar where
  one := varStar P

theorem one_def : (1 : P.CameronMartinStar) = varStar P := by
  rfl

@[simp, grind =]
theorem toCM_one : (1 : P.CameronMartinStar).toCM = CameronMartinSpace.varElem P := by
  rfl

@[simp, grind =]
theorem dk_one (t : ℝ) : (1 : P.CameronMartinStar).dk t = 1 := by
  rfl

noncomputable instance instAdd : Add P.CameronMartinStar where
  add k₁ k₂ :=
    { toCM := k₁.toCM + k₂.toCM
      dk := fun t ↦ k₁.dk t + k₂.dk t
      hdk := P.isPiecewiseContBVOn_add k₁.hdk k₂.hdk
      eval_eq := fun t ↦ by
        have hi (k : P.CameronMartinStar) :
            IntervalIntegrable (fun s ↦ k.dk s * P.bDeriv s) volume 0 t.1 :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
            ((P.integrableOn_mul_bDeriv_of_isMemL2ab
              (P.isMemL2ab_of_isPiecewiseContBVOn k.hdk)).mono_set (Icc_subset_Icc_right t.2.2))
        rw [CameronMartinSpace.toPath_add, PathSpace.eval_add, k₁.eval_eq t, k₂.eval_eq t,
          ← intervalIntegral.integral_add (hi k₁) (hi k₂)]
        refine intervalIntegral.integral_congr fun s _ ↦ by ring }

@[simp, grind =]
theorem toCM_add (k₁ k₂ : P.CameronMartinStar) : (k₁ + k₂).toCM = k₁.toCM + k₂.toCM := by
  rfl

@[simp, grind =]
theorem dk_add (k₁ k₂ : P.CameronMartinStar) (t : ℝ) :
    (k₁ + k₂).dk t = k₁.dk t + k₂.dk t := by
  rfl

noncomputable instance instNeg : Neg P.CameronMartinStar where
  neg k :=
    { toCM := -k.toCM
      dk := fun t ↦ -k.dk t
      hdk := by
        simpa [neg_one_mul] using P.isPiecewiseContBVOn_const_mul (-1) k.hdk
      eval_eq := fun t ↦ by
        rw [CameronMartinSpace.toPath_neg, PathSpace.eval_neg, k.eval_eq t,
          ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun s _ ↦ by ring }

@[simp, grind =]
theorem toCM_neg (k : P.CameronMartinStar) : (-k).toCM = -k.toCM := by
  rfl

@[simp, grind =]
theorem dk_neg (k : P.CameronMartinStar) (t : ℝ) : (-k).dk t = -k.dk t := by
  rfl

noncomputable instance instSub : Sub P.CameronMartinStar where
  sub k₁ k₂ :=
    { toCM := k₁.toCM - k₂.toCM
      dk := fun t ↦ k₁.dk t - k₂.dk t
      hdk := by
        have hneg : P.IsPiecewiseContBVOn (fun t ↦ -k₂.dk t) := by
          rw [show (fun t ↦ -k₂.dk t) = fun t ↦ (-1 : ℝ) * k₂.dk t by ext t; ring]
          exact P.isPiecewiseContBVOn_const_mul (-1) k₂.hdk
        simpa only [← sub_eq_add_neg] using P.isPiecewiseContBVOn_add k₁.hdk hneg
      eval_eq := fun t ↦ by
        have hi (k : P.CameronMartinStar) :
            IntervalIntegrable (fun s ↦ k.dk s * P.bDeriv s) volume 0 t.1 :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
            ((P.integrableOn_mul_bDeriv_of_isMemL2ab
              (P.isMemL2ab_of_isPiecewiseContBVOn k.hdk)).mono_set (Icc_subset_Icc_right t.2.2))
        rw [CameronMartinSpace.toPath_sub, PathSpace.eval_sub, k₁.eval_eq t, k₂.eval_eq t,
          ← intervalIntegral.integral_sub (hi k₁) (hi k₂)]
        refine intervalIntegral.integral_congr fun s _ ↦ by ring }

@[simp, grind =]
theorem toCM_sub (k₁ k₂ : P.CameronMartinStar) : (k₁ - k₂).toCM = k₁.toCM - k₂.toCM := by
  rfl

@[simp, grind =]
theorem dk_sub (k₁ k₂ : P.CameronMartinStar) (t : ℝ) :
    (k₁ - k₂).dk t = k₁.dk t - k₂.dk t := by
  rfl

noncomputable instance instMul : Mul P.CameronMartinStar where
  mul := P.starMul

@[simp, grind =]
theorem toCM_mul (k₁ k₂ : P.CameronMartinStar) :
    (k₁ * k₂).toCM = P.hadamardProd k₁.toCM k₂ := by
  rfl

@[simp, grind =]
theorem dk_mul (k₁ k₂ : P.CameronMartinStar) (t : ℝ) :
    (k₁ * k₂).dk t = k₁.dk t * k₂.dk t := by
  rfl

/-- `(C^*_{a,b}[0, T], ⊙)` is a commutative ring with multiplicative identity `b`
(`main.tex` line 392). -/
noncomputable instance instCommRing : CommRing P.CameronMartinStar where
  add_assoc a b c := ext (funext fun t ↦ by simp [add_assoc])
  zero_add a := ext (funext fun t ↦ by simp)
  add_zero a := ext (funext fun t ↦ by simp)
  nsmul n k := (n : ℝ) • k
  nsmul_zero k := ext (funext fun t ↦ by
    change (((0 : ℕ) : ℝ) • k).dk t = (0 : P.CameronMartinStar).dk t
    simp)
  nsmul_succ n k := ext (funext fun t ↦ by
    change (((n + 1 : ℕ) : ℝ) • k).dk t = ((n : ℝ) • k + k).dk t
    simp; ring)
  zsmul n k := (n : ℝ) • k
  zsmul_zero' k := ext (funext fun t ↦ by
    change (((0 : ℤ) : ℝ) • k).dk t = (0 : P.CameronMartinStar).dk t
    simp)
  zsmul_succ' n k := ext (funext fun t ↦ by
    change ((((n + 1 : ℕ) : ℤ) : ℝ) • k).dk t = (((n : ℤ) : ℝ) • k + k).dk t
    simp; ring)
  zsmul_neg' n k := ext (funext fun t ↦ by
    change ((Int.negSucc n : ℝ) • k).dk t = (-((((n + 1 : ℕ) : ℤ) : ℝ) • k)).dk t
    simp; ring)
  neg_add_cancel a := ext (funext fun t ↦ by simp)
  add_comm a b := ext (funext fun t ↦ by simp [add_comm])
  sub_eq_add_neg a b := ext (funext fun t ↦ by simp [sub_eq_add_neg])
  left_distrib a b c := ext (funext fun t ↦ by simp; ring)
  right_distrib a b c := ext (funext fun t ↦ by simp; ring)
  zero_mul a := ext (funext fun t ↦ by simp)
  mul_zero a := ext (funext fun t ↦ by simp)
  mul_assoc a b c := ext (funext fun t ↦ by simp [mul_assoc])
  one_mul a := ext (funext fun t ↦ by simp)
  mul_one a := ext (funext fun t ↦ by simp)
  mul_comm a b := ext (funext fun t ↦ by simp [mul_comm])
  natCast n := (n : ℝ) • (1 : P.CameronMartinStar)
  natCast_zero := ext (funext fun t ↦ by simp)
  natCast_succ n := ext (funext fun t ↦ by simp)
  intCast n := (n : ℝ) • (1 : P.CameronMartinStar)
  intCast_ofNat n := ext (funext fun t ↦ by
    change ((((n : ℕ) : ℤ) : ℝ) • (1 : P.CameronMartinStar)).dk t =
      (((n : ℕ) : ℝ) • (1 : P.CameronMartinStar)).dk t
    simp)
  intCast_negSucc n := ext (funext fun t ↦ by
    change ((Int.negSucc n : ℝ) • (1 : P.CameronMartinStar)).dk t =
      (-(((n + 1 : ℕ) : ℝ) • (1 : P.CameronMartinStar))).dk t
    simp)

/-- `(C^*_{a,b}[0, T], ⊙)` is a commutative `ℝ`-algebra with identity `b` (`main.tex` line 392). -/
noncomputable instance instAlgebra : Algebra ℝ P.CameronMartinStar where
  algebraMap :=
    { toFun := fun r ↦ r • (1 : P.CameronMartinStar)
      map_one' := ext (funext fun t ↦ by simp)
      map_mul' := fun r s ↦ ext (funext fun t ↦ by simp)
      map_zero' := ext (funext fun t ↦ by simp)
      map_add' := fun r s ↦ ext (funext fun t ↦ by simp) }
  commutes' r k := ext (funext fun t ↦ by simp [mul_comm])
  smul_def' r k := ext (funext fun t ↦ by
    change (r • k).dk t = ((r • (1 : P.CameronMartinStar)) * k).dk t
    simp)

end CameronMartinStar

end GBMPParams

end Papers.arxiv_2104_06542
