module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa M. Bednarczuk, Krzysztof W. Leśniewski,
   Krzysztof E. Rutkowski, "Abadie condition for infinite programming problems under Relaxed
   Constant Rank Constraint Qualification Plus", arXiv:2112.07460v5,
   https://arxiv.org/abs/2112.07460. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07460.ConstantRank

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Complemented Kernels and Local Derivative Isomorphisms (`arXiv:2112.07460v5`, §3 Ex. 3.7 & §4)

Formalizes Example 3.7 (§3) and Section 4 (`\label{section:Complemented_and_isomorphism}`):
- **Example 3.7 (L1110–1120)**: `boossBleeckerCLM`, `boossBleecker_nonClosed_range`, and infinite-
  dimensional `ℓ^2(ℕ, ℝ)` constant-rank witness `holdsCRCPlus_lpTwo_eval`.
- **Proposition 4.1 (`\label{proposition:E1_representation}`) & Annihilator Duality**:
  `jointKernel`, `dualSectionEquiv`, `dualBasisVec`, `proposition_E1_representation`, and
  `mem_closedFamilySpan_iff_forall_jointKernel_eq_zero` (`X₁ = E₂^⊥`).
- **Remark 4.2 & Corollary 4.3**: Schur property of `ℓ^1(ℕ, ℝ)` and reflexive/Hilbert splittings.
- **Remark 4.4, Lemma 4.1 (`\label{lemma:basis2}`), & Proposition 4.4
  (`\label{proposition:CRC_and_isomorphism}`)**: local splitting `E = E₁ ⊕ ker Df(x)`, closed
  complemented `range Df(x)`, and `t_x : E₁ ≃L[ℝ] range Df(x)` under `b.IsBesselian`
  (`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2112_07460

noncomputable section

open Filter Function Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal NormedSpace.SeriesCoeffSpace Topology lp

/-! ### 1. Example 3.7: Booss–Bleecker Non-Closed Range & `ℓ^2(ℕ, ℝ)` `CRC+` Witness -/

lemma abs_div_nat_add_one_le (r : ℝ) (n : ℕ) : |r / ((n : ℝ) + 1)| ≤ |r| := by
  rw [abs_div, abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n] : (0 : ℝ) < (n : ℝ) + 1)]
  exact div_le_self (abs_nonneg r) (by linarith [Nat.cast_nonneg (α := ℝ) n])

lemma memℓp_boossBleecker (x : ℓ^2(ℕ, ℝ)) : Memℓp (fun n : ℕ ↦ x n / ((n : ℝ) + 1)) 2 := by
  have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.property
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hx ⊢
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ by
    rw [← sq_abs, ← sq_abs (x n)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_div_nat_add_one_le (x n) n) 2) hx

/-- **Example 3.7 (Booss–Bleecker diagonal operator, L1110–1120)**: `T(x)_n = x_n / (n + 1)`. -/
def boossBleeckerCLM : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ x n / ((n : ℝ) + 1), memℓp_boossBleecker x⟩
      map_add' := fun x y ↦ by ext n; exact add_div (x n) (y n) ((n : ℝ) + 1)
      map_smul' := fun r x ↦ by ext n; exact mul_div_assoc r (x n) ((n : ℝ) + 1) }
    1 fun x ↦ by
      rw [one_mul]
      exact lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun n ↦ abs_div_nat_add_one_le (x n) n

@[simp] theorem boossBleeckerCLM_apply (x : ℓ^2(ℕ, ℝ)) (n : ℕ) :
    boossBleeckerCLM x n = x n / ((n : ℝ) + 1) := rfl

/-- **Example 3.7(1) (L1114)**: `‖boossBleeckerCLM‖ = 1`. -/
theorem norm_boossBleeckerCLM : ‖boossBleeckerCLM‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  let e₀ : ℓ^2(ℕ, ℝ) := lp.single 2 0 (1 : ℝ)
  have he₀ : boossBleeckerCLM e₀ = e₀ := by
    ext n; rw [boossBleeckerCLM_apply]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [e₀, lp.single_apply]
    · simp [e₀, lp.single_apply, hn]
  have hle := boossBleeckerCLM.le_opNorm e₀
  rwa [he₀, show ‖e₀‖ = 1 by simp [e₀, lp.norm_single], mul_one] at hle

/-- **Example 3.7(2) (L1115)**: `v ∈ range boossBleeckerCLM ↔ ∑_{n=0}^∞ (n + 1)^2 |v_n|^2 < ∞`. -/
theorem mem_range_boossBleeckerCLM_iff (v : ℓ^2(ℕ, ℝ)) :
    v ∈ range boossBleeckerCLM ↔ Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * |v n| ^ 2 := by
  constructor
  · rintro ⟨x, rfl⟩
    have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.property
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hx
    exact hx.congr fun n ↦ by
      rw [boossBleeckerCLM_apply, sq_abs, div_pow,
        mul_div_cancel₀ _ (pow_ne_zero 2 (by positivity : ((n : ℝ) + 1) ≠ 0))]
  · intro hsum
    have hmem : Memℓp (fun n : ℕ ↦ ((n : ℝ) + 1) * v n) 2 :=
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr (by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow] using hsum)
    exact ⟨⟨fun n ↦ ((n : ℝ) + 1) * v n, hmem⟩, by
      ext n; exact mul_div_cancel_left₀ (v n) (by positivity : ((n : ℝ) + 1) ≠ 0)⟩

private lemma nat_add_one_rpow_sq (n : ℕ) (p : ℝ) :
    (((n : ℝ) + 1) ^ p) ^ 2 = ((n : ℝ) + 1) ^ (2 * p) := by
  rw [← Real.rpow_natCast (((n : ℝ) + 1) ^ p) 2, ← Real.rpow_mul (by positivity)]
  push_cast; ring_nf

private lemma summable_nat_add_one_rpow {p : ℝ} (hp : p < -1) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ p :=
  ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)).congr fun _ ↦ by push_cast; rfl

lemma memℓp_rpow_neg_gt_half {p : ℝ} (hp : p < -(1 / 2 : ℝ)) :
    Memℓp (fun n : ℕ ↦ ((n : ℝ) + 1) ^ p) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact (summable_nat_add_one_rpow (by linarith : 2 * p < -1)).congr
    fun n ↦ (nat_add_one_rpow_sq n p).symm

/-- Limit vector `v₀ = ((n + 1)^{-3/2})_{n ∈ ℕ} ∈ ℓ^2(ℕ, ℝ)` in Example 3.7(3) (L1116). -/
def boossBleeckerLimit : ℓ^2(ℕ, ℝ) :=
  ⟨fun n ↦ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)), memℓp_rpow_neg_gt_half (by norm_num)⟩

@[simp] theorem boossBleeckerLimit_apply (n : ℕ) :
    boossBleeckerLimit n = ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := rfl

/-- Approximating sequence `v_j = ((n + 1)^{-(3/2 + 1/(j+1))})_{n ∈ ℕ} ∈ ℓ^2(ℕ, ℝ)` (L1116). -/
def boossBleeckerSeq (j : ℕ) : ℓ^2(ℕ, ℝ) :=
  ⟨fun n ↦ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ) - 1 / ((j : ℝ) + 1)),
    memℓp_rpow_neg_gt_half (by have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := (by positivity); linarith)⟩

@[simp] theorem boossBleeckerSeq_apply (j n : ℕ) :
    boossBleeckerSeq j n = ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ) - 1 / ((j : ℝ) + 1)) := rfl

/-- **Example 3.7(3) (L1116–1118)**: `boossBleeckerLimit ∉ range boossBleeckerCLM`, every
`boossBleeckerSeq j ∈ range boossBleeckerCLM`, `boossBleeckerSeq j → boossBleeckerLimit`, and
`¬ IsClosed (range boossBleeckerCLM)`. -/
theorem boossBleecker_nonClosed_range :
    boossBleeckerLimit ∉ range boossBleeckerCLM ∧
    (∀ j : ℕ, boossBleeckerSeq j ∈ range boossBleeckerCLM) ∧
    Tendsto boossBleeckerSeq atTop (𝓝 boossBleeckerLimit) ∧
    ¬ IsClosed (range boossBleeckerCLM) := by
  have hrpow_wt : ∀ (n : ℕ) (p : ℝ),
      ((n : ℝ) + 1) ^ 2 * |((n : ℝ) + 1) ^ p| ^ 2 = ((n : ℝ) + 1) ^ (2 + 2 * p) := fun n p ↦ by
    rw [sq_abs, nat_add_one_rpow_sq, ← Real.rpow_natCast ((n : ℝ) + 1) 2,
      ← Real.rpow_add (by positivity)]
    push_cast; rfl
  have hnot : boossBleeckerLimit ∉ range boossBleeckerCLM := by
    rw [mem_range_boossBleeckerCLM_iff]; intro hsum
    have h1 : Summable fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := hsum.congr fun n ↦
      (hrpow_wt n (-(3 / 2 : ℝ))).trans (by norm_num [Real.rpow_neg_one])
    exact ((summable_nat_add_iff 1).not.mpr Real.not_summable_natCast_inv)
      (h1.congr fun _ ↦ by push_cast; rfl)
  have hmem : ∀ j : ℕ, boossBleeckerSeq j ∈ range boossBleeckerCLM := fun j ↦
    (mem_range_boossBleeckerCLM_iff _).mpr <|
      (summable_nat_add_one_rpow (p := 2 + 2 * (-(3 / 2 : ℝ) - 1 / ((j : ℝ) + 1)))
        (by have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := (by positivity); linarith)).congr
        fun n ↦ (hrpow_wt n _).symm
  have htend : Tendsto boossBleeckerSeq atTop (𝓝 boossBleeckerLimit) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have htsum : Tendsto (fun j : ℕ ↦ ∑' n : ℕ, ‖boossBleeckerSeq j n - boossBleeckerLimit n‖ ^ 2)
        atTop (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence
        (summable_nat_add_one_rpow (by norm_num : (-3 : ℝ) < -1)) (fun n ↦ ?_)
        (Eventually.of_forall fun j n ↦ ?_)
      · have hexp : Tendsto (fun j : ℕ ↦ -(3 / 2 : ℝ) - 1 / ((j : ℝ) + 1)) atTop
            (𝓝 (-(3 / 2 : ℝ))) := by
          simpa [one_div] using (tendsto_const_nhds (x := -(3 / 2 : ℝ))).sub
            tendsto_one_div_add_atTop_nhds_zero_nat
        have hrp := (Real.continuousAt_const_rpow (by positivity : ((n : ℝ) + 1) ≠ 0)).tendsto.comp
          hexp
        simpa using ((tendsto_sub_nhds_zero_iff.mpr hrp).norm.pow 2)
      · have hle : boossBleeckerSeq j n ≤ boossBleeckerLimit n := Real.rpow_le_rpow_of_exponent_le
          (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (by have : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := (by positivity); linarith)
        have hpos : 0 ≤ boossBleeckerSeq j n := by rw [boossBleeckerSeq_apply]; positivity
        have habs : |boossBleeckerSeq j n - boossBleeckerLimit n| ≤ boossBleeckerLimit n := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq
          (by rw [boossBleeckerLimit_apply, nat_add_one_rpow_sq]; norm_num)
    rw [tsum_zero] at htsum
    have hrpow := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / 2)).tendsto 0).comp
      htsum
    simp only [Function.comp_def, Real.zero_rpow (by positivity : (1 / 2 : ℝ) ≠ 0)] at hrpow
    refine hrpow.congr fun j ↦ ?_
    simpa [ENNReal.toReal_ofNat, Real.rpow_two, one_div] using
      (lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        (boossBleeckerSeq j - boossBleeckerLimit)).symm
  exact ⟨hnot, hmem, htend, fun hcl ↦ hnot (hcl.mem_of_tendsto htend (Eventually.of_forall hmem))⟩

/-- Standard coordinate Schauder basis of `ℓ^2(ℕ, ℝ)`. -/
def lpTwoStdBasis : SchauderBasis ℝ ℓ^2(ℕ, ℝ) :=
  (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 2) (by norm_num)).toSchauderBasis

/-- Infinite-dimensional `ℓ^2(ℕ, ℝ)` constant-rank linear constraint `g_i(x) = x_i` satisfying
`HoldsCRCPlus`. -/
theorem holdsCRCPlus_lpTwo_eval (x₀ : ℓ^2(ℕ, ℝ)) :
    HoldsCRCPlus lpTwoStdBasis (fun i (x : ℓ^2(ℕ, ℝ)) ↦ x i) univ x₀ univ univ := by
  have hg_eq : (fun i (x : ℓ^2(ℕ, ℝ)) ↦ x i) =
      fun i (x : ℓ^2(ℕ, ℝ)) ↦ lpTwoStdBasis.coord i x := by
    ext i x
    simp [lpTwoStdBasis, UnconditionalSchauderBasis.toSchauderBasis_coord,
      lp.unconditionalBasis_coord]
  rw [hg_eq]
  let g : ℕ → ℓ^2(ℕ, ℝ) → ℝ := fun i x ↦ lpTwoStdBasis.coord i x
  have hfg : ∀ x, (fun i ↦ fderiv ℝ (g i) x) = lpTwoStdBasis.coord :=
    fun _ ↦ funext fun i ↦ (lpTwoStdBasis.coord i).fderiv
  have hb_shrink : lpTwoStdBasis.IsShrinking :=
    lpTwoStdBasis.isShrinking_of_surjective_inclusionInDoubleDual
      (hilbert_surjective_inclusionInDoubleDual (H := ℓ^2(ℕ, ℝ)))
  let X₁ := closedFamilySpan lpTwoStdBasis.coord univ
  have hX₁ : IsClosed (X₁ : Set (StrongDual ℝ ℓ^2(ℕ, ℝ))) := isClosed_closedFamilySpan _ univ
  have htop : X₁ = ⊤ := by
    change (Submodule.span ℝ (lpTwoStdBasis.coord '' univ)).topologicalClosure = ⊤
    rw [image_univ]; exact lpTwoStdBasis.isShrinking_iff.mp hb_shrink
  let bDual : SchauderBasis ℝ (StrongDual ℝ ℓ^2(ℕ, ℝ)) := hb_shrink.dualBasis
  let eTop : StrongDual ℝ ℓ^2(ℕ, ℝ) ≃L[ℝ] X₁ := ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.id ℝ _).codRestrict X₁ fun _ ↦ htop ▸ Submodule.mem_top)
    X₁.subtypeL (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hB₀ : IsSubsetBasis lpTwoStdBasis.coord univ X₁ := by
    refine isSubsetBasis_of_schauderBasis (fun i hi ↦ mem_closedFamilySpan_of_mem _ hi)
      strictMono_id range_id (bDual.map eTop) fun k ↦ ?_
    rw [GeneralSchauderBasis.map_apply, id_eq]; exact SchauderBasis.IsShrinking.dualBasis_apply _ k
  have hCRC : HoldsCRC g univ x₀ univ univ := ⟨univ_mem, Subset.rfl,
    fun x _ ↦ by rw [hfg x]; exact hB₀,
    fun x _ ↦ by
      suffices ∀ (wx wx₀ : ℕ → StrongDual ℝ ℓ^2(ℕ, ℝ)),
          wx = lpTwoStdBasis.coord → wx₀ = lpTwoStdBasis.coord →
          ∃ z_x : closedFamilySpan wx univ ≃L[ℝ] closedFamilySpan wx₀ univ,
            ∀ i : (univ : Set ℕ),
              (z_x ⟨wx i.1, mem_closedFamilySpan_of_mem wx i.2⟩ : StrongDual ℝ ℓ^2(ℕ, ℝ)) =
                wx₀ i.1 from this _ _ (hfg x) (hfg x₀)
      rintro _ _ rfl rfl
      exact ⟨ContinuousLinearEquiv.refl ℝ X₁, fun _ ↦ rfl⟩⟩
  have hmem : ∀ e : ℓ^2(ℕ, ℝ), ∃ y : ℓ^2(ℕ, ℝ),
      HasSum (fun n ↦ zeroExtend univ (fun i : (univ : Set ℕ) ↦ lpTwoStdBasis.coord i.1 e) n •
        lpTwoStdBasis n) y (SummationFilter.conditional ℕ) := fun e ↦
    ⟨e, (lpTwoStdBasis.expansion e).congr_fun fun n ↦ by rw [zeroExtend_of_mem _ (mem_univ n)]⟩
  have hsurj : range (fun e : ℓ^2(ℕ, ℝ) ↦ (⟨fun i : (univ : Set ℕ) ↦ lpTwoStdBasis.coord i.1 e,
      hmem e⟩ : SubsetSeriesCoeffSpace (lpTwoStdBasis : ℕ → ℓ^2(ℕ, ℝ)) univ)) = univ := by
    rw [eq_univ_iff_forall]; intro c; refine ⟨SubsetSeriesCoeffSpace.sumCLM c, ?_⟩; ext i
    change lpTwoStdBasis.coord i.1 (SubsetSeriesCoeffSpace.sumCLM c) = c i
    rw [lpTwoStdBasis.coord_eq_of_hasSum (SubsetSeriesCoeffSpace.hasSum_sumCLM c) i.1,
      zeroExtend_of_mem _ i.2]
  have hBess₀ : IsSubsetBesselian hB₀ hX₁ := fun z ↦ by
    have hcoord : ∀ i : (univ : Set ℕ), hB₀.coord hX₁ i z =
        (z : StrongDual ℝ ℓ^2(ℕ, ℝ)) (lpTwoStdBasis i.1) := fun i ↦
      hB₀.coord_eq_of_hasSum
        (a := fun k : (univ : Set ℕ) ↦ (z : StrongDual ℝ ℓ^2(ℕ, ℝ)) (lpTwoStdBasis k.1)) hX₁
        ((bDual.expansion (z : StrongDual ℝ ℓ^2(ℕ, ℝ))).congr_fun fun n ↦ by
          rw [zeroExtend_of_mem _ (mem_univ n)]; simp [bDual]) i
    have hsum := ((hb_shrink.isHilbertian_iff_isBesselian_dualBasis).mp
      SchauderBasis.isHilbertian_lp_two) (z : StrongDual ℝ ℓ^2(ℕ, ℝ))
    exact ((Equiv.Set.univ ℕ).summable_iff.mpr hsum).congr fun i ↦ by
      dsimp [Function.comp_def, bDual]
      rw [SchauderBasis.IsShrinking.dualBasis_coord_apply, hcoord i]
  have hRefl := TauCeti.surjective_inclusionInDoubleDual_strongDual
    (hilbert_surjective_inclusionInDoubleDual (H := ℓ^2(ℕ, ℝ)))
  obtain ⟨hShrink, hBC⟩ :=
    (hB₀.reflexive_iff hX₁).mp (X₁.surjective_inclusionInDoubleDual hX₁ hRefl)
  refine ⟨hCRC, ?_⟩
  suffices ∀ w₀ : ℕ → StrongDual ℝ ℓ^2(ℕ, ℝ), w₀ = lpTwoStdBasis.coord →
      (let X₁' := closedFamilySpan w₀ univ
       let hX₁' := isClosed_closedFamilySpan w₀ univ
       (∃ hmem' : ∀ e : ℓ^2(ℕ, ℝ), ∃ y : ℓ^2(ℕ, ℝ),
           HasSum (fun n ↦ zeroExtend univ (fun i : (univ : Set ℕ) ↦ w₀ i.1 e) n •
             lpTwoStdBasis n) y (SummationFilter.conditional ℕ),
         IsClosed (range fun e : ℓ^2(ℕ, ℝ) ↦
           (⟨fun i : (univ : Set ℕ) ↦ w₀ i.1 e, hmem' e⟩ :
             SubsetSeriesCoeffSpace (lpTwoStdBasis : ℕ → ℓ^2(ℕ, ℝ)) univ))) ∧
       (∃ hB₀' : IsSubsetBasis w₀ univ X₁',
         IsSubsetShrinking hB₀' hX₁' ∧ IsSubsetBoundedlyComplete hB₀' hX₁' ∧
           IsSubsetBesselian hB₀' hX₁') ∧
       HasSubsetDualSection X₁') from this (fun i ↦ fderiv ℝ (g i) x₀) (hfg x₀)
  rintro _ rfl
  exact ⟨⟨hmem, hsurj ▸ isClosed_univ⟩, ⟨hB₀, hShrink, hBC, hBess₀⟩,
    hasSubsetDualSection_of_hilbert X₁ hX₁⟩

/-! ### 2. Proposition 4.1 (`\label{proposition:E1_representation}`) & Annihilator Duality -/

section Proposition41

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma isClosed_and_isCompl_of_idempotent {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (P : Z →L[ℝ] Z) (hP : ∀ z, P (P z) = P z) :
    IsClosed ((LinearMap.range P.toLinearMap) : Set Z) ∧
    IsCompl (LinearMap.range P.toLinearMap) (LinearMap.ker P.toLinearMap) := by
  have hfix : ∀ z, z ∈ LinearMap.range P.toLinearMap ↔ P z = z := fun z ↦
    ⟨by rintro ⟨w, rfl⟩; exact hP w, fun hz ↦ ⟨z, hz⟩⟩
  have hcl : ((LinearMap.range P.toLinearMap) : Set Z) =
      (LinearMap.ker (ContinuousLinearMap.id ℝ Z - P).toLinearMap : Set Z) := by
    ext z
    simp only [SetLike.mem_coe, hfix z, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
    exact eq_comm
  refine ⟨hcl ▸ (ContinuousLinearMap.id ℝ Z - P).isClosed_ker, IsCompl.of_eq ?_ ?_⟩
  · rw [Submodule.eq_bot_iff]; rintro z ⟨hz₁, hz₂⟩; exact ((hfix z).mp hz₁).symm.trans hz₂
  · rw [eq_top_iff]; intro z _
    refine Submodule.mem_sup.mpr ⟨P z, ⟨z, rfl⟩, z - P z, ?_, add_sub_cancel _ _⟩
    change P (z - P z) = 0; rw [map_sub, hP z, sub_self]

/-- Transparent predicate that `ι : StrongDual ℝ X₁ →L[ℝ] E` is a predual section of `X₁`. -/
abbrev IsDualSection (X₁ : Submodule ℝ (StrongDual ℝ E)) (ι : StrongDual ℝ X₁ →L[ℝ] E) : Prop :=
  ∀ (ψ : StrongDual ℝ X₁) (u : X₁), (u : StrongDual ℝ E) (ι ψ) = ψ u

/-- Transparent abbreviation for `spanc{Dg_i(x₀) | i ∈ J₁}`. -/
abbrev derivSpan (g : ℕ → E → ℝ) (x₀ : E) (J₁ : Set ℕ) : Submodule ℝ (StrongDual ℝ E) :=
  closedFamilySpan (fun i ↦ fderiv ℝ (g i) x₀) J₁

theorem isClosed_derivSpan (g : ℕ → E → ℝ) (x₀ : E) (J₁ : Set ℕ) :
    IsClosed (derivSpan g x₀ J₁ : Set (StrongDual ℝ E)) :=
  isClosed_closedFamilySpan _ J₁

/-- Joint kernel `⋂_{i ∈ J} ker (w_i)` of an indexed family of continuous linear functionals. -/
def jointKernel (w : ℕ → StrongDual ℝ E) (J : Set ℕ) : Submodule ℝ E :=
  ⨅ i ∈ J, LinearMap.ker (w i).toLinearMap

@[simp] theorem mem_jointKernel_iff {w : ℕ → StrongDual ℝ E} {J : Set ℕ} {v : E} :
    v ∈ jointKernel w J ↔ ∀ i ∈ J, w i v = 0 := by simp [jointKernel, Submodule.mem_iInf]

theorem isClosed_jointKernel (w : ℕ → StrongDual ℝ E) (J : Set ℕ) :
    IsClosed (jointKernel w J : Set E) := by
  have heq : (jointKernel w J : Set E) = ⋂ i ∈ J, (LinearMap.ker (w i).toLinearMap : Set E) := by
    ext v; simp
  exact heq ▸ isClosed_biInter fun i _ ↦ (w i).isClosed_ker

/-- `jointKernel w J` coincides with the preannihilator `⋂_{u ∈ spanc{w_i | i ∈ J}} ker u`. -/
theorem jointKernel_eq_iInf_closedFamilySpan (w : ℕ → StrongDual ℝ E) (J : Set ℕ) :
    jointKernel w J =
      ⨅ u : closedFamilySpan w J, LinearMap.ker (u : StrongDual ℝ E).toLinearMap := by
  ext v; simp only [mem_jointKernel_iff, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]
  exact ⟨fun hv u ↦ Submodule.topologicalClosure_minimal _
    (Submodule.span_le.mpr (by rintro _ ⟨i, hi, rfl⟩; exact hv i hi))
    (ContinuousLinearMap.apply ℝ ℝ v).isClosed_ker u.2,
    fun hv i hi ↦ hv ⟨w i, mem_closedFamilySpan_of_mem w hi⟩⟩

theorem jointKernel_eq_of_isSubsetBasis {w : ℕ → StrongDual ℝ E} {J₁ J₂ : Set ℕ}
    (hB : IsSubsetBasis w J₂ (closedFamilySpan w J₁)) :
    jointKernel w J₁ = jointKernel w J₂ := by
  rw [jointKernel_eq_iInf_closedFamilySpan w J₁, jointKernel_eq_iInf_closedFamilySpan w J₂,
    hB.eq_closedFamilySpan (isClosed_closedFamilySpan w J₁)]

/-- Coordinate Fréchet derivative formula for `f : E → SubsetSeriesCoeffSpace b J`. -/
theorem fderiv_coord_of_subsetCoeffSpace {b : SchauderBasis ℝ F} {J : Set ℕ}
    {f : E → SubsetSeriesCoeffSpace (b : ℕ → F) J} {g : ℕ → E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : ∀ i (hi : i ∈ J), g i =ᶠ[𝓝 x] fun z ↦ f z ⟨i, hi⟩)
    (i : J) :
    fderiv ℝ (g i.1) x = (SubsetSeriesCoeffSpace.evalCLM (b : ℕ → F) J i).comp (fderiv ℝ f x) :=
  (((SubsetSeriesCoeffSpace.evalCLM (b : ℕ → F) J i).hasFDerivAt.comp x
    hf.hasFDerivAt).congr_of_eventuallyEq (hg i.1 i.2)).fderiv

/-- `ker Df(x)` equals `jointKernel (Df_i(x)) J` and `ker D(sumCLM ∘ f)(x)`
(`\label{eq_derivative}`, L1249–1253). -/
theorem ker_fderiv_subsetCoeffSpace_eq_jointKernel {b : SchauderBasis ℝ F} {J : Set ℕ}
    {f : E → SubsetSeriesCoeffSpace (b : ℕ → F) J} {g : ℕ → E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : ∀ i (hi : i ∈ J), g i =ᶠ[𝓝 x] fun z ↦ f z ⟨i, hi⟩) :
    LinearMap.ker (fderiv ℝ f x).toLinearMap = jointKernel (fun i ↦ fderiv ℝ (g i) x) J ∧
    LinearMap.ker (fderiv ℝ (fun z ↦ SubsetSeriesCoeffSpace.sumCLM (f z)) x).toLinearMap =
      LinearMap.ker (fderiv ℝ f x).toLinearMap := by
  constructor
  · ext v; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mem_jointKernel_iff]
    refine ⟨fun hv i hi ↦ by
      rw [fderiv_coord_of_subsetCoeffSpace hf hg ⟨i, hi⟩, ContinuousLinearMap.comp_apply, hv,
        map_zero], fun hv ↦ ?_⟩
    ext i; have hi := hv i.1 i.2
    rwa [fderiv_coord_of_subsetCoeffSpace hf hg i, ContinuousLinearMap.comp_apply,
      SubsetSeriesCoeffSpace.evalCLM_apply] at hi
  · have hcomp_fd : fderiv ℝ (fun z ↦ SubsetSeriesCoeffSpace.sumCLM (f z)) x =
        (SubsetSeriesCoeffSpace.sumCLM (v := (b : ℕ → F)) (J := J)).comp (fderiv ℝ f x) :=
      ((SubsetSeriesCoeffSpace.sumCLM (v := (b : ℕ → F)) (J := J)).hasFDerivAt.comp x
        hf.hasFDerivAt).fderiv
    rw [hcomp_fd]
    ext v
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩; ext i
    have hc := b.coord_eq_of_hasSum (SubsetSeriesCoeffSpace.hasSum_sumCLM (fderiv ℝ f x v)) i.1
    rw [h, map_zero, zeroExtend_of_mem _ i.2] at hc; exact hc.symm

/-- Canonical restriction-evaluation operator `E →L[ℝ] StrongDual ℝ X₁` (`x ↦ (u ↦ u x)`). -/
def evalOnSubmoduleCLM (X₁ : Submodule ℝ (StrongDual ℝ E)) : E →L[ℝ] StrongDual ℝ X₁ :=
  (ContinuousLinearMap.precomp ℝ X₁.subtypeL).comp (NormedSpace.inclusionInDoubleDual ℝ E)

@[simp] theorem evalOnSubmoduleCLM_apply (X₁ : Submodule ℝ (StrongDual ℝ E)) (x : E) (u : X₁) :
    evalOnSubmoduleCLM X₁ x u = (u : StrongDual ℝ E) x := rfl

section DualSectionAPI

variable {w₀ : ℕ → StrongDual ℝ E} {J₁ J₂ : Set ℕ} {X₁ : Submodule ℝ (StrongDual ℝ E)}
  {ι : StrongDual ℝ X₁ →L[ℝ] E}

theorem evalOnSubmoduleCLM_dualSection (hι : IsDualSection X₁ ι) (ψ : StrongDual ℝ X₁) :
    evalOnSubmoduleCLM X₁ (ι ψ) = ψ := by ext u; exact hι ψ u

/-- Topological isomorphism `StrongDual ℝ X₁ ≃L[ℝ] LinearMap.range ι.toLinearMap` induced by `ι`. -/
def dualSectionEquiv (hι : IsDualSection X₁ ι) :
    StrongDual ℝ X₁ ≃L[ℝ] LinearMap.range ι.toLinearMap :=
  ContinuousLinearEquiv.equivOfInverse
    (ι.codRestrict (LinearMap.range ι.toLinearMap) fun ψ ↦ LinearMap.mem_range_self ι.toLinearMap ψ)
    ((evalOnSubmoduleCLM X₁).comp (LinearMap.range ι.toLinearMap).subtypeL)
    (fun ψ ↦ evalOnSubmoduleCLM_dualSection hι ψ)
    (by rintro ⟨_, ψ, rfl⟩; exact Subtype.ext (congrArg ι (evalOnSubmoduleCLM_dualSection hι ψ)))

@[simp] theorem dualSectionEquiv_apply_coe (hι : IsDualSection X₁ ι) (ψ : StrongDual ℝ X₁) :
    ((dualSectionEquiv hι ψ : LinearMap.range ι.toLinearMap) : E) = ι ψ := rfl

@[simp] theorem dualSectionEquiv_symm_apply (hι : IsDualSection X₁ ι)
    (e₁ : LinearMap.range ι.toLinearMap) :
    (dualSectionEquiv hι).symm e₁ = evalOnSubmoduleCLM X₁ (e₁ : E) := rfl

private lemma dualSection_proj_range_and_ker (hι : IsDualSection X₁ ι) :
    LinearMap.range (ι.comp (evalOnSubmoduleCLM X₁)).toLinearMap = LinearMap.range ι.toLinearMap ∧
    LinearMap.ker (ι.comp (evalOnSubmoduleCLM X₁)).toLinearMap =
      ⨅ u : X₁, LinearMap.ker (u : StrongDual ℝ E).toLinearMap :=
  ⟨le_antisymm (by rintro _ ⟨x, rfl⟩; exact ⟨evalOnSubmoduleCLM X₁ x, rfl⟩)
      (by rintro _ ⟨ψ, rfl⟩; exact ⟨ι ψ, by simp [evalOnSubmoduleCLM_dualSection hι ψ]⟩),
    by
      ext x; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.comp_apply, Submodule.mem_iInf]
      refine ⟨fun hx u ↦ ?_, fun hx ↦ ?_⟩
      · rw [← evalOnSubmoduleCLM_apply, ← hι (evalOnSubmoduleCLM X₁ x) u, hx, map_zero]
      · have hev : evalOnSubmoduleCLM X₁ x = 0 := by ext u; exact hx u
        rw [hev, map_zero]⟩

theorem isClosed_range_dualSection (hι : IsDualSection X₁ ι) :
    IsClosed ((LinearMap.range ι.toLinearMap) : Set E) := by
  obtain ⟨hr, -⟩ := dualSection_proj_range_and_ker hι
  rw [← hr]
  exact (isClosed_and_isCompl_of_idempotent (ι.comp (evalOnSubmoduleCLM X₁))
    fun x ↦ by simp [evalOnSubmoduleCLM_dualSection hι]).1

theorem isCompl_range_dualSection_iInf (hι : IsDualSection X₁ ι) :
    IsCompl (LinearMap.range ι.toLinearMap)
      (⨅ u : X₁, LinearMap.ker (u : StrongDual ℝ E).toLinearMap) := by
  obtain ⟨hr, hk⟩ := dualSection_proj_range_and_ker hι
  rw [← hr, ← hk]
  exact (isClosed_and_isCompl_of_idempotent (ι.comp (evalOnSubmoduleCLM X₁))
    fun x ↦ by simp [evalOnSubmoduleCLM_dualSection hι]).2

theorem isCompl_range_dualSection_jointKernel
    {ι' : StrongDual ℝ (closedFamilySpan w₀ J₁) →L[ℝ] E}
    (hι : IsDualSection (closedFamilySpan w₀ J₁) ι') :
    IsCompl (LinearMap.range ι'.toLinearMap) (jointKernel w₀ J₁) :=
  jointKernel_eq_iInf_closedFamilySpan w₀ J₁ ▸ isCompl_range_dualSection_iInf hι

/-- Dual basis vectors `Df_i(x₀)* ∈ E` (`i ∈ J₂`, zero outside `J₂`) realized via `ι`. -/
def dualBasisVec (hB₀ : IsSubsetBasis w₀ J₂ X₁) (hX₁ : IsClosed (X₁ : Set (StrongDual ℝ E)))
    (ι : StrongDual ℝ X₁ →L[ℝ] E) (i : ℕ) : E := by
  classical exact if hi : i ∈ J₂ then ι (hB₀.coord hX₁ ⟨i, hi⟩) else 0

@[simp] theorem dualBasisVec_of_mem (hB₀ : IsSubsetBasis w₀ J₂ X₁)
    (hX₁ : IsClosed (X₁ : Set (StrongDual ℝ E))) (ι : StrongDual ℝ X₁ →L[ℝ] E) {i : ℕ}
    (hi : i ∈ J₂) : dualBasisVec hB₀ hX₁ ι i = ι (hB₀.coord hX₁ ⟨i, hi⟩) := by
  classical simp [dualBasisVec, hi]

@[simp] theorem dualBasisVec_of_notMem (hB₀ : IsSubsetBasis w₀ J₂ X₁)
    (hX₁ : IsClosed (X₁ : Set (StrongDual ℝ E))) (ι : StrongDual ℝ X₁ →L[ℝ] E) {i : ℕ}
    (hi : i ∉ J₂) : dualBasisVec hB₀ hX₁ ι i = 0 := by
  classical simp [dualBasisVec, hi]

theorem dualBasisVec_mem_range (hB₀ : IsSubsetBasis w₀ J₂ X₁)
    (hX₁ : IsClosed (X₁ : Set (StrongDual ℝ E))) (ι : StrongDual ℝ X₁ →L[ℝ] E) {i : ℕ}
    (hi : i ∈ J₂) : dualBasisVec hB₀ hX₁ ι i ∈ LinearMap.range ι.toLinearMap :=
  dualBasisVec_of_mem hB₀ hX₁ ι hi ▸ ⟨hB₀.coord hX₁ ⟨i, hi⟩, rfl⟩

/-- **Biorthogonality (`\label{eq:zero:one}`, L1294–1299)**: `w₀ i (Df_j(x₀)*) = δ_{ij}`. -/
theorem apply_dualBasisVec (hB₀ : IsSubsetBasis w₀ J₂ X₁)
    (hX₁ : IsClosed (X₁ : Set (StrongDual ℝ E))) (hι : IsDualSection X₁ ι) (i j : J₂) :
    w₀ i.1 (dualBasisVec hB₀ hX₁ ι j.1) = if i = j then 1 else 0 := by
  rw [dualBasisVec_of_mem hB₀ hX₁ ι j.2]
  have h1 := hι (hB₀.coord hX₁ j) ⟨w₀ i.1, hB₀.mem_submodule i.2⟩
  change w₀ i.1 (ι (hB₀.coord hX₁ j)) = hB₀.coord hX₁ j ⟨w₀ i.1, hB₀.mem_submodule i.2⟩ at h1
  rw [h1]
  rcases eq_or_ne i j with rfl | hij
  · simp [hB₀.coord_apply_basis_self]
  · simp [hij, hB₀.coord_apply_basis_of_ne hX₁ (Ne.symm hij)]

/-- Conditional basis expansion `e₁ = ∑_{j ∈ J₂} w₀_j(e₁) Df_j(x₀)*` on `E₁ = range ι`. -/
theorem hasSum_dualBasisVec (hB₀ : IsSubsetBasis w₀ J₂ X₁)
    (hX₁ : IsClosed (X₁ : Set (StrongDual ℝ E))) (hShrink : IsSubsetShrinking hB₀ hX₁)
    (hι : IsDualSection X₁ ι) {e₁ : E} (he₁ : e₁ ∈ LinearMap.range ι.toLinearMap) :
    HasSum (fun n ↦ zeroExtend J₂ (fun j : J₂ ↦ w₀ j.1 e₁) n • dualBasisVec hB₀ hX₁ ι n) e₁
      (SummationFilter.conditional ℕ) := by
  obtain ⟨ψ, rfl⟩ := he₁
  by_cases hJ₂ : J₂.Finite
  · let _ : Fintype J₂ := hJ₂.fintype
    refine (hasSum_zeroExtend_of_finite (fun j : J₂ ↦ w₀ j.1 (ι ψ)) (ι ψ)).mpr ?_
    have hψ : ∑ j : J₂, w₀ j.1 (ι ψ) • hB₀.coord hX₁ j = ψ := hB₀.ext_strongDual hX₁ fun k ↦ by
      have hev := map_sum (ContinuousLinearMap.apply ℝ ℝ (⟨w₀ k.1, hB₀.mem_submodule k.2⟩ : X₁))
        (fun j : J₂ ↦ w₀ j.1 (ι ψ) • hB₀.coord hX₁ j) Finset.univ
      change (ContinuousLinearMap.apply ℝ ℝ (⟨w₀ k.1, hB₀.mem_submodule k.2⟩ : X₁)) _ = _
      rw [hev, Finset.sum_eq_single k]
      · simp [hB₀.coord_apply_basis_self, hι ψ ⟨w₀ k.1, hB₀.mem_submodule k.2⟩]
      · intro j _ hjk; simp [hB₀.coord_apply_basis_of_ne hX₁ hjk]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    have hmap := congrArg ι hψ; rw [map_sum] at hmap
    exact (Finset.sum_congr rfl fun j _ ↦ by
      rw [dualBasisVec_of_mem hB₀ hX₁ ι j.2, map_smul]).trans hmap
  · have hinf : J₂.Infinite := hJ₂
    classical
    let u : ℕ → ℕ := Nat.nth (· ∈ J₂)
    have hu : StrictMono u := Nat.nth_strictMono hinf
    have hrange : range u = J₂ := Nat.range_nth_of_infinite hinf
    let bX₁ := hB₀.toSchauderBasis hX₁ hu hrange
    have hb_shrink : bX₁.IsShrinking := by
      rw [bX₁.isShrinking_iff]
      have hr : range bX₁.coord = range (hB₀.coord hX₁) := by
        ext φ; simp only [mem_range]
        exact ⟨by rintro ⟨k, rfl⟩; exact ⟨⟨u k, hrange ▸ mem_range_self k⟩, rfl⟩,
          by rintro ⟨j, rfl⟩; obtain ⟨k, hk⟩ := (hrange.symm ▸ j.2 : j.1 ∈ range u)
             exact ⟨k, congrArg (hB₀.coord hX₁) (Subtype.ext hk)⟩⟩
      rwa [hr]
    refine (SubsetSeriesCoeffSpace.hasSum_zeroExtend_iff_comp hu hrange
      (fun j : J₂ ↦ w₀ j.1 (ι ψ)) (ι ψ)).mpr
      ((ι.hasSum (hb_shrink.dualBasis.expansion ψ)).congr_fun fun k ↦ ?_)
    rw [map_smul, SchauderBasis.IsShrinking.dualBasis_apply,
      SchauderBasis.IsShrinking.dualBasis_coord_apply,
      dualBasisVec_of_mem hB₀ hX₁ ι (hrange ▸ mem_range_self k)]
    exact congrArg (· • ι (bX₁.coord k)) (hι ψ (bX₁ k))

/-- `(Df_i(x₀)*)_{i ∈ J₂}` forms an `IsSubsetBasis` of `E₁ = spanc{Df_i(x₀)* | i ∈ J₂}`. -/
theorem isSubsetBasis_dualBasisVec (hB₀ : IsSubsetBasis w₀ J₂ X₁)
    (hX₁ : IsClosed (X₁ : Set (StrongDual ℝ E))) (hShrink : IsSubsetShrinking hB₀ hX₁)
    (hι : IsDualSection X₁ ι) :
    IsSubsetBasis (dualBasisVec hB₀ hX₁ ι) J₂ (LinearMap.range ι.toLinearMap) ∧
    LinearMap.range ι.toLinearMap = closedFamilySpan (dualBasisVec hB₀ hX₁ ι) J₂ := by
  have hB_dual : IsSubsetBasis (dualBasisVec hB₀ hX₁ ι) J₂ (LinearMap.range ι.toLinearMap) := by
    refine ⟨fun i hi ↦ dualBasisVec_mem_range hB₀ hX₁ ι hi, fun e₁ ↦
      ⟨fun j : J₂ ↦ w₀ j.1 (e₁ : E), hasSum_dualBasisVec hB₀ hX₁ hShrink hι e₁.2, fun a ha ↦ ?_⟩⟩
    ext i; have hw := (w₀ i.1).hasSum ha
    have hsingle : (fun n ↦ w₀ i.1 (zeroExtend J₂ a n • dualBasisVec hB₀ hX₁ ι n)) =
        Pi.single i.1 (a i) := funext fun n ↦ by
      by_cases hnJ : n ∈ J₂
      · rw [zeroExtend_of_mem _ hnJ, map_smul, smul_eq_mul,
          apply_dualBasisVec hB₀ hX₁ hι i ⟨n, hnJ⟩]
        rcases eq_or_ne n i.1 with rfl | hn
        · simp [Pi.single_eq_same]
        · have hne : i ≠ ⟨n, hnJ⟩ := fun h ↦ hn (congrArg Subtype.val h).symm
          simp [Pi.single_eq_of_ne hn, hne]
      · rw [zeroExtend_of_notMem _ hnJ, zero_smul, map_zero,
          Pi.single_eq_of_ne (by rintro rfl; exact hnJ i.2)]
    rw [hsingle] at hw
    exact tendsto_nhds_unique ((hasSum_pi_single i.1 (a i)).mono_left SummationFilter.le_atTop) hw
  exact ⟨hB_dual, hB_dual.eq_closedFamilySpan (isClosed_range_dualSection hι)⟩

theorem dualSynthesisCLM_eq_evalOnSubmoduleCLM {hB₀ : IsSubsetBasis w₀ J₂ X₁}
    {hX₁ : IsClosed (X₁ : Set (StrongDual ℝ E))} (hBess : IsSubsetBesselian hB₀ hX₁)
    (x : E) (α : lp (fun _ : J₂ ↦ ℝ) 2) (hα : ∀ j : J₂, α j = w₀ j.1 x) :
    hBess.dualSynthesisCLM α = evalOnSubmoduleCLM X₁ x :=
  hB₀.ext_strongDual hX₁ fun j ↦ by
    rw [IsSubsetBesselian.dualSynthesisCLM_apply_basis, hα j, evalOnSubmoduleCLM_apply]

end DualSectionAPI

/-- **Proposition 4.1 (`\label{proposition:E1_representation}`, L1134–1190)**:
reflexivity of `X₁`, closedness and dual subset-basis representation of `E₁ := range ι`, direct-sum
splitting `E = E₁ ⊕ ker Df(x₀)`, and `sumCLM (Df(x₀)(Df_i(x₀)*)) = b_i` when `J₂ = J₁`. -/
theorem proposition_E1_representation [CompleteSpace F]
    {b : SchauderBasis ℝ F} (hB : b.IsBesselian) {J₁ J₂ : Set ℕ} (hJ₂J₁ : J₂ ⊆ J₁)
    {f : E → SubsetSeriesCoeffSpace (b : ℕ → F) J₁} {g : ℕ → E → ℝ} {x₀ : E}
    (hf : DifferentiableAt ℝ f x₀) (hg : ∀ i (hi : i ∈ J₁), g i =ᶠ[𝓝 x₀] fun x ↦ f x ⟨i, hi⟩)
    (hB₀ : IsSubsetBasis (fun i ↦ fderiv ℝ (g i) x₀) J₂ (derivSpan g x₀ J₁))
    (hShrink : IsSubsetShrinking hB₀ (isClosed_derivSpan g x₀ J₁))
    (hBC : IsSubsetBoundedlyComplete hB₀ (isClosed_derivSpan g x₀ J₁))
    (hBess : IsSubsetBesselian hB₀ (isClosed_derivSpan g x₀ J₁))
    {ι : StrongDual ℝ (derivSpan g x₀ J₁) →L[ℝ] E} (hι : IsDualSection (derivSpan g x₀ J₁) ι) :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ (derivSpan g x₀ J₁)) ∧
    IsClosed ((LinearMap.range ι.toLinearMap) : Set E) ∧
    IsSubsetBasis (dualBasisVec hB₀ (isClosed_derivSpan g x₀ J₁) ι) J₂
      (LinearMap.range ι.toLinearMap) ∧
    LinearMap.range ι.toLinearMap =
      closedFamilySpan (dualBasisVec hB₀ (isClosed_derivSpan g x₀ J₁) ι) J₂ ∧
    LinearMap.ker (fderiv ℝ f x₀).toLinearMap = jointKernel (fun i ↦ fderiv ℝ (g i) x₀) J₁ ∧
    IsCompl (LinearMap.range ι.toLinearMap) (LinearMap.ker (fderiv ℝ f x₀).toLinearMap) ∧
    (∀ x : E, x - ι (hBess.dualSynthesisCLM
      (SubsetSeriesCoeffSpace.besselianRestrictLpTwo hB hJ₂J₁ (fderiv ℝ f x₀ x))) ∈
        LinearMap.ker (fderiv ℝ f x₀).toLinearMap) ∧
    (J₂ = J₁ → ∀ i : J₁, SubsetSeriesCoeffSpace.sumCLM
      (fderiv ℝ f x₀ (dualBasisVec hB₀ (isClosed_derivSpan g x₀ J₁) ι i.1)) = b i.1) := by
  let hX₁ := isClosed_derivSpan g x₀ J₁
  obtain ⟨hB_dual, hE₁_span⟩ := isSubsetBasis_dualBasisVec hB₀ hX₁ hShrink hι
  obtain ⟨hE₂_eq, -⟩ := ker_fderiv_subsetCoeffSpace_eq_jointKernel hf hg
  refine ⟨(hB₀.reflexive_iff hX₁).mpr ⟨hShrink, hBC⟩, isClosed_range_dualSection hι, hB_dual,
    hE₁_span, hE₂_eq, hE₂_eq ▸ isCompl_range_dualSection_jointKernel hι, fun x ↦ ?_,
    fun hJeq i ↦ ?_⟩
  · have hα : ∀ j : J₂,
        SubsetSeriesCoeffSpace.besselianRestrictLpTwo hB hJ₂J₁ (fderiv ℝ f x₀ x) j =
          fderiv ℝ (g j.1) x₀ x := fun j ↦ by
      rw [SubsetSeriesCoeffSpace.besselianRestrictLpTwo_apply]
      exact (congrArg (· x) (fderiv_coord_of_subsetCoeffSpace hf hg ⟨j.1, hJ₂J₁ j.2⟩)).symm
    rw [dualSynthesisCLM_eq_evalOnSubmoduleCLM hBess x _ hα, hE₂_eq, mem_jointKernel_iff]
    intro k hk
    change fderiv ℝ (g k) x₀ (x - ι (evalOnSubmoduleCLM (derivSpan g x₀ J₁) x)) = 0
    rw [map_sub, hι (evalOnSubmoduleCLM _ x) ⟨_, mem_closedFamilySpan_of_mem _ hk⟩,
      evalOnSubmoduleCLM_apply, sub_self]
  · subst hJeq; let d_i := dualBasisVec hB₀ hX₁ ι i.1
    have hsum := SubsetSeriesCoeffSpace.hasSum_sumCLM (fderiv ℝ f x₀ d_i)
    have heq_term : (fun n ↦ zeroExtend J₂ (fderiv ℝ f x₀ d_i) n • b n) =
        Pi.single i.1 (b i.1) := funext fun n ↦ by
      by_cases hnJ : n ∈ J₂
      · have hfd := congrArg (· d_i) (fderiv_coord_of_subsetCoeffSpace hf hg ⟨n, hnJ⟩)
        simp only [ContinuousLinearMap.comp_apply, SubsetSeriesCoeffSpace.evalCLM_apply] at hfd
        rw [zeroExtend_of_mem _ hnJ, ← hfd, apply_dualBasisVec hB₀ hX₁ hι ⟨n, hnJ⟩ i]
        rcases eq_or_ne n i.1 with rfl | hn
        · simp [Pi.single_eq_same]
        · have hne : (⟨n, hnJ⟩ : J₂) ≠ i := fun h ↦ hn (congrArg Subtype.val h)
          simp [Pi.single_eq_of_ne hn, hne]
      · rw [zeroExtend_of_notMem _ hnJ, zero_smul,
          Pi.single_eq_of_ne (by rintro rfl; exact hnJ i.2)]
    rw [heq_term] at hsum
    have hsingle : HasSum (Pi.single i.1 (b i.1)) (b i.1) (SummationFilter.conditional ℕ) :=
      (hasSum_pi_single i.1 (b i.1)).mono_left SummationFilter.le_atTop
    exact tendsto_nhds_unique hsum hsingle

/-- **Annihilator Identity (`X₁ = E₂^⊥`)**: `z ∈ closedFamilySpan w₀ J₁` iff `z` vanishes on
`jointKernel w₀ J₁`. -/
theorem mem_closedFamilySpan_iff_forall_jointKernel_eq_zero {w₀ : ℕ → StrongDual ℝ E}
    {J₁ J₂ : Set ℕ} (hB₀ : IsSubsetBasis w₀ J₂ (closedFamilySpan w₀ J₁))
    (hShrink : IsSubsetShrinking hB₀ (isClosed_closedFamilySpan w₀ J₁))
    (hBC : IsSubsetBoundedlyComplete hB₀ (isClosed_closedFamilySpan w₀ J₁))
    (hSect : HasSubsetDualSection (closedFamilySpan w₀ J₁)) (z : StrongDual ℝ E) :
    z ∈ closedFamilySpan w₀ J₁ ↔ ∀ v ∈ jointKernel w₀ J₁, z v = 0 := by
  let X₁ := closedFamilySpan w₀ J₁
  refine ⟨fun hz v hv ↦ (Submodule.mem_iInf _).mp (jointKernel_eq_iInf_closedFamilySpan w₀ J₁ ▸ hv)
    ⟨z, hz⟩, fun hz ↦ ?_⟩
  obtain ⟨ι, hι⟩ := hSect
  obtain ⟨u, hu⟩ := ((hB₀.reflexive_iff (isClosed_closedFamilySpan w₀ J₁)).mpr ⟨hShrink, hBC⟩)
    (z.comp ι)
  have hzu : z = (u : StrongDual ℝ E) := by
    ext x
    have hker : x - ι (evalOnSubmoduleCLM X₁ x) ∈ jointKernel w₀ J₁ := by
      rw [jointKernel_eq_iInf_closedFamilySpan]; refine (Submodule.mem_iInf _).mpr fun v ↦ ?_
      change (v : StrongDual ℝ E) (x - ι (evalOnSubmoduleCLM X₁ x)) = 0
      rw [map_sub, hι (evalOnSubmoduleCLM X₁ x) v, evalOnSubmoduleCLM_apply, sub_self]
    have hz_eq : z x = (z.comp ι) (evalOnSubmoduleCLM X₁ x) := sub_eq_zero.mp (by
      change z x - z (ι (evalOnSubmoduleCLM X₁ x)) = 0; rw [← map_sub]; exact hz _ hker)
    rw [hz_eq, ← hu, NormedSpace.dual_def, evalOnSubmoduleCLM_apply]
  exact hzu ▸ u.2

/-- Submodule form of the annihilator identity `X₁ = {z ∈ StrongDual ℝ E | ∀ v ∈ E₂, z v = 0}`. -/
theorem closedFamilySpan_eq_annihilator_jointKernel {w₀ : ℕ → StrongDual ℝ E} {J₁ J₂ : Set ℕ}
    (hB₀ : IsSubsetBasis w₀ J₂ (closedFamilySpan w₀ J₁))
    (hShrink : IsSubsetShrinking hB₀ (isClosed_closedFamilySpan w₀ J₁))
    (hBC : IsSubsetBoundedlyComplete hB₀ (isClosed_closedFamilySpan w₀ J₁))
    (hSect : HasSubsetDualSection (closedFamilySpan w₀ J₁)) :
    closedFamilySpan w₀ J₁ =
      ⨅ v ∈ jointKernel w₀ J₁, LinearMap.ker (ContinuousLinearMap.apply ℝ ℝ v).toLinearMap := by
  ext z; rw [mem_closedFamilySpan_iff_forall_jointKernel_eq_zero hB₀ hShrink hBC hSect z]
  simp [Submodule.mem_iInf]

/-- Direct `HoldsCRCPlus` specialization of `X₁ = E₂^⊥` (for §8 Proposition 8.3). -/
theorem HoldsCRCPlus.mem_closedFamilySpan_iff_forall_jointKernel_eq_zero
    {b : SchauderBasis ℝ F} {g : ℕ → E → ℝ} {J₁ : Set ℕ} {x₀ : E} {V : Set E} {J₂ : Set ℕ}
    (hCRCPlus : HoldsCRCPlus b g J₁ x₀ V J₂) (z : StrongDual ℝ E) :
    z ∈ derivSpan g x₀ J₁ ↔ ∀ v ∈ jointKernel (fun i ↦ fderiv ℝ (g i) x₀) J₁, z v = 0 := by
  obtain ⟨_, _, ⟨hB₀, hShrink, hBC, _⟩, hSect⟩ := hCRCPlus
  exact Papers.arxiv_2112_07460.mem_closedFamilySpan_iff_forall_jointKernel_eq_zero
    hB₀ hShrink hBC hSect z

end Proposition41

/-! ### 3. Remark 4.2 (Schur Property of `ℓ^1`) & Corollary 4.3 (Hilbert / Reflexive Splitting) -/

/-- **Remark 4.2 (Schur property of `ℓ^1(ℕ, ℝ)`)**: weak sequential and norm convergence agree. -/
theorem lpOne_tendsto_toWeakSpace_iff {u : ℕ → ℓ^1(ℕ, ℝ)} {y : ℓ^1(ℕ, ℝ)} :
    Tendsto (fun n ↦ toWeakSpace ℝ ℓ^1(ℕ, ℝ) (u n)) atTop (𝓝 (toWeakSpace ℝ ℓ^1(ℕ, ℝ) y)) ↔
      Tendsto u atTop (𝓝 y) :=
  lp.tendsto_toWeakSpace_iff_one

/-- **Remark 4.2 (L1199–1201)**: every reflexive subspace of `ℓ^1(ℕ, ℝ)` is finite-dimensional. -/
theorem finiteDimensional_of_reflexive_submodule_lpOne (S : Submodule ℝ ℓ^1(ℕ, ℝ))
    (hRefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ S)) : FiniteDimensional ℝ S := by
  refine FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one
    (isCompact_iff_isSeqCompact.mpr fun u hu ↦ ?_)
  obtain ⟨_, ⟨s, hs, rfl⟩, σ, hσ, hweakS⟩ := TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_closedBall hRefl 0 1) fun n ↦ ⟨u n, hu n, rfl⟩
  have hweak₁ : Tendsto (fun n ↦ toWeakSpace ℝ ℓ^1(ℕ, ℝ) (u (σ n) : ℓ^1(ℕ, ℝ))) atTop
      (𝓝 (toWeakSpace ℝ ℓ^1(ℕ, ℝ) (s : ℓ^1(ℕ, ℝ)))) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun φ ↦
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweakS (φ.comp S.subtypeL)
  exact ⟨s, hs, σ, hσ, tendsto_subtype_rng.mpr (lp.tendsto_of_tendsto_toWeakSpace_one hweak₁)⟩

/-- On a reflexive Banach space `E`, `HasSubsetDualSection X₁` holds iff `⋂_{u ∈ X₁} ker u` is
complemented (`README.md#formalization-notes` Item 2). -/
theorem hasSubsetDualSection_iff_exists_isCompl_of_reflexive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hRefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (X₁ : Submodule ℝ (StrongDual ℝ E)) :
    HasSubsetDualSection X₁ ↔ ∃ E₁ : Submodule ℝ E, IsClosed (E₁ : Set E) ∧
      IsCompl E₁ (⨅ u : X₁, LinearMap.ker (u : StrongDual ℝ E).toLinearMap) :=
  ⟨fun ⟨ι, hι⟩ ↦ ⟨LinearMap.range ι.toLinearMap, isClosed_range_dualSection hι,
      isCompl_range_dualSection_iInf hι⟩,
    fun ⟨_, hE₁, hCompl⟩ ↦ hasSubsetDualSection_of_reflexive_isCompl hRefl X₁ hE₁ rfl hCompl⟩

/-- **Corollary 4.3 on Hilbert Spaces (L1207–1222)**. -/
theorem hilbert_complemented_kernel_splitting
    {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {b : SchauderBasis ℝ F} (hB : b.IsBesselian) {J₁ J₂ : Set ℕ} (hJ₂J₁ : J₂ ⊆ J₁)
    {f : H → SubsetSeriesCoeffSpace (b : ℕ → F) J₁} {g : ℕ → H → ℝ} {x₀ : H}
    (hf : DifferentiableAt ℝ f x₀) (hg : ∀ i (hi : i ∈ J₁), g i =ᶠ[𝓝 x₀] fun x ↦ f x ⟨i, hi⟩)
    (hB₀ : IsSubsetBasis (fun i ↦ fderiv ℝ (g i) x₀) J₂ (derivSpan g x₀ J₁))
    (hBess : IsSubsetBesselian hB₀ (isClosed_derivSpan g x₀ J₁)) :
    ∃ ι : StrongDual ℝ (derivSpan g x₀ J₁) →L[ℝ] H,
      IsDualSection (derivSpan g x₀ J₁) ι ∧ IsClosed ((LinearMap.range ι.toLinearMap) : Set H) ∧
      LinearMap.range ι.toLinearMap =
        closedFamilySpan (dualBasisVec hB₀ (isClosed_derivSpan g x₀ J₁) ι) J₂ ∧
      IsCompl (LinearMap.range ι.toLinearMap) (LinearMap.ker (fderiv ℝ f x₀).toLinearMap) := by
  let hX₁ := isClosed_derivSpan g x₀ J₁
  have hRefl := TauCeti.surjective_inclusionInDoubleDual_strongDual
    (hilbert_surjective_inclusionInDoubleDual (H := H))
  obtain ⟨hShrink, hBC⟩ :=
    (hB₀.reflexive_iff hX₁).mp ((derivSpan g x₀ J₁).surjective_inclusionInDoubleDual hX₁ hRefl)
  obtain ⟨ι, hι⟩ := hasSubsetDualSection_of_hilbert (derivSpan g x₀ J₁) hX₁
  obtain ⟨_, hClosed, _, hSpan, _, hCompl, -, -⟩ :=
    proposition_E1_representation hB hJ₂J₁ hf hg hB₀ hShrink hBC hBess hι
  exact ⟨ι, hι, hClosed, hSpan, hCompl⟩

/-- **Repaired Corollary 4.3 on Reflexive Banach Spaces (L1207–1222; `README.md#formalization-notes`
Item 2)**. -/
theorem reflexive_complemented_kernel_splitting
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hRefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {b : SchauderBasis ℝ F} (hB : b.IsBesselian) {J₁ J₂ : Set ℕ} (hJ₂J₁ : J₂ ⊆ J₁)
    {f : E → SubsetSeriesCoeffSpace (b : ℕ → F) J₁} {g : ℕ → E → ℝ} {x₀ : E}
    (hf : DifferentiableAt ℝ f x₀) (hg : ∀ i (hi : i ∈ J₁), g i =ᶠ[𝓝 x₀] fun x ↦ f x ⟨i, hi⟩)
    (hB₀ : IsSubsetBasis (fun i ↦ fderiv ℝ (g i) x₀) J₂ (derivSpan g x₀ J₁))
    (hBess : IsSubsetBesselian hB₀ (isClosed_derivSpan g x₀ J₁))
    {E₀ : Submodule ℝ E} (hE₀ : IsClosed (E₀ : Set E))
    (hCompl₀ : IsCompl E₀ (LinearMap.ker (fderiv ℝ f x₀).toLinearMap)) :
    ∃ ι : StrongDual ℝ (derivSpan g x₀ J₁) →L[ℝ] E,
      IsDualSection (derivSpan g x₀ J₁) ι ∧ IsClosed ((LinearMap.range ι.toLinearMap) : Set E) ∧
      LinearMap.range ι.toLinearMap =
        closedFamilySpan (dualBasisVec hB₀ (isClosed_derivSpan g x₀ J₁) ι) J₂ ∧
      IsCompl (LinearMap.range ι.toLinearMap) (LinearMap.ker (fderiv ℝ f x₀).toLinearMap) := by
  let hX₁ := isClosed_derivSpan g x₀ J₁
  obtain ⟨hShrink, hBC⟩ := (hB₀.reflexive_iff hX₁).mp
    ((derivSpan g x₀ J₁).surjective_inclusionInDoubleDual hX₁
      (TauCeti.surjective_inclusionInDoubleDual_strongDual hRefl))
  obtain ⟨hker_eq, -⟩ := ker_fderiv_subsetCoeffSpace_eq_jointKernel hf hg
  obtain ⟨ι, hι⟩ := hasSubsetDualSection_of_reflexive_isCompl hRefl (derivSpan g x₀ J₁) hE₀
    (hker_eq.trans (jointKernel_eq_iInf_closedFamilySpan _ J₁)) hCompl₀
  obtain ⟨_, hClosed, _, hSpan, _, hCompl, -, -⟩ :=
    proposition_E1_representation hB hJ₂J₁ hf hg hB₀ hShrink hBC hBess hι
  exact ⟨ι, hι, hClosed, hSpan, hCompl⟩

/-! ### 4. Remark 4.4, Lemma 4.1 (`\label{lemma:basis2}`), and Remarks 4.5–4.6 -/

section Lemma41AndRemarks

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Remark 4.4 (`\label{remark:CRC_kernels}`, valid same-point kernel equality, L1224–1242)**. -/
theorem HoldsCRC.jointKernel_eq {g : ℕ → E → ℝ} {J₁ : Set ℕ} {x₀ : E} {V : Set E} {J₂ : Set ℕ}
    (hCRC : HoldsCRC g J₁ x₀ V J₂) {x : E} (hx : x ∈ V) :
    jointKernel (fun i ↦ fderiv ℝ (g i) x) J₁ = jointKernel (fun i ↦ fderiv ℝ (g i) x) J₂ :=
  jointKernel_eq_of_isSubsetBasis (hCRC.2.2.1 x hx)

/-- **Lemma 4.1 on `E₁` (`\label{lemma:basis2}` & Remark 4.5 `\label{coeficients1}`)**:
biorthogonal series on `E₁` (off `E₁` for `x ≠ x₀`, see `README.md#formalization-notes` Item 1). -/
theorem lemma_basis2_on_complement {g : ℕ → E → ℝ} {J₁ J₂ : Set ℕ} {x₀ : E}
    (hB₀ : IsSubsetBasis (fun i ↦ fderiv ℝ (g i) x₀) J₂ (derivSpan g x₀ J₁))
    (hShrink : IsSubsetShrinking hB₀ (isClosed_derivSpan g x₀ J₁))
    {ι : StrongDual ℝ (derivSpan g x₀ J₁) →L[ℝ] E} (hι : IsDualSection (derivSpan g x₀ J₁) ι)
    {e₁ : E} (he₁ : e₁ ∈ LinearMap.range ι.toLinearMap) (x : E) (i : ℕ) :
    HasSum (fun n ↦ zeroExtend J₂ (fun j : J₂ ↦ fderiv ℝ (g j.1) x₀ e₁) n *
        fderiv ℝ (g i) x (dualBasisVec hB₀ (isClosed_derivSpan g x₀ J₁) ι n))
      (fderiv ℝ (g i) x e₁) (SummationFilter.conditional ℕ) := by
  simpa [map_smul, smul_eq_mul] using
    (fderiv ℝ (g i) x).hasSum (hasSum_dualBasisVec hB₀ (isClosed_derivSpan g x₀ J₁) hShrink hι he₁)

/-- **Lemma 4.1 at `x₀` on all of `E` (`\label{lemma:basis2}`, `\label{coeficients2}`,
`\label{coeficients2aa}`, L1261–1456)**. -/
theorem lemma_basis2_at_basepoint {b : SchauderBasis ℝ F} {g : ℕ → E → ℝ} {J₁ J₂ : Set ℕ} {x₀ : E}
    (hJ₂J₁ : J₂ ⊆ J₁) (hB₀ : IsSubsetBasis (fun i ↦ fderiv ℝ (g i) x₀) J₂ (derivSpan g x₀ J₁))
    (hShrink : IsSubsetShrinking hB₀ (isClosed_derivSpan g x₀ J₁))
    {ι : StrongDual ℝ (derivSpan g x₀ J₁) →L[ℝ] E} (hι : IsDualSection (derivSpan g x₀ J₁) ι)
    (e : E) :
    (∀ i ∈ J₁, HasSum (fun n ↦ zeroExtend J₂ (fun j : J₂ ↦ fderiv ℝ (g j.1) x₀ e) n *
        fderiv ℝ (g i) x₀ (dualBasisVec hB₀ (isClosed_derivSpan g x₀ J₁) ι n))
      (fderiv ℝ (g i) x₀ e) (SummationFilter.conditional ℕ)) ∧
    (∀ {f : E → SubsetSeriesCoeffSpace (b : ℕ → F) J₁}, DifferentiableAt ℝ f x₀ →
      (∀ i (hi : i ∈ J₁), g i =ᶠ[𝓝 x₀] fun x ↦ f x ⟨i, hi⟩) →
      HasSum (fun n ↦ zeroExtend J₁ (fun j : J₁ ↦ fderiv ℝ (g j.1) x₀ e) n • b n)
        (SubsetSeriesCoeffSpace.sumCLM (fderiv ℝ f x₀ e)) (SummationFilter.conditional ℕ)) := by
  let e₁ : E := ι (evalOnSubmoduleCLM (derivSpan g x₀ J₁) e)
  have he₁ : e₁ ∈ LinearMap.range ι.toLinearMap := ⟨evalOnSubmoduleCLM _ e, rfl⟩
  have hw_eq : ∀ k ∈ J₁, fderiv ℝ (g k) x₀ e₁ = fderiv ℝ (g k) x₀ e := fun k hk ↦ by
    change fderiv ℝ (g k) x₀ (ι (evalOnSubmoduleCLM (derivSpan g x₀ J₁) e)) = fderiv ℝ (g k) x₀ e
    rw [hι (evalOnSubmoduleCLM _ e) ⟨_, mem_closedFamilySpan_of_mem _ hk⟩, evalOnSubmoduleCLM_apply]
  refine ⟨fun i hi ↦ ?_, fun {f} hf hg ↦ ?_⟩
  · have h1 := lemma_basis2_on_complement hB₀ hShrink hι he₁ x₀ i
    have hfun : (fun j : J₂ ↦ fderiv ℝ (g j.1) x₀ e₁) = fun j : J₂ ↦ fderiv ℝ (g j.1) x₀ e :=
      funext fun j ↦ hw_eq j.1 (hJ₂J₁ j.2)
    rwa [hfun, hw_eq i hi] at h1
  · refine (SubsetSeriesCoeffSpace.hasSum_sumCLM (fderiv ℝ f x₀ e)).congr_fun fun n ↦ ?_
    by_cases hn : n ∈ J₁
    · rw [zeroExtend_of_mem _ hn, zeroExtend_of_mem _ hn]
      have hfd := congrArg (· e) (fderiv_coord_of_subsetCoeffSpace hf hg ⟨n, hn⟩)
      simp only [ContinuousLinearMap.comp_apply, SubsetSeriesCoeffSpace.evalCLM_apply] at hfd
      exact congrArg (· • b n) hfd
    · rw [zeroExtend_of_notMem _ hn, zeroExtend_of_notMem _ hn]

end Lemma41AndRemarks

/-! ### 5. Proposition 4.4 (`\label{proposition:CRC_and_isomorphism}`) & Local Splitting -/

section Proposition44

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Transparent bundle of the local constant-rank splitting and topological isomorphism properties
of `Df(x)` at `x` relative to `E₁` (`\label{proposition:CRC_and_isomorphism}`). -/
abbrev HasLocalConstantRankSplitting (b : SchauderBasis ℝ F) (J₁ : Set ℕ)
    (f : E → SubsetSeriesCoeffSpace (b : ℕ → F) J₁) (E₁ : Submodule ℝ E) (x : E) : Prop :=
  IsCompl E₁ (LinearMap.ker (fderiv ℝ f x).toLinearMap) ∧
  LinearMap.range ((fderiv ℝ f x).comp E₁.subtypeL).toLinearMap =
    LinearMap.range (fderiv ℝ f x).toLinearMap ∧
  IsClosed ((LinearMap.range (fderiv ℝ f x).toLinearMap) :
    Set (SubsetSeriesCoeffSpace (b : ℕ → F) J₁)) ∧
  (∃ Y₂ : Submodule ℝ (SubsetSeriesCoeffSpace (b : ℕ → F) J₁),
    IsClosed (Y₂ : Set (SubsetSeriesCoeffSpace (b : ℕ → F) J₁)) ∧
    IsCompl (LinearMap.range (fderiv ℝ f x).toLinearMap) Y₂) ∧
  (∃ t_x : E₁ ≃L[ℝ] LinearMap.range (fderiv ℝ f x).toLinearMap,
    ∀ e₁ : E₁, (t_x e₁ : SubsetSeriesCoeffSpace (b : ℕ → F) J₁) = fderiv ℝ f x (e₁ : E))

/-- **Proposition 4.4 for a Given Predual Section (`\label{proposition:CRC_and_isomorphism}`,
L1523–1745)**: requiring only `b.IsBesselian`, `HoldsCRC`, `IsSubsetBesselian`, and `IsDualSection`,
`HasLocalConstantRankSplitting` holds on an open `U₀ ⊆ U ∩ V` containing `x₀`. -/
theorem proposition_CRC_and_isomorphism_of_dualSection
    {b : SchauderBasis ℝ F} (hB : b.IsBesselian) {J₁ J₂ : Set ℕ} {U V : Set E} {x₀ : E}
    {f : E → SubsetSeriesCoeffSpace (b : ℕ → F) J₁} (hf : ContDiffOn ℝ 1 f U)
    (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    {g : ℕ → E → ℝ} (hg : ∀ i (hi : i ∈ J₁), ∀ x ∈ U, g i x = f x ⟨i, hi⟩)
    (hCRC : HoldsCRC g J₁ x₀ V J₂)
    {hB₀ : IsSubsetBasis (fun i ↦ fderiv ℝ (g i) x₀) J₂ (derivSpan g x₀ J₁)}
    (hBess : IsSubsetBesselian hB₀ (isClosed_derivSpan g x₀ J₁))
    {ι : StrongDual ℝ (derivSpan g x₀ J₁) →L[ℝ] E} (hι : IsDualSection (derivSpan g x₀ J₁) ι) :
    ∃ U₀ : Set E, IsOpen U₀ ∧ x₀ ∈ U₀ ∧ U₀ ⊆ U ∩ V ∧
      ∀ x ∈ U₀, HasLocalConstantRankSplitting b J₁ f (LinearMap.range ι.toLinearMap) x := by
  let E₁ := LinearMap.range ι.toLinearMap
  let Y₁ := SubsetSeriesCoeffSpace (b : ℕ → F) J₁
  let _ : CompleteSpace E₁ := (isClosed_range_dualSection hι).completeSpace_coe
  have hfg_ev : ∀ x ∈ U, ∀ i (hi : i ∈ J₁), g i =ᶠ[𝓝 x] fun z ↦ f z ⟨i, hi⟩ := fun x hx i hi ↦
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun z hz ↦ hg i hi z hz
  have hfd_U : ∀ x ∈ U, DifferentiableAt ℝ f x := fun x hx ↦
    (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  let ev : StrongDual ℝ (derivSpan g x₀ J₁) ≃L[ℝ] E₁ := dualSectionEquiv hι
  let L₀ : Y₁ →L[ℝ] E₁ := ev.toContinuousLinearMap.comp
    (hBess.dualSynthesisCLM.comp (SubsetSeriesCoeffSpace.besselianRestrictLpTwo hB hCRC.2.1))
  let B : E → E₁ →L[ℝ] E₁ := fun x ↦ L₀.comp ((fderiv ℝ f x).comp E₁.subtypeL)
  have hB₀_id : B x₀ = ((1 : (E₁ →L[ℝ] E₁)ˣ) : E₁ →L[ℝ] E₁) := by
    ext e₁; refine congrArg Subtype.val (ev.symm.injective ?_)
    simp only [B, L₀, ev, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    refine dualSynthesisCLM_eq_evalOnSubmoduleCLM hBess (e₁ : E) _ fun j ↦ ?_
    rw [SubsetSeriesCoeffSpace.besselianRestrictLpTwo_apply]
    exact (congrArg (· (e₁ : E)) (fderiv_coord_of_subsetCoeffSpace (hfd_U x₀ hx₀U)
      (hfg_ev x₀ hx₀U) ⟨j.1, hCRC.2.1 j.2⟩)).symm
  have hB_cont : ContinuousAt B x₀ := ContinuousAt.clm_comp continuousAt_const
    (ContinuousAt.clm_comp
      ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hx₀U))
      continuousAt_const)
  have hunit_nhds : B ⁻¹' {T : E₁ →L[ℝ] E₁ | IsUnit T} ∈ 𝓝 x₀ :=
    hB_cont.preimage_mem_nhds (by rw [hB₀_id]; exact Units.nhds (1 : (E₁ →L[ℝ] E₁)ˣ))
  refine ⟨interior ((U ∩ V) ∩ B ⁻¹' {T : E₁ →L[ℝ] E₁ | IsUnit T}), isOpen_interior,
    mem_interior_iff_mem_nhds.mpr (inter_mem (inter_mem (hU.mem_nhds hx₀U) hCRC.1) hunit_nhds),
    interior_subset.trans inter_subset_left, fun x hxU₀ ↦ ?_⟩
  obtain ⟨⟨hxU, hxV⟩, u_x, hu_x⟩ := interior_subset hxU₀
  let B_inv : E₁ →L[ℝ] E₁ := ((u_x⁻¹ : (E₁ →L[ℝ] E₁)ˣ) : E₁ →L[ℝ] E₁)
  let L_x : Y₁ →L[ℝ] E₁ := B_inv.comp L₀
  have hL_left : ∀ e₁ : E₁, L_x (fderiv ℝ f x (e₁ : E)) = e₁ := fun e₁ ↦ by
    change B_inv (B x e₁) = e₁; rw [← hu_x]
    exact congrArg (fun T : E₁ →L[ℝ] E₁ ↦ T e₁) u_x.inv_mul
  have hB_inv_inj : Injective B_inv := fun a₁ a₂ h ↦
    (congrArg (fun T : E₁ →L[ℝ] E₁ ↦ T a₁) u_x.mul_inv).symm.trans
      ((congrArg ((u_x : (E₁ →L[ℝ] E₁)ˣ) : E₁ →L[ℝ] E₁) h).trans
        (congrArg (fun T : E₁ →L[ℝ] E₁ ↦ T a₂) u_x.mul_inv))
  have hL_ker : ∀ y : Y₁, L_x y = 0 → ∀ j : J₂, y ⟨j.1, hCRC.2.1 j.2⟩ = 0 := fun y hy j ↦ by
    have h0 := ev.injective ((hB_inv_inj (hy.trans (map_zero B_inv).symm)).trans (map_zero ev).symm)
    have hres0 := hBess.injective_dualSynthesisCLM (h0.trans (map_zero _).symm)
    rw [← SubsetSeriesCoeffSpace.besselianRestrictLpTwo_apply hB hCRC.2.1 y j]
    exact congrArg (fun z : lp (fun _ : J₂ ↦ ℝ) 2 ↦ z j) hres0
  have hproj_eq : ∀ v : E, fderiv ℝ f x v = fderiv ℝ f x (L_x (fderiv ℝ f x v) : E) := fun v ↦ by
    let e₁ : E₁ := L_x (fderiv ℝ f x v)
    have hdiff0 : L_x (fderiv ℝ f x (v - (e₁ : E))) = 0 := by
      rw [map_sub, map_sub, hL_left e₁, sub_self]
    have hj0 : v - (e₁ : E) ∈ jointKernel (fun i ↦ fderiv ℝ (g i) x) J₂ := by
      rw [mem_jointKernel_iff]; intro j hj
      have hfd := congrArg (· (v - (e₁ : E)))
        (fderiv_coord_of_subsetCoeffSpace (hfd_U x hxU) (hfg_ev x hxU) ⟨j, hCRC.2.1 hj⟩)
      simp only [ContinuousLinearMap.comp_apply, SubsetSeriesCoeffSpace.evalCLM_apply] at hfd
      exact hfd.trans (hL_ker _ hdiff0 ⟨j, hj⟩)
    rw [← hCRC.jointKernel_eq hxV] at hj0
    obtain ⟨hker_eq, -⟩ := ker_fderiv_subsetCoeffSpace_eq_jointKernel (hfd_U x hxU) (hfg_ev x hxU)
    rw [← hker_eq] at hj0
    exact sub_eq_zero.mp (by rw [← map_sub]; exact hj0)
  let P_E : E →L[ℝ] E := E₁.subtypeL.comp (L_x.comp (fderiv ℝ f x))
  have hPE_range : LinearMap.range P_E.toLinearMap = E₁ :=
    le_antisymm (by rintro _ ⟨v, rfl⟩; exact (L_x _).2)
      (by rintro v hv; exact ⟨v, congrArg Subtype.val (hL_left ⟨v, hv⟩)⟩)
  have hPE_ker : LinearMap.ker P_E.toLinearMap = LinearMap.ker (fderiv ℝ f x).toLinearMap := by
    ext v; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    refine ⟨fun hv ↦ ?_, fun hv ↦ by simp [P_E, hv]⟩
    have hv' : (L_x (fderiv ℝ f x v) : E) = 0 := hv
    rw [hproj_eq v, hv', map_zero]
  have hCompl_E : IsCompl E₁ (LinearMap.ker (fderiv ℝ f x).toLinearMap) := by
    rw [← hPE_range, ← hPE_ker]
    exact (isClosed_and_isCompl_of_idempotent P_E
      fun v ↦ congrArg Subtype.val (hL_left (L_x (fderiv ℝ f x v)))).2
  have hRange_eq : LinearMap.range ((fderiv ℝ f x).comp E₁.subtypeL).toLinearMap =
      LinearMap.range (fderiv ℝ f x).toLinearMap :=
    le_antisymm (by rintro _ ⟨e₁, rfl⟩; exact ⟨(e₁ : E), rfl⟩)
      (by rintro _ ⟨v, rfl⟩; exact ⟨L_x (fderiv ℝ f x v), (hproj_eq v).symm⟩)
  let M₁ : Submodule ℝ Y₁ := LinearMap.range (fderiv ℝ f x).toLinearMap
  let P_Y : Y₁ →L[ℝ] Y₁ := ((fderiv ℝ f x).comp E₁.subtypeL).comp L_x
  have hPY_id : ∀ y ∈ M₁, P_Y y = y := by rintro _ ⟨v, rfl⟩; exact (hproj_eq v).symm
  have hPY_range : LinearMap.range P_Y.toLinearMap = M₁ :=
    le_antisymm (by rintro _ ⟨y, rfl⟩; exact ⟨(L_x y : E), rfl⟩)
      (fun y hy ↦ ⟨y, hPY_id y hy⟩)
  obtain ⟨hM₁_closed, hCompl_Y⟩ := hPY_range ▸ isClosed_and_isCompl_of_idempotent P_Y
    fun y ↦ hPY_id (P_Y y) ⟨(L_x y : E), rfl⟩
  let t_x : E₁ ≃L[ℝ] M₁ := ContinuousLinearEquiv.equivOfInverse
    (((fderiv ℝ f x).comp E₁.subtypeL).codRestrict M₁ fun e₁ ↦ ⟨(e₁ : E), rfl⟩)
    (L_x.comp M₁.subtypeL) hL_left (fun y ↦ Subtype.ext (hPY_id y.1 y.2))
  exact ⟨hCompl_E, hRange_eq, hM₁_closed, ⟨_, P_Y.isClosed_ker, hCompl_Y⟩, ⟨t_x, fun _ ↦ rfl⟩⟩

/-- **Proposition 4.4 (`\label{proposition:CRC_and_isomorphism}`, L1523–1745)** under `CRC+`. -/
theorem proposition_CRC_and_isomorphism
    {b : SchauderBasis ℝ F} (hB : b.IsBesselian) {J₁ J₂ : Set ℕ} {U V : Set E} {x₀ : E}
    {f : E → SubsetSeriesCoeffSpace (b : ℕ → F) J₁} (hf : ContDiffOn ℝ 1 f U)
    (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    {g : ℕ → E → ℝ} (hg : ∀ i (hi : i ∈ J₁), ∀ x ∈ U, g i x = f x ⟨i, hi⟩)
    (hCRCPlus : HoldsCRCPlus b g J₁ x₀ V J₂) :
    ∃ (E₁ : Submodule ℝ E) (U₀ : Set E),
      IsClosed (E₁ : Set E) ∧ IsOpen U₀ ∧ x₀ ∈ U₀ ∧ U₀ ⊆ U ∩ V ∧
      ∀ x ∈ U₀, HasLocalConstantRankSplitting b J₁ f E₁ x := by
  obtain ⟨hCRC, _, ⟨_, _, _, hBess⟩, ⟨ι, hι⟩⟩ := hCRCPlus
  obtain ⟨U₀, hU₀_open, hx₀U₀, hU₀_sub, hU₀⟩ :=
    proposition_CRC_and_isomorphism_of_dualSection hB hf hU hx₀U hg hCRC hBess hι
  exact ⟨LinearMap.range ι.toLinearMap, U₀, isClosed_range_dualSection hι,
    hU₀_open, hx₀U₀, hU₀_sub, hU₀⟩

/-- Finite-`J₁` specialization of Proposition 4.4 under `HoldsCRC` alone (Remark 3.6 / 4.6). -/
theorem proposition_CRC_and_isomorphism_of_finite
    {b : SchauderBasis ℝ F} (hB : b.IsBesselian) {J₁ J₂ : Set ℕ} (hJ₁ : J₁.Finite)
    {U V : Set E} {x₀ : E} {f : E → SubsetSeriesCoeffSpace (b : ℕ → F) J₁}
    (hf : ContDiffOn ℝ 1 f U) (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    {g : ℕ → E → ℝ} (hg : ∀ i (hi : i ∈ J₁), ∀ x ∈ U, g i x = f x ⟨i, hi⟩)
    (hCRC : HoldsCRC g J₁ x₀ V J₂) :
    ∃ (E₁ : Submodule ℝ E) (U₀ : Set E),
      IsClosed (E₁ : Set E) ∧ IsOpen U₀ ∧ x₀ ∈ U₀ ∧ U₀ ⊆ U ∩ V ∧
      ∀ x ∈ U₀, HasLocalConstantRankSplitting b J₁ f E₁ x :=
  proposition_CRC_and_isomorphism hB hf hU hx₀U hg
    ((holdsCRCPlus_iff_holdsCRC_of_finite b g hJ₁ x₀ V J₂).mpr hCRC)

end Proposition44

end

end Papers.arxiv_2112_07460
