module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pourya Habib Zadeh, Suvrit Sra,
   "Introducing discrepancy values of matrices with application to bounding norms of
   commutators", arXiv:2111.11855v3, https://arxiv.org/abs/2111.11855v3, DOI:
   https://doi.org/10.1016/j.laa.2022.06.026. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11855.IteratedCommutators
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic

import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Counterexamples Refuting Equality of Higher-Order Commutator `argmax` Sets

Companion to `Papers/arxiv_2111_11855/IteratedCommutators.lean` covering the statement discrepancy
in Section 5.2 (`application.tex`, lines 519--521) of
*Introducing discrepancy values of matrices with application to bounding norms of commutators*
by Pourya Habib Zadeh and Suvrit Sra (`arXiv:2111.11855v3`).

* `not_argmax_eq_iteratedComm_three_five_left_and_five_alt`: for the positive-definite unitarily
  invariant norm $N = \|\cdot\|_{(1)} \vee \tfrac{16}{33}\|\cdot\|_{(3)}$ on $M_4(\mathbb{C})$ and
  $A = B = \mathrm{diag}(2, 1, -1, -2)$, $R_2(\pi/4)_{0,3} \oplus I_2$ lies in $\argmax f_2$ and
  $\argmax f_3$ but not in $\argmax f_1$.
* `not_argmax_eq_iteratedComm_five_left_five_alt`: for
  $N = \|\cdot\|_{(1)} \vee \tfrac{10}{21}\|\cdot\|_{(3)}$ on $M_4(\mathbb{C})$,
  $A = \mathrm{diag}(2, 1, -1, -2)$, and $B = \mathrm{diag}(1, 1, -1, -1)$,
  $R_2(\pi/4)_{0,3} \oplus I_2$ lies in $\argmax f_2$ but not in $\argmax f_3$.
-/

public section
noncomputable section

open scoped Matrix BigOperators

namespace Papers.arxiv_2111_11855

open Matrix

section HigherOrderMaximizerCounterexamples

private def weightedMaxKyFanSeminorm (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    TauCeti.UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)) where
  toFun T := max (TauCeti.UnitarilyInvariantSeminorm.kyFan ℂ _ _ 1 T)
    (c * TauCeti.UnitarilyInvariantSeminorm.kyFan ℂ _ _ 3 T)
  map_zero' := by simp
  add_le' x y := max_le
    (le_trans (map_add_le_add _ x y) (add_le_add (le_max_left _ _) (le_max_left _ _)))
    (by
      have h3 := map_add_le_add (TauCeti.UnitarilyInvariantSeminorm.kyFan ℂ
        (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)) 3) x y
      calc c * TauCeti.UnitarilyInvariantSeminorm.kyFan ℂ _ _ 3 (x + y)
          ≤ c * (TauCeti.UnitarilyInvariantSeminorm.kyFan ℂ _ _ 3 x +
              TauCeti.UnitarilyInvariantSeminorm.kyFan ℂ _ _ 3 y) :=
            mul_le_mul_of_nonneg_left h3 hc
        _ = c * TauCeti.UnitarilyInvariantSeminorm.kyFan ℂ _ _ 3 x +
              c * TauCeti.UnitarilyInvariantSeminorm.kyFan ℂ _ _ 3 y := by ring
        _ ≤ max _ _ + max _ _ := add_le_add (le_max_right _ _) (le_max_right _ _))
  neg' x := by simp
  smul' a x := by
    simp only [map_smul_eq_mul]
    rw [← mul_assoc, mul_comm c ‖a‖, mul_assoc, ← mul_max_of_nonneg _ _ (norm_nonneg a)]
  map_linearIsometryEquiv_comp_comp' U V A :=
    congrArg₂ max
      ((TauCeti.UnitarilyInvariantSeminorm.kyFan ℂ _ _ 1).map_linearIsometryEquiv_comp_comp U V A)
      (congrArg (c * ·)
        ((TauCeti.UnitarilyInvariantSeminorm.kyFan ℂ _ _ 3).map_linearIsometryEquiv_comp_comp
          U V A))

private lemma weightedMaxKyFanSeminorm_pos_def (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    ∀ T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n),
      T ≠ 0 → weightedMaxKyFanSeminorm c hc n T ≠ 0 := by
  intro T hT
  have hclm : LinearMap.toContinuousLinearMap T ≠ 0 :=
    fun h ↦ hT (LinearMap.ext fun x ↦ DFunLike.congr_fun h x)
  have hpos : 0 < T.singularValues 0 := by
    rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
    exact norm_pos_iff.mpr hclm
  have h1 : 0 < TauCeti.UnitarilyInvariantSeminorm.kyFan ℂ
      (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)) 1 T := by
    rw [TauCeti.UnitarilyInvariantSeminorm.kyFan_apply,
      show T.kyFanSum 1 = T.singularValues 0 by simp [LinearMap.kyFanSum_succ]]
    exact hpos
  have hle : TauCeti.UnitarilyInvariantSeminorm.kyFan ℂ _ _ 1 T ≤
      weightedMaxKyFanSeminorm c hc n T := le_max_left _ _
  linarith

private lemma weightedMaxKyFanSeminorm_eval_four (c : ℝ) (hc : 0 ≤ c)
    (X : Matrix (Fin 4) (Fin 4) ℂ) {a b : ℝ}
    (hsv : singularValuesVec X = ![a, a, b, b]) :
    weightedMaxKyFanSeminorm c hc 4 (toEuclideanLin X) = max a (c * (2 * a + b)) := by
  change max (TauCeti.UnitarilyInvariantSeminorm.kyFan ℂ _ _ 1 (toEuclideanLin X))
    (c * TauCeti.UnitarilyInvariantSeminorm.kyFan ℂ _ _ 3 (toEuclideanLin X)) = _
  rw [TauCeti.UnitarilyInvariantSeminorm.kyFan_apply,
    TauCeti.UnitarilyInvariantSeminorm.kyFan_apply, ← kyFanNorm_def, ← kyFanNorm_def,
    kyFanNorm_eq_prefixSum_singularValuesVec, kyFanNorm_eq_prefixSum_singularValuesVec, hsv]
  have hp1 : TauCeti.prefixSum 1 ![a, a, b, b] = a := by
    rw [TauCeti.prefixSum_succ (by decide : 0 < 4), TauCeti.prefixSum_zero, zero_add]; rfl
  have hp3 : TauCeti.prefixSum 3 ![a, a, b, b] = 2 * a + b := by
    rw [TauCeti.prefixSum_succ (by decide : 2 < 4), TauCeti.prefixSum_succ (by decide : 1 < 4),
      TauCeti.prefixSum_succ (by decide : 0 < 4), TauCeti.prefixSum_zero, zero_add]
    change a + a + b = 2 * a + b; ring
  rw [hp1, hp3]

private lemma half_sqrt_two_sq' : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2 = 1 / 2 := by
  rw [sq, ← Complex.ofReal_mul]
  have hsq : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [hsq]; norm_num

private def halfSqrt2C : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)

private lemma halfSqrt2C_star : starRingEnd ℂ halfSqrt2C = halfSqrt2C :=
  Complex.conj_ofReal _

private lemma halfSqrt2C_mul : halfSqrt2C * halfSqrt2C = 1 / 2 := by
  rw [halfSqrt2C, ← sq]; exact half_sqrt_two_sq'

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := fun i ↦ by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma funext_fin4 {α : Type*} {f g : Fin 4 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g :=
  funext (forall_fin4 h0 h1 h2 h3)

private lemma fin4_vec0 {α : Type*} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
private lemma fin4_vec1 {α : Type*} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
private lemma fin4_vec2 {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
private lemma fin4_vec3 {α : Type*} (a b c d : α) : ![a, b, c, d] 3 = d := rfl
private lemma fin4_rev0 : (0 : Fin 4).rev = 3 := rfl
private lemma fin4_rev1 : (1 : Fin 4).rev = 2 := rfl
private lemma fin4_rev2 : (2 : Fin 4).rev = 1 := rfl
private lemma fin4_rev3 : (3 : Fin 4).rev = 0 := rfl

private lemma fin4_ne_rev (i : Fin 4) : i ≠ i.rev := by fin_cases i <;> decide

private lemma pairedBlock_mul_fin4 (α₁ β₁ α₂ β₂ : Fin 4 → ℂ) :
    pairedBlock α₁ β₁ * pairedBlock α₂ β₂ =
      pairedBlock (fun i ↦ α₁ i * α₂ i + β₁ i * β₂ i.rev)
        (fun i ↦ α₁ i * β₂ i + β₁ i * α₂ i.rev) := by
  have hα :
      (fun i : Fin 4 ↦ if i = i.rev then α₁ i * α₂ i else α₁ i * α₂ i + β₁ i * β₂ i.rev) =
        fun i : Fin 4 ↦ α₁ i * α₂ i + β₁ i * β₂ i.rev := by
    ext i; simp only [fin4_ne_rev, ↓reduceIte]
  rw [pairedBlock_mul, hα]

private lemma pairedBlock_conjTranspose_fin4 (α β : Fin 4 → ℂ) :
    (pairedBlock α β)ᴴ =
      pairedBlock (fun i ↦ star (α i)) (fun i ↦ star (β i.rev)) := by
  ext i j
  simp only [conjTranspose_apply, pairedBlock_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
  · have hji : j ≠ i := Ne.symm hij
    by_cases hjrev : j = i.rev
    · subst hjrev; simp only [hji, hij, Fin.rev_rev, ↓reduceIte]
    · have hirev : i ≠ j.rev := fun h ↦ hjrev (by rw [h, Fin.rev_rev])
      simp [hji, hij, hjrev, hirev]

private def outerPairRotation4Mat : Matrix (Fin 4) (Fin 4) ℂ :=
  pairedBlock ![halfSqrt2C, 1, 1, halfSqrt2C] ![-halfSqrt2C, 0, 0, halfSqrt2C]

private lemma outerPairRotation4Mat_conj :
    outerPairRotation4Matᴴ =
      pairedBlock ![halfSqrt2C, 1, 1, halfSqrt2C] ![halfSqrt2C, 0, 0, -halfSqrt2C] := by
  rw [outerPairRotation4Mat, pairedBlock_conjTranspose_fin4]
  have hs : star halfSqrt2C = halfSqrt2C := halfSqrt2C_star
  congr 1 <;> refine funext_fin4 ?_ ?_ ?_ ?_ <;>
    · repeat (first | rw [fin4_rev0] | rw [fin4_rev1] | rw [fin4_rev2] | rw [fin4_rev3] |
        rw [fin4_vec0] | rw [fin4_vec1] | rw [fin4_vec2] | rw [fin4_vec3] |
        rw [star_neg] | rw [star_one] | rw [star_zero] | rw [hs])

private lemma outerPairRotation4Mat_mem : outerPairRotation4Mat ∈ unitaryGroup (Fin 4) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, outerPairRotation4Mat_conj,
    outerPairRotation4Mat, pairedBlock_mul_fin4]
  have hc2 : halfSqrt2C * halfSqrt2C = 1 / 2 := halfSqrt2C_mul
  rw [← diagonal_one, ← pairedBlock_diagonal]
  congr 1 <;> refine funext_fin4 ?_ ?_ ?_ ?_ <;>
    · simp only [Pi.zero_apply, fin4_rev0, fin4_rev1, fin4_rev2, fin4_rev3,
        fin4_vec0, fin4_vec1, fin4_vec2, fin4_vec3]
      first | linear_combination 2 * hc2 | ring

private def outerPairRotation4 : unitaryGroup (Fin 4) ℂ :=
  ⟨outerPairRotation4Mat, outerPairRotation4Mat_mem⟩

private lemma pairedBlock_comm_fin4 (α₁ β₁ α₂ β₂ : Fin 4 → ℂ) :
    ⁅pairedBlock α₁ β₁, pairedBlock α₂ β₂⁆ =
      pairedBlock
        (fun i ↦ β₁ i * β₂ i.rev - β₂ i * β₁ i.rev)
        (fun i ↦ (α₁ i - α₁ i.rev) * β₂ i + β₁ i * (α₂ i.rev - α₂ i)) := by
  rw [Ring.lie_def, pairedBlock_mul, pairedBlock_mul]
  ext i j
  have hc : i ≠ i.rev := fin4_ne_rev i
  simp only [Matrix.sub_apply, pairedBlock_apply]
  by_cases hij : i = j
  · subst hij; simp only [hc, ↓reduceIte]; ring
  · by_cases hjrev : j = i.rev
    · subst hjrev; simp only [hij, ↓reduceIte]; ring
    · simp [hij, hjrev]

private lemma outerPairRotation4_conj_diag_anti (d : Fin 4 → ℝ) (hd : d 0 + d 3 = 0) :
    outerPairRotation4.1 * diagonal (fun i ↦ (d i : ℂ)) * outerPairRotation4.1ᴴ =
      pairedBlock ![0, (d 1 : ℂ), (d 2 : ℂ), 0] ![(d 0 : ℂ), 0, 0, (d 0 : ℂ)] := by
  have hd3 : (d 3 : ℂ) = -(d 0 : ℂ) := by
    have := congrArg (Complex.ofReal : ℝ → ℂ) hd
    push_cast at this
    exact eq_neg_of_add_eq_zero_right this
  have hc2 : halfSqrt2C * halfSqrt2C = 1 / 2 := halfSqrt2C_mul
  change outerPairRotation4Mat * diagonal (fun i ↦ (d i : ℂ)) * outerPairRotation4Matᴴ = _
  rw [outerPairRotation4Mat_conj, outerPairRotation4Mat, ← pairedBlock_diagonal,
    pairedBlock_mul_fin4, pairedBlock_mul_fin4]
  congr 1 <;> refine funext_fin4 ?_ ?_ ?_ ?_ <;>
    · simp only [Pi.zero_apply, fin4_rev0, fin4_rev1, fin4_rev2, fin4_rev3,
        fin4_vec0, fin4_vec1, fin4_vec2, fin4_vec3, hd3]
      first | linear_combination 2 * (d 0 : ℂ) * hc2 | ring

private lemma singularValuesVec_pairedBlock_zero_outer4 {s : ℝ} (hs : 0 ≤ s)
    (b0 b3 : ℂ) (hb0 : ‖b0‖ = s) (hb3 : ‖b3‖ = s) :
    singularValuesVec (pairedBlock (0 : Fin 4 → ℂ) ![b0, 0, 0, b3]) = ![s, s, 0, 0] := by
  rw [singularValuesVec_pairedBlock_zero]
  refine decSort_eq_of_pairPerm (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [hs])
    fun i ↦ ?_
  have hp0 : pairPerm 4 0 = 0 := pairPerm_even (n := 4) (r := 0)
  have hp1 : pairPerm 4 1 = 3 := pairPerm_odd (n := 4) (r := 0)
  have hp2 : pairPerm 4 2 = 1 := pairPerm_even (n := 4) (r := 1)
  have hp3 : pairPerm 4 3 = 2 := pairPerm_odd (n := 4) (r := 1)
  fin_cases i
  · simp [hp0, hb0]
  · simp [hp1, hb3]
  · simp [hp2]
  · simp [hp3]

private lemma argmax_fin4_diag_values (a₁ d₀ d₁ : ℝ) (hd₀ : 0 ≤ d₀) :
    let α : Fin 4 → ℂ := ![(2 : ℂ), (a₁ : ℂ), -(a₁ : ℂ), -2]
    let M : Matrix (Fin 4) (Fin 4) ℂ :=
      pairedBlock ![0, (d₁ : ℂ), -(d₁ : ℂ), 0] ![(d₀ : ℂ), 0, 0, (d₀ : ℂ)]
    singularValuesVec ⁅diagonal α, ⁅diagonal α, M⁆⁆ =
        ![16 * d₀, 16 * d₀, 0, 0] ∧
      singularValuesVec ⁅diagonal α, ⁅diagonal α, ⁅diagonal α, ⁅diagonal α, M⁆⁆⁆⁆ =
        ![256 * d₀, 256 * d₀, 0, 0] ∧
      singularValuesVec ⁅diagonal α, ⁅M, ⁅M, ⁅M, diagonal α⁆⁆⁆⁆ =
        ![64 * d₀ ^ 3, 64 * d₀ ^ 3, 0, 0] := by
  intro α M
  have hM1 : ⁅diagonal α, M⁆ = pairedBlock 0 ![(4 * d₀ : ℂ), 0, 0, -(4 * d₀ : ℂ)] := by
    rw [← pairedBlock_diagonal, pairedBlock_comm_fin4]
    congr 1 <;> refine funext_fin4 ?_ ?_ ?_ ?_ <;>
      · simp only [α, Pi.zero_apply, fin4_rev0, fin4_rev1, fin4_rev2, fin4_rev3,
          fin4_vec0, fin4_vec1, fin4_vec2, fin4_vec3]
        ring
  have hM2 : ⁅diagonal α, ⁅diagonal α, M⁆⁆ =
      pairedBlock 0 ![(16 * d₀ : ℂ), 0, 0, (16 * d₀ : ℂ)] := by
    rw [hM1, ← pairedBlock_diagonal, pairedBlock_comm_fin4]
    congr 1 <;> refine funext_fin4 ?_ ?_ ?_ ?_ <;>
      · simp only [α, Pi.zero_apply, fin4_rev0, fin4_rev1, fin4_rev2, fin4_rev3,
          fin4_vec0, fin4_vec1, fin4_vec2, fin4_vec3]
        ring
  have hM4 : ⁅diagonal α, ⁅diagonal α, ⁅diagonal α, ⁅diagonal α, M⁆⁆⁆⁆ =
      pairedBlock 0 ![(256 * d₀ : ℂ), 0, 0, (256 * d₀ : ℂ)] := by
    rw [hM2, ← pairedBlock_diagonal, pairedBlock_comm_fin4, pairedBlock_comm_fin4]
    congr 1 <;> refine funext_fin4 ?_ ?_ ?_ ?_ <;>
      · simp only [α, Pi.zero_apply, fin4_rev0, fin4_rev1, fin4_rev2, fin4_rev3,
          fin4_vec0, fin4_vec1, fin4_vec2, fin4_vec3]
        ring
  have hR1 : ⁅M, diagonal α⁆ = pairedBlock 0 ![-(4 * d₀ : ℂ), 0, 0, (4 * d₀ : ℂ)] := by
    rw [← pairedBlock_diagonal, pairedBlock_comm_fin4]
    congr 1 <;> refine funext_fin4 ?_ ?_ ?_ ?_ <;>
      · simp only [α, Pi.zero_apply, fin4_rev0, fin4_rev1, fin4_rev2, fin4_rev3,
          fin4_vec0, fin4_vec1, fin4_vec2, fin4_vec3]
        ring
  have hR2 : ⁅M, ⁅M, diagonal α⁆⁆ =
      pairedBlock ![(8 * d₀ ^ 2 : ℂ), 0, 0, -(8 * d₀ ^ 2 : ℂ)] 0 := by
    rw [hR1, pairedBlock_comm_fin4]
    congr 1 <;> refine funext_fin4 ?_ ?_ ?_ ?_ <;>
      · simp only [Pi.zero_apply, fin4_rev0, fin4_rev1, fin4_rev2, fin4_rev3,
          fin4_vec0, fin4_vec1, fin4_vec2, fin4_vec3]
        ring
  have hR3 : ⁅M, ⁅M, ⁅M, diagonal α⁆⁆⁆ =
      pairedBlock 0 ![-(16 * d₀ ^ 3 : ℂ), 0, 0, (16 * d₀ ^ 3 : ℂ)] := by
    rw [hR2, pairedBlock_comm_fin4]
    congr 1 <;> refine funext_fin4 ?_ ?_ ?_ ?_ <;>
      · simp only [Pi.zero_apply, fin4_rev0, fin4_rev1, fin4_rev2, fin4_rev3,
          fin4_vec0, fin4_vec1, fin4_vec2, fin4_vec3]
        ring
  have hR4 : ⁅diagonal α, ⁅M, ⁅M, ⁅M, diagonal α⁆⁆⁆⁆ =
      pairedBlock 0 ![-(64 * d₀ ^ 3 : ℂ), 0, 0, -(64 * d₀ ^ 3 : ℂ)] := by
    rw [hR3, ← pairedBlock_diagonal, pairedBlock_comm_fin4]
    congr 1 <;> refine funext_fin4 ?_ ?_ ?_ ?_ <;>
      · simp only [α, Pi.zero_apply, fin4_rev0, fin4_rev1, fin4_rev2, fin4_rev3,
          fin4_vec0, fin4_vec1, fin4_vec2, fin4_vec3]
        ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hM2]
    exact singularValuesVec_pairedBlock_zero_outer4 (by positivity) _ _
      (by rw [show (16 * (d₀ : ℂ)) = ((16 * d₀ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)])
      (by rw [show (16 * (d₀ : ℂ)) = ((16 * d₀ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)])
  · rw [hM4]
    exact singularValuesVec_pairedBlock_zero_outer4 (by positivity) _ _
      (by rw [show (256 * (d₀ : ℂ)) = ((256 * d₀ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)])
      (by rw [show (256 * (d₀ : ℂ)) = ((256 * d₀ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)])
  · rw [hR4]
    exact singularValuesVec_pairedBlock_zero_outer4 (by positivity) _ _
      (by rw [norm_neg, show (64 * (d₀ : ℂ) ^ 3) = ((64 * d₀ ^ 3 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)])
      (by rw [norm_neg, show (64 * (d₀ : ℂ) ^ 3) = ((64 * d₀ ^ 3 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)])

/-- **Source note disproof (`application.tex`, lines 519--521, first and second/third
`argmax` sets)**: for the positive-definite unitarily invariant norm
$N = \|\cdot\|_{(1)} \vee \tfrac{16}{33}\|\cdot\|_{(3)}$ on $M_4(\mathbb{C})$ and ordered
Hermitian $A = B = \mathrm{diag}(2, 1, -1, -2)$, the partial rotation $R_2(\pi/4)_{0,3} \oplus I_2$
lies in $\argmax f_2$ and $\argmax f_3$ but not in $\argmax f_1$. -/
theorem not_argmax_eq_iteratedComm_three_five_left_and_five_alt :
    ∃ (A B : Matrix (Fin 4) (Fin 4) ℂ) (Q V : unitaryGroup (Fin 4) ℂ)
      (lam d : Fin 4 → ℝ)
      (N : TauCeti.UnitarilyInvariantSeminorm ℂ
        (EuclideanSpace ℂ (Fin 4)) (EuclideanSpace ℂ (Fin 4))),
      Antitone lam ∧ A = Q.1 * diagonal (fun i ↦ (lam i : ℂ)) * Q.1ᴴ ∧
      Antitone d ∧ B = V.1 * diagonal (fun i ↦ (d i : ℂ)) * V.1ᴴ ∧
      (∀ T ≠ 0, N T ≠ 0) ∧
      {U : unitaryGroup (Fin 4) ℂ | IsMaxOn (fun U ↦
          N (toEuclideanLin ⁅A, ⁅A, U.1 * B * U.1ᴴ⁆⁆)) Set.univ U} ≠
        {U : unitaryGroup (Fin 4) ℂ | IsMaxOn (fun U ↦
          N (toEuclideanLin ⁅A, ⁅A, ⁅A, ⁅A, U.1 * B * U.1ᴴ⁆⁆⁆⁆)) Set.univ U} ∧
      {U : unitaryGroup (Fin 4) ℂ | IsMaxOn (fun U ↦
          N (toEuclideanLin ⁅A, ⁅A, U.1 * B * U.1ᴴ⁆⁆)) Set.univ U} ≠
        {U : unitaryGroup (Fin 4) ℂ | IsMaxOn (fun U ↦
          N (toEuclideanLin ⁅A, ⁅U.1 * B * U.1ᴴ, ⁅U.1 * B * U.1ᴴ,
            ⁅U.1 * B * U.1ᴴ, A⁆⁆⁆⁆)) Set.univ U} := by
  let lam : Fin 4 → ℝ := ![2, 1, -1, -2]
  let A : Matrix (Fin 4) (Fin 4) ℂ := diagonal (fun i ↦ (lam i : ℂ))
  let N := weightedMaxKyFanSeminorm (16 / 33) (by norm_num) 4
  have hlam : Antitone lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [lam]
  have hA_eq : A = (1 : unitaryGroup (Fin 4) ℂ).1 *
      diagonal (fun i ↦ (lam i : ℂ)) * (1 : unitaryGroup (Fin 4) ℂ).1ᴴ := by simp [A]
  let R : unitaryGroup (Fin 4) ℂ :=
    ⟨pairedRotation 4 (Real.pi / 4), pairedRotation_mem_unitaryGroup 4 (Real.pi / 4)⟩
  let Utilde : unitaryGroup (Fin 4) ℂ := 1 * R * star 1
  have hdiscA : discrepancyValues A = ![2, 2, 1, 1] := by
    ext i; dsimp only [A]
    rw [discrepancyValues_diagonal_of_antitone hlam]
    fin_cases i <;> norm_num [lam]
  have hU_sv1 : singularValuesVec ⁅A, ⁅A, Utilde.1 * A * Utilde.1ᴴ⁆⁆ = ![32, 32, 4, 4] := by
    rw [singularValuesVec_iteratedComm_three_pairedRotation 1 1 lam lam hlam hlam A A hA_eq hA_eq,
      hdiscA]
    ext i; fin_cases i <;> norm_num
  have hU_sv2 : singularValuesVec ⁅A, ⁅A, ⁅A, ⁅A, Utilde.1 * A * Utilde.1ᴴ⁆⁆⁆⁆ =
      ![512, 512, 16, 16] := by
    rw [singularValuesVec_iteratedComm_five_left_pairedRotation 1 1 lam lam hlam hlam A A
      hA_eq hA_eq, hdiscA]
    ext i; fin_cases i <;> norm_num
  have hU_sv3 : singularValuesVec
      ⁅A, ⁅Utilde.1 * A * Utilde.1ᴴ, ⁅Utilde.1 * A * Utilde.1ᴴ,
        ⁅Utilde.1 * A * Utilde.1ᴴ, A⁆⁆⁆⁆ = ![512, 512, 16, 16] := by
    rw [singularValuesVec_iteratedComm_five_alt_pairedRotation 1 1 lam lam hlam hlam A A
      hA_eq hA_eq, hdiscA]
    ext i; fin_cases i <;> norm_num
  have hM_eq : outerPairRotation4.1 * A * outerPairRotation4.1ᴴ =
      pairedBlock ![0, (1 : ℂ), -1, 0] ![(2 : ℂ), 0, 0, 2] := by
    simpa [A, lam] using outerPairRotation4_conj_diag_anti lam (by norm_num [lam])
  obtain ⟨hsv1, hsv2, hsv3⟩ := argmax_fin4_diag_values 1 2 1 (by norm_num)
  rw [show ((1 : ℝ) : ℂ) = 1 by norm_num, show ((2 : ℝ) : ℂ) = 2 by norm_num] at hsv1 hsv2 hsv3
  have hA_d : A = diagonal ![(2 : ℂ), 1, -1, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, lam]
  rw [← hA_d, ← hM_eq] at hsv1 hsv2 hsv3
  have hP_sv1 : singularValuesVec ⁅A, ⁅A, outerPairRotation4.1 * A * outerPairRotation4.1ᴴ⁆⁆ =
      ![32, 32, 0, 0] := by rw [hsv1]; ext i; fin_cases i <;> norm_num
  have hP_sv2 :
      singularValuesVec ⁅A, ⁅A, ⁅A, ⁅A, outerPairRotation4.1 * A * outerPairRotation4.1ᴴ⁆⁆⁆⁆ =
        ![512, 512, 0, 0] := by rw [hsv2]; ext i; fin_cases i <;> norm_num
  have hP_sv3 :
      singularValuesVec ⁅A, ⁅outerPairRotation4.1 * A * outerPairRotation4.1ᴴ,
        ⁅outerPairRotation4.1 * A * outerPairRotation4.1ᴴ,
          ⁅outerPairRotation4.1 * A * outerPairRotation4.1ᴴ, A⁆⁆⁆⁆ =
        ![512, 512, 0, 0] := by rw [hsv3]; ext i; fin_cases i <;> norm_num
  have hnot1 : ¬ IsMaxOn (fun U : unitaryGroup (Fin 4) ℂ ↦
      N (toEuclideanLin ⁅A, ⁅A, U.1 * A * U.1ᴴ⁆⁆)) Set.univ outerPairRotation4 := by
    intro hmax
    have hle := hmax (Set.mem_univ Utilde)
    dsimp only [Set.mem_ofPred_eq, N] at hle
    rw [weightedMaxKyFanSeminorm_eval_four _ _ _ hP_sv1,
      weightedMaxKyFanSeminorm_eval_four _ _ _ hU_sv1] at hle
    norm_num at hle
  have hmax2_tilde := isMaxOn_pairedRotation_iteratedComm_five_left A A 1 1 lam lam hlam hA_eq
    hlam hA_eq N
  have hmax3_tilde := isMaxOn_pairedRotation_iteratedComm_five_alt A A 1 1 lam lam hlam hA_eq
    hlam hA_eq N
  have hyes2 : IsMaxOn (fun U : unitaryGroup (Fin 4) ℂ ↦
      N (toEuclideanLin ⁅A, ⁅A, ⁅A, ⁅A, U.1 * A * U.1ᴴ⁆⁆⁆⁆)) Set.univ outerPairRotation4 := by
    intro U hU
    have heq : N (toEuclideanLin ⁅A, ⁅A, ⁅A, ⁅A, Utilde.1 * A * Utilde.1ᴴ⁆⁆⁆⁆) =
        N (toEuclideanLin ⁅A, ⁅A, ⁅A, ⁅A,
          outerPairRotation4.1 * A * outerPairRotation4.1ᴴ⁆⁆⁆⁆) := by
      dsimp only [N]
      rw [weightedMaxKyFanSeminorm_eval_four _ _ _ hU_sv2,
        weightedMaxKyFanSeminorm_eval_four _ _ _ hP_sv2]
      norm_num
    exact (hmax2_tilde hU).trans_eq heq
  have hyes3 : IsMaxOn (fun U : unitaryGroup (Fin 4) ℂ ↦
      N (toEuclideanLin ⁅A, ⁅U.1 * A * U.1ᴴ, ⁅U.1 * A * U.1ᴴ,
        ⁅U.1 * A * U.1ᴴ, A⁆⁆⁆⁆)) Set.univ outerPairRotation4 := by
    intro U hU
    have heq : N (toEuclideanLin ⁅A, ⁅Utilde.1 * A * Utilde.1ᴴ, ⁅Utilde.1 * A * Utilde.1ᴴ,
        ⁅Utilde.1 * A * Utilde.1ᴴ, A⁆⁆⁆⁆) =
        N (toEuclideanLin ⁅A, ⁅outerPairRotation4.1 * A * outerPairRotation4.1ᴴ,
          ⁅outerPairRotation4.1 * A * outerPairRotation4.1ᴴ,
            ⁅outerPairRotation4.1 * A * outerPairRotation4.1ᴴ, A⁆⁆⁆⁆) := by
      dsimp only [N]
      rw [weightedMaxKyFanSeminorm_eval_four _ _ _ hU_sv3,
        weightedMaxKyFanSeminorm_eval_four _ _ _ hP_sv3]
      norm_num
    exact (hmax3_tilde hU).trans_eq heq
  refine ⟨A, A, 1, 1, lam, lam, N, hlam, hA_eq, hlam, hA_eq,
    weightedMaxKyFanSeminorm_pos_def (16 / 33) (by norm_num) 4, ?_, ?_⟩
  · intro heq
    have hmem : outerPairRotation4 ∈ {U : unitaryGroup (Fin 4) ℂ | IsMaxOn (fun U ↦
        N (toEuclideanLin ⁅A, ⁅A, U.1 * A * U.1ᴴ⁆⁆)) Set.univ U} := by
      rw [heq]; exact hyes2
    exact hnot1 hmem
  · intro heq
    have hmem : outerPairRotation4 ∈ {U : unitaryGroup (Fin 4) ℂ | IsMaxOn (fun U ↦
        N (toEuclideanLin ⁅A, ⁅A, U.1 * A * U.1ᴴ⁆⁆)) Set.univ U} := by
      rw [heq]; exact hyes3
    exact hnot1 hmem

/-- **Source note disproof (`application.tex`, lines 519--521, second and third `argmax`
sets)**: for the positive-definite unitarily invariant norm
$N = \|\cdot\|_{(1)} \vee \tfrac{10}{21}\|\cdot\|_{(3)}$ on $M_4(\mathbb{C})$,
$A = \mathrm{diag}(2, 1, -1, -2)$, and $B = \mathrm{diag}(1, 1, -1, -1)$, the partial rotation
$R_2(\pi/4)_{0,3} \oplus I_2$ lies in $\argmax f_2$ but not in $\argmax f_3$. -/
theorem not_argmax_eq_iteratedComm_five_left_five_alt :
    ∃ (A B : Matrix (Fin 4) (Fin 4) ℂ) (Q V : unitaryGroup (Fin 4) ℂ)
      (lam d : Fin 4 → ℝ)
      (N : TauCeti.UnitarilyInvariantSeminorm ℂ
        (EuclideanSpace ℂ (Fin 4)) (EuclideanSpace ℂ (Fin 4))),
      Antitone lam ∧ A = Q.1 * diagonal (fun i ↦ (lam i : ℂ)) * Q.1ᴴ ∧
      Antitone d ∧ B = V.1 * diagonal (fun i ↦ (d i : ℂ)) * V.1ᴴ ∧
      (∀ T ≠ 0, N T ≠ 0) ∧
      {U : unitaryGroup (Fin 4) ℂ | IsMaxOn (fun U ↦
          N (toEuclideanLin ⁅A, ⁅A, ⁅A, ⁅A, U.1 * B * U.1ᴴ⁆⁆⁆⁆)) Set.univ U} ≠
        {U : unitaryGroup (Fin 4) ℂ | IsMaxOn (fun U ↦
          N (toEuclideanLin ⁅A, ⁅U.1 * B * U.1ᴴ, ⁅U.1 * B * U.1ᴴ,
            ⁅U.1 * B * U.1ᴴ, A⁆⁆⁆⁆)) Set.univ U} := by
  let lam : Fin 4 → ℝ := ![2, 1, -1, -2]
  let d : Fin 4 → ℝ := ![1, 1, -1, -1]
  let A : Matrix (Fin 4) (Fin 4) ℂ := diagonal (fun i ↦ (lam i : ℂ))
  let B : Matrix (Fin 4) (Fin 4) ℂ := diagonal (fun i ↦ (d i : ℂ))
  let N := weightedMaxKyFanSeminorm (10 / 21) (by norm_num) 4
  have hlam : Antitone lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [lam]
  have hd : Antitone d := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [d]
  have hA_eq : A = (1 : unitaryGroup (Fin 4) ℂ).1 *
      diagonal (fun i ↦ (lam i : ℂ)) * (1 : unitaryGroup (Fin 4) ℂ).1ᴴ := by simp [A]
  have hB_eq : B = (1 : unitaryGroup (Fin 4) ℂ).1 *
      diagonal (fun i ↦ (d i : ℂ)) * (1 : unitaryGroup (Fin 4) ℂ).1ᴴ := by simp [B]
  let R : unitaryGroup (Fin 4) ℂ :=
    ⟨pairedRotation 4 (Real.pi / 4), pairedRotation_mem_unitaryGroup 4 (Real.pi / 4)⟩
  let Utilde : unitaryGroup (Fin 4) ℂ := 1 * R * star 1
  have hdiscA : discrepancyValues A = ![2, 2, 1, 1] := by
    ext i; dsimp only [A]
    rw [discrepancyValues_diagonal_of_antitone hlam]
    fin_cases i <;> norm_num [lam]
  have hdiscB : discrepancyValues B = ![1, 1, 1, 1] := by
    ext i; dsimp only [B]
    rw [discrepancyValues_diagonal_of_antitone hd]
    fin_cases i <;> norm_num [d]
  have hU_sv2 : singularValuesVec ⁅A, ⁅A, ⁅A, ⁅A, Utilde.1 * B * Utilde.1ᴴ⁆⁆⁆⁆ =
      ![256, 256, 16, 16] := by
    rw [singularValuesVec_iteratedComm_five_left_pairedRotation 1 1 lam d hlam hd A B
      hA_eq hB_eq, hdiscA, hdiscB]
    ext i; fin_cases i <;> norm_num
  have hU_sv3 : singularValuesVec
      ⁅A, ⁅Utilde.1 * B * Utilde.1ᴴ, ⁅Utilde.1 * B * Utilde.1ᴴ,
        ⁅Utilde.1 * B * Utilde.1ᴴ, A⁆⁆⁆⁆ = ![64, 64, 16, 16] := by
    rw [singularValuesVec_iteratedComm_five_alt_pairedRotation 1 1 lam d hlam hd A B
      hA_eq hB_eq, hdiscA, hdiscB]
    ext i; fin_cases i <;> norm_num
  have hM_eq : outerPairRotation4.1 * B * outerPairRotation4.1ᴴ =
      pairedBlock ![0, (1 : ℂ), -1, 0] ![(1 : ℂ), 0, 0, 1] := by
    simpa [B, d] using outerPairRotation4_conj_diag_anti d (by norm_num [d])
  obtain ⟨_, hsv2, hsv3⟩ := argmax_fin4_diag_values 1 1 1 (by norm_num)
  rw [show ((1 : ℝ) : ℂ) = 1 by norm_num] at hsv2 hsv3
  have hA_d : A = diagonal ![(2 : ℂ), 1, -1, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, lam]
  rw [← hA_d, ← hM_eq] at hsv2 hsv3
  have hP_sv2 :
      singularValuesVec ⁅A, ⁅A, ⁅A, ⁅A, outerPairRotation4.1 * B * outerPairRotation4.1ᴴ⁆⁆⁆⁆ =
        ![256, 256, 0, 0] := by rw [hsv2]; ext i; fin_cases i <;> norm_num
  have hP_sv3 :
      singularValuesVec ⁅A, ⁅outerPairRotation4.1 * B * outerPairRotation4.1ᴴ,
        ⁅outerPairRotation4.1 * B * outerPairRotation4.1ᴴ,
          ⁅outerPairRotation4.1 * B * outerPairRotation4.1ᴴ, A⁆⁆⁆⁆ =
        ![64, 64, 0, 0] := by rw [hsv3]; ext i; fin_cases i <;> norm_num
  have hnot3 : ¬ IsMaxOn (fun U : unitaryGroup (Fin 4) ℂ ↦
      N (toEuclideanLin ⁅A, ⁅U.1 * B * U.1ᴴ, ⁅U.1 * B * U.1ᴴ,
        ⁅U.1 * B * U.1ᴴ, A⁆⁆⁆⁆)) Set.univ outerPairRotation4 := by
    intro hmax
    have hle := hmax (Set.mem_univ Utilde)
    dsimp only [Set.mem_ofPred_eq, N] at hle
    rw [weightedMaxKyFanSeminorm_eval_four _ _ _ hP_sv3,
      weightedMaxKyFanSeminorm_eval_four _ _ _ hU_sv3] at hle
    norm_num at hle
  have hmax2_tilde := isMaxOn_pairedRotation_iteratedComm_five_left A B 1 1 lam d hlam hA_eq
    hd hB_eq N
  have hyes2 : IsMaxOn (fun U : unitaryGroup (Fin 4) ℂ ↦
      N (toEuclideanLin ⁅A, ⁅A, ⁅A, ⁅A, U.1 * B * U.1ᴴ⁆⁆⁆⁆)) Set.univ outerPairRotation4 := by
    intro U hU
    have heq : N (toEuclideanLin ⁅A, ⁅A, ⁅A, ⁅A, Utilde.1 * B * Utilde.1ᴴ⁆⁆⁆⁆) =
        N (toEuclideanLin ⁅A, ⁅A, ⁅A, ⁅A,
          outerPairRotation4.1 * B * outerPairRotation4.1ᴴ⁆⁆⁆⁆) := by
      dsimp only [N]
      rw [weightedMaxKyFanSeminorm_eval_four _ _ _ hU_sv2,
        weightedMaxKyFanSeminorm_eval_four _ _ _ hP_sv2]
      norm_num
    exact (hmax2_tilde hU).trans_eq heq
  refine ⟨A, B, 1, 1, lam, d, N, hlam, hA_eq, hd, hB_eq,
    weightedMaxKyFanSeminorm_pos_def (10 / 21) (by norm_num) 4, fun heq ↦ ?_⟩
  have hmem : outerPairRotation4 ∈ {U : unitaryGroup (Fin 4) ℂ | IsMaxOn (fun U ↦
      N (toEuclideanLin ⁅A, ⁅U.1 * B * U.1ᴴ, ⁅U.1 * B * U.1ᴴ,
        ⁅U.1 * B * U.1ᴴ, A⁆⁆⁆⁆)) Set.univ U} := by
    rw [← heq]; exact hyes2
  exact hnot3 hmem

end HigherOrderMaximizerCounterexamples

end Papers.arxiv_2111_11855
