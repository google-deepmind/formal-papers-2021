module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao-Hung Hubert Tsai, Martin Q. Ma, Muqiao
   Yang, Han Zhao, Louis-Philippe Morency, Ruslan Salakhutdinov, "Self-supervised Representation
   Learning with Relative Predictive Coding", arXiv:2103.11275 (v3),
   https://arxiv.org/abs/2103.11275. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Papers.arxiv_2103_11275.CoveringEstimation
public import Papers.arxiv_2103_11275.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2103_11275.VariationalOptimum
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Sigmoid Critic Smoothness, Hoeffding Counterexample, and Universal Approximation

Boundedness and explicit parameter-Lipschitz smoothness of canonical three-layer `Real.sigmoid`
`NeuralNetwork.ANN` critic families, a genuine-carrier counterexample refuting the unguarded
`32 * criticSupBound cL cU ^ 2` Hoeffding tail bound at `criticSupBound 0 100 = 100`, and
universal approximation of the population RPC objective `J_{RPC}` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_11275.nonempty_rpcSigmoidBox`,
  `Papers.arxiv_2103_11275.isBoundedCriticFamily_rpcSigmoidBox`,
  `Papers.arxiv_2103_11275.rpcSigmoidBoxLipConst`,
  `Papers.arxiv_2103_11275.rpcSigmoidBoxLipConst_def`,
  `Papers.arxiv_2103_11275.rpcSigmoidBoxLipConst_pos`,
  `Papers.arxiv_2103_11275.isSmoothCriticFamilyOn_rpcSigmoidBox_lipConst`,
  `Papers.arxiv_2103_11275.isSmoothCriticFamilyOn_rpcSigmoidBox`: nonemptiness, uniform
  `[cL, cU]` boundedness, and explicit parameter-Lipschitz smoothness of `rpcSigmoidBox`.
- `Papers.arxiv_2103_11275.exists_counterexample_lemm_estimation_u_sq`: concrete non-atomic
  product distribution on `ℝ¹ × ℝ¹` and compact non-singleton three-layer sigmoid
  `NeuralNetwork.ANN` family at `criticSupBound 0 100 = 100` refuting the unguarded
  `32 * criticSupBound cL cU ^ 2` tail bound.
- `Papers.arxiv_2103_11275.exists_rpcSigmoidBox_approxBias_le`: Hornik-Cybenko universal
  approximation of `jRPC α β γ P_XY` within arbitrary `ε > 0` by `rpcSigmoidBox`.

## Source correspondence

- `sections/proofs/proof_prop1.tex` (``, ``,
  ``, ``) in `arXiv:2103.11275v3`.

## Formalization Notes

`exists_counterexample_lemm_estimation_u_sq` exhibits a non-atomic product distribution on
`ℝ¹ × ℝ¹` and compact non-singleton sigmoid `NeuralNetwork.ANN` critic family at
`criticSupBound 0 100 = 100` refuting the unguarded `32 * U²` Hoeffding denominator in
`sections/proofs/proof_prop1.tex` (``). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_11275

open Filter MeasureTheory ProbabilityTheory NeuralNetwork Set
open scoped BigOperators ENNReal NNReal Topology

private lemma criticSupBound_nonneg (cL cU : ℝ) : 0 ≤ criticSupBound cL cU := by
  rw [criticSupBound_def]; exact le_max_of_le_left (abs_nonneg cU)

private lemma criticSupBound_pos {cL cU : ℝ} (hc : cL < cU) : 0 < criticSupBound cL cU := by
  rw [criticSupBound_def]
  rcases lt_or_ge 0 cU with hcU | hcU
  · exact lt_max_of_lt_left (abs_pos.mpr hcU.ne')
  · exact lt_max_of_lt_right (abs_pos.mpr (lt_of_lt_of_le hc hcU).ne)

private lemma abs_le_criticSupBound {cL cU u : ℝ} (hL : cL ≤ u) (hU : u ≤ cU) :
    |u| ≤ criticSupBound cL cU := by
  rw [criticSupBound_def]
  rcases le_or_gt 0 u with hu | hu
  · exact (abs_of_nonneg hu).trans_le ((hU.trans (le_abs_self cU)).trans (le_max_left _ _))
  · exact (abs_of_neg hu).trans_le
      (((neg_le_neg hL).trans (neg_le_abs cL)).trans (le_max_right _ _))

private lemma abs_sq_sub_sq_le {U u v : ℝ} (hu : |u| ≤ U) (hv : |v| ≤ U) :
    |u ^ 2 - v ^ 2| ≤ 2 * U * |u - v| := by
  rw [show u ^ 2 - v ^ 2 = (u + v) * (u - v) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le u v).trans (by linarith)) (abs_nonneg _)

private lemma abs_four_combo_le {α β γ d₁ d₂ d₃ d₄ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    |(d₁ + -α * d₂) + (-(β / 2) * d₃ + -(γ / 2) * d₄)| ≤
      |d₁| + α * |d₂| + (β / 2) * |d₃| + (γ / 2) * |d₄| := by
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))).trans_eq ?_
  rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_neg, abs_neg, abs_of_nonneg hα,
    abs_of_nonneg (by positivity : 0 ≤ β / 2), abs_of_nonneg (by positivity : 0 ≤ γ / 2)]
  ring

private lemma integrable_and_sq_of_bounded {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure μ] {f : 𝒳 × 𝒴 → ℝ} {cL cU : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ z, cL ≤ f z ∧ f z ≤ cU) :
    Integrable f μ ∧ Integrable (fun z ↦ f z ^ 2) μ := by
  have hmem : MemLp f 2 μ := MemLp.of_bound hf_meas.aestronglyMeasurable (criticSupBound cL cU)
    (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le
      (abs_le_criticSupBound (hf_bdd z).1 (hf_bdd z).2))
  exact ⟨hmem.integrable one_le_two, hmem.integrable_sq⟩

/-! ### Canonical Sigmoid `NeuralNetwork.ANN` Boundedness and Smoothness -/

section SigmoidBoxProperties

private lemma abs_sigmoid_sub_le (u v : ℝ) :
    |Real.sigmoid u - Real.sigmoid v| ≤ (1 / 4) * |u - v| := by
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := Real.sigmoid) (C := 1 / 4)
      (s := Set.univ) (fun _ _ ↦ differentiableAt_sigmoid)
      (fun x _ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.deriv_sigmoid_pos x)]
        exact Real.deriv_sigmoid_le_quarter x)
      convex_univ (Set.mem_univ v) (Set.mem_univ u)

private lemma continuous_rpcSigmoidEval {dx dy N : ℕ}
    (θ : Fin (rpcSigmoidParamDim dx dy N) → ℝ) :
    Continuous (rpcSigmoidEval (dx := dx) (dy := dy) (N := N) θ) := by
  have hfn : rpcSigmoidEval (dx := dx) (dy := dy) (N := N) θ =
      ((rpcSigmoidANN θ).realizeEuclidScalar Real.sigmoid
        (inDim_rpcSigmoidANN θ) (outDim_rpcSigmoidANN θ)) ∘ concatEuclid := by
    ext z; rw [rpcSigmoidEval_def, Function.comp_apply]
  rw [hfn]
  exact ((rpcSigmoidANN θ).contDiff_realizeEuclidScalar_sigmoid (k := 0)
    (inDim_rpcSigmoidANN θ) (outDim_rpcSigmoidANN θ)).continuous.comp continuous_concatEuclid

private noncomputable def mkSigmoidParamVec {dx dy N : ℕ}
    (W₁ : Matrix (Fin N) (Fin (dx + dy)) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ sOut bOut : ℝ) :
    Fin (rpcSigmoidParamDim dx dy N) → ℝ :=
  Fin.addCases (Fin.addCases (Fin.addCases (Fin.addCases
    (fun idx : Fin (N * (dx + dy)) ↦ W₁ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
    b₁) w₂) (fun _ : Fin 1 ↦ b₂)) ![sOut, bOut]

private lemma rpcSigmoidEval_mkSigmoidParamVec {dx dy N : ℕ}
    (W₁ : Matrix (Fin N) (Fin (dx + dy)) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ sOut bOut : ℝ)
    (z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    rpcSigmoidEval (mkSigmoidParamVec W₁ b₁ w₂ b₂ sOut bOut) z =
      sOut * Real.sigmoid ((ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar
        Real.sigmoid rfl rfl (concatEuclid z)) + bOut := by
  rw [rpcSigmoidEval_eq, ANN.realizeEuclidScalar_singleHiddenLayer]
  simp only [mkSigmoidParamVec, Fin.addCases_left, Fin.addCases_right,
    Equiv.symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec, dotProduct]

private lemma mkSigmoidParamVec_mem_rpcSigmoidBox {dx dy N : ℕ}
    {W₁ : Matrix (Fin N) (Fin (dx + dy)) ℝ} {b₁ w₂ : Fin N → ℝ} {b₂ sOut bOut B cL cU : ℝ}
    (hW₁ : ∀ r c, |W₁ r c| ≤ B) (hb₁ : ∀ k, |b₁ k| ≤ B)
    (hw₂ : ∀ k, |w₂ k| ≤ B) (hb₂ : |b₂| ≤ B) (hsOut : sOut = cU - cL) (hbOut : bOut = cL) :
    mkSigmoidParamVec W₁ b₁ w₂ b₂ sOut bOut ∈ rpcSigmoidBox dx dy N B cL cU := by
  subst hsOut; subst hbOut
  rw [rpcSigmoidBox_def, Set.mem_univ_pi]
  refine fun idx ↦ Fin.addCases (fun i12 ↦ ?_) (fun i3 ↦ ?_) idx
  · simp only [mkSigmoidParamVec, Fin.addCases_left]
    refine Fin.addCases (fun i1 ↦ ?_) (fun _ ↦ ?_) i12
    · simp only [Fin.addCases_left]
      refine Fin.addCases (fun iWb ↦ ?_) (fun iw2 ↦ ?_) i1
      · simp only [Fin.addCases_left]
        refine Fin.addCases (fun _ ↦ ?_) (fun ib1 ↦ ?_) iWb
        · simp only [Fin.addCases_left]; exact abs_le.mp (hW₁ _ _)
        · simp only [Fin.addCases_right]; exact abs_le.mp (hb₁ ib1)
      · simp only [Fin.addCases_right]; exact abs_le.mp (hw₂ iw2)
    · simp only [Fin.addCases_right]; exact abs_le.mp hb₂
  · fin_cases i3 <;> simp [mkSigmoidParamVec, Fin.addCases_right]

/-- For `0 ≤ B`, the compact parameter hyperrectangle `rpcSigmoidBox dx dy N B cL cU` is
nonempty. -/
theorem nonempty_rpcSigmoidBox (dx dy N : ℕ) {B : ℝ} (hB : 0 ≤ B) (cL cU : ℝ) :
    (rpcSigmoidBox dx dy N B cL cU).Nonempty :=
  ⟨mkSigmoidParamVec 0 0 0 0 (cU - cL) cL,
    mkSigmoidParamVec_mem_rpcSigmoidBox (fun _ _ ↦ by simpa using hB) (fun _ ↦ by simpa using hB)
      (fun _ ↦ by simpa using hB) (by simpa using hB) rfl rfl⟩

private lemma rpcSigmoidBox_outScale_eq {dx dy N : ℕ} {B cL cU : ℝ}
    {θ : Fin (rpcSigmoidParamDim dx dy N) → ℝ} (hθ : θ ∈ rpcSigmoidBox dx dy N B cL cU) :
    θ (Fin.natAdd (N * (dx + dy) + N + N + 1) 0) = cU - cL ∧
      θ (Fin.natAdd (N * (dx + dy) + N + N + 1) 1) = cL := by
  rw [rpcSigmoidBox_def, Set.mem_univ_pi] at hθ
  have h0 := hθ (Fin.natAdd (N * (dx + dy) + N + N + 1) 0)
  have h1 := hθ (Fin.natAdd (N * (dx + dy) + N + N + 1) 1)
  simp only [Fin.addCases_right, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Icc] at h0 h1
  exact ⟨le_antisymm h0.2 h0.1, le_antisymm h1.2 h1.1⟩

private lemma rpcSigmoidBox_hidden_abs_le {dx dy N : ℕ} {B cL cU : ℝ}
    {θ : Fin (rpcSigmoidParamDim dx dy N) → ℝ} (hθ : θ ∈ rpcSigmoidBox dx dy N B cL cU)
    (i : Fin (N * (dx + dy) + N + N + 1)) : |θ (Fin.castAdd 2 i)| ≤ B := by
  rw [rpcSigmoidBox_def, Set.mem_univ_pi] at hθ
  have hi := hθ (Fin.castAdd 2 i)
  simp only [Fin.addCases_left, Set.mem_Icc] at hi
  exact abs_le.mpr hi

/-- For `cL ≤ cU`, every critic in `rpcSigmoidBox dx dy N B cL cU` is Borel measurable and takes
values in `[cL, cU]` everywhere on `EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)`. -/
theorem isBoundedCriticFamily_rpcSigmoidBox (dx dy N : ℕ) (B : ℝ) {cL cU : ℝ} (hc : cL ≤ cU) :
    IsBoundedCriticFamily (rpcSigmoidBox dx dy N B cL cU) rpcSigmoidEval cL cU := by
  rw [isBoundedCriticFamily_iff]
  intro θ hθ
  refine ⟨(continuous_rpcSigmoidEval θ).measurable, fun z ↦ ?_⟩
  obtain ⟨hsOut, hbOut⟩ := rpcSigmoidBox_outScale_eq hθ
  rw [rpcSigmoidEval_eq, hsOut, hbOut]
  set A := (∑ k : Fin N, θ (Fin.castAdd 2 (Fin.castAdd 1 (Fin.natAdd (N * (dx + dy) + N) k))) *
    Real.sigmoid ((∑ j : Fin (dx + dy),
      θ (Fin.castAdd 2 (Fin.castAdd 1 (Fin.castAdd N
        (Fin.castAdd N (finProdFinEquiv (k, j)))))) * (concatEuclid z).ofLp j) +
      θ (Fin.castAdd 2 (Fin.castAdd 1 (Fin.castAdd N (Fin.natAdd (N * (dx + dy)) k)))))) +
    θ (Fin.castAdd 2 (Fin.natAdd (N * (dx + dy) + N + N) 0))
  have h0 : 0 ≤ Real.sigmoid A := Real.sigmoid_nonneg A
  have h1 : Real.sigmoid A ≤ 1 := Real.sigmoid_le_one A
  have hd : 0 ≤ cU - cL := sub_nonneg.mpr hc
  exact ⟨by nlinarith, by nlinarith⟩

/-- Explicit parameter-Lipschitz constant for `rpcSigmoidEval` over
`rpcSigmoidBox dx dy N B cL cU` on `{z | ‖concatEuclid z‖ ≤ R_in}`. -/
noncomputable def rpcSigmoidBoxLipConst (dx dy N : ℕ) (B cL cU R_in : ℝ) : ℝ :=
  (cU - cL) * (1 / 4) * ((N : ℝ) * (B * (1 / 4) * ((dx + dy : ℝ) * R_in + 1) + 1) + 1) + 1

/-- Definitional expansion of `rpcSigmoidBoxLipConst`. -/
lemma rpcSigmoidBoxLipConst_def (dx dy N : ℕ) (B cL cU R_in : ℝ) :
    rpcSigmoidBoxLipConst dx dy N B cL cU R_in =
      (cU - cL) * (1 / 4) *
        ((N : ℝ) * (B * (1 / 4) * ((dx + dy : ℝ) * R_in + 1) + 1) + 1) + 1 := by rfl

/-- Strict positivity of `rpcSigmoidBoxLipConst` when `cL ≤ cU`, `0 ≤ B`, and `0 ≤ R_in`. -/
theorem rpcSigmoidBoxLipConst_pos (dx dy N : ℕ) {B cL cU R_in : ℝ}
    (hc : cL ≤ cU) (hB : 0 ≤ B) (hR : 0 ≤ R_in) :
    0 < rpcSigmoidBoxLipConst dx dy N B cL cU R_in := by
  rw [rpcSigmoidBoxLipConst_def]; have := sub_nonneg.mpr hc; positivity

/-- Explicit parameter-Lipschitz smoothness of `rpcSigmoidEval` on
`K = {z | ‖concatEuclid z‖ ≤ R_in}` over `rpcSigmoidBox dx dy N B cL cU` with constant
`rpcSigmoidBoxLipConst dx dy N B cL cU R_in`. -/
theorem isSmoothCriticFamilyOn_rpcSigmoidBox_lipConst (dx dy N : ℕ) {B cL cU : ℝ}
    (hc : cL ≤ cU) (hB : 0 ≤ B) (R_in : ℝ) :
    IsSmoothCriticFamilyOn
      {z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) | ‖concatEuclid z‖ ≤ R_in}
      (rpcSigmoidBox dx dy N B cL cU) rpcSigmoidEval
      (rpcSigmoidBoxLipConst dx dy N B cL cU R_in) := by
  rw [isSmoothCriticFamilyOn_iff]
  intro z hz θ₁ hθ₁ θ₂ hθ₂
  change ‖concatEuclid z‖ ≤ R_in at hz
  obtain ⟨hs₁, hb₁⟩ := rpcSigmoidBox_outScale_eq hθ₁
  obtain ⟨hs₂, hb₂⟩ := rpcSigmoidBox_outScale_eq hθ₂
  have hcoord : ∀ idx : Fin (rpcSigmoidParamDim dx dy N), |θ₁ idx - θ₂ idx| ≤ dist θ₁ θ₂ :=
    fun idx ↦ by simpa only [Real.dist_eq] using dist_le_pi_dist θ₁ θ₂ idx
  have hz_coord : ∀ j : Fin (dx + dy), |(concatEuclid z).ofLp j| ≤ R_in := fun j ↦
    ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (concatEuclid z) j)).trans hz
  let idxW (k : Fin N) (j : Fin (dx + dy)) : Fin (rpcSigmoidParamDim dx dy N) :=
    Fin.castAdd 2 (Fin.castAdd 1 (Fin.castAdd N (Fin.castAdd N (finProdFinEquiv (k, j)))))
  let idxb₁ (k : Fin N) : Fin (rpcSigmoidParamDim dx dy N) :=
    Fin.castAdd 2 (Fin.castAdd 1 (Fin.castAdd N (Fin.natAdd (N * (dx + dy)) k)))
  let idxw₂ (k : Fin N) : Fin (rpcSigmoidParamDim dx dy N) :=
    Fin.castAdd 2 (Fin.castAdd 1 (Fin.natAdd (N * (dx + dy) + N) k))
  let idxb₂ : Fin (rpcSigmoidParamDim dx dy N) :=
    Fin.castAdd 2 (Fin.natAdd (N * (dx + dy) + N + N) 0)
  let L (θ : Fin (rpcSigmoidParamDim dx dy N) → ℝ) (k : Fin N) : ℝ :=
    (∑ j : Fin (dx + dy), θ (idxW k j) * (concatEuclid z).ofLp j) + θ (idxb₁ k)
  have hL_lip : ∀ k : Fin N, |L θ₁ k - L θ₂ k| ≤ ((dx + dy : ℝ) * R_in + 1) * dist θ₁ θ₂ :=
    fun k ↦ by
      have hrew : L θ₁ k - L θ₂ k =
          (∑ j : Fin (dx + dy), (θ₁ (idxW k j) - θ₂ (idxW k j)) * (concatEuclid z).ofLp j) +
            (θ₁ (idxb₁ k) - θ₂ (idxb₁ k)) := by
        dsimp only [L]; simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
      rw [hrew]
      have hsum_le : |∑ j : Fin (dx + dy),
          (θ₁ (idxW k j) - θ₂ (idxW k j)) * (concatEuclid z).ofLp j| ≤
          (dx + dy : ℝ) * R_in * dist θ₁ θ₂ := by
        calc _ ≤ ∑ _j : Fin (dx + dy), dist θ₁ θ₂ * R_in :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul]; exact mul_le_mul (hcoord _) (hz_coord j) (abs_nonneg _) dist_nonneg)
          _ = (dx + dy : ℝ) * R_in * dist θ₁ θ₂ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_add]; ring
      exact (abs_add_le _ _).trans ((add_le_add hsum_le (hcoord _)).trans_eq (by ring))
  let A (θ : Fin (rpcSigmoidParamDim dx dy N) → ℝ) : ℝ :=
    (∑ k : Fin N, θ (idxw₂ k) * Real.sigmoid (L θ k)) + θ idxb₂
  have hA_lip : |A θ₁ - A θ₂| ≤
      ((N : ℝ) * (B * (1 / 4) * ((dx + dy : ℝ) * R_in + 1) + 1) + 1) * dist θ₁ θ₂ := by
    have hrew : A θ₁ - A θ₂ =
        (∑ k : Fin N,
          (θ₁ (idxw₂ k) * Real.sigmoid (L θ₁ k) - θ₂ (idxw₂ k) * Real.sigmoid (L θ₂ k))) +
          (θ₁ idxb₂ - θ₂ idxb₂) := by dsimp only [A]; rw [Finset.sum_sub_distrib]; ring
    have hterm : ∀ k : Fin N,
        |θ₁ (idxw₂ k) * Real.sigmoid (L θ₁ k) - θ₂ (idxw₂ k) * Real.sigmoid (L θ₂ k)| ≤
          (B * (1 / 4) * ((dx + dy : ℝ) * R_in + 1) + 1) * dist θ₁ θ₂ := fun k ↦ by
      have hw₁_bdd : |θ₁ (idxw₂ k)| ≤ B := rpcSigmoidBox_hidden_abs_le hθ₁ _
      have hsig_bdd : |Real.sigmoid (L θ₂ k)| ≤ 1 := by
        rw [abs_of_pos (Real.sigmoid_pos _)]; exact Real.sigmoid_le_one _
      have hsig_lip : |Real.sigmoid (L θ₁ k) - Real.sigmoid (L θ₂ k)| ≤
          (1 / 4) * (((dx + dy : ℝ) * R_in + 1) * dist θ₁ θ₂) :=
        (abs_sigmoid_sub_le _ _).trans (mul_le_mul_of_nonneg_left (hL_lip k) (by norm_num))
      rw [show θ₁ (idxw₂ k) * Real.sigmoid (L θ₁ k) - θ₂ (idxw₂ k) * Real.sigmoid (L θ₂ k) =
        θ₁ (idxw₂ k) * (Real.sigmoid (L θ₁ k) - Real.sigmoid (L θ₂ k)) +
          (θ₁ (idxw₂ k) - θ₂ (idxw₂ k)) * Real.sigmoid (L θ₂ k) by ring]
      exact ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])).trans
        ((add_le_add (mul_le_mul hw₁_bdd hsig_lip (abs_nonneg _) hB)
          (mul_le_mul (hcoord _) hsig_bdd (abs_nonneg _) dist_nonneg)).trans_eq (by ring))
    rw [hrew]
    calc _ ≤ (∑ _k : Fin N, (B * (1 / 4) * ((dx + dy : ℝ) * R_in + 1) + 1) * dist θ₁ θ₂) +
            dist θ₁ θ₂ :=
            (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun k _ ↦ hterm k)) (hcoord _))
      _ = ((N : ℝ) * (B * (1 / 4) * ((dx + dy : ℝ) * R_in + 1) + 1) + 1) * dist θ₁ θ₂ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [rpcSigmoidEval_eq, rpcSigmoidEval_eq, hs₁, hb₁, hs₂, hb₂]
  change |(cU - cL) * Real.sigmoid (A θ₁) + cL - ((cU - cL) * Real.sigmoid (A θ₂) + cL)| ≤ _
  have hdiff_nn : 0 ≤ cU - cL := sub_nonneg.mpr hc
  rw [show (cU - cL) * Real.sigmoid (A θ₁) + cL - ((cU - cL) * Real.sigmoid (A θ₂) + cL) =
      (cU - cL) * (Real.sigmoid (A θ₁) - Real.sigmoid (A θ₂)) by ring,
    abs_mul, abs_of_nonneg hdiff_nn, rpcSigmoidBoxLipConst_def]
  have h1 := mul_le_mul_of_nonneg_left (abs_sigmoid_sub_le (A θ₁) (A θ₂)) hdiff_nn
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hA_lip (by norm_num : (0 : ℝ) ≤ 1 / 4)) hdiff_nn
  set K_in := (N : ℝ) * (B * (1 / 4) * ((dx + dy : ℝ) * R_in + 1) + 1) + 1
  linarith [dist_nonneg (x := θ₁) (y := θ₂),
    show (cU - cL) * ((1 / 4) * (K_in * dist θ₁ θ₂)) =
      ((cU - cL) * (1 / 4) * K_in + 1) * dist θ₁ θ₂ - dist θ₁ θ₂ by ring]

/-- For `cL ≤ cU`, `0 ≤ B`, and `0 ≤ R_in`, there exists an explicit `ρ > 0` such that
`rpcSigmoidEval` satisfies `IsSmoothCriticFamilyOn` with constant `ρ` on
`{z | ‖concatEuclid z‖ ≤ R_in}` over `rpcSigmoidBox dx dy N B cL cU`. -/
theorem isSmoothCriticFamilyOn_rpcSigmoidBox (dx dy N : ℕ) {B cL cU R_in : ℝ}
    (hc : cL ≤ cU) (hB : 0 ≤ B) (hR : 0 ≤ R_in) :
    ∃ ρ > 0, IsSmoothCriticFamilyOn
      {z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) | ‖concatEuclid z‖ ≤ R_in}
      (rpcSigmoidBox dx dy N B cL cU) rpcSigmoidEval ρ :=
  ⟨rpcSigmoidBoxLipConst dx dy N B cL cU R_in,
    rpcSigmoidBoxLipConst_pos dx dy N hc hB hR,
    isSmoothCriticFamilyOn_rpcSigmoidBox_lipConst dx dy N hc hB R_in⟩

end SigmoidBoxProperties

/-! ### Counterexample to the Unguarded `32 * U²` Quadratic Exponent -/

section CounterexampleUSquared

private noncomputable def unifEuclid1 : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (ENNReal.ofReal (1 / 4) • (volume : Measure ℝ).restrict (Set.Icc (-2 : ℝ) 2)).map
    (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t))

private lemma continuous_toEuclid1 :
    Continuous (fun t : ℝ ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t) : EuclideanSpace ℝ (Fin 1))) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)

private lemma isProbabilityMeasure_unifEuclid1 : IsProbabilityMeasure unifEuclid1 := by
  constructor
  dsimp only [unifEuclid1]
  rw [Measure.map_apply continuous_toEuclid1.measurable MeasurableSet.univ, Set.preimage_univ,
    smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private lemma unifEuclid1_apply_Icc {a b : ℝ} (ha : -2 ≤ a) (hb : b ≤ 2) :
    unifEuclid1 {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Icc a b} =
      ENNReal.ofReal ((b - a) / 4) := by
  dsimp only [unifEuclid1]
  have hmeas_set : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Icc a b} :=
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  rw [Measure.map_apply continuous_toEuclid1.measurable hmeas_set]
  have hpre : (fun t : ℝ ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t) : EuclideanSpace ℝ (Fin 1))) ⁻¹'
      {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Icc a b} = Set.Icc a b := by ext t; simp
  rw [hpre, smul_apply, Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_self_of_subset_left (Set.Icc_subset_Icc ha hb), Real.volume_Icc, smul_eq_mul,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

private noncomputable def counterW₁ : Matrix (Fin 1) (Fin (1 + 1)) ℝ :=
  Matrix.of fun _ ↦ Fin.addCases (fun _ : Fin 1 ↦ (7 : ℝ)) (fun _ : Fin 1 ↦ 0)

private noncomputable def counterParam (δ : ℝ) : Fin (rpcSigmoidParamDim 1 1 1) → ℝ :=
  mkSigmoidParamVec counterW₁ (fun _ ↦ 0) (fun _ ↦ 16) (-8 + δ) 100 0

private lemma rpcSigmoidEval_counterParam (δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    rpcSigmoidEval (counterParam δ) z =
      100 * Real.sigmoid (16 * Real.sigmoid (7 * z.1.ofLp 0) + (-8 + δ)) := by
  dsimp only [counterParam]
  rw [rpcSigmoidEval_mkSigmoidParamVec, ANN.realizeEuclidScalar_singleHiddenLayer,
    Fin.sum_univ_one]
  have hmul : (counterW₁.mulVec (concatEuclid z).ofLp) 0 = 7 * z.1.ofLp 0 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [counterW₁, Matrix.of_apply, concatEuclid_ofLp, Fin.addCases_left,
      Fin.addCases_right, zero_mul, add_zero]
  rw [hmul]; ring_nf

private lemma dist_counterParam (δ₁ δ₂ : ℝ) :
    dist (counterParam δ₁) (counterParam δ₂) = |δ₁ - δ₂| := by
  refine le_antisymm ?_ ?_
  · rw [dist_pi_le_iff (abs_nonneg _)]
    refine fun idx ↦ Fin.addCases (fun i12 ↦ ?_) (fun _ ↦ ?_) idx
    · dsimp only [counterParam, mkSigmoidParamVec]
      simp only [Fin.addCases_left]
      refine Fin.addCases (fun i1 ↦ ?_) (fun _ ↦ ?_) i12
      · simp only [Fin.addCases_left]
        refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i1
        · simp only [Fin.addCases_left, dist_self]; exact abs_nonneg _
        · simp only [Fin.addCases_right, dist_self]; exact abs_nonneg _
      · simp only [Fin.addCases_right, Real.dist_eq]; exact le_of_eq (congrArg abs (by ring))
    · dsimp only [counterParam, mkSigmoidParamVec]
      simp only [Fin.addCases_right, dist_self]; exact abs_nonneg _
  · have hle := dist_le_pi_dist (counterParam δ₁) (counterParam δ₂)
      (Fin.castAdd 2 (Fin.natAdd (1 * (1 + 1) + 1 + 1) (0 : Fin 1)))
    simpa only [counterParam, mkSigmoidParamVec, Fin.addCases_left, Fin.addCases_right,
      Real.dist_eq, show (-8 + δ₁) - (-8 + δ₂) = δ₁ - δ₂ by ring] using hle

private lemma counterCenter_eval_bounds
    (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    (1 ≤ z.1.ofLp 0 → 99 ≤ rpcSigmoidEval (counterParam 0) z) ∧
      (z.1.ofLp 0 ≤ -1 → rpcSigmoidEval (counterParam 0) z ≤ 1) := by
  have hexp7 : (128 : ℝ) ≤ Real.exp 7 := by
    have hpow : (2 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) 7
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow ⊢; exact hpow
  have hexp_neg7 : Real.exp (-7) ≤ 1 / 128 := by
    rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hexp7
  have hsig7 : 128 / 129 ≤ Real.sigmoid 7 := by
    rw [Real.sigmoid_def, le_inv_comm₀ (by positivity) (by positivity)]; linarith
  have hsig_neg7 : Real.sigmoid (-7) ≤ 1 / 129 := by rw [Real.sigmoid_neg]; linarith
  rw [rpcSigmoidEval_counterParam, add_zero]
  refine ⟨fun hz1 ↦ ?_, fun hzn1 ↦ ?_⟩
  · have hs1 : 128 / 129 ≤ Real.sigmoid (7 * z.1.ofLp 0) :=
      hsig7.trans (Real.sigmoid_le (by linarith))
    have hs2 : 128 / 129 ≤ Real.sigmoid (16 * Real.sigmoid (7 * z.1.ofLp 0) + -8) :=
      hsig7.trans (Real.sigmoid_le (by linarith))
    linarith
  · have hs1 : Real.sigmoid (7 * z.1.ofLp 0) ≤ 1 / 129 :=
      (Real.sigmoid_le (by linarith)).trans hsig_neg7
    have hs2 : Real.sigmoid (16 * Real.sigmoid (7 * z.1.ofLp 0) + -8) ≤ 1 / 129 :=
      (Real.sigmoid_le (by linarith)).trans hsig_neg7
    linarith

/-- Concrete non-atomic product probability measure on
`EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)` and compact non-singleton three-layer
sigmoid `NeuralNetwork.ANN` critic family at `criticSupBound 0 100 = 100` satisfying every
standing assumption (`P_XY ≪ marginalProd P_XY`, `0 < α, β, γ, ρ, ε`, `cL < cU`, `0 < n, m`,
`IsCompact Θ`, `Θ.Nontrivial`, `IsBoundedCriticFamily Θ rpcSigmoidEval cL cU`,
`IsSmoothCriticFamily Θ rpcSigmoidEval ρ`) while strictly violating the unguarded
`32 * criticSupBound cL cU ^ 2` tail inequality. -/
theorem exists_counterexample_lemm_estimation_u_sq :
    ∃ (P_XY : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (_ : IsProbabilityMeasure P_XY)
      (Θ : Set (Fin (rpcSigmoidParamDim 1 1 1) → ℝ))
      (α β γ cL cU ρ ε : ℝ) (n m : ℕ),
      P_XY ≪ marginalProd P_XY ∧
      0 < α ∧ 0 < β ∧ 0 < γ ∧ cL < cU ∧ 0 < ρ ∧ 0 < ε ∧ 0 < n ∧ 0 < m ∧
      IsCompact Θ ∧ Θ.Nonempty ∧ Θ.Nontrivial ∧
      IsBoundedCriticFamily Θ rpcSigmoidEval cL cU ∧
      IsSmoothCriticFamily Θ rpcSigmoidEval ρ ∧
      2 * ((Metric.coveringNumber
          (Real.toNNReal (rpcCoveringRadius α β γ cL cU ρ ε)) Θ).toNat : ℝ) *
        (Real.exp (-(n : ℝ) * ε ^ 2 / (32 * criticRange cL cU ^ 2)) +
          Real.exp (-(m : ℝ) * ε ^ 2 / (32 * criticRange cL cU ^ 2 * α ^ 2)) +
          Real.exp (-(n : ℝ) * ε ^ 2 / (32 * criticSupBound cL cU ^ 2 * β ^ 2)) +
          Real.exp (-(m : ℝ) * ε ^ 2 / (32 * criticSupBound cL cU ^ 2 * γ ^ 2))) <
        (rpcSampleMeasure n m P_XY).real
          {s | ε ≤ rpcUniformDiscrepancy α β γ P_XY Θ rpcSigmoidEval s.1 s.2} := by
  have : IsProbabilityMeasure unifEuclid1 := isProbabilityMeasure_unifEuclid1
  let P_XY : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    unifEuclid1.prod unifEuclid1
  have hprob_P : IsProbabilityMeasure P_XY := inferInstance
  have hmarg_eq : marginalProd P_XY = P_XY := by rw [marginalProd_def]; simp [P_XY]
  have hac : P_XY ≪ marginalProd P_XY := by rw [hmarg_eq]
  let Θ : Set (Fin (rpcSigmoidParamDim 1 1 1) → ℝ) :=
    counterParam '' Set.Icc (-1 / 100 : ℝ) (1 / 100)
  have hcont_cp : Continuous counterParam :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
      rw [NNReal.coe_one, one_mul, dist_counterParam, Real.dist_eq]).continuous
  have hcomp : IsCompact Θ := isCompact_Icc.image hcont_cp
  have hcenter_mem : counterParam 0 ∈ Θ := ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hnontriv : Θ.Nontrivial :=
    ⟨counterParam (-1 / 100), ⟨-1 / 100, ⟨by norm_num, by norm_num⟩, rfl⟩,
      counterParam (1 / 100), ⟨1 / 100, ⟨by norm_num, by norm_num⟩, rfl⟩, fun heq ↦ by
        have hd := dist_counterParam (-1 / 100) (1 / 100)
        rw [heq, dist_self] at hd; norm_num at hd⟩
  have hsub_box : Θ ⊆ rpcSigmoidBox 1 1 1 17 0 100 := by
    rintro _ ⟨δ, hδ, rfl⟩
    exact mkSigmoidParamVec_mem_rpcSigmoidBox
      (fun _ c ↦ Fin.addCases
        (fun _ ↦ by simp only [counterW₁, Matrix.of_apply, Fin.addCases_left]; norm_num)
        (fun _ ↦ by simp only [counterW₁, Matrix.of_apply, Fin.addCases_right]; norm_num) c)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (abs_le.mpr ⟨by linarith [hδ.1], by linarith [hδ.2]⟩) (by norm_num) rfl
  have hbound : IsBoundedCriticFamily Θ rpcSigmoidEval 0 100 := by
    have hbox := isBoundedCriticFamily_rpcSigmoidBox 1 1 1 17 (by norm_num : (0 : ℝ) ≤ 100)
    rw [isBoundedCriticFamily_iff] at hbox ⊢
    exact fun θ hθ ↦ hbox θ (hsub_box hθ)
  have hsmooth : IsSmoothCriticFamily Θ rpcSigmoidEval 25 := by
    rw [isSmoothCriticFamily_iff]
    rintro z _ ⟨δ₁, _, rfl⟩ _ ⟨δ₂, _, rfl⟩
    rw [rpcSigmoidEval_counterParam, rpcSigmoidEval_counterParam, dist_counterParam, ← mul_sub,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 100)]
    have hlip := abs_sigmoid_sub_le
      (16 * Real.sigmoid (7 * z.1.ofLp 0) + (-8 + δ₁))
      (16 * Real.sigmoid (7 * z.1.ofLp 0) + (-8 + δ₂))
    rw [show (16 * Real.sigmoid (7 * z.1.ofLp 0) + (-8 + δ₁)) -
        (16 * Real.sigmoid (7 * z.1.ofLp 0) + (-8 + δ₂)) = δ₁ - δ₂ by ring] at hlip
    linarith
  refine ⟨P_XY, hprob_P, Θ, 1, 1, 1, 0, 100, 25, 4000, 1, 1,
    hac, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by omega, by omega, hcomp, ⟨counterParam 0, hcenter_mem⟩, hnontriv, hbound, hsmooth, ?_⟩
  have hM : criticRange 0 100 = 100 := by rw [criticRange_def]; norm_num
  have hU : criticSupBound 0 100 = 100 := by rw [criticSupBound_def]; norm_num
  have hrad : rpcCoveringRadius 1 1 1 0 100 25 4000 = 20 / 201 := by
    rw [rpcCoveringRadius_def, hU]; norm_num
  set r : ℝ≥0 := Real.toNNReal (rpcCoveringRadius 1 1 1 0 100 25 4000)
  have hcov_one : Metric.coveringNumber r Θ = 1 := by
    refine le_antisymm ?_ ?_
    · have hcov_sing : Metric.IsCover r Θ {counterParam 0} := by
        rintro _ ⟨δ, hδ, rfl⟩
        refine ⟨counterParam 0, Set.mem_singleton _, ?_⟩
        change edist (counterParam δ) (counterParam 0) ≤ (r : ℝ≥0∞)
        rw [edist_dist, dist_counterParam, sub_zero]
        refine ENNReal.ofReal_le_of_le_toReal ?_
        rw [ENNReal.coe_toReal, Real.coe_toNNReal _ (by rw [hrad]; positivity), hrad]
        have hδ_abs : |δ| ≤ 1 / 100 := abs_le.mpr ⟨by linarith [hδ.1], hδ.2⟩
        linarith
      exact (hcov_sing.coveringNumber_le_encard
        (Set.singleton_subset_iff.mpr hcenter_mem)).trans_eq (Set.encard_singleton _)
    · rw [Order.one_le_iff_pos, Metric.coveringNumber_pos_iff]
      exact ⟨counterParam 0, hcenter_mem⟩
  have hrhs_eq : 2 * ((Metric.coveringNumber r Θ).toNat : ℝ) *
      (Real.exp (-((1 : ℕ) : ℝ) * 4000 ^ 2 / (32 * criticRange 0 100 ^ 2)) +
        Real.exp (-((1 : ℕ) : ℝ) * 4000 ^ 2 / (32 * criticRange 0 100 ^ 2 * 1 ^ 2)) +
        Real.exp (-((1 : ℕ) : ℝ) * 4000 ^ 2 / (32 * criticSupBound 0 100 ^ 2 * 1 ^ 2)) +
        Real.exp (-((1 : ℕ) : ℝ) * 4000 ^ 2 / (32 * criticSupBound 0 100 ^ 2 * 1 ^ 2))) =
      8 * Real.exp (-50) := by rw [hcov_one, hM, hU]; norm_num; ring
  have hrhs_lt : 8 * Real.exp (-50) < 1 / 16 := by
    have hexp10 : (1024 : ℝ) ≤ Real.exp 10 := by
      have hpow : (2 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) 10
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow ⊢; exact hpow
    have hexp50 : (1024 : ℝ) ≤ Real.exp 50 := hexp10.trans (Real.exp_le_exp.mpr (by norm_num))
    have hneg50 : Real.exp (-50) ≤ 1 / 1024 := by
      rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hexp50
    linarith
  let S_pos : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    {x | x.ofLp 0 ∈ Set.Icc 1 2} ×ˢ Set.univ
  let S_neg : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    {x | x.ofLp 0 ∈ Set.Icc (-2) (-1)} ×ˢ Set.univ
  have hP_pos : P_XY S_pos = ENNReal.ofReal (1 / 4) := by
    dsimp only [P_XY, S_pos]
    rw [Measure.prod_prod, unifEuclid1_apply_Icc (by norm_num) (by norm_num),
      measure_univ, mul_one]; norm_num
  have hP_neg : P_XY S_neg = ENNReal.ofReal (1 / 4) := by
    dsimp only [P_XY, S_neg]
    rw [Measure.prod_prod, unifEuclid1_apply_Icc (by norm_num) (by norm_num),
      measure_univ, mul_one]; norm_num
  have hsample_prob : ∀ A : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      P_XY A = ENNReal.ofReal (1 / 4) →
      (rpcSampleMeasure 1 1 P_XY).real {s | s.1 0 ∈ A ∧ s.2 0 ∈ A} = 1 / 16 := fun A hPA ↦ by
    have hpi_eq : (Measure.pi fun _ : Fin 1 ↦ P_XY) {u : Fin 1 → _ | u 0 ∈ A} =
        ENNReal.ofReal (1 / 4) := by
      have heq : {u : Fin 1 → _ | u 0 ∈ A} = Set.pi Set.univ (fun _ : Fin 1 ↦ A) := by
        ext u; simp [Fin.forall_fin_one]
      rw [heq, Measure.pi_pi, Fin.prod_univ_one, hPA]
    have hset : {s : (Fin 1 → _) × (Fin 1 → _) | s.1 0 ∈ A ∧ s.2 0 ∈ A} =
        {u : Fin 1 → _ | u 0 ∈ A} ×ˢ {v : Fin 1 → _ | v 0 ∈ A} := by ext s; simp
    rw [rpcSampleMeasure_def, hmarg_eq, hset, Measure.real, Measure.prod_prod, hpi_eq,
      ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hbdd_disc : ∀ s : (Fin 1 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
      (Fin 1 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      BddAbove ((fun θ ↦ |rpcEmpiricalScore 1 1 1 s.1 s.2 (rpcSigmoidEval θ) -
        rpcPopulationScore 1 1 1 P_XY (rpcSigmoidEval θ)|) '' Θ) := fun s ↦ by
    refine ⟨20400, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    obtain ⟨hm_θ, hb_θ⟩ := (isBoundedCriticFamily_iff.mp hbound) θ hθ
    obtain ⟨_, hisq_θ⟩ := integrable_and_sq_of_bounded P_XY hm_θ hb_θ
    have hsq_le : ∀ z, rpcSigmoidEval θ z ^ 2 ≤ 10000 := fun z ↦ by
      nlinarith [(hb_θ z).1, (hb_θ z).2]
    have hemp_abs : |rpcEmpiricalScore 1 1 1 s.1 s.2 (rpcSigmoidEval θ)| ≤ 10200 := by
      rw [rpcEmpiricalScore_def, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
        Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul, one_mul, one_mul, one_mul, abs_le]
      exact ⟨by linarith [(hb_θ (s.1 0)).1, (hb_θ (s.2 0)).2,
          sq_nonneg (rpcSigmoidEval θ (s.1 0)), sq_nonneg (rpcSigmoidEval θ (s.2 0)),
          hsq_le (s.1 0), hsq_le (s.2 0)],
        by linarith [(hb_θ (s.1 0)).2, (hb_θ (s.2 0)).1, sq_nonneg (rpcSigmoidEval θ (s.1 0)),
          sq_nonneg (rpcSigmoidEval θ (s.2 0)), hsq_le (s.1 0), hsq_le (s.2 0)]⟩
    have hpop_eq : rpcPopulationScore 1 1 1 P_XY (rpcSigmoidEval θ) =
        -∫ z, rpcSigmoidEval θ z ^ 2 ∂P_XY := by rw [rpcPopulationScore_def, hmarg_eq]; ring
    have hpop_abs : |rpcPopulationScore 1 1 1 P_XY (rpcSigmoidEval θ)| ≤ 10000 := by
      rw [hpop_eq, abs_neg, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact (integral_mono hisq_θ (integrable_const 10000) hsq_le).trans_eq (by simp)
    exact (abs_sub _ _).trans (by linarith)
  set f₀ := rpcSigmoidEval (counterParam 0)
  obtain ⟨_, hb₀⟩ := (isBoundedCriticFamily_iff.mp hbound) (counterParam 0) hcenter_mem
  set pop₀ := rpcPopulationScore 1 1 1 P_XY f₀
  have hlhs_ge : (1 / 16 : ℝ) ≤ (rpcSampleMeasure 1 1 P_XY).real
      {s | 4000 ≤ rpcUniformDiscrepancy 1 1 1 P_XY Θ rpcSigmoidEval s.1 s.2} := by
    rcases le_total (-4901) pop₀ with hpop_hi | hpop_lo
    · refine (hsample_prob S_pos hP_pos).symm.trans_le (measureReal_mono (fun s ⟨hs1, hs2⟩ ↦ ?_)
        (measure_ne_top _ _))
      change 4000 ≤ rpcUniformDiscrepancy 1 1 1 P_XY Θ rpcSigmoidEval s.1 s.2
      have hemp_le : rpcEmpiricalScore 1 1 1 s.1 s.2 f₀ ≤ -9800 := by
        rw [rpcEmpiricalScore_def, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
          Fin.sum_univ_one]
        nlinarith [(counterCenter_eval_bounds (s.1 0)).1 hs1.1.1,
          (counterCenter_eval_bounds (s.2 0)).1 hs2.1.1, (hb₀ (s.1 0)).2, (hb₀ (s.2 0)).2]
      have hpt : 4000 ≤ |rpcEmpiricalScore 1 1 1 s.1 s.2 f₀ - pop₀| :=
        (by linarith : 4000 ≤ pop₀ - rpcEmpiricalScore 1 1 1 s.1 s.2 f₀).trans
          ((le_abs_self _).trans_eq (abs_sub_comm _ _))
      rw [rpcUniformDiscrepancy_def]
      exact hpt.trans (le_csSup (hbdd_disc s) ⟨counterParam 0, hcenter_mem, rfl⟩)
    · refine (hsample_prob S_neg hP_neg).symm.trans_le (measureReal_mono (fun s ⟨hs1, hs2⟩ ↦ ?_)
        (measure_ne_top _ _))
      change 4000 ≤ rpcUniformDiscrepancy 1 1 1 P_XY Θ rpcSigmoidEval s.1 s.2
      have hemp_ge : -2 ≤ rpcEmpiricalScore 1 1 1 s.1 s.2 f₀ := by
        rw [rpcEmpiricalScore_def, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
          Fin.sum_univ_one]
        nlinarith [(counterCenter_eval_bounds (s.1 0)).2 hs1.1.2,
          (counterCenter_eval_bounds (s.2 0)).2 hs2.1.2, (hb₀ (s.1 0)).1, (hb₀ (s.2 0)).1]
      have hpt : 4000 ≤ |rpcEmpiricalScore 1 1 1 s.1 s.2 f₀ - pop₀| :=
        (by linarith : 4000 ≤ rpcEmpiricalScore 1 1 1 s.1 s.2 f₀ - pop₀).trans (le_abs_self _)
      rw [rpcUniformDiscrepancy_def]
      exact hpt.trans (le_csSup (hbdd_disc s) ⟨counterParam 0, hcenter_mem, rfl⟩)
  rw [hrhs_eq]; exact hrhs_lt.trans_le hlhs_ge

end CounterexampleUSquared

/-! ### Universal Approximation of `jRPC` by Three-Layer Sigmoid `NeuralNetwork.ANN`s -/

section UniversalApproximation

private lemma exists_measurable_ae_eq_pair {Z : Type*} [MeasurableSpace Z]
    {μ ν : Measure Z} {f : Z → ℝ} (hfμ : AEStronglyMeasurable f μ)
    (hfν : AEStronglyMeasurable f ν) :
    ∃ g : Z → ℝ, Measurable g ∧ g =ᵐ[μ] f ∧ g =ᵐ[ν] f := by
  classical
  let gμ := hfμ.mk f
  let gν := hfν.mk f
  obtain ⟨Bμ, hBμ_sub, hBμ_meas, hBμ_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hfμ.ae_eq_mk)
  obtain ⟨Bν, hBν_sub, _, hBν_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hfν.ae_eq_mk)
  refine ⟨fun z ↦ if z ∈ Bμ then gν z else gμ z,
    Measurable.ite hBμ_meas hfν.stronglyMeasurable_mk.measurable
      hfμ.stronglyMeasurable_mk.measurable,
    ae_iff.mpr (measure_mono_null (fun z hz ↦ ?_) hBμ_null),
    ae_iff.mpr (measure_mono_null (fun z hz ↦ ?_) hBν_null)⟩
  · change ¬(if z ∈ Bμ then gν z else gμ z) = f z at hz
    split_ifs at hz with hzB
    · exact hzB
    · exact hBμ_sub fun heq : f z = gμ z ↦ hz heq.symm
  · change ¬(if z ∈ Bμ then gν z else gμ z) = f z at hz
    by_cases hzBν : z ∈ Bν
    · exact hzBν
    · split_ifs at hz with hzBμ
      · exact False.elim (hzBν (hBν_sub fun heq : f z = gν z ↦ hz heq.symm))
      · exact False.elim (hzBμ (hBμ_sub fun heq : f z = gμ z ↦ hz heq.symm))

private lemma abs_sub_clamp_le {a b x u : ℝ} (hab : a ≤ b) (hx : a ≤ x ∧ x ≤ b) :
    |x - max a (min b u)| ≤ |x - u| := by
  rcases le_or_gt b u with h1 | h1
  · rw [min_eq_left h1, max_eq_right hab, abs_of_nonpos (by linarith [hx.2]),
      abs_of_nonpos (by linarith [hx.2])]; linarith
  · rw [min_eq_right h1.le]
    rcases le_or_gt a u with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2.le, abs_of_nonneg (by linarith [hx.1]),
        abs_of_nonneg (by linarith [hx.1])]; linarith

private lemma clamp_integrands_ge {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (u : ℝ) :
    (u - (β / 2) * u ^ 2 ≤
        max (-α / γ) (min (1 / β) u) - (β / 2) * max (-α / γ) (min (1 / β) u) ^ 2) ∧
      (-α * u - (γ / 2) * u ^ 2 ≤
        -α * max (-α / γ) (min (1 / β) u) - (γ / 2) * max (-α / γ) (min (1 / β) u) ^ 2) := by
  set v := max (-α / γ) (min (1 / β) u)
  have hcL_lt : -α / γ < 1 / β :=
    (div_neg_of_neg_of_pos (neg_neg_of_pos hα) hγ).trans (by positivity)
  have h1 : |1 / β - v| ≤ |1 / β - u| := abs_sub_clamp_le hcL_lt.le ⟨hcL_lt.le, le_rfl⟩
  have h2 : |-α / γ - v| ≤ |-α / γ - u| := abs_sub_clamp_le hcL_lt.le ⟨le_rfl, hcL_lt.le⟩
  have hsq1 : (v - 1 / β) ^ 2 ≤ (u - 1 / β) ^ 2 := by
    nlinarith [h1, sq_abs (1 / β - v), sq_abs (1 / β - u), abs_nonneg (1 / β - v)]
  have hsq2 : (v + α / γ) ^ 2 ≤ (u + α / γ) ^ 2 := by
    rw [show -α / γ - v = -(v + α / γ) by ring, show -α / γ - u = -(u + α / γ) by ring,
      abs_neg, abs_neg] at h2
    nlinarith [h2, sq_abs (v + α / γ), sq_abs (u + α / γ), abs_nonneg (v + α / γ)]
  have hid1 : (v - (β / 2) * v ^ 2) - (u - (β / 2) * u ^ 2) =
      (β / 2) * ((u - 1 / β) ^ 2 - (v - 1 / β) ^ 2) := by field_simp [hβ.ne']; ring
  have hid2 : (-α * v - (γ / 2) * v ^ 2) - (-α * u - (γ / 2) * u ^ 2) =
      (γ / 2) * ((u + α / γ) ^ 2 - (v + α / γ) ^ 2) := by field_simp [hγ.ne']; ring
  exact ⟨by linarith [mul_nonneg (by positivity : 0 ≤ β / 2) (sub_nonneg.mpr hsq1)],
    by linarith [mul_nonneg (by positivity : 0 ≤ γ / 2) (sub_nonneg.mpr hsq2)]⟩

private lemma abs_rpcPopulationScore_sub_le_l1_sum {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {α β γ cL cU : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {g₁ g₂ : 𝒳 × 𝒴 → ℝ} (hg₁_meas : Measurable g₁) (hg₂_meas : Measurable g₂)
    (hg₁_bdd : ∀ z, cL ≤ g₁ z ∧ g₁ z ≤ cU) (hg₂_bdd : ∀ z, cL ≤ g₂ z ∧ g₂ z ≤ cU) :
    |rpcPopulationScore α β γ P_XY g₁ - rpcPopulationScore α β γ P_XY g₂| ≤
      (1 + α + (β + γ) * criticSupBound cL cU) *
        ∫ z, |g₁ z - g₂ z| ∂(P_XY + marginalProd P_XY) := by
  set U := criticSupBound cL cU
  have hU_nn : 0 ≤ U := criticSupBound_nonneg cL cU
  have hsq_pt : ∀ z, |g₁ z ^ 2 - g₂ z ^ 2| ≤ 2 * U * |g₁ z - g₂ z| := fun z ↦
    abs_sq_sub_sq_le (abs_le_criticSupBound (hg₁_bdd z).1 (hg₁_bdd z).2)
      (abs_le_criticSupBound (hg₂_bdd z).1 (hg₂_bdd z).2)
  have hbound_μ : ∀ (μ : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure μ],
      Integrable (fun z ↦ |g₁ z - g₂ z|) μ ∧
        (|(∫ z, g₁ z ∂μ) - ∫ z, g₂ z ∂μ| ≤ ∫ z, |g₁ z - g₂ z| ∂μ) ∧
        (|(∫ z, g₁ z ^ 2 ∂μ) - ∫ z, g₂ z ^ 2 ∂μ| ≤ 2 * U * ∫ z, |g₁ z - g₂ z| ∂μ) :=
    fun μ _ ↦ by
      obtain ⟨hi₁, hsq₁⟩ := integrable_and_sq_of_bounded μ hg₁_meas hg₁_bdd
      obtain ⟨hi₂, hsq₂⟩ := integrable_and_sq_of_bounded μ hg₂_meas hg₂_bdd
      refine ⟨(hi₁.sub hi₂).abs, ?_, ?_⟩
      · rw [← integral_sub hi₁ hi₂]
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z ↦ g₁ z - g₂ z)
      · rw [← integral_sub hsq₁ hsq₂, ← integral_const_mul]
        exact (by simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun z ↦ g₁ z ^ 2 - g₂ z ^ 2) :
            |∫ z, (g₁ z ^ 2 - g₂ z ^ 2) ∂μ| ≤ ∫ z, |g₁ z ^ 2 - g₂ z ^ 2| ∂μ).trans
          (integral_mono (hsq₁.sub hsq₂).abs ((hi₁.sub hi₂).abs.const_mul _) hsq_pt)
  obtain ⟨hdiff_P, hlin_P, hsq_P⟩ := hbound_μ P_XY
  obtain ⟨hdiff_Q, hlin_Q, hsq_Q⟩ := hbound_μ (marginalProd P_XY)
  rw [rpcPopulationScore_def, rpcPopulationScore_def, integral_add_measure hdiff_P hdiff_Q]
  set d₁ := (∫ z, g₁ z ∂P_XY) - ∫ z, g₂ z ∂P_XY
  set d₂ := (∫ z, g₁ z ∂marginalProd P_XY) - ∫ z, g₂ z ∂marginalProd P_XY
  set d₃ := (∫ z, g₁ z ^ 2 ∂P_XY) - ∫ z, g₂ z ^ 2 ∂P_XY
  set d₄ := (∫ z, g₁ z ^ 2 ∂marginalProd P_XY) - ∫ z, g₂ z ^ 2 ∂marginalProd P_XY
  have htri : |(∫ z, g₁ z ∂P_XY - α * ∫ z, g₁ z ∂marginalProd P_XY -
        (β / 2) * ∫ z, g₁ z ^ 2 ∂P_XY - (γ / 2) * ∫ z, g₁ z ^ 2 ∂marginalProd P_XY) -
      (∫ z, g₂ z ∂P_XY - α * ∫ z, g₂ z ∂marginalProd P_XY -
        (β / 2) * ∫ z, g₂ z ^ 2 ∂P_XY - (γ / 2) * ∫ z, g₂ z ^ 2 ∂marginalProd P_XY)| ≤
      |d₁| + α * |d₂| + (β / 2) * |d₃| + (γ / 2) * |d₄| := by
    rw [show (∫ z, g₁ z ∂P_XY - α * ∫ z, g₁ z ∂marginalProd P_XY -
          (β / 2) * ∫ z, g₁ z ^ 2 ∂P_XY - (γ / 2) * ∫ z, g₁ z ^ 2 ∂marginalProd P_XY) -
        (∫ z, g₂ z ∂P_XY - α * ∫ z, g₂ z ∂marginalProd P_XY -
          (β / 2) * ∫ z, g₂ z ^ 2 ∂P_XY - (γ / 2) * ∫ z, g₂ z ^ 2 ∂marginalProd P_XY) =
        (d₁ + -α * d₂) + (-(β / 2) * d₃ + -(γ / 2) * d₄) by dsimp only [d₁, d₂, d₃, d₄]; ring]
    exact abs_four_combo_le hα.le hβ.le hγ.le
  have h2 := mul_le_mul_of_nonneg_left hlin_Q hα.le
  have h3 := mul_le_mul_of_nonneg_left hsq_P (by positivity : 0 ≤ β / 2)
  have h4 := mul_le_mul_of_nonneg_left hsq_Q (by positivity : 0 ≤ γ / 2)
  set IP := ∫ z, |g₁ z - g₂ z| ∂P_XY
  set IQ := ∫ z, |g₁ z - g₂ z| ∂marginalProd P_XY
  have hIP_nn : 0 ≤ IP := integral_nonneg fun _ ↦ abs_nonneg _
  have hIQ_nn : 0 ≤ IQ := integral_nonneg fun _ ↦ abs_nonneg _
  linarith [mul_nonneg hα.le hIP_nn, mul_nonneg (mul_nonneg hγ.le hU_nn) hIP_nn,
    mul_nonneg (mul_nonneg hβ.le hU_nn) hIQ_nn,
    show (1 + α + (β + γ) * U) * (IP + IQ) =
      IP + α * IQ + (β / 2) * (2 * U * IP) + (γ / 2) * (2 * U * IQ) +
        (α * IP + (γ * U) * IP + (β * U) * IQ + IQ) by ring]

private def unconcatEuclid {dx dy : ℕ} (w : EuclideanSpace ℝ (Fin (dx + dy))) :
    EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) :=
  (WithLp.toLp 2 (fun i : Fin dx ↦ w.ofLp (Fin.castAdd dy i)),
    WithLp.toLp 2 (fun j : Fin dy ↦ w.ofLp (Fin.natAdd dx j)))

private lemma continuous_unconcatEuclid {dx dy : ℕ} :
    Continuous (unconcatEuclid (dx := dx) (dy := dy)) := by
  unfold unconcatEuclid
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin dx ↦ ℝ)).comp
    (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ (Fin.castAdd dy i))).prodMk
    ((PiLp.continuous_toLp 2 (fun _ : Fin dy ↦ ℝ)).comp
      (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ (Fin.natAdd dx j)))

private lemma unconcatEuclid_concatEuclid {dx dy : ℕ}
    (z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    unconcatEuclid (concatEuclid z) = z := by ext i <;> simp [unconcatEuclid]

/-- Neural-network universal approximation for Relative Predictive Coding: for any dimensions
`dx dy : ℕ`, parameters `α, β, γ > 0`, Borel probability measure `P_XY` on
`EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)`, and accuracy `ε > 0`, there exist hidden
width `N : ℕ` and parameter bound `B > 0` such that the compact bounded three-layer sigmoid critic
box `Θ = rpcSigmoidBox dx dy N B (-α / γ) (1 / β)` achieves `rpcApproxBias α β γ P_XY Θ
rpcSigmoidEval ≤ ε`. -/
theorem exists_rpcSigmoidBox_approxBias_le (dx dy : ℕ) {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (P_XY : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)))
    [IsProbabilityMeasure P_XY] {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (B : ℝ), 0 < B ∧
      let Θ := rpcSigmoidBox dx dy N B (-α / γ) (1 / β)
      IsCompact Θ ∧ Θ.Nonempty ∧
        IsBoundedCriticFamily Θ rpcSigmoidEval (-α / γ) (1 / β) ∧
        rpcApproxBias α β γ P_XY Θ rpcSigmoidEval ≤ ε := by
  set cL := -α / γ
  set cU := 1 / β
  have hc : cL < cU := (div_neg_of_neg_of_pos (neg_neg_of_pos hα) hγ).trans (by positivity)
  set M := cU - cL
  have hM_pos : 0 < M := sub_pos.mpr hc
  set U := criticSupBound cL cU
  have hU_pos : 0 < U := criticSupBound_pos hc
  set L_score := 1 + α + (β + γ) * U
  have hL_pos : 0 < L_score := by positivity
  -- Step 1: Near-optimal admissible critic and Borel measurable clamped critic f₁
  have hS_ne : (rpcPopulationScore α β γ P_XY '' admissibleCritics P_XY).Nonempty :=
    ⟨0, 0, zero_mem_admissibleCritics P_XY, rpcPopulationScore_zero α β γ P_XY⟩
  have hS_bdd := bddAbove_rpcPopulationScore_image α hβ hγ P_XY
  obtain ⟨_, ⟨f₀, hf₀_adm, rfl⟩, hf₀_gt⟩ :=
    exists_lt_of_lt_csSup hS_ne (by rw [← jRPC_def]; linarith : jRPC α β γ P_XY - ε / 2 < _)
  obtain ⟨hf₀_P, hf₀_Q⟩ := mem_admissibleCritics_iff.mp hf₀_adm
  obtain ⟨f₀_m, hf₀_meas, hae_P, hae_Q⟩ :=
    exists_measurable_ae_eq_pair hf₀_P.aestronglyMeasurable hf₀_Q.aestronglyMeasurable
  have hf₀m_P : MemLp f₀_m 2 P_XY := hf₀_P.ae_eq hae_P.symm
  have hf₀m_Q : MemLp f₀_m 2 (marginalProd P_XY) := hf₀_Q.ae_eq hae_Q.symm
  have hscore_f₀m : rpcPopulationScore α β γ P_XY f₀_m = rpcPopulationScore α β γ P_XY f₀ := by
    rw [rpcPopulationScore_def, rpcPopulationScore_def,
      integral_congr_ae hae_P, integral_congr_ae hae_Q,
      integral_congr_ae (hae_P.mono fun _ h ↦ congrArg (· ^ 2) h),
      integral_congr_ae (hae_Q.mono fun _ h ↦ congrArg (· ^ 2) h)]
  let f₁ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ :=
    fun z ↦ max cL (min cU (f₀_m z))
  have hf₁_meas : Measurable f₁ := measurable_const.max (measurable_const.min hf₀_meas)
  have hf₁_bdd : ∀ z, cL ≤ f₁ z ∧ f₁ z ≤ cU := fun z ↦
    ⟨le_max_left _ _, max_le hc.le (min_le_left _ _)⟩
  obtain ⟨hintP_f₁, hintPsq_f₁⟩ := integrable_and_sq_of_bounded P_XY hf₁_meas hf₁_bdd
  obtain ⟨hintQ_f₁, hintQsq_f₁⟩ :=
    integrable_and_sq_of_bounded (marginalProd P_XY) hf₁_meas hf₁_bdd
  have hf₁_score_ge : rpcPopulationScore α β γ P_XY f₀_m ≤ rpcPopulationScore α β γ P_XY f₁ := by
    have hpos_le : (∫ z, f₀_m z ∂P_XY) - (β / 2) * (∫ z, f₀_m z ^ 2 ∂P_XY) ≤
        (∫ z, f₁ z ∂P_XY) - (β / 2) * (∫ z, f₁ z ^ 2 ∂P_XY) := by
      rw [← integral_const_mul, ← integral_sub (hf₀m_P.integrable one_le_two)
          (hf₀m_P.integrable_sq.const_mul _),
        ← integral_const_mul, ← integral_sub hintP_f₁ (hintPsq_f₁.const_mul _)]
      exact integral_mono ((hf₀m_P.integrable one_le_two).sub (hf₀m_P.integrable_sq.const_mul _))
        (hintP_f₁.sub (hintPsq_f₁.const_mul _)) fun z ↦ (clamp_integrands_ge hα hβ hγ (f₀_m z)).1
    have hneg_le : -α * (∫ z, f₀_m z ∂marginalProd P_XY) -
          (γ / 2) * (∫ z, f₀_m z ^ 2 ∂marginalProd P_XY) ≤
        -α * (∫ z, f₁ z ∂marginalProd P_XY) -
          (γ / 2) * (∫ z, f₁ z ^ 2 ∂marginalProd P_XY) := by
      rw [show -α * (∫ z, f₀_m z ∂marginalProd P_XY) =
            ∫ z, (-α) * f₀_m z ∂marginalProd P_XY from (integral_const_mul (-α) f₀_m).symm,
        show -α * (∫ z, f₁ z ∂marginalProd P_XY) =
            ∫ z, (-α) * f₁ z ∂marginalProd P_XY from (integral_const_mul (-α) f₁).symm,
        ← integral_const_mul (γ / 2), ← integral_const_mul (γ / 2),
        ← integral_sub ((hf₀m_Q.integrable one_le_two).const_mul (-α))
          (hf₀m_Q.integrable_sq.const_mul (γ / 2)),
        ← integral_sub (hintQ_f₁.const_mul (-α)) (hintQsq_f₁.const_mul (γ / 2))]
      exact integral_mono
        (((hf₀m_Q.integrable one_le_two).const_mul (-α)).sub
          (hf₀m_Q.integrable_sq.const_mul (γ / 2)))
        ((hintQ_f₁.const_mul (-α)).sub (hintQsq_f₁.const_mul (γ / 2))) fun z ↦ by
          simpa only [Pi.sub_apply, neg_mul] using (clamp_integrands_ge hα hβ hγ (f₀_m z)).2
    rw [rpcPopulationScore_def, rpcPopulationScore_def]; linarith
  have hf₁_le_j : rpcPopulationScore α β γ P_XY f₁ ≤ jRPC α β γ P_XY := by
    rw [jRPC_def]
    exact le_csSup hS_bdd ⟨f₁, mem_admissibleCritics_of_bounded hf₁_meas
      (fun z ↦ abs_le_criticSupBound (hf₁_bdd z).1 (hf₁_bdd z).2), rfl⟩
  have hf₁_gap : |rpcPopulationScore α β γ P_XY f₁ - jRPC α β γ P_XY| ≤ ε / 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hf₁_le_j)]; linarith [hscore_f₀m, hf₀_gt, hf₁_score_ge]
  -- Step 2: L¹(P_XY + marginalProd P_XY) approximation by a strictly interior continuous map g₂
  set μ_sum := P_XY + marginalProd P_XY
  have : IsFiniteMeasure μ_sum := inferInstance
  have hμ_sum_univ : μ_sum.real Set.univ = 2 := by
    dsimp only [μ_sum]
    rw [Measure.real, add_apply, measure_univ, measure_univ,
      ENNReal.toReal_add ENNReal.one_ne_top ENNReal.one_ne_top]
    norm_num
  set δ_L1 := ε / (2 * L_score)
  have hδ_L1 : 0 < δ_L1 := div_pos hε (by positivity)
  have hf₁_int_sum : Integrable f₁ μ_sum := hintP_f₁.add_measure hintQ_f₁
  obtain ⟨g₀, hg₀_l1, hg₀_int⟩ :=
    hf₁_int_sum.exists_boundedContinuous_integral_sub_le (ε := δ_L1 / 3) (by positivity)
  let g₁ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ :=
    fun z ↦ max cL (min cU (g₀ z))
  have hg₁_cont : Continuous g₁ := continuous_const.max (continuous_const.min g₀.continuous)
  have hg₁_bdd : ∀ z, cL ≤ g₁ z ∧ g₁ z ≤ cU := fun z ↦
    ⟨le_max_left _ _, max_le hc.le (min_le_left _ _)⟩
  have hg₁_int_sum : Integrable g₁ μ_sum :=
    (integrable_and_sq_of_bounded P_XY hg₁_cont.measurable hg₁_bdd).1.add_measure
      (integrable_and_sq_of_bounded (marginalProd P_XY) hg₁_cont.measurable hg₁_bdd).1
  have hg₁_l1 : ∫ z, |f₁ z - g₁ z| ∂μ_sum ≤ δ_L1 / 3 := by
    refine (integral_mono (hf₁_int_sum.sub hg₁_int_sum).abs
      (hf₁_int_sum.sub hg₀_int).norm fun z ↦ ?_).trans hg₀_l1
    simp only [Pi.sub_apply, Real.norm_eq_abs, g₁]
    exact abs_sub_clamp_le hc.le (hf₁_bdd z)
  set lam := min (1 / 2) (δ_L1 / (3 * M))
  have hlam_pos : 0 < lam := lt_min (by norm_num) (by positivity)
  let g₂ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ :=
    fun z ↦ (1 - lam) * g₁ z + lam * ((cL + cU) / 2)
  have hg₂_cont : Continuous g₂ := (continuous_const.mul hg₁_cont).add continuous_const
  have hg₂_strict : ∀ z, cL + lam * M / 2 ≤ g₂ z ∧ g₂ z ≤ cU - lam * M / 2 := fun z ↦ by
    have : lam ≤ 1 / 2 := min_le_left _ _
    dsimp only [g₂, M]; exact ⟨by nlinarith [(hg₁_bdd z).1], by nlinarith [(hg₁_bdd z).2]⟩
  have hg₂_bdd : ∀ z, cL ≤ g₂ z ∧ g₂ z ≤ cU := fun z ↦
    ⟨by linarith [(hg₂_strict z).1, mul_pos hlam_pos hM_pos],
      by linarith [(hg₂_strict z).2, mul_pos hlam_pos hM_pos]⟩
  have hg₂_int_sum : Integrable g₂ μ_sum :=
    (integrable_and_sq_of_bounded P_XY hg₂_cont.measurable hg₂_bdd).1.add_measure
      (integrable_and_sq_of_bounded (marginalProd P_XY) hg₂_cont.measurable hg₂_bdd).1
  have hg₁_g₂_l1 : ∫ z, |g₁ z - g₂ z| ∂μ_sum ≤ δ_L1 / 3 := by
    have hpt : ∀ z, |g₁ z - g₂ z| ≤ lam * M / 2 := fun z ↦ by
      rw [show g₁ z - g₂ z = lam * (g₁ z - (cL + cU) / 2) by dsimp only [g₂]; ring,
        abs_mul, abs_of_pos hlam_pos]
      have hmid : |g₁ z - (cL + cU) / 2| ≤ M / 2 :=
        abs_le.mpr ⟨by dsimp only [M]; linarith [(hg₁_bdd z).1],
          by dsimp only [M]; linarith [(hg₁_bdd z).2]⟩
      nlinarith
    calc ∫ z, |g₁ z - g₂ z| ∂μ_sum
        ≤ ∫ _z, (lam * M / 2) ∂μ_sum :=
          integral_mono (hg₁_int_sum.sub hg₂_int_sum).abs (integrable_const _) hpt
      _ = lam * M := by rw [integral_const, hμ_sum_univ]; ring
      _ ≤ (δ_L1 / (3 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le
      _ = δ_L1 / 3 := by field_simp [hM_pos.ne']
  -- Step 3: Compact Euclidean ball covering all but tiny μ_sum-mass
  let ballPre (k : ℕ) : Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :=
    {z | ‖concatEuclid z‖ ≤ (k : ℝ)}
  have hball_meas : ∀ k, MeasurableSet (ballPre k) := fun k ↦
    measurableSet_le continuous_concatEuclid.norm.measurable measurable_const
  let oneFn : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ := 1
  have htend_compl : Tendsto (fun k : ℕ ↦ ∫ z, (ballPre k)ᶜ.indicator oneFn z ∂μ_sum)
      atTop (nhds 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence
        (F := fun (k : ℕ) z ↦ (ballPre k)ᶜ.indicator oneFn z)
        (f := fun _ ↦ (0 : ℝ)) oneFn
        (fun k ↦ (measurable_const.indicator (hball_meas k).compl).aestronglyMeasurable)
        (integrable_const 1)
        (fun k ↦ ae_of_all _ fun z ↦ by by_cases hz : z ∈ (ballPre k)ᶜ <;> simp [oneFn, hz])
        (ae_of_all _ fun z ↦ tendsto_atTop_of_eventually_const (i₀ := ⌈‖concatEuclid z‖⌉₊)
          fun k hk ↦ by
            have hmem : z ∈ ballPre k := (Nat.le_ceil ‖concatEuclid z‖).trans (Nat.cast_le.mpr hk)
            simp [hmem])
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp htend_compl (δ_L1 / (6 * M)) (by positivity)
  have hcompl_mass : μ_sum.real (ballPre k₀)ᶜ ≤ δ_L1 / (6 * M) := by
    have hlt := hk₀ k₀ le_rfl
    rw [Real.dist_eq, sub_zero, show oneFn = 1 from rfl,
      integral_indicator_one (hball_meas k₀).compl, abs_of_nonneg measureReal_nonneg] at hlt
    exact hlt.le
  -- Step 4: Logit inversion and Cybenko approximation on K = Metric.closedBall 0 k₀
  let sMap : EuclideanSpace ℝ (Fin (dx + dy)) → ℝ := fun w ↦ (g₂ (unconcatEuclid w) - cL) / M
  have hsMap_cont : Continuous sMap :=
    ((hg₂_cont.comp continuous_unconcatEuclid).sub continuous_const).div_const M
  have hsMap_bounds : ∀ w, lam / 2 ≤ sMap w ∧ sMap w ≤ 1 - lam / 2 := fun w ↦ by
    obtain ⟨h1, h2⟩ := hg₂_strict (unconcatEuclid w)
    exact ⟨(le_div_iff₀ hM_pos).mpr (by linarith), (div_le_iff₀ hM_pos).mpr (by linarith)⟩
  let logitTarget : EuclideanSpace ℝ (Fin (dx + dy)) → ℝ :=
    fun w ↦ Real.log (sMap w / (1 - sMap w))
  have hs_pos : ∀ w, 0 < sMap w := fun w ↦ by linarith [(hsMap_bounds w).1, hlam_pos]
  have hs_one : ∀ w, 0 < 1 - sMap w := fun w ↦ by linarith [(hsMap_bounds w).2, hlam_pos]
  have hlogit_cont : Continuous logitTarget :=
    Continuous.log (Continuous.div hsMap_cont (Continuous.sub continuous_const hsMap_cont)
      fun w ↦ (hs_one w).ne') fun w ↦ (div_pos (hs_pos w) (hs_one w)).ne'
  let K : Set (EuclideanSpace ℝ (Fin (dx + dy))) := Metric.closedBall 0 (k₀ : ℝ)
  set δ_net := δ_L1 / (12 * M)
  have hδ_net : 0 < δ_net := by positivity
  obtain ⟨N, W₁, b₁, w₂, b₂, happrox⟩ := exists_singleHiddenLayer_sigmoid_approx_compact
    (isCompact_closedBall 0 (k₀ : ℝ)) hlogit_cont.continuousOn hδ_net
  let θStar := mkSigmoidParamVec W₁ b₁ w₂ b₂ (cU - cL) cL
  let B : ℝ := 1 + ∑ i : Fin (rpcSigmoidParamDim dx dy N), |θStar i|
  have hB_pos : 0 < B := by
    dsimp only [B]; linarith [Finset.sum_nonneg (s := Finset.univ)
      fun (i : Fin (rpcSigmoidParamDim dx dy N)) _ ↦ abs_nonneg (θStar i)]
  have hθ_le_B : ∀ i : Fin (rpcSigmoidParamDim dx dy N), |θStar i| ≤ B := fun i ↦ by
    dsimp only [B]; linarith [Finset.single_le_sum (f := fun j ↦ |θStar j|)
      (fun j _ ↦ abs_nonneg (θStar j)) (Finset.mem_univ i)]
  have hθStar_mem : θStar ∈ rpcSigmoidBox dx dy N B cL cU :=
    mkSigmoidParamVec_mem_rpcSigmoidBox
      (fun r c ↦ by
        simpa only [θStar, mkSigmoidParamVec, Fin.addCases_left, Equiv.symm_apply_apply] using
          hθ_le_B (Fin.castAdd 2 (Fin.castAdd 1 (Fin.castAdd N
            (Fin.castAdd N (finProdFinEquiv (r, c)))))))
      (fun k ↦ by
        simpa only [θStar, mkSigmoidParamVec, Fin.addCases_left, Fin.addCases_right] using
          hθ_le_B (Fin.castAdd 2 (Fin.castAdd 1 (Fin.castAdd N (Fin.natAdd (N * (dx + dy)) k)))))
      (fun k ↦ by
        simpa only [θStar, mkSigmoidParamVec, Fin.addCases_left, Fin.addCases_right] using
          hθ_le_B (Fin.castAdd 2 (Fin.castAdd 1 (Fin.natAdd (N * (dx + dy) + N) k))))
      (by
        simpa only [θStar, mkSigmoidParamVec, Fin.addCases_left, Fin.addCases_right] using
          hθ_le_B (Fin.castAdd 2 (Fin.natAdd (N * (dx + dy) + N + N) 0))) rfl rfl
  -- Step 5: Bound L¹(μ_sum) error between rpcSigmoidEval θStar and g₂, then conclude
  have hθStar_bdd := (isBoundedCriticFamily_iff.mp
    (isBoundedCriticFamily_rpcSigmoidBox dx dy N B hc.le)) θStar hθStar_mem
  have hθStar_int_sum : Integrable (rpcSigmoidEval θStar) μ_sum :=
    (integrable_and_sq_of_bounded P_XY hθStar_bdd.1 hθStar_bdd.2).1.add_measure
      (integrable_and_sq_of_bounded (marginalProd P_XY) hθStar_bdd.1 hθStar_bdd.2).1
  have hnet_g₂_l1 : ∫ z, |g₂ z - rpcSigmoidEval θStar z| ∂μ_sum ≤ δ_L1 / 3 := by
    have hpt_on : ∀ z ∈ ballPre k₀, |g₂ z - rpcSigmoidEval θStar z| ≤ M * δ_net := fun z hz ↦ by
      have hwK : concatEuclid z ∈ K := by
        simp only [K, Metric.mem_closedBall, dist_zero_right]; exact hz
      have hg₂_eq : g₂ z = M * Real.sigmoid (logitTarget (concatEuclid z)) + cL := by
        rw [Real.sigmoid_log_div_one_sub (hs_pos (concatEuclid z))
          (by linarith [hs_one (concatEuclid z)])]
        dsimp only [sMap]; rw [unconcatEuclid_concatEuclid, mul_div_cancel₀ _ hM_pos.ne']; ring
      have hev := rpcSigmoidEval_mkSigmoidParamVec W₁ b₁ w₂ b₂ (cU - cL) cL z
      change rpcSigmoidEval θStar z = _ at hev
      rw [hg₂_eq, hev]; dsimp only [M]
      rw [show (cU - cL) * Real.sigmoid (logitTarget (concatEuclid z)) + cL -
            ((cU - cL) * Real.sigmoid ((ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar
              Real.sigmoid rfl rfl (concatEuclid z)) + cL) =
          (cU - cL) * (Real.sigmoid (logitTarget (concatEuclid z)) -
            Real.sigmoid ((ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar
              Real.sigmoid rfl rfl (concatEuclid z))) by ring,
        abs_mul, abs_of_pos hM_pos, abs_sub_comm]
      have h1 := (abs_sigmoid_sub_le _ _).trans
        (mul_le_mul_of_nonneg_left (happrox (concatEuclid z) hwK).le (by norm_num))
      nlinarith
    have h1_int : Integrable (fun z ↦ M * (ballPre k₀)ᶜ.indicator 1 z) μ_sum :=
      ((integrable_const (1 : ℝ)).indicator (hball_meas k₀).compl).const_mul M
    let dom : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ :=
      fun z ↦ M * δ_net + M * (ballPre k₀)ᶜ.indicator 1 z
    have hdom_int : Integrable dom μ_sum := (integrable_const (M * δ_net)).add h1_int
    have hpt_dom : ∀ z, |g₂ z - rpcSigmoidEval θStar z| ≤ dom z := fun z ↦ by
      dsimp only [dom]
      by_cases hz : z ∈ ballPre k₀
      · rw [Set.indicator_of_notMem (not_not_intro hz), mul_zero, add_zero]; exact hpt_on z hz
      · rw [Set.indicator_of_mem hz, Pi.one_apply, mul_one]
        have hall : |g₂ z - rpcSigmoidEval θStar z| ≤ M := abs_le.mpr
          ⟨by dsimp only [M]; linarith [(hg₂_bdd z).1, (hθStar_bdd.2 z).2],
            by dsimp only [M]; linarith [(hg₂_bdd z).2, (hθStar_bdd.2 z).1]⟩
        linarith [mul_pos hM_pos hδ_net]
    calc ∫ z, |g₂ z - rpcSigmoidEval θStar z| ∂μ_sum
        ≤ ∫ z, dom z ∂μ_sum := integral_mono (hg₂_int_sum.sub hθStar_int_sum).abs hdom_int hpt_dom
      _ = (∫ _z, M * δ_net ∂μ_sum) + ∫ z, M * (ballPre k₀)ᶜ.indicator 1 z ∂μ_sum :=
          integral_add (integrable_const (M * δ_net)) h1_int
      _ = μ_sum.real Set.univ * (M * δ_net) + M * μ_sum.real (ballPre k₀)ᶜ := by
          rw [integral_const, smul_eq_mul, integral_const_mul,
            integral_indicator_one (hball_meas k₀).compl]
      _ ≤ 2 * (M * (δ_L1 / (12 * M))) + M * (δ_L1 / (6 * M)) := by
          rw [hμ_sum_univ]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcompl_mass hM_pos.le)
      _ = δ_L1 / 3 := by field_simp [hM_pos.ne']; ring
  have htot_l1 : ∫ z, |f₁ z - rpcSigmoidEval θStar z| ∂μ_sum ≤ δ_L1 := by
    have hint12 : Integrable (fun z ↦ |f₁ z - g₁ z|) μ_sum := (hf₁_int_sum.sub hg₁_int_sum).abs
    have hint23 : Integrable (fun z ↦ |g₁ z - g₂ z|) μ_sum := (hg₁_int_sum.sub hg₂_int_sum).abs
    have hint123 : Integrable (fun z ↦ |f₁ z - g₁ z| + |g₁ z - g₂ z|) μ_sum := hint12.add hint23
    have hint34 : Integrable (fun z ↦ |g₂ z - rpcSigmoidEval θStar z|) μ_sum :=
      (hg₂_int_sum.sub hθStar_int_sum).abs
    calc ∫ z, |f₁ z - rpcSigmoidEval θStar z| ∂μ_sum
        ≤ ∫ z, (|f₁ z - g₁ z| + |g₁ z - g₂ z| + |g₂ z - rpcSigmoidEval θStar z|) ∂μ_sum :=
          integral_mono (hf₁_int_sum.sub hθStar_int_sum).abs (hint123.add hint34) fun z ↦ by
            rw [show f₁ z - rpcSigmoidEval θStar z =
              (f₁ z - g₁ z) + (g₁ z - g₂ z) + (g₂ z - rpcSigmoidEval θStar z) by ring]
            linarith [abs_add_le ((f₁ z - g₁ z) + (g₁ z - g₂ z))
              (g₂ z - rpcSigmoidEval θStar z), abs_add_le (f₁ z - g₁ z) (g₁ z - g₂ z)]
      _ = (∫ z, (|f₁ z - g₁ z| + |g₁ z - g₂ z|) ∂μ_sum) +
            ∫ z, |g₂ z - rpcSigmoidEval θStar z| ∂μ_sum := integral_add hint123 hint34
      _ = (∫ z, |f₁ z - g₁ z| ∂μ_sum) + (∫ z, |g₁ z - g₂ z| ∂μ_sum) +
            ∫ z, |g₂ z - rpcSigmoidEval θStar z| ∂μ_sum := by
          rw [(integral_add hint12 hint23 : (∫ z, (|f₁ z - g₁ z| + |g₁ z - g₂ z|) ∂μ_sum) = _)]
      _ ≤ δ_L1 := by linarith
  have hscore_diff : |rpcPopulationScore α β γ P_XY f₁ -
      rpcPopulationScore α β γ P_XY (rpcSigmoidEval θStar)| ≤ ε / 2 :=
    ((abs_rpcPopulationScore_sub_le_l1_sum hα hβ hγ P_XY hf₁_meas hθStar_bdd.1
      hf₁_bdd hθStar_bdd.2).trans (mul_le_mul_of_nonneg_left htot_l1 hL_pos.le)).trans_eq
      (by change L_score * δ_L1 = ε / 2; dsimp only [δ_L1]; field_simp [hL_pos.ne'])
  have hθStar_gap : |rpcPopulationScore α β γ P_XY (rpcSigmoidEval θStar) - jRPC α β γ P_XY| ≤
      ε := by
    rw [show rpcPopulationScore α β γ P_XY (rpcSigmoidEval θStar) - jRPC α β γ P_XY =
      (rpcPopulationScore α β γ P_XY (rpcSigmoidEval θStar) - rpcPopulationScore α β γ P_XY f₁) +
        (rpcPopulationScore α β γ P_XY f₁ - jRPC α β γ P_XY) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_sub_comm]; linarith)
  refine ⟨N, B, hB_pos, isCompact_rpcSigmoidBox dx dy N B cL cU, ⟨θStar, hθStar_mem⟩,
    isBoundedCriticFamily_rpcSigmoidBox dx dy N B hc.le, ?_⟩
  rw [rpcApproxBias_def]
  refine le_trans (csInf_le ?_ ⟨θStar, hθStar_mem, rfl⟩) hθStar_gap
  refine ⟨0, ?_⟩; rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _

end UniversalApproximation

end Papers.arxiv_2103_11275
