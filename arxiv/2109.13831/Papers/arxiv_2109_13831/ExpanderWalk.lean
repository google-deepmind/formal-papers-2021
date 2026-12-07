module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, "T-product Tensor Expander
   Chernoff Bound", arXiv:2109.13831 (v1), https://arxiv.org/abs/2109.13831. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.BlockChernoff
public import PaperLib.Probability.MixingCutoff.ExpanderCutoff
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2109_13831.CompoundNorms
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Expander Random Walk Operator Norm Contraction and Product Moment Bounds

This module formalizes Section 4.1 of *T-product Tensor Expander Chernoff Bound*
(`arXiv:2109.13831v1`), establishing spectral contraction and expectation bounds for sequential
T-products of tensor exponentials along a stationary random walk on a regular spectral expander:

1. **Stationary expander random walk and `1_V^⊥` contraction**: `stationaryWalkLaw` (from
   `Measure.uniformOfFinset Finset.univ` and `SimpleGraph.srwKernel`), finite-prefix expectation
   `stationaryWalkLaw_integral_prefix`, and complex `ℓ²` contraction
   `randomWalkMatrix_mulVec_norm_sq_le`.
2. **Kronecker lift, projections, and Lemma 8**: `Idx`, `expanderGen`,
   `exp_smul_expanderGen`, `norm_expanderGen_le`, `expanderBlockDiag`, `expanderWalkOp`,
   `walkProjPar`, `walkProjPerp`, and the four step contraction bounds `expanderWalk_*_step_*_le`
   / `expanderWalk_step_norm_bounds`.
3. **Vectorization identity, DFT trace comparison, and Lemma 9**:
   `walkExpProd`, `walkExpProdRev`, `walkInitVec`, `expanderWalk_expectation_bcircTrace_eq`,
   `tTrace_tMul_tConjTranspose_re_le_bcircTrace`, `expanderWalk_expectation_bcircTrace_le_pow`,
   `expanderWalk_expectation_bcircTrace_le`, and `expanderWalk_expectation_tTrace_le`.

## Formalization Notes

- Eq. (1524) and line 1532 write $\mathbb{IO}_{p^2} \otimes \mathrm{Vec}(\mathbf{I}_m)$ where
  $\mathbb{IO}_{p^2}$ has ones in the first column ($p^2$ entries); for $p \ge 2$, summing over all
  $(k_1, k_2) \in \mathrm{Fin}\,p \times \mathrm{Fin}\,p$ does not equal $\mathrm{bcircTrace}$ or
  $\mathrm{tTrace}$. Using the diagonal indicator `walkInitVec` on $\mathrm{Fin}\,p \times
  \mathrm{Fin}\,m$ ($ij_1 = ij_2$) yields the exact identity with `bcircTrace`, and DFT positivity
  on `P ⋆ₜ Pᴴ` bounds `tTrace` by `bcircTrace`.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Kronecker MatrixOrder ComplexOrder InnerProductSpace ENNReal
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2109_13831

/-! ### 1. Stationary Expander Random Walk and Spectral Contraction on `1_V^⊥` -/

section StationaryWalk

/-- Path law of the stationary simple random walk on a finite graph `G` with positive degrees,
started from `Measure.uniformOfFinset Finset.univ` and evolving under `G.srwKernel`. -/
def stationaryWalkLaw {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) : Measure (ℕ → V) :=
  TauCeti.Probability.markovChainLaw (Measure.uniformOfFinset (Finset.univ : Finset V))
    (G.srwKernel hdeg)

theorem stationaryWalkLaw_def {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) :
    stationaryWalkLaw G hdeg =
      TauCeti.Probability.markovChainLaw (Measure.uniformOfFinset (Finset.univ : Finset V))
        (G.srwKernel hdeg) := rfl

private lemma isProbabilityMeasure_uniformOfFinset_univ (V : Type*) [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset V)) := by
  refine ⟨?_⟩; rw [Measure.uniformOfFinset_apply]
  have hn : (Fintype.card V : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [Finset.card_univ, ENNReal.div_self hn (ENNReal.natCast_ne_top _)]

/-- The stationary simple random walk path law is a probability measure. -/
instance instIsProbabilityMeasureStationaryWalkLaw {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) : IsProbabilityMeasure (stationaryWalkLaw G hdeg) := by
  have := isProbabilityMeasure_uniformOfFinset_univ V
  rw [stationaryWalkLaw_def]; infer_instance

private lemma srwKernel_singleton_toReal_eq_randomWalkMatrix {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) (x y : V) :
    (G.srwKernel hdeg x {y}).toReal = G.randomWalkMatrix x y := by
  classical
  rw [G.srwKernel_apply_singleton hdeg x y, G.srwPMF_apply hdeg x y,
    G.randomWalkMatrix_apply_of_degree_pos (hdeg x) y]
  split_ifs <;> simp [ENNReal.toReal_inv]

/-- Every real observable depending only on the first `n + 1` steps of the walk is integrable
under `stationaryWalkLaw`. -/
theorem integrable_stationaryWalkLaw_prefix {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) (n : ℕ) (Φ : (Fin (n + 1) → V) → ℝ) :
    Integrable (fun ω : ℕ → V ↦ Φ (fun j : Fin (n + 1) ↦ ω j.1))
      (stationaryWalkLaw G hdeg) := by
  have hπ : Measurable (fun (ω : ℕ → V) (j : Fin (n + 1)) ↦ ω j.1) := by fun_prop
  have : DiscreteMeasurableSpace (Fin (n + 1) → V) := inferInstance
  have : IsProbabilityMeasure ((stationaryWalkLaw G hdeg).map fun ω (j : Fin (n + 1)) ↦ ω j.1) :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
  exact Integrable.of_finite.comp_measurable hπ

/-- Expectation of a finite-prefix observable `Φ(ω_0, …, ω_n)` under `stationaryWalkLaw`,
expressed via `G.randomWalkMatrix`. -/
theorem stationaryWalkLaw_integral_prefix {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) (n : ℕ) (Φ : (Fin (n + 1) → V) → ℝ) :
    ∫ ω, Φ (fun j : Fin (n + 1) ↦ ω j.1) ∂(stationaryWalkLaw G hdeg) =
      (Fintype.card V : ℝ)⁻¹ * ∑ w : Fin (n + 1) → V,
        (∏ i : Fin n, G.randomWalkMatrix (w i.castSucc) (w i.succ)) * Φ w := by
  let proj : (ℕ → V) → (Fin (n + 1) → V) := fun ω j ↦ ω j.1
  have hproj : Measurable proj := by fun_prop
  have : DiscreteMeasurableSpace (Fin (n + 1) → V) := inferInstance
  let μ := (stationaryWalkLaw G hdeg).map proj
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hproj.aemeasurable).mpr inferInstance
  have hmap : ∫ ω, Φ (proj ω) ∂(stationaryWalkLaw G hdeg) = ∫ w, Φ w ∂μ :=
    (MeasureTheory.integral_map hproj.aemeasurable Measurable.of_discrete.aestronglyMeasurable).symm
  rw [hmap, MeasureTheory.integral_fintype (Integrable.of_finite (μ := μ) (f := Φ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hsing : μ {w} = (Measure.uniformOfFinset (Finset.univ : Finset V)) {w 0} *
      ∏ i : Fin n, G.srwKernel hdeg (w i.castSucc) {w i.succ} := by
    rw [stationaryWalkLaw_def] at *
    exact TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton _ _ n w
  have hunif : ((Measure.uniformOfFinset (Finset.univ : Finset V)) {w 0}).toReal =
      (Fintype.card V : ℝ)⁻¹ := by
    rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), Finset.card_univ,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hreal : μ.real {w} =
      (Fintype.card V : ℝ)⁻¹ * ∏ i : Fin n, G.randomWalkMatrix (w i.castSucc) (w i.succ) := by
    rw [Measure.real, hsing, ENNReal.toReal_mul, hunif, ENNReal.toReal_prod]
    exact congrArg _ (Finset.prod_congr rfl fun i _ ↦
      srwKernel_singleton_toReal_eq_randomWalkMatrix G hdeg _ _)
  rw [smul_eq_mul, hreal, mul_assoc]

/-- Every vertex of a `(d, μ)`-spectral expander with `0 < d` has positive degree. -/
theorem degree_pos_of_isSpectralExpander {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} {μ : ℝ} (hG : G.IsSpectralExpander d μ) (hd : 0 < d) (v : V) :
    0 < G.degree v := by rw [hG.isRegularOfDegree v]; exact hd

/-- On a `d`-regular graph with `0 < d`, `G.randomWalkMatrix` equals `(d : ℝ)⁻¹ • G.adjMatrix ℝ`. -/
theorem randomWalkMatrix_eq_inv_smul_adjMatrix {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    G.randomWalkMatrix = (d : ℝ)⁻¹ • G.adjMatrix ℝ := by
  ext x y
  rw [G.randomWalkMatrix_apply_of_degree_pos (by rw [hreg x]; exact hd) y, hreg x,
    Matrix.smul_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul]
  split_ifs <;> simp

/-- On any `d`-regular graph, `G.randomWalkMatrix` is symmetric. -/
theorem isSymm_randomWalkMatrix_of_isRegularOfDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) : G.randomWalkMatrix.IsSymm := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · ext x y; simp [Matrix.transpose_apply, G.randomWalkMatrix_def, hreg y, hreg x, eq_comm]
  · rw [Matrix.IsSymm, randomWalkMatrix_eq_inv_smul_adjMatrix hreg hd, Matrix.transpose_smul,
      G.isSymm_adjMatrix]

/-- Every row of `G.randomWalkMatrix` sums to `1`. -/
theorem sum_randomWalkMatrix_row {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    ∑ v : V, G.randomWalkMatrix u v = 1 := (G.isStochasticMatrix_randomWalkMatrix).2 u

/-- On any `d`-regular graph, every column of `G.randomWalkMatrix` sums to `1`. -/
theorem sum_randomWalkMatrix_col_of_isRegularOfDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) (v : V) :
    ∑ u : V, G.randomWalkMatrix u v = 1 := by
  have hsymm := isSymm_randomWalkMatrix_of_isRegularOfDegree hreg
  exact (Finset.sum_congr rfl fun u _ ↦ congrFun₂ hsymm v u).trans (sum_randomWalkMatrix_row G v)

private lemma lam_nonneg_of_isSpectralExpander {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} {lam : ℝ} (hG : G.IsSpectralExpander d (d * lam)) (hd : 0 < d) : 0 ≤ lam :=
  nonneg_of_mul_nonneg_right hG.nonneg (Nat.cast_pos.mpr hd)

private lemma randomWalkMatrix_mulVec_real_sq_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} {lam : ℝ} (hG : G.IsSpectralExpander d (d * lam)) (hd : 0 < d)
    {x : V → ℝ} (hx : ∑ v : V, x v = 0) :
    ∑ u : V, (G.randomWalkMatrix *ᵥ x) u ^ 2 ≤ lam ^ 2 * ∑ u : V, x u ^ 2 := by
  classical
  have hD := (Digraph.isSpectralExpander_iff_mulVec.mp hG.toDigraph_isSpectralExpander).2.2 x hx
  rw [show G.toDigraph.adjMatrix ℝ = G.adjMatrix ℝ by ext; simp [SimpleGraph.adjMatrix_apply]] at hD
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hvec : G.randomWalkMatrix *ᵥ x = (d : ℝ)⁻¹ • (G.adjMatrix ℝ *ᵥ x) := by
    rw [randomWalkMatrix_eq_inv_smul_adjMatrix hG.isRegularOfDegree hd, Matrix.smul_mulVec]
  have hdot : ∑ u : V, (G.randomWalkMatrix *ᵥ x) u ^ 2 =
      ((d : ℝ)⁻¹) ^ 2 * ((G.adjMatrix ℝ *ᵥ x) ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)) := by
    rw [hvec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [Pi.smul_apply, smul_eq_mul]; ring
  rw [hdot]
  refine (mul_le_mul_of_nonneg_left hD (sq_nonneg _)).trans_eq ?_
  simp only [dotProduct, ← sq]; field_simp [hd_ne]

/-- Spectral contraction of `G.randomWalkMatrix` on the complex zero-sum subspace `1_V^⊥`:
for a `(d, d * lam)`-spectral expander (`0 < d`), `‖A x‖₂² ≤ lam² ‖x‖₂²` whenever `∑ v, x v = 0`. -/
theorem randomWalkMatrix_mulVec_norm_sq_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} {lam : ℝ} (hG : G.IsSpectralExpander d (d * lam)) (hd : 0 < d)
    {x : V → ℂ} (hx : ∑ v : V, x v = 0) :
    ∑ u : V, ‖((G.randomWalkMatrix.map Complex.ofReal) *ᵥ x) u‖ ^ 2 ≤
      lam ^ 2 * ∑ u : V, ‖x u‖ ^ 2 := by
  let xRe : V → ℝ := fun v ↦ (x v).re
  let xIm : V → ℝ := fun v ↦ (x v).im
  have hxRe : ∑ v : V, xRe v = 0 := by simpa [xRe, ← Complex.re_sum] using congrArg Complex.re hx
  have hxIm : ∑ v : V, xIm v = 0 := by simpa [xIm, ← Complex.im_sum] using congrArg Complex.im hx
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hmul : ∀ u : V, ((G.randomWalkMatrix.map Complex.ofReal) *ᵥ x) u =
      ((G.randomWalkMatrix *ᵥ xRe) u : ℂ) + ((G.randomWalkMatrix *ᵥ xIm) u : ℂ) * Complex.I := by
    intro u
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by
      conv_lhs => rw [← Complex.re_add_im (x v)]
      simp only [xRe, xIm]; ring
  rw [show ∑ u : V, ‖((G.randomWalkMatrix.map Complex.ofReal) *ᵥ x) u‖ ^ 2 =
      (∑ u : V, (G.randomWalkMatrix *ᵥ xRe) u ^ 2) + ∑ u : V, (G.randomWalkMatrix *ᵥ xIm) u ^ 2 by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ ↦ by rw [hmul u, hsq]; simp,
    show ∑ u : V, ‖x u‖ ^ 2 = (∑ u : V, xRe u ^ 2) + ∑ u : V, xIm u ^ 2 by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ ↦ hsq (x u), mul_add]
  exact add_le_add (randomWalkMatrix_mulVec_real_sq_le hG hd hxRe)
    (randomWalkMatrix_mulVec_real_sq_le hG hd hxIm)

end StationaryWalk

/-! ### 2. Kronecker Lift, Parallel/Perpendicular Projections, and Step Norm Bounds -/

section KroneckerAndStepBounds

/-- Matrix index type `(Fin p × Fin m) × (Fin p × Fin m)` of size `(p * m)²` for the Kronecker
product of two `bcirc` matrices. -/
abbrev Idx (m p : ℕ) : Type := (Fin p × Fin m) × (Fin p × Fin m)

private lemma l2_opNorm_le_of_mulVec_norm_sq_le {α β 𝕜 : Type*} [RCLike 𝕜] [Fintype α] [Fintype β]
    [DecidableEq β] (M : Matrix α β 𝕜) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : β → 𝕜, ∑ i : α, ‖(M *ᵥ x) i‖ ^ 2 ≤ C ^ 2 * ∑ j : β, ‖x j‖ ^ 2) : ‖M‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦
    le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg x))
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : α ↦ 𝕜), mul_pow, PiLp.norm_sq_eq_of_L2 (fun _ : β ↦ 𝕜)]
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h x.ofLp

private lemma mulVec_norm_sq_le_l2_opNorm {α β 𝕜 : Type*} [RCLike 𝕜] [Fintype α] [Fintype β]
    [DecidableEq β] (M : Matrix α β 𝕜) (x : β → 𝕜) :
    ∑ i : α, ‖(M *ᵥ x) i‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ j : β, ‖x j‖ ^ 2 := by
  simpa [PiLp.norm_sq_eq_of_L2, mul_pow] using
    pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec (WithLp.toLp 2 x)) 2

private lemma l2_opNorm_kronecker_one_le {α₁ α₂ β : Type*} [Fintype α₁] [Fintype α₂]
    [DecidableEq α₂] [Fintype β] [DecidableEq β] (X : Matrix α₁ α₂ ℂ) :
    ‖X ⊗ₖ (1 : Matrix β β ℂ)‖ ≤ ‖X‖ := by
  refine l2_opNorm_le_of_mulVec_norm_sq_le _ (norm_nonneg X) fun v ↦ ?_
  simp_rw [Fintype.sum_prod_type, Matrix.kronecker_one_mulVec_apply]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine (Finset.sum_le_sum fun b _ ↦ mulVec_norm_sq_le_l2_opNorm X (fun j ↦ v (j, b))).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]

private lemma l2_opNorm_one_kronecker_le {α β₁ β₂ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β₁] [Fintype β₂] [DecidableEq β₂] (Y : Matrix β₁ β₂ ℂ) :
    ‖(1 : Matrix α α ℂ) ⊗ₖ Y‖ ≤ ‖Y‖ := by
  have happ : ∀ (v : α × β₂ → ℂ) (a : α) (i : β₁),
      (((1 : Matrix α α ℂ) ⊗ₖ Y) *ᵥ v) (a, i) = (Y *ᵥ fun j ↦ v (a, j)) i := fun v a i ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single a (fun _ _ ha' ↦ by simp [Ne.symm ha'])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]; simp
  refine l2_opNorm_le_of_mulVec_norm_sq_le _ (norm_nonneg Y) fun v ↦ ?_
  simp_rw [Fintype.sum_prod_type, happ, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ ↦ by
    rw [← Finset.mul_sum]; exact mulVec_norm_sq_le_l2_opNorm Y (fun j ↦ v (a, j))

private lemma l2_opNorm_blockDiagRect_le {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Fintype β] [DecidableEq β] (B : ι → Matrix α β ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ i : ι, ‖B i‖ ≤ C) : ‖Matrix.blockDiagRect B‖ ≤ C := by
  refine l2_opNorm_le_of_mulVec_norm_sq_le _ hC fun v ↦ ?_
  simp_rw [Fintype.sum_prod_type, Matrix.blockDiagRect_mulVec]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ (mulVec_norm_sq_le_l2_opNorm (B i) _).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB i) 2)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma norm_pow_succ_le {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (k : ℕ) : ‖A ^ (k + 1)‖ ≤ ‖A‖ ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ A (k + 1), pow_succ ‖A‖ (k + 1)]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg A))

private lemma l2_opNorm_exp_sub_one_le {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) : ‖NormedSpace.exp A - 1‖ ≤ Real.exp ‖A‖ - 1 := by
  let _ : NormedAlgebra ℝ (Matrix α α ℂ) := Matrix.l2OpNormedAlgebraReal
  have hA : HasSum (fun k : ℕ ↦ (((k + 1).factorial : ℝ)⁻¹) • A ^ (k + 1))
      (NormedSpace.exp A - 1) := by
    simpa [Finset.sum_range_one] using
      (hasSum_nat_add_iff' 1).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)
  have hR : HasSum (fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ * ‖A‖ ^ (k + 1))
      (Real.exp ‖A‖ - 1) := by
    have h0 : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * ‖A‖ ^ n) (Real.exp ‖A‖) := by
      rw [Real.exp_eq_exp_ℝ]
      simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖A‖
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr h0
  have hterm : ∀ k : ℕ, ‖(((k + 1).factorial : ℝ)⁻¹) • A ^ (k + 1)‖ ≤
      ((k + 1).factorial : ℝ)⁻¹ * ‖A‖ ^ (k + 1) := fun k ↦ by
    have hnn : (0 : ℝ) ≤ ((k + 1).factorial : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (norm_pow_succ_le A k) hnn
  rw [← hA.tsum_eq, ← hR.tsum_eq]
  exact (norm_tsum_le_tsum_norm hA.summable.norm).trans
    (hA.summable.norm.tsum_le_tsum hterm hR.summable)

private lemma l2_opNorm_exp_le {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) : ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  have h1 : ‖NormedSpace.exp A‖ ≤ ‖(1 : Matrix α α ℂ)‖ + ‖NormedSpace.exp A - 1‖ := by
    simpa using norm_add_le (1 : Matrix α α ℂ) (NormedSpace.exp A - 1)
  linarith [Matrix.l2_opNorm_one_le (n := α) (𝕜 := ℂ), l2_opNorm_exp_sub_one_le A]

private lemma exp_matrix_ringHom {α γ : Type*} [Fintype α] [DecidableEq α] [Fintype γ]
    [DecidableEq γ] (f : Matrix α α ℂ →+* Matrix γ γ ℂ) (hf : Continuous f)
    (hsmul : ∀ (c : ℝ) (M : Matrix α α ℂ), f (c • M) = c • f M) (A : Matrix α α ℂ) :
    NormedSpace.exp (f A) = f (NormedSpace.exp A) := by
  let _ : NormedAlgebra ℝ (Matrix α α ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix γ γ ℂ) := Matrix.l2OpNormedAlgebraReal
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).map f hf
  rw [show (f ∘ fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • A ^ n) =
      fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (f A) ^ n by
      funext n; rw [Function.comp_apply, hsmul, map_pow]] at hs
  exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (f A)).unique hs

private lemma exp_kronecker_one {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℂ) :
    NormedSpace.exp (A ⊗ₖ (1 : Matrix β β ℂ)) = NormedSpace.exp A ⊗ₖ (1 : Matrix β β ℂ) := by
  refine exp_matrix_ringHom
    { toFun := fun M ↦ M ⊗ₖ (1 : Matrix β β ℂ), map_one' := Matrix.one_kronecker_one
      map_mul' := fun M N ↦ by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      map_zero' := Matrix.zero_kronecker _, map_add' := fun M N ↦ Matrix.add_kronecker M N _ }
    (continuous_matrix fun ij kl ↦ (continuous_apply_apply ij.1 kl.1).mul continuous_const)
    (fun c M ↦ ?_) A
  change (c • M) ⊗ₖ (1 : Matrix β β ℂ) = c • (M ⊗ₖ (1 : Matrix β β ℂ))
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.smul_kronecker,
    ← RCLike.real_smul_eq_coe_smul (K := ℂ)]

private lemma exp_one_kronecker {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (B : Matrix β β ℂ) :
    NormedSpace.exp ((1 : Matrix α α ℂ) ⊗ₖ B) = (1 : Matrix α α ℂ) ⊗ₖ NormedSpace.exp B := by
  refine exp_matrix_ringHom
    { toFun := fun M ↦ (1 : Matrix α α ℂ) ⊗ₖ M, map_one' := Matrix.one_kronecker_one
      map_mul' := fun M N ↦ by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      map_zero' := Matrix.kronecker_zero _, map_add' := fun M N ↦ Matrix.kronecker_add _ M N }
    (continuous_matrix fun ij kl ↦ continuous_const.mul (continuous_apply_apply ij.2 kl.2))
    (fun c M ↦ ?_) B
  change (1 : Matrix α α ℂ) ⊗ₖ (c • M) = c • ((1 : Matrix α α ℂ) ⊗ₖ M)
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.kronecker_smul,
    ← RCLike.real_smul_eq_coe_smul (K := ℂ)]

/-- Kronecker-sum generator `(a + i b)/2 • bcirc(g(v)) ⊗ₖ I + I ⊗ₖ (a - i b)/2 • bcirc(g(v))`. -/
def expanderGen {V : Type*} {m p : ℕ} (g : V → Tensor3 m m p ℝ) (a b : ℝ) (v : V) :
    Matrix (Idx m p) (Idx m p) ℂ :=
  (((a + Complex.I * b) / 2 : ℂ) • bcirc (tToComplex (g v))) ⊗ₖ
      (1 : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) +
    (1 : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) ⊗ₖ
      (((a - Complex.I * b) / 2 : ℂ) • bcirc (tToComplex (g v)))

theorem expanderGen_def {V : Type*} {m p : ℕ} (g : V → Tensor3 m m p ℝ) (a b : ℝ) (v : V) :
    expanderGen g a b v =
      (((a + Complex.I * b) / 2 : ℂ) • bcirc (tToComplex (g v))) ⊗ₖ
          (1 : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) +
        (1 : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) ⊗ₖ
           (((a - Complex.I * b) / 2 : ℂ) • bcirc (tToComplex (g v))) := rfl

/-- Kronecker factorization of `exp(t • expanderGen g a b v)` (Eq. 1464). -/
theorem exp_smul_expanderGen {V : Type*} {m p : ℕ} [NeZero p] (g : V → Tensor3 m m p ℝ)
    (t a b : ℝ) (v : V) :
    NormedSpace.exp ((t : ℂ) • expanderGen g a b v) =
      bcirc (tExp (((t * (a + Complex.I * b) / 2 : ℂ)) • tToComplex (g v))) ⊗ₖ
        bcirc (tExp (((t * (a - Complex.I * b) / 2 : ℂ)) • tToComplex (g v))) := by
  let X := ((t * (a + Complex.I * b) / 2 : ℂ)) • bcirc (tToComplex (g v))
  let Y := ((t * (a - Complex.I * b) / 2 : ℂ)) • bcirc (tToComplex (g v))
  let I₀ : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := 1
  have hsmul : (t : ℂ) • expanderGen g a b v = (X ⊗ₖ I₀) + (I₀ ⊗ₖ Y) := by
    rw [expanderGen_def, smul_add, ← Matrix.smul_kronecker, ← Matrix.kronecker_smul,
      smul_smul, smul_smul]; congr 2 <;> [congr 1; congr 1] <;> ring
  have hcomm : Commute (X ⊗ₖ I₀) (I₀ ⊗ₖ Y) := by
    change (X ⊗ₖ I₀) * (I₀ ⊗ₖ Y) = (I₀ ⊗ₖ Y) * (X ⊗ₖ I₀)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hsmul, Matrix.exp_add_of_commute _ _ hcomm, exp_kronecker_one, exp_one_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, bcirc_tExp, bcirc_tExp,
    bcirc_smul, bcirc_smul]

private lemma norm_half_complex_pair (a b : ℝ) :
    ‖((a + Complex.I * b) / 2 : ℂ)‖ = Real.sqrt (a ^ 2 + b ^ 2) / 2 ∧
      ‖((a - Complex.I * b) / 2 : ℂ)‖ = Real.sqrt (a ^ 2 + b ^ 2) / 2 := by
  have hmod : ∀ s : ℝ, ‖(a : ℂ) + (s : ℂ) * Complex.I‖ = Real.sqrt (a ^ 2 + s ^ 2) := fun s ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  exact ⟨by rw [norm_div, show (a : ℂ) + Complex.I * b = a + b * Complex.I by ring, hmod b,
      Complex.norm_ofNat],
    by rw [norm_div, show (a : ℂ) - Complex.I * b = a + ((-b : ℝ) : ℂ) * Complex.I by
      push_cast; ring, hmod (-b), neg_sq, Complex.norm_ofNat]⟩

/-- Spectral-norm bound `‖expanderGen g a b v‖ ≤ r * √(a² + b²)` when `tOpNorm (g v) ≤ r`. -/
theorem norm_expanderGen_le {V : Type*} {m p : ℕ} {g : V → Tensor3 m m p ℝ} {r : ℝ}
    (hg : ∀ v, tOpNorm (g v) ≤ r) (a b : ℝ) (v : V) :
    ‖expanderGen g a b v‖ ≤ r * Real.sqrt (a ^ 2 + b ^ 2) := by
  obtain ⟨hc1, hc2⟩ := norm_half_complex_pair a b
  have hB : ‖bcirc (tToComplex (g v))‖ ≤ r := by
    change tOpNorm (tToComplex (g v)) ≤ r; simpa using hg v
  rw [expanderGen_def]
  have h1 := (norm_add_le _ _).trans
    (add_le_add (l2_opNorm_kronecker_one_le (((a + Complex.I * b) / 2 : ℂ) •
        bcirc (tToComplex (g v))) (β := Fin p × Fin m))
      (l2_opNorm_one_kronecker_le (((a - Complex.I * b) / 2 : ℂ) •
        bcirc (tToComplex (g v))) (α := Fin p × Fin m)))
  rw [norm_smul, norm_smul, hc1, hc2] at h1
  exact h1.trans (by nlinarith [mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg (a ^ 2 + b ^ 2))])

/-- Exponential spectral-norm bound `‖exp(t • expanderGen g a b v)‖ ≤ exp(t r √(a² + b²))`. -/
theorem norm_exp_smul_expanderGen_le {V : Type*} {m p : ℕ} {g : V → Tensor3 m m p ℝ} {r t : ℝ}
    (ht : 0 ≤ t) (hg : ∀ v, tOpNorm (g v) ≤ r) (a b : ℝ) (v : V) :
    ‖NormedSpace.exp ((t : ℂ) • expanderGen g a b v)‖ ≤
      Real.exp (t * r * Real.sqrt (a ^ 2 + b ^ 2)) := by
  refine (l2_opNorm_exp_le _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_expanderGen_le hg a b v) ht

/-- Shifted bound `‖exp(t • expanderGen g a b v) - 1‖ ≤ exp(t r √(a² + b²)) - 1`. -/
theorem norm_exp_smul_expanderGen_sub_one_le {V : Type*} {m p : ℕ} {g : V → Tensor3 m m p ℝ}
    {r t : ℝ} (ht : 0 ≤ t) (hg : ∀ v, tOpNorm (g v) ≤ r) (a b : ℝ) (v : V) :
    ‖NormedSpace.exp ((t : ℂ) • expanderGen g a b v) - 1‖ ≤
      Real.exp (t * r * Real.sqrt (a ^ 2 + b ^ 2)) - 1 := by
  refine (l2_opNorm_exp_sub_one_le _).trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_expanderGen_le hg a b v) ht

/-- Block-diagonal multiplication operator `F` with blocks `exp(t • expanderGen g a b v)`. -/
def expanderBlockDiag {V : Type*} [DecidableEq V] {m p : ℕ}
    (g : V → Tensor3 m m p ℝ) (a b t : ℝ) : Matrix (V × Idx m p) (V × Idx m p) ℂ :=
  Matrix.blockDiagRect fun v ↦ NormedSpace.exp ((t : ℂ) • expanderGen g a b v)

theorem expanderBlockDiag_def {V : Type*} [DecidableEq V] {m p : ℕ}
    (g : V → Tensor3 m m p ℝ) (a b t : ℝ) :
    expanderBlockDiag g a b t =
      Matrix.blockDiagRect fun v ↦ NormedSpace.exp ((t : ℂ) • expanderGen g a b v) := rfl

@[simp]
theorem expanderBlockDiag_apply {V : Type*} [DecidableEq V] {m p : ℕ}
    (g : V → Tensor3 m m p ℝ) (a b t : ℝ) (u v : V) (idx₁ idx₂ : Idx m p) :
    expanderBlockDiag g a b t (u, idx₁) (v, idx₂) =
      if u = v then NormedSpace.exp ((t : ℂ) • expanderGen g a b u) idx₁ idx₂ else 0 :=
  Matrix.blockDiagRect_apply _ u v idx₁ idx₂

/-- Lifted random-walk operator `Ã = A ⊗ₖ I_{(pm)²}` on `V × Idx m p` (line 1461). -/
def expanderWalkOp {V : Type*} [Fintype V] (G : SimpleGraph V) (m p : ℕ) :
    Matrix (V × Idx m p) (V × Idx m p) ℂ :=
  (G.randomWalkMatrix.map Complex.ofReal) ⊗ₖ (1 : Matrix (Idx m p) (Idx m p) ℂ)

theorem expanderWalkOp_def {V : Type*} [Fintype V] (G : SimpleGraph V) (m p : ℕ) :
    expanderWalkOp G m p =
      (G.randomWalkMatrix.map Complex.ofReal) ⊗ₖ (1 : Matrix (Idx m p) (Idx m p) ℂ) := rfl

/-- Vertex-averaging parallel projection `U^∥` onto `1_V ⊗ ℂ^{Idx m p × Col}` (line 1541). -/
def walkProjPar {V Col : Type*} [Fintype V] {m p : ℕ}
    (U : Matrix (V × Idx m p) Col ℂ) : Matrix (V × Idx m p) Col ℂ :=
  Matrix.of fun p₀ c ↦ (Fintype.card V : ℂ)⁻¹ * ∑ u : V, U (u, p₀.2) c

theorem walkProjPar_def {V Col : Type*} [Fintype V] {m p : ℕ} (U : Matrix (V × Idx m p) Col ℂ) :
    walkProjPar U = Matrix.of fun p₀ c ↦ (Fintype.card V : ℂ)⁻¹ * ∑ u : V, U (u, p₀.2) c := rfl

@[simp]
theorem walkProjPar_apply {V Col : Type*} [Fintype V] {m p : ℕ}
    (U : Matrix (V × Idx m p) Col ℂ) (v : V) (idx : Idx m p) (c : Col) :
    walkProjPar U (v, idx) c = (Fintype.card V : ℂ)⁻¹ * ∑ u : V, U (u, idx) c := rfl

/-- Orthogonal-complement projection `U^⊥ = U - U^∥` onto `1_V^⊥ ⊗ ℂ^{Idx m p × Col}`. -/
def walkProjPerp {V Col : Type*} [Fintype V] {m p : ℕ}
    (U : Matrix (V × Idx m p) Col ℂ) : Matrix (V × Idx m p) Col ℂ := U - walkProjPar U

theorem walkProjPerp_def {V Col : Type*} [Fintype V] {m p : ℕ} (U : Matrix (V × Idx m p) Col ℂ) :
    walkProjPerp U = U - walkProjPar U := rfl

@[simp]
theorem walkProjPerp_apply {V Col : Type*} [Fintype V] {m p : ℕ}
    (U : Matrix (V × Idx m p) Col ℂ) (v : V) (idx : Idx m p) (c : Col) :
    walkProjPerp U (v, idx) c = U (v, idx) c - walkProjPar U (v, idx) c := rfl

theorem walkProjPar_add_walkProjPerp {V Col : Type*} [Fintype V] {m p : ℕ}
    (U : Matrix (V × Idx m p) Col ℂ) : walkProjPar U + walkProjPerp U = U := add_sub_cancel _ _

private def avgMat (V : Type*) [Fintype V] : Matrix V V ℂ :=
  Matrix.of fun _ _ ↦ (Fintype.card V : ℂ)⁻¹

private lemma walkProjPar_eq_kronecker_mul {V Col : Type*} [Fintype V] {m p : ℕ}
    (U : Matrix (V × Idx m p) Col ℂ) :
    walkProjPar U = (avgMat V ⊗ₖ (1 : Matrix (Idx m p) (Idx m p) ℂ)) * U := by
  ext ⟨v, idx⟩ c; rw [Matrix.kronecker_one_mul_apply, walkProjPar_apply, Finset.mul_sum]; rfl

private lemma walkProjPerp_eq_kronecker_mul {V Col : Type*} [Fintype V] [DecidableEq V] {m p : ℕ}
    (U : Matrix (V × Idx m p) Col ℂ) :
    walkProjPerp U = ((1 - avgMat V) ⊗ₖ (1 : Matrix (Idx m p) (Idx m p) ℂ)) * U := by
  have hsub : (1 - avgMat V) ⊗ₖ (1 : Matrix (Idx m p) (Idx m p) ℂ) =
      1 - (avgMat V ⊗ₖ (1 : Matrix (Idx m p) (Idx m p) ℂ)) := by
    ext ⟨u, idx₁⟩ ⟨v, idx₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases huv : u = v <;> by_cases hidx : idx₁ = idx₂ <;> simp [huv, hidx]
  rw [hsub, Matrix.sub_mul, Matrix.one_mul, ← walkProjPar_eq_kronecker_mul, walkProjPerp_def]

private lemma l2_opNorm_le_one_of_isHermitian_idempotent {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℂ} (hH : P.IsHermitian) (hIdem : P * P = P) : ‖P‖ ≤ 1 := by
  have hsq : ‖P‖ ^ 2 = ‖P‖ := by
    rw [sq, ← CStarRing.norm_star_mul_self, Matrix.star_eq_conjTranspose, hH.eq, hIdem]
  nlinarith [norm_nonneg P]

private lemma avgMat_isHermitian (V : Type*) [Fintype V] : (avgMat V).IsHermitian := by
  ext u v; simp [avgMat]

private lemma avgMat_mul_self {V : Type*} [Fintype V] [Nonempty V] :
    avgMat V * avgMat V = avgMat V := by
  have hn : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext u v; simp only [avgMat, Matrix.mul_apply, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]; field_simp [hn]

private lemma one_sub_avgMat_mul_self {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] :
    (1 - avgMat V) * (1 - avgMat V) = 1 - avgMat V := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, avgMat_mul_self, sub_self,
    sub_zero]

private lemma norm_walkProjPar_le {V Col : Type*} [Fintype V] [Nonempty V]
    [Fintype Col] [DecidableEq Col] {m p : ℕ} (U : Matrix (V × Idx m p) Col ℂ) :
    ‖walkProjPar U‖ ≤ ‖U‖ := by
  classical
  have hP : ‖avgMat V ⊗ₖ (1 : Matrix (Idx m p) (Idx m p) ℂ)‖ ≤ 1 :=
    (l2_opNorm_kronecker_one_le _).trans
      (l2_opNorm_le_one_of_isHermitian_idempotent (avgMat_isHermitian V) avgMat_mul_self)
  rw [walkProjPar_eq_kronecker_mul]
  exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul_of_nonneg_right hP (norm_nonneg U)).trans_eq (one_mul _))

private lemma norm_walkProjPerp_le {V Col : Type*} [Fintype V] [Nonempty V]
    [Fintype Col] [DecidableEq Col] {m p : ℕ} (U : Matrix (V × Idx m p) Col ℂ) :
    ‖walkProjPerp U‖ ≤ ‖U‖ := by
  classical
  have hP : ‖(1 - avgMat V) ⊗ₖ (1 : Matrix (Idx m p) (Idx m p) ℂ)‖ ≤ 1 :=
    (l2_opNorm_kronecker_one_le _).trans (l2_opNorm_le_one_of_isHermitian_idempotent
      (Matrix.isHermitian_one.sub (avgMat_isHermitian V)) one_sub_avgMat_mul_self)
  rw [walkProjPerp_eq_kronecker_mul]
  exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul_of_nonneg_right hP (norm_nonneg U)).trans_eq (one_mul _))

private lemma expanderWalkOp_mul_walkProjPar {V Col : Type*} [Fintype V] {G : SimpleGraph V}
    {m p : ℕ} (U : Matrix (V × Idx m p) Col ℂ) :
    expanderWalkOp G m p * walkProjPar U = walkProjPar U := by
  ext ⟨v, idx⟩ c; rw [expanderWalkOp_def, Matrix.kronecker_one_mul_apply]
  simp only [walkProjPar_apply, Matrix.map_apply, ← Finset.sum_mul, ← Complex.ofReal_sum,
    sum_randomWalkMatrix_row G v, Complex.ofReal_one, one_mul]

private lemma walkProjPar_expanderWalkOp_mul_walkProjPerp {V Col : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {d : ℕ} {μ : ℝ} (hG : G.IsSpectralExpander d μ) {m p : ℕ}
    (U : Matrix (V × Idx m p) Col ℂ) :
    walkProjPar (expanderWalkOp G m p * walkProjPerp U) = 0 := by
  classical
  have hcol : ∀ w : V, ∑ v : V, (G.randomWalkMatrix v w : ℂ) = 1 := fun w ↦ by
    rw [← Complex.ofReal_sum, sum_randomWalkMatrix_col_of_isRegularOfDegree hG.isRegularOfDegree w,
      Complex.ofReal_one]
  have hn : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext ⟨u, idx⟩ c; rw [walkProjPar_apply, Matrix.zero_apply]
  rw [show ∑ v : V, (expanderWalkOp G m p * walkProjPerp U) (v, idx) c = 0 by
    simp_rw [expanderWalkOp_def, Matrix.kronecker_one_mul_apply, Matrix.map_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol, one_mul, walkProjPerp_apply, walkProjPar_apply,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hn, one_mul, sub_self], mul_zero]

private lemma walkProjPerp_walkProjPar {V Col : Type*} [Fintype V] [Nonempty V] {m p : ℕ}
    (U : Matrix (V × Idx m p) Col ℂ) : walkProjPerp (walkProjPar U) = 0 := by
  have hn : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext ⟨v, idx⟩ c
  simp only [walkProjPerp_apply, walkProjPar_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, sub_self, Matrix.zero_apply]

private lemma walkProjPerp_walkProjPerp {V Col : Type*} [Fintype V] [Nonempty V] {m p : ℕ}
    (U : Matrix (V × Idx m p) Col ℂ) : walkProjPerp (walkProjPerp U) = walkProjPerp U := by
  have hn : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h0 : walkProjPar (walkProjPerp U) = 0 := by
    ext ⟨v, idx⟩ c
    simp [walkProjPerp_def, walkProjPar_apply, hn]
  rw [walkProjPerp_def, h0, sub_zero]

private lemma norm_expanderWalkOp_mul_walkProjPerp_le {V Col : Type*} [Fintype V]
    [Fintype Col] [DecidableEq Col] {G : SimpleGraph V} {d : ℕ} {lam : ℝ}
    (hG : G.IsSpectralExpander d (d * lam)) (hd : 0 < d) {m p : ℕ}
    (U : Matrix (V × Idx m p) Col ℂ) :
    ‖expanderWalkOp G m p * walkProjPerp U‖ ≤ lam * ‖walkProjPerp U‖ := by
  classical
  have : Nonempty V := hG.nonempty
  have hlam : 0 ≤ lam := lam_nonneg_of_isSpectralExpander hG hd
  let AC : Matrix V V ℂ := G.randomWalkMatrix.map Complex.ofReal
  let B0 : Matrix V V ℂ := AC * (1 - avgMat V)
  have hB0 : ‖B0‖ ≤ lam := by
    have hP : ‖1 - avgMat V‖ ≤ 1 := l2_opNorm_le_one_of_isHermitian_idempotent
      (Matrix.isHermitian_one.sub (avgMat_isHermitian V)) one_sub_avgMat_mul_self
    refine l2_opNorm_le_of_mulVec_norm_sq_le B0 hlam fun x ↦ ?_
    let y : V → ℂ := (1 - avgMat V) *ᵥ x
    have hy_sum : ∑ v : V, y v = 0 := by
      have hn : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [y, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Finset.sum_sub_distrib,
        avgMat, Matrix.mulVec, dotProduct, Matrix.of_apply, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn, sub_self]
    rw [← Matrix.mulVec_mulVec x AC (1 - avgMat V)]
    refine (randomWalkMatrix_mulVec_norm_sq_le hG hd hy_sum).trans ?_
    refine (mul_le_mul_of_nonneg_left (mulVec_norm_sq_le_l2_opNorm (1 - avgMat V) x)
      (sq_nonneg lam)).trans ?_
    have hP2 : ‖1 - avgMat V‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (1 - avgMat V)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
      (Finset.sum_nonneg fun u _ ↦ sq_nonneg ‖x u‖) hP2) (sq_nonneg lam)
  conv_lhs => rw [← walkProjPerp_walkProjPerp U]
  rw [walkProjPerp_eq_kronecker_mul (walkProjPerp U), expanderWalkOp_def, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
    ((l2_opNorm_kronecker_one_le B0).trans hB0) (norm_nonneg _))

private lemma r_nonneg_of_tOpNorm_le {V : Type*} [Nonempty V] {m p : ℕ}
    {g : V → Tensor3 m m p ℝ} {r : ℝ} (hg : ∀ v, tOpNorm (g v) ≤ r) : 0 ≤ r := by
  obtain ⟨v₀⟩ := ‹Nonempty V›; exact (norm_nonneg (bcirc (g v₀))).trans (hg v₀)

private lemma norm_expanderBlockDiag_le {V : Type*} [Fintype V] [DecidableEq V] {m p : ℕ}
    {g : V → Tensor3 m m p ℝ} {r t : ℝ} (ht : 0 ≤ t) (hg : ∀ v, tOpNorm (g v) ≤ r) (a b : ℝ) :
    ‖expanderBlockDiag g a b t‖ ≤ Real.exp (t * r * Real.sqrt (a ^ 2 + b ^ 2)) :=
  l2_opNorm_blockDiagRect_le _ (Real.exp_pos _).le fun v ↦
    norm_exp_smul_expanderGen_le ht hg a b v

private lemma norm_expanderBlockDiag_sub_one_le {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {m p : ℕ} {g : V → Tensor3 m m p ℝ} {r t : ℝ} (ht : 0 ≤ t)
    (hg : ∀ v, tOpNorm (g v) ≤ r) (a b : ℝ) :
    ‖expanderBlockDiag g a b t - 1‖ ≤ Real.exp (t * r * Real.sqrt (a ^ 2 + b ^ 2)) - 1 := by
  have hC_nn : 0 ≤ Real.exp (t * r * Real.sqrt (a ^ 2 + b ^ 2)) - 1 := sub_nonneg.mpr
    (Real.one_le_exp (mul_nonneg (mul_nonneg ht (r_nonneg_of_tOpNorm_le hg)) (Real.sqrt_nonneg _)))
  rw [expanderBlockDiag_def, ← Matrix.blockDiagRect_one, ← Matrix.blockDiagRect_sub]
  exact l2_opNorm_blockDiagRect_le _ hC_nn fun v ↦
    norm_exp_smul_expanderGen_sub_one_le ht hg a b v

/-- Parallel-to-parallel step contraction (`\label{lma:4_4}`, Part 1, Eq. 1550):
`‖((F * Ã) * U^∥)^∥‖ ≤ exp(t r √(a² + b²)) * ‖U^∥‖`. -/
theorem expanderWalk_par_step_par_le {V Col : Type*} [Fintype V] [DecidableEq V] [Fintype Col]
    [DecidableEq Col] {G : SimpleGraph V} {d m p : ℕ} {lam r t : ℝ} (a b : ℝ)
    {g : V → Tensor3 m m p ℝ} (hG : G.IsSpectralExpander d (d * lam))
    (ht : 0 ≤ t) (hg : ∀ v, tOpNorm (g v) ≤ r) (U : Matrix (V × Idx m p) Col ℂ) :
    ‖walkProjPar ((expanderBlockDiag g a b t * expanderWalkOp G m p) * walkProjPar U)‖ ≤
      Real.exp (t * r * Real.sqrt (a ^ 2 + b ^ 2)) * ‖walkProjPar U‖ := by
  have : Nonempty V := hG.nonempty
  rw [Matrix.mul_assoc, expanderWalkOp_mul_walkProjPar]
  exact (norm_walkProjPar_le _).trans ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (norm_expanderBlockDiag_le ht hg a b) (norm_nonneg _)))

/-- Perpendicular-to-parallel step contraction (`\label{lma:4_4}`, Part 2, Eq. 1551):
`‖((F * Ã) * U^⊥)^∥‖ ≤ lam * (exp(t r √(a² + b²)) - 1) * ‖U^⊥‖`. -/
theorem expanderWalk_par_step_perp_le {V Col : Type*} [Fintype V] [DecidableEq V] [Fintype Col]
    [DecidableEq Col] {G : SimpleGraph V} {d m p : ℕ} {lam r t : ℝ} (a b : ℝ)
    {g : V → Tensor3 m m p ℝ} (hG : G.IsSpectralExpander d (d * lam)) (hd : 0 < d)
    (ht : 0 ≤ t) (hg : ∀ v, tOpNorm (g v) ≤ r) (U : Matrix (V × Idx m p) Col ℂ) :
    ‖walkProjPar ((expanderBlockDiag g a b t * expanderWalkOp G m p) * walkProjPerp U)‖ ≤
      lam * (Real.exp (t * r * Real.sqrt (a ^ 2 + b ^ 2)) - 1) * ‖walkProjPerp U‖ := by
  have : Nonempty V := hG.nonempty
  have hγ3_nn : 0 ≤ Real.exp (t * r * Real.sqrt (a ^ 2 + b ^ 2)) - 1 := sub_nonneg.mpr
    (Real.one_le_exp (mul_nonneg (mul_nonneg ht (r_nonneg_of_tOpNorm_le hg)) (Real.sqrt_nonneg _)))
  rw [show walkProjPar ((expanderBlockDiag g a b t * expanderWalkOp G m p) * walkProjPerp U) =
      walkProjPar ((expanderBlockDiag g a b t - 1) * (expanderWalkOp G m p * walkProjPerp U)) by
    rw [Matrix.sub_mul, Matrix.one_mul, walkProjPar_eq_kronecker_mul (_ - _), Matrix.mul_sub,
      ← walkProjPar_eq_kronecker_mul, ← walkProjPar_eq_kronecker_mul,
      walkProjPar_expanderWalkOp_mul_walkProjPerp hG U, sub_zero, Matrix.mul_assoc]]
  exact (norm_walkProjPar_le _).trans ((Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul (norm_expanderBlockDiag_sub_one_le ht hg a b)
      (norm_expanderWalkOp_mul_walkProjPerp_le hG hd U) (norm_nonneg _) hγ3_nn).trans_eq (by ring)))

/-- Parallel-to-perpendicular step contraction (`\label{lma:4_4}`, Part 3, Eq. 1552):
`‖((F * Ã) * U^∥)^⊥‖ ≤ (exp(t r √(a² + b²)) - 1) * ‖U^∥‖`. -/
theorem expanderWalk_perp_step_par_le {V Col : Type*} [Fintype V] [DecidableEq V] [Fintype Col]
    [DecidableEq Col] {G : SimpleGraph V} {d m p : ℕ} {lam r t : ℝ} (a b : ℝ)
    {g : V → Tensor3 m m p ℝ} (hG : G.IsSpectralExpander d (d * lam))
    (ht : 0 ≤ t) (hg : ∀ v, tOpNorm (g v) ≤ r) (U : Matrix (V × Idx m p) Col ℂ) :
    ‖walkProjPerp ((expanderBlockDiag g a b t * expanderWalkOp G m p) * walkProjPar U)‖ ≤
      (Real.exp (t * r * Real.sqrt (a ^ 2 + b ^ 2)) - 1) * ‖walkProjPar U‖ := by
  have : Nonempty V := hG.nonempty
  rw [show walkProjPerp ((expanderBlockDiag g a b t * expanderWalkOp G m p) * walkProjPar U) =
      walkProjPerp ((expanderBlockDiag g a b t - 1) * walkProjPar U) by
    rw [Matrix.mul_assoc, expanderWalkOp_mul_walkProjPar, Matrix.sub_mul, Matrix.one_mul,
      walkProjPerp_eq_kronecker_mul (_ - _), Matrix.mul_sub, ← walkProjPerp_eq_kronecker_mul,
      ← walkProjPerp_eq_kronecker_mul, walkProjPerp_walkProjPar, sub_zero]]
  exact (norm_walkProjPerp_le _).trans ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (norm_expanderBlockDiag_sub_one_le ht hg a b) (norm_nonneg _)))

/-- Perpendicular-to-perpendicular step contraction (`\label{lma:4_4}`, Part 4, Eq. 1553):
`‖((F * Ã) * U^⊥)^⊥‖ ≤ lam * exp(t r √(a² + b²)) * ‖U^⊥‖`. -/
theorem expanderWalk_perp_step_perp_le {V Col : Type*} [Fintype V] [DecidableEq V] [Fintype Col]
    [DecidableEq Col] {G : SimpleGraph V} {d m p : ℕ} {lam r t : ℝ} (a b : ℝ)
    {g : V → Tensor3 m m p ℝ} (hG : G.IsSpectralExpander d (d * lam)) (hd : 0 < d)
    (ht : 0 ≤ t) (hg : ∀ v, tOpNorm (g v) ≤ r) (U : Matrix (V × Idx m p) Col ℂ) :
    ‖walkProjPerp ((expanderBlockDiag g a b t * expanderWalkOp G m p) * walkProjPerp U)‖ ≤
      lam * Real.exp (t * r * Real.sqrt (a ^ 2 + b ^ 2)) * ‖walkProjPerp U‖ := by
  have : Nonempty V := hG.nonempty
  rw [Matrix.mul_assoc]
  exact (norm_walkProjPerp_le _).trans ((Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul (norm_expanderBlockDiag_le ht hg a b)
      (norm_expanderWalkOp_mul_walkProjPerp_le hG hd U) (norm_nonneg _)
      (Real.exp_pos _).le).trans_eq (by ring)))

/-- Combined spectral-norm bounds for one step `F * Ã` on the parallel and perpendicular subspaces
(`\label{lma:4_4}`, Eq. 1550–1553). -/
theorem expanderWalk_step_norm_bounds {V Col : Type*} [Fintype V] [DecidableEq V] [Fintype Col]
    [DecidableEq Col] {G : SimpleGraph V} {d m p : ℕ} {lam r t : ℝ} (a b : ℝ)
    {g : V → Tensor3 m m p ℝ} (hG : G.IsSpectralExpander d (d * lam)) (hd : 0 < d)
    (ht : 0 ≤ t) (hg : ∀ v, tOpNorm (g v) ≤ r) (U : Matrix (V × Idx m p) Col ℂ) :
    ‖walkProjPar ((expanderBlockDiag g a b t * expanderWalkOp G m p) * walkProjPar U)‖ ≤
        Real.exp (t * r * Real.sqrt (a ^ 2 + b ^ 2)) * ‖walkProjPar U‖ ∧
      ‖walkProjPar ((expanderBlockDiag g a b t * expanderWalkOp G m p) * walkProjPerp U)‖ ≤
        lam * (Real.exp (t * r * Real.sqrt (a ^ 2 + b ^ 2)) - 1) * ‖walkProjPerp U‖ ∧
      ‖walkProjPerp ((expanderBlockDiag g a b t * expanderWalkOp G m p) * walkProjPar U)‖ ≤
        (Real.exp (t * r * Real.sqrt (a ^ 2 + b ^ 2)) - 1) * ‖walkProjPar U‖ ∧
      ‖walkProjPerp ((expanderBlockDiag g a b t * expanderWalkOp G m p) * walkProjPerp U)‖ ≤
        lam * Real.exp (t * r * Real.sqrt (a ^ 2 + b ^ 2)) * ‖walkProjPerp U‖ :=
  ⟨expanderWalk_par_step_par_le a b hG ht hg U, expanderWalk_par_step_perp_le a b hG hd ht hg U,
    expanderWalk_perp_step_par_le a b hG ht hg U, expanderWalk_perp_step_perp_le a b hG hd ht hg U⟩

end KroneckerAndStepBounds

/-! ### 3. Vectorization Identity, Parseval Comparison, and Lemma 9 -/

section ProductMomentBounds

/-- Sequential T-product of matrix exponentials along the first `κ` vertices of `ω`:
`∏_{i=0}^{κ-1} exp((t * (a + i b) / 2) • g(ω i))` (Eq. 1535). -/
def walkExpProd {V : Type*} {m p : ℕ} [NeZero p] (g : V → Tensor3 m m p ℝ)
    (t a b : ℝ) (κ : ℕ) (ω : ℕ → V) : Tensor3 m m p ℂ :=
  (List.ofFn fun j : Fin κ ↦
    tExp (((t * (a + Complex.I * b) / 2 : ℂ)) • tToComplex (g (ω j.1)))).foldr tMul
      (tOne m p ℂ)

/-- Reverse sequential T-product of conjugate exponentials along the first `κ` vertices of `ω`:
`∏_{i=κ-1}^{0} exp((t * (a - i b) / 2) • g(ω i))` (Eq. 1535). -/
def walkExpProdRev {V : Type*} {m p : ℕ} [NeZero p] (g : V → Tensor3 m m p ℝ)
    (t a b : ℝ) (κ : ℕ) (ω : ℕ → V) : Tensor3 m m p ℂ :=
  (List.ofFn fun j : Fin κ ↦
    tExp (((t * (a - Complex.I * b) / 2 : ℂ)) • tToComplex (g (ω (κ - 1 - j.1))))).foldr
      tMul (tOne m p ℂ)

private lemma tConjTranspose_tExp_smul_of_isTSymm {m p : ℕ} [NeZero p] {A : Tensor3 m m p ℝ}
    (hA : IsTSymm A) (z : ℂ) :
    tConjTranspose (tExp (z • tToComplex A)) = tExp (star z • tToComplex A) := by
  have hsymm : tConjTranspose (tToComplex A) = tToComplex A := by
    ext k i j
    have h1 : A (-k) j i = A k i j := by
      simpa [tTranspose_def] using congrFun₂ (congrFun hA k) i j
    simp [tConjTranspose_def, Matrix.conjTranspose_apply, h1]
  apply bcirc_injective
  rw [bcirc_tConjTranspose, bcirc_tExp, ← Matrix.exp_conjTranspose, bcirc_tExp]
  congr 1; rw [← bcirc_tConjTranspose]; congr 1; ext k i j
  have h1 := congrFun₂ (congrFun hsymm k) i j
  simp only [tConjTranspose_def, Matrix.conjTranspose_apply, Pi.smul_apply, Matrix.smul_apply,
    smul_eq_mul, star_mul'] at h1 ⊢
  rw [h1, mul_comm]

private lemma foldr_tMul_succ {m p : ℕ} [NeZero p] (f : ℕ → Tensor3 m m p ℂ) (n : ℕ) :
    (List.ofFn fun j : Fin (n + 1) ↦ f j.1).foldr tMul (tOne m p ℂ) =
      f 0 ⋆ₜ (List.ofFn fun j : Fin n ↦ f (j.1 + 1)).foldr tMul (tOne m p ℂ) := by
  rw [List.ofFn_succ, List.foldr_cons]; rfl

private lemma foldr_tMul_ofFn_congr {m p : ℕ} [NeZero p] {n : ℕ}
    {f₁ f₂ : Fin n → Tensor3 m m p ℂ} (h : ∀ j : Fin n, f₁ j = f₂ j) :
    (List.ofFn f₁).foldr tMul (tOne m p ℂ) = (List.ofFn f₂).foldr tMul (tOne m p ℂ) := by
  rw [show List.ofFn f₁ = List.ofFn f₂ from
    List.ext_getElem (by simp) fun i hi _ ↦ by simp [h ⟨i, by simpa using hi⟩]]

private lemma foldr_tMul_reverse {m p : ℕ} [NeZero p] (f : ℕ → Tensor3 m m p ℂ) (n : ℕ) :
    tConjTranspose ((List.ofFn fun j : Fin n ↦ f j.1).foldr tMul (tOne m p ℂ)) =
      (List.ofFn fun j : Fin n ↦ tConjTranspose (f (n - 1 - j.1))).foldr tMul (tOne m p ℂ) := by
  induction n generalizing f with
  | zero => apply bcirc_injective; simp [bcirc_tConjTranspose, bcirc_tOne]
  | succ n ih =>
    have hfold : ∀ (l : List (Tensor3 m m p ℂ)) (x : Tensor3 m m p ℂ),
        (l ++ [x]).foldr tMul (tOne m p ℂ) = l.foldr tMul (tOne m p ℂ) ⋆ₜ x := fun l x ↦ by
      induction l with
      | nil => simp
      | cons a l' ihl => rw [List.cons_append, List.foldr_cons, List.foldr_cons, ihl, tMul_assoc]
    rw [foldr_tMul_succ, tConjTranspose_tMul, ih (fun k ↦ f (k + 1))]
    simp only [Nat.add_one_sub_one]
    rw [show (List.ofFn fun j : Fin (n + 1) ↦ tConjTranspose (f (n - j.1))) =
        (List.ofFn fun j : Fin n ↦ tConjTranspose (f (n - j.1))) ++ [tConjTranspose (f 0)] by
        rw [List.ofFn_succ']; simp, hfold]
    exact congrArg (· ⋆ₜ tConjTranspose (f 0)) (foldr_tMul_ofFn_congr fun j ↦ by congr 2; omega)

/-- When each `g v` is T-symmetric, `walkExpProdRev g t a b κ ω` equals
`tConjTranspose (walkExpProd g t a b κ ω)`. -/
theorem walkExpProdRev_eq_tConjTranspose {V : Type*} {m p : ℕ} [NeZero p]
    {g : V → Tensor3 m m p ℝ} (hg : ∀ v, IsTSymm (g v)) (t a b : ℝ) (κ : ℕ) (ω : ℕ → V) :
    walkExpProdRev g t a b κ ω = tConjTranspose (walkExpProd g t a b κ ω) := by
  rw [walkExpProdRev, walkExpProd,
    foldr_tMul_reverse (fun k ↦ tExp (((t * (a + Complex.I * b) / 2 : ℂ)) •
      tToComplex (g (ω k)))) κ]
  refine foldr_tMul_ofFn_congr fun j ↦ ?_
  rw [tConjTranspose_tExp_smul_of_isTSymm (hg _)]; congr 2
  simp only [RCLike.star_def, map_div₀, map_mul, Complex.conj_ofReal, map_add, Complex.conj_I,
    map_ofNat]; ring

private lemma walkExpProd_congr {V : Type*} {m p : ℕ} [NeZero p] (g : V → Tensor3 m m p ℝ)
    (t a b : ℝ) (κ : ℕ) {ω₁ ω₂ : ℕ → V} (h : ∀ j < κ, ω₁ j = ω₂ j) :
    walkExpProd g t a b κ ω₁ = walkExpProd g t a b κ ω₂ :=
  foldr_tMul_ofFn_congr fun j ↦ by rw [h j.1 j.isLt]

private lemma walkExpProdRev_congr {V : Type*} {m p : ℕ} [NeZero p] (g : V → Tensor3 m m p ℝ)
    (t a b : ℝ) (κ : ℕ) {ω₁ ω₂ : ℕ → V} (h : ∀ j < κ, ω₁ j = ω₂ j) :
    walkExpProdRev g t a b κ ω₁ = walkExpProdRev g t a b κ ω₂ :=
  foldr_tMul_ofFn_congr fun j ↦ by rw [h (κ - 1 - j.1) (by omega)]

/-- Initial diagonal indicator vector `u₀ ∈ ℂ^{(V × Idx m p) × Unit}`, supported on
`(v, (ij, ij))` with value `(card V : ℝ).sqrt⁻¹` (Eq. 1532). -/
def walkInitVec (V : Type*) [Fintype V] (m p : ℕ) : Matrix (V × Idx m p) Unit ℂ :=
  Matrix.of fun (_, (ij₁, ij₂)) _ ↦
    if ij₁ = ij₂ then ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ else 0

theorem walkInitVec_def (V : Type*) [Fintype V] (m p : ℕ) :
    walkInitVec V m p = Matrix.of fun (_, (ij₁, ij₂)) _ ↦
      if ij₁ = ij₂ then ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ else 0 := rfl

private lemma walkProjPar_walkInitVec {V : Type*} [Fintype V] [Nonempty V] (m p : ℕ) :
    walkProjPar (walkInitVec V m p) = walkInitVec V m p := by
  have hn : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext ⟨v, ⟨ij₁, ij₂⟩⟩ c; simp only [walkProjPar_apply, walkInitVec, Matrix.of_apply]
  split_ifs
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  · simp

private lemma walkProjPerp_walkInitVec {V : Type*} [Fintype V] [Nonempty V] (m p : ℕ) :
    walkProjPerp (walkInitVec V m p) = 0 := by
  rw [walkProjPerp_def, walkProjPar_walkInitVec, sub_self]

private lemma norm_walkInitVec_le {V : Type*} [Fintype V] [Nonempty V] (m p : ℕ) :
    ‖walkInitVec V m p‖ ≤ Real.sqrt (m * p : ℕ) := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hinv : ‖((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹‖ ^ 2 = (Fintype.card V : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hn_pos.le]
  have hsq : ∑ x : V × Idx m p, ‖walkInitVec V m p x ()‖ ^ 2 = (m * p : ℕ) := by
    rw [Fintype.sum_prod_type]
    have hidx : ∀ v : V, ∑ idx : Idx m p, ‖walkInitVec V m p (v, idx) ()‖ ^ 2 =
        (p * m : ℕ) * (Fintype.card V : ℝ)⁻¹ := fun v ↦ by
      rw [Fintype.sum_prod_type]
      have h1 : ∀ ij₁ : Fin p × Fin m, ∑ ij₂ : Fin p × Fin m,
          ‖walkInitVec V m p (v, (ij₁, ij₂)) ()‖ ^ 2 = (Fintype.card V : ℝ)⁻¹ := fun ij₁ ↦ by
        rw [Finset.sum_eq_single ij₁ (fun _ _ hne ↦ by simp [walkInitVec, Ne.symm hne])
          (fun h ↦ absurd (Finset.mem_univ ij₁) h)]
        simp only [walkInitVec, Matrix.of_apply, ↓reduceIte, hinv]
      simp [h1, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hidx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_left_comm, mul_inv_cancel₀ hn_pos.ne', mul_one, Nat.mul_comm p m]
  refine l2_opNorm_le_of_mulVec_norm_sq_le _ (Real.sqrt_nonneg _) fun x ↦ ?_
  simp_rw [show ∀ i : V × Idx m p, ‖(walkInitVec V m p *ᵥ x) i‖ ^ 2 =
      ‖walkInitVec V m p i ()‖ ^ 2 * ‖x ()‖ ^ 2 from fun _ ↦ by
    simp [Matrix.mulVec, dotProduct, mul_pow], ← Finset.sum_mul, hsq,
    Real.sq_sqrt (Nat.cast_nonneg _), Fintype.sum_unique]; rfl

private lemma expanderWalkOp_mul_walkInitVec {V : Type*} [Fintype V] (G : SimpleGraph V)
    (m p : ℕ) : expanderWalkOp G m p * walkInitVec V m p = walkInitVec V m p := by
  ext ⟨v, ij⟩ c; rw [expanderWalkOp_def, Matrix.kronecker_one_mul_apply]
  simp_rw [show ∀ j : V, walkInitVec V m p (j, ij) c = walkInitVec V m p (v, ij) c from fun _ ↦ rfl,
    ← Finset.sum_mul, Matrix.map_apply, ← Complex.ofReal_sum, sum_randomWalkMatrix_row G v,
    Complex.ofReal_one, one_mul]

private lemma bcirc_walkExpProd_succ {V : Type*} {m p : ℕ} [NeZero p] (g : V → Tensor3 m m p ℝ)
    (t a b : ℝ) (n : ℕ) (ω : ℕ → V) :
    bcirc (walkExpProd g t a b (n + 1) ω) =
      bcirc (tExp (((t * (a + Complex.I * b) / 2 : ℂ)) • tToComplex (g (ω 0)))) *
        bcirc (walkExpProd g t a b n (fun k ↦ ω (k + 1))) := by
  rw [walkExpProd, foldr_tMul_succ (fun k ↦
    tExp (((t * (a + Complex.I * b) / 2 : ℂ)) • tToComplex (g (ω k)))) n, bcirc_tMul]; rfl

private lemma tExp_smul_isSymm_of_isTSymm {m p : ℕ} [NeZero p] {A : Tensor3 m m p ℝ}
    (hA : IsTSymm A) (z : ℂ) : (bcirc (tExp (z • tToComplex A))).IsSymm := by
  rw [bcirc_tExp, bcirc_smul]; refine Matrix.IsSymm.exp ?_
  rw [Matrix.IsSymm, Matrix.transpose_smul]; congr 1; ext ⟨k, i⟩ ⟨l, j⟩
  have h1 : A (l - k) j i = A (k - l) i j := by
    simpa [tTranspose_def, neg_sub] using congrFun₂ (congrFun hA (k - l)) i j
  simp [Matrix.transpose_apply, bcirc_apply, h1]

private lemma bcirc_walkExpProdRev_transpose_succ {V : Type*} {m p : ℕ} [NeZero p]
    {g : V → Tensor3 m m p ℝ} (hg : ∀ v, IsTSymm (g v)) (t a b : ℝ) (n : ℕ) (ω : ℕ → V) :
    (bcirc (walkExpProdRev g t a b (n + 1) ω))ᵀ =
      bcirc (tExp (((t * (a - Complex.I * b) / 2 : ℂ)) • tToComplex (g (ω 0)))) *
        (bcirc (walkExpProdRev g t a b n (fun k ↦ ω (k + 1))))ᵀ := by
  rw [walkExpProdRev_eq_tConjTranspose hg, bcirc_tConjTranspose, bcirc_walkExpProd_succ,
    Matrix.conjTranspose_mul, Matrix.transpose_mul, ← bcirc_tConjTranspose, ← bcirc_tConjTranspose,
    ← walkExpProdRev_eq_tConjTranspose hg t a b n (fun k ↦ ω (k + 1)),
    tConjTranspose_tExp_smul_of_isTSymm (hg (ω 0)),
    show star ((t * (a + Complex.I * b) / 2 : ℂ)) = (t * (a - Complex.I * b) / 2 : ℂ) by
      simp only [RCLike.star_def, map_div₀, map_mul, Complex.conj_ofReal, map_add, Complex.conj_I,
        map_ofNat]; ring, (tExp_smul_isSymm_of_isTSymm (hg (ω 0)) _).eq]

private lemma unitDiag_conj_kronecker_eq_trace_mul_transpose {α : Type*} [Fintype α]
    [DecidableEq α] (B C : Matrix α α ℂ) :
    ((Matrix.of fun (ij : α × α) (_ : Unit) ↦ if ij.1 = ij.2 then (1 : ℂ) else 0)ᴴ * (B ⊗ₖ C) *
        (Matrix.of fun (ij : α × α) (_ : Unit) ↦ if ij.1 = ij.2 then (1 : ℂ) else 0)) () () =
      (B * Cᵀ).trace := by
  let u₀ : Matrix (α × α) Unit ℂ := Matrix.of fun ij _ ↦ if ij.1 = ij.2 then 1 else 0
  change (u₀ᴴ * (B ⊗ₖ C) * u₀) () () = (B * Cᵀ).trace
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [show ∀ x₁ : α, ∑ x₂ : α, (u₀ᴴ * (B ⊗ₖ C)) () (x₁, x₂) * u₀ (x₁, x₂) () =
      ∑ y₁ : α, B y₁ x₁ * C y₁ x₁ from fun x₁ ↦ by
    rw [Finset.sum_eq_single x₁ (fun _ _ hne ↦ by simp [u₀, Ne.symm hne])
      (fun h ↦ absurd (Finset.mem_univ x₁) h)]
    simp only [u₀, Matrix.of_apply, ↓reduceIte, mul_one, Matrix.mul_apply,
      Matrix.conjTranspose_apply]; rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun y₁ _ ↦ by
      rw [Finset.sum_eq_single y₁ (fun _ _ hne ↦ by simp [Ne.symm hne])
        (fun h ↦ absurd (Finset.mem_univ y₁) h)]; simp [Matrix.kroneckerMap_apply]]
  rw [Finset.sum_comm, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

private def extendFin {V : Type*} {n : ℕ} (w : Fin (n + 1) → V) : ℕ → V :=
  fun k ↦ if hk : k < n + 1 then w ⟨k, hk⟩ else w 0

private lemma extendFin_zero {V : Type*} {n : ℕ} (w : Fin (n + 1) → V) :
    extendFin w 0 = w 0 := by simp [extendFin]

private lemma extendFin_cons_succ {V : Type*} {n : ℕ} (u : V) (w : Fin (n + 1) → V)
    {j : ℕ} (hj : j < n + 1) :
    extendFin (Fin.cons u w : Fin (n + 2) → V) (j + 1) = extendFin w j := by
  have hj1 : j + 1 < n + 2 := Nat.succ_lt_succ hj
  have hval : (⟨j + 1, hj1⟩ : Fin (n + 2)) = Fin.succ ⟨j, hj⟩ := rfl
  simp only [extendFin, hj, hj1, ↓reduceDIte, hval, Fin.cons_succ]

private lemma expanderBlockDiag_mul_walkOp_pow_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {m p : ℕ} [NeZero p] {g : V → Tensor3 m m p ℝ}
    (hg : ∀ v, IsTSymm (g v)) (a b t : ℝ) (k : ℕ) (u v : V) (idx₁ idx₂ : Idx m p) :
    (expanderBlockDiag g a b t * (expanderWalkOp G m p * expanderBlockDiag g a b t) ^ k)
        (u, idx₁) (v, idx₂) =
      ∑ w : Fin (k + 1) → V, if w 0 = u ∧ w (Fin.last k) = v then
        (∏ i : Fin k, (G.randomWalkMatrix (w i.castSucc) (w i.succ) : ℂ)) *
          (bcirc (walkExpProd g t a b (k + 1) (extendFin w)) ⊗ₖ
            (bcirc (walkExpProdRev g t a b (k + 1) (extendFin w)))ᵀ) idx₁ idx₂ else 0 := by
  induction k generalizing u idx₁ with
  | zero =>
    simp only [pow_zero, Matrix.mul_one, expanderBlockDiag_apply, exp_smul_expanderGen]
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) V) _
      (fun u' ↦ if u' = u ∧ u' = v then
        (bcirc (walkExpProd g t a b 1 (fun _ ↦ u')) ⊗ₖ
          (bcirc (walkExpProdRev g t a b 1 (fun _ ↦ u')))ᵀ) idx₁ idx₂ else 0)
      (fun w ↦ by
        have hw0 : w 0 = w default := rfl
        have hex : extendFin w = fun _ ↦ w default := by ext _; simp [extendFin, Fin.eq_zero]
        simp [Finset.prod_empty, hw0, hex]),
      Finset.sum_eq_single u (fun w _ hne ↦ by simp [hne])
        (fun hm ↦ absurd (Finset.mem_univ u) hm)]
    by_cases huv : u = v
    · subst huv
      rw [show walkExpProd g t a b 1 (fun _ ↦ u) =
          tExp (((t * (a + Complex.I * b) / 2 : ℂ)) • tToComplex (g u)) by simp [walkExpProd],
        show (bcirc (walkExpProdRev g t a b 1 (fun _ ↦ u)))ᵀ =
          bcirc (tExp (((t * (a - Complex.I * b) / 2 : ℂ)) • tToComplex (g u))) by
          simp only [walkExpProdRev, List.ofFn_succ, List.ofFn_zero, List.foldr_cons,
            List.foldr_nil, tMul_tOne]
          exact (tExp_smul_isSymm_of_isTSymm (hg u) _).eq]
      simp
    · simp [huv]
  | succ k ih =>
    rw [show expanderBlockDiag g a b t *
        (expanderWalkOp G m p * expanderBlockDiag g a b t) ^ (k + 1) =
        (expanderBlockDiag g a b t * expanderWalkOp G m p) *
          (expanderBlockDiag g a b t * (expanderWalkOp G m p * expanderBlockDiag g a b t) ^ k) by
        rw [pow_succ']; simp only [Matrix.mul_assoc], Matrix.mul_apply, Fintype.sum_prod_type]
    have hfirst : ∀ (z : V) (j₁ j₂ : Idx m p),
        (expanderBlockDiag g a b t * expanderWalkOp G m p) (u, j₁) (z, j₂) =
          (G.randomWalkMatrix u z : ℂ) *
            NormedSpace.exp ((t : ℂ) • expanderGen g a b u) j₁ j₂ := fun z j₁ j₂ ↦ by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single u
        (fun x _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hne])
        (fun h ↦ absurd (Finset.mem_univ u) h), Finset.sum_eq_single j₂
        (fun j _ hj ↦ by simp [expanderWalkOp_def, Matrix.kroneckerMap_apply, hj])
        (fun h ↦ absurd (Finset.mem_univ j₂) h)]
      simp [expanderWalkOp_def, Matrix.kroneckerMap_apply]; ring
    let fz : V → (Fin (k + 1) → V) → ℂ := fun z w ↦
      if w 0 = z ∧ w (Fin.last k) = v then
        (G.randomWalkMatrix u z : ℂ) *
          (∏ i : Fin k, (G.randomWalkMatrix (w i.castSucc) (w i.succ) : ℂ)) *
          (bcirc (walkExpProd g t a b (k + 2) (extendFin (Fin.cons u w))) ⊗ₖ
            (bcirc (walkExpProdRev g t a b (k + 2) (extendFin (Fin.cons u w))))ᵀ) idx₁ idx₂
      else 0
    have hsplit : ∀ z : V, (∑ j₂ : Idx m p,
        (expanderBlockDiag g a b t * expanderWalkOp G m p) (u, idx₁) (z, j₂) *
          (expanderBlockDiag g a b t * (expanderWalkOp G m p * expanderBlockDiag g a b t) ^ k)
            (z, j₂) (v, idx₂)) = ∑ w : Fin (k + 1) → V, fz z w := fun z ↦ by
      simp_rw [show ∀ j₂ : Idx m p,
          (expanderBlockDiag g a b t * expanderWalkOp G m p) (u, idx₁) (z, j₂) *
            (expanderBlockDiag g a b t * (expanderWalkOp G m p * expanderBlockDiag g a b t) ^ k)
              (z, j₂) (v, idx₂) =
          ∑ w : Fin (k + 1) → V, if w 0 = z ∧ w (Fin.last k) = v then
            (G.randomWalkMatrix u z : ℂ) *
              (∏ i : Fin k, (G.randomWalkMatrix (w i.castSucc) (w i.succ) : ℂ)) *
              (NormedSpace.exp ((t : ℂ) • expanderGen g a b u) idx₁ j₂ *
                (bcirc (walkExpProd g t a b (k + 1) (extendFin w)) ⊗ₖ
                  (bcirc (walkExpProdRev g t a b (k + 1) (extendFin w)))ᵀ) j₂ idx₂) else 0 from
        fun j₂ ↦ by
          rw [hfirst z idx₁ j₂, ih z j₂, Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      dsimp only [fz]; split_ifs with hw
      · rw [← Finset.mul_sum, exp_smul_expanderGen]; congr 1
        rw [← Matrix.mul_apply, ← Matrix.mul_kronecker_mul]
        have h0 : extendFin (Fin.cons u w : Fin (k + 2) → V) 0 = u := by
          rw [extendFin_zero, Fin.cons_zero]
        rw [show bcirc (walkExpProd g t a b (k + 2) (extendFin (Fin.cons u w))) =
            bcirc (tExp (((t * (a + Complex.I * b) / 2 : ℂ)) • tToComplex (g u))) *
              bcirc (walkExpProd g t a b (k + 1) (extendFin w)) by
            rw [bcirc_walkExpProd_succ, h0,
              walkExpProd_congr _ _ _ _ _ fun j hj ↦ extendFin_cons_succ u w hj],
          show (bcirc (walkExpProdRev g t a b (k + 2) (extendFin (Fin.cons u w))))ᵀ =
            bcirc (tExp (((t * (a - Complex.I * b) / 2 : ℂ)) • tToComplex (g u))) *
              (bcirc (walkExpProdRev g t a b (k + 1) (extendFin w)))ᵀ by
            rw [bcirc_walkExpProdRev_transpose_succ hg, h0,
              walkExpProdRev_congr _ _ _ _ _ fun j hj ↦ extendFin_cons_succ u w hj]]
      · simp
    simp_rw [hsplit]
    rw [Finset.sum_comm, show (∑ w : Fin (k + 1) → V, ∑ z : V, fz z w) =
        ∑ w : Fin (k + 1) → V, fz (w 0) w from Finset.sum_congr rfl fun w _ ↦
        Finset.sum_eq_single (w 0) (fun z _ hne ↦ by simp [fz, Ne.symm hne])
          (fun hm ↦ absurd (Finset.mem_univ (w 0)) hm)]
    let econs : V × (Fin (k + 1) → V) ≃ (Fin (k + 2) → V) :=
      { toFun := fun p₀ ↦ Fin.cons p₀.1 p₀.2, invFun := fun w' ↦ (w' 0, Fin.tail w')
        left_inv := fun ⟨x, w⟩ ↦ by ext <;> simp [Fin.tail]
        right_inv := fun w' ↦ Fin.cons_self_tail w' }
    rw [← Fintype.sum_equiv econs _ _ (fun _ ↦ rfl), Fintype.sum_prod_type,
      Finset.sum_eq_single u (fun x _ hne ↦ Finset.sum_eq_zero fun w _ ↦ by
        simp [econs, Fin.cons_zero, hne]) (fun hm ↦ absurd (Finset.mem_univ u) hm)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hlast : w (Fin.last k) = (Fin.cons u w : Fin (k + 2) → V) (Fin.last (k + 1)) := by
      rw [← Fin.succ_last k, Fin.cons_succ]
    simp only [fz, econs, Equiv.coe_fn_mk, Fin.cons_zero, true_and, hlast]
    split_ifs
    · rw [Fin.prod_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ]
    · rfl

private lemma walkInitVec_conj_pow_eq_sum {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} {m p : ℕ} [NeZero p]
    {g : V → Tensor3 m m p ℝ} (hg : ∀ v, IsTSymm (g v)) (t a b : ℝ) (κ : ℕ) :
    ((walkInitVec V m p)ᴴ * (expanderBlockDiag g a b t * expanderWalkOp G m p) ^ κ *
        walkInitVec V m p) () () =
      match κ with
      | 0 => ((m * p : ℕ) : ℂ)
      | k + 1 => ((Fintype.card V : ℝ) : ℂ)⁻¹ * ∑ w : Fin (k + 1) → V,
          (∏ i : Fin k, (G.randomWalkMatrix (w i.castSucc) (w i.succ) : ℂ)) *
            bcircTrace (walkExpProd g t a b (k + 1) (extendFin w) ⋆ₜ
              walkExpProdRev g t a b (k + 1) (extendFin w)) := by
  let u₁ : Matrix (Idx m p) Unit ℂ := Matrix.of fun ij _ ↦ if ij.1 = ij.2 then 1 else 0
  have hu₀_eq : ∀ (u : V) (idx : Idx m p), walkInitVec V m p (u, idx) () =
      ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ * u₁ idx () := fun _ ⟨_, _⟩ ↦ by
    simp [walkInitVec, u₁]
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hinv2 : star (((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹) *
      ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ = (Fintype.card V : ℂ)⁻¹ := by
    simp only [RCLike.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hcard_pos.le, Complex.ofReal_natCast]
  cases κ with
  | zero =>
    rw [pow_zero, Matrix.mul_one, Matrix.mul_apply, Fintype.sum_prod_type]
    have hn : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hu1 : ∑ idx : Idx m p, star (u₁ idx ()) * u₁ idx () = ((m * p : ℕ) : ℂ) := by
      rw [Fintype.sum_prod_type]
      simp_rw [show ∀ ij₁ : Fin p × Fin m,
          ∑ ij₂ : Fin p × Fin m, star (u₁ (ij₁, ij₂) ()) * u₁ (ij₁, ij₂) () = 1 from fun ij₁ ↦ by
        rw [Finset.sum_eq_single ij₁ (fun _ _ hne ↦ by simp [u₁, Ne.symm hne])
          (fun hm ↦ absurd (Finset.mem_univ ij₁) hm)]; simp [u₁],
        Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
        mul_one, Nat.mul_comm p m]
    simp_rw [show ∀ u : V, ∑ idx : Idx m p,
        (walkInitVec V m p)ᴴ () (u, idx) * walkInitVec V m p (u, idx) () =
        (Fintype.card V : ℂ)⁻¹ * ((m * p : ℕ) : ℂ) from fun u ↦ by
      rw [← hu1, Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
      change star (walkInitVec V m p (u, idx) ()) * walkInitVec V m p (u, idx) () = _
      rw [hu₀_eq u idx, star_mul', ← hinv2]; ring,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel_left₀ hn _
  | succ k =>
    rw [Matrix.mul_assoc, show (expanderBlockDiag g a b t * expanderWalkOp G m p) ^ (k + 1) =
        (expanderBlockDiag g a b t * (expanderWalkOp G m p * expanderBlockDiag g a b t) ^ k) *
          expanderWalkOp G m p by
      induction k with
      | zero => simp
      | succ k ihk => rw [pow_succ _ (k + 1), ihk, pow_succ _ k]; simp only [Matrix.mul_assoc],
      Matrix.mul_assoc, expanderWalkOp_mul_walkInitVec, ← Matrix.mul_assoc]
    let M := expanderBlockDiag g a b t * (expanderWalkOp G m p * expanderBlockDiag g a b t) ^ k
    rw [show ((walkInitVec V m p)ᴴ * M * walkInitVec V m p) () () =
        (Fintype.card V : ℂ)⁻¹ * ∑ u : V, ∑ v : V,
          (u₁ᴴ * (Matrix.of fun idx₁ idx₂ ↦ M (u, idx₁) (v, idx₂)) * u₁) () () by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [show ∀ v : V, ∑ idx₂ : Idx m p,
          ((walkInitVec V m p)ᴴ * M) () (v, idx₂) * walkInitVec V m p (v, idx₂) () =
          (Fintype.card V : ℂ)⁻¹ * ∑ u : V,
            (u₁ᴴ * (Matrix.of fun idx₁ idx₂ ↦ M (u, idx₁) (v, idx₂)) * u₁) () () from fun v ↦ by
        simp_rw [show ∀ idx₂ : Idx m p,
            ((walkInitVec V m p)ᴴ * M) () (v, idx₂) * walkInitVec V m p (v, idx₂) () =
            (Fintype.card V : ℂ)⁻¹ * ∑ u : V,
              (∑ idx₁ : Idx m p, star (u₁ idx₁ ()) * M (u, idx₁) (v, idx₂)) * u₁ idx₂ () from
          fun idx₂ ↦ by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun idx₁ _ ↦ ?_
            change star (walkInitVec V m p (u, idx₁) ()) * M (u, idx₁) (v, idx₂) *
              walkInitVec V m p (v, idx₂) () = _
            rw [hu₀_eq u idx₁, hu₀_eq v idx₂, star_mul', ← hinv2]; ring, ← Finset.mul_sum]
        rw [Finset.sum_comm]; congr 1, ← Finset.mul_sum]
      rw [Finset.sum_comm], Complex.ofReal_natCast]; congr 1
    let fw : V → V → (Fin (k + 1) → V) → ℂ := fun u v w ↦
      if w 0 = u ∧ w (Fin.last k) = v then
        (∏ i : Fin k, (G.randomWalkMatrix (w i.castSucc) (w i.succ) : ℂ)) *
          bcircTrace (walkExpProd g t a b (k + 1) (extendFin w) ⋆ₜ
            walkExpProdRev g t a b (k + 1) (extendFin w)) else 0
    simp_rw [show ∀ u v : V,
        (u₁ᴴ * (Matrix.of fun idx₁ idx₂ ↦ M (u, idx₁) (v, idx₂)) * u₁) () () =
          ∑ w : Fin (k + 1) → V, fw u v w from fun u v ↦ by
      rw [show (Matrix.of fun idx₁ idx₂ ↦ M (u, idx₁) (v, idx₂)) = ∑ w : Fin (k + 1) → V,
          if w 0 = u ∧ w (Fin.last k) = v then
            (∏ i : Fin k, (G.randomWalkMatrix (w i.castSucc) (w i.succ) : ℂ)) •
              (bcirc (walkExpProd g t a b (k + 1) (extendFin w)) ⊗ₖ
                (bcirc (walkExpProdRev g t a b (k + 1) (extendFin w)))ᵀ) else 0 by
          ext idx₁ idx₂; rw [Matrix.of_apply]; dsimp only [M]
          rw [expanderBlockDiag_mul_walkOp_pow_apply hg a b t k u v idx₁ idx₂, Matrix.sum_apply]
          exact Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp,
        Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      dsimp only [fw]; split_ifs with hw
      · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
          unitDiag_conj_kronecker_eq_trace_mul_transpose, Matrix.transpose_transpose, ← bcirc_tMul]
        rfl
      · simp]
    rw [show (∑ u : V, ∑ v : V, ∑ w : Fin (k + 1) → V, fw u v w) =
        ∑ w : Fin (k + 1) → V, ∑ u : V, ∑ v : V, fw u v w from
      (Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm).trans Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_eq_single (w 0)
      (fun u _ hne ↦ Finset.sum_eq_zero fun v _ ↦ by simp [fw, Ne.symm hne])
      (fun hm ↦ absurd (Finset.mem_univ _) hm),
      Finset.sum_eq_single (w (Fin.last k)) (fun v _ hne ↦ by simp [fw, Ne.symm hne])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [fw]

/-- Exact vectorization identity (Eq. 1535–1536): for `∀ v, IsTSymm (g v)`, the stationary walk
expectation of `RCLike.re (bcircTrace (walkExpProd g t a b κ ω ⋆ₜ walkExpProdRev g t a b κ ω))`
equals `RCLike.re (((walkInitVec V m p)ᴴ * (expanderBlockDiag g a b t * expanderWalkOp G m p) ^ κ *
walkInitVec V m p) () ())`. -/
theorem expanderWalk_expectation_bcircTrace_eq {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) [Nonempty V] {m p : ℕ} [NeZero p]
    {g : V → Tensor3 m m p ℝ} (hg : ∀ v, IsTSymm (g v)) (t a b : ℝ) (κ : ℕ) :
    ∫ ω, RCLike.re (bcircTrace (walkExpProd g t a b κ ω ⋆ₜ walkExpProdRev g t a b κ ω))
        ∂(stationaryWalkLaw G hdeg) =
      RCLike.re (((walkInitVec V m p)ᴴ *
        (expanderBlockDiag g a b t * expanderWalkOp G m p) ^ κ * walkInitVec V m p) () ()) := by
  have hwalk := walkInitVec_conj_pow_eq_sum (G := G) hg t a b κ
  cases κ with
  | zero =>
    simp_rw [show ∀ ω : ℕ → V,
        RCLike.re (bcircTrace (walkExpProd g t a b 0 ω ⋆ₜ walkExpProdRev g t a b 0 ω)) =
          (m * p : ℕ) from fun _ ↦ by
      change RCLike.re (bcirc (tOne m p ℂ ⋆ₜ tOne m p ℂ)).trace = (m * p : ℕ)
      rw [tMul_tOne, bcirc_tOne, Matrix.trace_one, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]; simp,
      integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, hwalk]; simp
  | succ k =>
    let Φ : (Fin (k + 1) → V) → ℝ := fun w ↦
      RCLike.re (bcircTrace (walkExpProd g t a b (k + 1) (extendFin w) ⋆ₜ
        walkExpProdRev g t a b (k + 1) (extendFin w)))
    simp_rw [show ∀ ω : ℕ → V,
        RCLike.re (bcircTrace (walkExpProd g t a b (k + 1) ω ⋆ₜ walkExpProdRev g t a b (k + 1) ω)) =
          Φ (fun j : Fin (k + 1) ↦ ω j.1) from fun ω ↦ by
      dsimp only [Φ]; congr 3
      · exact walkExpProd_congr g t a b (k + 1) fun j hj ↦ by
          change ω j = extendFin (fun i : Fin (k + 1) ↦ ω i.1) j; simp [extendFin, hj]
      · exact walkExpProdRev_congr g t a b (k + 1) fun j hj ↦ by
          change ω j = extendFin (fun i : Fin (k + 1) ↦ ω i.1) j; simp [extendFin, hj],
      stationaryWalkLaw_integral_prefix G hdeg k Φ, hwalk]
    dsimp only [Φ]
    rw [show (((Fintype.card V : ℝ) : ℂ)⁻¹) = (((Fintype.card V : ℝ)⁻¹ : ℝ) : ℂ) by
      push_cast; rfl, RCLike.re_eq_complex_re, Complex.re_ofReal_mul, Complex.re_sum]
    refine congrArg _ (Finset.sum_congr rfl fun w _ ↦ ?_)
    rw [show (∏ i : Fin k, (G.randomWalkMatrix (w i.castSucc) (w i.succ) : ℂ)) =
      ((∏ i : Fin k, G.randomWalkMatrix (w i.castSucc) (w i.succ) : ℝ) : ℂ) by
      push_cast; rfl, Complex.re_ofReal_mul]

/-- DFT Parseval trace comparison: for every `P : Tensor3 m m p ℂ` (`[NeZero p]`),
`0 ≤ RCLike.re (tTrace (P ⋆ₜ tConjTranspose P))` and
`RCLike.re (tTrace (P ⋆ₜ tConjTranspose P)) ≤ RCLike.re (bcircTrace (P ⋆ₜ tConjTranspose P))`. -/
theorem tTrace_tMul_tConjTranspose_re_le_bcircTrace {m p : ℕ} [NeZero p] (P : Tensor3 m m p ℂ) :
    0 ≤ RCLike.re (tTrace (P ⋆ₜ tConjTranspose P)) ∧
      RCLike.re (tTrace (P ⋆ₜ tConjTranspose P)) ≤
        RCLike.re (bcircTrace (P ⋆ₜ tConjTranspose P)) := by
  let U := dftKron p m
  have hU_mul : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem (dftKron_mem_unitaryGroup p m)
  let Q := P ⋆ₜ tConjTranspose P
  let B : Fin p → Matrix (Fin m) (Fin m) ℂ := Matrix.blockCirculantFreq P
  have hfreq_mul : Matrix.blockCirculantFreq Q = fun k ↦ B k * (B k)ᴴ := by
    have hdiag_P := dftKron_mul_bcirc_mul_conjTranspose P
    have hdiag_PH : U * bcirc (tConjTranspose P) * Uᴴ = Matrix.blockDiagRect fun k ↦ (B k)ᴴ := by
      rw [bcirc_tConjTranspose, ← Matrix.blockDiagRect_conjTranspose, ← hdiag_P,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    have hdiag_eq : Matrix.blockDiagRect (Matrix.blockCirculantFreq Q) =
        Matrix.blockDiagRect fun k ↦ B k * (B k)ᴴ := by
      rw [← dftKron_mul_bcirc_mul_conjTranspose Q, ← Matrix.blockDiagRect_mul, ← hdiag_P,
        ← hdiag_PH, bcirc_tMul]; simp only [Matrix.mul_assoc]
      conv_rhs => arg 2; arg 2; rw [← Matrix.mul_assoc Uᴴ U, hU_mul, Matrix.one_mul]
    funext k; ext i j; simpa [Matrix.blockDiagRect_apply] using congrFun₂ hdiag_eq (k, i) (k, j)
  have htTrace_eq : tTrace Q = (B 0 * (B 0)ᴴ).trace := by
    have h0 := congrArg Matrix.trace (congrFun hfreq_mul 0)
    rwa [show Matrix.blockCirculantFreq Q 0 = ∑ d : Fin p, Q d by
      ext; simp [Matrix.blockCirculantFreq_apply, Matrix.sum_apply], Matrix.trace_sum] at h0
  have hbcircTrace_eq : bcircTrace Q = ∑ k : Fin p, (B k * (B k)ᴴ).trace := by
    change (bcirc Q).trace = _
    rw [show (bcirc Q).trace =
        (Matrix.blockDiagRect (Matrix.blockCirculantFreq Q)).trace by
      rw [← dftKron_mul_bcirc_mul_conjTranspose Q, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        hU_mul, Matrix.one_mul], hfreq_mul, Matrix.trace, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.trace, Matrix.blockDiagRect_apply]
  have hpsd_tr_re : ∀ k : Fin p, 0 ≤ RCLike.re ((B k * (B k)ᴴ).trace) := fun k ↦ by
    rw [Matrix.trace, map_sum]
    exact Finset.sum_nonneg fun i _ ↦
      (RCLike.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose (B k)).diag_nonneg).1
  refine ⟨htTrace_eq ▸ hpsd_tr_re 0, ?_⟩
  rw [htTrace_eq, hbcircTrace_eq, map_sum]
  exact Finset.single_le_sum (fun k _ ↦ hpsd_tr_re k) (Finset.mem_univ 0)

private lemma quadratic_entry_le_norm_mul {V : Type*} [Fintype V] [Nonempty V] {m p : ℕ}
    (U : Matrix (V × Idx m p) Unit ℂ) :
    ‖((walkInitVec V m p)ᴴ * U) () ()‖ ≤ Real.sqrt (m * p : ℕ) * ‖walkProjPar U‖ := by
  classical
  have hperp : ((walkInitVec V m p)ᴴ * walkProjPerp U) () () = 0 := by
    have hn : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun ⟨ij₁, ij₂⟩ _ ↦ ?_
    simp only [Matrix.conjTranspose_apply, walkInitVec, Matrix.of_apply]; split_ifs
    · rw [← Finset.mul_sum]; simp only [walkProjPerp_apply, walkProjPar_apply,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel_left₀ hn, sub_self, mul_zero]
    · simp
  rw [show ((walkInitVec V m p)ᴴ * U) () () = ((walkInitVec V m p)ᴴ * walkProjPar U) () () by
    conv_lhs => rw [← walkProjPar_add_walkProjPerp U]
    rw [Matrix.mul_add, Matrix.add_apply, hperp, add_zero]]
  refine (Matrix.norm_apply_le_l2_opNorm _ () ()).trans ((Matrix.l2_opNorm_mul _ _).trans ?_)
  rw [Matrix.l2_opNorm_conjTranspose]
  exact mul_le_mul_of_nonneg_right (norm_walkInitVec_le m p) (norm_nonneg _)

private lemma coupled_recursion_bound {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {d m p : ℕ} {lam r t : ℝ} (a b : ℝ) {g : V → Tensor3 m m p ℝ}
    (hG : G.IsSpectralExpander d (d * lam)) (hd : 0 < d) (ht : 0 ≤ t)
    (hg_norm : ∀ v, tOpNorm (g v) ≤ r)
    (hγ₄ : lam * Real.exp (t * r * Real.sqrt (a ^ 2 + b ^ 2)) < 1) (k : ℕ) :
    let γ₁ := Real.exp (t * r * Real.sqrt (a ^ 2 + b ^ 2))
    let α := γ₁ + lam * (γ₁ - 1) * (γ₁ - 1) / (1 - lam * γ₁)
    ‖walkProjPar ((expanderBlockDiag g a b t * expanderWalkOp G m p) ^ k * walkInitVec V m p)‖ ≤
        α ^ k * Real.sqrt (m * p : ℕ) ∧
      ‖walkProjPerp ((expanderBlockDiag g a b t * expanderWalkOp G m p) ^ k * walkInitVec V m p)‖ ≤
        ((γ₁ - 1) / (1 - lam * γ₁)) * (α ^ k * Real.sqrt (m * p : ℕ)) := by
  have : Nonempty V := hG.nonempty
  have hlam : 0 ≤ lam := lam_nonneg_of_isSpectralExpander hG hd
  set γ₁ := Real.exp (t * r * Real.sqrt (a ^ 2 + b ^ 2))
  set γ₂ := lam * (γ₁ - 1); set γ₃ := γ₁ - 1; set γ₄ := lam * γ₁
  have hγ₃_nn : 0 ≤ γ₃ := sub_nonneg.mpr (Real.one_le_exp
    (mul_nonneg (mul_nonneg ht (r_nonneg_of_tOpNorm_le hg_norm)) (Real.sqrt_nonneg _)))
  have hγ₂_nn : 0 ≤ γ₂ := mul_nonneg hlam hγ₃_nn
  have hγ₄_nn : 0 ≤ γ₄ := mul_nonneg hlam (Real.exp_pos _).le
  have h1mγ₄_pos : 0 < 1 - γ₄ := sub_pos.mpr hγ₄
  set α := γ₁ + γ₂ * γ₃ / (1 - γ₄)
  have hα_ge1 : 1 ≤ α := by linarith [div_nonneg (mul_nonneg hγ₂_nn hγ₃_nn) h1mγ₄_pos.le]
  have hpar_add : ∀ X Y : Matrix (V × Idx m p) Unit ℂ,
      walkProjPar (X + Y) = walkProjPar X + walkProjPar Y := fun X Y ↦ by
    ext ⟨v, idx⟩ c; simp [walkProjPar_apply, Finset.sum_add_distrib, mul_add]
  have hperp_add : ∀ X Y : Matrix (V × Idx m p) Unit ℂ,
      walkProjPerp (X + Y) = walkProjPerp X + walkProjPerp Y := fun X Y ↦ by
    rw [walkProjPerp_def, walkProjPerp_def, walkProjPerp_def, hpar_add]; abel
  set F := expanderBlockDiag g a b t * expanderWalkOp G m p
  let U : ℕ → Matrix (V × Idx m p) Unit ℂ := fun n ↦ F ^ n * walkInitVec V m p
  change ‖walkProjPar (U k)‖ ≤ α ^ k * Real.sqrt (m * p : ℕ) ∧
    ‖walkProjPerp (U k)‖ ≤ (γ₃ / (1 - γ₄)) * (α ^ k * Real.sqrt (m * p : ℕ))
  induction k with
  | zero =>
    rw [show U 0 = walkInitVec V m p by simp [U], walkProjPar_walkInitVec, walkProjPerp_walkInitVec,
      norm_zero]
    exact ⟨by simpa using norm_walkInitVec_le m p, mul_nonneg (div_nonneg hγ₃_nn h1mγ₄_pos.le)
      (mul_nonneg (pow_nonneg (by positivity) 0) (Real.sqrt_nonneg _))⟩
  | succ k ih =>
    have hUk : U (k + 1) = F * walkProjPar (U k) + F * walkProjPerp (U k) := by
      dsimp only [U]
      rw [pow_succ', Matrix.mul_assoc, ← Matrix.mul_add, walkProjPar_add_walkProjPerp]
    have hstep := expanderWalk_step_norm_bounds a b hG hd ht hg_norm (U k)
    refine ⟨?_, ?_⟩
    · rw [hUk, hpar_add]
      refine (norm_add_le _ _).trans ((add_le_add hstep.1 hstep.2.1).trans ?_)
      refine (add_le_add (mul_le_mul_of_nonneg_left ih.1 (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_left ih.2 hγ₂_nn)).trans_eq ?_
      change γ₁ * (α ^ k * Real.sqrt (m * p : ℕ)) +
        γ₂ * ((γ₃ / (1 - γ₄)) * (α ^ k * Real.sqrt (m * p : ℕ))) =
        α ^ (k + 1) * Real.sqrt (m * p : ℕ)
      have hpar : γ₁ + γ₂ * (γ₃ / (1 - γ₄)) = α := by dsimp only [α]; ring
      rw [pow_succ']
      linear_combination (α ^ k * Real.sqrt (m * p : ℕ)) * hpar
    · have hkey : γ₃ + γ₄ * (γ₃ / (1 - γ₄)) = γ₃ / (1 - γ₄) := by
        field_simp [h1mγ₄_pos.ne']; ring
      rw [hUk, hperp_add]
      refine (norm_add_le _ _).trans ((add_le_add hstep.2.2.1 hstep.2.2.2).trans ?_)
      refine (add_le_add (mul_le_mul_of_nonneg_left ih.1 hγ₃_nn)
        (mul_le_mul_of_nonneg_left ih.2 hγ₄_nn)).trans ?_
      rw [show γ₃ * (α ^ k * Real.sqrt (m * p : ℕ)) +
          γ₄ * ((γ₃ / (1 - γ₄)) * (α ^ k * Real.sqrt (m * p : ℕ))) =
          (γ₃ / (1 - γ₄)) * (α ^ k * Real.sqrt (m * p : ℕ)) by
        linear_combination (α ^ k * Real.sqrt (m * p : ℕ)) * hkey]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
        (div_nonneg hγ₃_nn h1mγ₄_pos.le)
      rw [pow_succ']; exact le_mul_of_one_le_left (pow_nonneg (by positivity) k) hα_ge1

/-- Intermediate coupled-recursion bound (`\label{lma:4_3}`, Eq. 1675). -/
theorem expanderWalk_expectation_bcircTrace_le_pow {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite]
    {d m p : ℕ} [NeZero p] {lam r t : ℝ} (a b : ℝ) {g : V → Tensor3 m m p ℝ}
    (hG : G.IsSpectralExpander d (d * lam)) (hd : 0 < d) (ht : 0 ≤ t)
    (hg_sym : ∀ v, IsTSymm (g v)) (hg_norm : ∀ v, tOpNorm (g v) ≤ r)
    (hγ₄ : lam * Real.exp (t * r * Real.sqrt (a ^ 2 + b ^ 2)) < 1) (κ : ℕ) :
    let γ₁ := Real.exp (t * r * Real.sqrt (a ^ 2 + b ^ 2))
    let γ₂ := lam * (γ₁ - 1); let γ₃ := γ₁ - 1; let γ₄ := lam * γ₁
    let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander hG hd
    have : Nonempty V := hG.nonempty
    ∫ ω, RCLike.re (bcircTrace (walkExpProd g t a b κ ω ⋆ₜ walkExpProdRev g t a b κ ω))
        ∂(stationaryWalkLaw G hdeg) ≤
      (m * p : ℝ) * (γ₁ + γ₂ * γ₃ / (1 - γ₄)) ^ κ := by
  classical
  have : Nonempty V := hG.nonempty; dsimp only
  rw [expanderWalk_expectation_bcircTrace_eq (degree_pos_of_isSpectralExpander hG hd) hg_sym
    t a b κ, Matrix.mul_assoc]
  let Uκ := (expanderBlockDiag g a b t * expanderWalkOp G m p) ^ κ * walkInitVec V m p
  refine (show RCLike.re (((walkInitVec V m p)ᴴ * Uκ) () ()) ≤ ‖((walkInitVec V m p)ᴴ * Uκ) () ()‖
      by simpa [RCLike.re_eq_complex_re] using Complex.re_le_norm _).trans
    ((quadratic_entry_le_norm_mul Uκ).trans ((mul_le_mul_of_nonneg_left
      (coupled_recursion_bound a b hG hd ht hg_norm hγ₄ κ).1 (Real.sqrt_nonneg _)).trans_eq ?_))
  rw [mul_comm _ (Real.sqrt _), ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _), Nat.cast_mul]

private lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.exp x ≤ 1 + 2 * x := by
  have hseg := (convexOn_exp.subset (Set.subset_univ _) (convex_Icc 0 1)).2
    (show (0 : ℝ) ∈ Set.Icc 0 1 by simp) (show (1 : ℝ) ∈ Set.Icc 0 1 by simp)
    (sub_nonneg.mpr hx1.le) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hseg
  nlinarith [Real.exp_one_lt_three.le]

/-- **Lemma 9** (`\label{lma:4_3}`, Eq. 1639–1640, `bcircTrace` form). -/
theorem expanderWalk_expectation_bcircTrace_le {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite]
    {d m p : ℕ} [NeZero p] {lam r t : ℝ} (a b : ℝ) {g : V → Tensor3 m m p ℝ}
    (hG : G.IsSpectralExpander d (d * lam)) (hd : 0 < d) (hlam_lt : lam < 1)
    (ht : 0 ≤ t) (hg_sym : ∀ v, IsTSymm (g v)) (hg_norm : ∀ v, tOpNorm (g v) ≤ r)
    (h_tr : t * r * Real.sqrt (a ^ 2 + b ^ 2) < 1)
    (h_lam_exp : lam * (2 * Real.exp (t * r * Real.sqrt (a ^ 2 + b ^ 2)) - 1) ≤ 1) (κ : ℕ) :
    let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander hG hd
    have : Nonempty V := hG.nonempty
    ∫ ω, RCLike.re (bcircTrace (walkExpProd g t a b κ ω ⋆ₜ walkExpProdRev g t a b κ ω))
        ∂(stationaryWalkLaw G hdeg) ≤
      (m ^ 2 * p ^ 2 : ℝ) *
        Real.exp ((κ : ℝ) * (2 * t * r * Real.sqrt (a ^ 2 + b ^ 2) + 8 / (1 - lam) +
          16 * t * r * Real.sqrt (a ^ 2 + b ^ 2) / (1 - lam))) := by
  have : Nonempty V := hG.nonempty; dsimp only
  have hlam : 0 ≤ lam := lam_nonneg_of_isSpectralExpander hG hd
  let x := t * r * Real.sqrt (a ^ 2 + b ^ 2)
  have hx_lt : x < 1 := h_tr
  have hx0 : 0 ≤ x :=
    mul_nonneg (mul_nonneg ht (r_nonneg_of_tOpNorm_le hg_norm)) (Real.sqrt_nonneg _)
  let γ₁ := Real.exp x
  have hγ₁_ge1 : 1 ≤ γ₁ := Real.one_le_exp hx0
  have hγ₁_le : γ₁ ≤ 1 + 2 * x := exp_le_one_add_two_mul hx0 hx_lt
  have h1mlam_pos : 0 < 1 - lam := sub_pos.mpr hlam_lt
  have hlam_exp' : lam * (2 * γ₁ - 1) ≤ 1 := h_lam_exp
  have hγ₄_lt1 : lam * γ₁ < 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (show γ₁ ≤ 2 * γ₁ - 1 by linarith) hlam]
  have h1mγ₄_ge : (1 - lam) / 2 ≤ 1 - lam * γ₁ := by linarith
  have hstep1 := expanderWalk_expectation_bcircTrace_le_pow a b hG hd ht hg_sym hg_norm hγ₄_lt1 κ
  dsimp only at hstep1
  let γ₂ := lam * (γ₁ - 1); let γ₃ := γ₁ - 1
  have hγ₃_nn : 0 ≤ γ₃ := sub_nonneg.mpr hγ₁_ge1
  have hγ₃_le : γ₃ ≤ 2 * x := by linarith
  have hγ₂_le : γ₂ ≤ 2 * lam * x := by nlinarith [mul_le_mul_of_nonneg_left hγ₃_le hlam]
  have hγ₂γ₃_le : γ₂ * γ₃ ≤ 4 * lam * x ^ 2 :=
    (mul_le_mul hγ₂_le hγ₃_le hγ₃_nn (by positivity)).trans_eq (by ring)
  have hfrac_le : γ₂ * γ₃ / (1 - lam * γ₁) ≤ 8 * lam * x ^ 2 / (1 - lam) := by
    refine ((div_le_div_of_nonneg_right hγ₂γ₃_le (sub_pos.mpr hγ₄_lt1).le).trans
      (div_le_div_of_nonneg_left (by positivity) (div_pos h1mlam_pos zero_lt_two)
        h1mγ₄_ge)).trans_eq ?_
    field_simp [h1mlam_pos.ne']; ring
  have hbase_le : γ₁ + γ₂ * γ₃ / (1 - lam * γ₁) ≤ (1 + 2 * x) * (1 + 8 / (1 - lam)) := by
    have h8 : 8 * lam * x ^ 2 / (1 - lam) ≤ 8 / (1 - lam) :=
      div_le_div_of_nonneg_right (by nlinarith) h1mlam_pos.le
    linarith [show 0 ≤ 2 * x * (8 / (1 - lam)) by positivity]
  have hprod_exp : (1 + 2 * x) * (1 + 8 / (1 - lam)) ≤
      Real.exp (2 * x + 8 / (1 - lam) + 16 * x / (1 - lam)) := by
    have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
    have h2 : 1 + 8 / (1 - lam) ≤ Real.exp (8 / (1 - lam) + 16 * x / (1 - lam)) := by
      linarith [Real.add_one_le_exp (8 / (1 - lam) + 16 * x / (1 - lam)),
        show 0 ≤ 16 * x / (1 - lam) by positivity]
    exact (mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; ring_nf)
  have hbase_nn : 0 ≤ γ₁ + γ₂ * γ₃ / (1 - lam * γ₁) := by
    linarith [Real.exp_pos x,
      div_nonneg (mul_nonneg (mul_nonneg hlam hγ₃_nn) hγ₃_nn) (sub_pos.mpr hγ₄_lt1).le]
  have hpow_le : (γ₁ + γ₂ * γ₃ / (1 - lam * γ₁)) ^ κ ≤
      Real.exp ((κ : ℝ) * (2 * x + 8 / (1 - lam) + 16 * x / (1 - lam))) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ hbase_nn (hbase_le.trans hprod_exp) κ
  have hmp_le : (m * p : ℝ) ≤ (m ^ 2 * p ^ 2 : ℝ) := by
    exact_mod_cast (show m * p ≤ m ^ 2 * p ^ 2 by
      simp only [sq]; exact Nat.mul_le_mul (Nat.le_mul_self m) (Nat.le_mul_self p))
  rw [show 2 * t * r * Real.sqrt (a ^ 2 + b ^ 2) + 8 / (1 - lam) +
      16 * t * r * Real.sqrt (a ^ 2 + b ^ 2) / (1 - lam) =
      2 * x + 8 / (1 - lam) + 16 * x / (1 - lam) by dsimp only [x]; ring]
  exact hstep1.trans (mul_le_mul hmp_le hpow_le (pow_nonneg hbase_nn κ) (by positivity))

private lemma integrable_walkExpProd_trace {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) {m p : ℕ} [NeZero p] (g : V → Tensor3 m m p ℝ)
    (t a b : ℝ) (κ : ℕ) (tr : Tensor3 m m p ℂ → ℂ) :
    Integrable
      (fun ω : ℕ → V ↦ RCLike.re (tr (walkExpProd g t a b κ ω ⋆ₜ walkExpProdRev g t a b κ ω)))
      (stationaryWalkLaw G hdeg) := by
  cases κ with
  | zero =>
    rw [show (fun ω : ℕ → V ↦
        RCLike.re (tr (walkExpProd g t a b 0 ω ⋆ₜ walkExpProdRev g t a b 0 ω))) =
        fun _ ↦ RCLike.re (tr (tOne m p ℂ)) by
      funext ω; change RCLike.re (tr (tOne m p ℂ ⋆ₜ tOne m p ℂ)) = _; rw [tMul_tOne]]
    exact integrable_const _
  | succ k =>
    let Φ : (Fin (k + 1) → V) → ℝ := fun w ↦
      RCLike.re (tr (walkExpProd g t a b (k + 1) (extendFin w) ⋆ₜ
        walkExpProdRev g t a b (k + 1) (extendFin w)))
    rw [show (fun ω : ℕ → V ↦ RCLike.re (tr (walkExpProd g t a b (k + 1) ω ⋆ₜ
        walkExpProdRev g t a b (k + 1) ω))) = fun ω ↦ Φ (fun j : Fin (k + 1) ↦ ω j.1) by
      funext ω; dsimp only [Φ]; congr 3
      · exact walkExpProd_congr g t a b (k + 1) fun j hj ↦ by
          change ω j = extendFin (fun i : Fin (k + 1) ↦ ω i.1) j; simp [extendFin, hj]
      · exact walkExpProdRev_congr g t a b (k + 1) fun j hj ↦ by
          change ω j = extendFin (fun i : Fin (k + 1) ↦ ω i.1) j; simp [extendFin, hj]]
    exact integrable_stationaryWalkLaw_prefix G hdeg k Φ

/-- **Lemma 9** (`\label{lma:4_3}`, Eq. 1639–1640, `tTrace` form). -/
theorem expanderWalk_expectation_tTrace_le {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite]
    {d m p : ℕ} [NeZero p] {lam r t : ℝ} (a b : ℝ) {g : V → Tensor3 m m p ℝ}
    (hG : G.IsSpectralExpander d (d * lam)) (hd : 0 < d) (hlam_lt : lam < 1)
    (ht : 0 ≤ t) (hg_sym : ∀ v, IsTSymm (g v)) (hg_norm : ∀ v, tOpNorm (g v) ≤ r)
    (h_tr : t * r * Real.sqrt (a ^ 2 + b ^ 2) < 1)
    (h_lam_exp : lam * (2 * Real.exp (t * r * Real.sqrt (a ^ 2 + b ^ 2)) - 1) ≤ 1) (κ : ℕ) :
    let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander hG hd
    have : Nonempty V := hG.nonempty
    ∫ ω, RCLike.re (tTrace (walkExpProd g t a b κ ω ⋆ₜ walkExpProdRev g t a b κ ω))
        ∂(stationaryWalkLaw G hdeg) ≤
      (m ^ 2 * p ^ 2 : ℝ) *
        Real.exp ((κ : ℝ) * (2 * t * r * Real.sqrt (a ^ 2 + b ^ 2) + 8 / (1 - lam) +
          16 * t * r * Real.sqrt (a ^ 2 + b ^ 2) / (1 - lam))) := by
  have : Nonempty V := hG.nonempty
  let hdeg : ∀ v, 0 < G.degree v := degree_pos_of_isSpectralExpander hG hd
  have hpt : ∀ ω : ℕ → V,
      RCLike.re (tTrace (walkExpProd g t a b κ ω ⋆ₜ walkExpProdRev g t a b κ ω)) ≤
        RCLike.re (bcircTrace (walkExpProd g t a b κ ω ⋆ₜ walkExpProdRev g t a b κ ω)) := fun ω ↦ by
    rw [walkExpProdRev_eq_tConjTranspose hg_sym]
    exact (tTrace_tMul_tConjTranspose_re_le_bcircTrace _).2
  exact (integral_mono (integrable_walkExpProd_trace hdeg g t a b κ tTrace)
      (integrable_walkExpProd_trace hdeg g t a b κ bcircTrace) hpt).trans
    (expanderWalk_expectation_bcircTrace_le a b hG hd hlam_lt ht hg_sym hg_norm h_tr h_lam_exp κ)

end ProductMomentBounds

end Papers.arxiv_2109_13831
