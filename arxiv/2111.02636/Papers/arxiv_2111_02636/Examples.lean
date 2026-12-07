module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaolin Ji, Shige Peng, Ying Peng, Xichuan
   Zhang, "A Novel Control Method for Solving High-Dimensional Hamiltonian Systems Through Deep
   Neural Networks", arXiv:2111.02636, https://arxiv.org/abs/2111.02636, DOI:
   https://doi.org/10.1137/24m1647084. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02636.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Section 4 Examples: Linear Quadratic, Hadamard Nonlinear, and Log-Sum-Exp Systems

Formalizes the three benchmark Hamiltonian systems from Section 4 (`L824-L1143`) of
`arXiv:2111.02636v2` under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_02636

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace Matrix

/-! ### 0. Private Helpers -/
section Helpers

private def coordCLM {ι : Type*} (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ where
  toFun x := x.ofLp i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : ι ↦ ℝ)

private lemma gradient_add_const {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] (f : G → ℝ) (c : ℝ) (x : G) :
    gradient (fun q ↦ f q + c) x = gradient f x := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact (hasGradientAt_iff_hasFDerivAt.mpr
      ((hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).add_const c)).gradient
  · rw [gradient_eq_zero_of_not_differentiableAt hf, gradient_eq_zero_of_not_differentiableAt
      fun h ↦ hf (by simpa using h.sub_const c)]

private lemma gradient_inner_right {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] (v x : G) : gradient (fun q ↦ ⟪v, q⟫_ℝ) x = v :=
  (hasGradientAt_iff_hasFDerivAt.mpr (InnerProductSpace.toDual ℝ G v).hasFDerivAt).gradient

private lemma gradient_eq_of_add {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] {f g : G → ℝ} {df dg x : G} (hf : HasGradientAt f df x)
    (hg : HasGradientAt g dg x) : gradient (fun y ↦ f y + g y) x = df + dg :=
  (TauCeti.gradient_add hf.differentiableAt hg.differentiableAt).trans
    (by rw [hf.gradient, hg.gradient])

private lemma gradient_sum_coord {ι : Type*} [Fintype ι] (φ : ι → ℝ → ℝ)
    (x : EuclideanSpace ℝ ι) (dφ : ι → ℝ) (hφ : ∀ i, HasDerivAt (φ i) (dφ i) (x.ofLp i)) :
    gradient (fun y : EuclideanSpace ℝ ι ↦ ∑ i : ι, φ i (y.ofLp i)) x = WithLp.toLp 2 dφ := by
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ∑ i : ι, φ i (y.ofLp i))
      (∑ i : ι, dφ i • coordCLM i) x := HasFDerivAt.fun_sum fun i _ ↦
    ((hφ i).comp_hasFDerivAt x (coordCLM i).hasFDerivAt).congr_fderiv (by ext h; rfl)
  refine (hasGradientAt_iff_hasFDerivAt.mpr <| hfd.congr_fderiv <| ContinuousLinearMap.ext
    fun h ↦ ?_).gradient
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change dφ i * h.ofLp i = h.ofLp i * (WithLp.toLp 2 dφ).ofLp i; rw [WithLp.ofLp_toLp, mul_comm]

private lemma norm_phase_le {n d : ℕ} (w : PhaseSpace n d) :
    ‖phaseX w‖ ≤ ‖w‖ ∧ ‖phaseY w‖ ≤ ‖w‖ ∧ ‖phaseZ w‖ ≤ ‖w‖ := by
  have hsq : ‖w‖ ^ 2 = ‖phaseX w‖ ^ 2 + ‖phaseY w‖ ^ 2 + ‖phaseZ w‖ ^ 2 := by
    conv_lhs => rw [← mkPhase_eta w, norm_sq_mkPhase]
  refine ⟨?_, ?_, ?_⟩ <;> exact (abs_le_of_sq_le_sq' (by
    nlinarith [sq_nonneg ‖phaseX w‖, sq_nonneg ‖phaseY w‖, sq_nonneg ‖phaseZ w‖])
    (norm_nonneg w)).2

private lemma contDiff_lin {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (ha : ∀ x y, f (x + y) = f x + f y) (hs : ∀ (c : ℝ) x, f (c • x) = c • f x)
    (C : ℝ) (hb : ∀ x, ‖f x‖ ≤ C * ‖x‖) {k : WithTop ℕ∞} : ContDiff ℝ k f :=
  (LinearMap.mkContinuous { toFun := f, map_add' := ha, map_smul' := hs } C hb).contDiff

private lemma cd_coord {ι : Type*} [Fintype ι] (i : ι) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x : EuclideanSpace ℝ ι ↦ x.ofLp i) := (coordCLM i).contDiff

private lemma cd_phaseX {n d : ℕ} {k : WithTop ℕ∞} : ContDiff ℝ k (phaseX (n := n) (d := d)) :=
  contDiff_lin (fun w₁ w₂ ↦ by
      conv_lhs => rw [← mkPhase_eta w₁, ← mkPhase_eta w₂, ← mkPhase_add, phaseX_mkPhase])
    (fun c w ↦ by conv_lhs => rw [← mkPhase_eta w, ← mkPhase_smul, phaseX_mkPhase])
    1 fun w ↦ by simpa using (norm_phase_le w).1

private lemma cd_phaseY {n d : ℕ} {k : WithTop ℕ∞} : ContDiff ℝ k (phaseY (n := n) (d := d)) :=
  contDiff_lin (fun w₁ w₂ ↦ by
      conv_lhs => rw [← mkPhase_eta w₁, ← mkPhase_eta w₂, ← mkPhase_add, phaseY_mkPhase])
    (fun c w ↦ by conv_lhs => rw [← mkPhase_eta w, ← mkPhase_smul, phaseY_mkPhase])
    1 fun w ↦ by simpa using (norm_phase_le w).2.1

private lemma cd_phaseZ {n d : ℕ} {k : WithTop ℕ∞} : ContDiff ℝ k (phaseZ (n := n) (d := d)) :=
  contDiff_lin (fun w₁ w₂ ↦ by
      conv_lhs => rw [← mkPhase_eta w₁, ← mkPhase_eta w₂, ← mkPhase_add, phaseZ_mkPhase])
    (fun c w ↦ by conv_lhs => rw [← mkPhase_eta w, ← mkPhase_smul, phaseZ_mkPhase])
    1 fun w ↦ by simpa using (norm_phase_le w).2.2

private lemma toLp_pair_eq_mkPhase {n d : ℕ} (x : State n) (yz : DualSpace n d) :
    WithLp.toLp 2 (x, yz) = mkPhase x (dualY yz) (dualZ yz) := by
  rw [mkPhase_def]; dsimp only; rw [mkDual_eta]

private lemma dualPreFunc_eq_inner_sub {n d : ℕ} (H : ℝ≥0 → PhaseSpace n d → ℝ)
    (t : ℝ≥0) (x u : State n) (v : MatrixSpace n d) (yz : DualSpace n d) :
    dualPreFunc H t x u v (dualY yz) (dualZ yz) =
      ⟪yz, mkDual u v⟫_ℝ - H t (WithLp.toLp 2 (x, yz)) := by
  rw [dualPreFunc_apply, ← mkDual_eta yz, inner_mkDual, dualY_mkDual, dualZ_mkDual,
    toLp_pair_eq_mkPhase, dualY_mkDual, dualZ_mkDual]

private lemma fiber_luc_superlinear {n d : ℕ} {H : ℝ≥0 → PhaseSpace n d → ℝ} {t : ℝ≥0}
    (hH_cd : ContDiff ℝ 2 (H t)) (x : State n) (β : ℝ) (hβ : 0 < β)
    (hmono : ∀ y₁ y₂ : State n, ∀ z₁ z₂ : MatrixSpace n d,
      β * (‖y₁ - y₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2) ≤
        ⟪hamGradY H t x y₁ z₁ - hamGradY H t x y₂ z₂, y₁ - y₂⟫_ℝ +
        ⟪hamGradZ H t x y₁ z₁ - hamGradZ H t x y₂ z₂, z₁ - z₂⟫_ℝ) :
    Dynamics.IsLocallyUniformlyConvex (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz))) ∧
      Dynamics.IsSuperlinear (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz))) := by
  let g : DualSpace n d → ℝ := fun yz ↦ H t (WithLp.toLp 2 (x, yz))
  have haff : (fun yz : DualSpace n d ↦ WithLp.toLp 2 (x, yz)) = fun yz ↦
      WithLp.toLp 2 (x, (0 : DualSpace n d)) + phaseDualInrCLM n d yz := by
    ext yz; exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
  have hg_cd : ContDiff ℝ 2 g :=
    hH_cd.comp (haff ▸ contDiff_const.add (phaseDualInrCLM n d).contDiff)
  have hg_grad (p : DualSpace n d) : gradient g p =
      mkDual (hamGradY H t x (dualY p) (dualZ p)) (hamGradZ H t x (dualY p) (dualZ p)) := by
    have h := hamGradYZ_mkDual (H := H) (t := t) (x := x) (y := dualY p) (z := dualZ p)
      (by simpa only [mkDual_eta] using hg_cd.differentiable (by norm_num) p)
    rwa [hamGradYZ_apply, mkDual_eta] at h
  have hg_mono : ∀ p q : DualSpace n d,
      β * ‖p - q‖ ^ 2 ≤ ⟪gradient g p - gradient g q, p - q⟫_ℝ := fun p q ↦ by
    rw [hg_grad p, hg_grad q, ← mkDual_sub, ← mkDual_eta p, ← mkDual_eta q, ← mkDual_sub,
      norm_sq_mkDual, inner_mkDual]
    simpa only [dualY_mkDual, dualZ_mkDual] using hmono (dualY p) (dualY q) (dualZ p) (dualZ q)
  exact ⟨Convex.isLocallyUniformlyConvex_of_strongMono_gradient hg_cd hβ hg_mono,
    Convex.isSuperlinear_of_strongMono_gradient (hg_cd.differentiable (by norm_num)) hβ hg_mono⟩

private lemma brownianIntegrable_finset_sum {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {s : Finset ι} {f : ι → ℝ≥0 → Ω → ℝ} (hf : ∀ i ∈ s, BrownianIntegrable ℱ P (f i)) :
    BrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, f i t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
  | @insert i s hi ih =>
    rw [show (fun t ω ↦ ∑ j ∈ insert i s, f j t ω) =
      fun t ω ↦ f i t ω + ∑ j ∈ s, f j t ω from by ext t ω; rw [Finset.sum_insert hi]]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma brownianIntegrable_det_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {f : ℝ≥0 → ℝ}
    (hf : Continuous f) (M : ℝ) (hM : ∀ t, |f t| ≤ M) {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) : BrownianIntegrable ℱ P (fun t ω ↦ f t * H t ω) := by
  have hp : IsStronglyPredictable ℱ (fun t ω ↦ f t * H t ω) :=
    (MeasureTheory.StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hf)).mul hH.isStronglyPredictable
  refine ⟨hp, fun S ↦ ((hH.memLp S).const_mul M).mono
    (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun ⟨t, ω⟩ ↦ ?_)⟩
  simpa only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg ((abs_nonneg (f 0)).trans (hM 0))] using
    mul_le_mul_of_nonneg_right (hM t) (abs_nonneg (H t ω))

private lemma setIntegral_Ioc_nnreal_eq_interval {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, f s ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), f r.toNNReal := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg]
  have h1 : ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), f r.toNNReal =
      ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), f r.toNNReal ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]
  rw [h1, NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map,
    show ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t from by ext s; simp]
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [Real.toNNReal_coe]

private lemma setIntegral_Ioc_ite_le_const {f : ℝ≥0 → ℝ} {T t : ℝ≥0} (hTt : T ≤ t)
    (hf : IntegrableOn (fun s ↦ if s ≤ T then f s else 0) (Set.Ioc 0 t) nnvolume) :
    ∫ s in Set.Ioc 0 t, (if s ≤ T then f s else 0) ∂nnvolume =
      ∫ s in Set.Ioc 0 T, f s ∂nnvolume := by
  rw [show Set.Ioc 0 t = Set.Ioc 0 T ∪ Set.Ioc T t from (Set.Ioc_union_Ioc_eq_Ioc zero_le hTt).symm,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hf.mono_set (Set.Ioc_subset_Ioc_right hTt)) (hf.mono_set (Set.Ioc_subset_Ioc_left zero_le)),
    setIntegral_eq_zero_of_forall_eq_zero fun s (hs : s ∈ Set.Ioc T t) ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs.1), add_zero]
  exact setIntegral_congr_fun measurableSet_Ioc fun s (hs : s ∈ Set.Ioc 0 T) ↦
    ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h

end Helpers

/-! ### 1. Shared Hadamard and Diagonal Matrix Carriers -/
section HadamardAndDiagonal
variable {n : ℕ}

/-- Hadamard (entrywise) product $x \circ y = (x_1 y_1, \dots, x_n y_n)$ on `State n`. -/
def hadamardProd (x y : State n) : State n :=
  WithLp.toLp 2 fun i : Fin n ↦ x.ofLp i * y.ofLp i

theorem hadamardProd_def : (hadamardProd : State n → State n → State n) =
    fun x y ↦ WithLp.toLp 2 fun i : Fin n ↦ x.ofLp i * y.ofLp i := by rfl

@[simp] theorem hadamardProd_ofLp (x y : State n) (i : Fin n) :
    (hadamardProd x y).ofLp i = x.ofLp i * y.ofLp i := by rfl

/-- Embed a vector `x : State n` as a diagonal matrix in `MatrixSpace n n`. -/
def diagMatrix (x : State n) : MatrixSpace n n :=
  WithLp.toLp 2 fun p : Fin n × Fin n ↦ if p.1 = p.2 then x.ofLp p.1 else 0

theorem diagMatrix_def : (diagMatrix : State n → MatrixSpace n n) =
    fun x ↦ WithLp.toLp 2 fun p : Fin n × Fin n ↦ if p.1 = p.2 then x.ofLp p.1 else 0 := by rfl

@[simp] theorem diagMatrix_ofLp (x : State n) (p : Fin n × Fin n) :
    (diagMatrix x).ofLp p = if p.1 = p.2 then x.ofLp p.1 else 0 := by rfl

/-- Extract the diagonal of `z : MatrixSpace n n` as a vector in `State n`. -/
def diagVec (z : MatrixSpace n n) : State n := WithLp.toLp 2 fun i : Fin n ↦ z.ofLp (i, i)

theorem diagVec_def :
    (diagVec : MatrixSpace n n → State n) = fun z ↦ WithLp.toLp 2 fun i : Fin n ↦ z.ofLp (i, i) :=
  by rfl

@[simp] theorem diagVec_ofLp (z : MatrixSpace n n) (i : Fin n) :
    (diagVec z).ofLp i = z.ofLp (i, i) := by rfl

@[simp] theorem diagVec_diagMatrix (x : State n) : diagVec (diagMatrix x) = x := by ext i; simp

@[simp] theorem inner_diagMatrix_right (z : MatrixSpace n n) (x : State n) :
    ⟪z, diagMatrix x⟫_ℝ = ⟪diagVec z, x⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [diagMatrix_ofLp, diagVec_ofLp, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

@[simp] theorem norm_sq_diagMatrix (x : State n) : ‖diagMatrix x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_diagMatrix_right, diagVec_diagMatrix,
    real_inner_self_eq_norm_sq]

private lemma cd_diagMatrix {k : WithTop ℕ∞} : ContDiff ℝ k (diagMatrix (n := n)) :=
  contDiff_lin (fun x y ↦ by ext ⟨i, j⟩; by_cases h : i = j <;> simp [h])
    (fun c x ↦ by ext ⟨i, j⟩; by_cases h : i = j <;> simp [h]) 1 fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_diagMatrix]

private lemma cd_diagVec {k : WithTop ℕ∞} : ContDiff ℝ k (diagVec (n := n)) :=
  contDiff_lin (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) 1 fun z ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa only [diagVec_ofLp] using
        Finset.single_le_sum (f := fun j : Fin n ↦ ‖z.ofLp (i, j)‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

end HadamardAndDiagonal

/-! ### 2. Example 1: Linear-Quadratic Hamiltonian System and Riccati Benchmark -/
section Example1

/-- Example 1 Hamiltonian $H(t, x, y, z) = \langle x, y \rangle + \frac{1}{4}\|y\|^2 + \|z\|^2$
with $d = 1$. -/
def ex1H {n : ℕ} (_t : ℝ≥0) (w : PhaseSpace n 1) : ℝ :=
  ⟪phaseX w, phaseY w⟫_ℝ + (1 / 4 : ℝ) * ‖phaseY w‖ ^ 2 + ‖phaseZ w‖ ^ 2

theorem ex1H_def {n : ℕ} (t : ℝ≥0) : ex1H (n := n) t =
    fun w ↦ ⟪phaseX w, phaseY w⟫_ℝ + (1 / 4 : ℝ) * ‖phaseY w‖ ^ 2 + ‖phaseZ w‖ ^ 2 := by rfl

theorem ex1H_apply {n : ℕ} (t : ℝ≥0) (w : PhaseSpace n 1) :
    ex1H t w = ⟪phaseX w, phaseY w⟫_ℝ + (1 / 4 : ℝ) * ‖phaseY w‖ ^ 2 + ‖phaseZ w‖ ^ 2 := by rfl

@[simp] theorem ex1H_mkPhase {n : ℕ} (t : ℝ≥0) (x y : State n) (z : MatrixSpace n 1) :
    ex1H t (mkPhase x y z) = ⟪x, y⟫_ℝ + (1 / 4 : ℝ) * ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  rw [ex1H_apply, phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase]

/-- Example 1 terminal cost $\Phi(x) = \frac{1}{2}\langle Q x, x \rangle$. -/
def ex1Phi {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : State n) : ℝ :=
  (1 / 2 : ℝ) * ⟪WithLp.toLp 2 (Q *ᵥ x.ofLp), x⟫_ℝ

theorem ex1Phi_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    ex1Phi Q = fun x ↦ (1 / 2 : ℝ) * ⟪WithLp.toLp 2 (Q *ᵥ x.ofLp), x⟫_ℝ := by rfl

theorem ex1Phi_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : State n) :
    ex1Phi Q x = (1 / 2 : ℝ) * ⟪WithLp.toLp 2 (Q *ᵥ x.ofLp), x⟫_ℝ := by rfl

/-- Regularity: `ex1H t` is $C^2$ on `PhaseSpace n 1`. -/
theorem contDiff_ex1H (n : ℕ) (t : ℝ≥0) : ContDiff ℝ 2 (ex1H (n := n) t) := by
  rw [ex1H_def]
  exact ((cd_phaseX.inner ℝ cd_phaseY).add
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp cd_phaseY))).add
    ((contDiff_norm_sq ℝ).comp cd_phaseZ)

/-- Exact $x$-partial gradient of `ex1H`. -/
theorem hamGradX_ex1H {n : ℕ} (t : ℝ≥0) (x y : State n) (z : MatrixSpace n 1) :
    hamGradX ex1H t x y z = y := by
  rw [hamGradX_apply, show (fun x' ↦ ex1H t (mkPhase x' y z)) =
      fun x' ↦ ⟪y, x'⟫_ℝ + ((1 / 4 : ℝ) * ‖y‖ ^ 2 + ‖z‖ ^ 2) from funext fun x' ↦ by
    rw [ex1H_mkPhase, real_inner_comm (x := x')]; ring, gradient_add_const, gradient_inner_right]

/-- Exact $y$-partial gradient of `ex1H`. -/
theorem hamGradY_ex1H {n : ℕ} (t : ℝ≥0) (x y : State n) (z : MatrixSpace n 1) :
    hamGradY ex1H t x y z = x + (1 / 2 : ℝ) • y := by
  rw [hamGradY_apply, show (fun y' ↦ ex1H t (mkPhase x y' z)) =
      fun y' ↦ ⟪x, y'⟫_ℝ + ((1 / 2 : ℝ) / 2 * ‖y'‖ ^ 2 + ‖z‖ ^ 2) from funext fun y' ↦ by
    rw [ex1H_mkPhase]; norm_num; ring]
  exact gradient_eq_of_add
    (hasGradientAt_iff_hasFDerivAt.mpr (InnerProductSpace.toDual ℝ (State n) x).hasFDerivAt)
    (TauCeti.hasGradientAt_mul_norm_sq_add (1 / 2) (‖z‖ ^ 2) y)

/-- Exact $z$-partial gradient of `ex1H`. -/
theorem hamGradZ_ex1H {n : ℕ} (t : ℝ≥0) (x y : State n) (z : MatrixSpace n 1) :
    hamGradZ ex1H t x y z = (2 : ℝ) • z := by
  rw [hamGradZ_apply, show (fun z' ↦ ex1H t (mkPhase x y z')) =
      fun z' ↦ (2 : ℝ) / 2 * ‖z'‖ ^ 2 + (⟪x, y⟫_ℝ + (1 / 4 : ℝ) * ‖y‖ ^ 2) from funext fun z' ↦ by
    rw [ex1H_mkPhase]; norm_num; ring, TauCeti.gradient_mul_norm_sq_add]

/-- Operator $A(t, w)$ for `ex1H`. -/
theorem hamOpA_ex1H {n : ℕ} (t : ℝ≥0) (w : PhaseSpace n 1) : hamOpA ex1H t w =
    mkPhase (-phaseY w) (phaseX w + (1 / 2 : ℝ) • phaseY w) ((2 : ℝ) • phaseZ w) := by
  rw [hamOpA_apply, hamGradX_ex1H, hamGradY_ex1H, hamGradZ_ex1H]

private def matrixMulVecCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : State n →L[ℝ] State n where
  toFun x := WithLp.toLp 2 (M *ᵥ x.ofLp)
  map_add' x y := by ext i; simp [Matrix.mulVec_add]
  map_smul' c x := by ext i; simp [Matrix.mulVec_smul]
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (coordCLM j).continuous)

private lemma matrixMulVecCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : State n) :
    matrixMulVecCLM M x = WithLp.toLp 2 (M *ᵥ x.ofLp) := rfl

/-- General gradient of `ex1Phi Q`: $\Phi_x(x) = \frac{1}{2}(Q + Q^\top)x$. -/
theorem phiGrad_ex1Phi {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : State n) :
    phiGrad (ex1Phi Q) x = (1 / 2 : ℝ) • WithLp.toLp 2 ((Q + Qᵀ) *ᵥ x.ofLp) := by
  rw [phiGrad_apply, ex1Phi_def]
  let L : State n →L[ℝ] State n := matrixMulVecCLM Q
  have hfd_inner : HasFDerivAt (fun x' : State n ↦ ⟪L x', x'⟫_ℝ)
      (InnerProductSpace.toDual ℝ (State n) (WithLp.toLp 2 ((Q + Qᵀ) *ᵥ x.ofLp))) x := by
    refine (L.hasFDerivAt.inner ℝ (hasFDerivAt_id x)).congr_fderiv
      (ContinuousLinearMap.ext fun h ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
      id_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, L, matrixMulVecCLM_apply,
      Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.transpose_apply]
    have hL : (∑ i : Fin n, h.ofLp i * ∑ j : Fin n, Q i j * x.ofLp j) =
        ∑ i : Fin n, ∑ j : Fin n, h.ofLp i * Q i j * x.ofLp j :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hR : (∑ i : Fin n, x.ofLp i * ∑ j : Fin n, Q i j * h.ofLp j) =
        ∑ i : Fin n, ∑ j : Fin n, x.ofLp i * Q i j * h.ofLp j :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hT : (∑ i : Fin n, h.ofLp i * ∑ j : Fin n, (Q i j + Q j i) * x.ofLp j) =
        (∑ i : Fin n, ∑ j : Fin n, h.ofLp i * Q i j * x.ofLp j) +
          ∑ i : Fin n, ∑ j : Fin n, h.ofLp i * Q j i * x.ofLp j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hL, hR, hT]; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hfd : HasFDerivAt (fun x' : State n ↦ (1 / 2 : ℝ) * ⟪L x', x'⟫_ℝ)
      (InnerProductSpace.toDual ℝ (State n)
        ((1 / 2 : ℝ) • WithLp.toLp 2 ((Q + Qᵀ) *ᵥ x.ofLp))) x := by
    convert hfd_inner.const_mul (1 / 2 : ℝ) using 1; rw [map_smul]
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

/-- Symmetric specialization of `phiGrad_ex1Phi`: when $Q = Q^\top$, $\Phi_x(x) = Q x$. -/
theorem phiGrad_ex1Phi_of_isSymm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (x : State n) : phiGrad (ex1Phi Q) x = WithLp.toLp 2 (Q *ᵥ x.ofLp) := by
  rw [phiGrad_ex1Phi, hQ.eq, ← two_smul ℝ Q, Matrix.smul_mulVec, WithLp.toLp_smul, smul_smul]
  norm_num

/-- Every dual fiber of `ex1H` is locally uniformly convex and superlinear (modulus $1/2$). -/
theorem isLocallyUniformlyConvex_and_isSuperlinear_ex1H {n : ℕ} (t : ℝ≥0) (x : State n) :
    Dynamics.IsLocallyUniformlyConvex (fun yz : DualSpace n 1 ↦ ex1H t (WithLp.toLp 2 (x, yz))) ∧
      Dynamics.IsSuperlinear (fun yz : DualSpace n 1 ↦ ex1H t (WithLp.toLp 2 (x, yz))) := by
  refine fiber_luc_superlinear (contDiff_ex1H n t) x (1 / 2) (by norm_num) fun y₁ y₂ z₁ z₂ ↦ ?_
  rw [hamGradY_ex1H, hamGradY_ex1H, hamGradZ_ex1H, hamGradZ_ex1H,
    show (x + (1 / 2 : ℝ) • y₁) - (x + (1 / 2 : ℝ) • y₂) = (1 / 2 : ℝ) • (y₁ - y₂) by module,
    ← smul_sub, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖y₁ - y₂‖, sq_nonneg ‖z₁ - z₂‖]

/-- Exact Legendre-Fenchel running cost for Example 1: $\|u - x\|^2 + \frac{1}{4}\|v\|^2$. -/
theorem legendreCost_ex1H {n : ℕ} (t : ℝ≥0) (x u : State n) (v : MatrixSpace n 1) :
    legendreCost ex1H t x u v = ‖u - x‖ ^ 2 + (1 / 4 : ℝ) * ‖v‖ ^ 2 := by
  have hfib := isLocallyUniformlyConvex_and_isSuperlinear_ex1H t x
  let p₀ : DualSpace n 1 := mkDual ((2 : ℝ) • (u - x)) ((1 / 2 : ℝ) • v)
  have hgrad : gradient (fun yz : DualSpace n 1 ↦ ex1H t (WithLp.toLp 2 (x, yz))) p₀ =
      mkDual u v := by
    have hsplit := hamGradYZ_mkDual (H := ex1H) (t := t) (x := x) (y := (2 : ℝ) • (u - x))
      (z := (1 / 2 : ℝ) • v) (hfib.1.contDiff.differentiable (by norm_num) p₀)
    rw [hamGradYZ_apply, hamGradY_ex1H, hamGradZ_ex1H] at hsplit
    have hy : x + (1 / 2 : ℝ) • (2 : ℝ) • (u - x) = u := by module
    have hz : (2 : ℝ) • ((1 / 2 : ℝ) • v) = v := by module
    simpa only [p₀, hy, hz] using hsplit
  rw [legendreCost_apply, Convex.parametricFenchel_apply,
    Dynamics.fenchelDual_eq_of_gradient_eq hfib.1 hgrad]
  change ⟪p₀, mkDual u v⟫_ℝ - ex1H t (WithLp.toLp 2 (x, p₀)) =
    ‖u - x‖ ^ 2 + (1 / 4 : ℝ) * ‖v‖ ^ 2
  rw [toLp_pair_eq_mkPhase, dualY_mkDual, dualZ_mkDual, ex1H_mkPhase, inner_mkDual,
    inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, inner_smul_right,
    norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)]
  have h1 : ⟪u - x, u⟫_ℝ - ⟪x, u - x⟫_ℝ = ‖u - x‖ ^ 2 := by
    have hcomm : ⟪x, u - x⟫_ℝ = ⟪u - x, x⟫_ℝ := real_inner_comm _ _
    rw [← real_inner_self_eq_norm_sq, hcomm, inner_sub_right]
  linarith [h1, real_inner_self_eq_norm_sq v]

/-- `legendreCost ex1H` satisfies Assumption 2 with linear-growth constant $C = 2$. -/
theorem satisfiesAssu2_legendreCost_ex1H (n : ℕ) (T : ℝ≥0) :
    SatisfiesAssu2 T (legendreCost (n := n) ex1H) 2 := by
  rw [satisfiesAssu2_iff, show legendreCost (n := n) ex1H =
      fun _ x u v ↦ ‖u - x‖ ^ 2 + (1 / 4 : ℝ) * ‖v‖ ^ 2 from by
    ext t x u v; exact legendreCost_ex1H t x u v]
  refine ⟨by norm_num, fun t _ ↦ ?_, fun t _ x u v ↦ ?_, fun t _ x u v ↦ ?_,
    fun t _ x u v ↦ ?_, fun t _ ↦ by simp⟩
  · exact ((contDiff_norm_sq ℝ).comp (cd_phaseY.sub cd_phaseX)).add
      (contDiff_const.mul ((contDiff_norm_sq ℝ).comp cd_phaseZ))
  · rw [show (fun x' : State n ↦ ‖u - x'‖ ^ 2 + (1 / 4 : ℝ) * ‖v‖ ^ 2) =
        fun x' ↦ ‖x' - u‖ ^ 2 + (1 / 4 : ℝ) * ‖v‖ ^ 2 from funext fun x' ↦ by rw [norm_sub_rev],
      gradient_add_const, TauCeti.gradient_norm_sq_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    nlinarith [norm_sub_le x u, norm_nonneg v]
  · rw [gradient_add_const, TauCeti.gradient_norm_sq_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    nlinarith [norm_sub_le u x, norm_nonneg v]
  · rw [show (fun v' : MatrixSpace n 1 ↦ ‖u - x‖ ^ 2 + (1 / 4 : ℝ) * ‖v'‖ ^ 2) =
        fun v' ↦ (1 / 2 : ℝ) / 2 * ‖v'‖ ^ 2 + ‖u - x‖ ^ 2 from funext fun v' ↦ by ring,
      TauCeti.gradient_mul_norm_sq_add, norm_smul, Real.norm_of_nonneg (by norm_num)]
    nlinarith [norm_nonneg x, norm_nonneg u, norm_nonneg v]

/-- Exact Riccati reduction for Example 1: if $\dot{K}_t - \frac{1}{2} K_t^2 + 2 K_t = 0$ on
$[0, T]$ with $K_T = Q$ ($Q$ symmetric) and $dX_t = (X_t - \frac{1}{2} K_t X_t)\,dt$, $X_0 = a$,
then $(X_t, -K_{t \wedge T} X_t, 0)$ is a Hamiltonian solution. -/
theorem isHamiltonianSolution_ex1_of_riccati
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} {B : Fin 1 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {a : State n} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {K : ℝ → Matrix (Fin n) (Fin n) ℝ} (hK_T : K (T : ℝ) = Q)
    (hK_ode : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ i j : Fin n,
      HasDerivAt (fun s ↦ K s i j) (((1 / 2 : ℝ) • (K t * K t) - (2 : ℝ) • K t) i j) t)
    {X : ℝ≥0 → Ω → State n}
    (hX : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      X (fun _ ↦ a) (fun t ω ↦ if t ≤ T then
        X t ω - (1 / 2 : ℝ) • WithLp.toLp 2 (K (t : ℝ) *ᵥ (X t ω).ofLp) else 0) 0) :
    IsHamiltonianSolution hB T a ex1H (ex1Phi Q) X
      (fun t ω ↦ -WithLp.toLp 2 (K (min (t : ℝ) (T : ℝ)) *ᵥ (X t ω).ofLp)) 0 := by
  have := hB.isProbabilityMeasure
  let Y : ℝ≥0 → Ω → State n := fun t ω ↦ -WithLp.toLp 2 (K (min (t : ℝ) (T : ℝ)) *ᵥ (X t ω).ofLp)
  let fX (j : Fin n) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if s ≤ T then (X s ω).ofLp j - (1 / 2 : ℝ) * (K (s : ℝ) *ᵥ (X s ω).ofLp) j else 0
  have hdX_eq (j s ω) : ((if s ≤ T then X s ω - (1 / 2 : ℝ) •
      WithLp.toLp 2 (K (s : ℝ) *ᵥ (X s ω).ofLp) else 0).ofLp j) = fX j s ω := by
    by_cases hs : s ≤ T <;> simp [fX, hs]
  have hK_Icc (i j : Fin n) : ContinuousOn (fun s : ℝ ↦ K s i j) (Set.Icc (0 : ℝ) (T : ℝ)) :=
    fun s hs ↦ (hK_ode s hs i j).continuousAt.continuousWithinAt
  have hK_cont (i j : Fin n) : Continuous (fun t : ℝ≥0 ↦ K (min (t : ℝ) (T : ℝ)) i j) :=
    (continuousOn_iff_continuous_domRestrict.mp (hK_Icc i j)).comp <|
      Continuous.subtype_mk (NNReal.continuous_coe.min continuous_const)
        fun t ↦ ⟨le_min t.coe_nonneg T.coe_nonneg, min_le_right _ _⟩
  have hzero_ito : (hB.coord_isFilteredPreBrownianReal 0).itoIntegral 0 ≡ᵐ[P] 0 :=
    (hB.coord_isFilteredPreBrownianReal 0).itoIntegral_zero_indist (hB_cont 0)
  have hX_cont := hX.ae_continuous
  have hX_int_ae : ∀ᵐ ω ∂P, ∀ (j : Fin n) (S : ℝ≥0),
      IntegrableOn (fun u ↦ fX j u ω) (Set.Ioc 0 S) nnvolume := ae_all_iff.mpr fun j ↦ by
    simpa only [hdX_eq] using
      (hX.coord j).brownianIntegrable_drift.locallyBrownianIntegrable.ae_integrableOn
  have hX_path : ∀ᵐ ω ∂P, ∀ (j : Fin n) (t : ℝ≥0),
      (X t ω).ofLp j = a.ofLp j + ∫ s in Set.Ioc 0 t, fX j s ω ∂nnvolume :=
    ae_all_iff.mpr fun j ↦ by
      have hcont_rhs : ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 ↦
          a.ofLp j + ∫ s in Set.Ioc 0 t, fX j s ω ∂nnvolume := by
        filter_upwards
          [(hX.coord j).brownianIntegrable_drift.locallyBrownianIntegrable.ae_integrableOn]
          with ω hω
        exact continuous_const.add (continuous_integral_Ioc_of_forall_integrable fun S ↦ by
          simpa only [hdX_eq] using hω S)
      change (fun t ω ↦ (X t ω).ofLp j) ≡ᵐ[P]
        (fun t ω ↦ a.ofLp j + ∫ s in Set.Ioc 0 t, fX j s ω ∂nnvolume)
      rw [indist_iff_forall_ae_eq (hX.coord j).ae_continuous_X hcont_rhs]
      intro t; filter_upwards [(hX.coord j).ae_eq t, hzero_ito.ae_eq_eval t] with ω hxt hz0
      rw [Fin.sum_univ_one, show (fun (_ : ℝ≥0) (_ : Ω) ↦
        (0 : Fin 1 → ℝ≥0 → Ω → State n) 0 _ _ |>.ofLp j) = 0 from rfl] at hxt
      simpa only [Pi.zero_apply, hz0, add_zero, hdX_eq] using hxt
  have hY_apply (i : Fin n) (t : ℝ≥0) (ω : Ω) :
      (Y t ω).ofLp i = ∑ j : Fin n, -(K (min (t : ℝ) (T : ℝ)) i j) * (X t ω).ofLp j := by
    simp [Y, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
  have hY_pred (i : Fin n) : IsStronglyPredictable ℱ (fun t ω ↦ (Y t ω).ofLp i) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    change StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ (Y p.1 p.2).ofLp i)
    rw [show (fun p : ℝ≥0 × Ω ↦ (Y p.1 p.2).ofLp i) = fun p ↦
        ∑ j : Fin n, -(K (min (p.1 : ℝ) (T : ℝ)) i j) * (X p.1 p.2).ofLp j from
      funext fun p ↦ hY_apply i p.1 p.2]
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (MeasureTheory.StronglyAdapted.isStronglyPredictable_of_continuous
        (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ (hK_cont i j).neg)).mul
        (hX.coord j).isStronglyPredictable_X
  have hY_bi (i : Fin n) : BrownianIntegrable ℱ P (fun t ω ↦ (Y t ω).ofLp i) := by
    rw [show (fun (t : ℝ≥0) ω ↦ (Y t ω).ofLp i) = fun (t : ℝ≥0) ω ↦
        ∑ j : Fin n, -(K (min (t : ℝ) (T : ℝ)) i j) * (X t ω).ofLp j from by
      ext t ω; exact hY_apply i t ω]
    refine brownianIntegrable_finset_sum fun j _ ↦ ?_
    obtain ⟨r₀, _, hr₀⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr T.coe_nonneg) (hK_Icc i j).abs
    exact brownianIntegrable_det_mul (hK_cont i j).neg |K r₀ i j|
      (fun t : ℝ≥0 ↦ by
        change |-(K (min (t : ℝ) (T : ℝ)) i j)| ≤ |K r₀ i j|
        rw [abs_neg]
        exact hr₀ ⟨le_min t.2 T.2, min_le_right _ _⟩)
      ((hX.coord j).brownianIntegrable hB_cont)
  have hY_ito : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      Y (Y 0) (fun t ω ↦ if t ≤ T then -hamGradX ex1H t (X t ω) (Y t ω) 0 else 0)
      (fun j t ω ↦ if t ≤ T then matrixCol (0 : MatrixSpace n 1) j else 0) := by
    intro i; rw [isMultiItoProcess_iff]
    have hsm0 : StronglyMeasurable[ℱ 0] (fun ω ↦ (Y 0 ω).ofLp i) := by
      let _ : MeasurableSpace Ω := ℱ 0
      rw [show (fun ω ↦ (Y 0 ω).ofLp i) = fun ω ↦ ∑ j : Fin n, -(K (min (0 : ℝ) (T : ℝ)) i j) *
          (X 0 ω).ofLp j from funext fun ω ↦ hY_apply i 0 ω]
      exact Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ stronglyMeasurable_const.mul
        ((coordCLM j).continuous.comp_stronglyMeasurable
          (hX.isStronglyPredictable.stronglyAdapted 0))
    have hlp (t : ℝ≥0) : MemLp (fun ω ↦ (Y t ω).ofLp i) 2 P := by
      simp_rw [hY_apply i t]
      exact memLp_finsetSum Finset.univ fun j _ ↦
        ((hX.coord j).memLp_X t).const_mul (-(K (min (t : ℝ) (T : ℝ)) i j))
    have hcontY : ∀ᵐ ω ∂P, Continuous (fun t ↦ (Y t ω).ofLp i) := by
      filter_upwards [hX_cont] with ω hω; simp_rw [hY_apply i _ ω]
      exact continuous_finsetSum Finset.univ fun j _ ↦
        (hK_cont i j).neg.mul ((coordCLM j).continuous.comp hω)
    have hdrift : BrownianIntegrable ℱ P
        (fun s ω ↦ (if s ≤ T then -hamGradX ex1H s (X s ω) (Y s ω) 0 else 0).ofLp i) := by
      rw [show (fun s ω ↦ (if s ≤ T then -hamGradX ex1H s (X s ω) (Y s ω) 0 else 0).ofLp i) =
          fun s ω ↦ if s ≤ T then (-1 : ℝ) * (Y s ω).ofLp i else 0 from by
        ext s ω; by_cases hs : s ≤ T <;> simp [hs, hamGradX_ex1H]]
      exact ((hY_bi i).const_mul (-1)).ite_le_const T
    have hdiff0 : ∀ k : Fin 1, BrownianIntegrable ℱ P
        (fun s ω ↦ (if s ≤ T then matrixCol (0 : MatrixSpace n 1) k else 0).ofLp i) := fun k ↦ by
      rw [show (fun s ω ↦ (if s ≤ T then matrixCol (0 : MatrixSpace n 1) k else 0).ofLp i) = 0 from
        by ext s ω; by_cases hs : s ≤ T <;> simp [hs]]
      exact brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
    refine ⟨hsm0, hlp 0, hY_pred i, hcontY, hlp, hdrift, hdiff0, fun t ↦ ?_⟩
    filter_upwards [hX_cont, hX_path, hX_int_ae, hdrift.locallyBrownianIntegrable.ae_integrableOn,
      hzero_ito.ae_eq_eval t] with ω hωc hωp hωXi hωYi hz0
    have hito0 : (∑ k : Fin 1, (hB.coord_isFilteredPreBrownianReal k).itoIntegral
        (fun s ω' ↦ (if s ≤ T then matrixCol (0 : MatrixSpace n 1) k else 0).ofLp i) t ω) = 0 := by
      rw [Fin.sum_univ_one, show (fun s ω' ↦
        (if s ≤ T then matrixCol (0 : MatrixSpace n 1) 0 else 0).ofLp i) = 0 from
        (by ext s ω'; by_cases hs : s ≤ T <;> simp [hs]), hz0, Pi.zero_apply, Pi.zero_apply]
    rw [hito0, add_zero]
    let φ (j : Fin n) (s : ℝ) : ℝ := (X s.toNNReal ω).ofLp j
    let gX (j : Fin n) (s : ℝ) : ℝ := φ j s - (1 / 2 : ℝ) * (K s *ᵥ fun l ↦ φ l s) j
    have hφ_cont (j : Fin n) : Continuous (φ j) :=
      (coordCLM j).continuous.comp (hωc.comp continuous_real_toNNReal)
    have hgX_cont (j : Fin n) : ContinuousOn (gX j) (Set.Icc (0 : ℝ) (T : ℝ)) :=
      (hφ_cont j).continuousOn.sub (continuousOn_const.mul (continuousOn_finsetSum Finset.univ
        fun l _ ↦ (hK_Icc j l).mul (hφ_cont l).continuousOn))
    have hX_deriv : ∀ j : Fin n, ∀ r ∈ Set.Ioo (0 : ℝ) (T : ℝ),
        HasDerivAt (φ j) (gX j r) r := fun j r hr ↦ by
      have hIoc : ∀ s ∈ Set.Ioo (0 : ℝ) (T : ℝ), φ j s = a.ofLp j + ∫ u in (0 : ℝ)..s, gX j u := by
        intro s hs; dsimp only [φ]
        have hps := hωp j s.toNNReal
        rw [setIntegral_Ioc_nnreal_eq_interval, Real.coe_toNNReal s hs.1.le] at hps
        rw [hps]; congr 1
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le hs.1.le] at hu
        simp [fX, gX, φ, Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans hs.2.le),
          Real.coe_toNNReal u hu.1]
      have hint_T : IntervalIntegrable (gX j) volume 0 (T : ℝ) :=
        ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le T.coe_nonneg]; exact hgX_cont j)
      have hftc := intervalIntegral.integral_hasDerivAt_right
        (hint_T.mono_set (by rw [Set.uIcc_of_le hr.1.le, Set.uIcc_of_le T.coe_nonneg]
                             exact Set.Icc_subset_Icc_right hr.2.le))
        (((hgX_cont j).mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
        ((hgX_cont j).continuousAt (Icc_mem_nhds hr.1 hr.2))
      simpa only [zero_add] using ((hasDerivAt_const r (a.ofLp j)).add hftc).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun s hs ↦ hIoc s hs)
    have hY_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) (T : ℝ),
        HasDerivAt (fun s : ℝ ↦ -∑ j : Fin n, K s i j * φ j s)
          (∑ j : Fin n, K r i j * φ j r) r := fun r hr ↦ by
      refine (HasDerivAt.fun_sum fun j _ ↦
        (hK_ode r ⟨hr.1.le, hr.2.le⟩ i j).mul (hX_deriv j r hr)).neg.congr_deriv ?_
      have h1 (x : Fin n) : (((1 / 2 : ℝ) • (K r * K r) - (2 : ℝ) • K r) i x) * φ x r +
          K r i x * gX x r = ((1 / 2 : ℝ) * (∑ l : Fin n, K r i l * K r l x) * φ x r -
            K r i x * ((1 / 2 : ℝ) * ∑ l : Fin n, K r x l * φ l r)) - K r i x * φ x r := by
        simp only [gX, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
          Matrix.mulVec, dotProduct]; ring
      have hL (j : Fin n) : (1 / 2 : ℝ) * (∑ l : Fin n, K r i l * K r l j) * φ j r =
          ∑ l : Fin n, (1 / 2 : ℝ) * K r i l * K r l j * φ j r := by
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring
      have hR (j : Fin n) : K r i j * ((1 / 2 : ℝ) * ∑ l : Fin n, K r j l * φ l r) =
          ∑ l : Fin n, (1 / 2 : ℝ) * K r i j * K r j l * φ l r := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
      have hcancel : (∑ j : Fin n, (1 / 2 : ℝ) * (∑ l : Fin n, K r i l * K r l j) * φ j r) =
          ∑ j : Fin n, K r i j * ((1 / 2 : ℝ) * ∑ l : Fin n, K r j l * φ l r) := by
        rw [Finset.sum_congr rfl fun j _ ↦ hL j, Finset.sum_congr rfl fun j _ ↦ hR j,
          Finset.sum_comm]
      rw [Finset.sum_congr rfl fun x _ ↦ h1 x, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        hcancel, sub_self, zero_sub, neg_neg]
    have hY_le_T : ∀ s ≤ T, (Y s ω).ofLp i = (Y 0 ω).ofLp i +
        ∫ u in Set.Ioc 0 s, (-hamGradX ex1H u (X u ω) (Y u ω) 0).ofLp i ∂nnvolume := fun s hs ↦ by
      have hcont_Y : ContinuousOn (fun r : ℝ ↦ -∑ j : Fin n, K r i j * φ j r) (Set.Icc 0 (s : ℝ)) :=
        (continuousOn_finsetSum Finset.univ fun j _ ↦
          ((hK_Icc i j).mono (Set.Icc_subset_Icc_right hs)).mul (hφ_cont j).continuousOn).neg
      have hint_Y : IntervalIntegrable (fun r : ℝ ↦ ∑ j : Fin n, K r i j * φ j r) volume 0 s :=
        ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le s.coe_nonneg]
          exact continuousOn_finsetSum Finset.univ fun j _ ↦
            ((hK_Icc i j).mono (Set.Icc_subset_Icc_right hs)).mul (hφ_cont j).continuousOn)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le s.coe_nonneg hcont_Y
        (fun r hr ↦ hY_deriv r ⟨hr.1, hr.2.trans_le hs⟩) hint_Y
      have h0 : (Y 0 ω).ofLp i = -∑ j : Fin n, K 0 i j * φ j 0 := by simp [hY_apply i, φ]
      have hs' : (Y s ω).ofLp i = -∑ j : Fin n, K (s : ℝ) i j * φ j (s : ℝ) := by
        simp [hY_apply i, φ, min_eq_left (NNReal.coe_le_coe.mpr hs)]
      rw [hs', h0, eq_add_of_sub_eq hftc.symm, add_comm]; congr 1
      rw [setIntegral_Ioc_nnreal_eq_interval]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le s.coe_nonneg] at hu
      simp only [Pi.neg_apply, WithLp.ofLp_neg, hamGradX_ex1H, hY_apply i, φ,
        Real.coe_toNNReal u hu.1, neg_mul]
      rw [min_eq_left (hu.2.trans (NNReal.coe_le_coe.mpr hs)), Finset.sum_neg_distrib, neg_neg]
    by_cases htT : t ≤ T
    · rw [hY_le_T t htT]; congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by simp [hu.2.trans htT]
    · have hTt : T ≤ t := le_of_not_ge htT
      have hYT : (Y t ω).ofLp i = (Y T ω).ofLp i := by
        rw [hY_apply i t, hY_apply i T, min_eq_right (NNReal.coe_le_coe.mpr hTt), min_self]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hωp j t, hωp j T, setIntegral_Ioc_ite_le_const hTt (hωXi j t)]
        congr 2; exact setIntegral_congr_fun measurableSet_Ioc fun u (hu : u ∈ Set.Ioc 0 T) ↦ by
          simp [fX, hu.2]
      have hYi' : IntegrableOn (fun s ↦ if s ≤ T then
          (-hamGradX ex1H s (X s ω) (Y s ω) 0).ofLp i else 0) (Set.Ioc 0 t) nnvolume := by
        simpa only [apply_ite (fun z : State n ↦ z.ofLp i), Pi.zero_apply, WithLp.ofLp_zero] using
          hωYi t
      rw [hYT, hY_le_T T le_rfl]; congr 1
      simpa only [apply_ite (fun z : State n ↦ z.ofLp i), Pi.zero_apply, WithLp.ofLp_zero] using
        (setIntegral_Ioc_ite_le_const hTt hYi').symm
  rw [isHamiltonianSolution_iff]
  have hdX : (fun t ω ↦ if t ≤ T then hamGradY ex1H t (X t ω) (Y t ω)
      ((0 : ℝ≥0 → Ω → MatrixSpace n 1) t ω) else 0) = fun t ω ↦ if t ≤ T then
      X t ω - (1 / 2 : ℝ) • WithLp.toLp 2 (K (t : ℝ) *ᵥ (X t ω).ofLp) else 0 := by
    ext t ω; split_ifs with ht
    · simp [hamGradY_ex1H, Y, min_eq_left (NNReal.coe_le_coe.mpr ht), sub_eq_add_neg]
    · rfl
  have hbX : (fun j t ω ↦ if t ≤ T then matrixCol (hamGradZ ex1H t (X t ω) (Y t ω)
      ((0 : ℝ≥0 → Ω → MatrixSpace n 1) t ω)) j else 0) = 0 := by
    ext j t ω; split_ifs <;> simp [hamGradZ_ex1H]
  refine ⟨by rw [hdX, hbX]; exact hX, hY_ito, Filter.Eventually.of_forall fun ω ↦ ?_, fun i j ↦ ?_⟩
  · dsimp only; rw [phiGrad_ex1Phi_of_isSymm hQ]; simp [hK_T]
  · simp only [Pi.zero_apply, WithLp.ofLp_zero]
    exact brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩

/-- Explicit scalar solution $K_t = k(t) I_n$ with $k(t) = \frac{4}{1 + 3 e^{2(t - T)}}$ solving
the Example 1 Riccati ODE on $[0, T]$ for $Q = I_n$. -/
theorem exists_riccatiSolution_ex1_id (n : ℕ) (T : ℝ≥0) :
    ∃ K : ℝ → Matrix (Fin n) (Fin n) ℝ, K (T : ℝ) = 1 ∧ (∀ t : ℝ, (K t).IsSymm) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ i j : Fin n,
        HasDerivAt (fun s ↦ K s i j) (((1 / 2 : ℝ) • (K t * K t) - (2 : ℝ) • K t) i j) t) ∧
      ∃ k : ℝ → ℝ, (∀ t, K t = k t • (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
        k 0 = 4 / (1 + 3 * Real.exp (-2 * (T : ℝ))) := by
  let k : ℝ → ℝ := fun t ↦ 4 / (1 + 3 * Real.exp (2 * (t - (T : ℝ))))
  let K : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ k t • 1
  have hden_pos (t : ℝ) : 0 < 1 + 3 * Real.exp (2 * (t - (T : ℝ))) := by
    linarith [Real.exp_pos (2 * (t - (T : ℝ)))]
  have hk_deriv (t : ℝ) : HasDerivAt k ((1 / 2 : ℝ) * k t ^ 2 - 2 * k t) t := by
    have harg : HasDerivAt (fun s : ℝ ↦ 2 * (s - (T : ℝ))) 2 t := by
      simpa using ((hasDerivAt_id t).sub_const (T : ℝ)).const_mul 2
    have hexp : HasDerivAt (fun s : ℝ ↦ 1 + 3 * Real.exp (2 * (s - (T : ℝ))))
        (6 * Real.exp (2 * (t - (T : ℝ)))) t := by
      simpa [mul_assoc] using ((harg.exp).const_mul 3).const_add 1 |>.congr_deriv (by ring)
    refine ((hasDerivAt_const t (4 : ℝ)).div hexp (hden_pos t).ne').congr_deriv ?_
    have hne := (hden_pos t).ne'; dsimp only [k]; field_simp; ring
  refine ⟨K, ?_, fun t ↦ Matrix.isSymm_one.smul (k t), fun t _ i j ↦ ?_, k, fun _ ↦ rfl, ?_⟩
  · have hkT : k (T : ℝ) = 1 := by simp [k]; norm_num
    simp [K, hkT]
  · by_cases hij : i = j
    · subst hij; simpa [K, Matrix.mul_smul, Matrix.smul_mul, sq] using hk_deriv t
    · simpa [K, hij] using hasDerivAt_const t (0 : ℝ)
  · simp [k]

/-- Parametrized benchmark terminal matrix $Q(\lambda)$ with $1$ on diagonal and $\lambda$
off-diagonal. -/
def ex1BenchmarkMatrix (n : ℕ) (lam : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else lam

theorem ex1BenchmarkMatrix_def (n : ℕ) (lam : ℝ) :
    ex1BenchmarkMatrix n lam = Matrix.of fun i j ↦ if i = j then 1 else lam := by rfl

@[simp] theorem ex1BenchmarkMatrix_apply (n : ℕ) (lam : ℝ) (i j : Fin n) :
    ex1BenchmarkMatrix n lam i j = if i = j then 1 else lam := by rfl

/-- Symmetry of `ex1BenchmarkMatrix n lam`. -/
theorem isSymm_ex1BenchmarkMatrix (n : ℕ) (lam : ℝ) : (ex1BenchmarkMatrix n lam).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [eq_comm]

private lemma ex1BenchmarkMatrix_quad_form (n : ℕ) (lam : ℝ) (x : Fin n →₀ ℝ) :
    (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * ex1BenchmarkMatrix n lam i j * xj) =
      (1 - lam) * (∑ i : Fin n, x i ^ 2) + lam * (∑ i : Fin n, x i) ^ 2 := by
  have h1 : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * ex1BenchmarkMatrix n lam i j * xj) =
      ∑ i : Fin n, ∑ j : Fin n, x i * (if i = j then (1 : ℝ) else lam) * x j := by
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _)] <;> simp [star_trivial]
    · intro i _; simp
  rw [h1, show (∑ i : Fin n, ∑ j : Fin n, x i * (if i = j then (1 : ℝ) else lam) * x j) =
      ∑ i : Fin n, ∑ j : Fin n, ((if i = j then (1 - lam) * (x i * x j) else 0) +
        lam * (x i * x j)) from Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring]
  simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.mul_sum, sq, Finset.sum_mul]

/-- Positive definiteness of `ex1BenchmarkMatrix n lam` for $0 \le \lambda < 1$. -/
theorem posDef_ex1BenchmarkMatrix {n : ℕ} {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    (ex1BenchmarkMatrix n lam).PosDef := by
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_ex1BenchmarkMatrix n lam), fun x hx ↦ ?_⟩
  rw [ex1BenchmarkMatrix_quad_form]
  obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ 0 := by
    by_contra hno; push Not at hno; exact hx (Finsupp.ext hno)
  have hsq_pos : 0 < ∑ j : Fin n, x j ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hlam_pos : 0 < 1 - lam := sub_pos.mpr h1
  nlinarith [sq_nonneg (∑ j : Fin n, x j)]

/-- Positive semidefiniteness of `ex1BenchmarkMatrix n lam` for $0 \le \lambda \le 1$. -/
theorem posSemidef_ex1BenchmarkMatrix {n : ℕ} {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (ex1BenchmarkMatrix n lam).PosSemidef := by
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_ex1BenchmarkMatrix n lam), fun x ↦ ?_⟩
  rw [ex1BenchmarkMatrix_quad_form]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg h0 (sq_nonneg _))

end Example1

/-! ### 3. Example 2: Nonlinear Hadamard Trigonometric System -/
section Example2

/-- Coordinatewise cosine vector $\cos x$. -/
def ex2CosVec {n : ℕ} (x : State n) : State n := WithLp.toLp 2 fun i : Fin n ↦ Real.cos (x.ofLp i)
@[simp] theorem ex2CosVec_ofLp {n : ℕ} (x : State n) (i : Fin n) :
    (ex2CosVec x).ofLp i = Real.cos (x.ofLp i) := by rfl

/-- Coordinatewise sine vector $\sin x$. -/
def ex2SinVec {n : ℕ} (x : State n) : State n := WithLp.toLp 2 fun i : Fin n ↦ Real.sin (x.ofLp i)
@[simp] theorem ex2SinVec_ofLp {n : ℕ} (x : State n) (i : Fin n) :
    (ex2SinVec x).ofLp i = Real.sin (x.ofLp i) := by rfl

/-- Constant ones vector $(1, \dots, 1) \in \mathbb{R}^n$. -/
def ex2OneVec (n : ℕ) : State n := WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ)
@[simp] theorem ex2OneVec_ofLp (n : ℕ) (i : Fin n) : (ex2OneVec n).ofLp i = 1 := by rfl

/-- Example 2 terminal cost $\Phi(x) = \frac{1}{2}\|x\|^2$. -/
def ex2Phi {n : ℕ} (x : State n) : ℝ := (1 / 2 : ℝ) * ‖x‖ ^ 2
theorem ex2Phi_def {n : ℕ} : (ex2Phi : State n → ℝ) = fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

/-- Exact gradient of `ex2Phi`: $\Phi_x(x) = x$. -/
theorem phiGrad_ex2Phi {n : ℕ} (x : State n) : phiGrad ex2Phi x = x := by
  rw [phiGrad_apply, ex2Phi_def]; simpa [one_div] using TauCeti.gradient_mul_norm_sq_add (1 : ℝ) 0 x

/-- Example 2 Hadamard vector Hamiltonian. -/
def ex2HVec {n : ℕ} (x y z : State n) : ℝ :=
  (1 / 2 : ℝ) * ⟪y, hadamardProd y (hadamardProd (ex2CosVec x) (ex2CosVec x))⟫_ℝ +
    (1 / 2 : ℝ) * ⟪z, hadamardProd z (hadamardProd (ex2SinVec x) (ex2SinVec x))⟫_ℝ +
    ⟪y, ex2CosVec x⟫_ℝ + ⟪z, ex2SinVec x⟫_ℝ - (1 / 2 : ℝ) * ‖x‖ ^ 2

theorem ex2HVec_def {n : ℕ} : (ex2HVec : State n → State n → State n → ℝ) = fun x y z ↦
    (1 / 2 : ℝ) * ⟪y, hadamardProd y (hadamardProd (ex2CosVec x) (ex2CosVec x))⟫_ℝ +
      (1 / 2 : ℝ) * ⟪z, hadamardProd z (hadamardProd (ex2SinVec x) (ex2SinVec x))⟫_ℝ +
      ⟪y, ex2CosVec x⟫_ℝ + ⟪z, ex2SinVec x⟫_ℝ - (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

theorem ex2HVec_apply {n : ℕ} (x y z : State n) : ex2HVec x y z =
    (1 / 2 : ℝ) * ⟪y, hadamardProd y (hadamardProd (ex2CosVec x) (ex2CosVec x))⟫_ℝ +
      (1 / 2 : ℝ) * ⟪z, hadamardProd z (hadamardProd (ex2SinVec x) (ex2SinVec x))⟫_ℝ +
      ⟪y, ex2CosVec x⟫_ℝ + ⟪z, ex2SinVec x⟫_ℝ - (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

/-- Canonical `PhaseSpace n n` extension of `ex2HVec`. -/
def ex2H {n : ℕ} (_t : ℝ≥0) (w : PhaseSpace n n) : ℝ :=
  ex2HVec (phaseX w) (phaseY w) (diagVec (phaseZ w)) +
    (1 / 2 : ℝ) * ‖phaseZ w - diagMatrix (diagVec (phaseZ w))‖ ^ 2

theorem ex2H_def {n : ℕ} (t : ℝ≥0) : ex2H (n := n) t = fun w ↦
    ex2HVec (phaseX w) (phaseY w) (diagVec (phaseZ w)) +
      (1 / 2 : ℝ) * ‖phaseZ w - diagMatrix (diagVec (phaseZ w))‖ ^ 2 := by rfl

@[simp] theorem ex2H_mkPhase_diagMatrix {n : ℕ} (t : ℝ≥0) (x y z : State n) :
    ex2H t (mkPhase x y (diagMatrix z)) = ex2HVec x y z := by simp [ex2H]

private lemma ex2H_mkPhase_sum {n : ℕ} (t : ℝ≥0) (x y : State n) (z : MatrixSpace n n) :
    ex2H t (mkPhase x y z) =
      (∑ i : Fin n, ((1 / 2 : ℝ) * (y.ofLp i * Real.cos (x.ofLp i)) ^ 2 +
        y.ofLp i * Real.cos (x.ofLp i) + (1 / 2 : ℝ) * (z.ofLp (i, i) * Real.sin (x.ofLp i)) ^ 2 +
        z.ofLp (i, i) * Real.sin (x.ofLp i) - (1 / 2 : ℝ) * (x.ofLp i) ^ 2)) +
      (1 / 2 : ℝ) * ∑ p : Fin n × Fin n, if p.1 = p.2 then 0 else z.ofLp p ^ 2 := by
  rw [ex2H, phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase, ex2HVec]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hadamardProd_ofLp,
    ex2CosVec_ofLp, ex2SinVec_ofLp, diagVec_ofLp, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
    sq_abs, PiLp.sub_apply, diagMatrix_ofLp]
  rw [show (∑ p : Fin n × Fin n, (z.ofLp p - if p.1 = p.2 then z.ofLp (p.1, p.1) else 0) ^ 2) =
      ∑ p : Fin n × Fin n, if p.1 = p.2 then 0 else z.ofLp p ^ 2 from
    Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ by by_cases h : i = j <;> simp [h]]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Regularity: `ex2H t` is $C^2$ on `PhaseSpace n n`. -/
theorem contDiff_ex2H (n : ℕ) (t : ℝ≥0) : ContDiff ℝ 2 (ex2H (n := n) t) := by
  have heq : ex2H (n := n) t = fun w ↦
      (∑ i : Fin n, ((1 / 2 : ℝ) * ((phaseY w).ofLp i * Real.cos ((phaseX w).ofLp i)) ^ 2 +
        (phaseY w).ofLp i * Real.cos ((phaseX w).ofLp i) +
        (1 / 2 : ℝ) * ((phaseZ w).ofLp (i, i) * Real.sin ((phaseX w).ofLp i)) ^ 2 +
        (phaseZ w).ofLp (i, i) * Real.sin ((phaseX w).ofLp i) -
        (1 / 2 : ℝ) * ((phaseX w).ofLp i) ^ 2)) +
      (1 / 2 : ℝ) * ‖phaseZ w - diagMatrix (diagVec (phaseZ w))‖ ^ 2 := by
    ext w; conv_lhs => rw [← mkPhase_eta w, ex2H_mkPhase_sum]
    rw [EuclideanSpace.norm_sq_eq]; congr 2
    exact Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ by by_cases h : i = j <;> simp [h, Real.norm_eq_abs]
  rw [heq]
  have hx (i : Fin n) : ContDiff ℝ 2 fun w : PhaseSpace n n ↦ (phaseX w).ofLp i :=
    (cd_coord i).comp cd_phaseX
  have hy (i : Fin n) : ContDiff ℝ 2 fun w : PhaseSpace n n ↦ (phaseY w).ofLp i :=
    (cd_coord i).comp cd_phaseY
  have hz (i : Fin n) : ContDiff ℝ 2 fun w : PhaseSpace n n ↦ (phaseZ w).ofLp (i, i) :=
    (cd_coord (i, i)).comp cd_phaseZ
  refine (ContDiff.sum fun i _ ↦ ?_).add (contDiff_const.mul ((contDiff_norm_sq ℝ).comp
    (cd_phaseZ.sub (cd_diagMatrix.comp (cd_diagVec.comp cd_phaseZ)))))
  have hc := Real.contDiff_cos.comp (hx i); have hs := Real.contDiff_sin.comp (hx i)
  exact ((((contDiff_const.mul (((hy i).mul hc).pow 2)).add ((hy i).mul hc)).add
    (contDiff_const.mul (((hz i).mul hs).pow 2))).add ((hz i).mul hs)).sub
    (contDiff_const.mul ((hx i).pow 2))

/-- Exact $x$-partial gradient of `ex2H`. -/
theorem hamGradX_ex2H {n : ℕ} (t : ℝ≥0) (x y : State n) (z : MatrixSpace n n) :
    hamGradX ex2H t x y z = WithLp.toLp 2 fun i : Fin n ↦
      -y.ofLp i * Real.sin (x.ofLp i) * (y.ofLp i * Real.cos (x.ofLp i) + 1) +
        z.ofLp (i, i) * Real.cos (x.ofLp i) * (z.ofLp (i, i) * Real.sin (x.ofLp i) + 1) -
        x.ofLp i := by
  rw [hamGradX_apply, show (fun x' ↦ ex2H t (mkPhase x' y z)) = fun x' ↦
      (∑ i : Fin n, ((1 / 2 : ℝ) * (y.ofLp i * Real.cos (x'.ofLp i)) ^ 2 +
        y.ofLp i * Real.cos (x'.ofLp i) + (1 / 2 : ℝ) * (z.ofLp (i, i) * Real.sin (x'.ofLp i)) ^ 2
        + z.ofLp (i, i) * Real.sin (x'.ofLp i) - (1 / 2 : ℝ) * (x'.ofLp i) ^ 2)) +
      (1 / 2 : ℝ) * ∑ p : Fin n × Fin n, if p.1 = p.2 then 0 else z.ofLp p ^ 2 from
    funext fun x' ↦ ex2H_mkPhase_sum t x' y z, gradient_add_const]
  refine gradient_sum_coord (fun i r ↦ (1 / 2 : ℝ) * (y.ofLp i * Real.cos r) ^ 2 +
      y.ofLp i * Real.cos r + (1 / 2 : ℝ) * (z.ofLp (i, i) * Real.sin r) ^ 2 +
      z.ofLp (i, i) * Real.sin r - (1 / 2 : ℝ) * r ^ 2) x _ fun i ↦ ?_
  have hc := (Real.hasDerivAt_cos (x.ofLp i)).const_mul (y.ofLp i)
  have hs := (Real.hasDerivAt_sin (x.ofLp i)).const_mul (z.ofLp (i, i))
  have hx2 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) (x.ofLp i) (x.ofLp i) := by
    simpa using ((hasDerivAt_pow 2 (x.ofLp i)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  exact ((((((hc.pow 2).const_mul (1 / 2 : ℝ)).add hc).add
    ((hs.pow 2).const_mul (1 / 2 : ℝ))).add hs).sub hx2).congr_deriv (by ring)

/-- Exact $y$-partial gradient of `ex2H`: $\cos x \circ (y \circ \cos x + 1)$. -/
theorem hamGradY_ex2H {n : ℕ} (t : ℝ≥0) (x y : State n) (z : MatrixSpace n n) :
    hamGradY ex2H t x y z =
      hadamardProd (ex2CosVec x) (hadamardProd y (ex2CosVec x) + ex2OneVec n) := by
  rw [hamGradY_apply, show (fun y' ↦ ex2H t (mkPhase x y' z)) = fun y' ↦
      (∑ i : Fin n, ((1 / 2 : ℝ) * (y'.ofLp i * Real.cos (x.ofLp i)) ^ 2 +
        y'.ofLp i * Real.cos (x.ofLp i))) +
      ((∑ i : Fin n, ((1 / 2 : ℝ) * (z.ofLp (i, i) * Real.sin (x.ofLp i)) ^ 2 +
        z.ofLp (i, i) * Real.sin (x.ofLp i) - (1 / 2 : ℝ) * (x.ofLp i) ^ 2)) +
      (1 / 2 : ℝ) * ∑ p : Fin n × Fin n, if p.1 = p.2 then 0 else z.ofLp p ^ 2) from by
    ext y'; rw [ex2H_mkPhase_sum]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring,
    gradient_add_const]
  refine (gradient_sum_coord (fun i r ↦ (1 / 2 : ℝ) * (r * Real.cos (x.ofLp i)) ^ 2 +
      r * Real.cos (x.ofLp i)) y
      (fun i ↦ Real.cos (x.ofLp i) * (y.ofLp i * Real.cos (x.ofLp i) + 1)) fun i ↦ ?_).trans
    (by ext i; simp)
  have h1 : HasDerivAt (fun r : ℝ ↦ r * Real.cos (x.ofLp i)) (Real.cos (x.ofLp i)) (y.ofLp i) := by
    simpa using (hasDerivAt_id (y.ofLp i)).mul_const (Real.cos (x.ofLp i))
  exact (((h1.pow 2).const_mul (1 / 2 : ℝ)).add h1).congr_deriv (by ring)

/-- Exact $z$-partial gradient of `ex2H` on `MatrixSpace n n`. -/
theorem hamGradZ_ex2H {n : ℕ} (t : ℝ≥0) (x y : State n) (z : MatrixSpace n n) :
    hamGradZ ex2H t x y z =
      diagMatrix (hadamardProd (ex2SinVec x) (hadamardProd (diagVec z) (ex2SinVec x) + ex2OneVec n))
      + (z - diagMatrix (diagVec z)) := by
  rw [hamGradZ_apply]
  have heq : (fun z' ↦ ex2H t (mkPhase x y z')) = fun z' ↦
      (∑ p : Fin n × Fin n, if p.1 = p.2 then
        (1 / 2 : ℝ) * (z'.ofLp p * Real.sin (x.ofLp p.1)) ^ 2 + z'.ofLp p * Real.sin (x.ofLp p.1)
        else (1 / 2 : ℝ) * z'.ofLp p ^ 2) +
      ∑ i : Fin n, ((1 / 2 : ℝ) * (y.ofLp i * Real.cos (x.ofLp i)) ^ 2 +
        y.ofLp i * Real.cos (x.ofLp i) - (1 / 2 : ℝ) * (x.ofLp i) ^ 2) := by
    ext z'; rw [ex2H_mkPhase_sum]
    have hsplit : (∑ p : Fin n × Fin n, if p.1 = p.2 then
        (1 / 2 : ℝ) * (z'.ofLp p * Real.sin (x.ofLp p.1)) ^ 2 + z'.ofLp p * Real.sin (x.ofLp p.1)
        else (1 / 2 : ℝ) * z'.ofLp p ^ 2) =
        (∑ i : Fin n, ((1 / 2 : ℝ) * (z'.ofLp (i, i) * Real.sin (x.ofLp i)) ^ 2 +
          z'.ofLp (i, i) * Real.sin (x.ofLp i))) +
        (1 / 2 : ℝ) * ∑ p : Fin n × Fin n, if p.1 = p.2 then 0 else z'.ofLp p ^ 2 := by
      rw [Finset.mul_sum, Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (1 / 2 : ℝ) * (z'.ofLp (i, i) * Real.sin (x.ofLp i)) ^ 2 +
          z'.ofLp (i, i) * Real.sin (x.ofLp i) = ∑ j : Fin n, if i = j then
          (1 / 2 : ℝ) * (z'.ofLp (i, j) * Real.sin (x.ofLp i)) ^ 2 +
          z'.ofLp (i, j) * Real.sin (x.ofLp i) else 0 by simp, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : i = j <;> simp [h]
    rw [hsplit]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  rw [heq, gradient_add_const]
  refine (gradient_sum_coord (fun p r ↦ if p.1 = p.2 then
      (1 / 2 : ℝ) * (r * Real.sin (x.ofLp p.1)) ^ 2 + r * Real.sin (x.ofLp p.1)
      else (1 / 2 : ℝ) * r ^ 2) z
      (fun p ↦ if p.1 = p.2 then Real.sin (x.ofLp p.1) * (z.ofLp p * Real.sin (x.ofLp p.1) + 1)
      else z.ofLp p) fun p ↦ ?_).trans
    (by ext ⟨i, j⟩; by_cases h : i = j <;> simp [h])
  by_cases h : p.1 = p.2
  · simp only [h, ite_true]
    have h1 : HasDerivAt (fun r : ℝ ↦ r * Real.sin (x.ofLp p.2)) (Real.sin (x.ofLp p.2))
        (z.ofLp p) := by simpa using (hasDerivAt_id (z.ofLp p)).mul_const (Real.sin (x.ofLp p.2))
    exact (((h1.pow 2).const_mul (1 / 2 : ℝ)).add h1).congr_deriv (by ring)
  · simp only [h, ite_false]
    simpa using ((hasDerivAt_pow 2 (z.ofLp p)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)

/-- Diagonal specialization of `hamGradZ_ex2H`. -/
theorem hamGradZ_ex2H_diagMatrix {n : ℕ} (t : ℝ≥0) (x y z : State n) :
    hamGradZ ex2H t x y (diagMatrix z) =
      diagMatrix (hadamardProd (ex2SinVec x) (hadamardProd z (ex2SinVec x) + ex2OneVec n)) := by
  rw [hamGradZ_ex2H, diagVec_diagMatrix, sub_self, add_zero]

/-- Under $\cos x_i \ne 0$ and $\sin x_i \ne 0$, every dual fiber of `ex2H` is strongly monotone,
hence locally uniformly convex and superlinear. -/
theorem isLocallyUniformlyConvex_and_isSuperlinear_ex2H {n : ℕ} (t : ℝ≥0) {x : State n}
    (hx : ∀ i : Fin n, Real.cos (x.ofLp i) ≠ 0 ∧ Real.sin (x.ofLp i) ≠ 0) :
    Dynamics.IsLocallyUniformlyConvex (fun yz : DualSpace n n ↦ ex2H t (WithLp.toLp 2 (x, yz))) ∧
      Dynamics.IsSuperlinear (fun yz : DualSpace n n ↦ ex2H t (WithLp.toLp 2 (x, yz))) := by
  let β : ℝ := if h : n = 0 then 1 else
    min 1 (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero h⟩⟩)
      fun i : Fin n ↦ min (Real.cos (x.ofLp i) ^ 2) (Real.sin (x.ofLp i) ^ 2))
  have hβ_pos : 0 < β := by
    by_cases hn : n = 0
    · simp [β, hn]
    · simp only [β, hn, ↓reduceDIte, lt_min_iff, zero_lt_one, Finset.lt_inf'_iff,
        Finset.mem_univ, true_and, true_implies]
      exact fun i ↦ ⟨sq_pos_of_ne_zero (hx i).1, sq_pos_of_ne_zero (hx i).2⟩
  have hβ_le_one : β ≤ 1 := by by_cases hn : n = 0 <;> simp [β, hn]
  have hβ_cos (i : Fin n) : β ≤ Real.cos (x.ofLp i) ^ 2 := by
    simp only [β, (Fin.pos i).ne', ↓reduceDIte]
    exact (min_le_right _ _).trans ((Finset.inf'_le _ (Finset.mem_univ i)).trans (min_le_left _ _))
  have hβ_sin (i : Fin n) : β ≤ Real.sin (x.ofLp i) ^ 2 := by
    simp only [β, (Fin.pos i).ne', ↓reduceDIte]
    exact (min_le_right _ _).trans ((Finset.inf'_le _ (Finset.mem_univ i)).trans (min_le_right _ _))
  refine fiber_luc_superlinear (contDiff_ex2H n t) x β hβ_pos fun y₁ y₂ z₁ z₂ ↦ ?_
  rw [hamGradY_ex2H, hamGradY_ex2H, hamGradZ_ex2H, hamGradZ_ex2H, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, PiLp.inner_apply, PiLp.inner_apply,
    Fintype.sum_prod_type, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hY : (∑ i : Fin n, β * ‖(y₁ - y₂).ofLp i‖ ^ 2) ≤ ∑ i : Fin n, ⟪(hadamardProd (ex2CosVec x)
      (hadamardProd y₁ (ex2CosVec x) + ex2OneVec n) - hadamardProd (ex2CosVec x)
      (hadamardProd y₂ (ex2CosVec x) + ex2OneVec n)).ofLp i, (y₁ - y₂).ofLp i⟫_ℝ :=
    Finset.sum_le_sum fun i _ ↦ by
      simp only [PiLp.sub_apply, hadamardProd_ofLp, ex2CosVec_ofLp, PiLp.add_apply, ex2OneVec_ofLp,
        RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
      rw [show (y₁.ofLp i - y₂.ofLp i) * (Real.cos (x.ofLp i) * (y₁.ofLp i * Real.cos (x.ofLp i) +
        1) - Real.cos (x.ofLp i) * (y₂.ofLp i * Real.cos (x.ofLp i) + 1)) =
        Real.cos (x.ofLp i) ^ 2 * (y₁.ofLp i - y₂.ofLp i) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (hβ_cos i) (sq_nonneg _)
  have hZ : (∑ i : Fin n, β * ∑ j : Fin n, ‖(z₁ - z₂).ofLp (i, j)‖ ^ 2) ≤ ∑ i : Fin n, ∑ j : Fin n,
      ⟪((diagMatrix (hadamardProd (ex2SinVec x) (hadamardProd (diagVec z₁) (ex2SinVec x) +
        ex2OneVec n)) + (z₁ - diagMatrix (diagVec z₁))) - (diagMatrix (hadamardProd (ex2SinVec x)
        (hadamardProd (diagVec z₂) (ex2SinVec x) + ex2OneVec n)) +
        (z₂ - diagMatrix (diagVec z₂)))).ofLp (i, j), (z₁ - z₂).ofLp (i, j)⟫_ℝ :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      simp only [PiLp.sub_apply, PiLp.add_apply, diagMatrix_ofLp, hadamardProd_ofLp, ex2SinVec_ofLp,
        diagVec_ofLp, ex2OneVec_ofLp, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
      by_cases hij : i = j
      · subst hij; simp only [ite_true]
        rw [show (z₁.ofLp (i, i) - z₂.ofLp (i, i)) * (Real.sin (x.ofLp i) *
          (z₁.ofLp (i, i) * Real.sin (x.ofLp i) + 1) + (z₁.ofLp (i, i) - z₁.ofLp (i, i)) -
          (Real.sin (x.ofLp i) * (z₂.ofLp (i, i) * Real.sin (x.ofLp i) + 1) +
          (z₂.ofLp (i, i) - z₂.ofLp (i, i)))) =
          Real.sin (x.ofLp i) ^ 2 * (z₁.ofLp (i, i) - z₂.ofLp (i, i)) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (hβ_sin i) (sq_nonneg _)
      · simp only [hij, ite_false]
        rw [show (z₁.ofLp (i, j) - z₂.ofLp (i, j)) * ((0 + (z₁.ofLp (i, j) - 0)) -
          (0 + (z₂.ofLp (i, j) - 0))) = 1 * (z₁.ofLp (i, j) - z₂.ofLp (i, j)) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hβ_le_one (sq_nonneg _)
  linarith

/-- Controlled drift $\cos x \circ (u + 1)$ in Example 2. -/
def ex2CtrlDrift {n : ℕ} (x u : State n) : State n := hadamardProd (ex2CosVec x) (u + ex2OneVec n)
@[simp] theorem ex2CtrlDrift_ofLp {n : ℕ} (x u : State n) (i : Fin n) :
    (ex2CtrlDrift x u).ofLp i = Real.cos (x.ofLp i) * (u.ofLp i + 1) := by rfl

/-- Controlled diffusion $\mathrm{diag}(\sin x \circ (v + 1))$ in Example 2. -/
def ex2CtrlDiff {n : ℕ} (x v : State n) : MatrixSpace n n :=
  diagMatrix (hadamardProd (ex2SinVec x) (v + ex2OneVec n))
theorem ex2CtrlDiff_apply {n : ℕ} (x v : State n) :
    ex2CtrlDiff x v = diagMatrix (hadamardProd (ex2SinVec x) (v + ex2OneVec n)) := by rfl
@[simp] theorem ex2CtrlDiff_ofLp {n : ℕ} (x v : State n) (p : Fin n × Fin n) :
    (ex2CtrlDiff x v).ofLp p =
      if p.1 = p.2 then Real.sin (x.ofLp p.1) * (v.ofLp p.1 + 1) else 0 := by rfl

/-- Optimal dual vector $y^*(x, u)$ with entries $u_i / \cos x_i$. -/
def ex2OptY {n : ℕ} (x u : State n) : State n :=
  WithLp.toLp 2 fun i : Fin n ↦ u.ofLp i / Real.cos (x.ofLp i)
@[simp] theorem ex2OptY_ofLp {n : ℕ} (x u : State n) (i : Fin n) :
    (ex2OptY x u).ofLp i = u.ofLp i / Real.cos (x.ofLp i) := by rfl

/-- Optimal dual vector $z^*(x, v)$ with entries $v_i / \sin x_i$. -/
def ex2OptZ {n : ℕ} (x v : State n) : State n :=
  WithLp.toLp 2 fun i : Fin n ↦ v.ofLp i / Real.sin (x.ofLp i)
@[simp] theorem ex2OptZ_ofLp {n : ℕ} (x v : State n) (i : Fin n) :
    (ex2OptZ x v).ofLp i = v.ofLp i / Real.sin (x.ofLp i) := by rfl

/-- Unique global maximizer in `DualSpace n n` for the Example 2 Legendre problem. -/
theorem isMaxOn_ex2H_controlled {n : ℕ} (t : ℝ≥0) {x u : State n} (v : MatrixSpace n n)
    (hx : ∀ i : Fin n, Real.cos (x.ofLp i) ≠ 0 ∧ Real.sin (x.ofLp i) ≠ 0) :
    let uTgt := ex2CtrlDrift x u
    let vTgt := ex2CtrlDiff x (diagVec v) + (v - diagMatrix (diagVec v))
    let zOpt : MatrixSpace n n := diagMatrix (ex2OptZ x (diagVec v)) + (v - diagMatrix (diagVec v))
    IsMaxOn (fun yz : DualSpace n n ↦ dualPreFunc ex2H t x uTgt vTgt (dualY yz) (dualZ yz))
      Set.univ (mkDual (ex2OptY x u) zOpt) ∧
    ∀ p : DualSpace n n,
      IsMaxOn (fun yz : DualSpace n n ↦ dualPreFunc ex2H t x uTgt vTgt (dualY yz) (dualZ yz))
        Set.univ p → p = mkDual (ex2OptY x u) zOpt := by
  intro uTgt vTgt zOpt
  have hfib := isLocallyUniformlyConvex_and_isSuperlinear_ex2H t hx
  have hgrad : gradient (fun yz : DualSpace n n ↦ ex2H t (WithLp.toLp 2 (x, yz)))
      (mkDual (ex2OptY x u) zOpt) = mkDual uTgt vTgt := by
    have hsplit := hamGradYZ_mkDual (H := ex2H) (t := t) (x := x) (y := ex2OptY x u) (z := zOpt)
      (hfib.1.contDiff.differentiable (by norm_num) _)
    rw [hamGradYZ_apply, hamGradY_ex2H, hamGradZ_ex2H] at hsplit; rw [hsplit]; congr 1
    · ext i; have hc := (hx i).1
      simp only [uTgt, ex2CtrlDrift_ofLp, hadamardProd_ofLp, ex2CosVec_ofLp, PiLp.add_apply,
        ex2OneVec_ofLp, ex2OptY_ofLp]; field_simp
    · ext ⟨i, j⟩
      by_cases hij : i = j
      · subst hij; have hs := (hx i).2
        simp only [vTgt, ex2CtrlDiff_ofLp, zOpt, PiLp.add_apply, PiLp.sub_apply, diagMatrix_ofLp,
          diagVec_ofLp, hadamardProd_ofLp, ex2SinVec_ofLp, ex2OneVec_ofLp, ex2OptZ_ofLp, ite_true]
        field_simp; ring
      · simp [vTgt, zOpt, hij]
  simp_rw [dualPreFunc_eq_inner_sub]
  refine ⟨(Convex.isMaxOn_inner_sub_iff_gradient_eq hfib.1 _ _).mpr hgrad, fun p hp ↦
    Convex.unique_isMaxOn_inner_sub hfib.1 hp
      ((Convex.isMaxOn_inner_sub_iff_gradient_eq hfib.1 _ _).mpr hgrad)⟩

/-- Exact Legendre-Fenchel running cost for the Example 2 controlled state. -/
theorem legendreCost_ex2H_controlled {n : ℕ} (t : ℝ≥0) {x u v : State n}
    (hx : ∀ i : Fin n, Real.cos (x.ofLp i) ≠ 0 ∧ Real.sin (x.ofLp i) ≠ 0) :
    legendreCost ex2H t x (ex2CtrlDrift x u) (ex2CtrlDiff x v) =
      (1 / 2 : ℝ) * (‖x‖ ^ 2 + ‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hfib := isLocallyUniformlyConvex_and_isSuperlinear_ex2H t hx
  have hmax := (isMaxOn_ex2H_controlled (u := u) t (diagMatrix v) hx).1
  simp only [diagVec_diagMatrix, sub_self, add_zero] at hmax
  have hmax' : IsMaxOn (fun yz : DualSpace n n ↦ ⟪yz, mkDual (ex2CtrlDrift x u)
      (ex2CtrlDiff x v)⟫_ℝ - ex2H t (WithLp.toLp 2 (x, yz))) Set.univ
      (mkDual (ex2OptY x u) (diagMatrix (ex2OptZ x v))) := by
    simpa only [dualPreFunc_eq_inner_sub] using hmax
  have hgrad := (Convex.isMaxOn_inner_sub_iff_gradient_eq hfib.1 _ _).mp hmax'
  rw [legendreCost_apply, Convex.parametricFenchel_apply,
    Dynamics.fenchelDual_eq_of_gradient_eq hfib.1 hgrad]
  change ⟪mkDual (ex2OptY x u) (diagMatrix (ex2OptZ x v)),
      mkDual (ex2CtrlDrift x u) (ex2CtrlDiff x v)⟫_ℝ -
    ex2H t (WithLp.toLp 2 (x, mkDual (ex2OptY x u) (diagMatrix (ex2OptZ x v)))) = _
  rw [toLp_pair_eq_mkPhase, dualY_mkDual, dualZ_mkDual, ex2H_mkPhase_diagMatrix, inner_mkDual,
    ex2CtrlDiff, inner_diagMatrix_right, diagVec_diagMatrix, ex2HVec]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ex2OptY_ofLp, ex2OptZ_ofLp,
    ex2CtrlDrift_ofLp, hadamardProd_ofLp, ex2CosVec_ofLp, ex2SinVec_ofLp, PiLp.add_apply,
    ex2OneVec_ofLp, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  simp_rw [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc := (hx i).1; have hs := (hx i).2; field_simp; ring

/-- Controlled extended Hamiltonian for Example 2. -/
def ex2CtrlExtendedH {n : ℕ} (x u v y z : State n) : ℝ :=
  ⟪y, ex2CtrlDrift x u⟫_ℝ + ⟪z, hadamardProd (ex2SinVec x) (v + ex2OneVec n)⟫_ℝ -
    (1 / 2 : ℝ) * (‖x‖ ^ 2 + ‖u‖ ^ 2 + ‖v‖ ^ 2)

theorem ex2CtrlExtendedH_def {n : ℕ} :
    (ex2CtrlExtendedH : State n → State n → State n → State n → State n → ℝ) =
      fun x u v y z ↦ ⟪y, ex2CtrlDrift x u⟫_ℝ +
        ⟪z, hadamardProd (ex2SinVec x) (v + ex2OneVec n)⟫_ℝ -
        (1 / 2 : ℝ) * (‖x‖ ^ 2 + ‖u‖ ^ 2 + ‖v‖ ^ 2) := by rfl

theorem ex2CtrlExtendedH_apply {n : ℕ} (x u v y z : State n) :
    ex2CtrlExtendedH x u v y z = ⟪y, ex2CtrlDrift x u⟫_ℝ +
      ⟪z, hadamardProd (ex2SinVec x) (v + ex2OneVec n)⟫_ℝ -
      (1 / 2 : ℝ) * (‖x‖ ^ 2 + ‖u‖ ^ 2 + ‖v‖ ^ 2) := by rfl

/-- Exact envelope partial gradient $h_x$ at $(y^*, z^*) = (u / \cos x, v / \sin x)$. -/
theorem gradient_ex2CtrlExtendedH_x {n : ℕ} {x u v : State n}
    (hx : ∀ i : Fin n, Real.cos (x.ofLp i) ≠ 0 ∧ Real.sin (x.ofLp i) ≠ 0) :
    gradient (fun x' ↦ ex2CtrlExtendedH x' u v (ex2OptY x u) (ex2OptZ x v)) x =
      WithLp.toLp 2 fun i : Fin n ↦ -u.ofLp i * Real.tan (x.ofLp i) * (u.ofLp i + 1) +
        v.ofLp i * Real.cot (x.ofLp i) * (v.ofLp i + 1) - x.ofLp i := by
  have heq : (fun x' ↦ ex2CtrlExtendedH x' u v (ex2OptY x u) (ex2OptZ x v)) = fun x' ↦
      (∑ i : Fin n, ((ex2OptY x u).ofLp i * Real.cos (x'.ofLp i) * (u.ofLp i + 1) +
        (ex2OptZ x v).ofLp i * Real.sin (x'.ofLp i) * (v.ofLp i + 1) -
        (1 / 2 : ℝ) * (x'.ofLp i) ^ 2)) + -(1 / 2 : ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    ext x'
    have hsum : ⟪ex2OptY x u, ex2CtrlDrift x' u⟫_ℝ +
        ⟪ex2OptZ x v, hadamardProd (ex2SinVec x') (v + ex2OneVec n)⟫_ℝ -
        (1 / 2 : ℝ) * ‖x'‖ ^ 2 = ∑ i : Fin n, ((ex2OptY x u).ofLp i * Real.cos (x'.ofLp i) *
          (u.ofLp i + 1) + (ex2OptZ x v).ofLp i * Real.sin (x'.ofLp i) * (v.ofLp i + 1) -
          (1 / 2 : ℝ) * (x'.ofLp i) ^ 2) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ex2CtrlDrift_ofLp,
        hadamardProd_ofLp, ex2SinVec_ofLp, PiLp.add_apply, ex2OneVec_ofLp,
        EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    dsimp only [ex2CtrlExtendedH]
    rw [show ∀ a b c d e : ℝ, a + b - (1 / 2 : ℝ) * (c + d + e) =
        (a + b - (1 / 2 : ℝ) * c) + -(1 / 2 : ℝ) * (d + e) from fun _ _ _ _ _ ↦ by ring, hsum]
  rw [heq, gradient_add_const]
  refine (gradient_sum_coord (fun i r ↦ (ex2OptY x u).ofLp i * Real.cos r * (u.ofLp i + 1) +
      (ex2OptZ x v).ofLp i * Real.sin r * (v.ofLp i + 1) - (1 / 2 : ℝ) * r ^ 2) x
      (fun i ↦ (ex2OptY x u).ofLp i * (-Real.sin (x.ofLp i)) * (u.ofLp i + 1) +
        (ex2OptZ x v).ofLp i * Real.cos (x.ofLp i) * (v.ofLp i + 1) - x.ofLp i)
    fun i ↦ ?_).trans ?_
  · have hc := ((Real.hasDerivAt_cos (x.ofLp i)).const_mul ((ex2OptY x u).ofLp i)).mul_const
      (u.ofLp i + 1)
    have hs := ((Real.hasDerivAt_sin (x.ofLp i)).const_mul ((ex2OptZ x v).ofLp i)).mul_const
      (v.ofLp i + 1)
    have hx2 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) (x.ofLp i) (x.ofLp i) := by
      simpa using ((hasDerivAt_pow 2 (x.ofLp i)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    exact (hc.add hs).sub hx2
  · ext i; have hc := (hx i).1; have hs := (hx i).2
    simp only [ex2OptY_ofLp, ex2OptZ_ofLp, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]
    field_simp

/-- Sharpness of the non-degeneracy guard in Example 2: at $x = 0$, local uniform convexity
fails whenever $n \ge 1$. -/
theorem not_isLocallyUniformlyConvex_ex2H_zero {n : ℕ} (hn : 1 ≤ n) (t : ℝ≥0) :
    ¬ Dynamics.IsLocallyUniformlyConvex
      (fun yz : DualSpace n n ↦ ex2H t (WithLp.toLp 2 ((0 : State n), yz))) := by
  intro hluc
  have hsc := Convex.strictConvexOn_of_isLocallyUniformlyConvex hluc
  let q : DualSpace n n := mkDual 0 (diagMatrix (ex2OneVec n))
  have hq0 : q ≠ 0 := by
    intro h
    have h0 := congrArg (fun p : DualSpace n n ↦ (dualZ p).ofLp (⟨0, hn⟩, ⟨0, hn⟩)) h
    dsimp only [q] at h0; rw [dualZ_mkDual, ← mkDual_zero, dualZ_mkDual] at h0; simp at h0
  have hval (c : ℝ) : ex2H t (WithLp.toLp 2 ((0 : State n), c • q)) = 0 := by
    rw [toLp_pair_eq_mkPhase]
    have hq_smul : c • q = mkDual 0 (diagMatrix (c • ex2OneVec n)) := by
      simp only [q, ← mkDual_smul, smul_zero]; congr 1
      ext ⟨i, j⟩; by_cases hij : i = j <;> simp [hij]
    rw [hq_smul, dualY_mkDual, dualZ_mkDual, ex2H_mkPhase_diagMatrix, ex2HVec]
    simp [PiLp.inner_apply, hadamardProd_ofLp, ex2SinVec_ofLp, Real.sin_zero]
  have hlt := hsc.2 (Set.mem_univ (0 : DualSpace n n)) (Set.mem_univ q) hq0.symm
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h00 := hval 0; have h1 := hval 1; have hhalf := hval (1 / 2)
  simp only [zero_smul, one_smul, smul_zero, zero_add, smul_eq_mul] at h00 h1 hhalf hlt
  linarith

end Example2

/-! ### 4. Example 3: Log-Sum-Exp Hamiltonian System -/
section Example3

/-- Softmax vector $\bigl(\exp(y_i) / \sum_j \exp(y_j)\bigr)_{i=1}^n$ on `State n`. -/
def ex3Softmax {n : ℕ} (y : State n) : State n :=
  WithLp.toLp 2 fun i : Fin n ↦ Real.exp (y.ofLp i) / ∑ j : Fin n, Real.exp (y.ofLp j)

@[simp] theorem ex3Softmax_ofLp {n : ℕ} (y : State n) (i : Fin n) :
    (ex3Softmax y).ofLp i = Real.exp (y.ofLp i) / ∑ j : Fin n, Real.exp (y.ofLp j) := by rfl

/-- Example 3 Hamiltonian with log-sum-exp drift term. -/
def ex3H {n : ℕ} (_t : ℝ≥0) (w : PhaseSpace n n) : ℝ :=
  Real.log (∑ i : Fin n, Real.exp ((phaseY w).ofLp i)) + (1 / 2 : ℝ) * ‖phaseY w‖ ^ 2 +
    ‖phaseZ w‖ ^ 2 + ⟪phaseZ w, diagMatrix (phaseX w)⟫_ℝ + (1 / 5 : ℝ) * ‖phaseX w‖ ^ 2

theorem ex3H_def {n : ℕ} (t : ℝ≥0) : ex3H (n := n) t = fun w ↦
    Real.log (∑ i : Fin n, Real.exp ((phaseY w).ofLp i)) + (1 / 2 : ℝ) * ‖phaseY w‖ ^ 2 +
      ‖phaseZ w‖ ^ 2 + ⟪phaseZ w, diagMatrix (phaseX w)⟫_ℝ + (1 / 5 : ℝ) * ‖phaseX w‖ ^ 2 := by rfl

@[simp] theorem ex3H_mkPhase {n : ℕ} (t : ℝ≥0) (x y : State n) (z : MatrixSpace n n) :
    ex3H t (mkPhase x y z) = Real.log (∑ i : Fin n, Real.exp (y.ofLp i)) +
      (1 / 2 : ℝ) * ‖y‖ ^ 2 + ‖z‖ ^ 2 + ⟪z, diagMatrix x⟫_ℝ + (1 / 5 : ℝ) * ‖x‖ ^ 2 := by
  simp [ex3H]

/-- Example 3 terminal cost $\Phi(x) = \frac{1}{2}\|x\|^2$. -/
def ex3Phi {n : ℕ} (x : State n) : ℝ := (1 / 2 : ℝ) * ‖x‖ ^ 2

theorem ex3Phi_def {n : ℕ} : (ex3Phi : State n → ℝ) = fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

theorem ex3Phi_apply {n : ℕ} (x : State n) : ex3Phi x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

/-- Exact gradient of `ex3Phi`: $\Phi_x(x) = x$. -/
theorem phiGrad_ex3Phi {n : ℕ} (x : State n) : phiGrad ex3Phi x = x := by
  rw [phiGrad_apply]; change gradient (fun x : State n ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) x = x
  simpa [one_div] using TauCeti.gradient_mul_norm_sq_add (1 : ℝ) 0 x

private lemma sum_exp_pos_state {n : ℕ} [NeZero n] (y : State n) :
    0 < ∑ i : Fin n, Real.exp (y.ofLp i) :=
  Finset.sum_pos (fun i _ ↦ Real.exp_pos (y.ofLp i)) Finset.univ_nonempty

/-- Regularity: for $n \ge 1$, `ex3H t` is $C^2$ on `PhaseSpace n n`. -/
theorem contDiff_ex3H (n : ℕ) [NeZero n] (t : ℝ≥0) : ContDiff ℝ 2 (ex3H (n := n) t) := by
  rw [ex3H_def]
  have hsum : ContDiff ℝ 2 (fun w : PhaseSpace n n ↦ ∑ i : Fin n, Real.exp ((phaseY w).ofLp i)) :=
    ContDiff.sum fun i _ ↦ Real.contDiff_exp.comp ((cd_coord i).comp cd_phaseY)
  have hlog : ContDiff ℝ 2 (fun w : PhaseSpace n n ↦
      Real.log (∑ i : Fin n, Real.exp ((phaseY w).ofLp i))) :=
    hsum.log fun w ↦ (sum_exp_pos_state (phaseY w)).ne'
  exact (((hlog.add (contDiff_const.mul ((contDiff_norm_sq ℝ).comp cd_phaseY))).add
    ((contDiff_norm_sq ℝ).comp cd_phaseZ)).add
    (cd_phaseZ.inner ℝ (cd_diagMatrix.comp cd_phaseX))).add
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp cd_phaseX))

/-- Exact $x$-partial gradient of `ex3H`: $\frac{2}{5}x + \mathrm{diag}(z)$. -/
theorem hamGradX_ex3H {n : ℕ} (t : ℝ≥0) (x y : State n) (z : MatrixSpace n n) :
    hamGradX ex3H t x y z = (2 / 5 : ℝ) • x + diagVec z := by
  rw [hamGradX_apply, show (fun x' ↦ ex3H t (mkPhase x' y z)) = fun x' ↦
      ((2 / 5 : ℝ) / 2 * ‖x'‖ ^ 2 + (Real.log (∑ i : Fin n, Real.exp (y.ofLp i)) +
        (1 / 2 : ℝ) * ‖y‖ ^ 2 + ‖z‖ ^ 2)) + ⟪diagVec z, x'⟫_ℝ from by
    ext x'; rw [ex3H_mkPhase, inner_diagMatrix_right]; norm_num; ring]
  exact gradient_eq_of_add (TauCeti.hasGradientAt_mul_norm_sq_add (2 / 5) _ x)
    (hasGradientAt_iff_hasFDerivAt.mpr
      (InnerProductSpace.toDual ℝ (State n) (diagVec z)).hasFDerivAt)

/-- Exact $y$-partial gradient of `ex3H`: $\mathrm{softmax}(y) + y$. -/
theorem hamGradY_ex3H {n : ℕ} [NeZero n] (t : ℝ≥0) (x y : State n) (z : MatrixSpace n n) :
    hamGradY ex3H t x y z = ex3Softmax y + y := by
  rw [hamGradY_apply, show (fun y' ↦ ex3H t (mkPhase x y' z)) = fun y' ↦
      Real.log (∑ i : Fin n, Real.exp (y'.ofLp i)) + ((1 : ℝ) / 2 * ‖y'‖ ^ 2 +
        (‖z‖ ^ 2 + ⟪z, diagMatrix x⟫_ℝ + (1 / 5 : ℝ) * ‖x‖ ^ 2)) from by
    ext y'; rw [ex3H_mkPhase]; norm_num; ring]
  have hexp (i : Fin n) : HasFDerivAt (Real.exp ∘ coordCLM i)
      (Real.exp (y.ofLp i) • coordCLM i) y :=
    HasDerivAt.comp_hasFDerivAt y (Real.hasDerivAt_exp ((coordCLM i) y)) (coordCLM i).hasFDerivAt
  have hS : HasFDerivAt (fun y' : State n ↦ ∑ i : Fin n, Real.exp (y'.ofLp i))
      (∑ i : Fin n, Real.exp (y.ofLp i) • coordCLM i) y :=
    HasFDerivAt.fun_sum fun i _ ↦ hexp i
  have hlog : HasGradientAt (fun y' : State n ↦ Real.log (∑ i : Fin n, Real.exp (y'.ofLp i)))
      (ex3Softmax y) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((Real.hasDerivAt_log (sum_exp_pos_state y).ne').comp_hasFDerivAt y hS).congr_fderiv
      (ContinuousLinearMap.ext fun h ↦ ?_)
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      ex3Softmax_ofLp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (∑ x_1, Real.exp (y.ofLp x_1))⁻¹ * (Real.exp (y.ofLp i) * h.ofLp i) = _
    ring
  simpa only [one_smul] using
    gradient_eq_of_add hlog (TauCeti.hasGradientAt_mul_norm_sq_add 1 _ y)

/-- Exact $z$-partial gradient of `ex3H`: $2 z + \mathrm{diag}(x)$. -/
theorem hamGradZ_ex3H {n : ℕ} (t : ℝ≥0) (x y : State n) (z : MatrixSpace n n) :
    hamGradZ ex3H t x y z = (2 : ℝ) • z + diagMatrix x := by
  rw [hamGradZ_apply, show (fun z' ↦ ex3H t (mkPhase x y z')) = fun z' ↦
      ((2 : ℝ) / 2 * ‖z'‖ ^ 2 + (Real.log (∑ i : Fin n, Real.exp (y.ofLp i)) +
        (1 / 2 : ℝ) * ‖y‖ ^ 2 + (1 / 5 : ℝ) * ‖x‖ ^ 2)) + ⟪diagMatrix x, z'⟫_ℝ from by
    ext z'; rw [ex3H_mkPhase, real_inner_comm (x := z')]; norm_num; ring]
  exact gradient_eq_of_add (TauCeti.hasGradientAt_mul_norm_sq_add 2 _ z)
    (hasGradientAt_iff_hasFDerivAt.mpr
      (InnerProductSpace.toDual ℝ (MatrixSpace n n) (diagMatrix x)).hasFDerivAt)

/-- Monotonicity of `ex3Softmax`: $0 \le \langle \mathrm{softmax}(y) - \mathrm{softmax}(y'),
y - y'\rangle$. -/
theorem inner_ex3Softmax_sub_nonneg {n : ℕ} [NeZero n] (y y' : State n) :
    0 ≤ ⟪ex3Softmax y - ex3Softmax y', y - y'⟫_ℝ := by
  let S := ∑ j : Fin n, Real.exp (y.ofLp j); let S' := ∑ j : Fin n, Real.exp (y'.ofLp j)
  have hS : 0 < S := sum_exp_pos_state y; have hS' : 0 < S' := sum_exp_pos_state y'
  have hid : ⟪ex3Softmax y - ex3Softmax y', y - y'⟫_ℝ = ∑ i : Fin n,
      ((ex3Softmax y).ofLp i - (ex3Softmax y').ofLp i) *
        (Real.log ((ex3Softmax y).ofLp i) - Real.log ((ex3Softmax y').ofLp i)) := by
    rw [PiLp.inner_apply]; simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    have hterm (i : Fin n) : Real.log ((ex3Softmax y).ofLp i) - Real.log ((ex3Softmax y').ofLp i) =
        (y.ofLp i - y'.ofLp i) - (Real.log S - Real.log S') := by
      simp only [ex3Softmax_ofLp]
      rw [Real.log_div (Real.exp_ne_zero _) hS.ne', Real.log_div (Real.exp_ne_zero _) hS'.ne',
        Real.log_exp, Real.log_exp]; ring
    have hzero : (∑ i : Fin n, ((ex3Softmax y).ofLp i - (ex3Softmax y').ofLp i)) = 0 := by
      rw [Finset.sum_sub_distrib]; simp only [ex3Softmax_ofLp, ← Finset.sum_div]
      change S / S - S' / S' = 0; rw [div_self hS.ne', div_self hS'.ne', sub_self]
    simp_rw [mul_comm (y.ofLp _ - y'.ofLp _), hterm, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hzero, zero_mul, sub_zero]
  rw [hid]; refine Finset.sum_nonneg fun i _ ↦ ?_
  have hp : 0 < (ex3Softmax y).ofLp i := div_pos (Real.exp_pos _) hS
  have hq : 0 < (ex3Softmax y').ofLp i := div_pos (Real.exp_pos _) hS'
  rcases le_total ((ex3Softmax y').ofLp i) ((ex3Softmax y).ofLp i) with hle | hle
  · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (Real.log_le_log hq hle))
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr hle) (sub_nonpos.mpr (Real.log_le_log hp hle))

/-- Every $(y, z)$-fiber of `ex3H` is strongly monotone ($\beta = 1$), hence locally uniformly
convex and superlinear. -/
theorem isLocallyUniformlyConvex_and_isSuperlinear_ex3H {n : ℕ} [NeZero n]
    (t : ℝ≥0) (x : State n) :
    Dynamics.IsLocallyUniformlyConvex (fun yz : DualSpace n n ↦ ex3H t (WithLp.toLp 2 (x, yz))) ∧
      Dynamics.IsSuperlinear (fun yz : DualSpace n n ↦ ex3H t (WithLp.toLp 2 (x, yz))) := by
  refine fiber_luc_superlinear (contDiff_ex3H n t) x 1 one_pos fun y₁ y₂ z₁ z₂ ↦ ?_
  rw [hamGradY_ex3H, hamGradY_ex3H, hamGradZ_ex3H, hamGradZ_ex3H, one_mul,
    show (ex3Softmax y₁ + y₁) - (ex3Softmax y₂ + y₂) = (ex3Softmax y₁ - ex3Softmax y₂) + (y₁ - y₂)
      by abel,
    add_sub_add_right_eq_sub, ← smul_sub, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  nlinarith [inner_ex3Softmax_sub_nonneg y₁ y₂, sq_nonneg ‖z₁ - z₂‖]

/-- Exact $x$-fiber monotonicity identity for `ex3H` on $y = y' = 0, z = z' = 0$. -/
theorem inner_hamOpA_ex3H_mkPhase_zero {n : ℕ} (t : ℝ≥0) (x x' : State n) :
    ⟪hamOpA ex3H t (mkPhase x 0 0) - hamOpA ex3H t (mkPhase x' 0 0),
      mkPhase x 0 0 - mkPhase x' 0 0⟫_ℝ = -(2 / 5 : ℝ) * ‖x - x'‖ ^ 2 := by
  rw [hamOpA_apply, hamOpA_apply, phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase, phaseX_mkPhase,
    phaseY_mkPhase, phaseZ_mkPhase, hamGradX_ex3H, hamGradX_ex3H, ← mkPhase_sub, ← mkPhase_sub]
  simp only [sub_self, inner_mkPhase, inner_zero_right, add_zero]
  rw [show -((2 / 5 : ℝ) • x + diagVec 0) - -((2 / 5 : ℝ) • x' + diagVec 0) =
      -(2 / 5 : ℝ) • (x - x') by
    rw [show diagVec (0 : MatrixSpace n n) = 0 from by ext i; simp]; module,
    inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]

/-- `ex3H` violates global positive monotonicity (`SatisfiesAssu1PosMonotone`) for all $\beta_2$. -/
theorem not_satisfiesAssu1PosMonotone_ex3H (n : ℕ) [NeZero n] (T : ℝ≥0) (β₂ : ℝ) :
    ¬ SatisfiesAssu1PosMonotone T (ex3H (n := n)) ex3Phi β₂ := by
  rw [satisfiesAssu1PosMonotone_iff]; rintro ⟨hβ₂, hA, -⟩
  have hle := hA 0 zero_le (mkPhase (ex2OneVec n) 0 0) (mkPhase 0 0 0)
  rw [inner_hamOpA_ex3H_mkPhase_zero, ← mkPhase_sub] at hle
  simp only [sub_zero, sub_self, norm_sq_mkPhase, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at hle
  have hnorm : 0 < ‖ex2OneVec n‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_pos (fun i _ ↦ by simp) Finset.univ_nonempty
  nlinarith

/-- `ex3H` violates global negative monotonicity (`SatisfiesAssu1NegMonotone`) for all $\beta_2$. -/
theorem not_satisfiesAssu1NegMonotone_ex3H (n : ℕ) [NeZero n] (T : ℝ≥0) (β₂ : ℝ) :
    ¬ SatisfiesAssu1NegMonotone T (ex3H (n := n)) ex3Phi β₂ := by
  rw [satisfiesAssu1NegMonotone_iff]; rintro ⟨hβ₂, hA, -⟩
  let z₁ : MatrixSpace n n := diagMatrix (ex2OneVec n)
  have hz0 : diagMatrix (0 : State n) = 0 := by ext ⟨i, j⟩; simp
  have hle := hA 0 zero_le (mkPhase 0 0 z₁) (mkPhase 0 0 0)
  rw [hamOpA_apply, hamOpA_apply, phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase, phaseX_mkPhase,
    phaseY_mkPhase, phaseZ_mkPhase, hamGradZ_ex3H, hamGradZ_ex3H, ← mkPhase_sub, ← mkPhase_sub,
    sub_self, norm_sq_mkPhase, norm_zero, sq, mul_zero, zero_add, zero_add, inner_mkPhase,
    inner_zero_right, inner_zero_right, zero_add, zero_add, hz0, add_zero, add_zero, smul_zero,
    sub_zero, sub_zero, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at hle
  have hnorm : 0 < ‖z₁‖ ^ 2 := by
    rw [norm_sq_diagMatrix, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_pos (fun i _ ↦ by simp) Finset.univ_nonempty
  nlinarith

end Example3

end Papers.arxiv_2111_02636
end
end
