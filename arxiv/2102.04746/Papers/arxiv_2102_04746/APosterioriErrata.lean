module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats K. Brun, Elyes Ahmed, Jan Martin
   Nordbotten, Nils Christian Stenseth, "Modeling the process of speciation using a multi-scale
   framework including error estimates", arXiv:2102.04746 (v2),
   https://arxiv.org/abs/2102.04746. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2102_04746.APosteriori
public import Papers.arxiv_2102_04746.MeshPartitions
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Section 4.2 Counterexamples on $\Omega = (0, 1)^3$

Formalizes compiling counterexamples on $\Omega = (0, 1)^3$ (`unitCube3D`) demonstrating the two
statement discrepancies in Section 4.2 of Mats K. Brun, Elyes Ahmed, Jan Martin Nordbotten, and
Nils Christian Stenseth, *Modeling the process of speciation using a multi-scale framework including
error estimates* (`arXiv:2102.04746v2`), under standard Lean axioms.

## Main declarations

- `erratum_first_estimate_tau_scaling_unitCube3D`: counterexample at $\tau_k = 1/20$ showing that
  the literal unscaled estimator sum in `\label{def:loc_estimators1}`–`\label{first_estimate}`
  strictly underestimates $\vertiii{n^k - s_h^k}_k^2 + \mathcal{J}^k(n^k, s_h^k)$ when
  $\tau_k < 1$.
- `erratum_first_estimate_prev_step_mismatch_unitCube3D`: counterexample showing that when
  `\label{ass:equilibration}` equilibrates against $s_h^{k-1} \ne n^{k-1}$ while
  `\label{def:loc_estimators3}` evaluates $R_h^k$ at $n^{k-1}$, the residual sum vanishes as
  $O(h^2) \to 0$ below the positive true error.

## Formalization notes

- In Section 4.2 (`\label{def:loc_estimators1}`–`\label{first_estimate}`, `M140522R.tex` lines
  469–552), $\tilde{\omega}_K^k$, $\eta_{\mathrm{DF},K}^k$, and $\eta_{g,K}^k$ omit the
  $\tau_k^{-1/2}$ factor from $\|(g^k)^{1/2} \nabla v\|_K \le \tau_k^{-1/2} \vertiii{v}_{K, k}$
  (`erratum_first_estimate_tau_scaling_unitCube3D`), and $(r^k - r_h^k) s_h^k$ has zero cell mean
  only when orthogonal to constants on $K$.
- In Section 4.2 (`\label{fluxequi}`, `\label{ass:equilibration}`, `\label{def:loc_estimators3}`,
  `\label{first_estimate}`, `M140522R.tex` lines 456–466, 471, 486–492, 512–518), equilibrating
  against $s_h^{k-1}$ while defining $R_h^k$ with $n^{k-1}$ breaks zero cell mean of $R_h^k$ at
  lines 512–517 (`erratum_first_estimate_prev_step_mismatch_unitCube3D`).
-/

public section
noncomputable section
namespace Papers.arxiv_2102_04746
open MeasureTheory Set Filter TopologicalSpace Bornology Matrix
open scoped Distributions ENNReal InnerProductSpace Topology NNReal Gradient ContDiff

variable {d : ℕ} {Ω : Opens (Euc d)} {ι : Type*} [Fintype ι]

private lemma coeFn_zero_scalar_cell (mesh : ConvexMesh d Ω ι) (K : ι) :
    ∀ᵐ x ∂volume.restrict (mesh.cell K : Set (Euc d)), (0 : L2Scalar d Ω) x = 0 :=
  ((Lp.coeFn_zero ℝ 2 (domainMeasure Ω)).filter_mono (ae_mono (restrict_cell_le mesh K))).mono
    fun _ hx => hx

private lemma coeFn_zero_vec_cell (mesh : ConvexMesh d Ω ι) (K : ι) :
    ∀ᵐ x ∂volume.restrict (mesh.cell K : Set (Euc d)), (0 : L2Vec d Ω) x = 0 :=
  ((Lp.coeFn_zero (Euc d) 2 (domainMeasure Ω)).filter_mono (ae_mono (restrict_cell_le mesh K))).mono
    fun _ hx => hx

private lemma isEquilibratedFlux_zero_exactLinear (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    {u : H01 d Ω}
    (hru : ∀ K, ∀ᵐ x ∂volume.restrict (mesh.cell K : Set (Euc d)), c.r x * h01ValueL u x = 0) :
    IsEquilibratedFlux mesh c (DiscreteStepApprox.ofExactLinear c 0) u u 0 := by
  rw [isEquilibratedFlux_def]; intro K
  have hL : ∫ x in (mesh.cell K : Set (Euc d)),
      c.τ * SobolevDiv.HDiv.div (0 : HDiv d Ω) x ∂volume = 0 := by
    rw [hDiv_div_zero]
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ((coeFn_zero_scalar_cell mesh K).mono
      fun _ hx => by dsimp only; rw [hx, mul_zero]), integral_zero]
  have hR : ∫ x in (mesh.cell K : Set (Euc d)),
      (c.τ * (0 : L2Scalar d Ω) x + h01ValueL u x - (1 - c.τ * c.r x) * h01ValueL u x -
        c.τ * (0 : L2Scalar d Ω) x) ∂volume = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (((coeFn_zero_scalar_cell mesh K).and
      (hru K)).mono fun x ⟨hx, hrx⟩ => by
        dsimp only at hx hrx ⊢; rw [hx]; linear_combination c.τ * hrx), integral_zero]
  rw [DiscreteStepApprox.ofExactLinear_f_h, DiscreteStepApprox.ofExactLinear_r_h,
    DiscreteStepApprox.ofExactLinear_Φ_h_apply]
  exact hL.trans hR.symm

private lemma energyNorm_sq_of_r_zero_g_one {c : StepCoeff d Ω} (hr : ∀ x, c.r x = 0)
    (hg : ∀ x, c.g x = 1) (v : H01 d Ω) :
    energyNorm c v ^ 2 = ‖h01ValueL v‖ ^ 2 + c.τ * ‖h01GradL v‖ ^ 2 := by
  have hv1 : ∫ x, (1 - c.τ * c.r x) * (h01ValueL v x * h01ValueL v x) ∂(domainMeasure Ω) =
      ‖h01ValueL v‖ ^ 2 :=
    (integral_congr_ae (Eventually.of_forall fun x => by
      change (1 - c.τ * c.r x) * (h01ValueL v x * h01ValueL v x) = ⟪h01ValueL v x, h01ValueL v x⟫_ℝ
      rw [hr x, mul_zero, sub_zero, one_mul, RCLike.inner_apply, conj_trivial, mul_comm])).trans
      ((L2.inner_def (𝕜 := ℝ) (h01ValueL v) (h01ValueL v)).symm.trans
        (real_inner_self_eq_norm_sq (h01ValueL v)))
  have hg1 : ∫ x, ⟪matVec (c.g x) (h01GradL v x), h01GradL v x⟫_ℝ ∂(domainMeasure Ω) =
      ‖h01GradL v‖ ^ 2 :=
    (integral_congr_ae (Eventually.of_forall fun x =>
      congrArg (⟪·, h01GradL v x⟫_ℝ)
        ((congrArg (matVec · (h01GradL v x)) (hg x)).trans (one_matVec _)))).trans
      ((L2.inner_def (𝕜 := ℝ) (h01GradL v) (h01GradL v)).symm.trans
        (real_inner_self_eq_norm_sq (h01GradL v)))
  exact (energyNorm_sq c v).trans
    ((energyInner_def c v v).trans (congrArg₂ Add.add hv1 (congrArg (c.τ * ·) hg1)))

private lemma exists_bump_supported_in_octant :
    ∃ φ : H01 3 unitCube3D, φ ∈ H01Nonneg 3 unitCube3D ∧ φ ≠ 0 ∧
      ∫ x in (unitCube3D : Set (Euc 3)), h01ValueL φ x ∂volume =
        ∫ x in (FiniteElement.openBox (0 : Fin 3 → ℝ) (fun _ => (1 / 2 : ℝ)) : Set (Euc 3)),
          h01ValueL φ x ∂volume := by
  let bL : Fin 3 → ℝ := fun _ => 1 / 2
  let BL : Set (Euc 3) := (FiniteElement.openBox 0 bL : Set (Euc 3))
  let U : Set (Euc 3) := (unitCube3D : Set (Euc 3))
  have hBL_U : BL ⊆ U := fun x hx => by
    rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff] at hx
    rw [SetLike.mem_coe, mem_unitCube3D_iff]; exact fun i =>
      ⟨(hx i).1, lt_trans (hx i).2 (by norm_num [bL])⟩
  let x₀ : Euc 3 := WithLp.toLp 2 (fun _ : Fin 3 => (1 / 4 : ℝ))
  have hx₀ : x₀ ∈ BL := by
    rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff]
    intro _; change (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2; norm_num
  obtain ⟨g, hgs, hgc, hg, hg_Icc, hgx₀⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    ((FiniteElement.openBox 0 bL).isOpen.mem_nhds hx₀)
  let phi : 𝓓(unitCube3D, ℝ) := ⟨g, hg, hgc, hgs.trans hBL_U⟩
  let φ : H01 3 unitCube3D := h01OfTestFunction phi
  have hval_ae : (h01ValueL φ : Euc 3 → ℝ) =ᵐ[volume.restrict U] g := by
    change (h01ValueL φ : Euc 3 → ℝ) =ᵐ[domainMeasure unitCube3D] g
    exact h01ValueL_h01OfTestFunction_ae phi
  have hφ_cone : φ ∈ H01Nonneg 3 unitCube3D := by
    rw [mem_H01Nonneg_iff]
    exact hval_ae.mono fun y hy => hy.symm ▸ (hg_Icc (mem_range_self y)).1
  have hφ_ne : φ ≠ 0 :=
    h01OfTestFunction_ne_zero (x₀ := x₀) ((show (phi : Euc 3 → ℝ) x₀ = 1 from hgx₀) ▸ one_ne_zero)
  refine ⟨φ, hφ_cone, hφ_ne, ?_⟩
  rw [integral_congr_ae hval_ae,
    integral_congr_ae (hval_ae.filter_mono (ae_mono (Measure.restrict_mono hBL_U le_rfl))),
    ← integral_indicator unitCube3D.isOpen.measurableSet,
    ← integral_indicator (FiniteElement.openBox 0 bL).isOpen.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ BL
  · rw [Set.indicator_of_mem (hBL_U hx), Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_apply_eq_zero.mpr fun _ =>
      image_eq_zero_of_notMem_tsupport fun hxt => hx (hgs hxt)]

private lemma volume_octant3D_ne_top :
    volume (FiniteElement.openBox (0 : Fin 3 → ℝ) (fun _ => (1 / 2 : ℝ)) : Set (Euc 3)) ≠ ⊤ :=
  FiniteElement.volume_openBox_ne_top 0 (fun _ => 1 / 2)

private lemma volume_real_octant3D :
    volume.real (FiniteElement.openBox (0 : Fin 3 → ℝ) (fun _ => (1 / 2 : ℝ)) : Set (Euc 3)) =
      1 / 8 := by
  let bL : Fin 3 → ℝ := fun _ => 1 / 2
  rw [measureReal_def, FiniteElement.volume_openBox_of_le (a := (0 : Fin 3 → ℝ)) (b := bL)
    (fun _ => by norm_num [bL]), ENNReal.toReal_ofReal (by norm_num [bL])]; norm_num [bL]

private lemma volume_unitCube3D_ne_top : volume (unitCube3D : Set (Euc 3)) ≠ ⊤ := by
  rw [congrArg SetLike.coe unitCube3D_eq_openBox]
  exact FiniteElement.volume_openBox_ne_top 0 1

private lemma volume_real_unitCube3D : volume.real (unitCube3D : Set (Euc 3)) = 1 := by
  rw [congrArg SetLike.coe unitCube3D_eq_openBox, measureReal_def,
    FiniteElement.volume_openBox_of_le (a := (0 : Fin 3 → ℝ)) (b := (1 : Fin 3 → ℝ))
      (fun _ => zero_le_one), ENNReal.toReal_ofReal (by norm_num)]; norm_num

private lemma setAverage_sq_le_of_support_subset {BL : Set (Euc d)} (hsBL : MeasurableSet BL)
    (hBL_U : BL ⊆ (Ω : Set (Euc d))) (hBL_top : volume BL ≠ ⊤)
    (hvol_U : volume.real (Ω : Set (Euc d)) = 1) (φ : H01 d Ω)
    (hint_eq : ∫ x in (Ω : Set (Euc d)), h01ValueL φ x ∂volume =
      ∫ x in BL, h01ValueL φ x ∂volume) :
    (⨍ y in (Ω : Set (Euc d)), h01ValueL φ y ∂volume) ^ 2 ≤
      volume.real BL * ‖h01ValueL φ‖ ^ 2 := by
  have hμ_eq : (domainMeasure Ω) BL = volume BL := by
    rw [Measure.restrict_apply hsBL, Set.inter_eq_self_of_subset_left hBL_U]
  have hμBL : (domainMeasure Ω) BL ≠ ⊤ := hμ_eq ▸ hBL_top
  let ind1 : L2Scalar d Ω := MeasureTheory.indicatorConstLp 2 hsBL hμBL (1 : ℝ)
  have hind_coe : (ind1 : Euc d → ℝ) =ᵐ[domainMeasure Ω] BL.indicator (fun _ => (1 : ℝ)) :=
    MeasureTheory.indicatorConstLp_coeFn
  have hind_int : ⟪ind1, h01ValueL φ⟫_ℝ = ∫ x in BL, h01ValueL φ x ∂volume := by
    have hres_eq : (domainMeasure Ω).restrict BL = volume.restrict BL := by
      change (volume.restrict (Ω : Set (Euc d))).restrict BL = volume.restrict BL
      rw [Measure.restrict_restrict hsBL, Set.inter_eq_self_of_subset_left hBL_U]
    rw [L2.inner_def, ← hres_eq, ← MeasureTheory.integral_indicator hsBL]
    refine integral_congr_ae (hind_coe.mono fun x hx => ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, hx]
    by_cases hxs : x ∈ BL <;> simp [hxs]
  have hind_norm : ‖ind1‖ ^ 2 = volume.real BL := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hcongr : ∫ x, ‖ind1 x‖ ^ 2 ∂(domainMeasure Ω) =
        ∫ x, BL.indicator (fun _ => (1 : ℝ)) x ∂(domainMeasure Ω) :=
      integral_congr_ae (hind_coe.mono fun x hx => by
        dsimp only; rw [hx]; by_cases hxs : x ∈ BL <;> simp [hxs])
    rw [hcongr, MeasureTheory.integral_indicator hsBL, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, hμ_eq, ← measureReal_def]
  have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ind1 (h01ValueL φ)) 2
  rw [sq_abs, mul_pow, hind_int, hind_norm, ← hint_eq] at hcs
  rw [show (⨍ y in (Ω : Set (Euc d)), h01ValueL φ y ∂volume) =
      ∫ x in (Ω : Set (Euc d)), h01ValueL φ x ∂volume by
    rw [setAverage_eq, hvol_U, inv_one, one_smul]]
  exact hcs

private lemma cellL2Norm_one_of_unique_cell [Unique ι] (mesh : ConvexMesh d Ω ι)
    (hU_top : volume (Ω : Set (Euc d)) ≠ ⊤) (hvol_U : volume.real (Ω : Set (Euc d)) = 1) :
    cellL2Norm (mesh.cell default : Set (Euc d)) (fun _ => (1 : ℝ)) = 1 := by
  let K : ι := default
  have hμ_univ : (domainMeasure Ω) Set.univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ]; exact hU_top
  let oneL2 : L2Scalar d Ω := MeasureTheory.indicatorConstLp 2 MeasurableSet.univ hμ_univ (1 : ℝ)
  have hone_coe : (oneL2 : Euc d → ℝ) =ᵐ[domainMeasure Ω] fun _ => (1 : ℝ) :=
    MeasureTheory.indicatorConstLp_coeFn.trans (Eventually.of_forall fun _ => by simp)
  have hone_norm : ‖oneL2‖ ^ 2 = 1 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hcongr : ∫ x, ‖oneL2 x‖ ^ 2 ∂(domainMeasure Ω) =
        ∫ _, (1 : ℝ) ∂(domainMeasure Ω) :=
      integral_congr_ae (hone_coe.mono fun _ hx => by dsimp only; rw [hx]; norm_num)
    rw [hcongr, integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ,
      ← measureReal_def, hvol_U]
  have hone_cell_sq : cellL2Norm (mesh.cell K : Set (Euc d)) (fun _ => (1 : ℝ)) ^ 2 = 1 := by
    have h1 : cellL2Norm (mesh.cell K : Set (Euc d)) oneL2 ^ 2 = ‖oneL2‖ ^ 2 := by
      simpa [Fintype.univ_ofSubsingleton, K] using sum_cellL2Norm_sq_eq_norm_sq mesh oneL2
    rwa [cellL2Norm_congr_ae (hone_coe.filter_mono (ae_mono (restrict_cell_le mesh K))),
      hone_norm] at h1
  rw [← Real.sqrt_sq (cellL2Norm_nonneg _ _), hone_cell_sq, Real.sqrt_one]

private lemma cellL2Norm_le_sub_const_add_abs {s : Set (Euc d)} (hs : volume s ≠ ⊤)
    (hone : cellL2Norm s (fun _ => (1 : ℝ)) = 1) {f : Euc d → ℝ}
    (hf : MemLp f 2 (volume.restrict s)) (m : ℝ) :
    cellL2Norm s f ≤ cellL2Norm s (fun x => f x - m) + |m| := by
  have : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hs.lt_top⟩
  have hsub : MemLp (fun x => f x - m) 2 (volume.restrict s) := hf.sub (memLp_const m)
  have hadd := cellL2Norm_add_le hsub (memLp_const m)
  have hconst : cellL2Norm s (fun _ => m) = |m| := by
    simpa [mul_one, hone] using cellL2Norm_const_mul s m (fun _ => (1 : ℝ))
  have hfn : (fun x => (f x - m) + m) = f := funext fun _ => sub_add_cancel _ _
  rwa [hfn, hconst] at hadd

private lemma cellL2Norm_eq_norm_of_unique_cell [Unique ι] (mesh : ConvexMesh d Ω ι)
    (w : L2Scalar d Ω) : cellL2Norm (mesh.cell default) w = ‖w‖ := by
  have hsq : cellL2Norm (mesh.cell (default : ι)) w ^ 2 = ‖w‖ ^ 2 := by
    simpa [Fintype.univ_ofSubsingleton] using sum_cellL2Norm_sq_eq_norm_sq mesh w
  rw [← Real.sqrt_sq (cellL2Norm_nonneg _ _), hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma cellVecL2Norm_eq_norm_of_unique_cell [Unique ι] (mesh : ConvexMesh d Ω ι)
    (W : L2Vec d Ω) : cellVecL2Norm (mesh.cell default) W = ‖W‖ := by
  have hsq : cellVecL2Norm (mesh.cell (default : ι)) W ^ 2 = ‖W‖ ^ 2 := by
    simpa [Fintype.univ_ofSubsingleton] using sum_cellVecL2Norm_sq_eq_norm_sq mesh W
  rw [← Real.sqrt_sq (cellVecL2Norm_nonneg _ _), hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma norm_h01ValueL_le_grad_add_abs_setAverage [Unique ι] (mesh : ConvexMesh d Ω ι)
    (hcell : (mesh.cell default : Set (Euc d)) = (Ω : Set (Euc d)))
    (hU_top : volume (Ω : Set (Euc d)) ≠ ⊤) (hvol_U : volume.real (Ω : Set (Euc d)) = 1)
    (φ : H01 d Ω) :
    ‖h01ValueL φ‖ ≤ (mesh.elemDiam default / Real.pi) * ‖h01GradL φ‖ +
      |⨍ y in (Ω : Set (Euc d)), h01ValueL φ y ∂volume| := by
  have hm : |⨍ y in (Ω : Set (Euc d)), h01ValueL φ y ∂volume| =
      |⨍ y in (mesh.cell default : Set (Euc d)), h01ValueL φ y ∂volume| :=
    congrArg (fun S => |⨍ y in S, h01ValueL φ y ∂volume|) hcell.symm
  rw [hm, ← cellL2Norm_eq_norm_of_unique_cell mesh (h01ValueL φ),
    ← cellVecL2Norm_eq_norm_of_unique_cell mesh (h01GradL φ)]
  exact (cellL2Norm_le_sub_const_add_abs (mesh.volume_cell_ne_top default)
    (cellL2Norm_one_of_unique_cell mesh hU_top hvol_U)
    ((Lp.memLp (h01ValueL φ)).mono_measure (restrict_cell_le mesh default)) _).trans
    (add_le_add (cellL2Norm_sub_setAverage_le_elemDiam_div_pi mesh default φ) le_rfl)

private lemma narrow_ineq_of_triangle {V G M C : ℝ} (hpos : 0 < V ^ 2 + G ^ 2)
    (hV0 : 0 ≤ V) (hC_sq : C ^ 2 ≤ 1 / 3)
    (hm : M ^ 2 ≤ (1 / 8 : ℝ) * V ^ 2) (htri : V ≤ C * G + |M|) :
    V ^ 2 < (19 / 20 : ℝ) * G ^ 2 := by
  have habs_sq : |M| ^ 2 ≤ ((3 / 8 : ℝ) * V) ^ 2 := by
    rw [sq_abs]; nlinarith [sq_nonneg V]
  have habs_le : |M| ≤ (3 / 8 : ℝ) * V := by
    have h1 := Real.sqrt_le_sqrt habs_sq
    rwa [Real.sqrt_sq (abs_nonneg M), Real.sqrt_sq (by positivity : 0 ≤ (3 / 8 : ℝ) * V)] at h1
  have hV_le : V ≤ (8 / 5 : ℝ) * (C * G) := by linarith
  have hV_sq : V ^ 2 ≤ (64 / 75 : ℝ) * G ^ 2 :=
    calc V ^ 2 ≤ ((8 / 5 : ℝ) * (C * G)) ^ 2 := pow_le_pow_left₀ hV0 hV_le 2
      _ = (64 / 25 : ℝ) * C ^ 2 * G ^ 2 := by ring
      _ ≤ (64 / 25 : ℝ) * (1 / 3 : ℝ) * G ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_sq (by norm_num)) (sq_nonneg G)
      _ = (64 / 75 : ℝ) * G ^ 2 := by ring
  have hG_pos : 0 < G ^ 2 := by linarith
  linarith

private lemma octant3D_subset_unitCube3D :
    (FiniteElement.openBox (0 : Fin 3 → ℝ) (fun _ => (1 / 2 : ℝ)) : Set (Euc 3)) ⊆
      (unitCube3D : Set (Euc 3)) := fun x hx => by
  rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff] at hx
  rw [SetLike.mem_coe, mem_unitCube3D_iff]
  exact fun i => ⟨(hx i).1, lt_trans (hx i).2 (by norm_num)⟩

private lemma exists_narrow_bump_unitCube3D :
    ∃ φ ∈ H01Nonneg 3 unitCube3D, φ ≠ 0 ∧
      ‖h01ValueL φ‖ ^ 2 < (19 / 20 : ℝ) * ‖h01GradL φ‖ ^ 2 := by
  obtain ⟨φ, hφ_cone, hφ_ne, hint_eq⟩ := exists_bump_supported_in_octant
  have hpos : 0 < ‖h01ValueL φ‖ ^ 2 + ‖h01GradL φ‖ ^ 2 := by
    rw [← norm_h01_sq_eq]; exact sq_pos_of_pos (norm_pos_iff.mpr hφ_ne)
  have hm : (⨍ y in (unitCube3D : Set (Euc 3)), h01ValueL φ y ∂volume) ^ 2 ≤
      (1 / 8 : ℝ) * ‖h01ValueL φ‖ ^ 2 := by
    rw [← volume_real_octant3D]
    exact setAverage_sq_le_of_support_subset (FiniteElement.openBox 0 _).isOpen.measurableSet
      octant3D_subset_unitCube3D volume_octant3D_ne_top volume_real_unitCube3D φ hint_eq
  have hpi_fac :
      ((unitCubeRectMesh 1 zero_lt_one).toConvexMesh.elemDiam default / Real.pi) ^ 2 ≤ 1 / 3 := by
    have hpi_sq : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    rw [RectMesh.toConvexMesh_elemDiam, elemDiam_unitCubeRectMesh 1 zero_lt_one default,
      Nat.cast_one, div_one, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    exact (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) < 9)
      hpi_sq).trans_eq (by norm_num)
  have htri := norm_h01ValueL_le_grad_add_abs_setAverage
    (unitCubeRectMesh 1 zero_lt_one).toConvexMesh
    (congrArg SetLike.coe ((RectMesh.toConvexMesh_cell _ default).trans
      (cell_unitCubeRectMesh_one default)))
    volume_unitCube3D_ne_top volume_real_unitCube3D φ
  exact ⟨φ, hφ_cone, hφ_ne, narrow_ineq_of_triangle hpos (norm_nonneg _) hpi_fac hm htri⟩

private def tauScalingCoeff3D : StepCoeff 3 unitCube3D :=
  { τ := 1 / 20, τ_pos := by norm_num, r := fun _ => 0, b := fun _ => 0,
    α := fun _ => 0, g := fun _ => 1, f := 0, R := 1, R_pos := by norm_num,
    R_max := 0, R_max_nonneg := by norm_num, B_max := 0, B_max_nonneg := by norm_num,
    α_max := 0, α_max_nonneg := by norm_num, G := 1, G_pos := by norm_num,
    G_max := 1, G_le_G_max := by norm_num, r_measurable := aestronglyMeasurable_const,
    r_bound := fun _ _ => by norm_num, r_l2_bound := fun _ => by simp,
    b_measurable := aestronglyMeasurable_const, b_bound := fun _ _ => by norm_num,
    α_measurable := aestronglyMeasurable_const, α_bound := fun _ _ => by norm_num,
    γ_pos := by norm_num, g_measurable := aestronglyMeasurable_const,
    g_symm := fun _ _ => Matrix.isSymm_one,
    g_elliptic := fun _ _ ζ => by
      have h := real_inner_self_eq_norm_sq ζ
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
      rw [Matrix.one_mulVec, one_mul, h],
    g_upper := fun _ _ η ζ => by
      have h := abs_real_inner_le_norm ζ η
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, mul_comm ‖ζ‖ ‖η‖] at h
      simpa only [Matrix.one_mulVec, one_mul] using h }

private def zeroNonlinearAssum (c : StepCoeff d Ω) : NonlinearAssum c :=
  { Φ := fun _ => 0, nonneg := fun _ _ => by simp, L := fun _ => 1, L_pos := fun _ _ => one_pos,
    lipschitz := fun _ _ _ _ _ _ => by
      rw [sub_self (a := (0 : H01 d Ω →L[ℝ] HMinus1 d Ω))]
      have h0 : energyOpNorm c 0 = 0 := by
        refine le_antisymm ?_ (energyOpNorm_nonneg c 0)
        rw [energyOpNorm_def]
        exact csSup_le ⟨0, ⟨0, by simp, by simp [energyDualNorm_eq_energyNorm_rieszRep]⟩⟩
          fun _ ⟨_, _, hr⟩ => by simp [hr, energyDualNorm_eq_energyNorm_rieszRep]
      rw [h0, one_mul]; exact l1Norm_nonneg _,
    monotone := fun _ _ => by simp }

private lemma energyDualNorm_zero_eq (c : StepCoeff d Ω) : energyDualNorm c 0 = 0 := by
  rw [energyDualNorm_eq_energyNorm_rieszRep, map_zero, energyNorm_zero]

private lemma paper_estimators_of_exactLinear_zero (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (a : NonlinearAssum c) (hr : ∀ x, c.r x = 0) (hg : ∀ x, c.g x = 1) (hf : c.f = 0)
    (hG : c.G = 1) (hPhi : ∀ u v, a.Φ u v = 0) (φ : H01 d Ω) :
    let approx := DiscreteStepApprox.ofExactLinear c 0
    IsExactPrevEquilibratedFlux mesh c approx φ φ 0 ∧
      (∀ K, paperEtaR mesh c approx φ φ 0 K = 0 ∧ paperEtaRData mesh c approx φ K = 0 ∧
        paperEtaG mesh c approx φ K = 0) ∧
      etaPhi c a approx φ = 0 ∧ etaF c approx = 0 ∧
      (Real.sqrt (∑ K, (paperEtaR mesh c approx φ φ 0 K + paperEtaRData mesh c approx φ K +
          paperEtaDF mesh c approx φ 0 K + paperEtaG mesh c approx φ K) ^ 2) +
        etaPhi c a approx φ + etaF c approx) ^ 2 = c.τ ^ 2 * ‖h01GradL φ‖ ^ 2 := by
  let approx := DiscreteStepApprox.ofExactLinear c 0
  have hres_ae : ∀ K, cellResidualIntegrand c approx φ φ 0 =ᵐ[
      volume.restrict (mesh.cell K : Set (Euc d))] fun _ => (0 : ℝ) := fun K =>
    (coeFn_zero_scalar_cell mesh K).mono fun x hx0 => by
      rw [cellResidualIntegrand_apply]; dsimp only [approx]
      rw [DiscreteStepApprox.ofExactLinear_f_h, DiscreteStepApprox.ofExactLinear_r_h,
        DiscreteStepApprox.ofExactLinear_Φ_h_apply, hr x, hx0]; ring
  have heq : IsExactPrevEquilibratedFlux mesh c approx φ φ 0 :=
    isEquilibratedFlux_zero_exactLinear mesh c fun _ =>
      Eventually.of_forall fun x => by rw [hr x, zero_mul]
  have hzero_loc : ∀ K, paperEtaR mesh c approx φ φ 0 K = 0 ∧
      paperEtaRData mesh c approx φ K = 0 ∧ paperEtaG mesh c approx φ K = 0 := fun K =>
    ⟨by rw [paperEtaR_def, cellL2Norm_congr_ae (hres_ae K), cellL2Norm_zero, mul_zero],
     by rw [paperEtaRData_def]; dsimp only [approx]; rw [DiscreteStepApprox.ofExactLinear_r_h]
        rw [show (fun x => (c.r x - c.r x) * h01ValueL φ x) = fun _ => (0 : ℝ) by funext; ring,
          cellL2Norm_zero, mul_zero],
     by rw [paperEtaG_def]; dsimp only [approx]; rw [DiscreteStepApprox.ofExactLinear_g_h]
        rw [show (fun x => matVec (c.g x - c.g x) (h01GradL φ x)) = fun _ => (0 : Euc d) by
          funext x; rw [sub_self, zero_matVec], cellVecL2Norm_zero, mul_zero]⟩
  have hetaPhi : etaPhi c a approx φ = 0 := by
    rw [etaPhi_def]
    have h0 : a.Φ φ φ - l2Functional (approx.Φ_h φ φ) = 0 := by
      dsimp only [approx]
      rw [DiscreteStepApprox.ofExactLinear_Φ_h_apply, l2Functional_zero, hPhi φ φ, sub_self]
    exact (congrArg (fun ξ => c.τ * energyDualNorm c ξ) h0).trans
      (by rw [energyDualNorm_zero_eq, mul_zero])
  have hetaF : etaF c approx = 0 := by
    rw [etaF_def]
    have h0 : c.f - l2Functional approx.f_h = 0 := by
      dsimp only [approx]
      rw [DiscreteStepApprox.ofExactLinear_f_h, l2Functional_zero, hf, sub_self]
    exact (congrArg (fun ξ => c.τ * energyDualNorm c ξ) h0).trans
      (by rw [energyDualNorm_zero_eq, mul_zero])
  have hetaDF : ∀ K, paperEtaDF mesh c approx φ 0 K =
      c.τ * cellVecL2Norm (mesh.cell K) (h01GradL φ) := fun K => by
    rw [paperEtaDF_def]; dsimp only [approx]; rw [DiscreteStepApprox.ofExactLinear_g_h]
    have hae : (fun x => matVec (c.g x) (h01GradL φ x) + (0 : L2Vec d Ω) x) =ᵐ[
        volume.restrict (mesh.cell K : Set (Euc d))] h01GradL φ :=
      (coeFn_zero_vec_cell mesh K).mono fun x hx0 =>
        (congrArg₂ HAdd.hAdd
          ((congrArg (matVec · (h01GradL φ x)) (hg x)).trans (one_matVec _)) hx0).trans
          (add_zero _)
    exact congrArg₂ HMul.hMul (by rw [hG, Real.sqrt_one, div_one, mul_one])
      (cellVecL2Norm_congr_ae hae)
  refine ⟨heq, hzero_loc, hetaPhi, hetaF, ?_⟩
  have hsum : ∑ K, (paperEtaR mesh c approx φ φ 0 K + paperEtaRData mesh c approx φ K +
      paperEtaDF mesh c approx φ 0 K + paperEtaG mesh c approx φ K) ^ 2 =
      c.τ ^ 2 * ‖h01GradL φ‖ ^ 2 := by
    calc ∑ K, (paperEtaR mesh c approx φ φ 0 K + paperEtaRData mesh c approx φ K +
            paperEtaDF mesh c approx φ 0 K + paperEtaG mesh c approx φ K) ^ 2
        = ∑ K, c.τ ^ 2 * cellVecL2Norm (mesh.cell K) (h01GradL φ) ^ 2 :=
          Finset.sum_congr rfl fun K _ => by
            rcases hzero_loc K with ⟨h1, h2, h3⟩; rw [h1, h2, h3, hetaDF K]; ring
      _ = c.τ ^ 2 * ∑ K, cellVecL2Norm (mesh.cell K) (h01GradL φ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = c.τ ^ 2 * ‖h01GradL φ‖ ^ 2 := by rw [sum_cellVecL2Norm_sq_eq_norm_sq mesh (h01GradL φ)]
  rw [hsum, hetaPhi, hetaF, add_zero, add_zero,
    Real.sq_sqrt (mul_nonneg (sq_nonneg _) (sq_nonneg _))]

private lemma real_tau_sq_lt_dual_sq {τ V G E D : ℝ} (hτ : τ = 1 / 20)
    (hE : E ^ 2 = V ^ 2 + τ * G ^ 2) (hnarrow : V ^ 2 < (19 / 20 : ℝ) * G ^ 2)
    (hdual : (τ * G ^ 2) ^ 2 ≤ D ^ 2 * E ^ 2) : τ ^ 2 * G ^ 2 < D ^ 2 := by
  have hτ_pos : 0 < τ := by linarith
  have hE_lt : E ^ 2 < G ^ 2 := by subst hτ; linarith
  have hG_pos : 0 < G ^ 2 := lt_of_le_of_lt (sq_nonneg E) hE_lt
  by_contra hle; push Not at hle
  have hmul : D ^ 2 * E ^ 2 < (τ * G ^ 2) ^ 2 :=
    calc D ^ 2 * E ^ 2 ≤ (τ ^ 2 * G ^ 2) * E ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg E)
      _ < (τ ^ 2 * G ^ 2) * G ^ 2 :=
          mul_lt_mul_of_pos_left hE_lt (mul_pos (sq_pos_of_pos hτ_pos) hG_pos)
      _ = (τ * G ^ 2) ^ 2 := by ring
  linarith

private lemma tau_sq_mul_grad_sq_lt_residualDual_sq (c : StepCoeff d Ω) (a : NonlinearAssum c)
    (hτ : c.τ = 1 / 20) (hr : ∀ x, c.r x = 0) (hg : ∀ x, c.g x = 1) (hf : c.f = 0)
    (hPhi : ∀ u v, a.Φ u v = 0) {φ : H01 d Ω}
    (hφ_narrow : ‖h01ValueL φ‖ ^ 2 < (19 / 20 : ℝ) * ‖h01GradL φ‖ ^ 2) :
    c.τ ^ 2 * ‖h01GradL φ‖ ^ 2 < energyDualNorm c (residualFunctional c a φ φ) ^ 2 := by
  have hpair : residualFunctional c a φ φ (-φ) = c.τ * ‖h01GradL φ‖ ^ 2 := by
    have hfv : c.f (-φ) = 0 := congrArg (fun ξ : HMinus1 d Ω => ξ (-φ)) hf
    have hR : rhsFunctional c φ (-φ) = -(‖h01ValueL φ‖ ^ 2) :=
      (rhsFunctional_apply c φ (-φ)).trans (by
        rw [hfv, map_neg, inner_neg_right, real_inner_self_eq_norm_sq]; ring)
    have hE := (energyInner_neg_right c φ φ).trans
      (congrArg Neg.neg ((energyNorm_sq c φ).symm.trans (energyNorm_sq_of_r_zero_g_one hr hg φ)))
    have hP : a.Φ φ φ (-φ) = 0 := congrArg (fun ξ : HMinus1 d Ω => ξ (-φ)) (hPhi φ φ)
    exact (residualFunctional_apply c a φ φ (-φ)).trans (by rw [hR, hE, hP]; ring)
  have hdual_lb : (c.τ * ‖h01GradL φ‖ ^ 2) ^ 2 ≤
      energyDualNorm c (residualFunctional c a φ φ) ^ 2 * energyNorm c φ ^ 2 := by
    have h1 := (le_abs_self _).trans (abs_dualPairing_le c (residualFunctional c a φ φ) (-φ))
    rw [hpair, energyNorm_neg] at h1
    simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg c.τ_pos.le (sq_nonneg _)) h1 2
  exact real_tau_sq_lt_dual_sq hτ (energyNorm_sq_of_r_zero_g_one hr hg φ) hφ_narrow hdual_lb

/-- **Counterexample on $\Omega = (0, 1)^3$ refuting the unscaled $\tau_k$ factors**:
for $\tau_k = 1/20$, exact linear coefficients, zero nonlinear interaction, and single-cell mesh
$\mathcal{Z}_h$, a smooth non-negative density $s_h^k = n^{k-1} \in H_{0,+}^1(\Omega)$ with zero
equilibrated flux satisfies all standing and equilibration assumptions while strictly violating the
literal unscaled upper bound. -/
theorem erratum_first_estimate_tau_scaling_unitCube3D :
    ∃ (c : StepCoeff 3 unitCube3D) (a : NonlinearAssum c)
      (approx : DiscreteStepApprox 3 unitCube3D) (φ n_curr : H01 3 unitCube3D),
      let mesh := (unitCubeRectMesh 1 zero_lt_one).toConvexMesh
      φ ∈ H01Nonneg 3 unitCube3D ∧ φ ≠ 0 ∧
      IsWeakTimeDiscreteStepSol c a φ n_curr ∧
      IsExactPrevEquilibratedFlux mesh c approx φ φ 0 ∧
      (∀ K, paperEtaR mesh c approx φ φ 0 K = 0 ∧ paperEtaRData mesh c approx φ K = 0 ∧
        paperEtaG mesh c approx φ K = 0) ∧
      etaPhi c a approx φ = 0 ∧ etaF c approx = 0 ∧
      (Real.sqrt (∑ K, (paperEtaR mesh c approx φ φ 0 K + paperEtaRData mesh c approx φ K +
          paperEtaDF mesh c approx φ 0 K + paperEtaG mesh c approx φ K) ^ 2) +
        etaPhi c a approx φ + etaF c approx) ^ 2 <
        energyNorm c (n_curr - φ) ^ 2 + errorSemiMetric c a n_curr φ := by
  let c := tauScalingCoeff3D
  let a := zeroNonlinearAssum c
  obtain ⟨φ, hφ_cone, hφ_ne, hφ_narrow⟩ := exists_narrow_bump_unitCube3D
  obtain ⟨n_curr, ⟨hn_sol, _⟩, _⟩ :=
    existsUnique_isWeakTimeDiscreteStepSol isBounded_unitCube3D c a φ
  obtain ⟨heq, hzero_loc, hetaPhi, hetaF, hRHS_eq⟩ :=
    paper_estimators_of_exactLinear_zero (unitCubeRectMesh 1 zero_lt_one).toConvexMesh c a
      (fun _ => rfl) (fun _ => rfl) rfl rfl (fun _ _ => rfl) φ
  refine ⟨c, a, DiscreteStepApprox.ofExactLinear c 0, φ, n_curr, hφ_cone, hφ_ne, hn_sol, heq,
    hzero_loc, hetaPhi, hetaF, ?_⟩
  rw [hRHS_eq, ← residual_error_identity c a hn_sol φ]
  exact tau_sq_mul_grad_sq_lt_residualDual_sq c a rfl (fun _ => rfl) (fun _ => rfl) rfl
    (fun _ _ => rfl) hφ_narrow

private lemma exists_nonzero_step_sol_unitCube3D (c : StepCoeff 3 unitCube3D)
    (a : NonlinearAssum c) :
    ∃ n_prev ∈ H01Nonneg 3 unitCube3D, n_prev ≠ 0 ∧
      ∃ n_curr : H01 3 unitCube3D, IsWeakTimeDiscreteStepSol c a n_prev n_curr ∧ n_curr ≠ 0 := by
  obtain ⟨w, hw_cone, hw_ne⟩ := exists_ne_zero_mem_H01Nonneg nonempty_unitCube3D
  obtain ⟨n₁, ⟨hn₁, _⟩, _⟩ := existsUnique_isWeakTimeDiscreteStepSol isBounded_unitCube3D c a w
  obtain ⟨n₂, ⟨hn₂, _⟩, _⟩ :=
    existsUnique_isWeakTimeDiscreteStepSol isBounded_unitCube3D c a (w + w)
  by_cases h1 : n₁ = 0
  · refine ⟨w + w, add_mem_H01Nonneg hw_cone hw_cone, ?_, n₂, hn₂, fun h2 => hw_ne ?_⟩
    · intro hww
      have hvw : h01ValueL w + h01ValueL w = 0 := by
        rw [← map_add, hww, map_zero]
      have h0 : ⟪h01ValueL w + h01ValueL w, h01ValueL w⟫_ℝ = 0 := by
        rw [hvw, inner_zero_left]
      rw [inner_add_left (𝕜 := ℝ), real_inner_self_eq_norm_sq] at h0
      exact hw_ne (h01ValueL_injective (by
        rw [map_zero]; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))))
    · rw [isWeakTimeDiscreteStepSol_def] at hn₁ hn₂
      have h12 : n₁ = n₂ := h1.trans h2.symm
      have eq1 := (hn₁ w).trans (rhsFunctional_apply c w w)
      have eq2 := (h12 ▸ hn₂ w).trans (rhsFunctional_apply c (w + w) w)
      have hcomb := eq1.symm.trans eq2
      have hinner : ⟪h01ValueL w, h01ValueL w⟫_ℝ = ⟪h01ValueL (w + w), h01ValueL w⟫_ℝ :=
        add_left_cancel hcomb
      have hadd : ⟪h01ValueL (w + w), h01ValueL w⟫_ℝ =
          ⟪h01ValueL w, h01ValueL w⟫_ℝ + ⟪h01ValueL w, h01ValueL w⟫_ℝ :=
        (congrArg (⟪·, h01ValueL w⟫_ℝ) (h01ValueL.map_add w w)).trans
          (inner_add_left (𝕜 := ℝ) _ _ _)
      have hself : ⟪h01ValueL w, h01ValueL w⟫_ℝ = 0 := by linarith [hinner, hadd]
      exact h01ValueL_injective ((inner_self_eq_zero.mp hself).trans h01ValueL.map_zero.symm)
  · exact ⟨w, hw_cone, hw_ne, n₁, hn₁, h1⟩

private lemma exactLinear_zero_equilibrated (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω) :
    let approx := DiscreteStepApprox.ofExactLinear c 0
    IsEquilibratedFlux mesh c approx 0 0 0 ∧
      ∀ K, etaRData mesh c approx 0 K = 0 ∧ etaDF mesh c approx 0 0 K = 0 ∧
        etaG mesh c approx 0 K = 0 := by
  dsimp only
  refine ⟨isEquilibratedFlux_zero_exactLinear mesh c fun K =>
      (coeFn_zero_scalar_cell mesh K).mono fun _ hx0 => by rw [map_zero, hx0, mul_zero], fun K =>
    ⟨by rw [etaRData_def, DiscreteStepApprox.ofExactLinear_r_h]
        rw [show (fun x => (c.r x - c.r x) * h01ValueL (0 : H01 d Ω) x) = fun _ => (0 : ℝ) by
          funext; ring, cellL2Norm_zero, mul_zero],
     by rw [etaDF_def, map_zero]
        have hae : (fun x => matVec ((DiscreteStepApprox.ofExactLinear c 0).g_h x)
            ((0 : L2Vec d Ω) x) + (0 : L2Vec d Ω) x) =ᵐ[
            volume.restrict (mesh.cell K : Set (Euc d))] fun _ => (0 : Euc d) :=
          (coeFn_zero_vec_cell mesh K).mono fun _ hx0 => by
            dsimp only; rw [hx0, matVec_zero, add_zero]
        rw [cellVecL2Norm_congr_ae hae, cellVecL2Norm_zero, mul_zero],
     by rw [etaG_def, DiscreteStepApprox.ofExactLinear_g_h]
        rw [show (fun x => matVec (c.g x - c.g x) (h01GradL (0 : H01 d Ω) x)) =
          fun _ => (0 : Euc d) by funext x; rw [sub_self, zero_matVec],
          cellVecL2Norm_zero, mul_zero]⟩⟩

private lemma sum_etaR_sq_exactLinear_zero_le (mesh : ConvexMesh d Ω ι) (c : StepCoeff d Ω)
    (n_prev : H01 d Ω) {B : ℝ} (hw : ∀ K, oscWeight mesh c K ≤ B) :
    ∑ K, etaR mesh c (DiscreteStepApprox.ofExactLinear c 0) n_prev 0 0 K ^ 2 ≤
      (B * ‖h01ValueL n_prev‖) ^ 2 := by
  let approx := DiscreteStepApprox.ofExactLinear c 0
  have hK_le : ∀ K, etaR mesh c approx n_prev 0 0 K ^ 2 ≤
      B ^ 2 * cellL2Norm (mesh.cell K) (h01ValueL n_prev) ^ 2 := fun K => by
    have hae : cellResidualIntegrand c approx n_prev 0 0
        =ᵐ[volume.restrict (mesh.cell K : Set (Euc d))] h01ValueL n_prev :=
      (coeFn_zero_scalar_cell mesh K).mono fun x hx0 => by
        rw [cellResidualIntegrand_apply]; dsimp only [approx]
        rw [DiscreteStepApprox.ofExactLinear_f_h, DiscreteStepApprox.ofExactLinear_r_h,
          DiscreteStepApprox.ofExactLinear_Φ_h_apply, map_zero, hx0]; ring
    have heta_le : etaR mesh c approx n_prev 0 0 K ≤
        B * cellL2Norm (mesh.cell K) (h01ValueL n_prev) := by
      rw [etaR_def, cellL2Norm_congr_ae hae]
      exact mul_le_mul_of_nonneg_right (hw K) (cellL2Norm_nonneg _ _)
    simpa only [mul_pow] using pow_le_pow_left₀ (etaR_nonneg mesh c approx n_prev 0 0 K) heta_le 2
  exact (Finset.sum_le_sum fun K _ => hK_le K).trans_eq (by
    rw [← Finset.mul_sum, sum_cellL2Norm_sq_eq_norm_sq mesh (h01ValueL n_prev)]; ring)

private lemma exists_pos_nat_div_sq_lt {C V E : ℝ} (hC : 0 < C) (hV : 0 ≤ V) (hE : 0 < E) :
    ∃ N : ℕ, 0 < N ∧ ((C / (N : ℝ)) * V) ^ 2 < E := by
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (C * V / Real.sqrt E + 1)
  have hnn : 0 ≤ C * V / Real.sqrt E := div_nonneg (mul_nonneg hC.le hV) (Real.sqrt_nonneg E)
  have hN : 0 < N := by exact_mod_cast lt_trans zero_lt_one (by linarith : (1 : ℝ) < (N : ℝ))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlt_sqrt : (C / (N : ℝ)) * V < Real.sqrt E := by
    have h1 : C * V / Real.sqrt E < (N : ℝ) := by linarith
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hE)] at h1
    rw [div_mul_eq_mul_div, div_lt_iff₀ hN_pos]; linarith
  refine ⟨N, hN, ?_⟩
  simpa only [Real.sq_sqrt hE.le] using pow_lt_pow_left₀ hlt_sqrt
    (mul_nonneg (div_nonneg hC.le hN_pos.le) hV) two_ne_zero

private lemma oscWeight_unitCubeRectMesh_le (c : StepCoeff 3 unitCube3D) (N : ℕ) (hN : 0 < N)
    (K : Fin 3 → Fin N) :
    oscWeight (unitCubeRectMesh N hN).toConvexMesh c K ≤
      ((1 / Real.sqrt (c.τ * c.G)) * (Real.sqrt 3 / Real.pi)) / (N : ℝ) := by
  rw [oscWeight_def]
  refine (min_le_right _ _).trans_eq ?_
  rw [RectMesh.toConvexMesh_elemDiam, elemDiam_unitCubeRectMesh N hN K]; ring

private lemma prev_step_mismatch_of_coeff (c : StepCoeff 3 unitCube3D) (a : NonlinearAssum c) :
    let approx := DiscreteStepApprox.ofExactLinear c 0
    ∃ (n_prev n_curr : H01 3 unitCube3D) (N : ℕ) (hN : 0 < N),
      let mesh := (unitCubeRectMesh N hN).toConvexMesh
      n_prev ∈ H01Nonneg 3 unitCube3D ∧ n_prev ≠ 0 ∧
      IsWeakTimeDiscreteStepSol c a n_prev n_curr ∧
      IsEquilibratedFlux mesh c approx 0 0 0 ∧
      (∀ K, etaRData mesh c approx 0 K = 0 ∧ etaDF mesh c approx 0 0 K = 0 ∧
        etaG mesh c approx 0 K = 0) ∧
      ∑ K, etaR mesh c approx n_prev 0 0 K ^ 2 <
        energyNorm c (n_curr - 0) ^ 2 + errorSemiMetric c a n_curr 0 := by
  obtain ⟨n_prev, hn_cone, hn_ne, n_curr, hn_sol, hncurr_ne⟩ :=
    exists_nonzero_step_sol_unitCube3D c a
  have hE_pos : 0 < energyNorm c (n_curr - 0) ^ 2 + errorSemiMetric c a n_curr 0 := by
    rw [sub_zero]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (energyNorm_pos_of_ne_zero c hncurr_ne))
      (errorSemiMetric_nonneg c a n_curr 0)
  have hC_pos : 0 < (1 / Real.sqrt (c.τ * c.G)) * (Real.sqrt 3 / Real.pi) := by
    have := c.τ_pos; have := c.G_pos; have := Real.pi_pos; positivity
  obtain ⟨N, hN, hsq_lt⟩ := exists_pos_nat_div_sq_lt hC_pos (norm_nonneg (h01ValueL n_prev)) hE_pos
  obtain ⟨heq, hzero_loc⟩ := exactLinear_zero_equilibrated (unitCubeRectMesh N hN).toConvexMesh c
  refine ⟨n_prev, n_curr, N, hN, hn_cone, hn_ne, hn_sol, heq, hzero_loc,
    lt_of_le_of_lt (sum_etaR_sq_exactLinear_zero_le (unitCubeRectMesh N hN).toConvexMesh c n_prev
      (oscWeight_unitCubeRectMesh_le c N hN)) hsq_lt⟩

/-- **Counterexample on $\Omega = (0, 1)^3$ refuting the $n^{k-1}$ vs. $s_h^{k-1}$ equilibration
mismatch**: on `benchmarkStepCoeff3D` and `benchmarkNonlinearAssum3D`, setting $s_h^{k-1} = 0$,
$s_h^k = 0$, and $\boldsymbol{\sigma}_h^k = 0$ satisfies cellwise flux equilibration for every
uniform grid `(unitCubeRectMesh N hN).toConvexMesh`, yet as $N$ grows the elementwise residual sum
$\sum_K (\eta_{\mathrm{R}, K}^k)^2$ (evaluated with $n^{k-1} \ne 0$) becomes strictly smaller than
the positive step-$k$ error $\vertiii{n^k - 0}_k^2 + \mathcal{J}^k(n^k, 0)$. -/
theorem erratum_first_estimate_prev_step_mismatch_unitCube3D :
    let c := benchmarkStepCoeff3D
    let a := benchmarkNonlinearAssum3D
    let approx := DiscreteStepApprox.ofExactLinear c 0
    ∃ (n_prev n_curr : H01 3 unitCube3D) (N : ℕ) (hN : 0 < N),
      let mesh := (unitCubeRectMesh N hN).toConvexMesh
      n_prev ∈ H01Nonneg 3 unitCube3D ∧ n_prev ≠ 0 ∧
      IsWeakTimeDiscreteStepSol c a n_prev n_curr ∧
      IsEquilibratedFlux mesh c approx 0 0 0 ∧
      (∀ K, etaRData mesh c approx 0 K = 0 ∧ etaDF mesh c approx 0 0 K = 0 ∧
        etaG mesh c approx 0 K = 0) ∧
      ∑ K, etaR mesh c approx n_prev 0 0 K ^ 2 <
        energyNorm c (n_curr - 0) ^ 2 + errorSemiMetric c a n_curr 0 :=
  prev_step_mismatch_of_coeff benchmarkStepCoeff3D benchmarkNonlinearAssum3D

end Papers.arxiv_2102_04746
