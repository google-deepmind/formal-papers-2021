module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Marguet, Elisabeth Agoritsas,
   Léonie Canet, Vivien Lecomte, "Supersymmetries in non-equilibrium Langevin dynamics",
   arXiv:2101.08766 (v4), https://arxiv.org/abs/2101.08766, DOI:
   https://doi.org/10.1103/PhysRevE.104.044120. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08766.DiscreteSusyPathIntegral

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Adjoint Discrete SUSY Path Integrals and Parisi–Sourlas Ward Identities

Finite-dimensional Berezin–Lebesgue path-integral calculus for the factorized adjoint SUSY
action (`arXiv:2101.08766v4`):

- **Adjoint discrete factorized SUSY action (`corrAdjSusyWeight`)**:
  unconditional $\mathrm{PS}_1$ and $\mathrm{PS}_2$ invariance
  (`corrPs1DerivDisc_corrAdjSusyWeight_eq_zero`, `corrPs2DerivDisc_corrAdjSusyWeight_eq_zero`),
  derived Ward identities (`pathExpectation_corrPs1_ward`, `pathExpectation_corrPs1_ward_mul_D`,
  `pathExpectation_corrPs2_ward`, Eqs. 15–16 & 29–30), block-triangular adjoint Grassmann
  causality (`adjoint_causal_grassmann_eq_zero`), and causal modified FDRs
  (`adjoint_modified_fdr_driving_of_causal`, `adjoint_modified_fdr_potential_of_causal`).
-/

public section

open scoped ExteriorAlgebra Matrix
open MeasureTheory Superalgebra CliffordAlgebra

namespace Papers.arxiv_2101_08766

/-! ### 1. Adjoint discrete factorized SUSY action and PS₁, PS₂ Ward identities -/

section AdjointDiscreteSUSY

/-- Adjoint discrete factorized bosonic exponent
`i ∑_p k_p (u_p + (D gradH)_p) + T ∑_{p,q} D_{pq} k_p k_q - T⁻¹ ∑_p u_p gradH_p`. -/
noncomputable def corrAdjSusyBos (K : ℕ) (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ) (h k : Fin K → ℝ) : ℂ :=
  Complex.I * (∑ p : Fin K, (k p : ℂ) * ((u h p : ℂ) +
    ∑ q : Fin K, (D p q : ℂ) * (gradH h q : ℂ))) +
    (T : ℂ) * ∑ p : Fin K, ∑ q : Fin K, (D p q : ℂ) * (k p : ℂ) * (k q : ℂ) -
    ((T : ℂ)⁻¹) * ∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ)

theorem corrAdjSusyBos_def (K : ℕ) (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ) (h k : Fin K → ℝ) :
    corrAdjSusyBos K D T u gradH h k =
      Complex.I * (∑ p : Fin K, (k p : ℂ) * ((u h p : ℂ) +
        ∑ q : Fin K, (D p q : ℂ) * (gradH h q : ℂ))) +
        (T : ℂ) * ∑ p : Fin K, ∑ q : Fin K, (D p q : ℂ) * (k p : ℂ) * (k q : ℂ) -
        ((T : ℂ)⁻¹) * ∑ p : Fin K, (u h p : ℂ) * (gradH h p : ℂ) := by
  rw [corrAdjSusyBos]

/-- Adjoint discrete Grassmann matrix `B_{rq}(h) = ∂_{h_r} ((D gradH)_q - u_q)`. -/
noncomputable def corrAdjSusyMat (K : ℕ) (D : Matrix (Fin K) (Fin K) ℝ)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ) (h : Fin K → ℝ) :
    Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun r q ↦
    ∑ l : Fin K, (D q l : ℂ) * (fderiv ℝ (fun v ↦ gradH v l) h (Pi.single r 1) : ℂ) -
      (fderiv ℝ (fun v ↦ u v q) h (Pi.single r 1) : ℂ)

theorem corrAdjSusyMat_def (K : ℕ) (D : Matrix (Fin K) (Fin K) ℝ)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ) (h : Fin K → ℝ) :
    corrAdjSusyMat K D u gradH h = Matrix.of fun r q ↦
      ∑ l : Fin K, (D q l : ℂ) * (fderiv ℝ (fun v ↦ gradH v l) h (Pi.single r 1) : ℂ) -
        (fderiv ℝ (fun v ↦ u v q) h (Pi.single r 1) : ℂ) := by
  rw [corrAdjSusyMat]

/-- Full adjoint discrete factorized SUSY action `S_SUSY†`. -/
noncomputable def corrAdjSusyAction (K : ℕ) (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ) (h k : Fin K → ℝ) : ComplexGrassmannAlgebra K :=
  algebraMap ℂ (ComplexGrassmannAlgebra K) (corrAdjSusyBos K D T u gradH h k) -
    ∑ r : Fin K, ∑ q : Fin K,
      corrAdjSusyMat K D u gradH h r q • (grassmannConjGen K r * grassmannGen K q)

/-- Adjoint discrete factorized SUSY path-integral weight `exp(-S_SUSY†)`. -/
noncomputable def corrAdjSusyWeight (K : ℕ) (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ) (h k : Fin K → ℝ) : ComplexGrassmannAlgebra K :=
  grassmannEvenExp K (-corrAdjSusyAction K D T u gradH h k)

private lemma corrAdjSusyAction_eq_add_neg {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ) (h k : Fin K → ℝ) :
    corrAdjSusyAction K D T u gradH h k =
      algebraMap ℂ (ComplexGrassmannAlgebra K) (corrAdjSusyBos K D T u gradH h k) +
        ∑ r : Fin K, ∑ q : Fin K,
          (-corrAdjSusyMat K D u gradH h r q) • (grassmannConjGen K r * grassmannGen K q) := by
  simp only [corrAdjSusyAction, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem corrAdjSusyWeight_eq_smul_exp {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ) (h k : Fin K → ℝ) :
    corrAdjSusyWeight K D T u gradH h k =
      Complex.exp (-corrAdjSusyBos K D T u gradH h k) • grassmannExp K
        (∑ r : Fin K, ∑ q : Fin K,
          corrAdjSusyMat K D u gradH h r q • (grassmannConjGen K r * grassmannGen K q)) := by
  have hbody : grassmannBody K
      (∑ r : Fin K, ∑ q : Fin K,
        corrAdjSusyMat K D u gradH h r q • (grassmannConjGen K r * grassmannGen K q)) = 0 := by
    simp
  rw [corrAdjSusyWeight, corrAdjSusyAction, neg_sub, sub_eq_add_neg, add_comm, ← map_neg]
  exact grassmannEvenExp_algebraMap_add (-corrAdjSusyBos K D T u gradH h k) hbody

/-- Correlated discrete `PS₁` odd superderivation:
`δ h_p = T barΨ_p`, `δ k_p = -i ∑_r ∂_{h_r}(D⁻¹ u)_p barΨ_r`,
`δ Ψ_q = (D⁻¹ u)_q - i T k_q`, `δ barΨ_p = 0`. -/
noncomputable def corrPs1DerivDisc (K : ℕ) (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (u : (Fin K → ℝ) → Fin K → ℝ) : OddSuperderiv K where
  cH p := (T : ℂ) • grassmannConjGen K p
  cK p h := (-Complex.I) • ∑ r : Fin K,
    (∑ l : Fin K, (D⁻¹ p l : ℂ) * (fderiv ℝ (fun v ↦ u v l) h (Pi.single r 1) : ℂ)) •
      grassmannConjGen K r
  cPsi q h k := (∑ l : Fin K, (D⁻¹ q l : ℂ) * (u h l : ℂ)) - Complex.I * (T : ℂ) * (k q : ℂ)
  cPsiBar _ _ _ := 0
  hcH_odd p := Submodule.smul_mem _ _ (grassmannConjGen_mem_one K p)
  hcK_odd _ _ := Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ ↦
    Submodule.smul_mem _ _ (grassmannConjGen_mem_one K r))

/-- Correlated discrete `PS₂` odd superderivation:
`δ h_p = T barΨ_p`, `δ k_p = -i ∑_r ∂_{h_r}(gradH_p) barΨ_r`,
`δ Ψ_q = -(gradH_q - i T k_q)`, `δ barΨ_p = 0`. -/
noncomputable def corrPs2DerivDisc (K : ℕ) (T : ℝ)
    (gradH : (Fin K → ℝ) → Fin K → ℝ) : OddSuperderiv K where
  cH p := (T : ℂ) • grassmannConjGen K p
  cK p h := (-Complex.I) • ∑ r : Fin K,
    (fderiv ℝ (fun v ↦ gradH v p) h (Pi.single r 1) : ℂ) • grassmannConjGen K r
  cPsi q h k := -((gradH h q : ℂ) - Complex.I * (T : ℂ) * (k q : ℂ))
  cPsiBar _ _ _ := 0
  hcH_odd p := Submodule.smul_mem _ _ (grassmannConjGen_mem_one K p)
  hcK_odd _ _ := Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ ↦
    Submodule.smul_mem _ _ (grassmannConjGen_mem_one K r))
@[simp] theorem corrPs1DerivDisc_cH {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (u : (Fin K → ℝ) → Fin K → ℝ) (p : Fin K) :
    (corrPs1DerivDisc K D T u).cH p = (T : ℂ) • grassmannConjGen K p := (rfl)
@[simp] theorem corrPs1DerivDisc_cK {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (u : (Fin K → ℝ) → Fin K → ℝ) (p : Fin K) (h : Fin K → ℝ) :
    (corrPs1DerivDisc K D T u).cK p h = (-Complex.I) • ∑ r, (∑ l, (D⁻¹ p l : ℂ) *
      (fderiv ℝ (fun v ↦ u v l) h (Pi.single r 1) : ℂ)) • grassmannConjGen K r := (rfl)
@[simp] theorem corrPs2DerivDisc_cH {K : ℕ} (T : ℝ) (gradH : (Fin K → ℝ) → Fin K → ℝ) (p : Fin K) :
    (corrPs2DerivDisc K T gradH).cH p = (T : ℂ) • grassmannConjGen K p := (rfl)
@[simp] theorem corrPs2DerivDisc_cK {K : ℕ} (T : ℝ) (gradH : (Fin K → ℝ) → Fin K → ℝ)
    (p : Fin K) (h : Fin K → ℝ) : (corrPs2DerivDisc K T gradH).cK p h = (-Complex.I) • ∑ r,
      (fderiv ℝ (fun v ↦ gradH v p) h (Pi.single r 1) : ℂ) • grassmannConjGen K r := (rfl)

private lemma differentiableAt_corrAdjSusyBos_h {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    {u gradH : (Fin K → ℝ) → Fin K → ℝ} {h k : Fin K → ℝ}
    (hu : ∀ p, DifferentiableAt ℝ (fun v ↦ u v p) h)
    (hgradH : ∀ p, DifferentiableAt ℝ (fun v ↦ gradH v p) h) :
    DifferentiableAt ℝ (fun v ↦ corrAdjSusyBos K D T u gradH v k) h := by
  have huc (p : Fin K) : DifferentiableAt ℝ (fun v ↦ (u v p : ℂ)) h :=
    Complex.ofRealCLM.differentiableAt.comp h (hu p)
  have hgc (p : Fin K) : DifferentiableAt ℝ (fun v ↦ (gradH v p : ℂ)) h :=
    Complex.ofRealCLM.differentiableAt.comp h (hgradH p)
  refine (((DifferentiableAt.fun_sum fun p _ ↦
    (differentiableAt_const _).mul ((huc p).add (DifferentiableAt.fun_sum fun q _ ↦
      (differentiableAt_const _).mul (hgc q)))).const_mul _).add
      (differentiableAt_const _)).sub
    ((DifferentiableAt.fun_sum fun p _ ↦ (huc p).mul (hgc p)).const_mul _)

private lemma fderiv_corrAdjSusyBos_h {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    {u gradH : (Fin K → ℝ) → Fin K → ℝ} {h k : Fin K → ℝ} (r : Fin K)
    (hu : ∀ p, DifferentiableAt ℝ (fun v ↦ u v p) h)
    (hgradH : ∀ p, DifferentiableAt ℝ (fun v ↦ gradH v p) h) :
    fderiv ℝ (fun v ↦ corrAdjSusyBos K D T u gradH v k) h (Pi.single r 1) =
      Complex.I * ∑ p : Fin K, (k p : ℂ) * ((fderiv ℝ (fun v ↦ u v p) h (Pi.single r 1) : ℂ) +
        ∑ q : Fin K, (D p q : ℂ) * (fderiv ℝ (fun v ↦ gradH v q) h (Pi.single r 1) : ℂ)) -
      ((T : ℂ)⁻¹) * ∑ p : Fin K,
        ((fderiv ℝ (fun v ↦ u v p) h (Pi.single r 1) : ℂ) * (gradH h p : ℂ) +
          (u h p : ℂ) * (fderiv ℝ (fun v ↦ gradH v p) h (Pi.single r 1) : ℂ)) := by
  have huc (p : Fin K) : DifferentiableAt ℝ (fun v ↦ (u v p : ℂ)) h :=
    Complex.ofRealCLM.differentiableAt.comp h (hu p)
  have hgc (p : Fin K) : DifferentiableAt ℝ (fun v ↦ (gradH v p : ℂ)) h :=
    Complex.ofRealCLM.differentiableAt.comp h (hgradH p)
  have hfd_u (p : Fin K) : fderiv ℝ (fun v ↦ (u v p : ℂ)) h (Pi.single r 1) =
      (fderiv ℝ (fun v ↦ u v p) h (Pi.single r 1) : ℂ) := by
    change fderiv ℝ (Complex.ofRealCLM ∘ fun v ↦ u v p) h (Pi.single r 1) = _
    rw [fderiv_comp h Complex.ofRealCLM.differentiableAt (hu p),
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM.fderiv]; rfl
  have hfd_g (p : Fin K) : fderiv ℝ (fun v ↦ (gradH v p : ℂ)) h (Pi.single r 1) =
      (fderiv ℝ (fun v ↦ gradH v p) h (Pi.single r 1) : ℂ) := by
    change fderiv ℝ (Complex.ofRealCLM ∘ fun v ↦ gradH v p) h (Pi.single r 1) = _
    rw [fderiv_comp h Complex.ofRealCLM.differentiableAt (hgradH p),
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM.fderiv]; rfl
  have hsum1 (p : Fin K) : DifferentiableAt ℝ
      (fun v ↦ (k p : ℂ) * ((u v p : ℂ) + ∑ q : Fin K, (D p q : ℂ) * (gradH v q : ℂ))) h :=
    (differentiableAt_const _).mul ((huc p).add (DifferentiableAt.fun_sum fun q _ ↦
      (differentiableAt_const _).mul (hgc q)))
  have hd1' : DifferentiableAt ℝ (fun v ↦ ∑ p : Fin K, (k p : ℂ) *
      ((u v p : ℂ) + ∑ q : Fin K, (D p q : ℂ) * (gradH v q : ℂ))) h :=
    DifferentiableAt.fun_sum fun p _ ↦ hsum1 p
  have hd2' : DifferentiableAt ℝ (fun v ↦ ∑ p : Fin K, (u v p : ℂ) * (gradH v p : ℂ)) h :=
    DifferentiableAt.fun_sum fun p _ ↦ (huc p).mul (hgc p)
  have hfsub : fderiv ℝ (fun v ↦ (Complex.I * ∑ p : Fin K, (k p : ℂ) *
      ((u v p : ℂ) + ∑ q : Fin K, (D p q : ℂ) * (gradH v q : ℂ)) +
      (T : ℂ) * ∑ p : Fin K, ∑ q : Fin K, (D p q : ℂ) * (k p : ℂ) * (k q : ℂ)) -
      ((T : ℂ)⁻¹) * ∑ p : Fin K, (u v p : ℂ) * (gradH v p : ℂ)) h =
      fderiv ℝ (fun v ↦ Complex.I * ∑ p : Fin K, (k p : ℂ) *
        ((u v p : ℂ) + ∑ q : Fin K, (D p q : ℂ) * (gradH v q : ℂ)) +
        (T : ℂ) * ∑ p : Fin K, ∑ q : Fin K, (D p q : ℂ) * (k p : ℂ) * (k q : ℂ)) h -
      fderiv ℝ (fun v ↦ ((T : ℂ)⁻¹) * ∑ p : Fin K, (u v p : ℂ) * (gradH v p : ℂ)) h :=
    fderiv_fun_sub ((hd1'.const_mul _).add (differentiableAt_const _)) (hd2'.const_mul _)
  have hfadd : fderiv ℝ (fun v ↦ Complex.I * ∑ p : Fin K, (k p : ℂ) *
      ((u v p : ℂ) + ∑ q : Fin K, (D p q : ℂ) * (gradH v q : ℂ)) +
      (T : ℂ) * ∑ p : Fin K, ∑ q : Fin K, (D p q : ℂ) * (k p : ℂ) * (k q : ℂ)) h =
      fderiv ℝ (fun v ↦ Complex.I * ∑ p : Fin K, (k p : ℂ) *
        ((u v p : ℂ) + ∑ q : Fin K, (D p q : ℂ) * (gradH v q : ℂ))) h :=
    fderiv_add_const _
  have hfs1 : fderiv ℝ (fun v ↦ ∑ p : Fin K, (k p : ℂ) *
      ((u v p : ℂ) + ∑ q : Fin K, (D p q : ℂ) * (gradH v q : ℂ))) h =
      ∑ p : Fin K, fderiv ℝ (fun v ↦ (k p : ℂ) *
        ((u v p : ℂ) + ∑ q : Fin K, (D p q : ℂ) * (gradH v q : ℂ))) h :=
    fderiv_fun_sum fun p _ ↦ hsum1 p
  have hfs2 : fderiv ℝ (fun v ↦ ∑ p : Fin K, (u v p : ℂ) * (gradH v p : ℂ)) h =
      ∑ p : Fin K, fderiv ℝ (fun v ↦ (u v p : ℂ) * (gradH v p : ℂ)) h :=
    fderiv_fun_sum fun p _ ↦ (huc p).mul (hgc p)
  dsimp only [corrAdjSusyBos]
  rw [hfsub, sub_apply, hfadd, fderiv_const_mul hd1', fderiv_const_mul hd2',
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hfs1, hfs2, sum_apply, sum_apply]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hq_diff : DifferentiableAt ℝ (fun v ↦ ∑ q : Fin K, (D p q : ℂ) * (gradH v q : ℂ)) h :=
      DifferentiableAt.fun_sum fun q _ ↦ (differentiableAt_const _).mul (hgc q)
    have hfq : fderiv ℝ (fun v ↦ ∑ q : Fin K, (D p q : ℂ) * (gradH v q : ℂ)) h =
        ∑ q : Fin K, fderiv ℝ (fun v ↦ (D p q : ℂ) * (gradH v q : ℂ)) h :=
      fderiv_fun_sum fun q _ ↦ (differentiableAt_const _).mul (hgc q)
    have hadd_p : DifferentiableAt ℝ
        (fun v ↦ (u v p : ℂ) + ∑ q : Fin K, (D p q : ℂ) * (gradH v q : ℂ)) h :=
      (huc p).add hq_diff
    rw [fderiv_const_mul hadd_p, smul_apply, smul_eq_mul,
      fderiv_fun_add (huc p) hq_diff, add_apply, hfd_u p, hfq, sum_apply]
    congr 2
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [fderiv_const_mul (hgc q), smul_apply, smul_eq_mul, hfd_g q]
  · congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [fderiv_fun_mul (huc p) (hgc p), add_apply,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hfd_u p, hfd_g p]
    ring

private lemma differentiableAt_corrAdjSusyBos_k {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ) (h k : Fin K → ℝ) :
    DifferentiableAt ℝ (fun v ↦ corrAdjSusyBos K D T u gradH h v) k := by
  have hkcoord (p : Fin K) : DifferentiableAt ℝ (fun v : Fin K → ℝ ↦ (v p : ℂ)) k :=
    Complex.ofRealCLM.differentiableAt.comp k (differentiableAt_pi.mp differentiableAt_id p)
  exact (((DifferentiableAt.fun_sum fun p _ ↦ (hkcoord p).mul_const _).const_mul _).add
    ((DifferentiableAt.fun_sum fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦
      ((differentiableAt_const _).mul (hkcoord p)).mul (hkcoord q)).const_mul _)).sub
    (differentiableAt_const _)

private lemma fderiv_corrAdjSusyBos_k {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ} (hD : D.IsSymm)
    (T : ℝ) (u gradH : (Fin K → ℝ) → Fin K → ℝ) (h k : Fin K → ℝ) (r : Fin K) :
    fderiv ℝ (fun v ↦ corrAdjSusyBos K D T u gradH h v) k (Pi.single r 1) =
      Complex.I * ((u h r : ℂ) + ∑ q : Fin K, (D r q : ℂ) * (gradH h q : ℂ)) +
        (2 : ℂ) * (T : ℂ) * ∑ q : Fin K, (D r q : ℂ) * (k q : ℂ) := by
  have hkcoord (p : Fin K) : DifferentiableAt ℝ (fun v : Fin K → ℝ ↦ (v p : ℂ)) k :=
    Complex.ofRealCLM.differentiableAt.comp k (differentiableAt_pi.mp differentiableAt_id p)
  have hfd_coord (p : Fin K) :
      fderiv ℝ (fun v : Fin K → ℝ ↦ (v p : ℂ)) k (Pi.single r 1) =
        if p = r then (1 : ℂ) else 0 := by
    have hlin : (fun v : Fin K → ℝ ↦ (v p : ℂ)) =
        Complex.ofRealCLM.comp (ContinuousLinearMap.proj p) := rfl
    rw [hlin, ContinuousLinearMap.fderiv]
    simp [Pi.single_apply, eq_comm, apply_ite Complex.ofReal]
  have hd1' : DifferentiableAt ℝ (fun v ↦ ∑ p : Fin K, (v p : ℂ) *
      ((u h p : ℂ) + ∑ q, (D p q : ℂ) * (gradH h q : ℂ))) k :=
    DifferentiableAt.fun_sum fun p _ ↦ (hkcoord p).mul_const _
  have hd2' : DifferentiableAt ℝ
      (fun v ↦ ∑ p : Fin K, ∑ q : Fin K, (D p q : ℂ) * (v p : ℂ) * (v q : ℂ)) k :=
    DifferentiableAt.fun_sum fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦
      ((differentiableAt_const _).mul (hkcoord p)).mul (hkcoord q)
  have hfs1 : fderiv ℝ (fun v ↦ ∑ p : Fin K, (v p : ℂ) *
      ((u h p : ℂ) + ∑ q, (D p q : ℂ) * (gradH h q : ℂ))) k =
      ∑ p : Fin K, fderiv ℝ (fun v ↦ (v p : ℂ) *
        ((u h p : ℂ) + ∑ q, (D p q : ℂ) * (gradH h q : ℂ))) k :=
    fderiv_fun_sum fun p _ ↦ (hkcoord p).mul_const _
  have hfs2 : fderiv ℝ (fun v ↦ ∑ p : Fin K, ∑ q : Fin K,
      (D p q : ℂ) * (v p : ℂ) * (v q : ℂ)) k =
      ∑ p : Fin K, fderiv ℝ (fun v ↦ ∑ q : Fin K, (D p q : ℂ) * (v p : ℂ) * (v q : ℂ)) k :=
    fderiv_fun_sum fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦
      ((differentiableAt_const _).mul (hkcoord p)).mul (hkcoord q)
  dsimp only [corrAdjSusyBos]
  rw [fderiv_sub_const, fderiv_fun_add (hd1'.const_mul Complex.I) (hd2'.const_mul (T : ℂ)),
    add_apply, fderiv_const_mul hd1', fderiv_const_mul hd2',
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hfs1, hfs2, sum_apply, sum_apply]
  have hs1 : (∑ p : Fin K, fderiv ℝ (fun v ↦ (v p : ℂ) * ((u h p : ℂ) +
      ∑ q, (D p q : ℂ) * (gradH h q : ℂ))) k (Pi.single r 1)) =
      (u h r : ℂ) + ∑ q : Fin K, (D r q : ℂ) * (gradH h q : ℂ) := by
    have hterm (p : Fin K) :
        fderiv ℝ (fun v ↦ (v p : ℂ) * ((u h p : ℂ) + ∑ q, (D p q : ℂ) * (gradH h q : ℂ)))
          k (Pi.single r 1) = (if p = r then (1 : ℂ) else 0) *
            ((u h p : ℂ) + ∑ q, (D p q : ℂ) * (gradH h q : ℂ)) := by
      rw [fderiv_mul_const (hkcoord p), smul_apply, smul_eq_mul, hfd_coord p, mul_comm]
    simp [hterm]
  have hs2 : (∑ p : Fin K, fderiv ℝ (fun v ↦ ∑ q, (D p q : ℂ) * (v p : ℂ) * (v q : ℂ)) k
      (Pi.single r 1)) = 2 * ∑ q : Fin K, (D r q : ℂ) * (k q : ℂ) := by
    have hinner (p : Fin K) :
        fderiv ℝ (fun v ↦ ∑ q, (D p q : ℂ) * (v p : ℂ) * (v q : ℂ)) k (Pi.single r 1) =
          ∑ q : Fin K, ((D p q : ℂ) * (if p = r then (1 : ℂ) else 0) * (k q : ℂ) +
            (D p q : ℂ) * (k p : ℂ) * (if q = r then (1 : ℂ) else 0)) := by
      have hp_diff (q : Fin K) : DifferentiableAt ℝ (fun v ↦ (D p q : ℂ) * (v p : ℂ)) k :=
        (hkcoord p).const_mul _
      have hfq : fderiv ℝ (fun v ↦ ∑ q : Fin K, (D p q : ℂ) * (v p : ℂ) * (v q : ℂ)) k =
          ∑ q : Fin K, fderiv ℝ (fun v ↦ (D p q : ℂ) * (v p : ℂ) * (v q : ℂ)) k :=
        fderiv_fun_sum fun q _ ↦ (hp_diff q).mul (hkcoord q)
      rw [hfq, sum_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [fderiv_fun_mul (hp_diff q) (hkcoord q),
        add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        fderiv_const_mul (hkcoord p), smul_apply, smul_eq_mul,
        hfd_coord p, hfd_coord q]
      ring
    simp_rw [hinner, Finset.sum_add_distrib]
    have hA : (∑ p : Fin K, ∑ q : Fin K, (D p q : ℂ) * (if p = r then 1 else 0) * (k q : ℂ)) =
        ∑ q : Fin K, (D r q : ℂ) * (k q : ℂ) := by
      refine (Finset.sum_eq_single r (fun p _ hp ↦ ?_) (by simp)).trans (by simp)
      simp [hp]
    have hB : (∑ p : Fin K, ∑ q : Fin K, (D p q : ℂ) * (k p : ℂ) * (if q = r then 1 else 0)) =
        ∑ p : Fin K, (D r p : ℂ) * (k p : ℂ) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hsym : D p r = D r p := (congrFun (congrFun hD.eq p) r).symm
      simp [hsym]
    rw [hA, hB, two_mul]
  rw [hs1, hs2]
  ring

private lemma sum_odd_conjCubic_symm_eq_zero {K : ℕ} (C : Fin K → Fin K → Fin K → ℂ)
    (hC : ∀ p q r, C p q r = C r q p) :
    ∑ r : Fin K, grassmannConjGen K r * ∑ p : Fin K, ∑ q : Fin K,
      C p q r • (grassmannConjGen K p * grassmannGen K q) = 0 := by
  have heq : (∑ r : Fin K, grassmannConjGen K r * ∑ p : Fin K, ∑ q : Fin K,
      C p q r • (grassmannConjGen K p * grassmannGen K q)) =
      ∑ q : Fin K, (∑ r : Fin K, ∑ p : Fin K,
        C p q r • (grassmannConjGen K r * grassmannConjGen K p)) * grassmannGen K q := by
    simp_rw [Finset.mul_sum, mul_smul_comm, ← mul_assoc]
    calc (∑ r : Fin K, ∑ p : Fin K, ∑ q : Fin K,
          C p q r • ((grassmannConjGen K r * grassmannConjGen K p) * grassmannGen K q))
        = ∑ r : Fin K, ∑ q : Fin K, ∑ p : Fin K,
            C p q r • ((grassmannConjGen K r * grassmannConjGen K p) * grassmannGen K q) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ q : Fin K, ∑ r : Fin K, ∑ p : Fin K,
            (C p q r • (grassmannConjGen K r * grassmannConjGen K p)) * grassmannGen K q := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦
            Finset.sum_congr rfl fun p _ ↦ ?_
          rw [smul_mul_assoc]
      _ = ∑ q : Fin K, (∑ r : Fin K, ∑ p : Fin K,
            C p q r • (grassmannConjGen K r * grassmannConjGen K p)) * grassmannGen K q := by
          simp_rw [← Finset.sum_mul]
  rw [heq]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  have hzero : (∑ r : Fin K, ∑ p : Fin K,
      C p q r • (grassmannConjGen K r * grassmannConjGen K p)) = 0 := by
    have hneg : (∑ r : Fin K, ∑ p : Fin K,
        C p q r • (grassmannConjGen K r * grassmannConjGen K p)) =
        -(∑ r : Fin K, ∑ p : Fin K,
          C p q r • (grassmannConjGen K r * grassmannConjGen K p)) := by
      calc (∑ r : Fin K, ∑ p : Fin K, C p q r • (grassmannConjGen K r * grassmannConjGen K p))
          = ∑ p : Fin K, ∑ r : Fin K, C p q r • (grassmannConjGen K r * grassmannConjGen K p) :=
            Finset.sum_comm
        _ = ∑ p : Fin K, ∑ r : Fin K,
              -(C r q p • (grassmannConjGen K p * grassmannConjGen K r)) := by
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
            rw [grassmannConjGen_mul_comm K r p, smul_neg, hC p q r]
        _ = -(∑ r : Fin K, ∑ p : Fin K,
              C p q r • (grassmannConjGen K r * grassmannConjGen K p)) := by
            simp_rw [Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) • (∑ r : Fin K, ∑ p : Fin K,
        C p q r • (grassmannConjGen K r * grassmannConjGen K p)) = 0 := by
      rw [two_smul]
      conv_lhs => lhs; rw [hneg]
      rw [neg_add_cancel]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [hzero, zero_mul]

private lemma corrAdjSusyMat_diff_at {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ)
    {u gradH : (Fin K → ℝ) → Fin K → ℝ} {h : Fin K → ℝ} (p q : Fin K)
    (hu₂ : ∀ a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h)
    (hgradH₂ : ∀ a b, DifferentiableAt ℝ
      (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h) :
    DifferentiableAt ℝ (fun v ↦ corrAdjSusyMat K D u gradH v p q) h :=
  (DifferentiableAt.fun_sum fun l _ ↦ (differentiableAt_const _).mul
    (Complex.ofRealCLM.differentiableAt.comp h (hgradH₂ l p))).sub
    (Complex.ofRealCLM.differentiableAt.comp h (hu₂ q p))

private lemma corrAdjSusyWeight_diff_h {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    {u gradH : (Fin K → ℝ) → Fin K → ℝ} {h k : Fin K → ℝ}
    (hu : ∀ p, DifferentiableAt ℝ (fun v ↦ u v p) h)
    (hgradH : ∀ p, DifferentiableAt ℝ (fun v ↦ gradH v p) h)
    (hu₂ : ∀ a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h)
    (hgradH₂ : ∀ a b, DifferentiableAt ℝ
      (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h) :
    AlgDiffAt K (fun v ↦ corrAdjSusyWeight K D T u gradH v k) h := by
  have heq : (fun v ↦ corrAdjSusyWeight K D T u gradH v k) = fun v ↦ grassmannEvenExp K
      (-(algebraMap ℂ (ComplexGrassmannAlgebra K) (corrAdjSusyBos K D T u gradH v k) +
        ∑ p : Fin K, ∑ q : Fin K, (-corrAdjSusyMat K D u gradH v p q) •
          (grassmannConjGen K p * grassmannGen K q))) := by
    ext v; rw [corrAdjSusyWeight, corrAdjSusyAction_eq_add_neg]
  rw [heq]
  exact algDiffAt_grassmannEvenExp_neg (differentiableAt_corrAdjSusyBos_h D T hu hgradH)
    fun p q ↦ (corrAdjSusyMat_diff_at D p q hu₂ hgradH₂).neg

private lemma corrAdjSusyWeight_diff_k {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ) (h k : Fin K → ℝ) :
    AlgDiffAt K (fun v ↦ corrAdjSusyWeight K D T u gradH h v) k := by
  have heq : (fun v ↦ corrAdjSusyWeight K D T u gradH h v) = fun v ↦ grassmannEvenExp K
      (-(algebraMap ℂ (ComplexGrassmannAlgebra K) (corrAdjSusyBos K D T u gradH h v) +
        ∑ p : Fin K, ∑ q : Fin K, (-corrAdjSusyMat K D u gradH h p q) •
          (grassmannConjGen K p * grassmannGen K q))) := by
    ext v; rw [corrAdjSusyWeight, corrAdjSusyAction_eq_add_neg]
  rw [heq]
  exact algDiffAt_grassmannEvenExp_neg (differentiableAt_corrAdjSusyBos_k D T u gradH h k)
    fun _ _ ↦ differentiableAt_const _

private lemma dH_corrAdjSusyWeight {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    {u gradH : (Fin K → ℝ) → Fin K → ℝ} {h k : Fin K → ℝ} (r : Fin K)
    (hu : ∀ p, DifferentiableAt ℝ (fun v ↦ u v p) h)
    (hgradH : ∀ p, DifferentiableAt ℝ (fun v ↦ gradH v p) h)
    (hu₂ : ∀ a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h)
    (hgradH₂ : ∀ a b, DifferentiableAt ℝ
      (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h) :
    dH K r (corrAdjSusyWeight K D T u gradH) h k =
      -(algebraMap ℂ (ComplexGrassmannAlgebra K)
          (fderiv ℝ (fun v ↦ corrAdjSusyBos K D T u gradH v k) h (Pi.single r 1)) -
        ∑ p : Fin K, ∑ q : Fin K,
          fderiv ℝ (fun v ↦ corrAdjSusyMat K D u gradH v p q) h (Pi.single r 1) •
            (grassmannConjGen K p * grassmannGen K q)) *
        corrAdjSusyWeight K D T u gradH h k := by
  have hB (p q : Fin K) := corrAdjSusyMat_diff_at D p q hu₂ hgradH₂
  have hbos := differentiableAt_corrAdjSusyBos_h D T (k := k) hu hgradH
  have heq : (fun v ↦ corrAdjSusyWeight K D T u gradH v k) = fun v ↦ grassmannEvenExp K
      (-(algebraMap ℂ (ComplexGrassmannAlgebra K) (corrAdjSusyBos K D T u gradH v k) +
        ∑ p : Fin K, ∑ q : Fin K, (-corrAdjSusyMat K D u gradH v p q) •
          (grassmannConjGen K p * grassmannGen K q))) := by
    ext v; rw [corrAdjSusyWeight, corrAdjSusyAction_eq_add_neg]
  rw [dH_def, heq,
    coordPartialAlg_grassmannEvenExp_neg (A := fun p q v ↦ -corrAdjSusyMat K D u gradH v p q)
      r hbos fun p q ↦ (hB p q).neg,
    ← congrFun heq h]
  simp_rw [← corrAdjSusyAction_eq_add_neg]
  congr 2
  have hdiffM (p q : Fin K) : AlgDiffAt K (fun v ↦
      corrAdjSusyMat K D u gradH v p q • (grassmannConjGen K p * grassmannGen K q)) h :=
    algDiffAt_smul_const (hB p q) _
  dsimp only [corrAdjSusyAction]
  rw [coordPartialAlg_sub r (algDiffAt_algebraMap hbos)
    (algDiffAt_sum Finset.univ fun p _ ↦ algDiffAt_sum Finset.univ fun q _ ↦ hdiffM p q),
    coordPartialAlg_algebraMap r hbos]
  congr 1
  rw [coordPartialAlg_sum r Finset.univ fun p _ ↦ algDiffAt_sum Finset.univ fun q _ ↦ hdiffM p q]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coordPartialAlg_sum r Finset.univ fun q _ ↦ hdiffM p q]
  exact Finset.sum_congr rfl fun q _ ↦ coordPartialAlg_smul_const r (hB p q) _

private lemma dK_corrAdjSusyWeight {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ} (hD : D.IsSymm)
    (T : ℝ) (u gradH : (Fin K → ℝ) → Fin K → ℝ) (h k : Fin K → ℝ) (p : Fin K) :
    dK K p (corrAdjSusyWeight K D T u gradH) h k =
      -(algebraMap ℂ (ComplexGrassmannAlgebra K)
        (Complex.I * ((u h p : ℂ) + ∑ q : Fin K, (D p q : ℂ) * (gradH h q : ℂ)) +
          (2 : ℂ) * (T : ℂ) * ∑ q : Fin K, (D p q : ℂ) * (k q : ℂ))) *
        corrAdjSusyWeight K D T u gradH h k := by
  have hbos := differentiableAt_corrAdjSusyBos_k D T u gradH h k
  have heq : (fun v ↦ corrAdjSusyWeight K D T u gradH h v) = fun v ↦ grassmannEvenExp K
      (-(algebraMap ℂ (ComplexGrassmannAlgebra K) (corrAdjSusyBos K D T u gradH h v) +
        ∑ a : Fin K, ∑ b : Fin K, (-corrAdjSusyMat K D u gradH h a b) •
          (grassmannConjGen K a * grassmannGen K b))) := by
    ext v; rw [corrAdjSusyWeight, corrAdjSusyAction_eq_add_neg]
  rw [dK_def, heq,
    coordPartialAlg_grassmannEvenExp_neg (A := fun a b _ ↦ -corrAdjSusyMat K D u gradH h a b)
      p hbos fun _ _ ↦ differentiableAt_const _,
    ← congrFun heq k, coordPartialAlg_add p (algDiffAt_algebraMap hbos) (algDiffAt_const K _ k),
    coordPartialAlg_const, add_zero, coordPartialAlg_algebraMap p hbos,
    fderiv_corrAdjSusyBos_k hD T u gradH h k p]

private lemma dPsi_corrAdjSusyWeight {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ) (h k : Fin K → ℝ) (q : Fin K) :
    dPsi K q (corrAdjSusyWeight K D T u gradH h k) =
      -(∑ r : Fin K, corrAdjSusyMat K D u gradH h r q • grassmannConjGen K r) *
        corrAdjSusyWeight K D T u gradH h k := by
  have hwt : corrAdjSusyWeight K D T u gradH h k = grassmannEvenExp K
      (algebraMap ℂ (ComplexGrassmannAlgebra K) (-corrAdjSusyBos K D T u gradH h k) +
        ∑ a : Fin K, ∑ b : Fin K,
          corrAdjSusyMat K D u gradH h a b • (grassmannConjGen K a * grassmannGen K b)) := by
    rw [corrAdjSusyWeight, corrAdjSusyAction, neg_sub, sub_eq_add_neg, add_comm, ← map_neg]
  rw [hwt]
  exact dPsi_grassmannEvenExp_quad (-corrAdjSusyBos K D T u gradH h k)
    (corrAdjSusyMat K D u gradH h) q

private lemma adjCubic_eq_zero {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    {u gradH : (Fin K → ℝ) → Fin K → ℝ} {h : Fin K → ℝ}
    (hu₂ : ∀ a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h)
    (hgradH₂ : ∀ a b, DifferentiableAt ℝ
      (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h)
    (hSchwarz_u : ∀ a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hSchwarz_gradH : ∀ a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single c 1)) h (Pi.single b 1)) :
    ∑ r : Fin K, ((T : ℂ) • grassmannConjGen K r) * ∑ p : Fin K, ∑ q : Fin K,
      fderiv ℝ (fun v ↦ corrAdjSusyMat K D u gradH v p q) h (Pi.single r 1) •
        (grassmannConjGen K p * grassmannGen K q) = 0 := by
  simp_rw [smul_mul_assoc, ← Finset.smul_sum]
  rw [sum_odd_conjCubic_symm_eq_zero, smul_zero]
  intro p q r
  have h1 (a : Fin K) :
      fderiv ℝ (fun v ↦ ∑ l : Fin K, (D q l : ℂ) *
          (fderiv ℝ (fun y ↦ gradH y l) v (Pi.single a 1) : ℂ) -
          (fderiv ℝ (fun y ↦ u y q) v (Pi.single a 1) : ℂ)) h =
        (∑ l : Fin K, (D q l : ℂ) •
          (Complex.ofRealCLM.comp (fderiv ℝ
            (fun v ↦ fderiv ℝ (fun y ↦ gradH y l) v (Pi.single a 1)) h))) -
          Complex.ofRealCLM.comp (fderiv ℝ
            (fun v ↦ fderiv ℝ (fun y ↦ u y q) v (Pi.single a 1)) h) := by
    have hdiff1 : DifferentiableAt ℝ
        (fun v ↦ ∑ l : Fin K, (D q l : ℂ) * (fderiv ℝ (fun y ↦ gradH y l) v (Pi.single a 1) : ℂ))
        h :=
      DifferentiableAt.fun_sum fun l _ ↦ (differentiableAt_const _).mul
        (Complex.ofRealCLM.differentiableAt.comp h (hgradH₂ l a))
    have hdiff2 : DifferentiableAt ℝ
        (fun v ↦ (fderiv ℝ (fun y ↦ u y q) v (Pi.single a 1) : ℂ)) h :=
      Complex.ofRealCLM.differentiableAt.comp h (hu₂ q a)
    have hfs : fderiv ℝ (fun v ↦ ∑ l : Fin K, (D q l : ℂ) *
        (fderiv ℝ (fun y ↦ gradH y l) v (Pi.single a 1) : ℂ) -
        (fderiv ℝ (fun y ↦ u y q) v (Pi.single a 1) : ℂ)) h =
        fderiv ℝ (fun v ↦ ∑ l : Fin K, (D q l : ℂ) *
          (fderiv ℝ (fun y ↦ gradH y l) v (Pi.single a 1) : ℂ)) h -
        fderiv ℝ (fun v ↦ (fderiv ℝ (fun y ↦ u y q) v (Pi.single a 1) : ℂ)) h :=
      fderiv_fun_sub hdiff1 hdiff2
    have hsum_f : fderiv ℝ (fun v ↦ ∑ l : Fin K, (D q l : ℂ) *
        (fderiv ℝ (fun y ↦ gradH y l) v (Pi.single a 1) : ℂ)) h =
        ∑ l : Fin K, fderiv ℝ (fun v ↦ (D q l : ℂ) *
          (fderiv ℝ (fun y ↦ gradH y l) v (Pi.single a 1) : ℂ)) h :=
      fderiv_fun_sum fun l _ ↦ (differentiableAt_const _).mul
        (Complex.ofRealCLM.differentiableAt.comp h (hgradH₂ l a))
    rw [hfs, hsum_f]
    congr 1
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hd_comp : DifferentiableAt ℝ
          (fun v ↦ (fderiv ℝ (fun y ↦ gradH y l) v (Pi.single a 1) : ℂ)) h :=
        Complex.ofRealCLM.differentiableAt.comp h (hgradH₂ l a)
      have hcmp : fderiv ℝ (fun v ↦ (fderiv ℝ (fun y ↦ gradH y l) v (Pi.single a 1) : ℂ)) h =
          Complex.ofRealCLM.comp
            (fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y l) v (Pi.single a 1)) h) := by
        change fderiv ℝ (Complex.ofRealCLM ∘
          fun v ↦ fderiv ℝ (fun y ↦ gradH y l) v (Pi.single a 1)) h = _
        rw [fderiv_comp h Complex.ofRealCLM.differentiableAt (hgradH₂ l a),
          Complex.ofRealCLM.fderiv]
      rw [fderiv_const_mul hd_comp, hcmp]
    · change fderiv ℝ (Complex.ofRealCLM ∘
        fun v ↦ fderiv ℝ (fun y ↦ u y q) v (Pi.single a 1)) h = _
      rw [fderiv_comp h Complex.ofRealCLM.differentiableAt (hu₂ q a), Complex.ofRealCLM.fderiv]
  dsimp only [corrAdjSusyMat]; simp only [Matrix.of_apply]
  rw [h1 p, h1 r]
  simp only [sub_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hSchwarz_gradH l p r]
  · rw [hSchwarz_u q p r]

private lemma inv_isSymm {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ} (hD : D.IsSymm)
    (hD_det : D.det ≠ 0) : D⁻¹.IsSymm := by
  calc (D⁻¹)ᵀ = (D⁻¹)ᵀ * (D * D⁻¹) := by
        rw [Matrix.mul_nonsing_inv D (Ne.isUnit hD_det), Matrix.mul_one]
    _ = ((D⁻¹)ᵀ * Dᵀ) * D⁻¹ := by rw [hD.eq, Matrix.mul_assoc]
    _ = D⁻¹ := by rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv D (Ne.isUnit hD_det),
        Matrix.transpose_one, Matrix.one_mul]

private lemma symm_inv_mul_sum {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ} (hD : D.IsSymm)
    (hD_det : D.det ≠ 0) (x y : Fin K → ℂ) :
    ∑ p : Fin K, (∑ r : Fin K, (D⁻¹ p r : ℂ) * x r) * (∑ q : Fin K, (D p q : ℂ) * y q) =
      ∑ r : Fin K, x r * y r := by
  have h1 : ∀ r q : Fin K, (∑ p : Fin K, (D⁻¹ p r : ℂ) * (D p q : ℂ)) =
      if r = q then 1 else 0 := fun r q ↦ by
    have hsym : ∀ p, D⁻¹ p r = D⁻¹ r p := fun p ↦
      (congrFun (congrFun (inv_isSymm hD hD_det).eq p) r).symm
    have hid := congrFun (congrFun (Matrix.nonsing_inv_mul D (Ne.isUnit hD_det)) r) q
    rw [Matrix.mul_apply, Matrix.one_apply] at hid
    calc (∑ p : Fin K, (D⁻¹ p r : ℂ) * (D p q : ℂ))
        = ((∑ p : Fin K, D⁻¹ r p * D p q : ℝ) : ℂ) := by
          push_cast; exact Finset.sum_congr rfl fun p _ ↦ by rw [hsym p]
      _ = if r = q then 1 else 0 := by rw [hid]; split_ifs <;> simp
  calc ∑ p : Fin K, (∑ r : Fin K, (D⁻¹ p r : ℂ) * x r) * (∑ q : Fin K, (D p q : ℂ) * y q)
      = ∑ p : Fin K, ∑ r : Fin K, ∑ q : Fin K,
          ((D⁻¹ p r : ℂ) * (D p q : ℂ)) * (x r * y q) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    _ = ∑ r : Fin K, x r * ∑ q : Fin K, (∑ p : Fin K, (D⁻¹ p r : ℂ) * (D p q : ℂ)) * y q := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
    _ = ∑ r : Fin K, x r * y r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp_rw [h1 r]; simp

private lemma symm_D_mul_sum {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ} (hD : D.IsSymm)
    (x y : Fin K → ℂ) :
    ∑ p : Fin K, x p * (∑ q : Fin K, (D p q : ℂ) * y q) =
      ∑ q : Fin K, y q * (∑ p : Fin K, (D q p : ℂ) * x p) := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  have hsym : D p q = D q p := (congrFun (congrFun hD.eq p) q).symm
  rw [hsym]; ring

/-- Unconditional invariance of `corrAdjSusyWeight` under `corrPs1DerivDisc`. -/
theorem corrPs1DerivDisc_corrAdjSusyWeight_eq_zero {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ}
    (hD : D.IsSymm) (hD_det : D.det ≠ 0) {T : ℝ} (hT : T ≠ 0)
    {u gradH : (Fin K → ℝ) → Fin K → ℝ} (h k : Fin K → ℝ)
    (hu : ∀ p, DifferentiableAt ℝ (fun v ↦ u v p) h)
    (hgradH : ∀ p, DifferentiableAt ℝ (fun v ↦ gradH v p) h)
    (hu₂ : ∀ a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h)
    (hgradH₂ : ∀ a b, DifferentiableAt ℝ
      (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h)
    (hSchwarz_u : ∀ a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hSchwarz_gradH : ∀ a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single c 1)) h (Pi.single b 1)) :
    (corrPs1DerivDisc K D T u).apply (corrAdjSusyWeight K D T u gradH) h k = 0 := by
  let du (r l : Fin K) : ℂ := (fderiv ℝ (fun v ↦ u v l) h (Pi.single r 1) : ℂ)
  let dg (r l : Fin K) : ℂ := (fderiv ℝ (fun v ↦ gradH v l) h (Pi.single r 1) : ℂ)
  have hdr (r : Fin K) := dH_corrAdjSusyWeight D T r hu hgradH hu₂ hgradH₂ (k := k)
  have hdk (p : Fin K) := dK_corrAdjSusyWeight hD T u gradH h k p
  have hdpsi (q : Fin K) := dPsi_corrAdjSusyWeight D T u gradH h k q
  have hcub := adjCubic_eq_zero D T hu₂ hgradH₂ hSchwarz_u hSchwarz_gradH
  have hterm_H (r : Fin K) :
      ((T : ℂ) • grassmannConjGen K r) * dH K r (corrAdjSusyWeight K D T u gradH) h k =
        (((T : ℂ) • grassmannConjGen K r) * ∑ p : Fin K, ∑ q : Fin K,
          fderiv ℝ (fun v ↦ corrAdjSusyMat K D u gradH v p q) h (Pi.single r 1) •
            (grassmannConjGen K p * grassmannGen K q)) * corrAdjSusyWeight K D T u gradH h k -
        (((T : ℂ) • grassmannConjGen K r) * algebraMap ℂ (ComplexGrassmannAlgebra K)
          (Complex.I * ∑ p : Fin K, (k p : ℂ) * (du r p + ∑ q : Fin K, (D p q : ℂ) * dg r q) -
            ((T : ℂ)⁻¹) * ∑ p : Fin K,
              (du r p * (gradH h p : ℂ) + (u h p : ℂ) * dg r p))) *
          corrAdjSusyWeight K D T u gradH h k := by
    rw [hdr r, fderiv_corrAdjSusyBos_h D T r hu hgradH, neg_sub, sub_mul, mul_sub, ← mul_assoc,
      ← mul_assoc]
  have hterm_K (p : Fin K) :
      ((corrPs1DerivDisc K D T u).cK p h) * dK K p (corrAdjSusyWeight K D T u gradH) h k =
        -(((-Complex.I) • ∑ r : Fin K, (∑ l : Fin K, (D⁻¹ p l : ℂ) * du r l) •
          grassmannConjGen K r) * algebraMap ℂ (ComplexGrassmannAlgebra K)
            (Complex.I * ((u h p : ℂ) + ∑ q : Fin K, (D p q : ℂ) * (gradH h q : ℂ)) +
              (2 : ℂ) * (T : ℂ) * ∑ q : Fin K, (D p q : ℂ) * (k q : ℂ))) *
          corrAdjSusyWeight K D T u gradH h k := by
    rw [hdk p, ← mul_assoc, mul_neg]; dsimp only [corrPs1DerivDisc]
  have hterm_Psi (q : Fin K) :
      algebraMap ℂ (ComplexGrassmannAlgebra K) ((corrPs1DerivDisc K D T u).cPsi q h k) *
          dPsi K q (corrAdjSusyWeight K D T u gradH h k) =
        -(algebraMap ℂ (ComplexGrassmannAlgebra K)
          ((∑ l : Fin K, (D⁻¹ q l : ℂ) * (u h l : ℂ)) - Complex.I * (T : ℂ) * (k q : ℂ)) *
          ∑ r : Fin K, (∑ l : Fin K, (D q l : ℂ) * dg r l - du r q) •
            grassmannConjGen K r) * corrAdjSusyWeight K D T u gradH h k := by
    rw [hdpsi q, ← mul_assoc, mul_neg]
    dsimp only [corrPs1DerivDisc, corrAdjSusyMat]; rfl
  have hc0 (x : Fin K) : (corrPs1DerivDisc K D T u).cPsiBar x h k = 0 := rfl
  have hcH (r : Fin K) : (corrPs1DerivDisc K D T u).cH r = (T : ℂ) • grassmannConjGen K r := rfl
  rw [OddSuperderiv.apply_def]
  simp_rw [hc0, map_zero, zero_mul, add_zero, hcH, hterm_H, hterm_K, hterm_Psi]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    hcub, zero_mul, zero_sub, ← neg_mul, ← add_mul, ← add_mul]
  suffices hzero : (∑ r : Fin K, -((T : ℂ) • grassmannConjGen K r * algebraMap ℂ
      (ComplexGrassmannAlgebra K) (Complex.I * ∑ p : Fin K, (k p : ℂ) * (du r p +
        ∑ q : Fin K, (D p q : ℂ) * dg r q) - ((T : ℂ)⁻¹) * ∑ p : Fin K,
        (du r p * (gradH h p : ℂ) + (u h p : ℂ) * dg r p)))) +
      (∑ p : Fin K, -(((-Complex.I) • ∑ r : Fin K, (∑ l : Fin K, (D⁻¹ p l : ℂ) * du r l) •
        grassmannConjGen K r) * algebraMap ℂ (ComplexGrassmannAlgebra K)
          (Complex.I * ((u h p : ℂ) + ∑ q : Fin K, (D p q : ℂ) * (gradH h q : ℂ)) +
            (2 : ℂ) * (T : ℂ) * ∑ q : Fin K, (D p q : ℂ) * (k q : ℂ)))) +
      (∑ q : Fin K, -(algebraMap ℂ (ComplexGrassmannAlgebra K)
        ((∑ l : Fin K, (D⁻¹ q l : ℂ) * (u h l : ℂ)) - Complex.I * (T : ℂ) * (k q : ℂ)) *
          ∑ r : Fin K, (∑ l : Fin K, (D q l : ℂ) * dg r l - du r q) •
            grassmannConjGen K r)) = 0 by
    have heq := congrArg (· * corrAdjSusyWeight K D T u gradH h k) hzero
    rw [Finset.sum_neg_distrib] at heq; rwa [zero_mul] at heq
  have h1 : (∑ r : Fin K, -((T : ℂ) • grassmannConjGen K r * algebraMap ℂ
      (ComplexGrassmannAlgebra K) (Complex.I * ∑ p : Fin K, (k p : ℂ) * (du r p +
        ∑ q : Fin K, (D p q : ℂ) * dg r q) - ((T : ℂ)⁻¹) * ∑ p : Fin K,
        (du r p * (gradH h p : ℂ) + (u h p : ℂ) * dg r p)))) =
      ∑ r : Fin K, (-(Complex.I * (T : ℂ) * ∑ p : Fin K, (k p : ℂ) * (du r p +
        ∑ q : Fin K, (D p q : ℂ) * dg r q)) +
        ∑ p : Fin K, (du r p * (gradH h p : ℂ) + (u h p : ℂ) * dg r p)) •
          grassmannConjGen K r := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_mul_assoc, ← Algebra.commutes, ← Algebra.smul_def, smul_smul, ← neg_smul]
    congr 1; field_simp [show (T : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hT]; ring
  have h2 : (∑ p : Fin K, -(((-Complex.I) • ∑ r : Fin K, (∑ l : Fin K, (D⁻¹ p l : ℂ) * du r l) •
      grassmannConjGen K r) * algebraMap ℂ (ComplexGrassmannAlgebra K)
        (Complex.I * ((u h p : ℂ) + ∑ q : Fin K, (D p q : ℂ) * (gradH h q : ℂ)) +
          (2 : ℂ) * (T : ℂ) * ∑ q : Fin K, (D p q : ℂ) * (k q : ℂ)))) =
      ∑ r : Fin K, (-∑ p : Fin K, (∑ l : Fin K, (D⁻¹ p l : ℂ) * du r l) * (u h p : ℂ) -
        ∑ p : Fin K, du r p * (gradH h p : ℂ) +
        (2 : ℂ) * Complex.I * (T : ℂ) * ∑ p : Fin K, (k p : ℂ) * du r p) •
          grassmannConjGen K r := by
    have hp (p : Fin K) :
        -(((-Complex.I) • ∑ r : Fin K, (∑ l : Fin K, (D⁻¹ p l : ℂ) * du r l) •
            grassmannConjGen K r) * algebraMap ℂ (ComplexGrassmannAlgebra K)
              (Complex.I * ((u h p : ℂ) + ∑ q : Fin K, (D p q : ℂ) * (gradH h q : ℂ)) +
                (2 : ℂ) * (T : ℂ) * ∑ q : Fin K, (D p q : ℂ) * (k q : ℂ))) =
          ∑ r : Fin K, (-((-Complex.I) * (∑ l : Fin K, (D⁻¹ p l : ℂ) * du r l) *
            (Complex.I * ((u h p : ℂ) + ∑ q : Fin K, (D p q : ℂ) * (gradH h q : ℂ)) +
              (2 : ℂ) * (T : ℂ) * ∑ q : Fin K, (D p q : ℂ) * (k q : ℂ)))) •
            grassmannConjGen K r := by
      rw [smul_mul_assoc, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [smul_mul_assoc, ← Algebra.commutes, ← Algebra.smul_def, smul_smul, smul_smul, ← neg_smul]
    rw [Finset.sum_congr rfl fun p _ ↦ hp p, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    have hc1 := symm_inv_mul_sum hD hD_det (fun l ↦ du r l) (fun q ↦ (gradH h q : ℂ))
    have hc2 := symm_inv_mul_sum hD hD_det (fun l ↦ du r l) (fun q ↦ (k q : ℂ))
    have hexp : (∑ p : Fin K, -((-Complex.I) * (∑ l : Fin K, (D⁻¹ p l : ℂ) * du r l) *
          (Complex.I * ((u h p : ℂ) + ∑ q : Fin K, (D p q : ℂ) * (gradH h q : ℂ)) +
            (2 : ℂ) * (T : ℂ) * ∑ q : Fin K, (D p q : ℂ) * (k q : ℂ)))) =
        -∑ p : Fin K, (∑ l : Fin K, (D⁻¹ p l : ℂ) * du r l) * (u h p : ℂ) -
          ∑ p : Fin K, (∑ l : Fin K, (D⁻¹ p l : ℂ) * du r l) *
            (∑ q : Fin K, (D p q : ℂ) * (gradH h q : ℂ)) +
          (2 : ℂ) * Complex.I * (T : ℂ) *
            ∑ p : Fin K, (∑ l : Fin K, (D⁻¹ p l : ℂ) * du r l) *
              (∑ q : Fin K, (D p q : ℂ) * (k q : ℂ)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      calc _ = (Complex.I ^ 2) * ((∑ l : Fin K, (D⁻¹ p l : ℂ) * du r l) *
            ((u h p : ℂ) + ∑ q : Fin K, (D p q : ℂ) * (gradH h q : ℂ))) +
            (2 : ℂ) * Complex.I * (T : ℂ) * ((∑ l : Fin K, (D⁻¹ p l : ℂ) * du r l) *
              (∑ q : Fin K, (D p q : ℂ) * (k q : ℂ))) := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    rw [hexp, hc1, hc2]
    congr 2
    exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  have h3 : (∑ q : Fin K, -(algebraMap ℂ (ComplexGrassmannAlgebra K)
      ((∑ l : Fin K, (D⁻¹ q l : ℂ) * (u h l : ℂ)) - Complex.I * (T : ℂ) * (k q : ℂ)) *
        ∑ r : Fin K, (∑ l : Fin K, (D q l : ℂ) * dg r l - du r q) •
          grassmannConjGen K r)) =
      ∑ r : Fin K, (-∑ p : Fin K, (u h p : ℂ) * dg r p +
        ∑ p : Fin K, (∑ l : Fin K, (D⁻¹ p l : ℂ) * du r l) * (u h p : ℂ) +
        Complex.I * (T : ℂ) * ∑ p : Fin K, (k p : ℂ) * (∑ l : Fin K, (D p l : ℂ) * dg r l -
          du r p)) • grassmannConjGen K r := by
    have hq (q : Fin K) :
        -(algebraMap ℂ (ComplexGrassmannAlgebra K)
          ((∑ l : Fin K, (D⁻¹ q l : ℂ) * (u h l : ℂ)) - Complex.I * (T : ℂ) * (k q : ℂ)) *
            ∑ r : Fin K, (∑ l : Fin K, (D q l : ℂ) * dg r l - du r q) •
              grassmannConjGen K r) =
          ∑ r : Fin K, (-(∑ l : Fin K, (D⁻¹ q l : ℂ) * (u h l : ℂ)) *
              (∑ l : Fin K, (D q l : ℂ) * dg r l) +
            du r q * (∑ l : Fin K, (D⁻¹ q l : ℂ) * (u h l : ℂ)) +
            Complex.I * (T : ℂ) * ((k q : ℂ) * (∑ l : Fin K, (D q l : ℂ) * dg r l - du r q))) •
              grassmannConjGen K r := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_smul_comm, ← Algebra.smul_def, smul_smul, ← neg_smul]
      congr 1; ring
    rw [Finset.sum_congr rfl fun q _ ↦ hq q, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    have hinv_g := symm_inv_mul_sum hD hD_det (fun l ↦ (u h l : ℂ)) (fun l ↦ dg r l)
    have hinv_u : (∑ q : Fin K, du r q * (∑ l : Fin K, (D⁻¹ q l : ℂ) * (u h l : ℂ))) =
        ∑ p : Fin K, (∑ l : Fin K, (D⁻¹ p l : ℂ) * du r l) * (u h p : ℂ) := by
      rw [Finset.sum_congr rfl fun q _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hsym : D⁻¹ q p = D⁻¹ p q := (congrFun (congrFun (inv_isSymm hD hD_det).eq q) p).symm
      rw [hsym]; ring
    have hswap_g : (∑ q : Fin K, -(∑ l : Fin K, (D⁻¹ q l : ℂ) * (u h l : ℂ)) *
        (∑ l : Fin K, (D q l : ℂ) * dg r l)) =
        -∑ l : Fin K, (u h l : ℂ) * dg r l := by
      rw [← hinv_g, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ neg_mul _ _
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hswap_g, hinv_u, ← Finset.mul_sum]
  rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [← add_smul, ← add_smul, show (-(Complex.I * (T : ℂ) * ∑ p : Fin K, (k p : ℂ) * (du r p +
      ∑ q : Fin K, (D p q : ℂ) * dg r q)) +
      ∑ p : Fin K, (du r p * (gradH h p : ℂ) + (u h p : ℂ) * dg r p)) +
      (-∑ p : Fin K, (∑ l : Fin K, (D⁻¹ p l : ℂ) * du r l) * (u h p : ℂ) -
        ∑ p : Fin K, du r p * (gradH h p : ℂ) +
        (2 : ℂ) * Complex.I * (T : ℂ) * ∑ p : Fin K, (k p : ℂ) * du r p) +
      (-∑ p : Fin K, (u h p : ℂ) * dg r p +
        ∑ p : Fin K, (∑ l : Fin K, (D⁻¹ p l : ℂ) * du r l) * (u h p : ℂ) +
        Complex.I * (T : ℂ) * ∑ p : Fin K, (k p : ℂ) * (∑ l : Fin K, (D p l : ℂ) * dg r l -
          du r p)) = 0 by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring, zero_smul]

/-- Unconditional invariance of `corrAdjSusyWeight` under `corrPs2DerivDisc`. -/
theorem corrPs2DerivDisc_corrAdjSusyWeight_eq_zero {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ}
    (hD : D.IsSymm) {T : ℝ} (hT : T ≠ 0)
    {u gradH : (Fin K → ℝ) → Fin K → ℝ} (h k : Fin K → ℝ)
    (hu : ∀ p, DifferentiableAt ℝ (fun v ↦ u v p) h)
    (hgradH : ∀ p, DifferentiableAt ℝ (fun v ↦ gradH v p) h)
    (hu₂ : ∀ a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h)
    (hgradH₂ : ∀ a b, DifferentiableAt ℝ
      (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h)
    (hSchwarz_u : ∀ a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hSchwarz_gradH : ∀ a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single c 1)) h (Pi.single b 1)) :
    (corrPs2DerivDisc K T gradH).apply (corrAdjSusyWeight K D T u gradH) h k = 0 := by
  let du (r l : Fin K) : ℂ := (fderiv ℝ (fun v ↦ u v l) h (Pi.single r 1) : ℂ)
  let dg (r l : Fin K) : ℂ := (fderiv ℝ (fun v ↦ gradH v l) h (Pi.single r 1) : ℂ)
  have hdr (r : Fin K) := dH_corrAdjSusyWeight D T r hu hgradH hu₂ hgradH₂ (k := k)
  have hdk (p : Fin K) := dK_corrAdjSusyWeight hD T u gradH h k p
  have hdpsi (q : Fin K) := dPsi_corrAdjSusyWeight D T u gradH h k q
  have hcub := adjCubic_eq_zero D T hu₂ hgradH₂ hSchwarz_u hSchwarz_gradH
  have hterm_H (r : Fin K) :
      ((T : ℂ) • grassmannConjGen K r) * dH K r (corrAdjSusyWeight K D T u gradH) h k =
        (((T : ℂ) • grassmannConjGen K r) * ∑ p : Fin K, ∑ q : Fin K,
          fderiv ℝ (fun v ↦ corrAdjSusyMat K D u gradH v p q) h (Pi.single r 1) •
            (grassmannConjGen K p * grassmannGen K q)) * corrAdjSusyWeight K D T u gradH h k -
        (((T : ℂ) • grassmannConjGen K r) * algebraMap ℂ (ComplexGrassmannAlgebra K)
          (Complex.I * ∑ p : Fin K, (k p : ℂ) * (du r p + ∑ q : Fin K, (D p q : ℂ) * dg r q) -
            ((T : ℂ)⁻¹) * ∑ p : Fin K,
              (du r p * (gradH h p : ℂ) + (u h p : ℂ) * dg r p))) *
          corrAdjSusyWeight K D T u gradH h k := by
    rw [hdr r, fderiv_corrAdjSusyBos_h D T r hu hgradH, neg_sub, sub_mul, mul_sub, ← mul_assoc,
      ← mul_assoc]
  have hterm_K (p : Fin K) :
      ((corrPs2DerivDisc K T gradH).cK p h) * dK K p (corrAdjSusyWeight K D T u gradH) h k =
        -(((-Complex.I) • ∑ r : Fin K, dg r p • grassmannConjGen K r) *
          algebraMap ℂ (ComplexGrassmannAlgebra K) (Complex.I * ((u h p : ℂ) +
            ∑ q : Fin K, (D p q : ℂ) * (gradH h q : ℂ)) +
            (2 : ℂ) * (T : ℂ) * ∑ q : Fin K, (D p q : ℂ) * (k q : ℂ))) *
          corrAdjSusyWeight K D T u gradH h k := by
    rw [hdk p, ← mul_assoc, mul_neg]; dsimp only [corrPs2DerivDisc]
  have hterm_Psi (q : Fin K) :
      algebraMap ℂ (ComplexGrassmannAlgebra K) ((corrPs2DerivDisc K T gradH).cPsi q h k) *
          dPsi K q (corrAdjSusyWeight K D T u gradH h k) =
        -(algebraMap ℂ (ComplexGrassmannAlgebra K)
          (-((gradH h q : ℂ) - Complex.I * (T : ℂ) * (k q : ℂ))) *
          ∑ r : Fin K, (∑ l : Fin K, (D q l : ℂ) * dg r l - du r q) •
            grassmannConjGen K r) * corrAdjSusyWeight K D T u gradH h k := by
    rw [hdpsi q, ← mul_assoc, mul_neg]
    dsimp only [corrPs2DerivDisc, corrAdjSusyMat]; rfl
  have hc0 (x : Fin K) : (corrPs2DerivDisc K T gradH).cPsiBar x h k = 0 := rfl
  have hcH (r : Fin K) : (corrPs2DerivDisc K T gradH).cH r = (T : ℂ) • grassmannConjGen K r := rfl
  rw [OddSuperderiv.apply_def]
  simp_rw [hc0, map_zero, zero_mul, add_zero, hcH]
  simp_rw [hterm_H, hterm_K, hterm_Psi]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    hcub, zero_mul, zero_sub, ← neg_mul, ← add_mul, ← add_mul]
  suffices hzero : (∑ r : Fin K, -((T : ℂ) • grassmannConjGen K r * algebraMap ℂ
      (ComplexGrassmannAlgebra K) (Complex.I * ∑ p : Fin K, (k p : ℂ) * (du r p +
        ∑ q : Fin K, (D p q : ℂ) * dg r q) - ((T : ℂ)⁻¹) * ∑ p : Fin K,
        (du r p * (gradH h p : ℂ) + (u h p : ℂ) * dg r p)))) +
      (∑ p : Fin K, -(((-Complex.I) • ∑ r : Fin K, dg r p • grassmannConjGen K r) *
        algebraMap ℂ (ComplexGrassmannAlgebra K) (Complex.I * ((u h p : ℂ) +
          ∑ q : Fin K, (D p q : ℂ) * (gradH h q : ℂ)) +
          (2 : ℂ) * (T : ℂ) * ∑ q : Fin K, (D p q : ℂ) * (k q : ℂ)))) +
      (∑ q : Fin K, -(algebraMap ℂ (ComplexGrassmannAlgebra K)
        (-((gradH h q : ℂ) - Complex.I * (T : ℂ) * (k q : ℂ))) *
          ∑ r : Fin K, (∑ l : Fin K, (D q l : ℂ) * dg r l - du r q) •
            grassmannConjGen K r)) = 0 by
    have heq := congrArg (· * corrAdjSusyWeight K D T u gradH h k) hzero
    rw [Finset.sum_neg_distrib] at heq
    rwa [zero_mul] at heq
  have h1 : (∑ r : Fin K, -((T : ℂ) • grassmannConjGen K r * algebraMap ℂ
      (ComplexGrassmannAlgebra K) (Complex.I * ∑ p : Fin K, (k p : ℂ) * (du r p +
        ∑ q : Fin K, (D p q : ℂ) * dg r q) - ((T : ℂ)⁻¹) * ∑ p : Fin K,
        (du r p * (gradH h p : ℂ) + (u h p : ℂ) * dg r p)))) =
      ∑ r : Fin K, (-(Complex.I * (T : ℂ) * ∑ p : Fin K, (k p : ℂ) * (du r p +
        ∑ q : Fin K, (D p q : ℂ) * dg r q)) +
        ∑ p : Fin K, (du r p * (gradH h p : ℂ) + (u h p : ℂ) * dg r p)) •
          grassmannConjGen K r := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_mul_assoc, ← Algebra.commutes, ← Algebra.smul_def, smul_smul, ← neg_smul]
    congr 1; field_simp [show (T : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hT]; ring
  have h2 : (∑ p : Fin K, -(((-Complex.I) • ∑ r : Fin K, dg r p • grassmannConjGen K r) *
      algebraMap ℂ (ComplexGrassmannAlgebra K) (Complex.I * ((u h p : ℂ) +
        ∑ q : Fin K, (D p q : ℂ) * (gradH h q : ℂ)) +
        (2 : ℂ) * (T : ℂ) * ∑ q : Fin K, (D p q : ℂ) * (k q : ℂ)))) =
      ∑ r : Fin K, (-∑ p : Fin K, dg r p * (u h p : ℂ) -
        ∑ q : Fin K, (gradH h q : ℂ) * (∑ p : Fin K, (D q p : ℂ) * dg r p) +
        (2 : ℂ) * Complex.I * (T : ℂ) *
          ∑ q : Fin K, (k q : ℂ) * (∑ p : Fin K, (D q p : ℂ) * dg r p)) •
          grassmannConjGen K r := by
    have hp (p : Fin K) :
        -(((-Complex.I) • ∑ r : Fin K, dg r p • grassmannConjGen K r) *
            algebraMap ℂ (ComplexGrassmannAlgebra K) (Complex.I * ((u h p : ℂ) +
              ∑ q : Fin K, (D p q : ℂ) * (gradH h q : ℂ)) +
              (2 : ℂ) * (T : ℂ) * ∑ q : Fin K, (D p q : ℂ) * (k q : ℂ))) =
          ∑ r : Fin K, (-((-Complex.I) * dg r p * (Complex.I * ((u h p : ℂ) +
            ∑ q : Fin K, (D p q : ℂ) * (gradH h q : ℂ)) +
            (2 : ℂ) * (T : ℂ) * ∑ q : Fin K, (D p q : ℂ) * (k q : ℂ)))) •
              grassmannConjGen K r := by
      rw [smul_mul_assoc, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [smul_mul_assoc, ← Algebra.commutes, ← Algebra.smul_def, smul_smul, smul_smul, ← neg_smul]
    rw [Finset.sum_congr rfl fun p _ ↦ hp p, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    have hg1 := symm_D_mul_sum hD (fun p ↦ dg r p) (fun q ↦ (gradH h q : ℂ))
    have hg2 := symm_D_mul_sum hD (fun p ↦ dg r p) (fun q ↦ (k q : ℂ))
    have hexp : (∑ p : Fin K, -((-Complex.I) * dg r p * (Complex.I * ((u h p : ℂ) +
          ∑ q : Fin K, (D p q : ℂ) * (gradH h q : ℂ)) +
          (2 : ℂ) * (T : ℂ) * ∑ q : Fin K, (D p q : ℂ) * (k q : ℂ)))) =
        -∑ p : Fin K, dg r p * (u h p : ℂ) -
          ∑ p : Fin K, dg r p * (∑ q : Fin K, (D p q : ℂ) * (gradH h q : ℂ)) +
          (2 : ℂ) * Complex.I * (T : ℂ) *
            ∑ p : Fin K, dg r p * (∑ q : Fin K, (D p q : ℂ) * (k q : ℂ)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      calc _ = (Complex.I ^ 2) * (dg r p *
            ((u h p : ℂ) + ∑ q : Fin K, (D p q : ℂ) * (gradH h q : ℂ))) +
            (2 : ℂ) * Complex.I * (T : ℂ) * (dg r p *
              (∑ q : Fin K, (D p q : ℂ) * (k q : ℂ))) := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    rw [hexp, hg1, hg2]
  have h3 : (∑ q : Fin K, -(algebraMap ℂ (ComplexGrassmannAlgebra K)
      (-((gradH h q : ℂ) - Complex.I * (T : ℂ) * (k q : ℂ))) *
        ∑ r : Fin K, (∑ l : Fin K, (D q l : ℂ) * dg r l - du r q) •
          grassmannConjGen K r)) =
      ∑ r : Fin K, (∑ q : Fin K, (gradH h q : ℂ) * (∑ l : Fin K, (D q l : ℂ) * dg r l) -
        ∑ q : Fin K, (gradH h q : ℂ) * du r q -
        Complex.I * (T : ℂ) * ∑ q : Fin K, (k q : ℂ) * (∑ l : Fin K, (D q l : ℂ) * dg r l) +
        Complex.I * (T : ℂ) * ∑ q : Fin K, (k q : ℂ) * du r q) • grassmannConjGen K r := by
    have hq (q : Fin K) :
        -(algebraMap ℂ (ComplexGrassmannAlgebra K)
          (-((gradH h q : ℂ) - Complex.I * (T : ℂ) * (k q : ℂ))) *
            ∑ r : Fin K, (∑ l : Fin K, (D q l : ℂ) * dg r l - du r q) •
              grassmannConjGen K r) =
          ∑ r : Fin K, ((gradH h q : ℂ) * (∑ l : Fin K, (D q l : ℂ) * dg r l) -
            (gradH h q : ℂ) * du r q -
            Complex.I * (T : ℂ) * ((k q : ℂ) * (∑ l : Fin K, (D q l : ℂ) * dg r l)) +
            Complex.I * (T : ℂ) * ((k q : ℂ) * du r q)) • grassmannConjGen K r := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_smul_comm, ← Algebra.smul_def, smul_smul, ← neg_smul]
      congr 1; ring
    rw [Finset.sum_congr rfl fun q _ ↦ hq q, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [← add_smul, ← add_smul, show (-(Complex.I * (T : ℂ) * ∑ p : Fin K, (k p : ℂ) * (du r p +
      ∑ q : Fin K, (D p q : ℂ) * dg r q)) +
      ∑ p : Fin K, (du r p * (gradH h p : ℂ) + (u h p : ℂ) * dg r p)) +
      (-∑ p : Fin K, dg r p * (u h p : ℂ) -
        ∑ q : Fin K, (gradH h q : ℂ) * (∑ p : Fin K, (D q p : ℂ) * dg r p) +
        (2 : ℂ) * Complex.I * (T : ℂ) *
          ∑ q : Fin K, (k q : ℂ) * (∑ p : Fin K, (D q p : ℂ) * dg r p)) +
      (∑ q : Fin K, (gradH h q : ℂ) * (∑ l : Fin K, (D q l : ℂ) * dg r l) -
        ∑ q : Fin K, (gradH h q : ℂ) * du r q -
        Complex.I * (T : ℂ) * ∑ q : Fin K, (k q : ℂ) * (∑ l : Fin K, (D q l : ℂ) * dg r l) +
        Complex.I * (T : ℂ) * ∑ q : Fin K, (k q : ℂ) * du r q) = 0 by
    simp only [mul_add, Finset.sum_add_distrib, mul_comm (du r _) (gradH h _ : ℂ),
      mul_comm (dg r _) (u h _ : ℂ)]; ring, zero_smul]

private lemma algDiffAt_hAlg_k (K : ℕ) (p₁ : Fin K) (h k : Fin K → ℝ) :
    AlgDiffAt K (fun v ↦ hAlg K p₁ h v) k := by
  rw [show (fun v ↦ hAlg K p₁ h v) = fun _ ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (h p₁ : ℂ)
    from funext fun v ↦ hAlg_def K p₁ h v]
  exact algDiffAt_const K _ k

private lemma dH_hAlg (K : ℕ) (p₁ r : Fin K) (h k : Fin K → ℝ) :
    dH K r (fun v w ↦ hAlg K p₁ v w) h k = if p₁ = r then 1 else 0 := by
  have hcoord : DifferentiableAt ℝ (fun v : Fin K → ℝ ↦ (v p₁ : ℂ)) h :=
    Complex.ofRealCLM.differentiableAt.comp h (differentiableAt_pi.mp differentiableAt_id p₁)
  have hfn : (fun v ↦ hAlg K p₁ v k) =
      fun v ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (v p₁ : ℂ) :=
    funext fun _ ↦ hAlg_def K p₁ _ k
  rw [dH_def, hfn, coordPartialAlg_algebraMap r hcoord]
  have hlin : (fun v : Fin K → ℝ ↦ (v p₁ : ℂ)) =
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj p₁) := rfl
  rw [hlin, ContinuousLinearMap.fderiv]; simp [Pi.single_apply, apply_ite Complex.ofReal]

private lemma apply_hAlg_of_cH {K : ℕ} (δ : OddSuperderiv K) (T : ℝ)
    (hcH : ∀ r, δ.cH r = (T : ℂ) • grassmannConjGen K r) (p₁ : Fin K) (h k : Fin K → ℝ) :
    δ.apply (fun v w ↦ hAlg K p₁ v w) h k = (T : ℂ) • grassmannConjGen K p₁ := by
  have hdbar (r : Fin K) : dPsiBar K r (hAlg K p₁ h k) = 0 := by
    rw [hAlg_def]; exact dPsiBar_algebraMap K r _
  have hdpsi (r : Fin K) : dPsi K r (hAlg K p₁ h k) = 0 := by
    rw [hAlg_def]; exact dPsi_algebraMap K r _
  have hcK (r : Fin K) : dK K r (fun v w ↦ hAlg K p₁ v w) h k = 0 := by
    rw [dK_def, show (fun v ↦ hAlg K p₁ h v) = fun _ ↦ hAlg K p₁ h k from
      funext fun _ ↦ by simp [hAlg_def]]
    exact coordPartialAlg_const K r (hAlg K p₁ h k) k
  simp only [OddSuperderiv.apply_def, hcK, mul_zero, add_zero, hdpsi, hdbar, hcH]
  rw [Finset.sum_eq_single p₁]
  · simp [dH_hAlg K p₁ p₁ h k]
  · intro r _ hr; simp [dH_hAlg K p₁ r h k, hr.symm]
  · intro h'; exact (h' (Finset.mem_univ p₁)).elim

/-- Unconditional discrete `PS₁` Ward identity (inverse-`D` form). -/
theorem pathExpectation_corrPs1_ward {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ}
    (hD : D.IsSymm) (hD_det : D.det ≠ 0) {T : ℝ} (hT : T ≠ 0)
    {u gradH : (Fin K → ℝ) → Fin K → ℝ} (p₁ p₂ : Fin K)
    (hu : ∀ h p, DifferentiableAt ℝ (fun v ↦ u v p) h)
    (hgradH : ∀ h p, DifferentiableAt ℝ (fun v ↦ gradH v p) h)
    (hu₂ : ∀ h a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h)
    (hgradH₂ : ∀ h a b, DifferentiableAt ℝ
      (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h)
    (hSchwarz_u : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hSchwarz_gradH : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hk₁ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
        (∑ l : Fin K, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ))) * corrAdjSusyWeight K D T u gradH h k)))
    (hk₂ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K D T u gradH h k)))
    (hk₃ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K p₂)) *
        corrAdjSusyWeight K D T u gradH h k)))
    (hh₁ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
        (∑ l : Fin K, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ))) * corrAdjSusyWeight K D T u gradH h k)))
    (hh₂ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K D T u gradH h k)))
    (hh₃ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K p₂)) *
        corrAdjSusyWeight K D T u gradH h k)))
    (hHIBP : ∀ r, IsHIBPAdmissible K (fun h k ↦ (corrPs1DerivDisc K D T u).cH r *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K D T u gradH h k)))
    (hKIBP : ∀ r, IsKIBPAdmissible K (fun h k ↦ (corrPs1DerivDisc K D T u).cK r h *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K D T u gradH h k))) :
    pathExpectation K (corrAdjSusyWeight K D T u gradH)
        (fun h k ↦ hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
          (∑ l : Fin K, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ))) =
      (T : ℂ) • pathExpectation K (corrAdjSusyWeight K D T u gradH)
        (fun h k ↦ hAlg K p₁ h k * hHatAlg K p₂ h k) -
      (T : ℂ) • pathExpectation K (corrAdjSusyWeight K D T u gradH)
        (fun _ _ ↦ grassmannConjGen K p₁ * grassmannGen K p₂) := by
  let W := corrAdjSusyWeight K D T u gradH
  have h0 := pathExpectation_superderiv_eq_zero (corrPs1DerivDisc K D T u) (W := W)
    (O := fun h k ↦ hAlg K p₁ h k * grassmannGen K p₂)
    (fun h k ↦ corrPs1DerivDisc_corrAdjSusyWeight_eq_zero hD hD_det hT h k (hu h) (hgradH h)
      (hu₂ h) (hgradH₂ h) (hSchwarz_u h) (hSchwarz_gradH h))
    (fun h k ↦ algDiffAt_mul (algDiffAt_hAlg K p₁ h k) (algDiffAt_const K _ h))
    (fun h k ↦ algDiffAt_mul (algDiffAt_hAlg_k K p₁ h k) (algDiffAt_const K _ k))
    (fun h k ↦ corrAdjSusyWeight_diff_h D T (hu h) (hgradH h) (hu₂ h) (hgradH₂ h))
    (fun h k ↦ corrAdjSusyWeight_diff_k D T u gradH h k) hHIBP hKIBP
  have happly (h k : Fin K → ℝ) :
      (corrPs1DerivDisc K D T u).apply (fun v w ↦ hAlg K p₁ v w * grassmannGen K p₂) h k =
        (T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K p₂) +
          (hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
            (∑ l : Fin K, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ)) -
            (T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) := by
    rw [(corrPs1DerivDisc K D T u).apply_mul (algDiffAt_hAlg K p₁ h k) (algDiffAt_const K _ h)
      (algDiffAt_hAlg_k K p₁ h k) (algDiffAt_const K _ k)]
    have hfirst := apply_hAlg_of_cH (corrPs1DerivDisc K D T u) T (fun _ ↦ rfl) p₁ h k
    have hinv : CliffordAlgebra.involute (Q := 0) (hAlg K p₁ h k) = hAlg K p₁ h k := by
      simp [hAlg_def]
    have hsecond : (corrPs1DerivDisc K D T u).apply (fun _ _ ↦ grassmannGen K p₂) h k =
        algebraMap ℂ (ComplexGrassmannAlgebra K) (∑ l : Fin K, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ)) -
          (T : ℂ) • hHatAlg K p₂ h k := by
      simp only [OddSuperderiv.apply_def, corrPs1DerivDisc, dH_def, dK_def, coordPartialAlg_const,
        mul_zero, add_zero, dPsi_gen, dPsiBar_gen]
      rw [Finset.sum_eq_single p₂]
      · simp only [↓reduceIte, zero_add, mul_one, hHatAlg_def, Algebra.smul_def]
        rw [← map_mul, ← map_sub]; congr 1; ring
      · intro q _ hq; simp [hq]
      · intro h'; exact (h' (Finset.mem_univ p₂)).elim
    rw [hfirst, hinv, hsecond, smul_mul_assoc, mul_sub, mul_smul_comm]
  have happly_fn :
      (corrPs1DerivDisc K D T u).apply (fun h k ↦ hAlg K p₁ h k * grassmannGen K p₂) =
        fun h k ↦ (T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K p₂) +
          (hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
            (∑ l : Fin K, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ)) -
            (T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) :=
    funext fun h ↦ funext fun k ↦ happly h k
  rw [happly_fn] at h0
  have hk_sub : ∀ h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
        (∑ l : Fin K, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ)) -
        (T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * W h k)) := fun h ↦
    ((hk₁ h).sub (hk₂ h)).congr (ae_of_all _ fun k ↦ by simp only [sub_mul, map_sub]; rfl)
  have hh_sub : Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
        (∑ l : Fin K, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ)) -
        (T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * W h k)) :=
    (hh₁.sub hh₂).congr (ae_of_all _ fun h ↦ by
      simp only [sub_mul, map_sub]; exact (integral_sub (hk₁ h) (hk₂ h)).symm)
  rw [pathExpectation_add K W _ _ hk₃ hk_sub hh₃ hh_sub,
    pathExpectation_sub K W _ _ hk₁ hk₂ hh₁ hh₂, pathExpectation_const_smul,
    pathExpectation_const_smul] at h0
  have hgoal : pathExpectation K W (fun h k ↦ hAlg K p₁ h k * algebraMap ℂ
        (ComplexGrassmannAlgebra K) (∑ l : Fin K, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ))) =
      (T : ℂ) * pathExpectation K W (fun h k ↦ hAlg K p₁ h k * hHatAlg K p₂ h k) -
        (T : ℂ) * pathExpectation K W (fun _ _ ↦ grassmannConjGen K p₁ * grassmannGen K p₂) := by
    rw [← sub_eq_zero]
    calc _ = (T : ℂ) * pathExpectation K W (fun _ _ ↦ grassmannConjGen K p₁ * grassmannGen K p₂) +
          (pathExpectation K W (fun h k ↦ hAlg K p₁ h k * algebraMap ℂ
            (ComplexGrassmannAlgebra K) (∑ l : Fin K, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ))) -
            (T : ℂ) * pathExpectation K W (fun h k ↦ hAlg K p₁ h k * hHatAlg K p₂ h k)) := by abel
      _ = 0 := h0
  simpa only [smul_eq_mul] using hgoal

private lemma sum_D_smul_pathExpectation {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (W : (Fin K → ℝ) → (Fin K → ℝ) → ComplexGrassmannAlgebra K) (q : Fin K)
    (F : Fin K → (Fin K → ℝ) → (Fin K → ℝ) → ComplexGrassmannAlgebra K)
    (hk : ∀ p₂ h, Integrable (fun k ↦ berezinIntegral K (((T : ℂ) • F p₂ h k) * W h k)))
    (hh : ∀ p₂, Integrable (fun h ↦ ∫ k, berezinIntegral K (((T : ℂ) • F p₂ h k) * W h k))) :
    (∑ p₂ : Fin K, (D q p₂ : ℂ) * ((T : ℂ) • pathExpectation K W (F p₂))) =
      (T : ℂ) • pathExpectation K W (fun h k ↦ ∑ p₂ : Fin K, (D q p₂ : ℂ) • F p₂ h k) := by
  have hsm : ∀ p₂, (D q p₂ : ℂ) * ((T : ℂ) • pathExpectation K W (F p₂)) =
      (D q p₂ : ℂ) * pathExpectation K W (fun h k ↦ (T : ℂ) • F p₂ h k) := fun p₂ ↦ by
    rw [pathExpectation_const_smul, smul_eq_mul]
  have heq : (fun h ↦ ∑ p₂ : Fin K, (D q p₂ : ℂ) * ∫ k, berezinIntegral K
        (((T : ℂ) • F p₂ h k) * W h k)) =
      fun h ↦ ∫ k, berezinIntegral K
        (((T : ℂ) • ∑ p₂ : Fin K, (D q p₂ : ℂ) • F p₂ h k) * W h k) := by
    ext h
    rw [Finset.sum_congr rfl fun p₂ _ ↦ (integral_const_mul _ _).symm,
      ← integral_finsetSum Finset.univ fun p₂ _ ↦ (hk p₂ h).const_mul _]
    congr 1; ext k
    rw [Finset.sum_congr rfl fun p₂ _ ↦ by rw [← smul_eq_mul, ← map_smul], ← map_sum]
    congr 1
    have h1 (p₂ : Fin K) : (D q p₂ : ℂ) • (((T : ℂ) • F p₂ h k) * W h k) =
        ((T : ℂ) • ((D q p₂ : ℂ) • F p₂ h k)) * W h k := by
      rw [← smul_mul_assoc, smul_comm (D q p₂ : ℂ) (T : ℂ)]
    rw [Finset.sum_congr rfl fun p₂ _ ↦ h1 p₂, ← Finset.sum_mul, ← Finset.smul_sum]
  calc (∑ p₂ : Fin K, (D q p₂ : ℂ) * ((T : ℂ) • pathExpectation K W (F p₂)))
      = ∑ p₂ : Fin K, (D q p₂ : ℂ) * ∫ h, ∫ k, berezinIntegral K
          (((T : ℂ) • F p₂ h k) * W h k) :=
        Finset.sum_congr rfl fun p₂ _ ↦ by rw [hsm p₂, pathExpectation_def, pathIntegral_def]
    _ = ∫ h, ∑ p₂ : Fin K, (D q p₂ : ℂ) * ∫ k, berezinIntegral K
          (((T : ℂ) • F p₂ h k) * W h k) := by
        rw [Finset.sum_congr rfl fun p₂ _ ↦ (integral_const_mul _ _).symm,
          ← integral_finsetSum Finset.univ fun p₂ _ ↦ (hh p₂).const_mul _]
    _ = ∫ h, ∫ k, berezinIntegral K
          (((T : ℂ) • ∑ p₂ : Fin K, (D q p₂ : ℂ) • F p₂ h k) * W h k) := by rw [heq]
    _ = (T : ℂ) • pathExpectation K W (fun h k ↦ ∑ p₂ : Fin K, (D q p₂ : ℂ) • F p₂ h k) := by
        rw [← pathIntegral_def, ← pathExpectation_def, pathExpectation_const_smul, smul_eq_mul]

/-- Correlated-noise `PS₁` Ward identity (Eq. 29, and Eq. 15 when `D = 1`). -/
theorem pathExpectation_corrPs1_ward_mul_D {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ}
    (hD : D.IsSymm) (hD_det : D.det ≠ 0) {T : ℝ} (hT : T ≠ 0)
    {u gradH : (Fin K → ℝ) → Fin K → ℝ} (p₁ q : Fin K)
    (hu : ∀ h p, DifferentiableAt ℝ (fun v ↦ u v p) h)
    (hgradH : ∀ h p, DifferentiableAt ℝ (fun v ↦ gradH v p) h)
    (hu₂ : ∀ h a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h)
    (hgradH₂ : ∀ h a b, DifferentiableAt ℝ
      (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h)
    (hSchwarz_u : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hSchwarz_gradH : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hk₁ : ∀ p₂ h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
        (∑ l : Fin K, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ))) * corrAdjSusyWeight K D T u gradH h k)))
    (hk₂ : ∀ p₂ h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K D T u gradH h k)))
    (hk₃ : ∀ p₂ h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K p₂)) *
        corrAdjSusyWeight K D T u gradH h k)))
    (hh₁ : ∀ p₂, Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
        (∑ l : Fin K, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ))) * corrAdjSusyWeight K D T u gradH h k)))
    (hh₂ : ∀ p₂, Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K D T u gradH h k)))
    (hh₃ : ∀ p₂, Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K p₂)) *
        corrAdjSusyWeight K D T u gradH h k)))
    (hHIBP : ∀ p₂ r, IsHIBPAdmissible K (fun h k ↦ (corrPs1DerivDisc K D T u).cH r *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K D T u gradH h k)))
    (hKIBP : ∀ p₂ r, IsKIBPAdmissible K (fun h k ↦ (corrPs1DerivDisc K D T u).cK r h *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K D T u gradH h k))) :
    pathExpectation K (corrAdjSusyWeight K D T u gradH)
        (fun h k ↦ hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (u h q : ℂ)) =
      (T : ℂ) • pathExpectation K (corrAdjSusyWeight K D T u gradH)
        (fun h k ↦ hAlg K p₁ h k * ∑ p₂ : Fin K, (D q p₂ : ℂ) • hHatAlg K p₂ h k) -
      (T : ℂ) • pathExpectation K (corrAdjSusyWeight K D T u gradH)
        (fun _ _ ↦ grassmannConjGen K p₁ * ∑ p₂ : Fin K, (D q p₂ : ℂ) • grassmannGen K p₂) := by
  let W := corrAdjSusyWeight K D T u gradH
  have hsum : (∑ p₂ : Fin K, (D q p₂ : ℂ) * pathExpectation K W (fun h k ↦ hAlg K p₁ h k *
      algebraMap ℂ (ComplexGrassmannAlgebra K) (∑ l : Fin K, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ)))) =
      ∑ p₂ : Fin K, (D q p₂ : ℂ) * ((T : ℂ) • pathExpectation K W
        (fun h k ↦ hAlg K p₁ h k * hHatAlg K p₂ h k) -
        (T : ℂ) • pathExpectation K W (fun _ _ ↦ grassmannConjGen K p₁ * grassmannGen K p₂)) :=
    Finset.sum_congr rfl fun p₂ _ ↦ congrArg ((D q p₂ : ℂ) * ·)
      (pathExpectation_corrPs1_ward hD hD_det hT p₁ p₂ hu hgradH hu₂ hgradH₂ hSchwarz_u
        hSchwarz_gradH (hk₁ p₂) (hk₂ p₂) (hk₃ p₂) (hh₁ p₂) (hh₂ p₂) (hh₃ p₂) (hHIBP p₂)
        (hKIBP p₂))
  have hlhs : (∑ p₂ : Fin K, (D q p₂ : ℂ) * pathExpectation K W (fun h k ↦ hAlg K p₁ h k *
      algebraMap ℂ (ComplexGrassmannAlgebra K) (∑ l : Fin K, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ)))) =
      pathExpectation K W (fun h k ↦ hAlg K p₁ h k *
        algebraMap ℂ (ComplexGrassmannAlgebra K) (u h q : ℂ)) := by
    simp only [pathExpectation_def, pathIntegral_def]
    rw [Finset.sum_congr rfl fun p₂ _ ↦ (integral_const_mul _ _).symm,
      ← integral_finsetSum Finset.univ fun p₂ _ ↦ (hh₁ p₂).const_mul _]
    congr 1; ext h
    rw [Finset.sum_congr rfl fun p₂ _ ↦ (integral_const_mul _ _).symm,
      ← integral_finsetSum Finset.univ fun p₂ _ ↦ (hk₁ p₂ h).const_mul _]
    congr 1; ext k
    rw [Finset.sum_congr rfl fun p₂ _ ↦ by rw [← smul_eq_mul, ← map_smul], ← map_sum]
    congr 1
    have h1 (p₂ : Fin K) : (D q p₂ : ℂ) • ((hAlg K p₁ h k * algebraMap ℂ
        (ComplexGrassmannAlgebra K) (∑ l : Fin K, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ))) * W h k) =
        (hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
          ((D q p₂ : ℂ) * ∑ l : Fin K, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ))) * W h k := by
      rw [← smul_mul_assoc, ← mul_smul_comm, Algebra.smul_def, ← map_mul]
    rw [Finset.sum_congr rfl fun p₂ _ ↦ h1 p₂, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum]
    congr 3
    have hid (l : Fin K) : (∑ p₂ : Fin K, (D q p₂ : ℂ) * (D⁻¹ p₂ l : ℂ)) =
        if q = l then 1 else 0 := by
      have h := congrFun (congrFun (Matrix.mul_nonsing_inv D (Ne.isUnit hD_det)) q) l
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      simpa [apply_ite Complex.ofReal] using congrArg Complex.ofReal h
    calc (∑ p₂ : Fin K, (D q p₂ : ℂ) * ∑ l : Fin K, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ))
        = ∑ l : Fin K, (∑ p₂ : Fin K, (D q p₂ : ℂ) * (D⁻¹ p₂ l : ℂ)) * (u h l : ℂ) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_; simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p₂ _ ↦ ?_; ring
      _ = (u h q : ℂ) := by
          simp_rw [hid, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hrhs1 := sum_D_smul_pathExpectation D T W q (fun p₂ h k ↦ hAlg K p₁ h k * hHatAlg K p₂ h k)
    hk₂ hh₂
  have hrhs2 := sum_D_smul_pathExpectation D T W q
    (fun p₂ _ _ ↦ grassmannConjGen K p₁ * grassmannGen K p₂) hk₃ hh₃
  have hf1 : (fun h k ↦ ∑ p₂ : Fin K, (D q p₂ : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) =
      fun h k ↦ hAlg K p₁ h k * ∑ p₂ : Fin K, (D q p₂ : ℂ) • hHatAlg K p₂ h k := by
    ext h k; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p₂ _ ↦ (mul_smul_comm _ _ _).symm
  have hf2 : (fun (_ _ : Fin K → ℝ) ↦ ∑ p₂ : Fin K, (D q p₂ : ℂ) •
        (grassmannConjGen K p₁ * grassmannGen K p₂)) =
      fun _ _ ↦ grassmannConjGen K p₁ * ∑ p₂ : Fin K, (D q p₂ : ℂ) • grassmannGen K p₂ := by
    ext _ _; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p₂ _ ↦ (mul_smul_comm _ _ _).symm
  rw [hf1] at hrhs1; rw [hf2] at hrhs2
  rw [hlhs] at hsum
  simp_rw [mul_sub, Finset.sum_sub_distrib] at hsum
  rwa [hrhs1, hrhs2] at hsum

/-- Unconditional discrete `PS₂` Ward identity (Eqs. 16 & 30):
`⟨h_{p₁} gradH_{p₂}⟩† = T ⟨h_{p₁} \hat{h}_{p₂}⟩† + T ⟨\bar{Ψ}_{p₁} Ψ_{p₂}⟩†`. -/
theorem pathExpectation_corrPs2_ward {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ}
    (hD : D.IsSymm) {T : ℝ} (hT : T ≠ 0)
    {u gradH : (Fin K → ℝ) → Fin K → ℝ} (p₁ p₂ : Fin K)
    (hu : ∀ h p, DifferentiableAt ℝ (fun v ↦ u v p) h)
    (hgradH : ∀ h p, DifferentiableAt ℝ (fun v ↦ gradH v p) h)
    (hu₂ : ∀ h a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h)
    (hgradH₂ : ∀ h a b, DifferentiableAt ℝ
      (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h)
    (hSchwarz_u : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hSchwarz_gradH : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hk₁ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) *
        corrAdjSusyWeight K D T u gradH h k)))
    (hk₂ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K D T u gradH h k)))
    (hk₃ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K p₂)) *
        corrAdjSusyWeight K D T u gradH h k)))
    (hh₁ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) *
        corrAdjSusyWeight K D T u gradH h k)))
    (hh₂ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K D T u gradH h k)))
    (hh₃ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K p₂)) *
        corrAdjSusyWeight K D T u gradH h k)))
    (hHIBP : ∀ r, IsHIBPAdmissible K (fun h k ↦ (corrPs2DerivDisc K T gradH).cH r *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K D T u gradH h k)))
    (hKIBP : ∀ r, IsKIBPAdmissible K (fun h k ↦ (corrPs2DerivDisc K T gradH).cK r h *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K D T u gradH h k))) :
    pathExpectation K (corrAdjSusyWeight K D T u gradH)
        (fun h k ↦ hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) =
      (T : ℂ) • pathExpectation K (corrAdjSusyWeight K D T u gradH)
        (fun h k ↦ hAlg K p₁ h k * hHatAlg K p₂ h k) +
      (T : ℂ) • pathExpectation K (corrAdjSusyWeight K D T u gradH)
        (fun _ _ ↦ grassmannConjGen K p₁ * grassmannGen K p₂) := by
  let W := corrAdjSusyWeight K D T u gradH
  have h0 := pathExpectation_superderiv_eq_zero (corrPs2DerivDisc K T gradH) (W := W)
    (O := fun h k ↦ hAlg K p₁ h k * grassmannGen K p₂)
    (fun h k ↦ corrPs2DerivDisc_corrAdjSusyWeight_eq_zero hD hT h k (hu h) (hgradH h)
      (hu₂ h) (hgradH₂ h) (hSchwarz_u h) (hSchwarz_gradH h))
    (fun h k ↦ algDiffAt_mul (algDiffAt_hAlg K p₁ h k) (algDiffAt_const K _ h))
    (fun h k ↦ algDiffAt_mul (algDiffAt_hAlg_k K p₁ h k) (algDiffAt_const K _ k))
    (fun h k ↦ corrAdjSusyWeight_diff_h D T (hu h) (hgradH h) (hu₂ h) (hgradH₂ h))
    (fun h k ↦ corrAdjSusyWeight_diff_k D T u gradH h k) hHIBP hKIBP
  have happly (h k : Fin K → ℝ) :
      (corrPs2DerivDisc K T gradH).apply (fun v w ↦ hAlg K p₁ v w * grassmannGen K p₂) h k =
        (T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K p₂) +
          ((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k) -
            hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) := by
    rw [(corrPs2DerivDisc K T gradH).apply_mul (algDiffAt_hAlg K p₁ h k) (algDiffAt_const K _ h)
      (algDiffAt_hAlg_k K p₁ h k) (algDiffAt_const K _ k)]
    have hfirst := apply_hAlg_of_cH (corrPs2DerivDisc K T gradH) T (fun _ ↦ rfl) p₁ h k
    have hinv : CliffordAlgebra.involute (Q := 0) (hAlg K p₁ h k) = hAlg K p₁ h k := by
      simp [hAlg_def]
    have hsecond : (corrPs2DerivDisc K T gradH).apply (fun _ _ ↦ grassmannGen K p₂) h k =
        (T : ℂ) • hHatAlg K p₂ h k -
          algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ) := by
      simp only [OddSuperderiv.apply_def, corrPs2DerivDisc, dH_def, dK_def, coordPartialAlg_const,
        mul_zero, add_zero, dPsiBar_gen, map_zero, dPsi_gen]
      rw [Finset.sum_eq_single p₂]
      · simp only [↓reduceIte, zero_add, mul_one, hHatAlg_def, Algebra.smul_def]
        rw [← map_mul, ← map_sub]; congr 1; ring
      · intro q _ hq; simp [hq]
      · intro h'; exact (h' (Finset.mem_univ p₂)).elim
    rw [hfirst, hinv, hsecond, smul_mul_assoc, mul_sub, mul_smul_comm]
  have happly_fn :
      (corrPs2DerivDisc K T gradH).apply (fun h k ↦ hAlg K p₁ h k * grassmannGen K p₂) =
        fun h k ↦ (T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K p₂) +
          ((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k) -
            hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) :=
    funext fun h ↦ funext fun k ↦ happly h k
  rw [happly_fn] at h0
  have hk_sub : ∀ h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k) -
        hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) * W h k)) :=
    fun h ↦ ((hk₂ h).sub (hk₁ h)).congr (ae_of_all _ fun k ↦ by simp only [sub_mul, map_sub]; rfl)
  have hh_sub : Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k) -
        hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) * W h k)) :=
    (hh₂.sub hh₁).congr (ae_of_all _ fun h ↦ by
      simp only [sub_mul, map_sub]; exact (integral_sub (hk₂ h) (hk₁ h)).symm)
  rw [pathExpectation_add K W _ _ hk₃ hk_sub hh₃ hh_sub,
    pathExpectation_sub K W _ _ hk₂ hk₁ hh₂ hh₁, pathExpectation_const_smul,
    pathExpectation_const_smul] at h0
  have hgoal : pathExpectation K W
        (fun h k ↦ hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) =
      (T : ℂ) * pathExpectation K W (fun h k ↦ hAlg K p₁ h k * hHatAlg K p₂ h k) +
        (T : ℂ) * pathExpectation K W (fun _ _ ↦ grassmannConjGen K p₁ * grassmannGen K p₂) := by
    rw [← sub_eq_zero]
    calc _ = -((T : ℂ) * pathExpectation K W (fun _ _ ↦ grassmannConjGen K p₁ * grassmannGen K p₂) +
          ((T : ℂ) * pathExpectation K W (fun h k ↦ hAlg K p₁ h k * hHatAlg K p₂ h k) -
            pathExpectation K W (fun h k ↦
              hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)))) := by
          abel
      _ = 0 := by rw [h0, neg_zero]
  simpa only [smul_eq_mul] using hgoal

private lemma adjoint_berezin_causal_eq_zero {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ) (timeIdx : Fin K → ℕ)
    (hTri : ∀ h r q, timeIdx r < timeIdx q → corrAdjSusyMat K D u gradH h r q = 0)
    (hDet : ∀ h, (corrAdjSusyMat K D u gradH h).det ≠ 0)
    {p₁ p₂ : Fin K} (hlt : timeIdx p₂ < timeIdx p₁) (h k : Fin K → ℝ) :
    berezinIntegral K ((grassmannConjGen K p₁ * grassmannGen K p₂) *
      corrAdjSusyWeight K D T u gradH h k) = 0 := by
  rw [corrAdjSusyWeight_eq_smul_exp, mul_smul_comm, map_smul,
    berezinIntegral_conjGen_mul_gen_exp_quadratic]
  let B := corrAdjSusyMat K D u gradH h
  have hBlock : B.BlockTriangular (OrderDual.toDual ∘ timeIdx) := fun r q hrq ↦ hTri h r q hrq
  let : Invertible B.det := invertibleOfNonzero (hDet h)
  let : Invertible B := Matrix.invertibleOfDetInvertible B
  have hinv : B⁻¹ p₂ p₁ = 0 :=
    (Matrix.blockTriangular_inv_of_blockTriangular hBlock) (i := p₂) (j := p₁) hlt
  have hadj : B.adjugate = B.det • B⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ (hDet h), one_smul]
  change Complex.exp (-corrAdjSusyBos K D T u gradH h k) • (B.adjugate p₂ p₁) = 0
  rw [hadj, Matrix.smul_apply, hinv, smul_zero, smul_zero]

/-- Unconditional adjoint Grassmann causality (Footnote 6):
if `corrAdjSusyMat K D u gradH h` is block lower-triangular with respect to `timeIdx` and
invertible everywhere, then `⟨\bar{Ψ}_{p₁} Ψ_{p₂}⟩† = 0` for `timeIdx p₂ < timeIdx p₁`. -/
theorem adjoint_causal_grassmann_eq_zero {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (u gradH : (Fin K → ℝ) → Fin K → ℝ) (timeIdx : Fin K → ℕ)
    (hTri : ∀ h r q, timeIdx r < timeIdx q → corrAdjSusyMat K D u gradH h r q = 0)
    (hDet : ∀ h, (corrAdjSusyMat K D u gradH h).det ≠ 0)
    {p₁ p₂ : Fin K} (hlt : timeIdx p₂ < timeIdx p₁) :
    pathExpectation K (corrAdjSusyWeight K D T u gradH)
      (fun _ _ ↦ grassmannConjGen K p₁ * grassmannGen K p₂) = 0 := by
  simp only [pathExpectation_def, pathIntegral_def,
    adjoint_berezin_causal_eq_zero D T u gradH timeIdx hTri hDet hlt, integral_zero]

/-- Unconditional causal modified FDR for the driving sector (Eqs. 17 & 29) for `t₁ > t₂`. -/
theorem adjoint_modified_fdr_driving_of_causal {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ}
    (hD : D.IsSymm) (hD_det : D.det ≠ 0) {T : ℝ} (hT : T ≠ 0)
    {u gradH : (Fin K → ℝ) → Fin K → ℝ} (timeIdx : Fin K → ℕ)
    (hTri : ∀ h r q, timeIdx r < timeIdx q → corrAdjSusyMat K D u gradH h r q = 0)
    (hDet : ∀ h, (corrAdjSusyMat K D u gradH h).det ≠ 0)
    {p₁ q : Fin K} (hlt : ∀ p₂ : Fin K, D q p₂ ≠ 0 → timeIdx p₂ < timeIdx p₁)
    (hu : ∀ h p, DifferentiableAt ℝ (fun v ↦ u v p) h)
    (hgradH : ∀ h p, DifferentiableAt ℝ (fun v ↦ gradH v p) h)
    (hu₂ : ∀ h a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h)
    (hgradH₂ : ∀ h a b, DifferentiableAt ℝ
      (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h)
    (hSchwarz_u : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hSchwarz_gradH : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hk₁ : ∀ p₂ h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
        (∑ l : Fin K, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ))) * corrAdjSusyWeight K D T u gradH h k)))
    (hk₂ : ∀ p₂ h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K D T u gradH h k)))
    (hk₃ : ∀ p₂ h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K p₂)) *
        corrAdjSusyWeight K D T u gradH h k)))
    (hh₁ : ∀ p₂, Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K)
        (∑ l : Fin K, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ))) * corrAdjSusyWeight K D T u gradH h k)))
    (hh₂ : ∀ p₂, Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K D T u gradH h k)))
    (hh₃ : ∀ p₂, Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K p₂)) *
        corrAdjSusyWeight K D T u gradH h k)))
    (hHIBP : ∀ p₂ r, IsHIBPAdmissible K (fun h k ↦ (corrPs1DerivDisc K D T u).cH r *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K D T u gradH h k)))
    (hKIBP : ∀ p₂ r, IsKIBPAdmissible K (fun h k ↦ (corrPs1DerivDisc K D T u).cK r h *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K D T u gradH h k))) :
    pathExpectation K (corrAdjSusyWeight K D T u gradH)
        (fun h k ↦ hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (u h q : ℂ)) =
      (T : ℂ) • pathExpectation K (corrAdjSusyWeight K D T u gradH)
        (fun h k ↦ hAlg K p₁ h k * ∑ p₂ : Fin K, (D q p₂ : ℂ) • hHatAlg K p₂ h k) := by
  have hward := pathExpectation_corrPs1_ward_mul_D hD hD_det hT p₁ q hu hgradH hu₂ hgradH₂
    hSchwarz_u hSchwarz_gradH hk₁ hk₂ hk₃ hh₁ hh₂ hh₃ hHIBP hKIBP
  have hgrass : pathExpectation K (corrAdjSusyWeight K D T u gradH)
      (fun _ _ ↦ grassmannConjGen K p₁ * ∑ p₂ : Fin K, (D q p₂ : ℂ) • grassmannGen K p₂) = 0 := by
    have hber (h k : Fin K → ℝ) :
        berezinIntegral K ((grassmannConjGen K p₁ * ∑ p₂ : Fin K,
          (D q p₂ : ℂ) • grassmannGen K p₂) * corrAdjSusyWeight K D T u gradH h k) = 0 := by
      simp_rw [Finset.mul_sum, mul_smul_comm, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul]
      refine Finset.sum_eq_zero fun p₂ _ ↦ ?_
      by_cases hdq : D q p₂ = 0
      · simp [hdq]
      · rw [adjoint_berezin_causal_eq_zero D T u gradH timeIdx hTri hDet (hlt p₂ hdq), smul_zero]
    simp only [pathExpectation_def, pathIntegral_def, hber, integral_zero]
  rwa [hgrass, smul_zero, sub_zero] at hward
/-- Unconditional causal modified FDR for the quasi-potential sector (Eqs. 18 & 30). -/
theorem adjoint_modified_fdr_potential_of_causal {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ}
    (hD : D.IsSymm) {T : ℝ} (hT : T ≠ 0) {u gradH : (Fin K → ℝ) → Fin K → ℝ} (timeIdx : Fin K → ℕ)
    (hTri : ∀ h r q, timeIdx r < timeIdx q → corrAdjSusyMat K D u gradH h r q = 0)
    (hDet : ∀ h, (corrAdjSusyMat K D u gradH h).det ≠ 0)
    {p₁ p₂ : Fin K} (hlt : timeIdx p₂ < timeIdx p₁)
    (hu : ∀ h p, DifferentiableAt ℝ (fun v ↦ u v p) h)
    (hgradH : ∀ h p, DifferentiableAt ℝ (fun v ↦ gradH v p) h)
    (hu₂ : ∀ h a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h)
    (hgradH₂ : ∀ h a b, DifferentiableAt ℝ
      (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h)
    (hSchwarz_u : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hSchwarz_gradH : ∀ h a b c,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single c 1)) h (Pi.single b 1))
    (hk₁ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) *
        corrAdjSusyWeight K D T u gradH h k)))
    (hk₂ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K D T u gradH h k)))
    (hk₃ : ∀ h, Integrable (fun k ↦ berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K p₂)) *
        corrAdjSusyWeight K D T u gradH h k)))
    (hh₁ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      ((hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) *
        corrAdjSusyWeight K D T u gradH h k)))
    (hh₂ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (hAlg K p₁ h k * hHatAlg K p₂ h k)) * corrAdjSusyWeight K D T u gradH h k)))
    (hh₃ : Integrable (fun h ↦ ∫ k, berezinIntegral K
      (((T : ℂ) • (grassmannConjGen K p₁ * grassmannGen K p₂)) *
        corrAdjSusyWeight K D T u gradH h k)))
    (hHIBP : ∀ r, IsHIBPAdmissible K (fun h k ↦ (corrPs2DerivDisc K T gradH).cH r *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K D T u gradH h k)))
    (hKIBP : ∀ r, IsKIBPAdmissible K (fun h k ↦ (corrPs2DerivDisc K T gradH).cK r h *
      ((hAlg K p₁ h k * grassmannGen K p₂) * corrAdjSusyWeight K D T u gradH h k))) :
    pathExpectation K (corrAdjSusyWeight K D T u gradH)
        (fun h k ↦ hAlg K p₁ h k * algebraMap ℂ (ComplexGrassmannAlgebra K) (gradH h p₂ : ℂ)) =
      (T : ℂ) • pathExpectation K (corrAdjSusyWeight K D T u gradH)
        (fun h k ↦ hAlg K p₁ h k * hHatAlg K p₂ h k) := by
  have hward := pathExpectation_corrPs2_ward hD hT p₁ p₂ hu hgradH hu₂ hgradH₂ hSchwarz_u
    hSchwarz_gradH hk₁ hk₂ hk₃ hh₁ hh₂ hh₃ hHIBP hKIBP
  rwa [adjoint_causal_grassmann_eq_zero D T u gradH timeIdx hTri hDet hlt, smul_zero,
    add_zero] at hward
end AdjointDiscreteSUSY
end Papers.arxiv_2101_08766
