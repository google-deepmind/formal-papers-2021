module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shailesh Trivedi,
   "Bounded point evaluation for operators with the wandering subspace property",
   arXiv:2109.10846 (v2), https://arxiv.org/abs/2109.10846.
   Original paper copyright (c) 2021 Shailesh Trivedi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2109_10846.BoundedPointEvaluation
public import Papers.arxiv_2109_10846.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Circular Symmetry and Projection Characterization of Bounded Point Evaluations

Formalization under standard Lean axioms of Proposition 2.3 and Theorem 2.4 from Section 2 of
Shailesh Trivedi, *Bounded point evaluation for operators with the wandering subspace property*
(`arXiv:2109.10846v2`), together with an explicit infinite-multiplicity counterexample on
$\ell^2(\mathbb{N} \times \mathbb{N})$ establishing the necessity of the Bessel bound in
Theorem 2.4(iii).

1. **Circular symmetry of $\mathrm{bpe}(T)$ (Proposition 2.3)**: for any nonzero $c \in \mathbb{C}$
   and any bounded operator $T$, $w \in \mathrm{bpe}(c T) \iff c w \in \mathrm{bpe}(T)$. When $T$
   is circular, the intertwining unitary $U_\theta$ ($U_\theta T = e^{i\theta} T U_\theta$) yields
   $\mathrm{bpe}(e^{i\theta} T) = \mathrm{bpe}(T)$, so $w \in \mathrm{bpe}(T)$ implies
   $e^{i\theta} w \in \mathrm{bpe}(T)$ for all $\theta \in \mathbb{R}$.
2. **Projection characterization of $\mathrm{bpe}(T)$ (Theorem 2.4)**: for an operator $T$ with
   the wandering subspace property on a complex Hilbert space $H$, let $P_w|_{\ker T^*}$ denote
   the restriction of the orthogonal projection onto $\ker(T^* - \overline{w} I)$ to $\ker T^*$.
   Then $w \in \mathrm{bpe}(T)$ if and only if
   $P_w|_{\ker T^*} : \ker T^* \to \ker(T^* - \overline{w} I)$ is bijective, which for any
   Hilbert basis $\{b_i\}_{i \in \iota}$ of $\ker T^*$ is equivalent to the existence of a
   biorthogonal family $\{y_j\}_{j \in \iota} \subseteq \ker(T^* - \overline{w} I)$
   ($\langle b_i, y_j \rangle = \delta_{ij}$) satisfying a Bessel bound
   $\sum_j |\langle h, y_j \rangle|^2 \le C \|h\|^2$. When $\ker T^*$ is finite-dimensional,
   the Bessel bound holds automatically.
3. **Counterexample in infinite multiplicity**: an explicit bounded weighted unilateral shift $T$
   on $\ell^2(\mathbb{N} \times \mathbb{N})$ with the wandering subspace property and
   $\dim \ker T^* = \infty$ admitting a biorthogonal sequence in $\ker(T^* - I)$ to an
   orthonormal basis of $\ker T^*$ while $1 \notin \mathrm{bpe}(T)$.

## Main declarations

* `mem_bpe_smul_iff`, `IsCircular.bpe_exp_mul_smul_eq`, `bpe_exp_mul_smul_eq`,
  `IsCircular.exp_mul_mem_bpe`
* `kerProjAdjointEigenspace`, `kerProjAdjointEigenspace_def`, `coe_kerProjAdjointEigenspace_apply`
* `HasWanderingSubspaceProperty.mem_bpe_iff_bijective_kerProjAdjointEigenspace`,
  `HasWanderingSubspaceProperty.mem_bpe_iff_nonempty_equiv_kerProjAdjointEigenspace`,
  `HasWanderingSubspaceProperty.mem_bpe_tfae`,
  `HasWanderingSubspaceProperty.mem_bpe_iff_exists_biorthogonal_of_fintype`
* `infMultCounterexampleOp`, `hasWanderingSubspaceProperty_infMultCounterexampleOp`,
  `mem_ker_infMultCounterexampleOp_adjoint_iff`, `infMultCounterexampleKerBasis`,
  `coe_infMultCounterexampleKerBasis_apply`, `infMultCounterexampleEigenvectorAt`,
  `infMultCounterexampleEigenvector`, `infMultCounterexampleEigenvectorAt_mem_ker`,
  `inner_infMultCounterexampleKerBasis_eigenvectorAt`, `infMultCounterexampleEigenvector_mem_ker`,
  `inner_infMultCounterexampleKerBasis_eigenvector`, `ne_zero_notMem_bpe_infMultCounterexampleOp`,
  `one_notMem_bpe_infMultCounterexampleOp`,
  `exists_biorthogonal_and_notMem_bpe_infMultCounterexampleOp`,
  `isCircular_infMultCounterexampleOp`, `isAnalyticOperator_infMultCounterexampleOp`,
  `infMultCounterexampleOp_nontrivial_circular_analytic_wandering`

## Source correspondence

* Proposition 2.3 (`arXiv:2109.10846v2`, `main.tex`, lines 495–517, eq. (2.2)):
  `mem_bpe_smul_iff`, `IsCircular.bpe_exp_mul_smul_eq`, `bpe_exp_mul_smul_eq`,
  `IsCircular.exp_mul_mem_bpe`.
* Theorem 2.4 (`arXiv:2109.10846v2`, `main.tex`, lines 521–563):
  `kerProjAdjointEigenspace`,
  `HasWanderingSubspaceProperty.mem_bpe_iff_bijective_kerProjAdjointEigenspace`,
  `HasWanderingSubspaceProperty.mem_bpe_iff_nonempty_equiv_kerProjAdjointEigenspace`,
  `HasWanderingSubspaceProperty.mem_bpe_tfae`,
  `HasWanderingSubspaceProperty.mem_bpe_iff_exists_biorthogonal_of_fintype`.

## Formalization Notes

* Theorem 2.4(iii) (`arXiv:2109.10846v2`, `main.tex`, line 526) omits the Bessel
  bound $\sum_j |\langle h, y_j \rangle|^2 \le C \|h\|^2$ when $\dim \ker T^* = \infty$; on
  $\ell^2(\mathbb{N} \times \mathbb{N})$, `infMultCounterexampleOp` admits a biorthogonal
  sequence `infMultCounterexampleEigenvector` in $\ker(T^* - I)$ while
  `one_notMem_bpe_infMultCounterexampleOp` proves $1 \notin \mathrm{bpe}(T)$.
-/

public section

namespace Papers.arxiv_2109_10846

open ContinuousLinearMap Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Circular symmetry of $\mathrm{bpe}(T)$ (Proposition 2.3) -/

section CircularSymmetry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma adjoint_smul_apply (T : H →L[ℂ] H) (c : ℂ) (x : H) :
    (c • T).adjoint x = star c • T.adjoint x := by
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [adjoint_inner_right, smul_apply, inner_smul_left, inner_smul_right, adjoint_inner_right]; rfl

private lemma ker_adjoint_smul_eq (T : H →L[ℂ] H) {c : ℂ} (hc : c ≠ 0) :
    LinearMap.ker (c • T).adjoint.toLinearMap = LinearMap.ker T.adjoint.toLinearMap := by
  ext x; simp only [LinearMap.mem_ker, coe_coe, adjoint_smul_apply]
  exact smul_eq_zero_iff_right (star_ne_zero.mpr hc)

private noncomputable def kerAdjointSmulEquiv (T : H →L[ℂ] H) {c : ℂ} (hc : c ≠ 0) :
    ↥(LinearMap.ker (c • T).adjoint.toLinearMap) ≃ₗ[ℂ] ↥(LinearMap.ker T.adjoint.toLinearMap) :=
  LinearEquiv.ofEq _ _ (ker_adjoint_smul_eq T hc)

@[simp]
private lemma coe_kerAdjointSmulEquiv_symm_apply (T : H →L[ℂ] H) {c : ℂ} (hc : c ≠ 0)
    (x : ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    (((kerAdjointSmulEquiv T hc).symm x : ↥(LinearMap.ker (c • T).adjoint.toLinearMap)) : H) =
      (x : H) := rfl

private lemma finsupp_sum_single_apply {α M : Type*} [AddCommMonoid M] [AddCommMonoid α]
    (q : ℕ →₀ M) (f : ℕ → M → α) (m : ℕ) (hf0 : ∀ n, f n 0 = 0) :
    (q.sum fun n x ↦ Finsupp.single n (f n x)) m = f m (q m) := by
  have hcoe : ∀ (s : Finset ℕ) (g : ℕ → ℕ →₀ α), (∑ a ∈ s, g a) m = ∑ a ∈ s, g a m := by
    intro s g; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih]
  rw [Finsupp.sum, hcoe]; by_cases hm : m ∈ q.support
  · rw [Finset.sum_eq_single m]; · simp
    · exact fun _ _ hnm ↦ Finsupp.single_eq_of_ne hnm.symm
    · exact fun hnot ↦ absurd hm hnot
  · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hm, hf0]
    exact fun _ hn ↦ Finsupp.single_eq_of_ne (fun hnm ↦ hm (hnm ▸ hn))

private lemma div_mem_bpe_of_mem_bpe_smul (T : H →L[ℂ] H) {c : ℂ} (hc : c ≠ 0) {u : ℂ}
    (hu : u ∈ bpe (c • T)) : u / c ∈ bpe T := by
  rw [mem_bpe_iff, isBoundedPointEvaluation_def] at hu ⊢
  rcases hu with ⟨d, hd0, hd⟩; refine ⟨d, hd0, fun q ↦ ?_⟩
  let e := kerAdjointSmulEquiv T hc
  let p : ℕ →₀ ↥(LinearMap.ker (c • T).adjoint.toLinearMap) :=
    q.sum fun n x ↦ Finsupp.single n (e.symm ((c ^ n)⁻¹ • x))
  have hp_apply : ∀ m : ℕ, p m = e.symm ((c ^ m)⁻¹ • q m) := fun m ↦
    finsupp_sum_single_apply q (fun n x ↦ e.symm ((c ^ n)⁻¹ • x)) m (fun _ ↦ by simp)
  have hp_supp : p.support = q.support := by
    ext m; simp only [Finsupp.mem_support_iff, ne_eq, hp_apply, EmbeddingLike.map_eq_zero_iff,
      smul_eq_zero, inv_eq_zero, pow_eq_zero_iff', hc, false_and, false_or]
  have hker_eq : (evalKerPoly (c • T) u p : H) = (evalKerPoly T (u / c) q : H) := by
    rw [evalKerPoly_def, evalKerPoly_def, Finsupp.sum, Finsupp.sum, Submodule.coe_sum,
      Submodule.coe_sum, hp_supp]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, hp_apply,
      coe_kerAdjointSmulEquiv_symm_apply, Submodule.coe_smul_of_tower, smul_smul, div_eq_mul_inv,
      mul_pow, inv_pow, mul_comm (u ^ n)]
  have hop_eq : evalOpKerPoly (c • T) p = evalOpKerPoly T q := by
    rw [evalOpKerPoly_def, evalOpKerPoly_def, Finsupp.sum, Finsupp.sum, hp_supp]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hp_apply, coe_kerAdjointSmulEquiv_symm_apply, Submodule.coe_smul_of_tower, smul_pow,
      smul_apply, map_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero n hc), one_smul]
  have h := hd p; rw [← Submodule.norm_coe, hker_eq, hop_eq, Submodule.norm_coe] at h; exact h

/-- Scaling an operator by a nonzero complex scalar $c$ scales its bounded point evaluations by
$c$: $w \in \mathrm{bpe}(c T) \iff w / c \in \mathrm{bpe}(T)$. -/
theorem mem_bpe_smul_iff {T : H →L[ℂ] H} {c : ℂ} (hc : c ≠ 0) (w : ℂ) :
    w ∈ bpe (c • T) ↔ w / c ∈ bpe T := by
  refine ⟨div_mem_bpe_of_mem_bpe_smul T hc, fun hwc ↦ ?_⟩
  have hwc' : w / c ∈ bpe (c⁻¹ • (c • T)) := by rwa [inv_smul_smul₀ hc]
  have h1 := div_mem_bpe_of_mem_bpe_smul (c • T) (inv_ne_zero hc) hwc'
  rwa [div_inv_eq_mul, div_mul_cancel₀ w hc] at h1

private lemma bpe_subset_bpe_smul_of_intertwine {T : H →L[ℂ] H} {c : ℂ} (hc : c ≠ 0)
    {U : H ≃ₗᵢ[ℂ] H} (hU : ∀ x : H, U (T x) = c • T (U x)) : bpe T ⊆ bpe (c • T) := by
  intro w hw; rw [mem_bpe_iff, isBoundedPointEvaluation_def] at hw ⊢
  rcases hw with ⟨d, hd0, hd⟩; refine ⟨d, hd0, fun p ↦ ?_⟩
  have hker_U : ∀ x : H, U.symm x ∈ LinearMap.ker T.adjoint.toLinearMap ↔
      x ∈ LinearMap.ker (c • T).adjoint.toLinearMap := by
    intro x; simp only [LinearMap.mem_ker, coe_coe, adjoint_smul_apply]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hadj : T.adjoint x = 0 := by
        refine ext_inner_left ℂ fun y ↦ ?_; rw [inner_zero_right, adjoint_inner_right]
        have h1 : c • T y = U (T (U.symm y)) := by rw [hU (U.symm y), U.apply_symm_apply]
        have hin : star c * ⟪T y, x⟫_ℂ = 0 := by
          calc star c * ⟪T y, x⟫_ℂ = ⟪c • T y, x⟫_ℂ := (inner_smul_left _ _ _).symm
            _ = ⟪U (T (U.symm y)), U (U.symm x)⟫_ℂ := by rw [h1, U.apply_symm_apply]
            _ = ⟪T (U.symm y), U.symm x⟫_ℂ := U.inner_map_map _ _
            _ = ⟪U.symm y, T.adjoint (U.symm x)⟫_ℂ := (adjoint_inner_right _ _ _).symm
            _ = 0 := by rw [hx, inner_zero_right]
        exact (mul_eq_zero.mp hin).resolve_left (star_ne_zero.mpr hc)
      rw [hadj, smul_zero]
    · have hTx : T.adjoint x = 0 := (smul_eq_zero_iff_right (star_ne_zero.mpr hc)).mp hx
      refine ext_inner_left ℂ fun y ↦ ?_; rw [inner_zero_right, adjoint_inner_right]
      have hin : ⟪T y, U.symm x⟫_ℂ = ⟪U (T y), x⟫_ℂ := by
        simpa [U.apply_symm_apply] using (U.inner_map_map (T y) (U.symm x)).symm
      rw [hin, hU y, inner_smul_left, ← adjoint_inner_right, hTx, inner_zero_right, mul_zero]
  let q : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap) :=
    p.sum fun n x ↦ Finsupp.single n ⟨U.symm (x : H), (hker_U (x : H)).mpr x.2⟩
  have hq_apply : ∀ m : ℕ, (q m : H) = U.symm (p m : H) := fun m ↦
    congrArg Subtype.val (finsupp_sum_single_apply p
      (fun n x ↦ (⟨U.symm (x : H), (hker_U (x : H)).mpr x.2⟩ :
        ↥(LinearMap.ker T.adjoint.toLinearMap))) m (fun _ ↦ by ext; simp))
  have hq_supp : q.support = p.support := by
    ext m; simp only [Finsupp.mem_support_iff, ne_eq, ← Subtype.coe_inj, ZeroMemClass.coe_zero,
      hq_apply, EmbeddingLike.map_eq_zero_iff]
  have hpow : ∀ (n : ℕ) (y : H), U ((T ^ n) y) = ((c • T) ^ n) (U y) := fun n ↦ by
    induction n with
    | zero => exact fun _ ↦ rfl
    | succ n ih =>
      intro y; rw [pow_succ', mul_apply_eq_comp, hU, ih, pow_succ', mul_apply_eq_comp, smul_apply]
  have hker_U_eval : (evalKerPoly (c • T) w p : H) = U (evalKerPoly T w q : H) := by
    rw [evalKerPoly_def, evalKerPoly_def, Finsupp.sum, Finsupp.sum, Submodule.coe_sum,
      Submodule.coe_sum, map_sum, hq_supp]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, hq_apply, U.map_smul,
      U.apply_symm_apply]
  have hop_U_eval : evalOpKerPoly (c • T) p = U (evalOpKerPoly T q) := by
    rw [evalOpKerPoly_def, evalOpKerPoly_def, Finsupp.sum, Finsupp.sum, map_sum, hq_supp]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [hq_apply, hpow, U.apply_symm_apply]
  calc ‖evalKerPoly (c • T) w p‖ = ‖(evalKerPoly (c • T) w p : H)‖ := (Submodule.norm_coe _).symm
    _ = ‖U (evalKerPoly T w q : H)‖ := by rw [hker_U_eval]
    _ = ‖(evalKerPoly T w q : H)‖ := U.norm_map _
    _ = ‖evalKerPoly T w q‖ := Submodule.norm_coe _
    _ ≤ d * ‖evalOpKerPoly T q‖ := hd q
    _ = d * ‖U (evalOpKerPoly T q)‖ := by rw [U.norm_map]
    _ = d * ‖evalOpKerPoly (c • T) p‖ := by rw [hop_U_eval]

/-- If a unitary `U` intertwines `T` with `exp(θ * I) • T`, then `bpe (exp(θ * I) • T) = bpe T`. -/
theorem bpe_exp_mul_smul_eq {T : H →L[ℂ] H} {θ : ℝ} {U : H ≃ₗᵢ[ℂ] H}
    (hU : ∀ x : H, U (T x) = Complex.exp (θ * Complex.I) • T (U x)) :
    bpe (Complex.exp (θ * Complex.I) • T) = bpe T := by
  refine subset_antisymm ?_ (bpe_subset_bpe_smul_of_intertwine (Complex.exp_ne_zero _) hU)
  intro w hw; have h1 := (mem_bpe_smul_iff (Complex.exp_ne_zero _) w).mp hw
  have h2 := bpe_subset_bpe_smul_of_intertwine (Complex.exp_ne_zero _)
    (symm_intertwine_of_intertwine hU) h1
  have h3 := (mem_bpe_smul_iff (Complex.exp_ne_zero _) _).mp h2
  have hexp : Complex.exp ((-θ : ℝ) * Complex.I) * Complex.exp (θ * Complex.I) = 1 := by
    rw [← Complex.exp_add, Complex.ofReal_neg]
    have hzero : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
    rw [hzero, Complex.exp_zero]
  rwa [div_div, mul_comm (Complex.exp _), hexp, div_one] at h3

/-- If `T` is circular, then `bpe (exp(θ * I) • T) = bpe T` for every `θ : ℝ`. -/
theorem IsCircular.bpe_exp_mul_smul_eq {T : H →L[ℂ] H} (hT : IsCircular T) (θ : ℝ) :
    bpe (Complex.exp (θ * Complex.I) • T) = bpe T := by
  rw [isCircular_iff] at hT; obtain ⟨U, hU⟩ := hT θ
  exact Papers.arxiv_2109_10846.bpe_exp_mul_smul_eq hU

/-- The set `bpe T` of bounded point evaluations of a circular operator is rotationally
invariant: `w ∈ bpe T → exp(θ * I) * w ∈ bpe T`. -/
theorem IsCircular.exp_mul_mem_bpe {T : H →L[ℂ] H} (hT : IsCircular T) (θ : ℝ) {w : ℂ}
    (hw : w ∈ bpe T) : Complex.exp (θ * Complex.I) * w ∈ bpe T := by
  rw [← hT.bpe_exp_mul_smul_eq θ, mem_bpe_smul_iff (Complex.exp_ne_zero _),
    mul_div_cancel_left₀ w (Complex.exp_ne_zero _)]; exact hw

end CircularSymmetry

/-! ### 2. Projection characterization of $\mathrm{bpe}(T)$ (Theorem 2.4) -/

section ProjectionCharacterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The restriction $P_w|_{\ker T^*} : \ker T^* \to \ker(T^* - \overline{w} I)$ of the
orthogonal projection onto $\ker(T^* - \overline{w} I)$ to $\ker T^*$. -/
@[expose] noncomputable def kerProjAdjointEigenspace (T : H →L[ℂ] H) (w : ℂ) :
    ↥(LinearMap.ker T.adjoint.toLinearMap) →L[ℂ]
      ↥(LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap) :=
  ((LinearMap.ker
    (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap).orthogonalProjectionOnto).comp
    (LinearMap.ker T.adjoint.toLinearMap).subtypeL

theorem kerProjAdjointEigenspace_def (T : H →L[ℂ] H) (w : ℂ) :
    kerProjAdjointEigenspace T w =
      ((LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap)
        |>.orthogonalProjectionOnto).comp (LinearMap.ker T.adjoint.toLinearMap).subtypeL := rfl

theorem coe_kerProjAdjointEigenspace_apply (T : H →L[ℂ] H) (w : ℂ)
    (x : ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    (kerProjAdjointEigenspace T w x : H) =
      (LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap).starProjection
        (x : H) := rfl

private lemma starProjection_ker_adjoint_sub_pow_eq_zero (T : H →L[ℂ] H) (w : ℂ) {n : ℕ}
    (hn : n ≠ 0) (u : H) :
    (LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap).starProjection
      (((T - w • ContinuousLinearMap.id ℂ H) ^ n) u) = 0 := by
  let Kw : Submodule ℂ H :=
    LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap
  rw [Kw.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal']
  intro v hv; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ', mul_apply_eq_comp, sub_apply, smul_apply, id_apply, inner_sub_left,
    ← adjoint_inner_right, inner_smul_left]
  have hv' : T.adjoint v = star w • v := by
    change (T.adjoint - star w • ContinuousLinearMap.id ℂ H) v = 0 at hv
    rwa [sub_apply, smul_apply, id_apply, sub_eq_zero] at hv
  rw [hv', inner_smul_right, starRingEnd_apply, sub_self]

private lemma surjective_kerProjAdjointEigenspace_of_isClosed_range
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (w : ℂ)
    (hclosed : IsClosed (Set.range (kerProjAdjointEigenspace T w))) :
    Function.Surjective (kerProjAdjointEigenspace T w) := by
  let K0 : Submodule ℂ H := LinearMap.ker T.adjoint.toLinearMap
  let Kw : Submodule ℂ H :=
    LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap
  let R : Submodule ℂ H := (LinearMap.range (kerProjAdjointEigenspace T w).toLinearMap).map
    Kw.subtypeL.toLinearMap
  have hKw_closed : IsClosed (Kw : Set H) :=
    (T.adjoint - star w • ContinuousLinearMap.id ℂ H).isClosed_ker
  have hR_closed : IsClosed (R : Set H) := by
    have hmap : (R : Set H) = Subtype.val '' Set.range (kerProjAdjointEigenspace T w) := by
      ext z; simp only [SetLike.mem_coe, R, Submodule.mem_map, LinearMap.mem_range, coe_coe,
        Submodule.coe_subtypeL, Submodule.coe_subtype, Set.mem_image, Set.mem_range,
        exists_exists_eq_and]
    rw [hmap]; exact hKw_closed.isClosedMap_subtype_val _ hclosed
  have hle : (⨆ n : ℕ, K0.map (((T - w • ContinuousLinearMap.id ℂ H) ^ n).toLinearMap)) ≤
      R.comap Kw.starProjection.toLinearMap := by
    refine iSup_le fun n ↦ ?_; rintro _ ⟨u, hu, rfl⟩; rw [Submodule.mem_comap, coe_coe]
    by_cases hn : n = 0
    · subst hn; simp only [pow_zero]
      exact ⟨kerProjAdjointEigenspace T w ⟨u, hu⟩, ⟨⟨u, hu⟩, rfl⟩, rfl⟩
    · simp only [coe_coe]
      rw [starProjection_ker_adjoint_sub_pow_eq_zero T w hn u]; exact R.zero_mem
  have htop : (⊤ : Submodule ℂ H) ≤ R.comap Kw.starProjection.toLinearMap := by
    have hcyc : cyclicSpan (T - w • ContinuousLinearMap.id ℂ H) K0 = ⊤ := by
      rw [cyclicSpan_sub_smul_eq, ← hasWanderingSubspaceProperty_iff]; exact hT
    rw [← hcyc, cyclicSpan_def]; refine Submodule.topologicalClosure_minimal _ hle ?_
    change IsClosed (Kw.starProjection ⁻¹' (R : Set H))
    exact hR_closed.preimage Kw.starProjection.continuous
  intro y; have hy_mem : (y : H) ∈ R.comap Kw.starProjection.toLinearMap := htop Submodule.mem_top
  rw [Submodule.mem_comap, coe_coe, Kw.starProjection_eq_self_iff.mpr y.2] at hy_mem
  rcases hy_mem with ⟨_, ⟨x, rfl⟩, hxy⟩; exact ⟨x, Subtype.ext hxy⟩

private lemma mem_bpe_of_bijective_kerProjAdjointEigenspace (T : H →L[ℂ] H) (w : ℂ)
    (hbij : Function.Bijective (kerProjAdjointEigenspace T w)) : w ∈ bpe T := by
  rw [mem_bpe_iff, isBoundedPointEvaluation_def]
  let K0 : Submodule ℂ H := LinearMap.ker T.adjoint.toLinearMap
  let Kw : Submodule ℂ H :=
    LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap
  let e : ↥K0 ≃L[ℂ] ↥Kw := ContinuousLinearEquiv.ofBijective (kerProjAdjointEigenspace T w)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  let C : ℝ := ‖(e.symm : ↥Kw →L[ℂ] ↥K0)‖ + 1; refine ⟨C, by positivity, fun p ↦ ?_⟩
  let y : ↥Kw := e (evalKerPoly T w p)
  have horth : ⟪(evalKerPoly T w p : H) - (y : H), (y : H)⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal' Kw _).mp
      (Kw.sub_starProjection_mem_orthogonal (evalKerPoly T w p : H)) (y : H) y.2
  have hinner_yy : ⟪(y : H), (y : H)⟫_ℂ = ⟪evalOpKerPoly T p, (y : H)⟫_ℂ := by
    rw [inner_left_evalOpKerPoly y.2 p, inner_sub_left] at *; exact (sub_eq_zero.mp horth).symm
  have hnorm_y_sq : ‖y‖ ^ 2 ≤ ‖evalOpKerPoly T p‖ * ‖y‖ := by
    have hsq : ‖⟪(y : H), (y : H)⟫_ℂ‖ = ‖y‖ ^ 2 := by simp [inner_self_eq_norm_sq_to_K]
    rw [← hsq, hinner_yy, ← Submodule.norm_coe y]
    exact norm_inner_le_norm (𝕜 := ℂ) (evalOpKerPoly T p) (y : H)
  have hnorm_y : ‖y‖ ≤ ‖evalOpKerPoly T p‖ := by
    nlinarith [norm_nonneg y, norm_nonneg (evalOpKerPoly T p)]
  have hp_eq : evalKerPoly T w p = e.symm y := (e.symm_apply_apply _).symm
  calc ‖evalKerPoly T w p‖ = ‖(e.symm : ↥Kw →L[ℂ] ↥K0) y‖ := by rw [hp_eq]; rfl
    _ ≤ ‖(e.symm : ↥Kw →L[ℂ] ↥K0)‖ * ‖y‖ := (e.symm : ↥Kw →L[ℂ] ↥K0).le_opNorm y
    _ ≤ C * ‖evalOpKerPoly T p‖ := by
      have hC : ‖(e.symm : ↥Kw →L[ℂ] ↥K0)‖ ≤ C := by simp [C]
      nlinarith [norm_nonneg (e.symm : ↥Kw →L[ℂ] ↥K0), norm_nonneg y,
        norm_nonneg (evalOpKerPoly T p)]

/-- **Theorem 2.4 (i) $\iff$ (ii)**: for an operator $T$ with the wandering subspace property,
$w \in \mathrm{bpe}(T)$ if and only if $P_w|_{\ker T^*} : \ker T^* \to \ker(T^* - \overline{w} I)$
is bijective. -/
theorem HasWanderingSubspaceProperty.mem_bpe_iff_bijective_kerProjAdjointEigenspace
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (w : ℂ) :
    w ∈ bpe T ↔ Function.Bijective (kerProjAdjointEigenspace T w) := by
  refine ⟨fun hw ↦ ?_, mem_bpe_of_bijective_kerProjAdjointEigenspace T w⟩
  let K0 : Submodule ℂ H := LinearMap.ker T.adjoint.toLinearMap
  let Kw : Submodule ℂ H :=
    LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap
  let L : ↥Kw →L[ℂ] ↥K0 := (bpeEval T w).comp Kw.subtypeL
  have hleft : ∀ x : ↥K0, L (kerProjAdjointEigenspace T w x) = x := fun x ↦
    hT.bpeEval_starProjection_ker_adjoint_sub hw x
  have hinj : Function.Injective (kerProjAdjointEigenspace T w) := fun x y hxy ↦ by
    rw [← hleft x, ← hleft y, hxy]
  have hanti : AntilipschitzWith ‖L‖₊ (kerProjAdjointEigenspace T w) := by
    refine AddMonoidHomClass.antilipschitz_of_bound (kerProjAdjointEigenspace T w) fun x ↦ ?_
    calc ‖x‖ = ‖L (kerProjAdjointEigenspace T w x)‖ := by rw [hleft]
      _ ≤ ‖L‖ * ‖kerProjAdjointEigenspace T w x‖ := L.le_opNorm _
  have hclosed : IsClosed (Set.range (kerProjAdjointEigenspace T w)) :=
    (hanti.isClosedEmbedding (kerProjAdjointEigenspace T w).uniformContinuous).isClosed_range
  exact ⟨hinj, surjective_kerProjAdjointEigenspace_of_isClosed_range hT w hclosed⟩

/-- Equivalently, $w \in \mathrm{bpe}(T)$ if and only if `kerProjAdjointEigenspace T w` is the
underlying continuous linear map of a continuous linear equivalence between $\ker T^*$ and
$\ker(T^* - \overline{w} I)$. -/
theorem HasWanderingSubspaceProperty.mem_bpe_iff_nonempty_equiv_kerProjAdjointEigenspace
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (w : ℂ) :
    w ∈ bpe T ↔
      Nonempty {e : ↥(LinearMap.ker T.adjoint.toLinearMap) ≃L[ℂ]
        ↥(LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap) //
        e.toContinuousLinearMap = kerProjAdjointEigenspace T w} := by
  rw [hT.mem_bpe_iff_bijective_kerProjAdjointEigenspace w]
  refine ⟨fun hbij ↦ ⟨⟨ContinuousLinearEquiv.ofBijective _
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2), rfl⟩⟩,
    fun ⟨⟨e, he⟩⟩ ↦ by rw [← he]; exact e.bijective⟩

private lemma inner_kerProjAdjointEigenspace_eq {T : H →L[ℂ] H} {w : ℂ}
    (x : ↥(LinearMap.ker T.adjoint.toLinearMap))
    (z : ↥(LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap)) :
    ⟪kerProjAdjointEigenspace T w x, z⟫_ℂ = ⟪(x : H), (z : H)⟫_ℂ := by
  let Kw : Submodule ℂ H :=
    LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap
  have horth : ⟪(x : H) - Kw.starProjection (x : H), (z : H)⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal' Kw _).mp (Kw.sub_starProjection_mem_orthogonal (x : H)) (z : H) z.2
  rw [inner_sub_left, sub_eq_zero] at horth; exact horth.symm

private lemma inner_hilbertBasis_eq_of_biorthogonal {T : H →L[ℂ] H} {w : ℂ} {ι : Type*}
    (b : HilbertBasis ι ℂ ↥(LinearMap.ker T.adjoint.toLinearMap))
    (y : ι → ↥(LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap))
    (hbiorth : ∀ i j, ⟪(b i : H), (y j : H)⟫_ℂ = by classical exact if i = j then 1 else 0)
    (j : ι) (x : ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    ⟪b j, x⟫_ℂ = ⟪(y j : H), (x : H)⟫_ℂ := by
  classical
  let K0 : Submodule ℂ H := LinearMap.ker T.adjoint.toLinearMap
  let φ₁ : ↥K0 →L[ℂ] ℂ := innerSL ℂ (b j)
  let φ₂ : ↥K0 →L[ℂ] ℂ := (innerSL ℂ (y j : H)).comp K0.subtypeL
  have hagree : ∀ i : ι, φ₁ (b i) = φ₂ (b i) := fun i ↦ by
    simp only [φ₁, φ₂, comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      innerSL_apply_apply]; rw [← inner_conj_symm (y j : H), hbiorth i j]
    by_cases h : j = i; · subst h; simp [b.orthonormal.1 j]
    · simp [Ne.symm h, b.orthonormal.2 h]
  have heq : ⇑φ₁ = ⇑φ₂ := by
    let S : Submodule ℂ ↥K0 := Submodule.span ℂ (Set.range ⇑b)
    have hd : DenseRange (Subtype.val : ↥S → ↥K0) := by
      rw [DenseRange, Subtype.range_val]
      exact Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
    refine DenseRange.equalizer hd φ₁.continuous φ₂.continuous (funext fun ⟨u, hu⟩ ↦ ?_)
    induction hu using Submodule.span_induction with
    | mem v hv => rcases hv with ⟨i, rfl⟩; exact hagree i
    | zero => simp
    | add u v _ _ ihu ihv => simp only [Function.comp_apply, map_add] at ihu ihv ⊢; rw [ihu, ihv]
    | smul c u _ ihu => simp only [Function.comp_apply, map_smul] at ihu ⊢; rw [ihu]
  exact congr_fun heq x

/-- **Theorem 2.4 (full equivalence with Bessel-bounded biorthogonal family)**: for any operator $T$
with the wandering subspace property and any Hilbert basis $\{b_i\}_{i \in \iota}$ of $\ker T^*$,
the following are equivalent:
1. $w \in \mathrm{bpe}(T)$;
2. $P_w|_{\ker T^*} : \ker T^* \to \ker(T^* - \overline{w} I)$ is bijective;
3. there exist $\{y_j\}_{j \in \iota} \subseteq \ker(T^* - \overline{w} I)$ and $C > 0$ such that
   $\langle b_i, y_j \rangle = \delta_{ij}$ and $\sum_j |\langle h, y_j \rangle|^2 \le C \|h\|^2$
   for all $h \in H$. -/
theorem HasWanderingSubspaceProperty.mem_bpe_tfae {T : H →L[ℂ] H}
    (hT : HasWanderingSubspaceProperty T) (w : ℂ) {ι : Type*}
    (b : HilbertBasis ι ℂ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    [ w ∈ bpe T,
      Function.Bijective (kerProjAdjointEigenspace T w),
      ∃ (y : ι → ↥(LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap))
        (C : ℝ), 0 < C ∧ (∀ i j, ⟪(b i : H), (y j : H)⟫_ℂ =
          by classical exact if i = j then 1 else 0) ∧
        ∀ h : H, Summable (fun j ↦ ‖⟪h, (y j : H)⟫_ℂ‖ ^ 2) ∧
          (∑' j, ‖⟪h, (y j : H)⟫_ℂ‖ ^ 2) ≤ C * ‖h‖ ^ 2 ].TFAE := by
  classical
  let K0 : Submodule ℂ H := LinearMap.ker T.adjoint.toLinearMap
  let Kw : Submodule ℂ H :=
    LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap
  tfae_have 1 ↔ 2 := hT.mem_bpe_iff_bijective_kerProjAdjointEigenspace w
  tfae_have 2 → 3 := by
    intro hbij
    let e : ↥K0 ≃L[ℂ] ↥Kw := ContinuousLinearEquiv.ofBijective (kerProjAdjointEigenspace T w)
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
    let adjInv : ↥K0 →L[ℂ] ↥Kw := (e.symm : ↥Kw →L[ℂ] ↥K0).adjoint
    let y : ι → ↥Kw := fun j ↦ adjInv (b j); let C : ℝ := ‖(e.symm : ↥Kw →L[ℂ] ↥K0)‖ ^ 2 + 1
    refine ⟨y, C, by positivity, fun i j ↦ ?_, fun h ↦ ?_⟩
    · rw [← inner_kerProjAdjointEigenspace_eq (b i) (y j)]
      change ⟪e (b i), adjInv (b j)⟫_ℂ = if i = j then 1 else 0
      rw [adjoint_inner_right, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]
      by_cases hij : i = j; · subst hij; simp [b.orthonormal.1 i]
      · simp [hij, b.orthonormal.2 hij]
    · let u : ↥Kw := Kw.orthogonalProjectionOnto h
      have hinner : ∀ j : ι, ⟪h, (y j : H)⟫_ℂ = ⟪e.symm u, b j⟫_ℂ := fun j ↦ by
        have horth : ⟪h - Kw.starProjection h, (y j : H)⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal' Kw _).mp
            (Kw.sub_starProjection_mem_orthogonal h) (y j : H) (y j).2
        rw [inner_sub_left, sub_eq_zero] at horth
        have horth' : ⟪u, adjInv (b j)⟫_ℂ = ⟪h, (y j : H)⟫_ℂ := horth.symm
        rw [← horth', adjoint_inner_right]; rfl
      have hm : Memℓp (⇑(b.repr (e.symm u))) 2 := (b.repr (e.symm u)).2
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hm
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply] at hm
      refine ⟨hm.congr fun j ↦ by rw [hinner j, norm_inner_symm], ?_⟩
      have hparseval : (∑' j : ι, ‖⟪h, (y j : H)⟫_ℂ‖ ^ 2) = ‖e.symm u‖ ^ 2 := by
        have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
          (b.repr (e.symm u))
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
          b.repr_apply_apply] at hlp
        rw [hlp]; exact tsum_congr fun j ↦ by rw [hinner j, norm_inner_symm]
      have hu_le : ‖u‖ ≤ ‖h‖ := Kw.norm_starProjection_apply_le h
      have heu_le : ‖e.symm u‖ ≤ ‖(e.symm : ↥Kw →L[ℂ] ↥K0)‖ * ‖h‖ :=
        le_trans ((e.symm : ↥Kw →L[ℂ] ↥K0).le_opNorm u) (by gcongr)
      rw [hparseval]
      nlinarith [norm_nonneg (e.symm u), norm_nonneg (e.symm : ↥Kw →L[ℂ] ↥K0), norm_nonneg h]
  tfae_have 3 → 2 := by
    rintro ⟨y, C, hC0, hbiorth, hbessel⟩
    have hinj : Function.Injective (kerProjAdjointEigenspace T w) := by
      rw [injective_iff_map_eq_zero]; intro x hx
      have hx_orth : (x : H) ∈ Kwᗮ :=
        Kw.starProjection_apply_eq_zero_iff.mp (congrArg Subtype.val hx)
      apply b.repr.injective; ext j; rw [map_zero, lp.coeFn_zero, Pi.zero_apply,
        b.repr_apply_apply, inner_hilbertBasis_eq_of_biorthogonal b y hbiorth j x]
      exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' Kw _).mp hx_orth (y j : H) (y j).2)
    have hbound : ∀ x : ↥K0, ‖x‖ ≤ Real.sqrt C * ‖kerProjAdjointEigenspace T w x‖ := fun x ↦ by
      let u : ↥Kw := kerProjAdjointEigenspace T w x
      have horth : ∀ j : ι, ⟪(x : H) - (u : H), (y j : H)⟫_ℂ = 0 := fun j ↦
        (Submodule.mem_orthogonal' Kw _).mp
          (Kw.sub_starProjection_mem_orthogonal (x : H)) (y j : H) (y j).2
      have hinner_eq : ∀ j : ι, ‖⟪b j, x⟫_ℂ‖ ^ 2 = ‖⟪(u : H), (y j : H)⟫_ℂ‖ ^ 2 := fun j ↦ by
        have h1 : ⟪(x : H), (y j : H)⟫_ℂ = ⟪(u : H), (y j : H)⟫_ℂ := by
          have hd := horth j; rw [inner_sub_left, sub_eq_zero] at hd; exact hd
        rw [inner_hilbertBasis_eq_of_biorthogonal b y hbiorth j x, ← inner_conj_symm,
          RCLike.norm_conj, h1]
      have hparseval : ‖x‖ ^ 2 = ∑' j : ι, ‖⟪(u : H), (y j : H)⟫_ℂ‖ ^ 2 := by
        have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (b.repr x)
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
          b.repr_apply_apply] at hlp; rw [hlp]; exact tsum_congr hinner_eq
      have hsq_le : ‖x‖ ^ 2 ≤ (Real.sqrt C * ‖u‖) ^ 2 := by
        rw [mul_pow, hparseval, Real.sq_sqrt hC0.le]; exact (hbessel (u : H)).2
      change ‖x‖ ≤ Real.sqrt C * ‖u‖; nlinarith [norm_nonneg x, norm_nonneg u, Real.sqrt_nonneg C,
        mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg u)]
    have hanti : AntilipschitzWith ⟨Real.sqrt C, Real.sqrt_nonneg C⟩
        (kerProjAdjointEigenspace T w) :=
      AddMonoidHomClass.antilipschitz_of_bound (kerProjAdjointEigenspace T w) hbound
    have hclosed : IsClosed (Set.range (kerProjAdjointEigenspace T w)) :=
      (hanti.isClosedEmbedding (kerProjAdjointEigenspace T w).uniformContinuous).isClosed_range
    exact ⟨hinj, surjective_kerProjAdjointEigenspace_of_isClosed_range hT w hclosed⟩
  tfae_finish

/-- When $\ker T^*$ is finite-dimensional, the Bessel bound in Theorem 2.4(iii) holds
automatically, so $w \in \mathrm{bpe}(T)$ if and only if there exists a family
$\{y_j\}_{j \in \iota} \subseteq \ker(T^* - \overline{w} I)$ biorthogonal to a Hilbert basis
$\{b_i\}_{i \in \iota}$ of $\ker T^*$. -/
theorem HasWanderingSubspaceProperty.mem_bpe_iff_exists_biorthogonal_of_fintype
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (w : ℂ) {ι : Type*} [Finite ι]
    (b : HilbertBasis ι ℂ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    w ∈ bpe T ↔
      ∃ y : ι → ↥(LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap),
        ∀ i j, ⟪(b i : H), (y j : H)⟫_ℂ = by classical exact if i = j then 1 else 0 := by
  classical
  let _ := Fintype.ofFinite ι
  have htfae : w ∈ bpe T ↔
      ∃ (y : ι → ↥(LinearMap.ker (T.adjoint - star w • ContinuousLinearMap.id ℂ H).toLinearMap))
        (C : ℝ), 0 < C ∧ (∀ i j, ⟪(b i : H), (y j : H)⟫_ℂ = if i = j then 1 else 0) ∧
        ∀ h : H, Summable (fun j ↦ ‖⟪h, (y j : H)⟫_ℂ‖ ^ 2) ∧
          (∑' j, ‖⟪h, (y j : H)⟫_ℂ‖ ^ 2) ≤ C * ‖h‖ ^ 2 :=
    (hT.mem_bpe_tfae w b).out 1 3
  rw [htfae]; refine ⟨fun ⟨y, _, _, hbiorth, _⟩ ↦ ⟨y, hbiorth⟩, fun ⟨y, hbiorth⟩ ↦ ?_⟩
  refine ⟨y, ∑ j : ι, ‖(y j : H)‖ ^ 2 + 1, by positivity, hbiorth, fun h ↦ ?_⟩
  refine ⟨(hasSum_fintype _).summable, ?_⟩; rw [tsum_fintype]
  have hterm : ∀ j : ι, ‖⟪h, (y j : H)⟫_ℂ‖ ^ 2 ≤ ‖(y j : H)‖ ^ 2 * ‖h‖ ^ 2 := fun j ↦ by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) h (y j : H)
    nlinarith [norm_nonneg ⟪h, (y j : H)⟫_ℂ, norm_nonneg h, norm_nonneg (y j : H)]
  calc ∑ j : ι, ‖⟪h, (y j : H)⟫_ℂ‖ ^ 2 ≤ ∑ j : ι, ‖(y j : H)‖ ^ 2 * ‖h‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (∑ j : ι, ‖(y j : H)‖ ^ 2) * ‖h‖ ^ 2 := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ j : ι, ‖(y j : H)‖ ^ 2 + 1) * ‖h‖ ^ 2 := by nlinarith [sq_nonneg ‖h‖]

end ProjectionCharacterization

/-! ### 3. Infinite-multiplicity counterexample on $\ell^2(\mathbb{N} \times \mathbb{N})$ -/

section InfiniteMultiplicityCounterexample

private noncomputable def shiftGridWeight : ℕ × ℕ → ℂ
  | (k, 0) => (1 : ℂ) / ((k : ℂ) + 1)
  | (_, _ + 1) => 2

private lemma shiftGridWeight_ne_zero (p : ℕ × ℕ) : shiftGridWeight p ≠ 0 := by
  rcases p with ⟨k, _ | m⟩
  · simp only [shiftGridWeight, ne_eq, one_div, inv_eq_zero]; exact Nat.cast_add_one_ne_zero k
  · simp [shiftGridWeight]

private lemma norm_shiftGridWeight_le_two (p : ℕ × ℕ) : ‖shiftGridWeight p‖ ≤ 2 := by
  rcases p with ⟨k, _ | m⟩
  · simp only [shiftGridWeight, one_div, norm_inv]; rw [← Nat.cast_add_one, Complex.norm_natCast]
    have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
    have hinv : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk; linarith
  · simp [shiftGridWeight]

private noncomputable def shiftGridFun (f : ℕ × ℕ → ℂ) : ℕ × ℕ → ℂ
  | (_, 0) => 0
  | (k, m + 1) => shiftGridWeight (k, m) * f (k, m)

private def shiftGridShift : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1, p.2 + 1)

private lemma injective_shiftGridShift : Function.Injective shiftGridShift := fun p q h ↦ by
  cases p; cases q; simp only [shiftGridShift, Prod.mk.injEq, Nat.add_right_cancel_iff] at h
  exact Prod.ext h.1 h.2

private lemma memℓp_shiftGridFun {f : ℕ × ℕ → ℂ} (hf : Memℓp f 2) : Memℓp (shiftGridFun f) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hf ⊢
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hf ⊢
  refine (injective_shiftGridShift.summable_iff fun q hq ↦ ?_).mp ?_
  · rcases q with ⟨k, _ | m⟩; · simp [shiftGridFun]
    · exact absurd ⟨(k, m), rfl⟩ hq
  · refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun p ↦ ?_) (hf.mul_left 4)
    change ‖shiftGridWeight p * f p‖ ^ 2 ≤ 4 * ‖f p‖ ^ 2; rw [norm_mul, mul_pow]
    have hw := norm_shiftGridWeight_le_two p
    have hsq : ‖shiftGridWeight p‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (shiftGridWeight p)]
    nlinarith [sq_nonneg ‖f p‖]

private noncomputable def shiftGridOp (x : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) :
    lp (fun _ : ℕ × ℕ ↦ ℂ) 2 := ⟨shiftGridFun x, memℓp_shiftGridFun x.2⟩

private lemma shiftGridOp_apply (x : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) (p : ℕ × ℕ) :
    shiftGridOp x p = shiftGridFun x p := rfl

/-- The bounded weighted unilateral shift $T$ on $\ell^2(\mathbb{N} \times \mathbb{N})$ defined by
$T e_{k,0} = \frac{1}{k+1} e_{k,1}$ and $T e_{k,m} = 2 e_{k,m+1}$ ($m \ge 1$). -/
noncomputable def infMultCounterexampleOp :
    lp (fun _ : ℕ × ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ × ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := shiftGridOp
      map_add' := fun x y ↦ lp.ext (funext fun ⟨k, n⟩ ↦ by
        rw [lp.coeFn_add, Pi.add_apply, shiftGridOp_apply, shiftGridOp_apply, shiftGridOp_apply]
        cases n with | zero => simp [shiftGridFun] | succ m => simp [shiftGridFun, mul_add])
      map_smul' := fun c x ↦ lp.ext (funext fun ⟨k, n⟩ ↦ by
        rw [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, shiftGridOp_apply, shiftGridOp_apply]
        cases n with
        | zero => simp [shiftGridFun]
        | succ m => simp only [shiftGridFun, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring) }
    2 (fun x ↦ by
      change ‖shiftGridOp x‖ ≤ 2 * ‖x‖
      have hsq : ‖shiftGridOp x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
        have hlp1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
          (shiftGridOp x)
        have hlp2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) x
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp1 hlp2
        rw [hlp1, mul_pow, hlp2, show (2 : ℝ) ^ 2 = 4 by norm_num]
        have htsum : (∑' q : ℕ × ℕ, ‖shiftGridOp x q‖ ^ 2) =
            ∑' p : ℕ × ℕ, ‖shiftGridWeight p * x p‖ ^ 2 := by
          rw [← injective_shiftGridShift.tsum_eq]; · rfl
          · intro q hq; rcases q with ⟨k, _ | m⟩
            · simp [Function.mem_support, shiftGridOp_apply, shiftGridFun] at hq
            · exact ⟨(k, m), rfl⟩
        rw [htsum, ← tsum_mul_left]
        have hx_sum := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp x.2
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hx_sum
        have hterm : ∀ p : ℕ × ℕ, ‖shiftGridWeight p * x p‖ ^ 2 ≤ 4 * ‖x p‖ ^ 2 := fun p ↦ by
          rw [norm_mul, mul_pow]; have hw := norm_shiftGridWeight_le_two p
          have h4 : ‖shiftGridWeight p‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (shiftGridWeight p)]
          nlinarith [sq_nonneg ‖x p‖]
        exact Summable.tsum_le_tsum hterm
          (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm (hx_sum.mul_left 4))
          (hx_sum.mul_left 4)
      nlinarith [norm_nonneg (shiftGridOp x), norm_nonneg x])

private lemma infMultCounterexampleOp_single (k m : ℕ) :
    infMultCounterexampleOp (lp.single 2 (k, m) (1 : ℂ) : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) =
      shiftGridWeight (k, m) • (lp.single 2 (k, m + 1) (1 : ℂ) : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) := by
  apply lp.ext; ext ⟨k', n'⟩; change shiftGridOp (lp.single 2 (k, m) (1 : ℂ)) (k', n') =
    (shiftGridWeight (k, m) • (lp.single 2 (k, m + 1) (1 : ℂ) : lp (fun _ : ℕ × ℕ ↦ ℂ) 2))
      (k', n')
  rw [shiftGridOp_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single, lp.coeFn_single]
  cases n' with
  | zero => simp [shiftGridFun]
  | succ m' =>
    simp only [shiftGridFun, Pi.single_apply, Prod.mk.injEq, Nat.add_right_cancel_iff, smul_eq_mul]
    by_cases h : k' = k ∧ m' = m <;> simp [h]

private lemma infMultCounterexampleOp_adjoint_apply (y : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) (k m : ℕ) :
    (infMultCounterexampleOp.adjoint y) (k, m) = star (shiftGridWeight (k, m)) * y (k, m + 1) := by
  have h1 : ⟪(lp.single 2 (k, m) (1 : ℂ) : lp (fun _ : ℕ × ℕ ↦ ℂ) 2),
        infMultCounterexampleOp.adjoint y⟫_ℂ =
      ⟪infMultCounterexampleOp (lp.single 2 (k, m) (1 : ℂ) : lp (fun _ : ℕ × ℕ ↦ ℂ) 2), y⟫_ℂ :=
    adjoint_inner_right _ _ _
  rw [lp.inner_single_left, infMultCounterexampleOp_single, inner_smul_left,
    lp.inner_single_left] at h1; simpa using h1

/-- Membership in $\ker(\mathrm{infMultCounterexampleOp}^*)$ is equivalent to vanishing at all
positive column indices. -/
theorem mem_ker_infMultCounterexampleOp_adjoint_iff (y : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) :
    y ∈ LinearMap.ker infMultCounterexampleOp.adjoint.toLinearMap ↔
      ∀ k m : ℕ, y (k, m + 1) = 0 := by
  simp only [LinearMap.mem_ker, coe_coe]
  refine ⟨fun hy k m ↦ ?_, fun hy ↦ lp.ext (funext fun ⟨k, m⟩ ↦ ?_)⟩
  · have h0 : (infMultCounterexampleOp.adjoint y) (k, m) = 0 := by rw [hy]; rfl
    rw [infMultCounterexampleOp_adjoint_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_left (star_ne_zero.mpr (shiftGridWeight_ne_zero (k, m)))
  · rw [lp.coeFn_zero, Pi.zero_apply, infMultCounterexampleOp_adjoint_apply, hy k m, mul_zero]

private lemma single_zero_mem_ker_infMultCounterexampleOp_adjoint (k : ℕ) :
    (lp.single 2 (k, 0) (1 : ℂ) : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) ∈
      LinearMap.ker infMultCounterexampleOp.adjoint.toLinearMap := by
  rw [mem_ker_infMultCounterexampleOp_adjoint_iff]; intro k' m'
  rw [lp.coeFn_single, Pi.single_apply]; simp

private lemma coe_lp_sum {ι : Type*} (s : Finset ι)
    (f : ι → lp (fun _ : ℕ × ℕ ↦ ℂ) 2) (p : ℕ × ℕ) : (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

/-- The operator `infMultCounterexampleOp` has the wandering subspace property on
$\ell^2(\mathbb{N} \times \mathbb{N})$. -/
theorem hasWanderingSubspaceProperty_infMultCounterexampleOp :
    HasWanderingSubspaceProperty infMultCounterexampleOp := by
  rw [hasWanderingSubspaceProperty_iff, cyclicSpan_def, eq_top_iff]
  let W₀ : Submodule ℂ (lp (fun _ : ℕ × ℕ ↦ ℂ) 2) :=
    ⨆ n : ℕ, (LinearMap.ker infMultCounterexampleOp.adjoint.toLinearMap).map
      (infMultCounterexampleOp ^ n).toLinearMap
  let W : Submodule ℂ (lp (fun _ : ℕ × ℕ ↦ ℂ) 2) := W₀.topologicalClosure
  have hW₀_inv : ∀ z ∈ W₀, infMultCounterexampleOp z ∈ W₀ := by
    have hmap : W₀.map infMultCounterexampleOp.toLinearMap ≤ W₀ := by
      rw [Submodule.map_iSup]; refine iSup_le fun n ↦ ?_; rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine Submodule.mem_iSup_of_mem (n + 1) ⟨u, hu, ?_⟩
      simp only [coe_coe, pow_succ', mul_apply_eq_comp]
    exact fun z hz ↦ hmap ⟨z, hz, rfl⟩
  have hW_inv : ∀ z ∈ W, infMultCounterexampleOp z ∈ W := by
    have hle : W ≤ W.comap infMultCounterexampleOp.toLinearMap := by
      refine W₀.topologicalClosure_minimal
        (fun z hz ↦ Submodule.le_topologicalClosure W₀ (hW₀_inv z hz)) ?_
      change IsClosed (infMultCounterexampleOp ⁻¹' (W : Set _))
      exact W₀.isClosed_topologicalClosure.preimage infMultCounterexampleOp.continuous
    exact fun z hz ↦ hle hz
  have hsingle : ∀ (k m : ℕ),
      (lp.single 2 (k, m) (1 : ℂ) : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) ∈ W := fun k m ↦ by
    induction m with
    | zero => refine Submodule.le_topologicalClosure W₀ (Submodule.mem_iSup_of_mem 0 ?_)
              exact ⟨lp.single 2 (k, 0) (1 : ℂ),
                single_zero_mem_ker_infMultCounterexampleOp_adjoint k, by simp⟩
    | succ m ih =>
      have hmap := hW_inv _ ih; rw [infMultCounterexampleOp_single] at hmap
      have hsmul := W.smul_mem (shiftGridWeight (k, m))⁻¹ hmap
      rwa [smul_smul, inv_mul_cancel₀ (shiftGridWeight_ne_zero (k, m)), one_smul] at hsmul
  intro x _
  have hhasSum : HasSum (fun p : ℕ × ℕ ↦
      x p • (lp.single 2 p (1 : ℂ) : lp (fun _ : ℕ × ℕ ↦ ℂ) 2)) x := by
    refine (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x).congr_fun fun (p : ℕ × ℕ) ↦ ?_
    apply lp.ext; ext q; rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single, lp.coeFn_single,
      Pi.single_apply, Pi.single_apply]; by_cases hq : q = p <;> simp [hq]
  exact W₀.isClosed_topologicalClosure.mem_of_tendsto hhasSum
    (Eventually.of_forall fun s ↦ sum_mem fun p _ ↦ W.smul_mem (x p) (hsingle p.1 p.2))

/-- The canonical orthonormal basis $\{e_{k,0}\}_{k \in \mathbb{N}}$ of
$\ker(\mathrm{infMultCounterexampleOp}^*)$. -/
noncomputable def infMultCounterexampleKerBasis :
    HilbertBasis ℕ ℂ ↥(LinearMap.ker infMultCounterexampleOp.adjoint.toLinearMap) :=
  HilbertBasis.mk
    (v := fun k : ℕ ↦ ⟨(lp.single 2 (k, 0) (1 : ℂ) : lp (fun _ : ℕ × ℕ ↦ ℂ) 2),
      single_zero_mem_ker_infMultCounterexampleOp_adjoint k⟩)
    (by
      rw [orthonormal_iff_ite]; intro i j
      change ⟪(lp.single 2 (i, 0) (1 : ℂ) : lp (fun _ : ℕ × ℕ ↦ ℂ) 2),
        (lp.single 2 (j, 0) (1 : ℂ) : lp (fun _ : ℕ × ℕ ↦ ℂ) 2)⟫_ℂ = if i = j then 1 else 0
      rw [lp.inner_single_left, lp.coeFn_single, Pi.single_apply]
      by_cases hij : i = j <;> simp [hij])
    (by
      rw [top_le_iff, Submodule.eq_top_iff']; intro y
      let K0 := LinearMap.ker infMultCounterexampleOp.adjoint.toLinearMap
      let v : ℕ → ↥K0 := fun k ↦ ⟨(lp.single 2 (k, 0) (1 : ℂ) : lp (fun _ : ℕ × ℕ ↦ ℂ) 2),
        single_zero_mem_ker_infMultCounterexampleOp_adjoint k⟩
      let S : Submodule ℂ ↥K0 := (Submodule.span ℂ (Set.range v)).topologicalClosure
      have hy_ker := (mem_ker_infMultCounterexampleOp_adjoint_iff
        (y : lp (fun _ : ℕ × ℕ ↦ ℂ) 2)).mp y.2
      let s : ℕ → ↥K0 := fun N ↦ ∑ k ∈ Finset.range N, (y : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) (k, 0) • v k
      have hs_mem : ∀ N : ℕ, s N ∈ S := fun N ↦ Submodule.sum_mem S fun k _ ↦ S.smul_mem _
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩))
      have hs_coord : ∀ (N k m : ℕ), ((s N : ↥K0) : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) (k, m) =
          if m = 0 ∧ k < N then (y : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) (k, 0) else 0 := by
        intro N k m; simp only [s, Submodule.coe_sum, coe_lp_sum, Submodule.coe_smul_of_tower,
          lp.coeFn_smul, Pi.smul_apply, v, lp.coeFn_single, Pi.single_apply, smul_eq_mul]
        cases m with
        | succ m => simp
        | zero =>
          simp only [true_and, Prod.mk.injEq, and_true]; by_cases hk : k < N
          · rw [Finset.sum_eq_single k]; · simp [hk]
            · exact fun i _ hik ↦ by simp [Ne.symm hik]
            · exact fun hnot ↦ absurd (Finset.mem_range.mpr hk) hnot
          · rw [Finset.sum_eq_zero]; · simp [hk]
            · exact fun i hi ↦ by
                have hik : k ≠ i := fun h ↦ hk (h ▸ Finset.mem_range.mp hi); simp [hik]
      have hsum_row : Summable (fun k : ℕ ↦ ‖(y : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) (k, 0)‖ ^ 2) := by
        have hy_sum := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp
          (y : lp (fun _ : ℕ × ℕ ↦ ℂ) 2).2
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hy_sum
        exact hy_sum.comp_injective fun a b h ↦ (Prod.mk.inj h).1
      have hnorm_sq : ∀ N : ℕ, ‖y - s N‖ ^ 2 =
          ∑' j : ℕ, ‖(y : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) (j + N, 0)‖ ^ 2 := fun N ↦ by
        have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
          ((y - s N : ↥K0) : lp (fun _ : ℕ × ℕ ↦ ℂ) 2)
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, Submodule.norm_coe] at hlp; rw [hlp]
        have hinj : Function.Injective (fun j : ℕ ↦ (j + N, 0)) :=
          fun a b h ↦ Nat.add_right_cancel (Prod.mk.inj h).1
        rw [← hinj.tsum_eq]
        · exact tsum_congr fun j ↦ by
            rw [Submodule.coe_sub, lp.coeFn_sub, Pi.sub_apply, hs_coord]; simp
        · intro ⟨k, m⟩ hq; rw [Function.mem_support, ne_eq, sq_eq_zero_iff, norm_eq_zero,
            Submodule.coe_sub, lp.coeFn_sub, Pi.sub_apply, hs_coord] at hq
          cases m with
          | succ m => simp [hy_ker k m] at hq
          | zero =>
            by_cases hk : k < N
            · simp [hk] at hq
            · exact ⟨k - N, by simp [Nat.sub_add_cancel (Nat.le_of_not_lt hk)]⟩
      have ht_tail : Tendsto (fun N : ℕ ↦ ‖y - s N‖ ^ 2) atTop (𝓝 0) := by
        have h1 := (tendsto_const_nhds
          (x := ∑' k : ℕ, ‖(y : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) (k, 0)‖ ^ 2)).sub
          hsum_row.hasSum.tendsto_sum_nat
        rw [sub_self] at h1; refine h1.congr fun N ↦ ?_
        rw [hnorm_sq N]; linarith [hsum_row.sum_add_tsum_nat_add N]
      have ht_norm : Tendsto (fun N : ℕ ↦ ‖y - s N‖) atTop (𝓝 0) := by
        have h2 := (Real.continuous_sqrt.tendsto 0).comp ht_tail
        rw [Real.sqrt_zero] at h2; exact h2.congr fun N ↦ Real.sqrt_sq (norm_nonneg (y - s N))
      exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
        (tendsto_iff_norm_sub_tendsto_zero.mpr (ht_norm.congr fun N ↦ norm_sub_rev _ (s N)))
        (Eventually.of_forall hs_mem))

@[simp]
theorem coe_infMultCounterexampleKerBasis_apply (i : ℕ) :
    (infMultCounterexampleKerBasis i : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) =
      lp.single 2 (i, 0) (1 : ℂ) := by
  simp [infMultCounterexampleKerBasis, HilbertBasis.coe_mk]

private noncomputable def eigGridFun (w : ℂ) (j : ℕ) : ℕ × ℕ → ℂ
  | (k, 0) => if k = j then 1 else 0
  | (k, m + 1) => if k = j then ((j : ℂ) + 1) * (star w) ^ (m + 1) / (2 : ℂ) ^ m else 0

private lemma memℓp_eigGridFun {w : ℂ} (hw : ‖w‖ < 2) (j : ℕ) : Memℓp (eigGridFun w j) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hinj : Function.Injective (fun m : ℕ ↦ (j, m)) := fun a b h ↦ (Prod.mk.inj h).2
  refine (hinj.summable_iff fun ⟨k, m⟩ hq ↦ ?_).mp ?_
  · have hkj : k ≠ j := fun h ↦ hq ⟨m, by simp [h]⟩; cases m <;> simp [eigGridFun, hkj]
  · rw [← summable_nat_add_iff 1]
    have hr : (‖w‖ / 2) ^ 2 < 1 := by
      have h0 : 0 ≤ ‖w‖ / 2 := by positivity
      have h1 : ‖w‖ / 2 < 1 := by linarith
      nlinarith
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) hr).mul_left ((((j : ℝ) + 1) * ‖w‖) ^ 2))
    simp only [Function.comp_apply, eigGridFun, ↓reduceIte, norm_div, norm_mul, norm_pow,
      norm_star, Complex.norm_ofNat]
    rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
    have hterm : ((j : ℝ) + 1) * ‖w‖ ^ (n + 1) / (2 : ℝ) ^ n =
        (((j : ℝ) + 1) * ‖w‖) * (‖w‖ / 2) ^ n := by rw [pow_succ', div_pow]; ring
    rw [hterm, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]

/-- For $|w| < 2$ and $j \in \mathbb{N}$, the formal eigenvector
$y_j(w) = e_{j,0} + \sum_{m \ge 1} \frac{(j+1) \overline{w}^m}{2^{m-1}} e_{j,m}$
in $\ell^2(\mathbb{N} \times \mathbb{N})$. -/
noncomputable def infMultCounterexampleEigenvectorAt (w : ℂ) (j : ℕ) :
    lp (fun _ : ℕ × ℕ ↦ ℂ) 2 :=
  if hw : ‖w‖ < 2 then ⟨eigGridFun w j, memℓp_eigGridFun hw j⟩ else lp.single 2 (j, 0) (1 : ℂ)

/-- At $w = 1$, the eigenvector $y_j = y_j(1) \in \ker(T^* - I)$ biorthogonal to $b_i = e_{i,0}$.
-/
noncomputable def infMultCounterexampleEigenvector (j : ℕ) : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 :=
  infMultCounterexampleEigenvectorAt 1 j

/-- For $|w| < 2$, `infMultCounterexampleEigenvectorAt w j` lies in $\ker(T^* - \overline{w} I)$. -/
theorem infMultCounterexampleEigenvectorAt_mem_ker {w : ℂ} (hw : ‖w‖ < 2) (j : ℕ) :
    infMultCounterexampleEigenvectorAt w j ∈
      LinearMap.ker (infMultCounterexampleOp.adjoint -
        star w • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ × ℕ ↦ ℂ) 2)).toLinearMap := by
  simp only [LinearMap.mem_ker, coe_coe, sub_apply, smul_apply, id_apply, sub_eq_zero]
  apply lp.ext; ext ⟨k, m⟩
  rw [infMultCounterexampleOp_adjoint_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have hy : ∀ a b : ℕ, (infMultCounterexampleEigenvectorAt w j) (a, b) = eigGridFun w j (a, b) :=
    fun a b ↦ by simp [infMultCounterexampleEigenvectorAt, hw]
  rw [hy k (m + 1), hy k m]; by_cases hkj : k = j
  · subst hkj; cases m with
    | zero =>
      simp only [shiftGridWeight, eigGridFun, ↓reduceIte, pow_zero, div_one, mul_one, one_div,
        zero_add, pow_one, star_inv₀]
      have hstar : star ((k : ℂ) + 1) = (k : ℂ) + 1 := by simp
      rw [hstar, inv_mul_cancel_left₀ (Nat.cast_add_one_ne_zero k)]
    | succ n =>
      simp only [shiftGridWeight, eigGridFun, ↓reduceIte, star_ofNat]
      have h2 : (2 : ℂ) ≠ 0 := two_ne_zero; rw [pow_succ' (star w), pow_succ' (2 : ℂ)]
      field_simp [h2]
  · cases m <;> simp [eigGridFun, hkj]

/-- Biorthogonality $\langle b_i, y_j(w) \rangle = \delta_{ij}$ for all $w \in \mathbb{C}$ and
$i, j \in \mathbb{N}$. -/
theorem inner_infMultCounterexampleKerBasis_eigenvectorAt (w : ℂ) (i j : ℕ) :
    ⟪(infMultCounterexampleKerBasis i : lp (fun _ : ℕ × ℕ ↦ ℂ) 2),
      infMultCounterexampleEigenvectorAt w j⟫_ℂ = if i = j then 1 else 0 := by
  have hb : (infMultCounterexampleKerBasis i : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) =
      lp.single 2 (i, 0) (1 : ℂ) := by simp [infMultCounterexampleKerBasis, HilbertBasis.coe_mk]
  rw [hb, lp.inner_single_left]; simp only [infMultCounterexampleEigenvectorAt]
  split_ifs with hw <;> simp_all [eigGridFun]

/-- Each vector `infMultCounterexampleEigenvector j` belongs to $\ker(T^* - I)$. -/
theorem infMultCounterexampleEigenvector_mem_ker (j : ℕ) :
    infMultCounterexampleEigenvector j ∈
      LinearMap.ker (infMultCounterexampleOp.adjoint -
        star (1 : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ × ℕ ↦ ℂ) 2)).toLinearMap :=
  infMultCounterexampleEigenvectorAt_mem_ker (by norm_num) j

/-- Biorthogonality $\langle b_i, y_j \rangle = \delta_{ij}$ for all $i, j \in \mathbb{N}$. -/
theorem inner_infMultCounterexampleKerBasis_eigenvector (i j : ℕ) :
    ⟪(infMultCounterexampleKerBasis i : lp (fun _ : ℕ × ℕ ↦ ℂ) 2),
      infMultCounterexampleEigenvector j⟫_ℂ = if i = j then 1 else 0 :=
  inner_infMultCounterexampleKerBasis_eigenvectorAt 1 i j

/-- Every nonzero $w \in \mathbb{C}$ lies outside
$\mathrm{bpe}(\mathrm{infMultCounterexampleOp})$. -/
theorem ne_zero_notMem_bpe_infMultCounterexampleOp {w : ℂ} (hw : w ≠ 0) :
    w ∉ bpe infMultCounterexampleOp := by
  rw [mem_bpe_iff, isBoundedPointEvaluation_def]
  rintro ⟨c, _, hc⟩
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  obtain ⟨k, hk⟩ := exists_nat_gt (c / ‖w‖)
  let p : ℕ →₀ ↥(LinearMap.ker infMultCounterexampleOp.adjoint.toLinearMap) :=
    Finsupp.single 1 (infMultCounterexampleKerBasis k)
  have h1 := hc p
  have hker_norm : ‖evalKerPoly infMultCounterexampleOp w p‖ = ‖w‖ := by
    simp only [p, evalKerPoly_single, pow_one, norm_smul,
      infMultCounterexampleKerBasis.orthonormal.1 k, mul_one]
  have hop_norm : ‖evalOpKerPoly infMultCounterexampleOp p‖ = 1 / ((k : ℝ) + 1) := by
    simp only [p, evalOpKerPoly_single, pow_one]
    have hb : (infMultCounterexampleKerBasis k : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) =
        lp.single 2 (k, 0) (1 : ℂ) := by simp [infMultCounterexampleKerBasis, HilbertBasis.coe_mk]
    rw [hb, infMultCounterexampleOp_single, norm_smul,
      lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one, mul_one]
    simp only [shiftGridWeight, one_div, norm_inv]
    rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
  rw [hker_norm, hop_norm] at h1
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hmul := (mul_le_mul_iff_left₀ hk_pos).mpr h1
  rw [mul_one_div, div_mul_cancel₀ _ hk_pos.ne'] at hmul
  have hdiv : (k : ℝ) + 1 ≤ c / ‖w‖ := (le_div_iff₀ hwn).mpr (by linarith)
  linarith

/-- $1 \notin \mathrm{bpe}(\mathrm{infMultCounterexampleOp})$: although $\ker(T^* - I)$ contains
a sequence biorthogonal to an orthonormal basis of $\ker T^*$, the Bessel bound fails and $1$ is
not a bounded point evaluation. -/
theorem one_notMem_bpe_infMultCounterexampleOp : (1 : ℂ) ∉ bpe infMultCounterexampleOp :=
  ne_zero_notMem_bpe_infMultCounterexampleOp one_ne_zero

/-- Combined counterexample to the literal infinite-multiplicity direction `(iii) → (i)` of
Theorem 2.4 (`main.tex`, line 526): on the separable Hilbert space
$\ell^2(\mathbb{N} \times \mathbb{N})$, `infMultCounterexampleOp` has the wandering subspace
property and admits a sequence in $\ker(T^* - I)$ biorthogonal to a Hilbert basis of $\ker T^*$,
while $1 \notin \mathrm{bpe}(T)$. -/
theorem exists_biorthogonal_and_notMem_bpe_infMultCounterexampleOp :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ × ℕ ↦ ℂ) 2) ∧
    HasWanderingSubspaceProperty infMultCounterexampleOp ∧
    (∃ (b : HilbertBasis ℕ ℂ ↥(LinearMap.ker infMultCounterexampleOp.adjoint.toLinearMap))
       (y : ℕ → ↥(LinearMap.ker (infMultCounterexampleOp.adjoint -
         star (1 : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ × ℕ ↦ ℂ) 2)).toLinearMap)),
       ∀ i j : ℕ, ⟪(b i : lp (fun _ : ℕ × ℕ ↦ ℂ) 2), (y j : lp (fun _ : ℕ × ℕ ↦ ℂ) 2)⟫_ℂ =
         if i = j then 1 else 0) ∧
    (1 : ℂ) ∉ bpe infMultCounterexampleOp :=
  ⟨lp.separableSpace (by norm_num),
   hasWanderingSubspaceProperty_infMultCounterexampleOp,
   ⟨infMultCounterexampleKerBasis,
    fun j ↦ ⟨infMultCounterexampleEigenvector j, infMultCounterexampleEigenvector_mem_ker j⟩,
    inner_infMultCounterexampleKerBasis_eigenvector⟩,
   one_notMem_bpe_infMultCounterexampleOp⟩

private noncomputable def rotGridFun (θ : ℝ) (f : ℕ × ℕ → ℂ) (p : ℕ × ℕ) : ℂ :=
  Complex.exp ((((p.2 : ℝ) * θ : ℝ) : ℂ) * Complex.I) * f p

private lemma memℓp_rotGridFun (θ : ℝ) {f : ℕ × ℕ → ℂ} (hf : Memℓp f 2) :
    Memℓp (rotGridFun θ f) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hf ⊢
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hf ⊢
  rw [summable_congr fun p ↦ ?_]
  · exact hf
  · rw [rotGridFun, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private noncomputable def rotGridIso (θ : ℝ) :
    lp (fun _ : ℕ × ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ × ℕ ↦ ℂ) 2 where
  toFun x := ⟨rotGridFun θ x, memℓp_rotGridFun θ x.2⟩
  invFun y := ⟨rotGridFun (-θ) y, memℓp_rotGridFun (-θ) y.2⟩
  map_add' x y := lp.ext (funext fun p ↦ by
    change rotGridFun θ (fun q ↦ x q + y q) p = rotGridFun θ x p + rotGridFun θ y p
    simp [rotGridFun, mul_add])
  map_smul' c x := lp.ext (funext fun p ↦ by
    change rotGridFun θ (fun q ↦ c * x q) p = c * rotGridFun θ x p
    simp only [rotGridFun]; ring)
  left_inv x := lp.ext (funext fun p ↦ by
    change rotGridFun (-θ) (rotGridFun θ x) p = x p
    simp only [rotGridFun, ← mul_assoc, ← Complex.exp_add]
    have hexp : (((p.2 : ℝ) * -θ : ℝ) : ℂ) * Complex.I +
        (((p.2 : ℝ) * θ : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
    rw [hexp, Complex.exp_zero, one_mul])
  right_inv y := lp.ext (funext fun p ↦ by
    change rotGridFun θ (rotGridFun (-θ) y) p = y p
    simp only [rotGridFun, ← mul_assoc, ← Complex.exp_add]
    have hexp : (((p.2 : ℝ) * θ : ℝ) : ℂ) * Complex.I +
        (((p.2 : ℝ) * -θ : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
    rw [hexp, Complex.exp_zero, one_mul])
  norm_map' x := by
    change ‖(⟨rotGridFun θ x, memℓp_rotGridFun θ x.2⟩ : lp (fun _ : ℕ × ℕ ↦ ℂ) 2)‖ = ‖x‖
    have hsq : ‖(⟨rotGridFun θ x, memℓp_rotGridFun θ x.2⟩ : lp (fun _ : ℕ × ℕ ↦ ℂ) 2)‖ ^ 2 =
        ‖x‖ ^ 2 := by
      have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        (⟨rotGridFun θ x, memℓp_rotGridFun θ x.2⟩ : lp (fun _ : ℕ × ℕ ↦ ℂ) 2)
      have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) x
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
      rw [h1, h2]
      refine tsum_congr fun p ↦ ?_
      change ‖rotGridFun θ x p‖ ^ 2 = ‖x p‖ ^ 2
      rw [rotGridFun, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    nlinarith [norm_nonneg (⟨rotGridFun θ x, memℓp_rotGridFun θ x.2⟩ :
      lp (fun _ : ℕ × ℕ ↦ ℂ) 2), norm_nonneg x]

/-- The weighted shift `infMultCounterexampleOp` is circular on
$\ell^2(\mathbb{N} \times \mathbb{N})$. -/
theorem isCircular_infMultCounterexampleOp : IsCircular infMultCounterexampleOp := by
  rw [isCircular_iff]
  intro θ
  refine ⟨rotGridIso θ, fun x ↦ lp.ext (funext fun ⟨k, n⟩ ↦ ?_)⟩
  cases n with
  | zero =>
    change rotGridFun θ (shiftGridOp x) (k, 0) =
      Complex.exp (θ * Complex.I) * (shiftGridOp ⟨rotGridFun θ x, memℓp_rotGridFun θ x.2⟩) (k, 0)
    simp [rotGridFun, shiftGridOp_apply, shiftGridFun]
  | succ m =>
    change rotGridFun θ (shiftGridOp x) (k, m + 1) =
      Complex.exp (θ * Complex.I) *
        (shiftGridOp ⟨rotGridFun θ x, memℓp_rotGridFun θ x.2⟩) (k, m + 1)
    simp only [rotGridFun, shiftGridOp_apply, shiftGridFun]
    change Complex.exp ((((m + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I) * (shiftGridWeight (k, m) *
      x (k, m)) = Complex.exp (θ * Complex.I) * (shiftGridWeight (k, m) *
        (Complex.exp ((((m : ℕ) : ℝ) * θ : ℝ) * Complex.I) * x (k, m)))
    have hexp : ((((m + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I =
        (θ : ℂ) * Complex.I + (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_add]; ring

private lemma infMultCounterexampleOp_pow_apply_eq_zero {n m : ℕ} (h : m < n)
    (x : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) (k : ℕ) :
    ((infMultCounterexampleOp ^ n) x) (k, m) = 0 := by
  induction m generalizing n with
  | zero =>
    rcases n with _ | n
    · omega
    · rw [pow_succ', mul_apply_eq_comp]
      change shiftGridFun ((infMultCounterexampleOp ^ n) x) (k, 0) = 0
      simp [shiftGridFun]
  | succ m ih =>
    rcases n with _ | n
    · omega
    · rw [pow_succ', mul_apply_eq_comp]
      change shiftGridFun ((infMultCounterexampleOp ^ n) x) (k, m + 1) = 0
      simp only [shiftGridFun]
      rw [ih (n := n) (by omega), mul_zero]

/-- The weighted shift `infMultCounterexampleOp` is analytic on
$\ell^2(\mathbb{N} \times \mathbb{N})$. -/
theorem isAnalyticOperator_infMultCounterexampleOp :
    IsAnalyticOperator infMultCounterexampleOp := by
  rw [isAnalyticOperator_iff]
  intro y hy
  refine lp.ext (funext fun ⟨k, m⟩ ↦ ?_)
  obtain ⟨x, hx⟩ := hy (m + 1)
  have hcoord := congrArg (fun f : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 ↦ f (k, m)) hx
  rw [infMultCounterexampleOp_pow_apply_eq_zero (Nat.lt_succ_self m) x k] at hcoord
  exact hcoord.symm

/-- Concrete nontrivial separable witness showing `IsCircular`, `IsAnalyticOperator`, and
`HasWanderingSubspaceProperty` are jointly inhabited by a nonzero operator. -/
theorem infMultCounterexampleOp_nontrivial_circular_analytic_wandering :
    Nontrivial (lp (fun _ : ℕ × ℕ ↦ ℂ) 2) ∧
    infMultCounterexampleOp ≠ 0 ∧
    IsCircular infMultCounterexampleOp ∧
    IsAnalyticOperator infMultCounterexampleOp ∧
    HasWanderingSubspaceProperty infMultCounterexampleOp := by
  have hne0 : (lp.single 2 (0, 0) (1 : ℂ) : lp (fun _ : ℕ × ℕ ↦ ℂ) 2) ≠ 0 := by
    intro h
    have h0 := congrArg (fun f : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 ↦ f (0, 0)) h
    simp at h0
  refine ⟨⟨⟨_, 0, hne0⟩⟩, ?_, isCircular_infMultCounterexampleOp,
    isAnalyticOperator_infMultCounterexampleOp,
    hasWanderingSubspaceProperty_infMultCounterexampleOp⟩
  intro hop
  have h1 := congrArg (fun f : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 ↦ f (0, 1))
    (congrArg (· (lp.single 2 (0, 0) (1 : ℂ) : lp (fun _ : ℕ × ℕ ↦ ℂ) 2)) hop)
  rw [infMultCounterexampleOp_single] at h1
  simp [shiftGridWeight] at h1

end InfiniteMultiplicityCounterexample

end Papers.arxiv_2109_10846
