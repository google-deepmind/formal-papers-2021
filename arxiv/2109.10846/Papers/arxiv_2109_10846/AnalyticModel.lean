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

public import PaperLib.Analysis.InnerProductSpace.OperatorReproducingKernel
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Papers.arxiv_2109_10846.BoundedPointEvaluation
public import Papers.arxiv_2109_10846.Defs
public import Papers.arxiv_2109_10846.LeftInvertibleBpe

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Analytic Functional Model Space $\mathscr{H}$ and Unitary Equivalence

Formalization under standard Lean axioms of the analytic model Hilbert space $\mathscr{H}$,
the unitary equivalence $U : H \to \mathscr{H}$, Remark 3.1, Proposition 3.2, Theorem 3.3, and
the operator reproducing kernel Hilbert space (ORKHS) identification from Section 3 of
Shailesh Trivedi, *Bounded point evaluation for operators with the wandering subspace property*
(`arXiv:2109.10846v2`).

## Main declarations

* `Papers.arxiv_2109_10846.injective_evalOpKerPoly`, `Papers.arxiv_2109_10846.KerPolyOnBpe`,
  `Papers.arxiv_2109_10846.BpeModelSpace`, `Papers.arxiv_2109_10846.bpeModelUnitary`,
  `Papers.arxiv_2109_10846.IsModelBpe`, `Papers.arxiv_2109_10846.modelBpe`,
  `Papers.arxiv_2109_10846.modelBpeEval`,
  `Papers.arxiv_2109_10846.IsLeftInvertible.interior_bpe_nonempty`,
  `Papers.arxiv_2109_10846.bpeModelUnitary_coe_ker`, `Papers.arxiv_2109_10846.modelBpe_eq_bpe`,
  `Papers.arxiv_2109_10846.modelBpeEval_bpeModelUnitary`, `Papers.arxiv_2109_10846.modelShift`,
  `Papers.arxiv_2109_10846.modelShift_bpeModelUnitary`,
  `Papers.arxiv_2109_10846.injective_modelBpeEval_iff_bpeRangeSubmodule_eq_top`,
  `Papers.arxiv_2109_10846.injective_modelFunction_iff_iSup_range_adjoint_modelBpeEval_eq_top`,
  `Papers.arxiv_2109_10846.modelFunction`, `Papers.arxiv_2109_10846.modelKernel`,
  `Papers.arxiv_2109_10846.bpeModelToOfKernelEquiv`

## Source correspondence

* Section 3 setup, eqs. (3.1)–(3.2) (`arXiv:2109.10846v2`,
  `main.tex`, lines 705–713): `injective_evalOpKerPoly`, `KerPolyOnBpe`, `BpeModelSpace`,
  `bpeModelUnitary`, `IsModelBpe`, `modelBpe`, `modelBpeEval`.
* Remark 3.1 (`arXiv:2109.10846v2`, `main.tex`, lines 715–717):
  `IsLeftInvertible.interior_bpe_nonempty`.
* Proposition 3.2 (`arXiv:2109.10846v2`, `main.tex`, lines 719–738):
  `bpeModelUnitary_coe_ker`, `range_bpeModelUnitary_ker`, `modelBpe_eq_bpe`,
  `modelBpeEval_bpeModelUnitary`.
* Theorem 3.3 (`arXiv:2109.10846v2`, `main.tex`, lines 740–758) and ORKHS
  identification (lines 760–764): `modelShift`, `modelShift_bpeModelUnitary`,
  `injective_modelBpeEval_iff_bpeRangeSubmodule_eq_top`,
  `injective_modelFunction_iff_iSup_range_adjoint_modelBpeEval_eq_top`, `modelFunction`,
  `modelKernel`, `bpeModelToOfKernelEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_10846

open ContinuousLinearMap Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

section ModelSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### 1. Injectivity of polynomial evaluation on $\mathrm{bpe}(T)$ and $\mathscr{H}$ -/

private lemma evalKerPoly_eq_zero_of_mem_bpe_of_evalOpKerPoly_eq_zero
    {T : H →L[ℂ] H} {w : ℂ} (hw : w ∈ bpe T)
    {p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)} (hp : evalOpKerPoly T p = 0) :
    evalKerPoly T w p = 0 := by
  obtain ⟨c, _, hc⟩ := (isBoundedPointEvaluation_def T w).mp ((mem_bpe_iff T w).mp hw)
  have hle := hc p
  rw [hp, norm_zero, mul_zero] at hle
  exact norm_le_zero_iff.mp hle

/-- If $\mathrm{bpe}(T)$ has nonempty interior, then a $\ker T^*$-valued polynomial vanishing
pointwise on $\mathrm{bpe}(T)$ must be the zero polynomial. -/
theorem eq_zero_of_forall_mem_bpe_evalKerPoly_eq_zero
    {T : H →L[ℂ] H} (hint : (interior (bpe T)).Nonempty)
    {p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)}
    (hp : ∀ w ∈ bpe T, evalKerPoly T w p = 0) :
    p = 0 := by
  ext n
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [Finsupp.coe_zero, Pi.zero_apply, Submodule.coe_zero, inner_zero_right]
  let P : Polynomial ℂ := ∑ k ∈ p.support, Polynomial.monomial k ⟪y, (p k : H)⟫_ℂ
  have hPeval : ∀ w : ℂ, P.eval w = ⟪y, (evalKerPoly T w p : H)⟫_ℂ := by
    intro w
    change (Polynomial.evalRingHom w) (∑ k ∈ p.support, Polynomial.monomial k ⟪y, (p k : H)⟫_ℂ) = _
    rw [map_sum, evalKerPoly_def, Finsupp.sum, Submodule.coe_sum, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change Polynomial.eval w (Polynomial.monomial k ⟪y, (p k : H)⟫_ℂ) = _
    rw [Polynomial.eval_monomial, Submodule.coe_smul_of_tower, inner_smul_right, mul_comm]
  have hP_zero_on : ∀ w ∈ interior (bpe T), Polynomial.IsRoot P w := fun w hw ↦ by
    rw [Polynomial.IsRoot, hPeval w, hp w (interior_subset hw), Submodule.coe_zero,
      inner_zero_right]
  have hinf : (interior (bpe T)).Infinite := by
    obtain ⟨w₀, hw₀⟩ := hint
    obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.mp isOpen_interior w₀ hw₀
    refine Set.Infinite.mono hrU (Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ w₀ + Complex.ofReal (r / (n + 2 : ℝ))) (fun m n hmn ↦ ?_) (fun n ↦ ?_))
    · have h1 : r / (m + 2 : ℝ) = r / (n + 2 : ℝ) :=
        Complex.ofReal_injective (add_left_cancel hmn)
      have h2 : r * ((n : ℝ) + 2) = r * ((m : ℝ) + 2) :=
        (div_eq_div_iff (by positivity) (by positivity)).mp h1
      exact Nat.cast_injective (add_right_cancel (mul_left_cancel₀ hr0.ne' h2)).symm
    · rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      exact div_lt_self hr0 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (hinf.mono hP_zero_on)
  have hcoeff : P.coeff n = ⟪y, (p n : H)⟫_ℂ := by
    have hsum : P.coeff n =
        ∑ k ∈ p.support, if k = n then ⟪y, (p k : H)⟫_ℂ else 0 := by
      change (Polynomial.lcoeff ℂ n) (∑ k ∈ p.support, Polynomial.monomial k ⟪y, (p k : H)⟫_ℂ) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (Polynomial.monomial k ⟪y, (p k : H)⟫_ℂ).coeff n = _
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [hsum, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [Finsupp.notMem_support_iff.mp hmem, Submodule.coe_zero, inner_zero_right]
  rw [← hcoeff, hP0, Polynomial.coeff_zero]

/-- If $\mathrm{bpe}(T)$ has nonempty interior, then $p \mapsto p(T)$ is injective on
$\mathcal{P}(\mathbb{C}, \ker T^*)$. -/
theorem injective_evalOpKerPoly {T : H →L[ℂ] H} (hint : (interior (bpe T)).Nonempty) :
    Function.Injective (evalOpKerPoly T) := by
  rw [← coe_evalOpKerPolyLM, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro p hp
  rw [LinearMap.mem_ker, evalOpKerPolyLM_apply] at hp
  exact eq_zero_of_forall_mem_bpe_evalKerPoly_eq_zero hint fun w hw ↦
    evalKerPoly_eq_zero_of_mem_bpe_of_evalOpKerPoly_eq_zero hw hp

/-- Linear-map form of `injective_evalOpKerPoly`. -/
theorem injective_evalOpKerPolyLM {T : H →L[ℂ] H} (hint : (interior (bpe T)).Nonempty) :
    Function.Injective (evalOpKerPolyLM T) := by
  rw [coe_evalOpKerPolyLM]; exact injective_evalOpKerPoly hint

/-- The vector space $\mathcal{P}(\mathrm{bpe}(T), \ker T^*)$ of $\ker T^*$-valued polynomial
functions restricted to $\mathrm{bpe}(T)$. -/
structure KerPolyOnBpe (T : H →L[ℂ] H) where
  /-- The underlying $\ker T^*$-valued function on $\mathrm{bpe}(T)$. -/
  toFun : bpe T → ↥(LinearMap.ker T.adjoint.toLinearMap)
  /-- Witness that `toFun` arises from a $\ker T^*$-valued polynomial. -/
  mem_range : ∃ p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap),
    toFun = fun w : bpe T ↦ evalKerPoly T w.1 p

instance (T : H →L[ℂ] H) :
    CoeFun (KerPolyOnBpe T) (fun _ ↦ bpe T → ↥(LinearMap.ker T.adjoint.toLinearMap)) where
  coe := KerPolyOnBpe.toFun

@[ext]
theorem KerPolyOnBpe.ext {T : H →L[ℂ] H} {f g : KerPolyOnBpe T}
    (h : ∀ w : bpe T, f w = g w) : f = g := by
  cases f; cases g; simp only [KerPolyOnBpe.mk.injEq]; exact funext h

/-- Construct an element of `KerPolyOnBpe T` from a $\ker T^*$-valued polynomial. -/
@[expose] noncomputable def KerPolyOnBpe.ofPoly (T : H →L[ℂ] H)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) : KerPolyOnBpe T where
  toFun w := evalKerPoly T w.1 p
  mem_range := ⟨p, rfl⟩

@[simp, grind =]
theorem KerPolyOnBpe.ofPoly_apply (T : H →L[ℂ] H)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) (w : bpe T) :
    KerPolyOnBpe.ofPoly T p w = evalKerPoly T w.1 p := rfl

/-- Pointwise addition on `KerPolyOnBpe T`. -/
@[expose] noncomputable def KerPolyOnBpe.add {T : H →L[ℂ] H} (f g : KerPolyOnBpe T) :
    KerPolyOnBpe T where
  toFun w := f w + g w
  mem_range := by
    obtain ⟨p, hp⟩ := f.mem_range; obtain ⟨q, hq⟩ := g.mem_range
    exact ⟨p + q, funext fun w ↦ by rw [evalKerPoly_add, hp, hq]⟩

/-- Zero element of `KerPolyOnBpe T`. -/
@[expose] noncomputable def KerPolyOnBpe.zero (T : H →L[ℂ] H) : KerPolyOnBpe T where
  toFun := 0
  mem_range := ⟨0, funext fun w ↦ (evalKerPoly_zero T w.1).symm⟩

/-- Pointwise negation on `KerPolyOnBpe T`. -/
@[expose] noncomputable def KerPolyOnBpe.neg {T : H →L[ℂ] H} (f : KerPolyOnBpe T) :
    KerPolyOnBpe T where
  toFun w := -f w
  mem_range := by
    obtain ⟨p, hp⟩ := f.mem_range
    exact ⟨(-1 : ℂ) • p, funext fun w ↦ by rw [evalKerPoly_smul, neg_one_smul, hp]⟩

/-- Pointwise subtraction on `KerPolyOnBpe T`. -/
@[expose] noncomputable def KerPolyOnBpe.sub {T : H →L[ℂ] H} (f g : KerPolyOnBpe T) :
    KerPolyOnBpe T where
  toFun w := f w - g w
  mem_range := by
    obtain ⟨p, hp⟩ := f.mem_range; obtain ⟨q, hq⟩ := g.mem_range
    refine ⟨p - q, funext fun w ↦ ?_⟩
    rw [sub_eq_add_neg p q, evalKerPoly_add, ← neg_one_smul ℂ q, evalKerPoly_smul, neg_one_smul,
      hp, hq]
    exact sub_eq_add_neg (evalKerPoly T w.1 p) (evalKerPoly T w.1 q)

/-- Pointwise complex scalar multiplication on `KerPolyOnBpe T`. -/
@[expose] noncomputable def KerPolyOnBpe.smul {T : H →L[ℂ] H} (c : ℂ) (f : KerPolyOnBpe T) :
    KerPolyOnBpe T where
  toFun w := c • f w
  mem_range := by
    obtain ⟨p, hp⟩ := f.mem_range
    exact ⟨c • p, funext fun w ↦ by rw [evalKerPoly_smul, hp]⟩

noncomputable instance (T : H →L[ℂ] H) : AddCommGroup (KerPolyOnBpe T) where
  add := KerPolyOnBpe.add
  zero := KerPolyOnBpe.zero T
  neg := KerPolyOnBpe.neg
  sub := KerPolyOnBpe.sub
  nsmul := @nsmulRec _ ⟨KerPolyOnBpe.zero T⟩ ⟨KerPolyOnBpe.add⟩
  zsmul := @zsmulRec _ ⟨KerPolyOnBpe.zero T⟩ ⟨KerPolyOnBpe.add⟩ ⟨KerPolyOnBpe.neg⟩
    (@nsmulRec _ ⟨KerPolyOnBpe.zero T⟩ ⟨KerPolyOnBpe.add⟩)
  add_assoc _ _ _ := KerPolyOnBpe.ext fun _ ↦ add_assoc _ _ _
  zero_add _ := KerPolyOnBpe.ext fun _ ↦ zero_add _
  add_zero _ := KerPolyOnBpe.ext fun _ ↦ add_zero _
  neg_add_cancel _ := KerPolyOnBpe.ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := KerPolyOnBpe.ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := KerPolyOnBpe.ext fun _ ↦ sub_eq_add_neg _ _

noncomputable instance (T : H →L[ℂ] H) : Module ℂ (KerPolyOnBpe T) where
  smul := KerPolyOnBpe.smul
  one_smul _ := KerPolyOnBpe.ext fun _ ↦ one_smul _ _
  mul_smul _ _ _ := KerPolyOnBpe.ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := KerPolyOnBpe.ext fun _ ↦ smul_zero _
  smul_add _ _ _ := KerPolyOnBpe.ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := KerPolyOnBpe.ext fun _ ↦ add_smul _ _ _
  zero_smul _ := KerPolyOnBpe.ext fun _ ↦ zero_smul _ _

@[simp] theorem KerPolyOnBpe.add_apply (T : H →L[ℂ] H) (f g : KerPolyOnBpe T) (w : bpe T) :
    (f + g) w = f w + g w := rfl
@[simp] theorem KerPolyOnBpe.zero_apply (T : H →L[ℂ] H) (w : bpe T) :
    (0 : KerPolyOnBpe T) w = 0 := rfl
@[simp] theorem KerPolyOnBpe.neg_apply (T : H →L[ℂ] H) (f : KerPolyOnBpe T) (w : bpe T) :
    (-f) w = -f w := rfl
@[simp] theorem KerPolyOnBpe.sub_apply (T : H →L[ℂ] H) (f g : KerPolyOnBpe T) (w : bpe T) :
    (f - g) w = f w - g w := rfl
@[simp] theorem KerPolyOnBpe.smul_apply (T : H →L[ℂ] H) (c : ℂ) (f : KerPolyOnBpe T) (w : bpe T) :
    (c • f) w = c • f w := rfl
@[simp] theorem KerPolyOnBpe.ofPoly_zero (T : H →L[ℂ] H) : KerPolyOnBpe.ofPoly T 0 = 0 :=
  KerPolyOnBpe.ext fun _ ↦ by simp
@[simp] theorem KerPolyOnBpe.ofPoly_add (T : H →L[ℂ] H)
    (p q : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    KerPolyOnBpe.ofPoly T (p + q) = KerPolyOnBpe.ofPoly T p + KerPolyOnBpe.ofPoly T q :=
  KerPolyOnBpe.ext fun _ ↦ by simp
@[simp] theorem KerPolyOnBpe.ofPoly_smul (T : H →L[ℂ] H) (c : ℂ)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    KerPolyOnBpe.ofPoly T (c • p) = c • KerPolyOnBpe.ofPoly T p :=
  KerPolyOnBpe.ext fun _ ↦ by simp

/-- When $\mathrm{bpe}(T)$ has nonempty interior, `KerPolyOnBpe.ofPoly T` is a $\mathbb{C}$-linear
isomorphism from $\mathcal{P}(\mathbb{C}, \ker T^*)$ onto $\mathcal{P}(\mathrm{bpe}(T), \ker T^*)$.
-/
@[expose] noncomputable def KerPolyOnBpe.polyEquiv
    {T : H →L[ℂ] H} (hint : (interior (bpe T)).Nonempty) :
    (ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) ≃ₗ[ℂ] KerPolyOnBpe T :=
  LinearEquiv.ofBijective
    { toFun := KerPolyOnBpe.ofPoly T
      map_add' := KerPolyOnBpe.ofPoly_add T
      map_smul' := KerPolyOnBpe.ofPoly_smul T }
    ⟨fun p q hpq ↦ by
      rw [← sub_eq_zero]
      refine eq_zero_of_forall_mem_bpe_evalKerPoly_eq_zero hint fun w hw ↦ ?_
      rw [sub_eq_add_neg, evalKerPoly_add, ← neg_one_smul ℂ q, evalKerPoly_smul, neg_one_smul,
        ← sub_eq_add_neg, sub_eq_zero]
      exact congrArg (fun u : KerPolyOnBpe T ↦ u ⟨w, hw⟩) hpq,
     fun f ↦ by
      obtain ⟨p, hp⟩ := f.mem_range
      exact ⟨p, KerPolyOnBpe.ext fun w ↦ congrFun hp.symm w⟩⟩

@[simp] theorem KerPolyOnBpe.polyEquiv_apply {T : H →L[ℂ] H} (hint : (interior (bpe T)).Nonempty)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    KerPolyOnBpe.polyEquiv hint p = KerPolyOnBpe.ofPoly T p := rfl

@[simp] theorem KerPolyOnBpe.polyEquiv_symm_ofPoly
    {T : H →L[ℂ] H} (hint : (interior (bpe T)).Nonempty)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    (KerPolyOnBpe.polyEquiv hint).symm (KerPolyOnBpe.ofPoly T p) = p :=
  (KerPolyOnBpe.polyEquiv hint).symm_apply_apply p

/-- The linear map sending $p|_{\mathrm{bpe}(T)} \in \mathcal{P}(\mathrm{bpe}(T), \ker T^*)$
to $p(T) \in H$ when $\mathrm{bpe}(T)$ has nonempty interior, and `0` otherwise. -/
noncomputable def kerPolyToOp (T : H →L[ℂ] H) : KerPolyOnBpe T →ₗ[ℂ] H :=
  @dite _ ((interior (bpe T)).Nonempty) (Classical.propDecidable _)
    (fun hint ↦ (evalOpKerPolyLM T).comp (KerPolyOnBpe.polyEquiv hint).symm.toLinearMap)
    (fun _ ↦ 0)

theorem kerPolyToOp_ofPoly {T : H →L[ℂ] H} (hint : (interior (bpe T)).Nonempty)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    kerPolyToOp T (KerPolyOnBpe.ofPoly T p) = evalOpKerPoly T p := by
  rw [kerPolyToOp]; split_ifs; simp

theorem injective_kerPolyToOp {T : H →L[ℂ] H} (hint : (interior (bpe T)).Nonempty) :
    Function.Injective (kerPolyToOp T) := by
  rw [kerPolyToOp]; split_ifs
  exact (injective_evalOpKerPolyLM hint).comp (KerPolyOnBpe.polyEquiv hint).symm.injective

/-- Auxiliary $\ell^2$-basis embedding of `KerPolyOnBpe T` used when $\mathrm{bpe}(T)$ has empty
interior. -/
noncomputable def kerPolyBasisEmbed (T : H →L[ℂ] H) :
    KerPolyOnBpe T →ₗ[ℂ]
      lp (fun _ : Module.Free.ChooseBasisIndex ℂ (KerPolyOnBpe T) ↦ ℂ) 2 :=
  let b := Module.Free.chooseBasis ℂ (KerPolyOnBpe T)
  { toFun := fun f ↦ ⟨⇑(b.repr f), memℓp_gen <|
      summable_of_ne_finset_zero (s := (b.repr f).support) fun i hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi]⟩
    map_add' := fun f g ↦ by
      ext i; change (b.repr (f + g)) i = (b.repr f) i + (b.repr g) i
      rw [map_add, Finsupp.add_apply]
    map_smul' := fun c f ↦ by
      ext i; change (b.repr (c • f)) i = c • (b.repr f) i
      rw [map_smul, Finsupp.smul_apply] }

/-- Injectivity of `kerPolyBasisEmbed T`. -/
theorem injective_kerPolyBasisEmbed (T : H →L[ℂ] H) :
    Function.Injective (kerPolyBasisEmbed T) := fun _ _ hfg ↦
  (Module.Free.chooseBasis ℂ (KerPolyOnBpe T)).repr.injective
    (Finsupp.ext fun i ↦ congrArg (fun u ↦ u i) hfg)

/-- Inner-product core on `KerPolyOnBpe T` induced by `kerPolyToOp T` when
$\mathrm{bpe}(T)$ has nonempty interior. -/
@[expose, instance_reducible]
noncomputable def kerPolyInnerCorePos
    {T : H →L[ℂ] H} (hint : (interior (bpe T)).Nonempty) :
    InnerProductSpace.Core ℂ (KerPolyOnBpe T) where
  inner f g := ⟪kerPolyToOp T f, kerPolyToOp T g⟫_ℂ
  conj_inner_symm _ _ := inner_conj_symm _ _
  re_inner_nonneg _ := inner_self_nonneg
  definite _ hf := injective_kerPolyToOp hint (by rw [map_zero]; exact inner_self_eq_zero.mp hf)
  add_left _ _ _ := by simp [map_add, inner_add_left]
  smul_left _ _ _ := by simp [map_smul, inner_smul_left]

/-- Fallback $\ell^2$-basis inner-product core on `KerPolyOnBpe T` when
$\mathrm{bpe}(T)$ has empty interior. -/
@[expose, instance_reducible]
noncomputable def kerPolyInnerCoreNeg (T : H →L[ℂ] H) :
    InnerProductSpace.Core ℂ (KerPolyOnBpe T) where
  inner f g := ⟪kerPolyBasisEmbed T f, kerPolyBasisEmbed T g⟫_ℂ
  conj_inner_symm _ _ := inner_conj_symm _ _
  re_inner_nonneg _ := inner_self_nonneg
  definite _ hf := injective_kerPolyBasisEmbed T
    (by rw [map_zero]; exact inner_self_eq_zero.mp hf)
  add_left _ _ _ := by simp [map_add, inner_add_left]
  smul_left _ _ _ := by simp [map_smul, inner_smul_left]

/-- Auxiliary `InnerProductSpace.Core` inducing the $H$-inner product (3.2) on
`KerPolyOnBpe T`. -/
@[expose, instance_reducible]
noncomputable def kerPolyInnerCore (T : H →L[ℂ] H) :
    InnerProductSpace.Core ℂ (KerPolyOnBpe T) :=
  @dite _ ((interior (bpe T)).Nonempty) (Classical.propDecidable _)
    (fun hint ↦ kerPolyInnerCorePos hint)
    (fun _ ↦ kerPolyInnerCoreNeg T)

noncomputable instance (T : H →L[ℂ] H) : NormedAddCommGroup (KerPolyOnBpe T) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := kerPolyInnerCore T)
noncomputable instance (T : H →L[ℂ] H) : NormedSpace ℂ (KerPolyOnBpe T) :=
  InnerProductSpace.Core.toNormedSpace (c := (kerPolyInnerCore T).toCore)
noncomputable instance (T : H →L[ℂ] H) : InnerProductSpace ℂ (KerPolyOnBpe T) :=
  InnerProductSpace.ofCore (kerPolyInnerCore T).toCore

/-- **Equation (3.2).** When $\mathrm{bpe}(T)$ has nonempty interior, the inner
product on $\mathcal{P}(\mathrm{bpe}(T), \ker T^*)$ satisfies $\langle p, q \rangle =
\langle p(T), q(T) \rangle_H$. -/
theorem inner_kerPolyOnBpe_eq
    {T : H →L[ℂ] H} (hint : (interior (bpe T)).Nonempty) (f g : KerPolyOnBpe T) :
    ⟪f, g⟫_ℂ = ⟪kerPolyToOp T f, kerPolyToOp T g⟫_ℂ := by
  have hd : kerPolyInnerCore T = kerPolyInnerCorePos hint := by
    rw [kerPolyInnerCore, dite_eq_left_of_eq_true (eq_true hint)]
  exact congrArg (fun c : InnerProductSpace.Core ℂ (KerPolyOnBpe T) ↦ c.inner f g) hd

/-- Equation (3.2) specialized to polynomial representatives `KerPolyOnBpe.ofPoly`. -/
theorem inner_kerPolyOnBpe_ofPoly
    {T : H →L[ℂ] H} (hint : (interior (bpe T)).Nonempty)
    (p q : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    ⟪KerPolyOnBpe.ofPoly T p, KerPolyOnBpe.ofPoly T q⟫_ℂ =
      ⟪evalOpKerPoly T p, evalOpKerPoly T q⟫_ℂ := by
  rw [inner_kerPolyOnBpe_eq hint, kerPolyToOp_ofPoly hint, kerPolyToOp_ofPoly hint]

/-- Norm identity on $\mathcal{P}(\mathrm{bpe}(T), \ker T^*)$:
$\|f\| = \|\mathrm{kerPolyToOp}\,T\,f\|$. -/
theorem norm_kerPolyOnBpe_eq
    {T : H →L[ℂ] H} (hint : (interior (bpe T)).Nonempty) (f : KerPolyOnBpe T) :
    ‖f‖ = ‖kerPolyToOp T f‖ := by
  have hsq : ‖f‖ ^ 2 = ‖kerPolyToOp T f‖ ^ 2 := by
    rw [← @inner_self_eq_norm_sq ℂ, ← @inner_self_eq_norm_sq ℂ, inner_kerPolyOnBpe_eq hint]
  nlinarith [norm_nonneg f, norm_nonneg (kerPolyToOp T f)]

/-- The model Hilbert space $\mathscr{H}$, defined as the Hilbert-space completion of
$\mathcal{P}(\mathrm{bpe}(T), \ker T^*)$ with respect to the inner product (3.2). -/
abbrev BpeModelSpace (T : H →L[ℂ] H) : Type _ :=
  UniformSpace.Completion (KerPolyOnBpe T)

private lemma norm_toCompl_polyEquiv_eq
    {T : H →L[ℂ] H} (hint : (interior (bpe T)).Nonempty)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    ‖(UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := KerPolyOnBpe T)).toLinearMap
        (KerPolyOnBpe.polyEquiv hint p)‖ =
      ‖evalOpKerPolyLM T p‖ := by
  simp only [LinearIsometry.coe_toLinearMap, UniformSpace.Completion.coe_toComplₗᵢ,
    UniformSpace.Completion.norm_coe, KerPolyOnBpe.polyEquiv_apply, norm_kerPolyOnBpe_eq hint,
    kerPolyToOp_ofPoly hint, evalOpKerPolyLM_apply]

/-- **Equation (3.1).** The canonical unitary operator $U : H \to \mathscr{H}$
extending $p(T) \mapsto p$ from the dense subspace $\{p(T) : p \in \mathcal{P}(\mathbb{C},
\ker T^*)\}$ when $T$ has the wandering subspace property and $\mathrm{bpe}(T)$ has nonempty
interior. -/
noncomputable def bpeModelUnitary
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (hint : (interior (bpe T)).Nonempty) :
    H ≃ₗᵢ[ℂ] BpeModelSpace T :=
  (KerPolyOnBpe.polyEquiv hint).extendOfIsometry
    (evalOpKerPolyLM T)
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := KerPolyOnBpe T)).toLinearMap
    (by simpa [coe_evalOpKerPolyLM] using (denseRange_evalOpKerPoly_iff T).mpr hT)
    UniformSpace.Completion.denseRange_coe
    (norm_toCompl_polyEquiv_eq hint)

/-- On polynomial elements $p(T)$, `bpeModelUnitary hT hint (p(T))` equals the canonical image of
`KerPolyOnBpe.ofPoly T p` in $\mathscr{H}$. -/
@[simp]
theorem bpeModelUnitary_evalOpKerPoly
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (hint : (interior (bpe T)).Nonempty)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    bpeModelUnitary hT hint (evalOpKerPoly T p) =
      UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (KerPolyOnBpe.ofPoly T p) := by
  rw [bpeModelUnitary]
  have h := LinearEquiv.extendOfIsometry_eq
    (KerPolyOnBpe.polyEquiv hint)
    (evalOpKerPolyLM T)
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := KerPolyOnBpe T)).toLinearMap
    (by simpa [coe_evalOpKerPolyLM] using (denseRange_evalOpKerPoly_iff T).mpr hT)
    UniformSpace.Completion.denseRange_coe
    (norm_toCompl_polyEquiv_eq hint)
    p
  simpa only [evalOpKerPolyLM_apply, LinearIsometry.coe_toLinearMap,
    KerPolyOnBpe.polyEquiv_apply] using h

/-- The inverse unitary `(bpeModelUnitary hT hint).symm` sends `toComplₗᵢ (ofPoly T p)` to
`p(T)`. -/
theorem bpeModelUnitary_symm_toCompl_ofPoly
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (hint : (interior (bpe T)).Nonempty)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    (bpeModelUnitary hT hint).symm
        (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (KerPolyOnBpe.ofPoly T p)) =
      evalOpKerPoly T p := by
  rw [← bpeModelUnitary_evalOpKerPoly hT hint p, LinearIsometryEquiv.symm_apply_apply]

/-- Pointwise polynomial evaluation $p \mapsto p(w)$ on $\mathcal{P}(\mathrm{bpe}(T), \ker T^*)$
at any $w \in \mathbb{C}$ when $\mathrm{bpe}(T)$ has nonempty interior (via the unique polynomial
representative `KerPolyOnBpe.polyEquiv`), as a $\mathbb{C}$-linear map. -/
noncomputable def kerPolyEvalLM (T : H →L[ℂ] H) (w : ℂ) :
    KerPolyOnBpe T →ₗ[ℂ] ↥(LinearMap.ker T.adjoint.toLinearMap) :=
  @dite _ ((interior (bpe T)).Nonempty) (Classical.propDecidable _)
    (fun hint ↦ (evalKerPolyLM T w).comp (KerPolyOnBpe.polyEquiv hint).symm.toLinearMap)
    (fun _ ↦
      { toFun := fun f ↦
          @dite _ (w ∈ bpe T) (Classical.propDecidable _) (fun hw ↦ f ⟨w, hw⟩) (fun _ ↦ 0)
        map_add' := fun _ _ ↦ by classical simp only [KerPolyOnBpe.add_apply]; split_ifs <;> simp
        map_smul' := fun _ _ ↦ by
          classical simp only [KerPolyOnBpe.smul_apply]; split_ifs <;> simp })

theorem kerPolyEvalLM_ofPoly {T : H →L[ℂ] H} (hint : (interior (bpe T)).Nonempty) (w : ℂ)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    kerPolyEvalLM T w (KerPolyOnBpe.ofPoly T p) = evalKerPoly T w p := by
  rw [kerPolyEvalLM, dite_eq_left_of_eq_true (eq_true hint)]
  simp

theorem kerPolyEvalLM_ofPoly_of_mem_bpe {T : H →L[ℂ] H} {w : ℂ} (hw : w ∈ bpe T)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    kerPolyEvalLM T w (KerPolyOnBpe.ofPoly T p) = evalKerPoly T w p := by
  by_cases hint : (interior (bpe T)).Nonempty
  · exact kerPolyEvalLM_ofPoly hint w p
  · rw [kerPolyEvalLM, dite_eq_right_of_eq_false (eq_false hint), LinearMap.coe_mk, AddHom.coe_mk,
      dite_eq_left_of_eq_true (eq_true hw)]
    rfl

/-- A complex number $w$ is a *bounded point evaluation on* $\mathscr{H}$ (`main.tex`, line 713)
if there exists a constant $c > 0$ such that $\|p(w)\| \le c \|p\|_{\mathscr{H}}$ for all
$p \in \mathcal{P}(\mathrm{bpe}(T), \ker T^*)$. -/
def IsModelBpe (T : H →L[ℂ] H) (w : ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ f : KerPolyOnBpe T, ‖kerPolyEvalLM T w f‖ ≤ c * ‖f‖

/-- Unfolding equivalence for `IsModelBpe`. -/
theorem isModelBpe_def (T : H →L[ℂ] H) (w : ℂ) :
    IsModelBpe T w ↔
      ∃ c : ℝ, 0 < c ∧ ∀ f : KerPolyOnBpe T, ‖kerPolyEvalLM T w f‖ ≤ c * ‖f‖ := by
  rw [IsModelBpe]

/-- The set of all bounded point evaluations on the model space $\mathscr{H}$. -/
def modelBpe (T : H →L[ℂ] H) : Set ℂ := {w : ℂ | IsModelBpe T w}

/-- Unfolding identity for `modelBpe`. -/
theorem modelBpe_def (T : H →L[ℂ] H) : modelBpe T = {w : ℂ | IsModelBpe T w} := by
  rw [modelBpe]

@[simp, grind =] theorem mem_modelBpe_iff (T : H →L[ℂ] H) (w : ℂ) :
    w ∈ modelBpe T ↔ IsModelBpe T w := by
  rw [modelBpe, Set.mem_ofPred_eq]

/-- The continuous point-evaluation operator $\mathscr{E}_w : \mathscr{H} \to \ker T^*$ extending
$p \mapsto p(w)$ from $\mathcal{P}(\mathrm{bpe}(T), \ker T^*)$ when $w \in \mathrm{modelBpe}(T)$,
and `0` otherwise. -/
noncomputable def modelBpeEval (T : H →L[ℂ] H) (w : ℂ) :
    BpeModelSpace T →L[ℂ] ↥(LinearMap.ker T.adjoint.toLinearMap) :=
  @ite _ (w ∈ modelBpe T) (Classical.propDecidable _)
    ((kerPolyEvalLM T w).extendOfNorm
      (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := KerPolyOnBpe T)).toLinearMap)
    0

theorem modelBpeEval_eq_extendOfNorm {T : H →L[ℂ] H} {w : ℂ} (hw : w ∈ modelBpe T) :
    modelBpeEval T w =
      (kerPolyEvalLM T w).extendOfNorm
        (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := KerPolyOnBpe T)).toLinearMap := by
  classical
  rw [modelBpeEval]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hw hnot

theorem modelBpeEval_toCompl {T : H →L[ℂ] H} {w : ℂ} (hw : w ∈ modelBpe T)
    (f : KerPolyOnBpe T) :
    modelBpeEval T w (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) f) = kerPolyEvalLM T w f := by
  rw [modelBpeEval_eq_extendOfNorm hw]
  refine LinearMap.extendOfNorm_eq UniformSpace.Completion.denseRange_coe ?_ f
  obtain ⟨c, _, hc⟩ := (isModelBpe_def T w).mp ((mem_modelBpe_iff T w).mp hw)
  exact ⟨c, fun g ↦ by simpa using hc g⟩

theorem modelBpeEval_toCompl_ofPoly {T : H →L[ℂ] H}
    (hint : (interior (bpe T)).Nonempty) {w : ℂ} (hw : w ∈ modelBpe T)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    modelBpeEval T w (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (KerPolyOnBpe.ofPoly T p)) =
      evalKerPoly T w p := by
  rw [modelBpeEval_toCompl hw, kerPolyEvalLM_ofPoly hint w p]

/-- **Remark 3.1** (`main.tex`, lines 715–717). If $T$ is left-invertible and has the
wandering subspace property, then $\mathrm{bpe}(T)$ has nonempty interior. -/
theorem IsLeftInvertible.interior_bpe_nonempty
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (hT : HasWanderingSubspaceProperty T) :
    (interior (bpe T)).Nonempty := by
  refine ⟨0, mem_interior.mpr ⟨Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T))⁻¹,
    hleft.eball_inv_spectralRadius_subset_bpe hT, Metric.isOpen_eball, ?_⟩⟩
  have hr_pos : (0 : ℝ≥0∞) < (spectralRadius ℂ (cauchyDual T))⁻¹ := ENNReal.inv_pos.mpr
    (lt_of_le_of_lt (spectralRadius_le_nnNorm (cauchyDual T)) ENNReal.coe_lt_top).ne
  simp [hr_pos]

/-! ### 2. Properties of $U$ and $\mathscr{E}_w$ (Proposition 3.2) -/

/-- The constant polynomial on $\mathrm{bpe}(T)$ taking the constant value $x \in \ker T^*$. -/
noncomputable def constPolyOnBpe (T : H →L[ℂ] H)
    (x : ↥(LinearMap.ker T.adjoint.toLinearMap)) : KerPolyOnBpe T :=
  KerPolyOnBpe.ofPoly T (Finsupp.single 0 x)

@[simp]
theorem constPolyOnBpe_apply (T : H →L[ℂ] H)
    (x : ↥(LinearMap.ker T.adjoint.toLinearMap)) (w : bpe T) :
    constPolyOnBpe T x w = x := by
  simp [constPolyOnBpe]

/-- The linear embedding $x \mapsto \mathrm{constPolyOnBpe}\,T\,x$ into $\mathscr{H}$. -/
noncomputable def constPolyToModelLM (T : H →L[ℂ] H) :
    ↥(LinearMap.ker T.adjoint.toLinearMap) →ₗ[ℂ] BpeModelSpace T where
  toFun x := UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (constPolyOnBpe T x)
  map_add' x y := by
    rw [constPolyOnBpe, Finsupp.single_add, KerPolyOnBpe.ofPoly_add, map_add]
    rfl
  map_smul' c x := by
    rw [constPolyOnBpe, ← Finsupp.smul_single, KerPolyOnBpe.ofPoly_smul, map_smul,
      RingHom.id_apply]
    rfl

/-- **Proposition 3.2(i) (pointwise form).** For every $x \in \ker T^*$, $U x$ is the constant
polynomial function $w \mapsto x$ in $\mathscr{H}$. -/
@[simp]
theorem bpeModelUnitary_coe_ker
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (hint : (interior (bpe T)).Nonempty)
    (x : ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    bpeModelUnitary hT hint (x : H) =
      UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (constPolyOnBpe T x) := by
  have hx : (x : H) = evalOpKerPoly T (Finsupp.single 0 x) := by simp
  rw [hx, bpeModelUnitary_evalOpKerPoly hT hint, constPolyOnBpe]

/-- **Proposition 3.2(i) (range form).** $U$ maps $\ker T^*$ onto the subspace of constant
polynomials in $\mathscr{H}$. -/
theorem range_bpeModelUnitary_ker
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (hint : (interior (bpe T)).Nonempty) :
    (LinearMap.ker T.adjoint.toLinearMap).map
        (bpeModelUnitary hT hint).toLinearIsometry.toLinearMap =
      LinearMap.range (constPolyToModelLM T) := by
  ext f
  simp only [Submodule.mem_map, LinearIsometry.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearMap.mem_range, constPolyToModelLM]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, (bpeModelUnitary_coe_ker hT hint ⟨x, hx⟩).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(x : H), x.2, bpeModelUnitary_coe_ker hT hint x⟩

/-- **Proposition 3.2(ii).** When $\mathrm{bpe}(T)$ has nonempty interior, the set of bounded point
evaluations on $\mathscr{H}$ equals $\mathrm{bpe}(T)$. -/
theorem modelBpe_eq_bpe
    {T : H →L[ℂ] H} (hint : (interior (bpe T)).Nonempty) :
    modelBpe T = bpe T := by
  ext w
  rw [mem_modelBpe_iff, isModelBpe_def, mem_bpe_iff, isBoundedPointEvaluation_def]
  constructor
  · rintro ⟨c, hc0, hc⟩
    refine ⟨c, hc0, fun p ↦ ?_⟩
    have h := hc (KerPolyOnBpe.ofPoly T p)
    rwa [kerPolyEvalLM_ofPoly hint w p, norm_kerPolyOnBpe_eq hint, kerPolyToOp_ofPoly hint] at h
  · rintro ⟨c, hc0, hc⟩
    refine ⟨c, hc0, fun f ↦ ?_⟩
    let p := (KerPolyOnBpe.polyEquiv hint).symm f
    have hf : KerPolyOnBpe.ofPoly T p = f := (KerPolyOnBpe.polyEquiv hint).apply_symm_apply f
    rw [← hf, kerPolyEvalLM_ofPoly hint w p, norm_kerPolyOnBpe_eq hint, kerPolyToOp_ofPoly hint]
    exact hc p

/-- **Proposition 3.2(iii) (evaluation form).** For every $w \in \mathrm{bpe}(T)$ and $x \in H$,
$\mathscr{E}_w(U x) = E_w(x)$. -/
@[simp]
theorem modelBpeEval_bpeModelUnitary
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (hint : (interior (bpe T)).Nonempty)
    {w : ℂ} (hw : w ∈ bpe T) (x : H) :
    modelBpeEval T w (bpeModelUnitary hT hint x) = bpeEval T w x := by
  have hw_model : w ∈ modelBpe T := by rwa [modelBpe_eq_bpe hint]
  have hd : DenseRange (evalOpKerPoly T) := (denseRange_evalOpKerPoly_iff T).mpr hT
  have heq : ⇑((modelBpeEval T w).comp
      (bpeModelUnitary hT hint).toLinearIsometry.toContinuousLinearMap) = ⇑(bpeEval T w) := by
    refine DenseRange.equalizer hd
      ((modelBpeEval T w).comp
        (bpeModelUnitary hT hint).toLinearIsometry.toContinuousLinearMap).continuous
      (bpeEval T w).continuous (funext fun p ↦ ?_)
    simp only [Function.comp_apply, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, bpeModelUnitary_evalOpKerPoly hT hint p,
      modelBpeEval_toCompl_ofPoly hint hw_model p, hT.bpeEval_evalOpKerPoly hw p]
  exact congr_fun heq x

/-- **Proposition 3.2(iii) ($U E_w = \mathscr{E}_w U$ form).** Identifying $\ker T^*$ with the
constant polynomials in $\mathscr{H}$ via $U$, $U(E_w x)$ is the constant polynomial
$\mathscr{E}_w(U x)$. -/
theorem bpeModelUnitary_bpeEval
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (hint : (interior (bpe T)).Nonempty)
    {w : ℂ} (hw : w ∈ bpe T) (x : H) :
    bpeModelUnitary hT hint (bpeEval T w x : H) =
      UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)
        (constPolyOnBpe T (modelBpeEval T w (bpeModelUnitary hT hint x))) := by
  rw [bpeModelUnitary_coe_ker hT hint, modelBpeEval_bpeModelUnitary hT hint hw x]

/-- Adjoint intertwining identity: for $w \in \mathrm{bpe}(T)$ and $y \in \ker T^*$,
$\mathscr{E}_w^* y = U(E_w^* y)$. -/
theorem adjoint_modelBpeEval_apply
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (hint : (interior (bpe T)).Nonempty)
    {w : ℂ} (hw : w ∈ bpe T) (y : ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    (modelBpeEval T w).adjoint y = bpeModelUnitary hT hint ((bpeEval T w).adjoint y) := by
  refine ext_inner_right ℂ fun f ↦ ?_
  obtain ⟨x, rfl⟩ := (bpeModelUnitary hT hint).surjective f
  rw [adjoint_inner_left, modelBpeEval_bpeModelUnitary hT hint hw x,
    (bpeModelUnitary hT hint).inner_map_map, adjoint_inner_left]

/-- Operator-norm equality $\|\mathscr{E}_w^*\| = \|E_w^*\|$ for $w \in \mathrm{bpe}(T)$. -/
theorem norm_adjoint_modelBpeEval_eq_norm_adjoint_bpeEval
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (hint : (interior (bpe T)).Nonempty)
    {w : ℂ} (hw : w ∈ bpe T) :
    ‖(modelBpeEval T w).adjoint‖ = ‖(bpeEval T w).adjoint‖ := by
  refine ContinuousLinearMap.opNorm_eq_of_bounds (norm_nonneg _) (fun y ↦ ?_) (fun N _ hN ↦ ?_)
  · rw [adjoint_modelBpeEval_apply hT hint hw y, (bpeModelUnitary hT hint).norm_map]
    exact (bpeEval T w).adjoint.le_opNorm y
  · refine opNorm_le_bound _ (by positivity) fun y ↦ ?_
    rw [← (bpeModelUnitary hT hint).norm_map, ← adjoint_modelBpeEval_apply hT hint hw y]
    exact hN y

/-! ### 3. Multiplication by $z$ and ORKHS identification (Theorem 3.3) -/

/-- Multiplication by the coordinate variable $z$ on $\mathcal{P}(\mathrm{bpe}(T), \ker T^*)$. -/
noncomputable def mulZKerPolyOnBpe (T : H →L[ℂ] H) : KerPolyOnBpe T →ₗ[ℂ] KerPolyOnBpe T where
  toFun f := ⟨fun w ↦ w.1 • f w, by
    obtain ⟨p, hp⟩ := f.mem_range
    refine ⟨p.mapDomain (· + 1), funext fun w ↦ ?_⟩
    rw [evalKerPoly_mapDomain_succ, hp]⟩
  map_add' f g := KerPolyOnBpe.ext fun w ↦ by
    simp only [KerPolyOnBpe.add_apply, smul_add]
  map_smul' c f := KerPolyOnBpe.ext fun w ↦ by
    simp only [KerPolyOnBpe.smul_apply, RingHom.id_apply, smul_comm w.1 c]

@[simp]
theorem mulZKerPolyOnBpe_ofPoly (T : H →L[ℂ] H)
    (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    mulZKerPolyOnBpe T (KerPolyOnBpe.ofPoly T p) =
      KerPolyOnBpe.ofPoly T (p.mapDomain (· + 1)) :=
  KerPolyOnBpe.ext fun w ↦ (evalKerPoly_mapDomain_succ T w.1 p).symm

/-- The continuous multiplication-by-$z$ operator $\mathscr{M}_z : \mathscr{H} \to \mathscr{H}$
extending multiplication by $z$ on $\mathcal{P}(\mathrm{bpe}(T), \ker T^*)$ when
$\mathrm{bpe}(T)$ has nonempty interior, and `0` otherwise. -/
noncomputable def modelShift (T : H →L[ℂ] H) : BpeModelSpace T →L[ℂ] BpeModelSpace T :=
  @ite _ ((interior (bpe T)).Nonempty) (Classical.propDecidable _)
    (((UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := KerPolyOnBpe T)).toLinearMap.comp
      (mulZKerPolyOnBpe T)).extendOfNorm
        (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := KerPolyOnBpe T)).toLinearMap)
    0

theorem modelShift_eq_extendOfNorm
    {T : H →L[ℂ] H} (hint : (interior (bpe T)).Nonempty) :
    modelShift T =
      (((UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := KerPolyOnBpe T)).toLinearMap.comp
        (mulZKerPolyOnBpe T)).extendOfNorm
          (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := KerPolyOnBpe T)).toLinearMap) := by
  classical
  rw [modelShift]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hint hnot

theorem modelShift_toCompl
    {T : H →L[ℂ] H} (hint : (interior (bpe T)).Nonempty) (f : KerPolyOnBpe T) :
    modelShift T (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) f) =
      UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (mulZKerPolyOnBpe T f) := by
  rw [modelShift_eq_extendOfNorm hint]
  refine LinearMap.extendOfNorm_eq UniformSpace.Completion.denseRange_coe ?_ f
  refine ⟨‖T‖, fun g ↦ ?_⟩
  let p := (KerPolyOnBpe.polyEquiv hint).symm g
  have hg : KerPolyOnBpe.ofPoly T p = g := (KerPolyOnBpe.polyEquiv hint).apply_symm_apply g
  rw [← hg]
  simp only [LinearMap.coe_comp, LinearIsometry.coe_toLinearMap, Function.comp_apply,
    mulZKerPolyOnBpe_ofPoly, UniformSpace.Completion.coe_toComplₗᵢ,
    UniformSpace.Completion.norm_coe, norm_kerPolyOnBpe_eq hint, kerPolyToOp_ofPoly hint,
    evalOpKerPoly_mapDomain_succ]
  exact T.le_opNorm (evalOpKerPoly T p)

/-- **Theorem 3.3(i).** The operator $\mathscr{M}_z$ is unitarily equivalent to $T$
via $U$: $\mathscr{M}_z U = U T$. -/
theorem modelShift_bpeModelUnitary
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (hint : (interior (bpe T)).Nonempty)
    (x : H) :
    modelShift T (bpeModelUnitary hT hint x) = bpeModelUnitary hT hint (T x) := by
  have hd : DenseRange (evalOpKerPoly T) := (denseRange_evalOpKerPoly_iff T).mpr hT
  have heq :
      ⇑((modelShift T).comp (bpeModelUnitary hT hint).toLinearIsometry.toContinuousLinearMap) =
        ⇑((bpeModelUnitary hT hint).toLinearIsometry.toContinuousLinearMap.comp T) := by
    refine DenseRange.equalizer hd
      ((modelShift T).comp
        (bpeModelUnitary hT hint).toLinearIsometry.toContinuousLinearMap).continuous
      ((bpeModelUnitary hT hint).toLinearIsometry.toContinuousLinearMap.comp T).continuous
      (funext fun p ↦ ?_)
    simp only [Function.comp_apply, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, bpeModelUnitary_evalOpKerPoly hT hint,
      modelShift_toCompl hint, mulZKerPolyOnBpe_ofPoly, ← evalOpKerPoly_mapDomain_succ]
  exact congr_fun heq x

/-- Intertwining of $\mathscr{E}_w$ and $\mathscr{M}_z$: for $w \in \mathrm{bpe}(T)$ and
$f \in \mathscr{H}$, $\mathscr{E}_w(\mathscr{M}_z f) = w \cdot \mathscr{E}_w(f)$. -/
theorem modelBpeEval_modelShift_apply
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (hint : (interior (bpe T)).Nonempty)
    {w : ℂ} (hw : w ∈ bpe T) (f : BpeModelSpace T) :
    modelBpeEval T w (modelShift T f) = w • modelBpeEval T w f := by
  obtain ⟨x, rfl⟩ := (bpeModelUnitary hT hint).surjective f
  rw [modelShift_bpeModelUnitary hT hint x, modelBpeEval_bpeModelUnitary hT hint hw (T x),
    modelBpeEval_bpeModelUnitary hT hint hw x, hT.bpeEval_apply_apply hw x]

/-- **Theorem 3.3(ii).** When $T$ has the wandering subspace property and
$\mathrm{bpe}(T)$ has nonempty interior, elements $f \in \mathscr{H}$ are uniquely determined by
their associated $\ker T^*$-valued functions $\hat{f}(w) = \mathscr{E}_w(f)$ on $\mathrm{bpe}(T)$
if and only if $\bigvee_{w \in \mathrm{bpe}(T)} E_w^*(\ker T^*) = H$. -/
theorem injective_modelBpeEval_iff_bpeRangeSubmodule_eq_top
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (hint : (interior (bpe T)).Nonempty) :
    Function.Injective (fun f : BpeModelSpace T ↦ fun w : bpe T ↦ modelBpeEval T w.1 f) ↔
      bpeRangeSubmodule T = ⊤ := by
  constructor
  · intro hinj
    have horth : (bpeRangeSubmodule T)ᗮ = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hUx0 : bpeModelUnitary hT hint x = 0 := by
        apply hinj; ext w; dsimp only
        rw [map_zero, modelBpeEval_bpeModelUnitary hT hint w.2 x]
        rw [orthogonal_bpeRangeSubmodule_eq_iInf_ker, Submodule.mem_iInf] at hx
        have hxw := hx w.1; rw [Submodule.mem_iInf] at hxw
        exact Submodule.coe_eq_zero.mpr (hxw w.2)
      exact (bpeModelUnitary hT hint).injective (by rwa [map_zero])
    have hcl : (bpeRangeSubmodule T).topologicalClosure = bpeRangeSubmodule T := by
      rw [bpeRangeSubmodule_def]
      exact (Submodule.isClosed_topologicalClosure _).submodule_topologicalClosure_eq
    rw [← hcl, ← Submodule.orthogonal_orthogonal_eq_closure, horth,
      Submodule.bot_orthogonal_eq_top]
  · intro htop f g hfg
    apply sub_eq_zero.mp
    set d : BpeModelSpace T := f - g
    obtain ⟨x, hx⟩ := (bpeModelUnitary hT hint).surjective d
    have hx_orth : x ∈ (bpeRangeSubmodule T)ᗮ := by
      rw [orthogonal_bpeRangeSubmodule_eq_iInf_ker, Submodule.mem_iInf]
      intro w; rw [Submodule.mem_iInf]; intro hw
      change bpeEval T w x = 0
      rw [← modelBpeEval_bpeModelUnitary hT hint hw x, hx, map_sub, sub_eq_zero]
      exact congrFun hfg ⟨w, hw⟩
    rw [htop, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hx_orth
    rw [← hx, hx_orth, map_zero]

/-- The $\ker T^*$-valued function $\hat{f}(w) = \mathscr{E}_w(f)$ on $\mathrm{bpe}(T)$ associated
with $f \in \mathscr{H}$ (`main.tex`, line 762). -/
noncomputable def modelFunction (T : H →L[ℂ] H) (f : BpeModelSpace T) (w : bpe T) :
    ↥(LinearMap.ker T.adjoint.toLinearMap) := modelBpeEval T w.1 f

@[simp, grind =] theorem modelFunction_apply (T : H →L[ℂ] H) (f : BpeModelSpace T) (w : bpe T) :
    modelFunction T f w = modelBpeEval T w.1 f := by
  rw [modelFunction]

/-- The operator-valued reproducing kernel $\kappa(z, w) = \mathscr{E}_z \mathscr{E}_w^* \in
\mathcal{B}(\ker T^*)$ on $\mathrm{bpe}(T) \times \mathrm{bpe}(T)$ (`main.tex`, line 764). -/
noncomputable def modelKernel (T : H →L[ℂ] H) (z w : bpe T) :
    ↥(LinearMap.ker T.adjoint.toLinearMap) →L[ℂ] ↥(LinearMap.ker T.adjoint.toLinearMap) :=
  (modelBpeEval T z.1).comp (modelBpeEval T w.1).adjoint

@[simp, grind =] theorem modelKernel_apply (T : H →L[ℂ] H) (z w : bpe T)
    (x : ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    modelKernel T z w x = modelBpeEval T z.1 ((modelBpeEval T w.1).adjoint x) := by
  rw [modelKernel]; rfl

/-- Reproducing identity for `modelFunction` and `modelBpeEval.adjoint`. -/
theorem inner_modelFunction_eq (T : H →L[ℂ] H) (f : BpeModelSpace T) (z : bpe T)
    (ξ : ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    ⟪modelFunction T f z, ξ⟫_ℂ = ⟪f, (modelBpeEval T z.1).adjoint ξ⟫_ℂ := by
  rw [modelFunction_apply, ← adjoint_inner_right]

/-- Inner-product representation of `modelKernel`:
$\langle \kappa(z, w)\xi, \eta \rangle = \langle \mathscr{E}_w^* \xi, \mathscr{E}_z^* \eta \rangle$.
-/
theorem inner_modelKernel_eq (T : H →L[ℂ] H) (z w : bpe T)
    (ξ η : ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    ⟪modelKernel T z w ξ, η⟫_ℂ =
      ⟪(modelBpeEval T w.1).adjoint ξ, (modelBpeEval T z.1).adjoint η⟫_ℂ := by
  rw [modelKernel_apply, ← adjoint_inner_right]

/-- `InnerProductSpace.inducedOperatorKernel` of `w ↦ modelBpeEval T w.1` agrees entrywise with
`modelKernel T`. -/
theorem inducedOperatorKernel_modelBpeEval_apply (T : H →L[ℂ] H) (z w : bpe T) :
    InnerProductSpace.inducedOperatorKernel (fun u : bpe T ↦ modelBpeEval T u.1) z w =
      modelKernel T z w := by
  rw [InnerProductSpace.inducedOperatorKernel_apply]; rfl

/-- Norm-compatibility of $w \mapsto \mathscr{E}_w$ on $\mathrm{bpe}(T)$ is equivalent to
$\bigvee_{w \in \mathrm{bpe}(T)} E_w^*(\ker T^*) = H$. -/
theorem isNormCompatible_modelBpeEval_iff_bpeRangeSubmodule_eq_top
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (hint : (interior (bpe T)).Nonempty) :
    InnerProductSpace.IsNormCompatible (fun w : bpe T ↦ modelBpeEval T w.1) ↔
      bpeRangeSubmodule T = ⊤ := by
  rw [InnerProductSpace.isNormCompatible_iff_injective,
    injective_modelBpeEval_iff_bpeRangeSubmodule_eq_top hT hint]

/-- Model-space eigenspace-completeness characterization (`main.tex`, line 764):
$f \mapsto \hat{f}$ is injective on $\mathscr{H}$ if and only if
$\bigvee_{w \in \mathrm{bpe}(T)} \mathscr{E}_w^*(\ker T^*) = \mathscr{H}$. -/
theorem injective_modelFunction_iff_iSup_range_adjoint_modelBpeEval_eq_top
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (hint : (interior (bpe T)).Nonempty) :
    Function.Injective (modelFunction T) ↔
      (⨆ w ∈ bpe T,
        LinearMap.range (modelBpeEval T w).adjoint.toLinearMap).topologicalClosure = ⊤ := by
  have hfn : modelFunction T = fun f : BpeModelSpace T ↦ fun w : bpe T ↦ modelBpeEval T w.1 f :=
    rfl
  rw [hfn, injective_modelBpeEval_iff_bpeRangeSubmodule_eq_top hT hint]
  let U := bpeModelUnitary hT hint
  let M' : Submodule ℂ (BpeModelSpace T) :=
    (⨆ w ∈ bpe T, LinearMap.range (modelBpeEval T w).adjoint.toLinearMap).topologicalClosure
  constructor
  · intro htop
    rw [eq_top_iff]
    intro f _
    have hle : bpeRangeSubmodule T ≤ M'.comap U.toLinearIsometry.toLinearMap := by
      rw [bpeRangeSubmodule_def]
      refine Submodule.topologicalClosure_minimal _ ?_
        ((Submodule.isClosed_topologicalClosure _).preimage U.continuous)
      refine iSup₂_le fun w hw ↦ ?_
      rintro _ ⟨y, rfl⟩
      rw [Submodule.mem_comap, LinearIsometry.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, coe_coe]
      change bpeModelUnitary hT hint ((bpeEval T w).adjoint y) ∈ M'
      rw [← adjoint_modelBpeEval_apply hT hint hw y]
      exact Submodule.le_topologicalClosure _
        (Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem hw ⟨y, rfl⟩))
    have hmem : U.symm f ∈ M'.comap U.toLinearIsometry.toLinearMap :=
      hle (htop.symm ▸ Submodule.mem_top)
    rw [Submodule.mem_comap, LinearIsometry.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, U.apply_symm_apply] at hmem
    exact hmem
  · intro htop
    rw [eq_top_iff]
    intro x _
    have hle : M' ≤ (bpeRangeSubmodule T).comap U.symm.toLinearIsometry.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ ?_ ?_
      · refine iSup₂_le fun w hw ↦ ?_
        rintro _ ⟨y, rfl⟩
        rw [Submodule.mem_comap, LinearIsometry.coe_toLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry, coe_coe]
        change (bpeModelUnitary hT hint).symm ((modelBpeEval T w).adjoint y) ∈ bpeRangeSubmodule T
        rw [adjoint_modelBpeEval_apply hT hint hw y,
          (bpeModelUnitary hT hint).symm_apply_apply, bpeRangeSubmodule_def]
        exact Submodule.le_topologicalClosure _
          (Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem hw ⟨y, rfl⟩))
      · rw [bpeRangeSubmodule_def]
        exact (Submodule.isClosed_topologicalClosure _).preimage U.symm.continuous
    have hUx_mem : U x ∈ M' := by
      change U x ∈
        (⨆ w ∈ bpe T, LinearMap.range (modelBpeEval T w).adjoint.toLinearMap).topologicalClosure
      rw [htop]
      exact Submodule.mem_top
    have hmem : U x ∈ (bpeRangeSubmodule T).comap U.symm.toLinearIsometry.toLinearMap := hle hUx_mem
    rw [Submodule.mem_comap, LinearIsometry.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, U.symm_apply_apply] at hmem
    exact hmem

/-- **ORKHS identification** (`main.tex`, lines 760–764). When
$\bigvee_{w \in \mathrm{bpe}(T)} E_w^*(\ker T^*) = H$, the map $f \mapsto \hat{f}$ identifies
$\mathscr{H}$ unitarily with the operator reproducing kernel Hilbert space
`RKHS.OfKernel` associated with $\kappa(z, w) = \mathscr{E}_z \mathscr{E}_w^*$. -/
noncomputable def bpeModelToOfKernelEquiv
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (hint : (interior (bpe T)).Nonempty)
    (htop : bpeRangeSubmodule T = ⊤) :
    BpeModelSpace T ≃ₗᵢ[ℂ]
      RKHS.OfKernel
        (InnerProductSpace.inducedOperatorKernel (fun w : bpe T ↦ modelBpeEval T w.1)) :=
  ((isNormCompatible_modelBpeEval_iff_bpeRangeSubmodule_eq_top hT hint).mpr htop).toOfKernelEquiv

/-- Pointwise evaluation of `bpeModelToOfKernelEquiv` agrees with `modelFunction`. -/
@[simp]
theorem coe_bpeModelToOfKernelEquiv
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (hint : (interior (bpe T)).Nonempty)
    (htop : bpeRangeSubmodule T = ⊤) (f : BpeModelSpace T) (w : bpe T) :
    (bpeModelToOfKernelEquiv hT hint htop f : bpe T →
        ↥(LinearMap.ker T.adjoint.toLinearMap)) w =
      modelFunction T f w :=
  ((isNormCompatible_modelBpeEval_iff_bpeRangeSubmodule_eq_top hT hint).mpr
    htop).coe_toOfKernelEquiv f w

end ModelSpace

end Papers.arxiv_2109_10846
