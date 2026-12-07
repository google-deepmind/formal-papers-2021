module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph W. Iverson, Emily J. King, Dustin G.
   Mixon, "A note on tight projective 2-designs", arXiv:2101.11756 (v2),
   https://arxiv.org/abs/2101.11756. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.Geometry.SpherePacking.ComplexEquiangular
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic

/-!
# Complex Projective Designs, Symmetric Projections, and Entanglement Breaking Rank

Core definitions and foundational API for Sections 1 and 2 of Iverson–King–Mixon,
*A note on tight projective $2$-designs* (`arXiv:2101.11756v2`).

## Main declarations

- `Papers.arxiv_2101_11756.CSpace`, `Papers.arxiv_2101_11756.CTensor`,
  `Papers.arxiv_2101_11756.tensorPower`: canonical complex Euclidean space $\mathbb{C}^d$,
  $t$-fold tensor power space $(\mathbb{C}^d)^{\otimes t}$ (`EuclideanSpace ℂ (Fin t → Fin d)`),
  and $x^{\otimes t}$.
- `Papers.arxiv_2101_11756.homMonomial`, `Papers.arxiv_2101_11756.homComplexSubspace`:
  bihomogeneous monomials $z^\alpha \overline{z}^\beta$ and their span $\mathrm{Hom}_d(t)$.
- `Papers.arxiv_2101_11756.symTensorSubspace`, `Papers.arxiv_2101_11756.symProjComplex`,
  `Papers.arxiv_2101_11756.symProjMatrix`: symmetric subspace
  $(\mathbb{C}^d)^{\otimes t}_{\mathrm{sym}}$ and orthogonal projection $\Pi_d^{(t)}$.
- `Papers.arxiv_2101_11756.IsComplexProjectiveTDesign`,
  `Papers.arxiv_2101_11756.IsWeightedComplexProjectiveTDesign`,
  `Papers.arxiv_2101_11756.IsComplexEquiangularVectors`,
  `Papers.arxiv_2101_11756.IsTightComplexProjectiveTwoDesign`: projective $t$-designs,
  weighted projective $t$-designs, equiangular unit-vector configurations, and tight projective
  $2$-designs.
- `Papers.arxiv_2101_11756.IsEntanglementBreakingDecomp`,
  `Papers.arxiv_2101_11756.IsEntanglementBreaking`, `Papers.arxiv_2101_11756.ebr`,
  `Papers.arxiv_2101_11756.choiMatrix`, `Papers.arxiv_2101_11756.depolarizingZ`,
  `Papers.arxiv_2101_11756.transposeOp`: entanglement breaking decompositions, rank, Choi
  matrices (bridged to `CStarMatrix.choiMatrix`), quantum depolarizing channel $\mathfrak{Z}_d$,
  and matrix transposition operator $T$.

## Source correspondence

- `main.tex` (`arXiv:2101.11756v2`):
  - Section 1 (`L60-L102`): $\mathrm{Hom}_d(t)$, $\Pi_d^{(t)}$, projective $t$-design,
    equiangularity, tight projective $2$-design.
  - Section 2 (`L139-L194`, `L239`): entanglement breaking maps, Equation (1),
    $\mathrm{ebr}(\Phi)$, Choi matrix $C_\Phi$, $\mathfrak{Z}_d$, weighted projective
    $t$-design, transposition operator $T$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_11756

open scoped BigOperators Matrix TensorProduct

/-! ### Complex Euclidean Space and Tensor Powers -/

section TensorSpace

/-- Standard complex Euclidean space $\mathbb{C}^d$. -/
abbrev CSpace (d : ℕ) := EuclideanSpace ℂ (Fin d)

/-- Standard $t$-fold tensor power space $(\mathbb{C}^d)^{\otimes t}$ endowed with its
canonical Hilbert space structure. -/
abbrev CTensor (d t : ℕ) := EuclideanSpace ℂ (Fin t → Fin d)

/-- Standard computational basis vector $e_i \in \mathbb{C}^d$. -/
def stdBasisVec (d : ℕ) (i : Fin d) : CSpace d :=
  WithLp.toLp 2 (Pi.single i (1 : ℂ))

theorem stdBasisVec_def (d : ℕ) (i : Fin d) :
    stdBasisVec d i = WithLp.toLp 2 (Pi.single i (1 : ℂ)) := by rfl

@[simp, grind =]
theorem stdBasisVec_apply (d : ℕ) (i j : Fin d) :
    stdBasisVec d i j = if j = i then 1 else 0 := by
  simp [stdBasisVec_def]

/-- Standard basis vector $e_f \in (\mathbb{C}^d)^{\otimes t}$ indexed by `f : Fin t → Fin d`. -/
def tensorBasisVec (d t : ℕ) (f : Fin t → Fin d) : CTensor d t :=
  WithLp.toLp 2 (Pi.single f (1 : ℂ))

theorem tensorBasisVec_def (d t : ℕ) (f : Fin t → Fin d) :
    tensorBasisVec d t f = WithLp.toLp 2 (Pi.single f (1 : ℂ)) := by rfl

@[simp, grind =]
theorem tensorBasisVec_apply (d t : ℕ) (f g : Fin t → Fin d) :
    tensorBasisVec d t f g = if g = f then 1 else 0 := by
  simp [tensorBasisVec_def]

/-- Complex inner product on `CSpace d` agrees with `∑ a, star (x a) * y a`. -/
theorem inner_cSpace_eq_sum {d : ℕ} (x y : CSpace d) :
    inner ℂ x y = ∑ a : Fin d, star (x a) * y a := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [RCLike.inner_apply, ← Complex.star_def, mul_comm]

/-- Complex inner product on `CTensor d t` agrees with `∑ f, star (x f) * y f`. -/
theorem inner_cTensor_eq_sum {d t : ℕ} (x y : CTensor d t) :
    inner ℂ x y = ∑ f : Fin t → Fin d, star (x f) * y f := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [RCLike.inner_apply, ← Complex.star_def, mul_comm]

/-- Pure tensor power $x^{\otimes t} \in (\mathbb{C}^d)^{\otimes t}$ with coordinate
$\prod_{r=0}^{t-1} x(f(r))$ at multi-index `f : Fin t → Fin d`. -/
def tensorPower {d : ℕ} (x : CSpace d) (t : ℕ) : CTensor d t :=
  WithLp.toLp 2 fun f : Fin t → Fin d ↦ ∏ r : Fin t, x (f r)

theorem tensorPower_def {d : ℕ} (x : CSpace d) (t : ℕ) :
    tensorPower x t = WithLp.toLp 2 fun f : Fin t → Fin d ↦ ∏ r : Fin t, x (f r) := by rfl

@[simp, grind =]
theorem tensorPower_apply {d : ℕ} (x : CSpace d) (t : ℕ) (f : Fin t → Fin d) :
    tensorPower x t f = ∏ r : Fin t, x (f r) := by rfl

/-- Pure tensor inner product formula $\langle x^{\otimes t}, y^{\otimes t} \rangle =
\langle x, y \rangle^t$. -/
theorem inner_tensorPower {d : ℕ} (x y : CSpace d) (t : ℕ) :
    inner ℂ (tensorPower x t) (tensorPower y t) = (inner ℂ x y) ^ t := by
  rw [inner_cTensor_eq_sum, inner_cSpace_eq_sum]
  simp_rw [tensorPower_apply, star_prod, ← Finset.prod_mul_distrib]
  symm
  calc
    (∑ a : Fin d, star (x a) * y a) ^ t
        = ∏ _r : Fin t, ∑ a : Fin d, star (x a) * y a := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = ∑ f : Fin t → Fin d, ∏ r : Fin t, star (x (f r)) * y (f r) := by
          rw [Fintype.prod_sum]

/-- Norm squared of $x^{\otimes t}$ is $\|x\|^{2t}$. -/
theorem norm_sq_tensorPower {d : ℕ} (x : CSpace d) (t : ℕ) :
    ‖tensorPower x t‖ ^ 2 = (‖x‖ ^ 2) ^ t := by
  have hre : ((‖tensorPower x t‖ : ℂ) ^ 2) = inner ℂ (tensorPower x t) (tensorPower x t) := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have hxre : ((‖x‖ : ℂ) ^ 2) = inner ℂ x x := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  apply Complex.ofReal_injective
  push_cast
  rw [hre, inner_tensorPower, ← hxre, ← pow_mul, mul_comm, pow_mul]

/-- Unit vectors map to unit tensor powers: if $\|x\| = 1$, then $\|x^{\otimes t}\| = 1$. -/
theorem norm_tensorPower_eq_one {d : ℕ} {x : CSpace d} (hx : ‖x‖ = 1) (t : ℕ) :
    ‖tensorPower x t‖ = 1 := by
  have hsq : ‖tensorPower x t‖ ^ 2 = 1 := by rw [norm_sq_tensorPower, hx, one_pow, one_pow]
  nlinarith [norm_nonneg (tensorPower x t)]

/-- Rank-one outer product $(u)(u)^*$ as a continuous linear endomorphism of `CTensor d t`. -/
def rankOneProj {d t : ℕ} (u : CTensor d t) : CTensor d t →L[ℂ] CTensor d t :=
  InnerProductSpace.rankOne ℂ u u

theorem rankOneProj_def {d t : ℕ} (u : CTensor d t) :
    rankOneProj u = InnerProductSpace.rankOne ℂ u u := by rfl

@[simp, grind =]
theorem rankOneProj_apply {d t : ℕ} (u v : CTensor d t) :
    rankOneProj u v = inner ℂ u v • u := by rfl

/-- Matrix representation of a linear operator $L \colon (\mathbb{C}^d)^{\otimes t} \to
(\mathbb{C}^d)^{\otimes t}$ in the standard tensor basis. -/
@[expose] def tensorOpMatrix {d t : ℕ} (L : CTensor d t →L[ℂ] CTensor d t) :
    Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ :=
  Matrix.of fun f g ↦ L (tensorBasisVec d t g) f

theorem tensorOpMatrix_def {d t : ℕ} (L : CTensor d t →L[ℂ] CTensor d t) :
    tensorOpMatrix L = Matrix.of fun f g ↦ L (tensorBasisVec d t g) f := by rfl

@[simp, grind =]
theorem tensorOpMatrix_apply {d t : ℕ} (L : CTensor d t →L[ℂ] CTensor d t)
    (f g : Fin t → Fin d) :
    tensorOpMatrix L f g = L (tensorBasisVec d t g) f := by rfl

theorem tensorOpMatrix_rankOneProj {d t : ℕ} (u : CTensor d t) (f g : Fin t → Fin d) :
    tensorOpMatrix (rankOneProj u) f g = u f * star (u g) := by
  rw [tensorOpMatrix_apply, rankOneProj_apply, PiLp.smul_apply, smul_eq_mul, inner_cTensor_eq_sum]
  have hsum : ∑ h : Fin t → Fin d, star (u h) * tensorBasisVec d t g h = star (u g) := by
    simp only [tensorBasisVec_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp
  rw [hsum, mul_comm]

end TensorSpace

/-! ### Bihomogeneous Monomials `Hom_d(t)` and Symmetric Subspace `Π_d^{(t)}` -/

section HomAndSymProj

/-- The complex-valued monomial function $z \mapsto \prod_j z_j^{\alpha_j} \overline{z}_j^{\beta_j}$
on $\mathbb{C}^d$. -/
def homMonomial {d : ℕ} (α β : Fin d → ℕ) (z : CSpace d) : ℂ :=
  (∏ j : Fin d, z j ^ α j) * (∏ j : Fin d, star (z j) ^ β j)

theorem homMonomial_def {d : ℕ} (α β : Fin d → ℕ) (z : CSpace d) :
    homMonomial α β z = (∏ j : Fin d, z j ^ α j) * (∏ j : Fin d, star (z j) ^ β j) := by rfl

@[simp, grind =]
theorem homMonomial_apply {d : ℕ} (α β : Fin d → ℕ) (z : CSpace d) :
    homMonomial α β z = (∏ j : Fin d, z j ^ α j) * (∏ j : Fin d, star (z j) ^ β j) := by rfl

/-- The complex vector space $\mathrm{Hom}_d(t)$ spanned by monomials
$z^\alpha \overline{z}^\beta$ with $\sum_j \alpha_j = \sum_j \beta_j = t$. -/
def homComplexSubspace (d t : ℕ) : Submodule ℂ (CSpace d → ℂ) :=
  Submodule.span ℂ
    {p : CSpace d → ℂ | ∃ α β : Fin d → ℕ, (∑ j, α j = t) ∧ (∑ j, β j = t) ∧ p = homMonomial α β}

theorem homComplexSubspace_def (d t : ℕ) :
    homComplexSubspace d t = Submodule.span ℂ
      {p : CSpace d → ℂ |
        ∃ α β : Fin d → ℕ, (∑ j, α j = t) ∧ (∑ j, β j = t) ∧ p = homMonomial α β} := by rfl

theorem homMonomial_mem_homComplexSubspace {d t : ℕ} {α β : Fin d → ℕ}
    (hα : ∑ j, α j = t) (hβ : ∑ j, β j = t) :
    homMonomial α β ∈ homComplexSubspace d t :=
  Submodule.subset_span ⟨α, β, hα, hβ, rfl⟩

/-- Symmetric subspace $(\mathbb{C}^d)^{\otimes t}_{\mathrm{sym}}$ of tensors invariant under
all coordinate permutations `Equiv.Perm (Fin t)`. -/
@[expose] def symTensorSubspace (d t : ℕ) : Subspace ℂ (CTensor d t) where
  carrier := {T : CTensor d t | ∀ (σ : Equiv.Perm (Fin t)) (f : Fin t → Fin d), T (f ∘ σ) = T f}
  zero_mem' _ _ := rfl
  add_mem' hx hy σ f := by simp [hx σ f, hy σ f]
  smul_mem' c _ hx σ f := by simp [hx σ f]

theorem mem_symTensorSubspace_iff {d t : ℕ} {T : CTensor d t} :
    T ∈ symTensorSubspace d t ↔
      ∀ (σ : Equiv.Perm (Fin t)) (f : Fin t → Fin d), T (f ∘ σ) = T f := by
  rfl

/-- Every pure tensor power $x^{\otimes t}$ belongs to $(\mathbb{C}^d)^{\otimes t}_{\mathrm{sym}}$.
-/
theorem tensorPower_mem_symTensorSubspace {d : ℕ} (x : CSpace d) (t : ℕ) :
    tensorPower x t ∈ symTensorSubspace d t := by
  intro σ f
  simpa only [tensorPower_apply, Function.comp_apply] using
    Fintype.prod_equiv σ (fun r ↦ x (f (σ r))) (fun r ↦ x (f r)) (fun _ ↦ rfl)

/-- Orthogonal projection $\Pi_d^{(t)} \colon (\mathbb{C}^d)^{\otimes t} \to
(\mathbb{C}^d)^{\otimes t}$ onto $(\mathbb{C}^d)^{\otimes t}_{\mathrm{sym}}$. -/
@[expose] def symProjComplex (d t : ℕ) : CTensor d t →L[ℂ] CTensor d t :=
  (symTensorSubspace d t).starProjection

theorem symProjComplex_def (d t : ℕ) :
    symProjComplex d t = (symTensorSubspace d t).starProjection := by rfl

@[simp, grind =]
theorem symProjComplex_apply {d t : ℕ} (T : CTensor d t) :
    symProjComplex d t T = (symTensorSubspace d t).starProjection T := by rfl

/-- Explicit symmetrization average `(1 / t!) ∑_{σ : Perm (Fin t)} T (f ∘ σ)` agrees with
`symProjComplex d t T`. -/
def symmetrizeTensor {d t : ℕ} (T : CTensor d t) : CTensor d t :=
  WithLp.toLp 2 fun f : Fin t → Fin d ↦
    ((t.factorial : ℂ)⁻¹) * ∑ σ : Equiv.Perm (Fin t), T (f ∘ σ)

theorem symmetrizeTensor_apply {d t : ℕ} (T : CTensor d t) (f : Fin t → Fin d) :
    symmetrizeTensor T f =
      ((t.factorial : ℂ)⁻¹) * ∑ σ : Equiv.Perm (Fin t), T (f ∘ σ) := by rfl

theorem symmetrizeTensor_mem_symTensorSubspace {d t : ℕ} (T : CTensor d t) :
    symmetrizeTensor T ∈ symTensorSubspace d t := by
  intro τ f
  rw [symmetrizeTensor_apply, symmetrizeTensor_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ by
    have hcomp : (f ∘ τ) ∘ σ = f ∘ (Equiv.mulLeft τ σ) := by
      ext r; simp
    rw [hcomp]

theorem sub_symmetrizeTensor_mem_orthogonal {d t : ℕ} (T : CTensor d t) :
    T - symmetrizeTensor T ∈ (symTensorSubspace d t)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro S hS
  rw [inner_sub_right]
  have heq : inner ℂ S (symmetrizeTensor T) = inner ℂ S T := by
    rw [inner_cTensor_eq_sum, inner_cTensor_eq_sum]
    simp_rw [symmetrizeTensor_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ σ : Equiv.Perm (Fin t),
        (∑ f : Fin t → Fin d, star (S f) * (((t.factorial : ℂ)⁻¹) * T (f ∘ σ))) =
          ((t.factorial : ℂ)⁻¹) * ∑ f : Fin t → Fin d, star (S f) * T f := by
      intro σ
      calc
        (∑ f : Fin t → Fin d, star (S f) * (((t.factorial : ℂ)⁻¹) * T (f ∘ σ)))
            = ∑ f : Fin t → Fin d, ((t.factorial : ℂ)⁻¹) * (star (S f) * T (f ∘ σ)) := by
              refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ((t.factorial : ℂ)⁻¹) * ∑ f : Fin t → Fin d, star (S f) * T (f ∘ σ) := by
              rw [← Finset.mul_sum]
        _ = ((t.factorial : ℂ)⁻¹) * ∑ f : Fin t → Fin d, star (S f) * T f := by
              congr 1
              exact Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ : Fin t ↦ Fin d) σ.symm)
                (fun f : Fin t → Fin d ↦ star (S f) * T (f ∘ σ))
                (fun f : Fin t → Fin d ↦ star (S f) * T f) fun f ↦ by
                  have hSsym : S (f ∘ σ) = S f := hS σ f
                  have hcomp : (Equiv.piCongrLeft' (fun _ : Fin t ↦ Fin d) σ.symm) f = f ∘ σ := by
                    ext r; simp
                  rw [hcomp, hSsym]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    have hfac : (t.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos t).ne'
    calc
      (t.factorial : ℂ) * (((t.factorial : ℂ)⁻¹) * ∑ f : Fin t → Fin d, star (S f) * T f)
          = ((t.factorial : ℂ) * (t.factorial : ℂ)⁻¹) * ∑ f : Fin t → Fin d, star (S f) * T f := by
            ring
      _ = ∑ f : Fin t → Fin d, star (S f) * T f := by rw [mul_inv_cancel₀ hfac, one_mul]
  rw [heq, sub_self]

/-- `symProjComplex d t` equals explicit permutation symmetrization `symmetrizeTensor`. -/
theorem symProjComplex_eq_symmetrizeTensor {d t : ℕ} (T : CTensor d t) :
    symProjComplex d t T = symmetrizeTensor T := by
  rw [symProjComplex_apply]
  exact (symTensorSubspace d t).eq_starProjection_of_mem_of_inner_eq_zero
    (symmetrizeTensor_mem_symTensorSubspace T) fun w hw ↦
      inner_eq_zero_symm.mp
        ((Submodule.mem_orthogonal _ _).mp (sub_symmetrizeTensor_mem_orthogonal T) w hw)

/-- Matrix representation `tensorOpMatrix (symProjComplex d t)` of $\Pi_d^{(t)}$. -/
def symProjMatrix (d t : ℕ) : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ :=
  tensorOpMatrix (symProjComplex d t)

theorem symProjMatrix_def (d t : ℕ) :
    symProjMatrix d t = tensorOpMatrix (symProjComplex d t) := by rfl

/-- Explicit entry formula for $\Pi_d^{(t)}$ in the tensor basis:
$(\Pi_d^{(t)})_{f,g} = \frac{1}{t!} \#\{\sigma \in S_t \mid f \circ \sigma = g\}$. -/
theorem symProjMatrix_apply (d t : ℕ) (f g : Fin t → Fin d) :
    symProjMatrix d t f g =
      ((t.factorial : ℂ)⁻¹) *
        ((Finset.univ.filter (fun σ : Equiv.Perm (Fin t) ↦ f ∘ σ = g)).card : ℂ) := by
  rw [symProjMatrix_def, tensorOpMatrix_apply, symProjComplex_eq_symmetrizeTensor,
    symmetrizeTensor_apply]
  congr 1
  simp only [tensorBasisVec_apply]
  rw [Finset.sum_boole]

end HomAndSymProj

/-! ### Projective $t$-Designs, Weighted Designs, and Equiangularity -/

section ComplexDesigns

/-- Complex projective $t$-design in $\mathbb{C}^d$: a nonempty family of unit vectors
$\{x_k\}_{k \in [n]}$ ($0 < n$, $\|x_k\| = 1$) satisfying the symmetric-projection identity
$\frac{1}{n} \sum_{k \in [n]} (x_k^{\otimes t})(x_k^{\otimes t})^* =
\binom{d+t-1}{t}^{-1} \Pi_d^{(t)}$. -/
@[expose] def IsComplexProjectiveTDesign {d n : ℕ} (x : Fin n → CSpace d) (t : ℕ) : Prop :=
  0 < n ∧ (∀ k, ‖x k‖ = 1) ∧
    ((n : ℂ)⁻¹) • ∑ k : Fin n, rankOneProj (tensorPower (x k) t) =
      (((Nat.choose (d + t - 1) t : ℂ)⁻¹) • symProjComplex d t)

theorem isComplexProjectiveTDesign_def {d n : ℕ} (x : Fin n → CSpace d) (t : ℕ) :
    IsComplexProjectiveTDesign x t =
      (0 < n ∧ (∀ k, ‖x k‖ = 1) ∧
        ((n : ℂ)⁻¹) • ∑ k : Fin n, rankOneProj (tensorPower (x k) t) =
          (((Nat.choose (d + t - 1) t : ℂ)⁻¹) • symProjComplex d t)) := by rfl

theorem isComplexProjectiveTDesign_iff {d n : ℕ} (x : Fin n → CSpace d) (t : ℕ) :
    IsComplexProjectiveTDesign x t ↔
      0 < n ∧ (∀ k, ‖x k‖ = 1) ∧
        ((n : ℂ)⁻¹) • ∑ k : Fin n, rankOneProj (tensorPower (x k) t) =
          (((Nat.choose (d + t - 1) t : ℂ)⁻¹) • symProjComplex d t) := by rfl

/-- Weighted projective $t$-design for $\mathbb{C}^d$: unit vectors $\{x_k\}_{k \in [n]}$ with
weights $w_k \ge 0$, $\sum_k w_k = 1$, and
$\sum_k w_k (x_k^{\otimes t})(x_k^{\otimes t})^* = \binom{d+t-1}{t}^{-1} \Pi_d^{(t)}$. -/
@[expose] def IsWeightedComplexProjectiveTDesign {d n : ℕ} (x : Fin n → CSpace d) (w : Fin n → ℝ)
    (t : ℕ) : Prop :=
  (∀ k, ‖x k‖ = 1) ∧ (∀ k, 0 ≤ w k) ∧ (∑ k : Fin n, w k = 1) ∧
    ∑ k : Fin n, (w k : ℂ) • rankOneProj (tensorPower (x k) t) =
      (((Nat.choose (d + t - 1) t : ℂ)⁻¹) • symProjComplex d t)

theorem isWeightedComplexProjectiveTDesign_def {d n : ℕ} (x : Fin n → CSpace d)
    (w : Fin n → ℝ) (t : ℕ) :
    IsWeightedComplexProjectiveTDesign x w t =
      ((∀ k, ‖x k‖ = 1) ∧ (∀ k, 0 ≤ w k) ∧ (∑ k : Fin n, w k = 1) ∧
        ∑ k : Fin n, (w k : ℂ) • rankOneProj (tensorPower (x k) t) =
          (((Nat.choose (d + t - 1) t : ℂ)⁻¹) • symProjComplex d t)) := by rfl

theorem isWeightedComplexProjectiveTDesign_iff {d n : ℕ} (x : Fin n → CSpace d)
    (w : Fin n → ℝ) (t : ℕ) :
    IsWeightedComplexProjectiveTDesign x w t ↔
      (∀ k, ‖x k‖ = 1) ∧ (∀ k, 0 ≤ w k) ∧ (∑ k : Fin n, w k = 1) ∧
        ∑ k : Fin n, (w k : ℂ) • rankOneProj (tensorPower (x k) t) =
          (((Nat.choose (d + t - 1) t : ℂ)⁻¹) • symProjComplex d t) := by rfl

/-- Every unweighted projective $t$-design is a weighted projective $t$-design with uniform weights
$w_k = 1/n$. -/
theorem IsComplexProjectiveTDesign.toWeighted {d n : ℕ} {x : Fin n → CSpace d} {t : ℕ}
    (hx : IsComplexProjectiveTDesign x t) :
    IsWeightedComplexProjectiveTDesign x (fun _ ↦ (n : ℝ)⁻¹) t := by
  refine ⟨hx.2.1, fun _ ↦ by positivity, ?_, ?_⟩
  · have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx.1.ne'
    simp [Finset.sum_const, hn]
  · simpa [Finset.smul_sum] using hx.2.2

/-- Equiangular unit-vector family in $\mathbb{C}^d$: all vectors have norm $1$, and there exists
a common off-diagonal squared overlap $c < 1$ (equivalently distinct projective lines with constant
off-diagonal angle $|\langle x_k, x_\ell \rangle|^2 = c$ for $k \neq \ell$). -/
@[expose] def IsComplexEquiangularVectors {d n : ℕ} (x : Fin n → CSpace d) : Prop :=
  ∃ c : ℝ, c < 1 ∧ Projectivization.IsComplexEquiangularConfiguration d n c x

theorem isComplexEquiangularVectors_def {d n : ℕ} (x : Fin n → CSpace d) :
    IsComplexEquiangularVectors x =
      (∃ c : ℝ, c < 1 ∧ Projectivization.IsComplexEquiangularConfiguration d n c x) := by rfl

theorem isComplexEquiangularVectors_iff {d n : ℕ} (x : Fin n → CSpace d) :
    IsComplexEquiangularVectors x ↔
      ∃ c : ℝ, c < 1 ∧ Projectivization.IsComplexEquiangularConfiguration d n c x := by rfl

/-- Tight projective $2$-design for $\mathbb{C}^d$: a projective $2$-design of size $n = d^2$
(equivalently, equiangular projective $2$-design). -/
@[expose] def IsTightComplexProjectiveTwoDesign {d n : ℕ} (x : Fin n → CSpace d) : Prop :=
  IsComplexProjectiveTDesign x 2 ∧ n = d ^ 2

theorem isTightComplexProjectiveTwoDesign_def {d n : ℕ} (x : Fin n → CSpace d) :
    IsTightComplexProjectiveTwoDesign x = (IsComplexProjectiveTDesign x 2 ∧ n = d ^ 2) := by rfl

theorem isTightComplexProjectiveTwoDesign_iff {d n : ℕ} (x : Fin n → CSpace d) :
    IsTightComplexProjectiveTwoDesign x ↔ IsComplexProjectiveTDesign x 2 ∧ n = d ^ 2 := by rfl

end ComplexDesigns

/-! ### Entanglement Breaking Channels, Rank, Choi Matrices, and $\mathfrak{Z}_d$ -/

section EntanglementBreaking

/-- Rank-$1$ Kraus entanglement breaking decomposition of size $n$ for a complex-linear map
$\Phi \colon \mathbb{C}^{d \times d} \to \mathbb{C}^{m \times m}$:
$\Phi(X) = \sum_{k \in [n]} R_k X R_k^*$, $\sum_{k \in [n]} R_k^* R_k = I_d$, and
$\mathrm{rank}\, R_k = 1$ for every $k \in [n]$. -/
@[expose] def IsEntanglementBreakingDecomp {d m n : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ)
    (R : Fin n → Matrix (Fin m) (Fin d) ℂ) : Prop :=
  (∀ X, Φ X = ∑ k : Fin n, R k * X * (R k)ᴴ) ∧
    (∑ k : Fin n, (R k)ᴴ * R k = 1) ∧
    (∀ k : Fin n, (R k).rank = 1)

theorem isEntanglementBreakingDecomp_def {d m n : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ)
    (R : Fin n → Matrix (Fin m) (Fin d) ℂ) :
    IsEntanglementBreakingDecomp Φ R =
      ((∀ X, Φ X = ∑ k : Fin n, R k * X * (R k)ᴴ) ∧
        (∑ k : Fin n, (R k)ᴴ * R k = 1) ∧
        (∀ k : Fin n, (R k).rank = 1)) := by rfl

theorem isEntanglementBreakingDecomp_iff {d m n : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ)
    (R : Fin n → Matrix (Fin m) (Fin d) ℂ) :
    IsEntanglementBreakingDecomp Φ R ↔
      (∀ X, Φ X = ∑ k : Fin n, R k * X * (R k)ᴴ) ∧
        (∑ k : Fin n, (R k)ᴴ * R k = 1) ∧
        (∀ k : Fin n, (R k).rank = 1) := by rfl

/-- A linear map $\Phi \colon \mathbb{C}^{d \times d} \to \mathbb{C}^{m \times m}$ is
*entanglement breaking* if it admits an entanglement breaking decomposition of finite size `n`. -/
@[expose] def IsEntanglementBreaking {d m : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∃ n : ℕ, ∃ R : Fin n → Matrix (Fin m) (Fin d) ℂ, IsEntanglementBreakingDecomp Φ R

theorem isEntanglementBreaking_def {d m : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    IsEntanglementBreaking Φ =
      (∃ n : ℕ, ∃ R : Fin n → Matrix (Fin m) (Fin d) ℂ, IsEntanglementBreakingDecomp Φ R) := by
  rfl

theorem isEntanglementBreaking_iff {d m : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    IsEntanglementBreaking Φ ↔
      ∃ n : ℕ, ∃ R : Fin n → Matrix (Fin m) (Fin d) ℂ,
        IsEntanglementBreakingDecomp Φ R := by rfl

/-- Entanglement breaking rank $\mathrm{ebr}(\Phi)$: the least `n : ℕ` for which `Φ` admits
an entanglement breaking decomposition of size `n` (`0` if `Φ` is not entanglement breaking). -/
def ebr {d m : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) : ℕ :=
  sInf {n : ℕ | ∃ R : Fin n → Matrix (Fin m) (Fin d) ℂ, IsEntanglementBreakingDecomp Φ R}

theorem ebr_def {d m : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    ebr Φ = sInf
      {n : ℕ | ∃ R : Fin n → Matrix (Fin m) (Fin d) ℂ, IsEntanglementBreakingDecomp Φ R} := by rfl

theorem ebr_le_of_isEntanglementBreakingDecomp {d m n : ℕ}
    {Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ}
    {R : Fin n → Matrix (Fin m) (Fin d) ℂ} (hR : IsEntanglementBreakingDecomp Φ R) :
    ebr Φ ≤ n :=
  Nat.sInf_le ⟨R, hR⟩

theorem IsEntanglementBreaking.exists_decomp_ebr {d m : ℕ}
    {Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ}
    (hΦ : IsEntanglementBreaking Φ) :
    ∃ R : Fin (ebr Φ) → Matrix (Fin m) (Fin d) ℂ, IsEntanglementBreakingDecomp Φ R := by
  have hne : {n : ℕ | ∃ R : Fin n → Matrix (Fin m) (Fin d) ℂ,
      IsEntanglementBreakingDecomp Φ R}.Nonempty := hΦ
  exact Nat.sInf_mem hne

/-- The Choi matrix $C_\Phi \in M_{d \times m}(\mathbb{C})$ viewed as a block-flattened matrix
with `(i, a), (j, b)` entry $\Phi(e_i e_j^*)_{a,b}$, equal to
`CStarMatrix.blockNonUnitalStarAlgEquiv` applied to `CStarMatrix.choiMatrix`. -/
@[expose] def choiMatrix {d m : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ :=
  Matrix.of fun p q ↦ Φ (Matrix.single p.1 q.1 1) p.2 q.2

theorem choiMatrix_def {d m : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    choiMatrix Φ = Matrix.of fun p q ↦ Φ (Matrix.single p.1 q.1 1) p.2 q.2 := by rfl

@[simp, grind =]
theorem choiMatrix_apply {d m : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ)
    (p q : Fin d × Fin m) :
    choiMatrix Φ p q = Φ (Matrix.single p.1 q.1 1) p.2 q.2 := by rfl

/-- Bridge identifying `choiMatrix Φ` with `CStarMatrix.choiMatrix` under `CStarMatrix.ofMatrix` and
`CStarMatrix.blockNonUnitalStarAlgEquiv`. -/
theorem choiMatrix_eq_cstarChoi {d m : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    CStarMatrix.ofMatrix (choiMatrix Φ) =
      CStarMatrix.blockNonUnitalStarAlgEquiv
        (CStarMatrix.choiMatrix (A := CStarMatrix (Fin m) (Fin m) ℂ)
          { toFun := fun X ↦ CStarMatrix.ofMatrix (Φ (CStarMatrix.ofMatrix.symm X))
            map_add' := fun X Y ↦ by
              change CStarMatrix.ofMatrix (Φ (CStarMatrix.ofMatrix.symm X +
                CStarMatrix.ofMatrix.symm Y)) = _
              rw [map_add]; rfl
            map_smul' := fun c X ↦ by
              change CStarMatrix.ofMatrix (Φ (c • CStarMatrix.ofMatrix.symm X)) = _
              rw [map_smul]; rfl }) := by
  ext p q
  rw [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.choiMatrix_apply]
  rfl

/-- Matrix transposition operator $T(X) = X^\top$ on $\mathbb{C}^{d \times d}$. -/
def transposeOp (d : ℕ) : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun X := Xᵀ
  map_add' _ _ := Matrix.transpose_add _ _
  map_smul' _ _ := Matrix.transpose_smul _ _

theorem transposeOp_def (d : ℕ) (X : Matrix (Fin d) (Fin d) ℂ) :
    transposeOp d X = Xᵀ := by rfl

@[simp, grind =]
theorem transposeOp_apply (d : ℕ) (X : Matrix (Fin d) (Fin d) ℂ) :
    transposeOp d X = Xᵀ := by rfl

/-- Quantum depolarizing channel $\mathfrak{Z}_d(X) = \frac{1}{d + 1}(X + \mathrm{tr}(X) I_d)$
on $\mathbb{C}^{d \times d}$. -/
def depolarizingZ (d : ℕ) : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun X := (((d : ℂ) + 1)⁻¹) • (X + X.trace • (1 : Matrix (Fin d) (Fin d) ℂ))
  map_add' X Y := by
    simp only [Matrix.trace_add, add_smul]
    module
  map_smul' c X := by
    simp only [Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, mul_smul]
    module

theorem depolarizingZ_def (d : ℕ) (X : Matrix (Fin d) (Fin d) ℂ) :
    depolarizingZ d X = (((d : ℂ) + 1)⁻¹) • (X + X.trace • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  rfl

@[simp, grind =]
theorem depolarizingZ_apply (d : ℕ) (X : Matrix (Fin d) (Fin d) ℂ) :
    depolarizingZ d X = (((d : ℂ) + 1)⁻¹) • (X + X.trace • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  rfl

end EntanglementBreaking

end Papers.arxiv_2101_11756
