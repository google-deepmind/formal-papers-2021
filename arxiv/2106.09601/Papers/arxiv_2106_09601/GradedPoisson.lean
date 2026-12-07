module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Boffo, P. Schupp, "A gravitational
   action with stringy $Q$ and $R$ fluxes via deformed differential graded Poisson algebras",
   arXiv:2106.09601 (v1), https://arxiv.org/abs/2106.09601, DOI:
   https://doi.org/10.1007/JHEP12(2021)143. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.SuperPoisson
public import Papers.arxiv_2106_09601.CoordinateFluxes
public import Papers.arxiv_2106_09601.Defs

import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading

/-!
# Canonical Differential Graded Poisson Algebra on `T*[2]T[1]M`

This module formalizes the canonical differential graded Poisson algebra of Section 2.1 of
`arXiv:2106.09601v1` (E. Boffo and P. Schupp) under standard Lean axioms:

1. **Fiber Grassmann super-Poisson bracket**: `oddCoord`, `oddFiberBracket`, and
   `isSuperPoissonBracket_oddFiberBracket` proving `IsSuperPoissonBracket` for any symmetric fiber
   metric matrix `Gmat`, together with canonical Darboux brackets `{χ_i, θ^j} = δ_i^j`.
2. **Degree-2 generators and `𝔬(d, d)` rotations**: `momentumFuncBracket`, `quadraticOddElement`,
   `IsOddLieAlgebra`, embeddings of 2-forms and bivectors into `𝔬(d, d)`, and the infinitesimal
   rotation formula `oddFiberBracket_quadraticOddElement_oddCoord`.
3. **Homological vector field and flat-background fluxes**: `superPoisson_double_odd_right`,
   nilpotency `homologicalVectorField_sq_eq_zero` from `{Θ, Θ} = 0`, general flat-space fluxes
   `fFluxGeneral`, `qFluxGeneral`, `rFluxGeneral`, canonical dual anchor `canonicalDualAnchor`,
   3-form embedding `canonicalHFluxTensor`, and isotropy `canonicalDualAnchor_isotropic`.

## Main declarations

- `Papers.arxiv_2106_09601.oddCoord`, `Papers.arxiv_2106_09601.oddFiberBracket`,
  `Papers.arxiv_2106_09601.isSuperPoissonBracket_oddFiberBracket`.
- `Papers.arxiv_2106_09601.momentumFuncBracket`,
  `Papers.arxiv_2106_09601.quadraticOddElement`,
  `Papers.arxiv_2106_09601.IsOddLieAlgebra`.
- `Papers.arxiv_2106_09601.homologicalVectorField_sq_eq_zero`,
  `Papers.arxiv_2106_09601.fFluxGeneral`, `Papers.arxiv_2106_09601.qFluxGeneral`,
  `Papers.arxiv_2106_09601.rFluxGeneral`, `Papers.arxiv_2106_09601.canonicalDualAnchor`,
  `Papers.arxiv_2106_09601.canonicalHFluxTensor`.

## Source correspondence

- `gradedPA_non-geom-fluxes2.tex` (`arXiv:2106.09601v1`):
  Section 2.1 (lines 75–150, Eq. (2.7)).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_09601

open Matrix PaperLib.Superalgebra Superalgebra TauCeti
open scoped Matrix

namespace ExteriorAlgebra
/-- Compatibility alias for `PaperLib.ExteriorAlgebra.rightOddDeriv`. -/
abbrev paperRightDeriv {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (φ : Module.Dual R M) :
    _root_.ExteriorAlgebra R M →ₗ[R] _root_.ExteriorAlgebra R M :=
  PaperLib.ExteriorAlgebra.rightOddDeriv φ
end ExteriorAlgebra

/-! ### 1. Bilinear super-Poisson bracket on `ExteriorAlgebra` -/

section ExteriorBilinearAux

variable {R ι M : Type*} [CommRing R] [Fintype ι] [AddCommGroup M] [Module R M]

private lemma units_smul_mul_left {A : Type*} [Ring A] (u : ℤˣ) (a b : A) :
    (u • a) * b = u • (a * b) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma mul_units_smul_right {A : Type*} [Ring A] (u : ℤˣ) (a b : A) :
    a * (u • b) = u • (a * b) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma contractLeft_ι_ext (φ : Module.Dual R M) (m : M) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ (ExteriorAlgebra.ι R m) =
      algebraMap R (ExteriorAlgebra R M) (φ m) :=
  CliffordAlgebra.contractLeft_ι (0 : QuadraticForm R M) φ m

private def extBilinearBracket (φ : ι → Module.Dual R M) (Gfun : ι → ι → R) :
    ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
  LinearMap.mk₂ R
    (fun a b ↦ -∑ α : ι, ∑ β : ι, Gfun α β •
      (ExteriorAlgebra.paperRightDeriv (φ α) a *
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (φ β) b))
    (fun a₁ a₂ b ↦ by simp only [map_add, add_mul, smul_add, Finset.sum_add_distrib]; abel)
    (fun r a b ↦ by
      simp only [map_smul, Algebra.smul_mul_assoc, smul_comm _ r, ← Finset.smul_sum, smul_neg])
    (fun a b₁ b₂ ↦ by simp only [map_add, mul_add, smul_add, Finset.sum_add_distrib]; abel)
    (fun r a b ↦ by
      simp only [map_smul, Algebra.mul_smul_comm, smul_comm _ r, ← Finset.smul_sum, smul_neg])

private lemma extBilinearBracket_apply (φ : ι → Module.Dual R M) (Gfun : ι → ι → R)
    (a b : ExteriorAlgebra R M) :
    extBilinearBracket φ Gfun a b = -∑ α : ι, ∑ β : ι, Gfun α β •
      (ExteriorAlgebra.paperRightDeriv (φ α) a *
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (φ β) b) := rfl

private lemma zmod2_add_one_cancel (p q : ZMod 2) : (p + 1) + (q + 1) = p + q := by
  rcases eq_zero_or_eq_one p with rfl | rfl <;> rcases eq_zero_or_eq_one q with rfl | rfl <;> decide

private lemma extBilinearBracket_mem (φ : ι → Module.Dual R M) (Gfun : ι → ι → R)
    {p q : ZMod 2} {a b : ExteriorAlgebra R M}
    (ha : a ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) p)
    (hb : b ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) q) :
    extBilinearBracket φ Gfun a b ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) (p + q) := by
  rw [extBilinearBracket_apply, ← zmod2_add_one_cancel p q]
  refine neg_mem (Submodule.sum_mem _ fun α _ ↦ Submodule.sum_mem _ fun β _ ↦
    Submodule.smul_mem _ _ ?_)
  have h1 := PaperLib.ExteriorAlgebra.rightOddDeriv_mem_evenOdd (φ α) ha
  have h2 : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (φ β) b ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm R M) (q + 1) := by
    simpa [add_comm] using CliffordAlgebra.contractLeft_mem_evenOdd (φ β) hb
  exact SetLike.mul_mem_graded h1 h2

private lemma extBilinearBracket_skew (φ : ι → Module.Dual R M) {Gfun : ι → ι → R}
    (hG : ∀ α β, Gfun α β = Gfun β α) {p q : ZMod 2} {a b : ExteriorAlgebra R M}
    (ha : a ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) p)
    (hb : b ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) q) :
    extBilinearBracket φ Gfun a b = -(koszulSign p q • extBilinearBracket φ Gfun b a) := by
  have hs : koszulSign 1 p * koszulSign 1 q * koszulSign (p + 1) (q + 1) = -koszulSign p q := by
    rcases eq_zero_or_eq_one p with rfl | rfl <;>
      rcases eq_zero_or_eq_one q with rfl | rfl <;> decide
  rw [extBilinearBracket_apply, extBilinearBracket_apply, smul_neg, neg_neg]
  conv_lhs => rw [← Finset.sum_neg_distrib]
  conv_rhs => rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.sum_neg_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hLa : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (φ α) a ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm R M) (p + 1) := by
    simpa [add_comm] using CliffordAlgebra.contractLeft_mem_evenOdd (φ α) ha
  have hcomm := IsSuperCommutative.mul_comm_koszul hLa
    (PaperLib.ExteriorAlgebra.rightOddDeriv_mem_evenOdd (φ β) hb)
  rw [PaperLib.ExteriorAlgebra.rightOddDeriv_eq_koszul_contractLeft (φ α) ha,
    PaperLib.ExteriorAlgebra.contractLeft_eq_koszul_rightOddDeriv (φ β) hb, hG α β,
    units_smul_mul_left, mul_units_smul_right, hcomm, smul_smul, smul_smul, hs, Units.neg_smul,
    smul_neg, neg_neg, smul_comm (Gfun β α) (koszulSign p q)]

private lemma extBilinearBracket_leibniz (φ : ι → Module.Dual R M) (Gfun : ι → ι → R)
    {p q : ZMod 2} {a b : ExteriorAlgebra R M}
    (ha : a ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) p)
    (hb : b ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) q) (c : ExteriorAlgebra R M) :
    extBilinearBracket φ Gfun a (b * c) =
      extBilinearBracket φ Gfun a b * c + koszulSign p q • (b * extBilinearBracket φ Gfun a c) := by
  have hinv : CliffordAlgebra.involute (Q := (0 : QuadraticForm R M)) b = koszulSign 1 q • b := by
    rw [← Superalgebra.parityInvolutionAlgEquiv_exteriorAlgebra_apply,
      Superalgebra.parityInvolutionAlgEquiv_apply, ← Superalgebra.parityTwist_one,
      Superalgebra.parityTwist_apply_of_mem _ 1 hb, koszulSign_comm]
  have hs : koszulSign 1 q * koszulSign (p + 1) q = koszulSign p q := by
    rcases eq_zero_or_eq_one p with rfl | rfl <;>
      rcases eq_zero_or_eq_one q with rfl | rfl <;> decide
  rw [extBilinearBracket_apply, extBilinearBracket_apply, extBilinearBracket_apply,
    neg_mul, mul_neg, smul_neg, ← neg_add, neg_inj, Finset.sum_mul, Finset.mul_sum,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hcomm := IsSuperCommutative.mul_comm_koszul
    (PaperLib.ExteriorAlgebra.rightOddDeriv_mem_evenOdd (φ α) ha) hb
  rw [CliffordAlgebra.contractLeft_mul, hinv, mul_add, smul_mul_assoc, mul_units_smul_right,
    ← mul_assoc _ b, hcomm, units_smul_mul_left, mul_assoc b, smul_smul, hs,
    smul_add, smul_comm (Gfun α β) (koszulSign p q), Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, ← mul_assoc _ _ c]

private lemma eq_of_isSuperderivation_ext {s : ZMod 2}
    {D₁ D₂ : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M}
    (hD₁ : IsSuperderivation (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) s D₁)
    (hD₂ : IsSuperderivation (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) s D₂)
    (hι : ∀ m : M, D₁ (ExteriorAlgebra.ι R m) = D₂ (ExteriorAlgebra.ι R m)) : D₁ = D₂ := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [hD₁.map_algebraMap, hD₂.map_algebraMap]
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]
  | ι_mul x m ih =>
    change D₁ (ExteriorAlgebra.ι R m * x) = D₂ (ExteriorAlgebra.ι R m * x)
    rw [hD₁.leibniz (CliffordAlgebra.ι_mem_evenOdd_one _ m) x,
      hD₂.leibniz (CliffordAlgebra.ι_mem_evenOdd_one _ m) x, hι m, ih]

private lemma extBilinearBracket_ι_right (φ : ι → Module.Dual R M) (Gfun : ι → ι → R)
    (a : ExteriorAlgebra R M) (m : M) :
    extBilinearBracket φ Gfun a (ExteriorAlgebra.ι R m) =
      -∑ α : ι, (∑ β : ι, Gfun α β * φ β m) • ExteriorAlgebra.paperRightDeriv (φ α) a := by
  rw [extBilinearBracket_apply]
  congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [contractLeft_ι_ext, ← Algebra.commutes, ← Algebra.smul_def, smul_smul]

private lemma isSuperPoissonBracket_extBilinearBracket (φ : ι → Module.Dual R M)
    {Gfun : ι → ι → R} (hG : ∀ α β, Gfun α β = Gfun β α) :
    IsSuperPoissonBracket (CliffordAlgebra.evenOdd (0 : QuadraticForm R M))
      (extBilinearBracket φ Gfun) := by
  have hder : ∀ {s : ZMod 2} {x : ExteriorAlgebra R M},
      x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) s →
      IsSuperderivation (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) s
        (extBilinearBracket φ Gfun x) := fun {s x} hx ↦
    isSuperderivation_iff.mpr ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun q b hb ↦ by
      rw [add_comm q s]; exact extBilinearBracket_mem φ Gfun hx hb,
      fun q b hb c ↦ extBilinearBracket_leibniz φ Gfun hx hb c⟩
  have hadj : ∀ {p q : ZMod 2} {a b : ExteriorAlgebra R M},
      a ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) p →
      b ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) q →
      ∀ c, extBilinearBracket φ Gfun a (extBilinearBracket φ Gfun b c) -
          koszulSign p q • extBilinearBracket φ Gfun b (extBilinearBracket φ Gfun a c) =
        extBilinearBracket φ Gfun (extBilinearBracket φ Gfun a b) c := fun {p q a b} ha hb c ↦ by
    refine LinearMap.congr_fun (eq_of_isSuperderivation_ext
      ((hder ha).supercommutator (hder hb))
      (hder (extBilinearBracket_mem φ Gfun ha hb)) fun m ↦ ?_) c
    have hRHS : ∀ γ : ι, ExteriorAlgebra.paperRightDeriv (φ γ) (extBilinearBracket φ Gfun a b) =
        extBilinearBracket φ Gfun a (ExteriorAlgebra.paperRightDeriv (φ γ) b) -
          koszulSign p q •
            extBilinearBracket φ Gfun b (ExteriorAlgebra.paperRightDeriv (φ γ) a) := by
      intro γ
      have hs : koszulSign 1 (q + 1) * koszulSign 1 (p + 1) * koszulSign 1 q *
          koszulSign p (q + 1) = koszulSign p q := by
        rcases eq_zero_or_eq_one p with rfl | rfl <;>
          rcases eq_zero_or_eq_one q with rfl | rfl <;> decide
      rw [extBilinearBracket_apply, extBilinearBracket_apply, extBilinearBracket_apply,
        map_neg, sub_eq_add_neg, smul_neg, neg_neg, map_sum, ← Finset.sum_neg_distrib]
      conv_rhs =>
        rw [← Finset.sum_neg_distrib]; arg 2; simp only [Finset.smul_sum]; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [map_sum, ← Finset.sum_neg_distrib]
      conv_rhs => rw [← Finset.sum_neg_distrib]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [LinearMap.map_smul]
      have hLb : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (φ β) b ∈
          CliffordAlgebra.evenOdd (0 : QuadraticForm R M) (q + 1) := by
        simpa [add_comm] using CliffordAlgebra.contractLeft_mem_evenOdd (φ β) hb
      have hRa := PaperLib.ExteriorAlgebra.rightOddDeriv_mem_evenOdd (φ γ) ha
      have hRγa : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (φ α)
          (ExteriorAlgebra.paperRightDeriv (φ γ) a) ∈
          CliffordAlgebra.evenOdd (0 : QuadraticForm R M) p := by
        have hmem := CliffordAlgebra.contractLeft_mem_evenOdd (φ α) hRa
        rwa [show (p + 1) + 1 = p by rcases eq_zero_or_eq_one p with rfl | rfl <;> decide] at hmem
      have hcomm := IsSuperCommutative.mul_comm_koszul hRγa
        (PaperLib.ExteriorAlgebra.rightOddDeriv_mem_evenOdd (φ β) hb)
      rw [PaperLib.ExteriorAlgebra.rightOddDeriv_mul _ _ hLb,
        PaperLib.ExteriorAlgebra.rightOddDeriv_contractLeft_comm, smul_add, neg_add]
      congr 1
      rw [PaperLib.ExteriorAlgebra.rightOddDeriv_comm (φ γ) (φ α) a,
        PaperLib.ExteriorAlgebra.rightOddDeriv_eq_koszul_contractLeft (φ α) hRa,
        PaperLib.ExteriorAlgebra.contractLeft_eq_koszul_rightOddDeriv (φ β) hb, hG α β,
        neg_mul, smul_neg, smul_neg, neg_neg, units_smul_mul_left, mul_units_smul_right,
        hcomm, smul_smul, smul_smul, smul_smul, hs, smul_comm (Gfun β α) (koszulSign p q)]
    simp only [supercommutator_linearMap_apply, extBilinearBracket_ι_right, map_neg, map_sum,
      LinearMap.map_smul, hRHS, smul_sub, smul_neg, Finset.sum_sub_distrib, sub_neg_eq_add]
    simp only [Finset.smul_sum, smul_comm (koszulSign p q)]
    abel
  rw [isSuperPoissonBracket_iff]
  refine ⟨fun _ _ _ _ ha hb ↦ extBilinearBracket_mem φ Gfun ha hb,
    fun _ _ _ _ ha hb ↦ extBilinearBracket_skew φ hG ha hb,
    fun _ _ _ _ ha hb c ↦ extBilinearBracket_leibniz φ Gfun ha hb c,
    fun p q r a b c ha hb hc ↦ ?_⟩
  have hmap_u : ∀ (u : ℤˣ) (x y : ExteriorAlgebra R M),
      extBilinearBracket φ Gfun x (u • y) = u • extBilinearBracket φ Gfun x y := by
    intro u x y; rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have h := hadj ha hb c
  rw [extBilinearBracket_skew φ hG ha (extBilinearBracket_mem φ Gfun hb hc),
    extBilinearBracket_skew φ hG ha hc] at h
  simp only [map_neg, hmap_u, smul_neg, sub_neg_eq_add] at h
  rw [extBilinearBracket_skew φ hG hb (extBilinearBracket_mem φ Gfun hc ha)] at h
  have h' := congrArg (koszulSign p r • ·) h
  simp only [smul_add, smul_neg, smul_smul] at h'
  have h1 : koszulSign p r * (koszulSign p q * (koszulSign p r * koszulSign q (r + p))) =
      koszulSign r q := by
    rcases eq_zero_or_eq_one p with rfl | rfl <;>
      rcases eq_zero_or_eq_one q with rfl | rfl <;>
      rcases eq_zero_or_eq_one r with rfl | rfl <;> decide
  have h2 : koszulSign p r * koszulSign p (q + r) = koszulSign q p := by
    rcases eq_zero_or_eq_one p with rfl | rfl <;>
      rcases eq_zero_or_eq_one q with rfl | rfl <;>
      rcases eq_zero_or_eq_one r with rfl | rfl <;> decide
  rw [h1, h2] at h'
  rw [← h', add_assoc, add_left_comm, add_comm]
  abel

private lemma extBilinearBracket_quad_coord [DecidableEq ι]
    {M' : Type*} [AddCommGroup M'] [Module ℝ M']
    (φ : ι → Module.Dual ℝ M') (e : ι → M') (hdual : ∀ α β, φ α (e β) = if α = β then 1 else 0)
    {Gfun N : ι → ι → ℝ} (hN : ∀ α β, N β α = -N α β) (γ : ι) :
    extBilinearBracket φ Gfun
      ((2⁻¹ : ℝ) • ∑ α : ι, ∑ β : ι,
        N α β • (ExteriorAlgebra.ι ℝ (e α) * ExteriorAlgebra.ι ℝ (e β)))
      (ExteriorAlgebra.ι ℝ (e γ)) =
      ∑ β : ι, (∑ μ : ι, N β μ * Gfun μ γ) • ExteriorAlgebra.ι ℝ (e β) := by
  rw [extBilinearBracket_ι_right]
  have hGγ : ∀ μ : ι, (∑ ν : ι, Gfun μ ν * φ ν (e γ)) = Gfun μ γ := fun μ ↦ by simp [hdual]
  have hsumN : ∀ μ : ι, (2⁻¹ : ℝ) • ExteriorAlgebra.paperRightDeriv (φ μ)
      (∑ α : ι, ∑ β : ι, N α β • (ExteriorAlgebra.ι ℝ (e α) * ExteriorAlgebra.ι ℝ (e β))) =
      ∑ β : ι, N μ β • ExteriorAlgebra.ι ℝ (e β) := fun μ ↦ by
    have hterm : ∀ α β : ι, N α β • ExteriorAlgebra.paperRightDeriv (φ μ)
        (ExteriorAlgebra.ι ℝ (e α) * ExteriorAlgebra.ι ℝ (e β)) =
        (if μ = α then N α β • ExteriorAlgebra.ι ℝ (e β) else 0) -
        (if μ = β then N α β • ExteriorAlgebra.ι ℝ (e α) else 0) := fun α β ↦ by
      have hι : CliffordAlgebra.ι (0 : QuadraticForm ℝ M') (e β) = ExteriorAlgebra.ι ℝ (e β) := rfl
      rw [PaperLib.ExteriorAlgebra.rightOddDeriv_mul _ _
          (CliffordAlgebra.ι_mem_evenOdd_one _ (e β)),
        PaperLib.ExteriorAlgebra.rightOddDeriv_ι,
        PaperLib.ExteriorAlgebra.rightOddDeriv_ι, hdual μ β,
        hdual μ α, koszulSign_one_one, Units.neg_smul, one_smul, hι,
        mul_neg, neg_mul, neg_neg, ← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def]
      by_cases hμα : μ = α <;> by_cases hμβ : μ = β <;>
        simp [hμα, hμβ, sub_eq_add_neg, add_comm]
    simp only [map_sum, LinearMap.map_smul, hterm, Finset.sum_sub_distrib]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hskew : (∑ α : ι, N α μ • ExteriorAlgebra.ι ℝ (e α)) =
        -∑ β : ι, N μ β • ExteriorAlgebra.ι ℝ (e β) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun β _ ↦ by rw [hN μ β, neg_smul]
    rw [hskew, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
  simp_rw [hGγ, LinearMap.map_smul, hsumN, Finset.smul_sum]
  simp_rw [← Finset.sum_neg_distrib]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp_rw [smul_smul, ← neg_smul, ← Finset.sum_smul]
  congr 1; refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [hN β μ]; ring

end ExteriorBilinearAux

/-! ### 2. Canonical `(T*[2]T[1]M, ω, Q)` Darboux brackets and fluxes (§2.1) -/

section CanonicalGradedPoisson

private def coordProj (ι R : Type*) [Semiring R] : ι → Module.Dual R (ι → R) :=
  fun i ↦ LinearMap.proj i

/-- Basis degree-1 Grassmann generator `ξ_α` in `ExteriorAlgebra ℝ (Fin d ⊕ Fin d → ℝ)`, with
`Sum.inl i` representing `χ_i` and `Sum.inr i` representing `θ^i`. -/
def oddCoord {d : ℕ} (α : Fin d ⊕ Fin d) : ExteriorAlgebra ℝ (Fin d ⊕ Fin d → ℝ) :=
  ExteriorAlgebra.ι ℝ (Pi.single α 1)

/-- Definitional unfolding of `oddCoord`. -/
theorem oddCoord_def {d : ℕ} (α : Fin d ⊕ Fin d) :
    oddCoord α = ExteriorAlgebra.ι ℝ (Pi.single α 1) := by rfl

/-- Every basis coordinate `oddCoord α` has odd `ZMod 2`-parity `1`. -/
theorem oddCoord_mem_one {d : ℕ} (α : Fin d ⊕ Fin d) :
    oddCoord α ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ (Fin d ⊕ Fin d → ℝ)) 1 :=
  CliffordAlgebra.ι_mem_evenOdd_one _ _

/-- Symmetric-bilinear-form degree-`-2` Grassmann Poisson bracket on the fiber exterior algebra
`ExteriorAlgebra ℝ (Fin d ⊕ Fin d → ℝ)`, built from right and left odd derivatives. -/
def oddFiberBracket {d : ℕ} (Gmat : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) :
    ExteriorAlgebra ℝ (Fin d ⊕ Fin d → ℝ) →ₗ[ℝ]
      ExteriorAlgebra ℝ (Fin d ⊕ Fin d → ℝ) →ₗ[ℝ]
        ExteriorAlgebra ℝ (Fin d ⊕ Fin d → ℝ) :=
  extBilinearBracket (coordProj (Fin d ⊕ Fin d) ℝ) (fun α β ↦ Gmat α β)

private lemma oddFiberBracket_eq_ext {d : ℕ}
    (Gmat : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) :
    oddFiberBracket Gmat =
      extBilinearBracket (coordProj (Fin d ⊕ Fin d) ℝ) (fun α β ↦ Gmat α β) := rfl

/-- Definitional unfolding of `oddFiberBracket`. -/
theorem oddFiberBracket_def {d : ℕ} (Gmat : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) :
    oddFiberBracket Gmat =
      LinearMap.mk₂ ℝ
        (fun a b ↦ -∑ α : Fin d ⊕ Fin d, ∑ β : Fin d ⊕ Fin d, Gmat α β •
          (ExteriorAlgebra.paperRightDeriv (LinearMap.proj α) a *
            CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (Fin d ⊕ Fin d → ℝ)))
              (LinearMap.proj β) b))
        (fun a₁ a₂ b ↦ by simp only [map_add, add_mul, smul_add, Finset.sum_add_distrib]; abel)
        (fun r a b ↦ by
          simp only [map_smul, Algebra.smul_mul_assoc, smul_comm _ r, ← Finset.smul_sum, smul_neg])
        (fun a b₁ b₂ ↦ by simp only [map_add, mul_add, smul_add, Finset.sum_add_distrib]; abel)
        (fun r a b ↦ by
          simp only [map_smul, Algebra.mul_smul_comm, smul_comm _ r, ← Finset.smul_sum,
            smul_neg]) := by rfl

/-- Pointwise evaluation of `oddFiberBracket Gmat a b`. -/
theorem oddFiberBracket_apply {d : ℕ} (Gmat : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (a b : ExteriorAlgebra ℝ (Fin d ⊕ Fin d → ℝ)) :
    oddFiberBracket Gmat a b =
      -∑ α : Fin d ⊕ Fin d, ∑ β : Fin d ⊕ Fin d, Gmat α β •
        (ExteriorAlgebra.paperRightDeriv (LinearMap.proj α) a *
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (Fin d ⊕ Fin d → ℝ)))
            (LinearMap.proj β) b) := by rfl

/-- For any symmetric matrix `Gmat`, `oddFiberBracket Gmat` is a `ZMod 2`-graded super-Poisson
bracket on `ExteriorAlgebra ℝ (Fin d ⊕ Fin d → ℝ)`. -/
theorem isSuperPoissonBracket_oddFiberBracket {d : ℕ}
    {Gmat : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hG : Gmat.IsSymm) :
    IsSuperPoissonBracket
      (CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ (Fin d ⊕ Fin d → ℝ)))
      (oddFiberBracket Gmat) := by
  rw [oddFiberBracket_eq_ext]
  exact isSuperPoissonBracket_extBilinearBracket (coordProj (Fin d ⊕ Fin d) ℝ)
    (fun α β ↦ (hG.apply α β).symm)

/-- On linear vectors `u, v : Fin d ⊕ Fin d → ℝ`, `oddFiberBracket Gmat` evaluates to the scalar
bilinear pairing `u ⬝ᵥ (Gmat *ᵥ v)`. -/
theorem oddFiberBracket_ι {d : ℕ} (Gmat : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (u v : Fin d ⊕ Fin d → ℝ) :
    oddFiberBracket Gmat (ExteriorAlgebra.ι ℝ u) (ExteriorAlgebra.ι ℝ v) =
      algebraMap ℝ _ (u ⬝ᵥ (Gmat *ᵥ v)) := by
  rw [oddFiberBracket_apply, dotProduct, map_sum, ← neg_inj, neg_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [mulVec, dotProduct, Finset.mul_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [PaperLib.ExteriorAlgebra.rightOddDeriv_ι, contractLeft_ι_ext, LinearMap.proj_apply,
    LinearMap.proj_apply, neg_mul, smul_neg, ← map_mul, Algebra.smul_def, ← map_mul]
  congr 2; ring

/-- On basis coordinates `oddCoord α` and `oddCoord β`, `oddFiberBracket Gmat` returns
`Gmat α β`. -/
@[simp]
theorem oddFiberBracket_oddCoord {d : ℕ} (Gmat : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (α β : Fin d ⊕ Fin d) :
    oddFiberBracket Gmat (oddCoord α) (oddCoord β) = algebraMap ℝ _ (Gmat α β) := by
  rw [oddCoord_def, oddCoord_def, oddFiberBracket_ι, Matrix.mulVec_single, MulOpposite.op_one,
    one_smul]
  simp [dotProduct, Pi.single_apply]

/-- Canonical Grassmann Darboux bracket `{χ_i, θ^j} = δ_i^j`. -/
theorem canonicalOddBracket_chi_theta {d : ℕ} (i j : Fin d) :
    oddFiberBracket (splitPairingMatrix d) (oddCoord (Sum.inl i)) (oddCoord (Sum.inr j)) =
      algebraMap ℝ _ ((1 : Matrix (Fin d) (Fin d) ℝ) i j) := by
  rw [oddFiberBracket_oddCoord, splitPairingMatrix_inl_inr]

/-- Symmetric canonical Grassmann Darboux bracket `{θ^j, χ_i} = δ_i^j`. -/
theorem canonicalOddBracket_theta_chi {d : ℕ} (i j : Fin d) :
    oddFiberBracket (splitPairingMatrix d) (oddCoord (Sum.inr j)) (oddCoord (Sum.inl i)) =
      algebraMap ℝ _ ((1 : Matrix (Fin d) (Fin d) ℝ) i j) := by
  rw [oddFiberBracket_oddCoord, splitPairingMatrix_inr_inl]
  congr 1; simp [Matrix.one_apply, eq_comm]

/-- Vanishing canonical Grassmann bracket `{χ_i, χ_j} = 0`. -/
theorem canonicalOddBracket_chi_chi {d : ℕ} (i j : Fin d) :
    oddFiberBracket (splitPairingMatrix d) (oddCoord (Sum.inl i)) (oddCoord (Sum.inl j)) = 0 := by
  rw [oddFiberBracket_oddCoord, splitPairingMatrix_inl_inl, map_zero]

/-- Vanishing canonical Grassmann bracket `{θ^i, θ^j} = 0`. -/
theorem canonicalOddBracket_theta_theta {d : ℕ} (i j : Fin d) :
    oddFiberBracket (splitPairingMatrix d) (oddCoord (Sum.inr i)) (oddCoord (Sum.inr j)) = 0 := by
  rw [oddFiberBracket_oddCoord, splitPairingMatrix_inr_inr, map_zero]

/-- Canonical Grassmann bracket `{U(x), V(x)} = η(U(x), V(x))` on linear fiber sections. -/
theorem canonicalOddBracket_sections {d : ℕ}
    (U V : EuclideanSpace ℝ (Fin d) → Fin d ⊕ Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    oddFiberBracket (splitPairingMatrix d) (ExteriorAlgebra.ι ℝ (U x))
      (ExteriorAlgebra.ι ℝ (V x)) =
      algebraMap ℝ _ (U x ⬝ᵥ (splitPairingMatrix d *ᵥ V x)) :=
  oddFiberBracket_ι (splitPairingMatrix d) (U x) (V x)

/-- Base Poisson bracket `{υ(x), f(x)} = ∑_i υ^i(x) ∂_i f(x)` of a momentum-linear function with a
base function. -/
def momentumFuncBracket {d : ℕ} (υ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, υ x i * coordDeriv i f x

/-- Definitional unfolding of `momentumFuncBracket`. -/
theorem momentumFuncBracket_def {d : ℕ} (υ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    momentumFuncBracket υ f x = ∑ i : Fin d, υ x i * coordDeriv i f x := by rfl

/-- Canonical momentum–coordinate Darboux bracket `{p_j, x^i} = δ_j^i`. -/
@[simp]
theorem momentumFuncBracket_coord {d : ℕ} (j i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    momentumFuncBracket (fun _ ↦ Pi.single j 1) (fun y ↦ y i) x =
      (1 : Matrix (Fin d) (Fin d) ℝ) j i := by
  simp [momentumFuncBracket, coordDeriv_coord, Pi.single_apply, Matrix.one_apply, eq_comm]

/-- Quadratic element `1/2 ∑_{α,β} N^{αβ} ξ_α ξ_β` in `ExteriorAlgebra ℝ (Fin d ⊕ Fin d → ℝ)`. -/
def quadraticOddElement {d : ℕ} (N : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) :
    ExteriorAlgebra ℝ (Fin d ⊕ Fin d → ℝ) :=
  (2⁻¹ : ℝ) • ∑ α : Fin d ⊕ Fin d, ∑ β : Fin d ⊕ Fin d, N α β • (oddCoord α * oddCoord β)

/-- Definitional unfolding of `quadraticOddElement`. -/
theorem quadraticOddElement_def {d : ℕ} (N : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) :
    quadraticOddElement N =
      (2⁻¹ : ℝ) • ∑ α : Fin d ⊕ Fin d, ∑ β : Fin d ⊕ Fin d, N α β • (oddCoord α * oddCoord β) := by
  rfl

/-- Infinitesimal `𝔬(d, d)` Lie-algebra condition `M η + η Mᵀ = 0` wrt `splitPairingMatrix d`. -/
def IsOddLieAlgebra {d : ℕ} (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) : Prop :=
  M * splitPairingMatrix d + splitPairingMatrix d * Mᵀ = 0

/-- Definitional unfolding of `IsOddLieAlgebra`. -/
theorem isOddLieAlgebra_def {d : ℕ} (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) :
    IsOddLieAlgebra M = (M * splitPairingMatrix d + splitPairingMatrix d * Mᵀ = 0) := by rfl

/-- Characterization of `IsOddLieAlgebra M` via `splitPairingMatrix d`. -/
@[simp]
theorem isOddLieAlgebra_iff {d : ℕ} (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) :
    IsOddLieAlgebra M ↔ M * splitPairingMatrix d + splitPairingMatrix d * Mᵀ = 0 := by rfl

/-- Raising/lowering an index with `splitPairingMatrix d` identifies skew-symmetric 2-tensors
`N^{αβ}` (`Nᵀ = -N`) with `𝔬(d, d)` endomorphisms `N * splitPairingMatrix d`. -/
theorem isOddLieAlgebra_mul_splitPairing_iff {d : ℕ}
    (N : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) :
    IsOddLieAlgebra (N * splitPairingMatrix d) ↔ Nᵀ = -N := by
  rw [isOddLieAlgebra_iff, transpose_mul, splitPairingMatrix_transpose, mul_assoc,
    splitPairingMatrix_mul_self, mul_one, ← mul_assoc (splitPairingMatrix d),
    splitPairingMatrix_mul_self, one_mul, add_eq_zero_iff_eq_neg']

/-- Every skew-symmetric 2-form `B` (`Bᵀ = -B`) embeds into `𝔬(d, d)` in the lower-left block. -/
theorem isOddLieAlgebra_fromBlocks_twoForm {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : Bᵀ = -B) : IsOddLieAlgebra (Matrix.fromBlocks 0 0 B 0) := by
  rw [isOddLieAlgebra_iff, splitPairingMatrix_def, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [transpose_zero, mul_zero, zero_mul, add_zero, mul_one, one_mul,
    fromBlocks_add, hB, add_neg_cancel, fromBlocks_zero]

/-- Every skew-symmetric bivector `Pi` (`Piᵀ = -Pi`) embeds into `𝔬(d, d)` in the upper-right
block. -/
theorem isOddLieAlgebra_fromBlocks_bivector {d : ℕ} {Pi : Matrix (Fin d) (Fin d) ℝ}
    (hPi : Piᵀ = -Pi) : IsOddLieAlgebra (Matrix.fromBlocks 0 Pi 0 0) := by
  rw [isOddLieAlgebra_iff, splitPairingMatrix_def, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [transpose_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
    fromBlocks_add, hPi, add_neg_cancel, fromBlocks_zero]

/-- Infinitesimal rotation action `{1/2 N^{αβ} ξ_α ξ_β, ξ_γ} = ∑_β (N G)_{βγ} ξ_β` of a
skew-symmetric quadratic degree-2 generator on the degree-1 coordinates. -/
theorem oddFiberBracket_quadraticOddElement_oddCoord {d : ℕ}
    {Gmat N : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hN : Nᵀ = -N) (γ : Fin d ⊕ Fin d) :
    oddFiberBracket Gmat (quadraticOddElement N) (oddCoord γ) =
      ∑ β : Fin d ⊕ Fin d, (N * Gmat) β γ • oddCoord β := by
  have hN' : ∀ α β, N β α = -N α β := fun α β ↦ by
    simpa [transpose_apply] using congr_fun (congr_fun hN α) β
  simpa only [oddFiberBracket_eq_ext, quadraticOddElement_def, oddCoord_def, Matrix.mul_apply] using
    extBilinearBracket_quad_coord (coordProj (Fin d ⊕ Fin d) ℝ) (fun α ↦ Pi.single α 1)
      (fun α β ↦ by simp [coordProj, Pi.single_apply]) (Gfun := fun α β ↦ Gmat α β) hN' γ

/-- General super-Poisson identity `(2 : ℝ) • B (B a Θ) Θ = B a (B Θ Θ)` for any odd Hamiltonian
`Θ ∈ 𝒜 1` on a `ZMod 2`-graded `ℝ`-super-Poisson algebra. -/
theorem superPoisson_double_odd_right {A : Type*} [Ring A] [Algebra ℝ A]
    {𝒜 : ZMod 2 → Submodule ℝ A} [DirectSum.Decomposition 𝒜] {B : A →ₗ[ℝ] A →ₗ[ℝ] A}
    (hB : IsSuperPoissonBracket 𝒜 B) {Θ : A} (hΘ : Θ ∈ 𝒜 1) (a : A) :
    (2 : ℝ) • B (B a Θ) Θ = B a (B Θ Θ) := by
  have hhom : ∀ {p : ZMod 2} {x : A}, x ∈ 𝒜 p → (2 : ℝ) • B (B x Θ) Θ = B x (B Θ Θ) := by
    intro p x hx
    rw [hB.jacobi_adjoint hx hΘ Θ, hB.skew hΘ (hB.mem hx hΘ)]
    rcases eq_zero_or_eq_one p with rfl | rfl <;>
      simp [show (1 : ZMod 2) + 1 = 0 by decide, two_smul]
  rw [← proj_zero_add_proj_one 𝒜 a, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
    LinearMap.add_apply, smul_add, hhom (proj_mem 𝒜 0 a), hhom (proj_mem 𝒜 1 a)]

/-- Classical master equation `{Θ, Θ} = 0` implies nilpotency `Q²(a) = {{a, Θ}, Θ} = 0` of the
homological vector field `Q = {·, Θ}`. -/
theorem homologicalVectorField_sq_eq_zero {A : Type*} [Ring A] [Algebra ℝ A]
    {𝒜 : ZMod 2 → Submodule ℝ A} [DirectSum.Decomposition 𝒜] {B : A →ₗ[ℝ] A →ₗ[ℝ] A}
    (hB : IsSuperPoissonBracket 𝒜 B) {Θ : A} (hΘ : Θ ∈ 𝒜 1) (hmaster : B Θ Θ = 0) (a : A) :
    B (B a Θ) Θ = 0 := by
  have h2 := superPoisson_double_odd_right hB hΘ a
  rw [hmaster, map_zero] at h2
  calc B (B a Θ) Θ = (2⁻¹ : ℝ) • (2 : ℝ) • B (B a Θ) Θ := by rw [smul_smul]; norm_num
    _ = 0 := by rw [h2, smul_zero]

/-- General flat-background geometric flux `f^i_{jk} = [e_j, e_k]^i + Π^{im} H_{mjk}`. -/
def fFluxGeneral {d : ℕ} (e : Fin d → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) : ℝ :=
  ∑ m : Fin d, (e j x m * coordDeriv m (fun y ↦ e k y i) x -
    e k x m * coordDeriv m (fun y ↦ e j y i) x) + ∑ m : Fin d, Pi x i m * H x m j k

/-- Definitional unfolding of `fFluxGeneral`. -/
theorem fFluxGeneral_def {d : ℕ} (e : Fin d → EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) :
    fFluxGeneral e Pi H x i j k =
      ∑ m : Fin d, (e j x m * coordDeriv m (fun y ↦ e k y i) x -
        e k x m * coordDeriv m (fun y ↦ e j y i) x) + ∑ m : Fin d, Pi x i m * H x m j k := by rfl

/-- General flat-background `Q`-flux `Q^{ij}_k = ∂_k Π^{ij} + Π^{il} Π^{jm} H_{lmk}`. -/
def qFluxGeneral {d : ℕ} (Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) : ℝ :=
  qFluxCoord Pi x i j k + ∑ l : Fin d, ∑ m : Fin d, Pi x i l * Pi x j m * H x l m k

/-- Definitional unfolding of `qFluxGeneral`. -/
theorem qFluxGeneral_def {d : ℕ} (Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) :
    qFluxGeneral Pi H x i j k =
      qFluxCoord Pi x i j k + ∑ l : Fin d, ∑ m : Fin d, Pi x i l * Pi x j m * H x l m k := by rfl

/-- Specialization `qFluxGeneral Pi 0 = qFluxCoord Pi` when the `H`-flux vanishes. -/
@[simp]
theorem qFluxGeneral_zero_hFlux {d : ℕ}
    (Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    qFluxGeneral Pi 0 = qFluxCoord Pi := by
  ext x i j k; simp [qFluxGeneral]

/-- General flat-background `R`-flux
`R^{ijk} = 3 Π^{[i|m} ∂_m Π^{|jk]} + Π^{il} Π^{jm} Π^{kn} H_{lmn}`. -/
def rFluxGeneral {d : ℕ} (Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) : ℝ :=
  rFluxCoord Pi x i j k +
    ∑ l : Fin d, ∑ m : Fin d, ∑ n : Fin d, Pi x i l * Pi x j m * Pi x k n * H x l m n

/-- Definitional unfolding of `rFluxGeneral`. -/
theorem rFluxGeneral_def {d : ℕ} (Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) :
    rFluxGeneral Pi H x i j k =
      rFluxCoord Pi x i j k +
        ∑ l : Fin d, ∑ m : Fin d, ∑ n : Fin d, Pi x i l * Pi x j m * Pi x k n * H x l m n := by
  rfl

/-- Specialization `rFluxGeneral Pi 0 = rFluxCoord Pi` when the `H`-flux vanishes. -/
@[simp]
theorem rFluxGeneral_zero_hFlux {d : ℕ}
    (Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    rFluxGeneral Pi 0 = rFluxCoord Pi := by
  ext x i j k; simp [rFluxGeneral]

/-- Canonical dual anchor `ρtilde_can = [[0], [1]]` corresponding to `ρ(χ_j) = p_j`, `ρ(θ^j) = 0`
(Eq. (2.7)). -/
def canonicalDualAnchor (d : ℕ) : Matrix (Fin d ⊕ Fin d) (Fin d) ℝ :=
  Matrix.of fun α i ↦ match α with
    | Sum.inl _ => 0
    | Sum.inr k => (1 : Matrix (Fin d) (Fin d) ℝ) k i

/-- Definitional unfolding of `canonicalDualAnchor`. -/
theorem canonicalDualAnchor_def (d : ℕ) :
    canonicalDualAnchor d = Matrix.of fun α i ↦ match α with
      | Sum.inl _ => 0
      | Sum.inr k => (1 : Matrix (Fin d) (Fin d) ℝ) k i := by rfl

/-- Embedding of a pure 3-form `H_{ijk} θ^i θ^j θ^k` into `C^{αβγ}` (Eq. (2.7)). -/
def canonicalHFluxTensor {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (α β γ : Fin d ⊕ Fin d) : ℝ :=
  match α, β, γ with
  | Sum.inr i, Sum.inr j, Sum.inr k => H x i j k
  | _, _, _ => 0

/-- Definitional unfolding of `canonicalHFluxTensor`. -/
theorem canonicalHFluxTensor_def {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (α β γ : Fin d ⊕ Fin d) :
    canonicalHFluxTensor H x α β γ =
      match α, β, γ with | Sum.inr i, Sum.inr j, Sum.inr k => H x i j k | _, _, _ => 0 := by rfl

/-- Canonical isotropy `(canonicalDualAnchor d)ᵀ η (canonicalDualAnchor d) = 0`. -/
theorem canonicalDualAnchor_isotropic (d : ℕ) :
    (canonicalDualAnchor d)ᵀ * splitPairingMatrix d * canonicalDualAnchor d = 0 := by
  ext i j
  simp [canonicalDualAnchor_def, Matrix.mul_apply, Fintype.sum_sum_type]

/-- Cubic odd flux element `(1/3!) C^{αβγ} ξ_α ξ_β ξ_γ` in `ExteriorAlgebra ℝ (Fin d ⊕ Fin d → ℝ)`
(Eq. (2.4) and §4 lines 430–432). -/
def cubicFluxElement {d : ℕ} (C : (Fin d ⊕ Fin d) → (Fin d ⊕ Fin d) → (Fin d ⊕ Fin d) → ℝ) :
    ExteriorAlgebra ℝ (Fin d ⊕ Fin d → ℝ) :=
  (6⁻¹ : ℝ) • ∑ α : Fin d ⊕ Fin d, ∑ β : Fin d ⊕ Fin d, ∑ γ : Fin d ⊕ Fin d,
    C α β γ • (oddCoord α * oddCoord β * oddCoord γ)

/-- Definitional unfolding of `cubicFluxElement`. -/
theorem cubicFluxElement_def {d : ℕ}
    (C : (Fin d ⊕ Fin d) → (Fin d ⊕ Fin d) → (Fin d ⊕ Fin d) → ℝ) :
    cubicFluxElement C =
      (6⁻¹ : ℝ) • ∑ α : Fin d ⊕ Fin d, ∑ β : Fin d ⊕ Fin d, ∑ γ : Fin d ⊕ Fin d,
        C α β γ • (oddCoord α * oddCoord β * oddCoord γ) := by rfl

/-- Action of the cubic flux term of the homological vector field `Q = {·, Θ}` on a degree-1
coordinate `ξ_μ` (`.tex:124`): `{ξ_μ, (1/6) C^{αβγ} ξ_α ξ_β ξ_γ} = (1/2) G_{μα} C^{αβγ} ξ_β ξ_γ`,
matching `quadraticOddElement (fun β γ ↦ ∑ α, G_{μα} C^{αβγ})`. -/
theorem oddFiberBracket_oddCoord_cubicFluxElement {d : ℕ}
    {Gmat : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hG : Gmat.IsSymm)
    {C : (Fin d ⊕ Fin d) → (Fin d ⊕ Fin d) → (Fin d ⊕ Fin d) → ℝ}
    (hC01 : ∀ α β γ, C β α γ = -C α β γ) (hC12 : ∀ α β γ, C α γ β = -C α β γ)
    (μ : Fin d ⊕ Fin d) :
    oddFiberBracket Gmat (oddCoord μ) (cubicFluxElement C) =
      quadraticOddElement (Matrix.of fun β γ ↦ ∑ α : Fin d ⊕ Fin d, Gmat μ α * C α β γ) := by
  have hB := isSuperPoissonBracket_oddFiberBracket hG
  have hodd_swap (a b : Fin d ⊕ Fin d) : oddCoord a * oddCoord b = -(oddCoord b * oddCoord a) := by
    have h0 := ExteriorAlgebra.ι_sq_zero (R := ℝ)
      ((Pi.single a (1 : ℝ) : Fin d ⊕ Fin d → ℝ) + Pi.single b (1 : ℝ))
    rw [map_add, mul_add, add_mul, add_mul, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
      zero_add, add_zero, ← oddCoord_def a, ← oddCoord_def b] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hk10 (x : ExteriorAlgebra ℝ (Fin d ⊕ Fin d → ℝ)) : koszulSign 1 0 • x = x := by
    rw [koszulSign_zero_right, one_smul]
  have hk11 (x : ExteriorAlgebra ℝ (Fin d ⊕ Fin d → ℝ)) : koszulSign 1 1 • x = -x := by
    rw [koszulSign_one_one, Units.smul_def]; simp
  have htriple (α β γ : Fin d ⊕ Fin d) :
      oddFiberBracket Gmat (oddCoord μ) (oddCoord α * oddCoord β * oddCoord γ) =
        Gmat μ α • (oddCoord β * oddCoord γ) - Gmat μ β • (oddCoord α * oddCoord γ) +
          Gmat μ γ • (oddCoord α * oddCoord β) := by
    have hmul : oddCoord α * oddCoord β ∈
        CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ (Fin d ⊕ Fin d → ℝ)) 0 := by
      simpa [show (1 : ZMod 2) + 1 = 0 by decide] using
        SetLike.mul_mem_graded (oddCoord_mem_one α) (oddCoord_mem_one β)
    rw [hB.leibniz_right (oddCoord_mem_one μ) hmul (oddCoord γ),
      hB.leibniz_right (oddCoord_mem_one μ) (oddCoord_mem_one α) (oddCoord β),
      hk10, hk11]
    simp only [oddFiberBracket_oddCoord, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, add_mul, neg_mul]
    abel
  have hS1 :
      (∑ α : Fin d ⊕ Fin d, ∑ β : Fin d ⊕ Fin d, ∑ γ : Fin d ⊕ Fin d,
        C α β γ • (Gmat μ β • (oddCoord α * oddCoord γ))) =
      -∑ α : Fin d ⊕ Fin d, ∑ β : Fin d ⊕ Fin d, ∑ γ : Fin d ⊕ Fin d,
        C α β γ • (Gmat μ α • (oddCoord β * oddCoord γ)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [hC01 α β γ, neg_smul]
  have hS2 :
      (∑ α : Fin d ⊕ Fin d, ∑ β : Fin d ⊕ Fin d, ∑ γ : Fin d ⊕ Fin d,
        C α β γ • (Gmat μ γ • (oddCoord α * oddCoord β))) =
      ∑ α : Fin d ⊕ Fin d, ∑ β : Fin d ⊕ Fin d, ∑ γ : Fin d ⊕ Fin d,
        C α β γ • (Gmat μ α • (oddCoord β * oddCoord γ)) := by
    have hstep1 :
        (∑ α : Fin d ⊕ Fin d, ∑ β : Fin d ⊕ Fin d, ∑ γ : Fin d ⊕ Fin d,
          C α β γ • (Gmat μ γ • (oddCoord α * oddCoord β))) =
        ∑ α : Fin d ⊕ Fin d, ∑ γ : Fin d ⊕ Fin d, ∑ β : Fin d ⊕ Fin d,
          C α β γ • (Gmat μ γ • (oddCoord α * oddCoord β)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
    have hC_rev : C γ β α = -C α β γ := by
      rw [hC01 β γ α, hC12 β α γ, hC01 α β γ]; ring
    rw [hC_rev, hodd_swap γ β, smul_neg, smul_neg, neg_smul, neg_neg]
  rw [cubicFluxElement_def, map_smul, map_sum]
  simp_rw [map_sum, map_smul, htriple, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hS1, hS2, sub_neg_eq_add]
  let S : ExteriorAlgebra ℝ (Fin d ⊕ Fin d → ℝ) :=
    ∑ α : Fin d ⊕ Fin d, ∑ β : Fin d ⊕ Fin d, ∑ γ : Fin d ⊕ Fin d,
      C α β γ • (Gmat μ α • (oddCoord β * oddCoord γ))
  have h3S : (6⁻¹ : ℝ) • (S + S + S) = (2⁻¹ : ℝ) • S := by
    calc (6⁻¹ : ℝ) • (S + S + S) = (6⁻¹ : ℝ) • ((2 : ℝ) • S + (1 : ℝ) • S) := by
          rw [two_smul, one_smul]
      _ = ((6⁻¹ : ℝ) * (2 + 1)) • S := by rw [← add_smul, smul_smul]
      _ = (2⁻¹ : ℝ) • S := by norm_num
  change (6⁻¹ : ℝ) • (S + S + S) = _
  rw [h3S, quadraticOddElement_def]
  congr 1
  dsimp only [S]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  simp only [Matrix.of_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [smul_smul, mul_comm]

/-- Triple derived bracket of a totally skew cubic flux element `C^{αβγ}` on degree-1 sections
`U = (X, σ)`, `V = (Y, κ)`, `W = (Z, ζ)` (`.tex:430–432`): expands into the 8 `(H, f, Q, R)` flux
contractions `H(X,Y,Z) + f(X,Y,ζ) + f(X,κ,Z) + f(σ,Y,Z) + Q(X,κ,ζ) + Q(σ,κ,Z) + Q(σ,Y,ζ) +
R(σ,κ,ζ)` (with overall sign `-1` from right-derivation ordering). -/
theorem tripleDerivedBracket_cubicFlux {d : ℕ}
    {C : (Fin d ⊕ Fin d) → (Fin d ⊕ Fin d) → (Fin d ⊕ Fin d) → ℝ}
    (hC01 : ∀ α β γ, C β α γ = -C α β γ) (hC12 : ∀ α β γ, C α γ β = -C α β γ)
    (X σ Y κ Z ζ : Fin d → ℝ) :
    let U := ExteriorAlgebra.ι ℝ (Sum.elim X σ)
    let V := ExteriorAlgebra.ι ℝ (Sum.elim Y κ)
    let W := ExteriorAlgebra.ι ℝ (Sum.elim Z ζ)
    oddFiberBracket (splitPairingMatrix d)
        (oddFiberBracket (splitPairingMatrix d)
          (oddFiberBracket (splitPairingMatrix d) U (cubicFluxElement C)) V) W =
      -algebraMap ℝ _
        ((∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, C (Sum.inr i) (Sum.inr j) (Sum.inr k) *
            X i * Y j * Z k) +
         (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, C (Sum.inr i) (Sum.inr j) (Sum.inl k) *
            X i * Y j * ζ k) +
         (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, C (Sum.inr i) (Sum.inl j) (Sum.inr k) *
            X i * κ j * Z k) +
         (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, C (Sum.inl i) (Sum.inr j) (Sum.inr k) *
            σ i * Y j * Z k) +
         (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, C (Sum.inr i) (Sum.inl j) (Sum.inl k) *
            X i * κ j * ζ k) +
         (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, C (Sum.inl i) (Sum.inl j) (Sum.inr k) *
            σ i * κ j * Z k) +
         (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, C (Sum.inl i) (Sum.inr j) (Sum.inl k) *
            σ i * Y j * ζ k) +
         (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, C (Sum.inl i) (Sum.inl j) (Sum.inl k) *
            σ i * κ j * ζ k)) := by
  intro U V W
  have hη : (splitPairingMatrix d).IsSymm := by
    ext (i | i) (j | j) <;> simp [splitPairingMatrix_def, Matrix.one_apply, eq_comm]
  have hbasis (u : Fin d ⊕ Fin d → ℝ) :
      ExteriorAlgebra.ι ℝ u = ∑ α : Fin d ⊕ Fin d, u α • oddCoord α := by
    have hu : u = ∑ α : Fin d ⊕ Fin d, u α • Pi.single α (1 : ℝ) := by
      ext β; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu]
    simp only [map_sum, map_smul, oddCoord_def]
  let u : Fin d ⊕ Fin d → ℝ := Sum.elim X σ
  let v : Fin d ⊕ Fin d → ℝ := Sum.elim Y κ
  let w : Fin d ⊕ Fin d → ℝ := Sum.elim Z ζ
  let N : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
    Matrix.of fun β γ ↦ ∑ α : Fin d ⊕ Fin d, (splitPairingMatrix d *ᵥ u) α * C α β γ
  have hN : Nᵀ = -N := by
    ext β γ
    simp only [N, transpose_apply, Matrix.neg_apply, Matrix.of_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [hC12 α β γ]; ring
  have h1 : oddFiberBracket (splitPairingMatrix d) U (cubicFluxElement C) =
      quadraticOddElement N := by
    rw [show U = ∑ μ : Fin d ⊕ Fin d, u μ • oddCoord μ from hbasis u, map_sum,
      LinearMap.sum_apply]
    simp_rw [map_smul, LinearMap.smul_apply,
      oddFiberBracket_oddCoord_cubicFluxElement hη hC01 hC12,
      quadraticOddElement_def, smul_comm (_ : ℝ) (2⁻¹ : ℝ), ← Finset.smul_sum]
    congr 1
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    simp only [N, Matrix.of_apply, mulVec, dotProduct, Finset.sum_mul, Finset.sum_smul]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [hη.apply α μ]; congr 1; ring
  have h2 : oddFiberBracket (splitPairingMatrix d) (quadraticOddElement N) V =
      ∑ β : Fin d ⊕ Fin d, (N *ᵥ (splitPairingMatrix d *ᵥ v)) β • oddCoord β := by
    rw [show V = ∑ ν : Fin d ⊕ Fin d, v ν • oddCoord ν from hbasis v, map_sum]
    simp_rw [map_smul, oddFiberBracket_quadraticOddElement_oddCoord hN, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp_rw [smul_smul, ← Finset.sum_smul]
    congr 1
    have hrhs : (N *ᵥ (splitPairingMatrix d *ᵥ v)) β =
        ∑ ν : Fin d ⊕ Fin d, v ν * (N * splitPairingMatrix d) β ν := by
      rw [Matrix.mulVec_mulVec]
      simp only [mulVec, dotProduct]
      exact Finset.sum_congr rfl fun ν _ ↦ mul_comm _ _
    exact hrhs.symm
  have h3 : oddFiberBracket (splitPairingMatrix d)
        (∑ β : Fin d ⊕ Fin d, (N *ᵥ (splitPairingMatrix d *ᵥ v)) β • oddCoord β) W =
      algebraMap ℝ _ (∑ β : Fin d ⊕ Fin d,
        (N *ᵥ (splitPairingMatrix d *ᵥ v)) β * (splitPairingMatrix d *ᵥ w) β) := by
    rw [show W = ∑ lam : Fin d ⊕ Fin d, w lam • oddCoord lam from hbasis w, map_sum]
    simp_rw [map_smul, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      oddFiberBracket_oddCoord, Algebra.smul_def, ← map_mul, ← map_sum]
    simp only [← map_mul, ← map_sum]
    congr 1
    simp only [mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun lam _ ↦ ?_
    ring
  rw [h1, h2, h3, ← map_neg]
  congr 1
  let au : Fin d ⊕ Fin d → ℝ := splitPairingMatrix d *ᵥ u
  let av : Fin d ⊕ Fin d → ℝ := splitPairingMatrix d *ᵥ v
  let aw : Fin d ⊕ Fin d → ℝ := splitPairingMatrix d *ᵥ w
  have hsum : (∑ β : Fin d ⊕ Fin d, (N *ᵥ av) β * aw β) =
      -∑ α : Fin d ⊕ Fin d, ∑ β : Fin d ⊕ Fin d, ∑ γ : Fin d ⊕ Fin d,
        C α β γ * au α * av β * aw γ := by
    have hlhs : (∑ β : Fin d ⊕ Fin d, (N *ᵥ av) β * aw β) =
        ∑ β : Fin d ⊕ Fin d, ∑ γ : Fin d ⊕ Fin d, ∑ α : Fin d ⊕ Fin d,
          au α * C α β γ * av γ * aw β := by
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp only [N, mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul, au]
    rw [hlhs, Finset.sum_comm, ← Finset.sum_neg_distrib]
    have h1' :
        (∑ γ : Fin d ⊕ Fin d, ∑ β : Fin d ⊕ Fin d, ∑ α : Fin d ⊕ Fin d,
          au α * C α β γ * av γ * aw β) =
        ∑ γ : Fin d ⊕ Fin d, ∑ α : Fin d ⊕ Fin d, ∑ β : Fin d ⊕ Fin d,
          au α * C α β γ * av γ * aw β :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [h1', Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hC12 α γ β]; ring
  rw [hsum]
  congr 1
  have hmul_inl (a b : Fin d → ℝ) (i : Fin d) :
      (splitPairingMatrix d *ᵥ Sum.elim a b) (Sum.inl i) = b i := by
    simp [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  have hmul_inr (a b : Fin d → ℝ) (i : Fin d) :
      (splitPairingMatrix d *ᵥ Sum.elim a b) (Sum.inr i) = a i := by
    simp [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  simp only [au, av, aw, u, v, w, Fintype.sum_sum_type, hmul_inl, hmul_inr,
    Finset.sum_add_distrib, mul_assoc]
  abel

end CanonicalGradedPoisson

end Papers.arxiv_2106_09601
