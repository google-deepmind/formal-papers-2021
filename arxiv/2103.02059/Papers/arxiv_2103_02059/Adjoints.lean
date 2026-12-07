module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Yalçın Kaya, "Observer Path Planning for
   Maximum Information", arXiv:2103.02059v2, https://arxiv.org/abs/2103.02059, DOI:
   https://doi.org/10.1080/02331934.2021.2011868. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02059.Formulations

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Observer Path Planning: Hamiltonians and Adjoint Systems

This module formalizes the Hamiltonians, terminal cost gradients, and expanded adjoint systems for
Problems `(P3)` and `(P1)` from C. Yalçın Kaya,
*Observer Path Planning for Maximum Information* (`arXiv:2103.02059v2`, Section 2).

## Main declarations

* `Papers.arxiv_2103_02059.hamiltonianP3`, `Papers.arxiv_2103_02059.terminalCostP3`,
  `Papers.arxiv_2103_02059.hamiltonianP1`, `Papers.arxiv_2103_02059.terminalCostP1`:
  Hamiltonians and terminal costs.
* `Papers.arxiv_2103_02059.IsAdjointP3`, `Papers.arxiv_2103_02059.adjointP3_expanded_iff`,
  `Papers.arxiv_2103_02059.IsAdjointP1`, `Papers.arxiv_2103_02059.adjointP1_expanded_iff`:
  adjoint systems and expanded coordinate characterizations.

## Source correspondence

* `bot6.tex`, Sections 2.1 and 2.2.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2103_02059

/-! ### Section 4: Hamiltonians and adjoint systems (Sections 2.1–2.2) -/

section HamiltoniansAndAdjoints

/-- Hamiltonian `H(s, u, λ)` for Problem `(P3)` (and `(P2)`). -/
def hamiltonianP3 (v : ℝ) (s : EuclideanSpace ℝ (Fin 6)) (u : ℝ)
    (lam : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  lam 0 * (v * Real.cos (s 2)) +
    lam 1 * (v * Real.sin (s 2)) +
    lam 2 * (u / v) +
    lam 3 * (s 0 ^ 2 / (s 0 ^ 2 + s 1 ^ 2) ^ 2) +
    lam 4 * (s 1 ^ 2 / (s 0 ^ 2 + s 1 ^ 2) ^ 2) +
    lam 5 * (s 0 * s 1 / (s 0 ^ 2 + s 1 ^ 2) ^ 2)

/-- Definitional unfolding of `hamiltonianP3`. -/
theorem hamiltonianP3_def (v : ℝ) (s : EuclideanSpace ℝ (Fin 6)) (u : ℝ)
    (lam : EuclideanSpace ℝ (Fin 6)) :
    hamiltonianP3 v s u lam =
      lam 0 * (v * Real.cos (s 2)) +
        lam 1 * (v * Real.sin (s 2)) +
        lam 2 * (u / v) +
        lam 3 * (s 0 ^ 2 / (s 0 ^ 2 + s 1 ^ 2) ^ 2) +
        lam 4 * (s 1 ^ 2 / (s 0 ^ 2 + s 1 ^ 2) ^ 2) +
        lam 5 * (s 0 * s 1 / (s 0 ^ 2 + s 1 ^ 2) ^ 2) := rfl

/-- `hamiltonianP3` equals the inner product `⟪lam, dynP3 v s u⟫`. -/
theorem hamiltonianP3_eq_inner (v : ℝ) (s : EuclideanSpace ℝ (Fin 6)) (u : ℝ)
    (lam : EuclideanSpace ℝ (Fin 6)) :
    hamiltonianP3 v s u lam = inner ℝ lam (dynP3 v s u) := by
  simp [hamiltonianP3, dynP3_def, PiLp.inner_apply, Fin.sum_univ_six, mul_comm]

/-- Terminal Mayer cost `φ(s) = z3² - z1 z2` for Problem `(P3)`. -/
def terminalCostP3 (s : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  s 5 ^ 2 - s 3 * s 4

/-- Definitional unfolding of `terminalCostP3`. -/
theorem terminalCostP3_def (s : EuclideanSpace ℝ (Fin 6)) :
    terminalCostP3 s = s 5 ^ 2 - s 3 * s 4 := rfl

/-- Hamiltonian `H̃(s̃, θ, λ̃)` for Problem `(P1)`. -/
def hamiltonianP1 (v : ℝ) (st : EuclideanSpace ℝ (Fin 5)) (θ : ℝ)
    (lamt : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  lamt 0 * (v * Real.cos θ) +
    lamt 1 * (v * Real.sin θ) +
    lamt 2 * (st 0 ^ 2 / (st 0 ^ 2 + st 1 ^ 2) ^ 2) +
    lamt 3 * (st 1 ^ 2 / (st 0 ^ 2 + st 1 ^ 2) ^ 2) +
    lamt 4 * (st 0 * st 1 / (st 0 ^ 2 + st 1 ^ 2) ^ 2)

/-- Definitional unfolding of `hamiltonianP1`. -/
theorem hamiltonianP1_def (v : ℝ) (st : EuclideanSpace ℝ (Fin 5)) (θ : ℝ)
    (lamt : EuclideanSpace ℝ (Fin 5)) :
    hamiltonianP1 v st θ lamt =
      lamt 0 * (v * Real.cos θ) +
        lamt 1 * (v * Real.sin θ) +
        lamt 2 * (st 0 ^ 2 / (st 0 ^ 2 + st 1 ^ 2) ^ 2) +
        lamt 3 * (st 1 ^ 2 / (st 0 ^ 2 + st 1 ^ 2) ^ 2) +
        lamt 4 * (st 0 * st 1 / (st 0 ^ 2 + st 1 ^ 2) ^ 2) := rfl

/-- `hamiltonianP1` equals the inner product `⟪lamt, dynP1 v st θ⟫`. -/
theorem hamiltonianP1_eq_inner (v : ℝ) (st : EuclideanSpace ℝ (Fin 5)) (θ : ℝ)
    (lamt : EuclideanSpace ℝ (Fin 5)) :
    hamiltonianP1 v st θ lamt = inner ℝ lamt (dynP1 v st θ) := by
  simp [hamiltonianP1, dynP1_def, PiLp.inner_apply, Fin.sum_univ_five, mul_comm]

/-- Terminal Mayer cost `φ̃(s̃) = z3² - z1 z2` for Problem `(P1)`. -/
def terminalCostP1 (st : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  st 4 ^ 2 - st 2 * st 3

/-- Definitional unfolding of `terminalCostP1`. -/
theorem terminalCostP1_def (st : EuclideanSpace ℝ (Fin 5)) :
    terminalCostP1 st = st 4 ^ 2 - st 2 * st 3 := rfl

/-- State gradient `H_s` of the `(P3)` Hamiltonian, identified with a vector in `ℝ⁶` via the
Riesz representation map. -/
def hamiltonianP3Grad (v : ℝ) (s : EuclideanSpace ℝ (Fin 6)) (u : ℝ)
    (lam : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 6))).symm
    (fderiv ℝ (fun ξ ↦ hamiltonianP3 v ξ u lam) s)

/-- Definitional unfolding of `hamiltonianP3Grad`. -/
theorem hamiltonianP3Grad_def (v : ℝ) (s : EuclideanSpace ℝ (Fin 6)) (u : ℝ)
    (lam : EuclideanSpace ℝ (Fin 6)) :
    hamiltonianP3Grad v s u lam =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 6))).symm
        (fderiv ℝ (fun ξ ↦ hamiltonianP3 v ξ u lam) s) := rfl

/-- Terminal cost gradient `φ_s` for Problem `(P3)`. -/
def terminalCostP3Grad (s : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 6))).symm
    (fderiv ℝ terminalCostP3 s)

/-- Definitional unfolding of `terminalCostP3Grad`. -/
theorem terminalCostP3Grad_def (s : EuclideanSpace ℝ (Fin 6)) :
    terminalCostP3Grad s =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 6))).symm
        (fderiv ℝ terminalCostP3 s) := rfl

/-- State gradient `H̃_{s̃}` of the `(P1)` Hamiltonian. -/
def hamiltonianP1Grad (v : ℝ) (st : EuclideanSpace ℝ (Fin 5)) (θ : ℝ)
    (lamt : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 5))).symm
    (fderiv ℝ (fun ξ ↦ hamiltonianP1 v ξ θ lamt) st)

/-- Definitional unfolding of `hamiltonianP1Grad`. -/
theorem hamiltonianP1Grad_def (v : ℝ) (st : EuclideanSpace ℝ (Fin 5)) (θ : ℝ)
    (lamt : EuclideanSpace ℝ (Fin 5)) :
    hamiltonianP1Grad v st θ lamt =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 5))).symm
        (fderiv ℝ (fun ξ ↦ hamiltonianP1 v ξ θ lamt) st) := rfl

/-- Terminal cost gradient `φ̃_{s̃}` for Problem `(P1)`. -/
def terminalCostP1Grad (st : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 5))).symm
    (fderiv ℝ terminalCostP1 st)

/-- Definitional unfolding of `terminalCostP1Grad`. -/
theorem terminalCostP1Grad_def (st : EuclideanSpace ℝ (Fin 5)) :
    terminalCostP1Grad st =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 5))).symm
        (fderiv ℝ terminalCostP1 st) := rfl

private lemma toDual_symm_apply_coord {n : ℕ} (L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)))
    (i : Fin n) :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L i =
      L (EuclideanSpace.single i 1) := by
  have h1 : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L i =
      inner ℝ (EuclideanSpace.single i (1 : ℝ))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L) := by
    rw [EuclideanSpace.inner_single_left]; simp
  rw [h1, real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- Independence of `hamiltonianP3Grad` on the control `u`. -/
theorem hamiltonianP3Grad_eq_const_u (v : ℝ) (s : EuclideanSpace ℝ (Fin 6)) (u : ℝ)
    (lam : EuclideanSpace ℝ (Fin 6)) :
    hamiltonianP3Grad v s u lam = hamiltonianP3Grad v s 0 lam := by
  simp only [hamiltonianP3Grad]
  congr 1
  have hfun : (fun ξ ↦ hamiltonianP3 v ξ u lam) =
      fun ξ ↦ hamiltonianP3 v ξ 0 lam + lam 2 * (u / v) := by
    ext ξ; simp [hamiltonianP3]; ring
  rw [hfun, fderiv_add_const]

/-- Independence of `hamiltonianP1Grad` on the control `θ`. -/
theorem hamiltonianP1Grad_eq_const_theta (v : ℝ) (st : EuclideanSpace ℝ (Fin 5)) (θ : ℝ)
    (lamt : EuclideanSpace ℝ (Fin 5)) :
    hamiltonianP1Grad v st θ lamt = hamiltonianP1Grad v st 0 lamt := by
  simp only [hamiltonianP1Grad]
  congr 1
  have hfun : (fun ξ ↦ hamiltonianP1 v ξ θ lamt) =
      fun ξ ↦ hamiltonianP1 v ξ 0 lamt +
        (lamt 0 * (v * Real.cos θ) + lamt 1 * (v * Real.sin θ) -
          (lamt 0 * (v * Real.cos 0) + lamt 1 * (v * Real.sin 0))) := by
    ext ξ; simp [hamiltonianP1]; ring
  rw [hfun, fderiv_add_const]

/-- Exact coordinate formula for `terminalCostP3Grad`. -/
@[simp]
theorem terminalCostP3Grad_eq (s : EuclideanSpace ℝ (Fin 6)) :
    terminalCostP3Grad s = !₂[0, 0, 0, -s 4, -s 3, 2 * s 5] := by
  have hp : ∀ i : Fin 6, HasFDerivAt (fun ξ : EuclideanSpace ℝ (Fin 6) ↦ ξ i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) s := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hd : HasFDerivAt terminalCostP3
      ((2 * s 5) • EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6) -
        ((s 3) • EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 6) +
          (s 4) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 6))) s := by
    refine ((hp 5).pow 2).sub ((hp 3).mul (hp 4)) |>.congr_fderiv ?_
    ext x
    simp [mul_assoc]
  ext i
  rw [terminalCostP3Grad, toDual_symm_apply_coord, hd.fderiv]
  fin_cases i <;> simp [EuclideanSpace.proj, PiLp.proj_apply]

/-- Exact coordinate formula for `terminalCostP1Grad`. -/
@[simp]
theorem terminalCostP1Grad_eq (st : EuclideanSpace ℝ (Fin 5)) :
    terminalCostP1Grad st = !₂[0, 0, -st 3, -st 2, 2 * st 4] := by
  have hp : ∀ i : Fin 5, HasFDerivAt (fun ξ : EuclideanSpace ℝ (Fin 5) ↦ ξ i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) st := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hd : HasFDerivAt terminalCostP1
      ((2 * st 4) • EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5) -
        ((st 2) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5) +
          (st 3) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5))) st := by
    refine ((hp 4).pow 2).sub ((hp 2).mul (hp 3)) |>.congr_fderiv ?_
    ext x
    simp [mul_assoc]
  ext i
  rw [terminalCostP1Grad, toDual_symm_apply_coord, hd.fderiv]
  fin_cases i <;> simp [EuclideanSpace.proj, PiLp.proj_apply]

/-- Adjoint system and transversality condition for Problem `(P3)`: `λ'(t) = -H_s[t]` a.e. on
`[0, tf]` and `λ(tf) = φ_s(s(tf))`. -/
def IsAdjointP3 (tf v : ℝ) (s lam : Fin 6 → W12Interval tf) : Prop :=
  ∃ htf : 0 < tf,
    w12VecRep htf lam tf = terminalCostP3Grad (w12VecRep htf s tf) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 tf),
      HasDerivAt (w12VecRep htf lam)
        (-hamiltonianP3Grad v (w12VecRep htf s t) 0 (w12VecRep htf lam t)) t

/-- Definitional unfolding of `IsAdjointP3`. -/
theorem isAdjointP3_def (tf v : ℝ) (s lam : Fin 6 → W12Interval tf) :
    IsAdjointP3 tf v s lam =
      (∃ htf : 0 < tf,
        w12VecRep htf lam tf = terminalCostP3Grad (w12VecRep htf s tf) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 tf),
          HasDerivAt (w12VecRep htf lam)
            (-hamiltonianP3Grad v (w12VecRep htf s t) 0 (w12VecRep htf lam t)) t) := rfl

@[simp, grind =]
theorem isAdjointP3_iff (tf v : ℝ) (s lam : Fin 6 → W12Interval tf) :
    IsAdjointP3 tf v s lam ↔
      ∃ htf : 0 < tf,
        w12VecRep htf lam tf = terminalCostP3Grad (w12VecRep htf s tf) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 tf),
          HasDerivAt (w12VecRep htf lam)
            (-hamiltonianP3Grad v (w12VecRep htf s t) 0 (w12VecRep htf lam t)) t := Iff.rfl

/-- Adjoint system and transversality condition for Problem `(P1)`: `λ̃'(t) = -H̃_{s̃}[t]` a.e. on
`[0, tf]` and `λ̃(tf) = φ̃_{s̃}(s̃(tf))`. -/
def IsAdjointP1 (tf v : ℝ) (st lamt : Fin 5 → W12Interval tf) : Prop :=
  ∃ htf : 0 < tf,
    w12VecRep htf lamt tf = terminalCostP1Grad (w12VecRep htf st tf) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 tf),
      HasDerivAt (w12VecRep htf lamt)
        (-hamiltonianP1Grad v (w12VecRep htf st t) 0 (w12VecRep htf lamt t)) t

/-- Definitional unfolding of `IsAdjointP1`. -/
theorem isAdjointP1_def (tf v : ℝ) (st lamt : Fin 5 → W12Interval tf) :
    IsAdjointP1 tf v st lamt =
      (∃ htf : 0 < tf,
        w12VecRep htf lamt tf = terminalCostP1Grad (w12VecRep htf st tf) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 tf),
          HasDerivAt (w12VecRep htf lamt)
            (-hamiltonianP1Grad v (w12VecRep htf st t) 0 (w12VecRep htf lamt t)) t) := rfl

@[simp, grind =]
theorem isAdjointP1_iff (tf v : ℝ) (st lamt : Fin 5 → W12Interval tf) :
    IsAdjointP1 tf v st lamt ↔
      ∃ htf : 0 < tf,
        w12VecRep htf lamt tf = terminalCostP1Grad (w12VecRep htf st tf) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 tf),
          HasDerivAt (w12VecRep htf lamt)
            (-hamiltonianP1Grad v (w12VecRep htf st t) 0 (w12VecRep htf lamt t)) t := Iff.rfl

/-- Expanded right-hand side for `λ_x'` in terms of `(x, y)` and terminal values
`(zb1, zb2, zb3)`. -/
def adjointDx (x y zb1 zb2 zb3 : ℝ) : ℝ :=
  (-2 * zb2 * x ^ 3 + 6 * zb3 * x ^ 2 * y + 2 * (zb2 - 2 * zb1) * x * y ^ 2 - 2 * zb3 * y ^ 3) /
    (x ^ 2 + y ^ 2) ^ 3

/-- Definitional unfolding of `adjointDx`. -/
theorem adjointDx_def (x y zb1 zb2 zb3 : ℝ) :
    adjointDx x y zb1 zb2 zb3 =
      (-2 * zb2 * x ^ 3 + 6 * zb3 * x ^ 2 * y + 2 * (zb2 - 2 * zb1) * x * y ^ 2 -
        2 * zb3 * y ^ 3) / (x ^ 2 + y ^ 2) ^ 3 := rfl

/-- Expanded right-hand side for `λ_y'` in terms of `(x, y)` and terminal values
`(zb1, zb2, zb3)`. -/
def adjointDy (x y zb1 zb2 zb3 : ℝ) : ℝ :=
  (-2 * zb1 * y ^ 3 + 6 * zb3 * y ^ 2 * x + 2 * (zb1 - 2 * zb2) * y * x ^ 2 - 2 * zb3 * x ^ 3) /
    (x ^ 2 + y ^ 2) ^ 3

/-- Definitional unfolding of `adjointDy`. -/
theorem adjointDy_def (x y zb1 zb2 zb3 : ℝ) :
    adjointDy x y zb1 zb2 zb3 =
      (-2 * zb1 * y ^ 3 + 6 * zb3 * y ^ 2 * x + 2 * (zb1 - 2 * zb2) * y * x ^ 2 -
        2 * zb3 * x ^ 3) / (x ^ 2 + y ^ 2) ^ 3 := rfl

private lemma hasFDerivAt_div_f {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {a' b' : E →L[ℝ] ℝ} {x0 : E}
    (ha : HasFDerivAt a a' x0) (hb : HasFDerivAt b b' x0) (hb0 : b x0 ≠ 0) :
    HasFDerivAt (fun ξ ↦ a ξ / b ξ)
      ((1 / b x0) • a' - (a x0 / b x0 ^ 2) • b') x0 := by
  have hinv : HasFDerivAt (fun ξ ↦ (b ξ)⁻¹) (-(b x0 ^ 2)⁻¹ • b') x0 := by
    have h1 := (hasFDerivAt_inv hb0).comp x0 hb
    refine h1.congr_fderiv ?_
    ext d; simp [smul_eq_mul]; ring
  have hmul : HasFDerivAt (fun ξ ↦ a ξ * (b ξ)⁻¹)
      (a x0 • (-(b x0 ^ 2)⁻¹ • b') + (b x0)⁻¹ • a') x0 := ha.mul hinv
  have hdiv : HasFDerivAt (fun ξ ↦ a ξ / b ξ)
      (a x0 • (-(b x0 ^ 2)⁻¹ • b') + (b x0)⁻¹ • a') x0 :=
    hmul.congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ div_eq_mul_inv (a ξ) (b ξ))
  refine hdiv.congr_fderiv ?_
  ext d
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  field_simp [hb0]
  ring

private lemma hasFDerivAt_fisher_terms {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p0 p1 : E →L[ℝ] ℝ) (x0 : E) (hx : p0 x0 ^ 2 + p1 x0 ^ 2 ≠ 0) (c1 c2 c3 : ℝ) :
    let x := p0 x0
    let y := p1 x0
    let f : E → ℝ := fun ξ ↦
      c1 * (p0 ξ ^ 2 / (p0 ξ ^ 2 + p1 ξ ^ 2) ^ 2) +
        c2 * (p1 ξ ^ 2 / (p0 ξ ^ 2 + p1 ξ ^ 2) ^ 2) +
        c3 * (p0 ξ * p1 ξ / (p0 ξ ^ 2 + p1 ξ ^ 2) ^ 2)
    HasFDerivAt f
      (((2 * c1 * x * (y ^ 2 - x ^ 2) - 4 * c2 * x * y ^ 2 +
          c3 * y * (y ^ 2 - 3 * x ^ 2)) / (x ^ 2 + y ^ 2) ^ 3) • p0 +
       ((-4 * c1 * x ^ 2 * y + 2 * c2 * y * (x ^ 2 - y ^ 2) +
          c3 * x * (x ^ 2 - 3 * y ^ 2)) / (x ^ 2 + y ^ 2) ^ 3) • p1) x0 := by
  intro x y f
  have hD_ne : (x ^ 2 + y ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hd0 : HasFDerivAt p0 p0 x0 := p0.hasFDerivAt
  have hd1 : HasFDerivAt p1 p1 x0 := p1.hasFDerivAt
  have hdR2 : HasFDerivAt (fun ξ ↦ p0 ξ ^ 2 + p1 ξ ^ 2) ((2 * x) • p0 + (2 * y) • p1) x0 := by
    refine ((hd0.pow 2).add (hd1.pow 2)).congr_fderiv ?_
    ext d; simp [x, y]
  have hdD : HasFDerivAt (fun ξ ↦ (p0 ξ ^ 2 + p1 ξ ^ 2) ^ 2)
      ((4 * (x ^ 2 + y ^ 2) * x) • p0 + (4 * (x ^ 2 + y ^ 2) * y) • p1) x0 := by
    refine (hdR2.pow 2).congr_fderiv ?_
    ext d; simp [x, y]; ring
  have hd_x2D := (hasFDerivAt_div_f (hd0.pow 2) hdD hD_ne).const_mul c1
  have hd_y2D := (hasFDerivAt_div_f (hd1.pow 2) hdD hD_ne).const_mul c2
  have hd_xyD := (hasFDerivAt_div_f (hd0.mul hd1) hdD hD_ne).const_mul c3
  refine ((hd_x2D.add hd_y2D).add hd_xyD).congr_fderiv ?_
  ext d
  simp only [add_apply, smul_apply, smul_eq_mul, sub_apply, Pi.mul_apply, x, y]
  field_simp [hx]
  ring

private lemma neg_hamiltonianP3Grad_eq {v : ℝ} {s0 L : EuclideanSpace ℝ (Fin 6)}
    (hs0 : s0 0 ^ 2 + s0 1 ^ 2 ≠ 0) :
    -hamiltonianP3Grad v s0 0 L =
      !₂[adjointDx (s0 0) (s0 1) (-L 4) (-L 3) (L 5 / 2),
         adjointDy (s0 0) (s0 1) (-L 4) (-L 3) (L 5 / 2),
         v * (L 0 * Real.sin (s0 2) - L 1 * Real.cos (s0 2)),
         0, 0, 0] := by
  let p0 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p2 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hcos : HasFDerivAt (fun ξ : EuclideanSpace ℝ (Fin 6) ↦ L 0 * (v * Real.cos (ξ 2)))
      ((-(L 0 * v * Real.sin (s0 2))) • p2) s0 := by
    have hd := (Real.hasDerivAt_cos (s0 2)).comp_hasFDerivAt s0 p2.hasFDerivAt
    refine ((hd.const_mul (L 0 * v)).congr_of_eventuallyEq
      (Eventually.of_forall fun ξ ↦ by simp [p2]; ring)).congr_fderiv ?_
    ext d; simp [p2]; ring
  have hsin : HasFDerivAt (fun ξ : EuclideanSpace ℝ (Fin 6) ↦ L 1 * (v * Real.sin (ξ 2)))
      ((L 1 * v * Real.cos (s0 2)) • p2) s0 := by
    have hd := (Real.hasDerivAt_sin (s0 2)).comp_hasFDerivAt s0 p2.hasFDerivAt
    refine ((hd.const_mul (L 1 * v)).congr_of_eventuallyEq
      (Eventually.of_forall fun ξ ↦ by simp [p2]; ring)).congr_fderiv ?_
    ext d; simp [p2]; ring
  have hconst : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 6) ↦ L 2 * (0 / v))
      (0 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ) s0 := hasFDerivAt_const _ _
  have hfish := hasFDerivAt_fisher_terms p0 p1 s0 hs0 (L 3) (L 4) (L 5)
  have hsum : HasFDerivAt (fun ξ ↦ hamiltonianP3 v ξ 0 L)
      (((-(L 0 * v * Real.sin (s0 2))) • p2 + (L 1 * v * Real.cos (s0 2)) • p2 + 0) +
        (((2 * L 3 * p0 s0 * (p1 s0 ^ 2 - p0 s0 ^ 2) - 4 * L 4 * p0 s0 * p1 s0 ^ 2 +
            L 5 * p1 s0 * (p1 s0 ^ 2 - 3 * p0 s0 ^ 2)) / (p0 s0 ^ 2 + p1 s0 ^ 2) ^ 3) • p0 +
         ((-4 * L 3 * p0 s0 ^ 2 * p1 s0 + 2 * L 4 * p1 s0 * (p0 s0 ^ 2 - p1 s0 ^ 2) +
            L 5 * p0 s0 * (p0 s0 ^ 2 - 3 * p1 s0 ^ 2)) / (p0 s0 ^ 2 + p1 s0 ^ 2) ^ 3) • p1))
      s0 :=
    ((hcos.add hsin).add hconst).add hfish |>.congr_of_eventuallyEq
      (Eventually.of_forall fun ξ ↦ by simp [hamiltonianP3, p0, p1]; ring)
  ext i
  rw [PiLp.neg_apply, hamiltonianP3Grad, toDual_symm_apply_coord, hsum.fderiv]
  fin_cases i
  · simp only [add_apply, zero_apply, smul_apply, smul_eq_mul, p0, p1, p2, EuclideanSpace.proj,
      PiLp.proj_apply, EuclideanSpace.single, PiLp.single_apply, adjointDx]
    norm_num; ring
  · simp only [add_apply, zero_apply, smul_apply, smul_eq_mul, p0, p1, p2, EuclideanSpace.proj,
      PiLp.proj_apply, EuclideanSpace.single, PiLp.single_apply, adjointDy]
    norm_num; ring
  · simp only [add_apply, zero_apply, smul_apply, smul_eq_mul, p0, p1, p2, EuclideanSpace.proj,
      PiLp.proj_apply, EuclideanSpace.single, PiLp.single_apply]
    norm_num; ring
  · simp [p0, p1, p2, EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.single]
  · simp [p0, p1, p2, EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.single]
  · simp [p0, p1, p2, EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.single]

private lemma neg_hamiltonianP1Grad_eq {v : ℝ} {st0 : EuclideanSpace ℝ (Fin 5)}
    {Lt : EuclideanSpace ℝ (Fin 5)} (hst0 : st0 0 ^ 2 + st0 1 ^ 2 ≠ 0) :
    -hamiltonianP1Grad v st0 0 Lt =
      !₂[adjointDx (st0 0) (st0 1) (-Lt 3) (-Lt 2) (Lt 4 / 2),
         adjointDy (st0 0) (st0 1) (-Lt 3) (-Lt 2) (Lt 4 / 2),
         0, 0, 0] := by
  let p0 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hconst : HasFDerivAt
      (fun _ : EuclideanSpace ℝ (Fin 5) ↦ Lt 0 * (v * Real.cos 0) + Lt 1 * (v * Real.sin 0))
      (0 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) st0 := hasFDerivAt_const _ _
  have hfish := hasFDerivAt_fisher_terms p0 p1 st0 hst0 (Lt 2) (Lt 3) (Lt 4)
  have hsum : HasFDerivAt (fun ξ ↦ hamiltonianP1 v ξ 0 Lt)
      (0 +
        (((2 * Lt 2 * p0 st0 * (p1 st0 ^ 2 - p0 st0 ^ 2) - 4 * Lt 3 * p0 st0 * p1 st0 ^ 2 +
            Lt 4 * p1 st0 * (p1 st0 ^ 2 - 3 * p0 st0 ^ 2)) / (p0 st0 ^ 2 + p1 st0 ^ 2) ^ 3) • p0 +
         ((-4 * Lt 2 * p0 st0 ^ 2 * p1 st0 + 2 * Lt 3 * p1 st0 * (p0 st0 ^ 2 - p1 st0 ^ 2) +
            Lt 4 * p0 st0 * (p0 st0 ^ 2 - 3 * p1 st0 ^ 2)) / (p0 st0 ^ 2 + p1 st0 ^ 2) ^ 3) • p1))
      st0 :=
    (hconst.add hfish).congr_of_eventuallyEq
      (Eventually.of_forall fun ξ ↦ by simp [hamiltonianP1, p0, p1]; ring)
  ext i
  rw [PiLp.neg_apply, hamiltonianP1Grad, toDual_symm_apply_coord, hsum.fderiv]
  fin_cases i
  · simp only [add_apply, zero_apply, smul_apply, smul_eq_mul, p0, p1, EuclideanSpace.proj,
      PiLp.proj_apply, EuclideanSpace.single, PiLp.single_apply, adjointDx]
    norm_num; ring
  · simp only [add_apply, zero_apply, smul_apply, smul_eq_mul, p0, p1, EuclideanSpace.proj,
      PiLp.proj_apply, EuclideanSpace.single, PiLp.single_apply, adjointDy]
    norm_num; ring
  · simp [p0, p1, EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.single]
  · simp [p0, p1, EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.single]
  · simp [p0, p1, EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.single]

/-- Expanded coordinate characterization of the `(P3)` adjoint system under non-collision. -/
theorem adjointP3_expanded_iff {tf v : ℝ} (htf : 0 < tf) (s lam : Fin 6 → W12Interval tf)
    (hnc : ∀ t ∈ Icc 0 tf, w12VecRep htf s t 0 ^ 2 + w12VecRep htf s t 1 ^ 2 ≠ 0) :
    IsAdjointP3 tf v s lam ↔
      let rep_s := w12VecRep htf s
      let rep_lam := w12VecRep htf lam
      let zb1 := rep_s tf 3
      let zb2 := rep_s tf 4
      let zb3 := rep_s tf 5
      (∀ t ∈ Icc 0 tf, rep_lam t 3 = -zb2 ∧ rep_lam t 4 = -zb1 ∧ rep_lam t 5 = 2 * zb3) ∧
      rep_lam tf 0 = 0 ∧ rep_lam tf 1 = 0 ∧ rep_lam tf 2 = 0 ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 tf),
        HasDerivAt (fun r ↦ rep_lam r 0) (adjointDx (rep_s t 0) (rep_s t 1) zb1 zb2 zb3) t ∧
        HasDerivAt (fun r ↦ rep_lam r 1) (adjointDy (rep_s t 0) (rep_s t 1) zb1 zb2 zb3) t ∧
        HasDerivAt (fun r ↦ rep_lam r 2)
          (v * (rep_lam t 0 * Real.sin (rep_s t 2) - rep_lam t 1 * Real.cos (rep_s t 2))) t := by
  dsimp only
  set rep_s := w12VecRep htf s
  set rep_lam := w12VecRep htf lam
  set zb1 := rep_s tf 3
  set zb2 := rep_s tf 4
  set zb3 := rep_s tf 5
  have hhd_lam := w12VecRep_ae_hasDerivAt htf lam
  constructor
  · rintro ⟨htf', htf_eq, hode⟩
    rw [terminalCostP3Grad_eq] at htf_eq
    have hi := fun i ↦ congrArg (fun z : EuclideanSpace ℝ (Fin 6) ↦ z i) htf_eq
    have htf0 : rep_lam tf 0 = 0 := hi 0
    have htf1 : rep_lam tf 1 = 0 := hi 1
    have htf2 : rep_lam tf 2 = 0 := hi 2
    have htf3 : rep_lam tf 3 = -zb2 := hi 3
    have htf4 : rep_lam tf 4 = -zb1 := hi 4
    have htf5 : rep_lam tf 5 = 2 * zb3 := hi 5
    have hgrad_zero : ∀ i ∈ ({3, 4, 5} : Finset (Fin 6)),
        (TauCeti.W1p.gradient (lam i) : ℝ → ℝ) =ᵐ[volume.restrict (Icc 0 tf)] 0 := by
      intro i hi_mem
      filter_upwards [hhd_lam, hode, ae_restrict_mem measurableSet_Icc] with t hdt hot htIcc
      have huniq := congrArg (fun z : EuclideanSpace ℝ (Fin 6) ↦ z i) (hdt.unique hot)
      rw [neg_hamiltonianP3Grad_eq (hnc t htIcc)] at huniq
      rcases Finset.mem_insert.mp hi_mem with rfl | hi_mem'
      · exact huniq
      · rcases Finset.mem_insert.mp hi_mem' with rfl | hi_mem''
        · exact huniq
        · rw [Finset.mem_singleton] at hi_mem''
          subst hi_mem''
          exact huniq
    have hz_const : ∀ t ∈ Icc 0 tf,
        rep_lam t 3 = -zb2 ∧ rep_lam t 4 = -zb1 ∧ rep_lam t 5 = 2 * zb3 := by
      intro t ht
      have hconst_i : ∀ i ∈ ({3, 4, 5} : Finset (Fin 6)),
          rep_lam t i = rep_lam tf i := fun i hi_mem ↦ by
        rw [w12VecRep_eq_sub_intervalIntegral htf lam i ht]
        have hint0 : ∫ τ in t..tf, TauCeti.W1p.gradient (lam i) τ = 0 := by
          rw [intervalIntegral.integral_of_le ht.2]
          have hae_sub :
              (TauCeti.W1p.gradient (lam i) : ℝ → ℝ) =ᵐ[volume.restrict (Ioc t tf)] 0 :=
            ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1))
              le_rfl) (hgrad_zero i hi_mem)
          rw [integral_congr_ae hae_sub]
          simp
        rw [hint0, sub_zero]
      exact ⟨(hconst_i 3 (by simp)).trans htf3, (hconst_i 4 (by simp)).trans htf4,
        (hconst_i 5 (by simp)).trans htf5⟩
    refine ⟨hz_const, htf0, htf1, htf2, ?_⟩
    filter_upwards [hode, ae_restrict_mem measurableSet_Icc] with t hot htIcc
    obtain ⟨hz3, hz4, hz5⟩ := hz_const t htIcc
    rw [neg_hamiltonianP3Grad_eq (hnc t htIcc), hz3, hz4, hz5] at hot
    have hcomp := hasDerivAt_euclideanSpace_iff.mp hot
    have h0' := hcomp 0
    have h1' := hcomp 1
    have h2' := hcomp 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg,
      mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h0' h1' h2'
    exact ⟨h0', h1', h2'⟩
  · rintro ⟨hz_const, htf0, htf1, htf2, hode012⟩
    refine ⟨htf, ?_, ?_⟩
    · have hz_tf := hz_const tf (right_mem_Icc.mpr htf.le)
      rw [terminalCostP3Grad_eq]
      ext i
      fin_cases i
      · exact htf0
      · exact htf1
      · exact htf2
      · exact hz_tf.1
      · exact hz_tf.2.1
      · exact hz_tf.2.2
    · have hderiv_const : ∀ i ∈ ({3, 4, 5} : Finset (Fin 6)),
          ∀ᵐ t ∂volume.restrict (Ioo 0 tf), HasDerivAt (fun r ↦ rep_lam r i) 0 t := by
        intro i hi_mem
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t htIoo
        have ht_nhds : Ioo 0 tf ∈ 𝓝 t := isOpen_Ioo.mem_nhds htIoo
        have hev : (fun r ↦ rep_lam r i) =ᶠ[𝓝 t] fun _ ↦ rep_lam tf i := by
          filter_upwards [ht_nhds] with r hr
          have hrIcc := Ioo_subset_Icc_self hr
          rcases Finset.mem_insert.mp hi_mem with rfl | hi_mem'
          · exact (hz_const r hrIcc).1.trans (hz_const tf (right_mem_Icc.mpr htf.le)).1.symm
          · rcases Finset.mem_insert.mp hi_mem' with rfl | hi_mem''
            · exact (hz_const r hrIcc).2.1.trans (hz_const tf (right_mem_Icc.mpr htf.le)).2.1.symm
            · rw [Finset.mem_singleton] at hi_mem''
              subst hi_mem''
              exact (hz_const r hrIcc).2.2.trans (hz_const tf (right_mem_Icc.mpr htf.le)).2.2.symm
        exact (hasDerivAt_const t (rep_lam tf i)).congr_of_eventuallyEq hev
      have hode_Ioo := ae_mono (le_of_eq restrict_Ioo_eq_restrict_Icc) hode012
      refine ae_mono (le_of_eq restrict_Ioo_eq_restrict_Icc.symm) ?_
      filter_upwards [hode_Ioo, hderiv_const 3 (by simp), hderiv_const 4 (by simp),
        hderiv_const 5 (by simp), ae_restrict_mem measurableSet_Ioo]
        with t ⟨ht0, ht1, ht2⟩ ht3 ht4 ht5 htIoo
      have htIcc := Ioo_subset_Icc_self htIoo
      obtain ⟨hz3, hz4, hz5⟩ := hz_const t htIcc
      have hgrad := neg_hamiltonianP3Grad_eq (v := v) (s0 := rep_s t) (L := rep_lam t)
        (hnc t htIcc)
      rw [hz3, hz4, hz5] at hgrad
      simp only [neg_neg, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at hgrad
      rw [hgrad]
      refine hasDerivAt_euclideanSpace_iff.mpr fun i ↦ ?_
      fin_cases i
      · exact ht0
      · exact ht1
      · exact ht2
      · exact ht3
      · exact ht4
      · exact ht5

/-- Expanded coordinate characterization of the `(P1)` adjoint system under non-collision. -/
theorem adjointP1_expanded_iff {tf v : ℝ} (htf : 0 < tf) (st lamt : Fin 5 → W12Interval tf)
    (hnc : ∀ t ∈ Icc 0 tf, w12VecRep htf st t 0 ^ 2 + w12VecRep htf st t 1 ^ 2 ≠ 0) :
    IsAdjointP1 tf v st lamt ↔
      let rep_st := w12VecRep htf st
      let rep_lamt := w12VecRep htf lamt
      let zb1 := rep_st tf 2
      let zb2 := rep_st tf 3
      let zb3 := rep_st tf 4
      (∀ t ∈ Icc 0 tf, rep_lamt t 2 = -zb2 ∧ rep_lamt t 3 = -zb1 ∧ rep_lamt t 4 = 2 * zb3) ∧
      rep_lamt tf 0 = 0 ∧ rep_lamt tf 1 = 0 ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 tf),
        HasDerivAt (fun r ↦ rep_lamt r 0) (adjointDx (rep_st t 0) (rep_st t 1) zb1 zb2 zb3) t ∧
        HasDerivAt (fun r ↦ rep_lamt r 1) (adjointDy (rep_st t 0) (rep_st t 1) zb1 zb2 zb3) t := by
  dsimp only
  set rep_st := w12VecRep htf st
  set rep_lamt := w12VecRep htf lamt
  set zb1 := rep_st tf 2
  set zb2 := rep_st tf 3
  set zb3 := rep_st tf 4
  have hhd_lamt := w12VecRep_ae_hasDerivAt htf lamt
  constructor
  · rintro ⟨htf', htf_eq, hode⟩
    rw [terminalCostP1Grad_eq] at htf_eq
    have hi := fun i ↦ congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z i) htf_eq
    have htf0 : rep_lamt tf 0 = 0 := hi 0
    have htf1 : rep_lamt tf 1 = 0 := hi 1
    have htf2 : rep_lamt tf 2 = -zb2 := hi 2
    have htf3 : rep_lamt tf 3 = -zb1 := hi 3
    have htf4 : rep_lamt tf 4 = 2 * zb3 := hi 4
    have hgrad_zero : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
        (TauCeti.W1p.gradient (lamt i) : ℝ → ℝ) =ᵐ[volume.restrict (Icc 0 tf)] 0 := by
      intro i hi_mem
      filter_upwards [hhd_lamt, hode, ae_restrict_mem measurableSet_Icc] with t hdt hot htIcc
      have huniq := congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z i) (hdt.unique hot)
      rw [neg_hamiltonianP1Grad_eq (hnc t htIcc)] at huniq
      rcases Finset.mem_insert.mp hi_mem with rfl | hi_mem'
      · exact huniq
      · rcases Finset.mem_insert.mp hi_mem' with rfl | hi_mem''
        · exact huniq
        · rw [Finset.mem_singleton] at hi_mem''
          subst hi_mem''
          exact huniq
    have hz_const : ∀ t ∈ Icc 0 tf,
        rep_lamt t 2 = -zb2 ∧ rep_lamt t 3 = -zb1 ∧ rep_lamt t 4 = 2 * zb3 := by
      intro t ht
      have hconst_i : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
          rep_lamt t i = rep_lamt tf i := fun i hi_mem ↦ by
        rw [w12VecRep_eq_sub_intervalIntegral htf lamt i ht]
        have hint0 : ∫ τ in t..tf, TauCeti.W1p.gradient (lamt i) τ = 0 := by
          rw [intervalIntegral.integral_of_le ht.2]
          have hae_sub :
              (TauCeti.W1p.gradient (lamt i) : ℝ → ℝ) =ᵐ[volume.restrict (Ioc t tf)] 0 :=
            ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1))
              le_rfl) (hgrad_zero i hi_mem)
          rw [integral_congr_ae hae_sub]
          simp
        rw [hint0, sub_zero]
      exact ⟨(hconst_i 2 (by simp)).trans htf2, (hconst_i 3 (by simp)).trans htf3,
        (hconst_i 4 (by simp)).trans htf4⟩
    refine ⟨hz_const, htf0, htf1, ?_⟩
    filter_upwards [hode, ae_restrict_mem measurableSet_Icc] with t hot htIcc
    obtain ⟨hz2, hz3, hz4⟩ := hz_const t htIcc
    rw [neg_hamiltonianP1Grad_eq (hnc t htIcc), hz2, hz3, hz4] at hot
    have hcomp := hasDerivAt_euclideanSpace_iff.mp hot
    have h0' := hcomp 0
    have h1' := hcomp 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg,
      mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h0' h1'
    exact ⟨h0', h1'⟩
  · rintro ⟨hz_const, htf0, htf1, hode01⟩
    refine ⟨htf, ?_, ?_⟩
    · have hz_tf := hz_const tf (right_mem_Icc.mpr htf.le)
      rw [terminalCostP1Grad_eq]
      ext i
      fin_cases i
      · exact htf0
      · exact htf1
      · exact hz_tf.1
      · exact hz_tf.2.1
      · exact hz_tf.2.2
    · have hderiv_const : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
          ∀ᵐ t ∂volume.restrict (Ioo 0 tf), HasDerivAt (fun r ↦ rep_lamt r i) 0 t := by
        intro i hi_mem
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t htIoo
        have ht_nhds : Ioo 0 tf ∈ 𝓝 t := isOpen_Ioo.mem_nhds htIoo
        have hev : (fun r ↦ rep_lamt r i) =ᶠ[𝓝 t] fun _ ↦ rep_lamt tf i := by
          filter_upwards [ht_nhds] with r hr
          have hrIcc := Ioo_subset_Icc_self hr
          rcases Finset.mem_insert.mp hi_mem with rfl | hi_mem'
          · exact (hz_const r hrIcc).1.trans (hz_const tf (right_mem_Icc.mpr htf.le)).1.symm
          · rcases Finset.mem_insert.mp hi_mem' with rfl | hi_mem''
            · exact (hz_const r hrIcc).2.1.trans (hz_const tf (right_mem_Icc.mpr htf.le)).2.1.symm
            · rw [Finset.mem_singleton] at hi_mem''
              subst hi_mem''
              exact (hz_const r hrIcc).2.2.trans (hz_const tf (right_mem_Icc.mpr htf.le)).2.2.symm
        exact (hasDerivAt_const t (rep_lamt tf i)).congr_of_eventuallyEq hev
      have hode_Ioo := ae_mono (le_of_eq restrict_Ioo_eq_restrict_Icc) hode01
      refine ae_mono (le_of_eq restrict_Ioo_eq_restrict_Icc.symm) ?_
      filter_upwards [hode_Ioo, hderiv_const 2 (by simp), hderiv_const 3 (by simp),
        hderiv_const 4 (by simp), ae_restrict_mem measurableSet_Ioo]
        with t ⟨ht0, ht1⟩ ht2 ht3 ht4 htIoo
      have htIcc := Ioo_subset_Icc_self htIoo
      obtain ⟨hz2, hz3, hz4⟩ := hz_const t htIcc
      have hgrad := neg_hamiltonianP1Grad_eq (v := v) (st0 := rep_st t) (Lt := rep_lamt t)
        (hnc t htIcc)
      rw [hz2, hz3, hz4] at hgrad
      simp only [neg_neg, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at hgrad
      rw [hgrad]
      refine hasDerivAt_euclideanSpace_iff.mpr fun i ↦ ?_
      fin_cases i
      · exact ht0
      · exact ht1
      · exact ht2
      · exact ht3
      · exact ht4

end HamiltoniansAndAdjoints

end Papers.arxiv_2103_02059
