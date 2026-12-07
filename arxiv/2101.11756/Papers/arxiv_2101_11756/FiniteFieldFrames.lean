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

public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.LinearAlgebra.SesquilinearForm.SigmaHermitian
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Finite Field Unitary Geometry, Frames, and Gerzon's Bound

Core definitions and Section 3 introductory propositions for Iverson–King–Mixon,
*A note on tight projective $2$-designs* (`arXiv:2101.11756v2`).

## Main declarations

- `Papers.arxiv_2101_11756.ffInner`, `Papers.arxiv_2101_11756.ffOrthogonal`,
  `Papers.arxiv_2101_11756.IsFFNondegenerate`, `Papers.arxiv_2101_11756.ffOrthProj`:
  standard $\sigma$-Hermitian form $\langle x, y \rangle = \sum_i \sigma(x_i) y_i$ on
  $\mathbb{F}_{q^2}^d$, orthogonal complement $V^\perp$, nondegeneracy $V \cap V^\perp = \{0\}$,
  and orthogonal projection onto $V$.
- `Papers.arxiv_2101_11756.IsFFTightFrame`, `Papers.arxiv_2101_11756.IsFFNTF`,
  `Papers.arxiv_2101_11756.IsFFETF`, `Papers.arxiv_2101_11756.IsFFEquiangularSystem`:
  $c$-tight frames, $(a, c)$-NTFs, $(a, b, c)$-ETFs, and $(a, b)$-equiangular systems over
  finite fields.
- `Papers.arxiv_2101_11756.prop_vanishing_frame_bound_redundancy`:
  a $0$-tight frame of size $n$ for a nondegenerate $V$ satisfies $2 \dim V \le n$.
- `Papers.arxiv_2101_11756.prop_parameter_relations`:
  $n a = c \dim V$ for $(a, c)$-NTFs and $a(c - a) = (n - 1)b$ for nonempty $(a, b, c)$-ETFs.
- `Papers.arxiv_2101_11756.prop_gerzon`:
  Gerzon's bound $n \le d^2$ for $(a, b)$-equiangular systems with $a^2 \neq b$, together with
  the equality characterizations for $a \neq 0$ and $a = 0$.

## Source correspondence

- `main.tex` (`arXiv:2101.11756v2`, Section 3 `L388-L460`):
  - `L394-L429`: Hermitian form, nondegeneracy, orthogonal projection, Definition 10 (`L402-L422`:
    $c$-tight frame, $(a, c)$-NTF, $(a, b, c)$-ETF, $(a, b)$-equiangular system), and
    `prop_tightFrame_eq_rankOneSum` (`L425-L429`).
  - Proposition 11 (`main.tex:433-436`):
    `prop_vanishing_frame_bound_redundancy`.
  - Proposition 12 (`main.tex:438-446`):
    `prop_parameter_relations_ntf`, `prop_parameter_relations_etf`, `prop_parameter_relations`.
  - Proposition 13 (`main.tex:448-460`): `prop_gerzon_bound`,
    `prop_gerzon_eq_nonzero`, `prop_gerzon_eq_zero`, `prop_gerzon`.

## Formalization Notes

In Proposition 12(b) (`main.tex:443-444`), $n > 0$ is tacitly assumed since the proof uses $[n]$
nonempty; for $n = 0$, $V = \perp$, an empty system vacuously satisfies $(a, b, c)$-ETF while
$a(c - a) = (n - 1)b$ may fail.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_11756

open scoped BigOperators

section FFHermitianDefs

/-- Canonical fixed subfield $K = \mathbb{F}_q \le \mathbb{F}_{q^2}$ of the quadratic involution
$\sigma$. -/
abbrev FFBase {E : Type*} [Field E] (σ : E →+* E) := σ.eqLocusField (RingHom.id E)

section BasicForm

variable {E : Type*} [Field E] (σ : E →+* E)

/-- Standard $\sigma$-Hermitian inner product $\langle x, y \rangle = \sum_{i} \sigma(x_i) y_i$
on `Fin d → E`, conjugate-linear in the first argument and linear in the second. -/
def ffInner {d : ℕ} (x y : Fin d → E) : E :=
  ∑ i : Fin d, σ (x i) * y i

theorem ffInner_def {d : ℕ} (x y : Fin d → E) :
    ffInner σ x y = ∑ i : Fin d, σ (x i) * y i := by rfl

@[simp, grind =]
theorem ffInner_zero_left {d : ℕ} (y : Fin d → E) : ffInner σ 0 y = 0 := by
  simp [ffInner_def]

@[simp, grind =]
theorem ffInner_zero_right {d : ℕ} (x : Fin d → E) : ffInner σ x 0 = 0 := by
  simp [ffInner_def]

theorem ffInner_add_left {d : ℕ} (x₁ x₂ y : Fin d → E) :
    ffInner σ (x₁ + x₂) y = ffInner σ x₁ y + ffInner σ x₂ y := by
  simp only [ffInner_def, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem ffInner_add_right {d : ℕ} (x y₁ y₂ : Fin d → E) :
    ffInner σ x (y₁ + y₂) = ffInner σ x y₁ + ffInner σ x y₂ := by
  simp only [ffInner_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem ffInner_smul_left {d : ℕ} (c : E) (x y : Fin d → E) :
    ffInner σ (c • x) y = σ c * ffInner σ x y := by
  simp only [ffInner_def, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]

theorem ffInner_smul_right {d : ℕ} (c : E) (x y : Fin d → E) :
    ffInner σ x (c • y) = c * ffInner σ x y := by
  simp only [ffInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem ffInner_neg_left {d : ℕ} (x y : Fin d → E) :
    ffInner σ (-x) y = -ffInner σ x y := by
  simp only [ffInner_def, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]

theorem ffInner_neg_right {d : ℕ} (x y : Fin d → E) :
    ffInner σ x (-y) = -ffInner σ x y := by
  simp only [ffInner_def, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Rank-one Hermitian outer product `x x^* := Matrix.rankOneHermitian σ x`. -/
abbrev ffOuter {d : ℕ} (x : Fin d → E) : Matrix (Fin d) (Fin d) E :=
  Matrix.rankOneHermitian σ x

theorem trace_ffOuter_mul_ffOuter {d : ℕ} (x y : Fin d → E) :
    (ffOuter σ x * ffOuter σ y).trace = ffInner σ x y * ffInner σ y x := by
  rw [Matrix.trace_rankOneHermitian_mul]
  simp only [dotProduct, Matrix.mulVec, Matrix.rankOneHermitian_apply, Function.comp_apply,
    ffInner_def]
  calc
    ∑ i : Fin d, σ (x i) * ∑ j : Fin d, y i * σ (y j) * x j
        = ∑ i : Fin d, (σ (x i) * y i) * ∑ j : Fin d, σ (y j) * x j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ i : Fin d, σ (x i) * y i) * ∑ j : Fin d, σ (y j) * x j := by
          rw [Finset.sum_mul]

theorem ffOuter_mulVec {d : ℕ} (x y : Fin d → E) :
    Matrix.mulVec (ffOuter σ x) y = ffInner σ x y • x := by
  ext i
  simp only [ffOuter, Matrix.mulVec, dotProduct, Matrix.rankOneHermitian_apply, Pi.smul_apply,
    smul_eq_mul, ffInner_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem ffOuter_mul_outer {d : ℕ} (x y : Fin d → E) :
    ffOuter σ x * ffOuter σ y = Matrix.of fun i j ↦ ffInner σ x y * (x i * σ (y j)) := by
  ext i j
  simp only [Matrix.mul_apply, ffOuter, Matrix.rankOneHermitian_apply, Matrix.of_apply,
    ffInner_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

theorem ffOuter_trace {d : ℕ} (x : Fin d → E) :
    (ffOuter σ x).trace = ffInner σ x x := by
  simp only [Matrix.trace, Matrix.diag_apply, ffOuter, Matrix.rankOneHermitian_apply, ffInner_def]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Orthogonal complement $V^\perp = \{x \in \mathbb{F}_{q^2}^d \mid \forall y \in V,\,
\langle x, y \rangle = 0\}$. -/
@[expose] def ffOrthogonal {d : ℕ} (V : Submodule E (Fin d → E)) : Submodule E (Fin d → E) where
  carrier := {x | ∀ y ∈ V, ffInner σ x y = 0}
  zero_mem' y _ := ffInner_zero_left σ y
  add_mem' hx hy y hyV := by rw [ffInner_add_left, hx y hyV, hy y hyV, add_zero]
  smul_mem' c x hx y hyV := by rw [ffInner_smul_left, hx y hyV, mul_zero]

theorem mem_ffOrthogonal_iff {d : ℕ} {V : Submodule E (Fin d → E)} {x : Fin d → E} :
    x ∈ ffOrthogonal σ V ↔ ∀ y ∈ V, ffInner σ x y = 0 := by rfl

/-- A subspace $V \le \mathbb{F}_{q^2}^d$ is *nondegenerate* if $V \cap V^\perp = \{0\}$. -/
@[expose] def IsFFNondegenerate {d : ℕ} (V : Submodule E (Fin d → E)) : Prop :=
  V ⊓ ffOrthogonal σ V = ⊥

theorem isFFNondegenerate_def {d : ℕ} (V : Submodule E (Fin d → E)) :
    IsFFNondegenerate σ V = (V ⊓ ffOrthogonal σ V = ⊥) := by rfl

@[simp, grind =]
theorem isFFNondegenerate_iff {d : ℕ} (V : Submodule E (Fin d → E)) :
    IsFFNondegenerate σ V ↔ V ⊓ ffOrthogonal σ V = ⊥ := by rfl

end BasicForm

section QuadInvForm

variable {E : Type*} [Field E] [Finite E] (σ : E →+* E) [FiniteField.IsQuadraticInvolution σ]

theorem ffInner_conj_symm {d : ℕ} (x y : Fin d → E) :
    σ (ffInner σ x y) = ffInner σ y x := by
  simp only [ffInner_def, map_sum, map_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinv := FiniteField.IsQuadraticInvolution.involutive (σ := σ) (x i)
  rw [hinv, mul_comm]

theorem ffInner_self_mem_base {d : ℕ} (x : Fin d → E) :
    ffInner σ x x ∈ FFBase σ := by
  rw [RingHom.mem_eqLocusField, RingHom.id_apply]
  exact ffInner_conj_symm σ x x

theorem ffInner_mul_conj_mem_base {d : ℕ} (x y : Fin d → E) :
    ffInner σ x y * ffInner σ y x ∈ FFBase σ := by
  rw [RingHom.mem_eqLocusField, RingHom.id_apply, map_mul, ffInner_conj_symm,
    ffInner_conj_symm, mul_comm]

/-- Nondegeneracy of the standard form on all of `E^d`. -/
theorem ffInner_nondegenerate {d : ℕ} {x : Fin d → E} (hx : ∀ y, ffInner σ x y = 0) :
    x = 0 := by
  ext i
  have h := hx (Pi.single i 1)
  simp only [ffInner_def, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at h
  have h0 := congrArg σ h
  rw [FiniteField.IsQuadraticInvolution.involutive (σ := σ) (x i), map_zero] at h0
  exact h0

/-- Ambient space $\mathbb{F}_{q^2}^d$ is always nondegenerate. -/
theorem isFFNondegenerate_top (d : ℕ) :
    IsFFNondegenerate σ (⊤ : Submodule E (Fin d → E)) := by
  rw [isFFNondegenerate_iff, eq_bot_iff]
  intro x ⟨_, hx⟩
  rw [Submodule.mem_bot]
  exact ffInner_nondegenerate σ fun y ↦ hx y trivial

/-- Dimension of $V^\perp$ satisfies $\dim V + \dim V^\perp = d$. -/
theorem finrank_add_finrank_ffOrthogonal {d : ℕ} (V : Submodule E (Fin d → E)) :
    Module.finrank E V + Module.finrank E (ffOrthogonal σ V) = d := by
  classical
  let Φ : (Fin d → E) →ₗ[E] Module.Dual E V :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ∑ i : Fin d, x i * y.1 i
          map_add' := fun y₁ y₂ ↦ by
            simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c y ↦ by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' := fun x₁ x₂ ↦ by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, add_mul,
          Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          Pi.smul_apply, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hsurj : Function.Surjective Φ := by
    intro φ
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (V' := E) φ
    refine ⟨fun i ↦ ψ (Pi.single i 1), ?_⟩
    ext ⟨y, hy⟩
    have hy_sum : y = ∑ i : Fin d, y i • Pi.single i (1 : E) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc
      Φ (fun i ↦ ψ (Pi.single i 1)) ⟨y, hy⟩
          = ∑ i : Fin d, ψ (Pi.single i 1) * y i := rfl
      _ = ψ (∑ i : Fin d, y i • Pi.single i (1 : E)) := by
            simp only [map_sum, map_smul, smul_eq_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ψ y := by rw [← hy_sum]
      _ = φ ⟨y, hy⟩ := by
            have := LinearMap.congr_fun hψ ⟨y, hy⟩
            simpa using this
  have hcard_ker : Nat.card (LinearMap.ker Φ) = Nat.card (ffOrthogonal σ V) := by
    refine Nat.card_congr ⟨fun ⟨x, hx⟩ ↦ ⟨fun i ↦ σ (x i), fun y hy ↦ ?_⟩,
      fun ⟨x, hx⟩ ↦ ⟨fun i ↦ σ (x i), ?_⟩, fun ⟨x, hx⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hmem := LinearMap.mem_ker.mp hx
      have hev := LinearMap.congr_fun hmem ⟨y, hy⟩
      have hrew : ffInner σ (fun i ↦ σ (x i)) y = ∑ i : Fin d, x i * y i := by
        simp only [ffInner_def]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [FiniteField.IsQuadraticInvolution.involutive (σ := σ)]
      rw [hrew]
      simpa [Φ] using hev
    · rw [LinearMap.mem_ker]; ext ⟨y, hy⟩
      have hrew : ∑ i : Fin d, σ (x i) * y i = ffInner σ x y := rfl
      simpa [Φ, hrew] using hx y hy
    · ext i; exact FiniteField.IsQuadraticInvolution.involutive (σ := σ) (x i)
    · ext i; exact FiniteField.IsQuadraticInvolution.involutive (σ := σ) (x i)
  have hfin_ker : Module.finrank E (LinearMap.ker Φ) = Module.finrank E (ffOrthogonal σ V) := by
    have h1 := Module.natCard_eq_pow_finrank (K := E) (V := LinearMap.ker Φ)
    have h2 := Module.natCard_eq_pow_finrank (K := E) (V := ffOrthogonal σ V)
    rw [hcard_ker, h2] at h1
    have hq : 1 < Nat.card E := by
      rw [FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := σ)]
      have := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
      nlinarith
    exact Nat.pow_right_injective hq h1.symm
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hfin_ker] at hrk
  have hdim : Module.finrank E (Fin d → E) = d := by simp
  omega

/-- For a nondegenerate subspace $V \le \mathbb{F}_{q^2}^d$, $V$ and $V^\perp$ form a direct
sum decomposition $V \oplus V^\perp = \mathbb{F}_{q^2}^d$. -/
theorem isCompl_ffOrthogonal {d : ℕ} {V : Submodule E (Fin d → E)}
    (hV : IsFFNondegenerate σ V) : IsCompl V (ffOrthogonal σ V) := by
  refine ⟨disjoint_iff.mpr hV, codisjoint_iff.mpr ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  have h := Submodule.finrank_sup_add_finrank_inf_eq V (ffOrthogonal σ V)
  rw [hV, finrank_bot, add_zero, finrank_add_finrank_ffOrthogonal] at h
  have hdim : Module.finrank E (Fin d → E) = d := by simp
  omega

/-- Orthogonal projection $P \colon \mathbb{F}_{q^2}^d \to \mathbb{F}_{q^2}^d$ onto a
nondegenerate subspace $V$, satisfying $Px \in V$ and $x - Px \in V^\perp$. -/
def ffOrthProj {d : ℕ} {V : Submodule E (Fin d → E)} (hV : IsFFNondegenerate σ V) :
    (Fin d → E) →ₗ[E] (Fin d → E) :=
  V.projection (ffOrthogonal σ V) (isCompl_ffOrthogonal σ hV)

theorem ffOrthProj_mem {d : ℕ} {V : Submodule E (Fin d → E)} (hV : IsFFNondegenerate σ V)
    (x : Fin d → E) : ffOrthProj σ hV x ∈ V :=
  Submodule.projection_apply_mem (isCompl_ffOrthogonal σ hV) x

theorem sub_ffOrthProj_mem_ffOrthogonal {d : ℕ} {V : Submodule E (Fin d → E)}
    (hV : IsFFNondegenerate σ V) (x : Fin d → E) :
    x - ffOrthProj σ hV x ∈ ffOrthogonal σ V := by
  rw [ffOrthProj, ← Submodule.projection_eq_self_sub_projection (isCompl_ffOrthogonal σ hV) x]
  exact Submodule.projection_apply_mem (isCompl_ffOrthogonal σ hV).symm x

theorem ffOrthProj_eq_self_of_mem {d : ℕ} {V : Submodule E (Fin d → E)}
    (hV : IsFFNondegenerate σ V) {x : Fin d → E} (hx : x ∈ V) :
    ffOrthProj σ hV x = x :=
  Submodule.projection_apply_of_mem_left (isCompl_ffOrthogonal σ hV) hx

theorem ffOrthProj_eq_zero_of_mem_ffOrthogonal {d : ℕ} {V : Submodule E (Fin d → E)}
    (hV : IsFFNondegenerate σ V) {x : Fin d → E} (hx : x ∈ ffOrthogonal σ V) :
    ffOrthProj σ hV x = 0 :=
  Submodule.projection_apply_of_mem_right (isCompl_ffOrthogonal σ hV) hx

theorem ffInner_ffOrthProj_right {d : ℕ} {V : Submodule E (Fin d → E)}
    (hV : IsFFNondegenerate σ V) {u : Fin d → E} (hu : u ∈ V) (x : Fin d → E) :
    ffInner σ u (ffOrthProj σ hV x) = ffInner σ u x := by
  have hdiff : ffInner σ u (x - ffOrthProj σ hV x) = 0 := by
    have hmem := sub_ffOrthProj_mem_ffOrthogonal σ hV x
    have h := congrArg σ (hmem u hu)
    rwa [ffInner_conj_symm, map_zero] at h
  have hdecomp : x - ffOrthProj σ hV x = x + -ffOrthProj σ hV x := sub_eq_add_neg x _
  rw [hdecomp, ffInner_add_right, ffInner_neg_right] at hdiff
  linear_combination -hdiff

/-- Matrix representation of the orthogonal projection $P$ onto $V$. -/
def ffOrthProjMatrix {d : ℕ} {V : Submodule E (Fin d → E)} (hV : IsFFNondegenerate σ V) :
    Matrix (Fin d) (Fin d) E :=
  LinearMap.toMatrix (Pi.basisFun E (Fin d)) (Pi.basisFun E (Fin d)) (ffOrthProj σ hV)

theorem ffOrthProjMatrix_mulVec {d : ℕ} {V : Submodule E (Fin d → E)}
    (hV : IsFFNondegenerate σ V) (x : Fin d → E) :
    Matrix.mulVec (ffOrthProjMatrix σ hV) x = ffOrthProj σ hV x := by
  simp [ffOrthProjMatrix]

theorem ffOrthProjMatrix_top (d : ℕ) :
    ffOrthProjMatrix σ (isFFNondegenerate_top σ d) = 1 := by
  ext i j
  have hcol : Matrix.mulVec (ffOrthProjMatrix σ (isFFNondegenerate_top σ d)) (Pi.single j 1) i =
      (1 : Matrix (Fin d) (Fin d) E) i j := by
    rw [ffOrthProjMatrix_mulVec, ffOrthProj_eq_self_of_mem σ (isFFNondegenerate_top σ d) trivial,
      Pi.single_apply, Matrix.one_apply, eq_comm]
  simpa [Matrix.mulVec_single_one] using hcol

theorem trace_ffOrthProjMatrix {d : ℕ} {V : Submodule E (Fin d → E)}
    (hV : IsFFNondegenerate σ V) :
    (ffOrthProjMatrix σ hV).trace = (Module.finrank E V : E) := by
  classical
  have htr : (ffOrthProjMatrix σ hV).trace = LinearMap.trace E (Fin d → E) (ffOrthProj σ hV) := by
    rw [ffOrthProjMatrix, LinearMap.trace_eq_matrix_trace E (Pi.basisFun E (Fin d))]
  rw [htr]
  let bV := Module.finBasis E V
  let bO := Module.finBasis E (ffOrthogonal σ V)
  let e : (↥V × ↥(ffOrthogonal σ V)) ≃ₗ[E] (Fin d → E) :=
    Submodule.prodEquivOfIsCompl V (ffOrthogonal σ V) (isCompl_ffOrthogonal σ hV)
  let bSum : Module.Basis (Fin (Module.finrank E V) ⊕ Fin (Module.finrank E (ffOrthogonal σ V)))
      E (Fin d → E) :=
    (bV.prod bO).map e
  rw [LinearMap.trace_eq_matrix_trace E bSum]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  rw [Fintype.sum_sum_type]
  have hVsum : ∑ i : Fin (Module.finrank E V), bSum.repr (ffOrthProj σ hV (bSum (Sum.inl i)))
      (Sum.inl i) = (Module.finrank E V : E) := by
    have hterm : ∀ i : Fin (Module.finrank E V),
        bSum.repr (ffOrthProj σ hV (bSum (Sum.inl i))) (Sum.inl i) = 1 := fun i ↦ by
      have hval : bSum (Sum.inl i) = (bV i : Fin d → E) := by
        simp [bSum, e]
      have hmem : bSum (Sum.inl i) ∈ V := by
        rw [hval]; exact (bV i).2
      rw [ffOrthProj_eq_self_of_mem σ hV hmem, bSum.repr_self, Finsupp.single_apply]
      simp
    simp [hterm]
  have hOsum : ∑ j : Fin (Module.finrank E (ffOrthogonal σ V)),
      bSum.repr (ffOrthProj σ hV (bSum (Sum.inr j))) (Sum.inr j) = 0 := by
    have hterm : ∀ j : Fin (Module.finrank E (ffOrthogonal σ V)),
        bSum.repr (ffOrthProj σ hV (bSum (Sum.inr j))) (Sum.inr j) = 0 := fun j ↦ by
      have hval : bSum (Sum.inr j) = (bO j : Fin d → E) := by
        simp [bSum, e]
      have hmem : bSum (Sum.inr j) ∈ ffOrthogonal σ V := by
        rw [hval]; exact (bO j).2
      rw [ffOrthProj_eq_zero_of_mem_ffOrthogonal σ hV hmem, map_zero, Finsupp.coe_zero,
        Pi.zero_apply]
    simp [hterm]
  rw [hVsum, hOsum, add_zero]

theorem ffOrthProjMatrix_isHermitian {d : ℕ} {V : Submodule E (Fin d → E)}
    (hV : IsFFNondegenerate σ V) :
    (ffOrthProjMatrix σ hV).IsSigmaHermitian σ := by
  refine Matrix.IsSigmaHermitian.ext fun i j ↦ ?_
  let ei : Fin d → E := Pi.single i 1
  let ej : Fin d → E := Pi.single j 1
  have hij : (ffOrthProjMatrix σ hV) i j = ffInner σ ei (ffOrthProj σ hV ej) := by
    have hej : Matrix.mulVec (ffOrthProjMatrix σ hV) ej i = (ffOrthProjMatrix σ hV) i j := by
      simp [ej, Matrix.mulVec_single]
    have hei : ffInner σ ei (ffOrthProj σ hV ej) = ffOrthProj σ hV ej i := by
      simp only [ffInner_def, ei, Pi.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hei, ← ffOrthProjMatrix_mulVec σ hV ej, hej]
  have hji : (ffOrthProjMatrix σ hV) j i = ffInner σ ej (ffOrthProj σ hV ei) := by
    have hei : Matrix.mulVec (ffOrthProjMatrix σ hV) ei j = (ffOrthProjMatrix σ hV) j i := by
      simp [ei, Matrix.mulVec_single]
    have hej : ffInner σ ej (ffOrthProj σ hV ei) = ffOrthProj σ hV ei j := by
      simp only [ffInner_def, ej, Pi.single_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hej, ← ffOrthProjMatrix_mulVec σ hV ei, hei]
  rw [hij, hji, ffInner_conj_symm]
  have hpi : ffInner σ (ffOrthProj σ hV ei) ej =
      ffInner σ (ffOrthProj σ hV ei) (ffOrthProj σ hV ej) := by
    have hdiff := sub_ffOrthProj_mem_ffOrthogonal σ hV ej
    have h0 := congrArg σ (hdiff (ffOrthProj σ hV ei) (ffOrthProj_mem σ hV ei))
    rw [ffInner_conj_symm, map_zero] at h0
    have hdecomp : ej - ffOrthProj σ hV ej = ej + -ffOrthProj σ hV ej := sub_eq_add_neg ej _
    rw [hdecomp, ffInner_add_right, ffInner_neg_right] at h0
    linear_combination h0
  have hpj : ffInner σ ei (ffOrthProj σ hV ej) =
      ffInner σ (ffOrthProj σ hV ei) (ffOrthProj σ hV ej) := by
    have hdiff := sub_ffOrthProj_mem_ffOrthogonal σ hV ei
    have h0 := hdiff (ffOrthProj σ hV ej) (ffOrthProj_mem σ hV ej)
    have hdecomp : ei - ffOrthProj σ hV ei = ei + -ffOrthProj σ hV ei := sub_eq_add_neg ei _
    rw [hdecomp, ffInner_add_left, ffInner_neg_left] at h0
    linear_combination h0
  rw [hpi, hpj]

end QuadInvForm

end FFHermitianDefs

/-! ### Frames, NTFs, ETFs, and Gerzon's Bound over Finite Fields -/

section FrameDefs

section BasicPreds

variable {E : Type*} [Field E] (σ : E →+* E)

/-- A finite sequence $\{x_k\}_{k \in [n]}$ in a nondegenerate subspace $V \le \mathbb{F}_{q^2}^d$
is a *$c$-tight frame* for $V$ with $c \in \mathbb{F}_q$ if $\mathrm{span}\{x_k\} = V$ and
$\sum_k \langle x_k, y \rangle x_k = c y$ for all $y \in V$. -/
@[expose] def IsFFTightFrame {d n : ℕ} (V : Submodule E (Fin d → E)) (c : E)
    (x : Fin n → Fin d → E) : Prop :=
  c ∈ FFBase σ ∧ (∀ k, x k ∈ V) ∧ Submodule.span E (Set.range x) = V ∧
    ∀ y ∈ V, ∑ k : Fin n, ffInner σ (x k) y • x k = c • y

theorem isFFTightFrame_def {d n : ℕ} (V : Submodule E (Fin d → E)) (c : E)
    (x : Fin n → Fin d → E) :
    IsFFTightFrame σ V c x =
      (c ∈ FFBase σ ∧ (∀ k, x k ∈ V) ∧ Submodule.span E (Set.range x) = V ∧
        ∀ y ∈ V, ∑ k : Fin n, ffInner σ (x k) y • x k = c • y) := by rfl

theorem isFFTightFrame_iff {d n : ℕ} (V : Submodule E (Fin d → E)) (c : E)
    (x : Fin n → Fin d → E) :
    IsFFTightFrame σ V c x ↔
      c ∈ FFBase σ ∧ (∀ k, x k ∈ V) ∧ Submodule.span E (Set.range x) = V ∧
        ∀ y ∈ V, ∑ k : Fin n, ffInner σ (x k) y • x k = c • y := by rfl

/-- An $(a, c)$-equal-norm tight frame (NTF) for $V$: a $c$-tight frame with $a \in \mathbb{F}_q$
and $\langle x_k, x_k \rangle = a$ for all $k \in [n]$. -/
@[expose] def IsFFNTF {d n : ℕ} (V : Submodule E (Fin d → E)) (a c : E) (x : Fin n → Fin d → E) :
    Prop :=
  a ∈ FFBase σ ∧ IsFFTightFrame σ V c x ∧ ∀ k : Fin n, ffInner σ (x k) (x k) = a

theorem isFFNTF_def {d n : ℕ} (V : Submodule E (Fin d → E)) (a c : E) (x : Fin n → Fin d → E) :
    IsFFNTF σ V a c x =
      (a ∈ FFBase σ ∧ IsFFTightFrame σ V c x ∧ ∀ k : Fin n, ffInner σ (x k) (x k) = a) := by rfl

theorem isFFNTF_iff {d n : ℕ} (V : Submodule E (Fin d → E)) (a c : E) (x : Fin n → Fin d → E) :
    IsFFNTF σ V a c x ↔
      a ∈ FFBase σ ∧ IsFFTightFrame σ V c x ∧ ∀ k : Fin n, ffInner σ (x k) (x k) = a := by rfl

/-- An $(a, b, c)$-equiangular tight frame (ETF) for $V$: an $(a, c)$-NTF with $b \in \mathbb{F}_q$
and $\langle x_k, x_\ell \rangle \langle x_\ell, x_k \rangle = b$ for all $k \neq \ell$. -/
@[expose] def IsFFETF {d n : ℕ} (V : Submodule E (Fin d → E)) (a b c : E) (x : Fin n → Fin d → E) :
    Prop :=
  b ∈ FFBase σ ∧ IsFFNTF σ V a c x ∧
    ∀ k ℓ : Fin n, k ≠ ℓ → ffInner σ (x k) (x ℓ) * ffInner σ (x ℓ) (x k) = b

theorem isFFETF_def {d n : ℕ} (V : Submodule E (Fin d → E)) (a b c : E)
    (x : Fin n → Fin d → E) :
    IsFFETF σ V a b c x =
      (b ∈ FFBase σ ∧ IsFFNTF σ V a c x ∧
        ∀ k ℓ : Fin n, k ≠ ℓ → ffInner σ (x k) (x ℓ) * ffInner σ (x ℓ) (x k) = b) := by rfl

theorem isFFETF_iff {d n : ℕ} (V : Submodule E (Fin d → E)) (a b c : E)
    (x : Fin n → Fin d → E) :
    IsFFETF σ V a b c x ↔
      b ∈ FFBase σ ∧ IsFFNTF σ V a c x ∧
        ∀ k ℓ : Fin n, k ≠ ℓ → ffInner σ (x k) (x ℓ) * ffInner σ (x ℓ) (x k) = b := by rfl

/-- An $(a, b)$-equiangular system in $V$: vectors in $V$ satisfying constant squared norm $a$ and
constant pairwise angle $b$ (without necessarily spanning $V$ or forming a tight frame). -/
@[expose] def IsFFEquiangularSystem {d n : ℕ} (V : Submodule E (Fin d → E)) (a b : E)
    (x : Fin n → Fin d → E) : Prop :=
  a ∈ FFBase σ ∧ b ∈ FFBase σ ∧ (∀ k : Fin n, x k ∈ V) ∧
    (∀ k : Fin n, ffInner σ (x k) (x k) = a) ∧
    (∀ k ℓ : Fin n, k ≠ ℓ → ffInner σ (x k) (x ℓ) * ffInner σ (x ℓ) (x k) = b)

theorem isFFEquiangularSystem_def {d n : ℕ} (V : Submodule E (Fin d → E)) (a b : E)
    (x : Fin n → Fin d → E) :
    IsFFEquiangularSystem σ V a b x =
      (a ∈ FFBase σ ∧ b ∈ FFBase σ ∧ (∀ k : Fin n, x k ∈ V) ∧
        (∀ k : Fin n, ffInner σ (x k) (x k) = a) ∧
        (∀ k ℓ : Fin n, k ≠ ℓ → ffInner σ (x k) (x ℓ) * ffInner σ (x ℓ) (x k) = b)) := by rfl

theorem isFFEquiangularSystem_iff {d n : ℕ} (V : Submodule E (Fin d → E)) (a b : E)
    (x : Fin n → Fin d → E) :
    IsFFEquiangularSystem σ V a b x ↔
      a ∈ FFBase σ ∧ b ∈ FFBase σ ∧ (∀ k : Fin n, x k ∈ V) ∧
        (∀ k : Fin n, ffInner σ (x k) (x k) = a) ∧
        (∀ k ℓ : Fin n, k ≠ ℓ → ffInner σ (x k) (x ℓ) * ffInner σ (x ℓ) (x k) = b) := by rfl

theorem IsFFETF.toEquiangularSystem {d n : ℕ} {V : Submodule E (Fin d → E)} {a b c : E}
    {x : Fin n → Fin d → E} (hx : IsFFETF σ V a b c x) :
    IsFFEquiangularSystem σ V a b x :=
  ⟨hx.2.1.1, hx.1, hx.2.1.2.1.2.1, hx.2.1.2.2, hx.2.2⟩

/-- When $c \neq 0$, the tight-frame identity $\sum_k \langle x_k, y \rangle x_k = c y$ for all
$y \in V$ automatically implies $\mathrm{span}\{x_k\} = V$. -/
theorem span_eq_of_tight_sum_ne_zero {d n : ℕ} {V : Submodule E (Fin d → E)} {c : E} (hc : c ≠ 0)
    {x : Fin n → Fin d → E} (hxV : ∀ k, x k ∈ V)
    (hsum : ∀ y ∈ V, ∑ k : Fin n, ffInner σ (x k) y • x k = c • y) :
    Submodule.span E (Set.range x) = V := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨k, rfl⟩; exact hxV k
  · intro y hyV
    have h := hsum y hyV
    have hmem : ∑ k : Fin n, ffInner σ (x k) y • x k ∈ Submodule.span E (Set.range x) :=
      Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [h] at hmem
    have hy_eq : y = c⁻¹ • (c • y) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hy_eq]
    exact Submodule.smul_mem _ _ hmem

end BasicPreds

section QuadInvFrames

variable {E : Type*} [Field E] [Finite E] (σ : E →+* E) [FiniteField.IsQuadraticInvolution σ]

/-- Equivalence between the tight-frame equation $\sum_k \langle x_k, y \rangle x_k = c y$ on
$V$ and the rank-one outer-product matrix identity $\sum_k x_k x_k^* = c P$, where $P$ is the
orthogonal projection matrix onto the nondegenerate subspace $V$. -/
theorem prop_tightFrame_eq_rankOneSum {d n : ℕ} {V : Submodule E (Fin d → E)}
    (hV : IsFFNondegenerate σ V) (c : E) {x : Fin n → Fin d → E} (hxV : ∀ k, x k ∈ V) :
    (∀ y ∈ V, ∑ k : Fin n, ffInner σ (x k) y • x k = c • y) ↔
      ∑ k : Fin n, ffOuter σ (x k) = c • ffOrthProjMatrix σ hV := by
  constructor
  · intro hsum
    apply Matrix.ext_of_mulVec_single
    intro j
    let ej : Fin d → E := Pi.single j 1
    change Matrix.mulVec (∑ k : Fin n, ffOuter σ (x k)) ej =
        Matrix.mulVec (c • ffOrthProjMatrix σ hV) ej
    rw [Matrix.sum_mulVec, Matrix.smul_mulVec, ffOrthProjMatrix_mulVec]
    simp_rw [ffOuter_mulVec]
    have hproj := hsum (ffOrthProj σ hV ej) (ffOrthProj_mem σ hV ej)
    have hinner : ∀ k : Fin n, ffInner σ (x k) ej = ffInner σ (x k) (ffOrthProj σ hV ej) :=
      fun k ↦ (ffInner_ffOrthProj_right σ hV (hxV k) ej).symm
    simp_rw [hinner]
    exact hproj
  · intro hmat y hyV
    have hmul := congrArg (fun M : Matrix (Fin d) (Fin d) E ↦ Matrix.mulVec M y) hmat
    rw [Matrix.sum_mulVec, Matrix.smul_mulVec, ffOrthProjMatrix_mulVec,
      ffOrthProj_eq_self_of_mem σ hV hyV] at hmul
    simpa only [ffOuter_mulVec] using hmul

end QuadInvFrames

end FrameDefs

section SectionThreeProps

section BaseSubspaces

variable {E : Type*} [Field E] (σ : E →+* E)

/-- The $K$-subspace of traceless $\sigma$-Hermitian $d \times d$ matrices:
$\{X \in \mathbb{F}_{q^2}^{d \times d} \mid X^* = X,\ \mathrm{tr}(X) = 0\}$. -/
@[expose] def ffTracelessHermitianSubmodule (d : ℕ) :
    Submodule (FFBase σ) (Matrix (Fin d) (Fin d) E) where
  carrier := {A | A.IsSigmaHermitian σ ∧ A.trace = 0}
  zero_mem' := ⟨Matrix.isSigmaHermitian_zero σ, Matrix.trace_zero _ _⟩
  add_mem' hA hB := ⟨hA.1.add hB.1, by rw [Matrix.trace_add, hA.2, hB.2, add_zero]⟩
  smul_mem' c A hA := ⟨hA.1.smul_of_map_eq c.2, by
    rw [Subfield.smul_def, Matrix.trace_smul, hA.2, smul_zero]⟩

theorem mem_ffTracelessHermitianSubmodule_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) E} :
    A ∈ ffTracelessHermitianSubmodule σ d ↔ A.IsSigmaHermitian σ ∧ A.trace = 0 := by rfl

/-- Parameter identity for a nonempty $(a, b, c)$-equiangular tight frame:
$a (c - a) = (n - 1) b$ in $E$. -/
theorem prop_parameter_relations_etf {d n : ℕ} (hn : 0 < n) {V : Submodule E (Fin d → E)}
    {a b c : E} {x : Fin n → Fin d → E} (hx : IsFFETF σ V a b c x) :
    a * (c - a) = ((n - 1 : ℕ) : E) * b := by
  let k₀ : Fin n := ⟨0, hn⟩
  have htight := hx.2.1.2.1.2.2.2 (x k₀) (hx.2.1.2.1.2.1 k₀)
  have hinner := congrArg (fun v ↦ ffInner σ (x k₀) v) htight
  simp only [ffInner_smul_right, hx.2.1.2.2 k₀] at hinner
  have hsum : ffInner σ (x k₀) (∑ k : Fin n, ffInner σ (x k) (x k₀) • x k) =
      ∑ k : Fin n, ffInner σ (x k) (x k₀) * ffInner σ (x k₀) (x k) := by
    have hadd : ∀ s : Finset (Fin n),
        ffInner σ (x k₀) (∑ k ∈ s, ffInner σ (x k) (x k₀) • x k) =
          ∑ k ∈ s, ffInner σ (x k) (x k₀) * ffInner σ (x k₀) (x k) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hks ih =>
        rw [Finset.sum_insert hks, Finset.sum_insert hks, ffInner_add_right, ffInner_smul_right, ih]
    exact hadd Finset.univ
  rw [hsum] at hinner
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hx.2.1.2.2 k₀] at hinner
  have herase : ∑ k ∈ Finset.univ.erase k₀, ffInner σ (x k) (x k₀) * ffInner σ (x k₀) (x k) =
      ((n - 1 : ℕ) : E) * b := by
    have hterm : ∀ k ∈ Finset.univ.erase k₀,
        ffInner σ (x k) (x k₀) * ffInner σ (x k₀) (x k) = b := fun k hk ↦
      hx.2.2 k k₀ (Finset.ne_of_mem_erase hk)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k₀),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [herase] at hinner
  calc
    a * (c - a) = c * a - a * a := by ring
    _ = (a * a + ((n - 1 : ℕ) : E) * b) - a * a := by rw [← hinner]
    _ = ((n - 1 : ℕ) : E) * b := by ring

/-- Auxiliary linear-relation characterization for `{x_k x_k^*}_{k ∈ [n]}` of an
`(a, b)`-equiangular system: if `∑ ℓ, (c ℓ : E) • x_ℓ x_ℓ^* = 0` for `c : Fin n → K`, then
`a * ∑ ℓ, c ℓ = 0` and `(a^2 - b) * c k + b * ∑ ℓ, c ℓ = 0` for every `k`. -/
private lemma gerzon_coeff_equation {d n : ℕ} {V : Submodule E (Fin d → E)} {a b : E}
    {x : Fin n → Fin d → E} (hx : IsFFEquiangularSystem σ V a b x) (c : Fin n → FFBase σ)
    (hc : ∑ ℓ : Fin n, (c ℓ : E) • ffOuter σ (x ℓ) = 0) :
    (a * ∑ ℓ : Fin n, (c ℓ : E) = 0) ∧
      (∀ k : Fin n, (a ^ 2 - b) * (c k : E) + b * ∑ ℓ : Fin n, (c ℓ : E) = 0) := by
  refine ⟨?_, ?_⟩
  · have htr := congrArg Matrix.trace hc
    rw [Matrix.trace_sum, Matrix.trace_zero] at htr
    simp only [Matrix.trace_smul, smul_eq_mul, ffOuter_trace, hx.2.2.2.1] at htr
    rw [← Finset.sum_mul, mul_comm] at htr
    exact htr
  · intro k
    have hmul := congrArg (fun M ↦ Matrix.trace (ffOuter σ (x k) * M)) hc
    rw [Matrix.mul_zero, Matrix.trace_zero, Matrix.mul_sum, Matrix.trace_sum] at hmul
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_ffOuter_mul_ffOuter] at hmul
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hx.2.2.2.1 k] at hmul
    have herase : ∑ ℓ ∈ Finset.univ.erase k,
        (c ℓ : E) * (ffInner σ (x k) (x ℓ) * ffInner σ (x ℓ) (x k)) =
          b * ∑ ℓ ∈ Finset.univ.erase k, (c ℓ : E) := by
      have hterm : ∀ ℓ ∈ Finset.univ.erase k,
          (c ℓ : E) * (ffInner σ (x k) (x ℓ) * ffInner σ (x ℓ) (x k)) = b * (c ℓ : E) :=
        fun ℓ hℓ ↦ by rw [hx.2.2.2.2 k ℓ (Finset.ne_of_mem_erase hℓ).symm, mul_comm]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum_split : ∑ ℓ : Fin n, (c ℓ : E) =
        (c k : E) + ∑ ℓ ∈ Finset.univ.erase k, (c ℓ : E) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
    rw [herase] at hmul
    linear_combination hmul + b * hsum_split

end BaseSubspaces

variable {E : Type*} [Field E] [Finite E] (σ : E →+* E) [FiniteField.IsQuadraticInvolution σ]

/-- Vanishing frame-bound redundancy: if $V \le E^d$ is nondegenerate and $\{x_k\}_{k \in [n]}$ is
a $0$-tight frame for $V$, then $2 \dim_E V \le n$. -/
theorem prop_vanishing_frame_bound_redundancy {d n : ℕ} {V : Submodule E (Fin d → E)}
    (hV : IsFFNondegenerate σ V) {x : Fin n → Fin d → E} (hx : IsFFTightFrame σ V 0 x) :
    2 * Module.finrank E V ≤ n := by
  classical
  let S : (Fin n → E) →ₗ[E] V :=
    { toFun := fun c ↦ ⟨∑ k : Fin n, c k • x k,
        Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hx.2.1 k)⟩
      map_add' := fun c₁ c₂ ↦ by
        ext i; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        ext i; simp [smul_smul, Finset.smul_sum] }
  have hS_surj : Function.Surjective S := by
    rintro ⟨y, hyV⟩
    rw [← hx.2.2.1, Submodule.mem_span_range_iff_exists_fun] at hyV
    obtain ⟨c, hc⟩ := hyV
    exact ⟨c, Subtype.ext hc⟩
  let A : V →ₗ[E] (Fin n → E) :=
    { toFun := fun y k ↦ ffInner σ (x k) y.1
      map_add' := fun y₁ y₂ ↦ by ext k; exact ffInner_add_right σ (x k) y₁.1 y₂.1
      map_smul' := fun r y ↦ by ext k; exact ffInner_smul_right σ r (x k) y.1 }
  have hA_inj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨y, hyV⟩ hy0
    ext i
    have hk : ∀ k : Fin n, ffInner σ (x k) y = 0 := fun k ↦ congrFun hy0 k
    have hy_orth : y ∈ ffOrthogonal σ V := by
      intro z hz
      rw [← hx.2.2.1, Submodule.mem_span_range_iff_exists_fun] at hz
      obtain ⟨c, hc⟩ := hz
      rw [← hc]
      calc
        ffInner σ y (∑ k : Fin n, c k • x k)
            = σ (ffInner σ (∑ k : Fin n, c k • x k) y) := (ffInner_conj_symm σ _ _).symm
        _ = σ (∑ k : Fin n, σ (c k) * ffInner σ (x k) y) := by
              congr 1
              simp_rw [ffInner_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
                map_mul, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by simp [hk]
    have hbot : y ∈ V ⊓ ffOrthogonal σ V := ⟨hyV, hy_orth⟩
    rw [hV, Submodule.mem_bot] at hbot
    exact congrFun hbot i
  have hA_le_ker : LinearMap.range A ≤ LinearMap.ker S := by
    rintro _ ⟨⟨y, hyV⟩, rfl⟩
    rw [LinearMap.mem_ker]
    ext i
    have h0 := hx.2.2.2 y hyV
    rw [zero_smul] at h0
    exact congrFun h0 i
  have hrk_A : Module.finrank E (LinearMap.range A) = Module.finrank E V :=
    LinearMap.finrank_range_of_inj hA_inj
  have hrk_S := LinearMap.finrank_range_add_finrank_ker S
  rw [LinearMap.range_eq_top.mpr hS_surj, finrank_top] at hrk_S
  have hle_ker : Module.finrank E (LinearMap.range A) ≤ Module.finrank E (LinearMap.ker S) :=
    Submodule.finrank_mono hA_le_ker
  have hn : Module.finrank E (Fin n → E) = n := by simp
  omega

/-- Parameter identity for an $(a, c)$-equal-norm tight frame on a nondegenerate subspace $V$:
$n a = c \dim_E V$ in $E$. -/
theorem prop_parameter_relations_ntf {d n : ℕ} {V : Submodule E (Fin d → E)}
    (hV : IsFFNondegenerate σ V) {a c : E} {x : Fin n → Fin d → E} (hx : IsFFNTF σ V a c x) :
    (n : E) * a = c * (Module.finrank E V : E) := by
  have hmat := (prop_tightFrame_eq_rankOneSum σ hV c hx.2.1.2.1).mp hx.2.1.2.2.2
  have htr := congrArg Matrix.trace hmat
  rw [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, trace_ffOrthProjMatrix σ hV] at htr
  simp_rw [ffOuter_trace, hx.2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at htr
  exact htr

/-- Combined parameter identities for an $(a, c)$-equal-norm tight frame and a nonempty
$(a, b, c)$-equiangular tight frame on a nondegenerate subspace $V \le E^d$. -/
theorem prop_parameter_relations {d n : ℕ} {V : Submodule E (Fin d → E)}
    (hV : IsFFNondegenerate σ V) {a b c : E} {x : Fin n → Fin d → E} :
    (IsFFNTF σ V a c x → (n : E) * a = c * (Module.finrank E V : E)) ∧
      (0 < n → IsFFETF σ V a b c x → a * (c - a) = ((n - 1 : ℕ) : E) * b) :=
  ⟨fun h ↦ prop_parameter_relations_ntf σ hV h, fun hn h ↦ prop_parameter_relations_etf σ hn h⟩

/-- Dimension of the $K$-subspace of $\sigma$-Hermitian $d \times d$ matrices is $d^2$. -/
theorem finrank_hermitianSubmodule {d : ℕ} :
    Module.finrank (FFBase σ) (Matrix.hermitianSubmodule σ (Fin d)) = d ^ 2 := by
  classical
  obtain ⟨θ, hθ⟩ :=
    RingHom.exists_notMem_eqLocusField (FiniteField.IsQuadraticInvolution.ne_id (σ := σ))
  have hθ_ne : θ - σ θ ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hθ (RingHom.mem_eqLocusField.mpr h.symm)
  let equiv : (↥(Matrix.hermitianSubmodule σ (Fin d)) × ↥(Matrix.hermitianSubmodule σ (Fin d)))
      ≃ₗ[FFBase σ] Matrix (Fin d) (Fin d) E :=
    { toFun := fun p ↦ p.1.1 + θ • p.2.1
      invFun := fun A ↦
        let A1 : Matrix (Fin d) (Fin d) E := (θ - σ θ)⁻¹ • (θ • A.sigmaConjTranspose σ - σ θ • A)
        let A2 : Matrix (Fin d) (Fin d) E := (θ - σ θ)⁻¹ • (A - A.sigmaConjTranspose σ)
        have h1 : A1.IsSigmaHermitian σ := by
          refine Matrix.IsSigmaHermitian.ext fun i j ↦ ?_
          simp only [A1, Matrix.smul_apply, Matrix.sub_apply, Matrix.sigmaConjTranspose_apply,
            smul_eq_mul, map_mul, map_sub, map_inv₀]
          have hσθ : σ (σ θ) = θ := FiniteField.IsQuadraticInvolution.involutive (σ := σ) θ
          have hσA : σ (σ (A i j)) = A i j :=
            FiniteField.IsQuadraticInvolution.involutive (σ := σ) (A i j)
          rw [hσθ, hσA, ← neg_sub θ (σ θ), inv_neg]
          ring
        have h2 : A2.IsSigmaHermitian σ := by
          refine Matrix.IsSigmaHermitian.ext fun i j ↦ ?_
          simp only [A2, Matrix.smul_apply, Matrix.sub_apply, Matrix.sigmaConjTranspose_apply,
            smul_eq_mul, map_mul, map_sub, map_inv₀]
          have hσθ : σ (σ θ) = θ := FiniteField.IsQuadraticInvolution.involutive (σ := σ) θ
          have hσA : σ (σ (A i j)) = A i j :=
            FiniteField.IsQuadraticInvolution.involutive (σ := σ) (A i j)
          rw [hσθ, hσA, ← neg_sub θ (σ θ), inv_neg]
          ring
        (⟨A1, h1⟩, ⟨A2, h2⟩)
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, smul_add]
        module
      map_smul' := fun k p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_add,
          Subfield.smul_def, RingHom.id_apply]
        ext i j; simp; ring
      left_inv := fun ⟨⟨X, hX⟩, ⟨Y, hY⟩⟩ ↦ by
        ext i j
        · simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.sigmaConjTranspose_apply,
            Matrix.add_apply, smul_eq_mul, map_add, map_mul, hX.apply i j, hY.apply i j]
          field_simp [hθ_ne]
          ring
        · simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.sigmaConjTranspose_apply,
            Matrix.add_apply, smul_eq_mul, map_add, map_mul, hX.apply i j, hY.apply i j]
          field_simp [hθ_ne]
          ring
      right_inv := fun A ↦ by
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.sigmaConjTranspose_apply, smul_eq_mul]
        field_simp [hθ_ne]
        ring }
  have hfin := equiv.finrank_eq
  rw [Module.finrank_prod, ← two_mul] at hfin
  have hME : Module.finrank (FFBase σ) (Matrix (Fin d) (Fin d) E) = 2 * d ^ 2 := by
    have hmat := Module.finrank_mul_finrank (FFBase σ) E (Matrix (Fin d) (Fin d) E)
    rw [FiniteField.IsQuadraticInvolution.finrank_eqLocusField_eq_two (σ := σ),
      Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hmat
    calc
      Module.finrank (FFBase σ) (Matrix (Fin d) (Fin d) E) = 2 * (d * d) := hmat.symm
      _ = 2 * d ^ 2 := by ring
  omega

/-- Dimension of the $K$-subspace of traceless $\sigma$-Hermitian $d \times d$ matrices is
$d^2 - 1$ for $0 < d$. -/
theorem finrank_ffTracelessHermitianSubmodule {d : ℕ} (hd : 0 < d) :
    Module.finrank (FFBase σ) (ffTracelessHermitianSubmodule σ d) = d ^ 2 - 1 := by
  classical
  have htr_mem : ∀ A : ↥(Matrix.hermitianSubmodule σ (Fin d)), A.1.trace ∈ FFBase σ := fun A ↦ by
    rw [RingHom.mem_eqLocusField, RingHom.id_apply, Matrix.trace, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact A.2.apply i i
  let trMap : ↥(Matrix.hermitianSubmodule σ (Fin d)) →ₗ[FFBase σ] ↥(FFBase σ) :=
    { toFun := fun A ↦ ⟨A.1.trace, htr_mem A⟩
      map_add' := fun A B ↦ by ext; simp [Matrix.trace_add]
      map_smul' := fun c A ↦ by ext; simp [Subfield.smul_def, Matrix.trace_smul] }
  have hsurj : Function.Surjective trMap := by
    intro k
    let D : Matrix (Fin d) (Fin d) E := Matrix.single ⟨0, hd⟩ ⟨0, hd⟩ (k : E)
    have hD : D.IsSigmaHermitian σ := by
      refine Matrix.IsSigmaHermitian.ext fun i j ↦ ?_
      simp only [D, Matrix.single_apply]
      split_ifs with h1 h2 h2
      · exact k.2
      · exfalso; exact h2 ⟨h1.2, h1.1⟩
      · exfalso; exact h1 ⟨h2.2, h2.1⟩
      · exact map_zero σ
    refine ⟨⟨D, hD⟩, ?_⟩
    ext
    simp only [trMap, LinearMap.coe_mk, AddHom.coe_mk, D, Matrix.trace, Matrix.diag_apply,
      Matrix.single_apply]
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp
    · intro i _ hi
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hi
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hker_eq : Nat.card (LinearMap.ker trMap) = Nat.card (ffTracelessHermitianSubmodule σ d) := by
    refine Nat.card_congr ⟨fun ⟨A, hA⟩ ↦ ⟨A.1, A.2, Subtype.ext_iff.mp hA⟩,
      fun ⟨A, hA⟩ ↦ ⟨⟨A, hA.1⟩, Subtype.ext hA.2⟩, fun ⟨⟨_, _⟩, _⟩ ↦ rfl,
      fun ⟨_, _⟩ ↦ rfl⟩
  have hfin_ker : Module.finrank (FFBase σ) (LinearMap.ker trMap) =
      Module.finrank (FFBase σ) (ffTracelessHermitianSubmodule σ d) := by
    have h1 := Module.natCard_eq_pow_finrank (K := FFBase σ) (V := LinearMap.ker trMap)
    have h2 := Module.natCard_eq_pow_finrank (K := FFBase σ)
      (V := ffTracelessHermitianSubmodule σ d)
    rw [hker_eq, h2] at h1
    exact Nat.pow_right_injective (FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField
      (σ := σ)) h1.symm
  have hrk := LinearMap.finrank_range_add_finrank_ker trMap
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hfin_ker,
    finrank_hermitianSubmodule] at hrk
  omega

/-- Gerzon's bound over finite fields: if $\{x_k\}_{k \in [n]}$ is an $(a, b)$-equiangular system
in $E^d$ ($0 < d$) with $a^2 \neq b$, then $n \le d^2$. -/
theorem prop_gerzon_bound {d n : ℕ} (hd : 0 < d) {a b : E} (hab : a ^ 2 ≠ b)
    {x : Fin n → Fin d → E}
    (hx : IsFFEquiangularSystem σ (⊤ : Submodule E (Fin d → E)) a b x) :
    n ≤ d ^ 2 := by
  classical
  let K := FFBase σ
  let H := Matrix.hermitianSubmodule σ (Fin d)
  let v : Fin n → H := fun k ↦
    ⟨ffOuter σ (x k),
      Matrix.isSigmaHermitian_rankOneHermitian
        (FiniteField.IsQuadraticInvolution.involutive (σ := σ)) (x k)⟩
  by_cases ha : a = 0
  · subst ha
    have hbd : b ≠ 0 := by
      intro hb
      apply hab
      rw [hb]; ring
    let T := ffTracelessHermitianSubmodule σ d
    let L : (Fin n → K) →ₗ[K] ↥T :=
      { toFun := fun c ↦
          ⟨∑ k : Fin n, (c k : E) • ffOuter σ (x k),
            ⟨by
              exact (H.sum_mem fun k _ ↦ H.smul_mem (c k) (v k).2),
            by
              rw [Matrix.trace_sum]
              simp [ffOuter_trace, hx.2.2.2.1]⟩⟩
        map_add' := fun c₁ c₂ ↦ by
          ext i j; simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by
          ext i j
          simp only [Pi.smul_apply, smul_eq_mul, Subfield.coe_mul, RingHom.id_apply,
            Matrix.sum_apply, Matrix.smul_apply, SetLike.val_smul, Subfield.smul_def,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring }
    have hker : Module.finrank K (LinearMap.ker L) ≤ 1 := by
      let evalSum : LinearMap.ker L →ₗ[K] K :=
        { toFun := fun c ↦ ∑ ℓ : Fin n, c.1 ℓ
          map_add' := fun c₁ c₂ ↦ by simp [Finset.sum_add_distrib]
          map_smul' := fun r c ↦ by simp [Finset.mul_sum] }
      have heval_inj : Function.Injective evalSum := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨c, hcL⟩ hc0
        have hcM : ∑ ℓ : Fin n, (c ℓ : E) • ffOuter σ (x ℓ) = 0 := by
          have := Subtype.ext_iff.mp (LinearMap.mem_ker.mp hcL)
          simpa [L] using this
        have hconst := (gerzon_coeff_equation σ hx c hcM).2
        have hsumE : ∑ ℓ : Fin n, (c ℓ : E) = 0 := by
          have := congrArg Subtype.val hc0
          simpa [evalSum] using this
        ext k
        have hk := hconst k
        rw [hsumE, mul_zero, add_zero, zero_pow two_ne_zero, zero_sub, neg_mul,
          neg_eq_zero, mul_eq_zero] at hk
        exact hk.resolve_left hbd
      have hle := LinearMap.finrank_le_finrank_of_injective heval_inj
      simpa using hle
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hrange : Module.finrank K (LinearMap.range L) ≤ d ^ 2 - 1 := by
      calc
        Module.finrank K (LinearMap.range L) ≤ Module.finrank K T :=
          Submodule.finrank_le _
        _ = d ^ 2 - 1 := finrank_ffTracelessHermitianSubmodule σ hd
    have hdom : Module.finrank K (Fin n → K) = n := by simp
    have hd2 : 1 ≤ d ^ 2 := by nlinarith
    omega
  · have hli : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      have hcM : ∑ ℓ : Fin n, (c ℓ : E) • ffOuter σ (x ℓ) = 0 := by
        have hval := congrArg Subtype.val hc
        simpa [v, Submodule.coe_sum, SetLike.val_smul, Subfield.smul_def] using hval
      have ⟨hsum_eq, hk_eq⟩ := gerzon_coeff_equation σ hx c hcM
      have hsum0 : ∑ ℓ : Fin n, (c ℓ : E) = 0 := (mul_eq_zero.mp hsum_eq).resolve_left ha
      have hk' := hk_eq k
      rw [hsum0, mul_zero, add_zero, mul_eq_zero] at hk'
      exact Subtype.ext (hk'.resolve_left (sub_ne_zero.mpr hab))
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, finrank_hermitianSubmodule] at hcard
    exact hcard

/-- Gerzon equality characterization for $a \neq 0$: when $n = d^2$, $a^2 \neq b$, and
$a \neq 0$, $\{x_k x_k^*\}_{k \in [n]}$ is a $K$-basis for the space of $\sigma$-Hermitian
$d \times d$ matrices. -/
theorem prop_gerzon_eq_nonzero {d n : ℕ} {a b : E} (hab : a ^ 2 ≠ b) (ha : a ≠ 0)
    (hn : n = d ^ 2) {x : Fin n → Fin d → E}
    (hx : IsFFEquiangularSystem σ (⊤ : Submodule E (Fin d → E)) a b x) :
    LinearIndependent (FFBase σ) (fun k : Fin n ↦ (⟨ffOuter σ (x k),
      Matrix.isSigmaHermitian_rankOneHermitian
        (FiniteField.IsQuadraticInvolution.involutive (σ := σ)) (x k)⟩ :
      Matrix.hermitianSubmodule σ (Fin d))) ∧
    Submodule.span (FFBase σ) (Set.range fun k : Fin n ↦ ffOuter σ (x k)) =
      Matrix.hermitianSubmodule σ (Fin d) := by
  classical
  let K := FFBase σ
  let H := Matrix.hermitianSubmodule σ (Fin d)
  let v : Fin n → H := fun k ↦
    ⟨ffOuter σ (x k),
      Matrix.isSigmaHermitian_rankOneHermitian
        (FiniteField.IsQuadraticInvolution.involutive (σ := σ)) (x k)⟩
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hcM : ∑ ℓ : Fin n, (c ℓ : E) • ffOuter σ (x ℓ) = 0 := by
      have hval := congrArg Subtype.val hc
      simpa [v, Submodule.coe_sum, SetLike.val_smul, Subfield.smul_def] using hval
    have ⟨hsum_eq, hk_eq⟩ := gerzon_coeff_equation σ hx c hcM
    have hsum0 : ∑ ℓ : Fin n, (c ℓ : E) = 0 := (mul_eq_zero.mp hsum_eq).resolve_left ha
    have hk' := hk_eq k
    rw [hsum0, mul_zero, add_zero, mul_eq_zero] at hk'
    exact Subtype.ext (hk'.resolve_left (sub_ne_zero.mpr hab))
  refine ⟨hli, ?_⟩
  have hspan_H : Submodule.span K (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, hn, finrank_hermitianSubmodule]
  ext M
  refine ⟨fun hM ↦ ?_, fun hM ↦ ?_⟩
  · have hM' : M ∈ H := by
      have hle : Submodule.span K (Set.range fun k : Fin n ↦ ffOuter σ (x k)) ≤ H := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        exact (v k).2
      exact hle hM
    exact hM'
  · let m : H := ⟨M, hM⟩
    have hm : m ∈ Submodule.span K (Set.range v) := by rw [hspan_H]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun (R := K)] at hm
    obtain ⟨c, hc⟩ := hm
    have hc' : ∑ k : Fin n, c k • ffOuter σ (x k) = M := by
      have := congrArg Subtype.val hc
      simpa [v, Submodule.coe_sum, SetLike.val_smul] using this
    rw [← hc']
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Gerzon equality characterization for $a = 0$: when $n = d^2$ ($0 < d$) and $b \neq 0$,
the $K$-span of $\{x_k x_k^*\}_{k \in [n]}$ is the traceless $\sigma$-Hermitian subspace, and
$\sum_k x_k x_k^* = 0$ is the unique $K$-linear dependency up to a scalar. -/
theorem prop_gerzon_eq_zero {d n : ℕ} (hd : 0 < d) {b : E} (hb : (0 : E) ^ 2 ≠ b)
    (hn : n = d ^ 2) {x : Fin n → Fin d → E}
    (hx : IsFFEquiangularSystem σ (⊤ : Submodule E (Fin d → E)) 0 b x) :
    Submodule.span (FFBase σ) (Set.range fun k : Fin n ↦ ffOuter σ (x k)) =
      ffTracelessHermitianSubmodule σ d ∧
    (∑ k : Fin n, ffOuter σ (x k) = 0 ∧
      ∀ c : Fin n → FFBase σ,
        ∑ k : Fin n, (c k : E) • ffOuter σ (x k) = 0 →
          ∃ r : FFBase σ, ∀ k : Fin n, c k = r) := by
  classical
  have hbd : b ≠ 0 := by intro h0; apply hb; rw [h0]; ring
  let K := FFBase σ
  let H := Matrix.hermitianSubmodule σ (Fin d)
  let T := ffTracelessHermitianSubmodule σ d
  let L : (Fin n → K) →ₗ[K] ↥T :=
    { toFun := fun c ↦
        ⟨∑ k : Fin n, (c k : E) • ffOuter σ (x k),
          ⟨H.sum_mem fun k _ ↦ H.smul_mem (c k)
            (Matrix.isSigmaHermitian_rankOneHermitian
              (FiniteField.IsQuadraticInvolution.involutive (σ := σ)) (x k)),
          by
            rw [Matrix.trace_sum]
            simp [ffOuter_trace, hx.2.2.2.1]⟩⟩
      map_add' := fun c₁ c₂ ↦ by
        ext i j; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        ext i j
        simp only [Pi.smul_apply, smul_eq_mul, Subfield.coe_mul, RingHom.id_apply,
          Matrix.sum_apply, Matrix.smul_apply, SetLike.val_smul, Subfield.smul_def,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring }
  let evalSum : LinearMap.ker L →ₗ[K] K :=
    { toFun := fun c ↦ ∑ ℓ : Fin n, c.1 ℓ
      map_add' := fun c₁ c₂ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [Finset.mul_sum] }
  have heval_inj : Function.Injective evalSum := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨c, hcL⟩ hc0
    have hcM : ∑ ℓ : Fin n, (c ℓ : E) • ffOuter σ (x ℓ) = 0 := by
      have := Subtype.ext_iff.mp (LinearMap.mem_ker.mp hcL)
      simpa [L] using this
    have hconst := (gerzon_coeff_equation σ hx c hcM).2
    have hsumE : ∑ ℓ : Fin n, (c ℓ : E) = 0 := by
      have := congrArg Subtype.val hc0
      simpa [evalSum] using this
    ext k
    have hk := hconst k
    rw [hsumE, mul_zero, add_zero, zero_pow two_ne_zero, zero_sub, neg_mul,
      neg_eq_zero, mul_eq_zero] at hk
    exact hk.resolve_left hbd
  have hker_le : Module.finrank K (LinearMap.ker L) ≤ 1 := by
    simpa using LinearMap.finrank_le_finrank_of_injective heval_inj
  have hrange_le : Module.finrank K (LinearMap.range L) ≤ d ^ 2 - 1 := by
    calc
      Module.finrank K (LinearMap.range L) ≤ Module.finrank K T := Submodule.finrank_le _
      _ = d ^ 2 - 1 := finrank_ffTracelessHermitianSubmodule σ hd
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have hdom : Module.finrank K (Fin n → K) = d ^ 2 := by simp [hn]
  have hd2 : 1 ≤ d ^ 2 := by nlinarith
  have hrange_eq : Module.finrank K (LinearMap.range L) = d ^ 2 - 1 := by omega
  have hker_eq : Module.finrank K (LinearMap.ker L) = 1 := by omega
  have hrange_top : LinearMap.range L = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrange_eq, finrank_ffTracelessHermitianSubmodule σ hd])
  have heval_surj : Function.Surjective evalSum := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj heval_inj, hker_eq, Module.finrank_self]
  obtain ⟨⟨c₀, hc₀_ker⟩, hc₀_sum⟩ := heval_surj 1
  have hc₀M : ∑ k : Fin n, (c₀ k : E) • ffOuter σ (x k) = 0 := by
    have := Subtype.ext_iff.mp (LinearMap.mem_ker.mp hc₀_ker)
    simpa [L] using this
  have hsum_c₀_E : ∑ ℓ : Fin n, (c₀ ℓ : E) = 1 := by
    have := congrArg Subtype.val hc₀_sum
    simpa [evalSum] using this
  have hc₀_val : ∀ k : Fin n, c₀ k = 1 := by
    intro k
    have hk := (gerzon_coeff_equation σ hx c₀ hc₀M).2 k
    rw [hsum_c₀_E, mul_one, zero_pow two_ne_zero, zero_sub, neg_mul] at hk
    have hdiff : b * (1 - (c₀ k : E)) = 0 := by linear_combination hk
    have h1 : (c₀ k : E) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hbd) |>.symm
    exact Subtype.ext h1
  have hsum_zero : ∑ k : Fin n, ffOuter σ (x k) = 0 := by
    simpa [hc₀_val] using hc₀M
  refine ⟨?_, hsum_zero, ?_⟩
  · ext M
    refine ⟨fun hM ↦ ?_, fun hM ↦ ?_⟩
    · have hle : Submodule.span K (Set.range fun k : Fin n ↦ ffOuter σ (x k)) ≤ T := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        exact ⟨Matrix.isSigmaHermitian_rankOneHermitian
          (FiniteField.IsQuadraticInvolution.involutive (σ := σ)) (x k),
          by rw [ffOuter_trace, hx.2.2.2.1 k]⟩
      exact hle hM
    · have hm : (⟨M, hM⟩ : ↥T) ∈ LinearMap.range L := by rw [hrange_top]; trivial
      obtain ⟨c, hc⟩ := hm
      have hc' : ∑ k : Fin n, c k • ffOuter σ (x k) = M := by
        have := congrArg Subtype.val hc
        simpa [L, Subfield.smul_def] using this
      rw [← hc']
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · intro c hc
    refine ⟨∑ ℓ : Fin n, c ℓ, fun k ↦ ?_⟩
    have hk := (gerzon_coeff_equation σ hx c hc).2 k
    rw [zero_pow two_ne_zero, zero_sub, neg_mul] at hk
    have hdiff : b * (∑ ℓ : Fin n, (c ℓ : E) - (c k : E)) = 0 := by linear_combination hk
    have h1 : (c k : E) = ∑ ℓ : Fin n, (c ℓ : E) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hbd) |>.symm
    exact Subtype.ext (by simpa using h1)

/-- Gerzon's bound $n \le d^2$ (for $0 < d$) and exact equality characterizations for $a \neq 0$
and $a = 0$ on $(a, b)$-equiangular systems in $E^d$ with $a^2 \neq b$. -/
theorem prop_gerzon {d n : ℕ} (hd : 0 < d) {a b : E} (hab : a ^ 2 ≠ b) {x : Fin n → Fin d → E}
    (hx : IsFFEquiangularSystem σ (⊤ : Submodule E (Fin d → E)) a b x) :
    n ≤ d ^ 2 ∧
      (n = d ^ 2 → a ≠ 0 →
        LinearIndependent (FFBase σ) (fun k : Fin n ↦ (⟨ffOuter σ (x k),
          Matrix.isSigmaHermitian_rankOneHermitian
            (FiniteField.IsQuadraticInvolution.involutive (σ := σ)) (x k)⟩ :
          Matrix.hermitianSubmodule σ (Fin d))) ∧
        Submodule.span (FFBase σ) (Set.range fun k : Fin n ↦ ffOuter σ (x k)) =
          Matrix.hermitianSubmodule σ (Fin d)) ∧
      (n = d ^ 2 → a = 0 →
        Submodule.span (FFBase σ) (Set.range fun k : Fin n ↦ ffOuter σ (x k)) =
          ffTracelessHermitianSubmodule σ d ∧
        (∑ k : Fin n, ffOuter σ (x k) = 0 ∧
          ∀ c : Fin n → FFBase σ,
            ∑ k : Fin n, (c k : E) • ffOuter σ (x k) = 0 →
              ∃ r : FFBase σ, ∀ k : Fin n, c k = r)) :=
  ⟨prop_gerzon_bound σ hd hab hx,
    fun hn ha ↦ prop_gerzon_eq_nonzero σ hab ha hn hx,
    fun hn ha ↦ by subst ha; exact prop_gerzon_eq_zero σ hd hab hn hx⟩

end SectionThreeProps

end Papers.arxiv_2101_11756

