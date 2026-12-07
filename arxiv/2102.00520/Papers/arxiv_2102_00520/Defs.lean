module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edileno de Almeida Santos, Sergio
   Rodrigues, "Positive characteristic Darboux-Jouanolou integrability of differential forms",
   arXiv:2102.00520v1, https://arxiv.org/abs/2102.00520v1, DOI:
   https://doi.org/10.1016/j.jpaa.2022.107195. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.PurelyInseparable.PBasis
public import PaperLib.RingTheory.Kaehler.DeRham
public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Core Definitions for Darboux-Jouanolou Integrability in Positive Characteristic

This module defines the canonical mathematical objects of Santos and Rodrigues
(`arXiv:2102.00520v1`) in `namespace Papers.arxiv_2102_00520` on top of Mathlib's `MvPolynomial`,
`FractionRing`, `KaehlerDifferential`, and `ExteriorAlgebra` together with `PaperLib`'s
`KaehlerDifferential.deRhamDiff` and `PMonomialIndex` / `pMonomialPoly`:

1. Rings and fields of differential constants `polyDiffConstants` ($K[z^p]$) and
   `ratDiffConstants` ($K(z^p)$), via `MvPolynomial.expand p`.
2. Filtrations by $p$-degree `polyPDegSubmodule` ($\mathcal{M}_d$) and
   `ratPDegSubspace` ($\mathcal{L}_d$).
3. Canonical bases `polyKaehlerBasis` and `ratKaehlerBasis`, polynomial differential forms of degree
   at most $d$ `polyFormsOfDegree` ($\Omega^r_d(K^n)$), rational $r$-forms of $p$-degree at most $d$
   `ratFormsOfPDegree` ($\Omega^r_{\mathcal{L}_d/K(z^p)}$), and the bound dimension `dimN`
   ($N_K(n,d,r)$) as well as the minimal $p$-degree `formPDegree`.
4. $\partial$-logarithmic $1$-forms (`IsLogarithmicOneForm`, `IsConstLogarithmicOneForm`),
   tangent $1$-forms `tangentOneForms` ($\mathcal{E}^*(\omega)$), invariant polynomials
   `IsInvariantPoly` with unique cofactors `cofactor`, rational first integrals
   `IsRationalFirstIntegral`, rational integration factors `IsIntegratingFactor`, and polynomial
   vector field rotationals `rotationalForm`.

## Main declarations

* `Papers.arxiv_2102_00520.polyDiffConstants`, `Papers.arxiv_2102_00520.ratDiffConstants`:
  the subalgebra $K[z^p] \subseteq K[z]$ and subfield $K(z^p) \subseteq K(z)$.
* `Papers.arxiv_2102_00520.polyPDegSubmodule`, `Papers.arxiv_2102_00520.ratPDegSubspace`:
  $p$-degree subspaces $\mathcal{M}_d$ and $\mathcal{L}_d$.
* `Papers.arxiv_2102_00520.polyKaehlerBasis`, `Papers.arxiv_2102_00520.ratKaehlerBasis`:
  canonical coordinate bases of $\Omega^1_{K[z]/K}$ and $\Omega^1_{K(z)/K}$.
* `Papers.arxiv_2102_00520.polyFormsOfDegree`, `Papers.arxiv_2102_00520.ratFormsOfPDegree`,
  `Papers.arxiv_2102_00520.dimN`, `Papers.arxiv_2102_00520.formPDegree`: degree-filtered
  polynomial forms $\Omega^r_d(K^n)$, $p$-degree forms $\Omega^r_{\mathcal{L}_d/K(z^p)}$,
  dimension $N_K(n,d,r)$, and minimal $p$-degree $\epsilon$.
* `Papers.arxiv_2102_00520.IsLogarithmicOneForm`, `Papers.arxiv_2102_00520.tangentOneForms`,
  `Papers.arxiv_2102_00520.IsInvariantPoly`, `Papers.arxiv_2102_00520.cofactor`,
  `Papers.arxiv_2102_00520.IsRationalFirstIntegral`,
  `Papers.arxiv_2102_00520.IsIntegratingFactor`, `Papers.arxiv_2102_00520.rotationalForm`:
  integrability predicates and cofactors.

## Source correspondence

Corresponds to Definitions in `main.tex`:

* Section 2 (Definition 2.1, `main.tex:199-210`; Definition 2.4, `main.tex:284-337`):
  differential constants, $\mathcal{M}_d$, $\mathcal{L}_d$, $\Omega^r_d(K^n)$,
  $\Omega^r_{\mathcal{L}_d/K(z^p)}$, and $N_K(n, d, r)$.
* Section 3 (Definition 3.1, `main.tex:370-376`; Definition 3.8, `main.tex:449-454`):
  $\partial$-logarithmic $1$-forms and $\mathcal{E}^*(\omega)$.
* Section 4 (Definition 4.1, `main.tex:479-492`; Definition 4.5, `main.tex:538-540`): invariant
  polynomials, cofactors $\Theta_F$, rational first integrals, and $p$-degree.
* Section 5 (`main.tex:680-691`): invariant polynomials, first integrals, and rotational
  $(n-1)$-forms of polynomial vector fields.
* Section 6 (Definition 6.1, `main.tex:789-791`): rational integration factors.

## Formalization notes

* `main.tex:284`: prints "$K[z^p]$-sub-module of $K[z^p]$" for "$K[z^p]$-sub-module of $K[z]$".
* `main.tex:315, 320-337` (Definition 2.4): uses $\Omega_0^r(K^n) \otimes_K \mathcal{L}_d$, which we
  formalize directly via `ratFormsOfPDegree`.
* `main.tex:789-791` (Definition 6.1): omits the nonzero guard $f \neq 0$ in the prose definition of
  integration factor (assumed in Proposition 6.3, `main.tex:813-842`, and Theorem 6.6 / Theorem B,
  `main.tex:181-183, 903-940`, where $f = 1/h$); we include `f ≠ 0` in `IsIntegratingFactor`.
-/

public section

namespace Papers.arxiv_2102_00520

open MvPolynomial PaperLib.Field

/-! ### 1. Differential Constants and `p`-Degree Subspaces -/

section DiffConstants

variable (K : Type*) [Field K] (n p : ℕ)

/-- The `K`-subalgebra of polynomial differential constants `K[z^p] = K[z₁^p, …, zₙ^p]` inside
`MvPolynomial (Fin n) K`, defined as the range of `MvPolynomial.expand p`
(Definition 2.1, `main.tex:199-210`). -/
noncomputable def polyDiffConstants : Subalgebra K (MvPolynomial (Fin n) K) :=
  (MvPolynomial.expand (R := K) (σ := Fin n) p).range

/-- Unfolding lemma for `polyDiffConstants`. -/
lemma polyDiffConstants_def :
    polyDiffConstants K n p = (MvPolynomial.expand (R := K) (σ := Fin n) p).range := by
  rfl

/-- An element belongs to `polyDiffConstants K n p` iff it equals `MvPolynomial.expand p Q` for
some polynomial `Q`. -/
theorem mem_polyDiffConstants_iff {F : MvPolynomial (Fin n) K} :
    F ∈ polyDiffConstants K n p ↔ ∃ Q : MvPolynomial (Fin n) K, MvPolynomial.expand p Q = F :=
  Iff.rfl

/-- `MvPolynomial.expand p` is injective on `MvPolynomial (Fin n) K` whenever `p ≠ 0`. -/
private theorem expand_injective [NeZero p] :
    Function.Injective (MvPolynomial.expand (R := K) (σ := Fin n) p) :=
  MvPolynomial.expand_injective (NeZero.pos p)

/-- The `K`-algebra endomorphism of `K(z) := FractionRing (MvPolynomial (Fin n) K)` induced by
`MvPolynomial.expand p` (`zᵢ ↦ zᵢ^p`). -/
noncomputable def ratExpandHom [NeZero p] :
    FractionRing (MvPolynomial (Fin n) K) →ₐ[K] FractionRing (MvPolynomial (Fin n) K) :=
  { toRingHom :=
      IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin n) K))
        (g := (algebraMap (MvPolynomial (Fin n) K)
          (FractionRing (MvPolynomial (Fin n) K))).comp
            (MvPolynomial.expand (R := K) (σ := Fin n) p).toRingHom)
        (fun ⟨y, hy⟩ ↦ by
          refine isUnit_iff_ne_zero.mpr ?_
          intro h0
          have hy0 : MvPolynomial.expand (R := K) (σ := Fin n) p y = 0 :=
            (IsFractionRing.injective (MvPolynomial (Fin n) K)
              (FractionRing (MvPolynomial (Fin n) K))) (by simpa using h0)
          have : y = 0 := expand_injective K n p (by simpa using hy0)
          exact nonZeroDivisors.ne_zero hy this)
    commutes' := fun c ↦ by
      change IsLocalization.lift _ (algebraMap K (FractionRing (MvPolynomial (Fin n) K)) c) = _
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K)
        (FractionRing (MvPolynomial (Fin n) K)), IsLocalization.lift_eq, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← MvPolynomial.C_eq_algebraMap,
        MvPolynomial.expand_C, MvPolynomial.C_eq_algebraMap] }

/-- Evaluating `ratExpandHom` on an embedded polynomial `algebraMap F` yields
`algebraMap (MvPolynomial.expand p F)`. -/
@[simp]
theorem ratExpandHom_algebraMap [NeZero p] (F : MvPolynomial (Fin n) K) :
    ratExpandHom K n p (algebraMap (MvPolynomial (Fin n) K) _ F) =
      algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.expand p F) := by
  change IsLocalization.lift _ _ = _
  rw [IsLocalization.lift_eq]
  rfl

/-- `ratExpandHom K n p` is injective. -/
theorem ratExpandHom_injective [NeZero p] :
    Function.Injective (ratExpandHom K n p) :=
  RingHom.injective (ratExpandHom K n p).toRingHom

/-- The subfield of rational differential constants `K(z^p) = K(z₁^p, …, zₙ^p)` inside
`K(z) := FractionRing (MvPolynomial (Fin n) K)`, defined as the field range of `ratExpandHom`
(Definition 2.1, `main.tex:199-210`). -/
noncomputable def ratDiffConstants [NeZero p] :
    Subfield (FractionRing (MvPolynomial (Fin n) K)) :=
  (ratExpandHom K n p).toRingHom.fieldRange

/-- Unfolding lemma for `ratDiffConstants`. -/
lemma ratDiffConstants_def [NeZero p] :
    ratDiffConstants K n p = (ratExpandHom K n p).toRingHom.fieldRange := by
  rfl

/-- An element `f : K(z)` lies in `ratDiffConstants K n p` iff it equals `ratExpandHom K n p g` for
some `g : K(z)`. -/
theorem mem_ratDiffConstants_iff [NeZero p] {f : FractionRing (MvPolynomial (Fin n) K)} :
    f ∈ ratDiffConstants K n p ↔ ∃ g : FractionRing (MvPolynomial (Fin n) K),
      ratExpandHom K n p g = f :=
  Iff.rfl

/-- Every scalar `c : K` embeds into `ratDiffConstants K n p`. -/
theorem algebraMap_mem_ratDiffConstants [NeZero p] (c : K) :
    algebraMap K (FractionRing (MvPolynomial (Fin n) K)) c ∈ ratDiffConstants K n p :=
  ⟨algebraMap K _ c, (ratExpandHom K n p).commutes c⟩

/-- `K`-algebra structure on `ratDiffConstants K n p`. -/
noncomputable scoped instance instAlgebraRatDiffConstants [NeZero p] :
    Algebra K (ratDiffConstants K n p) :=
  RingHom.toAlgebra
    { toFun := fun c ↦ ⟨algebraMap K _ c, algebraMap_mem_ratDiffConstants K n p c⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext (map_add _ a b) }

/-- Scalar tower `K → K(z^p) → K(z)`. -/
scoped instance instIsScalarTowerRatDiffConstants [NeZero p] :
    IsScalarTower K (ratDiffConstants K n p) (FractionRing (MvPolynomial (Fin n) K)) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- The `K[z^p]`-submodule $\mathcal{M}_d \subseteq K[z]$ spanned by the $p$-monomials
$z_1^{i_1} \cdots z_n^{i_n}$ with $0 \le i_j < p$ and $\sum_j i_j \le d$
(`main.tex:284-305`). -/
noncomputable def polyPDegSubmodule (d : ℕ) :
    Submodule (polyDiffConstants K n p) (MvPolynomial (Fin n) K) :=
  Submodule.span (polyDiffConstants K n p)
    { F | ∃ m : PMonomialIndex p n, (∑ j : Fin n, (m j : ℕ)) ≤ d ∧
      F = pMonomialPoly (R := K) m }

/-- Unfolding lemma for `polyPDegSubmodule`. -/
lemma polyPDegSubmodule_def (d : ℕ) :
    polyPDegSubmodule K n p d =
      Submodule.span (polyDiffConstants K n p)
        { F | ∃ m : PMonomialIndex p n, (∑ j : Fin n, (m j : ℕ)) ≤ d ∧
          F = pMonomialPoly (R := K) m } := by
  rfl

/-- The `K(z^p)`-vector subspace $\mathcal{L}_d \subseteq K(z)$ spanned by the $p$-monomials
$z_1^{i_1} \cdots z_n^{i_n}$ with $0 \le i_j < p$ and $\sum_j i_j \le d$
(Definition 2.4, `main.tex:306-337`). -/
noncomputable def ratPDegSubspace [NeZero p] (d : ℕ) :
    Submodule (ratDiffConstants K n p) (FractionRing (MvPolynomial (Fin n) K)) :=
  Submodule.span (ratDiffConstants K n p)
    { f | ∃ m : PMonomialIndex p n, (∑ j : Fin n, (m j : ℕ)) ≤ d ∧
      f = algebraMap (MvPolynomial (Fin n) K) _ (pMonomialPoly (R := K) m) }

/-- Unfolding lemma for `ratPDegSubspace`. -/
lemma ratPDegSubspace_def [NeZero p] (d : ℕ) :
    ratPDegSubspace K n p d =
      Submodule.span (ratDiffConstants K n p)
        { f | ∃ m : PMonomialIndex p n, (∑ j : Fin n, (m j : ℕ)) ≤ d ∧
          f = algebraMap (MvPolynomial (Fin n) K) _ (pMonomialPoly (R := K) m) } := by
  rfl

end DiffConstants

/-! ### 2. Canonical Kähler Differential Bases and Degree Filtrations -/

section FormsAndDegrees

variable (K : Type*) [Field K] (n : ℕ)

/-- Canonical `K[z]`-basis `(d z₀, …, d zₙ₋₁)` of `Ω[MvPolynomial (Fin n) K ⁄ K]`. -/
noncomputable def polyKaehlerBasis :
    Module.Basis (Fin n) (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K] :=
  KaehlerDifferential.mvPolynomialBasis K (Fin n)

/-- Unfolding lemma for `polyKaehlerBasis`. -/
lemma polyKaehlerBasis_def :
    polyKaehlerBasis K n = KaehlerDifferential.mvPolynomialBasis K (Fin n) := by
  rfl

/-- Evaluation of `polyKaehlerBasis` at coordinate `i`. -/
@[simp]
theorem polyKaehlerBasis_apply (i : Fin n) :
    polyKaehlerBasis K n i = KaehlerDifferential.D K (MvPolynomial (Fin n) K) (X i) := by
  rw [polyKaehlerBasis_def]
  exact KaehlerDifferential.mvPolynomialBasis_apply (R := K) (Fin n) i

/-- Canonical `K(z)`-basis `(d z₀, …, d zₙ₋₁)` of
`Ω[FractionRing (MvPolynomial (Fin n) K) ⁄ K]`, obtained by formally étale base change from
`polyKaehlerBasis`. -/
noncomputable def ratKaehlerBasis :
    Module.Basis (Fin n) (FractionRing (MvPolynomial (Fin n) K))
      Ω[FractionRing (MvPolynomial (Fin n) K)⁄K] :=
  let _ : Algebra.FormallyEtale (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (MvPolynomial (Fin n) K))
  ((polyKaehlerBasis K n).baseChange (FractionRing (MvPolynomial (Fin n) K))).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K)))

/-- Evaluation of `ratKaehlerBasis` at coordinate `i`. -/
@[simp]
theorem ratKaehlerBasis_apply (i : Fin n) :
    ratKaehlerBasis K n i =
      KaehlerDifferential.D K (FractionRing (MvPolynomial (Fin n) K))
        (algebraMap (MvPolynomial (Fin n) K) _ (X i)) := by
  let _ : Algebra.FormallyEtale (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (MvPolynomial (Fin n) K))
  simp [ratKaehlerBasis, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply]

/-- Canonical `K`-linear map embedding polynomial `r`-forms into rational `r`-forms. -/
noncomputable def toRatForm (r : ℕ) :
    ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K]) →ₗ[K]
      ↥(⋀[FractionRing (MvPolynomial (Fin n) K)]^r
        Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]) :=
  KaehlerDifferential.mapExteriorGraded
    (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))) r

/-- Unfolding lemma for `toRatForm`. -/
lemma toRatForm_def (r : ℕ) :
    toRatForm K n r =
      KaehlerDifferential.mapExteriorGraded
        (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K)
          (FractionRing (MvPolynomial (Fin n) K))) r := by
  rfl

/-- Coercion of `toRatForm K n r ω` to the exterior algebra agrees with `mapExterior`. -/
@[simp]
theorem coe_toRatForm_apply {r : ℕ}
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K])) :
    (toRatForm K n r ω :
        ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) K))
          Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]) =
      KaehlerDifferential.mapExterior
        (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K)
          (FractionRing (MvPolynomial (Fin n) K))) ω.1 := by
  rfl

/-- The `K`-subspace $\Omega^r_d(K^n) \subseteq \bigwedge^r \Omega^1_{K[z]/K}$ of polynomial
differential $r$-forms whose coefficients in the coordinate basis have total degree at most $d$
(Definition 2.4, `main.tex:320-322`). -/
noncomputable def polyFormsOfDegree (r d : ℕ) :
    Submodule K ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K]) where
  carrier := { ω | ∀ s : Set.powersetCard (Fin n) r,
    ((polyKaehlerBasis K n).exteriorPower r).repr ω s ∈
      MvPolynomial.restrictTotalDegree (Fin n) K d }
  zero_mem' s := by simp
  add_mem' h₁ h₂ s := by
    rw [map_add, Finsupp.add_apply]
    exact Submodule.add_mem _ (h₁ s) (h₂ s)
  smul_mem' c ω hω s := by
    have hsmul : (c • ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K])) =
        (MvPolynomial.C c : MvPolynomial (Fin n) K) • ω := by
      ext
      rw [Submodule.coe_smul_of_tower, Submodule.coe_smul, MvPolynomial.C_eq_algebraMap,
        algebraMap_smul]
    rw [hsmul, map_smul, Finsupp.smul_apply, MvPolynomial.C_eq_algebraMap,
      IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ c (hω s)

/-- Membership in `polyFormsOfDegree K n r d`. -/
theorem mem_polyFormsOfDegree_iff {r d : ℕ}
    {ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K])} :
    ω ∈ polyFormsOfDegree K n r d ↔
      ∀ s : Set.powersetCard (Fin n) r,
        ((polyKaehlerBasis K n).exteriorPower r).repr ω s ∈
          MvPolynomial.restrictTotalDegree (Fin n) K d :=
  Iff.rfl

/-- The `K(z^p)`-vector subspace $\Omega^r_{\mathcal{L}_d/K(z^p)} \simeq \Omega^r_0(K^n) \otimes_K
\mathcal{L}_d$ of rational differential $r$-forms whose coordinate coefficients belong to
$\mathcal{L}_d$ (Definition 2.4, `main.tex:320-337`). -/
noncomputable def ratFormsOfPDegree (r p d : ℕ) [NeZero p] :
    Submodule (ratDiffConstants K n p)
      ↥(⋀[FractionRing (MvPolynomial (Fin n) K)]^r
        Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]) where
  carrier := { ω | ∀ s : Set.powersetCard (Fin n) r,
    ((ratKaehlerBasis K n).exteriorPower r).repr ω s ∈ ratPDegSubspace K n p d }
  zero_mem' s := by simp
  add_mem' h₁ h₂ s := by
    rw [map_add, Finsupp.add_apply]
    exact Submodule.add_mem _ (h₁ s) (h₂ s)
  smul_mem' c ω hω s := by
    have hsmul : c • ω = (c : FractionRing (MvPolynomial (Fin n) K)) • ω := rfl
    rw [hsmul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact Submodule.smul_mem (ratPDegSubspace K n p d) c (hω s)

/-- Membership in `ratFormsOfPDegree K n r p d`. -/
theorem mem_ratFormsOfPDegree_iff {r p d : ℕ} [NeZero p]
    {ω : ↥(⋀[FractionRing (MvPolynomial (Fin n) K)]^r
      Ω[FractionRing (MvPolynomial (Fin n) K)⁄K])} :
    ω ∈ ratFormsOfPDegree K n r p d ↔
      ∀ s : Set.powersetCard (Fin n) r,
        ((ratKaehlerBasis K n).exteriorPower r).repr ω s ∈ ratPDegSubspace K n p d :=
  Iff.rfl

/-- The positive-characteristic Jouanolou dimension $N_K(n, d, r) := \dim_{K(z^p)}
(\Omega^r_{\mathcal{L}_d/K(z^p)})$ (Definition 2.4, `main.tex:320-337`). -/
noncomputable def dimN (d r p : ℕ) [NeZero p] : ℕ :=
  Module.finrank (ratDiffConstants K n p) (ratFormsOfPDegree K n r p d)

/-- Unfolding lemma for `dimN`. -/
lemma dimN_def (d r p : ℕ) [NeZero p] :
    dimN K n d r p = Module.finrank (ratDiffConstants K n p) (ratFormsOfPDegree K n r p d) := by
  rfl

/-- The $p$-degree of a rational $r$-form $\omega$: the smallest $\epsilon \in \mathbb{N}$ such
that $\omega \in \Omega^r_{\mathcal{L}_\epsilon / K(z^p)}$
(Definition 4.5, `main.tex:538-540`). -/
noncomputable def formPDegree (r p : ℕ) [NeZero p]
    (ω : ↥(⋀[FractionRing (MvPolynomial (Fin n) K)]^r
      Ω[FractionRing (MvPolynomial (Fin n) K)⁄K])) : ℕ :=
  sInf { ε : ℕ | ω ∈ ratFormsOfPDegree K n r p ε }

/-- Unfolding lemma for `formPDegree`. -/
lemma formPDegree_def (r p : ℕ) [NeZero p]
    (ω : ↥(⋀[FractionRing (MvPolynomial (Fin n) K)]^r
      Ω[FractionRing (MvPolynomial (Fin n) K)⁄K])) :
    formPDegree K n r p ω = sInf { ε : ℕ | ω ∈ ratFormsOfPDegree K n r p ε } := by
  rfl

end FormsAndDegrees

/-! ### 3. Logarithmic Forms, Invariant Polynomials, Integrals, and Vector Fields -/

section Integrability

variable (K : Type*) [Field K] (n : ℕ)

/-- Logarithmic Kähler differential $dF / F \in \Omega^1_{K(z)/K}$ of a polynomial $F \in K[z]$
(Definition 3.1, `main.tex:370-376`). -/
noncomputable def polyDlog (F : MvPolynomial (Fin n) K) :
    Ω[FractionRing (MvPolynomial (Fin n) K)⁄K] :=
  (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) F)⁻¹ •
    KaehlerDifferential.D K (FractionRing (MvPolynomial (Fin n) K))
      (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) F)

/-- Unfolding lemma for `polyDlog`. -/
lemma polyDlog_def (F : MvPolynomial (Fin n) K) :
    polyDlog K n F =
      (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) F)⁻¹ •
        KaehlerDifferential.D K (FractionRing (MvPolynomial (Fin n) K))
          (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) F) := by
  rfl

/-- A `1`-form $\eta \in \Omega^1_{K(z)/K}$ is $\partial$-logarithmic (in positive characteristic
$p > 0$) if it is a $K(z^p)$-linear combination of $dF_i / F_i$ for irreducible polynomials
$F_1, \dots, F_m \in K[z]$ (Definition 3.1, `main.tex:370-376`). -/
def IsLogarithmicOneForm (p : ℕ) [NeZero p]
    (η : Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]) : Prop :=
  ∃ (m : ℕ) (F : Fin m → MvPolynomial (Fin n) K)
    (lam : Fin m → FractionRing (MvPolynomial (Fin n) K)),
    (∀ i, Irreducible (F i)) ∧
    (∀ i, lam i ∈ ratDiffConstants K n p) ∧
    η = ∑ i : Fin m, lam i • polyDlog K n (F i)

/-- Unfolding characterization of `IsLogarithmicOneForm`. -/
theorem isLogarithmicOneForm_iff {p : ℕ} [NeZero p]
    {η : Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]} :
    IsLogarithmicOneForm K n p η ↔
      ∃ (m : ℕ) (F : Fin m → MvPolynomial (Fin n) K)
        (lam : Fin m → FractionRing (MvPolynomial (Fin n) K)),
        (∀ i, Irreducible (F i)) ∧
        (∀ i, lam i ∈ ratDiffConstants K n p) ∧
        η = ∑ i : Fin m, lam i • polyDlog K n (F i) :=
  Iff.rfl

/-- A `1`-form $\eta \in \Omega^1_{K(z)/K}$ is constantly logarithmic (with coefficients in $K$)
if it is a $K$-linear combination of $dF_i / F_i$ for irreducible polynomials $F_i \in K[z]$. -/
def IsConstLogarithmicOneForm (η : Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]) : Prop :=
  ∃ (m : ℕ) (F : Fin m → MvPolynomial (Fin n) K) (lam : Fin m → K),
    (∀ i, Irreducible (F i)) ∧
    η = ∑ i : Fin m, lam i • polyDlog K n (F i)

/-- Unfolding characterization of `IsConstLogarithmicOneForm`. -/
theorem isConstLogarithmicOneForm_iff {η : Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]} :
    IsConstLogarithmicOneForm K n η ↔
      ∃ (m : ℕ) (F : Fin m → MvPolynomial (Fin n) K) (lam : Fin m → K),
        (∀ i, Irreducible (F i)) ∧
        η = ∑ i : Fin m, lam i • polyDlog K n (F i) :=
  Iff.rfl

/-- Two irreducible polynomials $P, Q \in K[z]$ are distinct (Remark 3.4, `main.tex:398-400`) if
they are not associates (equivalently, there is no $\lambda \in K^\times$ with $P = \lambda Q$). -/
def DistinctIrreds (P Q : MvPolynomial (Fin n) K) : Prop :=
  ¬ Associated P Q

/-- Unfolding lemma for `DistinctIrreds`. -/
@[simp]
theorem distinctIrreds_iff {P Q : MvPolynomial (Fin n) K} :
    DistinctIrreds K n P Q ↔ ¬ Associated P Q :=
  Iff.rfl

/-- The $K(z)$-subspace $\mathcal{E}^*(\omega) = \{\eta \in \Omega^1_{K(z)/K} \mid \omega \wedge
\eta = 0\}$ of tangent $1$-forms to a rational $r$-form $\omega$
(Definition 3.8, `main.tex:449-454`). -/
noncomputable def tangentOneForms {r : ℕ}
    (ω : ↥(⋀[FractionRing (MvPolynomial (Fin n) K)]^r
      Ω[FractionRing (MvPolynomial (Fin n) K)⁄K])) :
    Submodule (FractionRing (MvPolynomial (Fin n) K))
      Ω[FractionRing (MvPolynomial (Fin n) K)⁄K] where
  carrier := { η | (ω : ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) K))
    Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]) * ExteriorAlgebra.ι _ η = 0 }
  zero_mem' := by simp
  add_mem' h₁ h₂ := by
    dsimp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    rw [map_add, mul_add, h₁, h₂, add_zero]
  smul_mem' c η hη := by
    dsimp only [Set.mem_ofPred_eq] at hη ⊢
    rw [map_smul, mul_smul_comm, hη, smul_zero]

/-- Membership characterization of `tangentOneForms`. -/
@[simp]
theorem mem_tangentOneForms_iff {r : ℕ}
    {ω : ↥(⋀[FractionRing (MvPolynomial (Fin n) K)]^r
      Ω[FractionRing (MvPolynomial (Fin n) K)⁄K])}
    {η : Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]} :
    η ∈ tangentOneForms K n ω ↔
      (ω : ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) K))
        Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]) * ExteriorAlgebra.ι _ η = 0 :=
  Iff.rfl

/-- A polynomial $F \in K[z]$ is invariant by $\omega \in \bigwedge^r \Omega^1_{K[z]/K}$ if
$dF \neq 0$ and $F$ divides $\omega \wedge dF$ in $\bigwedge^{r+1} \Omega^1_{K[z]/K}$
(Definition 4.1, `main.tex:479-488`). -/
def IsInvariantPoly {r : ℕ}
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K]))
    (F : MvPolynomial (Fin n) K) : Prop :=
  KaehlerDifferential.D K (MvPolynomial (Fin n) K) F ≠ 0 ∧
    ∃ Θ : ↥(⋀[MvPolynomial (Fin n) K]^(r + 1) Ω[MvPolynomial (Fin n) K⁄K]),
      (ω : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) *
        ExteriorAlgebra.ι _ (KaehlerDifferential.D K (MvPolynomial (Fin n) K) F) =
        F • (Θ : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K])

/-- Unfolding characterization of `IsInvariantPoly`. -/
theorem isInvariantPoly_iff {r : ℕ}
    {ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K])}
    {F : MvPolynomial (Fin n) K} :
    IsInvariantPoly K n ω F ↔
      KaehlerDifferential.D K (MvPolynomial (Fin n) K) F ≠ 0 ∧
      ∃ Θ : ↥(⋀[MvPolynomial (Fin n) K]^(r + 1) Ω[MvPolynomial (Fin n) K⁄K]),
        (ω : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D K (MvPolynomial (Fin n) K) F) =
          F • (Θ : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) :=
  Iff.rfl

/-- The cofactor $\Theta_F \in \bigwedge^{r+1} \Omega^1_{K[z]/K}$ associated to an invariant
polynomial $F$ of $\omega$ (defined as `0` when $F$ is not invariant; Definition 4.1,
`main.tex:479-484`). -/
noncomputable def cofactor {r : ℕ}
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K]))
    (F : MvPolynomial (Fin n) K) :
    ↥(⋀[MvPolynomial (Fin n) K]^(r + 1) Ω[MvPolynomial (Fin n) K⁄K]) := by
  classical
  exact if h : IsInvariantPoly K n ω F then h.2.choose else 0

/-- Specification of `cofactor`: when `IsInvariantPoly K n ω F`, we have
$\omega \wedge dF = F \cdot \Theta_F$. -/
theorem cofactor_spec {r : ℕ}
    {ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K])}
    {F : MvPolynomial (Fin n) K} (h : IsInvariantPoly K n ω F) :
    (ω : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) *
      ExteriorAlgebra.ι _ (KaehlerDifferential.D K (MvPolynomial (Fin n) K) F) =
      F • (cofactor K n ω F :
        ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) := by
  classical
  simpa [cofactor, h] using h.2.choose_spec

/-- Uniqueness of `cofactor`: since `dF ≠ 0` implies `F ≠ 0` and `K[z]` is an integral domain,
any $\Theta$ satisfying $\omega \wedge dF = F \cdot \Theta$ equals `cofactor K n ω F`. -/
theorem eq_cofactor {r : ℕ}
    {ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K])}
    {F : MvPolynomial (Fin n) K} (h : IsInvariantPoly K n ω F)
    {Θ : ↥(⋀[MvPolynomial (Fin n) K]^(r + 1) Ω[MvPolynomial (Fin n) K⁄K])}
    (hΘ : (ω : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) *
      ExteriorAlgebra.ι _ (KaehlerDifferential.D K (MvPolynomial (Fin n) K) F) =
      F • (Θ : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K])) :
    Θ = cofactor K n ω F := by
  have hF0 : F ≠ 0 := by
    intro h0
    apply h.1
    rw [h0, map_zero]
  have hsmul : F • (Θ : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) =
      F • (cofactor K n ω F :
        ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) :=
    hΘ.symm.trans (cofactor_spec K n h)
  have hsub : F • ((Θ - cofactor K n ω F :
      ↥(⋀[MvPolynomial (Fin n) K]^(r + 1) Ω[MvPolynomial (Fin n) K⁄K])) :
      ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) = 0 := by
    rw [Submodule.coe_sub, smul_sub, hsmul, sub_self]
  have hzero : (Θ - cofactor K n ω F :
      ↥(⋀[MvPolynomial (Fin n) K]^(r + 1) Ω[MvPolynomial (Fin n) K⁄K])) = 0 := by
    have hfree : Module.Free (MvPolynomial (Fin n) K)
        (ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) :=
      Module.Free.of_basis ((polyKaehlerBasis K n).ExteriorAlgebra)
    exact Subtype.ext ((smul_eq_zero.mp hsub).resolve_left hF0)
  exact sub_eq_zero.mp hzero

/-- Rational image of `cofactor`, satisfying $\omega \wedge (dF / F) = \Theta_F$ in
$\bigwedge^{r+1} \Omega^1_{K(z)/K}$. -/
theorem toRatForm_cofactor_eq {r : ℕ}
    {ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K])}
    {F : MvPolynomial (Fin n) K} (h : IsInvariantPoly K n ω F) :
    (toRatForm K n r ω : ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) K))
      Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]) *
      ExteriorAlgebra.ι _ (polyDlog K n F) =
      (toRatForm K n (r + 1) (cofactor K n ω F) :
        ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) K))
          Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]) := by
  have hF0 : (algebraMap (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K)) F) ≠ 0 := by
    intro h0
    apply h.1
    have : F = 0 := IsFractionRing.injective (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K)) (by simpa using h0)
    rw [this, map_zero]
  let f : MvPolynomial (Fin n) K →ₐ[K] FractionRing (MvPolynomial (Fin n) K) :=
    IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
  have hmap := congrArg (KaehlerDifferential.mapExterior f) (cofactor_spec K n h)
  simp only [map_mul, KaehlerDifferential.mapExterior_ι, KaehlerDifferential.mapSemilinear_D,
    KaehlerDifferential.mapExterior_smul] at hmap
  have h1 : (toRatForm K n r ω : ExteriorAlgebra _ _) =
      KaehlerDifferential.mapExterior f (ω : ExteriorAlgebra _ _) := rfl
  have h2 : (toRatForm K n (r + 1) (cofactor K n ω F) : ExteriorAlgebra _ _) =
      KaehlerDifferential.mapExterior f (cofactor K n ω F : ExteriorAlgebra _ _) := rfl
  have hfF : f F = algebraMap (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K)) F := rfl
  rw [← h1, ← h2, hfF] at hmap
  rw [polyDlog_def, map_smul, mul_smul_comm, hmap, smul_smul, inv_mul_cancel₀ hF0, one_smul]

/-- A rational function $f \in K(z)$ is a rational first integral for a rational $r$-form $\omega$
if $df \neq 0$ and $\omega \wedge df = 0$ (Definition 4.1, `main.tex:490-492`). -/
def IsRationalFirstIntegral {r : ℕ}
    (ω : ↥(⋀[FractionRing (MvPolynomial (Fin n) K)]^r
      Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]))
    (f : FractionRing (MvPolynomial (Fin n) K)) : Prop :=
  KaehlerDifferential.D K (FractionRing (MvPolynomial (Fin n) K)) f ≠ 0 ∧
    (ω : ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) K))
      Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]) *
      ExteriorAlgebra.ι _
        (KaehlerDifferential.D K (FractionRing (MvPolynomial (Fin n) K)) f) = 0

/-- Unfolding characterization of `IsRationalFirstIntegral`. -/
theorem isRationalFirstIntegral_iff {r : ℕ}
    {ω : ↥(⋀[FractionRing (MvPolynomial (Fin n) K)]^r
      Ω[FractionRing (MvPolynomial (Fin n) K)⁄K])}
    {f : FractionRing (MvPolynomial (Fin n) K)} :
    IsRationalFirstIntegral K n ω f ↔
      KaehlerDifferential.D K (FractionRing (MvPolynomial (Fin n) K)) f ≠ 0 ∧
        (ω : ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) K))
          Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]) *
          ExteriorAlgebra.ι _
            (KaehlerDifferential.D K (FractionRing (MvPolynomial (Fin n) K)) f) = 0 :=
  Iff.rfl

/-- A rational function $f \in K(z)$ is a rational integration factor of a rational $r$-form
$\omega$ if $f \neq 0$ and $d(f \omega) = 0$ (Definition 6.1, `main.tex:789-791`). -/
def IsIntegratingFactor {r : ℕ}
    (ω : ↥(⋀[FractionRing (MvPolynomial (Fin n) K)]^r
      Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]))
    (f : FractionRing (MvPolynomial (Fin n) K)) : Prop :=
  f ≠ 0 ∧
    KaehlerDifferential.deRhamDiff K (FractionRing (MvPolynomial (Fin n) K))
      (f • (ω : ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) K))
        Ω[FractionRing (MvPolynomial (Fin n) K)⁄K])) = 0

/-- Unfolding characterization of `IsIntegratingFactor`. -/
theorem isIntegratingFactor_iff {r : ℕ}
    {ω : ↥(⋀[FractionRing (MvPolynomial (Fin n) K)]^r
      Ω[FractionRing (MvPolynomial (Fin n) K)⁄K])}
    {f : FractionRing (MvPolynomial (Fin n) K)} :
    IsIntegratingFactor K n ω f ↔
      f ≠ 0 ∧
        KaehlerDifferential.deRhamDiff K (FractionRing (MvPolynomial (Fin n) K))
          (f • (ω : ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) K))
            Ω[FractionRing (MvPolynomial (Fin n) K)⁄K])) = 0 :=
  Iff.rfl

/-- A polynomial vector field $X = \sum_{i < n} P_i \frac{\partial}{\partial z_i}$ on $K^n$
represented by its component derivation $X(f) = \sum_{i < n} P_i \frac{\partial f}{\partial z_i}$
and its rotational $(n - 1)$-form $\omega_X = i_X(dz_0 \wedge \dots \wedge dz_{n-1})$
(Section 5, `main.tex:680-691`). -/
noncomputable def polyVectorFieldDeriv (P : Fin n → MvPolynomial (Fin n) K) :
    Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K) :=
  ∑ i : Fin n, P i • MvPolynomial.pderiv i

/-- Evaluation of `polyVectorFieldDeriv K n P` on a polynomial `F`. -/
@[simp]
theorem polyVectorFieldDeriv_apply (P : Fin n → MvPolynomial (Fin n) K)
    (F : MvPolynomial (Fin n) K) :
    polyVectorFieldDeriv K n P F = ∑ i : Fin n, P i * MvPolynomial.pderiv i F := by
  simp [polyVectorFieldDeriv, smul_eq_mul]

/-- The rotational $(n - 1)$-form $\omega_X = \sum_{i=0}^{n-1} (-1)^i P_i \, dz_0 \wedge \dots
\wedge \widehat{dz_i} \wedge \dots \wedge dz_{n-1}$ associated to a polynomial vector field
$X = \sum P_i \partial_{z_i}$ on $K^n$ (Section 5, `main.tex:682-688`). -/
noncomputable def rotationalForm (P : Fin n → MvPolynomial (Fin n) K) :
    ↥(⋀[MvPolynomial (Fin n) K]^(n - 1) Ω[MvPolynomial (Fin n) K⁄K]) :=
  match n with
  | 0 => 0
  | m + 1 =>
    ∑ i : Fin (m + 1), ((-1 : MvPolynomial (Fin (m + 1)) K) ^ (i : ℕ) * P i) •
      exteriorPower.ιMulti (MvPolynomial (Fin (m + 1)) K) m
        (fun j : Fin m ↦ polyKaehlerBasis K (m + 1) (i.succAbove j))

/-- In dimension `0`, `rotationalForm` is `0`. -/
@[simp]
theorem rotationalForm_zero (P : Fin 0 → MvPolynomial (Fin 0) K) :
    rotationalForm K 0 P = 0 := by
  rfl

/-- Unfolding formula for `rotationalForm` in dimension `m + 1`. -/
theorem rotationalForm_succ {m : ℕ} (P : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K) :
    rotationalForm K (m + 1) P =
      ∑ i : Fin (m + 1), ((-1 : MvPolynomial (Fin (m + 1)) K) ^ (i : ℕ) * P i) •
        exteriorPower.ιMulti (MvPolynomial (Fin (m + 1)) K) m
          (fun j : Fin m ↦ polyKaehlerBasis K (m + 1) (i.succAbove j)) := by
  rfl

/-- A polynomial $F \in K[z]$ is invariant by the polynomial vector field `P` if $dF \neq 0$ and
$F \mid X(F)$ in $K[z]$ (Section 5, `main.tex:691`). -/
def IsVectorFieldInvariantPoly (P : Fin n → MvPolynomial (Fin n) K)
    (F : MvPolynomial (Fin n) K) : Prop :=
  KaehlerDifferential.D K (MvPolynomial (Fin n) K) F ≠ 0 ∧
    F ∣ polyVectorFieldDeriv K n P F

/-- Unfolding characterization of `IsVectorFieldInvariantPoly`. -/
theorem isVectorFieldInvariantPoly_iff {P : Fin n → MvPolynomial (Fin n) K}
    {F : MvPolynomial (Fin n) K} :
    IsVectorFieldInvariantPoly K n P F ↔
      KaehlerDifferential.D K (MvPolynomial (Fin n) K) F ≠ 0 ∧
        F ∣ polyVectorFieldDeriv K n P F :=
  Iff.rfl

/-- Extending a polynomial vector field `P` to a `K`-derivation on the rational function field
$K(z)$. -/
noncomputable def ratVectorFieldDeriv (P : Fin n → MvPolynomial (Fin n) K) :
    Derivation K (FractionRing (MvPolynomial (Fin n) K))
      (FractionRing (MvPolynomial (Fin n) K)) :=
  let _ : Algebra.FormallyEtale (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (MvPolynomial (Fin n) K))
  KaehlerDifferential.linearMapEquivDerivation K (FractionRing (MvPolynomial (Fin n) K))
    ((ratKaehlerBasis K n).constr (FractionRing (MvPolynomial (Fin n) K))
      fun i ↦ algebraMap (MvPolynomial (Fin n) K) _ (P i))

/-- Value of `ratVectorFieldDeriv` on a coordinate generator `zᵢ`. -/
@[simp]
theorem ratVectorFieldDeriv_algebraMap_X (P : Fin n → MvPolynomial (Fin n) K) (i : Fin n) :
    ratVectorFieldDeriv K n P
        (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (X i)) =
      algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (P i) := by
  change ((ratKaehlerBasis K n).constr (FractionRing (MvPolynomial (Fin n) K))
      fun j ↦ algebraMap (MvPolynomial (Fin n) K) _ (P j))
    (KaehlerDifferential.D K (FractionRing (MvPolynomial (Fin n) K))
      (algebraMap (MvPolynomial (Fin n) K) _ (X i))) = _
  rw [← ratKaehlerBasis_apply, Module.Basis.constr_basis]

/-- Factoring `ratVectorFieldDeriv` through `KaehlerDifferential.D` via the coordinate basis. -/
theorem ratVectorFieldDeriv_eq_constr_D (P : Fin n → MvPolynomial (Fin n) K)
    (f : FractionRing (MvPolynomial (Fin n) K)) :
    ratVectorFieldDeriv K n P f =
      (ratKaehlerBasis K n).constr (FractionRing (MvPolynomial (Fin n) K))
        (fun i ↦ algebraMap (MvPolynomial (Fin n) K) _ (P i))
        (KaehlerDifferential.D K (FractionRing (MvPolynomial (Fin n) K)) f) := by
  rfl

/-- A rational function $f \in K(z)$ is a rational first integral of the polynomial vector field
`P` if $df \neq 0$ and $X(f) = 0$ (Section 5, `main.tex:691`). -/
def IsVectorFieldRationalFirstIntegral (P : Fin n → MvPolynomial (Fin n) K)
    (f : FractionRing (MvPolynomial (Fin n) K)) : Prop :=
  KaehlerDifferential.D K (FractionRing (MvPolynomial (Fin n) K)) f ≠ 0 ∧
    ratVectorFieldDeriv K n P f = 0

/-- Unfolding characterization of `IsVectorFieldRationalFirstIntegral`. -/
theorem isVectorFieldRationalFirstIntegral_iff {P : Fin n → MvPolynomial (Fin n) K}
    {f : FractionRing (MvPolynomial (Fin n) K)} :
    IsVectorFieldRationalFirstIntegral K n P f ↔
      KaehlerDifferential.D K (FractionRing (MvPolynomial (Fin n) K)) f ≠ 0 ∧
        ratVectorFieldDeriv K n P f = 0 :=
  Iff.rfl

end Integrability

end Papers.arxiv_2102_00520
