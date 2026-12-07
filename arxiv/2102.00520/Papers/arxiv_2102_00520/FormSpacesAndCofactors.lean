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

public import Papers.arxiv_2102_00520.DiffConstants
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.LinearAlgebra.ExteriorPower.Basic

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Filtrations by $p$-Degree, Jouanolou Dimensions, and Cofactors

This module formalizes the $p$-degree filtrations, dimension bounds (Definition 2.4,
`main.tex:320-337`), canonical polynomial-to-rational form embeddings (`main.tex:300-350`), and
cofactor degree/Nullstellensatz properties (`main.tex:480-488`) inside
`namespace Papers.arxiv_2102_00520`:

1. Filtrations `polyPDegSubmodule` ($\mathcal{M}_d$), `ratPDegSubspace` ($\mathcal{L}_d$), and
   `ratFormsOfPDegree` ($\Omega^r_{\mathcal{L}_d / K(z^p)}$), stabilizing at $s(d) = \min(d,
   n(p-1))$.
2. Exact formula and upper bound `dimN_le_min` (Definition 2.4, `main.tex:320-337`):
   $N_K(n, d, r) \le \min\{\binom{n}{r} p^n, \dim_K \Omega^r_d(K^n)\}$.
3. Coordinate-basis compatibility and injectivity of `toRatForm`, plus the canonical inclusion
   $\Omega^r_d(K^n) \to \Omega^r_{\mathcal{L}_{s(d)} / K(z^p)}$ (`main.tex:350`).
4. Cofactor total-degree bound $\Theta_F \in \Omega^{r+1}_{d-1}(K^n)$ (`main.tex:483`) and the
   Nullstellensatz zero-locus invariance characterization for squarefree $F$ (`main.tex:484-488`).

## Main declarations

* `Papers.arxiv_2102_00520.polyPDegSubmodule_eq_top`,
  `Papers.arxiv_2102_00520.ratPDegSubspace_eq_top`,
  `Papers.arxiv_2102_00520.ratFormsOfPDegree_eq_top`
* `Papers.arxiv_2102_00520.dimN_eq`, `Papers.arxiv_2102_00520.dimN_le_min`
* `Papers.arxiv_2102_00520.toRatForm_injective`,
  `Papers.arxiv_2102_00520.toRatForm_mem_ratFormsOfPDegree`
* `Papers.arxiv_2102_00520.cofactor_mem_polyFormsOfDegree`,
  `Papers.arxiv_2102_00520.isInvariantPoly_iff_zeroLocus`
-/

public section

namespace Papers.arxiv_2102_00520

open MvPolynomial PaperLib.Field

private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finsupp.add_apply, ih, Finset.sum_insert hx]

private lemma pMonomialIndex_sum_le (n p : ℕ) (m : PMonomialIndex p n) :
    (∑ j : Fin n, (m j : ℕ)) ≤ n * (p - 1) := by
  calc
    (∑ j : Fin n, (m j : ℕ)) ≤ ∑ _j : Fin n, (p - 1) :=
      Finset.sum_le_sum fun j _ ↦ Nat.le_pred_of_lt (m j).2
    _ = n * (p - 1) := by simp

private lemma pMonomialPoly_zero_eq_one (K : Type*) [CommSemiring K] (n p : ℕ) [NeZero p] :
    pMonomialPoly (R := K) (0 : PMonomialIndex p n) = 1 := by
  simp [pMonomialPoly_def]

section FiltrationsAndDimensions

variable (K : Type*) [Field K] (n p : ℕ)

/-- Monotonicity of `polyPDegSubmodule` in `d`. -/
theorem polyPDegSubmodule_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    polyPDegSubmodule K n p d₁ ≤ polyPDegSubmodule K n p d₂ := by
  rw [polyPDegSubmodule_def, polyPDegSubmodule_def]
  refine Submodule.span_mono ?_
  rintro F ⟨m, hm, rfl⟩
  exact ⟨m, le_trans hm h, rfl⟩

/-- `polyPDegSubmodule K n p 0` equals the `K[z^p]`-span of `1` (`main.tex:302`). -/
theorem mem_polyPDegSubmodule_zero_iff [NeZero p] {F : MvPolynomial (Fin n) K} :
    F ∈ polyPDegSubmodule K n p 0 ↔ F ∈ polyDiffConstants K n p := by
  rw [polyPDegSubmodule_def]
  have hset : { G : MvPolynomial (Fin n) K | ∃ m : PMonomialIndex p n,
        (∑ j : Fin n, (m j : ℕ)) ≤ 0 ∧ G = pMonomialPoly (R := K) m } = {1} := by
    ext G
    constructor
    · rintro ⟨m, hm, rfl⟩
      have hm0 : m = 0 := by
        ext j
        exact Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hm) j (Finset.mem_univ j)
      rw [hm0, pMonomialPoly_zero_eq_one]
      rfl
    · intro hG
      rw [Set.mem_singleton_iff.mp hG]
      exact ⟨0, by simp, (pMonomialPoly_zero_eq_one K n p).symm⟩
  rw [hset]
  constructor
  · intro hF
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hF
    have hsmul : c • (1 : MvPolynomial (Fin n) K) = (c : MvPolynomial (Fin n) K) * 1 := rfl
    rw [← hc, hsmul, mul_one]
    exact c.2
  · intro hF
    refine Submodule.mem_span_singleton.mpr ⟨⟨F, hF⟩, ?_⟩
    change F * 1 = F
    exact mul_one F

/-- `polyPDegSubmodule K n p d = ⊤` once `d ≥ n * (p - 1)` (`main.tex:302`). -/
theorem polyPDegSubmodule_eq_top [NeZero p] {d : ℕ} (hd : n * (p - 1) ≤ d) :
    polyPDegSubmodule K n p d = ⊤ := by
  rw [eq_top_iff]
  rintro F -
  obtain ⟨c, rfl, -⟩ := existsUnique_poly_pMonomial_decomp K n p F
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  have hc_mem : MvPolynomial.expand p (c m) ∈ polyDiffConstants K n p :=
    (mem_polyDiffConstants_iff K n p).mpr ⟨c m, rfl⟩
  have hm_mem : pMonomialPoly (R := K) m ∈ polyPDegSubmodule K n p d := by
    rw [polyPDegSubmodule_def]
    exact Submodule.subset_span ⟨m, le_trans (pMonomialIndex_sum_le n p m) hd, rfl⟩
  have hsmul : (⟨MvPolynomial.expand p (c m), hc_mem⟩ : polyDiffConstants K n p) •
      pMonomialPoly (R := K) m = MvPolynomial.expand p (c m) * pMonomialPoly (R := K) m := rfl
  rw [← hsmul]
  exact Submodule.smul_mem _ _ hm_mem

/-- Monotonicity of `ratPDegSubspace` in `d`. -/
theorem ratPDegSubspace_mono [NeZero p] {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    ratPDegSubspace K n p d₁ ≤ ratPDegSubspace K n p d₂ := by
  rw [ratPDegSubspace_def, ratPDegSubspace_def]
  refine Submodule.span_mono ?_
  rintro f ⟨m, hm, rfl⟩
  exact ⟨m, le_trans hm h, rfl⟩

/-- `ratPDegSubspace K n p 0` coincides with `ratDiffConstants K n p` (`main.tex:306`). -/
theorem mem_ratPDegSubspace_zero_iff [NeZero p]
    {f : FractionRing (MvPolynomial (Fin n) K)} :
    f ∈ ratPDegSubspace K n p 0 ↔ f ∈ ratDiffConstants K n p := by
  rw [ratPDegSubspace_def]
  have hset : { g : FractionRing (MvPolynomial (Fin n) K) | ∃ m : PMonomialIndex p n,
        (∑ j : Fin n, (m j : ℕ)) ≤ 0 ∧
          g = algebraMap (MvPolynomial (Fin n) K) _ (pMonomialPoly (R := K) m) } = {1} := by
    ext g
    constructor
    · rintro ⟨m, hm, rfl⟩
      have hm0 : m = 0 := by
        ext j
        exact Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hm) j (Finset.mem_univ j)
      rw [hm0, pMonomialPoly_zero_eq_one, map_one]
      rfl
    · intro hg
      rw [Set.mem_singleton_iff.mp hg]
      exact ⟨0, by simp, by rw [pMonomialPoly_zero_eq_one, map_one]⟩
  rw [hset]
  constructor
  · intro hf
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hf
    rw [← hc]
    change (c : FractionRing (MvPolynomial (Fin n) K)) * 1 ∈ ratDiffConstants K n p
    rw [mul_one]
    exact c.2
  · intro hf
    refine Submodule.mem_span_singleton.mpr ⟨⟨f, hf⟩, ?_⟩
    change f * 1 = f
    exact mul_one f

/-- Stabilization of `ratPDegSubspace` at `s(d) = min d (n * (p - 1))` (`main.tex:330`). -/
theorem ratPDegSubspace_eq_min [NeZero p] (d : ℕ) :
    ratPDegSubspace K n p d = ratPDegSubspace K n p (min d (n * (p - 1))) := by
  apply le_antisymm
  · rw [ratPDegSubspace_def, ratPDegSubspace_def]
    refine Submodule.span_mono ?_
    rintro f ⟨m, hm, rfl⟩
    exact ⟨m, le_min hm (pMonomialIndex_sum_le n p m), rfl⟩
  · exact ratPDegSubspace_mono K n p (min_le_left _ _)

/-- In characteristic `p > 0`, `ratPDegSubspace K n p d = ⊤` for `d ≥ n * (p - 1)`
(`main.tex:306`). -/
theorem ratPDegSubspace_eq_top [Fact p.Prime] [CharP K p] {d : ℕ} (hd : n * (p - 1) ≤ d) :
    ratPDegSubspace K n p d = ⊤ := by
  rw [ratPDegSubspace_def, ← span_ratPMonomials_eq_top K n p]
  congr 1
  ext f
  constructor
  · rintro ⟨m, _, rfl⟩
    exact ⟨m, rfl⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, le_trans (pMonomialIndex_sum_le n p m) hd, rfl⟩

/-- Canonical `K(z^p)`-basis of `ratPDegSubspace K n p d` indexed by `p`-monomials of degree
at most `d`. -/
noncomputable def ratPDegSubspaceBasis [Fact p.Prime] [CharP K p] (d : ℕ) :
    Module.Basis { m : PMonomialIndex p n // (∑ j : Fin n, (m j : ℕ)) ≤ d }
      (ratDiffConstants K n p) (ratPDegSubspace K n p d) :=
  let v : { m : PMonomialIndex p n // (∑ j : Fin n, (m j : ℕ)) ≤ d } →
      ratPDegSubspace K n p d :=
    fun m ↦ ⟨ratPBasis K n p m.1, by
      rw [ratPDegSubspace_def]
      exact Submodule.subset_span ⟨m.1, m.2, by rw [ratPBasis_apply]⟩⟩
  Module.Basis.mk (v := v)
    (by
      refine LinearIndependent.of_comp (ratPDegSubspace K n p d).subtype ?_
      change LinearIndependent (ratDiffConstants K n p)
        (fun m : { m : PMonomialIndex p n // (∑ j : Fin n, (m j : ℕ)) ≤ d } ↦
          ratPBasis K n p m.1)
      exact (ratPBasis K n p).linearIndependent.comp Subtype.val Subtype.val_injective)
    (by
      rintro ⟨x, hx⟩ -
      have hx' : x ∈ Submodule.span (ratDiffConstants K n p)
          (Set.range fun m : { m : PMonomialIndex p n // (∑ j : Fin n, (m j : ℕ)) ≤ d } ↦
            ratPBasis K n p m.1) := by
        rw [ratPDegSubspace_def] at hx
        refine Submodule.span_mono ?_ hx
        rintro f ⟨m, hm, rfl⟩
        exact ⟨⟨m, hm⟩, ratPBasis_apply K n p m⟩
      have hmap : x ∈ Submodule.map (ratPDegSubspace K n p d).subtype
          (Submodule.span (ratDiffConstants K n p) (Set.range v)) := by
        rw [Submodule.map_span, ← Set.range_comp]
        exact hx'
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hmap
      have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
      exact hy_eq ▸ hy)

/-- Exact `K(z^p)`-dimension of `ratPDegSubspace K n p d`. -/
theorem finrank_ratPDegSubspace [Fact p.Prime] [CharP K p] (d : ℕ) :
    Module.finrank (ratDiffConstants K n p) (ratPDegSubspace K n p d) =
      Fintype.card { m : PMonomialIndex p n // (∑ j : Fin n, (m j : ℕ)) ≤ d } :=
  Module.finrank_eq_card_basis (ratPDegSubspaceBasis K n p d)

/-- Monotonicity of `ratFormsOfPDegree` in `d`. -/
theorem ratFormsOfPDegree_mono (r : ℕ) [NeZero p] {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    ratFormsOfPDegree K n r p d₁ ≤ ratFormsOfPDegree K n r p d₂ := by
  intro ω hω
  rw [mem_ratFormsOfPDegree_iff] at hω ⊢
  exact fun s ↦ ratPDegSubspace_mono K n p h (hω s)

/-- Stabilization `ratFormsOfPDegree K n r p d = ratFormsOfPDegree K n r p (min d (n * (p - 1)))`
(`main.tex:330`). -/
theorem ratFormsOfPDegree_eq_min (r : ℕ) [NeZero p] (d : ℕ) :
    ratFormsOfPDegree K n r p d = ratFormsOfPDegree K n r p (min d (n * (p - 1))) := by
  ext ω
  simp only [mem_ratFormsOfPDegree_iff, ratPDegSubspace_eq_min K n p d]

/-- In characteristic `p > 0`, `ratFormsOfPDegree K n r p d = ⊤` once `d ≥ n * (p - 1)`
(`main.tex:345`). -/
theorem ratFormsOfPDegree_eq_top [Fact p.Prime] [CharP K p] (r : ℕ) {d : ℕ}
    (hd : n * (p - 1) ≤ d) :
    ratFormsOfPDegree K n r p d = ⊤ := by
  rw [eq_top_iff]
  intro ω _
  rw [mem_ratFormsOfPDegree_iff]
  intro s
  rw [ratPDegSubspace_eq_top K n p hd]
  trivial

/-- `K(z^p)`-linear equivalence identifying `ratFormsOfPDegree K n r p d` with
`(Set.powersetCard (Fin n) r → ratPDegSubspace K n p d)` (coordinatewise formulation of
`Ω^r_0(K^n) ⊗_K L_d`, Definition 2.4, `main.tex:320-337`). -/
noncomputable def ratFormsOfPDegreeEquiv (r : ℕ) [NeZero p] (d : ℕ) :
    ratFormsOfPDegree K n r p d ≃ₗ[ratDiffConstants K n p]
      (Set.powersetCard (Fin n) r → ratPDegSubspace K n p d) where
  toFun ω s :=
    ⟨((ratKaehlerBasis K n).exteriorPower r).repr ω.1 s,
      (mem_ratFormsOfPDegree_iff K n).mp ω.2 s⟩
  invFun f :=
    ⟨((ratKaehlerBasis K n).exteriorPower r).repr.symm
        (Finsupp.equivFunOnFinite.symm fun s ↦ (f s : FractionRing (MvPolynomial (Fin n) K))),
      (mem_ratFormsOfPDegree_iff K n).mpr fun s ↦ by
        rw [LinearEquiv.apply_symm_apply]
        exact (f s).2⟩
  map_add' ω₁ ω₂ := by
    apply _root_.funext; intro s; apply Subtype.ext; simp
  map_smul' c ω := by
    apply _root_.funext; intro s; apply Subtype.ext
    have hsmul : c • ω.1 = (c : FractionRing (MvPolynomial (Fin n) K)) • ω.1 := rfl
    change ((ratKaehlerBasis K n).exteriorPower r).repr (c • ω.1) s =
      (c : FractionRing (MvPolynomial (Fin n) K)) •
        ((ratKaehlerBasis K n).exteriorPower r).repr ω.1 s
    rw [hsmul, map_smul, Finsupp.smul_apply]
  left_inv ω := by
    apply Subtype.ext
    change ((ratKaehlerBasis K n).exteriorPower r).repr.symm
        (Finsupp.equivFunOnFinite.symm fun s ↦
          ((ratKaehlerBasis K n).exteriorPower r).repr ω.1 s) = ω.1
    rw [show (Finsupp.equivFunOnFinite.symm fun s ↦
        ((ratKaehlerBasis K n).exteriorPower r).repr ω.1 s) =
      ((ratKaehlerBasis K n).exteriorPower r).repr ω.1 from by ext s; rfl]
    exact LinearEquiv.symm_apply_apply _ _
  right_inv f := by
    apply _root_.funext; intro s; apply Subtype.ext
    change ((ratKaehlerBasis K n).exteriorPower r).repr
      (((ratKaehlerBasis K n).exteriorPower r).repr.symm
        (Finsupp.equivFunOnFinite.symm fun s ↦ (f s : FractionRing (MvPolynomial (Fin n) K))))
      s = (f s : FractionRing (MvPolynomial (Fin n) K))
    rw [LinearEquiv.apply_symm_apply]
    rfl

private lemma card_powersetCard_fin (r : ℕ) :
    Fintype.card (Set.powersetCard (Fin n) r) = n.choose r := by
  rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Exact formula for Jouanolou's dimension `dimN K n d r p`
(Definition 2.4, `main.tex:320-337`). -/
theorem dimN_eq [Fact p.Prime] [CharP K p] (d r : ℕ) :
    dimN K n d r p =
      n.choose r * Fintype.card { m : PMonomialIndex p n // (∑ j : Fin n, (m j : ℕ)) ≤ d } := by
  let _ : Module.Finite (ratDiffConstants K n p) (ratPDegSubspace K n p d) :=
    Module.Finite.of_basis (ratPDegSubspaceBasis K n p d)
  rw [dimN_def, LinearEquiv.finrank_eq (ratFormsOfPDegreeEquiv K n p r d),
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, card_powersetCard_fin,
    smul_eq_mul, finrank_ratPDegSubspace]

/-- `K`-linear equivalence identifying `polyFormsOfDegree K n r d` with
`(Set.powersetCard (Fin n) r → MvPolynomial.restrictTotalDegree (Fin n) K d)`. -/
noncomputable def polyFormsOfDegreeEquiv (r d : ℕ) :
    polyFormsOfDegree K n r d ≃ₗ[K]
      (Set.powersetCard (Fin n) r → MvPolynomial.restrictTotalDegree (Fin n) K d) where
  toFun ω s :=
    ⟨((polyKaehlerBasis K n).exteriorPower r).repr ω.1 s,
      (mem_polyFormsOfDegree_iff K n).mp ω.2 s⟩
  invFun f :=
    ⟨((polyKaehlerBasis K n).exteriorPower r).repr.symm
        (Finsupp.equivFunOnFinite.symm fun s ↦ (f s : MvPolynomial (Fin n) K)),
      (mem_polyFormsOfDegree_iff K n).mpr fun s ↦ by
        rw [LinearEquiv.apply_symm_apply]
        exact (f s).2⟩
  map_add' ω₁ ω₂ := by
    apply _root_.funext; intro s; apply Subtype.ext; simp
  map_smul' c ω := by
    apply _root_.funext; intro s; apply Subtype.ext
    have hsmul : (c • ω.1 : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K])) =
        (MvPolynomial.C c : MvPolynomial (Fin n) K) • ω.1 := by
      ext
      rw [Submodule.coe_smul_of_tower, Submodule.coe_smul, MvPolynomial.C_eq_algebraMap,
        algebraMap_smul]
    change ((polyKaehlerBasis K n).exteriorPower r).repr (c • ω.1) s =
      c • ((polyKaehlerBasis K n).exteriorPower r).repr ω.1 s
    rw [hsmul, map_smul, Finsupp.smul_apply, MvPolynomial.C_eq_algebraMap,
      IsScalarTower.algebraMap_smul]
  left_inv ω := by
    apply Subtype.ext
    change ((polyKaehlerBasis K n).exteriorPower r).repr.symm
        (Finsupp.equivFunOnFinite.symm fun s ↦
          ((polyKaehlerBasis K n).exteriorPower r).repr ω.1 s) = ω.1
    rw [show (Finsupp.equivFunOnFinite.symm fun s ↦
        ((polyKaehlerBasis K n).exteriorPower r).repr ω.1 s) =
      ((polyKaehlerBasis K n).exteriorPower r).repr ω.1 from by ext s; rfl]
    exact LinearEquiv.symm_apply_apply _ _
  right_inv f := by
    apply _root_.funext; intro s; apply Subtype.ext
    change ((polyKaehlerBasis K n).exteriorPower r).repr
      (((polyKaehlerBasis K n).exteriorPower r).repr.symm
        (Finsupp.equivFunOnFinite.symm fun s ↦ (f s : MvPolynomial (Fin n) K)))
      s = (f s : MvPolynomial (Fin n) K)
    rw [LinearEquiv.apply_symm_apply]
    rfl

/-- Dimension of `polyFormsOfDegree K n r d` over `K`. -/
theorem finrank_polyFormsOfDegree (r d : ℕ) :
    Module.finrank K (polyFormsOfDegree K n r d) = n.choose r * (d + n).choose n := by
  rw [LinearEquiv.finrank_eq (polyFormsOfDegreeEquiv K n r d), Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, card_powersetCard_fin, smul_eq_mul,
    TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]

/-- Dimension upper bound `N_K(n, d, r) ≤ min ((n.choose r) * p ^ n) (dim_K Ω^r_d(K^n))`
(Definition 2.4, `main.tex:320-337`). -/
theorem dimN_le_min [Fact p.Prime] [CharP K p] (d r : ℕ) :
    dimN K n d r p ≤ min (n.choose r * p ^ n) (Module.finrank K (polyFormsOfDegree K n r d)) := by
  rw [dimN_eq, finrank_polyFormsOfDegree]
  refine le_min ?_ ?_
  · refine Nat.mul_le_mul_left _ ?_
    calc
      Fintype.card { m : PMonomialIndex p n // (∑ j : Fin n, (m j : ℕ)) ≤ d }
          ≤ Fintype.card (PMonomialIndex p n) := Fintype.card_subtype_le _
      _ = p ^ n := card_pMonomialIndex p n
  · refine Nat.mul_le_mul_left _ ?_
    let f : { m : PMonomialIndex p n // (∑ j : Fin n, (m j : ℕ)) ≤ d } →
        { s : Fin n →₀ ℕ // s.degree ≤ d } :=
      fun m ↦ ⟨(Finsupp.equivFunOnFinite.symm m.1).mapRange Fin.val (Fin.val_zero p), by
        rw [Finsupp.degree_eq_sum]
        simpa [Finsupp.mapRange_apply] using m.2⟩
    have hf : Function.Injective f := by
      intro m₁ m₂ hm
      apply Subtype.ext
      ext i
      have h := DFunLike.congr_fun (congrArg Subtype.val hm) i
      dsimp [f] at h
      exact h
    have _ : Finite { s : Fin n →₀ ℕ // s.degree ≤ d } :=
      Module.Finite.finite_basis (MvPolynomial.basisRestrictTotalDegree (Fin n) K d)
    have hcard : Nat.card { s : Fin n →₀ ℕ // s.degree ≤ d } = (d + n).choose n := by
      have hfin :=
        Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictTotalDegree (Fin n) K d)
      rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin] at hfin
      exact hfin.symm
    rw [Fintype.card_eq_nat_card, ← hcard]
    exact Nat.card_le_card_of_injective f hf

end FiltrationsAndDimensions

section EmbeddingAndCofactors

variable (K : Type*) [Field K] (n : ℕ)

private lemma mapExterior_ιMulti {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (r : ℕ) (v : Fin r → Ω[A⁄R]) :
    KaehlerDifferential.mapExterior f (ExteriorAlgebra.ιMulti A r v) =
      ExteriorAlgebra.ιMulti B r (KaehlerDifferential.mapSemilinear f ∘ v) := by
  induction r with
  | zero =>
    simp [ExteriorAlgebra.ιMulti_zero_apply]
  | succ r ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply, map_mul,
      KaehlerDifferential.mapExterior_ι, ih]
    rfl

/-- `toRatForm` maps the polynomial exterior basis to the rational exterior basis. -/
theorem toRatForm_basis_apply (r : ℕ) (s : Set.powersetCard (Fin n) r) :
    toRatForm K n r ((polyKaehlerBasis K n).exteriorPower r s) =
      (ratKaehlerBasis K n).exteriorPower r s := by
  apply Subtype.ext
  rw [coe_toRatForm_apply, exteriorPower.basis_apply, exteriorPower.basis_apply]
  change KaehlerDifferential.mapExterior
      (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)))
      ((exteriorPower.ιMulti_family (MvPolynomial (Fin n) K) r (polyKaehlerBasis K n) s :
        ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K])) :
        ExteriorAlgebra _ _) = _
  rw [exteriorPower.ιMulti_family, exteriorPower.ιMulti_family,
    exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe, mapExterior_ιMulti]
  refine congrArg (ExteriorAlgebra.ιMulti (FractionRing (MvPolynomial (Fin n) K)) r) ?_
  ext i
  exact mapSemilinear_polyKaehlerBasis K n _

/-- In the canonical exterior-power bases, `toRatForm` acts by `algebraMap` on coordinates. -/
@[simp]
theorem ratKaehlerBasis_exteriorPower_repr_toRatForm {r : ℕ}
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K]))
    (s : Set.powersetCard (Fin n) r) :
    ((ratKaehlerBasis K n).exteriorPower r).repr (toRatForm K n r ω) s =
      algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
        (((polyKaehlerBasis K n).exteriorPower r).repr ω s) := by
  let b := (polyKaehlerBasis K n).exteriorPower r
  let b' := (ratKaehlerBasis K n).exteriorPower r
  have hω : ω = ∑ t : Set.powersetCard (Fin n) r, b.repr ω t • b t := (b.sum_repr ω).symm
  have hmap : toRatForm K n r ω = ∑ t : Set.powersetCard (Fin n) r,
      algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
        (b.repr ω t) • b' t := by
    conv_lhs => rw [hω, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    apply Subtype.ext
    rw [coe_toRatForm_apply, Submodule.coe_smul, Submodule.coe_smul,
      KaehlerDifferential.mapExterior_smul, ← coe_toRatForm_apply, toRatForm_basis_apply]
    rfl
  rw [hmap, map_sum, finsupp_sum_apply]
  have hterm : ∀ t ∈ Finset.univ,
      b'.repr (algebraMap (MvPolynomial (Fin n) K)
          (FractionRing (MvPolynomial (Fin n) K)) (b.repr ω t) • b' t) s =
        if t = s then
          algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
            (b.repr ω t)
        else 0 := by
    intro t _
    rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    split_ifs with hts
    · rw [mul_one]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ s) h)]

/-- The polynomial-to-rational form embedding `toRatForm K n r` is injective (`main.tex:350`). -/
theorem toRatForm_injective (r : ℕ) : Function.Injective (toRatForm K n r) := by
  rw [injective_iff_map_eq_zero]
  intro ω hω
  apply ((polyKaehlerBasis K n).exteriorPower r).repr.injective
  ext s
  have hs := congrArg (fun ξ ↦ ((ratKaehlerBasis K n).exteriorPower r).repr ξ s) hω
  rw [ratKaehlerBasis_exteriorPower_repr_toRatForm, map_zero, Finsupp.zero_apply] at hs
  have h0 : ((polyKaehlerBasis K n).exteriorPower r).repr ω s = 0 :=
    IsFractionRing.injective (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K)) (by simpa using hs)
  simp [h0]

private lemma monomial_mem_ratPDegSubspace (p : ℕ) [NeZero p] {e : Fin n →₀ ℕ} {d : ℕ}
    (he : e.degree ≤ d) (a : K) :
    algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
        (MvPolynomial.monomial e a) ∈ ratPDegSubspace K n p d := by
  let q : Fin n →₀ ℕ := Finsupp.ofSupportFinite (fun j ↦ e j / p)
    (e.support.finite_toSet.subset fun j hj ↦ by
      simp only [Function.mem_support, ne_eq] at hj
      simpa using fun h0 ↦ hj (by simp [h0]))
  let m : PMonomialIndex p n := fun j ↦ ⟨e j % p, Nat.mod_lt (e j) (NeZero.pos p)⟩
  have hdecomp : e =
      p • q + (Finsupp.equivFunOnFinite.symm m).mapRange Fin.val (Fin.val_zero p) := by
    ext j
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.mapRange_apply, q, m, Finsupp.ofSupportFinite_coe]
    exact (Nat.div_add_mod (e j) p).symm
  have hmon : MvPolynomial.monomial e a =
      MvPolynomial.expand p (MvPolynomial.monomial q a) * pMonomialPoly (R := K) m := by
    rw [MvPolynomial.expand_monomial, pMonomialPoly_eq_monomial, MvPolynomial.monomial_mul_monomial,
      mul_one, ← hdecomp]
  rw [hmon, map_mul]
  have hc : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
      (MvPolynomial.expand p (MvPolynomial.monomial q a)) ∈ ratDiffConstants K n p :=
    (mem_ratDiffConstants_iff K n p).mpr
      ⟨algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.monomial q a),
        ratExpandHom_algebraMap K n p _⟩
  have hmdeg : (∑ j : Fin n, (m j : ℕ)) ≤ d := by
    calc
      (∑ j : Fin n, (m j : ℕ)) = ∑ j : Fin n, e j % p := rfl
      _ ≤ ∑ j : Fin n, e j := Finset.sum_le_sum fun j _ ↦ Nat.mod_le (e j) p
      _ = e.degree := by rw [Finsupp.degree_eq_sum]
      _ ≤ d := he
  have hpm : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
      (pMonomialPoly (R := K) m) ∈ ratPDegSubspace K n p d := by
    rw [ratPDegSubspace_def]
    exact Submodule.subset_span ⟨m, hmdeg, rfl⟩
  have hsmul : (⟨algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
      (MvPolynomial.expand p (MvPolynomial.monomial q a)), hc⟩ : ratDiffConstants K n p) •
      algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
        (pMonomialPoly (R := K) m) =
      algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
        (MvPolynomial.expand p (MvPolynomial.monomial q a)) *
        algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
          (pMonomialPoly (R := K) m) :=
    Subring.smul_def _ _
  rw [← hsmul]
  exact Submodule.smul_mem _ _ hpm

/-- Natural inclusion `Ω^r_d(K^n) → Ω^r_{\mathcal{L}_{s(d)}/K(z^p)}` where
`s(d) = min d (n * (p - 1))` (`main.tex:350`). -/
theorem toRatForm_mem_ratFormsOfPDegree {r d p : ℕ} [NeZero p]
    {ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K])}
    (hω : ω ∈ polyFormsOfDegree K n r d) :
    toRatForm K n r ω ∈ ratFormsOfPDegree K n r p (min d (n * (p - 1))) := by
  rw [← ratFormsOfPDegree_eq_min, mem_ratFormsOfPDegree_iff]
  intro s
  rw [ratKaehlerBasis_exteriorPower_repr_toRatForm]
  have hs := (mem_polyFormsOfDegree_iff K n).mp hω s
  rw [MvPolynomial.mem_restrictTotalDegree] at hs
  set F := ((polyKaehlerBasis K n).exteriorPower r).repr ω s
  change algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) F ∈
    ratPDegSubspace K n p d
  rw [MvPolynomial.as_sum F, map_sum]
  refine Submodule.sum_mem _ fun e he ↦ ?_
  exact monomial_mem_ratPDegSubspace K n p (le_trans (MvPolynomial.le_totalDegree he) hs) _

private lemma exterior_mul_ι_D_mem_polyFormsOfDegree {r d : ℕ}
    {ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K])}
    (hω : ω ∈ polyFormsOfDegree K n r d) (F : MvPolynomial (Fin n) K) :
    (⟨(ω : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) *
        ExteriorAlgebra.ι _ (KaehlerDifferential.D K (MvPolynomial (Fin n) K) F),
      SetLike.mul_mem_graded ω.2 (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)⟩ :
      ↥(⋀[MvPolynomial (Fin n) K]^(r + 1) Ω[MvPolynomial (Fin n) K⁄K])) ∈
      polyFormsOfDegree K n (r + 1) (d + (F.totalDegree - 1)) := by
  classical
  let b := polyKaehlerBasis K n
  let br := b.exteriorPower r
  let br1 := b.exteriorPower (r + 1)
  have hω_sum : (ω : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) =
      ∑ s : Set.powersetCard (Fin n) r,
        (br.repr ω s : MvPolynomial (Fin n) K) •
          (br s : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) := by
    have h1 := (br.sum_repr ω).symm
    have h2 := congrArg Subtype.val h1
    rw [Submodule.coe_sum] at h2
    exact h2.trans (Finset.sum_congr rfl fun s _ ↦ rfl)
  have hD_sum : ExteriorAlgebra.ι (MvPolynomial (Fin n) K)
        (KaehlerDifferential.D K (MvPolynomial (Fin n) K) F) =
      ∑ j : Fin n, MvPolynomial.pderiv j F • ExteriorAlgebra.ι _ (b j) := by
    have h1 : KaehlerDifferential.D K (MvPolynomial (Fin n) K) F =
        ∑ j : Fin n, MvPolynomial.pderiv j F • b j := by
      have hrep := (b.sum_repr (KaehlerDifferential.D K (MvPolynomial (Fin n) K) F)).symm
      refine hrep.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [show b = polyKaehlerBasis K n from rfl, polyKaehlerBasis_def,
        KaehlerDifferential.mvPolynomialBasis_repr_apply]
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
  have hterm_deg : ∀ (s : Set.powersetCard (Fin n) r) (j : Fin n)
      (t : Set.powersetCard (Fin n) (r + 1)),
      ∃ c : K, br1.repr
        (⟨(br s : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) *
            ExteriorAlgebra.ι _ (b j),
          SetLike.mul_mem_graded (br s).2 (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)⟩ :
          ↥(⋀[MvPolynomial (Fin n) K]^(r + 1) Ω[MvPolynomial (Fin n) K⁄K])) t =
        MvPolynomial.C c := by
    intro s j t
    let v : Fin r → Ω[MvPolynomial (Fin n) K⁄K] :=
      fun i ↦ b (Set.powersetCard.ofFinEmbEquiv.symm s i)
    have hbrs : (br s : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) =
        ExteriorAlgebra.ιMulti (MvPolynomial (Fin n) K) r v := by
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.ιMulti_apply_coe]
      rfl
    have hι : ExteriorAlgebra.ι (MvPolynomial (Fin n) K) (b j) =
        ExteriorAlgebra.ιMulti (MvPolynomial (Fin n) K) 1 (fun _ : Fin 1 ↦ b j) := by
      simp [ExteriorAlgebra.ιMulti_succ_apply]
    have hcomm : ExteriorAlgebra.ιMulti (MvPolynomial (Fin n) K) r v *
          ExteriorAlgebra.ι _ (b j) =
        (-1 : MvPolynomial (Fin n) K) ^ (1 * r) •
          (ExteriorAlgebra.ι _ (b j) * ExteriorAlgebra.ιMulti (MvPolynomial (Fin n) K) r v) := by
      rw [hι]
      exact TauCeti.ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul v _
    have hcons : ((⟨(br s : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) *
            ExteriorAlgebra.ι _ (b j),
          SetLike.mul_mem_graded (br s).2 (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)⟩ :
          ↥(⋀[MvPolynomial (Fin n) K]^(r + 1) Ω[MvPolynomial (Fin n) K⁄K]))) =
        (-1 : MvPolynomial (Fin n) K) ^ r •
          exteriorPower.ιMulti (MvPolynomial (Fin n) K) (r + 1)
            (Fin.cons (b j) v : Fin (r + 1) → Ω[MvPolynomial (Fin n) K⁄K]) := by
      apply Subtype.ext
      rw [Submodule.coe_smul, ← TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti,
        TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, exteriorPower.ιMulti_apply_coe]
      change (br s : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) *
          ExteriorAlgebra.ι _ (b j) =
        (-1 : MvPolynomial (Fin n) K) ^ r •
          (ExteriorAlgebra.ι _ (b j) * ExteriorAlgebra.ιMulti (MvPolynomial (Fin n) K) r v)
      rw [hbrs, hcomm, one_mul]
    rw [hcons, map_smul, Finsupp.smul_apply, smul_eq_mul, exteriorPower.basis_repr_apply,
      exteriorPower.ιMultiDual_apply_ιMulti]
    let idxS : Fin r → Fin n := fun a ↦ Set.powersetCard.ofFinEmbEquiv.symm s a
    let M0 : Matrix (Fin (r + 1)) (Fin (r + 1)) K := Matrix.of fun i k ↦
      if (Set.powersetCard.ofFinEmbEquiv.symm t k : Fin n) =
          (Fin.cons j idxS : Fin (r + 1) → Fin n) i then 1 else 0
    have hmat : Matrix.of (fun i k ↦ b.coord (Set.powersetCard.ofFinEmbEquiv.symm t k)
        ((Fin.cons (b j) v : Fin (r + 1) → Ω[MvPolynomial (Fin n) K⁄K]) i)) =
        MvPolynomial.C.mapMatrix M0 := by
      refine Matrix.ext fun i k ↦ ?_
      simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        Module.Basis.coord_apply, M0]
      induction i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Module.Basis.repr_self, Finsupp.single_apply, apply_ite,
          map_one, map_zero]
        by_cases h : (Set.powersetCard.ofFinEmbEquiv.symm t k : Fin n) = j
        · simp [h]
        · simp [h, Ne.symm h]
      | succ i =>
        simp only [Fin.cons_succ, v, idxS, Module.Basis.repr_self, Finsupp.single_apply,
          apply_ite, map_one, map_zero]
        by_cases h : (Set.powersetCard.ofFinEmbEquiv.symm t k : Fin n) =
            (Set.powersetCard.ofFinEmbEquiv.symm s i : Fin n)
        · simp [h]
        · simp [h, Ne.symm h]
    rw [hmat, ← RingHom.map_det]
    refine ⟨(-1 : K) ^ r * M0.det, ?_⟩
    simp [map_pow, map_neg, map_one, map_mul]
  let ξ_all : ↥(⋀[MvPolynomial (Fin n) K]^(r + 1) Ω[MvPolynomial (Fin n) K⁄K]) :=
    ⟨(ω : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) *
        ExteriorAlgebra.ι _ (KaehlerDifferential.D K (MvPolynomial (Fin n) K) F),
      SetLike.mul_mem_graded ω.2 (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)⟩
  have hdecom : ξ_all = ∑ s : Set.powersetCard (Fin n) r, ∑ j : Fin n,
      (br.repr ω s * MvPolynomial.pderiv j F) •
        (⟨(br s : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) *
              ExteriorAlgebra.ι _ (b j),
          SetLike.mul_mem_graded (br s).2 (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)⟩ :
          ↥(⋀[MvPolynomial (Fin n) K]^(r + 1) Ω[MvPolynomial (Fin n) K⁄K])) := by
    apply Subtype.ext
    change (ω : ExteriorAlgebra (MvPolynomial (Fin n) K) Ω[MvPolynomial (Fin n) K⁄K]) *
        ExteriorAlgebra.ι _ _ = _
    rw [hω_sum, hD_sum, Finset.sum_mul, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Submodule.coe_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mem_polyFormsOfDegree_iff]
  intro t
  change br1.repr ξ_all t ∈ MvPolynomial.restrictTotalDegree (Fin n) K (d + (F.totalDegree - 1))
  rw [hdecom, map_sum, finsupp_sum_apply]
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  rw [map_sum, finsupp_sum_apply]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, MvPolynomial.mem_restrictTotalDegree]
  obtain ⟨c, hc⟩ := hterm_deg s j t
  rw [hc]
  have hs_deg := (mem_polyFormsOfDegree_iff K n).mp hω s
  rw [MvPolynomial.mem_restrictTotalDegree] at hs_deg
  have hp_deg := pderiv_totalDegree_le K n j F
  have h1 : (br.repr ω s * MvPolynomial.pderiv j F * MvPolynomial.C c).totalDegree ≤
      (br.repr ω s * MvPolynomial.pderiv j F).totalDegree + (MvPolynomial.C c).totalDegree :=
    MvPolynomial.totalDegree_mul _ _
  have h2 : (br.repr ω s * MvPolynomial.pderiv j F).totalDegree ≤
      (br.repr ω s).totalDegree + (MvPolynomial.pderiv j F).totalDegree :=
    MvPolynomial.totalDegree_mul _ _
  rw [MvPolynomial.totalDegree_C, add_zero] at h1
  exact le_trans h1 (le_trans h2 (add_le_add hs_deg hp_deg))

/-- If `ω ∈ Ω^r_d(K^n)` and `F` is invariant by `ω`, then the cofactor `Θ_F` lies in
`Ω^{r+1}_{d-1}(K^n)` (`main.tex:483`). -/
theorem cofactor_mem_polyFormsOfDegree {r d : ℕ}
    {ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K])}
    (hω : ω ∈ polyFormsOfDegree K n r d) {F : MvPolynomial (Fin n) K}
    (hF : IsInvariantPoly K n ω F) :
    cofactor K n ω F ∈ polyFormsOfDegree K n (r + 1) (d - 1) := by
  have hF' := (isInvariantPoly_iff K n).mp hF
  have hF0 : F ≠ 0 := fun h0 ↦ hF'.1 (by rw [h0, map_zero])
  have hFdeg : 1 ≤ F.totalDegree := by
    by_contra hlt
    have h0 : F.totalDegree = 0 := Nat.lt_one_iff.mp (not_le.mp hlt)
    have hconst : ∀ j : Fin n, MvPolynomial.pderiv j F = 0 := by
      intro j
      ext d'
      rw [MvPolynomial.coeff_pderiv]
      by_cases hmem : d' + Finsupp.single j 1 ∈ F.support
      · have hle : ((d' + Finsupp.single j 1).sum fun _ e ↦ e) ≤ 0 :=
          le_trans (MvPolynomial.le_totalDegree hmem) h0.le
        rw [Nat.le_zero, Finsupp.sum] at hle
        have hsum0 := Finset.sum_eq_zero_iff.mp hle j (by simp)
        simp at hsum0
      · simp [MvPolynomial.notMem_support_iff.mp hmem]
    exact hF'.1 ((D_poly_eq_zero_iff_forall_pderiv K n F).mpr hconst)
  have hspec := cofactor_spec K n hF
  let ξ : ↥(⋀[MvPolynomial (Fin n) K]^(r + 1) Ω[MvPolynomial (Fin n) K⁄K]) :=
    ⟨(ω : ExteriorAlgebra _ _) *
        ExteriorAlgebra.ι _ (KaehlerDifferential.D K (MvPolynomial (Fin n) K) F),
      SetLike.mul_mem_graded ω.2 (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)⟩
  have hξ_eq : ξ = F • cofactor K n ω F := Subtype.ext hspec
  have hξ_mem := exterior_mul_ι_D_mem_polyFormsOfDegree K n hω F
  rw [mem_polyFormsOfDegree_iff]
  intro s
  rw [MvPolynomial.mem_restrictTotalDegree]
  have hcoord : ((polyKaehlerBasis K n).exteriorPower (r + 1)).repr ξ s =
      F * ((polyKaehlerBasis K n).exteriorPower (r + 1)).repr (cofactor K n ω F) s := by
    rw [hξ_eq, map_smul, Finsupp.smul_apply, smul_eq_mul]
  set c := ((polyKaehlerBasis K n).exteriorPower (r + 1)).repr (cofactor K n ω F) s
  by_cases hc : c = 0
  · simp [hc]
  · have hsum_deg := (mem_polyFormsOfDegree_iff K n).mp hξ_mem s
    rw [MvPolynomial.mem_restrictTotalDegree] at hsum_deg
    rw [hcoord, MvPolynomial.totalDegree_mul_of_isDomain hF0 hc] at hsum_deg
    omega

/-- Nullstellensatz characterization of polynomial invariance for squarefree `F`: `IsInvariantPoly`
holds iff `dF ≠ 0` and every coordinate of `ω ∧ dF` vanishes on the zero locus of `F` in
`AlgebraicClosure K` (`main.tex:484-488`). -/
theorem isInvariantPoly_iff_zeroLocus {r : ℕ}
    {ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K])}
    {F : MvPolynomial (Fin n) K} (hF : Squarefree F) :
    IsInvariantPoly K n ω F ↔
      KaehlerDifferential.D K (MvPolynomial (Fin n) K) F ≠ 0 ∧
        ∀ s : Set.powersetCard (Fin n) (r + 1),
          ∀ x ∈ MvPolynomial.zeroLocus (AlgebraicClosure K) (Ideal.span {F}),
            MvPolynomial.aeval x
              (((polyKaehlerBasis K n).exteriorPower (r + 1)).repr
                ⟨(ω : ExteriorAlgebra _ _) *
                    ExteriorAlgebra.ι _ (KaehlerDifferential.D K (MvPolynomial (Fin n) K) F),
                  SetLike.mul_mem_graded ω.2
                    (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)⟩ s) = 0 := by
  let b := (polyKaehlerBasis K n).exteriorPower (r + 1)
  let ξ : ↥(⋀[MvPolynomial (Fin n) K]^(r + 1) Ω[MvPolynomial (Fin n) K⁄K]) :=
    ⟨(ω : ExteriorAlgebra _ _) *
        ExteriorAlgebra.ι _ (KaehlerDifferential.D K (MvPolynomial (Fin n) K) F),
      SetLike.mul_mem_graded ω.2 (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)⟩
  have hF0 : F ≠ 0 := hF.ne_zero
  have hrad : (Ideal.span ({F} : Set (MvPolynomial (Fin n) K))).IsRadical :=
    (isRadical_iff_span_singleton).mp ((isRadical_iff_squarefree_of_ne_zero hF0).mpr hF)
  have hvan : MvPolynomial.vanishingIdeal K
      (MvPolynomial.zeroLocus (AlgebraicClosure K) (Ideal.span {F})) = Ideal.span {F} := by
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hrad.radical]
  rw [isInvariantPoly_iff]
  constructor
  · rintro ⟨hD, Θ, hΘ⟩
    refine ⟨hD, fun s x hx ↦ ?_⟩
    have hξΘ : ξ = F • Θ := Subtype.ext hΘ
    have hcoord : b.repr ξ s = F * b.repr Θ s := by
      rw [hξΘ, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [MvPolynomial.mem_zeroLocus_iff] at hx
    rw [hcoord, map_mul, hx F (Ideal.subset_span rfl), zero_mul]
  · rintro ⟨hD, hzero⟩
    refine ⟨hD, ?_⟩
    have hdvd : ∀ s : Set.powersetCard (Fin n) (r + 1), F ∣ b.repr ξ s := by
      intro s
      have hmem : b.repr ξ s ∈ Ideal.span ({F} : Set (MvPolynomial (Fin n) K)) := by
        rw [← hvan, MvPolynomial.mem_vanishingIdeal_iff]
        exact hzero s
      exact Ideal.mem_span_singleton.mp hmem
    choose c hc using hdvd
    refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm c), ?_⟩
    have hcoord : ξ = F • b.repr.symm (Finsupp.equivFunOnFinite.symm c) := by
      apply b.repr.injective
      refine Finsupp.ext fun s ↦ ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, LinearEquiv.apply_symm_apply]
      change (b.repr ξ) s = F * c s
      exact hc s
    exact congrArg Subtype.val hcoord

end EmbeddingAndCofactors

end Papers.arxiv_2102_00520
