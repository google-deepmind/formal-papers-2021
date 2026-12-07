module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Maxwell, "Generalising Kapranov's
   theorem for tropical geometry over hyperfields", arXiv:2108.01524,
   https://arxiv.org/abs/2108.01524, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.018.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01524.Defs
public import Papers.arxiv_2108_01524.TropicalComplex
public import Papers.arxiv_2108_01524.CharacterisingRAC

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.Real.Irrational

/-!
# Generalising Kapranov's Theorem over Hyperfields

This module formalizes Section 1 and Section 3 (*A Generalisation of Kapranov's Theorem*) of James
Maxwell, *Generalising Kapranov's theorem for tropical geometry over hyperfields*
(`arXiv:2108.01524v3`, *Journal of Algebra* 637 (2024)), together with the genuine-carrier
counterexample and sharp surjectivity repair documented in `README.md#formalization-notes`.
All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_01524.image_mvVariety_subset_variety_map`: forward variety inclusion
  `f(V(p)) ⊆ V(f_*(p))` for multivariate hyperpolynomials.
- `Papers.arxiv_2108_01524.monomialCurve`, `Papers.arxiv_2108_01524.expDot`,
  `Papers.arxiv_2108_01524.monomialPullback`, `Papers.arxiv_2108_01524.exists_injOn_expDot`,
  `Papers.arxiv_2108_01524.eval_monomialPullback`,
  `Papers.arxiv_2108_01524.map_monomialPullback`: monomial curve parameterization and univariate
  pullback hyperpolynomial.
- `Papers.arxiv_2108_01524.generalised_kapranov_inter_range`,
  `Papers.arxiv_2108_01524.generalised_kapranov`: unconditional range-restricted and surjective
  Generalised Kapranov's Theorem for RAC homomorphisms `f : H → MaxTropHyper ℝ`.
- `Papers.arxiv_2108_01524.ratCastTropHom`,
  `Papers.arxiv_2108_01524.isRelAlgClosed_ratCastTropHom`,
  `Papers.arxiv_2108_01524.errataTropBinomial`,
  `Papers.arxiv_2108_01524.errata_kapranov_counterexample_ratCastTropHom`,
  `Papers.arxiv_2108_01524.not_forall_kapranov_without_surjective`: non-surjective RAC
  counterexample `MaxTropHyper ℚ → MaxTropHyper ℝ` on `X₀ ⊞ X₁` at `(√2, √2)`.
- `Papers.arxiv_2108_01524.tropComplex_kapranov`,
  `Papers.arxiv_2108_01524.classical_kapranov_mvPolynomial`,
  `Papers.arxiv_2108_01524.classical_kapranov_laurent`,
  `Papers.arxiv_2108_01524.classical_kapranov_hahnSeries_complex`,
  `Papers.arxiv_2108_01524.hahnSeries_plane_line_sqrt_two_lift`: Kapranov's theorem over `𝕋ℂ`,
  classical polynomial/Laurent Kapranov, and unconditional `HahnSeries ℝ ℂ` instantiations.

## Source correspondence

`main.tex` (`arXiv:2108.01524v3`): Section 1 main theorem
(lines 145–148), Section 3 classical Kapranov theorem (lines 536–540), `\label{pushforwardgeneral}`
(lines 544–561), Generalised Kapranov's Theorem (lines 566–628), and the `𝕋ℂ → 𝕋` corollary
(line 632).

## Formalization Notes

In Section 1 (lines 145–148) and Section 3 (lines 566–569), choosing coordinate lifts
`λᵢ ∈ f⁻¹(aᵢ)` (line 576) requires `aᵢ ∈ Set.range f` (`Function.Surjective f` globally); without
surjectivity the statement is refuted by `errata_kapranov_counterexample_ratCastTropHom` on
`MaxTropHyper ℚ → MaxTropHyper ℝ` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2108_01524

open Hyperstructure

/-! ### Section 1: Forward Variety Inclusion and Mixed-Radix Monomial Pullback -/

/-- Forward variety inclusion along a hyperfield homomorphism: pushing roots of a multivariate
hyperpolynomial `p` coordinatewise through `f` lands inside the variety of `p.map f`. -/
theorem image_mvVariety_subset_variety_map {σ H₁ H₂ : Type*} [KrasnerHyperfield H₁]
    [KrasnerHyperfield H₂] (f : HyperringHom H₁ H₂) (p : MvHyperPoly σ H₁) :
    (fun x i ↦ f (x i)) '' p.variety ⊆ (p.map f).variety :=
  MvHyperPoly.image_variety_subset_variety_map f p

/-- Coordinatewise monomial curve `x ↦ (i ↦ lam i * x ^ d i)` with weights `d : σ → ℕ`. -/
def monomialCurve {σ H : Type*} [Mul H] [Pow H ℕ] (lam : σ → H) (d : σ → ℕ) (x : H) : σ → H :=
  fun i ↦ lam i * x ^ d i

lemma monomialCurve_def {σ H : Type*} [Mul H] [Pow H ℕ] (lam : σ → H) (d : σ → ℕ) :
    monomialCurve lam d = fun x i ↦ lam i * x ^ d i := by rfl

/-- Coordinate evaluation of `monomialCurve`. -/
@[simp, grind =] theorem monomialCurve_apply {σ H : Type*} [Mul H] [Pow H ℕ] (lam : σ → H)
    (d : σ → ℕ) (x : H) (i : σ) : monomialCurve lam d x i = lam i * x ^ d i := by rfl

/-- Evaluating `monomialCurve lam d` at `1` recovers `lam`. -/
@[simp] theorem monomialCurve_one {σ H : Type*} [Monoid H] (lam : σ → H) (d : σ → ℕ) :
    monomialCurve lam d 1 = lam := by ext i; simp [monomialCurve]

/-- Commutativity of `monomialCurve` with hyperring homomorphisms. -/
theorem map_monomialCurve {σ H₁ H₂ : Type*} [CommKrasnerHyperring H₁] [CommKrasnerHyperring H₂]
    (f : HyperringHom H₁ H₂) (lam : σ → H₁) (d : σ → ℕ) (x : H₁) :
    (fun i ↦ f (monomialCurve lam d x i)) = monomialCurve (fun i ↦ f (lam i)) d (f x) := by
  ext i; simp [monomialCurve, map_mul, map_pow]

/-- Exponent dot product `∑ i : σ, d i * m i` pairing `d : σ → ℕ` with `m : σ →₀ ℕ`. -/
def expDot {σ : Type*} [Fintype σ] (d : σ → ℕ) (m : σ →₀ ℕ) : ℕ := ∑ i : σ, d i * m i

lemma expDot_def {σ : Type*} [Fintype σ] (d : σ → ℕ) :
    expDot d = fun m ↦ ∑ i : σ, d i * m i := by rfl

/-- Evaluation formula for `expDot`. -/
@[simp, grind =] theorem expDot_apply {σ : Type*} [Fintype σ] (d : σ → ℕ) (m : σ →₀ ℕ) :
    expDot d m = ∑ i : σ, d i * m i := by rfl

private lemma baseB_digits_injective :
    ∀ {n B : ℕ} {g₁ g₂ : Fin n → ℕ}, (∀ k, g₁ k < B) → (∀ k, g₂ k < B) →
      (∑ k : Fin n, B ^ (k : ℕ) * g₁ k = ∑ k : Fin n, B ^ (k : ℕ) * g₂ k) → g₁ = g₂
  | 0, _, _, _, _, _, _ => funext fun k ↦ k.elim0
  | n + 1, B, g₁, g₂, hg₁, hg₂, hsum => by
    have hB : 0 < B := Nat.zero_lt_of_lt (hg₁ 0)
    have hsplit : ∀ g : Fin (n + 1) → ℕ, ∑ k : Fin (n + 1), B ^ (k : ℕ) * g k =
        g 0 + B * ∑ j : Fin n, B ^ (j : ℕ) * g j.succ := fun g ↦ by
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Finset.mul_sum]
      refine congrArg (g 0 + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [Fin.val_succ, pow_succ', mul_assoc]
    rw [hsplit g₁, hsplit g₂] at hsum
    have h0 : g₁ 0 = g₂ 0 := by
      have hm := congrArg (· % B) hsum
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hg₁ 0), Nat.mod_eq_of_lt (hg₂ 0)] at hm
    have htail : ∑ j : Fin n, B ^ (j : ℕ) * g₁ j.succ = ∑ j : Fin n, B ^ (j : ℕ) * g₂ j.succ := by
      have hd := congrArg (· / B) hsum
      rwa [Nat.add_mul_div_left _ _ hB, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (hg₁ 0), Nat.div_eq_of_lt (hg₂ 0), zero_add, zero_add] at hd
    have hsucc := baseB_digits_injective (fun j ↦ hg₁ j.succ) (fun j ↦ hg₂ j.succ) htail
    exact funext (Fin.cases h0 fun j ↦ congrFun hsucc j)

/-- For any finite set of multi-indices `S`, there exists `d : σ → ℕ` such that `expDot d` is
injective on `S`. -/
theorem exists_injOn_expDot {σ : Type*} [Fintype σ] (S : Finset (σ →₀ ℕ)) :
    ∃ d : σ → ℕ, Set.InjOn (expDot d) (S : Set (σ →₀ ℕ)) := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let B : ℕ := 1 + S.sup (fun m ↦ Finset.univ.sup m)
  refine ⟨fun i ↦ B ^ (e i : ℕ), fun m₁ hm₁ m₂ hm₂ hdot ↦ ?_⟩
  have hlt : ∀ m ∈ S, ∀ k : Fin (Fintype.card σ), m (e.symm k) < B := fun m hm k ↦ by
    have h1 : m (e.symm k) ≤ Finset.univ.sup m := Finset.le_sup (Finset.mem_univ _)
    have h2 : Finset.univ.sup m ≤ S.sup (fun m' ↦ Finset.univ.sup m') :=
      Finset.le_sup (f := fun m' : σ →₀ ℕ ↦ Finset.univ.sup m') hm
    dsimp only [B]; omega
  have hconv : ∀ m : σ →₀ ℕ, expDot (fun i ↦ B ^ (e i : ℕ)) m =
      ∑ k : Fin (Fintype.card σ), B ^ (k : ℕ) * m (e.symm k) := fun m ↦ by
    rw [expDot_apply]
    simpa only [Equiv.symm_apply_apply] using e.sum_comp (fun k ↦ B ^ (k : ℕ) * m (e.symm k))
  rw [hconv m₁, hconv m₂] at hdot
  have hfun := baseB_digits_injective (hlt m₁ hm₁) (hlt m₂ hm₂) hdot
  ext i; simpa using congrFun hfun (e i)

/-- Univariate pullback hyperpolynomial substituting `X_i ↦ lam i * X ^ d i` into `p`. -/
noncomputable def monomialPullback {σ H : Type*} [Fintype σ] [CommKrasnerHyperring H]
    (lam : σ → H) (d : σ → ℕ) (p : MvHyperPoly σ H) : HyperPoly H := by
  classical
  exact HyperPoly.ofFin (n := p.support.sup (expDot d)) fun k ↦
    if h : ∃ m ∈ p.support, expDot d m = (k : ℕ) then
      p.coeff h.choose * h.choose.prod (fun i e ↦ lam i ^ e)
    else 0

lemma monomialPullback_def {σ H : Type*} [Fintype σ] [CommKrasnerHyperring H]
    (lam : σ → H) (d : σ → ℕ) (p : MvHyperPoly σ H) :
    monomialPullback lam d p = by
      classical
      exact HyperPoly.ofFin (n := p.support.sup (expDot d)) fun k ↦
        if h : ∃ m ∈ p.support, expDot d m = (k : ℕ) then
          p.coeff h.choose * h.choose.prod (fun i e ↦ lam i ^ e)
        else 0 := by rfl

/-- Coefficient of `monomialPullback lam d p` at `expDot d m` for `m ∈ p.support`. -/
theorem coeff_monomialPullback_of_mem_support {σ H : Type*} [Fintype σ] [CommKrasnerHyperring H]
    {lam : σ → H} {d : σ → ℕ} {p : MvHyperPoly σ H}
    (hd : Set.InjOn (expDot d) (p.support : Set (σ →₀ ℕ))) {m : σ →₀ ℕ} (hm : m ∈ p.support) :
    (monomialPullback lam d p).coeff (expDot d m) = p.coeff m * m.prod (fun i e ↦ lam i ^ e) := by
  classical
  have hlt : expDot d m < p.support.sup (expDot d) + 1 := Nat.lt_succ_of_le (Finset.le_sup hm)
  have hex : ∃ m' ∈ p.support, expDot d m' = expDot d m := ⟨m, hm, rfl⟩
  rw [monomialPullback_def, HyperPoly.coeff_ofFin]
  simp only [hlt, hex, ↓reduceDIte]
  rw [hd hex.choose_spec.1 hm hex.choose_spec.2]

/-- Coefficient of `monomialPullback lam d p` vanishes outside `p.support.image (expDot d)`. -/
theorem coeff_monomialPullback_of_not_exists {σ H : Type*} [Fintype σ] [CommKrasnerHyperring H]
    (lam : σ → H) (d : σ → ℕ) (p : MvHyperPoly σ H) {k : ℕ}
    (hk : ¬ ∃ m ∈ p.support, expDot d m = k) : (monomialPullback lam d p).coeff k = 0 := by
  classical
  rw [monomialPullback_def, HyperPoly.coeff_ofFin]
  simp only [hk, ↓reduceDIte, dite_eq_ite, ite_self]

private lemma haddFinset_image_of_injOn {α β A : Type*} [DecidableEq β] [AddCanonicalHypergroup A]
    {s : Finset α} {f : α → β} (hf : Set.InjOn f (s : Set α)) (g : β → A) :
    AddCanonicalHypergroup.haddFinset (s.image f) g =
      AddCanonicalHypergroup.haddFinset s (fun a ↦ g (f a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hf_t := hf.mono fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)
    have hfa : f a ∉ t.image f := fun hmem ↦ by
      rcases Finset.mem_image.mp hmem with ⟨b, hb, hfb⟩
      exact hat (hf (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb))
        (Finset.mem_coe.mpr (Finset.mem_insert_self a t)) hfb ▸ hb)
    rw [Finset.image_insert, AddCanonicalHypergroup.haddFinset_insert hfa,
      AddCanonicalHypergroup.haddFinset_insert hat, ih hf_t]

private lemma finsupp_prod_monomialCurve {σ H : Type*} [Fintype σ] [CommMonoid H]
    (lam : σ → H) (d : σ → ℕ) (x : H) (m : σ →₀ ℕ) :
    m.prod (fun i e ↦ monomialCurve lam d x i ^ e) =
      m.prod (fun i e ↦ lam i ^ e) * x ^ expDot d m := by
  rw [Finsupp.prod_fintype m _ (fun _ ↦ pow_zero _),
    Finsupp.prod_fintype m _ (fun _ ↦ pow_zero _), expDot_apply]
  simp_rw [monomialCurve_apply, mul_pow, ← pow_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Pullback evaluation formula along `monomialCurve lam d x`. -/
theorem eval_monomialPullback {σ H : Type*} [Fintype σ] [CommKrasnerHyperring H]
    {lam : σ → H} {d : σ → ℕ} {p : MvHyperPoly σ H}
    (hd : Set.InjOn (expDot d) (p.support : Set (σ →₀ ℕ))) (x : H) :
    (monomialPullback lam d p).eval x = p.eval (monomialCurve lam d x) := by
  classical
  let q := monomialPullback lam d p
  let S := p.support.image (expDot d)
  have hsub : q.support ⊆ S := fun k hk ↦ by
    by_contra hnot
    refine HyperPoly.mem_support_iff.mp hk
      (coeff_monomialPullback_of_not_exists lam d p fun h ↦ ?_)
    rcases h with ⟨m, hm, rfl⟩; exact hnot (Finset.mem_image_of_mem (expDot d) hm)
  have hzero : ∀ k ∈ S, k ∉ q.support → q.coeff k * x ^ k = 0 := fun k _ hk ↦ by
    rw [not_imp_comm.mp HyperPoly.mem_support_iff.mpr hk, zero_mul]
  rw [HyperPoly.eval_def, AddCanonicalHypergroup.haddFinset_subset_of_eq_zero hsub hzero,
    haddFinset_image_of_injOn hd, MvHyperPoly.eval_def]
  refine AddCanonicalHypergroup.haddFinset_congr rfl fun m hm ↦ ?_
  rw [coeff_monomialPullback_of_mem_support hd hm, mul_assoc, finsupp_prod_monomialCurve]

private lemma support_mvHyperPoly_map {σ H₁ H₂ : Type*} [KrasnerHyperfield H₁]
    [KrasnerHyperfield H₂] (f : HyperringHom H₁ H₂) (p : MvHyperPoly σ H₁) :
    (p.map f).support = p.support := by
  ext m; simp [MvHyperPoly.mem_support_iff, MvHyperPoly.coeff_map, f.map_ne_zero_iff]

/-- Pushforward of `monomialPullback` commutes with `MvHyperPoly.map` when `expDot d` is injective
on `p.support`. -/
theorem map_monomialPullback {σ H₁ H₂ : Type*} [Fintype σ] [KrasnerHyperfield H₁]
    [KrasnerHyperfield H₂] (f : HyperringHom H₁ H₂) {lam : σ → H₁} {d : σ → ℕ}
    {p : MvHyperPoly σ H₁} (hd : Set.InjOn (expDot d) (p.support : Set (σ →₀ ℕ))) :
    (monomialPullback lam d p).map f = monomialPullback (fun i ↦ f (lam i)) d (p.map f) := by
  have hsupp : (p.map f).support = p.support := support_mvHyperPoly_map f p
  have hd' : Set.InjOn (expDot d) ((p.map f).support : Set (σ →₀ ℕ)) := hsupp ▸ hd
  ext k; rw [HyperPoly.coeff_map]
  by_cases hex : ∃ m ∈ p.support, expDot d m = k
  · rcases hex with ⟨m, hm, rfl⟩
    rw [coeff_monomialPullback_of_mem_support hd hm,
      coeff_monomialPullback_of_mem_support hd' (hsupp ▸ hm), MvHyperPoly.coeff_map, map_mul,
      Finsupp.prod_fintype m _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype m _ (fun _ ↦ pow_zero _), map_prod]
    exact congrArg (f (p.coeff m) * ·) (Finset.prod_congr rfl fun i _ ↦ map_pow f (lam i) (m i))
  · rw [coeff_monomialPullback_of_not_exists lam d p hex, f.map_zero,
      coeff_monomialPullback_of_not_exists _ d (p.map f) (by rwa [hsupp])]

/-! ### Section 2: Generalised Kapranov's Theorem -/

private lemma mvVariety_map_inter_range_subset {σ H₁ H₂ : Type*} [Finite σ]
    [KrasnerHyperfield H₁] [KrasnerHyperfield H₂] {f : HyperringHom H₁ H₂}
    (hf : IsRelAlgClosed f) (p : MvHyperPoly σ H₁) :
    {a ∈ (p.map f).variety | ∀ i : σ, a i ∈ Set.range f} ⊆ (fun x i ↦ f (x i)) '' p.variety := by
  cases nonempty_fintype σ
  rintro a ⟨ha_var, ha_range⟩
  let lam : σ → H₁ := fun i ↦ (ha_range i).choose
  have hlam : (fun i ↦ f (lam i)) = a := funext fun i ↦ (ha_range i).choose_spec
  obtain ⟨d, hd⟩ := exists_injOn_expDot p.support
  have hd_map : Set.InjOn (expDot d) ((p.map f).support : Set (σ →₀ ℕ)) :=
    (support_mvHyperPoly_map f p) ▸ hd
  let q : HyperPoly H₁ := monomialPullback lam d p
  have h1_mem : (1 : H₂) ∈ (q.map f).variety := by
    rw [HyperPoly.mem_variety_iff, map_monomialPullback f hd, hlam,
      eval_monomialPullback hd_map 1, monomialCurve_one]
    exact MvHyperPoly.mem_variety_iff.mp ha_var
  by_cases hq : q = 0
  · refine ⟨lam, MvHyperPoly.mem_variety_iff.mpr ?_, hlam⟩
    rw [← monomialCurve_one lam d, ← eval_monomialPullback hd 1]
    change (0 : H₁) ∈ q.eval 1; rw [hq, HyperPoly.eval_zero]; exact Set.mem_singleton 0
  · obtain ⟨t, ht_var, hft⟩ := isRelAlgClosed_iff.mp hf q hq 1 h1_mem
    refine ⟨monomialCurve lam d t, ?_,
      (map_monomialCurve f lam d t).trans (by rw [hlam, hft, monomialCurve_one])⟩
    rw [MvHyperPoly.mem_variety_iff, ← eval_monomialPullback hd t]
    exact HyperPoly.mem_variety_iff.mp ht_var

/-- Unconditional range-restricted Generalised Kapranov's Theorem: for any RAC hyperfield
homomorphism `f : H → MaxTropHyper ℝ` and multivariate hyperpolynomial `p`, the points of
`(p.map f).variety` with coordinates in `Set.range f` coincide with `f(V(p))`. -/
theorem generalised_kapranov_inter_range {σ H : Type*} [Finite σ] [KrasnerHyperfield H]
    (f : HyperringHom H (MaxTropHyper ℝ)) (hf : IsRelAlgClosed f) (p : MvHyperPoly σ H) :
    {a ∈ (p.map f).variety | ∀ i : σ, a i ∈ Set.range f} = (fun x i ↦ f (x i)) '' p.variety := by
  refine Set.Subset.antisymm (mvVariety_map_inter_range_subset hf p) ?_
  rintro a ⟨x, hx, rfl⟩
  exact ⟨image_mvVariety_subset_variety_map f p ⟨x, hx, rfl⟩, fun i ↦ ⟨x i, rfl⟩⟩

/-- Generalised Kapranov's Theorem: for any surjective relatively algebraically closed hyperfield
homomorphism `f : H → MaxTropHyper ℝ` and multivariate hyperpolynomial `p`,
`(p.map f).variety = f(V(p))`. -/
theorem generalised_kapranov {σ H : Type*} [Finite σ] [KrasnerHyperfield H]
    (f : HyperringHom H (MaxTropHyper ℝ)) (hf : IsRelAlgClosed f)
    (hf_surj : Function.Surjective f) (p : MvHyperPoly σ H) :
    (p.map f).variety = (fun x i ↦ f (x i)) '' p.variety := by
  rw [← generalised_kapranov_inter_range f hf p]; ext a; simp [hf_surj _]

/-! ### Section 3: Counterexample Without Surjectivity (`MaxTropHyper ℚ → MaxTropHyper ℝ`) -/

/-- Canonical hyperfield embedding `MaxTropHyper ℚ → MaxTropHyper ℝ` induced by `ℚ ↪ ℝ`. -/
noncomputable def ratCastTropHom : HyperringHom (MaxTropHyper ℚ) (MaxTropHyper ℝ) :=
  MaxTropHyper.mapHom (Rat.castHom ℝ).toAddMonoidHom Rat.cast_strictMono

lemma ratCastTropHom_def :
    ratCastTropHom = MaxTropHyper.mapHom (Rat.castHom ℝ).toAddMonoidHom Rat.cast_strictMono := by
  rfl

/-- `ratCastTropHom` maps `0` to `0`. -/
theorem ratCastTropHom_zero : ratCastTropHom 0 = 0 := ratCastTropHom.map_zero

/-- `ratCastTropHom` casts finite rational elements to real elements. -/
@[simp, grind =] theorem ratCastTropHom_ofVal (q : ℚ) :
    ratCastTropHom (MaxTropHyper.ofVal q) = MaxTropHyper.ofVal (q : ℝ) := by
  rw [ratCastTropHom_def]; exact MaxTropHyper.mapHom_ofVal _ _ q

/-- `MaxTropHyper.ofVal √2` does not belong to the range of `ratCastTropHom`. -/
theorem ofVal_sqrt_two_notMem_range_ratCastTropHom :
    MaxTropHyper.ofVal (Real.sqrt 2) ∉ Set.range ratCastTropHom := by
  rintro ⟨x, hx⟩
  rcases MaxTropHyper.eq_zero_or_exists_ofVal x with rfl | ⟨q, rfl⟩
  · rw [ratCastTropHom_zero] at hx; exact MaxTropHyper.ofVal_ne_zero (Real.sqrt 2) hx.symm
  · rw [ratCastTropHom_ofVal, MaxTropHyper.ofVal_inj] at hx; exact irrational_sqrt_two ⟨q, hx⟩

/-- `ratCastTropHom` is not surjective onto `MaxTropHyper ℝ`. -/
theorem not_surjective_ratCastTropHom : ¬ Function.Surjective ratCastTropHom := fun hsurj ↦
  ofVal_sqrt_two_notMem_range_ratCastTropHom (hsurj _)

/-- The rational-to-real tropical hyperfield homomorphism `ratCastTropHom` is relatively
algebraically closed on all univariate hyperpolynomials. -/
theorem isRelAlgClosed_ratCastTropHom : IsRelAlgClosed ratCastTropHom := by
  rw [isRelAlgClosed_iff]
  intro p hp b hb
  rcases MaxTropHyper.eq_zero_or_exists_ofVal b with rfl | ⟨r, rfl⟩
  · have h0 := HyperPoly.zero_mem_variety_iff.mp hb
    rw [HyperPoly.coeff_map, ratCastTropHom.map_eq_zero_iff] at h0
    exact ⟨0, HyperPoly.zero_mem_variety_iff.mpr h0, ratCastTropHom_zero⟩
  · have hp_map : p.map ratCastTropHom ≠ 0 := mt (HyperPoly.map_eq_zero_iff _).mp hp
    obtain ⟨i₁, hi₁, i₂, hi₂, hne, heq, hmax⟩ :=
      (mem_variety_maxTropHyper_iff_exists_two_max_support hp_map
        (MaxTropHyper.ofVal_ne_zero r)).mp hb
    rw [HyperPoly.support_map] at hi₁ hi₂ hmax
    have hcoeff_val : ∀ k ∈ p.support, ∃ c : ℚ, p.coeff k = MaxTropHyper.ofVal c := fun k hk ↦
      (MaxTropHyper.eq_zero_or_exists_ofVal (p.coeff k)).resolve_left
        (HyperPoly.mem_support_iff.mp hk)
    let cVal : ℕ → ℚ := fun k ↦ if hk : k ∈ p.support then (hcoeff_val k hk).choose else 0
    have hcVal : ∀ k ∈ p.support, p.coeff k = MaxTropHyper.ofVal (cVal k) := fun k hk ↦ by
      simp only [cVal, hk, ↓reduceDIte]; exact (hcoeff_val k hk).choose_spec
    have hterm_real : ∀ k ∈ p.support, (p.map ratCastTropHom).coeff k * MaxTropHyper.ofVal r ^ k =
        MaxTropHyper.ofVal ((cVal k : ℝ) + (k : ℝ) * r) := fun k hk ↦ by
      rw [HyperPoly.coeff_map, hcVal k hk, ratCastTropHom_ofVal, ← MaxTropHyper.ofVal_nsmul,
        nsmul_eq_mul, ← MaxTropHyper.ofVal_add]
    rw [hterm_real i₁ hi₁, hterm_real i₂ hi₂, MaxTropHyper.ofVal_inj] at heq
    have hd_ne : (i₂ : ℚ) - (i₁ : ℚ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne.symm)
    have hd_ne_real : (i₂ : ℝ) - (i₁ : ℝ) ≠ 0 := by exact_mod_cast hd_ne
    let q : ℚ := (cVal i₁ - cVal i₂) / ((i₂ : ℚ) - (i₁ : ℚ))
    have hq_real : (q : ℝ) = r := by
      dsimp only [q]; push_cast; rw [div_eq_iff hd_ne_real]; linarith
    have hq_eq : cVal i₁ + (i₁ : ℚ) * q = cVal i₂ + (i₂ : ℚ) * q := by
      have hmul : ((i₂ : ℚ) - (i₁ : ℚ)) * q = cVal i₁ - cVal i₂ := mul_div_cancel₀ _ hd_ne
      linarith
    let a : MaxTropHyper ℚ := MaxTropHyper.ofVal q
    have hterm_rat : ∀ k ∈ p.support, p.coeff k * a ^ k =
        MaxTropHyper.ofVal (cVal k + (k : ℚ) * q) := fun k hk ↦ by
      rw [hcVal k hk, ← MaxTropHyper.ofVal_nsmul, nsmul_eq_mul, ← MaxTropHyper.ofVal_add]
    refine ⟨a, (mem_variety_maxTropHyper_iff_exists_two_max_support hp
      (MaxTropHyper.ofVal_ne_zero q)).mpr ⟨i₁, hi₁, i₂, hi₂, hne,
      by rw [hterm_rat i₁ hi₁, hterm_rat i₂ hi₂, hq_eq], fun k hk ↦ ?_⟩,
      by rw [ratCastTropHom_ofVal, hq_real]⟩
    have hk_le := hmax k hk
    rw [hterm_real k hk, hterm_real i₁ hi₁, MaxTropHyper.ofVal_le_ofVal, ← hq_real] at hk_le
    rw [hterm_rat k hk, hterm_rat i₁ hi₁, MaxTropHyper.ofVal_le_ofVal]
    exact_mod_cast hk_le

private def krasnerToMaxTrop (G : Type*) [AddCommGroup G] [LinearOrder G] :
    HyperringHom KrasnerHyper (MaxTropHyper G) where
  toFun x := if x = 0 then 0 else 1
  map_zero' := by simp
  image_hadd_subset' x y := by
    rcases KrasnerHyper.eq_zero_or_eq_one x with rfl | rfl <;>
      rcases KrasnerHyper.eq_zero_or_eq_one y with rfl | rfl
    · rw [KrasnerHyper.hadd_zero_left]; simp [Polygroup.hadd_zero]
    · rw [KrasnerHyper.hadd_zero_left]; simp [Polygroup.zero_hadd]
    · rw [KrasnerHyper.hadd_zero_right]; simp [Polygroup.hadd_zero]
    · rw [KrasnerHyper.hadd_one_one]
      simp only [KrasnerHyper.one_ne_zero, ↓reduceIte, MaxTropHyper.hadd_self]
      rintro _ ⟨z, hz, rfl⟩
      rcases Set.mem_insert_iff.mp hz with rfl | hz1
      · simp [MaxTropHyper.zero_le]
      · rw [Set.mem_singleton_iff.mp hz1]; simp
  map_mul' x y := by
    rcases KrasnerHyper.eq_zero_or_eq_one x with rfl | rfl <;>
      rcases KrasnerHyper.eq_zero_or_eq_one y with rfl | rfl <;> simp
  map_one' := by simp

/-- Bivariate linear tropical hyperpolynomial `X₀ ⊞ X₁` over `MaxTropHyper ℚ`. -/
noncomputable def errataTropBinomial : MvHyperPoly (Fin 2) (MaxTropHyper ℚ) :=
  (MvPolynomial.toMvHyperPoly (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)).map
    ((krasnerToMaxTrop ℚ).comp (KrasnerHyper.ofHyperfield (DiscreteHyper ℚ)))

/-- Coefficient formula for `errataTropBinomial`. -/
@[simp, grind =] theorem coeff_errataTropBinomial (m : Fin 2 →₀ ℕ) :
    errataTropBinomial.coeff m =
      if m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 then 1 else 0 := by
  have he_ne : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 :=
    fun h ↦ by simpa using Finsupp.ext_iff.mp h 0
  rw [errataTropBinomial, MvHyperPoly.coeff_map, MvPolynomial.coeff_toMvHyperPoly,
    HyperringHom.comp_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_X,
    MvPolynomial.coeff_X]
  by_cases hm₀ : m = Finsupp.single 0 1
  · subst hm₀
    simp only [true_or, ↓reduceIte, show Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 from
      he_ne.symm, add_zero]
    change krasnerToMaxTrop ℚ (KrasnerHyper.ofHyperfield (DiscreteHyper ℚ) 1) = 1
    rw [KrasnerHyper.ofHyperfield_of_ne_zero one_ne_zero, (krasnerToMaxTrop ℚ).map_one]
  · by_cases hm₁ : m = Finsupp.single 1 1
    · subst hm₁
      simp only [hm₀, or_true, ↓reduceIte, show Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1
        from he_ne, zero_add]
      change krasnerToMaxTrop ℚ (KrasnerHyper.ofHyperfield (DiscreteHyper ℚ) 1) = 1
      rw [KrasnerHyper.ofHyperfield_of_ne_zero one_ne_zero, (krasnerToMaxTrop ℚ).map_one]
    · simp only [hm₀, hm₁, or_self, ↓reduceIte, Ne.symm hm₀, Ne.symm hm₁, add_zero]
      change krasnerToMaxTrop ℚ (KrasnerHyper.ofHyperfield (DiscreteHyper ℚ) 0) = 0
      rw [KrasnerHyper.ofHyperfield_zero, (krasnerToMaxTrop ℚ).map_zero]

private lemma eval_map_errataTropBinomial (a : Fin 2 → MaxTropHyper ℝ) :
    (errataTropBinomial.map ratCastTropHom).eval a = HyperAdd.hadd (a 0) (a 1) := by
  classical
  let e₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let e₁ : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have he_ne : e₀ ≠ e₁ := fun h ↦ by simpa [e₀, e₁] using Finsupp.ext_iff.mp h 0
  have hcoeff : ∀ m : Fin 2 →₀ ℕ, (errataTropBinomial.map ratCastTropHom).coeff m =
      if m = e₀ ∨ m = e₁ then 1 else 0 := fun m ↦ by
    rw [MvHyperPoly.coeff_map, coeff_errataTropBinomial]
    split_ifs <;> simp [ratCastTropHom.map_one]
  have hsupp : (errataTropBinomial.map ratCastTropHom).support = insert e₀ {e₁} := by
    ext m
    simp only [MvHyperPoly.mem_support_iff, hcoeff, Finset.mem_insert, Finset.mem_singleton]
    split_ifs with h <;> simp [h]
  rw [MvHyperPoly.eval_def, hsupp,
    AddCanonicalHypergroup.haddFinset_insert (Finset.notMem_singleton.mpr he_ne),
    AddCanonicalHypergroup.haddFinset_singleton, hcoeff e₀, hcoeff e₁]
  simp [e₀, e₁, Finsupp.prod_single_index, haddLeft_singleton]

/-- Counterexample to multivariate Kapranov equality without `Function.Surjective f`:
`ratCastTropHom : MaxTropHyper ℚ → MaxTropHyper ℝ` is RAC, yet `(√2, √2)` belongs to
`(errataTropBinomial.map ratCastTropHom).variety` without lifting to `errataTropBinomial.variety`.
-/
theorem errata_kapranov_counterexample_ratCastTropHom :
    let a : Fin 2 → MaxTropHyper ℝ := fun _ ↦ MaxTropHyper.ofVal (Real.sqrt 2)
    IsRelAlgClosed ratCastTropHom ∧ ¬ Function.Surjective ratCastTropHom ∧
      a ∈ (errataTropBinomial.map ratCastTropHom).variety ∧
      a ∉ (fun x i ↦ ratCastTropHom (x i)) '' errataTropBinomial.variety ∧
      (errataTropBinomial.map ratCastTropHom).variety ≠
        (fun x i ↦ ratCastTropHom (x i)) '' errataTropBinomial.variety := by
  let a : Fin 2 → MaxTropHyper ℝ := fun _ ↦ MaxTropHyper.ofVal (Real.sqrt 2)
  have ha_mem : a ∈ (errataTropBinomial.map ratCastTropHom).variety := by
    rw [MvHyperPoly.mem_variety_iff, eval_map_errataTropBinomial, MaxTropHyper.hadd_self,
      Set.mem_ofPred_eq]
    exact MaxTropHyper.zero_le _
  have ha_notMem : a ∉ (fun x i ↦ ratCastTropHom (x i)) '' errataTropBinomial.variety := by
    rintro ⟨x, _, hx⟩; exact ofVal_sqrt_two_notMem_range_ratCastTropHom ⟨x 0, congrFun hx 0⟩
  exact ⟨isRelAlgClosed_ratCastTropHom, not_surjective_ratCastTropHom, ha_mem, ha_notMem,
    fun heq ↦ ha_notMem (heq ▸ ha_mem)⟩

/-- Without `Function.Surjective f`, `(p.map f).variety = f(V(p))` fails in general for RAC
homomorphisms `f : H → MaxTropHyper ℝ`. -/
theorem not_forall_kapranov_without_surjective :
    ¬ ∀ (H : Type) [KrasnerHyperfield H] (f : HyperringHom H (MaxTropHyper ℝ)),
      IsRelAlgClosed f → ∀ p : MvHyperPoly (Fin 2) H,
        (p.map f).variety = (fun x i ↦ f (x i)) '' p.variety := fun hall ↦
  errata_kapranov_counterexample_ratCastTropHom.2.2.2.2
    (hall (MaxTropHyper ℚ) ratCastTropHom isRelAlgClosed_ratCastTropHom errataTropBinomial)

/-! ### Section 4: Tropical Complex Kapranov and Classical Kapranov -/

/-- Kapranov's theorem for the tropical complex hyperfield `TropComplex`. -/
theorem tropComplex_kapranov {σ : Type*} [Finite σ] (p : MvHyperPoly σ TropComplex) :
    (p.map eta).variety = (fun z i ↦ eta (z i)) '' p.variety :=
  generalised_kapranov eta isRelAlgClosed_eta eta_surjective p

/-- Classical Kapranov's theorem for multivariate polynomials over an algebraically closed field
`K` with surjective valuation `v : AddValuation K (WithTop ℝ)`. -/
theorem classical_kapranov_mvPolynomial {σ K : Type*} [Finite σ] [Field K] [IsAlgClosed K]
    (v : AddValuation K (WithTop ℝ)) (hv : Function.Surjective v) (p : MvPolynomial σ K) :
    ((MvPolynomial.toMvHyperPoly p).map v.toMaxTropHyperHom).variety =
      (fun (x : σ → K) i ↦ v.toMaxTropHyperHom ⟨x i⟩) ''
        {x : σ → K | MvPolynomial.eval x p = 0} := by
  rw [generalised_kapranov v.toMaxTropHyperHom (isRelAlgClosed_toMaxTropHyperHom v)
    (v.toMaxTropHyperHom_surjective_iff.mpr hv) (MvPolynomial.toMvHyperPoly p)]
  ext a; constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun i ↦ (y i).val, MvPolynomial.mem_variety_toMvHyperPoly_iff.mp hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun i ↦ ⟨x i⟩, MvPolynomial.mem_variety_toMvHyperPoly_iff.mpr hx, rfl⟩

/-- Evaluation of a Laurent polynomial `p : AddMonoidAlgebra K (σ →₀ ℤ)` on `σ → Kˣ`. -/
noncomputable def laurentTorusEval {σ K : Type*} [Field K]
    (p : AddMonoidAlgebra K (σ →₀ ℤ)) (x : σ → Kˣ) : K :=
  ∑ m ∈ p.coeff.support, p.coeff m * m.prod (fun i k ↦ (x i : K) ^ k)

lemma laurentTorusEval_def {σ K : Type*} [Field K] (p : AddMonoidAlgebra K (σ →₀ ℤ)) :
    laurentTorusEval p =
      fun x ↦ ∑ m ∈ p.coeff.support, p.coeff m * m.prod (fun i k ↦ (x i : K) ^ k) := by rfl

/-- Evaluation formula for `laurentTorusEval`. -/
@[simp, grind =] theorem laurentTorusEval_apply {σ K : Type*} [Field K]
    (p : AddMonoidAlgebra K (σ →₀ ℤ)) (x : σ → Kˣ) :
    laurentTorusEval p x =
      ∑ m ∈ p.coeff.support, p.coeff m * m.prod (fun i k ↦ (x i : K) ^ k) := by rfl

/-- Algebraic torus subvariety `{x : σ → Kˣ | laurentTorusEval p x = 0}`. -/
def laurentTorusVariety {σ K : Type*} [Field K]
    (p : AddMonoidAlgebra K (σ →₀ ℤ)) : Set (σ → Kˣ) := {x : σ → Kˣ | laurentTorusEval p x = 0}

lemma laurentTorusVariety_def {σ K : Type*} [Field K] (p : AddMonoidAlgebra K (σ →₀ ℤ)) :
    laurentTorusVariety p = {x : σ → Kˣ | laurentTorusEval p x = 0} := by rfl

/-- Membership characterization for `laurentTorusVariety`. -/
@[simp, grind =] theorem mem_laurentTorusVariety_iff {σ K : Type*} [Field K]
    {p : AddMonoidAlgebra K (σ →₀ ℤ)} {x : σ → Kˣ} :
    x ∈ laurentTorusVariety p ↔ laurentTorusEval p x = 0 := by rfl

/-- Tropical hyperfield evaluation of `p : AddMonoidAlgebra K (σ →₀ ℤ)` along `v`. -/
noncomputable def tropLaurentEval {σ K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))
    (p : AddMonoidAlgebra K (σ →₀ ℤ)) (a : σ → MaxTropHyper ℝ) : Set (MaxTropHyper ℝ) :=
  AddCanonicalHypergroup.haddFinset p.coeff.support
    (fun m ↦ v.toMaxTropHyperHom ⟨p.coeff m⟩ * m.prod (fun i k ↦ a i ^ k))

lemma tropLaurentEval_def {σ K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))
    (p : AddMonoidAlgebra K (σ →₀ ℤ)) :
    tropLaurentEval v p = fun a ↦ AddCanonicalHypergroup.haddFinset p.coeff.support
      (fun m ↦ v.toMaxTropHyperHom ⟨p.coeff m⟩ * m.prod (fun i k ↦ a i ^ k)) := by rfl

/-- Evaluation formula for `tropLaurentEval`. -/
@[simp, grind =] theorem tropLaurentEval_apply {σ K : Type*} [Field K]
    (v : AddValuation K (WithTop ℝ)) (p : AddMonoidAlgebra K (σ →₀ ℤ))
    (a : σ → MaxTropHyper ℝ) :
    tropLaurentEval v p a = AddCanonicalHypergroup.haddFinset p.coeff.support
      (fun m ↦ v.toMaxTropHyperHom ⟨p.coeff m⟩ * m.prod (fun i k ↦ a i ^ k)) := by rfl

/-- Tropical torus variety of a multivariate Laurent polynomial `p` along `v`. -/
def tropLaurentTorusVariety {σ K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))
    (p : AddMonoidAlgebra K (σ →₀ ℤ)) : Set (σ → MaxTropHyper ℝ) :=
  {a : σ → MaxTropHyper ℝ | (∀ i, a i ≠ 0) ∧ 0 ∈ tropLaurentEval v p a}

lemma tropLaurentTorusVariety_def {σ K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))
    (p : AddMonoidAlgebra K (σ →₀ ℤ)) :
    tropLaurentTorusVariety v p =
      {a : σ → MaxTropHyper ℝ | (∀ i, a i ≠ 0) ∧ 0 ∈ tropLaurentEval v p a} := by rfl

/-- Membership characterization for `tropLaurentTorusVariety`. -/
@[simp, grind =] theorem mem_tropLaurentTorusVariety_iff {σ K : Type*} [Field K]
    {v : AddValuation K (WithTop ℝ)} {p : AddMonoidAlgebra K (σ →₀ ℤ)}
    {a : σ → MaxTropHyper ℝ} :
    a ∈ tropLaurentTorusVariety v p ↔ (∀ i, a i ≠ 0) ∧ 0 ∈ tropLaurentEval v p a := by rfl

private lemma coeff_sum_mvPolynomial {σ K ι : Type*} [CommSemiring K] (s : Finset ι)
    (g : ι → MvPolynomial σ K) (n : σ →₀ ℕ) :
    (∑ i ∈ s, g i).coeff n = ∑ i ∈ s, (g i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

private lemma prod_shiftIdx_eq {σ G₀ : Type*} [Fintype σ] [CommGroupWithZero G₀]
    {g : σ → G₀} (hg : ∀ i, g i ≠ 0) {M : σ → ℕ} {m : σ →₀ ℤ}
    (hm : ∀ i, 0 ≤ m i + (M i : ℤ)) :
    (Finsupp.equivFunOnFinite.symm (fun i ↦ (m i + (M i : ℤ)).toNat)).prod (fun i e ↦ g i ^ e) =
      (∏ i : σ, g i ^ M i) * m.prod (fun i k ↦ g i ^ k) := by
  let s : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ (m i + (M i : ℤ)).toNat)
  change s.prod (fun i e ↦ g i ^ e) = _
  rw [Finsupp.prod_fintype s _ (fun _ ↦ pow_zero _),
    Finsupp.prod_fintype m _ (fun _ ↦ zpow_zero _), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hs : (s i : ℤ) = (M i : ℤ) + m i := by
    have hi : s i = (m i + (M i : ℤ)).toNat := by simp [s]
    have h0 := hm i; rw [hi]; omega
  rw [← zpow_natCast (g i) (s i), hs, zpow_add₀ (hg i), zpow_natCast]

/-- Classical Kapranov's theorem for multivariate Laurent polynomials on the algebraic torus
`(σ → Kˣ)` over an algebraically closed field `K` with surjective valuation `v`. -/
theorem classical_kapranov_laurent {σ K : Type*} [Finite σ] [Field K] [IsAlgClosed K]
    (v : AddValuation K (WithTop ℝ)) (hv : Function.Surjective v)
    (p : AddMonoidAlgebra K (σ →₀ ℤ)) :
    tropLaurentTorusVariety v p =
      (fun (x : σ → Kˣ) i ↦ v.toMaxTropHyperHom ⟨(x i : K)⟩) '' laurentTorusVariety p := by
  classical
  cases nonempty_fintype σ
  let M : σ → ℕ := fun i ↦ p.coeff.support.sup (fun m ↦ (-m i).toNat)
  have hM : ∀ m ∈ p.coeff.support, ∀ i : σ, 0 ≤ m i + (M i : ℤ) := fun m hm i ↦ by
    have hle : (-m i).toNat ≤ M i :=
      Finset.le_sup (f := fun m' : σ →₀ ℤ ↦ (-m' i).toNat) hm
    omega
  let shiftIdx : (σ →₀ ℤ) → (σ →₀ ℕ) :=
    fun m ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ (m i + (M i : ℤ)).toNat)
  have hInj : Set.InjOn shiftIdx (p.coeff.support : Set (σ →₀ ℤ)) := fun m₁ hm₁ m₂ hm₂ hseq ↦ by
    ext i
    have h1 := hM m₁ hm₁ i; have h2 := hM m₂ hm₂ i
    have hi : (m₁ i + (M i : ℤ)).toNat = (m₂ i + (M i : ℤ)).toNat := by
      simpa [shiftIdx] using congrArg (fun s : σ →₀ ℕ ↦ s i) hseq
    omega
  let q : MvPolynomial σ K :=
    ∑ m ∈ p.coeff.support, MvPolynomial.monomial (shiftIdx m) (p.coeff m)
  have hq_coeff : ∀ m ∈ p.coeff.support, q.coeff (shiftIdx m) = p.coeff m := fun m hm ↦ by
    rw [coeff_sum_mvPolynomial, Finset.sum_eq_single m]
    · simp [MvPolynomial.coeff_monomial]
    · intro m' hm' hne
      have hs_ne : shiftIdx m' ≠ shiftIdx m := fun heq ↦ hne (hInj hm' hm heq)
      simp [MvPolynomial.coeff_monomial, hs_ne]
    · exact fun hnot ↦ absurd hm hnot
  have hq_supp : q.coeff.support = p.coeff.support.image shiftIdx := by
    ext n; rw [Finsupp.mem_support_iff, Finset.mem_image]
    refine ⟨fun hne ↦ ?_, ?_⟩
    · by_contra hnot; push Not at hnot
      exact hne ((coeff_sum_mvPolynomial _ _ _).trans (Finset.sum_eq_zero fun m hm ↦ by
        simp [MvPolynomial.coeff_monomial, hnot m hm]))
    · rintro ⟨m, hm, rfl⟩; rw [hq_coeff m hm]; exact Finsupp.mem_support_iff.mp hm
  have heval_field : ∀ x : σ → Kˣ, MvPolynomial.eval (fun i ↦ (x i : K)) q =
      (∏ i : σ, (x i : K) ^ M i) * laurentTorusEval p x := fun x ↦ by
    rw [map_sum, laurentTorusEval_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [MvPolynomial.eval_monomial, prod_shiftIdx_eq (fun i ↦ Units.ne_zero (x i)) (hM m hm)]
    ring
  have heval_trop : ∀ {a : σ → MaxTropHyper ℝ}, (∀ i, a i ≠ 0) →
      ((MvPolynomial.toMvHyperPoly q).map v.toMaxTropHyperHom).eval a =
        ((∏ i : σ, a i ^ M i) * ·) '' tropLaurentEval v p a := fun {a} ha ↦ by
    have hsupp_map : ((MvPolynomial.toMvHyperPoly q).map v.toMaxTropHyperHom).support =
        p.coeff.support.image shiftIdx := by
      rw [support_mvHyperPoly_map, MvPolynomial.support_toMvHyperPoly]; exact hq_supp
    rw [MvHyperPoly.eval_def, hsupp_map, haddFinset_image_of_injOn hInj, tropLaurentEval_apply,
      NonUnitalKrasnerHyperring.image_mul_left_haddFinset]
    refine AddCanonicalHypergroup.haddFinset_congr rfl fun m hm ↦ ?_
    rw [MvHyperPoly.coeff_map, MvPolynomial.coeff_toMvHyperPoly, hq_coeff m hm,
      prod_shiftIdx_eq ha (hM m hm)]
    ac_rfl
  ext a; rw [mem_tropLaurentTorusVariety_iff]; constructor
  · rintro ⟨ha_ne, h0_mem⟩
    have ha_q : a ∈ ((MvPolynomial.toMvHyperPoly q).map v.toMaxTropHyperHom).variety := by
      rw [MvHyperPoly.mem_variety_iff, heval_trop ha_ne]; exact ⟨0, h0_mem, mul_zero _⟩
    rw [classical_kapranov_mvPolynomial v hv q] at ha_q
    rcases ha_q with ⟨y, hy_eval, hya⟩
    change MvPolynomial.eval y q = 0 at hy_eval
    have hy_ne : ∀ i : σ, y i ≠ 0 := fun i hy0 ↦ by
      have hyi : v.toMaxTropHyperHom ⟨y i⟩ = a i := congrFun hya i
      rw [hy0] at hyi; exact ha_ne i (hyi.symm.trans v.toMaxTropHyperHom_zero)
    let x : σ → Kˣ := fun i ↦ Units.mk0 (y i) (hy_ne i)
    have hprod_ne : (∏ i : σ, (x i : K) ^ M i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (Units.ne_zero (x i))
    have hyx : (fun i ↦ (x i : K)) = y := funext fun i ↦ Units.val_mk0 (hy_ne i)
    rw [← hyx, heval_field x, mul_eq_zero] at hy_eval
    exact ⟨x, mem_laurentTorusVariety_iff.mpr (hy_eval.resolve_left hprod_ne),
      by simpa [x] using hya⟩
  · rintro ⟨x, hx_mem, rfl⟩
    have ha_ne : ∀ i : σ, v.toMaxTropHyperHom ⟨(x i : K)⟩ ≠ 0 := fun i ↦
      v.toMaxTropHyperHom.map_ne_zero_iff.mpr fun h0 ↦
        Units.ne_zero (x i) (congrArg DiscreteHyper.val h0)
    refine ⟨ha_ne, ?_⟩
    have hq_root : MvPolynomial.eval (fun i ↦ (x i : K)) q = 0 := by
      rw [heval_field x, mem_laurentTorusVariety_iff.mp hx_mem, mul_zero]
    have ha_q : (fun i ↦ v.toMaxTropHyperHom ⟨(x i : K)⟩) ∈
        ((MvPolynomial.toMvHyperPoly q).map v.toMaxTropHyperHom).variety := by
      rw [classical_kapranov_mvPolynomial v hv q]; exact ⟨fun i ↦ (x i : K), hq_root, rfl⟩
    rw [MvHyperPoly.mem_variety_iff, heval_trop ha_ne] at ha_q
    rcases ha_q with ⟨z, hz_mem, hmul0⟩
    have hu_ne : (∏ i : σ, v.toMaxTropHyperHom ⟨(x i : K)⟩ ^ M i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (ha_ne i)
    exact (mul_eq_zero.mp hmul0).resolve_left hu_ne ▸ hz_mem

/-- The additive valuation `HahnSeries.addVal ℝ ℂ` onto `WithTop ℝ` is surjective. -/
theorem surjective_hahnSeries_addVal : Function.Surjective (HahnSeries.addVal ℝ ℂ) :=
  ((HahnSeries.addVal ℝ ℂ).toMaxTropHyperHom_surjective_iff).mp
    surjective_hahnSeries_toMaxTropHyperHom

/-- Unconditional polynomial and Laurent Kapranov theorems on `HahnSeries ℝ ℂ`. -/
theorem classical_kapranov_hahnSeries_complex {σ : Type*} [Finite σ] :
    (∀ p : MvPolynomial σ (HahnSeries ℝ ℂ),
      ((MvPolynomial.toMvHyperPoly p).map (HahnSeries.addVal ℝ ℂ).toMaxTropHyperHom).variety =
        (fun (x : σ → HahnSeries ℝ ℂ) i ↦ (HahnSeries.addVal ℝ ℂ).toMaxTropHyperHom ⟨x i⟩) ''
          {x : σ → HahnSeries ℝ ℂ | MvPolynomial.eval x p = 0}) ∧
    (∀ p : AddMonoidAlgebra (HahnSeries ℝ ℂ) (σ →₀ ℤ),
      tropLaurentTorusVariety (HahnSeries.addVal ℝ ℂ) p =
        (fun (x : σ → (HahnSeries ℝ ℂ)ˣ) i ↦
          (HahnSeries.addVal ℝ ℂ).toMaxTropHyperHom ⟨(x i : HahnSeries ℝ ℂ)⟩) ''
          laurentTorusVariety p) := by
  let _ : IsAlgClosed (HahnSeries ℝ ℂ) := isAlgClosed_hahnSeries_real_complex
  exact ⟨classical_kapranov_mvPolynomial (HahnSeries.addVal ℝ ℂ) surjective_hahnSeries_addVal,
    classical_kapranov_laurent (HahnSeries.addVal ℝ ℂ) surjective_hahnSeries_addVal⟩

/-- Non-vacuity witness on `X₀ + X₁ + 1` over `HahnSeries ℝ ℂ`: the irrational tropical point
`(√2, √2)` belongs to the tropicalized variety and lifts to a root of `x₀ + x₁ + 1 = 0` in
`HahnSeries ℝ ℂ` with additive valuations `-√2`. -/
theorem hahnSeries_plane_line_sqrt_two_lift :
    let p : MvPolynomial (Fin 2) (HahnSeries ℝ ℂ) := MvPolynomial.X 0 + MvPolynomial.X 1 + 1
    let f := (HahnSeries.addVal ℝ ℂ).toMaxTropHyperHom
    let a : Fin 2 → MaxTropHyper ℝ := fun _ ↦ MaxTropHyper.ofVal (Real.sqrt 2)
    a ∈ ((MvPolynomial.toMvHyperPoly p).map f).variety ∧
      ∃ x : Fin 2 → HahnSeries ℝ ℂ, MvPolynomial.eval x p = 0 ∧
        ∀ i : Fin 2, HahnSeries.addVal ℝ ℂ (x i) = ((-Real.sqrt 2 : ℝ) : WithTop ℝ) := by
  classical
  let p : MvPolynomial (Fin 2) (HahnSeries ℝ ℂ) := MvPolynomial.X 0 + MvPolynomial.X 1 + 1
  let f := (HahnSeries.addVal ℝ ℂ).toMaxTropHyperHom
  let a : Fin 2 → MaxTropHyper ℝ := fun _ ↦ MaxTropHyper.ofVal (Real.sqrt 2)
  have he_ne : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 :=
    fun h ↦ by simpa using Finsupp.ext_iff.mp h 0
  have he₀_0 : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ 0 :=
    fun h ↦ by simpa using Finsupp.ext_iff.mp h 0
  have he₁_0 : (Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ 0 :=
    fun h ↦ by simpa using Finsupp.ext_iff.mp h 1
  have hp_coeff : ∀ m : Fin 2 →₀ ℕ, p.coeff m =
      if m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 ∨ m = 0 then 1 else 0 := fun m ↦ by
    simp only [p, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_X,
      MvPolynomial.coeff_one]
    by_cases hm₀ : m = Finsupp.single 0 1
    · subst hm₀; simp [he_ne.symm, he₀_0.symm]
    · by_cases hm₁ : m = Finsupp.single 1 1
      · subst hm₁; simp [hm₀, he_ne, he₁_0.symm]
      · by_cases hm : m = 0
        · subst hm; simp [hm₀, hm₁]
        · simp [hm₀, hm₁, hm, Ne.symm hm₀, Ne.symm hm₁, Ne.symm hm]
  let q := (MvPolynomial.toMvHyperPoly p).map f
  have hsupp : q.support = p.support :=
    (support_mvHyperPoly_map f _).trans (MvPolynomial.support_toMvHyperPoly p)
  have hterm₀ : q.coeff (Finsupp.single 0 1) * (Finsupp.single 0 1).prod (fun i k ↦ a i ^ k) =
      MaxTropHyper.ofVal (Real.sqrt 2) := by
    rw [MvHyperPoly.coeff_map, MvPolynomial.coeff_toMvHyperPoly, hp_coeff]
    simp [a, f.map_one, Finsupp.prod_single_index]
  have hterm₁ : q.coeff (Finsupp.single 1 1) * (Finsupp.single 1 1).prod (fun i k ↦ a i ^ k) =
      MaxTropHyper.ofVal (Real.sqrt 2) := by
    rw [MvHyperPoly.coeff_map, MvPolynomial.coeff_toMvHyperPoly, hp_coeff]
    simp [a, f.map_one, Finsupp.prod_single_index]
  have ha_var : a ∈ q.variety := by
    rw [MvHyperPoly.mem_variety_iff, MvHyperPoly.eval_def, MaxTropHyper.zero_mem_haddFinset_iff]
    refine .inr ⟨Finsupp.single 0 1, ?_, Finsupp.single 1 1, ?_, he_ne,
      hterm₀.trans hterm₁.symm, fun m hm ↦ ?_⟩
    · rw [hsupp, MvPolynomial.mem_support_iff, hp_coeff]; simp
    · rw [hsupp, MvPolynomial.mem_support_iff, hp_coeff]; simp
    · rw [hsupp, MvPolynomial.mem_support_iff, hp_coeff] at hm
      have hm_cases : m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 ∨ m = 0 := by
        by_contra hnot; simp [hnot] at hm
      rcases hm_cases with rfl | rfl | rfl
      · exact le_rfl
      · rw [hterm₁, hterm₀]
      · rw [hterm₀, MvHyperPoly.coeff_map, MvPolynomial.coeff_toMvHyperPoly, hp_coeff]
        simp only [or_true, ↓reduceIte, Finsupp.prod_zero_index, mul_one]
        change f 1 ≤ MaxTropHyper.ofVal (Real.sqrt 2)
        rw [f.map_one, ← MaxTropHyper.ofVal_zero, MaxTropHyper.ofVal_le_ofVal]
        exact Real.sqrt_nonneg 2
  rcases ((classical_kapranov_hahnSeries_complex (σ := Fin 2)).1 p ▸ ha_var) with ⟨x, hx0, hxa⟩
  exact ⟨ha_var, x, hx0, fun i ↦
    ((HahnSeries.addVal ℝ ℂ).toMaxTropHyperHom_eq_ofVal_iff).mp (congrFun hxa i)⟩

end Papers.arxiv_2108_01524
