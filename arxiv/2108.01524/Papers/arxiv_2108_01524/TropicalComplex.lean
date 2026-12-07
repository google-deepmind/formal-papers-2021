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

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Connecting Relative Algebraic Closure to the Tropical Complex Hyperfield

This module formalizes Subsection 2.5 (*Connecting RAC to `𝕋ℂ`*) of James Maxwell,
*Generalising Kapranov's theorem for tropical geometry over hyperfields* (`arXiv:2108.01524v3`,
*Journal of Algebra* 637 (2024)), proving root characterizations over `TropComplex` and
`MaxTropHyper`, establishing that the logarithmic-modulus hyperfield homomorphism
`eta : TropComplex → MaxTropHyper ℝ` is relatively algebraically closed (RAC), deducing that
`TropComplex` is algebraically closed as a hyperfield, and verifying the explicit quadratic
root-lifting example.

## Main declarations

- `Papers.arxiv_2108_01524.eval_tropComplex_eq_haddLeft_of_max_Icc`,
  `Papers.arxiv_2108_01524.mem_variety_tropComplex_iff_of_max_Icc`,
  `Papers.arxiv_2108_01524.mem_variety_tropComplex_of_max_Icc`: dominant-modulus pruning and
  root criterion for univariate polynomials over `TropComplex`.
- `Papers.arxiv_2108_01524.mem_variety_maxTropHyper_iff_exists_two_max_range`,
  `Papers.arxiv_2108_01524.mem_variety_maxTropHyper_iff_exists_two_max_natDegree`,
  `Papers.arxiv_2108_01524.mem_variety_maxTropHyper_iff_exists_two_max_support`: tropical
  twice-attained-maximum root characterizations over `MaxTropHyper G`.
- `Papers.arxiv_2108_01524.norm_lt_of_mem_preimage_eta_of_lt`: fiber formulation of strict-order
  pullback along `eta`.
- `Papers.arxiv_2108_01524.isRelAlgClosed_eta`,
  `Papers.arxiv_2108_01524.variety_map_eta_eq_image`: the homomorphism
  `eta : TropComplex → MaxTropHyper ℝ` is relatively algebraically closed.
- `Papers.arxiv_2108_01524.isHyperfieldAlgClosed_tropComplex`,
  `Papers.arxiv_2108_01524.isRelAlgClosed_ofHyperfield_tropComplex`: algebraic closure of
  `TropComplex`.
- `Papers.arxiv_2108_01524.exampleTropComplexQuad`,
  `Papers.arxiv_2108_01524.exampleTropComplexLift`,
  `Papers.arxiv_2108_01524.eval_exampleTropComplexQuad_lift`,
  `Papers.arxiv_2108_01524.example_tropComplex_quadratic_lift`: explicit quadratic root lift
  along `eta`.

All declarations in this module are proved under standard Lean axioms.

## Source correspondence

`main.tex` (`arXiv:2108.01524v3`, Subsection 2.5, lines 434–529):
- `\label{TCroots}` (Proposition 2.28): `eval_tropComplex_eq_haddLeft_of_max_Icc`,
  `mem_variety_tropComplex_iff_of_max_Icc`, `mem_variety_tropComplex_of_max_Icc`.
- `\label{prop:trop_roots}` (Proposition 2.29):
  `mem_variety_maxTropHyper_iff_exists_two_max_range`,
  `mem_variety_maxTropHyper_iff_exists_two_max_natDegree`,
  `mem_variety_maxTropHyper_iff_exists_two_max_support`.
- `\label{pullbackordering}` (Lemma 2.30): `norm_lt_of_mem_preimage_eta_of_lt` (complementing
  `norm_lt_of_eta_lt` in `Papers.arxiv_2108_01524.Defs`).
- `\label{TCRAC}` (Theorem 2.31): `isRelAlgClosed_eta` (covering both multiple positive-degree
  maximizers and the single-positive-maximizer case paired with the constant term).
- Corollary 2.32: `isHyperfieldAlgClosed_tropComplex`.
- Example 2.34: `exampleTropComplexQuad`, `exampleTropComplexLift`,
  `eval_exampleTropComplexQuad_lift`, `example_tropComplex_quadratic_lift`.

## Formalization Notes

None in Subsection 2.5.
-/

public section

namespace Papers.arxiv_2108_01524

open Hyperstructure

/-! ### Section 1: Root Criterion over `TropComplex` -/

/-- Dominant-modulus evaluation formula for a univariate polynomial `p : HyperPoly TropComplex` of
degree at most `n`: when a nonempty subset `J ⊆ Finset.Icc 1 n` attains the strict maximum modulus
`R` among all positive-degree monomials `p.coeff i * a ^ i` (`1 ≤ i ≤ n`), `p.eval a` reduces to
`haddLeft (p.coeff 0) (haddFinset J (fun j ↦ p.coeff j * a ^ j))`. -/
theorem eval_tropComplex_eq_haddLeft_of_max_Icc {p : HyperPoly TropComplex} {n : ℕ}
    (hp : p.natDegree ≤ n) {a : TropComplex} {J : Finset ℕ} {R : ℝ}
    (hJ_sub : J ⊆ Finset.Icc 1 n) (hJ_ne : J.Nonempty)
    (hJ_eq : ∀ j ∈ J, ‖(p.coeff j * a ^ j).val‖ = R)
    (h_lt : ∀ i ∈ Finset.Icc 1 n, i ∉ J → ‖(p.coeff i * a ^ i).val‖ < R) :
    p.eval a =
      haddLeft (p.coeff 0) (AddCanonicalHypergroup.haddFinset J (fun j ↦ p.coeff j * a ^ j)) := by
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  rw [HyperPoly.eval_eq_haddFinset_range a hp, hrange,
    AddCanonicalHypergroup.haddFinset_insert h0, pow_zero, mul_one,
    TropComplex.haddFinset_eq_of_lt_norm hJ_sub hJ_ne hJ_eq h_lt]

/-- Necessary and sufficient root characterization over `TropComplex` when `J ⊆ Finset.Icc 1 n`
is the nonempty set of positive-degree indices maximizing `‖(p.coeff i * a ^ i).val‖`: `a` lies in
`p.variety` if and only if `-p.coeff 0` belongs to the hypersum over `J`. -/
theorem mem_variety_tropComplex_iff_of_max_Icc {p : HyperPoly TropComplex} {n : ℕ}
    (hp : p.natDegree ≤ n) {a : TropComplex} {J : Finset ℕ} {R : ℝ}
    (hJ_sub : J ⊆ Finset.Icc 1 n) (hJ_ne : J.Nonempty)
    (hJ_eq : ∀ j ∈ J, ‖(p.coeff j * a ^ j).val‖ = R)
    (h_lt : ∀ i ∈ Finset.Icc 1 n, i ∉ J → ‖(p.coeff i * a ^ i).val‖ < R) :
    a ∈ p.variety ↔
      -p.coeff 0 ∈ AddCanonicalHypergroup.haddFinset J (fun j ↦ p.coeff j * a ^ j) := by
  rw [HyperPoly.mem_variety_iff,
    eval_tropComplex_eq_haddLeft_of_max_Icc hp hJ_sub hJ_ne hJ_eq h_lt,
    Polygroup.zero_mem_haddLeft_iff]

/-- Sufficient root criterion over `TropComplex`: if `J ⊆ Finset.Icc 1 n` is nonempty, every
`j ∈ J` satisfies `‖(p.coeff j * a ^ j).val‖ = R`, every `i ∈ Finset.Icc 1 n \ J` has strictly
smaller modulus `< R`, and `-p.coeff 0` belongs to the hypersum over `J`, then `a ∈ p.variety`. -/
theorem mem_variety_tropComplex_of_max_Icc {p : HyperPoly TropComplex} {n : ℕ}
    (hp : p.natDegree ≤ n) {a : TropComplex} {J : Finset ℕ} {R : ℝ}
    (hJ_sub : J ⊆ Finset.Icc 1 n) (hJ_ne : J.Nonempty)
    (hJ_eq : ∀ j ∈ J, ‖(p.coeff j * a ^ j).val‖ = R)
    (h_lt : ∀ i ∈ Finset.Icc 1 n, i ∉ J → ‖(p.coeff i * a ^ i).val‖ < R)
    (hc0 : -p.coeff 0 ∈ AddCanonicalHypergroup.haddFinset J (fun j ↦ p.coeff j * a ^ j)) :
    a ∈ p.variety :=
  (mem_variety_tropComplex_iff_of_max_Icc hp hJ_sub hJ_ne hJ_eq h_lt).mpr hc0

/-! ### Section 2: Tropical Root Characterizations over `MaxTropHyper G` -/

/-- Root characterization over `MaxTropHyper G` indexed by `Finset.range (n + 1)` (`1 ≤ n`,
`p.natDegree ≤ n`): `a ∈ p.variety` if and only if two distinct monomial terms in
`0, …, n` are equal and greater than or equal to all remaining monomial terms. -/
theorem mem_variety_maxTropHyper_iff_exists_two_max_range
    {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {p : HyperPoly (MaxTropHyper G)} {n : ℕ} (hn : 1 ≤ n) (hdeg : p.natDegree ≤ n)
    {a : MaxTropHyper G} :
    a ∈ p.variety ↔
      ∃ i₁ ∈ Finset.range (n + 1), ∃ i₂ ∈ Finset.range (n + 1), i₁ ≠ i₂ ∧
        p.coeff i₁ * a ^ i₁ = p.coeff i₂ * a ^ i₂ ∧
        ∀ k ∈ Finset.range (n + 1), p.coeff k * a ^ k ≤ p.coeff i₁ * a ^ i₁ := by
  rw [HyperPoly.mem_variety_iff, HyperPoly.eval_eq_haddFinset_range a hdeg,
    MaxTropHyper.zero_mem_haddFinset_iff]
  refine ⟨?_, fun htwo ↦ .inr htwo⟩
  rintro (hall | htwo)
  · have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have h1 : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    refine ⟨0, h0, 1, h1, zero_ne_one, ?_, fun k hk ↦ ?_⟩
    · rw [hall 0 h0, hall 1 h1]
    · rw [hall k hk]
      exact MaxTropHyper.zero_le _
  · exact htwo

/-- Specialization of `mem_variety_maxTropHyper_iff_exists_two_max_range` to any tropical
polynomial `p` of positive natural degree (`0 < p.natDegree`). -/
theorem mem_variety_maxTropHyper_iff_exists_two_max_natDegree
    {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {p : HyperPoly (MaxTropHyper G)} (hdeg : 0 < p.natDegree) {a : MaxTropHyper G} :
    a ∈ p.variety ↔
      ∃ i₁ ∈ Finset.range (p.natDegree + 1), ∃ i₂ ∈ Finset.range (p.natDegree + 1), i₁ ≠ i₂ ∧
        p.coeff i₁ * a ^ i₁ = p.coeff i₂ * a ^ i₂ ∧
        ∀ k ∈ Finset.range (p.natDegree + 1), p.coeff k * a ^ k ≤ p.coeff i₁ * a ^ i₁ :=
  mem_variety_maxTropHyper_iff_exists_two_max_range hdeg le_rfl

/-- Support-indexed tropical root characterization over `MaxTropHyper G`: for any nonzero
polynomial `p ≠ 0` and any nonzero element `a ≠ 0` (excluding the `a = 0` single-monomial root
case), `a ∈ p.variety` if and only if at least two distinct indices in `p.support` attain the
maximum of `p.coeff k * a ^ k`. -/
theorem mem_variety_maxTropHyper_iff_exists_two_max_support
    {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {p : HyperPoly (MaxTropHyper G)} (hp : p ≠ 0) {a : MaxTropHyper G} (ha : a ≠ 0) :
    a ∈ p.variety ↔
      ∃ i₁ ∈ p.support, ∃ i₂ ∈ p.support, i₁ ≠ i₂ ∧
        p.coeff i₁ * a ^ i₁ = p.coeff i₂ * a ^ i₂ ∧
        ∀ k ∈ p.support, p.coeff k * a ^ k ≤ p.coeff i₁ * a ^ i₁ := by
  rw [HyperPoly.mem_variety_iff, HyperPoly.eval_def, MaxTropHyper.zero_mem_haddFinset_iff]
  refine ⟨?_, fun htwo ↦ .inr htwo⟩
  rintro (hall | htwo)
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (mt HyperPoly.support_eq_empty.mp hp)
    exact absurd (hall i hi) (mul_ne_zero (HyperPoly.mem_support_iff.mp hi) (pow_ne_zero i ha))
  · exact htwo

/-! ### Section 3: RAC Property of `eta` and Algebraic Closure of `TropComplex` -/

/-- Fiberwise pullback ordering along `eta`: if `b < a` in `MaxTropHyper ℝ`, then for all
`α ∈ eta ⁻¹' {a}` and `β ∈ eta ⁻¹' {b}`, we have `‖β.val‖ < ‖α.val‖`. -/
theorem norm_lt_of_mem_preimage_eta_of_lt {a b : MaxTropHyper ℝ} (hab : b < a)
    {α β : TropComplex} (hα : α ∈ eta ⁻¹' {a}) (hβ : β ∈ eta ⁻¹' {b}) :
    ‖β.val‖ < ‖α.val‖ := by
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hα hβ
  exact norm_lt_of_eta_lt (by rwa [hβ, hα])

private lemma eta_pow (z : TropComplex) (k : ℕ) : eta (z ^ k) = eta z ^ k := by
  induction k with
  | zero => simp [eta.map_one]
  | succ k ih => rw [pow_succ, pow_succ, eta.map_mul, ih]

private lemma exists_lift_of_eta_pow_eq {c₁ c₂ : TropComplex} {r m : ℝ} {t₁ t₂ : ℕ}
    (ht : t₁ < t₂)
    (h₁ : eta c₁ * MaxTropHyper.ofVal r ^ t₁ = MaxTropHyper.ofVal m)
    (h₂ : eta c₂ * MaxTropHyper.ofVal r ^ t₂ = MaxTropHyper.ofVal m) :
    ∃ a : TropComplex, eta a = MaxTropHyper.ofVal r ∧ c₂ * a ^ t₂ = -(c₁ * a ^ t₁) := by
  have hc₁ : c₁ ≠ 0 := fun h0 ↦
    MaxTropHyper.ofVal_ne_zero m (by simpa [h0, eta.map_zero] using h₁.symm)
  have hc₂ : c₂ ≠ 0 := fun h0 ↦
    MaxTropHyper.ofVal_ne_zero m (by simpa [h0, eta.map_zero] using h₂.symm)
  have hc₂v : c₂.val ≠ 0 := mt TropComplex.val_eq_zero_iff.mp hc₂
  let b₀ : TropComplex := ⟨(Real.exp r : ℂ)⟩
  have hb₀_norm : ‖b₀.val‖ = Real.exp r := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos r).le]
  have hb₀_eta : eta b₀ = MaxTropHyper.ofVal r := eta_eq_ofVal_iff.mpr hb₀_norm
  have hn₁ : ‖c₁.val‖ * Real.exp r ^ t₁ = Real.exp m := by
    have he₁ : eta (c₁ * b₀ ^ t₁) = MaxTropHyper.ofVal m := by
      rw [eta.map_mul, eta_pow, hb₀_eta, h₁]
    simpa [TropComplex.val_mul, TropComplex.val_pow, hb₀_norm] using eta_eq_ofVal_iff.mp he₁
  have hn₂ : ‖c₂.val‖ * Real.exp r ^ t₂ = Real.exp m := by
    have he₂ : eta (c₂ * b₀ ^ t₂) = MaxTropHyper.ofVal m := by
      rw [eta.map_mul, eta_pow, hb₀_eta, h₂]
    simpa [TropComplex.val_mul, TropComplex.val_pow, hb₀_norm] using eta_eq_ofVal_iff.mp he₂
  let d : ℕ := t₂ - t₁
  have hd_pos : 0 < d := Nat.sub_pos_of_lt ht
  have ht₂_eq : t₂ = d + t₁ := (Nat.sub_add_cancel ht.le).symm
  have hc₁_norm : ‖c₁.val‖ = ‖c₂.val‖ * Real.exp r ^ d := by
    apply mul_right_cancel₀ (pow_ne_zero t₁ (Real.exp_pos r).ne')
    rw [hn₁, ← hn₂, ht₂_eq, pow_add, ← mul_assoc]
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-c₁.val / c₂.val) hd_pos
  have hw_norm : ‖w‖ = Real.exp r := by
    apply (pow_left_inj₀ (norm_nonneg w) (Real.exp_pos r).le hd_pos.ne').mp
    rw [← norm_pow, hw, norm_div, norm_neg, hc₁_norm,
      mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hc₂v)]
  refine ⟨⟨w⟩, eta_eq_ofVal_iff.mpr hw_norm, ?_⟩
  apply TropComplex.ext
  rw [TropComplex.val_mul, TropComplex.val_pow, TropComplex.val_neg, TropComplex.val_mul,
    TropComplex.val_pow, ht₂_eq, pow_add, hw, ← mul_assoc, mul_div_cancel₀ (-c₁.val) hc₂v,
    neg_mul]

/-- The logarithmic-modulus hyperfield homomorphism `eta : TropComplex → MaxTropHyper ℝ` is
relatively algebraically closed (RAC). -/
theorem isRelAlgClosed_eta : IsRelAlgClosed eta := by
  classical
  rw [isRelAlgClosed_iff]
  intro p hp b hb
  rcases MaxTropHyper.eq_zero_or_exists_ofVal b with rfl | ⟨r, rfl⟩
  · have hc0 : p.coeff 0 = 0 := by
      have h0 := HyperPoly.zero_mem_variety_iff.mp hb
      rw [HyperPoly.coeff_map] at h0
      exact eta.map_eq_zero_iff.mp h0
    exact ⟨0, HyperPoly.zero_mem_variety_iff.mpr hc0, eta_zero⟩
  · have hb_ne : MaxTropHyper.ofVal r ≠ 0 := MaxTropHyper.ofVal_ne_zero r
    have hp_map : p.map eta ≠ 0 := mt (HyperPoly.map_eq_zero_iff eta).mp hp
    obtain ⟨i₁, hi₁, i₂, hi₂, hne_i, heq_i, hmax_sup⟩ :=
      (mem_variety_maxTropHyper_iff_exists_two_max_support hp_map hb_ne).mp hb
    rw [HyperPoly.support_map] at hi₁ hi₂
    simp only [HyperPoly.support_map, HyperPoly.coeff_map] at heq_i hmax_sup
    let M : MaxTropHyper ℝ := eta (p.coeff i₁) * MaxTropHyper.ofVal r ^ i₁
    have hM_ne : M ≠ 0 :=
      mul_ne_zero (mt eta.map_eq_zero_iff.mp (HyperPoly.mem_support_iff.mp hi₁))
        (pow_ne_zero i₁ hb_ne)
    obtain ⟨m, hm⟩ := (MaxTropHyper.eq_zero_or_exists_ofVal M).resolve_left hM_ne
    have hmax_all : ∀ k : ℕ, eta (p.coeff k) * MaxTropHyper.ofVal r ^ k ≤ M := fun k ↦ by
      by_cases hk : p.coeff k = 0
      · rw [hk, eta.map_zero, zero_mul]
        exact MaxTropHyper.zero_le M
      · exact hmax_sup k (HyperPoly.mem_support_iff.mpr hk)
    let n : ℕ := p.natDegree
    let J : Finset ℕ :=
      (Finset.Icc 1 n).filter (fun j ↦ eta (p.coeff j) * MaxTropHyper.ofVal r ^ j = M)
    have hJ_sub : J ⊆ Finset.Icc 1 n := Finset.filter_subset _ _
    have hmem_J_of_ne_zero : ∀ k ∈ p.support, k ≠ 0 →
        eta (p.coeff k) * MaxTropHyper.ofVal r ^ k = M → k ∈ J := fun k hk hk0 hkM ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hkM⟩
      exact HyperPoly.le_natDegree_of_ne_zero (HyperPoly.mem_support_iff.mp hk)
    have hJ_ne : J.Nonempty := by
      by_cases hi₁0 : i₁ = 0
      · have hi₂0 : i₂ ≠ 0 := fun h ↦ hne_i (hi₁0.trans h.symm)
        exact ⟨i₂, hmem_J_of_ne_zero i₂ hi₂ hi₂0 heq_i.symm⟩
      · exact ⟨i₁, hmem_J_of_ne_zero i₁ hi₁ hi₁0 rfl⟩
    let R : ℝ := Real.exp m
    let uM : TropComplex := ⟨(R : ℂ)⟩
    have huM_norm : ‖uM.val‖ = R := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos m).le]
    have huM_eta : eta uM = MaxTropHyper.ofVal m := eta_eq_ofVal_iff.mpr huM_norm
    have h_mod_eq : ∀ {a : TropComplex}, eta a = MaxTropHyper.ofVal r →
        ∀ j ∈ J, ‖(p.coeff j * a ^ j).val‖ = R := fun ha j hj ↦ by
      have hjM : eta (p.coeff j) * MaxTropHyper.ofVal r ^ j = MaxTropHyper.ofVal m :=
        (Finset.mem_filter.mp hj).2.trans hm
      exact eta_eq_ofVal_iff.mp (by rw [eta.map_mul, eta_pow, ha, hjM])
    have h_mod_lt : ∀ {a : TropComplex}, eta a = MaxTropHyper.ofVal r →
        ∀ i ∈ Finset.Icc 1 n, i ∉ J → ‖(p.coeff i * a ^ i).val‖ < R := fun {a} ha i hi hiJ ↦ by
      have hne_M : eta (p.coeff i) * MaxTropHyper.ofVal r ^ i ≠ M := fun h ↦
        hiJ (Finset.mem_filter.mpr ⟨hi, h⟩)
      have hlt_M : eta (p.coeff i * a ^ i) < eta uM := by
        rw [eta.map_mul, eta_pow, ha, huM_eta, ← hm]
        exact lt_of_le_of_ne (hmax_all i) hne_M
      exact huM_norm ▸ norm_lt_of_eta_lt hlt_M
    have hc0_le : ‖(-p.coeff 0).val‖ ≤ R := by
      have hle_M : eta (-p.coeff 0) ≤ eta uM := by
        rw [eta_neg, huM_eta, ← hm]
        simpa using hmax_all 0
      rcases lt_or_eq_of_le hle_M with hlt | heq
      · exact (huM_norm ▸ norm_lt_of_eta_lt hlt).le
      · exact (huM_norm ▸ norm_eq_of_eta_eq heq).le
    by_cases hcard : 2 ≤ J.card
    · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
      obtain ⟨t', t, ht', ht, htt'⟩ : ∃ t' t, t' ∈ J ∧ t ∈ J ∧ t' < t := by
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact ⟨x, y, hx, hy, hlt⟩
        · exact ⟨y, x, hy, hx, hgt⟩
      obtain ⟨a, ha_eta, hneg_pair⟩ := exists_lift_of_eta_pow_eq htt'
        ((Finset.mem_filter.mp ht').2.trans hm) ((Finset.mem_filter.mp ht).2.trans hm)
      refine ⟨a, mem_variety_tropComplex_of_max_Icc le_rfl hJ_sub hJ_ne
        (h_mod_eq ha_eta) (h_mod_lt ha_eta) ?_, ha_eta⟩
      have hball := TropComplex.haddFinset_eq_closedBall_of_neg_mem ht' ht htt'.ne hneg_pair
        (fun j hj ↦ by rw [h_mod_eq ha_eta j hj, h_mod_eq ha_eta t' ht'])
      rw [hball, Set.mem_ofPred_eq, h_mod_eq ha_eta t' ht']
      exact hc0_le
    · rcases hJ_ne with ⟨t, ht⟩
      have hJ_eq_sing : J = {t} := by
        rcases Finset.card_le_one_iff_subset_singleton.mp (by omega : J.card ≤ 1) with ⟨s, hs⟩
        have hst : t = s := Finset.mem_singleton.mp (hs ht)
        subst hst
        exact Finset.Subset.antisymm hs (Finset.singleton_subset_iff.mpr ht)
      have ht_pos : 0 < t := by
        have ht_icc := hJ_sub ht
        rw [Finset.mem_Icc] at ht_icc
        omega
      have hc0_M : eta (p.coeff 0) * MaxTropHyper.ofVal r ^ 0 = MaxTropHyper.ofVal m := by
        by_cases hi₁0 : i₁ = 0
        · subst hi₁0
          exact hm
        · have hi₁t : i₁ = t :=
            Finset.mem_singleton.mp (hJ_eq_sing ▸ hmem_J_of_ne_zero i₁ hi₁ hi₁0 rfl)
          by_cases hi₂0 : i₂ = 0
          · subst hi₂0
            exact heq_i.symm.trans hm
          · have hi₂t : i₂ = t :=
              Finset.mem_singleton.mp (hJ_eq_sing ▸ hmem_J_of_ne_zero i₂ hi₂ hi₂0 heq_i.symm)
            exact absurd (hi₁t.trans hi₂t.symm) hne_i
      obtain ⟨a, ha_eta, hneg_zero⟩ :=
        exists_lift_of_eta_pow_eq ht_pos hc0_M ((Finset.mem_filter.mp ht).2.trans hm)
      refine ⟨a, mem_variety_tropComplex_of_max_Icc le_rfl hJ_sub ⟨t, ht⟩
        (h_mod_eq ha_eta) (h_mod_lt ha_eta) ?_, ha_eta⟩
      rw [hJ_eq_sing, AddCanonicalHypergroup.haddFinset_singleton, Set.mem_singleton_iff,
        hneg_zero, pow_zero, mul_one]

/-- Univariate variety pushforward identity along `eta`: for every nonzero polynomial
`p : HyperPoly TropComplex`, `(p.map eta).variety = eta '' p.variety`. -/
theorem variety_map_eta_eq_image {p : HyperPoly TropComplex} (hp : p ≠ 0) :
    (p.map eta).variety = eta '' p.variety :=
  isRelAlgClosed_eta.variety_map_eq_image hp

/-- Viro's tropical complex hyperfield `TropComplex` (`𝕋ℂ`) is algebraically closed. -/
theorem isHyperfieldAlgClosed_tropComplex : IsHyperfieldAlgClosed TropComplex := by
  rw [isHyperfieldAlgClosed_iff]
  intro p hdeg
  have hp : p ≠ 0 := fun h ↦ by simp [h] at hdeg
  obtain ⟨b, hb⟩ := isHyperfieldAlgClosed_iff.mp isHyperfieldAlgClosed_maxTropHyper_real
    (p.map eta) (by rwa [HyperPoly.natDegree_map])
  obtain ⟨a, ha, -⟩ := isRelAlgClosed_iff.mp isRelAlgClosed_eta p hp b hb
  exact ⟨a, ha⟩

/-- Equivalent Krasner-homomorphism form: `KrasnerHyper.ofHyperfield TropComplex` is RAC. -/
theorem isRelAlgClosed_ofHyperfield_tropComplex :
    IsRelAlgClosed (KrasnerHyper.ofHyperfield TropComplex) :=
  isHyperfieldAlgClosed_iff_isRelAlgClosed_ofHyperfield.mp isHyperfieldAlgClosed_tropComplex

/-! ### Section 4: Explicit Quadratic Root-Lifting Example over `TropComplex` -/

/-- The quadratic polynomial `p(X) = i ⊙ X² ⊞ ((-1 + i√3) / 2) ⊙ X ⊞ -1` over `TropComplex`. -/
noncomputable def exampleTropComplexQuad : HyperPoly TropComplex :=
  HyperPoly.ofFin ![-1, ⟨(-1 + Complex.I * Real.sqrt 3) / 2⟩, ⟨Complex.I⟩]

/-- Unfolding identity for `exampleTropComplexQuad`. -/
lemma exampleTropComplexQuad_def :
    exampleTropComplexQuad =
      HyperPoly.ofFin ![-1, ⟨(-1 + Complex.I * Real.sqrt 3) / 2⟩, ⟨Complex.I⟩] := by rfl

/-- Constant coefficient of `exampleTropComplexQuad`. -/
@[simp, grind =] theorem coeff_exampleTropComplexQuad_zero :
    exampleTropComplexQuad.coeff 0 = -1 := by
  simp [exampleTropComplexQuad_def]

/-- Linear coefficient of `exampleTropComplexQuad`. -/
@[simp, grind =] theorem coeff_exampleTropComplexQuad_one :
    exampleTropComplexQuad.coeff 1 = ⟨(-1 + Complex.I * Real.sqrt 3) / 2⟩ := by
  simp [exampleTropComplexQuad_def]

/-- Quadratic coefficient of `exampleTropComplexQuad`. -/
@[simp, grind =] theorem coeff_exampleTropComplexQuad_two :
    exampleTropComplexQuad.coeff 2 = ⟨Complex.I⟩ := by
  simp [exampleTropComplexQuad_def]

/-- The lifted root `ã = (1 - i√3) / (2i)` in `TropComplex` of `exampleTropComplexQuad` above the
tropical root `1 = MaxTropHyper.ofVal 0`. -/
noncomputable def exampleTropComplexLift : TropComplex :=
  ⟨(1 - Complex.I * Real.sqrt 3) / (2 * Complex.I)⟩

/-- Unfolding identity for `exampleTropComplexLift`. -/
lemma exampleTropComplexLift_def :
    exampleTropComplexLift = ⟨(1 - Complex.I * Real.sqrt 3) / (2 * Complex.I)⟩ := by rfl

/-- Underlying complex value of `exampleTropComplexLift`. -/
@[simp, grind =] theorem val_exampleTropComplexLift :
    exampleTropComplexLift.val = (1 - Complex.I * Real.sqrt 3) / (2 * Complex.I) := by rfl

private lemma norm_neg_one_add_I_sqrt_three_div_two :
    ‖((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 : ℂ)‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  linarith

private lemma norm_one_sub_I_sqrt_three_div_two_I :
    ‖((1 - Complex.I * (Real.sqrt 3 : ℂ)) / (2 * Complex.I) : ℂ)‖ = 1 := by
  rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  have hn : ‖(1 - Complex.I * (Real.sqrt 3 : ℂ) : ℂ)‖ = 2 := by
    apply (pow_left_inj₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2) two_ne_zero).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    linarith
  rw [hn]
  norm_num

/-- Evaluating `exampleTropComplexQuad` at `exampleTropComplexLift` yields the closed unit disk
`{z : TropComplex | ‖z.val‖ ≤ 1}`. -/
theorem eval_exampleTropComplexQuad_lift :
    exampleTropComplexQuad.eval exampleTropComplexLift = {z : TropComplex | ‖z.val‖ ≤ 1} := by
  have hdeg : exampleTropComplexQuad.natDegree ≤ 2 := by
    rw [exampleTropComplexQuad_def]
    exact natDegree_ofFin_le _
  let g : ℕ → TropComplex := fun j ↦ exampleTropComplexQuad.coeff j * exampleTropComplexLift ^ j
  have hopp : g 2 = -g 1 := by
    apply TropComplex.ext
    simp only [g, coeff_exampleTropComplexQuad_two, coeff_exampleTropComplexQuad_one,
      TropComplex.val_mul, TropComplex.val_pow, TropComplex.val_neg, val_exampleTropComplexLift]
    have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp [hI]
    ring
  have hg1 : ‖(g 1).val‖ = 1 := by
    simp only [g, coeff_exampleTropComplexQuad_one, pow_one, TropComplex.val_mul, norm_mul,
      norm_neg_one_add_I_sqrt_three_div_two, val_exampleTropComplexLift,
      norm_one_sub_I_sqrt_three_div_two_I, mul_one]
  have hmax : ∀ j ∈ Finset.range 3, ‖(g j).val‖ ≤ ‖(g 1).val‖ := by
    rintro (_ | _ | _ | j) hj
    · simp only [g, coeff_exampleTropComplexQuad_zero, pow_zero, mul_one, TropComplex.val_neg,
        TropComplex.val_one, norm_neg, norm_one, hg1, le_rfl]
    · exact le_rfl
    · rw [hopp, TropComplex.val_neg, norm_neg]
    · exfalso
      simp only [Finset.mem_range] at hj
      omega
  rw [HyperPoly.eval_eq_haddFinset_range exampleTropComplexLift hdeg,
    TropComplex.haddFinset_eq_closedBall_of_neg_mem (j₁ := 1) (j₂ := 2) (by decide) (by decide)
      (by decide) hopp hmax, hg1]

/-- Verification of the explicit quadratic root-lifting example over `TropComplex`:
1. pushing `exampleTropComplexQuad` forward along `eta` yields `X² ⊞ X ⊞ 1` over `MaxTropHyper ℝ`
   (where multiplicative `1 = MaxTropHyper.ofVal 0` is additive `0 ∈ ℝ`);
2. `1` lies in the variety of `exampleTropComplexQuad.map eta`;
3. `eta exampleTropComplexLift = 1`; and
4. `exampleTropComplexLift` lies in `exampleTropComplexQuad.variety`. -/
theorem example_tropComplex_quadratic_lift :
    exampleTropComplexQuad.map eta = HyperPoly.ofFin ![1, 1, 1] ∧
      (1 : MaxTropHyper ℝ) ∈ (exampleTropComplexQuad.map eta).variety ∧
      eta exampleTropComplexLift = 1 ∧
      exampleTropComplexLift ∈ exampleTropComplexQuad.variety := by
  have hmap : exampleTropComplexQuad.map eta = HyperPoly.ofFin ![1, 1, 1] := by
    apply HyperPoly.ext
    rintro (_ | _ | _ | k)
    · rw [HyperPoly.coeff_map, coeff_exampleTropComplexQuad_zero, eta_neg, eta.map_one]
      simp
    · rw [HyperPoly.coeff_map, coeff_exampleTropComplexQuad_one,
        show (HyperPoly.ofFin ![1, 1, 1] : HyperPoly (MaxTropHyper ℝ)).coeff 1 = 1 by simp,
        ← MaxTropHyper.ofVal_zero, eta_eq_ofVal_iff, Real.exp_zero]
      exact norm_neg_one_add_I_sqrt_three_div_two
    · rw [HyperPoly.coeff_map, coeff_exampleTropComplexQuad_two,
        show (HyperPoly.ofFin ![1, 1, 1] : HyperPoly (MaxTropHyper ℝ)).coeff 2 = 1 by simp,
        ← MaxTropHyper.ofVal_zero, eta_eq_ofVal_iff, Real.exp_zero, Complex.norm_I]
    · rw [HyperPoly.coeff_map,
        show exampleTropComplexQuad.coeff (k + 3) = 0 by
          simp [exampleTropComplexQuad_def, show ¬ k + 3 < 3 by omega],
        show (HyperPoly.ofFin ![1, 1, 1] : HyperPoly (MaxTropHyper ℝ)).coeff (k + 3) = 0 by
          simp [show ¬ k + 3 < 3 by omega],
        eta_zero]
  have h1_var : (1 : MaxTropHyper ℝ) ∈ (exampleTropComplexQuad.map eta).variety := by
    rw [hmap, HyperPoly.mem_variety_iff, eval_ofFin_three, one_mul, one_pow, one_mul,
      MaxTropHyper.hadd_self, mem_haddLeft_iff]
    exact ⟨1, Set.mem_ofPred_eq.mpr le_rfl,
      by rw [MaxTropHyper.hadd_self, Set.mem_ofPred_eq]; exact MaxTropHyper.zero_le 1⟩
  have heta_lift : eta exampleTropComplexLift = 1 := by
    rw [← MaxTropHyper.ofVal_zero, eta_eq_ofVal_iff, val_exampleTropComplexLift, Real.exp_zero]
    exact norm_one_sub_I_sqrt_three_div_two_I
  have hvar_lift : exampleTropComplexLift ∈ exampleTropComplexQuad.variety := by
    rw [HyperPoly.mem_variety_iff, eval_exampleTropComplexQuad_lift, Set.mem_ofPred_eq,
      TropComplex.val_zero, norm_zero]
    exact zero_le_one
  exact ⟨hmap, h1_var, heta_lift, hvar_lift⟩

end Papers.arxiv_2108_01524
