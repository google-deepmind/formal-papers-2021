module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander J. Sutherland, "G.N. Chebotarev's
   "On the Problem of Resolvents"", arXiv:2107.01006 (v2), https://arxiv.org/abs/2107.01006.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01006.Defs

import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Lagrange

/-!
# Normalized Resolvent Form and Low-Degree Solvability

Formalizes Chebotarev's unnumbered Proposition (`main.tex:252–270`)
reducing any $s$-parameter resolvent to $y^n + C_{n-s} y^s + \cdots + C_{n-1} y + 1 = 0$,
`1`-parameter radical solvability for degree $\le 4$ (`main.tex:274–382`), `15`-parameter
solvability for degree $\le 16$, and counterexamples for `main.tex:252–270`
(`README.md#formalization-notes`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2107_01006

open Polynomial

private lemma exists_root_equiv {M : Type*} [Field M] {p : M[X]} (hp_mon : p.Monic)
    (hp_sep : p.Separable) (hp_spl : p.Splits) {n : ℕ} (hp_deg : p.natDegree = n) :
    ∃ r : Fin n → M, Function.Injective r ∧ (∀ i, r i ∈ p.roots) ∧
      p = ∏ i : Fin n, (X - C (r i)) := by
  classical
  have hnodup : p.roots.Nodup := nodup_roots hp_sep
  have hcard : p.roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hp_spl.natDegree_eq_card_roots, hp_deg]
  let e : Fin n ≃ p.roots.toFinset := (Finset.equivFinOfCardEq hcard).symm
  refine ⟨fun i ↦ (e i : M), Subtype.val_injective.comp e.injective,
    fun i ↦ Multiset.mem_toFinset.mp (e i).2, ?_⟩
  conv_lhs => rw [hp_spl.eq_prod_roots_of_monic hp_mon, (Multiset.dedup_eq_self.mpr hnodup).symm]
  change (∏ a ∈ p.roots.toFinset, (X - C a)) = ∏ i : Fin n, (X - C (e i : M))
  rw [← Finset.prod_attach p.roots.toFinset]; exact Fintype.prod_equiv e.symm _ _ fun _ ↦ by simp

/-- Given a monic separable polynomial `f : M[X]` of degree `n ≥ 1` splitting in `M` and an
injective tuple `s : Fin n → M`, Lagrange interpolation yields a Tschirnhaus-admissible
polynomial `T : M[X]` of degree `< n` whose Tschirnhaus transform has roots `s i`. -/
theorem tschirnhaus_eq_prod_of_splits {M : Type*} [Field M] {n : ℕ} (hn : 1 ≤ n)
    {f : M[X]} (hf : f.Monic) (hsep : f.Separable) (hdeg : f.natDegree = n)
    (hs : f.Splits) {s : Fin n → M} (hs_inj : Function.Injective s) :
    ∃ T : M[X], T.natDegree < n ∧ TschirnhausAdmissible f T ∧
      f.tschirnhausPolynomial T = ∏ i : Fin n, (X - C (s i)) := by
  classical
  obtain ⟨r, hr_inj, -, hf_prod⟩ := exists_root_equiv hf hsep hs hdeg
  let T : M[X] := Lagrange.interpolate Finset.univ r s
  have hT_natDeg : T.natDegree < n := by
    by_cases hT0 : T = 0; · rw [hT0, natDegree_zero]; omega
    exact (natDegree_lt_iff_degree_lt hT0).mpr (by
      simpa only [T, Finset.card_univ, Fintype.card_fin] using (Lagrange.degree_interpolate_lt
        (s := (Finset.univ : Finset (Fin n))) (v := r) s hr_inj.injOn))
  have hT_eval : ∀ i : Fin n, T.eval (r i) = s i := fun i ↦
    Lagrange.eval_interpolate_at_node s hr_inj.injOn (Finset.mem_univ i)
  have hne_prod : (∏ i : Fin n, (X - C (r i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero _
  have hrange : ∀ a ∈ f.roots, ∃ i : Fin n, r i = a := fun a ha ↦ by
    have hmem : a ∈ (∏ i : Fin n, (X - C (r i))).roots := hf_prod ▸ ha
    rw [roots_prod _ _ hne_prod, Multiset.mem_bind] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    exact ⟨i, (Multiset.mem_singleton.mp (roots_X_sub_C (r i) ▸ hi)).symm⟩
  have hT_adm : TschirnhausAdmissible f T := by
    rw [tschirnhausAdmissible_iff_injOn (L := M) (by simpa using hs)]
    intro a ha b hb hab
    obtain ⟨i, hi⟩ := hrange a (by simpa [rootSet_def, aroots_def] using ha)
    obtain ⟨j, hj⟩ := hrange b (by simpa [rootSet_def, aroots_def] using hb)
    have hij : i = j := hs_inj (by rw [← hT_eval i, ← hT_eval j, hi, hj]; simpa using hab)
    rw [← hi, ← hj, hij]
  have hprod : f.tschirnhausPolynomial T = ∏ i : Fin n, (X - C (s i)) := by
    conv_lhs => rw [hf_prod]
    rw [tschirnhausPolynomial_eq_prod_roots
      (monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _) (hf_prod ▸ hs),
      roots_prod (fun i : Fin n ↦ X - C (r i)) Finset.univ hne_prod]
    simp only [roots_X_sub_C, Multiset.bind_singleton, Finset.prod]
    congr 1; ext i; simp [hT_eval]
  exact ⟨T, hT_natDeg, hT_adm, hprod⟩

/-- Every monic separable polynomial over `M` that splits completely in `M` admits a `0`-parameter
resolvent (`CharZero k`). -/
theorem admitsParamResolvent_of_splits {k Ω : Type*} [Field k] [CharZero k]
    [Field Ω] [Algebra k Ω] {M : IntermediateField k Ω} {f : M[X]}
    (hf : f.Monic) (hsep : f.Separable) (hs : f.Splits) :
    AdmitsParamResolvent k 0 M f := by
  by_cases hdeg : f.natDegree ≤ 1
  · exact admitsParamResolvent_of_natDegree_le_one hf hsep hdeg
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  obtain ⟨T, -, hT_adm, hprod⟩ := tschirnhaus_eq_prod_of_splits (by omega) hf hsep rfl hs
    fun _ _ h ↦ Fin.ext (Nat.cast_injective h)
  let pk : k[X] := ∏ i : Fin f.natDegree, (X - C ((i : ℕ) : k))
  have hmap : f.tschirnhausPolynomial T = pk.map (algebraMap k M) := by
    rw [hprod, Polynomial.map_prod]; exact Finset.prod_congr rfl fun i _ ↦ by simp
  refine AdmitsParamResolvent.base hf hsep ?_
  rw [hasDirectParamResolvent_def]; refine Or.inr ⟨T, Fin.elim0, hT_adm, fun i ↦ ?_⟩
  rw [hmap, coeff_map]; change algebraMap M Ω (algebraMap k M (pk.coeff i)) ∈ _
  rw [← IsScalarTower.algebraMap_apply k M Ω]; exact IntermediateField.algebraMap_mem _ _

private lemma tschirnhausPolynomial_X_add_C {K : Type*} [Field K] {f : K[X]} (hf : f.Monic)
    (c : K) : f.tschirnhausPolynomial (X + C c) = f.comp (X - C c) := by
  let ι : K →+* f.SplittingField := algebraMap K _
  refine map_injective ι ι.injective ?_
  rw [map_tschirnhausPolynomial hf, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C]
  have hs : (f.map ι).Splits := SplittingField.splits f
  rw [tschirnhausPolynomial_eq_prod_roots (hf.map ι) hs]
  conv_rhs => rw [hs.eq_prod_roots_of_monic (hf.map ι), multiset_prod_comp]
  simp only [Multiset.map_map, Function.comp_def, sub_comp, X_comp, C_comp, eval_add, eval_X,
    eval_C]
  congr 1; exact Multiset.map_congr rfl fun r _ ↦ by rw [C_add]; ring

private lemma tschirnhausAdmissible_X_add_C {K : Type*} [Field K] (f : K[X]) (c : K) :
    TschirnhausAdmissible f (X + C c) :=
  (tschirnhausAdmissible_iff_injOn (SplittingField.splits f)).mpr
    fun _ _ _ _ hab ↦ by simpa using hab

private lemma separable_comp_X_sub_C {K : Type*} [Field K] {f : K[X]} (hf : f.Separable)
    (c : K) : (f.comp (X - C c)).Separable := by
  obtain ⟨u, v, huv⟩ := hf; refine ⟨u.comp (X - C c), v.comp (X - C c), ?_⟩
  rw [derivative_comp, derivative_X_sub_C, one_mul]
  simpa [add_comp, mul_comp, one_comp] using congrArg (fun p : K[X] ↦ p.comp (X - C c)) huv

private lemma tschirnhausPolynomial_comp {K : Type*} [Field K] {f : K[X]} (hf : f.Monic)
    (T τ : K[X]) :
    f.tschirnhausPolynomial (τ.comp T) = (f.tschirnhausPolynomial T).tschirnhausPolynomial τ := by
  let ι : K →+* f.SplittingField := algebraMap K _
  refine map_injective ι ι.injective ?_
  have hs : (f.map ι).Splits := SplittingField.splits f
  rw [map_tschirnhausPolynomial hf, map_tschirnhausPolynomial (monic_tschirnhausPolynomial hf T),
    map_tschirnhausPolynomial hf, Polynomial.map_comp,
    tschirnhausPolynomial_eq_prod_roots (hf.map ι) hs,
    tschirnhausPolynomial_eq_prod_roots (monic_tschirnhausPolynomial (hf.map ι) _)
      (map_tschirnhausPolynomial hf T ι ▸ splits_map_tschirnhausPolynomial hf hs T),
    roots_tschirnhausPolynomial hs]
  simp only [Multiset.map_map, Function.comp_def, eval_comp]

private lemma coeff_comp_X_sub_C_pred {K : Type*} [Field K] {f : K[X]} (hf : f.Monic)
    {m : ℕ} (hdeg : f.natDegree = m + 1) (c : K) :
    (f.comp (X - C c)).coeff m = f.coeff m - ((m + 1 : ℕ) : K) * c := by
  have hf_sum : f = (∑ i ∈ Finset.range m, C (f.coeff i) * X ^ i) +
      C (f.coeff m) * X ^ m + X ^ (m + 1) := by
    conv_lhs =>
      rw [f.as_sum_range_C_mul_X_pow, hdeg, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [show f.coeff (m + 1) = 1 from hdeg ▸ hf.coeff_natDegree, C_1, one_mul]
  have hcomp : f.comp (X - C c) =
      (∑ i ∈ Finset.range m, C (f.coeff i) * (X - C c) ^ i) +
        C (f.coeff m) * (X - C c) ^ m + (X - C c) ^ (m + 1) := by
    conv_lhs => rw [hf_sum]; simp [add_comp, sum_comp, mul_comp, pow_comp]
  have hlt : (∑ i ∈ Finset.range m, C (f.coeff i) * (X - C c) ^ i).coeff m = 0 := by
    rw [finsetSum_coeff]; exact Finset.sum_eq_zero fun i hi ↦ coeff_eq_zero_of_natDegree_lt
      ((natDegree_C_mul_le _ _).trans_lt
        ((natDegree_pow_le.trans (by simp)).trans_lt (Finset.mem_range.mp hi)))
  have hm_coeff : (C (f.coeff m) * (X - C c) ^ m).coeff m = f.coeff m := by
    have h1 : ((X - C c) ^ m).coeff m = 1 := by
      simpa using ((monic_X_sub_C c).pow m).coeff_natDegree
    rw [coeff_C_mul, h1, mul_one]
  have htop_coeff : ((X - C c) ^ (m + 1)).coeff m = -((m + 1 : ℕ) : K) * c := by
    rw [sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow, show m + 1 - m = 1 by omega, pow_one,
      Nat.choose_succ_self_right]; ring
  rw [hcomp, coeff_add, coeff_add, hlt, zero_add, hm_coeff, htop_coeff]; ring

private lemma depress_poly {K : Type*} [Field K] [CharZero K] {f : K[X]} (hf : f.Monic)
    (hsep : f.Separable) {m : ℕ} (hdeg : f.natDegree = m + 1) (c : K)
    (hc : c = f.coeff m / ((m + 1 : ℕ) : K)) :
    (f.comp (X - C c)).Monic ∧ (f.comp (X - C c)).natDegree = m + 1 ∧
      (f.comp (X - C c)).Separable ∧ (f.comp (X - C c)).coeff m = 0 ∧
      f = (f.comp (X - C c)).comp (X + C c) := by
  refine ⟨hf.comp (monic_X_sub_C _) (by simp), by simp [natDegree_comp, hdeg],
    separable_comp_X_sub_C hsep _, ?_, by rw [comp_assoc]; simp⟩
  rw [coeff_comp_X_sub_C_pred hf hdeg c, hc]
  have hm1 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp; ring

private lemma no_common_root_of_separable {K : Type*} [Field K] {f : K[X]}
    (hsep : f.Separable) (x : K) (hx : f.eval x = 0) (hdx : f.derivative.eval x = 0) : False := by
  obtain ⟨u, v, huv⟩ := hsep; have h := congrArg (eval x) huv; simp [hx, hdx] at h

private lemma quadratic_separable_of_disc_ne_zero {K : Type*} [Field K] {p r : K}
    (hdisc : p ^ 2 - 4 * r ≠ 0) : (X ^ 2 + C p * X + C r).Separable := by
  let Δ := 4 * r - p ^ 2; have hΔ : Δ ≠ 0 := fun h ↦ hdisc (by linear_combination -h)
  refine ⟨C (4 * Δ⁻¹), -C Δ⁻¹ * (2 * X + C p), ?_⟩
  rw [show (X ^ 2 + C p * X + C r : K[X]).derivative = 2 * X + C p by simp; norm_num,
    show C (4 * Δ⁻¹) * (X ^ 2 + C p * X + C r) + (-C Δ⁻¹ * (2 * X + C p)) * (2 * X + C p) =
      C (Δ * Δ⁻¹) by simp only [Δ, map_sub, map_mul, map_pow, map_ofNat]; ring,
    mul_inv_cancel₀ hΔ, map_one]

private lemma mem_sup_adjoin_right {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (M : IntermediateField k Ω) (β : Ω) : β ∈ M ⊔ IntermediateField.adjoin k {β} :=
  le_sup_right (a := M) (b := IntermediateField.adjoin k {β})
    (IntermediateField.subset_adjoin k {β} (Set.mem_singleton β))

private lemma adjoin_radical {k Ω : Type*} [Field k] [CharZero k] [Field Ω] [IsAlgClosed Ω]
    [Algebra k Ω] {M : IntermediateField k Ω} {f : M[X]} {d : ℕ} (hd : 1 ≤ d) {c : M}
    (hc : c ≠ 0)
    (hcont : ∀ (β : Ω), let M₁ := M ⊔ IntermediateField.adjoin k {β};
      ∀ (β₁ : M₁), (β₁ : Ω) = β → β₁ ^ d = (IntermediateField.inclusion le_sup_left) c →
        AdmitsParamResolvent k 1 M₁ (f.map (IntermediateField.inclusion le_sup_left).toRingHom)) :
    AdmitsParamResolvent k 1 M f := by
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (c : Ω) (by omega : 0 < d)
  have hdM : (d : M) ≠ 0 := by
    rw [← map_natCast (algebraMap k M)]
    exact (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (by omega))
  let M₁ := M ⊔ IntermediateField.adjoin k {β}; let β₁ : M₁ := ⟨β, mem_sup_adjoin_right M β⟩
  refine AdmitsParamResolvent.adjoin_root (monic_X_pow_sub_C c (by omega))
    (separable_X_pow_sub_C c hdM hc) (by rw [natDegree_X_pow_sub_C]; exact hd)
    (admitsParamResolvent_one_radical hd hc) β (by simp [hβ]) (hcont β β₁ rfl ?_)
  exact (algebraMap M₁ Ω).injective (by simpa [β₁, IntermediateField.coe_pow] using hβ)

private lemma adjoin_aux_root {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {s : ℕ} {M : IntermediateField k Ω} {f g : M[X]} (hg_mon : g.Monic) (hg_sep : g.Separable)
    (hg_deg : 1 ≤ g.natDegree) (hg_res : AdmitsParamResolvent k s M g)
    (hcont : ∀ (β : Ω), aeval β g = 0 →
      AdmitsParamResolvent k s (M ⊔ IntermediateField.adjoin k {β})
        (f.map (IntermediateField.inclusion le_sup_left).toRingHom)) :
    AdmitsParamResolvent k s M f := by
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective Ω (algebraMap M Ω).injective g
    (by rw [degree_eq_natDegree hg_mon.ne_zero]; exact Nat.cast_ne_zero.mpr (by omega))
  exact AdmitsParamResolvent.adjoin_root hg_mon hg_sep hg_deg hg_res β hβ (hcont β hβ)

private lemma poly_eq_quadratic {K : Type*} [CommRing K] {f : K[X]} (hf : f.Monic)
    (hdeg : f.natDegree = 2) : f = X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, hdeg]
  simp [Finset.sum_range_succ, show f.coeff 2 = 1 from hdeg ▸ hf.coeff_natDegree]; ring

private lemma poly_eq_cubic {K : Type*} [CommRing K] {f : K[X]} (hf : f.Monic)
    (hdeg : f.natDegree = 3) :
    f = X ^ 3 + C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, hdeg]
  simp [Finset.sum_range_succ, show f.coeff 3 = 1 from hdeg ▸ hf.coeff_natDegree]; ring

private lemma poly_eq_quartic {K : Type*} [CommRing K] {f : K[X]} (hf : f.Monic)
    (hdeg : f.natDegree = 4) :
    f = X ^ 4 + C (f.coeff 3) * X ^ 3 + C (f.coeff 2) * X ^ 2 +
      C (f.coeff 1) * X + C (f.coeff 0) := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, hdeg]
  simp [Finset.sum_range_succ, show f.coeff 4 = 1 from hdeg ▸ hf.coeff_natDegree]; ring

private lemma monic_and_natDegree_add {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ} {r : K[X]}
    (hr : r.degree < (X ^ n : K[X]).degree) : (X ^ n + r).Monic ∧ (X ^ n + r).natDegree = n :=
  ⟨monic_X_pow_add (by simpa [degree_X_pow] using hr),
    by rw [natDegree_add_eq_left_of_degree_lt hr, natDegree_X_pow]⟩

private lemma monic_and_natDegree_quad {K : Type*} [CommRing K] [Nontrivial K] (a b : K) :
    (X ^ 2 + C a * X + C b).Monic ∧ (X ^ 2 + C a * X + C b).natDegree = 2 := by
  rw [show X ^ 2 + C a * X + C b = X ^ 2 + (C a * X + C b) by ring]
  refine monic_and_natDegree_add ?_; rw [degree_X_pow]
  exact (degree_add_le _ _).trans_lt (max_lt
    ((degree_C_mul_X_le a).trans_lt (by decide)) (degree_C_le.trans_lt (by decide)))

private lemma splits_of_natDegree_eq_two_of_isRoot {K : Type*} [Field K] {q : K[X]}
    (hq_mon : q.Monic) (hq_deg : q.natDegree = 2) {α : K} (hα : q.IsRoot α) : q.Splits := by
  have hq_eq := poly_eq_quadratic hq_mon hq_deg
  have hroot : α ^ 2 + q.coeff 1 * α + q.coeff 0 = 0 := by
    have h0 := hα; rw [IsRoot.def, hq_eq] at h0
    simpa only [eval_add, eval_pow, eval_X, eval_mul, eval_C] using h0
  have hfac : q = (X - C α) * (X - C (-q.coeff 1 - α)) := by
    have hc0 : q.coeff 0 = -(α ^ 2 + q.coeff 1 * α) := by linear_combination hroot
    calc q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := hq_eq
      _ = X ^ 2 + C (q.coeff 1) * X + C (-(α ^ 2 + q.coeff 1 * α)) := by rw [hc0]
      _ = (X - C α) * (X - C (-q.coeff 1 - α)) := by
        simp only [C_sub, C_neg, C_add, C_mul, C_pow]; ring
  rw [hfac]; exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)

private lemma aeval_eq_zero_to_isRoot {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {M₁ M₂ : IntermediateField k Ω} {hle : M₁ ≤ M₂} {p : M₁[X]} {β : Ω} (hβ : aeval β p = 0)
    (hβ_mem : β ∈ M₂) :
    (p.map (IntermediateField.inclusion hle).toRingHom).IsRoot ⟨β, hβ_mem⟩ := by
  rw [IsRoot.def]; exact (algebraMap M₂ Ω).injective (by
    rw [eval_map, hom_eval₂, map_zero]; exact hβ)

/-- Every monic separable quadratic polynomial over `M` admits a `1`-parameter resolvent
(`CharZero k`, `[IsAlgClosed Ω]`). -/
theorem admitsParamResolvent_one_of_natDegree_eq_two {k Ω : Type*} [Field k] [CharZero k]
    [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {M : IntermediateField k Ω} {f : M[X]}
    (hf : f.Monic) (hsep : f.Separable) (hdeg : f.natDegree = 2) :
    AdmitsParamResolvent k 1 M f := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  let b := f.coeff 1; let c := f.coeff 0; have hf_eq := poly_eq_quadratic hf hdeg
  have hd : b ^ 2 - 4 * c ≠ 0 := fun hd0 ↦ no_common_root_of_separable hsep (-b / 2)
    (by rw [hf_eq]; simp [b]; field_simp; linear_combination -hd0)
    (by rw [show f.derivative = 2 * X + C b by rw [hf_eq]; simp [b]; norm_num]; simp; ring)
  refine adjoin_radical (by decide : 1 ≤ 2) hd fun β β₁ _ hβ₁ ↦ ?_
  let M₁ := M ⊔ IntermediateField.adjoin k {β}
  let ι : M →+* M₁ := (IntermediateField.inclusion le_sup_left).toRingHom
  have hroot : (f.map ι).IsRoot ((-ι b + β₁) / 2) := by
    have hβ₁' : β₁ ^ 2 = ι b ^ 2 - 4 * ι c := by
      have h1 : β₁ ^ 2 = ι (b ^ 2 - 4 * c) := hβ₁
      simpa only [map_sub, map_pow, map_mul, map_ofNat] using h1
    rw [IsRoot.def, hf_eq]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_C, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    field_simp; linear_combination hβ₁'
  exact (admitsParamResolvent_of_splits (hf.map ι) hsep.map (splits_of_natDegree_eq_two_of_isRoot
    (hf.map ι) (by rw [hf.natDegree_map, hdeg]) hroot)).mono (Nat.zero_le 1)

/-- Every monic separable cubic polynomial over `M` admits a `1`-parameter resolvent via Cardano's
radical tower (`CharZero k`, `[IsAlgClosed Ω]`). -/
theorem admitsParamResolvent_one_of_natDegree_eq_three {k Ω : Type*} [Field k] [CharZero k]
    [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {M : IntermediateField k Ω} {f : M[X]}
    (hf : f.Monic) (hsep : f.Separable) (hdeg : f.natDegree = 3) :
    AdmitsParamResolvent k 1 M f := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  let shift : M := f.coeff 2 / 3; let f_dep : M[X] := f.comp (X - C shift)
  obtain ⟨hf_dep_mon, hf_dep_deg, hf_dep_sep, hf_dep_c2, hf_from_dep⟩ :=
    depress_poly hf hsep (m := 2) hdeg shift rfl
  let p := f_dep.coeff 1; let q := f_dep.coeff 0
  have hf_dep_eq : f_dep = X ^ 3 + C p * X + C q := by
    simpa [hf_dep_c2] using poly_eq_cubic hf_dep_mon hf_dep_deg
  have finish_from_root :
      ∀ {M_r : IntermediateField k Ω} (hle : M ≤ M_r) (y₀ : M_r),
        y₀ ^ 3 + (IntermediateField.inclusion hle) p * y₀ +
            (IntermediateField.inclusion hle) q = 0 →
          AdmitsParamResolvent k 1 M_r (f.map (IntermediateField.inclusion hle).toRingHom) := by
    intro M_r hle y₀ hy₀
    let ι : M →+* M_r := (IntermediateField.inclusion hle).toRingHom
    let f₁ : M_r[X] := f.map ι; let α₀ := y₀ - ι shift
    have hf₁_eq := poly_eq_cubic (hf.map ι) (by rw [hf.natDegree_map, hdeg] : f₁.natDegree = 3)
    have hf_r_root : f₁.IsRoot α₀ := by
      rw [IsRoot.def, show f₁ = f.map ι from rfl, hf_from_dep, Polynomial.map_comp, eval_comp]
      simpa [α₀] using (show (f_dep.map ι).eval y₀ = 0 by rw [hf_dep_eq]; simpa [ι] using hy₀)
    let b₁ := f₁.coeff 2; let c₁ := f₁.coeff 1; let e₁ := f₁.coeff 0
    have hα₀_eq : α₀ ^ 3 + b₁ * α₀ ^ 2 + c₁ * α₀ + e₁ = 0 := by
      have hr : (f.map ι).eval α₀ = 0 := hf_r_root
      rw [hf₁_eq] at hr
      simpa only [b₁, c₁, e₁, f₁, eval_add, eval_pow, eval_X, eval_mul, eval_C] using hr
    let h_quad : M_r[X] := X ^ 2 + C (b₁ + α₀) * X + C (c₁ + α₀ * (b₁ + α₀))
    have hfac : f₁ = (X - C α₀) * h_quad := by
      calc f₁ = X ^ 3 + C b₁ * X ^ 2 + C c₁ * X + C e₁ := hf₁_eq
        _ = (X - C α₀) * h_quad := by
          rw [show e₁ = -(α₀ ^ 3 + b₁ * α₀ ^ 2 + c₁ * α₀) by linear_combination hα₀_eq]
          simp only [h_quad, map_neg, map_add, map_mul, map_pow]; ring
    have hq := monic_and_natDegree_quad (b₁ + α₀) (c₁ + α₀ * (b₁ + α₀))
    have hf₁_sep : f₁.Separable := hsep.map
    have hq_sep : h_quad.Separable := (hfac ▸ hf₁_sep).of_mul_right
    refine adjoin_aux_root hq.1 hq_sep (by omega)
      (admitsParamResolvent_one_of_natDegree_eq_two hq.1 hq_sep hq.2) fun γ hγ ↦ ?_
    let M₂ := M_r ⊔ IntermediateField.adjoin k {γ}
    let ι₂ : M_r →+* M₂ := (IntermediateField.inclusion le_sup_left).toRingHom
    have hq_split := splits_of_natDegree_eq_two_of_isRoot (hq.1.map ι₂)
      (by rw [hq.1.natDegree_map, hq.2]) (aeval_eq_zero_to_isRoot hγ (mem_sup_adjoin_right M_r γ))
    have hf₁_split : (f₁.map ι₂).Splits := by
      rw [hfac, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact (Splits.X_sub_C _).mul hq_split
    exact (admitsParamResolvent_of_splits ((hf.map ι).map ι₂) hsep.map.map hf₁_split).mono
      (Nat.zero_le 1)
  by_cases hp0 : p = 0
  · have hq0 : q ≠ 0 := fun hq_zero ↦ no_common_root_of_separable hf_dep_sep 0
      (by simp [f_dep, hf_dep_eq, hp0, hq_zero]) (by simp [f_dep, hf_dep_eq, hp0, hq_zero])
    refine adjoin_radical (by decide : 1 ≤ 3) (neg_ne_zero.mpr hq0) fun y y₁ _ hy₁ ↦ ?_
    refine finish_from_root le_sup_left y₁ ?_
    have hp0' : (IntermediateField.inclusion (le_sup_left :
        M ≤ M ⊔ IntermediateField.adjoin k {y})) p = 0 := by rw [hp0, map_zero]
    rw [hy₁, hp0', zero_mul, add_zero, map_neg, neg_add_cancel]
  · let Δ : M := q ^ 2 / 4 + p ^ 3 / 27
    have hΔ : Δ ≠ 0 := fun hΔ0 ↦ by
      have hrel : 27 * q ^ 2 + 4 * p ^ 3 = 0 := by
        have hΔ' : q ^ 2 / 4 + p ^ 3 / 27 = 0 := hΔ0; field_simp at hΔ'; linear_combination hΔ'
      let x₀ : M := -3 * q / (2 * p)
      refine no_common_root_of_separable hf_dep_sep x₀ ?_ ?_
      · change f_dep.eval x₀ = 0; rw [hf_dep_eq]
        simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C, x₀]
        field_simp; linear_combination -q * hrel
      · rw [show f_dep.derivative = 3 * X ^ 2 + C p by
          simp only [hf_dep_eq, derivative_add, derivative_X_pow, derivative_C_mul_X,
            derivative_C, Nat.cast_ofNat, C_ofNat]; ring]
        simp only [eval_add, eval_mul, eval_ofNat, eval_pow, eval_X, eval_C, x₀]
        field_simp; linear_combination hrel
    refine adjoin_radical (by decide : 1 ≤ 2) hΔ fun δ δ₁ _ hδ₁ ↦ ?_
    let M₁ := M ⊔ IntermediateField.adjoin k {δ}
    let ι₁ : M →+* M₁ := (IntermediateField.inclusion le_sup_left).toRingHom
    have : CharZero M₁ := charZero_of_injective_algebraMap (algebraMap k M₁).injective
    have hδ₁' : δ₁ ^ 2 = (ι₁ q) ^ 2 / 4 + (ι₁ p) ^ 3 / 27 := by
      change δ₁ ^ 2 = ι₁ Δ at hδ₁; simpa only [Δ, map_add, map_div₀, map_pow, map_ofNat] using hδ₁
    let r₁ : M₁ := -ι₁ q / 2 + δ₁
    have hr₁ : r₁ ≠ 0 := fun hr0 ↦ hp0 (ι₁.injective (by
      rw [map_zero]; refine eq_zero_of_pow_eq_zero (n := 3) ?_
      have hprod : r₁ * (-ι₁ q / 2 - δ₁) = -(ι₁ p) ^ 3 / 27 := by
        dsimp only [r₁]; field_simp; linear_combination -108 * hδ₁'
      rw [hr0, zero_mul] at hprod; linear_combination -27 * hprod.symm))
    refine adjoin_radical (by decide : 1 ≤ 3) hr₁ fun u u₂ _ hu₂ ↦ ?_
    let M₂ := M₁ ⊔ IntermediateField.adjoin k {u}
    let ι₂ : M₁ →+* M₂ := (IntermediateField.inclusion le_sup_left).toRingHom
    have : CharZero M₂ := charZero_of_injective_algebraMap (algebraMap k M₂).injective
    have hu₂' : u₂ ^ 3 = -ι₂ (ι₁ q) / 2 + ι₂ δ₁ := by
      have h1 : u₂ ^ 3 = ι₂ r₁ := hu₂
      simpa only [r₁, map_add, map_div₀, map_neg, map_ofNat] using h1
    have hu₂_ne : u₂ ≠ 0 := fun h0 ↦ hr₁ (ι₂.injective (by
      rw [map_zero]; rw [h0, zero_pow (by decide : 3 ≠ 0)] at hu₂; exact hu₂.symm))
    let y₀ : M₂ := u₂ - ι₂ (ι₁ p) / (3 * u₂)
    have hδ₂ : (ι₂ δ₁) ^ 2 = (ι₂ (ι₁ q)) ^ 2 / 4 + (ι₂ (ι₁ p)) ^ 3 / 27 := by
      simpa only [map_pow, map_add, map_div₀, map_ofNat] using congrArg ι₂ hδ₁'
    have hy₀ : y₀ ^ 3 + (IntermediateField.inclusion (le_sup_left.trans le_sup_left)) p * y₀ +
        (IntermediateField.inclusion (le_sup_left.trans le_sup_left)) q = 0 := by
      change y₀ ^ 3 + ι₂ (ι₁ p) * y₀ + ι₂ (ι₁ q) = 0; dsimp only [y₀]
      have hcub : 2 * (ι₂ (ι₁ p)) ^ 3 = 27 * u₂ ^ 3 * (ι₂ (ι₁ q) + 2 * ι₂ δ₁) := by
        have hu_mul : u₂ ^ 3 * (-ι₂ (ι₁ q) / 2 - ι₂ δ₁) = -(ι₂ (ι₁ p)) ^ 3 / 27 := by
          rw [hu₂']; field_simp; linear_combination -108 * hδ₂
        field_simp at hu_mul; linear_combination hu_mul
      have hu₂_2 : 2 * u₂ ^ 3 + ι₂ (ι₁ q) - 2 * ι₂ δ₁ = 0 := by
        field_simp at hu₂'; linear_combination hu₂'
      field_simp
      have h_mul : 2 * ((u₂ * (3 * u₂) - ι₂ (ι₁ p)) ^ 3 +
          ι₂ (ι₁ p) * (u₂ * (3 * u₂) - ι₂ (ι₁ p)) * (3 * u₂) ^ 2 +
          ι₂ (ι₁ q) * (3 * u₂) ^ 3) = 0 := by linear_combination 27 * u₂ ^ 3 * hu₂_2 - hcub
      linear_combination (mul_eq_zero.mp h_mul).resolve_left two_ne_zero
    rw [map_map]; exact finish_from_root (le_sup_left.trans le_sup_left) y₀ hy₀

private lemma admitsParamResolvent_one_of_natDegree_le_three {k Ω : Type*} [Field k] [CharZero k]
    [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {M : IntermediateField k Ω} {f : M[X]}
    (hf : f.Monic) (hsep : f.Separable) (hdeg : f.natDegree ≤ 3) : AdmitsParamResolvent k 1 M f :=
  if h1 : f.natDegree ≤ 1 then
    (admitsParamResolvent_of_natDegree_le_one hf hsep h1).mono (by omega)
  else if h2 : f.natDegree = 2 then admitsParamResolvent_one_of_natDegree_eq_two hf hsep h2
  else admitsParamResolvent_one_of_natDegree_eq_three hf hsep (by omega)

private lemma admitsParamResolvent_one_of_eq_mul_quad {k Ω : Type*} [Field k] [CharZero k]
    [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {M : IntermediateField k Ω} {f Q₁ Q₂ : M[X]}
    (hf : f.Monic) (hsep : f.Separable) (hQ₁_mon : Q₁.Monic) (hQ₁_deg : Q₁.natDegree = 2)
    (hQ₂_mon : Q₂.Monic) (hQ₂_deg : Q₂.natDegree = 2) (shift : M)
    (hfac : f = (Q₁ * Q₂).comp (X + C shift)) :
    AdmitsParamResolvent k 1 M f := by
  have hQ_sep : (Q₁ * Q₂).Separable := by
    have hcomp := separable_comp_X_sub_C hsep shift
    rw [hfac, comp_assoc] at hcomp; simpa using hcomp
  refine adjoin_aux_root hQ₁_mon hQ_sep.of_mul_left (by omega)
    (admitsParamResolvent_one_of_natDegree_eq_two hQ₁_mon hQ_sep.of_mul_left hQ₁_deg)
    fun γ₁ hγ₁ ↦ ?_
  let M₁ := M ⊔ IntermediateField.adjoin k {γ₁}
  let ι₁ : M →+* M₁ := (IntermediateField.inclusion le_sup_left).toRingHom
  have hQ₁_spl := splits_of_natDegree_eq_two_of_isRoot (hQ₁_mon.map ι₁)
    (by rw [hQ₁_mon.natDegree_map, hQ₁_deg])
    (aeval_eq_zero_to_isRoot hγ₁ (mem_sup_adjoin_right M γ₁))
  refine adjoin_aux_root (hQ₂_mon.map ι₁) hQ_sep.of_mul_right.map
    (by rw [hQ₂_mon.natDegree_map, hQ₂_deg]; decide)
    (admitsParamResolvent_one_of_natDegree_eq_two (hQ₂_mon.map ι₁) hQ_sep.of_mul_right.map
      (by rw [hQ₂_mon.natDegree_map, hQ₂_deg])) fun γ₂ hγ₂ ↦ ?_
  let M₂ := M₁ ⊔ IntermediateField.adjoin k {γ₂}
  let ι₂ : M₁ →+* M₂ := (IntermediateField.inclusion le_sup_left).toRingHom
  have hQ₂_spl := splits_of_natDegree_eq_two_of_isRoot ((hQ₂_mon.map ι₁).map ι₂)
    (by rw [(hQ₂_mon.map ι₁).natDegree_map, hQ₂_mon.natDegree_map, hQ₂_deg])
    (aeval_eq_zero_to_isRoot hγ₂ (mem_sup_adjoin_right M₁ γ₂))
  have hf_spl : ((f.map ι₁).map ι₂).Splits := by
    rw [hfac, Polynomial.map_comp, Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_add, Polynomial.map_add, Polynomial.map_X, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_C]
    exact ((hQ₁_spl.map ι₂).mul hQ₂_spl).comp_X_add_C _
  exact (admitsParamResolvent_of_splits ((hf.map ι₁).map ι₂) hsep.map.map hf_spl).mono (by omega)

private lemma ferrari_factor {K : Type*} [CommRing K] (m a b : K) :
    (X ^ 2 + C a * X + C (m + b)) * (X ^ 2 + C (-a) * X + C (m - b)) =
      X ^ 4 + C (2 * m - a ^ 2) * X ^ 2 + C (-2 * a * b) * X + C (m ^ 2 - b ^ 2) := by
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]; ring

/-- Every monic separable quartic polynomial over `M` admits a `1`-parameter resolvent via
Ferrari's cubic resolvent (`CharZero k`, `[IsAlgClosed Ω]`). -/
theorem admitsParamResolvent_one_of_natDegree_eq_four {k Ω : Type*} [Field k] [CharZero k]
    [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {M : IntermediateField k Ω} {f : M[X]}
    (hf : f.Monic) (hsep : f.Separable) (hdeg : f.natDegree = 4) :
    AdmitsParamResolvent k 1 M f := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  let shift : M := f.coeff 3 / 4; let f_dep : M[X] := f.comp (X - C shift)
  obtain ⟨hf_dep_mon, hf_dep_deg, hf_dep_sep, hf_dep_c3, hf_from_dep⟩ :=
    depress_poly hf hsep (m := 3) hdeg shift rfl
  let p := f_dep.coeff 2; let q := f_dep.coeff 1; let r := f_dep.coeff 0
  have hf_dep_eq : f_dep = X ^ 4 + C p * X ^ 2 + C q * X + C r := by
    simpa [hf_dep_c3] using poly_eq_quartic hf_dep_mon hf_dep_deg
  by_cases hq0 : q = 0
  · let h_biq : M[X] := X ^ 2 + C p * X + C r
    obtain ⟨hb_mon, hb_deg⟩ := monic_and_natDegree_quad p r
    have hdisc : p ^ 2 - 4 * r ≠ 0 := fun h0 ↦ by
      let Q₀ : M[X] := X ^ 2 + C (p / 2); have hQ₀_deg : Q₀.natDegree = 2 := by simp [Q₀]
      have hf_sq : f_dep = Q₀ ^ 2 := by
        have hc1 : 2 * C (p / 2) = C p := by
          rw [← C_ofNat, ← map_mul, mul_div_cancel₀ _ two_ne_zero]
        have hc2 : C (p / 2) ^ 2 = C r := by
          rw [← map_pow]; congr 1; field_simp; linear_combination h0
        calc f_dep = X ^ 4 + C p * X ^ 2 + C q * X + C r := hf_dep_eq
          _ = X ^ 4 + (2 * C (p / 2)) * X ^ 2 + C (p / 2) ^ 2 := by rw [hq0, hc1, hc2]; simp
          _ = Q₀ ^ 2 := by dsimp only [Q₀]; ring
      obtain ⟨u, v, huv⟩ := hf_dep_sep
      have hdvd : Q₀ ∣ 1 := by
        have huv' : u * f_dep + v * derivative f_dep = 1 := huv
        rw [← huv', hf_sq, derivative_pow, Nat.cast_ofNat, C_ofNat]
        exact dvd_add (dvd_mul_of_dvd_right (dvd_pow_self Q₀ two_ne_zero) u)
          (dvd_mul_of_dvd_right ⟨2 * Q₀.derivative, by ring⟩ v)
      exact absurd (natDegree_le_of_dvd hdvd one_ne_zero) (by simp [hQ₀_deg])
    have hb_sep : h_biq.Separable := quadratic_separable_of_disc_ne_zero hdisc
    refine adjoin_aux_root hb_mon hb_sep (by omega)
      (admitsParamResolvent_one_of_natDegree_eq_two hb_mon hb_sep hb_deg) fun α hα ↦ ?_
    let M₁ := M ⊔ IntermediateField.adjoin k {α}
    let ι₁ : M →+* M₁ := (IntermediateField.inclusion le_sup_left).toRingHom
    let α₁ : M₁ := ⟨α, mem_sup_adjoin_right M α⟩
    have hα₁ : α₁ ^ 2 + ι₁ p * α₁ + ι₁ r = 0 := by
      simpa [IsRoot.def, h_biq, α₁, ι₁] using
        aeval_eq_zero_to_isRoot (hle := le_sup_left) hα (mem_sup_adjoin_right M α)
    let Q₁ : M₁[X] := X ^ 2 + C (0 : M₁) * X + C (-α₁)
    let Q₂ : M₁[X] := X ^ 2 + C (0 : M₁) * X + C (ι₁ p + α₁)
    have hQ₁ := monic_and_natDegree_quad (0 : M₁) (-α₁)
    have hQ₂ := monic_and_natDegree_quad (0 : M₁) (ι₁ p + α₁)
    refine admitsParamResolvent_one_of_eq_mul_quad (hf.map ι₁) hsep.map hQ₁.1 hQ₁.2
      hQ₂.1 hQ₂.2 (ι₁ shift) ?_
    rw [hf_from_dep, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    congr 1; change f_dep.map ι₁ = Q₁ * Q₂; rw [hf_dep_eq, hq0]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_C, map_zero, zero_mul, add_zero, Q₁, Q₂]
    rw [show ι₁ r = -(α₁ ^ 2 + ι₁ p * α₁) by linear_combination hα₁]
    simp only [C_add, C_neg, C_mul, C_pow]; ring
  · let R : M[X] := X ^ 3 + C (-p / 2) * X ^ 2 + C (-r) * X + C (p * r / 2 - q ^ 2 / 8)
    have hR_lt : (C (-p / 2) * X ^ 2 + C (-r) * X + C (p * r / 2 - q ^ 2 / 8)).degree <
        (X ^ 3 : M[X]).degree := by
      rw [degree_X_pow]; exact (degree_add_le _ _).trans_lt (max_lt ((degree_add_le _ _).trans_lt
        (max_lt ((degree_C_mul_X_pow_le 2 _).trans_lt (by decide))
          ((degree_C_mul_X_le _).trans_lt (by decide)))) (degree_C_le.trans_lt (by decide)))
    have hR := (show R = X ^ 3 + (C (-p / 2) * X ^ 2 + C (-r) * X + C (p * r / 2 - q ^ 2 / 8)) by
      dsimp [R]; ring) ▸ monic_and_natDegree_add hR_lt
    obtain ⟨m, hm⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective Ω (algebraMap M Ω).injective
      R (by rw [degree_eq_natDegree hR.1.ne_zero, hR.2]; decide)
    have hm_int : IsIntegral M m := ⟨R, hR.1, hm⟩
    let g := minpoly M m; have hg_mon := minpoly.monic hm_int
    have hg_sep : g.Separable := (minpoly.irreducible hm_int).separable
    refine AdmitsParamResolvent.adjoin_root hg_mon hg_sep (minpoly.natDegree_pos hm_int)
      (admitsParamResolvent_one_of_natDegree_le_three hg_mon hg_sep
        ((natDegree_le_of_dvd (minpoly.dvd M m hm) hR.1.ne_zero).trans hR.2.le))
      m (minpoly.aeval M m) ?_
    let M₁ := M ⊔ IntermediateField.adjoin k {m}; let m₁ : M₁ := ⟨m, mem_sup_adjoin_right M m⟩
    let ι₁ : M →+* M₁ := (IntermediateField.inclusion le_sup_left).toRingHom
    have : CharZero M₁ := charZero_of_injective_algebraMap (algebraMap k M₁).injective
    have hm₁_root : m₁ ^ 3 + (-ι₁ p / 2) * m₁ ^ 2 + (-ι₁ r) * m₁ +
        (ι₁ p * ι₁ r / 2 - (ι₁ q) ^ 2 / 8) = 0 := by
      simpa only [R, m₁, ι₁, IsRoot.def, eval_map, eval₂_add, eval₂_sub, eval₂_neg, eval₂_mul,
        eval₂_pow, eval₂_X, eval₂_C, map_div₀, map_sub, map_neg, map_mul, map_pow,
        map_ofNat] using
        aeval_eq_zero_to_isRoot (hle := (le_sup_left : M ≤ M₁)) hm (mem_sup_adjoin_right M m)
    have hm₁_rel : (2 * m₁ - ι₁ p) * (m₁ ^ 2 - ι₁ r) = (ι₁ q) ^ 2 / 4 := by
      field_simp at hm₁_root ⊢; linear_combination (1 / 2 : M₁) * hm₁_root
    have h2mp : 2 * m₁ - ι₁ p ≠ 0 := fun h0 ↦ hq0 (ι₁.injective (by
      rw [map_zero]; refine eq_zero_of_pow_eq_zero (n := 2) ?_
      rw [h0, zero_mul] at hm₁_rel; field_simp at hm₁_rel; linear_combination -hm₁_rel))
    refine adjoin_radical (by decide : 1 ≤ 2) h2mp fun a a₂ _ ha₂ ↦ ?_
    let M₂ := M₁ ⊔ IntermediateField.adjoin k {a}
    let ι₂ : M₁ →+* M₂ := (IntermediateField.inclusion le_sup_left).toRingHom
    have : CharZero M₂ := charZero_of_injective_algebraMap (algebraMap k M₂).injective
    have ha₂' : a₂ ^ 2 = 2 * ι₂ m₁ - ι₂ (ι₁ p) := by
      have h1 : a₂ ^ 2 = ι₂ (2 * m₁ - ι₁ p) := ha₂
      simpa only [map_sub, map_mul, map_ofNat] using h1
    have ha₂_ne : a₂ ≠ 0 := fun h0 ↦ h2mp (ι₂.injective (by
      rw [map_zero]; rw [h0, zero_pow two_ne_zero] at ha₂; exact ha₂.symm))
    have h2mp₂ : 2 * ι₂ m₁ - ι₂ (ι₁ p) ≠ 0 := ha₂' ▸ pow_ne_zero 2 ha₂_ne
    let b₂ : M₂ := -ι₂ (ι₁ q) / (2 * a₂)
    let Q₁ : M₂[X] := X ^ 2 + C a₂ * X + C (ι₂ m₁ + b₂)
    let Q₂ : M₂[X] := X ^ 2 + C (-a₂) * X + C (ι₂ m₁ - b₂)
    have hQ₁ := monic_and_natDegree_quad a₂ (ι₂ m₁ + b₂)
    have hQ₂ := monic_and_natDegree_quad (-a₂) (ι₂ m₁ - b₂)
    refine admitsParamResolvent_one_of_eq_mul_quad ((hf.map ι₁).map ι₂) hsep.map.map
      hQ₁.1 hQ₁.2 hQ₂.1 hQ₂.2 (ι₂ (ι₁ shift)) ?_
    rw [hf_from_dep, Polynomial.map_comp, Polynomial.map_comp, Polynomial.map_add,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]
    congr 1; change (f_dep.map ι₁).map ι₂ = Q₁ * Q₂
    have hm₂_rel : (2 * ι₂ m₁ - ι₂ (ι₁ p)) * ((ι₂ m₁) ^ 2 - ι₂ (ι₁ r)) =
        (ι₂ (ι₁ q)) ^ 2 / 4 := by
      simpa only [map_mul, map_sub, map_pow, map_div₀, map_ofNat] using congrArg ι₂ hm₁_rel
    have hb₂_sq : (ι₂ m₁) ^ 2 - b₂ ^ 2 = ι₂ (ι₁ r) := by
      dsimp only [b₂]; field_simp; rw [ha₂']; linear_combination 4 * hm₂_rel
    rw [ferrari_factor (ι₂ m₁) a₂ b₂, show 2 * ι₂ m₁ - a₂ ^ 2 = ι₂ (ι₁ p) by rw [ha₂']; ring,
      show -2 * a₂ * b₂ = ι₂ (ι₁ q) by dsimp only [b₂]; field_simp, hb₂_sq, hf_dep_eq]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_C]

/-- Every monic separable polynomial of degree `≤ 4` over `M` admits a `1`-parameter resolvent. -/
theorem admitsParamResolvent_one_of_natDegree_le_four {k Ω : Type*} [Field k] [CharZero k]
    [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {M : IntermediateField k Ω} {f : M[X]}
    (hf : f.Monic) (hsep : f.Separable) (hdeg : f.natDegree ≤ 4) : AdmitsParamResolvent k 1 M f :=
  if h3 : f.natDegree ≤ 3 then admitsParamResolvent_one_of_natDegree_le_three hf hsep h3
  else admitsParamResolvent_one_of_natDegree_eq_four hf hsep (by omega)

/-- Any monic separable polynomial of degree `≤ 15` over `M` admits a `15`-parameter resolvent. -/
theorem admitsParamResolvent_of_natDegree_le_fifteen {k Ω : Type*} [Field k] [Field Ω]
    [Algebra k Ω] {M : IntermediateField k Ω} {g : M[X]} (hg_mon : g.Monic)
    (hg_sep : g.Separable) (hdeg : g.natDegree ≤ 15) : AdmitsParamResolvent k 15 M g := by
  refine admitsParamResolvent_of_coeff_mem_adjoin hg_mon hg_sep (fun j : Fin 15 ↦ g.coeff j)
    fun i ↦ ?_
  by_cases hi : i < 15; · exact IntermediateField.subset_adjoin k _ ⟨⟨i, hi⟩, rfl⟩
  by_cases hds : i = g.natDegree; · rw [hds, hg_mon.coeff_natDegree]; exact one_mem _
  rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact zero_mem _

/-- Every monic separable polynomial of degree at most `16` over `M` admits a `15`-parameter
resolvent (`CharZero k`), by depressing the $x^{15}$ coefficient to zero. -/
theorem admitsParamResolvent_fifteen_of_natDegree_le_sixteen {k Ω : Type*} [Field k] [CharZero k]
    [Field Ω] [Algebra k Ω] {M : IntermediateField k Ω} {g : M[X]} (hg_mon : g.Monic)
    (hg_sep : g.Separable) (hdeg : g.natDegree ≤ 16) : AdmitsParamResolvent k 15 M g := by
  by_cases h15 : g.natDegree ≤ 15
  · exact admitsParamResolvent_of_natDegree_le_fifteen hg_mon hg_sep h15
  have h16 : g.natDegree = 16 := by omega
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  let c : M := g.coeff 15 / 16; let T : M[X] := X + C c
  have hc15 : (g.tschirnhausPolynomial T).coeff 15 = 0 := by
    rw [tschirnhausPolynomial_X_add_C hg_mon c, coeff_comp_X_sub_C_pred hg_mon h16 c]
    have h16M : ((16 : ℕ) : M) ≠ 0 := Nat.cast_ne_zero.mpr (by decide); field_simp [c]; ring
  have htr_deg : (g.tschirnhausPolynomial T).natDegree = 16 :=
    (natDegree_tschirnhausPolynomial hg_mon T).trans h16
  let v : Fin 15 → M := fun j ↦ (g.tschirnhausPolynomial T).coeff (j : ℕ)
  refine AdmitsParamResolvent.base hg_mon hg_sep ?_
  rw [hasDirectParamResolvent_def]
  refine Or.inr ⟨T, v, tschirnhausAdmissible_X_add_C g c, fun i ↦ ?_⟩
  by_cases hi : i < 15; · exact IntermediateField.subset_adjoin k _ ⟨⟨i, hi⟩, rfl⟩
  by_cases hi15 : i = 15; · rw [hi15, hc15]; exact zero_mem _
  by_cases hi16 : i = 16
  · rw [hi16, ← htr_deg, (monic_tschirnhausPolynomial hg_mon T).coeff_natDegree]; exact one_mem _
  rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact zero_mem _

private lemma splits_of_map_rootSet_subset {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω]
    [Algebra k Ω] {M L : IntermediateField k Ω} {p : M[X]} {q : L[X]}
    (hmap : p.map (algebraMap M Ω) = q.map (algebraMap L Ω))
    (hsub : q.rootSet Ω ⊆ (M : Set Ω)) : p.Splits := by
  classical
  refine Splits.of_splits_algebraMap (IsAlgClosed.splits _) fun x hx ↦ ⟨⟨x, hsub ?_⟩, rfl⟩
  rw [rootSet_def, aroots_def, ← hmap]; exact Finset.mem_coe.mpr hx

/-- Chebotarev's unnumbered Proposition (`main.tex:252–270`): if `f : M[X]` admits an
`s`-parameter resolvent over `M`, then `f` admits a normalized `s`-parameter resolvent whose
direct resolvent has form $y^n + C_{n-s} y^s + \cdots + C_{n-1} y + 1 = 0$ (`CharZero k`,
`[IsAlgClosed Ω]`). -/
theorem admitsNormalizedParamResolvent_of_admitsParamResolvent {k Ω : Type*} [Field k]
    [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {s : ℕ} {M : IntermediateField k Ω}
    {f : M[X]} (h : AdmitsParamResolvent k s M f) : AdmitsNormalizedParamResolvent k s M f := by
  classical
  induction h with
  | @base M f hf hsep hdir =>
    rw [hasDirectParamResolvent_def] at hdir
    by_cases hn1 : f.natDegree ≤ 1
    · refine AdmitsNormalizedParamResolvent.base hf hsep ?_
      rw [hasNormalizedParamResolvent_def]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with h0 | h1
      · refine ⟨X, 0, tschirnhausAdmissible_X f, fun i ↦ ?_,
          fun _ _ _ ↦ by omega, fun _ ↦ by omega⟩
        rw [tschirnhausPolynomial_X, eq_one_of_monic_natDegree_zero hf h0, coeff_one]
        by_cases hi0 : i = 0 <;> simp [hi0, one_mem]
      · have hf_eq : f = X + C (f.coeff 0) := by
          simpa [show f.coeff 1 = 1 from h1 ▸ hf.coeff_natDegree] using
            eq_X_add_C_of_natDegree_le_one hn1
        have htr : f.tschirnhausPolynomial (X + C (f.coeff 0 - 1)) = X + 1 := by
          rw [tschirnhausPolynomial_X_add_C hf, hf_eq]; simp [add_comp]; ring
        refine ⟨X + C (f.coeff 0 - 1), 0, tschirnhausAdmissible_X_add_C f _, fun i ↦ ?_,
          fun _ _ _ ↦ by omega, fun _ ↦ by rw [htr]; simp⟩
        rw [htr, coeff_add, coeff_X, coeff_one]; rcases i with _ | _ | i <;> simp [one_mem]
    · rcases hdir with hle1 | ⟨T₀, v, hT₀, hcoeff⟩; · exact absurd hle1 hn1
      let n := f.natDegree; let g : M[X] := f.tschirnhausPolynomial T₀
      have hg_mon := monic_tschirnhausPolynomial hf T₀
      have hg_deg : g.natDegree = n := natDegree_tschirnhausPolynomial hf T₀
      have hg_sep : g.Separable :=
        (separable_tschirnhausPolynomial_iff hf.ne_zero T₀).mpr ⟨hsep, hT₀⟩
      let Kv : IntermediateField k Ω := IntermediateField.adjoin k (Set.range (fun j ↦ (v j : Ω)))
      have hKvM : Kv ≤ M := IntermediateField.adjoin_le_iff.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ (v j).2
      let ιvM : Kv →+* M := (IntermediateField.inclusion hKvM).toRingHom
      let g_v : Kv[X] := ∑ i ∈ Finset.range (n + 1), C ⟨(g.coeff i : Ω), hcoeff i⟩ * X ^ i
      have hgv_map : g_v.map ιvM = g := by
        ext i; rw [coeff_map]
        simp only [g_v, finsetSum_coeff, coeff_C_mul_X_pow]
        by_cases hi : i ∈ Finset.range (n + 1)
        · rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (fun hni ↦ absurd hi hni)]
          simp only [↓reduceIte]; rfl
        · have hle : ¬ i < n + 1 := by simpa using hi
          rw [Finset.sum_eq_zero fun j hj ↦ by simp [show i ≠ j from fun h ↦ hi (h ▸ hj)],
            map_zero, coeff_eq_zero_of_natDegree_lt (by rw [hg_deg]; omega)]
      have hgv_mon : g_v.Monic := monic_of_injective ιvM.injective (hgv_map.symm ▸ hg_mon)
      let P_v : Kv[X] := X ^ n + 1; let S : Set Ω := g_v.rootSet Ω ∪ P_v.rootSet Ω
      have hPv_mon : P_v.Monic :=
        monic_X_pow_add (by rw [degree_one]; exact_mod_cast (by omega : 0 < n))
      have hS_int : ∀ x ∈ S, IsIntegral Kv x := fun x hx ↦ hx.elim
        (fun h ↦ ⟨g_v, hgv_mon, by simpa [aeval_def] using (mem_rootSet'.mp h).2⟩)
        (fun h ↦ ⟨P_v, hPv_mon, by simpa [aeval_def] using (mem_rootSet'.mp h).2⟩)
      let L : IntermediateField Kv Ω := IntermediateField.adjoin Kv S
      have : Finite S := ((rootSet_finite g_v Ω).union (rootSet_finite P_v Ω)).to_subtype
      have hL_fin : FiniteDimensional Kv L := IntermediateField.finiteDimensional_adjoin hS_int
      have : CharZero Kv := charZero_of_injective_algebraMap (algebraMap k Kv).injective
      have hL_sep : Algebra.IsSeparable Kv L := Algebra.IsSeparable.of_integral Kv L
      obtain ⟨θ_L, hθ_L⟩ := Field.exists_primitive_element Kv L; let θ : Ω := (θ_L : Ω)
      have hθ_int : IsIntegral Kv θ := by
        simpa using (Algebra.IsIntegral.isIntegral (R := Kv) θ_L).map L.val
      let q : M[X] := (minpoly Kv θ).map ιvM
      have hq_mon : q.Monic := (minpoly.monic hθ_int).map ιvM
      have hq_sep : q.Separable := ((minpoly.irreducible hθ_int).separable).map
      have hq_deg : 1 ≤ q.natDegree :=
        ((minpoly.monic hθ_int).natDegree_map ιvM).symm ▸ minpoly.natDegree_pos hθ_int
      have hq_res : AdmitsParamResolvent k s M q := admitsParamResolvent_of_coeff_mem_adjoin
        hq_mon hq_sep v fun i ↦ by rw [coeff_map]; exact ((minpoly Kv θ).coeff i).2
      have hq_root : aeval θ q = 0 := by rw [aeval_def, eval₂_map]; exact minpoly.aeval Kv θ
      refine AdmitsNormalizedParamResolvent.adjoin_root hq_mon hq_sep hq_deg hq_res θ hq_root ?_
      let M_θ := M ⊔ IntermediateField.adjoin k {θ}
      let ι_θ : M →+* M_θ := (IntermediateField.inclusion le_sup_left).toRingHom
      refine AdmitsNormalizedParamResolvent.base (hf.map ι_θ) hsep.map ?_
      rw [hasNormalizedParamResolvent_def]
      have hL_eq : L = IntermediateField.adjoin Kv {θ} := by
        have hmap := congrArg (IntermediateField.map L.val) hθ_L
        rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
          IntermediateField.fieldRange_val] at hmap; exact hmap.symm
      have hS_sub : S ⊆ (M_θ : Set Ω) := fun x hx ↦ by
        have hxL : x ∈ IntermediateField.adjoin Kv {θ} :=
          hL_eq ▸ IntermediateField.subset_adjoin Kv S hx
        clear hx; induction hxL using IntermediateField.adjoin_induction with
        | mem y hy => rw [Set.mem_singleton_iff] at hy; rw [hy]; exact mem_sup_adjoin_right M θ
        | algebraMap c => exact (hKvM.trans le_sup_left) c.2
        | add _ _ _ _ ha hb => exact add_mem ha hb
        | mul _ _ _ _ ha hb => exact mul_mem ha hb
        | inv _ _ ha => exact inv_mem ha
      let f₁ : M_θ[X] := f.map ι_θ; let T₁ : M_θ[X] := T₀.map ι_θ
      let g₁ : M_θ[X] := g.map ι_θ; let P₁ : M_θ[X] := X ^ n + 1
      have hg₁_spl : g₁.Splits := splits_of_map_rootSet_subset
        (by dsimp only [g₁]; rw [← hgv_map, map_map, map_map]; congr 1)
        (Set.subset_union_left.trans hS_sub)
      obtain ⟨hP₁_mon, hP₁_deg⟩ := monic_and_natDegree_add (K := M_θ) (n := n) (r := 1)
        (by rw [degree_X_pow, degree_one]; exact_mod_cast (by omega : 0 < n))
      have : CharZero M_θ := charZero_of_injective_algebraMap (algebraMap k M_θ).injective
      have hP₁_sep : P₁.Separable := by
        rw [show P₁ = X ^ n - C (-1 : M_θ) by simp [P₁, sub_neg_eq_add]]
        exact separable_X_pow_sub_C (-1) (Nat.cast_ne_zero.mpr (by omega))
          (neg_ne_zero.mpr one_ne_zero)
      have hP₁_spl : P₁.Splits := splits_of_map_rootSet_subset
        (by simp [P₁, P_v]) (Set.subset_union_right.trans hS_sub)
      obtain ⟨s_roots, hs_inj, -, hprod_eq⟩ := exists_root_equiv hP₁_mon hP₁_sep hP₁_spl hP₁_deg
      obtain ⟨τ, -, -, hτ_prod⟩ := tschirnhaus_eq_prod_of_splits (by omega) (hg_mon.map ι_θ)
        hg_sep.map (by rw [hg_mon.natDegree_map, hg_deg]) hg₁_spl hs_inj
      let T : M_θ[X] := τ.comp T₁
      have hcomp_tr : f₁.tschirnhausPolynomial T = P₁ := by
        rw [tschirnhausPolynomial_comp (hf.map ι_θ), show f₁.tschirnhausPolynomial T₁ = g₁ from
          (map_tschirnhausPolynomial hf T₀ ι_θ).symm, hτ_prod, ← hprod_eq]
      have hT_adm : TschirnhausAdmissible f₁ T :=
        ((separable_tschirnhausPolynomial_iff (hf.map ι_θ).ne_zero T).mp (hcomp_tr ▸ hP₁_sep)).2
      refine ⟨T, 0, hT_adm, fun i ↦ ?_, fun j _ hj ↦ ?_, fun _ ↦ ?_⟩
      · rw [hcomp_tr]; simp only [P₁, coeff_add, coeff_X_pow, coeff_one]
        split_ifs <;> simp [add_mem, one_mem]
      · change j < f₁.natDegree at hj; rw [hf.natDegree_map ι_θ] at hj; rw [hcomp_tr]
        dsimp only [P₁]
        rw [coeff_add, coeff_X_pow, coeff_one, ite_eq_right (show j ≠ n by omega),
          ite_eq_right (show j ≠ 0 by omega), add_zero]
      · rw [hcomp_tr]
        dsimp only [P₁]
        rw [coeff_add, coeff_X_pow, coeff_one, ite_eq_right (show (0 : ℕ) ≠ n by omega),
          ite_eq_left rfl, zero_add]
  | adjoin_root hg_mon hg_sep hg_deg hg_res β hβ _ _ ih_f =>
    exact AdmitsNormalizedParamResolvent.adjoin_root hg_mon hg_sep hg_deg hg_res β hβ ih_f

/-- Separability is essential in Chebotarev's normalized-form reduction (`main.tex:252–270`):
the nonseparable quartic $x^3(x - 1)$ admits no transform with $C_1 = C_2 = 0$ and $C_4 = 1$. -/
theorem nonseparable_quartic_no_normalized_resolvent {K : Type*} [Field K] [CharZero K] :
    ¬ ∃ T : K[X], let g : K[X] := X ^ 3 * (X - 1)
      (g.tschirnhausPolynomial T).coeff 3 = 0 ∧ (g.tschirnhausPolynomial T).coeff 2 = 0 ∧
        (g.tschirnhausPolynomial T).coeff 0 = 1 := by
  rintro ⟨T, h3, h2, h0⟩
  let g : K[X] := X ^ 3 * (X - 1); have hg_eq : g = X ^ 3 * (X - C (1 : K)) := by simp [g]
  have hg_roots : g.roots = Multiset.replicate 3 (0 : K) + {(1 : K)} := by
    rw [hg_eq, roots_mul (mul_ne_zero (pow_ne_zero 3 X_ne_zero) (X_sub_C_ne_zero 1)),
      roots_X_pow, roots_X_sub_C, Multiset.nsmul_singleton]
  let a := T.eval 0; let b := T.eval 1
  have htr : g.tschirnhausPolynomial T = X ^ 4 - C (3 * a + b) * X ^ 3 +
      C (3 * a ^ 2 + 3 * a * b) * X ^ 2 - C (a ^ 3 + 3 * a ^ 2 * b) * X + C (a ^ 3 * b) := by
    rw [hg_eq, tschirnhausPolynomial_eq_prod_roots ((monic_X_pow 3).mul (monic_X_sub_C (1 : K)))
      ((Splits.X_pow 3).mul (Splits.X_sub_C (1 : K))), ← hg_eq, hg_roots]
    simp only [a, b, Multiset.map_add, Multiset.map_replicate, Multiset.map_singleton,
      Multiset.prod_add, Multiset.prod_replicate, Multiset.prod_singleton,
      map_add, map_mul, map_pow, map_ofNat]; ring
  rw [htr] at h3 h2 h0
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
    coeff_C] at h3 h2 h0
  norm_num at h3 h2 h0
  have ha0 : a = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp
    (by linear_combination -3 * a * h3 - h2 : 6 * a ^ 2 = 0)).resolve_left (by norm_num))
  rw [ha0, zero_pow (by decide : 3 ≠ 0), zero_mul] at h0; exact zero_ne_one h0

/-- Fixed monic degree-$(n-1)$ affine coordinates (`affineTschirnhausPoly`, `main.tex:267`) cannot
normalize $x^2 - 1$ to $y^2 + 1 = 0$ over any field with $\mathrm{char}\,K \neq 2$. -/
theorem affine_quadratic_no_normalized_resolvent {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ ∃ t₀ : K, let g : K[X] := X ^ 2 - 1; let T : K[X] := affineTschirnhausPoly (n := 2) ![t₀]
      (g.tschirnhausPolynomial T).coeff 1 = 0 ∧ (g.tschirnhausPolynomial T).coeff 0 = 1 := by
  rintro ⟨t₀, h1, h0⟩
  have htr : (X ^ 2 - 1 : K[X]).tschirnhausPolynomial (affineTschirnhausPoly (n := 2) ![t₀]) =
      X ^ 2 - C (2 * t₀) * X + C (t₀ ^ 2 - 1) := by
    rw [show (X ^ 2 - 1 : K[X]) = X ^ 2 - C (1 : K) by simp,
      show affineTschirnhausPoly (n := 2) ![t₀] = X + C t₀ by
        rw [affineTschirnhausPoly_def, tschirnhausPoly_def, Fin.sum_univ_two]; simp [add_comm],
      tschirnhausPolynomial_X_add_C (monic_X_pow_sub_C (1 : K) (by decide))]
    simp only [sub_comp, pow_comp, X_comp, one_comp, map_sub, map_one, map_mul, map_pow,
      map_ofNat]; ring
  rw [htr] at h1 h0
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C] at h1 h0
  norm_num at h1 h0
  rw [h1.resolve_left h2, zero_pow two_ne_zero, zero_sub] at h0
  exact h2 (by linear_combination -h0)

end Papers.arxiv_2107_01006

end
