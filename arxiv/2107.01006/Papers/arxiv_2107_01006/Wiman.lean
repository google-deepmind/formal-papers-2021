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

public import Papers.arxiv_2107_01006.Cones
public import Papers.arxiv_2107_01006.GenericGalois

import Mathlib.Algebra.CharP.IntermediateField
import Papers.arxiv_2107_01006.ResolventForm

/-!
# Wiman's $(m - 5)$-Parameter Resolvent Theorem and Degree-$\le 20$ Solvability

Formalizes A. Wiman's 1927 reduction of degree-$m$ equations ($m \ge 10$) to $(m - 5)$-parameter
resolvents via degree-$\le 4$ secondary resolvent towers (`main.tex:278–286`), together with
universal $15$-parameter solvability for all monic separable polynomials of degree at most $20$
(`main.tex:381`), in G. N. Chebotarev's "On the Problem of Resolvents" (`arXiv:2107.01006v2`).
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `AdmitsDegTower.to_admitsNormalizedParamResolvent`, `hasAlternatingGaloisAction_degTower`.
- `wiman_four_coeff_zero_tower`: degree-$\le 4$ tower annihilating $C_1 = C_2 = C_3 = C_4 = 0$.
- `wiman_admitsNormalizedParamResolvent_of_alternating`,
  `wiman_admitsParamResolvent_of_alternating`,
  `wiman_genericPoly_admitsNormalizedParamResolvent`.
- `admitsParamResolvent_fifteen_of_natDegree_le_twenty`: $15$-parameter solvability for
  monic separable polynomials of degree $\le 20$.
-/

public section

namespace Papers.arxiv_2107_01006

open Polynomial IntermediateField

/-- Lifts a normalized `s`-parameter resolvent across a bounded-degree tower whenever every monic
separable step of degree at most `D` admits an `s`-parameter resolvent. -/
theorem AdmitsDegTower.to_admitsNormalizedParamResolvent {k Ω : Type*} [Field k] [Field Ω]
    [Algebra k Ω] {D s : ℕ} {M M' : IntermediateField k Ω} (h : AdmitsDegTower k D M M')
    (hstep : ∀ {M₁ : IntermediateField k Ω} {g : M₁[X]},
      g.Monic → g.Separable → 1 ≤ g.natDegree → g.natDegree ≤ D →
        AdmitsParamResolvent k s M₁ g)
    {f : M[X]} (hf : AdmitsNormalizedParamResolvent k s M'
      (f.map (IntermediateField.inclusion h.le).toRingHom)) :
    AdmitsNormalizedParamResolvent k s M f := by
  induction h with
  | refl M =>
    have hid : (IntermediateField.inclusion (le_refl M)).toRingHom = RingHom.id M := rfl
    rwa [hid, Polynomial.map_id] at hf
  | @step M M' g hg_mon hg_sep hg_pos hg_le β hβ hrest ih =>
    let f₁ := f.map (IntermediateField.inclusion (le_sup_left : M ≤ M ⊔ adjoin k {β})).toRingHom
    have hmap : f.map (IntermediateField.inclusion (le_sup_left.trans hrest.le)).toRingHom =
        f₁.map (IntermediateField.inclusion hrest.le).toRingHom := by rw [Polynomial.map_map]; rfl
    exact AdmitsNormalizedParamResolvent.adjoin_root hg_mon hg_sep hg_pos
      (hstep hg_mon hg_sep hg_pos hg_le) β hβ (ih (hmap ▸ hf))

/-- If `5 ≤ f.natDegree` and `D < f.natDegree`, then `HasAlternatingGaloisAction` is preserved
across any bounded-degree extension tower `AdmitsDegTower k D M M'`. -/
theorem hasAlternatingGaloisAction_degTower {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {D : ℕ} {M M' : IntermediateField k Ω} {f : M[X]} (hf_deg : 5 ≤ f.natDegree)
    (hD : D < f.natDegree) (hf_alt : HasAlternatingGaloisAction M f)
    (h : AdmitsDegTower k D M M') :
    HasAlternatingGaloisAction M' (f.map (IntermediateField.inclusion h.le).toRingHom) := by
  induction h with
  | refl M =>
    have hid : (IntermediateField.inclusion (le_refl M)).toRingHom = RingHom.id M := rfl
    simpa [hid] using hf_alt
  | @step M M' g hg_mon _ _ hg_le β hβ hrest ih =>
    let ι₁ := (IntermediateField.inclusion (le_sup_left : M ≤ M ⊔ adjoin k {β})).toRingHom
    have hf₁_alt :=
      hasAlternatingGaloisAction_adjoin_root hf_deg hf_alt hg_mon (hg_le.trans_lt hD) hβ
    have hdeg₁ : (f.map ι₁).natDegree = f.natDegree :=
      natDegree_map_eq_of_injective ι₁.injective f
    have hmap : (f.map ι₁).map (IntermediateField.inclusion hrest.le).toRingHom =
        f.map (IntermediateField.inclusion (le_sup_left.trans hrest.le)).toRingHom := by
      rw [Polynomial.map_map]; rfl
    exact hmap ▸ ih (hdeg₁.symm ▸ hf_deg) (hdeg₁.symm ▸ hD) hf₁_alt

private lemma mem_sup_adjoin_singleton {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (M : IntermediateField k Ω) (β : Ω) : β ∈ M ⊔ IntermediateField.adjoin k {β} :=
  le_sup_right (a := M) (b := adjoin k {β}) (subset_adjoin k {β} (Set.mem_singleton β))

private lemma factor_root_monic {K : Type*} [Field K] {p : K[X]} (hp_mon : p.Monic)
    {n : ℕ} (hp_deg : p.natDegree = n + 1) {α : K} (hα : p.IsRoot α) :
    ∃ q : K[X], p = (X - C α) * q ∧ q.Monic ∧ q.natDegree = n := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hα
  have hq_mon : q.Monic := (monic_X_sub_C α).of_mul_monic_left (hq ▸ hp_mon)
  have hdeg : ((X - C α) * q).natDegree = 1 + q.natDegree := by
    rw [natDegree_mul (X_sub_C_ne_zero α) hq_mon.ne_zero, natDegree_X_sub_C]
  rw [← hq, hp_deg] at hdeg; exact ⟨q, hq, hq_mon, by omega⟩

private lemma splits_over_degTower_aux {k Ω : Type*} [Field k] [CharZero k] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] {D : ℕ} :
    ∀ n ≤ D, ∀ (M : IntermediateField k Ω) (h : M[X]), h.Monic → h.natDegree = n →
      ∃ (M' : IntermediateField k Ω) (htow : AdmitsDegTower k D M M'),
        (h.map (IntermediateField.inclusion htow.le).toRingHom).Splits := by
  intro n; induction n with
  | zero =>
    intro _ M h hh_mon hh_deg
    have hid : (IntermediateField.inclusion (le_refl M)).toRingHom = RingHom.id M := rfl
    exact ⟨M, AdmitsDegTower.refl M, by
      rw [hid, Polynomial.map_id, eq_one_of_monic_natDegree_zero hh_mon hh_deg]; exact Splits.one⟩
  | succ n ih =>
    intro hnD M h hh_mon hh_deg
    obtain ⟨β, hβ_rt⟩ := IsAlgClosed.exists_root (h.map (algebraMap M Ω)) (by
      rw [degree_map_eq_of_injective (algebraMap M Ω).injective,
        degree_eq_natDegree hh_mon.ne_zero, hh_deg]; exact Nat.cast_ne_zero.mpr (by omega))
    have hβ : aeval β h = 0 := by simpa [IsRoot, eval_map_algebraMap] using hβ_rt
    have hβint : IsIntegral M β := ⟨h, hh_mon, hβ⟩
    have htow₁ : AdmitsDegTower k D M (M ⊔ adjoin k {β}) :=
      AdmitsDegTower.step (minpoly.monic hβint) (minpoly.irreducible hβint).separable
        (minpoly.natDegree_pos hβint)
        ((natDegree_le_of_dvd (minpoly.dvd M β hβ) hh_mon.ne_zero).trans (hh_deg ▸ hnD))
        β (minpoly.aeval M β) (AdmitsDegTower.refl _)
    let M₁ := M ⊔ adjoin k {β}; let ι₁ := (IntermediateField.inclusion htow₁.le).toRingHom
    have hroot : (h.map ι₁).IsRoot ⟨β, mem_sup_adjoin_singleton M β⟩ :=
      (algebraMap M₁ Ω).injective (by rw [eval_map, hom_eval₂, map_zero]; exact hβ)
    obtain ⟨q, hq_eq, hq_mon, hq_deg⟩ :=
      factor_root_monic (hh_mon.map ι₁) (by rw [hh_mon.natDegree_map, hh_deg]) hroot
    obtain ⟨M₂, htow₂, hq_spl⟩ := ih (by omega) M₁ q hq_mon hq_deg
    refine ⟨M₂, htow₁.trans htow₂, ?_⟩
    rw [show h.map (IntermediateField.inclusion (htow₁.trans htow₂).le).toRingHom =
        (h.map ι₁).map (IntermediateField.inclusion htow₂.le).toRingHom by
      rw [Polynomial.map_map]; rfl,
      hq_eq, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact (Splits.X_sub_C _).mul hq_spl

private lemma extract_linIndep {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {U : Submodule K V} {d : ℕ} (hd : d ≤ Module.finrank K U) :
    ∃ v : Fin d → V, (∀ i, v i ∈ U) ∧ LinearIndependent K v := by
  let b := Module.finBasis K U
  exact ⟨fun i ↦ (b (Fin.castLE hd i) : V), fun i ↦ (b (Fin.castLE hd i)).2,
    (b.linearIndependent.comp (Fin.castLE hd) (Fin.castLE_injective hd)).map' U.subtype
      U.ker_subtype⟩

private lemma extract_compl_six {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {K₀ : Submodule K V} {p : V} (hp0 : p ≠ 0) (hpK : p ∈ K₀)
    (hK₀ : 7 ≤ Module.finrank K K₀) :
    ∃ v : Fin 6 → V, (∀ j, v j ∈ K₀) ∧ LinearIndependent K (Fin.cons p v : Fin 7 → V) := by
  let p₀ : K₀ := ⟨p, hpK⟩
  have hp₀ : p₀ ≠ 0 := fun h ↦ hp0 (congrArg Subtype.val h)
  obtain ⟨U₀, hcompl⟩ := Submodule.exists_isCompl (K ∙ p₀)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ p₀) U₀
  rw [hcompl.codisjoint.eq_top, hcompl.disjoint.eq_bot, finrank_top, finrank_bot, add_zero,
    finrank_span_singleton hp₀] at hsum
  obtain ⟨u, huU₀, hu_li⟩ := extract_linIndep (U := U₀) (d := 6) (by omega)
  refine ⟨fun j ↦ (u j : V), fun j ↦ (u j).2, Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_⟩
  rw [Fin.sum_univ_succ] at ha
  have hmem : a 0 • p₀ ∈ (K ∙ p₀) ⊓ U₀ := ⟨Submodule.mem_span_singleton.mpr ⟨a 0, rfl⟩, by
    rw [show a 0 • p₀ = -(∑ i : Fin 6, a i.succ • u i) from
      Subtype.ext (eq_neg_of_add_eq_zero_left ha)]
    exact U₀.neg_mem (U₀.sum_mem fun i _ ↦ U₀.smul_mem _ (huU₀ i))⟩
  rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem
  have ha0 : a 0 = 0 := (smul_eq_zero.mp hmem).resolve_right hp₀
  rw [ha0, zero_smul, zero_add] at ha
  exact Fin.cases ha0 (Fintype.linearIndependent_iff.mp (hu_li.map' K₀.subtype K₀.ker_subtype)
    (fun i ↦ a i.succ) ha)

private noncomputable def liftFunc {M M' : Type*} [Field M] [Field M'] (ι : M →+* M') {m : ℕ}
    (ψ : (Fin m → M) →ₗ[M] M) : (Fin m → M') →ₗ[M'] M' :=
  ∑ j : Fin m, ι (ψ (Pi.single j 1)) • LinearMap.proj j

private lemma liftFunc_map {M M' : Type*} [Field M] [Field M'] (ι : M →+* M') {m : ℕ}
    (ψ : (Fin m → M) →ₗ[M] M) (x : Fin m → M) : liftFunc ι ψ (fun i ↦ ι (x i)) = ι (ψ x) := by
  conv_rhs => rw [show x = ∑ j : Fin m, x j • Pi.single j 1 by
    ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum]
  simp [liftFunc, map_sum, map_mul, mul_comm]

private lemma linearIndependent_map_ringHom {M M' : Type*} [Field M] [Field M']
    (ι : M →+* M') {d m : ℕ} {u : Fin d → Fin m → M} (hu : LinearIndependent M u) :
    LinearIndependent M' (fun j i ↦ ι (u j i)) := by
  let f : (Fin d → M) →ₗ[M] (Fin m → M) := Fintype.linearCombination M u
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f <| LinearMap.ker_eq_bot'.mpr
    fun x hx ↦ funext (Fintype.linearIndependent_iff.mp hu x
      (by rwa [Fintype.linearCombination_apply] at hx))
  have hgu : ∀ j i : Fin d, (LinearMap.proj i ∘ₗ g) (u j) = if i = j then 1 else 0 := fun j i ↦ by
    have h1 : g (f (Pi.single j 1)) = Pi.single j 1 := LinearMap.congr_fun hg _
    rw [show f (Pi.single j 1) = u j by simp [f, Fintype.linearCombination_apply]] at h1
    simpa [Pi.single_apply] using congrFun h1 i
  rw [Fintype.linearIndependent_iff]; intro a ha i
  have hi := congrArg (liftFunc ι (LinearMap.proj i ∘ₗ g)) ha; rw [map_zero, map_sum] at hi
  simpa only [map_smul, smul_eq_mul, liftFunc_map, hgu, apply_ite ι, map_one, map_zero,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using hi

private lemma linearIndependent_comb {K : Type*} [Field K] {r l m : ℕ}
    {b : Fin r → Fin l → K} (hb : LinearIndependent K b)
    {v : Fin l → Fin m → K} (hv : LinearIndependent K v) :
    LinearIndependent K (fun a ↦ ∑ j : Fin l, b a j • v j) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hswap : (∑ j : Fin l, (∑ a : Fin r, c a * b a j) • v j) = 0 :=
    calc (∑ j : Fin l, (∑ a : Fin r, c a * b a j) • v j)
        = ∑ j : Fin l, ∑ a : Fin r, c a • (b a j • v j) :=
          Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_smul, smul_smul]
      _ = ∑ a : Fin r, c a • ∑ j : Fin l, b a j • v j := by
          rw [Finset.sum_comm]; simp [Finset.smul_sum]
      _ = 0 := hc
  exact Fintype.linearIndependent_iff.mp hb c <|
    funext fun j ↦ by simpa [Finset.sum_apply] using Fintype.linearIndependent_iff.mp hv _ hswap j

private lemma eval_map_vec {M₁ M₂ : Type*} [CommRing M₁] [CommRing M₂] (ι : M₁ →+* M₂)
    {m : ℕ} (P : MvPolynomial (Fin m) M₁) (z : Fin m → M₁) :
    MvPolynomial.eval (fun i ↦ ι (z i)) (P.map ι) = ι (MvPolynomial.eval z P) := by
  change MvPolynomial.eval (fun i ↦ ι (z i)) (P.map ι) = ι (MvPolynomial.eval₂ (RingHom.id _) z P)
  rw [MvPolynomial.eval_map, MvPolynomial.hom_eval₂, RingHom.comp_id]

private noncomputable def linearSubst {K : Type*} [CommRing K] {m l : ℕ}
    (v : Fin l → Fin m → K) (P : MvPolynomial (Fin m) K) : MvPolynomial (Fin l) K :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun i ↦ ∑ j : Fin l, MvPolynomial.C (v j i) * MvPolynomial.X j) P

private lemma isHomogeneous_linearSubst {K : Type*} [CommRing K] {m l d : ℕ}
    (v : Fin l → Fin m → K) {P : MvPolynomial (Fin m) K} (hP : P.IsHomogeneous d) :
    (linearSubst v P).IsHomogeneous d := by
  simpa only [linearSubst, one_mul] using hP.eval₂ _ _ (fun _ ↦ MvPolynomial.isHomogeneous_C _ _)
    (fun _ ↦ MvPolynomial.IsHomogeneous.sum _ _ _ fun _ _ ↦
      MvPolynomial.isHomogeneous_C_mul_X _ _)

private lemma eval_linearSubst {K : Type*} [CommRing K] {m l : ℕ}
    (v : Fin l → Fin m → K) (P : MvPolynomial (Fin m) K) (x : Fin l → K) :
    MvPolynomial.eval x (linearSubst v P) = MvPolynomial.eval (∑ j : Fin l, x j • v j) P := by
  let φ : MvPolynomial (Fin l) K →+* K := MvPolynomial.eval₂Hom (RingHom.id K) x
  change φ (linearSubst v P) = _; rw [linearSubst, MvPolynomial.hom_eval₂]
  rw [show φ.comp MvPolynomial.C = RingHom.id K by ext a; simp [φ],
    show (fun i ↦ φ (∑ j : Fin l, MvPolynomial.C (v j i) * MvPolynomial.X j)) =
      ∑ j : Fin l, x j • v j by ext i; simp [φ, Finset.sum_apply, mul_comm]]; rfl

private lemma map_linearSubst {K L : Type*} [CommRing K] [CommRing L] (ι : K →+* L)
    {m l : ℕ} (v : Fin l → Fin m → K) (P : MvPolynomial (Fin m) K) :
    (linearSubst v P).map ι = linearSubst (fun j i ↦ ι (v j i)) (P.map ι) := by
  have hfn : (⇑(MvPolynomial.map ι) ∘
      fun i ↦ ∑ j : Fin l, MvPolynomial.C (v j i) * MvPolynomial.X j) =
      fun i ↦ ∑ j : Fin l, MvPolynomial.C (ι (v j i)) * MvPolynomial.X j := by ext i; simp
  rw [linearSubst, MvPolynomial.map_eval₂, linearSubst, hfn, MvPolynomial.eval₂_map]

private lemma exists_zero_on_plane {k Ω : Type*} [Field k] [CharZero k] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] {M : IntermediateField k Ω} {m d : ℕ}
    (hd1 : 1 ≤ d) (hd4 : d ≤ 4) {u : Fin 2 → Fin m → M} (hu : LinearIndependent M u)
    {P : MvPolynomial (Fin m) M} (hP : P.IsHomogeneous d) :
    ∃ (M' : IntermediateField k Ω) (h : AdmitsDegTower k 4 M M') (c : Fin 2 → M'),
      (∑ j : Fin 2, c j • fun i ↦ IntermediateField.inclusion h.le (u j i)) ≠ 0 ∧
      MvPolynomial.eval (∑ j : Fin 2, c j • fun i ↦ IntermediateField.inclusion h.le (u j i))
        (P.map (IntermediateField.inclusion h.le).toRingHom) = 0 := by
  let u₃ : Fin 3 → Fin m → M := ![u 0, u 1, 0]
  obtain ⟨M', h₀, z, hz0, hz2, hzP⟩ := exists_common_zero_three_vars (k := k) (Ω := Ω) (M := M)
    (by decide : 0 < 1) (by omega : 0 < d) (MvPolynomial.isHomogeneous_X M (2 : Fin 3))
    (isHomogeneous_linearSubst u₃ hP)
  let h := h₀.mono (by omega : 1 * d ≤ 4); let ι := (IntermediateField.inclusion h.le).toRingHom
  have hz2' : z 2 = 0 := by simpa using hz2
  let c : Fin 2 → M' := ![z 0, z 1]
  have hc0 : c ≠ 0 := fun hc ↦ hz0 <| funext fun j ↦ by
    fin_cases j; exacts [congrFun hc 0, congrFun hc 1, hz2']
  have hsum_eq : (∑ j : Fin 3, z j • fun i ↦ ι (u₃ j i)) =
      ∑ j : Fin 2, c j • fun i ↦ IntermediateField.inclusion h.le (u j i) := by
    ext i; simp [Fin.sum_univ_three, Fin.sum_univ_two, u₃, c, hz2', ι]
  refine ⟨M', h, c, fun h0 ↦ hc0 (funext (Fintype.linearIndependent_iff.mp
    (linearIndependent_map_ringHom ι hu) c h0)), ?_⟩
  have hι : (IntermediateField.inclusion h₀.le).toRingHom = ι := rfl
  rwa [hι, map_linearSubst, eval_linearSubst, hsum_eq] at hzP

private lemma eval_comb_homog_one {M M' : Type*} [Field M] [Field M'] (ι : M →+* M')
    {l m : ℕ} {P : MvPolynomial (Fin m) M} (hP : P.IsHomogeneous 1)
    {u : Fin l → Fin m → M} (hu : ∀ j, MvPolynomial.eval (u j) P = 0) (c : Fin l → M') :
    MvPolynomial.eval (∑ j : Fin l, c j • fun i ↦ ι (u j i)) (P.map ι) = 0 := by
  rw [← linearMapOfHomog_apply (hP.map ι), map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [map_smul, linearMapOfHomog_apply (hP.map ι), eval_map_vec, hu j, map_zero, smul_zero]

private lemma eval_plane_homog_two {M M' : Type*} [Field M] [Field M'] (ι : M →+* M')
    {m : ℕ} {P : MvPolynomial (Fin m) M} (hP : P.IsHomogeneous 2) (u₀ u₁ : Fin m → M)
    (h0 : MvPolynomial.eval u₀ P = 0) (h1 : MvPolynomial.eval u₁ P = 0)
    (h01 : MvPolynomial.eval (u₀ + u₁) P = 0) (c : Fin 2 → M') :
    MvPolynomial.eval (c 0 • (fun i ↦ ι (u₀ i)) + c 1 • (fun i ↦ ι (u₁ i))) (P.map ι) = 0 := by
  let Q := quadraticFormOfHomog (P.map ι) (hP.map ι)
  let u₀' : Fin m → M' := fun i ↦ ι (u₀ i); let u₁' : Fin m → M' := fun i ↦ ι (u₁ i)
  have hQ0 : Q u₀' = 0 := by rw [quadraticFormOfHomog_apply, eval_map_vec, h0, map_zero]
  have hQ1 : Q u₁' = 0 := by rw [quadraticFormOfHomog_apply, eval_map_vec, h1, map_zero]
  have hpol : QuadraticMap.polar Q u₀' u₁' = 0 := by
    rw [QuadraticMap.polar, show u₀' + u₁' = fun i ↦ ι ((u₀ + u₁) i) by ext i; simp [u₀', u₁'],
      quadraticFormOfHomog_apply, eval_map_vec, h01, map_zero, hQ0, hQ1, sub_zero, sub_zero]
  rw [← quadraticFormOfHomog_apply (hP.map ι)]; change Q (c 0 • u₀' + c 1 • u₁') = 0
  rw [QuadraticMap.map_add Q, Q.map_smul, Q.map_smul, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, hQ0, hQ1, hpol]; simp

private lemma exists_comb_zero_quad_pair_cubic {k Ω : Type*} [Field k] [CharZero k] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] {M : IntermediateField k Ω} {m : ℕ}
    {v : Fin 6 → Fin m → M} (hv_li : LinearIndependent M v)
    {A B C_poly : MvPolynomial (Fin m) M} (hA : A.IsHomogeneous 2) (hB : B.IsHomogeneous 2)
    (hC : C_poly.IsHomogeneous 3) :
    ∃ (M' : IntermediateField k Ω) (h : AdmitsDegTower k 4 M M') (coeff : Fin 6 → M'),
      let ι := (IntermediateField.inclusion h.le).toRingHom
      let w := ∑ j : Fin 6, coeff j • fun i ↦ ι (v j i)
      w ≠ 0 ∧ MvPolynomial.eval w (A.map ι) = 0 ∧ MvPolynomial.eval w (B.map ι) = 0 ∧
        MvPolynomial.eval w (C_poly.map ι) = 0 := by
  obtain ⟨M₁, h₁, W, hW_rk, hWA, hWB⟩ :=
    lemma1_tower (k := k) (Ω := Ω) (M := M) (m := 6) (r := 2) (by decide)
      (isHomogeneous_linearSubst v hA) (isHomogeneous_linearSubst v hB)
  let ι₁ := (IntermediateField.inclusion h₁.le).toRingHom
  obtain ⟨b, hbW, hb_li⟩ := extract_linIndep (U := W) (d := 2) (by omega)
  let v₁ : Fin 6 → Fin m → M₁ := fun j i ↦ ι₁ (v j i)
  let u : Fin 2 → Fin m → M₁ := fun a ↦ ∑ j : Fin 6, b a j • v₁ j
  obtain ⟨M₂, h₂, d, hw0, hwC⟩ := exists_zero_on_plane (by decide : 1 ≤ 3) (by decide : 3 ≤ 4)
    (linearIndependent_comb hb_li (linearIndependent_map_ringHom ι₁ hv_li)) (hC.map ι₁)
  let ι₂ := (IntermediateField.inclusion h₂.le).toRingHom
  let h := h₁.trans h₂; let ι := (IntermediateField.inclusion h.le).toRingHom
  let coeff : Fin 6 → M₂ := fun j ↦ d 0 * ι₂ (b 0 j) + d 1 * ι₂ (b 1 j)
  have hw_eq : (∑ a : Fin 2, d a • fun i ↦ ι₂ (u a i)) =
      ∑ j : Fin 6, coeff j • fun i ↦ ι (v j i) := by
    funext i; simp only [u, v₁, coeff, Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_sum, map_mul, Finset.mul_sum]
    change _ = ∑ j : Fin 6, (d 0 * ι₂ (b 0 j) + d 1 * ι₂ (b 1 j)) * ι₂ (ι₁ (v j i))
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hw_sum2 : (∑ j : Fin 6, coeff j • fun i ↦ ι (v j i)) =
      d 0 • (fun i ↦ ι₂ (u 0 i)) + d 1 • (fun i ↦ ι₂ (u 1 i)) := by rw [← hw_eq, Fin.sum_univ_two]
  have hu01 : u 0 + u 1 = ∑ j : Fin 6, (b 0 + b 1) j • v₁ j := by
    simp [u, ← Finset.sum_add_distrib, add_smul]
  have hevA : ∀ x ∈ W, MvPolynomial.eval (∑ j : Fin 6, x j • v₁ j) (A.map ι₁) = 0 :=
    fun x hx ↦ by rw [← eval_linearSubst, ← map_linearSubst]; exact hWA x hx
  have hevB : ∀ x ∈ W, MvPolynomial.eval (∑ j : Fin 6, x j • v₁ j) (B.map ι₁) = 0 :=
    fun x hx ↦ by rw [← eval_linearSubst, ← map_linearSubst]; exact hWB x hx
  have hmap : ∀ P : MvPolynomial (Fin m) M, P.map ι = (P.map ι₁).map ι₂ :=
    fun P ↦ by rw [MvPolynomial.map_map]; rfl
  refine ⟨M₂, h, coeff, hw_eq ▸ hw0, ?_, ?_, by rw [← hw_eq, hmap]; exact hwC⟩
  · rw [hw_sum2, hmap]
    exact eval_plane_homog_two ι₂ (hA.map ι₁) (u 0) (u 1) (hevA _ (hbW 0)) (hevA _ (hbW 1))
      (by rw [hu01]; exact hevA _ (W.add_mem (hbW 0) (hbW 1))) d
  · rw [hw_sum2, hmap]
    exact eval_plane_homog_two ι₂ (hB.map ι₁) (u 0) (u 1) (hevB _ (hbW 0)) (hevB _ (hbW 1))
      (by rw [hu01]; exact hevB _ (W.add_mem (hbW 0) (hbW 1))) d

private lemma polar_quad_comb_eq_zero {M M' : Type*} [Field M] [Field M'] (ι : M →+* M')
    {l m : ℕ} {P : MvPolynomial (Fin m) M} (hP : P.IsHomogeneous 2) {p : Fin m → M}
    {v : Fin l → Fin m → M}
    (hpol : ∀ j, QuadraticMap.polar (quadraticFormOfHomog P hP) p (v j) = 0) (c : Fin l → M') :
    QuadraticMap.polar (quadraticFormOfHomog (P.map ι) (hP.map ι)) (fun i ↦ ι (p i))
      (∑ j : Fin l, c j • fun i ↦ ι (v j i)) = 0 := by
  let Q' := quadraticFormOfHomog (P.map ι) (hP.map ι); let p' : Fin m → M' := fun i ↦ ι (p i)
  change QuadraticMap.polarBilin Q' p' (∑ j : Fin l, c j • fun i ↦ ι (v j i)) = 0
  rw [map_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  suffices h0 : QuadraticMap.polar Q' p' (fun i ↦ ι (v j i)) = 0 by
    rw [map_smul]
    change c j • QuadraticMap.polar Q' p' (fun i ↦ ι (v j i)) = 0; rw [h0, smul_zero]
  have hj := hpol j; rw [QuadraticMap.polar] at hj ⊢
  rw [show p' + (fun i ↦ ι (v j i)) = fun i ↦ ι ((p + v j) i) by ext i; simp [p'],
    quadraticFormOfHomog_apply, quadraticFormOfHomog_apply, quadraticFormOfHomog_apply,
    eval_map_vec, eval_map_vec, eval_map_vec, ← map_sub, ← map_sub,
    ← quadraticFormOfHomog_apply hP, ← quadraticFormOfHomog_apply hP,
    ← quadraticFormOfHomog_apply hP, hj, map_zero]

private lemma cubicPolar_map {M₁ M₂ : Type*} [Field M₁] [Field M₂] [CharZero M₂]
    (ι : M₁ →+* M₂) {m : ℕ} {P : MvPolynomial (Fin m) M₁} (hP : P.IsHomogeneous 3)
    (p w : Fin m → M₁) :
    cubicPolarLinear (P.map ι) (fun i ↦ ι (p i)) (fun i ↦ ι (w i)) =
      ι (cubicPolarLinear P p w) ∧
    cubicPolarQuad (hP.map ι) (fun i ↦ ι (p i)) (fun i ↦ ι (w i)) =
      ι (cubicPolarQuad hP p w) := by
  have h1 := eval_smul_add_cubic hP p w 1; have hm1 := eval_smul_add_cubic hP p w (-1 : M₁)
  have h1' := eval_smul_add_cubic (hP.map ι) (fun i ↦ ι (p i)) (fun i ↦ ι (w i)) 1
  have hm1' := eval_smul_add_cubic (hP.map ι) (fun i ↦ ι (p i)) (fun i ↦ ι (w i)) (-1 : M₂)
  rw [one_smul] at h1 h1'
  rw [show (fun i ↦ ι (p i)) + (fun i ↦ ι (w i)) = fun i ↦ ι ((p + w) i) by ext; simp,
    eval_map_vec, eval_map_vec ι P p, eval_map_vec ι P w] at h1'
  rw [show (-1 : M₂) • (fun i ↦ ι (p i)) + (fun i ↦ ι (w i)) =
    fun i ↦ ι (((-1 : M₁) • p + w) i) by ext; simp,
    eval_map_vec, eval_map_vec ι P p, eval_map_vec ι P w] at hm1'
  have hL := congrArg ι h1; have hR := congrArg ι hm1
  simp only [map_add, map_mul, map_pow, map_one, map_neg, one_pow, one_mul, neg_one_mul,
    neg_one_pow_two] at hL hR h1' hm1'
  rw [show (-1 : M₂) ^ 3 = -1 by norm_num] at hR hm1'
  have e1 := hL.symm.trans h1'; have e2 := hR.symm.trans hm1'
  exact ⟨mul_left_cancel₀ two_ne_zero (by linear_combination -(e1 + e2)),
    mul_left_cancel₀ two_ne_zero (by linear_combination -(e1 - e2))⟩

private lemma eval_cubicPolarQuadPoly_map {M₁ M₂ : Type*} [Field M₁] [Field M₂] [CharZero M₂]
    (ι : M₁ →+* M₂) {m : ℕ} {P : MvPolynomial (Fin m) M₁} (hP : P.IsHomogeneous 3)
    (p : Fin m → M₁) (w : Fin m → M₂) :
    MvPolynomial.eval w ((cubicPolarQuadPoly P p).map ι) =
      cubicPolarQuad (hP.map ι) (fun i ↦ ι (p i)) w := by
  let hR := isHomogeneous_cubicPolarQuadPoly hP p
  let Q₁ := quadraticFormOfHomog ((cubicPolarQuadPoly P p).map ι) (hR.map ι)
  let Q₂ := cubicPolarQuad (hP.map ι) (fun i ↦ ι (p i))
  rw [← quadraticFormOfHomog_apply (hR.map ι)]; change Q₁ w = Q₂ w
  have hagree : ∀ x : Fin m → M₁, Q₁ (fun i ↦ ι (x i)) = Q₂ (fun i ↦ ι (x i)) := fun x ↦ by
    dsimp [Q₁, Q₂]; rw [quadraticFormOfHomog_apply, eval_map_vec, (cubicPolar_map ι hP p x).2,
      cubicPolarQuad_def, quadraticFormOfHomog_apply]
  let e : Fin m → Fin m → M₁ := fun i ↦ Pi.single i 1
  let e' : Fin m → Fin m → M₂ := fun i k ↦ ι (e i k)
  have hpol : ∀ i j, QuadraticMap.polarBilin Q₁ (e' i) (e' j) =
      QuadraticMap.polarBilin Q₂ (e' i) (e' j) := fun i j ↦ by
    change QuadraticMap.polar Q₁ (e' i) (e' j) = QuadraticMap.polar Q₂ (e' i) (e' j)
    rw [QuadraticMap.polar, QuadraticMap.polar,
      show e' i + e' j = fun k ↦ ι ((e i + e j) k) by ext; simp [e'], hagree, hagree, hagree]
  have hw : w = ∑ i : Fin m, w i • e' i := by
    ext k; simp [e', e, Finset.sum_apply, Pi.single_apply, apply_ite ι]
  have hbil : QuadraticMap.polarBilin Q₁ w w = QuadraticMap.polarBilin Q₂ w w := by
    conv_lhs => rw [hw]
    conv_rhs => rw [hw]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hpol]
  have hself : ∀ Q : QuadraticForm M₂ (Fin m → M₂), QuadraticMap.polarBilin Q w w = 2 * Q w :=
    fun Q ↦ by simp [two_smul, two_mul]
  rw [hself Q₁, hself Q₂] at hbil; exact mul_left_cancel₀ two_ne_zero hbil

private lemma eval_plane_homog_three {M M' : Type*} [Field M] [Field M'] [CharZero M']
    (ι : M →+* M') {m : ℕ} {P : MvPolynomial (Fin m) M} (hP : P.IsHomogeneous 3)
    {p w : Fin m → M} (hp : MvPolynomial.eval p P = 0) (hw : MvPolynomial.eval w P = 0)
    (hlin : cubicPolarLinear P p w = 0) (hquad : cubicPolarQuad hP p w = 0) (c : Fin 2 → M') :
    MvPolynomial.eval (c 0 • (fun i ↦ ι (p i)) + c 1 • (fun i ↦ ι (w i))) (P.map ι) = 0 := by
  let p' : Fin m → M' := fun i ↦ ι (p i); let w' : Fin m → M' := fun i ↦ ι (w i)
  have hp' : MvPolynomial.eval p' (P.map ι) = 0 := by rw [eval_map_vec, hp, map_zero]
  have hw' : MvPolynomial.eval w' (P.map ι) = 0 := by rw [eval_map_vec, hw, map_zero]
  have hlin' : cubicPolarLinear (P.map ι) p' w' = 0 := by
    rw [(cubicPolar_map ι hP p w).1, hlin, map_zero]
  have hquad' : cubicPolarQuad (hP.map ι) p' w' = 0 := by
    rw [(cubicPolar_map ι hP p w).2, hquad, map_zero]
  change MvPolynomial.eval (c 0 • p' + c 1 • w') (P.map ι) = 0
  by_cases hc1 : c 1 = 0
  · rw [hc1, zero_smul, add_zero, isHomogeneous_eval_smul (hP.map ι), hp', mul_zero]
  · rw [show c 0 • p' + c 1 • w' = c 1 • ((c 0 / c 1) • p' + w') by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hc1],
      isHomogeneous_eval_smul (hP.map ι), eval_smul_add_cubic (hP.map ι), hp', hw', hlin', hquad']
    ring

private lemma exists_common_zero_1234 {k Ω : Type*} [Field k] [CharZero k] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] {M : IntermediateField k Ω} {m : ℕ} (hm : 10 ≤ m)
    {P₁ P₂ P₃ P₄ : MvPolynomial (Fin m) M} (hP₁ : P₁.IsHomogeneous 1)
    (hP₂ : P₂.IsHomogeneous 2) (hP₃ : P₃.IsHomogeneous 3) (hP₄ : P₄.IsHomogeneous 4) :
    ∃ (M' : IntermediateField k Ω) (h : AdmitsDegTower k 4 M M') (t : Fin m → M'),
      t ≠ 0 ∧ MvPolynomial.eval t (P₁.map (IntermediateField.inclusion h.le).toRingHom) = 0 ∧
      MvPolynomial.eval t (P₂.map (IntermediateField.inclusion h.le).toRingHom) = 0 ∧
      MvPolynomial.eval t (P₃.map (IntermediateField.inclusion h.le).toRingHom) = 0 ∧
      MvPolynomial.eval t (P₄.map (IntermediateField.inclusion h.le).toRingHom) = 0 := by
  let L₀ := linearMapOfHomog P₁
  have hrk₀ := LinearMap.finrank_range_add_finrank_ker L₀
  have hrg₀ : Module.finrank M (LinearMap.range L₀) ≤ 1 :=
    (Submodule.finrank_le _).trans (by simp [Module.finrank_self])
  simp only [Module.finrank_pi, Fintype.card_fin] at hrk₀
  obtain ⟨v, hvK, hv_li⟩ := extract_linIndep (U := LinearMap.ker L₀) (d := 6) (by omega)
  obtain ⟨M₂, h₁₂, c₀, hp0, hp2, _, hp3⟩ := exists_comb_zero_quad_pair_cubic hv_li hP₂ hP₂ hP₃
  let ι₁₂ := (IntermediateField.inclusion h₁₂.le).toRingHom
  let p : Fin m → M₂ := ∑ j : Fin 6, c₀ j • fun i ↦ ι₁₂ (v j i)
  have hp1 : MvPolynomial.eval p (P₁.map ι₁₂) = 0 :=
    eval_comb_homog_one ι₁₂ hP₁ (fun j ↦ by rw [← linearMapOfHomog_apply hP₁]; exact hvK j) c₀
  let Q₁ := P₁.map ι₁₂; let Q₂ := P₂.map ι₁₂; let Q₃ := P₃.map ι₁₂; let Q₄ := P₄.map ι₁₂
  have hQ₁ := hP₁.map ι₁₂; have hQ₂ := hP₂.map ι₁₂
  have hQ₃ := hP₃.map ι₁₂; have hQ₄ := hP₄.map ι₁₂
  let L₁ := linearMapOfHomog Q₁
  let L₂ := QuadraticMap.polarBilin (quadraticFormOfHomog Q₂ hQ₂) p
  let L₃ := cubicPolarLinear Q₃ p
  let Ψ : (Fin m → M₂) →ₗ[M₂] (M₂ × M₂) × M₂ := (L₁.prod L₂).prod L₃
  have hpK₀ : p ∈ LinearMap.ker Ψ := by
    have h1 : L₁ p = 0 := by rw [linearMapOfHomog_apply hQ₁]; exact hp1
    have h2 : L₂ p = 0 := by
      change QuadraticMap.polar (quadraticFormOfHomog Q₂ hQ₂) p p = 0
      rw [QuadraticMap.polar_self, quadraticFormOfHomog_apply, hp2, smul_zero]
    have h3 : L₃ p = 0 := (cubicPolarLinear_self hQ₃ hp3).1
    simp [Ψ, h1, h2, h3]
  have hrk := LinearMap.finrank_range_add_finrank_ker Ψ
  have hrg : Module.finrank M₂ (LinearMap.range Ψ) ≤ 3 :=
    (Submodule.finrank_le _).trans (by simp [Module.finrank_prod, Module.finrank_self])
  simp only [Module.finrank_pi, Fintype.card_fin] at hrk
  obtain ⟨v', hv'K₀, hpv'_li⟩ := extract_compl_six hp0 hpK₀ (by omega)
  have hv'_li : LinearIndependent M₂ v' :=
    hpv'_li.comp (Fin.succ : Fin 6 → Fin 7) (Fin.succ_injective 6)
  have hv'_ker : ∀ j : Fin 6, L₁ (v' j) = 0 ∧ L₂ (v' j) = 0 ∧ L₃ (v' j) = 0 := fun j ↦
    ⟨congrArg (Prod.fst ∘ Prod.fst) (hv'K₀ j), congrArg (Prod.snd ∘ Prod.fst) (hv'K₀ j),
      congrArg Prod.snd (hv'K₀ j)⟩
  obtain ⟨M₄, h₃₄, coeff₆, hw0, hw_2, hw_R₃, hw_3⟩ := exists_comb_zero_quad_pair_cubic hv'_li
    hQ₂ (isHomogeneous_cubicPolarQuadPoly hQ₃ p) hQ₃
  let ι₂₄ := (IntermediateField.inclusion h₃₄.le).toRingHom
  let p₄ : Fin m → M₄ := fun i ↦ ι₂₄ (p i)
  let w : Fin m → M₄ := ∑ j : Fin 6, coeff₆ j • fun i ↦ ι₂₄ (v' j i)
  have hpw_li : LinearIndependent M₄ ![p₄, w] := by
    let pv' : Fin 7 → Fin m → M₂ := Fin.cons p v'
    have h7 := linearIndependent_map_ringHom ι₂₄ (u := pv') hpv'_li
    rw [Fintype.linearIndependent_iff]; intro a ha; rw [Fin.sum_univ_two] at ha
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at ha
    let c₇ : Fin 7 → M₄ := Fin.cons (a 0) (fun j ↦ a 1 * coeff₆ j)
    have hcomb : ∑ k : Fin 7, c₇ k • (fun i ↦ ι₂₄ (pv' k i)) = 0 := by
      rw [Fin.sum_univ_succ]; simpa [pv', c₇, p₄, w, Finset.smul_sum, smul_smul] using ha
    have ha0 : a 0 = 0 := by simpa [c₇] using Fintype.linearIndependent_iff.mp h7 c₇ hcomb 0
    have ha1 : a 1 = 0 := by
      rw [ha0, zero_smul, zero_add] at ha; exact (smul_eq_zero.mp ha).resolve_right hw0
    intro j; fin_cases j <;> assumption
  have hp₄_1 : MvPolynomial.eval p₄ (Q₁.map ι₂₄) = 0 := by rw [eval_map_vec, hp1, map_zero]
  have hp₄_2 : MvPolynomial.eval p₄ (Q₂.map ι₂₄) = 0 := by rw [eval_map_vec, hp2, map_zero]
  have hp₄_3 : MvPolynomial.eval p₄ (Q₃.map ι₂₄) = 0 := by rw [eval_map_vec, hp3, map_zero]
  have hw_1 : MvPolynomial.eval w (Q₁.map ι₂₄) = 0 :=
    eval_comb_homog_one ι₂₄ hQ₁
      (fun j ↦ by rw [← linearMapOfHomog_apply hQ₁]; exact (hv'_ker j).1) coeff₆
  have hpw_2 : MvPolynomial.eval (p₄ + w) (Q₂.map ι₂₄) = 0 := by
    let Q₂' := quadraticFormOfHomog (Q₂.map ι₂₄) (hQ₂.map ι₂₄)
    have hpol0 := polar_quad_comb_eq_zero ι₂₄ hQ₂ (fun j ↦ (hv'_ker j).2.1) coeff₆
    rw [← quadraticFormOfHomog_apply (hQ₂.map ι₂₄)]; change Q₂' (p₄ + w) = 0
    rw [QuadraticMap.map_add Q₂', hpol0, quadraticFormOfHomog_apply, quadraticFormOfHomog_apply,
      hp₄_2, hw_2, add_zero, add_zero]
  have hpw_lin3 : cubicPolarLinear (Q₃.map ι₂₄) p₄ w = 0 := by
    dsimp [w]; rw [map_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, (cubicPolar_map ι₂₄ hQ₃ p (v' j)).1, (hv'_ker j).2.2, map_zero, smul_zero]
  have hpw_quad3 : cubicPolarQuad (hQ₃.map ι₂₄) p₄ w = 0 := by
    rw [← eval_cubicPolarQuadPoly_map ι₂₄ hQ₃ p w]; exact hw_R₃
  obtain ⟨M₅, h₅, e, ht0, ht4⟩ := exists_zero_on_plane (by decide : 1 ≤ 4) (by decide : 4 ≤ 4)
    hpw_li (hQ₄.map ι₂₄)
  let ι₅ := (IntermediateField.inclusion h₅.le).toRingHom; let h := (h₁₂.trans h₃₄).trans h₅
  let t : Fin m → M₅ := ∑ a : Fin 2, e a • fun i ↦ ι₅ (![p₄, w] a i)
  have ht_eq : t = e 0 • (fun i ↦ ι₅ (p₄ i)) + e 1 • (fun i ↦ ι₅ (w i)) := by
    simp [t, Fin.sum_univ_two]
  have hmap_all : ∀ P : MvPolynomial (Fin m) M,
      P.map (IntermediateField.inclusion h.le).toRingHom = ((P.map ι₁₂).map ι₂₄).map ι₅ :=
    fun P ↦ by rw [MvPolynomial.map_map, MvPolynomial.map_map]; rfl
  refine ⟨M₅, h, t, ht0, ?_, ?_, ?_, by rw [hmap_all]; exact ht4⟩
  · rw [hmap_all]
    exact eval_comb_homog_one ι₅ (hQ₁.map ι₂₄) (fun a ↦ by fin_cases a <;> assumption) e
  · rw [hmap_all, ht_eq]; exact eval_plane_homog_two ι₅ (hQ₂.map ι₂₄) p₄ w hp₄_2 hw_2 hpw_2 e
  · rw [hmap_all, ht_eq]
    exact eval_plane_homog_three ι₅ (hQ₃.map ι₂₄) hp₄_3 hw_3 hpw_lin3 hpw_quad3 e

private lemma map_tschirnhausCoeffForm {M M' : Type*} [Field M] [Field M'] (ι : M →+* M')
    {m : ℕ} {f : M[X]} (hf : f.Monic) (k : Fin m) :
    (tschirnhausCoeffForm f k).map ι = tschirnhausCoeffForm (f.map ι) k := by
  let φ : MvPolynomial (Fin m) M →+* MvPolynomial (Fin m) M' := MvPolynomial.map ι
  rw [tschirnhausCoeffForm_def, tschirnhausCoeffForm_def]
  change φ (((f.map MvPolynomial.C).tschirnhausPolynomial _).coeff _) = _
  rw [← Polynomial.coeff_map, Polynomial.map_tschirnhausPolynomial (hf.map MvPolynomial.C)]
  have h1 : (f.map MvPolynomial.C).map φ = (f.map ι).map MvPolynomial.C := by
    rw [Polynomial.map_map, Polynomial.map_map]; congr 1; ext a; simp [φ]
  have h2 : (∑ i : Fin m, C (MvPolynomial.X i : MvPolynomial (Fin m) M) * X ^ (i : ℕ)).map φ =
      ∑ i : Fin m, C (MvPolynomial.X i : MvPolynomial (Fin m) M') * X ^ (i : ℕ) := by
    simp [Polynomial.map_sum, φ]
  rw [h1, h2]

/-- **Wiman's four-coefficient annihilation over a degree-`≤ 4` tower** (`main.tex:278–286`):
for any monic polynomial `f : M[X]` of degree `m ≥ 10` over `M : IntermediateField k Ω`
(`CharZero k`, `IsAlgClosed Ω`), there exist an extension `M'` obtained by a tower
`h : AdmitsDegTower k 4 M M'` of separable equations of degree at most `4` and a nonzero vector
`t : Fin m → M'` annihilating the first four Tschirnhaus coefficients `C₁ = C₂ = C₃ = C₄ = 0`. -/
theorem wiman_four_coeff_zero_tower {k Ω : Type*} [Field k] [CharZero k] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] {M : IntermediateField k Ω} {m : ℕ} (hm : 10 ≤ m)
    {f : M[X]} (hf : f.Monic) (hdeg : f.natDegree = m) :
    ∃ (M' : IntermediateField k Ω) (h : AdmitsDegTower k 4 M M') (t : Fin m → M'),
      t ≠ 0 ∧ ∀ j : ℕ, (hj : j < 4) →
        tschirnhausCoeff (f.map (IntermediateField.inclusion h.le).toRingHom) t
          ⟨j, by omega⟩ = 0 := by
  let F : Fin 4 → MvPolynomial (Fin m) M := fun j ↦ tschirnhausCoeffForm f ⟨j.1, by omega⟩
  have hF : ∀ j : Fin 4, (F j).IsHomogeneous (j.1 + 1) :=
    fun j ↦ isHomogeneous_tschirnhausCoeffForm hf hdeg ⟨j.1, by omega⟩
  obtain ⟨M', h, t, ht0, hc0, hc1, hc2, hc3⟩ :=
    exists_common_zero_1234 hm (hF 0) (hF 1) (hF 2) (hF 3)
  let ι := (IntermediateField.inclusion h.le).toRingHom
  refine ⟨M', h, t, ht0, fun j hj ↦ ?_⟩
  rw [← eval_tschirnhausCoeffForm (hf.map ι), ← map_tschirnhausCoeffForm ι hf]
  match j, hj with | 0, _ => exact hc0 | 1, _ => exact hc1 | 2, _ => exact hc2 | 3, _ => exact hc3

private lemma tschirnhausPoly_cast {K : Type*} [Field K] {m n : ℕ} (hmn : n = m)
    (t : Fin m → K) : tschirnhausPoly (t ∘ Fin.cast hmn) = tschirnhausPoly t := by
  rw [tschirnhausPoly_def, tschirnhausPoly_def]
  exact Equiv.sum_comp (Fin.castOrderIso hmn).toEquiv fun i ↦ C (t i) * X ^ (i : ℕ)

private lemma admitsNormalizedParamResolvent_of_four_coeff_zero {k Ω : Type*} [Field k]
    [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {m : ℕ} (hm : 6 ≤ m)
    {M₁ : IntermediateField k Ω} {f₁ : M₁[X]} (hf₁_mon : f₁.Monic) (hf₁_sep : f₁.Separable)
    (hf₁_deg : f₁.natDegree = m) {t : Fin m → M₁}
    (hc : ∀ j : ℕ, (hj : j < 4) → tschirnhausCoeff f₁ t ⟨j, by omega⟩ = 0)
    (hadm : Polynomial.TschirnhausAdmissible f₁ (tschirnhausPoly t))
    (hc₀ : (f₁.tschirnhausPolynomial (tschirnhausPoly t)).coeff 0 ≠ 0) :
    AdmitsNormalizedParamResolvent k (m - 5) M₁ f₁ := by
  let T₁ := tschirnhausPoly t; let c₀ : M₁ := (f₁.tschirnhausPolynomial T₁).coeff 0
  have hc₀_inv : c₀⁻¹ ≠ 0 := inv_ne_zero hc₀
  obtain ⟨μ₀, hμ₀_pow⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M₁ Ω c₀⁻¹) (by omega : 0 < m)
  refine AdmitsNormalizedParamResolvent.adjoin_root (monic_X_pow_sub_C c₀⁻¹ (by omega))
    (separable_X_pow_sub_C c₀⁻¹ (Nat.cast_ne_zero.mpr (by omega)) hc₀_inv)
    (by rw [natDegree_X_pow_sub_C]; omega)
    ((admitsParamResolvent_one_radical (by omega : 1 ≤ m) hc₀_inv).mono (by omega))
    μ₀ (by simp [hμ₀_pow]) ?_
  let M₂ := M₁ ⊔ adjoin k {μ₀}
  let ι := (IntermediateField.inclusion (le_sup_left : M₁ ≤ M₂)).toRingHom
  let f₂ := f₁.map ι; let μ : M₂ := ⟨μ₀, mem_sup_adjoin_singleton M₁ μ₀⟩
  have hμ_pow : μ ^ m = (ι c₀)⁻¹ := (algebraMap M₂ Ω).injective <| by
    change μ₀ ^ m = algebraMap M₂ Ω ((ι c₀)⁻¹); rw [hμ₀_pow, map_inv₀]; rfl
  have hμ_ne : μ ≠ 0 := fun h0 ↦
    (inv_ne_zero ((map_ne_zero ι).mpr hc₀)) (by rw [h0, zero_pow (by omega)] at hμ_pow; exact
      hμ_pow.symm)
  let t₂ : Fin m → M₂ := fun i ↦ ι (t i); let t' : Fin m → M₂ := μ • t₂
  let T' : M₂[X] := tschirnhausPoly t'
  have hT₂_eq : tschirnhausPoly t₂ = T₁.map ι := by
    simp [tschirnhausPoly_def, Polynomial.map_sum, T₁, t₂]
  have hcoeff_t₂ : ∀ k : Fin m, tschirnhausCoeff f₂ t₂ k = ι (tschirnhausCoeff f₁ t k) := fun k ↦
    by rw [tschirnhausCoeff_def, hT₂_eq, ← Polynomial.map_tschirnhausPolynomial hf₁_mon T₁ ι,
      Polynomial.coeff_map, ← tschirnhausCoeff_def]
  have hf₂_mon : f₂.Monic := hf₁_mon.map ι
  have hf₂_deg : f₂.natDegree = m := (hf₁_mon.natDegree_map ι).trans hf₁_deg
  have hT'_adm : Polynomial.TschirnhausAdmissible f₂ T' := by
    have hadm₁ := (tschirnhausAdmissible_iff_injOn (L := Ω) (IsAlgClosed.splits _)).mp hadm
    rw [tschirnhausAdmissible_iff_injOn (L := Ω) (IsAlgClosed.splits _)]
    have hcomp : (algebraMap M₂ Ω).comp ι = algebraMap M₁ Ω := by ext; rfl
    have hrs : ∀ {r : Ω}, r ∈ f₂.rootSet Ω → r ∈ f₁.rootSet Ω := fun hr ↦ by
      rw [mem_rootSet_of_ne hf₂_mon.ne_zero, aeval_def, eval₂_map, hcomp] at hr
      exact (mem_rootSet_of_ne hf₁_mon.ne_zero).mpr hr
    intro a ha b hb hab
    have haev : ∀ x : Ω, aeval x T' = (μ : Ω) * aeval x T₁ := fun x ↦ by
      simp [T', t', tschirnhausPoly_smul, hT₂_eq, aeval_def, eval₂_map, hcomp]
    dsimp only at hab; rw [haev, haev] at hab
    exact hadm₁ (hrs ha) (hrs hb)
      (mul_left_cancel₀ ((map_ne_zero (algebraMap M₂ Ω)).mpr hμ_ne) hab)
  let P' := f₂.tschirnhausPolynomial T'
  have hP'_mon : P'.Monic := monic_tschirnhausPolynomial hf₂_mon T'
  have hP'_deg : P'.natDegree = m := (natDegree_tschirnhausPolynomial hf₂_mon T').trans hf₂_deg
  have hP'_vanish : ∀ j : ℕ, m - 5 < j → j < m → P'.coeff j = 0 := fun j _ _ ↦ by
    let k_idx : Fin m := ⟨m - 1 - j, by omega⟩
    rw [show j = m - 1 - (k_idx : ℕ) by dsimp [k_idx]; omega,
      (tschirnhausCoeff_def f₂ t' k_idx).symm, tschirnhausCoeff_smul hf₂_mon hf₂_deg μ t₂ k_idx,
      hcoeff_t₂, hc (m - 1 - j) (by omega), map_zero, mul_zero]
  have hP'_zero : P'.coeff 0 = 1 := by
    let k₀ : Fin m := ⟨m - 1, by omega⟩
    have h0_eq : (0 : ℕ) = m - 1 - (k₀ : ℕ) := by dsimp [k₀]; omega
    rw [h0_eq, (tschirnhausCoeff_def f₂ t' k₀).symm,
      tschirnhausCoeff_smul hf₂_mon hf₂_deg μ t₂ k₀,
      show (k₀ : ℕ) + 1 = m by dsimp [k₀]; omega, hcoeff_t₂, tschirnhausCoeff_def, ← h0_eq,
      hμ_pow, inv_mul_cancel₀ ((map_ne_zero ι).mpr hc₀)]
  let v : Fin (m - 5) → M₂ := fun j ↦ P'.coeff ((j : ℕ) + 1)
  refine AdmitsNormalizedParamResolvent.base hf₂_mon hf₁_sep.map <|
    (hasNormalizedParamResolvent_def _ _ _ _).mpr
      ⟨T', v, hT'_adm, fun i ↦ ?_, fun j hsj hjn ↦ hP'_vanish j hsj (hf₂_deg ▸ hjn),
        fun _ ↦ hP'_zero⟩
  change (P'.coeff i : Ω) ∈ adjoin k (Set.range fun j ↦ (v j : Ω))
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [hP'_zero, IntermediateField.coe_one]; exact one_mem _
  · by_cases his : i ≤ m - 5
    · exact subset_adjoin k _ ⟨⟨i - 1, by omega⟩, by simp [v, show i - 1 + 1 = i by omega]⟩
    · by_cases him : i < m
      · rw [hP'_vanish i (by omega) him, IntermediateField.coe_zero]; exact zero_mem _
      · rcases eq_or_ne i m with hi_eq | hne
        · have hPm : P'.coeff m = 1 := hP'_deg ▸ hP'_mon.coeff_natDegree
          rw [hi_eq, hPm, IntermediateField.coe_one]; exact one_mem _
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), IntermediateField.coe_zero]
          exact zero_mem _

/-- **Wiman's $(m - 5)$-parameter resolvent theorem** (`main.tex:278–286`, normalized form):
for `m ≥ 10`, every monic degree-`m` polynomial `f : M[X]` over `M : IntermediateField k Ω`
(`CharZero k`, `IsAlgClosed Ω`) with `HasAlternatingGaloisAction M f` admits a normalized
`(m - 5)`-parameter resolvent over `M`. -/
theorem wiman_admitsNormalizedParamResolvent_of_alternating {k Ω : Type*} [Field k] [CharZero k]
    [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {m : ℕ} (hm : 10 ≤ m) {M : IntermediateField k Ω}
    {f : M[X]} (hf : f.Monic) (hdeg : f.natDegree = m)
    (halt : HasAlternatingGaloisAction M f) :
    AdmitsNormalizedParamResolvent k (m - 5) M f := by
  obtain ⟨M₁, h₁, t, ht0, hc⟩ := wiman_four_coeff_zero_tower hm hf hdeg
  let ι₁ := (IntermediateField.inclusion h₁.le).toRingHom; let f₁ := f.map ι₁
  have hf₁_mon : f₁.Monic := hf.map ι₁
  have hf₁_deg : f₁.natDegree = m := (hf.natDegree_map ι₁).trans hdeg
  have halt₁ := hasAlternatingGaloisAction_degTower (by omega) (by omega) halt h₁
  let t_cast : Fin f₁.natDegree → M₁ := t ∘ Fin.cast hf₁_deg
  have ht_cast0 : t_cast ≠ 0 := fun h0 ↦ ht0 <| funext fun i ↦ by
    simpa [t_cast] using congrFun h0 (Fin.cast hf₁_deg.symm i)
  have hc1_cast : tschirnhausCoeff f₁ t_cast ⟨0, by omega⟩ = 0 := by
    have hc0 : tschirnhausCoeff f₁ t ⟨0, by omega⟩ = 0 := hc 0 (by decide)
    rw [tschirnhausCoeff_def, Nat.sub_zero] at hc0
    rw [tschirnhausCoeff_def, tschirnhausPoly_cast, Nat.sub_zero, hf₁_deg]; exact hc0
  obtain ⟨hadm_cast, _, hc₀_cast⟩ :=
    tschirnhausAdmissible_and_irreducible_of_alternating (by omega) hf₁_mon halt₁ ht_cast0
      hc1_cast
  rw [tschirnhausPoly_cast] at hadm_cast hc₀_cast
  exact h₁.to_admitsNormalizedParamResolvent
    (fun hg_mon hg_sep _ hg_le ↦
      (admitsParamResolvent_one_of_natDegree_le_four hg_mon hg_sep hg_le).mono (by omega))
    (admitsNormalizedParamResolvent_of_four_coeff_zero (by omega) hf₁_mon halt₁.separable hf₁_deg
      hc hadm_cast hc₀_cast)

/-- **Wiman's $(m - 5)$-parameter resolvent theorem** (`main.tex:278–286`):
for `m ≥ 10`, every monic degree-`m` polynomial `f : M[X]` with `HasAlternatingGaloisAction M f`
admits an `(m - 5)`-parameter resolvent over `M`. -/
theorem wiman_admitsParamResolvent_of_alternating {k Ω : Type*} [Field k] [CharZero k]
    [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {m : ℕ} (hm : 10 ≤ m) {M : IntermediateField k Ω}
    {f : M[X]} (hf : f.Monic) (hdeg : f.natDegree = m)
    (halt : HasAlternatingGaloisAction M f) :
    AdmitsParamResolvent k (m - 5) M f :=
  (wiman_admitsNormalizedParamResolvent_of_alternating hm hf hdeg halt).admitsParamResolvent

/-- **Wiman's theorem for the generic equation** (`main.tex:278–286`, normalized form):
for `m ≥ 10` and any `k`-embedding `e : GenCoeffField k m ≃+* M₀` into an algebraically closed
ambient field `Ω / k` (`CharZero k`), `(genericPoly k m).map e.toRingHom` admits a normalized
`(m - 5)`-parameter resolvent. -/
theorem wiman_genericPoly_admitsNormalizedParamResolvent {k Ω : Type*} [Field k] [CharZero k]
    [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {m : ℕ} (hm : 10 ≤ m)
    {M₀ : IntermediateField k Ω} (e : GenCoeffField k m ≃+* M₀) :
    AdmitsNormalizedParamResolvent k (m - 5) M₀ ((genericPoly k m).map e.toRingHom) :=
  wiman_admitsNormalizedParamResolvent_of_alternating hm
    ((genericPoly_monic k m).map e.toRingHom)
    (((genericPoly_monic k m).natDegree_map e.toRingHom).trans (genericPoly_natDegree k m))
    (hasAlternatingGaloisAction_of_hasFullSymmetricGaloisGroup e
      (genericPoly_hasFullSymmetricGaloisGroup k m) (IsAlgClosed.splits _))

private lemma admitsParamResolvent_of_minpoly_lt {k Ω : Type*} [Field k] [CharZero k] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] {m : ℕ} (hm : 2 ≤ m)
    (ih : ∀ d < m, ∀ (N : IntermediateField k Ω) (p : N[X]),
      p.Monic → p.Separable → p.natDegree = d → AdmitsParamResolvent k 15 N p)
    {M₁ : IntermediateField k Ω} {g₁ : M₁[X]} (hg₁_mon : g₁.Monic) (hg₁_sep : g₁.Separable)
    (hg₁_deg : g₁.natDegree = m) {β : Ω} (hβ : Polynomial.aeval β g₁ = 0)
    (hmin_lt : (minpoly M₁ β).natDegree < m) :
    AdmitsParamResolvent k 15 M₁ g₁ := by
  have hβ_int : IsIntegral M₁ β := ⟨g₁, hg₁_mon, hβ⟩
  have hstep₁ : AdmitsDegTower k (m - 1) M₁ (M₁ ⊔ adjoin k {β}) :=
    AdmitsDegTower.step (minpoly.monic hβ_int) (minpoly.irreducible hβ_int).separable
      (minpoly.natDegree_pos hβ_int) (by omega) β (minpoly.aeval M₁ β) (AdmitsDegTower.refl _)
  let M₂ := M₁ ⊔ adjoin k {β}; let ι₁ := (IntermediateField.inclusion hstep₁.le).toRingHom
  have hroot : (g₁.map ι₁).IsRoot ⟨β, mem_sup_adjoin_singleton M₁ β⟩ :=
    (algebraMap M₂ Ω).injective (by rw [eval_map, hom_eval₂, map_zero]; exact hβ)
  obtain ⟨q, hq_eq, hq_mon, hq_deg⟩ := factor_root_monic (hg₁_mon.map ι₁)
    (by rw [hg₁_mon.natDegree_map, hg₁_deg, show m = (m - 1) + 1 by omega]) hroot
  obtain ⟨M₃, hstep₂, hq_spl⟩ :=
    splits_over_degTower_aux (D := m - 1) (m - 1) le_rfl M₂ q hq_mon hq_deg
  let htot := hstep₁.trans hstep₂; let ι := (IntermediateField.inclusion htot.le).toRingHom
  have hg_spl : (g₁.map ι).Splits := by
    rw [show g₁.map ι = (g₁.map ι₁).map (IntermediateField.inclusion hstep₂.le).toRingHom by
      rw [Polynomial.map_map]; rfl,
      hq_eq, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact (Splits.X_sub_C _).mul hq_spl
  exact htot.to_admitsParamResolvent
    (fun hp_mon hp_sep _ hp_le ↦ ih _ (by omega) _ _ hp_mon hp_sep rfl)
    ((admitsParamResolvent_of_splits (hg₁_mon.map ι) hg₁_sep.map hg_spl).mono (Nat.zero_le 15))

private lemma ne_one_natDegree_minpoly_tschirnhaus {M₄ Ω : Type*} [Field M₄] [CharZero M₄]
    [Field Ω] [IsAlgClosed Ω] [Algebra M₄ Ω] {m : ℕ} (hm : 2 ≤ m) {β : Ω}
    (hβ_sep : IsSeparable M₄ β) (hdeg : (minpoly M₄ β).natDegree = m)
    {t : Fin m → M₄} (ht0 : t ≠ 0)
    (hc1 : tschirnhausCoeff (minpoly M₄ β) t ⟨0, by omega⟩ = 0) :
    (minpoly M₄ (Polynomial.aeval β (tschirnhausPoly t))).natDegree ≠ 1 := by
  intro hd1
  have hβ_int : IsIntegral M₄ β := hβ_sep.isIntegral
  let g₄ := minpoly M₄ β; have hg₄_mon : g₄.Monic := minpoly.monic hβ_int
  let T := tschirnhausPoly t; let γ : Ω := aeval β T
  have hγ_int : IsIntegral M₄ γ := ⟨g₄.tschirnhausPolynomial T,
    monic_tschirnhausPolynomial hg₄_mon T,
    Polynomial.aeval_tschirnhausPolynomial_eq_zero hg₄_mon T (minpoly.aeval M₄ β)⟩
  let p_γ := minpoly M₄ γ; have hp_mon : p_γ.Monic := minpoly.monic hγ_int
  have hp_eq : p_γ = X + C (p_γ.coeff 0) := by
    have hle := eq_X_add_C_of_natDegree_le_one (p := p_γ) hd1.le
    rwa [show p_γ.coeff 1 = 1 from hd1 ▸ hp_mon.coeff_natDegree, C_1, one_mul] at hle
  let e := M₄⟮γ⟯.relfinrank M₄⟮β⟯
  have hpow : g₄.tschirnhausPolynomial T = p_γ ^ e :=
    minpoly.tschirnhausPolynomial_eq_pow hβ_int T
  have hem : e = m := by
    have hnd := congrArg Polynomial.natDegree hpow
    rw [natDegree_tschirnhausPolynomial hg₄_mon T, hdeg, natDegree_pow, hd1, mul_one] at hnd
    exact hnd.symm
  rw [hem, hp_eq] at hpow
  have hc1_eq : (g₄.tschirnhausPolynomial T).coeff (m - 1) = 0 := by
    simpa [tschirnhausCoeff_def, g₄, T] using hc1
  rw [hpow, coeff_X_add_C_pow, show m - (m - 1) = 1 by omega, pow_one,
    show m.choose (m - 1) = m by cases m with | zero => omega | succ k => simp,
    mul_comm] at hc1_eq
  have hp_X : p_γ = X := by
    rw [hp_eq, (mul_eq_zero.mp hc1_eq).resolve_left (Nat.cast_ne_zero.mpr (by omega)),
      map_zero, add_zero]
  have himg := minpoly.rootSet_aeval_eq_image hβ_int (E := Ω) (IsAlgClosed.splits _) T
  have hsub : g₄.rootSet Ω ⊆ T.rootSet Ω := fun r hr ↦ by
    have hmem : aeval r T ∈ p_γ.rootSet Ω := by
      change aeval r T ∈ (minpoly M₄ γ).rootSet Ω; rw [himg]; exact ⟨r, hr, rfl⟩
    rw [hp_X] at hmem
    exact mem_rootSet'.mpr ⟨(Polynomial.map_ne_zero_iff (algebraMap M₄ Ω).injective).mpr
      ((tschirnhausPoly_eq_zero_iff t).not.mpr ht0), by simpa using (mem_rootSet.mp hmem).2⟩
  have hcard_le := Set.ncard_le_ncard hsub (rootSet_finite _ _)
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree hβ_sep (IsAlgClosed.splits _), hdeg] at hcard_le
  exact absurd (hcard_le.trans_lt ((Polynomial.ncard_rootSet_le _ Ω).trans_lt
    (natDegree_tschirnhausPoly_lt (by omega) t))) (lt_irrefl m)

private lemma natDegree_minpoly_sup_le_relfinrank {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {M₄ : IntermediateField k Ω} {β : Ω} (hβ_int : IsIntegral M₄ β) (T : M₄[X]) :
    (minpoly ↥(M₄ ⊔ IntermediateField.adjoin k {Polynomial.aeval β T}) β).natDegree ≤
      M₄⟮Polynomial.aeval β T⟯.relfinrank M₄⟮β⟯ := by
  have : FiniteDimensional M₄ M₄⟮β⟯ := adjoin.finiteDimensional hβ_int
  let β_B : M₄⟮β⟯ := AdjoinSimple.gen M₄ β; let γ_in : M₄⟮β⟯ := aeval β_B T
  let γ : Ω := aeval β T
  have hγ_coe : (γ_in : Ω) = γ := by
    change M₄⟮β⟯.val (aeval β_B T) = aeval β T
    rw [← aeval_algHom_apply, coe_val, AdjoinSimple.coe_gen]
  let q₀ : M₄⟮γ_in⟯[X] := minpoly M₄⟮γ_in⟯ β_B
  have hq₀_mon : q₀.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral β_B)
  have hq₀_le : q₀.natDegree ≤ M₄⟮γ⟯.relfinrank M₄⟮β⟯ := by
    have hmul := minpoly.natDegree_mul_finrank_adjoin (K := M₄⟮γ_in⟯) (L := M₄⟮β⟯) β_B
    rw [IntermediateField.finrank_adjoin_simple_coe M₄⟮β⟯ γ_in, hγ_coe] at hmul
    exact (Nat.le_mul_of_pos_right _ Module.finrank_pos).trans hmul.le
  let M₅ : IntermediateField k Ω := M₄ ⊔ adjoin k {γ}
  let S : IntermediateField M₄ Ω :=
    { M₅.toSubfield with algebraMap_mem' := fun a ↦ le_sup_left (b := adjoin k {γ}) a.2 }
  have hle : M₄⟮γ_in⟯.map M₄⟮β⟯.val ≤ S := by
    rw [adjoin_map, Set.image_singleton, adjoin_simple_le_iff]
    change (γ_in : Ω) ∈ M₅; rw [hγ_coe]; exact mem_sup_adjoin_singleton M₄ γ
  let emb : M₄⟮γ_in⟯ →ₐ[M₄] Ω := M₄⟮β⟯.val.comp M₄⟮γ_in⟯.val
  let j : M₄⟮γ_in⟯ →+* M₅ :=
    { toFun := fun x ↦ ⟨emb x, hle ⟨x, x.2, rfl⟩⟩, map_one' := Subtype.ext (map_one emb)
      map_mul' := fun x y ↦ Subtype.ext (map_mul emb x y), map_zero' := Subtype.ext (map_zero emb)
      map_add' := fun x y ↦ Subtype.ext (map_add emb x y) }
  have hq₅_aev : Polynomial.aeval β (q₀.map j) = 0 := by
    rw [aeval_def, eval₂_map, show (algebraMap M₅ Ω).comp j = emb.toRingHom by ext; rfl]
    have h0 : M₄⟮β⟯.val.toRingHom (eval₂ (algebraMap M₄⟮γ_in⟯ M₄⟮β⟯) β_B q₀) = 0 := by
      change M₄⟮β⟯.val (aeval β_B q₀) = 0; rw [minpoly.aeval M₄⟮γ_in⟯ β_B, map_zero]
    rwa [Polynomial.hom_eval₂] at h0
  exact (natDegree_le_of_dvd (minpoly.dvd M₅ β hq₅_aev) (hq₀_mon.map j).ne_zero).trans
    ((hq₀_mon.natDegree_map j).trans_le hq₀_le)

/-- **Universal `15`-parameter resolvent solvability for degree `≤ 20`** (`main.tex:381`):
every monic separable polynomial `g : M[X]` of degree at most `20` over an intermediate field
`M : IntermediateField k Ω` (`CharZero k`, `IsAlgClosed Ω`) admits a `15`-parameter resolvent. -/
theorem admitsParamResolvent_fifteen_of_natDegree_le_twenty {k Ω : Type*} [Field k] [CharZero k]
    [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {M : IntermediateField k Ω} {g : M[X]}
    (hg_mon : g.Monic) (hg_sep : g.Separable) (hdeg : g.natDegree ≤ 20) :
    AdmitsParamResolvent k 15 M g := by
  suffices hall : ∀ m ≤ 20, ∀ (N : IntermediateField k Ω) (p : N[X]),
      p.Monic → p.Separable → p.natDegree = m → AdmitsParamResolvent k 15 N p from
    hall g.natDegree hdeg M g hg_mon hg_sep rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm20 M g hg_mon hg_sep hg_deg
    by_cases hm16 : m ≤ 16
    · exact admitsParamResolvent_fifteen_of_natDegree_le_sixteen hg_mon hg_sep (hg_deg ▸ hm16)
    obtain ⟨M₄, h₄, t, ht0, hc⟩ := wiman_four_coeff_zero_tower (by omega : 10 ≤ m) hg_mon hg_deg
    let ι₄ := (IntermediateField.inclusion h₄.le).toRingHom; let g₄ := g.map ι₄
    have hg₄_mon : g₄.Monic := hg_mon.map ι₄; have hg₄_sep : g₄.Separable := hg_sep.map
    have hg₄_deg : g₄.natDegree = m := (hg_mon.natDegree_map ι₄).trans hg_deg
    refine h₄.to_admitsParamResolvent (fun hp_mon hp_sep _ hp_le ↦
      (admitsParamResolvent_one_of_natDegree_le_four hp_mon hp_sep hp_le).mono (by omega)) ?_
    obtain ⟨β, hβ_root⟩ := IsAlgClosed.exists_root (g₄.map (algebraMap M₄ Ω)) (by
      rw [degree_map_eq_of_injective (algebraMap M₄ Ω).injective,
        degree_eq_natDegree hg₄_mon.ne_zero, hg₄_deg]; exact Nat.cast_ne_zero.mpr (by omega))
    have hβ : aeval β g₄ = 0 := by simpa [IsRoot, eval_map_algebraMap] using hβ_root
    have hβ_int : IsIntegral M₄ β := ⟨g₄, hg₄_mon, hβ⟩
    have hmin_le : (minpoly M₄ β).natDegree ≤ m :=
      hg₄_deg ▸ natDegree_le_of_dvd (minpoly.dvd M₄ β hβ) hg₄_mon.ne_zero
    have ih' : ∀ d < m, ∀ (N : IntermediateField k Ω) (p : N[X]),
        p.Monic → p.Separable → p.natDegree = d → AdmitsParamResolvent k 15 N p :=
      fun d hd ↦ ih d hd (by omega)
    by_cases hlt : (minpoly M₄ β).natDegree < m
    · exact admitsParamResolvent_of_minpoly_lt (by omega) ih' hg₄_mon hg₄_sep hg₄_deg hβ hlt
    have hmin_deg : (minpoly M₄ β).natDegree = m := by omega
    have hg₄_eq : g₄ = minpoly M₄ β := eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic hβ_int) hg₄_mon (minpoly.dvd M₄ β hβ) (by omega)
    have hβ_sep : IsSeparable M₄ β := by change (minpoly M₄ β).Separable; rwa [← hg₄_eq]
    let T := tschirnhausPoly t; let γ : Ω := aeval β T
    have hγ_int : IsIntegral M₄ γ := ⟨g₄.tschirnhausPolynomial T,
      monic_tschirnhausPolynomial hg₄_mon T,
      Polynomial.aeval_tschirnhausPolynomial_eq_zero hg₄_mon T hβ⟩
    let p_γ := minpoly M₄ γ; let d := p_γ.natDegree; let e := M₄⟮γ⟯.relfinrank M₄⟮β⟯
    have hpow : g₄.tschirnhausPolynomial T = p_γ ^ e :=
      hg₄_eq ▸ minpoly.tschirnhausPolynomial_eq_pow hβ_int T
    have hmul_de : e * d = m := by
      have hnd := congrArg Polynomial.natDegree hpow
      rw [natDegree_tschirnhausPolynomial hg₄_mon T, hg₄_deg, natDegree_pow] at hnd
      exact hnd.symm
    have hd_pos : 1 ≤ d := minpoly.natDegree_pos hγ_int
    have he_pos : 1 ≤ e := by
      by_contra he0; rw [show e = 0 by omega, zero_mul] at hmul_de; omega
    have hc0_g₄ : tschirnhausCoeff g₄ t ⟨0, by omega⟩ = 0 := hc 0 (by decide)
    have hd_ne1 : d ≠ 1 :=
      ne_one_natDegree_minpoly_tschirnhaus (by omega) hβ_sep hmin_deg ht0 (hg₄_eq ▸ hc0_g₄)
    by_cases he1 : e = 1
    · rw [he1, pow_one] at hpow
      have hadm : Polynomial.TschirnhausAdmissible g₄ T := hg₄_eq ▸
        (hβ_sep.tschirnhausPolynomial_eq_minpoly_iff_tschirnhausAdmissible T).mp (hg₄_eq ▸ hpow)
      have hirr : Irreducible (g₄.tschirnhausPolynomial T) := hpow ▸ minpoly.irreducible hγ_int
      have hc₀ : (g₄.tschirnhausPolynomial T).coeff 0 ≠ 0 := fun h0 ↦ by
        obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
        rcases hirr.isUnit_or_isUnit hq with hX | hqu
        · exact Polynomial.not_isUnit_X hX
        · obtain ⟨_, _, rfl⟩ := Polynomial.isUnit_iff.mp hqu
          have hdeg_le : (g₄.tschirnhausPolynomial T).natDegree ≤ 1 :=
            hq ▸ Polynomial.natDegree_mul_le.trans (by simp)
          rw [natDegree_tschirnhausPolynomial hg₄_mon T, hg₄_deg] at hdeg_le; omega
      exact (admitsNormalizedParamResolvent_of_four_coeff_zero (by omega) hg₄_mon hg₄_sep hg₄_deg
        hc hadm hc₀).admitsParamResolvent.mono (by omega)
    · have hd_lt : d < m := by
        have hlt1 := Nat.mul_lt_mul_of_pos_left (by omega : 1 < e) hd_pos
        rw [mul_comm d e] at hlt1; omega
      have he_lt : e < m := by
        have hlt1 := Nat.mul_lt_mul_of_pos_left (by omega : 1 < d) he_pos; omega
      have hp_mon : p_γ.Monic := minpoly.monic hγ_int
      have hp_sep : p_γ.Separable := (minpoly.irreducible hγ_int).separable
      refine AdmitsParamResolvent.adjoin_root hp_mon hp_sep hd_pos
        (ih' d hd_lt M₄ p_γ hp_mon hp_sep rfl) γ (minpoly.aeval M₄ γ) ?_
      let M₅ := M₄ ⊔ adjoin k {γ}
      let ι₅ := (IntermediateField.inclusion (le_sup_left : M₄ ≤ M₅)).toRingHom
      have hβ₅ : aeval β (g₄.map ι₅) = 0 := by
        rw [aeval_def, eval₂_map, show (algebraMap M₅ Ω).comp ι₅ = algebraMap M₄ Ω by ext; rfl]
        exact hβ
      exact admitsParamResolvent_of_minpoly_lt (by omega) ih' (hg₄_mon.map ι₅) hg₄_sep.map
        ((hg₄_mon.natDegree_map ι₅).trans hg₄_deg) hβ₅
        ((natDegree_minpoly_sup_le_relfinrank hβ_int T).trans_lt he_lt)

end Papers.arxiv_2107_01006

end
