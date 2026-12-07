module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. Beachy, Mauricio Medina-Bárcenas,
   "The nilpotency of the prime radical of a Goldie module", arXiv:2109.14043,
   https://arxiv.org/abs/2109.14043. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2109_14043.Defs

/-!
# Locally Nilpotent Submodules and the Levitzki Radical (`Section 3`, Part 1)

This module formalizes the first half of Section 3 ("Locally nilpotent submodules") of
John A. Beachy and Mauricio Medina-Bárcenas, *"The nilpotency of the prime radical of a Goldie
module"* (`arXiv:2109.14043v2`), proved under standard Lean axioms:

1. **Product-list API**: `submoduleListProd` monotonicity, associativity, sublist vanishing, and
   replicated powers.
2. **Quotients of nil and locally nilpotent submodules (Lemma 3.2)**:
   `IsQuasiProjective.isNilSubmodule_map_mkQ` and
   `IsQuasiProjective.isLocallyNilpotentSubmodule_map_mkQ`.
3. **Example 3.4 and Remarks 3.5–3.6**:
   `isLocallyNilpotentSubmodule_top_int_rat`, `not_isNilpotentSubmodule_top_int_rat`,
   `submoduleProd_eq_mul`, `isLocallyNilpotent_ideal_of_isLocallyNilpotentSubmodule`,
   `IsLocallyNilpotentSubmodule.isNilSubmodule`, and
   `IsNilpotentSubmodule.isLocallyNilpotentSubmodule`.
4. **Finite sums and the Levitzki radical (Lemmas 3.7, 3.9, Remark 3.8, Proposition 3.10,
   Corollary 3.11)**:
   `IsCoprodProjective.isNilpotentSubmodule_sup`,
   `IsCoprodProjective.isNilpotentSubmodule_of_fg_of_isLocallyNilpotent`,
   `IsCoprodProjective.isLocallyNilpotentSubmodule_sup`,
   `IsCoprodProjective.isLocallyNilpotentSubmodule_levitzkiRadical`,
   `IsCoprodProjective.isFullyInvariant_levitzkiRadical`, the repaired quotient vanishing
   `IsCoprodProjective.levitzkiRadical_quotient_eq_bot_of_isNilpotent`,
   `IsCoprodProjective.isSemiprimeSubmodule_levitzkiRadical_of_isNilpotent`, and the unconditional
   characterization `IsCoprodProjective.isSemiprimeModule_iff_levitzkiRadical_eq_bot`.
-/

public section

namespace Papers.arxiv_2109_14043

universe u v w

section SubmoduleListProdAPI

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

private theorem foldl_submoduleProd_mono_left {A B : Submodule R M} (hAB : A ≤ B) :
    ∀ Cs : List (Submodule R M),
      List.foldl submoduleProd A Cs ≤ List.foldl submoduleProd B Cs
  | [] => hAB
  | C :: Cs => foldl_submoduleProd_mono_left (submoduleProd_mono_left hAB C) Cs

private theorem foldl_submoduleProd_bot :
    ∀ Cs : List (Submodule R M), List.foldl submoduleProd (⊥ : Submodule R M) Cs = ⊥
  | [] => rfl
  | C :: Cs => by
      simp only [List.foldl_cons, submoduleProd_bot_left]
      exact foldl_submoduleProd_bot Cs

private theorem foldl_submoduleProd_sup_left (A B : Submodule R M) :
    ∀ Cs : List (Submodule R M),
      List.foldl submoduleProd (A ⊔ B) Cs =
        List.foldl submoduleProd A Cs ⊔ List.foldl submoduleProd B Cs
  | [] => rfl
  | C :: Cs => by
      simp only [List.foldl_cons, submoduleProd_sup_left]
      exact foldl_submoduleProd_sup_left _ _ Cs

private theorem foldl_submoduleProd_mono {As Bs : List (Submodule R M)}
    (h : List.Forall₂ (· ≤ ·) As Bs) :
    ∀ {A B : Submodule R M}, A ≤ B →
      List.foldl submoduleProd A As ≤ List.foldl submoduleProd B Bs := by
  induction h with
  | nil => exact fun hAB ↦ hAB
  | cons h1 _ ih => exact fun hAB ↦ ih (submoduleProd_mono hAB h1)

/-- Pointwise monotonicity of `submoduleListProd`. -/
theorem submoduleListProd_mono {As Bs : List (Submodule R M)}
    (h : List.Forall₂ (· ≤ ·) As Bs) :
    submoduleListProd As ≤ submoduleListProd Bs := by
  cases h with
  | nil => exact le_rfl
  | cons h1 hrest =>
      simp only [submoduleListProd_cons]
      exact foldl_submoduleProd_mono hrest h1

private theorem IsCoprodProjective.submoduleProd_foldl (hM : IsCoprodProjective R M)
    (A B : Submodule R M) :
    ∀ Cs : List (Submodule R M),
      submoduleProd A (List.foldl submoduleProd B Cs) =
        List.foldl submoduleProd (submoduleProd A B) Cs
  | [] => rfl
  | C :: Cs => by
      simp only [List.foldl_cons]
      rw [hM.submoduleProd_foldl A (submoduleProd B C) Cs, hM.submoduleProd_assoc]

/-- Associativity of `submoduleListProd` over list concatenation for `M^(Λ)`-projective modules. -/
theorem IsCoprodProjective.submoduleListProd_append (hM : IsCoprodProjective R M)
    {L₁ L₂ : List (Submodule R M)} (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []) :
    submoduleListProd (L₁ ++ L₂) =
      submoduleProd (submoduleListProd L₁) (submoduleListProd L₂) := by
  cases L₁ with
  | nil => exact absurd rfl h₁
  | cons A As =>
      cases L₂ with
      | nil => exact absurd rfl h₂
      | cons B Bs =>
          simp only [List.cons_append, submoduleListProd_cons, List.foldl_append, List.foldl_cons]
          exact (hM.submoduleProd_foldl _ B Bs).symm

/-- Head-tail decomposition of `submoduleListProd` for `M^(Λ)`-projective modules. -/
theorem IsCoprodProjective.submoduleListProd_cons_of_ne_nil (hM : IsCoprodProjective R M)
    (A : Submodule R M) {As : List (Submodule R M)} (h : As ≠ []) :
    submoduleListProd (A :: As) = submoduleProd A (submoduleListProd As) := by
  have h1 := hM.submoduleListProd_append (L₁ := [A]) (L₂ := As) (List.cons_ne_nil _ _) h
  simpa [submoduleListProd_singleton] using h1

private theorem IsCoprodProjective.submoduleListProd_le_foldl_of_sublist
    (hM : IsCoprodProjective R M) :
    ∀ {L' L : List (Submodule R M)}, List.Sublist L' L → L' ≠ [] →
      ∃ T : List (Submodule R M),
        submoduleListProd L ≤ List.foldl submoduleProd (submoduleListProd L') T
  | _, _, List.Sublist.slnil, hne => absurd rfl hne
  | _, _ :: L₂, List.Sublist.cons A h, hne => by
      have hL2 : L₂ ≠ [] := by
        intro hnil
        subst hnil
        exact hne (List.eq_nil_of_sublist_nil h)
      obtain ⟨T, hT⟩ := hM.submoduleListProd_le_foldl_of_sublist h hne
      refine ⟨T, ?_⟩
      rw [hM.submoduleListProd_cons_of_ne_nil A hL2]
      exact (submoduleProd_le_right A _).trans hT
  | _ :: L₁, _ :: L₂, List.Sublist.cons_cons A h, _ => by
      cases L₁ with
      | nil =>
          refine ⟨L₂, ?_⟩
          rw [submoduleListProd_cons, submoduleListProd_singleton]
      | cons B Bs =>
          have hne' : B :: Bs ≠ [] := List.cons_ne_nil _ _
          have hL2 : L₂ ≠ [] := by
            intro hnil
            subst hnil
            exact hne' (List.eq_nil_of_sublist_nil h)
          obtain ⟨T, hT⟩ := hM.submoduleListProd_le_foldl_of_sublist h hne'
          refine ⟨T, ?_⟩
          rw [hM.submoduleListProd_cons_of_ne_nil A hL2,
            hM.submoduleListProd_cons_of_ne_nil A hne', ← hM.submoduleProd_foldl]
          exact submoduleProd_mono_right A hT

/-- If a nonempty sublist has vanishing `submoduleListProd`, then so does the full list. -/
theorem IsCoprodProjective.submoduleListProd_eq_bot_of_sublist (hM : IsCoprodProjective R M)
    {L' L : List (Submodule R M)} (hsub : List.Sublist L' L) (hne : L' ≠ [])
    (hbot : submoduleListProd L' = ⊥) :
    submoduleListProd L = ⊥ := by
  obtain ⟨T, hT⟩ := hM.submoduleListProd_le_foldl_of_sublist hsub hne
  rw [hbot, foldl_submoduleProd_bot] at hT
  exact le_bot_iff.mp hT

/-- `submoduleListProd` of `l` copies of `A` equals `submodulePow A l` for `l > 0`. -/
theorem submoduleListProd_replicate (A : Submodule R M) :
    ∀ {l : ℕ}, 0 < l → submoduleListProd (List.replicate l A) = submodulePow A l
  | 1, _ => by rw [List.replicate_one, submoduleListProd_singleton, submodulePow_one]
  | l + 2, _ => by
      have hrep : List.replicate (l + 2) A = List.replicate (l + 1) A ++ [A] :=
        List.replicate_succ'
      rw [hrep]
      cases h : List.replicate (l + 1) A with
      | nil => simp at h
      | cons B Bs =>
          simp only [List.cons_append, submoduleListProd_cons, List.foldl_append, List.foldl_cons,
            List.foldl_nil]
          have ih := submoduleListProd_replicate A (Nat.succ_pos l)
          rw [h, submoduleListProd_cons] at ih
          rw [ih, submodulePow_succ_succ]

/-- Locally nilpotent submodules are downward-closed under inclusion. -/
theorem IsLocallyNilpotentSubmodule.mono {N₁ N₂ : Submodule R M} (h : N₁ ≤ N₂)
    (h₂ : IsLocallyNilpotentSubmodule N₂) :
    IsLocallyNilpotentSubmodule N₁ := by
  rw [isLocallyNilpotentSubmodule_iff] at h₂ ⊢
  intro F hF
  exact h₂ F (hF.trans h)

/-- The zero submodule is locally nilpotent. -/
theorem isLocallyNilpotentSubmodule_bot :
    IsLocallyNilpotentSubmodule (⊥ : Submodule R M) := by
  rw [isLocallyNilpotentSubmodule_iff]
  intro F hF
  refine ⟨1, Nat.one_pos, fun L hlen hmem ↦ ?_⟩
  cases L with
  | nil => simp at hlen
  | cons x xs =>
      cases xs with
      | cons _ _ => simp at hlen
      | nil =>
          have hx0 : x = 0 := hF (hmem x List.mem_cons_self)
          simp [hx0]

/-- Every cyclic submodule of a locally nilpotent submodule is nilpotent. -/
theorem IsLocallyNilpotentSubmodule.isNilpotentSubmodule_span_singleton {N : Submodule R M}
    (hN : IsLocallyNilpotentSubmodule N) {n : M} (hn : n ∈ N) :
    IsNilpotentSubmodule (Submodule.span R {n}) := by
  rw [isLocallyNilpotentSubmodule_iff] at hN
  rw [isNilpotentSubmodule_iff]
  have hsub : (↑({n} : Finset M) : Set M) ⊆ (N : Set M) := by
    simpa using hn
  obtain ⟨l, hl, hprod⟩ := hN {n} hsub
  refine ⟨l, hl, ?_⟩
  rw [← submoduleListProd_replicate _ hl]
  have hmap : (List.replicate l n).map (fun x ↦ Submodule.span R {x}) =
      List.replicate l (Submodule.span R {n}) := List.map_replicate
  rw [← hmap]
  exact hprod (List.replicate l n) (List.length_replicate)
    (fun x hx ↦ by simp [List.eq_of_mem_replicate hx])

end SubmoduleListProdAPI

section QuotientsOfNilAndLocallyNilpotent

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

private theorem comp_pow_eq_pow_comp {N : Type w} [AddCommGroup N] [Module R N]
    (π : M →ₗ[R] N) (g : Module.End R M) (f : Module.End R N)
    (h : π.comp g = f.comp π) :
    ∀ k : ℕ, π.comp (g ^ k) = (f ^ k).comp π
  | 0 => by ext m; simp
  | k + 1 => by
      have ih := comp_pow_eq_pow_comp π g f h k
      ext m
      have h1 := LinearMap.congr_fun ih (g m)
      have h2 := LinearMap.congr_fun h m
      simp only [LinearMap.comp_apply] at h1 h2 ⊢
      rw [pow_succ, mul_apply_eq_comp, h1, h2, pow_succ, mul_apply_eq_comp]

/-- For a quasi-projective module `M`, the image of a nil-submodule in any quotient `M ⧸ K` is
again a nil-submodule. -/
theorem IsQuasiProjective.isNilSubmodule_map_mkQ (hM : IsQuasiProjective R M)
    {N : Submodule R M} (hN : IsNilSubmodule N) (K : Submodule R M) :
    IsNilSubmodule (N.map K.mkQ) := by
  rw [isNilSubmodule_iff] at hN ⊢
  intro y hy f hf
  rcases Submodule.mem_map.mp hy with ⟨n, hnN, rfl⟩
  have hr : LinearMap.range f ≤ (Submodule.span R {n}).map K.mkQ := by
    simpa [Submodule.map_span] using hf
  obtain ⟨g, hg_range, hg_comm⟩ :=
    hM.exists_lift_quotient_end K (Submodule.span R {n}) f hr
  obtain ⟨k, hk⟩ := hN n hnN g hg_range
  refine ⟨k, ?_⟩
  have hpow := comp_pow_eq_pow_comp K.mkQ g f hg_comm k
  rw [hk] at hpow
  ext m
  have hm := LinearMap.congr_fun hpow m
  simpa using hm.symm

/-- For a quasi-projective module `M` and fully invariant `K ≤ M`, the canonical projection
preserves nonempty `submoduleListProd`. -/
theorem IsQuasiProjective.map_mkQ_submoduleListProd (hM : IsQuasiProjective R M)
    {K : Submodule R M} (hK : K.IsFullyInvariant) :
    ∀ {As : List (Submodule R M)}, As ≠ [] →
      (submoduleListProd As).map K.mkQ = submoduleListProd (As.map (Submodule.map K.mkQ))
  | [], h => absurd rfl h
  | A :: As, _ => by
      simp only [List.map_cons, submoduleListProd_cons]
      induction As generalizing A with
      | nil => rfl
      | cons B Bs ih =>
          simp only [List.map_cons, List.foldl_cons]
          rw [← hM.map_mkQ_submoduleProd hK A B]
          exact ih (submoduleProd A B) (List.cons_ne_nil _ _)

/-- For a quasi-projective module `M` and fully invariant `K ≤ M`, the image of a locally
nilpotent submodule in `M ⧸ K` is locally nilpotent. -/
theorem IsQuasiProjective.isLocallyNilpotentSubmodule_map_mkQ (hM : IsQuasiProjective R M)
    {K N : Submodule R M} (hK : K.IsFullyInvariant) (hN : IsLocallyNilpotentSubmodule N) :
    IsLocallyNilpotentSubmodule (N.map K.mkQ) := by
  classical
  rw [isLocallyNilpotentSubmodule_iff] at hN ⊢
  intro F hF
  have hrep : ∀ y : F, ∃ x ∈ N, K.mkQ x = y.1 := fun y ↦ Submodule.mem_map.mp (hF y.2)
  choose rep hrepN hrep_eq using hrep
  let G : Finset M := F.attach.image rep
  have hG : (↑G : Set M) ⊆ (N : Set M) := by
    rintro x hx
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
    exact hrepN y
  obtain ⟨l, hl, hprod⟩ := hN G hG
  refine ⟨l, hl, fun L hlen hL ↦ ?_⟩
  let L' : List M := L.pmap (fun y hy ↦ rep ⟨y, hy⟩) hL
  have hL'_len : L'.length = l := by simp [L', hlen]
  have hL'_mem : ∀ x ∈ L', x ∈ G := by
    intro x hx
    rcases List.mem_pmap.mp hx with ⟨y, hy, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨y, hL y hy⟩, Finset.mem_attach _ _, rfl⟩
  have hL'_map : L'.map K.mkQ = L := by
    apply List.ext_getElem (by simp [L'])
    intro i hi₁ hi₂
    simp only [L', List.getElem_map, List.getElem_pmap]
    exact hrep_eq ⟨L[i], hL _ (List.getElem_mem hi₂)⟩
  have hne : (L'.map (fun x ↦ Submodule.span R {x})) ≠ [] := by
    intro hnil
    have h0 : L'.length = 0 := by simpa using congrArg List.length hnil
    omega
  have hmap_eq : L.map (fun y ↦ Submodule.span R {y}) =
      (L'.map (fun x ↦ Submodule.span R {x})).map (Submodule.map K.mkQ) := by
    rw [← hL'_map, List.map_map, List.map_map]
    congr 1
    ext x
    simp [Submodule.map_span]
  rw [hmap_eq, ← hM.map_mkQ_submoduleListProd hK hne, hprod L' hL'_len hL'_mem, Submodule.map_bot]

end QuotientsOfNilAndLocallyNilpotent

section Example34AndRemarks

/-- Every `ℤ`-linear endomorphism of `ℚ` with cyclic range is zero. -/
private theorem int_linearMap_rat_eq_zero_of_range_le_span (b : ℚ) (f : ℚ →ₗ[ℤ] ℚ)
    (hf : LinearMap.range f ≤ Submodule.span ℤ {b}) :
    f = 0 := by
  ext q
  simp only [LinearMap.zero_apply]
  rcases Submodule.mem_span_singleton.mp (hf (LinearMap.mem_range_self f q)) with ⟨k, hk⟩
  by_cases hb : b = 0
  · rw [← hk, hb, smul_zero]
  · by_contra hfq
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hk
      exact hfq hk.symm
    let m : ℕ := k.natAbs + 1
    have hm_pos : (0 : ℚ) < (m : ℚ) := by positivity
    have hq_eq : (m : ℤ) • (q / (m : ℚ)) = q := by
      rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ q hm_pos.ne']
    rcases Submodule.mem_span_singleton.mp
      (hf (LinearMap.mem_range_self f (q / (m : ℚ)))) with ⟨c, hc⟩
    have hkc : ((m : ℤ) * c) • b = k • b := by
      rw [mul_smul, hc, ← map_zsmul, hq_eq, hk]
    have hkc' : (m : ℤ) * c = k := by
      have h1 : (((m : ℤ) * c : ℤ) : ℚ) * b = (k : ℚ) * b := by
        simpa [zsmul_eq_mul] using hkc
      exact_mod_cast mul_right_cancel₀ hb h1
    have hdvd : m ∣ k.natAbs := by
      have h1 : (m : ℤ) ∣ k := ⟨c, hkc'.symm⟩
      exact Int.natCast_dvd.mp h1
    have hle : m ≤ k.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hk0) hdvd
    omega

/-- `ℚ` as a `ℤ`-module is locally nilpotent. -/
theorem isLocallyNilpotentSubmodule_top_int_rat :
    IsLocallyNilpotentSubmodule (⊤ : Submodule ℤ ℚ) := by
  rw [isLocallyNilpotentSubmodule_iff]
  intro F _
  refine ⟨2, by omega, fun L hlen _ ↦ ?_⟩
  rcases L with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen
  simp only [List.map_cons, List.map_nil, submoduleListProd_cons, List.foldl_cons, List.foldl_nil]
  rw [← le_bot_iff, submoduleProd_le_iff]
  intro f hf
  rw [int_linearMap_rat_eq_zero_of_range_le_span b f hf]
  simp

/-- Every positive power of `⊤` as a `ℤ`-submodule of `ℚ` equals `⊤`. -/
theorem submodulePow_top_int_rat (l : ℕ) (hl : 0 < l) :
    submodulePow (⊤ : Submodule ℤ ℚ) l = ⊤ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  induction k with
  | zero => exact submodulePow_one _
  | succ k ih =>
      rw [submodulePow_succ_succ, ih (Nat.succ_pos k), submoduleProd_self_top]

/-- `ℚ` as a `ℤ`-module is not a nilpotent submodule of itself. -/
theorem not_isNilpotentSubmodule_top_int_rat :
    ¬ IsNilpotentSubmodule (⊤ : Submodule ℤ ℚ) := by
  rw [isNilpotentSubmodule_iff]
  rintro ⟨l, hl, hbot⟩
  rw [submodulePow_top_int_rat l hl] at hbot
  have h1 : (1 : ℚ) ∈ (⊥ : Submodule ℤ ℚ) := hbot ▸ trivial
  simp at h1

section IdealBridge

variable {R : Type u} [Ring R]

/-- On `R` viewed as a left `R`-module, the submodule product coincides with ideal product. -/
theorem submoduleProd_eq_mul (I J : Ideal R) :
    submoduleProd I J = I * J := by
  apply le_antisymm
  · rw [submoduleProd_le_iff]
    intro f hf
    rintro _ ⟨a, haI, rfl⟩
    have hf1 : f 1 ∈ J := hf (LinearMap.mem_range_self f 1)
    have hfa : f a = a * f 1 := by
      simpa using (map_smul f a (1 : R))
    rw [hfa]
    exact Submodule.mul_mem_mul haI hf1
  · rw [Submodule.mul_le]
    intro a haI b hbJ
    let f : R →ₗ[R] R := LinearMap.mulRight R b
    have hf : LinearMap.range f ≤ J := by
      rintro _ ⟨r, rfl⟩
      exact J.mul_mem_left r hbJ
    exact apply_mem_submoduleProd hf haI

private theorem mul_listProd_mem_foldl {A : Ideal R} {x : R} (hx : x ∈ A) :
    ∀ L : List R,
      x * L.prod ∈ List.foldl submoduleProd A (L.map (fun y ↦ Submodule.span R {y}))
  | [] => by simpa using hx
  | y :: ys => by
      simp only [List.prod_cons, ← mul_assoc, List.map_cons, List.foldl_cons]
      have hxy : x * y ∈ submoduleProd A (Submodule.span R {y}) := by
        rw [submoduleProd_eq_mul]
        exact Submodule.mul_mem_mul hx (Submodule.subset_span rfl)
      exact mul_listProd_mem_foldl hxy ys

/-- Every left ideal that is a locally nilpotent submodule of `R` is a locally nilpotent ideal. -/
theorem isLocallyNilpotent_ideal_of_isLocallyNilpotentSubmodule {I : Ideal R}
    (hI : IsLocallyNilpotentSubmodule I) :
    I.IsLocallyNilpotent := by
  rw [isLocallyNilpotentSubmodule_iff] at hI
  rw [Ideal.isLocallyNilpotent_iff]
  intro F hF
  obtain ⟨l, hl, hprod⟩ := hI F hF
  refine ⟨l, fun L hlen hmem ↦ ?_⟩
  cases L with
  | nil => simp at hlen; omega
  | cons a as =>
      have h1 : (a :: as).prod ∈
          submoduleListProd ((a :: as).map (fun x ↦ Submodule.span R {x})) := by
        simp only [List.prod_cons, List.map_cons, submoduleListProd_cons]
        exact mul_listProd_mem_foldl (Submodule.subset_span rfl) as
      rw [hprod (a :: as) hlen hmem] at h1
      exact h1

end IdealBridge

section Remark36

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

private theorem pow_apply_mem_submodulePow {n : M} {f : Module.End R M}
    (hf : LinearMap.range f ≤ Submodule.span R {n}) :
    ∀ k : ℕ, (f ^ k) n ∈ submodulePow (Submodule.span R {n}) (k + 1)
  | 0 => by simp [submodulePow_one]
  | k + 1 => by
      have ih := pow_apply_mem_submodulePow hf k
      rw [pow_succ', mul_apply_eq_comp, submodulePow_succ_succ]
      exact apply_mem_submoduleProd hf ih

/-- Every locally nilpotent submodule is a nil-submodule. -/
theorem IsLocallyNilpotentSubmodule.isNilSubmodule {N : Submodule R M}
    (hN : IsLocallyNilpotentSubmodule N) :
    IsNilSubmodule N := by
  rw [isNilSubmodule_iff]
  intro n hn f hf
  obtain ⟨l, hl, hpow⟩ :=
    (isNilpotentSubmodule_iff _).mp (hN.isNilpotentSubmodule_span_singleton hn)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  have hkn : (f ^ k) n = 0 := by
    have hmem := pow_apply_mem_submodulePow hf k
    rw [hpow] at hmem
    exact hmem
  refine ⟨k + 1, ?_⟩
  ext m
  rcases Submodule.mem_span_singleton.mp (hf (LinearMap.mem_range_self f m)) with ⟨r, hr⟩
  rw [pow_succ, mul_apply_eq_comp, ← hr, map_smul, hkn, smul_zero, LinearMap.zero_apply]

/-- Every nilpotent submodule is locally nilpotent. -/
theorem IsNilpotentSubmodule.isLocallyNilpotentSubmodule {N : Submodule R M}
    (hN : IsNilpotentSubmodule N) :
    IsLocallyNilpotentSubmodule N := by
  rw [isNilpotentSubmodule_iff] at hN
  rw [isLocallyNilpotentSubmodule_iff]
  obtain ⟨l, hl, hpow⟩ := hN
  intro F hF
  refine ⟨l, hl, fun L hlen hmem ↦ ?_⟩
  have hle : List.Forall₂ (· ≤ ·)
      (L.map (fun x ↦ Submodule.span R {x})) (List.replicate l N) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [hlen], fun i hi₁ hi₂ ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_replicate]
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hF (hmem _ (List.getElem_mem _))))
  have hbot : submoduleListProd (L.map (fun x ↦ Submodule.span R {x})) ≤ ⊥ :=
    (submoduleListProd_mono hle).trans (by rw [submoduleListProd_replicate N hl, hpow])
  exact le_bot_iff.mp hbot

end Remark36

end Example34AndRemarks

section FiniteSumsAndLevitzkiRadical

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

private theorem IsCoprodProjective.foldl_submoduleProd_map_sup_le
    (hM : IsCoprodProjective R M) (Z : Submodule R M) :
    ∀ (X : Submodule R M) (As : List (Submodule R M × Submodule R M)),
      (∀ cs : List Bool, cs.length = As.length →
        List.foldl submoduleProd X
          (List.zipWith (fun b p ↦ if b then p.1 else p.2) cs As) ≤ Z) →
      List.foldl submoduleProd X (As.map (fun p ↦ p.1 ⊔ p.2)) ≤ Z
  | X, [], h => by
      simpa using h [] rfl
  | X, p :: As, h => by
      simp only [List.map_cons, List.foldl_cons, hM.submoduleProd_sup_right,
        foldl_submoduleProd_sup_left]
      refine sup_le ?_ ?_
      · exact hM.foldl_submoduleProd_map_sup_le Z (submoduleProd X p.1) As fun cs hlen ↦ by
          simpa using h (true :: cs) (by simp [hlen])
      · exact hM.foldl_submoduleProd_map_sup_le Z (submoduleProd X p.2) As fun cs hlen ↦ by
          simpa using h (false :: cs) (by simp [hlen])

private theorem IsCoprodProjective.submoduleListProd_map_sup_le
    (hM : IsCoprodProjective R M) {As : List (Submodule R M × Submodule R M)} (hne : As ≠ [])
    {Z : Submodule R M}
    (h : ∀ cs : List Bool, cs.length = As.length →
      submoduleListProd (List.zipWith (fun b p ↦ if b then p.1 else p.2) cs As) ≤ Z) :
    submoduleListProd (As.map (fun p ↦ p.1 ⊔ p.2)) ≤ Z := by
  cases As with
  | nil => exact absurd rfl hne
  | cons p As =>
      simp only [List.map_cons, submoduleListProd_cons, foldl_submoduleProd_sup_left]
      refine sup_le ?_ ?_
      · exact hM.foldl_submoduleProd_map_sup_le Z p.1 As fun cs hlen ↦ by
          simpa [submoduleListProd_cons] using h (true :: cs) (by simp [hlen])
      · exact hM.foldl_submoduleProd_map_sup_le Z p.2 As fun cs hlen ↦ by
          simpa [submoduleListProd_cons] using h (false :: cs) (by simp [hlen])

private theorem filter_true_add_filter_false_length (cs : List Bool) :
    (cs.filter (· == true)).length + (cs.filter (· == false)).length = cs.length := by
  induction cs with
  | nil => simp
  | cons b cs ih =>
      cases b <;>
        simp only [List.filter_cons, beq_self_eq_true, Bool.false_eq_true, Bool.true_eq_false,
          List.length_cons, ↓reduceIte, beq_iff_eq] <;>
        omega

private theorem sublist_take_of_le {α : Type*} (n : ℕ) (L : List α) :
    List.Sublist (L.take n) L := by
  conv_rhs => rw [← List.take_append_drop n L]
  exact List.sublist_append_left (L.take n) (L.drop n)

/-- In an `M^(Λ)`-projective module, the sum of two nilpotent submodules is nilpotent. -/
theorem IsCoprodProjective.isNilpotentSubmodule_sup (hM : IsCoprodProjective R M)
    {K L : Submodule R M} (hK : IsNilpotentSubmodule K) (hL : IsNilpotentSubmodule L) :
    IsNilpotentSubmodule (K ⊔ L) := by
  rw [isNilpotentSubmodule_iff] at hK hL ⊢
  obtain ⟨l₁, hl₁, hKl₁⟩ := hK
  obtain ⟨l₂, hl₂, hLl₂⟩ := hL
  refine ⟨l₁ + l₂, by omega, ?_⟩
  rw [← submoduleListProd_replicate (K ⊔ L) (by omega), ← le_bot_iff]
  have hmap : List.replicate (l₁ + l₂) (K ⊔ L) =
      (List.replicate (l₁ + l₂) (K, L)).map (fun p ↦ p.1 ⊔ p.2) := by
    simp [List.map_replicate]
  rw [hmap]
  have hne : (List.replicate (l₁ + l₂) (K, L)) ≠ [] := by
    intro h0
    have := congrArg List.length h0
    simp at this
    omega
  refine hM.submoduleListProd_map_sup_le hne fun cs hlen ↦ le_of_eq ?_
  have hcs_len : cs.length = l₁ + l₂ := by simpa using hlen
  have hzip : List.zipWith (fun b (p : Submodule R M × Submodule R M) ↦ if b then p.1 else p.2)
      cs (List.replicate (l₁ + l₂) (K, L)) = cs.map (fun b ↦ if b then K else L) := by
    apply List.ext_getElem (by simp [hcs_len])
    intro i hi₁ hi₂
    simp
  rw [hzip]
  have hsum := filter_true_add_filter_false_length cs
  by_cases h1 : l₁ ≤ (cs.filter (· == true)).length
  · let ct := (cs.filter (· == true)).take l₁
    have hsub : List.Sublist ct cs :=
      (sublist_take_of_le l₁ _).trans (List.filter_sublist)
    have hct_len : ct.length = l₁ := by rw [List.length_take, min_eq_left h1]
    have hct_map : ct.map (fun b ↦ if b then K else L) = List.replicate l₁ K := by
      apply List.ext_getElem (by simp [hct_len])
      intro i hi₁ hi₂
      have hi : i < ct.length := by simpa using hi₁
      have hmem : ct[i] ∈ cs.filter (· == true) := List.mem_of_mem_take (List.getElem_mem hi)
      have htrue : ct[i] = true := by simpa using (List.mem_filter.mp hmem).2
      simp [htrue]
    have hsub' : List.Sublist (List.replicate l₁ K) (cs.map (fun b ↦ if b then K else L)) := by
      rw [← hct_map]
      exact hsub.map _
    have hne' : List.replicate l₁ K ≠ [] := by
      intro h0; have := congrArg List.length h0; simp at this; omega
    exact hM.submoduleListProd_eq_bot_of_sublist hsub' hne'
      (by rw [submoduleListProd_replicate K hl₁, hKl₁])
  · have h2 : l₂ ≤ (cs.filter (· == false)).length := by omega
    let cf := (cs.filter (· == false)).take l₂
    have hsub : List.Sublist cf cs :=
      (sublist_take_of_le l₂ _).trans (List.filter_sublist)
    have hcf_len : cf.length = l₂ := by rw [List.length_take, min_eq_left h2]
    have hcf_map : cf.map (fun b ↦ if b then K else L) = List.replicate l₂ L := by
      apply List.ext_getElem (by simp [hcf_len])
      intro i hi₁ hi₂
      have hi : i < cf.length := by simpa using hi₁
      have hmem : cf[i] ∈ cs.filter (· == false) := List.mem_of_mem_take (List.getElem_mem hi)
      have hfalse : cf[i] = false := by simpa using (List.mem_filter.mp hmem).2
      simp [hfalse]
    have hsub' : List.Sublist (List.replicate l₂ L) (cs.map (fun b ↦ if b then K else L)) := by
      rw [← hcf_map]
      exact hsub.map _
    have hne' : List.replicate l₂ L ≠ [] := by
      intro h0; have := congrArg List.length h0; simp at this; omega
    exact hM.submoduleListProd_eq_bot_of_sublist hsub' hne'
      (by rw [submoduleListProd_replicate L hl₂, hLl₂])

/-- Every finitely generated locally nilpotent submodule of an `M^(Λ)`-projective module is
nilpotent. -/
theorem IsCoprodProjective.isNilpotentSubmodule_of_fg_of_isLocallyNilpotent
    (hM : IsCoprodProjective R M) {N : Submodule R M} (hfg : N.FG)
    (hN : IsLocallyNilpotentSubmodule N) :
    IsNilpotentSubmodule N := by
  classical
  rcases hfg with ⟨s, rfl⟩
  induction s using Finset.induction_on with
  | empty =>
      simpa using isNilpotentSubmodule_bot (R := R) (M := M)
  | @insert a s ha ih =>
      rw [Finset.coe_insert, Submodule.span_insert] at hN ⊢
      have ha_loc : IsLocallyNilpotentSubmodule (Submodule.span R {a}) :=
        hN.mono le_sup_left
      have hs_loc : IsLocallyNilpotentSubmodule (Submodule.span R (s : Set M)) :=
        hN.mono le_sup_right
      exact hM.isNilpotentSubmodule_sup
        (ha_loc.isNilpotentSubmodule_span_singleton (Submodule.subset_span rfl))
        (ih hs_loc)

/-- In an `M^(Λ)`-projective module, the sum of two locally nilpotent submodules is locally
nilpotent. -/
theorem IsCoprodProjective.isLocallyNilpotentSubmodule_sup (hM : IsCoprodProjective R M)
    {N L : Submodule R M} (hN : IsLocallyNilpotentSubmodule N)
    (hL : IsLocallyNilpotentSubmodule L) :
    IsLocallyNilpotentSubmodule (N ⊔ L) := by
  classical
  rw [isLocallyNilpotentSubmodule_iff] at hN hL ⊢
  intro F hF
  have hdecomp : ∀ x : F, ∃ y ∈ N, ∃ z ∈ L, y + z = x.1 := fun x ↦
    Submodule.mem_sup.mp (hF x.2)
  choose yn hyn zl hzl hadd using hdecomp
  let FN : Finset M := F.attach.image yn
  let FL : Finset M := F.attach.image zl
  have hFN : (↑FN : Set M) ⊆ (N : Set M) := by
    rintro x hx; rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact hyn a
  have hFL : (↑FL : Set M) ⊆ (L : Set M) := by
    rintro x hx; rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact hzl a
  obtain ⟨lN, hlN, hprodN⟩ := hN FN hFN
  obtain ⟨lL, hlL, hprodL⟩ := hL FL hFL
  refine ⟨lN + lL, by omega, fun xs hlen hxs ↦ ?_⟩
  let xs' : List F := xs.pmap (fun x hx ↦ ⟨x, hx⟩) hxs
  have hxs'_len : xs'.length = lN + lL := by simp [xs', hlen]
  let pairs : List (Submodule R M × Submodule R M) :=
    xs'.map (fun x ↦ (Submodule.span R {yn x}, Submodule.span R {zl x}))
  have hle_pairs : List.Forall₂ (· ≤ ·) (xs.map (fun x ↦ Submodule.span R {x}))
      (pairs.map (fun p ↦ p.1 ⊔ p.2)) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [pairs, xs'], fun i hi₁ hi₂ ↦ ?_⟩
    have hi : i < xs.length := by simpa using hi₁
    simp only [List.get_eq_getElem, List.getElem_map, pairs, xs', List.getElem_pmap]
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have hxi : yn ⟨xs[i], hxs xs[i] (List.getElem_mem hi)⟩ +
        zl ⟨xs[i], hxs xs[i] (List.getElem_mem hi)⟩ = xs[i] :=
      hadd ⟨xs[i], hxs xs[i] (List.getElem_mem hi)⟩
    have hmem : yn ⟨xs[i], hxs xs[i] (List.getElem_mem hi)⟩ +
        zl ⟨xs[i], hxs xs[i] (List.getElem_mem hi)⟩ ∈
        Submodule.span R {yn ⟨xs[i], hxs xs[i] (List.getElem_mem hi)⟩} ⊔
          Submodule.span R {zl ⟨xs[i], hxs xs[i] (List.getElem_mem hi)⟩} :=
      Submodule.add_mem_sup (Submodule.subset_span rfl) (Submodule.subset_span rfl)
    rwa [hxi] at hmem
  rw [← le_bot_iff]
  refine (submoduleListProd_mono hle_pairs).trans ?_
  have hpairs_ne : pairs ≠ [] := by
    intro h0; have := congrArg List.length h0; simp [pairs, hxs'_len] at this; omega
  refine hM.submoduleListProd_map_sup_le hpairs_ne fun cs hclen ↦ le_of_eq ?_
  have hcs_len : cs.length = lN + lL := by simpa [pairs, hxs'_len] using hclen
  let zipped := List.zip cs xs'
  have hzip_len : zipped.length = lN + lL := by simp [zipped, hcs_len, hxs'_len]
  have hzip_eq : List.zipWith (fun b (p : Submodule R M × Submodule R M) ↦ if b then p.1 else p.2)
      cs pairs = zipped.map (fun p ↦ if p.1 then Submodule.span R {yn p.2}
        else Submodule.span R {zl p.2}) := by
    apply List.ext_getElem (by simp [zipped, pairs, hcs_len, hxs'_len])
    intro i hi₁ hi₂
    simp [zipped, pairs]
  rw [hzip_eq]
  have hsum := filter_true_add_filter_false_length cs
  have hfst_len : ∀ b : Bool, (zipped.filter (fun p ↦ p.1 == b)).length =
      (cs.filter (· == b)).length := by
    intro b
    have hmap_fst : zipped.map Prod.fst = cs := List.map_fst_zip (by omega)
    rw [← hmap_fst, List.filter_map, List.length_map]
    rfl
  by_cases h1 : lN ≤ (cs.filter (· == true)).length
  · let sub := (zipped.filter (fun p ↦ p.1 == true)).take lN
    have hsub_len : sub.length = lN := by
      rw [List.length_take, hfst_len true, min_eq_left h1]
    have hsub_sub : List.Sublist sub zipped :=
      (sublist_take_of_le lN _).trans List.filter_sublist
    have hsub_map : sub.map (fun p ↦ if p.1 then Submodule.span R {yn p.2}
        else Submodule.span R {zl p.2}) =
        (sub.map (fun p ↦ yn p.2)).map (fun x ↦ Submodule.span R {x}) := by
      rw [List.map_map]
      apply List.ext_getElem (by simp)
      intro i hi₁ hi₂
      have hi : i < sub.length := by simpa using hi₁
      have hmem : sub[i] ∈ zipped.filter (fun p ↦ p.1 == true) :=
        List.mem_of_mem_take (List.getElem_mem hi)
      have htrue : sub[i].1 = true := by simpa using (List.mem_filter.mp hmem).2
      simp [htrue]
    have hne' : ((sub.map (fun p ↦ yn p.2)).map (fun x ↦ Submodule.span R {x})) ≠ [] := by
      intro h0; have := congrArg List.length h0; simp [hsub_len] at this; omega
    have hbot : submoduleListProd
        ((sub.map (fun p ↦ yn p.2)).map (fun x ↦ Submodule.span R {x})) = ⊥ :=
      hprodN _ (by simp [hsub_len]) fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
        exact Finset.mem_image.mpr ⟨p.2, Finset.mem_attach _ _, rfl⟩
    exact hM.submoduleListProd_eq_bot_of_sublist (hsub_map ▸ hsub_sub.map _) hne' hbot
  · have h2 : lL ≤ (cs.filter (· == false)).length := by omega
    let sub := (zipped.filter (fun p ↦ p.1 == false)).take lL
    have hsub_len : sub.length = lL := by
      rw [List.length_take, hfst_len false, min_eq_left h2]
    have hsub_sub : List.Sublist sub zipped :=
      (sublist_take_of_le lL _).trans List.filter_sublist
    have hsub_map : sub.map (fun p ↦ if p.1 then Submodule.span R {yn p.2}
        else Submodule.span R {zl p.2}) =
        (sub.map (fun p ↦ zl p.2)).map (fun x ↦ Submodule.span R {x}) := by
      rw [List.map_map]
      apply List.ext_getElem (by simp)
      intro i hi₁ hi₂
      have hi : i < sub.length := by simpa using hi₁
      have hmem : sub[i] ∈ zipped.filter (fun p ↦ p.1 == false) :=
        List.mem_of_mem_take (List.getElem_mem hi)
      have hfalse : sub[i].1 = false := by simpa using (List.mem_filter.mp hmem).2
      simp [hfalse]
    have hne' : ((sub.map (fun p ↦ zl p.2)).map (fun x ↦ Submodule.span R {x})) ≠ [] := by
      intro h0; have := congrArg List.length h0; simp [hsub_len] at this; omega
    have hbot : submoduleListProd
        ((sub.map (fun p ↦ zl p.2)).map (fun x ↦ Submodule.span R {x})) = ⊥ :=
      hprodL _ (by simp [hsub_len]) fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
        exact Finset.mem_image.mpr ⟨p.2, Finset.mem_attach _ _, rfl⟩
    exact hM.submoduleListProd_eq_bot_of_sublist (hsub_map ▸ hsub_sub.map _) hne' hbot

private theorem IsCoprodProjective.isLocallyNilpotentSubmodule_finset_sup
    (hM : IsCoprodProjective R M) {α : Type*} (s : Finset α) (f : α → Submodule R M)
    (hf : ∀ a ∈ s, IsLocallyNilpotentSubmodule (f a)) :
    IsLocallyNilpotentSubmodule (s.sup f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using isLocallyNilpotentSubmodule_bot (R := R) (M := M)
  | @insert a s ha ih =>
      rw [Finset.sup_insert]
      exact hM.isLocallyNilpotentSubmodule_sup (hf a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- For an `M^(Λ)`-projective module `M`, the sum `𝔏(M)` of all locally nilpotent submodules is
itself locally nilpotent. -/
theorem IsCoprodProjective.isLocallyNilpotentSubmodule_levitzkiRadical
    (hM : IsCoprodProjective R M) :
    IsLocallyNilpotentSubmodule (levitzkiRadical R M) := by
  classical
  rw [isLocallyNilpotentSubmodule_iff]
  let S : Set (Submodule R M) := {N : Submodule R M | IsLocallyNilpotentSubmodule N}
  have hne : S.Nonempty := ⟨⊥, isLocallyNilpotentSubmodule_bot⟩
  have hdir : DirectedOn (· ≤ ·) S := fun A hA B hB ↦
    ⟨A ⊔ B, hM.isLocallyNilpotentSubmodule_sup hA hB, le_sup_left, le_sup_right⟩
  intro F hF
  rw [levitzkiRadical_def] at hF
  have hmem : ∀ x : F, ∃ N ∈ S, x.1 ∈ N := fun x ↦
    (Submodule.mem_sSup_of_directed hne hdir).mp (hF x.2)
  choose Nx hNxS hxNx using hmem
  let K : Submodule R M := F.attach.sup Nx
  have hK : IsLocallyNilpotentSubmodule K :=
    hM.isLocallyNilpotentSubmodule_finset_sup F.attach Nx (fun x _ ↦ hNxS x)
  have hFK : (↑F : Set M) ⊆ (K : Set M) := by
    intro x hx
    exact (Finset.le_sup (f := Nx) (Finset.mem_attach F ⟨x, hx⟩)) (hxNx ⟨x, hx⟩)
  exact (isLocallyNilpotentSubmodule_iff K).mp hK F hFK

private theorem IsCoprodProjective.submoduleListProd_map_append_singleton_le
    (hM : IsCoprodProjective R M) (f : M →ₗ[R] M) (C : Submodule R M) :
    ∀ {As : List (Submodule R M)}, As ≠ [] →
      submoduleListProd (As.map (Submodule.map f) ++ [C]) ≤
        submoduleListProd (As ++ [C])
  | [], h => absurd rfl h
  | [A], _ => by
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        submoduleListProd_cons, List.foldl_cons, List.foldl_nil]
      exact submoduleProd_map_left_le A C f
  | A :: B :: As, _ => by
      have hne1 : (B :: As).map (Submodule.map f) ++ [C] ≠ [] := by simp
      have hne2 : (B :: As) ++ [C] ≠ [] := by simp
      rw [List.map_cons, List.cons_append, List.cons_append,
        hM.submoduleListProd_cons_of_ne_nil (A.map f) hne1,
        hM.submoduleListProd_cons_of_ne_nil A hne2]
      exact (submoduleProd_map_left_le A _ f).trans
        (submoduleProd_mono_right A
          (hM.submoduleListProd_map_append_singleton_le f C (List.cons_ne_nil B As)))

/-- For an `M^(Λ)`-projective module `M`, the Levitzki radical `𝔏(M)` is fully invariant. -/
theorem IsCoprodProjective.isFullyInvariant_levitzkiRadical (hM : IsCoprodProjective R M) :
    (levitzkiRadical R M).IsFullyInvariant := by
  classical
  intro f
  rw [← Submodule.map_le_iff_le_comap]
  conv_rhs => rw [levitzkiRadical_def]
  refine le_sSup ?_
  change IsLocallyNilpotentSubmodule ((levitzkiRadical R M).map f)
  rw [isLocallyNilpotentSubmodule_iff]
  intro F hF
  have hrep : ∀ y : F, ∃ m ∈ levitzkiRadical R M, f m = y.1 := fun y ↦
    Submodule.mem_map.mp (hF y.2)
  choose rep hrepL hrep_eq using hrep
  let G : Finset M := F.attach.image rep
  have hG : (↑G : Set M) ⊆ (levitzkiRadical R M : Set M) := by
    rintro x hx; rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact hrepL y
  obtain ⟨l, hl, hprod⟩ :=
    (isLocallyNilpotentSubmodule_iff _).mp hM.isLocallyNilpotentSubmodule_levitzkiRadical G hG
  refine ⟨l + 1, by omega, fun L hlen hL ↦ ?_⟩
  have hL_ne : L ≠ [] := by intro h0; subst h0; simp at hlen
  let L_init := L.dropLast
  let y_last := L.getLast hL_ne
  have hL_eq : L = L_init ++ [y_last] := (List.dropLast_append_getLast hL_ne).symm
  have hinit_len : L_init.length = l := by simp [L_init, hlen]
  have hinit_mem : ∀ y ∈ L_init, y ∈ F := fun y hy ↦ hL y (List.mem_of_mem_dropLast hy)
  let X_init : List M := L_init.pmap (fun y hy ↦ rep ⟨y, hy⟩) hinit_mem
  have hX_len : X_init.length = l := by simp [X_init, hinit_len]
  have hX_mem : ∀ x ∈ X_init, x ∈ G := by
    intro x hx
    rcases List.mem_pmap.mp hx with ⟨y, hy, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨y, hinit_mem y hy⟩, Finset.mem_attach _ _, rfl⟩
  have hX_map : X_init.map f = L_init := by
    apply List.ext_getElem (by simp [X_init])
    intro i hi₁ hi₂
    simp only [X_init, List.getElem_map, List.getElem_pmap]
    exact hrep_eq ⟨L_init[i], hinit_mem _ (List.getElem_mem hi₂)⟩
  let As : List (Submodule R M) := X_init.map (fun x ↦ Submodule.span R {x})
  have hAs_ne : As ≠ [] := by
    intro h0; have := congrArg List.length h0; simp [As, hX_len] at this; omega
  have hL_spans : L.map (fun y ↦ Submodule.span R {y}) =
      As.map (Submodule.map f) ++ [Submodule.span R {y_last}] := by
    rw [hL_eq, List.map_append, List.map_singleton, ← hX_map, List.map_map]
    congr 1
    simp only [As, List.map_map]
    congr 1
    ext x
    simp [Submodule.map_span]
  rw [hL_spans, ← le_bot_iff]
  refine (hM.submoduleListProd_map_append_singleton_le f (Submodule.span R {y_last}) hAs_ne).trans
    ?_
  rw [hM.submoduleListProd_append hAs_ne (List.cons_ne_nil _ _),
    hprod X_init hX_len hX_mem, submoduleProd_bot_left]

private theorem IsCoprodProjective.submoduleListProd_chunk_le (hM : IsCoprodProjective R M)
    {A : Submodule R M} {l : ℕ} (hl : 0 < l) :
    ∀ {k : ℕ} (_ : 0 < k) (As : List (Submodule R M)),
      As.length = l * k →
      (∀ Bs : List (Submodule R M), Bs.length = l → (∀ B ∈ Bs, B ∈ As) →
        submoduleListProd Bs ≤ A) →
      submoduleListProd As ≤ submodulePow A k
  | 1, _, As, hlen, hchunk => by
      simp only [mul_one, submodulePow_one] at hlen ⊢
      exact hchunk As hlen fun B hB ↦ hB
  | k + 2, _, As, hlen, hchunk => by
      have hsplit : As = As.take (l * (k + 1)) ++ As.drop (l * (k + 1)) :=
        (List.take_append_drop _ As).symm
      have h1_len : (As.take (l * (k + 1))).length = l * (k + 1) := by
        rw [List.length_take, hlen, min_eq_left]
        nlinarith
      have h2_len : (As.drop (l * (k + 1))).length = l := by
        rw [List.length_drop, hlen]
        have : l * (k + 2) = l * (k + 1) + l := by ring
        omega
      have h1_ne : As.take (l * (k + 1)) ≠ [] := by
        intro h0; have := congrArg List.length h0; rw [h1_len] at this; simp at this; omega
      have h2_ne : As.drop (l * (k + 1)) ≠ [] := by
        intro h0; have := congrArg List.length h0; rw [h2_len] at this; simp at this; omega
      rw [hsplit, hM.submoduleListProd_append h1_ne h2_ne, submodulePow_succ_succ]
      refine submoduleProd_mono ?_ ?_
      · exact hM.submoduleListProd_chunk_le hl (Nat.succ_pos k) (As.take (l * (k + 1))) h1_len
          fun Bs hBlen hBmem ↦ hchunk Bs hBlen fun B hB ↦ List.mem_of_mem_take (hBmem B hB)
      · exact hchunk (As.drop (l * (k + 1))) h2_len fun B hB ↦ List.mem_of_mem_drop hB

/-- If `M` is `M^(Λ)`-projective and `𝔏(M)` is nilpotent, then `𝔏(M ⧸ 𝔏(M)) = ⊥`. -/
theorem IsCoprodProjective.levitzkiRadical_quotient_eq_bot_of_isNilpotent
    (hM : IsCoprodProjective R M) (hL : IsNilpotentSubmodule (levitzkiRadical R M)) :
    levitzkiRadical R (M ⧸ levitzkiRadical R M) = ⊥ := by
  classical
  let L : Submodule R M := levitzkiRadical R M
  have hL_fi : L.IsFullyInvariant := hM.isFullyInvariant_levitzkiRadical
  obtain ⟨k, hk, hLk⟩ := (isNilpotentSubmodule_iff _).mp hL
  change levitzkiRadical R (M ⧸ L) = ⊥
  rw [levitzkiRadical_def, ← le_bot_iff, sSup_le_iff]
  intro Q hQ
  let K : Submodule R M := Q.comap L.mkQ
  have hK_loc : IsLocallyNilpotentSubmodule K := by
    rw [isLocallyNilpotentSubmodule_iff]
    intro F hF
    let FQ : Finset (M ⧸ L) := F.image L.mkQ
    have hFQ : (↑FQ : Set (M ⧸ L)) ⊆ (Q : Set (M ⧸ L)) := by
      rintro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hxF, rfl⟩
      exact hF hxF
    obtain ⟨l, hl, hprodQ⟩ := (isLocallyNilpotentSubmodule_iff Q).mp hQ FQ hFQ
    refine ⟨l * k, Nat.mul_pos hl hk, fun xs hlen hxs ↦ ?_⟩
    rw [← le_bot_iff, ← hLk]
    refine hM.submoduleListProd_chunk_le hl hk (xs.map (fun x ↦ Submodule.span R {x}))
      (by simp [hlen]) fun Bs hBlen hBmem ↦ ?_
    have hlift : ∀ B ∈ Bs, ∃ x ∈ F, B = Submodule.span R {x} := by
      intro B hB
      rcases List.mem_map.mp (hBmem B hB) with ⟨x, hx, rfl⟩
      exact ⟨x, hxs x hx, rfl⟩
    let ys : List M := Bs.pmap (fun B hB ↦ (hlift B hB).choose) (fun B hB ↦ hB)
    have hys_len : ys.length = l := by simp [ys, hBlen]
    have hys_mem : ∀ x ∈ ys, x ∈ F := by
      intro x hx
      rcases List.mem_pmap.mp hx with ⟨B, hB, rfl⟩
      exact (hlift B hB).choose_spec.1
    have hBs_eq : Bs = ys.map (fun x ↦ Submodule.span R {x}) := by
      apply List.ext_getElem (by simp [ys])
      intro i hi₁ hi₂
      simp only [List.getElem_map, ys, List.getElem_pmap]
      exact (hlift Bs[i] (List.getElem_mem hi₁)).choose_spec.2
    have hBs_ne : Bs ≠ [] := by
      intro h0; subst h0; simp at hBlen; omega
    have hmap_bot : (submoduleListProd Bs).map L.mkQ = ⊥ := by
      rw [hM.isQuasiProjective.map_mkQ_submoduleListProd hL_fi hBs_ne, hBs_eq, List.map_map]
      have hspan_eq : Bs.map (Submodule.map L.mkQ) =
          (ys.map L.mkQ).map (fun y ↦ Submodule.span R {y}) := by
        rw [hBs_eq, List.map_map, List.map_map]
        congr 1; ext x; simp [Submodule.map_span]
      rw [← List.map_map, ← hBs_eq, hspan_eq]
      exact hprodQ (ys.map L.mkQ) (by simp [hys_len]) fun y hy ↦ by
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact Finset.mem_image_of_mem L.mkQ (hys_mem x hx)
    intro z hz
    have hmk : L.mkQ z = 0 := by
      have : L.mkQ z ∈ (⊥ : Submodule R (M ⧸ L)) := hmap_bot ▸ Submodule.mem_map_of_mem hz
      exact this
    exact (Submodule.Quotient.mk_eq_zero L).mp hmk
  have hKL : K ≤ L := by
    change K ≤ levitzkiRadical R M
    rw [levitzkiRadical_def]
    exact le_sSup hK_loc
  intro q hq
  obtain ⟨m, rfl⟩ := L.mkQ_surjective q
  have hm : m ∈ L := hKL hq
  exact (Submodule.Quotient.mk_eq_zero L).mpr hm

/-- If `M` is `M^(Λ)`-projective and `𝔏(M)` is nilpotent, then `𝔏(M)` is a semiprime
submodule. -/
theorem IsCoprodProjective.isSemiprimeSubmodule_levitzkiRadical_of_isNilpotent
    (hM : IsCoprodProjective R M) (hL : IsNilpotentSubmodule (levitzkiRadical R M)) :
    IsSemiprimeSubmodule (levitzkiRadical R M) := by
  let L := levitzkiRadical R M
  have hL_fi : L.IsFullyInvariant := hM.isFullyInvariant_levitzkiRadical
  rw [isSemiprimeSubmodule_iff]
  refine ⟨hL_fi, fun N _ hNN ↦ ?_⟩
  have hsq : submoduleProd (N.map L.mkQ) (N.map L.mkQ) = ⊥ := by
    rw [← hM.isQuasiProjective.epiproduct hL_fi N, ← le_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero L).mpr (hNN hx)
  have hnil : IsNilpotentSubmodule (N.map L.mkQ) :=
    (isNilpotentSubmodule_iff _).mpr
      ⟨2, by omega, by simpa [submodulePow_succ_succ, submodulePow_one] using hsq⟩
  have hle : N.map L.mkQ ≤ levitzkiRadical R (M ⧸ L) := by
    rw [levitzkiRadical_def]
    exact le_sSup hnil.isLocallyNilpotentSubmodule
  rw [hM.levitzkiRadical_quotient_eq_bot_of_isNilpotent hL] at hle
  intro x hx
  have hx0 : L.mkQ x = 0 := hle (Submodule.mem_map_of_mem hx)
  exact (Submodule.Quotient.mk_eq_zero L).mp hx0

/-- For any `N ≤ M` and `k ≥ 1`, `(N_M M)^k = (N^k)_M M` when `M` is `M^(Λ)`-projective. -/
theorem IsCoprodProjective.submodulePow_submoduleProd_top (hM : IsCoprodProjective R M)
    (N : Submodule R M) :
    ∀ {k : ℕ}, 0 < k → submodulePow (submoduleProd N ⊤) k = submoduleProd (submodulePow N k) ⊤
  | 1, _ => by rw [submodulePow_one, submodulePow_one]
  | k + 2, _ => by
      rw [submodulePow_succ_succ, hM.submodulePow_submoduleProd_top N (Nat.succ_pos k),
        submoduleProd_top_left, ← hM.submoduleProd_assoc, submodulePow_succ_succ]

/-- If `P` is a semiprime submodule of an `M^(Λ)`-projective module `M` and `A` is fully invariant
with `A^l ≤ P` (`l > 0`), then `A ≤ P`. -/
theorem IsCoprodProjective.le_of_isSemiprimeSubmodule_of_pow_le
    (hM : IsCoprodProjective R M) {P A : Submodule R M} (hP : IsSemiprimeSubmodule P)
    (hA : A.IsFullyInvariant) {l : ℕ} (hl : 0 < l) (hle : submodulePow A l ≤ P) :
    A ≤ P := by
  have h2pow : ∀ m : ℕ, submodulePow A (2 ^ m) ≤ P → A ≤ P := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        intro h
        have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
        have hsq : submoduleProd (submodulePow A (2 ^ m)) (submodulePow A (2 ^ m)) ≤ P := by
          rw [← hM.submodulePow_add A hpos hpos, ← two_mul, ← pow_succ']
          exact h
        exact ih (((isSemiprimeSubmodule_iff P).mp hP).2 (isFullyInvariant_submodulePow hA (2 ^ m))
          hsq)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, l ≤ 2 ^ m := ⟨l, Nat.le_of_lt (Nat.lt_two_pow_self)⟩
  exact h2pow m ((hM.submodulePow_anti A hl hm).trans hle)

/-- An `M^(Λ)`-projective module `M` is semiprime if and only if `𝔏(M) = ⊥`. -/
theorem IsCoprodProjective.isSemiprimeModule_iff_levitzkiRadical_eq_bot
    (hM : IsCoprodProjective R M) :
    IsSemiprimeModule R M ↔ levitzkiRadical R M = ⊥ := by
  rw [isSemiprimeModule_iff]
  constructor
  · intro hsp
    rw [← le_bot_iff]
    intro n hn
    obtain ⟨l, hl, hpow⟩ := (isNilpotentSubmodule_iff _).mp
      (hM.isLocallyNilpotentSubmodule_levitzkiRadical.isNilpotentSubmodule_span_singleton hn)
    let A := submoduleProd (Submodule.span R {n}) ⊤
    have hA_pow : submodulePow A l = ⊥ := by
      rw [hM.submodulePow_submoduleProd_top _ hl, hpow, submoduleProd_bot_left]
    have hA_le : A ≤ ⊥ :=
      hM.le_of_isSemiprimeSubmodule_of_pow_le hsp (isFullyInvariant_submoduleProd_top _) hl
        hA_pow.le
    exact hA_le (le_submoduleProd_top _ (Submodule.subset_span rfl))
  · intro hbot
    have hnil : IsNilpotentSubmodule (levitzkiRadical R M) := by
      rw [hbot]; exact isNilpotentSubmodule_bot
    have hsp := hM.isSemiprimeSubmodule_levitzkiRadical_of_isNilpotent hnil
    rwa [hbot] at hsp

end FiniteSumsAndLevitzkiRadical

end Papers.arxiv_2109_14043
