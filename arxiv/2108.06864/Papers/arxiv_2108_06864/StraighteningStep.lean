module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew R. Linshaw, Bailin Song, "Standard
   monomials and invariant theory for arc spaces I: general linear group", arXiv:2108.06864,
   https://arxiv.org/abs/2108.06864, DOI: https://doi.org/10.1142/s021919972350013x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06864.TwoFactorStraightening

/-!
# Fiber-Maximal Adjacent-Pair Straightening Step

The fiber-maximal adjacent-pair straightening step in $\mathfrak{R}^{p,q}$ (Lemma 7.2) under
standard Lean axioms:

1. **Boundary shifted-dominance bounds and side-condition alternation**:
   `orderEmbShift_le_boundary`, inclusion-exclusion cancellation over prefix/suffix side modes,
   and shifted-dominance preservation across lower-factor replacements.
2. **Fiber-maximal straightening step**:
   bihomogeneous straightening `straightening_step_bihomog` into `straightSpan E J_a J_b` and its
   explicit existential decomposition `exists_sum_lt_or_not_isGreaterThan`.

## Main declarations

- `Papers.«arxiv-2108.06864».straightSpan`,
  `Papers.«arxiv-2108.06864».straightening_step_bihomog`,
  `Papers.«arxiv-2108.06864».exists_sum_lt_or_not_isGreaterThan`

## Source correspondence

- Andrew R. Linshaw and Bailin Song, *Standard monomials and invariant theory for arc spaces I:
  general linear group*, `arXiv:2108.06864v4` (`main.tex`,
  Section 7 / `section:proof2.5`):
  - Lemma 7.2 (`lemma:straight1`, `main.tex` lines 1133–1530):
    `straightening_step_bihomog`, `exists_sum_lt_or_not_isGreaterThan`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_06864

open scoped Matrix Function

/-! ### 1. Fiber-maximal straightening step (Lemma 7.2) -/

section StraighteningStepSection

/-- Bidegree-preserving straightening submodule spanned by `bihomogPrecedingSpan ℤ ... [J_a]`
and products $K \cdot w$ with $K$ not greater than $E$. -/
noncomputable def straightSpan {p q : ℕ} (E : ArcElemSeq p q) (J_a J_b : ArcMinorSeq p q) :
    Submodule ℤ (ArcMatRing p q) :=
  bihomogPrecedingSpan ℤ (J_a.sz + J_b.sz) (J_a.wt + J_b.wt) [J_a] ⊔
    Submodule.span ℤ {f : ArcMatRing p q |
      ∃ (K : ArcMinorSeq p q) (w : List (ArcMinorSeq p q)),
        ¬ IsGreaterThan E K ∧
        K.sz + (w.map ArcMinorSeq.sz).sum = J_a.sz + J_b.sz ∧
        K.wt + (w.map ArcMinorSeq.wt).sum = J_a.wt + J_b.wt ∧
        f = K.eval ℤ * evalMinorWord ℤ w}

private lemma bihomogPrecedingSpan_le_straightSpan {p q : ℕ} (E : ArcElemSeq p q)
    (J_a J_b : ArcMinorSeq p q) :
    bihomogPrecedingSpan ℤ (J_a.sz + J_b.sz) (J_a.wt + J_b.wt) [J_a] ≤ straightSpan E J_a J_b :=
  le_sup_left

private lemma pair_not_gt_mem_straightSpan {p q : ℕ} {E : ArcElemSeq p q}
    {J_a J_b K_up K_lo : ArcMinorSeq p q} (hD : K_up.sz + K_lo.sz = J_a.sz + J_b.sz)
    (hW : K_up.wt + K_lo.wt = J_a.wt + J_b.wt) (hnot : ¬ IsGreaterThan E K_lo) :
    K_up.eval ℤ * K_lo.eval ℤ ∈ straightSpan E J_a J_b :=
  Submodule.mem_sup_right <| Submodule.subset_span
    ⟨K_lo, [K_up], hnot, by simpa using hD.symm.trans (Nat.add_comm _ _) |>.symm,
      by simpa using hW.symm.trans (Nat.add_comm _ _) |>.symm,
      by rw [evalMinorWord_cons, evalMinorWord_nil, mul_one, mul_comm]⟩

private lemma shift_norm_trunc_le_of_subset {p q h_b : ℕ} {E E_a : ArcElemSeq p q}
    (hdom : E.DomLE E_a)
    (hmax : ∀ E'' : ArcElemSeq p q, E''.norm = E_a.norm → E.DomLE E'' → E'' ≤ E_a)
    (hb1 : 1 ≤ h_b) (hb : h_b < E_a.sz) :
    (∀ {u : Fin h_b ↪o Fin p}, Finset.univ.image u ⊆ Finset.univ.image E_a.norm.u →
      leftShift E (E_a.trunc h_b hb1 hb.le).norm (hb.le.trans hdom.1) ≤
        orderEmbShift (E.trunc h_b hb1 (hb.le.trans hdom.1)).norm.u u) ∧
    (∀ {v : Fin h_b ↪o Fin q}, Finset.univ.image v ⊆ Finset.univ.image E_a.norm.v →
      rightShift E (E_a.trunc h_b hb1 hb.le).norm (hb.le.trans hdom.1) ≤
        orderEmbShift (E.trunc h_b hb1 (hb.le.trans hdom.1)).norm.v v) := by
  have hbE : h_b ≤ E.sz := hb.le.trans hdom.1
  let J₀ := (E_a.trunc h_b hb1 hb.le).norm
  have htr := memSubMinorSet_norm_trunc rfl hdom hb1 hb.le
  refine ⟨fun {u} hu ↦ ?_, fun {v} hv ↦ ?_⟩
  · let g_u : Fin (E.trunc h_b hb1 hbE).norm.sz ↪o Fin p :=
      OrderEmbedding.ofStrictMono (fun r ↦ u ⟨r.1, r.2⟩) fun _ _ h ↦ u.strictMono h
    let K : ArcMinorSeq p q := ⟨h_b, hb1, (E.trunc h_b hb1 hbE).wt +
      orderEmbShift (E.trunc h_b hb1 hbE).norm.u g_u + rightShift E J₀ hbE, u, J₀.v⟩
    have hgt : IsGreaterThan E K := (isGreaterThan_iff_shift_le hbE).mpr (by
      rw [leftShift_eq_orderEmbShift, rightShift_eq_orderEmbShift]
      change (E.trunc h_b hb1 hbE).wt + orderEmbShift (E.trunc h_b hb1 hbE).norm.u u +
        orderEmbShift (E.trunc h_b hb1 hbE).norm.v J₀.v ≤
        (E.trunc h_b hb1 hbE).wt + orderEmbShift (E.trunc h_b hb1 hbE).norm.u g_u +
          rightShift E J₀ hbE
      rw [rightShift_eq_orderEmbShift E J₀ hbE]; rfl)
    have hmem : MemSubMinorSet E E_a.norm h_b K := ⟨rfl, hu, htr.2.2.1, hgt⟩
    have hL := leftShift_norm_trunc_le hdom hmax hb1 hb hmem
    rwa [leftShift_eq_orderEmbShift E K (isGreaterThan_implies_sz_le hgt)] at hL
  · let g_v : Fin (E.trunc h_b hb1 hbE).norm.sz ↪o Fin q :=
      OrderEmbedding.ofStrictMono (fun r ↦ v ⟨r.1, r.2⟩) fun _ _ h ↦ v.strictMono h
    let K : ArcMinorSeq p q := ⟨h_b, hb1, (E.trunc h_b hb1 hbE).wt + leftShift E J₀ hbE +
      orderEmbShift (E.trunc h_b hb1 hbE).norm.v g_v, J₀.u, v⟩
    have hgt : IsGreaterThan E K := (isGreaterThan_iff_shift_le hbE).mpr (by
      rw [leftShift_eq_orderEmbShift, rightShift_eq_orderEmbShift]
      change (E.trunc h_b hb1 hbE).wt + orderEmbShift (E.trunc h_b hb1 hbE).norm.u J₀.u +
        orderEmbShift (E.trunc h_b hb1 hbE).norm.v v ≤
        (E.trunc h_b hb1 hbE).wt + leftShift E J₀ hbE +
          orderEmbShift (E.trunc h_b hb1 hbE).norm.v g_v
      rw [leftShift_eq_orderEmbShift E J₀ hbE]; rfl)
    have hmem : MemSubMinorSet E E_a.norm h_b K := ⟨rfl, htr.2.1, hv, hgt⟩
    have hR := rightShift_norm_trunc_le hdom hmax hb1 hb hmem
    rwa [rightShift_eq_orderEmbShift E K (isGreaterThan_implies_sz_le hgt)] at hR

private lemma orderEmbShift_le_boundary {h_a h_b d : ℕ} (hh_lt : h_b < h_a)
    (f_a : Fin h_a ↪o Fin d) (f_b_orig f_b : Fin h_b ↪o Fin d) {p₁ t j : ℕ} {piv : Fin h_a}
    (ht : t ≤ piv.1) (hlt_piv : ∀ b : Fin h_b, b.1 < p₁ → f_b_orig b < f_a piv)
    {X : Finset (Fin (h_a + h_b))} (hXc : Xᶜ.card = h_b)
    (ht_card : t ≤ (Xᶜ ∩ iaPrefix h_a h_b piv.1).card)
    (hj_card : (Xᶜ ∩ ibSuffix h_a h_b p₁).card ≤ j - p₁)
    (hinj : Function.Injective (Fin.append f_a f_b_orig ∘ Xᶜ.orderEmbOfFin hXc)) :
    let g₁ := sortFinEmbedding ⟨Fin.append f_a f_b_orig ∘ Xᶜ.orderEmbOfFin hXc, hinj⟩
    let g'₁ : Fin h_b ↪o Fin d := OrderEmbedding.ofStrictMono
      (fun r : Fin h_b ↦ if hr : r.1 < piv.1 then f_a ⟨r.1, hr.trans piv.2⟩
        else f_a ⟨h_a - h_b + r.1, by omega⟩)
      fun _ _ _ ↦ by dsimp only; split_ifs <;> exact f_a.strictMono (Fin.mk_lt_mk.mpr (by omega))
    orderEmbShift f_b g'₁ ≤ orderEmbShift f_b g₁ + (piv.1 - t) + (j - p₁) := by
  intro g₁ g'₁
  let F := Fin.append f_a f_b_orig; let d_sh := (piv.1 - t) + (j - p₁)
  suffices h : orderEmbShift f_b g'₁ ≤ orderEmbShift f_b g₁ + d_sh by omega
  rw [orderEmbShift_le_iff]; intro r hr
  have hr_lt := r.2; have hk_lt : r.1 - d_sh < h_b := by omega
  let k : Fin h_b := ⟨r.1 - d_sh, hk_lt⟩
  suffices hk_le : g₁ k ≤ g'₁ r from (f_b.monotone (Fin.mk_le_mk.mpr (by dsimp [k]; omega))).trans
    ((orderEmbShift_spec f_b g₁ (by dsimp [k]; omega)).trans hk_le)
  by_contra hnot; have hlt_k : g'₁ r < g₁ k := lt_of_not_ge hnot
  obtain ⟨himg_glo, hFinj⟩ := image_sortFin_append_eq f_a f_b_orig hXc hinj
  let S_le := Xᶜ.filter fun x ↦ F x ≤ g'₁ r
  have himg_le : S_le.image F ⊆ (Finset.univ.filter fun m : Fin h_b ↦ m.1 < k.1).image g₁ := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp (himg_glo ▸ Finset.mem_image_of_mem F (Finset.mem_filter.mp hx).1)
      with ⟨m, _, hm⟩
    exact Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      g₁.lt_iff_lt.mp (hm.symm ▸ lt_of_le_of_lt (Finset.mem_filter.mp hx).2 hlt_k)⟩, hm⟩
  have hSle_lt : S_le.card ≤ k.1 := by
    rw [← Finset.card_image_of_injOn (hFinj.mono (Finset.filter_subset _ _))]
    exact (Finset.card_le_card himg_le).trans_eq <|
      (Finset.card_image_of_injective _ g₁.injective).trans (card_fin_lt_eq hk_lt.le)
  by_cases hrp : r.1 < piv.1
  · have hg'r : g'₁ r = f_a ⟨r.1, hrp.trans piv.2⟩ := by
      change (if hr : r.1 < piv.1 then _ else _) = _; simp [hrp]
    let A := iaPrefix h_a h_b (r.1 + 1)
    have hA_sub : A ∩ Xᶜ ⊆ S_le := fun x hx ↦ by
      rcases Finset.mem_inter.mp hx with ⟨hxA, hxXc⟩
      rcases Finset.mem_map.mp hxA with ⟨a, ha, rfl⟩
      refine Finset.mem_filter.mpr ⟨hxXc, by
        change F (Fin.castAdd h_b a) ≤ g'₁ r; simp only [F, Fin.append_left, hg'r]
        exact f_a.monotone (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp ha).2))⟩
    have hA_diff : A \ (A ∩ Xᶜ) ⊆ iaPrefix h_a h_b piv.1 \ (Xᶜ ∩ iaPrefix h_a h_b piv.1) := by
      intro x hx; rcases Finset.mem_sdiff.mp hx with ⟨hxA, hx_not⟩
      rcases Finset.mem_map.mp hxA with ⟨a, ha, rfl⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans_le hrp⟩, rfl⟩,
        fun hmem ↦ hx_not (Finset.mem_inter.mpr ⟨hxA, (Finset.mem_inter.mp hmem).1⟩)⟩
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right :
      Xᶜ ∩ iaPrefix h_a h_b piv.1 ⊆ iaPrefix h_a h_b piv.1)
    rw [card_iaPrefix piv.2.le] at h1
    have hA_split := Finset.card_sdiff_add_card_inter A (A ∩ Xᶜ)
    rw [Finset.inter_eq_right.mpr Finset.inter_subset_left,
      card_iaPrefix (Nat.succ_le_of_lt (hrp.trans piv.2))] at hA_split
    have := Finset.card_le_card hA_sub; have := Finset.card_le_card hA_diff
    dsimp [k, d_sh] at hSle_lt; omega
  · have hg'r : g'₁ r = f_a ⟨h_a - h_b + r.1, by omega⟩ := by
      change (if hr : r.1 < piv.1 then _ else _) = _; simp [hrp]
    let S_gt := Xᶜ.filter fun x ↦ g'₁ r < F x
    have hpart := Finset.card_filter_add_card_filter_not (s := Xᶜ) (p := fun x ↦ g'₁ r < F x)
    have hS_le_eq : S_le = Xᶜ.filter (fun x ↦ ¬ g'₁ r < F x) := by
      ext x; simp only [S_le, Finset.mem_filter, not_lt]
    change S_gt.card + (Xᶜ.filter fun x ↦ ¬ g'₁ r < F x).card = Xᶜ.card at hpart
    rw [← hS_le_eq, hXc] at hpart
    let B_hi : Finset (Fin (h_a + h_b)) :=
      (Finset.univ.filter fun a : Fin h_a ↦ h_a - h_b + r.1 < a.1).map (castAddEmb h_a h_b)
    have hSgt_sub : S_gt ⊆ B_hi ∪ (Xᶜ ∩ ibSuffix h_a h_b p₁) := fun x hx ↦ by
      rcases Finset.mem_filter.mp hx with ⟨hxXc, hgt⟩; rw [Finset.mem_union]
      by_cases hxL : (x : ℕ) < h_a
      · left; let a : Fin h_a := ⟨x, hxL⟩; have hxa : x = Fin.castAdd h_b a := Fin.ext rfl
        have hlt_a : h_a - h_b + r.1 < a.1 := f_a.lt_iff_lt.mp <| by
          have hgt' := hgt; rw [hxa, hg'r] at hgt'; simpa [F] using hgt'
        exact Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_a⟩, hxa.symm⟩
      · right; let b : Fin h_b := ⟨(x : ℕ) - h_a, by omega⟩
        have hxb : x = Fin.natAdd h_a b := Fin.ext (by dsimp [b]; omega)
        rw [hxb] at hgt
        have hbp : p₁ ≤ b.1 := by
          by_contra hblt
          have h2 : f_a piv < g'₁ r := by
            rw [hg'r]; exact f_a.strictMono (Fin.mk_lt_mk.mpr (by omega))
          exact absurd ((hlt_piv b (not_le.mp hblt)).trans h2)
            (not_lt_of_gt (by simpa [F] using hgt))
        exact Finset.mem_inter.mpr ⟨hxXc, Finset.mem_map.mpr
          ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbp⟩, hxb.symm⟩⟩
    have hB_card : B_hi.card = h_b - 1 - r.1 := by
      rw [Finset.card_map]
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin h_a)))
        (p := fun a : Fin h_a ↦ a.1 < h_a - h_b + r.1 + 1)
      rw [card_fin_lt_eq (by omega : h_a - h_b + r.1 + 1 ≤ h_a), Finset.card_fin] at h1
      have heq : (Finset.univ.filter fun a : Fin h_a ↦ h_a - h_b + r.1 < a.1) =
          Finset.univ.filter fun a : Fin h_a ↦ ¬ a.1 < h_a - h_b + r.1 + 1 := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [heq]; change (Finset.univ.filter fun a : Fin h_a ↦ ¬ a.1 < h_a - h_b + r.1 + 1).card = _
      omega
    have hSgt_le : S_gt.card ≤ (h_b - 1 - r.1) + (j - p₁) :=
      (Finset.card_le_card hSgt_sub).trans ((Finset.card_union_le _ _).trans (by omega))
    dsimp [k, d_sh] at hSle_lt; omega

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (s : Finset α) :
    (∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card) = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha _ =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have hsum : (∑ t ∈ s.powerset, (-1 : ℤ) ^ (insert a t).card) =
          - ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_powerset.mp ht h)),
          pow_succ, mul_neg_one]
      rw [hsum, add_neg_cancel, ite_eq_right (Finset.insert_ne_empty a s)]
    · intro t₁ ht₁ t₂ ht₂ heq
      exact Finset.erase_insert (fun h ↦ ha (Finset.mem_powerset.mp ht₁ h)) ▸
        Finset.erase_insert (fun h ↦ ha (Finset.mem_powerset.mp ht₂ h)) ▸
        congr_arg (Finset.erase · a) heq
    · rw [Finset.disjoint_left]; intro _ ht₁ ht₂
      rcases Finset.mem_image.mp ht₂ with ⟨_, _, rfl⟩
      exact ha (Finset.mem_powerset.mp ht₁ (Finset.mem_insert_self a _))

private inductive SideMode (h_a : ℕ)
  | free (p₁ : ℕ) (r₂ : Fin h_a)
  | capped (p₁ : ℕ) (r₂ : Fin h_a)

private def sideP1 {h_a : ℕ} : SideMode h_a → ℕ
  | .free p₁ _ => p₁ | .capped p₁ _ => p₁

private def sideR2 {h_a : ℕ} : SideMode h_a → Fin h_a
  | .free _ r₂ => r₂ | .capped _ r₂ => r₂

private def sideSet (h_a h_b : ℕ) :
    SideMode h_a → Finset (Finset (Fin (h_a + h_b)) × Finset (Fin (h_a + h_b)))
  | .free p₁ r₂ => (ibSuffix h_a h_b p₁).powerset ×ˢ (iaPrefix h_a h_b r₂.1).powerset
  | .capped p₁ r₂ =>
    ({∅} : Finset _) ×ˢ ((iaPrefix h_a h_b r₂.1).powerset.filter (·.card ≤ p₁))

private def sideL0 {h_a h_b : ℕ} (_ : SideMode h_a)
    (p : Finset (Fin (h_a + h_b)) × Finset (Fin (h_a + h_b))) : Finset (Fin (h_a + h_b)) := p.1

private def sideL1 (h_a h_b : ℕ) :
    SideMode h_a → Finset (Fin (h_a + h_b)) × Finset (Fin (h_a + h_b)) → Finset (Fin (h_a + h_b))
  | .free _ _, p => p.2
  | .capped p₁ _, p => p.2 ∪ ibSuffix h_a h_b p₁

private def sideSz (h_b : ℕ) {h_a : ℕ} :
    SideMode h_a → Finset (Fin (h_a + h_b)) × Finset (Fin (h_a + h_b)) → ℕ
  | .free _ _, p => p.1.card + p.2.card
  | .capped p₁ _, p => p.2.card + (h_b - p₁)

private def sideSgn {h_a h_b : ℕ} (p : Finset (Fin (h_a + h_b)) × Finset (Fin (h_a + h_b))) : ℤ :=
  (-1 : ℤ) ^ (p.1.card + p.2.card)

private def sideValid {h_a h_b : ℕ} (m : SideMode h_a) (s₀ : ℕ) : Prop :=
  match m with
  | .free p₁ r₂ => (p₁ = 0 ∧ r₂.1 = 0 ∧ s₀ = 0) ∨ (0 < s₀ ∧ s₀ ≤ p₁ ∧ p₁ ≤ h_b ∧ r₂.1 = p₁ - s₀)
  | .capped p₁ r₂ => 0 < s₀ ∧ s₀ ≤ p₁ ∧ p₁ ≤ h_b ∧ p₁ - s₀ < r₂.1

private lemma side_basic_props {h_a h_b s₀ : ℕ} {m : SideMode h_a}
    (hm : sideValid (h_b := h_b) m s₀) {p} (hp : p ∈ sideSet h_a h_b m) :
    Disjoint (sideL0 m p) (sideL1 h_a h_b m p) ∧
    (sideL0 m p).card + (sideL1 h_a h_b m p).card = sideSz h_b m p ∧ sideSz h_b m p ≤ h_b := by
  cases m with
  | free p₁ r₂ =>
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hW := (Finset.mem_powerset.mp hp1).trans (ibSuffix_subset_rightBlock h_a h_b p₁)
    have hA := (Finset.mem_powerset.mp hp2).trans (iaPrefix_subset_leftBlock h_a h_b r₂.1)
    refine ⟨Disjoint.mono hW hA (disjoint_leftBlock_rightBlock _ _).symm, rfl, ?_⟩
    rcases hm with ⟨rfl, hr2, rfl⟩ | ⟨_, _, hpb, _⟩
    · have h0 : iaPrefix h_a h_b r₂.1 = ∅ :=
        Finset.card_eq_zero.mp ((card_iaPrefix r₂.2.le).trans hr2)
      have hA0 : p.2 = ∅ := Finset.subset_empty.mp (h0 ▸ Finset.mem_powerset.mp hp2)
      have hc1 := (Finset.card_le_card (Finset.mem_powerset.mp hp1)).trans_eq
        (card_ibSuffix (Nat.zero_le _))
      simp [sideSz, hA0]; omega
    · have hc1 := (Finset.card_le_card (Finset.mem_powerset.mp hp1)).trans_eq (card_ibSuffix hpb)
      have hc2 := (Finset.card_le_card (Finset.mem_powerset.mp hp2)).trans_eq
        (card_iaPrefix r₂.2.le)
      dsimp [sideSz]; omega
  | capped p₁ r₂ =>
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hp1' : p.1 = ∅ := Finset.mem_singleton.mp hp1
    rcases Finset.mem_filter.mp hp2 with ⟨hp2s, hp2c⟩
    have hdisj := Disjoint.mono
      ((Finset.mem_powerset.mp hp2s).trans (iaPrefix_subset_leftBlock h_a h_b r₂.1))
      (ibSuffix_subset_rightBlock h_a h_b p₁) (disjoint_leftBlock_rightBlock _ _)
    rcases hm with ⟨_, _, hpb, _⟩
    refine ⟨by simp [sideL0, hp1'], ?_, ?_⟩
    · simp [sideL0, sideL1, hp1', Finset.card_union_of_disjoint hdisj, card_ibSuffix hpb, sideSz]
    · dsimp [sideSz]; omega

private lemma card_inter_iaPrefix_le_of_disjoint_ibSuffix {h_a h_b p₁ c : ℕ}
    (hp₁ : p₁ ≤ h_b) {N : Finset (Fin (h_a + h_b))} (hN : N.card = h_a)
    (hdisj : Disjoint N (ibSuffix h_a h_b p₁)) : (Nᶜ ∩ iaPrefix h_a h_b c).card ≤ p₁ := by
  have hsub1 : Nᶜ ∩ iaPrefix h_a h_b c ⊆ leftBlock h_a h_b \ N := fun x hx ↦
    Finset.mem_sdiff.mpr ⟨iaPrefix_subset_leftBlock _ _ _ (Finset.mem_inter.mp hx).2,
      Finset.mem_compl.mp (Finset.mem_inter.mp hx).1⟩
  have hcard1 : (leftBlock h_a h_b \ N).card = (N \ leftBlock h_a h_b).card := by
    have a1 := Finset.card_sdiff_add_card_inter (leftBlock h_a h_b) N
    have a2 := Finset.card_sdiff_add_card_inter N (leftBlock h_a h_b)
    rw [Finset.inter_comm] at a1; rw [card_leftBlock] at a1; rw [hN] at a2; omega
  have hsub2 : N \ leftBlock h_a h_b ⊆ ibPrefix h_a h_b p₁ := fun x hx ↦ by
    rcases Finset.mem_sdiff.mp hx with ⟨hxN, hxL⟩
    have hxR : x ∈ rightBlock h_a h_b := leftBlock_compl h_a h_b ▸ Finset.mem_compl.mpr hxL
    rcases Finset.mem_map.mp hxR with ⟨b, _, rfl⟩
    refine Finset.mem_map.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    by_contra hge; exact Finset.disjoint_left.mp hdisj hxN
      (Finset.mem_map.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩, rfl⟩)
  exact (Finset.card_le_card hsub1).trans <|
    hcard1 ▸ (Finset.card_le_card hsub2).trans_eq (card_ibPrefix hp₁)

@[reducible] private def sideGood (h_a h_b : ℕ) (m : SideMode h_a)
    (N : Finset (Fin (h_a + h_b))) : Prop :=
  N ∩ ibSuffix h_a h_b (sideP1 m) = ∅ ∧ Nᶜ ∩ iaPrefix h_a h_b (sideR2 m).1 = ∅

@[reducible] private def sideCond (h_a h_b : ℕ) (m : SideMode h_a)
    (pm : Finset (Fin (h_a + h_b)) × Finset (Fin (h_a + h_b)))
    (N : Finset (Fin (h_a + h_b))) : Prop :=
  sideL0 m pm ⊆ N ∧ Disjoint N (sideL1 h_a h_b m pm)

private lemma side_match_sum_and_top {h_a h_b s₀ : ℕ} (hb1 : 1 ≤ h_b) {m : SideMode h_a}
    (hm : sideValid (h_b := h_b) m s₀) {N : Finset (Fin (h_a + h_b))} (hN : N.card = h_a) :
    ((∑ p ∈ (sideSet h_a h_b m).filter (fun p ↦ sideCond h_a h_b m p N), sideSgn p) =
      if sideGood h_a h_b m N then 1 else 0) ∧
    ((∀ p ∈ (sideSet h_a h_b m).filter (fun p ↦ sideCond h_a h_b m p N), sideSz h_b m p < h_b) ∨
      ∃ p₀ ∈ (sideSet h_a h_b m).filter (fun p ↦ sideCond h_a h_b m p N),
        (∀ p ∈ (sideSet h_a h_b m).filter (fun p ↦ sideCond h_a h_b m p N),
          sideSz h_b m p = h_b ↔ p = p₀) ∧ ¬ sideGood h_a h_b m N) := by
  classical
  let F := (sideSet h_a h_b m).filter (fun p ↦ sideCond h_a h_b m p N)
  change (∑ p ∈ F, sideSgn p) = (if sideGood h_a h_b m N then 1 else 0) ∧
    ((∀ p ∈ F, sideSz h_b m p < h_b) ∨
      ∃ p₀ ∈ F, (∀ p ∈ F, sideSz h_b m p = h_b ↔ p = p₀) ∧ ¬ sideGood h_a h_b m N)
  cases m with
  | free p₁ r₂ =>
    have hFeq : F = (N ∩ ibSuffix h_a h_b p₁).powerset ×ˢ
        (Nᶜ ∩ iaPrefix h_a h_b r₂.1).powerset := by
      ext ⟨W, A⟩; dsimp only [F]; rw [Finset.mem_filter]
      simp only [sideSet, sideCond, sideL0, sideL1, Finset.mem_product, Finset.mem_powerset,
        Finset.subset_inter_iff, Finset.subset_compl_iff_disjoint_right]
      exact ⟨fun h ↦ ⟨⟨h.2.1, h.1.1⟩, h.2.2.symm, h.1.2⟩,
        fun h ↦ ⟨⟨h.1.2, h.2.2⟩, h.1.1, h.2.1.symm⟩⟩
    have hsum : (∑ p ∈ F, sideSgn p) = if sideGood h_a h_b (.free p₁ r₂) N then 1 else 0 := by
      rw [hFeq, Finset.sum_product' (f := fun W A ↦ sideSgn (W, A))]
      have hpow : ∀ W : Finset (Fin (h_a + h_b)),
          (∑ A ∈ (Nᶜ ∩ iaPrefix h_a h_b r₂.1).powerset, sideSgn (W, A)) =
            (-1 : ℤ) ^ W.card * ∑ A ∈ (Nᶜ ∩ iaPrefix h_a h_b r₂.1).powerset, (-1 : ℤ) ^ A.card := by
        intro W; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun A _ ↦ by simp [sideSgn, pow_add]
      simp_rw [hpow, ← Finset.sum_mul, sum_powerset_neg_one_pow]
      dsimp only [sideGood, sideP1, sideR2]
      by_cases h1 : N ∩ ibSuffix h_a h_b p₁ = ∅ <;>
        by_cases h2 : Nᶜ ∩ iaPrefix h_a h_b r₂.1 = ∅ <;> simp [h1, h2]
    refine ⟨hsum, ?_⟩
    rcases hm with ⟨rfl, hr2, rfl⟩ | ⟨_, _, hpb, _⟩
    · by_cases hIb : ibSuffix h_a h_b 0 ⊆ N
      · right; refine ⟨(ibSuffix h_a h_b 0, ∅), ?_, ?_, ?_⟩
        · rw [hFeq]; exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr
            (Finset.subset_inter hIb Finset.Subset.rfl), Finset.empty_mem_powerset _⟩
        · intro ⟨W, A⟩ hmem; rw [hFeq, Finset.mem_product] at hmem; dsimp only at hmem
          have h0 : iaPrefix h_a h_b r₂.1 = ∅ :=
            Finset.card_eq_zero.mp ((card_iaPrefix r₂.2.le).trans hr2)
          have hA : A = ∅ := Finset.subset_empty.mp
            (h0 ▸ (Finset.mem_powerset.mp hmem.2).trans Finset.inter_subset_right)
          have hW_sub := (Finset.mem_powerset.mp hmem.1).trans Finset.inter_subset_right
          refine ⟨fun hsz ↦ ?_, fun heq ↦ ?_⟩
          · have hsz' : W.card + A.card = h_b := hsz
            have hcard_ib : (ibSuffix h_a h_b 0).card = h_b :=
              (card_ibSuffix (h_a := h_a) (Nat.zero_le h_b)).trans (Nat.sub_zero h_b)
            rw [hA, Finset.card_empty] at hsz'
            have hle_card : (ibSuffix h_a h_b 0).card ≤ W.card := by rw [hcard_ib]; omega
            exact Prod.ext (Finset.eq_of_subset_of_card_le hW_sub hle_card) hA
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            change (ibSuffix h_a h_b 0).card + (∅ : Finset _).card = h_b
            rw [card_ibSuffix (Nat.zero_le _), Finset.card_empty]; omega
        · intro ⟨h1, _⟩
          have hc := congr_arg Finset.card (Finset.inter_eq_right.mpr hIb)
          change (N ∩ ibSuffix h_a h_b 0).card = (ibSuffix h_a h_b 0).card at hc
          rw [show N ∩ ibSuffix h_a h_b 0 = ∅ from h1, Finset.card_empty,
            card_ibSuffix (Nat.zero_le _)] at hc; omega
      · left; intro ⟨W, A⟩ hmem; rw [hFeq, Finset.mem_product] at hmem; dsimp only at hmem
        have h0 : iaPrefix h_a h_b r₂.1 = ∅ :=
          Finset.card_eq_zero.mp ((card_iaPrefix r₂.2.le).trans hr2)
        have hA : A = ∅ := Finset.subset_empty.mp
          (h0 ▸ (Finset.mem_powerset.mp hmem.2).trans Finset.inter_subset_right)
        have hW_ssub : W ⊂ ibSuffix h_a h_b 0 := ssubset_of_subset_of_ne
          ((Finset.mem_powerset.mp hmem.1).trans Finset.inter_subset_right)
          fun heq ↦ hIb ((heq ▸ Finset.mem_powerset.mp hmem.1).trans Finset.inter_subset_left)
        have hlt := (Finset.card_lt_card hW_ssub).trans_eq (card_ibSuffix (Nat.zero_le _))
        change W.card + A.card < h_b; rw [hA, Finset.card_empty]; omega
    · left; intro ⟨W, A⟩ hmem; rw [hFeq, Finset.mem_product] at hmem; dsimp only at hmem
      have hc1 : W.card ≤ h_b - p₁ := (Finset.card_le_card ((Finset.mem_powerset.mp hmem.1).trans
        Finset.inter_subset_right)).trans_eq (card_ibSuffix hpb)
      have hc2 : A.card ≤ r₂.1 := (Finset.card_le_card ((Finset.mem_powerset.mp hmem.2).trans
        Finset.inter_subset_right)).trans_eq (card_iaPrefix r₂.2.le)
      change W.card + A.card < h_b; omega
  | capped p₁ r₂ =>
    rcases hm with ⟨_, _, hpb, _⟩
    by_cases hdisj : Disjoint N (ibSuffix h_a h_b p₁)
    · have hle_p1 := card_inter_iaPrefix_le_of_disjoint_ibSuffix (c := r₂.1) hpb hN hdisj
      have hFeq : F = ({∅} : Finset _) ×ˢ (Nᶜ ∩ iaPrefix h_a h_b r₂.1).powerset := by
        ext ⟨W, A⟩
        simp only [F, sideSet, sideCond, sideL0, sideL1, Finset.mem_filter, Finset.mem_product,
          Finset.mem_singleton, Finset.mem_powerset, Finset.disjoint_union_right]
        constructor
        · rintro ⟨⟨rfl, hA, _⟩, _, hNA, _⟩
          exact ⟨rfl, Finset.subset_inter (Finset.subset_compl_iff_disjoint_left.mpr hNA) hA⟩
        · rintro ⟨hW, hA⟩
          subst hW
          exact ⟨⟨rfl, hA.trans Finset.inter_subset_right,
            (Finset.card_le_card hA).trans hle_p1⟩, Finset.empty_subset _,
            Finset.subset_compl_iff_disjoint_left.mp (hA.trans Finset.inter_subset_left), hdisj⟩
      have hsum : (∑ p ∈ F, sideSgn p) = if sideGood h_a h_b (.capped p₁ r₂) N then 1 else 0 := by
        rw [hFeq, Finset.sum_product' (f := fun W A ↦ sideSgn (W, A)), Finset.sum_singleton]
        have heq : (∑ A ∈ (Nᶜ ∩ iaPrefix h_a h_b r₂.1).powerset, sideSgn (∅, A)) =
            ∑ A ∈ (Nᶜ ∩ iaPrefix h_a h_b r₂.1).powerset, (-1 : ℤ) ^ A.card :=
          Finset.sum_congr rfl fun A _ ↦ by simp [sideSgn]
        rw [heq, sum_powerset_neg_one_pow]
        dsimp only [sideGood, sideP1, sideR2]
        simp [Finset.disjoint_iff_inter_eq_empty.mp hdisj]
      refine ⟨hsum, ?_⟩
      by_cases htop : (Nᶜ ∩ iaPrefix h_a h_b r₂.1).card = p₁
      · right; refine ⟨(∅, Nᶜ ∩ iaPrefix h_a h_b r₂.1), ?_, ?_, ?_⟩
        · rw [hFeq]; exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
            Finset.mem_powerset.mpr Finset.Subset.rfl⟩
        · intro ⟨W, A⟩ hmem; rw [hFeq, Finset.mem_product] at hmem; dsimp only at hmem
          have hW : W = ∅ := Finset.mem_singleton.mp hmem.1
          have hA_sub := Finset.mem_powerset.mp hmem.2
          refine ⟨fun hsz ↦ ?_, fun heq ↦ ?_⟩
          · change A.card + (h_b - p₁) = h_b at hsz
            exact Prod.ext hW (Finset.eq_of_subset_of_card_le hA_sub (by dsimp only; omega))
          · rcases Prod.mk.inj heq with ⟨_, rfl⟩
            change (Nᶜ ∩ iaPrefix h_a h_b r₂.1).card + (h_b - p₁) = h_b; omega
        · intro ⟨_, h2⟩
          dsimp only [sideR2] at h2
          rw [h2, Finset.card_empty] at htop; omega
      · left; intro ⟨W, A⟩ hmem; rw [hFeq, Finset.mem_product] at hmem; dsimp only at hmem
        have hA_le := (Finset.card_le_card (Finset.mem_powerset.mp hmem.2)).trans_lt
          (lt_of_le_of_ne hle_p1 htop)
        change A.card + (h_b - p₁) < h_b; omega
    · have hFeq : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
        hdisj (Finset.disjoint_of_subset_right Finset.subset_union_right
          (Finset.mem_filter.mp hp).2.2)
      refine ⟨?_, Or.inl fun p hp ↦ absurd (hFeq ▸ hp) (Finset.notMem_empty p)⟩
      rw [hFeq, Finset.sum_empty]; dsimp only [sideGood, sideP1, sideR2]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd (Finset.disjoint_iff_inter_eq_empty.mpr h.1)
        hdisj).symm

private lemma side_shift_bound {h_a h_b d : ℕ} (hb : h_b < h_a)
    (f_a : Fin h_a ↪o Fin d) (f_b : Fin h_b ↪o Fin d) (f_ah f_Eb : Fin h_b ↪o Fin d)
    (hshift_le : ∀ g : Fin h_b ↪o Fin d, Finset.univ.image g ⊆ Finset.univ.image f_a →
      orderEmbShift f_Eb f_ah ≤ orderEmbShift f_Eb g)
    {s₀ : ℕ} {m : SideMode h_a} (hm : sideValid (h_b := h_b) m s₀)
    (hpiv_u : 0 < s₀ → ∃ hs₁ : sideP1 m - s₀ < h_b, f_a (sideR2 m) = f_ah ⟨sideP1 m - s₀, hs₁⟩ ∧
      ∀ b : Fin h_b, b.1 < sideP1 m → f_b b < f_a (sideR2 m))
    (hpiv_lt : ∀ (i₁ : Fin h_b) (i₂ : Fin h_a), f_a i₂ = f_ah i₁ → i₁.1 < i₂.1 →
      ∀ (g_K : Fin h_b ↪o Fin d) (s : ℕ), s ≤ (Finset.univ.image g_K ∩
        (Finset.univ.filter fun r : Fin h_a ↦ r.1 < i₂.1).image f_a).card →
        orderEmbShift f_Eb f_ah + s ≤ orderEmbShift f_Eb g_K + i₁.1)
    {pm} (hpm : pm ∈ sideSet h_a h_b m) {X : Finset (Fin (h_a + h_b))} (hXc : Xᶜ.card = h_b)
    (hcond : sideCond h_a h_b m pm X)
    (hinj : Function.Injective (Fin.append f_a f_b ∘ Xᶜ.orderEmbOfFin hXc)) :
    let g_lo := sortFinEmbedding ⟨Fin.append f_a f_b ∘ Xᶜ.orderEmbOfFin hXc, hinj⟩
    orderEmbShift f_Eb f_ah + s₀ ≤ orderEmbShift f_Eb g_lo + (h_b - sideSz h_b m pm) := by
  intro g_lo; rcases hcond with ⟨hL0, hL1⟩
  obtain ⟨himg_glo, hFinj_glo⟩ := image_sortFin_append_eq f_a f_b hXc hinj
  cases m with
  | free p₁ r₂ =>
    rcases hm with ⟨rfl, hr2, rfl⟩ | ⟨hs0, _, hpb, _⟩
    · have h0 : iaPrefix h_a h_b r₂.1 = ∅ :=
        Finset.card_eq_zero.mp ((card_iaPrefix r₂.2.le).trans hr2)
      have hA0 : pm.2 = ∅ :=
        Finset.subset_empty.mp (h0 ▸ Finset.mem_powerset.mp (Finset.mem_product.mp hpm).2)
      have hW_sub := (Finset.mem_powerset.mp (Finset.mem_product.mp hpm).1).trans
        (ibSuffix_subset_rightBlock h_a h_b 0)
      have hXc_Ia : pm.1.card ≤ (Xᶜ ∩ leftBlock h_a h_b).card := by
        have hdisj_W : Disjoint Xᶜ pm.1 :=
          Finset.disjoint_left.mpr fun _ hxXc hxpm ↦ Finset.mem_compl.mp hxXc (hL0 hxpm)
        have hsub_sdiff : Xᶜ ∩ rightBlock h_a h_b ⊆ rightBlock h_a h_b \ pm.1 := fun x hx ↦
          Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2,
            fun hp ↦ Finset.disjoint_left.mp hdisj_W (Finset.mem_inter.mp hx).1 hp⟩
        have h1 := Finset.card_sdiff_add_card_eq_card hW_sub; rw [card_rightBlock] at h1
        have hXcR_le : (Xᶜ ∩ rightBlock h_a h_b).card ≤ h_b - pm.1.card :=
          (Finset.card_le_card hsub_sdiff).trans (by omega)
        have hpart := Finset.card_sdiff_add_card_inter Xᶜ (leftBlock h_a h_b)
        have h2 : Xᶜ \ leftBlock h_a h_b = Xᶜ ∩ rightBlock h_a h_b := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_inter, mem_leftBlock, mem_rightBlock]
          exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨hx1, Nat.le_of_not_lt hx2⟩,
            fun ⟨hx1, hx2⟩ ↦ ⟨hx1, not_lt_of_ge hx2⟩⟩
        rw [h2, hXc] at hpart; omega
      let S_a := (Xᶜ ∩ leftBlock h_a h_b).image (Fin.append f_a f_b)
      have hSa_sub : S_a ⊆ Finset.univ.image f_a := fun y hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        let a : Fin h_a := ⟨x, mem_leftBlock.mp (Finset.mem_inter.mp hx).2⟩
        rw [show x = Fin.castAdd h_b a from Fin.ext rfl, Fin.append_left]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hSa_card : S_a.card = (Xᶜ ∩ leftBlock h_a h_b).card :=
        Finset.card_image_of_injOn (hFinj_glo.mono Finset.inter_subset_left)
      have hSa_le_hb : S_a.card ≤ h_b :=
        hSa_card ▸ (Finset.card_le_card Finset.inter_subset_left).trans_eq hXc
      have hdiff_le : h_b - S_a.card ≤ (Finset.univ.image f_a \ S_a).card := by
        have h1 := Finset.card_sdiff_add_card_eq_card hSa_sub
        rw [Finset.card_image_of_injective _ f_a.injective, Finset.card_fin] at h1; omega
      rcases Finset.exists_subset_card_eq hdiff_le with ⟨Add, hAdd_sub, hAdd_card⟩
      have hU_card : (S_a ∪ Add).card = h_b := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
          (Finset.mem_sdiff.mp (hAdd_sub hx2)).2 hx1), hAdd_card]; omega
      let g' := (S_a ∪ Add).orderEmbOfFin hU_card
      have hg'_sub : Finset.univ.image g' ⊆ Finset.univ.image f_a := by
        rw [image_orderEmbOfFin_eq]; exact Finset.union_subset hSa_sub
          (hAdd_sub.trans Finset.sdiff_subset)
      have hsh1 := hshift_le g' hg'_sub
      have hshare : pm.1.card ≤ (Finset.univ.image g_lo ∩ Finset.univ.image g').card := by
        rw [himg_glo, image_orderEmbOfFin_eq]
        refine hXc_Ia.trans (hSa_card ▸ Finset.card_le_card fun y hy ↦ ?_)
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_inter.mp hx).1,
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)⟩
      have hsh2 := orderEmbShift_replace f_Eb g' g_lo hshare
      dsimp [sideSz]; rw [hA0, Finset.card_empty, add_zero]; omega
    · obtain ⟨_, _, hlt_piv⟩ := hpiv_u hs0; have hmem_p := Finset.mem_product.mp hpm
      have hW_card := (Finset.card_le_card (Finset.mem_powerset.mp hmem_p.1)).trans_eq
        (card_ibSuffix hpb)
      let j := h_b - pm.1.card
      have ht_le : pm.2.card ≤ r₂.1 :=
        (Finset.card_le_card (Finset.mem_powerset.mp hmem_p.2)).trans_eq (card_iaPrefix r₂.2.le)
      have ht_card : pm.2.card ≤ (Xᶜ ∩ iaPrefix h_a h_b r₂.1).card := Finset.card_le_card fun x hx ↦
        Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr (Finset.disjoint_right.mp hL1 hx),
          Finset.mem_powerset.mp hmem_p.2 hx⟩
      have hj_card : (Xᶜ ∩ ibSuffix h_a h_b p₁).card ≤ j - p₁ := by
        have hsub_sdiff : Xᶜ ∩ ibSuffix h_a h_b p₁ ⊆ ibSuffix h_a h_b p₁ \ pm.1 := fun x hx ↦
          Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2,
            fun hp ↦ Finset.mem_compl.mp (Finset.mem_inter.mp hx).1 (hL0 hp)⟩
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hmem_p.1)
        rw [card_ibSuffix hpb] at h1
        exact (Finset.card_le_card hsub_sdiff).trans (by dsimp [j]; omega)
      let g'₁ : Fin h_b ↪o Fin d := OrderEmbedding.ofStrictMono
        (fun r : Fin h_b ↦ if hr : r.1 < r₂.1 then f_a ⟨r.1, hr.trans r₂.2⟩
          else f_a ⟨h_a - h_b + r.1, by omega⟩)
        fun a b hab ↦ by
          dsimp only; split_ifs <;> exact f_a.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hg'₁_sub : Finset.univ.image g'₁ ⊆ Finset.univ.image f_a := fun y hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
        change (if hr : r.1 < r₂.1 then _ else _) ∈ _; split_ifs <;>
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hsh1 := hshift_le g'₁ hg'₁_sub
      have hsh2 := orderEmbShift_le_boundary hb f_a f_b f_Eb ht_le hlt_piv hXc ht_card hj_card hinj
      change orderEmbShift f_Eb g'₁ ≤ orderEmbShift f_Eb g_lo + (r₂.1 - pm.2.card) + (j - p₁)
        at hsh2
      dsimp [sideSz, j] at *; omega
  | capped p₁ r₂ =>
    rcases hm with ⟨hs0, _, _, hr2⟩; obtain ⟨hs1_lt, hpiv_eq, _⟩ := hpiv_u hs0
    have hA_sub : pm.2 ⊆ iaPrefix h_a h_b r₂.1 :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hpm).2).1
    have hA_Xc : pm.2 ⊆ Xᶜ := fun x hx ↦
      Finset.mem_compl.mpr (Finset.disjoint_right.mp hL1 (Finset.mem_union_left _ hx))
    have hshare_sub : pm.2.image (Fin.append f_a f_b) ⊆ Finset.univ.image g_lo ∩
        (Finset.univ.filter fun r : Fin h_a ↦ r.1 < r₂.1).image f_a := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      refine Finset.mem_inter.mpr ⟨himg_glo ▸ Finset.mem_image_of_mem _ (hA_Xc hx), ?_⟩
      rcases Finset.mem_map.mp (hA_sub hx) with ⟨r, hr, rfl⟩
      exact Finset.mem_image.mpr ⟨r, hr, by
        change f_a r = Fin.append f_a f_b (Fin.castAdd h_b r); rw [Fin.append_left]⟩
    have hshare_card : pm.2.card ≤ (Finset.univ.image g_lo ∩
        (Finset.univ.filter fun r : Fin h_a ↦ r.1 < r₂.1).image f_a).card := by
      rw [← Finset.card_image_of_injOn (hFinj_glo.mono hA_Xc)]; exact Finset.card_le_card hshare_sub
    have hsh := hpiv_lt ⟨p₁ - s₀, hs1_lt⟩ r₂ hpiv_eq hr2 g_lo pm.2.card hshare_card
    dsimp [sideSz] at *; omega

private lemma good_side_of_match {h_a h_b s₀ : ℕ} {m : SideMode h_a}
    (hm : sideValid (h_b := h_b) m s₀) {d : ℕ} (f_a : Fin h_a ↪o Fin d) (f_b : Fin h_b ↪o Fin d)
    (hpiv : 0 < s₀ → ∀ b : Fin h_b, b.1 < sideP1 m → f_b b < f_a (sideR2 m))
    {X : Finset (Fin (h_a + h_b))} (hX : X.card = h_a) (hgood : sideGood h_a h_b m X) :
    X = leftBlock h_a h_b ∨ ∃ (p₁' : ℕ) (r₂ : Fin h_a),
      (∀ b : Fin h_b, b.1 < p₁' → f_b b < f_a r₂) ∧
      iaPrefix h_a h_b r₂.1 ⊆ X ∧ X ⊆ leftBlock h_a h_b ∪ ibPrefix h_a h_b p₁' := by
  by_cases hpos : 0 < s₀
  · right; refine ⟨sideP1 m, sideR2 m, hpiv hpos,
      fun x hx ↦ by_contra fun hxX ↦
        Finset.notMem_empty x (hgood.2 ▸ Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hxX, hx⟩),
      fun x hx ↦ ibSuffix_compl_eq h_a h_b (sideP1 m) ▸ Finset.mem_compl.mpr fun hxs ↦
        Finset.notMem_empty x (hgood.1 ▸ Finset.mem_inter.mpr ⟨hx, hxs⟩)⟩
  · left
    have hp0 : sideP1 m = 0 := by
      rcases m with ⟨p1, r2⟩ | ⟨p1, r2⟩
      · rcases hm with ⟨rfl, _, _⟩ | ⟨hs, _⟩ <;> [rfl; omega]
      · exact absurd hm.1 (by omega)
    have hdisj : Disjoint X (ibSuffix h_a h_b 0) :=
      hp0 ▸ Finset.disjoint_iff_inter_eq_empty.mpr hgood.1
    have hsub' : X ⊆ leftBlock h_a h_b := by
      rw [← rightBlock_compl]; intro x hx
      exact Finset.mem_compl.mpr fun hxr ↦ Finset.disjoint_left.mp hdisj hx (by
        rcases Finset.mem_map.mp hxr with ⟨b, _, rfl⟩
        exact Finset.mem_map.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩, rfl⟩)
    exact Finset.eq_of_subset_of_card_le hsub' (by rw [card_leftBlock, hX])

private lemma choose_sideMode_of_shift {h_a h_b d : ℕ} (ha_pos : 0 < h_a)
    (f_ah f_b : Fin h_b ↪o Fin d) (f_a : Fin h_a ↪o Fin d)
    (hsub : Finset.univ.image f_ah ⊆ Finset.univ.image f_a) (hforce0 : Prop) :
    ∃ (s₀ : ℕ) (m : SideMode h_a), sideValid (h_b := h_b) m s₀ ∧
      (hforce0 → s₀ = 0) ∧ (¬ hforce0 → s₀ = orderEmbShift f_ah f_b) ∧
      (0 < s₀ → ∃ hs₁ : sideP1 m - s₀ < h_b, f_a (sideR2 m) = f_ah ⟨sideP1 m - s₀, hs₁⟩ ∧
        ∀ b : Fin h_b, b.1 < sideP1 m → f_b b < f_a (sideR2 m)) := by
  classical
  by_cases h0 : hforce0 ∨ orderEmbShift f_ah f_b = 0
  · refine ⟨0, .free 0 ⟨0, ha_pos⟩, Or.inl ⟨rfl, rfl, rfl⟩,
      fun _ ↦ rfl, fun hnf ↦ (h0.resolve_left hnf).symm, fun hpos ↦ absurd hpos (by omega)⟩
  · push Not at h0
    have hs_pos : 0 < orderEmbShift f_ah f_b := Nat.pos_of_ne_zero h0.2
    obtain ⟨p₁, r₂, hs₁_lt, hs_le, hp_le, hr₂_ge, hr₂_eq, hlt_piv⟩ :=
      exists_pivot_of_pos_orderEmbShift f_ah f_b f_a hsub hs_pos
    by_cases heq : r₂.1 = p₁ - orderEmbShift f_ah f_b
    · exact ⟨orderEmbShift f_ah f_b, .free p₁ r₂, Or.inr ⟨hs_pos, hs_le, hp_le, heq⟩,
        fun hf ↦ absurd hf h0.1, fun _ ↦ rfl, fun _ ↦ ⟨hs₁_lt, hr₂_eq, hlt_piv⟩⟩
    · have hlt : p₁ - orderEmbShift f_ah f_b < r₂.1 := lt_of_le_of_ne hr₂_ge (Ne.symm heq)
      exact ⟨orderEmbShift f_ah f_b, .capped p₁ r₂, ⟨hs_pos, hs_le, hp_le, hlt⟩,
        fun hf ↦ absurd hf h0.1, fun _ ↦ rfl, fun _ ↦ ⟨hs₁_lt, hr₂_eq, hlt_piv⟩⟩

private lemma straightening_step_sub_core {p q : ℕ} (J_a J_b : ArcMinorSeq p q)
    (E : ArcElemSeq p q) {s₀_L s₀_R : ℕ} {m_L m_R : SideMode J_a.sz}
    (hm_L : sideValid (h_b := J_b.sz) m_L s₀_L) (hm_R : sideValid (h_b := J_b.sz) m_R s₀_R)
    (hpiv_L : 0 < s₀_L → ∀ b : Fin J_b.sz, b.1 < sideP1 m_L → J_b.u b < J_a.u (sideR2 m_L))
    (hpiv_R : 0 < s₀_R → ∀ b : Fin J_b.sz, b.1 < sideP1 m_R → J_b.v b < J_a.v (sideR2 m_R))
    (hterm_k_lt : ∀ {k : ℕ} (_hk_le : k ≤ J_b.wt) {N J : Finset (Fin (J_a.sz + J_b.sz))}
      (_hN : N.card = J_a.sz) (_hJ : J.card = J_a.sz) {pm qm}
      (_hpm : pm ∈ sideSet J_a.sz J_b.sz m_L) (_hqm : qm ∈ sideSet J_a.sz J_b.sz m_R)
      (_hL : sideCond J_a.sz J_b.sz m_L pm N) (_hK : sideCond J_a.sz J_b.sz m_R qm J)
      (_hk_gap : 2 * J_b.sz - (sideSz J_b.sz m_L pm + sideSz J_b.sz m_R qm) ≤ J_b.wt - k),
      pairTerm J_a J_b k N J ∈ straightSpan E J_a J_b) :
    evalMinorWord ℤ [J_a, J_b] ∈ straightSpan E J_a J_b := by
  classical
  let h_b := J_b.sz; let D := J_a.sz + h_b; let W := J_a.wt + J_b.wt
  let pairs := (sideSet J_a.sz h_b m_L ×ˢ sideSet J_a.sz h_b m_R).filter
    fun pq ↦ sideSz h_b m_L pq.1 + sideSz h_b m_R pq.2 < 2 * h_b
  let univCard := (Finset.univ : Finset (Fin D)).powersetCard J_a.sz
  let rowSet := fun pm ↦ ((sideL1 J_a.sz h_b m_L pm)ᶜ.powersetCard J_a.sz).filter
    (sideL0 m_L pm ⊆ ·)
  let colSet := fun qm ↦ ((sideL1 J_a.sz h_b m_R qm)ᶜ.powersetCard J_a.sz).filter
    (sideL0 m_R qm ⊆ ·)
  have hex_sum : ∀ p_pair, ∃ a : ℕ → ℤ, p_pair ∈ pairs →
      (∀ k ≤ J_b.wt, J_b.wt - k < 2 * h_b - (sideSz h_b m_L p_pair.1 + sideSz h_b m_R p_pair.2) →
        a k = if k = J_b.wt then sideSgn p_pair.1 * sideSgn p_pair.2 else 0) ∧
      ∑ k ∈ Finset.range (W + 1), a k •
        ∑ N ∈ rowSet p_pair.1, ∑ J ∈ colSet p_pair.2, pairTerm J_a J_b k N J ∈
          straightSpan E J_a J_b := by
    intro ⟨pm, qm⟩
    by_cases hp_pair : (pm, qm) ∈ pairs
    · rcases Finset.mem_filter.mp hp_pair with ⟨hp_prod, hlt_2hb⟩
      rcases Finset.mem_product.mp hp_prod with ⟨hpm, hqm⟩
      obtain ⟨hdisj_L, hcard_L, _⟩ := side_basic_props hm_L hpm
      obtain ⟨hdisj_R, hcard_R, _⟩ := side_basic_props hm_R hqm
      have hcard_L' : (sideL0 m_L pm).card + (sideL1 J_a.sz h_b m_L pm).card = sideSz h_b m_L pm :=
        hcard_L
      have hcard_R' : (sideL0 m_R qm).card + (sideL1 J_a.sz h_b m_R qm).card = sideSz h_b m_R qm :=
        hcard_R
      have hlt_2hb' : sideSz h_b m_L pm + sideSz h_b m_R qm < 2 * h_b := hlt_2hb
      let gap := 2 * h_b - (sideSz h_b m_L pm + sideSz h_b m_R qm)
      let l₀ := min J_b.wt (gap - 1); let k₀ := J_b.wt - l₀
      have hl₀_bd : l₀ + (sideL0 m_L pm).card + (sideL1 J_a.sz h_b m_L pm).card +
          (sideL0 m_R qm).card + (sideL1 J_a.sz h_b m_R qm).card + 1 ≤ 2 * h_b := by
        have hl₀_le : l₀ ≤ gap - 1 := min_le_right _ _; dsimp [gap] at hl₀_le ⊢; omega
      have hk₀_le : k₀ + l₀ ≤ J_a.wt + J_b.wt := by
        have hl₀_nb : l₀ ≤ J_b.wt := min_le_left _ _; dsimp [k₀]; omega
      obtain ⟨a, ha_init, ha_mem⟩ := exists_coeff_specPairHom_relSumF J_a J_b hdisj_L hdisj_R
        hl₀_bd hk₀_le (fun k ↦ if k = J_b.wt then sideSgn pm * sideSgn qm else 0)
      exact ⟨a, fun _ ↦ ⟨fun k _ hk2 ↦ by
        have hl₀_nb : l₀ ≤ J_b.wt := min_le_left _ _
        have hk_ge : k₀ ≤ k := by dsimp [k₀, l₀, gap] at *; omega
        exact ha_init k hk_ge (by dsimp [k₀]; omega),
        bihomogPrecedingSpan_le_straightSpan E J_a J_b ha_mem⟩⟩
    · exact ⟨0, fun h ↦ absurd h hp_pair⟩
  choose a ha using hex_sum
  have hsum_mem : ∑ k ∈ Finset.range (W + 1), ∑ pq ∈ pairs,
      a pq k • ∑ N ∈ rowSet pq.1, ∑ J ∈ colSet pq.2, pairTerm J_a J_b k N J ∈
        straightSpan E J_a J_b := by
    rw [Finset.sum_comm]; exact Submodule.sum_mem _ fun pq hpq ↦ (ha pq hpq).2
  have hother_k : ∑ k ∈ (Finset.range (W + 1)).erase J_b.wt, ∑ pq ∈ pairs,
      a pq k • ∑ N ∈ rowSet pq.1, ∑ J ∈ colSet pq.2, pairTerm J_a J_b k N J ∈
        straightSpan E J_a J_b := by
    refine Submodule.sum_mem _ fun k hk ↦ Submodule.sum_mem _ fun ⟨pm, qm⟩ hpq ↦ ?_
    rcases Finset.mem_erase.mp hk with ⟨hk_ne, hk_r⟩
    have hk_le : k ≤ W := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_r)
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hpq).1 with ⟨hpm, hqm⟩
    by_cases hcond : k ≤ J_b.wt ∧
        J_b.wt - k < 2 * h_b - (sideSz h_b m_L pm + sideSz h_b m_R qm)
    · rw [(ha (pm, qm) hpq).1 k hcond.1 hcond.2, ite_eq_right_iff.mpr fun h ↦ absurd h hk_ne,
        zero_smul]
      exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun N hN ↦
        Submodule.sum_mem _ fun J hJ ↦ ?_)
      have hN_f := Finset.mem_filter.mp hN; have hJ_f := Finset.mem_filter.mp hJ
      have hNc := (Finset.mem_powersetCard.mp hN_f.1).2
      have hJc := (Finset.mem_powersetCard.mp hJ_f.1).2
      have hL1 : Disjoint N (sideL1 J_a.sz h_b m_L pm) := Finset.subset_compl_iff_disjoint_right.mp
        (by simpa [compl_compl] using (Finset.mem_powersetCard.mp hN_f.1).1)
      have hK1 : Disjoint J (sideL1 J_a.sz h_b m_R qm) := Finset.subset_compl_iff_disjoint_right.mp
        (by simpa [compl_compl] using (Finset.mem_powersetCard.mp hJ_f.1).1)
      by_cases hgt : J_b.wt < k
      · rcases pairTerm_eq_zero_or_unit_smul_eval J_a J_b k hNc hJc with h0 | ⟨_, _, _, _, ε, heq⟩
        · rw [h0]; exact Submodule.zero_mem _
        · rw [heq, Units.smul_def]
          exact Submodule.smul_mem _ (ε : ℤ) <| bihomogPrecedingSpan_le_straightSpan E J_a J_b <|
            mul_eval_mem_bihomogPrecedingSpan_left rfl (by change (W - k) + k = W; omega)
              ((ArcMinorSeq.lt_iff _ J_a).mpr (Or.inr (Or.inl ⟨rfl, by dsimp [W]; omega⟩)))
      · have hle : k ≤ J_b.wt := not_lt.mp hgt
        exact hterm_k_lt hle hNc hJc hpm hqm ⟨hN_f.2, hL1⟩ ⟨hJ_f.2, hK1⟩ (by
          change 2 * h_b - (sideSz h_b m_L pm + sideSz h_b m_R qm) ≤ J_b.wt - k
          by_contra hlt_gap; exact hcond ⟨hle, not_le.mp hlt_gap⟩)
  have hnb_mem : ∑ pq ∈ pairs, a pq J_b.wt •
      ∑ N ∈ rowSet pq.1, ∑ J ∈ colSet pq.2, pairTerm J_a J_b J_b.wt N J ∈
        straightSpan E J_a J_b := by
    have hnb_r : J_b.wt ∈ Finset.range (W + 1) := Finset.mem_range.mpr (by dsimp [W]; omega)
    rw [← Finset.add_sum_erase _ _ hnb_r] at hsum_mem
    simpa only [add_sub_cancel_right] using Submodule.sub_mem _ hsum_mem hother_k
  let FL := fun N ↦ (sideSet J_a.sz h_b m_L).filter (fun pm ↦ sideCond J_a.sz h_b m_L pm N)
  let FR := fun J ↦ (sideSet J_a.sz h_b m_R).filter (fun qm ↦ sideCond J_a.sz h_b m_R qm J)
  let c : Finset (Fin D) → Finset (Fin D) → ℤ := fun N J ↦
    ∑ pq ∈ (FL N ×ˢ FR J).filter (fun pq ↦ sideSz h_b m_L pq.1 + sideSz h_b m_R pq.2 < 2 * h_b),
      sideSgn pq.1 * sideSgn pq.2
  have hrow_col : ∀ pm qm,
      (∑ N ∈ rowSet pm, ∑ J ∈ colSet qm, pairTerm J_a J_b J_b.wt N J) =
        ∑ N ∈ univCard, ∑ J ∈ univCard,
          if sideCond J_a.sz h_b m_L pm N ∧ sideCond J_a.sz h_b m_R qm J
          then pairTerm J_a J_b J_b.wt N J else 0 := fun pm qm ↦ by
    have hrc : ∀ (L₀ L₁ : Finset (Fin D)),
        ((L₁ᶜ.powersetCard J_a.sz).filter (L₀ ⊆ ·)) =
          univCard.filter (fun N ↦ L₀ ⊆ N ∧ Disjoint N L₁) := fun L₀ L₁ ↦ by
      ext N; simp only [univCard, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, Finset.subset_compl_iff_disjoint_left, disjoint_comm]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h2, h3, h1⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h3, h1⟩, h2⟩⟩
    dsimp only [rowSet, colSet]; rw [hrc, hrc, Finset.sum_filter]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [Finset.sum_filter]; by_cases hL : sideCond J_a.sz h_b m_L pm N
    · have hL' : sideL0 m_L pm ⊆ N ∧ Disjoint N (sideL1 J_a.sz h_b m_L pm) := hL
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hL' h]
      refine Finset.sum_congr rfl fun J _ ↦ by
        by_cases hR : sideCond J_a.sz h_b m_R qm J <;> simp [hL, hR]
    · have hL' : ¬ (sideL0 m_L pm ⊆ N ∧ Disjoint N (sideL1 J_a.sz h_b m_L pm)) := hL
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hL']
      exact (Finset.sum_eq_zero fun J _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hL).symm
  have hcoeff_eq : (∑ pq ∈ pairs, a pq J_b.wt •
      ∑ N ∈ rowSet pq.1, ∑ J ∈ colSet pq.2, pairTerm J_a J_b J_b.wt N J) =
      ∑ N ∈ univCard, ∑ J ∈ univCard, c N J • pairTerm J_a J_b J_b.wt N J := by
    have h1 : (∑ pq ∈ pairs, a pq J_b.wt •
        ∑ N ∈ rowSet pq.1, ∑ J ∈ colSet pq.2, pairTerm J_a J_b J_b.wt N J) =
        ∑ pq ∈ pairs, ∑ N ∈ univCard, ∑ J ∈ univCard,
          if sideCond J_a.sz h_b m_L pq.1 N ∧ sideCond J_a.sz h_b m_R pq.2 J
          then (sideSgn pq.1 * sideSgn pq.2) • pairTerm J_a J_b J_b.wt N J else 0 := by
      refine Finset.sum_congr rfl fun pq hpq ↦ ?_
      have hlt_2hb := (Finset.mem_filter.mp hpq).2
      have ha_pq : a pq J_b.wt = sideSgn pq.1 * sideSgn pq.2 := by
        simpa using (ha pq hpq).1 J_b.wt le_rfl (by omega)
      rw [ha_pq, hrow_col pq.1 pq.2, Finset.smul_sum]
      refine Finset.sum_congr rfl fun N _ ↦ ?_
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun J _ ↦ by rw [smul_ite, smul_zero]
    rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [← Finset.sum_filter]
    have hfilt : pairs.filter (fun pq ↦
        sideCond J_a.sz h_b m_L pq.1 N ∧ sideCond J_a.sz h_b m_R pq.2 J) =
        (FL N ×ˢ FR J).filter fun pq ↦ sideSz h_b m_L pq.1 + sideSz h_b m_R pq.2 < 2 * h_b := by
      ext ⟨pm, qm⟩; simp only [pairs, FL, FR, Finset.mem_filter, Finset.mem_product]
      exact ⟨fun ⟨⟨⟨h1, h2⟩, hlt⟩, h3, h4⟩ ↦ ⟨⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩, hlt⟩,
        fun ⟨⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩, hlt⟩ ↦ ⟨⟨⟨h1, h2⟩, hlt⟩, h3, h4⟩⟩
    rw [hfilt, ← Finset.sum_smul]
  rw [hcoeff_eq] at hnb_mem
  have hc_prop : ∀ N ∈ univCard, ∀ J ∈ univCard,
      (sideGood J_a.sz h_b m_L N ∧ sideGood J_a.sz h_b m_R J → c N J = 1) ∧
      (sideGood J_a.sz h_b m_L N ∧ sideGood J_a.sz h_b m_R J ∨
        c N J • pairTerm J_a J_b J_b.wt N J ∈ straightSpan E J_a J_b) := by
    intro N hN J hJ
    have hNc := (Finset.mem_powersetCard.mp hN).2
    have hJc := (Finset.mem_powersetCard.mp hJ).2
    obtain ⟨hsumL, htopL⟩ := side_match_sum_and_top J_b.sz_pos hm_L hNc
    obtain ⟨hsumR, htopR⟩ := side_match_sum_and_top J_b.sz_pos hm_R hJc
    have hprod_sum : (∑ pq ∈ FL N ×ˢ FR J, sideSgn pq.1 * sideSgn pq.2) =
        (if sideGood J_a.sz h_b m_L N then 1 else 0) *
        (if sideGood J_a.sz h_b m_R J then 1 else 0) := by
      rw [Finset.sum_product (f := fun pq ↦ sideSgn pq.1 * sideSgn pq.2),
        ← Finset.sum_mul_sum, hsumL, hsumR]
    have hc_all : ∀ (hno : (∀ pm ∈ FL N, sideSz h_b m_L pm < h_b) ∨
        (∀ qm ∈ FR J, sideSz h_b m_R qm < h_b)),
        c N J = (if sideGood J_a.sz h_b m_L N then 1 else 0) *
          (if sideGood J_a.sz h_b m_R J then 1 else 0) := fun hno ↦ by
      rw [← hprod_sum]; dsimp only [c]; congr 1
      refine Finset.filter_true_of_mem fun ⟨pm, qm⟩ hpq ↦ ?_
      rcases Finset.mem_product.mp hpq with ⟨hpm, hqm⟩
      have hL_le : sideSz h_b m_L pm ≤ h_b :=
        (side_basic_props hm_L (Finset.mem_filter.mp hpm).1).2.2
      have hR_le : sideSz h_b m_R qm ≤ h_b :=
        (side_basic_props hm_R (Finset.mem_filter.mp hqm).1).2.2
      dsimp only
      rcases hno with hL | hR
      · have hL' := hL pm hpm; omega
      · have hR' := hR qm hqm; omega
    have hzero_of_not_good : ∀ (hc : c N J = (if sideGood J_a.sz h_b m_L N then 1 else 0) *
        (if sideGood J_a.sz h_b m_R J then 1 else 0)),
        ¬ (sideGood J_a.sz h_b m_L N ∧ sideGood J_a.sz h_b m_R J) →
        c N J • pairTerm J_a J_b J_b.wt N J ∈ straightSpan E J_a J_b := fun hc hng ↦ by
      have hc0 : c N J = 0 := by
        rw [hc]
        by_cases hgL : sideGood J_a.sz h_b m_L N
        · have hgR : ¬ sideGood J_a.sz h_b m_R J := fun h ↦ hng ⟨hgL, h⟩
          simp [hgR]
        · simp [hgL]
      rw [hc0, zero_smul]; exact Submodule.zero_mem _
    refine ⟨fun hg ↦ ?_, ?_⟩
    · have hno : (∀ pm ∈ FL N, sideSz h_b m_L pm < h_b) ∨
          (∀ qm ∈ FR J, sideSz h_b m_R qm < h_b) := by
        rcases htopL with hL | ⟨_, _, _, hng⟩
        · exact Or.inl hL
        · exact absurd hg.1 hng
      rw [hc_all hno, ite_eq_left_iff.mpr fun h ↦ absurd hg.1 h,
        ite_eq_left_iff.mpr fun h ↦ absurd hg.2 h, mul_one]
    · by_cases hgood : sideGood J_a.sz h_b m_L N ∧ sideGood J_a.sz h_b m_R J
      · exact Or.inl hgood
      · right; rcases htopL with hL | ⟨p₀, hp₀, hp₀_u, _⟩
        · exact hzero_of_not_good (hc_all (Or.inl hL)) hgood
        · rcases htopR with hR | ⟨q₀, hq₀, hq₀_u, _⟩
          · exact hzero_of_not_good (hc_all (Or.inr hR)) hgood
          · have hp₀_f := Finset.mem_filter.mp hp₀; have hq₀_f := Finset.mem_filter.mp hq₀
            have hp₀_sz := (hp₀_u p₀ hp₀).mpr rfl
            have hq₀_sz := (hq₀_u q₀ hq₀).mpr rfl
            exact Submodule.smul_mem _ _ <| hterm_k_lt le_rfl hNc hJc hp₀_f.1 hq₀_f.1
              hp₀_f.2 hq₀_f.2 (by rw [hp₀_sz, hq₀_sz]; omega)
  have hIa_mem : leftBlock J_a.sz h_b ∈ univCard := Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, card_leftBlock J_a.sz h_b⟩
  have hIa_coeff : c (leftBlock J_a.sz h_b) (leftBlock J_a.sz h_b) = 1 := by
    have hgood_self : ∀ m : SideMode J_a.sz, sideGood J_a.sz h_b m (leftBlock J_a.sz h_b) :=
      fun m ↦ ⟨Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_right
        (ibSuffix_subset_rightBlock _ _ _) (disjoint_leftBlock_rightBlock _ _)),
        Finset.disjoint_iff_inter_eq_empty.mp (by
          rw [leftBlock_compl]
          exact Disjoint.mono_right (iaPrefix_subset_leftBlock _ _ _)
            (disjoint_leftBlock_rightBlock _ _).symm)⟩
    exact (hc_prop _ hIa_mem _ hIa_mem).1 ⟨hgood_self _, hgood_self _⟩
  have hother_NJ : ∑ p_nj ∈ (univCard ×ˢ univCard).erase
      (leftBlock J_a.sz h_b, leftBlock J_a.sz h_b),
      c p_nj.1 p_nj.2 • pairTerm J_a J_b J_b.wt p_nj.1 p_nj.2 ∈ straightSpan E J_a J_b := by
    refine Submodule.sum_mem _ fun ⟨N, J⟩ hNJ ↦ ?_
    rcases Finset.mem_erase.mp hNJ with ⟨hne, hmem⟩
    rcases Finset.mem_product.mp hmem with ⟨hN, hJ⟩
    rcases (hc_prop N hN J hJ).2 with ⟨hgL, hgR⟩ | hmem_s
    · have hNc := (Finset.mem_powersetCard.mp hN).2
      have hJc := (Finset.mem_powersetCard.mp hJ).2
      rw [(hc_prop N hN J hJ).1 ⟨hgL, hgR⟩, one_smul]
      rcases pairTerm_eq_zero_or_unit_smul_eval J_a J_b J_b.wt hNc hJc with h0 |
        ⟨hu_up, hv_up, _, _, ε, heq⟩
      · rw [h0]; exact Submodule.zero_mem _
      · rw [heq, Nat.add_sub_cancel_right, Units.smul_def]
        exact Submodule.smul_mem _ (ε : ℤ) <| bihomogPrecedingSpan_le_straightSpan E J_a J_b <|
          mul_eval_mem_bihomogPrecedingSpan_left rfl rfl <|
            upper_minor_lt_of_good_sets J_a J_b hNc hJc
              (good_side_of_match hm_L J_a.u J_b.u hpiv_L hNc hgL)
              (good_side_of_match hm_R J_a.v J_b.v hpiv_R hJc hgR) hne hu_up hv_up
    · exact hmem_s
  have hIa_prod : (leftBlock J_a.sz h_b, leftBlock J_a.sz h_b) ∈ univCard ×ˢ univCard :=
    Finset.mem_product.mpr ⟨hIa_mem, hIa_mem⟩
  rw [← Finset.sum_product' (s := univCard) (t := univCard)
    (f := fun N J ↦ c N J • pairTerm J_a J_b J_b.wt N J),
    ← Finset.add_sum_erase (univCard ×ˢ univCard) _ hIa_prod] at hnb_mem
  have hres := Submodule.sub_mem _ hnb_mem hother_NJ
  rw [add_sub_cancel_right, hIa_coeff, one_smul, pairTerm_leftBlock_self, ← evalMinorWord_pair]
    at hres
  exact hres

private lemma elem_norm_cast_u {p q : ℕ} {E : ArcElemSeq p q} {J : ArcMinorSeq p q}
    (h : E.norm = J) (r : Fin J.sz) :
    E.norm.u ⟨r.1, (congr_arg ArcMinorSeq.sz h).symm ▸ r.2⟩ = J.u r := by
  subst h; rfl

private lemma elem_norm_cast_v {p q : ℕ} {E : ArcElemSeq p q} {J : ArcMinorSeq p q}
    (h : E.norm = J) (r : Fin J.sz) :
    E.norm.v ⟨r.1, (congr_arg ArcMinorSeq.sz h).symm ▸ r.2⟩ = J.v r := by
  subst h; rfl

private lemma elem_norm_image_lt_u_eq {p q : ℕ} {E : ArcElemSeq p q} {J : ArcMinorSeq p q}
    (h : E.norm = J) (k : ℕ) :
    (Finset.univ.filter fun r : Fin E.sz ↦ r.1 < k).image E.norm.u =
      (Finset.univ.filter fun r : Fin J.sz ↦ r.1 < k).image J.u := by
  subst h; rfl

private lemma elem_norm_image_lt_v_eq {p q : ℕ} {E : ArcElemSeq p q} {J : ArcMinorSeq p q}
    (h : E.norm = J) (k : ℕ) :
    (Finset.univ.filter fun r : Fin E.sz ↦ r.1 < k).image E.norm.v =
      (Finset.univ.filter fun r : Fin J.sz ↦ r.1 < k).image J.v := by
  subst h; rfl

private lemma straightening_step_sub {p q : ℕ} {E E_a : ArcElemSeq p q} {J_a J_b : ArcMinorSeq p q}
    (_hlt : J_a < J_b) (hnorm : E_a.norm = J_a) (hdom : E.DomLE E_a)
    (hmax : ∀ E'' : ArcElemSeq p q, E''.norm = J_a → E.DomLE E'' → E'' ≤ E_a)
    (hnot : ¬ IsGreaterThan E_a J_b) (hsz_lt : J_b.sz < J_a.sz) :
    evalMinorWord ℤ [J_a, J_b] ∈ straightSpan E J_a J_b := by
  have hE_sz : E_a.sz = J_a.sz := congr_arg ArcMinorSeq.sz hnorm
  have hsz_E : J_b.sz ≤ E_a.sz := hE_sz ▸ hsz_lt.le
  have hsz_Eb : J_b.sz ≤ E.sz := hsz_E.trans hdom.1
  let h_b := J_b.sz
  let E_ah := (E_a.trunc h_b J_b.sz_pos hsz_E).norm
  let E_bh := (E.trunc h_b J_b.sz_pos hsz_Eb).norm
  have hb_lt_Ea : h_b < E_a.sz := hE_sz ▸ hsz_lt
  have hm_a_eq : (E_a.trunc h_b J_b.sz_pos hsz_E).wt =
      E_bh.wt + leftShift E E_ah hsz_Eb + rightShift E E_ah hsz_Eb := by
    have h1 : leftShift E E_ah hsz_Eb + rightShift E E_ah hsz_Eb + E_bh.wt =
        (E_a.trunc h_b J_b.sz_pos hsz_E).wt := by
      change _ + _ + (E.trunc h_b J_b.sz_pos (hb_lt_Ea.le.trans hdom.1)).norm.wt = _
      rw [ArcElemSeq.norm_wt]
      exact leftShift_add_rightShift_norm_trunc hdom
        (fun E'' h1 h2 ↦ hmax E'' (h1.trans hnorm) h2) J_b.sz_pos hb_lt_Ea
    omega
  have hshift_gt : (E_a.trunc h_b J_b.sz_pos hsz_E).wt + leftShift E_a J_b hsz_E +
      rightShift E_a J_b hsz_E > J_b.wt :=
    not_le.mp (mt (isGreaterThan_iff_shift_le hsz_E).mpr hnot)
  have hnorm_uv := memSubMinorSet_norm_trunc rfl hdom J_b.sz_pos hsz_E
  obtain ⟨s₀_L, m_L, hm_L, hsL_0, hsL_pos, hpiv_L⟩ := choose_sideMode_of_shift J_a.sz_pos E_ah.u
    J_b.u J_a.u (hnorm ▸ hnorm_uv.2.1) (J_b.wt < (E_a.trunc h_b J_b.sz_pos hsz_E).wt)
  obtain ⟨s₀_R, m_R, hm_R, hsR_0, hsR_pos, hpiv_R⟩ := choose_sideMode_of_shift J_a.sz_pos E_ah.v
    J_b.v J_a.v (hnorm ▸ hnorm_uv.2.2.1) (J_b.wt < (E_a.trunc h_b J_b.sz_pos hsz_E).wt)
  have hwt_ineq : (E_a.trunc h_b J_b.sz_pos hsz_E).wt + s₀_L + s₀_R > J_b.wt := by
    by_cases hlt_m : J_b.wt < (E_a.trunc h_b J_b.sz_pos hsz_E).wt
    · omega
    · rw [hsL_pos hlt_m, hsR_pos hlt_m, ← leftShift_eq_orderEmbShift E_a J_b hsz_E,
        ← rightShift_eq_orderEmbShift E_a J_b hsz_E]; exact hshift_gt
  have hterm_k_lt : ∀ {k : ℕ} (hk_le : k ≤ J_b.wt) {N J : Finset (Fin (J_a.sz + h_b))}
      (hN : N.card = J_a.sz) (hJ : J.card = J_a.sz) {pm qm}
      (hpm : pm ∈ sideSet J_a.sz h_b m_L) (hqm : qm ∈ sideSet J_a.sz h_b m_R)
      (hL : sideCond J_a.sz h_b m_L pm N) (hK : sideCond J_a.sz h_b m_R qm J)
      (hk_gap : 2 * h_b - (sideSz h_b m_L pm + sideSz h_b m_R qm) ≤ J_b.wt - k),
      pairTerm J_a J_b k N J ∈ straightSpan E J_a J_b := by
    intro k hk_le N J hN hJ pm qm hpm hqm hL hK hk_gap
    rcases pairTerm_eq_zero_or_unit_smul_eval J_a J_b k hN hJ with h0 |
      ⟨_, _, hu_lo, hv_lo, ε, heq⟩
    · rw [h0]; exact Submodule.zero_mem _
    · rw [heq, Units.smul_def]; refine Submodule.smul_mem _ (ε : ℤ) ?_
      refine pair_not_gt_mem_straightSpan rfl (by simp; omega) ?_
      let K_lo : ArcMinorSeq p q :=
        ⟨h_b, J_b.sz_pos, k, sortFinEmbedding ⟨_, hu_lo⟩, sortFinEmbedding ⟨_, hv_lo⟩⟩
      change ¬ IsGreaterThan E K_lo; rw [isGreaterThan_iff_shift_le (J' := K_lo) hsz_Eb]
      have hNc : Nᶜ.card = h_b := by
        have hc := Finset.card_add_card_compl N; rw [Fintype.card_fin, hN] at hc; omega
      have hJc : Jᶜ.card = h_b := by
        have hc := Finset.card_add_card_compl J; rw [Fintype.card_fin, hJ] at hc; omega
      have hsh_sub := shift_norm_trunc_le_of_subset hdom
        (fun E'' h1 h2 ↦ hmax E'' (h1.trans hnorm) h2) J_b.sz_pos hb_lt_Ea
      have hshL : leftShift E E_ah hsz_Eb + s₀_L ≤
          leftShift E K_lo hsz_Eb + (h_b - sideSz h_b m_L pm) := by
        have hbd := side_shift_bound hsz_lt J_a.u J_b.u E_ah.u E_bh.u
          (fun g hg ↦ hsh_sub.1 (hnorm ▸ hg)) hm_L hpiv_L
          (fun i₁ i₂ hpiv hlt_i g_K s hs ↦ by
            let i₂' : Fin E_a.sz := ⟨i₂.1, hE_sz.symm ▸ i₂.2⟩
            have hpiv' : E_a.norm.u i₂' = E_ah.u i₁ :=
              (elem_norm_cast_u hnorm i₂).trans hpiv
            have hm_u := elem_norm_image_lt_u_eq hnorm i₂.1
            have hs' : s ≤ (Finset.univ.image g_K ∩ (Finset.univ.filter
                fun r : Fin E_a.sz ↦ r.1 < i₂'.1).image E_a.norm.u).card := by
              change s ≤ (Finset.univ.image g_K ∩ (Finset.univ.filter
                fun r : Fin E_a.sz ↦ r.1 < i₂.1).image E_a.norm.u).card
              rw [hm_u]; exact hs
            have h1 := leftShift_gt_of_lt_pivot hdom
              (fun E'' h1 h2 ↦ hmax E'' (h1.trans hnorm) h2) J_b.sz_pos hb_lt_Ea
              hpiv' hlt_i (K := ⟨h_b, J_b.sz_pos, 0, g_K, J_b.v⟩) rfl hs'
            have hL₁ := leftShift_eq_orderEmbShift E
              (E_a.trunc h_b J_b.sz_pos hb_lt_Ea.le).norm (hb_lt_Ea.le.trans hdom.1)
            have hL₂ := leftShift_eq_orderEmbShift E
              ⟨h_b, J_b.sz_pos, 0, g_K, J_b.v⟩ (rfl.trans_le (hb_lt_Ea.le.trans hdom.1))
            rw [hL₁, hL₂] at h1; exact h1)
          hpm hNc hL hu_lo
        have hL₁ := leftShift_eq_orderEmbShift E E_ah hsz_Eb
        have hL₂ := leftShift_eq_orderEmbShift E K_lo hsz_Eb
        rw [hL₁, hL₂]; exact hbd
      have hshR : rightShift E E_ah hsz_Eb + s₀_R ≤
          rightShift E K_lo hsz_Eb + (h_b - sideSz h_b m_R qm) := by
        have hbd := side_shift_bound hsz_lt J_a.v J_b.v E_ah.v E_bh.v
          (fun g hg ↦ hsh_sub.2 (hnorm ▸ hg)) hm_R hpiv_R
          (fun i₁ i₂ hpiv hlt_i g_K s hs ↦ by
            let i₂' : Fin E_a.sz := ⟨i₂.1, hE_sz.symm ▸ i₂.2⟩
            have hpiv' : E_a.norm.v i₂' = E_ah.v i₁ :=
              (elem_norm_cast_v hnorm i₂).trans hpiv
            have hm_v := elem_norm_image_lt_v_eq hnorm i₂.1
            have hs' : s ≤ (Finset.univ.image g_K ∩ (Finset.univ.filter
                fun r : Fin E_a.sz ↦ r.1 < i₂'.1).image E_a.norm.v).card := by
              change s ≤ (Finset.univ.image g_K ∩ (Finset.univ.filter
                fun r : Fin E_a.sz ↦ r.1 < i₂.1).image E_a.norm.v).card
              rw [hm_v]; exact hs
            have h1 := rightShift_gt_of_lt_pivot hdom
              (fun E'' h1 h2 ↦ hmax E'' (h1.trans hnorm) h2) J_b.sz_pos hb_lt_Ea
              hpiv' hlt_i (K := ⟨h_b, J_b.sz_pos, 0, J_b.u, g_K⟩) rfl hs'
            have hR₁ := rightShift_eq_orderEmbShift E
              (E_a.trunc h_b J_b.sz_pos hb_lt_Ea.le).norm (hb_lt_Ea.le.trans hdom.1)
            have hR₂ := rightShift_eq_orderEmbShift E
              ⟨h_b, J_b.sz_pos, 0, J_b.u, g_K⟩ (rfl.trans_le (hb_lt_Ea.le.trans hdom.1))
            rw [hR₁, hR₂] at h1; exact h1)
          hqm hJc hK hv_lo
        have hR₁ := rightShift_eq_orderEmbShift E E_ah hsz_Eb
        have hR₂ := rightShift_eq_orderEmbShift E K_lo hsz_Eb
        rw [hR₁, hR₂]; exact hbd
      have hszL_le : sideSz h_b m_L pm ≤ h_b := (side_basic_props hm_L hpm).2.2
      have hszR_le : sideSz h_b m_R qm ≤ h_b := (side_basic_props hm_R hqm).2.2
      have hwt_eb : (E.trunc K_lo.sz K_lo.sz_pos hsz_Eb).wt = E_bh.wt := (ArcElemSeq.norm_wt _).symm
      change ¬ (E.trunc K_lo.sz K_lo.sz_pos hsz_Eb).wt +
        leftShift E K_lo hsz_Eb + rightShift E K_lo hsz_Eb ≤ k
      omega
  exact straightening_step_sub_core J_a J_b E hm_L hm_R
    (fun hpos b hb ↦ (hpiv_L hpos).2.2 b hb) (fun hpos b hb ↦ (hpiv_R hpos).2.2 b hb) hterm_k_lt

private lemma trunc_emb_eq_castLE {h_t h_E h_J d : ℕ} (htE : h_t ≤ h_E) (htJ : h_t ≤ h_J)
    (ht_eq_E : h_E = h_t) (ht_eq_J : h_t = h_J) (f_t : Fin h_t ↪ Fin d) (f_E : Fin h_E ↪ Fin d)
    (f_J : Fin h_J ↪o Fin d) (hft : ∀ i : Fin h_t, f_t i = f_E (Fin.castLE htE i))
    (himg_EJ : Finset.univ.image f_E = Finset.univ.image f_J) :
    ∀ r : Fin h_t, sortFinEmbedding f_t r = f_J (Fin.castLE htJ r) := by
  let g : Fin h_t ↪o Fin d := (Fin.castLEOrderEmb htJ).trans f_J
  have himg_tE : Finset.univ.image f_t = Finset.univ.image f_E := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.castLE htE i, (hft i).symm.trans hi⟩,
      fun ⟨j, hj⟩ ↦ ⟨⟨j.1, ht_eq_E ▸ j.2⟩, (hft ⟨j.1, ht_eq_E ▸ j.2⟩).trans (by
        convert hj using 2; exact Fin.ext rfl)⟩⟩
  have himg_Jg : Finset.univ.image f_J = Finset.univ.image g.toEmbedding := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, g]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.1, ht_eq_J ▸ j.2⟩, by convert hj using 2; exact Fin.ext rfl⟩,
      fun ⟨i, hi⟩ ↦ ⟨Fin.castLE htJ i, hi⟩⟩
  have heq : sortFinEmbedding f_t = g := (sortFinEmbedding_eq_of_image_eq
    (himg_tE.trans (himg_EJ.trans himg_Jg))).trans (sortFinEmbedding_toEmbedding g)
  intro r; exact congr_fun (congr_arg DFunLike.coe heq) r

/-- Bihomogeneous fiber-maximal straightening step (Lemma 7.2): if $E \le E_a$, $E_a$ is largest
in $\{E'' \in \mathcal{E}(J_a) \mid E \le E''\}$, $J_a \prec J_b$, and $J_b$ is not greater than
$E_a$, then $J_a \cdot J_b$ belongs to `straightSpan E J_a J_b`. -/
theorem straightening_step_bihomog {p q : ℕ} {E E_a : ArcElemSeq p q}
    {J_a J_b : ArcMinorSeq p q} (hlt : J_a < J_b) (hnorm : E_a.norm = J_a)
    (hdom : E.DomLE E_a)
    (hmax : ∀ E'' : ArcElemSeq p q, E''.norm = J_a → E.DomLE E'' → E'' ≤ E_a)
    (hnot : ¬ IsGreaterThan E_a J_b) :
    evalMinorWord ℤ [J_a, J_b] ∈ straightSpan E J_a J_b := by
  have hsz_ba : J_b.sz ≤ J_a.sz := by
    rcases (ArcMinorSeq.lt_iff J_a J_b).mp hlt with h1 | ⟨h1, _⟩ | ⟨h1, _, _⟩ <;> omega
  rcases eq_or_lt_of_le hsz_ba with hsz_eq | hsz_lt
  · have hE_sz : E_a.sz = J_a.sz := congr_arg ArcMinorSeq.sz hnorm
    have hsz_E : J_b.sz ≤ E_a.sz := hE_sz ▸ hsz_ba
    have hu_img : Finset.univ.image E_a.u = Finset.univ.image J_a.u := by
      have h_u : Finset.univ.image E_a.norm.u = Finset.univ.image J_a.u := by rw [hnorm]
      rw [← image_univ_sortFinEmbedding E_a.u, ← ArcElemSeq.norm_u]; exact h_u
    have hv_img : Finset.univ.image E_a.v = Finset.univ.image J_a.v := by
      have h_v : Finset.univ.image E_a.norm.v = Finset.univ.image J_a.v := by rw [hnorm]
      rw [← image_univ_sortFinEmbedding E_a.v, ← ArcElemSeq.norm_v]; exact h_v
    have hu_tr : ∀ r : Fin J_b.sz,
        (E_a.trunc J_b.sz J_b.sz_pos hsz_E).norm.u r = J_a.u (Fin.castLE hsz_ba r) := fun r ↦ by
      rw [ArcElemSeq.norm_u]; exact trunc_emb_eq_castLE hsz_E hsz_ba (hE_sz.trans hsz_eq.symm)
        hsz_eq _ E_a.u J_a.u (fun _ ↦ rfl) hu_img r
    have hv_tr : ∀ r : Fin J_b.sz,
        (E_a.trunc J_b.sz J_b.sz_pos hsz_E).norm.v r = J_a.v (Fin.castLE hsz_ba r) := fun r ↦ by
      rw [ArcElemSeq.norm_v]; exact trunc_emb_eq_castLE hsz_E hsz_ba (hE_sz.trans hsz_eq.symm)
        hsz_eq _ E_a.v J_a.v (fun _ ↦ rfl) hv_img r
    exact bihomogPrecedingSpan_le_straightSpan E J_a J_b <|
      pair_mem_bihomogPrecedingSpan_of_prefix_norm hlt hnorm hnot hsz_E hsz_ba hu_tr hv_tr
        fun hbad ↦ absurd hsz_eq (ne_of_lt hbad)
  · exact straightening_step_sub hlt hnorm hdom hmax hnot hsz_lt

/-- Literal statement of Lemma 7.2 (`lemma:straight1`): $J_a \cdot J_b = \sum_i K_i f_i$ where
each $K_i$ satisfies either $K_i \prec J_a$ or $K_i$ is not greater than $E$. -/
theorem exists_sum_lt_or_not_isGreaterThan {p q : ℕ} {E E_a : ArcElemSeq p q}
    {J_a J_b : ArcMinorSeq p q} (hlt : J_a < J_b) (hnorm : E_a.norm = J_a)
    (hdom : E.DomLE E_a)
    (hmax : ∀ E'' : ArcElemSeq p q, E''.norm = J_a → E.DomLE E'' → E'' ≤ E_a)
    (hnot : ¬ IsGreaterThan E_a J_b) :
    ∃ (ι : Type) (_ : Fintype ι) (K : ι → ArcMinorSeq p q) (f : ι → ArcMatRing p q),
      J_a.eval ℤ * J_b.eval ℤ = ∑ i, (K i).eval ℤ * f i ∧
      ∀ i, K i < J_a ∨ ¬ IsGreaterThan E (K i) := by
  classical
  have hmem := straightening_step_bihomog hlt hnorm hdom hmax hnot
  rw [straightSpan, Submodule.mem_sup] at hmem
  rcases hmem with ⟨f₁, hf₁, f₂, hf₂, hsum_eq⟩
  obtain ⟨s₁, c₁, hs₁, hf₁_eq⟩ := exists_sum_of_mem_bihomogPrecedingSpan ℤ hf₁
  rw [Submodule.mem_span_set'] at hf₂
  rcases hf₂ with ⟨n₂, c₂, g₂, hf₂_eq⟩
  have hg₂_prop : ∀ i : Fin n₂, ∃ (K : ArcMinorSeq p q) (w : List (ArcMinorSeq p q)),
      ¬ IsGreaterThan E K ∧ (g₂ i : ArcMatRing p q) = K.eval ℤ * evalMinorWord ℤ w := fun i ↦ by
    rcases (g₂ i).2 with ⟨K, w, hnotK, _, _, heq⟩; exact ⟨K, w, hnotK, heq⟩
  choose K₂ w₂ hnot₂ hg₂_eq using hg₂_prop
  have hw₁_ne : ∀ β ∈ s₁, β ≠ [] := fun β hβ hnil ↦ by
    have hD := (hs₁ β hβ).2.1
    rw [hnil, List.map_nil, List.sum_nil] at hD; have := J_a.sz_pos; omega
  refine ⟨({β : List (ArcMinorSeq p q) // β ∈ s₁} ⊕ Fin n₂), inferInstance,
    Sum.elim (fun β ↦ β.1.head (hw₁_ne β.1 β.2)) K₂,
    Sum.elim (fun β ↦ MvPolynomial.C (c₁ β.1) * evalMinorWord ℤ β.1.tail)
      (fun i ↦ MvPolynomial.C (c₂ i) * evalMinorWord ℤ (w₂ i)), ?_, ?_⟩
  · have hprod : J_a.eval ℤ * J_b.eval ℤ = f₁ + f₂ := by
      rw [← evalMinorWord_pair]; exact hsum_eq.symm
    rw [hprod, Fintype.sum_sum_type, Finset.univ_eq_attach]
    congr 1
    · rw [hf₁_eq, ← Finset.sum_attach s₁]
      refine Finset.sum_congr rfl fun ⟨β, hβ⟩ _ ↦ ?_
      dsimp only [Sum.elim_inl]
      have hterm : evalMinorWord ℤ β = (β.head (hw₁_ne β hβ)).eval ℤ * evalMinorWord ℤ β.tail := by
        conv_lhs => rw [← List.cons_head_tail (hw₁_ne β hβ), evalMinorWord_cons]
      rw [MvPolynomial.smul_eq_C_mul, hterm, mul_left_comm]
    · rw [← hf₂_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [Sum.elim_inr]; rw [hg₂_eq i, MvPolynomial.smul_eq_C_mul, mul_left_comm]
  · rintro (⟨β, hβ⟩ | i)
    · left; rcases β with _ | ⟨K₀, ws⟩
      · exact absurd rfl (hw₁_ne _ hβ)
      · cases (hs₁ (K₀ :: ws) hβ).1 with
        | rel hlt_h => exact hlt_h
        | cons htail => exact absurd htail (by simp)
    · right; exact hnot₂ i

end StraighteningStepSection

end Papers.arxiv_2108_06864
