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

public import Papers.arxiv_2108_06864.StandardMonomials

/-!
# Shift Numbers and Dominance Criteria for Standard Monomials

Combinatorial shift invariants and dominance criteria characterizing when a minor sequence is
greater than an element sequence in the arc space of a determinantal variety:

1. **Row and column shift numbers $L(E, J')$ and $R(E, J')$**: minimal shift `orderEmbShift` on
   sorted index embeddings (with replacement and pivot shift bounds), `leftShift` and
   `rightShift`, threshold characterizations (`leftShift_le_iff`, `exists_lt_of_pos_leftShift`,
   and column analogues), prefix-truncation invariance, and index-replacement lower bounds
   (`leftShift_replace`, `rightShift_replace`).
2. **Dominance criterion and two-factor standardness**: `IsGreaterThan`, the sharp weight-shift
   inequality (`isGreaterThan_iff_shift_le`), a concrete counterexample
   (`lemma_5_4_literal_counterexample`) on $2 \times 2$ matrix arc space to the transposed
   subtraction printed in the source statement, and equivalence with two-factor standardness of
   $\|E(h')\| J'$ (`isGreaterThan_iff_isStandardMinorWord`).

## Main declarations

- `Papers.«arxiv-2108.06864».orderEmbShift`, `Papers.«arxiv-2108.06864».leftShift`,
  `Papers.«arxiv-2108.06864».rightShift`, `Papers.«arxiv-2108.06864».leftShift_replace`,
  `Papers.«arxiv-2108.06864».rightShift_replace`
- `Papers.«arxiv-2108.06864».IsGreaterThan`,
  `Papers.«arxiv-2108.06864».isGreaterThan_iff_shift_le`,
  `Papers.«arxiv-2108.06864».lemma_5_4_literal_counterexample`,
  `Papers.«arxiv-2108.06864».isGreaterThan_iff_isStandardMinorWord`

## Source correspondence

- Andrew R. Linshaw and Bailin Song, *Standard monomials and invariant theory for arc spaces I:
  general linear group*, `arXiv:2108.06864v4` (`main.tex`,
  Section 5):
  - Subsection 5.1 and Lemma 5.2 (`lemma:replace`): `orderEmbShift`, `leftShift`, `rightShift`,
    `leftShift_le_iff`, `rightShift_le_iff`, `exists_lt_of_pos_leftShift`,
    `exists_lt_of_pos_rightShift`, `leftShift_trunc`, `rightShift_trunc`, `leftShift_replace`,
    `rightShift_replace`.
  - Subsection 5.2, Lemma 5.4 (`lemma:critgreat`), and Corollary 5.5 (`cor:critgreat1`):
    `IsGreaterThan`, `isGreaterThan_trunc_iff`, `isGreaterThan_iff_shift_le`,
    `isGreaterThan_iff_shift_le_int`, `lemma_5_4_literal_counterexample`,
    `isGreaterThan_iff_isStandardMinorWord`.

## Formalization notes

- In `arXiv:2108.06864v4`, Lemma 5.4 (`lemma:critgreat`, `main.tex` line 703; echoed at lines 751
  and 759) prints the subtraction in transposed order as $\mathrm{wt}(E(h')) - \mathrm{wt}(J') \ge
  L(E, J') + R(E, J')$, whereas its proof (lines 731, 748) and downstream uses (line 805 and
  Section 7 lines 1093, 1148) establish and use $\mathrm{wt}(J') - \mathrm{wt}(E(h')) \ge L(E, J')
  + R(E, J')$. `lemma_5_4_literal_counterexample` gives a counterexample on the $2 \times 2$
  matrix arc space, and `isGreaterThan_iff_shift_le` proves the sharp repaired equivalence.
-/

@[expose] public section

namespace Papers.arxiv_2108_06864

/-! ### 1. Shift numbers $L(E, J')$ and $R(E, J')$ and replacement bounds -/

section ShiftNumbers

/-- Iterated prefix truncation of an element sequence collapses to a single truncation. -/
@[simp, grind =]
theorem ArcElemSeq.trunc_trunc {p q : ℕ} (E : ArcElemSeq p q)
    (s₁ s₂ : ℕ) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (h₁₂ : s₁ ≤ s₂) (h₂ : s₂ ≤ E.sz) :
    (E.trunc s₂ hs₂ h₂).trunc s₁ hs₁ h₁₂ = E.trunc s₁ hs₁ (h₁₂.trans h₂) := by
  ext <;> rfl

/-- Minimal non-negative shift $i_0 \le h$ between two strictly increasing index embeddings
$f, g \colon \mathrm{Fin}\, h \hookrightarrow_o \mathrm{Fin}\, n$ such that $f(i - i_0) \le g(i)$
for all $i_0 \le i < h$. -/
def orderEmbShift {h n : ℕ} (f g : Fin h ↪o Fin n) : ℕ :=
  ((Finset.range (h + 1)).filter fun i₀ ↦
    ∀ (i : Fin h) (hi : i₀ ≤ i.1), f ⟨i.1 - i₀, by omega⟩ ≤ g i).min'
    ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),
      fun i hi ↦ absurd hi (not_le_of_gt i.2)⟩⟩

/-- Definitional unfolding of `orderEmbShift`. -/
theorem orderEmbShift_def {h n : ℕ} (f g : Fin h ↪o Fin n) :
    orderEmbShift f g = ((Finset.range (h + 1)).filter fun i₀ ↦
      ∀ (i : Fin h) (hi : i₀ ≤ i.1), f ⟨i.1 - i₀, by omega⟩ ≤ g i).min'
      ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),
        fun i hi ↦ absurd hi (not_le_of_gt i.2)⟩⟩ := rfl

private lemma orderEmbShift_mem_filter {h n : ℕ} (f g : Fin h ↪o Fin n) :
    orderEmbShift f g ∈ (Finset.range (h + 1)).filter fun i₀ ↦
      ∀ (i : Fin h) (hi : i₀ ≤ i.1), f ⟨i.1 - i₀, by omega⟩ ≤ g i :=
  Finset.min'_mem _ _

/-- Upper bound `orderEmbShift f g ≤ h`. -/
theorem orderEmbShift_le {h n : ℕ} (f g : Fin h ↪o Fin n) : orderEmbShift f g ≤ h :=
  Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (orderEmbShift_mem_filter f g)).1)

/-- Defining dominance property of `orderEmbShift` on indices
$i \ge \mathrm{orderEmbShift}(f, g)$. -/
theorem orderEmbShift_spec {h n : ℕ} (f g : Fin h ↪o Fin n) {i : Fin h}
    (hi : orderEmbShift f g ≤ i.1) : f ⟨i.1 - orderEmbShift f g, by omega⟩ ≤ g i :=
  (Finset.mem_filter.mp (orderEmbShift_mem_filter f g)).2 i hi

/-- Threshold characterization of `orderEmbShift f g ≤ k` for arbitrary $k \in \mathbb{N}$. -/
theorem orderEmbShift_le_iff {h n : ℕ} (f g : Fin h ↪o Fin n) (k : ℕ) :
    orderEmbShift f g ≤ k ↔ ∀ (i : Fin h) (hi : k ≤ i.1), f ⟨i.1 - k, by omega⟩ ≤ g i := by
  refine ⟨fun hk i hi ↦ (f.monotone (Fin.mk_le_mk.mpr (by omega))).trans
    (orderEmbShift_spec f g (hk.trans hi)), fun hall ↦ ?_⟩
  by_cases hk : k ≤ h
  · exact Finset.min'_le _ k
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hall⟩)
  · exact (orderEmbShift_le f g).trans (by omega)

/-- Zero self-shift `orderEmbShift f f = 0`. -/
@[simp, grind =]
theorem orderEmbShift_self {h n : ℕ} (f : Fin h ↪o Fin n) : orderEmbShift f f = 0 :=
  Nat.eq_zero_of_le_zero ((orderEmbShift_le_iff f f 0).mpr fun _ _ ↦ le_rfl)

private lemma exists_lt_of_pos_embShift {h n : ℕ} {f g : Fin h ↪o Fin n}
    (hpos : 0 < orderEmbShift f g) :
    ∃ i₁ : Fin h, orderEmbShift f g - 1 ≤ i₁.1 ∧
      g i₁ < f ⟨i₁.1 - (orderEmbShift f g - 1), by omega⟩ := by
  have hnot : ¬ orderEmbShift f g ≤ orderEmbShift f g - 1 := by omega
  rw [orderEmbShift_le_iff] at hnot; push Not at hnot
  rcases hnot with ⟨i₁, hi₁, hlt⟩; exact ⟨i₁, hi₁, hlt⟩

private lemma card_fin_lt {h m : ℕ} (hm : m ≤ h) :
    (Finset.univ.filter fun j : Fin h ↦ j.1 < m).card = m :=
  (Finset.card_bij (fun j _ ↦ j.1)
    (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ hab ↦ Fin.ext hab)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_range.mp hk).trans_le hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)).trans
    (Finset.card_range m)

private lemma card_fin_gt {h m : ℕ} (hm : m < h) :
    (Finset.univ.filter fun j : Fin h ↦ m < j.1).card = h - (m + 1) := by
  have heq : (Finset.univ.filter fun j : Fin h ↦ m < j.1) =
      Finset.univ \ (Finset.univ.filter fun j : Fin h ↦ j.1 < m + 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]; omega
  rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
    card_fin_lt (Nat.succ_le_of_lt hm)]

/-- Index-replacement lower bound on `orderEmbShift`: if $g''$ shares at least $s$ values with
$g'$, then $\mathrm{orderEmbShift}(f, g') + s \le \mathrm{orderEmbShift}(f, g'') + h$. -/
theorem orderEmbShift_replace {h n : ℕ} (f g' g'' : Fin h ↪o Fin n) {s : ℕ}
    (hs : s ≤ (Finset.univ.image g'' ∩ Finset.univ.image g').card) :
    orderEmbShift f g' + s ≤ orderEmbShift f g'' + h := by
  let S := Finset.univ.image g'' ∩ Finset.univ.image g'
  have hs_S : s ≤ S.card := hs
  have hs_le : s ≤ h := hs.trans <| (Finset.card_le_card Finset.inter_subset_right).trans
    (by simp [Finset.card_image_of_injective _ g'.injective])
  suffices hk : orderEmbShift f g' ≤ orderEmbShift f g'' + h - s by omega
  rw [orderEmbShift_le_iff]; intro i hi; have hi_lt : i.1 < h := i.2
  have hS_card := Finset.card_filter_add_card_filter_not (s := S) (p := (· ≤ g' i))
  have hS_gt_le : (S.filter fun x ↦ ¬ x ≤ g' i).card ≤ h - (i.1 + 1) :=
    (Finset.card_le_card fun x hx ↦ by
      rcases Finset.mem_filter.mp hx with ⟨hxS, hgt⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hxS).2 with ⟨j, _, rfl⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        g'.lt_iff_lt.mp (lt_of_not_ge hgt)⟩, rfl⟩).trans_eq <|
      (Finset.card_image_of_injective _ g'.injective).trans (card_fin_gt i.2)
  let m := i.1 - (orderEmbShift f g'' + h - s) + orderEmbShift f g''
  have hm_def : m = i.1 - (orderEmbShift f g'' + h - s) + orderEmbShift f g'' := rfl
  let T := Finset.univ.filter fun r : Fin h ↦ g'' r ≤ g' i
  have hT_card : m + 1 ≤ T.card := (by omega : m + 1 ≤ (S.filter (· ≤ g' i)).card).trans <|
    (Finset.card_le_card fun x hx ↦ by
      rcases Finset.mem_filter.mp hx with ⟨hxS, hle⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hxS).1 with ⟨r, _, rfl⟩
      exact Finset.mem_image.mpr
        ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, rfl⟩).trans_eq
      (Finset.card_image_of_injective _ g''.injective)
  have hlt_card : (Finset.univ.filter fun r : Fin h ↦ r.1 < m).card < T.card := by
    rw [card_fin_lt (by omega)]; omega
  rcases Finset.exists_mem_notMem_of_card_lt_card hlt_card with ⟨r, hrT, hr_not⟩
  have hr_ge : m ≤ r.1 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr_not; exact hr_not
  exact (f.monotone (Fin.mk_le_mk.mpr (by omega))).trans <|
    (orderEmbShift_spec f g'' (by omega : orderEmbShift f g'' ≤ r.1)).trans
      (Finset.mem_filter.mp hrT).2

private lemma orderEmbShift_gt_of_lt_pivot_ge_aux {h h_a n : ℕ} {f_b f_ah : Fin h ↪o Fin n}
    {f_a : Fin h_a ↪o Fin n} (hsub : Finset.univ.image f_ah ⊆ Finset.univ.image f_a)
    (hmin : ∀ f_J : Fin h ↪o Fin n, Finset.univ.image f_J ⊆ Finset.univ.image f_a →
      orderEmbShift f_b f_J ≤ orderEmbShift f_b f_ah →
      ∀ m : Fin h, (∀ r : Fin h, m.1 < r.1 → f_J r = f_ah r) → ¬ f_J m < f_ah m)
    {i₁ : Fin h} {i₂ : Fin h_a} (hpiv : f_a i₂ = f_ah i₁)
    {f_K : Fin h ↪o Fin n} {s : ℕ} (hs_ge : i₁.1 + 1 ≤ s)
    (hs : s ≤ (Finset.univ.image f_K ∩
      (Finset.univ.filter fun r : Fin h_a ↦ r.1 < i₂.1).image f_a).card) :
    orderEmbShift f_b f_ah + s ≤ orderEmbShift f_b f_K + i₁.1 := by
  have hs_le_h : s ≤ h := hs.trans <| (Finset.card_le_card Finset.inter_subset_left).trans
    (by simp [Finset.card_image_of_injective _ f_K.injective])
  let T := Finset.univ.image f_K ∩ (Finset.univ.filter fun r : Fin h_a ↦ r.1 < i₂.1).image f_a
  rcases Finset.exists_subset_card_eq hs with ⟨T₀, hT₀_sub, hT₀_card⟩
  let tEmb : Fin s ↪o Fin n := T₀.orderEmbOfFin hT₀_card
  have htEmb_mem : ∀ m : Fin s, tEmb m ∈ T := fun m ↦
    hT₀_sub (Finset.orderEmbOfFin_mem T₀ hT₀_card m)
  have htEmb_lt : ∀ m : Fin s, tEmb m < f_ah i₁ := fun m ↦ by
    rcases Finset.mem_image.mp (Finset.mem_inter.mp (htEmb_mem m)).2 with ⟨r, hr, hreq⟩
    rw [← hpiv, ← hreq]; exact f_a.strictMono (Finset.mem_filter.mp hr).2
  have htEmb_shift : ∀ (m : Fin s) (hm : orderEmbShift f_b f_K ≤ m.1),
      f_b ⟨m.1 - orderEmbShift f_b f_K, by have := m.2; omega⟩ ≤ tEmb m := fun m hm ↦ by
    rcases Finset.mem_image.mp (Finset.mem_inter.mp (htEmb_mem m)).1 with ⟨qIdx, _, hq⟩
    have hcard_le := Finset.card_le_card
      (show (Finset.univ.filter fun c : Fin s ↦ c.1 < m.1 + 1).image tEmb ⊆
          (Finset.univ.filter fun r : Fin h ↦ r.1 < qIdx.1 + 1).image f_K from fun y hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
        have hc_le : tEmb c ≤ f_K qIdx := hq ▸
          tEmb.monotone (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hc).2))
        rcases Finset.mem_image.mp (Finset.mem_inter.mp (htEmb_mem c)).1 with ⟨r, _, hr⟩
        exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Nat.lt_succ_of_le (f_K.le_iff_le.mp (hr.symm ▸ hc_le))⟩, hr⟩)
    rw [Finset.card_image_of_injective _ tEmb.injective,
      Finset.card_image_of_injective _ f_K.injective,
      card_fin_lt (Nat.succ_le_of_lt m.2), card_fin_lt (Nat.succ_le_of_lt qIdx.2)] at hcard_le
    exact (f_b.monotone (Fin.mk_le_mk.mpr (by omega))).trans <|
      (orderEmbShift_spec f_b f_K (by omega : orderEmbShift f_b f_K ≤ qIdx.1)).trans hq.le
  by_contra hnot; have hbad : orderEmbShift f_b f_K + i₁.1 + 1 ≤ orderEmbShift f_b f_ah + s := by
    omega
  let f_J : Fin h ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun r : Fin h ↦
      if hr : r.1 ≤ i₁.1 then tEmb ⟨r.1 + s - (i₁.1 + 1), by omega⟩ else f_ah r)
    fun a b hab ↦ by
      dsimp only; split_ifs with ha hb hb
      · exact tEmb.strictMono (Fin.mk_lt_mk.mpr (by omega))
      · exact (htEmb_lt _).trans (f_ah.strictMono (Fin.mk_lt_mk.mpr (not_le.mp hb)))
      · omega
      · exact f_ah.strictMono hab
  have hsub_J : Finset.univ.image f_J ⊆ Finset.univ.image f_a := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
    change (if hr : r.1 ≤ i₁.1 then tEmb _ else f_ah r) ∈ _; split_ifs with hr
    · rcases Finset.mem_image.mp
        (Finset.mem_inter.mp (htEmb_mem ⟨r.1 + s - (i₁.1 + 1), by omega⟩)).2 with ⟨t, _, hteq⟩
      exact hteq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t)
    · exact hsub (Finset.mem_image_of_mem _ (Finset.mem_univ r))
  have hsh_J : orderEmbShift f_b f_J ≤ orderEmbShift f_b f_ah := by
    rw [orderEmbShift_le_iff]; intro r hr; by_cases hr1 : r.1 ≤ i₁.1
    · have hf_eq : f_J r = tEmb ⟨r.1 + s - (i₁.1 + 1), by omega⟩ := by
        change (if _ : r.1 ≤ i₁.1 then _ else f_ah r) = _; simp [hr1]
      rw [hf_eq]; let mIdx : Fin s := ⟨r.1 + s - (i₁.1 + 1), by omega⟩
      have hm_val : mIdx.1 = r.1 + s - (i₁.1 + 1) := rfl
      exact (f_b.monotone (Fin.mk_le_mk.mpr (by omega))).trans (htEmb_shift mIdx (by omega))
    · have hf_eq : f_J r = f_ah r := by
        change (if _ : r.1 ≤ i₁.1 then _ else f_ah r) = f_ah r; simp [hr1]
      rw [hf_eq]; exact orderEmbShift_spec f_b f_ah hr
  exact hmin f_J hsub_J hsh_J i₁
    (fun r hr ↦ by change (if _ : r.1 ≤ i₁.1 then _ else f_ah r) = f_ah r; simp [not_le.mpr hr])
    (by change (if _ : i₁.1 ≤ i₁.1 then tEmb _ else f_ah i₁) < f_ah i₁; simp [htEmb_lt])

/-- Pivot lower bound on `orderEmbShift`: if $f_{ah}$ is suffix-minimal among embeddings with
image in $\mathrm{im}(f_a)$ and shift at most $\mathrm{orderEmbShift}(f_b, f_{ah})$,
$f_a(i_2) = f_{ah}(i_1)$ with $i_1 < i_2$, and $f_K$ shares at least $s$ values with
$\{f_a(r) \mid r < i_2\}$, then
$\mathrm{orderEmbShift}(f_b, f_{ah}) + s \le \mathrm{orderEmbShift}(f_b, f_K) + i_1$. -/
theorem orderEmbShift_gt_of_lt_pivot {h h_a n : ℕ} {f_b f_ah : Fin h ↪o Fin n}
    {f_a : Fin h_a ↪o Fin n} (hsub : Finset.univ.image f_ah ⊆ Finset.univ.image f_a)
    (hmin : ∀ f_J : Fin h ↪o Fin n, Finset.univ.image f_J ⊆ Finset.univ.image f_a →
      orderEmbShift f_b f_J ≤ orderEmbShift f_b f_ah →
      ∀ m : Fin h, (∀ r : Fin h, m.1 < r.1 → f_J r = f_ah r) → ¬ f_J m < f_ah m)
    {i₁ : Fin h} {i₂ : Fin h_a} (hpiv : f_a i₂ = f_ah i₁) (hlt : i₁.1 < i₂.1)
    {f_K : Fin h ↪o Fin n} {s : ℕ}
    (hs : s ≤ (Finset.univ.image f_K ∩
      (Finset.univ.filter fun r : Fin h_a ↦ r.1 < i₂.1).image f_a).card) :
    orderEmbShift f_b f_ah + s ≤ orderEmbShift f_b f_K + i₁.1 := by
  let P_a := (Finset.univ.filter fun r : Fin h_a ↦ r.1 < i₂.1).image f_a
  let I := Finset.univ.image f_K
  let c := (I ∩ P_a).card
  have hc_def : c = (I ∩ P_a).card := rfl; have hs_le_c : s ≤ c := hs
  by_cases hc_ge : i₁.1 + 1 ≤ c
  · have h1 := orderEmbShift_gt_of_lt_pivot_ge_aux (s := c) hsub hmin hpiv hc_ge le_rfl; omega
  · let d := i₁.1 + 1 - c; have hd_def : d = i₁.1 + 1 - c := rfl
    have hi₁_lt : i₁.1 < h := i₁.2
    have hI_card : I.card = h := by simp [I, Finset.card_image_of_injective _ f_K.injective]
    have hPa_card : P_a.card = i₂.1 := by
      rw [Finset.card_image_of_injective _ f_a.injective, card_fin_lt i₂.2.le]
    have hd_Pa : d ≤ (P_a \ I).card := by
      have h1 := Finset.card_sdiff_add_card_inter P_a I
      rw [Finset.inter_comm, ← hc_def] at h1; omega
    have hd_I : d ≤ (I \ P_a).card := by
      have h1 := Finset.card_sdiff_add_card_inter I P_a; rw [← hc_def] at h1; omega
    rcases Finset.exists_subset_card_eq hd_Pa with ⟨Add, hAdd_sub, hAdd_card⟩
    rcases Finset.exists_subset_card_eq hd_I with ⟨Rem, hRem_sub, hRem_card⟩
    let S_K' := (I \ Rem) ∪ Add
    have hdisj : Disjoint (I \ Rem) Add := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
      (Finset.mem_sdiff.mp (hAdd_sub hx2)).2 (Finset.mem_sdiff.mp hx1).1
    have hI_Rem_card : (I \ Rem).card = h - d := by
      have h1 := Finset.card_sdiff_add_card_eq_card (hRem_sub.trans Finset.sdiff_subset); omega
    have hSK'_card : S_K'.card = h := by
      rw [Finset.card_union_of_disjoint hdisj, hI_Rem_card, hAdd_card]; omega
    let f_K' : Fin h ↪o Fin n := S_K'.orderEmbOfFin hSK'_card
    have himg_K' : Finset.univ.image f_K' = S_K' := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, f_K']
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem S_K' hSK'_card i,
        fun hx ↦ ⟨(S_K'.orderIsoOfFin hSK'_card).symm ⟨x, hx⟩, by simp [Finset.orderEmbOfFin]⟩⟩
    have hPa_K' : i₁.1 + 1 ≤ (Finset.univ.image f_K' ∩ P_a).card := by
      rw [himg_K']
      have hsub_inter : (I ∩ P_a) ∪ Add ⊆ S_K' ∩ P_a := fun x hx ↦ by
        rcases Finset.mem_union.mp hx with hxI | hxA
        · rcases Finset.mem_inter.mp hxI with ⟨h1, h2⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨h1, fun hr ↦ (Finset.mem_sdiff.mp (hRem_sub hr)).2 h2⟩), h2⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hxA,
            (Finset.mem_sdiff.mp (hAdd_sub hxA)).1⟩
      have hdisj_inter : Disjoint (I ∩ P_a) Add := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
        (Finset.mem_sdiff.mp (hAdd_sub hx2)).2 (Finset.mem_inter.mp hx1).1
      have hcard_u : ((I ∩ P_a) ∪ Add).card = i₁.1 + 1 := by
        rw [Finset.card_union_of_disjoint hdisj_inter, ← hc_def, hAdd_card]; omega
      exact hcard_u ▸ Finset.card_le_card hsub_inter
    have hstep2 := orderEmbShift_gt_of_lt_pivot_ge_aux hsub hmin hpiv le_rfl hPa_K'
    have hshare : h - d ≤ (Finset.univ.image f_K ∩ Finset.univ.image f_K').card := by
      rw [himg_K']
      exact hI_Rem_card ▸ Finset.card_le_card fun _ hx ↦
        Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1, Finset.mem_union_left _ hx⟩
    have hrep := orderEmbShift_replace f_b f_K' f_K hshare; omega

/-- Pivot upper bound $\mathrm{orderEmbShift}(f_b, f_{ah}) \le i_1$ when $f_a(i_2) = f_{ah}(i_1)$
with $i_1 < i_2$ under suffix-minimality of $f_{ah}$. -/
theorem orderEmbShift_le_pivot {h h_a n : ℕ} {f_b f_ah : Fin h ↪o Fin n}
    {f_a : Fin h_a ↪o Fin n} (hsub : Finset.univ.image f_ah ⊆ Finset.univ.image f_a)
    (hmin : ∀ f_J : Fin h ↪o Fin n, Finset.univ.image f_J ⊆ Finset.univ.image f_a →
      orderEmbShift f_b f_J ≤ orderEmbShift f_b f_ah →
      ∀ m : Fin h, (∀ r : Fin h, m.1 < r.1 → f_J r = f_ah r) → ¬ f_J m < f_ah m)
    {i₁ : Fin h} {i₂ : Fin h_a} (hpiv : f_a i₂ = f_ah i₁) (hlt : i₁.1 < i₂.1) :
    orderEmbShift f_b f_ah ≤ i₁.1 := by
  have h0 := orderEmbShift_gt_of_lt_pivot (f_K := f_b) (s := 0) hsub hmin hpiv hlt (Nat.zero_le _)
  rw [orderEmbShift_self, add_zero, zero_add] at h0; exact h0

/-- Left row-shift number $L(E, J')$, the smallest $i_0 \le \mathrm{sz}(J')$ such that the sorted
first $\mathrm{sz}(J')$ row indices of $E$ satisfy $u_{\sigma_L(i - i_0)} \le u'_i$ for all
$i_0 \le i < \mathrm{sz}(J')$. -/
def leftShift {p q : ℕ} (E : ArcElemSeq p q) (J' : ArcMinorSeq p q) (hsz : J'.sz ≤ E.sz) : ℕ :=
  orderEmbShift (E.trunc J'.sz J'.sz_pos hsz).norm.u J'.u

/-- Right column-shift number $R(E, J')$, the smallest $j_0 \le \mathrm{sz}(J')$ such that the
sorted first $\mathrm{sz}(J')$ column indices of $E$ satisfy $v_{\sigma_R(j - j_0)} \le v'_j$ for
all $j_0 \le j < \mathrm{sz}(J')$. -/
def rightShift {p q : ℕ} (E : ArcElemSeq p q) (J' : ArcMinorSeq p q) (hsz : J'.sz ≤ E.sz) : ℕ :=
  orderEmbShift (E.trunc J'.sz J'.sz_pos hsz).norm.v J'.v

/-- Definitional unfolding of `leftShift`. -/
theorem leftShift_def {p q : ℕ} (E : ArcElemSeq p q) (J' : ArcMinorSeq p q)
    (hsz : J'.sz ≤ E.sz) :
    leftShift E J' hsz =
      ((Finset.range (J'.sz + 1)).filter fun i₀ ↦
        ∀ (i : Fin J'.sz) (hi : i₀ ≤ i.1),
          (E.trunc J'.sz J'.sz_pos hsz).norm.u ⟨i.1 - i₀, by simp; omega⟩ ≤ J'.u i).min'
        ⟨J'.sz, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),
          fun i hi ↦ absurd hi (not_le_of_gt i.2)⟩⟩ := rfl

/-- Definitional unfolding of `rightShift`. -/
theorem rightShift_def {p q : ℕ} (E : ArcElemSeq p q) (J' : ArcMinorSeq p q)
    (hsz : J'.sz ≤ E.sz) :
    rightShift E J' hsz =
      ((Finset.range (J'.sz + 1)).filter fun j₀ ↦
        ∀ (j : Fin J'.sz) (hj : j₀ ≤ j.1),
          (E.trunc J'.sz J'.sz_pos hsz).norm.v ⟨j.1 - j₀, by simp; omega⟩ ≤ J'.v j).min'
        ⟨J'.sz, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),
          fun j hj ↦ absurd hj (not_le_of_gt j.2)⟩⟩ := rfl

/-- Representation of `leftShift` via `orderEmbShift` on sorted row embeddings. -/
theorem leftShift_eq_orderEmbShift {p q : ℕ} (E : ArcElemSeq p q) (J' : ArcMinorSeq p q)
    (hsz : J'.sz ≤ E.sz) :
    leftShift E J' hsz = orderEmbShift (E.trunc J'.sz J'.sz_pos hsz).norm.u J'.u := rfl

/-- Representation of `rightShift` via `orderEmbShift` on sorted column embeddings. -/
theorem rightShift_eq_orderEmbShift {p q : ℕ} (E : ArcElemSeq p q) (J' : ArcMinorSeq p q)
    (hsz : J'.sz ≤ E.sz) :
    rightShift E J' hsz = orderEmbShift (E.trunc J'.sz J'.sz_pos hsz).norm.v J'.v := rfl

/-- Upper bound $L(E, J') \le \mathrm{sz}(J')$. -/
theorem leftShift_le {p q : ℕ} (E : ArcElemSeq p q) (J' : ArcMinorSeq p q) (hsz : J'.sz ≤ E.sz) :
    leftShift E J' hsz ≤ J'.sz := orderEmbShift_le (E.trunc J'.sz J'.sz_pos hsz).norm.u J'.u

/-- Upper bound $R(E, J') \le \mathrm{sz}(J')$. -/
theorem rightShift_le {p q : ℕ} (E : ArcElemSeq p q) (J' : ArcMinorSeq p q) (hsz : J'.sz ≤ E.sz) :
    rightShift E J' hsz ≤ J'.sz := orderEmbShift_le (E.trunc J'.sz J'.sz_pos hsz).norm.v J'.v

/-- Defining dominance property of $L(E, J')$ on indices $i \ge L(E, J')$. -/
theorem leftShift_spec {p q : ℕ} (E : ArcElemSeq p q) (J' : ArcMinorSeq p q) (hsz : J'.sz ≤ E.sz)
    {i : Fin J'.sz} (hi : leftShift E J' hsz ≤ i.1) :
    (E.trunc J'.sz J'.sz_pos hsz).norm.u ⟨i.1 - leftShift E J' hsz, by simp; omega⟩ ≤ J'.u i :=
  orderEmbShift_spec (E.trunc J'.sz J'.sz_pos hsz).norm.u J'.u hi

/-- Defining dominance property of $R(E, J')$ on indices $j \ge R(E, J')$. -/
theorem rightShift_spec {p q : ℕ} (E : ArcElemSeq p q) (J' : ArcMinorSeq p q) (hsz : J'.sz ≤ E.sz)
    {j : Fin J'.sz} (hj : rightShift E J' hsz ≤ j.1) :
    (E.trunc J'.sz J'.sz_pos hsz).norm.v ⟨j.1 - rightShift E J' hsz, by simp; omega⟩ ≤ J'.v j :=
  orderEmbShift_spec (E.trunc J'.sz J'.sz_pos hsz).norm.v J'.v hj

/-- Threshold characterization of $L(E, J') \le k$ for arbitrary $k \in \mathbb{N}$. -/
theorem leftShift_le_iff {p q : ℕ} (E : ArcElemSeq p q) (J' : ArcMinorSeq p q)
    (hsz : J'.sz ≤ E.sz) (k : ℕ) : leftShift E J' hsz ≤ k ↔ ∀ (i : Fin J'.sz) (hi : k ≤ i.1),
      (E.trunc J'.sz J'.sz_pos hsz).norm.u ⟨i.1 - k, by simp; omega⟩ ≤ J'.u i :=
  orderEmbShift_le_iff (E.trunc J'.sz J'.sz_pos hsz).norm.u J'.u k

/-- Threshold characterization of $R(E, J') \le k$ for arbitrary $k \in \mathbb{N}$. -/
theorem rightShift_le_iff {p q : ℕ} (E : ArcElemSeq p q) (J' : ArcMinorSeq p q)
    (hsz : J'.sz ≤ E.sz) (k : ℕ) : rightShift E J' hsz ≤ k ↔ ∀ (j : Fin J'.sz) (hj : k ≤ j.1),
      (E.trunc J'.sz J'.sz_pos hsz).norm.v ⟨j.1 - k, by simp; omega⟩ ≤ J'.v j :=
  orderEmbShift_le_iff (E.trunc J'.sz J'.sz_pos hsz).norm.v J'.v k

/-- Witness index for $0 < L(E, J')$ violating row dominance at shift $L(E, J') - 1$. -/
theorem exists_lt_of_pos_leftShift {p q : ℕ} {E : ArcElemSeq p q} {J' : ArcMinorSeq p q}
    {hsz : J'.sz ≤ E.sz} (hpos : 0 < leftShift E J' hsz) :
    ∃ i₁ : Fin J'.sz, leftShift E J' hsz - 1 ≤ i₁.1 ∧ J'.u i₁ <
      (E.trunc J'.sz J'.sz_pos hsz).norm.u ⟨i₁.1 - (leftShift E J' hsz - 1), by simp; omega⟩ :=
  exists_lt_of_pos_embShift (f := (E.trunc J'.sz J'.sz_pos hsz).norm.u) (g := J'.u) hpos

/-- Witness index for $0 < R(E, J')$ violating column dominance at shift $R(E, J') - 1$. -/
theorem exists_lt_of_pos_rightShift {p q : ℕ} {E : ArcElemSeq p q} {J' : ArcMinorSeq p q}
    {hsz : J'.sz ≤ E.sz} (hpos : 0 < rightShift E J' hsz) :
    ∃ j₁ : Fin J'.sz, rightShift E J' hsz - 1 ≤ j₁.1 ∧ J'.v j₁ <
      (E.trunc J'.sz J'.sz_pos hsz).norm.v ⟨j₁.1 - (rightShift E J' hsz - 1), by simp; omega⟩ :=
  exists_lt_of_pos_embShift (f := (E.trunc J'.sz J'.sz_pos hsz).norm.v) (g := J'.v) hpos

/-- Invariance of `leftShift` under intermediate prefix truncation $E(s)$ ($\mathrm{sz}(J') \le s
\le \mathrm{sz}(E)$). -/
theorem leftShift_trunc_of_le {p q : ℕ} (E : ArcElemSeq p q) (J' : ArcMinorSeq p q)
    {s : ℕ} (hs1 : 1 ≤ s) (hJs : J'.sz ≤ s) (hs : s ≤ E.sz) :
    leftShift (E.trunc s hs1 hs) J' hJs = leftShift E J' (hJs.trans hs) :=
  congr_arg (fun f : Fin J'.sz ↪ Fin p ↦ orderEmbShift (sortFinEmbedding f) J'.u)
    (Function.Embedding.ext fun _ ↦ rfl)

/-- Invariance of `rightShift` under intermediate prefix truncation $E(s)$ ($\mathrm{sz}(J') \le s
\le \mathrm{sz}(E)$). -/
theorem rightShift_trunc_of_le {p q : ℕ} (E : ArcElemSeq p q) (J' : ArcMinorSeq p q)
    {s : ℕ} (hs1 : 1 ≤ s) (hJs : J'.sz ≤ s) (hs : s ≤ E.sz) :
    rightShift (E.trunc s hs1 hs) J' hJs = rightShift E J' (hJs.trans hs) :=
  congr_arg (fun f : Fin J'.sz ↪ Fin q ↦ orderEmbShift (sortFinEmbedding f) J'.v)
    (Function.Embedding.ext fun _ ↦ rfl)

/-- Truncation identity $L(E(h'), J') = L(E, J')$. -/
@[simp, grind =]
theorem leftShift_trunc {p q : ℕ} (E : ArcElemSeq p q) (J' : ArcMinorSeq p q)
    (hsz : J'.sz ≤ E.sz) :
    leftShift (E.trunc J'.sz J'.sz_pos hsz) J' le_rfl = leftShift E J' hsz :=
  leftShift_trunc_of_le E J' J'.sz_pos le_rfl hsz

/-- Truncation identity $R(E(h'), J') = R(E, J')$. -/
@[simp, grind =]
theorem rightShift_trunc {p q : ℕ} (E : ArcElemSeq p q) (J' : ArcMinorSeq p q)
    (hsz : J'.sz ≤ E.sz) :
    rightShift (E.trunc J'.sz J'.sz_pos hsz) J' le_rfl = rightShift E J' hsz :=
  rightShift_trunc_of_le E J' J'.sz_pos le_rfl hsz

/-- Row-replacement lower bound on $L(E, J'')$: if $J''$ has the same size $h'$ as $J'$ and shares
at least $s$ row indices with $J'$, then $L(E, J') + s \le L(E, J'') + h'$. -/
theorem leftShift_replace {p q : ℕ} {E : ArcElemSeq p q} {J' J'' : ArcMinorSeq p q}
    (hsz_eq : J''.sz = J'.sz) (hsz : J'.sz ≤ E.sz) {s : ℕ}
    (hs : s ≤ (Finset.univ.image J''.u ∩ Finset.univ.image J'.u).card) :
    leftShift E J' hsz + s ≤ leftShift E J'' (hsz_eq.trans_le hsz) + J'.sz := by
  rcases J' with ⟨sz', pos', wt', u', v'⟩; rcases J'' with ⟨sz'', pos'', wt'', u'', v''⟩
  dsimp only at hsz_eq hs ⊢; subst hsz_eq
  exact orderEmbShift_replace (E.trunc sz'' pos'' hsz).norm.u u' u'' hs

/-- Integer-difference form: $L(E, J') - \mathrm{sz}(J') + s \le L(E, J'')$. -/
theorem leftShift_replace_int {p q : ℕ} {E : ArcElemSeq p q} {J' J'' : ArcMinorSeq p q}
    (hsz_eq : J''.sz = J'.sz) (hsz : J'.sz ≤ E.sz) {s : ℕ}
    (hs : s ≤ (Finset.univ.image J''.u ∩ Finset.univ.image J'.u).card) :
    (leftShift E J' hsz : ℤ) - J'.sz + s ≤ leftShift E J'' (hsz_eq.trans_le hsz) := by
  have h := leftShift_replace hsz_eq hsz hs; omega

/-- Column-replacement lower bound on $R(E, J'')$: if $J''$ has size $h' = \mathrm{sz}(J')$ and
shares at least $s$ column indices with $J'$, then $R(E, J') + s \le R(E, J'') + h'$. -/
theorem rightShift_replace {p q : ℕ} {E : ArcElemSeq p q} {J' J'' : ArcMinorSeq p q}
    (hsz_eq : J''.sz = J'.sz) (hsz : J'.sz ≤ E.sz) {s : ℕ}
    (hs : s ≤ (Finset.univ.image J''.v ∩ Finset.univ.image J'.v).card) :
    rightShift E J' hsz + s ≤ rightShift E J'' (hsz_eq.trans_le hsz) + J'.sz := by
  rcases J' with ⟨sz', pos', wt', u', v'⟩; rcases J'' with ⟨sz'', pos'', wt'', u'', v''⟩
  dsimp only at hsz_eq hs ⊢; subst hsz_eq
  exact orderEmbShift_replace (E.trunc sz'' pos'' hsz).norm.v v' v'' hs

/-- Integer-difference form: $R(E, J') - \mathrm{sz}(J') + s \le R(E, J'')$. -/
theorem rightShift_replace_int {p q : ℕ} {E : ArcElemSeq p q} {J' J'' : ArcMinorSeq p q}
    (hsz_eq : J''.sz = J'.sz) (hsz : J'.sz ≤ E.sz) {s : ℕ}
    (hs : s ≤ (Finset.univ.image J''.v ∩ Finset.univ.image J'.v).card) :
    (rightShift E J' hsz : ℤ) - J'.sz + s ≤ rightShift E J'' (hsz_eq.trans_le hsz) := by
  have h := rightShift_replace hsz_eq hsz hs; omega

end ShiftNumbers

/-! ### 2. Dominance criterion, counterexample, and two-factor standardness -/

section DominanceCriterion

/-- A minor sequence $J' \in \mathcal{J}$ is greater than $E \in \mathcal{E}$ if some
$E' \in \mathcal{E}(J')$ satisfies $E \le E'$ in the dominance partial order. -/
def IsGreaterThan {p q : ℕ} (E : ArcElemSeq p q) (J' : ArcMinorSeq p q) : Prop :=
  ∃ E' : ArcElemSeq p q, E'.norm = J' ∧ E.DomLE E'

@[simp, grind =]
theorem isGreaterThan_iff {p q : ℕ} (E : ArcElemSeq p q) (J' : ArcMinorSeq p q) :
    IsGreaterThan E J' ↔ ∃ E' : ArcElemSeq p q, E'.norm = J' ∧ E.DomLE E' := Iff.rfl

/-- If $J'$ is greater than $E$, then $\mathrm{sz}(J') \le \mathrm{sz}(E)$. -/
theorem isGreaterThan_implies_sz_le {p q : ℕ} {E : ArcElemSeq p q} {J' : ArcMinorSeq p q}
    (h : IsGreaterThan E J') : J'.sz ≤ E.sz := by
  rcases h with ⟨E', hnorm, hsz, _⟩
  exact (by simpa using congr_arg ArcMinorSeq.sz hnorm : E'.sz = J'.sz) ▸ hsz

/-- Truncation invariance of `IsGreaterThan` for $\mathrm{sz}(J') \le s \le \mathrm{sz}(E)$. -/
theorem isGreaterThan_trunc_iff_of_le {p q : ℕ} {E : ArcElemSeq p q} {J' : ArcMinorSeq p q}
    {s : ℕ} (hs1 : 1 ≤ s) (hJs : J'.sz ≤ s) (hs : s ≤ E.sz) :
    IsGreaterThan (E.trunc s hs1 hs) J' ↔ IsGreaterThan E J' :=
  ⟨fun ⟨E', hnorm, hdom⟩ ↦ ⟨E', hnorm, ArcElemSeq.domLE_trans (E.domLE_trunc s hs1 hs) hdom⟩,
   fun ⟨E', hnorm, _, hall⟩ ↦ ⟨E', hnorm,
     (by simpa using congr_arg ArcMinorSeq.sz hnorm : E'.sz = J'.sz).trans_le hJs, hall⟩⟩

/-- Truncation equivalence: $J'$ is greater than $E$ iff $J'$ is greater than $E(h')$. -/
theorem isGreaterThan_trunc_iff {p q : ℕ} {E : ArcElemSeq p q} {J' : ArcMinorSeq p q}
    (hsz : J'.sz ≤ E.sz) :
    IsGreaterThan E J' ↔ IsGreaterThan (E.trunc J'.sz J'.sz_pos hsz) J' :=
  (isGreaterThan_trunc_iff_of_le J'.sz_pos le_rfl hsz).symm

/-- Nonempty fibers $\{E' \in \mathcal{E}(J') \mid E \le E'\}$ contain a greatest element. -/
theorem exists_greatest_of_isGreaterThan {p q : ℕ} {E : ArcElemSeq p q} {J' : ArcMinorSeq p q} :
    IsGreaterThan E J' ↔ ∃ E' : ArcElemSeq p q, E'.norm = J' ∧ E.DomLE E' ∧
      ∀ E'' : ArcElemSeq p q, E''.norm = J' → E.DomLE E'' → E'' ≤ E' := by
  refine ⟨fun ⟨E₀, hnorm₀, hdom₀⟩ ↦ ?_, fun ⟨E', hnorm, hdom, _⟩ ↦ ⟨E', hnorm, hdom⟩⟩
  let S := (elemFiberFinset J').filter (E.DomLE ·)
  have hmem₀ : E₀ ∈ S := Finset.mem_filter.mpr ⟨mem_elemFiberFinset.mpr hnorm₀, hdom₀⟩
  rcases Finset.mem_filter.mp (Finset.max'_mem S ⟨E₀, hmem₀⟩) with ⟨hfiber, hdom⟩
  exact ⟨S.max' ⟨E₀, hmem₀⟩, mem_elemFiberFinset.mp hfiber, hdom, fun E'' hnorm'' hdom'' ↦
    Finset.le_max' S E'' (Finset.mem_filter.mpr ⟨mem_elemFiberFinset.mpr hnorm'', hdom''⟩)⟩

private lemma card_filter_sortPerm {h n : ℕ} (f : Fin h ↪ Fin n) (P : Fin n → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun i : Fin h ↦ P (f i)).card =
      (Finset.univ.filter fun r : Fin h ↦ P (sortFinEmbedding f r)).card :=
  Finset.card_bij (fun i _ ↦ (sortPerm f).symm i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have h1 := apply_sortPerm f ((sortPerm f).symm i)
      rw [Equiv.apply_symm_apply] at h1; exact h1 ▸ (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ hab ↦ (sortPerm f).symm.injective hab)
    (fun r hr ↦ ⟨sortPerm f r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (apply_sortPerm f r).symm ▸ (Finset.mem_filter.mp hr).2⟩, Equiv.symm_apply_apply _ _⟩)

private lemma card_le_sortFinEmbedding {h n : ℕ} (f : Fin h ↪ Fin n) (m : Fin h) :
    (Finset.univ.filter fun r : Fin h ↦ f r ≤ sortFinEmbedding f m).card = m.1 + 1 := by
  rw [card_filter_sortPerm f (· ≤ sortFinEmbedding f m)]
  refine Eq.trans (congr_arg Finset.card ?_) (card_fin_lt (by have := m.2; omega))
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, OrderEmbedding.le_iff_le, Fin.le_def]
  omega

private lemma card_lt_sortFinEmbedding {h n : ℕ} (f : Fin h ↪ Fin n) (m : Fin h) :
    (Finset.univ.filter fun r : Fin h ↦ f r < sortFinEmbedding f m).card = m.1 := by
  rw [card_filter_sortPerm f (· < sortFinEmbedding f m), ← card_fin_lt m.2.le]
  congr 1; ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, OrderEmbedding.lt_iff_lt]; rfl

private lemma shift_le_sum_of_pairLE {h n : ℕ} {f f' : Fin h ↪ Fin n} {w w' : Fin h → ℕ}
    (hp : ∀ i : Fin h, pairLE (f i, w i) (f' i, w' i)) :
    (∑ i : Fin h, w i) + orderEmbShift (sortFinEmbedding f) (sortFinEmbedding f') ≤
      ∑ i : Fin h, w' i := by
  let B : Finset (Fin h) := Finset.univ.filter fun i : Fin h ↦ ¬ f i ≤ f' i
  have hsum : (∑ i : Fin h, w i) + B.card ≤ ∑ i : Fin h, w' i := by
    have hterm : ∀ i : Fin h, w i + (if i ∈ B then 1 else 0) ≤ w' i := fun i ↦ by
      by_cases hi : i ∈ B
      · rcases hp i with hlt | ⟨_, hle⟩
        · simp [hi]; omega
        · exact absurd hle (Finset.mem_filter.mp hi).2
      · simp only [hi, ↓reduceIte, add_zero]; rcases hp i with hlt | ⟨heq, _⟩ <;> omega
    calc (∑ i : Fin h, w i) + B.card
        = ∑ i : Fin h, (w i + if i ∈ B then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_boole]; simp
      _ ≤ ∑ i : Fin h, w' i := Finset.sum_le_sum fun i _ ↦ hterm i
  suffices hsh : orderEmbShift (sortFinEmbedding f) (sortFinEmbedding f') ≤ B.card by omega
  rw [orderEmbShift_le_iff]; intro m hm; by_contra hnot
  have hlt : sortFinEmbedding f' m < sortFinEmbedding f ⟨m.1 - B.card, by omega⟩ :=
    lt_of_not_ge hnot
  let T' : Finset (Fin h) := Finset.univ.filter fun r : Fin h ↦ f' r ≤ sortFinEmbedding f' m
  have hT'_card : T'.card = m.1 + 1 := card_le_sortFinEmbedding f' m
  have hdiff_sub : T' \ B ⊆
      Finset.univ.filter fun r : Fin h ↦ f r < sortFinEmbedding f ⟨m.1 - B.card, by omega⟩ := by
    intro r hr; rcases Finset.mem_sdiff.mp hr with ⟨hrT', hrB⟩
    have hle_r : f r ≤ f' r := by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hrB; exact hrB
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_lt (hle_r.trans (Finset.mem_filter.mp hrT').2) hlt⟩
  have hcard_le : (T' \ B).card ≤ m.1 - B.card :=
    (Finset.card_le_card hdiff_sub).trans_eq
      (card_lt_sortFinEmbedding f ⟨m.1 - B.card, by omega⟩)
  have h1 := Finset.card_sdiff_add_card_inter T' B
  have h2 : (T' ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  rw [hT'_card] at h1; omega

private def cycShiftPerm {h : ℕ} (i₀ : ℕ) (hi₀ : i₀ ≤ h) : Equiv.Perm (Fin h) where
  toFun r := if hr : r.1 < h - i₀ then ⟨r.1 + i₀, by omega⟩ else ⟨r.1 + i₀ - h, by omega⟩
  invFun m := if hm : i₀ ≤ m.1 then ⟨m.1 - i₀, by omega⟩ else ⟨m.1 + h - i₀, by omega⟩
  left_inv r := by
    ext; by_cases hr : r.1 < h - i₀
    · have hm : i₀ ≤ r.1 + i₀ := Nat.le_add_left _ _; simp [hr, hm]
    · have hm : ¬ i₀ ≤ r.1 + i₀ - h := by have := r.2; omega
      simp only [hr, ↓reduceDIte, hm]; have := r.2; omega
  right_inv m := by
    ext; by_cases hm : i₀ ≤ m.1
    · have hr : m.1 - i₀ < h - i₀ := by have := m.2; omega
      simp only [hm, ↓reduceDIte, hr]; omega
    · have hr : ¬ m.1 + h - i₀ < h - i₀ := by omega
      simp only [hm, ↓reduceDIte, hr]; omega

private lemma construct_side_of_embShift {h n : ℕ} (f : Fin h ↪ Fin n) (w : Fin h → ℕ)
    (g : Fin h ↪o Fin n) :
    ∃ (f' : Fin h ↪ Fin n) (w' : Fin h → ℕ),
      sortFinEmbedding f' = g ∧
      (∑ i : Fin h, w' i) = (∑ i : Fin h, w i) + orderEmbShift (sortFinEmbedding f) g ∧
      ∀ i : Fin h, pairLE (f i, w i) (f' i, w' i) := by
  let i₀ := orderEmbShift (sortFinEmbedding f) g
  have hi₀_def : i₀ = orderEmbShift (sortFinEmbedding f) g := rfl
  have hi₀ : i₀ ≤ h := orderEmbShift_le (sortFinEmbedding f) g
  let σ := sortPerm f
  let cyc := cycShiftPerm i₀ hi₀
  let f' : Fin h ↪ Fin n := (σ.symm.trans cyc).toEmbedding.trans g.toEmbedding
  let inc : Fin h → ℕ := fun r ↦ if r.1 < h - i₀ then 0 else 1
  let w' : Fin h → ℕ := fun i ↦ w i + inc (σ.symm i)
  refine ⟨f', w', by rw [sortFinEmbedding_comp_perm, sortFinEmbedding_toEmbedding], ?_, ?_⟩
  · have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin h))) (p := fun r : Fin h ↦ r.1 < h - i₀)
    rw [card_fin_lt (by omega), Finset.card_fin] at hpart
    have hinc_sum : ∑ r : Fin h, inc r = i₀ := by simpa [inc, Finset.sum_ite] using (by omega :
      (Finset.univ.filter fun r : Fin h ↦ ¬ r.1 < h - i₀).card = i₀)
    rw [Finset.sum_add_distrib, Fintype.sum_equiv σ.symm _ inc (fun _ ↦ rfl), hinc_sum]
  · intro i
    let r := σ.symm i
    have hfr : f i = sortFinEmbedding f r := by
      have h1 := apply_sortPerm f r; rwa [Equiv.apply_symm_apply] at h1
    by_cases hr : r.1 < h - i₀
    · right; refine ⟨by simp [w', r, inc, hr], ?_⟩
      have hf' : f' i = g ⟨r.1 + i₀, by omega⟩ := by
        change g (cyc r) = _; simp [cyc, cycShiftPerm, hr]
      rw [hfr, hf']
      exact ((sortFinEmbedding f).monotone (Fin.mk_le_mk.mpr
        (by change r.1 ≤ r.1 + i₀ - orderEmbShift (sortFinEmbedding f) g; omega))).trans
        (orderEmbShift_spec (sortFinEmbedding f) g (i := ⟨r.1 + i₀, by omega⟩)
          (by change orderEmbShift (sortFinEmbedding f) g ≤ r.1 + i₀; omega))
    · left; simp only [w', r, inc, hr, ↓reduceIte]; omega

private lemma isGreaterThan_iff_embShift_of_sz_eq {p q : ℕ} {E₀ : ArcElemSeq p q}
    {J' : ArcMinorSeq p q} (hE₀ : E₀.sz = J'.sz) :
    IsGreaterThan E₀ J' ↔
      E₀.wt + orderEmbShift (sortFinEmbedding E₀.u) (hE₀ ▸ J'.u) +
        orderEmbShift (sortFinEmbedding E₀.v) (hE₀ ▸ J'.v) ≤ J'.wt := by
  rcases E₀ with ⟨h', hpos, u, k, v, l⟩; rcases J' with ⟨sz', pos', wt', u', v'⟩
  dsimp only at hE₀; subst hE₀
  constructor
  · rintro ⟨E', hnorm, _, hall⟩
    have hsz_eq : E'.sz = h' := by simpa using congr_arg ArcMinorSeq.sz hnorm
    have hwt_eq : E'.wt = wt' := by simpa using congr_arg ArcMinorSeq.wt hnorm
    have hlists := ArcMinorSeq.eq_of_u_v_eq hnorm
    rcases E' with ⟨szE', _, uE', kE', vE', lE'⟩; dsimp only at hsz_eq; subst hsz_eq
    have hleft := shift_le_sum_of_pairLE (f := u) (f' := uE') (w := k) (w' := kE')
      fun i ↦ (hall i).1
    have hright := shift_le_sum_of_pairLE (f := v) (f' := vE') (w := l) (w' := lE')
      fun i ↦ (hall i).2
    have hu' : sortFinEmbedding uE' = u' := sortFinEmbedding_eq_of_list_eq hlists.1
    have hv' : sortFinEmbedding vE' = v' := sortFinEmbedding_eq_of_list_eq hlists.2
    rw [hu'] at hleft; rw [hv'] at hright
    change (∑ i, k i) + ∑ i, l i + orderEmbShift (sortFinEmbedding u) u' +
      orderEmbShift (sortFinEmbedding v) v' ≤ wt'
    change (∑ i, kE' i) + ∑ i, lE' i = wt' at hwt_eq; omega
  · intro hwt
    rcases construct_side_of_embShift u k u' with ⟨uE', k_base, hu_sort, hk_sum, hk_pair⟩
    rcases construct_side_of_embShift v l v' with ⟨vE', l_base, hv_sort, hl_sum, hl_pair⟩
    let w₀ := (∑ i, k i) + ∑ i, l i
    let excess := wt' -
      (w₀ + orderEmbShift (sortFinEmbedding u) u' + orderEmbShift (sortFinEmbedding v) v')
    have hex_def : excess = wt' -
      (w₀ + orderEmbShift (sortFinEmbedding u) u' + orderEmbShift (sortFinEmbedding v) v') := rfl
    let i_top : Fin h' := sortPerm u ⟨h' - 1, Nat.sub_lt hpos Nat.one_pos⟩
    let kE' : Fin h' → ℕ := fun i ↦ k_base i + if i = i_top then excess else 0
    refine ⟨⟨h', hpos, uE', kE', vE', l_base⟩, ?_, le_rfl, fun i ↦ ⟨?_, hl_pair i⟩⟩
    · ext
      · rfl
      · change (∑ i : Fin h', kE' i) + ∑ i : Fin h', l_base i = wt'
        have hkE'_sum : (∑ i : Fin h', kE' i) = (∑ i : Fin h', k_base i) + excess := by
          simp [kE', Finset.sum_add_distrib]
        change w₀ + orderEmbShift (sortFinEmbedding u) u' +
          orderEmbShift (sortFinEmbedding v) v' ≤ wt' at hwt
        rw [hkE'_sum, hk_sum, hl_sum]; omega
      · exact heq_of_eq hu_sort
      · exact heq_of_eq hv_sort
    · refine pairLE_trans (hk_pair i) ?_
      by_cases hi : i = i_top
      · simp only [kE', hi, ↓reduceIte, pairLE_iff]
        rcases Nat.eq_zero_or_pos excess with hex | hex
        · exact Or.inr ⟨by omega, le_rfl⟩
        · exact Or.inl (by omega)
      · simp only [kE', hi, ↓reduceIte, add_zero]; exact pairLE_refl _

/-- Sharp weight-shift criterion for `IsGreaterThan`: for $\mathrm{sz}(J') \le \mathrm{sz}(E)$,
$J'$ is greater than $E$ if and only if
$\mathrm{wt}(E(\mathrm{sz}(J'))) + L(E, J') + R(E, J') \le \mathrm{wt}(J')$. -/
theorem isGreaterThan_iff_shift_le {p q : ℕ} {E : ArcElemSeq p q} {J' : ArcMinorSeq p q}
    (hsz : J'.sz ≤ E.sz) : IsGreaterThan E J' ↔
      (E.trunc J'.sz J'.sz_pos hsz).wt + leftShift E J' hsz + rightShift E J' hsz ≤ J'.wt := by
  rw [isGreaterThan_trunc_iff hsz]
  exact isGreaterThan_iff_embShift_of_sz_eq (E₀ := E.trunc J'.sz J'.sz_pos hsz) rfl

/-- Integer-difference form: $L(E, J') + R(E, J') \le \mathrm{wt}(J') - \mathrm{wt}(E(h'))$. -/
theorem isGreaterThan_iff_shift_le_int {p q : ℕ} {E : ArcElemSeq p q} {J' : ArcMinorSeq p q}
    (hsz : J'.sz ≤ E.sz) : IsGreaterThan E J' ↔
      (leftShift E J' hsz : ℤ) + rightShift E J' hsz ≤
        (J'.wt : ℤ) - (E.trunc J'.sz J'.sz_pos hsz).wt := by
  rw [isGreaterThan_iff_shift_le hsz]; omega

/-- Counterexample on $2 \times 2$ matrix arc space ($p = q = 2$) showing that the transposed
subtraction $\mathrm{wt}(E(h')) - \mathrm{wt}(J') \ge L(E, J') + R(E, J')$ fails for valid
$E \in \mathcal{E}$ and $J' \in \mathcal{J}$ with $J'$ greater than $E$. -/
theorem lemma_5_4_literal_counterexample :
    ∃ (E : ArcElemSeq 2 2) (J' : ArcMinorSeq 2 2) (hsz : J'.sz ≤ E.sz), IsGreaterThan E J' ∧
      ((E.trunc J'.sz J'.sz_pos hsz).wt : ℤ) - (J'.wt : ℤ) <
        (leftShift E J' hsz : ℤ) + (rightShift E J' hsz : ℤ) := by
  let idEmb : Fin 2 ↪o Fin 2 := (OrderIso.refl (Fin 2)).toOrderEmbedding
  let E : ArcElemSeq 2 2 := ⟨2, by omega, idEmb.toEmbedding, fun _ ↦ 0,
    idEmb.toEmbedding, fun _ ↦ 0⟩
  let J' : ArcMinorSeq 2 2 := ⟨2, by omega, 1, idEmb, idEmb⟩
  have hwtE : (E.trunc J'.sz J'.sz_pos le_rfl).wt = 0 := by
    rw [E.trunc_self, ArcElemSeq.wt_def]; simp [E]
  have hu : (E.trunc J'.sz J'.sz_pos le_rfl).norm.u = idEmb := sortFinEmbedding_toEmbedding idEmb
  have hv : (E.trunc J'.sz J'.sz_pos le_rfl).norm.v = idEmb := sortFinEmbedding_toEmbedding idEmb
  have hL : leftShift E J' le_rfl = 0 := Nat.eq_zero_of_le_zero <|
    (leftShift_le_iff E J' le_rfl 0).mpr fun _ _ ↦ by rw [hu]; exact le_rfl
  have hR : rightShift E J' le_rfl = 0 := Nat.eq_zero_of_le_zero <|
    (rightShift_le_iff E J' le_rfl 0).mpr fun _ _ ↦ by rw [hv]; exact le_rfl
  refine ⟨E, J', le_rfl,
    (isGreaterThan_iff_shift_le le_rfl).mpr (by rw [hwtE, hL, hR]; omega), ?_⟩
  rw [hwtE, hL, hR]; change (0 : ℤ) - (1 : ℤ) < (0 : ℤ) + (0 : ℤ); omega

/-- Two-factor standardness: $[J_1, J_2]$ is standard iff $J_2$ is greater than
$\mathrm{maxElemOfMinor}(J_1)$. -/
theorem isStandardMinorWord_pair_iff {p q : ℕ} (J₁ J₂ : ArcMinorSeq p q) :
    IsStandardMinorWord [J₁, J₂] ↔ IsGreaterThan (maxElemOfMinor J₁) J₂ := by
  constructor
  · rintro ⟨es, hes, hmap⟩
    have hlen : es.length = 2 := by simpa using congr_arg List.length hmap
    rcases es with _ | ⟨E₁, _ | ⟨E₂, _ | _⟩⟩ <;> simp at hlen
    have hE₁ : E₁ = maxElemOfMinor J₁ := by simpa [(List.cons.inj hmap).1] using hes.2.1 (by simp)
    exact ⟨E₂, (List.cons.inj (List.cons.inj hmap).2).1, hE₁ ▸ hes.1 0 (by simp)⟩
  · intro hgt; rcases exists_greatest_of_isGreaterThan.mp hgt with ⟨E₂, hnorm₂, hdom, hmax⟩
    refine ⟨[maxElemOfMinor J₁, E₂], ⟨?_, fun _ ↦ by simp, ?_⟩, by simp [hnorm₂]⟩
    · intro a ha; simp only [List.length_cons, List.length_nil] at ha
      obtain rfl : a = 0 := by omega
      simpa using hdom
    · intro a ha E' hnorm' hdom'; simp only [List.length_cons, List.length_nil] at ha
      obtain rfl : a = 0 := by omega
      exact hmax E' (by simpa [hnorm₂] using hnorm') (by simpa using hdom')

/-- For $\mathrm{sz}(J') \le \mathrm{sz}(E)$, $J'$ is greater than $E$ iff
$[\|E(\mathrm{sz}(J'))\|, J']$ is standard. -/
theorem isGreaterThan_iff_isStandardMinorWord {p q : ℕ} {E : ArcElemSeq p q}
    {J' : ArcMinorSeq p q} (hsz : J'.sz ≤ E.sz) :
    IsGreaterThan E J' ↔ IsStandardMinorWord [(E.trunc J'.sz J'.sz_pos hsz).norm, J'] := by
  let J₀ := (E.trunc J'.sz J'.sz_pos hsz).norm
  have htr_norm : ((maxElemOfMinor J₀).trunc J'.sz J'.sz_pos le_rfl).norm = J₀ := by
    have htr : (maxElemOfMinor J₀).trunc J'.sz J'.sz_pos le_rfl = maxElemOfMinor J₀ :=
      (maxElemOfMinor J₀).trunc_self
    rw [htr, maxElemOfMinor_norm]
  have hlists := ArcMinorSeq.eq_of_u_v_eq htr_norm
  have huM : ((maxElemOfMinor J₀).trunc J'.sz J'.sz_pos le_rfl).norm.u = J₀.u :=
    sortFinEmbedding_eq_of_list_eq hlists.1
  have hvM : ((maxElemOfMinor J₀).trunc J'.sz J'.sz_pos le_rfl).norm.v = J₀.v :=
    sortFinEmbedding_eq_of_list_eq hlists.2
  have hwtM : ((maxElemOfMinor J₀).trunc J'.sz J'.sz_pos le_rfl).wt =
      (E.trunc J'.sz J'.sz_pos hsz).wt := congr_arg ArcMinorSeq.wt htr_norm
  rw [isStandardMinorWord_pair_iff, isGreaterThan_iff_shift_le hsz,
    isGreaterThan_iff_shift_le (le_rfl : J'.sz ≤ (maxElemOfMinor J₀).sz)]
  change (E.trunc J'.sz J'.sz_pos hsz).wt + orderEmbShift J₀.u J'.u + orderEmbShift J₀.v J'.v ≤
      J'.wt ↔
    ((maxElemOfMinor J₀).trunc J'.sz J'.sz_pos le_rfl).wt +
      orderEmbShift ((maxElemOfMinor J₀).trunc J'.sz J'.sz_pos le_rfl).norm.u J'.u +
      orderEmbShift ((maxElemOfMinor J₀).trunc J'.sz J'.sz_pos le_rfl).norm.v J'.v ≤ J'.wt
  rw [hwtM, huM, hvM]; rfl

end DominanceCriterion

end Papers.arxiv_2108_06864
