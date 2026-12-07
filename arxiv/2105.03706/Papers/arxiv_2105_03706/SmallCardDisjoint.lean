module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Griffin Johnston, Michael Tait, and Craig
   Timmons, "Upper and lower bounds on the size of $B_k[g]$ sets", arXiv:2105.03706 (v2),
   https://arxiv.org/abs/2105.03706. Original paper copyright (c) 2021 Griffin Johnston, Michael
   Tait, and Craig Timmons, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2105_03706.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Sym.Card

/-!
# Small-Cardinality Disjoint-Multiset Regime

This module formalizes elementary Stirling-type factorial bounds, disjoint-support multiset-pair
counting lower bounds on `disjointMultisetPairs`, and the small-cardinality normal upper bound
regime `|A| ≤ k^(13/9)` (for `10^72 ≤ k`) for `arXiv:2105.03706v2`.

## Main declarations

All declarations below live in `Papers.arxiv_2105_03706`:

* `pow_div_three_le_factorial`: `(r / 3) ^ r ≤ r!`.
* `pow_div_exp_le_factorial`: `(N / exp 1) ^ N ≤ N!`.
* `factorial_le_exp_mul_pow_div_exp`: `N! ≤ exp 1 * N * (N / exp 1) ^ N` for `1 ≤ N`.
* `choose_prod_le_card_disjointMultisetPairs`: lower bound on `(disjointMultisetPairs A p q).card`
  from fixed support sizes `r₁`, `r₂`.
* `card_pow_le_normal_upper_bound_one_of_le_rpow`: small-cardinality `B_k[1]` upper bound
  for `|A| ≤ k ^ (13 / 9)` and `10 ^ 72 ≤ k`.
* `rpow_four_thirds_mul_log_sq_le_rpow`: `k ^ (4 / 3) * (log k) ^ 2 ≤ k ^ (13 / 9)` for
  `10 ^ 72 ≤ k`.
-/

public section

namespace Papers.arxiv_2105_03706

/-! ### Elementary Stirling-Type Factorial Bounds -/

/-- Elementary lower bound `(r / 3)^r ≤ r!` for all natural numbers `r`. -/
theorem pow_div_three_le_factorial (r : ℕ) : ((r : ℝ) / 3) ^ r ≤ (r.factorial : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr
    · norm_num
    · have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
      have hexp3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have h1r_le : (1 + (r : ℝ)⁻¹) ^ r ≤ 3 :=
        (Real.one_add_inv_pow_le_exp (n := r)).trans hexp3
      have hpow_eq : (((r + 1 : ℕ) : ℝ) / 3) ^ (r + 1) =
          (((r + 1 : ℕ) : ℝ) / 3) * ((1 + (r : ℝ)⁻¹) ^ r * ((r : ℝ) / 3) ^ r) := by
        rw [← mul_pow]
        have hmul : (1 + (r : ℝ)⁻¹) * ((r : ℝ) / 3) = ((r + 1 : ℕ) : ℝ) / 3 := by
          push_cast; field_simp [hr_pos.ne']
        rw [hmul, pow_succ']
      rw [hpow_eq, Nat.factorial_succ, Nat.cast_mul]
      have hprod : (1 + (r : ℝ)⁻¹) ^ r * ((r : ℝ) / 3) ^ r ≤ 3 * (r.factorial : ℝ) :=
        mul_le_mul h1r_le ih (by positivity) (by norm_num)
      calc (((r + 1 : ℕ) : ℝ) / 3) * ((1 + (r : ℝ)⁻¹) ^ r * ((r : ℝ) / 3) ^ r)
          ≤ (((r + 1 : ℕ) : ℝ) / 3) * (3 * (r.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by ring

/-- Stirling lower bound `(N / exp 1)^N ≤ N!` for all natural numbers `N`. -/
theorem pow_div_exp_le_factorial (N : ℕ) : ((N : ℝ) / Real.exp 1) ^ N ≤ (N.factorial : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases eq_or_ne N 0 with rfl | hN
    · have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      simpa using inv_le_one_of_one_le₀ hexp1
    · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have h1N_le : (1 + (N : ℝ)⁻¹) ^ N ≤ Real.exp 1 := Real.one_add_inv_pow_le_exp (n := N)
      have hpow_eq : (((N + 1 : ℕ) : ℝ) / Real.exp 1) ^ (N + 1) =
          (((N + 1 : ℕ) : ℝ) / Real.exp 1) *
            ((1 + (N : ℝ)⁻¹) ^ N * ((N : ℝ) / Real.exp 1) ^ N) := by
        rw [← mul_pow]
        have hmul : (1 + (N : ℝ)⁻¹) * ((N : ℝ) / Real.exp 1) =
            ((N + 1 : ℕ) : ℝ) / Real.exp 1 := by
          push_cast; field_simp [hN_pos.ne']
        rw [hmul, pow_succ']
      rw [hpow_eq, Nat.factorial_succ, Nat.cast_mul]
      have hprod : (1 + (N : ℝ)⁻¹) ^ N * ((N : ℝ) / Real.exp 1) ^ N ≤
          Real.exp 1 * (N.factorial : ℝ) :=
        mul_le_mul h1N_le ih (by positivity) (Real.exp_pos 1).le
      calc (((N + 1 : ℕ) : ℝ) / Real.exp 1) *
            ((1 + (N : ℝ)⁻¹) ^ N * ((N : ℝ) / Real.exp 1) ^ N)
          ≤ (((N + 1 : ℕ) : ℝ) / Real.exp 1) * (Real.exp 1 * (N.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) := by
            field_simp [(Real.exp_pos 1).ne']

/-- Stirling upper bound `N! ≤ exp 1 * N * (N / exp 1)^N` for `1 ≤ N`. -/
theorem factorial_le_exp_mul_pow_div_exp (N : ℕ) (hN : 1 ≤ N) :
    (N.factorial : ℝ) ≤ Real.exp 1 * (N : ℝ) * ((N : ℝ) / Real.exp 1) ^ N := by
  refine Nat.le_induction ?_ ?_ N hN
  · simp [Real.exp_ne_zero]
  · intro m hm ih
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hx_pos : 0 < 1 + (m : ℝ)⁻¹ := by positivity
    have hlog_lb : 1 / ((m : ℝ) + 1) ≤ Real.log (1 + (m : ℝ)⁻¹) := by
      have h1 := Real.one_sub_inv_le_log_of_pos hx_pos
      have hsub : 1 - (1 + (m : ℝ)⁻¹)⁻¹ = 1 / ((m : ℝ) + 1) := by
        field_simp [hm_pos.ne']; ring
      rwa [hsub] at h1
    have hmul_log : 1 ≤ ((m + 1 : ℕ) : ℝ) * Real.log (1 + (m : ℝ)⁻¹) := by
      have h1 : 1 ≤ ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1)) := by
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        rw [mul_one_div_cancel hm1]
      have h2 := mul_le_mul_of_nonneg_left hlog_lb (by positivity : 0 ≤ (m : ℝ) + 1)
      push_cast
      exact h1.trans h2
    have hexp_le : Real.exp 1 ≤ (1 + (m : ℝ)⁻¹) ^ (m + 1) := by
      rw [← Real.log_pow] at hmul_log
      have hpow_pos : 0 < (1 + (m : ℝ)⁻¹) ^ (m + 1) := pow_pos hx_pos _
      calc Real.exp 1 ≤ Real.exp (Real.log ((1 + (m : ℝ)⁻¹) ^ (m + 1))) :=
            Real.exp_le_exp.mpr hmul_log
        _ = (1 + (m : ℝ)⁻¹) ^ (m + 1) := Real.exp_log hpow_pos
    have hpow_le : Real.exp 1 * (m : ℝ) ^ (m + 1) ≤ ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by
      have h1 := mul_le_mul_of_nonneg_right hexp_le (pow_nonneg hm_pos.le (m + 1))
      have h2 : (1 + (m : ℝ)⁻¹) ^ (m + 1) * (m : ℝ) ^ (m + 1) =
          ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by
        rw [← mul_pow]
        congr 1
        push_cast
        field_simp [hm_pos.ne']
      exact h1.trans_eq h2
    have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    calc ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
      _ ≤ ((m + 1 : ℕ) : ℝ) * (Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((m + 1 : ℕ) : ℝ) * (Real.exp 1 * (m : ℝ) ^ (m + 1)) / (Real.exp 1) ^ m := by
          rw [div_pow, pow_succ']; ring
      _ ≤ ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (m + 1) / (Real.exp 1) ^ m := by gcongr
      _ = Real.exp 1 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
          rw [div_pow, pow_succ']
          field_simp [he_ne]
          ring

/-! ### Support-Parameterized Pairing Lower Bound on `disjointMultisetPairs` -/

/-- Support-size lower bound on `disjointMultisetPairs A p q`: for `1 ≤ r₁ ≤ |A|`, `r₁ ≤ p`,
`1 ≤ r₂ ≤ |A| - r₁`, and `r₂ ≤ q`, choosing disjoint supports `S₁, S₂ ⊆ A` of sizes `r₁, r₂`
and filling `p - r₁`, `q - r₂` extra slots injects into `disjointMultisetPairs A p q`. -/
theorem choose_prod_le_card_disjointMultisetPairs (A : Finset ℤ) {p q r₁ r₂ : ℕ}
    (hr₁ : 1 ≤ r₁) (_hr₁A : r₁ ≤ A.card) (hr₁p : r₁ ≤ p)
    (hr₂ : 1 ≤ r₂) (_hr₂A : r₂ ≤ A.card - r₁) (hr₂q : r₂ ≤ q) :
    A.card.choose r₁ * (p - 1).choose (r₁ - 1) *
        (A.card - r₁).choose r₂ * (q - 1).choose (r₂ - 1) ≤
      (disjointMultisetPairs A p q).card := by
  classical
  let P₁ : Finset (Finset ↥A) := (Finset.univ : Finset ↥A).powersetCard r₁
  let P₂ : Finset (Finset ↥A) := (Finset.univ : Finset ↥A).powersetCard r₂
  let D : Finset (Σ _S₁ : {S // S ∈ P₁}, {S // S ∈ P₂}) :=
    P₁.attach.sigma fun S₁ ↦ P₂.attach.filter fun S₂ ↦ S₂.1 ⊆ Finset.univ \ S₁.1
  let T : Finset (Σ x : (Σ _S₁ : {S // S ∈ P₁}, {S // S ∈ P₂}),
      Sym ↥x.1.1 (p - r₁) × Sym ↥x.2.1 (q - r₂)) :=
    D.sigma fun _ ↦ Finset.univ ×ˢ Finset.univ
  have hS₁_card : ∀ S₁ : {S // S ∈ P₁}, S₁.1.card = r₁ := fun S₁ ↦
    (Finset.mem_powersetCard.mp S₁.2).2
  have hS₂_card : ∀ S₂ : {S // S ∈ P₂}, S₂.1.card = r₂ := fun S₂ ↦
    (Finset.mem_powersetCard.mp S₂.2).2
  let f : (Σ x : (Σ _S₁ : {S // S ∈ P₁}, {S // S ∈ P₂}),
      Sym ↥x.1.1 (p - r₁) × Sym ↥x.2.1 (q - r₂)) → Sym ↥A p × Sym ↥A q :=
    fun ⟨x, R₁, R₂⟩ ↦
      (⟨x.1.1.val + R₁.1.map Subtype.val, by
          rw [Multiset.card_add, Finset.card_val, Multiset.card_map, R₁.2, hS₁_card x.1]
          omega⟩,
       ⟨x.2.1.val + R₂.1.map Subtype.val, by
          rw [Multiset.card_add, Finset.card_val, Multiset.card_map, R₂.2, hS₂_card x.2]
          omega⟩)
  have htoFinset₁ : ∀ (S₁ : Finset ↥A) (R₁ : Sym ↥S₁ (p - r₁)),
      (S₁.val + R₁.1.map Subtype.val).toFinset = S₁ := by
    intro S₁ R₁
    ext a
    simp only [Multiset.mem_toFinset, Multiset.mem_add, Finset.mem_val, Multiset.mem_map]
    exact ⟨fun h ↦ h.elim id fun ⟨b, _, hb⟩ ↦ hb ▸ b.2, fun h ↦ Or.inl h⟩
  have htoFinset₂ : ∀ (S₂ : Finset ↥A) (R₂ : Sym ↥S₂ (q - r₂)),
      (S₂.val + R₂.1.map Subtype.val).toFinset = S₂ := by
    intro S₂ R₂
    ext a
    simp only [Multiset.mem_toFinset, Multiset.mem_add, Finset.mem_val, Multiset.mem_map]
    exact ⟨fun h ↦ h.elim id fun ⟨b, _, hb⟩ ↦ hb ▸ b.2, fun h ↦ Or.inl h⟩
  have hmap : ∀ z ∈ T, f z ∈ disjointMultisetPairs A p q := by
    rintro ⟨x, R₁, R₂⟩ hz
    obtain ⟨hxD, _⟩ := Finset.mem_sigma.mp hz
    have hxsub : x.2.1 ⊆ Finset.univ \ x.1.1 :=
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hxD).2).2
    rw [mem_disjointMultisetPairs]
    change Disjoint (x.1.1.val + R₁.1.map Subtype.val).toFinset
      (x.2.1.val + R₂.1.map Subtype.val).toFinset
    rw [htoFinset₁ x.1.1 R₁, htoFinset₂ x.2.1 R₂, Finset.disjoint_left]
    intro a haS₁ haS₂
    exact (Finset.mem_sdiff.mp (hxsub haS₂)).2 haS₁
  have hinj : (T : Set _).InjOn f := by
    rintro ⟨x, R₁, R₂⟩ _ ⟨x', R₁', R₂'⟩ _ heq
    obtain ⟨heq₁, heq₂⟩ := Prod.mk.inj heq
    have h1 : x.1.1 = x'.1.1 := by
      have htf := congrArg (fun M : Sym ↥A p ↦ (M : Multiset ↥A).toFinset) heq₁
      change (x.1.1.val + R₁.1.map Subtype.val).toFinset =
          (x'.1.1.val + R₁'.1.map Subtype.val).toFinset at htf
      rwa [htoFinset₁ x.1.1 R₁, htoFinset₁ x'.1.1 R₁'] at htf
    have h2 : x.2.1 = x'.2.1 := by
      have htf := congrArg (fun M : Sym ↥A q ↦ (M : Multiset ↥A).toFinset) heq₂
      change (x.2.1.val + R₂.1.map Subtype.val).toFinset =
          (x'.2.1.val + R₂'.1.map Subtype.val).toFinset at htf
      rwa [htoFinset₂ x.2.1 R₂, htoFinset₂ x'.2.1 R₂'] at htf
    have hx : x = x' := Sigma.ext (Subtype.ext h1) (heq_of_eq (Subtype.ext h2))
    subst hx
    have hm₁ := congrArg Sym.toMultiset heq₁
    change x.1.1.val + R₁.1.map Subtype.val = x.1.1.val + R₁'.1.map Subtype.val at hm₁
    have hm₂ := congrArg Sym.toMultiset heq₂
    change x.2.1.val + R₂.1.map Subtype.val = x.2.1.val + R₂'.1.map Subtype.val at hm₂
    have hR₁ : R₁ = R₁' :=
      Sym.ext (Multiset.map_injective Subtype.val_injective (add_left_cancel hm₁))
    have hR₂ : R₂ = R₂' :=
      Sym.ext (Multiset.map_injective Subtype.val_injective (add_left_cancel hm₂))
    rw [hR₁, hR₂]
  have hD_card : D.card = A.card.choose r₁ * (A.card - r₁).choose r₂ := by
    rw [Finset.card_sigma]
    have hfib : ∀ S₁ : {S // S ∈ P₁},
        (P₂.attach.filter fun S₂ : {S // S ∈ P₂} ↦ S₂.1 ⊆ Finset.univ \ S₁.1).card =
          (A.card - r₁).choose r₂ := by
      intro S₁
      have heq_card :
          (P₂.attach.filter fun S₂ : {S // S ∈ P₂} ↦ S₂.1 ⊆ Finset.univ \ S₁.1).card =
            ((Finset.univ \ S₁.1).powersetCard r₂).card := by
        refine Finset.card_nbij (fun S₂ : {S // S ∈ P₂} ↦ S₂.1) ?_ ?_ ?_
        · intro S₂ hS₂
          obtain ⟨_, hsub⟩ := Finset.mem_filter.mp hS₂
          exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨hsub, hS₂_card S₂⟩)
        · intro S₂ _ S₂' _ heq
          exact Subtype.ext heq
        · intro S hS
          obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS)
          refine ⟨⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩⟩, ?_, rfl⟩
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hsub⟩)
      rw [heq_card, Finset.card_powersetCard,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe,
        hS₁_card S₁]
    rw [Finset.sum_congr rfl fun S₁ _ ↦ hfib S₁, Finset.sum_const, Finset.card_attach,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
  have hT_card : T.card = A.card.choose r₁ * (p - 1).choose (r₁ - 1) *
      (A.card - r₁).choose r₂ * (q - 1).choose (r₂ - 1) := by
    rw [Finset.card_sigma]
    have hterm : ∀ x ∈ D,
        ((Finset.univ : Finset (Sym ↥x.1.1 (p - r₁))) ×ˢ
            (Finset.univ : Finset (Sym ↥x.2.1 (q - r₂)))).card =
          (p - 1).choose (r₁ - 1) * (q - 1).choose (r₂ - 1) := by
      intro x _
      rw [Finset.card_product, Finset.card_univ, Finset.card_univ,
        Sym.card_sym_eq_choose, Sym.card_sym_eq_choose, Fintype.card_coe, Fintype.card_coe,
        hS₁_card x.1, hS₂_card x.2]
      have h1 : (r₁ + (p - r₁) - 1).choose (p - r₁) = (p - 1).choose (r₁ - 1) := by
        rw [show r₁ + (p - r₁) - 1 = p - 1 by omega,
          ← Nat.choose_symm (by omega : p - r₁ ≤ p - 1),
          show p - 1 - (p - r₁) = r₁ - 1 by omega]
      have h2 : (r₂ + (q - r₂) - 1).choose (q - r₂) = (q - 1).choose (r₂ - 1) := by
        rw [show r₂ + (q - r₂) - 1 = q - 1 by omega,
          ← Nat.choose_symm (by omega : q - r₂ ≤ q - 1),
          show q - 1 - (q - r₂) = r₂ - 1 by omega]
      rw [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hD_card]
    ring
  rw [← hT_card]
  exact Finset.card_le_card_of_injOn f hmap hinj

/-! ### Small-Cardinality Normal Upper Bound (`|A| ≤ k^(13/9)`) -/

private lemma neg_log_one_sub_ge_cubic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    x + x ^ 2 / 2 + x ^ 3 / 3 ≤ -Real.log (1 - x) := by
  let g : ℝ → ℝ := fun t ↦ -Real.log (1 - t) - (t + t ^ 2 / 2 + t ^ 3 / 3)
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt g ((1 - t)⁻¹ - (1 + t + t ^ 2)) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s)) (-((-1) / (1 - t))) t :=
      ((hasDerivAt_id t).const_sub 1 |>.log h1t).neg
    have hd1' : HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s)) (1 - t)⁻¹ t := by
      simpa [neg_div, neg_neg, one_div] using hd1
    have hd2 : HasDerivAt (fun s : ℝ ↦ s + s ^ 2 / 2 + s ^ 3 / 3) (1 + t + t ^ 2) t := by
      convert (((hasDerivAt_id t).fun_add ((hasDerivAt_pow 2 t).div_const 2)).fun_add
        ((hasDerivAt_pow 3 t).div_const 3)) using 1
      · ext s; dsimp only [id]
      · norm_num
    exact hd1'.sub hd2
  have hmono : MonotoneOn g (Set.Ico (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ (by fun_prop)
      refine ContinuousOn.neg (ContinuousOn.log (by fun_prop) fun t ht ↦ ?_)
      linarith [ht.2]
    · intro t ht
      exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hderiv t ht').deriv]
      have hpos : 0 < 1 - t := by linarith [ht'.2]
      have hnum : 0 ≤ t ^ 3 / (1 - t) := div_nonneg (pow_nonneg ht'.1 3) hpos.le
      have heq : (1 - t)⁻¹ - (1 + t + t ^ 2) = t ^ 3 / (1 - t) := by
        field_simp [hpos.ne']; ring
      linarith
  have hg0 : g 0 = 0 := by simp [g]
  have hge := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hx0, hx1⟩ hx0
  change g 0 ≤ g x at hge
  rw [hg0] at hge
  dsimp only [g] at hge
  linarith

private lemma log_opt_split_ge {m p r : ℝ} (hm : 0 < m) (hp : 0 < p) (hr : 0 < r)
    (hrm : r < m) (hrp : r < p) (hr_le : r ≤ m * p / (m + p))
    (hr_ge : m * p / (m + p) - 1 ≤ r) (hm_gap : 1 ≤ m - m * p / (m + p))
    (hp_gap : 1 ≤ p - m * p / (m + p)) :
    (m + p) * Real.log (1 + p / m) - p - 4 ≤
      m * Real.log m + 2 * p * Real.log p - 2 * r * Real.log r -
        (m - r) * Real.log (m - r) - (p - r) * Real.log (p - r) - p - p * Real.log m := by
  set rStar : ℝ := m * p / (m + p)
  have hmp : 0 < m + p := by positivity
  have hm_star : m - rStar = m ^ 2 / (m + p) := by
    dsimp only [rStar]; field_simp [hmp.ne']; ring
  have hp_star : p - rStar = p ^ 2 / (m + p) := by
    dsimp only [rStar]; field_simp [hmp.ne']; ring
  have hrStar_pos : 0 < rStar := div_pos (mul_pos hm hp) hmp
  have hmr_pos : 0 < m - r := by linarith
  have hpr_pos : 0 < p - r := by linarith
  have hm_star_pos : 0 < m - rStar := by linarith
  have hp_star_pos : 0 < p - rStar := by linarith
  have hcrit : 2 * Real.log rStar - Real.log (m - rStar) - Real.log (p - rStar) = 0 := by
    have hsq : rStar ^ 2 / ((m - rStar) * (p - rStar)) = 1 := by
      rw [hm_star, hp_star]
      dsimp only [rStar]
      field_simp [hmp.ne', hm.ne', hp.ne']
    have hlog1 : Real.log (rStar ^ 2 / ((m - rStar) * (p - rStar))) = 0 := by
      rw [hsq, Real.log_one]
    rw [Real.log_div (pow_ne_zero 2 hrStar_pos.ne') (mul_pos hm_star_pos hp_star_pos).ne',
      Real.log_pow, Real.log_mul hm_star_pos.ne' hp_star_pos.ne'] at hlog1
    push_cast at hlog1
    linarith
  have hval_star : 2 * rStar * Real.log rStar + (m - rStar) * Real.log (m - rStar) +
      (p - rStar) * Real.log (p - rStar) =
      2 * m * Real.log m + 2 * p * Real.log p - (m + p) * Real.log (m + p) := by
    have hr_log : Real.log rStar = Real.log m + Real.log p - Real.log (m + p) := by
      dsimp only [rStar]
      rw [Real.log_div (mul_pos hm hp).ne' hmp.ne', Real.log_mul hm.ne' hp.ne']
    have hm_log : Real.log (m - rStar) = 2 * Real.log m - Real.log (m + p) := by
      rw [hm_star, Real.log_div (pow_ne_zero 2 hm.ne') hmp.ne', Real.log_pow]
      push_cast; rfl
    have hp_log : Real.log (p - rStar) = 2 * Real.log p - Real.log (m + p) := by
      rw [hp_star, Real.log_div (pow_ne_zero 2 hp.ne') hmp.ne', Real.log_pow]
      push_cast; rfl
    rw [hr_log, hm_log, hp_log]
    ring
  have hdiv_r : 2 * r * Real.log (r / rStar) ≤ 0 := by
    have hlog_le : Real.log (r / rStar) ≤ 0 := Real.log_nonpos (by positivity)
      ((div_le_one hrStar_pos).mpr hr_le)
    nlinarith
  have hdiv_m : (m - r) * Real.log ((m - r) / (m - rStar)) ≤ 2 := by
    have hle := Real.log_le_sub_one_of_pos (div_pos hmr_pos hm_star_pos)
    have hmul := mul_le_mul_of_nonneg_left hle hmr_pos.le
    have hid : (m - r) * ((m - r) / (m - rStar) - 1) =
        ((m - rStar) + (rStar - r)) * (rStar - r) / (m - rStar) := by
      field_simp [hm_star_pos.ne']; ring
    have h3 : ((m - rStar) + (rStar - r)) * (rStar - r) ≤ ((m - rStar) + 1) * 1 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    have h4 : ((m - rStar) + 1) * 1 / (m - rStar) ≤ 2 := by
      rw [div_le_iff₀ hm_star_pos]; linarith
    exact hmul.trans ((hid ▸ div_le_div_of_nonneg_right h3 hm_star_pos.le).trans h4)
  have hdiv_p : (p - r) * Real.log ((p - r) / (p - rStar)) ≤ 2 := by
    have hle := Real.log_le_sub_one_of_pos (div_pos hpr_pos hp_star_pos)
    have hmul := mul_le_mul_of_nonneg_left hle hpr_pos.le
    have hid : (p - r) * ((p - r) / (p - rStar) - 1) =
        ((p - rStar) + (rStar - r)) * (rStar - r) / (p - rStar) := by
      field_simp [hp_star_pos.ne']; ring
    have h3 : ((p - rStar) + (rStar - r)) * (rStar - r) ≤ ((p - rStar) + 1) * 1 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    have h4 : ((p - rStar) + 1) * 1 / (p - rStar) ≤ 2 := by
      rw [div_le_iff₀ hp_star_pos]; linarith
    exact hmul.trans ((hid ▸ div_le_div_of_nonneg_right h3 hp_star_pos.le).trans h4)
  have hdiff_id : 2 * r * Real.log r + (m - r) * Real.log (m - r) +
      (p - r) * Real.log (p - r) -
      (2 * rStar * Real.log rStar + (m - rStar) * Real.log (m - rStar) +
        (p - rStar) * Real.log (p - rStar)) =
      2 * r * Real.log (r / rStar) + (m - r) * Real.log ((m - r) / (m - rStar)) +
        (p - r) * Real.log ((p - r) / (p - rStar)) +
      (r - rStar) * (2 * Real.log rStar - Real.log (m - rStar) - Real.log (p - rStar)) := by
    rw [Real.log_div hr.ne' hrStar_pos.ne', Real.log_div hmr_pos.ne' hm_star_pos.ne',
      Real.log_div hpr_pos.ne' hp_star_pos.ne']
    ring
  rw [hcrit, mul_zero, add_zero] at hdiff_id
  have h1mp : Real.log (1 + p / m) = Real.log (m + p) - Real.log m := by
    rw [show 1 + p / m = (m + p) / m by field_simp [hm.ne'], Real.log_div hmp.ne' hm.ne']
  rw [h1mp]
  linarith [hval_star, hdiff_id, hdiv_r, hdiv_m, hdiv_p]

private lemma stirling_half_lb {k M P R : ℕ} (hk : 10 ^ 12 ≤ k)
    (hR : 1 ≤ R) (hRM : R < M) (hRP : R < P) (hPk : (P : ℝ) ≤ (0.6 : ℝ) * (k : ℝ)) :
    (1 / (81 * (0.6 : ℝ) ^ 3 * (k : ℝ) ^ 3 * (M : ℝ))) *
        (((M : ℝ) ^ M * (P : ℝ) ^ (2 * P) /
          ((R : ℝ) ^ (2 * R) * ((M - R : ℕ) : ℝ) ^ (M - R) *
            ((P - R : ℕ) : ℝ) ^ (P - R))) * Real.exp (-(P : ℝ))) ≤
      ((R : ℝ) / (P : ℝ)) * ((M.factorial : ℝ) * (P.factorial : ℝ) ^ 2 /
        ((R.factorial : ℝ) ^ 2 * ((M - R).factorial : ℝ) * ((P - R).factorial : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hMR_pos : (0 : ℝ) < ((M - R : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hPR_pos : (0 : ℝ) < ((P - R : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hnum_lb : ((M : ℝ) / Real.exp 1) ^ M * ((P : ℝ) / Real.exp 1) ^ (2 * P) ≤
      (M.factorial : ℝ) * (P.factorial : ℝ) ^ 2 := by
    have hM := pow_div_exp_le_factorial M
    have hP2 : ((P : ℝ) / Real.exp 1) ^ (2 * P) ≤ (P.factorial : ℝ) ^ 2 := by
      rw [mul_comm 2 P, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (pow_div_exp_le_factorial P) 2
    exact mul_le_mul hM hP2 (by positivity) (by positivity)
  have hden_ub : (R.factorial : ℝ) ^ 2 * ((M - R).factorial : ℝ) * ((P - R).factorial : ℝ) ≤
      (Real.exp 1 ^ 4 * (R : ℝ) ^ 2 * ((M - R : ℕ) : ℝ) * ((P - R : ℕ) : ℝ)) *
        (((R : ℝ) / Real.exp 1) ^ (2 * R) *
          (((M - R : ℕ) : ℝ) / Real.exp 1) ^ (M - R) *
          (((P - R : ℕ) : ℝ) / Real.exp 1) ^ (P - R)) := by
    have hR2 : (R.factorial : ℝ) ^ 2 ≤
        (Real.exp 1 * (R : ℝ)) ^ 2 * ((R : ℝ) / Real.exp 1) ^ (2 * R) := by
      calc (R.factorial : ℝ) ^ 2 ≤ (Real.exp 1 * (R : ℝ) * ((R : ℝ) / Real.exp 1) ^ R) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (factorial_le_exp_mul_pow_div_exp R hR) 2
        _ = (Real.exp 1 * (R : ℝ)) ^ 2 * ((R : ℝ) / Real.exp 1) ^ (2 * R) := by
            rw [mul_pow, ← pow_mul, mul_comm R 2]
    have hMR := factorial_le_exp_mul_pow_div_exp (M - R) (by omega)
    have hPR := factorial_le_exp_mul_pow_div_exp (P - R) (by omega)
    calc (R.factorial : ℝ) ^ 2 * ((M - R).factorial : ℝ) * ((P - R).factorial : ℝ)
        ≤ ((Real.exp 1 * (R : ℝ)) ^ 2 * ((R : ℝ) / Real.exp 1) ^ (2 * R)) *
            (Real.exp 1 * ((M - R : ℕ) : ℝ) * (((M - R : ℕ) : ℝ) / Real.exp 1) ^ (M - R)) *
            (Real.exp 1 * ((P - R : ℕ) : ℝ) *
              (((P - R : ℕ) : ℝ) / Real.exp 1) ^ (P - R)) := by gcongr
      _ = _ := by ring
  have hpoly_ub : Real.exp 1 ^ 4 * (P : ℝ) * (R : ℝ) * ((M - R : ℕ) : ℝ) *
        ((P - R : ℕ) : ℝ) ≤ 81 * (0.6 : ℝ) ^ 3 * (k : ℝ) ^ 3 * (M : ℝ) := by
    have he4 : Real.exp 1 ^ 4 ≤ 81 := by
      calc Real.exp 1 ^ 4 ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ he_pos.le he3 4
        _ = 81 := by norm_num
    have hMR_le : ((M - R : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M R
    have hR_le : (R : ℝ) ≤ (0.6 : ℝ) * (k : ℝ) := le_trans (by exact_mod_cast hRP.le) hPk
    have hPR_le : ((P - R : ℕ) : ℝ) ≤ (0.6 : ℝ) * (k : ℝ) :=
      le_trans (by exact_mod_cast Nat.sub_le P R) hPk
    have h3 : (P : ℝ) * (R : ℝ) * ((P - R : ℕ) : ℝ) ≤ ((0.6 : ℝ) * (k : ℝ)) ^ 3 := by
      calc (P : ℝ) * (R : ℝ) * ((P - R : ℕ) : ℝ)
          ≤ ((0.6 : ℝ) * (k : ℝ)) * ((0.6 : ℝ) * (k : ℝ)) * ((0.6 : ℝ) * (k : ℝ)) := by gcongr
        _ = ((0.6 : ℝ) * (k : ℝ)) ^ 3 := by ring
    calc Real.exp 1 ^ 4 * (P : ℝ) * (R : ℝ) * ((M - R : ℕ) : ℝ) * ((P - R : ℕ) : ℝ)
        = Real.exp 1 ^ 4 * ((P : ℝ) * (R : ℝ) * ((P - R : ℕ) : ℝ)) * ((M - R : ℕ) : ℝ) := by
          ring
      _ ≤ 81 * ((0.6 : ℝ) * (k : ℝ)) ^ 3 * (M : ℝ) := by gcongr
      _ = 81 * (0.6 : ℝ) ^ 3 * (k : ℝ) ^ 3 * (M : ℝ) := by ring
  have he_pow_eq : ((Real.exp 1) ^ (2 * R) * (Real.exp 1) ^ (M - R) *
        (Real.exp 1) ^ (P - R)) / ((Real.exp 1) ^ M * (Real.exp 1) ^ (2 * P)) =
      Real.exp (-(P : ℝ)) := by
    rw [← pow_add, ← pow_add, show 2 * R + (M - R) + (P - R) = M + P by omega]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
      ← Real.exp_sub]
    congr 1; push_cast; ring
  have hdiv_le := div_le_div₀ (by positivity) hnum_lb (by positivity) hden_ub
  have hrw1 : ((R : ℝ) / (P : ℝ)) * (((M : ℝ) / Real.exp 1) ^ M *
        ((P : ℝ) / Real.exp 1) ^ (2 * P) /
        ((Real.exp 1 ^ 4 * (R : ℝ) ^ 2 * ((M - R : ℕ) : ℝ) * ((P - R : ℕ) : ℝ)) *
          (((R : ℝ) / Real.exp 1) ^ (2 * R) * (((M - R : ℕ) : ℝ) / Real.exp 1) ^ (M - R) *
            (((P - R : ℕ) : ℝ) / Real.exp 1) ^ (P - R)))) =
      (1 / (Real.exp 1 ^ 4 * (P : ℝ) * (R : ℝ) * ((M - R : ℕ) : ℝ) * ((P - R : ℕ) : ℝ))) *
        (((M : ℝ) ^ M * (P : ℝ) ^ (2 * P) /
          ((R : ℝ) ^ (2 * R) * ((M - R : ℕ) : ℝ) ^ (M - R) * ((P - R : ℕ) : ℝ) ^ (P - R))) *
          Real.exp (-(P : ℝ))) := by
    rw [← he_pow_eq, div_pow, div_pow, div_pow, div_pow, div_pow]
    field_simp [he_pos.ne', hP_pos.ne', hR_pos.ne', hMR_pos.ne', hPR_pos.ne']
  have hrw2 : (1 / (81 * (0.6 : ℝ) ^ 3 * (k : ℝ) ^ 3 * (M : ℝ))) ≤
      (1 / (Real.exp 1 ^ 4 * (P : ℝ) * (R : ℝ) * ((M - R : ℕ) : ℝ) * ((P - R : ℕ) : ℝ))) :=
    one_div_le_one_div_of_le (by positivity) hpoly_ub
  calc (1 / (81 * (0.6 : ℝ) ^ 3 * (k : ℝ) ^ 3 * (M : ℝ))) *
        (((M : ℝ) ^ M * (P : ℝ) ^ (2 * P) /
          ((R : ℝ) ^ (2 * R) * ((M - R : ℕ) : ℝ) ^ (M - R) * ((P - R : ℕ) : ℝ) ^ (P - R))) *
          Real.exp (-(P : ℝ)))
      ≤ (1 / (Real.exp 1 ^ 4 * (P : ℝ) * (R : ℝ) * ((M - R : ℕ) : ℝ) *
          ((P - R : ℕ) : ℝ))) *
          (((M : ℝ) ^ M * (P : ℝ) ^ (2 * P) /
            ((R : ℝ) ^ (2 * R) * ((M - R : ℕ) : ℝ) ^ (M - R) *
              ((P - R : ℕ) : ℝ) ^ (P - R))) * Real.exp (-(P : ℝ))) :=
        mul_le_mul_of_nonneg_right hrw2 (by positivity)
    _ = _ := hrw1.symm
    _ ≤ ((R : ℝ) / (P : ℝ)) * ((M.factorial : ℝ) * (P.factorial : ℝ) ^ 2 /
          ((R.factorial : ℝ) ^ 2 * ((M - R).factorial : ℝ) * ((P - R).factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left hdiv_le (by positivity)

private lemma log_half_stirling_ge {k M P : ℕ} (hk : 10 ^ 12 ≤ k)
    (hM_lo : 10 ^ 10 ≤ M) (hP_lo : 5 * 10 ^ 11 ≤ P)
    (hPk : (P : ℝ) ≤ (0.6 : ℝ) * (k : ℝ))
    (hM_le_100M : (M : ℝ) + (P : ℝ) ≤ 100 * (M : ℝ))
    (hP_gap : 1 ≤ (P : ℝ) - (M : ℝ) * (P : ℝ) / ((M : ℝ) + (P : ℝ))) :
    let R := (M * P) / (M + P)
    let E := ((M : ℝ) ^ M * (P : ℝ) ^ (2 * P) /
        ((R : ℝ) ^ (2 * R) * ((M - R : ℕ) : ℝ) ^ (M - R) * ((P - R : ℕ) : ℝ) ^ (P - R))) *
        Real.exp (-(P : ℝ))
    1 / (81 * (0.6 : ℝ) ^ 3 * (k : ℝ) ^ 3 * (M : ℝ)) * E ≤
        (P.factorial : ℝ) * (M.choose R : ℝ) * ((P - 1).choose (R - 1) : ℝ) ∧
      ((M : ℝ) + (P : ℝ)) * Real.log (1 + (P : ℝ) / (M : ℝ)) - (P : ℝ) - 4 ≤
        Real.log (E / (M : ℝ) ^ P) := by
  intro R E
  have hR_le : R * (M + P) ≤ M * P := Nat.div_mul_le_self (M * P) (M + P)
  have hR_lt : M * P < (R + 1) * (M + P) := by
    rw [Nat.add_mul, one_mul]
    have hmod := Nat.mod_lt (M * P) (by omega : 0 < M + P)
    have hdiv := Nat.div_add_mod (M * P) (M + P)
    rw [mul_comm] at hdiv
    change R * (M + P) + M * P % (M + P) = M * P at hdiv
    linarith
  have hR_pos : 1 ≤ R := Nat.div_pos (by nlinarith) (by omega)
  have hRM : R < M := Nat.div_lt_of_lt_mul (by nlinarith)
  have hRP : R < P := Nat.div_lt_of_lt_mul (by nlinarith)
  have hchoose_real : ∀ a b : ℕ, b ≤ a →
      (a.choose b : ℝ) = (a.factorial : ℝ) / ((b.factorial : ℝ) * ((a - b).factorial : ℝ)) := by
    intro a b hab
    have hmul := Nat.choose_mul_factorial_mul_factorial hab
    have hreal : (a.choose b : ℝ) * ((b.factorial : ℝ) * ((a - b).factorial : ℝ)) =
        (a.factorial : ℝ) := by
      have : (a.choose b : ℝ) * (b.factorial : ℝ) * ((a - b).factorial : ℝ) =
        (a.factorial : ℝ) := by
        exact_mod_cast hmul
      linarith
    exact eq_div_of_mul_eq (by positivity) hreal
  have hfac_sub_one : ∀ a : ℕ, 1 ≤ a → ((a - 1).factorial : ℝ) = (a.factorial : ℝ) / (a : ℝ) := by
    intro a ha
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0) with ⟨a', rfl⟩
    rw [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a')]
  have hL_eq : (P.factorial : ℝ) * (M.choose R : ℝ) * ((P - 1).choose (R - 1) : ℝ) =
      ((R : ℝ) / (P : ℝ)) * ((M.factorial : ℝ) * (P.factorial : ℝ) ^ 2 /
        ((R.factorial : ℝ) ^ 2 * ((M - R).factorial : ℝ) * ((P - R).factorial : ℝ))) := by
    rw [hchoose_real M R hRM.le, hchoose_real (P - 1) (R - 1) (by omega),
      hfac_sub_one P (by omega), hfac_sub_one R hR_pos,
      show (P - 1) - (R - 1) = P - R by omega]
    have hp0 : (P : ℝ) ≠ 0 := by positivity
    have hr0 : (R : ℝ) ≠ 0 := by positivity
    have hrf : (R.factorial : ℝ) ≠ 0 := by positivity
    have hmf : ((M - R).factorial : ℝ) ≠ 0 := by positivity
    have hpf : ((P - R).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hp0, hr0, hrf, hmf, hpf]
  have hst := stirling_half_lb hk hR_pos hRM hRP hPk
  rw [← hL_eq] at hst
  refine ⟨hst, ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos_r : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_pos
  have hMP_pos : (0 : ℝ) < (M : ℝ) + (P : ℝ) := by positivity
  have hcast_mr : ((M - R : ℕ) : ℝ) = (M : ℝ) - (R : ℝ) := by
    have : M - R + R = M := by omega
    have h : ((M - R : ℕ) : ℝ) + (R : ℝ) = (M : ℝ) := by exact_mod_cast this
    linarith
  have hcast_pr : ((P - R : ℕ) : ℝ) = (P : ℝ) - (R : ℝ) := by
    have : P - R + R = P := by omega
    have h : ((P - R : ℕ) : ℝ) + (R : ℝ) = (P : ℝ) := by exact_mod_cast this
    linarith
  have hlogE : Real.log (E / (M : ℝ) ^ P) =
      (M : ℝ) * Real.log (M : ℝ) + 2 * (P : ℝ) * Real.log (P : ℝ) -
        2 * (R : ℝ) * Real.log (R : ℝ) - ((M - R : ℕ) : ℝ) * Real.log ((M - R : ℕ) : ℝ) -
        ((P - R : ℕ) : ℝ) * Real.log ((P - R : ℕ) : ℝ) - (P : ℝ) - (P : ℝ) * Real.log (M : ℝ) := by
    dsimp only [E]
    have hMR_pos : (0 : ℝ) < ((M - R : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hPR_pos : (0 : ℝ) < ((P - R : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_pow]
    push_cast
    ring
  rw [hlogE, hcast_mr, hcast_pr]
  refine log_opt_split_ge hM_pos hP_pos hR_pos_r (by exact_mod_cast hRM) (by exact_mod_cast hRP)
    ((le_div_iff₀ hMP_pos).mpr (by exact_mod_cast hR_le))
    (by have : ((M : ℝ) * (P : ℝ)) < ((R : ℝ) + 1) * ((M : ℝ) + (P : ℝ)) := by exact_mod_cast hR_lt
        have : (M : ℝ) * (P : ℝ) / ((M : ℝ) + (P : ℝ)) < (R : ℝ) + 1 :=
          (div_lt_iff₀ hMP_pos).mpr this
        linarith)
    (by have : (M : ℝ) - (M : ℝ) * (P : ℝ) / ((M : ℝ) + (P : ℝ)) =
          (M : ℝ) ^ 2 / ((M : ℝ) + (P : ℝ)) := by field_simp [hMP_pos.ne']; ring
        rw [this, le_div_iff₀ hMP_pos]
        have hM100 : 100 ≤ (M : ℝ) := by exact_mod_cast (by omega : 100 ≤ M)
        nlinarith)
    hP_gap

private lemma log_ten_pow_seventy_two_lt : Real.log ((10 : ℝ) ^ 72) < 168 := by
  have hexp : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h1000 : (1000 : ℝ) < Real.exp 7 := by
    have h1 : (1000 : ℝ) < (2.7182818283 : ℝ) ^ 7 := by norm_num
    have h2 : (2.7182818283 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
      pow_lt_pow_left₀ hexp (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h2
    simpa using h1.trans h2
  have hlog1000 : Real.log 1000 < 7 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h1000
  have hpow : (10 : ℝ) ^ 72 = 1000 ^ 24 := by norm_num
  rw [hpow, Real.log_pow]
  push_cast
  linarith

private lemma case2_log_reduce {m p q m' : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) (hm' : 1 ≤ m')
    (hpq : p = q ∨ p = q + 1)
    (hm'_lo : (m : ℝ) ^ 2 / ((m : ℝ) + (p : ℝ)) ≤ (m' : ℝ))
    (hm'_hi : (m' : ℝ) ≤ (m : ℝ) ^ 2 / ((m : ℝ) + (p : ℝ)) + 1) :
    let N : ℝ := (m : ℝ) ^ 2 + (m : ℝ) * (q : ℝ) + (q : ℝ) ^ 2
    ((m : ℝ) * (q : ℝ) ^ 2 / (2 * ((m : ℝ) + (q : ℝ)) ^ 2) - (q : ℝ) ^ 2 / ((m : ℝ) + (q : ℝ)) +
        (q : ℝ) ^ 2 * ((m : ℝ) + (q : ℝ)) / (2 * N) +
        (m : ℝ) * (q : ℝ) ^ 3 / (3 * ((m : ℝ) + (q : ℝ)) ^ 3) +
        (q : ℝ) ^ 3 * ((m : ℝ) + (q : ℝ)) ^ 2 / (3 * N ^ 2)) - 3 ≤
      ((m : ℝ) + (p : ℝ)) * Real.log (1 + (p : ℝ) / (m : ℝ)) - (p : ℝ) +
        ((m' : ℝ) + (q : ℝ)) * Real.log (1 + (q : ℝ) / (m' : ℝ)) - (q : ℝ) +
        (q : ℝ) * Real.log ((m' : ℝ) / (m : ℝ)) := by
  intro N
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hp_pos : (0 : ℝ) < (p : ℝ) := by rcases hpq with rfl | rfl <;> positivity
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'
  have hD₁_pos : (0 : ℝ) < (m : ℝ) + (p : ℝ) := by positivity
  have hDq_pos : (0 : ℝ) < (m : ℝ) + (q : ℝ) := by positivity
  have hD₂_pos : (0 : ℝ) < (m' : ℝ) + (q : ℝ) := by positivity
  have hlog_m'm : -Real.log (1 + (p : ℝ) / (m : ℝ)) ≤ Real.log ((m' : ℝ) / (m : ℝ)) := by
    have hdiv : 1 / (1 + (p : ℝ) / (m : ℝ)) ≤ (m' : ℝ) / (m : ℝ) := by
      have h1 : 1 / (1 + (p : ℝ) / (m : ℝ)) =
          ((m : ℝ) ^ 2 / ((m : ℝ) + (p : ℝ))) / (m : ℝ) := by
        field_simp [hm_pos.ne', hD₁_pos.ne']
      rw [h1]
      exact div_le_div_of_nonneg_right hm'_lo hm_pos.le
    have hlog := Real.log_le_log (by positivity) hdiv
    rwa [one_div, Real.log_inv] at hlog
  have hpq_red :
      (m : ℝ) * Real.log (1 + (q : ℝ) / (m : ℝ)) - (q : ℝ) - 1 ≤
        ((m : ℝ) + (p : ℝ)) * Real.log (1 + (p : ℝ) / (m : ℝ)) - (p : ℝ) -
          (q : ℝ) * Real.log (1 + (p : ℝ) / (m : ℝ)) := by
    rcases hpq with rfl | rfl
    · linarith
    · push_cast
      have ha1_pos : (0 : ℝ) < (m : ℝ) + (q : ℝ) + 1 := by positivity
      have h1p_eq : 1 + ((q : ℝ) + 1) / (m : ℝ) = ((m : ℝ) + (q : ℝ) + 1) / (m : ℝ) := by
        field_simp [hm_pos.ne']; ring
      have h1q_eq : 1 + (q : ℝ) / (m : ℝ) = ((m : ℝ) + (q : ℝ)) / (m : ℝ) := by
        field_simp [hm_pos.ne']
      have hlog_diff : Real.log (1 + ((q : ℝ) + 1) / (m : ℝ)) -
          Real.log (1 + (q : ℝ) / (m : ℝ)) =
          Real.log (((m : ℝ) + (q : ℝ) + 1) / ((m : ℝ) + (q : ℝ))) := by
        rw [h1p_eq, h1q_eq, ← Real.log_div (by positivity) (by positivity)]
        congr 1; field_simp [hm_pos.ne', hDq_pos.ne']
      have hlb : 1 ≤ ((m : ℝ) + (q : ℝ) + 1) *
          (Real.log (1 + ((q : ℝ) + 1) / (m : ℝ)) - Real.log (1 + (q : ℝ) / (m : ℝ))) := by
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos ha1_pos hDq_pos)
        have hsub : 1 - (((m : ℝ) + (q : ℝ) + 1) / ((m : ℝ) + (q : ℝ)))⁻¹ =
            1 / ((m : ℝ) + (q : ℝ) + 1) := by
          field_simp [hDq_pos.ne', ha1_pos.ne']; ring
        rw [hsub, ← hlog_diff] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 ha1_pos.le
        have h1eq : ((m : ℝ) + (q : ℝ) + 1) * (1 / ((m : ℝ) + (q : ℝ) + 1)) = 1 := by
          field_simp [ha1_pos.ne']
        linarith
      have hub : Real.log (1 + ((q : ℝ) + 1) / (m : ℝ)) - Real.log (1 + (q : ℝ) / (m : ℝ)) ≤
          1 / ((m : ℝ) + (q : ℝ)) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos ha1_pos hDq_pos)
        have hsub : ((m : ℝ) + (q : ℝ) + 1) / ((m : ℝ) + (q : ℝ)) - 1 =
            1 / ((m : ℝ) + (q : ℝ)) := by
          field_simp [hDq_pos.ne']; ring
        rwa [hsub, ← hlog_diff] at h1
      have hq_ub : (q : ℝ) * (Real.log (1 + ((q : ℝ) + 1) / (m : ℝ)) -
          Real.log (1 + (q : ℝ) / (m : ℝ))) ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left hub hq_pos.le
        have h2 : (q : ℝ) * (1 / ((m : ℝ) + (q : ℝ))) ≤ 1 := by
          rw [mul_one_div, div_le_one hDq_pos]; linarith
        exact h1.trans h2
      have hlogq_nn : 0 ≤ Real.log (1 + (q : ℝ) / (m : ℝ)) :=
        Real.log_nonneg (by linarith [div_nonneg hq_pos.le hm_pos.le])
      nlinarith
  set u : ℝ := (q : ℝ) / ((m : ℝ) + (q : ℝ))
  set v : ℝ := (q : ℝ) / ((m' : ℝ) + (q : ℝ))
  have hlog_u : Real.log (1 + (q : ℝ) / (m : ℝ)) = -Real.log (1 - u) := by
    have h1 : 1 + (q : ℝ) / (m : ℝ) = (1 - u)⁻¹ := by
      dsimp only [u]; field_simp [hm_pos.ne', hDq_pos.ne']; ring
    rw [h1, Real.log_inv]
  have hlog_v : Real.log (1 + (q : ℝ) / (m' : ℝ)) = -Real.log (1 - v) := by
    have h1 : 1 + (q : ℝ) / (m' : ℝ) = (1 - v)⁻¹ := by
      dsimp only [v]; field_simp [hm'_pos.ne', hD₂_pos.ne']; ring
    rw [h1, Real.log_inv]
  have hcubic_u := neg_log_one_sub_ge_cubic (x := u) (by positivity)
    ((div_lt_one hDq_pos).mpr (by linarith))
  have hcubic_v := neg_log_one_sub_ge_cubic (x := v) (by positivity)
    ((div_lt_one hD₂_pos).mpr (by linarith))
  have hcub_sum :
      ((m : ℝ) * (q : ℝ) ^ 2 / (2 * ((m : ℝ) + (q : ℝ)) ^ 2) - (q : ℝ) ^ 2 / ((m : ℝ) + (q : ℝ)) +
          (m : ℝ) * (q : ℝ) ^ 3 / (3 * ((m : ℝ) + (q : ℝ)) ^ 3)) +
        ((q : ℝ) ^ 2 / (2 * ((m' : ℝ) + (q : ℝ))) +
          (q : ℝ) ^ 3 / (3 * ((m' : ℝ) + (q : ℝ)) ^ 2)) ≤
      (m : ℝ) * Real.log (1 + (q : ℝ) / (m : ℝ)) - (q : ℝ) +
        ((m' : ℝ) + (q : ℝ)) * Real.log (1 + (q : ℝ) / (m' : ℝ)) - (q : ℝ) := by
    have h1 : (m : ℝ) * (u + u ^ 2 / 2 + u ^ 3 / 3) - (q : ℝ) =
        (m : ℝ) * (q : ℝ) ^ 2 / (2 * ((m : ℝ) + (q : ℝ)) ^ 2) -
          (q : ℝ) ^ 2 / ((m : ℝ) + (q : ℝ)) +
          (m : ℝ) * (q : ℝ) ^ 3 / (3 * ((m : ℝ) + (q : ℝ)) ^ 3) := by
      dsimp only [u]; field_simp [hDq_pos.ne']; ring
    have h2 : ((m' : ℝ) + (q : ℝ)) * (v + v ^ 2 / 2 + v ^ 3 / 3) - (q : ℝ) =
        (q : ℝ) ^ 2 / (2 * ((m' : ℝ) + (q : ℝ))) +
          (q : ℝ) ^ 3 / (3 * ((m' : ℝ) + (q : ℝ)) ^ 2) := by
      dsimp only [v]; field_simp [hD₂_pos.ne']; ring
    rw [hlog_u, hlog_v, ← h1, ← h2]
    have ha := mul_le_mul_of_nonneg_left hcubic_u hm_pos.le
    have hb := mul_le_mul_of_nonneg_left hcubic_v hD₂_pos.le
    linarith
  have hN_pos : 0 < N := by positivity
  set D₂star : ℝ := N / ((m : ℝ) + (q : ℝ))
  have hD₂star_ge : (q : ℝ) ≤ D₂star := by
    rw [le_div_iff₀ hDq_pos]
    dsimp only [N]; nlinarith [sq_nonneg (m : ℝ)]
  have hD₂star_pos : 0 < D₂star := lt_of_lt_of_le hq_pos hD₂star_ge
  have hD₂_le_star : (m' : ℝ) + (q : ℝ) ≤ D₂star + 1 := by
    have hqp : (q : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (by rcases hpq with rfl | rfl <;> omega : q ≤ p)
    have hdiv_le : (m : ℝ) ^ 2 / ((m : ℝ) + (p : ℝ)) ≤ (m : ℝ) ^ 2 / ((m : ℝ) + (q : ℝ)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hDq_pos (by linarith)
    have hid : (m : ℝ) ^ 2 / ((m : ℝ) + (q : ℝ)) + (q : ℝ) = D₂star := by
      dsimp only [D₂star, N]; field_simp [hDq_pos.ne']; ring
    linarith
  have hD₂_shift :
      (q : ℝ) ^ 2 / (2 * D₂star) + (q : ℝ) ^ 3 / (3 * D₂star ^ 2) - 2 ≤
        (q : ℝ) ^ 2 / (2 * ((m' : ℝ) + (q : ℝ))) +
          (q : ℝ) ^ 3 / (3 * ((m' : ℝ) + (q : ℝ)) ^ 2) := by
    have hq_le_D2 : (q : ℝ) ≤ (m' : ℝ) + (q : ℝ) := by linarith
    have hdiff1 : (q : ℝ) ^ 2 / (2 * D₂star) - (q : ℝ) ^ 2 / (2 * ((m' : ℝ) + (q : ℝ))) ≤ 1 := by
      have hid : (q : ℝ) ^ 2 / (2 * D₂star) - (q : ℝ) ^ 2 / (2 * ((m' : ℝ) + (q : ℝ))) =
          ((m' : ℝ) + (q : ℝ) - D₂star) * ((q : ℝ) ^ 2 / (2 * D₂star * ((m' : ℝ) + (q : ℝ)))) := by
        field_simp [hD₂star_pos.ne', hD₂_pos.ne']
      rw [hid]
      have hq2_le : (q : ℝ) ^ 2 / (2 * D₂star * ((m' : ℝ) + (q : ℝ))) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hmul := mul_le_mul hD₂star_ge hq_le_D2 hq_pos.le hD₂star_pos.le
        have hsq : (q : ℝ) ^ 2 ≤ D₂star * ((m' : ℝ) + (q : ℝ)) := by linarith [sq (q : ℝ)]
        linarith [show 0 ≤ D₂star * ((m' : ℝ) + (q : ℝ)) by positivity]
      have hnn : 0 ≤ (q : ℝ) ^ 2 / (2 * D₂star * ((m' : ℝ) + (q : ℝ))) := by positivity
      calc ((m' : ℝ) + (q : ℝ) - D₂star) *
            ((q : ℝ) ^ 2 / (2 * D₂star * ((m' : ℝ) + (q : ℝ))))
          ≤ 1 * ((q : ℝ) ^ 2 / (2 * D₂star * ((m' : ℝ) + (q : ℝ)))) :=
            mul_le_mul_of_nonneg_right (by linarith) hnn
        _ ≤ 1 := by linarith
    have hdiff2 : (q : ℝ) ^ 3 / (3 * D₂star ^ 2) -
        (q : ℝ) ^ 3 / (3 * ((m' : ℝ) + (q : ℝ)) ^ 2) ≤ 1 := by
      have hid : (q : ℝ) ^ 3 / (3 * D₂star ^ 2) -
          (q : ℝ) ^ 3 / (3 * ((m' : ℝ) + (q : ℝ)) ^ 2) =
          ((m' : ℝ) + (q : ℝ) - D₂star) *
            ((q : ℝ) ^ 3 / (3 * D₂star * ((m' : ℝ) + (q : ℝ)) ^ 2) +
              (q : ℝ) ^ 3 / (3 * D₂star ^ 2 * ((m' : ℝ) + (q : ℝ)))) := by
        field_simp [hD₂star_pos.ne', hD₂_pos.ne']; ring
      rw [hid]
      have hq3a : (q : ℝ) ^ 3 / (3 * D₂star * ((m' : ℝ) + (q : ℝ)) ^ 2) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul : (q : ℝ) * (q : ℝ) ^ 2 ≤ D₂star * ((m' : ℝ) + (q : ℝ)) ^ 2 :=
          mul_le_mul hD₂star_ge (pow_le_pow_left₀ hq_pos.le hq_le_D2 2) (by positivity)
            hD₂star_pos.le
        have hq3 : (q : ℝ) ^ 3 ≤ D₂star * ((m' : ℝ) + (q : ℝ)) ^ 2 := by
          linarith [show (q : ℝ) ^ 3 = (q : ℝ) * (q : ℝ) ^ 2 by ring]
        linarith
      have hq3b : (q : ℝ) ^ 3 / (3 * D₂star ^ 2 * ((m' : ℝ) + (q : ℝ))) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul : (q : ℝ) ^ 2 * (q : ℝ) ≤ D₂star ^ 2 * ((m' : ℝ) + (q : ℝ)) :=
          mul_le_mul (pow_le_pow_left₀ hq_pos.le hD₂star_ge 2) hq_le_D2 hq_pos.le
            (sq_nonneg D₂star)
        have hq3 : (q : ℝ) ^ 3 ≤ D₂star ^ 2 * ((m' : ℝ) + (q : ℝ)) := by
          linarith [show (q : ℝ) ^ 3 = (q : ℝ) ^ 2 * (q : ℝ) by ring]
        linarith
      have hnn : 0 ≤ (q : ℝ) ^ 3 / (3 * D₂star * ((m' : ℝ) + (q : ℝ)) ^ 2) +
          (q : ℝ) ^ 3 / (3 * D₂star ^ 2 * ((m' : ℝ) + (q : ℝ))) := by positivity
      calc ((m' : ℝ) + (q : ℝ) - D₂star) *
            ((q : ℝ) ^ 3 / (3 * D₂star * ((m' : ℝ) + (q : ℝ)) ^ 2) +
              (q : ℝ) ^ 3 / (3 * D₂star ^ 2 * ((m' : ℝ) + (q : ℝ))))
          ≤ 1 * ((q : ℝ) ^ 3 / (3 * D₂star * ((m' : ℝ) + (q : ℝ)) ^ 2) +
              (q : ℝ) ^ 3 / (3 * D₂star ^ 2 * ((m' : ℝ) + (q : ℝ)))) :=
            mul_le_mul_of_nonneg_right (by linarith) hnn
        _ ≤ 1 := by linarith
    linarith
  have hD2s_eq : (q : ℝ) ^ 2 / (2 * D₂star) + (q : ℝ) ^ 3 / (3 * D₂star ^ 2) =
      (q : ℝ) ^ 2 * ((m : ℝ) + (q : ℝ)) / (2 * N) +
        (q : ℝ) ^ 3 * ((m : ℝ) + (q : ℝ)) ^ 2 / (3 * N ^ 2) := by
    dsimp only [D₂star]; field_simp [hDq_pos.ne', hN_pos.ne']
  have hqm := mul_le_mul_of_nonneg_left hlog_m'm hq_pos.le
  linarith

private lemma case2_F_lower {k m q : ℕ} (hk : 10 ^ 72 ≤ k) (hm_lo : k < 9 * m)
    (hcard : (m : ℝ) ≤ (k : ℝ) ^ (13 / 9 : ℝ)) (hq_ge : 5 * 10 ^ 71 ≤ q)
    (hq_ub : 2 * q ≤ k) (hk_ub : k ≤ 2 * q + 1) :
    let N : ℝ := (m : ℝ) ^ 2 + (m : ℝ) * (q : ℝ) + (q : ℝ) ^ 2
    11 + 10 * Real.log (k : ℝ) ≤
      (m : ℝ) * (q : ℝ) ^ 2 / (2 * ((m : ℝ) + (q : ℝ)) ^ 2) - (q : ℝ) ^ 2 / ((m : ℝ) + (q : ℝ)) +
        (q : ℝ) ^ 2 * ((m : ℝ) + (q : ℝ)) / (2 * N) +
        (m : ℝ) * (q : ℝ) ^ 3 / (3 * ((m : ℝ) + (q : ℝ)) ^ 3) +
        (q : ℝ) ^ 3 * ((m : ℝ) + (q : ℝ)) ^ 2 / (3 * N ^ 2) := by
  intro N
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDq_pos : (0 : ℝ) < (m : ℝ) + (q : ℝ) := by positivity
  have hN_pos : 0 < N := by positivity
  set t : ℝ := (k : ℝ) / 10 ^ 72
  have ht1 : 1 ≤ t := (one_le_div (by positivity)).mpr (by exact_mod_cast hk)
  have ht_pos : 0 < t := by linarith
  have hlog_k_ub : Real.log (k : ℝ) ≤ 159 + 9 * t ^ (1 / 9 : ℝ) := by
    have hk_eq : (k : ℝ) = (10 : ℝ) ^ 72 * t := by dsimp only [t]; ring
    have hlogt : Real.log t ≤ 9 * (t ^ (1 / 9 : ℝ) - 1) := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < t ^ (1 / 9 : ℝ))
      have hpow : (t ^ (1 / 9 : ℝ)) ^ (9 : ℕ) = t := by
        rw [← Real.rpow_natCast (t ^ (1 / 9 : ℝ)) 9, ← Real.rpow_mul ht_pos.le]; norm_num
      calc Real.log t = Real.log ((t ^ (1 / 9 : ℝ)) ^ (9 : ℕ)) := by rw [hpow]
        _ = 9 * Real.log (t ^ (1 / 9 : ℝ)) := by rw [Real.log_pow]; push_cast; ring
        _ ≤ 9 * (t ^ (1 / 9 : ℝ) - 1) := by linarith
    calc Real.log (k : ℝ) = Real.log ((10 : ℝ) ^ 72 * t) := by rw [hk_eq]
      _ = Real.log ((10 : ℝ) ^ 72) + Real.log t := Real.log_mul (by positivity) ht_pos.ne'
      _ ≤ 168 + 9 * (t ^ (1 / 9 : ℝ) - 1) := add_le_add log_ten_pow_seventy_two_lt.le hlogt
      _ = 159 + 9 * t ^ (1 / 9 : ℝ) := by ring
  have hq_k : (0.49 : ℝ) * (k : ℝ) ≤ (q : ℝ) := by
    have : (k : ℝ) ≤ 2 * (q : ℝ) + 1 := by exact_mod_cast hk_ub
    have : (10 ^ 72 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  by_cases hm_small : m ≤ 2 * k
  · have hmq_lo : 2 * (q : ℝ) ≤ 9 * (m : ℝ) := by exact_mod_cast (by omega : 2 * q ≤ 9 * m)
    have hmq_hi : (m : ℝ) ≤ 5 * (q : ℝ) := by exact_mod_cast (by omega : m ≤ 5 * q)
    have hF_id :
        (m : ℝ) * (q : ℝ) ^ 2 / (2 * ((m : ℝ) + (q : ℝ)) ^ 2) - (q : ℝ) ^ 2 / ((m : ℝ) + (q : ℝ)) +
          (q : ℝ) ^ 2 * ((m : ℝ) + (q : ℝ)) / (2 * N) +
          (m : ℝ) * (q : ℝ) ^ 3 / (3 * ((m : ℝ) + (q : ℝ)) ^ 3) +
          (q : ℝ) ^ 3 * ((m : ℝ) + (q : ℝ)) ^ 2 / (3 * N ^ 2) =
        (8 * (m : ℝ) ^ 5 * (q : ℝ) ^ 3 + 28 * (m : ℝ) ^ 4 * (q : ℝ) ^ 4 +
          46 * (m : ℝ) ^ 3 * (q : ℝ) ^ 5 + 36 * (m : ℝ) ^ 2 * (q : ℝ) ^ 6 +
          12 * (m : ℝ) * (q : ℝ) ^ 7 - 2 * (q : ℝ) ^ 8) /
        (12 * ((m : ℝ) + (q : ℝ)) ^ 3 * N ^ 2) := by
      dsimp only [N]; field_simp [hDq_pos.ne', hN_pos.ne']; ring
    have hnum_ge : 2 / 3 * (q : ℝ) ^ 8 ≤
        8 * (m : ℝ) ^ 5 * (q : ℝ) ^ 3 + 28 * (m : ℝ) ^ 4 * (q : ℝ) ^ 4 +
          46 * (m : ℝ) ^ 3 * (q : ℝ) ^ 5 + 36 * (m : ℝ) ^ 2 * (q : ℝ) ^ 6 +
          12 * (m : ℝ) * (q : ℝ) ^ 7 - 2 * (q : ℝ) ^ 8 := by
      have hq8 : 2 / 3 * (q : ℝ) ^ 8 ≤ 12 * (m : ℝ) * (q : ℝ) ^ 7 - 2 * (q : ℝ) ^ 8 := by
        have : 2 / 3 * (q : ℝ) ≤ 12 * (m : ℝ) - 2 * (q : ℝ) := by linarith
        calc 2 / 3 * (q : ℝ) ^ 8 = (2 / 3 * (q : ℝ)) * (q : ℝ) ^ 7 := by ring
          _ ≤ (12 * (m : ℝ) - 2 * (q : ℝ)) * (q : ℝ) ^ 7 :=
            mul_le_mul_of_nonneg_right this (pow_nonneg hq_pos.le 7)
          _ = 12 * (m : ℝ) * (q : ℝ) ^ 7 - 2 * (q : ℝ) ^ 8 := by ring
      have hpos : 0 ≤ 8 * (m : ℝ) ^ 5 * (q : ℝ) ^ 3 + 28 * (m : ℝ) ^ 4 * (q : ℝ) ^ 4 +
          46 * (m : ℝ) ^ 3 * (q : ℝ) ^ 5 + 36 * (m : ℝ) ^ 2 * (q : ℝ) ^ 6 := by positivity
      linarith
    have hden_le : 12 * ((m : ℝ) + (q : ℝ)) ^ 3 * N ^ 2 ≤ 3 * 10 ^ 6 * (q : ℝ) ^ 7 := by
      have hD : (m : ℝ) + (q : ℝ) ≤ 6 * (q : ℝ) := by linarith
      have hN : N ≤ 31 * (q : ℝ) ^ 2 := by dsimp only [N]; nlinarith
      calc 12 * ((m : ℝ) + (q : ℝ)) ^ 3 * N ^ 2
          ≤ 12 * (6 * (q : ℝ)) ^ 3 * (31 * (q : ℝ) ^ 2) ^ 2 := by gcongr
        _ = 2490912 * (q : ℝ) ^ 7 := by ring
        _ ≤ 3 * 10 ^ 6 * (q : ℝ) ^ 7 := by nlinarith [pow_nonneg hq_pos.le 7]
    have hF_lb : 10 ^ 65 * (q : ℝ) / 10 ^ 72 ≤
        (m : ℝ) * (q : ℝ) ^ 2 / (2 * ((m : ℝ) + (q : ℝ)) ^ 2) - (q : ℝ) ^ 2 / ((m : ℝ) + (q : ℝ)) +
          (q : ℝ) ^ 2 * ((m : ℝ) + (q : ℝ)) / (2 * N) +
          (m : ℝ) * (q : ℝ) ^ 3 / (3 * ((m : ℝ) + (q : ℝ)) ^ 3) +
          (q : ℝ) ^ 3 * ((m : ℝ) + (q : ℝ)) ^ 2 / (3 * N ^ 2) := by
      rw [hF_id, le_div_iff₀ (by positivity)]
      have hc : (10 ^ 65 / 10 ^ 72 : ℝ) * (3 * 10 ^ 6) ≤ 2 / 3 := by norm_num
      calc (10 ^ 65 * (q : ℝ) / 10 ^ 72) * (12 * ((m : ℝ) + (q : ℝ)) ^ 3 * N ^ 2)
          ≤ (10 ^ 65 * (q : ℝ) / 10 ^ 72) * (3 * 10 ^ 6 * (q : ℝ) ^ 7) := by gcongr
        _ = ((10 ^ 65 / 10 ^ 72 : ℝ) * (3 * 10 ^ 6)) * (q : ℝ) ^ 8 := by ring
        _ ≤ 2 / 3 * (q : ℝ) ^ 8 := mul_le_mul_of_nonneg_right hc (pow_nonneg hq_pos.le 8)
        _ ≤ _ := hnum_ge
    have ht19_le_t : t ^ (1 / 9 : ℝ) ≤ t := by
      simpa using Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : (1 / 9 : ℝ) ≤ 1)
    have hkt : (k : ℝ) = 10 ^ 72 * t := by dsimp only [t]; ring
    have hqt : 0.49 * t ≤ (q : ℝ) / 10 ^ 72 := by linarith
    linarith
  · push Not at hm_small
    have h4qm : 4 * (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 * q ≤ m)
    have hF_split : (m : ℝ) * (q : ℝ) ^ 3 / (4 * ((m : ℝ) + (q : ℝ)) ^ 3) +
        (q : ℝ) ^ 3 * ((m : ℝ) + (q : ℝ)) ^ 2 / (4 * N ^ 2) ≤
        (m : ℝ) * (q : ℝ) ^ 2 / (2 * ((m : ℝ) + (q : ℝ)) ^ 2) - (q : ℝ) ^ 2 / ((m : ℝ) + (q : ℝ)) +
          (q : ℝ) ^ 2 * ((m : ℝ) + (q : ℝ)) / (2 * N) +
          (m : ℝ) * (q : ℝ) ^ 3 / (3 * ((m : ℝ) + (q : ℝ)) ^ 3) +
          (q : ℝ) ^ 3 * ((m : ℝ) + (q : ℝ)) ^ 2 / (3 * N ^ 2) := by
      have hid :
          ((m : ℝ) * (q : ℝ) ^ 2 / (2 * ((m : ℝ) + (q : ℝ)) ^ 2) - (q : ℝ) ^ 2 / ((m : ℝ) +
            (q : ℝ)) +
            (q : ℝ) ^ 2 * ((m : ℝ) + (q : ℝ)) / (2 * N) +
            (m : ℝ) * (q : ℝ) ^ 3 / (3 * ((m : ℝ) + (q : ℝ)) ^ 3) +
            (q : ℝ) ^ 3 * ((m : ℝ) + (q : ℝ)) ^ 2 / (3 * N ^ 2)) -
            ((m : ℝ) * (q : ℝ) ^ 3 / (4 * ((m : ℝ) + (q : ℝ)) ^ 3) +
              (q : ℝ) ^ 3 * ((m : ℝ) + (q : ℝ)) ^ 2 / (4 * N ^ 2)) =
          (2 * (m : ℝ) ^ 5 * (q : ℝ) ^ 3 + 7 * (m : ℝ) ^ 4 * (q : ℝ) ^ 4 +
            7 * (m : ℝ) ^ 3 * (q : ℝ) ^ 5 - 6 * (m : ℝ) * (q : ℝ) ^ 7 - 5 * (q : ℝ) ^ 8) /
          (12 * ((m : ℝ) + (q : ℝ)) ^ 3 * N ^ 2) := by
        dsimp only [N]; field_simp [hDq_pos.ne', hN_pos.ne']; ring
      have h5q8 : 5 * (q : ℝ) ^ 8 ≤ 1 * (m : ℝ) ^ 3 * (q : ℝ) ^ 5 := by
        have h64 : 64 * (q : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 := by
          calc 64 * (q : ℝ) ^ 3 = (4 * (q : ℝ)) ^ 3 := by ring
            _ ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h4qm 3
        calc 5 * (q : ℝ) ^ 8 = (5 * (q : ℝ) ^ 3) * (q : ℝ) ^ 5 := by ring
          _ ≤ (1 * (m : ℝ) ^ 3) * (q : ℝ) ^ 5 :=
            mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hq_pos.le 3])
              (pow_nonneg hq_pos.le 5)
          _ = 1 * (m : ℝ) ^ 3 * (q : ℝ) ^ 5 := by ring
      have h6mq7 : 6 * (m : ℝ) * (q : ℝ) ^ 7 ≤ 6 * (m : ℝ) ^ 3 * (q : ℝ) ^ 5 := by
        have h16 : (q : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith
        calc 6 * (m : ℝ) * (q : ℝ) ^ 7 = 6 * (m : ℝ) * (q : ℝ) ^ 5 * (q : ℝ) ^ 2 := by ring
          _ ≤ 6 * (m : ℝ) * (q : ℝ) ^ 5 * (m : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left h16 (by positivity)
          _ = 6 * (m : ℝ) ^ 3 * (q : ℝ) ^ 5 := by ring
      have hpos : 0 ≤ 2 * (m : ℝ) ^ 5 * (q : ℝ) ^ 3 + 7 * (m : ℝ) ^ 4 * (q : ℝ) ^ 4 := by
        positivity
      have hdiv : 0 ≤
          ((m : ℝ) * (q : ℝ) ^ 2 / (2 * ((m : ℝ) + (q : ℝ)) ^ 2) - (q : ℝ) ^ 2 / ((m : ℝ) +
            (q : ℝ)) +
            (q : ℝ) ^ 2 * ((m : ℝ) + (q : ℝ)) / (2 * N) +
            (m : ℝ) * (q : ℝ) ^ 3 / (3 * ((m : ℝ) + (q : ℝ)) ^ 3) +
            (q : ℝ) ^ 3 * ((m : ℝ) + (q : ℝ)) ^ 2 / (3 * N ^ 2)) -
            ((m : ℝ) * (q : ℝ) ^ 3 / (4 * ((m : ℝ) + (q : ℝ)) ^ 3) +
              (q : ℝ) ^ 3 * ((m : ℝ) + (q : ℝ)) ^ 2 / (4 * N ^ 2)) := by
        rw [hid]; exact div_nonneg (by linarith) (by positivity)
      linarith
    have hD_ub : (m : ℝ) + (q : ℝ) ≤ 5 / 4 * (m : ℝ) := by linarith
    have hN_ub : N ≤ 21 / 16 * (m : ℝ) ^ 2 := by dsimp only [N]; nlinarith
    have hp1 : 16 / 125 * ((q : ℝ) ^ 3 / (m : ℝ) ^ 2) ≤
        (m : ℝ) * (q : ℝ) ^ 3 / (4 * ((m : ℝ) + (q : ℝ)) ^ 3) := by
      have hden : 4 * ((m : ℝ) + (q : ℝ)) ^ 3 ≤ 4 * (5 / 4 * (m : ℝ)) ^ 3 := by gcongr
      have h1 : 16 / 125 * ((q : ℝ) ^ 3 / (m : ℝ) ^ 2) =
          ((m : ℝ) * (q : ℝ) ^ 3) / (4 * (5 / 4 * (m : ℝ)) ^ 3) := by
        field_simp [hm_pos.ne']; ring
      rw [h1]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hp2 : 64 / 441 * ((q : ℝ) ^ 3 / (m : ℝ) ^ 2) ≤
        (q : ℝ) ^ 3 * ((m : ℝ) + (q : ℝ)) ^ 2 / (4 * N ^ 2) := by
      have hnum : (q : ℝ) ^ 3 * (m : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 * ((m : ℝ) + (q : ℝ)) ^ 2 := by
        gcongr; linarith
      have hden : 4 * N ^ 2 ≤ 4 * (21 / 16 * (m : ℝ) ^ 2) ^ 2 := by gcongr
      have h1 : 64 / 441 * ((q : ℝ) ^ 3 / (m : ℝ) ^ 2) =
          ((q : ℝ) ^ 3 * (m : ℝ) ^ 2) / (4 * (21 / 16 * (m : ℝ) ^ 2) ^ 2) := by
        field_simp [hm_pos.ne']; ring
      rw [h1]; exact div_le_div₀ (by positivity) hnum (by positivity) hden
    have hk3_m2 : (k : ℝ) ^ (1 / 9 : ℝ) ≤ (k : ℝ) ^ 3 / (m : ℝ) ^ 2 := by
      have hm2 : (m : ℝ) ^ 2 ≤ ((k : ℝ) ^ (13 / 9 : ℝ)) ^ 2 := pow_le_pow_left₀ hm_pos.le hcard 2
      have hk269 : ((k : ℝ) ^ (13 / 9 : ℝ)) ^ 2 = (k : ℝ) ^ (26 / 9 : ℝ) := by
        rw [← Real.rpow_natCast ((k : ℝ) ^ (13 / 9 : ℝ)) 2, ← Real.rpow_mul hk_pos.le]
        congr 1; norm_num
      have hpow : (k : ℝ) ^ (1 / 9 : ℝ) = (k : ℝ) ^ 3 / (k : ℝ) ^ (26 / 9 : ℝ) := by
        rw [← Real.rpow_natCast (k : ℝ) 3, ← Real.rpow_sub hk_pos]; congr 1; norm_num
      rw [hk269] at hm2; rw [hpow]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hm2
    have hk19_eq : (k : ℝ) ^ (1 / 9 : ℝ) = 10 ^ 8 * t ^ (1 / 9 : ℝ) := by
      have hkt : (k : ℝ) = 10 ^ 72 * t := by dsimp only [t]; ring
      have h108 : ((10 : ℝ) ^ 72) ^ (1 / 9 : ℝ) = 10 ^ 8 := by
        have : (10 : ℝ) ^ 72 = ((10 : ℝ) ^ 8) ^ (9 : ℕ) := by norm_num
        rw [this, ← Real.rpow_natCast ((10 : ℝ) ^ 8) 9, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [hkt, Real.mul_rpow (by positivity) (by positivity), h108]
    have hqm_lb : 0.03 * (k : ℝ) ^ (1 / 9 : ℝ) ≤
        (16 / 125 + 64 / 441) * ((q : ℝ) ^ 3 / (m : ℝ) ^ 2) := by
      have hq3 : ((0.49 : ℝ) * (k : ℝ)) ^ 3 ≤ (q : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hq_k 3
      have hc : (0.03 : ℝ) ≤ (16 / 125 + 64 / 441) * 0.49 ^ 3 := by norm_num
      calc (0.03 : ℝ) * (k : ℝ) ^ (1 / 9 : ℝ)
          ≤ (16 / 125 + 64 / 441) * 0.49 ^ 3 * (k : ℝ) ^ (1 / 9 : ℝ) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
        _ ≤ (16 / 125 + 64 / 441) * 0.49 ^ 3 * ((k : ℝ) ^ 3 / (m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hk3_m2 (by positivity)
        _ = (16 / 125 + 64 / 441) * (((0.49 : ℝ) * (k : ℝ)) ^ 3 / (m : ℝ) ^ 2) := by ring
        _ ≤ (16 / 125 + 64 / 441) * ((q : ℝ) ^ 3 / (m : ℝ) ^ 2) := by gcongr
    have ht19_ge : 1 ≤ t ^ (1 / 9 : ℝ) := Real.one_le_rpow ht1 (by positivity)
    rw [hk19_eq] at hqm_lb
    linarith

private lemma case2_margin_ge {k m : ℕ} (hk : 10 ^ 72 ≤ k) (hm_lo : k < 9 * m)
    (hcard : (m : ℝ) ≤ (k : ℝ) ^ (13 / 9 : ℝ)) :
    let p := (k + 1) / 2
    let q := k / 2
    let r₁ := (m * p) / (m + p)
    let m' := m - r₁
    8 + Real.log ((k : ℝ) * (81 * (0.6 : ℝ) ^ 3 * (k : ℝ) ^ 3 * (m : ℝ)) *
        (81 * (0.6 : ℝ) ^ 3 * (k : ℝ) ^ 3 * (m' : ℝ))) ≤
      ((m : ℝ) + (p : ℝ)) * Real.log (1 + (p : ℝ) / (m : ℝ)) - (p : ℝ) +
        ((m' : ℝ) + (q : ℝ)) * Real.log (1 + (q : ℝ) / (m' : ℝ)) - (q : ℝ) +
        (q : ℝ) * Real.log ((m' : ℝ) / (m : ℝ)) := by
  intro p q r₁ m'
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr₁_le : r₁ * (m + p) ≤ m * p := Nat.div_mul_le_self (m * p) (m + p)
  have hr₁_lt : m * p < (r₁ + 1) * (m + p) := by
    rw [Nat.add_mul, one_mul]
    have hmod := Nat.mod_lt (m * p) (by omega : 0 < m + p)
    have hdiv := Nat.div_add_mod (m * p) (m + p)
    rw [mul_comm] at hdiv
    change r₁ * (m + p) + m * p % (m + p) = m * p at hdiv
    linarith
  have hr₁_lt_m : r₁ < m := Nat.div_lt_of_lt_mul (by nlinarith)
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hr₁_lt_m)
  have hD₁_pos : (0 : ℝ) < (m : ℝ) + (p : ℝ) := add_pos hm_pos hp_pos
  have hm'_eq : (m' : ℝ) = (m : ℝ) - (r₁ : ℝ) := by
    have hsum : m' + r₁ = m := by omega
    have hcast : (m' : ℝ) + (r₁ : ℝ) = (m : ℝ) := by exact_mod_cast hsum
    linarith
  have hm'_lo : (m : ℝ) ^ 2 / ((m : ℝ) + (p : ℝ)) ≤ (m' : ℝ) := by
    have h1 : (r₁ : ℝ) ≤ (m : ℝ) * (p : ℝ) / ((m : ℝ) + (p : ℝ)) :=
      (le_div_iff₀ hD₁_pos).mpr (by exact_mod_cast hr₁_le)
    have h2 : (m : ℝ) - (m : ℝ) * (p : ℝ) / ((m : ℝ) + (p : ℝ)) =
        (m : ℝ) ^ 2 / ((m : ℝ) + (p : ℝ)) := by field_simp [hD₁_pos.ne']; ring
    linarith
  have hm'_hi : (m' : ℝ) ≤ (m : ℝ) ^ 2 / ((m : ℝ) + (p : ℝ)) + 1 := by
    have h1 : (m : ℝ) * (p : ℝ) < ((r₁ : ℝ) + 1) * ((m : ℝ) + (p : ℝ)) := by exact_mod_cast hr₁_lt
    have h2 : (m' : ℝ) * ((m : ℝ) + (p : ℝ)) ≤ (m : ℝ) ^ 2 + ((m : ℝ) + (p : ℝ)) := by
      have hm'_mul : (m' : ℝ) * ((m : ℝ) + (p : ℝ)) =
          ((m : ℝ) - (r₁ : ℝ)) * ((m : ℝ) + (p : ℝ)) := by
        rw [hm'_eq]
      nlinarith
    have hid : ((m : ℝ) ^ 2 / ((m : ℝ) + (p : ℝ)) + 1) * ((m : ℝ) + (p : ℝ)) =
        (m : ℝ) ^ 2 + ((m : ℝ) + (p : ℝ)) := by field_simp [hD₁_pos.ne']
    exact le_of_mul_le_mul_right (by linarith) hD₁_pos
  have hlog_lhs_ub :
      11 + Real.log ((k : ℝ) * (81 * (0.6 : ℝ) ^ 3 * (k : ℝ) ^ 3 * (m : ℝ)) *
          (81 * (0.6 : ℝ) ^ 3 * (k : ℝ) ^ 3 * (m' : ℝ))) ≤
        11 + 10 * Real.log (k : ℝ) := by
    have hm'_le : (m' : ℝ) ≤ (k : ℝ) ^ (13 / 9 : ℝ) :=
      le_trans (by exact_mod_cast Nat.sub_le m r₁) hcard
    have h108 : (81 * (0.6 : ℝ) ^ 3) ^ 2 ≤ (k : ℝ) ^ (1 / 9 : ℝ) := by
      have hc : (81 * (0.6 : ℝ) ^ 3) ^ 2 ≤ (10 : ℝ) ^ 8 := by norm_num
      have hk72 : (10 : ℝ) ^ 72 ≤ (k : ℝ) := by exact_mod_cast hk
      have hpow : (10 : ℝ) ^ 8 = ((10 : ℝ) ^ 72) ^ (1 / 9 : ℝ) := by
        have : (10 : ℝ) ^ 72 = ((10 : ℝ) ^ 8) ^ (9 : ℕ) := by norm_num
        rw [this, ← Real.rpow_natCast ((10 : ℝ) ^ 8) 9, ← Real.rpow_mul (by norm_num)]; norm_num
      exact hc.trans (hpow ▸ Real.rpow_le_rpow (by positivity) hk72 (by positivity))
    have hprod_le : (k : ℝ) * (81 * (0.6 : ℝ) ^ 3 * (k : ℝ) ^ 3 * (m : ℝ)) *
        (81 * (0.6 : ℝ) ^ 3 * (k : ℝ) ^ 3 * (m' : ℝ)) ≤ (k : ℝ) ^ 10 := by
      have hmm : (m : ℝ) * (m' : ℝ) ≤ ((k : ℝ) ^ (13 / 9 : ℝ)) ^ 2 := by
        calc (m : ℝ) * (m' : ℝ) ≤ (k : ℝ) ^ (13 / 9 : ℝ) * (k : ℝ) ^ (13 / 9 : ℝ) :=
              mul_le_mul hcard hm'_le hm'_pos.le (by positivity)
          _ = ((k : ℝ) ^ (13 / 9 : ℝ)) ^ 2 := (sq _).symm
      have hpow_eq : (k : ℝ) ^ (1 / 9 : ℝ) * ((k : ℝ) ^ 7 * ((k : ℝ) ^ (13 / 9 : ℝ)) ^ 2) =
          (k : ℝ) ^ 10 := by
        rw [← Real.rpow_natCast (k : ℝ) 7, ← Real.rpow_natCast ((k : ℝ) ^ (13 / 9 : ℝ)) 2,
          ← Real.rpow_natCast (k : ℝ) 10, ← Real.rpow_mul hk_pos.le, ← Real.rpow_add hk_pos,
          ← Real.rpow_add hk_pos]
        congr 1; norm_num
      calc (k : ℝ) * (81 * (0.6 : ℝ) ^ 3 * (k : ℝ) ^ 3 * (m : ℝ)) *
            (81 * (0.6 : ℝ) ^ 3 * (k : ℝ) ^ 3 * (m' : ℝ))
          = (81 * (0.6 : ℝ) ^ 3) ^ 2 * ((k : ℝ) ^ 7 * ((m : ℝ) * (m' : ℝ))) := by ring
        _ ≤ (k : ℝ) ^ (1 / 9 : ℝ) * ((k : ℝ) ^ 7 * ((k : ℝ) ^ (13 / 9 : ℝ)) ^ 2) := by gcongr
        _ = (k : ℝ) ^ 10 := hpow_eq
    have hc_pos : 0 < 81 * (0.6 : ℝ) ^ 3 * (k : ℝ) ^ 3 * (m : ℝ) :=
      mul_pos (mul_pos (by norm_num) (pow_pos hk_pos 3)) hm_pos
    have hc'_pos : 0 < 81 * (0.6 : ℝ) ^ 3 * (k : ℝ) ^ 3 * (m' : ℝ) :=
      mul_pos (mul_pos (by norm_num) (pow_pos hk_pos 3)) hm'_pos
    have hlog := Real.log_le_log (mul_pos (mul_pos hk_pos hc_pos) hc'_pos) hprod_le
    rw [Real.log_pow] at hlog; push_cast at hlog; linarith
  have hred := case2_log_reduce (m := m) (p := p) (q := q) (m' := m')
    (by omega) (by omega) (Nat.sub_pos_of_lt hr₁_lt_m)
    (by omega : p = q ∨ p = q + 1) hm'_lo hm'_hi
  have hF := case2_F_lower (k := k) (m := m) (q := q) hk hm_lo hcard
    (by omega) (by omega) (by omega)
  dsimp only at hred hF
  linarith

private lemma case2_combine_bounds {k n m m' p q : ℕ} {A₁ A₂ E₁ E₂ c₁ c₂ : ℝ}
    (hk_pos : (0 : ℝ) < k) (hm_pos : (0 : ℝ) < m) (hm'_pos : (0 : ℝ) < m')
    (hA₁_pos : 0 < A₁) (hA₂_pos : 0 < A₂) (hE₁_pos : 0 < E₁) (hE₂_pos : 0 < E₂)
    (hpq_sum : p + q = k)
    (hhalf₁ : 1 / A₁ * E₁ ≤ c₁ ∧
      ((m : ℝ) + (p : ℝ)) * Real.log (1 + (p : ℝ) / (m : ℝ)) - (p : ℝ) - 4 ≤
        Real.log (E₁ / (m : ℝ) ^ p))
    (hhalf₂ : 1 / A₂ * E₂ ≤ c₂ ∧
      ((m' : ℝ) + (q : ℝ)) * Real.log (1 + (q : ℝ) / (m' : ℝ)) - (q : ℝ) - 4 ≤
        Real.log (E₂ / (m' : ℝ) ^ q))
    (hmargin : 8 + Real.log ((k : ℝ) * A₁ * A₂) ≤
      ((m : ℝ) + (p : ℝ)) * Real.log (1 + (p : ℝ) / (m : ℝ)) - (p : ℝ) +
        ((m' : ℝ) + (q : ℝ)) * Real.log (1 + (q : ℝ) / (m' : ℝ)) - (q : ℝ) +
        (q : ℝ) * Real.log ((m' : ℝ) / (m : ℝ)))
    (hcomb : c₁ * c₂ ≤ (p.factorial : ℝ) * (q.factorial : ℝ) * (k : ℝ) * (n : ℝ))
    (hsqrt1 : 1 ≤ √(Real.pi * (k : ℝ) / 2)) (hn_nn : (0 : ℝ) ≤ (n : ℝ)) :
    (m : ℝ) ^ k ≤
      (p.factorial : ℝ) * (q.factorial : ℝ) * √(Real.pi * (k : ℝ) / 2) * (n : ℝ) := by
  have hc1_nn : 0 ≤ c₁ := (mul_nonneg (one_div_nonneg.mpr hA₁_pos.le) hE₁_pos.le).trans hhalf₁.1
  have h2_nn : 0 ≤ 1 / A₂ * E₂ := mul_nonneg (one_div_nonneg.mpr hA₂_pos.le) hE₂_pos.le
  have hlog_prod : Real.log ((k : ℝ) * A₁ * A₂) ≤
      Real.log ((E₁ / (m : ℝ) ^ p) * (E₂ / (m' : ℝ) ^ q) * ((m' : ℝ) / (m : ℝ)) ^ q) := by
    conv_rhs =>
      rw [Real.log_mul (mul_pos (div_pos hE₁_pos (pow_pos hm_pos p))
          (div_pos hE₂_pos (pow_pos hm'_pos q))).ne'
          (pow_pos (div_pos hm'_pos hm_pos) q).ne',
        Real.log_mul (div_pos hE₁_pos (pow_pos hm_pos p)).ne'
          (div_pos hE₂_pos (pow_pos hm'_pos q)).ne',
        Real.log_pow]
    linarith [hhalf₁.2, hhalf₂.2, hmargin]
  have hratio_ge := (Real.log_le_log_iff (mul_pos (mul_pos hk_pos hA₁_pos) hA₂_pos)
    (mul_pos (mul_pos (div_pos hE₁_pos (pow_pos hm_pos p))
      (div_pos hE₂_pos (pow_pos hm'_pos q)))
      (pow_pos (div_pos hm'_pos hm_pos) q))).mp hlog_prod
  have hid : (E₁ / (m : ℝ) ^ p) * (E₂ / (m' : ℝ) ^ q) * ((m' : ℝ) / (m : ℝ)) ^ q =
      (E₁ * E₂) / (m : ℝ) ^ k := by
    rw [div_pow, ← hpq_sum, pow_add]; field_simp [hm_pos.ne', hm'_pos.ne']
  rw [hid, le_div_iff₀ (pow_pos hm_pos k)] at hratio_ge
  have hkmk : (k : ℝ) * (m : ℝ) ^ k ≤ (1 / A₁ * E₁) * (1 / A₂ * E₂) := by
    rw [show (1 / A₁ * E₁) * (1 / A₂ * E₂) = (E₁ * E₂) / (A₁ * A₂) by ring,
      le_div_iff₀ (mul_pos hA₁_pos hA₂_pos)]
    linarith
  have hkmn : (k : ℝ) * (m : ℝ) ^ k ≤
      (p.factorial : ℝ) * (q.factorial : ℝ) * (k : ℝ) * (n : ℝ) :=
    hkmk.trans ((mul_le_mul hhalf₁.1 hhalf₂.1 h2_nn hc1_nn).trans hcomb)
  have hmn : (m : ℝ) ^ k ≤ (p.factorial : ℝ) * (q.factorial : ℝ) * (n : ℝ) :=
    (mul_le_mul_iff_right₀ hk_pos).mp (by linarith)
  calc (m : ℝ) ^ k ≤ (p.factorial : ℝ) * (q.factorial : ℝ) * (n : ℝ) := hmn
    _ ≤ (p.factorial : ℝ) * (q.factorial : ℝ) * (√(Real.pi * (k : ℝ) / 2) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hn_nn hsqrt1) (by positivity)
    _ = (p.factorial : ℝ) * (q.factorial : ℝ) * √(Real.pi * (k : ℝ) / 2) * (n : ℝ) := by ring

/-- Small-cardinality upper bound for `B_k[1]` sets: if `10^72 ≤ k`, `1 ≤ n`, `A ⊆ {1, ..., n}`
is a `B_k[1]` set, and `|A| ≤ k^(13/9)`, then `|A|^k ≤ ⌈k/2⌉! ⌊k/2⌋! √(π k / 2) n`. -/
theorem card_pow_le_normal_upper_bound_one_of_le_rpow {k n : ℕ}
    (hk : 10 ^ 72 ≤ k) (hn : 1 ≤ n) {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (n : ℤ))
    (hSidon : Set.IsAddSidonOfOrder (A : Set ℤ) k 1)
    (hcard : (A.card : ℝ) ≤ (k : ℝ) ^ (13 / 9 : ℝ)) :
    (A.card : ℝ) ^ k ≤
      (⌈(k : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(k : ℝ) / 2⌋₊.factorial : ℝ) *
        √(Real.pi * (k : ℝ) / 2) * (n : ℝ) := by
  set p := (k + 1) / 2
  set q := k / 2
  rw [ceil_half_natCast, floor_half_natCast]
  change (A.card : ℝ) ^ k ≤
    (p.factorial : ℝ) * (q.factorial : ℝ) * √(Real.pi * (k : ℝ) / 2) * (n : ℝ)
  have hpq_sum : p + q = k := ceil_half_add_floor_half k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt1 : 1 ≤ √(Real.pi * (k : ℝ) / 2) :=
    Real.one_le_sqrt.mpr (by
      nlinarith [Real.pi_gt_three, show (1 : ℝ) ≤ k by exact_mod_cast (by omega : 1 ≤ k)])
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hsmall : A.card ≤ k / 9
  · have hm_le_q : (A.card : ℝ) ≤ (q : ℝ) / 3 := by
      have : (3 : ℝ) * (A.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 3 * A.card ≤ q)
      linarith
    have hm_le_p : (A.card : ℝ) ≤ (p : ℝ) / 3 := by
      have : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : q ≤ p)
      linarith
    have hp_fac : (A.card : ℝ) ^ p ≤ (p.factorial : ℝ) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le_p p).trans (pow_div_three_le_factorial p)
    have hq_fac : (A.card : ℝ) ^ q ≤ (q.factorial : ℝ) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le_q q).trans (pow_div_three_le_factorial q)
    calc (A.card : ℝ) ^ k = (A.card : ℝ) ^ p * (A.card : ℝ) ^ q := by rw [← pow_add, hpq_sum]
      _ ≤ (p.factorial : ℝ) * (q.factorial : ℝ) :=
        mul_le_mul hp_fac hq_fac (by positivity) (by positivity)
      _ ≤ (p.factorial : ℝ) * (q.factorial : ℝ) * √(Real.pi * (k : ℝ) / 2) * (n : ℝ) := by
          have hsn : 1 ≤ √(Real.pi * (k : ℝ) / 2) * (n : ℝ) :=
            one_le_mul_of_one_le_of_one_le hsqrt1 hn1
          nlinarith [show (0 : ℝ) ≤ (p.factorial : ℝ) * (q.factorial : ℝ) by positivity]
  · push Not at hsmall
    set m := A.card
    have hm_gt_k9 : k < 9 * m := by omega
    have hm_ge : 10 ^ 11 ≤ m := by omega
    have hp_ge : 5 * 10 ^ 11 ≤ p := by omega
    have hq_ge : 5 * 10 ^ 11 ≤ q := by omega
    set r₁ := (m * p) / (m + p)
    have hr₁_pos : 1 ≤ r₁ := Nat.div_pos (by nlinarith) (by omega)
    have hr₁_lt_m : r₁ < m := Nat.div_lt_of_lt_mul (by nlinarith)
    have hr₁_lt_p : r₁ < p := Nat.div_lt_of_lt_mul (by nlinarith)
    set m' := m - r₁
    have hr₁_mul_le : r₁ * (m + p) ≤ m * p := Nat.div_mul_le_self (m * p) (m + p)
    have hm_le_10m' : m ≤ 10 * m' := by
      have h1 : m * m ≤ m' * (m + p) := by
        have hsum : m' * (m + p) + r₁ * (m + p) = m * (m + p) := by
          rw [← Nat.add_mul, show m' + r₁ = m by omega]
        nlinarith
      have h2 : m + p < 10 * m := by omega
      nlinarith
    have hm'_ge : 10 ^ 10 ≤ m' := by omega
    set r₂ := (m' * q) / (m' + q)
    have hr₂_pos : 1 ≤ r₂ := Nat.div_pos (by nlinarith) (by omega)
    have hr₂_lt_m' : r₂ < m' := Nat.div_lt_of_lt_mul (by nlinarith)
    have hr₂_lt_q : r₂ < q := Nat.div_lt_of_lt_mul (by nlinarith)
    have hcomb : (p.factorial : ℝ) * (m.choose r₁ : ℝ) * ((p - 1).choose (r₁ - 1) : ℝ) *
        ((q.factorial : ℝ) * (m'.choose r₂ : ℝ) * ((q - 1).choose (r₂ - 1) : ℝ)) ≤
        (p.factorial : ℝ) * (q.factorial : ℝ) * (k : ℝ) * (n : ℝ) := by
      have hreal : (m.choose r₁ : ℝ) * ((p - 1).choose (r₁ - 1) : ℝ) *
          (m'.choose r₂ : ℝ) * ((q - 1).choose (r₂ - 1) : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
        exact_mod_cast (choose_prod_le_card_disjointMultisetPairs A hr₁_pos hr₁_lt_m.le
          hr₁_lt_p.le hr₂_pos hr₂_lt_m'.le hr₂_lt_q.le).trans
          (card_disjointMultisetPairs_le (by omega) hn hpq_sum hA hSidon)
      calc (p.factorial : ℝ) * (m.choose r₁ : ℝ) * ((p - 1).choose (r₁ - 1) : ℝ) *
            ((q.factorial : ℝ) * (m'.choose r₂ : ℝ) * ((q - 1).choose (r₂ - 1) : ℝ))
          = ((p.factorial : ℝ) * (q.factorial : ℝ)) * ((m.choose r₁ : ℝ) *
              ((p - 1).choose (r₁ - 1) : ℝ) * (m'.choose r₂ : ℝ) *
              ((q - 1).choose (r₂ - 1) : ℝ)) := by ring
        _ ≤ ((p.factorial : ℝ) * (q.factorial : ℝ)) * ((k : ℝ) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hreal (by positivity)
        _ = (p.factorial : ℝ) * (q.factorial : ℝ) * (k : ℝ) * (n : ℝ) := by ring
    have hp06 : (p : ℝ) ≤ (0.6 : ℝ) * (k : ℝ) := by
      have : (p : ℝ) ≤ (k : ℝ) / 2 + 1 := by
        have : (p : ℝ) ≤ ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : p ≤ k / 2 + 1)
        have : (2 : ℝ) * ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast (by omega : 2 * (k / 2) ≤ k)
        linarith
      have : (10 ^ 72 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hq06 : (q : ℝ) ≤ (0.6 : ℝ) * (k : ℝ) := by
      have : (2 : ℝ) * (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * q ≤ k)
      linarith
    have hm_le_k2 : (m : ℝ) ≤ (k : ℝ) ^ 2 / 8 := by
      have hpow3 : (m : ℝ) ^ 3 ≤ ((k : ℝ) ^ 2 / 8) ^ 3 := by
        have hk13 : ((k : ℝ) ^ (13 / 9 : ℝ)) ^ (3 : ℕ) = (k : ℝ) ^ (13 / 3 : ℝ) := by
          rw [← Real.rpow_natCast ((k : ℝ) ^ (13 / 9 : ℝ)) 3, ← Real.rpow_mul hk_pos.le]
          congr 1; norm_num
        have hk53_ge : (512 : ℝ) ≤ (k : ℝ) ^ (5 / 3 : ℝ) := by
          have hk72 : (10 : ℝ) ^ 72 ≤ (k : ℝ) := by exact_mod_cast hk
          have h105 : (10 : ℝ) ^ 120 = ((10 : ℝ) ^ 72) ^ (5 / 3 : ℝ) := by
            have : (10 : ℝ) ^ 72 = ((10 : ℝ) ^ 24) ^ (3 : ℕ) := by norm_num
            rw [this, ← Real.rpow_natCast ((10 : ℝ) ^ 24) 3, ← Real.rpow_mul (by norm_num)]
            rw [show ((3 : ℕ) : ℝ) * (5 / 3 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            norm_num
          have h512 : (512 : ℝ) ≤ (10 : ℝ) ^ 120 := by norm_num
          exact h512.trans (h105 ▸ Real.rpow_le_rpow (by positivity) hk72 (by positivity))
        have h46 : (k : ℝ) ^ (13 / 3 : ℝ) ≤ ((k : ℝ) ^ 2 / 8) ^ 3 := by
          rw [div_pow, show (8 : ℝ) ^ 3 = 512 by norm_num, le_div_iff₀ (by norm_num)]
          have hadd : (k : ℝ) ^ (13 / 3 : ℝ) * (k : ℝ) ^ (5 / 3 : ℝ) = ((k : ℝ) ^ 2) ^ 3 := by
            rw [← Real.rpow_add hk_pos, show (13 / 3 : ℝ) + 5 / 3 = ((6 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]
            ring
          calc (k : ℝ) ^ (13 / 3 : ℝ) * 512 ≤ (k : ℝ) ^ (13 / 3 : ℝ) * (k : ℝ) ^ (5 / 3 : ℝ) :=
                mul_le_mul_of_nonneg_left hk53_ge (by positivity)
            _ = ((k : ℝ) ^ 2) ^ 3 := hadd
        exact (pow_le_pow_left₀ (Nat.cast_nonneg m) hcard 3).trans (hk13 ▸ h46)
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow3
    have hhalf₁ := log_half_stirling_ge (M := m) (P := p) (by omega)
      (by omega : 10 ^ 10 ≤ m) hp_ge hp06
      (by exact_mod_cast (by omega : m + p ≤ 100 * m))
      (by have hmp : (0 : ℝ) < (m : ℝ) + (p : ℝ) := by positivity
          have : (p : ℝ) - (m : ℝ) * (p : ℝ) / ((m : ℝ) + (p : ℝ)) =
              (p : ℝ) ^ 2 / ((m : ℝ) + (p : ℝ)) := by field_simp [hmp.ne']; ring
          rw [this, le_div_iff₀ hmp]
          have : (p : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : p ≤ k)
          have : (k : ℝ) / 2 ≤ (p : ℝ) := by
            have : (k : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * p)
            linarith
          have : (10 ^ 72 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          nlinarith)
    have hhalf₂ := log_half_stirling_ge (M := m') (P := q) (by omega) hm'_ge hq_ge hq06
      (by exact_mod_cast (by omega : m' + q ≤ 100 * m'))
      (by have hmq : (0 : ℝ) < (m' : ℝ) + (q : ℝ) := by positivity
          have : (q : ℝ) - (m' : ℝ) * (q : ℝ) / ((m' : ℝ) + (q : ℝ)) =
              (q : ℝ) ^ 2 / ((m' : ℝ) + (q : ℝ)) := by field_simp [hmq.ne']; ring
          rw [this, le_div_iff₀ hmq]
          have : (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m r₁
          have : (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : q ≤ k)
          have : (k : ℝ) / 2 - 1 ≤ (q : ℝ) := by
            have : (k : ℝ) ≤ 2 * (q : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ 2 * q + 1)
            linarith
          have : (10 ^ 72 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          nlinarith)
    have hmargin := case2_margin_ge hk hm_gt_k9 hcard
    dsimp only at hhalf₁ hhalf₂ hmargin
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm'_pos : (0 : ℝ) < (m' : ℝ) := by positivity
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hA₁_pos : 0 < 81 * (0.6 : ℝ) ^ 3 * (k : ℝ) ^ 3 * (m : ℝ) := by positivity
    have hA₂_pos : 0 < 81 * (0.6 : ℝ) ^ 3 * (k : ℝ) ^ 3 * (m' : ℝ) := by positivity
    have hE₁_pos : 0 < ((m : ℝ) ^ m * (p : ℝ) ^ (2 * p) / ((r₁ : ℝ) ^ (2 * r₁) *
        ((m - r₁ : ℕ) : ℝ) ^ (m - r₁) * ((p - r₁ : ℕ) : ℝ) ^ (p - r₁))) *
        Real.exp (-(p : ℝ)) :=
      mul_pos (div_pos (mul_pos (pow_pos hm_pos _) (pow_pos hp_pos _))
        (mul_pos (mul_pos (pow_pos (Nat.cast_pos.mpr hr₁_pos) _)
          (pow_pos (Nat.cast_pos.mpr (by omega)) _))
          (pow_pos (Nat.cast_pos.mpr (by omega)) _))) (Real.exp_pos _)
    have hE₂_pos : 0 < ((m' : ℝ) ^ m' * (q : ℝ) ^ (2 * q) / ((r₂ : ℝ) ^ (2 * r₂) *
        ((m' - r₂ : ℕ) : ℝ) ^ (m' - r₂) * ((q - r₂ : ℕ) : ℝ) ^ (q - r₂))) *
        Real.exp (-(q : ℝ)) :=
      mul_pos (div_pos (mul_pos (pow_pos hm'_pos _) (pow_pos hq_pos _))
        (mul_pos (mul_pos (pow_pos (Nat.cast_pos.mpr hr₂_pos) _)
          (pow_pos (Nat.cast_pos.mpr (by omega)) _))
          (pow_pos (Nat.cast_pos.mpr (by omega)) _))) (Real.exp_pos _)
    exact case2_combine_bounds hk_pos hm_pos hm'_pos hA₁_pos hA₂_pos hE₁_pos hE₂_pos
      hpq_sum hhalf₁ hhalf₂ hmargin hcomb hsqrt1 (Nat.cast_nonneg n)

/-- For `10^72 ≤ k`, `k^(4/3) * (log k)^2 ≤ k^(13/9)`. -/
theorem rpow_four_thirds_mul_log_sq_le_rpow {k : ℕ} (hk : 10 ^ 72 ≤ k) :
    (k : ℝ) ^ (4 / 3 : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ (k : ℝ) ^ (13 / 9 : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  set v : ℝ := (k : ℝ) ^ (1 / 36 : ℝ)
  have hv_ge : (100 : ℝ) ≤ v := by
    have hk72 : (10 : ℝ) ^ 72 ≤ (k : ℝ) := by exact_mod_cast hk
    have h100 : (100 : ℝ) = ((10 : ℝ) ^ 72) ^ (1 / 36 : ℝ) := by
      have : (10 : ℝ) ^ 72 = (100 : ℝ) ^ (36 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast (100 : ℝ) 36, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact h100 ▸ Real.rpow_le_rpow (by positivity) hk72 (by positivity)
  have hv_pos : 0 < v := by linarith
  have hv36 : v ^ (36 : ℕ) = (k : ℝ) := by
    rw [← Real.rpow_natCast v 36, ← Real.rpow_mul hk_pos.le]; norm_num
  have hlog_ub : Real.log (k : ℝ) ≤ v ^ 2 := by
    have hlog_eq : Real.log (k : ℝ) = 36 * Real.log v := by
      rw [← hv36, Real.log_pow]; push_cast; rfl
    have hlog_v : Real.log v ≤ v - 1 := Real.log_le_sub_one_of_pos hv_pos
    have h36v : 36 * (v - 1) ≤ v ^ 2 := by nlinarith
    linarith
  have hlog_sq : (Real.log (k : ℝ)) ^ 2 ≤ (k : ℝ) ^ (1 / 9 : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk_ge1
    have hv4 : (v ^ 2) ^ 2 = (k : ℝ) ^ (1 / 9 : ℝ) := by
      have hv4' : (v ^ 2) ^ 2 = v ^ (4 : ℕ) := by ring
      rw [hv4', ← Real.rpow_natCast v 4, ← Real.rpow_mul hk_pos.le]
      congr 1; norm_num
    exact (pow_le_pow_left₀ hlog_nn hlog_ub 2).trans_eq hv4
  have hadd : (k : ℝ) ^ (4 / 3 : ℝ) * (k : ℝ) ^ (1 / 9 : ℝ) = (k : ℝ) ^ (13 / 9 : ℝ) := by
    rw [← Real.rpow_add hk_pos]; congr 1; norm_num
  exact (mul_le_mul_of_nonneg_left hlog_sq (by positivity)).trans_eq hadd

end Papers.arxiv_2105_03706
