module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Kurdachenko, Aleksandr A. Pypka,
   Igor Ya. Subbotin, "On the automorphism groups of some Leibniz algebras", arXiv:2108.06794,
   https://arxiv.org/abs/2108.06794. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06794.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Adapted Basis and Bracket Relations in Type (III)

This module constructs the unipotent triangular change of basis `d_0, …, d_{n-1}` and proves its
exact bracket relations for a finite-dimensional cyclic left Leibniz algebra `L` of type (III)
(`arXiv:2108.06794`, Introduction lines 86–126):
1. `typeIIICoeff` and `typeIIIVec`: defines `d_i` for `i < t` by adding the rescaled tail
   `∑_{r ≥ t} β_r b_{i + 1 + r - t}` to `b_i`, and sets `d_i = b_i` for `i ≥ t`.
2. Bracket formulas `typeIIIVec_zero_lie_step_lt`, `typeIIIVec_zero_lie_pred_t`,
   `typeIIIVec_zero_lie_ge_step`, and `typeIIIVec_zero_lie_last`: shows `⁅d_0, d_i⁆ = d_{i+1}`
   for `i + 1 < t`, `⁅d_0, d_{t-1}⁆ = 0`, `⁅d_0, d_j⁆ = d_{j+1}` for `t ≤ j < n - 1`, and
   `⁅d_0, d_{n-1}⁆ = ∑_{j ≥ t} α_j • d_j`.
3. `typeIIITransEquiv` and `typeIIIBasis`: proves the transition operator is unipotent, hence
   invertible, yielding the adapted basis `typeIIIBasis b α t : Module.Basis (Fin n) F L`.

## Main declarations

- `Papers.arxiv_2108_06794.typeIIICoeff`: rescaled tail coefficients `β_r` in type (III).
- `Papers.arxiv_2108_06794.typeIIIVec`: adapted basis vectors `d_0, …, d_{n-1}`.
- `Papers.arxiv_2108_06794.typeIIITransEquiv`, `Papers.arxiv_2108_06794.typeIIIBasis`:
  unipotent linear automorphism and adapted `Module.Basis (Fin n) F L`.

## Source correspondence

- `main.tex`, Introduction (lines 86–126): `typeIIICoeff`,
  `typeIIIVec`, `typeIIITransEquiv`, `typeIIIBasis`.

## Formalization Notes

- In `main.tex:95`, the formula for `d_1` prints the final term as `β_n a_{n-t+1}` (with
  1-based `t ≥ 3`). Comparing with `d_{t-1}, d_{t-2}, …` (`main.tex:88-94`) and the first row of
  the transition matrix (`main.tex:113`), the final index is `n - t + 2` (matching
  `b ⟨(i : ℕ) + 1 + r.1 - (t : ℕ), _⟩` for `i = 0`, `r = n - 1` in `typeIIIVec`).
-/

public section

namespace Papers.arxiv_2108_06794

open LeftLeibnizAlgebra

universe u v

section TypeThreeBasis

variable {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]
variable {n : ℕ}

/-- The rescaled coefficients `β_r` (`(t : ℕ) ≤ r < n`) in the type (III) change of basis:
`β_r = α_t⁻¹ * α_{r+1}` for `r + 1 < n` and `β_{n-1} = -α_t⁻¹` (Introduction, line 88). -/
@[expose] def typeIIICoeff (α : Fin n → F) (t : Fin n) (r : ℕ) : F :=
  if hr : r + 1 < n then (α t)⁻¹ * α ⟨r + 1, hr⟩ else -(α t)⁻¹

lemma typeIIICoeff_of_lt (α : Fin n → F) (t : Fin n) {r : ℕ} (hr : r + 1 < n) :
    typeIIICoeff α t r = (α t)⁻¹ * α ⟨r + 1, hr⟩ := by
  unfold typeIIICoeff
  split_ifs
  rfl

lemma typeIIICoeff_last (α : Fin n → F) (t : Fin n) (hn : 1 ≤ n) :
    typeIIICoeff α t (n - 1) = -(α t)⁻¹ := by
  unfold typeIIICoeff
  split_ifs
  · omega
  · rfl

/-- The adapted vectors `d_0, …, d_{n-1}` for a type (III) cyclic basis `(b, α)` with minimal
nonzero index `t` (Introduction, lines 88–126). -/
noncomputable def typeIIIVec (b : Module.Basis (Fin n) F L) (α : Fin n → F) (t : Fin n)
    (i : Fin n) : L :=
  if hit : (i : ℕ) < (t : ℕ) then
    b i + ∑ r ∈ (Finset.Ico (t : ℕ) n).attach,
      typeIIICoeff α t r.1 •
        b ⟨(i : ℕ) + 1 + r.1 - (t : ℕ), by
          have hr := Finset.mem_Ico.mp r.2
          omega⟩
  else b i

lemma typeIIIVec_of_ge (b : Module.Basis (Fin n) F L) (α : Fin n → F) (t : Fin n)
    {i : Fin n} (hit : (t : ℕ) ≤ (i : ℕ)) :
    typeIIIVec b α t i = b i := by
  unfold typeIIIVec
  split_ifs
  · omega
  · rfl

lemma typeIIIVec_of_lt (b : Module.Basis (Fin n) F L) (α : Fin n → F) (t : Fin n)
    {i : Fin n} (hit : (i : ℕ) < (t : ℕ)) :
    typeIIIVec b α t i =
      b i + ∑ r ∈ (Finset.Ico (t : ℕ) n).attach,
        typeIIICoeff α t r.1 •
          b ⟨(i : ℕ) + 1 + r.1 - (t : ℕ), by
            have hr := Finset.mem_Ico.mp r.2
            omega⟩ := by
  unfold typeIIIVec
  split_ifs
  rfl

/-- Every adapted vector `d_i` differs from `b_i` by an element of `[L, L]`. -/
theorem typeIIIVec_sub_mem_derivedIdeal {b : Module.Basis (Fin n) F L} {α : Fin n → F}
    (h : IsCyclicLeibnizBasis b α) (t : Fin n) (i : Fin n) :
    typeIIIVec b α t i - b i ∈ derivedIdeal F L := by
  by_cases hit : (i : ℕ) < (t : ℕ)
  · rw [typeIIIVec_of_lt b α t hit, add_sub_cancel_left, ← LeftLeibnizIdeal.mem_toSubmodule]
    refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
    have hr := Finset.mem_Ico.mp r.2
    exact IsCyclicLeibnizBasis.basis_mem_derivedIdeal h (by dsimp; omega)
  · rw [typeIIIVec_of_ge b α t (Nat.not_lt.mp hit), sub_self]
    exact zero_mem _

/-- Every adapted vector `d_i` with `0 < i` lies in `[L, L]`. -/
theorem typeIIIVec_mem_derivedIdeal {b : Module.Basis (Fin n) F L} {α : Fin n → F}
    (h : IsCyclicLeibnizBasis b α) (t : Fin n) {i : Fin n} (hi : 0 < (i : ℕ)) :
    typeIIIVec b α t i ∈ derivedIdeal F L := by
  have h1 := typeIIIVec_sub_mem_derivedIdeal (b := b) (α := α) h t i
  have h2 := IsCyclicLeibnizBasis.basis_mem_derivedIdeal h hi
  rw [← LeftLeibnizIdeal.mem_toSubmodule] at h1 h2 ⊢
  simpa using Submodule.add_mem _ h1 h2

/-- Left multiplication by `d_0` agrees with left multiplication by `b_0` on all of `L`. -/
theorem typeIIIVec_zero_lie {b : Module.Basis (Fin n) F L} {α : Fin n → F}
    (h : IsCyclicLeibnizBasis b α) (t : Fin n) (y : L) :
    ⁅typeIIIVec b α t ⟨0, h.hn⟩, y⁆ = ⁅b ⟨0, h.hn⟩, y⁆ := by
  have hsub : typeIIIVec b α t ⟨0, h.hn⟩ =
      b ⟨0, h.hn⟩ + (typeIIIVec b α t ⟨0, h.hn⟩ - b ⟨0, h.hn⟩) := (add_sub_cancel _ _).symm
  rw [hsub, LeftLeibnizRing.add_lie,
    IsCyclicLeibnizBasis.derivedIdeal_lie_eq_zero h
      (typeIIIVec_sub_mem_derivedIdeal h t ⟨0, h.hn⟩) y, add_zero]

/-- Left multiplication by `d_i` (`0 < i`) vanishes identically on `L`. -/
theorem typeIIIVec_pos_lie {b : Module.Basis (Fin n) F L} {α : Fin n → F}
    (h : IsCyclicLeibnizBasis b α) (t : Fin n) {i : Fin n} (hi : 0 < (i : ℕ)) (y : L) :
    ⁅typeIIIVec b α t i, y⁆ = 0 :=
  IsCyclicLeibnizBasis.derivedIdeal_lie_eq_zero h (typeIIIVec_mem_derivedIdeal h t hi) y

/-- For `i + 1 < t`, `⁅d_0, d_i⁆ = d_{i+1}`. -/
theorem typeIIIVec_zero_lie_step_lt {b : Module.Basis (Fin n) F L} {α : Fin n → F}
    (h : IsCyclicLeibnizBasis b α) (t : Fin n) {i : ℕ} (hi : i + 1 < (t : ℕ)) :
    ⁅typeIIIVec b α t ⟨0, h.hn⟩, typeIIIVec b α t ⟨i, lt_trans (Nat.lt_succ_self i)
      (lt_trans hi t.2)⟩⁆ =
      typeIIIVec b α t ⟨i + 1, lt_trans hi t.2⟩ := by
  have hit : i < (t : ℕ) := Nat.lt_of_succ_lt hi
  have hi_lt_n : i < n := lt_trans hit t.2
  have hi1_lt_n : i + 1 < n := lt_trans hi t.2
  rw [typeIIIVec_zero_lie h t,
    typeIIIVec_of_lt b α t (i := ⟨i, hi_lt_n⟩) hit,
    typeIIIVec_of_lt b α t (i := ⟨i + 1, hi1_lt_n⟩) hi,
    LeftLeibnizRing.lie_add, h.step i hi1_lt_n, lie_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr := Finset.mem_Ico.mp r.2
  rw [LeftLeibnizAlgebra.lie_smul, h.step (i + 1 + r.1 - (t : ℕ)) (by omega)]
  congr 1
  exact congrArg b (Fin.ext (by dsimp; omega))

/-- `⁅d_0, d_{t-1}⁆ = 0` in type (III). -/
theorem typeIIIVec_zero_lie_pred_t {b : Module.Basis (Fin n) F L} {α : Fin n → F}
    (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) (ht_ne : α t ≠ 0) :
    ⁅typeIIIVec b α t ⟨0, h.hn⟩, typeIIIVec b α t ⟨(t : ℕ) - 1, by have := t.2; omega⟩⁆ = 0 := by
  have ht_lt_n : (t : ℕ) < n := t.2
  have hpred_lt : (t : ℕ) - 1 < (t : ℕ) := by omega
  have hpred_lt_n : (t : ℕ) - 1 < n := by omega
  rw [typeIIIVec_zero_lie h t, typeIIIVec_of_lt b α t (i := ⟨(t : ℕ) - 1, hpred_lt_n⟩) hpred_lt,
    LeftLeibnizRing.lie_add, lie_finset_sum]
  have hstep_pred : ⁅b ⟨0, h.hn⟩, b ⟨(t : ℕ) - 1, hpred_lt_n⟩⁆ = b t := by
    have hs := h.step ((t : ℕ) - 1) (by omega)
    have h1 : (⟨(t : ℕ) - 1 + 1, by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
    rwa [h1] at hs
  rw [hstep_pred]
  let term : ℕ → L := fun r ↦
    if hr : r < n then ⁅b ⟨0, h.hn⟩, typeIIICoeff α t r • b ⟨r, hr⟩⁆ else 0
  have hattach_eq :
      (∑ r ∈ (Finset.Ico (t : ℕ) n).attach,
        ⁅b ⟨0, h.hn⟩, typeIIICoeff α t r.1 •
          b ⟨(t : ℕ) - 1 + 1 + r.1 - (t : ℕ), by have hr := Finset.mem_Ico.mp r.2; omega⟩⁆) =
      ∑ r ∈ Finset.Ico (t : ℕ) n, term r := by
    have hfun :
        (fun r : {x // x ∈ Finset.Ico (t : ℕ) n} ↦
          ⁅b ⟨0, h.hn⟩, typeIIICoeff α t r.1 •
            b ⟨(t : ℕ) - 1 + 1 + r.1 - (t : ℕ), by have hr := Finset.mem_Ico.mp r.2; omega⟩⁆) =
        fun r ↦ term r.1 := by
      ext r
      have hr := Finset.mem_Ico.mp r.2
      have hidx : (⟨(t : ℕ) - 1 + 1 + r.1 - (t : ℕ), by omega⟩ : Fin n) = ⟨r.1, hr.2⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
      dsimp [term]
      split_ifs
      · rfl
      · omega
    rw [hfun, Finset.sum_attach (Finset.Ico (t : ℕ) n) term]
  have hico_split : Finset.Ico (t : ℕ) n = insert (n - 1) (Finset.Ico (t : ℕ) (n - 1)) := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hsplit_sum :
      (∑ r ∈ Finset.Ico (t : ℕ) n, term r) =
      (∑ r ∈ (Finset.Ico (t : ℕ) (n - 1)).attach,
        ((α t)⁻¹ * α ⟨r.1 + 1, by have hr := Finset.mem_Ico.mp r.2; omega⟩) •
          b ⟨r.1 + 1, by have hr := Finset.mem_Ico.mp r.2; omega⟩) +
      (-(α t)⁻¹) • ∑ j : Fin n, α j • b j := by
    rw [hico_split, Finset.sum_insert (by simp), add_comm]
    congr 1
    · rw [← Finset.sum_attach (Finset.Ico (t : ℕ) (n - 1)) term]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr_ico := Finset.mem_Ico.mp r.2
      dsimp [term]
      split_ifs
      · rw [LeftLeibnizAlgebra.lie_smul, h.step r.1 (by omega), typeIIICoeff_of_lt α t (by omega)]
      · omega
    · dsimp [term]
      split_ifs
      · rw [LeftLeibnizAlgebra.lie_smul, h.last, typeIIICoeff_last α t h.hn]
      · omega
  have h_alpha_sum : (∑ j : Fin n, α j • b j) =
      α t • b t + ∑ r ∈ (Finset.Ico (t : ℕ) (n - 1)).attach,
        α ⟨r.1 + 1, by have hr := Finset.mem_Ico.mp r.2; omega⟩ •
          b ⟨r.1 + 1, by have hr := Finset.mem_Ico.mp r.2; omega⟩ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t)]
    congr 1
    symm
    refine Finset.sum_bij_ne_zero
      (fun r _ _ ↦ (⟨r.1 + 1, by have hr := Finset.mem_Ico.mp r.2; omega⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro r _ _
      have := Finset.mem_Ico.mp r.2
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hv : r.1 + 1 = (t : ℕ) := congrArg Fin.val heq
      omega
    · intro r₁ _ _ r₂ _ _ hv
      have hv' : r₁.1 + 1 = r₂.1 + 1 := congrArg Fin.val hv
      exact Subtype.ext (by omega)
    · intro j hj_mem hj
      rw [Finset.mem_erase] at hj_mem
      have hj_ge : (t : ℕ) ≤ (j : ℕ) := by
        by_contra hlt
        exact hj (by rw [h_zero j (Nat.not_le.mp hlt), zero_smul])
      have hj_gt : (t : ℕ) < (j : ℕ) := by
        have hne : (j : ℕ) ≠ (t : ℕ) := fun hv ↦ hj_mem.1 (Fin.ext hv)
        omega
      refine ⟨⟨(j : ℕ) - 1, Finset.mem_Ico.mpr ⟨by omega, by have := j.2; omega⟩⟩,
        Finset.mem_attach _ _, ?_, Fin.ext (by dsimp; omega)⟩
      have hidx : (⟨(j : ℕ) - 1 + 1, by have := j.2; omega⟩ : Fin n) = j :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
      exact hj
    · intro r _ _; rfl
  rw [hattach_eq, hsplit_sum, h_alpha_sum, neg_smul, smul_add, smul_smul,
    inv_mul_cancel₀ ht_ne, one_smul, Finset.smul_sum]
  simp_rw [smul_smul]
  abel

/-- For `t ≤ j` and `j + 1 < n`, `⁅d_0, d_j⁆ = d_{j+1}`. -/
theorem typeIIIVec_zero_lie_ge_step {b : Module.Basis (Fin n) F L} {α : Fin n → F}
    (h : IsCyclicLeibnizBasis b α) (t : Fin n) {j : ℕ} (hjt : (t : ℕ) ≤ j) (hj1 : j + 1 < n) :
    ⁅typeIIIVec b α t ⟨0, h.hn⟩, typeIIIVec b α t ⟨j, Nat.lt_of_succ_lt hj1⟩⁆ =
      typeIIIVec b α t ⟨j + 1, hj1⟩ := by
  rw [typeIIIVec_zero_lie h t,
    typeIIIVec_of_ge b α t (i := ⟨j, Nat.lt_of_succ_lt hj1⟩) hjt,
    typeIIIVec_of_ge b α t (i := ⟨j + 1, hj1⟩) (by dsimp; omega),
    h.step j hj1]

/-- Terminal bracket relation `⁅d_0, d_{n-1}⁆ = ∑_{j ≥ t} α_j • d_j` in type (III). -/
theorem typeIIIVec_zero_lie_last {b : Module.Basis (Fin n) F L} {α : Fin n → F}
    (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) :
    ⁅typeIIIVec b α t ⟨0, h.hn⟩,
        typeIIIVec b α t ⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩⁆ =
      ∑ j ∈ (Finset.Ico (t : ℕ) n).attach,
        α ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩ •
          typeIIIVec b α t ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩ := by
  have ht_lt_n : (t : ℕ) < n := t.2
  rw [typeIIIVec_zero_lie h t,
    typeIIIVec_of_ge b α t (i := ⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩) (by dsimp; omega),
    h.last]
  symm
  refine Finset.sum_bij_ne_zero
    (fun j _ _ ↦ (⟨j.1, (Finset.mem_Ico.mp j.2).2⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro j _ _; exact Finset.mem_univ _
  · intro j₁ _ _ j₂ _ _ hv
    exact Subtype.ext (congrArg Fin.val hv)
  · intro j _ hj
    have hj_ge : (t : ℕ) ≤ (j : ℕ) := by
      by_contra hlt
      exact hj (by rw [h_zero j (Nat.not_le.mp hlt), zero_smul])
    refine ⟨⟨j.1, Finset.mem_Ico.mpr ⟨hj_ge, j.2⟩⟩, Finset.mem_attach _ _, ?_, Fin.ext rfl⟩
    rw [typeIIIVec_of_ge b α t (i := ⟨j.1, j.2⟩) hj_ge]
    exact hj
  · intro j _ _
    rw [typeIIIVec_of_ge b α t (i := ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩)
      (Finset.mem_Ico.mp j.2).1]

/-! ### Construction of the Adapted Basis `typeIIIBasis` -/

/-- The `F`-linear endomorphism sending `b i` to `typeIIIVec b α t i`. -/
noncomputable def typeIIITransEnd (b : Module.Basis (Fin n) F L) (α : Fin n → F)
    (t : Fin n) : Module.End F L :=
  b.constr F (typeIIIVec b α t)

lemma typeIIITransEnd_sub_id_mem_span (b : Module.Basis (Fin n) F L) (α : Fin n → F)
    (t : Fin n) (i : Fin n) :
    ((typeIIITransEnd b α t : Module.End F L) - 1) (b i) ∈
      Submodule.span F {x : L | ∃ k : Fin n, (i : ℕ) < (k : ℕ) ∧ b k = x} := by
  rw [LinearMap.sub_apply, one_apply_eq_self]
  dsimp [typeIIITransEnd]
  rw [Module.Basis.constr_basis]
  by_cases hit : (i : ℕ) < (t : ℕ)
  · rw [typeIIIVec_of_lt b α t hit, add_sub_cancel_left]
    refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
    have hr := Finset.mem_Ico.mp r.2
    exact Submodule.subset_span ⟨⟨(i : ℕ) + 1 + r.1 - (t : ℕ), by omega⟩, by dsimp; omega, rfl⟩
  · rw [typeIIIVec_of_ge b α t (Nat.not_lt.mp hit), sub_self]
    exact Submodule.zero_mem _

lemma typeIIITransEnd_sub_id_pow_mem_span (b : Module.Basis (Fin n) F L) (α : Fin n → F)
    (t : Fin n) (m : ℕ) (i : Fin n) :
    (((typeIIITransEnd b α t : Module.End F L) - 1) ^ m) (b i) ∈
      Submodule.span F {x : L | ∃ k : Fin n, (i : ℕ) + m ≤ (k : ℕ) ∧ b k = x} := by
  induction m generalizing i with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    exact Submodule.subset_span ⟨i, by omega, rfl⟩
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have h1 := ih i
    generalize (((typeIIITransEnd b α t : Module.End F L) - 1) ^ m) (b i) = x at h1 ⊢
    induction h1 using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨k, hk, rfl⟩ := hmem
      have hstep := typeIIITransEnd_sub_id_mem_span b α t k
      refine Submodule.span_mono ?_ hstep
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨r, by omega, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
    | smul c _ _ ihx => rw [map_smul]; exact Submodule.smul_mem _ _ ihx

lemma typeIIITransEnd_sub_id_pow_n_eq_zero (b : Module.Basis (Fin n) F L) (α : Fin n → F)
    (t : Fin n) :
    ((typeIIITransEnd b α t : Module.End F L) - 1) ^ n = 0 := by
  refine b.ext fun i ↦ ?_
  rw [LinearMap.zero_apply]
  have hmem := typeIIITransEnd_sub_id_pow_mem_span b α t n i
  have hemp : {x : L | ∃ k : Fin n, (i : ℕ) + n ≤ (k : ℕ) ∧ b k = x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro k hk _
    have := k.2
    omega
  rw [hemp, Submodule.span_empty, Submodule.mem_bot] at hmem
  exact hmem

/-- The unipotent linear automorphism `L ≃ₗ[F] L` mapping `b i` to `typeIIIVec b α t i`. -/
noncomputable def typeIIITransEquiv (b : Module.Basis (Fin n) F L) (α : Fin n → F) (t : Fin n) :
    L ≃ₗ[F] L :=
  let N : Module.End F L := typeIIITransEnd b α t - 1
  let invMap : Module.End F L := ∑ m ∈ Finset.range n, (-1 : F) ^ m • N ^ m
  have hN : N ^ n = 0 := typeIIITransEnd_sub_id_pow_n_eq_zero b α t
  have hT : typeIIITransEnd b α t = 1 + N := (add_sub_cancel _ _).symm
  have hmul : (1 + N) * invMap = 1 := by
    have h1 : (1 + N) * invMap =
        (∑ m ∈ Finset.range n, (-1 : F) ^ m • N ^ m) +
          ∑ m ∈ Finset.range n, (-1 : F) ^ m • N ^ (m + 1) := by
      rw [add_mul, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Algebra.mul_smul_comm, ← pow_succ']
    have h2 : ∀ k : ℕ, (∑ m ∈ Finset.range (k + 1), (-1 : F) ^ m • N ^ m) +
          ∑ m ∈ Finset.range (k + 1), (-1 : F) ^ m • N ^ (m + 1) =
        1 + (-1 : F) ^ k • N ^ (k + 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ _ (k + 1), ← add_assoc,
          add_right_comm _ ((-1 : F) ^ (k + 1) • N ^ (k + 1)) _, ih]
        have hcancel : (-1 : F) ^ k • N ^ (k + 1) + (-1 : F) ^ (k + 1) • N ^ (k + 1) = 0 := by
          rw [← add_smul, pow_succ, mul_neg_one, add_neg_cancel, zero_smul]
        rw [add_assoc _ ((-1 : F) ^ k • N ^ (k + 1)) _, hcancel, add_zero]
    obtain ⟨k, hk⟩ :=
      Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) t.2))
    rw [h1, hk, h2 k, ← Nat.succ_eq_add_one, ← hk, hN, smul_zero, add_zero]
  have hcomm : Commute (1 + N) invMap :=
    Commute.add_left (Commute.one_left invMap)
      (Commute.sum_right (Finset.range n) (fun m ↦ (-1 : F) ^ m • N ^ m) N fun m _ ↦
        ((Commute.refl N).pow_right m).smul_right ((-1 : F) ^ m))
  LinearEquiv.ofLinearMap (typeIIITransEnd b α t) invMap
    (LinearMap.ext fun x ↦ DFunLike.congr_fun (hT ▸ hmul) x)
    (LinearMap.ext fun x ↦ DFunLike.congr_fun (hT ▸ (hcomm.symm.eq.trans hmul)) x)

/-- The adapted basis `{d_0, …, d_{n-1}}` of `L` in type (III) (Introduction, lines 88–126). -/
noncomputable def typeIIIBasis (b : Module.Basis (Fin n) F L) (α : Fin n → F) (t : Fin n) :
    Module.Basis (Fin n) F L :=
  b.map (typeIIITransEquiv b α t)

@[simp] theorem typeIIIBasis_apply (b : Module.Basis (Fin n) F L) (α : Fin n → F) (t : Fin n)
    (i : Fin n) :
    typeIIIBasis b α t i = typeIIIVec b α t i := by
  rw [typeIIIBasis, Module.Basis.map_apply]
  change (b.constr F (typeIIIVec b α t)) (b i) = typeIIIVec b α t i
  exact Module.Basis.constr_basis b F (typeIIIVec b α t) i

end TypeThreeBasis

end Papers.arxiv_2108_06794

end
