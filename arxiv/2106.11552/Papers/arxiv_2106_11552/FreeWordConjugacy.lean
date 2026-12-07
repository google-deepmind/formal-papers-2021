module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Darbinyan, Rostislav Grigorchuk, Asif
   Shaikh, "Finitely generated subgroups of free groups as formal languages and their cogrowth",
   arXiv:2106.11552 (v2), https://arxiv.org/abs/2106.11552, DOI:
   https://doi.org/10.46298/jgcc.2021.13.2.7617. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

import Papers.arxiv_2106_11552.CoreAndStallings
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Free Word Conjugacy and Reduction Splitting

Auxiliary free-group word combinatorics extracted from Darbinyan, Grigorchuk, and Shaikh,
*Finitely generated subgroups of free groups as formal languages and their cogrowth*
(`arXiv:2106.11552v2`):

- **Reduction splitting**: `exists_split_reduce_append`.
- **Periodic suffix commutation**: `commute_of_periodic_suffix`, `getLast?_flatten_replicate`,
  `head?_flatten_replicate`.
- **Conjugation endpoint stability**: `conj_word_head_last_of_not_commute`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_11552

section FreeWordConjugacy

variable {α : Type*}

/-- Canonical cancellation decomposition for the free reduction of two reduced words. -/
theorem exists_split_reduce_append [DecidableEq α] :
    ∀ {x y : List (α × Bool)}, FreeGroup.IsReduced x → FreeGroup.IsReduced y →
      ∃ p r q : List (α × Bool),
        x = p ++ r ∧ y = FreeGroup.invRev r ++ q ∧
        FreeGroup.IsReduced (p ++ q) ∧ FreeGroup.reduce (x ++ y) = p ++ q := by
  intro x
  induction x using List.reverseRecOn with
  | nil =>
    intro y _ hy
    exact ⟨[], [], y, rfl, by simp [FreeGroup.invRev], hy, hy.reduce_eq⟩
  | append_singleton x' c ih =>
    intro y hx hy
    have hx' : FreeGroup.IsReduced x' := hx.infix ⟨[], [c], by simp⟩
    cases y with
    | nil =>
      exact ⟨x' ++ [c], [], [], by simp, by simp [FreeGroup.invRev],
        by simpa using hx, by simpa using hx.reduce_eq⟩
    | cons d y' =>
      have hy' : FreeGroup.IsReduced y' := hy.infix ⟨[d], [], by simp⟩
      by_cases hinv : d = (c.1, !c.2)
      · subst hinv
        obtain ⟨p, r, q, hx_eq, hy_eq, hpq_red, hpq_eq⟩ := ih hx' hy'
        refine ⟨p, r ++ [c], q, ?_, ?_, hpq_red, ?_⟩
        · rw [hx_eq, List.append_assoc]
        · rw [FreeGroup.invRev_append, List.append_assoc, ← hy_eq]
          simp [FreeGroup.invRev]
        · have hmk : FreeGroup.mk ((x' ++ [c]) ++ ((c.1, !c.2) :: y')) =
              FreeGroup.mk (p ++ q) := by
            have h1 : FreeGroup.mk ([c] ++ [(c.1, !c.2)]) = (1 : FreeGroup α) := by
              rw [← FreeGroup.mul_mk, ← FreeGroup.inv_mk_singleton, mul_inv_cancel]
            have h2 : FreeGroup.mk ((x' ++ [c]) ++ ((c.1, !c.2) :: y')) =
                FreeGroup.mk (x' ++ y') := by
              have hlist : (x' ++ [c]) ++ ((c.1, !c.2) :: y') =
                  x' ++ ([c] ++ [(c.1, !c.2)]) ++ y' := by simp [List.append_assoc]
              rw [hlist, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, h1, mul_one, FreeGroup.mul_mk]
            rw [h2, ← FreeGroup.reduce.self (L := x' ++ y'), hpq_eq]
          rw [← FreeGroup.toWord_mk, hmk, FreeGroup.toWord_mk, hpq_red.reduce_eq]
      · have hxy : FreeGroup.IsReduced ((x' ++ [c]) ++ (d :: y')) :=
          isReduced_append_of_getLast?_ne hx hy (by simp [hinv])
        exact ⟨x' ++ [c], [], d :: y', by simp, by simp [FreeGroup.invRev], hxy, hxy.reduce_eq⟩

private theorem getElem_flatten_replicate {β : Type*} (u : List β) (hu : 0 < u.length) :
    ∀ (n k : ℕ) (hk : k < (List.replicate n u).flatten.length),
      (List.replicate n u).flatten[k]'hk = u[k % u.length]'(Nat.mod_lt k hu)
  | 0, k, hk => by simp at hk
  | n + 1, k, hk => by
    simp only [List.replicate_succ, List.flatten_cons] at hk ⊢
    by_cases hlt : k < u.length
    · rw [List.getElem_append_left hlt]
      congr 1; exact (Nat.mod_eq_of_lt hlt).symm
    · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      have hk' : k - u.length < (List.replicate n u).flatten.length := by
        rw [List.length_append] at hk; omega
      rw [getElem_flatten_replicate u hu n (k - u.length) hk']
      congr 1
      have hge : u.length ≤ k := Nat.le_of_not_lt hlt
      calc (k - u.length) % u.length
          = ((k - u.length) + u.length) % u.length := (Nat.add_mod_right _ _).symm
        _ = k % u.length := by rw [Nat.sub_add_cancel hge]

/-- If a suffix `s` of length `d ≥ 1` of `U = u^n` induces a period-`d` shift on an interval of
length `u.length` inside `U`, then `s` commutes with `u` as words (`s ++ u = u ++ s`). -/
theorem commute_of_periodic_suffix {β : Type*} {u s : List β} {n a₀ : ℕ}
    (hu : 0 < u.length) (hs_pos : 0 < s.length)
    (hs_suf : s <:+ (List.replicate n u).flatten)
    (hbound : a₀ + s.length + u.length ≤ (List.replicate n u).flatten.length)
    (hper : ∀ j (hj : j < u.length),
      (List.replicate n u).flatten[a₀ + j + s.length]'(by omega) =
        (List.replicate n u).flatten[a₀ + j]'(by omega)) :
    s ++ u = u ++ s := by
  set U := (List.replicate n u).flatten
  set L := u.length
  set d := s.length
  have hU_len : U.length = n * L := by
    simp [U, L, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
  have hmod : ∀ m (hm : m < L),
      u[(m + d) % L]'(Nat.mod_lt _ hu) = u[m]'hm := by
    intro m hm
    let j := (m + L - a₀ % L) % L
    have hj : j < L := Nat.mod_lt _ hu
    have h1 := hper j hj
    rw [getElem_flatten_replicate u hu n (a₀ + j + d) (by omega),
      getElem_flatten_replicate u hu n (a₀ + j) (by omega)] at h1
    have hmod_aj : (a₀ + j) % L = m := by
      have ha_lt : a₀ % L < L := Nat.mod_lt a₀ hu
      dsimp only [j]
      rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
      have hsum : a₀ % L + (m + L - a₀ % L) = m + L := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
    have hmod_ajd : (a₀ + j + d) % L = (m + d) % L := by
      calc (a₀ + j + d) % L
          = ((a₀ + j) % L + d % L) % L := Nat.add_mod _ _ _
        _ = (m % L + d % L) % L := by rw [hmod_aj, Nat.mod_eq_of_lt hm]
        _ = (m + d) % L := (Nat.add_mod m d L).symm
    have h1' : u[(a₀ + j + d) % L]'(Nat.mod_lt _ hu) = u[(a₀ + j) % L]'(Nat.mod_lt _ hu) := h1
    simpa only [hmod_aj, hmod_ajd] using h1'
  obtain ⟨pref, hpref⟩ := hs_suf
  have hpref_len : pref.length + d = U.length := by
    have := congrArg List.length hpref; simpa [d] using this
  have hs_elem : ∀ t (ht : t < d), s[t]'ht = u[t % L]'(Nat.mod_lt _ hu) := by
    intro t ht
    have hidx : pref.length + t < U.length := by omega
    have hU_t : U[pref.length + t]'hidx = s[t]'ht := by
      have h1 : (pref ++ s)[pref.length + t]'(by rw [hpref]; exact hidx) = s[t]'ht := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp
      simpa [hpref] using h1
    rw [← hU_t, getElem_flatten_replicate u hu n (pref.length + t) hidx]
    have hshift : ((pref.length + t) % L + d) % L = t % L := by
      calc ((pref.length + t) % L + d) % L
          = (pref.length + t + d) % L := by rw [Nat.mod_add_mod]
        _ = (U.length + t) % L := by congr 1; omega
        _ = (t + n * L) % L := by rw [hU_len, Nat.add_comm]
        _ = t % L := Nat.add_mul_mod_self_right t n L
    have hm := hmod ((pref.length + t) % L) (Nat.mod_lt _ hu)
    simpa only [hshift] using hm.symm
  refine List.ext_getElem (by simp [Nat.add_comm]) fun k hk1 hk2 ↦ ?_
  have hk : k < d + L := by simpa [L, d] using hk1
  have hlhs : (s ++ u)[k]'hk1 = u[k % L]'(Nat.mod_lt _ hu) := by
    by_cases hkd : k < d
    · rw [List.getElem_append_left hkd, hs_elem k hkd]
    · rw [List.getElem_append_right (Nat.le_of_not_lt hkd)]
      have hkd' : k - d < L := by omega
      have h1 := hmod (k - d) hkd'
      have h2 : (k - d + d) % L = k % L := by rw [Nat.sub_add_cancel (Nat.le_of_not_lt hkd)]
      simpa only [h2] using h1.symm
  have hrhs : (u ++ s)[k]'hk2 = u[k % L]'(Nat.mod_lt _ hu) := by
    by_cases hkL : k < L
    · rw [List.getElem_append_left hkL]
      congr 1; exact (Nat.mod_eq_of_lt hkL).symm
    · rw [List.getElem_append_right (Nat.le_of_not_lt hkL), hs_elem (k - L) (by omega)]
      congr 1
      calc (k - L) % L = (k - L + L) % L := (Nat.add_mod_right _ _).symm
        _ = k % L := by rw [Nat.sub_add_cancel (Nat.le_of_not_lt hkL)]
  exact hlhs.trans hrhs.symm

/-- The last element of `n` concatenated copies of `u` agrees with `u.getLast?` for `n ≠ 0`. -/
theorem getLast?_flatten_replicate {β : Type*} {u : List β} {n : ℕ}
    (hn : n ≠ 0) : (List.replicate n u).flatten.getLast? = u.getLast? := by
  induction n with
  | zero => exact absurd rfl hn
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [List.replicate_succ, List.flatten_cons]
      by_cases hu : u = []
      · subst hu; simp
      · have hne : (List.replicate (k + 1) u).flatten ≠ [] := by
          simp [List.replicate_succ, hu]
        rw [List.getLast?_append_of_ne_nil _ hne]
        exact ih (Nat.succ_ne_zero k)

/-- The first element of `n` concatenated copies of `u` agrees with `u.head?` for `n ≠ 0`. -/
theorem head?_flatten_replicate {β : Type*} {u : List β} {n : ℕ}
    (hn : n ≠ 0) : (List.replicate n u).flatten.head? = u.head? := by
  cases n with
  | zero => exact absurd rfl hn
  | succ m =>
    rw [List.replicate_succ, List.flatten_cons]
    cases u with
    | nil => simp
    | cons _ _ => rfl

/-- If `u` is a nonempty cyclically reduced element ending in `b` and `¬ Commute u v`, then
`u ^ (-n) * v * u ^ n` (for `n = v.toWord.length + 2`) has reduced word starting with `b⁻¹`
and ending with `b`. -/
theorem conj_word_head_last_of_not_commute [DecidableEq α]
    {u v : FreeGroup α} {b : α × Bool}
    (hcr : FreeGroup.IsCyclicallyReduced u.toWord) (hlast : u.toWord.getLast? = some b)
    (hnc : ¬ Commute u v) :
    let n : ℕ := v.toWord.length + 2
    let w : List (α × Bool) := (u ^ (-(n : ℤ)) * v * u ^ (n : ℤ)).toWord
    w.head? = some (b.1, !b.2) ∧ w.getLast? = some b := by
  intro n w
  have hu_ne : u.toWord ≠ [] := by intro h; simp [h] at hlast
  have hu_len : 0 < u.toWord.length := List.length_pos_of_ne_nil hu_ne
  set L := u.toWord.length
  set U := (List.replicate n u.toWord).flatten
  have hU_red : FreeGroup.IsReduced U := (hcr.flatten_replicate n).isReduced
  have hU_eq : (u ^ n).toWord = U := by
    rw [FreeGroup.toWord_pow, hU_red.reduce_eq]
  have hU_mk : FreeGroup.mk U = u ^ n := by rw [← hU_eq, FreeGroup.mk_toWord]
  have hU_len : U.length = n * L := by
    simp [U, L, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
  have hU_last : U.getLast? = some b := (getLast?_flatten_replicate (by omega)).trans hlast
  have hinvU_head : (FreeGroup.invRev U).head? = some (b.1, !b.2) := by
    have hU_ne : U ≠ [] := by intro h; simp [h] at hU_last
    rw [← List.dropLast_append_getLast hU_ne, FreeGroup.invRev_append]
    have hget : U.getLast hU_ne = b := by
      have := List.getLast?_eq_some_getLast hU_ne
      exact Option.some.inj (this.symm.trans hU_last)
    simp [FreeGroup.invRev, hget]
  obtain ⟨p₁, r₁, q₁, hv_eq, hU_split, hpq1_red, hpq1_red_eq⟩ :=
    exists_split_reduce_append FreeGroup.isReduced_toWord hU_red
  have hv_len : p₁.length + r₁.length = v.toWord.length := by
    have := congrArg List.length hv_eq; simpa using this.symm
  have hq1_len : r₁.length + q₁.length = U.length := by
    have := congrArg List.length hU_split; simpa [FreeGroup.invRev] using this.symm
  have hU_ge : v.toWord.length + 2 * L ≤ U.length := by
    rw [hU_len]
    have h1 : v.toWord.length ≤ v.toWord.length * L := by
      simpa using Nat.mul_le_mul_left v.toWord.length hu_len
    calc v.toWord.length + 2 * L
        ≤ v.toWord.length * L + 2 * L := Nat.add_le_add_right h1 _
      _ = (v.toWord.length + 2) * L := (Nat.add_mul _ _ _).symm
  have hq1_ne : q₁ ≠ [] := by
    intro h0; simp [h0] at hq1_len; omega
  have hpq1_last : (p₁ ++ q₁).getLast? = some b := by
    rw [List.getLast?_append_of_ne_nil _ hq1_ne, ← hU_last, hU_split,
      List.getLast?_append_of_ne_nil _ hq1_ne]
  obtain ⟨p₂, r₂, q₂, hinvU_split, hpq1_split, hpq2_red, hpq2_red_eq⟩ :=
    exists_split_reduce_append hU_red.invRev hpq1_red
  have hg_mk : u ^ (-(n : ℤ)) * v * u ^ (n : ℤ) = FreeGroup.mk (p₂ ++ q₂) := by
    have h1 : FreeGroup.mk (p₁ ++ q₁) = v * u ^ n := by
      rw [← hpq1_red_eq, FreeGroup.reduce.self, ← FreeGroup.mul_mk, FreeGroup.mk_toWord, hU_mk]
    have h2 : FreeGroup.mk (p₂ ++ q₂) =
        FreeGroup.mk (FreeGroup.invRev U) * FreeGroup.mk (p₁ ++ q₁) := by
      rw [← hpq2_red_eq, FreeGroup.reduce.self, ← FreeGroup.mul_mk]
    rw [h2, ← FreeGroup.inv_mk, hU_mk, h1, zpow_neg, zpow_natCast, mul_assoc]
  have hw_eq : w = p₂ ++ q₂ := by
    change (u ^ (-(n : ℤ)) * v * u ^ (n : ℤ)).toWord = p₂ ++ q₂
    rw [hg_mk, FreeGroup.toWord_mk, hpq2_red.reduce_eq]
  have hne_g : u ^ (-(n : ℤ)) * v * u ^ (n : ℤ) ≠ 1 := by
    intro h1
    apply hnc
    have hv1 : v = 1 := by
      have h2 := congrArg (fun x ↦ u ^ (n : ℤ) * x * u ^ (-(n : ℤ))) h1
      simpa [mul_assoc] using h2
    rw [hv1]; exact Commute.one_right u
  have hpq2_ne : p₂ ++ q₂ ≠ [] := by
    intro h0; rw [h0] at hw_eq; exact hne_g (FreeGroup.toWord_eq_nil_iff.mp hw_eq)
  have hp2_ne : p₂ ≠ [] := by
    intro hp2
    subst hp2
    rw [List.nil_append] at hinvU_split hpq2_ne
    have hr2_inv : FreeGroup.invRev r₂ = U := by rw [← hinvU_split, FreeGroup.invRev_invRev]
    rw [hr2_inv] at hpq1_split
    have hq2_pos : 0 < q₂.length := List.length_pos_of_ne_nil hpq2_ne
    have hlen_eq : p₁.length + q₁.length = U.length + q₂.length := by
      have := congrArg List.length hpq1_split; simpa using this
    have hd_eq : q₂.length = p₁.length - r₁.length := by omega
    have hq2_suf : q₂ <:+ U := by
      have hdrop : (p₁ ++ q₁).drop (p₁.length + q₁.length - q₂.length) = q₂ := by
        rw [hpq1_split]
        have hlen' : U.length + q₂.length - q₂.length = U.length := by omega
        have hlen_p : p₁.length + q₁.length = U.length + q₂.length := hlen_eq
        rw [hlen_p, hlen', List.drop_left]
      have hq2_le : q₂.length ≤ q₁.length := by omega
      have hq1_drop : (p₁ ++ q₁).drop (p₁.length + q₁.length - q₂.length) =
          q₁.drop (q₁.length - q₂.length) := by
        have hidx : p₁.length + q₁.length - q₂.length =
            p₁.length + (q₁.length - q₂.length) := by omega
        rw [hidx, List.drop_length_add_append]
      have hU_drop : U.drop (U.length - q₂.length) = q₁.drop (q₁.length - q₂.length) := by
        have hidx : U.length - q₂.length =
            (FreeGroup.invRev r₁).length + (q₁.length - q₂.length) := by
          simp [FreeGroup.invRev]; omega
        rw [hidx, hU_split, List.drop_length_add_append]
      rw [← hdrop, hq1_drop, ← hU_drop]
      exact List.drop_suffix _ _
    have hper : ∀ j (hj : j < L),
        U[r₁.length + j + q₂.length]'(by omega) = U[r₁.length + j]'(by omega) := by
      intro j hj
      have h1 : (U ++ q₂)[r₁.length + j + q₂.length]'(by simp; omega) =
          U[r₁.length + j + q₂.length]'(by omega) :=
        List.getElem_append_left (by omega)
      have h2 : (p₁ ++ q₁)[r₁.length + j + q₂.length]'(by simp; omega) =
          q₁[j]'(by omega) := by
        rw [List.getElem_append_right (by omega)]
        congr 1; omega
      have h3 : (FreeGroup.invRev r₁ ++ q₁)[r₁.length + j]'(by simp [FreeGroup.invRev]; omega) =
          q₁[j]'(by omega) := by
        rw [List.getElem_append_right (by simp [FreeGroup.invRev])]
        congr 1; simp [FreeGroup.invRev]
      calc U[r₁.length + j + q₂.length]'(by omega)
          = (U ++ q₂)[r₁.length + j + q₂.length]'(by simp; omega) := h1.symm
        _ = (p₁ ++ q₁)[r₁.length + j + q₂.length]'(by simp; omega) := by simp [hpq1_split]
        _ = q₁[j]'(by omega) := h2
        _ = (FreeGroup.invRev r₁ ++ q₁)[r₁.length + j]'(by
              simp [FreeGroup.invRev]; omega) := h3.symm
        _ = U[r₁.length + j]'(by omega) := by simp [hU_split]
    have hbound : r₁.length + q₂.length + L ≤ U.length := by omega
    have hcomm_list : q₂ ++ u.toWord = u.toWord ++ q₂ :=
      commute_of_periodic_suffix hu_len hq2_pos hq2_suf hbound hper
    have hcomm_g : Commute (FreeGroup.mk q₂) u := by
      change FreeGroup.mk q₂ * u = u * FreeGroup.mk q₂
      rw [← FreeGroup.mk_toWord (x := u), FreeGroup.mul_mk, FreeGroup.mul_mk, hcomm_list]
    rw [List.nil_append] at hg_mk
    rw [← hg_mk] at hcomm_g
    apply hnc
    have hmul := congrArg (fun x ↦ u ^ (n : ℤ) * x * u ^ (-(n : ℤ))) hcomm_g.eq
    have hl : u ^ (n : ℤ) * (u ^ (-(n : ℤ)) * v * u ^ (n : ℤ) * u) * u ^ (-(n : ℤ)) = v * u := by
      calc u ^ (n : ℤ) * (u ^ (-(n : ℤ)) * v * u ^ (n : ℤ) * u) * u ^ (-(n : ℤ))
          = (u ^ (n : ℤ) * u ^ (-(n : ℤ))) * v * (u ^ (n : ℤ) * u * u ^ (-(n : ℤ))) := by
            simp only [mul_assoc]
        _ = v * (u ^ (n : ℤ) * u * u ^ (-(n : ℤ))) := by simp
        _ = v * (u * (u ^ (n : ℤ) * u ^ (-(n : ℤ)))) := by
            congr 1; rw [← zpow_add_one, add_comm (n : ℤ) 1, zpow_one_add, mul_assoc]
        _ = v * u := by simp
    have hr : u ^ (n : ℤ) * (u * (u ^ (-(n : ℤ)) * v * u ^ (n : ℤ))) * u ^ (-(n : ℤ)) = u * v := by
      calc u ^ (n : ℤ) * (u * (u ^ (-(n : ℤ)) * v * u ^ (n : ℤ))) * u ^ (-(n : ℤ))
          = (u ^ (n : ℤ) * u * u ^ (-(n : ℤ))) * v * (u ^ (n : ℤ) * u ^ (-(n : ℤ))) := by
            simp only [mul_assoc]
        _ = (u ^ (n : ℤ) * u * u ^ (-(n : ℤ))) * v := by simp
        _ = (u * (u ^ (n : ℤ) * u ^ (-(n : ℤ)))) * v := by
            congr 1; rw [← zpow_add_one, add_comm (n : ℤ) 1, zpow_one_add, mul_assoc]
        _ = u * v := by simp
    rw [hl, hr] at hmul
    exact hmul.symm
  have hq2_ne : q₂ ≠ [] := by
    intro hq2
    subst hq2
    rw [List.append_nil] at hpq1_split hpq2_ne
    have hU_eq2 : U = (p₁ ++ q₁) ++ FreeGroup.invRev p₂ := by
      calc U = FreeGroup.invRev (FreeGroup.invRev U) := FreeGroup.invRev_invRev.symm
        _ = FreeGroup.invRev (p₂ ++ r₂) := by rw [hinvU_split]
        _ = FreeGroup.invRev r₂ ++ FreeGroup.invRev p₂ := FreeGroup.invRev_append
        _ = (p₁ ++ q₁) ++ FreeGroup.invRev p₂ := by rw [hpq1_split]
    set s := FreeGroup.invRev p₂
    have hs_pos : 0 < s.length := by
      simp [s, FreeGroup.invRev, List.length_pos_of_ne_nil hpq2_ne]
    have hlen_eq : p₁.length + q₁.length + s.length = U.length := by
      have := congrArg List.length hU_eq2; simpa [s, Nat.add_assoc] using this.symm
    have hd_eq : s.length = r₁.length - p₁.length := by omega
    have hs_suf : s <:+ U := ⟨p₁ ++ q₁, hU_eq2.symm⟩
    have hper : ∀ j (hj : j < L),
        U[p₁.length + j + s.length]'(by omega) = U[p₁.length + j]'(by omega) := by
      intro j hj
      have h1 : (FreeGroup.invRev r₁ ++ q₁)[p₁.length + j + s.length]'(by
          simp [FreeGroup.invRev]; omega) = q₁[j]'(by omega) := by
        rw [List.getElem_append_right (by simp [FreeGroup.invRev]; omega)]
        congr 1; simp [FreeGroup.invRev]; omega
      have h2 : ((p₁ ++ q₁) ++ s)[p₁.length + j]'(by simp; omega) = q₁[j]'(by omega) := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        congr 1; omega
      calc U[p₁.length + j + s.length]'(by omega)
          = (FreeGroup.invRev r₁ ++ q₁)[p₁.length + j + s.length]'(by
              simp [FreeGroup.invRev]; omega) := by simp [hU_split]
        _ = q₁[j]'(by omega) := h1
        _ = ((p₁ ++ q₁) ++ s)[p₁.length + j]'(by simp; omega) := h2.symm
        _ = U[p₁.length + j]'(by omega) := by simp [hU_eq2]
    have hbound : p₁.length + s.length + L ≤ U.length := by omega
    have hcomm_list : s ++ u.toWord = u.toWord ++ s :=
      commute_of_periodic_suffix hu_len hs_pos hs_suf hbound hper
    have hcomm_s : Commute (FreeGroup.mk s) u := by
      change FreeGroup.mk s * u = u * FreeGroup.mk s
      rw [← FreeGroup.mk_toWord (x := u), FreeGroup.mul_mk, FreeGroup.mul_mk, hcomm_list]
    rw [List.append_nil] at hg_mk
    have hs_mk : FreeGroup.mk s = (u ^ (-(n : ℤ)) * v * u ^ (n : ℤ))⁻¹ := by
      simp only [s, ← FreeGroup.inv_mk, hg_mk]
    rw [hs_mk] at hcomm_s
    have hcomm_g : Commute (u ^ (-(n : ℤ)) * v * u ^ (n : ℤ)) u := by
      simpa using hcomm_s.inv_left
    apply hnc
    have hmul := congrArg (fun x ↦ u ^ (n : ℤ) * x * u ^ (-(n : ℤ))) hcomm_g.eq
    have hl : u ^ (n : ℤ) * (u ^ (-(n : ℤ)) * v * u ^ (n : ℤ) * u) * u ^ (-(n : ℤ)) = v * u := by
      calc u ^ (n : ℤ) * (u ^ (-(n : ℤ)) * v * u ^ (n : ℤ) * u) * u ^ (-(n : ℤ))
          = (u ^ (n : ℤ) * u ^ (-(n : ℤ))) * v * (u ^ (n : ℤ) * u * u ^ (-(n : ℤ))) := by
            simp only [mul_assoc]
        _ = v * (u ^ (n : ℤ) * u * u ^ (-(n : ℤ))) := by simp
        _ = v * (u * (u ^ (n : ℤ) * u ^ (-(n : ℤ)))) := by
            congr 1; rw [← zpow_add_one, add_comm (n : ℤ) 1, zpow_one_add, mul_assoc]
        _ = v * u := by simp
    have hr : u ^ (n : ℤ) * (u * (u ^ (-(n : ℤ)) * v * u ^ (n : ℤ))) * u ^ (-(n : ℤ)) = u * v := by
      calc u ^ (n : ℤ) * (u * (u ^ (-(n : ℤ)) * v * u ^ (n : ℤ))) * u ^ (-(n : ℤ))
          = (u ^ (n : ℤ) * u * u ^ (-(n : ℤ))) * v * (u ^ (n : ℤ) * u ^ (-(n : ℤ))) := by
            simp only [mul_assoc]
        _ = (u ^ (n : ℤ) * u * u ^ (-(n : ℤ))) * v := by simp
        _ = (u * (u ^ (n : ℤ) * u ^ (-(n : ℤ)))) * v := by
            congr 1; rw [← zpow_add_one, add_comm (n : ℤ) 1, zpow_one_add, mul_assoc]
        _ = u * v := by simp
    rw [hl, hr] at hmul
    exact hmul.symm
  rw [hw_eq]
  constructor
  · rw [List.head?_append_of_ne_nil _ hp2_ne, ← hinvU_head, hinvU_split,
      List.head?_append_of_ne_nil _ hp2_ne]
  · rw [List.getLast?_append_of_ne_nil _ hq2_ne, ← hpq1_last, hpq1_split,
      List.getLast?_append_of_ne_nil _ hq2_ne]

end FreeWordConjugacy

end Papers.arxiv_2106_11552
