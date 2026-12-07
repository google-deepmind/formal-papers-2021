module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00792.BidetDefs

import Papers.arxiv_2112_00792.Laplace

import Mathlib.Data.List.Lex
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Row Determinantal Straightening Identity
-/
public section

namespace Papers.arxiv_2112_00792

open MvPolynomial Matrix Set.powersetCard

section Straightening

/-- Lexicographic comparison on partitions/shapes (`List.Lex (· < ·)`). -/
abbrev ShapeLt (σ τ : List ℕ) : Prop := List.Lex (· < ·) σ τ

/-- Lexicographic `≤` on shapes. -/
abbrev ShapeLe (σ τ : List ℕ) : Prop := σ = τ ∨ ShapeLt σ τ

theorem shapeLe_refl (σ : List ℕ) : ShapeLe σ σ := Or.inl rfl

theorem shapeLt_trans {a b c : List ℕ} (h1 : ShapeLt a b) (h2 : ShapeLt b c) : ShapeLt a c := by
  induction h1 generalizing c with
  | nil =>
    cases h2 with
    | rel _ => exact List.Lex.nil
    | cons _ => exact List.Lex.nil
  | rel hab =>
    cases h2 with
    | rel hbc => exact List.Lex.rel (lt_trans hab hbc)
    | cons _ => exact List.Lex.rel hab
  | cons _ ih =>
    cases h2 with
    | rel hbc => exact List.Lex.rel hbc
    | cons h2' => exact List.Lex.cons (ih h2')

theorem shapeLe_trans {a b c : List ℕ} (h1 : ShapeLe a b) (h2 : ShapeLe b c) : ShapeLe a c := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (shapeLt_trans h1 h2)

/-- If `σ` and `τ` are partitions with `σ ≤_lex τ`, then `σ.headD 0 ≤ τ.headD 0`. -/
theorem headD_le_of_shapeLe {σ τ : List ℕ} (h : ShapeLe σ τ) : σ.headD 0 ≤ τ.headD 0 := by
  rcases h with rfl | hlt
  · exact le_rfl
  · cases hlt with
    | nil => exact Nat.zero_le _
    | rel hab => exact le_of_lt hab
    | cons _ => exact le_rfl

/-- Two-row straightening identity: given strictly increasing `a` (length `p`), `c` (length `q ≤ p`)
with `c[k] < a[k]` at some `k < q`, and column lists `b` (length `p`), `d` (length `q`), the
product `rowMinor a b * rowMinor c d` is an integer linear combination of:
1. products `rowMinor a' b * rowMinor c' d` where `a'` is strictly increasing of length `p` with
   `a' <_{lex} a`, and `c'` has length `q`;
2. products `rowMinor S_rows colU * rowMinor (a.take k) colV1 * rowMinor (c.drop (k+1)) colV2`
   where `S_rows` has length `p + 1`, `a.take k` has length `k`, and `c.drop (k+1)` has length
   `q - k - 1`. -/
theorem twoRow_straightening {n m p q k : ℕ}
    (a c : List (Fin n)) (b d : List (Fin m))
    (ha_len : a.length = p) (hc_len : c.length = q)
    (hb_len : b.length = p) (hd_len : d.length = q)
    (hq_le_p : q ≤ p) (hk : k < q)
    (ha_inc : a.Pairwise (· < ·)) (hc_inc : c.Pairwise (· < ·))
    (hviol : c[k]'(by omega) < a[k]'(by omega)) :
    ∃ (L₁ : List (ℤ × List (Fin n) × List (Fin n)))
      (L₂ : List (ℤ × List (Fin n) × List (Fin m) × List (Fin n) × List (Fin m) ×
        List (Fin n) × List (Fin m))),
      (∀ t ∈ L₁, t.2.1.length = p ∧ t.2.2.length = q ∧
        t.2.1.Pairwise (· < ·) ∧ List.Lex (· < ·) t.2.1 a) ∧
      (∀ t ∈ L₂,
        t.2.1.length = p + 1 ∧ t.2.2.1.length = p + 1 ∧
        t.2.2.2.1.length = k ∧ t.2.2.2.2.1.length = k ∧
        t.2.2.2.2.2.1.length = q - k - 1 ∧ t.2.2.2.2.2.2.length = q - k - 1) ∧
      rowMinor ℤ a b * rowMinor ℤ c d =
        (L₁.map fun t => (t.1 : MvPolynomial (Fin n × Fin m) ℤ) *
          rowMinor ℤ t.2.1 b * rowMinor ℤ t.2.2 d).sum +
        (L₂.map fun t => (t.1 : MvPolynomial (Fin n × Fin m) ℤ) *
          rowMinor ℤ t.2.1 t.2.2.1 *
          rowMinor ℤ t.2.2.2.1 t.2.2.2.2.1 *
          rowMinor ℤ t.2.2.2.2.2.1 t.2.2.2.2.2.2).sum := by
  classical
  -- Helper row/column index lookup on `Fin (p + q)`.
  let rowIdx (r : Fin (p + q)) : Fin n :=
    if h : (r : ℕ) < p then a[r]'(by omega) else c[(r : ℕ) - p]'(by omega)
  let colIdx (j : Fin (p + q)) : Fin m :=
    if h : (j : ℕ) < p then b[j]'(by omega) else d[(j : ℕ) - p]'(by omega)
  -- Block matrix `M` of size `(p + q) × (p + q)` over `MvPolynomial (Fin n × Fin m) ℤ`.
  let M : Matrix (Fin (p + q)) (Fin (p + q)) (MvPolynomial (Fin n × Fin m) ℤ) :=
    Matrix.of fun r j =>
      if (j : ℕ) < p then
        if (r : ℕ) < p + k + 1 then MvPolynomial.X (rowIdx r, colIdx j) else 0
      else
        if k ≤ (r : ℕ) then MvPolynomial.X (rowIdx r, colIdx j) else 0
  -- Expansion 1: Laplace expansion along the first `p` columns vs last `q` columns.
  have hexp1 : M.det = rowMinor ℤ a b * rowMinor ℤ c d +
      ∑ s ∈ Finset.univ.erase (firstSubset p q),
        ((Equiv.Perm.sign (shufflePerm s) : ℤ) : MvPolynomial (Fin n × Fin m) ℤ) *
          (M.submatrix (embLeft s) (Fin.castAdd q)).det *
          (M.submatrix (embRight s) (Fin.natAdd p)).det := by
    rw [det_laplace_cols M, ← Finset.add_sum_erase _ _ (Finset.mem_univ (firstSubset p q))]
    congr 1
    rw [shufflePerm_firstSubset, map_one, Units.val_one, Int.cast_one, one_mul]
    have hL : (M.submatrix (embLeft (firstSubset p q)) (Fin.castAdd q)).det = rowMinor ℤ a b := by
      simp only [rowMinor_def]
      have hlen : a.length = b.length := ha_len.trans hb_len.symm
      simp only [hlen, ↓reduceDIte]
      have heq : M.submatrix (embLeft (firstSubset p q)) (Fin.castAdd q) =
          (Matrix.of fun (i j : Fin a.length) =>
            (MvPolynomial.X (a[i], b[j.cast hlen]) : MvPolynomial (Fin n × Fin m) ℤ)).submatrix
            (finCongr ha_len.symm) (finCongr ha_len.symm) := by
        refine Matrix.ext fun i j => ?_
        simp only [Matrix.submatrix_apply, Matrix.of_apply, embLeft_firstSubset,
          Fin.castAddOrderEmb_apply, M, rowIdx, colIdx, Fin.val_castAdd, finCongr_apply]
        have hi : (i : ℕ) < p := i.isLt
        have hj : (j : ℕ) < p := j.isLt
        have hi2 : (i : ℕ) < p + k + 1 := by omega
        simp [hi, hj, hi2]
      rw [heq, Matrix.det_submatrix_equiv_self (finCongr ha_len.symm)]
    have hR : (M.submatrix (embRight (firstSubset p q)) (Fin.natAdd p)).det = rowMinor ℤ c d := by
      simp only [rowMinor_def]
      have hlen : c.length = d.length := hc_len.trans hd_len.symm
      simp only [hlen, ↓reduceDIte]
      have heq : M.submatrix (embRight (firstSubset p q)) (Fin.natAdd p) =
          (Matrix.of fun (i j : Fin c.length) =>
            (MvPolynomial.X (c[i], d[j.cast hlen]) : MvPolynomial (Fin n × Fin m) ℤ)).submatrix
            (finCongr hc_len.symm) (finCongr hc_len.symm) := by
        refine Matrix.ext fun i j => ?_
        simp only [Matrix.submatrix_apply, Matrix.of_apply, embRight_firstSubset,
          Fin.natAddOrderEmb_apply, M, rowIdx, colIdx, Fin.val_natAdd, finCongr_apply]
        have hi : ¬ (p + (i : ℕ) < p) := by omega
        have hj : ¬ (p + (j : ℕ) < p) := by omega
        have hk' : k ≤ p + (i : ℕ) := by omega
        simp [hi, hj, hk']
      rw [heq, Matrix.det_submatrix_equiv_self (finCongr hc_len.symm)]
    rw [hL, hR]
  -- Analyze each off-canonical `s ∈ univ.erase (firstSubset p q)` in Expansion 1.
  have hterm1 : ∀ s ∈ Finset.univ.erase (firstSubset p q),
      ((M.submatrix (embLeft s) (Fin.castAdd q)).det *
        (M.submatrix (embRight s) (Fin.natAdd p)).det = 0) ∨
      ∃ (ε : ℤˣ) (a' c' : List (Fin n)),
        a'.length = p ∧ c'.length = q ∧ a'.Pairwise (· < ·) ∧ List.Lex (· < ·) a' a ∧
        (M.submatrix (embLeft s) (Fin.castAdd q)).det *
          (M.submatrix (embRight s) (Fin.natAdd p)).det =
          ((ε : ℤ) : MvPolynomial (Fin n × Fin m) ℤ) * rowMinor ℤ a' b * rowMinor ℤ c' d := by
    intro s hs
    have hs_ne : s ≠ firstSubset p q := (Finset.mem_erase.1 hs).1
    by_cases hbadL : ∃ i : Fin p, p + k + 1 ≤ (embLeft s i : ℕ)
    · left
      rcases hbadL with ⟨i, hi⟩
      have h0 : (M.submatrix (embLeft s) (Fin.castAdd q)).det = 0 := by
        refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
        simp only [Matrix.submatrix_apply, M, Matrix.of_apply, Fin.val_castAdd]
        have hj : (j : ℕ) < p := j.isLt
        have hi' : ¬ ((embLeft s i : ℕ) < p + k + 1) := by omega
        simp [hj, hi']
      rw [h0, zero_mul]
    · by_cases hbadR : ∃ j : Fin q, (embRight s j : ℕ) < k
      · left
        rcases hbadR with ⟨j, hj⟩
        have h0 : (M.submatrix (embRight s) (Fin.natAdd p)).det = 0 := by
          refine Matrix.det_eq_zero_of_row_eq_zero j fun l => ?_
          simp only [Matrix.submatrix_apply, M, Matrix.of_apply, Fin.val_natAdd]
          have hl : ¬ (p + (l : ℕ) < p) := by omega
          have hj' : ¬ (k ≤ (embRight s j : ℕ)) := by omega
          simp [hl, hj']
        rw [h0, mul_zero]
      · push Not at hbadL hbadR
        let aRaw : List (Fin n) := (List.finRange p).map (fun i => rowIdx (embLeft s i))
        let cRaw : List (Fin n) := (List.finRange q).map (fun j => rowIdx (embRight s j))
        have haRaw_len : aRaw.length = p := by simp [aRaw]
        have hcRaw_len : cRaw.length = q := by simp [cRaw]
        have hdetL : (M.submatrix (embLeft s) (Fin.castAdd q)).det = rowMinor ℤ aRaw b := by
          simp only [rowMinor_def]
          have hlen : aRaw.length = b.length := haRaw_len.trans hb_len.symm
          simp only [hlen, ↓reduceDIte]
          have heq : M.submatrix (embLeft s) (Fin.castAdd q) =
              (Matrix.of fun (i j : Fin aRaw.length) =>
                (MvPolynomial.X (aRaw[i], b[j.cast hlen]) :
                  MvPolynomial (Fin n × Fin m) ℤ)).submatrix
                (finCongr haRaw_len.symm) (finCongr haRaw_len.symm) := by
            refine Matrix.ext fun i j => ?_
            simp only [Matrix.submatrix_apply, Matrix.of_apply, M, colIdx, Fin.val_castAdd,
              finCongr_apply]
            have hj : (j : ℕ) < p := j.isLt
            have hi : (embLeft s i : ℕ) < p + k + 1 := hbadL i
            simp [hj, hi, aRaw]
          rw [heq, Matrix.det_submatrix_equiv_self (finCongr haRaw_len.symm)]
        have hdetR : (M.submatrix (embRight s) (Fin.natAdd p)).det = rowMinor ℤ cRaw d := by
          simp only [rowMinor_def]
          have hlen : cRaw.length = d.length := hcRaw_len.trans hd_len.symm
          simp only [hlen, ↓reduceDIte]
          have heq : M.submatrix (embRight s) (Fin.natAdd p) =
              (Matrix.of fun (i j : Fin cRaw.length) =>
                (MvPolynomial.X (cRaw[i], d[j.cast hlen]) :
                  MvPolynomial (Fin n × Fin m) ℤ)).submatrix
                (finCongr hcRaw_len.symm) (finCongr hcRaw_len.symm) := by
            refine Matrix.ext fun i j => ?_
            simp only [Matrix.submatrix_apply, Matrix.of_apply, M, colIdx, Fin.val_natAdd,
              finCongr_apply]
            have hj : ¬ (p + (j : ℕ) < p) := by omega
            have hi : k ≤ (embRight s i : ℕ) := hbadR i
            simp [hj, hi, cRaw]
          rw [heq, Matrix.det_submatrix_equiv_self (finCongr hcRaw_len.symm)]
        by_cases hnd : aRaw.Nodup
        · right
          rcases rowMinor_mergeSort_left (R := ℤ) aRaw b hnd with ⟨ε, hε⟩
          let a' := aRaw.mergeSort (· ≤ ·)
          have ha'_len : a'.length = p :=
            (List.mergeSort_perm aRaw (· ≤ ·)).length_eq.trans haRaw_len
          have ha'_inc : a'.Pairwise (· < ·) := pairwise_lt_mergeSort hnd
          -- Prove `a' <_{lex} a`:
          -- (1) Every `i < k` belongs to `s` (else in `embRight s`, contradicting `hbadR`).
          have hlt_k_mem : ∀ r : Fin (p + q), (r : ℕ) < k → r ∈ s.val := by
            intro r hr
            by_contra hnot
            rcases (mem_range_embRight s r).2 hnot with ⟨j, hj⟩
            have := hbadR j
            omega
          -- (2) Since `s ≠ firstSubset p q`, there is some `i₁ : Fin p` with `p ≤ embLeft s i₁`.
          have hex_ge_p : ∃ i₁ : Fin p, p ≤ (embLeft s i₁ : ℕ) := by
            by_contra hall
            push Not at hall
            apply hs_ne
            apply Subtype.ext
            ext x
            rw [← mem_range_embLeft, ← mem_range_embLeft, embLeft_firstSubset]
            constructor
            · rintro ⟨i, rfl⟩
              exact ⟨⟨(embLeft s i : ℕ), hall i⟩, Fin.ext rfl⟩
            · rintro ⟨j, rfl⟩
              have hcard_lt : (Finset.univ.image (fun i : Fin p =>
                  (⟨(embLeft s i : ℕ), hall i⟩ : Fin p))).card = p := by
                rw [Finset.card_image_of_injective]
                · simp
                · intro u v huv
                  exact (embLeft s).injective
                    (Fin.ext (congrArg (fun x : Fin p => (x : ℕ)) huv))
              have hfull : Finset.univ.image (fun i : Fin p =>
                  (⟨(embLeft s i : ℕ), hall i⟩ : Fin p)) = Finset.univ :=
                Finset.eq_univ_of_card _ (by simpa using hcard_lt)
              have hjmem : j ∈ Finset.univ.image (fun i : Fin p =>
                  (⟨(embLeft s i : ℕ), hall i⟩ : Fin p)) := by
                rw [hfull]; exact Finset.mem_univ j
              rcases Finset.mem_image.1 hjmem with ⟨i, _, hi⟩
              exact ⟨i, Fin.ext (congrArg (fun x : Fin p => (x : ℕ)) hi)⟩
          rcases hex_ge_p with ⟨i₁, hi₁_ge⟩
          have hi₁_lt : (embLeft s i₁ : ℕ) < p + k + 1 := hbadL i₁
          -- `a'` contains all `a[0..k-1]` and `rowIdx (embLeft s i₁) = c[embLeft s i₁ - p] < a[k]`.
          have ha_take_mem : ∀ t : ℕ, (ht : t < k) → a[t]'(by omega) ∈ a' := by
            intro t ht
            rw [(List.mergeSort_perm aRaw (· ≤ ·)).mem_iff]
            have hmem : (⟨t, by omega⟩ : Fin (p + q)) ∈ s.val :=
              hlt_k_mem ⟨t, by omega⟩ ht
            rcases (mem_range_embLeft s _).2 hmem with ⟨i, hi⟩
            rw [List.mem_map]
            refine ⟨i, List.mem_finRange i, ?_⟩
            rw [hi]
            simp [rowIdx, show t < p by omega]
          have hx_mem : rowIdx (embLeft s i₁) ∈ a' := by
            rw [(List.mergeSort_perm aRaw (· ≤ ·)).mem_iff, List.mem_map]
            exact ⟨i₁, List.mem_finRange i₁, rfl⟩
          have hx_lt : rowIdx (embLeft s i₁) < a[k]'(by omega) := by
            have hnotlt : ¬ ((embLeft s i₁ : ℕ) < p) := by omega
            simp only [rowIdx, hnotlt, ↓reduceDIte]
            have hidx_le : (embLeft s i₁ : ℕ) - p ≤ k := by omega
            rcases lt_or_eq_of_le hidx_le with hlt | hEq
            · exact lt_trans
                ((List.pairwise_iff_getElem.1 hc_inc) _ _ (by omega) (by omega) hlt) hviol
            · exact lt_of_le_of_lt (by simp [hEq]) hviol
          -- Show `a'[t] ≤ a[t]` for all `t < k`, and `a'[k] < a[k]`.
          have ha'_le : ∀ t : ℕ, (ht : t < k) → a'[t]'(by omega) ≤ a[t]'(by omega) := by
            intro t ht
            -- There are `t + 1` elements `a[0] < ... < a[t]` all in `a'`, so at least `t + 1`
            -- positions `j` have `a'[j] ≤ a[t]`, hence `a'[t] ≤ a[t]`.
            by_contra hgt
            push Not at hgt
            have hsub : (Finset.range (t + 1)).image (fun u =>
                if hu : u < a.length then a[u] else a[0]'(by omega)) ⊆
                (Finset.range t).image (fun u =>
                if hu : u < a'.length then a'[u] else a'[0]'(by omega)) := by
              intro x hx
              rcases Finset.mem_image.1 hx with ⟨u, hu, rfl⟩
              rw [Finset.mem_range] at hu
              have hu_a : u < a.length := by omega
              simp only [hu_a, ↓reduceDIte]
              have hmem_a' : a[u]'hu_a ∈ a' := ha_take_mem u (by omega)
              rcases List.mem_iff_getElem.1 hmem_a' with ⟨v, hv, hvEq⟩
              have hv_lt : v < t := by
                by_contra hv_ge
                push Not at hv_ge
                have h1 : a'[t]'(by omega) ≤ a'[v]'hv := by
                  rcases lt_or_eq_of_le hv_ge with hlt | hEq
                  · exact le_of_lt ((List.pairwise_iff_getElem.1 ha'_inc) t v (by omega) hv hlt)
                  · subst hEq; exact le_rfl
                have h2 : a[u]'hu_a ≤ a[t]'(by omega) := by
                  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hu) with hlt | hEq
                  · exact le_of_lt ((List.pairwise_iff_getElem.1 ha_inc) u t hu_a (by omega) hlt)
                  · subst hEq; exact le_rfl
                rw [hvEq] at h1
                exact not_lt_of_ge (h1.trans h2) hgt
              exact Finset.mem_image.2 ⟨v, Finset.mem_range.2 hv_lt, by simp [hv, hvEq]⟩
            have hcard1 : ((Finset.range (t + 1)).image (fun u =>
                if hu : u < a.length then a[u] else a[0]'(by omega))).card = t + 1 := by
              rw [Finset.card_image_of_injOn]
              · simp
              · intro u₁ hu₁ u₂ hu₂ hEq
                rw [Finset.mem_coe, Finset.mem_range] at hu₁ hu₂
                have h1 : u₁ < a.length := by omega
                have h2 : u₂ < a.length := by omega
                simp only [h1, h2, ↓reduceDIte] at hEq
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hlt
                · exact ne_of_lt ((List.pairwise_iff_getElem.1 ha_inc) u₁ u₂ h1 h2 hlt) hEq
                · exact ne_of_gt ((List.pairwise_iff_getElem.1 ha_inc) u₂ u₁ h2 h1 hlt) hEq
            have hcard2 := (Finset.card_le_card hsub).trans Finset.card_image_le
            rw [hcard1, Finset.card_range] at hcard2
            omega
          have ha'_k_lt : a'[k]'(by omega) < a[k]'(by omega) := by
            -- `a'` has ≥ `k + 1` elements `< a[k]`: `a[0..k-1]` plus `rowIdx (embLeft s i₁)`.
            -- `rowIdx (embLeft s i₁) ∉ a[0..k-1]` because `aRaw` is `Nodup` and `embLeft s` hits
            -- both `0..k-1` and `i₁` (with `embLeft s i₁ ≥ p > k`).
            have hx_not_in_take : ∀ t : ℕ, (ht : t < k) →
                rowIdx (embLeft s i₁) ≠ a[t]'(by omega) := by
              intro t ht hEq
              have hmem : (⟨t, by omega⟩ : Fin (p + q)) ∈ s.val :=
                hlt_k_mem ⟨t, by omega⟩ ht
              rcases (mem_range_embLeft s _).2 hmem with ⟨i₂, hi₂⟩
              have hi_ne : i₁ ≠ i₂ := by
                intro hsame
                subst hsame
                have : (embLeft s i₁ : ℕ) = t := congrArg Fin.val hi₂
                omega
              have hget_eq : aRaw[(i₁ : ℕ)]'(by simp [aRaw]) =
                  aRaw[(i₂ : ℕ)]'(by simp [aRaw]) := by
                simp only [aRaw, List.getElem_map, List.getElem_finRange]
                change rowIdx (embLeft s i₁) = rowIdx (embLeft s i₂)
                rw [hi₂, hEq]
                simp [rowIdx, show t < p by omega]
              have hinj := List.nodup_iff_injective_getElem.1 hnd
              have hEqFin := hinj
                (a₁ := ⟨(i₁ : ℕ), by simp [aRaw]⟩) (a₂ := ⟨(i₂ : ℕ), by simp [aRaw]⟩) hget_eq
              exact hi_ne (Fin.ext (congrArg (fun x : Fin aRaw.length => (x : ℕ)) hEqFin))
            by_contra hge
            push Not at hge
            -- Every element `< a[k]` in `a'` lies at index `< k`, giving `k + 1` in `Fin k`.
            let Slt : Finset (Fin n) :=
              insert (rowIdx (embLeft s i₁))
                ((Finset.range k).image
                  (fun u => if hu : u < a.length then a[u] else a[0]'(by omega)))
            have hSlt_card : Slt.card = k + 1 := by
              have hnotmem : rowIdx (embLeft s i₁) ∉
                  (Finset.range k).image
                    (fun u => if hu : u < a.length then a[u] else a[0]'(by omega)) := by
                intro hm
                rcases Finset.mem_image.1 hm with ⟨u, hu, huEq⟩
                rw [Finset.mem_range] at hu
                have hu_a : u < a.length := by omega
                simp only [hu_a, ↓reduceDIte] at huEq
                exact hx_not_in_take u hu huEq.symm
              rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn]
              · simp
              · intro u₁ hu₁ u₂ hu₂ hEq
                rw [Finset.mem_coe, Finset.mem_range] at hu₁ hu₂
                have h1 : u₁ < a.length := by omega
                have h2 : u₂ < a.length := by omega
                simp only [h1, h2, ↓reduceDIte] at hEq
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hlt
                · exact ne_of_lt ((List.pairwise_iff_getElem.1 ha_inc) u₁ u₂ h1 h2 hlt) hEq
                · exact ne_of_gt ((List.pairwise_iff_getElem.1 ha_inc) u₂ u₁ h2 h1 hlt) hEq
            have hSlt_sub : Slt ⊆ (Finset.range k).image (fun u =>
                if hu : u < a'.length then a'[u] else a'[0]'(by omega)) := by
              intro x hx
              have hx_in_a' : x ∈ a' := by
                rcases Finset.mem_insert.1 hx with rfl | hm
                · exact hx_mem
                · rcases Finset.mem_image.1 hm with ⟨u, hu, rfl⟩
                  rw [Finset.mem_range] at hu
                  have hu_a : u < a.length := by omega
                  simp only [hu_a, ↓reduceDIte]
                  exact ha_take_mem u hu
              have hx_lt_ak : x < a[k]'(by omega) := by
                rcases Finset.mem_insert.1 hx with rfl | hm
                · exact hx_lt
                · rcases Finset.mem_image.1 hm with ⟨u, hu, rfl⟩
                  rw [Finset.mem_range] at hu
                  have hu_a : u < a.length := by omega
                  simp only [hu_a, ↓reduceDIte]
                  exact (List.pairwise_iff_getElem.1 ha_inc) u k hu_a (by omega) hu
              rcases List.mem_iff_getElem.1 hx_in_a' with ⟨v, hv, hvEq⟩
              have hv_lt : v < k := by
                by_contra hv_ge
                push Not at hv_ge
                have h1 : a'[k]'(by omega) ≤ a'[v]'hv := by
                  rcases lt_or_eq_of_le hv_ge with hlt | hEq
                  · exact le_of_lt ((List.pairwise_iff_getElem.1 ha'_inc) k v (by omega) hv hlt)
                  · subst hEq; exact le_rfl
                rw [hvEq] at h1
                exact not_lt_of_ge (hge.trans h1) hx_lt_ak
              exact Finset.mem_image.2 ⟨v, Finset.mem_range.2 hv_lt, by simp [hv, hvEq]⟩
            have hle_card := (Finset.card_le_card hSlt_sub).trans Finset.card_image_le
            rw [hSlt_card, Finset.card_range] at hle_card
            omega
          -- Deduce `List.Lex (· < ·) a' a` from `a'[t] ≤ a[t]` (`t < k`) and `a'[k] < a[k]`.
          have hlex : List.Lex (· < ·) a' a := by
            have hlex_aux : ∀ (l₁ l₂ : List (Fin n)) (m : ℕ)
                (hm₁ : m < l₁.length) (hm₂ : m < l₂.length),
                (∀ t : ℕ, (ht : t < m) → l₁[t]'(by omega) ≤ l₂[t]'(by omega)) →
                l₁[m]'hm₁ < l₂[m]'hm₂ →
                List.Lex (· < ·) l₁ l₂ := by
              intro l₁
              induction l₁ with
              | nil => intro _ _ hm₁; simp at hm₁
              | cons x xs ih =>
                intro l₂ m hm₁ hm₂ hle hlt
                cases l₂ with
                | nil => simp at hm₂
                | cons y ys =>
                  cases m with
                  | zero =>
                    exact List.Lex.rel hlt
                  | succ m' =>
                    have hxy : x ≤ y := hle 0 (Nat.zero_lt_succ _)
                    rcases lt_or_eq_of_le hxy with hxy_lt | rfl
                    · exact List.Lex.rel hxy_lt
                    · exact List.Lex.cons (ih ys m' (Nat.lt_of_succ_lt_succ hm₁)
                        (Nat.lt_of_succ_lt_succ hm₂)
                        (fun t ht => hle (t + 1) (Nat.succ_lt_succ ht)) hlt)
            exact hlex_aux a' a k (by omega) (by omega) ha'_le ha'_k_lt
          refine ⟨ε, a', cRaw, ha'_len, hcRaw_len, ha'_inc, hlex, ?_⟩
          rw [hdetL, hdetR, hε, mul_assoc]
        · left
          rw [hdetL, rowMinor_eq_zero_of_not_nodup_left hnd, zero_mul]
  -- Expansion 2: permute rows so that middle `p + 1` rows (`k .. p + k`) come first, then
  -- outer `q - 1` rows (`0 .. k - 1`, then `p + k + 1 .. p + q - 1`), and apply `det_laplace_rows`.
  have hlen_sum : (p + 1) + (q - 1) = p + q := by omega
  let πRowFun : Fin ((p + 1) + (q - 1)) → Fin (p + q) := fun r =>
    if h1 : (r : ℕ) < p + 1 then ⟨k + (r : ℕ), by omega⟩
    else if h2 : (r : ℕ) < p + 1 + k then ⟨(r : ℕ) - (p + 1), by omega⟩
    else ⟨(r : ℕ), by omega⟩
  have hπRow_inj : Function.Injective πRowFun := by
    intro u v hEq
    have hu := u.isLt
    have hv := v.isLt
    apply Fin.ext
    have hval := congrArg Fin.val hEq
    dsimp only [πRowFun] at hval
    split_ifs at hval <;> dsimp only at hval <;> omega
  let πRow : Fin ((p + 1) + (q - 1)) ≃ Fin (p + q) :=
    Equiv.ofBijective πRowFun ((Fintype.bijective_iff_injective_and_card _).2
      ⟨hπRow_inj, by simp [hlen_sum]⟩)
  let M' : Matrix (Fin ((p + 1) + (q - 1))) (Fin ((p + 1) + (q - 1)))
      (MvPolynomial (Fin n × Fin m) ℤ) :=
    M.submatrix πRow (finCongr hlen_sum)
  have hdetM' : M.det = ((Equiv.Perm.sign ((finCongr hlen_sum).symm.trans πRow) : ℤ) :
      MvPolynomial (Fin n × Fin m) ℤ) * M'.det := by
    let σ : Equiv.Perm (Fin (p + q)) := (finCongr hlen_sum).symm.trans πRow
    have h1 : M' = (M.submatrix σ id).submatrix (finCongr hlen_sum) (finCongr hlen_sum) := by
      refine Matrix.ext fun i j => ?_
      simp [M', σ]
    rw [h1, Matrix.det_submatrix_equiv_self (finCongr hlen_sum), Matrix.det_permute]
    simp only [← mul_assoc]
    have hsq : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n × Fin m) ℤ) *
        ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n × Fin m) ℤ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsq, one_mul]
  let εRow : ℤˣ := Equiv.Perm.sign ((finCongr hlen_sum).symm.trans πRow)
  let midRows : List (Fin n) :=
    (List.finRange (p + 1)).map fun (i : Fin (p + 1)) =>
      rowIdx ⟨k + (i : ℕ), by have := i.isLt; omega⟩
  let topRows : List (Fin n) :=
    (List.finRange k).map fun (i : Fin k) =>
      rowIdx ⟨(i : ℕ), by have := i.isLt; omega⟩
  let botRows : List (Fin n) :=
    (List.finRange (q - k - 1)).map fun (i : Fin (q - k - 1)) =>
      rowIdx ⟨p + 1 + k + (i : ℕ), by have := i.isLt; omega⟩
  have hmid_len : midRows.length = p + 1 := by simp [midRows]
  have htop_len : topRows.length = k := by simp [topRows]
  have hbot_len : botRows.length = q - k - 1 := by simp [botRows]
  -- Analyze each term in `det_laplace_rows M'`.
  have hterm2 : ∀ s : Set.powersetCard (Fin ((p + 1) + (q - 1))) (p + 1),
      ((M'.submatrix (Fin.castAdd (q - 1)) (embLeft s)).det *
        (M'.submatrix (Fin.natAdd (p + 1)) (embRight s)).det = 0) ∨
      ∃ (colU colV1 colV2 : List (Fin m)),
        colU.length = p + 1 ∧ colV1.length = k ∧ colV2.length = q - k - 1 ∧
        (M'.submatrix (Fin.castAdd (q - 1)) (embLeft s)).det *
          (M'.submatrix (Fin.natAdd (p + 1)) (embRight s)).det =
          rowMinor ℤ midRows colU * rowMinor ℤ topRows colV1 * rowMinor ℤ botRows colV2 := by
    intro s
    -- Check whether the complement `embRight s : Fin (q - 1) ↪o Fin ((p+1)+(q-1))` has its
    -- first `k` entries `< p` and its remaining `q - 1 - k` entries `≥ p`.
    have hq_split : k + (q - k - 1) = q - 1 := by omega
    by_cases hgood : (∀ i : Fin k, (embRight s ⟨i, by omega⟩ : ℕ) < p) ∧
        (∀ j : Fin (q - k - 1), p ≤ (embRight s ⟨k + j, by omega⟩ : ℕ))
    · right
      let colU : List (Fin m) := (List.finRange (p + 1)).map fun (j : Fin (p + 1)) =>
        colIdx ((embLeft s j).cast hlen_sum)
      let colV1 : List (Fin m) := (List.finRange k).map fun (j : Fin k) =>
        colIdx ((embRight s ⟨(j : ℕ), by have := j.isLt; omega⟩).cast hlen_sum)
      let colV2 : List (Fin m) := (List.finRange (q - k - 1)).map fun (j : Fin (q - k - 1)) =>
        colIdx ((embRight s ⟨k + (j : ℕ), by have := j.isLt; omega⟩).cast hlen_sum)
      refine ⟨colU, colV1, colV2, by simp [colU], by simp [colV1], by simp [colV2], ?_⟩
      -- Middle `(p + 1) × (p + 1)` block equals `rowMinor ℤ midRows colU`.
      have hmid : (M'.submatrix (Fin.castAdd (q - 1)) (embLeft s)).det =
          rowMinor ℤ midRows colU := by
        simp only [rowMinor_def]
        have hlen : midRows.length = colU.length := by simp [midRows, colU]
        simp only [hlen, ↓reduceDIte]
        have heq : M'.submatrix (Fin.castAdd (q - 1)) (embLeft s) =
            (Matrix.of fun i j : Fin midRows.length =>
              (MvPolynomial.X (midRows[i], colU[j.cast hlen]) :
                MvPolynomial (Fin n × Fin m) ℤ)).submatrix
              (finCongr hmid_len.symm) (finCongr hmid_len.symm) := by
          refine Matrix.ext fun i j => ?_
          simp only [Matrix.submatrix_apply, Matrix.of_apply, M', M, πRow, Equiv.ofBijective_apply,
            πRowFun, Fin.val_castAdd, i.isLt, ↓reduceDIte, midRows, colU, finCongr_apply,
            Fin.val_cast]
          split_ifs with hj1 hcond1 hcond2
          · simp
          · exfalso; omega
          · simp
          · exfalso; omega
        rw [heq, Matrix.det_submatrix_equiv_self (finCongr hmid_len.symm)]
      -- Outer `(q - 1) × (q - 1)` block is block-diagonal `fromBlocks B1 0 0 B2`!
      have houter : (M'.submatrix (Fin.natAdd (p + 1)) (embRight s)).det =
          rowMinor ℤ topRows colV1 * rowMinor ℤ botRows colV2 := by
        let eOut : Fin k ⊕ Fin (q - k - 1) ≃ Fin (q - 1) :=
          finSumFinEquiv.trans (finCongr hq_split)
        rw [← Matrix.det_submatrix_equiv_self eOut]
        let B1 : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n × Fin m) ℤ) :=
          Matrix.of fun i j => MvPolynomial.X (rowIdx ⟨i, by have := i.isLt; omega⟩,
            colIdx ((embRight s ⟨j, by have := j.isLt; omega⟩).cast hlen_sum))
        let B2 : Matrix (Fin (q - k - 1)) (Fin (q - k - 1)) (MvPolynomial (Fin n × Fin m) ℤ) :=
          Matrix.of fun i j => MvPolynomial.X (rowIdx ⟨p + 1 + k + i, by have := i.isLt; omega⟩,
            colIdx ((embRight s ⟨k + j, by have := j.isLt; omega⟩).cast hlen_sum))
        have hblk : (M'.submatrix (Fin.natAdd (p + 1)) (embRight s)).submatrix eOut eOut =
            Matrix.fromBlocks B1 0 0 B2 := by
          refine Matrix.ext fun x y => ?_
          cases x with
          | inl i =>
            cases y with
            | inl j =>
              have hi := i.isLt
              have hj_lt := j.isLt
              simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, B1, Matrix.of_apply,
                M', M, πRow, Equiv.ofBijective_apply, πRowFun, eOut, Equiv.trans_apply,
                finCongr_apply, Fin.val_cast, Fin.val_natAdd, finSumFinEquiv_apply_left,
                Fin.val_castAdd]
              have h1 : ¬ ((p + 1) + (i : ℕ) < p + 1) := by omega
              have h2 : (p + 1) + (i : ℕ) < p + 1 + k := by omega
              have hcol_eq : (embRight s ((Fin.castAdd (q - k - 1) j).cast hq_split) : ℕ) =
                  (embRight s ⟨j, by omega⟩ : ℕ) :=
                congrArg (fun u => (embRight s u : ℕ)) (Fin.ext rfl)
              have hj : (embRight s ((Fin.castAdd (q - k - 1) j).cast hq_split) : ℕ) < p := by
                rw [hcol_eq]; exact hgood.1 j
              have hi_lt : (p + 1 + (i : ℕ)) - (p + 1) < p + k + 1 := by omega
              simp only [h1, h2, hj, hi_lt, ↓reduceDIte, ↓reduceIte]
              congr 1
              refine Prod.ext (congrArg rowIdx (Fin.ext (by dsimp; omega)))
                (congrArg colIdx (Fin.ext (by simpa using hcol_eq)))
            | inr j =>
              have hi := i.isLt
              have hj_lt := j.isLt
              simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
                Matrix.of_apply, M', M, πRow, Equiv.ofBijective_apply, πRowFun, eOut,
                Equiv.trans_apply, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
                finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd]
              have h1 : ¬ ((p + 1) + (i : ℕ) < p + 1) := by omega
              have h2 : (p + 1) + (i : ℕ) < p + 1 + k := by omega
              have hcol_eq : (embRight s ((Fin.natAdd k j).cast hq_split) : ℕ) =
                  (embRight s ⟨k + j, by omega⟩ : ℕ) :=
                congrArg (fun u => (embRight s u : ℕ)) (Fin.ext rfl)
              have hj : ¬ ((embRight s ((Fin.natAdd k j).cast hq_split) : ℕ) < p) := by
                rw [hcol_eq]; have := hgood.2 j; omega
              have hi_lt : ¬ (k ≤ (p + 1 + (i : ℕ)) - (p + 1)) := by omega
              simp only [h1, h2, hj, hi_lt, ↓reduceDIte, ↓reduceIte]
          | inr i =>
            cases y with
            | inl j =>
              have hi := i.isLt
              have hj_lt := j.isLt
              simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
                Matrix.of_apply, M', M, πRow, Equiv.ofBijective_apply, πRowFun, eOut,
                Equiv.trans_apply, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
                finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
              have h1 : ¬ ((p + 1) + (k + (i : ℕ)) < p + 1) := by omega
              have h2 : ¬ ((p + 1) + (k + (i : ℕ)) < p + 1 + k) := by omega
              have hcol_eq : (embRight s ((Fin.castAdd (q - k - 1) j).cast hq_split) : ℕ) =
                  (embRight s ⟨j, by omega⟩ : ℕ) :=
                congrArg (fun u => (embRight s u : ℕ)) (Fin.ext rfl)
              have hj : (embRight s ((Fin.castAdd (q - k - 1) j).cast hq_split) : ℕ) < p := by
                rw [hcol_eq]; exact hgood.1 j
              have hi_lt : ¬ ((p + 1) + (k + (i : ℕ)) < p + k + 1) := by omega
              simp only [h1, h2, hj, hi_lt, ↓reduceDIte, ↓reduceIte]
            | inr j =>
              have hi := i.isLt
              have hj_lt := j.isLt
              simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, B2, Matrix.of_apply,
                M', M, πRow, Equiv.ofBijective_apply, πRowFun, eOut, Equiv.trans_apply,
                finCongr_apply, Fin.val_cast, Fin.val_natAdd, finSumFinEquiv_apply_right]
              have h1 : ¬ ((p + 1) + (k + (i : ℕ)) < p + 1) := by omega
              have h2 : ¬ ((p + 1) + (k + (i : ℕ)) < p + 1 + k) := by omega
              have hcol_eq : (embRight s ((Fin.natAdd k j).cast hq_split) : ℕ) =
                  (embRight s ⟨k + j, by omega⟩ : ℕ) :=
                congrArg (fun u => (embRight s u : ℕ)) (Fin.ext rfl)
              have hj : ¬ ((embRight s ((Fin.natAdd k j).cast hq_split) : ℕ) < p) := by
                rw [hcol_eq]; have := hgood.2 j; omega
              have hi_ge : k ≤ (p + 1) + (k + (i : ℕ)) := by omega
              simp only [h1, h2, hj, hi_ge, ↓reduceDIte, ↓reduceIte]
              congr 1
              refine Prod.ext (congrArg rowIdx (Fin.ext (by dsimp; omega)))
                (congrArg colIdx (Fin.ext (by simpa using hcol_eq)))
        rw [hblk, Matrix.det_fromBlocks_zero₁₂]
        have hB1 : B1.det = rowMinor ℤ topRows colV1 := by
          simp only [rowMinor_def]
          have hlen : topRows.length = colV1.length := by simp [topRows, colV1]
          simp only [hlen, ↓reduceDIte]
          have heq : B1 = (Matrix.of fun i j : Fin topRows.length =>
              (MvPolynomial.X (topRows[i], colV1[j.cast hlen]) :
                MvPolynomial (Fin n × Fin m) ℤ)).submatrix
              (finCongr htop_len.symm) (finCongr htop_len.symm) := by
            refine Matrix.ext fun i j => ?_
            simp [B1, topRows, colV1]
          rw [heq, Matrix.det_submatrix_equiv_self (finCongr htop_len.symm)]
        have hB2 : B2.det = rowMinor ℤ botRows colV2 := by
          simp only [rowMinor_def]
          have hlen : botRows.length = colV2.length := by simp [botRows, colV2]
          simp only [hlen, ↓reduceDIte]
          have heq : B2 = (Matrix.of fun i j : Fin botRows.length =>
              (MvPolynomial.X (botRows[i], colV2[j.cast hlen]) :
                MvPolynomial (Fin n × Fin m) ℤ)).submatrix
              (finCongr hbot_len.symm) (finCongr hbot_len.symm) := by
            refine Matrix.ext fun i j => ?_
            simp [B2, botRows, colV2]
          rw [heq, Matrix.det_submatrix_equiv_self (finCongr hbot_len.symm)]
        rw [hB1, hB2]
      rw [hmid, houter, mul_assoc]
    · left
      -- Outer `(q - 1) × (q - 1)` matrix has determinant `0` by `det_laplace_rows` on `(k, q-k-1)`!
      have houter0 : (M'.submatrix (Fin.natAdd (p + 1)) (embRight s)).det = 0 := by
        let N : Matrix (Fin (k + (q - k - 1))) (Fin (k + (q - k - 1)))
            (MvPolynomial (Fin n × Fin m) ℤ) :=
          (M'.submatrix (Fin.natAdd (p + 1)) (embRight s)).submatrix
            (finCongr hq_split) (finCongr hq_split)
        have hNdet : (M'.submatrix (Fin.natAdd (p + 1)) (embRight s)).det = N.det :=
          (Matrix.det_submatrix_equiv_self (finCongr hq_split) _).symm
        rw [hNdet, det_laplace_rows N]
        refine Finset.sum_eq_zero fun t _ => ?_
        have hcases : (∃ i : Fin k, p ≤ (embRight s ⟨i, by omega⟩ : ℕ)) ∨
            (∃ j : Fin (q - k - 1), (embRight s ⟨k + j, by omega⟩ : ℕ) < p) := by
          by_contra h
          push Not at h
          exact hgood h
        rcases hcases with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
        · have hex : ∃ u : Fin k, p ≤ (embRight s ((embLeft t u).cast hq_split) : ℕ) := by
            by_contra hall
            push Not at hall
            have hlt_i₀ : ∀ u : Fin k, (embLeft t u : ℕ) < (i₀ : ℕ) := by
              intro u
              by_contra hge
              push Not at hge
              have hmono : (embRight s ⟨i₀, by omega⟩ : ℕ) ≤
                  (embRight s ((embLeft t u).cast hq_split) : ℕ) := by
                rcases lt_or_eq_of_le hge with hlt | hEq
                · exact le_of_lt ((embRight s).strictMono (by simpa [Fin.lt_def] using hlt))
                · exact le_of_eq (congrArg (fun x => (embRight s x : ℕ))
                    (Fin.ext (by simpa using hEq)))
              have := hall u
              omega
            have hcard := Finset.card_le_card
              (s := Finset.univ.image (fun u : Fin k => (embLeft t u : ℕ)))
              (t := Finset.range (i₀ : ℕ)) (fun x hx => by
                rcases Finset.mem_image.1 hx with ⟨u, _, rfl⟩
                exact Finset.mem_range.2 (hlt_i₀ u))
            rw [Finset.card_image_of_injective _ (fun u v h => (embLeft t).injective (Fin.ext h)),
              Finset.card_univ, Fintype.card_fin, Finset.card_range] at hcard
            omega
          rcases hex with ⟨u, hu⟩
          have hzero : (N.submatrix (Fin.castAdd (q - k - 1)) (embLeft t)).det = 0 := by
            refine Matrix.det_eq_zero_of_column_eq_zero u fun r => ?_
            simp only [Matrix.submatrix_apply, N, M', M, Matrix.of_apply, πRow,
              Equiv.ofBijective_apply, πRowFun, finCongr_apply, Fin.val_castAdd, Fin.val_cast,
              Fin.val_natAdd]
            have h1 : ¬ ((p + 1) + (r : ℕ) < p + 1) := by omega
            have h2 : (p + 1) + (r : ℕ) < p + 1 + k := by omega
            have h3 : ¬ ((embRight s ((embLeft t u).cast hq_split) : ℕ) < p) := by omega
            have h4 : ¬ (k ≤ (p + 1 + (r : ℕ)) - (p + 1)) := by omega
            simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte]
          rw [hzero, mul_zero, zero_mul]
        · have hex : ∃ u : Fin (q - k - 1),
              (embRight s ((embRight t u).cast hq_split) : ℕ) < p := by
            by_contra hall
            push Not at hall
            have hgt : ∀ u : Fin (q - k - 1), k + (j₀ : ℕ) < (embRight t u : ℕ) := by
              intro u
              by_contra hle
              push Not at hle
              have hmono : (embRight s ((embRight t u).cast hq_split) : ℕ) ≤
                  (embRight s ⟨k + j₀, by omega⟩ : ℕ) := by
                rcases lt_or_eq_of_le hle with hlt | hEq
                · exact le_of_lt ((embRight s).strictMono (by simpa [Fin.lt_def] using hlt))
                · exact le_of_eq (congrArg (fun x => (embRight s x : ℕ))
                    (Fin.ext (by simpa using hEq)))
              have := hall u
              omega
            have hsub : Finset.univ.image (fun u : Fin (q - k - 1) => (embRight t u : ℕ)) ⊆
                Finset.Ico (k + (j₀ : ℕ) + 1) (q - 1) := by
              intro x hx
              rcases Finset.mem_image.1 hx with ⟨u, _, rfl⟩
              exact Finset.mem_Ico.2 ⟨by have := hgt u; omega,
                by have := (embRight t u).isLt; omega⟩
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ (fun u v h => (embRight t).injective (Fin.ext h)),
              Finset.card_univ, Fintype.card_fin, Nat.card_Ico] at hcard
            omega
          rcases hex with ⟨u, hu⟩
          have hzero : (N.submatrix (Fin.natAdd k) (embRight t)).det = 0 := by
            refine Matrix.det_eq_zero_of_column_eq_zero u fun r => ?_
            simp only [Matrix.submatrix_apply, N, M', M, Matrix.of_apply, πRow,
              Equiv.ofBijective_apply, πRowFun, finCongr_apply, Fin.val_natAdd, Fin.val_cast]
            have h1 : ¬ ((p + 1) + (k + (r : ℕ)) < p + 1) := by omega
            have h2 : ¬ ((p + 1) + (k + (r : ℕ)) < p + 1 + k) := by omega
            have h3 : (embRight s ((embRight t u).cast hq_split) : ℕ) < p := hu
            have h4 : ¬ ((p + 1) + (k + (r : ℕ)) < p + k + 1) := by omega
            simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte]
          rw [hzero, mul_zero]
      rw [houter0, mul_zero]
  -- Package Expansion 1 and Expansion 2 into lists `L₁` and `L₂`.
  have hL₁ : ∃ L₁ : List (ℤ × List (Fin n) × List (Fin n)),
      (∀ t ∈ L₁, t.2.1.length = p ∧ t.2.2.length = q ∧
        t.2.1.Pairwise (· < ·) ∧ List.Lex (· < ·) t.2.1 a) ∧
      -(∑ s ∈ Finset.univ.erase (firstSubset p q),
          ((Equiv.Perm.sign (shufflePerm s) : ℤ) : MvPolynomial (Fin n × Fin m) ℤ) *
            (M.submatrix (embLeft s) (Fin.castAdd q)).det *
            (M.submatrix (embRight s) (Fin.natAdd p)).det) =
        (L₁.map fun t => (t.1 : MvPolynomial (Fin n × Fin m) ℤ) *
          rowMinor ℤ t.2.1 b * rowMinor ℤ t.2.2 d).sum := by
    have hfin : ∀ (S : Finset (Set.powersetCard (Fin (p + q)) p)),
        S ⊆ Finset.univ.erase (firstSubset p q) →
        ∃ L₁ : List (ℤ × List (Fin n) × List (Fin n)),
          (∀ t ∈ L₁, t.2.1.length = p ∧ t.2.2.length = q ∧
            t.2.1.Pairwise (· < ·) ∧ List.Lex (· < ·) t.2.1 a) ∧
          -(∑ s ∈ S,
              ((Equiv.Perm.sign (shufflePerm s) : ℤ) : MvPolynomial (Fin n × Fin m) ℤ) *
                (M.submatrix (embLeft s) (Fin.castAdd q)).det *
                (M.submatrix (embRight s) (Fin.natAdd p)).det) =
            (L₁.map fun t => (t.1 : MvPolynomial (Fin n × Fin m) ℤ) *
              rowMinor ℤ t.2.1 b * rowMinor ℤ t.2.2 d).sum := by
      intro S
      induction S using Finset.induction with
      | empty => intro _; exact ⟨[], by simp, by simp⟩
      | @insert s S' hs ih =>
        intro hsub
        rcases ih (fun x hx => hsub (Finset.mem_insert_of_mem hx)) with ⟨L', hL'prop, hL'sum⟩
        rw [Finset.sum_insert hs, neg_add, hL'sum]
        rcases hterm1 s (hsub (Finset.mem_insert_self s S')) with
          h0 | ⟨ε, a', c', hp', hq', hinc', hlex', hEq⟩
        · refine ⟨L', hL'prop, ?_⟩
          rw [mul_assoc, h0, mul_zero, neg_zero, zero_add]
        · refine ⟨(-((Equiv.Perm.sign (shufflePerm s) : ℤ) * (ε : ℤ)), a', c') :: L', ?_, ?_⟩
          · intro t ht
            rcases List.mem_cons.1 ht with rfl | ht'
            · exact ⟨hp', hq', hinc', hlex'⟩
            · exact hL'prop t ht'
          · simp only [List.map_cons, List.sum_cons, Int.cast_neg, Int.cast_mul]
            rw [mul_assoc, hEq]
            ring
    exact hfin _ (Finset.Subset.refl _)
  have hL₂ : ∃ L₂ : List (ℤ × List (Fin n) × List (Fin m) × List (Fin n) × List (Fin m) ×
        List (Fin n) × List (Fin m)),
      (∀ t ∈ L₂,
        t.2.1.length = p + 1 ∧ t.2.2.1.length = p + 1 ∧
        t.2.2.2.1.length = k ∧ t.2.2.2.2.1.length = k ∧
        t.2.2.2.2.2.1.length = q - k - 1 ∧ t.2.2.2.2.2.2.length = q - k - 1) ∧
      M.det =
        (L₂.map fun t => (t.1 : MvPolynomial (Fin n × Fin m) ℤ) *
          rowMinor ℤ t.2.1 t.2.2.1 *
          rowMinor ℤ t.2.2.2.1 t.2.2.2.2.1 *
          rowMinor ℤ t.2.2.2.2.2.1 t.2.2.2.2.2.2).sum := by
    rw [hdetM', det_laplace_rows M', Finset.mul_sum]
    have hfin : ∀ (S : Finset (Set.powersetCard (Fin ((p + 1) + (q - 1))) (p + 1))),
        ∃ L₂ : List (ℤ × List (Fin n) × List (Fin m) × List (Fin n) × List (Fin m) ×
          List (Fin n) × List (Fin m)),
          (∀ t ∈ L₂,
            t.2.1.length = p + 1 ∧ t.2.2.1.length = p + 1 ∧
            t.2.2.2.1.length = k ∧ t.2.2.2.2.1.length = k ∧
            t.2.2.2.2.2.1.length = q - k - 1 ∧ t.2.2.2.2.2.2.length = q - k - 1) ∧
          (∑ s ∈ S, ((εRow : ℤ) : MvPolynomial (Fin n × Fin m) ℤ) *
            (((Equiv.Perm.sign (shufflePerm s) : ℤ) : MvPolynomial (Fin n × Fin m) ℤ) *
              (M'.submatrix (Fin.castAdd (q - 1)) (embLeft s)).det *
              (M'.submatrix (Fin.natAdd (p + 1)) (embRight s)).det)) =
          (L₂.map fun t => (t.1 : MvPolynomial (Fin n × Fin m) ℤ) *
            rowMinor ℤ t.2.1 t.2.2.1 *
            rowMinor ℤ t.2.2.2.1 t.2.2.2.2.1 *
            rowMinor ℤ t.2.2.2.2.2.1 t.2.2.2.2.2.2).sum := by
      intro S
      induction S using Finset.induction with
      | empty => exact ⟨[], by simp, by simp⟩
      | @insert s S' hs ih =>
        rcases ih with ⟨L', hL'prop, hL'sum⟩
        rw [Finset.sum_insert hs, hL'sum]
        rcases hterm2 s with h0 | ⟨colU, colV1, colV2, hU, hV1, hV2, hEq⟩
        · refine ⟨L', hL'prop, ?_⟩
          have : ((εRow : ℤ) : MvPolynomial (Fin n × Fin m) ℤ) *
              (((Equiv.Perm.sign (shufflePerm s) : ℤ) : MvPolynomial (Fin n × Fin m) ℤ) *
                (M'.submatrix (Fin.castAdd (q - 1)) (embLeft s)).det *
                (M'.submatrix (Fin.natAdd (p + 1)) (embRight s)).det) = 0 := by
            rw [mul_assoc (((Equiv.Perm.sign (shufflePerm s) : ℤ) : MvPolynomial _ ℤ)), h0,
              mul_zero, mul_zero]
          rw [this, zero_add]
        · refine ⟨((εRow : ℤ) * (Equiv.Perm.sign (shufflePerm s) : ℤ),
              midRows, colU, topRows, colV1, botRows, colV2) :: L', ?_, ?_⟩
          · intro t ht
            rcases List.mem_cons.1 ht with rfl | ht'
            · exact ⟨hmid_len, hU, htop_len, hV1, hbot_len, hV2⟩
            · exact hL'prop t ht'
          · simp only [List.map_cons, List.sum_cons, Int.cast_mul]
            rw [mul_assoc (((Equiv.Perm.sign (shufflePerm s) : ℤ) : MvPolynomial _ ℤ)), hEq]
            ring
    exact hfin Finset.univ
  rcases hL₁ with ⟨L₁, hL₁prop, hL₁sum⟩
  rcases hL₂ with ⟨L₂, hL₂prop, hL₂sum⟩
  refine ⟨L₁, L₂, hL₁prop, hL₂prop, ?_⟩
  rw [← hL₁sum, ← hL₂sum, hexp1]
  ring


end Straightening

end Papers.arxiv_2112_00792
