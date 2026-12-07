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

public import Papers.arxiv_2108_06794.TypeThreeBasis

/-!
# Type (III) Ideal Decomposition and Characteristic Series

This module constructs the nilpotent subalgebra `U` and the disjoint two-sided ideals `[U, U]`
and `V` of a finite-dimensional cyclic left Leibniz algebra `L` of type (III), and proves that
`V` and `[U, U]` belong to the lower and upper central series of `L` (`arXiv:2108.06794`,
Introduction lines 108–126 and Section 5 lines 702–707):
1. `typeIIIUSubalgebra`: the nilpotent cyclic subalgebra `U = span {d_0, …, d_{t-1}}` of type (I).
2. `typeIIIDerivedUIdeal` and `typeIIIVIdeal`: the two-sided ideals
   `[U, U] = span {d_1, …, d_{t-1}}` and `V = span {d_t, …, d_{n-1}}`, with
   `typeIIIVIdeal_disjoint_derivedU` (`V ⊓ [U, U] = ⊥`).
3. `typeIIIVIdeal_eq_lowerCentralSeries` and `typeIIIDerivedUIdeal_eq_upperCentralSeries`:
   identifies `V = γ_{t+1}(L)` and `[U, U] = ζ_{t-1}(L)` (in 0-based `Fin n`, where `t ≥ 2`
   corresponds to `t + 1 ≥ 3` in 1-based indexing), proving both are characteristic ideals.

## Main declarations

- `Papers.arxiv_2108_06794.typeIIIUSubalgebra`: nilpotent cyclic subalgebra `U` of type (I).
- `Papers.arxiv_2108_06794.typeIIIDerivedUIdeal`, `Papers.arxiv_2108_06794.typeIIIVIdeal`,
  `Papers.arxiv_2108_06794.typeIIIVIdeal_disjoint_derivedU`: disjoint two-sided ideals `[U, U]`
  and `V` with `V ⊓ [U, U] = ⊥`.
- `Papers.arxiv_2108_06794.typeIIIVIdeal_eq_lowerCentralSeries`,
  `Papers.arxiv_2108_06794.typeIIIDerivedUIdeal_eq_upperCentralSeries`: central series
  characterization of `V` and `[U, U]`.

## Source correspondence

- `main.tex`, Introduction (lines 108–126) and Section 5
  (lines 702–707): `typeIIIUSubalgebra`, `typeIIIDerivedUIdeal`, `typeIIIVIdeal`,
  `typeIIIVIdeal_disjoint_derivedU`, `typeIIIVIdeal_eq_lowerCentralSeries`,
  `typeIIIDerivedUIdeal_eq_upperCentralSeries`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06794

open LeftLeibnizAlgebra

universe u v

section TypeThreeIdeals

variable {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]
variable {n : ℕ} {b : Module.Basis (Fin n) F L} {α : Fin n → F}

private lemma basis_repr_eq_zero_of_mem_span {ι : Type*}
    (d : Module.Basis ι F L) (P : ι → Prop) {x : L}
    (hx : x ∈ Submodule.span F {z : L | ∃ j : ι, P j ∧ d j = z}) :
    ∀ i : ι, ¬ P i → d.repr x i = 0 := by
  induction hx using Submodule.span_induction with
  | mem _ hmem =>
    obtain ⟨j, hj, rfl⟩ := hmem
    intro i hi
    rw [d.repr_self, Finsupp.single_eq_of_ne]
    rintro rfl
    exact hi hj
  | zero => intro i _; simp
  | add _ _ _ _ ha hb => intro i hi; simp [ha i hi, hb i hi]
  | smul r _ _ ha => intro i hi; simp [ha i hi]

/-- The nilpotent cyclic subalgebra `U = span {d_0, …, d_{t-1}}` of type (I) in a cyclic Leibniz
algebra of type (III) (Introduction, line 108). -/
noncomputable def typeIIIUSubalgebra (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) (ht_ne : α t ≠ 0) :
    LeftLeibnizSubalgebra F L where
  toSubmodule := Submodule.span F {x : L | ∃ i : Fin n, (i : ℕ) < (t : ℕ) ∧
    typeIIIBasis b α t i = x}
  lie_mem' {x y} hx hy := by
    induction hx using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨i, hit, rfl⟩ := hmem
      by_cases hi0 : (i : ℕ) = 0
      · have hi_eq : i = ⟨0, h.hn⟩ := Fin.ext hi0
        rw [hi_eq]
        induction hy using Submodule.span_induction with
        | mem _ hmemy =>
          obtain ⟨j, hjt, rfl⟩ := hmemy
          simp only [typeIIIBasis_apply]
          by_cases hj1 : (j : ℕ) + 1 < (t : ℕ)
          · have hj_eq : j = ⟨(j : ℕ), lt_trans (Nat.lt_succ_self j.1)
              (lt_trans hj1 t.2)⟩ := Fin.ext rfl
            rw [hj_eq, typeIIIVec_zero_lie_step_lt h t hj1]
            exact Submodule.subset_span ⟨⟨(j : ℕ) + 1, lt_trans hj1 t.2⟩, hj1, rfl⟩
          · have hj_eq : j = ⟨(t : ℕ) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hj_eq, typeIIIVec_zero_lie_pred_t h t ht h_zero ht_ne]
            exact Submodule.zero_mem _
        | zero => simp
        | add _ _ _ _ ha hb => rw [LeftLeibnizRing.lie_add]; exact Submodule.add_mem _ ha hb
        | smul r _ _ ha => rw [LeftLeibnizAlgebra.lie_smul]; exact Submodule.smul_mem _ _ ha
      · rw [typeIIIBasis_apply, typeIIIVec_pos_lie h t (Nat.pos_of_ne_zero hi0)]
        exact Submodule.zero_mem _
    | zero => simp
    | add _ _ _ _ ha hb => rw [LeftLeibnizRing.add_lie]; exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => rw [LeftLeibnizAlgebra.smul_lie]; exact Submodule.smul_mem _ _ ha

/-- The two-sided ideal `[U, U] = span {d_1, …, d_{t-1}}` of `L` in type (III)
(Introduction, line 108). -/
@[expose] noncomputable def typeIIIDerivedUIdeal (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) (ht_ne : α t ≠ 0) :
    LeftLeibnizIdeal F L where
  toSubmodule := Submodule.span F {x : L | ∃ i : Fin n, 1 ≤ (i : ℕ) ∧ (i : ℕ) < (t : ℕ) ∧
    typeIIIBasis b α t i = x}
  lie_mem_left' {x y} hx := by
    induction hx using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨i, hi1, _, rfl⟩ := hmem
      rw [typeIIIBasis_apply, typeIIIVec_pos_lie h t (by omega)]
      exact Submodule.zero_mem _
    | zero => simp
    | add _ _ _ _ ha hb => rw [LeftLeibnizRing.add_lie]; exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => rw [LeftLeibnizAlgebra.smul_lie]; exact Submodule.smul_mem _ _ ha
  lie_mem_right' {x y} hy := by
    let d := typeIIIBasis b α t
    have hx_decomp : x = d.repr x ⟨0, h.hn⟩ • d ⟨0, h.hn⟩ +
        (x - d.repr x ⟨0, h.hn⟩ • d ⟨0, h.hn⟩) := (add_sub_cancel _ _).symm
    have hrem_der : x - d.repr x ⟨0, h.hn⟩ • d ⟨0, h.hn⟩ ∈ derivedIdeal F L := by
      have h0 : x - d.repr x ⟨0, h.hn⟩ • d ⟨0, h.hn⟩ =
          ∑ i ∈ Finset.univ.erase ⟨0, h.hn⟩, d.repr x i • d i := by
        have hsum := Finset.add_sum_erase Finset.univ (fun i ↦ d.repr x i • d i)
          (Finset.mem_univ ⟨0, h.hn⟩)
        rw [d.sum_repr x] at hsum
        exact (eq_sub_of_add_eq' hsum).symm
      rw [h0, ← LeftLeibnizIdeal.mem_toSubmodule]
      refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
      have hi0 : 0 < (i : ℕ) := by
        have hne : (i : ℕ) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
        omega
      rw [typeIIIBasis_apply]
      exact typeIIIVec_mem_derivedIdeal h t hi0
    rw [hx_decomp, LeftLeibnizRing.add_lie,
      IsCyclicLeibnizBasis.derivedIdeal_lie_eq_zero h hrem_der y, add_zero,
      LeftLeibnizAlgebra.smul_lie]
    refine Submodule.smul_mem _ _ ?_
    induction hy using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨i, hi1, hit, rfl⟩ := hmem
      simp only [d, typeIIIBasis_apply]
      by_cases hi_last : (i : ℕ) + 1 < (t : ℕ)
      · have hi_eq : i = ⟨(i : ℕ), lt_trans (Nat.lt_succ_self i.1) (lt_trans hi_last t.2)⟩ :=
          Fin.ext rfl
        rw [hi_eq, typeIIIVec_zero_lie_step_lt h t hi_last]
        exact Submodule.subset_span ⟨⟨(i : ℕ) + 1, lt_trans hi_last t.2⟩,
          by dsimp; omega, hi_last, rfl⟩
      · have hi_eq : i = ⟨(t : ℕ) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi_eq, typeIIIVec_zero_lie_pred_t h t ht h_zero ht_ne]
        exact Submodule.zero_mem _
    | zero => simp
    | add _ _ _ _ ha hb => rw [LeftLeibnizRing.lie_add]; exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => rw [LeftLeibnizAlgebra.lie_smul]; exact Submodule.smul_mem _ _ ha

/-- The two-sided ideal `V = span {d_t, …, d_{n-1}}` of `L` in type (III)
(Introduction, line 126). -/
@[expose] noncomputable def typeIIIVIdeal (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) :
    LeftLeibnizIdeal F L where
  toSubmodule := Submodule.span F {x : L | ∃ j : Fin n, (t : ℕ) ≤ (j : ℕ) ∧
    typeIIIBasis b α t j = x}
  lie_mem_left' {x y} hx := by
    induction hx using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨j, hjt, rfl⟩ := hmem
      have hj_pos : 0 < (j : ℕ) := Nat.lt_of_lt_of_le (by omega : 0 < (t : ℕ)) hjt
      rw [typeIIIBasis_apply, typeIIIVec_pos_lie h t hj_pos]
      exact Submodule.zero_mem _
    | zero => simp
    | add _ _ _ _ ha hb => rw [LeftLeibnizRing.add_lie]; exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => rw [LeftLeibnizAlgebra.smul_lie]; exact Submodule.smul_mem _ _ ha
  lie_mem_right' {x y} hy := by
    let d := typeIIIBasis b α t
    have hx_decomp : x = d.repr x ⟨0, h.hn⟩ • d ⟨0, h.hn⟩ +
        (x - d.repr x ⟨0, h.hn⟩ • d ⟨0, h.hn⟩) := (add_sub_cancel _ _).symm
    have hrem_der : x - d.repr x ⟨0, h.hn⟩ • d ⟨0, h.hn⟩ ∈ derivedIdeal F L := by
      have h0 : x - d.repr x ⟨0, h.hn⟩ • d ⟨0, h.hn⟩ =
          ∑ i ∈ Finset.univ.erase ⟨0, h.hn⟩, d.repr x i • d i := by
        have hsum := Finset.add_sum_erase Finset.univ (fun i ↦ d.repr x i • d i)
          (Finset.mem_univ ⟨0, h.hn⟩)
        rw [d.sum_repr x] at hsum
        exact (eq_sub_of_add_eq' hsum).symm
      rw [h0, ← LeftLeibnizIdeal.mem_toSubmodule]
      refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
      have hi0 : 0 < (i : ℕ) := by
        have hne : (i : ℕ) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
        omega
      rw [typeIIIBasis_apply]
      exact typeIIIVec_mem_derivedIdeal h t hi0
    rw [hx_decomp, LeftLeibnizRing.add_lie,
      IsCyclicLeibnizBasis.derivedIdeal_lie_eq_zero h hrem_der y, add_zero,
      LeftLeibnizAlgebra.smul_lie]
    refine Submodule.smul_mem _ _ ?_
    induction hy using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨j, hjt, rfl⟩ := hmem
      simp only [d, typeIIIBasis_apply]
      by_cases hj_last : (j : ℕ) + 1 < n
      · have hj_eq : j = ⟨(j : ℕ), Nat.lt_of_succ_lt hj_last⟩ := Fin.ext rfl
        rw [hj_eq, typeIIIVec_zero_lie_ge_step h t hjt hj_last]
        exact Submodule.subset_span ⟨⟨(j : ℕ) + 1, hj_last⟩, by dsimp; omega, rfl⟩
      · have hj_eq : j = ⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩ :=
          Fin.ext (by dsimp; have := j.2; omega)
        rw [hj_eq, typeIIIVec_zero_lie_last h t h_zero]
        refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
        rcases Finset.mem_Ico.mp r.2 with ⟨hr1, hr2⟩
        exact Submodule.subset_span ⟨⟨r.1, hr2⟩, hr1, rfl⟩
    | zero => simp
    | add _ _ _ _ ha hb => rw [LeftLeibnizRing.lie_add]; exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => rw [LeftLeibnizAlgebra.lie_smul]; exact Submodule.smul_mem _ _ ha

/-- `V` and `[U, U]` have trivial intersection: `V ⊓ [U, U] = ⊥` (Section 5, line 706). -/
theorem typeIIIVIdeal_disjoint_derivedU (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) (ht_ne : α t ≠ 0) :
    Disjoint (typeIIIVIdeal h t ht h_zero) (typeIIIDerivedUIdeal h t ht h_zero ht_ne) := by
  rw [disjoint_iff, LeftLeibnizIdeal.ext_iff]
  intro x
  simp only [LeftLeibnizIdeal.mem_inf, LeftLeibnizIdeal.mem_bot]
  refine ⟨fun ⟨hxV, hxU⟩ ↦ ?_, fun hx0 ↦ hx0 ▸ ⟨zero_mem _, zero_mem _⟩⟩
  let d := typeIIIBasis b α t
  have hxV' : x ∈ Submodule.span F {z : L | ∃ j : Fin n, (t : ℕ) ≤ (j : ℕ) ∧ d j = z} := hxV
  have hxU' : x ∈ Submodule.span F {z : L | ∃ j : Fin n,
      (1 ≤ (j : ℕ) ∧ (j : ℕ) < (t : ℕ)) ∧ d j = z} := by
    have hsetU : {z : L | ∃ j : Fin n, (1 ≤ (j : ℕ) ∧ (j : ℕ) < (t : ℕ)) ∧ d j = z} =
        {z : L | ∃ j : Fin n, 1 ≤ (j : ℕ) ∧ (j : ℕ) < (t : ℕ) ∧ d j = z} := by
      ext z; exact exists_congr fun j ↦ and_assoc
    rw [hsetU]
    exact hxU
  have hcoordV : ∀ i : Fin n, (i : ℕ) < (t : ℕ) → d.repr x i = 0 :=
    fun i hit ↦ basis_repr_eq_zero_of_mem_span d (fun j : Fin n ↦ (t : ℕ) ≤ (j : ℕ)) hxV' i
      (by omega)
  have hcoordU : ∀ i : Fin n, (t : ℕ) ≤ (i : ℕ) → d.repr x i = 0 :=
    fun i hit ↦ basis_repr_eq_zero_of_mem_span d
      (fun j : Fin n ↦ 1 ≤ (j : ℕ) ∧ (j : ℕ) < (t : ℕ)) hxU' i (by omega)
  rw [← d.sum_repr x]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hit : (i : ℕ) < (t : ℕ)
  · rw [hcoordV i hit, zero_smul]
  · rw [hcoordU i (Nat.not_lt.mp hit), zero_smul]

/-! ### Central Series Identification of `V` and `[U, U]` -/

private lemma typeIII_lowerCentralSeries_eq_span (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) (ht_ne : α t ≠ 0) :
    ∀ k : ℕ, 1 ≤ k → k ≤ (t : ℕ) →
      lowerCentralSeries F L ((k + 1 : ℕ) : Ordinal.{v}) =
        Submodule.span F {x : L | ∃ i : Fin n, k ≤ (i : ℕ) ∧ typeIIIBasis b α t i = x}
  | 0, hk1, _ => absurd hk1 (by omega)
  | 1, _, _ => by
    have h2 : ((1 + 1 : ℕ) : Ordinal.{v}) = 2 := by norm_num
    rw [h2, lowerCentralSeries_two]
    let d := typeIIIBasis b α t
    refine le_antisymm ?_ ?_
    · rw [IsCyclicLeibnizBasis.derivedIdeal_eq_span h, Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have h_ind : ∀ m : ℕ, ∀ j : Fin n, 1 ≤ (j : ℕ) → n - 1 - (j : ℕ) ≤ m →
          b j ∈ Submodule.span F {x : L | ∃ r : Fin n, 1 ≤ (r : ℕ) ∧ d r = x} := by
        intro m
        induction m with
        | zero =>
          intro j hj1 hjm
          have hjt : (t : ℕ) ≤ (j : ℕ) := by have := j.2; have := t.2; omega
          have hge : d j = b j := by
            dsimp [d]; rw [typeIIIBasis_apply, typeIIIVec_of_ge b α t hjt]
          rw [← hge]
          exact Submodule.subset_span ⟨j, hj1, rfl⟩
        | succ m ih_m =>
          intro j hj1 hjm
          by_cases hjt : (j : ℕ) < (t : ℕ)
          · have hsub : b j = d j - ∑ r ∈ (Finset.Ico (t : ℕ) n).attach,
                typeIIICoeff α t r.1 •
                  b ⟨(j : ℕ) + 1 + r.1 - (t : ℕ), by
                    have hr := Finset.mem_Ico.mp r.2
                    omega⟩ := by
              dsimp [d]
              rw [typeIIIBasis_apply, typeIIIVec_of_lt b α t hjt, add_sub_cancel_right]
            rw [hsub]
            refine Submodule.sub_mem _ (Submodule.subset_span ⟨j, hj1, rfl⟩) ?_
            refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
            rcases Finset.mem_Ico.mp r.2 with ⟨hr1, hr2⟩
            refine ih_m ⟨(j : ℕ) + 1 + r.1 - (t : ℕ), by omega⟩ (by dsimp; omega) ?_
            dsimp; have := j.2; omega
          · have hge : d j = b j := by
              dsimp [d]; rw [typeIIIBasis_apply, typeIIIVec_of_ge b α t (Nat.not_lt.mp hjt)]
            rw [← hge]
            exact Submodule.subset_span ⟨j, hj1, rfl⟩
      exact h_ind (n - 1 - (i : ℕ)) i hi le_rfl
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      change d i ∈ (derivedIdeal F L).toSubmodule
      rw [LeftLeibnizIdeal.mem_toSubmodule]
      dsimp [d]
      rw [typeIIIBasis_apply]
      exact typeIIIVec_mem_derivedIdeal h t hi
  | k + 2, _, hkt => by
    have ih := typeIII_lowerCentralSeries_eq_span h t ht h_zero ht_ne (k + 1) (by omega)
      (by omega)
    have hsucc : (((k + 2) + 1 : ℕ) : Ordinal.{v}) = ((k + 1 + 1 : ℕ) : Ordinal.{v}) + 1 := by
      norm_cast
    rw [hsucc, lowerCentralSeries_add_one (by norm_cast), ih]
    let d := typeIIIBasis b α t
    refine le_antisymm ?_ ?_
    · rw [bracketSubmodule_le_iff]
      intro x _ y hy
      have hx_decomp : x = d.repr x ⟨0, h.hn⟩ • d ⟨0, h.hn⟩ +
          (x - d.repr x ⟨0, h.hn⟩ • d ⟨0, h.hn⟩) := (add_sub_cancel _ _).symm
      have hrem_der : x - d.repr x ⟨0, h.hn⟩ • d ⟨0, h.hn⟩ ∈ derivedIdeal F L := by
        have h0 : x - d.repr x ⟨0, h.hn⟩ • d ⟨0, h.hn⟩ =
            ∑ i ∈ Finset.univ.erase ⟨0, h.hn⟩, d.repr x i • d i := by
          have hsum := Finset.add_sum_erase Finset.univ (fun i ↦ d.repr x i • d i)
            (Finset.mem_univ ⟨0, h.hn⟩)
          rw [d.sum_repr x] at hsum
          exact (eq_sub_of_add_eq' hsum).symm
        rw [h0, ← LeftLeibnizIdeal.mem_toSubmodule]
        refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
        have hi0 : 0 < (i : ℕ) := by
          have hne : (i : ℕ) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
          omega
        rw [typeIIIBasis_apply]
        exact typeIIIVec_mem_derivedIdeal h t hi0
      rw [hx_decomp, LeftLeibnizRing.add_lie,
        IsCyclicLeibnizBasis.derivedIdeal_lie_eq_zero h hrem_der y, add_zero,
        LeftLeibnizAlgebra.smul_lie]
      refine Submodule.smul_mem _ _ ?_
      induction hy using Submodule.span_induction with
      | mem _ hmem =>
        obtain ⟨i, hi, rfl⟩ := hmem
        simp only [d, typeIIIBasis_apply]
        by_cases hit : (i : ℕ) + 1 < (t : ℕ)
        · have hi_eq : i = ⟨(i : ℕ), lt_trans (Nat.lt_succ_self i.1) (lt_trans hit t.2)⟩ :=
            Fin.ext rfl
          rw [hi_eq, typeIIIVec_zero_lie_step_lt h t hit]
          exact Submodule.subset_span ⟨⟨(i : ℕ) + 1, lt_trans hit t.2⟩,
            by dsimp; omega, rfl⟩
        · by_cases hi_pred : (i : ℕ) + 1 = (t : ℕ)
          · have hi_eq : i = ⟨(t : ℕ) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hi_eq, typeIIIVec_zero_lie_pred_t h t ht h_zero ht_ne]
            exact Submodule.zero_mem _
          · have hjt : (t : ℕ) ≤ (i : ℕ) := by omega
            by_cases hj_last : (i : ℕ) + 1 < n
            · have hi_eq : i = ⟨(i : ℕ), Nat.lt_of_succ_lt hj_last⟩ := Fin.ext rfl
              rw [hi_eq, typeIIIVec_zero_lie_ge_step h t hjt hj_last]
              exact Submodule.subset_span ⟨⟨(i : ℕ) + 1, hj_last⟩,
                by dsimp; omega, rfl⟩
            · have hi_eq : i = ⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩ :=
                Fin.ext (by dsimp; have := i.2; omega)
              rw [hi_eq, typeIIIVec_zero_lie_last h t h_zero]
              refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
              have hr := Finset.mem_Ico.mp r.2
              exact Submodule.subset_span ⟨⟨r.1, hr.2⟩, by dsimp; omega, rfl⟩
      | zero => simp
      | add _ _ _ _ ha hb => rw [LeftLeibnizRing.lie_add]; exact Submodule.add_mem _ ha hb
      | smul r _ _ ha => rw [LeftLeibnizAlgebra.lie_smul]; exact Submodule.smul_mem _ _ ha
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have hi_lt_n : (i : ℕ) < n := i.2
      have hi_ge_k2 : k + 2 ≤ (i : ℕ) := hi
      by_cases hit : (i : ℕ) < (t : ℕ)
      · have hpred_ge : k + 1 ≤ (i : ℕ) - 1 := by omega
        have hpred_lt : (i : ℕ) - 1 < n := by omega
        have hmem_prev : d ⟨(i : ℕ) - 1, hpred_lt⟩ ∈
            Submodule.span F {x : L | ∃ j : Fin n, k + 1 ≤ (j : ℕ) ∧ d j = x} :=
          Submodule.subset_span ⟨⟨(i : ℕ) - 1, hpred_lt⟩, hpred_ge, rfl⟩
        have hstep := typeIIIVec_zero_lie_step_lt h t (i := (i : ℕ) - 1) (by omega)
        have hi_eq : (⟨(i : ℕ) - 1 + 1, lt_trans (by omega : (i : ℕ) - 1 + 1 < (t : ℕ)) t.2⟩ :
            Fin n) = i := Fin.ext (by dsimp; omega)
        rw [hi_eq] at hstep
        have hstep' : ⁅d ⟨0, h.hn⟩, d ⟨(i : ℕ) - 1, hpred_lt⟩⁆ = d i := by
          dsimp [d]
          rw [typeIIIBasis_apply, typeIIIBasis_apply, typeIIIBasis_apply]
          exact hstep
        rw [← hstep']
        exact lie_mem_bracketSubmodule Submodule.mem_top hmem_prev
      · have hjt : (t : ℕ) ≤ (i : ℕ) := Nat.not_lt.mp hit
        have hge_ind : ∀ (m : ℕ) (hm : (t : ℕ) + m < n),
            d ⟨(t : ℕ) + m, hm⟩ ∈
              bracketSubmodule F L ⊤
                (Submodule.span F {x : L | ∃ j : Fin n, k + 1 ≤ (j : ℕ) ∧ d j = x}) := by
          intro m hm
          induction m with
          | zero =>
            have hlast_mem : d ⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩ ∈
                Submodule.span F {x : L | ∃ j : Fin n, k + 1 ≤ (j : ℕ) ∧ d j = x} :=
              Submodule.subset_span ⟨⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩,
                by dsimp; omega, rfl⟩
            have hbracket_last : ⁅d ⟨0, h.hn⟩, d ⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩⁆ ∈
                bracketSubmodule F L ⊤
                  (Submodule.span F {x : L | ∃ j : Fin n, k + 1 ≤ (j : ℕ) ∧ d j = x}) :=
              lie_mem_bracketSubmodule Submodule.mem_top hlast_mem
            rw [typeIIIBasis_apply, typeIIIBasis_apply,
              typeIIIVec_zero_lie_last h t h_zero] at hbracket_last
            let ht_sub : {x // x ∈ Finset.Ico (t : ℕ) n} :=
              ⟨t.1, Finset.mem_Ico.mpr ⟨le_rfl, t.2⟩⟩
            have hsplit_t :
                (∑ j ∈ (Finset.Ico (t : ℕ) n).attach,
                  α ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩ •
                    typeIIIVec b α t ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩) =
                α t • d t +
                  ∑ j ∈ (Finset.Ico (t : ℕ) n).attach.erase ht_sub,
                    α ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩ •
                      d ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩ := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ ht_sub)]
              congr 1
              · dsimp [ht_sub, d]
                rw [typeIIIBasis_apply]
              · refine Finset.sum_congr rfl fun j _ ↦ ?_
                dsimp [d]
                rw [typeIIIBasis_apply]
            rw [hsplit_t] at hbracket_last
            have htail_mem :
                (∑ j ∈ (Finset.Ico (t : ℕ) n).attach.erase ht_sub,
                  α ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩ •
                    d ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩) ∈
                bracketSubmodule F L ⊤
                  (Submodule.span F {x : L | ∃ j : Fin n, k + 1 ≤ (j : ℕ) ∧ d j = x}) := by
              refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
              have hj_ne : j ≠ ht_sub := (Finset.mem_erase.mp hj).1
              rcases Finset.mem_Ico.mp j.2 with ⟨hj1, hj2⟩
              have hj_gt : (t : ℕ) < j.1 := by
                have hv : j.1 ≠ t.1 := fun h0 ↦ hj_ne (Subtype.ext h0)
                omega
              have hpred_mem : d ⟨j.1 - 1, by omega⟩ ∈
                  Submodule.span F {x : L | ∃ r : Fin n, k + 1 ≤ (r : ℕ) ∧ d r = x} :=
                Submodule.subset_span ⟨⟨j.1 - 1, by omega⟩, by dsimp; omega, rfl⟩
              have hstep := typeIIIVec_zero_lie_ge_step h t (j := j.1 - 1) (by omega) (by omega)
              have hj_eq : (⟨j.1 - 1 + 1, by omega⟩ : Fin n) = ⟨j.1, hj2⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hj_eq] at hstep
              have hstep' : ⁅d ⟨0, h.hn⟩, d ⟨j.1 - 1, by omega⟩⁆ = d ⟨j.1, hj2⟩ := by
                dsimp [d]
                rw [typeIIIBasis_apply, typeIIIBasis_apply, typeIIIBasis_apply]
                exact hstep
              rw [← hstep']
              exact lie_mem_bracketSubmodule Submodule.mem_top hpred_mem
            have hdt_eq : d ⟨(t : ℕ) + 0, hm⟩ = (α t)⁻¹ •
                ((α t • d t + ∑ j ∈ (Finset.Ico (t : ℕ) n).attach.erase ht_sub,
                    α ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩ •
                      d ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩) -
                  ∑ j ∈ (Finset.Ico (t : ℕ) n).attach.erase ht_sub,
                    α ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩ •
                      d ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩) := by
              have ht_fin : (⟨(t : ℕ) + 0, hm⟩ : Fin n) = t := Fin.ext (by dsimp)
              rw [ht_fin, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
            rw [hdt_eq]
            exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hbracket_last htail_mem)
          | succ m _ =>
            have hpred_mem : d ⟨(t : ℕ) + m, by omega⟩ ∈
                Submodule.span F {x : L | ∃ r : Fin n, k + 1 ≤ (r : ℕ) ∧ d r = x} :=
              Submodule.subset_span ⟨⟨(t : ℕ) + m, by omega⟩, by dsimp; omega, rfl⟩
            have hstep := typeIIIVec_zero_lie_ge_step h t (j := (t : ℕ) + m)
              (by omega) (by omega)
            have hj_eq : (⟨(t : ℕ) + m + 1, by omega⟩ : Fin n) = ⟨(t : ℕ) + (m + 1), hm⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hj_eq, ← typeIIIBasis_apply, ← typeIIIBasis_apply] at hstep
            dsimp [d]
            rw [typeIIIBasis_apply, ← hstep]
            exact lie_mem_bracketSubmodule Submodule.mem_top hpred_mem
        have hi_eq : (⟨(t : ℕ) + ((i : ℕ) - (t : ℕ)), by omega⟩ : Fin n) = i :=
          Fin.ext (by dsimp; omega)
        have hres := hge_ind ((i : ℕ) - (t : ℕ)) (by omega)
        rwa [hi_eq] at hres

/-- In type (III), `V` equals the `((t : ℕ) + 1)`-th term of the lower central series
(Section 5, line 704). -/
theorem typeIIIVIdeal_eq_lowerCentralSeries (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) (ht_ne : α t ≠ 0) :
    (typeIIIVIdeal h t ht h_zero).toSubmodule =
      lowerCentralSeries F L (((t : ℕ) + 1 : ℕ) : Ordinal.{v}) :=
  (typeIII_lowerCentralSeries_eq_span h t ht h_zero ht_ne (t : ℕ) (by omega) le_rfl).symm

private lemma typeIII_upperCentralSeries_eq_span (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) (ht_ne : α t ≠ 0) :
    ∀ k : ℕ, k ≤ (t : ℕ) - 1 →
      (upperCentralSeries F L (k : Ordinal.{v})).toSubmodule =
        Submodule.span F {x : L | ∃ i : Fin n, (t : ℕ) - k ≤ (i : ℕ) ∧ (i : ℕ) < (t : ℕ) ∧
          typeIIIBasis b α t i = x}
  | 0, _ => by
    rw [Nat.cast_zero, upperCentralSeries_zero, LeftLeibnizIdeal.bot_toSubmodule]
    have hemp : {x : L | ∃ i : Fin n, (t : ℕ) - 0 ≤ (i : ℕ) ∧ (i : ℕ) < (t : ℕ) ∧
        typeIIIBasis b α t i = x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro i h1 h2 _
      omega
    rw [hemp, Submodule.span_empty]
  | k + 1, hk => by
    have ih := typeIII_upperCentralSeries_eq_span h t ht h_zero ht_ne k (by omega)
    let d := typeIIIBasis b α t
    refine le_antisymm ?_ ?_
    · intro x hx
      rw [LeftLeibnizIdeal.mem_toSubmodule, Nat.cast_add, Nat.cast_one,
        mem_upperCentralSeries_add_one_iff] at hx
      have h0x : ⁅d ⟨0, h.hn⟩, x⁆ ∈ upperCentralSeries F L (k : Ordinal.{v}) :=
        hx.1 (d ⟨0, h.hn⟩)
      rw [← LeftLeibnizIdeal.mem_toSubmodule, ih] at h0x
      have h0x' : ⁅d ⟨0, h.hn⟩, x⁆ ∈ Submodule.span F {z : L | ∃ i : Fin n,
          ((t : ℕ) - k ≤ (i : ℕ) ∧ (i : ℕ) < (t : ℕ)) ∧ d i = z} := by
        have hset0 : {z : L | ∃ i : Fin n, ((t : ℕ) - k ≤ (i : ℕ) ∧ (i : ℕ) < (t : ℕ)) ∧ d i = z} =
            {z : L | ∃ i : Fin n, (t : ℕ) - k ≤ (i : ℕ) ∧ (i : ℕ) < (t : ℕ) ∧ d i = z} := by
          ext z; exact exists_congr fun i ↦ and_assoc
        rw [hset0]
        exact h0x
      have hcoord_prev : ∀ j : Fin n, ¬ ((t : ℕ) - k ≤ (j : ℕ) ∧ (j : ℕ) < (t : ℕ)) →
          d.repr ⁅d ⟨0, h.hn⟩, x⁆ j = 0 :=
        fun j hj ↦ basis_repr_eq_zero_of_mem_span d
          (fun i : Fin n ↦ (t : ℕ) - k ≤ (i : ℕ) ∧ (i : ℕ) < (t : ℕ)) h0x' j hj
      have h0x_expand : ⁅d ⟨0, h.hn⟩, x⁆ =
          ∑ i : Fin n, d.repr x i • ⁅d ⟨0, h.hn⟩, d i⁆ := by
        conv_lhs => rw [← d.sum_repr x]
        rw [lie_finset_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [LeftLeibnizAlgebra.lie_smul]
      have ht_coord0 : d.repr x ⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩ = 0 := by
        have ht0 := hcoord_prev t (by omega)
        change (Finsupp.applyAddHom t) (d.repr ⁅d ⟨0, h.hn⟩, x⁆) = 0 at ht0
        rw [h0x_expand, map_sum, map_sum] at ht0
        simp_rw [map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul] at ht0
        rw [Finset.sum_eq_single ⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩] at ht0
        · rw [typeIIIBasis_apply, typeIIIBasis_apply, typeIIIVec_zero_lie_last h t h_zero,
            ← Finsupp.applyAddHom_apply t, map_sum, map_sum] at ht0
          simp_rw [map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul] at ht0
          let ht_sub : {x // x ∈ Finset.Ico (t : ℕ) n} :=
            ⟨t.1, Finset.mem_Ico.mpr ⟨le_rfl, t.2⟩⟩
          rw [Finset.sum_eq_single ht_sub] at ht0
          · dsimp [ht_sub] at ht0
            rw [← typeIIIBasis_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
              mul_one] at ht0
            exact (mul_eq_zero.mp ht0).resolve_right ht_ne
          · intro r _ hr
            have hdr : typeIIIVec b α t ⟨r.1, (Finset.mem_Ico.mp r.2).2⟩ =
                d ⟨r.1, (Finset.mem_Ico.mp r.2).2⟩ := by
              dsimp [d]
              rw [typeIIIBasis_apply]
            have hne_fin : (⟨r.1, (Finset.mem_Ico.mp r.2).2⟩ : Fin n) ≠ t :=
              Fin.ne_of_val_ne fun hv ↦ hr (Subtype.ext hv)
            rw [hdr, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne_fin.symm, mul_zero]
          · intro hmem; exact absurd (Finset.mem_attach _ ht_sub) hmem
        · intro i _ hi
          simp only [d, typeIIIBasis_apply]
          by_cases hit : (i : ℕ) + 1 < (t : ℕ)
          · have hi_eq : i = ⟨(i : ℕ), lt_trans (Nat.lt_succ_self i.1) (lt_trans hit t.2)⟩ :=
              Fin.ext rfl
            rw [hi_eq, typeIIIVec_zero_lie_step_lt h t hit, ← typeIIIBasis_apply,
              (typeIIIBasis b α t).repr_self,
              Finsupp.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), mul_zero]
          · by_cases hi_pred : (i : ℕ) + 1 = (t : ℕ)
            · have hi_eq : i = ⟨(t : ℕ) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hi_eq, typeIIIVec_zero_lie_pred_t h t ht h_zero ht_ne, map_zero,
                Finsupp.zero_apply, mul_zero]
            · have hjt : (t : ℕ) ≤ (i : ℕ) := by omega
              have hj_last : (i : ℕ) + 1 < n := by
                have hne : (i : ℕ) ≠ n - 1 := fun hv ↦ hi (Fin.ext hv)
                have := i.2; omega
              have hi_eq : i = ⟨(i : ℕ), Nat.lt_of_succ_lt hj_last⟩ := Fin.ext rfl
              rw [hi_eq, typeIIIVec_zero_lie_ge_step h t hjt hj_last, ← typeIIIBasis_apply,
                (typeIIIBasis b α t).repr_self,
                Finsupp.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hterm_zero : ∀ (j r : Fin n), (r : ℕ) + 1 ≠ (j : ℕ) →
          d.repr x r * d.repr ⁅d ⟨0, h.hn⟩, d r⁆ j = 0 := by
        intro j r hrj
        simp only [d, typeIIIBasis_apply]
        by_cases hrt : (r : ℕ) + 1 < (t : ℕ)
        · have hr_eq : r = ⟨(r : ℕ), lt_trans (Nat.lt_succ_self r.1) (lt_trans hrt t.2)⟩ :=
            Fin.ext rfl
          rw [hr_eq, typeIIIVec_zero_lie_step_lt h t hrt, ← typeIIIBasis_apply,
            (typeIIIBasis b α t).repr_self,
            Finsupp.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), mul_zero]
        · by_cases hr_pred : (r : ℕ) + 1 = (t : ℕ)
          · have hr_eq : r = ⟨(t : ℕ) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hr_eq, typeIIIVec_zero_lie_pred_t h t ht h_zero ht_ne, map_zero,
              Finsupp.zero_apply, mul_zero]
          · have hr_ge : (t : ℕ) ≤ (r : ℕ) := by omega
            by_cases hr_last : (r : ℕ) + 1 < n
            · have hr_eq : r = ⟨(r : ℕ), Nat.lt_of_succ_lt hr_last⟩ := Fin.ext rfl
              rw [hr_eq, typeIIIVec_zero_lie_ge_step h t hr_ge hr_last, ← typeIIIBasis_apply,
                (typeIIIBasis b α t).repr_self,
                Finsupp.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), mul_zero]
            · have hr_eq : r = ⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩ :=
                Fin.ext (by dsimp; have := r.2; omega)
              rw [hr_eq, ht_coord0, zero_mul]
      have hcoord_zero : ∀ i : Fin n, ¬ ((t : ℕ) - (k + 1) ≤ (i : ℕ) ∧ (i : ℕ) < (t : ℕ)) →
          d.repr x i = 0 := by
        intro i hi
        by_cases hit : (i : ℕ) < (t : ℕ)
        · have hi_lt : (i : ℕ) < (t : ℕ) - (k + 1) := by omega
          have hi1_lt : (i : ℕ) + 1 < (t : ℕ) - k := by omega
          have hi1_lt_t : (i : ℕ) + 1 < (t : ℕ) := by omega
          have hi1_lt_n : (i : ℕ) + 1 < n := lt_trans hi1_lt_t t.2
          let j : Fin n := ⟨(i : ℕ) + 1, hi1_lt_n⟩
          have hj0 := hcoord_prev j (by dsimp [j]; omega)
          change (Finsupp.applyAddHom j) (d.repr ⁅d ⟨0, h.hn⟩, x⁆) = 0 at hj0
          rw [h0x_expand, map_sum, map_sum] at hj0
          simp_rw [map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul] at hj0
          rw [Finset.sum_eq_single i] at hj0
          · have hi_eq : i = ⟨(i : ℕ), lt_trans (Nat.lt_succ_self i.1) (lt_trans hi1_lt_t t.2)⟩ :=
              Fin.ext rfl
            rw [hi_eq, typeIIIBasis_apply, typeIIIBasis_apply,
              typeIIIVec_zero_lie_step_lt h t hi1_lt_t, ← typeIIIBasis_apply,
              (typeIIIBasis b α t).repr_self, Finsupp.single_eq_same, mul_one] at hj0
            exact hj0
          · intro r _ hr
            exact hterm_zero j r (by dsimp [j]; intro hv; exact hr (Fin.ext (Nat.succ.inj hv)))
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · have hi_ge : (t : ℕ) ≤ (i : ℕ) := Nat.not_lt.mp hit
          by_cases hi_last : (i : ℕ) + 1 < n
          · let j : Fin n := ⟨(i : ℕ) + 1, hi_last⟩
            have hj0 := hcoord_prev j (by dsimp [j]; omega)
            change (Finsupp.applyAddHom j) (d.repr ⁅d ⟨0, h.hn⟩, x⁆) = 0 at hj0
            rw [h0x_expand, map_sum, map_sum] at hj0
            simp_rw [map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul] at hj0
            rw [Finset.sum_eq_single i] at hj0
            · have hi_eq : i = ⟨(i : ℕ), Nat.lt_of_succ_lt hi_last⟩ := Fin.ext rfl
              rw [hi_eq, typeIIIBasis_apply, typeIIIBasis_apply,
                typeIIIVec_zero_lie_ge_step h t hi_ge hi_last, ← typeIIIBasis_apply,
                (typeIIIBasis b α t).repr_self, Finsupp.single_eq_same, mul_one] at hj0
              exact hj0
            · intro r _ hr
              exact hterm_zero j r (by dsimp [j]; intro hv; exact hr (Fin.ext (Nat.succ.inj hv)))
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · have hi_eq : i = ⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩ :=
              Fin.ext (by dsimp; have := i.2; omega)
            rw [hi_eq]; exact ht_coord0
      rw [← d.sum_repr x]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hi : (t : ℕ) - (k + 1) ≤ (i : ℕ) ∧ (i : ℕ) < (t : ℕ)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi.1, hi.2, rfl⟩)
      · rw [hcoord_zero i hi, zero_smul]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi1, hit, rfl⟩
      change d i ∈ (upperCentralSeries F L ↑(k + 1)).toSubmodule
      rw [LeftLeibnizIdeal.mem_toSubmodule, Nat.cast_add, Nat.cast_one,
        mem_upperCentralSeries_add_one_iff]
      refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
      · have hy_decomp : y = d.repr y ⟨0, h.hn⟩ • d ⟨0, h.hn⟩ +
            (y - d.repr y ⟨0, h.hn⟩ • d ⟨0, h.hn⟩) := (add_sub_cancel _ _).symm
        have hrem_der : y - d.repr y ⟨0, h.hn⟩ • d ⟨0, h.hn⟩ ∈ derivedIdeal F L := by
          have h0 : y - d.repr y ⟨0, h.hn⟩ • d ⟨0, h.hn⟩ =
              ∑ j ∈ Finset.univ.erase ⟨0, h.hn⟩, d.repr y j • d j :=
            (eq_sub_of_add_eq'
              ((Finset.add_sum_erase Finset.univ (fun j ↦ d.repr y j • d j)
                (Finset.mem_univ ⟨0, h.hn⟩)).trans (d.sum_repr y))).symm
          rw [h0, ← LeftLeibnizIdeal.mem_toSubmodule]
          refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
          have hj0 : 0 < (j : ℕ) := by
            have hne : (j : ℕ) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
            omega
          rw [typeIIIBasis_apply]
          exact typeIIIVec_mem_derivedIdeal h t hj0
        rw [hy_decomp, LeftLeibnizRing.add_lie,
          IsCyclicLeibnizBasis.derivedIdeal_lie_eq_zero h hrem_der _, add_zero,
          LeftLeibnizAlgebra.smul_lie]
        refine Submodule.smul_mem _ _ ?_
        simp only [d, typeIIIBasis_apply]
        by_cases hi_last : (i : ℕ) + 1 < (t : ℕ)
        · have hi_eq : i = ⟨(i : ℕ), lt_trans (Nat.lt_succ_self i.1) (lt_trans hi_last t.2)⟩ :=
            Fin.ext rfl
          rw [hi_eq, typeIIIVec_zero_lie_step_lt h t hi_last, ih]
          exact Submodule.subset_span ⟨⟨(i : ℕ) + 1, lt_trans hi_last t.2⟩,
            by dsimp; omega, hi_last, typeIIIBasis_apply b α t _⟩
        · have hi_eq : i = ⟨(t : ℕ) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi_eq, typeIIIVec_zero_lie_pred_t h t ht h_zero ht_ne]
          exact zero_mem _
      · rw [typeIIIBasis_apply, typeIIIVec_pos_lie h t (by omega)]
        exact zero_mem _

/-- In type (III), `[U, U]` equals the `((t : ℕ) - 1)`-th term of the upper central series
(Section 5, line 706). -/
theorem typeIIIDerivedUIdeal_eq_upperCentralSeries (h : IsCyclicLeibnizBasis b α) (t : Fin n)
    (ht : 2 ≤ (t : ℕ)) (h_zero : ∀ j : Fin n, (j : ℕ) < t → α j = 0) (ht_ne : α t ≠ 0) :
    (typeIIIDerivedUIdeal h t ht h_zero ht_ne).toSubmodule =
      (upperCentralSeries F L (((t : ℕ) - 1 : ℕ) : Ordinal.{v})).toSubmodule := by
  rw [typeIII_upperCentralSeries_eq_span h t ht h_zero ht_ne ((t : ℕ) - 1) le_rfl]
  dsimp [typeIIIDerivedUIdeal]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi1, hit, rfl⟩
    exact ⟨i, by omega, hit, rfl⟩
  · rintro ⟨i, hi1, hit, rfl⟩
    exact ⟨i, by omega, hit, rfl⟩

end TypeThreeIdeals

end Papers.arxiv_2108_06794

end
