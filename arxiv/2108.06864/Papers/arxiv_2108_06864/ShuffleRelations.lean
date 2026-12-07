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

public import Papers.arxiv_2108_06864.DeterminantalRelations

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Generating-Sum Inversion and Shuffle Straightening Relations

Four-subset generating sums, binomial-matrix inversion, and the general $(p, q)$ shuffle and
permutation straightening relations in $\mathfrak{R}[h + 1]$ under standard Lean axioms:

1. **Generating sums $\mathcal{F}^k_l$ and binomial-matrix inversion**: four-subset generating sums
   `relSumF`, their $\bar\partial^m$ action (`arcBPartial_relSumF`), degree-$0$ vanishing modulo
   $\mathfrak{R}[n + 1]$ (`relSumF_zero_mem_arcMinorIdeal`), unimodularity of the shifted binomial
   matrix, and linear-combination existence in $\mathfrak{R}[n + 1]$
   (`exists_coeff_sum_relSumF_mem_arcMinorIdeal`).
2. **Signed minor derivatives, shuffles, and $(p, q)$ straightening relations**: signed minor
   derivatives `evalSignedMinor` and their link to `ArcMinorSeq.eval`
   (`evalSignedMinor_eq_sign_smul_eval`, `evalSignedMinor_eq_zero_or_sign_smul_eval`),
   $(i_1, i_2)$-shuffles (`IsShuffle`), row/column splice maps (`shufflePool`,
   `shuffleRowUpper`, `shuffleRowLower`), factorial multiplicity
   (`perm_sum_eq_factorial_smul_shuffle_sum`), and both the integral shuffle relation
   (`exists_coeff_shuffle_mem_arcMinorIdeal`) and the rational $\frac{1}{i_1!i_2!j_1!j_2!}$
   permutation relation (`exists_coeff_perm_mem_arcMinorIdeal_rat`) in $\mathfrak{R}[h + 1]$.

## Main declarations

- `Papers.«arxiv-2108.06864».relSumF`, `Papers.«arxiv-2108.06864».arcBPartial_relSumF`,
  `Papers.«arxiv-2108.06864».relSumF_zero_mem_arcMinorIdeal`,
  `Papers.«arxiv-2108.06864».exists_coeff_sum_relSumF_mem_arcMinorIdeal`
- `Papers.«arxiv-2108.06864».evalSignedMinor`,
  `Papers.«arxiv-2108.06864».evalSignedMinor_eq_sign_smul_eval`,
  `Papers.«arxiv-2108.06864».evalSignedMinor_eq_zero_or_sign_smul_eval`,
  `Papers.«arxiv-2108.06864».IsShuffle`, `Papers.«arxiv-2108.06864».shufflePool`,
  `Papers.«arxiv-2108.06864».shuffleRowUpper`, `Papers.«arxiv-2108.06864».shuffleRowLower`,
  `Papers.«arxiv-2108.06864».perm_sum_eq_factorial_smul_shuffle_sum`,
  `Papers.«arxiv-2108.06864».exists_coeff_shuffle_mem_arcMinorIdeal`,
  `Papers.«arxiv-2108.06864».exists_coeff_perm_mem_arcMinorIdeal_rat`

## Source correspondence

- Andrew R. Linshaw and Bailin Song, *Standard monomials and invariant theory for arc spaces I:
  general linear group*, `arXiv:2108.06864v4`:
  - Subsection 2.7 (`lem:fullrelation0`, `eqn: relation4'`, `eqn: relation4`, Remark 2.9; note
    line 378 has a minor index-letter slip writing $v_{i_1}, \dots, v_1, v'_{i_2}, \dots, v'_1$
    for $v_1, \dots, v_{j_1}, v'_1, \dots, v'_{j_2}$ as displayed in (2.4), and `h' ≤ h` and
    `k₀ ≤ m` are omitted in `exists_coeff_shuffle_mem_arcMinorIdeal` /
    `exists_coeff_perm_mem_arcMinorIdeal_rat` since the proof holds for all `h, h', k₀, m : ℕ`):
    `evalSignedMinor`, `evalSignedMinor_eq_sign_smul_eval`,
    `evalSignedMinor_eq_zero_or_sign_smul_eval`, `IsShuffle`, `shufflePool`,
    `shuffleRowUpper`, `shuffleRowLower`, `perm_sum_eq_factorial_smul_shuffle_sum`,
    `exists_coeff_shuffle_mem_arcMinorIdeal`, `exists_coeff_perm_mem_arcMinorIdeal_rat`.
  - Section 6 (`sec:proof1.2`, `eqn:partialF`, `lem:relation4`, `lem:fullrelation`; note in
    Lemmas 6.4–6.5 the cardinality bounds $|L_0| + |L_1|, |K_0| + |K_1| \le s - n$ are dropped
    since the sums vanish identically when exceeded, allowing direct application to Lemma 2.8 even
    when $i_1 + i_2 < h$ or $j_1 + j_2 < h$): `relSumF`, `arcBPartial_relSumF`,
    `relSumF_zero_mem_arcMinorIdeal`, `exists_coeff_sum_relSumF_mem_arcMinorIdeal`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2108_06864

open scoped Matrix Function

/-! ### 1. Generating sums `relSumF` and binomial-matrix inversion -/

section GeneratingSums

/-- Four-subset generating sum
$\mathcal{F}^k_l(L_0, L_1, K_0, K_1, n) =
\sum_{L_0 \subseteq N \subseteq L_1^c,\, |N| = n}
\sum_{K_0 \subseteq J \subseteq K_1^c,\, |J| = n}
\epsilon(N, J)\,\bar\partial^l \mathcal{A}(N, J)\,\bar\partial^{k - l}\mathcal{A}(N^c, J^c)$. -/
noncomputable def relSumF (R : Type*) [CommRing R] (s : ℕ)
    (L₀ L₁ K₀ K₁ : Finset (Fin s)) (n k l : ℕ) : ArcMatPoly R s s :=
  ∑ N ∈ (L₁ᶜ.powersetCard n).filter (L₀ ⊆ ·),
    ∑ J ∈ (K₁ᶜ.powersetCard n).filter (K₀ ⊆ ·),
      laplaceSign N J •
        (arcBPartial R s s l (setMinorPoly R s N J) *
          arcBPartial R s s (k - l) (setMinorPoly R s Nᶜ Jᶜ))

/-- Definitional unfolding of `relSumF`. -/
theorem relSumF_def (R : Type*) [CommRing R] (s : ℕ)
    (L₀ L₁ K₀ K₁ : Finset (Fin s)) (n k l : ℕ) :
    relSumF R s L₀ L₁ K₀ K₁ n k l =
      ∑ N ∈ (L₁ᶜ.powersetCard n).filter (L₀ ⊆ ·),
        ∑ J ∈ (K₁ᶜ.powersetCard n).filter (K₀ ⊆ ·),
          laplaceSign N J •
            (arcBPartial R s s l (setMinorPoly R s N J) *
              arcBPartial R s s (k - l) (setMinorPoly R s Nᶜ Jᶜ)) := by rfl

/-- Action of $\bar\partial^m$ on `relSumF`: for $l \le k$,
$\bar\partial^m \mathcal{F}^k_l = \sum_{a = 0}^m \binom{l+a}{l}\binom{k+m-l-a}{k-l}
\mathcal{F}^{k+m}_{l+a}$. -/
theorem arcBPartial_relSumF (R : Type*) [CommRing R] {s : ℕ}
    (L₀ L₁ K₀ K₁ : Finset (Fin s)) (n : ℕ) {k l : ℕ} (hlk : l ≤ k) (m : ℕ) :
    arcBPartial R s s m (relSumF R s L₀ L₁ K₀ K₁ n k l) =
      ∑ a ∈ Finset.range (m + 1),
        ((l + a).choose l * (k + m - l - a).choose (k - l)) •
          relSumF R s L₀ L₁ K₀ K₁ n (k + m) (l + a) := by
  rw [relSumF_def, map_sum]
  have hterm : ∀ N J : Finset (Fin s),
      arcBPartial R s s m (laplaceSign N J •
        (arcBPartial R s s l (setMinorPoly R s N J) *
          arcBPartial R s s (k - l) (setMinorPoly R s Nᶜ Jᶜ))) =
        ∑ a ∈ Finset.range (m + 1),
          ((l + a).choose l * (k + m - l - a).choose (k - l)) •
            (laplaceSign N J •
              (arcBPartial R s s (l + a) (setMinorPoly R s N J) *
                arcBPartial R s s (k + m - (l + a)) (setMinorPoly R s Nᶜ Jᶜ))) := fun N J ↦ by
    rw [Units.smul_def, map_zsmul, arcBPartial_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [isIterative_arcBPartial R s s a l, isIterative_arcBPartial R s s (m - a) (k - l),
      show a + l = l + a by omega,
      show (l + a).choose a = (l + a).choose l from Nat.choose_symm_add.symm,
      show m - a + (k - l) = k + m - l - a by omega,
      show (k + m - l - a).choose (m - a) = (k + m - l - a).choose (k - l) by
        rw [show k + m - l - a = (k - l) + (m - a) by omega]; exact Nat.choose_symm_add.symm,
      show k + m - (l + a) = k + m - l - a by omega,
      ← Units.smul_def, smul_mul_smul_comm, Units.smul_def, Units.smul_def,
      zsmul_eq_mul, zsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
    ring
  simp_rw [map_sum, hterm]
  trans ∑ N ∈ (L₁ᶜ.powersetCard n).filter (L₀ ⊆ ·), ∑ a ∈ Finset.range (m + 1),
      ∑ J ∈ (K₁ᶜ.powersetCard n).filter (K₀ ⊆ ·),
        ((l + a).choose l * (k + m - l - a).choose (k - l)) •
          (laplaceSign N J • (arcBPartial R s s (l + a) (setMinorPoly R s N J) *
            arcBPartial R s s (k + m - (l + a)) (setMinorPoly R s Nᶜ Jᶜ)))
  · exact Finset.sum_congr rfl fun N _ ↦ Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [relSumF_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun N _ ↦ (Finset.smul_sum).symm

private lemma powersetCard_filter_erase_partition {s n : ℕ} {U₀ U₁ : Finset (Fin s)}
    {x₀ : Fin s} (hx₀ : x₀ ∈ U₀) {M : Type*} [AddCommGroup M] (f : Finset (Fin s) → M) :
    ∑ S ∈ (U₁ᶜ.powersetCard n).filter (U₀ ⊆ ·), f S =
      (∑ S ∈ (U₁ᶜ.powersetCard n).filter (U₀.erase x₀ ⊆ ·), f S) -
        ∑ S ∈ ((insert x₀ U₁)ᶜ.powersetCard n).filter (U₀.erase x₀ ⊆ ·), f S := by
  rw [eq_sub_iff_add_eq,
    ← Finset.sum_filter_add_sum_filter_not ((U₁ᶜ.powersetCard n).filter (U₀.erase x₀ ⊆ ·))
      (fun S ↦ x₀ ∈ S)]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S; symm
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun x hx ↦ ?_⟩
      by_cases hxx : x = x₀
      · exact hxx ▸ h3
      · exact h2 (Finset.mem_erase.mpr ⟨hxx, hx⟩)
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, (Finset.erase_subset x₀ U₀).trans h2⟩, h2 hx₀⟩
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S; symm
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_powersetCard, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨⟨hSU₁, hSc⟩, hU₀'⟩, hx₀S⟩
      refine ⟨⟨fun x hxS ↦ Finset.mem_compl.mpr fun hxins ↦ ?_, hSc⟩, hU₀'⟩
      rcases Finset.mem_insert.mp hxins with rfl | hxU₁
      · exact hx₀S hxS
      · exact Finset.mem_compl.mp (hSU₁ hxS) hxU₁
    · rintro ⟨⟨hSins, hSc⟩, hU₀'⟩
      refine ⟨⟨⟨fun x hxS ↦ Finset.mem_compl.mpr fun hxU₁ ↦
        Finset.mem_compl.mp (hSins hxS) (Finset.mem_insert_of_mem hxU₁), hSc⟩, hU₀'⟩,
        fun hx₀S ↦ Finset.mem_compl.mp (hSins hx₀S) (Finset.mem_insert_self x₀ U₁)⟩

/-- For $L_0 \cap L_1 = \emptyset = K_0 \cap K_1$ and
$l + |L_0| + |L_1| + |K_0| + |K_1| + 1 \le 2(s - n)$,
$\mathcal{F}^l_0(L_0, L_1, K_0, K_1, n) \in \mathfrak{R}[n + 1]$. -/
theorem relSumF_zero_mem_arcMinorIdeal {R : Type*} [CommRing R] {s : ℕ}
    {L₀ L₁ K₀ K₁ : Finset (Fin s)} (hL : Disjoint L₀ L₁) (hK : Disjoint K₀ K₁)
    {n l : ℕ} (hl : l + L₀.card + L₁.card + K₀.card + K₁.card + 1 ≤ 2 * (s - n)) :
    relSumF R s L₀ L₁ K₀ K₁ n l 0 ∈ arcMinorIdeal R s s (n + 1) := by
  suffices h : ∀ (c : ℕ) {L₀ L₁ K₀ K₁ : Finset (Fin s)},
      L₀.card + K₀.card = c → Disjoint L₀ L₁ → Disjoint K₀ K₁ →
      l + L₀.card + L₁.card + K₀.card + K₁.card + 1 ≤ 2 * (s - n) →
      relSumF R s L₀ L₁ K₀ K₁ n l 0 ∈ arcMinorIdeal R s s (n + 1) from
    h _ rfl hL hK hl
  intro c
  induction c with
  | zero =>
    intro L₀ L₁ K₀ K₁ hc _ _ hbound
    have hL₀ : L₀ = ∅ := Finset.card_eq_zero.mp (by omega)
    have hK₀ : K₀ = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hL₀ hK₀
    have hbound' : l + L₁.card + K₁.card + 1 ≤ 2 * (s - n) := by
      simp only [Finset.card_empty, add_zero] at hbound; omega
    have heq : relSumF R s ∅ L₁ ∅ K₁ n l 0 =
        ∑ N ∈ L₁ᶜ.powersetCard n, ∑ J ∈ K₁ᶜ.powersetCard n,
          laplaceSign N J •
            (setMinorPoly R s N J * arcBPartial R s s l (setMinorPoly R s Nᶜ Jᶜ)) := by
      rw [relSumF_def, Finset.filter_eq_self.mpr fun _ _ ↦ Finset.empty_subset _,
        Finset.filter_eq_self.mpr fun _ _ ↦ Finset.empty_subset _]
      simp only [arcBPartial_zero, Nat.sub_zero]
    rw [heq]
    exact sum_laplaceSign_setMinorPoly_mul_arcBPartial_mem_arcMinorIdeal L₁ K₁ hbound'
  | succ c ih =>
    intro L₀ L₁ K₀ K₁ hc hL hK hbound
    by_cases hLne : L₀.Nonempty
    · rcases hLne with ⟨i₀, hi₀⟩
      have hi₀L₁ : i₀ ∉ L₁ := Finset.disjoint_left.mp hL hi₀
      have hcardL₀' : (L₀.erase i₀).card + 1 = L₀.card := Finset.card_erase_add_one hi₀
      have hcardIns : (insert i₀ L₁).card = L₁.card + 1 := Finset.card_insert_of_notMem hi₀L₁
      have hsplit : relSumF R s L₀ L₁ K₀ K₁ n l 0 =
          relSumF R s (L₀.erase i₀) L₁ K₀ K₁ n l 0 -
            relSumF R s (L₀.erase i₀) (insert i₀ L₁) K₀ K₁ n l 0 := by
        rw [relSumF_def, relSumF_def, relSumF_def]
        exact powersetCard_filter_erase_partition hi₀ _
      rw [hsplit]
      have hdisj1 : Disjoint (L₀.erase i₀) L₁ :=
        Finset.disjoint_of_subset_left (Finset.erase_subset i₀ L₀) hL
      exact Submodule.sub_mem _ (ih (by omega) hdisj1 hK (by omega))
        (ih (by omega) (Finset.disjoint_insert_right.mpr ⟨Finset.notMem_erase i₀ L₀, hdisj1⟩)
          hK (by omega))
    · rw [Finset.not_nonempty_iff_eq_empty] at hLne
      subst hLne
      have hc' : K₀.card = c + 1 := by simp only [Finset.card_empty, zero_add] at hc; exact hc
      rcases Finset.card_pos.mp (by omega : 0 < K₀.card) with ⟨j₀, hj₀⟩
      have hj₀K₁ : j₀ ∉ K₁ := Finset.disjoint_left.mp hK hj₀
      have hcardK₀' : (K₀.erase j₀).card + 1 = K₀.card := Finset.card_erase_add_one hj₀
      have hcardIns : (insert j₀ K₁).card = K₁.card + 1 := Finset.card_insert_of_notMem hj₀K₁
      have hsplit : relSumF R s ∅ L₁ K₀ K₁ n l 0 =
          relSumF R s ∅ L₁ (K₀.erase j₀) K₁ n l 0 -
            relSumF R s ∅ L₁ (K₀.erase j₀) (insert j₀ K₁) n l 0 := by
        rw [relSumF_def, relSumF_def, relSumF_def, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun N _ ↦ powersetCard_filter_erase_partition hj₀ _
      rw [hsplit]
      have hdisjK1 : Disjoint (K₀.erase j₀) K₁ :=
        Finset.disjoint_of_subset_left (Finset.erase_subset j₀ K₀) hK
      have hbound0 : l + L₁.card + K₀.card + K₁.card + 1 ≤ 2 * (s - n) := by
        simp only [Finset.card_empty, add_zero] at hbound; omega
      exact Submodule.sub_mem _
        (ih (by simp only [Finset.card_empty, zero_add]; omega)
          (Finset.disjoint_empty_left L₁) hdisjK1 (by simp only [Finset.card_empty]; omega))
        (ih (by simp only [Finset.card_empty, zero_add]; omega)
          (Finset.disjoint_empty_left L₁)
          (Finset.disjoint_insert_right.mpr ⟨Finset.notMem_erase j₀ K₀, hdisjK1⟩)
          (by simp only [Finset.card_empty]; omega))

private lemma isUnit_det_choose_matrix {N l₀ : ℕ} (hlN : l₀ ≤ N) :
    IsUnit (Matrix.of fun i j : Fin (l₀ + 1) ↦ (((N - (i : ℕ)).choose (j : ℕ) : ℕ) : ℤ)).det := by
  let B := N - l₀
  let P : Matrix (Fin (l₀ + 1)) (Fin (l₀ + 1)) ℤ :=
    Matrix.of fun i t ↦ (((l₀ - (i : ℕ)).choose (t : ℕ) : ℕ) : ℤ)
  let U : Matrix (Fin (l₀ + 1)) (Fin (l₀ + 1)) ℤ :=
    Matrix.of fun t j ↦ if (t : ℕ) ≤ (j : ℕ) then ((B.choose ((j : ℕ) - (t : ℕ)) : ℕ) : ℤ) else 0
  have hC : (Matrix.of fun i j : Fin (l₀ + 1) ↦ (((N - (i : ℕ)).choose (j : ℕ) : ℕ) : ℤ)) =
      P * U := by
    ext i j
    have hi : (i : ℕ) ≤ l₀ := Nat.lt_succ_iff.mp i.2
    have hj : (j : ℕ) ≤ l₀ := Nat.lt_succ_iff.mp j.2
    have hNi : N - (i : ℕ) = (l₀ - (i : ℕ)) + B := by omega
    simp only [Matrix.of_apply, Matrix.mul_apply, P, U, hNi]
    rw [Nat.add_choose_eq, Nat.cast_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun t : Fin (l₀ + 1) ↦ (t : ℕ) ≤ (j : ℕ))]
    have hzero : ∑ t ∈ Finset.univ.filter (fun t : Fin (l₀ + 1) ↦ ¬ (t : ℕ) ≤ (j : ℕ)),
        (((l₀ - (i : ℕ)).choose (t : ℕ) : ℕ) : ℤ) *
          (if (t : ℕ) ≤ (j : ℕ) then ((B.choose ((j : ℕ) - (t : ℕ)) : ℕ) : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2]
    rw [hzero, add_zero]
    symm
    refine Finset.sum_nbij (fun t ↦ ((t : ℕ), (j : ℕ) - (t : ℕ)))
      (fun t ht ↦ Finset.mem_antidiagonal.mpr (by have := (Finset.mem_filter.mp ht).2; omega))
      (fun t₁ _ t₂ _ h ↦ Fin.ext (Prod.mk.inj h).1)
      (fun ab hab ↦ ?_) (fun t ht ↦ ?_)
    · have hab' : ab.1 + ab.2 = (j : ℕ) := Finset.mem_antidiagonal.mp hab
      exact ⟨⟨ab.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Prod.ext rfl (by dsimp; omega)⟩
    · have htj : (t : ℕ) ≤ (j : ℕ) := (Finset.mem_filter.mp ht).2
      simp [htj, Nat.cast_mul]
  let L : Matrix (Fin (l₀ + 1)) (Fin (l₀ + 1)) ℤ :=
    Matrix.of fun i t ↦ (((i : ℕ).choose (t : ℕ) : ℕ) : ℤ)
  have hU_tri : U.IsUpperTriangular := fun a b hab ↦ by
    simp only [U, Matrix.of_apply]
    have : (b : ℕ) < (a : ℕ) := hab; rw [ite_eq_right_iff.mpr (by omega)]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    exact Finset.prod_eq_one fun t _ ↦ by simp [U]
  have hL_tri : L.IsLowerTriangular := fun a b hab ↦ by
    have hab' : (a : ℕ) < (b : ℕ) := hab
    simp [L, Nat.choose_eq_zero_of_lt hab']
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    exact Finset.prod_eq_one fun i _ ↦ by simp [L]
  have hP_eq : P = L.submatrix Fin.revPerm id := by
    ext i t
    simp only [P, L, Matrix.submatrix_apply, Matrix.of_apply, id_eq, Fin.revPerm_apply, Fin.val_rev]
    congr 2; omega
  rw [hC, hP_eq, Matrix.det_mul, Matrix.det_permute, hL_det, hU_det, mul_one, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (l₀ + 1)))) with
    hs | hs <;> simp [hs]

/-- For $L_0 \cap L_1 = \emptyset = K_0 \cap K_1$,
$l_0 + |L_0| + |L_1| + |K_0| + |K_1| + 1 \le 2(s - n)$, and $k_0 + l_0 \le m$, any prescribed
integer values on $k_0 \le k \le k_0 + l_0$ extend to $a_0, \dots, a_m \in \mathbb{Z}$ with
$\sum_{k = 0}^m a_k \mathcal{F}^m_k(L_0, L_1, K_0, K_1, n) \in \mathfrak{R}[n + 1]$. -/
theorem exists_coeff_sum_relSumF_mem_arcMinorIdeal {R : Type*} [CommRing R] {s : ℕ}
    {L₀ L₁ K₀ K₁ : Finset (Fin s)} (hL : Disjoint L₀ L₁) (hK : Disjoint K₀ K₁)
    {n m k₀ l₀ : ℕ} (hl₀ : l₀ + L₀.card + L₁.card + K₀.card + K₁.card + 1 ≤ 2 * (s - n))
    (hk₀m : k₀ + l₀ ≤ m) (a₀ : ℕ → ℤ) :
    ∃ a : ℕ → ℤ, (∀ k : ℕ, k₀ ≤ k → k ≤ k₀ + l₀ → a k = a₀ k) ∧
      ∑ k ∈ Finset.range (m + 1), a k • relSumF R s L₀ L₁ K₀ K₁ n m k ∈
        arcMinorIdeal R s s (n + 1) := by
  let C : Matrix (Fin (l₀ + 1)) (Fin (l₀ + 1)) ℤ :=
    Matrix.of fun i j ↦ (((m - k₀ - (i : ℕ)).choose (j : ℕ) : ℕ) : ℤ)
  have hdet : IsUnit C.det := isUnit_det_choose_matrix (by omega)
  let B : Matrix (Fin (l₀ + 1)) (Fin (l₀ + 1)) ℤ := C⁻¹
  have hCB : C * B = 1 := Matrix.mul_nonsing_inv C hdet
  let a : ℕ → ℤ := fun k ↦
    ∑ l : Fin (l₀ + 1), ∑ j : Fin (l₀ + 1),
      (((m - k).choose (l : ℕ) : ℕ) : ℤ) * B l j * a₀ (k₀ + (j : ℕ))
  refine ⟨a, fun k hk₁ hk₂ ↦ ?_, ?_⟩
  · let i : Fin (l₀ + 1) := ⟨k - k₀, by omega⟩
    have hki : k = k₀ + (i : ℕ) := by dsimp [i]; omega
    have hmk : m - k = m - k₀ - (i : ℕ) := by omega
    dsimp only [a]
    rw [Finset.sum_comm]
    have hrow : ∀ j : Fin (l₀ + 1),
        (∑ l : Fin (l₀ + 1), (((m - k).choose (l : ℕ) : ℕ) : ℤ) * B l j * a₀ (k₀ + (j : ℕ))) =
          (C * B) i j * a₀ (k₀ + (j : ℕ)) := fun j ↦ by
      rw [← Finset.sum_mul, Matrix.mul_apply, hmk]; rfl
    simp_rw [hrow, hCB, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, ← hki]
  · have hlin : ∀ l : Fin (l₀ + 1),
        (∑ k ∈ Finset.range (m + 1),
          (((m - k).choose (l : ℕ) : ℕ) : ℤ) • relSumF R s L₀ L₁ K₀ K₁ n m k) ∈
          arcMinorIdeal R s s (n + 1) := fun l ↦ by
      have hlm : (l : ℕ) ≤ m := by have := l.2; omega
      have h0 := relSumF_zero_mem_arcMinorIdeal (R := R) (n := n) (l := (l : ℕ)) hL hK
        (by have := l.2; omega)
      have hact := arcBPartial_mem_arcMinorIdeal (m - (l : ℕ)) h0
      rw [arcBPartial_relSumF R L₀ L₁ K₀ K₁ n (Nat.zero_le _) (m - (l : ℕ))] at hact
      have heq : (∑ k ∈ Finset.range (m + 1),
            (((m - k).choose (l : ℕ) : ℕ) : ℤ) • relSumF R s L₀ L₁ K₀ K₁ n m k) =
          ∑ k ∈ Finset.range (m - (l : ℕ) + 1),
            ((0 + k).choose 0 * ((l : ℕ) + (m - (l : ℕ)) - 0 - k).choose ((l : ℕ) - 0)) •
              relSumF R s L₀ L₁ K₀ K₁ n ((l : ℕ) + (m - (l : ℕ))) (0 + k) := by
        have hsub : Finset.range (m - (l : ℕ) + 1) ⊆ Finset.range (m + 1) :=
          Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub fun k hk hnot ↦ by
          have hlt : m - k < (l : ℕ) := by simp only [Finset.mem_range] at hk hnot; omega
          rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_smul]]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Nat.zero_add, Nat.choose_zero_right, one_mul, Nat.sub_zero,
          Nat.cast_smul_eq_nsmul]
        rw [show (l : ℕ) + (m - (l : ℕ)) = m by omega]
      rwa [heq]
    have hswap : (∑ k ∈ Finset.range (m + 1), a k • relSumF R s L₀ L₁ K₀ K₁ n m k) =
        ∑ l : Fin (l₀ + 1), ∑ j : Fin (l₀ + 1),
          (B l j * a₀ (k₀ + (j : ℕ))) •
            ∑ k ∈ Finset.range (m + 1),
              (((m - k).choose (l : ℕ) : ℕ) : ℤ) • relSumF R s L₀ L₁ K₀ K₁ n m k := by
      simp_rw [a, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (((m - k).choose (l : ℕ) : ℕ) : ℤ) * B l j * a₀ (k₀ + (j : ℕ)) =
        (B l j * a₀ (k₀ + (j : ℕ))) * (((m - k).choose (l : ℕ) : ℕ) : ℤ) by ring, mul_smul]
    rw [hswap]
    refine Submodule.sum_mem _ fun l _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
    rw [zsmul_eq_mul]
    exact Ideal.mul_mem_left _ _ (hlin l)

end GeneratingSums

/-! ### 2. Signed minor derivatives, shuffles, and $(p, q)$ straightening relations -/

section ShuffleStraightening

/-- Signed normalized minor derivative
$\bar\partial^k(u_h, \dots, u_1 \mid v_1, \dots, v_h) \in R[x^{(m)}_{ij}]$. -/
noncomputable def evalSignedMinor (R : Type*) [CommRing R] {p q h : ℕ}
    (k : ℕ) (u : Fin h → Fin p) (v : Fin h → Fin q) : ArcMatPoly R p q :=
  arcBPartial R p q k (minorPoly (R := R) u v)

/-- Definitional unfolding of `evalSignedMinor`. -/
theorem evalSignedMinor_def (R : Type*) [CommRing R] {p q h : ℕ}
    (k : ℕ) (u : Fin h → Fin p) (v : Fin h → Fin q) :
    evalSignedMinor R k u v = arcBPartial R p q k (minorPoly (R := R) u v) := by rfl

@[simp, grind =]
theorem map_evalSignedMinor {R S : Type*} [CommRing R] [CommRing S] {p q h : ℕ} (f : R →+* S)
    (k : ℕ) (u : Fin h → Fin p) (v : Fin h → Fin q) :
    MvPolynomial.map f (evalSignedMinor R k u v) = evalSignedMinor S k u v := by
  rw [evalSignedMinor_def, evalSignedMinor_def, map_arcBPartial, map_minorPoly]

/-- `evalSignedMinor` vanishes whenever `u` or `v` repeats an entry. -/
theorem evalSignedMinor_eq_zero_of_duplicate {R : Type*} [CommRing R] {p q h : ℕ}
    {u : Fin h → Fin p} {v : Fin h → Fin q} (k : ℕ)
    (hdup : ∃ i j : Fin h, i ≠ j ∧ (u i = u j ∨ v i = v j)) :
    evalSignedMinor R k u v = 0 :=
  arcBPartial_minorPoly_eq_zero_of_duplicate k hdup

/-- Signed permutation covariance of `evalSignedMinor`. -/
theorem evalSignedMinor_comp_perm {R : Type*} [CommRing R] {p q h : ℕ}
    (k : ℕ) (u : Fin h → Fin p) (v : Fin h → Fin q) (σ σ' : Equiv.Perm (Fin h)) :
    evalSignedMinor R k (u ∘ σ) (v ∘ σ') =
      (Equiv.Perm.sign σ * Equiv.Perm.sign σ') • evalSignedMinor R k u v :=
  arcBPartial_minorPoly_comp_perm u v k σ σ'

private lemma evalSignedMinor_comp_perm_left {R : Type*} [CommRing R] {p q h : ℕ}
    (k : ℕ) (u : Fin h → Fin p) (v : Fin h → Fin q) (σ : Equiv.Perm (Fin h)) :
    evalSignedMinor R k (u ∘ σ) v = Equiv.Perm.sign σ • evalSignedMinor R k u v := by
  simpa using evalSignedMinor_comp_perm (R := R) k u v σ (Equiv.refl _)

private lemma evalSignedMinor_comp_perm_right {R : Type*} [CommRing R] {p q h : ℕ}
    (k : ℕ) (u : Fin h → Fin p) (v : Fin h → Fin q) (σ' : Equiv.Perm (Fin h)) :
    evalSignedMinor R k u (v ∘ σ') = Equiv.Perm.sign σ' • evalSignedMinor R k u v := by
  simpa using evalSignedMinor_comp_perm (R := R) k u v (Equiv.refl _) σ'

@[simp, grind =]
theorem ArcMinorSeq.evalSignedMinor_eq_eval (R : Type*) [CommRing R] {p q : ℕ}
    (J : ArcMinorSeq p q) : evalSignedMinor R J.wt J.u J.v = J.eval R := by rfl

/-- When $1 \le h$ and $u, v$ are injective, `evalSignedMinor R k u v` equals
$\pm J.\mathrm{eval}\,R$ where $J \in \mathcal{J}$ is obtained by sorting $u$ and $v$. -/
theorem evalSignedMinor_eq_sign_smul_eval (R : Type*) [CommRing R] {p q h : ℕ}
    (hh : 1 ≤ h) (k : ℕ) {u : Fin h → Fin p} {v : Fin h → Fin q}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    evalSignedMinor R k u v =
      (Equiv.Perm.sign (sortPerm ⟨u, hu⟩) * Equiv.Perm.sign (sortPerm ⟨v, hv⟩)) •
        (ArcMinorSeq.mk h hh k (sortFinEmbedding ⟨u, hu⟩) (sortFinEmbedding ⟨v, hv⟩)).eval R := by
  let uEmb : Fin h ↪ Fin p := ⟨u, hu⟩
  let vEmb : Fin h ↪ Fin q := ⟨v, hv⟩
  have hu_eq : u = (sortFinEmbedding uEmb : Fin h → Fin p) ∘ (sortPerm uEmb).symm := by
    funext a
    exact (apply_sortPerm uEmb ((sortPerm uEmb).symm a)).symm.trans (by simp [uEmb]) |>.symm
  have hv_eq : v = (sortFinEmbedding vEmb : Fin h → Fin q) ∘ (sortPerm vEmb).symm := by
    funext a
    exact (apply_sortPerm vEmb ((sortPerm vEmb).symm a)).symm.trans (by simp [vEmb]) |>.symm
  conv_lhs => rw [evalSignedMinor_def, hu_eq, hv_eq, arcBPartial_minorPoly_comp_perm]
  rw [Equiv.Perm.sign_symm, Equiv.Perm.sign_symm]; rfl

/-- Dichotomy for `evalSignedMinor` when $1 \le h$: either $u$ or $v$ fails injectivity and
`evalSignedMinor` vanishes, or both are injective and `evalSignedMinor` equals
$\pm J.\mathrm{eval}\,R$. -/
theorem evalSignedMinor_eq_zero_or_sign_smul_eval (R : Type*) [CommRing R] {p q h : ℕ}
    (hh : 1 ≤ h) (k : ℕ) (u : Fin h → Fin p) (v : Fin h → Fin q) :
    ((¬ Function.Injective u ∨ ¬ Function.Injective v) ∧ evalSignedMinor R k u v = 0) ∨
      ∃ (hu : Function.Injective u) (hv : Function.Injective v),
        evalSignedMinor R k u v =
          (Equiv.Perm.sign (sortPerm ⟨u, hu⟩) * Equiv.Perm.sign (sortPerm ⟨v, hv⟩)) •
            (ArcMinorSeq.mk h hh k (sortFinEmbedding ⟨u, hu⟩)
              (sortFinEmbedding ⟨v, hv⟩)).eval R := by
  by_cases hu : Function.Injective u
  · by_cases hv : Function.Injective v
    · exact Or.inr ⟨hu, hv, evalSignedMinor_eq_sign_smul_eval R hh k hu hv⟩
    · rcases Function.not_injective_iff.mp hv with ⟨a, b, hab, hne⟩
      exact Or.inl ⟨Or.inr (Function.not_injective_iff.mpr ⟨a, b, hab, hne⟩),
        evalSignedMinor_eq_zero_of_duplicate k ⟨a, b, hne, Or.inr hab⟩⟩
  · rcases Function.not_injective_iff.mp hu with ⟨a, b, hab, hne⟩
    exact Or.inl ⟨Or.inl (Function.not_injective_iff.mpr ⟨a, b, hab, hne⟩),
      evalSignedMinor_eq_zero_of_duplicate k ⟨a, b, hne, Or.inl hab⟩⟩

/-- Predicate stating that $\sigma \in S_{i_1 + i_2}$ is an $(i_1, i_2)$-shuffle, i.e. strictly
increasing on the first $i_1$ and on the last $i_2$ indices. -/
def IsShuffle (i₁ i₂ : ℕ) (σ : Equiv.Perm (Fin (i₁ + i₂))) : Prop :=
  StrictMono (fun a : Fin i₁ ↦ σ (Fin.castAdd i₂ a)) ∧
    StrictMono (fun b : Fin i₂ ↦ σ (Fin.natAdd i₁ b))

@[simp, grind =]
theorem isShuffle_iff (i₁ i₂ : ℕ) (σ : Equiv.Perm (Fin (i₁ + i₂))) :
    IsShuffle i₁ i₂ σ ↔
      StrictMono (fun a : Fin i₁ ↦ σ (Fin.castAdd i₂ a)) ∧
        StrictMono (fun b : Fin i₂ ↦ σ (Fin.natAdd i₁ b)) := by rfl

/-- Decidability of `IsShuffle`. -/
instance instDecidablePredIsShuffle (i₁ i₂ : ℕ) : DecidablePred (IsShuffle i₁ i₂) :=
  fun σ ↦ decidable_of_iff _ (isShuffle_iff i₁ i₂ σ).symm

/-- Combined pool $(u_0, \dots, u_{i_1-1}, u'_0, \dots, u'_{i_2-1})$ of active indices. -/
def shufflePool {α : Type*} {i₁ i₂ h h' : ℕ} (hi₁ : i₁ ≤ h) (hi₂ : i₂ ≤ h')
    (u : Fin h → α) (u' : Fin h' → α) : Fin (i₁ + i₂) → α :=
  Fin.append (fun a : Fin i₁ ↦ u (Fin.castLE hi₁ a)) (fun b : Fin i₂ ↦ u' (Fin.castLE hi₂ b))

/-- Definitional unfolding of `shufflePool`. -/
theorem shufflePool_def {α : Type*} {i₁ i₂ h h' : ℕ} (hi₁ : i₁ ≤ h) (hi₂ : i₂ ≤ h')
    (u : Fin h → α) (u' : Fin h' → α) :
    shufflePool hi₁ hi₂ u u' =
      Fin.append (fun a : Fin i₁ ↦ u (Fin.castLE hi₁ a))
        (fun b : Fin i₂ ↦ u' (Fin.castLE hi₂ b)) := by rfl

@[simp, grind =]
theorem shufflePool_castAdd {α : Type*} {i₁ i₂ h h' : ℕ} (hi₁ : i₁ ≤ h) (hi₂ : i₂ ≤ h')
    (u : Fin h → α) (u' : Fin h' → α) (a : Fin i₁) :
    shufflePool hi₁ hi₂ u u' (Fin.castAdd i₂ a) = u (Fin.castLE hi₁ a) := by
  simp [shufflePool]

@[simp, grind =]
theorem shufflePool_natAdd {α : Type*} {i₁ i₂ h h' : ℕ} (hi₁ : i₁ ≤ h) (hi₂ : i₂ ≤ h')
    (u : Fin h → α) (u' : Fin h' → α) (b : Fin i₂) :
    shufflePool hi₁ hi₂ u u' (Fin.natAdd i₁ b) = u' (Fin.castLE hi₂ b) := by
  simp [shufflePool]

/-- Upper spliced tuple $(\sigma(u_1), \dots, \sigma(u_{i_1}), u_{i_1+1}, \dots, u_h)$ of length
$h$. -/
def shuffleRowUpper {α : Type*} {i₁ i₂ h h' : ℕ} (hi₁ : i₁ ≤ h) (hi₂ : i₂ ≤ h')
    (u : Fin h → α) (u' : Fin h' → α) (σ : Equiv.Perm (Fin (i₁ + i₂))) (a : Fin h) : α :=
  if ha : (a : ℕ) < i₁ then shufflePool hi₁ hi₂ u u' (σ (Fin.castAdd i₂ ⟨a, ha⟩)) else u a

/-- Definitional unfolding of `shuffleRowUpper`. -/
theorem shuffleRowUpper_def {α : Type*} {i₁ i₂ h h' : ℕ} (hi₁ : i₁ ≤ h) (hi₂ : i₂ ≤ h')
    (u : Fin h → α) (u' : Fin h' → α) (σ : Equiv.Perm (Fin (i₁ + i₂))) :
    shuffleRowUpper hi₁ hi₂ u u' σ = fun a : Fin h ↦
      if ha : (a : ℕ) < i₁ then shufflePool hi₁ hi₂ u u' (σ (Fin.castAdd i₂ ⟨a, ha⟩))
      else u a := by rfl

@[simp, grind =]
theorem shuffleRowUpper_of_lt {α : Type*} {i₁ i₂ h h' : ℕ} (hi₁ : i₁ ≤ h) (hi₂ : i₂ ≤ h')
    (u : Fin h → α) (u' : Fin h' → α) (σ : Equiv.Perm (Fin (i₁ + i₂)))
    {a : Fin h} (ha : (a : ℕ) < i₁) :
    shuffleRowUpper hi₁ hi₂ u u' σ a =
      shufflePool hi₁ hi₂ u u' (σ (Fin.castAdd i₂ ⟨a, ha⟩)) := by
  rw [shuffleRowUpper, dite_eq_left_of_eq_true (eq_true ha)]

@[simp, grind =]
theorem shuffleRowUpper_of_le {α : Type*} {i₁ i₂ h h' : ℕ} (hi₁ : i₁ ≤ h) (hi₂ : i₂ ≤ h')
    (u : Fin h → α) (u' : Fin h' → α) (σ : Equiv.Perm (Fin (i₁ + i₂)))
    {a : Fin h} (ha : i₁ ≤ (a : ℕ)) :
    shuffleRowUpper hi₁ hi₂ u u' σ a = u a := by
  rw [shuffleRowUpper, dite_eq_right_of_eq_false (eq_false (Nat.not_lt.mpr ha))]

/-- Lower spliced tuple $(\sigma(u'_1), \dots, \sigma(u'_{i_2}), u'_{i_2+1}, \dots, u'_{h'})$ of
length $h'$. -/
def shuffleRowLower {α : Type*} {i₁ i₂ h h' : ℕ} (hi₁ : i₁ ≤ h) (hi₂ : i₂ ≤ h')
    (u : Fin h → α) (u' : Fin h' → α) (σ : Equiv.Perm (Fin (i₁ + i₂))) (b : Fin h') : α :=
  if hb : (b : ℕ) < i₂ then shufflePool hi₁ hi₂ u u' (σ (Fin.natAdd i₁ ⟨b, hb⟩)) else u' b

/-- Definitional unfolding of `shuffleRowLower`. -/
theorem shuffleRowLower_def {α : Type*} {i₁ i₂ h h' : ℕ} (hi₁ : i₁ ≤ h) (hi₂ : i₂ ≤ h')
    (u : Fin h → α) (u' : Fin h' → α) (σ : Equiv.Perm (Fin (i₁ + i₂))) :
    shuffleRowLower hi₁ hi₂ u u' σ = fun b : Fin h' ↦
      if hb : (b : ℕ) < i₂ then shufflePool hi₁ hi₂ u u' (σ (Fin.natAdd i₁ ⟨b, hb⟩))
      else u' b := by rfl

@[simp, grind =]
theorem shuffleRowLower_of_lt {α : Type*} {i₁ i₂ h h' : ℕ} (hi₁ : i₁ ≤ h) (hi₂ : i₂ ≤ h')
    (u : Fin h → α) (u' : Fin h' → α) (σ : Equiv.Perm (Fin (i₁ + i₂)))
    {b : Fin h'} (hb : (b : ℕ) < i₂) :
    shuffleRowLower hi₁ hi₂ u u' σ b =
      shufflePool hi₁ hi₂ u u' (σ (Fin.natAdd i₁ ⟨b, hb⟩)) := by
  rw [shuffleRowLower, dite_eq_left_of_eq_true (eq_true hb)]

@[simp, grind =]
theorem shuffleRowLower_of_le {α : Type*} {i₁ i₂ h h' : ℕ} (hi₁ : i₁ ≤ h) (hi₂ : i₂ ≤ h')
    (u : Fin h → α) (u' : Fin h' → α) (σ : Equiv.Perm (Fin (i₁ + i₂)))
    {b : Fin h'} (hb : i₂ ≤ (b : ℕ)) :
    shuffleRowLower hi₁ hi₂ u u' σ b = u' b := by
  rw [shuffleRowLower, dite_eq_right_of_eq_false (eq_false (Nat.not_lt.mpr hb))]

private def prefixSubEquiv {i h : ℕ} (hi : i ≤ h) : Fin i ≃ {x : Fin h // (x : ℕ) < i} where
  toFun a := ⟨Fin.castLE hi a, a.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def prefixPerm {i h : ℕ} (hi : i ≤ h) (τ : Equiv.Perm (Fin i)) : Equiv.Perm (Fin h) :=
  τ.extendDomain (prefixSubEquiv hi)

private lemma prefixPerm_apply_of_lt {i h : ℕ} (hi : i ≤ h) (τ : Equiv.Perm (Fin i))
    {x : Fin h} (hx : (x : ℕ) < i) :
    prefixPerm hi τ x = Fin.castLE hi (τ ⟨x, hx⟩) :=
  Equiv.Perm.extendDomain_apply_subtype τ (prefixSubEquiv hi) hx

private lemma prefixPerm_apply_of_le {i h : ℕ} (hi : i ≤ h) (τ : Equiv.Perm (Fin i))
    {x : Fin h} (hx : i ≤ (x : ℕ)) :
    prefixPerm hi τ x = x :=
  Equiv.Perm.extendDomain_apply_not_subtype τ (prefixSubEquiv hi) (Nat.not_lt.mpr hx)

private lemma sign_prefixPerm {i h : ℕ} (hi : i ≤ h) (τ : Equiv.Perm (Fin i)) :
    Equiv.Perm.sign (prefixPerm hi τ) = Equiv.Perm.sign τ :=
  Equiv.Perm.sign_extendDomain τ (prefixSubEquiv hi)

private def blockSumPerm {i₁ i₂ : ℕ} (τ₁ : Equiv.Perm (Fin i₁)) (τ₂ : Equiv.Perm (Fin i₂)) :
    Equiv.Perm (Fin (i₁ + i₂)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr τ₁ τ₂)

private lemma blockSumPerm_castAdd {i₁ i₂ : ℕ} (τ₁ : Equiv.Perm (Fin i₁))
    (τ₂ : Equiv.Perm (Fin i₂)) (a : Fin i₁) :
    blockSumPerm τ₁ τ₂ (Fin.castAdd i₂ a) = Fin.castAdd i₂ (τ₁ a) := by
  simp [blockSumPerm, ← finSumFinEquiv_apply_left]

private lemma blockSumPerm_natAdd {i₁ i₂ : ℕ} (τ₁ : Equiv.Perm (Fin i₁))
    (τ₂ : Equiv.Perm (Fin i₂)) (b : Fin i₂) :
    blockSumPerm τ₁ τ₂ (Fin.natAdd i₁ b) = Fin.natAdd i₁ (τ₂ b) := by
  simp [blockSumPerm, ← finSumFinEquiv_apply_right]

private lemma sign_blockSumPerm {i₁ i₂ : ℕ} (τ₁ : Equiv.Perm (Fin i₁))
    (τ₂ : Equiv.Perm (Fin i₂)) :
    Equiv.Perm.sign (blockSumPerm τ₁ τ₂) = Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₂ := by
  rw [blockSumPerm, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

private lemma shuffleRowUpper_blockSumPerm {α : Type*} {i₁ i₂ h h' : ℕ} (hi₁ : i₁ ≤ h)
    (hi₂ : i₂ ≤ h') (u : Fin h → α) (u' : Fin h' → α)
    (τ₁ : Equiv.Perm (Fin i₁)) (τ₂ : Equiv.Perm (Fin i₂)) (σ : Equiv.Perm (Fin (i₁ + i₂))) :
    shuffleRowUpper hi₁ hi₂ u u' ((blockSumPerm τ₁ τ₂).trans σ) =
      shuffleRowUpper hi₁ hi₂ u u' σ ∘ prefixPerm hi₁ τ₁ := by
  funext a
  by_cases ha : (a : ℕ) < i₁
  · have ha' : (prefixPerm hi₁ τ₁ a : ℕ) < i₁ := by
      rw [prefixPerm_apply_of_lt hi₁ τ₁ ha]; exact (τ₁ ⟨a, ha⟩).2
    rw [Function.comp_apply, shuffleRowUpper_of_lt _ _ _ _ _ ha,
      shuffleRowUpper_of_lt _ _ _ _ _ ha', Equiv.trans_apply, blockSumPerm_castAdd]
    congr 2; ext; simp [prefixPerm_apply_of_lt hi₁ τ₁ ha]
  · have hle : i₁ ≤ (a : ℕ) := Nat.le_of_not_lt ha
    rw [Function.comp_apply, prefixPerm_apply_of_le hi₁ τ₁ hle,
      shuffleRowUpper_of_le _ _ _ _ _ hle, shuffleRowUpper_of_le _ _ _ _ _ hle]

private lemma shuffleRowLower_blockSumPerm {α : Type*} {i₁ i₂ h h' : ℕ} (hi₁ : i₁ ≤ h)
    (hi₂ : i₂ ≤ h') (u : Fin h → α) (u' : Fin h' → α)
    (τ₁ : Equiv.Perm (Fin i₁)) (τ₂ : Equiv.Perm (Fin i₂)) (σ : Equiv.Perm (Fin (i₁ + i₂))) :
    shuffleRowLower hi₁ hi₂ u u' ((blockSumPerm τ₁ τ₂).trans σ) =
      shuffleRowLower hi₁ hi₂ u u' σ ∘ prefixPerm hi₂ τ₂ := by
  funext b
  by_cases hb : (b : ℕ) < i₂
  · have hb' : (prefixPerm hi₂ τ₂ b : ℕ) < i₂ := by
      rw [prefixPerm_apply_of_lt hi₂ τ₂ hb]; exact (τ₂ ⟨b, hb⟩).2
    rw [Function.comp_apply, shuffleRowLower_of_lt _ _ _ _ _ hb,
      shuffleRowLower_of_lt _ _ _ _ _ hb', Equiv.trans_apply, blockSumPerm_natAdd]
    congr 2; ext; simp [prefixPerm_apply_of_lt hi₂ τ₂ hb]
  · have hle : i₂ ≤ (b : ℕ) := Nat.le_of_not_lt hb
    rw [Function.comp_apply, prefixPerm_apply_of_le hi₂ τ₂ hle,
      shuffleRowLower_of_le _ _ _ _ _ hle, shuffleRowLower_of_le _ _ _ _ _ hle]

private lemma perm_sum_one_side_eq_factorial_smul_shuffle_sum {α M : Type*} [AddCommGroup M]
    {i₁ i₂ h h' : ℕ} (hi₁ : i₁ ≤ h) (hi₂ : i₂ ≤ h') (u : Fin h → α) (u' : Fin h' → α)
    (F : (Fin h → α) → (Fin h' → α) → M)
    (hF : ∀ (w : Fin h → α) (w' : Fin h' → α) (ρ₁ : Equiv.Perm (Fin h))
      (ρ₂ : Equiv.Perm (Fin h')),
      F (w ∘ ρ₁) (w' ∘ ρ₂) = (Equiv.Perm.sign ρ₁ * Equiv.Perm.sign ρ₂) • F w w') :
    (∑ σ : Equiv.Perm (Fin (i₁ + i₂)),
      Equiv.Perm.sign σ • F (shuffleRowUpper hi₁ hi₂ u u' σ) (shuffleRowLower hi₁ hi₂ u u' σ)) =
      (i₁.factorial * i₂.factorial) •
        ∑ σ ∈ Finset.univ.filter (IsShuffle i₁ i₂),
          Equiv.Perm.sign σ •
            F (shuffleRowUpper hi₁ hi₂ u u' σ) (shuffleRowLower hi₁ hi₂ u u' σ) := by
  let S := Finset.univ.filter (IsShuffle i₁ i₂)
  let Ψ : S × Equiv.Perm (Fin i₁) × Equiv.Perm (Fin i₂) → Equiv.Perm (Fin (i₁ + i₂)) :=
    fun ⟨σ₀, τ₁, τ₂⟩ ↦ (blockSumPerm τ₁ τ₂).trans σ₀.1
  have hΨ_bij : Function.Bijective Ψ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨σ₁, hσ₁⟩, τ₁, τ₂⟩ ⟨⟨σ₂, hσ₂⟩, ρ₁, ρ₂⟩ hΨ
      rcases (Finset.mem_filter.mp hσ₁).2 with ⟨h₁L, h₁R⟩
      rcases (Finset.mem_filter.mp hσ₂).2 with ⟨h₂L, h₂R⟩
      let e₁L : Fin i₁ ↪o Fin (i₁ + i₂) := OrderEmbedding.ofStrictMono _ h₁L
      let e₂L : Fin i₁ ↪o Fin (i₁ + i₂) := OrderEmbedding.ofStrictMono _ h₂L
      let e₁R : Fin i₂ ↪o Fin (i₁ + i₂) := OrderEmbedding.ofStrictMono _ h₁R
      let e₂R : Fin i₂ ↪o Fin (i₁ + i₂) := OrderEmbedding.ofStrictMono _ h₂R
      have hL_eq : e₁L = e₂L := by
        rw [← sortFinEmbedding_toEmbedding e₁L, ← sortFinEmbedding_toEmbedding e₂L,
          ← sortFinEmbedding_comp_perm e₁L.toEmbedding τ₁,
          ← sortFinEmbedding_comp_perm e₂L.toEmbedding ρ₁]
        congr 1; ext a
        simpa [Ψ, e₁L, e₂L, blockSumPerm_castAdd] using
          congr_arg Fin.val (Equiv.Perm.ext_iff.mp hΨ (Fin.castAdd i₂ a))
      have hR_eq : e₁R = e₂R := by
        rw [← sortFinEmbedding_toEmbedding e₁R, ← sortFinEmbedding_toEmbedding e₂R,
          ← sortFinEmbedding_comp_perm e₁R.toEmbedding τ₂,
          ← sortFinEmbedding_comp_perm e₂R.toEmbedding ρ₂]
        congr 1; ext b
        simpa [Ψ, e₁R, e₂R, blockSumPerm_natAdd] using
          congr_arg Fin.val (Equiv.Perm.ext_iff.mp hΨ (Fin.natAdd i₁ b))
      have hσ_eq : σ₁ = σ₂ := Equiv.ext fun z ↦ by
        rcases finSumFinEquiv.surjective z with ⟨a | b, rfl⟩
        · simpa [e₁L, e₂L, finSumFinEquiv_apply_left] using DFunLike.congr_fun hL_eq a
        · simpa [e₁R, e₂R, finSumFinEquiv_apply_right] using DFunLike.congr_fun hR_eq b
      subst hσ_eq
      have hblk : blockSumPerm τ₁ τ₂ = blockSumPerm ρ₁ ρ₂ :=
        Equiv.ext fun z ↦ σ₁.injective (Equiv.Perm.ext_iff.mp hΨ z)
      have hτ₁ : τ₁ = ρ₁ := Equiv.ext fun a ↦ by
        have h := Equiv.Perm.ext_iff.mp hblk (Fin.castAdd i₂ a)
        rw [blockSumPerm_castAdd, blockSumPerm_castAdd] at h
        exact Fin.castAdd_injective i₁ i₂ h
      have hτ₂ : τ₂ = ρ₂ := Equiv.ext fun b ↦ by
        have h := Equiv.Perm.ext_iff.mp hblk (Fin.natAdd i₁ b)
        rw [blockSumPerm_natAdd, blockSumPerm_natAdd] at h
        exact Fin.natAdd_injective i₂ i₁ h
      subst hτ₁ hτ₂; rfl
    · intro σ
      let f₁ : Fin i₁ ↪ Fin (i₁ + i₂) :=
        ⟨fun a ↦ σ (Fin.castAdd i₂ a), σ.injective.comp (Fin.castAdd_injective i₁ i₂)⟩
      let f₂ : Fin i₂ ↪ Fin (i₁ + i₂) :=
        ⟨fun b ↦ σ (Fin.natAdd i₁ b), σ.injective.comp (Fin.natAdd_injective i₂ i₁)⟩
      let σ₀ : Equiv.Perm (Fin (i₁ + i₂)) := (blockSumPerm (sortPerm f₁) (sortPerm f₂)).trans σ
      have hσ₀ : σ₀ ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · have h1 : (fun a : Fin i₁ ↦ σ₀ (Fin.castAdd i₂ a)) = sortFinEmbedding f₁ := by
            funext a; simp only [σ₀, Equiv.trans_apply, blockSumPerm_castAdd]
            exact apply_sortPerm f₁ a
          rw [h1]; exact (sortFinEmbedding f₁).strictMono
        · have h2 : (fun b : Fin i₂ ↦ σ₀ (Fin.natAdd i₁ b)) = sortFinEmbedding f₂ := by
            funext b; simp only [σ₀, Equiv.trans_apply, blockSumPerm_natAdd]
            exact apply_sortPerm f₂ b
          rw [h2]; exact (sortFinEmbedding f₂).strictMono
      refine ⟨⟨⟨σ₀, hσ₀⟩, (sortPerm f₁).symm, (sortPerm f₂).symm⟩, Equiv.ext fun z ↦ ?_⟩
      rcases finSumFinEquiv.surjective z with ⟨a | b, rfl⟩
      · simp [Ψ, σ₀, finSumFinEquiv_apply_left, blockSumPerm_castAdd]
      · simp [Ψ, σ₀, finSumFinEquiv_apply_right, blockSumPerm_natAdd]
  rw [← Equiv.sum_comp (Equiv.ofBijective Ψ hΨ_bij), Fintype.sum_prod_type,
    ← Finset.sum_attach S, ← Nat.cast_smul_eq_nsmul ℤ, Nat.cast_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ₀ _ ↦ ?_
  have hconst : ∀ p : Equiv.Perm (Fin i₁) × Equiv.Perm (Fin i₂),
      Equiv.Perm.sign ((Equiv.ofBijective Ψ hΨ_bij) (σ₀, p)) •
        F (shuffleRowUpper hi₁ hi₂ u u' ((Equiv.ofBijective Ψ hΨ_bij) (σ₀, p)))
          (shuffleRowLower hi₁ hi₂ u u' ((Equiv.ofBijective Ψ hΨ_bij) (σ₀, p))) =
      Equiv.Perm.sign σ₀.1 •
        F (shuffleRowUpper hi₁ hi₂ u u' σ₀.1) (shuffleRowLower hi₁ hi₂ u u' σ₀.1) := by
    rintro ⟨τ₁, τ₂⟩
    change Equiv.Perm.sign ((blockSumPerm τ₁ τ₂).trans σ₀.1) •
      F (shuffleRowUpper hi₁ hi₂ u u' ((blockSumPerm τ₁ τ₂).trans σ₀.1))
        (shuffleRowLower hi₁ hi₂ u u' ((blockSumPerm τ₁ τ₂).trans σ₀.1)) = _
    rw [Equiv.Perm.sign_trans, sign_blockSumPerm, shuffleRowUpper_blockSumPerm,
      shuffleRowLower_blockSumPerm, hF, sign_prefixPerm, sign_prefixPerm, smul_smul,
      mul_assoc (Equiv.Perm.sign σ₀.1), Int.units_mul_self, mul_one]
  rw [Finset.sum_congr rfl fun p _ ↦ hconst p, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℤ, Nat.cast_mul]

/-- Summing over all permutations $(\sigma, \sigma') \in S_{i_1 + i_2} \times S_{j_1 + j_2}$ equals
$i_1!\,i_2!\,j_1!\,j_2!$ times the sum over $(i_1, i_2)$- and $(j_1, j_2)$-shuffles. -/
theorem perm_sum_eq_factorial_smul_shuffle_sum (R : Type*) [CommRing R] {p q h h' : ℕ}
    {i₁ i₂ j₁ j₂ : ℕ} (hi₁ : i₁ ≤ h) (hi₂ : i₂ ≤ h') (hj₁ : j₁ ≤ h) (hj₂ : j₂ ≤ h')
    (k₁ k₂ : ℕ) (u : Fin h → Fin p) (u' : Fin h' → Fin p)
    (v : Fin h → Fin q) (v' : Fin h' → Fin q) :
    (∑ σ : Equiv.Perm (Fin (i₁ + i₂)), ∑ σ' : Equiv.Perm (Fin (j₁ + j₂)),
      (Equiv.Perm.sign σ * Equiv.Perm.sign σ') •
        (evalSignedMinor R k₁ (shuffleRowUpper hi₁ hi₂ u u' σ) (shuffleRowUpper hj₁ hj₂ v v' σ') *
          evalSignedMinor R k₂ (shuffleRowLower hi₁ hi₂ u u' σ)
            (shuffleRowLower hj₁ hj₂ v v' σ'))) =
      (i₁.factorial * i₂.factorial * j₁.factorial * j₂.factorial) •
        ∑ σ ∈ Finset.univ.filter (IsShuffle i₁ i₂),
          ∑ σ' ∈ Finset.univ.filter (IsShuffle j₁ j₂),
            (Equiv.Perm.sign σ * Equiv.Perm.sign σ') •
              (evalSignedMinor R k₁ (shuffleRowUpper hi₁ hi₂ u u' σ)
                  (shuffleRowUpper hj₁ hj₂ v v' σ') *
                evalSignedMinor R k₂ (shuffleRowLower hi₁ hi₂ u u' σ)
                  (shuffleRowLower hj₁ hj₂ v v' σ')) := by
  let G : (Fin h → Fin p) → (Fin h' → Fin p) → ArcMatPoly R p q := fun w w' ↦
    ∑ σ' : Equiv.Perm (Fin (j₁ + j₂)),
      Equiv.Perm.sign σ' •
        (evalSignedMinor R k₁ w (shuffleRowUpper hj₁ hj₂ v v' σ') *
          evalSignedMinor R k₂ w' (shuffleRowLower hj₁ hj₂ v v' σ'))
  have h1 : (∑ σ : Equiv.Perm (Fin (i₁ + i₂)), ∑ σ' : Equiv.Perm (Fin (j₁ + j₂)),
        (Equiv.Perm.sign σ * Equiv.Perm.sign σ') •
          (evalSignedMinor R k₁ (shuffleRowUpper hi₁ hi₂ u u' σ)
              (shuffleRowUpper hj₁ hj₂ v v' σ') *
            evalSignedMinor R k₂ (shuffleRowLower hi₁ hi₂ u u' σ)
              (shuffleRowLower hj₁ hj₂ v v' σ'))) =
      ∑ σ : Equiv.Perm (Fin (i₁ + i₂)), Equiv.Perm.sign σ •
        G (shuffleRowUpper hi₁ hi₂ u u' σ) (shuffleRowLower hi₁ hi₂ u u' σ) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun σ' _ ↦ by rw [mul_smul]
  rw [h1, perm_sum_one_side_eq_factorial_smul_shuffle_sum hi₁ hi₂ u u' G fun w w' ρ₁ ρ₂ ↦ by
    dsimp only [G]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ' _ ↦ ?_
    rw [evalSignedMinor_comp_perm_left, evalSignedMinor_comp_perm_left,
      smul_mul_smul_comm, smul_comm]]
  have h2 : ∀ σ : Equiv.Perm (Fin (i₁ + i₂)),
      G (shuffleRowUpper hi₁ hi₂ u u' σ) (shuffleRowLower hi₁ hi₂ u u' σ) =
        (j₁.factorial * j₂.factorial) •
          ∑ σ' ∈ Finset.univ.filter (IsShuffle j₁ j₂),
            Equiv.Perm.sign σ' •
              (evalSignedMinor R k₁ (shuffleRowUpper hi₁ hi₂ u u' σ)
                  (shuffleRowUpper hj₁ hj₂ v v' σ') *
                evalSignedMinor R k₂ (shuffleRowLower hi₁ hi₂ u u' σ)
                  (shuffleRowLower hj₁ hj₂ v v' σ')) := fun σ ↦
    perm_sum_one_side_eq_factorial_smul_shuffle_sum hj₁ hj₂ v v'
      (fun z z' ↦ evalSignedMinor R k₁ (shuffleRowUpper hi₁ hi₂ u u' σ) z *
        evalSignedMinor R k₂ (shuffleRowLower hi₁ hi₂ u u' σ) z')
      fun z z' ρ₁ ρ₂ ↦ by
        rw [evalSignedMinor_comp_perm_right, evalSignedMinor_comp_perm_right, smul_mul_smul_comm]
  simp_rw [h2, smul_comm (Equiv.Perm.sign _), ← Finset.smul_sum, smul_smul, Finset.smul_sum,
    mul_smul]

private def stdFixedLeft (i h h' : ℕ) : Finset (Fin (h + h')) :=
  Finset.univ.filter fun x : Fin (h + h') ↦ i ≤ (x : ℕ) ∧ (x : ℕ) < h

private def stdFixedRight (i' h h' : ℕ) : Finset (Fin (h + h')) :=
  Finset.univ.filter fun x : Fin (h + h') ↦ h + i' ≤ (x : ℕ)

private lemma disjoint_stdFixed (i i' h h' : ℕ) :
    Disjoint (stdFixedLeft i h h') (stdFixedRight i' h h') :=
  Finset.disjoint_left.mpr fun x hxL hxR ↦ by
    simp only [stdFixedLeft, stdFixedRight, Finset.mem_filter, Finset.mem_univ, true_and] at hxL hxR
    omega

private lemma card_stdFixedLeft {i h h' : ℕ} (hi : i ≤ h) :
    (stdFixedLeft i h h').card = h - i := by
  rw [← Finset.card_fin (h - i)]
  symm
  refine Finset.card_nbij (fun y : Fin (h - i) ↦ (⟨i + (y : ℕ), by omega⟩ : Fin (h + h')))
    (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
    (fun y₁ _ y₂ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
    fun x hx ↦ ?_
  have hx' := (Finset.mem_filter.mp hx).2
  exact ⟨⟨(x : ℕ) - i, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext (by dsimp; omega)⟩

private lemma card_stdFixedRight {i' h h' : ℕ} (hi' : i' ≤ h') :
    (stdFixedRight i' h h').card = h' - i' := by
  rw [← Finset.card_fin (h' - i')]
  symm
  refine Finset.card_nbij (fun y : Fin (h' - i') ↦ (⟨h + i' + (y : ℕ), by omega⟩ : Fin (h + h')))
    (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
    (fun y₁ _ y₂ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
    fun x hx ↦ ?_
  have hx' := (Finset.mem_filter.mp hx).2
  exact ⟨⟨(x : ℕ) - (h + i'), by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
    Fin.ext (by dsimp; omega)⟩

private def stdActive (i i' h h' : ℕ) : Finset (Fin (h + h')) :=
  (stdFixedRight i' h h')ᶜ \ stdFixedLeft i h h'

private lemma mem_stdActive_iff {i i' h h' : ℕ} (hi : i ≤ h) {x : Fin (h + h')} :
    x ∈ stdActive i i' h h' ↔ (x : ℕ) < i ∨ (h ≤ (x : ℕ) ∧ (x : ℕ) < h + i') := by
  simp only [stdActive, stdFixedLeft, stdFixedRight, Finset.mem_sdiff, Finset.mem_compl,
    Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private def stdPoolEmb {i i' h h' : ℕ} (hi : i ≤ h) (hi' : i' ≤ h') :
    Fin (i + i') ↪o Fin (h + h') :=
  OrderEmbedding.ofStrictMono (shufflePool hi hi' (Fin.castAdd h') (Fin.natAdd h)) fun z₁ z₂ hz ↦ by
    rcases finSumFinEquiv.surjective z₁ with ⟨a₁ | b₁, rfl⟩ <;>
      rcases finSumFinEquiv.surjective z₂ with ⟨a₂ | b₂, rfl⟩
    · simp only [finSumFinEquiv_apply_left, shufflePool_castAdd, Fin.lt_def] at hz ⊢; exact hz
    · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, shufflePool_castAdd,
        shufflePool_natAdd, Fin.lt_def, Fin.val_castAdd, Fin.val_castLE, Fin.val_natAdd]
      have := a₁.2; omega
    · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def,
        Fin.val_natAdd, Fin.val_castAdd] at hz
      have := a₂.2; omega
    · simp only [finSumFinEquiv_apply_right, shufflePool_natAdd, Fin.lt_def, Fin.val_natAdd,
        Fin.val_castLE] at hz ⊢
      omega

private lemma stdPoolEmb_apply {i i' h h' : ℕ} (hi : i ≤ h) (hi' : i' ≤ h') (z : Fin (i + i')) :
    stdPoolEmb hi hi' z = shufflePool hi hi' (Fin.castAdd h') (Fin.natAdd h) z := rfl

private lemma stdPoolEmb_mem_stdActive {i i' h h' : ℕ} (hi : i ≤ h) (hi' : i' ≤ h')
    (z : Fin (i + i')) : stdPoolEmb hi hi' z ∈ stdActive i i' h h' := by
  rw [mem_stdActive_iff hi, stdPoolEmb_apply]
  rcases finSumFinEquiv.surjective z with ⟨a | b, rfl⟩
  · left; simp [finSumFinEquiv_apply_left]
  · right; simp [finSumFinEquiv_apply_right]

private noncomputable def stdPoolSubEquiv {i i' h h' : ℕ} (hi : i ≤ h) (hi' : i' ≤ h') :
    Fin (i + i') ≃ {x : Fin (h + h') // x ∈ stdActive i i' h h'} :=
  Equiv.ofBijective (fun z ↦ ⟨stdPoolEmb hi hi' z, stdPoolEmb_mem_stdActive hi hi' z⟩)
    ⟨fun z₁ z₂ h ↦ (stdPoolEmb hi hi').injective (congr_arg Subtype.val h), fun ⟨x, hx⟩ ↦ by
      rcases (mem_stdActive_iff hi).mp hx with hlt | ⟨hge, hlt⟩
      · refine ⟨Fin.castAdd i' ⟨x, hlt⟩, Subtype.ext ?_⟩
        dsimp only; rw [stdPoolEmb_apply, shufflePool_castAdd]; rfl
      · refine ⟨Fin.natAdd i ⟨(x : ℕ) - h, by omega⟩, Subtype.ext ?_⟩
        dsimp only; rw [stdPoolEmb_apply, shufflePool_natAdd]; ext; simp; omega⟩

private noncomputable def stdExtendPerm {i i' h h' : ℕ} (hi : i ≤ h) (hi' : i' ≤ h')
    (σ : Equiv.Perm (Fin (i + i'))) : Equiv.Perm (Fin (h + h')) :=
  σ.extendDomain (stdPoolSubEquiv hi hi')

private lemma shuffleRowUpper_std_eq_comp {i i' h h' : ℕ} (hi : i ≤ h) (hi' : i' ≤ h')
    (σ : Equiv.Perm (Fin (i + i'))) :
    shuffleRowUpper hi hi' (Fin.castAdd h') (Fin.natAdd h) σ =
      stdExtendPerm hi hi' σ ∘ Fin.castAdd h' := by
  funext a
  by_cases ha : (a : ℕ) < i
  · have hmem : Fin.castAdd h' a ∈ stdActive i i' h h' :=
      (mem_stdActive_iff hi).mpr (Or.inl ha)
    have hsub : (⟨Fin.castAdd h' a, hmem⟩ : {x // x ∈ stdActive i i' h h'}) =
        stdPoolSubEquiv hi hi' (Fin.castAdd i' ⟨a, ha⟩) := by
      apply Subtype.ext
      change Fin.castAdd h' a = stdPoolEmb hi hi' (Fin.castAdd i' ⟨a, ha⟩)
      rw [stdPoolEmb_apply, shufflePool_castAdd]; rfl
    have hext := Equiv.Perm.extendDomain_apply_subtype σ (stdPoolSubEquiv hi hi') hmem
    rw [hsub, Equiv.symm_apply_apply] at hext
    rw [Function.comp_apply, shuffleRowUpper_of_lt _ _ _ _ _ ha, stdExtendPerm, hext]; rfl
  · have hle : i ≤ (a : ℕ) := Nat.le_of_not_lt ha
    have hnmem : Fin.castAdd h' a ∉ stdActive i i' h h' := by
      rw [mem_stdActive_iff hi]; simp; omega
    rw [Function.comp_apply, shuffleRowUpper_of_le _ _ _ _ _ hle, stdExtendPerm,
      Equiv.Perm.extendDomain_apply_not_subtype σ (stdPoolSubEquiv hi hi') hnmem]

private lemma shuffleRowLower_std_eq_comp {i i' h h' : ℕ} (hi : i ≤ h) (hi' : i' ≤ h')
    (σ : Equiv.Perm (Fin (i + i'))) :
    shuffleRowLower hi hi' (Fin.castAdd h') (Fin.natAdd h) σ =
      stdExtendPerm hi hi' σ ∘ Fin.natAdd h := by
  funext b
  by_cases hb : (b : ℕ) < i'
  · have hmem : Fin.natAdd h b ∈ stdActive i i' h h' :=
      (mem_stdActive_iff hi).mpr (Or.inr ⟨by simp, by simp [hb]⟩)
    have hsub : (⟨Fin.natAdd h b, hmem⟩ : {x // x ∈ stdActive i i' h h'}) =
        stdPoolSubEquiv hi hi' (Fin.natAdd i ⟨b, hb⟩) := by
      apply Subtype.ext
      change Fin.natAdd h b = stdPoolEmb hi hi' (Fin.natAdd i ⟨b, hb⟩)
      rw [stdPoolEmb_apply, shufflePool_natAdd]; rfl
    have hext := Equiv.Perm.extendDomain_apply_subtype σ (stdPoolSubEquiv hi hi') hmem
    rw [hsub, Equiv.symm_apply_apply] at hext
    rw [Function.comp_apply, shuffleRowLower_of_lt _ _ _ _ _ hb, stdExtendPerm, hext]; rfl
  · have hle : i' ≤ (b : ℕ) := Nat.le_of_not_lt hb
    have hnmem : Fin.natAdd h b ∉ stdActive i i' h h' := by
      rw [mem_stdActive_iff hi]; simp; omega
    rw [Function.comp_apply, shuffleRowLower_of_le _ _ _ _ _ hle, stdExtendPerm,
      Equiv.Perm.extendDomain_apply_not_subtype σ (stdPoolSubEquiv hi hi') hnmem]

private def stdShuffleSet {i i' h h' : ℕ} (hi : i ≤ h) (hi' : i' ≤ h')
    (σ : Equiv.Perm (Fin (i + i'))) : Finset (Fin (h + h')) :=
  Finset.univ.image (shuffleRowUpper hi hi' (Fin.castAdd h') (Fin.natAdd h) σ)

private lemma stdShuffleSet_compl {i i' h h' : ℕ} (hi : i ≤ h) (hi' : i' ≤ h')
    (σ : Equiv.Perm (Fin (i + i'))) :
    (stdShuffleSet hi hi' σ)ᶜ =
      Finset.univ.image (shuffleRowLower hi hi' (Fin.castAdd h') (Fin.natAdd h) σ) := by
  ext x
  rw [stdShuffleSet, shuffleRowUpper_std_eq_comp, shuffleRowLower_std_eq_comp]
  simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  let π := stdExtendPerm hi hi' σ
  refine ⟨fun hnot ↦ ?_, fun ⟨b, hb⟩ ⟨a, ha⟩ ↦ ?_⟩
  · rcases finSumFinEquiv.surjective (π.symm x) with ⟨a | b, hab⟩
    · exfalso; apply hnot
      refine ⟨a, ?_⟩; simpa [π, finSumFinEquiv_apply_left] using congr_arg π hab
    · refine ⟨b, ?_⟩; simpa [π, finSumFinEquiv_apply_right] using congr_arg π hab
  · have hval := congr_arg Fin.val (π.injective (ha.trans hb.symm))
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; have := a.2; omega

private lemma stdShuffleSet_mem {i i' h h' : ℕ} (hi : i ≤ h) (hi' : i' ≤ h')
    (σ : Equiv.Perm (Fin (i + i'))) :
    stdShuffleSet hi hi' σ ∈
      ((stdFixedRight i' h h')ᶜ.powersetCard h).filter (stdFixedLeft i h h' ⊆ ·) := by
  have hinj : Function.Injective (shuffleRowUpper hi hi' (Fin.castAdd h') (Fin.natAdd h) σ) := by
    rw [shuffleRowUpper_std_eq_comp]
    exact (stdExtendPerm hi hi' σ).injective.comp (Fin.castAdd_injective h h')
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩, fun x hx ↦ ?_⟩
  · refine Finset.mem_compl.mpr fun hxR ↦ ?_
    have hb : ∃ b : Fin h', i' ≤ (b : ℕ) ∧ Fin.natAdd h b = x := by
      have hx' : h + i' ≤ (x : ℕ) := (Finset.mem_filter.mp hxR).2
      exact ⟨⟨(x : ℕ) - h, by omega⟩, by dsimp; omega, Fin.ext (by dsimp; omega)⟩
    rcases hb with ⟨b, hbi', rfl⟩
    have hmemc : Fin.natAdd h b ∈ (stdShuffleSet hi hi' σ)ᶜ := by
      rw [stdShuffleSet_compl]
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, shuffleRowLower_of_le _ _ _ _ _ hbi'⟩
    exact Finset.mem_compl.mp hmemc hx
  · rw [stdShuffleSet, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  · rcases (Finset.mem_filter.mp hx).2 with ⟨hix, hxh⟩
    exact Finset.mem_image.mpr ⟨⟨x, hxh⟩, Finset.mem_univ _, by
      rw [shuffleRowUpper_of_le _ _ _ _ _ (a := ⟨x, hxh⟩) hix]; rfl⟩

private lemma stdShuffleSet_sdiff_eq_image {i i' h h' : ℕ} (hi : i ≤ h) (hi' : i' ≤ h')
    (σ : Equiv.Perm (Fin (i + i'))) :
    stdShuffleSet hi hi' σ \ stdFixedLeft i h h' =
      Finset.univ.image (fun a : Fin i ↦ stdPoolEmb hi hi' (σ (Fin.castAdd i' a))) := by
  ext x
  simp only [stdShuffleSet, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a, rfl⟩, hnot⟩
    by_cases ha : (a : ℕ) < i
    · exact ⟨⟨a, ha⟩, by rw [shuffleRowUpper_of_lt _ _ _ _ _ ha, stdPoolEmb_apply]⟩
    · exfalso; apply hnot
      rw [shuffleRowUpper_of_le _ _ _ _ _ (Nat.le_of_not_lt ha)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt ha, a.2⟩
  · rintro ⟨a, rfl⟩
    refine ⟨⟨Fin.castLE hi a, by
        rw [shuffleRowUpper_of_lt _ _ _ _ _ (a := Fin.castLE hi a) a.2, stdPoolEmb_apply]; rfl⟩,
      (Finset.mem_sdiff.mp (stdPoolEmb_mem_stdActive hi hi' (σ (Fin.castAdd i' a)))).2⟩

private lemma stdShuffleSet_compl_sdiff_eq_image {i i' h h' : ℕ} (hi : i ≤ h) (hi' : i' ≤ h')
    (σ : Equiv.Perm (Fin (i + i'))) :
    (stdShuffleSet hi hi' σ)ᶜ \ stdFixedRight i' h h' =
      Finset.univ.image (fun b : Fin i' ↦ stdPoolEmb hi hi' (σ (Fin.natAdd i b))) := by
  rw [stdShuffleSet_compl]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨b, rfl⟩, hnot⟩
    by_cases hb : (b : ℕ) < i'
    · exact ⟨⟨b, hb⟩, by rw [shuffleRowLower_of_lt _ _ _ _ _ hb, stdPoolEmb_apply]⟩
    · exfalso; apply hnot
      rw [shuffleRowLower_of_le _ _ _ _ _ (Nat.le_of_not_lt hb)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩
  · rintro ⟨b, rfl⟩
    refine ⟨⟨Fin.castLE hi' b, by
        rw [shuffleRowLower_of_lt _ _ _ _ _ (b := Fin.castLE hi' b) b.2, stdPoolEmb_apply]; rfl⟩,
      Finset.mem_compl.mp
        (Finset.mem_sdiff.mp (stdPoolEmb_mem_stdActive hi hi' (σ (Fin.natAdd i b)))).1⟩

private lemma stdShuffleSet_bijOn {i i' h h' : ℕ} (hi : i ≤ h) (hi' : i' ≤ h') :
    Set.BijOn (stdShuffleSet hi hi')
      (Finset.univ.filter (IsShuffle i i') : Set (Equiv.Perm (Fin (i + i'))))
      (((stdFixedRight i' h h')ᶜ.powersetCard h).filter (stdFixedLeft i h h' ⊆ ·) :
        Set (Finset (Fin (h + h')))) := by
  refine ⟨fun σ _ ↦ stdShuffleSet_mem hi hi' σ, fun σ₁ hσ₁ σ₂ hσ₂ heq ↦ ?_, fun N hN ↦ ?_⟩
  · rcases (Finset.mem_filter.mp hσ₁).2 with ⟨h₁L, h₁R⟩
    rcases (Finset.mem_filter.mp hσ₂).2 with ⟨h₂L, h₂R⟩
    let g₁L : Fin i ↪o Fin (h + h') :=
      OrderEmbedding.ofStrictMono _ ((stdPoolEmb hi hi').strictMono.comp h₁L)
    let g₂L : Fin i ↪o Fin (h + h') :=
      OrderEmbedding.ofStrictMono _ ((stdPoolEmb hi hi').strictMono.comp h₂L)
    let g₁R : Fin i' ↪o Fin (h + h') :=
      OrderEmbedding.ofStrictMono _ ((stdPoolEmb hi hi').strictMono.comp h₁R)
    let g₂R : Fin i' ↪o Fin (h + h') :=
      OrderEmbedding.ofStrictMono _ ((stdPoolEmb hi hi').strictMono.comp h₂R)
    have himgL : Finset.univ.image g₁L.toEmbedding = Finset.univ.image g₂L.toEmbedding := by
      change Finset.univ.image (fun a ↦ stdPoolEmb hi hi' (σ₁ (Fin.castAdd i' a))) =
        Finset.univ.image (fun a ↦ stdPoolEmb hi hi' (σ₂ (Fin.castAdd i' a)))
      rw [← stdShuffleSet_sdiff_eq_image, ← stdShuffleSet_sdiff_eq_image, heq]
    have himgR : Finset.univ.image g₁R.toEmbedding = Finset.univ.image g₂R.toEmbedding := by
      change Finset.univ.image (fun b ↦ stdPoolEmb hi hi' (σ₁ (Fin.natAdd i b))) =
        Finset.univ.image (fun b ↦ stdPoolEmb hi hi' (σ₂ (Fin.natAdd i b)))
      rw [← stdShuffleSet_compl_sdiff_eq_image, ← stdShuffleSet_compl_sdiff_eq_image, heq]
    have hgL : g₁L = g₂L := by
      rw [← sortFinEmbedding_toEmbedding g₁L, ← sortFinEmbedding_toEmbedding g₂L,
        sortFinEmbedding_eq_of_image_eq himgL]
    have hgR : g₁R = g₂R := by
      rw [← sortFinEmbedding_toEmbedding g₁R, ← sortFinEmbedding_toEmbedding g₂R,
        sortFinEmbedding_eq_of_image_eq himgR]
    refine Equiv.ext fun z ↦ ?_
    rcases finSumFinEquiv.surjective z with ⟨a | b, rfl⟩
    · simpa [finSumFinEquiv_apply_left] using
        (stdPoolEmb hi hi').injective (DFunLike.congr_fun hgL a)
    · simpa [finSumFinEquiv_apply_right] using
        (stdPoolEmb hi hi').injective (DFunLike.congr_fun hgR b)
  · rcases Finset.mem_filter.mp hN with ⟨hNpow, hLN⟩
    rcases Finset.mem_powersetCard.mp hNpow with ⟨hNRc, hNcard⟩
    let A := N \ stdFixedLeft i h h'
    have hA_sub : A ⊆ stdActive i i' h h' := fun x hx ↦
      Finset.mem_sdiff.mpr ⟨hNRc (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
    have hA_card : A.card = i := by
      rw [Finset.card_sdiff_of_subset hLN, hNcard, card_stdFixedLeft hi]; omega
    let A₀ : Finset (Fin (i + i')) := Finset.univ.filter fun z ↦ stdPoolEmb hi hi' z ∈ A
    have hA₀_map : Finset.univ.image (fun z : {z // z ∈ A₀} ↦ stdPoolEmb hi hi' z.1) = A := by
      ext x
      simp only [A₀, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, Finset.mem_filter]
      refine ⟨by rintro ⟨z, hz, rfl⟩; exact hz, fun hx ↦ ?_⟩
      obtain ⟨z, hz⟩ := (stdPoolSubEquiv hi hi').surjective ⟨x, hA_sub hx⟩
      have hzx : stdPoolEmb hi hi' z = x := congr_arg Subtype.val hz
      exact ⟨z, hzx ▸ hx, hzx⟩
    have hA₀_card : A₀.card = i := by
      have hinj : Function.Injective (fun z : {z // z ∈ A₀} ↦ stdPoolEmb hi hi' z.1) :=
        fun z₁ z₂ h ↦ Subtype.ext ((stdPoolEmb hi hi').injective h)
      have hc := Finset.card_image_of_injective Finset.univ hinj
      rw [hA₀_map, Finset.card_univ, Fintype.card_coe, hA_card] at hc
      exact hc.symm
    have hA₀c_card : A₀ᶜ.card = i' := by
      have hc : A₀.card + A₀ᶜ.card = i + i' := by rw [Finset.card_add_card_compl, Fintype.card_fin]
      omega
    let σ : Equiv.Perm (Fin (i + i')) :=
      finSumFinEquiv.symm.trans (finSumEquivOfFinset hA₀_card hA₀c_card)
    have hσL : ∀ a : Fin i, σ (Fin.castAdd i' a) = A₀.orderEmbOfFin hA₀_card a := fun a ↦ by
      simp [σ, ← finSumFinEquiv_apply_left]
    have hσR : ∀ b : Fin i', σ (Fin.natAdd i b) = A₀ᶜ.orderEmbOfFin hA₀c_card b := fun b ↦ by
      simp [σ, ← finSumFinEquiv_apply_right]
    have hσ_shuf : σ ∈ Finset.univ.filter (IsShuffle i i') := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · simpa [funext hσL] using (A₀.orderEmbOfFin hA₀_card).strictMono
      · simpa [funext hσR] using (A₀ᶜ.orderEmbOfFin hA₀c_card).strictMono
    refine ⟨σ, hσ_shuf, ?_⟩
    have hsdiff : stdShuffleSet hi hi' σ \ stdFixedLeft i h h' = A := by
      rw [stdShuffleSet_sdiff_eq_image]
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
      · rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        rw [hσL]; exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem A₀ hA₀_card a)).2
      · rw [hA_card, Finset.card_image_of_injective _ fun a₁ a₂ h ↦
          Fin.castAdd_injective i i' (σ.injective ((stdPoolEmb hi hi').injective h)),
          Finset.card_fin]
    rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp (stdShuffleSet_mem hi hi' σ)).2,
      hsdiff, Finset.sdiff_union_of_subset hLN]

private lemma image_univ_orderEmbOfFin {s k : ℕ} (S : Finset (Fin s)) (hS : S.card = k) :
    Finset.univ.image (S.orderEmbOfFin hS).toEmbedding = S := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
    (by rw [Finset.card_image_of_injective _ (S.orderEmbOfFin hS).toEmbedding.injective,
      Finset.card_fin, hS])
  rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
  exact Finset.orderEmbOfFin_mem S hS a

private lemma stdShuffleSet_sign_minor_factor {i i' h h' : ℕ} (hi : i ≤ h) (hi' : i' ≤ h')
    (σ : Equiv.Perm (Fin (i + i'))) :
    let N := stdShuffleSet hi hi' σ
    have hN : N.card = h :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (stdShuffleSet_mem hi hi' σ)).1).2
    have hNc : Nᶜ.card = h' := by
      have hc : N.card + Nᶜ.card = h + h' := by rw [Finset.card_add_card_compl, Fintype.card_fin]
      omega
    ∃ (τ₁ : Equiv.Perm (Fin h)) (τ₂ : Equiv.Perm (Fin h')),
      shuffleRowUpper hi hi' (Fin.castAdd h') (Fin.natAdd h) σ = N.orderEmbOfFin hN ∘ τ₁ ∧
      shuffleRowLower hi hi' (Fin.castAdd h') (Fin.natAdd h) σ = Nᶜ.orderEmbOfFin hNc ∘ τ₂ ∧
      Equiv.Perm.sign σ =
        Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₂ *
          Equiv.Perm.sign (finSumFinEquiv.symm.trans (finSumEquivOfFinset hN hNc)) := by
  intro N hN hNc
  let u_σ := shuffleRowUpper hi hi' (Fin.castAdd h') (Fin.natAdd h) σ
  let u'_σ := shuffleRowLower hi hi' (Fin.castAdd h') (Fin.natAdd h) σ
  have hu_inj : Function.Injective u_σ := by
    rw [show u_σ = _ from shuffleRowUpper_std_eq_comp hi hi' σ]
    exact (stdExtendPerm hi hi' σ).injective.comp (Fin.castAdd_injective h h')
  have hu'_inj : Function.Injective u'_σ := by
    rw [show u'_σ = _ from shuffleRowLower_std_eq_comp hi hi' σ]
    exact (stdExtendPerm hi hi' σ).injective.comp (Fin.natAdd_injective h' h)
  let uEmb : Fin h ↪ Fin (h + h') := ⟨u_σ, hu_inj⟩
  let u'Emb : Fin h' ↪ Fin (h + h') := ⟨u'_σ, hu'_inj⟩
  have hsort1 : sortFinEmbedding uEmb = N.orderEmbOfFin hN := by
    rw [← sortFinEmbedding_toEmbedding (N.orderEmbOfFin hN)]
    exact sortFinEmbedding_eq_of_image_eq (image_univ_orderEmbOfFin N hN).symm
  have hsort2 : sortFinEmbedding u'Emb = Nᶜ.orderEmbOfFin hNc := by
    rw [← sortFinEmbedding_toEmbedding (Nᶜ.orderEmbOfFin hNc)]
    exact sortFinEmbedding_eq_of_image_eq
      ((stdShuffleSet_compl hi hi' σ).symm.trans (image_univ_orderEmbOfFin Nᶜ hNc).symm)
  let τ₁ := (sortPerm uEmb).symm
  let τ₂ := (sortPerm u'Emb).symm
  have hu_eq : u_σ = N.orderEmbOfFin hN ∘ τ₁ := by
    funext a
    have h1 := apply_sortPerm uEmb (τ₁ a)
    rw [hsort1] at h1
    simpa [uEmb, τ₁] using h1
  have hu'_eq : u'_σ = Nᶜ.orderEmbOfFin hNc ∘ τ₂ := by
    funext b
    have h1 := apply_sortPerm u'Emb (τ₂ b)
    rw [hsort2] at h1
    simpa [u'Emb, τ₂] using h1
  refine ⟨τ₁, τ₂, hu_eq, hu'_eq, ?_⟩
  have hπ_eq : stdExtendPerm hi hi' σ =
      (finSumFinEquiv.permCongr (Equiv.sumCongr τ₁ τ₂)).trans
        (finSumFinEquiv.symm.trans (finSumEquivOfFinset hN hNc)) :=
    Equiv.ext fun z ↦ by
      rcases finSumFinEquiv.surjective z with ⟨a | b, rfl⟩
      · have h1 : stdExtendPerm hi hi' σ (Fin.castAdd h' a) = u_σ a :=
          (congr_fun (shuffleRowUpper_std_eq_comp hi hi' σ) a).symm
        rw [hu_eq, Function.comp_apply] at h1
        simpa [finSumFinEquiv_apply_left] using h1
      · have h1 : stdExtendPerm hi hi' σ (Fin.natAdd h b) = u'_σ b :=
          (congr_fun (shuffleRowLower_std_eq_comp hi hi' σ) b).symm
        rw [hu'_eq, Function.comp_apply] at h1
        simpa [finSumFinEquiv_apply_right] using h1
  have hsign_ext : Equiv.Perm.sign (stdExtendPerm hi hi' σ) = Equiv.Perm.sign σ :=
    Equiv.Perm.sign_extendDomain σ (stdPoolSubEquiv hi hi')
  rw [← hsign_ext, hπ_eq, Equiv.Perm.sign_trans, Equiv.Perm.sign_permCongr,
    Equiv.Perm.sign_sumCongr, mul_comm]

private lemma relSumF_eq_shuffle_sum_std (R : Type*) [CommRing R] {h h' i₁ i₂ j₁ j₂ : ℕ}
    (hi₁ : i₁ ≤ h) (hi₂ : i₂ ≤ h') (hj₁ : j₁ ≤ h) (hj₂ : j₂ ≤ h') {m k : ℕ} (hkm : k ≤ m) :
    relSumF R (h + h') (stdFixedLeft i₁ h h') (stdFixedRight i₂ h h')
      (stdFixedLeft j₁ h h') (stdFixedRight j₂ h h') h m (m - k) =
      ∑ σ ∈ Finset.univ.filter (IsShuffle i₁ i₂),
        ∑ σ' ∈ Finset.univ.filter (IsShuffle j₁ j₂),
          (Equiv.Perm.sign σ * Equiv.Perm.sign σ') •
            (evalSignedMinor R (m - k)
                (shuffleRowUpper hi₁ hi₂ (Fin.castAdd h') (Fin.natAdd h) σ)
                (shuffleRowUpper hj₁ hj₂ (Fin.castAdd h') (Fin.natAdd h) σ') *
              evalSignedMinor R k
                (shuffleRowLower hi₁ hi₂ (Fin.castAdd h') (Fin.natAdd h) σ)
                (shuffleRowLower hj₁ hj₂ (Fin.castAdd h') (Fin.natAdd h) σ')) := by
  rw [relSumF_def, show m - (m - k) = k by omega]
  symm
  refine Finset.sum_bij (fun σ _ ↦ stdShuffleSet hi₁ hi₂ σ)
    (fun σ hσ ↦ (stdShuffleSet_bijOn hi₁ hi₂).mapsTo hσ)
    (fun σ₁ hσ₁ σ₂ hσ₂ h ↦ (stdShuffleSet_bijOn hi₁ hi₂).injOn hσ₁ hσ₂ h)
    (fun N hN ↦ by
      obtain ⟨σ, hσ, rfl⟩ := (stdShuffleSet_bijOn hi₁ hi₂).surjOn hN; exact ⟨σ, hσ, rfl⟩)
    fun σ _ ↦ ?_
  refine Finset.sum_bij (fun σ' _ ↦ stdShuffleSet hj₁ hj₂ σ')
    (fun σ' hσ' ↦ (stdShuffleSet_bijOn hj₁ hj₂).mapsTo hσ')
    (fun σ'₁ hσ'₁ σ'₂ hσ'₂ h ↦ (stdShuffleSet_bijOn hj₁ hj₂).injOn hσ'₁ hσ'₂ h)
    (fun J hJ ↦ by
      obtain ⟨σ', hσ', rfl⟩ := (stdShuffleSet_bijOn hj₁ hj₂).surjOn hJ; exact ⟨σ', hσ', rfl⟩)
    fun σ' _ ↦ ?_
  set N := stdShuffleSet hi₁ hi₂ σ
  set J := stdShuffleSet hj₁ hj₂ σ'
  have hN : N.card = h :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (stdShuffleSet_mem hi₁ hi₂ σ)).1).2
  have hNc : Nᶜ.card = h' := by
    have hc : N.card + Nᶜ.card = h + h' := by rw [Finset.card_add_card_compl, Fintype.card_fin]
    omega
  have hJ : J.card = h :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (stdShuffleSet_mem hj₁ hj₂ σ')).1).2
  have hJc : Jᶜ.card = h' := by
    have hc : J.card + Jᶜ.card = h + h' := by rw [Finset.card_add_card_compl, Fintype.card_fin]
    omega
  obtain ⟨τ₁, τ₂, hu, hu', hsign_σ⟩ := stdShuffleSet_sign_minor_factor hi₁ hi₂ σ
  obtain ⟨τ'₁, τ'₂, hv, hv', hsign_σ'⟩ := stdShuffleSet_sign_minor_factor hj₁ hj₂ σ'
  rw [hu, hv, hu', hv', evalSignedMinor_comp_perm, evalSignedMinor_comp_perm,
    evalSignedMinor_def, evalSignedMinor_def, ← setMinorPoly_eq_minorPoly hN hJ,
    ← setMinorPoly_eq_minorPoly hNc hJc, smul_mul_smul_comm, smul_smul]
  congr 1
  let e₀ : Fin h ⊕ Fin h' ≃ Fin (h + h') := finSumFinEquiv
  let eN : Fin h ⊕ Fin h' ≃ Fin (h + h') := finSumEquivOfFinset hN hNc
  let eJ : Fin h ⊕ Fin h' ≃ Fin (h + h') := finSumEquivOfFinset hJ hJc
  have hlap : Equiv.Perm.sign (e₀.symm.trans eN) * Equiv.Perm.sign (e₀.symm.trans eJ) =
      laplaceSign N J := by
    have htr : eN.symm.trans eJ = (e₀.symm.trans eN).symm.trans (e₀.symm.trans eJ) := by
      ext z; simp
    rw [← sign_finSumEquivOfFinset_symm_trans hN hNc hJ hJc rfl,
      show (finSumEquivOfFinset hN hNc).symm.trans (finSumEquivOfFinset hJ hJc) =
        eN.symm.trans eJ from rfl, htr, Equiv.Perm.sign_trans, Equiv.Perm.sign_symm, mul_comm]
  calc (Equiv.Perm.sign σ * Equiv.Perm.sign σ') *
        (Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ'₁ * (Equiv.Perm.sign τ₂ * Equiv.Perm.sign τ'₂))
      = (Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₁) * (Equiv.Perm.sign τ₂ * Equiv.Perm.sign τ₂) *
          (Equiv.Perm.sign τ'₁ * Equiv.Perm.sign τ'₁) *
          (Equiv.Perm.sign τ'₂ * Equiv.Perm.sign τ'₂) *
          (Equiv.Perm.sign (e₀.symm.trans eN) * Equiv.Perm.sign (e₀.symm.trans eJ)) := by
        rw [hsign_σ, hsign_σ']; ac_rfl
    _ = laplaceSign N J := by simp [Int.units_mul_self, hlap]

private noncomputable def arcSpecializeHom (R : Type*) [CommRing R] {p q h h' : ℕ}
    (u : Fin h → Fin p) (u' : Fin h' → Fin p) (v : Fin h → Fin q) (v' : Fin h' → Fin q) :
    ArcMatPoly R (h + h') (h + h') →ₐ[R] ArcMatPoly R p q :=
  arcLiftAlgHom (arcBPartial R p q) (fun i j ↦ arcX (Fin.append u u' i) (Fin.append v v' j) 0)

private lemma arcSpecializeHom_evalSignedMinor (R : Type*) [CommRing R] {p q h h' r : ℕ}
    (u : Fin h → Fin p) (u' : Fin h' → Fin p) (v : Fin h → Fin q) (v' : Fin h' → Fin q)
    (k : ℕ) (w₁ w₂ : Fin r → Fin (h + h')) :
    arcSpecializeHom R u u' v v' (evalSignedMinor R k w₁ w₂) =
      evalSignedMinor R k (Fin.append u u' ∘ w₁) (Fin.append v v' ∘ w₂) := by
  rw [evalSignedMinor_def, evalSignedMinor_def, arcSpecializeHom,
    arcLiftAlgHom_arcBPartial (isIterative_arcBPartial R p q), minorPoly_def, minorPoly_def]
  congr 1
  change (arcSpecializeHom R u u' v v').toRingHom _ = _
  rw [RingHom.map_det]
  congr 1; ext a b
  simp [arcSpecializeHom]

private lemma arcSpecializeHom_mem_arcMinorIdeal {R : Type*} [CommRing R] {p q h h' r : ℕ}
    (u : Fin h → Fin p) (u' : Fin h' → Fin p) (v : Fin h → Fin q) (v' : Fin h' → Fin q)
    {f : ArcMatPoly R (h + h') (h + h')} (hf : f ∈ arcMinorIdeal R (h + h') (h + h') r) :
    arcSpecializeHom R u u' v v' f ∈ arcMinorIdeal R p q r := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨w₁, w₂, n⟩, rfl⟩; dsimp only
    change arcSpecializeHom R u u' v v' (evalSignedMinor R n w₁ w₂) ∈ _
    rw [arcSpecializeHom_evalSignedMinor]
    exact Ideal.subset_span ⟨(Fin.append u u' ∘ w₁, Fin.append v v' ∘ w₂, n), rfl⟩
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ihx

private lemma append_comp_shuffleRowUpper {α : Type*} {i₁ i₂ h h' : ℕ}
    (hi₁ : i₁ ≤ h) (hi₂ : i₂ ≤ h') (u : Fin h → α) (u' : Fin h' → α)
    (σ : Equiv.Perm (Fin (i₁ + i₂))) :
    Fin.append u u' ∘ shuffleRowUpper hi₁ hi₂ (Fin.castAdd h') (Fin.natAdd h) σ =
      shuffleRowUpper hi₁ hi₂ u u' σ := by
  funext a
  by_cases ha : (a : ℕ) < i₁
  · rw [Function.comp_apply, shuffleRowUpper_of_lt _ _ _ _ _ ha, shuffleRowUpper_of_lt _ _ _ _ _ ha]
    generalize σ (Fin.castAdd i₂ ⟨a, ha⟩) = z
    rcases finSumFinEquiv.surjective z with ⟨x | y, rfl⟩
    · simp [finSumFinEquiv_apply_left]
    · simp [finSumFinEquiv_apply_right]
  · simp [shuffleRowUpper_of_le _ _ _ _ _ (Nat.le_of_not_lt ha)]

private lemma append_comp_shuffleRowLower {α : Type*} {i₁ i₂ h h' : ℕ}
    (hi₁ : i₁ ≤ h) (hi₂ : i₂ ≤ h') (u : Fin h → α) (u' : Fin h' → α)
    (σ : Equiv.Perm (Fin (i₁ + i₂))) :
    Fin.append u u' ∘ shuffleRowLower hi₁ hi₂ (Fin.castAdd h') (Fin.natAdd h) σ =
      shuffleRowLower hi₁ hi₂ u u' σ := by
  funext b
  by_cases hb : (b : ℕ) < i₂
  · rw [Function.comp_apply, shuffleRowLower_of_lt _ _ _ _ _ hb, shuffleRowLower_of_lt _ _ _ _ _ hb]
    generalize σ (Fin.natAdd i₁ ⟨b, hb⟩) = z
    rcases finSumFinEquiv.surjective z with ⟨x | y, rfl⟩
    · simp [finSumFinEquiv_apply_left]
    · simp [finSumFinEquiv_apply_right]
  · simp [shuffleRowLower_of_le _ _ _ _ _ (Nat.le_of_not_lt hb)]

private lemma arcSpecializeHom_relSumF_std (R : Type*) [CommRing R] {p q h h' i₁ i₂ j₁ j₂ : ℕ}
    (hi₁ : i₁ ≤ h) (hi₂ : i₂ ≤ h') (hj₁ : j₁ ≤ h) (hj₂ : j₂ ≤ h')
    (u : Fin h → Fin p) (u' : Fin h' → Fin p) (v : Fin h → Fin q) (v' : Fin h' → Fin q)
    {m k : ℕ} (hkm : k ≤ m) :
    arcSpecializeHom R u u' v v'
        (relSumF R (h + h') (stdFixedLeft i₁ h h') (stdFixedRight i₂ h h')
          (stdFixedLeft j₁ h h') (stdFixedRight j₂ h h') h m (m - k)) =
      ∑ σ ∈ Finset.univ.filter (IsShuffle i₁ i₂),
        ∑ σ' ∈ Finset.univ.filter (IsShuffle j₁ j₂),
          (Equiv.Perm.sign σ * Equiv.Perm.sign σ') •
            (evalSignedMinor R (m - k) (shuffleRowUpper hi₁ hi₂ u u' σ)
                (shuffleRowUpper hj₁ hj₂ v v' σ') *
              evalSignedMinor R k (shuffleRowLower hi₁ hi₂ u u' σ)
                (shuffleRowLower hj₁ hj₂ v v' σ')) := by
  rw [relSumF_eq_shuffle_sum_std R hi₁ hi₂ hj₁ hj₂ hkm, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ' _ ↦ ?_
  rw [Units.smul_def, map_zsmul, ← Units.smul_def, map_mul,
    arcSpecializeHom_evalSignedMinor, arcSpecializeHom_evalSignedMinor,
    append_comp_shuffleRowUpper, append_comp_shuffleRowUpper,
    append_comp_shuffleRowLower, append_comp_shuffleRowLower]

/-- Integral $(p, q)$ shuffle straightening relation: for $i_1, j_1 \le h$, $i_2, j_2 \le h'$, and
$l_0 = i_1 + i_2 + j_1 + j_2 - 2h - 1$, any prescribed integers on $k_0 \le k \le k_0 + l_0$
extend to $a : \mathbb{N} \to \mathbb{Z}$ such that the signed $(i_1, i_2) \times (j_1, j_2)$
shuffle combination lies in $\mathfrak{R}[h + 1]$. -/
theorem exists_coeff_shuffle_mem_arcMinorIdeal (R : Type*) [CommRing R] {p q h h' : ℕ}
    {i₁ i₂ j₁ j₂ : ℕ} (hi₁ : i₁ ≤ h) (hi₂ : i₂ ≤ h') (hj₁ : j₁ ≤ h) (hj₂ : j₂ ≤ h')
    (k₀ m : ℕ) (u : Fin h → Fin p) (u' : Fin h' → Fin p)
    (v : Fin h → Fin q) (v' : Fin h' → Fin q) (a₀ : ℕ → ℤ) :
    ∃ a : ℕ → ℤ,
      (∀ k : ℕ, (k₀ : ℤ) ≤ (k : ℤ) →
        (k : ℤ) ≤ (k₀ : ℤ) + ((i₁ : ℤ) + i₂ + j₁ + j₂ - 2 * h - 1) → a k = a₀ k) ∧
      ∑ k ∈ Finset.range (m + 1),
        a k •
          ∑ σ ∈ Finset.univ.filter (IsShuffle i₁ i₂),
            ∑ σ' ∈ Finset.univ.filter (IsShuffle j₁ j₂),
              (Equiv.Perm.sign σ * Equiv.Perm.sign σ') •
                (evalSignedMinor R (m - k) (shuffleRowUpper hi₁ hi₂ u u' σ)
                    (shuffleRowUpper hj₁ hj₂ v v' σ') *
                  evalSignedMinor R k (shuffleRowLower hi₁ hi₂ u u' σ)
                    (shuffleRowLower hj₁ hj₂ v v' σ')) ∈
        arcMinorIdeal R p q (h + 1) := by
  let l₀ : ℤ := (i₁ : ℤ) + i₂ + j₁ + j₂ - 2 * h - 1
  by_cases hl₀ : l₀ < 0
  · refine ⟨fun _ ↦ 0, fun k hk₁ hk₂ ↦ by omega, ?_⟩
    simp only [zero_smul, Finset.sum_const_zero]
    exact Submodule.zero_mem _
  · let L : ℕ := l₀.toNat
    have hL_eq : (L : ℤ) = l₀ := Int.toNat_of_nonneg (by omega)
    let L' : ℕ := min L m
    let k₀' : ℕ := m - min m (k₀ + L')
    have hL'_le : L' ≤ L := min_le_left L m
    have hk₀'_le : k₀' + L' ≤ m := by omega
    have hbound : L' + (stdFixedLeft i₁ h h').card + (stdFixedRight i₂ h h').card +
        (stdFixedLeft j₁ h h').card + (stdFixedRight j₂ h h').card + 1 ≤
        2 * ((h + h') - h) := by
      rw [card_stdFixedLeft hi₁, card_stdFixedRight hi₂, card_stdFixedLeft hj₁,
        card_stdFixedRight hj₂]
      omega
    obtain ⟨a', ha'_init, ha'_mem⟩ := exists_coeff_sum_relSumF_mem_arcMinorIdeal (R := R)
      (disjoint_stdFixed i₁ i₂ h h') (disjoint_stdFixed j₁ j₂ h h') hbound hk₀'_le
      (fun k' ↦ a₀ (m - k'))
    let a : ℕ → ℤ := fun k ↦ if k ≤ m then a' (m - k) else a₀ k
    refine ⟨a, fun k hk₁ hk₂ ↦ ?_, ?_⟩
    · dsimp only [a]
      by_cases hkm : k ≤ m
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkm h,
          ha'_init (m - k) (by omega) (by omega), show m - (m - k) = k by omega]
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h hkm
    · have hrefl : (∑ k' ∈ Finset.range (m + 1),
          a' k' • relSumF R (h + h') (stdFixedLeft i₁ h h') (stdFixedRight i₂ h h')
            (stdFixedLeft j₁ h h') (stdFixedRight j₂ h h') h m k') =
          ∑ k ∈ Finset.range (m + 1),
            a k • relSumF R (h + h') (stdFixedLeft i₁ h h') (stdFixedRight i₂ h h')
              (stdFixedLeft j₁ h h') (stdFixedRight j₂ h h') h m (m - k) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        dsimp only [a]
        rw [Nat.add_sub_cancel, ite_eq_left_iff.mpr fun h ↦ absurd hkm h]
      rw [hrefl] at ha'_mem
      have himg := arcSpecializeHom_mem_arcMinorIdeal u u' v v' ha'_mem
      rwa [map_sum, Finset.sum_congr rfl fun k hk ↦ by
        rw [map_zsmul, arcSpecializeHom_relSumF_std R hi₁ hi₂ hj₁ hj₂ u u' v v'
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]] at himg

/-- Rational $\frac{1}{i_1!\,i_2!\,j_1!\,j_2!}$ permutation straightening relation in
$\mathfrak{R}^{\mathbb{Q}}[h + 1]$. -/
theorem exists_coeff_perm_mem_arcMinorIdeal_rat {p q h h' : ℕ}
    {i₁ i₂ j₁ j₂ : ℕ} (hi₁ : i₁ ≤ h) (hi₂ : i₂ ≤ h') (hj₁ : j₁ ≤ h) (hj₂ : j₂ ≤ h')
    (k₀ m : ℕ) (u : Fin h → Fin p) (u' : Fin h' → Fin p)
    (v : Fin h → Fin q) (v' : Fin h' → Fin q) (a₀ : ℕ → ℤ) :
    ∃ a : ℕ → ℤ,
      (∀ k : ℕ, (k₀ : ℤ) ≤ (k : ℤ) →
        (k : ℤ) ≤ (k₀ : ℤ) + ((i₁ : ℤ) + i₂ + j₁ + j₂ - 2 * h - 1) → a k = a₀ k) ∧
      ∑ k ∈ Finset.range (m + 1),
        (a k : ℚ) •
          ∑ σ : Equiv.Perm (Fin (i₁ + i₂)),
            ∑ σ' : Equiv.Perm (Fin (j₁ + j₂)),
              ((1 / ((i₁.factorial : ℚ) * i₂.factorial * j₁.factorial * j₂.factorial)) *
                ((Equiv.Perm.sign σ * Equiv.Perm.sign σ' : ℤˣ) : ℤ)) •
                (evalSignedMinor ℚ (m - k) (shuffleRowUpper hi₁ hi₂ u u' σ)
                    (shuffleRowUpper hj₁ hj₂ v v' σ') *
                  evalSignedMinor ℚ k (shuffleRowLower hi₁ hi₂ u u' σ)
                    (shuffleRowLower hj₁ hj₂ v v' σ')) ∈
        arcMinorIdeal ℚ p q (h + 1) := by
  obtain ⟨a, ha_init, ha_mem⟩ := exists_coeff_shuffle_mem_arcMinorIdeal ℚ hi₁ hi₂ hj₁ hj₂
    k₀ m u u' v v' a₀
  refine ⟨a, ha_init, ?_⟩
  have hF_ne : ((i₁.factorial : ℚ) * i₂.factorial * j₁.factorial * j₂.factorial) ≠ 0 := by
    positivity
  have heq : ∀ k : ℕ,
      (a k : ℚ) •
        (∑ σ : Equiv.Perm (Fin (i₁ + i₂)),
          ∑ σ' : Equiv.Perm (Fin (j₁ + j₂)),
            ((1 / ((i₁.factorial : ℚ) * i₂.factorial * j₁.factorial * j₂.factorial)) *
              ((Equiv.Perm.sign σ * Equiv.Perm.sign σ' : ℤˣ) : ℤ)) •
              (evalSignedMinor ℚ (m - k) (shuffleRowUpper hi₁ hi₂ u u' σ)
                  (shuffleRowUpper hj₁ hj₂ v v' σ') *
                evalSignedMinor ℚ k (shuffleRowLower hi₁ hi₂ u u' σ)
                  (shuffleRowLower hj₁ hj₂ v v' σ'))) =
      a k •
        ∑ σ ∈ Finset.univ.filter (IsShuffle i₁ i₂),
          ∑ σ' ∈ Finset.univ.filter (IsShuffle j₁ j₂),
            (Equiv.Perm.sign σ * Equiv.Perm.sign σ') •
              (evalSignedMinor ℚ (m - k) (shuffleRowUpper hi₁ hi₂ u u' σ)
                  (shuffleRowUpper hj₁ hj₂ v v' σ') *
                evalSignedMinor ℚ k (shuffleRowLower hi₁ hi₂ u u' σ)
                  (shuffleRowLower hj₁ hj₂ v v' σ')) := fun k ↦ by
    set c : ℚ := 1 / ((i₁.factorial : ℚ) * i₂.factorial * j₁.factorial * j₂.factorial)
    have hpull : (∑ σ : Equiv.Perm (Fin (i₁ + i₂)),
          ∑ σ' : Equiv.Perm (Fin (j₁ + j₂)),
            (c * ((Equiv.Perm.sign σ * Equiv.Perm.sign σ' : ℤˣ) : ℤ)) •
              (evalSignedMinor ℚ (m - k) (shuffleRowUpper hi₁ hi₂ u u' σ)
                  (shuffleRowUpper hj₁ hj₂ v v' σ') *
                evalSignedMinor ℚ k (shuffleRowLower hi₁ hi₂ u u' σ)
                  (shuffleRowLower hj₁ hj₂ v v' σ'))) =
        c • ∑ σ : Equiv.Perm (Fin (i₁ + i₂)),
          ∑ σ' : Equiv.Perm (Fin (j₁ + j₂)),
            (Equiv.Perm.sign σ * Equiv.Perm.sign σ') •
              (evalSignedMinor ℚ (m - k) (shuffleRowUpper hi₁ hi₂ u u' σ)
                  (shuffleRowUpper hj₁ hj₂ v v' σ') *
                evalSignedMinor ℚ k (shuffleRowLower hi₁ hi₂ u u' σ)
                  (shuffleRowLower hj₁ hj₂ v v' σ')) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ' _ ↦ ?_
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
    rw [hpull, perm_sum_eq_factorial_smul_shuffle_sum ℚ hi₁ hi₂ hj₁ hj₂ (m - k) k u u' v v',
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      mul_assoc, one_div_mul_cancel hF_ne, mul_one, Int.cast_smul_eq_zsmul]
  rwa [Finset.sum_congr rfl fun k _ ↦ heq k]

end ShuffleStraightening

end Papers.arxiv_2108_06864
