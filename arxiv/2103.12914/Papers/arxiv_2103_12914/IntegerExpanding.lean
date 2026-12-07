module

/-
Source paper attribution (adapted work):
- Author: Kan Jiang
- Title: "On some fractal sets only containing irrationals"
- Source: arXiv:2103.12914 (v6), https://arxiv.org/abs/2103.12914
- Copyright: Copyright © 2021 Kan Jiang. Retained under CC BY 4.0.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided without warranties of any kind; see Section 5
  (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0.
- Adaptation notice: This file is an AI-generated Lean 4 formalization adapted and modified
  from the mathematical content of arXiv:2103.12914v6.
- Non-endorsement: No endorsement by the original author is implied.
-/

public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import PaperLib.NumberTheory.Equidistribution.NormalNumber

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finsupp.Encodable

/-!
# Invariant Nowhere-Dense Sets Under Integer Expanding Maps Only Containing Irrationals

This module formalizes the integer-base dynamical results of Kan Jiang, *On some fractal sets only
containing irrationals* (`arXiv:2103.12914v6`), showing that translates, nonzero dilates, and
nonzero quotients of nowhere-dense subsets invariant under $T(x) = m x \bmod 1$ ($m \ge 2$) consist
solely of irrational numbers whenever the parameter $t$ has a universal or normal base-$m$
expansion.

## Main declarations

- `Papers.arxiv_2103_12914.ae_add_subset_transcendental_of_volume_eq_zero`,
  `Papers.arxiv_2103_12914.ae_add_subset_irrational_of_volume_eq_zero`: Lebesgue almost every
  translate $E + t$ of
  a Lebesgue-null set $E \subseteq \mathbb{R}$ consists solely of transcendental (hence irrational)
  numbers over $\mathbb{Q}$.
- `Papers.arxiv_2103_12914.isNowhereDense_preimage_Icc_iff`,
  `Papers.arxiv_2103_12914.exists_isNowhereDense_superset_range_fract_pow_mul_rat_add_mul`:
  equivalence between
  subspace nowhere-density in $[0, 1]$ and ambient nowhere-density in $\mathbb{R}$ for subsets of
  $[0, 1]$, together with the master rational-grid nowhere-dense containment lemma for fractional
  parts $\{m^k (r + c x)\}$.
- `Papers.arxiv_2103_12914.iterate_betaMap_natCast_of_one_le`,
  `Papers.arxiv_2103_12914.iterate_betaMap_natCast_of_mem_Ico`,
  `Papers.arxiv_2103_12914.sub_add_div_subset_irrational_of_hasUniversalDigits`,
  `Papers.arxiv_2103_12914.mul_subset_irrational_of_inv_hasUniversalDigits`,
  `Papers.arxiv_2103_12914.ae_restrict_Ioo_sub_add_mul_div_subset_irrational`,
  `Papers.arxiv_2103_12914.ae_restrict_Ioo_isEquidistributedModOne_and_inv`,
  `Papers.arxiv_2103_12914.closure_range_iterate_betaMap_of_hasUniversalDigits`,
  `Papers.arxiv_2103_12914.hasUniversalDigits_of_shift_isUniversalDigits`: irrationality of $A -
  t$, $A + t$,
  $(A \setminus \{0\}) / t$, and $t (A \setminus \{0\})$ for nowhere-dense `betaMap m`-invariant
  sets $A \subseteq [0, 1)$, simultaneous almost-everywhere equidistribution and irrationality on
  $(0, 1)$, orbit density in $[0, 1]$, and shift-tail universality.
- `Papers.arxiv_2103_12914.openSurvivalSet`, `Papers.arxiv_2103_12914.openSurvivalSet_def`,
  `Papers.arxiv_2103_12914.mem_openSurvivalSet_iff`,
  `Papers.arxiv_2103_12914.openSurvivalSet_subset_Ico`,
  `Papers.arxiv_2103_12914.mapsTo_openSurvivalSet`,
  `Papers.arxiv_2103_12914.isNowhereDense_openSurvivalSet_betaMap`,
  `Papers.arxiv_2103_12914.openSurvivalSet_sub_add_div_subset_irrational`,
  `Papers.arxiv_2103_12914.openSurvivalSet_mul_subset_irrational`,
  `Papers.arxiv_2103_12914.two_thirds_mem_openSurvivalSet_betaMap_three_diff_zero`: open dynamical
  survival sets
  avoiding an open hole $(a, b) \subseteq [0, 1)$, their invariance and nowhere-density under
  `betaMap m`, irrationality of their translates and scalings, and a concrete ternary witness.
- `Papers.arxiv_2103_12914.subshift_ofDigits_sub_add_div_subset_irrational`,
  `Papers.arxiv_2103_12914.subshift_ofDigits_mul_subset_irrational`,
  `Papers.arxiv_2103_12914.sft_ofDigits_sub_add_div_subset_irrational`,
  `Papers.arxiv_2103_12914.sft_ofDigits_mul_subset_irrational`,
  `Papers.arxiv_2103_12914.exists_witness_sft_ternary_cantor`: irrationality of translates and
  scalings of base-$m$ radix projections of nowhere-dense subshifts and subshifts of finite type,
  together with a concrete ternary Cantor SFT witness.
- `Papers.arxiv_2103_12914.isEquidistributedModOne_pow_mul_iff_hasNormalDigits`,
  `Papers.arxiv_2103_12914.isEquidistributedModOne_pow_mul_int_mul`,
  `Papers.arxiv_2103_12914.add_int_mul_and_div_int_mul_subset_irrational_of_hasNormalDigits`,
  `Papers.arxiv_2103_12914.add_int_mul_and_div_int_mul_subset_irrational_of_isNormalInBase`:
  equidistribution characterization of word-frequency normality in base $q \ge 2$, preservation
  under nonzero integer scaling, and irrationality of $A + i t$ and $(A \setminus \{0\}) / (i t)$
  for nonzero $i \in \mathbb{Z} \setminus \{0\}$ and base-$m$ normal numbers $t \in (0, 1)$.

## Source correspondence

- Proposition 1.2 (`main.tex` lines 82–85):
  `Papers.arxiv_2103_12914.ae_add_subset_transcendental_of_volume_eq_zero`,
  `Papers.arxiv_2103_12914.ae_add_subset_irrational_of_volume_eq_zero`.
- Proof of Theorem 1.3 (``, `main.tex` lines 196–251) and Proof of Theorem 1.8
  (``, `main.tex` lines 281–311):
  `Papers.arxiv_2103_12914.isNowhereDense_preimage_Icc_iff`,
  `Papers.arxiv_2103_12914.exists_isNowhereDense_superset_range_fract_pow_mul_rat_add_mul`.
- Theorem 1.3 (``, `main.tex` lines 102–113):
  `Papers.arxiv_2103_12914.iterate_betaMap_natCast_of_one_le`,
  `Papers.arxiv_2103_12914.iterate_betaMap_natCast_of_mem_Ico`,
  `Papers.arxiv_2103_12914.sub_add_div_subset_irrational_of_hasUniversalDigits`,
  `Papers.arxiv_2103_12914.mul_subset_irrational_of_inv_hasUniversalDigits`,
  `Papers.arxiv_2103_12914.ae_restrict_Ioo_sub_add_mul_div_subset_irrational`.
- Remark 1.4 (`main.tex` lines 121–125):
  `Papers.arxiv_2103_12914.closure_range_iterate_betaMap_of_hasUniversalDigits`,
  `Papers.arxiv_2103_12914.hasUniversalDigits_of_shift_isUniversalDigits`.
- Corollary 1.5 (``, `main.tex` lines 129–137 and 252–255):
  `Papers.arxiv_2103_12914.openSurvivalSet`, `Papers.arxiv_2103_12914.openSurvivalSet_def`,
  `Papers.arxiv_2103_12914.mem_openSurvivalSet_iff`,
  `Papers.arxiv_2103_12914.openSurvivalSet_subset_Ico`,
  `Papers.arxiv_2103_12914.mapsTo_openSurvivalSet`,
  `Papers.arxiv_2103_12914.isNowhereDense_openSurvivalSet_betaMap`,
  `Papers.arxiv_2103_12914.openSurvivalSet_sub_add_div_subset_irrational`,
  `Papers.arxiv_2103_12914.openSurvivalSet_mul_subset_irrational`,
  `Papers.arxiv_2103_12914.two_thirds_mem_openSurvivalSet_betaMap_three_diff_zero`.
- Corollary 1.6 (``, `main.tex` lines 139–148):
  `Papers.arxiv_2103_12914.subshift_ofDigits_sub_add_div_subset_irrational`,
  `Papers.arxiv_2103_12914.subshift_ofDigits_mul_subset_irrational`,
  `Papers.arxiv_2103_12914.sft_ofDigits_sub_add_div_subset_irrational`,
  `Papers.arxiv_2103_12914.sft_ofDigits_mul_subset_irrational`,
  `Papers.arxiv_2103_12914.exists_witness_sft_ternary_cantor`.
- Claim 1 (`main.tex` lines 264–266) and Claim 2 (`main.tex` lines 268–270):
  `Papers.arxiv_2103_12914.isEquidistributedModOne_pow_mul_iff_hasNormalDigits`,
  `Papers.arxiv_2103_12914.isEquidistributedModOne_pow_mul_int_mul`.
- Theorem 1.7 (``, `main.tex` lines 95–97, 150–155, and 261–280):
  `Papers.arxiv_2103_12914.add_int_mul_and_div_int_mul_subset_irrational_of_hasNormalDigits`,
  `Papers.arxiv_2103_12914.add_int_mul_and_div_int_mul_subset_irrational_of_isNormalInBase`.
- Section 3 almost-everywhere simultaneous claims (`main.tex` lines 358–367):
  `Papers.arxiv_2103_12914.ae_restrict_Ioo_isEquidistributedModOne_and_inv`,
  `Papers.arxiv_2103_12914.ae_restrict_Ioo_sub_add_mul_div_subset_irrational`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_12914

open Dynamics Filter MeasureTheory Set
open scoped Polynomial Topology

/-! ### Almost-everywhere transcendental and irrational translates of Lebesgue-null sets -/

section NullTranslates

private lemma countable_rat_polynomial : _root_.Countable ℚ[X] :=
  Function.Injective.countable (f := fun p : ℚ[X] ↦ AddMonoidAlgebra.coeff p) fun _ _ h ↦
    Function.injective_id (congrArg AddMonoidAlgebra.ofCoeff h)

private lemma countable_isAlgebraic_rat_real :
    _root_.Countable {a : ℝ // IsAlgebraic ℚ a} := by
  have : _root_.Countable ℚ[X] := countable_rat_polynomial
  have hsub : {a : ℝ | IsAlgebraic ℚ a} ⊆ ⋃ p : ℚ[X], p.rootSet ℝ := fun a ⟨p, hp0, hpa⟩ ↦
    mem_iUnion.mpr ⟨p, (Polynomial.mem_rootSet_of_ne hp0).mpr hpa⟩
  exact (countable_iUnion fun p : ℚ[X] ↦ (p.rootSet_finite ℝ).countable).mono hsub

/-- If $E \subseteq \mathbb{R}$ has Lebesgue measure zero, then for Lebesgue almost every
$t \in \mathbb{R}$ every element of the translate $E + t = \{x + t \mid x \in E\}$ is
transcendental over $\mathbb{Q}$. -/
theorem ae_add_subset_transcendental_of_volume_eq_zero {E : Set ℝ}
    (hE : MeasureTheory.volume E = 0) :
    ∀ᵐ t ∂MeasureTheory.volume, ((· + t) '' E) ⊆ {y : ℝ | Transcendental ℚ y} := by
  rw [ae_iff]
  have : _root_.Countable {y : ℝ // IsAlgebraic ℚ y} := countable_isAlgebraic_rat_real
  have hsub : {t : ℝ | ¬ ((· + t) '' E) ⊆ {y : ℝ | Transcendental ℚ y}} ⊆
      ⋃ a : {y : ℝ // IsAlgebraic ℚ y}, (fun t : ℝ ↦ a.1 - t) ⁻¹' E := by
    intro t ht
    obtain ⟨_, ⟨x, hxE, rfl⟩, hnot⟩ := not_subset.mp ht
    dsimp only at hnot
    rw [Set.mem_ofPred_eq, Transcendental, not_not] at hnot
    refine mem_iUnion.mpr ⟨⟨x + t, hnot⟩, ?_⟩
    rw [mem_preimage, add_sub_cancel_right]
    exact hxE
  refine measure_mono_null hsub (measure_iUnion_null fun a ↦ ?_)
  have hpre : (fun t : ℝ ↦ a.1 - t) ⁻¹' E = Neg.neg ⁻¹' ((a.1 + ·) ⁻¹' E) := by
    ext t; simp [sub_eq_add_neg]
  rw [hpre, Measure.measure_preimage_neg, measure_preimage_add]
  exact hE

/-- If $E \subseteq \mathbb{R}$ has Lebesgue measure zero, then for Lebesgue almost every
$t \in \mathbb{R}$ every element of the translate $E + t = \{x + t \mid x \in E\}$ is
irrational. -/
theorem ae_add_subset_irrational_of_volume_eq_zero {E : Set ℝ}
    (hE : MeasureTheory.volume E = 0) :
    ∀ᵐ t ∂MeasureTheory.volume, ((· + t) '' E) ⊆ {y : ℝ | Irrational y} := by
  filter_upwards [ae_add_subset_transcendental_of_volume_eq_zero hE] with t ht y hy
  exact (ht hy).irrational

end NullTranslates

/-! ### Subspace nowhere-density on $[0, 1]$ and rational-grid fractional-part containment -/

section NowhereDenseGrid

/-- For any subset $S \subseteq [0, 1]$, the preimage of $S$ in the subspace $[0, 1]$ is nowhere
dense in $[0, 1]$ if and only if $S$ is nowhere dense in $\mathbb{R}$. -/
theorem isNowhereDense_preimage_Icc_iff {S : Set ℝ} (hS : S ⊆ Set.Icc (0 : ℝ) 1) :
    IsNowhereDense ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' S) ↔ IsNowhereDense S := by
  constructor
  · intro hnd
    have himg : Subtype.val '' ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' S) = S := by
      ext y
      exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz, fun hy ↦ ⟨⟨y, hS hy⟩, hy, rfl⟩⟩
    exact himg ▸ hnd.image_val
  · intro hnd
    rw [IsNowhereDense, eq_empty_iff_forall_notMem]
    intro x hx
    have hcl : closure ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' S) ⊆
        (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' closure S :=
      closure_minimal (preimage_mono subset_closure)
        (isClosed_closure.preimage continuous_subtype_val)
    have hx' : x ∈ interior ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' closure S) :=
      interior_mono hcl hx
    rw [mem_interior] at hx'
    obtain ⟨W, hW_sub, hW_open, hxW⟩ := hx'
    rw [isOpen_induced_iff] at hW_open
    obtain ⟨U, hU_open, rfl⟩ := hW_open
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open x.1 hxW
    let u : ℝ := max 0 (x.1 - ε / 2)
    let v : ℝ := min 1 (x.1 + ε / 2)
    have huv : u < v := by
      dsimp only [u, v]
      rw [lt_min_iff, max_lt_iff, max_lt_iff]
      exact ⟨⟨zero_lt_one, by linarith [x.2.2]⟩, ⟨by linarith [x.2.1], by linarith⟩⟩
    have hIoo_sub : Set.Ioo u v ⊆ closure S := fun y hy ↦ by
      have hy_Icc : y ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(le_max_left _ _).trans hy.1.le, hy.2.le.trans (min_le_left _ _)⟩
      have hy_ball : y ∈ Metric.ball x.1 ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1, le_max_right 0 (x.1 - ε / 2)],
          by linarith [hy.2, min_le_right 1 (x.1 + ε / 2)]⟩
      have hyW : (⟨y, hy_Icc⟩ : Set.Icc (0 : ℝ) 1) ∈
          (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' U := hball hy_ball
      exact hW_sub hyW
    have hmid : (u + v) / 2 ∈ interior (closure S) :=
      interior_maximal hIoo_sub isOpen_Ioo ⟨by linarith, by linarith⟩
    rw [hnd] at hmid
    exact notMem_empty _ hmid

private lemma isNowhereDense_singleton_real (y : ℝ) : IsNowhereDense ({y} : Set ℝ) := by
  rw [isClosed_singleton.isNowhereDense_iff]
  exact interior_singleton y

/-- Suppose $B \subseteq \mathbb{R}$ is bounded and nowhere dense, $D > 0$, and every positive
power multiple $m^k x$ ($k \ge 1$) decomposes as $z / D + b$ with $z \in \mathbb{Z}$ and
$b \in B$. Then for every $r \in \mathbb{Q}$ and every nonzero $c \in \mathbb{Q}$, the set
$\{\{m^k (r + c x)\} \mid k \in \mathbb{N}\}$ is contained in a nowhere-dense subset of
$\mathbb{R}$. -/
theorem exists_isNowhereDense_superset_range_fract_pow_mul_rat_add_mul
    {m D : ℕ} (hD : 0 < D) {B : Set ℝ} (hB_bdd : Bornology.IsBounded B)
    (hB_nd : IsNowhereDense B) {x : ℝ}
    (hx : ∀ k ≥ 1, ∃ z : ℤ, ∃ b ∈ B, (m : ℝ) ^ k * x = (z : ℝ) / (D : ℝ) + b)
    (r c : ℚ) (hc : c ≠ 0) :
    ∃ S : Set ℝ, IsNowhereDense S ∧
      Set.range (fun k : ℕ ↦ Int.fract ((m : ℝ) ^ k * ((r : ℝ) + (c : ℝ) * x))) ⊆ S := by
  obtain ⟨R, hR⟩ := hB_bdd.exists_pos_norm_le
  let Q : ℕ := r.den * (c.den * D)
  have hQ_pos : 0 < Q := mul_pos r.pos (mul_pos c.pos hD)
  have hQZ_pos : (0 : ℤ) < (Q : ℤ) := Nat.cast_pos.mpr hQ_pos
  have hQR_ne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ_pos.ne'
  have hcR_ne : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc
  let K : ℕ := ⌈1 + |(c : ℝ)| * R⌉₊ + 1
  let F : Fin Q → ℤ → Set ℝ :=
    fun j n ↦ (fun b : ℝ ↦ ((j.1 : ℝ) / (Q : ℝ) - (n : ℝ)) + (c : ℝ) * b) '' B
  let S : Set ℝ :=
    {Int.fract ((r : ℝ) + (c : ℝ) * x)} ∪
      ⋃ j : Fin Q, ⋃ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), F j n
  have hF_nd (j : Fin Q) (n : ℤ) : IsNowhereDense (F j n) := by
    let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ (c : ℝ) hcR_ne).trans
      (Homeomorph.addLeft ((j.1 : ℝ) / (Q : ℝ) - (n : ℝ)))
    have heq : F j n = e '' B := by
      ext y; simp [F, e]
    rw [heq]
    exact e.isInducing.isNowhereDense_image hB_nd
  have hS_nd : IsNowhereDense S :=
    (isNowhereDense_singleton_real _).union
      (IsNowhereDense.iUnion fun j ↦ IsNowhereDense.biUnion fun n _ ↦ hF_nd j n)
  refine ⟨S, hS_nd, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Or.inl (by simp)
  · right
    obtain ⟨z, b, hbB, hxk⟩ := hx k hk
    have hDR_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hr_den_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    have hc_den_ne : (c.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr c.pos.ne'
    let N : ℤ := (m : ℤ) ^ k * r.num * ((c.den : ℤ) * (D : ℤ)) + c.num * z * (r.den : ℤ)
    have hrat_eq : (m : ℝ) ^ k * (r : ℝ) + (c : ℝ) * ((z : ℝ) / (D : ℝ)) =
        (N : ℝ) / (Q : ℝ) := by
      rw [Rat.cast_def r, Rat.cast_def c]
      dsimp only [N, Q]
      push_cast
      field_simp [hDR_ne, hr_den_ne, hc_den_ne]
    have hmod_nn : 0 ≤ N % (Q : ℤ) := Int.emod_nonneg N hQZ_pos.ne'
    have hmod_lt : N % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos N hQZ_pos
    let j : Fin Q := ⟨(N % (Q : ℤ)).toNat, by omega⟩
    have hjR : (j.1 : ℝ) = ((N % (Q : ℤ) : ℤ) : ℝ) := by
      dsimp only [j]
      exact_mod_cast Int.toNat_of_nonneg hmod_nn
    have hdiv_mod : (N : ℝ) / (Q : ℝ) =
        ((N / (Q : ℤ) : ℤ) : ℝ) + (j.1 : ℝ) / (Q : ℝ) := by
      have hN : (N : ℝ) = (Q : ℝ) * ((N / (Q : ℤ) : ℤ) : ℝ) + (j.1 : ℝ) := by
        rw [hjR]
        exact_mod_cast (Int.mul_ediv_add_emod N (Q : ℤ)).symm
      rw [hN, add_div, mul_div_cancel_left₀ _ hQR_ne]
    have hexpand : (m : ℝ) ^ k * ((r : ℝ) + (c : ℝ) * x) =
        ((j.1 : ℝ) / (Q : ℝ) + (c : ℝ) * b) + ((N / (Q : ℤ) : ℤ) : ℝ) := by
      calc
        (m : ℝ) ^ k * ((r : ℝ) + (c : ℝ) * x)
            = (m : ℝ) ^ k * (r : ℝ) + (c : ℝ) * ((m : ℝ) ^ k * x) := by ring
        _ = (m : ℝ) ^ k * (r : ℝ) + (c : ℝ) * ((z : ℝ) / (D : ℝ) + b) := by rw [hxk]
        _ = ((m : ℝ) ^ k * (r : ℝ) + (c : ℝ) * ((z : ℝ) / (D : ℝ))) + (c : ℝ) * b := by ring
        _ = ((j.1 : ℝ) / (Q : ℝ) + (c : ℝ) * b) + ((N / (Q : ℤ) : ℤ) : ℝ) := by
          rw [hrat_eq, hdiv_mod]; ring
    let u : ℝ := (j.1 : ℝ) / (Q : ℝ) + (c : ℝ) * b
    have hfract_eq : Int.fract ((m : ℝ) ^ k * ((r : ℝ) + (c : ℝ) * x)) = Int.fract u := by
      rw [hexpand, Int.fract_add_intCast]
    have hj_le : (j.1 : ℝ) / (Q : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hQ_pos)).mpr (Nat.cast_le.mpr j.isLt.le)
    have hj_nn : 0 ≤ (j.1 : ℝ) / (Q : ℝ) := by positivity
    have hb_norm : |b| ≤ R := by simpa only [Real.norm_eq_abs] using hR.2 b hbB
    have hcb_abs : |(c : ℝ) * b| ≤ |(c : ℝ)| * R := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb_norm (abs_nonneg _)
    have hu_abs : |u| ≤ 1 + |(c : ℝ)| * R := by
      dsimp only [u]
      linarith [(abs_add_le ((j.1 : ℝ) / (Q : ℝ)) ((c : ℝ) * b)),
        abs_of_nonneg hj_nn, hcb_abs]
    have hKR : 1 + |(c : ℝ)| * R < (K : ℝ) := by
      dsimp only [K]; push_cast
      linarith [Nat.le_ceil (1 + |(c : ℝ)| * R)]
    have hfl_mem : ⌊u⌋ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
      rw [Finset.mem_Icc]
      obtain ⟨hu_lo, hu_hi⟩ := abs_le.mp hu_abs
      refine ⟨?_, ?_⟩
      · refine Int.le_floor.mpr ?_
        push_cast; linarith
      · refine Int.floor_le_iff.mpr ?_
        push_cast; linarith
    rw [hfract_eq]
    refine mem_iUnion.mpr ⟨j, mem_biUnion hfl_mem ⟨b, hbB, ?_⟩⟩
    rw [Int.fract]
    dsimp only [u]
    ring

end NowhereDenseGrid

/-! ### Integer expanding maps, universal expansions, and Remark 1.4 -/

section IntegerBetaMap

/-- For any natural number $m$ and real number $x$, every iterate $k \ge 1$ of `betaMap m`
satisfies `(betaMap m)^[k] x = Int.fract (m ^ k * x)`. -/
theorem iterate_betaMap_natCast_of_one_le (m : ℕ) (x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (betaMap (m : ℝ))^[k] x = Int.fract ((m : ℝ) ^ k * x) := by
  cases k with
  | zero => exact absurd hk (Nat.not_succ_le_zero 0)
  | succ n =>
    induction n with
    | zero => simp [betaMap_apply]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih (Nat.succ_pos n), betaMap_apply]
      have hy := congrArg ((m : ℝ) * ·) (Int.fract_add_floor ((m : ℝ) ^ (n + 1) * x))
      have hmul : (m : ℝ) * Int.fract ((m : ℝ) ^ (n + 1) * x) =
          (m : ℝ) ^ (n + 1 + 1) * x + ((-((m : ℤ) * ⌊(m : ℝ) ^ (n + 1) * x⌋) : ℤ) : ℝ) := by
        rw [mul_add] at hy
        push_cast
        rw [pow_succ' (m : ℝ) (n + 1), mul_assoc]
        linarith
      rw [hmul, Int.fract_add_intCast]

/-- For $x \in [0, 1)$ and any natural number $m$, `(betaMap m)^[k] x = Int.fract (m ^ k * x)`
holds for all $k \in \mathbb{N}$. -/
theorem iterate_betaMap_natCast_of_mem_Ico (m : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (k : ℕ) :
    (betaMap (m : ℝ))^[k] x = Int.fract ((m : ℝ) ^ k * x) := by
  cases k with
  | zero => simpa using (Int.fract_eq_self.mpr hx).symm
  | succ n => exact iterate_betaMap_natCast_of_one_le m x (Nat.succ_pos n)

private lemma decomp_pow_mul_of_mapsTo_betaMap {m : ℕ} {A : Set ℝ}
    (hA_inv : Set.MapsTo (betaMap (m : ℝ)) A A) {x : ℝ} (hx : x ∈ A) :
    ∀ k ≥ 1, ∃ z : ℤ, ∃ b ∈ A, (m : ℝ) ^ k * x = (z : ℝ) / ((1 : ℕ) : ℝ) + b := fun k hk ↦ by
  refine ⟨⌊(m : ℝ) ^ k * x⌋, (betaMap (m : ℝ))^[k] x, (hA_inv.iterate k) hx, ?_⟩
  rw [iterate_betaMap_natCast_of_one_le m x hk, Nat.cast_one, div_one, add_comm,
    Int.fract_add_floor]

private lemma not_eq_rat_add_mul_of_orbit_not_subset {m : ℕ} {B : Set ℝ}
    (hB_bdd : Bornology.IsBounded B) (hB_nd : IsNowhereDense B) {x : ℝ}
    (hx : ∀ k ≥ 1, ∃ z : ℤ, ∃ b ∈ B, (m : ℝ) ^ k * x = (z : ℝ) / ((1 : ℕ) : ℝ) + b) {u : ℝ}
    (hu : ∀ S : Set ℝ, IsNowhereDense S →
      ¬ Set.range (fun k : ℕ ↦ Int.fract ((m : ℝ) ^ k * u)) ⊆ S)
    (r c : ℚ) (hc : c ≠ 0) :
    u ≠ (r : ℝ) + (c : ℝ) * x := by
  intro heq
  obtain ⟨S, hS_nd, hS_sub⟩ :=
    exists_isNowhereDense_superset_range_fract_pow_mul_rat_add_mul
      Nat.zero_lt_one hB_bdd hB_nd hx r c hc
  rw [← heq] at hS_sub
  exact hu S hS_nd hS_sub

private lemma sub_add_div_subset_irrational_of_orbit_not_subset {m : ℕ} {B : Set ℝ}
    (hB_bdd : Bornology.IsBounded B) (hB_nd : IsNowhereDense B)
    (hB_decomp : ∀ x ∈ B, ∀ k ≥ 1, ∃ z : ℤ, ∃ b ∈ B,
      (m : ℝ) ^ k * x = (z : ℝ) / ((1 : ℕ) : ℝ) + b)
    {u : ℝ} (hu0 : u ≠ 0)
    (hu : ∀ S : Set ℝ, IsNowhereDense S →
      ¬ Set.range (fun k : ℕ ↦ Int.fract ((m : ℝ) ^ k * u)) ⊆ S) :
    ((· - u) '' B) ⊆ {y : ℝ | Irrational y} ∧
      ((· + u) '' B) ⊆ {y : ℝ | Irrational y} ∧
      ((· / u) '' (B \ {0})) ⊆ {y : ℝ | Irrational y} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hxB, rfl⟩ ⟨r, hr⟩
    refine not_eq_rat_add_mul_of_orbit_not_subset hB_bdd hB_nd (hB_decomp x hxB) hu
      (-r) 1 one_ne_zero ?_
    dsimp only at hr
    push_cast; linarith
  · rintro _ ⟨x, hxB, rfl⟩ ⟨r, hr⟩
    refine not_eq_rat_add_mul_of_orbit_not_subset hB_bdd hB_nd (hB_decomp x hxB) hu
      r (-1) (by norm_num) ?_
    dsimp only at hr
    push_cast; linarith
  · rintro _ ⟨x, ⟨hxB, hx0⟩, rfl⟩ ⟨r, hr⟩
    dsimp only at hr
    have hx_eq : x = (r : ℝ) * u := (div_eq_iff hu0).mp hr.symm
    have hr0 : r ≠ 0 := fun h0 ↦ hx0 (by simp [hx_eq, h0])
    have hrR0 : (r : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hr0
    refine not_eq_rat_add_mul_of_orbit_not_subset hB_bdd hB_nd (hB_decomp x hxB) hu
      0 r⁻¹ (inv_ne_zero hr0) ?_
    push_cast; rw [zero_add, hx_eq, inv_mul_cancel_left₀ hrR0]

/-- Let $m \ge 2$ and let $A \subseteq [0, 1)$ be a nowhere-dense subset mapped into itself by
`betaMap m`. For every $t \in (0, 1)$ having universal base-$m$ digits, each of $A - t$, $A + t$,
and $(A \setminus \{0\}) / t$ consists solely of irrational numbers. -/
theorem sub_add_div_subset_irrational_of_hasUniversalDigits {m : ℕ} (hm : 2 ≤ m) {A : Set ℝ}
    (hA_sub : A ⊆ Set.Ico (0 : ℝ) 1) (hA_nd : IsNowhereDense A)
    (hA_inv : Set.MapsTo (betaMap (m : ℝ)) A A) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (ht_univ : Real.HasUniversalDigits m t) :
    ((· - t) '' A) ⊆ {y : ℝ | Irrational y} ∧
      ((· + t) '' A) ⊆ {y : ℝ | Irrational y} ∧
      ((· / t) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} :=
  sub_add_div_subset_irrational_of_orbit_not_subset
    ((Metric.isBounded_Ico (0 : ℝ) 1).subset hA_sub) hA_nd
    (fun _ hx ↦ decomp_pow_mul_of_mapsTo_betaMap hA_inv hx) ht.1.ne'
    (fun _ hS ↦ ht_univ.not_subset_of_isNowhereDense (Nat.lt_of_lt_of_le Nat.one_lt_two hm) hS)

/-- Let $m \ge 2$ and let $A \subseteq [0, 1)$ be a nowhere-dense subset mapped into itself by
`betaMap m`. For every $t > 1$ such that $1 / t$ has universal base-$m$ digits, the dilated set
$t (A \setminus \{0\})$ consists solely of irrational numbers. -/
theorem mul_subset_irrational_of_inv_hasUniversalDigits {m : ℕ} (hm : 2 ≤ m) {A : Set ℝ}
    (hA_sub : A ⊆ Set.Ico (0 : ℝ) 1) (hA_nd : IsNowhereDense A)
    (hA_inv : Set.MapsTo (betaMap (m : ℝ)) A A) {t : ℝ} (ht : 1 < t)
    (ht_univ : Real.HasUniversalDigits m (1 / t)) :
    ((t * ·) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hinv_Ioo : 1 / t ∈ Set.Ioo (0 : ℝ) 1 := ⟨one_div_pos.mpr ht0, (div_lt_one ht0).mpr ht⟩
  have hdiv :=
    (sub_add_div_subset_irrational_of_hasUniversalDigits hm hA_sub hA_nd hA_inv hinv_Ioo
      ht_univ).2.2
  rintro _ ⟨x, hx, rfl⟩
  refine hdiv ⟨x, hx, ?_⟩
  dsimp only
  rw [one_div, div_inv_eq_mul, mul_comm]

private lemma mul_subset_irrational_of_fract_inv_hasUniversalDigits {m : ℕ} (hm : 2 ≤ m)
    {A : Set ℝ} (hA_sub : A ⊆ Set.Ico (0 : ℝ) 1) (hA_nd : IsNowhereDense A)
    (hA_inv : Set.MapsTo (betaMap (m : ℝ)) A A) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (ht_inv_univ : Real.HasUniversalDigits m (Int.fract t⁻¹)) :
    ((t * ·) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} := by
  rintro _ ⟨x, ⟨hxA, hx0⟩, rfl⟩ ⟨r, hr⟩
  dsimp only at hr
  have hr0 : r ≠ 0 := fun h0 ↦ hx0 <| by
    have hmul : t * x = 0 := by simpa [h0] using hr.symm
    exact (mul_eq_zero.mp hmul).resolve_left ht.1.ne'
  have hrR0 : (r : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hr0
  have htinv_eq : t⁻¹ = (r : ℝ)⁻¹ * x := by
    refine mul_left_cancel₀ ht.1.ne' ?_
    rw [mul_inv_cancel₀ ht.1.ne', ← mul_assoc, mul_comm t (r : ℝ)⁻¹, mul_assoc, ← hr,
      inv_mul_cancel₀ hrR0]
  refine not_eq_rat_add_mul_of_orbit_not_subset
    ((Metric.isBounded_Ico (0 : ℝ) 1).subset hA_sub) hA_nd
    (decomp_pow_mul_of_mapsTo_betaMap hA_inv hxA)
    (fun _ hS ↦
      ht_inv_univ.not_subset_of_isNowhereDense (Nat.lt_of_lt_of_le Nat.one_lt_two hm) hS)
    (-⌊t⁻¹⌋) r⁻¹ (inv_ne_zero hr0) ?_
  rw [Int.fract, htinv_eq]
  push_cast
  ring

/-- For any $q \ge 2$ and Lebesgue almost every $a \in (0, 1)$, both $k \mapsto q^k a$ and
$k \mapsto q^k a^{-1}$ are equidistributed modulo $1$. -/
theorem ae_restrict_Ioo_isEquidistributedModOne_and_inv {q : ℕ} (hq : 2 ≤ q) :
    ∀ᵐ a ∂(MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)),
      Real.IsEquidistributedModOne (fun k : ℕ ↦ (q : ℝ) ^ k * a) ∧
        Real.IsEquidistributedModOne (fun k : ℕ ↦ (q : ℝ) ^ k * a⁻¹) := by
  have hq1 : 1 < q := Nat.lt_of_lt_of_le Nat.one_lt_two hq
  filter_upwards [Real.ae_restrict_Ioo_isNormalInBase_and_inv hq1] with a ⟨ha, hainv⟩
  refine ⟨ha.isEquidistributedModOne,
    hainv.isEquidistributedModOne.congr_eventually (Eventually.of_forall fun k ↦ ?_)⟩
  have hexp : (q : ℝ) ^ k * a⁻¹ =
      (q : ℝ) ^ k * Int.fract a⁻¹ + (((q : ℤ) ^ k * ⌊a⁻¹⌋ : ℤ) : ℝ) := by
    conv_lhs => rw [← Int.fract_add_floor a⁻¹]
    push_cast
    ring
  rw [hexp, Int.fract_add_intCast]

/-- Let $m \ge 2$ and let $A \subseteq [0, 1)$ be a nowhere-dense subset mapped into itself by
`betaMap m`. For Lebesgue almost every $t \in (0, 1)$, all four sets $A - t$, $A + t$,
$t (A \setminus \{0\})$, and $(A \setminus \{0\}) / t$ consist solely of irrational numbers. -/
theorem ae_restrict_Ioo_sub_add_mul_div_subset_irrational {m : ℕ} (hm : 2 ≤ m) {A : Set ℝ}
    (hA_sub : A ⊆ Set.Ico (0 : ℝ) 1) (hA_nd : IsNowhereDense A)
    (hA_inv : Set.MapsTo (betaMap (m : ℝ)) A A) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ((· - t) '' A) ⊆ {y : ℝ | Irrational y} ∧
        ((· + t) '' A) ⊆ {y : ℝ | Irrational y} ∧
        ((t * ·) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} ∧
        ((· / t) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} := by
  have hm1 : 1 < m := Nat.lt_of_lt_of_le Nat.one_lt_two hm
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    Real.ae_restrict_Ioo_hasUniversalDigits_and_inv hm1] with t ht ⟨ht_univ, ht_inv⟩
  obtain ⟨hsub, hadd, hdiv⟩ :=
    sub_add_div_subset_irrational_of_hasUniversalDigits hm hA_sub hA_nd hA_inv ht ht_univ
  exact ⟨hsub, hadd,
    mul_subset_irrational_of_fract_inv_hasUniversalDigits hm hA_sub hA_nd hA_inv ht ht_inv, hdiv⟩

/-- For $m \ge 2$ and any $t \in (0, 1)$ having universal base-$m$ digits, the forward orbit
$\{T^n(t) \mid n \in \mathbb{N}\}$ under $T = \mathrm{betaMap}\, m$ has closure $[0, 1]$. -/
theorem closure_range_iterate_betaMap_of_hasUniversalDigits {m : ℕ} (hm : 2 ≤ m) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (ht_univ : Real.HasUniversalDigits m t) :
    closure (Set.range fun n : ℕ ↦ (betaMap (m : ℝ))^[n] t) = Set.Icc (0 : ℝ) 1 := by
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ isClosed_Icc
    rintro _ ⟨n, rfl⟩
    have hm_Ico : (betaMap (m : ℝ))^[n] t ∈ Set.Ico (0 : ℝ) 1 :=
      ((mapsTo_betaMap_Ico (m : ℝ)).iterate n) ⟨ht.1.le, ht.2⟩
    exact ⟨hm_Ico.1, hm_Ico.2.le⟩
  · refine (ht_univ.Icc_subset_closure_range_fract_pow_mul
      (Nat.lt_of_lt_of_le Nat.one_lt_two hm)).trans (closure_mono ?_)
    rintro _ ⟨n, rfl⟩
    exact ⟨n, iterate_betaMap_natCast_of_mem_Ico m ⟨ht.1.le, ht.2⟩ n⟩

/-- If a base-$m$ digit sequence $a : \mathbb{N} \to \mathrm{Fin}\, m$ has a universal shifted tail
$j \mapsto a(j + i)$, then $\mathrm{ofDigits}(a)$ has universal base-$m$ digits. -/
theorem hasUniversalDigits_of_shift_isUniversalDigits {m i : ℕ} {a : ℕ → Fin m}
    (ha : Real.IsUniversalDigits (fun j ↦ a (j + i))) :
    Real.HasUniversalDigits m (Real.ofDigits a) :=
  Real.hasUniversalDigits_iff.mpr ⟨a, rfl, ha.shift_add⟩

end IntegerBetaMap

/-! ### Open dynamical survival sets avoiding an interval hole -/

section OpenSurvivalSet

/-- The survival set $\{x \in [0, 1) \mid \forall n \in \mathbb{N},\, T^{[n]}(x) \notin H\}$ of an
interval map $T : \mathbb{R} \to \mathbb{R}$ avoiding a hole $H \subseteq \mathbb{R}$. -/
def openSurvivalSet (T : ℝ → ℝ) (H : Set ℝ) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 | ∀ n : ℕ, T^[n] x ∉ H}

/-- Definitional expansion of `Papers.arxiv_2103_12914.openSurvivalSet`. -/
theorem openSurvivalSet_def (T : ℝ → ℝ) (H : Set ℝ) :
    openSurvivalSet T H = {x ∈ Set.Ico (0 : ℝ) 1 | ∀ n : ℕ, T^[n] x ∉ H} := rfl

@[simp, grind =]
theorem mem_openSurvivalSet_iff {T : ℝ → ℝ} {H : Set ℝ} {x : ℝ} :
    x ∈ openSurvivalSet T H ↔ x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ n : ℕ, T^[n] x ∉ H := Iff.rfl

/-- Every element of `openSurvivalSet T H` belongs to $[0, 1)$. -/
theorem openSurvivalSet_subset_Ico (T : ℝ → ℝ) (H : Set ℝ) :
    openSurvivalSet T H ⊆ Set.Ico (0 : ℝ) 1 := fun _ hx ↦ hx.1

/-- If $T$ maps $[0, 1)$ into $[0, 1)$, then `openSurvivalSet T H` is forward-invariant under
$T$. -/
theorem mapsTo_openSurvivalSet {T : ℝ → ℝ}
    (hT : Set.MapsTo T (Set.Ico (0 : ℝ) 1) (Set.Ico (0 : ℝ) 1)) (H : Set ℝ) :
    Set.MapsTo T (openSurvivalSet T H) (openSurvivalSet T H) := by
  intro x hx
  rw [mem_openSurvivalSet_iff] at hx ⊢
  refine ⟨hT hx.1, fun n ↦ ?_⟩
  rw [← Function.iterate_succ_apply]
  exact hx.2 (n + 1)

/-- For $m \ge 2$ and any nonempty open hole $(a, b) \subseteq [0, 1)$, the survival set
`openSurvivalSet (betaMap m) (Set.Ioo a b)` is nowhere dense in $\mathbb{R}$. -/
theorem isNowhereDense_openSurvivalSet_betaMap {m : ℕ} (hm : 2 ≤ m) {a b : ℝ} (hab : a < b)
    (hsub : Set.Ioo a b ⊆ Set.Ico (0 : ℝ) 1) :
    IsNowhereDense (openSurvivalSet (betaMap (m : ℝ)) (Set.Ioo a b)) := by
  set S : Set ℝ := openSurvivalSet (betaMap (m : ℝ)) (Set.Ioo a b)
  rw [IsNowhereDense, eq_empty_iff_forall_notMem]
  intro x₀ hx₀
  have hcl_Icc : closure S ⊆ Set.Icc (0 : ℝ) 1 :=
    closure_minimal ((openSurvivalSet_subset_Ico _ _).trans Ico_subset_Icc_self) isClosed_Icc
  have hx₀_Ioo : x₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [← interior_Icc]
    exact interior_mono hcl_Icc hx₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let u : ℝ := max 0 (x₀ - ε / 2)
  let v : ℝ := min 1 (x₀ + ε / 2)
  have hu : 0 ≤ u := le_max_left 0 _
  have hv : v ≤ 1 := min_le_left 1 _
  have huv : u < v := by
    dsimp only [u, v]
    rw [lt_min_iff, max_lt_iff, max_lt_iff]
    exact ⟨⟨zero_lt_one, by linarith [hx₀_Ioo.2]⟩, ⟨by linarith [hx₀_Ioo.1], by linarith⟩⟩
  have hIoo_cl : Set.Ioo u v ⊆ closure S := fun y hy ↦ by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1, le_max_right 0 (x₀ - ε / 2)],
      by linarith [hy.2, min_le_right 1 (x₀ + ε / 2)]⟩
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_lt_two hm
  have hm0 : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans hm1
  obtain ⟨n, w, _, hne, hcyl_sub⟩ := exists_betaCylinder_subset_Ioo hm1 hu huv hv 0
  obtain ⟨c, _, k, _, hcyl_eq, haff, _⟩ := exists_Ico_eq_betaCylinder_of_nonempty hm0 n w hne
  rw [upperBetaOrbit_natCast (by omega : 1 ≤ m) k] at hcyl_eq
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ n := pow_pos hm0 n
  let W : Set ℝ := Set.Ioo (c + a / (m : ℝ) ^ n) (c + b / (m : ℝ) ^ n)
  have hW_ab {y : ℝ} (hy : y ∈ W) : (m : ℝ) ^ n * (y - c) ∈ Set.Ioo a b := by
    have h1 : a < (y - c) * (m : ℝ) ^ n :=
      (div_lt_iff₀ hpow_pos).mp (show a / (m : ℝ) ^ n < y - c by linarith [hy.1])
    have h2 : (y - c) * (m : ℝ) ^ n < b :=
      (lt_div_iff₀ hpow_pos).mp (show y - c < b / (m : ℝ) ^ n by linarith [hy.2])
    exact ⟨by linarith, by linarith⟩
  have hW_cyl : W ⊆ betaCylinder (m : ℝ) n w := fun y hy ↦ by
    have hy_Ico : (m : ℝ) ^ n * (y - c) ∈ Set.Ico (0 : ℝ) 1 := hsub (hW_ab hy)
    rw [hcyl_eq]
    exact ⟨by linarith [nonneg_of_mul_nonneg_right hy_Ico.1 hpow_pos],
      by linarith [(div_lt_div_iff_of_pos_right hpow_pos).mpr hy_Ico.2,
        show c + (m : ℝ) ^ n * (y - c) / (m : ℝ) ^ n = y by field_simp [hpow_pos.ne']; ring]⟩
  have hW_disj : ∀ y ∈ W, y ∉ S := fun y hy hyS ↦ by
    have hit_eq : (betaMap (m : ℝ))^[n] y = (m : ℝ) ^ n * (y - c) := haff y (hW_cyl hy)
    exact (mem_openSurvivalSet_iff.mp hyS).2 n (hit_eq ▸ hW_ab hy)
  let w₀ : ℝ := c + ((a + b) / 2) / (m : ℝ) ^ n
  have hw₀ : w₀ ∈ W := by
    have hlo : a / (m : ℝ) ^ n < ((a + b) / 2) / (m : ℝ) ^ n :=
      (div_lt_div_iff_of_pos_right hpow_pos).mpr (by linarith [hab])
    have hhi : ((a + b) / 2) / (m : ℝ) ^ n < b / (m : ℝ) ^ n :=
      (div_lt_div_iff_of_pos_right hpow_pos).mpr (by linarith [hab])
    exact ⟨by dsimp only [w₀]; linarith, by dsimp only [w₀]; linarith⟩
  have hw₀_cl : w₀ ∈ closure S := hIoo_cl (hcyl_sub (hW_cyl hw₀))
  obtain ⟨z, hzW, hzS⟩ := mem_closure_iff.mp hw₀_cl W isOpen_Ioo hw₀
  exact hW_disj z hzW hzS

/-- For $m \ge 2$, any nonempty open hole $(a, b) \subseteq [0, 1)$, and any $t \in (0, 1)$ with
universal base-$m$ digits, the sets $A - t$, $A + t$, and $(A \setminus \{0\}) / t$ for
$A = \mathrm{openSurvivalSet}\, (\mathrm{betaMap}\, m)\, (a, b)$ consist solely of irrational
numbers. -/
theorem openSurvivalSet_sub_add_div_subset_irrational {m : ℕ} (hm : 2 ≤ m) {a b : ℝ}
    (hab : a < b) (hsub : Set.Ioo a b ⊆ Set.Ico (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (ht_univ : Real.HasUniversalDigits m t) :
    ((· - t) '' openSurvivalSet (betaMap (m : ℝ)) (Set.Ioo a b)) ⊆ {y : ℝ | Irrational y} ∧
      ((· + t) '' openSurvivalSet (betaMap (m : ℝ)) (Set.Ioo a b)) ⊆ {y : ℝ | Irrational y} ∧
      ((· / t) '' (openSurvivalSet (betaMap (m : ℝ)) (Set.Ioo a b) \ {0})) ⊆
        {y : ℝ | Irrational y} :=
  sub_add_div_subset_irrational_of_hasUniversalDigits hm
    (openSurvivalSet_subset_Ico _ _)
    (isNowhereDense_openSurvivalSet_betaMap hm hab hsub)
    (mapsTo_openSurvivalSet (mapsTo_betaMap_Ico (m : ℝ)) _)
    ht ht_univ

/-- For $m \ge 2$, any nonempty open hole $(a, b) \subseteq [0, 1)$, and any $t > 1$ such that
$1 / t$ has universal base-$m$ digits, $t (A \setminus \{0\})$ consists solely of irrational
numbers for $A = \mathrm{openSurvivalSet}\, (\mathrm{betaMap}\, m)\, (a, b)$. -/
theorem openSurvivalSet_mul_subset_irrational {m : ℕ} (hm : 2 ≤ m) {a b : ℝ}
    (hab : a < b) (hsub : Set.Ioo a b ⊆ Set.Ico (0 : ℝ) 1) {t : ℝ}
    (ht : 1 < t) (ht_univ : Real.HasUniversalDigits m (1 / t)) :
    ((t * ·) '' (openSurvivalSet (betaMap (m : ℝ)) (Set.Ioo a b) \ {0})) ⊆
      {y : ℝ | Irrational y} :=
  mul_subset_irrational_of_inv_hasUniversalDigits hm
    (openSurvivalSet_subset_Ico _ _)
    (isNowhereDense_openSurvivalSet_betaMap hm hab hsub)
    (mapsTo_openSurvivalSet (mapsTo_betaMap_Ico (m : ℝ)) _)
    ht ht_univ

/-- Non-vacuity witness for the ternary open survival set avoiding the middle-third hole
$(1 / 3, 2 / 3)$: the nonzero point $2 / 3$ belongs to
`openSurvivalSet (betaMap 3) (Set.Ioo (1 / 3) (2 / 3)) \ {0}`. -/
theorem two_thirds_mem_openSurvivalSet_betaMap_three_diff_zero :
    (2 / 3 : ℝ) ∈ openSurvivalSet (betaMap 3) (Set.Ioo (1 / 3) (2 / 3)) \ {0} := by
  refine ⟨mem_openSurvivalSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩, fun n ↦ ?_⟩, by norm_num⟩
  cases n with
  | zero => norm_num
  | succ k =>
    have hit_zero : (betaMap 3)^[k + 1] (2 / 3 : ℝ) = 0 := by
      induction k with
      | zero =>
        rw [zero_add, Function.iterate_one, betaMap_apply,
          show (3 : ℝ) * (2 / 3 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, Int.fract_intCast]
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih, betaMap_zero]
    rw [hit_zero]
    norm_num

end OpenSurvivalSet

/-! ### Base-$m$ radix projections of subshifts and subshifts of finite type -/

section SubshiftProjections

private lemma ofDigits_image_subshift_subset_Icc {m : ℕ}
    (X : SymbolicDynamics.FullShift.Subshift (Fin m) ℕ) :
    Real.ofDigits '' (X : Set (ℕ → Fin m)) ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro _ ⟨a, _, rfl⟩
  exact ⟨Real.ofDigits_nonneg a, Real.ofDigits_le_one a⟩

private lemma decomp_pow_mul_of_mem_ofDigits_subshift {m : ℕ}
    (X : SymbolicDynamics.FullShift.Subshift (Fin m) ℕ) {x : ℝ}
    (hx : x ∈ Real.ofDigits '' (X : Set (ℕ → Fin m))) :
    ∀ k ≥ 1, ∃ z : ℤ, ∃ b ∈ Real.ofDigits '' (X : Set (ℕ → Fin m)),
      (m : ℝ) ^ k * x = (z : ℝ) / ((1 : ℕ) : ℝ) + b := by
  obtain ⟨a, haX, rfl⟩ := hx
  intro k _
  let z : ℤ := ∑ i ∈ Finset.range k, (a i : ℤ) * (m : ℤ) ^ (k - 1 - i)
  have hshift_eq : (fun i : ℕ ↦ a (i + k)) = SymbolicDynamics.FullShift.shift k a := by
    ext i
    simp [SymbolicDynamics.FullShift.shift_apply, Nat.add_comm]
  refine ⟨z, Real.ofDigits (SymbolicDynamics.FullShift.shift k a), ⟨_, X.mapsTo k haX, rfl⟩, ?_⟩
  rw [Real.mul_pow_ofDigits_eq a k, hshift_eq, Nat.cast_one, div_one]
  dsimp only [z]
  push_cast
  rfl

/-- Let $m \ge 2$ and let $X$ be a subshift on $\mathbb{N} \to \mathrm{Fin}\, m$ whose base-$m$
radix projection $A = \mathrm{ofDigits}(X)$ is nowhere dense in $[0, 1]$. For every $t \in (0, 1)$
having universal base-$m$ digits, $A - t$, $A + t$, and $(A \setminus \{0\}) / t$ consist solely of
irrational numbers. -/
theorem subshift_ofDigits_sub_add_div_subset_irrational {m : ℕ} (hm : 2 ≤ m)
    (X : SymbolicDynamics.FullShift.Subshift (Fin m) ℕ)
    (hA_nd : IsNowhereDense ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹'
      (Real.ofDigits '' (X : Set (ℕ → Fin m)))))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (ht_univ : Real.HasUniversalDigits m t) :
    ((· - t) '' (Real.ofDigits '' (X : Set (ℕ → Fin m)))) ⊆ {y : ℝ | Irrational y} ∧
      ((· + t) '' (Real.ofDigits '' (X : Set (ℕ → Fin m)))) ⊆ {y : ℝ | Irrational y} ∧
      ((· / t) '' ((Real.ofDigits '' (X : Set (ℕ → Fin m))) \ {0})) ⊆
        {y : ℝ | Irrational y} := by
  have hA_Icc := ofDigits_image_subshift_subset_Icc X
  exact sub_add_div_subset_irrational_of_orbit_not_subset
    ((Metric.isBounded_Icc (0 : ℝ) 1).subset hA_Icc)
    ((isNowhereDense_preimage_Icc_iff hA_Icc).mp hA_nd)
    (fun _ hx ↦ decomp_pow_mul_of_mem_ofDigits_subshift X hx) ht.1.ne'
    (fun _ hS ↦ ht_univ.not_subset_of_isNowhereDense (Nat.lt_of_lt_of_le Nat.one_lt_two hm) hS)

/-- Let $m \ge 2$ and let $X$ be a subshift on $\mathbb{N} \to \mathrm{Fin}\, m$ whose base-$m$
radix projection $A = \mathrm{ofDigits}(X)$ is nowhere dense in $[0, 1]$. For every $t > 1$ such
that $1 / t$ has universal base-$m$ digits, $t (A \setminus \{0\})$ consists solely of irrational
numbers. -/
theorem subshift_ofDigits_mul_subset_irrational {m : ℕ} (hm : 2 ≤ m)
    (X : SymbolicDynamics.FullShift.Subshift (Fin m) ℕ)
    (hA_nd : IsNowhereDense ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹'
      (Real.ofDigits '' (X : Set (ℕ → Fin m)))))
    {t : ℝ} (ht : 1 < t) (ht_univ : Real.HasUniversalDigits m (1 / t)) :
    ((t * ·) '' ((Real.ofDigits '' (X : Set (ℕ → Fin m))) \ {0})) ⊆
      {y : ℝ | Irrational y} := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hinv_Ioo : 1 / t ∈ Set.Ioo (0 : ℝ) 1 := ⟨one_div_pos.mpr ht0, (div_lt_one ht0).mpr ht⟩
  have hdiv :=
    (subshift_ofDigits_sub_add_div_subset_irrational hm X hA_nd hinv_Ioo ht_univ).2.2
  rintro _ ⟨x, hx, rfl⟩
  refine hdiv ⟨x, hx, ?_⟩
  dsimp only
  rw [one_div, div_inv_eq_mul, mul_comm]

/-- Specialization to subshifts of finite type presented by a finite set $F$ of forbidden patterns
on $\mathbb{N} \to \mathrm{Fin}\, m$: if the base-$m$ radix projection $A$ of
`Subshift.ofForbidden F` is nowhere dense in $[0, 1]$ and $t \in (0, 1)$ has universal base-$m$
digits, then $A - t$, $A + t$, and $(A \setminus \{0\}) / t$ consist solely of irrational
numbers. -/
theorem sft_ofDigits_sub_add_div_subset_irrational {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (F : Finset (SymbolicDynamics.FullShift.Pattern (Fin m) ℕ))
    (hA_nd : IsNowhereDense ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹'
      (Real.ofDigits ''
        ((SymbolicDynamics.FullShift.Subshift.ofForbidden
          (↑F : Set (SymbolicDynamics.FullShift.Pattern (Fin m) ℕ)) :
            SymbolicDynamics.FullShift.Subshift (Fin m) ℕ) : Set (ℕ → Fin m)))))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (ht_univ : Real.HasUniversalDigits m t) :
    ((· - t) '' (Real.ofDigits ''
        ((SymbolicDynamics.FullShift.Subshift.ofForbidden
          (↑F : Set (SymbolicDynamics.FullShift.Pattern (Fin m) ℕ)) :
            SymbolicDynamics.FullShift.Subshift (Fin m) ℕ) : Set (ℕ → Fin m)))) ⊆
        {y : ℝ | Irrational y} ∧
      ((· + t) '' (Real.ofDigits ''
        ((SymbolicDynamics.FullShift.Subshift.ofForbidden
          (↑F : Set (SymbolicDynamics.FullShift.Pattern (Fin m) ℕ)) :
            SymbolicDynamics.FullShift.Subshift (Fin m) ℕ) : Set (ℕ → Fin m)))) ⊆
        {y : ℝ | Irrational y} ∧
      ((· / t) '' ((Real.ofDigits ''
        ((SymbolicDynamics.FullShift.Subshift.ofForbidden
          (↑F : Set (SymbolicDynamics.FullShift.Pattern (Fin m) ℕ)) :
            SymbolicDynamics.FullShift.Subshift (Fin m) ℕ) : Set (ℕ → Fin m))) \ {0})) ⊆
        {y : ℝ | Irrational y} :=
  subshift_ofDigits_sub_add_div_subset_irrational hm _ hA_nd ht ht_univ

/-- Multiplicative specialization to subshifts of finite type presented by a finite set $F$ of
forbidden patterns on $\mathbb{N} \to \mathrm{Fin}\, m$: if the base-$m$ radix projection $A$ of
`Subshift.ofForbidden F` is nowhere dense in $[0, 1]$ and $t > 1$ has $1 / t$ with universal
base-$m$ digits, then $t (A \setminus \{0\})$ consists solely of irrational numbers. -/
theorem sft_ofDigits_mul_subset_irrational {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (F : Finset (SymbolicDynamics.FullShift.Pattern (Fin m) ℕ))
    (hA_nd : IsNowhereDense ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹'
      (Real.ofDigits ''
        ((SymbolicDynamics.FullShift.Subshift.ofForbidden
          (↑F : Set (SymbolicDynamics.FullShift.Pattern (Fin m) ℕ)) :
            SymbolicDynamics.FullShift.Subshift (Fin m) ℕ) : Set (ℕ → Fin m)))))
    {t : ℝ} (ht : 1 < t) (ht_univ : Real.HasUniversalDigits m (1 / t)) :
    ((t * ·) '' ((Real.ofDigits ''
        ((SymbolicDynamics.FullShift.Subshift.ofForbidden
          (↑F : Set (SymbolicDynamics.FullShift.Pattern (Fin m) ℕ)) :
            SymbolicDynamics.FullShift.Subshift (Fin m) ℕ) : Set (ℕ → Fin m))) \ {0})) ⊆
      {y : ℝ | Irrational y} :=
  subshift_ofDigits_mul_subset_irrational hm _ hA_nd ht ht_univ

end SubshiftProjections

/-! ### Nonzero integer multiples of base-$m$ normal numbers -/

section NormalIntegerMultiples

private lemma digits_match_iff_fract_mem_Ico {q : ℕ} [NeZero q] (hq : 1 < q) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) (w : List (Fin q)) (k : ℕ) :
    (∀ i : Fin w.length, Real.digits t q (k + i.1) = w[i.1]) ↔
      (Real.radixVal w : ℝ) / (q : ℝ) ^ w.length ≤ Int.fract ((q : ℝ) ^ k * t) ∧
        Int.fract ((q : ℝ) ^ k * t) < (Real.radixVal w + 1 : ℝ) / (q : ℝ) ^ w.length := by
  have hfract : Int.fract ((q : ℝ) ^ k * t) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  rw [← Set.mem_Ico, ← Real.digits_mem_wordCylinder_iff_of_mem_Ico hfract w,
    PiNat.mem_wordCylinder_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · rw [← Real.digits_add hq ht i k, Nat.add_comm i k]; exact h ⟨i, hi⟩
  · rw [Nat.add_comm k i.1, Real.digits_add hq ht i.1 k]; exact h i.1 i.2

private lemma abs_card_filter_Icc_sub_range_le (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    |(((Finset.Icc 1 N).filter P).card : ℝ) - (((Finset.range N).filter P).card : ℝ)| ≤ 1 := by
  have h1 : ((Finset.range N).filter P).card ≤ ((Finset.Icc 1 N).filter P).card + 1 := by
    refine (Finset.card_le_card
      (t := insert 0 ((Finset.Icc 1 N).filter P)) fun k hk ↦ ?_).trans
      (Finset.card_insert_le _ _)
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨hkpos, hk.1.le⟩, hk.2⟩
  have h2 : ((Finset.Icc 1 N).filter P).card ≤ ((Finset.range N).filter P).card + 1 := by
    refine (Finset.card_le_card
      (t := insert N ((Finset.range N).filter P)) fun k hk ↦ ?_).trans
      (Finset.card_insert_le _ _)
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    rcases eq_or_lt_of_le hk.1.2 with rfl | hklt
    · exact Or.inl rfl
    · exact Or.inr ⟨hklt, hk.2⟩
  have h1R : (((Finset.range N).filter P).card : ℝ) ≤
      (((Finset.Icc 1 N).filter P).card : ℝ) + 1 := by exact_mod_cast h1
  have h2R : (((Finset.Icc 1 N).filter P).card : ℝ) ≤
      (((Finset.range N).filter P).card : ℝ) + 1 := by exact_mod_cast h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma tendsto_range_div_of_Icc_div {P : ℕ → Prop} [DecidablePred P] {L : ℝ}
    (hIcc : Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ))
      atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ (((Finset.range N).filter P).card : ℝ) / (N : ℝ)) atTop (𝓝 L) := by
  have hdiff : Tendsto (fun N : ℕ ↦
      (((Finset.range N).filter P).card : ℝ) / (N : ℝ) -
        (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_atTop_nhds_zero_nat (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    simp only [sub_zero, Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      rw [← sub_div, abs_div, abs_of_pos hNpos, abs_sub_comm]
      exact div_le_div_of_nonneg_right (abs_card_filter_Icc_sub_range_le P N) hNpos.le
  simpa only [zero_add, sub_add_cancel] using hdiff.add hIcc

private def wordOfNat (q : ℕ) [NeZero q] : ℕ → ℕ → List (Fin q)
  | 0, _ => []
  | L + 1, j => wordOfNat q L (j / q) ++ [Fin.ofNat q j]

private lemma length_wordOfNat (q : ℕ) [NeZero q] :
    ∀ L j : ℕ, (wordOfNat q L j).length = L
  | 0, _ => rfl
  | L + 1, _ => by simp [wordOfNat, length_wordOfNat q L]

private lemma radixVal_wordOfNat (q : ℕ) [NeZero q] :
    ∀ {L j : ℕ}, j < q ^ L → Real.radixVal (wordOfNat q L j) = j
  | 0, j, hj => by simp at hj; simp [wordOfNat, hj]
  | L + 1, j, hj => by
    have hdiv : j / q < q ^ L := by
      rw [Nat.div_lt_iff_lt_mul (NeZero.pos q), ← pow_succ]; exact hj
    rw [wordOfNat, Real.radixVal_append_singleton, radixVal_wordOfNat q hdiv, Fin.val_ofNat,
      Nat.div_add_mod]

private lemma isEquidistributedModOne_of_isNormalDigits_digits {q : ℕ} [NeZero q] (hq : 1 < q)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) (hnorm : Real.IsNormalDigits (Real.digits t q)) :
    Real.IsEquidistributedModOne (fun k : ℕ ↦ (q : ℝ) ^ k * t) := by
  set s : ℕ → ℝ := fun k ↦ (q : ℝ) ^ k * t
  rw [Real.isEquidistributedModOne_iff_range]; intro u v hu huv hv
  rw [Metric.tendsto_atTop]; intro ε hε
  have hq_lt : |(q : ℝ)⁻¹| < 1 := by
    rw [abs_of_nonneg (by positivity)]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hq)
  have htend_pow : Tendsto (fun L : ℕ ↦ 3 * ((q : ℝ) ^ L)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq_lt).const_mul 3
  obtain ⟨L₀, hL₀⟩ :=
    (htend_pow.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
  let L : ℕ := max L₀ 1
  have hL_pos : 1 ≤ L := le_max_right L₀ 1
  have hgrid_err : 3 * ((q : ℝ) ^ L)⁻¹ < ε / 2 := hL₀ L (le_max_left L₀ 1)
  let M : ℕ := q ^ L
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (pow_pos (by omega) L)
  have hMR_eq : (M : ℝ) = (q : ℝ) ^ L := by simp [M]
  let g : ℕ → ℕ := fun k ↦ ⌊(M : ℝ) * Int.fract (s k)⌋₊
  have hg_slice (j : ℕ) (hj : j < M) :
      Tendsto (fun N : ℕ ↦ (((Finset.range N).filter fun k ↦ g k = j).card : ℝ) / (N : ℝ))
        atTop (𝓝 ((M : ℝ)⁻¹)) := by
    let w := wordOfNat q L j
    have hw_len : w.length = L := length_wordOfNat q L j
    have hw_ne : w ≠ [] := fun hnil ↦ by
      have h0 := congrArg List.length hnil; rw [hw_len, List.length_nil] at h0; omega
    rw [hMR_eq, ← hw_len]
    refine (hnorm w hw_ne).congr fun N ↦ ?_
    congr 2; apply congrArg Finset.card; ext k
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    rw [digits_match_iff_fract_mem_Ico hq ht w k, radixVal_wordOfNat q hj, hw_len, ← hMR_eq]
    have hnn : 0 ≤ (M : ℝ) * Int.fract (s k) := mul_nonneg hMR_pos.le (Int.fract_nonneg _)
    dsimp only [g, s]
    rw [Nat.floor_eq_iff hnn, div_le_iff₀ hMR_pos, lt_div_iff₀ hMR_pos, mul_comm _ (M : ℝ)]
  have hg_finset (J : Finset ℕ) (hJ : ∀ j ∈ J, j < M) :
      Tendsto (fun N : ℕ ↦ (((Finset.range N).filter fun k ↦ g k ∈ J).card : ℝ) / (N : ℝ))
        atTop (𝓝 ((J.card : ℝ) / (M : ℝ))) := by
    have hsum_tend := tendsto_finsetSum J fun j hj ↦ hg_slice j (hJ j hj)
    rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv] at hsum_tend
    refine hsum_tend.congr fun N ↦ ?_
    rw [← Finset.sum_div, ← Nat.cast_sum]; congr 2
    exact Finset.sum_card_fiberwise_eq_card_filter (Finset.range N) J g
  let J_in : Finset ℕ := Finset.Ico ⌈(M : ℝ) * u⌉₊ ⌊(M : ℝ) * v⌋₊
  have hJ_in_lt : ∀ j ∈ J_in, j < M := fun j hj ↦ (Finset.mem_Ico.mp hj).2.trans_le
    ((Nat.floor_mono (mul_le_of_le_one_right hMR_pos.le hv)).trans_eq (Nat.floor_natCast M))
  let J_out : Finset ℕ := Finset.Ico ⌊(M : ℝ) * u⌋₊ (min M (⌈(M : ℝ) * v⌉₊ + 1))
  have hJ_out_lt : ∀ j ∈ J_out, j < M := fun j hj ↦
    (Finset.mem_Ico.mp hj).2.trans_le (min_le_left _ _)
  have hcard_in : v - u - 3 * ((q : ℝ) ^ L)⁻¹ ≤ (J_in.card : ℝ) / (M : ℝ) := by
    have ha_lt : (⌈(M : ℝ) * u⌉₊ : ℝ) < (M : ℝ) * u + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hMR_pos.le hu)
    have hb_gt : (M : ℝ) * v - 1 < (⌊(M : ℝ) * v⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hdiff : (M : ℝ) * (v - u) - 3 ≤ (J_in.card : ℝ) := by
      dsimp only [J_in]; rw [Nat.card_Ico]
      rcases le_or_gt ⌈(M : ℝ) * u⌉₊ ⌊(M : ℝ) * v⌋₊ with hle | hgt
      · rw [Nat.cast_sub hle]; linarith
      · rw [Nat.sub_eq_zero_of_le hgt.le, Nat.cast_zero]
        linarith [show (⌊(M : ℝ) * v⌋₊ : ℝ) < (⌈(M : ℝ) * u⌉₊ : ℝ) from Nat.cast_lt.mpr hgt]
    rw [le_div_iff₀ hMR_pos, ← hMR_eq]
    exact (show (v - u - 3 * (M : ℝ)⁻¹) * (M : ℝ) = (M : ℝ) * (v - u) - 3 by
      field_simp [hMR_pos.ne']).trans_le hdiff
  have hcard_out : (J_out.card : ℝ) / (M : ℝ) ≤ v - u + 3 * ((q : ℝ) ^ L)⁻¹ := by
    have ha_gt : (M : ℝ) * u - 1 < (⌊(M : ℝ) * u⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hb_le : ((min M (⌈(M : ℝ) * v⌉₊ + 1) : ℕ) : ℝ) ≤ (M : ℝ) * v + 2 := by
      have h1R : ((min M (⌈(M : ℝ) * v⌉₊ + 1) : ℕ) : ℝ) ≤ (⌈(M : ℝ) * v⌉₊ : ℝ) + 1 := by
        exact_mod_cast min_le_right M (⌈(M : ℝ) * v⌉₊ + 1)
      linarith [Nat.ceil_lt_add_one (mul_nonneg hMR_pos.le (hu.trans huv.le))]
    have hdiff : (J_out.card : ℝ) ≤ (M : ℝ) * (v - u) + 3 := by
      dsimp only [J_out]; rw [Nat.card_Ico]
      rcases le_or_gt ⌊(M : ℝ) * u⌋₊ (min M (⌈(M : ℝ) * v⌉₊ + 1)) with hle | hgt
      · rw [Nat.cast_sub hle]; linarith
      · rw [Nat.sub_eq_zero_of_le hgt.le, Nat.cast_zero]
        linarith [mul_nonneg hMR_pos.le (sub_nonneg.mpr huv.le)]
    rw [div_le_iff₀ hMR_pos, ← hMR_eq]; exact hdiff.trans_eq (by field_simp [hMR_pos.ne'])
  have h_in_sub (k : ℕ) (hk : g k ∈ J_in) : u ≤ Int.fract (s k) ∧ Int.fract (s k) ≤ v := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hk
    have hnn : 0 ≤ (M : ℝ) * Int.fract (s k) := mul_nonneg hMR_pos.le (Int.fract_nonneg _)
    have hloR : (M : ℝ) * u ≤ (g k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hlo)
    have hhiR : (g k : ℝ) + 1 ≤ (M : ℝ) * v :=
      (show (g k : ℝ) + 1 = ((g k + 1 : ℕ) : ℝ) by push_cast; rfl).trans_le
        ((Nat.cast_le.mpr hhi).trans (Nat.floor_le (mul_nonneg hMR_pos.le (hu.trans huv.le))))
    exact ⟨le_of_mul_le_mul_left (hloR.trans (Nat.floor_le hnn)) hMR_pos,
      le_of_mul_le_mul_left ((Nat.lt_floor_add_one _).le.trans hhiR) hMR_pos⟩
  have h_out_sup (k : ℕ) (hk : u ≤ Int.fract (s k) ∧ Int.fract (s k) ≤ v) : g k ∈ J_out := by
    rw [Finset.mem_Ico]
    refine ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left hk.1 hMR_pos.le), lt_min ?_ ?_⟩
    · rw [← @Nat.cast_lt ℝ]
      exact (Nat.floor_le (mul_nonneg hMR_pos.le (Int.fract_nonneg _))).trans_lt
        (by simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one (s k)) hMR_pos)
    · have hle_ceil : g k ≤ ⌈(M : ℝ) * v⌉₊ :=
        (Nat.floor_mono (mul_le_mul_of_nonneg_left hk.2 hMR_pos.le)).trans (Nat.floor_le_ceil _)
      omega
  set δ : ℝ := ε - 3 * ((q : ℝ) ^ L)⁻¹
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hg_finset J_in hJ_in_lt) δ (by linarith)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hg_finset J_out hJ_out_lt) δ (by linarith)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have h1 := hN₁ N (le_of_max_le_left hN); have h2 := hN₂ N (le_of_max_le_right hN)
  rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
  have hle_in : (((Finset.range N).filter fun k ↦ g k ∈ J_in).card : ℝ) / (N : ℝ) ≤
      (((Finset.range N).filter fun k ↦ u ≤ Int.fract (s k) ∧ Int.fract (s k) ≤ v).card : ℝ) /
        (N : ℝ) := by gcongr with k _; exact h_in_sub k
  have hle_out : (((Finset.range N).filter fun k ↦ u ≤ Int.fract (s k) ∧ Int.fract (s k) ≤ v).card :
      ℝ) / (N : ℝ) ≤ (((Finset.range N).filter fun k ↦ g k ∈ J_out).card : ℝ) / (N : ℝ) := by
    gcongr with k _; exact h_out_sup k
  exact ⟨by linarith [show δ = ε - 3 * ((q : ℝ) ^ L)⁻¹ from rfl],
    by linarith [show δ = ε - 3 * ((q : ℝ) ^ L)⁻¹ from rfl]⟩

/-- For any integer base $q \ge 2$ and $t \in (0, 1)$, the sequence $k \mapsto q^k t$ is
equidistributed modulo $1$ if and only if $t$ admits a base-$q$ digit expansion
$a : \mathbb{N} \to \mathrm{Fin}\, q$ that is normal in the word-frequency sense. -/
theorem isEquidistributedModOne_pow_mul_iff_hasNormalDigits {q : ℕ} (hq : 2 ≤ q) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Real.IsEquidistributedModOne (fun k : ℕ ↦ (q : ℝ) ^ k * t) ↔
      ∃ a : ℕ → Fin q, Real.ofDigits a = t ∧ Real.IsNormalDigits a := by
  have hq1 : 1 < q := Nat.lt_of_lt_of_le Nat.one_lt_two hq
  have : NeZero q := ⟨by omega⟩
  have ht_Ico : t ∈ Set.Ico (0 : ℝ) 1 := Set.Ioo_subset_Ico_self ht
  constructor
  · intro heq
    refine ⟨Real.digits t q, Real.ofDigits_digits hq1 ht_Ico, fun w _ ↦ ?_⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) ^ w.length := by positivity
    let u : ℝ := (Real.radixVal w : ℝ) / (q : ℝ) ^ w.length
    let v : ℝ := (Real.radixVal w + 1 : ℝ) / (q : ℝ) ^ w.length
    have hu : 0 ≤ u := by dsimp only [u]; positivity
    have huv : u < v := by
      dsimp only [u, v]
      exact (div_lt_div_iff_of_pos_right hq_pos).mpr (by linarith)
    have hv : v ≤ 1 := by
      dsimp only [v]
      refine (div_le_one hq_pos).mpr ?_
      exact_mod_cast Real.radixVal_lt_pow w
    have hv_sub_u : v - u = ((q : ℝ) ^ w.length)⁻¹ := by
      dsimp only [u, v]
      rw [← sub_div, add_sub_cancel_left, one_div]
    have hIcc := (Real.isEquidistributedModOne_iff_Ico _).mp heq u v hu huv hv
    rw [hv_sub_u] at hIcc
    refine (tendsto_range_div_of_Icc_div hIcc).congr fun N ↦ ?_
    congr 2
    apply congrArg Finset.card
    ext k
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    exact (digits_match_iff_fract_mem_Ico hq1 ht_Ico w k).symm
  · rintro ⟨a, ha_eq, ha_norm⟩
    have ht_univ : Real.HasUniversalDigits q t := ⟨a, ha_eq, ha_norm.isUniversalDigits⟩
    have hdig : Real.digits t q = a := ht_univ.digits_eq hq1 ha_eq
    exact isEquidistributedModOne_of_isNormalDigits_digits hq1 ht_Ico (hdig.symm ▸ ha_norm)

/-- If $k \mapsto q^k t$ is equidistributed modulo $1$, then $k \mapsto q^k (s t)$ is also
equidistributed modulo $1$ for every nonzero integer $s \in \mathbb{Z} \setminus \{0\}$. -/
theorem isEquidistributedModOne_pow_mul_int_mul {q : ℕ} {t : ℝ}
    (ht : Real.IsEquidistributedModOne (fun k : ℕ ↦ (q : ℝ) ^ k * t))
    {s : ℤ} (hs : s ≠ 0) :
    Real.IsEquidistributedModOne (fun k : ℕ ↦ (q : ℝ) ^ k * ((s : ℝ) * t)) := by
  simpa only [mul_left_comm (s : ℝ)] using ht.int_mul hs

private lemma not_range_fract_subset_of_isEquidistributedModOne {u : ℕ → ℝ}
    (hu : Real.IsEquidistributedModOne u) {S : Set ℝ} (hS : IsNowhereDense S) :
    ¬ Set.range (fun k : ℕ ↦ Int.fract (u k)) ⊆ S := by
  intro hsub
  have hnot_sub : ¬ Set.Ioo (0 : ℝ) 1 ⊆ closure S := fun hIoo ↦ by
    have hmem : (1 / 2 : ℝ) ∈ interior (closure S) :=
      interior_maximal hIoo isOpen_Ioo ⟨by norm_num, by norm_num⟩
    rw [hS] at hmem
    exact notMem_empty _ hmem
  obtain ⟨x, hx_Ioo, hx_not_cl⟩ := not_subset.mp hnot_sub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hx_not_cl
  let a : ℝ := max 0 (x - δ / 2)
  let b : ℝ := min 1 (x + δ / 2)
  have ha : 0 ≤ a := le_max_left 0 _
  have hb : b ≤ 1 := min_le_left 1 _
  have hab : a < b := by
    dsimp only [a, b]
    rw [lt_min_iff, max_lt_iff, max_lt_iff]
    exact ⟨⟨zero_lt_one, by linarith [hx_Ioo.2]⟩, ⟨by linarith [hx_Ioo.1], by linarith⟩⟩
  have hIoo_disj : ∀ y ∈ Set.Ioo a b, y ∉ S := fun y hy hyS ↦ by
    refine hball ?_ (subset_closure hyS)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1, le_max_right 0 (x - δ / 2)],
      by linarith [hy.2, min_le_right 1 (x + δ / 2)]⟩
  have hlim := (Real.isEquidistributedModOne_iff_Ioo u).mp hu a b ha hab hb
  have hempty : ∀ N : ℕ,
      ((Finset.Icc 1 N).filter fun n ↦ a < Int.fract (u n) ∧ Int.fract (u n) < b) = ∅ :=
    fun N ↦ Finset.filter_eq_empty_iff.mpr fun n _ hn ↦ hIoo_disj _ hn (hsub ⟨n, rfl⟩)
  have ht0 : Tendsto (fun N : ℕ ↦
      (((Finset.Icc 1 N).filter fun n ↦ a < Int.fract (u n) ∧ Int.fract (u n) < b).card : ℝ) /
        (N : ℝ)) atTop (𝓝 0) := by
    simp_rw [hempty]; simp
  exact (sub_pos.mpr hab).ne' (tendsto_nhds_unique hlim ht0)

/-- Let $m \ge 2$ and let $A \subseteq [0, 1)$ be a nowhere-dense subset mapped into itself by
`betaMap m`. For every $t \in (0, 1)$ admitting a word-frequency normal base-$m$ digit expansion
and every nonzero integer $i \in \mathbb{Z} \setminus \{0\}$, both $A + i t$ and
$(A \setminus \{0\}) / (i t)$ consist solely of irrational numbers. -/
theorem add_int_mul_and_div_int_mul_subset_irrational_of_hasNormalDigits
    {m : ℕ} (hm : 2 ≤ m) {A : Set ℝ} (hA_sub : A ⊆ Set.Ico (0 : ℝ) 1)
    (hA_nd : IsNowhereDense A) (hA_inv : Set.MapsTo (betaMap (m : ℝ)) A A)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (ht_norm : ∃ a : ℕ → Fin m, Real.ofDigits a = t ∧ Real.IsNormalDigits a)
    {i : ℤ} (hi : i ≠ 0) :
    ((fun x ↦ x + (i : ℝ) * t) '' A) ⊆ {y : ℝ | Irrational y} ∧
      ((fun x ↦ x / ((i : ℝ) * t)) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} := by
  have heq : Real.IsEquidistributedModOne (fun k : ℕ ↦ (m : ℝ) ^ k * ((i : ℝ) * t)) :=
    isEquidistributedModOne_pow_mul_int_mul
      ((isEquidistributedModOne_pow_mul_iff_hasNormalDigits hm ht).mpr ht_norm) hi
  have hall := sub_add_div_subset_irrational_of_orbit_not_subset
    ((Metric.isBounded_Ico (0 : ℝ) 1).subset hA_sub) hA_nd
    (fun _ hx ↦ decomp_pow_mul_of_mapsTo_betaMap hA_inv hx)
    (mul_ne_zero (Int.cast_ne_zero.mpr hi) ht.1.ne')
    (fun _ hS ↦ not_range_fract_subset_of_isEquidistributedModOne heq hS)
  exact ⟨hall.2.1, hall.2.2⟩

/-- For every base-$m$ normal number $t \in (0, 1)$, every nowhere-dense subset $A \subseteq [0, 1)$
mapped into itself by `betaMap m`, and every nonzero integer $i \in \mathbb{Z} \setminus \{0\}$,
both $A + i t$ and $(A \setminus \{0\}) / (i t)$ consist solely of irrational numbers. -/
theorem add_int_mul_and_div_int_mul_subset_irrational_of_isNormalInBase
    {m : ℕ} {A : Set ℝ} (hA_sub : A ⊆ Set.Ico (0 : ℝ) 1)
    (hA_nd : IsNowhereDense A) (hA_inv : Set.MapsTo (betaMap (m : ℝ)) A A)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (ht_norm : Real.IsNormalInBase m t)
    {i : ℤ} (hi : i ≠ 0) :
    ((fun x ↦ x + (i : ℝ) * t) '' A) ⊆ {y : ℝ | Irrational y} ∧
      ((fun x ↦ x / ((i : ℝ) * t)) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} := by
  have hall := sub_add_div_subset_irrational_of_orbit_not_subset
    ((Metric.isBounded_Ico (0 : ℝ) 1).subset hA_sub) hA_nd
    (fun _ hx ↦ decomp_pow_mul_of_mapsTo_betaMap hA_inv hx)
    (mul_ne_zero (Int.cast_ne_zero.mpr hi) ht.1.ne')
    (fun _ hS ↦ ht_norm.not_subset_int_mul_pow_of_isNowhereDense hi hS)
  exact ⟨hall.2.1, hall.2.2⟩

end NormalIntegerMultiples

/-! ### Non-vacuity witness for ternary Cantor SFT projections and normal multipliers -/

section SFTWitness

private lemma ofDigits_ternary_not_mem_middle_third {a : ℕ → Fin 3} (ha : a 0 ≠ (1 : Fin 3)) :
    Real.ofDigits a ∉ Set.Ioo (1 / 3 : ℝ) (2 / 3 : ℝ) := by
  have hmul := Real.mul_pow_ofDigits_eq a 1
  simp only [pow_one, Finset.sum_range_one, Nat.sub_self, pow_zero, mul_one,
    Nat.cast_ofNat] at hmul
  have htail_nn : 0 ≤ Real.ofDigits (fun i ↦ a (i + 1)) := Real.ofDigits_nonneg _
  have htail_le : Real.ofDigits (fun i ↦ a (i + 1)) ≤ 1 := Real.ofDigits_le_one _
  have hval_ne : (a 0 : ℕ) ≠ 1 := fun h ↦ ha (Fin.ext h)
  have hval_lt : (a 0 : ℕ) < 3 := (a 0).isLt
  have hcases : (a 0 : ℕ) = 0 ∨ (a 0 : ℕ) = 2 := by omega
  rintro ⟨hlo, hhi⟩
  rcases hcases with h0 | h2
  · rw [h0, Nat.cast_zero, zero_add] at hmul
    linarith
  · rw [h2, Nat.cast_ofNat] at hmul
    linarith

/-- Non-vacuity witness for ternary subshift-of-finite-type radix projections and universal or
normal translations and quotients: forbidding digit `1 : Fin 3` at position `0` defines a
finite-type subshift whose radix projection `A` is nowhere dense in `[0, 1]`, contains
`2 / 3 ≠ 0`, and has `A ∩ [0, 1)` invariant under `betaMap 3`, together with a concrete
`t ∈ (0, 1)` that is normal and universal in base `3` and satisfies the irrationality inclusions
for `A - t`, `A + t`, `(A \ {0}) / t`, `(A ∩ [0, 1)) + i * t`, and
`((A ∩ [0, 1)) \ {0}) / (i * t)` for all nonzero `i : ℤ`. -/
theorem exists_witness_sft_ternary_cantor :
    ∃ F : Finset (SymbolicDynamics.FullShift.Pattern (Fin 3) ℕ),
      let A : Set ℝ :=
        Real.ofDigits ''
          ((SymbolicDynamics.FullShift.Subshift.ofForbidden
            (↑F : Set (SymbolicDynamics.FullShift.Pattern (Fin 3) ℕ)) :
              SymbolicDynamics.FullShift.Subshift (Fin 3) ℕ) : Set (ℕ → Fin 3))
      IsNowhereDense ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' A) ∧
      (2 / 3 : ℝ) ∈ A \ {0} ∧
      Set.MapsTo (betaMap (3 : ℝ)) (A ∩ Set.Ico (0 : ℝ) 1) (A ∩ Set.Ico (0 : ℝ) 1) ∧
      ∃ t ∈ Set.Ioo (0 : ℝ) 1,
        Real.HasUniversalDigits 3 t ∧
        Real.IsNormalInBase 3 t ∧
        (∃ a : ℕ → Fin 3, Real.ofDigits a = t ∧ Real.IsNormalDigits a) ∧
        (((· - t) '' A) ⊆ {y : ℝ | Irrational y} ∧
          ((· + t) '' A) ⊆ {y : ℝ | Irrational y} ∧
          ((· / t) '' (A \ {0})) ⊆ {y : ℝ | Irrational y}) ∧
        (∀ i : ℤ, i ≠ 0 →
          ((fun x ↦ x + (i : ℝ) * t) '' (A ∩ Set.Ico (0 : ℝ) 1)) ⊆ {y : ℝ | Irrational y} ∧
          ((fun x ↦ x / ((i : ℝ) * t)) '' ((A ∩ Set.Ico (0 : ℝ) 1) \ {0})) ⊆
            {y : ℝ | Irrational y}) := by
  let p : SymbolicDynamics.FullShift.Pattern (Fin 3) ℕ :=
    { config := fun n ↦ if n = 0 then (1 : Fin 3) else default
      support := {0}
      condition := fun n hn ↦ by
        have h0 : n ≠ 0 := by simpa using hn
        simp [h0] }
  let F : Finset (SymbolicDynamics.FullShift.Pattern (Fin 3) ℕ) := {p}
  let X : SymbolicDynamics.FullShift.Subshift (Fin 3) ℕ :=
    SymbolicDynamics.FullShift.Subshift.ofForbidden
      (↑F : Set (SymbolicDynamics.FullShift.Pattern (Fin 3) ℕ))
  let A : Set ℝ := Real.ofDigits '' (X : Set (ℕ → Fin 3))
  have hmemX_iff (a : ℕ → Fin 3) : a ∈ (X : Set (ℕ → Fin 3)) ↔ ∀ k : ℕ, a k ≠ (1 : Fin 3) := by
    change a ∈ SymbolicDynamics.FullShift.Subshift.ofForbidden
      (↑F : Set (SymbolicDynamics.FullShift.Pattern (Fin 3) ℕ)) ↔ _
    rw [SymbolicDynamics.FullShift.Subshift.mem_ofForbidden_iff]
    simp only [F, Finset.coe_singleton, Set.mem_singleton_iff, forall_eq,
      SymbolicDynamics.FullShift.Pattern.occursInAt_iff, p, Finset.mem_singleton, forall_eq,
      Nat.add_zero, ↓reduceIte]
  have hA_Icc : A ⊆ Set.Icc (0 : ℝ) 1 := ofDigits_image_subshift_subset_Icc X
  have hA_sub_union :
      A ⊆ openSurvivalSet (betaMap (3 : ℝ)) (Set.Ioo (1 / 3 : ℝ) (2 / 3 : ℝ)) ∪ {1} := by
    rintro _ ⟨a, haX, rfl⟩
    have ha_ne := (hmemX_iff a).mp haX
    rcases eq_or_lt_of_le (Real.ofDigits_le_one a) with h1 | hlt1
    · exact Or.inr h1
    · left
      have hx_Ico : Real.ofDigits a ∈ Set.Ico (0 : ℝ) 1 := ⟨Real.ofDigits_nonneg a, hlt1⟩
      refine mem_openSurvivalSet_iff.mpr ⟨hx_Ico, fun n ↦ ?_⟩
      have hit := iterate_betaMap_natCast_of_mem_Ico 3 hx_Ico n
      simp only [Nat.cast_ofNat] at hit
      rw [hit]
      let z : ℤ := ∑ j ∈ Finset.range n, (a j : ℤ) * (3 : ℤ) ^ (n - 1 - j)
      have hz : (z : ℝ) = ∑ j ∈ Finset.range n, (a j : ℝ) * (3 : ℝ) ^ (n - 1 - j) := by
        dsimp only [z]; push_cast; rfl
      have hmul := Real.mul_pow_ofDigits_eq a n
      simp only [Nat.cast_ofNat] at hmul
      rw [hmul, ← hz, add_comm, Int.fract_add_intCast]
      rcases eq_or_lt_of_le (Real.ofDigits_le_one (fun i ↦ a (i + n))) with hy1 | hylt1
      · rw [hy1, Int.fract_one]
        norm_num
      · rw [Int.fract_eq_self.mpr ⟨Real.ofDigits_nonneg _, hylt1⟩]
        exact ofDigits_ternary_not_mem_middle_third (by simpa using ha_ne n)
  have hA_nd_real : IsNowhereDense A := by
    have hsurv_nd :
        IsNowhereDense (openSurvivalSet (betaMap (3 : ℝ)) (Set.Ioo (1 / 3 : ℝ) (2 / 3 : ℝ))) :=
      isNowhereDense_openSurvivalSet_betaMap (by norm_num) (by norm_num) fun y hy ↦
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact eq_empty_of_subset_empty ((interior_mono (closure_mono hA_sub_union)).trans_eq
      (hsurv_nd.union (isNowhereDense_singleton_real 1)))
  have hA_nd : IsNowhereDense ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' A) :=
    (isNowhereDense_preimage_Icc_iff hA_Icc).mpr hA_nd_real
  have h23_mem : (2 / 3 : ℝ) ∈ A \ {0} := by
    let a₀ : ℕ → Fin 3 := fun n ↦ if n = 0 then (2 : Fin 3) else 0
    have ha₀X : a₀ ∈ (X : Set (ℕ → Fin 3)) := (hmemX_iff a₀).mpr fun k ↦ by
      dsimp only [a₀]
      split_ifs <;> decide
    have ha₀_val : Real.ofDigits a₀ = (2 / 3 : ℝ) := by
      have hmul := Real.mul_pow_ofDigits_eq a₀ 1
      simp only [pow_one, Finset.sum_range_one, Nat.sub_self, pow_zero, mul_one,
        Nat.cast_ofNat] at hmul
      have hshift : (fun i : ℕ ↦ a₀ (i + 1)) = fun _ ↦ (0 : Fin 3) := by
        ext i; simp [a₀]
      rw [hshift, Real.ofDigits_const_zero, add_zero] at hmul
      have h0 : (a₀ 0 : ℝ) = 2 := by simp [a₀]
      rw [h0] at hmul
      linarith
    exact ⟨⟨a₀, ha₀X, ha₀_val⟩, by norm_num⟩
  have hA0_inv :
      Set.MapsTo (betaMap (3 : ℝ)) (A ∩ Set.Ico (0 : ℝ) 1) (A ∩ Set.Ico (0 : ℝ) 1) := by
    rintro x ⟨⟨a, haX, rfl⟩, hx_Ico⟩
    refine ⟨?_, mapsTo_betaMap_Ico (3 : ℝ) hx_Ico⟩
    have ha_ne := (hmemX_iff a).mp haX
    rw [betaMap_apply]
    have hmul := Real.mul_pow_ofDigits_eq a 1
    simp only [pow_one, Finset.sum_range_one, Nat.sub_self, pow_zero, mul_one,
      Nat.cast_ofNat] at hmul
    rw [hmul, show (a 0 : ℝ) = ((a 0 : ℤ) : ℝ) by norm_cast, add_comm, Int.fract_add_intCast]
    rcases eq_or_lt_of_le (Real.ofDigits_le_one (fun i ↦ a (i + 1))) with hy1 | hylt1
    · rw [hy1, Int.fract_one]
      exact ⟨fun _ ↦ (0 : Fin 3), (hmemX_iff _).mpr fun _ ↦ by decide, Real.ofDigits_const_zero⟩
    · rw [Int.fract_eq_self.mpr ⟨Real.ofDigits_nonneg _, hylt1⟩]
      exact ⟨fun i ↦ a (i + 1), (hmemX_iff _).mpr fun k ↦ ha_ne (k + 1), rfl⟩
  obtain ⟨t, ht_Ioo, ht_norm, _⟩ := Real.exists_mem_Ioo_isNormalInBase_and_inv (by norm_num : 1 < 3)
  have ht_Ico : t ∈ Set.Ico (0 : ℝ) 1 := Set.Ioo_subset_Ico_self ht_Ioo
  have ht_univ : Real.HasUniversalDigits 3 t := ht_norm.hasUniversalDigits_of_mem_Ico ht_Ico
  have ht_norm_digits : ∃ a : ℕ → Fin 3, Real.ofDigits a = t ∧ Real.IsNormalDigits a :=
    ⟨Real.digits t 3, Real.ofDigits_digits (by norm_num) ht_Ico,
      ht_norm.isNormalDigits_digits ht_Ico⟩
  have hA0_nd : IsNowhereDense (A ∩ Set.Ico (0 : ℝ) 1) :=
    eq_empty_of_subset_empty ((interior_mono (closure_mono Set.inter_subset_left)).trans_eq
      hA_nd_real)
  refine ⟨F, hA_nd, h23_mem, hA0_inv, t, ht_Ioo, ht_univ, ht_norm, ht_norm_digits,
    sft_ofDigits_sub_add_div_subset_irrational (by norm_num) F hA_nd ht_Ioo ht_univ,
    fun i hi ↦ add_int_mul_and_div_int_mul_subset_irrational_of_hasNormalDigits
      (by norm_num) Set.inter_subset_right hA0_nd hA0_inv ht_Ioo ht_norm_digits hi⟩

end SFTWitness

end Papers.arxiv_2103_12914
