module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabdolla Akishev, "On exact estimates of
   the order of approximation of functions of several variables in the anisotropic
   Lorentz-Zygmund space", arXiv:2106.07188, https://arxiv.org/abs/2106.07188, DOI:
   https://doi.org/10.62918/hjma.v4i1.51. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07188.HyperbolicCrossBase

public import Papers.arxiv_2106_07188.HyperbolicCrossLemma3
/-!
# Hyperbolic-Cross Index-Set Mixed-Norm Bounds (Lemmas 3 and 4)

This module formalizes the hyperbolic-cross complement upper bound (Lemma 3), the hyperbolic-cross
boundary lower bound (Lemma 4), Remark 1, and the accompanying errata counterexamples from
Section 1 of Gabdolla Akishev, *"On exact estimates of the order of approximation of functions of
several variables in the anisotropic Lorentz-Zygmund space"*, `arXiv:2106.07188v2`, under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2106.07188».not_lemma_three_literal_singleton`,
  `Papers.«arxiv-2106.07188».not_lemma_three_literal_m_three`,
  `Papers.«arxiv-2106.07188».lemma_three_ennreal`, `Papers.«arxiv-2106.07188».lemma_three`:
  counterexamples to the literal two-condition admissibility formula and repaired mixed-norm upper
  estimates over `Y^m(n, γ')`.
* `Papers.«arxiv-2106.07188».not_lemma_four_literal`,
  `Papers.«arxiv-2106.07188».lemma_four_slab`,
  `Papers.«arxiv-2106.07188».lemma_four_nat_weights`,
  `Papers.«arxiv-2106.07188».remark_one_zero_lambda`,
  `Papers.«arxiv-2106.07188».remark_one_prefix_active`:
  counterexample to literal boundary nonemptiness for arbitrary real weights, slab lower bound,
  integer-weight exact boundary corollary, and Remark 1 specializations to `λ = 0`.

## Source correspondence

* Section 1, Lemma 3 (pp. 6–11, lines 409–1057): `lemma_three_ennreal`, `lemma_three`.
* Section 1, Lemma 4 (pp. 11–12, lines 1059–1117): `lemma_four_slab`, `lemma_four_nat_weights`.
* Section 1, Remark 1 (p. 12, lines 1119–1123): `remark_one_zero_lambda`,
  `remark_one_prefix_active`.

## Formalization notes

* In Section 1, Lemma 3 (`arXiv:2106.07188v2`, line 422), the literal `min > 0` condition omits
  intermediate active-coordinate positivity constraints for `|A| ≥ 3` and is vacuous-incompatible
  when `|A| = 1`; see `not_lemma_three_literal_singleton`, `not_lemma_three_literal_m_three`, and
  `IsAdmissibleExponent` / `lemma_three_ennreal`.
* In Section 1, Lemma 4 (`arXiv:2106.07188v2`, line 1060), for general positive real weights `γ`,
  the exact hyperplane `⟨s, γ⟩ = n` in `ℕ^m` can be empty (e.g. `γ = (2, 2)`, `n = 1`); replacing
  exact equality by the unit-step boundary slab `n ≤ ⟨s, γ⟩ < n + γ_1` restores the lower bound
  for all `γ_j > 0`, and reduces to the exact hyperplane when `γ_1 = 1` and `γ_j ∈ ℕ`; see
  `not_lemma_four_literal`, `lemma_four_slab`, and `lemma_four_nat_weights`.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2106_07188

/-- Counterexample showing that for general positive real weights `γ`, the exact hyperplane
`κ^m(n, γ) = {s ∈ ℕ^m : ⟨s, γ⟩ = n}` in Lemma 4 can be empty (hence its sequence norm is `0` and
cannot satisfy a positive lower bound): for `m = 2`, `γ = (2, 2)`, `n = 1`, `⟨s, γ⟩` is always
an even integer and cannot equal `1`. -/
theorem not_lemma_four_literal :
    let γ : Fin 2 → ℝ := ![2, 2]
    let eps : Fin 2 → ℝ≥0∞ := ![2, 2]
    let lam : Fin 2 → ℝ := ![0, 0]
    (∀ j, 0 < γ j) ∧
    (∀ j, 0 < eps j) ∧
    hypCrossBoundary (1 : ℝ) γ = ∅ ∧
    ¬ ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (c * (2 : ℝ) ^ (-(n : ℝ) * 1) *
        ((n : ℝ) + 1) ^ (lam 0 + lam 1 + (eps 1)⁻¹.toReal)) ≤
      eMixedSeqNorm eps (Set.indicator (hypCrossBoundary (n : ℝ) γ) fun s ↦
        ENNReal.ofReal ((2 : ℝ) ^ (-1 * ∑ j, (s j : ℝ) * γ j) *
          ∏ j, ((s j : ℝ) + 1) ^ lam j)) := by
  dsimp only
  refine ⟨fun j ↦ by fin_cases j <;> norm_num, fun j ↦ by fin_cases j <;> norm_num, ?_, ?_⟩
  · ext s
    simp only [mem_hypCrossBoundary, Set.mem_empty_iff_false, iff_false, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    intro h
    have hnat : s 0 * 2 + s 1 * 2 = 1 := by
      have hreal : ((s 0 * 2 + s 1 * 2 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact Nat.cast_injective hreal
    omega
  · rintro ⟨c, hc, hlow⟩
    have h1 := hlow 1 le_rfl
    have hemp : hypCrossBoundary ((1 : ℕ) : ℝ) (![2, 2] : Fin 2 → ℝ) = ∅ := by
      ext s
      simp only [mem_hypCrossBoundary, Set.mem_empty_iff_false, iff_false, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_one]
      intro h
      have hnat : s 0 * 2 + s 1 * 2 = 1 := by
        have hreal : ((s 0 * 2 + s 1 * 2 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by
          push_cast
          linarith
        exact Nat.cast_injective hreal
      omega
    rw [hemp, Set.indicator_empty, eMixedSeqNorm_zero', le_zero_iff] at h1
    have hpos : 0 < ENNReal.ofReal (c * (2 : ℝ) ^ (-((1 : ℕ) : ℝ) * 1) *
        (((1 : ℕ) : ℝ) + 1) ^ ((![0, 0] : Fin 2 → ℝ) 0 + (![0, 0] : Fin 2 → ℝ) 1 +
          ((![2, 2] : Fin 2 → ℝ≥0∞) 1)⁻¹.toReal)) := by
      rw [ENNReal.ofReal_pos]
      have h21 : 0 < (((![2, 2] : Fin 2 → ℝ≥0∞) 1)⁻¹.toReal) := by
        simp [ENNReal.toReal_inv]
      have hexp1 : 0 < (((1 : ℕ) : ℝ) + 1) := by positivity
      have hpow2 : 0 < (2 : ℝ) ^ (-((1 : ℕ) : ℝ) * 1) := by positivity
      positivity
    exact hpos.ne' h1

/-- Auxiliary slab lower bound for real threshold `t ≥ 0` on `Fin (m + 1)`. -/
private theorem lemma_four_slab_real_aux :
    ∀ {m : ℕ} {γ : Fin (m + 1) → ℝ} (_hγ : ∀ j, 0 < γ j)
      {eps : Fin (m + 1) → ℝ≥0∞} (_heps : ∀ j, 0 < eps j) {α : ℝ} (_hα : 0 < α)
      (lam : Fin (m + 1) → ℝ),
    ∃ c > 0, ∀ t : ℝ, 0 ≤ t →
      ENNReal.ofReal (c * (2 : ℝ) ^ (-t * α) *
        (t + 1) ^ (∑ j, lam j + ∑ j ∈ Finset.univ.erase 0, (eps j)⁻¹.toReal)) ≤
      eMixedSeqNorm eps (Set.indicator (hypCrossBoundarySlab t γ) fun s ↦
        ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (s j : ℝ) * γ j) *
          ∏ j, ((s j : ℝ) + 1) ^ lam j))
  | 0, γ, hγ, eps, heps, α, hα, lam => by
    let b₀ : ℝ := 1 / γ 0 + 2
    let a₀ : ℝ := min (1 / γ 0) 1
    let c_lam : ℝ := min (a₀ ^ lam 0) (b₀ ^ lam 0)
    have ha₀ : 0 < a₀ := lt_min (div_pos one_pos (hγ 0)) zero_lt_one
    have hb₀ : 0 < b₀ := add_pos (div_pos one_pos (hγ 0)) two_pos
    have hc_lam : 0 < c_lam := lt_min (by positivity) (by positivity)
    let c : ℝ := (2 : ℝ) ^ (-α * γ 0) * c_lam
    refine ⟨c, mul_pos (by positivity) hc_lam, fun t ht ↦ ?_⟩
    let s₀ : Fin 1 → ℕ := ![⌈t / γ 0⌉₊]
    have hs_ge : t ≤ (s₀ 0 : ℝ) * γ 0 := (div_le_iff₀ (hγ 0)).mp (Nat.le_ceil _)
    have hs_lt : (s₀ 0 : ℝ) * γ 0 < t + γ 0 := by
      have hlt : (⌈t / γ 0⌉₊ : ℝ) < t / γ 0 + 1 :=
        Nat.ceil_lt_add_one (div_nonneg ht (hγ 0).le)
      calc (s₀ 0 : ℝ) * γ 0 = (⌈t / γ 0⌉₊ : ℝ) * γ 0 := rfl
        _ < (t / γ 0 + 1) * γ 0 := mul_lt_mul_of_pos_right hlt (hγ 0)
        _ = t + γ 0 := by field_simp [(hγ 0).ne']
    have hmem : s₀ ∈ hypCrossBoundarySlab t γ := by
      rw [mem_hypCrossBoundarySlab, Fin.sum_univ_one]
      exact ⟨hs_ge, hs_lt⟩
    refine le_trans ?_ (le_eMixedSeqNorm_of_ne_zero (fun j ↦ (heps j).ne') _ s₀)
    rw [Set.indicator_of_mem hmem]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum_eq : ∑ j : Fin 1, (s₀ j : ℝ) * γ j = (s₀ 0 : ℝ) * γ 0 := Fin.sum_univ_one _
    have hprod_eq : ∏ j : Fin 1, ((s₀ j : ℝ) + 1) ^ lam j = ((s₀ 0 : ℝ) + 1) ^ lam 0 :=
      Fin.prod_univ_one _
    have hexp_eq : ∑ j : Fin 1, lam j +
        ∑ j ∈ (Finset.univ : Finset (Fin 1)).erase 0, (eps j)⁻¹.toReal = lam 0 := by
      have her : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
      rw [her, Finset.sum_empty, add_zero, Fin.sum_univ_one]
    rw [hsum_eq, hprod_eq, hexp_eq]
    have h2_lo : (2 : ℝ) ^ (-α * γ 0) * (2 : ℝ) ^ (-t * α) ≤
        (2 : ℝ) ^ (-α * ((s₀ 0 : ℝ) * γ 0)) := by
      rw [← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      nlinarith [hα, hs_lt]
    have hs1_lo : a₀ * (t + 1) ≤ (s₀ 0 : ℝ) + 1 := by
      have h1 : a₀ ≤ 1 / γ 0 := min_le_left _ _
      have h2 : a₀ ≤ 1 := min_le_right _ _
      have hmul : a₀ * t ≤ t / γ 0 := by
        calc a₀ * t ≤ (1 / γ 0) * t := mul_le_mul_of_nonneg_right h1 ht
          _ = t / γ 0 := by ring
      have hceil : t / γ 0 ≤ (s₀ 0 : ℝ) := Nat.le_ceil _
      linarith
    have hs1_hi : (s₀ 0 : ℝ) + 1 ≤ b₀ * (t + 1) := by
      have hlt : (s₀ 0 : ℝ) < t / γ 0 + 1 :=
        Nat.ceil_lt_add_one (div_nonneg ht (hγ 0).le)
      have h1 : 1 / γ 0 ≤ b₀ := by dsimp [b₀]; linarith
      have h2 : 2 ≤ b₀ := by dsimp [b₀]; linarith [div_pos one_pos (hγ 0)]
      have hmul : t / γ 0 ≤ b₀ * t := by
        calc t / γ 0 = (1 / γ 0) * t := by ring
          _ ≤ b₀ * t := mul_le_mul_of_nonneg_right h1 ht
      linarith
    have hpow_lo := (rpow_bounds_of_Icc (by positivity) hs1_lo hs1_hi (lam 0)).1
    rw [Real.mul_rpow ha₀.le (by positivity), Real.mul_rpow hb₀.le (by positivity),
      ← min_mul_of_nonneg _ _ (by positivity)] at hpow_lo
    calc c * (2 : ℝ) ^ (-t * α) * (t + 1) ^ lam 0
        = ((2 : ℝ) ^ (-α * γ 0) * (2 : ℝ) ^ (-t * α)) * (c_lam * (t + 1) ^ lam 0) := by
          dsimp [c]; ring
      _ ≤ (2 : ℝ) ^ (-α * ((s₀ 0 : ℝ) * γ 0)) * ((s₀ 0 : ℝ) + 1) ^ lam 0 :=
          mul_le_mul h2_lo hpow_lo (by positivity) (by positivity)
  | m + 1, γ, hγ, eps, heps, α, hα, lam => by
    let last : Fin (m + 2) := Fin.last (m + 1)
    let γ₀ : Fin (m + 1) → ℝ := Fin.init γ
    let eps₀ : Fin (m + 1) → ℝ≥0∞ := Fin.init eps
    let lam₀ : Fin (m + 1) → ℝ := Fin.init lam
    have hγ₀ : ∀ j, 0 < γ₀ j := fun j ↦ hγ j.castSucc
    have heps₀ : ∀ j, 0 < eps₀ j := fun j ↦ heps j.castSucc
    obtain ⟨c₀, hc₀, hih⟩ := lemma_four_slab_real_aux hγ₀ heps₀ hα lam₀
    let E₀ : ℝ := ∑ j, lam₀ j + ∑ j ∈ Finset.univ.erase 0, (eps₀ j)⁻¹.toReal
    have hexp_split : ∑ j : Fin (m + 2), lam j +
          ∑ j ∈ (Finset.univ : Finset (Fin (m + 2))).erase 0, (eps j)⁻¹.toReal =
        E₀ + lam last + (eps last)⁻¹.toReal := by
      have her : (Finset.univ : Finset (Fin (m + 2))).erase 0 =
          insert last ((Finset.univ.erase 0).image Fin.castSucc) := by
        ext j
        cases j using Fin.lastCases with
        | last => simp [last]
        | cast i =>
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
            Finset.mem_image]
          constructor
          · intro hi
            exact Or.inr ⟨i, fun heq ↦ hi (congrArg Fin.castSucc heq), rfl⟩
          · rintro (heq | ⟨i', hi', heq⟩)
            · exact absurd heq (Fin.castSucc_ne_last i)
            · intro h0
              exact hi' (Fin.castSucc_injective _ (heq.trans h0))
      rw [Fin.sum_univ_castSucc, her, Finset.sum_insert (by
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, not_exists,
          not_and]
        intro i _; exact Fin.castSucc_ne_last i),
        Finset.sum_image (fun a _ b _ h ↦ Fin.castSucc_injective _ h)]
      dsimp [E₀, lam₀, eps₀, Fin.init]
      ring
    let aK : ℝ := min (1 / (4 * γ last)) (1 / 2)
    let bK : ℝ := 1 / (2 * γ last) + 2
    have haK : 0 < aK := lt_min (div_pos one_pos (mul_pos (by norm_num) (hγ last))) (by norm_num)
    have hbK : 0 < bK := add_pos (div_pos one_pos (mul_pos two_pos (hγ last))) two_pos
    let c₁_lam : ℝ := min ((aK / 2) ^ lam last) (bK ^ lam last)
    let c₂_E₀ : ℝ := min ((1 / 2 : ℝ) ^ E₀) (1 ^ E₀)
    have hc₁ : 0 < c₁_lam := lt_min (by positivity) (by positivity)
    have hc₂ : 0 < c₂_E₀ := lt_min (by positivity) (by positivity)
    let c_card : ℝ := (aK / 2) ^ (eps last)⁻¹.toReal
    have hc_card : 0 < c_card := by positivity
    refine ⟨c₀ * c₁_lam * c₂_E₀ * c_card, by positivity, fun t ht ↦ ?_⟩
    rw [hexp_split]
    let K : ℕ := ⌊t / (2 * γ last)⌋₊ + 1
    have hK_pos : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
    let m₀ : ℕ := K / 2
    have hm₀_lt : m₀ < K := Nat.div_lt_self hK_pos one_lt_two
    have hI_nonempty : (Finset.Ico m₀ K).Nonempty := ⟨m₀, Finset.mem_Ico.mpr ⟨le_rfl, hm₀_lt⟩⟩
    have hK_lo : aK * (t + 1) ≤ (K : ℝ) := by
      have ht_ge : t / (2 * γ last) < (K : ℝ) := by
        simpa [K] using Nat.lt_floor_add_one (t / (2 * γ last))
      by_cases ht1 : 1 ≤ t
      · have h1 : aK ≤ 1 / (4 * γ last) := min_le_left _ _
        have h2 : aK * (t + 1) ≤ aK * (2 * t) :=
          mul_le_mul_of_nonneg_left (by linarith) haK.le
        have h3 : aK * (2 * t) ≤ t / (2 * γ last) := by
          calc aK * (2 * t) ≤ (1 / (4 * γ last)) * (2 * t) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = t / (2 * γ last) := by ring
        linarith
      · push Not at ht1
        have h1 : aK ≤ 1 / 2 := min_le_right _ _
        have h2 : aK * (t + 1) ≤ 1 := by
          calc aK * (t + 1) ≤ (1 / 2 : ℝ) * 2 :=
                mul_le_mul h1 (by linarith) (by positivity) (by positivity)
            _ = 1 := by norm_num
        have h3 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
        linarith
    have hK_hi : (K : ℝ) ≤ bK * (t + 1) := by
      have hfl : (⌊t / (2 * γ last)⌋₊ : ℝ) ≤ t / (2 * γ last) :=
        Nat.floor_le (div_nonneg ht (mul_pos two_pos (hγ last)).le)
      have h1 : (K : ℝ) ≤ t / (2 * γ last) + 1 := by dsimp [K]; push_cast; linarith
      have h2 : t / (2 * γ last) ≤ bK * t := by
        have : 1 / (2 * γ last) ≤ bK := by dsimp [bK]; linarith
        calc t / (2 * γ last) = (1 / (2 * γ last)) * t := by ring
          _ ≤ bK * t := mul_le_mul_of_nonneg_right this ht
      have h3 : 1 ≤ bK := by dsimp [bK]; linarith [div_pos one_pos (mul_pos two_pos (hγ last))]
      linarith
    let target : ℝ := c₀ * c₁_lam * c₂_E₀ * (2 : ℝ) ^ (-t * α) * (t + 1) ^ (E₀ + lam last)
    have htarget_nn : 0 ≤ target := by positivity
    have hterm_ge : ∀ sLast ∈ Finset.Ico m₀ K,
        ENNReal.ofReal target ≤
          eMixedSeqNorm eps₀ (fun sInit ↦
            Set.indicator (hypCrossBoundarySlab t γ) (fun s ↦
              ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (s j : ℝ) * γ j) *
                ∏ j, ((s j : ℝ) + 1) ^ lam j)) (Fin.snoc sInit sLast)) := by
      intro sLast hsLast
      rw [Finset.mem_Ico] at hsLast
      have hs_le_floor : sLast ≤ ⌊t / (2 * γ last)⌋₊ := Nat.lt_succ_iff.mp hsLast.2
      have hs_real_le : (sLast : ℝ) * γ last ≤ t / 2 := by
        have h1 : (sLast : ℝ) ≤ t / (2 * γ last) :=
          (Nat.cast_le.mpr hs_le_floor).trans
            (Nat.floor_le (div_nonneg ht (mul_pos two_pos (hγ last)).le))
        calc (sLast : ℝ) * γ last ≤ (t / (2 * γ last)) * γ last :=
              mul_le_mul_of_nonneg_right h1 (hγ last).le
          _ = t / 2 := by field_simp [(hγ last).ne']
      have ht'_nn : 0 ≤ t - (sLast : ℝ) * γ last := by linarith
      have ht'_lo : (1 / 2 : ℝ) * (t + 1) ≤ (t - (sLast : ℝ) * γ last) + 1 := by linarith
      have ht'_hi : (t - (sLast : ℝ) * γ last) + 1 ≤ 1 * (t + 1) := by
        have : 0 ≤ (sLast : ℝ) * γ last := mul_nonneg (Nat.cast_nonneg _) (hγ last).le
        linarith
      have hE₀_lo : c₂_E₀ * (t + 1) ^ E₀ ≤ (t - (sLast : ℝ) * γ last + 1) ^ E₀ := by
        have hb := (rpow_bounds_of_Icc (by positivity) ht'_lo ht'_hi E₀).1
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow zero_le_one (by positivity),
          ← min_mul_of_nonneg _ _ (by positivity)] at hb
        exact hb
      have hs1_lo : (aK / 2) * (t + 1) ≤ (sLast : ℝ) + 1 := by
        have hm0 : (K : ℝ) / 2 ≤ (m₀ : ℝ) + 1 := by
          have : K ≤ 2 * m₀ + 1 := by dsimp [m₀]; omega
          have hcast : (K : ℝ) ≤ 2 * (m₀ : ℝ) + 1 := by exact_mod_cast this
          linarith
        have hms : (m₀ : ℝ) ≤ (sLast : ℝ) := by exact_mod_cast hsLast.1
        calc (aK / 2) * (t + 1) = (aK * (t + 1)) / 2 := by ring
          _ ≤ (K : ℝ) / 2 := div_le_div_of_nonneg_right hK_lo zero_le_two
          _ ≤ (sLast : ℝ) + 1 := by linarith
      have hs1_hi : (sLast : ℝ) + 1 ≤ bK * (t + 1) := by
        have h1 : (sLast : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hsLast.2
        exact h1.trans hK_hi
      have hlam_lo : c₁_lam * (t + 1) ^ lam last ≤ ((sLast : ℝ) + 1) ^ lam last := by
        have hb := (rpow_bounds_of_Icc (by positivity) hs1_lo hs1_hi (lam last)).1
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hbK.le (by positivity),
          ← min_mul_of_nonneg _ _ (by positivity)] at hb
        exact hb
      have hih_s := hih (t - (sLast : ℝ) * γ last) ht'_nn
      have hdom_inner : ∀ sInit : Fin (m + 1) → ℕ,
          ENNReal.ofReal ((2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) *
              ((sLast : ℝ) + 1) ^ lam last) *
            Set.indicator (hypCrossBoundarySlab (t - (sLast : ℝ) * γ last) γ₀) (fun sInit' ↦
              ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (sInit' j : ℝ) * γ₀ j) *
                ∏ j, ((sInit' j : ℝ) + 1) ^ lam₀ j)) sInit ≤
          Set.indicator (hypCrossBoundarySlab t γ) (fun s ↦
            ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (s j : ℝ) * γ j) *
              ∏ j, ((s j : ℝ) + 1) ^ lam j)) (Fin.snoc sInit sLast) := by
        intro sInit
        let s : Fin (m + 2) → ℕ := Fin.snoc sInit sLast
        change _ ≤ Set.indicator (hypCrossBoundarySlab t γ) _ s
        by_cases hmem0 : sInit ∈ hypCrossBoundarySlab (t - (sLast : ℝ) * γ last) γ₀
        · have hmem : s ∈ hypCrossBoundarySlab t γ := by
            rw [mem_hypCrossBoundarySlab] at hmem0 ⊢
            rw [Fin.sum_univ_castSucc]
            have hsum0 : ∑ j : Fin (m + 1), (s j.castSucc : ℝ) * γ j.castSucc =
                ∑ j : Fin (m + 1), (sInit j : ℝ) * γ₀ j :=
              Finset.sum_congr rfl fun j _ ↦ by dsimp [s]; rw [Fin.snoc_castSucc]; rfl
            have hlast_eq : (s last : ℝ) * γ last = (sLast : ℝ) * γ last := by simp [s, last]
            have hγ0_eq : γ 0 = γ₀ 0 := rfl
            rw [hsum0, hlast_eq, hγ0_eq]
            exact ⟨by linarith [hmem0.1], by linarith [hmem0.2]⟩
          rw [Set.indicator_of_mem hmem0, Set.indicator_of_mem hmem,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          symm
          rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
          have hsum0 : ∑ j : Fin (m + 1), (s j.castSucc : ℝ) * γ j.castSucc =
              ∑ j : Fin (m + 1), (sInit j : ℝ) * γ₀ j :=
            Finset.sum_congr rfl fun j _ ↦ by dsimp [s]; rw [Fin.snoc_castSucc]; rfl
          have hprod0 : ∏ j : Fin (m + 1), ((s j.castSucc : ℝ) + 1) ^ lam j.castSucc =
              ∏ j : Fin (m + 1), ((sInit j : ℝ) + 1) ^ lam₀ j :=
            Finset.prod_congr rfl fun j _ ↦ by dsimp [s]; rw [Fin.snoc_castSucc]; rfl
          have hlast_s : (s last : ℝ) = (sLast : ℝ) := by simp [s, last]
          rw [hsum0, hprod0, hlast_s, mul_add, Real.rpow_add two_pos]
          ring
        · rw [Set.indicator_of_notMem hmem0, mul_zero]
          exact zero_le
      calc ENNReal.ofReal target
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) *
                ((sLast : ℝ) + 1) ^ lam last) *
              ENNReal.ofReal (c₀ * (2 : ℝ) ^ (-(t - (sLast : ℝ) * γ last) * α) *
                (t - (sLast : ℝ) * γ last + 1) ^ E₀) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h2comb : (2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) *
                (2 : ℝ) ^ (-(t - (sLast : ℝ) * γ last) * α) = (2 : ℝ) ^ (-t * α) := by
              rw [← Real.rpow_add two_pos]
              congr 1; ring
            calc target = c₀ * c₁_lam * c₂_E₀ * (2 : ℝ) ^ (-t * α) *
                    ((t + 1) ^ E₀ * (t + 1) ^ lam last) := by
                  dsimp [target]; rw [Real.rpow_add (by positivity)]
              _ = c₀ * (2 : ℝ) ^ (-t * α) *
                    (c₁_lam * (t + 1) ^ lam last) * (c₂_E₀ * (t + 1) ^ E₀) := by ring
              _ ≤ c₀ * (2 : ℝ) ^ (-t * α) * ((sLast : ℝ) + 1) ^ lam last *
                    (t - (sLast : ℝ) * γ last + 1) ^ E₀ := by gcongr
              _ = ((2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) * ((sLast : ℝ) + 1) ^ lam last) *
                    (c₀ * (2 : ℝ) ^ (-(t - (sLast : ℝ) * γ last) * α) *
                      (t - (sLast : ℝ) * γ last + 1) ^ E₀) := by
                  rw [← h2comb]; ring
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) *
                ((sLast : ℝ) + 1) ^ lam last) *
              eMixedSeqNorm eps₀ (Set.indicator (hypCrossBoundarySlab (t - (sLast : ℝ) * γ last) γ₀)
                fun sInit ↦ ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (sInit j : ℝ) * γ₀ j) *
                  ∏ j, ((sInit j : ℝ) + 1) ^ lam₀ j)) := by gcongr
        _ = eMixedSeqNorm eps₀ (fun sInit ↦
              ENNReal.ofReal ((2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) *
                  ((sLast : ℝ) + 1) ^ lam last) *
                Set.indicator (hypCrossBoundarySlab (t - (sLast : ℝ) * γ last) γ₀) (fun sInit' ↦
                  ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (sInit' j : ℝ) * γ₀ j) *
                    ∏ j, ((sInit' j : ℝ) + 1) ^ lam₀ j)) sInit) :=
            (eMixedSeqNorm_const_mul _ _ _).symm
        _ ≤ eMixedSeqNorm eps₀ _ := eMixedSeqNorm_mono hdom_inner
    rw [eMixedSeqNorm_succ]
    change _ ≤ eSeqNorm1D (eps last) _
    have hcard_lo : (aK / 2) * (t + 1) ≤ ((Finset.Ico m₀ K).card : ℝ) := by
      have hcard_nat : (Finset.Ico m₀ K).card = K - m₀ := Nat.card_Ico m₀ K
      have h2 : K ≤ 2 * (K - m₀) := by dsimp [m₀]; omega
      have hcast : (K : ℝ) ≤ 2 * ((Finset.Ico m₀ K).card : ℝ) := by
        rw [hcard_nat]
        exact_mod_cast h2
      linarith
    rcases eq_or_ne (eps last) ∞ with htop | hntop
    · rw [htop, eSeqNorm1D_top, ENNReal.inv_top, ENNReal.toReal_zero, add_zero]
      obtain ⟨s₀, hs₀⟩ := hI_nonempty
      have hcard_1 : c_card = 1 := by simp [c_card, htop]
      rw [hcard_1, mul_assoc, mul_one]
      refine le_trans ?_ (le_iSup _ s₀)
      simpa only [target, mul_assoc] using hterm_ge s₀ hs₀
    · have hp : 0 < (eps last).toReal := ENNReal.toReal_pos (heps last).ne' hntop
      have hinv_eq : (eps last)⁻¹.toReal = 1 / (eps last).toReal := by
        rw [ENNReal.toReal_inv, one_div]
      rw [eSeqNorm1D_eq_tsum_rpow (heps last).ne' hntop, hinv_eq]
      let F : ℕ → ℝ≥0∞ := fun sLast ↦ eMixedSeqNorm (Fin.init eps) (fun sInit ↦
        Set.indicator (hypCrossBoundarySlab t γ) (fun s ↦
          ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (s j : ℝ) * γ j) *
            ∏ j, ((s j : ℝ) + 1) ^ lam j)) (Fin.snoc sInit sLast))
      have hsum_lo : ((Finset.Ico m₀ K).card : ℝ≥0∞) * (ENNReal.ofReal target) ^ (eps last).toReal ≤
          ∑' sLast, (F sLast) ^ (eps last).toReal := by
        calc ((Finset.Ico m₀ K).card : ℝ≥0∞) * (ENNReal.ofReal target) ^ (eps last).toReal
            = ∑ _sLast ∈ Finset.Ico m₀ K, (ENNReal.ofReal target) ^ (eps last).toReal := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ sLast ∈ Finset.Ico m₀ K, (F sLast) ^ (eps last).toReal :=
              Finset.sum_le_sum fun sLast hsLast ↦
                ENNReal.rpow_le_rpow (hterm_ge sLast hsLast) hp.le
          _ ≤ ∑' sLast, (F sLast) ^ (eps last).toReal :=
              sum_le_tsum (Finset.Ico m₀ K)
      calc ENNReal.ofReal (c₀ * c₁_lam * c₂_E₀ * c_card * (2 : ℝ) ^ (-t * α) *
              (t + 1) ^ (E₀ + lam last + 1 / (eps last).toReal))
          = ENNReal.ofReal (c_card * (t + 1) ^ (1 / (eps last).toReal) * target) := by
              congr 1
              rw [Real.rpow_add (by positivity)]
              dsimp [target]
              ring
        _ ≤ ENNReal.ofReal ((((Finset.Ico m₀ K).card : ℝ) ^ (1 / (eps last).toReal)) * target) := by
              refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ htarget_nn)
              have hrpow := Real.rpow_le_rpow (by positivity) hcard_lo
                (by positivity : 0 ≤ 1 / (eps last).toReal)
              rw [Real.mul_rpow (by positivity) (by positivity)] at hrpow
              simpa [c_card, hinv_eq] using hrpow
        _ = (((Finset.Ico m₀ K).card : ℝ≥0∞) * (ENNReal.ofReal target) ^ (eps last).toReal) ^
              (1 / (eps last).toReal) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                mul_one_div_cancel hp.ne', ENNReal.rpow_one, ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity),
                ENNReal.ofReal_natCast]
        _ ≤ (∑' sLast, (F sLast) ^ (eps last).toReal) ^ (1 / (eps last).toReal) :=
              ENNReal.rpow_le_rpow hsum_lo (by positivity)

/-- Repaired Lemma 4 (`arXiv:2106.07188v2`, Section 1, pp. 11–12) on the boundary slab
$\{s \in \mathbb{Z}_+^{m+1} : n \le \langle s, \gamma \rangle < n + \gamma_0\}$ for all
positive real weights $\gamma_j > 0$, all exponents $0 < \varepsilon_j \le \infty$, and all
$\bar{\lambda}$. -/
theorem lemma_four_slab {m : ℕ} {γ : Fin (m + 1) → ℝ} (hγ : ∀ j, 0 < γ j)
    {eps : Fin (m + 1) → ℝ≥0∞} (heps : ∀ j, 0 < eps j) {α : ℝ} (hα : 0 < α)
    (lam : Fin (m + 1) → ℝ) :
    ∃ c > 0, ∀ n : ℕ,
      ENNReal.ofReal (c * (2 : ℝ) ^ (-(n : ℝ) * α) *
        ((n : ℝ) + 1) ^ (∑ j, lam j + ∑ j ∈ Finset.univ.erase 0, (eps j)⁻¹.toReal)) ≤
      eMixedSeqNorm eps (Set.indicator (hypCrossBoundarySlab (n : ℝ) γ) fun s ↦
        ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (s j : ℝ) * γ j) *
          ∏ j, ((s j : ℝ) + 1) ^ lam j)) := by
  obtain ⟨c, hc, hreal⟩ := lemma_four_slab_real_aux hγ heps hα lam
  refine ⟨c, hc, fun n ↦ ?_⟩
  simpa using hreal (n : ℝ) (Nat.cast_nonneg n)

/-- Exact-hyperplane Lemma 4 (`arXiv:2106.07188v2`, Section 1, pp. 11–12) for integer weights
with $\gamma_0 = 1$, where the boundary slab coincides with the exact hyperplane
$\kappa^{m+1}(n, \gamma)$ and the lower bound holds verbatim on `hypCrossBoundary`. -/
theorem lemma_four_nat_weights {m : ℕ} {γ : Fin (m + 1) → ℕ} (hγ0 : γ 0 = 1)
    (hγ : ∀ j, 0 < γ j) {eps : Fin (m + 1) → ℝ≥0∞} (heps : ∀ j, 0 < eps j) {α : ℝ}
    (hα : 0 < α) (lam : Fin (m + 1) → ℝ) :
    ∃ c > 0, ∀ n : ℕ,
      ENNReal.ofReal (c * (2 : ℝ) ^ (-(n : ℝ) * α) *
        ((n : ℝ) + 1) ^ (∑ j, lam j + ∑ j ∈ Finset.univ.erase 0, (eps j)⁻¹.toReal)) ≤
      eMixedSeqNorm eps (Set.indicator (hypCrossBoundary (n : ℝ) (fun j ↦ (γ j : ℝ))) fun s ↦
        ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (s j : ℝ) * (γ j : ℝ)) *
          ∏ j, ((s j : ℝ) + 1) ^ lam j)) := by
  obtain ⟨c, hc, hslab⟩ := lemma_four_slab (fun j ↦ (by exact_mod_cast hγ j : 0 < (γ j : ℝ)))
    heps hα lam
  refine ⟨c, hc, fun n ↦ ?_⟩
  refine (hslab n).trans (eMixedSeqNorm_indicator_mono eps (fun s hs ↦ ?_) _)
  rw [mem_hypCrossBoundarySlab, hγ0, Nat.cast_one] at hs
  rw [mem_hypCrossBoundary]
  have hsum_nat : (n : ℝ) ≤ ((∑ j, s j * γ j : ℕ) : ℝ) ∧
      ((∑ j, s j * γ j : ℕ) : ℝ) < (n + 1 : ℕ) := by
    simpa [Nat.cast_sum] using hs
  have h1 : n ≤ ∑ j, s j * γ j := Nat.cast_le.mp hsum_nat.1
  have h2 : ∑ j, s j * γ j < n + 1 := Nat.cast_lt.mp hsum_nat.2
  have heq : ∑ j, s j * γ j = n := by omega
  simpa [Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℝ) heq

/-- Section 1, Remark 1 (`arXiv:2106.07188v2`, p. 12): specialization of Lemma 3 to
$\bar{\lambda} = 0$ for all $0 < \gamma'_j \le \gamma_j$ and $0 < \theta_j \le \infty$. -/
theorem remark_one_zero_lambda {m : ℕ} {γ' γ : Fin (m + 1) → ℝ} (hγ' : ∀ j, 0 < γ' j)
    (hγ : ∀ j, γ' j ≤ γ j) {θ : Fin (m + 1) → ℝ≥0∞} (hθ : ∀ j, 0 < θ j) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ n : ℕ,
      eMixedSeqNorm θ (Set.indicator (hypCrossComplement (n : ℝ) γ') fun s ↦
        ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (s j : ℝ) * γ j))) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-(n : ℝ) * α * minRatio γ' γ) *
        ((n : ℝ) + 1) ^ ∑ j ∈ (activeCoords γ' γ).erase
          ((activeCoords γ' γ).min' (activeCoords_nonempty γ' γ)), (θ j)⁻¹.toReal) := by
  have hadm := isAdmissibleExponent_zero_lam (activeCoords γ' γ) (activeCoords_nonempty γ' γ) hθ
  obtain ⟨C, hC, hbd⟩ := lemma_three_ennreal hγ' hγ hθ hα (fun _ ↦ 0) hadm
  refine ⟨C, hC, fun n ↦ ?_⟩
  have hexp : setExponent (activeCoords γ' γ) (activeCoords_nonempty γ' γ) θ (fun _ ↦ 0) =
      ∑ j ∈ (activeCoords γ' γ).erase
        ((activeCoords γ' γ).min' (activeCoords_nonempty γ' γ)), (θ j)⁻¹.toReal := by
    rw [setExponent_def]
    simp
  simpa [hexp] using hbd n

/-- Section 1, Remark 1 (`arXiv:2106.07188v2`, p. 12): specialization of `remark_one_zero_lambda`
to the prefix-active weight configuration $\gamma_j = \gamma'_j = 1$ for $j < \nu$ and
$1 < \gamma'_j < \gamma_j$ for $j \ge \nu$ ($1 \le \nu \le m + 1$), giving
`minRatio γ' γ = 1`, `(activeCoords γ' γ).card = ν`, and polynomial exponent
$\sum_{1 \le j < \nu} \theta_j^{-1}$. -/
theorem remark_one_prefix_active {m ν : ℕ} (hν1 : 1 ≤ ν) (hνm : ν ≤ m + 1)
    {γ' γ : Fin (m + 1) → ℝ}
    (hpref : ∀ j : Fin (m + 1), (j : ℕ) < ν → γ' j = 1 ∧ γ j = 1)
    (htail : ∀ j : Fin (m + 1), ν ≤ (j : ℕ) → 1 < γ' j ∧ γ' j < γ j)
    {θ : Fin (m + 1) → ℝ≥0∞} (hθ : ∀ j, 0 < θ j) {α : ℝ} (hα : 0 < α) :
    minRatio γ' γ = 1 ∧
    (activeCoords γ' γ).card = ν ∧
    ∃ C > 0, ∀ n : ℕ,
      eMixedSeqNorm θ (Set.indicator (hypCrossComplement (n : ℝ) γ') fun s ↦
        ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (s j : ℝ) * γ j))) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-(n : ℝ) * α) *
        ((n : ℝ) + 1) ^ ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦
          1 ≤ (j : ℕ) ∧ (j : ℕ) < ν), (θ j)⁻¹.toReal) := by
  have hγ' : ∀ j, 0 < γ' j := fun j ↦ by
    by_cases hj : (j : ℕ) < ν
    · rw [(hpref j hj).1]; exact zero_lt_one
    · exact zero_lt_one.trans (htail j (not_lt.mp hj)).1
  have hγ : ∀ j, γ' j ≤ γ j := fun j ↦ by
    by_cases hj : (j : ℕ) < ν
    · rw [(hpref j hj).1, (hpref j hj).2]
    · exact (htail j (not_lt.mp hj)).2.le
  have hratio_ge : ∀ j : Fin (m + 1), 1 ≤ γ j / γ' j := fun j ↦ by
    rw [one_le_div (hγ' j)]
    exact hγ j
  have h0_lt : ((0 : Fin (m + 1)) : ℕ) < ν := by
    rw [Fin.val_zero]
    omega
  have hratio0 : γ 0 / γ' 0 = 1 := by
    rw [(hpref 0 h0_lt).1, (hpref 0 h0_lt).2, div_one]
  have hmin : minRatio γ' γ = 1 := by
    refine le_antisymm ?_ ?_
    · exact (minRatio_le γ' γ 0).trans_eq hratio0
    · rw [minRatio_def, Finset.le_inf'_iff]
      intro j _
      exact hratio_ge j
  have hA : activeCoords γ' γ = Finset.univ.filter (fun j : Fin (m + 1) ↦ (j : ℕ) < ν) := by
    ext j
    simp only [mem_activeCoords, hmin, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      by_contra hge
      have hgt : 1 < γ j / γ' j := (one_lt_div (hγ' j)).mpr (htail j (not_lt.mp hge)).2
      linarith
    · intro hj
      rw [(hpref j hj).1, (hpref j hj).2, div_one]
  have hcard : (activeCoords γ' γ).card = ν := by
    rw [hA]
    have hbij : (Finset.univ.filter (fun j : Fin (m + 1) ↦ (j : ℕ) < ν)).card =
        (Finset.range ν).card := by
      refine Finset.card_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range]
        exact (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro k hk
        have hkν : k < ν := Finset.mem_range.mp hk
        exact ⟨⟨k, lt_of_lt_of_le hkν hνm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkν⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hminA : (activeCoords γ' γ).min' (activeCoords_nonempty γ' γ) = 0 := by
    rw [Finset.min'_eq_iff]
    refine ⟨?_, fun y _ ↦ Fin.zero_le y⟩
    rw [hA, Finset.mem_filter]
    exact ⟨Finset.mem_univ 0, h0_lt⟩
  have herase : (activeCoords γ' γ).erase
      ((activeCoords γ' γ).min' (activeCoords_nonempty γ' γ)) =
      Finset.univ.filter (fun j : Fin (m + 1) ↦ 1 ≤ (j : ℕ) ∧ (j : ℕ) < ν) := by
    rw [hminA, hA]
    ext j
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hlt⟩
      refine ⟨?_, hlt⟩
      have hval : (j : ℕ) ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
      omega
    · rintro ⟨hge, hlt⟩
      refine ⟨fun h0 ↦ ?_, hlt⟩
      rw [h0] at hge
      simp at hge
  obtain ⟨C, hC, hbd⟩ := remark_one_zero_lambda hγ' hγ hθ hα
  refine ⟨hmin, hcard, C, hC, fun n ↦ ?_⟩
  have hn := hbd n
  rw [hmin, mul_one, herase] at hn
  exact hn

end Papers.arxiv_2106_07188
