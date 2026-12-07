module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Ekholm, Piotr Kucharski, Pietro
   Longhi, "Knot homologies and generalized quiver partition functions", arXiv:2108.12645 (v2),
   https://arxiv.org/abs/2108.12645. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12645.RedundantPairs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Knot `10_{132}`: Level-2 Obstruction and Twice-Wrapped Basic Disks

The fundamental and second symmetrically colored superpolynomials of `10_{132}`, the `11`-generator
standard quiver specialization at levels `x¹` and `x²`, the universal level-`2` obstruction
(`P_2 ≠ P_Q|_{x²}` for all `n : Fin 6 → ℤ` and all `11 × 11` linking matrices `C`), generator
counts, and the exact `(1 + q² t^{±1})`-factored difference on `cMatrix10132`, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_12645.p1_10132`, `diag10132`, `cv10132`, `specializedCoeff_10132_level1`:
  fundamental superpolynomial `P_1` and `11`-node degree table.
- `Papers.arxiv_2108_12645.pq10132_4` .. `pq10132_12`, `pq10132X2`,
  `specializedCoeff_10132_level2`: `x²`-level quiver prediction.
- `Papers.arxiv_2108_12645.p10132_0` .. `p10132_12`, `p2_10132`,
  `p2_10132_ne_pq10132X2_forall_matrix`, `no_standard_quiver_10132_level2`: second symmetric
  superpolynomial for arbitrary `n : Fin 6 → ℤ` and universal obstruction.
- `Papers.arxiv_2108_12645.cMatrix10132`, `tildeP10132_0` .. `tildeP10132_12`,
  `p2_10132_sub_pq10132X2_cMatrix10132`, `generator_counts_10132`: solved `11 × 11` linking
  matrix, `(1 + q² t^{±1})`-factored difference, and generator counts.

## Source correspondence

Formalizes Section 6.3 (`eq:once-around-disks-10132`, `eq:10132-level-2-difference-short`) and
Appendix B (`sec:10132`, `eq:10132-PQ-x2`, `eq:10132-P2`, `eq:10132-level-2-difference`) of
`arXiv:2108.12645v2`.
-/

public section

namespace Papers.arxiv_2108_12645

open QAnalogue

variable {K : Type*} [Field K]

section StandardQuiverLevels

private lemma neg_one_mul_neg_zpow (t : K) (n : ℤ) :
    (-1 : K) ^ n * (-t) ^ n = t ^ n := by rw [← mul_zpow, neg_one_mul, neg_neg]

private lemma specializedCoeff_ofMatrix_one {m : ℕ} (C : Matrix (Fin m) (Fin m) ℤ)
    (cv : KnotChangeOfVars m) {a q t : Kˣ} (hqt : IsQTGeneric q t) :
    (GeneralizedQuiver.ofMatrix C).specializedCoeff cv a q t 1 *
        qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 1 =
      ∑ i : Fin m, (a : K) ^ (cv.aDeg i) * (q : K) ^ (cv.qDeg i) * (t : K) ^ (C i i) := by
  classical
  let Q := GeneralizedQuiver.ofMatrix C
  have hP1 := qPochhammer_sq_ne_zero_of_isQGeneric hqt.isQGeneric 1
  have hR1 := refinedFactor_one 1 q t 1 (qPochhammer_refined_ne_zero_of_isQTGeneric hqt 1 1 1)
  rw [GeneralizedQuiver.specializedCoeff_def, Finset.sum_mul]
  refine (Finset.sum_bij (fun (i : Fin m) _ (k : Fin m) _ ↦ if k = i then 1 else 0)
    ?_ ?_ ?_ ?_).symm
  · intro i _; simp only [Finset.mem_filter, Finset.mem_pi, Finset.mem_range,
      GeneralizedQuiver.ofMatrix_mult, PNat.val_ofNat, one_mul]
    exact ⟨fun k _ ↦ by split_ifs <;> omega, by simp⟩
  · intro i₁ _ i₂ _ h; have hi := congrFun (congrFun h i₁) (Finset.mem_univ i₁)
    simp only [↓reduceIte] at hi; split_ifs at hi with heq; exact heq
  · intro d hd; simp only [Finset.mem_filter, Finset.mem_pi, Finset.mem_range,
      GeneralizedQuiver.ofMatrix_mult, PNat.val_ofNat, one_mul] at hd
    obtain ⟨i, _, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ x, d x _ ≠ 0)
    have hi1 : d i (Finset.mem_univ i) = 1 := by have := hd.1 i (Finset.mem_univ i); omega
    refine ⟨i, Finset.mem_univ i, funext fun k ↦ funext fun hk ↦ ?_⟩
    by_cases hki : k = i
    · subst hki; simp [hi1]
    · simp only [hki, ↓reduceIte]
      have hle := Finset.add_le_sum (f := fun u : Fin m ↦ d u (Finset.mem_univ u))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ k) (Ne.symm hki)
      have hk_eq : d k hk = d k (Finset.mem_univ k) := rfl; omega
  · intro i _; symm
    have hf : (Finsupp.equivFunOnFinite.symm fun k : Fin m ↦ if k = i then 1 else 0) =
        Finsupp.single i 1 := by ext k; simp [Finsupp.single_apply, eq_comm]
    have hrf : (∏ k : Fin m, refinedFactor (Q.mult k) (Q.signs k) q t (Finsupp.single i 1 k)) =
        (qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 1)⁻¹ :=
      Finset.prod_eq_single i (fun k _ hki ↦ by simp [Ne.symm hki])
        (fun hi ↦ absurd (Finset.mem_univ i) hi) |>.trans (by simp [Q, hR1])
    have hsp : (∏ k : Fin m, (((q : K) ^ (cv.qDeg k - Q.diagWeight k) * (a : K) ^ (cv.aDeg k) *
        (-(t : K)) ^ (Q.diagWeight k)) ^ (if k = i then 1 else 0))) =
        (q : K) ^ (cv.qDeg i - C i i) * (a : K) ^ (cv.aDeg i) * (-(t : K)) ^ (C i i) :=
      Finset.prod_eq_single i (fun k _ hki ↦ by simp [hki])
        (fun hi ↦ absurd (Finset.mem_univ i) hi) |>.trans (by simp [Q])
    have hqadd : (q : K) ^ (C i i) * (q : K) ^ (cv.qDeg i - C i i) = (q : K) ^ (cv.qDeg i) := by
      rw [← zpow_add₀ q.ne_zero]; congr 1; ring
    rw [hf, GeneralizedQuiver.refinedCoeff_def, show Q.diagExp (Finsupp.single i 1) = C i i by
      simp [Q], show Q.quadExp (Finsupp.single i 1) = C i i by simp [Q], hrf, hsp]
    trans (a : K) ^ cv.aDeg i * ((q : K) ^ C i i * (q : K) ^ (cv.qDeg i - C i i)) *
        ((-1 : K) ^ C i i * (-(t : K)) ^ C i i) *
        ((qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 1)⁻¹ *
          qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 1)
    · ring
    · rw [hqadd, neg_one_mul_neg_zpow, inv_mul_cancel₀ hP1, mul_one]

private lemma specializedCoeff_ofMatrix_two {m : ℕ} {C : Matrix (Fin m) (Fin m) ℤ}
    (hC : C.IsSymm) (cv : KnotChangeOfVars m) {a q t : Kˣ} (hqt : IsQTGeneric q t) :
    (GeneralizedQuiver.ofMatrix C).specializedCoeff cv a q t 2 *
        qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 2 =
      (∑ i : Fin m, (a : K) ^ (2 * cv.aDeg i) * (q : K) ^ (2 * cv.qDeg i + 2 * C i i) *
          (t : K) ^ (2 * C i i)) +
        ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2),
          ((q : K) ^ 2 + 1) * (a : K) ^ (cv.aDeg p.1 + cv.aDeg p.2) *
            (q : K) ^ (2 * C p.1 p.2 + cv.qDeg p.1 + cv.qDeg p.2) *
            (t : K) ^ (C p.1 p.1 + C p.2 p.2) := by
  classical
  let Q := GeneralizedQuiver.ofMatrix C
  have hQsym : Q.IsSymmetric := by
    rw [Q.isSymmetric_iff_arrows_isSymm, GeneralizedQuiver.ofMatrix_arrows]; exact hC
  have hP1 := qPochhammer_sq_ne_zero_of_isQGeneric hqt.isQGeneric 1
  have hP2 := qPochhammer_sq_ne_zero_of_isQGeneric hqt.isQGeneric 2
  have hR1 := refinedFactor_one 1 q t 1 (qPochhammer_refined_ne_zero_of_isQTGeneric hqt 1 1 1)
  have hR2 := refinedFactor_one 1 q t 2 (qPochhammer_refined_ne_zero_of_isQTGeneric hqt 1 1 2)
  have hP2_ratio : (qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 1)⁻¹ *
      (qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 1)⁻¹ *
      qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 2 = (q : K) ^ 2 + 1 := by
    rw [show qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 2 = qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 1 *
      qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 1 * ((q : K) ^ 2 + 1) by
        rw [qPochhammer_succ_right, qPochhammer_one]; ring]
    field_simp [hP1]
  let S := (Finset.univ.pi fun _ : Fin m ↦ Finset.range 3).filter
    (fun d ↦ ∑ i : Fin m, (Q.mult i : ℕ) * d i (Finset.mem_univ i) = 2)
  let F (d : ∀ i : Fin m, i ∈ Finset.univ → ℕ) : K :=
    (Q.refinedCoeff q t (Finsupp.equivFunOnFinite.symm fun i ↦ d i (Finset.mem_univ i)) *
      ∏ i : Fin m, (((q : K) ^ (cv.qDeg i - Q.diagWeight i) * (a : K) ^ (cv.aDeg i) *
        (-(t : K)) ^ (Q.diagWeight i)) ^ (d i (Finset.mem_univ i)))) *
      qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 2
  rw [GeneralizedQuiver.specializedCoeff_def, Finset.sum_mul]; change ∑ d ∈ S, F d = _
  rw [← Finset.sum_filter_add_sum_filter_not S
    (fun d ↦ ∃ i : Fin m, d i (Finset.mem_univ i) = 2) F]
  congr 1
  · refine (Finset.sum_bij (fun (i : Fin m) _ (k : Fin m) _ ↦ if k = i then 2 else 0)
      ?_ ?_ ?_ ?_).symm
    · intro i _; simp only [S, Q, Finset.mem_filter, Finset.mem_pi, Finset.mem_range,
        GeneralizedQuiver.ofMatrix_mult, PNat.val_ofNat, one_mul]
      exact ⟨⟨fun k _ ↦ by split_ifs <;> omega, by simp⟩, ⟨i, by simp⟩⟩
    · intro i₁ _ i₂ _ h; have hi := congrFun (congrFun h i₁) (Finset.mem_univ i₁)
      simp only [↓reduceIte] at hi; split_ifs at hi with heq; exact heq
    · intro d hd; simp only [S, Q, Finset.mem_filter, Finset.mem_pi, Finset.mem_range,
        GeneralizedQuiver.ofMatrix_mult, PNat.val_ofNat, one_mul] at hd
      obtain ⟨⟨_, hsum⟩, ⟨i, hi2⟩⟩ := hd
      refine ⟨i, Finset.mem_univ i, funext fun k ↦ funext fun hk ↦ ?_⟩
      by_cases hki : k = i
      · subst hki; simp [hi2]
      · simp only [hki, ↓reduceIte]
        have hle := Finset.add_le_sum (f := fun u : Fin m ↦ d u (Finset.mem_univ u))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ k) (Ne.symm hki)
        have hk_eq : d k hk = d k (Finset.mem_univ k) := rfl; omega
    · intro i _; symm; dsimp only [F]
      have hf : (Finsupp.equivFunOnFinite.symm fun k : Fin m ↦ if k = i then 2 else 0) =
          Finsupp.single i 2 := by ext k; simp [Finsupp.single_apply, eq_comm]
      have hrf : (∏ k : Fin m, refinedFactor (Q.mult k) (Q.signs k) q t (Finsupp.single i 2 k)) =
          (qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 2)⁻¹ :=
        Finset.prod_eq_single i (fun k _ hki ↦ by simp [Ne.symm hki])
          (fun hi ↦ absurd (Finset.mem_univ i) hi) |>.trans (by simp [Q, hR2])
      have hsp : (∏ k : Fin m, (((q : K) ^ (cv.qDeg k - Q.diagWeight k) * (a : K) ^ (cv.aDeg k) *
          (-(t : K)) ^ (Q.diagWeight k)) ^ (if k = i then 2 else 0))) =
          ((q : K) ^ (cv.qDeg i - C i i) * (a : K) ^ (cv.aDeg i) * (-(t : K)) ^ (C i i)) ^ 2 :=
        Finset.prod_eq_single i (fun k _ hki ↦ by simp [hki])
          (fun hi ↦ absurd (Finset.mem_univ i) hi) |>.trans (by simp [Q])
      rw [hf, GeneralizedQuiver.refinedCoeff_def, show Q.diagExp (Finsupp.single i 2) = 2 * C i i
        by simp [Q]; ring, show Q.quadExp (Finsupp.single i 2) = 4 * C i i by simp [Q]; ring,
        hrf, hsp, mul_pow, mul_pow]
      have hq2 : (q : K) ^ (4 * C i i) * ((q : K) ^ (cv.qDeg i - C i i)) ^ 2 =
          (q : K) ^ (2 * cv.qDeg i + 2 * C i i) := by
        rw [sq, ← zpow_add₀ q.ne_zero, ← zpow_add₀ q.ne_zero]; congr 1; ring
      have ha2 : ((a : K) ^ cv.aDeg i) ^ 2 = (a : K) ^ (2 * cv.aDeg i) := by
        rw [sq, ← zpow_add₀ a.ne_zero]; congr 1; ring
      have ht2 : (-1 : K) ^ (2 * C i i) * ((-(t : K)) ^ C i i) ^ 2 = (t : K) ^ (2 * C i i) := by
        rw [sq, ← zpow_add₀ (neg_ne_zero.mpr t.ne_zero), show C i i + C i i = 2 * C i i by ring,
          neg_one_mul_neg_zpow]
      trans ((a : K) ^ cv.aDeg i) ^ 2 *
          ((q : K) ^ (4 * C i i) * ((q : K) ^ (cv.qDeg i - C i i)) ^ 2) *
          ((-1 : K) ^ (2 * C i i) * ((-(t : K)) ^ C i i) ^ 2) *
          ((qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 2)⁻¹ *
            qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 2)
      · ring
      · rw [ha2, hq2, ht2, inv_mul_cancel₀ hP2, mul_one]
  · refine (Finset.sum_bij (fun (p : Fin m × Fin m) _ (k : Fin m) _ ↦
        (if k = p.1 then 1 else 0) + (if k = p.2 then 1 else 0)) ?_ ?_ ?_ ?_).symm
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hne : p.1 ≠ p.2 := ne_of_lt hp
      simp only [S, Q, Finset.mem_filter, Finset.mem_pi, Finset.mem_range,
        GeneralizedQuiver.ofMatrix_mult, PNat.val_ofNat, one_mul, not_exists]
      refine ⟨⟨fun k _ ↦ by split_ifs <;> omega, by simp [Finset.sum_add_distrib]⟩, fun k ↦ ?_⟩
      split_ifs with h1 h2 <;> [exact absurd (h1.symm.trans h2) hne; omega; omega; omega]
    · intro p₁ hp₁ p₂ hp₂ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1 := congrFun (congrFun h p₁.1) (Finset.mem_univ p₁.1)
      have h2 := congrFun (congrFun h p₁.2) (Finset.mem_univ p₁.2)
      simp only [↓reduceIte, ne_of_lt hp₁, ne_of_gt hp₁, add_zero, zero_add] at h1 h2
      have hp1_mem : p₁.1 = p₂.1 ∨ p₁.1 = p₂.2 := by
        by_contra hc; push Not at hc; simp [hc.1, hc.2] at h1
      have hp2_mem : p₁.2 = p₂.1 ∨ p₁.2 = p₂.2 := by
        by_contra hc; push Not at hc; simp [hc.1, hc.2] at h2
      have hlt₁ : p₁.1.val < p₁.2.val := hp₁; have hlt₂ : p₂.1.val < p₂.2.val := hp₂
      rcases hp1_mem with e1 | e1 <;> rcases hp2_mem with e2 | e2 <;>
        [exact absurd (e1 ▸ e2 ▸ hlt₁) (lt_irrefl _); exact Prod.ext e1 e2;
         (exfalso; rw [e1, e2] at hlt₁; omega); exact absurd (e1 ▸ e2 ▸ hlt₁) (lt_irrefl _)]
    · intro d hd; simp only [S, Q, Finset.mem_filter, Finset.mem_pi, Finset.mem_range,
        GeneralizedQuiver.ofMatrix_mult, PNat.val_ofNat, one_mul, not_exists] at hd
      obtain ⟨⟨hub, hsum⟩, hno2⟩ := hd
      have h01 (k : Fin m) : d k (Finset.mem_univ k) =
          if d k (Finset.mem_univ k) = 1 then 1 else 0 := by
        have := hub k (Finset.mem_univ k); have := hno2 k; split_ifs <;> omega
      let U := Finset.univ.filter (fun k : Fin m ↦ d k (Finset.mem_univ k) = 1)
      have hcard : U.card = 2 := by
        rw [Finset.card_filter, ← hsum]; exact Finset.sum_congr rfl fun k _ ↦ (h01 k).symm
      obtain ⟨x, y, hxy, hU⟩ := Finset.card_eq_two.mp hcard
      refine ⟨(min x y, max x y), by simp [min_lt_max.mpr hxy],
        funext fun k ↦ funext fun hk ↦ ?_⟩
      have hmem : d k (Finset.mem_univ k) = 1 ↔ k = min x y ∨ k = max x y := by
        have hm : k ∈ U ↔ k = x ∨ k = y := by simp [hU]
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hm; rw [hm]
        rcases lt_trichotomy x y with hlt | rfl | hgt <;>
          [simp [min_eq_left hlt.le, max_eq_right hlt.le]; exact absurd rfl hxy;
           simp [min_eq_right hgt.le, max_eq_left hgt.le, or_comm]]
      have hne_mm : min x y ≠ max x y := ne_of_lt (min_lt_max.mpr hxy)
      have hk_eq : d k hk = d k (Finset.mem_univ k) := rfl; rw [hk_eq, h01 k]
      by_cases h1 : k = min x y
      · subst h1; simp [hne_mm, hmem.mpr (Or.inl rfl)]
      · by_cases h2 : k = max x y
        · subst h2; simp [Ne.symm hne_mm, hmem.mpr (Or.inr rfl)]
        · have hnot : d k (Finset.mem_univ k) ≠ 1 := fun hc ↦ (hmem.mp hc).elim h1 h2
          simp [h1, h2, hnot]
    · intro p hp; symm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hne : p.1 ≠ p.2 := ne_of_lt hp; dsimp only [F]
      let e12 : Fin m →₀ ℕ := Finsupp.single p.1 1 + Finsupp.single p.2 1
      have hf : (Finsupp.equivFunOnFinite.symm fun k : Fin m ↦
          (if k = p.1 then 1 else 0) + (if k = p.2 then 1 else 0)) = e12 := by
        ext k; simp [e12, Finsupp.single_apply, eq_comm]
      have hdExp : Q.diagExp e12 = C p.1 p.1 + C p.2 p.2 := by
        dsimp only [e12]; rw [GeneralizedQuiver.diagExp_add]; simp [Q]
      have hqExp : Q.quadExp e12 = C p.1 p.1 + C p.2 p.2 + 2 * C p.1 p.2 := by
        dsimp only [e12]; rw [GeneralizedQuiver.quadExp_add_single hQsym]
        simp [Q, GeneralizedQuiver.quadWeight_def, Finsupp.single_apply, hC.apply p.1 p.2]
      have hpair_prod (g : Fin m → ℕ → K) (hg0 : ∀ k, g k 0 = 1) :
          (∏ k : Fin m, g k ((if k = p.1 then 1 else 0) + (if k = p.2 then 1 else 0))) =
            g p.1 1 * g p.2 1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p.1),
          ← Finset.mul_prod_erase (Finset.univ.erase p.1) _
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p.2⟩)]
        have herase : ∏ k ∈ (Finset.univ.erase p.1).erase p.2,
            g k ((if k = p.1 then 1 else 0) + (if k = p.2 then 1 else 0)) = 1 :=
          Finset.prod_eq_one fun k hk ↦ by
            simp only [Finset.mem_erase] at hk; simp [hk.1, hk.2.1, hg0]
        rw [herase, mul_one]; simp [hne, hne.symm]
      have hrfProd : (∏ k : Fin m, refinedFactor (Q.mult k) (Q.signs k) q t (e12 k)) =
          (qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 1)⁻¹ *
            (qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 1)⁻¹ := by
        have hval (k : Fin m) : e12 k = (if k = p.1 then 1 else 0) + (if k = p.2 then 1 else 0) :=
          by simp [e12, Finsupp.single_apply, eq_comm]
        simp_rw [hval]
        rw [hpair_prod (fun k n ↦ refinedFactor (Q.mult k) (Q.signs k) q t n) (by simp)]
        simp [Q, hR1]
      have hspProd := hpair_prod (fun k n ↦
        ((q : K) ^ (cv.qDeg k - Q.diagWeight k) * (a : K) ^ (cv.aDeg k) *
          (-(t : K)) ^ (Q.diagWeight k)) ^ n) (by simp)
      rw [hf, GeneralizedQuiver.refinedCoeff_def, hdExp, hqExp, hrfProd, hspProd]
      simp only [Q, GeneralizedQuiver.diagWeight_ofMatrix, pow_one]
      have ha12 := (zpow_add₀ a.ne_zero (cv.aDeg p.1) (cv.aDeg p.2)).symm
      have hq12 : (q : K) ^ (C p.1 p.1 + C p.2 p.2 + 2 * C p.1 p.2) *
          (q : K) ^ (cv.qDeg p.1 - C p.1 p.1) * (q : K) ^ (cv.qDeg p.2 - C p.2 p.2) =
          (q : K) ^ (2 * C p.1 p.2 + cv.qDeg p.1 + cv.qDeg p.2) := by
        rw [← zpow_add₀ q.ne_zero, ← zpow_add₀ q.ne_zero]; congr 1; ring
      have ht12 : (-1 : K) ^ (C p.1 p.1 + C p.2 p.2) *
          ((-(t : K)) ^ C p.1 p.1 * (-(t : K)) ^ C p.2 p.2) =
          (t : K) ^ (C p.1 p.1 + C p.2 p.2) := by
        rw [← zpow_add₀ (neg_ne_zero.mpr t.ne_zero), neg_one_mul_neg_zpow]
      trans ((qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 1)⁻¹ *
          (qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 1)⁻¹ *
          qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 2) *
          ((a : K) ^ cv.aDeg p.1 * (a : K) ^ cv.aDeg p.2) *
          ((q : K) ^ (C p.1 p.1 + C p.2 p.2 + 2 * C p.1 p.2) *
            (q : K) ^ (cv.qDeg p.1 - C p.1 p.1) * (q : K) ^ (cv.qDeg p.2 - C p.2 p.2)) *
          ((-1 : K) ^ (C p.1 p.1 + C p.2 p.2) *
            ((-(t : K)) ^ C p.1 p.1 * (-(t : K)) ^ C p.2 p.2))
      · ring
      · rw [hP2_ratio, ha12, hq12, ht12]

end StandardQuiverLevels

/-! ### The Knot `10_{132}` -/

section Knot10132

/-- Fundamental (`r = 1`) reduced superpolynomial `P_1(a, q, t)` of the knot `10_{132}`. -/
noncomputable def p1_10132 (a q t : Kˣ) : K :=
  let a : K := a; let q : K := q; let t : K := t
  a ^ 2 * (q ^ 2 * (t ^ 3 + t ^ 2) + (t + 1) / q ^ 2) +
    a ^ 4 * (q ^ 4 * t ^ 6 + t ^ 2 / q ^ 4 + (2 * t ^ 4 + t ^ 3)) +
    a ^ 6 * (q ^ 2 * t ^ 7 + t ^ 5 / q ^ 2)

/-- Homological `t`-degrees `t_i = C_{ii}` for the `11` once-around generators of `10_{132}`. -/
def diag10132 : Fin 11 → ℤ := ![7, 5, 6, 4, 4, 3, 2, 3, 2, 1, 0]
lemma diag10132_def : diag10132 = ![7, 5, 6, 4, 4, 3, 2, 3, 2, 1, 0] := by rfl

/-- Change-of-variables data `(a_i, q_i)` for the `11` once-around generators of `10_{132}`. -/
def cv10132 : KnotChangeOfVars 11 :=
  ⟨![6, 6, 4, 4, 4, 4, 4, 2, 2, 2, 2], ![2, -2, 4, 0, 0, 0, -4, 2, 2, -2, -2]⟩
lemma cv10132_def : cv10132 =
    ⟨![6, 6, 4, 4, 4, 4, 4, 2, 2, 2, 2], ![2, -2, 4, 0, 0, 0, -4, 2, 2, -2, -2]⟩ := by rfl

/-- Explicit evaluation of `cv10132.qDeg i - diag10132 i` across the `11` once-around generators
of `10_{132}`. -/
theorem cv10132_sub_diag10132 (i : Fin 11) :
    cv10132.qDeg i - diag10132 i =
      (![-5, -7, -2, -4, -4, -3, -6, -1, 0, -3, -2] : Fin 11 → ℤ) i := by fin_cases i <;> rfl

private lemma sum_fin11 {M : Type*} [AddCommMonoid M] (f : Fin 11 → M) :
    ∑ i : Fin 11, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  iterate 10 rw [Fin.sum_univ_castSucc]
  rw [Fin.sum_univ_one]; rfl

/-- Level-`1` verification for `10_{132}`: for every `11 × 11` integer matrix `C` with diagonal
`diag10132` and generic `(q, t)`, the `x¹` quiver coefficient times `(q²; q²)_1` equals
`p1_10132 a q t`. -/
theorem specializedCoeff_10132_level1 {C : Matrix (Fin 11) (Fin 11) ℤ}
    (hdiag : ∀ i : Fin 11, C i i = diag10132 i) {a q t : Kˣ} (hqt : IsQTGeneric q t) :
    (GeneralizedQuiver.ofMatrix C).specializedCoeff cv10132 a q t 1 *
        qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 1 = p1_10132 a q t := by
  rw [specializedCoeff_ofMatrix_one C cv10132 hqt, sum_fin11]
  simp only [hdiag, cv10132, diag10132, p1_10132, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  field_simp [a.ne_zero, q.ne_zero, t.ne_zero]; ring

/-- Coefficient of `a¹²` in `P_Q|_{x²}` for `10_{132}`. -/
noncomputable def pq10132_12 (C : Matrix (Fin 11) (Fin 11) ℤ) (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  (q ^ 2 + 1) * t ^ 12 * q ^ (2 * C 0 1) + t ^ 14 * q ^ 18 + t ^ 10 * q ^ 6

/-- Coefficient of `a¹⁰` in `P_Q|_{x²}` for `10_{132}`. -/
noncomputable def pq10132_10 (C : Matrix (Fin 11) (Fin 11) ℤ) (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  (q ^ 2 + 1) * t ^ 13 * q ^ (2 * C 0 2 + 6) + (q ^ 2 + 1) * t ^ 11 * q ^ (2 * C 0 3 + 2) +
    (q ^ 2 + 1) * t ^ 11 * q ^ (2 * C 0 4 + 2) + (q ^ 2 + 1) * t ^ 10 * q ^ (2 * C 0 5 + 2) +
    (q ^ 2 + 1) * t ^ 9 * q ^ (2 * C 0 6 - 2) + (q ^ 2 + 1) * t ^ 11 * q ^ (2 * C 1 2 + 2) +
    (q ^ 2 + 1) * t ^ 9 * q ^ (2 * C 1 3 - 2) + (q ^ 2 + 1) * t ^ 9 * q ^ (2 * C 1 4 - 2) +
    (q ^ 2 + 1) * t ^ 8 * q ^ (2 * C 1 5 - 2) + (q ^ 2 + 1) * t ^ 7 * q ^ (2 * C 1 6 - 6)

/-- Coefficient of `a⁸` in `P_Q|_{x²}` for `10_{132}`. -/
noncomputable def pq10132_8 (C : Matrix (Fin 11) (Fin 11) ℤ) (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  (q ^ 2 + 1) * t ^ 10 * q ^ (2 * C 0 7 + 4) + (q ^ 2 + 1) * t ^ 9 * q ^ (2 * C 0 8 + 4) +
    (q ^ 2 + 1) * t ^ 8 * q ^ (2 * C 0 9) + (q ^ 2 + 1) * t ^ 7 * q ^ (2 * C 0 10) +
    (q ^ 2 + 1) * t ^ 8 * q ^ (2 * C 1 7) + (q ^ 2 + 1) * t ^ 7 * q ^ (2 * C 1 8) +
    (q ^ 2 + 1) * t ^ 6 * q ^ (2 * C 1 9 - 4) + (q ^ 2 + 1) * t ^ 5 * q ^ (2 * C 1 10 - 4) +
    (q ^ 2 + 1) * t ^ 10 * q ^ (2 * C 2 3 + 4) + (q ^ 2 + 1) * t ^ 10 * q ^ (2 * C 2 4 + 4) +
    (q ^ 2 + 1) * t ^ 9 * q ^ (2 * C 2 5 + 4) + (q ^ 2 + 1) * t ^ 8 * q ^ (2 * C 2 6) +
    (q ^ 2 + 1) * t ^ 8 * q ^ (2 * C 3 4) + (q ^ 2 + 1) * t ^ 7 * q ^ (2 * C 3 5) +
    (q ^ 2 + 1) * t ^ 6 * q ^ (2 * C 3 6 - 4) + (q ^ 2 + 1) * t ^ 7 * q ^ (2 * C 4 5) +
    (q ^ 2 + 1) * t ^ 6 * q ^ (2 * C 4 6 - 4) + (q ^ 2 + 1) * t ^ 5 * q ^ (2 * C 5 6 - 4) +
    t ^ 12 * q ^ 20 + 2 * t ^ 8 * q ^ 8 + t ^ 6 * q ^ 6 + t ^ 4 / q ^ 4

/-- Coefficient of `a⁶` in `P_Q|_{x²}` for `10_{132}`. -/
noncomputable def pq10132_6 (C : Matrix (Fin 11) (Fin 11) ℤ) (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  (q ^ 2 + 1) * t ^ 9 * q ^ (2 * C 2 7 + 6) + (q ^ 2 + 1) * t ^ 8 * q ^ (2 * C 2 8 + 6) +
    (q ^ 2 + 1) * t ^ 7 * q ^ (2 * C 2 9 + 2) + (q ^ 2 + 1) * t ^ 6 * q ^ (2 * C 2 10 + 2) +
    (q ^ 2 + 1) * t ^ 7 * q ^ (2 * C 3 7 + 2) + (q ^ 2 + 1) * t ^ 6 * q ^ (2 * C 3 8 + 2) +
    (q ^ 2 + 1) * t ^ 5 * q ^ (2 * C 3 9 - 2) + (q ^ 2 + 1) * t ^ 4 * q ^ (2 * C 3 10 - 2) +
    (q ^ 2 + 1) * t ^ 7 * q ^ (2 * C 4 7 + 2) + (q ^ 2 + 1) * t ^ 6 * q ^ (2 * C 4 8 + 2) +
    (q ^ 2 + 1) * t ^ 5 * q ^ (2 * C 4 9 - 2) + (q ^ 2 + 1) * t ^ 4 * q ^ (2 * C 4 10 - 2) +
    (q ^ 2 + 1) * t ^ 6 * q ^ (2 * C 5 7 + 2) + (q ^ 2 + 1) * t ^ 5 * q ^ (2 * C 5 8 + 2) +
    (q ^ 2 + 1) * t ^ 4 * q ^ (2 * C 5 9 - 2) + (q ^ 2 + 1) * t ^ 3 * q ^ (2 * C 5 10 - 2) +
    (q ^ 2 + 1) * t ^ 5 * q ^ (2 * C 6 7 - 2) + (q ^ 2 + 1) * t ^ 4 * q ^ (2 * C 6 8 - 2) +
    (q ^ 2 + 1) * t ^ 3 * q ^ (2 * C 6 9 - 6) + (q ^ 2 + 1) * t ^ 2 * q ^ (2 * C 6 10 - 6)

/-- Coefficient of `a⁴` in `P_Q|_{x²}` for `10_{132}`. -/
noncomputable def pq10132_4 (C : Matrix (Fin 11) (Fin 11) ℤ) (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  (q ^ 2 + 1) * t ^ 5 * q ^ (2 * C 7 8 + 4) + (q ^ 2 + 1) * t ^ 4 * q ^ (2 * C 7 9) +
    (q ^ 2 + 1) * t ^ 3 * q ^ (2 * C 7 10) + (q ^ 2 + 1) * t ^ 3 * q ^ (2 * C 8 9) +
    (q ^ 2 + 1) * t ^ 2 * q ^ (2 * C 8 10) + (q ^ 2 + 1) * t * q ^ (2 * C 9 10 - 4) +
    t ^ 6 * q ^ 10 + t ^ 4 * q ^ 8 + t ^ 2 / q ^ 2 + 1 / q ^ 4

/-- Predicted `x²`-level quiver contribution `P_Q|_{x²}` for `10_{132}` in terms of `0`-indexed
linking numbers `C_{ij}`. -/
noncomputable def pq10132X2 (C : Matrix (Fin 11) (Fin 11) ℤ) (a q t : Kˣ) : K :=
  pq10132_12 C q t * (a : K) ^ 12 + pq10132_10 C q t * (a : K) ^ 10 +
    pq10132_8 C q t * (a : K) ^ 8 + pq10132_6 C q t * (a : K) ^ 6 +
    pq10132_4 C q t * (a : K) ^ 4

private lemma sum_pairs_lt {m : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin m × Fin m → M) :
    ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2), f p =
      ∑ i : Fin m, ∑ j : Fin m, if i < j then f (i, j) else 0 := by
  rw [Finset.sum_filter, ← Fintype.sum_prod_type']

/-- Level-`2` quiver specialization for `10_{132}`: for every symmetric `11 × 11` integer matrix
`C` with diagonal `diag10132` and generic `(q, t)`, the `x²` coefficient of the quiver partition
function times `(q²; q²)_2` equals `pq10132X2 C a q t`. -/
theorem specializedCoeff_10132_level2 {C : Matrix (Fin 11) (Fin 11) ℤ} (hC : C.IsSymm)
    (hdiag : ∀ i : Fin 11, C i i = diag10132 i) {a q t : Kˣ} (hqt : IsQTGeneric q t) :
    (GeneralizedQuiver.ofMatrix C).specializedCoeff cv10132 a q t 2 *
        qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 2 = pq10132X2 C a q t := by
  rw [specializedCoeff_ofMatrix_two hC cv10132 hqt, sum_pairs_lt]
  simp_rw [sum_fin11]; simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [hdiag, cv10132, diag10132]
  simp only [pq10132X2, pq10132_12, pq10132_10, pq10132_8, pq10132_6, pq10132_4,
    zpow_add₀ q.ne_zero, zpow_sub₀ q.ne_zero]
  field_simp [a.ne_zero, q.ne_zero, t.ne_zero]; ring

/-- Coefficient `p_{0}(q, t)` of `a^0` in `P_2` for `10_{132}`. -/
noncomputable def p10132_0 (n : Fin 6 → ℤ) (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  t ^ (2 * n 0-8) / q ^ 6 + t ^ (2 * n 0-8) / q ^ 8 + t ^ (2 * n 1-7) / q ^ 4 +
    t ^ (2 * n 1-7) / q ^ 6 + t ^ (2 * n 2-8) / q ^ 2 + t ^ (2 * n 2-8) + q ^ 2 * t ^ (2 * n 3-7) +
    t ^ (2 * n 3-7) + t ^ (2 * n 4-8) / q ^ 2 + t ^ (2 * n 4-8) / q ^ 4 + t ^ (2 * n 5-7) / q ^ 2 +
    t ^ (2 * n 5-7) / q ^ 4 + q ^ 6 * t ^ 3 + q ^ 4 * t ^ 3 + q ^ 6 * t ^ 2 + q ^ 4 * t ^ 2 +
    q ^ 2 * t ^ 2 + t ^ 2 + 3 * t / q ^ 2 + 3 * t + 2 / q ^ 2 + 1 / q ^ 4 + 1 / q ^ 6 +
    2 / (q ^ 6 * t) + 2 / (q ^ 8 * t) + 1 / (q ^ 6 * t ^ 2) + 1 / (q ^ 8 * t ^ 2) + 2

/-- Coefficient `p_{2}(q, t)` of `a^2` in `P_2` for `10_{132}`. -/
noncomputable def p10132_2 (n : Fin 6 → ℤ) (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  t ^ (2 * n 0-7) / q ^ 6 + 2 * t ^ (2 * n 0-7) / q ^ 8 + t ^ (2 * n 0-7) / q ^ 10 +
    2 * t ^ (2 * n 0-5) / q ^ 2 + t ^ (2 * n 0-5) / q ^ 4 + t ^ (2 * n 0-5) +
    t ^ (2 * n 1-6) / q ^ 4 + 2 * t ^ (2 * n 1-6) / q ^ 6 + t ^ (2 * n 1-6) / q ^ 8 +
    q ^ 2 * t ^ (2 * n 1-4) + t ^ (2 * n 1-4) / q ^ 2 + 2 * t ^ (2 * n 1-4) +
    2 * t ^ (2 * n 2-7) / q ^ 2 + t ^ (2 * n 2-7) / q ^ 4 + t ^ (2 * n 2-7) +
    q ^ 6 * t ^ (2 * n 2-5) + 2 * q ^ 4 * t ^ (2 * n 2-5) + q ^ 2 * t ^ (2 * n 2-5) +
    q ^ 2 * t ^ (2 * n 3-6) + t ^ (2 * n 3-6) / q ^ 2 + 2 * t ^ (2 * n 3-6) +
    q ^ 8 * t ^ (2 * n 3-4) + 2 * q ^ 6 * t ^ (2 * n 3-4) + q ^ 4 * t ^ (2 * n 3-4) +
    t ^ (2 * n 4-7) / q ^ 2 + 2 * t ^ (2 * n 4-7) / q ^ 4 + t ^ (2 * n 4-7) / q ^ 6 +
    q ^ 4 * t ^ (2 * n 4-5) + 2 * q ^ 2 * t ^ (2 * n 4-5) + t ^ (2 * n 4-5) +
    t ^ (2 * n 5-6) / q ^ 2 + 2 * t ^ (2 * n 5-6) / q ^ 4 + t ^ (2 * n 5-6) / q ^ 6 +
    q ^ 4 * t ^ (2 * n 5-4) + 2 * q ^ 2 * t ^ (2 * n 5-4) + t ^ (2 * n 5-4) + q ^ 12 * t ^ 6 +
    2 * q ^ 10 * t ^ 6 + q ^ 8 * t ^ 6 + q ^ 12 * t ^ 5 + 2 * q ^ 10 * t ^ 5 + 3 * q ^ 8 * t ^ 5 +
    3 * q ^ 6 * t ^ 5 + q ^ 4 * t ^ 5 + q ^ 8 * t ^ 4 + 6 * q ^ 6 * t ^ 4 + 9 * q ^ 4 * t ^ 4 +
    4 * q ^ 2 * t ^ 4 + 4 * q ^ 6 * t ^ 3 + 7 * q ^ 4 * t ^ 3 + 8 * q ^ 2 * t ^ 3 +
    2 * t ^ 3 / q ^ 2 + 7 * t ^ 3 + q ^ 4 * t ^ 2 + 2 * q ^ 2 * t ^ 2 + 12 * t ^ 2 / q ^ 2 +
    5 * t ^ 2 / q ^ 4 + 8 * t ^ 2 + 7 * t / q ^ 2 + 5 * t / q ^ 4 + 3 * t / q ^ 6 + t / q ^ 8 +
    4 * t + 1 / q ^ 2 + 1 / q ^ 4 + 2 / q ^ 6 + 4 / q ^ 8 + 2 / q ^ 10 + 1 / (q ^ 6 * t) +
    2 / (q ^ 8 * t) + 1 / (q ^ 10 * t)

/-- Coefficient `p_{4}(q, t)` of `a^4` in `P_2` for `10_{132}`. -/
noncomputable def p10132_4 (n : Fin 6 → ℤ) (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  t ^ (2 * n 0-6) / q ^ 8 + t ^ (2 * n 0-6) / q ^ 10 + 3 * t ^ (2 * n 0-4) / q ^ 2 +
    3 * t ^ (2 * n 0-4) / q ^ 4 + t ^ (2 * n 0-4) / q ^ 6 + t ^ (2 * n 0-4) +
    q ^ 4 * t ^ (2 * n 0-2) + q ^ 2 * t ^ (2 * n 0-2) + t ^ (2 * n 1-5) / q ^ 6 +
    t ^ (2 * n 1-5) / q ^ 8 + q ^ 2 * t ^ (2 * n 1-3) + 3 * t ^ (2 * n 1-3) / q ^ 2 +
    t ^ (2 * n 1-3) / q ^ 4 + 3 * t ^ (2 * n 1-3) + q ^ 6 * t ^ (2 * n 1-1) +
    q ^ 4 * t ^ (2 * n 1-1) + t ^ (2 * n 2-6) / q ^ 2 + t ^ (2 * n 2-6) / q ^ 4 +
    q ^ 6 * t ^ (2 * n 2-4) + 3 * q ^ 4 * t ^ (2 * n 2-4) + 3 * q ^ 2 * t ^ (2 * n 2-4) +
    t ^ (2 * n 2-4) + q ^ 10 * t ^ (2 * n 2-2) + q ^ 8 * t ^ (2 * n 2-2) + t ^ (2 * n 3-5) / q ^ 2 +
    t ^ (2 * n 3-5) + q ^ 8 * t ^ (2 * n 3-3) + 3 * q ^ 6 * t ^ (2 * n 3-3) +
    3 * q ^ 4 * t ^ (2 * n 3-3) + q ^ 2 * t ^ (2 * n 3-3) + q ^ 12 * t ^ (2 * n 3-1) +
    q ^ 10 * t ^ (2 * n 3-1) + t ^ (2 * n 4-6) / q ^ 4 + t ^ (2 * n 4-6) / q ^ 6 +
    q ^ 4 * t ^ (2 * n 4-4) + 3 * q ^ 2 * t ^ (2 * n 4-4) + t ^ (2 * n 4-4) / q ^ 2 +
    3 * t ^ (2 * n 4-4) + q ^ 8 * t ^ (2 * n 4-2) + q ^ 6 * t ^ (2 * n 4-2) +
    t ^ (2 * n 5-5) / q ^ 4 + t ^ (2 * n 5-5) / q ^ 6 + q ^ 4 * t ^ (2 * n 5-3) +
    3 * q ^ 2 * t ^ (2 * n 5-3) + t ^ (2 * n 5-3) / q ^ 2 + 3 * t ^ (2 * n 5-3) +
    q ^ 8 * t ^ (2 * n 5-1) + q ^ 6 * t ^ (2 * n 5-1) + q ^ 16 * t ^ 9 + q ^ 14 * t ^ 9 +
    q ^ 16 * t ^ 8 + 2 * q ^ 14 * t ^ 8 + 3 * q ^ 12 * t ^ 8 + 2 * q ^ 10 * t ^ 8 + q ^ 14 * t ^ 7 +
    4 * q ^ 12 * t ^ 7 + 9 * q ^ 10 * t ^ 7 + 7 * q ^ 8 * t ^ 7 + q ^ 6 * t ^ 7 +
    2 * q ^ 12 * t ^ 6 + 8 * q ^ 10 * t ^ 6 + 12 * q ^ 8 * t ^ 6 + 14 * q ^ 6 * t ^ 6 +
    8 * q ^ 4 * t ^ 6 + q ^ 2 * t ^ 6 + q ^ 10 * t ^ 5 + 6 * q ^ 8 * t ^ 5 + 13 * q ^ 6 * t ^ 5 +
    20 * q ^ 4 * t ^ 5 + 15 * q ^ 2 * t ^ 5 + 3 * t ^ 5 + q ^ 8 * t ^ 4 + 4 * q ^ 6 * t ^ 4 +
    13 * q ^ 4 * t ^ 4 + 17 * q ^ 2 * t ^ 4 + 8 * t ^ 4 / q ^ 2 + t ^ 4 / q ^ 4 + 15 * t ^ 4 +
    3 * q ^ 4 * t ^ 3 + 8 * q ^ 2 * t ^ 3 + 14 * t ^ 3 / q ^ 2 + 11 * t ^ 3 / q ^ 4 +
    2 * t ^ 3 / q ^ 6 + 10 * t ^ 3 + q ^ 4 * t ^ 2 + q ^ 2 * t ^ 2 + 8 * t ^ 2 / q ^ 2 +
    7 * t ^ 2 / q ^ 4 + 4 * t ^ 2 / q ^ 6 + 2 * t ^ 2 / q ^ 8 + 2 * t ^ 2 + t / q ^ 2 +
    3 * t / q ^ 4 + 2 * t / q ^ 6 + 2 * t / q ^ 8 + 2 * t / q ^ 10 + 1 / q ^ 4 + 1 / q ^ 8 +
    1 / q ^ 10

/-- Coefficient `p_{6}(q, t)` of `a^6` in `P_2` for `10_{132}`. -/
noncomputable def p10132_6 (n : Fin 6 → ℤ) (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  t ^ (2 * n 0-3) / q ^ 2 + 2 * t ^ (2 * n 0-3) / q ^ 4 + t ^ (2 * n 0-3) / q ^ 6 +
    q ^ 4 * t ^ (2 * n 0-1) + 2 * q ^ 2 * t ^ (2 * n 0-1) + t ^ (2 * n 0-1) +
    q ^ 6 * t ^ (2 * n 1) + 2 * q ^ 4 * t ^ (2 * n 1) + q ^ 2 * t ^ (2 * n 1) +
    2 * t ^ (2 * n 1-2) / q ^ 2 + t ^ (2 * n 1-2) / q ^ 4 + t ^ (2 * n 1-2) +
    q ^ 4 * t ^ (2 * n 2-3) + 2 * q ^ 2 * t ^ (2 * n 2-3) + t ^ (2 * n 2-3) +
    q ^ 10 * t ^ (2 * n 2-1) + 2 * q ^ 8 * t ^ (2 * n 2-1) + q ^ 6 * t ^ (2 * n 2-1) +
    q ^ 12 * t ^ (2 * n 3) + 2 * q ^ 10 * t ^ (2 * n 3) + q ^ 8 * t ^ (2 * n 3) +
    q ^ 6 * t ^ (2 * n 3-2) + 2 * q ^ 4 * t ^ (2 * n 3-2) + q ^ 2 * t ^ (2 * n 3-2) +
    q ^ 2 * t ^ (2 * n 4-3) + t ^ (2 * n 4-3) / q ^ 2 + 2 * t ^ (2 * n 4-3) +
    q ^ 8 * t ^ (2 * n 4-1) + 2 * q ^ 6 * t ^ (2 * n 4-1) + q ^ 4 * t ^ (2 * n 4-1) +
    q ^ 8 * t ^ (2 * n 5) + 2 * q ^ 6 * t ^ (2 * n 5) + q ^ 4 * t ^ (2 * n 5) +
    q ^ 2 * t ^ (2 * n 5-2) + t ^ (2 * n 5-2) / q ^ 2 + 2 * t ^ (2 * n 5-2) + q ^ 18 * t ^ 11 +
    q ^ 16 * t ^ 11 + q ^ 18 * t ^ 10 + 3 * q ^ 16 * t ^ 10 + 3 * q ^ 14 * t ^ 10 +
    q ^ 12 * t ^ 10 + 3 * q ^ 16 * t ^ 9 + 6 * q ^ 14 * t ^ 9 + 10 * q ^ 12 * t ^ 9 +
    9 * q ^ 10 * t ^ 9 + 2 * q ^ 8 * t ^ 9 + 3 * q ^ 14 * t ^ 8 + 9 * q ^ 12 * t ^ 8 +
    15 * q ^ 10 * t ^ 8 + 14 * q ^ 8 * t ^ 8 + 5 * q ^ 6 * t ^ 8 + q ^ 12 * t ^ 7 +
    9 * q ^ 10 * t ^ 7 + 18 * q ^ 8 * t ^ 7 + 22 * q ^ 6 * t ^ 7 + 17 * q ^ 4 * t ^ 7 +
    5 * q ^ 2 * t ^ 7 + q ^ 10 * t ^ 6 + 9 * q ^ 8 * t ^ 6 + 18 * q ^ 6 * t ^ 6 +
    21 * q ^ 4 * t ^ 6 + 18 * q ^ 2 * t ^ 6 + 7 * t ^ 6 + q ^ 8 * t ^ 5 + 2 * q ^ 6 * t ^ 5 +
    9 * q ^ 4 * t ^ 5 + 15 * q ^ 2 * t ^ 5 + 9 * t ^ 5 / q ^ 2 + 2 * t ^ 5 / q ^ 4 + 14 * t ^ 5 +
    q ^ 4 * t ^ 4 + 7 * q ^ 2 * t ^ 4 + 9 * t ^ 4 / q ^ 2 + 6 * t ^ 4 / q ^ 4 + 2 * t ^ 4 / q ^ 6 +
    11 * t ^ 4 + q ^ 2 * t ^ 3 + 3 * t ^ 3 / q ^ 2 + 4 * t ^ 3 / q ^ 4 + 2 * t ^ 3 / q ^ 6 +
    t ^ 3 / q ^ 8 + t ^ 3 + t ^ 2 / q ^ 4 + 2 * t ^ 2 / q ^ 6 + t ^ 2 / q ^ 8

/-- Coefficient `p_{8}(q, t)` of `a^8` in `P_2` for `10_{132}`. -/
noncomputable def p10132_8 (n : Fin 6 → ℤ) (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  q ^ 2 * t ^ (2 * n 0) + t ^ (2 * n 0) + q ^ 4 * t ^ (2 * n 1+1) + q ^ 2 * t ^ (2 * n 1+1) +
    q ^ 8 * t ^ (2 * n 2) + q ^ 6 * t ^ (2 * n 2) + q ^ 10 * t ^ (2 * n 3+1) +
    q ^ 8 * t ^ (2 * n 3+1) + q ^ 6 * t ^ (2 * n 4) + q ^ 4 * t ^ (2 * n 4) +
    q ^ 6 * t ^ (2 * n 5+1) + q ^ 4 * t ^ (2 * n 5+1) + q ^ 20 * t ^ 12 + 2 * q ^ 18 * t ^ 12 +
    3 * q ^ 16 * t ^ 12 + q ^ 14 * t ^ 12 + 2 * q ^ 18 * t ^ 11 + 4 * q ^ 16 * t ^ 11 +
    4 * q ^ 14 * t ^ 11 + 2 * q ^ 12 * t ^ 11 + 2 * q ^ 16 * t ^ 10 + 7 * q ^ 14 * t ^ 10 +
    12 * q ^ 12 * t ^ 10 + 13 * q ^ 10 * t ^ 10 + 6 * q ^ 8 * t ^ 10 + 2 * q ^ 14 * t ^ 9 +
    9 * q ^ 12 * t ^ 9 + 14 * q ^ 10 * t ^ 9 + 13 * q ^ 8 * t ^ 9 + 6 * q ^ 6 * t ^ 9 +
    3 * q ^ 10 * t ^ 8 + 12 * q ^ 8 * t ^ 8 + 15 * q ^ 6 * t ^ 8 + 14 * q ^ 4 * t ^ 8 +
    6 * q ^ 2 * t ^ 8 + 3 * q ^ 8 * t ^ 7 + 12 * q ^ 6 * t ^ 7 + 14 * q ^ 4 * t ^ 7 +
    9 * q ^ 2 * t ^ 7 + 4 * t ^ 7 + q ^ 6 * t ^ 6 + 2 * q ^ 4 * t ^ 6 + 6 * q ^ 2 * t ^ 6 +
    3 * t ^ 6 / q ^ 2 + t ^ 6 / q ^ 4 + 6 * t ^ 6 + q ^ 2 * t ^ 5 + 4 * t ^ 5 / q ^ 2 +
    t ^ 5 / q ^ 4 + 4 * t ^ 5 + t ^ 4 / q ^ 4

/-- Coefficient `p_{10}(q, t)` of `a^10` in `P_2` for `10_{132}`. -/
noncomputable def p10132_10 (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  t ^ 13 * q ^ 20 + 2 * t ^ 13 * q ^ 18 + t ^ 12 * q ^ 18 + 3 * t ^ 13 * q ^ 16 +
    3 * t ^ 12 * q ^ 16 + 2 * t ^ 13 * q ^ 14 + 3 * t ^ 12 * q ^ 14 + 3 * t ^ 11 * q ^ 14 +
    t ^ 12 * q ^ 12 + 6 * t ^ 11 * q ^ 12 + 3 * t ^ 10 * q ^ 12 + 8 * t ^ 11 * q ^ 10 +
    7 * t ^ 10 * q ^ 10 + 5 * t ^ 11 * q ^ 8 + 6 * t ^ 10 * q ^ 8 + 3 * t ^ 9 * q ^ 8 +
    2 * t ^ 10 * q ^ 6 + 5 * t ^ 9 * q ^ 6 + 2 * t ^ 8 * q ^ 6 + 4 * t ^ 9 * q ^ 4 +
    4 * t ^ 8 * q ^ 4 + 2 * t ^ 9 * q ^ 2 + 2 * t ^ 8 * q ^ 2 + t ^ 7 * q ^ 2 + t ^ 7

/-- Coefficient `p_{12}(q, t)` of `a^12` in `P_2` for `10_{132}`. -/
noncomputable def p10132_12 (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  t ^ 14 * q ^ 18 + t ^ 14 * q ^ 16 + t ^ 13 * q ^ 16 + t ^ 14 * q ^ 14 + t ^ 13 * q ^ 14 +
    t ^ 12 * q ^ 12 + 2 * t ^ 12 * q ^ 10 + t ^ 11 * q ^ 10 + t ^ 12 * q ^ 8 + t ^ 11 * q ^ 8 +
    t ^ 10 * q ^ 6

/-- Second symmetrically colored reduced superpolynomial `P_2(a, q, t)` of `10_{132}`,
parameterized by arbitrary integers `n : Fin 6 → ℤ`. -/
noncomputable def p2_10132 (n : Fin 6 → ℤ) (a q t : Kˣ) : K :=
  p10132_0 n q t + (a : K) ^ 2 * p10132_2 n q t + (a : K) ^ 4 * p10132_4 n q t +
    (a : K) ^ 6 * p10132_6 n q t + (a : K) ^ 8 * p10132_8 n q t +
    (a : K) ^ 10 * p10132_10 q t + (a : K) ^ 12 * p10132_12 q t

private lemma isQTGeneric_two_one_rat :
    IsQTGeneric (Units.mk0 (2 : ℚ) (by norm_num)) (1 : ℚˣ) := by
  rw [isQTGeneric_iff]; refine ⟨(isQGeneric_iff _).mpr fun k hk ↦ ?_, fun k σ hk ↦ ?_⟩
  · simp only [Units.val_mk0]
    have hge : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact ne_of_gt (by linarith [show (2 : ℚ) ^ 2 = 4 by norm_num])
  · simp only [Units.val_one, one_zpow, Units.val_mk0]
    linarith [show (0 : ℚ) < (2 : ℚ) ^ (2 * k) by positivity]

/-- Universal level-`2` obstruction for `10_{132}`: for every integer tuple `n : Fin 6 → ℤ` and
every `11 × 11` integer matrix `C`, there exist generic `(a, q, t)` over `ℚ` at which
`P_2(a, q, t) ≠ P_Q|_{x²}(a, q, t)`. -/
theorem p2_10132_ne_pq10132X2_forall_matrix (n : Fin 6 → ℤ) (C : Matrix (Fin 11) (Fin 11) ℤ) :
    ∃ a q t : ℚˣ, IsQTGeneric q t ∧ p2_10132 n a q t ≠ pq10132X2 C a q t := by
  by_contra h; push Not at h
  let q0 : ℚˣ := Units.mk0 2 (by norm_num)
  let u (m : ℚ) (hm : m ≠ 0) : ℚˣ := Units.mk0 m hm
  have heq (m : ℚ) (hm : m ≠ 0) : p2_10132 n (u m hm) q0 1 = pq10132X2 C (u m hm) q0 1 :=
    h (u m hm) q0 1 isQTGeneric_two_one_rat
  have h1 := heq 1 (by norm_num); have h2 := heq 2 (by norm_num); have h3 := heq 3 (by norm_num)
  have h4 := heq 4 (by norm_num); have h5 := heq 5 (by norm_num); have h6 := heq 6 (by norm_num)
  have h7 := heq 7 (by norm_num)
  let gQ (m : ℚ) (hm : m ≠ 0) : ℚ := pq10132X2 C (u m hm) q0 1
  let gP (m : ℚ) (hm : m ≠ 0) : ℚ := p2_10132 n (u m hm) q0 1
  have hlag_pq : 3003 * gQ 1 (by norm_num) - 2002 * gQ 2 (by norm_num) +
      1001 * gQ 3 (by norm_num) - 364 * gQ 4 (by norm_num) + 91 * gQ 5 (by norm_num) -
      14 * gQ 6 (by norm_num) + 1 * gQ 7 (by norm_num) = 0 := by
    simp only [gQ, pq10132X2, u, Units.val_mk0]; ring
  have hlag_p2 : 3003 * gP 1 (by norm_num) - 2002 * gP 2 (by norm_num) +
      1001 * gP 3 (by norm_num) - 364 * gP 4 (by norm_num) + 91 * gP 5 (by norm_num) -
      14 * gP 6 (by norm_num) + 1 * gP 7 (by norm_num) = 1716 * p10132_0 n q0 1 := by
    simp only [gP, p2_10132, u, Units.val_mk0]; ring
  have hp0_pos : 0 < p10132_0 n q0 1 := by
    simp only [p10132_0, q0, Units.val_mk0, Units.val_one, one_zpow]; norm_num
  simp only [gP, h1, h2, h3, h4, h5, h6, h7] at hlag_p2; rw [hlag_pq] at hlag_p2; linarith

/-- Obstruction on `GeneralizedQuiver.specializedCoeff`: for every `n : Fin 6 → ℤ`, no symmetric
`11 × 11` standard quiver matrix `C` with diagonal `diag10132` matches `p2_10132 n`. -/
theorem no_standard_quiver_10132_level2 (n : Fin 6 → ℤ) {C : Matrix (Fin 11) (Fin 11) ℤ}
    (hC : C.IsSymm) (hdiag : ∀ i : Fin 11, C i i = diag10132 i) :
    ∃ a q t : ℚˣ, IsQTGeneric q t ∧
      (GeneralizedQuiver.ofMatrix C).specializedCoeff cv10132 a q t 2 *
        qPochhammer ((q : ℚ) ^ 2) ((q : ℚ) ^ 2) 2 ≠ p2_10132 n a q t := by
  obtain ⟨a, q, t, hqt, hne⟩ := p2_10132_ne_pq10132X2_forall_matrix n C
  exact ⟨a, q, t, hqt, fun heq ↦
    hne ((specializedCoeff_10132_level2 hC hdiag hqt).symm.trans heq).symm⟩

/-- Explicit symmetric `11 × 11` integer linking matrix `C_{ij}` for `10_{132}` yielding the
`(1 + q² t^{±1})`-factored level-`2` difference. -/
def cMatrix10132 : Matrix (Fin 11) (Fin 11) ℤ :=
  Matrix.of ![![7, 4, 4, 3, 3, 2, 2, 2, 1, 1, 0], ![4, 5, 3, 2, 3, 2, 3, 1, 0, 0, 0],
    ![4, 3, 6, 2, 2, 1, 1, 2, 1, 1, 0], ![3, 2, 2, 4, 1, 0, 1, 1, 0, 0, 0],
    ![3, 3, 2, 1, 4, 0, 1, 1, 1, 0, 0], ![2, 2, 1, 0, 0, 3, 1, 2, 0, 0, -1],
    ![2, 3, 1, 1, 1, 1, 2, 0, 0, 0, 0], ![2, 1, 2, 1, 1, 2, 0, 3, 0, 0, 0],
    ![1, 0, 1, 0, 1, 0, 0, 0, 2, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]]

/-- `cMatrix10132` is symmetric. -/
theorem cMatrix10132_isSymm : cMatrix10132.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The diagonal of `cMatrix10132` matches `diag10132`. -/
theorem cMatrix10132_diag (i : Fin 11) : cMatrix10132 i i = diag10132 i := by fin_cases i <;> rfl

/-- Coefficient `p̃_{0}(q, t)` of `a^0` in `P_2 - P_Q|_{x²}` for `10_{132}`. -/
noncomputable def tildeP10132_0 (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  (q ^ 2 * t + 1) *
      (q ^ 4 * t ^ 2 + 1 / (q ^ 8 * t ^ 2) + 1 / (q ^ 2 * t ^ 8) + 1 / (q ^ 4 * t ^ 8) +
        1 / (q ^ 6 * t ^ 8) + 1 / (q ^ 8 * t ^ 8) + t / q ^ 2 + 1 / (q ^ 6 * t) + 1 / (q ^ 8 * t) +
        2 / q ^ 2 + 1 / t ^ 8 + t) +
    (q ^ 2 / t + 1) * (q ^ 4 * t ^ 3 + 1 / (q ^ 4 * t ^ 7) + 2 * t / q ^ 2 + 1 / (q ^ 8 * t))

/-- Coefficient `p̃_{2}(q, t)` of `a^2` in `P_2 - P_Q|_{x²}` for `10_{132}`. -/
noncomputable def tildeP10132_2 (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  (q ^ 2 * t + 1) *
      (q ^ 10 * t ^ 5 + q ^ 8 * t ^ 5 + 2 * q ^ 6 * t ^ 4 + q ^ 6 / t ^ 5 + 2 * q ^ 4 * t ^ 4 +
        3 * q ^ 4 * t ^ 3 + 2 * q ^ 4 / t ^ 5 + 3 * q ^ 2 * t ^ 3 + 2 * q ^ 2 / t ^ 5 +
        5 * t ^ 2 / q ^ 2 + 2 / (q ^ 2 * t ^ 5) + 1 / (q ^ 4 * t ^ 5) + 2 / (q ^ 2 * t ^ 7) +
        2 / (q ^ 4 * t ^ 7) + 2 / (q ^ 6 * t ^ 7) + 2 / (q ^ 8 * t ^ 7) + 1 / (q ^ 10 * t ^ 7) +
        2 * t / q ^ 2 + 3 * t / q ^ 4 + t / q ^ 6 + 1 / (q ^ 10 * t) + 1 / q ^ 4 + 1 / q ^ 6 +
        2 / q ^ 8 + 4 * t ^ 2 + 2 / t ^ 5 + 1 / t ^ 7) +
    (q ^ 2 / t + 1) *
      (q ^ 10 * t ^ 6 + q ^ 8 * t ^ 6 + q ^ 6 * t ^ 5 + q ^ 4 * t ^ 5 + 4 * q ^ 4 * t ^ 4 +
        4 * q ^ 2 * t ^ 4 + q ^ 2 * t ^ 3 + q ^ 2 / t ^ 4 + 2 * t ^ 3 / q ^ 2 + 4 * t ^ 2 / q ^ 2 +
        4 * t ^ 2 / q ^ 4 + 1 / (q ^ 4 * t ^ 6) + 1 / (q ^ 6 * t ^ 6) + t / q ^ 4 + t / q ^ 8 +
        1 / q ^ 8 + 2 / q ^ 10 + 2 * t ^ 3 + 1 / t ^ 4)

/-- Coefficient `p̃_{4}(q, t)` of `a^4` in `P_2 - P_Q|_{x²}` for `10_{132}`. -/
noncomputable def tildeP10132_4 (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  (q ^ 2 * t + 1) *
      (q ^ 14 * t ^ 8 + q ^ 12 * t ^ 7 + 2 * q ^ 10 * t ^ 7 + 2 * q ^ 10 * t ^ 6 + q ^ 10 / t ^ 2 +
        q ^ 8 * t ^ 7 + 5 * q ^ 8 * t ^ 6 + 3 * q ^ 8 * t ^ 5 + q ^ 8 / t ^ 2 + 4 * q ^ 6 * t ^ 6 +
        5 * q ^ 6 * t ^ 5 + q ^ 6 * t ^ 4 + q ^ 6 / t ^ 2 + q ^ 6 / t ^ 4 + 8 * q ^ 4 * t ^ 5 +
        q ^ 4 * t ^ 3 + q ^ 4 / t ^ 2 + 3 * q ^ 4 / t ^ 4 + q ^ 2 * t ^ 5 + 9 * q ^ 2 * t ^ 4 +
        q ^ 2 / t ^ 2 + 4 * q ^ 2 / t ^ 4 + 8 * t ^ 3 / q ^ 2 + 6 * t ^ 3 / q ^ 4 +
        3 * t ^ 2 / q ^ 2 + 4 * t ^ 2 / q ^ 4 + 2 * t ^ 2 / q ^ 6 + t ^ 2 / q ^ 8 +
        4 / (q ^ 2 * t ^ 4) + 3 / (q ^ 4 * t ^ 4) + 1 / (q ^ 6 * t ^ 4) + 1 / (q ^ 2 * t ^ 6) +
        1 / (q ^ 4 * t ^ 6) + 1 / (q ^ 6 * t ^ 6) + 1 / (q ^ 8 * t ^ 6) + 1 / (q ^ 10 * t ^ 6) +
        t / q ^ 4 + 2 * t / q ^ 6 + t / q ^ 8 + t / q ^ 10 + 1 / q ^ 10 + t ^ 5 + t ^ 4 +
        3 * t ^ 3 + 4 / t ^ 4) +
    (q ^ 2 / t + 1) *
      (q ^ 14 * t ^ 9 + q ^ 12 * t ^ 8 + q ^ 10 * t ^ 8 + 2 * q ^ 10 * t ^ 7 + 2 * q ^ 8 * t ^ 7 +
        q ^ 8 * t ^ 6 + q ^ 6 * t ^ 7 + 2 * q ^ 6 * t ^ 6 + 7 * q ^ 4 * t ^ 6 + 2 * q ^ 4 * t ^ 5 +
        13 * q ^ 2 * t ^ 5 + 2 * q ^ 2 * t ^ 4 + q ^ 2 * t ^ 3 + q ^ 2 / t ^ 3 +
        2 * t ^ 4 / q ^ 2 + t ^ 4 / q ^ 4 + t ^ 3 / q ^ 2 + 3 * t ^ 3 / q ^ 4 + t ^ 3 / q ^ 6 +
        t ^ 2 / q ^ 6 + 1 / (q ^ 2 * t ^ 3) + 1 / (q ^ 6 * t ^ 5) + q ^ 6 / t + t / q ^ 10 +
        2 * t ^ 5 + 5 * t ^ 4 + 2 / t ^ 3)

/-- Coefficient `p̃_{6}(q, t)` of `a^6` in `P_2 - P_Q|_{x²}` for `10_{132}`. -/
noncomputable def tildeP10132_6 (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  (q ^ 2 * t + 1) *
      (q ^ 16 * t ^ 10 + q ^ 16 * t ^ 9 + q ^ 14 * t ^ 10 + 2 * q ^ 14 * t ^ 9 + q ^ 14 * t ^ 8 +
        q ^ 12 * t ^ 9 + 3 * q ^ 12 * t ^ 8 + q ^ 12 * t ^ 7 + 7 * q ^ 10 * t ^ 8 +
        4 * q ^ 10 * t ^ 7 + 6 * q ^ 8 * t ^ 8 + 6 * q ^ 8 * t ^ 7 + 4 * q ^ 8 * t ^ 6 +
        q ^ 6 * t ^ 8 + 6 * q ^ 6 * t ^ 7 + 8 * q ^ 6 * t ^ 6 + 2 * q ^ 6 * t ^ 5 + q ^ 4 * t ^ 7 +
        11 * q ^ 4 * t ^ 6 + 4 * q ^ 4 * t ^ 5 + q ^ 4 / t ^ 3 + 10 * q ^ 2 * t ^ 6 +
        5 * q ^ 2 * t ^ 5 + 3 * q ^ 2 * t ^ 4 + 2 * q ^ 2 / t ^ 3 + 3 * t ^ 4 / q ^ 2 +
        5 * t ^ 4 / q ^ 4 + t ^ 3 / q ^ 2 + t ^ 2 / q ^ 8 + 2 / (q ^ 2 * t ^ 3) +
        2 / (q ^ 4 * t ^ 3) + 1 / (q ^ 6 * t ^ 3) + q ^ 10 / t + 2 * q ^ 8 / t + 2 * q ^ 6 / t +
        2 * q ^ 4 / t + 2 * q ^ 2 / t + 3 * t ^ 6 + 5 * t ^ 5 + 4 * t ^ 4 + t ^ 3 + 2 / t ^ 3 +
        1 / t) +
    (q ^ 2 / t + 1) *
      (q ^ 14 * t ^ 10 + q ^ 12 * t ^ 10 + q ^ 12 * t ^ 9 + 2 * q ^ 10 * t ^ 9 + q ^ 8 * t ^ 9 +
        q ^ 8 * t ^ 8 + q ^ 8 * t ^ 7 + 3 * q ^ 6 * t ^ 8 + 2 * q ^ 6 * t ^ 7 + q ^ 6 * t ^ 6 +
        3 * q ^ 4 * t ^ 7 + 2 * q ^ 2 * t ^ 7 + q ^ 2 * t ^ 6 + q ^ 2 * t ^ 5 + t ^ 5 / q ^ 2 +
        2 * t ^ 5 / q ^ 4 + t ^ 4 / q ^ 4 + 2 * t ^ 4 / q ^ 6 + t ^ 3 / q ^ 8 +
        1 / (q ^ 2 * t ^ 2) + q ^ 6 + q ^ 4 + 4 * t ^ 6 + 3 * t ^ 5 + t ^ 4 + 1 / t ^ 2)

/-- Coefficient `p̃_{8}(q, t)` of `a^8` in `P_2 - P_Q|_{x²}` for `10_{132}`. -/
noncomputable def tildeP10132_8 (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  (q ^ 2 * t + 1) * (2 * q ^ 16 * t ^ 11 + q ^ 14 * t ^ 11 + q ^ 14 * t ^ 10 + q ^ 12 * t ^ 10 +
        4 * q ^ 12 * t ^ 9 + 9 * q ^ 10 * t ^ 9 + 5 * q ^ 8 * t ^ 9 + 2 * q ^ 8 * t ^ 8 +
        3 * q ^ 6 * t ^ 8 + 4 * q ^ 6 * t ^ 7 + 9 * q ^ 4 * t ^ 7 + 2 * q ^ 2 * t ^ 7 +
        3 * q ^ 2 * t ^ 6 + 2 * t ^ 5 / q ^ 2 + q ^ 8 + q ^ 6 + q ^ 4 + q ^ 2 + t ^ 6 + 3 * t ^ 5 +
        1) +
    (q ^ 2 / t + 1) *
      (2 * q ^ 16 * t ^ 12 + q ^ 14 * t ^ 12 + 2 * q ^ 14 * t ^ 11 + 2 * q ^ 12 * t ^ 11 +
        2 * q ^ 12 * t ^ 10 + 5 * q ^ 10 * t ^ 10 + 3 * q ^ 8 * t ^ 10 + 3 * q ^ 8 * t ^ 9 +
        4 * q ^ 6 * t ^ 9 + 3 * q ^ 6 * t ^ 8 + 8 * q ^ 4 * t ^ 8 + 2 * q ^ 2 * t ^ 8 +
        2 * q ^ 2 * t ^ 7 + q ^ 4 * t + t ^ 6)

/-- Coefficient `p̃_{10}(q, t)` of `a^10` in `P_2 - P_Q|_{x²}` for `10_{132}`. -/
noncomputable def tildeP10132_10 (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  (q ^ 2 * t + 1) *
      (q ^ 18 * t ^ 12 + 2 * q ^ 16 * t ^ 12 + 2 * q ^ 14 * t ^ 12 + q ^ 12 * t ^ 11 +
        2 * q ^ 12 * t ^ 10 + 5 * q ^ 10 * t ^ 10 + 4 * q ^ 8 * t ^ 10 + q ^ 6 * t ^ 9 +
        2 * q ^ 6 * t ^ 8 + 3 * q ^ 4 * t ^ 8 + q ^ 2 * t ^ 8) +
    (q ^ 2 / t + 1) *
      (q ^ 14 * t ^ 13 + q ^ 12 * t ^ 12 + q ^ 10 * t ^ 11 + 2 * q ^ 8 * t ^ 11 + q ^ 6 * t ^ 10)

/-- Coefficient `p̃_{12}(q, t)` of `a^12` in `P_2 - P_Q|_{x²}` for `10_{132}`. -/
noncomputable def tildeP10132_12 (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  (q ^ 2 * t + 1) * (q ^ 14 * t ^ 13 + q ^ 10 * t ^ 11 + q ^ 8 * t ^ 11) +
    (q ^ 2 / t + 1) * (q ^ 14 * t ^ 14)

private lemma diff_10132_0 (q t : Kˣ) : p10132_0 0 q t - 0 = tildeP10132_0 q t := by
  (conv_lhs => dsimp [p10132_0]; norm_num); dsimp [tildeP10132_0]
  field_simp [q.ne_zero, t.ne_zero]; ring
private lemma diff_10132_2 (q t : Kˣ) : p10132_2 0 q t - 0 = tildeP10132_2 q t := by
  (conv_lhs => dsimp [p10132_2]; norm_num); dsimp [tildeP10132_2]
  field_simp [q.ne_zero, t.ne_zero]; ring
private lemma diff_10132_4 (q t : Kˣ) :
    p10132_4 0 q t - pq10132_4 cMatrix10132 q t = tildeP10132_4 q t := by
  (conv_lhs => dsimp [p10132_4, pq10132_4, cMatrix10132, Matrix.cons_val]; norm_num
               field_simp [q.ne_zero, t.ne_zero])
  (conv_rhs => dsimp [tildeP10132_4]; field_simp [q.ne_zero, t.ne_zero])
  rw [div_eq_div_iff (by simp [q.ne_zero, t.ne_zero]) (by simp [q.ne_zero, t.ne_zero])]; ring
private lemma diff_10132_6 (q t : Kˣ) :
    p10132_6 0 q t - pq10132_6 cMatrix10132 q t = tildeP10132_6 q t := by
  (conv_lhs => dsimp [p10132_6, pq10132_6, cMatrix10132, Matrix.cons_val]; norm_num
               field_simp [q.ne_zero, t.ne_zero])
  (conv_rhs => dsimp [tildeP10132_6]; field_simp [q.ne_zero, t.ne_zero])
  rw [div_eq_div_iff (by simp [q.ne_zero, t.ne_zero]) (by simp [q.ne_zero, t.ne_zero])]; ring
private lemma diff_10132_8 (q t : Kˣ) :
    p10132_8 0 q t - pq10132_8 cMatrix10132 q t = tildeP10132_8 q t := by
  (conv_lhs => dsimp [p10132_8, pq10132_8, cMatrix10132, Matrix.cons_val]; norm_num)
  dsimp [tildeP10132_8]; field_simp [q.ne_zero, t.ne_zero]; ring
private lemma diff_10132_10 (q t : Kˣ) :
    p10132_10 q t - pq10132_10 cMatrix10132 q t = tildeP10132_10 q t := by
  (conv_lhs => dsimp [p10132_10, pq10132_10, cMatrix10132, Matrix.cons_val]; norm_num)
  dsimp [tildeP10132_10]; field_simp [q.ne_zero, t.ne_zero]; ring
private lemma diff_10132_12 (q t : Kˣ) :
    p10132_12 q t - pq10132_12 cMatrix10132 q t = tildeP10132_12 q t := by
  (conv_lhs => dsimp [p10132_12, pq10132_12, cMatrix10132]; norm_num)
  dsimp [tildeP10132_12]; field_simp [q.ne_zero, t.ne_zero]; ring

/-- Exact level-`2` difference identity for `10_{132}` at `n = 0`: `P_2 - P_Q|_{x²}` on
`cMatrix10132` decomposes into `∑_{k = 0}^6 a^{2k} p̃_{2k}(q, t)` with `(1 + q² t^{±1})` factors at
every `a`-degree. -/
theorem p2_10132_sub_pq10132X2_cMatrix10132 (a q t : Kˣ) :
    p2_10132 0 a q t - pq10132X2 cMatrix10132 a q t =
      tildeP10132_0 q t + (a : K) ^ 2 * tildeP10132_2 q t + (a : K) ^ 4 * tildeP10132_4 q t +
        (a : K) ^ 6 * tildeP10132_6 q t + (a : K) ^ 8 * tildeP10132_8 q t +
        (a : K) ^ 10 * tildeP10132_10 q t + (a : K) ^ 12 * tildeP10132_12 q t := by
  rw [p2_10132, pq10132X2, ← diff_10132_0 q t, ← diff_10132_2 q t, ← diff_10132_4 q t,
    ← diff_10132_6 q t, ← diff_10132_8 q t, ← diff_10132_10 q t, ← diff_10132_12 q t]
  ring

/-- Generator-count table at `q = 1, t = 1` for `P_2` (independent of `n : Fin 6 → ℤ`),
`P_Q|_{x²}` (independent of `C`), and `p̃_{2k}` for `10_{132}`
(`[36, 172, 352, 384, 237, 80, 12]`, `[0, 0, 16, 40, 41, 20, 4]`, and
`2 * [18, 86, 168, 172, 98, 30, 4]`). -/
theorem generator_counts_10132 (n : Fin 6 → ℤ) (C : Matrix (Fin 11) (Fin 11) ℤ) (a : Kˣ) :
    p2_10132 n a 1 1 =
        36 + 172 * (a : K) ^ 2 + 352 * (a : K) ^ 4 + 384 * (a : K) ^ 6 +
          237 * (a : K) ^ 8 + 80 * (a : K) ^ 10 + 12 * (a : K) ^ 12 ∧
      pq10132X2 C a 1 1 =
        16 * (a : K) ^ 4 + 40 * (a : K) ^ 6 + 41 * (a : K) ^ 8 +
          20 * (a : K) ^ 10 + 4 * (a : K) ^ 12 ∧
      (tildeP10132_0 (1 : Kˣ) 1, tildeP10132_2 (1 : Kˣ) 1, tildeP10132_4 (1 : Kˣ) 1,
          tildeP10132_6 (1 : Kˣ) 1, tildeP10132_8 (1 : Kˣ) 1, tildeP10132_10 (1 : Kˣ) 1,
          tildeP10132_12 (1 : Kˣ) 1) =
        ((36 : K), (172 : K), (336 : K), (344 : K), (196 : K), (60 : K), (8 : K)) := by
  refine ⟨by simp only [p2_10132, p10132_0, p10132_2, p10132_4, p10132_6, p10132_8, p10132_10,
      p10132_12, Units.val_one, one_zpow]; norm_num; ring,
    by simp only [pq10132X2, pq10132_12, pq10132_10, pq10132_8, pq10132_6, pq10132_4,
      Units.val_one, one_zpow]; norm_num; ring,
    by simp only [tildeP10132_0, tildeP10132_2, tildeP10132_4, tildeP10132_6, tildeP10132_8,
      tildeP10132_10, tildeP10132_12, Units.val_one]; norm_num⟩

/-- Joint non-vacuity witness on `ℚ`: verifies `IsQTGeneric 2 1` and both level-`1` and level-`2`
quiver specializations on `cMatrix10132` at `a = 3, q = 2, t = 1`. -/
theorem knot10132_joint_rat_witness :
    let q : ℚˣ := Units.mk0 2 (by norm_num)
    let a : ℚˣ := Units.mk0 3 (by norm_num)
    IsQTGeneric q 1 ∧
      (GeneralizedQuiver.ofMatrix cMatrix10132).specializedCoeff cv10132 a q 1 1 *
        qPochhammer ((q : ℚ) ^ 2) ((q : ℚ) ^ 2) 1 = p1_10132 a q 1 ∧
      (GeneralizedQuiver.ofMatrix cMatrix10132).specializedCoeff cv10132 a q 1 2 *
        qPochhammer ((q : ℚ) ^ 2) ((q : ℚ) ^ 2) 2 = pq10132X2 cMatrix10132 a q 1 := by
  intro q a; have hqt : IsQTGeneric q 1 := isQTGeneric_two_one_rat
  exact ⟨hqt, specializedCoeff_10132_level1 cMatrix10132_diag hqt,
    specializedCoeff_10132_level2 cMatrix10132_isSymm cMatrix10132_diag hqt⟩

end Knot10132

end Papers.arxiv_2108_12645
