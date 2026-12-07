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
public import Papers.arxiv_2108_12645.OrbifoldAndUnlinking
public import PaperLib.KnotTheory.Braid.HomflySkein

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Geometries and Knot Examples: Trefoil, `ℝℙ¹ ⊂ ℝℙ³`, and `9_{42}`

Formalizes the concrete geometric and knot-homology examples from Section 5.1.1 and Sections
6.1–6.2 of `arXiv:2108.12645v2`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_12645.trefoilChangeOfVars`, `specializedCoeff_trefoil_level1`,
  `trefoil_quiver_unrefined_eq_reducedHomfly`: trefoil `3_1` quiver/prequiver change of variables
  and exact bridge to `TauCeti.MarkovBraid.reducedHomfly` on `twoStrand (-3)`.
- `Papers.arxiv_2108_12645.rp1AugCurve`, `unknotMirrorCurve`, `rp1AugCurve_double_cover`,
  `rp1AugCurve_orbifold_limit`: augmentation curve of `ℝℙ¹ ⊂ ℝℙ³`, its horizontal/vertical
  asymptotic legs, double cover of the unknot mirror curve, and `ℂ × (ℂ² / (ℤ/2ℤ))` orbifold limit.
- `Papers.arxiv_2108_12645.p1_942`, `cv942`, `pq942X2`, `p2_942`, `cMatrix942`,
  `p2_942_ne_pq942X2_forall_matrix`, `p2_942_sub_pq942X2_cMatrix942`: level-1 and level-2
  knots-quivers analysis for `9_{42}`, universal `a⁻⁶` obstruction against any `9 × 9` standard
  quiver matrix, exact `(1 + q² t^{±1})`-factored level-2 difference on `cMatrix942`, generator
  counts, and the `μ = 2, d = 1` refined factor identity.

## Source correspondence

Formalizes Section 5.1.1 (`eq:3_1 quiver`, `eq:3_1 prequiver`, lines 1872–1907), Section 6.1
(`sec:orbifold example`, `eq:conifold-orbifold`, lines 2246–2269), and Section 6.2 (`eq:942-P1`,
`eq:once-around-disks-942`, `eq:942-P2`, `eq:942-level-2-difference`, lines 2270–2448) of
`arXiv:2108.12645v2`.

## Formalization Notes notes

- In Section 6.1 (lines 2255–2256), for `1 - y + a² x² y - x² + γ = 0`, setting `x = 0` gives
  `y = 1 + γ` (prose writes `y → γ`) and the `y → ∞` vertical asymptotes satisfy `a² x² = 1`, i.e.
  `x = ± a⁻¹` as stated at `γ = 0` on line 2259 (line 2256 writes `x → ± a⁻²`); at `a = 0, γ = 0`
  the curve directly becomes `1 - y - x² = 0` without inverting `y`.
-/

public section

namespace Papers.arxiv_2108_12645

open QAnalogue

variable {K : Type*} [Field K]

/-! ### Private level-1 and level-2 specialization helpers for standard quivers -/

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

/-! ### Section 5.1.1: Trefoil `3_1` Quiver, Prequiver, and HOMFLY-PT Bridge -/

section TrefoilHomfly

/-- Prequiver change-of-variables data `(ǎ_i, q̌_i)` for the trefoil:
`x̌_0 = x a² q⁻²`, `x̌_1 = x a² (-t)²`. -/
def trefoilPrequiverChangeOfVars : KnotChangeOfVars 2 := ⟨![2, 2], ![-2, 2]⟩
lemma trefoilPrequiverChangeOfVars_def :
    trefoilPrequiverChangeOfVars = ⟨![2, 2], ![-2, 2]⟩ := by rfl

/-- Quiver change-of-variables data `(a_i, q_i)` for the `3`-node trefoil quiver:
`x_0 = x a² q⁻²`, `x_1 = x a² (-t)²`, `x_2 = x a⁴ q⁻³ (-t)³`. -/
def trefoilChangeOfVars : KnotChangeOfVars 3 := ⟨![2, 2, 4], ![-2, 2, 0]⟩
lemma trefoilChangeOfVars_def : trefoilChangeOfVars = ⟨![2, 2, 4], ![-2, 2, 0]⟩ := by rfl

/-- Expanding `trefoilPrequiverChangeOfVars` via `prequiverChangeOfVars` recovers
`trefoilChangeOfVars` identically. -/
theorem prequiverChangeOfVars_trefoil :
    prequiverChangeOfVars trefoilPrequiverChangeOfVars = trefoilChangeOfVars := by
  have hp := prequiverChangeOfVars_pair trefoilPrequiverChangeOfVars 0
  have h1 : pairFirst (0 : Fin 1) = 1 := Fin.ext (by simp)
  have h2 : pairSecond (0 : Fin 1) = 2 := Fin.ext (by simp)
  rw [h1, h2] at hp
  ext u <;> fin_cases u
  · simp [trefoilPrequiverChangeOfVars_def, trefoilChangeOfVars_def]
  · simpa [trefoilPrequiverChangeOfVars_def, trefoilChangeOfVars_def] using hp.1
  · simpa [trefoilPrequiverChangeOfVars_def, trefoilChangeOfVars_def] using hp.2.2.1
  · simp [trefoilPrequiverChangeOfVars_def, trefoilChangeOfVars_def]
  · simpa [trefoilPrequiverChangeOfVars_def, trefoilChangeOfVars_def] using hp.2.1
  · simpa [trefoilPrequiverChangeOfVars_def, trefoilChangeOfVars_def] using hp.2.2.2

/-- Exact `q`-shift exponents `q_i - C_{ii} = ![-2, 0, -3]` for the trefoil quiver. -/
theorem trefoilChangeOfVars_qShift (i : Fin 3) :
    trefoilChangeOfVars.qDeg i - trefoilQuiverMatrix i i = (![-2, 0, -3] : Fin 3 → ℤ) i := by
  rw [trefoilChangeOfVars_def, trefoilQuiverMatrix_def]; fin_cases i <;> simp

/-- Level-`1` (`r = 1`) specialized partition function of the `3`-node trefoil quiver reproduces
the reduced trefoil superpolynomial `a² q⁻² + a² q² t² + a⁴ t³`. -/
theorem specializedCoeff_trefoil_level1 {a q t : Kˣ} (hqt : IsQTGeneric q t) :
    (GeneralizedQuiver.ofMatrix trefoilQuiverMatrix).specializedCoeff
        trefoilChangeOfVars a q t 1 * qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 1 =
      (a : K) ^ 2 * ((q⁻¹ : Kˣ) : K) ^ 2 + (a : K) ^ 2 * (q : K) ^ 2 * (t : K) ^ 2 +
        (a : K) ^ 4 * (t : K) ^ 3 := by
  rw [specializedCoeff_ofMatrix_one trefoilQuiverMatrix trefoilChangeOfVars hqt,
    Fin.sum_univ_three]
  simp only [trefoilChangeOfVars_def, trefoilQuiverMatrix_def, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hqi : (q : K) ^ (-2 : ℤ) = ((q⁻¹ : Kˣ) : K) ^ 2 := by
    rw [zpow_neg, zpow_ofNat, Units.val_inv_eq_inv_val, inv_pow]
  rw [hqi]; norm_num

/-- Unrefined (`t = -1`) specialization of the trefoil quiver at `r = 1` yields
`a² q⁻² + a² q² - a⁴` for every generic `q : Kˣ`. -/
theorem specializedCoeff_trefoil_level1_neg_one {a q : Kˣ} (hq : IsQGeneric q) :
    (GeneralizedQuiver.ofMatrix trefoilQuiverMatrix).specializedCoeff
        trefoilChangeOfVars a q (-1) 1 * qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 1 =
      (a : K) ^ 2 * ((q⁻¹ : Kˣ) : K) ^ 2 + (a : K) ^ 2 * (q : K) ^ 2 - (a : K) ^ 4 := by
  rw [specializedCoeff_trefoil_level1 hq.isQTGeneric_neg_one, Units.val_neg, Units.val_one]; ring

/-- Evaluating the canonical reduced HOMFLY polynomial `MarkovBraid.reducedHomfly` of the trefoil
braid `twoStrand (-3)` at `z = u = q - q⁻¹` and `a` gives `a² q⁻² + a² q² - a⁴`. -/
theorem eval₂_reducedHomfly_twoStrand_neg_three (a q u : Kˣ)
    (hu : (u : K) = (q : K) - ((q⁻¹ : Kˣ) : K)) :
    LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id K) u) a
        ((TauCeti.MarkovBraid.twoStrand (-3)).reducedHomfly K) =
      (a : K) ^ 2 * ((q⁻¹ : Kˣ) : K) ^ 2 + (a : K) ^ 2 * (q : K) ^ 2 - (a : K) ^ 4 := by
  rw [PaperLib.MarkovBraid.reducedHomfly_twoStrand_neg_three K]
  simp only [map_sub, map_add, map_mul, map_ofNat, LaurentPolynomial.eval₂_T,
    LaurentPolynomial.eval₂_C, zpow_ofNat, Units.val_pow_eq_pow_val, hu]
  linear_combination (-(2 * (a : K) ^ 2)) * q.mul_inv

/-- Bridge between the generalized quiver partition function and `TauCeti.MarkovBraid.reducedHomfly`
on the trefoil `twoStrand (-3)`: the unrefined (`t = -1`) `x¹` quiver coefficient times `(q²; q²)_1`
equals the evaluated reduced HOMFLY polynomial. -/
theorem trefoil_quiver_unrefined_eq_reducedHomfly {a q u : Kˣ} (hq : IsQGeneric q)
    (hu : (u : K) = (q : K) - ((q⁻¹ : Kˣ) : K)) :
    (GeneralizedQuiver.ofMatrix trefoilQuiverMatrix).specializedCoeff
        trefoilChangeOfVars a q (-1) 1 * qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 1 =
      LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id K) u) a
        ((TauCeti.MarkovBraid.twoStrand (-3)).reducedHomfly K) := by
  rw [specializedCoeff_trefoil_level1_neg_one hq,
    eval₂_reducedHomfly_twoStrand_neg_three a q u hu]

end TrefoilHomfly

/-! ### The Line `ℝℙ¹ ⊂ ℝℙ³` Augmentation Curve -/

section RealProjectiveLine

/-- Augmentation polynomial `1 - y + a² x² y - x² + γ` of the knot contact homology of
`ℝℙ¹ ⊂ ℝℙ³`. -/
def rp1AugCurve {R : Type*} [CommRing R] (a x y γ : R) : R :=
  1 - y + a ^ 2 * x ^ 2 * y - x ^ 2 + γ
lemma rp1AugCurve_def {R : Type*} [CommRing R] (a x y γ : R) :
    rp1AugCurve a x y γ = 1 - y + a ^ 2 * x ^ 2 * y - x ^ 2 + γ := by rfl

/-- Unknot mirror curve polynomial `1 - Y - X + A X Y`. -/
def unknotMirrorCurve {R : Type*} [CommRing R] (A X Y : R) : R := 1 - Y - X + A * X * Y
lemma unknotMirrorCurve_def {R : Type*} [CommRing R] (A X Y : R) :
    unknotMirrorCurve A X Y = 1 - Y - X + A * X * Y := by rfl

/-- Deck symmetry `x ↦ -x` of `rp1AugCurve`, reflecting twice-around longitude wrapping. -/
@[simp] theorem rp1AugCurve_neg_x {R : Type*} [CommRing R] (a x y γ : R) :
    rp1AugCurve a (-x) y γ = rp1AugCurve a x y γ := by rw [rp1AugCurve_def, rp1AugCurve_def]; ring

/-- Horizontal asymptotic leg at `x = 0`: `rp1AugCurve a 0 y γ = 0 ↔ y = 1 + γ` (and `y = 1` at
`γ = 0`). -/
theorem rp1AugCurve_x_zero {R : Type*} [CommRing R] (a y γ : R) :
    (rp1AugCurve a 0 y γ = 0 ↔ y = 1 + γ) ∧ (rp1AugCurve a 0 y 0 = 0 ↔ y = 1) := by
  simp only [rp1AugCurve_def]
  exact ⟨⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩,
    ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩⟩

/-- Horizontal asymptotic leg as `x → ∞`: grouping in `x²` gives leading coefficient `a² y - 1`,
which vanishes iff `a² y = 1` (`y = a⁻²` over a field). -/
theorem rp1AugCurve_asymptotic_x_inf {R : Type*} [CommRing R] (a x y γ : R) :
    rp1AugCurve a x y γ = (a ^ 2 * y - 1) * x ^ 2 + (1 - y + γ) ∧
      (a ^ 2 * y - 1 = 0 ↔ a ^ 2 * y = 1) :=
  ⟨by rw [rp1AugCurve_def]; ring,
    ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩⟩

/-- Over a field `K`, the `x → ∞` horizontal leg for `a : Kˣ` sits at `y = a⁻²`. -/
theorem rp1AugCurve_x_inf_field (a : Kˣ) (y : K) :
    (a : K) ^ 2 * y - 1 = 0 ↔ y = ((a⁻¹ : Kˣ) : K) ^ 2 := by
  constructor
  · intro h
    apply mul_left_cancel₀ (pow_ne_zero 2 a.ne_zero)
    rw [show (a : K) ^ 2 * y = 1 by linear_combination h, ← mul_pow, a.mul_inv, one_pow]
  · rintro rfl; rw [← mul_pow, a.mul_inv, one_pow, sub_self]

/-- Vertical asymptotic legs at `y = 0`: `rp1AugCurve a x 0 γ = 0 ↔ x² = 1 + γ`. -/
theorem rp1AugCurve_y_zero {R : Type*} [CommRing R] (a x γ : R) :
    rp1AugCurve a x 0 γ = 0 ↔ x ^ 2 = 1 + γ := by
  rw [rp1AugCurve_def]; exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

/-- Over an integral domain, the `y = 0` vertical legs at `γ = 0` sit at `x = ±1`. -/
theorem rp1AugCurve_y_zero_gamma_zero {R : Type*} [CommRing R] [IsDomain R] (a x : R) :
    rp1AugCurve a x 0 0 = 0 ↔ x = 1 ∨ x = -1 := by rw [rp1AugCurve_y_zero, add_zero, sq_eq_one_iff]

/-- Vertical asymptotic legs as `y → ∞`: grouping in `y` gives leading coefficient `a² x² - 1`,
which over a domain vanishes iff `a x = ±1` (`x = ± a⁻¹`). -/
theorem rp1AugCurve_asymptotic_y_inf {R : Type*} [CommRing R] [IsDomain R] (a x y γ : R) :
    rp1AugCurve a x y γ = (a ^ 2 * x ^ 2 - 1) * y + (1 - x ^ 2 + γ) ∧
      (a ^ 2 * x ^ 2 - 1 = 0 ↔ a * x = 1 ∨ a * x = -1) :=
  ⟨by rw [rp1AugCurve_def]; ring, by rw [← mul_pow, sub_eq_zero, sq_eq_one_iff]⟩

/-- Over a field `K`, the `y → ∞` vertical legs for `a : Kˣ` sit at `x = ± a⁻¹`. -/
theorem rp1AugCurve_y_inf_field (a : Kˣ) (x : K) :
    (a : K) ^ 2 * x ^ 2 - 1 = 0 ↔ x = ((a⁻¹ : Kˣ) : K) ∨ x = -((a⁻¹ : Kˣ) : K) := by
  rw [(rp1AugCurve_asymptotic_y_inf (a : K) x 0 0).2]
  exact ⟨fun h ↦ h.imp (fun h1 ↦ mul_left_cancel₀ a.ne_zero (by rw [h1, a.mul_inv]))
      (fun h1 ↦ mul_left_cancel₀ a.ne_zero (by rw [h1, mul_neg, a.mul_inv])),
    fun h ↦ h.imp (fun hx ↦ by rw [hx]; exact a.mul_inv) (fun hx ↦ by rw [hx, mul_neg, a.mul_inv])⟩

/-- At `γ = 0`, `rp1AugCurve` is the double cover `X = x²` (with `A = a²`) of the unknot mirror
curve. -/
theorem rp1AugCurve_double_cover {R : Type*} [CommRing R] (a x y : R) :
    rp1AugCurve a x y 0 = unknotMirrorCurve (a ^ 2) (x ^ 2) y := by
  rw [rp1AugCurve_def, unknotMirrorCurve_def]; ring

/-- In the orbifold limit `a = 0, γ = 0`, `rp1AugCurve 0 x y 0 = 1 - y - x²`, matching the
`ℂ × (ℂ² / (ℤ/2ℤ))` classical mirror curve `y = (1 - x)(1 + x) = 1 - x²`. -/
theorem rp1AugCurve_orbifold_limit {R : Type*} [CommRing R] (x y : R) :
    rp1AugCurve 0 x y 0 = 1 - y - x ^ 2 ∧
      (rp1AugCurve 0 x y 0 = 0 ↔ y = (1 - x) * (1 - (-1 : R) * x)) := by
  have h1 : rp1AugCurve 0 x y 0 = 1 - y - x ^ 2 := by rw [rp1AugCurve_def]; ring
  rw [h1, (orbifold_mirror_curve_two_classical x y (-1 : R)).2]
  exact ⟨rfl, ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩⟩

end RealProjectiveLine

/-! ### The Knot `9_{42}` -/

section Knot942

/-- Fundamental (`r = 1`) reduced superpolynomial `P_1(a, q, t)` of the knot `9_{42}`. -/
noncomputable def p1_942 (a q t : Kˣ) : K :=
  let a : K := a; let q : K := q; let t : K := t
  a ^ (-2 : ℤ) * (1 / (q ^ 2 * t ^ 2) + q ^ 2) + (q ^ 4 * t ^ 3 + 1 / (q ^ 4 * t) + 2 * t + 1) +
    a ^ 2 * (q ^ 2 * t ^ 4 + t ^ 2 / q ^ 2)

/-- Homological `t`-degrees `t_i = C_{ii}` for the `9` basic once-around generators of `9_{42}`. -/
def diag942 : Fin 9 → ℤ := ![4, 2, 3, 1, 1, 0, -1, 0, -2]
lemma diag942_def : diag942 = ![4, 2, 3, 1, 1, 0, -1, 0, -2] := by rfl

/-- Change-of-variables data `(a_i, q_i)` for the `9` once-around homology generators of `9_{42}`,
where `q_i = (q_i - C_{ii}) + C_{ii}`. -/
def cv942 : KnotChangeOfVars 9 := ⟨![2, 2, 0, 0, 0, 0, 0, -2, -2], ![2, -2, 4, 0, 0, 0, -4, 2, -2]⟩
lemma cv942_def :
    cv942 = ⟨![2, 2, 0, 0, 0, 0, 0, -2, -2], ![2, -2, 4, 0, 0, 0, -4, 2, -2]⟩ := by rfl

/-- Verification that `cv942.qDeg i - diag942 i` matches the `q_i - C_{ii}` shift data of
`9_{42}`. -/
theorem cv942_sub_diag942 (i : Fin 9) :
    cv942.qDeg i - diag942 i = (![-2, -4, 1, -1, -1, 0, -3, 2, 0] : Fin 9 → ℤ) i := by
  fin_cases i <;> rfl

private lemma sum_fin9 {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  iterate 8 rw [Fin.sum_univ_castSucc]
  rw [Fin.sum_univ_one]; rfl

/-- Level-`1` verification for `9_{42}`: for any `9 × 9` integer matrix `C` with diagonal
`diag942` and generic `(q, t)`, the specialized `x¹` quiver coefficient times `(q²; q²)_1`
equals `p1_942 a q t`. -/
theorem specializedCoeff_942_level1 {C : Matrix (Fin 9) (Fin 9) ℤ}
    (hdiag : ∀ i : Fin 9, C i i = diag942 i) {a q t : Kˣ} (hqt : IsQTGeneric q t) :
    (GeneralizedQuiver.ofMatrix C).specializedCoeff cv942 a q t 1 *
        qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 1 = p1_942 a q t := by
  rw [specializedCoeff_ofMatrix_one C cv942 hqt, sum_fin9]
  simp only [hdiag, cv942, diag942, p1_942, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  field_simp [a.ne_zero, q.ne_zero, t.ne_zero]; ring

/-- Coefficient of `a⁻⁴` in the `x²`-level quiver contribution for `9_{42}`. -/
noncomputable def pq942_neg4 (C : Matrix (Fin 9) (Fin 9) ℤ) (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  (q ^ 2 + 1) * q ^ (2 * C 7 8) / t ^ 2 + 1 / (q ^ 8 * t ^ 4) + q ^ 4

/-- Coefficient of `a⁻²` in the `x²`-level quiver contribution for `9_{42}`. -/
noncomputable def pq942_neg2 (C : Matrix (Fin 9) (Fin 9) ℤ) (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  (q ^ 2 + 1) * t ^ 3 * q ^ (2 * C 2 7 + 6) + (q ^ 2 + 1) * q ^ (2 * C 5 8 - 2) / t ^ 2 +
    (q ^ 2 + 1) * q ^ (2 * C 6 8 - 6) / t ^ 3 + (q ^ 2 + 1) * t * q ^ (2 * C 2 8 + 2) +
    (q ^ 2 + 1) * t * q ^ (2 * C 3 7 + 2) + (q ^ 2 + 1) * q ^ (2 * C 3 8 - 2) / t +
    (q ^ 2 + 1) * t * q ^ (2 * C 4 7 + 2) + (q ^ 2 + 1) * q ^ (2 * C 4 8 - 2) / t +
    (q ^ 2 + 1) * q ^ (2 * C 6 7 - 2) / t + (q ^ 2 + 1) * q ^ (2 * C 5 7 + 2)

/-- Coefficient of `a⁰` in the `x²`-level quiver contribution for `9_{42}`. -/
noncomputable def pq942_0 (C : Matrix (Fin 9) (Fin 9) ℤ) (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  (q ^ 2 + 1) * t ^ 4 * q ^ (2 * C 0 7 + 4) + (q ^ 2 + 1) * t ^ 2 * q ^ (2 * C 0 8) +
    (q ^ 2 + 1) * t ^ 2 * q ^ (2 * C 1 7) + (q ^ 2 + 1) * t ^ 4 * q ^ (2 * C 2 3 + 4) +
    (q ^ 2 + 1) * t ^ 4 * q ^ (2 * C 2 4 + 4) + (q ^ 2 + 1) * t ^ 3 * q ^ (2 * C 2 5 + 4) +
    (q ^ 2 + 1) * t ^ 2 * q ^ (2 * C 2 6) + (q ^ 2 + 1) * t ^ 2 * q ^ (2 * C 3 4) +
    (q ^ 2 + 1) * t * q ^ (2 * C 3 5) + (q ^ 2 + 1) * t * q ^ (2 * C 4 5) +
    (q ^ 2 + 1) * q ^ (2 * C 5 6 - 4) / t + (q ^ 2 + 1) * q ^ (2 * C 1 8 - 4) +
    (q ^ 2 + 1) * q ^ (2 * C 3 6 - 4) + (q ^ 2 + 1) * q ^ (2 * C 4 6 - 4) +
    q ^ 14 * t ^ 6 + 2 * q ^ 2 * t ^ 2 + 1 / (q ^ 10 * t ^ 2) + 1

/-- Coefficient of `a²` in the `x²`-level quiver contribution for `9_{42}`. -/
noncomputable def pq942_2 (C : Matrix (Fin 9) (Fin 9) ℤ) (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  (q ^ 2 + 1) * t ^ 7 * q ^ (2 * C 0 2 + 6) + (q ^ 2 + 1) * t ^ 5 * q ^ (2 * C 0 3 + 2) +
    (q ^ 2 + 1) * t ^ 5 * q ^ (2 * C 0 4 + 2) + (q ^ 2 + 1) * t ^ 4 * q ^ (2 * C 0 5 + 2) +
    (q ^ 2 + 1) * t ^ 3 * q ^ (2 * C 0 6 - 2) + (q ^ 2 + 1) * t ^ 5 * q ^ (2 * C 1 2 + 2) +
    (q ^ 2 + 1) * t ^ 3 * q ^ (2 * C 1 3 - 2) + (q ^ 2 + 1) * t ^ 3 * q ^ (2 * C 1 4 - 2) +
    (q ^ 2 + 1) * t ^ 2 * q ^ (2 * C 1 5 - 2) + (q ^ 2 + 1) * t * q ^ (2 * C 1 6 - 6)

/-- Coefficient of `a⁴` in the `x²`-level quiver contribution for `9_{42}`. -/
noncomputable def pq942_4 (C : Matrix (Fin 9) (Fin 9) ℤ) (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  (q ^ 2 + 1) * t ^ 6 * q ^ (2 * C 0 1) + q ^ 12 * t ^ 8 + t ^ 4

/-- Predicted `x²`-level quiver contribution `P_Q|_{x²}` for `9_{42}` in terms of `0`-indexed
linking numbers `C_{ij}` (so `C_{1,2}` in `1`-based indexing is `C 0 1`). -/
noncomputable def pq942X2 (C : Matrix (Fin 9) (Fin 9) ℤ) (a q t : Kˣ) : K :=
  (a : K) ^ (-2 : ℤ) * pq942_neg2 C q t + (a : K) ^ 2 * pq942_2 C q t +
    (a : K) ^ 4 * pq942_4 C q t + (a : K) ^ (-4 : ℤ) * pq942_neg4 C q t + pq942_0 C q t

private lemma sum_pairs_lt {m : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin m × Fin m → M) :
    ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2), f p =
      ∑ i : Fin m, ∑ j : Fin m, if i < j then f (i, j) else 0 := by
  rw [Finset.sum_filter, ← Fintype.sum_prod_type']

/-- Level-`2` quiver specialization theorem for `9_{42}`: for every symmetric `9 × 9` integer
matrix `C` with diagonal `diag942` and generic `(q, t)`, the `x²` coefficient of the quiver
partition function times `(q²; q²)_2` equals `pq942X2 C a q t`. -/
theorem specializedCoeff_942_level2 {C : Matrix (Fin 9) (Fin 9) ℤ} (hC : C.IsSymm)
    (hdiag : ∀ i : Fin 9, C i i = diag942 i) {a q t : Kˣ} (hqt : IsQTGeneric q t) :
    (GeneralizedQuiver.ofMatrix C).specializedCoeff cv942 a q t 2 *
        qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 2 = pq942X2 C a q t := by
  rw [specializedCoeff_ofMatrix_two hC cv942 hqt, sum_pairs_lt]
  simp_rw [sum_fin9]
  simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [hdiag, cv942, diag942]
  simp only [pq942X2, pq942_neg4, pq942_neg2, pq942_0, pq942_2, pq942_4,
    zpow_add₀ q.ne_zero, zpow_sub₀ q.ne_zero]
  field_simp [a.ne_zero, q.ne_zero, t.ne_zero]; ring

/-- Second symmetrically colored reduced superpolynomial `P_2(a, q, t)` of `9_{42}`. -/
noncomputable def p2_942 (a q t : Kˣ) : K :=
  let a : K := a; let q : K := q; let t : K := t
  1 +
    (q ^ 2 + 1) * (1 / (a ^ 2 * q ^ 4 * t ^ 3) + 1) * (q ^ 2 / (a ^ 2 * t) + 1) *
      (a ^ 2 * q ^ 2 * t ^ 4 + a ^ 2 * t ^ 2 / q ^ 2) +
    (q ^ 2 + 1) * (1 / (a ^ 2 * q ^ 6 * t ^ 3) + 1) * (1 / (a ^ 2 * q ^ 4 * t ^ 3) + 1) *
      (q ^ 2 / (a ^ 2 * t) + 1) *
      (a ^ 2 * q ^ 6 * t ^ 6 + a ^ 2 * q ^ 6 * t ^ 5 + a ^ 4 * q ^ 4 * t ^ 6 +
        2 * a ^ 2 * q ^ 2 * t ^ 5 + a ^ 2 * t ^ 4 + q ^ 2 * t ^ 4 + t ^ 3) +
    (q ^ 2 + 1) * (1 / t + 1) * (1 / (a ^ 2 * q ^ 6 * t ^ 3) + 1) *
      (1 / (a ^ 2 * q ^ 4 * t ^ 3) + 1) * (q ^ 2 / (a ^ 2 * t) + 1) *
      (a ^ 4 * q ^ 8 * t ^ 8 + a ^ 2 * q ^ 8 * t ^ 7 + a ^ 2 * q ^ 4 * t ^ 5 +
        a ^ 4 * q ^ 2 * t ^ 6 + a ^ 2 * t ^ 4 + q ^ 6 * t ^ 5 + t ^ 3) +
    (1 / (a ^ 2 * t) + 1) * (1 / (a ^ 2 * q ^ 6 * t ^ 3) + 1) *
      (1 / (a ^ 2 * q ^ 4 * t ^ 3) + 1) * (q ^ 2 / (a ^ 2 * t) + 1) *
      (a ^ 4 * q ^ 12 * t ^ 8 + a ^ 4 * t ^ 4)

/-- Coefficient `p̃_{-6}(q, t)` of `a⁻⁶` in `P_2 - P_Q|_{x²}` for `9_{42}`. -/
noncomputable def tildeP942_neg6 (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  (1 / (q ^ 6 * t ^ 4) + 1 / (q ^ 8 * t ^ 4) + 1 / (q ^ 8 * t ^ 5) + 1 / (q ^ 2 * t ^ 3)) *
      (q ^ 2 * t + 1) + (1 / (q ^ 8 * t ^ 4) + 1 / (q ^ 2 * t ^ 2)) * (q ^ 2 / t + 1)

/-- Coefficient `p̃_{-4}(q, t)` of `a⁻⁴` in `P_2 - P_Q|_{x²}` for `9_{42}`. -/
noncomputable def tildeP942_neg4 (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  (1 / (q ^ 2 * t ^ 2) + 2 / (q ^ 4 * t ^ 2) + 1 / (q ^ 4 * t ^ 3) + 1 / (q ^ 6 * t ^ 3) +
      2 / (q ^ 8 * t ^ 3) + 1 / (q ^ 10 * t ^ 4) + 2 / (q ^ 2 * t) + q ^ 4 + q ^ 2 + 2 / t) *
      (q ^ 2 * t + 1) +
    (q ^ 2 / t + 1) * (1 / (q ^ 4 * t ^ 2) + 1 / (q ^ 8 * t ^ 2) + 1 / (q ^ 8 * t ^ 3) +
      2 / (q ^ 10 * t ^ 3) + q ^ 4 * t + q ^ 2 * t + 2 / (q ^ 2 * t) + 3 / (q ^ 4 * t) +
      1 / q ^ 2 + 1)

/-- Coefficient `p̃_{-2}(q, t)` of `a⁻²` in `P_2 - P_Q|_{x²}` for `9_{42}`. -/
noncomputable def tildeP942_neg2 (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  (q ^ 2 * t + 1) * (q ^ 8 * t ^ 3 + q ^ 8 * t ^ 2 + q ^ 6 * t ^ 2 + 2 * q ^ 4 * t ^ 2 +
      2 / (q ^ 6 * t ^ 2) + 1 / (q ^ 8 * t ^ 2) + 1 / (q ^ 10 * t ^ 2) + 1 / (q ^ 10 * t ^ 3) +
      3 * q ^ 2 * t + 3 / (q ^ 4 * t) + 2 / (q ^ 6 * t) + 1 / (q ^ 8 * t) + 4 / q ^ 2 +
      2 / q ^ 4 + 2 * t + 3) +
    (q ^ 2 / t + 1) * (q ^ 8 * t ^ 4 + 2 * q ^ 4 * t ^ 3 + q ^ 4 * t ^ 2 + 3 * q ^ 2 * t ^ 2 +
      1 / (q ^ 10 * t ^ 2) + 3 * t / q ^ 2 + t / q ^ 4 + 2 / (q ^ 6 * t) + 3 / q ^ 4 +
      1 / q ^ 6 + t ^ 2 + 3 * t)

/-- Coefficient `p̃_0(q, t)` of `a⁰` in `P_2 - P_Q|_{x²}` for `9_{42}`. -/
noncomputable def tildeP942_0 (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  (q ^ 2 * t + 1) * (q ^ 10 * t ^ 5 + q ^ 8 * t ^ 4 + 4 * q ^ 6 * t ^ 3 + 5 * q ^ 4 * t ^ 3 +
      q ^ 4 * t ^ 2 + 3 * q ^ 2 * t ^ 3 + 2 * q ^ 2 * t ^ 2 + q ^ 2 * t + 4 * t / q ^ 2 +
      2 * t / q ^ 4 + 1 / (q ^ 8 * t) + 2 / q ^ 6 + 2 * t ^ 2) +
    (q ^ 2 / t + 1) * (q ^ 10 * t ^ 6 + 2 * q ^ 8 * t ^ 5 + q ^ 6 * t ^ 5 + 2 * q ^ 6 * t ^ 4 +
      q ^ 2 * t ^ 3 + 5 * t ^ 2 / q ^ 2 + 2 * t ^ 2 / q ^ 4 + 2 * t / q ^ 6 + 1 / q ^ 8 +
      2 * t ^ 3)

/-- Coefficient `p̃_2(q, t)` of `a²` in `P_2 - P_Q|_{x²}` for `9_{42}`. -/
noncomputable def tildeP942_2 (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  (q ^ 2 * t + 1) * (q ^ 12 * t ^ 6 + q ^ 10 * t ^ 6 + q ^ 8 * t ^ 6 + q ^ 6 * t ^ 5 +
      2 * q ^ 6 * t ^ 4 + 2 * q ^ 4 * t ^ 4 + 2 * q ^ 2 * t ^ 4 + t ^ 2 / q ^ 2 + t ^ 2 / q ^ 4 +
      t ^ 4 + t ^ 3 + t ^ 2) +
    (q ^ 2 / t + 1) * (q ^ 8 * t ^ 7 + q ^ 6 * t ^ 6 + q ^ 4 * t ^ 5 + 2 * q ^ 2 * t ^ 5 +
      t ^ 3 / q ^ 4 + t ^ 4)

/-- Coefficient `p̃_4(q, t)` of `a⁴` in `P_2 - P_Q|_{x²}` for `9_{42}`. -/
noncomputable def tildeP942_4 (q t : Kˣ) : K :=
  let q : K := q; let t : K := t
  (q ^ 2 * t + 1) * (q ^ 8 * t ^ 7 + q ^ 2 * t ^ 5) +
    (q ^ 2 / t + 1) * (q ^ 8 * t ^ 8 + q ^ 2 * t ^ 6)

private lemma isQTGeneric_two_one_rat :
    IsQTGeneric (Units.mk0 (2 : ℚ) (by norm_num)) (1 : ℚˣ) := by
  rw [isQTGeneric_iff]; refine ⟨(isQGeneric_iff _).mpr fun k hk ↦ ?_, fun k σ hk ↦ ?_⟩
  · simp only [Units.val_mk0]
    have hge : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact ne_of_gt (by linarith [show (2 : ℚ) ^ 2 = 4 by norm_num])
  · simp only [Units.val_one, one_zpow, Units.val_mk0]
    linarith [show (0 : ℚ) < (2 : ℚ) ^ (2 * k) by positivity]

/-- Universal level-`2` obstruction for `9_{42}`: for every `9 × 9` integer matrix `C`, there
exist generic `(a, q, t)` over `ℚ` at which `P_2(a, q, t) ≠ P_Q|_{x²}(a, q, t)` due to the
nonvanishing `a⁻⁶` contribution in `P_2`. -/
theorem p2_942_ne_pq942X2_forall_matrix (C : Matrix (Fin 9) (Fin 9) ℤ) :
    ∃ a q t : ℚˣ, IsQTGeneric q t ∧ p2_942 a q t ≠ pq942X2 C a q t := by
  by_contra h; push Not at h
  let q0 : ℚˣ := Units.mk0 2 (by norm_num)
  let u (n : ℚ) (hn : n ≠ 0) : ℚˣ := Units.mk0 n hn
  have heq (n : ℚ) (hn : n ≠ 0) : p2_942 (u n hn) q0 1 = pq942X2 C (u n hn) q0 1 :=
    h (u n hn) q0 1 isQTGeneric_two_one_rat
  have h1 := heq 1 (by norm_num); have h2 := heq 2 (by norm_num)
  have h3 := heq 3 (by norm_num); have h4 := heq 4 (by norm_num)
  have h5 := heq 5 (by norm_num); have h6 := heq 6 (by norm_num)
  let gQ (n : ℚ) (hn : n ≠ 0) : ℚ := n ^ 6 * pq942X2 C (u n hn) q0 1
  let gP (n : ℚ) (hn : n ≠ 0) : ℚ := n ^ 6 * p2_942 (u n hn) q0 1
  have hlag_pq : 792 * gQ 1 (by norm_num) - 495 * gQ 2 (by norm_num) + 220 * gQ 3 (by norm_num) -
      66 * gQ 4 (by norm_num) + 12 * gQ 5 (by norm_num) - 1 * gQ 6 (by norm_num) = 0 := by
    simp only [gQ, pq942X2, u, Units.val_mk0]; norm_num; ring
  have hlag_p2 : 792 * gP 1 (by norm_num) - 495 * gP 2 (by norm_num) + 220 * gP 3 (by norm_num) -
      66 * gP 4 (by norm_num) + 12 * gP 5 (by norm_num) - 1 * gP 6 (by norm_num) ≠ 0 := by
    simp only [gP, p2_942, u, q0, Units.val_mk0, Units.val_one]; norm_num
  simp only [gP, h1, h2, h3, h4, h5, h6] at hlag_p2; exact hlag_p2 hlag_pq

/-- No symmetric `9 × 9` standard quiver matrix `C` with diagonal `diag942` can reproduce `p2_942`
at level `r = 2` in `GeneralizedQuiver.specializedCoeff`. -/
theorem no_standard_quiver_942_level2 {C : Matrix (Fin 9) (Fin 9) ℤ} (hC : C.IsSymm)
    (hdiag : ∀ i : Fin 9, C i i = diag942 i) :
    ∃ a q t : ℚˣ, IsQTGeneric q t ∧
      (GeneralizedQuiver.ofMatrix C).specializedCoeff cv942 a q t 2 *
        qPochhammer ((q : ℚ) ^ 2) ((q : ℚ) ^ 2) 2 ≠ p2_942 a q t := by
  obtain ⟨a, q, t, hqt, hne⟩ := p2_942_ne_pq942X2_forall_matrix C
  exact ⟨a, q, t, hqt, fun heq ↦
    hne ((specializedCoeff_942_level2 hC hdiag hqt).symm.trans heq).symm⟩

/-- Explicit symmetric `9 × 9` integer linking matrix ansatz `C_{ij}` for `9_{42}` yielding the
positive `(1 + q² t^{±1})`-factored difference. -/
def cMatrix942 : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of ![![4, 2, 2, 1, 1, 0, 0, -1, 0], ![2, 2, 1, 0, 1, 0, 0, 0, -1],
    ![2, 1, 3, -1, 0, -2, 0, 0, 0], ![1, 0, -1, 1, 0, 0, 0, 0, -1],
    ![1, 1, 0, 0, 1, 0, 0, 0, -1], ![0, 0, -2, 0, 0, 0, -1, 0, -1],
    ![0, 0, 0, 0, 0, -1, -1, 0, -2], ![-1, 0, 0, 0, 0, 0, 0, 0, -3],
    ![0, -1, 0, -1, -1, -1, -2, -3, -2]]

/-- `cMatrix942` is symmetric. -/
theorem cMatrix942_isSymm : cMatrix942.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The diagonal of `cMatrix942` matches `diag942`. -/
theorem cMatrix942_diag (i : Fin 9) : cMatrix942 i i = diag942 i := by fin_cases i <;> rfl

/-- Exact level-`2` difference identity for `9_{42}`: `P_2 - P_Q|_{x²}` on `cMatrix942` decomposes
into `∑_{k ∈ {-6,-4,-2,0,2,4}} a^k p̃_k(q, t)` with `(1 + q² t^{±1})` factors at each `a`-degree.
-/
theorem p2_942_sub_pq942X2_cMatrix942 (a q t : Kˣ) :
    p2_942 a q t - pq942X2 cMatrix942 a q t =
      (a : K) ^ (-6 : ℤ) * tildeP942_neg6 q t + (a : K) ^ (-4 : ℤ) * tildeP942_neg4 q t +
        (a : K) ^ (-2 : ℤ) * tildeP942_neg2 q t + tildeP942_0 q t +
        (a : K) ^ 2 * tildeP942_2 q t + (a : K) ^ 4 * tildeP942_4 q t := by
  simp only [p2_942, pq942X2, pq942_neg4, pq942_neg2, pq942_0, pq942_2, pq942_4,
    tildeP942_neg6, tildeP942_neg4, tildeP942_neg2, tildeP942_0, tildeP942_2, tildeP942_4,
    cMatrix942, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; field_simp [a.ne_zero, q.ne_zero, t.ne_zero]; ring

/-- Generator counts at `q = 1, t = 1` for `P_2`, `P_Q|_{x²}` (independent of `C`), and `p̃_k`
for `9_{42}`: `[12, 60, 124, 129, 64, 12]`, `[0, 4, 20, 33, 20, 4]`, and
`2 * [6, 28, 52, 48, 22, 4]`. -/
theorem generator_counts_942 (C : Matrix (Fin 9) (Fin 9) ℤ) (a : Kˣ) :
    p2_942 a 1 1 =
        12 * (a : K) ^ (-6 : ℤ) + 60 * (a : K) ^ (-4 : ℤ) + 124 * (a : K) ^ (-2 : ℤ) +
          129 + 64 * (a : K) ^ 2 + 12 * (a : K) ^ 4 ∧
      pq942X2 C a 1 1 =
        4 * (a : K) ^ (-4 : ℤ) + 20 * (a : K) ^ (-2 : ℤ) + 33 +
          20 * (a : K) ^ 2 + 4 * (a : K) ^ 4 ∧
      (tildeP942_neg6 (1 : Kˣ) 1, tildeP942_neg4 (1 : Kˣ) 1, tildeP942_neg2 (1 : Kˣ) 1,
          tildeP942_0 (1 : Kˣ) 1, tildeP942_2 (1 : Kˣ) 1, tildeP942_4 (1 : Kˣ) 1) =
        ((12 : K), (56 : K), (104 : K), (96 : K), (44 : K), (8 : K)) := by
  refine ⟨by simp only [p2_942, Units.val_one]; field_simp [a.ne_zero]; ring,
    by simp only [pq942X2, pq942_neg4, pq942_neg2, pq942_0, pq942_2, pq942_4, Units.val_one,
      one_zpow]; norm_num; ring,
    by simp only [tildeP942_neg6, tildeP942_neg4, tildeP942_neg2, tildeP942_0, tildeP942_2,
      tildeP942_4, Units.val_one]; norm_num⟩

/-- Explicit evaluation of `refinedFactor 2 σ q t 1` for a single twice-wrapped basic disk
(`μ_i = 2, d_i = 1`) under `IsQTGeneric q t`, reproducing the binomial numerator `1 + q² t^σ`
and homology denominator `(1 - q²)(1 - q⁴)`. -/
theorem refinedFactor_two_one_of_isQTGeneric (σ : ℤˣ) {q t : Kˣ} (hqt : IsQTGeneric q t) :
    refinedFactor 2 σ q t 1 =
        qPochhammer (-((q : K) ^ 2) * (t : K) ^ (σ : ℤ)) ((q : K) ^ 2) 2 /
          (qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 2 *
            qPochhammer (-((q : K) ^ 4) * (t : K) ^ (σ : ℤ)) ((q : K) ^ 4) 1) ∧
      refinedFactor 2 σ q t 1 =
        (1 + (q : K) ^ 2 * (t : K) ^ (σ : ℤ)) / ((1 - (q : K) ^ 2) * (1 - (q : K) ^ 4)) := by
  refine ⟨by simp [refinedFactor_def], refinedFactor_two_one σ q t ?_⟩
  have hne := ((isQTGeneric_iff q t).mp hqt).2 2 σ (by omega)
  exact fun h0 ↦ hne (by linear_combination -h0)

/-- Joint non-vacuity witness on `ℚ`: verifies `IsQTGeneric 2 1`, the trefoil HOMFLY-PT bridge at
`q = 2, a = 3, u = 3/2`, and both level-`1` and level-`2` quiver specializations on `cMatrix942`. -/
theorem examples_joint_rat_witness :
    let q : ℚˣ := Units.mk0 2 (by norm_num)
    let a : ℚˣ := Units.mk0 3 (by norm_num)
    let u : ℚˣ := Units.mk0 (3 / 2) (by norm_num)
    IsQTGeneric q 1 ∧
      (GeneralizedQuiver.ofMatrix trefoilQuiverMatrix).specializedCoeff
          trefoilChangeOfVars a q (-1) 1 *
        qPochhammer ((q : ℚ) ^ 2) ((q : ℚ) ^ 2) 1 =
        LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id ℚ) u) a
          ((TauCeti.MarkovBraid.twoStrand (-3)).reducedHomfly ℚ) ∧
      (GeneralizedQuiver.ofMatrix cMatrix942).specializedCoeff cv942 a q 1 1 *
        qPochhammer ((q : ℚ) ^ 2) ((q : ℚ) ^ 2) 1 = p1_942 a q 1 ∧
      (GeneralizedQuiver.ofMatrix cMatrix942).specializedCoeff cv942 a q 1 2 *
        qPochhammer ((q : ℚ) ^ 2) ((q : ℚ) ^ 2) 2 = pq942X2 cMatrix942 a q 1 := by
  intro q a u
  have hqt : IsQTGeneric q 1 := isQTGeneric_two_one_rat
  exact ⟨hqt,
    trefoil_quiver_unrefined_eq_reducedHomfly hqt.isQGeneric (by simp [q, u]; norm_num),
    specializedCoeff_942_level1 cMatrix942_diag hqt,
    specializedCoeff_942_level2 cMatrix942_isSymm cMatrix942_diag hqt⟩

end Knot942

end Papers.arxiv_2108_12645
