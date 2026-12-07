module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Ahmad Mojallal, Ji-Hwan Jung, Gi-Sang
   Cheon, Suh-Ryung Kim, Bumtle Kang, "Structural properties of Toeplitz graphs",
   arXiv:2112.14371v1, https://arxiv.org/abs/2112.14371v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph
public import Papers.arxiv_2112_14371.Basic
public import Papers.arxiv_2112_14371.IntervalGraph

import Mathlib.Combinatorics.Hall.Finite

/-!
# Chordal Toeplitz Graphs and Perfect Toeplitz Graphs

Chordality, interval representations, induced holes, chromatic numbers, and Berge perfection of
Toeplitz graphs:
1. **Interval representations & chordality**: closed real-interval representations for
   `toeplitzGraph m (Finset.Icc 1 k)` and `toeplitzGraph n ((Finset.Icc 1 k).image (· * t))`.
2. **Induced holes in two-jump Toeplitz graphs**: `4 ≤ (t₁ + t₂) / t₁.gcd t₂` and
   `toeplitzPairCycleEmbedding` yielding `HasInducedCycle` and a chordless simple cycle walk.
3. **Chordal & interval characterization**: for `2 ≤ k` and `t ⟨k - 2, _⟩ + t ⟨k - 1, _⟩ ≤ n`,
   equivalence of `IsIntervalGraph`, `IsChordal`, `t i = (i.val + 1) * t ⟨0, _⟩`, and `ω = k + 1`.
4. **Bipartite perfection & chromatic number**: `IsBipartite.isPerfect` and `χ = k + 1`.
5. **Perfection & `(n - 3)`-jump complements (under standard Lean axioms)**: equivalence (under
   standard Lean axioms) of
   `Even ((t₁ + t₂) / t₁.gcd t₂) ∨ (t₁ + t₂) / t₁.gcd t₂ = 3`, `¬ HasOddHole`, `IsPerfect`, and
   `IsWeaklyPerfect`, plus standard Lean axioms perfection of `(n - 3)`-jump complements.
6. **Witnesses**: $G_8\langle 2, 6 \rangle$, $G_5\langle 2, 3 \rangle$,
   $G_8\langle 1, 3, 4, 5, 7 \rangle$, and $G_{10}\langle 2, 4, 6 \rangle$.

## Main declarations

- `isClosedIntervalRepr_toeplitzGraph_Icc`, `isIntervalGraph_toeplitzGraph_Icc`,
  `isClosedIntervalRepr_toeplitzGraph_mul`, `isIntervalGraph_toeplitzGraph_mul`,
  `isChordal_toeplitzGraph_mul`, `isIntervalGraph_toeplitzGraph_range_of_mul`,
  `isChordal_toeplitzGraph_range_of_mul`, `four_le_div_gcd_of_lt_of_ne_two_mul`,
  `toeplitzPairCycleEmbedding`, `hasInducedCycle_toeplitzGraph_pair`,
  `exists_isCycle_isChordless_toeplitzGraph_pair`, `hasInducedCycle_toeplitzGraph_fin_two`,
  `exists_isCycle_isChordless_toeplitzGraph_fin_two`.
- `eq_mul_of_isChordal_toeplitzGraph_range`, `tfae_isChordal_toeplitzGraph`,
  `isChordal_toeplitzGraph_range_iff`, `isIntervalGraph_toeplitzGraph_range_iff`,
  `isIntervalGraph_toeplitzGraph_fin_one`, `isChordal_toeplitzGraph_fin_one`,
  `cliqueNum_toeplitzGraph_fin_one`, `IsBipartite.isPerfect`,
  `chromaticNumber_toeplitzGraph_mul`, `chromaticNumber_toeplitzGraph_range_of_mul`.
- `colorable_two_toeplitzGraph_pair_of_even`, `tfae_isPerfect_toeplitzGraph_pair`,
  `not_hasOddHole_toeplitzGraph_pair_iff`, `isPerfect_toeplitzGraph_pair_iff`,
  `isWeaklyPerfect_toeplitzGraph_pair_iff`, `isPerfect_toeplitzGraph_pair_iff_isWeaklyPerfect`,
  `tfae_isPerfect_toeplitzGraph_fin_two`, `isPerfect_toeplitzGraph_fin_two_iff`,
  `compl_toeplitzGraph_pair`, `isPerfect_toeplitzGraph_sdiff_pair_iff`,
  `isPerfect_toeplitzGraph_range_sub_three_iff`,
  `isPerfect_toeplitzGraph_range_of_sdiff_eq_pair_iff`.

## Source correspondence

- `Subgraph_characterizations_of_Toeplitz_graphs_R2_.tex`:
  - Proposition 3.1: `isClosedIntervalRepr_toeplitzGraph_Icc`,
    `isIntervalGraph_toeplitzGraph_Icc`, `isClosedIntervalRepr_toeplitzGraph_mul`,
    `isIntervalGraph_toeplitzGraph_mul`, `isChordal_toeplitzGraph_mul`,
    `isIntervalGraph_toeplitzGraph_range_of_mul`, `isChordal_toeplitzGraph_range_of_mul`.
  - Lemma 3.2: `four_le_div_gcd_of_lt_of_ne_two_mul`, `toeplitzPairCycleEmbedding`,
    `hasInducedCycle_toeplitzGraph_pair`, `exists_isCycle_isChordless_toeplitzGraph_pair`,
    `hasInducedCycle_toeplitzGraph_fin_two`, `exists_isCycle_isChordless_toeplitzGraph_fin_two`.
  - Theorem 3.3 & Section 5: `eq_mul_of_isChordal_toeplitzGraph_range`,
    `tfae_isChordal_toeplitzGraph`, `isChordal_toeplitzGraph_range_iff`,
    `isIntervalGraph_toeplitzGraph_range_iff`, `isIntervalGraph_toeplitzGraph_fin_one`,
    `isChordal_toeplitzGraph_fin_one`, `cliqueNum_toeplitzGraph_fin_one`.
  - Theorem 3.4, Theorem 3.6, & Theorem 3.8: `SimpleGraph.IsChordal.isPerfect`,
    `SimpleGraph.IsCograph.isPerfect`, `IsBipartite.isPerfect`,
    `PaperLib.SimpleGraph.isPerfect_iff_isBerge`, `PaperLib.SimpleGraph.isPerfect_compl_iff`.
  - Corollary 3.5, Theorem 3.7, & Corollary 3.9:
    `chromaticNumber_toeplitzGraph_mul`, `chromaticNumber_toeplitzGraph_range_of_mul`,
    `colorable_two_toeplitzGraph_pair_of_even`, `tfae_isPerfect_toeplitzGraph_pair`,
    `not_hasOddHole_toeplitzGraph_pair_iff`, `isPerfect_toeplitzGraph_pair_iff`,
    `isWeaklyPerfect_toeplitzGraph_pair_iff`, `isPerfect_toeplitzGraph_pair_iff_isWeaklyPerfect`,
    `tfae_isPerfect_toeplitzGraph_fin_two`, `isPerfect_toeplitzGraph_fin_two_iff`,
    `compl_toeplitzGraph_pair`, `isPerfect_toeplitzGraph_sdiff_pair_iff`,
    `isPerfect_toeplitzGraph_range_sub_three_iff`,
    `isPerfect_toeplitzGraph_range_of_sdiff_eq_pair_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2112_14371

open SimpleGraph

/-! ### 1. Interval Representations and Chordality of Arithmetic-Progression Toeplitz Graphs -/

/-- Assigning `[u, u + k]` in `ℝ` to `u : Fin m` represents `toeplitzGraph m (Finset.Icc 1 k)`. -/
theorem isClosedIntervalRepr_toeplitzGraph_Icc (m k : ℕ) :
    IsClosedIntervalRepr (toeplitzGraph m (Finset.Icc 1 k : Set ℕ))
      (fun u : Fin m ↦ (u.val : ℝ)) (fun u : Fin m ↦ (u.val : ℝ) + (k : ℝ)) := by
  rw [isClosedIntervalRepr_iff_max_le_min]; have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  refine ⟨fun _ ↦ by linarith, fun u v hne ↦ ?_⟩; have hval := Fin.val_ne_of_ne hne
  simp only [toeplitzGraph_adj, ne_eq, hne, not_false_eq_true, true_and, Finset.mem_coe,
    Finset.mem_Icc, le_min_iff, max_le_iff]
  refine ⟨fun ⟨_, _⟩ ↦ ⟨⟨by linarith, by exact_mod_cast (show v.val ≤ u.val + k by omega)⟩,
    ⟨by exact_mod_cast (show u.val ≤ v.val + k by omega), by linarith⟩⟩,
    fun ⟨⟨_, hv⟩, ⟨hu, _⟩⟩ ↦ ?_⟩
  have hv' : v.val ≤ u.val + k := by exact_mod_cast hv
  have hu' : u.val ≤ v.val + k := by exact_mod_cast hu
  omega

/-- For any `m, k : ℕ`, `toeplitzGraph m (Finset.Icc 1 k : Set ℕ)` is an interval graph. -/
theorem isIntervalGraph_toeplitzGraph_Icc (m k : ℕ) :
    IsIntervalGraph (toeplitzGraph m (Finset.Icc 1 k : Set ℕ)) :=
  (isClosedIntervalRepr_toeplitzGraph_Icc m k).isIntervalGraph

/-- Closed real-interval representation of `toeplitzGraph n ((Finset.Icc 1 k).image (· * t))`. -/
theorem isClosedIntervalRepr_toeplitzGraph_mul {n t k : ℕ} (ht : 1 ≤ t) :
    IsClosedIntervalRepr (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ))
      (fun u : Fin n ↦ ((u.val % t : ℕ) : ℝ) * (n + k + 1 : ℝ) + ((u.val / t : ℕ) : ℝ))
      (fun u : Fin n ↦
        ((u.val % t : ℕ) : ℝ) * (n + k + 1 : ℝ) + ((u.val / t : ℕ) : ℝ) + (k : ℝ)) := by
  rw [isClosedIntervalRepr_iff_max_le_min]; have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  refine ⟨fun _ ↦ by linarith, fun u v hne ↦ ?_⟩; have hval_ne := Fin.val_ne_of_ne hne
  have hu_eq := Nat.div_add_mod u.val t; have hv_eq := Nat.div_add_mod v.val t
  have hcast_diff (hmod : u.val % t = v.val % t) : Int.natAbs ((u : ℤ) - (v : ℤ)) =
      Int.natAbs (((u.val / t : ℕ) : ℤ) - ((v.val / t : ℕ) : ℤ)) * t := by
    have h1 : (u : ℤ) = (t : ℤ) * (u.val / t : ℕ) + (u.val % t : ℕ) := by exact_mod_cast hu_eq.symm
    have h2 : (v : ℤ) = (t : ℤ) * (v.val / t : ℕ) + (v.val % t : ℕ) := by exact_mod_cast hv_eq.symm
    rw [show (u : ℤ) - (v : ℤ) = (((u.val / t : ℕ) : ℤ) - ((v.val / t : ℕ) : ℤ)) * (t : ℤ) by
      rw [h1, h2, hmod]; ring, Int.natAbs_mul, Int.natAbs_natCast]
  simp only [toeplitzGraph_adj, ne_eq, hne, not_false_eq_true, true_and, Finset.mem_coe,
    Finset.mem_image, Finset.mem_Icc, le_min_iff, max_le_iff]
  refine ⟨fun ⟨m, ⟨hm1, hmk⟩, hm_eq⟩ ↦ ?_, fun ⟨⟨_, hv_le⟩, ⟨hu_le, _⟩⟩ ↦ ?_⟩
  · have hdvd : (t : ℤ) ∣ ((v : ℤ) - (u : ℤ)) := by
      rw [show (v : ℤ) - (u : ℤ) = -((u : ℤ) - (v : ℤ)) by ring]
      exact dvd_neg.mpr (Int.dvd_natAbs.mp ⟨m, by rw [← hm_eq, Nat.cast_mul, mul_comm]⟩)
    have hmod : u.val % t = v.val % t := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd)
    have hq_eq := Nat.eq_of_mul_eq_mul_right ht (hcast_diff hmod ▸ hm_eq).symm
    have hqu : ((u.val / t : ℕ) : ℝ) ≤ (v.val / t : ℕ) + k := by
      exact_mod_cast (show u.val / t ≤ v.val / t + k by
        generalize u.val / t = qu, v.val / t = qv at hq_eq ⊢; omega)
    have hqv : ((v.val / t : ℕ) : ℝ) ≤ (u.val / t : ℕ) + k := by
      exact_mod_cast (show v.val / t ≤ u.val / t + k by
        generalize u.val / t = qu, v.val / t = qv at hq_eq ⊢; omega)
    rw [hmod]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · have hmod : u.val % t = v.val % t := by
      have step {a b : Fin n} (hlt : a.val % t < b.val % t)
          (hle : ((b.val % t : ℕ) : ℝ) * (n + k + 1) + (b.val / t : ℕ) ≤
            ((a.val % t : ℕ) : ℝ) * (n + k + 1) + (a.val / t : ℕ) + k) : False := by
        have hda : ((a.val / t : ℕ) : ℝ) < n := by
          exact_mod_cast lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
        have hdb := Nat.cast_nonneg (α := ℝ) (b.val / t)
        have := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt :
          ((a.val % t : ℕ) : ℝ) + 1 ≤ (b.val % t : ℕ)) (by positivity : (0 : ℝ) ≤ n + k + 1)
        linarith
      by_contra hne_mod
      exact (lt_or_gt_of_ne hne_mod).elim (fun h ↦ step h hv_le) (fun h ↦ step h hu_le)
    rw [hmod] at hv_le hu_le
    have hqv : v.val / t ≤ u.val / t + k := by
      exact_mod_cast (show ((v.val / t : ℕ) : ℝ) ≤ ((u.val / t : ℕ) : ℝ) + k by linarith)
    have hqu : u.val / t ≤ v.val / t + k := by
      exact_mod_cast (show ((u.val / t : ℕ) : ℝ) ≤ ((v.val / t : ℕ) : ℝ) + k by linarith)
    have hq_ne : u.val / t ≠ v.val / t := fun hq ↦ hval_ne (by rw [← hu_eq, ← hv_eq, hq, hmod])
    refine ⟨_, ?_, (hcast_diff hmod).symm⟩
    generalize u.val / t = qu, v.val / t = qv at hqv hqu hq_ne ⊢; omega

/-- For `1 ≤ t`, `toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)` is an interval graph. -/
theorem isIntervalGraph_toeplitzGraph_mul {n t k : ℕ} (ht : 1 ≤ t) :
    IsIntervalGraph (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)) :=
  (isClosedIntervalRepr_toeplitzGraph_mul ht).isIntervalGraph

/-- For `1 ≤ t`, `toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)` is chordal. -/
theorem isChordal_toeplitzGraph_mul {n t k : ℕ} (ht : 1 ≤ t) :
    (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)).IsChordal :=
  (isIntervalGraph_toeplitzGraph_mul ht).isChordal

private lemma range_eq_image_Icc_mul {k t₀ : ℕ} {t : Fin k → ℕ}
    (hmul : ∀ i : Fin k, t i = (i.val + 1) * t₀) :
    Set.range t = ((Finset.Icc 1 k).image (· * t₀) : Set ℕ) := by
  ext x; simp only [Set.mem_range, Finset.mem_coe, Finset.mem_image, Finset.mem_Icc]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i.val + 1, ⟨by omega, by omega⟩, (hmul i).symm.trans hi⟩, ?_⟩
  rintro ⟨m, ⟨hm1, hmk⟩, rfl⟩
  exact ⟨⟨m - 1, by omega⟩, by rw [hmul]; simp [show m - 1 + 1 = m by omega]⟩

/-- If `t i = (i.val + 1) * t₀` for `1 ≤ t₀`, `toeplitzGraph n (Set.range t)` is interval. -/
theorem isIntervalGraph_toeplitzGraph_range_of_mul {n k t₀ : ℕ} {t : Fin k → ℕ} (ht₀ : 1 ≤ t₀)
    (hmul : ∀ i : Fin k, t i = (i.val + 1) * t₀) :
    IsIntervalGraph (toeplitzGraph n (Set.range t)) :=
  range_eq_image_Icc_mul hmul ▸ isIntervalGraph_toeplitzGraph_mul ht₀

/-- If `t i = (i.val + 1) * t₀` for `1 ≤ t₀`, `toeplitzGraph n (Set.range t)` is chordal. -/
theorem isChordal_toeplitzGraph_range_of_mul {n k t₀ : ℕ} {t : Fin k → ℕ} (ht₀ : 1 ≤ t₀)
    (hmul : ∀ i : Fin k, t i = (i.val + 1) * t₀) :
    (toeplitzGraph n (Set.range t)).IsChordal :=
  (isIntervalGraph_toeplitzGraph_range_of_mul ht₀ hmul).isChordal

/-! ### 2. Induced Holes in Two-Jump Toeplitz Graphs -/

private lemma add_div_gcd_eq {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) :
    (t₁ + t₂) / Nat.gcd t₁ t₂ = t₁ / Nat.gcd t₁ t₂ + t₂ / Nat.gcd t₁ t₂ := by
  rw [show t₁ + t₂ = (t₁ / t₁.gcd t₂ + t₂ / t₁.gcd t₂) * t₁.gcd t₂ by
    rw [add_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left t₁ t₂),
      Nat.div_mul_cancel (Nat.gcd_dvd_right t₁ t₂)],
    Nat.mul_div_cancel _ (Nat.gcd_pos_of_pos_left t₂ ht₁)]

/-- For `1 ≤ t₁ < t₂` with `t₂ ≠ 2 * t₁`, `4 ≤ (t₁ + t₂) / Nat.gcd t₁ t₂`. -/
theorem four_le_div_gcd_of_lt_of_ne_two_mul {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (hlt : t₁ < t₂)
    (hne : t₂ ≠ 2 * t₁) : 4 ≤ (t₁ + t₂) / Nat.gcd t₁ t₂ := by
  have hd : 0 < t₁.gcd t₂ := Nat.gcd_pos_of_pos_left t₂ ht₁
  have ht₁_eq := Nat.div_mul_cancel (Nat.gcd_dvd_left t₁ t₂)
  have ht₂_eq := Nat.div_mul_cancel (Nat.gcd_dvd_right t₁ t₂)
  have hL := add_div_gcd_eq (t₂ := t₂) ht₁; have hk₁ := Nat.div_pos (Nat.gcd_le_left t₂ ht₁) hd
  have hk_lt : t₁ / t₁.gcd t₂ < t₂ / t₁.gcd t₂ :=
    Nat.lt_of_mul_lt_mul_right (a := t₁.gcd t₂) (by rwa [ht₁_eq, ht₂_eq])
  generalize t₁ / t₁.gcd t₂ = k₁, t₂ / t₁.gcd t₂ = k₂ at hL hk₁ hk_lt ht₁_eq ht₂_eq
  by_contra hlt4; rw [show k₁ = 1 by omega, one_mul] at ht₁_eq
  rw [show k₂ = 2 by omega, ht₁_eq] at ht₂_eq; exact hne ht₂_eq.symm

private lemma coprime_pair_cycle_adj_iff {L k₁ k₂ : ℕ} (hL_eq : L = k₁ + k₂) (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) (hL : 4 ≤ k₁ + k₂) (hcop : Nat.Coprime k₁ (k₁ + k₂)) (i j : Fin L) :
    (toeplitzGraph L ({k₁, k₂} : Set ℕ)).Adj ⟨(k₁ * i.val) % L, Nat.mod_lt _ (by omega)⟩
      ⟨(k₁ * j.val) % L, Nat.mod_lt _ (by omega)⟩ ↔ (cycleGraph L).Adj i j := by
  subst hL_eq; let M := k₁ + k₂; have : NeZero M := ⟨by omega⟩
  let u : (ZMod M)ˣ := ZMod.unitOfCoprime k₁ hcop
  have hu_coe : (u : ZMod M) = (k₁ : ZMod M) := ZMod.coe_unitOfCoprime k₁ hcop
  let a : Fin M := ⟨(k₁ * i.val) % M, Nat.mod_lt _ (by omega)⟩
  let b : Fin M := ⟨(k₁ * j.val) % M, Nat.mod_lt _ (by omega)⟩
  have ha_zmod : (a.val : ZMod M) = (u : ZMod M) * (i.val : ZMod M) := by
    dsimp [a]; rw [ZMod.natCast_mod, Nat.cast_mul, hu_coe]
  have hb_zmod : (b.val : ZMod M) = (u : ZMod M) * (j.val : ZMod M) := by
    dsimp [b]; rw [ZMod.natCast_mod, Nat.cast_mul, hu_coe]
  have hk₂_zmod : (k₂ : ZMod M) = -(k₁ : ZMod M) :=
    eq_neg_of_add_eq_zero_right (by rw [← Nat.cast_add, ZMod.natCast_self (n := M)])
  have hstep_zmod (x y : Fin M) : y = x + 1 ↔ (y.val : ZMod M) - (x.val : ZMod M) = 1 := by
    have h1M : (1 : Fin M).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨fun h ↦ h ▸ by
      rw [Fin.val_add, h1M, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one, add_sub_cancel_left],
      fun hsub ↦ ?_⟩
    have hv := congrArg ZMod.val (show (y.val : ZMod M) = ((x + 1 : Fin M).val : ZMod M) by
      rw [Fin.val_add, h1M, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one, eq_add_of_sub_eq hsub,
        add_comm])
    rw [ZMod.val_natCast_of_lt y.isLt, ZMod.val_natCast_of_lt (x + 1).isLt] at hv; exact Fin.ext hv
  have hcyc : (cycleGraph (k₁ + k₂)).Adj i j ↔ (b.val : ZMod M) - (a.val : ZMod M) = (k₁ : ZMod M) ∨
      (a.val : ZMod M) - (b.val : ZMod M) = (k₁ : ZMod M) := by
    have hadj_iff : (cycleGraph M).Adj i j ↔ j = i + 1 ∨ i = j + 1 :=
      ⟨TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj, fun h ↦
        h.elim (fun h1 ↦ h1 ▸ TauCeti.cycleGraph_adj_add_one (by omega) i)
          (fun h2 ↦ (h2 ▸ TauCeti.cycleGraph_adj_add_one (by omega) j).symm)⟩
    change (cycleGraph M).Adj i j ↔ _; rw [hadj_iff, hstep_zmod, hstep_zmod, ha_zmod, hb_zmod]
    have hmul_iff (z : ZMod M) : z = 1 ↔ (u : ZMod M) * z = (k₁ : ZMod M) := by
      rw [← hu_coe]
      exact ⟨fun hz ↦ by rw [hz, mul_one], fun hz ↦ Units.mul_right_inj u |>.mp (by simpa using hz)⟩
    rw [hmul_iff ((j.val : ZMod M) - (i.val : ZMod M)),
      hmul_iff ((i.val : ZMod M) - (j.val : ZMod M)), mul_sub, mul_sub]
  rw [hcyc]; change (toeplitzGraph M ({k₁, k₂} : Set ℕ)).Adj a b ↔ _; rw [toeplitzGraph_adj]
  have hab_lt {x y : Fin M} (hxy : x < y) : Int.natAbs ((x : ℤ) - (y : ℤ)) ∈ ({k₁, k₂} : Set ℕ) ↔
      (y.val : ZMod M) - (x.val : ZMod M) = (k₁ : ZMod M) ∨
        (x.val : ZMod M) - (y.val : ZMod M) = (k₁ : ZMod M) := by
    have hd_lt : y.val - x.val < M := by omega
    rw [show (x.val : ZMod M) - (y.val : ZMod M) = (k₁ : ZMod M) ↔
        (y.val : ZMod M) - (x.val : ZMod M) = (k₂ : ZMod M) by
      rw [hk₂_zmod, ← neg_sub (y.val : ZMod M) (x.val : ZMod M), neg_eq_iff_eq_neg],
      ← Nat.cast_sub hxy.le, show Int.natAbs ((x : ℤ) - (y : ℤ)) = y.val - x.val by omega,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    have hcast_eq {c : ℕ} (hc : c < M) : ((y.val - x.val : ℕ) : ZMod M) = c ↔ y.val - x.val = c :=
      ⟨fun h ↦ by
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt hd_lt, ZMod.val_natCast_of_lt hc] at hv, fun h ↦ h ▸ rfl⟩
    rw [hcast_eq (by omega : k₁ < M), hcast_eq (by omega : k₂ < M)]
  rcases lt_trichotomy a b with hlt | hab | hgt
  · simp only [ne_eq, hlt.ne, not_false_eq_true, true_and]; exact hab_lt hlt
  · rw [hab]; simp only [ne_self_iff_false, false_and, sub_self, or_self, false_iff]
    intro h0; have hv := congrArg ZMod.val h0.symm
    rw [ZMod.val_natCast_of_lt (by omega : k₁ < M), ZMod.val_zero] at hv; omega
  · simp only [ne_eq, hgt.ne', not_false_eq_true, true_and]
    rw [show Int.natAbs ((a : ℤ) - (b : ℤ)) = Int.natAbs ((b : ℤ) - (a : ℤ)) by
      rw [← Int.natAbs_neg]; ring_nf, hab_lt hgt, or_comm]

/-- Explicit induced graph embedding of `cycleGraph ((t₁ + t₂) / Nat.gcd t₁ t₂)` into
`toeplitzGraph n ({t₁, t₂} : Set ℕ)` for `1 ≤ t₁ < t₂`, `t₁ + t₂ ≤ n`, and `t₂ ≠ 2 * t₁`. -/
@[expose] def toeplitzPairCycleEmbedding {n t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (hlt : t₁ < t₂)
    (hsum : t₁ + t₂ ≤ n) (hne : t₂ ≠ 2 * t₁) :
    cycleGraph ((t₁ + t₂) / Nat.gcd t₁ t₂) ↪g toeplitzGraph n ({t₁, t₂} : Set ℕ) where
  toFun i := ⟨(((t₁ / t₁.gcd t₂) * i.val) % ((t₁ + t₂) / t₁.gcd t₂)) * t₁.gcd t₂, by
    have hd : 0 < t₁.gcd t₂ := Nat.gcd_pos_of_pos_left t₂ ht₁
    have hL_pos := lt_of_lt_of_le (by decide : 0 < 4)
      (four_le_div_gcd_of_lt_of_ne_two_mul ht₁ hlt hne)
    have hmul_le := (Nat.mul_le_mul_right (t₁.gcd t₂)
      (Nat.succ_le_of_lt (Nat.mod_lt ((t₁ / t₁.gcd t₂) * i.val) hL_pos))).trans
      (Nat.div_mul_le_self (t₁ + t₂) (t₁.gcd t₂))
    rw [Nat.succ_mul] at hmul_le; omega⟩
  inj' i j hij := by
    have hd : 0 < t₁.gcd t₂ := Nat.gcd_pos_of_pos_left t₂ ht₁
    have hcop := add_div_gcd_eq (t₂ := t₂) ht₁ ▸
      Nat.coprime_self_add_right.mpr (Nat.coprime_div_gcd_div_gcd hd)
    have hmeq : i.val ≡ j.val [MOD (t₁ + t₂) / t₁.gcd t₂] := Nat.ModEq.cancel_left_of_coprime
      hcop.symm (Nat.eq_of_mul_eq_mul_right hd (congrArg Fin.val hij))
    rw [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmeq; exact Fin.ext hmeq
  map_rel_iff' {i j} := by
    let d := Nat.gcd t₁ t₂; have hd : 0 < d := Nat.gcd_pos_of_pos_left t₂ ht₁
    have ht₁_eq := Nat.div_mul_cancel (Nat.gcd_dvd_left t₁ t₂)
    have ht₂_eq := Nat.div_mul_cancel (Nat.gcd_dvd_right t₁ t₂)
    have hL_eq : (t₁ + t₂) / d = t₁ / d + t₂ / d := add_div_gcd_eq ht₁
    have hk₁ := Nat.div_pos (Nat.gcd_le_left t₂ ht₁) hd
    have hk₂ := Nat.div_pos (Nat.gcd_le_right t₁ (by omega)) hd
    have hL4 := hL_eq ▸ four_le_div_gcd_of_lt_of_ne_two_mul ht₁ hlt hne
    have hcop := Nat.coprime_self_add_right.mpr (Nat.coprime_div_gcd_div_gcd hd)
    let r₁ := ((t₁ / d) * i.val) % ((t₁ + t₂) / d); let r₂ := ((t₁ / d) * j.val) % ((t₁ + t₂) / d)
    have hmul_eq {m c : ℕ} (hc : (c / d) * d = c) : m * d = c ↔ m = c / d :=
      ⟨fun h ↦ Nat.eq_of_mul_eq_mul_right hd (h.trans hc.symm), fun h ↦ by rw [h, hc]⟩
    have hscale (hr₁ : r₁ * d < n) (hr₂ : r₂ * d < n) :
        (toeplitzGraph n ({t₁, t₂} : Set ℕ)).Adj ⟨r₁ * d, hr₁⟩ ⟨r₂ * d, hr₂⟩ ↔
        (toeplitzGraph ((t₁ + t₂) / d) ({t₁ / d, t₂ / d} : Set ℕ)).Adj
          ⟨r₁, Nat.mod_lt _ (by omega)⟩ ⟨r₂, Nat.mod_lt _ (by omega)⟩ := by
      simp only [toeplitzGraph_adj, ne_eq, Fin.ext_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [Nat.mul_left_inj hd.ne',
        show Int.natAbs (((r₁ * d : ℕ) : ℤ) - (r₂ * d : ℕ)) = Int.natAbs ((r₁ : ℤ) - r₂) * d by
          rw [show ((r₁ * d : ℕ) : ℤ) - (r₂ * d : ℕ) = ((r₁ : ℤ) - r₂) * d by push_cast; ring,
            Int.natAbs_mul, Int.natAbs_natCast],
        hmul_eq ht₁_eq, hmul_eq ht₂_eq]
    change (toeplitzGraph n ({t₁, t₂} : Set ℕ)).Adj ⟨r₁ * d, _⟩ ⟨r₂ * d, _⟩ ↔ _
    rw [hscale]; exact coprime_pair_cycle_adj_iff hL_eq hk₁ hk₂ hL4 hcop i j

theorem toeplitzPairCycleEmbedding_def {n t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (hlt : t₁ < t₂)
    (hsum : t₁ + t₂ ≤ n) (hne : t₂ ≠ 2 * t₁) (i : Fin ((t₁ + t₂) / t₁.gcd t₂)) :
    (toeplitzPairCycleEmbedding ht₁ hlt hsum hne i).val =
      (((t₁ / t₁.gcd t₂) * i.val) % ((t₁ + t₂) / t₁.gcd t₂)) * t₁.gcd t₂ := rfl

@[scoped simp, grind =] theorem toeplitzPairCycleEmbedding_apply {n t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁)
    (hlt : t₁ < t₂) (hsum : t₁ + t₂ ≤ n) (hne : t₂ ≠ 2 * t₁) (i : Fin ((t₁ + t₂) / t₁.gcd t₂)) :
    (toeplitzPairCycleEmbedding ht₁ hlt hsum hne i).val =
      (((t₁ / t₁.gcd t₂) * i.val) % ((t₁ + t₂) / t₁.gcd t₂)) * t₁.gcd t₂ := rfl

/-- Induced hole of length `(t₁ + t₂) / Nat.gcd t₁ t₂` in `toeplitzGraph n ({t₁, t₂} : Set ℕ)`. -/
theorem hasInducedCycle_toeplitzGraph_pair {n t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (hlt : t₁ < t₂)
    (hsum : t₁ + t₂ ≤ n) (hne : t₂ ≠ 2 * t₁) :
    (toeplitzGraph n ({t₁, t₂} : Set ℕ)).HasInducedCycle ((t₁ + t₂) / Nat.gcd t₁ t₂) :=
  ⟨toeplitzPairCycleEmbedding ht₁ hlt hsum hne⟩

private lemma exists_walk_isCycle_isChordless_of_embedding {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (hL : 3 ≤ L) (f : cycleGraph L ↪g G) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.IsChordless ∧ c.length = L := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 3 := ⟨L - 3, by omega⟩
  have hmem_add_one (x : Fin (m + 3)) : s(x, x + 1) ∈ (cycleGraph.cycle m).edges := by
    rw [Walk.mk_mem_edges_iff_exists]
    have hget (k : ℕ) (hk : k ≤ m + 3) : ((cycleGraph.cycle m).getVert k).val =
        (m + 3 - k) % (m + 3) := congrArg Fin.val (cycleGraph.getVert_cycle hk)
    have h1 : (1 : Fin (m + 3)).val = 1 := by simp
    by_cases hxlast : x.val = m + 2
    · refine ⟨0, by simp, Sym2.eq_iff.2 (.inr ⟨?_, ?_⟩)⟩ <;> apply Fin.ext
      · rw [hget 0 (by omega), Fin.val_add, hxlast, h1, show m + 2 + 1 = m + 3 by omega]; rfl
      · rw [hget 1 (by omega), hxlast, show m + 3 - 1 = m + 2 by omega, Nat.mod_eq_of_lt (by omega)]
    · refine ⟨m + 2 - x.val, by simp; omega, Sym2.eq_iff.2 (.inr ⟨?_, ?_⟩)⟩ <;> apply Fin.ext
      · rw [hget _ (by omega), Fin.val_add, h1, show m + 3 - (m + 2 - x.val) = x.val + 1 by omega]
      · rw [hget _ (by omega), show m + 3 - (m + 2 - x.val + 1) = x.val by omega,
          Nat.mod_eq_of_lt x.isLt]
  refine ⟨f 0, (cycleGraph.cycle m).map f.toHom, cycleGraph.isCycle_cycle.map f.injective, ?_,
    by simp⟩
  rw [Walk.isChordless_iff_forall_mem_edges]; simp only [Walk.support_map, Walk.edges_map,
    List.mem_map]
  rintro _ _ ⟨x, _, rfl⟩ ⟨y, _, rfl⟩ hadj; refine ⟨s(x, y), ?_, rfl⟩
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (f.map_adj_iff.mp hadj) with rfl | rfl
  exacts [hmem_add_one x, Sym2.eq_swap ▸ hmem_add_one y]

/-- Chordless-walk formulation of the two-jump Toeplitz hole lemma. -/
theorem exists_isCycle_isChordless_toeplitzGraph_pair {n t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (hlt : t₁ < t₂)
    (hsum : t₁ + t₂ ≤ n) (hne : t₂ ≠ 2 * t₁) :
    ∃ (u : Fin n) (c : (toeplitzGraph n ({t₁, t₂} : Set ℕ)).Walk u u),
      c.IsCycle ∧ c.IsChordless ∧ c.length = (t₁ + t₂) / Nat.gcd t₁ t₂ :=
  exists_walk_isCycle_isChordless_of_embedding
    (le_trans (by decide : 3 ≤ 4) (four_le_div_gcd_of_lt_of_ne_two_mul ht₁ hlt hne))
    (toeplitzPairCycleEmbedding ht₁ hlt hsum hne)

private lemma range_fin_two (t : Fin 2 → ℕ) : Set.range t = ({t 0, t 1} : Set ℕ) := by
  ext x; simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩

/-- `Fin 2` jump-sequence specialization of `hasInducedCycle_toeplitzGraph_pair`. -/
theorem hasInducedCycle_toeplitzGraph_fin_two {n : ℕ} {t : Fin 2 → ℕ} (ht_mono : StrictMono t)
    (ht1 : ∀ i, 1 ≤ t i) (hsum : t 0 + t 1 ≤ n) (hne : t 1 ≠ 2 * t 0) :
    (toeplitzGraph n (Set.range t)).HasInducedCycle ((t 0 + t 1) / Nat.gcd (t 0) (t 1)) :=
  range_fin_two t ▸ hasInducedCycle_toeplitzGraph_pair (ht1 0) (ht_mono (by decide)) hsum hne

/-- `Fin 2` jump-sequence specialization of `exists_isCycle_isChordless_toeplitzGraph_pair`. -/
theorem exists_isCycle_isChordless_toeplitzGraph_fin_two {n : ℕ} {t : Fin 2 → ℕ}
    (ht_mono : StrictMono t) (ht1 : ∀ i, 1 ≤ t i) (hsum : t 0 + t 1 ≤ n) (hne : t 1 ≠ 2 * t 0) :
    ∃ (u : Fin n) (c : (toeplitzGraph n (Set.range t)).Walk u u),
      c.IsCycle ∧ c.IsChordless ∧ c.length = (t 0 + t 1) / Nat.gcd (t 0) (t 1) :=
  range_fin_two t ▸ exists_isCycle_isChordless_toeplitzGraph_pair (ht1 0) (ht_mono (by decide))
    hsum hne

/-! ### 3. Characterization of Chordal and Interval Toeplitz Graphs -/

private lemma mem_sub_or_add_of_isChordal {n : ℕ} {B : Set ℕ} (hG : (toeplitzGraph n B).IsChordal)
    {a b : ℕ} (haB : a ∈ B) (hbB : b ∈ B) (ha1 : 1 ≤ a) (hab : a < b) (hsum : a + b < n) :
    b - a ∈ B ∨ a + b ∈ B := by
  by_contra hnor; push Not at hnor; obtain ⟨hsub_not, hadd_not⟩ := hnor
  let v₀ : Fin n := ⟨0, by omega⟩; let v₁ : Fin n := ⟨a, by omega⟩
  let v₂ : Fin n := ⟨a + b, by omega⟩; let v₃ : Fin n := ⟨b, by omega⟩
  have h01 : (toeplitzGraph n B).Adj v₀ v₁ := toeplitzGraph_adj.mpr
    ⟨by simp [v₀, v₁, Fin.ext_iff]; omega, (show Int.natAbs ((0 : ℤ) - a) = a by omega) ▸ haB⟩
  have h12 : (toeplitzGraph n B).Adj v₁ v₂ := toeplitzGraph_adj.mpr ⟨by
    simp [v₁, v₂, Fin.ext_iff]; omega, (show Int.natAbs ((a : ℤ) - (a + b : ℕ)) = b by omega) ▸ hbB⟩
  have h23 : (toeplitzGraph n B).Adj v₂ v₃ := toeplitzGraph_adj.mpr ⟨by
    simp [v₂, v₃, Fin.ext_iff]; omega, (show Int.natAbs (((a + b : ℕ) : ℤ) - b) = a by omega) ▸ haB⟩
  have h30 : (toeplitzGraph n B).Adj v₃ v₀ := toeplitzGraph_adj.mpr
    ⟨by simp [v₃, v₀, Fin.ext_iff]; omega, (show Int.natAbs ((b : ℤ) - 0) = b by omega) ▸ hbB⟩
  have hn02 : ¬ (toeplitzGraph n B).Adj v₀ v₂ := fun h ↦ hadd_not
    ((show Int.natAbs ((v₀ : ℤ) - (v₂ : ℤ)) = a + b by
      change Int.natAbs ((0 : ℤ) - ((a + b : ℕ) : ℤ)) = a + b; omega) ▸ (toeplitzGraph_adj.mp h).2)
  have hn13 : ¬ (toeplitzGraph n B).Adj v₁ v₃ := fun h ↦ hsub_not
    ((show Int.natAbs ((v₁ : ℤ) - (v₃ : ℤ)) = b - a by
      change Int.natAbs ((a : ℤ) - (b : ℤ)) = b - a; omega) ▸ (toeplitzGraph_adj.mp h).2)
  have hn20 := mt Adj.symm hn02; have hn31 := mt Adj.symm hn13
  let f : Fin 4 → Fin n | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃
  have hinj : Function.Injective f := fun i j hij ↦ by
    have hv := congrArg Fin.val hij
    fin_cases i <;> fin_cases j <;> dsimp only [f, v₀, v₁, v₂, v₃] at hv ⊢ <;> omega
  have hadj (i j : Fin 4) : (toeplitzGraph n B).Adj (f i) (f j) ↔ (cycleGraph 4).Adj i j := by
    by_cases hij : i = j
    · subst hij; simp
    · fin_cases i <;> fin_cases j <;> (try exact (hij rfl).elim) <;> dsimp [f] <;>
        simp only [h01, h01.symm, h12, h12.symm, h23, h23.symm, h30, h30.symm,
          hn02, hn20, hn13, hn31, true_iff, false_iff] <;> decide
  exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hG 4 le_rfl).false
    ⟨⟨f, hinj⟩, hadj _ _⟩

private lemma strictMono_eq_of_range_subset {m : ℕ} {f g : Fin m → ℕ} (hf : StrictMono f)
    (hg : StrictMono g) (hsub : Set.range f ⊆ Set.range g) : f = g := by
  have hfin_sub : Finset.univ.image f ⊆ Finset.univ.image g := fun x hx ↦ by
    simpa using hsub (by simpa using hx)
  have hcard : (Finset.univ.image g).card ≤ (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ hf.injective,
      Finset.card_image_of_injective _ hg.injective]
  exact (hf.range_inj_of_wellFoundedLT hg).mp <| by
    simpa using congrArg (fun s : Finset ℕ ↦ (s : Set ℕ))
      (Finset.eq_of_subset_of_card_le hfin_sub hcard)

private lemma strictMono_sub_rev {k M N m : ℕ} {t : Fin k → ℕ} (ht_mono : StrictMono t)
    (hM : M < k) (hmN : m ≤ N + 1) (hNM : N ≤ M) :
    StrictMono (fun i : Fin m ↦ t ⟨M, hM⟩ - t ⟨N - i.val, by omega⟩) := fun a b hab ↦ by
  have hlt := ht_mono (a := ⟨N - b.val, by omega⟩) (b := ⟨N - a.val, by omega⟩)
    (Fin.mk_lt_mk.mpr (by have : a.val < b.val := hab; omega))
  have hle := ht_mono.monotone (a := ⟨N - a.val, by omega⟩) (b := ⟨M, hM⟩)
    (Fin.mk_le_mk.mpr (by omega))
  dsimp only; omega

private lemma eq_two_mul_of_isChordal_pair {n t₀ t₁ : ℕ} (ht₀ : 1 ≤ t₀) (hlt : t₀ < t₁)
    (hsum : t₀ + t₁ ≤ n) (hG : (toeplitzGraph n ({t₀, t₁} : Set ℕ)).IsChordal) : t₁ = 2 * t₀ := by
  by_contra hne; exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hG _
    (four_le_div_gcd_of_lt_of_ne_two_mul ht₀ hlt hne)).false
    (toeplitzPairCycleEmbedding ht₀ hlt hsum hne)

private lemma eq_mul_of_isChordal_four_le {n k : ℕ} (hk : 4 ≤ k) {t : Fin k → ℕ}
    (ht_mono : StrictMono t) (ht1 : ∀ i, 1 ≤ t i)
    (hsum : t ⟨k - 2, by omega⟩ + t ⟨k - 1, by omega⟩ ≤ n)
    (hG : (toeplitzGraph n (Set.range t)).IsChordal) :
    ∀ i : Fin k, t i = (i.val + 1) * t ⟨0, by omega⟩ := by
  have hlt_mk {a b : ℕ} (hab : a < b) (ha : a < k) (hb : b < k) : t ⟨a, ha⟩ < t ⟨b, hb⟩ :=
    ht_mono (Fin.mk_lt_mk.mpr hab)
  have hle_mk {a b : ℕ} (hab : a ≤ b) (ha : a < k) (hb : b < k) : t ⟨a, ha⟩ ≤ t ⟨b, hb⟩ :=
    ht_mono.monotone (Fin.mk_le_mk.mpr hab)
  have hmax (r : Fin k) : t r ≤ t ⟨k - 1, by omega⟩ :=
    ht_mono.monotone (Fin.le_def.mpr (by simp; omega))
  have hmin (r : Fin k) : t ⟨0, by omega⟩ ≤ t r := ht_mono.monotone (Fin.le_def.mpr (Nat.zero_le _))
  have hsub_mem_lt (j : Fin k) (hj : j.val < k - 2) : t ⟨k - 1, by omega⟩ - t j ∈ Set.range t := by
    have hlt_pen := ht_mono (a := j) (b := ⟨k - 2, by omega⟩) (Fin.lt_def.mpr (by simpa using hj))
    rcases mem_sub_or_add_of_isChordal hG ⟨j, rfl⟩ ⟨⟨k - 1, by omega⟩, rfl⟩ (ht1 j)
      (ht_mono (Fin.lt_def.mpr (by simp; omega))) (by omega) with hmem | ⟨r, hr⟩
    exacts [hmem, by have := hmax r; have := ht1 j; omega]
  have hsub_pen_mem : t ⟨k - 1, by omega⟩ - t ⟨k - 2, by omega⟩ ∈ Set.range t := by
    by_contra hnot
    let f₀ : Fin (k - 2) → ℕ := fun i ↦ t ⟨k - 1, by omega⟩ - t ⟨k - 3 - i.val, by omega⟩
    have hfg₀ : f₀ = fun i ↦ t ⟨i.val, by omega⟩ := strictMono_eq_of_range_subset
      (strictMono_sub_rev ht_mono (by omega) (by omega) (by omega))
      (fun a b hab ↦ hlt_mk hab (by omega) (by omega)) fun x ⟨i, hi⟩ ↦ by
        subst hi; obtain ⟨r, hr⟩ := hsub_mem_lt ⟨k - 3 - i.val, by omega⟩ (by simp; omega)
        have := ht1 ⟨k - 3 - i.val, by omega⟩; have := hmax ⟨k - 3 - i.val, by omega⟩
        have hr_lt := Fin.lt_def.mp (ht_mono.lt_iff_lt.mp (show t r < t ⟨k - 1, by omega⟩ by omega))
        refine ⟨⟨r.val, lt_of_le_of_ne (by omega) fun hv ↦ hnot ?_⟩, hr⟩
        rw [show r = ⟨k - 2, by omega⟩ from Fin.ext (by simpa using hv)] at hr
        exact (show t ⟨k - 1, by omega⟩ - t ⟨k - 2, by omega⟩ = t ⟨k - 3 - i.val, by omega⟩ by
          omega) ▸ ⟨_, rfl⟩
    have hlast_eq : t ⟨k - 1, by omega⟩ = t ⟨k - 3, by omega⟩ + t ⟨0, by omega⟩ := by
      have hev := congrFun hfg₀ ⟨k - 3, by omega⟩
      dsimp only [f₀] at hev; simp only [Nat.sub_self] at hev; have := hmax ⟨0, by omega⟩; omega
    have hant_lt_pen := hlt_mk (a := k - 3) (b := k - 2) (by omega) (by omega) (by omega)
    have := hlt_mk (a := k - 2) (b := k - 1) (by omega) (by omega) (by omega)
    have := hlt_mk (a := 0) (b := k - 2) (by omega) (by omega) (by omega)
    rcases mem_sub_or_add_of_isChordal hG ⟨⟨k - 3, by omega⟩, rfl⟩ ⟨⟨k - 2, by omega⟩, rfl⟩
      (ht1 _) hant_lt_pen (by omega) with ⟨r, hr⟩ | ⟨r, hr⟩
    exacts [by have := hmin r; omega, by have := hmax r; omega]
  let f₁ : Fin (k - 1) → ℕ := fun i ↦ t ⟨k - 1, by omega⟩ - t ⟨k - 2 - i.val, by omega⟩
  have hfg₁ : f₁ = fun i ↦ t ⟨i.val, by omega⟩ := strictMono_eq_of_range_subset
    (strictMono_sub_rev ht_mono (by omega) (by omega) (by omega))
    (fun a b hab ↦ hlt_mk hab (by omega) (by omega)) fun x ⟨i, hi⟩ ↦ by
      subst hi; obtain ⟨r, hr⟩ : t ⟨k - 1, by omega⟩ - t ⟨k - 2 - i.val, by omega⟩ ∈ Set.range t :=
        if hi0 : i.val = 0 then by simpa [hi0] using hsub_pen_mem
        else hsub_mem_lt ⟨k - 2 - i.val, by omega⟩ (by simp; omega)
      have := ht1 ⟨k - 2 - i.val, by omega⟩; have := hmax ⟨k - 2 - i.val, by omega⟩
      exact ⟨⟨r.val, Fin.lt_def.mp (ht_mono.lt_iff_lt.mp (show t r < t ⟨k - 1, by omega⟩ by
        omega))⟩, hr⟩
  have hchord1 (m : ℕ) (hm : m < k - 1) :
      t ⟨k - 1, by omega⟩ = t ⟨m, by omega⟩ + t ⟨k - 2 - m, by omega⟩ := by
    have hev := congrFun hfg₁ ⟨m, hm⟩; dsimp only [f₁] at hev; have := hmax ⟨k - 2 - m, by omega⟩
    omega
  have hlast_0 : t ⟨k - 1, by omega⟩ = t ⟨0, by omega⟩ + t ⟨k - 2, by omega⟩ := by
    simpa using hchord1 0 (by omega)
  have hlast_1 : t ⟨k - 1, by omega⟩ = t ⟨1, by omega⟩ + t ⟨k - 3, by omega⟩ := by
    have h1 := hchord1 1 (by omega)
    rwa [show (⟨k - 2 - 1, by omega⟩ : Fin k) = ⟨k - 3, by omega⟩ from Fin.ext (by simp; omega)]
      at h1
  let f₂ : Fin (k - 3) → ℕ := fun i ↦ t ⟨k - 2, by omega⟩ - t ⟨k - 3 - i.val, by omega⟩
  have hfg₂ : f₂ = fun i ↦ t ⟨i.val, by omega⟩ := strictMono_eq_of_range_subset
    (strictMono_sub_rev ht_mono (by omega) (by omega) (by omega))
    (fun a b hab ↦ hlt_mk hab (by omega) (by omega)) fun x ⟨i, hi⟩ ↦ by
      subst hi; have hi_lt := i.isLt
      have hj_lt_pen := hlt_mk (a := k - 3 - i.val) (b := k - 2) (by omega) (by omega) (by omega)
      have := hlt_mk (a := k - 2) (b := k - 1) (by omega) (by omega) (by omega)
      have := hlt_mk (a := 0) (b := k - 3 - i.val) (by omega) (by omega) (by omega)
      have := hle_mk (a := 1) (b := k - 3 - i.val) (by omega) (by omega) (by omega)
      rcases mem_sub_or_add_of_isChordal hG ⟨⟨k - 3 - i.val, by omega⟩, rfl⟩
        ⟨⟨k - 2, by omega⟩, rfl⟩ (ht1 _) hj_lt_pen (by omega) with ⟨r, hr⟩ | ⟨r, hr⟩
      exacts [⟨⟨r.val, Fin.lt_def.mp (ht_mono.lt_iff_lt.mp
        (show t r < t ⟨k - 3, by omega⟩ by omega))⟩, hr⟩, by have := hmax r; omega]
  have hchord2 (m : ℕ) (hm : m ≤ k - 3) :
      t ⟨k - 2, by omega⟩ = t ⟨m, by omega⟩ + t ⟨k - 3 - m, by omega⟩ := by
    by_cases hm_lt : m < k - 3
    · have hev := congrFun hfg₂ ⟨m, hm_lt⟩; dsimp only [f₂] at hev
      have := hle_mk (a := k - 3 - m) (b := k - 2) (by omega) (by omega) (by omega); omega
    · have hm_eq : m = k - 3 := by omega
      subst hm_eq; have hev := congrFun hfg₂ ⟨0, by omega⟩; dsimp only [f₂] at hev
      have := hle_mk (a := k - 3) (b := k - 2) (by omega) (by omega) (by omega)
      simp only [Nat.sub_self] at hev ⊢
      rw [show (⟨k - 3 - 0, by omega⟩ : Fin k) = ⟨k - 3, by omega⟩ from rfl] at hev; omega
  have hstep (q : ℕ) (hq : q + 1 < k) : t ⟨q + 1, hq⟩ = t ⟨q, by omega⟩ + t ⟨0, by omega⟩ := by
    by_cases hq_pen : q = k - 2
    · subst hq_pen
      rw [show (⟨k - 2 + 1, hq⟩ : Fin k) = ⟨k - 1, by omega⟩ from Fin.ext (by simp; omega)]; omega
    · let m := k - 3 - q; have hc1 := hchord1 m (by omega); have hc2 := hchord2 m (by omega)
      have hm1 : (⟨k - 2 - m, by omega⟩ : Fin k) = ⟨q + 1, hq⟩ := Fin.ext (by simp [m]; omega)
      have hm2 : (⟨k - 3 - m, by omega⟩ : Fin k) = ⟨q, by omega⟩ := Fin.ext (by simp [m]; omega)
      rw [hm1] at hc1; rw [hm2] at hc2; omega
  rintro ⟨q, hq⟩; induction q with
  | zero => simp
  | succ q ih => rw [hstep q hq, ih (by omega)]; ring

/-- If `toeplitzGraph n (Set.range t)` is chordal (`2 ≤ k`, `t ⟨k - 2, _⟩ + t ⟨k - 1, _⟩ ≤ n`),
`t i = (i.val + 1) * t ⟨0, _⟩`. -/
theorem eq_mul_of_isChordal_toeplitzGraph_range {n k : ℕ} (hk : 2 ≤ k) {t : Fin k → ℕ}
    (ht_mono : StrictMono t) (ht1 : ∀ i, 1 ≤ t i)
    (hsum : t ⟨k - 2, by omega⟩ + t ⟨k - 1, by omega⟩ ≤ n)
    (hG : (toeplitzGraph n (Set.range t)).IsChordal) :
    ∀ i : Fin k, t i = (i.val + 1) * t ⟨0, by omega⟩ := by
  by_cases hk2 : k = 2
  · subst hk2; rw [range_fin_two] at hG
    have ht1_eq := eq_two_mul_of_isChordal_pair (ht1 0)
      (ht_mono (by decide : (0 : Fin 2) < 1)) hsum hG
    intro i; fin_cases i; exacts [by simp, by simpa using ht1_eq]
  · by_cases hk3 : k = 3
    · subst hk3
      have hr : Set.range t = ({t 0, t 1, t 2} : Set ℕ) := by
        ext x; simp [Fin.exists_fin_succ]; tauto
      have h01 := ht_mono (by decide : (0 : Fin 3) < 1)
      have h12 := ht_mono (by decide : (1 : Fin 3) < 2)
      have h0_pos : 1 ≤ t 0 := ht1 0; change t 1 + t 2 ≤ n at hsum
      have hc01 := mem_sub_or_add_of_isChordal hG ⟨0, rfl⟩ ⟨1, rfl⟩ h0_pos h01 (by omega)
      have hc02 := mem_sub_or_add_of_isChordal hG ⟨0, rfl⟩ ⟨2, rfl⟩ h0_pos (h01.trans h12)
        (by omega)
      rw [hr] at hc01 hc02 hG; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc01 hc02
      rcases (show t 1 = 2 * t 0 ∨ t 2 = t 0 + t 1 by omega) with h1_mul | h2_add
      · have h2_mul : t 2 = 3 * t 0 := by omega
        intro i; fin_cases i; exacts [by simp, by simpa using h1_mul, by simpa using h2_mul]
      · have hle_n : t 0 + t 1 ≤ n := by omega
        let emb : toeplitzGraph (t 0 + t 1) ({t 0, t 1} : Set ℕ) ↪g
            toeplitzGraph n ({t 0, t 1, t 2} : Set ℕ) :=
          { toFun := Fin.castLE hle_n, inj' := Fin.castLE_injective hle_n
            map_rel_iff' := fun {u v} ↦ by
              change (toeplitzGraph n ({t 0, t 1, t 2} : Set ℕ)).Adj
                (Fin.castLE hle_n u) (Fin.castLE hle_n v) ↔ _
              simp only [toeplitzGraph_adj, ne_eq, Fin.ext_iff, Fin.val_castLE, Set.mem_insert_iff,
                Set.mem_singleton_iff]
              refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ h.imp id Or.inl⟩
              rcases h with h0 | h1 | h2; exacts [.inl h0, .inr h1, by
                have := u.isLt; have := v.isLt; omega] }
        have h1_mul := eq_two_mul_of_isChordal_pair h0_pos h01 le_rfl (emb.isChordal hG)
        intro i; fin_cases i
        exacts [by simp, by simpa using h1_mul, by change t 2 = (2 + 1) * t 0; omega]
    · exact eq_mul_of_isChordal_four_le (by omega) ht_mono ht1 hsum hG

/-- Equivalent characterizations of chordal and interval Toeplitz graphs (`2 ≤ k`). -/
theorem tfae_isChordal_toeplitzGraph {n k : ℕ} (hk : 2 ≤ k) {t : Fin k → ℕ} (ht_mono : StrictMono t)
    (ht1 : ∀ i, 1 ≤ t i) (htn : ∀ i, t i < n)
    (hsum : t ⟨k - 2, by omega⟩ + t ⟨k - 1, by omega⟩ ≤ n) :
    [IsIntervalGraph (toeplitzGraph n (Set.range t)), (toeplitzGraph n (Set.range t)).IsChordal,
     ∀ i : Fin k, t i = (i.val + 1) * t ⟨0, by omega⟩,
     (toeplitzGraph n (Set.range t)).cliqueNum = k + 1].TFAE := by
  tfae_have 1 → 2 := IsIntervalGraph.isChordal
  tfae_have 2 → 3 := eq_mul_of_isChordal_toeplitzGraph_range hk ht_mono ht1 hsum
  tfae_have 3 → 1 := isIntervalGraph_toeplitzGraph_range_of_mul (ht1 ⟨0, by omega⟩)
  tfae_have 4 ↔ 3 := cliqueNum_toeplitzGraph_range_eq_iff (by omega) ht_mono ht1 htn
  tfae_finish

/-- Chordality characterization for `toeplitzGraph n (Set.range t)` (`2 ≤ k`). -/
theorem isChordal_toeplitzGraph_range_iff {n k : ℕ} (hk : 2 ≤ k) {t : Fin k → ℕ}
    (ht_mono : StrictMono t) (ht1 : ∀ i, 1 ≤ t i) (htn : ∀ i, t i < n)
    (hsum : t ⟨k - 2, by omega⟩ + t ⟨k - 1, by omega⟩ ≤ n) :
    (toeplitzGraph n (Set.range t)).IsChordal ↔ ∀ i : Fin k, t i = (i.val + 1) * t ⟨0, by omega⟩ :=
  (tfae_isChordal_toeplitzGraph hk ht_mono ht1 htn hsum).out 2 3

/-- Interval-graph characterization for `toeplitzGraph n (Set.range t)` (`2 ≤ k`). -/
theorem isIntervalGraph_toeplitzGraph_range_iff {n k : ℕ} (hk : 2 ≤ k) {t : Fin k → ℕ}
    (ht_mono : StrictMono t) (ht1 : ∀ i, 1 ≤ t i) (htn : ∀ i, t i < n)
    (hsum : t ⟨k - 2, by omega⟩ + t ⟨k - 1, by omega⟩ ≤ n) :
    IsIntervalGraph (toeplitzGraph n (Set.range t)) ↔
      ∀ i : Fin k, t i = (i.val + 1) * t ⟨0, by omega⟩ :=
  (tfae_isChordal_toeplitzGraph hk ht_mono ht1 htn hsum).out 1 3

/-- Every single-jump Toeplitz graph (`t : Fin 1 → ℕ`, `1 ≤ t 0`) is an interval graph. -/
theorem isIntervalGraph_toeplitzGraph_fin_one {n : ℕ} {t : Fin 1 → ℕ} (ht0 : 1 ≤ t 0) :
    IsIntervalGraph (toeplitzGraph n (Set.range t)) :=
  isIntervalGraph_toeplitzGraph_range_of_mul ht0 fun i ↦ by fin_cases i; simp

/-- Every single-jump Toeplitz graph (`t : Fin 1 → ℕ`, `1 ≤ t 0`) is chordal. -/
theorem isChordal_toeplitzGraph_fin_one {n : ℕ} {t : Fin 1 → ℕ} (ht0 : 1 ≤ t 0) :
    (toeplitzGraph n (Set.range t)).IsChordal :=
  (isIntervalGraph_toeplitzGraph_fin_one ht0).isChordal

/-- Every single-jump Toeplitz graph (`t : Fin 1 → ℕ`, `1 ≤ t 0 < n`) has clique number `2`. -/
theorem cliqueNum_toeplitzGraph_fin_one {n : ℕ} {t : Fin 1 → ℕ} (ht0 : 1 ≤ t 0) (htn : t 0 < n) :
    (toeplitzGraph n (Set.range t)).cliqueNum = 2 :=
  (cliqueNum_toeplitzGraph_range_eq_iff (by decide : 0 < 1)
    (fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij) (fun i ↦ by fin_cases i; exact ht0)
    (fun i ↦ by fin_cases i; exact htn)).mpr fun i ↦ by fin_cases i; simp

/-! ### 4. Bipartite Perfection and Chromatic Number of Arithmetic-Progression Toeplitz Graphs -/

/-- Every bipartite simple graph on an arbitrary vertex type `V` is Berge-perfect (standard Lean
  axioms only). -/
theorem IsBipartite.isPerfect {V : Type*} {G : SimpleGraph V} (hG : G.IsBipartite) : G.IsPerfect :=
  PaperLib.SimpleGraph.Colorable.isPerfect_of_two hG

/-- Chromatic number `k + 1` of `toeplitzGraph n ((Finset.Icc 1 k).image (· * t))` (`k * t < n`). -/
theorem chromaticNumber_toeplitzGraph_mul {n t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) (hkt : k * t < n) :
    (toeplitzGraph n ((Finset.Icc 1 k).image (· * t) : Set ℕ)).chromaticNumber =
      ((k + 1 : ℕ) : ℕ∞) := by
  let seq : Fin k → ℕ := fun i ↦ (i.val + 1) * t
  have hmono : StrictMono seq := fun a b hab ↦
    Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hab 1) ht
  have hseq1 (i : Fin k) : 1 ≤ seq i := by simpa [seq] using Nat.mul_le_mul (by omega) ht
  have hseqn (i : Fin k) : seq i < n :=
    lt_of_le_of_lt (Nat.mul_le_mul_right t (by omega : i.val + 1 ≤ k)) hkt
  rw [(isChordal_toeplitzGraph_mul ht).chromaticNumber_eq_cliqueNum,
    (range_eq_image_Icc_mul fun _ ↦ rfl : Set.range seq = _).symm,
    (cliqueNum_toeplitzGraph_range_eq_iff hk hmono hseq1 hseqn).mpr fun i ↦ by simp [seq]]

/-- Range-indexed specialization of `chromaticNumber_toeplitzGraph_mul`. -/
theorem chromaticNumber_toeplitzGraph_range_of_mul {n k : ℕ} (hk : 0 < k) {t : Fin k → ℕ}
    (ht1 : ∀ i, 1 ≤ t i) (htn : ∀ i, t i < n) (hmul : ∀ i : Fin k, t i = (i.val + 1) * t ⟨0, hk⟩) :
    (toeplitzGraph n (Set.range t)).chromaticNumber = ((k + 1 : ℕ) : ℕ∞) := by
  rw [range_eq_image_Icc_mul hmul]; have hlast := htn ⟨k - 1, by omega⟩
  rw [hmul, show (⟨k - 1, _⟩ : Fin k).val + 1 = k by simp; omega] at hlast
  exact chromaticNumber_toeplitzGraph_mul (ht1 ⟨0, hk⟩) hk hlast

/-! ### 5. Characterization (under standard Lean axioms) of Perfect Two-Jump Toeplitz Graphs &
  Complement Corollary -/

/-- `2`-colorability of `toeplitzGraph n {t₁, t₂}` when `(t₁ + t₂) / t₁.gcd t₂` is even. -/
theorem colorable_two_toeplitzGraph_pair_of_even {n t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁)
    (heven : Even ((t₁ + t₂) / Nat.gcd t₁ t₂)) :
    (toeplitzGraph n ({t₁, t₂} : Set ℕ)).Colorable 2 := by
  have hd : 0 < t₁.gcd t₂ := Nat.gcd_pos_of_pos_left t₂ ht₁
  have ht₁_eq := Nat.div_mul_cancel (Nat.gcd_dvd_left t₁ t₂)
  have ht₂_eq := Nat.div_mul_cancel (Nat.gcd_dvd_right t₁ t₂)
  have hcop := Nat.coprime_div_gcd_div_gcd hd
  obtain ⟨r, hr⟩ := add_div_gcd_eq (t₂ := t₂) ht₁ ▸ heven
  have hnot_even : ¬ (t₁ / t₁.gcd t₂) % 2 = 0 := fun h0 ↦ by
    have h2gcd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0)
      (Nat.dvd_of_mod_eq_zero (show (t₂ / t₁.gcd t₂) % 2 = 0 by omega))
    rw [hcop.gcd_eq_one] at h2gcd; omega
  have hk₁_mod : (t₁ / t₁.gcd t₂) % 2 = 1 := by omega
  have hk₂_mod : (t₂ / t₁.gcd t₂) % 2 = 1 := by omega
  refine ⟨⟨fun u ↦ ⟨(u.val / t₁.gcd t₂) % 2, Nat.mod_lt _ (by decide)⟩, fun {u v} hadj heq ↦ ?_⟩⟩
  have hmod_eq := Fin.mk.inj heq
  have step {a b : Fin n} (hab : a ≤ b) (hm : Int.natAbs ((a : ℤ) - (b : ℤ)) ∈ ({t₁, t₂} : Set ℕ)) :
      (a.val / t₁.gcd t₂) % 2 ≠ (b.val / t₁.gcd t₂) % 2 := by
    rw [show Int.natAbs ((a : ℤ) - (b : ℤ)) = b.val - a.val by omega] at hm; rcases hm with h1 | h2
    · rw [show b.val = a.val + (t₁ / t₁.gcd t₂) * t₁.gcd t₂ by omega,
        Nat.add_mul_div_right _ _ hd]; omega
    · change b.val - a.val = t₂ at h2
      rw [show b.val = a.val + (t₂ / t₁.gcd t₂) * t₁.gcd t₂ by omega,
        Nat.add_mul_div_right _ _ hd]; omega
  rcases le_total u v with huv | hvu
  exacts [step huv (toeplitzGraph_adj.mp hadj).2 hmod_eq,
    step hvu (toeplitzGraph_adj.mp hadj.symm).2 hmod_eq.symm]

private lemma isChordal_toeplitzGraph_pair_two_mul {n t₁ : ℕ} (ht₁ : 1 ≤ t₁) :
    (toeplitzGraph n ({t₁, 2 * t₁} : Set ℕ)).IsChordal := by
  rw [show ({t₁, 2 * t₁} : Set ℕ) = ((Finset.Icc 1 2).image (· * t₁) : Set ℕ) by
    rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]; simp [one_mul]]
  exact isChordal_toeplitzGraph_mul ht₁

private lemma eq_two_mul_of_div_gcd_eq_three {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (hlt : t₁ < t₂)
    (h3 : (t₁ + t₂) / Nat.gcd t₁ t₂ = 3) : t₂ = 2 * t₁ := by
  by_contra hne; have := four_le_div_gcd_of_lt_of_ne_two_mul ht₁ hlt hne; omega

/-- Characterization (under standard Lean axioms) of perfection, weak perfection, and
  odd-hole-freeness on two-jump
Toeplitz graphs (`1 ≤ t₁ < t₂`, `t₁ + t₂ ≤ n`). -/
theorem tfae_isPerfect_toeplitzGraph_pair {n t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (hlt : t₁ < t₂)
    (hsum : t₁ + t₂ ≤ n) :
    [Even ((t₁ + t₂) / t₁.gcd t₂) ∨ (t₁ + t₂) / t₁.gcd t₂ = 3,
     ¬ PaperLib.SimpleGraph.HasOddHole (toeplitzGraph n ({t₁, t₂} : Set ℕ)),
     (toeplitzGraph n ({t₁, t₂} : Set ℕ)).IsPerfect,
     IsWeaklyPerfect (toeplitzGraph n ({t₁, t₂} : Set ℕ))].TFAE := by
  tfae_have 1 → 3 := fun h ↦ h.elim
    (fun heven ↦ PaperLib.SimpleGraph.Colorable.isPerfect_of_two
      (colorable_two_toeplitzGraph_pair_of_even ht₁ heven))
    (fun h3 ↦ eq_two_mul_of_div_gcd_eq_three ht₁ hlt h3 ▸
      (isChordal_toeplitzGraph_pair_two_mul ht₁).isPerfect)
  tfae_have 3 → 4 := IsPerfect.isWeaklyPerfect
  tfae_have 4 → 2 := fun hwp ↦ by
    let seq : Fin 2 → ℕ := ![t₁, t₂]; have hr : ({t₁, t₂} : Set ℕ) = _ := (range_fin_two seq).symm
    have hmono : StrictMono seq := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [seq]
    have hseq1 (i : Fin 2) : 1 ≤ seq i := by fin_cases i <;> simp [seq] <;> omega
    have hseqn (i : Fin 2) : seq i < n := by fin_cases i <;> simp [seq] <;> omega
    have hcl_le := hr ▸ cliqueNum_toeplitzGraph_range_le n seq
    by_cases hcl3 : (toeplitzGraph n ({t₁, t₂} : Set ℕ)).cliqueNum = 3
    · rw [show t₂ = 2 * t₁ by rw [hr] at hcl3; simpa [seq] using
        (cliqueNum_toeplitzGraph_range_eq_iff (by decide) hmono hseq1 hseqn).mp hcl3 1]
      exact (PaperLib.SimpleGraph.IsChordal.isBerge
        (isChordal_toeplitzGraph_pair_two_mul ht₁)).not_hasOddHole
    · have hchr : (toeplitzGraph n ({t₁, t₂} : Set ℕ)).chromaticNumber ≤ (2 : ℕ) :=
        isWeaklyPerfect_iff.mp hwp ▸ Nat.cast_le.mpr (by omega)
      exact (PaperLib.SimpleGraph.Colorable.isBerge_of_two
        (chromaticNumber_le_iff_colorable.mp hchr)).not_hasOddHole
  tfae_have 2 → 1 := fun hno ↦ by
    by_contra hnor; push Not at hnor; obtain ⟨hodd, hne3⟩ := hnor
    have hne_mul : t₂ ≠ 2 * t₁ := fun heq ↦ hne3 <| by
      subst heq; rw [Nat.gcd_eq_left (dvd_mul_left t₁ 2), show t₁ + 2 * t₁ = 3 * t₁ by ring,
        Nat.mul_div_cancel _ ht₁]
    have h4 := four_le_div_gcd_of_lt_of_ne_two_mul ht₁ hlt hne_mul
    exact hno (PaperLib.SimpleGraph.hasOddHole_iff.mpr ⟨_, hodd, by rcases hodd with ⟨_, _⟩; omega,
      ⟨toeplitzPairCycleEmbedding ht₁ hlt hsum hne_mul⟩⟩)
  tfae_finish

/-- Odd-hole-free characterization for `toeplitzGraph n ({t₁, t₂} : Set ℕ)`. -/
theorem not_hasOddHole_toeplitzGraph_pair_iff {n t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (hlt : t₁ < t₂)
    (hsum : t₁ + t₂ ≤ n) : ¬ PaperLib.SimpleGraph.HasOddHole (toeplitzGraph n ({t₁, t₂} : Set ℕ)) ↔
      Even ((t₁ + t₂) / t₁.gcd t₂) ∨ (t₁ + t₂) / t₁.gcd t₂ = 3 :=
  (tfae_isPerfect_toeplitzGraph_pair ht₁ hlt hsum).out 2 1

/-- Standard Lean axioms perfection characterization for `toeplitzGraph n ({t₁, t₂} : Set ℕ)`. -/
theorem isPerfect_toeplitzGraph_pair_iff {n t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (hlt : t₁ < t₂)
    (hsum : t₁ + t₂ ≤ n) : (toeplitzGraph n ({t₁, t₂} : Set ℕ)).IsPerfect ↔
      Even ((t₁ + t₂) / t₁.gcd t₂) ∨ (t₁ + t₂) / t₁.gcd t₂ = 3 :=
  (tfae_isPerfect_toeplitzGraph_pair ht₁ hlt hsum).out 3 1

/-- Weak-perfection characterization for `toeplitzGraph n ({t₁, t₂} : Set ℕ)`. -/
theorem isWeaklyPerfect_toeplitzGraph_pair_iff {n t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (hlt : t₁ < t₂)
    (hsum : t₁ + t₂ ≤ n) : IsWeaklyPerfect (toeplitzGraph n ({t₁, t₂} : Set ℕ)) ↔
      Even ((t₁ + t₂) / t₁.gcd t₂) ∨ (t₁ + t₂) / t₁.gcd t₂ = 3 :=
  (tfae_isPerfect_toeplitzGraph_pair ht₁ hlt hsum).out 4 1

/-- Equivalence of perfection and weak perfection on `toeplitzGraph n ({t₁, t₂} : Set ℕ)`. -/
theorem isPerfect_toeplitzGraph_pair_iff_isWeaklyPerfect {n t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁)
    (hlt : t₁ < t₂) (hsum : t₁ + t₂ ≤ n) : (toeplitzGraph n ({t₁, t₂} : Set ℕ)).IsPerfect ↔
      IsWeaklyPerfect (toeplitzGraph n ({t₁, t₂} : Set ℕ)) :=
  (tfae_isPerfect_toeplitzGraph_pair ht₁ hlt hsum).out 3 4

/-- `Fin 2` jump-sequence form of `tfae_isPerfect_toeplitzGraph_pair`. -/
theorem tfae_isPerfect_toeplitzGraph_fin_two {n : ℕ} {t : Fin 2 → ℕ} (ht_mono : StrictMono t)
    (ht0 : 1 ≤ t 0) (hsum : t 0 + t 1 ≤ n) :
    [Even ((t 0 + t 1) / Nat.gcd (t 0) (t 1)) ∨ (t 0 + t 1) / Nat.gcd (t 0) (t 1) = 3,
     ¬ PaperLib.SimpleGraph.HasOddHole (toeplitzGraph n (Set.range t)),
     (toeplitzGraph n (Set.range t)).IsPerfect,
     IsWeaklyPerfect (toeplitzGraph n (Set.range t))].TFAE :=
  range_fin_two t ▸ tfae_isPerfect_toeplitzGraph_pair ht0 (ht_mono (by decide)) hsum

/-- `Fin 2` jump-sequence form of `isPerfect_toeplitzGraph_pair_iff`. -/
theorem isPerfect_toeplitzGraph_fin_two_iff {n : ℕ} {t : Fin 2 → ℕ} (ht_mono : StrictMono t)
    (ht0 : 1 ≤ t 0) (hsum : t 0 + t 1 ≤ n) : (toeplitzGraph n (Set.range t)).IsPerfect ↔
      Even ((t 0 + t 1) / (t 0).gcd (t 1)) ∨ (t 0 + t 1) / (t 0).gcd (t 1) = 3 :=
  (tfae_isPerfect_toeplitzGraph_fin_two ht_mono ht0 hsum).out 3 1

/-- `(toeplitzGraph n {s₁, s₂})ᶜ = toeplitzGraph n (Finset.Icc 1 (n - 1) \ {s₁, s₂})`. -/
theorem compl_toeplitzGraph_pair (n s₁ s₂ : ℕ) : (toeplitzGraph n ({s₁, s₂} : Set ℕ))ᶜ =
    toeplitzGraph n ((Finset.Icc 1 (n - 1) \ {s₁, s₂} : Finset ℕ) : Set ℕ) := by
  rw [compl_toeplitzGraph, ← toeplitzGraph_inter_Icc n ({s₁, s₂} : Set ℕ)ᶜ]; congr 1; ext x
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_Icc, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton]; exact and_comm

private lemma isPerfect_compl_of_forall_indepNum {V : Type*} {K : SimpleGraph V}
    (h : ∀ (S : Set V) [Finite S], (K.induce S)ᶜ.Colorable (K.induce S).indepNum) :
    Kᶜ.IsPerfect := fun S hS ↦ by
  have : Finite S := hS.to_subtype
  rw [show Kᶜ.induce S = (K.induce S)ᶜ by ext a b; simp [Subtype.ext_iff],
    (K.induce S).cliqueNum_compl]
  exact le_antisymm (chromaticNumber_le_iff_colorable.mpr (h S))
    ((K.induce S).cliqueNum_compl ▸ (K.induce S)ᶜ.cliqueNum_le_chromaticNumber)

private lemma colorable_compl_indepNum_of_isChordal :
    ∀ n : ℕ, ∀ {W : Type*} [Fintype W] (M : SimpleGraph W),
      Fintype.card W = n → M.IsChordal → Mᶜ.Colorable M.indepNum := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ M hn hM; classical
    by_cases hempty : IsEmpty W
    · exact (colorable_zero_iff.mpr hempty).mono (Nat.zero_le _)
    · have : Nonempty W := not_isEmpty_iff.mp hempty; obtain ⟨v, hv⟩ := hM.exists_isSimplicial
      let C : Set W := insert v (M.neighborSet v); let U : Set W := Cᶜ
      have hC_cl : M.IsClique C := fun a ha b hb hne ↦ by
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        exacts [(hne rfl).elim, hb, ha.symm, hv ha hb hne]
      have hlt : Fintype.card U < n := hn ▸ Fintype.card_lt_of_injective_of_notMem (b := v)
        Subtype.val Subtype.coe_injective (fun ⟨u, hu⟩ ↦ u.2 (hu ▸ Set.mem_insert v _))
      obtain ⟨c'⟩ := ih (Fintype.card U) hlt (M.induce U) rfl (hM.induce U)
      have hcol1 : Mᶜ.Colorable ((M.induce U).indepNum + 1) :=
        ⟨Coloring.mk (fun w ↦ if hw : w ∈ U then (c' ⟨w, hw⟩).castSucc else Fin.last _)
          fun {x y} hxy ↦ by
            split_ifs with hx hy hy
            exacts [(Fin.castSucc_injective _).ne (c'.valid ⟨Subtype.coe_ne_coe.mp hxy.1, hxy.2⟩),
              (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne',
              (hxy.2 (hC_cl (Set.not_notMem.mp hx) (Set.not_notMem.mp hy) hxy.1)).elim]⟩
      obtain ⟨I, hI⟩ := (M.induce U).exists_isNIndepSet_indepNum
      let J : Finset W := insert v (I.map ⟨Subtype.val, Subtype.coe_injective⟩)
      have hv_not : v ∉ I.map ⟨Subtype.val, Subtype.coe_injective⟩ := fun h ↦ by
        obtain ⟨u, _, hu⟩ := Finset.mem_map.mp h; change u.1 = v at hu
        exact u.2 (by rw [hu]; exact Set.mem_insert v _)
      have hJ_ind : M.IsIndepSet (J : Set W) := fun a ha b hb hne hadj ↦ by
        simp only [J, Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk,
          Set.mem_insert_iff, Set.mem_image, Finset.mem_coe] at ha hb
        rcases ha with rfl | ⟨u₁, hu₁, rfl⟩ <;> rcases hb with rfl | ⟨u₂, hu₂, rfl⟩
        exacts [hne rfl, u₂.2 (Set.mem_insert_of_mem _ hadj),
          u₁.2 (Set.mem_insert_of_mem _ hadj.symm),
          hI.isIndepSet hu₁ hu₂ (Subtype.coe_ne_coe.mp hne) hadj]
      have hJ_le := hJ_ind.card_le_indepNum
      rw [Finset.card_insert_of_notMem hv_not, Finset.card_map, hI.card_eq] at hJ_le
      exact hcol1.mono (by omega)

private lemma colorable_compl_indepNum_of_colorable_two {W : Type*} [Finite W] {M : SimpleGraph W}
    (hM : M.Colorable 2) : Mᶜ.Colorable M.indepNum := by
  classical
  let _ : Fintype W := Fintype.ofFinite W; obtain ⟨c⟩ := hM
  let X := Finset.univ.filter fun w : W ↦ c w = 0; let Y := Finset.univ.filter fun w : W ↦ c w = 1
  have hY_ind : M.IsIndepSet (Y : Set W) := fun u hu v hv _ hadj ↦
    c.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  have hY_le := hY_ind.card_le_indepNum; let d := M.indepNum - Y.card
  let inlE : Y ↪ Y ⊕ Fin d := ⟨Sum.inl, Sum.inl_injective⟩
  let inrE : Fin d ↪ Y ⊕ Fin d := ⟨Sum.inr, Sum.inr_injective⟩
  let t : X → Finset (Y ⊕ Fin d) := fun x ↦
    (Finset.univ.filter fun y : Y ↦ M.Adj x.1 y.1).map inlE ∪ Finset.univ.map inrE
  have hHall (S : Finset X) : S.card ≤ (S.biUnion t).card := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩; · simp
    let NS : Finset Y := Finset.univ.filter fun y : Y ↦ ∃ x ∈ S, M.Adj x.1 y.1
    have hsub : NS.map inlE ∪ Finset.univ.map inrE ⊆ S.biUnion t := fun z hz ↦ by
      rw [Finset.mem_biUnion]; rcases Finset.mem_union.mp hz with hzL | hzR
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hzL
        obtain ⟨x, hxS, hxy⟩ := (Finset.mem_filter.mp hy).2
        exact ⟨x, hxS, Finset.mem_union_left _
          (Finset.mem_map.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy⟩, rfl⟩)⟩
      · exact ⟨x₀, hx₀, Finset.mem_union_right _ hzR⟩
    have hdisj_sum : Disjoint (NS.map inlE) (Finset.univ.map inrE) := Finset.disjoint_left.mpr
      fun _ hzL hzR ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hzL; obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp hzR
        exact Sum.inl_ne_inr hEq.symm
    have hbi_ge := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_sum, Finset.card_map, Finset.card_map, Finset.card_univ,
      Fintype.card_fin] at hbi_ge
    let YU : Finset W := (Finset.univ \ NS).image Subtype.val
    have hdisj_I : Disjoint (S.image Subtype.val) YU := Finset.disjoint_left.mpr fun _ hwX hwY ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hwX; obtain ⟨y, _, hyEq⟩ := Finset.mem_image.mp hwY
      have hx0 := (Finset.mem_filter.mp x.2).2; have hy1 := (Finset.mem_filter.mp y.2).2
      rw [← hyEq, hy1] at hx0; exact absurd hx0 (by decide)
    have hI_ind : M.IsIndepSet ((S.image Subtype.val ∪ YU : Finset W) : Set W) :=
      fun u hu v hv hne hadj ↦ by
        simp only [YU, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
          Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and] at hu hv
        rcases hu with ⟨x₁, hx₁, rfl⟩ | ⟨y₁, hy₁, rfl⟩ <;>
          rcases hv with ⟨x₂, hx₂, rfl⟩ | ⟨y₂, hy₂, rfl⟩
        exacts [c.valid hadj ((Finset.mem_filter.mp x₁.2).2.trans
          (Finset.mem_filter.mp x₂.2).2.symm),
          hy₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ y₂, x₁, hx₁, hadj⟩),
          hy₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ y₁, x₂, hx₂, hadj.symm⟩),
          hY_ind y₁.2 y₂.2 hne hadj]
    have hI_le := hI_ind.card_le_indepNum
    have hNS_le : NS.card ≤ Y.card := (Finset.card_le_univ NS).trans_eq (Fintype.card_coe Y)
    rw [Finset.card_union_of_disjoint hdisj_I,
      Finset.card_image_of_injective S Subtype.coe_injective,
      Finset.card_image_of_injective _ Subtype.coe_injective,
      Finset.card_sdiff_of_subset (Finset.subset_univ NS), Finset.card_univ,
      Fintype.card_coe] at hI_le; omega
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  have hadj_inl {x : X} {y : Y} (hxy : f x = Sum.inl y) : M.Adj x.1 y.1 := by
    have hm := hf_mem x; rw [hxy] at hm; simpa [t, inlE, inrE] using hm
  let e : Y ⊕ Fin d ≃ Fin M.indepNum := Fintype.equivFinOfCardEq (by simp; omega)
  have hc1 {w : W} (hw : c w ≠ 0) : w ∈ Y := Finset.mem_filter.mpr ⟨Finset.mem_univ w, by
    have := (c w).isLt; have : (c w).val ≠ 0 := fun h ↦ hw (Fin.ext h); exact Fin.ext (by omega)⟩
  refine ⟨Coloring.mk (fun w ↦ e (if hw : c w = 0
    then f ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
    else Sum.inl ⟨w, hc1 hw⟩)) fun {u v} huv hEq ↦ ?_⟩
  have hEq' := e.injective hEq; split_ifs at hEq' with hu hv hv
  exacts [huv.1 (congrArg Subtype.val (hf_inj hEq')), huv.2 (hadj_inl hEq'),
    huv.2 (hadj_inl hEq'.symm).symm, huv.1 (congrArg Subtype.val (Sum.inl.inj hEq'))]

/-- Standard Lean axioms perfection characterization for `(n - 3)`-jump Toeplitz complements. -/
theorem isPerfect_toeplitzGraph_sdiff_pair_iff {n s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hlt : s₁ < s₂)
    (hsum : s₁ + s₂ ≤ n) :
    (toeplitzGraph n ((Finset.Icc 1 (n - 1) \ {s₁, s₂} : Finset ℕ) : Set ℕ)).IsPerfect ↔
      Even ((s₁ + s₂) / s₁.gcd s₂) ∨ (s₁ + s₂) / s₁.gcd s₂ = 3 := by
  rw [← compl_toeplitzGraph_pair]; refine ⟨fun hP ↦ (not_hasOddHole_toeplitzGraph_pair_iff hs₁ hlt
    hsum).mp (by simpa only [compl_compl] using
      (PaperLib.SimpleGraph.IsPerfect.isBerge hP).not_hasOddHole_compl), fun h ↦
    h.elim (fun heven ↦ ?_) (fun h3 ↦ ?_)⟩
  · obtain ⟨c⟩ := colorable_two_toeplitzGraph_pair_of_even (n := n) hs₁ heven
    exact isPerfect_compl_of_forall_indepNum fun S _ ↦
      colorable_compl_indepNum_of_colorable_two ⟨c.comp (Embedding.induce S).toHom⟩
  · rw [eq_two_mul_of_div_gcd_eq_three hs₁ hlt h3]
    have hch := isChordal_toeplitzGraph_pair_two_mul (n := n) hs₁
    exact isPerfect_compl_of_forall_indepNum fun S _ ↦ by
      let _ : Fintype S := Fintype.ofFinite S
      exact colorable_compl_indepNum_of_isChordal _ _ rfl (hch.induce S)

/-- Range-indexed perfection characterization for `(n - 3)`-jump Toeplitz graphs. -/
theorem isPerfect_toeplitzGraph_range_sub_three_iff {n s₁ s₂ : ℕ} {t : Fin (n - 3) → ℕ}
    (himg : Finset.univ.image t = Finset.Icc 1 (n - 1) \ {s₁, s₂}) (hs₁ : 1 ≤ s₁) (hlt : s₁ < s₂)
    (hsum : s₁ + s₂ ≤ n) : (toeplitzGraph n (Set.range t)).IsPerfect ↔
      Even ((s₁ + s₂) / Nat.gcd s₁ s₂) ∨ (s₁ + s₂) / Nat.gcd s₁ s₂ = 3 := by
  rw [show Set.range t = ((Finset.univ.image t : Finset ℕ) : Set ℕ) by simp, himg]
  exact isPerfect_toeplitzGraph_sdiff_pair_iff hs₁ hlt hsum

/-- Range-indexed perfection characterization via `Finset.Icc 1 (n - 1) \ image t = {s₁, s₂}`. -/
theorem isPerfect_toeplitzGraph_range_of_sdiff_eq_pair_iff {n s₁ s₂ : ℕ} {t : Fin (n - 3) → ℕ}
    (ht1 : ∀ i, 1 ≤ t i) (htn : ∀ i, t i < n)
    (hs : Finset.Icc 1 (n - 1) \ Finset.univ.image t = {s₁, s₂}) (hlt : s₁ < s₂)
    (hsum : s₁ + s₂ ≤ n) : (toeplitzGraph n (Set.range t)).IsPerfect ↔
      Even ((s₁ + s₂) / Nat.gcd s₁ s₂) ∨ (s₁ + s₂) / Nat.gcd s₁ s₂ = 3 := by
  have hs₁ := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (hs ▸ Finset.mem_insert_self s₁ {s₂})).1).1
  refine (isPerfect_toeplitzGraph_range_sub_three_iff ?_ hs₁ hlt hsum)
  rw [← hs]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff,
    Finset.mem_Icc, not_and, Classical.not_not]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ ⟨⟨ht1 i, Nat.le_sub_one_of_lt (htn i)⟩, fun _ ↦ ⟨i, rfl⟩⟩,
    fun ⟨hx, h⟩ ↦ h hx⟩

/-! ### 6. Domain-Authentic Joint Non-Vacuity Witnesses -/

/-- $G_8\langle 2, 6 \rangle$ is Berge-perfect (`2 + 6 ≤ 8`, `(2 + 6) / gcd(2, 6) = 4` even). -/
theorem isPerfect_toeplitzGraph_eight_two_six : (toeplitzGraph 8 ({2, 6} : Set ℕ)).IsPerfect :=
  (isPerfect_toeplitzGraph_pair_iff (by decide) (by decide) (by decide)).mpr (.inl (by decide))

/-- $G_8\langle 2, 6 \rangle$ is weakly perfect. -/
theorem isWeaklyPerfect_toeplitzGraph_eight_two_six :
    IsWeaklyPerfect (toeplitzGraph 8 ({2, 6} : Set ℕ)) :=
  IsPerfect.isWeaklyPerfect isPerfect_toeplitzGraph_eight_two_six

/-- $G_8\langle 2, 6 \rangle$ contains an induced `4`-cycle (`(2 + 6) / gcd(2, 6) = 4`). -/
theorem hasInducedCycle_four_toeplitzGraph_eight_two_six :
    (toeplitzGraph 8 ({2, 6} : Set ℕ)).HasInducedCycle 4 := by
  simpa using hasInducedCycle_toeplitzGraph_pair (n := 8) (t₁ := 2) (t₂ := 6) (by decide)
    (by decide) (by decide) (by decide)

/-- $G_8\langle 2, 6 \rangle$ is not chordal. -/
theorem not_isChordal_toeplitzGraph_eight_two_six :
    ¬ (toeplitzGraph 8 ({2, 6} : Set ℕ)).IsChordal := fun hG ↦
  let ⟨f⟩ := hasInducedCycle_four_toeplitzGraph_eight_two_six
  (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hG 4 le_rfl).false f

/-- $G_5\langle 2, 3 \rangle$ contains an induced `5`-cycle (`(2 + 3) / gcd(2, 3) = 5`). -/
theorem hasInducedCycle_five_toeplitzGraph_five_two_three :
    (toeplitzGraph 5 ({2, 3} : Set ℕ)).HasInducedCycle 5 := by
  simpa using hasInducedCycle_toeplitzGraph_pair (n := 5) (t₁ := 2) (t₂ := 3) (by decide)
    (by decide) (by decide) (by decide)

/-- $G_5\langle 2, 3 \rangle$ contains an odd hole (`5`-hole). -/
theorem hasOddHole_toeplitzGraph_five_two_three :
    PaperLib.SimpleGraph.HasOddHole (toeplitzGraph 5 ({2, 3} : Set ℕ)) :=
  let ⟨f⟩ := hasInducedCycle_five_toeplitzGraph_five_two_three
  PaperLib.SimpleGraph.hasOddHole_iff.mpr ⟨5, ⟨2, rfl⟩, le_rfl, ⟨f⟩⟩

/-- $G_5\langle 2, 3 \rangle$ is not Berge-perfect. -/
theorem not_isPerfect_toeplitzGraph_five_two_three :
    ¬ (toeplitzGraph 5 ({2, 3} : Set ℕ)).IsPerfect :=
  mt (isPerfect_toeplitzGraph_pair_iff (by decide) (by decide) (by decide)).mp (by decide)

/-- $G_5\langle 2, 3 \rangle$ is not weakly perfect (`χ > ω`). -/
theorem not_isWeaklyPerfect_toeplitzGraph_five_two_three :
    ¬ IsWeaklyPerfect (toeplitzGraph 5 ({2, 3} : Set ℕ)) :=
  mt (isWeaklyPerfect_toeplitzGraph_pair_iff (by decide) (by decide) (by decide)).mp (by decide)

/-- $G_8\langle 1, 3, 4, 5, 7 \rangle$ (`s₁ = 2, s₂ = 6`, `2 + 6 ≤ 8`) is Berge-perfect. -/
theorem isPerfect_toeplitzGraph_eight_one_three_four_five_seven :
    (toeplitzGraph 8 ({1, 3, 4, 5, 7} : Set ℕ)).IsPerfect := by
  let t : Fin (8 - 3) → ℕ := ![1, 3, 4, 5, 7]
  rw [show ({1, 3, 4, 5, 7} : Set ℕ) = Set.range t by ext x; simp [t]; tauto]
  exact (isPerfect_toeplitzGraph_range_sub_three_iff (s₁ := 2) (s₂ := 6) (by decide) (by decide)
    (by decide) (by decide)).mpr (.inl (by decide))

/-- Multi-component witness $G_{10}\langle 2, 4, 6 \rangle$: interval, chordal, `ω = χ = 4`. -/
theorem isIntervalGraph_and_chromaticNumber_toeplitzGraph_ten_two_four_six :
    IsIntervalGraph (toeplitzGraph 10 ({2, 4, 6} : Set ℕ)) ∧
      (toeplitzGraph 10 ({2, 4, 6} : Set ℕ)).IsChordal ∧
      (toeplitzGraph 10 ({2, 4, 6} : Set ℕ)).cliqueNum = 4 ∧
      (toeplitzGraph 10 ({2, 4, 6} : Set ℕ)).chromaticNumber = 4 := by
  let t : Fin 3 → ℕ := ![2, 4, 6]
  have hm : StrictMono t := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [t]
  have ht1 (i : Fin 3) : 1 ≤ t i := by fin_cases i <;> decide
  have htn (i : Fin 3) : t i < 10 := by fin_cases i <;> decide
  have hmul (i : Fin 3) : t i = (i.val + 1) * t 0 := by fin_cases i <;> decide
  rw [show ({2, 4, 6} : Set ℕ) = Set.range t by ext x; simp [t]; tauto]
  have hI := (isIntervalGraph_toeplitzGraph_range_iff (by decide) hm ht1 htn (by decide)).2 hmul
  exact ⟨hI, hI.isChordal, (cliqueNum_toeplitzGraph_range_eq_iff (by decide) hm ht1 htn).2 hmul,
    chromaticNumber_toeplitzGraph_range_of_mul (by decide) ht1 htn hmul⟩

end Papers.arxiv_2112_14371
