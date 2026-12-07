module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhixiong Chen, Ana I. Gómez, Domingo
   Gómez-Pérez, Andrew Tirkel, "Correlation, Linear Complexity, Maximum order Complexity on
   Families of binary Sequences", arXiv:2107.11840 (v1), https://arxiv.org/abs/2107.11840.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2107_11840.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Linear Complexity, Maximum-Order Complexity, and Correlation Peaks

This module formalizes the general relations between linear complexity, maximum-order complexity,
and higher-order periodic and aperiodic correlation measures for binary sequences in Chen, Gómez,
Gómez-Pérez, and Tirkel, *Correlation, Linear Complexity, Maximum order Complexity on Families of
binary Sequences* (`arXiv:2107.11840v1`), proved under standard Lean axioms:

1. **Periodic full peaks from linear complexity**: `exists_hasPeriodicFullPeak_of_sum_choose_ge`,
   handling the sphere-packing equality case via `TauCeti.IsPerfectCode.hammingMinDist_eq`.
2. **Aperiodic half peaks from $N$th linear complexity**:
   `exists_hasAperiodicHalfPeak_of_choose_ge` for all `0 < t`, including `t = 1` and equality
   `= 2 ^ nthLinearComplexity S N`.
3. **Stirling linear complexity lower bounds**:
   `nthLinearComplexity_gt_div_log_two_of_even_not_hasAperiodicHalfPeak`,
   `nthLinearComplexity_gt_of_even_not_hasAperiodicHalfPeak`,
   `exists_const_nthLinearComplexity_gt_of_even_not_hasAperiodicHalfPeak`, and
   `nthLinearComplexity_gt_of_odd_not_hasAperiodicHalfPeak` via
   `Stirling.log_stirlingSeq'_antitone`.
4. **Maximum-order complexity vs. order-2 aperiodic correlation**:
   `hasAperiodicHalfPeak_two_of_nthMaxOrderComplexity_le_logb`,
   `hasAperiodicHalfPeak_two_of_nthMaxOrderComplexity_le_log`, and contrapositive lower bounds
   `nthMaxOrderComplexity_gt_logb_sub_two_of_not_hasAperiodicHalfPeak` and
   `nthMaxOrderComplexity_gt_log_sub_two_of_not_hasAperiodicHalfPeak`.

## Main declarations

* `Papers.arxiv_2107_11840.exists_hasPeriodicFullPeak_of_sum_choose_ge`,
  `Papers.arxiv_2107_11840.exists_hasAperiodicHalfPeak_of_choose_ge`.
* `Papers.arxiv_2107_11840.nthLinearComplexity_gt_div_log_two_of_even_not_hasAperiodicHalfPeak`
* `Papers.arxiv_2107_11840.nthLinearComplexity_gt_of_even_not_hasAperiodicHalfPeak`
* `Papers.arxiv_2107_11840.exists_const_nthLinearComplexity_gt_of_even_not_hasAperiodicHalfPeak`
* `Papers.arxiv_2107_11840.nthLinearComplexity_gt_of_odd_not_hasAperiodicHalfPeak`
* `Papers.arxiv_2107_11840.hasAperiodicHalfPeak_two_of_nthMaxOrderComplexity_le_logb`,
  `Papers.arxiv_2107_11840.hasAperiodicHalfPeak_two_of_nthMaxOrderComplexity_le_log`,
  `Papers.arxiv_2107_11840.nthMaxOrderComplexity_gt_logb_sub_two_of_not_hasAperiodicHalfPeak`,
  `Papers.arxiv_2107_11840.nthMaxOrderComplexity_gt_log_sub_two_of_not_hasAperiodicHalfPeak`,
  `Papers.arxiv_2107_11840.complexityCorrelation_witness`.

## Source correspondence

* `main.tex`:
  - Section 2 (Theorems 2, 3, and 5; Corollary 4): `exists_hasPeriodicFullPeak_of_sum_choose_ge`,
    `exists_hasAperiodicHalfPeak_of_choose_ge`,
    `nthLinearComplexity_gt_div_log_two_of_even_not_hasAperiodicHalfPeak`,
    `nthLinearComplexity_gt_of_even_not_hasAperiodicHalfPeak`,
    `exists_const_nthLinearComplexity_gt_of_even_not_hasAperiodicHalfPeak`,
    `nthLinearComplexity_gt_of_odd_not_hasAperiodicHalfPeak`,
    `hasAperiodicHalfPeak_two_of_nthMaxOrderComplexity_le_logb`,
    `hasAperiodicHalfPeak_two_of_nthMaxOrderComplexity_le_log`,
    `nthMaxOrderComplexity_gt_logb_sub_two_of_not_hasAperiodicHalfPeak`,
    `nthMaxOrderComplexity_gt_log_sub_two_of_not_hasAperiodicHalfPeak`.

## Formalization notes

* In `arXiv:2107.11840v1`, Theorem 2 omits `2 ≤ T` and `2 ≤ t` (needed at
  $T = 1$ or $t = 1$ for the all-zero sequence).
* In `arXiv:2107.11840v1`, Corollary 4 writes strict $k < K$ and integer
  division $K / 2$, failing at $K = 2$ and giving slope $1 < 3 / 2$ at odd $K = 3$; we formalize
  both the inclusive even-$K$ bound (`Even K`, `k ≤ K`) and the repaired odd-$K$ bound (`3 ≤ K`,
  `Odd K`, `k < K`) with `K - 1`.
* In `arXiv:2107.11840v1`, Theorem 5 writes $\log N - 2$ for the base-2
  logarithm; we provide both `Real.logb 2 N - 2` and `Real.log N - 2` forms.
-/

public section

namespace Papers.arxiv_2107_11840

/-! ### 1. Internal Algebraic and Correlation Helpers over $\mathbb{F}_2$ -/

private lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide

private lemma zmod_two_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private lemma fin_two_eq_zero_of_zmod_two {x : Fin 2} (hx : ((x : ℕ) : ZMod 2) = 0) : x = 0 := by
  fin_cases x
  · rfl
  · exact absurd hx (by decide)

private lemma natCast_zmod_two_add (x y : Fin 2) :
    (((x + y : Fin 2) : ℕ) : ZMod 2) = ((x : ℕ) : ZMod 2) + ((y : ℕ) : ZMod 2) := by
  fin_cases x <;> fin_cases y <;> decide

private lemma natCast_zmod_two_mul (x y : Fin 2) :
    (((x * y : Fin 2) : ℕ) : ZMod 2) = ((x : ℕ) : ZMod 2) * ((y : ℕ) : ZMod 2) := by
  fin_cases x <;> fin_cases y <;> decide

private lemma natCast_zmod_two_sum {ι : Type*} (s : Finset ι) (u : ι → Fin 2) :
    (((∑ j ∈ s, u j : Fin 2) : ℕ) : ZMod 2) = ∑ j ∈ s, ((u j : ℕ) : ZMod 2) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, natCast_zmod_two_add, ih]

private lemma neg_one_pow_eq_one_of_zmod_two_sum_eq_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : (∑ i ∈ s, (f i : ZMod 2)) = 0) : (-1 : ℤ) ^ (∑ i ∈ s, f i) = 1 := by
  have hcast : ((∑ i ∈ s, f i : ℕ) : ZMod 2) = 0 := by simpa only [Nat.cast_sum] using h
  exact Even.neg_one_pow (even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp hcast))

private lemma corrSum_natAbs_eq_of_zmod_two_sum_eq_zero {S : ℕ → Fin 2} {U k : ℕ} {D : Fin k → ℕ}
    (h : ∀ n < U, (∑ j : Fin k, ((S (n + D j) : ℕ) : ZMod 2)) = 0) :
    (corrSum S U D).natAbs = U := by
  rw [corrSum_def]
  have hsum : (∑ n ∈ Finset.range U, (-1 : ℤ) ^ (∑ j : Fin k, (S (n + D j) : ℕ))) = (U : ℤ) :=
    (Finset.sum_congr rfl fun n hn ↦ neg_one_pow_eq_one_of_zmod_two_sum_eq_zero Finset.univ _
      (h n (Finset.mem_range.mp hn))).trans (by simp)
  rw [hsum, Int.natAbs_natCast]

private lemma hasAperiodicHalfPeak_two_of_eq_on {S : ℕ → Fin 2} {N d₁ d₂ : ℕ}
    (hd12 : d₁ < d₂) (hd2N : 2 * d₂ ≤ N) (heq : ∀ n < N - d₂, S (n + d₁) = S (n + d₂)) :
    HasAperiodicHalfPeak S 2 N := by
  set U := N - d₂; let D : Fin 2 → ℕ := ![d₁, d₂]
  have hD : StrictMono D := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [D]
  have hUD : ∀ j : Fin 2, U + D j ≤ N := fun j ↦ by
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · change (N - d₂) + d₁ ≤ N; omega
    · change (N - d₂) + d₂ ≤ N; omega
  have hcorr : (corrSum S U D).natAbs = U := by
    refine corrSum_natAbs_eq_of_zmod_two_sum_eq_zero fun n hn ↦ ?_
    rw [Fin.sum_univ_two]
    change ((S (n + d₁) : ℕ) : ZMod 2) + ((S (n + d₂) : ℕ) : ZMod 2) = 0
    rw [heq n hn]
    exact zmod_two_add_self _
  rw [hasAperiodicHalfPeak_iff_nat]
  have hle := le_aperiodicCorrelation (S := S) (U := U) (by omega) hD hUD
  rw [hcorr] at hle
  omega

private lemma lfsr_subspace_finrank_le {U L : ℕ} (a : Fin L → Fin 2)
    (W : Submodule (ZMod 2) (Fin U → ZMod 2))
    (hW : ∀ u ∈ W, ∀ (i : ℕ) (hi : i + L < U),
      u ⟨i + L, hi⟩ = ∑ j : Fin L, ((a j : ℕ) : ZMod 2) * u ⟨i + (j : ℕ), by omega⟩) :
    Module.finrank (ZMod 2) W ≤ L := by
  by_cases hLU : L ≤ U
  · let proj : W →ₗ[ZMod 2] (Fin L → ZMod 2) :=
      { toFun := fun u j ↦ (u : Fin U → ZMod 2) ⟨(j : ℕ), lt_of_lt_of_le j.isLt hLU⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective proj := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      have hu0 : proj u = 0 := LinearMap.mem_ker.mp hu
      have hall : ∀ (n : ℕ) (hn : n < U), (u : Fin U → ZMod 2) ⟨n, hn⟩ = 0 := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro hn
          by_cases hnL : n < L
          · exact congrFun hu0 ⟨n, hnL⟩
          · have hrec := hW u u.2 (n - L) (by omega)
            have heq : (⟨n - L + L, by omega⟩ : Fin U) = ⟨n, hn⟩ := Fin.ext (by dsimp only; omega)
            rw [heq] at hrec; rw [hrec]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [ih (n - L + (j : ℕ)) (by omega) (by omega), mul_zero]
      ext ⟨n, hn⟩; exact hall n hn
    exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq (by simp)
  · have hUL : U ≤ L := by omega
    exact ((Submodule.finrank_le W).trans_eq (by simp)).trans hUL

/-! ### 2. Periodic Correlation Full Peaks from Linear Complexity -/

private lemma hasPeriodicFullPeak_self {S : ℕ → Fin 2} {T : ℕ}
    (hper : Function.Periodic S T) : HasPeriodicFullPeak S T T := by
  have hshift : ∀ n : ℕ, (∑ j : Fin T, (S (n + (j : ℕ)) : ℕ)) = ∑ j : Fin T, (S (j : ℕ) : ℕ) := by
    intro n; induction n with
    | zero => simp only [zero_add]
    | succ n ih =>
      rw [← ih]; rcases T with _ | m
      · simp
      · let g : ℕ → ℕ := fun k ↦ (S (n + k) : ℕ)
        have h1 : (∑ j : Fin (m + 1), (S (n + 1 + (j : ℕ)) : ℕ)) =
            ∑ j : Fin (m + 1), g ((j : ℕ) + 1) :=
          Finset.sum_congr rfl fun j _ ↦ by
            dsimp only [g]; rw [show n + 1 + (j : ℕ) = n + ((j : ℕ) + 1) by omega]
        have h2 : (∑ j : Fin (m + 1), g ((j : ℕ) + 1)) =
            (∑ i : Fin m, g ((i : ℕ) + 1)) + g (m + 1) := Fin.sum_univ_castSucc _
        have h3 : (∑ j : Fin (m + 1), g (j : ℕ)) =
            g 0 + ∑ i : Fin m, g ((i : ℕ) + 1) := Fin.sum_univ_succ _
        have hper_n : g (m + 1) = g 0 := by dsimp only [g]; rw [hper n, Nat.add_zero]
        rw [h1, h2, hper_n, add_comm]; exact h3.symm
  have hcorr : (corrSum S T (fun j : Fin T ↦ ((id j : Fin T) : ℕ))).natAbs = T := by
    rw [corrSum_def]
    have hconst : (∑ n ∈ Finset.range T, (-1 : ℤ) ^ (∑ j : Fin T, (S (n + (j : ℕ)) : ℕ))) =
        (T : ℤ) * (-1 : ℤ) ^ (∑ j : Fin T, (S (j : ℕ) : ℕ)) := by
      calc
        (∑ n ∈ Finset.range T, (-1 : ℤ) ^ (∑ j : Fin T, (S (n + (j : ℕ)) : ℕ)))
            = ∑ _n ∈ Finset.range T, (-1 : ℤ) ^ (∑ j : Fin T, (S (j : ℕ) : ℕ)) :=
              Finset.sum_congr rfl fun n _ ↦ by rw [hshift n]
        _ = (T : ℤ) * (-1 : ℤ) ^ (∑ j : Fin T, (S (j : ℕ) : ℕ)) := by simp
    simp only [id_eq, hconst, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow,
      Int.natAbs_neg, Int.natAbs_one, one_pow, mul_one]
  rw [hasPeriodicFullPeak_iff]
  refine le_antisymm (periodicCorrelation_le S T T) ?_
  have hle := le_periodicCorrelation (S := S) (T := T) (D := id) strictMono_id
  rwa [hcorr] at hle

private lemma hasPeriodicFullPeak_two_of_eq_zero {S : ℕ → Fin 2} {T : ℕ}
    (hT : 2 ≤ T) (h0 : ∀ n, S n = 0) : HasPeriodicFullPeak S 2 T := by
  let D : Fin 2 → Fin T := ![⟨0, by omega⟩, ⟨1, by omega⟩]
  have hD : StrictMono D := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [D]
  have hcorr : (corrSum S T (fun j ↦ (D j : ℕ))).natAbs = T :=
    corrSum_natAbs_eq_of_zmod_two_sum_eq_zero fun n _ ↦ by simp [h0]
  rw [hasPeriodicFullPeak_iff]
  refine le_antisymm (periodicCorrelation_le S 2 T) ?_
  have hle := le_periodicCorrelation (S := S) hD; rwa [hcorr] at hle

private def periodicShiftVec (S : ℕ → Fin 2) (T m : ℕ) : Fin T → ZMod 2 :=
  fun i ↦ ((S (m + (i : ℕ)) : ℕ) : ZMod 2)

private def periodicShiftCode (S : ℕ → Fin 2) (T : ℕ) : Submodule (ZMod 2) (Fin T → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (periodicShiftVec S T))

private lemma finrank_periodicShiftCode_le {S : ℕ → Fin 2} {T : ℕ}
    (hper : Function.Periodic S T) (hT : 0 < T) :
    Module.finrank (ZMod 2) (periodicShiftCode S T) ≤ nthLinearComplexity S (2 * T) := by
  rw [nthLinearComplexity_def]
  set L := linearComplexity (prefixSeq S (2 * T))
  by_cases hLT : L ≤ T
  · obtain ⟨a, ha⟩ := exists_isLFSRGenerated_linearComplexity
      (prefixSeq S (2 * T))
    have hrec_all : ∀ k : ℕ, ((S (k + L) : ℕ) : ZMod 2) =
        ∑ j : Fin L, ((a j : ℕ) : ZMod 2) * ((S (k + (j : ℕ)) : ℕ) : ZMod 2) := fun k ↦ by
      set r := k % T
      have hr_lt : r < T := Nat.mod_lt k hT
      have hrec := isLFSRGenerated_iff.mp ha r (by omega)
      simp only [prefixSeq_apply] at hrec
      have hper_shift : ∀ m : ℕ, S (k + m) = S (r + m) := fun m ↦ by
        have hdiv : k = r + T * (k / T) := (Nat.mod_add_div k T).symm
        conv_lhs => rw [hdiv, show r + T * (k / T) + m = r + m + (k / T) * T by ring]
        exact hper.nat_mul (k / T) (r + m)
      rw [hper_shift L, congrArg (fun z : Fin 2 ↦ ((z : ℕ) : ZMod 2)) hrec, natCast_zmod_two_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hper_shift (j : ℕ), natCast_zmod_two_mul]
    refine lfsr_subspace_finrank_le a (periodicShiftCode S T) fun u hu ↦ ?_
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨m, rfl⟩ i hi; dsimp only [periodicShiftVec]
      rw [show m + (i + L) = (m + i) + L by omega, hrec_all (m + i)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show m + i + (j : ℕ) = m + (i + (j : ℕ)) by omega]
    · intro _ _; simp
    · intro x y _ _ hx hy i hi
      simp only [Pi.add_apply, hx i hi, hy i hi, ← Finset.sum_add_distrib, mul_add]
    · intro c x _ hx i hi
      simp only [Pi.smul_apply, smul_eq_mul, hx i hi, Finset.mul_sum, mul_left_comm]
  · have hTL : T ≤ L := by omega
    exact ((Submodule.finrank_le _).trans_eq (by simp)).trans hTL

private lemma exists_ne_zero_mem_euclideanDual_hammingWeight_le_two_mul_add_one
    {T r : ℕ} (hrT : r < T) (C : Submodule (ZMod 2) (Fin T → ZMod 2))
    (hge : 2 ^ Module.finrank (ZMod 2) C ≤ ∑ i ∈ Finset.range (r + 1), T.choose i) :
    ∃ v ∈ Submodule.euclideanDual C, v ≠ 0 ∧ hammingWeight v ≤ 2 * r + 1 := by
  set d := Module.finrank (ZMod 2) C
  have hd_le : d ≤ T := (Submodule.finrank_le C).trans_eq (by simp)
  have hvol_eq : TauCeti.hammingBallVolume 2 T r = ∑ i ∈ Finset.range (r + 1), T.choose i := by
    rw [TauCeti.hammingBallVolume_def]; simp
  have hvol_lt : TauCeti.hammingBallVolume 2 T r < 2 ^ T := by
    rw [TauCeti.hammingBallVolume_eq_sum_hammingSphereVolume,
      ← TauCeti.sum_hammingSphereVolume_eq_pow (q := 2) (by decide) T]
    refine Finset.sum_lt_sum_of_subset (i := T) (Finset.range_mono (by omega))
      (Finset.mem_range.mpr (by omega)) (by simp only [Finset.mem_range]; omega) ?_
      (fun _ _ _ ↦ Nat.zero_le _)
    rw [TauCeti.hammingSphereVolume_def]; simp
  have hd_lt : d < T :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt (hvol_eq ▸ hge) hvol_lt)
  set Cperp := Submodule.euclideanDual C
  have hsum := Submodule.finrank_add_finrank_euclideanDual C
  simp only [Fintype.card_fin] at hsum
  have hdual : Module.finrank (ZMod 2) Cperp = T - d := by dsimp only [Cperp, d]; omega
  have hcard : Nat.card (Cperp : Set (Fin T → ZMod 2)) = 2 ^ (T - d) := by
    have hnat := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Cperp)
    rwa [Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card, hdual] at hnat
  have hne_bot : Cperp ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdual; omega
  obtain ⟨v₀, hv₀, hv₀_ne⟩ := (Submodule.ne_bot_iff Cperp).mp hne_bot
  have hnontriv : (Cperp : Set (Fin T → ZMod 2)).Nontrivial :=
    ⟨v₀, hv₀, 0, Cperp.zero_mem, hv₀_ne⟩
  by_contra! hno
  have hmin2 : 2 * r + 2 ≤ (Cperp : Set (Fin T → ZMod 2)).hammingMinDist := by
    refine (Set.le_hammingMinDist_iff hnontriv).mpr fun x hx y hy hxy ↦ ?_
    have hwt := hno (x - y) (Cperp.sub_mem hx hy) (sub_ne_zero.mpr hxy)
    have hdist : hammingDist x y = hammingNorm (x - y) := congrArg Finset.card (by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, ne_eq,
        sub_eq_zero])
    rw [hammingWeight_def, ← hdist] at hwt; omega
  have hmin1 : 2 * r + 1 ≤ (Cperp : Set (Fin T → ZMod 2)).hammingMinDist := by omega
  have hsp := TauCeti.sphere_packing_bound (C := (Cperp : Set (Fin T → ZMod 2))) (t := r)
    (Or.inr hmin1)
  rw [hcard, Fintype.card_fin, ZMod.card] at hsp
  have hpow_split : 2 ^ T = 2 ^ (T - d) * 2 ^ d := by rw [← pow_add]; congr 1; omega
  have hvol_pow_eq : TauCeti.hammingBallVolume 2 T r = 2 ^ d :=
    le_antisymm (Nat.le_of_mul_le_mul_left (hpow_split ▸ hsp) (by positivity)) (hvol_eq ▸ hge)
  have hperf : TauCeti.IsPerfectCode (Cperp : Set (Fin T → ZMod 2)) r := by
    rw [TauCeti.isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq]
    refine ⟨TauCeti.pairwiseDisjoint_hammingBall_of_two_mul_add_one_le_hammingMinDist hmin1, ?_⟩
    rw [hcard, Fintype.card_fin, ZMod.card, hvol_pow_eq, ← hpow_split]
  have hmin_eq := hperf.hammingMinDist_eq hnontriv (by simpa only [Fintype.card_fin] using hrT)
  omega

/-- If a `T`-periodic binary sequence `S` with `2 ≤ T` and `2 ≤ t` satisfies
`2 ^ nthLinearComplexity S (2 * T) ≤ ∑ i ∈ Finset.range ((t - 1) / 2 + 1), T.choose i`, then `S`
has a full peak in the periodic correlation measure of some order `k` with `1 < k ≤ t`. -/
theorem exists_hasPeriodicFullPeak_of_sum_choose_ge {S : ℕ → Fin 2} {T t : ℕ}
    (hper : Function.Periodic S T) (hT : 2 ≤ T) (ht : 2 ≤ t)
    (hge : 2 ^ nthLinearComplexity S (2 * T) ≤
      ∑ i ∈ Finset.range ((t - 1) / 2 + 1), T.choose i) :
    ∃ k, 1 < k ∧ k ≤ t ∧ HasPeriodicFullPeak S k T := by
  classical
  set r := (t - 1) / 2
  by_cases hrT : r < T
  · have hdim := finrank_periodicShiftCode_le hper (by omega)
    have hpow_le := (Nat.pow_le_pow_right (by decide) hdim).trans hge
    obtain ⟨v, hv, hv_ne, hv_wt⟩ :=
      exists_ne_zero_mem_euclideanDual_hammingWeight_le_two_mul_add_one hrT
        (periodicShiftCode S T) hpow_le
    set k := hammingWeight v
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ hv_ne (hammingWeight_eq_zero_iff.mp h0)
    let supp : Finset (Fin T) := Finset.univ.filter (fun i : Fin T ↦ v i ≠ 0)
    have hsupp_card : supp.card = k := (hammingWeight_def v).symm
    let D : Fin k → Fin T := supp.orderEmbOfFin hsupp_card
    have hD : StrictMono D := (supp.orderEmbOfFin hsupp_card).strictMono
    have hsum_zero : ∀ n : ℕ, (∑ j : Fin k, ((S (n + (D j : ℕ)) : ℕ) : ZMod 2)) = 0 := fun n ↦ by
      have hdot : periodicShiftVec S T n ⬝ᵥ v = 0 :=
        Submodule.mem_euclideanDual.mp hv _ (Submodule.subset_span ⟨n, rfl⟩)
      change (∑ i : Fin T, ((S (n + (i : ℕ)) : ℕ) : ZMod 2) * v i) = 0 at hdot
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin T ↦ v i ≠ 0)] at hdot
      have hnot : (∑ i ∈ Finset.univ.filter (fun i : Fin T ↦ ¬v i ≠ 0),
          ((S (n + (i : ℕ)) : ℕ) : ZMod 2) * v i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [not_not.mp (Finset.mem_filter.mp hi).2, mul_zero]
      rw [hnot, add_zero] at hdot
      have hsupp_sum : (∑ i ∈ supp, ((S (n + (i : ℕ)) : ℕ) : ZMod 2)) = 0 := by
        rw [← hdot]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [zmod_two_eq_one_of_ne_zero (Finset.mem_filter.mp hi).2, mul_one]
      have hiso := (supp.orderIsoOfFin hsupp_card).toEquiv.sum_comp
        (fun x : supp ↦ ((S (n + ((x : Fin T) : ℕ)) : ℕ) : ZMod 2))
      exact hiso.trans ((Finset.sum_coe_sort supp
        (fun i : Fin T ↦ ((S (n + (i : ℕ)) : ℕ) : ZMod 2))).trans hsupp_sum)
    by_cases hk1 : k = 1
    · have hS0 : ∀ m : ℕ, S m = 0 := fun m ↦ by
        let j₀ : Fin k := ⟨0, by omega⟩
        have hd0_lt : (D j₀ : ℕ) < T := (D j₀).isLt
        have hn := hsum_zero (m + (T - (D j₀ : ℕ)))
        have huniq : Finset.univ = ({j₀} : Finset (Fin k)) := by
          ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; omega
        rw [huniq, Finset.sum_singleton, show m + (T - (D j₀ : ℕ)) + (D j₀ : ℕ) = m + T by omega]
          at hn
        exact (hper m).symm.trans (fin_two_eq_zero_of_zmod_two hn)
      exact ⟨2, by omega, ht, hasPeriodicFullPeak_two_of_eq_zero hT hS0⟩
    · refine ⟨k, by omega, by omega, ?_⟩
      have hcorr : (corrSum S T (fun j ↦ (D j : ℕ))).natAbs = T :=
        corrSum_natAbs_eq_of_zmod_two_sum_eq_zero fun n _ ↦ hsum_zero n
      rw [hasPeriodicFullPeak_iff]; refine le_antisymm (periodicCorrelation_le S k T) ?_
      have hle := le_periodicCorrelation (S := S) hD; rwa [hcorr] at hle
  · exact ⟨T, by omega, by omega, hasPeriodicFullPeak_self hper⟩

/-! ### 3. Aperiodic Correlation Half Peaks from $N$th Linear Complexity -/

private lemma hasAperiodicHalfPeak_of_finset_sum_eq_zero {S : ℕ → Fin 2} {N : ℕ} (A : Finset ℕ)
    (hM : ∀ d ∈ A, d < N / 2)
    (hsum : ∀ n < N - N / 2, (∑ d ∈ A, ((S (n + d) : ℕ) : ZMod 2)) = 0) :
    HasAperiodicHalfPeak S A.card N := by
  set U := N - N / 2
  let D : Fin A.card → ℕ := A.orderEmbOfFin rfl
  have hD : StrictMono D := (A.orderEmbOfFin rfl).strictMono
  have hUD : ∀ j : Fin A.card, U + D j ≤ N := fun j ↦ by
    have hlt := hM (D j) (Finset.orderEmbOfFin_mem A rfl j); omega
  have hcorr : (corrSum S U D).natAbs = U := by
    refine corrSum_natAbs_eq_of_zmod_two_sum_eq_zero fun n hn ↦ ?_
    have hiso := (A.orderIsoOfFin rfl).toEquiv.sum_comp
      (fun x : A ↦ ((S (n + (x : ℕ)) : ℕ) : ZMod 2))
    exact hiso.trans ((Finset.sum_coe_sort A
      (fun d : ℕ ↦ ((S (n + d) : ℕ) : ZMod 2))).trans (hsum n hn))
  rw [hasAperiodicHalfPeak_iff_nat]
  have hle := le_aperiodicCorrelation (S := S) (U := U) (by omega) hD hUD
  rw [hcorr] at hle; omega

private lemma symmDiff_zmod_two_sum_eq_zero {A B : Finset ℕ} (f : ℕ → ZMod 2)
    (heq : (∑ d ∈ A, f d) = ∑ d ∈ B, f d) :
    (∑ d ∈ symmDiff A B, f d) = 0 := by
  have hA : (∑ d ∈ A \ B, f d) + ∑ d ∈ A ∩ B, f d = ∑ d ∈ A, f d := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hB : (∑ d ∈ B \ A, f d) + ∑ d ∈ A ∩ B, f d = ∑ d ∈ B, f d := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  have hsdiff : (∑ d ∈ A \ B, f d) = ∑ d ∈ B \ A, f d :=
    add_right_cancel (hA.trans (heq.trans hB.symm))
  rw [Finset.symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff, hsdiff]
  exact zmod_two_add_self _

private lemma sdiff_card_pos_of_ne_of_card_eq {A B : Finset ℕ} (hne : A ≠ B)
    (hcard : A.card = B.card) : 1 ≤ (A \ B).card := by
  by_contra! h0
  have hemp : A \ B = ∅ := Finset.card_eq_zero.mp (by omega)
  exact hne (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp hemp) (by omega))

/-- For any binary sequence `S`, prefix length `N`, and positive integer `t`, if
`2 ^ nthLinearComplexity S N ≤ (N / 2).choose t`, then `S` has a half peak in the $N$th aperiodic
correlation measure of some order `k` with `1 < k ≤ 2 * t`. -/
theorem exists_hasAperiodicHalfPeak_of_choose_ge {S : ℕ → Fin 2} {N t : ℕ} (ht : 0 < t)
    (hge : 2 ^ nthLinearComplexity S N ≤ (N / 2).choose t) :
    ∃ k, 1 < k ∧ k ≤ 2 * t ∧ HasAperiodicHalfPeak S k N := by
  classical
  rw [nthLinearComplexity_def] at hge
  set L := linearComplexity (prefixSeq S N)
  set M := N / 2; set U := N - M
  have htM : t ≤ M := by
    by_contra! hlt
    have h0 : M.choose t = 0 := Nat.choose_eq_zero_of_lt hlt
    have hpos : 0 < 2 ^ L := by positivity
    omega
  obtain ⟨a, ha⟩ :=
    exists_isLFSRGenerated_linearComplexity (prefixSeq S N)
  let W : Submodule (ZMod 2) (Fin U → ZMod 2) :=
    { carrier := {w | ∀ (i : ℕ) (hi : i + L < U),
        w ⟨i + L, hi⟩ = ∑ j : Fin L, ((a j : ℕ) : ZMod 2) * w ⟨i + (j : ℕ), by omega⟩}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv i hi ↦ by
        simp only [Pi.add_apply, hu i hi, hv i hi, ← Finset.sum_add_distrib, mul_add]
      smul_mem' := fun c {u} hu i hi ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, hu i hi, Finset.mul_sum, mul_left_comm] }
  have hW_finrank : Module.finrank (ZMod 2) W ≤ L := lfsr_subspace_finrank_le a W fun u hu ↦ hu
  let Wset : Finset (Fin U → ZMod 2) := Finset.univ.filter (· ∈ W)
  have hW_card : Wset.card ≤ 2 ^ L := by
    have hnat := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W)
    rw [Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card, Nat.card_eq_fintype_card,
      Fintype.card_subtype] at hnat
    exact hnat.trans_le (Nat.pow_le_pow_right (by decide) hW_finrank)
  let P : Finset (Finset ℕ) := (Finset.range M).powersetCard t
  have hP_card : P.card = M.choose t := by simp [P]
  let Φ : Finset ℕ → (Fin U → ZMod 2) := fun A n ↦ ∑ d ∈ A, ((S ((n : ℕ) + d) : ℕ) : ZMod 2)
  have hS_rec : ∀ m : ℕ, m + L < N → ((S (m + L) : ℕ) : ZMod 2) =
      ∑ j : Fin L, ((a j : ℕ) : ZMod 2) * ((S (m + (j : ℕ)) : ℕ) : ZMod 2) := fun m hm ↦ by
    have hrec := isLFSRGenerated_iff.mp ha m hm
    simp only [prefixSeq_apply] at hrec
    rw [congrArg (fun z : Fin 2 ↦ ((z : ℕ) : ZMod 2)) hrec, natCast_zmod_two_sum]
    exact Finset.sum_congr rfl fun j _ ↦ natCast_zmod_two_mul _ _
  have hΦ_mem : ∀ A ∈ P, Φ A ∈ Wset := fun A hA ↦ by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩; dsimp only [Φ]
    have hstep : (∑ d ∈ A, ((S (i + L + d) : ℕ) : ZMod 2)) =
        ∑ d ∈ A, ∑ j : Fin L, ((a j : ℕ) : ZMod 2) * ((S (i + (j : ℕ) + d) : ℕ) : ZMod 2) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdM : d < M := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hA).1 hd)
      rw [show i + L + d = (i + d) + L by dsimp only [U, M] at *; omega,
        hS_rec (i + d) (by dsimp only [U, M] at *; omega)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show i + d + (j : ℕ) = i + (j : ℕ) + d by omega]
    rw [hstep, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  have h_of_coll : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Φ A = Φ B →
      ∃ k, 1 < k ∧ k ≤ 2 * t ∧ HasAperiodicHalfPeak S k N := by
    intro A hA B hB hne hΦeq
    obtain ⟨hA_sub, hA_card⟩ := Finset.mem_powersetCard.mp hA
    obtain ⟨hB_sub, hB_card⟩ := Finset.mem_powersetCard.mp hB
    let E := symmDiff A B
    have hAB_pos := sdiff_card_pos_of_ne_of_card_eq hne (hA_card.trans hB_card.symm)
    have hBA_pos := sdiff_card_pos_of_ne_of_card_eq hne.symm (hB_card.trans hA_card.symm)
    have hE_card_eq : E.card = (A \ B).card + (B \ A).card := by
      dsimp only [E]; rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    have hE_le : E.card ≤ 2 * t := by
      have h1 := Finset.card_le_card (Finset.sdiff_subset (s := A) (t := B))
      have h2 := Finset.card_le_card (Finset.sdiff_subset (s := B) (t := A))
      omega
    have hE_M : ∀ d ∈ E, d < M := fun d hd ↦ by
      rcases Finset.mem_symmDiff.mp hd with hdA | hdB
      · exact Finset.mem_range.mp (hA_sub hdA.1)
      · exact Finset.mem_range.mp (hB_sub hdB.1)
    have hE_sum : ∀ n < U, (∑ d ∈ E, ((S (n + d) : ℕ) : ZMod 2)) = 0 := fun n hn ↦
      symmDiff_zmod_two_sum_eq_zero _ (congrFun hΦeq ⟨n, hn⟩)
    exact ⟨E.card, by omega, hE_le, hasAperiodicHalfPeak_of_finset_sum_eq_zero E hE_M hE_sum⟩
  by_cases hinj : Set.InjOn Φ P
  · by_cases ht2 : 2 ≤ t
    · by_cases hzero : ∃ A ∈ P, Φ A = 0
      · obtain ⟨A, hA, hA0⟩ := hzero
        obtain ⟨hA_sub, hA_card⟩ := Finset.mem_powersetCard.mp hA
        refine ⟨t, by omega, by omega, ?_⟩; rw [← hA_card]
        exact hasAperiodicHalfPeak_of_finset_sum_eq_zero A
          (fun d hd ↦ Finset.mem_range.mp (hA_sub hd)) fun n hn ↦ congrFun hA0 ⟨n, hn⟩
      · push Not at hzero
        have hmaps : Set.MapsTo Φ P (Wset.erase 0) := fun A hA ↦
          Finset.mem_erase.mpr ⟨hzero A hA, hΦ_mem A hA⟩
        have hcard_le := Finset.card_le_card_of_injOn Φ hmaps hinj
        have h0_mem : (0 : Fin U → ZMod 2) ∈ Wset :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, W.zero_mem⟩
        rw [Finset.card_erase_of_mem h0_mem, hP_card] at hcard_le
        have hW_pos : 1 ≤ Wset.card := Finset.card_pos.mpr ⟨0, h0_mem⟩; omega
    · have ht1 : t = 1 := by omega
      subst ht1
      have hP_M : P.card = M := by simpa only [Nat.choose_one_right] using hP_card
      have himg_sub : P.image Φ ⊆ Wset := Finset.image_subset_iff.mpr hΦ_mem
      have himg_card : (P.image Φ).card = M := (Finset.card_image_of_injOn hinj).trans hP_M
      have hM_ge : 2 ^ L ≤ M := by simpa only [Nat.choose_one_right] using hge
      have hMW : M = 2 ^ L ∧ (P.image Φ).card = Wset.card := by
        have hle1 := Finset.card_le_card himg_sub; omega
      have himg_eq : P.image Φ = Wset := Finset.eq_of_subset_of_card_le himg_sub hMW.2.ge
      have h0_mem : (0 : Fin U → ZMod 2) ∈ P.image Φ :=
        himg_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, W.zero_mem⟩
      obtain ⟨A₀, hA₀, hΦ₀⟩ := Finset.mem_image.mp h0_mem
      obtain ⟨hA₀_sub, hA₀_card⟩ := Finset.mem_powersetCard.mp hA₀
      obtain ⟨d₀, rfl⟩ := Finset.card_eq_one.mp hA₀_card
      have hd₀_lt : d₀ < M := Finset.mem_range.mp (hA₀_sub (Finset.mem_singleton_self d₀))
      have hS_d₀ : ∀ n < U, S (n + d₀) = 0 := fun n hn ↦ by
        have hval := congrFun hΦ₀ ⟨n, hn⟩
        simp only [Φ, Finset.sum_singleton, Pi.zero_apply] at hval
        exact fin_two_eq_zero_of_zmod_two hval
      by_cases hL0 : L = 0
      · have hM1 : N / 2 = 1 := by change M = 1; rw [hMW.1, hL0, pow_zero]
        have hS_all : ∀ i < N, S i = 0 := fun i hi ↦ by
          have hrec := hS_rec i (by omega)
          have hrhs :
              (∑ j : Fin L, ((a j : ℕ) : ZMod 2) * ((S (i + (j : ℕ)) : ℕ) : ZMod 2)) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ absurd j.isLt (by omega)
          rw [hrhs, show i + L = i by omega] at hrec; exact fin_two_eq_zero_of_zmod_two hrec
        refine ⟨2, by omega, by omega,
          hasAperiodicHalfPeak_two_of_eq_on (d₁ := 0) (d₂ := 1) (by decide) (by omega)
            fun n hn ↦ ?_⟩
        rw [hS_all (n + 0) (by omega), hS_all (n + 1) (by omega)]
      · have h2L_N : 2 * 2 ^ L ≤ N := by have h1 : N / 2 = 2 ^ L := hMW.1; omega
        have hU_eq : U = N - 2 ^ L := by dsimp only [U]; rw [hMW.1]
        have hLU : L < U := by have hlt : L < 2 ^ L := Nat.lt_two_pow_self; omega
        have hS_tail : ∀ m : ℕ, d₀ + m < N → S (d₀ + m) = 0 := by
          intro m; induction m using Nat.strong_induction_on with
          | ind m ih =>
            intro hm; by_cases hmL : m < L
            · rw [add_comm]; exact hS_d₀ m (by omega)
            · have hrec := hS_rec (d₀ + (m - L)) (by omega)
              rw [show d₀ + (m - L) + L = d₀ + m by omega] at hrec
              have hrhs : (∑ j : Fin L, ((a j : ℕ) : ZMod 2) *
                  ((S (d₀ + (m - L) + (j : ℕ)) : ℕ) : ZMod 2)) = 0 := by
                refine Finset.sum_eq_zero fun j _ ↦ ?_
                rw [show d₀ + (m - L) + (j : ℕ) = d₀ + (m - L + (j : ℕ)) by omega,
                  ih (m - L + (j : ℕ)) (by omega) (by omega)]; simp
              rw [hrhs] at hrec; exact fin_two_eq_zero_of_zmod_two hrec
        have hd₀_eq : d₀ = 2 ^ L - 1 := by
          by_contra hne_d
          have hd1_mem : ({d₀ + 1} : Finset ℕ) ∈ P := by
            refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, Finset.card_singleton _⟩
            rw [Finset.mem_singleton.mp hx]; exact Finset.mem_range.mpr (by omega)
          have hΦ1 : Φ {d₀ + 1} = Φ {d₀} := by
            rw [hΦ₀]; ext ⟨n, hn⟩; simp only [Φ, Finset.sum_singleton, Pi.zero_apply]
            rw [show n + (d₀ + 1) = d₀ + (n + 1) by omega, hS_tail (n + 1) (by omega)]; simp
          have heq_val := Finset.singleton_injective (hinj hd1_mem hA₀ hΦ1); omega
        have h2L : 2 ≤ 2 ^ L := by
          simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ L by omega)
        refine ⟨2, by omega, by omega,
          hasAperiodicHalfPeak_two_of_eq_on (d₁ := 2 ^ L - 1) (d₂ := 2 ^ L) (by omega) h2L_N
            fun n hn ↦ ?_⟩
        rw [← hd₀_eq, add_comm n d₀, hS_tail n (by omega),
          show n + 2 ^ L = d₀ + (n + 1) by omega, hS_tail (n + 1) (by omega)]
  · obtain ⟨A, hA, B, hB, hΦeq, hne⟩ : ∃ A ∈ P, ∃ B ∈ P, Φ A = Φ B ∧ A ≠ B := by
      by_contra! hall; exact hinj fun A hA B hB hΦeq ↦ hall A hA B hB hΦeq
    exact h_of_coll A hA B hB hne hΦeq

/-! ### 4. Linear Complexity Lower Bounds via Stirling's Formula -/

private lemma log_two_le_one : Real.log 2 ≤ 1 :=
  (Real.log_le_iff_le_exp two_pos).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])

private lemma log_factorial_le (t : ℕ) (ht : 1 ≤ t) :
    Real.log (Nat.factorial t : ℝ) ≤ (t : ℝ) * Real.log t - t + (1 / 2 : ℝ) * Real.log t + 1 := by
  have hant : Real.log (Stirling.stirlingSeq (t - 1 + 1)) ≤ Real.log (Stirling.stirlingSeq 1) :=
    Stirling.log_stirlingSeq'_antitone (Nat.zero_le (t - 1))
  rw [show t - 1 + 1 = t by omega, Stirling.log_stirlingSeq_formula t,
    Stirling.log_stirlingSeq_formula 1] at hant
  have ht_pos : (0 : ℝ) < t := by positivity
  have hlog2t : Real.log (2 * (t : ℝ)) = Real.log 2 + Real.log t :=
    Real.log_mul two_ne_zero ht_pos.ne'
  have hlog_div : Real.log ((t : ℝ) / Real.exp 1) = Real.log t - 1 := by
    rw [Real.log_div ht_pos.ne' (Real.exp_ne_zero 1), Real.log_exp]
  have hlog1 : Real.log (Nat.factorial 1 : ℝ) = 0 := by simp
  have hlog_div1 : Real.log (((1 : ℕ) : ℝ) / Real.exp 1) = -1 := by
    rw [Nat.cast_one, one_div, Real.log_inv, Real.log_exp]
  rw [hlog2t, hlog_div, hlog1, hlog_div1] at hant
  simp only [Nat.cast_one, mul_one, one_mul] at hant; linarith

private lemma neg_two_mul_le_log_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -2 * x ≤ Real.log (1 - x) := by
  have h1x : 0 < 1 - x := by linarith
  rw [Real.le_log_iff_exp_le h1x]
  have hquad : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hprod : 1 ≤ (1 - x) * Real.exp (2 * x) :=
    hquad.trans (mul_le_mul_of_nonneg_left hexp h1x.le)
  calc
    Real.exp (-2 * x) = Real.exp (-2 * x) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-2 * x) * ((1 - x) * Real.exp (2 * x)) :=
      mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = (1 - x) * (Real.exp (-2 * x) * Real.exp (2 * x)) := by ring
    _ = 1 - x := by rw [← Real.exp_add]; simp

private lemma log_choose_half_ge {t N : ℕ} (ht : 1 ≤ t) (hKN : (2 * t) ^ 2 < N) :
    (1 / 2 : ℝ) * (2 * t : ℕ) * (Real.log N + 1 - Real.log (2 * t : ℕ)) -
      (1 / 2 : ℝ) * Real.log (2 * t : ℕ) + ((1 / 2 : ℝ) * Real.log 2 - 2) ≤
        Real.log (((N / 2).choose t : ℕ) : ℝ) := by
  set M := N / 2; set K := 2 * t
  have ht2 : t ≤ t * t := Nat.le_mul_self t
  have h4t2 : 4 * (t * t) < N := by
    have hsq : K ^ 2 = 4 * (t * t) := by dsimp only [K]; ring
    omega
  have htM : t ≤ M := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < t := by positivity
  let x : ℝ := (K : ℝ) / (N : ℝ)
  have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have hx1 : x ≤ 1 / 2 := by
    dsimp only [x]; rw [div_le_iff₀ hN_pos]
    have hK2 : 2 * K ≤ N := by dsimp only [K]; omega
    have hcast : (2 * K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hK2
    linarith
  have hterm : ∀ i ∈ Finset.range t,
      Real.log N - Real.log 2 - 2 * x ≤ Real.log ((M - i : ℕ) : ℝ) := fun i hi ↦ by
    have hi_lt : i < t := Finset.mem_range.mp hi
    have hnat : N ≤ 2 * (M - i) + K := by dsimp only [M, K]; omega
    have hreal : (N : ℝ) ≤ 2 * ((M - i : ℕ) : ℝ) + (K : ℝ) := by exact_mod_cast hnat
    have hlow_pos : 0 < ((N : ℝ) / 2) * (1 - x) := mul_pos (by positivity) (by linarith)
    have hlow_le : ((N : ℝ) / 2) * (1 - x) ≤ ((M - i : ℕ) : ℝ) := by
      have : ((N : ℝ) / 2) * (1 - x) = ((N : ℝ) - (K : ℝ)) / 2 := by dsimp only [x]; field_simp
      linarith
    have hlog_le := Real.log_le_log hlow_pos hlow_le
    rw [Real.log_mul (by positivity) (by linarith),
      Real.log_div hN_pos.ne' two_ne_zero] at hlog_le
    linarith [neg_two_mul_le_log_one_sub hx0 hx1]
  have hsum_le : (t : ℝ) * (Real.log N - Real.log 2 - 2 * x) ≤
      ∑ i ∈ Finset.range t, Real.log ((M - i : ℕ) : ℝ) :=
    (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] :
      (t : ℝ) * (Real.log N - Real.log 2 - 2 * x) =
        ∑ _i ∈ Finset.range t, (Real.log N - Real.log 2 - 2 * x)).trans_le
      (Finset.sum_le_sum hterm)
  have hprod_eq : (Nat.factorial t : ℝ) * (M.choose t : ℝ) =
      ∏ i ∈ Finset.range t, ((M - i : ℕ) : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose M t).symm.trans
      (Nat.descFactorial_eq_prod_range M t)
  have hprod_ne : ∀ i ∈ Finset.range t, ((M - i : ℕ) : ℝ) ≠ 0 := fun i hi ↦ by
    have hi_lt := Finset.mem_range.mp hi; exact Nat.cast_ne_zero.mpr (by omega)
  have hchoose_pos : (0 : ℝ) < (M.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htM)
  have hfact_pos : (0 : ℝ) < (Nat.factorial t : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
  rw [← Real.log_prod hprod_ne, ← hprod_eq, Real.log_mul hfact_pos.ne' hchoose_pos.ne'] at hsum_le
  have htx : (t : ℝ) * (2 * x) ≤ 1 := by
    dsimp only [x]
    rw [show (t : ℝ) * (2 * ((K : ℝ) / (N : ℝ))) = ((K : ℝ) ^ 2) / (N : ℝ) by
      dsimp only [K]; push_cast; ring, div_le_one hN_pos]
    exact_mod_cast hKN.le
  have hlogK : Real.log (K : ℝ) = Real.log 2 + Real.log t := by
    dsimp only [K]; rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero ht_pos.ne']
  have hcastK : (K : ℝ) = 2 * (t : ℝ) := by dsimp only [K]; push_cast; ring
  have hid : (1 / 2 : ℝ) * K * (Real.log N + 1 - Real.log K) - (1 / 2 : ℝ) * Real.log K +
      ((1 / 2 : ℝ) * Real.log 2 - 2) =
      (t : ℝ) * (Real.log N - Real.log 2) -
        ((t : ℝ) * Real.log t - t + (1 / 2 : ℝ) * Real.log t + 1) - 1 := by
    rw [hlogK, hcastK]; ring
  have hmul : (t : ℝ) * (Real.log N - Real.log 2 - 2 * x) =
      (t : ℝ) * (Real.log N - Real.log 2) - (t : ℝ) * (2 * x) := by ring
  linarith [log_factorial_le t ht]

/-- Sharp base-2 Stirling lower bound on $N$th linear complexity: for any even `K ≥ 2` with
`K ^ 2 < N`, if `S` has no aperiodic correlation half peak of order `k` for `1 < k ≤ K`, then
`((1 / 2) * K * (Real.log N + 1 - Real.log K) - (1 / 2) * Real.log K + (1 / 2 * Real.log 2 - 2)) /
Real.log 2 < nthLinearComplexity S N`. -/
theorem nthLinearComplexity_gt_div_log_two_of_even_not_hasAperiodicHalfPeak
    {S : ℕ → Fin 2} {K N : ℕ} (hK : 2 ≤ K) (heven : Even K) (hKN : K ^ 2 < N)
    (hno : ∀ k, 1 < k → k ≤ K → ¬ HasAperiodicHalfPeak S k N) :
    ((1 / 2 : ℝ) * K * (Real.log N + 1 - Real.log K) -
      (1 / 2 : ℝ) * Real.log K + ((1 / 2 : ℝ) * Real.log 2 - 2)) / Real.log 2 <
        nthLinearComplexity S N := by
  obtain ⟨t, ht_eq⟩ := heven
  have hK_eq : K = 2 * t := by omega
  subst hK_eq
  have ht1 : 1 ≤ t := by omega
  have hchoose_lt : (N / 2).choose t < 2 ^ nthLinearComplexity S N := by
    by_contra! hge
    obtain ⟨k, hk1, hk2t, hpeak⟩ := exists_hasAperiodicHalfPeak_of_choose_ge (by omega) hge
    exact hno k hk1 hk2t hpeak
  have hchoose_pos : (0 : ℝ) < ((N / 2).choose t : ℝ) := by
    have ht2 : t ≤ t * t := Nat.le_mul_self t
    have hsq : (2 * t) ^ 2 = 4 * (t * t) := by ring
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hcast_lt : (((N / 2).choose t : ℕ) : ℝ) < (2 : ℝ) ^ nthLinearComplexity S N := by
    exact_mod_cast hchoose_lt
  have hlog_lt := Real.log_lt_log hchoose_pos hcast_lt
  rw [Real.log_pow] at hlog_lt; rw [div_lt_iff₀ (Real.log_pos one_lt_two)]
  linarith [log_choose_half_ge ht1 hKN]

/-- Explicit-constant lower bound on $N$th linear complexity for even `K ≥ 2` with `K ^ 2 < N`:
if `S` has no aperiodic correlation half peak of order `k` for `1 < k ≤ K`, then
`(1 / 2) * K * (Real.log N + 1 - Real.log K) - (1 / 2) * Real.log K - 2 <
nthLinearComplexity S N`. -/
theorem nthLinearComplexity_gt_of_even_not_hasAperiodicHalfPeak
    {S : ℕ → Fin 2} {K N : ℕ} (hK : 2 ≤ K) (heven : Even K) (hKN : K ^ 2 < N)
    (hno : ∀ k, 1 < k → k ≤ K → ¬ HasAperiodicHalfPeak S k N) :
    (1 / 2 : ℝ) * K * (Real.log N + 1 - Real.log K) -
      (1 / 2 : ℝ) * Real.log K - 2 < nthLinearComplexity S N := by
  have hdiv :=
    nthLinearComplexity_gt_div_log_two_of_even_not_hasAperiodicHalfPeak hK heven hKN hno
  rw [div_lt_iff₀ (Real.log_pos one_lt_two)] at hdiv
  linarith [Real.log_pos one_lt_two,
    mul_le_of_le_one_right (Nat.cast_nonneg (nthLinearComplexity S N)) log_two_le_one]

/-- Absolute-constant formulation of the $N$th linear complexity lower bound for even `K ≥ 2`
with `K ^ 2 < N` and absence of aperiodic correlation half peaks up to order `K`. -/
theorem exists_const_nthLinearComplexity_gt_of_even_not_hasAperiodicHalfPeak :
    ∃ δ : ℝ, ∀ (S : ℕ → Fin 2) (K N : ℕ), 2 ≤ K → Even K → K ^ 2 < N →
      (∀ k, 1 < k → k ≤ K → ¬ HasAperiodicHalfPeak S k N) →
        (1 / 2 : ℝ) * K * (Real.log N + 1 - Real.log K) -
          (1 / 2 : ℝ) * Real.log K + δ < nthLinearComplexity S N :=
  ⟨-2, fun _ _ _ hK heven hKN hno ↦ by
    simpa only [sub_eq_add_neg] using
      nthLinearComplexity_gt_of_even_not_hasAperiodicHalfPeak hK heven hKN hno⟩

/-- Explicit-constant lower bound on $N$th linear complexity for odd `K ≥ 3` with `K ^ 2 < N`:
if `S` has no aperiodic correlation half peak of order `k` for `1 < k < K`, then
`(1 / 2) * (K - 1) * (Real.log N + 1 - Real.log (K - 1)) - (1 / 2) * Real.log (K - 1) - 2 <
nthLinearComplexity S N`. -/
theorem nthLinearComplexity_gt_of_odd_not_hasAperiodicHalfPeak
    {S : ℕ → Fin 2} {K N : ℕ} (hK : 3 ≤ K) (hodd : Odd K) (hKN : K ^ 2 < N)
    (hno : ∀ k, 1 < k → k < K → ¬ HasAperiodicHalfPeak S k N) :
    (1 / 2 : ℝ) * (K - 1 : ℕ) * (Real.log N + 1 - Real.log (K - 1 : ℕ)) -
      (1 / 2 : ℝ) * Real.log (K - 1 : ℕ) - 2 < nthLinearComplexity S N := by
  have heven : Even (K - 1) := by obtain ⟨t, rfl⟩ := hodd; exact ⟨t, by omega⟩
  have hKN1 : (K - 1) ^ 2 < N :=
    lt_trans (Nat.pow_lt_pow_left (by omega : K - 1 < K) two_ne_zero) hKN
  exact nthLinearComplexity_gt_of_even_not_hasAperiodicHalfPeak (by omega) heven hKN1
    (fun k hk1 hk ↦ hno k hk1 (by omega))

/-! ### 5. Maximum-Order Complexity and Order-2 Aperiodic Correlation -/

/-- If the $N$th maximum-order complexity of a binary sequence `S` satisfies
`(nthMaxOrderComplexity S N : ℝ) ≤ Real.logb 2 N - 2`, then `S` has a half peak in the $N$th
aperiodic correlation measure of order `2`. -/
theorem hasAperiodicHalfPeak_two_of_nthMaxOrderComplexity_le_logb {S : ℕ → Fin 2} {N : ℕ}
    (hle : (nthMaxOrderComplexity S N : ℝ) ≤ Real.logb 2 N - 2) : HasAperiodicHalfPeak S 2 N := by
  set M := nthMaxOrderComplexity S N
  have hM_nonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hN_pos : 0 < N := by
    by_contra! hN0; rw [show N = 0 by omega, Nat.cast_zero, Real.logb_zero] at hle; linarith
  have h4pow : 4 * 2 ^ M ≤ N := by
    have hrpow := (Real.le_logb_iff_rpow_le one_lt_two (by positivity : (0 : ℝ) < N)).mp
      (show ((M + 2 : ℕ) : ℝ) ≤ Real.logb 2 N by push_cast; linarith)
    rw [Real.rpow_natCast] at hrpow
    have hpow : 2 ^ (M + 2) ≤ N := by exact_mod_cast hrpow
    have : 2 ^ (M + 2) = 4 * 2 ^ M := by ring
    omega
  obtain ⟨f, hf⟩ := exists_isNLFSRGenerated_nthMaxOrderComplexity S N
  obtain ⟨g, hg⟩ := (exists_mvPolynomial_isNLFSRGenerated_iff_exists_fun
    (prefixSeq S N)).mp ⟨f, hf⟩
  have hg_S : ∀ i : ℕ, i + M < N → S (i + M) = g (fun j : Fin M ↦ S (i + (j : ℕ))) := by
    intro i hi; simpa only [prefixSeq_apply] using hg i hi
  let window : Fin (2 ^ M + 1) → (Fin M → Fin 2) := fun i j ↦ S ((i : ℕ) + (j : ℕ))
  obtain ⟨i₁, i₂, hne, hwin⟩ := Fintype.exists_ne_map_eq_of_card_lt window (by simp)
  obtain ⟨d₁, d₂, hd12, hd2_le, hbase⟩ :
      ∃ d₁ d₂ : ℕ, d₁ < d₂ ∧ d₂ ≤ 2 ^ M ∧ ∀ j : Fin M, S (d₁ + (j : ℕ)) = S (d₂ + (j : ℕ)) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(i₁ : ℕ), (i₂ : ℕ), hlt, by omega, fun j ↦ congrFun hwin j⟩
    · exact ⟨(i₂ : ℕ), (i₁ : ℕ), hgt, by omega, fun j ↦ (congrFun hwin j).symm⟩
  have hmatch : ∀ n : ℕ, n + d₂ < N → S (n + d₁) = S (n + d₂) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn; by_cases hnM : n < M
      · rw [add_comm n d₁, add_comm n d₂]; exact hbase ⟨n, hnM⟩
      · by_cases hM0 : M = 0
        · have h1 := hg_S (n + d₁) (by omega); have h2 := hg_S (n + d₂) (by omega)
          rw [show n + d₁ + M = n + d₁ by omega] at h1
          rw [show n + d₂ + M = n + d₂ by omega] at h2; rw [h1, h2]
          exact congrArg g (funext fun j ↦ absurd j.isLt (by omega))
        · set m := n - M
          have h1 := hg_S (m + d₁) (by omega); have h2 := hg_S (m + d₂) (by omega)
          rw [show m + d₁ + M = n + d₁ by omega] at h1
          rw [show m + d₂ + M = n + d₂ by omega] at h2; rw [h1, h2]
          refine congrArg g (funext fun j ↦ ?_)
          rw [show m + d₁ + (j : ℕ) = (m + (j : ℕ)) + d₁ by omega,
            show m + d₂ + (j : ℕ) = (m + (j : ℕ)) + d₂ by omega]
          exact ih (m + (j : ℕ)) (by omega) (by omega)
  exact hasAperiodicHalfPeak_two_of_eq_on hd12 (by omega) fun n hn ↦ hmatch n (by omega)

/-- Natural-logarithm corollary: if `(nthMaxOrderComplexity S N : ℝ) ≤ Real.log N - 2`, then `S`
has a half peak in the $N$th aperiodic correlation measure of order `2`. -/
theorem hasAperiodicHalfPeak_two_of_nthMaxOrderComplexity_le_log {S : ℕ → Fin 2} {N : ℕ}
    (hle : (nthMaxOrderComplexity S N : ℝ) ≤ Real.log N - 2) : HasAperiodicHalfPeak S 2 N := by
  have hM_nonneg : (0 : ℝ) ≤ nthMaxOrderComplexity S N := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · rw [Nat.cast_zero, Real.log_zero] at hle; linarith
  · have hlog_nonneg : 0 ≤ Real.log N :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hlog_le_logb : Real.log N ≤ Real.logb 2 N := by
      rw [← Real.log_div_log, le_div_iff₀ (Real.log_pos one_lt_two)]
      exact mul_le_of_le_one_right hlog_nonneg log_two_le_one
    exact hasAperiodicHalfPeak_two_of_nthMaxOrderComplexity_le_logb (by linarith)

/-- Contrapositive base-2 lower bound on $N$th maximum-order complexity: if `S` has no aperiodic
correlation half peak of order `2` at length `N`, then
`Real.logb 2 N - 2 < nthMaxOrderComplexity S N`. -/
theorem nthMaxOrderComplexity_gt_logb_sub_two_of_not_hasAperiodicHalfPeak
    {S : ℕ → Fin 2} {N : ℕ} (hno : ¬ HasAperiodicHalfPeak S 2 N) :
    Real.logb 2 N - 2 < nthMaxOrderComplexity S N := by
  by_contra! hle; exact hno (hasAperiodicHalfPeak_two_of_nthMaxOrderComplexity_le_logb hle)

/-- Contrapositive natural-logarithm lower bound on $N$th maximum-order complexity: if `S` has no
aperiodic correlation half peak of order `2` at length `N`, then
`Real.log N - 2 < nthMaxOrderComplexity S N`. -/
theorem nthMaxOrderComplexity_gt_log_sub_two_of_not_hasAperiodicHalfPeak
    {S : ℕ → Fin 2} {N : ℕ} (hno : ¬ HasAperiodicHalfPeak S 2 N) :
    Real.log N - 2 < nthMaxOrderComplexity S N := by
  by_contra! hle; exact hno (hasAperiodicHalfPeak_two_of_nthMaxOrderComplexity_le_log hle)

/-! ### 6. Concrete Non-Vacuity Witnesses -/

private lemma not_hasAperiodicHalfPeak_sparse_ten :
    ¬ HasAperiodicHalfPeak (fun n : ℕ ↦ if n = 0 ∨ n = 4 then 1 else 0) 2 10 := by
  let S : ℕ → Fin 2 := fun n ↦ if n = 0 ∨ n = 4 then 1 else 0
  have hdec : ∀ (u : Fin 11) (d₀ d₁ : Fin 10), d₀ < d₁ → (u : ℕ) + (d₁ : ℕ) ≤ 10 →
      (corrSum S (u : ℕ) ![(d₀ : ℕ), (d₁ : ℕ)]).natAbs ≤ 4 := by
    simp only [corrSum_def]
    decide
  have hle : aperiodicCorrelation S 2 10 ≤ 4 := by
    refine aperiodicCorrelation_le_of_forall fun U D hU hD hUD ↦ ?_
    rcases Nat.eq_zero_or_pos U with rfl | hU_pos
    · exact (corrSum_natAbs_le _ 0 D).trans (by decide)
    · have hd1_lt : D 1 < 10 := by have := hUD 1; omega
      have hd01 : D 0 < D 1 := hD (by decide : (0 : Fin 2) < 1)
      have hD_eq : D = ![D 0, D 1] := funext fun j ↦ by fin_cases j <;> rfl
      rw [hD_eq]; exact hdec ⟨U, by omega⟩ ⟨D 0, by omega⟩ ⟨D 1, hd1_lt⟩ hd01 (hUD 1)
  change ¬ HasAperiodicHalfPeak S 2 10; rw [hasAperiodicHalfPeak_iff_nat]; omega

/-- Concrete non-vacuity witness simultaneously instantiating the periodic full-peak existence
theorem, the aperiodic half-peak existence theorem, the even- and odd-order Stirling linear
complexity lower bounds, and the base-2 and natural-logarithm maximum-order complexity bounds. -/
theorem complexityCorrelation_witness :
    (∃ k, 1 < k ∧ k ≤ 5 ∧
      HasPeriodicFullPeak (fun n ↦ ⟨n % 2, Nat.mod_lt n (by decide)⟩) k 4) ∧
    (∃ k, 1 < k ∧ k ≤ 4 ∧
      HasAperiodicHalfPeak (fun n ↦ ⟨n % 2, Nat.mod_lt n (by decide)⟩) k 8) ∧
    ((1 / 2 : ℝ) * (2 : ℕ) * (Real.log (10 : ℕ) + 1 - Real.log (2 : ℕ)) -
      (1 / 2 : ℝ) * Real.log (2 : ℕ) - 2 <
        nthLinearComplexity (fun n ↦ if n = 0 ∨ n = 4 then 1 else 0) 10) ∧
    (Real.logb 2 (10 : ℕ) - 2 <
        nthMaxOrderComplexity (fun n ↦ if n = 0 ∨ n = 4 then 1 else 0) 10 ∧
      Real.log (10 : ℕ) - 2 <
        nthMaxOrderComplexity (fun n ↦ if n = 0 ∨ n = 4 then 1 else 0) 10) ∧
    (1 ≤ nthMaxOrderComplexity (fun n ↦ ⟨n % 2, Nat.mod_lt n (by decide)⟩) 32 ∧
      HasAperiodicHalfPeak (fun n ↦ ⟨n % 2, Nat.mod_lt n (by decide)⟩) 2 32) := by
  let alt : ℕ → Fin 2 := fun n ↦ ⟨n % 2, Nat.mod_lt n (by decide)⟩
  have halt_per : Function.Periodic alt 4 := fun n ↦ by ext; dsimp only [alt]; omega
  have hpow : 2 ^ nthLinearComplexity alt 8 ≤ 2 ^ 2 :=
    Nat.pow_le_pow_right (by decide) (nthLinearComplexity_alt_le 8)
  have halt_L8 : 2 ^ nthLinearComplexity alt (2 * 4) ≤
      ∑ i ∈ Finset.range ((5 - 1) / 2 + 1), (4 : ℕ).choose i := by
    change 2 ^ nthLinearComplexity alt 8 ≤ _
    have hsum : (∑ i ∈ Finset.range ((5 - 1) / 2 + 1), (4 : ℕ).choose i) = 11 := by decide
    omega
  have halt_aper : 2 ^ nthLinearComplexity alt 8 ≤ (8 / 2 : ℕ).choose 2 := by
    have hch : (8 / 2 : ℕ).choose 2 = 6 := by decide
    omega
  have hno_odd : ∀ k, 1 < k → k < 3 →
      ¬ HasAperiodicHalfPeak (fun n ↦ if n = 0 ∨ n = 4 then 1 else 0) k 10 := by
    intro k hk1 hk3; rw [show k = 2 by omega]; exact not_hasAperiodicHalfPeak_sparse_ten
  have hM_ge : 1 ≤ nthMaxOrderComplexity alt 32 := by
    by_contra hlt
    have hM0 : nthMaxOrderComplexity alt 32 = 0 := by omega
    obtain ⟨f, hf⟩ := exists_isNLFSRGenerated_nthMaxOrderComplexity alt 32
    obtain ⟨g, hg⟩ := (exists_mvPolynomial_isNLFSRGenerated_iff_exists_fun
      (prefixSeq alt 32)).mp ⟨f, hf⟩
    have h0 := hg 0 (by rw [hM0]; decide)
    have h1 := hg 1 (by rw [hM0]; decide)
    have hfin0 : (fun j : Fin (nthMaxOrderComplexity alt 32) ↦
        prefixSeq alt 32 ⟨0 + (j : ℕ), by omega⟩) =
        fun j : Fin (nthMaxOrderComplexity alt 32) ↦
          prefixSeq alt 32 ⟨1 + (j : ℕ), by omega⟩ :=
      funext fun j ↦ absurd (lt_of_lt_of_eq j.isLt hM0) (Nat.not_lt_zero _)
    rw [hfin0] at h0
    have heq := h0.trans h1.symm
    simp only [prefixSeq_apply, hM0, Nat.add_zero] at heq
    have hval := congrArg Fin.val heq
    dsimp only [alt] at hval
    norm_num at hval
  have hM_le : nthMaxOrderComplexity alt 32 ≤ 1 := by
    let f : MvPolynomial (Fin 1) (ZMod 2) := 1 + MvPolynomial.X 0
    refine nthMaxOrderComplexity_le_of_isNLFSRGenerated (f := f)
      (isNLFSRGenerated_iff.mpr fun i hi ↦ ?_)
    simp only [prefixSeq_apply, f, map_add, map_one, MvPolynomial.eval_X,
      Fin.val_zero, Nat.add_zero]
    rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with h | h
    · dsimp only [alt]; rw [Nat.add_mod, h]; decide
    · dsimp only [alt]; rw [Nat.add_mod, h]; decide
  have hM_log : (nthMaxOrderComplexity alt 32 : ℝ) ≤ Real.log (32 : ℕ) - 2 := by
    have hexp_q : Real.exp (3 / 20 : ℝ) ≤ 20 / 17 := by
      have h1 : (17 / 20 : ℝ) ≤ Real.exp (-(3 / 20 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(3 / 20 : ℝ))]
      have hpos : (0 : ℝ) ≤ (20 / 17 : ℝ) * Real.exp (3 / 20 : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left h1 hpos
      have hexp_mul : Real.exp (3 / 20 : ℝ) * Real.exp (-(3 / 20 : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith
    have hexp_35 : Real.exp (3 / 5 : ℝ) ≤ 2 := by
      have hpow4 : (Real.exp (3 / 20 : ℝ)) ^ 4 ≤ (20 / 17 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hexp_q 4
      have heq4 : (Real.exp (3 / 20 : ℝ)) ^ 4 = Real.exp (3 / 5 : ℝ) := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith [hpow4, heq4, (by norm_num : (20 / 17 : ℝ) ^ 4 ≤ 2)]
    have hlog2 : (3 / 5 : ℝ) ≤ Real.log 2 := (Real.le_log_iff_exp_le two_pos).mpr hexp_35
    have hlog32 : Real.log (32 : ℕ) = 5 * Real.log 2 := by
      rw [show ((32 : ℕ) : ℝ) = (2 : ℝ) ^ 5 by norm_num, Real.log_pow]; ring
    have hM_real : (nthMaxOrderComplexity alt 32 : ℝ) ≤ 1 := by exact_mod_cast hM_le
    linarith
  exact ⟨exists_hasPeriodicFullPeak_of_sum_choose_ge halt_per (by decide) (by decide) halt_L8,
    exists_hasAperiodicHalfPeak_of_choose_ge (by decide) halt_aper,
    nthLinearComplexity_gt_of_odd_not_hasAperiodicHalfPeak (K := 3) (by decide) (by decide)
      (by decide) hno_odd,
    ⟨nthMaxOrderComplexity_gt_logb_sub_two_of_not_hasAperiodicHalfPeak
        not_hasAperiodicHalfPeak_sparse_ten,
      nthMaxOrderComplexity_gt_log_sub_two_of_not_hasAperiodicHalfPeak
        not_hasAperiodicHalfPeak_sparse_ten⟩,
    ⟨hM_ge, hasAperiodicHalfPeak_two_of_nthMaxOrderComplexity_le_log hM_log⟩⟩

end Papers.arxiv_2107_11840
