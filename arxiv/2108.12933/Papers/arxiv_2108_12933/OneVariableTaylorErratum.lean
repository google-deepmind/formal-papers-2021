module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khodr Shamseddine, "On the analyticity of
   WLUD^\infty functions of one variable and WLUD^\infty functions of several variables in a
   complete non-Archimedean valued field", arXiv:2108.12933 (v2),
   https://arxiv.org/abs/2108.12933. Original paper copyright (c) 2021 Khodr Shamseddine,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2108_12933.HahnValuation
public import Papers.arxiv_2108_12933.OneVariableDefs

import Papers.arxiv_2108_12933.OneVariableWLUD

/-!
# Counterexample to the Unamended One-Variable Non-Archimedean Taylor Remainder Formula

This module formalizes a counterexample to the unamended one-variable Taylor remainder statement
(``, Section 2, lines 191–200 of `arXiv:2108.12933v2`), proved in Lean with
standard axioms over any complete real-closed non-Archimedean ordered `ℝ`-algebra field `𝒩` whose
skeleton group is Archimedean, and instantiated concretely on `Lex (HahnSeries ℚ ℝ)`.

For an infinitesimal `d > 0` with `0 < hahnVal d`, the pairwise disjoint clopen valuation balls
`C_n = {t : 𝒩 | hahnVal (d ^ n) < hahnVal (t - d ^ n)}` (`n ≥ 1`) support the locally constant
shell function `f(t) = d ^ (n ^ 2)` on `C_n` and `0` outside `⋃_{n ≥ 1} C_n`. Every iterated
ordered derivative `iterOrderedDeriv j f` (`j ≥ 1`) vanishes identically on `𝒩`, `f` is
`WLUD^∞` on `Set.univ` (hence `iterOrderedDeriv j f` is also `WLUD^2` on `Set.univ` for all `j`),
yet every `U ∈ nhds 0` contains `y = d ^ n` for large `n ≥ 1`, where `f y = d ^ (n ^ 2) > 0`
while `taylorPoly k f 0 y + iterOrderedDeriv (k + 1) f c / (k + 1)! * (y - 0)^(k + 1) = 0` for
every `c : 𝒩`.

## Main declarations

* `Nonarchimedean.exists_isWLUDInftyOn_not_taylor_remainder`: over any non-Archimedean linearly
  ordered field `𝒩` with Archimedean skeleton group in its order topology (in particular, any field
  satisfying all standing assumptions of `arXiv:2108.12933v2`), for every `k : ℕ` there exists
  `f : 𝒩 → 𝒩` that is `WLUD^∞` on `Set.univ` with `WLUD^2` iterated derivatives up to order `k`
  for which the Lagrange Taylor remainder formula around `0` fails on every neighborhood of `0`.
* `Nonarchimedean.exists_isWLUDInftyOn_not_taylor_remainder_lex_hahnSeries`: concrete instantiation
  on the canonical real-closed Hahn field `Lex (HahnSeries ℚ ℝ)`.

## Source correspondence

* Section 2, Taylor's Theorem with Remainder (``, lines 191–200 of
  `arXiv:2108.12933v2`): counterexample demonstrating necessity of the hypothesis
  `iterOrderedDeriv (k + 2) f x ≠ 0` added in `Nonarchimedean.taylor_theorem_with_remainder`
  (`Papers/arxiv_2108_12933/OneVariableCalculus.lean`).

## Formalization Notes

* In `arXiv:2108.12933v2`, Section 2, `` (lines 191–200), the statement of
  Taylor's theorem with remainder omits the nondegeneracy hypothesis $f^{(k+2)}(x) \neq 0$ at the
  expansion point $x \in A$. `Nonarchimedean.exists_isWLUDInftyOn_not_taylor_remainder` and
  `Nonarchimedean.exists_isWLUDInftyOn_not_taylor_remainder_lex_hahnSeries` verify that without
  this hypothesis, the conclusion fails for every $k \in \mathbb{N}$ even when $A = \mathcal{N}$
  and $f \in \mathrm{WLUD}^\infty(\mathcal{N})$.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2108_12933

open scoped _root_.Papers.arxiv_2108_12933.FiniteArchimedeanClass Nonarchimedean
open scoped _root_.Papers.arxiv_2108_12933.HahnSeries

namespace Nonarchimedean

private lemma mem_Ioo_sub_add_iff {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
    {x x₀ δ : 𝒩} :
    x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) ↔ |x - x₀| < δ := by
  rw [Set.mem_Ioo, abs_sub_lt_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

section ShellConstruction

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
  [Archimedean (FiniteArchimedeanClass 𝒩)]

private def shellSet (d : 𝒩) (n : ℕ) : Set 𝒩 :=
  {t : 𝒩 | hahnVal (d ^ n) < hahnVal (t - d ^ n)}

private noncomputable def shellBump (d : 𝒩) (t : 𝒩) : 𝒩 := by
  classical exact if h : ∃ n : ℕ, 1 ≤ n ∧ t ∈ shellSet d n then d ^ (h.choose ^ 2) else 0

private lemma pow_mem_shellSet {d : 𝒩} (hd : d ≠ 0) (n : ℕ) : d ^ n ∈ shellSet d n := by
  change hahnVal (d ^ n) < hahnVal (d ^ n - d ^ n)
  rw [sub_self, hahnVal_zero, lt_top_iff_ne_top]
  exact hahnVal_ne_top_of_ne_zero (pow_ne_zero n hd)

private lemma hahnVal_eq_of_mem_shellSet {d t : 𝒩} {n : ℕ} (ht : t ∈ shellSet d n) :
    hahnVal t = hahnVal (d ^ n) := by
  have heq : t = d ^ n + (t - d ^ n) := by ring
  rw [heq]
  exact hahnVal_add_eq_left_of_lt ht

private lemma zero_notMem_shellSet (d : 𝒩) (n : ℕ) : (0 : 𝒩) ∉ shellSet d n := by
  change ¬ hahnVal (d ^ n) < hahnVal (0 - d ^ n)
  rw [zero_sub, hahnVal_neg]
  exact lt_irrefl _

private lemma shellBump_zero (d : 𝒩) : shellBump d 0 = 0 := by
  classical
  have hno : ¬ ∃ n : ℕ, 1 ≤ n ∧ (0 : 𝒩) ∈ shellSet d n := by
    rintro ⟨n, -, hn⟩
    exact zero_notMem_shellSet d n hn
  change (if h : ∃ n : ℕ, 1 ≤ n ∧ (0 : 𝒩) ∈ shellSet d n then d ^ (h.choose ^ 2) else 0) = 0
  exact dite_eq_right hno

private lemma hahnVal_d_toReal_pos {d : 𝒩} (hd_pos : 0 < d) (hd_val : (0 : EReal) < hahnVal d) :
    hahnVal d = ((hahnVal d).toReal : EReal) ∧ 0 < (hahnVal d).toReal := by
  have hcoe := (EReal.coe_toReal (hahnVal_ne_top_of_ne_zero hd_pos.ne') (hahnVal_ne_bot d)).symm
  have hpos : 0 < (hahnVal d).toReal := by
    have hd' : ((0 : ℝ) : EReal) < ((hahnVal d).toReal : EReal) := hcoe ▸ hd_val
    exact EReal.coe_lt_coe_iff.mp hd'
  exact ⟨hcoe, hpos⟩

private lemma hahnVal_pow_eq_coe {d : 𝒩} (hd_pos : 0 < d) (hd_val : (0 : EReal) < hahnVal d)
    (n : ℕ) :
    hahnVal (d ^ n) = (((n : ℝ) * (hahnVal d).toReal : ℝ) : EReal) := by
  obtain ⟨hcoe, -⟩ := hahnVal_d_toReal_pos hd_pos hd_val
  conv_lhs => rw [hahnVal_pow, hcoe]
  rw [← EReal.coe_natCast, ← EReal.coe_mul]

private lemma shellSet_disjoint {d t : 𝒩} (hd_pos : 0 < d) (hd_val : (0 : EReal) < hahnVal d)
    {m n : ℕ} (hm : t ∈ shellSet d m) (hn : t ∈ shellSet d n) : m = n := by
  obtain ⟨-, hv_pos⟩ := hahnVal_d_toReal_pos hd_pos hd_val
  have heq : hahnVal (d ^ m) = hahnVal (d ^ n) :=
    (hahnVal_eq_of_mem_shellSet hm).symm.trans (hahnVal_eq_of_mem_shellSet hn)
  rw [hahnVal_pow_eq_coe hd_pos hd_val m, hahnVal_pow_eq_coe hd_pos hd_val n,
    EReal.coe_eq_coe_iff] at heq
  have hnat : (m : ℝ) = (n : ℝ) := mul_right_cancel₀ hv_pos.ne' heq
  exact Nat.cast_injective hnat

private lemma shellBump_of_mem {d t : 𝒩} (hd_pos : 0 < d) (hd_val : (0 : EReal) < hahnVal d)
    {n : ℕ} (hn1 : 1 ≤ n) (ht : t ∈ shellSet d n) :
    shellBump d t = d ^ (n ^ 2) := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ t ∈ shellSet d m := ⟨n, hn1, ht⟩
  have hdite : shellBump d t = d ^ (hex.choose ^ 2) := dite_eq_left hex
  rw [hdite, shellSet_disjoint hd_pos hd_val hex.choose_spec.2 ht]

private lemma shellBump_of_not_exists {d t : 𝒩} (h : ¬ ∃ n : ℕ, 1 ≤ n ∧ t ∈ shellSet d n) :
    shellBump d t = 0 := by
  classical
  exact dite_eq_right h

private lemma exists_ball_const_of_ne_zero [Nontrivial (FiniteArchimedeanClass 𝒩)]
    {d p : 𝒩} (hd_pos : 0 < d) (hd_val : (0 : EReal) < hahnVal d) (hp : p ≠ 0) :
    ∃ r > 0, ∀ t ∈ Set.Ioo (p - r) (p + r), shellBump d t = shellBump d p := by
  obtain ⟨-, hv_pos⟩ := hahnVal_d_toReal_pos hd_pos hd_val
  by_cases hex : ∃ n : ℕ, 1 ≤ n ∧ p ∈ shellSet d n
  · obtain ⟨n, hn1, hp_mem⟩ := hex
    let r := d ^ (n + 1)
    have hr_pos : 0 < r := pow_pos hd_pos (n + 1)
    refine ⟨r, hr_pos, fun t ht ↦ ?_⟩
    have ht_abs : |t - p| ≤ |r| := by
      rw [abs_of_pos hr_pos]
      exact (mem_Ioo_sub_add_iff.mp ht).le
    have hr_le : hahnVal r ≤ hahnVal (t - p) := hahnVal_le_of_abs_ge ht_abs
    have hlt_pow : hahnVal (d ^ n) < hahnVal r := by
      rw [hahnVal_pow_eq_coe hd_pos hd_val n, hahnVal_pow_eq_coe hd_pos hd_val (n + 1),
        EReal.coe_lt_coe_iff]
      push_cast
      linarith
    have ht_mem : t ∈ shellSet d n := by
      change hahnVal (d ^ n) < hahnVal (t - d ^ n)
      have hmin : hahnVal (d ^ n) < min (hahnVal (t - p)) (hahnVal (p - d ^ n)) :=
        lt_min (hlt_pow.trans_le hr_le) hp_mem
      have hsum : t - d ^ n = (t - p) + (p - d ^ n) := by ring
      rw [hsum]
      exact hmin.trans_le (min_hahnVal_le_hahnVal_add _ _)
    rw [shellBump_of_mem hd_pos hd_val hn1 ht_mem, shellBump_of_mem hd_pos hd_val hn1 hp_mem]
  · obtain ⟨r, hr_pos, hr_val⟩ :=
      exists_pos_hahnVal_gt (𝒩 := 𝒩) (lt_top_iff_ne_top.mpr (hahnVal_ne_top_of_ne_zero hp))
    refine ⟨r, hr_pos, fun t ht ↦ ?_⟩
    have ht_abs : |t - p| ≤ |r| := by
      rw [abs_of_pos hr_pos]
      exact (mem_Ioo_sub_add_iff.mp ht).le
    have hp_lt_tp : hahnVal p < hahnVal (t - p) := hr_val.trans_le (hahnVal_le_of_abs_ge ht_abs)
    have ht_not : ¬ ∃ n : ℕ, 1 ≤ n ∧ t ∈ shellSet d n := by
      rintro ⟨n, hn1, ht_mem⟩
      have hval_t1 : hahnVal t = hahnVal (d ^ n) := hahnVal_eq_of_mem_shellSet ht_mem
      have hval_t2 : hahnVal t = hahnVal p := by
        have heq : t = p + (t - p) := by ring
        rw [heq]
        exact hahnVal_add_eq_left_of_lt hp_lt_tp
      have hp_eq : hahnVal p = hahnVal (d ^ n) := hval_t2.symm.trans hval_t1
      have hdn_lt_pt : hahnVal (d ^ n) < hahnVal (p - t) := by
        rw [← neg_sub t p, hahnVal_neg, ← hp_eq]
        exact hp_lt_tp
      have hp_in : p ∈ shellSet d n := by
        change hahnVal (d ^ n) < hahnVal (p - d ^ n)
        have hsum : p - d ^ n = (p - t) + (t - d ^ n) := by ring
        rw [hsum]
        exact (lt_min hdn_lt_pt ht_mem).trans_le (min_hahnVal_le_hahnVal_add _ _)
      exact hex ⟨n, hn1, hp_in⟩
    rw [shellBump_of_not_exists ht_not, shellBump_of_not_exists hex]

private lemma shellBump_one_side_bound {d x y ε : 𝒩} (hd_pos : 0 < d)
    (hd_val : (0 : EReal) < hahnVal d) {k M n : ℕ} (hM_k : k + 2 ≤ M)
    (hε : 0 < ε)
    (hM_val : |(hahnVal ε).toReal| + 1 < (M : ℝ) * (hahnVal d).toReal)
    (hnM : M ≤ n) (hn1 : 1 ≤ n)
    (hx_mem : x ∈ shellSet d n) (hy_not : y ∉ shellSet d n)
    (hy_val : shellBump d y = 0 ∨ ∃ m : ℕ, n < m ∧ shellBump d y = d ^ (m ^ 2)) :
    |shellBump d y - shellBump d x| ≤ ε * |y - x| ^ k := by
  obtain ⟨-, hv_pos⟩ := hahnVal_d_toReal_pos hd_pos hd_val
  let v := (hahnVal d).toReal
  have hyx_le : hahnVal (y - x) ≤ hahnVal (d ^ n) := by
    by_contra hgt
    rw [not_le] at hgt
    have hy_in : y ∈ shellSet d n := by
      change hahnVal (d ^ n) < hahnVal (y - d ^ n)
      have hsum : y - d ^ n = (y - x) + (x - d ^ n) := by ring
      rw [hsum]
      exact (lt_min hgt hx_mem).trans_le (min_hahnVal_le_hahnVal_add _ _)
    exact hy_not hy_in
  have hyx_ne : y - x ≠ 0 := by
    intro h0
    rw [h0, hahnVal_zero, top_le_iff] at hyx_le
    exact hahnVal_ne_top_of_ne_zero (pow_ne_zero n hd_pos.ne') hyx_le
  have hfx : shellBump d x = d ^ (n ^ 2) := shellBump_of_mem hd_pos hd_val hn1 hx_mem
  have hf_diff_lb : hahnVal (d ^ (n ^ 2)) ≤ hahnVal (shellBump d y - shellBump d x) := by
    rw [hfx]
    rcases hy_val with hy0 | ⟨m, hnm, hym⟩
    · rw [hy0, zero_sub, hahnVal_neg]
    · rw [hym]
      have hle : hahnVal (d ^ (n ^ 2)) ≤ hahnVal (d ^ (m ^ 2)) := by
        rw [hahnVal_pow_eq_coe hd_pos hd_val (n ^ 2), hahnVal_pow_eq_coe hd_pos hd_val (m ^ 2),
          EReal.coe_le_coe_iff]
        have hsq : (n ^ 2 : ℕ) ≤ m ^ 2 := Nat.pow_le_pow_left hnm.le 2
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsq) hv_pos.le
      exact (le_min hle le_rfl).trans (min_hahnVal_le_hahnVal_sub _ _)
  let ve := (hahnVal ε).toReal
  have hε_coe : hahnVal ε = (ve : EReal) :=
    (EReal.coe_toReal (hahnVal_ne_top_of_ne_zero hε.ne') (hahnVal_ne_bot ε)).symm
  let vyx := (hahnVal (y - x)).toReal
  have hyx_coe : hahnVal (y - x) = (vyx : EReal) :=
    (EReal.coe_toReal (hahnVal_ne_top_of_ne_zero hyx_ne) (hahnVal_ne_bot (y - x))).symm
  have hvyx_le : vyx ≤ (n : ℝ) * v := by
    rw [hyx_coe, hahnVal_pow_eq_coe hd_pos hd_val n, EReal.coe_le_coe_iff] at hyx_le
    exact hyx_le
  have hrhs_val : hahnVal (ε * (y - x) ^ k) = ((ve + (k : ℝ) * vyx : ℝ) : EReal) := by
    rw [hahnVal_mul, hahnVal_pow, hε_coe, hyx_coe, ← EReal.coe_natCast, ← EReal.coe_mul,
      ← EReal.coe_add]
  have hstrict : hahnVal (ε * (y - x) ^ k) < hahnVal (d ^ (n ^ 2)) := by
    rw [hrhs_val, hahnVal_pow_eq_coe hd_pos hd_val (n ^ 2), EReal.coe_lt_coe_iff]
    push_cast
    have hn_ge_M : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnM
    have hn_ge_k2 : (k : ℝ) + 2 ≤ (n : ℝ) := by
      have hkM : (k : ℝ) + 2 ≤ (M : ℝ) := by exact_mod_cast hM_k
      linarith
    have hve_le : ve ≤ |ve| := le_abs_self ve
    have hkv : (k : ℝ) * vyx ≤ (k : ℝ) * ((n : ℝ) * v) :=
      mul_le_mul_of_nonneg_left hvyx_le (Nat.cast_nonneg k)
    have hquad : (M : ℝ) * v ≤ (n : ℝ) ^ 2 * v - (k : ℝ) * ((n : ℝ) * v) := by
      have hsub : (M : ℝ) ≤ (n : ℝ) * ((n : ℝ) - (k : ℝ)) := by
        calc (M : ℝ) ≤ 1 * (n : ℝ) := by linarith
          _ ≤ ((n : ℝ) - (k : ℝ)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
          _ = (n : ℝ) * ((n : ℝ) - (k : ℝ)) := mul_comm _ _
      calc (M : ℝ) * v ≤ (n : ℝ) * ((n : ℝ) - (k : ℝ)) * v :=
            mul_le_mul_of_nonneg_right hsub hv_pos.le
        _ = (n : ℝ) ^ 2 * v - (k : ℝ) * ((n : ℝ) * v) := by ring
    change ve + (k : ℝ) * vyx < (n : ℝ) ^ 2 * v
    change |ve| + 1 < (M : ℝ) * v at hM_val
    linarith
  have habs_lt := abs_lt_abs_of_hahnVal_lt (hstrict.trans_le hf_diff_lb)
  rw [abs_mul, abs_of_pos hε, abs_pow] at habs_lt
  exact habs_lt.le

private lemma shellBump_diff_bound_zero {d : 𝒩} (hd_pos : 0 < d)
    (hd_val : (0 : EReal) < hahnVal d) (k : ℕ) {ε : 𝒩} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Set.Ioo (0 - δ) (0 + δ), ∀ y ∈ Set.Ioo (0 - δ) (0 + δ),
      |shellBump d y - shellBump d x| ≤ ε * |y - x| ^ k := by
  obtain ⟨-, hv_pos⟩ := hahnVal_d_toReal_pos hd_pos hd_val
  obtain ⟨N₀, hN₀⟩ := Archimedean.arch (|(hahnVal ε).toReal| + 2) hv_pos
  let M := max (k + 2) (N₀ + 1)
  have hM_k : k + 2 ≤ M := le_max_left _ _
  have hM_val : |(hahnVal ε).toReal| + 1 < (M : ℝ) * (hahnVal d).toReal := by
    have hle : (N₀ : ℝ) ≤ (M : ℝ) := by
      have h1 : N₀ ≤ M := (Nat.le_succ N₀).trans (le_max_right _ _)
      exact_mod_cast h1
    have hN₀' : |(hahnVal ε).toReal| + 2 ≤ (N₀ : ℝ) * (hahnVal d).toReal := by
      simpa [nsmul_eq_mul] using hN₀
    have hMN : (N₀ : ℝ) * (hahnVal d).toReal ≤ (M : ℝ) * (hahnVal d).toReal :=
      mul_le_mul_of_nonneg_right hle hv_pos.le
    linarith
  let δ := d ^ M
  have hδ_pos : 0 < δ := pow_pos hd_pos M
  have h_idx_ge : ∀ {t : 𝒩} {n : ℕ}, t ∈ Set.Ioo (0 - δ) (0 + δ) → t ∈ shellSet d n → M ≤ n := by
    intro t n ht htn
    have ht_abs : |t| ≤ |δ| := by
      rw [abs_of_pos hδ_pos]
      have ht' := mem_Ioo_sub_add_iff.mp ht
      simpa using ht'.le
    have hval_le : hahnVal δ ≤ hahnVal t := hahnVal_le_of_abs_ge ht_abs
    rw [hahnVal_eq_of_mem_shellSet htn, hahnVal_pow_eq_coe hd_pos hd_val M,
      hahnVal_pow_eq_coe hd_pos hd_val n, EReal.coe_le_coe_iff] at hval_le
    have hreal : (M : ℝ) ≤ (n : ℝ) := le_of_mul_le_mul_right hval_le hv_pos
    exact_mod_cast hreal
  refine ⟨δ, hδ_pos, fun x hx y hy ↦ ?_⟩
  by_cases hex_x : ∃ n : ℕ, 1 ≤ n ∧ x ∈ shellSet d n
  · obtain ⟨n, hn1, hxn⟩ := hex_x
    have hnM : M ≤ n := h_idx_ge hx hxn
    by_cases hex_y : ∃ m : ℕ, 1 ≤ m ∧ y ∈ shellSet d m
    · obtain ⟨m, hm1, hym⟩ := hex_y
      have hmM : M ≤ m := h_idx_ge hy hym
      rcases lt_trichotomy n m with hnm | rfl | hmn
      · have hy_not_n : y ∉ shellSet d n := fun hyn ↦
          hnm.ne (shellSet_disjoint hd_pos hd_val hyn hym)
        exact shellBump_one_side_bound hd_pos hd_val hM_k hε hM_val hnM hn1 hxn hy_not_n
          (Or.inr ⟨m, hnm, shellBump_of_mem hd_pos hd_val hm1 hym⟩)
      · rw [shellBump_of_mem hd_pos hd_val hn1 hxn, shellBump_of_mem hd_pos hd_val hm1 hym,
          sub_self, abs_zero]
        positivity
      · have hx_not_m : x ∉ shellSet d m := fun hxm ↦
          hmn.ne (shellSet_disjoint hd_pos hd_val hxm hxn)
        have hswap := shellBump_one_side_bound hd_pos hd_val hM_k hε hM_val hmM hm1 hym hx_not_m
          (Or.inr ⟨n, hmn, shellBump_of_mem hd_pos hd_val hn1 hxn⟩)
        rwa [abs_sub_comm (shellBump d x) (shellBump d y), abs_sub_comm x y] at hswap
    · have hy_not_n : y ∉ shellSet d n := fun hyn ↦ hex_y ⟨n, hn1, hyn⟩
      exact shellBump_one_side_bound hd_pos hd_val hM_k hε hM_val hnM hn1 hxn hy_not_n
        (Or.inl (shellBump_of_not_exists hex_y))
  · by_cases hex_y : ∃ m : ℕ, 1 ≤ m ∧ y ∈ shellSet d m
    · obtain ⟨m, hm1, hym⟩ := hex_y
      have hmM : M ≤ m := h_idx_ge hy hym
      have hx_not_m : x ∉ shellSet d m := fun hxm ↦ hex_x ⟨m, hm1, hxm⟩
      have hswap := shellBump_one_side_bound hd_pos hd_val hM_k hε hM_val hmM hm1 hym hx_not_m
        (Or.inl (shellBump_of_not_exists hex_x))
      rwa [abs_sub_comm (shellBump d x) (shellBump d y), abs_sub_comm x y] at hswap
    · rw [shellBump_of_not_exists hex_y, shellBump_of_not_exists hex_x, sub_self, abs_zero]
      positivity

private lemma hasOrderedDerivAt_zero_shellBump [Nontrivial (FiniteArchimedeanClass 𝒩)]
    {d : 𝒩} (hd_pos : 0 < d) (hd_val : (0 : EReal) < hahnVal d) (p : 𝒩) :
    HasOrderedDerivAt (shellBump d) 0 p := by
  by_cases hp : p = 0
  · subst hp
    rw [hasOrderedDerivAt_def]
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := shellBump_diff_bound_zero hd_pos hd_val 1 hε
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    have h0 : (0 : 𝒩) ∈ Set.Ioo (0 - δ) (0 + δ) := mem_Ioo_sub_add_iff.mpr (by simpa using hδ)
    have hx' : x ∈ Set.Ioo (0 - δ) (0 + δ) := mem_Ioo_sub_add_iff.mpr hx
    simpa [zero_mul, sub_zero, pow_one] using hbound 0 h0 x hx'
  · obtain ⟨r, hr, hconst⟩ := exists_ball_const_of_ne_zero hd_pos hd_val hp
    refine (hasOrderedDerivAt_const (shellBump d p) p).congr_of_ball hr fun x hx ↦ ?_
    exact (hconst x (mem_Ioo_sub_add_iff.mpr hx)).symm

private lemma iterOrderedDeriv_succ_shellBump [Nontrivial (FiniteArchimedeanClass 𝒩)]
    {d : 𝒩} (hd_pos : 0 < d) (hd_val : (0 : EReal) < hahnVal d) (j : ℕ) :
    iterOrderedDeriv (j + 1) (shellBump d) = fun _ ↦ 0 := by
  have hd1 : orderedDeriv (shellBump d) = fun _ ↦ 0 := by
    ext p
    exact (hasOrderedDerivAt_zero_shellBump hd_pos hd_val p).orderedDeriv_eq
  cases j with
  | zero => exact hd1
  | succ m =>
    rw [iterOrderedDeriv_succ_right, hd1, iterOrderedDeriv_const_succ]

private lemma taylorPoly_shellBump [Nontrivial (FiniteArchimedeanClass 𝒩)]
    {d : 𝒩} (hd_pos : 0 < d) (hd_val : (0 : EReal) < hahnVal d) (k : ℕ) (x y : 𝒩) :
    taylorPoly k (shellBump d) x y = shellBump d x := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [taylorPoly_succ, ih, iterOrderedDeriv_succ_shellBump hd_pos hd_val m, zero_div, zero_mul,
      add_zero]

end ShellConstruction

section TopologicalShellProperties

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
  [Archimedean (FiniteArchimedeanClass 𝒩)] [Nontrivial (FiniteArchimedeanClass 𝒩)]
  [TopologicalSpace 𝒩] [OrderTopology 𝒩]

private lemma isWLUDInftyOn_shellBump {d : 𝒩} (hd_pos : 0 < d)
    (hd_val : (0 : EReal) < hahnVal d) :
    IsWLUDInftyOn (shellBump d) Set.univ := by
  have hdiff_all : ∀ k : ℕ, HasIterOrderedDerivOn k (shellBump d) Set.univ := by
    intro k j _ p _
    cases j with
    | zero => exact (hasOrderedDerivAt_zero_shellBump hd_pos hd_val p).isOrderedDiffAt
    | succ m =>
      rw [iterOrderedDeriv_succ_shellBump hd_pos hd_val m]
      exact isOrderedDiffAt_const 0 p
  rw [isWLUDInftyOn_def]
  intro p _
  rw [isWLUDInftyAt_def]
  intro k
  by_cases hp : p = 0
  · subst hp
    rw [isWLUDOrderAt_def]
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ 0, Set.Subset.rfl, hdiff_all k, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hbound⟩ := shellBump_diff_bound_zero hd_pos hd_val k hε
    refine ⟨δ, hδ, Set.subset_univ _, fun x hx y hy ↦ ?_⟩
    rw [taylorPoly_shellBump hd_pos hd_val k x y]
    exact hbound x hx y hy
  · obtain ⟨r, hr, hconst⟩ := exists_ball_const_of_ne_zero hd_pos hd_val hp
    refine (isWLUDOrderAt_const k (shellBump d p) isOpen_univ (Set.mem_univ p)).congr_of_open
      isOpen_Ioo (mem_Ioo_sub_add_iff.mpr (by simpa using hr)) fun t ht ↦ (hconst t ht).symm

end TopologicalShellProperties

/-- Counterexample to the unamended one-variable non-Archimedean Taylor remainder statement:
over any non-Archimedean linearly ordered field `𝒩` with Archimedean skeleton group equipped with
its order topology, for every `k : ℕ` there exists `f : 𝒩 → 𝒩` such that `f` is `WLUD^∞` on
`Set.univ`, `iterOrderedDeriv j f` is `WLUD^2` on `Set.univ` for all `j ≤ k`, `0 ∈ Set.univ`, and
the Lagrange Taylor remainder formula around `0` fails on every neighborhood `U ∈ nhds 0`. -/
theorem exists_isWLUDInftyOn_not_taylor_remainder
    {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
    [Archimedean (FiniteArchimedeanClass 𝒩)] [Nontrivial (FiniteArchimedeanClass 𝒩)]
    [TopologicalSpace 𝒩] [OrderTopology 𝒩]
    (k : ℕ) :
    ∃ f : 𝒩 → 𝒩,
      IsWLUDInftyOn f Set.univ ∧
      (∀ j ≤ k, IsWLUDOrderOn 2 (iterOrderedDeriv j f) Set.univ) ∧
      (0 : 𝒩) ∈ (Set.univ : Set 𝒩) ∧
      ¬ ∃ U ∈ 𝓝 (0 : 𝒩), ∀ y ∈ U,
        ∃ c ∈ Set.Icc (min y 0) (max y 0),
          f y = taylorPoly k f 0 y +
            iterOrderedDeriv (k + 1) f c / ((k + 1).factorial : 𝒩) * (y - 0) ^ (k + 1) := by
  obtain ⟨d, hd_pos, hd_val, -⟩ := exists_pos_infinitesimal (𝒩 := 𝒩)
  let f := shellBump d
  have hf_infty : IsWLUDInftyOn f Set.univ := isWLUDInftyOn_shellBump hd_pos hd_val
  have hfj_two : ∀ j ≤ k, IsWLUDOrderOn 2 (iterOrderedDeriv j f) Set.univ := by
    intro j _
    cases j with
    | zero =>
      rw [iterOrderedDeriv_zero, isWLUDOrderOn_def]
      intro x hx
      exact (isWLUDInftyAt_def f Set.univ x).mp ((isWLUDInftyOn_def f Set.univ).mp hf_infty x hx) 2
    | succ m =>
      rw [iterOrderedDeriv_succ_shellBump hd_pos hd_val m]
      exact isWLUDOrderOn_const 2 0 isOpen_univ
  refine ⟨f, hf_infty, hfj_two, Set.mem_univ 0, ?_⟩
  rintro ⟨U, hU_nhds, hU_taylor⟩
  have hpow_tendsto : Tendsto (fun n : ℕ ↦ d ^ n) atTop (𝓝 (0 : 𝒩)) :=
    tendsto_pow_zero_of_hahnVal_pos hd_val
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ d ^ n ∈ U :=
    (eventually_ge_atTop 1).and (hpow_tendsto.eventually hU_nhds)
  obtain ⟨n, hn1, hdn_U⟩ := hev.exists
  obtain ⟨c, -, hc_eq⟩ := hU_taylor (d ^ n) hdn_U
  have hfy_pos : 0 < f (d ^ n) := by
    dsimp [f]
    rw [shellBump_of_mem hd_pos hd_val hn1 (pow_mem_shellSet hd_pos.ne' n)]
    exact pow_pos hd_pos (n ^ 2)
  have hrhs_zero : taylorPoly k f 0 (d ^ n) +
      iterOrderedDeriv (k + 1) f c / ((k + 1).factorial : 𝒩) * (d ^ n - 0) ^ (k + 1) = 0 := by
    change taylorPoly k (shellBump d) 0 (d ^ n) +
      iterOrderedDeriv (k + 1) (shellBump d) c / ((k + 1).factorial : 𝒩) * (d ^ n - 0) ^ (k + 1) =
        0
    rw [taylorPoly_shellBump hd_pos hd_val k 0 (d ^ n), shellBump_zero,
      iterOrderedDeriv_succ_shellBump hd_pos hd_val k, zero_div, zero_mul, add_zero]
  rw [hrhs_zero] at hc_eq
  exact hfy_pos.ne' hc_eq

/-- Concrete instantiation on the real-closed Hahn series field `Lex (HahnSeries ℚ ℝ)` of the
counterexample to the unamended one-variable Taylor remainder statement. -/
theorem exists_isWLUDInftyOn_not_taylor_remainder_lex_hahnSeries (k : ℕ) :
    ∃ f : Lex (HahnSeries ℚ ℝ) → Lex (HahnSeries ℚ ℝ),
      IsWLUDInftyOn f Set.univ ∧
      (∀ j ≤ k, IsWLUDOrderOn 2 (iterOrderedDeriv j f) Set.univ) ∧
      (0 : Lex (HahnSeries ℚ ℝ)) ∈ (Set.univ : Set (Lex (HahnSeries ℚ ℝ))) ∧
      ¬ ∃ U ∈ 𝓝 (0 : Lex (HahnSeries ℚ ℝ)), ∀ y ∈ U,
        ∃ c ∈ Set.Icc (min y 0) (max y 0),
          f y = taylorPoly k f 0 y +
            iterOrderedDeriv (k + 1) f c /
              ((k + 1).factorial : Lex (HahnSeries ℚ ℝ)) * (y - 0) ^ (k + 1) :=
  exists_isWLUDInftyOn_not_taylor_remainder k

end Nonarchimedean

end Papers.arxiv_2108_12933
