module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Li, "Zeckendorf expansion, Dirichlet
   series and infinite series involving the infinite Fibonacci word", arXiv:2106.05672 (v2),
   https://arxiv.org/abs/2106.05672. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Zeckendorf
public import PaperLib.NumberTheory.Additive.LucasRepresentation.Basic
public import Mathlib.Data.Nat.Fib.Zeckendorf
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Order.Real

/-!
# Zeckendorf Expansion, Golden-Ratio Sequences, and Fibonacci Shift Identities

This module formalizes the Zeckendorf bit and binary word representations, the golden-ratio real
sequences `δ(n)` and `δ'(n)`, the trailing-zero parity classification `d(n)`, and the Fibonacci
index-shift maps `τ_0` (`Nat.fibSuccShift`) and `τ_1` from `arXiv:2106.05672v2` in Lean with
standard axioms, reusing `Nat.zeckendorfDigit` and `Nat.fibSuccShift`.

## Main declarations

* `Papers.arxiv_2106_05672.beta`: golden ratio `β = (1 + √5) / 2` (`beta_sq`, `one_lt_beta`,
  `beta_pos`, `inv_beta_add_inv_beta_sq`).
* `Papers.arxiv_2106_05672.zeckBit`, `Papers.arxiv_2106_05672.zeckWordMSB`,
  `Papers.arxiv_2106_05672.lastZeckBit`: Zeckendorf digits `ε_j = Nat.zeckendorfDigit n (j + 2)`,
  canonical MSB-first binary word over `Fin 2`, and least-significant bit `e(n) = ε_0`
  (`tsum_zeckBit_mul_fib`, `eq_zeckBit_of_tsum_fib_eq`, `existsUnique_zeckBit`).
* `Papers.arxiv_2106_05672.delta`, `Papers.arxiv_2106_05672.deltaPrime`: golden-ratio sequences
  `δ(n)` and `δ'(n)`, series formulas (`delta_eq_tsum`, `deltaPrime_eq_tsum`), Binet identity
  `delta_sub_deltaPrime`, difference law `delta_succ_sub_delta`, monotonicity `strictMono_delta`,
  divergence `tendsto_delta_atTop`, and linear bounds.
* `Papers.arxiv_2106_05672.zeckTrailingZeros`, `Papers.arxiv_2106_05672.zeckSuffixClass`:
  trailing-zero count and suffix parity class `d(n) ∈ {0, 1, 2}`, binary suffix characterizations,
  `abs_deltaPrime_lt`, sign characterizations (`deltaPrime_pos_iff`, `deltaPrime_neg_iff`), and
  successor transition laws.
* `Papers.arxiv_2106_05672.tau0`, `Papers.arxiv_2106_05672.tau1`: Fibonacci shift maps
  `τ_0 = Nat.fibSuccShift` and `τ_1`, scaling laws (`delta_tau0`, `delta_tau1`, `deltaPrime_tau0`,
  `deltaPrime_tau1`), block-step law `tau0_succ_sub_tau0`, iterated `τ_0` decompositions, set
  partition identities, and scaled `δ`-set union and intersection formulas.

## Source correspondence

* Section 1 (`g0_5_.tex`, lines 76–78): `beta`, `zeckBit`,
  `zeckWordMSB`, `delta`, `deltaPrime`, `tsum_zeckBit_mul_fib`, `eq_zeckBit_of_tsum_fib_eq`,
  `delta_eq_tsum`, `deltaPrime_eq_tsum`, `delta_sub_deltaPrime`.
* Section 2, Proposition 1 (lines 97–118): `lastZeckBit`, `delta_succ_sub_delta`,
  `strictMono_delta`, `tendsto_delta_atTop`, `one_add_mul_beta_div_sqrt_five_le_delta`.
* Section 2, Proposition 2 (lines 120–154): `zeckTrailingZeros`, `zeckSuffixClass`,
  `zeckSuffixClass_eq_zero_iff`, `zeckSuffixClass_eq_one_iff`, `zeckSuffixClass_eq_two_iff`,
  `abs_deltaPrime_lt`, `deltaPrime_pos_of_zeckSuffixClass`, `deltaPrime_neg_of_zeckSuffixClass`.
* Section 3, Proposition 4 (lines 186–204): `zeckSuffixClass_succ_of_eq_zero`,
  `zeckSuffixClass_succ_of_eq_one`, `zeckSuffixClass_succ_of_eq_two`,
  `zeckSuffixClass_succ_eq_two_iff_zeckTrailingZeros_eq_one`.
* Section 3, Proposition 6 (lines 252–269): `tau0`, `tau1`, `tau0_image_pos`,
  `tau1_image_one_or_two`, `tau1_image_zero`, `tau0_union_tau1_image_pos`,
  `tau0_inter_tau1_image_pos`.
* Section 3, Corollary 1 (lines 271–278): `scaled_union_eq_two_le_delta`,
  `scaled_inter_eq_zeckSuffixClass_two_delta`.

## Formalization Notes

* In Corollary 1 (`arXiv:2106.05672v2`, line 272), the right-hand side of the union identity is
  printed as `{δ(n) | n ∈ ℕ⁺, n ≥ 1}`, whereas Proposition 6 (line 261) gives
  `{τ_0(n) | n ∈ ℕ⁺} ∪ {τ_1(n) | n ∈ ℕ⁺} = {n ∈ ℕ⁺ | n ≥ 2}` (and eq. (3) at line 295 splits off
  `n = 1` via `∑_{n ≥ 2} δ(n)^{-s} + δ(1)^{-s}`). Since `δ` is strictly increasing, `δ(1)` is
  excluded; `scaled_union_eq_two_le_delta` proves the `2 ≤ n` identity and
  `delta_one_not_mem_scaled_union` / `scaled_union_ne_all_pos_delta` verify `n = 1` exclusion.
* In Proposition 2 (line 128) and Section 3 (line 183), the parameter `i` in `1 0^{2i+1}` and
  `1 0^{2i+2}` ranges over `i ≥ 0` (matching line 201: `"for some i ≥ 0"`).
-/

public section

namespace Papers.arxiv_2106_05672

private local instance instIsTransGapTwo : IsTrans ℕ fun a b ↦ b + 2 ≤ a :=
  ⟨fun _ _ _ _ _ ↦ by omega⟩

/-! ### Golden ratio `beta` and Zeckendorf structural helpers -/

/-- The golden ratio `β = (1 + √5) / 2`. -/
noncomputable abbrev beta : ℝ := Real.goldenRatio

/-- Explicit formula `beta = (1 + √5) / 2`. -/
theorem beta_def : beta = (1 + √5) / 2 := by rfl

/-- Defining quadratic relation `beta ^ 2 = beta + 1`. -/
theorem beta_sq : beta ^ 2 = beta + 1 := Real.goldenRatio_sq

/-- The golden ratio `beta` is strictly greater than `1`. -/
theorem one_lt_beta : 1 < beta := Real.one_lt_goldenRatio

/-- The golden ratio `beta` is strictly positive. -/
theorem beta_pos : 0 < beta := Real.goldenRatio_pos

/-- The golden ratio `beta` is nonzero. -/
theorem beta_ne_zero : beta ≠ 0 := Real.goldenRatio_ne_zero

/-- Reciprocal partition of unity `beta⁻¹ + beta⁻¹ ^ 2 = 1`. -/
theorem inv_beta_add_inv_beta_sq : beta⁻¹ + beta⁻¹ ^ 2 = 1 := by
  generalize hb : (beta : ℝ) = b
  have hb0 : b ≠ 0 := hb ▸ beta_ne_zero
  have hbsq : b ^ 2 = b + 1 := hb ▸ beta_sq
  field_simp; linarith

private theorem sqrt_five_pos : 0 < (√5 : ℝ) := by positivity
private theorem neg_beta_zpow_neg_natCast (k : ℕ) : (-beta) ^ (-(k : ℤ)) = (-beta⁻¹) ^ k := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, neg_inv]

private theorem isZeckendorfRep_of_pairwise {l : List ℕ} (h2 : ∀ k ∈ l, 2 ≤ k)
    (hpw : l.Pairwise (fun a b ↦ b + 2 ≤ a)) : l.IsZeckendorfRep := by
  rw [List.IsZeckendorfRep, List.isChain_iff_pairwise, List.pairwise_append]
  refine ⟨hpw, by simp, fun a ha b hb ↦ ?_⟩
  rw [List.mem_singleton.mp hb]; have := h2 a ha; omega

private theorem zeckendorf_ne_nil_of_ne_zero {n : ℕ} (hn : n ≠ 0) : n.zeckendorf ≠ [] := by
  rw [Nat.zeckendorf_of_pos (Nat.pos_of_ne_zero hn)]; exact List.cons_ne_nil _ _

private theorem mem_zeckendorf_le_greatestFib {n k : ℕ} (hk : k ∈ n.zeckendorf) :
    k ≤ n.greatestFib := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp at hk
  have hpw := (Nat.isZeckendorfRep_zeckendorf n).pairwise_add_two_le
  rw [Nat.zeckendorf_of_pos hn] at hk hpw
  rcases List.mem_cons.mp hk with rfl | htail; · exact le_rfl
  have := (List.pairwise_cons.mp hpw).1 k htail; omega

private theorem getLast_le_of_isZeckendorfRep {l : List ℕ} (hl : l.IsZeckendorfRep)
    (hne : l ≠ []) {k : ℕ} (hk : k ∈ l) : l.getLast hne ≤ k := by
  have hpw := hl.pairwise_add_two_le
  rw [← List.dropLast_append_getLast hne] at hpw hk
  rcases List.mem_append.mp hk with hdl | hlast
  · have := (List.pairwise_append.mp hpw).2.2 k hdl _ (List.mem_singleton_self _); omega
  · rw [List.mem_singleton.mp hlast]

private theorem tsum_ite_mem_isZeckendorfRep {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {l : List ℕ} (hl : l.IsZeckendorfRep) (f : ℕ → M) :
    (∑' j : ℕ, if j + 2 ∈ l then f (j + 2) else 0) = (l.map f).sum := by
  classical
  have hmem_s : ∀ j, j ∈ (l.map (· - 2)).toFinset ↔ j + 2 ∈ l := fun j ↦ by
    simp only [List.mem_toFinset, List.mem_map]
    exact ⟨fun ⟨k, hk, heq⟩ ↦ heq ▸ Nat.sub_add_cancel (hl.two_le_of_mem hk) ▸ hk,
      fun hj ↦ ⟨j + 2, hj, rfl⟩⟩
  rw [tsum_eq_sum (s := (l.map (· - 2)).toFinset)]
  · have hcongr : ∑ j ∈ (l.map (· - 2)).toFinset, (if j + 2 ∈ l then f (j + 2) else 0) =
        ∑ j ∈ (l.map (· - 2)).toFinset, f (j + 2) :=
      Finset.sum_congr rfl fun j hj ↦ by have := (hmem_s j).mp hj; split_ifs; rfl
    have hnodup : (l.map (· - 2)).Nodup :=
      List.Nodup.map_on (fun a ha b hb _ ↦ by
        have := hl.two_le_of_mem ha; have := hl.two_le_of_mem hb; omega)
        (hl.pairwise_add_two_le.imp (fun {a b} (h : b + 2 ≤ a) ↦ by omega))
    rw [hcongr, List.sum_toFinset _ hnodup, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun k hk ↦ by
      simp [Nat.sub_add_cancel (hl.two_le_of_mem hk)])
  · intro j hj; have hnot := mt (hmem_s j).mpr hj; simp [hnot]

/-! ### Zeckendorf bit expansion, MSB word, and last bit -/

/-- The `j`-th bit `ε_j ∈ {0, 1}` in the Zeckendorf expansion `n = ∑_{j ≥ 0} ε_j F_{j + 2}`,
defined via `Nat.zeckendorfDigit`. -/
abbrev zeckBit (n j : ℕ) : ℕ := PaperLib.Nat.zeckendorfDigit n (j + 2)

/-- No two consecutive Zeckendorf bits of `n` are simultaneously `1`. -/
theorem zeckBit_mul_succ_eq_zero (n j : ℕ) : zeckBit n j * zeckBit n (j + 1) = 0 := by
  have hgap := PaperLib.Nat.zeckendorfDigit_add_add_one_le_one n (j + 2)
  rcases PaperLib.Nat.zeckendorfDigit_eq_zero_or_one n (j + 2) with h0 | h0 <;>
    rcases PaperLib.Nat.zeckendorfDigit_eq_zero_or_one n (j + 3) with h1 | h1 <;>
    simp_all

private theorem zeckBit_eq_zero_of_lt {n j : ℕ} (hj : n.greatestFib < j + 2) : zeckBit n j = 0 := by
  rw [zeckBit, PaperLib.Nat.zeckendorfDigit_eq_zero_iff]
  intro hmem; have := mem_zeckendorf_le_greatestFib hmem; omega

/-- The Zeckendorf bit sequence `j ↦ zeckBit n j` has finite support. -/
theorem finite_support_zeckBit (n : ℕ) : (Function.support (zeckBit n)).Finite := by
  refine (Set.finite_Iio n.greatestFib).subset fun j hj ↦ ?_
  simp only [Function.mem_support, ne_eq, PaperLib.Nat.zeckendorfDigit_eq_zero_iff,
    Classical.not_not] at hj
  have := mem_zeckendorf_le_greatestFib hj; simp only [Set.mem_Iio]; omega

private theorem tsum_zeckBit_mul {R : Type*} [Semiring R] [TopologicalSpace R] (n : ℕ)
    (f : ℕ → R) : (∑' j : ℕ, (zeckBit n j : R) * f (j + 2)) = (n.zeckendorf.map f).sum := by
  have hterm : ∀ j, (zeckBit n j : R) * f (j + 2) =
      if j + 2 ∈ n.zeckendorf then f (j + 2) else 0 := fun j ↦ by
    rw [zeckBit, PaperLib.Nat.zeckendorfDigit_def]; split_ifs <;> simp
  simp_rw [hterm, tsum_ite_mem_isZeckendorfRep (Nat.isZeckendorfRep_zeckendorf n) f]

/-- Infinite series Zeckendorf expansion `∑' j, zeckBit n j * F_{j + 2} = n`. -/
theorem tsum_zeckBit_mul_fib (n : ℕ) : (∑' j : ℕ, zeckBit n j * Nat.fib (j + 2)) = n := by
  simpa using (tsum_zeckBit_mul n Nat.fib).trans (Nat.sum_zeckendorf_fib n)

/-- Uniqueness of the Zeckendorf bit expansion: any finitely supported binary sequence without
adjacent `1`s whose Fibonacci sum equals `n` coincides with `zeckBit n`. -/
theorem eq_zeckBit_of_tsum_fib_eq {n : ℕ} {ε : ℕ → ℕ} (hfin : (Function.support ε).Finite)
    (hle : ∀ j, ε j ≤ 1) (hadj : ∀ j, ε j * ε (j + 1) = 0)
    (hsum : (∑' j : ℕ, ε j * Nat.fib (j + 2)) = n) : ε = zeckBit n := by
  classical
  let N : ℕ := hfin.toFinset.sup (fun x ↦ x) + 1
  have hzero : ∀ j, N ≤ j → ε j = 0 := fun j hj ↦ by
    by_contra hne
    have hsup : j ≤ hfin.toFinset.sup (fun x ↦ x) :=
      Finset.le_sup (f := fun x ↦ x) (hfin.mem_toFinset.mpr hne)
    omega
  let c : ℕ → ℕ := fun i ↦ if i < 2 then 0 else ε (i - 2)
  have hc01 : ∀ i, c i = 0 ∨ c i = 1 := fun i ↦ by
    dsimp only [c]; split_ifs
    · exact Or.inl rfl
    · have := hle (i - 2); omega
  have hclt2 : ∀ i < 2, c i = 0 := fun i hi ↦ by dsimp only [c]; split_ifs; rfl
  have hcgap : ∀ i, c i + c (i + 1) ≤ 1 := fun i ↦ by
    dsimp only [c]; split_ifs with h1 h2
    · omega
    · have := hle (i + 1 - 2); omega
    · omega
    · have had := hadj (i - 2)
      have hi1 : i + 1 - 2 = i - 2 + 1 := by omega
      have h0 := hle (i - 2); have h1' := hle (i - 2 + 1)
      rw [hi1]; nlinarith
  have hcsupp : ∀ i, N + 2 ≤ i → c i = 0 := fun i hi ↦ by
    dsimp only [c]; split_ifs
    · rfl
    · exact hzero (i - 2) (by omega)
  have hcsum : ∑ i ∈ Finset.range (N + 2), c i * Nat.fib i = n := by
    rw [show N + 2 = 2 + N by omega, Finset.sum_range_add,
      show ∑ i ∈ Finset.range 2, c i * Nat.fib i = 0 from
        Finset.sum_eq_zero fun i hi ↦ by simp [hclt2 i (Finset.mem_range.mp hi)],
      zero_add]
    have hsum_fin : (∑' j : ℕ, ε j * Nat.fib (j + 2)) =
        ∑ j ∈ Finset.range N, ε j * Nat.fib (j + 2) :=
      tsum_eq_sum fun j hj ↦ by
        rw [hzero j (Nat.le_of_not_lt (Finset.mem_range.not.mp hj)), zero_mul]
    rw [← hsum, hsum_fin]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [c, add_comm]
  have huniq := PaperLib.Nat.zeckendorfDigit_unique hc01 hclt2 hcgap hcsupp hcsum
  ext j
  have hj := congrFun huniq (j + 2)
  simpa [c, zeckBit] using hj

/-- Existence and uniqueness of the Zeckendorf bit expansion for every natural number `n`. -/
theorem existsUnique_zeckBit (n : ℕ) :
    ∃! ε : ℕ → ℕ, (Function.support ε).Finite ∧ (∀ j, ε j ≤ 1) ∧
      (∀ j, ε j * ε (j + 1) = 0) ∧ (∑' j : ℕ, ε j * Nat.fib (j + 2)) = n :=
  ⟨zeckBit n,
    ⟨finite_support_zeckBit n,
      fun j ↦ Nat.le_of_lt_succ (PaperLib.Nat.zeckendorfDigit_lt_two n (j + 2)),
      zeckBit_mul_succ_eq_zero n, tsum_zeckBit_mul_fib n⟩,
    fun _ ⟨hf, hl, ha, hs⟩ ↦ eq_zeckBit_of_tsum_fib_eq hf hl ha hs⟩

/-- Canonical MSB-first binary Zeckendorf word of `n` over `Fin 2`. -/
def zeckWordMSB (n : ℕ) : List (Fin 2) :=
  (List.range (n.greatestFib - 1)).reverse.map fun j ↦
    ⟨zeckBit n j, PaperLib.Nat.zeckendorfDigit_lt_two n (j + 2)⟩

/-- Explicit unfolding of `zeckWordMSB`. -/
theorem zeckWordMSB_def (n : ℕ) :
    zeckWordMSB n = (List.range (n.greatestFib - 1)).reverse.map fun j ↦
      ⟨zeckBit n j, PaperLib.Nat.zeckendorfDigit_lt_two n (j + 2)⟩ := by rfl

/-- The MSB Zeckendorf word of `0` is empty. -/
@[simp, grind =] theorem zeckWordMSB_zero : zeckWordMSB 0 = [] := by rfl

/-- The length of `zeckWordMSB n` is `n.greatestFib - 1`. -/
@[simp] theorem length_zeckWordMSB (n : ℕ) : (zeckWordMSB n).length = n.greatestFib - 1 := by
  simp [zeckWordMSB]

private theorem reverse_zeckWordMSB (n : ℕ) :
    (zeckWordMSB n).reverse = (List.range (n.greatestFib - 1)).map fun j ↦
      ⟨zeckBit n j, PaperLib.Nat.zeckendorfDigit_lt_two n (j + 2)⟩ := by
  rw [zeckWordMSB, ← List.map_reverse, List.reverse_reverse]

private theorem getElem?_reverse_zeckWordMSB {n j : ℕ} (hj : j < (zeckWordMSB n).length) :
    (zeckWordMSB n).reverse[j]? =
      some ⟨zeckBit n j, PaperLib.Nat.zeckendorfDigit_lt_two n (j + 2)⟩ := by
  rw [length_zeckWordMSB] at hj; simp [reverse_zeckWordMSB, hj]

/-- For every `1 ≤ n`, the leading bit of `zeckWordMSB n` is `1`. -/
theorem head?_zeckWordMSB {n : ℕ} (hn : 1 ≤ n) : (zeckWordMSB n).head? = some 1 := by
  have hgf : 2 ≤ n.greatestFib := Nat.le_greatestFib.mpr hn
  obtain ⟨m, hm⟩ : ∃ m, n.greatestFib - 1 = m + 1 := ⟨n.greatestFib - 2, by omega⟩
  rw [zeckWordMSB, hm, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.map_cons, List.head?_cons]
  congr 1; ext; change zeckBit n m = 1
  rw [PaperLib.Nat.zeckendorfDigit_eq_one_iff, show m + 2 = n.greatestFib by omega,
    Nat.zeckendorf_of_pos hn]
  exact List.mem_cons_self

/-- Recovering `zeckBit n j` for every index `j` from `zeckWordMSB n`. -/
theorem zeckBit_eq_of_zeckWordMSB (n j : ℕ) :
    zeckBit n j = if h : j < (zeckWordMSB n).length then
      ((zeckWordMSB n).reverse[j]'(by simpa using h)).val else 0 := by
  split_ifs with h
  · simp [reverse_zeckWordMSB]
  · rw [length_zeckWordMSB] at h
    rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
    have hgf : 2 ≤ n.greatestFib := Nat.le_greatestFib.mpr hn
    exact zeckBit_eq_zero_of_lt (by omega)

/-- `zeckWordMSB` is injective on `ℕ`. -/
theorem zeckWordMSB_injective : Function.Injective zeckWordMSB := fun m n hmn ↦ by
  have hbit : zeckBit m = zeckBit n := funext fun j ↦ by
    rw [zeckBit_eq_of_zeckWordMSB m j, zeckBit_eq_of_zeckWordMSB n j]; simp [hmn]
  rw [← tsum_zeckBit_mul_fib m, ← tsum_zeckBit_mul_fib n, hbit]

/-- The factor `[1, 1]` never occurs as an infix of `zeckWordMSB n`. -/
theorem not_one_one_isInfix_zeckWordMSB (n : ℕ) : ¬ ([1, 1] <:+: zeckWordMSB n) := by
  rintro ⟨s, t, hst⟩
  have hrev : (zeckWordMSB n).reverse = t.reverse ++ ([1, 1] ++ s.reverse) := by
    simpa [List.reverse_append, List.append_assoc] using congrArg List.reverse hst.symm
  let j := t.reverse.length
  have hj1 : j + 1 < (zeckWordMSB n).length := by rw [← List.length_reverse, hrev]; simp [j]
  have h0 := getElem?_reverse_zeckWordMSB (Nat.lt_of_succ_lt hj1)
  have h1 := getElem?_reverse_zeckWordMSB hj1
  rw [hrev, List.getElem?_append_right (le_refl j), Nat.sub_self] at h0
  rw [hrev, List.getElem?_append_right (Nat.le_succ j), show j + 1 - j = 1 by omega] at h1
  simp only [List.cons_append, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.some.injEq, Fin.ext_iff] at h0 h1
  have h0' : 1 = zeckBit n j := h0; have h1' : 1 = zeckBit n (j + 1) := h1
  have hmul := zeckBit_mul_succ_eq_zero n j; rw [← h0', ← h1'] at hmul; simp at hmul

/-- The least-significant Zeckendorf bit `e(n) = ε_0`. -/
def lastZeckBit (n : ℕ) : ℕ := zeckBit n 0

/-- Explicit unfolding of `lastZeckBit`. -/
theorem lastZeckBit_def (n : ℕ) : lastZeckBit n = zeckBit n 0 := by rfl

/-- `lastZeckBit 0 = 0`. -/
@[simp, grind =] theorem lastZeckBit_zero : lastZeckBit 0 = 0 := by
  simp [lastZeckBit, PaperLib.Nat.zeckendorfDigit_zero]

/-- `lastZeckBit n` equals `0` or `1`. -/
theorem lastZeckBit_eq_zero_or_one (n : ℕ) : lastZeckBit n = 0 ∨ lastZeckBit n = 1 :=
  PaperLib.Nat.zeckendorfDigit_eq_zero_or_one n 2

/-- `lastZeckBit n = 1` if and only if `2 ∈ n.zeckendorf`. -/
theorem lastZeckBit_eq_one_iff {n : ℕ} : lastZeckBit n = 1 ↔ 2 ∈ n.zeckendorf :=
  PaperLib.Nat.zeckendorfDigit_eq_one_iff

/-- `lastZeckBit n = 0` if and only if `2 ∉ n.zeckendorf`. -/
theorem lastZeckBit_eq_zero_iff {n : ℕ} : lastZeckBit n = 0 ↔ 2 ∉ n.zeckendorf :=
  PaperLib.Nat.zeckendorfDigit_eq_zero_iff

/-! ### Golden-ratio sequences `delta` and `deltaPrime` -/

/-- The sequence `δ(n) = (1 / √5) ∑_{k ∈ Z(n)} β^k = (1 / √5) ∑_{j ≥ 0} ε_j β^{j + 2}`. -/
noncomputable def delta (n : ℕ) : ℝ := ((n.zeckendorf).map (fun k ↦ beta ^ k)).sum / √5

/-- The conjugate sequence `δ'(n) = (1 / √5) ∑_{k ∈ Z(n)} (-β)^{-k}`. -/
noncomputable def deltaPrime (n : ℕ) : ℝ :=
  ((n.zeckendorf).map (fun k : ℕ ↦ (-beta) ^ (-(k : ℤ)))).sum / √5

/-- Explicit unfolding of `delta`. -/
theorem delta_def (n : ℕ) : delta n = ((n.zeckendorf).map (fun k ↦ beta ^ k)).sum / √5 := by rfl

/-- Explicit unfolding of `deltaPrime`. -/
theorem deltaPrime_def (n : ℕ) :
    deltaPrime n = ((n.zeckendorf).map (fun k : ℕ ↦ (-beta) ^ (-(k : ℤ)))).sum / √5 := by rfl

/-- `delta 0 = 0`. -/
@[simp, grind =] theorem delta_zero : delta 0 = 0 := by simp [delta]

/-- `deltaPrime 0 = 0`. -/
@[simp, grind =] theorem deltaPrime_zero : deltaPrime 0 = 0 := by simp [deltaPrime]

private theorem zeckendorf_one : (1 : ℕ).zeckendorf = [2] :=
  Nat.zeckendorf_fib (k := 2) le_rfl
private theorem zeckendorf_two : (2 : ℕ).zeckendorf = [3] :=
  Nat.zeckendorf_fib (k := 3) (by decide)
private theorem zeckendorf_three : (3 : ℕ).zeckendorf = [4] :=
  Nat.zeckendorf_fib (k := 4) (by decide)
private theorem zeckendorf_four : (4 : ℕ).zeckendorf = [4, 2] := by
  have hsum : (([4, 2] : List ℕ).map Nat.fib).sum = 4 := rfl
  rw [← hsum]; exact Nat.zeckendorf_sum_fib (isZeckendorfRep_of_pairwise (by decide) (by decide))

/-- Value `delta 1 = beta ^ 2 / √5`. -/
theorem delta_one : delta 1 = beta ^ 2 / √5 := by rw [delta, zeckendorf_one]; simp

/-- Value `delta 2 = beta ^ 3 / √5`. -/
theorem delta_two : delta 2 = beta ^ 3 / √5 := by rw [delta, zeckendorf_two]; simp

/-- Value `delta 3 = beta ^ 4 / √5`. -/
theorem delta_three : delta 3 = beta ^ 4 / √5 := by rw [delta, zeckendorf_three]; simp

/-- Value `delta 4 = beta ^ 3`. -/
theorem delta_four : delta 4 = beta ^ 3 := by
  rw [delta, zeckendorf_four]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    div_eq_iff (ne_of_gt sqrt_five_pos)]
  have h21 : beta ^ 2 + 1 = beta * √5 := by
    rw [beta_sq, beta_def]
    have : (√5 : ℝ) * √5 = 5 := Real.mul_self_sqrt (by norm_num); linarith
  calc beta ^ 4 + beta ^ 2 = beta ^ 2 * (beta ^ 2 + 1) := by ring
    _ = beta ^ 3 * √5 := by rw [h21]; ring

/-- `1 < delta 1`. -/
theorem one_lt_delta_one : 1 < delta 1 := by
  rw [delta_one, lt_div_iff₀ sqrt_five_pos, one_mul, beta_sq, beta_def]
  have : (√5 : ℝ) < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- `delta n` is non-negative for every natural number `n`. -/
theorem delta_nonneg (n : ℕ) : 0 ≤ delta n := by
  rw [delta]; refine div_nonneg (List.sum_nonneg fun x hx ↦ ?_) (le_of_lt sqrt_five_pos)
  rcases List.mem_map.mp hx with ⟨k, _, rfl⟩; exact pow_nonneg (le_of_lt beta_pos) k

/-- For every `1 ≤ n`, `0 < delta n`. -/
theorem delta_pos {n : ℕ} (hn : 1 ≤ n) : 0 < delta n := by
  rw [delta, Nat.zeckendorf_of_pos hn, List.map_cons, List.sum_cons]
  refine div_pos (add_pos_of_pos_of_nonneg (pow_pos beta_pos _) (List.sum_nonneg fun x hx ↦ ?_))
    sqrt_five_pos
  rcases List.mem_map.mp hx with ⟨k, _, rfl⟩; exact pow_nonneg (le_of_lt beta_pos) k

/-- Infinite series presentation `delta n = (1 / √5) * ∑' j, zeckBit n j * beta ^ (j + 2)`. -/
theorem delta_eq_tsum (n : ℕ) :
    delta n = (1 / √5) * ∑' j : ℕ, (zeckBit n j : ℝ) * beta ^ (j + 2) := by
  rw [tsum_zeckBit_mul n (beta ^ ·), delta]; ring

/-- Infinite series presentation
`deltaPrime n = (1 / √5) * ∑' j, zeckBit n j * (-beta) ^ (-j - 2)`. -/
theorem deltaPrime_eq_tsum (n : ℕ) :
    deltaPrime n = (1 / √5) * ∑' j : ℕ, (zeckBit n j : ℝ) * (-beta) ^ (-(j : ℤ) - 2) := by
  simp_rw [show ∀ j : ℕ, -(j : ℤ) - 2 = -((j + 2 : ℕ) : ℤ) by intro; push_cast; ring,
    tsum_zeckBit_mul n (fun k : ℕ ↦ (-beta) ^ (-(k : ℤ))), deltaPrime]; ring

/-- Binet identity `delta n - deltaPrime n = n`. -/
theorem delta_sub_deltaPrime (n : ℕ) : delta n - deltaPrime n = (n : ℝ) := by
  have hfib_sum : ∀ l : List ℕ, ((l.map (fun k ↦ beta ^ k)).sum -
      (l.map (fun k : ℕ ↦ (-beta) ^ (-(k : ℤ)))).sum) / √5 = ((l.map Nat.fib).sum : ℝ) := fun l ↦ by
    induction l with
    | nil => simp
    | cons k t ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have hconj : -beta⁻¹ = Real.goldenConj := by rw [beta, Real.inv_goldenRatio, neg_neg]
      rw [← ih, neg_beta_zpow_neg_natCast, hconj, Real.coe_fib_eq k]; ring
  rw [delta, deltaPrime, ← sub_div, hfib_sum, Nat.sum_zeckendorf_fib]

/-! ### Carry transition on reversed Zeckendorf representations and first differences -/

private def carryFib (k : ℕ) : List ℕ → List ℕ
  | [] => [k]
  | x :: xs => if x = k + 1 then carryFib (k + 2) xs else k :: x :: xs

private theorem carryFib_ne_nil (k : ℕ) (u : List ℕ) : carryFib k u ≠ [] := by
  induction u generalizing k with
  | nil => simp [carryFib]
  | cons x xs ih => simp only [carryFib]; split_ifs <;> [exact ih (k + 2); simp]

private theorem carryFib_isZeckendorfRep {k : ℕ} {u : List ℕ} (hk : 2 ≤ k)
    (hpw : u.Pairwise (fun a b ↦ a + 2 ≤ b)) (hlo : ∀ x ∈ u, k + 1 ≤ x) :
    (carryFib k u).reverse.IsZeckendorfRep := by
  have hvalid : ∀ {m : ℕ} {v : List ℕ}, v.Pairwise (fun a b ↦ a + 2 ≤ b) →
      (∀ x ∈ v, m + 1 ≤ x) →
      (∀ z ∈ carryFib m v, m ≤ z) ∧ (carryFib m v).Pairwise (fun a b ↦ a + 2 ≤ b) := by
    intro m v; induction v generalizing m with
    | nil => intros; simp [carryFib]
    | cons x xs ih =>
      intro hv hmlo; rw [List.pairwise_cons] at hv; have := hmlo x List.mem_cons_self
      simp only [carryFib]; split_ifs with hxk
      · subst hxk; rcases ih hv.2 (fun y hy ↦ by have := hv.1 y hy; omega) with ⟨h1, h2⟩
        exact ⟨fun z hz ↦ le_trans (by omega) (h1 z hz), h2⟩
      · refine ⟨fun z hz ↦ ?_, List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, List.pairwise_cons.mpr hv⟩⟩
        · rcases List.mem_cons.mp hz with rfl | hzt; · exact le_rfl
          have := hmlo z hzt; omega
        · rcases List.mem_cons.mp hz with rfl | hzs; · omega
          have := hv.1 z hzs; omega
  rcases hvalid hpw hlo with ⟨hge, hpair⟩
  exact isZeckendorfRep_of_pairwise
    (fun a ha ↦ le_trans hk (hge a (List.mem_reverse.mp ha))) (List.pairwise_reverse.mpr hpair)

private theorem carryFib_head_prop {k : ℕ} {u : List ℕ}
    (hpw : u.Pairwise (fun a b ↦ a + 2 ≤ b)) (hlo : ∀ x ∈ u, k + 1 ≤ x) :
    k ≤ (carryFib k u).head (carryFib_ne_nil k u) ∧
      ((carryFib k u).head (carryFib_ne_nil k u)) % 2 = k % 2 := by
  induction u generalizing k with
  | nil => simp [carryFib]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpw; simp only [carryFib]; split_ifs with hxk
    · subst hxk; rcases ih hpw.2 (fun y hy ↦ by have := hpw.1 y hy; omega) with ⟨_, _⟩
      exact ⟨by omega, by omega⟩
    · simp

private theorem carryFib_sums (k : ℕ) (u : List ℕ) :
    ((carryFib k u).map Nat.fib).sum = Nat.fib k + (u.map Nat.fib).sum ∧
    ((carryFib k u).map (fun m ↦ beta ^ m)).sum =
      beta ^ k + (u.map (fun m ↦ beta ^ m)).sum ∧
    ((carryFib k u).map (fun m ↦ Nat.fib (m + 1))).sum =
      Nat.fib (k + 1) + (u.map (fun m ↦ Nat.fib (m + 1))).sum := by
  induction u generalizing k with
  | nil => simp [carryFib]
  | cons x xs ih =>
    simp only [carryFib]; split_ifs with hxk
    · subst hxk; rcases ih (k + 2) with ⟨hf, hb, hfs⟩
      have hpow : beta ^ (k + 2) = beta ^ k + beta ^ (k + 1) := by
        calc beta ^ (k + 2) = beta ^ k * (beta + 1) := by rw [← beta_sq]; ring
          _ = beta ^ k + beta ^ (k + 1) := by ring
      refine ⟨by rw [hf, Nat.fib_add_two]; simp; omega, by rw [hb, hpow]; simp; ring,
        by rw [hfs, show k + 2 + 1 = (k + 1) + 2 from rfl, Nat.fib_add_two]; simp; omega⟩
    · simp

private theorem reverse_zeckendorf_pairwise (n : ℕ) :
    n.zeckendorf.reverse.Pairwise (fun a b ↦ a + 2 ≤ b) :=
  List.pairwise_reverse.mpr (Nat.isZeckendorfRep_zeckendorf n).pairwise_add_two_le

private theorem zeckendorf_succ_of_lastZeckBit_eq_zero {n : ℕ} (h0 : lastZeckBit n = 0) :
    (n + 1).zeckendorf = (carryFib 2 n.zeckendorf.reverse).reverse := by
  have hnot2 : 2 ∉ n.zeckendorf := lastZeckBit_eq_zero_iff.mp h0
  have hlo : ∀ x ∈ n.zeckendorf.reverse, 3 ≤ x := fun x hx ↦ by
    have hx' := List.mem_reverse.mp hx
    have := (Nat.isZeckendorfRep_zeckendorf n).two_le_of_mem hx'
    have : x ≠ 2 := fun heq ↦ hnot2 (heq ▸ hx'); omega
  have hrep := carryFib_isZeckendorfRep le_rfl (reverse_zeckendorf_pairwise n) hlo
  have hsum : (((carryFib 2 n.zeckendorf.reverse).reverse).map Nat.fib).sum = n + 1 := by
    rw [List.map_reverse, List.sum_reverse, (carryFib_sums 2 _).1, ← List.sum_reverse,
      ← List.map_reverse, List.reverse_reverse, Nat.sum_zeckendorf_fib, Nat.fib_two]; omega
  exact hsum ▸ Nat.zeckendorf_sum_fib hrep

private theorem reverse_zeckendorf_of_lastZeckBit_eq_one {n : ℕ} (h1 : lastZeckBit n = 1) :
    ∃ xs : List ℕ, n.zeckendorf.reverse = 2 :: xs ∧
      xs.Pairwise (fun a b ↦ a + 2 ≤ b) ∧ ∀ y ∈ xs, 4 ≤ y := by
  have hmem2 : 2 ∈ n.zeckendorf := lastZeckBit_eq_one_iff.mp h1
  have hne : n.zeckendorf ≠ [] := fun hnil ↦ by simp [hnil] at hmem2
  have hlast_le := getLast_le_of_isZeckendorfRep (Nat.isZeckendorfRep_zeckendorf n) hne hmem2
  have hlast_ge := (Nat.isZeckendorfRep_zeckendorf n).two_le_of_mem (List.getLast_mem hne)
  obtain ⟨x, xs, hcons⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hne)
  have hhead : n.zeckendorf.reverse.head? = n.zeckendorf.getLast? := by simp
  rw [hcons, List.head?_cons, List.getLast?_eq_some_getLast hne,
    show n.zeckendorf.getLast hne = 2 by omega, Option.some.injEq] at hhead
  subst hhead
  have hpw := List.pairwise_cons.mp (hcons ▸ reverse_zeckendorf_pairwise n)
  exact ⟨xs, hcons, hpw.2, hpw.1⟩

private theorem zeckendorf_succ_of_reverse_cons_two {n : ℕ} {xs : List ℕ}
    (hrev : n.zeckendorf.reverse = 2 :: xs) (hpw : xs.Pairwise (fun a b ↦ a + 2 ≤ b))
    (hlo : ∀ y ∈ xs, 4 ≤ y) : (n + 1).zeckendorf = (carryFib 3 xs).reverse := by
  have hrep := carryFib_isZeckendorfRep (by decide) hpw hlo
  have hn_sum : n = 1 + (xs.map Nat.fib).sum := by
    have h := Nat.sum_zeckendorf_fib n
    rw [← List.reverse_reverse n.zeckendorf, hrev, List.reverse_cons, List.map_append,
      List.sum_append, List.map_reverse, List.sum_reverse] at h
    simpa [Nat.add_comm] using h.symm
  have hsum : (((carryFib 3 xs).reverse).map Nat.fib).sum = n + 1 := by
    rw [List.map_reverse, List.sum_reverse, (carryFib_sums 3 xs).1]
    have hf3 : Nat.fib 3 = 2 := rfl
    omega
  exact hsum ▸ Nat.zeckendorf_sum_fib hrep

/-- When `lastZeckBit n = 0`, `delta (n + 1) - delta n = beta ^ 2 / √5`. -/
theorem delta_succ_sub_delta_of_lastZeckBit_eq_zero {n : ℕ} (h : lastZeckBit n = 0) :
    delta (n + 1) - delta n = beta ^ 2 / √5 := by
  rw [delta, delta, zeckendorf_succ_of_lastZeckBit_eq_zero h, List.map_reverse, List.sum_reverse,
    (carryFib_sums 2 _).2.1, ← List.sum_reverse, ← List.map_reverse, List.reverse_reverse]; ring

/-- When `lastZeckBit n = 1`, `delta (n + 1) - delta n = beta / √5`. -/
theorem delta_succ_sub_delta_of_lastZeckBit_eq_one {n : ℕ} (h : lastZeckBit n = 1) :
    delta (n + 1) - delta n = beta / √5 := by
  rcases reverse_zeckendorf_of_lastZeckBit_eq_one h with ⟨xs, hrev, hpw, hlo⟩
  rw [delta, delta, zeckendorf_succ_of_reverse_cons_two hrev hpw hlo, List.map_reverse,
    List.sum_reverse, (carryFib_sums 3 xs).2.1]
  have hn_beta : ((n.zeckendorf).map (fun k ↦ beta ^ k)).sum =
      beta ^ 2 + (xs.map (fun k ↦ beta ^ k)).sum := by
    rw [← List.reverse_reverse n.zeckendorf, hrev, List.reverse_cons, List.map_append,
      List.sum_append, List.map_reverse, List.sum_reverse]; simp [add_comm]
  have hdiff : beta ^ 3 - beta ^ 2 = beta := by
    calc beta ^ 3 - beta ^ 2 = beta * (beta ^ 2 - beta) := by ring
      _ = beta := by rw [beta_sq]; ring
  rw [hn_beta, show (beta ^ 3 + (xs.map (fun k ↦ beta ^ k)).sum) / √5 -
    (beta ^ 2 + (xs.map (fun k ↦ beta ^ k)).sum) / √5 = (beta ^ 3 - beta ^ 2) / √5 by ring, hdiff]

/-- Exact first-difference formula for `delta`. -/
theorem delta_succ_sub_delta (n : ℕ) :
    delta (n + 1) - delta n = if lastZeckBit n = 0 then beta ^ 2 / √5 else beta / √5 := by
  split_ifs with h0
  · exact delta_succ_sub_delta_of_lastZeckBit_eq_zero h0
  · rcases lastZeckBit_eq_zero_or_one n with hz | h1
    · exact (h0 hz).elim
    · exact delta_succ_sub_delta_of_lastZeckBit_eq_one h1

private theorem delta_add_ge (m k : ℕ) : delta m + (k : ℝ) * (beta / √5) ≤ delta (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc]
    have hstep : beta / √5 ≤ delta (m + k + 1) - delta (m + k) := by
      rw [delta_succ_sub_delta]; split_ifs
      · exact div_le_div_of_nonneg_right (by rw [beta_sq]; linarith) (le_of_lt sqrt_five_pos)
      · exact le_rfl
    push_cast; linarith

/-- The sequence `delta` is strictly increasing on `ℕ`. -/
theorem strictMono_delta : StrictMono delta :=
  strictMono_nat_of_lt_succ fun n ↦ by
    have := div_pos beta_pos sqrt_five_pos; have := delta_add_ge n 1; norm_num at this; linarith

/-- `delta` is injective on `ℕ`. -/
theorem delta_injective : Function.Injective delta := strictMono_delta.injective

/-- The sequence `delta` tends to `+∞` as `n → ∞`. -/
theorem tendsto_delta_atTop : Filter.Tendsto delta Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro b
  have hpos : 0 < beta / √5 := div_pos beta_pos sqrt_five_pos
  obtain ⟨N, hN⟩ := exists_nat_ge (b / (beta / √5))
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have h0 := delta_add_ge 0 n; simp only [delta_zero, zero_add] at h0
  exact le_trans ((div_le_iff₀ hpos).mp hN)
    (le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (le_of_lt hpos)) h0)

/-- Linear lower bound `(1 + n * beta) / √5 ≤ delta n` for every `1 ≤ n`. -/
theorem one_add_mul_beta_div_sqrt_five_le_delta {n : ℕ} (hn : 1 ≤ n) :
    (1 + (n : ℝ) * beta) / √5 ≤ delta n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := delta_add_ge 1 k; rw [delta_one, beta_sq] at h
  have : (1 + ((1 + k : ℕ) : ℝ) * beta) / √5 = (beta + 1) / √5 + (k : ℝ) * (beta / √5) := by
    push_cast; ring
  linarith

/-- At `n = 2`, `delta 2` attains equality `(1 + 2 * beta) / √5`. -/
theorem delta_two_eq_one_add_two_mul_beta_div_sqrt_five : delta 2 = (1 + 2 * beta) / √5 := by
  rw [delta_two]; congr 1
  generalize hb : (beta : ℝ) = b; have hbsq : b ^ 2 = b + 1 := hb ▸ beta_sq
  calc b ^ 3 = b * (b + 1) := by rw [← hbsq]; ring
    _ = b ^ 2 + b := by ring
    _ = 1 + 2 * b := by linarith

/-- Strict linear lower bound `(1 + n * beta) / √5 < delta n` for every `3 ≤ n`. -/
theorem one_add_mul_beta_div_sqrt_five_lt_delta {n : ℕ} (hn : 3 ≤ n) :
    (1 + (n : ℝ) * beta) / √5 < delta n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := delta_add_ge 3 k
  have hb4 : beta ^ 4 = 2 + 3 * beta := by
    generalize hb : (beta : ℝ) = b; have hbsq : b ^ 2 = b + 1 := hb ▸ beta_sq
    calc b ^ 4 = (b + 1) ^ 2 := by rw [← hbsq]; ring
      _ = b ^ 2 + 2 * b + 1 := by ring
      _ = 2 + 3 * b := by linarith
  rw [delta_three, hb4] at h
  have : (2 + 3 * beta) / √5 + (k : ℝ) * (beta / √5) - (1 + ((3 + k : ℕ) : ℝ) * beta) / √5 =
      1 / √5 := by push_cast; ring
  have : 0 < 1 / √5 := div_pos one_pos sqrt_five_pos
  linarith

/-! ### Trailing zeros, suffix parity class `zeckSuffixClass`, and `deltaPrime` bounds -/

/-- Number of trailing `0` bits at the end of `zeckWordMSB n` (`0` when `n = 0`, and the smallest
entry of `n.zeckendorf` minus `2` when `1 ≤ n`). -/
def zeckTrailingZeros (n : ℕ) : ℕ :=
  if h : n = 0 then 0
  else n.zeckendorf.getLast (by rw [Nat.zeckendorf_of_pos (Nat.pos_of_ne_zero h)]; simp) - 2

/-- Explicit unfolding of `zeckTrailingZeros`. -/
theorem zeckTrailingZeros_def (n : ℕ) :
    zeckTrailingZeros n = if h : n = 0 then 0 else
      n.zeckendorf.getLast (by rw [Nat.zeckendorf_of_pos (Nat.pos_of_ne_zero h)]; simp) - 2 := by
  rfl

/-- `zeckTrailingZeros 0 = 0`. -/
@[simp, grind =] theorem zeckTrailingZeros_zero : zeckTrailingZeros 0 = 0 := by rfl

private theorem getLast_zeckendorf_eq_add_two {n : ℕ} (hn : 1 ≤ n) :
    n.zeckendorf.getLast (zeckendorf_ne_nil_of_ne_zero (by omega)) =
      zeckTrailingZeros n + 2 := by
  have hne : n ≠ 0 := by omega
  have hge := (Nat.isZeckendorfRep_zeckendorf n).two_le_of_mem
    (List.getLast_mem (zeckendorf_ne_nil_of_ne_zero hne))
  rw [zeckTrailingZeros]; split_ifs with hz <;> omega

private theorem zeckBit_zeckTrailingZeros {n : ℕ} (hn : 1 ≤ n) :
    zeckBit n (zeckTrailingZeros n) = 1 := by
  rw [zeckBit, PaperLib.Nat.zeckendorfDigit_eq_one_iff, ← getLast_zeckendorf_eq_add_two hn]
  exact List.getLast_mem _

private theorem zeckBit_eq_zero_of_lt_zeckTrailingZeros {n j : ℕ} (hn : 1 ≤ n)
    (hj : j < zeckTrailingZeros n) : zeckBit n j = 0 := by
  rw [zeckBit, PaperLib.Nat.zeckendorfDigit_eq_zero_iff]; intro hmem
  have hle := getLast_le_of_isZeckendorfRep (Nat.isZeckendorfRep_zeckendorf n)
    (zeckendorf_ne_nil_of_ne_zero (by omega)) hmem
  rw [getLast_zeckendorf_eq_add_two hn] at hle; omega

/-- For `1 ≤ n`, `[1] ++ replicate m 0` is a suffix of `zeckWordMSB n` iff
`zeckTrailingZeros n = m`. -/
theorem one_append_replicate_zero_isSuffix_zeckWordMSB_iff {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ([1] ++ List.replicate m 0) <:+ zeckWordMSB n ↔ zeckTrailingZeros n = m := by
  constructor
  · rintro ⟨p, hp⟩
    have hrev : (zeckWordMSB n).reverse = List.replicate m 0 ++ ([1] ++ p.reverse) := by
      simpa [List.reverse_append, List.reverse_replicate, List.append_assoc] using
        congrArg List.reverse hp.symm
    have hm_lt : m < (zeckWordMSB n).length := by rw [← List.length_reverse, hrev]; simp
    have hbit_m : zeckBit n m = 1 := by
      have h := getElem?_reverse_zeckWordMSB hm_lt
      rw [hrev, List.getElem?_append_right (by simp)] at h
      simp only [List.length_replicate, Nat.sub_self, List.cons_append, List.getElem?_cons_zero,
        Option.some.injEq, Fin.ext_iff] at h; exact h.symm
    have hbit_lt : ∀ j < m, zeckBit n j = 0 := fun j hj ↦ by
      have h := getElem?_reverse_zeckWordMSB (lt_trans hj hm_lt)
      rw [hrev, List.getElem?_append_left (by simpa using hj), List.getElem?_replicate] at h
      simp only [hj, ↓reduceIte, Option.some.injEq, Fin.ext_iff] at h; exact h.symm
    rcases lt_trichotomy (zeckTrailingZeros n) m with hlt | heq | hgt
    · have := hbit_lt _ hlt; have := zeckBit_zeckTrailingZeros hn; omega
    · exact heq
    · have := zeckBit_eq_zero_of_lt_zeckTrailingZeros hn hgt; omega
  · rintro rfl; set t := zeckTrailingZeros n
    have ht_le : t + 2 ≤ n.greatestFib :=
      mem_zeckendorf_le_greatestFib
        (PaperLib.Nat.zeckendorfDigit_eq_one_iff.mp (zeckBit_zeckTrailingZeros hn))
    have hrange : List.range (n.greatestFib - 1) =
        List.range (t + 1) ++ (List.range (n.greatestFib - 1)).drop (t + 1) := by
      conv_lhs => rw [← List.take_append_drop (t + 1) (List.range (n.greatestFib - 1))]
      rw [List.take_range, Nat.min_eq_left (by omega)]
    have hpref : List.replicate t 0 ++ [1] <+: (zeckWordMSB n).reverse := by
      rw [reverse_zeckWordMSB, hrange, List.range_succ, List.map_append, List.map_append]
      refine ⟨((List.range (n.greatestFib - 1)).drop (t + 1)).map
        (fun j ↦ ⟨zeckBit n j, PaperLib.Nat.zeckendorfDigit_lt_two n (j + 2)⟩), ?_⟩
      congr 2
      · refine List.ext_getElem (by simp) fun j hj1 _ ↦ ?_
        simp only [List.length_replicate] at hj1
        simp only [List.getElem_replicate, List.getElem_map, List.getElem_range]
        ext; exact (zeckBit_eq_zero_of_lt_zeckTrailingZeros hn hj1).symm
      · simp only [List.map_singleton]; congr 1; ext; exact (zeckBit_zeckTrailingZeros hn).symm
    rw [← List.reverse_prefix]; simpa [List.reverse_replicate] using hpref

/-- Trailing-zero parity class `d(n) ∈ {0, 1, 2}` of the Zeckendorf expansion of `n`. -/
def zeckSuffixClass (n : ℕ) : ℕ :=
  if n = 0 then 0 else if zeckTrailingZeros n = 0 then 0
  else if zeckTrailingZeros n % 2 = 1 then 1 else 2

/-- Explicit unfolding of `zeckSuffixClass`. -/
theorem zeckSuffixClass_def (n : ℕ) :
    zeckSuffixClass n = if n = 0 then 0 else if zeckTrailingZeros n = 0 then 0
      else if zeckTrailingZeros n % 2 = 1 then 1 else 2 := by rfl

/-- `zeckSuffixClass 0 = 0`. -/
@[simp, grind =] theorem zeckSuffixClass_zero : zeckSuffixClass 0 = 0 := by rfl

/-- For every `n`, `zeckSuffixClass n < 3`. -/
theorem zeckSuffixClass_lt_three (n : ℕ) : zeckSuffixClass n < 3 := by
  rw [zeckSuffixClass]; split_ifs <;> omega

private theorem zeckTrailingZeros_of_singleton {n k : ℕ} (hn : 1 ≤ n) (hz : n.zeckendorf = [k]) :
    zeckTrailingZeros n = k - 2 := by
  have := getLast_zeckendorf_eq_add_two hn; simp only [hz, List.getLast_singleton] at this; omega

/-- `zeckSuffixClass 1 = 0`. -/
@[simp, grind =] theorem zeckSuffixClass_one : zeckSuffixClass 1 = 0 := by
  simp [zeckSuffixClass, zeckTrailingZeros_of_singleton le_rfl zeckendorf_one]

/-- `zeckSuffixClass 2 = 1`. -/
@[simp, grind =] theorem zeckSuffixClass_two : zeckSuffixClass 2 = 1 := by
  simp [zeckSuffixClass, zeckTrailingZeros_of_singleton (by decide) zeckendorf_two]

/-- `zeckSuffixClass 3 = 2`. -/
@[simp, grind =] theorem zeckSuffixClass_three : zeckSuffixClass 3 = 2 := by
  simp [zeckSuffixClass, zeckTrailingZeros_of_singleton (by decide) zeckendorf_three]

private theorem zeckSuffixClass_eq_zero_iff_zeckTrailingZeros {n : ℕ} (hn : 1 ≤ n) :
    zeckSuffixClass n = 0 ↔ zeckTrailingZeros n = 0 := by
  have h0 : n ≠ 0 := by omega
  simp only [zeckSuffixClass, h0, ↓reduceIte]; split_ifs with ht hm <;> simp_all

private theorem zeckSuffixClass_eq_one_iff_zeckTrailingZeros {n : ℕ} (hn : 1 ≤ n) :
    zeckSuffixClass n = 1 ↔ zeckTrailingZeros n % 2 = 1 := by
  have h0 : n ≠ 0 := by omega
  simp only [zeckSuffixClass, h0, ↓reduceIte]; split_ifs with ht hm <;> simp_all

private theorem zeckSuffixClass_eq_two_iff_zeckTrailingZeros {n : ℕ} (hn : 1 ≤ n) :
    zeckSuffixClass n = 2 ↔ zeckTrailingZeros n ≠ 0 ∧ zeckTrailingZeros n % 2 = 0 := by
  have h0 : n ≠ 0 := by omega
  simp only [zeckSuffixClass, h0, ↓reduceIte]; split_ifs with ht hm
  · simp [ht]
  · simp [hm]
  · simp [ht]; omega

/-- For `1 ≤ n`, `zeckSuffixClass n = 0` iff `[1]` is a suffix of `zeckWordMSB n`. -/
theorem zeckSuffixClass_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) :
    zeckSuffixClass n = 0 ↔ [1] <:+ zeckWordMSB n := by
  rw [zeckSuffixClass_eq_zero_iff_zeckTrailingZeros hn,
    ← one_append_replicate_zero_isSuffix_zeckWordMSB_iff hn 0]; simp

/-- For `1 ≤ n`, `zeckSuffixClass n = 0` iff `lastZeckBit n = 1`. -/
theorem zeckSuffixClass_eq_zero_iff_lastZeckBit {n : ℕ} (hn : 1 ≤ n) :
    zeckSuffixClass n = 0 ↔ lastZeckBit n = 1 := by
  rw [zeckSuffixClass_eq_zero_iff_zeckTrailingZeros hn, lastZeckBit_eq_one_iff]
  refine ⟨fun ht ↦ ?_, fun hmem2 ↦ ?_⟩
  · have hlast := getLast_zeckendorf_eq_add_two hn
    rw [ht, zero_add] at hlast; rw [← hlast]; exact List.getLast_mem _
  · have hle := getLast_le_of_isZeckendorfRep (Nat.isZeckendorfRep_zeckendorf n)
      (zeckendorf_ne_nil_of_ne_zero (by omega)) hmem2
    rw [getLast_zeckendorf_eq_add_two hn] at hle; omega

/-- For `1 ≤ n`, `zeckSuffixClass n = 1` iff `zeckWordMSB n` has suffix
`[1] ++ replicate (2 * i + 1) 0` for some `i : ℕ`. -/
theorem zeckSuffixClass_eq_one_iff {n : ℕ} (hn : 1 ≤ n) :
    zeckSuffixClass n = 1 ↔
      ∃ i : ℕ, ([1] ++ List.replicate (2 * i + 1) 0) <:+ zeckWordMSB n := by
  simp_rw [one_append_replicate_zero_isSuffix_zeckWordMSB_iff hn]
  rw [zeckSuffixClass_eq_one_iff_zeckTrailingZeros hn]
  exact ⟨fun _ ↦ ⟨zeckTrailingZeros n / 2, by omega⟩, fun ⟨_, _⟩ ↦ by omega⟩

/-- For `1 ≤ n`, `zeckSuffixClass n = 2` iff `zeckWordMSB n` has suffix
`[1] ++ replicate (2 * i + 2) 0` for some `i : ℕ`. -/
theorem zeckSuffixClass_eq_two_iff {n : ℕ} (hn : 1 ≤ n) :
    zeckSuffixClass n = 2 ↔
      ∃ i : ℕ, ([1] ++ List.replicate (2 * i + 2) 0) <:+ zeckWordMSB n := by
  simp_rw [one_append_replicate_zero_isSuffix_zeckWordMSB_iff hn]
  rw [zeckSuffixClass_eq_two_iff_zeckTrailingZeros hn]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨zeckTrailingZeros n / 2 - 1, by omega⟩, fun ⟨_, _⟩ ↦ by omega⟩

private theorem abs_sum_neg_inv_beta_pow_lt {u : List ℕ}
    (hpw : u.Pairwise (fun a b ↦ a + 2 ≤ b)) :
    ∀ {b : ℕ}, 1 ≤ b → (∀ x ∈ u, b ≤ x) →
      |(u.map (fun k ↦ (-beta⁻¹) ^ k)).sum| < beta⁻¹ ^ (b - 1) := by
  have hrpos : 0 < beta⁻¹ := inv_pos.mpr beta_pos
  have hrlt : beta⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_beta
  induction u with
  | nil =>
    intro b _ _; simp only [List.map_nil, List.sum_nil, abs_zero]; exact pow_pos hrpos _
  | cons x xs ih =>
    intro b hb hlo; rw [List.pairwise_cons] at hpw
    have hbx : b ≤ x := hlo x List.mem_cons_self
    have hih := ih hpw.2 (by omega : 1 ≤ x + 2) hpw.1
    rw [show x + 2 - 1 = x + 1 by omega] at hih; simp only [List.map_cons, List.sum_cons]
    have htri := abs_add_le ((-beta⁻¹) ^ x) ((xs.map (fun k ↦ (-beta⁻¹) ^ k)).sum)
    have habs_x : |(-beta⁻¹) ^ x| = beta⁻¹ ^ x := by rw [abs_pow, abs_neg, abs_of_pos hrpos]
    obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
    have hstep : beta⁻¹ ^ (m + 1) + beta⁻¹ ^ (m + 1 + 1) = beta⁻¹ ^ m := by
      rw [pow_add, show m + 1 + 1 = m + 2 from rfl, pow_add, pow_one, ← mul_add,
        inv_beta_add_inv_beta_sq, mul_one]
    have hmono := pow_le_pow_of_le_one (le_of_lt hrpos) (le_of_lt hrlt) (by omega : b - 1 ≤ m)
    linarith

private theorem deltaPrime_eq_reverse_sum (n : ℕ) :
    deltaPrime n = ((n.zeckendorf.reverse).map (fun k ↦ (-beta⁻¹) ^ k)).sum / √5 := by
  rw [deltaPrime, List.map_reverse, List.sum_reverse]
  congr 2; exact List.map_congr_left fun k _ ↦ neg_beta_zpow_neg_natCast k

/-- Strict upper bound `|deltaPrime n| < 1 / (beta * √5)` for every positive integer `n`. -/
theorem abs_deltaPrime_lt {n : ℕ} (hn : 0 < n) : |deltaPrime n| < 1 / (beta * √5) := by
  obtain ⟨s, xs, hcons⟩ := List.exists_cons_of_ne_nil
    (List.reverse_ne_nil_iff.mpr (zeckendorf_ne_nil_of_ne_zero hn.ne'))
  have hlo : ∀ x ∈ n.zeckendorf.reverse, 2 ≤ x := fun x hx ↦
    (Nat.isZeckendorfRep_zeckendorf n).two_le_of_mem (List.mem_reverse.mp hx)
  have hlt := abs_sum_neg_inv_beta_pow_lt (reverse_zeckendorf_pairwise n) (by decide : 1 ≤ 2) hlo
  rw [hcons, show 2 - 1 = 1 from rfl, pow_one] at hlt
  rw [deltaPrime_eq_reverse_sum, hcons, abs_div, abs_of_pos sqrt_five_pos,
    div_lt_iff₀ sqrt_five_pos]
  have hrhs : 1 / (beta * √5) * √5 = beta⁻¹ := by
    have := ne_of_gt sqrt_five_pos; field_simp
  linarith

private theorem reverse_zeckendorf_cons_trailingZeros {n : ℕ} (hn : 0 < n) :
    ∃ xs : List ℕ, n.zeckendorf.reverse = (zeckTrailingZeros n + 2) :: xs ∧
      xs.Pairwise (fun a b ↦ a + 2 ≤ b) ∧ ∀ y ∈ xs, zeckTrailingZeros n + 4 ≤ y := by
  have hne := zeckendorf_ne_nil_of_ne_zero hn.ne'
  obtain ⟨s, xs, hcons⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hne)
  have hhead : n.zeckendorf.reverse.head? = n.zeckendorf.getLast? := by simp
  rw [hcons, List.head?_cons, List.getLast?_eq_some_getLast hne,
    getLast_zeckendorf_eq_add_two hn, Option.some.injEq] at hhead
  subst hhead
  have hpw := List.pairwise_cons.mp (hcons ▸ reverse_zeckendorf_pairwise n)
  exact ⟨xs, hcons, hpw.2, fun y hy ↦ by have := hpw.1 y hy; omega⟩

private theorem abs_deltaPrime_sub_lead_lt {n : ℕ} (hn : 0 < n) :
    |deltaPrime n - (-beta⁻¹) ^ (zeckTrailingZeros n + 2) / √5| <
      beta⁻¹ ^ (zeckTrailingZeros n + 2) / √5 := by
  rcases reverse_zeckendorf_cons_trailingZeros hn with ⟨xs, hrev, hpw, hlo⟩
  set s := zeckTrailingZeros n + 2
  have htail := abs_sum_neg_inv_beta_pow_lt hpw (by omega : 1 ≤ s + 2)
    (fun y hy ↦ by have := hlo y hy; omega)
  rw [show s + 2 - 1 = s + 1 by omega] at htail
  have hlt_s := pow_lt_pow_right_of_lt_one₀ (inv_pos.mpr beta_pos)
    (inv_lt_one_of_one_lt₀ one_lt_beta) (Nat.lt_succ_self s)
  rw [deltaPrime_eq_reverse_sum, hrev, List.map_cons, List.sum_cons, add_div, add_sub_cancel_left,
    abs_div, abs_of_pos sqrt_five_pos]
  exact div_lt_div_of_pos_right (lt_trans htail hlt_s) sqrt_five_pos

/-- If `0 < n` and `zeckSuffixClass n = 0` or `2`, then `0 < deltaPrime n`. -/
theorem deltaPrime_pos_of_zeckSuffixClass {n : ℕ} (hn : 0 < n)
    (hd : zeckSuffixClass n = 0 ∨ zeckSuffixClass n = 2) : 0 < deltaPrime n := by
  have heven : Even (zeckTrailingZeros n + 2) := by
    rcases hd with hd0 | hd2
    · have := (zeckSuffixClass_eq_zero_iff_zeckTrailingZeros hn).mp hd0; exact ⟨1, by omega⟩
    · have := (zeckSuffixClass_eq_two_iff_zeckTrailingZeros hn).mp hd2
      exact ⟨zeckTrailingZeros n / 2 + 1, by omega⟩
  have h := abs_deltaPrime_sub_lead_lt hn; rw [heven.neg_pow] at h; linarith [(abs_lt.mp h).1]

/-- If `0 < n` and `zeckSuffixClass n = 1`, then `deltaPrime n < 0`. -/
theorem deltaPrime_neg_of_zeckSuffixClass {n : ℕ} (hn : 0 < n)
    (hd : zeckSuffixClass n = 1) : deltaPrime n < 0 := by
  have hodd : Odd (zeckTrailingZeros n + 2) := by
    have := (zeckSuffixClass_eq_one_iff_zeckTrailingZeros hn).mp hd
    exact ⟨zeckTrailingZeros n / 2 + 1, by omega⟩
  have h := abs_deltaPrime_sub_lead_lt hn
  rw [hodd.neg_pow, neg_div] at h; linarith [(abs_lt.mp h).2]

/-- For `0 < n`, `0 < deltaPrime n` iff `zeckSuffixClass n = 0` or `2`. -/
theorem deltaPrime_pos_iff {n : ℕ} (hn : 0 < n) :
    0 < deltaPrime n ↔ zeckSuffixClass n = 0 ∨ zeckSuffixClass n = 2 := by
  refine ⟨fun hpos ↦ ?_, deltaPrime_pos_of_zeckSuffixClass hn⟩
  have := zeckSuffixClass_lt_three n
  by_cases hd1 : zeckSuffixClass n = 1
  · linarith [deltaPrime_neg_of_zeckSuffixClass hn hd1]
  · omega

/-- For `0 < n`, `deltaPrime n < 0` iff `zeckSuffixClass n = 1`. -/
theorem deltaPrime_neg_iff {n : ℕ} (hn : 0 < n) :
    deltaPrime n < 0 ↔ zeckSuffixClass n = 1 := by
  refine ⟨fun hneg ↦ ?_, deltaPrime_neg_of_zeckSuffixClass hn⟩
  have := zeckSuffixClass_lt_three n
  by_cases hd1 : zeckSuffixClass n = 1; · exact hd1
  linarith [deltaPrime_pos_of_zeckSuffixClass hn (by omega)]

/-- Two-sided unit-interval bound `(n : ℝ) - 1 < delta n ∧ delta n < (n : ℝ) + 1` for `1 ≤ n`. -/
theorem sub_one_lt_delta_and_lt_add_one {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) - 1 < delta n ∧ delta n < (n : ℝ) + 1 := by
  have habs := abs_deltaPrime_lt hn; have hbinet := delta_sub_deltaPrime n
  have h5 : (1 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hinv_lt : 1 / (beta * √5) < 1 :=
    (div_lt_one (by positivity)).mpr (by nlinarith [one_lt_beta])
  rcases abs_lt.mp (lt_trans habs hinv_lt) with ⟨_, _⟩; exact ⟨by linarith, by linarith⟩

/-! ### Successor transitions of `zeckSuffixClass` -/

private theorem getLast_eq_head_of_eq_reverse {l u : List ℕ} (hl : l ≠ []) (hu : u ≠ [])
    (heq : l = u.reverse) : l.getLast hl = u.head hu := by
  have h : l.getLast? = u.head? := by rw [heq, List.getLast?_reverse]
  rwa [List.getLast?_eq_some_getLast hl, List.head?_eq_some_head hu, Option.some.injEq] at h

private theorem lastZeckBit_eq_zero_of_trailingZeros_ne_zero {n : ℕ} (hn : 1 ≤ n)
    (ht : zeckTrailingZeros n ≠ 0) : lastZeckBit n = 0 := by
  rcases lastZeckBit_eq_zero_or_one n with hz | ho; · exact hz
  exact (ht ((zeckSuffixClass_eq_zero_iff_zeckTrailingZeros hn).mp
    ((zeckSuffixClass_eq_zero_iff_lastZeckBit hn).mpr ho))).elim

/-- If `1 ≤ n` and `zeckSuffixClass n = 0`, then `zeckSuffixClass (n + 1) = 1`. -/
theorem zeckSuffixClass_succ_of_eq_zero {n : ℕ} (hn : 1 ≤ n) (h : zeckSuffixClass n = 0) :
    zeckSuffixClass (n + 1) = 1 := by
  rcases reverse_zeckendorf_of_lastZeckBit_eq_one
    ((zeckSuffixClass_eq_zero_iff_lastZeckBit hn).mp h) with ⟨xs, hrev, hpw, hlo⟩
  have hsucc := zeckendorf_succ_of_reverse_cons_two hrev hpw hlo
  rcases carryFib_head_prop (k := 3) hpw hlo with ⟨hge, hmod⟩
  have hlast := getLast_eq_head_of_eq_reverse
    (zeckendorf_ne_nil_of_ne_zero (n := n + 1) (by omega)) (carryFib_ne_nil 3 xs) hsucc
  have ht := getLast_zeckendorf_eq_add_two (n := n + 1) (by omega)
  rw [hlast] at ht; rw [zeckSuffixClass_eq_one_iff_zeckTrailingZeros (by omega)]; omega

private theorem zeckSuffixClass_succ_of_two_le_zeckTrailingZeros {n : ℕ}
    (ht : 2 ≤ zeckTrailingZeros n) : zeckSuffixClass (n + 1) = 0 := by
  have hn : 1 ≤ n := by cases n with | zero => simp at ht | succ m => omega
  rcases reverse_zeckendorf_cons_trailingZeros hn with ⟨xs, hrev, _, _⟩
  have hsucc := zeckendorf_succ_of_lastZeckBit_eq_zero
    (lastZeckBit_eq_zero_of_trailingZeros_ne_zero hn (by omega))
  have hcarry : carryFib 2 n.zeckendorf.reverse = 2 :: (zeckTrailingZeros n + 2) :: xs := by
    rw [hrev, carryFib]; split_ifs with hc <;> [omega; rfl]
  exact (zeckSuffixClass_eq_zero_iff_lastZeckBit (by omega)).mpr
    (lastZeckBit_eq_one_iff.mpr (by rw [hsucc, hcarry, List.mem_reverse]; exact List.mem_cons_self))

/-- If `3 ≤ zeckTrailingZeros n`, then `zeckSuffixClass (n + 1) = 0`. -/
theorem zeckSuffixClass_succ_of_three_le_zeckTrailingZeros {n : ℕ}
    (ht : 3 ≤ zeckTrailingZeros n) : zeckSuffixClass (n + 1) = 0 :=
  zeckSuffixClass_succ_of_two_le_zeckTrailingZeros (by omega)

/-- If `1 ≤ n` and `zeckSuffixClass n = 2`, then `zeckSuffixClass (n + 1) = 0`. -/
theorem zeckSuffixClass_succ_of_eq_two {n : ℕ} (hn : 1 ≤ n) (h : zeckSuffixClass n = 2) :
    zeckSuffixClass (n + 1) = 0 := by
  have := (zeckSuffixClass_eq_two_iff_zeckTrailingZeros hn).mp h
  exact zeckSuffixClass_succ_of_two_le_zeckTrailingZeros (by omega)

private theorem zeckSuffixClass_succ_eq_two_of_zeckTrailingZeros_eq_one {n : ℕ} (hn : 1 ≤ n)
    (ht : zeckTrailingZeros n = 1) : zeckSuffixClass (n + 1) = 2 := by
  have hsucc := zeckendorf_succ_of_lastZeckBit_eq_zero
    (lastZeckBit_eq_zero_of_trailingZeros_ne_zero hn (by omega))
  rcases reverse_zeckendorf_cons_trailingZeros hn with ⟨xs, hrev, hpw, hlo⟩
  rw [ht] at hrev hlo
  have hcarry : carryFib 2 n.zeckendorf.reverse = carryFib 4 xs := by rw [hrev, carryFib]; simp
  rcases carryFib_head_prop (k := 4) hpw (fun y hy ↦ by have := hlo y hy; omega) with ⟨hge, hmod⟩
  have hlast := getLast_eq_head_of_eq_reverse
    (zeckendorf_ne_nil_of_ne_zero (n := n + 1) (by omega)) (carryFib_ne_nil 4 xs)
    (by rw [hsucc, hcarry])
  have ht1 := getLast_zeckendorf_eq_add_two (n := n + 1) (by omega)
  rw [hlast] at ht1; rw [zeckSuffixClass_eq_two_iff_zeckTrailingZeros (by omega)]; omega

/-- If `1 ≤ n` and `zeckSuffixClass n = 1`, then `zeckSuffixClass (n + 1)` equals `2` or `0`. -/
theorem zeckSuffixClass_succ_of_eq_one {n : ℕ} (hn : 1 ≤ n) (h : zeckSuffixClass n = 1) :
    zeckSuffixClass (n + 1) = 2 ∨ zeckSuffixClass (n + 1) = 0 := by
  have := (zeckSuffixClass_eq_one_iff_zeckTrailingZeros hn).mp h
  by_cases ht1 : zeckTrailingZeros n = 1
  · exact Or.inl (zeckSuffixClass_succ_eq_two_of_zeckTrailingZeros_eq_one hn ht1)
  · exact Or.inr (zeckSuffixClass_succ_of_three_le_zeckTrailingZeros (by omega))

/-- For `1 ≤ n`, `zeckSuffixClass (n + 1) = 2` iff `zeckTrailingZeros n = 1`. -/
theorem zeckSuffixClass_succ_eq_two_iff_zeckTrailingZeros_eq_one {n : ℕ} (hn : 1 ≤ n) :
    zeckSuffixClass (n + 1) = 2 ↔ zeckTrailingZeros n = 1 := by
  refine ⟨fun h2 ↦ ?_, zeckSuffixClass_succ_eq_two_of_zeckTrailingZeros_eq_one hn⟩
  by_contra hne
  rcases Nat.eq_zero_or_pos (zeckTrailingZeros n) with ht0 | _
  · have := zeckSuffixClass_succ_of_eq_zero hn
      ((zeckSuffixClass_eq_zero_iff_zeckTrailingZeros hn).mpr ht0); omega
  · have := zeckSuffixClass_succ_of_two_le_zeckTrailingZeros (n := n) (by omega); omega

/-- For `1 ≤ n`, `zeckSuffixClass (n + 1) = 2` iff `[1, 0] <:+ zeckWordMSB n`. -/
theorem zeckSuffixClass_succ_eq_two_iff_isSuffix {n : ℕ} (hn : 1 ≤ n) :
    zeckSuffixClass (n + 1) = 2 ↔ [1, 0] <:+ zeckWordMSB n := by
  rw [zeckSuffixClass_succ_eq_two_iff_zeckTrailingZeros_eq_one hn,
    ← one_append_replicate_zero_isSuffix_zeckWordMSB_iff hn 1]; rfl

/-- For `1 ≤ n`, `zeckSuffixClass (n + 1) = 1` iff `zeckSuffixClass n = 0`. -/
theorem zeckSuffixClass_succ_eq_one_iff {n : ℕ} (hn : 1 ≤ n) :
    zeckSuffixClass (n + 1) = 1 ↔ zeckSuffixClass n = 0 := by
  refine ⟨fun h1 ↦ ?_, zeckSuffixClass_succ_of_eq_zero hn⟩
  have := zeckSuffixClass_lt_three n
  by_cases hd0 : zeckSuffixClass n = 0; · exact hd0
  by_cases hd1 : zeckSuffixClass n = 1
  · rcases zeckSuffixClass_succ_of_eq_one hn hd1 with _ | _ <;> omega
  · have := zeckSuffixClass_succ_of_eq_two hn (by omega); omega

/-! ### Fibonacci shift maps `tau0` and `tau1`, iterated decompositions, and set partitions -/

/-- The Fibonacci index-shift map `τ_0(n) = ∑_{k ∈ Z(n)} F_{k + 1} = ∑_{j ≥ 0} ε_j F_{j + 3}`,
defined via `Nat.fibSuccShift`. -/
abbrev tau0 : ℕ → ℕ := Nat.fibSuccShift

/-- The inhomogeneous Fibonacci index-shift map `τ_1(n) = τ_0(n) + F_2`. -/
def tau1 (n : ℕ) : ℕ := tau0 n + Nat.fib 2

/-- Explicit unfolding of `tau1`. -/
theorem tau1_def (n : ℕ) : tau1 n = tau0 n + Nat.fib 2 := by rfl

/-- `tau1 n = tau0 n + 1` since `F_2 = 1`. -/
theorem tau1_eq_tau0_add_one (n : ℕ) : tau1 n = tau0 n + 1 := by rfl

/-- `tau1 0 = 1`. -/
@[simp, grind =] theorem tau1_zero : tau1 0 = 1 := by simp [tau1]

/-- `tau0 1 = 2`. -/
@[simp, grind =] theorem tau0_one : tau0 1 = 2 :=
  Nat.fibSuccShift_fib (k := 2) le_rfl

/-- `tau1 1 = 3`. -/
@[simp, grind =] theorem tau1_one : tau1 1 = 3 := by rw [tau1, tau0_one]; rfl

/-- Infinite series presentation `tau0 n = ∑' j, zeckBit n j * F_{j + 3}`. -/
theorem tau0_eq_tsum (n : ℕ) : tau0 n = ∑' j : ℕ, zeckBit n j * Nat.fib (j + 3) := by
  simpa [Nat.fibSuccShift_def] using (tsum_zeckBit_mul n (fun k ↦ Nat.fib (k + 1))).symm

/-- Infinite series presentation `tau1 n = (∑' j, zeckBit n j * F_{j + 3}) + F_2`. -/
theorem tau1_eq_tsum (n : ℕ) :
    tau1 n = (∑' j : ℕ, zeckBit n j * Nat.fib (j + 3)) + Nat.fib 2 := by rw [tau1_def, tau0_eq_tsum]

private theorem sum_map_geom_shift (c : ℝ) (l : List ℕ) :
    (l.map ((fun k ↦ c ^ k) ∘ (· + 1))).sum = c * (l.map (fun k ↦ c ^ k)).sum := by
  induction l with
  | nil => simp
  | cons k t ih =>
    simp only [List.map_cons, Function.comp_apply, List.sum_cons, pow_succ', ih]; ring

/-- Scaling law `delta (tau0 n) = beta * delta n`. -/
theorem delta_tau0 (n : ℕ) : delta (tau0 n) = beta * delta n := by
  rw [delta, Nat.zeckendorf_fibSuccShift, List.map_map, sum_map_geom_shift, delta]; ring

/-- Scaling law `delta (tau1 n) = beta * delta n + beta ^ 2 / √5`. -/
theorem delta_tau1 (n : ℕ) : delta (tau1 n) = beta * delta n + beta ^ 2 / √5 := by
  rw [tau1_eq_tau0_add_one]
  have hbit : lastZeckBit (tau0 n) = 0 :=
    lastZeckBit_eq_zero_iff.mpr (Nat.mem_range_fibSuccShift_iff.mp ⟨n, rfl⟩)
  linarith [delta_succ_sub_delta_of_lastZeckBit_eq_zero hbit, delta_tau0 n]

/-- Conjugate scaling law `deltaPrime (tau0 n) = -beta⁻¹ * deltaPrime n`. -/
theorem deltaPrime_tau0 (n : ℕ) : deltaPrime (tau0 n) = -beta⁻¹ * deltaPrime n := by
  rw [deltaPrime_eq_reverse_sum, deltaPrime_eq_reverse_sum, List.map_reverse, List.sum_reverse,
    List.map_reverse, List.sum_reverse, Nat.zeckendorf_fibSuccShift, List.map_map,
    sum_map_geom_shift]; ring

/-- Conjugate scaling law `deltaPrime (tau1 n) = -beta⁻¹ * deltaPrime n + beta⁻¹ ^ 2 / √5`. -/
theorem deltaPrime_tau1 (n : ℕ) :
    deltaPrime (tau1 n) = -beta⁻¹ * deltaPrime n + beta⁻¹ ^ 2 / √5 := by
  have hbinet1 := delta_sub_deltaPrime (tau1 n); have hbinet0 := delta_sub_deltaPrime (tau0 n)
  rw [tau1_eq_tau0_add_one] at hbinet1 ⊢; push_cast at hbinet1
  have hd1 := delta_tau1 n; rw [tau1_eq_tau0_add_one] at hd1
  have hfib2 : (1 : ℝ) = beta ^ 2 / √5 - beta⁻¹ ^ 2 / √5 := by
    have hb := Real.coe_fib_eq 2
    have hconj : Real.goldenConj = -beta⁻¹ := by rw [beta, Real.inv_goldenRatio, neg_neg]
    rw [Nat.fib_two, Nat.cast_one, hconj, neg_sq, sub_div] at hb; exact hb
  linarith [delta_tau0 n, deltaPrime_tau0 n]

/-- `tau1` is strictly increasing on `ℕ`. -/
theorem strictMono_tau1 : StrictMono tau1 := fun _ _ hab ↦
  Nat.add_lt_add_right (Nat.fibSuccShift_strictMono hab) 1

/-- `tau1` is injective on `ℕ`. -/
theorem tau1_injective : Function.Injective tau1 := strictMono_tau1.injective

/-- For `1 ≤ n`, `2 ≤ tau0 n`. -/
theorem two_le_tau0 {n : ℕ} (hn : 1 ≤ n) : 2 ≤ tau0 n := by
  simpa [tau0_one] using Nat.fibSuccShift_strictMono.monotone hn

/-- For `1 ≤ n`, `0 < tau0 n`. -/
theorem tau0_pos {n : ℕ} (hn : 1 ≤ n) : 0 < tau0 n := lt_of_lt_of_le (by decide) (two_le_tau0 hn)

/-- Block-step recurrence `tau0 (n + 1) = tau0 n + (if zeckSuffixClass (n + 1) = 1 then 1 else 2)`
for `1 ≤ n`. -/
theorem tau0_succ_eq {n : ℕ} (hn : 1 ≤ n) :
    tau0 (n + 1) = tau0 n + if zeckSuffixClass (n + 1) = 1 then 1 else 2 := by
  split_ifs with hd1
  · rcases reverse_zeckendorf_of_lastZeckBit_eq_one
      ((zeckSuffixClass_eq_zero_iff_lastZeckBit hn).mp
        ((zeckSuffixClass_succ_eq_one_iff hn).mp hd1)) with ⟨xs, hrev, hpw, hlo⟩
    rw [tau0, Nat.fibSuccShift_def, zeckendorf_succ_of_reverse_cons_two hrev hpw hlo,
      List.map_reverse, List.sum_reverse, (carryFib_sums 3 xs).2.2]
    have hn_tau0 : tau0 n = 2 + (xs.map (fun m ↦ Nat.fib (m + 1))).sum := by
      rw [tau0, Nat.fibSuccShift_def, ← List.reverse_reverse n.zeckendorf, hrev, List.reverse_cons,
        List.map_append, List.sum_append, List.map_reverse, List.sum_reverse]
      have hf3 : Nat.fib 3 = 2 := rfl; simp [hf3, Nat.add_comm]
    change Nat.fib 4 + (xs.map (fun m ↦ Nat.fib (m + 1))).sum = tau0 n + 1
    have hf4 : Nat.fib 4 = 3 := rfl; omega
  · have h0 : lastZeckBit n = 0 := by
      rcases lastZeckBit_eq_zero_or_one n with hz | ho; · exact hz
      exact (hd1 ((zeckSuffixClass_succ_eq_one_iff hn).mpr
        ((zeckSuffixClass_eq_zero_iff_lastZeckBit hn).mpr ho))).elim
    rw [tau0, Nat.fibSuccShift_def, zeckendorf_succ_of_lastZeckBit_eq_zero h0, List.map_reverse,
      List.sum_reverse, (carryFib_sums 2 _).2.2, ← List.sum_reverse, ← List.map_reverse,
      List.reverse_reverse, ← Nat.fibSuccShift_def]
    change Nat.fib 3 + tau0 n = tau0 n + 2
    have hf3 : Nat.fib 3 = 2 := rfl; omega

/-- Block-length difference formula `tau0 (n + 1) - tau0 n` for `1 ≤ n`. -/
theorem tau0_succ_sub_tau0 {n : ℕ} (hn : 1 ≤ n) :
    tau0 (n + 1) - tau0 n = if zeckSuffixClass (n + 1) = 1 then 1 else 2 := by
  rw [tau0_succ_eq hn, Nat.add_sub_cancel_left]

private theorem zeckTrailingZeros_tau0 {n : ℕ} (hn : 1 ≤ n) :
    zeckTrailingZeros (tau0 n) = zeckTrailingZeros n + 1 := by
  have hpos := tau0_pos hn
  have hne0 := zeckendorf_ne_nil_of_ne_zero (n := tau0 n) (by omega)
  have hnen := zeckendorf_ne_nil_of_ne_zero (n := n) (by omega)
  have hq : (tau0 n).zeckendorf.getLast? = (n.zeckendorf.map (· + 1)).getLast? := by
    rw [Nat.zeckendorf_fibSuccShift]
  rw [List.getLast?_eq_some_getLast hne0, List.getLast?_eq_some_getLast (by simpa using hnen),
    List.getLast_map, Option.some.injEq] at hq
  have := getLast_zeckendorf_eq_add_two hpos; have := getLast_zeckendorf_eq_add_two hn; omega

/-- Iterated scaling `delta ((tau0^[r]) n) = beta ^ r * delta n`. -/
theorem delta_iterate_tau0 (r n : ℕ) : delta ((tau0^[r]) n) = beta ^ r * delta n := by
  induction r with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply', delta_tau0, ih]; ring

private theorem one_le_iterate_tau0 {k : ℕ} (hk : 1 ≤ k) (r : ℕ) : 1 ≤ (tau0^[r]) k := by
  induction r with
  | zero => exact hk
  | succ r ih => rw [Function.iterate_succ_apply']; exact tau0_pos ih

private theorem zeckTrailingZeros_iterate_tau0 {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    zeckTrailingZeros ((tau0^[r]) k) = zeckTrailingZeros k + r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', zeckTrailingZeros_tau0 (one_le_iterate_tau0 hk r), ih]; omega

private theorem exists_iterate_tau0_decomposition {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ zeckSuffixClass k = 0 ∧ (tau0^[zeckTrailingZeros n]) k = n := by
  set r := zeckTrailingZeros n
  have hne := zeckendorf_ne_nil_of_ne_zero (n := n) (by omega)
  have hge : ∀ x ∈ n.zeckendorf, r + 2 ≤ x := fun x hx ↦ by
    have hle := getLast_le_of_isZeckendorfRep (Nat.isZeckendorfRep_zeckendorf n) hne hx
    rwa [getLast_zeckendorf_eq_add_two hn] at hle
  let l₀ := n.zeckendorf.map (· - r)
  have hl₀ : l₀.IsZeckendorfRep := isZeckendorfRep_of_pairwise
    (fun y hy ↦ by rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; have := hge x hx; omega)
    (List.pairwise_map.mpr
      ((Nat.isZeckendorfRep_zeckendorf n).pairwise_add_two_le.imp_of_mem
        fun {a b} ha hb hab ↦ by have := hge a ha; have := hge b hb; omega))
  let k := (l₀.map Nat.fib).sum
  have hk_zeck : k.zeckendorf = l₀ := Nat.zeckendorf_sum_fib hl₀
  have hk_pos : 1 ≤ k := by
    by_contra hk0; have hkz : k = 0 := by omega
    rw [hkz, Nat.zeckendorf_zero] at hk_zeck; simp [l₀, hne] at hk_zeck
  have hk_d0 : zeckSuffixClass k = 0 := by
    rw [zeckSuffixClass_eq_zero_iff_lastZeckBit hk_pos, lastZeckBit_eq_one_iff, hk_zeck]
    refine List.mem_map.mpr ⟨n.zeckendorf.getLast hne, List.getLast_mem hne, ?_⟩
    rw [getLast_zeckendorf_eq_add_two hn]; omega
  have hiter_map : ∀ m : ℕ, ((tau0^[m]) k).zeckendorf = k.zeckendorf.map (· + m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', Nat.zeckendorf_fibSuccShift, ih, List.map_map]
      exact List.map_congr_left fun _ _ ↦ by simp; omega
  have hiter_zeck : ((tau0^[r]) k).zeckendorf = n.zeckendorf := by
    rw [hiter_map r, hk_zeck, List.map_map]
    conv_rhs => rw [← List.map_id n.zeckendorf]
    exact List.map_congr_left fun x hx ↦ by have := hge x hx; simp; omega
  exact ⟨k, hk_pos, hk_d0, by
    rw [← Nat.sum_zeckendorf_fib ((tau0^[r]) k), hiter_zeck, Nat.sum_zeckendorf_fib]⟩

/-- Odd iterates of `tau0` applied to `1 ≤ k` with `zeckSuffixClass k = 0` have suffix class `1`. -/
theorem zeckSuffixClass_iterate_tau0_odd {m k : ℕ} (hk : 1 ≤ k) (hd : zeckSuffixClass k = 0) :
    zeckSuffixClass ((tau0^[2 * m + 1]) k) = 1 := by
  rw [zeckSuffixClass_eq_one_iff_zeckTrailingZeros (one_le_iterate_tau0 hk (2 * m + 1)),
    zeckTrailingZeros_iterate_tau0 hk (2 * m + 1),
    (zeckSuffixClass_eq_zero_iff_zeckTrailingZeros hk).mp hd]; omega

/-- Positive even iterates of `tau0` applied to `1 ≤ k` with `zeckSuffixClass k = 0` have suffix
class `2`. -/
theorem zeckSuffixClass_iterate_tau0_even {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hd : zeckSuffixClass k = 0) : zeckSuffixClass ((tau0^[2 * m]) k) = 2 := by
  rw [zeckSuffixClass_eq_two_iff_zeckTrailingZeros (one_le_iterate_tau0 hk (2 * m)),
    zeckTrailingZeros_iterate_tau0 hk (2 * m),
    (zeckSuffixClass_eq_zero_iff_zeckTrailingZeros hk).mp hd]; omega

/-- Every `1 ≤ n` with `zeckSuffixClass n = 1` is uniquely represented as `(tau0^[2 * m + 1]) k`
with `m : ℕ`, `1 ≤ k`, and `zeckSuffixClass k = 0`. -/
theorem existsUnique_iterate_tau0_of_zeckSuffixClass_eq_one {n : ℕ} (hn : 1 ≤ n)
    (hd : zeckSuffixClass n = 1) :
    ∃! p : ℕ × ℕ, 1 ≤ p.2 ∧ zeckSuffixClass p.2 = 0 ∧ (tau0^[2 * p.1 + 1]) p.2 = n := by
  rcases exists_iterate_tau0_decomposition hn with ⟨k, hk, hkd0, hiter⟩
  have hmod := (zeckSuffixClass_eq_one_iff_zeckTrailingZeros hn).mp hd
  let m := zeckTrailingZeros n / 2
  have hm_eq : 2 * m + 1 = zeckTrailingZeros n := by omega
  have hiter_m : (tau0^[2 * m + 1]) k = n := by rwa [hm_eq]
  refine ⟨(m, k), ⟨hk, hkd0, hiter_m⟩, ?_⟩
  rintro ⟨m', k'⟩ ⟨hk', hk'd0, hiter'⟩; dsimp only at hk' hk'd0 hiter'
  have ht_lhs := zeckTrailingZeros_iterate_tau0 hk' (2 * m' + 1)
  rw [hiter', (zeckSuffixClass_eq_zero_iff_zeckTrailingZeros hk').mp hk'd0, zero_add] at ht_lhs
  have hm' : m' = m := by omega
  subst hm'
  have hk_eq : k' = k :=
    (Nat.fibSuccShift_injective.iterate (2 * m + 1)) (hiter'.trans hiter_m.symm)
  subst hk_eq; rfl

/-- Every `1 ≤ n` with `zeckSuffixClass n = 2` is uniquely represented as `(tau0^[2 * m]) k`
with `1 ≤ m`, `1 ≤ k`, and `zeckSuffixClass k = 0`. -/
theorem existsUnique_iterate_tau0_of_zeckSuffixClass_eq_two {n : ℕ} (hn : 1 ≤ n)
    (hd : zeckSuffixClass n = 2) :
    ∃! p : ℕ × ℕ, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ zeckSuffixClass p.2 = 0 ∧ (tau0^[2 * p.1]) p.2 = n := by
  rcases exists_iterate_tau0_decomposition hn with ⟨k, hk, hkd0, hiter⟩
  rcases (zeckSuffixClass_eq_two_iff_zeckTrailingZeros hn).mp hd with ⟨ht_ne, ht_mod⟩
  let m := zeckTrailingZeros n / 2
  have hm_eq : 2 * m = zeckTrailingZeros n := by omega
  have hiter_m : (tau0^[2 * m]) k = n := by rwa [hm_eq]
  refine ⟨(m, k), ⟨by omega, hk, hkd0, hiter_m⟩, ?_⟩
  rintro ⟨m', k'⟩ ⟨_, hk', hk'd0, hiter'⟩; dsimp only at hk' hk'd0 hiter'
  have ht_lhs := zeckTrailingZeros_iterate_tau0 hk' (2 * m')
  rw [hiter', (zeckSuffixClass_eq_zero_iff_zeckTrailingZeros hk').mp hk'd0, zero_add] at ht_lhs
  have hm' : m' = m := by omega
  subst hm'
  have hk_eq : k' = k := (Nat.fibSuccShift_injective.iterate (2 * m)) (hiter'.trans hiter_m.symm)
  subst hk_eq; rfl

/-- Canonical equivalence `(m, k) ↦ (tau0^[2 * m + 1]) k` onto `{n : ℕ // 1 ≤ n ∧ d(n) = 1}`. -/
noncomputable def equivZeckSuffixClassOne :
    (ℕ × {k : ℕ // 1 ≤ k ∧ zeckSuffixClass k = 0}) ≃
      {n : ℕ // 1 ≤ n ∧ zeckSuffixClass n = 1} :=
  Equiv.ofBijective
    (fun p ↦ ⟨(tau0^[2 * p.1 + 1]) p.2.1, one_le_iterate_tau0 p.2.2.1 (2 * p.1 + 1),
      zeckSuffixClass_iterate_tau0_odd p.2.2.1 p.2.2.2⟩)
    ⟨fun ⟨m₁, ⟨k₁, hk₁, hd₁⟩⟩ ⟨m₂, ⟨k₂, hk₂, hd₂⟩⟩ heq ↦ by
      have hp := (existsUnique_iterate_tau0_of_zeckSuffixClass_eq_one
        (one_le_iterate_tau0 hk₁ (2 * m₁ + 1)) (zeckSuffixClass_iterate_tau0_odd hk₁ hd₁)).unique
        (y₁ := (m₁, k₁)) (y₂ := (m₂, k₂)) ⟨hk₁, hd₁, rfl⟩ ⟨hk₂, hd₂, (Subtype.ext_iff.mp heq).symm⟩
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; rfl,
     fun ⟨n, hn, hd⟩ ↦ by
      rcases (existsUnique_iterate_tau0_of_zeckSuffixClass_eq_one hn hd).exists with
        ⟨⟨m, k⟩, hk, hkd, hiter⟩
      exact ⟨(m, ⟨k, hk, hkd⟩), Subtype.ext hiter⟩⟩

@[simp] theorem equivZeckSuffixClassOne_apply (p : ℕ × {k : ℕ // 1 ≤ k ∧ zeckSuffixClass k = 0}) :
    (equivZeckSuffixClassOne p).1 = (tau0^[2 * p.1 + 1]) p.2.1 := by rfl

/-- Canonical equivalence `(m, k) ↦ (tau0^[2 * (m + 1)]) k` onto `{n : ℕ // 1 ≤ n ∧ d(n) = 2}`. -/
noncomputable def equivZeckSuffixClassTwo :
    (ℕ × {k : ℕ // 1 ≤ k ∧ zeckSuffixClass k = 0}) ≃
      {n : ℕ // 1 ≤ n ∧ zeckSuffixClass n = 2} :=
  Equiv.ofBijective
    (fun p ↦ ⟨(tau0^[2 * (p.1 + 1)]) p.2.1, one_le_iterate_tau0 p.2.2.1 (2 * (p.1 + 1)),
      zeckSuffixClass_iterate_tau0_even (Nat.le_add_left 1 p.1) p.2.2.1 p.2.2.2⟩)
    ⟨fun ⟨m₁, ⟨k₁, hk₁, hd₁⟩⟩ ⟨m₂, ⟨k₂, hk₂, hd₂⟩⟩ heq ↦ by
      have hp := (existsUnique_iterate_tau0_of_zeckSuffixClass_eq_two
        (one_le_iterate_tau0 hk₁ (2 * (m₁ + 1)))
        (zeckSuffixClass_iterate_tau0_even (Nat.le_add_left 1 m₁) hk₁ hd₁)).unique
        (y₁ := (m₁ + 1, k₁)) (y₂ := (m₂ + 1, k₂)) ⟨Nat.le_add_left 1 m₁, hk₁, hd₁, rfl⟩
        ⟨Nat.le_add_left 1 m₂, hk₂, hd₂, (Subtype.ext_iff.mp heq).symm⟩
      rcases Prod.mk.inj hp with ⟨hm, rfl⟩
      have hm' : m₁ = m₂ := by omega
      subst hm'; rfl,
     fun ⟨n, hn, hd⟩ ↦ by
      rcases (existsUnique_iterate_tau0_of_zeckSuffixClass_eq_two hn hd).exists with
        ⟨⟨m, k⟩, hm, hk, hkd, hiter⟩
      dsimp only at hm hk hkd hiter
      exact ⟨(m - 1, ⟨k, hk, hkd⟩), Subtype.ext (by dsimp only; rwa [Nat.sub_add_cancel hm])⟩⟩

@[simp] theorem equivZeckSuffixClassTwo_apply (p : ℕ × {k : ℕ // 1 ≤ k ∧ zeckSuffixClass k = 0}) :
    (equivZeckSuffixClassTwo p).1 = (tau0^[2 * (p.1 + 1)]) p.2.1 := by rfl

/-- Image identity `{tau0 n | 1 ≤ n} = {n | 1 ≤ n ∧ (zeckSuffixClass n = 1 ∨ 2)}`. -/
theorem tau0_image_pos :
    tau0 '' {n : ℕ | 1 ≤ n} =
      {n : ℕ | 1 ≤ n ∧ (zeckSuffixClass n = 1 ∨ zeckSuffixClass n = 2)} := by
  ext m; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
  · rintro ⟨n, hn, rfl⟩
    have hpos := tau0_pos hn; have hlt := zeckSuffixClass_lt_three (tau0 n)
    have hne0 : zeckSuffixClass (tau0 n) ≠ 0 := fun h0 ↦ by
      have h1 := (zeckSuffixClass_eq_zero_iff_lastZeckBit hpos).mp h0
      exact (Nat.mem_range_fibSuccShift_iff.mp ⟨n, rfl⟩) (lastZeckBit_eq_one_iff.mp h1)
    exact ⟨hpos, by omega⟩
  · rintro ⟨hm, hd⟩
    have hnot2 : 2 ∉ m.zeckendorf := fun h2 ↦ by
      have h0 := (zeckSuffixClass_eq_zero_iff_lastZeckBit hm).mpr (lastZeckBit_eq_one_iff.mpr h2)
      omega
    obtain ⟨n, rfl⟩ := Nat.mem_range_fibSuccShift_iff.mpr hnot2
    have hn : 1 ≤ n := by
      by_contra hn0; have hn' : n = 0 := by omega
      subst hn'; simp at hm
    exact ⟨n, hn, rfl⟩

/-- Image identity
`{tau1 n | 1 ≤ n ∧ (zeckSuffixClass n = 1 ∨ 2)} = {n | 2 ≤ n ∧ zeckSuffixClass n = 0}`. -/
theorem tau1_image_one_or_two :
    tau1 '' {n : ℕ | 1 ≤ n ∧ (zeckSuffixClass n = 1 ∨ zeckSuffixClass n = 2)} =
      {n : ℕ | 2 ≤ n ∧ zeckSuffixClass n = 0} := by
  ext m; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
  · rintro ⟨n, ⟨hn, hd⟩, rfl⟩
    have ht_n : 1 ≤ zeckTrailingZeros n := by
      rcases hd with hd1 | hd2
      · have := (zeckSuffixClass_eq_one_iff_zeckTrailingZeros hn).mp hd1; omega
      · have := (zeckSuffixClass_eq_two_iff_zeckTrailingZeros hn).mp hd2; omega
    have ht_tau0 : 2 ≤ zeckTrailingZeros (tau0 n) := by rw [zeckTrailingZeros_tau0 hn]; omega
    exact ⟨by have := two_le_tau0 hn; rw [tau1_eq_tau0_add_one]; omega,
      zeckSuffixClass_succ_of_two_le_zeckTrailingZeros ht_tau0⟩
  · rintro ⟨hm2, hd0⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have htk0 : zeckTrailingZeros k ≠ 0 := fun h0 ↦ by
      have := zeckSuffixClass_succ_of_eq_zero hk1
        ((zeckSuffixClass_eq_zero_iff_zeckTrailingZeros hk1).mpr h0); omega
    have htk1 : zeckTrailingZeros k ≠ 1 :=
      mt (zeckSuffixClass_succ_eq_two_iff_zeckTrailingZeros_eq_one hk1).mpr (by omega)
    rcases exists_iterate_tau0_decomposition hk1 with ⟨n₀, hn₀, _, hiter⟩
    obtain ⟨r, hr⟩ : ∃ r, zeckTrailingZeros k = r + 2 := ⟨zeckTrailingZeros k - 2, by omega⟩
    rw [hr, show r + 2 = (r + 1) + 1 from rfl, Function.iterate_succ_apply'] at hiter
    have hmem : (tau0^[r + 1]) n₀ ∈ tau0 '' {x : ℕ | 1 ≤ x} :=
      ⟨(tau0^[r]) n₀, one_le_iterate_tau0 hn₀ r, Function.iterate_succ_apply' tau0 r n₀ ▸ rfl⟩
    rw [tau0_image_pos] at hmem
    exact ⟨(tau0^[r + 1]) n₀, hmem, by rw [tau1_eq_tau0_add_one, hiter]⟩

/-- Image identity `{tau1 n | 1 ≤ n ∧ zeckSuffixClass n = 0} = {n | 1 ≤ n ∧ zeckSuffixClass n = 2}`.
-/
theorem tau1_image_zero :
    tau1 '' {n : ℕ | 1 ≤ n ∧ zeckSuffixClass n = 0} =
      {n : ℕ | 1 ≤ n ∧ zeckSuffixClass n = 2} := by
  ext m; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
  · rintro ⟨n, ⟨hn, hd0⟩, rfl⟩
    have ht_n := (zeckSuffixClass_eq_zero_iff_zeckTrailingZeros hn).mp hd0
    have ht_tau : zeckTrailingZeros (tau0 n) = 1 := by rw [zeckTrailingZeros_tau0 hn, ht_n]
    have hd2 := (zeckSuffixClass_succ_eq_two_iff_zeckTrailingZeros_eq_one (tau0_pos hn)).mpr ht_tau
    rw [tau1_eq_tau0_add_one]; exact ⟨by omega, hd2⟩
  · rintro ⟨hm1, hd2⟩
    rcases eq_or_lt_of_le hm1 with rfl | hm2; · simp at hd2
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have htk1 := (zeckSuffixClass_succ_eq_two_iff_zeckTrailingZeros_eq_one hk1).mp hd2
    rcases exists_iterate_tau0_decomposition hk1 with ⟨n, hn, hdn0, hiter⟩
    rw [htk1, Function.iterate_one] at hiter
    exact ⟨n, ⟨hn, hdn0⟩, by rw [tau1_eq_tau0_add_one, hiter]⟩

/-- Predecessor characterization of `{n | 1 ≤ n ∧ zeckSuffixClass n = 2}` as the image of
`{m | 1 ≤ m ∧ zeckSuffixClass m = 0}` under `m ↦ tau0 m + 1`. -/
theorem tau0_of_zeckSuffixClass_zero_succ :
    {n : ℕ | 1 ≤ n ∧ zeckSuffixClass n = 2} =
      (fun m ↦ tau0 m + 1) '' {m : ℕ | 1 ≤ m ∧ zeckSuffixClass m = 0} :=
  tau1_image_zero.symm

private theorem tau1_image_pos_eq :
    tau1 '' {n : ℕ | 1 ≤ n} =
      {n : ℕ | 1 ≤ n ∧ zeckSuffixClass n = 2} ∪ {n : ℕ | 2 ≤ n ∧ zeckSuffixClass n = 0} := by
  have hsplit : {n : ℕ | 1 ≤ n} = {n : ℕ | 1 ≤ n ∧ zeckSuffixClass n = 0} ∪
      {n : ℕ | 1 ≤ n ∧ (zeckSuffixClass n = 1 ∨ zeckSuffixClass n = 2)} := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_union]; have := zeckSuffixClass_lt_three n; omega
  rw [hsplit, Set.image_union, tau1_image_zero, tau1_image_one_or_two]

/-- Union identity `(tau0 '' {n | 1 ≤ n}) ∪ (tau1 '' {n | 1 ≤ n}) = {n | 2 ≤ n}`. -/
theorem tau0_union_tau1_image_pos :
    tau0 '' {n : ℕ | 1 ≤ n} ∪ tau1 '' {n : ℕ | 1 ≤ n} = {n : ℕ | 2 ≤ n} := by
  rw [tau0_image_pos, tau1_image_pos_eq]; ext m; simp only [Set.mem_union, Set.mem_ofPred_eq]
  refine ⟨?_, fun hm2 ↦ ?_⟩
  · rintro (⟨hm1, hd12⟩ | ⟨hm1, hd2⟩ | ⟨hm2, _⟩)
    · rcases eq_or_lt_of_le hm1 with rfl | hm2 <;> [simp at hd12; exact hm2]
    · rcases eq_or_lt_of_le hm1 with rfl | hm2 <;> [simp at hd2; exact hm2]
    · exact hm2
  · have := zeckSuffixClass_lt_three m
    by_cases hd0 : zeckSuffixClass m = 0 <;>
      [exact Or.inr (Or.inr ⟨hm2, hd0⟩); exact Or.inl ⟨by omega, by omega⟩]

/-- Intersection identity
`(tau0 '' {n | 1 ≤ n}) ∩ (tau1 '' {n | 1 ≤ n}) = {n | 1 ≤ n ∧ zeckSuffixClass n = 2}`. -/
theorem tau0_inter_tau1_image_pos :
    tau0 '' {n : ℕ | 1 ≤ n} ∩ tau1 '' {n : ℕ | 1 ≤ n} =
      {n : ℕ | 1 ≤ n ∧ zeckSuffixClass n = 2} := by
  rw [tau0_image_pos, tau1_image_pos_eq]
  ext m; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]; omega

private theorem scaled_set_eq_tau0 :
    {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = beta * delta n} = delta '' (tau0 '' {n : ℕ | 1 ≤ n}) := by
  ext x; simp [delta_tau0, eq_comm]
private theorem scaled_set_eq_tau1 :
    {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = beta * delta n + beta ^ 2 / √5} =
      delta '' (tau1 '' {n : ℕ | 1 ≤ n}) := by ext x; simp [delta_tau1, eq_comm]
/-- Scaled union identity `{β δ(n) | 1 ≤ n} ∪ {β δ(n) + β² / √5 | 1 ≤ n} = {δ(n) | 2 ≤ n}`. -/
theorem scaled_union_eq_two_le_delta :
    ({x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = beta * delta n} ∪
      {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = beta * delta n + beta ^ 2 / √5}) =
      {x : ℝ | ∃ n : ℕ, 2 ≤ n ∧ x = delta n} := by
  rw [scaled_set_eq_tau0, scaled_set_eq_tau1, ← Set.image_union, tau0_union_tau1_image_pos]
  ext x; simp [eq_comm]
/-- Scaled intersection identity
`{β δ(n) | 1 ≤ n} ∩ {β δ(n) + β² / √5 | 1 ≤ n} = {δ(n) | 1 ≤ n ∧ zeckSuffixClass n = 2}`. -/
theorem scaled_inter_eq_zeckSuffixClass_two_delta :
    ({x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = beta * delta n} ∩
      {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = beta * delta n + beta ^ 2 / √5}) =
      {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ zeckSuffixClass n = 2 ∧ x = delta n} := by
  rw [scaled_set_eq_tau0, scaled_set_eq_tau1, ← Set.image_inter delta_injective,
    tau0_inter_tau1_image_pos]; ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨n, ⟨hn, hd⟩, hx⟩ ↦ ⟨n, hn, hd, hx.symm⟩, fun ⟨n, hn, hd, hx⟩ ↦ ⟨n, ⟨hn, hd⟩, hx.symm⟩⟩
/-- `delta 1` does not belong to `{β δ(n) | 1 ≤ n} ∪ {β δ(n) + β² / √5 | 1 ≤ n}`. -/
theorem delta_one_not_mem_scaled_union :
    delta 1 ∉ ({x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = beta * delta n} ∪
      {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = beta * delta n + beta ^ 2 / √5}) := by
  rw [scaled_union_eq_two_le_delta]; rintro ⟨n, _, h1n⟩; have := delta_injective h1n; omega
/-- The union `{β δ(n) | 1 ≤ n} ∪ {β δ(n) + β² / √5 | 1 ≤ n}` is strictly smaller than
`{δ(n) | 1 ≤ n}` (witnessed at `n = 1`). -/
theorem scaled_union_ne_all_pos_delta :
    ({x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = beta * delta n} ∪
      {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = beta * delta n + beta ^ 2 / √5}) ≠
      {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = delta n} := fun heq ↦
  delta_one_not_mem_scaled_union (heq.symm ▸ ⟨1, le_rfl, rfl⟩)
end Papers.arxiv_2106_05672
