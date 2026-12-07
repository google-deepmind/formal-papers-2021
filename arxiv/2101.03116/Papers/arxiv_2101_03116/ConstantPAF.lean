module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias Kotsireas, Christoph Koutschan,
   "Legendre pairs of lengths $\ell \equiv 0$ (mod $3$)", arXiv:2101.03116v3,
   https://arxiv.org/abs/2101.03116, DOI: https://doi.org/10.1002/jcd.21806. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LegendrePair.FinSeq
public import PaperLib.Combinatorics.LegendrePair.FinSpectral
public import PaperLib.Combinatorics.LegendrePair.FinCompression
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compression and Constant-PAF Sequences

Formalizes Section 3 (`main.tex`, lines 365–430) of Kotsireas and Koutschan,
*Legendre pairs of lengths $\ell \equiv 0 \pmod{3}$* (`arXiv:2101.03116v3`), under standard
Lean axioms:

* **Wiener–Khinchin evaluation** (`psd_eq_powerSumTwo_sub_of_isConstPAF`,
  `psd_mul_eq_of_isConstPAF_compressOfEq`): expanding `psd` via the DFT of `paf`, isolating
  lag `0`, and summing non-principal roots of unity yields `psd 𝒜 s = powerSumTwo 𝒜 - c`.
* **Proposition 1** (`proposition_integer_psd`, `paf_compressOfEq_one_add_eq`,
  ``): integer decimated PSD evaluations
  `p₂(𝒜) - PAF(𝒜, 1)` and `p₂(ℬ) - PAF(ℬ, 1)` summing to `2 * ℓ + 2`.
* **Fast `List ℤ` evaluators & length-`15` witnesses** (`listCompressInt`, `listPafInt`,
  `listPowerSumTwoInt`, `listIsConstPAFBool`, `psd_mul_eq_of_listIsConstPAFBool`,
  `isLegendrePair_example15`, `roles_n_m_not_interchangeable_15`,
  `example15DiffSet_proposition_integer_psd`).
-/

public section

namespace Papers.arxiv_2101_03116

open PeriodicSeq

/-! ### Wiener–Khinchin Evaluation of Constant-PAF Sequences -/

/-- If an integer sequence `𝒜 : Fin n → ℤ` of positive length `0 < n` has constant off-zero
periodic autocorrelation `c`, then at every frequency `s` not divisible by `n` its power
spectral density equals the integer `powerSumTwo 𝒜 - c`. -/
theorem psd_eq_powerSumTwo_sub_of_isConstPAF {n : ℕ} (hn : 0 < n) {𝒜 : Fin n → ℤ} {c : ℤ}
    (hc : IsConstPAF 𝒜 c) {s : ℕ} (hs : ¬ n ∣ s) :
    psd 𝒜 s = ((powerSumTwo 𝒜 - c : ℤ) : ℝ) := by
  apply Complex.ofReal_injective
  rw [psd_eq_sum_paf_mul_primitiveRoot]
  let r₀ : Fin n := ⟨0, hn⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
  have herase : (Finset.univ : Finset (Fin n)).erase r₀ =
      (Finset.univ : Finset (Fin n)).filter (fun r ↦ r.val ≠ 0) := by
    ext r; simp [r₀, Fin.ext_iff]
  rw [herase]
  have hr₀ : (((algebraMap ℤ ℝ (paf 𝒜 r₀.val) : ℝ) : ℂ) * primitiveRoot n ^ (s * r₀.val)) =
      ((powerSumTwo 𝒜 : ℤ) : ℂ) := by simp [r₀, paf_zero]
  have hrest :
      ∑ r ∈ (Finset.univ : Finset (Fin n)).filter (fun r ↦ r.val ≠ 0),
        ((algebraMap ℤ ℝ (paf 𝒜 r.val) : ℝ) : ℂ) * primitiveRoot n ^ (s * r.val) =
      (c : ℂ) * ∑ r ∈ (Finset.univ : Finset (Fin n)).filter (fun r ↦ r.val ≠ 0),
        primitiveRoot n ^ (s * r.val) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [isConstPAF_iff.mp hc r.val (Nat.pos_of_ne_zero (Finset.mem_filter.mp hr).2) r.isLt]
    simp
  rw [hr₀, hrest, sum_filter_ne_zero_primitiveRoot_pow hn hs]
  push_cast; ring

/-- Constant-PAF Wiener–Khinchin evaluation on the fundamental frequency range `1 ≤ s < n`. -/
theorem psd_eq_powerSumTwo_sub_of_isConstPAF_of_lt {n : ℕ} {𝒜 : Fin n → ℤ} {c : ℤ}
    (hc : IsConstPAF 𝒜 c) {s : ℕ} (hs₁ : 1 ≤ s) (hs₂ : s < n) :
    psd 𝒜 s = ((powerSumTwo 𝒜 - c : ℤ) : ℝ) :=
  psd_eq_powerSumTwo_sub_of_isConstPAF (by omega) hc (Nat.not_dvd_of_pos_of_lt hs₁ hs₂)

/-- If the `m`-compression `compress a` of `a : Fin (n * m) → ℤ` has constant off-zero PAF `c`,
then `psd a (m * s) = powerSumTwo (compress a) - c` whenever `¬ n ∣ s`. -/
theorem psd_mul_eq_of_isConstPAF_compress {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a : Fin (n * m) → ℤ) {c : ℤ} (hc : IsConstPAF (compress a) c) {s : ℕ} (hs : ¬ n ∣ s) :
    psd a (m * s) = ((powerSumTwo (compress a) - c : ℤ) : ℝ) := by
  rw [psd_mul_eq_psd_compress hn hm, psd_eq_powerSumTwo_sub_of_isConstPAF hn hc hs]

/-- If the `m`-compression `compressOfEq n m hℓ a` of `a : Fin ℓ → ℤ` along `ℓ = n * m` has
constant off-zero PAF `c`, then `psd a (m * s) = powerSumTwo (compressOfEq n m hℓ a) - c`
whenever `¬ n ∣ s`. -/
theorem psd_mul_eq_of_isConstPAF_compressOfEq {ℓ n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hℓ : ℓ = n * m) (a : Fin ℓ → ℤ) {c : ℤ}
    (hc : IsConstPAF (compressOfEq n m hℓ a) c) {s : ℕ} (hs : ¬ n ∣ s) :
    psd a (m * s) = ((powerSumTwo (compressOfEq n m hℓ a) - c : ℤ) : ℝ) := by
  rw [psd_mul_eq_psd_compressOfEq hn hm hℓ, psd_eq_powerSumTwo_sub_of_isConstPAF hn hc hs]

/-! ### Integer Decimated PSD Values of Compressed Legendre Pairs -/

/-- For a Legendre pair `(a, b)` of composite length `ℓ = n * m` with `1 < n`, the lag-`1`
autocorrelations of its `m`-compressed sequences sum to `(-2) * m`. -/
theorem paf_compressOfEq_one_add_eq {ℓ n m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = n * m) (hn : 1 < n) :
    paf (compressOfEq n m hℓ a) 1 + paf (compressOfEq n m hℓ b) 1 = (-2 : ℤ) * (m : ℤ) :=
  h.paf_compressOfEq_add_eq_of_lt hℓ (le_refl 1) hn

/-- For a Legendre pair `(a, b)` of composite length `ℓ = n * m`, constancy of the compressed
periodic autocorrelation on `1 ≤ r ≤ (n - 1) / 2` is equivalent to `IsConstPAF` on the full
off-zero range `1 ≤ r < n`. -/
theorem isConstPAF_compressOfEq_iff_le_half {ℓ n m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = n * m) :
    IsConstPAF (compressOfEq n m hℓ a) (paf (compressOfEq n m hℓ a) 1) ↔
      ∀ r, 1 ≤ r → r ≤ (n - 1) / 2 →
        paf (compressOfEq n m hℓ a) r = paf (compressOfEq n m hℓ a) 1 :=
  isConstPAF_iff_odd_le_half (h.odd_left_of_mul hℓ) _ _

/-- In any compressed Legendre pair, constant off-zero PAF `c` of the first compressed sequence
automatically forces constant off-zero PAF `(-2) * m - c` of the second compressed sequence. -/
theorem isConstPAF_compressOfEq_right_of_left {ℓ n m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = n * m) {c : ℤ}
    (hc : IsConstPAF (compressOfEq n m hℓ a) c) :
    IsConstPAF (compressOfEq n m hℓ b) ((-2 : ℤ) * (m : ℤ) - c) := by
  rw [isConstPAF_iff] at hc ⊢; intro r hr₁ hr₂
  linarith [h.paf_compressOfEq_add_eq_of_lt hℓ hr₁ hr₂, hc r hr₁ hr₂]

/-- If the `m`-compression `(𝒜, ℬ)` of a Legendre pair `(a, b)` of composite length `ℓ = n * m`
consists of two constant-PAF sequences of length `n` on `1 ≤ r ≤ (n - 1) / 2`, then at every
decimated frequency `m * s` with `1 ≤ s ≤ (n - 1) / 2` the PSD values of `a` and `b` are
integers given explicitly by `powerSumTwo 𝒜 - paf 𝒜 1` and `powerSumTwo ℬ - paf ℬ 1`, and
satisfy `psd a (m * s) + psd b (m * s) = 2 * ℓ + 2`. -/
theorem proposition_integer_psd {ℓ n m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = n * m)
    (hA : ∀ r, 1 ≤ r → r ≤ (n - 1) / 2 →
      paf (compressOfEq n m hℓ a) r = paf (compressOfEq n m hℓ a) 1)
    (hB : ∀ r, 1 ≤ r → r ≤ (n - 1) / 2 →
      paf (compressOfEq n m hℓ b) r = paf (compressOfEq n m hℓ b) 1)
    {s : ℕ} (hs₁ : 1 ≤ s) (hs₂ : s ≤ (n - 1) / 2) :
    psd a (m * s) =
        ((powerSumTwo (compressOfEq n m hℓ a) - paf (compressOfEq n m hℓ a) 1 : ℤ) : ℝ) ∧
      psd b (m * s) =
        ((powerSumTwo (compressOfEq n m hℓ b) - paf (compressOfEq n m hℓ b) 1 : ℤ) : ℝ) ∧
      psd a (m * s) + psd b (m * s) = 2 * (ℓ : ℝ) + 2 ∧
      (∃ zA : ℤ, psd a (m * s) = (zA : ℝ)) ∧
      (∃ zB : ℤ, psd b (m * s) = (zB : ℝ)) := by
  have hn : 0 < n := h.pos_left_of_mul hℓ
  have hm : 0 < m := h.pos_right_of_mul hℓ
  have hn_odd : Odd n := h.odd_left_of_mul hℓ
  have hcA := (isConstPAF_iff_odd_le_half hn_odd _ _).mpr hA
  have hcB := (isConstPAF_iff_odd_le_half hn_odd _ _).mpr hB
  have hs_ndvd : ¬ n ∣ s := Nat.not_dvd_of_pos_of_lt hs₁ (by omega)
  have hpsdA := psd_mul_eq_of_isConstPAF_compressOfEq hn hm hℓ a hcA hs_ndvd
  have hpsdB := psd_mul_eq_of_isConstPAF_compressOfEq hn hm hℓ b hcB hs_ndvd
  have hms_ndvd : ¬ ℓ ∣ m * s := fun hdvd ↦
    hs_ndvd ((Nat.mul_dvd_mul_iff_left hm).mp (by rwa [hℓ, mul_comm n m] at hdvd))
  exact ⟨hpsdA, hpsdB, h.psd_add_psd_eq_of_not_dvd hms_ndvd, ⟨_, hpsdA⟩, ⟨_, hpsdB⟩⟩

/-- Under the constant-PAF compression hypotheses with `1 < n`, the integer PSD expressions of
the compressed sequences sum to `2 * ℓ + 2`, and their second power sums satisfy
`powerSumTwo 𝒜 + powerSumTwo ℬ = 2 * ℓ + 2 - 2 * m`. -/
theorem powerSumTwo_compressOfEq_add_eq {ℓ n m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = n * m) (hn : 1 < n)
    (hA : ∀ r, 1 ≤ r → r ≤ (n - 1) / 2 →
      paf (compressOfEq n m hℓ a) r = paf (compressOfEq n m hℓ a) 1)
    (hB : ∀ r, 1 ≤ r → r ≤ (n - 1) / 2 →
      paf (compressOfEq n m hℓ b) r = paf (compressOfEq n m hℓ b) 1) :
    (powerSumTwo (compressOfEq n m hℓ a) - paf (compressOfEq n m hℓ a) 1) +
        (powerSumTwo (compressOfEq n m hℓ b) - paf (compressOfEq n m hℓ b) 1) =
        2 * (ℓ : ℤ) + 2 ∧
      powerSumTwo (compressOfEq n m hℓ a) + powerSumTwo (compressOfEq n m hℓ b) =
        2 * (ℓ : ℤ) + 2 - 2 * (m : ℤ) := by
  rcases h.odd_left_of_mul hℓ with ⟨k, hk⟩
  obtain ⟨hpsdA, hpsdB, hsum, -⟩ := proposition_integer_psd h hℓ hA hB (le_refl 1) (by omega)
  rw [hpsdA, hpsdB] at hsum
  have hint : (powerSumTwo (compressOfEq n m hℓ a) - paf (compressOfEq n m hℓ a) 1) +
      (powerSumTwo (compressOfEq n m hℓ b) - paf (compressOfEq n m hℓ b) 1) =
      2 * (ℓ : ℤ) + 2 := by exact_mod_cast hsum
  have hpaf := paf_compressOfEq_one_add_eq h hℓ hn
  exact ⟨hint, by linarith⟩

/-! ### Fast `List ℤ` Compression and Constant-PAF Bridge API -/

/-- Kernel-reducible `m`-compression of an integer list `xs` into a length-`n` integer list,
computing `∑_{i=0}^{m-1} xs[n * i + j]` for each `0 ≤ j < n`. -/
@[expose] def listCompressInt (n m : ℕ) (xs : List ℤ) : List ℤ :=
  (List.range n).map fun j ↦ ((List.range m).map fun i ↦ xs.getD (n * i + j) 0).sum

theorem listCompressInt_def (n m : ℕ) (xs : List ℤ) :
    listCompressInt n m xs =
      (List.range n).map fun j ↦ ((List.range m).map fun i ↦ xs.getD (n * i + j) 0).sum := rfl

@[simp] theorem length_listCompressInt (n m : ℕ) (xs : List ℤ) :
    (listCompressInt n m xs).length = n := by simp [listCompressInt]

/-- Kernel-reducible periodic autocorrelation of an integer list `xs` at lag `s`. -/
@[expose] def listPafInt (xs : List ℤ) (s : ℕ) : ℤ :=
  let L := xs.length
  ((List.range L).map fun i ↦ xs.getD i 0 * xs.getD ((i + s) % L) 0).sum

theorem listPafInt_def (xs : List ℤ) (s : ℕ) :
    listPafInt xs s =
      ((List.range xs.length).map fun i ↦
        xs.getD i 0 * xs.getD ((i + s) % xs.length) 0).sum := rfl

/-- Kernel-reducible second power sum `∑ x ∈ xs, x ^ 2` of an integer list `xs`. -/
@[expose] def listPowerSumTwoInt (xs : List ℤ) : ℤ :=
  (xs.map fun x ↦ x ^ 2).sum

theorem listPowerSumTwoInt_def (xs : List ℤ) :
    listPowerSumTwoInt xs = (xs.map fun x ↦ x ^ 2).sum := rfl

/-- Kernel-reducible boolean test checking whether `listPafInt xs r = listPafInt xs 1` for all
`1 ≤ r ≤ (xs.length - 1) / 2`. -/
@[expose] def listIsConstPAFBool (xs : List ℤ) : Bool :=
  let c := listPafInt xs 1
  (List.range' 1 ((xs.length - 1) / 2)).all fun r ↦ listPafInt xs r == c

theorem listIsConstPAFBool_def (xs : List ℤ) :
    listIsConstPAFBool xs =
      (List.range' 1 ((xs.length - 1) / 2)).all fun r ↦ listPafInt xs r == listPafInt xs 1 :=
  rfl

private lemma getD_ofFn_eq {n : ℕ} (f : Fin n → ℤ) {i : ℕ} (hi : i < n) :
    (List.ofFn f).getD i 0 = f ⟨i, hi⟩ := by simp [List.getD_eq_getElem?_getD, hi]

private lemma sum_range_map_eq_sum_fin {n : ℕ} (g : ℕ → ℤ) :
    ((List.range n).map g).sum = ∑ i : Fin n, g i.val := by
  rw [← Fin.sum_ofFn, List.ofFn_eq_map]
  have hrange : List.range n = (List.finRange n).map Fin.val := by simp
  rw [hrange, List.map_map]; rfl

/-- Converting `compressOfEq n m hℓ a` to a list agrees with
`listCompressInt n m (List.ofFn a)`. -/
@[simp] theorem ofFn_compressOfEq {ℓ n m : ℕ} (hℓ : ℓ = n * m) (a : Fin ℓ → ℤ) :
    List.ofFn (compressOfEq n m hℓ a) = listCompressInt n m (List.ofFn a) := by
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
  simp only [List.length_ofFn] at hj₁
  simp only [List.getElem_ofFn, listCompressInt, List.getElem_map, List.getElem_range]
  rw [compressOfEq_apply, sum_range_map_eq_sum_fin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlt : n * i.val + j < ℓ := hℓ ▸
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj₁ (n * i.val))
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left n i.isLt)
  exact (getD_ofFn_eq a hlt).symm

/-- Converting `compress a` to a list agrees with `listCompressInt n m (List.ofFn a)`. -/
@[simp] theorem ofFn_compress {n m : ℕ} (a : Fin (n * m) → ℤ) :
    List.ofFn (compress a) = listCompressInt n m (List.ofFn a) :=
  ofFn_compressOfEq rfl a

/-- Explicit list-witness bridge for `compressOfEq`: if `List.ofFn a = xs` and `ℓ = n * m`,
then `List.ofFn (compressOfEq n m hℓ a) = listCompressInt n m xs`. -/
theorem ofFn_compressOfEq_eq_listCompressInt {ℓ n m : ℕ} (hℓ : ℓ = n * m)
    (a : Fin ℓ → ℤ) {xs : List ℤ} (hxs : List.ofFn a = xs) :
    List.ofFn (compressOfEq n m hℓ a) = listCompressInt n m xs := by
  rw [ofFn_compressOfEq hℓ a, hxs]

/-- Evaluating `listPafInt` on `List.ofFn 𝒜` agrees with `PeriodicSeq.paf 𝒜`. -/
@[simp] theorem listPafInt_ofFn {n : ℕ} (𝒜 : Fin n → ℤ) (s : ℕ) :
    listPafInt (List.ofFn 𝒜) s = paf 𝒜 s := by
  rw [listPafInt_def, List.length_ofFn, sum_range_map_eq_sum_fin, paf_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [getD_ofFn_eq 𝒜 i.isLt, getD_ofFn_eq 𝒜 (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))]

/-- Explicit list-witness bridge for `PeriodicSeq.paf`. -/
theorem paf_eq_listPafInt_of_ofFn {n : ℕ} {𝒜 : Fin n → ℤ} {ys : List ℤ}
    (hys : List.ofFn 𝒜 = ys) (s : ℕ) :
    paf 𝒜 s = listPafInt ys s := by rw [← hys, listPafInt_ofFn]

/-- Evaluating `listPowerSumTwoInt` on `List.ofFn 𝒜` agrees with `PeriodicSeq.powerSumTwo 𝒜`. -/
@[simp] theorem listPowerSumTwoInt_ofFn {n : ℕ} (𝒜 : Fin n → ℤ) :
    listPowerSumTwoInt (List.ofFn 𝒜) = powerSumTwo 𝒜 := by
  rw [listPowerSumTwoInt_def, List.map_ofFn, powerSumTwo_def, ← Fin.sum_ofFn]; rfl

/-- Explicit list-witness bridge for `PeriodicSeq.powerSumTwo`. -/
theorem powerSumTwo_eq_listPowerSumTwoInt_of_ofFn {n : ℕ} {𝒜 : Fin n → ℤ} {ys : List ℤ}
    (hys : List.ofFn 𝒜 = ys) :
    powerSumTwo 𝒜 = listPowerSumTwoInt ys := by rw [← hys, listPowerSumTwoInt_ofFn]

/-- Soundness of `listIsConstPAFBool`: if `List.ofFn 𝒜 = ys` and `listIsConstPAFBool ys = true`,
then `paf 𝒜 r = paf 𝒜 1` for all `1 ≤ r ≤ (n - 1) / 2`. -/
theorem paf_eq_one_of_listIsConstPAFBool {n : ℕ} {𝒜 : Fin n → ℤ} {ys : List ℤ}
    (hys : List.ofFn 𝒜 = ys) (hconst : listIsConstPAFBool ys = true) :
    ∀ r, 1 ≤ r → r ≤ (n - 1) / 2 → paf 𝒜 r = paf 𝒜 1 := by
  have hlen : ys.length = n := by rw [← hys, List.length_ofFn]
  rw [listIsConstPAFBool_def, List.all_eq_true] at hconst
  intro r hr₁ hr₂
  have hmem : r ∈ List.range' 1 ((ys.length - 1) / 2) := by rw [List.mem_range'_1, hlen]; omega
  rw [paf_eq_listPafInt_of_ofFn hys r, paf_eq_listPafInt_of_ofFn hys 1,
    beq_iff_eq.mp (hconst r hmem)]

/-- One-shot computational bridge from `listIsConstPAFBool` on compressed integer lists to
exact decimated `psd` evaluations of a composite-length Legendre pair `(a, b)`. -/
theorem psd_mul_eq_of_listIsConstPAFBool {ℓ n m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = n * m) {xs ys : List ℤ}
    (ha : List.ofFn a = xs) (hb : List.ofFn b = ys)
    (hcA : listIsConstPAFBool (listCompressInt n m xs) = true)
    (hcB : listIsConstPAFBool (listCompressInt n m ys) = true)
    {s : ℕ} (hs₁ : 1 ≤ s) (hs₂ : s ≤ (n - 1) / 2) :
    psd a (m * s) =
        ((listPowerSumTwoInt (listCompressInt n m xs) -
          listPafInt (listCompressInt n m xs) 1 : ℤ) : ℝ) ∧
      psd b (m * s) =
        ((listPowerSumTwoInt (listCompressInt n m ys) -
          listPafInt (listCompressInt n m ys) 1 : ℤ) : ℝ) := by
  have hcA_ofFn := ofFn_compressOfEq_eq_listCompressInt hℓ a ha
  have hcB_ofFn := ofFn_compressOfEq_eq_listCompressInt hℓ b hb
  obtain ⟨hpsdA, hpsdB, -⟩ := proposition_integer_psd h hℓ
    (paf_eq_one_of_listIsConstPAFBool hcA_ofFn hcA)
    (paf_eq_one_of_listIsConstPAFBool hcB_ofFn hcB) hs₁ hs₂
  rw [powerSumTwo_eq_listPowerSumTwoInt_of_ofFn hcA_ofFn,
    paf_eq_listPafInt_of_ofFn hcA_ofFn 1] at hpsdA
  rw [powerSumTwo_eq_listPowerSumTwoInt_of_ofFn hcB_ofFn,
    paf_eq_listPafInt_of_ofFn hcB_ofFn 1] at hpsdB
  exact ⟨hpsdA, hpsdB⟩

/-- Direct integer-target wrapper around `psd_mul_eq_of_listIsConstPAFBool` for `decide` / `rfl`
verification of decimated PSD pairs `[zA, zB]`. -/
theorem psd_mul_eq_int_of_listIsConstPAFBool {ℓ n m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = n * m) {xs ys : List ℤ}
    (ha : List.ofFn a = xs) (hb : List.ofFn b = ys)
    (hcA : listIsConstPAFBool (listCompressInt n m xs) = true)
    (hcB : listIsConstPAFBool (listCompressInt n m ys) = true) {zA zB : ℤ}
    (hzA : listPowerSumTwoInt (listCompressInt n m xs) -
      listPafInt (listCompressInt n m xs) 1 = zA)
    (hzB : listPowerSumTwoInt (listCompressInt n m ys) -
      listPafInt (listCompressInt n m ys) 1 = zB)
    {s : ℕ} (hs₁ : 1 ≤ s) (hs₂ : s ≤ (n - 1) / 2) :
    psd a (m * s) = (zA : ℝ) ∧ psd b (m * s) = (zB : ℝ) := by
  obtain ⟨hpsdA, hpsdB⟩ := psd_mul_eq_of_listIsConstPAFBool h hℓ ha hb hcA hcB hs₁ hs₂
  exact ⟨hzA ▸ hpsdA, hzB ▸ hpsdB⟩

/-! ### Composite-Length `ℓ = 15` Non-Vacuity & Non-Interchangeability of `(n, m)` -/

private def isLegendrePairListBool (xs ys : List ℤ) : Bool :=
  let ℓ := xs.length
  (ys.length == ℓ) && (ℓ % 2 == 1) &&
    xs.all (fun x ↦ (x == 1) || (x == -1)) && ys.all (fun y ↦ (y == 1) || (y == -1)) &&
    (List.range' 1 ((ℓ - 1) / 2)).all (fun s ↦ listPafInt xs s + listPafInt ys s == -2)

private lemma isLegendrePair_of_listBool {ℓ : ℕ} {a b : Fin ℓ → ℤ} {xs ys : List ℤ}
    (ha : List.ofFn a = xs) (hb : List.ofFn b = ys)
    (hok : isLegendrePairListBool xs ys = true) : IsLegendrePair a b := by
  have hlenX : xs.length = ℓ := by rw [← ha, List.length_ofFn]
  unfold isLegendrePairListBool at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨_, hodd⟩, hsignX⟩, hsignY⟩, hpaf⟩
  refine ⟨Nat.odd_iff.mpr (hlenX ▸ hodd), ?_, ?_, ?_⟩
  · rw [isSignSeq_def]; intro i
    simpa [Bool.or_eq_true, beq_iff_eq] using hsignX (a i) (ha ▸ List.mem_ofFn.mpr ⟨i, rfl⟩)
  · rw [isSignSeq_def]; intro i
    simpa [Bool.or_eq_true, beq_iff_eq] using hsignY (b i) (hb ▸ List.mem_ofFn.mpr ⟨i, rfl⟩)
  · intro s hs₁ hs₂
    have hmem : s ∈ List.range' 1 ((xs.length - 1) / 2) := by rw [List.mem_range'_1, hlenX]; omega
    rw [paf_eq_listPafInt_of_ofFn ha s, paf_eq_listPafInt_of_ofFn hb s]
    exact hpaf s hmem

/-- First component of an explicit length-`15` Legendre pair whose `5`-compression (`n = 3`) has
constant PAF `-1` whereas its `3`-compression (`n = 5`) does not have constant PAF. -/
def example15A : Fin 15 → ℤ :=
  ![1, 1, 1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1, -1]

/-- Second component of the explicit length-`15` Legendre pair paired with `example15A`, whose
`5`-compression (`n = 3`) equals `[3, -3, 1]` with constant PAF `-9`. -/
def example15B : Fin 15 → ℤ :=
  ![1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1]

private lemma ofFn_example15A :
    List.ofFn example15A = [1, 1, 1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1, -1] := by decide

private lemma ofFn_example15B :
    List.ofFn example15B = [1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1] := by decide

/-- The explicit sign vectors `(example15A, example15B)` form a Legendre pair of composite
length `ℓ = 15 = 3 * 5`. -/
theorem isLegendrePair_example15 : IsLegendrePair example15A example15B :=
  isLegendrePair_of_listBool ofFn_example15A ofFn_example15B (by decide)

/-- Joint non-vacuity of `proposition_integer_psd` on `(example15A, example15B)` for the
factorization `15 = 3 * 5` (`n = 3`, `m = 5`, `s = 1`), yielding integer PSD values
`psd example15A 5 = 4` and `psd example15B 5 = 28` summing to `32 = 2 * 15 + 2`. -/
theorem example15_proposition_integer_psd :
    psd example15A 5 = 4 ∧ psd example15B 5 = 28 ∧
      psd example15A 5 + psd example15B 5 = 32 := by
  obtain ⟨hpsdA, hpsdB⟩ := psd_mul_eq_int_of_listIsConstPAFBool
    isLegendrePair_example15 (n := 3) (m := 5) rfl ofFn_example15A ofFn_example15B
    (by decide) (by decide) (zA := 4) (zB := 28) rfl rfl (s := 1) (le_refl 1) (le_refl 1)
  simp only [mul_one, Int.cast_ofNat] at hpsdA hpsdB
  exact ⟨hpsdA, hpsdB, by linarith⟩

/-- The roles of `n` and `m` in `ℓ = n * m` are not interchangeable: `(example15A, example15B)`
is a Legendre pair of length `15 = 3 * 5 = 5 * 3` whose `5`-compression (`n = 3, m = 5`) has
constant off-zero PAF (`-1` and `-9`), whereas its `3`-compression (`n = 5, m = 3`) satisfies
`paf (compressOfEq 5 3 rfl example15A) 1 = 1 ≠ -3 = paf (compressOfEq 5 3 rfl example15A) 2`. -/
theorem roles_n_m_not_interchangeable_15 :
    IsLegendrePair example15A example15B ∧
      IsConstPAF (compressOfEq 3 5 rfl example15A) (-1) ∧
      IsConstPAF (compressOfEq 3 5 rfl example15B) (-9) ∧
      paf (compressOfEq 5 3 rfl example15A) 1 ≠
        paf (compressOfEq 5 3 rfl example15A) 2 ∧
      ¬ ∃ c : ℤ, IsConstPAF (compressOfEq 5 3 rfl example15A) c := by
  have hc3A := ofFn_compressOfEq_eq_listCompressInt
    (n := 3) (m := 5) rfl example15A ofFn_example15A
  have hc3B := ofFn_compressOfEq_eq_listCompressInt
    (n := 3) (m := 5) rfl example15B ofFn_example15B
  have hc5A := ofFn_compressOfEq_eq_listCompressInt
    (n := 5) (m := 3) rfl example15A ofFn_example15A
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  have hconst3A : IsConstPAF (compressOfEq 3 5 rfl example15A) (-1) := by
    rw [isConstPAF_iff_odd_le_half hodd3]; intro s hs₁ hs₂; obtain rfl : s = 1 := by omega
    rw [paf_eq_listPafInt_of_ofFn hc3A 1]; decide
  have hconst3B : IsConstPAF (compressOfEq 3 5 rfl example15B) (-9) := by
    rw [isConstPAF_iff_odd_le_half hodd3]; intro s hs₁ hs₂; obtain rfl : s = 1 := by omega
    rw [paf_eq_listPafInt_of_ofFn hc3B 1]; decide
  have hpaf1 : paf (compressOfEq 5 3 rfl example15A) 1 = 1 :=
    (paf_eq_listPafInt_of_ofFn hc5A 1).trans (by decide)
  have hpaf2 : paf (compressOfEq 5 3 rfl example15A) 2 = -3 :=
    (paf_eq_listPafInt_of_ofFn hc5A 2).trans (by decide)
  have hne : paf (compressOfEq 5 3 rfl example15A) 1 ≠
      paf (compressOfEq 5 3 rfl example15A) 2 := by omega
  exact ⟨isLegendrePair_example15, hconst3A, hconst3B, hne, fun ⟨c, hc⟩ ↦
    hne (((isConstPAF_iff.mp hc) 1 (by omega) (by omega)).trans
      ((isConstPAF_iff.mp hc) 2 (by omega) (by omega)).symm)⟩

/-- Cyclic `(15, 8, 4)` difference-set sign sequence of length `15 = 5 * 3`, providing a
multi-lag (`(n - 1) / 2 = 2`) constant-PAF compression witness with `3`-compression
`[-3, 1, 1, 1, 1]` and constant PAF `-3` across distinct lags `r = 1` and `r = 2`. -/
def example15DiffSet : Fin 15 → ℤ :=
  ![-1, -1, -1, 1, -1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1]

/-- Multi-lag (`n = 5`, `m = 3`, `s ∈ {1, 2}`) instantiation of `proposition_integer_psd` on
`(example15DiffSet, example15DiffSet)`, yielding `psd example15DiffSet 3 = 16` and
`psd example15DiffSet 6 = 16`. -/
theorem example15DiffSet_proposition_integer_psd :
    IsLegendrePair example15DiffSet example15DiffSet ∧
      paf (compressOfEq 5 3 rfl example15DiffSet) 1 = -3 ∧
      paf (compressOfEq 5 3 rfl example15DiffSet) 2 = -3 ∧
      psd example15DiffSet 3 = 16 ∧ psd example15DiffSet 6 = 16 := by
  have hd : List.ofFn example15DiffSet =
      [-1, -1, -1, 1, -1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1] := by decide
  have hLP : IsLegendrePair example15DiffSet example15DiffSet :=
    isLegendrePair_of_listBool hd hd (by decide)
  have hc5 := ofFn_compressOfEq_eq_listCompressInt (n := 5) (m := 3) rfl example15DiffSet hd
  have hp1 : paf (compressOfEq 5 3 rfl example15DiffSet) 1 = -3 := by
    rw [paf_eq_listPafInt_of_ofFn hc5 1]; decide
  have hp2 : paf (compressOfEq 5 3 rfl example15DiffSet) 2 = -3 := by
    rw [paf_eq_listPafInt_of_ofFn hc5 2]; decide
  have hpsd1 := (psd_mul_eq_int_of_listIsConstPAFBool hLP (n := 5) (m := 3) rfl hd hd
    (by decide) (by decide) (zA := 16) (zB := 16) rfl rfl (s := 1) (by omega) (by omega)).1
  have hpsd2 := (psd_mul_eq_int_of_listIsConstPAFBool hLP (n := 5) (m := 3) rfl hd hd
    (by decide) (by decide) (zA := 16) (zB := 16) rfl rfl (s := 2) (by omega) (by omega)).1
  exact ⟨hLP, hp1, hp2, hpsd1, hpsd2⟩

end Papers.arxiv_2101_03116
