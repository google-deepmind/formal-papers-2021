module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Griffin Johnston, Michael Tait, and Craig
   Timmons, "Upper and lower bounds on the size of $B_k[g]$ sets", arXiv:2105.03706 (v2),
   https://arxiv.org/abs/2105.03706. Original paper copyright (c) 2021 Griffin Johnston, Michael
   Tait, and Craig Timmons, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.HigherSidon
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Sym.Card

/-!
# Extremal $B_k[g]$ Cardinalities, Finite Integer Variance, and Fiber Bounds

Foundational definitions and combinatorial-analytic lemmas for upper and lower bounds on the size
of $B_k[g]$ sets in $\{1, \dots, n\}$, formalizing the extremal function $F_{k,g}(n)$, the trivial
multiset counting bound, empirical mean and variance on finite subsets of $\mathbb{Z}$, the
continuous-uniformization (bathtub) discrete variance lower bound, and ordered sum and
disjoint-difference fiber bounds for $B_k[g]$ sets.

## Main declarations

* **Extremal $B_k[g]$ cardinality $F_{k,g}(n)$**:
  `maxAddSidonCard`, `maxAddSidonCard_def`, `card_le_maxAddSidonCard`,
  `exists_subset_Icc_isAddSidonOfOrder_card_eq`, `maxAddSidonCard_le_iff`,
  `le_maxAddSidonCard_iff`, `maxAddSidonCard_zero_right`, `maxAddSidonCard_le_self`,
  `maxAddSidonCard_mono_n`, `maxAddSidonCard_mono_g`, `card_natFinset_le_maxAddSidonCard`.
* **Half-ceiling and half-floor arithmetic bridges**:
  `ceil_half_natCast`, `floor_half_natCast`, `ceil_half_add_floor_half`.
* **Trivial upper bound on $B_k[g]$ sets in $\{1, \dots, n\}$**:
  `choose_card_add_sub_one_le_of_isAddSidonOfOrder`, `card_pow_le_of_isAddSidonOfOrder`,
  `maxAddSidonCard_le_trivial`.
* **Empirical mean and variance of finite integer sets**:
  `intMean`, `intMean_def`, `intMean_empty`, `intVariance`, `intVariance_def`,
  `intVariance_empty`, `intVariance_nonneg`, `intVariance_eq_zero_iff`, `abs_sub_intMean_le`,
  `abs_sub_intMean_le_natCast`, `intVariance_le_sub_one_sq_div_four`,
  `intVariance_div_sq_le_quarter`, `intVariance_Icc_one`.
* **Discrete variance lower bound under bounded fibers**:
  `mul_div_twelve_le_sum_sq_sub_of_fiber_le`, `div_twelve_le_mean_sq_sub_of_fiber_le`.
* **Ordered sum and disjoint-difference fiber bounds**:
  `card_sum_fiber_le_of_isAddSidonOfOrder`, `card_disjoint_diff_fiber_le_of_isAddSidonOfOrder`,
  `card_overlap_pairs_le`, `disjointMultisetPairs`, `disjointMultisetPairDiff`,
  `injOn_disjointMultisetPairDiff`, `card_disjointMultisetPairs_le`,
  `card_disjointMultisetPairs_ge_choose_mul_choose`.

## Source correspondence

* Section 1 (`main.tex`, lines 49–60): `maxAddSidonCard`,
  `choose_card_add_sub_one_le_of_isAddSidonOfOrder`, `card_pow_le_of_isAddSidonOfOrder`,
  `maxAddSidonCard_le_trivial`.
* Section 2 (`main.tex`, lines 149–165, 189–199, (2.1), (2.2)): `intMean`, `intVariance`,
  `intVariance_le_sub_one_sq_div_four`, `intVariance_div_sq_le_quarter`, `intVariance_Icc_one`,
  `mul_div_twelve_le_sum_sq_sub_of_fiber_le`, `div_twelve_le_mean_sq_sub_of_fiber_le`,
  `card_sum_fiber_le_of_isAddSidonOfOrder`, `card_disjoint_diff_fiber_le_of_isAddSidonOfOrder`,
  `card_overlap_pairs_le`.

## Formalization notes

* In (2.1), an equation
  $a_1 + \cdots + a_{\lceil k/2 \rceil} - a_{\lceil k/2 \rceil + 1} - \cdots - a_k = c$ can admit
  cancelation when a positive summand equals a negative summand ($a_i = a_j$); uniqueness up to
  rearranging holds on pairs of tuples or multisets with disjoint supports
  (`card_disjoint_diff_fiber_le_of_isAddSidonOfOrder`, `injOn_disjointMultisetPairDiff`), while
  overlapping pairs contribute at most $\lceil k/2 \rceil \lfloor k/2 \rfloor |A|^{k-1}$ tuples
  (`card_overlap_pairs_le`).
-/

public section

namespace Papers.arxiv_2105_03706

/-! ### Extremal Function $F_{k,g}(n)$ -/

/-- The extremal function $F_{k,g}(n)$: the maximum cardinality of an additive $B_k[g]$ subset of
`{1, ..., n} ⊆ ℤ`. -/
def maxAddSidonCard (k g n : ℕ) : ℕ :=
  ((Finset.Icc (1 : ℤ) (n : ℤ)).powerset.filter fun A : Finset ℤ ↦
    Set.IsAddSidonOfOrder (A : Set ℤ) k g).sup Finset.card

/-- Definitional equality unfolding `maxAddSidonCard`. -/
theorem maxAddSidonCard_def (k g n : ℕ) :
    maxAddSidonCard k g n =
      ((Finset.Icc (1 : ℤ) (n : ℤ)).powerset.filter fun A : Finset ℤ ↦
        Set.IsAddSidonOfOrder (A : Set ℤ) k g).sup Finset.card := by
  rfl

/-- Every additive $B_k[g]$ subset `A ⊆ {1, ..., n}` has cardinality at most
`maxAddSidonCard k g n`. -/
theorem card_le_maxAddSidonCard {k g n : ℕ} {A : Finset ℤ}
    (hA : A ⊆ Finset.Icc 1 (n : ℤ)) (hSidon : Set.IsAddSidonOfOrder (A : Set ℤ) k g) :
    A.card ≤ maxAddSidonCard k g n :=
  Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hSidon⟩)

/-- Whenever `1 ≤ k` or `1 ≤ g`, there exists an additive $B_k[g]$ subset `A ⊆ {1, ..., n}`
attaining cardinality `maxAddSidonCard k g n`. -/
theorem exists_subset_Icc_isAddSidonOfOrder_card_eq {k g n : ℕ} (hkg : 1 ≤ k ∨ 1 ≤ g) :
    ∃ A : Finset ℤ, A ⊆ Finset.Icc 1 (n : ℤ) ∧
      Set.IsAddSidonOfOrder (A : Set ℤ) k g ∧ A.card = maxAddSidonCard k g n := by
  have hempty : Set.IsAddSidonOfOrder ((∅ : Finset ℤ) : Set ℤ) k g := by
    rw [Finset.coe_empty]
    rcases hkg with hk | hg
    · exact Set.isAddSidonOfOrder_empty hk
    · exact Set.subsingleton_empty.isAddSidonOfOrder hg
  have hne : ((Finset.Icc (1 : ℤ) (n : ℤ)).powerset.filter fun A : Finset ℤ ↦
      Set.IsAddSidonOfOrder (A : Set ℤ) k g).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, hempty⟩⟩
  obtain ⟨A, hAmem, hAsup⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  obtain ⟨hAsub, hASidon⟩ := Finset.mem_filter.mp hAmem
  exact ⟨A, Finset.mem_powerset.mp hAsub, hASidon, hAsup.symm⟩

/-- Upper-bound characterization of `maxAddSidonCard k g n` when `1 ≤ k ∨ 1 ≤ g`. -/
theorem maxAddSidonCard_le_iff {k g n m : ℕ} (hkg : 1 ≤ k ∨ 1 ≤ g) :
    maxAddSidonCard k g n ≤ m ↔
      ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (n : ℤ) →
        Set.IsAddSidonOfOrder (A : Set ℤ) k g → A.card ≤ m := by
  refine ⟨fun h A hA hSidon ↦ (card_le_maxAddSidonCard hA hSidon).trans h, fun h ↦ ?_⟩
  obtain ⟨A, hA, hSidon, hcard⟩ := exists_subset_Icc_isAddSidonOfOrder_card_eq (n := n) hkg
  exact hcard ▸ h A hA hSidon

/-- Lower-bound witness characterization of `maxAddSidonCard k g n` when `1 ≤ k ∨ 1 ≤ g`. -/
theorem le_maxAddSidonCard_iff {k g n m : ℕ} (hkg : 1 ≤ k ∨ 1 ≤ g) :
    m ≤ maxAddSidonCard k g n ↔
      ∃ A : Finset ℤ, A ⊆ Finset.Icc 1 (n : ℤ) ∧
        Set.IsAddSidonOfOrder (A : Set ℤ) k g ∧ m ≤ A.card := by
  refine ⟨fun hm ↦ ?_, fun ⟨A, hA, hSidon, hm⟩ ↦ hm.trans (card_le_maxAddSidonCard hA hSidon)⟩
  obtain ⟨A, hA, hSidon, hcard⟩ := exists_subset_Icc_isAddSidonOfOrder_card_eq (n := n) hkg
  exact ⟨A, hA, hSidon, hcard ▸ hm⟩

/-- At `n = 0`, the interval `{1, ..., 0}` is empty, so `maxAddSidonCard k g 0 = 0`. -/
@[simp]
theorem maxAddSidonCard_zero_right (k g : ℕ) : maxAddSidonCard k g 0 = 0 := by
  rw [maxAddSidonCard_def]
  refine Nat.le_zero.mp (Finset.sup_le fun A hA ↦ ?_)
  have hsub : A ⊆ Finset.Icc (1 : ℤ) 0 := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  have hempty : Finset.Icc (1 : ℤ) 0 = ∅ := by simp
  rw [hempty, Finset.subset_empty] at hsub
  simp [hsub]

/-- Every $B_k[g]$ subset of `{1, ..., n}` has at most `n` elements. -/
theorem maxAddSidonCard_le_self (k g n : ℕ) : maxAddSidonCard k g n ≤ n := by
  rw [maxAddSidonCard_def]
  refine Finset.sup_le fun A hA ↦ ?_
  have hsub : A ⊆ Finset.Icc (1 : ℤ) (n : ℤ) :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  calc A.card ≤ (Finset.Icc (1 : ℤ) (n : ℤ)).card := Finset.card_le_card hsub
    _ = n := by rw [Int.card_Icc (1 : ℤ) (n : ℤ)]; omega

/-- Monotonicity of `maxAddSidonCard` in the interval endpoint `n`. -/
theorem maxAddSidonCard_mono_n {k g n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    maxAddSidonCard k g n₁ ≤ maxAddSidonCard k g n₂ := by
  rw [maxAddSidonCard_def]
  refine Finset.sup_mono fun A hA ↦ ?_
  obtain ⟨hsub, hSidon⟩ := Finset.mem_filter.mp hA
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hSidon⟩
  exact (Finset.mem_powerset.mp hsub).trans (Finset.Icc_subset_Icc_right (Nat.cast_le.mpr hn))

/-- Monotonicity of `maxAddSidonCard` in the multiplicity parameter `g`. -/
theorem maxAddSidonCard_mono_g {k g₁ g₂ n : ℕ} (hg : g₁ ≤ g₂) :
    maxAddSidonCard k g₁ n ≤ maxAddSidonCard k g₂ n := by
  rw [maxAddSidonCard_def]
  refine Finset.sup_mono fun A hA ↦ ?_
  obtain ⟨hsub, hSidon⟩ := Finset.mem_filter.mp hA
  exact Finset.mem_filter.mpr ⟨hsub, hSidon.mono_bound hg⟩

/-- Bridge from natural-number subsets: any additive $B_k[g]$ subset `A ⊆ {1, ..., n} ⊆ ℕ` has
cardinality at most `maxAddSidonCard k g n`. -/
theorem card_natFinset_le_maxAddSidonCard {k g n : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 n) (hSidon : Set.IsAddSidonOfOrder (A : Set ℕ) k g) :
    A.card ≤ maxAddSidonCard k g n := by
  let emb : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩
  let A' : Finset ℤ := A.map emb
  have hcard : A.card = A'.card := (Finset.card_map emb).symm
  rw [hcard]
  refine card_le_maxAddSidonCard (fun z hz ↦ ?_) (fun p F hF ↦ ?_)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨h1, hn⟩ := Finset.mem_Icc.mp (hA ha)
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_cast.mpr h1, Nat.cast_le.mpr hn⟩
  · rcases F.eq_empty_or_nonempty with rfl | ⟨m₀, hm₀⟩
    · simp
    · have hmemA : ∀ m ∈ F, ∀ z ∈ m, z.toNat ∈ A ∧ ((z.toNat : ℕ) : ℤ) = z := by
        intro m hm z hz
        have hzA' : z ∈ A' := Finset.mem_coe.mp ((hF m hm).1 z hz)
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hzA'
        exact ⟨ha, by simp [emb]⟩
      have hinj : Set.InjOn (Sym.map Int.toNat) (F : Set (Sym ℤ k)) := by
        intro m₁ hm₁ m₂ hm₂ hmap
        have h1 : Sym.map (Nat.cast : ℕ → ℤ) (Sym.map Int.toNat m₁) = m₁ := by
          rw [Sym.map_map]
          exact Sym.ext_iff.mpr ((Multiset.map_congr rfl
            fun z hz ↦ (hmemA m₁ (Finset.mem_coe.mp hm₁) z hz).2).trans
            (Multiset.map_id' (m₁ : Multiset ℤ)))
        have h2 : Sym.map (Nat.cast : ℕ → ℤ) (Sym.map Int.toNat m₂) = m₂ := by
          rw [Sym.map_map]
          exact Sym.ext_iff.mpr ((Multiset.map_congr rfl
            fun z hz ↦ (hmemA m₂ (Finset.mem_coe.mp hm₂) z hz).2).trans
            (Multiset.map_id' (m₂ : Multiset ℤ)))
        rw [← h1, ← h2, hmap]
      have hp_sum : ∀ m ∈ F, ((Sym.map Int.toNat m : Sym ℕ k) : Multiset ℕ).sum = p.toNat := by
        intro m hm
        have hcast : (((Sym.map Int.toNat m : Sym ℕ k) : Multiset ℕ).sum : ℤ) = p := by
          rw [Sym.coe_map, Nat.cast_multiset_sum, Multiset.map_map]
          have hcongr : Multiset.map ((Nat.cast : ℕ → ℤ) ∘ Int.toNat) (m : Multiset ℤ) =
              (m : Multiset ℤ) :=
            (Multiset.map_congr rfl fun z hz ↦ (hmemA m hm z hz).2).trans
              (Multiset.map_id' (m : Multiset ℤ))
          rw [hcongr, (hF m hm).2]
        omega
      rw [← Finset.card_image_of_injOn hinj]
      refine hSidon p.toNat (F.image (Sym.map Int.toNat)) fun m' hm' ↦ ?_
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hm'
      refine ⟨fun a ha ↦ ?_, hp_sum m hm⟩
      obtain ⟨z, hz, rfl⟩ := Sym.mem_map.mp ha
      exact Finset.mem_coe.mpr (hmemA m hm z hz).1

/-! ### Half-Ceiling and Half-Floor Arithmetic Bridges -/

/-- The natural ceiling of `(k : ℝ) / 2` equals `(k + 1) / 2`. -/
theorem ceil_half_natCast (k : ℕ) : ⌈(k : ℝ) / 2⌉₊ = (k + 1) / 2 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [Nat.ceil_eq_iff (by omega)]
    have h1 : 2 * ((k + 1) / 2 - 1) < k := by omega
    have h2 : k ≤ 2 * ((k + 1) / 2) := by omega
    have h1' : (2 : ℝ) * (((k + 1) / 2 - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast h1
    have h2' : (k : ℝ) ≤ (2 : ℝ) * (((k + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h2
    constructor <;> linarith

/-- The natural floor of `(k : ℝ) / 2` equals `k / 2`. -/
theorem floor_half_natCast (k : ℕ) : ⌊(k : ℝ) / 2⌋₊ = k / 2 := by
  rw [Nat.floor_eq_iff (by positivity)]
  have h1 : 2 * (k / 2) ≤ k := by omega
  have h2 : k < 2 * (k / 2 + 1) := by omega
  have h1' : (2 : ℝ) * ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
  have h2' : (k : ℝ) < (2 : ℝ) * ((k / 2 : ℕ) + 1) := by exact_mod_cast h2
  constructor <;> linarith

/-- The upper and lower integer halves `(k + 1) / 2` and `k / 2` sum to `k`. -/
theorem ceil_half_add_floor_half (k : ℕ) : (k + 1) / 2 + k / 2 = k := by
  omega

/-! ### Trivial Upper Bound on $B_k[g]$ Sets -/

/-- Multiset counting bound for additive $B_k[g]$ subsets of `{1, ..., n}`: the number
`(|A| + k - 1).choose k` of `k`-multisets from `A` is at most `g * k * n`. -/
theorem choose_card_add_sub_one_le_of_isAddSidonOfOrder {k g n : ℕ} (hk : 1 ≤ k)
    {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (n : ℤ))
    (hSidon : Set.IsAddSidonOfOrder (A : Set ℤ) k g) :
    (A.card + k - 1).choose k ≤ g * k * n := by
  have hchoose_le : (A.card + k - 1).choose k ≤ (A.sym k).card := by
    have hsym := Sym.card_sym_eq_choose (α := ↥A) k
    rw [Fintype.card_coe] at hsym
    rw [← hsym, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (Sym.map Subtype.val) (fun m _ ↦ ?_)
      (fun _ _ _ _ h ↦ Sym.map_injective Subtype.val_injective k h)
    rw [Finset.mem_coe, Finset.mem_sym_iff]
    intro z hz
    obtain ⟨x, _, rfl⟩ := Sym.mem_map.mp hz
    exact x.2
  let sumFn : Sym ℤ k → ℤ := fun m ↦ (m : Multiset ℤ).sum
  have himg_sub : (A.sym k).image sumFn ⊆ Finset.Icc 1 ((k * n : ℕ) : ℤ) := by
    intro p hp
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_sym_iff] at hm
    have hlo : (k : ℤ) ≤ (m : Multiset ℤ).sum := by
      have hcard_nsmul :=
        Multiset.card_nsmul_le_sum (s := (m : Multiset ℤ)) (a := (1 : ℤ)) fun z hz ↦
          (Finset.mem_Icc.mp (hA (hm z hz))).1
      simpa [Sym.card_coe] using hcard_nsmul
    have hhi : (m : Multiset ℤ).sum ≤ (k : ℤ) * (n : ℤ) := by
      have hsum_nsmul :=
        Multiset.sum_le_card_nsmul (m : Multiset ℤ) (n : ℤ) fun z hz ↦
          (Finset.mem_Icc.mp (hA (hm z hz))).2
      simpa [Sym.card_coe, nsmul_eq_mul] using hsum_nsmul
    have hk1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    exact Finset.mem_Icc.mpr ⟨hk1.trans hlo, by simpa [Nat.cast_mul] using hhi⟩
  have hsym_le : (A.sym k).card ≤ ((A.sym k).image sumFn).card * g := by
    rw [Finset.card_eq_sum_card_image sumFn]
    calc ∑ p ∈ (A.sym k).image sumFn, ((A.sym k).filter fun m ↦ sumFn m = p).card
        ≤ ∑ _p ∈ (A.sym k).image sumFn, g := by
          refine Finset.sum_le_sum fun p _ ↦ hSidon p _ fun m hm ↦ ?_
          obtain ⟨hmsym, hmsum⟩ := Finset.mem_filter.mp hm
          exact ⟨fun z hz ↦ Finset.mem_coe.mpr (Finset.mem_sym_iff.mp hmsym z hz), hmsum⟩
      _ = ((A.sym k).image sumFn).card * g := by rw [Finset.sum_const, smul_eq_mul]
  have hcard_Icc : (Finset.Icc (1 : ℤ) ((k * n : ℕ) : ℤ)).card = k * n := by
    rw [Int.card_Icc (1 : ℤ) ((k * n : ℕ) : ℤ)]; omega
  calc (A.card + k - 1).choose k ≤ (A.sym k).card := hchoose_le
    _ ≤ ((A.sym k).image sumFn).card * g := hsym_le
    _ ≤ (Finset.Icc (1 : ℤ) ((k * n : ℕ) : ℤ)).card * g :=
        Nat.mul_le_mul_right g (Finset.card_le_card himg_sub)
    _ = k * n * g := by rw [hcard_Icc]
    _ = g * k * n := by ring

/-- Ordered-tuple power bound for additive $B_k[g]$ subsets of `{1, ..., n}`:
`A.card ^ k ≤ g * k! * k * n`. -/
theorem card_pow_le_of_isAddSidonOfOrder {k g n : ℕ} (hk : 1 ≤ k)
    {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (n : ℤ))
    (hSidon : Set.IsAddSidonOfOrder (A : Set ℤ) k g) :
    A.card ^ k ≤ g * k.factorial * k * n := by
  have hpow_le : A.card ^ k ≤ (A.card + k - 1).descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range]
    calc A.card ^ k = ∏ _i ∈ Finset.range k, A.card := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range k, (A.card + k - 1 - i) := by
          refine Finset.prod_le_prod fun i hi ↦ ?_
          have hik : i < k := Finset.mem_range.mp hi
          omega
  calc A.card ^ k ≤ (A.card + k - 1).descFactorial k := hpow_le
    _ = k.factorial * (A.card + k - 1).choose k :=
        Nat.descFactorial_eq_factorial_mul_choose (A.card + k - 1) k
    _ ≤ k.factorial * (g * k * n) :=
        Nat.mul_le_mul_left _ (choose_card_add_sub_one_le_of_isAddSidonOfOrder hk hA hSidon)
    _ = g * k.factorial * k * n := by ring

/-- The trivial real upper bound `F_{k,g}(n) ≤ (g * k! * k * n) ^ (1 / k)` for `1 ≤ k`. -/
theorem maxAddSidonCard_le_trivial {k g n : ℕ} (hk : 1 ≤ k) :
    (maxAddSidonCard k g n : ℝ) ≤
      ((g * k.factorial * k * n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
  obtain ⟨A, hA, hSidon, hcard⟩ :=
    exists_subset_Icc_isAddSidonOfOrder_card_eq (g := g) (n := n) (Or.inl hk)
  rw [← hcard]
  have hpow : ((A.card : ℝ) ^ k) ≤ ((g * k.factorial * k * n : ℕ) : ℝ) := by
    exact_mod_cast card_pow_le_of_isAddSidonOfOrder hk hA hSidon
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  calc (A.card : ℝ) = ((A.card : ℝ) ^ (k : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hk_ne, Real.rpow_one]
    _ = ((A.card : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ)) := by rw [Real.rpow_natCast]
    _ ≤ ((g * k.factorial * k * n : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hpow (by positivity)

/-! ### Finite Integer-Set Mean and Variance -/

/-- Empirical mean `𝔼(S) = (∑ s ∈ S, s) / |S|` of a finite set of integers `S` (equal to `0` when
`S = ∅`). -/
noncomputable def intMean (S : Finset ℤ) : ℝ :=
  (∑ s ∈ S, (s : ℝ)) / (S.card : ℝ)

/-- Definitional equality unfolding `intMean`. -/
theorem intMean_def (S : Finset ℤ) :
    intMean S = (∑ s ∈ S, (s : ℝ)) / (S.card : ℝ) := by
  rfl

/-- The empirical mean of the empty integer set is `0`. -/
@[simp]
theorem intMean_empty : intMean (∅ : Finset ℤ) = 0 := by
  simp [intMean_def]

/-- Empirical variance `Var(S) = (∑ s ∈ S, (s - 𝔼(S))^2) / |S|` of a finite set of integers `S`
(equal to `0` when `S = ∅`). -/
noncomputable def intVariance (S : Finset ℤ) : ℝ :=
  (∑ s ∈ S, ((s : ℝ) - intMean S) ^ 2) / (S.card : ℝ)

/-- Definitional equality unfolding `intVariance`. -/
theorem intVariance_def (S : Finset ℤ) :
    intVariance S = (∑ s ∈ S, ((s : ℝ) - intMean S) ^ 2) / (S.card : ℝ) := by
  rfl

/-- The empirical variance of the empty integer set is `0`. -/
@[simp]
theorem intVariance_empty : intVariance (∅ : Finset ℤ) = 0 := by
  simp [intVariance_def]

/-- The empirical variance `intVariance S` is nonnegative for every `S : Finset ℤ`. -/
theorem intVariance_nonneg (S : Finset ℤ) : 0 ≤ intVariance S :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

private lemma sum_sub_intMean_eq_zero {S : Finset ℤ} (hS : S.Nonempty) :
    ∑ s ∈ S, ((s : ℝ) - intMean S) = 0 := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, intMean_def, mul_div_cancel₀ _ hcard,
    sub_self]

private lemma sum_sq_sub_eq_sum_sq_sub_intMean_add {S : Finset ℤ} (hS : S.Nonempty) (c : ℝ) :
    ∑ s ∈ S, ((s : ℝ) - c) ^ 2 =
      (∑ s ∈ S, ((s : ℝ) - intMean S) ^ 2) + (S.card : ℝ) * (intMean S - c) ^ 2 := by
  have hrew : ∀ s : ℤ, ((s : ℝ) - c) ^ 2 =
      ((s : ℝ) - intMean S) ^ 2 + 2 * (intMean S - c) * ((s : ℝ) - intMean S) +
        (intMean S - c) ^ 2 := fun _ ↦ by ring
  simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sub_intMean_eq_zero hS, mul_zero,
    add_zero, Finset.sum_const, nsmul_eq_mul]

/-- For a nonempty finite integer set `S`, `intVariance S = 0` if and only if `S` has at most one
element. -/
theorem intVariance_eq_zero_iff {S : Finset ℤ} (hS : S.Nonempty) :
    intVariance S = 0 ↔ (S : Set ℤ).Subsingleton := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [intVariance_def, div_eq_zero_iff, or_iff_left hcard_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h a ha b hb ↦ ?_, fun hsub s hs ↦ ?_⟩
  · have ha' : (a : ℝ) = intMean S := sub_eq_zero.mp (sq_eq_zero_iff.mp (h a ha))
    have hb' : (b : ℝ) = intMean S := sub_eq_zero.mp (sq_eq_zero_iff.mp (h b hb))
    exact Int.cast_injective (ha'.trans hb'.symm)
  · have hmean : intMean S = (s : ℝ) := by
      rw [intMean_def, Finset.sum_congr rfl fun t ht ↦
        congrArg Int.cast (hsub (Finset.mem_coe.mpr ht) (Finset.mem_coe.mpr hs)),
        Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard_pos.ne']
    simp [hmean]

/-- Every element `a` of a nonempty subset `S ⊆ {1, ..., n}` deviates from `intMean S` by at most
`n - 1`. -/
theorem abs_sub_intMean_le {n : ℕ} {S : Finset ℤ} (hS : S.Nonempty)
    (hSub : S ⊆ Finset.Icc 1 (n : ℤ)) {a : ℤ} (ha : a ∈ S) :
    |(a : ℝ) - intMean S| ≤ (n : ℝ) - 1 := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hmean_ge : (1 : ℝ) ≤ intMean S := by
    rw [intMean_def, le_div_iff₀ hcard_pos]
    calc (1 : ℝ) * (S.card : ℝ) = ∑ _s ∈ S, (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ s ∈ S, (s : ℝ) := Finset.sum_le_sum fun s hs ↦ by
          exact_mod_cast (Finset.mem_Icc.mp (hSub hs)).1
  have hmean_le : intMean S ≤ (n : ℝ) := by
    rw [intMean_def, div_le_iff₀ hcard_pos]
    calc ∑ s ∈ S, (s : ℝ) ≤ ∑ _s ∈ S, (n : ℝ) := Finset.sum_le_sum fun s hs ↦ by
          exact_mod_cast (Finset.mem_Icc.mp (hSub hs)).2
      _ = (n : ℝ) * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  obtain ⟨ha1, han⟩ := Finset.mem_Icc.mp (hSub ha)
  have ha1' : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
  have han' : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast han
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Every element `a` of `S ⊆ {1, ..., n}` satisfies `|a - intMean S| ≤ n`. -/
theorem abs_sub_intMean_le_natCast {n : ℕ} {S : Finset ℤ}
    (hSub : S ⊆ Finset.Icc 1 (n : ℤ)) {a : ℤ} (ha : a ∈ S) :
    |(a : ℝ) - intMean S| ≤ (n : ℝ) :=
  (abs_sub_intMean_le ⟨a, ha⟩ hSub ha).trans (by linarith)

/-- **Popoviciu's inequality** on `{1, ..., n}`: any nonempty subset `S ⊆ {1, ..., n}` with
`1 ≤ n` has empirical variance at most `(n - 1)^2 / 4`. -/
theorem intVariance_le_sub_one_sq_div_four {n : ℕ} (hn : 1 ≤ n) {S : Finset ℤ}
    (hS : S.Nonempty) (hSub : S ⊆ Finset.Icc 1 (n : ℤ)) :
    intVariance S ≤ ((n : ℝ) - 1) ^ 2 / 4 := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [intVariance_def, div_le_iff₀ hcard_pos]
  have hsum_le : ∑ s ∈ S, ((s : ℝ) - intMean S) ^ 2 ≤
      ∑ s ∈ S, ((s : ℝ) - ((n : ℝ) + 1) / 2) ^ 2 := by
    have hid := sum_sq_sub_eq_sum_sq_sub_intMean_add hS (((n : ℝ) + 1) / 2)
    have hnn : 0 ≤ (S.card : ℝ) * (intMean S - ((n : ℝ) + 1) / 2) ^ 2 := by positivity
    linarith
  refine hsum_le.trans ?_
  calc ∑ s ∈ S, ((s : ℝ) - ((n : ℝ) + 1) / 2) ^ 2
      ≤ ∑ _s ∈ S, ((n : ℝ) - 1) ^ 2 / 4 := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        obtain ⟨hs1, hsn⟩ := Finset.mem_Icc.mp (hSub hs)
        have hs1' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
        have hsn' : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsn
        have habs : |(s : ℝ) - ((n : ℝ) + 1) / 2| ≤ |((n : ℝ) - 1) / 2| := by
          rw [abs_of_nonneg (by linarith : 0 ≤ ((n : ℝ) - 1) / 2)]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hsq := sq_le_sq.mpr habs
        linarith
    _ = ((n : ℝ) - 1) ^ 2 / 4 * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Normalized variance upper bound: for every `S ⊆ {1, ..., n}`, `intVariance S / n^2 ≤ 1 / 4`. -/
theorem intVariance_div_sq_le_quarter {n : ℕ} {S : Finset ℤ}
    (hSub : S ⊆ Finset.Icc 1 (n : ℤ)) :
    intVariance S / (n : ℝ) ^ 2 ≤ 1 / 4 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · obtain ⟨s, hs⟩ := hS
    obtain ⟨hs1, hsn⟩ := Finset.mem_Icc.mp (hSub hs)
    have hn : 1 ≤ n := by omega
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
    have hvar := intVariance_le_sub_one_sq_div_four hn ⟨s, hs⟩ hSub
    have hsub_sq : ((n : ℝ) - 1) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    linarith

private lemma sum_range_cast_real (m : ℕ) :
    ∑ i ∈ Finset.range m, (i : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
    ring

private lemma sum_range_sq_cast_real (m : ℕ) :
    ∑ i ∈ Finset.range m, (i : ℝ) ^ 2 =
      (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- The empirical variance of the discrete uniform interval `{1, ..., ℓ}` (`1 ≤ ℓ`) equals
`(ℓ^2 - 1) / 12`. -/
theorem intVariance_Icc_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    intVariance (Finset.Icc 1 (ℓ : ℤ)) = ((ℓ : ℝ) ^ 2 - 1) / 12 := by
  have hIcc_eq : Finset.Icc (1 : ℤ) (ℓ : ℤ) =
      (Finset.range ℓ).image (fun i : ℕ ↦ (i : ℤ) + 1) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨hz1, hzℓ⟩ ↦ ⟨(z - 1).toNat, by omega, by omega⟩, ?_⟩
    rintro ⟨i, hi, rfl⟩
    omega
  have hinj : Set.InjOn (fun i : ℕ ↦ (i : ℤ) + 1) (Finset.range ℓ) := fun i _ j _ h ↦ by
    dsimp only at h; omega
  have hcard : (Finset.Icc (1 : ℤ) (ℓ : ℤ)).card = ℓ := by
    rw [Int.card_Icc (1 : ℤ) (ℓ : ℤ)]; omega
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmean : intMean (Finset.Icc (1 : ℤ) (ℓ : ℤ)) = ((ℓ : ℝ) + 1) / 2 := by
    rw [intMean_def, hcard, hIcc_eq, Finset.sum_image hinj]
    have hsum : ∑ i ∈ Finset.range ℓ, (((i : ℤ) + 1 : ℤ) : ℝ) =
        (∑ i ∈ Finset.range ℓ, (i : ℝ)) + (ℓ : ℝ) := by
      simp_rw [Int.cast_add, Int.cast_natCast, Int.cast_one]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsum, sum_range_cast_real]
    field_simp
    ring
  rw [intVariance_def, hmean, hcard, hIcc_eq, Finset.sum_image hinj]
  have hrew : ∀ i : ℕ, ((((i : ℤ) + 1 : ℤ) : ℝ) - ((ℓ : ℝ) + 1) / 2) ^ 2 =
      (i : ℝ) ^ 2 - ((ℓ : ℝ) - 1) * (i : ℝ) + ((ℓ : ℝ) - 1) ^ 2 / 4 := fun i ↦ by
    push_cast
    ring
  simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_range_sq_cast_real, sum_range_cast_real, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

/-! ### Continuous-Uniformization (Bathtub) Discrete Variance Lower Bound -/

section Bathtub

private lemma integrable_indicator_Ico_one (a b : ℝ) :
    MeasureTheory.Integrable ((Set.Ico a b).indicator fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [MeasureTheory.integrable_indicator_iff measurableSet_Ico]
  exact continuous_const.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

private lemma integral_indicator_Ico_one {a b : ℝ} (hab : a ≤ b) :
    (∫ x : ℝ, (Set.Ico a b).indicator (fun _ : ℝ ↦ (1 : ℝ)) x) = b - a := by
  rw [MeasureTheory.integral_indicator measurableSet_Ico,
    MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const, smul_eq_mul, mul_one]

private lemma integrable_indicator_Ico_sq_sub (a b μ : ℝ) :
    MeasureTheory.Integrable ((Set.Ico a b).indicator fun x : ℝ ↦ (x - μ) ^ 2) := by
  rw [MeasureTheory.integrable_indicator_iff measurableSet_Ico]
  exact ((continuous_id.sub continuous_const).pow 2).integrableOn_Icc.mono_set
    Set.Ico_subset_Icc_self

private lemma integral_indicator_Ico_sq_sub {a b : ℝ} (hab : a ≤ b) (μ : ℝ) :
    (∫ x : ℝ, (Set.Ico a b).indicator (fun x : ℝ ↦ (x - μ) ^ 2) x) =
      ((b - μ) ^ 3 - (a - μ) ^ 3) / 3 := by
  rw [MeasureTheory.integral_indicator measurableSet_Ico,
    MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ 2) μ, integral_pow]
  norm_num

/-- **Discrete bathtub / uniformization inequality on subsets**: if `z : ι → ℤ` takes each integer
value at most `M` times on `s : Finset ι` (`1 ≤ M`), then for every center `μ : ℝ`,
`|s| * ((|s| / M)^2 - 1) / 12 ≤ ∑ i ∈ s, (z i - μ)^2`. -/
theorem mul_div_twelve_le_sum_sq_sub_of_fiber_le {ι : Type*} (s : Finset ι) (z : ι → ℤ)
    {M : ℕ} (hM : 1 ≤ M) (hfiber : ∀ c : ℤ, (s.filter fun i ↦ z i = c).card ≤ M) (μ : ℝ) :
    (s.card : ℝ) * (((s.card : ℝ) / (M : ℝ)) ^ 2 - 1) / 12 ≤
      ∑ i ∈ s, ((z i : ℝ) - μ) ^ 2 := by
  classical
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  set N : ℝ := (s.card : ℝ)
  set L : ℝ := N / (M : ℝ)
  have hL_nonneg : 0 ≤ L := div_nonneg (Nat.cast_nonneg _) hM_pos.le
  let unitIco (i : ι) : Set ℝ := Set.Ico ((z i : ℝ) - 1 / 2) ((z i : ℝ) + 1 / 2)
  let boxIco : Set ℝ := Set.Ico (μ - L / 2) (μ + L / 2)
  let h : ℝ → ℝ := fun x ↦ ∑ i ∈ s, (unitIco i).indicator (fun _ ↦ (1 : ℝ)) x
  let g : ℝ → ℝ := fun x ↦ (M : ℝ) * boxIco.indicator (fun _ ↦ (1 : ℝ)) x
  have hh_nonneg : ∀ x : ℝ, 0 ≤ h x := fun x ↦
    Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) x
  have hh_le : ∀ x : ℝ, h x ≤ (M : ℝ) := by
    intro x
    let T : Finset ι := s.filter fun i ↦ x ∈ unitIco i
    have hh_eq : h x = (T.card : ℝ) := by
      simp only [h, T, Set.indicator, Finset.sum_boole]
    rw [hh_eq]
    rcases T.eq_empty_or_nonempty with hT | ⟨i₀, hi₀⟩
    · simp [hT]
    · have hT_sub : T ⊆ s.filter fun i ↦ z i = z i₀ := by
        intro i hi
        obtain ⟨his, hxi⟩ := Finset.mem_filter.mp hi
        obtain ⟨_, hxi₀⟩ := Finset.mem_filter.mp hi₀
        obtain ⟨hlo_i, hhi_i⟩ := Set.mem_Ico.mp hxi
        obtain ⟨hlo_0, hhi_0⟩ := Set.mem_Ico.mp hxi₀
        have hlt1 : ((z i - z i₀ : ℤ) : ℝ) < 1 := by push_cast; linarith
        have hgt1 : (-1 : ℝ) < ((z i - z i₀ : ℤ) : ℝ) := by push_cast; linarith
        have hlt1_int : z i - z i₀ < 1 := by exact_mod_cast hlt1
        have hgt1_int : -1 < z i - z i₀ := by exact_mod_cast hgt1
        exact Finset.mem_filter.mpr ⟨his, by omega⟩
      exact_mod_cast (Finset.card_le_card hT_sub).trans (hfiber (z i₀))
  let F : ℝ → ℝ := fun x ↦ (h x - g x) * ((x - μ) ^ 2 - (L / 2) ^ 2)
  have hF_nonneg : ∀ x : ℝ, 0 ≤ F x := by
    intro x
    by_cases hx : x ∈ boxIco
    · have hg_eq : g x = (M : ℝ) := by simp [g, Set.indicator_of_mem hx]
      obtain ⟨hxlo, hxhi⟩ := Set.mem_Ico.mp hx
      have hsq : (x - μ) ^ 2 - (L / 2) ^ 2 ≤ 0 := by nlinarith
      have hdiff : h x - g x ≤ 0 := by linarith [hh_le x]
      exact mul_nonneg_of_nonpos_of_nonpos hdiff hsq
    · have hg_eq : g x = 0 := by simp [g, Set.indicator_of_notMem hx]
      have hx_out : x < μ - L / 2 ∨ μ + L / 2 ≤ x := by
        rw [Set.mem_Ico, not_and_or, not_le, not_lt] at hx
        exact hx
      have hsq : 0 ≤ (x - μ) ^ 2 - (L / 2) ^ 2 := by
        rcases hx_out with hlt | hge <;> nlinarith
      have hdiff : 0 ≤ h x - g x := by linarith [hh_nonneg x]
      exact mul_nonneg hdiff hsq
  let hSq : ℝ → ℝ := fun x ↦ ∑ i ∈ s, (unitIco i).indicator (fun t ↦ (t - μ) ^ 2) x
  let gSq : ℝ → ℝ := fun x ↦ (M : ℝ) * boxIco.indicator (fun t ↦ (t - μ) ^ 2) x
  have hF_expand : ∀ x : ℝ, F x = (hSq x - gSq x) - (L / 2) ^ 2 * (h x - g x) := by
    intro x
    have hhSq : h x * (x - μ) ^ 2 = hSq x := by
      simp only [h, hSq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hxi : x ∈ unitIco i <;> simp [hxi]
    have hgSq : g x * (x - μ) ^ 2 = gSq x := by
      by_cases hxb : x ∈ boxIco <;> simp [g, gSq, hxb]
    calc F x = h x * (x - μ) ^ 2 - g x * (x - μ) ^ 2 - (L / 2) ^ 2 * (h x - g x) := by ring
      _ = (hSq x - gSq x) - (L / 2) ^ 2 * (h x - g x) := by rw [hhSq, hgSq]
  have hint_hSq : MeasureTheory.Integrable hSq :=
    MeasureTheory.integrable_finsetSum s fun i _ ↦ integrable_indicator_Ico_sq_sub _ _ μ
  have hint_gSq : MeasureTheory.Integrable gSq :=
    (integrable_indicator_Ico_sq_sub _ _ μ).const_mul (M : ℝ)
  have hint_h : MeasureTheory.Integrable h :=
    MeasureTheory.integrable_finsetSum s fun i _ ↦ integrable_indicator_Ico_one _ _
  have hint_g : MeasureTheory.Integrable g :=
    (integrable_indicator_Ico_one _ _).const_mul (M : ℝ)
  have hint_nonneg : 0 ≤ ∫ x : ℝ, F x := MeasureTheory.integral_nonneg hF_nonneg
  have hint_eval : (∫ x : ℝ, F x) =
      ((∑ i ∈ s, ((z i : ℝ) - μ) ^ 2) + N / 12 - (M : ℝ) * (L ^ 3 / 12)) -
        (L / 2) ^ 2 * (N - (M : ℝ) * L) := by
    have hint1 : MeasureTheory.Integrable (fun x ↦ hSq x - gSq x) := hint_hSq.sub hint_gSq
    have hint2 : MeasureTheory.Integrable (fun x ↦ (L / 2) ^ 2 * (h x - g x)) :=
      (hint_h.sub hint_g).const_mul _
    simp_rw [hF_expand]
    rw [MeasureTheory.integral_sub hint1 hint2, MeasureTheory.integral_sub hint_hSq hint_gSq,
      MeasureTheory.integral_const_mul ((L / 2) ^ 2), MeasureTheory.integral_sub hint_h hint_g]
    have val_hSq : (∫ x : ℝ, hSq x) = (∑ i ∈ s, ((z i : ℝ) - μ) ^ 2) + N / 12 := by
      dsimp only [hSq]
      rw [MeasureTheory.integral_finsetSum s fun i _ ↦ integrable_indicator_Ico_sq_sub _ _ μ]
      have hterm : ∀ i : ι,
          (∫ x : ℝ, (unitIco i).indicator (fun t ↦ (t - μ) ^ 2) x) =
            ((z i : ℝ) - μ) ^ 2 + 1 / 12 := fun i ↦ by
        rw [integral_indicator_Ico_sq_sub (by linarith) μ]
        ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul]
      ring
    have val_gSq : (∫ x : ℝ, gSq x) = (M : ℝ) * (L ^ 3 / 12) := by
      dsimp only [gSq]
      rw [MeasureTheory.integral_const_mul,
        integral_indicator_Ico_sq_sub (by linarith : μ - L / 2 ≤ μ + L / 2) μ]
      ring
    have val_h : (∫ x : ℝ, h x) = N := by
      dsimp only [h]
      rw [MeasureTheory.integral_finsetSum s fun i _ ↦ integrable_indicator_Ico_one _ _]
      have hterm : ∀ i : ι,
          (∫ x : ℝ, (unitIco i).indicator (fun _ ↦ (1 : ℝ)) x) = 1 := fun i ↦ by
        rw [integral_indicator_Ico_one (by linarith)]
        ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, nsmul_eq_mul, mul_one]
    have val_g : (∫ x : ℝ, g x) = (M : ℝ) * L := by
      dsimp only [g]
      rw [MeasureTheory.integral_const_mul,
        integral_indicator_Ico_one (by linarith : μ - L / 2 ≤ μ + L / 2)]
      ring
    rw [val_hSq, val_gSq, val_h, val_g]
  rw [hint_eval] at hint_nonneg
  have hML : (M : ℝ) * L = N := mul_div_cancel₀ N hM_ne
  have hML3 : (M : ℝ) * (L ^ 3 / 12) = N * L ^ 2 / 12 := by
    calc (M : ℝ) * (L ^ 3 / 12) = ((M : ℝ) * L) * L ^ 2 / 12 := by ring
      _ = N * L ^ 2 / 12 := by rw [hML]
  rw [hML, hML3] at hint_nonneg
  linarith

/-- **Discrete bathtub / uniformization variance lower bound**: if `z : ι → ℤ` on a nonempty
finite index type `ι` has all fibers of size at most `M` (`1 ≤ M`), then the empirical variance of
`z` is at least `((|ι| / M)^2 - 1) / 12`. -/
theorem div_twelve_le_mean_sq_sub_of_fiber_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → ℤ) {M : ℕ} (hM : 1 ≤ M)
    (hfiber : ∀ c : ℤ, (Finset.univ.filter fun i : ι ↦ z i = c).card ≤ M) :
    (((Fintype.card ι : ℝ) / (M : ℝ)) ^ 2 - 1) / 12 ≤
      (∑ i : ι, ((z i : ℝ) - (∑ j : ι, (z j : ℝ)) / (Fintype.card ι : ℝ)) ^ 2) /
        (Fintype.card ι : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀ hcard_pos]
  have hsub := mul_div_twelve_le_sum_sq_sub_of_fiber_le Finset.univ z hM hfiber
    ((∑ j : ι, (z j : ℝ)) / (Fintype.card ι : ℝ))
  rw [Finset.card_univ] at hsub
  linarith

end Bathtub

/-! ### Ordered Sum and Disjoint-Difference Fiber Bounds -/

/-- For an additive $B_k[g]$ subset `A : Finset ℤ`, every integer sum `c` has at most `g * k!`
ordered `k`-tuples in `Fin k → ↥A`. -/
theorem card_sum_fiber_le_of_isAddSidonOfOrder {k g : ℕ} {A : Finset ℤ}
    (hSidon : Set.IsAddSidonOfOrder (A : Set ℤ) k g) (c : ℤ) :
    (Finset.univ.filter fun x : Fin k → ↥A ↦ ∑ i, (x i : ℤ) = c).card ≤ g * k.factorial := by
  calc (Finset.univ.filter fun x : Fin k → ↥A ↦ ∑ i, (x i : ℤ) = c).card
      ≤ ((Fintype.piFinset fun _ : Fin k ↦ A).filter fun a ↦ ∑ i, a i = c).card := by
        refine Finset.card_le_card_of_injOn (fun (x : Fin k → ↥A) i ↦ (x i : ℤ))
          (fun x hx ↦ ?_) (fun x _ y _ hxy ↦ funext fun i ↦ Subtype.ext (congrFun hxy i))
        rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
        exact ⟨Fintype.mem_piFinset.mpr fun i ↦ (x i).2, hx.2⟩
    _ = A.addRepCount k c := (Finset.addRepCount_eq_card_filter k A c).symm
    _ ≤ g * k.factorial := Finset.addRepCount_le_mul_factorial_of_isAddSidonOfOrder hSidon c

private lemma card_filter_ofFn_multiset_eq_le_factorial {m : ℕ} (A : Finset ℤ)
    (m₀ : Multiset ℤ) (hm₀ : m₀.card = m) :
    (Finset.univ.filter fun u : Fin m → ↥A ↦
      (List.ofFn (fun i ↦ (u i : ℤ)) : Multiset ℤ) = m₀).card ≤ m.factorial := by
  let l : List ℤ := Quotient.out m₀
  have hl_coe : (l : Multiset ℤ) = m₀ := Quotient.out_eq m₀
  have hl_len : l.length = m := by simpa [hm₀] using congrArg Multiset.card hl_coe
  calc (Finset.univ.filter fun u : Fin m → ↥A ↦
          (List.ofFn (fun i ↦ (u i : ℤ)) : Multiset ℤ) = m₀).card
      ≤ l.permutations.toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun u : Fin m → ↥A ↦ List.ofFn fun i ↦ (u i : ℤ))
          (fun u hu ↦ ?_) (fun u _ v _ huv ↦ ?_)
        · rw [Finset.mem_coe, Finset.mem_filter] at hu
          rw [Finset.mem_coe, List.mem_toFinset, List.mem_permutations, ← Multiset.coe_eq_coe,
            hl_coe]
          exact hu.2
        · have hfn := List.ofFn_injective huv
          exact funext fun i ↦ Subtype.ext (congrFun hfn i)
    _ ≤ l.permutations.length := List.toFinset_card_le _
    _ = m.factorial := by rw [List.length_permutations, hl_len]

/-- For an additive $B_k[1]$ subset `A : Finset ℤ`, every integer `c` has at most
`((k + 1) / 2)! * (k / 2)!` disjoint tuple pairs `(a, b)` with `∑ a_i - ∑ b_j = c`. -/
theorem card_disjoint_diff_fiber_le_of_isAddSidonOfOrder {k : ℕ} {A : Finset ℤ}
    (hSidon : Set.IsAddSidonOfOrder (A : Set ℤ) k 1) (c : ℤ) :
    (Finset.univ.filter fun ab : (Fin ((k + 1) / 2) → ↥A) × (Fin (k / 2) → ↥A) ↦
      (∀ i j, ab.1 i ≠ ab.2 j) ∧ (∑ i, (ab.1 i : ℤ)) - (∑ j, (ab.2 j : ℤ)) = c).card ≤
        ((k + 1) / 2).factorial * (k / 2).factorial := by
  set p := (k + 1) / 2
  set q := k / 2
  have hpq : p + q = k := ceil_half_add_floor_half k
  set S := Finset.univ.filter fun ab : (Fin p → ↥A) × (Fin q → ↥A) ↦
    (∀ i j, ab.1 i ≠ ab.2 j) ∧ (∑ i, (ab.1 i : ℤ)) - (∑ j, (ab.2 j : ℤ)) = c
  rcases S.eq_empty_or_nonempty with hS | ⟨ab₀, hab₀⟩
  · simp [hS]
  · let M₁ : (Fin p → ↥A) → Multiset ℤ := fun u ↦ (List.ofFn fun i ↦ (u i : ℤ))
    let M₂ : (Fin q → ↥A) → Multiset ℤ := fun v ↦ (List.ofFn fun j ↦ (v j : ℤ))
    have hM₁_card : ∀ u, (M₁ u).card = p := fun u ↦ by simp [M₁]
    have hM₂_card : ∀ v, (M₂ v).card = q := fun v ↦ by simp [M₂]
    have hM₁_sum : ∀ u, (M₁ u).sum = ∑ i, (u i : ℤ) := fun u ↦ by simp [M₁, List.sum_ofFn]
    have hM₂_sum : ∀ v, (M₂ v).sum = ∑ j, (v j : ℤ) := fun v ↦ by simp [M₂, List.sum_ofFn]
    have hM₁_mem : ∀ u x, x ∈ M₁ u → x ∈ (A : Set ℤ) := by
      intro u x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hx)
      exact Finset.mem_coe.mpr (u i).2
    have hM₂_mem : ∀ v x, x ∈ M₂ v → x ∈ (A : Set ℤ) := by
      intro v x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hx)
      exact Finset.mem_coe.mpr (v j).2
    have hsame : ∀ ab ∈ S, M₁ ab.1 = M₁ ab₀.1 ∧ M₂ ab.2 = M₂ ab₀.2 := by
      intro ab hab
      obtain ⟨_, ⟨hdisj, hdiff⟩⟩ := Finset.mem_filter.mp hab
      obtain ⟨_, ⟨_, hdiff₀⟩⟩ := Finset.mem_filter.mp hab₀
      have hsum_eq : (M₁ ab.1 + M₂ ab₀.2).sum = (M₁ ab₀.1 + M₂ ab.2).sum := by
        rw [Multiset.sum_add, Multiset.sum_add, hM₁_sum, hM₂_sum, hM₁_sum, hM₂_sum]
        omega
      let s₁ : Sym ℤ k := ⟨M₁ ab.1 + M₂ ab₀.2, by rw [Multiset.card_add, hM₁_card, hM₂_card, hpq]⟩
      let s₂ : Sym ℤ k := ⟨M₁ ab₀.1 + M₂ ab.2, by rw [Multiset.card_add, hM₁_card, hM₂_card, hpq]⟩
      have hs₁ : (∀ x ∈ s₁, x ∈ (A : Set ℤ)) ∧
          (s₁ : Multiset ℤ).sum = (M₁ ab.1 + M₂ ab₀.2).sum := by
        refine ⟨fun x hx ↦ ?_, rfl⟩
        rcases Multiset.mem_add.mp hx with hx1 | hx2
        · exact hM₁_mem ab.1 x hx1
        · exact hM₂_mem ab₀.2 x hx2
      have hs₂ : (∀ x ∈ s₂, x ∈ (A : Set ℤ)) ∧
          (s₂ : Multiset ℤ).sum = (M₁ ab.1 + M₂ ab₀.2).sum := by
        refine ⟨fun x hx ↦ ?_, hsum_eq.symm⟩
        rcases Multiset.mem_add.mp hx with hx1 | hx2
        · exact hM₁_mem ab₀.1 x hx1
        · exact hM₂_mem ab.2 x hx2
      have hcard_pair : ({s₁, s₂} : Finset (Sym ℤ k)).card ≤ 1 :=
        hSidon (M₁ ab.1 + M₂ ab₀.2).sum {s₁, s₂} fun s hs ↦ by
          rcases Finset.mem_insert.mp hs with rfl | hs'
          · exact hs₁
          · rw [Finset.mem_singleton.mp hs']; exact hs₂
      have hs_eq : s₁ = s₂ := by
        by_contra hne
        have h2 : ({s₁, s₂} : Finset (Sym ℤ k)).card = 2 := Finset.card_pair hne
        omega
      have hmult_eq : M₁ ab.1 + M₂ ab₀.2 = M₁ ab₀.1 + M₂ ab.2 := congrArg Sym.toMultiset hs_eq
      have hle : M₁ ab.1 ≤ M₁ ab₀.1 := by
        rw [Multiset.le_iff_count]
        intro x
        by_cases hx : x ∈ M₁ ab.1
        · have hx_not : x ∉ M₂ ab.2 := by
            intro hx2
            obtain ⟨i, hi⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hx)
            obtain ⟨j, hj⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hx2)
            exact hdisj i j (Subtype.ext (hi.trans hj.symm))
          have hcnt0 : Multiset.count x (M₂ ab.2) = 0 := Multiset.count_eq_zero.mpr hx_not
          have hcnt_eq := congrArg (Multiset.count x) hmult_eq
          rw [Multiset.count_add, Multiset.count_add, hcnt0, add_zero] at hcnt_eq
          omega
        · rw [Multiset.count_eq_zero.mpr hx]
          exact Nat.zero_le _
      obtain ⟨d, hd⟩ := Multiset.le_iff_exists_add.mp hle
      have hd_card : d.card = 0 := by
        have hc := congrArg Multiset.card hd
        rw [Multiset.card_add, hM₁_card, hM₁_card] at hc
        omega
      have hM₁_eq : M₁ ab.1 = M₁ ab₀.1 := by
        rw [hd, Multiset.card_eq_zero.mp hd_card, add_zero]
      have hM₂_eq : M₂ ab.2 = M₂ ab₀.2 := by
        rw [hM₁_eq] at hmult_eq
        exact (add_left_cancel hmult_eq).symm
      exact ⟨hM₁_eq, hM₂_eq⟩
    have hS_sub : S ⊆
        (Finset.univ.filter fun u : Fin p → ↥A ↦ M₁ u = M₁ ab₀.1) ×ˢ
          (Finset.univ.filter fun v : Fin q → ↥A ↦ M₂ v = M₂ ab₀.2) := by
      intro ab hab
      obtain ⟨h1, h2⟩ := hsame ab hab
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
    calc S.card
        ≤ ((Finset.univ.filter fun u : Fin p → ↥A ↦ M₁ u = M₁ ab₀.1) ×ˢ
            (Finset.univ.filter fun v : Fin q → ↥A ↦ M₂ v = M₂ ab₀.2)).card :=
          Finset.card_le_card hS_sub
      _ = (Finset.univ.filter fun u : Fin p → ↥A ↦ M₁ u = M₁ ab₀.1).card *
            (Finset.univ.filter fun v : Fin q → ↥A ↦ M₂ v = M₂ ab₀.2).card :=
          Finset.card_product _ _
      _ ≤ p.factorial * q.factorial :=
          Nat.mul_le_mul (card_filter_ofFn_multiset_eq_le_factorial A (M₁ ab₀.1) (hM₁_card _))
            (card_filter_ofFn_multiset_eq_le_factorial A (M₂ ab₀.2) (hM₂_card _))

/-- The number of tuple pairs `(a, b) : (Fin ((k + 1) / 2) → ↥A) × (Fin (k / 2) → ↥A)` sharing a
common value `a i = b j` is at most `((k + 1) / 2) * (k / 2) * |A|^(k - 1)` for `1 ≤ k`. -/
theorem card_overlap_pairs_le {k : ℕ} (hk : 1 ≤ k) (A : Finset ℤ) :
    (Finset.univ.filter fun ab : (Fin ((k + 1) / 2) → ↥A) × (Fin (k / 2) → ↥A) ↦
      ∃ i j, ab.1 i = ab.2 j).card ≤
        ((k + 1) / 2) * (k / 2) * A.card ^ (k - 1) := by
  classical
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk) with ⟨m, rfl⟩
  rw [Nat.succ_sub_one]
  set p := (m + 1 + 1) / 2
  set q := (m + 1) / 2
  have hpq : p + q = m + 1 := ceil_half_add_floor_half (m + 1)
  have hsub_union :
      (Finset.univ.filter fun ab : (Fin p → ↥A) × (Fin q → ↥A) ↦ ∃ i j, ab.1 i = ab.2 j) ⊆
        (Finset.univ : Finset (Fin p × Fin q)).biUnion fun ij ↦
          Finset.univ.filter fun ab : (Fin p → ↥A) × (Fin q → ↥A) ↦ ab.1 ij.1 = ab.2 ij.2 := by
    intro ab hab
    obtain ⟨_, ⟨i, j, hij⟩⟩ := Finset.mem_filter.mp hab
    exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
  have hpair_le : ∀ ij : Fin p × Fin q,
      (Finset.univ.filter fun ab : (Fin p → ↥A) × (Fin q → ↥A) ↦ ab.1 ij.1 = ab.2 ij.2).card ≤
        A.card ^ m := by
    intro ⟨i₀, j₀⟩
    have hq_pos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (Fin.pos j₀).ne'
    have hcard_compl : Fintype.card {j : Fin q // j ≠ j₀} = q - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq j₀, Fintype.card_fin]
    have htarget : Fintype.card ((Fin p → ↥A) × ({j : Fin q // j ≠ j₀} → ↥A)) = A.card ^ m := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe,
        Fintype.card_fin, hcard_compl, ← pow_add]
      congr 1
      omega
    rw [← htarget, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn
      (fun ab : (Fin p → ↥A) × (Fin q → ↥A) ↦ (ab.1, fun j : {j : Fin q // j ≠ j₀} ↦ ab.2 j.1))
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
      (fun ab₁ hab₁ ab₂ hab₂ heq ↦ ?_)
    rw [Finset.mem_coe, Finset.mem_filter] at hab₁ hab₂
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    refine Prod.ext h1 (funext fun j ↦ ?_)
    by_cases hj : j = j₀
    · rw [hj, ← hab₁.2, ← hab₂.2, h1]
    · exact congrFun h2 ⟨j, hj⟩
  calc (Finset.univ.filter fun ab : (Fin p → ↥A) × (Fin q → ↥A) ↦ ∃ i j, ab.1 i = ab.2 j).card
      ≤ ((Finset.univ : Finset (Fin p × Fin q)).biUnion fun ij ↦
          Finset.univ.filter fun ab : (Fin p → ↥A) × (Fin q → ↥A) ↦
            ab.1 ij.1 = ab.2 ij.2).card := Finset.card_le_card hsub_union
    _ ≤ ∑ ij : Fin p × Fin q,
          (Finset.univ.filter fun ab : (Fin p → ↥A) × (Fin q → ↥A) ↦
            ab.1 ij.1 = ab.2 ij.2).card := Finset.card_biUnion_le
    _ ≤ ∑ _ij : Fin p × Fin q, A.card ^ m := Finset.sum_le_sum fun ij _ ↦ hpair_le ij
    _ = p * q * A.card ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, smul_eq_mul]

/-! ### Disjoint-Support Multiset Pairs -/

/-- The finite set of pairs `(M₁, M₂) : Sym ↥A p × Sym ↥A q` whose underlying supports in `↥A`
are disjoint. -/
noncomputable def disjointMultisetPairs (A : Finset ℤ) (p q : ℕ) :
    Finset (Sym ↥A p × Sym ↥A q) :=
  let _ := Classical.propDecidable
  (Finset.univ ×ˢ Finset.univ).filter fun M : Sym ↥A p × Sym ↥A q ↦
    Disjoint (M.1 : Multiset ↥A).toFinset (M.2 : Multiset ↥A).toFinset

/-- Definitional equality unfolding `disjointMultisetPairs`. -/
theorem disjointMultisetPairs_def (A : Finset ℤ) (p q : ℕ) :
    disjointMultisetPairs A p q =
      (let _ := Classical.propDecidable
       (Finset.univ ×ˢ Finset.univ).filter fun M : Sym ↥A p × Sym ↥A q ↦
         Disjoint (M.1 : Multiset ↥A).toFinset (M.2 : Multiset ↥A).toFinset) := by
  rfl

/-- Membership characterization for `disjointMultisetPairs A p q`. -/
@[simp, grind =]
theorem mem_disjointMultisetPairs {A : Finset ℤ} {p q : ℕ} {M : Sym ↥A p × Sym ↥A q} :
    M ∈ disjointMultisetPairs A p q ↔
      Disjoint (M.1 : Multiset ↥A).toFinset (M.2 : Multiset ↥A).toFinset := by
  classical
  simp [disjointMultisetPairs_def]

/-- Signed integer difference `∑ M₁ - ∑ M₂` of a pair `(M₁, M₂) : Sym ↥A p × Sym ↥A q`. -/
def disjointMultisetPairDiff {A : Finset ℤ} {p q : ℕ} (M : Sym ↥A p × Sym ↥A q) : ℤ :=
  ((M.1 : Multiset ↥A).map Subtype.val).sum - ((M.2 : Multiset ↥A).map Subtype.val).sum

/-- Definitional equality unfolding `disjointMultisetPairDiff`. -/
theorem disjointMultisetPairDiff_def {A : Finset ℤ} {p q : ℕ} (M : Sym ↥A p × Sym ↥A q) :
    disjointMultisetPairDiff M =
      ((M.1 : Multiset ↥A).map Subtype.val).sum - ((M.2 : Multiset ↥A).map Subtype.val).sum := by
  rfl

/-- For an additive $B_k[1]$ set `A` with `p + q = k`, the difference map `disjointMultisetPairDiff`
is injective on `disjointMultisetPairs A p q`. -/
theorem injOn_disjointMultisetPairDiff {k p q : ℕ} (hpq : p + q = k)
    {A : Finset ℤ} (hSidon : Set.IsAddSidonOfOrder (A : Set ℤ) k 1) :
    (disjointMultisetPairs A p q : Set (Sym ↥A p × Sym ↥A q)).InjOn
      disjointMultisetPairDiff := by
  intro M₁ hM₁ M₂ hM₂ hdiff
  rw [Finset.mem_coe, mem_disjointMultisetPairs] at hM₁ hM₂
  let u₁ : Multiset ℤ := (M₁.1 : Multiset ↥A).map Subtype.val
  let v₁ : Multiset ℤ := (M₁.2 : Multiset ↥A).map Subtype.val
  let u₂ : Multiset ℤ := (M₂.1 : Multiset ↥A).map Subtype.val
  let v₂ : Multiset ℤ := (M₂.2 : Multiset ↥A).map Subtype.val
  have hsum_eq : (u₁ + v₂).sum = (u₂ + v₁).sum := by
    rw [Multiset.sum_add, Multiset.sum_add]
    change u₁.sum - v₁.sum = u₂.sum - v₂.sum at hdiff
    omega
  let s₁ : Sym ℤ k := ⟨u₁ + v₂, by simp [u₁, v₂, Sym.card_coe, hpq]⟩
  let s₂ : Sym ℤ k := ⟨u₂ + v₁, by simp [u₂, v₁, Sym.card_coe, hpq]⟩
  have hs₁ : (∀ z ∈ s₁, z ∈ (A : Set ℤ)) ∧ (s₁ : Multiset ℤ).sum = (u₁ + v₂).sum := by
    refine ⟨fun z hz ↦ ?_, rfl⟩
    rcases Multiset.mem_add.mp hz with hz1 | hz2
    · obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hz1; exact Finset.mem_coe.mpr a.2
    · obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hz2; exact Finset.mem_coe.mpr b.2
  have hs₂ : (∀ z ∈ s₂, z ∈ (A : Set ℤ)) ∧ (s₂ : Multiset ℤ).sum = (u₁ + v₂).sum := by
    refine ⟨fun z hz ↦ ?_, hsum_eq.symm⟩
    rcases Multiset.mem_add.mp hz with hz1 | hz2
    · obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hz1; exact Finset.mem_coe.mpr a.2
    · obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hz2; exact Finset.mem_coe.mpr b.2
  have hcard_pair : ({s₁, s₂} : Finset (Sym ℤ k)).card ≤ 1 :=
    hSidon (u₁ + v₂).sum {s₁, s₂} fun s hs ↦ by
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact hs₁
      · rw [Finset.mem_singleton.mp hs']; exact hs₂
  have hs_eq : s₁ = s₂ := by
    by_contra hne
    have h2 : ({s₁, s₂} : Finset (Sym ℤ k)).card = 2 := Finset.card_pair hne
    omega
  have hmult_eq : u₁ + v₂ = u₂ + v₁ := congrArg Sym.toMultiset hs_eq
  have hle : u₁ ≤ u₂ := by
    rw [Multiset.le_iff_count]
    intro z
    by_cases hz : z ∈ u₁
    · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz
      have ha_not : a ∉ (M₁.2 : Multiset ↥A).toFinset :=
        Finset.disjoint_left.mp hM₁ (Multiset.mem_toFinset.mpr ha)
      have hz_not : (a : ℤ) ∉ v₁ := by
        intro hzv
        obtain ⟨b, hb, hba⟩ := Multiset.mem_map.mp hzv
        exact ha_not (Multiset.mem_toFinset.mpr ((Subtype.ext hba) ▸ hb))
      have hcnt0 : Multiset.count (a : ℤ) v₁ = 0 := Multiset.count_eq_zero.mpr hz_not
      have hcnt_eq := congrArg (Multiset.count (a : ℤ)) hmult_eq
      rw [Multiset.count_add, Multiset.count_add, hcnt0, add_zero] at hcnt_eq
      omega
    · rw [Multiset.count_eq_zero.mpr hz]
      exact Nat.zero_le _
  obtain ⟨d, hd⟩ := Multiset.le_iff_exists_add.mp hle
  have hd_card : d.card = 0 := by
    have hc := congrArg Multiset.card hd
    dsimp only [u₁, u₂] at hc
    rw [Multiset.card_add, Multiset.card_map, Multiset.card_map, Sym.card_coe, Sym.card_coe] at hc
    omega
  have hu_eq : u₁ = u₂ := by rw [hd, Multiset.card_eq_zero.mp hd_card, add_zero]
  have hv_eq : v₁ = v₂ := (add_left_cancel (hu_eq ▸ hmult_eq)).symm
  have h1 : M₁.1 = M₂.1 := Sym.ext (Multiset.map_injective Subtype.val_injective hu_eq)
  have h2 : M₁.2 = M₂.2 := Sym.ext (Multiset.map_injective Subtype.val_injective hv_eq)
  exact Prod.ext h1 h2

/-- For an additive $B_k[1]$ subset `A ⊆ {1, ..., n}` (`1 ≤ k`, `1 ≤ n`) with `p + q = k`,
`(disjointMultisetPairs A p q).card ≤ k * n`. -/
theorem card_disjointMultisetPairs_le {k p q n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hpq : p + q = k) {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (n : ℤ))
    (hSidon : Set.IsAddSidonOfOrder (A : Set ℤ) k 1) :
    (disjointMultisetPairs A p q).card ≤ k * n := by
  let I : Finset ℤ := Finset.Icc ((p : ℤ) - (q : ℤ) * (n : ℤ)) ((p : ℤ) * (n : ℤ) - (q : ℤ))
  have himg : (disjointMultisetPairs A p q).image disjointMultisetPairDiff ⊆ I := by
    intro c hc
    obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.mem_Icc]
    have hp_lo : (p : ℤ) ≤ ((M.1 : Multiset ↥A).map Subtype.val).sum := by
      have h := Multiset.card_nsmul_le_sum (s := (M.1 : Multiset ↥A).map Subtype.val)
        (a := (1 : ℤ)) fun z hz ↦ by
          obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hz
          exact (Finset.mem_Icc.mp (hA a.2)).1
      simpa [Sym.card_coe] using h
    have hp_hi : ((M.1 : Multiset ↥A).map Subtype.val).sum ≤ (p : ℤ) * (n : ℤ) := by
      have h := Multiset.sum_le_card_nsmul ((M.1 : Multiset ↥A).map Subtype.val) (n : ℤ)
        fun z hz ↦ by
          obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hz
          exact (Finset.mem_Icc.mp (hA a.2)).2
      simpa [Sym.card_coe, nsmul_eq_mul] using h
    have hq_lo : (q : ℤ) ≤ ((M.2 : Multiset ↥A).map Subtype.val).sum := by
      have h := Multiset.card_nsmul_le_sum (s := (M.2 : Multiset ↥A).map Subtype.val)
        (a := (1 : ℤ)) fun z hz ↦ by
          obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hz
          exact (Finset.mem_Icc.mp (hA b.2)).1
      simpa [Sym.card_coe] using h
    have hq_hi : ((M.2 : Multiset ↥A).map Subtype.val).sum ≤ (q : ℤ) * (n : ℤ) := by
      have h := Multiset.sum_le_card_nsmul ((M.2 : Multiset ↥A).map Subtype.val) (n : ℤ)
        fun z hz ↦ by
          obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hz
          exact (Finset.mem_Icc.mp (hA b.2)).2
      simpa [Sym.card_coe, nsmul_eq_mul] using h
    change (p : ℤ) - (q : ℤ) * (n : ℤ) ≤
        ((M.1 : Multiset ↥A).map Subtype.val).sum - ((M.2 : Multiset ↥A).map Subtype.val).sum ∧
      ((M.1 : Multiset ↥A).map Subtype.val).sum - ((M.2 : Multiset ↥A).map Subtype.val).sum ≤
        (p : ℤ) * (n : ℤ) - (q : ℤ)
    omega
  have hI_card : I.card ≤ k * n := by
    rw [Int.card_Icc]
    have hk_eq : (p : ℤ) + (q : ℤ) = (k : ℤ) := by exact_mod_cast hpq
    have hk1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have hn1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have hle : ((p : ℤ) * (n : ℤ) - (q : ℤ) + 1 - ((p : ℤ) - (q : ℤ) * (n : ℤ))) ≤
        (k : ℤ) * (n : ℤ) := by nlinarith
    omega
  calc (disjointMultisetPairs A p q).card
      = ((disjointMultisetPairs A p q).image disjointMultisetPairDiff).card :=
        (Finset.card_image_of_injOn (injOn_disjointMultisetPairDiff hpq hSidon)).symm
    _ ≤ I.card := Finset.card_le_card himg
    _ ≤ k * n := hI_card

/-- Binomial-product lower bound on `disjointMultisetPairs A p q`:
`(A.card + p - 1).choose p * (A.card - p + q - 1).choose q ≤ (disjointMultisetPairs A p q).card`. -/
theorem card_disjointMultisetPairs_ge_choose_mul_choose (A : Finset ℤ) (p q : ℕ) :
    (A.card + p - 1).choose p * (A.card - p + q - 1).choose q ≤
      (disjointMultisetPairs A p q).card := by
  classical
  let complFin : Sym ↥A p → Finset ↥A := fun M₁ ↦ Finset.univ \ (M₁ : Multiset ↥A).toFinset
  let S : Finset (Σ M₁ : Sym ↥A p, Sym ↥(complFin M₁) q) :=
    (Finset.univ : Finset (Sym ↥A p)).sigma fun M₁ ↦ Finset.univ
  have hinj : (S : Set (Σ M₁ : Sym ↥A p, Sym ↥(complFin M₁) q)).InjOn
      (fun x ↦ (x.1, Sym.map Subtype.val x.2)) := by
    rintro ⟨M₁, M₂⟩ _ ⟨M₁', M₂'⟩ _ h
    obtain ⟨rfl, h2⟩ := Prod.ext_iff.mp h
    exact Sigma.ext rfl (heq_of_eq (Sym.map_injective Subtype.val_injective q h2))
  have hmap : ∀ x ∈ S, (x.1, Sym.map Subtype.val x.2) ∈ disjointMultisetPairs A p q := by
    rintro ⟨M₁, M₂⟩ _
    rw [mem_disjointMultisetPairs, Finset.disjoint_left]
    intro a ha ha2
    obtain ⟨b, _, rfl⟩ := Sym.mem_map.mp (Multiset.mem_toFinset.mp ha2)
    exact (Finset.mem_sdiff.mp b.2).2 ha
  have hS_card :
      (A.card + p - 1).choose p * (A.card - p + q - 1).choose q ≤ S.card := by
    rw [Finset.card_sigma]
    have hterm : ∀ M₁ : Sym ↥A p,
        (A.card - p + q - 1).choose q ≤ (Finset.univ : Finset (Sym ↥(complFin M₁) q)).card := by
      intro M₁
      rw [Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_coe]
      have h1 : (M₁ : Multiset ↥A).toFinset.card ≤ p :=
        (Multiset.toFinset_card_le _).trans (by rw [Sym.card_coe])
      have h2 : (complFin M₁).card = A.card - (M₁ : Multiset ↥A).toFinset.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe]
      exact Nat.choose_le_choose q (by omega)
    calc (A.card + p - 1).choose p * (A.card - p + q - 1).choose q
        = (Finset.univ : Finset (Sym ↥A p)).card * (A.card - p + q - 1).choose q := by
          rw [Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_coe]
      _ = ∑ _M₁ : Sym ↥A p, (A.card - p + q - 1).choose q := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ M₁ : Sym ↥A p, (Finset.univ : Finset (Sym ↥(complFin M₁) q)).card :=
          Finset.sum_le_sum fun M₁ _ ↦ hterm M₁
  exact hS_card.trans (Finset.card_le_card_of_injOn _ (fun x hx ↦ hmap x hx) hinj)

end Papers.arxiv_2105_03706
