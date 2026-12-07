module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. Beachy, Mauricio Medina-Bárcenas,
   "The nilpotency of the prime radical of a Goldie module", arXiv:2109.14043,
   https://arxiv.org/abs/2109.14043. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Nilpotent.PrimeRadical
public import PaperLib.RingTheory.OreLocalization.GoldieRing
public import PaperLib.RingTheory.OreLocalization.NonsingularModule.Annihilator
public import PaperLib.RingTheory.OreLocalization.UniformDimension

/-!
# Lanski's Nil Subring Theorem and Lemma 8 for Right Goldie Rings

This module proves Lanski's Lemma 8 and Lanski's Theorem 1 (1969) for right Goldie rings under
standard Lean axioms, together with the prime-radical and nil-right-ideal nilpotency corollaries
used in Section 5 of John A. Beachy and Mauricio Medina-Bárcenas, *"The nilpotency of the prime
radical of a Goldie module"* (`arXiv:2109.14043v2`):

1. **Lanski's Lemma 8 (`not_exists_lanski_seq`, `not_exists_lanski_seq_zero`)**: A right Goldie
   ring admits no sequence `(f_n)` whose cumulative left products `u_n = f_n * ... * f_0` are all
   nonzero while every `(k + 1)`-fold block `f_{j+k} * ... * f_j` annihilates `u_i` on the left
   for all `j ≤ i`.
2. **Lanski's Theorem 1 (`IsRightGoldieRing.exists_pow_list_prod_eq_zero_of_nil`)**: Every
   multiplicatively closed nil subset `N` of a right Goldie ring `S` is nilpotent in the sense
   that there exists `m > 0` such that every `m`-fold product of elements of `N` vanishes.
3. **Corollaries**:
   - `IsRightGoldieRing.isNilpotent_of_nil_rightIdeal`
   - `IsRightGoldieRing.le_primeRadical_of_nil_rightIdeal`
   - `IsRightGoldieRing.list_prod_eq_zero_of_mem_primeRadical`
   - `IsRightGoldieRing.isNilpotent_primeRadical`
-/

public section

namespace Papers.arxiv_2109_14043

universe u v

/-! ### ACC Helper for Right Annihilators -/

section ACCHelpers

variable {S : Type u} [Ring S]

private theorem exists_maximal_rightAnnihilator (hacc : HasRightAnnihilatorACC S)
    {ι : Type v} (P : ι → Prop) (hne : ∃ i, P i) (f : ι → Set S) :
    ∃ i, P i ∧ ∀ j, P j → Ring.rightAnnihilator (f i) ≤ Ring.rightAnnihilator (f j) →
      Ring.rightAnnihilator (f i) = Ring.rightAnnihilator (f j) := by
  have : WellFoundedGT {J : Submodule Sᵐᵒᵖ S // IsRightAnnihilatorIdeal S J} :=
    (hasRightAnnihilatorACC_iff S).mp hacc
  let A : Set {J : Submodule Sᵐᵒᵖ S // IsRightAnnihilatorIdeal S J} :=
    {J | ∃ i, P i ∧ J.1 = Ring.rightAnnihilator (f i)}
  have hAne : A.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨⟨Ring.rightAnnihilator (f i), isRightAnnihilatorIdeal_iff.mpr ⟨f i, rfl⟩⟩, i, hi, rfl⟩
  obtain ⟨M, ⟨i, hi, hMi⟩, hmax⟩ := wellFounded_gt.has_min A hAne
  refine ⟨i, hi, fun j hj hle ↦ ?_⟩
  let Jj : {J : Submodule Sᵐᵒᵖ S // IsRightAnnihilatorIdeal S J} :=
    ⟨Ring.rightAnnihilator (f j), isRightAnnihilatorIdeal_iff.mpr ⟨f j, rfl⟩⟩
  have hnotlt : ¬ M < Jj := hmax Jj ⟨j, hj, rfl⟩
  have hMJ : M ≤ Jj := by
    change M.1 ≤ Jj.1
    rw [hMi]
    exact hle
  rcases lt_or_eq_of_le hMJ with hlt | heq
  · exact absurd hlt hnotlt
  · exact hMi.symm.trans (congrArg Subtype.val heq)

private theorem exists_stabilize_rightAnnihilator (hacc : HasRightAnnihilatorACC S)
    (f : ℕ → Set S)
    (hmono : ∀ n, Ring.rightAnnihilator (f n) ≤ Ring.rightAnnihilator (f (n + 1))) :
    ∃ N : ℕ, ∀ n ≥ N, Ring.rightAnnihilator (f n) = Ring.rightAnnihilator (f N) := by
  have hmono' : Monotone (fun n ↦ Ring.rightAnnihilator (f n)) := monotone_nat_of_le_succ hmono
  obtain ⟨N, _, hmax⟩ :=
    exists_maximal_rightAnnihilator hacc (fun _ : ℕ ↦ True) ⟨0, trivial⟩ f
  exact ⟨N, fun n hn ↦ (hmax n trivial (hmono' hn)).symm⟩

end ACCHelpers

/-! ### Lanski's Lemma 8 -/

section LanskiLemma8

/-- Cumulative left product `lanskiProd f n = f n * f (n - 1) * ... * f 0`. -/
def lanskiProd {S : Type u} [Mul S] (f : ℕ → S) : ℕ → S
  | 0 => f 0
  | n + 1 => f (n + 1) * lanskiProd f n

@[simp]
theorem lanskiProd_zero {S : Type u} [Mul S] (f : ℕ → S) :
    lanskiProd f 0 = f 0 := by rfl

@[simp]
theorem lanskiProd_succ {S : Type u} [Mul S] (f : ℕ → S) (n : ℕ) :
    lanskiProd f (n + 1) = f (n + 1) * lanskiProd f n := by rfl

/-- Consecutive `(k + 1)`-fold product `lanskiBlock f j k = f (j + k) * ... * f j`. -/
def lanskiBlock {S : Type u} [Mul S] (f : ℕ → S) (j : ℕ) : ℕ → S
  | 0 => f j
  | k + 1 => f (j + k + 1) * lanskiBlock f j k

@[simp]
theorem lanskiBlock_zero {S : Type u} [Mul S] (f : ℕ → S) (j : ℕ) :
    lanskiBlock f j 0 = f j := by rfl

@[simp]
theorem lanskiBlock_succ {S : Type u} [Mul S] (f : ℕ → S) (j k : ℕ) :
    lanskiBlock f j (k + 1) = f (j + k + 1) * lanskiBlock f j k := by rfl

/-- Multiplying `lanskiProd f n` on the left by `lanskiBlock f (n + 1) k` yields
`lanskiProd f (n + 1 + k)`. -/
theorem lanskiBlock_mul_lanskiProd {S : Type u} [Semigroup S] (f : ℕ → S) (n : ℕ) :
    ∀ k : ℕ, lanskiBlock f (n + 1) k * lanskiProd f n = lanskiProd f (n + 1 + k)
  | 0 => by simp
  | k + 1 => by
    rw [lanskiBlock_succ, mul_assoc, lanskiBlock_mul_lanskiProd f n k]
    have hidx : n + 1 + k + 1 = n + 1 + (k + 1) := by omega
    rw [hidx]
    rfl

private theorem lanski_finset_indep {S : Type u} [Ring S] (k N : ℕ) (f : ℕ → S)
    (hstab : ∀ n ≥ N,
      Ring.rightAnnihilator {lanskiProd f n} = Ring.rightAnnihilator {lanskiProd f N})
    (hzero : ∀ j i, j ≤ i → lanskiBlock f j k * lanskiProd f i = 0) :
    ∀ (m : ℕ) (s : Finset ℕ), s.card = m → ∀ (c : ℕ → S),
      (∑ n ∈ s, lanskiProd f (N + n) * c n = 0) →
      ∀ n ∈ s, lanskiProd f (N + n) * c n = 0 := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro s hcard c hsum
    rcases s.eq_empty_or_nonempty with rfl | hne
    · intro n hn
      exact absurd hn (Finset.notMem_empty n)
    · let n₀ : ℕ := s.min' hne
      have hn₀_mem : n₀ ∈ s := Finset.min'_mem s hne
      let b : S := lanskiBlock f (N + n₀ + 1) k
      have hmul_sum : ∑ n ∈ s, b * (lanskiProd f (N + n) * c n) = 0 := by
        rw [← Finset.mul_sum, hsum, mul_zero]
      have hsplit := Finset.add_sum_erase s (fun n ↦ b * (lanskiProd f (N + n) * c n)) hn₀_mem
      rw [hmul_sum] at hsplit
      have herase_zero : ∑ n ∈ s.erase n₀, b * (lanskiProd f (N + n) * c n) = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hne' : n ≠ n₀ := (Finset.mem_erase.mp hn).1
        have hle' : n₀ ≤ n := Finset.min'_le s n (Finset.mem_erase.mp hn).2
        have hlt' : n₀ < n := lt_of_le_of_ne hle' hne'.symm
        have hbn : b * lanskiProd f (N + n) = 0 := hzero (N + n₀ + 1) (N + n) (by omega)
        rw [← mul_assoc, hbn, zero_mul]
      rw [herase_zero, add_zero] at hsplit
      have hprod_eq : b * lanskiProd f (N + n₀) = lanskiProd f (N + n₀ + 1 + k) :=
        lanskiBlock_mul_lanskiProd f (N + n₀) k
      have hann_hi : c n₀ ∈ Ring.rightAnnihilator {lanskiProd f (N + n₀ + 1 + k)} := by
        rw [Ring.mem_rightAnnihilator]
        rintro _ rfl
        rw [← hprod_eq, mul_assoc]
        exact hsplit
      have hann_eq :
          Ring.rightAnnihilator {lanskiProd f (N + n₀ + 1 + k)} =
            Ring.rightAnnihilator {lanskiProd f (N + n₀)} := by
        rw [hstab (N + n₀ + 1 + k) (by omega), hstab (N + n₀) (by omega)]
      have hc0 : lanskiProd f (N + n₀) * c n₀ = 0 := by
        rw [hann_eq, Ring.mem_rightAnnihilator] at hann_hi
        exact hann_hi (lanskiProd f (N + n₀)) rfl
      have hsum_erase : ∑ n ∈ s.erase n₀, lanskiProd f (N + n) * c n = 0 := by
        have hsplit0 := Finset.add_sum_erase s (fun n ↦ lanskiProd f (N + n) * c n) hn₀_mem
        rw [hc0, zero_add, hsum] at hsplit0
        exact hsplit0
      have hcard_lt : (s.erase n₀).card < m := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hn₀_mem
      have hrest := ih (s.erase n₀).card hcard_lt (s.erase n₀) rfl c hsum_erase
      intro n hn
      by_cases hnn₀ : n = n₀
      · subst hnn₀
        exact hc0
      · exact hrest n (Finset.mem_erase.mpr ⟨hnn₀, hn⟩)

/-- **Lanski's Lemma 8**: In a right Goldie ring `S`, there is no sequence `f : ℕ → S` with
`lanskiProd f i ≠ 0` for all `i` such that for some fixed `k : ℕ`, every `(k + 1)`-fold block
`lanskiBlock f j k` annihilates `lanskiProd f i` on the left whenever `j ≤ i`. -/
theorem not_exists_lanski_seq {S : Type u} [Ring S] (hG : IsRightGoldieRing S)
    (k : ℕ) (f : ℕ → S)
    (hne : ∀ i, lanskiProd f i ≠ 0)
    (hzero : ∀ j i, j ≤ i → lanskiBlock f j k * lanskiProd f i = 0) :
    False := by
  classical
  have hmono : ∀ n,
      Ring.rightAnnihilator {lanskiProd f n} ≤ Ring.rightAnnihilator {lanskiProd f (n + 1)} := by
    intro n x hx
    rw [Ring.mem_rightAnnihilator] at hx ⊢
    rintro _ rfl
    rw [lanskiProd_succ, mul_assoc, hx (lanskiProd f n) rfl, mul_zero]
  obtain ⟨N, hstab⟩ :=
    exists_stabilize_rightAnnihilator hG.hasRightAnnihilatorACC (fun n ↦ {lanskiProd f n}) hmono
  let U : ℕ → Submodule Sᵐᵒᵖ S := fun n ↦ Submodule.span Sᵐᵒᵖ {lanskiProd f (N + n)}
  have hU_ne : ∀ n, U n ≠ ⊥ := by
    intro n hbot
    have hmem : lanskiProd f (N + n) ∈ U n := Submodule.subset_span rfl
    rw [hbot, Submodule.mem_bot] at hmem
    exact hne (N + n) hmem
  have hU_indep : ∀ n, U n ⊓ (⨆ m < n, U m) = ⊥ := by
    intro n
    rw [eq_bot_iff]
    intro z hz
    rw [Submodule.mem_bot]
    rcases hz with ⟨hz_n, hz_lt⟩
    rcases Submodule.mem_span_singleton.mp hz_n with ⟨rn, hrn⟩
    rw [MulOpposite.smul_eq_mul_unop] at hrn
    obtain ⟨x, hxU, hzx⟩ := Submodule.exists_sum_range_of_mem_biSup_lt U hz_lt
    have hx_coeff : ∀ m < n, ∃ r : S, lanskiProd f (N + m) * r = x m := by
      intro m hm
      rcases Submodule.mem_span_singleton.mp (hxU m hm) with ⟨r, hr⟩
      rw [MulOpposite.smul_eq_mul_unop] at hr
      exact ⟨r.unop, hr⟩
    choose d hd using hx_coeff
    let c : ℕ → S := fun m ↦
      if hm : m < n then d m hm else if m = n then -rn.unop else 0
    have hsum : ∑ m ∈ Finset.range (n + 1), lanskiProd f (N + m) * c m = 0 := by
      rw [Finset.sum_range_succ]
      have hlast : lanskiProd f (N + n) * c n = -z := by
        simp only [c, lt_irrefl, ↓reduceDIte, ↓reduceIte, mul_neg, hrn]
      have hprev : ∑ m ∈ Finset.range n, lanskiProd f (N + m) * c m = z := by
        rw [hzx]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmn : m < n := Finset.mem_range.mp hm
        simp only [c, hmn, ↓reduceDIte]
        exact hd m hmn
      rw [hprev, hlast, add_neg_cancel]
    have hterm :=
      lanski_finset_indep k N f hstab hzero (n + 1) (Finset.range (n + 1)) (Finset.card_range _)
        c hsum n (Finset.mem_range.mpr (Nat.lt_succ_self n))
    simp only [c, lt_irrefl, ↓reduceDIte, ↓reduceIte, mul_neg, hrn, neg_eq_zero] at hterm
    exact hterm
  exact (Module.hasFiniteGoldieDim_iff_not_exists_inf_biSup_lt_eq_bot.mp hG.hasFiniteGoldieDim)
    ⟨U, hU_ne, hU_indep⟩

/-- The `k = 0` specialization of Lanski's Lemma 8: in a right Goldie ring `S`, there is no
sequence `f : ℕ → S` with `lanskiProd f i ≠ 0` for all `i` and `f j * lanskiProd f i = 0` for
all `j ≤ i`. -/
theorem not_exists_lanski_seq_zero {S : Type u} [Ring S] (hG : IsRightGoldieRing S)
    (f : ℕ → S)
    (hne : ∀ i, lanskiProd f i ≠ 0)
    (hzero : ∀ j i, j ≤ i → f j * lanskiProd f i = 0) :
    False :=
  not_exists_lanski_seq hG 0 f hne hzero

end LanskiLemma8

/-! ### Lanski's Theorem 1 (1969) -/

section LanskiTheorem1

private def powSet {S : Type u} [Monoid S] (N : Set S) (k : ℕ) : Set S :=
  {x : S | ∃ L : List S, L.length = k ∧ (∀ a ∈ L, a ∈ N) ∧ L.prod = x}

private theorem powSet_succ_subset {S : Type u} [Monoid S] {N : Set S}
    (hmul : ∀ a ∈ N, ∀ b ∈ N, a * b ∈ N) {k : ℕ} (hk : 1 ≤ k) :
    powSet N (k + 1) ⊆ powSet N k := by
  rintro x ⟨L, hlen, hmem, rfl⟩
  match L with
  | [] => simp at hlen
  | [_] => simp at hlen; omega
  | a :: b :: rest =>
    refine ⟨(a * b) :: rest, ?_, ?_, ?_⟩
    · simp only [List.length_cons] at hlen ⊢
      omega
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hrest
      · exact hmul a (hmem a (by simp)) b (hmem b (by simp))
      · exact hmem y (by simp [hrest])
    · simp [mul_assoc]

private theorem powSet_subset_of_le {S : Type u} [Monoid S] {N : Set S}
    (hmul : ∀ a ∈ N, ∀ b ∈ N, a * b ∈ N) {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    powSet N m ⊆ powSet N k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  clear hkm
  induction d with
  | zero => exact Set.Subset.rfl
  | succ d ih =>
    have h1 : 1 ≤ k + d := by omega
    exact (powSet_succ_subset hmul h1).trans ih

private theorem powSet_subset_self {S : Type u} [Monoid S] {N : Set S}
    (hmul : ∀ a ∈ N, ∀ b ∈ N, a * b ∈ N) {k : ℕ} (hk : 1 ≤ k) :
    powSet N k ⊆ N := by
  have h1 : powSet N k ⊆ powSet N 1 := powSet_subset_of_le hmul le_rfl hk
  rintro x hx
  rcases h1 hx with ⟨L, hlen, hmem, rfl⟩
  match L with
  | [a] =>
    simpa using hmem a (by simp)
  | [] => simp at hlen
  | _ :: _ :: _ => simp at hlen

private theorem powSet_mul_mem {S : Type u} [Monoid S] {N : Set S}
    (hmul : ∀ a ∈ N, ∀ b ∈ N, a * b ∈ N) {k : ℕ} (hk : 1 ≤ k)
    {x y : S} (hx : x ∈ powSet N k) (hy : y ∈ powSet N k) :
    x * y ∈ powSet N k := by
  rcases hx with ⟨L₁, hlen₁, hmem₁, rfl⟩
  rcases hy with ⟨L₂, hlen₂, hmem₂, rfl⟩
  have h2k : L₁.prod * L₂.prod ∈ powSet N (k + k) := by
    refine ⟨L₁ ++ L₂, by simp [hlen₁, hlen₂], ?_, by simp⟩
    intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · exact hmem₁ a h1
    · exact hmem₂ a h2
  exact powSet_subset_of_le hmul hk (by omega) h2k

private theorem powSet_two_eq {S : Type u} [Monoid S] (N : Set S) (k : ℕ) :
    powSet (powSet N k) 2 = powSet N (2 * k) := by
  ext x
  constructor
  · rintro ⟨L, hlen, hmem, rfl⟩
    match L with
    | [t₁, t₂] =>
      rcases hmem t₁ (by simp) with ⟨L₁, hlen₁, hmem₁, rfl⟩
      rcases hmem t₂ (by simp) with ⟨L₂, hlen₂, hmem₂, rfl⟩
      refine ⟨L₁ ++ L₂, by simp [hlen₁, hlen₂, two_mul], ?_, by simp⟩
      intro a ha
      rcases List.mem_append.mp ha with h1 | h2
      · exact hmem₁ a h1
      · exact hmem₂ a h2
    | [] => simp at hlen
    | [_] => simp at hlen
    | _ :: _ :: _ :: _ => simp at hlen
  · rintro ⟨L, hlen, hmem, rfl⟩
    let L₁ : List S := L.take k
    let L₂ : List S := L.drop k
    have h1 : L₁.prod ∈ powSet N k :=
      ⟨L₁, by simp [L₁, hlen]; omega, fun a ha ↦ hmem a (List.mem_of_mem_take ha), rfl⟩
    have h2 : L₂.prod ∈ powSet N k :=
      ⟨L₂, by simp [L₂, hlen, two_mul], fun a ha ↦ hmem a (List.mem_of_mem_drop ha), rfl⟩
    refine ⟨[L₁.prod, L₂.prod], rfl, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact h1
      · rcases List.mem_singleton.mp ht' with rfl
        exact h2
    · simp only [List.prod_cons, List.prod_nil, mul_one, ← List.prod_append, L₁, L₂,
        List.take_append_drop]

private theorem pow_mem_of_mul_mem {S : Type u} [Monoid S] {T : Set S}
    (hmul : ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T) {a : S} (ha : a ∈ T) :
    ∀ {m : ℕ}, 1 ≤ m → a ^ m ∈ T
  | 0, hm => by omega
  | 1, _ => by simpa using ha
  | m + 2, _ => by
    rw [pow_succ]
    exact hmul (a ^ (m + 1)) (pow_mem_of_mul_mem hmul ha (by omega)) a ha

private theorem lanski_step_annihilate {S : Type u} [Ring S]
    {T : Set S} (hT_mul : ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T)
    (hT_nil : ∀ a ∈ T, IsNilpotent a)
    (hK_step : ∀ x : S, x ∉ Ring.rightAnnihilator T → ∃ w ∈ T, w * x ∉ Ring.rightAnnihilator T)
    {u f : S} (hfT : f ∈ T)
    (hfmax : ∀ g ∈ T, g * u ∉ Ring.rightAnnihilator T →
      Ring.rightAnnihilator {f} ≤ Ring.rightAnnihilator {g} →
      Ring.rightAnnihilator {f} = Ring.rightAnnihilator {g})
    {a : S} (haT : a ∈ T) (haq : ∃ q : S, a = q * f) :
    f * (a * u) = 0 := by
  classical
  let K : Submodule Sᵐᵒᵖ S := Ring.rightAnnihilator T
  by_cases hau : a * u ∈ K
  · exact (Ring.mem_rightAnnihilator.mp hau) f hfT
  · obtain ⟨M, hM⟩ := hT_nil a haT
    have hex : ∃ r : ℕ, a ^ (r + 1) * u ∈ K := by
      refine ⟨M, ?_⟩
      rw [pow_succ', hM, mul_zero, zero_mul]
      exact K.zero_mem
    let m : ℕ := Nat.find hex
    have hm_spec : a ^ (m + 1) * u ∈ K := Nat.find_spec hex
    have hm_ne_zero : m ≠ 0 := by
      intro hm0
      have h1 : a ^ 1 * u ∈ K := by simpa [hm0] using hm_spec
      rw [pow_one] at h1
      exact hau h1
    have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm_ne_zero
    have hm_prev : a ^ m * u ∉ K := by
      have hlt : m - 1 < m := Nat.sub_lt hm_pos Nat.one_pos
      have hnot := Nat.find_min hex hlt
      rwa [Nat.sub_add_cancel hm_pos] at hnot
    obtain ⟨w, hwT, hwu⟩ := hK_step (a ^ m * u) hm_prev
    have hwaT : w * a ^ m ∈ T := hT_mul w hwT (a ^ m) (pow_mem_of_mul_mem hT_mul haT hm_pos)
    have hwa_u : (w * a ^ m) * u ∉ K := by
      rwa [mul_assoc]
    obtain ⟨q, rfl⟩ := haq
    have hann_le : Ring.rightAnnihilator {f} ≤ Ring.rightAnnihilator {w * (q * f) ^ m} := by
      intro x hx
      rw [Ring.mem_rightAnnihilator] at hx ⊢
      rintro _ rfl
      obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne_zero
      rw [hm', pow_succ]
      simp only [mul_assoc, hx f rfl, mul_zero]
    have hann_eq : Ring.rightAnnihilator {f} = Ring.rightAnnihilator {w * (q * f) ^ m} :=
      hfmax (w * (q * f) ^ m) hwaT hwa_u hann_le
    have hmem_ann : (q * f) * u ∈ Ring.rightAnnihilator {w * (q * f) ^ m} := by
      rw [Ring.mem_rightAnnihilator]
      rintro _ rfl
      have hrew :
          (w * (q * f) ^ m) * ((q * f) * u) = w * ((q * f) ^ (m + 1) * u) := by
        simp only [pow_succ, mul_assoc]
      rw [hrew]
      exact (Ring.mem_rightAnnihilator.mp hm_spec) w hwT
    rw [← hann_eq, Ring.mem_rightAnnihilator] at hmem_ann
    exact hmem_ann f rfl

/-- **Lanski's Theorem 1 (1969)**: Let `S` be a right Goldie ring and let `N ⊆ S` be a
multiplicatively closed set of nilpotent elements. Then there exists `m > 0` such that every
`m`-fold product of elements of `N` is `0`. -/
theorem IsRightGoldieRing.exists_pow_list_prod_eq_zero_of_nil
    {S : Type u} [Ring S] (hG : IsRightGoldieRing S)
    {N : Set S} (hmul : ∀ a ∈ N, ∀ b ∈ N, a * b ∈ N)
    (hnil : ∀ a ∈ N, IsNilpotent a) :
    ∃ m > 0, ∀ L : List S, L.length = m → (∀ a ∈ L, a ∈ N) → L.prod = 0 := by
  classical
  have hmono : ∀ n : ℕ,
      Ring.rightAnnihilator (powSet N (n + 1)) ≤ Ring.rightAnnihilator (powSet N (n + 2)) :=
    fun n ↦ Ring.rightAnnihilator_anti (powSet_succ_subset hmul (Nat.succ_pos n))
  obtain ⟨k₀, hstab⟩ :=
    exists_stabilize_rightAnnihilator hG.hasRightAnnihilatorACC
      (fun n ↦ powSet N (n + 1)) hmono
  let k : ℕ := k₀ + 1
  have hk : 1 ≤ k := Nat.succ_pos k₀
  let T : Set S := powSet N k
  let K : Submodule Sᵐᵒᵖ S := Ring.rightAnnihilator T
  have hT_mul : ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T := fun a ha b hb ↦ powSet_mul_mem hmul hk ha hb
  have hT_nil : ∀ a ∈ T, IsNilpotent a := fun a ha ↦ hnil a (powSet_subset_self hmul hk ha)
  have hK_two : Ring.rightAnnihilator (powSet T 2) = K := by
    rw [powSet_two_eq]
    have hidx : 2 * k = (2 * k₀ + 1) + 1 := by omega
    rw [hidx]
    exact hstab (2 * k₀ + 1) (by omega)
  have hK_step : ∀ x : S, x ∉ K → ∃ w ∈ T, w * x ∉ K := by
    intro x hx
    by_contra! hall
    apply hx
    rw [← hK_two, Ring.mem_rightAnnihilator]
    rintro _ ⟨L, hlen, hmem, rfl⟩
    match L with
    | [t₁, t₂] =>
      simp only [List.prod_cons, List.prod_nil, mul_one, mul_assoc]
      exact (Ring.mem_rightAnnihilator.mp (hall t₂ (hmem t₂ (by simp)))) t₁ (hmem t₁ (by simp))
    | [] => simp at hlen
    | [_] => simp at hlen
    | _ :: _ :: _ :: _ => simp at hlen
  by_cases hTK : ∀ x ∈ T, x ∈ K
  · refine ⟨2 * k, by omega, fun L hlen hmem ↦ ?_⟩
    have hL2 : L.prod ∈ powSet T 2 := by
      rw [powSet_two_eq]
      exact ⟨L, hlen, hmem, rfl⟩
    rcases hL2 with ⟨M, hMlen, hMmem, hMprod⟩
    rw [← hMprod]
    match M with
    | [t₁, t₂] =>
      simp only [List.prod_cons, List.prod_nil, mul_one]
      exact (Ring.mem_rightAnnihilator.mp (hTK t₂ (hMmem t₂ (by simp)))) t₁ (hMmem t₁ (by simp))
    | [] => simp at hMlen
    | [_] => simp at hMlen
    | _ :: _ :: _ :: _ => simp at hMlen
  · exfalso
    push Not at hTK
    obtain ⟨x₀, hx₀T, hx₀K⟩ := hTK
    let State : Type u := {u : S // ∃ t ∈ T, t * u ∉ K}
    have hchoose_ex : ∀ s : State,
        ∃ g : S, (g ∈ T ∧ g * s.1 ∉ K) ∧
          ∀ g' : S, g' ∈ T ∧ g' * s.1 ∉ K →
            Ring.rightAnnihilator {g} ≤ Ring.rightAnnihilator {g'} →
            Ring.rightAnnihilator {g} = Ring.rightAnnihilator {g'} := fun s ↦
      exists_maximal_rightAnnihilator hG.hasRightAnnihilatorACC
        (fun g : S ↦ g ∈ T ∧ g * s.1 ∉ K) s.2 (fun g ↦ {g})
    let nextF : State → S := fun s ↦ Classical.choose (hchoose_ex s)
    have hnextF_spec : ∀ s : State,
        (nextF s ∈ T ∧ nextF s * s.1 ∉ K) ∧
          ∀ g' ∈ T, g' * s.1 ∉ K →
            Ring.rightAnnihilator {nextF s} ≤ Ring.rightAnnihilator {g'} →
            Ring.rightAnnihilator {nextF s} = Ring.rightAnnihilator {g'} := fun s ↦ by
      have h := Classical.choose_spec (hchoose_ex s)
      exact ⟨h.1, fun g' hg'T hg'K ↦ h.2 g' ⟨hg'T, hg'K⟩⟩
    let init : State := ⟨1, x₀, hx₀T, by simpa using hx₀K⟩
    let seq : ℕ → State := Nat.rec init fun _ s ↦
      ⟨nextF s * s.1, hK_step (nextF s * s.1) (hnextF_spec s).1.2⟩
    let f : ℕ → S := fun n ↦ nextF (seq n)
    have hfT : ∀ n, f n ∈ T := fun n ↦ (hnextF_spec (seq n)).1.1
    have hprod_eq : ∀ n, lanskiProd f n = (seq (n + 1)).1 := by
      intro n
      induction n with
      | zero =>
        change nextF init = nextF init * 1
        rw [mul_one]
      | succ n ih =>
        rw [lanskiProd_succ, ih]
    have hne : ∀ n, lanskiProd f n ≠ 0 := by
      intro n h0
      have hnotK : (seq (n + 1)).1 ∉ K := (hnextF_spec (seq n)).1.2
      rw [← hprod_eq n, h0] at hnotK
      exact hnotK K.zero_mem
    have htail : ∀ j d : ℕ, ∃ t ∈ T, lanskiProd f (j + d + 1) = t * lanskiProd f j := by
      intro j d
      induction d with
      | zero =>
        exact ⟨f (j + 1), hfT (j + 1), rfl⟩
      | succ d ih =>
        obtain ⟨t, htT, ht⟩ := ih
        refine ⟨f (j + d + 2) * t, hT_mul _ (hfT (j + d + 2)) t htT, ?_⟩
        have hidx : j + (d + 1) + 1 = (j + d + 1) + 1 := by omega
        rw [hidx, lanskiProd_succ, ht, mul_assoc]
    have hzero : ∀ j i, j ≤ i → f j * lanskiProd f i = 0 := by
      intro j i hji
      rcases eq_or_lt_of_le hji with rfl | hlt
      · rw [hprod_eq j]
        exact lanski_step_annihilate hT_mul hT_nil hK_step (hfT j) (hnextF_spec (seq j)).2
          (hfT j) ⟨1, (one_mul _).symm⟩
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
        obtain ⟨t, htT, ht⟩ := htail j d
        rw [ht, hprod_eq j]
        change f j * (t * (f j * (seq j).1)) = 0
        rw [← mul_assoc t (f j) (seq j).1]
        exact lanski_step_annihilate hT_mul hT_nil hK_step (hfT j) (hnextF_spec (seq j)).2
          (hT_mul t htT (f j) (hfT j)) ⟨t, rfl⟩
    exact not_exists_lanski_seq_zero hG f hne hzero

end LanskiTheorem1

/-! ### Corollaries for Nil Right Ideals and the Prime Radical -/

section Corollaries

private theorem isTwoSided_span_rightIdeal {S : Type u} [Ring S] (J : Submodule Sᵐᵒᵖ S) :
    (Ideal.span (J : Set S)).IsTwoSided := by
  let I : Ideal S := Ideal.span (J : Set S)
  let K : Ideal S :=
    { carrier := {x : S | ∀ b : S, x * b ∈ I}
      zero_mem' := fun b ↦ by rw [zero_mul]; exact I.zero_mem
      add_mem' := fun hx hy b ↦ by rw [add_mul]; exact I.add_mem (hx b) (hy b)
      smul_mem' := fun r {x} hx b ↦ by
        rw [smul_eq_mul, mul_assoc]
        exact I.mul_mem_left r (hx b) }
  have hle : I ≤ K := by
    refine Ideal.span_le.mpr fun x hxJ b ↦ ?_
    have hxb : x * b ∈ J := by
      simpa [MulOpposite.smul_eq_mul_unop] using J.smul_mem (MulOpposite.op b) hxJ
    exact Ideal.subset_span hxb
  exact ⟨fun b ha ↦ hle ha b⟩

private theorem pow_span_rightIdeal_le {S : Type u} [Ring S] (J : Submodule Sᵐᵒᵖ S) :
    ∀ k : ℕ, (Ideal.span (J : Set S)) ^ k ≤ Ideal.span (powSet (J : Set S) k)
  | 0 => by
    rw [Submodule.pow_zero, Ideal.one_eq_top]
    have h1 : (1 : S) ∈ powSet (J : Set S) 0 := ⟨[], rfl, by simp, rfl⟩
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span h1) isUnit_one]
  | k + 1 => by
    have : (Ideal.span (J : Set S)).IsTwoSided := isTwoSided_span_rightIdeal J
    rw [Ideal.IsTwoSided.pow_succ (I := Ideal.span (J : Set S)) k, Submodule.mul_le]
    intro x hx y hy
    have hy' : y ∈ Ideal.span (powSet (J : Set S) k) := pow_span_rightIdeal_le J k hy
    let P : Ideal S := Ideal.span (powSet (J : Set S) (k + 1))
    let B : Ideal S :=
      { carrier := {w : S | ∀ j ∈ J, j * w ∈ P}
        zero_mem' := fun j _ ↦ by
          rw [mul_zero]
          exact P.zero_mem
        add_mem' := fun hw₁ hw₂ j hj ↦ by
          rw [mul_add]
          exact P.add_mem (hw₁ j hj) (hw₂ j hj)
        smul_mem' := fun s {w} hw j hj ↦ by
          rw [smul_eq_mul, ← mul_assoc]
          have hjs : j * s ∈ J := by
            simpa [MulOpposite.smul_eq_mul_unop] using J.smul_mem (MulOpposite.op s) hj
          exact hw (j * s) hjs }
    have hB : Ideal.span (powSet (J : Set S) k) ≤ B := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨L, hLlen, hLmem, rfl⟩ j hj
      have hmem : j * L.prod ∈ powSet (J : Set S) (k + 1) := by
        refine ⟨j :: L, by simp [hLlen], ?_, by simp⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | hL
        · exact hj
        · exact hLmem a hL
      exact Ideal.subset_span hmem
    let A : Ideal S :=
      { carrier := {z : S | z * y ∈ P}
        zero_mem' := by
          change (0 : S) * y ∈ P
          rw [zero_mul]
          exact P.zero_mem
        add_mem' := fun ha hb ↦ by
          change (_ + _) * y ∈ P
          rw [add_mul]
          exact P.add_mem ha hb
        smul_mem' := fun r {z} hz ↦ by
          change (r • z) * y ∈ P
          rw [smul_eq_mul, mul_assoc]
          exact P.mul_mem_left r hz }
    have hA : Ideal.span (J : Set S) ≤ A :=
      Ideal.span_le.mpr fun j hj ↦ hB hy' j hj
    exact hA hx

/-- Every nil right ideal `J` of a right Goldie ring `S` is nilpotent (there exists `m > 0` such
that every `m`-fold product of elements of `J` is `0`). -/
theorem IsRightGoldieRing.isNilpotent_of_nil_rightIdeal
    {S : Type u} [Ring S] (hG : IsRightGoldieRing S)
    (J : Submodule Sᵐᵒᵖ S) (hJ : ∀ x ∈ J, IsNilpotent x) :
    ∃ m > 0, ∀ L : List S, L.length = m → (∀ x ∈ L, x ∈ J) → L.prod = 0 :=
  IsRightGoldieRing.exists_pow_list_prod_eq_zero_of_nil hG
    (fun a ha b _ ↦ by
      simpa [MulOpposite.smul_eq_mul_unop] using J.smul_mem (MulOpposite.op b) ha)
    hJ

/-- Every nil right ideal `J` of a right Goldie ring `S` is contained in the prime radical
`Ring.primeRadical S`. -/
theorem IsRightGoldieRing.le_primeRadical_of_nil_rightIdeal
    {S : Type u} [Ring S] (hG : IsRightGoldieRing S)
    (J : Submodule Sᵐᵒᵖ S) (hJ : ∀ x ∈ J, IsNilpotent x) :
    (J : Set S) ⊆ (Ring.primeRadical S : Set S) := by
  obtain ⟨m, _, hm⟩ := IsRightGoldieRing.isNilpotent_of_nil_rightIdeal hG J hJ
  let I : Ideal S := Ideal.span (J : Set S)
  have : I.IsTwoSided := isTwoSided_span_rightIdeal J
  have hIm : I ^ m = ⊥ := by
    rw [eq_bot_iff]
    refine (pow_span_rightIdeal_le J m).trans ?_
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨L, hLlen, hLmem, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot]
    exact hm L hLlen hLmem
  have hnilI : IsNilpotent I := ⟨m, by rw [Submodule.zero_eq_bot]; exact hIm⟩
  have hI_le : I ≤ Ring.primeRadical S := Ring.le_primeRadical_of_isNilpotent hnilI
  intro x hx
  exact hI_le (Ideal.subset_span hx)

/-- In a right Goldie ring `S`, there exists `m > 0` such that every `m`-fold product of elements
of `Ring.primeRadical S` vanishes. -/
theorem IsRightGoldieRing.list_prod_eq_zero_of_mem_primeRadical
    {S : Type u} [Ring S] (hG : IsRightGoldieRing S) :
    ∃ m > 0, ∀ L : List S, L.length = m → (∀ x ∈ L, x ∈ Ring.primeRadical S) → L.prod = 0 :=
  IsRightGoldieRing.exists_pow_list_prod_eq_zero_of_nil hG
    (fun a _ _ hb ↦ (Ring.primeRadical S).mul_mem_left a hb)
    (fun _ hx ↦ (Ring.mem_primeRadical_iff_isStronglyNilpotent.mp hx).isNilpotent)

/-- In a right Goldie ring `S`, the prime radical `Ring.primeRadical S` is nilpotent. -/
theorem IsRightGoldieRing.isNilpotent_primeRadical
    {S : Type u} [Ring S] (hG : IsRightGoldieRing S) :
    IsNilpotent (Ring.primeRadical S) := by
  obtain ⟨m, _, hm⟩ := IsRightGoldieRing.list_prod_eq_zero_of_mem_primeRadical hG
  let J : Submodule Sᵐᵒᵖ S :=
    { carrier := (Ring.primeRadical S : Set S)
      zero_mem' := (Ring.primeRadical S).zero_mem
      add_mem' := fun ha hb ↦ (Ring.primeRadical S).add_mem ha hb
      smul_mem' := fun r {x} hx ↦ by
        rw [MulOpposite.smul_eq_mul_unop]
        exact Ideal.mul_mem_right r.unop (Ring.primeRadical S) hx }
  have hspan : Ideal.span (J : Set S) = Ring.primeRadical S := Ideal.span_eq (Ring.primeRadical S)
  refine ⟨m, ?_⟩
  rw [Submodule.zero_eq_bot, eq_bot_iff, ← hspan]
  refine (pow_span_rightIdeal_le J m).trans ?_
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨L, hLlen, hLmem, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_bot]
  exact hm L hLlen hLmem

end Corollaries

end Papers.arxiv_2109_14043
