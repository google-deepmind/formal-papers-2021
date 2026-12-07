module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill Ivanov, Rüdiger Urbanke, "On the
   efficiency of polar-like decoding for symmetric codes", arXiv:2104.06084 (v4),
   https://arxiv.org/abs/2104.06084. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.CentralBinomial
public import Papers.arxiv_2104_06084.Derivatives
public import Papers.arxiv_2104_06084.MonomialCodes

import Mathlib.Data.Nat.GCD.Basic

/-!
# Fully Symmetric Binary Linear Codes

This module formalizes Section III ("Fully symmetric codes") of Kirill Ivanov and Rüdiger
Urbanke, *"On the efficiency of polar-like decoding for symmetric codes"*, `arXiv:2104.06084v4`:
definition of full symmetry, the partial-derivative dimension lower bound, the piecewise-linear
lower bound and asymptotic derivative-rate convergence, Legeay's halving bound, biregular subgraph
realizations and Example 1, and full symmetry of Reed–Muller codes.

## Main declarations

* `IsFullySymmetricWith`, `isFullySymmetricWith_def`, `isFullySymmetricWith_iff`,
  `IsFullySymmetric`, `isFullySymmetric_def`, `isFullySymmetric_iff`.
* `prop_flb_general`, `prop_flb`.
* `fullSymLowerBound`, `fullSymLowerBound_def`, `fullSymLowerBound_eq_flb`,
  `fullSymLowerBound_squeeze`, `central_choose_div_two_pow_tendsto_zero`,
  `IsOptimalFullySymmetric`, `isOptimalFullySymmetric_def`, `isOptimalFullySymmetric_iff`,
  `prop_fconv`, `prop_fconv_fixed_idx`, `legeay_half_dim_bound`.
* `IsBiregularFamily`, `isBiregularFamily_def`, `isBiregularFamily_iff`,
  `exists_optimal_monomialCode_of_isBiregularFamily`, `exists_biregular_four_two`,
  `exists_optimal_monomialCode_four_two`, `exists_biregular_of_coprime`,
  `exists_optimal_monomialCode_of_coprime`, `exampleOneRow`, `exampleOnePolyCode`,
  `exampleOnePolyCode_def`, `example_one_m4_r2_k4_poly`, `not_isMonomialCode_exampleOnePolyCode`,
  `example_one_m4_r2_k4`.
* `finrank_partialDerivCode_rmCode`, `isFullySymmetric_rmCode`,
  `isOptimalFullySymmetric_rmCode`, `exists_prop_fconv_witness`.

## Source correspondence

* `fulsim.tex` (Section III: Definition 1, Proposition 2
  `` / `\eqref{eq:flb}`, Proposition 3 `` / `\eqref{eq:fconv}`,
  Sections III-A–III-C, Example 1, Proposition 4, and Figure 1 `subgraph.tex`).

## Formalization notes

See `AffineSymmetry.lean`, `ErrataCounterexamples.lean`, and `Papers/arxiv_2104_06084/README.md`
for the extended narrow-sense BCH parity-check range and bipartite flow-network capacity notes.
-/

@[expose] public section

noncomputable section

open Finset Submodule
open scoped BigOperators Topology

namespace Papers.arxiv_2104_06084

/-! ### 1. Fully symmetric binary linear codes -/

section Definition

/-- A binary linear code $\mathcal{C}$ of length $2^m$ is **fully symmetric with derivative
dimension** $\tilde{k}$ if every partial-derivative code $\mathcal{C}^{(\mathbf{e}_i)}$ ($i \in
\mathrm{Fin}\, m$) has dimension $\tilde{k}$. -/
def IsFullySymmetricWith {m : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2))
    (kTilde : ℕ) : Prop :=
  ∀ i : Fin m, Module.finrank (ZMod 2) (partialDerivCode i C) = kTilde

/-- Definitional characterization of `IsFullySymmetricWith`. -/
theorem isFullySymmetricWith_def {m : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2))
    (kTilde : ℕ) :
    IsFullySymmetricWith C kTilde ↔
      ∀ i : Fin m, Module.finrank (ZMod 2) (partialDerivCode i C) = kTilde :=
  Iff.rfl

/-- Unfolding equivalence for `IsFullySymmetricWith`. -/
@[simp, grind =]
theorem isFullySymmetricWith_iff {m : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)}
    {kTilde : ℕ} :
    IsFullySymmetricWith C kTilde ↔
      ∀ i : Fin m, Module.finrank (ZMod 2) (partialDerivCode i C) = kTilde :=
  Iff.rfl

/-- A binary linear code $\mathcal{C}$ of length $2^m$ is **fully symmetric** if all of its
partial-derivative codes $\mathcal{C}^{(\mathbf{e}_i)}$ ($i \in \mathrm{Fin}\, m$) have the same
dimension. -/
def IsFullySymmetric {m : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)) : Prop :=
  ∃ kTilde : ℕ, IsFullySymmetricWith C kTilde

/-- Definitional characterization of `IsFullySymmetric`. -/
theorem isFullySymmetric_def {m : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)) :
    IsFullySymmetric C ↔ ∃ kTilde : ℕ, IsFullySymmetricWith C kTilde :=
  Iff.rfl

/-- Unfolding equivalence for `IsFullySymmetric`. -/
@[simp, grind =]
theorem isFullySymmetric_iff {m : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)} :
    IsFullySymmetric C ↔ ∃ kTilde : ℕ, IsFullySymmetricWith C kTilde :=
  Iff.rfl

end Definition

/-! ### 2. Shell identities and the dimension lower bound -/

section LowerBound

private lemma zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma zmod_two_ne_zero_iff_eq_one (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  rcases zmod_two_cases a with rfl | rfl <;> decide

private lemma hammingNorm_update_zero_add_one {m : ℕ} {i : Fin m} {u : Fin m → ZMod 2}
    (hu : u i = 1) :
    hammingNorm (Function.update u i 0) + 1 = hammingNorm u := by
  let S : Finset (Fin m) := Finset.univ.filter fun j ↦ u j ≠ 0
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hu]; decide⟩
  have hfilt : (Finset.univ.filter fun j : Fin m ↦ Function.update u i 0 j ≠ 0) = S.erase i := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S]
    by_cases hji : j = i <;> simp [hji, Function.update_of_ne]
  change (Finset.univ.filter fun j : Fin m ↦ Function.update u i 0 j ≠ 0).card + 1 = S.card
  rw [hfilt, Finset.card_erase_add_one hiS]

private lemma shell_filter_eq {m l i : ℕ} (hil : i < l) :
    ((Finset.univ.filter fun v : Fin m → ZMod 2 ↦ hammingNorm v < l).filter
        fun v ↦ hammingNorm v = i) =
      Finset.univ.filter fun v : Fin m → ZMod 2 ↦ hammingNorm v = i := by
  ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hil, h⟩⟩

private lemma shell_sum_card_lt {m l : ℕ} :
    (Finset.univ.filter fun v : Fin m → ZMod 2 ↦ hammingNorm v < l).card =
      ∑ i ∈ Finset.range l, Nat.choose m i := by
  rw [Finset.card_eq_sum_card_fiberwise (f := hammingNorm) (t := Finset.range l)
    (fun v hv ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hv).2)]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [shell_filter_eq (Finset.mem_range.mp hi), card_bitVec_hammingNorm_eq]

private lemma shell_sum_wt_lt {m l : ℕ} :
    ∑ v ∈ Finset.univ.filter (fun v : Fin m → ZMod 2 ↦ hammingNorm v < l), hammingNorm v =
      ∑ i ∈ Finset.range l, i * Nat.choose m i := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := hammingNorm) (t := Finset.range l)
    (fun v hv ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hv).2) hammingNorm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_congr rfl (fun v hv ↦ (Finset.mem_filter.mp hv).2),
    shell_filter_eq (Finset.mem_range.mp hi), Finset.sum_const, smul_eq_mul,
    card_bitVec_hammingNorm_eq, mul_comm]

private lemma sum_mul_choose_eq {m l : ℕ} :
    ∑ i ∈ Finset.range l, i * Nat.choose m i =
      m * ∑ i ∈ Finset.range (l - 1), Nat.choose (m - 1) i := by
  cases l with
  | zero => simp
  | succ r =>
    rw [Finset.sum_range_succ', zero_mul, add_zero, Nat.add_sub_cancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    cases m with
    | zero => simp
    | succ m' => rw [Nat.add_sub_cancel, mul_comm (s + 1), Nat.add_one_mul_choose_eq m' s]

private lemma sum_hammingNorm_ge_of_card_eq {m l p : ℕ} {P : Finset (Fin m → ZMod 2)}
    (hcard : P.card = (∑ i ∈ Finset.range l, Nat.choose m i) + p) :
    m * (∑ i ∈ Finset.range (l - 1), Nat.choose (m - 1) i) + l * p ≤
      ∑ v ∈ P, hammingNorm v := by
  classical
  let S : Finset (Fin m → ZMod 2) := Finset.univ.filter fun v ↦ hammingNorm v < l
  have hS_split : P ∩ S ∪ S \ P = S := by
    ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hS_disj : Disjoint (P ∩ S) (S \ P) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hP_split : P ∩ S ∪ P \ S = P := by
    ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hP_disj : Disjoint (P ∩ S) (P \ S) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hS_card : (P ∩ S).card + (S \ P).card = ∑ i ∈ Finset.range l, Nat.choose m i := by
    rw [← Finset.card_union_of_disjoint hS_disj, hS_split, shell_sum_card_lt]
  have hP_card : (P ∩ S).card + (P \ S).card = P.card := by
    rw [← Finset.card_union_of_disjoint hP_disj, hP_split]
  have hC'_card : (P \ S).card = (S \ P).card + p := by omega
  have hB_le : ∑ v ∈ S \ P, hammingNorm v ≤ (S \ P).card * l :=
    (Finset.sum_le_sum fun v hv ↦
      Nat.le_of_lt (Finset.mem_filter.mp (Finset.sdiff_subset hv)).2).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])
  have hC'_ge : (P \ S).card * l ≤ ∑ v ∈ P \ S, hammingNorm v :=
    (by rw [Finset.sum_const, smul_eq_mul] : (P \ S).card * l = ∑ _v ∈ P \ S, l).trans_le
      (Finset.sum_le_sum fun v hv ↦ by
        have hnot := (Finset.mem_sdiff.mp hv).2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot; exact hnot)
  have hS_wt : m * ∑ i ∈ Finset.range (l - 1), Nat.choose (m - 1) i =
      ∑ v ∈ P ∩ S, hammingNorm v + ∑ v ∈ S \ P, hammingNorm v := by
    rw [← sum_mul_choose_eq, ← shell_sum_wt_lt, ← Finset.sum_union hS_disj, hS_split]
  calc m * (∑ i ∈ Finset.range (l - 1), Nat.choose (m - 1) i) + l * p
      = (∑ v ∈ P ∩ S, hammingNorm v + ∑ v ∈ S \ P, hammingNorm v) + l * p := by rw [hS_wt]
    _ ≤ (∑ v ∈ P ∩ S, hammingNorm v + (S \ P).card * l) + l * p := by omega
    _ = ∑ v ∈ P ∩ S, hammingNorm v + (P \ S).card * l := by
        rw [hC'_card, add_mul, mul_comm p l, add_assoc]
    _ ≤ ∑ v ∈ P ∩ S, hammingNorm v + ∑ v ∈ P \ S, hammingNorm v := by omega
    _ = ∑ v ∈ P, hammingNorm v := by rw [← Finset.sum_union hP_disj, hP_split]

/-- General lower bound for fully symmetric codes: for any $m, l, p, \tilde{k} \in \mathbb{N}$
and any fully symmetric binary linear code $\mathcal{C}$ of dimension
$\sum_{i=0}^{l-1}\binom{m}{i} + p$ with partial-derivative dimension $\tilde{k}$,
$$m \sum_{i=0}^{l-2}\binom{m-1}{i} + l p \le m \tilde{k}.$$ -/
theorem prop_flb_general {m l p kTilde : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)}
    (hfs : IsFullySymmetricWith C kTilde)
    (hdim : Module.finrank (ZMod 2) C = (∑ i ∈ Finset.range l, Nat.choose m i) + p) :
    m * (∑ i ∈ Finset.range (l - 1), Nat.choose (m - 1) i) + l * p ≤ m * kTilde := by
  obtain ⟨P, hPcard, hPbound⟩ := exists_pivot_finset_card_le_finrank_partialDeriv hammingNorm C
  have hmono : ∀ i : Fin m,
      ((∀ u v : Fin m → ZMod 2, u i = 1 → v i = 1 → hammingNorm u < hammingNorm v →
          hammingNorm (Function.update u i 0) < hammingNorm (Function.update v i 0)) ∧
        (∀ u v : Fin m → ZMod 2, u i = 1 → v i = 1 → hammingNorm u = hammingNorm v →
          hammingNorm (Function.update u i 0) = hammingNorm (Function.update v i 0))) := fun i ↦ by
    refine ⟨fun u v hu hv hlt ↦ ?_, fun u v hu hv heq ↦ ?_⟩ <;>
      have h1 := hammingNorm_update_zero_add_one hu <;>
      have h2 := hammingNorm_update_zero_add_one hv <;> omega
  have hnorm : ∀ v : Fin m → ZMod 2,
      hammingNorm v = ∑ i : Fin m, if v i = 1 then (1 : ℕ) else 0 := fun v ↦ by
    simp only [hammingNorm, Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [zmod_two_ne_zero_iff_eq_one (v i)]
  have hsum_piv : ∑ v ∈ P, hammingNorm v ≤ m * kTilde := by
    calc ∑ v ∈ P, hammingNorm v
        = ∑ v ∈ P, ∑ i : Fin m, if v i = 1 then (1 : ℕ) else 0 :=
          Finset.sum_congr rfl fun v _ ↦ hnorm v
      _ = ∑ i : Fin m, (P.filter fun v ↦ v i = 1).card := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.card_filter _ _).symm
      _ ≤ ∑ i : Fin m, Module.finrank (ZMod 2) (partialDerivCode i C) :=
          Finset.sum_le_sum fun i _ ↦ hPbound i (hmono i)
      _ = m * kTilde := by
          rw [Finset.sum_congr rfl fun i _ ↦ hfs i, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
  exact (sum_hammingNorm_ge_of_card_eq (hPcard.trans hdim)).trans hsum_piv

/-- Dimension lower bound for fully symmetric codes: if $1 \le m$ and a fully symmetric code
$\mathcal{C}$ of length $2^m$ with partial-derivative dimension $\tilde{k}$ has dimension
$k = \sum_{i=0}^{l-1}\binom{m}{i} + j \frac{\mathrm{lcm}(l, m)}{l}$, then
$$\sum_{i=0}^{l-2}\binom{m-1}{i} + j \frac{\mathrm{lcm}(l, m)}{m} \le \tilde{k}.$$ -/
theorem prop_flb {m l j kTilde : ℕ} (hm : 1 ≤ m)
    {C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)}
    (hfs : IsFullySymmetricWith C kTilde)
    (hdim : Module.finrank (ZMod 2) C =
      (∑ i ∈ Finset.range l, Nat.choose m i) + j * (Nat.lcm l m / l)) :
    (∑ i ∈ Finset.range (l - 1), Nat.choose (m - 1) i) + j * (Nat.lcm l m / m) ≤ kTilde := by
  cases l with
  | zero => simp
  | succ l' =>
    have hl_mul := Nat.mul_div_cancel' (Nat.dvd_lcm_left (l' + 1) m)
    have hm_mul := Nat.mul_div_cancel' (Nat.dvd_lcm_right (l' + 1) m)
    have hmul_eq : (l' + 1) * (j * (Nat.lcm (l' + 1) m / (l' + 1))) =
        m * (j * (Nat.lcm (l' + 1) m / m)) := by
      calc (l' + 1) * (j * (Nat.lcm (l' + 1) m / (l' + 1)))
          = j * ((l' + 1) * (Nat.lcm (l' + 1) m / (l' + 1))) := by ring
        _ = j * Nat.lcm (l' + 1) m := by rw [hl_mul]
        _ = j * (m * (Nat.lcm (l' + 1) m / m)) := by conv_lhs => rw [← hm_mul]
        _ = m * (j * (Nat.lcm (l' + 1) m / m)) := by ring
    have hgen := prop_flb_general hfs hdim
    rw [hmul_eq, ← mul_add] at hgen
    exact Nat.le_of_mul_le_mul_left hgen hm

end LowerBound

/-! ### 3. Piecewise-linear lower bound, squeeze inequality, and rate convergence -/

section Asymptotics

private def shellSum (m l : ℕ) : ℕ := ∑ i ∈ Finset.range l, Nat.choose m i

private lemma shellSum_zero (m : ℕ) : shellSum m 0 = 0 := by simp [shellSum]

private lemma shellSum_succ (m l : ℕ) : shellSum m (l + 1) = shellSum m l + Nat.choose m l := by
  simp [shellSum, Finset.sum_range_succ]

private lemma shellSum_succ_self (m : ℕ) : shellSum m (m + 1) = 2 ^ m := by
  simp [shellSum, Nat.sum_range_choose]

private lemma shellSum_mono (m : ℕ) : Monotone (shellSum m) := fun _ _ hab ↦
  Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private lemma shellSum_strictMonoOn (m : ℕ) {a b : ℕ} (ha : a ≤ m) (hab : a < b) :
    shellSum m a < shellSum m b :=
  (by rw [shellSum_succ]; have := Nat.choose_pos ha; omega :
    shellSum m a < shellSum m (a + 1)).trans_le (shellSum_mono m hab)

private def shellIndex (m k : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter fun l ↦ shellSum m l ≤ k).sup id

private lemma shellIndex_le (m k : ℕ) : shellIndex m k ≤ m :=
  Finset.sup_le fun _ hl ↦
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hl).1)

private lemma shellSum_shellIndex_le (m k : ℕ) : shellSum m (shellIndex m k) ≤ k := by
  let S := (Finset.range (m + 1)).filter fun l ↦ shellSum m l ≤ k
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ m),
    by rw [shellSum_zero]; exact Nat.zero_le k⟩⟩
  obtain ⟨l₀, hl₀, hl₀_max⟩ := Finset.exists_mem_eq_sup S hne id
  have hsupp : shellIndex m k = l₀ := hl₀_max
  rw [hsupp]; exact (Finset.mem_filter.mp hl₀).2

private lemma lt_shellSum_shellIndex_succ {m k : ℕ} (hk : k < 2 ^ m) :
    k < shellSum m (shellIndex m k + 1) := by
  by_cases hm : shellIndex m k = m
  · rw [hm, shellSum_succ_self]; exact hk
  · have hlt_m : shellIndex m k < m := lt_of_le_of_ne (shellIndex_le m k) hm
    by_contra hle; push Not at hle
    have hle_sup : shellIndex m k + 1 ≤ shellIndex m k := Finset.le_sup (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
    omega

private lemma shellIndex_eq_of_bounds {m k l : ℕ} (hl : l ≤ m) (hle : shellSum m l ≤ k)
    (hlt : k < shellSum m (l + 1)) : shellIndex m k = l := by
  have h1 : l ≤ shellIndex m k := Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
  have h2 : shellIndex m k ≤ l := by
    by_contra hgt; push Not at hgt
    have hge : l + 1 ≤ shellIndex m k := hgt
    have := shellSum_mono m hge
    have := shellSum_shellIndex_le m k
    omega
  exact le_antisymm h2 h1

private lemma shellIndex_two_pow {m : ℕ} : shellIndex m (2 ^ m) = m :=
  le_antisymm (shellIndex_le m (2 ^ m)) (Finset.le_sup (f := id) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self m),
      (shellSum_mono m (Nat.le_succ m)).trans_eq (shellSum_succ_self m)⟩))

/-- Piecewise-linear extension of the fully symmetric lower bound: for `k ≤ 2 ^ m`, writing
`k = ∑ i < l, m.choose i + p` at the unique shell index `l` (with `l = m, p = 1` at `k = 2 ^ m`),
returns `∑ i < l - 1, (m - 1).choose i + (l / m) * p`, and `0` for `2 ^ m < k`. -/
def fullSymLowerBound (m k : ℕ) : ℝ :=
  if k ≤ 2 ^ m then
    let l := ((Finset.range (m + 1)).filter
      fun l ↦ ∑ i ∈ Finset.range l, Nat.choose m i ≤ k).sup id
    let p := k - ∑ i ∈ Finset.range l, Nat.choose m i
    (∑ i ∈ Finset.range (l - 1), (Nat.choose (m - 1) i : ℝ)) + ((l : ℝ) / (m : ℝ)) * (p : ℝ)
  else 0

/-- Definitional formula for `fullSymLowerBound`. -/
theorem fullSymLowerBound_def (m k : ℕ) :
    fullSymLowerBound m k =
      if k ≤ 2 ^ m then
        let l := ((Finset.range (m + 1)).filter
          fun l ↦ ∑ i ∈ Finset.range l, Nat.choose m i ≤ k).sup id
        let p := k - ∑ i ∈ Finset.range l, Nat.choose m i
        (∑ i ∈ Finset.range (l - 1), (Nat.choose (m - 1) i : ℝ)) + ((l : ℝ) / (m : ℝ)) * (p : ℝ)
      else 0 :=
  rfl

private lemma fullSymLowerBound_of_le {m k : ℕ} (hk : k ≤ 2 ^ m) :
    fullSymLowerBound m k =
      (shellSum (m - 1) (shellIndex m k - 1) : ℝ) +
        ((shellIndex m k : ℝ) / (m : ℝ)) * ((k - shellSum m (shellIndex m k) : ℕ) : ℝ) := by
  have hfilt :
      ((Finset.range (m + 1)).filter fun l ↦ ∑ i ∈ Finset.range l, Nat.choose m i ≤ k) =
        ((Finset.range (m + 1)).filter fun l ↦ shellSum m l ≤ k) := by
    ext l
    rw [Finset.mem_filter, Finset.mem_filter]
    rfl
  rw [fullSymLowerBound_def, ite_eq_left hk]
  simp only [shellIndex, hfilt, shellSum, Nat.cast_sum]

/-- At a valid parameter triple `(l, j)` with `j * (Nat.lcm l m / l) < Nat.choose m l`,
`fullSymLowerBound m k` coincides with the right-hand side of the dimension lower bound. -/
theorem fullSymLowerBound_eq_flb {m l j k : ℕ} (hm : 1 ≤ m) (hl : l ≤ m)
    (hk : k = (∑ i ∈ Finset.range l, Nat.choose m i) + j * (Nat.lcm l m / l))
    (hlt : j * (Nat.lcm l m / l) < Nat.choose m l) :
    fullSymLowerBound m k =
      (∑ i ∈ Finset.range (l - 1), (Nat.choose (m - 1) i : ℝ)) +
        ((j * (Nat.lcm l m / m) : ℕ) : ℝ) := by
  have hk_lt_succ : k < shellSum m (l + 1) := by
    rw [hk, shellSum_succ]; change shellSum m l + _ < shellSum m l + Nat.choose m l; omega
  have hk_lt_pow : k < 2 ^ m :=
    hk_lt_succ.trans_le ((shellSum_mono m (by omega)).trans_eq (shellSum_succ_self m))
  have hidx := shellIndex_eq_of_bounds hl (hk ▸ Nat.le_add_right _ _) hk_lt_succ
  rw [fullSymLowerBound_of_le hk_lt_pow.le, hidx,
    show k - shellSum m l = j * (Nat.lcm l m / l) by rw [hk]; exact Nat.add_sub_cancel_left _ _,
    show (shellSum (m - 1) (l - 1) : ℝ) =
      ∑ i ∈ Finset.range (l - 1), (Nat.choose (m - 1) i : ℝ) by simp [shellSum]]
  congr 1
  cases l with
  | zero => simp
  | succ l' =>
    have hl₁_mul : ((l' + 1 : ℕ) : ℝ) * ((Nat.lcm (l' + 1) m / (l' + 1) : ℕ) : ℝ) =
        (Nat.lcm (l' + 1) m : ℝ) := by exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)
    have hm_mul : (m : ℝ) * ((Nat.lcm (l' + 1) m / m : ℕ) : ℝ) =
        (Nat.lcm (l' + 1) m : ℝ) := by exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_mul, Nat.cast_mul, div_mul_eq_mul_div, div_eq_iff hm_ne]
    linear_combination (j : ℝ) * (hl₁_mul.trans hm_mul.symm)

private lemma choose_div_mul_eq {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l) :
    ((l : ℝ) / (m : ℝ)) * (Nat.choose m l : ℝ) = (Nat.choose (m - 1) (l - 1) : ℝ) := by
  cases m with
  | zero => omega
  | succ m' =>
    cases l with
    | zero => omega
    | succ l' =>
      have hid : ((m' + 1 : ℕ) : ℝ) * (Nat.choose m' l' : ℝ) =
          (Nat.choose (m' + 1) (l' + 1) : ℝ) * ((l' + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq m' l'
      have hm_ne : ((m' + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, div_mul_eq_mul_div, div_eq_iff hm_ne]
      linarith

private lemma fullSymLowerBound_step {m k : ℕ} (hm : 1 ≤ m) (hk : k < 2 ^ m) :
    fullSymLowerBound m (k + 1) - fullSymLowerBound m k =
      (shellIndex m k : ℝ) / (m : ℝ) := by
  rw [fullSymLowerBound_of_le (Nat.add_one_le_of_lt hk), fullSymLowerBound_of_le hk.le]
  set l := shellIndex m k
  have hl_le : l ≤ m := shellIndex_le m k
  have hle_sum : shellSum m l ≤ k := shellSum_shellIndex_le m k
  have hlt_succ : k < shellSum m (l + 1) := lt_shellSum_shellIndex_succ hk
  have hp_succ : ((k + 1 - shellSum m l : ℕ) : ℝ) = ((k - shellSum m l : ℕ) : ℝ) + 1 := by
    rw [show k + 1 - shellSum m l = (k - shellSum m l) + 1 by omega, Nat.cast_add, Nat.cast_one]
  by_cases hcase : k + 1 < shellSum m (l + 1)
  · rw [shellIndex_eq_of_bounds hl_le (le_trans hle_sum (Nat.le_succ k)) hcase, hp_succ]; ring
  · have heq_succ : k + 1 = shellSum m (l + 1) := by omega
    by_cases hlm : l = m
    · have hk2 : k + 1 = 2 ^ m := by rw [heq_succ, hlm, shellSum_succ_self]
      have hidx2 : shellIndex m (k + 1) = l := by rw [hk2, shellIndex_two_pow, hlm]
      rw [hidx2, hp_succ]; ring
    · have hl_lt : l < m := lt_of_le_of_ne hl_le hlm
      have hlt_next : k + 1 < shellSum m (l + 2) := by
        rw [heq_succ]
        conv_rhs => rw [show l + 2 = (l + 1) + 1 by omega, shellSum_succ]
        have := Nat.choose_pos (by omega : l + 1 ≤ m); omega
      rw [shellIndex_eq_of_bounds (by omega) (le_of_eq heq_succ.symm) hlt_next, ← heq_succ,
        Nat.sub_self, Nat.cast_zero, mul_zero, add_zero, Nat.add_sub_cancel]
      have hp : ((k - shellSum m l : ℕ) : ℝ) = (Nat.choose m l : ℝ) - 1 := by
        have h1 : k + 1 = shellSum m l + Nat.choose m l := by rw [heq_succ, shellSum_succ]
        rw [show k - shellSum m l = Nat.choose m l - 1 by omega,
          Nat.cast_sub (Nat.choose_pos hl_le), Nat.cast_one]
      rw [hp]
      cases l with
      | zero => simp [shellSum_zero]
      | succ l' =>
        have hsum_succ : (shellSum (m - 1) (l' + 1) : ℝ) =
            (shellSum (m - 1) l' : ℝ) + (Nat.choose (m - 1) l' : ℝ) := by
          rw [shellSum_succ, Nat.cast_add]
        have hcm := choose_div_mul_eq hm (by omega : 1 ≤ l' + 1)
        rw [Nat.add_sub_cancel] at hcm
        rw [Nat.add_sub_cancel, hsum_succ, ← hcm]; ring

private lemma fullSymLowerBound_two_pow {m : ℕ} (hm : 1 ≤ m) :
    fullSymLowerBound m (2 ^ m) = (2 ^ (m - 1) : ℝ) := by
  rw [fullSymLowerBound_of_le (le_refl _), shellIndex_two_pow]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_m : shellSum m m = 2 ^ m - 1 := by
    have h := shellSum_succ_self m; rw [shellSum_succ, Nat.choose_self] at h; omega
  have hsum_pred : shellSum (m - 1) (m - 1) = 2 ^ (m - 1) - 1 := by
    cases m with
    | zero => omega
    | succ m' =>
      have h := shellSum_succ_self m'; rw [shellSum_succ, Nat.choose_self] at h
      rw [Nat.add_sub_cancel]; omega
  rw [show 2 ^ m - shellSum m m = 1 by have := Nat.one_le_two_pow (n := m); omega,
    hsum_pred, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
    div_self hm_ne]; ring

private lemma shellSum_succ_sub_two_mul {n s : ℕ} :
    shellSum (n + 1) (s + 1) = 2 * shellSum n s + Nat.choose n s := by
  induction s with
  | zero => simp [shellSum]
  | succ s ih => rw [shellSum_succ, ih, shellSum_succ n s, Nat.choose_succ_succ n s]; ring

private lemma mono_of_step {f : ℕ → ℝ} {b : ℕ}
    (hstep : ∀ k < b, f k ≤ f (k + 1)) {a : ℕ} (ha : a ≤ b) : f a ≤ f b := by
  suffices ∀ d, a + d ≤ b → f a ≤ f (a + d) by simpa [Nat.add_sub_of_le ha] using this (b - a)
  intro d; induction d with
  | zero => intro _; simp
  | succ d ih => intro hd; exact (ih (by omega)).trans (hstep (a + d) (by omega))

private lemma anti_of_step {f : ℕ → ℝ} {a b : ℕ}
    (hstep : ∀ k, a ≤ k → k < b → f (k + 1) ≤ f k) {c : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    f b ≤ f c ∧ f c ≤ f a := by
  have aux : ∀ x y, a ≤ x → x ≤ y → y ≤ b → f y ≤ f x := fun x y hax hxy hyb ↦ by
    suffices ∀ d, x + d ≤ b → f (x + d) ≤ f x by
      simpa [Nat.add_sub_of_le hxy] using this (y - x) (by omega)
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih => intro hd; exact (hstep (x + d) (by omega) (by omega)).trans (ih (by omega))
  exact ⟨aux c b hac hcb (le_refl b), aux a c (le_refl a) hac hcb⟩

/-- Squeeze inequality for `fullSymLowerBound`: for every $m \ge 1$ and $k \le 2^m$,
$$k - \binom{m - 1}{\lfloor m / 2 \rfloor} \le 2 \, \mathrm{fullSymLowerBound}(m, k) \le k.$$ -/
theorem fullSymLowerBound_squeeze {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ 2 ^ m) :
    (k : ℝ) - (Nat.choose (m - 1) (m / 2) : ℝ) ≤ 2 * fullSymLowerBound m k ∧
      2 * fullSymLowerBound m k ≤ (k : ℝ) := by
  let gap : ℕ → ℝ := fun j ↦ (j : ℝ) - 2 * fullSymLowerBound m j
  let k₀ := shellSum m (m / 2 + 1)
  have hk₀_le_m : m / 2 + 1 ≤ m := by omega
  have hk₀_lt_pow : k₀ < 2 ^ m :=
    (shellSum_strictMonoOn m hk₀_le_m (Nat.lt_succ_self _)).trans_le
      ((shellSum_mono m (by omega)).trans_eq (shellSum_succ_self m))
  have hgap0 : gap 0 = 0 := by
    have hidx0 : shellIndex m 0 = 0 := shellIndex_eq_of_bounds (Nat.zero_le m)
      (by rw [shellSum_zero]) (by rw [shellSum_succ, shellSum_zero, Nat.choose_zero_right]; omega)
    simp [gap, fullSymLowerBound_of_le (Nat.zero_le _), hidx0, shellSum_zero]
  have hgap_top : gap (2 ^ m) = 0 := by
    have hpow : (2 : ℝ) * (2 ^ (m - 1) : ℝ) = ((2 ^ m : ℕ) : ℝ) := by
      cases m with | zero => omega | succ m' => simp [pow_succ']
    simp only [gap, fullSymLowerBound_two_pow hm]; linarith
  have hgap_k₀ : gap k₀ = (Nat.choose (m - 1) (m / 2) : ℝ) := by
    have hidx : shellIndex m k₀ = m / 2 + 1 := shellIndex_eq_of_bounds hk₀_le_m (le_refl k₀)
      (shellSum_strictMonoOn m hk₀_le_m (Nat.lt_succ_self _))
    dsimp only [gap]
    rw [fullSymLowerBound_of_le hk₀_lt_pow.le, hidx, show k₀ - shellSum m (m / 2 + 1) = 0 from
      Nat.sub_self _, Nat.cast_zero, mul_zero, add_zero, Nat.add_sub_cancel]
    cases m with
    | zero => omega
    | succ m' =>
      dsimp only [k₀]; rw [Nat.add_sub_cancel, shellSum_succ_sub_two_mul]; push_cast; ring
  have hstep_gap : ∀ j < 2 ^ m,
      gap (j + 1) - gap j = 1 - 2 * ((shellIndex m j : ℝ) / (m : ℝ)) := fun j hj ↦ by
    have hs := fullSymLowerBound_step hm hj; simp only [gap]; push_cast; linarith
  have hstep_left : ∀ j < k₀, gap j ≤ gap (j + 1) := fun j hj ↦ by
    have hl_le : shellIndex m j ≤ m / 2 := by
      by_contra hgt; push Not at hgt
      have := shellSum_mono m (by omega : m / 2 + 1 ≤ shellIndex m j)
      have := shellSum_shellIndex_le m j; omega
    have h2l : (2 * shellIndex m j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * _ ≤ m)
    have hnonneg : 0 ≤ 1 - 2 * ((shellIndex m j : ℝ) / (m : ℝ)) := by
      rw [sub_nonneg, mul_div_assoc', div_le_one (Nat.cast_pos.mpr (by omega))]; linarith
    linarith [hstep_gap j (lt_trans hj hk₀_lt_pow)]
  have hstep_right : ∀ j, k₀ ≤ j → j < 2 ^ m → gap (j + 1) ≤ gap j := fun j hj0 hj1 ↦ by
    have hl_ge : m / 2 + 1 ≤ shellIndex m j := by
      have := lt_shellSum_shellIndex_succ hj1
      by_contra hlt_idx; push Not at hlt_idx
      have := shellSum_mono m (by omega : shellIndex m j + 1 ≤ m / 2 + 1); omega
    have h2l : (m : ℝ) ≤ 2 * (shellIndex m j : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * _)
    have hneg : 1 - 2 * ((shellIndex m j : ℝ) / (m : ℝ)) ≤ 0 := by
      rw [sub_nonpos, mul_div_assoc', one_le_div (Nat.cast_pos.mpr (by omega))]; exact h2l
    linarith [hstep_gap j hj1]
  have hbounds : 0 ≤ gap k ∧ gap k ≤ (Nat.choose (m - 1) (m / 2) : ℝ) := by
    rw [← hgap_k₀]
    rcases le_or_gt k k₀ with hle | hgt
    · exact ⟨hgap0 ▸ mono_of_step (fun j hj ↦ hstep_left j (lt_of_lt_of_le hj hle))
        (Nat.zero_le k), mono_of_step hstep_left hle⟩
    · have hpair := anti_of_step hstep_right (le_of_lt hgt) hk; exact ⟨hgap_top ▸ hpair.1, hpair.2⟩
  dsimp only [gap] at hbounds; constructor <;> linarith

/-- Asymptotic vanishing of the normalized central binomial term:
$$\lim_{m \to \infty} \frac{\binom{m - 1}{\lfloor m / 2 \rfloor}}{2^{m - 1}} = 0.$$ -/
theorem central_choose_div_two_pow_tendsto_zero :
    Filter.Tendsto (fun m : ℕ ↦ (Nat.choose (m - 1) (m / 2) : ℝ) / (2 : ℝ) ^ (m - 1))
      Filter.atTop (𝓝 0) := by
  let g : ℕ → ℝ := fun m ↦ 1 / Real.sqrt (Real.pi * (((m - 1) / 2 : ℕ) : ℝ))
  have hbound : ∀ m ≥ 3, (Nat.choose (m - 1) (m / 2) : ℝ) / (2 : ℝ) ^ (m - 1) ≤ g m := fun m hm ↦ by
    let s := (m - 1) / 2
    have hs : 1 ≤ s := by omega
    have hsqrt_pos : 0 < Real.sqrt (Real.pi * (s : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos Real.pi_pos (Nat.cast_pos.mpr (by omega)))
    rcases Nat.even_or_odd (m - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [show m - 1 = 2 * s by omega, show m / 2 = s by omega]
      have hcb := Nat.centralBinom_le_four_pow_div_sqrt_pi_mul hs
      rw [Nat.centralBinom_eq_two_mul_choose] at hcb
      rw [show (2 : ℝ) ^ (2 * s) = (4 : ℝ) ^ s by rw [pow_mul]; norm_num,
        div_le_iff₀ (pow_pos (by norm_num) s)]
      calc ((2 * s).choose s : ℝ) ≤ 4 ^ s / Real.sqrt (Real.pi * s) := hcb
        _ = (1 / Real.sqrt (Real.pi * s)) * 4 ^ s := by ring
    · rw [show m - 1 = 2 * s + 1 by omega, show m / 2 = s + 1 by omega]
      have hcb := Nat.centralBinom_le_four_pow_div_sqrt_pi_mul (by omega : 1 ≤ s + 1)
      rw [Nat.centralBinom_eq_two_mul_choose] at hcb
      have hsym : (2 * s + 1).choose s = (2 * s + 1).choose (s + 1) := by
        rw [← Nat.choose_symm (by omega : s ≤ 2 * s + 1)]; congr 1; omega
      have h2c : 2 * (2 * s + 1).choose (s + 1) = (2 * (s + 1)).choose (s + 1) := by
        rw [show 2 * (s + 1) = 2 * s + 2 by omega, Nat.choose_succ_succ (2 * s + 1) s, hsym]; ring
      have hle_next : ((2 * s + 1).choose (s + 1) : ℝ) ≤
          (1 / Real.sqrt (Real.pi * ((s + 1 : ℕ) : ℝ))) * (4 ^ (s + 1) / 2) := by
        have h1 : (2 : ℝ) * ((2 * s + 1).choose (s + 1) : ℝ) =
            ((2 * (s + 1)).choose (s + 1) : ℝ) := by exact_mod_cast h2c
        have h2 : (4 ^ (s + 1) / Real.sqrt (Real.pi * ((s + 1 : ℕ) : ℝ))) / 2 =
            (1 / Real.sqrt (Real.pi * ((s + 1 : ℕ) : ℝ))) * (4 ^ (s + 1) / 2) := by ring
        linarith
      have hpow : (2 : ℝ) ^ (2 * s + 1) = (4 : ℝ) ^ (s + 1) / 2 := by
        rw [pow_succ', show (2 : ℝ) ^ (2 * s) = (4 : ℝ) ^ s by rw [pow_mul]; norm_num, pow_succ]
        ring
      have hdiv_le : 1 / Real.sqrt (Real.pi * ((s + 1 : ℕ) : ℝ)) ≤
          1 / Real.sqrt (Real.pi * (s : ℝ)) :=
        one_div_le_one_div_of_le hsqrt_pos (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ s) Real.pi_pos.le))
      rw [hpow, div_le_iff₀ (by positivity)]
      exact hle_next.trans (mul_le_mul_of_nonneg_right hdiv_le (by positivity))
  have hg_tendsto : Filter.Tendsto g Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (Filter.Tendsto.const_mul_atTop Real.pi_pos (tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b + 1, fun m hm ↦ by omega⟩))))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_tendsto
    (Filter.Eventually.of_forall fun _ ↦ by positivity)
    (Filter.eventually_ge_atTop 3 |>.mono fun m hm ↦ hbound m hm)

/-- A fully symmetric binary linear code $\mathcal{C}$ of length $2^m$ is **optimal** at parameters
$(l, j)$ if $\dim \mathcal{C} = \sum_{i=0}^{l-1}\binom{m}{i} + j \frac{\mathrm{lcm}(l, m)}{l}$
with $j \frac{\mathrm{lcm}(l, m)}{l} < \binom{m}{l}$ and equality holds in the dimension lower
bound. -/
def IsOptimalFullySymmetric {m : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2))
    (l j : ℕ) : Prop :=
  ∃ kTilde : ℕ, IsFullySymmetricWith C kTilde ∧
    Module.finrank (ZMod 2) C =
      (∑ i ∈ Finset.range l, Nat.choose m i) + j * (Nat.lcm l m / l) ∧
    j * (Nat.lcm l m / l) < Nat.choose m l ∧
    kTilde = (∑ i ∈ Finset.range (l - 1), Nat.choose (m - 1) i) + j * (Nat.lcm l m / m)

/-- Definitional characterization of `IsOptimalFullySymmetric`. -/
theorem isOptimalFullySymmetric_def {m : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)) (l j : ℕ) :
    IsOptimalFullySymmetric C l j ↔
      ∃ kTilde : ℕ, IsFullySymmetricWith C kTilde ∧
        Module.finrank (ZMod 2) C =
          (∑ i ∈ Finset.range l, Nat.choose m i) + j * (Nat.lcm l m / l) ∧
        j * (Nat.lcm l m / l) < Nat.choose m l ∧
        kTilde = (∑ i ∈ Finset.range (l - 1), Nat.choose (m - 1) i) + j * (Nat.lcm l m / m) :=
  Iff.rfl

/-- Unfolding equivalence for `IsOptimalFullySymmetric`. -/
@[simp, grind =]
theorem isOptimalFullySymmetric_iff {m : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)} {l j : ℕ} :
    IsOptimalFullySymmetric C l j ↔
      ∃ kTilde : ℕ, IsFullySymmetricWith C kTilde ∧
        Module.finrank (ZMod 2) C =
          (∑ i ∈ Finset.range l, Nat.choose m i) + j * (Nat.lcm l m / l) ∧
        j * (Nat.lcm l m / l) < Nat.choose m l ∧
        kTilde = (∑ i ∈ Finset.range (l - 1), Nat.choose (m - 1) i) + j * (Nat.lcm l m / m) :=
  Iff.rfl

private lemma optimal_rate_squeeze {m l j : ℕ} (hm : 1 ≤ m)
    {C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)}
    (hopt : IsOptimalFullySymmetric C l j) (i : Fin m) :
    (Module.finrank (ZMod 2) C : ℝ) / (2 : ℝ) ^ m -
        (1 / 2 : ℝ) * ((Nat.choose (m - 1) (m / 2) : ℝ) / (2 : ℝ) ^ (m - 1)) ≤
      (Module.finrank (ZMod 2) (partialDerivCode i C) : ℝ) / (2 : ℝ) ^ (m - 1) ∧
    (Module.finrank (ZMod 2) (partialDerivCode i C) : ℝ) / (2 : ℝ) ^ (m - 1) ≤
      (Module.finrank (ZMod 2) C : ℝ) / (2 : ℝ) ^ m := by
  obtain ⟨kTilde, hfs, hdim, hlt, hkT⟩ := hopt
  have hl_le : l ≤ m := by
    by_contra hgt; push Not at hgt
    rw [Nat.choose_eq_zero_of_lt hgt] at hlt; exact Nat.not_lt_zero _ hlt
  have hk_le : Module.finrank (ZMod 2) C ≤ 2 ^ m := by
    simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ZMod.card] using
      Submodule.finrank_le C
  have hflb : fullSymLowerBound m (Module.finrank (ZMod 2) C) = (kTilde : ℝ) := by
    rw [fullSymLowerBound_eq_flb hm hl_le hdim hlt, hkT]; push_cast; rfl
  have hsqueeze := fullSymLowerBound_squeeze hm hk_le
  rw [hflb, ← hfs i] at hsqueeze
  have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    cases m with | zero => omega | succ m' => simp [pow_succ']
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [show (Module.finrank (ZMod 2) C : ℝ) / (2 : ℝ) ^ m -
        (1 / 2 : ℝ) * ((Nat.choose (m - 1) (m / 2) : ℝ) / (2 : ℝ) ^ (m - 1)) =
      ((Module.finrank (ZMod 2) C : ℝ) - (Nat.choose (m - 1) (m / 2) : ℝ)) / (2 : ℝ) ^ m by
      rw [h2m]; ring,
    show (Module.finrank (ZMod 2) (partialDerivCode i C) : ℝ) / (2 : ℝ) ^ (m - 1) =
      (2 * (Module.finrank (ZMod 2) (partialDerivCode i C) : ℝ)) / (2 : ℝ) ^ m by
      rw [h2m]; ring]
  exact ⟨div_le_div_of_nonneg_right hsqueeze.1 h2m_pos.le,
    div_le_div_of_nonneg_right hsqueeze.2 h2m_pos.le⟩

/-- Asymptotic derivative rate convergence: for any sequence of optimal fully symmetric codes
$\mathcal{C}_m$ of length $2^m$ whose rates converge to $R$, the rate of any partial-derivative
code $\mathcal{C}_m^{(\mathbf{e}_{i_m})}$ also converges to $R$. -/
theorem prop_fconv
    (C : ∀ m : ℕ, TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2))
    (l j : ℕ → ℕ) (R : ℝ) (m₀ : ℕ) (hm₀ : 1 ≤ m₀)
    (hopt : ∀ m ≥ m₀, IsOptimalFullySymmetric (C m) (l m) (j m))
    (hrate : Filter.Tendsto
      (fun m : ℕ ↦ (Module.finrank (ZMod 2) (C m) : ℝ) / (2 ^ m : ℝ))
      Filter.atTop (𝓝 R))
    (idx : (m : ℕ) → 1 ≤ m → Fin m) :
    Filter.Tendsto
      (fun m : ℕ ↦ if hm : 1 ≤ m then
        (Module.finrank (ZMod 2) (partialDerivCode (idx m hm) (C m)) : ℝ) / (2 ^ (m - 1) : ℝ)
      else R)
      Filter.atTop (𝓝 R) := by
  let lo : ℕ → ℝ := fun m ↦ (Module.finrank (ZMod 2) (C m) : ℝ) / (2 : ℝ) ^ m -
    (1 / 2 : ℝ) * ((Nat.choose (m - 1) (m / 2) : ℝ) / (2 : ℝ) ^ (m - 1))
  have hlo : Filter.Tendsto lo Filter.atTop (𝓝 R) := by
    have hz := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
      central_choose_div_two_pow_tendsto_zero
    rw [mul_zero] at hz
    simpa [lo, sub_zero] using hrate.sub hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hrate ?_ ?_ <;>
    filter_upwards [Filter.eventually_ge_atTop m₀] with m hm <;>
    have hm1 : 1 ≤ m := le_trans hm₀ hm <;>
    rw [dite_eq_left hm1]
  · exact (optimal_rate_squeeze hm1 (hopt m hm) (idx m hm1)).1
  · exact (optimal_rate_squeeze hm1 (hopt m hm) (idx m hm1)).2

/-- Fixed-coordinate specialization of `prop_fconv` for a fixed index `i : ℕ` once `i < m`. -/
theorem prop_fconv_fixed_idx (i : ℕ)
    (C : ∀ m : ℕ, TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2))
    (l j : ℕ → ℕ) (R : ℝ) (m₀ : ℕ) (hm₀ : 1 ≤ m₀)
    (hopt : ∀ m ≥ m₀, IsOptimalFullySymmetric (C m) (l m) (j m))
    (hrate : Filter.Tendsto
      (fun m : ℕ ↦ (Module.finrank (ZMod 2) (C m) : ℝ) / (2 ^ m : ℝ))
      Filter.atTop (𝓝 R)) :
    Filter.Tendsto
      (fun m : ℕ ↦ if hi : i < m then
        (Module.finrank (ZMod 2) (partialDerivCode ⟨i, hi⟩ (C m)) : ℝ) / (2 ^ (m - 1) : ℝ)
      else R)
      Filter.atTop (𝓝 R) := by
  let m₀' := max m₀ (i + 1)
  let idx : (m : ℕ) → 1 ≤ m → Fin m := fun m hm ↦ if hi : i < m then ⟨i, hi⟩ else ⟨0, hm⟩
  refine (prop_fconv C l j R m₀' (le_trans hm₀ (le_max_left _ _))
    (fun m hm ↦ hopt m (le_trans (le_max_left _ _) hm)) hrate idx).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop m₀'] with m hm
  have him : i < m := lt_of_lt_of_le (Nat.lt_succ_self i) (le_trans (le_max_right _ _) hm)
  have hm1 : 1 ≤ m := by omega
  have hidx : idx m hm1 = ⟨i, him⟩ := dite_eq_left him
  rw [dite_eq_left hm1, dite_eq_left him, hidx]

/-- Legeay's halving bound for fully symmetric codes: if $\mathcal{C}$ is fully symmetric with
partial-derivative dimension $\tilde{k}$ and its permutation automorphism group contains a
coordinate translation $\mathbf{x} \mapsto \mathbf{x} + \mathbf{e}_i$, then
$2 \tilde{k} \le \dim \mathcal{C}$. -/
theorem legeay_half_dim_bound {m kTilde : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)}
    (hfs : IsFullySymmetricWith C kTilde)
    (htrans : ∃ i : Fin m,
      LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.addRight (Pi.single i 1)) ∈
        TauCeti.permutationAut C) :
    2 * kTilde ≤ Module.finrank (ZMod 2) C := by
  obtain ⟨i, hi⟩ := htrans; rw [← hfs i]; exact two_mul_finrank_partialDerivCode_le i C hi

end Asymptotics

/-! ### 4. Biregular families, optimal monomial code realization, and Example 1 -/

section BiregularAndExamples

/-- A family `F` of subsets of `Fin m` is **$(d_L, l)$-biregular** if every subset in `F` has size
`l` and every coordinate `i : Fin m` lies in exactly `dL` subsets of `F`. -/
def IsBiregularFamily {m : ℕ} (l : ℕ) (F : Finset (Finset (Fin m))) (dL : ℕ) : Prop :=
  (∀ S ∈ F, S.card = l) ∧ (∀ i : Fin m, (F.filter fun S ↦ i ∈ S).card = dL)

/-- Definitional characterization of `IsBiregularFamily`. -/
theorem isBiregularFamily_def {m : ℕ} (l : ℕ) (F : Finset (Finset (Fin m))) (dL : ℕ) :
    IsBiregularFamily l F dL ↔
      (∀ S ∈ F, S.card = l) ∧ (∀ i : Fin m, (F.filter fun S ↦ i ∈ S).card = dL) :=
  Iff.rfl

/-- Unfolding equivalence for `IsBiregularFamily`. -/
@[simp, grind =]
theorem isBiregularFamily_iff {m l : ℕ} {F : Finset (Finset (Fin m))} {dL : ℕ} :
    IsBiregularFamily l F dL ↔
      (∀ S ∈ F, S.card = l) ∧ (∀ i : Fin m, (F.filter fun S ↦ i ∈ S).card = dL) :=
  Iff.rfl

private def subsetIndicatorVec {m : ℕ} (S : Finset (Fin m)) : Fin m → ZMod 2 :=
  fun j ↦ if j ∈ S then 1 else 0

private lemma subsetIndicatorVec_injective {m : ℕ} :
    Function.Injective (@subsetIndicatorVec m) := fun S T h ↦ by
  ext j; have hj := congrFun h j
  by_cases hjS : j ∈ S <;> by_cases hjT : j ∈ T <;> simp [subsetIndicatorVec, hjS, hjT] at hj ⊢

private lemma hammingNorm_subsetIndicatorVec {m : ℕ} (S : Finset (Fin m)) :
    hammingNorm (subsetIndicatorVec S) = S.card := by
  have hfilt : (Finset.univ.filter fun j : Fin m ↦ subsetIndicatorVec S j ≠ 0) = S := by
    ext j; by_cases hj : j ∈ S <;> simp [subsetIndicatorVec, hj]
  change (Finset.univ.filter fun j : Fin m ↦ subsetIndicatorVec S j ≠ 0).card = S.card
  rw [hfilt]

private lemma card_shell_lt_coord_eq_one {m l : ℕ} (i : Fin m) :
    ((Finset.univ.filter fun v : Fin m → ZMod 2 ↦ hammingNorm v < l).filter
        fun v ↦ v i = 1).card =
      ∑ s ∈ Finset.range (l - 1), Nat.choose (m - 1) s := by
  cases l with
  | zero => simp
  | succ l' =>
    classical
    let U : Finset (Fin m) := Finset.univ.erase i
    have hU : U.card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hbij :
        ((Finset.univ.filter fun v : Fin m → ZMod 2 ↦ hammingNorm v < l' + 1).filter
            fun v ↦ v i = 1).card = (U.powerset.filter fun T ↦ T.card < l').card := by
      refine Finset.card_bij
        (fun v _ ↦ (Finset.univ.filter fun j : Fin m ↦ v j ≠ 0).erase i) ?_ ?_ ?_
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hv_lt, hvi⟩
        have hv_lt' := (Finset.mem_filter.mp hv_lt).2
        have hdrop := Finset.card_erase_add_one
          (s := Finset.univ.filter fun j : Fin m ↦ v j ≠ 0)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hvi]; decide⟩)
        change ((Finset.univ.filter fun j : Fin m ↦ v j ≠ 0).erase i).card + 1 =
          hammingNorm v at hdrop
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun j hj ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩,
          by omega⟩
      · intro u hu v hv heq; ext j
        by_cases hji : j = i
        · subst hji; exact (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
        · have hnz : u j ≠ 0 ↔ v j ≠ 0 := by
            simpa [Finset.mem_erase, Finset.mem_filter, hji] using Finset.ext_iff.mp heq j
          rcases zmod_two_cases (u j) with hu' | hu' <;> rcases zmod_two_cases (v j) with hv' | hv'
          all_goals simp [hu', hv'] at hnz ⊢
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTU, hTlt⟩
        have hiT : i ∉ T := fun hi ↦ (Finset.mem_erase.mp ((Finset.mem_powerset.mp hTU) hi)).1 rfl
        let v : Fin m → ZMod 2 := fun j ↦ if j = i ∨ j ∈ T then 1 else 0
        have hsupp : (Finset.univ.filter fun j : Fin m ↦ v j ≠ 0) = insert i T := by
          ext j; by_cases hji : j = i <;> by_cases hjT : j ∈ T <;> simp [v, hji, hjT]
        have hnorm : hammingNorm v = T.card + 1 := by
          change (Finset.univ.filter fun j : Fin m ↦ v j ≠ 0).card = T.card + 1
          rw [hsupp, Finset.card_insert_of_notMem hiT]
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
          by simp [v]⟩, by rw [hsupp, Finset.erase_insert hiT]⟩
    rw [hbij, Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range l')
      (fun T hT ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hT).2)]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hfib : ((U.powerset.filter fun T ↦ T.card < l').filter fun T ↦ T.card = s) =
        U.powersetCard s := by
      ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powerset]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ Finset.mem_range.mp hs⟩, h.2⟩⟩
    rw [hfib, Finset.card_powersetCard, hU]

/-- Realizing optimal fully symmetric monomial codes from biregular families: adding indicator
exponent vectors of a `(dL, l)`-biregular family `F` to `{v | hammingNorm v < l}` produces a
monomial code of dimension `(∑ i < l, m.choose i) + F.card` that is fully symmetric with
partial-derivative dimension `(∑ i < l - 1, (m - 1).choose i) + dL`. -/
theorem exists_optimal_monomialCode_of_isBiregularFamily {m l dL : ℕ}
    {F : Finset (Finset (Fin m))} (hF : IsBiregularFamily l F dL) :
    ∃ C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2),
      IsMonomialCode C ∧
      Module.finrank (ZMod 2) C = (∑ i ∈ Finset.range l, Nat.choose m i) + F.card ∧
      IsFullySymmetricWith C ((∑ i ∈ Finset.range (l - 1), Nat.choose (m - 1) i) + dL) := by
  let M_lt : Finset (Fin m → ZMod 2) := Finset.univ.filter fun v ↦ hammingNorm v < l
  let M_F : Finset (Fin m → ZMod 2) := F.image subsetIndicatorVec
  have hdisj : Disjoint M_lt M_F := Finset.disjoint_left.mpr fun v hv_lt hv_F ↦ by
    rcases Finset.mem_image.mp hv_F with ⟨S, hSF, rfl⟩
    have := (Finset.mem_filter.mp hv_lt).2
    have := (hammingNorm_subsetIndicatorVec S).trans (hF.1 S hSF); omega
  refine ⟨monomialCode (M_lt ∪ M_F), isMonomialCode_monomialCode _, ?_, fun i ↦ ?_⟩
  · rw [finrank_monomialCode, Finset.card_union_of_disjoint hdisj, shell_sum_card_lt,
      Finset.card_image_of_injective F subsetIndicatorVec_injective]
  · have hbool : boolMonomial (m := m) = fun v x ↦ ∏ j, x j ^ (v j).val := funext boolMonomial_def
    rw [monomialCode_def, hbool, finrank_partialDerivCode_span_boolMonomial]
    have hfilt_union : ((M_lt ∪ M_F).filter fun v ↦ v i = 1) =
        (M_lt.filter fun v ↦ v i = 1) ∪ (M_F.filter fun v ↦ v i = 1) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    have hdisj_filt :=
      hdisj.mono (Finset.filter_subset (fun v ↦ v i = 1) M_lt)
        (Finset.filter_subset (fun v ↦ v i = 1) M_F)
    have hsupp : ∀ S : Finset (Fin m),
        (Finset.univ.filter fun j : Fin m ↦ subsetIndicatorVec S j = 1) = S := fun S ↦ by
      ext j; by_cases hj : j ∈ S <;> simp [subsetIndicatorVec, hj]
    have hcard_F : (M_F.filter fun v ↦ v i = 1).card = dL := by
      rw [← hF.2 i]
      refine Finset.card_bij (fun v _ ↦ Finset.univ.filter fun j : Fin m ↦ v j = 1) ?_ ?_ ?_
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvMF, hvi⟩
        rcases Finset.mem_image.mp hvMF with ⟨S, hSF, rfl⟩
        rw [hsupp S, Finset.mem_filter]
        exact ⟨hSF, by by_contra hiS; simp [subsetIndicatorVec, hiS] at hvi⟩
      · intro u hu v hv heq
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hu).1 with ⟨S₁, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hv).1 with ⟨S₂, _, rfl⟩
        rw [hsupp S₁, hsupp S₂] at heq; subst heq; rfl
      · intro S hS; rcases Finset.mem_filter.mp hS with ⟨hSF, hiS⟩
        exact ⟨subsetIndicatorVec S, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hSF,
          by simp [subsetIndicatorVec, hiS]⟩, hsupp S⟩
    rw [hfilt_union, Finset.card_union_of_disjoint hdisj_filt, card_shell_lt_coord_eq_one, hcard_F]

/-- Explicit biregular subgraph realization for `m = 4, l = 2`: for every `j ≤ 3`, there exists a
`(j, 2)`-biregular family `F` on `Fin 4` of cardinality `2 * j` (recovering the matching
`{{0, 1}, {2, 3}}` at `j = 1`). -/
theorem exists_biregular_four_two (j : ℕ) (hj : j ≤ 3) :
    ∃ F : Finset (Finset (Fin 4)), IsBiregularFamily (m := 4) 2 F j ∧ F.card = 2 * j := by
  interval_cases j
  · exact ⟨∅, ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ ↦ rfl⟩, rfl⟩
  · exact ⟨{ {0, 1}, {2, 3} }, isBiregularFamily_iff.mpr (by decide), by decide⟩
  · exact ⟨{ {0, 1}, {2, 3}, {0, 2}, {1, 3} }, isBiregularFamily_iff.mpr (by decide), by decide⟩
  · exact ⟨{ {0, 1}, {2, 3}, {0, 2}, {1, 3}, {0, 3}, {1, 2} },
      isBiregularFamily_iff.mpr (by decide), by decide⟩

/-- Optimal fully symmetric monomial code realizations for `(m = 4, l = 2, j ≤ 2)` from
`exists_biregular_four_two`. -/
theorem exists_optimal_monomialCode_four_two (j : ℕ) (hj : j ≤ 2) :
    ∃ C : TauCeti.LinearCode (ZMod 2) (Fin 4 → ZMod 2),
      IsMonomialCode C ∧ IsOptimalFullySymmetric C 2 j := by
  obtain ⟨F, hF, hcard⟩ := exists_biregular_four_two j (by omega)
  obtain ⟨C, hmono, hdim, hfs⟩ := exists_optimal_monomialCode_of_isBiregularFamily hF
  have hlcm : Nat.lcm 2 4 = 4 := by decide
  have hc42 : Nat.choose 4 2 = 6 := by decide
  refine ⟨C, hmono, _, hfs, ?_, ?_, ?_⟩ <;> simp [hdim, hcard, hlcm, hc42] <;> omega

private lemma inj_finset_shift_orbit {m' l : ℕ} {S₀ : Finset (Fin (m' + 1))}
    (hS₀ : S₀.card = l) (hcop : Nat.Coprime l (m' + 1)) :
    Function.Injective (fun k : Fin (m' + 1) ↦ S₀.image (· + k)) := by
  intro a b hab
  let d : Fin (m' + 1) := a - b
  have hstab : S₀.image (· + d) = S₀ := by
    have hsub := congrArg (Finset.image (· + (-b))) hab
    have hlhs : (S₀.image (· + a)).image (· + (-b)) = S₀.image (· + d) := by
      rw [Finset.image_image]
      exact Finset.image_congr fun x _ ↦ by simp [d, sub_eq_add_neg, add_assoc]
    have hrhs : (S₀.image (· + b)).image (· + (-b)) = S₀ := by rw [Finset.image_image]; simp
    rwa [hlhs, hrhs] at hsub
  have hpow : ∀ n : ℕ, S₀.image (· + (n • d)) = S₀ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : S₀.image (· + ((n + 1) • d)) = (S₀.image (· + (n • d))).image (· + d) := by
        rw [Finset.image_image]
        exact Finset.image_congr fun x _ ↦ by
          dsimp only [Function.comp_apply]; rw [succ_nsmul, add_assoc]
      rw [hstep, ih, hstab]
  let H : AddSubgroup (Fin (m' + 1)) := AddSubgroup.zmultiples d
  let r : ℕ := addOrderOf d
  have hr_dvd_m : r ∣ (m' + 1) := by simpa [r, Fintype.card_fin] using addOrderOf_dvd_card (x := d)
  have hr_pos : 0 < r := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite d)
  have hr_dvd_l : r ∣ l := by
    let S₀_coset : Finset (Fin (m' + 1) ⧸ H) := S₀.image QuotientAddGroup.mk
    have hcard_prod : S₀.card = S₀_coset.card * r := by
      rw [Finset.card_eq_sum_card_fiberwise (f := QuotientAddGroup.mk) (s := S₀)
        (t := S₀_coset) (fun x hx ↦ Finset.mem_image_of_mem _ hx)]
      have hfib : ∀ q ∈ S₀_coset, (S₀.filter fun x ↦ QuotientAddGroup.mk x = q).card = r := by
        intro q hq; rcases Finset.mem_image.mp hq with ⟨x₀, hx₀, rfl⟩
        have hH_card : (Finset.univ : Finset H).card = r := by
          rw [Finset.card_univ, Fintype.card_eq_nat_card]; simpa [H, r] using Nat.card_zmultiples d
        rw [← hH_card]
        refine Finset.card_bij (fun x hx ↦ (⟨x - x₀, by
          have hq := (Finset.mem_filter.mp hx).2
          rw [QuotientAddGroup.eq, neg_add_eq_sub] at hq
          exact H.neg_mem_iff.mp (by simpa [sub_eq_add_neg, add_comm] using hq)⟩ : H))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ heq ↦ sub_left_inj.mp (Subtype.ext_iff.mp heq)) fun h _ ↦ by
          obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h.2
          let t : ℕ := (k % (r : ℤ)).toNat
          have ht : t • d = h.1 := by
            have hmul_zero : ((r : ℤ) * (k / (r : ℤ))) • d = 0 := by
              rw [mul_comm, mul_zsmul, natCast_zsmul, addOrderOf_nsmul_eq_zero, smul_zero]
            have hnn := Int.emod_nonneg k (Nat.cast_ne_zero.mpr hr_pos.ne')
            rw [← natCast_zsmul d t, Int.toNat_of_nonneg hnn, ← hk]
            conv_rhs => rw [← Int.mul_ediv_add_emod k r, add_zsmul, hmul_zero, zero_add]
          refine ⟨x₀ + t • d, Finset.mem_filter.mpr ⟨?_, ?_⟩, Subtype.ext (by simp [ht])⟩
          · rw [← hpow t]; exact Finset.mem_image_of_mem _ hx₀
          · rw [QuotientAddGroup.eq, neg_add_eq_sub, show x₀ - (x₀ + t • d) = -(t • d) by abel, ht]
            exact H.neg_mem h.2
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    rw [← hS₀, hcard_prod]; exact dvd_mul_left r S₀_coset.card
  have hd_zero : r • d = 0 := addOrderOf_nsmul_eq_zero (x := d)
  rw [Nat.eq_one_of_dvd_coprimes hcop hr_dvd_l hr_dvd_m, one_nsmul] at hd_zero
  exact sub_eq_zero.mp hd_zero

/-- Coprime cyclic-orbit realization: whenever `1 ≤ l`, `l ≤ m`, and `Nat.Coprime l m`, taking the
cyclic shift orbit of an `l`-subset of `Fin m` yields an `(l, l)`-biregular family of size
`m = Nat.lcm l m / l` (with `Nat.lcm l m / m = l`). -/
theorem exists_biregular_of_coprime {m l : ℕ} (hl : 1 ≤ l) (hlm : l ≤ m)
    (hcop : Nat.Coprime l m) :
    ∃ F : Finset (Finset (Fin m)),
      IsBiregularFamily l F l ∧ F.card = Nat.lcm l m / l ∧ Nat.lcm l m / m = l := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let S₀ : Finset (Fin (m' + 1)) := Finset.univ.filter fun x : Fin (m' + 1) ↦ x.1 < l
  have hS₀_card : S₀.card = l := by
    rw [← Finset.card_range l]
    refine Finset.card_bij (fun x _ ↦ x.1)
      (fun _ hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ heq ↦ Fin.ext heq) fun a ha ↦ ?_
    exact ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩
  let φ : Fin (m' + 1) → Finset (Fin (m' + 1)) := fun k ↦ S₀.image (· + k)
  have hφ_inj : Function.Injective φ := inj_finset_shift_orbit hS₀_card hcop
  let F : Finset (Finset (Fin (m' + 1))) := Finset.univ.image φ
  have hF_card : F.card = m' + 1 := by
    rw [Finset.card_image_of_injective Finset.univ hφ_inj, Finset.card_univ, Fintype.card_fin]
  have hlcm := hcop.lcm_eq_mul
  refine ⟨F, ⟨fun S hS ↦ ?_, fun i ↦ ?_⟩,
    hF_card.trans (by rw [hlcm, Nat.mul_div_right _ (by omega)]),
    by rw [hlcm, Nat.mul_div_left _ (Nat.succ_pos m')]⟩
  · rcases Finset.mem_image.mp hS with ⟨k, _, rfl⟩
    rw [Finset.card_image_of_injective S₀ (add_left_injective k), hS₀_card]
  · rw [← hS₀_card]
    refine Finset.card_bij (fun S hS ↦ i - Classical.choose (Finset.mem_image.mp
      (Finset.mem_filter.mp hS).1)) ?_ ?_ ?_
    · intro S hS; rcases Finset.mem_filter.mp hS with ⟨hSF, hiS⟩
      rw [← (Classical.choose_spec (Finset.mem_image.mp hSF)).2] at hiS
      rcases Finset.mem_image.mp hiS with ⟨x, hx, hxk⟩
      rwa [show i - Classical.choose (Finset.mem_image.mp hSF) = x by rw [← hxk]; abel]
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [← (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hS₁).1)).2,
        ← (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hS₂).1)).2,
        sub_right_inj.mp heq]
    · intro x hx
      have hmem : φ (i - x) ∈ F := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      refine ⟨φ (i - x), Finset.mem_filter.mpr ⟨hmem, Finset.mem_image.mpr ⟨x, hx, by abel⟩⟩, ?_⟩
      rw [hφ_inj (Classical.choose_spec (Finset.mem_image.mp hmem)).2]; abel

/-- Optimal fully symmetric monomial code realizations from the coprime cyclic-orbit family at
`j = 1` whenever `1 ≤ l`, `l ≤ m`, `Nat.Coprime l m`, and `m < Nat.choose m l`. -/
theorem exists_optimal_monomialCode_of_coprime {m l : ℕ} (hl : 1 ≤ l)
    (hlm : l ≤ m) (hcop : Nat.Coprime l m) (hlt : m < Nat.choose m l) :
    ∃ C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2),
      IsMonomialCode C ∧ IsOptimalFullySymmetric C l 1 := by
  obtain ⟨F, hF, hFl, hFm⟩ := exists_biregular_of_coprime hl hlm hcop
  obtain ⟨C, hmono, hdim, hfs⟩ := exists_optimal_monomialCode_of_isBiregularFamily hF
  refine ⟨C, hmono, _, hfs, ?_, ?_, ?_⟩
  · rw [hdim, hFl, one_mul]
  · rw [one_mul, hcop.lcm_eq_mul, Nat.mul_div_right _ (by omega)]; exact hlt
  · rw [hFm, one_mul]

/-- Four RREF polynomial generators for Example 1 (`fulsim.tex`, $m = 4, r = 2, k = 4$) with
arbitrary binary entries `a r` in the $x_0 x_1$ column and `b r` in the $x_2 x_3$ column. -/
def exampleOneRow (a b : Fin 4 → ZMod 2) : Fin 4 → ((Fin 4 → ZMod 2) → ZMod 2)
  | 0 => a 0 • boolMonomial ![1, 1, 0, 0] + boolMonomial ![1, 0, 1, 0] +
      b 0 • boolMonomial ![0, 0, 1, 1]
  | 1 => a 1 • boolMonomial ![1, 1, 0, 0] + boolMonomial ![1, 0, 0, 1] +
      b 1 • boolMonomial ![0, 0, 1, 1]
  | 2 => a 2 • boolMonomial ![1, 1, 0, 0] + boolMonomial ![0, 1, 1, 0] +
      b 2 • boolMonomial ![0, 0, 1, 1]
  | 3 => a 3 • boolMonomial ![1, 1, 0, 0] + boolMonomial ![0, 1, 0, 1] +
      b 3 • boolMonomial ![0, 0, 1, 1]

/-- Homogeneous degree-2 polynomial code of Example 1 (`fulsim.tex`, $m = 4, r = 2, k = 4$) with
arbitrary binary `*` entries `a, b : Fin 4 → ZMod 2`. -/
def exampleOnePolyCode (a b : Fin 4 → ZMod 2) : TauCeti.LinearCode (ZMod 2) (Fin 4 → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (exampleOneRow a b))

/-- Definitional formula for `exampleOnePolyCode`. -/
theorem exampleOnePolyCode_def (a b : Fin 4 → ZMod 2) :
    exampleOnePolyCode a b = Submodule.span (ZMod 2) (Set.range (exampleOneRow a b)) :=
  rfl

private lemma two_le_finrank_of_dual_eval {i : Fin 4}
    {C : TauCeti.LinearCode (ZMod 2) (Fin 4 → ZMod 2)}
    (u₀ u₁ : partialDerivCode i C) (p₀ p₁ : HyperplaneCoord i)
    (h00 : u₀.1 p₀ = 1) (h01 : u₀.1 p₁ = 0) (h10 : u₁.1 p₀ = 0) (h11 : u₁.1 p₁ = 1) :
    2 ≤ Module.finrank (ZMod 2) (partialDerivCode i C) := by
  have hli : LinearIndependent (ZMod 2) ![u₀, u₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hev : ∀ p : HyperplaneCoord i, c 0 * u₀.1 p + c 1 * u₁.1 p = 0 := fun p ↦ by
      have h := congrFun (congrArg Subtype.val hc) p
      simpa [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
    intro k
    fin_cases k
    · simpa [h00, h10] using hev p₀
    · simpa [h01, h11] using hev p₁
  simpa using hli.fintype_card_le_finrank

private lemma example_one_deriv_eval_eq (c₁ c₂ : ZMod 2) (i : Fin 4) (u : Fin 4 → ZMod 2)
    (p : Fin 4 → ZMod 2) (y : ZMod 2)
    (h1 : boolMonomial ![1, 1, 0, 0] (p + Pi.single i 1) = 0 ∧
      boolMonomial ![1, 1, 0, 0] p = 0)
    (hu : boolMonomial u (p + Pi.single i 1) + boolMonomial u p = y)
    (h2 : boolMonomial ![0, 0, 1, 1] (p + Pi.single i 1) = 0 ∧
      boolMonomial ![0, 0, 1, 1] p = 0) :
    (c₁ * boolMonomial ![1, 1, 0, 0] (p + Pi.single i 1) + boolMonomial u (p + Pi.single i 1) +
        c₂ * boolMonomial ![0, 0, 1, 1] (p + Pi.single i 1)) +
      (c₁ * boolMonomial ![1, 1, 0, 0] p + boolMonomial u p +
        c₂ * boolMonomial ![0, 0, 1, 1] p) = y := by
  rw [h1.1, h1.2, h2.1, h2.2]
  simpa using hu

private lemma two_le_finrank_exampleOnePolyCode (a b : Fin 4 → ZMod 2) (i r₀ r₁ : Fin 4)
    (p₀ p₁ : Fin 4 → ZMod 2) (hp₀ : p₀ i = 0) (hp₁ : p₁ i = 0)
    (h00 : exampleOneRow a b r₀ (p₀ + Pi.single i 1) + exampleOneRow a b r₀ p₀ = 1)
    (h01 : exampleOneRow a b r₀ (p₁ + Pi.single i 1) + exampleOneRow a b r₀ p₁ = 0)
    (h10 : exampleOneRow a b r₁ (p₀ + Pi.single i 1) + exampleOneRow a b r₁ p₀ = 0)
    (h11 : exampleOneRow a b r₁ (p₁ + Pi.single i 1) + exampleOneRow a b r₁ p₁ = 1) :
    2 ≤ Module.finrank (ZMod 2) (partialDerivCode i (exampleOnePolyCode a b)) := by
  have hm₀ : partialDerivRestrict i (exampleOneRow a b r₀) ∈
      partialDerivCode i (exampleOnePolyCode a b) :=
    ⟨exampleOneRow a b r₀, by rw [exampleOnePolyCode_def]; exact Submodule.subset_span ⟨r₀, rfl⟩,
      rfl⟩
  have hm₁ : partialDerivRestrict i (exampleOneRow a b r₁) ∈
      partialDerivCode i (exampleOnePolyCode a b) :=
    ⟨exampleOneRow a b r₁, by rw [exampleOnePolyCode_def]; exact Submodule.subset_span ⟨r₁, rfl⟩,
      rfl⟩
  let q₀ : HyperplaneCoord i := ⟨p₀, hp₀⟩
  let q₁ : HyperplaneCoord i := ⟨p₁, hp₁⟩
  refine two_le_finrank_of_dual_eval ⟨_, hm₀⟩ ⟨_, hm₁⟩ q₀ q₁
    (by dsimp only; rw [partialDerivRestrict_apply, partialDeriv_apply_zmod_two]; exact h00)
    (by dsimp only; rw [partialDerivRestrict_apply, partialDeriv_apply_zmod_two]; exact h01)
    (by dsimp only; rw [partialDerivRestrict_apply, partialDeriv_apply_zmod_two]; exact h10)
    (by dsimp only; rw [partialDerivRestrict_apply, partialDeriv_apply_zmod_two]; exact h11)

/-- **Example 1 (`fulsim.tex`, general polynomial code)**: for arbitrary binary entries
`a, b : Fin 4 → ZMod 2` in the two non-pivot columns (`x_0 x_1` and `x_2 x_3`), the RREF
generator matrix defines a `(16, 4)` subcode of $\mathrm{RM}(2, 4)$ whose four partial-derivative
codes all have dimension at least `2`, and at `a = 0, b = 0` it coincides with the monomial code
spanned by `{x_0 x_2, x_0 x_3, x_1 x_2, x_1 x_3}`. -/
theorem example_one_m4_r2_k4_poly (a b : Fin 4 → ZMod 2) :
    Module.finrank (ZMod 2) (exampleOnePolyCode a b) = 4 ∧
    exampleOnePolyCode a b ≤ rmCode 2 4 ∧
    (∀ i : Fin 4, 2 ≤ Module.finrank (ZMod 2) (partialDerivCode i (exampleOnePolyCode a b))) ∧
    exampleOnePolyCode 0 0 =
      monomialCode {![1, 0, 1, 0], ![1, 0, 0, 1], ![0, 1, 1, 0], ![0, 1, 0, 1]} := by
  have hli : LinearIndependent (ZMod 2) (exampleOneRow a b) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcoeff : ∀ v : Fin 4 → ZMod 2,
        ((boolMonomialBasis 4).repr (∑ r : Fin 4, c r • exampleOneRow a b r)) v = 0 := fun v ↦ by
      rw [hc, map_zero, Finsupp.zero_apply]
    have hbasis_self : ∀ u v : Fin 4 → ZMod 2,
        ((boolMonomialBasis 4).repr (boolMonomial u)) v = if u = v then 1 else 0 := fun u v ↦ by
      rw [← boolMonomialBasis_apply, (boolMonomialBasis 4).repr_self, Finsupp.single_apply]
    intro r
    fin_cases r
    · have h := hcoeff ![1, 0, 1, 0]
      simp only [map_smul, Fin.sum_univ_four, exampleOneRow, map_add, Finsupp.coe_add,
        Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbasis_self] at h
      have hd :
          ((if (![1, 1, 0, 0] : Fin 4 → ZMod 2) = ![1, 0, 1, 0] then (1 : ZMod 2) else 0) = 0) ∧
          ((if (![1, 0, 1, 0] : Fin 4 → ZMod 2) = ![1, 0, 1, 0] then (1 : ZMod 2) else 0) = 1) ∧
          ((if (![0, 0, 1, 1] : Fin 4 → ZMod 2) = ![1, 0, 1, 0] then (1 : ZMod 2) else 0) = 0) ∧
          ((if (![1, 0, 0, 1] : Fin 4 → ZMod 2) = ![1, 0, 1, 0] then (1 : ZMod 2) else 0) = 0) ∧
          ((if (![0, 1, 1, 0] : Fin 4 → ZMod 2) = ![1, 0, 1, 0] then (1 : ZMod 2) else 0) = 0) ∧
          ((if (![0, 1, 0, 1] : Fin 4 → ZMod 2) = ![1, 0, 1, 0] then (1 : ZMod 2) else 0) = 0) := by
        decide
      simpa [hd] using h
    · have h := hcoeff ![1, 0, 0, 1]
      simp only [map_smul, Fin.sum_univ_four, exampleOneRow, map_add, Finsupp.coe_add,
        Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbasis_self] at h
      have hd :
          ((if (![1, 1, 0, 0] : Fin 4 → ZMod 2) = ![1, 0, 0, 1] then (1 : ZMod 2) else 0) = 0) ∧
          ((if (![1, 0, 1, 0] : Fin 4 → ZMod 2) = ![1, 0, 0, 1] then (1 : ZMod 2) else 0) = 0) ∧
          ((if (![0, 0, 1, 1] : Fin 4 → ZMod 2) = ![1, 0, 0, 1] then (1 : ZMod 2) else 0) = 0) ∧
          ((if (![1, 0, 0, 1] : Fin 4 → ZMod 2) = ![1, 0, 0, 1] then (1 : ZMod 2) else 0) = 1) ∧
          ((if (![0, 1, 1, 0] : Fin 4 → ZMod 2) = ![1, 0, 0, 1] then (1 : ZMod 2) else 0) = 0) ∧
          ((if (![0, 1, 0, 1] : Fin 4 → ZMod 2) = ![1, 0, 0, 1] then (1 : ZMod 2) else 0) = 0) := by
        decide
      simpa [hd] using h
    · have h := hcoeff ![0, 1, 1, 0]
      simp only [map_smul, Fin.sum_univ_four, exampleOneRow, map_add, Finsupp.coe_add,
        Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbasis_self] at h
      have hd :
          ((if (![1, 1, 0, 0] : Fin 4 → ZMod 2) = ![0, 1, 1, 0] then (1 : ZMod 2) else 0) = 0) ∧
          ((if (![1, 0, 1, 0] : Fin 4 → ZMod 2) = ![0, 1, 1, 0] then (1 : ZMod 2) else 0) = 0) ∧
          ((if (![0, 0, 1, 1] : Fin 4 → ZMod 2) = ![0, 1, 1, 0] then (1 : ZMod 2) else 0) = 0) ∧
          ((if (![1, 0, 0, 1] : Fin 4 → ZMod 2) = ![0, 1, 1, 0] then (1 : ZMod 2) else 0) = 0) ∧
          ((if (![0, 1, 1, 0] : Fin 4 → ZMod 2) = ![0, 1, 1, 0] then (1 : ZMod 2) else 0) = 1) ∧
          ((if (![0, 1, 0, 1] : Fin 4 → ZMod 2) = ![0, 1, 1, 0] then (1 : ZMod 2) else 0) = 0) := by
        decide
      simpa [hd] using h
    · have h := hcoeff ![0, 1, 0, 1]
      simp only [map_smul, Fin.sum_univ_four, exampleOneRow, map_add, Finsupp.coe_add,
        Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbasis_self] at h
      have hd :
          ((if (![1, 1, 0, 0] : Fin 4 → ZMod 2) = ![0, 1, 0, 1] then (1 : ZMod 2) else 0) = 0) ∧
          ((if (![1, 0, 1, 0] : Fin 4 → ZMod 2) = ![0, 1, 0, 1] then (1 : ZMod 2) else 0) = 0) ∧
          ((if (![0, 0, 1, 1] : Fin 4 → ZMod 2) = ![0, 1, 0, 1] then (1 : ZMod 2) else 0) = 0) ∧
          ((if (![1, 0, 0, 1] : Fin 4 → ZMod 2) = ![0, 1, 0, 1] then (1 : ZMod 2) else 0) = 0) ∧
          ((if (![0, 1, 1, 0] : Fin 4 → ZMod 2) = ![0, 1, 0, 1] then (1 : ZMod 2) else 0) = 0) ∧
          ((if (![0, 1, 0, 1] : Fin 4 → ZMod 2) = ![0, 1, 0, 1] then (1 : ZMod 2) else 0) = 1) := by
        decide
      simpa [hd] using h
  have hdim : Module.finrank (ZMod 2) (exampleOnePolyCode a b) = 4 := by
    rw [exampleOnePolyCode_def, finrank_span_eq_card hli, Fintype.card_fin]
  have hsub : exampleOnePolyCode a b ≤ rmCode 2 4 := by
    rw [exampleOnePolyCode_def, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    have hmem : ∀ v : Fin 4 → ZMod 2, hammingNorm v ≤ 2 → boolMonomial v ∈ rmCode 2 4 :=
      fun v hv ↦ by
        rw [rmCode_eq_monomialCode, monomialCode_def]
        exact Submodule.subset_span (Set.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ v, hv⟩))
    fin_cases r
    · exact add_mem (add_mem (Submodule.smul_mem _ _ (hmem _ (by decide))) (hmem _ (by decide)))
        (Submodule.smul_mem _ _ (hmem _ (by decide)))
    · exact add_mem (add_mem (Submodule.smul_mem _ _ (hmem _ (by decide))) (hmem _ (by decide)))
        (Submodule.smul_mem _ _ (hmem _ (by decide)))
    · exact add_mem (add_mem (Submodule.smul_mem _ _ (hmem _ (by decide))) (hmem _ (by decide)))
        (Submodule.smul_mem _ _ (hmem _ (by decide)))
    · exact add_mem (add_mem (Submodule.smul_mem _ _ (hmem _ (by decide))) (hmem _ (by decide)))
        (Submodule.smul_mem _ _ (hmem _ (by decide)))
  have hderiv : ∀ i : Fin 4,
      2 ≤ Module.finrank (ZMod 2) (partialDerivCode i (exampleOnePolyCode a b)) := by
    intro i
    fin_cases i
    · refine two_le_finrank_exampleOnePolyCode a b 0 0 1 ![0, 0, 1, 0] ![0, 0, 0, 1]
          (by decide) (by decide) ?_ ?_ ?_ ?_ <;>
        (simp only [exampleOneRow, Pi.add_apply, Pi.smul_apply, smul_eq_mul];
          exact example_one_deriv_eval_eq _ _ _ _ _ _ (by decide) (by decide) (by decide))
    · refine two_le_finrank_exampleOnePolyCode a b 1 2 3 ![0, 0, 1, 0] ![0, 0, 0, 1]
          (by decide) (by decide) ?_ ?_ ?_ ?_ <;>
        (simp only [exampleOneRow, Pi.add_apply, Pi.smul_apply, smul_eq_mul];
          exact example_one_deriv_eval_eq _ _ _ _ _ _ (by decide) (by decide) (by decide))
    · refine two_le_finrank_exampleOnePolyCode a b 2 0 2 ![1, 0, 0, 0] ![0, 1, 0, 0]
          (by decide) (by decide) ?_ ?_ ?_ ?_ <;>
        (simp only [exampleOneRow, Pi.add_apply, Pi.smul_apply, smul_eq_mul];
          exact example_one_deriv_eval_eq _ _ _ _ _ _ (by decide) (by decide) (by decide))
    · refine two_le_finrank_exampleOnePolyCode a b 3 1 3 ![1, 0, 0, 0] ![0, 1, 0, 0]
          (by decide) (by decide) ?_ ?_ ?_ ?_ <;>
        (simp only [exampleOneRow, Pi.add_apply, Pi.smul_apply, smul_eq_mul];
          exact example_one_deriv_eval_eq _ _ _ _ _ _ (by decide) (by decide) (by decide))
  have hzero : exampleOnePolyCode 0 0 =
      monomialCode {![1, 0, 1, 0], ![1, 0, 0, 1], ![0, 1, 1, 0], ![0, 1, 0, 1]} := by
    rw [exampleOnePolyCode_def, monomialCode_def]
    congr 1
    ext f
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨r, rfl⟩
      fin_cases r
      · exact ⟨![1, 0, 1, 0], Or.inl rfl, by simp [exampleOneRow]⟩
      · exact ⟨![1, 0, 0, 1], Or.inr (Or.inl rfl), by simp [exampleOneRow]⟩
      · exact ⟨![0, 1, 1, 0], Or.inr (Or.inr (Or.inl rfl)), by simp [exampleOneRow]⟩
      · exact ⟨![0, 1, 0, 1], Or.inr (Or.inr (Or.inr rfl)), by simp [exampleOneRow]⟩
    · rintro ⟨v, rfl | rfl | rfl | rfl, rfl⟩
      · exact ⟨0, by simp [exampleOneRow]⟩
      · exact ⟨1, by simp [exampleOneRow]⟩
      · exact ⟨2, by simp [exampleOneRow]⟩
      · exact ⟨3, by simp [exampleOneRow]⟩
  exact ⟨hdim, hsub, hderiv, hzero⟩

/-- For `a = ![1, 0, 0, 0]` and `b = 0`, `exampleOnePolyCode a b` is a genuine non-monomial
polynomial code (`¬ IsMonomialCode (exampleOnePolyCode ![1, 0, 0, 0] 0)`). -/
theorem not_isMonomialCode_exampleOnePolyCode :
    ¬ IsMonomialCode (exampleOnePolyCode ![1, 0, 0, 0] 0) := by
  rintro ⟨M, hM⟩
  let a : Fin 4 → ZMod 2 := ![1, 0, 0, 0]
  let S : Finset (Fin 4 → ZMod 2) := {![1, 0, 0, 1], ![0, 1, 1, 0], ![0, 1, 0, 1]}
  have hM_card : M.card = 4 := by
    have hdim := (example_one_m4_r2_k4_poly a 0).1
    rwa [hM, finrank_monomialCode] at hdim
  have hbasis_self : ∀ u w : Fin 4 → ZMod 2,
      ((boolMonomialBasis 4).repr (boolMonomial u)) w = if u = w then 1 else 0 := fun u w ↦ by
    rw [← boolMonomialBasis_apply, (boolMonomialBasis 4).repr_self, Finsupp.single_apply]
  have ha_vals : a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 := by decide
  have hM_sub : M ⊆ S := by
    intro v hv
    have hmem : boolMonomial v ∈ exampleOnePolyCode a 0 :=
      hM ▸ boolMonomial_mem_monomialCode hv
    rw [exampleOnePolyCode_def, Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨c, hc⟩
    have hc_at : ∀ w : Fin 4 → ZMod 2,
        ((boolMonomialBasis 4).repr (∑ r : Fin 4, c r • exampleOneRow a 0 r)) w =
          if v = w then (1 : ZMod 2) else 0 := fun w ↦ by
      rw [hc, ← boolMonomialBasis_apply, (boolMonomialBasis 4).repr_self, Finsupp.single_apply]
    have hc0_1100 : c 0 = if v = ![1, 1, 0, 0] then (1 : ZMod 2) else 0 := by
      have h := hc_at ![1, 1, 0, 0]
      simp only [Fin.sum_univ_four, exampleOneRow, map_add, map_smul, Finsupp.coe_add,
        Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbasis_self] at h
      have hd :
          ((if (![1, 1, 0, 0] : Fin 4 → ZMod 2) = ![1, 1, 0, 0] then (1 : ZMod 2) else 0) = 1) ∧
          ((if (![1, 0, 1, 0] : Fin 4 → ZMod 2) = ![1, 1, 0, 0] then (1 : ZMod 2) else 0) = 0) ∧
          ((if (![0, 0, 1, 1] : Fin 4 → ZMod 2) = ![1, 1, 0, 0] then (1 : ZMod 2) else 0) = 0) ∧
          ((if (![1, 0, 0, 1] : Fin 4 → ZMod 2) = ![1, 1, 0, 0] then (1 : ZMod 2) else 0) = 0) ∧
          ((if (![0, 1, 1, 0] : Fin 4 → ZMod 2) = ![1, 1, 0, 0] then (1 : ZMod 2) else 0) = 0) ∧
          ((if (![0, 1, 0, 1] : Fin 4 → ZMod 2) = ![1, 1, 0, 0] then (1 : ZMod 2) else 0) = 0) := by
        decide
      simpa [hd, ha_vals] using h
    have hc0_1010 : c 0 = if v = ![1, 0, 1, 0] then (1 : ZMod 2) else 0 := by
      have h := hc_at ![1, 0, 1, 0]
      simp only [Fin.sum_univ_four, exampleOneRow, map_add, map_smul, Finsupp.coe_add,
        Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbasis_self] at h
      have hd :
          ((if (![1, 1, 0, 0] : Fin 4 → ZMod 2) = ![1, 0, 1, 0] then (1 : ZMod 2) else 0) = 0) ∧
          ((if (![1, 0, 1, 0] : Fin 4 → ZMod 2) = ![1, 0, 1, 0] then (1 : ZMod 2) else 0) = 1) ∧
          ((if (![0, 0, 1, 1] : Fin 4 → ZMod 2) = ![1, 0, 1, 0] then (1 : ZMod 2) else 0) = 0) ∧
          ((if (![1, 0, 0, 1] : Fin 4 → ZMod 2) = ![1, 0, 1, 0] then (1 : ZMod 2) else 0) = 0) ∧
          ((if (![0, 1, 1, 0] : Fin 4 → ZMod 2) = ![1, 0, 1, 0] then (1 : ZMod 2) else 0) = 0) ∧
          ((if (![0, 1, 0, 1] : Fin 4 → ZMod 2) = ![1, 0, 1, 0] then (1 : ZMod 2) else 0) = 0) := by
        decide
      simpa [hd] using h
    have hne1 : v ≠ ![1, 1, 0, 0] := by
      intro hv1
      have hneq : (![1, 1, 0, 0] : Fin 4 → ZMod 2) ≠ ![1, 0, 1, 0] := by decide
      have h10 : (1 : ZMod 2) = 0 := by
        simpa [hv1, hneq] using hc0_1100.symm.trans hc0_1010
      exact (by decide : (1 : ZMod 2) ≠ 0) h10
    have hc0_zero : c 0 = 0 := by simp [hc0_1100, hne1]
    have hcoeff_v := hc_at v
    simp only [Fin.sum_univ_four, hc0_zero, zero_smul, zero_add, exampleOneRow, map_add,
      map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hbasis_self, ha_vals, ite_true] at hcoeff_v
    by_contra hvS
    have hnotin :
        (![1, 0, 0, 1] : Fin 4 → ZMod 2) ≠ v ∧
        (![0, 1, 1, 0] : Fin 4 → ZMod 2) ≠ v ∧
        (![0, 1, 0, 1] : Fin 4 → ZMod 2) ≠ v := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hvS
      exact ⟨Ne.symm hvS.1, Ne.symm hvS.2.1, Ne.symm hvS.2.2⟩
    simp [hnotin.1, hnotin.2.1, hnotin.2.2] at hcoeff_v
  have hScard : S.card = 3 := by decide
  have hle := Finset.card_le_card hM_sub
  omega

/-- Explicit homogeneous degree-2 monomial code in $m = 4$ variables spanned by
$\{x_0 x_2, x_0 x_3, x_1 x_2, x_1 x_3\}$: it has dimension $4$, lies in $\mathrm{RM}(2, 4)$, and
is fully symmetric with partial-derivative dimension $\tilde{k} = 2$. -/
theorem example_one_m4_r2_k4 :
    let M : Finset (Fin 4 → ZMod 2) :=
      {![1, 0, 1, 0], ![1, 0, 0, 1], ![0, 1, 1, 0], ![0, 1, 0, 1]}
    let C : TauCeti.LinearCode (ZMod 2) (Fin 4 → ZMod 2) := monomialCode M
    Module.finrank (ZMod 2) C = 4 ∧ C ≤ rmCode 2 4 ∧ IsFullySymmetricWith C 2 := by
  dsimp only
  let M : Finset (Fin 4 → ZMod 2) :=
    {![1, 0, 1, 0], ![1, 0, 0, 1], ![0, 1, 1, 0], ![0, 1, 0, 1]}
  refine ⟨by rw [finrank_monomialCode]; decide,
    by rw [rmCode_def]; exact monomialCode_le_reedMullerCode (by decide), fun i ↦ ?_⟩
  have hbool : boolMonomial (m := 4) = fun v x ↦ ∏ j, x j ^ (v j).val := funext boolMonomial_def
  rw [monomialCode_def, hbool, finrank_partialDerivCode_span_boolMonomial]
  fin_cases i <;> decide

end BiregularAndExamples

/-! ### 5. Reed–Muller codes are fully symmetric -/

section ReedMullerSymmetric

/-- Exact dimension of every partial-derivative code of a binary Reed–Muller code:
$$\dim \mathrm{RM}(r, m)^{(\mathbf{e}_i)} = \sum_{s = 0}^{r - 1} \binom{m - 1}{s}.$$ -/
theorem finrank_partialDerivCode_rmCode {r m : ℕ} (i : Fin m) :
    Module.finrank (ZMod 2) (partialDerivCode i (rmCode r m)) =
      ∑ s ∈ Finset.range r, Nat.choose (m - 1) s := by
  have hbool : boolMonomial (m := m) = fun v x ↦ ∏ j, x j ^ (v j).val := funext boolMonomial_def
  rw [rmCode_eq_monomialCode, monomialCode_def, hbool, finrank_partialDerivCode_span_boolMonomial]
  have hfilt :
      ((Finset.univ.filter fun v : Fin m → ZMod 2 ↦ hammingNorm v ≤ r).filter
          fun v ↦ v i = 1) =
        (Finset.univ.filter fun v : Fin m → ZMod 2 ↦ hammingNorm v < r + 1).filter
          fun v ↦ v i = 1 := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
  rw [hfilt, card_shell_lt_coord_eq_one, Nat.add_sub_cancel]

/-- Every binary Reed–Muller code $\mathrm{RM}(r, m)$ is fully symmetric. -/
theorem isFullySymmetric_rmCode (r m : ℕ) : IsFullySymmetric (rmCode r m) :=
  ⟨∑ s ∈ Finset.range r, Nat.choose (m - 1) s, fun i ↦ finrank_partialDerivCode_rmCode i⟩

/-- Every binary Reed–Muller code $\mathrm{RM}(r, m)$ with $r < m$ is optimal fully symmetric
at parameters $(l, j) = (r + 1, 0)$, achieving equality in `prop_flb`. -/
theorem isOptimalFullySymmetric_rmCode {r m : ℕ} (hrm : r < m) :
    IsOptimalFullySymmetric (rmCode r m) (r + 1) 0 := by
  rw [isOptimalFullySymmetric_iff]
  refine ⟨∑ s ∈ Finset.range r, Nat.choose (m - 1) s,
    fun i ↦ finrank_partialDerivCode_rmCode i, ?_, ?_, ?_⟩
  · rw [finrank_rmCode, zero_mul, add_zero]
  · rw [zero_mul]
    exact Nat.choose_pos (by omega)
  · rw [Nat.add_sub_cancel, zero_mul, add_zero]

private lemma sum_Ico_choose_eq_sum_range (m : ℕ) :
    ∑ i ∈ Finset.Ico (m / 2 + 1) (m + 1), m.choose i =
      ∑ j ∈ Finset.range (m - m / 2), m.choose j := by
  refine Finset.sum_bij (fun i _ ↦ m - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_range]
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    rw [Finset.mem_Ico] at hi₁ hi₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨m - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    rw [Finset.mem_Ico] at hi
    exact (Nat.choose_symm (by omega : i ≤ m)).symm

private lemma two_mul_sum_range_half_bounds (m : ℕ) :
    2 ^ m ≤ 2 * (∑ i ∈ Finset.range (m / 2 + 1), m.choose i) ∧
      2 * (∑ i ∈ Finset.range (m / 2 + 1), m.choose i) ≤ 2 ^ m + m.choose (m / 2) := by
  have hsplit :
      (∑ i ∈ Finset.range (m / 2 + 1), m.choose i) +
        (∑ j ∈ Finset.range (m - m / 2), m.choose j) = 2 ^ m := by
    rw [← sum_Ico_choose_eq_sum_range,
      Finset.sum_range_add_sum_Ico _ (by omega : m / 2 + 1 ≤ m + 1), Nat.sum_range_choose]
  by_cases heven : m - m / 2 = m / 2
  · rw [heven] at hsplit
    have hsucc :
        (∑ i ∈ Finset.range (m / 2 + 1), m.choose i) =
          (∑ i ∈ Finset.range (m / 2), m.choose i) + m.choose (m / 2) :=
      Finset.sum_range_succ _ _
    omega
  · have hodd : m - m / 2 = m / 2 + 1 := by omega
    rw [hodd] at hsplit
    omega

private lemma choose_half_le_two_mul_pred {m : ℕ} (hm : 2 ≤ m) :
    m.choose (m / 2) ≤ 2 * (m - 1).choose (m / 2) := by
  set n := m - 1
  set k := m / 2 - 1
  have hm_eq : m = n + 1 := by omega
  have hk_eq : m / 2 = k + 1 := by omega
  have hpascal : m.choose (m / 2) = n.choose k + n.choose (k + 1) := by
    rw [hk_eq, hm_eq, Nat.choose_succ_succ]
  have hle : n.choose k ≤ n.choose (k + 1) := by
    by_cases hpar : m % 2 = 0
    · have hsym : n.choose k = n.choose (k + 1) := by
        rw [← Nat.choose_symm (by omega : k + 1 ≤ n)]
        congr 1
        omega
      exact hsym.le
    · have hmid : n / 2 = k + 1 := by omega
      rw [← hmid]
      exact Nat.choose_le_middle k n
  rw [hpascal, hk_eq]
  omega

/-- Non-degenerate intended-domain witness for `prop_fconv`: the Reed–Muller family
$\mathcal{C}_m = \mathrm{RM}(\lfloor m/2 \rfloor, m)$ consists of strictly proper optimal
fully symmetric codes (`⊥ < C m < ⊤` for all `m ≥ 2`) whose rates converge to `1 / 2`, and
whose partial-derivative code rates converge to `1 / 2`. -/
theorem exists_prop_fconv_witness :
    ∃ (C : ∀ m : ℕ, TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2))
      (l j : ℕ → ℕ) (idx : (m : ℕ) → 1 ≤ m → Fin m),
      (∀ m ≥ 2, C m ≠ ⊥ ∧ C m ≠ ⊤) ∧
      (∀ m ≥ 2, IsOptimalFullySymmetric (C m) (l m) (j m)) ∧
      Filter.Tendsto
        (fun m : ℕ ↦ (Module.finrank (ZMod 2) (C m) : ℝ) / (2 ^ m : ℝ))
        Filter.atTop (𝓝 (1 / 2 : ℝ)) ∧
      Filter.Tendsto
        (fun m : ℕ ↦ if hm : 1 ≤ m then
          (Module.finrank (ZMod 2) (partialDerivCode (idx m hm) (C m)) : ℝ) / (2 ^ (m - 1) : ℝ)
        else (1 / 2 : ℝ))
        Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
  let C : ∀ m : ℕ, TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2) := fun m ↦ rmCode (m / 2) m
  let l : ℕ → ℕ := fun m ↦ m / 2 + 1
  let j : ℕ → ℕ := fun _ ↦ 0
  let idx : (m : ℕ) → 1 ≤ m → Fin m := fun _ hm ↦ ⟨0, hm⟩
  have hproper : ∀ m ≥ 2, C m ≠ ⊥ ∧ C m ≠ ⊤ := fun m hm ↦ by
    have hdim : Module.finrank (ZMod 2) (C m) = shellSum m (m / 2 + 1) := finrank_rmCode (m / 2) m
    have hpos : 0 < Module.finrank (ZMod 2) (C m) := by
      rw [hdim, ← shellSum_zero m]
      exact shellSum_strictMonoOn m (Nat.zero_le m) (Nat.succ_pos _)
    have hlt : Module.finrank (ZMod 2) (C m) < 2 ^ m := by
      rw [hdim]
      exact (shellSum_strictMonoOn m (by omega : m / 2 + 1 ≤ m) (Nat.lt_succ_self _)).trans_le
        ((shellSum_mono m (by omega)).trans_eq (shellSum_succ_self m))
    refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
    · rw [hbot, finrank_bot] at hpos
      exact Nat.lt_irrefl 0 hpos
    · have htop_dim : Module.finrank (ZMod 2) (C m) = 2 ^ m := by
        rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fun,
          Fintype.card_fin, ZMod.card]
      omega
  have hopt : ∀ m ≥ 2, IsOptimalFullySymmetric (C m) (l m) (j m) := fun m hm ↦
    isOptimalFullySymmetric_rmCode (by omega : m / 2 < m)
  have hrate :
      Filter.Tendsto
        (fun m : ℕ ↦ (Module.finrank (ZMod 2) (C m) : ℝ) / (2 ^ m : ℝ))
        Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
    let hi : ℕ → ℝ := fun m ↦
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * ((Nat.choose (m - 1) (m / 2) : ℝ) / (2 : ℝ) ^ (m - 1))
    have hhi : Filter.Tendsto hi Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
      have hz := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        central_choose_div_two_pow_tendsto_zero
      rw [mul_zero] at hz
      simpa [hi, add_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hz
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards with m
      have hlo : (2 ^ m : ℝ) ≤ 2 * (Module.finrank (ZMod 2) (C m) : ℝ) := by
        rw [show C m = rmCode (m / 2) m from rfl, finrank_rmCode]
        exact_mod_cast (two_mul_sum_range_half_bounds m).1
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [div_le_div_iff₀ (by positivity) h2m_pos]
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 2] with m hm
      have hup_nat := (two_mul_sum_range_half_bounds m).2
      have hup : 2 * (Module.finrank (ZMod 2) (C m) : ℝ) ≤
          (2 : ℝ) ^ m + (m.choose (m / 2) : ℝ) := by
        rw [show C m = rmCode (m / 2) m from rfl, finrank_rmCode]
        exact_mod_cast hup_nat
      have hch : (m.choose (m / 2) : ℝ) ≤ 2 * ((m - 1).choose (m / 2) : ℝ) := by
        exact_mod_cast choose_half_le_two_mul_pred hm
      have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
        cases m with | zero => omega | succ m' => simp [pow_succ']
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [div_le_iff₀ h2m_pos]
      have hrhs : hi m * (2 : ℝ) ^ m =
          ((2 : ℝ) ^ m + 2 * ((m - 1).choose (m / 2) : ℝ)) / 2 := by
        dsimp only [hi]
        rw [h2m]
        have hdiv :
            ((Nat.choose (m - 1) (m / 2) : ℝ) / (2 : ℝ) ^ (m - 1)) * (2 : ℝ) ^ (m - 1) =
              (Nat.choose (m - 1) (m / 2) : ℝ) :=
          div_mul_cancel₀ _ (by positivity)
        linear_combination hdiv
      rw [hrhs]
      linarith
  exact ⟨C, l, j, idx, hproper, hopt, hrate, prop_fconv C l j (1 / 2) 2 (by omega) hopt hrate idx⟩

end ReedMullerSymmetric

end Papers.arxiv_2104_06084
