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
# Partially Symmetric Binary Linear Codes

This module formalizes the theory of $t$-symmetric binary linear codes of length $2^m$, the lower
bound on target partial-derivative dimensions, and the asymptotic convergence of target derivative
rates to the parent code rate as $t(m) \to \infty$.

## Main declarations

* `IsTSymmetricWith`, `isTSymmetricWith_def`, `isTSymmetricWith_iff`,
  `IsTSymmetric`, `isTSymmetric_def`, `isTSymmetric_iff`, `isTSymmetricWith_self_iff`.
* `subsetWeight`, `subsetWeight_def`, `subsetWeight_apply`, `tauWeight`, `tauWeight_def`,
  `tauWeight_apply`, `tauWeight_eq_subsetWeight`, `card_bitVec_subsetWeight_eq`, `prop_lb`.
* `partSymShell`, `partSymShell_def`, `partSymLowerBound`, `partSymLowerBound_def`,
  `partSymLowerBound_eq_lb`, `partSymLowerBound_squeeze`, `IsOptimalTSymmetric`,
  `isOptimalTSymmetric_def`, `isOptimalTSymmetric_iff`, `prop_conv_of_tendsto`, `prop_conv`.

## Source correspondence

* `subcodes.tex` (compiled via `symcodes.tex`):
  Section IV ("Partially symmetric codes", Definition 2, Proposition 6 `` /
  `\eqref{eq:lb}`, Proposition 7 `` / `\eqref{eq:conv}`), Section IV-A (pivot
  lower bound), and Section IV-B (convexity and asymptotic target derivative rate limit).
-/

@[expose] public section

noncomputable section

open Finset Submodule
open scoped BigOperators

namespace Papers.arxiv_2104_06084

/-! ### 1. Definition of t-symmetric binary linear codes -/

section TSymmetricDef

/-- A binary linear code `C` of length `2 ^ m` is `t`-symmetric with target derivative dimension
`kTilde` if there exists a `t`-element coordinate subset `H ⊆ Fin m` such that
`dim C^{(e_i)} = kTilde` for all `i ∈ H` and `kTilde < dim C^{(e_i)}` for all `i ∉ H`. -/
def IsTSymmetricWith {m : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2))
    (t kTilde : ℕ) : Prop :=
  ∃ H : Finset (Fin m),
    H.card = t ∧
      (∀ i ∈ H, Module.finrank (ZMod 2) (partialDerivCode i C) = kTilde) ∧
      (∀ i ∉ H, kTilde < Module.finrank (ZMod 2) (partialDerivCode i C))

/-- Definitional unfolding of `IsTSymmetricWith`. -/
theorem isTSymmetricWith_def {m : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2))
    (t kTilde : ℕ) :
    IsTSymmetricWith C t kTilde =
      (∃ H : Finset (Fin m),
        H.card = t ∧
          (∀ i ∈ H, Module.finrank (ZMod 2) (partialDerivCode i C) = kTilde) ∧
          (∀ i ∉ H, kTilde < Module.finrank (ZMod 2) (partialDerivCode i C))) :=
  rfl

/-- Equivalence characterization of `IsTSymmetricWith`. -/
@[simp, grind =]
theorem isTSymmetricWith_iff {m : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2))
    (t kTilde : ℕ) :
    IsTSymmetricWith C t kTilde ↔
      ∃ H : Finset (Fin m),
        H.card = t ∧
          (∀ i ∈ H, Module.finrank (ZMod 2) (partialDerivCode i C) = kTilde) ∧
          (∀ i ∉ H, kTilde < Module.finrank (ZMod 2) (partialDerivCode i C)) :=
  Iff.rfl

/-- A binary linear code `C` of length `2 ^ m` is `t`-symmetric if it satisfies
`IsTSymmetricWith C t kTilde` for some `kTilde : ℕ`. -/
def IsTSymmetric {m : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2))
    (t : ℕ) : Prop :=
  ∃ kTilde : ℕ, IsTSymmetricWith C t kTilde

/-- Definitional unfolding of `IsTSymmetric`. -/
theorem isTSymmetric_def {m : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)) (t : ℕ) :
    IsTSymmetric C t = (∃ kTilde : ℕ, IsTSymmetricWith C t kTilde) :=
  rfl

/-- Equivalence characterization of `IsTSymmetric`. -/
@[simp, grind =]
theorem isTSymmetric_iff {m : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)) (t : ℕ) :
    IsTSymmetric C t ↔ ∃ kTilde : ℕ, IsTSymmetricWith C t kTilde :=
  Iff.rfl

/-- Full symmetry (`t = m`) with target dimension `kTilde` holds if and only if every partial
derivative `partialDerivCode i C` has dimension `kTilde`. -/
theorem isTSymmetricWith_self_iff {m : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)) (kTilde : ℕ) :
    IsTSymmetricWith C m kTilde ↔
      ∀ i : Fin m, Module.finrank (ZMod 2) (partialDerivCode i C) = kTilde := by
  constructor
  · rintro ⟨H, hcard, hmem, _⟩ i
    have hH_univ : H = Finset.univ := by
      refine Finset.eq_univ_of_card H ?_
      rw [hcard, Fintype.card_fin]
    exact hmem i (hH_univ ▸ Finset.mem_univ i)
  · intro hall
    refine ⟨Finset.univ, by simp, fun i _ ↦ hall i, fun i hi ↦ ?_⟩
    exact False.elim (hi (Finset.mem_univ i))

end TSymmetricDef

/-! ### 2. Subset weight, shell counts, and pivot lower bound -/

section PivotLowerBound

/-- Number of active coordinates of `v : Fin m → ZMod 2` inside a coordinate set `H`. -/
def subsetWeight {m : ℕ} (H : Finset (Fin m)) (v : Fin m → ZMod 2) : ℕ :=
  (H.filter fun j ↦ v j = 1).card

/-- Definitional unfolding of `subsetWeight`. -/
theorem subsetWeight_def {m : ℕ} (H : Finset (Fin m)) (v : Fin m → ZMod 2) :
    subsetWeight H v = (H.filter fun j ↦ v j = 1).card :=
  rfl

/-- Pointwise evaluation formula for `subsetWeight`. -/
@[simp, grind =]
theorem subsetWeight_apply {m : ℕ} (H : Finset (Fin m)) (v : Fin m → ZMod 2) :
    subsetWeight H v = (H.filter fun j ↦ v j = 1).card :=
  rfl

/-- Number of active coordinates of `v : Fin m → ZMod 2` among the first `t` coordinates
`{j : Fin m | j.1 < t}`. -/
def tauWeight (m t : ℕ) (v : Fin m → ZMod 2) : ℕ :=
  (Finset.univ.filter fun j : Fin m ↦ j.1 < t ∧ v j = 1).card

/-- Definitional unfolding of `tauWeight`. -/
theorem tauWeight_def (m t : ℕ) (v : Fin m → ZMod 2) :
    tauWeight m t v = (Finset.univ.filter fun j : Fin m ↦ j.1 < t ∧ v j = 1).card :=
  rfl

/-- Pointwise evaluation formula for `tauWeight`. -/
@[simp, grind =]
theorem tauWeight_apply (m t : ℕ) (v : Fin m → ZMod 2) :
    tauWeight m t v = (Finset.univ.filter fun j : Fin m ↦ j.1 < t ∧ v j = 1).card :=
  rfl

/-- `tauWeight m t v` coincides with `subsetWeight` on `{j : Fin m | j.1 < t}`. -/
theorem tauWeight_eq_subsetWeight (m t : ℕ) (v : Fin m → ZMod 2) :
    tauWeight m t v = subsetWeight (Finset.univ.filter fun j : Fin m ↦ j.1 < t) v := by
  rw [tauWeight_def, subsetWeight_def, Finset.filter_filter]

private lemma subsetWeight_le_card {m : ℕ} (H : Finset (Fin m)) (v : Fin m → ZMod 2) :
    subsetWeight H v ≤ H.card := by
  rw [subsetWeight_def]
  exact Finset.card_filter_le H _

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- For any `t`-element coordinate set `H ⊆ Fin m` and any `s : ℕ`, the number of binary
`m`-tuples `v : Fin m → ZMod 2` with `subsetWeight H v = s` equals `Nat.choose t s * 2 ^ (m - t)`.
-/
theorem card_bitVec_subsetWeight_eq {m t : ℕ} (H : Finset (Fin m)) (hH : H.card = t) (s : ℕ) :
    #(Finset.univ.filter fun v : Fin m → ZMod 2 ↦ subsetWeight H v = s) =
      Nat.choose t s * 2 ^ (m - t) := by
  classical
  let e : {v : Fin m → ZMod 2 // subsetWeight H v = s} ≃
      ({S : Finset H // S.card = s} × ({j : Fin m // j ∉ H} → ZMod 2)) :=
    { toFun := fun ⟨v, hv⟩ ↦
        ⟨⟨Finset.univ.filter fun j : H ↦ v j.1 = 1, by
          have hc : (Finset.univ.filter fun j : H ↦ v j.1 = 1).card = subsetWeight H v := by
            rw [subsetWeight_def]
            refine Finset.card_bij (fun j _ ↦ j.1)
              (fun j hj ↦ Finset.mem_filter.mpr ⟨j.2, (Finset.mem_filter.mp hj).2⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun j hj ↦ let ⟨hjH, hjv⟩ := Finset.mem_filter.mp hj
                ⟨⟨j, hjH⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjv⟩, rfl⟩)
          omega⟩, fun j ↦ v j.1⟩
      invFun := fun ⟨S, g⟩ ↦
        ⟨fun j ↦ if hj : j ∈ H then (if ⟨j, hj⟩ ∈ S.1 then 1 else 0) else g ⟨j, hj⟩, by
          rw [subsetWeight_def]
          have hc : (H.filter fun j ↦
              (if hj : j ∈ H then (if ⟨j, hj⟩ ∈ S.1 then (1 : ZMod 2) else 0) else g ⟨j, hj⟩) =
                1).card = S.1.card := by
            refine Finset.card_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).1⟩)
              (fun j hj ↦ by
                rcases Finset.mem_filter.mp hj with ⟨hjH, hj1⟩
                simp only [hjH, ↓reduceDIte] at hj1
                by_contra hnot; simp [hnot] at hj1)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun j hjS ↦ ⟨j.1, Finset.mem_filter.mpr ⟨j.2, by simp [j.2, hjS]⟩, Subtype.ext rfl⟩)
          rw [hc, S.2]⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext <| funext fun j ↦ by
        by_cases hj : j ∈ H
        · simp only [hj, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hv1
          · exact hv1.symm
          · rcases zmod_two_eq_zero_or_one (v j) with h0 | h1
            · exact h0.symm
            · exact False.elim (hv1 h1)
        · simp [hj]
      right_inv := fun ⟨S, g⟩ ↦ by
        ext x
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, dite_eq_left x.2]
          by_cases hmem : x ∈ S.1 <;> simp [hmem]
        · simp [dite_eq_right x.2] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, ZMod.card]
  have hleft : Fintype.card {S : Finset H // S.card = s} = Nat.choose t s := by
    have hcoe : Fintype.card {S : Finset H // S.card = s} =
        ((Finset.univ : Finset H).powersetCard s).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
          invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
    rw [hcoe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe, hH]
  have hright : Fintype.card {j : Fin m // j ∉ H} = m - t := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hH]
  rw [hleft, hright]

private lemma subsetWeight_update_add_one {m : ℕ} {H : Finset (Fin m)} {i : Fin m}
    (hi : i ∈ H) {u : Fin m → ZMod 2} (hu : u i = 1) :
    subsetWeight H (Function.update u i 0) + 1 = subsetWeight H u := by
  rw [subsetWeight_def, subsetWeight_def]
  have hfilt :
      (H.filter fun j ↦ Function.update u i 0 j = 1) = (H.filter fun j ↦ u j = 1).erase i := by
    ext j; simp only [Finset.mem_filter, Finset.mem_erase]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hfilt, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hi, hu⟩)]

private lemma sum_subsetWeight_eq_sum_filter_card {m : ℕ} (H : Finset (Fin m))
    (P : Finset (Fin m → ZMod 2)) :
    (∑ v ∈ P, subsetWeight H v) = ∑ i ∈ H, (P.filter fun v ↦ v i = 1).card := by
  simp only [subsetWeight_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]

private lemma sum_range_mul_choose_mul_pow (t m l : ℕ) (ht1 : 1 ≤ t) :
    ∑ i ∈ Finset.range l, i * (Nat.choose t i * 2 ^ (m - t)) =
      t * ∑ i ∈ Finset.range (l - 1), Nat.choose (t - 1) i * 2 ^ (m - t) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · rw [show l = (l - 1) + 1 by omega, Finset.sum_range_succ', Finset.mul_sum]
    simp only [zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have habs : (i + 1) * Nat.choose t (i + 1) = t * Nat.choose (t - 1) i := by
      have ht_eq : t = (t - 1) + 1 := (Nat.sub_add_cancel ht1).symm
      conv_lhs => rw [ht_eq, mul_comm, ← Nat.add_one_mul_choose_eq (t - 1) i]
      rw [← ht_eq, mul_comm]
    calc (i + 1) * (Nat.choose t (i + 1) * 2 ^ (m - t))
        = ((i + 1) * Nat.choose t (i + 1)) * 2 ^ (m - t) := by ring
      _ = t * (Nat.choose (t - 1) i * 2 ^ (m - t)) := by rw [habs]; ring

private lemma sum_subsetWeight_lower_bound {m t l : ℕ} {H : Finset (Fin m)} (hH : H.card = t)
    (P : Finset (Fin m → ZMod 2)) :
    (∑ i ∈ Finset.range l, i * (Nat.choose t i * 2 ^ (m - t)) : ℤ) +
        (l : ℤ) * ((P.card : ℤ) - ∑ i ∈ Finset.range l, (Nat.choose t i * 2 ^ (m - t) : ℤ)) ≤
      ∑ v ∈ P, (subsetWeight H v : ℤ) := by
  classical
  let M : ℕ := max l (t + 1)
  let c : ℕ → ℕ := fun s ↦ (P.filter fun v ↦ subsetWeight H v = s).card
  let N : ℕ → ℕ := fun s ↦ (Finset.univ.filter fun v : Fin m → ZMod 2 ↦ subsetWeight H v = s).card
  have hmaps : ∀ v ∈ P, subsetWeight H v ∈ Finset.range M := fun v _ ↦ by
    have hle := subsetWeight_le_card H v
    rw [Finset.mem_range]; omega
  have hc_le_N : ∀ s : ℕ, c s ≤ N s := fun s ↦ Finset.card_le_card fun v hv ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩
  have hN_eq : ∀ s : ℕ, N s = Nat.choose t s * 2 ^ (m - t) := card_bitVec_subsetWeight_eq H hH
  have hP_card : P.card = ∑ s ∈ Finset.range M, c s :=
    Finset.card_eq_sum_card_fiberwise (f := subsetWeight H) hmaps
  have hsum_w : (∑ v ∈ P, subsetWeight H v) = ∑ s ∈ Finset.range M, s * c s := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := subsetWeight H) hmaps]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hdiff :
      (∑ v ∈ P, (subsetWeight H v : ℤ)) -
          ((∑ i ∈ Finset.range l, (i : ℤ) * (Nat.choose t i * 2 ^ (m - t) : ℤ)) +
            (l : ℤ) *
              ((P.card : ℤ) - ∑ i ∈ Finset.range l, (Nat.choose t i * 2 ^ (m - t) : ℤ))) =
        ∑ s ∈ Finset.range l, ((l : ℤ) - (s : ℤ)) * ((N s : ℤ) - (c s : ℤ)) +
          ∑ s ∈ Finset.Ico l M, ((s : ℤ) - (l : ℤ)) * (c s : ℤ) := by
    have hlM : l ≤ M := le_max_left l (t + 1)
    have hP_z : (P.card : ℤ) = ∑ s ∈ Finset.range l, (c s : ℤ) +
        ∑ s ∈ Finset.Ico l M, (c s : ℤ) := by
      rw [Finset.sum_range_add_sum_Ico (fun s ↦ (c s : ℤ)) hlM]; exact_mod_cast hP_card
    have hw_z : (∑ v ∈ P, (subsetWeight H v : ℤ)) =
        ∑ s ∈ Finset.range l, (s : ℤ) * (c s : ℤ) +
          ∑ s ∈ Finset.Ico l M, (s : ℤ) * (c s : ℤ) := by
      rw [Finset.sum_range_add_sum_Ico (fun s ↦ (s : ℤ) * (c s : ℤ)) hlM]
      exact_mod_cast hsum_w
    have h1 : (∑ i ∈ Finset.range l, (i : ℤ) * ((Nat.choose t i : ℤ) * (2 : ℤ) ^ (m - t))) =
        ∑ s ∈ Finset.range l, (s : ℤ) * (N s : ℤ) :=
      Finset.sum_congr rfl fun s _ ↦ by rw [hN_eq s]; push_cast; ring
    have h2 : (∑ i ∈ Finset.range l, (Nat.choose t i : ℤ) * (2 : ℤ) ^ (m - t)) =
        ∑ s ∈ Finset.range l, (N s : ℤ) :=
      Finset.sum_congr rfl fun s _ ↦ by rw [hN_eq s]; push_cast; ring
    rw [hw_z, hP_z, h1, h2]
    simp only [sub_mul, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.mul_sum]; ring
  have hnonneg :
      0 ≤ ∑ s ∈ Finset.range l, ((l : ℤ) - (s : ℤ)) * ((N s : ℤ) - (c s : ℤ)) +
        ∑ s ∈ Finset.Ico l M, ((s : ℤ) - (l : ℤ)) * (c s : ℤ) :=
    add_nonneg
      (Finset.sum_nonneg fun s hs ↦ mul_nonneg (sub_nonneg.mpr (by exact_mod_cast
        (Finset.mem_range.mp hs).le)) (sub_nonneg.mpr (by exact_mod_cast hc_le_N s)))
      (Finset.sum_nonneg fun s hs ↦ mul_nonneg (sub_nonneg.mpr (by exact_mod_cast
        (Finset.mem_Ico.mp hs).1)) (Nat.cast_nonneg _))
  linarith

/-- **Lower bound on target partial-derivative dimensions**: if a binary linear code `C` of length
`2 ^ m` is `t`-symmetric with `1 ≤ t`, target derivative dimension `kTilde`, and dimension
`k = ∑_{i=0}^{l-1} C(t, i) 2^{m - t} + j * (lcm l t / l)`, then
`∑_{i=0}^{l-2} C(t - 1, i) 2^{m - t} + j * (lcm l t / t) ≤ kTilde`. -/
theorem prop_lb {m t l j kTilde : ℕ} (ht1 : 1 ≤ t)
    {C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2)}
    (hsym : IsTSymmetricWith C t kTilde)
    (hk : Module.finrank (ZMod 2) C =
      (∑ i ∈ Finset.range l, Nat.choose t i * 2 ^ (m - t)) + j * (Nat.lcm l t / l)) :
    (∑ i ∈ Finset.range (l - 1), Nat.choose (t - 1) i * 2 ^ (m - t)) + j * (Nat.lcm l t / t) ≤
      kTilde := by
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · simp
  · obtain ⟨H, hHcard, hHmem, _⟩ := hsym
    obtain ⟨P, hPcard, hPpivot⟩ :=
      exists_pivot_finset_card_le_finrank_partialDeriv (subsetWeight H) C
    have hupper : ∑ v ∈ P, subsetWeight H v ≤ t * kTilde := by
      rw [sum_subsetWeight_eq_sum_filter_card]
      calc
        ∑ i ∈ H, (P.filter fun v ↦ v i = 1).card
          ≤ ∑ _i ∈ H, kTilde := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [← hHmem i hi]
            refine hPpivot i ⟨?_, ?_⟩
            · intro u v hu hv hlt
              have h1 := subsetWeight_update_add_one hi hu
              have h2 := subsetWeight_update_add_one hi hv
              omega
            · intro u v hu hv heq
              have h1 := subsetWeight_update_add_one hi hu
              have h2 := subsetWeight_update_add_one hi hv
              omega
        _ = t * kTilde := by simp [hHcard]
    have hlower_z := sum_subsetWeight_lower_bound (l := l) hHcard P
    have hP_rem :
        (P.card : ℤ) - ∑ i ∈ Finset.range l, (Nat.choose t i * 2 ^ (m - t) : ℤ) =
          (j * (Nat.lcm l t / l) : ℕ) := by
      rw [hPcard, hk]
      push_cast
      ring
    rw [hP_rem] at hlower_z
    have hrem_mul : l * (j * (Nat.lcm l t / l)) = t * (j * (Nat.lcm l t / t)) := by
      have hl_dvd : l ∣ Nat.lcm l t := Nat.dvd_lcm_left l t
      have ht_dvd : t ∣ Nat.lcm l t := Nat.dvd_lcm_right l t
      calc
        l * (j * (Nat.lcm l t / l)) = j * (l * (Nat.lcm l t / l)) := by ring
        _ = j * Nat.lcm l t := by rw [Nat.mul_div_cancel' hl_dvd]
        _ = j * (t * (Nat.lcm l t / t)) := by rw [Nat.mul_div_cancel' ht_dvd]
        _ = t * (j * (Nat.lcm l t / t)) := by ring
    have hlhs_eq :
        (∑ i ∈ Finset.range l, i * (Nat.choose t i * 2 ^ (m - t))) +
            l * (j * (Nat.lcm l t / l)) =
          t * ((∑ i ∈ Finset.range (l - 1), Nat.choose (t - 1) i * 2 ^ (m - t)) +
            j * (Nat.lcm l t / t)) := by
      rw [sum_range_mul_choose_mul_pow t m l ht1, hrem_mul, mul_add]
    have hlhs_nat :
        t * ((∑ i ∈ Finset.range (l - 1), Nat.choose (t - 1) i * 2 ^ (m - t)) +
            j * (Nat.lcm l t / t)) ≤
          ∑ v ∈ P, subsetWeight H v := by
      rw [← hlhs_eq]
      exact_mod_cast hlower_z
    exact Nat.le_of_mul_le_mul_left (hlhs_nat.trans hupper) ht1

end PivotLowerBound

/-! ### 3. Convexity squeeze bound and asymptotic target derivative rate -/

section ConvexityAsymptotics

private def shellCum (m t l : ℕ) : ℕ :=
  ∑ i ∈ Finset.range l, Nat.choose t i * 2 ^ (m - t)

private lemma shellCum_succ (m t l : ℕ) :
    shellCum m t (l + 1) = shellCum m t l + Nat.choose t l * 2 ^ (m - t) :=
  Finset.sum_range_succ _ l

private lemma shellCum_mono (m t : ℕ) : Monotone (shellCum m t) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private lemma shellCum_add_one_eq_two_pow {m t : ℕ} (htm : t ≤ m) :
    shellCum m t (t + 1) = 2 ^ m := by
  rw [shellCum, ← Finset.sum_mul, Nat.sum_range_choose, ← pow_add, Nat.add_sub_cancel' htm]

/-- The largest shell index `l ≤ t` whose cumulative `τ`-shell count
`∑ i ∈ Finset.range l, Nat.choose t i * 2 ^ (m - t)` does not exceed `k`. -/
def partSymShell (m t k : ℕ) : ℕ :=
  ((Finset.range (t + 1)).filter fun l ↦
    (∑ i ∈ Finset.range l, Nat.choose t i * 2 ^ (m - t)) ≤ k).sup id

/-- Definitional unfolding of `partSymShell`. -/
theorem partSymShell_def (m t k : ℕ) :
    partSymShell m t k =
      ((Finset.range (t + 1)).filter fun l ↦
        (∑ i ∈ Finset.range l, Nat.choose t i * 2 ^ (m - t)) ≤ k).sup id :=
  rfl

private lemma partSymShell_eq_sup_shellCum (m t k : ℕ) :
    partSymShell m t k = ((Finset.range (t + 1)).filter fun l ↦ shellCum m t l ≤ k).sup id :=
  rfl

private lemma partSymShell_le (m t k : ℕ) : partSymShell m t k ≤ t := by
  rw [partSymShell_eq_sup_shellCum]
  refine Finset.sup_le fun l hl ↦ ?_
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl).1)

private lemma shellCum_partSymShell_le (m t k : ℕ) : shellCum m t (partSymShell m t k) ≤ k := by
  classical
  let S := (Finset.range (t + 1)).filter fun l ↦ shellCum m t l ≤ k
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ t), by
    simp [shellCum]⟩
  obtain ⟨l₀, hl₀S, hl₀max⟩ := Finset.exists_max_image S id ⟨0, h0⟩
  have hsup : S.sup id = l₀ := by
    refine le_antisymm (Finset.sup_le fun l hl ↦ hl₀max l hl) ?_
    exact Finset.le_sup (f := id) hl₀S
  rw [partSymShell_eq_sup_shellCum]
  change S.sup id = l₀ at hsup
  rw [hsup]
  exact (Finset.mem_filter.mp hl₀S).2

private lemma lt_shellCum_partSymShell_succ {m t k : ℕ} (hk : k < 2 ^ m) (htm : t ≤ m) :
    k < shellCum m t (partSymShell m t k + 1) := by
  by_contra hle
  push Not at hle
  have hlt_t : partSymShell m t k < t := by
    by_contra hge
    have heq : partSymShell m t k = t := le_antisymm (partSymShell_le m t k) (by omega)
    rw [heq, shellCum_add_one_eq_two_pow htm] at hle
    omega
  have hmem : partSymShell m t k + 1 ∈ (Finset.range (t + 1)).filter fun l ↦ shellCum m t l ≤ k :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
  have hle_sup : partSymShell m t k + 1 ≤ partSymShell m t k := by
    rw [partSymShell_eq_sup_shellCum]
    exact Finset.le_sup (f := id) hmem
  omega

private lemma partSymShell_eq_of_bounds {m t k l : ℕ} (hlt : l ≤ t)
    (hlo : shellCum m t l ≤ k) (hhi : k < shellCum m t (l + 1)) :
    partSymShell m t k = l := by
  rw [partSymShell_eq_sup_shellCum]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun a ha ↦ ?_
    have ha_le : shellCum m t a ≤ k := (Finset.mem_filter.mp ha).2
    by_contra hgt
    have hla : l + 1 ≤ a := by
      change ¬a ≤ l at hgt
      omega
    have hmono : shellCum m t (l + 1) ≤ shellCum m t a := shellCum_mono m t hla
    omega
  · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlo⟩)

/-- Piecewise-linear lower bound function on target derivative dimension for a `t`-symmetric code
of length `2 ^ m` and dimension `k`. -/
def partSymLowerBound (m t k : ℕ) : ℝ :=
  let l := partSymShell m t k
  let p := k - ∑ i ∈ Finset.range l, Nat.choose t i * 2 ^ (m - t)
  (∑ i ∈ Finset.range (l - 1), (Nat.choose (t - 1) i * 2 ^ (m - t) : ℝ)) +
    ((l : ℝ) / (t : ℝ)) * (p : ℝ)

/-- Definitional unfolding of `partSymLowerBound`. -/
theorem partSymLowerBound_def (m t k : ℕ) :
    partSymLowerBound m t k =
      (∑ i ∈ Finset.range (partSymShell m t k - 1),
          (Nat.choose (t - 1) i * 2 ^ (m - t) : ℝ)) +
        ((partSymShell m t k : ℝ) / (t : ℝ)) *
          ((k - ∑ i ∈ Finset.range (partSymShell m t k), Nat.choose t i * 2 ^ (m - t) : ℕ) :
            ℝ) :=
  rfl

/-- At any admissible parameter tuple `(l, j)` with `1 ≤ t`, `l ≤ t`, and
`j * (lcm l t / l) < C(t, l) * 2 ^ (m - t)`, `partSymLowerBound m t k` equals the right-hand side
of the partial-symmetry lower bound. -/
theorem partSymLowerBound_eq_lb {m t l j k : ℕ} (ht1 : 1 ≤ t) (hlt : l ≤ t)
    (hk : k = (∑ i ∈ Finset.range l, Nat.choose t i * 2 ^ (m - t)) + j * (Nat.lcm l t / l))
    (hp : j * (Nat.lcm l t / l) < Nat.choose t l * 2 ^ (m - t)) :
    partSymLowerBound m t k =
      ((∑ i ∈ Finset.range (l - 1), Nat.choose (t - 1) i * 2 ^ (m - t) +
        j * (Nat.lcm l t / t) : ℕ) : ℝ) := by
  have hlo : shellCum m t l ≤ k := by
    rw [shellCum, hk]
    exact Nat.le_add_right _ _
  have hhi : k < shellCum m t (l + 1) := by
    rw [shellCum_succ, shellCum, hk]
    omega
  have hshell : partSymShell m t k = l := partSymShell_eq_of_bounds hlt hlo hhi
  rw [partSymLowerBound_def, hshell, hk, Nat.add_sub_cancel_left]
  push_cast
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · simp
  · have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hl_dvd : l ∣ Nat.lcm l t := Nat.dvd_lcm_left l t
    have ht_dvd : t ∣ Nat.lcm l t := Nat.dvd_lcm_right l t
    have hmul : l * (j * (Nat.lcm l t / l)) = t * (j * (Nat.lcm l t / t)) := by
      calc
        l * (j * (Nat.lcm l t / l)) = j * (l * (Nat.lcm l t / l)) := by ring
        _ = j * Nat.lcm l t := by rw [Nat.mul_div_cancel' hl_dvd]
        _ = j * (t * (Nat.lcm l t / t)) := by rw [Nat.mul_div_cancel' ht_dvd]
        _ = t * (j * (Nat.lcm l t / t)) := by ring
    have hmul_r :
        (l : ℝ) * ((j : ℝ) * ((Nat.lcm l t / l : ℕ) : ℝ)) =
          (t : ℝ) * ((j : ℝ) * ((Nat.lcm l t / t : ℕ) : ℝ)) := by
      exact_mod_cast hmul
    rw [add_left_cancel_iff, div_mul_eq_mul_div, hmul_r, mul_div_cancel_left₀ _ ht_ne]

private lemma sum_shell_diff_eq (m t l : ℕ) (ht1 : 1 ≤ t) (hl1 : 1 ≤ l) :
    ∑ i ∈ Finset.range l,
        ((Nat.choose t i * 2 ^ (m - t) : ℝ) -
          2 * if i = 0 then (0 : ℝ) else (Nat.choose (t - 1) (i - 1) * 2 ^ (m - t) : ℝ)) =
      (Nat.choose (t - 1) (l - 1) * 2 ^ (m - t) : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  clear hl1
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have ht_eq : t = (t - 1) + 1 := (Nat.sub_add_cancel ht1).symm
    have hpascal : (Nat.choose t (k + 1) : ℝ) =
        (Nat.choose (t - 1) k : ℝ) + (Nat.choose (t - 1) (k + 1) : ℝ) := by
      conv_lhs => rw [ht_eq, Nat.choose_succ_succ]
      push_cast
      ring
    rw [hpascal]
    push_cast
    ring

private lemma choose_sub_one_le_choose_half {t r : ℕ} (ht1 : 1 ≤ t) :
    Nat.choose (t - 1) r ≤ Nat.choose (t - 1) (t / 2) := by
  have hmid := Nat.choose_le_middle r (t - 1)
  have hhalf : Nat.choose (t - 1) ((t - 1) / 2) = Nat.choose (t - 1) (t / 2) := by
    rcases Nat.even_or_odd t with ⟨q, hq⟩ | ⟨q, hq⟩
    · subst hq
      have hq1 : 1 ≤ q := by omega
      have h1 : (q + q - 1) / 2 = q - 1 := by omega
      have h2 : (q + q) / 2 = q := by omega
      rw [h1, h2, ← Nat.choose_symm (by omega : q ≤ q + q - 1)]
      congr 1
      omega
    · subst hq
      have h1 : (2 * q + 1 - 1) / 2 = q := by omega
      have h2 : (2 * q + 1) / 2 = q := by omega
      rw [h1, h2]
  exact hmid.trans_eq hhalf

/-- Two-sided convex squeeze inequality for `partSymLowerBound`: for `1 ≤ t ≤ m` and
`k ≤ 2 ^ m`, `k - 2 ^ (m - t) * C(t - 1, t / 2) ≤ 2 * partSymLowerBound m t k ≤ k`. -/
theorem partSymLowerBound_squeeze {m t k : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m) (hk : k ≤ 2 ^ m) :
    (k : ℝ) - (2 ^ (m - t) * Nat.choose (t - 1) (t / 2) : ℝ) ≤ 2 * partSymLowerBound m t k ∧
      2 * partSymLowerBound m t k ≤ (k : ℝ) := by
  let l := partSymShell m t k
  let p := k - shellCum m t l
  have hlt : l ≤ t := partSymShell_le m t k
  have hlo : shellCum m t l ≤ k := shellCum_partSymShell_le m t k
  have hk_eq : k = shellCum m t l + p := (Nat.add_sub_of_le hlo).symm
  have hp_le : p ≤ Nat.choose t l * 2 ^ (m - t) := by
    rcases lt_or_eq_of_le hk with hk_lt | hk_eq_pow
    · have hhi := lt_shellCum_partSymShell_succ hk_lt htm
      rw [shellCum_succ] at hhi
      change k < shellCum m t l + Nat.choose t l * 2 ^ (m - t) at hhi
      dsimp only [p]
      omega
    · have hshell_t : l = t := by
        refine le_antisymm hlt ?_
        have hle_t : shellCum m t t ≤ 2 ^ m := by
          rw [← shellCum_add_one_eq_two_pow htm]
          exact shellCum_mono m t (Nat.le_succ t)
        change t ≤ partSymShell m t k
        rw [hk_eq_pow, partSymShell_eq_sup_shellCum]
        exact Finset.le_sup (f := id)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self t), hle_t⟩)
      have hsum_eq : shellCum m t l + Nat.choose t l * 2 ^ (m - t) = 2 ^ m := by
        rw [hshell_t, ← shellCum_succ, shellCum_add_one_eq_two_pow htm]
      dsimp only [p]
      rw [hk_eq_pow]
      exact Nat.sub_le_iff_le_add'.mpr hsum_eq.ge
  have hp_le_r : (p : ℝ) ≤ (Nat.choose t l : ℝ) * (2 : ℝ) ^ (m - t) := by exact_mod_cast hp_le
  have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
  have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (m - t) := by positivity
  have hsum_b :
      (∑ i ∈ Finset.range (l - 1), (Nat.choose (t - 1) i * 2 ^ (m - t) : ℝ)) =
        ∑ i ∈ Finset.range l,
          if i = 0 then (0 : ℝ) else (Nat.choose (t - 1) (i - 1) * 2 ^ (m - t) : ℝ) := by
    rcases Nat.eq_zero_or_pos l with hl0 | hl1
    · rw [hl0]; simp
    · obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
      rw [hq, Finset.sum_range_succ']; simp
  have hdiff_eq :
      (k : ℝ) - 2 * partSymLowerBound m t k =
        (∑ i ∈ Finset.range l,
          ((Nat.choose t i * 2 ^ (m - t) : ℝ) -
            2 * if i = 0 then (0 : ℝ) else (Nat.choose (t - 1) (i - 1) * 2 ^ (m - t) : ℝ))) +
          (1 - 2 * (l : ℝ) / (t : ℝ)) * (p : ℝ) := by
    rw [partSymLowerBound_def]
    change (k : ℝ) - 2 * ((∑ i ∈ Finset.range (l - 1),
        (Nat.choose (t - 1) i * 2 ^ (m - t) : ℝ)) + ((l : ℝ) / (t : ℝ)) * (p : ℝ)) = _
    have hk_r :
        (k : ℝ) = (∑ i ∈ Finset.range l, (Nat.choose t i * 2 ^ (m - t) : ℝ)) + (p : ℝ) := by
      have h1 : (shellCum m t l : ℝ) = ∑ i ∈ Finset.range l, (Nat.choose t i * 2 ^ (m - t) : ℝ) :=
        by rw [shellCum]; push_cast; rfl
      rw [← h1]; exact_mod_cast hk_eq
    rw [hk_r, hsum_b, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hbound_val :
      0 ≤ (k : ℝ) - 2 * partSymLowerBound m t k ∧
        (k : ℝ) - 2 * partSymLowerBound m t k ≤
          (2 : ℝ) ^ (m - t) * (Nat.choose (t - 1) (t / 2) : ℝ) := by
    rw [hdiff_eq]
    rcases Nat.eq_zero_or_pos l with hl0 | hl1
    · rw [hl0] at hp_le_r ⊢
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_add]
      have hp0 : (p : ℝ) ≤ (2 : ℝ) ^ (m - t) * (Nat.choose (t - 1) 0 : ℝ) := by
        simpa using hp_le_r.trans_eq (mul_comm _ _)
      have hmid_r : (Nat.choose (t - 1) 0 : ℝ) ≤ (Nat.choose (t - 1) (t / 2) : ℝ) := by
        exact_mod_cast choose_sub_one_le_choose_half ht1
      rw [show (1 - 2 * (0 : ℝ) / (t : ℝ)) * (p : ℝ) = (p : ℝ) by ring]
      exact ⟨hp_nn, hp0.trans (mul_le_mul_of_nonneg_left hmid_r hpow_nn)⟩
    · rw [sum_shell_diff_eq m t l ht1 hl1]
      have ht_eq : t = (t - 1) + 1 := (Nat.sub_add_cancel ht1).symm
      have hl_eq : l = (l - 1) + 1 := (Nat.sub_add_cancel hl1).symm
      have habs : l * Nat.choose t l = t * Nat.choose (t - 1) (l - 1) := by
        conv_lhs => rw [ht_eq, hl_eq, mul_comm, ← Nat.add_one_mul_choose_eq (t - 1) (l - 1)]
        rw [← ht_eq, mul_comm]
      have hpascal : (Nat.choose t l : ℝ) =
          (Nat.choose (t - 1) (l - 1) : ℝ) + (Nat.choose (t - 1) l : ℝ) := by
        conv_lhs => rw [ht_eq, hl_eq, Nat.choose_succ_succ]
        rw [Nat.succ_eq_add_one, ← hl_eq]; push_cast; ring
      have hfrac :
          (Nat.choose (t - 1) (l - 1) : ℝ) = ((l : ℝ) / (t : ℝ)) * (Nat.choose t l : ℝ) := by
        have habs_r : (l : ℝ) * (Nat.choose t l : ℝ) =
            (t : ℝ) * (Nat.choose (t - 1) (l - 1) : ℝ) := by exact_mod_cast habs
        field_simp [ht_pos.ne']; linarith
      have hother :
          (Nat.choose (t - 1) l : ℝ) = (1 - (l : ℝ) / (t : ℝ)) * (Nat.choose t l : ℝ) := by
        linarith
      have hmid1 : (Nat.choose (t - 1) (l - 1) : ℝ) ≤ (Nat.choose (t - 1) (t / 2) : ℝ) := by
        exact_mod_cast choose_sub_one_le_choose_half ht1
      have hmid2 : (Nat.choose (t - 1) l : ℝ) ≤ (Nat.choose (t - 1) (t / 2) : ℝ) := by
        exact_mod_cast choose_sub_one_le_choose_half ht1
      have h0_le : 0 ≤ (1 - (l : ℝ) / (t : ℝ)) * (p : ℝ) :=
        mul_nonneg (sub_nonneg.mpr ((div_le_one ht_pos).mpr (by exact_mod_cast hlt))) hp_nn
      have hfirst_nn :
          0 ≤ (Nat.choose (t - 1) (l - 1) : ℝ) * (2 : ℝ) ^ (m - t) -
            ((l : ℝ) / (t : ℝ)) * (p : ℝ) := by
        rw [hfrac, mul_assoc]
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have hsplit_p :
          (1 - 2 * (l : ℝ) / (t : ℝ)) * (p : ℝ) =
            (1 - (l : ℝ) / (t : ℝ)) * (p : ℝ) - ((l : ℝ) / (t : ℝ)) * (p : ℝ) := by ring
      refine ⟨by linarith, ?_⟩
      rw [mul_comm ((2 : ℝ) ^ (m - t))]
      rcases le_or_gt (2 * (l : ℝ)) (t : ℝ) with h2lt | h2lt
      · have hc_nn : 0 ≤ 1 - 2 * (l : ℝ) / (t : ℝ) := by
          rw [sub_nonneg, div_le_one ht_pos]; exact h2lt
        calc (Nat.choose (t - 1) (l - 1) : ℝ) * (2 : ℝ) ^ (m - t) +
                (1 - 2 * (l : ℝ) / (t : ℝ)) * (p : ℝ)
            ≤ (Nat.choose (t - 1) (l - 1) : ℝ) * (2 : ℝ) ^ (m - t) +
                (1 - 2 * (l : ℝ) / (t : ℝ)) * ((Nat.choose t l : ℝ) * (2 : ℝ) ^ (m - t)) := by
              gcongr
          _ = (Nat.choose (t - 1) l : ℝ) * (2 : ℝ) ^ (m - t) := by rw [hother, hfrac]; ring
          _ ≤ (Nat.choose (t - 1) (t / 2) : ℝ) * (2 : ℝ) ^ (m - t) := by gcongr
      · have hc_neg : 1 - 2 * (l : ℝ) / (t : ℝ) ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ ht_pos, one_mul]; exact h2lt.le
        have hterm_np := mul_nonpos_of_nonpos_of_nonneg hc_neg hp_nn
        calc (Nat.choose (t - 1) (l - 1) : ℝ) * (2 : ℝ) ^ (m - t) +
                (1 - 2 * (l : ℝ) / (t : ℝ)) * (p : ℝ)
            ≤ (Nat.choose (t - 1) (l - 1) : ℝ) * (2 : ℝ) ^ (m - t) + 0 :=
              add_le_add_right hterm_np _
          _ ≤ (Nat.choose (t - 1) (t / 2) : ℝ) * (2 : ℝ) ^ (m - t) := by rw [add_zero]; gcongr
  exact ⟨by linarith, by linarith⟩

/-- A `t`-symmetric code `C` of length `2 ^ m` is **optimal** at `(l, j)` if
`dim C = ∑_{i=0}^{l-1} C(t, i) 2^{m - t} + j * (lcm l t / l)` with
`j * (lcm l t / l) < C(t, l) * 2^{m - t}` and its target partial-derivative dimension `kTilde`
achieves equality in the `t`-symmetry lower bound. -/
def IsOptimalTSymmetric {m : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2))
    (t l j : ℕ) : Prop :=
  ∃ kTilde : ℕ,
    IsTSymmetricWith C t kTilde ∧
      Module.finrank (ZMod 2) C =
        (∑ i ∈ Finset.range l, Nat.choose t i * 2 ^ (m - t)) + j * (Nat.lcm l t / l) ∧
      j * (Nat.lcm l t / l) < Nat.choose t l * 2 ^ (m - t) ∧
      kTilde =
        (∑ i ∈ Finset.range (l - 1), Nat.choose (t - 1) i * 2 ^ (m - t)) + j * (Nat.lcm l t / t)

/-- Definitional unfolding of `IsOptimalTSymmetric`. -/
theorem isOptimalTSymmetric_def {m : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2))
    (t l j : ℕ) :
    IsOptimalTSymmetric C t l j =
      (∃ kTilde : ℕ,
        IsTSymmetricWith C t kTilde ∧
          Module.finrank (ZMod 2) C =
            (∑ i ∈ Finset.range l, Nat.choose t i * 2 ^ (m - t)) + j * (Nat.lcm l t / l) ∧
          j * (Nat.lcm l t / l) < Nat.choose t l * 2 ^ (m - t) ∧
          kTilde =
            (∑ i ∈ Finset.range (l - 1), Nat.choose (t - 1) i * 2 ^ (m - t)) +
              j * (Nat.lcm l t / t)) :=
  rfl

/-- Equivalence characterization of `IsOptimalTSymmetric`. -/
@[simp, grind =]
theorem isOptimalTSymmetric_iff {m : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2))
    (t l j : ℕ) :
    IsOptimalTSymmetric C t l j ↔
      ∃ kTilde : ℕ,
        IsTSymmetricWith C t kTilde ∧
          Module.finrank (ZMod 2) C =
            (∑ i ∈ Finset.range l, Nat.choose t i * 2 ^ (m - t)) + j * (Nat.lcm l t / l) ∧
          j * (Nat.lcm l t / l) < Nat.choose t l * 2 ^ (m - t) ∧
          kTilde =
            (∑ i ∈ Finset.range (l - 1), Nat.choose (t - 1) i * 2 ^ (m - t)) +
              j * (Nat.lcm l t / t) :=
  Iff.rfl

private lemma choose_sub_one_div_two_pow_le {t : ℕ} (ht3 : 3 ≤ t) :
    (Nat.choose (t - 1) (t / 2) : ℝ) / (2 : ℝ) ^ t ≤
      1 / (2 * Real.sqrt (Real.pi * ((t - 1) / 2 : ℕ))) := by
  rcases Nat.even_or_odd t with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hq2 : 2 ≤ q := by omega
    have hdouble : Nat.choose (2 * q) q = 2 * Nat.choose (2 * q - 1) q := by
      have h1 := Nat.add_one_mul_choose_eq (2 * q - 1) (q - 1)
      have hsym : Nat.choose (2 * q - 1) (q - 1) = Nat.choose (2 * q - 1) q := by
        rw [← Nat.choose_symm (by omega : q ≤ 2 * q - 1)]; congr 1; omega
      rw [show 2 * q - 1 + 1 = 2 * q by omega, show q - 1 + 1 = q by omega, hsym] at h1
      nlinarith
    have hcb := Nat.centralBinom_lt_four_pow_div_sqrt_pi_mul (n := q) (by omega)
    rw [Nat.centralBinom_eq_two_mul_choose, hdouble] at hcb
    have h2qm1 : (Nat.choose (t - 1) (t / 2) : ℝ) = (Nat.choose (2 * q - 1) q : ℝ) := by
      rw [show t / 2 = q by omega, hq]; congr 2; omega
    have hpow : (2 : ℝ) ^ t = (4 : ℝ) ^ q := by
      rw [hq, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; omega
    have hsqrt_pos : 0 < Real.sqrt (Real.pi * q) :=
      Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by exact_mod_cast (by omega : 0 < q)))
    have hstep1 :
        (2 : ℝ) * (Nat.choose (2 * q - 1) q : ℝ) < (4 : ℝ) ^ q / Real.sqrt (Real.pi * q) := by
      exact_mod_cast hcb
    have hstep2 :
        (Nat.choose (2 * q - 1) q : ℝ) / (4 : ℝ) ^ q ≤ 1 / (2 * Real.sqrt (Real.pi * q)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [((lt_div_iff₀ hsqrt_pos).mp hstep1).le]
    rw [h2qm1, hpow]
    refine hstep2.trans ?_
    have hpos_half : (0 : ℝ) < (((t - 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < (t - 1) / 2)
    have hden_pos : 0 < 2 * Real.sqrt (Real.pi * (((t - 1) / 2 : ℕ) : ℝ)) :=
      mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hpos_half))
    rw [one_div_le_one_div (by positivity) hden_pos]
    have hle : (((t - 1) / 2 : ℕ) : ℝ) ≤ q := by exact_mod_cast (by omega : (t - 1) / 2 ≤ q)
    gcongr
  · have hq1 : 1 ≤ q := by omega
    have hcb := Nat.centralBinom_lt_four_pow_div_sqrt_pi_mul hq1
    rw [Nat.centralBinom_eq_two_mul_choose] at hcb
    have hch : (Nat.choose (t - 1) (t / 2) : ℝ) = (Nat.choose (2 * q) q : ℝ) := by
      rw [show t / 2 = q by omega, hq]; rfl
    have hpow : (2 : ℝ) ^ t = 2 * (4 : ℝ) ^ q := by
      rw [hq, pow_succ', show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    have hsqrt_pos : 0 < Real.sqrt (Real.pi * q) :=
      Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by exact_mod_cast hq1))
    rw [hch, hpow, show (t - 1) / 2 = q by omega, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [((lt_div_iff₀ hsqrt_pos).mp hcb).le]

/-- **Asymptotic convergence of target derivative rates (general `Tendsto` version)**: for any
sequence of codes `C m` of length `2 ^ m`, growth sequence `t m → ∞` with eventually
`1 ≤ t m ≤ m`, optimal parameters `(l m, j m)` for `m ≥ m₀`, parent code rate converging to `R`,
and coordinate selector `idx m hm` eventually selecting a target (minimum-dimension) partial
derivative of `C m`, the target partial-derivative rate converges to `R`. -/
theorem prop_conv_of_tendsto
    (C : ∀ m : ℕ, TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2))
    (t l j : ℕ → ℕ) (R : ℝ) (m₀ : ℕ)
    (ht_tend : Filter.Tendsto t Filter.atTop Filter.atTop)
    (ht_bounds : ∀ᶠ m in Filter.atTop, 1 ≤ t m ∧ t m ≤ m)
    (hopt : ∀ m ≥ m₀, IsOptimalTSymmetric (C m) (t m) (l m) (j m))
    (hR : Filter.Tendsto (fun m ↦ (Module.finrank (ZMod 2) (C m) : ℝ) / (2 ^ m : ℝ))
      Filter.atTop (nhds R))
    (idx : (m : ℕ) → 1 ≤ m → Fin m)
    (hidx : ∀ᶠ m in Filter.atTop, ∀ hm : 1 ≤ m, ∀ i : Fin m,
      Module.finrank (ZMod 2) (partialDerivCode (idx m hm) (C m)) ≤
        Module.finrank (ZMod 2) (partialDerivCode i (C m))) :
    Filter.Tendsto
      (fun m ↦ if hm : 1 ≤ m then
        (Module.finrank (ZMod 2) (partialDerivCode (idx m hm) (C m)) : ℝ) / (2 ^ (m - 1) : ℝ)
      else R)
      Filter.atTop (nhds R) := by
  let err : ℕ → ℝ := fun m ↦ (Nat.choose (t m - 1) (t m / 2) : ℝ) / (2 : ℝ) ^ (t m)
  have herr_tend : Filter.Tendsto err Filter.atTop (nhds 0) := by
    have hsqrt : Filter.Tendsto (fun n : ℕ ↦ 1 / (2 * Real.sqrt (Real.pi * ((n - 1) / 2 : ℕ))))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop (by norm_num)
        (Real.tendsto_sqrt_atTop.comp (Filter.Tendsto.const_mul_atTop Real.pi_pos
          (tendsto_natCast_atTop_atTop.comp
            (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b + 1, fun _ hn ↦ by omega⟩)))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hsqrt.comp ht_tend)
      (Filter.Eventually.of_forall fun _ ↦ by dsimp [err]; positivity) ?_
    filter_upwards [ht_tend.eventually_ge_atTop 3] with m hm3
    exact choose_sub_one_div_two_pow_le hm3
  have hlower_tend :
      Filter.Tendsto
        (fun m ↦ (Module.finrank (ZMod 2) (C m) : ℝ) / (2 ^ m : ℝ) - err m)
        Filter.atTop (nhds R) := by
    simpa using hR.sub herr_tend
  have hboth :
      ∀ᶠ m in Filter.atTop,
        ((Module.finrank (ZMod 2) (C m) : ℝ) / (2 ^ m : ℝ) - err m ≤
            if hm : 1 ≤ m then
              (Module.finrank (ZMod 2) (partialDerivCode (idx m hm) (C m)) : ℝ) /
                (2 ^ (m - 1) : ℝ)
            else R) ∧
          ((if hm : 1 ≤ m then
              (Module.finrank (ZMod 2) (partialDerivCode (idx m hm) (C m)) : ℝ) /
                (2 ^ (m - 1) : ℝ)
            else R) ≤
            (Module.finrank (ZMod 2) (C m) : ℝ) / (2 ^ m : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop (max 1 m₀), ht_bounds, hidx] with
        m hm htb hidxm
    have hm1 : 1 ≤ m := le_trans (le_max_left 1 m₀) hm
    have hmm0 : m₀ ≤ m := le_trans (le_max_right 1 m₀) hm
    rcases hopt m hmm0 with ⟨kTilde, ⟨H, hHcard, hHeq, hHgt⟩, hk_eq, hp_lt, hkTilde_eq⟩
    have hidx_eq_kTilde :
        Module.finrank (ZMod 2) (partialDerivCode (idx m hm1) (C m)) = kTilde := by
      by_cases hmem : idx m hm1 ∈ H
      · exact hHeq (idx m hm1) hmem
      · exfalso
        have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨i₀, hi₀⟩ := hHne
        have hlt_gt := hHgt (idx m hm1) hmem
        have hle_min := hidxm hm1 i₀
        have hi₀_eq := hHeq i₀ hi₀
        omega
    have hlt : l m ≤ t m := by
      by_contra hgt
      have hch : Nat.choose (t m) (l m) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hch, zero_mul] at hp_lt; omega
    have hlb_eq := partSymLowerBound_eq_lb htb.1 hlt hk_eq hp_lt
    have hk_le : Module.finrank (ZMod 2) (C m) ≤ 2 ^ m := by
      simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
        using Submodule.finrank_le (C m)
    have hsq := partSymLowerBound_squeeze htb.1 htb.2 hk_le
    have hdim_eq :
        (Module.finrank (ZMod 2) (partialDerivCode (idx m hm1) (C m)) : ℝ) =
          partSymLowerBound m (t m) (Module.finrank (ZMod 2) (C m)) := by
      rw [hidx_eq_kTilde, hkTilde_eq, hlb_eq]
    have hpow_m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hpow_mt : (2 : ℝ) ^ (m - t m) / (2 : ℝ) ^ m = 1 / (2 : ℝ) ^ (t m) := by
      have hsplit : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - t m) * (2 : ℝ) ^ (t m) := by
        rw [← pow_add, Nat.sub_add_cancel htb.2]
      have hpos : (2 : ℝ) ^ (m - t m) ≠ 0 := by positivity
      rw [hsplit]
      field_simp [hpos]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
    rw [dite_eq_left hm1, hdim_eq]
    refine ⟨?_, ?_⟩
    · dsimp [err]
      have hdiv :
          (Module.finrank (ZMod 2) (C m) : ℝ) / (2 : ℝ) ^ m -
              (Nat.choose (t m - 1) (t m / 2) : ℝ) / (2 : ℝ) ^ (t m) =
            ((Module.finrank (ZMod 2) (C m) : ℝ) -
              ((2 : ℝ) ^ (m - t m) * (Nat.choose (t m - 1) (t m / 2) : ℝ))) /
              (2 * (2 : ℝ) ^ (m - 1)) := by
        have he1 :
            (2 : ℝ) ^ (m - t m) * (Nat.choose (t m - 1) (t m / 2) : ℝ) /
                (2 * (2 : ℝ) ^ (m - 1)) =
              ((2 : ℝ) ^ (m - t m) / (2 : ℝ) ^ m) * (Nat.choose (t m - 1) (t m / 2) : ℝ) := by
          rw [hpow_m]; ring
        rw [sub_div, he1, hpow_mt, hpow_m]; ring
      rw [hdiv, div_le_div_iff₀ (by positivity) hpow_pos]
      nlinarith [hsq.1]
    · rw [hpow_m, div_le_div_iff₀ hpow_pos (by positivity)]
      nlinarith [hsq.2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tend hR
    (hboth.mono fun _ h ↦ h.1) (hboth.mono fun _ h ↦ h.2)

/-- **Asymptotic convergence of target derivative rates (Proposition 7, ``)**:
for any sequence of optimal `t`-symmetric codes `C m` of length `2 ^ m` where `t : ℕ → ℕ` is a
monotone unbounded function of `m` with eventually `1 ≤ t m ≤ m` (covering all sublinear strictly
partially symmetric regimes such as `t m = ⌊m/2⌋` or `2 * ⌊m/4⌋ + 1` as well as `t m = m`),
parent rate converging to `R`, and target coordinate selector `idx`, the target partial-derivative
rate converges to `R`. -/
theorem prop_conv
    (C : ∀ m : ℕ, TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2))
    (t l j : ℕ → ℕ) (R : ℝ) (m₀ : ℕ)
    (ht_mono : Monotone t)
    (ht_unbdd : ∀ N : ℕ, ∃ m : ℕ, N ≤ t m)
    (ht_bounds : ∀ᶠ m in Filter.atTop, 1 ≤ t m ∧ t m ≤ m)
    (hopt : ∀ m ≥ m₀, IsOptimalTSymmetric (C m) (t m) (l m) (j m))
    (hR : Filter.Tendsto (fun m ↦ (Module.finrank (ZMod 2) (C m) : ℝ) / (2 ^ m : ℝ))
      Filter.atTop (nhds R))
    (idx : (m : ℕ) → 1 ≤ m → Fin m)
    (hidx : ∀ᶠ m in Filter.atTop, ∀ hm : 1 ≤ m, ∀ i : Fin m,
      Module.finrank (ZMod 2) (partialDerivCode (idx m hm) (C m)) ≤
        Module.finrank (ZMod 2) (partialDerivCode i (C m))) :
    Filter.Tendsto
      (fun m ↦ if hm : 1 ≤ m then
        (Module.finrank (ZMod 2) (partialDerivCode (idx m hm) (C m)) : ℝ) / (2 ^ (m - 1) : ℝ)
      else R)
      Filter.atTop (nhds R) := by
  have ht_tend : Filter.Tendsto t Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦
      let ⟨mN, hmN⟩ := ht_unbdd N
      ⟨mN, fun _ hm ↦ hmN.trans (ht_mono hm)⟩
  exact prop_conv_of_tendsto C t l j R m₀ ht_tend ht_bounds hopt hR idx hidx

end ConvexityAsymptotics

end Papers.arxiv_2104_06084

end

