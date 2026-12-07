module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadiusz Jadczyk, "On the bundle of
   Clifford algebras over the space of quadratic forms", arXiv:2103.09767 (v4),
   https://arxiv.org/abs/2103.09767, DOI: https://doi.org/10.1007/s00006-022-01251-x. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.PfaffianPath
public import Papers.arxiv_2103_09767.TensorBourbaki
public import TauCeti.LinearAlgebra.End.Exp

/-!
# Pairing Expansion, Divided-Power Sequence, and Pfaffian Formulas for Bourbaki's Map

Continuing `Papers.«arxiv-2103.09767».TensorBourbaki`, this module formalizes the remainder of
Section 1 of Arkadiusz Jadczyk, *On the bundle of Clifford algebras over the space of quadratic
forms* (`arXiv:2103.09767v4`, `main.tex`, lines 329–450), under
standard Lean axioms:

1. **Pairing-permutation expansion of `bourbakiMap F (tprod R M p x)`** (`\label{prop:ln}`,
   `gradedProj_bourbakiMap_tprod_eq_sum`, `bourbakiMap_tprod_eq_sum`): full combinatorial
   bijection proof via `IsPairingPerm` and `omitPairedTprod`.
2. **Divided-power sequence `a_k^F` and characteristic-zero exponential** (`\label{sec:lexp}`,
   `\label{def:ak}`, `\label{eq:dp}`): `pairAnnihilate F k`, finite-support decomposition
   `bourbakiMap_eq_finsum_pairAnnihilate`, binomial composition
   `pairAnnihilate_comp_pairAnnihilate`, mutual commutativity `pairAnnihilate_comm`, factorial
   power law `pairAnnihilate_one_pow`, local nilpotence
   `exists_pow_pairAnnihilate_one_apply_eq_zero`, and the characteristic-zero exponential
   equivalence `locallyNilpotentExp_pairAnnihilate_one_eq_bourbakiEquiv`.
3. **Alternating bilinear forms and Pfaffians** (`\label{def:pfa}` and lines 440–450):
   `isPairingPerm_two_mul_iff_isPfaffianPerm` and `pfaffian_gramMatrix_and_det_eq_sq`, equating
   the scalar component `ω = algebraMapInv (λ_F (x₁ ⊗ ⋯ ⊗ x_{2n}))` with the Pfaffian of the
   Gram matrix `(F(x_i, x_j))` and verifying `det (F(x_i, x_j)) = ω ^ 2`.

## Main declarations

- `TensorAlgebra.gradedProj_bourbakiMap_tprod_eq_sum`, `TensorAlgebra.bourbakiMap_tprod_eq_sum`
- `TensorAlgebra.pairAnnihilate`, `TensorAlgebra.bourbakiMap_eq_finsum_pairAnnihilate`,
  `TensorAlgebra.pairAnnihilate_comp_pairAnnihilate`, `TensorAlgebra.pairAnnihilate_comm`,
  `TensorAlgebra.pairAnnihilate_one_pow`,
  `TensorAlgebra.exists_pow_pairAnnihilate_one_apply_eq_zero`,
  `TensorAlgebra.bourbakiMap_eq_finsum_inv_factorial_smul_pow`,
  `TensorAlgebra.locallyNilpotentExp_pairAnnihilate_one_eq_bourbakiEquiv`
- `LinearMap.BilinForm.isAlternating_gramMatrix`,
  `TensorAlgebra.isPairingPerm_two_mul_iff_isPfaffianPerm`,
  `TensorAlgebra.pfaffian_gramMatrix_and_det_eq_sq`

## Source correspondence

- `\label{prop:ln}`, `\label{eq:ls}`, `\label{eq:lfk}`:
  `TensorAlgebra.gradedProj_bourbakiMap_tprod_eq_sum`, `TensorAlgebra.bourbakiMap_tprod_eq_sum`.
- `\label{sec:lexp}`, `\label{def:ak}`, `\label{eq:lsum}`, `\label{eq:dp}`:
  `TensorAlgebra.pairAnnihilate`, `TensorAlgebra.pairAnnihilate_zero`,
  `TensorAlgebra.bourbakiMap_eq_finsum_pairAnnihilate`,
  `TensorAlgebra.pairAnnihilate_comp_pairAnnihilate`, `TensorAlgebra.pairAnnihilate_comm`,
  `TensorAlgebra.pairAnnihilate_one_pow`,
  `TensorAlgebra.exists_pow_pairAnnihilate_one_apply_eq_zero`,
  `TensorAlgebra.bourbakiMap_eq_finsum_inv_factorial_smul_pow`,
  `TensorAlgebra.locallyNilpotentExp_pairAnnihilate_one_eq_bourbakiEquiv`.
- `\label{def:pfa}` and Corollary 1.17: `TensorAlgebra.isPairingPerm_two_mul_iff_isPfaffianPerm`,
  `TensorAlgebra.pfaffian_gramMatrix_and_det_eq_sq`.

## Formalization notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2103_09767

open scoped DirectSum
open _root_.LinearMap (BilinForm)

namespace TensorAlgebra

open _root_.TensorAlgebra

/-! ### 0. Internal Tensor Extensionality and Parity Vanishing Helpers -/

section InternalHelpers

variable {R M E : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup E] [Module R E]

private theorem linearMap_ext_tprod' {L₁ L₂ : TensorAlgebra R M →ₗ[R] E}
    (h : ∀ (n : ℕ) (m : Fin n → M), L₁ (tprod R M n m) = L₂ (tprod R M n m)) : L₁ = L₂ := by
  ext x
  rw [← ofDirectSum_toDirectSum x]
  generalize toDirectSum x = y
  induction y using DirectSum.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | of d z =>
    induction z using PiTensorProduct.induction_on with
    | add u v hu hv => simp only [map_add, hu, hv]
    | smul_tprod r m =>
      rw [DirectSum.of_smul, map_smul, map_smul, map_smul, ofDirectSum_of_tprod, h]

private theorem linearMap_ext_one_ι_mul' {L₁ L₂ : TensorAlgebra R M →ₗ[R] E}
    (h1 : L₁ 1 = L₂ 1)
    (hι : ∀ (x : M) (u : TensorAlgebra R M), L₁ u = L₂ u → L₁ (ι R x * u) = L₂ (ι R x * u)) :
    L₁ = L₂ := by
  have hlist : ∀ l : List M, L₁ (l.map (ι R)).prod = L₂ (l.map (ι R)).prod := by
    intro l
    induction l with
    | nil => simpa using h1
    | cons x xs ih => simpa only [List.map_cons, List.prod_cons] using hι x _ ih
  refine linearMap_ext_tprod' fun n m ↦ ?_
  have hm := hlist (List.ofFn m)
  rwa [List.map_ofFn] at hm

private theorem gradedProj_bourbakiMap_eq_zero_of_parity_ne (F : BilinForm R M)
    {p q : ℕ} (hpq : (p : ZMod 2) ≠ (q : ZMod 2)) {u : TensorAlgebra R M}
    (hu : u ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ p) :
    gradedProj q (bourbakiMap F u) = 0 := by
  induction hu using Submodule.pow_induction_on_left' generalizing q with
  | algebraMap r =>
    rw [bourbakiMap_algebraMap]
    exact gradedProj_eq_zero_of_mem_ne (p := q) (q := 0) (fun hq0 ↦ hpq (by rw [hq0]))
      (by rw [pow_zero]; exact Submodule.mem_one.mpr ⟨r, rfl⟩)
  | add x y k _ _ ihx ihy =>
    rw [map_add, map_add, ihx hpq, ihy hpq, add_zero]
  | mem_mul m hm k x _ ih =>
    obtain ⟨v, rfl⟩ := hm
    rw [bourbakiMap_ι_mul, map_add, contractBilin_eq_contractLeft]
    cases q with
    | zero =>
      rw [gradedProj_ι_mul_zero, add_zero, gradedProj_contractLeft]
      have hne : (k : ZMod 2) ≠ ((1 : ℕ) : ZMod 2) := by
        intro heq
        apply hpq
        rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, heq, Nat.cast_one, Nat.cast_zero]
        decide
      rw [ih hne, map_zero]
    | succ r =>
      rw [gradedProj_contractLeft, gradedProj_ι_mul_succ]
      have h1 : gradedProj (r + 1 + 1) (bourbakiMap F x) = 0 := by
        refine ih fun heq ↦ hpq ?_
        rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, heq, Nat.cast_add, Nat.cast_add,
          Nat.cast_one]
        have h2 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [add_assoc (r : ZMod 2) 1 1, h2, add_zero]
      have h2 : gradedProj r (bourbakiMap F x) = 0 := by
        refine ih fun heq ↦ hpq ?_
        rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, heq, Nat.cast_add, Nat.cast_one]
      rw [h1, h2, map_zero, mul_zero, add_zero]

private theorem exists_two_mul_add_of_le_of_zmod_eq {q p : ℕ} (hqp : q ≤ p)
    (hpar : (p : ZMod 2) = (q : ZMod 2)) : ∃ k : ℕ, 2 * k ≤ p ∧ q = p - 2 * k := by
  have hdiff : ((p - q : ℕ) : ZMod 2) = 0 := by
    rw [Nat.cast_sub hqp, hpar, sub_self]
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff_even).mp hdiff
  refine ⟨k, by omega, by omega⟩

end InternalHelpers

/-! ### 1. Combinatorial Pairing Expansion (`Proposition 1.11`) -/

section PairingExpansion

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private theorem strictMono_perm_eq_id {p : ℕ} {π : Equiv.Perm (Fin p)} (hπ : StrictMono π) :
    π = 1 := by
  have heq : (π : Fin p → Fin p) = Finset.univ.orderEmbOfFin (Finset.card_fin p) :=
    Finset.orderEmbOfFin_unique (Finset.card_fin p) (fun _ ↦ Finset.mem_univ _) hπ
  have hid : (id : Fin p → Fin p) = Finset.univ.orderEmbOfFin (Finset.card_fin p) :=
    Finset.orderEmbOfFin_unique (Finset.card_fin p) (fun _ ↦ Finset.mem_univ _) strictMono_id
  exact Equiv.ext fun i ↦ congrFun (heq.trans hid.symm) i

private theorem isPairingPerm_zero_iff {p : ℕ} {π : Equiv.Perm (Fin p)} :
    IsPairingPerm p 0 π ↔ π = 1 := by
  refine ⟨fun ⟨_, _, _, hmono⟩ ↦ strictMono_perm_eq_id fun a b hab ↦ ?_, fun h ↦ ?_⟩
  · simpa using hmono ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hab))
  · subst h
    refine ⟨Nat.zero_le p, fun s ↦ Fin.elim0 s, fun s₁ ↦ Fin.elim0 s₁, fun r₁ r₂ hr ↦ ?_⟩
    exact Fin.mk_lt_mk.mpr (by simpa using Fin.lt_def.mp hr)

/-- At `k = 0`, `omitPairedTprod x 0 (Nat.zero_le p) 1` equals `tprod R M p x`. -/
@[simp]
theorem omitPairedTprod_zero_one {p : ℕ} (x : Fin p → M) :
    omitPairedTprod (R := R) x 0 (Nat.zero_le p) 1 = tprod R M p x := by
  rw [omitPairedTprod_def]
  have hcast : ∀ {m : ℕ} (hm : m = p) (y : Fin m → M),
      (∀ r : Fin m, y r = x ⟨r.1, hm ▸ r.2⟩) → tprod R M m y = tprod R M p x := by
    intro m hm y hy
    subst hm
    exact congrArg (tprod R M m) (funext fun r ↦ hy r)
  exact hcast (by omega) _ fun r ↦ by simp

private def succEmbPairing (p : ℕ) : Fin p ↪ Fin (p + 1) :=
  ⟨Fin.succ, Fin.succ_injective _⟩

private lemma succEmbPairing_apply (p : ℕ) (i : Fin p) :
    succEmbPairing p i = i.succ := rfl

private lemma zero_notMem_range_succEmbPairing (p : ℕ) :
    (0 : Fin (p + 1)) ∉ Set.range (succEmbPairing p) := by
  rintro ⟨i, hi⟩
  exact Fin.succ_ne_zero i hi

private def shift2EmbPairing (q : ℕ) : Fin q ↪ Fin (q + 2) :=
  ⟨fun j ↦ ⟨j.1 + 2, by omega⟩,
    fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

private lemma shift2EmbPairing_apply (q : ℕ) (j : Fin q) :
    shift2EmbPairing q j = ⟨j.1 + 2, by omega⟩ := rfl

private lemma lt_two_notMem_range_shift2EmbPairing {q : ℕ} {x : Fin (q + 2)} (hx : x.1 < 2) :
    x ∉ Set.range (shift2EmbPairing q) := by
  rintro ⟨j, hj⟩
  have : j.1 + 2 = x.1 := congrArg Fin.val hj
  omega

private def pairingSplitZeroPerm {p k : ℕ} (hk : 2 * k ≤ p)
    (τ : Equiv.Perm (Fin p)) : Equiv.Perm (Fin (p + 1)) :=
  τ.viaFintypeEmbedding (succEmbPairing p) * Fin.cycleRange ⟨2 * k, by omega⟩

private lemma pairingSplitZeroPerm_pair {p k : ℕ} (hk : 2 * k ≤ p)
    (τ : Equiv.Perm (Fin p)) (i : Fin (2 * k)) :
    pairingSplitZeroPerm hk τ ⟨i.1, by omega⟩ = (τ ⟨i.1, by omega⟩).succ := by
  rw [pairingSplitZeroPerm, Equiv.Perm.mul_apply,
    Fin.cycleRange_of_lt (Fin.mk_lt_mk.mpr i.isLt)]
  have hval : (⟨i.1, by omega⟩ : Fin (p + 1)) + 1 = succEmbPairing p ⟨i.1, by omega⟩ := by
    ext
    dsimp [succEmbPairing]
    rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def]; simp; omega)]
  rw [hval, Equiv.Perm.viaFintypeEmbedding_apply_image]
  rfl

private lemma pairingSplitZeroPerm_mid {p k : ℕ} (hk : 2 * k ≤ p)
    (τ : Equiv.Perm (Fin p)) :
    pairingSplitZeroPerm hk τ ⟨2 * k, by omega⟩ = 0 := by
  rw [pairingSplitZeroPerm, Equiv.Perm.mul_apply, Fin.cycleRange_self,
    Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (zero_notMem_range_succEmbPairing p)]

private lemma pairingSplitZeroPerm_tail {p k : ℕ} (hk : 2 * k ≤ p)
    (τ : Equiv.Perm (Fin p)) (r : Fin (p - 2 * k)) :
    pairingSplitZeroPerm hk τ ⟨2 * k + (r.1 + 1), by omega⟩ =
      (τ ⟨2 * k + r.1, by omega⟩).succ := by
  rw [pairingSplitZeroPerm, Equiv.Perm.mul_apply,
    Fin.cycleRange_of_gt (Fin.mk_lt_mk.mpr (by omega)),
    show (⟨2 * k + (r.1 + 1), by omega⟩ : Fin (p + 1)) =
      succEmbPairing p ⟨2 * k + r.1, by omega⟩ from Fin.ext (by simp [succEmbPairing]; omega),
    Equiv.Perm.viaFintypeEmbedding_apply_image]
  rfl

private lemma sign_pairingSplitZeroPerm {p k : ℕ} (hk : 2 * k ≤ p)
    (τ : Equiv.Perm (Fin p)) :
    Equiv.Perm.sign (pairingSplitZeroPerm hk τ) = Equiv.Perm.sign τ := by
  rw [pairingSplitZeroPerm, map_mul, Equiv.Perm.viaFintypeEmbedding_sign, Fin.sign_cycleRange,
    Fin.val_mk, show (-1 : ℤˣ) ^ (2 * k) = 1 by rw [pow_mul, neg_one_sq, one_pow], mul_one]

private lemma pairingSplitZeroPerm_injective {p k : ℕ} (hk : 2 * k ≤ p) :
    Function.Injective (pairingSplitZeroPerm hk) := fun τ₁ τ₂ h ↦ by
  have h1 := mul_right_cancel h
  ext i
  have hi := congrArg (fun σ : Equiv.Perm (Fin (p + 1)) ↦ σ (succEmbPairing p i)) h1
  rw [Equiv.Perm.viaFintypeEmbedding_apply_image, Equiv.Perm.viaFintypeEmbedding_apply_image,
    succEmbPairing_apply] at hi
  exact congrArg Fin.val (Fin.succ_injective _ hi)

private lemma isPairingPerm_pairingSplitZeroPerm_iff {p k : ℕ} (hk : 2 * k ≤ p)
    (τ : Equiv.Perm (Fin p)) :
    IsPairingPerm (p + 1) k (pairingSplitZeroPerm hk τ) ↔ IsPairingPerm p k τ := by
  refine ⟨fun ⟨_, h1, h2, h3⟩ ↦ ⟨hk, fun s ↦ ?_, fun s₁ s₂ hs ↦ ?_, fun r₁ r₂ hr ↦ ?_⟩,
      fun ⟨_, h1, h2, h3⟩ ↦ ⟨by omega, fun s ↦ ?_, fun s₁ s₂ hs ↦ ?_, fun r₁ r₂ hr ↦ ?_⟩⟩
  · have h := h1 s
    rw [pairingSplitZeroPerm_pair hk τ ⟨2 * s.1, by omega⟩,
      pairingSplitZeroPerm_pair hk τ ⟨2 * s.1 + 1, by omega⟩, Fin.succ_lt_succ_iff] at h
    exact h
  · have h := h2 s₁ s₂ hs
    rw [pairingSplitZeroPerm_pair hk τ ⟨2 * s₁.1, by omega⟩,
      pairingSplitZeroPerm_pair hk τ ⟨2 * s₂.1, by omega⟩, Fin.succ_lt_succ_iff] at h
    exact h
  · have h := h3 ⟨r₁.1 + 1, by omega⟩ ⟨r₂.1 + 1, by omega⟩
      (Fin.mk_lt_mk.mpr (by simpa using Fin.lt_def.mp hr))
    rw [pairingSplitZeroPerm_tail hk τ r₁, pairingSplitZeroPerm_tail hk τ r₂,
      Fin.succ_lt_succ_iff] at h
    exact h
  · rw [pairingSplitZeroPerm_pair hk τ ⟨2 * s.1, by omega⟩,
      pairingSplitZeroPerm_pair hk τ ⟨2 * s.1 + 1, by omega⟩, Fin.succ_lt_succ_iff]
    exact h1 s
  · rw [pairingSplitZeroPerm_pair hk τ ⟨2 * s₁.1, by omega⟩,
      pairingSplitZeroPerm_pair hk τ ⟨2 * s₂.1, by omega⟩, Fin.succ_lt_succ_iff]
    exact h2 s₁ s₂ hs
  · rcases Nat.eq_zero_or_pos r₁.1 with hr1 | hr1
    · have hr2_pos : 0 < r₂.1 := lt_of_le_of_lt (Nat.zero_le _) hr
      let b : Fin (p - 2 * k) := ⟨r₂.1 - 1, by omega⟩
      have hr1eq : (⟨2 * k + r₁.1, by omega⟩ : Fin (p + 1)) = ⟨2 * k, by omega⟩ :=
        Fin.ext (by simp [hr1])
      have hr2eq : (⟨2 * k + r₂.1, by omega⟩ : Fin (p + 1)) = ⟨2 * k + (b.1 + 1), by omega⟩ :=
        Fin.ext (by dsimp [b]; omega)
      rw [hr1eq, hr2eq, pairingSplitZeroPerm_mid, pairingSplitZeroPerm_tail]
      exact Fin.succ_pos _
    · have hr1_lt : r₁.1 - 1 < p - 2 * k := by omega
      have hr2_lt : r₂.1 - 1 < p - 2 * k := by omega
      let a : Fin (p - 2 * k) := ⟨r₁.1 - 1, hr1_lt⟩
      let b : Fin (p - 2 * k) := ⟨r₂.1 - 1, hr2_lt⟩
      have hr1eq : (⟨2 * k + r₁.1, by omega⟩ : Fin (p + 1)) = ⟨2 * k + (a.1 + 1), by omega⟩ :=
        Fin.ext (by dsimp [a]; omega)
      have hr2eq : (⟨2 * k + r₂.1, by omega⟩ : Fin (p + 1)) = ⟨2 * k + (b.1 + 1), by omega⟩ :=
        Fin.ext (by dsimp [b]; omega)
      rw [hr1eq, hr2eq, pairingSplitZeroPerm_tail, pairingSplitZeroPerm_tail, Fin.succ_lt_succ_iff]
      exact h3 a b (Fin.mk_lt_mk.mpr (by
        have hlt : r₁.1 < r₂.1 := hr
        change r₁.1 - 1 < r₂.1 - 1
        omega))

private lemma exists_pairingSplitZeroPerm {p k : ℕ} (hk : 2 * k ≤ p)
    {π : Equiv.Perm (Fin (p + 1))} (hπ : IsPairingPerm (p + 1) k π)
    (hmid : π ⟨2 * k, by omega⟩ = 0) :
    ∃ τ : Equiv.Perm (Fin p), IsPairingPerm p k τ ∧ pairingSplitZeroPerm hk τ = π := by
  let c : Equiv.Perm (Fin (p + 1)) := Fin.cycleRange ⟨2 * k, by omega⟩
  let ρ : Equiv.Perm (Fin (p + 1)) := π * c⁻¹
  have hρ0 : ρ 0 = 0 := by
    rw [Equiv.Perm.mul_apply]
    have hc0 : c⁻¹ 0 = ⟨2 * k, by omega⟩ :=
      c.symm_apply_eq.mpr (Fin.cycleRange_self _).symm
    rw [hc0, hmid]
  have hρ_pos (i : Fin p) : 0 < (ρ (succEmbPairing p i)).1 := by
    have hne : ρ (succEmbPairing p i) ≠ 0 := by
      intro hz
      have := congrArg Fin.val (ρ.injective (hz.trans hρ0.symm))
      change i.1 + 1 = 0 at this
      omega
    exact Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
  let fτ : Fin p → Fin p := fun i ↦
    ⟨(ρ (succEmbPairing p i)).1 - 1, by
      have := hρ_pos i
      have := (ρ (succEmbPairing p i)).2
      omega⟩
  have hfτ_inj : Function.Injective fτ := fun a b hab ↦ by
    have hv := congrArg Fin.val hab
    dsimp [fτ] at hv
    have ha := hρ_pos a
    have hb := hρ_pos b
    have h := congrArg Fin.val
      (ρ.injective (Fin.ext (by omega) : ρ (succEmbPairing p a) = ρ (succEmbPairing p b)))
    change a.1 + 1 = b.1 + 1 at h
    exact Fin.ext (by omega)
  let τ : Equiv.Perm (Fin p) := Equiv.ofBijective fτ (Finite.injective_iff_bijective.mp hfτ_inj)
  have hlift : τ.viaFintypeEmbedding (succEmbPairing p) = ρ := by
    ext x
    cases x using Fin.cases with
    | zero =>
      rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _
        (zero_notMem_range_succEmbPairing p), hρ0]
    | succ i =>
      rw [show i.succ = succEmbPairing p i from rfl, Equiv.Perm.viaFintypeEmbedding_apply_image]
      have := hρ_pos i
      change (succEmbPairing p (fτ i)).1 = (ρ (succEmbPairing p i)).1
      change (fτ i).1 + 1 = (ρ (succEmbPairing p i)).1
      dsimp [fτ]
      omega
  have hcomb : pairingSplitZeroPerm hk τ = π := by
    change τ.viaFintypeEmbedding (succEmbPairing p) * c = π
    rw [hlift]
    exact inv_mul_cancel_right π c
  exact ⟨τ, (isPairingPerm_pairingSplitZeroPerm_iff hk τ).mp (hcomb.symm ▸ hπ), hcomb⟩

private def pairingInsertPairPerm {q : ℕ} (l : Fin (q + 1)) (τ : Equiv.Perm (Fin q)) :
    Equiv.Perm (Fin (q + 2)) :=
  (l.cycleRange⁻¹ : Equiv.Perm _).viaFintypeEmbedding (succEmbPairing (q + 1)) *
    τ.viaFintypeEmbedding (shift2EmbPairing q)

private lemma pairingInsertPairPerm_zero {q : ℕ} (l : Fin (q + 1)) (τ : Equiv.Perm (Fin q)) :
    pairingInsertPairPerm l τ 0 = 0 := by
  rw [pairingInsertPairPerm, Equiv.Perm.mul_apply,
    Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _
      (lt_two_notMem_range_shift2EmbPairing (by simp)),
    Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _
      (zero_notMem_range_succEmbPairing (q + 1))]

private lemma pairingInsertPairPerm_one {q : ℕ} (l : Fin (q + 1)) (τ : Equiv.Perm (Fin q)) :
    pairingInsertPairPerm l τ ⟨1, by omega⟩ = l.succ := by
  rw [pairingInsertPairPerm, Equiv.Perm.mul_apply,
    Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _
      (lt_two_notMem_range_shift2EmbPairing (by simp)),
    show (⟨1, by omega⟩ : Fin (q + 2)) = succEmbPairing (q + 1) 0 from Fin.ext rfl,
    Equiv.Perm.viaFintypeEmbedding_apply_image, Equiv.Perm.inv_def, Fin.cycleRange_symm_zero]
  rfl

private lemma pairingInsertPairPerm_add_two {q : ℕ} (l : Fin (q + 1)) (τ : Equiv.Perm (Fin q))
    (j : Fin q) :
    pairingInsertPairPerm l τ ⟨j.1 + 2, by omega⟩ = (l.succAbove (τ j)).succ := by
  rw [pairingInsertPairPerm, Equiv.Perm.mul_apply,
    show (⟨j.1 + 2, by omega⟩ : Fin (q + 2)) = shift2EmbPairing q j from rfl,
    Equiv.Perm.viaFintypeEmbedding_apply_image,
    show shift2EmbPairing q (τ j) = succEmbPairing (q + 1) (τ j).succ from Fin.ext rfl,
    Equiv.Perm.viaFintypeEmbedding_apply_image, Equiv.Perm.inv_def, Fin.cycleRange_symm_succ]
  rfl

private lemma sign_pairingInsertPairPerm {q : ℕ} (l : Fin (q + 1)) (τ : Equiv.Perm (Fin q)) :
    Equiv.Perm.sign (pairingInsertPairPerm l τ) = (-1 : ℤˣ) ^ (l : ℕ) * Equiv.Perm.sign τ := by
  rw [pairingInsertPairPerm, map_mul, Equiv.Perm.viaFintypeEmbedding_sign,
    Equiv.Perm.viaFintypeEmbedding_sign, Equiv.Perm.sign_inv, Fin.sign_cycleRange]

private lemma pairingInsertPairPerm_injective (q : ℕ) :
    Function.Injective (fun p : Fin (q + 1) × Equiv.Perm (Fin q) ↦
      pairingInsertPairPerm p.1 p.2) := by
  rintro ⟨l₁, τ₁⟩ ⟨l₂, τ₂⟩ heq
  have h1 := congrFun (congrArg DFunLike.coe heq) ⟨1, by omega⟩
  rw [pairingInsertPairPerm_one, pairingInsertPairPerm_one] at h1
  obtain rfl : l₁ = l₂ := Fin.succ_injective _ h1
  refine Prod.ext rfl (Equiv.ext fun j ↦ ?_)
  have hj := congrFun (congrArg DFunLike.coe heq) ⟨j.1 + 2, by omega⟩
  rw [pairingInsertPairPerm_add_two, pairingInsertPairPerm_add_two] at hj
  exact Fin.succAbove_right_injective (Fin.succ_injective _ hj)

private lemma pairingInsertPairPerm_tail {q k : ℕ}
    (l : Fin (q + 1)) (τ : Equiv.Perm (Fin q)) (r : ℕ) (hr : 2 * (k + 1) + r < q + 2) :
    pairingInsertPairPerm l τ ⟨2 * (k + 1) + r, hr⟩ =
      (l.succAbove (τ ⟨2 * k + r, by omega⟩)).succ := by
  have h1 : (⟨2 * (k + 1) + r, hr⟩ : Fin (q + 2)) = ⟨(⟨2 * k + r, by omega⟩ : Fin q).1 + 2,
      by omega⟩ :=
    Fin.ext (by change 2 * (k + 1) + r = 2 * k + r + 2; omega)
  rw [h1]
  exact pairingInsertPairPerm_add_two l τ ⟨2 * k + r, by omega⟩

private lemma isPairingPerm_insertPairPerm_iff {q k : ℕ} (hk : 2 * k ≤ q) (l : Fin (q + 1))
    (τ : Equiv.Perm (Fin q)) :
    IsPairingPerm (q + 2) (k + 1) (pairingInsertPairPerm l τ) ↔ IsPairingPerm q k τ := by
  let f : Fin q → Fin (q + 2) := fun j ↦ (l.succAbove j).succ
  have hf : StrictMono f := fun a b hab ↦
    Fin.succ_lt_succ_iff.mpr (Fin.strictMono_succAbove l hab)
  have hpair (s : Fin k) :
      pairingInsertPairPerm l τ ⟨2 * s.succ.1, by omega⟩ = f (τ ⟨2 * s.1, by omega⟩) ∧
        pairingInsertPairPerm l τ ⟨2 * s.succ.1 + 1, by omega⟩ = f (τ ⟨2 * s.1 + 1, by omega⟩) :=
    ⟨by rw [show (⟨2 * s.succ.1, by omega⟩ : Fin (q + 2)) =
        ⟨(⟨2 * s.1, by omega⟩ : Fin q).1 + 2, by omega⟩ from
          Fin.ext (by change 2 * (s.1 + 1) = 2 * s.1 + 2; omega),
        pairingInsertPairPerm_add_two],
      by rw [show (⟨2 * s.succ.1 + 1, by omega⟩ : Fin (q + 2)) =
        ⟨(⟨2 * s.1 + 1, by omega⟩ : Fin q).1 + 2, by omega⟩ from
          Fin.ext (by change 2 * (s.1 + 1) + 1 = 2 * s.1 + 1 + 2; omega),
        pairingInsertPairPerm_add_two]⟩
  refine ⟨fun ⟨_, h1, h2, h3⟩ ↦ ⟨hk, fun s ↦ hf.lt_iff_lt.mp ?_, fun s₁ s₂ hs ↦ hf.lt_iff_lt.mp ?_,
      fun r₁ r₂ hr ↦ hf.lt_iff_lt.mp ?_⟩,
    fun ⟨_, h1, h2, h3⟩ ↦ ⟨by omega, fun s ↦ ?_, fun s₁ s₂ hs ↦ ?_, fun r₁ r₂ hr ↦ ?_⟩⟩
  · rw [← (hpair s).1, ← (hpair s).2]; exact h1 s.succ
  · rw [← (hpair s₁).1, ← (hpair s₂).1]; exact h2 s₁.succ s₂.succ (Fin.succ_lt_succ_iff.mpr hs)
  · have hlt3 := h3 ⟨r₁.1, by omega⟩ ⟨r₂.1, by omega⟩ (Fin.mk_lt_mk.mpr hr)
    change f (τ ⟨2 * k + r₁.1, by omega⟩) < f (τ ⟨2 * k + r₂.1, by omega⟩)
    dsimp [f]
    rw [← pairingInsertPairPerm_tail l τ r₁.1 (by omega),
      ← pairingInsertPairPerm_tail l τ r₂.1 (by omega)]
    exact hlt3
  · cases s using Fin.cases with
    | zero =>
      change pairingInsertPairPerm l τ 0 < pairingInsertPairPerm l τ ⟨1, by omega⟩
      rw [pairingInsertPairPerm_zero, pairingInsertPairPerm_one]
      exact Fin.succ_pos l
    | succ s => rw [(hpair s).1, (hpair s).2]; exact hf (h1 s)
  · cases s₁ using Fin.cases with
    | zero =>
      cases s₂ using Fin.cases with
      | zero => exact (lt_irrefl _ hs).elim
      | succ s₂ =>
        change pairingInsertPairPerm l τ 0 < pairingInsertPairPerm l τ ⟨2 * s₂.succ.1, by omega⟩
        rw [pairingInsertPairPerm_zero, (hpair s₂).1]
        exact Fin.succ_pos _
    | succ s₁ =>
      cases s₂ using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hs).elim
      | succ s₂ => rw [(hpair s₁).1, (hpair s₂).1]; exact hf (h2 s₁ s₂ (Fin.succ_lt_succ_iff.mp hs))
  · rw [pairingInsertPairPerm_tail l τ r₁.1 (by omega),
      pairingInsertPairPerm_tail l τ r₂.1 (by omega)]
    exact hf (h3 ⟨r₁.1, by omega⟩ ⟨r₂.1, by omega⟩ (Fin.mk_lt_mk.mpr hr))

private lemma exists_pairingInsertPairPerm {q k : ℕ} (hk : 2 * k ≤ q)
    {π : Equiv.Perm (Fin (q + 2))} (hπ : IsPairingPerm (q + 2) (k + 1) π) (h0 : π 0 = 0) :
    ∃ (l : Fin (q + 1)) (τ : Equiv.Perm (Fin q)),
      IsPairingPerm q k τ ∧ pairingInsertPairPerm l τ = π := by
  have h1_pos : 0 < (π ⟨1, by omega⟩).1 := by
    have hne : π ⟨1, by omega⟩ ≠ π 0 :=
      fun h ↦ (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val (π.injective h))
    rw [h0] at hne
    exact Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
  let l : Fin (q + 1) := ⟨(π ⟨1, by omega⟩).1 - 1, by have := (π ⟨1, by omega⟩).2; omega⟩
  have hl_eq : π ⟨1, by omega⟩ = succEmbPairing (q + 1) l :=
    Fin.ext (show _ = _ - 1 + 1 by omega)
  let α : Equiv.Perm (Fin (q + 2)) :=
    (l.cycleRange⁻¹ : Equiv.Perm _).viaFintypeEmbedding (succEmbPairing (q + 1))
  let ρ : Equiv.Perm (Fin (q + 2)) := α⁻¹ * π
  have hρ0 : ρ 0 = 0 := by
    rw [Equiv.Perm.mul_apply, h0]
    exact α.symm_apply_eq.mpr
      (Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _
        (zero_notMem_range_succEmbPairing (q + 1))).symm
  have hρ1 : ρ ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
    rw [Equiv.Perm.mul_apply, hl_eq]
    refine α.symm_apply_eq.mpr ?_
    rw [show (⟨1, by omega⟩ : Fin (q + 2)) = succEmbPairing (q + 1) 0 from Fin.ext rfl,
      Equiv.Perm.viaFintypeEmbedding_apply_image, Equiv.Perm.inv_def, Fin.cycleRange_symm_zero]
  have hρ_ge2 (j : Fin q) : 2 ≤ (ρ (shift2EmbPairing q j)).1 := by
    by_contra hlt
    rcases (show (ρ (shift2EmbPairing q j)).1 = 0 ∨ (ρ (shift2EmbPairing q j)).1 = 1 by omega)
        with hc | hc
    · have h := congrArg Fin.val
        (ρ.injective ((show ρ (shift2EmbPairing q j) = 0 from Fin.ext hc).trans hρ0.symm))
      change j.1 + 2 = 0 at h
      omega
    · have h := congrArg Fin.val
        (ρ.injective ((show ρ (shift2EmbPairing q j) = ⟨1, by omega⟩ from Fin.ext hc).trans
          hρ1.symm))
      change j.1 + 2 = 1 at h
      omega
  let fτ : Fin q → Fin q := fun j ↦
    ⟨(ρ (shift2EmbPairing q j)).1 - 2, by
      have := (ρ (shift2EmbPairing q j)).2
      have := hρ_ge2 j
      omega⟩
  have hfτ_inj : Function.Injective fτ := fun a b hab ↦ by
    have hv := congrArg Fin.val hab
    dsimp [fτ] at hv
    have ha := hρ_ge2 a
    have hb := hρ_ge2 b
    have h := congrArg Fin.val
      (ρ.injective (Fin.ext (by omega) : ρ (shift2EmbPairing q a) = ρ (shift2EmbPairing q b)))
    change a.1 + 2 = b.1 + 2 at h
    exact Fin.ext (by omega)
  let τ : Equiv.Perm (Fin q) := Equiv.ofBijective fτ (Finite.injective_iff_bijective.mp hfτ_inj)
  have hlift : τ.viaFintypeEmbedding (shift2EmbPairing q) = ρ := by
    ext x
    by_cases hx : x.1 < 2
    · rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _
        (lt_two_notMem_range_shift2EmbPairing hx)]
      rcases (show x.1 = 0 ∨ x.1 = 1 by omega) with hx0 | hx1
      · rw [show x = 0 from Fin.ext hx0, hρ0]
      · rw [show x = ⟨1, by omega⟩ from Fin.ext hx1, hρ1]
    · let j : Fin q := ⟨x.1 - 2, by omega⟩
      rw [show x = shift2EmbPairing q j from Fin.ext (show x.1 = (x.1 - 2) + 2 by omega),
        Equiv.Perm.viaFintypeEmbedding_apply_image]
      have := hρ_ge2 j
      change (shift2EmbPairing q (fτ j)).1 = (ρ (shift2EmbPairing q j)).1
      change (fτ j).1 + 2 = (ρ (shift2EmbPairing q j)).1
      dsimp [fτ]
      omega
  have hcomb : pairingInsertPairPerm l τ = π := by
    change α * τ.viaFintypeEmbedding (shift2EmbPairing q) = π
    rw [hlift, mul_inv_cancel_left]
  exact ⟨l, τ, (isPairingPerm_insertPairPerm_iff hk l τ).mp (hcomb.symm ▸ hπ), hcomb⟩

private lemma isPairingPerm_zero_dichotomy {q k : ℕ} (hk : 2 * (k + 1) ≤ q + 2)
    {π : Equiv.Perm (Fin (q + 2))} (hπ : IsPairingPerm (q + 2) (k + 1) π) :
    π 0 = 0 ∨ ∃ hlt : 2 * (k + 1) ≤ q + 1, π ⟨2 * (k + 1), by omega⟩ = 0 := by
  obtain ⟨i, hi⟩ := π.surjective 0
  rcases Nat.lt_or_ge i.1 (2 * (k + 1)) with hlt | hge
  · have hi0 : i.1 = 0 := by
      by_contra hne
      rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
      · let s : Fin (k + 1) := ⟨i.1 / 2, by omega⟩
        have hs0 : 0 < s := Fin.pos_iff_ne_zero.mpr (Fin.ne_of_val_ne (by dsimp [s]; omega))
        have hlt0 := hπ.2.2.1 0 s hs0
        have hi_eq : (⟨2 * s.1, by omega⟩ : Fin (q + 2)) = i :=
          Fin.ext (by dsimp [s]; omega)
        rw [hi_eq, hi] at hlt0
        exact (Fin.zero_le _).not_gt hlt0
      · let s : Fin (k + 1) := ⟨i.1 / 2, by omega⟩
        have hlt0 := hπ.2.1 s
        have hi_eq : (⟨2 * s.1 + 1, by omega⟩ : Fin (q + 2)) = i :=
          Fin.ext (by dsimp [s]; omega)
        rw [hi_eq, hi] at hlt0
        exact (Fin.zero_le _).not_gt hlt0
    left
    have hi_eq : i = 0 := Fin.ext hi0
    rwa [hi_eq] at hi
  · have hlt2 : 2 * (k + 1) ≤ q + 1 := by omega
    have hitail : i.1 = 2 * (k + 1) := by
      by_contra hne
      have hgt : 2 * (k + 1) < i.1 := lt_of_le_of_ne hge (Ne.symm hne)
      let r₁ : Fin (q + 2 - 2 * (k + 1)) := ⟨0, by omega⟩
      let r₂ : Fin (q + 2 - 2 * (k + 1)) := ⟨i.1 - 2 * (k + 1), by omega⟩
      have hlt0 := hπ.2.2.2 r₁ r₂ (Fin.mk_lt_mk.mpr (by omega))
      have hi_eq : (⟨2 * (k + 1) + r₂.1, by omega⟩ : Fin (q + 2)) = i :=
        Fin.ext (by dsimp [r₂]; omega)
      rw [hi_eq, hi] at hlt0
      exact (Fin.zero_le _).not_gt hlt0
    right
    refine ⟨hlt2, ?_⟩
    have hi_eq : i = ⟨2 * (k + 1), by omega⟩ := Fin.ext hitail
    rwa [hi_eq] at hi

private theorem gradedProj_bourbakiMap_tprod_pairing (F : BilinForm R M) :
    ∀ (p k : ℕ) (hk : 2 * k ≤ p) (x : Fin p → M),
      gradedProj (p - 2 * k) (bourbakiMap F (tprod R M p x)) =
        ∑ π : Equiv.Perm (Fin p) with IsPairingPerm p k π,
          (Equiv.Perm.sign π : R) •
            (∏ s : Fin k, F (x (π ⟨2 * s.1, by omega⟩)) (x (π ⟨2 * s.1 + 1, by omega⟩))) •
              omitPairedTprod x k hk π := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro k hk x
    cases k with
    | zero =>
      rw [Nat.mul_zero, Nat.sub_zero,
        gradedProj_bourbakiMap_self_of_mem F (tprod_mem_pow_range_ι p x),
        show Finset.univ.filter (IsPairingPerm p 0) = {1} by
          ext π
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact isPairingPerm_zero_iff]
      simp
    | succ k' =>
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
      have hcons :
          tprod R M (q + 2) x = ι R (x 0) * tprod R M (q + 1) (x ∘ Fin.succ) := by
        simp [tprod_apply, List.ofFn_succ, Function.comp_def]
      rw [hcons, bourbakiMap_ι_mul, map_add, contractBilin_eq_contractLeft,
        ← bourbakiMap_contractLeft, show q + 2 - 2 * (k' + 1) = q - 2 * k' by omega]
      have htermB :
          gradedProj (q - 2 * k')
              (bourbakiMap F (contractLeft (F (x 0)) (tprod R M (q + 1) (x ∘ Fin.succ)))) =
            ∑ π ∈ (Finset.univ.filter (IsPairingPerm (q + 2) (k' + 1))).filter
                (fun π ↦ π 0 = 0),
              (Equiv.Perm.sign π : R) •
                (∏ s : Fin (k' + 1),
                  F (x (π ⟨2 * s.1, by omega⟩)) (x (π ⟨2 * s.1 + 1, by omega⟩))) •
                  omitPairedTprod x (k' + 1) hk π := by
        rw [contractLeft_tprod_succ, map_sum, map_sum]
        have hl (l : Fin (q + 1)) :
            gradedProj (q - 2 * k')
                (bourbakiMap F (((-1 : R) ^ (l : ℕ) * F (x 0) (x l.succ)) •
                  tprod R M q ((x ∘ Fin.succ) ∘ l.succAbove))) =
              ∑ τ : Equiv.Perm (Fin q) with IsPairingPerm q k' τ,
                (Equiv.Perm.sign (pairingInsertPairPerm l τ) : R) •
                  (∏ s : Fin (k' + 1),
                    F (x (pairingInsertPairPerm l τ ⟨2 * s.1, by omega⟩))
                      (x (pairingInsertPairPerm l τ ⟨2 * s.1 + 1, by omega⟩))) •
                    omitPairedTprod x (k' + 1) hk (pairingInsertPairPerm l τ) := by
          rw [map_smul, map_smul, ih q (by omega) k' (by omega) ((x ∘ Fin.succ) ∘ l.succAbove),
            Finset.smul_sum]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [sign_pairingInsertPairPerm, Units.val_mul, Int.cast_mul, Units.val_pow_eq_pow_val,
            Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one,
            Fin.prod_univ_succ,
            show pairingInsertPairPerm l τ ⟨2 * (0 : Fin (k' + 1)).1, by omega⟩ = 0 from
              pairingInsertPairPerm_zero l τ,
            show pairingInsertPairPerm l τ ⟨2 * (0 : Fin (k' + 1)).1 + 1, by omega⟩ = l.succ from
              pairingInsertPairPerm_one l τ]
          have hprod :
              (∏ s : Fin k',
                  F (x (pairingInsertPairPerm l τ ⟨2 * s.succ.1, by omega⟩))
                    (x (pairingInsertPairPerm l τ ⟨2 * s.succ.1 + 1, by omega⟩))) =
                ∏ s : Fin k',
                  F (((x ∘ Fin.succ) ∘ l.succAbove) (τ ⟨2 * s.1, by omega⟩))
                    (((x ∘ Fin.succ) ∘ l.succAbove) (τ ⟨2 * s.1 + 1, by omega⟩)) :=
            Finset.prod_congr rfl fun s _ ↦ by
              rw [show (⟨2 * s.succ.1, by omega⟩ : Fin (q + 2)) =
                    ⟨(⟨2 * s.1, by omega⟩ : Fin q).1 + 2, by omega⟩ from Fin.ext (by simp; omega),
                  show (⟨2 * s.succ.1 + 1, by omega⟩ : Fin (q + 2)) =
                    ⟨(⟨2 * s.1 + 1, by omega⟩ : Fin q).1 + 2, by omega⟩ from
                    Fin.ext (by simp; omega),
                  pairingInsertPairPerm_add_two, pairingInsertPairPerm_add_two]
              rfl
          have homit :
              omitPairedTprod (R := R) x (k' + 1) hk (pairingInsertPairPerm l τ) =
                omitPairedTprod (R := R) ((x ∘ Fin.succ) ∘ l.succAbove) k' (by omega) τ := by
            rw [omitPairedTprod_def, omitPairedTprod_def]
            have hcast : ∀ {n : ℕ} (hm : n = q - 2 * k') (y : Fin n → M),
                (∀ r : Fin n, y r = ((x ∘ Fin.succ) ∘ l.succAbove) (τ ⟨2 * k' + r.1, by omega⟩)) →
                  tprod R M n y =
                    tprod R M (q - 2 * k')
                      (fun r ↦ ((x ∘ Fin.succ) ∘ l.succAbove) (τ ⟨2 * k' + r.1, by omega⟩)) := by
              intro n hm y hy
              subst hm
              exact congrArg (tprod R M _) (funext hy)
            refine hcast (by omega) _ fun r ↦ ?_
            rw [show (⟨2 * (k' + 1) + r.1, by omega⟩ : Fin (q + 2)) =
                ⟨(⟨2 * k' + r.1, by omega⟩ : Fin q).1 + 2, by omega⟩ from
                Fin.ext (by change 2 * (k' + 1) + r.1 = 2 * k' + r.1 + 2; omega),
              pairingInsertPairPerm_add_two]
            rfl
          rw [hprod, homit, smul_smul, smul_smul, smul_smul]
          congr 1
          ring
        trans ∑ l : Fin (q + 1),
            ∑ τ : Equiv.Perm (Fin q) with IsPairingPerm q k' τ,
              (Equiv.Perm.sign (pairingInsertPairPerm l τ) : R) •
                (∏ s : Fin (k' + 1),
                  F (x (pairingInsertPairPerm l τ ⟨2 * s.1, by omega⟩))
                    (x (pairingInsertPairPerm l τ ⟨2 * s.1 + 1, by omega⟩))) •
                  omitPairedTprod x (k' + 1) hk (pairingInsertPairPerm l τ)
        · exact Finset.sum_congr rfl fun l _ ↦ hl l
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun (p : Fin (q + 1) × Equiv.Perm (Fin q)) _ ↦
            pairingInsertPairPerm p.1 p.2) ?_ (fun _ _ _ _ h ↦ pairingInsertPairPerm_injective q h)
          ?_ (fun _ _ ↦ rfl)
        · rintro ⟨l, τ⟩ hmem
          simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hmem ⊢
          exact ⟨(isPairingPerm_insertPairPerm_iff (by omega) l τ).mpr hmem,
            pairingInsertPairPerm_zero l τ⟩
        · intro π hπ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
          obtain ⟨l, τ, hτ, rfl⟩ := exists_pairingInsertPairPerm (by omega) hπ.1 hπ.2
          exact ⟨(l, τ), Finset.mem_product.mpr ⟨Finset.mem_univ l,
            Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτ⟩⟩, rfl⟩
      by_cases hA : 2 * (k' + 1) ≤ q + 1
      · have htermA :
            gradedProj (q - 2 * k')
                (ι R (x 0) * bourbakiMap F (tprod R M (q + 1) (x ∘ Fin.succ))) =
              ∑ π ∈ (Finset.univ.filter (IsPairingPerm (q + 2) (k' + 1))).filter
                  (fun π ↦ π ⟨2 * (k' + 1), by omega⟩ = 0),
                (Equiv.Perm.sign π : R) •
                  (∏ s : Fin (k' + 1),
                    F (x (π ⟨2 * s.1, by omega⟩)) (x (π ⟨2 * s.1 + 1, by omega⟩))) •
                    omitPairedTprod x (k' + 1) hk π := by
          rw [show q - 2 * k' = (q + 1 - 2 * (k' + 1)) + 1 by omega, gradedProj_ι_mul_succ,
            ih (q + 1) (by omega) (k' + 1) hA (x ∘ Fin.succ), Finset.mul_sum]
          refine Finset.sum_bij (fun τ _ ↦ pairingSplitZeroPerm hA τ) ?_
            (fun _ _ _ _ h ↦ pairingSplitZeroPerm_injective hA h) ?_ ?_
          · intro τ hτ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
            exact ⟨(isPairingPerm_pairingSplitZeroPerm_iff hA τ).mpr hτ,
              pairingSplitZeroPerm_mid hA τ⟩
          · intro π hπ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
            obtain ⟨τ, hτ, rfl⟩ := exists_pairingSplitZeroPerm hA hπ.1 hπ.2
            exact ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτ⟩, rfl⟩
          · intro τ _
            rw [sign_pairingSplitZeroPerm, mul_smul_comm]
            have hprod :
                (∏ s : Fin (k' + 1),
                    F ((x ∘ Fin.succ) (τ ⟨2 * s.1, by omega⟩))
                      ((x ∘ Fin.succ) (τ ⟨2 * s.1 + 1, by omega⟩))) =
                  ∏ s : Fin (k' + 1),
                    F (x (pairingSplitZeroPerm hA τ ⟨2 * s.1, by omega⟩))
                      (x (pairingSplitZeroPerm hA τ ⟨2 * s.1 + 1, by omega⟩)) :=
              Finset.prod_congr rfl fun s _ ↦ by
                rw [pairingSplitZeroPerm_pair hA τ ⟨2 * s.1, by omega⟩,
                  pairingSplitZeroPerm_pair hA τ ⟨2 * s.1 + 1, by omega⟩]
                rfl
            have homit :
                ι R (x 0) * omitPairedTprod (x ∘ Fin.succ) (k' + 1) hA τ =
                  omitPairedTprod x (k' + 1) hk (pairingSplitZeroPerm hA τ) := by
              rw [omitPairedTprod_def, omitPairedTprod_def]
              have hcast : ∀ {m : ℕ} (hm : q + 1 - 2 * (k' + 1) + 1 = m)
                  (y : Fin m → M) (hpos : 0 < m),
                  y ⟨0, hpos⟩ = x 0 →
                  (∀ r : Fin (q + 1 - 2 * (k' + 1)),
                    y ⟨r.1 + 1, by omega⟩ = (x ∘ Fin.succ) (τ ⟨2 * (k' + 1) + r.1, by omega⟩)) →
                  ι R (x 0) * tprod R M (q + 1 - 2 * (k' + 1))
                      (fun r ↦ (x ∘ Fin.succ) (τ ⟨2 * (k' + 1) + r.1, by omega⟩)) =
                    tprod R M m y := by
                intro m hm y hpos hy0 hyr
                subst hm
                have hcons' : tprod R M (q + 1 - 2 * (k' + 1) + 1) y =
                    ι R (y 0) * tprod R M (q + 1 - 2 * (k' + 1)) (y ∘ Fin.succ) := by
                  simp [tprod_apply, List.ofFn_succ, Function.comp_def]
                rw [hcons', show (0 : Fin (q + 1 - 2 * (k' + 1) + 1)) = ⟨0, hpos⟩ from rfl, hy0]
                congr 2
                exact (funext hyr).symm
              refine hcast (by omega) _ (by omega) ?_ ?_
              · rw [show (⟨2 * (k' + 1) + (⟨0, by omega⟩ : Fin (q + 2 - 2 * (k' + 1))).1,
                      by omega⟩ : Fin (q + 2)) = ⟨2 * (k' + 1), by omega⟩ from
                    Fin.ext (by simp),
                  pairingSplitZeroPerm_mid]
              · intro r
                rw [show (⟨2 * (k' + 1) + (⟨r.1 + 1, by omega⟩ :
                    Fin (q + 2 - 2 * (k' + 1))).1, by omega⟩ : Fin (q + 2)) =
                    ⟨2 * (k' + 1) + (r.1 + 1), by omega⟩ from Fin.ext rfl,
                  pairingSplitZeroPerm_tail]
                rfl
            rw [hprod, mul_smul_comm, homit]
        rw [add_comm, htermA, htermB, ← Finset.sum_union]
        · congr 1
          ext π
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h ↦ h.elim And.left And.left, fun hπ ↦ ?_⟩
          rcases isPairingPerm_zero_dichotomy hk hπ with h0 | ⟨_, hmid⟩
          · exact Or.inr ⟨hπ, h0⟩
          · exact Or.inl ⟨hπ, hmid⟩
        · rw [Finset.disjoint_left]
          intro π hπA hπB
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπA hπB
          have hne : (⟨2 * (k' + 1), by omega⟩ : Fin (q + 2)) ≠ 0 :=
            Fin.ne_of_val_ne (by simp)
          exact hne (π.injective (hπA.2.trans hπB.2.symm))
      · have hq_eq : q = 2 * k' := by omega
        have hzero :
            gradedProj (q - 2 * k')
                (ι R (x 0) * bourbakiMap F (tprod R M (q + 1) (x ∘ Fin.succ))) = 0 := by
          rw [show q - 2 * k' = 0 by omega, gradedProj_ι_mul_zero]
        rw [add_comm, hzero, zero_add, htermB]
        congr 1
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
        intro hπ
        rcases isPairingPerm_zero_dichotomy hk hπ with h0 | ⟨hlt, _⟩
        · exact h0
        · omega

/-- **Explicit pairing expansion of `bourbakiMap F (tprod R M p x)` at degree `p - 2k`**
at degree `p - 2k`. -/
theorem gradedProj_bourbakiMap_tprod_eq_sum (F : BilinForm R M) {p k : ℕ}
    (hk : 2 * k ≤ p) (x : Fin p → M) :
    gradedProj (p - 2 * k) (bourbakiMap F (tprod R M p x)) =
      ∑ π : Equiv.Perm (Fin p) with IsPairingPerm p k π,
        (Equiv.Perm.sign π : R) •
          (∏ s : Fin k, F (x (π ⟨2 * s.1, by omega⟩)) (x (π ⟨2 * s.1 + 1, by omega⟩))) •
            omitPairedTprod x k hk π :=
  gradedProj_bourbakiMap_tprod_pairing F p k hk x

/-- **Explicit pairing expansion of `λ_F(x₁ ⊗ ⋯ ⊗ x_p)`**. -/
theorem bourbakiMap_tprod_eq_sum (F : BilinForm R M) (p : ℕ) (x : Fin p → M) :
    bourbakiMap F (tprod R M p x) =
      tprod R M p x +
        ∑ k ∈ (Finset.Icc 1 (p / 2)).attach,
          ∑ π : Equiv.Perm (Fin p) with IsPairingPerm p k.1 π,
            (Equiv.Perm.sign π : R) •
              (∏ s : Fin k.1, F (x (π ⟨2 * s.1, by
                have hmem := Finset.mem_Icc.mp k.2
                omega⟩)) (x (π ⟨2 * s.1 + 1, by
                have hmem := Finset.mem_Icc.mp k.2
                omega⟩))) •
                omitPairedTprod x k.1 (by
                  have hmem := Finset.mem_Icc.mp k.2
                  omega) π := by
  classical
  let 𝒜 := fun i : ℕ ↦ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ i
  have hsub : (DirectSum.decompose 𝒜 (bourbakiMap F (tprod R M p x))).support ⊆
      Finset.image (fun k ↦ p - 2 * k) (Finset.range (p / 2 + 1)) := by
    intro q hq
    rw [DFinsupp.mem_support_iff] at hq
    have hq_ne : gradedProj q (bourbakiMap F (tprod R M p x)) ≠ 0 := by
      intro hz
      apply hq
      exact Subtype.ext hz
    have hqp : q ≤ p := by
      by_contra hlt
      exact hq_ne (gradedProj_bourbakiMap_tprod_eq_zero_of_lt F (Nat.lt_of_not_le hlt) x)
    have hpar : (p : ZMod 2) = (q : ZMod 2) := by
      by_contra hne
      exact hq_ne (gradedProj_bourbakiMap_tprod_eq_zero_of_parity_ne F hne x)
    obtain ⟨k, hk1, hk2⟩ := exists_two_mul_add_of_le_of_zmod_eq hqp hpar
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), hk2.symm⟩
  have hsum :
      bourbakiMap F (tprod R M p x) =
        ∑ q ∈ Finset.image (fun k ↦ p - 2 * k) (Finset.range (p / 2 + 1)),
          gradedProj q (bourbakiMap F (tprod R M p x)) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 (bourbakiMap F (tprod R M p x))]
    refine Finset.sum_subset hsub fun q _ hq ↦ ?_
    rw [DFinsupp.mem_support_iff, not_not] at hq
    exact congrArg Subtype.val hq
  rw [hsum, Finset.sum_image (by
    intro a ha b hb hab
    rw [Finset.coe_range, Set.mem_Iio] at ha hb
    dsimp only at hab
    omega)]
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _), Nat.mul_zero, Nat.sub_zero,
    gradedProj_bourbakiMap_self_of_mem F (tprod_mem_pow_range_ι p x),
    show Finset.Ico 1 (p / 2).succ = Finset.Icc 1 (p / 2) from
      Finset.ext fun k ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc, Nat.lt_succ_iff],
    ← Finset.sum_attach (Finset.Icc 1 (p / 2))]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_le : 2 * k.1 ≤ p := by
    have := Finset.mem_Icc.mp k.2
    omega
  exact gradedProj_bourbakiMap_tprod_eq_sum F hk_le x

end PairingExpansion

/-! ### 2. Divided-Power Operators `a_k^F` and Exponential (`Definition 1.12`–`Corollary 1.15`) -/

section DividedPowers

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The `k`-th divided-power pair-annihilation operator `a_k^F : Module.End R (TensorAlgebra R M)`
constructed canonically from homogeneous components via
`DirectSum.decompose` as the linear map sending a degree-`p` component `u_p` to
`gradedProj (p - 2 * k) (bourbakiMap F u_p)` when `2 * k ≤ p` and `0` when `p < 2 * k`. -/
def pairAnnihilate (F : BilinForm R M) (k : ℕ) : Module.End R (TensorAlgebra R M) :=
  DirectSum.toModule R ℕ (TensorAlgebra R M)
      (fun p ↦
        if _ : 2 * k ≤ p then
          gradedProj (p - 2 * k) ∘ₗ bourbakiMap F ∘ₗ
            (LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ p).subtype
        else 0) ∘ₗ
    (DirectSum.decomposeLinearEquiv
      (fun p : ℕ ↦ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ p)).toLinearMap

/-- Definitional unfolding of `TensorAlgebra.pairAnnihilate`. -/
theorem pairAnnihilate_def (F : BilinForm R M) (k : ℕ) :
    pairAnnihilate F k =
      DirectSum.toModule R ℕ (TensorAlgebra R M)
          (fun p ↦
            if _ : 2 * k ≤ p then
              gradedProj (p - 2 * k) ∘ₗ bourbakiMap F ∘ₗ
                (LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ p).subtype
            else 0) ∘ₗ
        (DirectSum.decomposeLinearEquiv
          (fun p : ℕ ↦ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ p)).toLinearMap :=
  rfl

/-- Evaluation of `pairAnnihilate F k` on a homogeneous element `u ∈ (TensorAlgebra.ι R).range ^ p`
when `2 * k ≤ p`. -/
theorem pairAnnihilate_of_mem_of_le (F : BilinForm R M) {k p : ℕ} (hk : 2 * k ≤ p)
    {u : TensorAlgebra R M} (hu : u ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ p) :
    pairAnnihilate F k u = gradedProj (p - 2 * k) (bourbakiMap F u) := by
  rw [pairAnnihilate_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hu,
    ← DirectSum.lof_eq_of R, DirectSum.toModule_lof, dite_eq_left hk]
  rfl

/-- Vanishing of `pairAnnihilate F k` on a homogeneous element `u ∈ (TensorAlgebra.ι R).range ^ p`
when `p < 2 * k`. -/
theorem pairAnnihilate_of_mem_of_lt (F : BilinForm R M) {k p : ℕ} (hk : p < 2 * k)
    {u : TensorAlgebra R M} (hu : u ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ p) :
    pairAnnihilate F k u = 0 := by
  rw [pairAnnihilate_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hu,
    ← DirectSum.lof_eq_of R, DirectSum.toModule_lof, dite_eq_right (by omega)]
  rfl

/-- For `2 * k ≤ p`, `pairAnnihilate F k` maps `tprod R M p x` to
`gradedProj (p - 2 * k) (bourbakiMap F (tprod R M p x))`. -/
theorem pairAnnihilate_tprod_of_le (F : BilinForm R M) {k p : ℕ} (hk : 2 * k ≤ p)
    (x : Fin p → M) :
    pairAnnihilate F k (tprod R M p x) =
      gradedProj (p - 2 * k) (bourbakiMap F (tprod R M p x)) :=
  pairAnnihilate_of_mem_of_le F hk (tprod_mem_pow_range_ι p x)

/-- For `p < 2 * k`, `pairAnnihilate F k` annihilates `tprod R M p x`. -/
theorem pairAnnihilate_tprod_of_lt (F : BilinForm R M) {k p : ℕ} (hk : p < 2 * k)
    (x : Fin p → M) :
    pairAnnihilate F k (tprod R M p x) = 0 :=
  pairAnnihilate_of_mem_of_lt F hk (tprod_mem_pow_range_ι p x)

/-- `pairAnnihilate F 0` is the identity endomorphism. -/
@[simp]
theorem pairAnnihilate_zero (F : BilinForm R M) :
    pairAnnihilate F 0 = LinearMap.id := by
  refine linearMap_ext_tprod' fun p x ↦ ?_
  rw [pairAnnihilate_tprod_of_le F (Nat.zero_le p), Nat.mul_zero, Nat.sub_zero,
    gradedProj_bourbakiMap_self_of_mem F (tprod_mem_pow_range_ι p x), LinearMap.id_apply]

/-- `pairAnnihilate F k` lowers homogeneous degree by `2 * k` (vanishing when `p < 2 * k`). -/
theorem pairAnnihilate_mem_pow_range_ι (F : BilinForm R M) (k p : ℕ)
    {u : TensorAlgebra R M}
    (hu : u ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ p) :
    pairAnnihilate F k u ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ (p - 2 * k) := by
  by_cases hk : 2 * k ≤ p
  · rw [pairAnnihilate_of_mem_of_le F hk hu]
    exact gradedProj_mem (p - 2 * k) (bourbakiMap F u)
  · rw [pairAnnihilate_of_mem_of_lt F (Nat.lt_of_not_le hk) hu]
    exact zero_mem _

/-- Recursive behavior of `pairAnnihilate F (k + 1)` on `1`. -/
@[simp]
theorem pairAnnihilate_succ_one (F : BilinForm R M) (k : ℕ) :
    pairAnnihilate F (k + 1) 1 = 0 :=
  pairAnnihilate_of_mem_of_lt F (k := k + 1) (p := 0) (by omega)
    (by rw [pow_zero]; exact Submodule.one_le.mp le_rfl)

/-- Recursive behavior of `pairAnnihilate F (k + 1)` on `ι R x * u`. -/
theorem pairAnnihilate_succ_ι_mul (F : BilinForm R M) (k : ℕ) (x : M)
    (u : TensorAlgebra R M) :
    pairAnnihilate F (k + 1) (ι R x * u) =
      ι R x * pairAnnihilate F (k + 1) u + contractBilin F x (pairAnnihilate F k u) := by
  have hext :
      pairAnnihilate F (k + 1) ∘ₗ lmulGen x =
        lmulGen x ∘ₗ pairAnnihilate F (k + 1) +
          contractBilin F x ∘ₗ pairAnnihilate F k := by
    refine linearMap_ext_tprod' fun p m ↦ ?_
    simp only [LinearMap.comp_apply, lmulGen_apply, LinearMap.add_apply]
    have hmul :
        ι R x * tprod R M p m ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ (p + 1) :=
      lmulGen_mem_pow_range_ι x (tprod_mem_pow_range_ι p m)
    by_cases h1 : 2 * (k + 1) ≤ p + 1
    · rw [pairAnnihilate_of_mem_of_le F h1 hmul, bourbakiMap_ι_mul, map_add,
        contractBilin_eq_contractLeft, gradedProj_contractLeft,
        show p + 1 - 2 * (k + 1) + 1 = p - 2 * k by omega,
        ← pairAnnihilate_tprod_of_le F (by omega) m]
      by_cases h2 : 2 * (k + 1) ≤ p
      · rw [pairAnnihilate_tprod_of_le F h2 m,
          show p + 1 - 2 * (k + 1) = (p - 2 * (k + 1)) + 1 by omega, gradedProj_ι_mul_succ,
          add_comm]
      · have hp_eq : p = 2 * k + 1 := by omega
        subst hp_eq
        rw [pairAnnihilate_tprod_of_lt F (k := k + 1) (p := 2 * k + 1) (by omega) m, mul_zero,
          show 2 * k + 1 + 1 - 2 * (k + 1) = 0 by omega, gradedProj_ι_mul_zero, add_zero,
          zero_add]
    · rw [pairAnnihilate_of_mem_of_lt F (Nat.lt_of_not_le h1) hmul,
        pairAnnihilate_tprod_of_lt F (by omega) m, mul_zero, zero_add]
      by_cases h2 : 2 * k ≤ p
      · have hp2 : p = 2 * k := by omega
        subst hp2
        rw [pairAnnihilate_tprod_of_le F (le_refl _) m, Nat.sub_self,
          contractBilin_eq_contractLeft, contractLeft_pow_range_ι_zero _ (gradedProj_mem 0 _)]
      · rw [pairAnnihilate_tprod_of_lt F (Nat.lt_of_not_le h2) m, map_zero]
  exact LinearMap.congr_fun hext u

/-- Commutation of `pairAnnihilate F k` with left contraction `contractLeft f`. -/
theorem pairAnnihilate_comp_contractLeft (F : BilinForm R M) (k : ℕ) (f : Module.Dual R M) :
    pairAnnihilate F k ∘ₗ contractLeft f = contractLeft f ∘ₗ pairAnnihilate F k := by
  refine linearMap_ext_tprod' fun p m ↦ ?_
  simp only [LinearMap.comp_apply]
  have hm := tprod_mem_pow_range_ι (R := R) p m
  cases p with
  | zero =>
    rw [contractLeft_pow_range_ι_zero f hm, map_zero]
    have h0 := pairAnnihilate_mem_pow_range_ι F k 0 hm
    rw [Nat.zero_sub] at h0
    exact (contractLeft_pow_range_ι_zero f h0).symm
  | succ q =>
    have hcf := contractLeft_mem_pow_range_ι_succ f hm
    by_cases hq : 2 * k ≤ q
    · rw [pairAnnihilate_of_mem_of_le F hq hcf, pairAnnihilate_of_mem_of_le F (by omega) hm,
        bourbakiMap_contractLeft, gradedProj_contractLeft,
        show q + 1 - 2 * k = (q - 2 * k) + 1 by omega]
    · rw [pairAnnihilate_of_mem_of_lt F (Nat.lt_of_not_le hq) hcf]
      by_cases hq1 : 2 * k ≤ q + 1
      · have hdeg : q + 1 - 2 * k = 0 := by omega
        have hmem := pairAnnihilate_mem_pow_range_ι F k (q + 1) hm
        rw [hdeg] at hmem
        exact (contractLeft_pow_range_ι_zero f hmem).symm
      · rw [pairAnnihilate_of_mem_of_lt F (Nat.lt_of_not_le hq1) hm, map_zero]

/-- Commutation of `pairAnnihilate F k` with bilinear contraction `contractBilin G y`. -/
theorem pairAnnihilate_comp_contractBilin (F G : BilinForm R M) (k : ℕ) (y : M) :
    pairAnnihilate F k ∘ₗ contractBilin G y = contractBilin G y ∘ₗ pairAnnihilate F k :=
  pairAnnihilate_comp_contractLeft F k (G y)

/-- Finite-support sum representation `λ_F u = ∑ᶠ k, a_k^F u` (**Equation (lsum)**). -/
theorem bourbakiMap_eq_finsum_pairAnnihilate (F : BilinForm R M)
    (u : TensorAlgebra R M) :
    bourbakiMap F u = ∑ᶠ k : ℕ, pairAnnihilate F k u := by
  classical
  let 𝒜 := fun i : ℕ ↦ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ i
  let N : ℕ := (DirectSum.decompose 𝒜 u).support.sup id / 2 + 1
  have hsupp : Function.support (fun k : ℕ ↦ pairAnnihilate F k u) ⊆ Finset.range N := by
    intro k hk
    rw [Function.mem_support] at hk
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hge
    apply hk
    rw [← DirectSum.sum_support_decompose 𝒜 u, map_sum]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_le : p ≤ (DirectSum.decompose 𝒜 u).support.sup id := Finset.le_sup (f := id) hp
    exact pairAnnihilate_of_mem_of_lt F (by dsimp [N] at hge; omega) (DirectSum.decompose 𝒜 u p).2
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 u]
  conv_rhs =>
    arg 2; ext k
    rw [← DirectSum.sum_support_decompose 𝒜 u, map_sum]
  rw [map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_le : p ≤ (DirectSum.decompose 𝒜 u).support.sup id := Finset.le_sup (f := id) hp
  set w : TensorAlgebra R M := (DirectSum.decompose 𝒜 u p : TensorAlgebra R M)
  have hw : w ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ p :=
    (DirectSum.decompose 𝒜 u p).2
  have hsplit :
      (∑ k ∈ Finset.range N, pairAnnihilate F k w) =
        ∑ k ∈ Finset.range (p / 2 + 1), gradedProj (p - 2 * k) (bourbakiMap F w) := by
    rw [← Finset.sum_subset (Finset.range_mono (by dsimp [N]; omega : p / 2 + 1 ≤ N))
        (fun k _ hk ↦ by
          rw [Finset.mem_range] at hk
          exact pairAnnihilate_of_mem_of_lt F (by omega) hw)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    exact pairAnnihilate_of_mem_of_le F (by omega) hw
  rw [hsplit]
  have hsub : (DirectSum.decompose 𝒜 (bourbakiMap F w)).support ⊆
      Finset.image (fun k ↦ p - 2 * k) (Finset.range (p / 2 + 1)) := by
    intro q hq
    rw [DFinsupp.mem_support_iff] at hq
    have hq_ne : gradedProj q (bourbakiMap F w) ≠ 0 := fun hz ↦ hq (Subtype.ext hz)
    have hqp : q ≤ p := by
      by_contra hlt
      exact hq_ne (gradedProj_bourbakiMap_eq_zero_of_lt F (Nat.lt_of_not_le hlt) hw)
    have hpar : (p : ZMod 2) = (q : ZMod 2) := by
      by_contra hne
      exact hq_ne (gradedProj_bourbakiMap_eq_zero_of_parity_ne F hne hw)
    obtain ⟨k, hk1, hk2⟩ := exists_two_mul_add_of_le_of_zmod_eq hqp hpar
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), hk2.symm⟩
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 (bourbakiMap F w)]
  rw [Finset.sum_subset hsub (fun q _ hq ↦ by
      rw [DFinsupp.mem_support_iff, not_not] at hq
      exact congrArg Subtype.val hq),
    Finset.sum_image (by
      intro a ha b hb hab
      rw [Finset.coe_range, Set.mem_Iio] at ha hb
      dsimp only at hab
      omega)]
  rfl

/-- Mutual commutativity `a_k^F ∘ a_l^G = a_l^G ∘ a_k^F` for arbitrary bilinear forms `F`
and `G`. -/
theorem pairAnnihilate_comm (F G : BilinForm R M) (k l : ℕ) :
    pairAnnihilate F k ∘ₗ pairAnnihilate G l = pairAnnihilate G l ∘ₗ pairAnnihilate F k := by
  suffices h : ∀ (n : ℕ) (k l : ℕ), k + l = n →
      pairAnnihilate F k ∘ₗ pairAnnihilate G l = pairAnnihilate G l ∘ₗ pairAnnihilate F k from
    h (k + l) k l rfl
  intro n
  induction n with
  | zero =>
    intro k l hkl
    have hk : k = 0 := by omega
    have hl : l = 0 := by omega
    subst hk; subst hl; simp
  | succ n ih =>
    intro k l hkl
    cases k with
    | zero => simp
    | succ k' =>
      cases l with
      | zero => simp
      | succ l' =>
        refine linearMap_ext_one_ι_mul' (by simp) fun x u ihu ↦ ?_
        simp only [LinearMap.comp_apply] at ihu ⊢
        have hcommF := LinearMap.congr_fun (pairAnnihilate_comp_contractBilin F G (k' + 1) x)
        have hcommG := LinearMap.congr_fun (pairAnnihilate_comp_contractBilin G F (l' + 1) x)
        have ih1 := LinearMap.congr_fun (ih k' (l' + 1) (by omega)) u
        have ih2 := LinearMap.congr_fun (ih (k' + 1) l' (by omega)) u
        simp only [LinearMap.comp_apply] at ih1 ih2 hcommF hcommG
        rw [pairAnnihilate_succ_ι_mul G l' x u, map_add, pairAnnihilate_succ_ι_mul F k' x,
          hcommF, ihu, ih1, ih2, ← hcommG,
          show pairAnnihilate G (l' + 1) (pairAnnihilate F (k' + 1) (ι R x * u)) =
            pairAnnihilate G (l' + 1) (ι R x * pairAnnihilate F (k' + 1) u +
              contractBilin F x (pairAnnihilate F k' u)) by
            rw [pairAnnihilate_succ_ι_mul F k' x u],
          map_add, pairAnnihilate_succ_ι_mul G l' x]
        abel

/-- Binomial composition law `a_k^F ∘ a_l^F = (k + l).choose k • a_{k + l}^F`. -/
theorem pairAnnihilate_comp_pairAnnihilate (F : BilinForm R M) (k l : ℕ) :
    pairAnnihilate F k ∘ₗ pairAnnihilate F l = (k + l).choose k • pairAnnihilate F (k + l) := by
  suffices h : ∀ (n : ℕ) (k l : ℕ), k + l = n →
      pairAnnihilate F k ∘ₗ pairAnnihilate F l = (k + l).choose k • pairAnnihilate F (k + l) from
    h (k + l) k l rfl
  intro n
  induction n with
  | zero =>
    intro k l hkl
    have hk : k = 0 := by omega
    have hl : l = 0 := by omega
    subst hk; subst hl; simp
  | succ n ih =>
    intro k l hkl
    cases k with
    | zero => simp
    | succ k' =>
      cases l with
      | zero => simp
      | succ l' =>
        refine linearMap_ext_one_ι_mul' (by
            simp only [LinearMap.comp_apply, LinearMap.smul_apply]
            rw [pairAnnihilate_succ_one, map_zero,
              show k' + 1 + (l' + 1) = (k' + l' + 1) + 1 by omega,
              pairAnnihilate_succ_one, smul_zero])
          fun x u ihu ↦ ?_
        simp only [LinearMap.comp_apply, LinearMap.smul_apply] at ihu ⊢
        have hcomm := LinearMap.congr_fun (pairAnnihilate_comp_contractBilin F F (k' + 1) x)
        have ih1 := LinearMap.congr_fun (ih k' (l' + 1) (by omega)) u
        have ih2 := LinearMap.congr_fun (ih (k' + 1) l' (by omega)) u
        simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomm ih1 ih2
        rw [pairAnnihilate_succ_ι_mul F l' x u, map_add, pairAnnihilate_succ_ι_mul F k' x,
          hcomm, ihu, ih1, ih2, map_nsmul, map_nsmul,
          show k' + (l' + 1) = k' + l' + 1 by omega,
          show k' + 1 + l' = k' + l' + 1 by omega,
          add_assoc, ← add_smul,
          show (k' + l' + 1).choose k' + (k' + l' + 1).choose (k' + 1) =
            (k' + 1 + (l' + 1)).choose (k' + 1) by
            rw [show k' + 1 + (l' + 1) = (k' + l' + 1) + 1 by omega,
              Nat.choose_succ_succ (k' + l' + 1) k', add_comm],
          show k' + 1 + (l' + 1) = (k' + l' + 1) + 1 by omega,
          pairAnnihilate_succ_ι_mul F (k' + l' + 1) x u, smul_add,
          ← Nat.cast_smul_eq_nsmul R, ← Nat.cast_smul_eq_nsmul R, mul_smul_comm]
        simp only [Nat.cast_smul_eq_nsmul]

/-- Factorial power law `(a_1^F)^n = n! • a_n^F`. -/
theorem pairAnnihilate_one_pow (F : BilinForm R M) (n : ℕ) :
    (pairAnnihilate F 1) ^ n = n.factorial • pairAnnihilate F n := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.factorial_zero, one_smul, pairAnnihilate_zero]
    rfl
  | succ n ih =>
    rw [pow_succ, Module.End.mul_eq_comp, ih, LinearMap.smul_comp,
      pairAnnihilate_comp_pairAnnihilate, smul_smul, Nat.choose_succ_self_right,
      Nat.factorial_succ, mul_comm (n + 1) n.factorial]

/-- Local nilpotence of `a_1^F`: every element of `TensorAlgebra R M` is annihilated by a
sufficiently high power of `pairAnnihilate F 1`. -/
theorem exists_pow_pairAnnihilate_one_apply_eq_zero (F : BilinForm R M)
    (u : TensorAlgebra R M) :
    ∃ n : ℕ, ((pairAnnihilate F 1) ^ n) u = 0 := by
  have hmem : ∀ (p : ℕ) {w : TensorAlgebra R M},
      w ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ p →
        ((pairAnnihilate F 1) ^ (p + 1)) w = 0 := by
    intro p w hw
    rw [pairAnnihilate_one_pow, LinearMap.smul_apply,
      pairAnnihilate_of_mem_of_lt F (by omega) hw, smul_zero]
  have hfin : ∀ y : ⨁ p : ℕ, ↥(LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ p),
      ∃ n : ℕ, ((pairAnnihilate F 1) ^ n)
        ((DirectSum.decomposeLinearEquiv
          (fun p : ℕ ↦ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ p)).symm y) = 0 := by
    intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, by simp⟩
    | of p w =>
      refine ⟨p + 1, ?_⟩
      rw [DirectSum.decomposeLinearEquiv_symm_apply, DirectSum.decompose_symm_of]
      exact hmem p w.2
    | add x y ihx ihy =>
      obtain ⟨nx, hnx⟩ := ihx
      obtain ⟨ny, hny⟩ := ihy
      refine ⟨max nx ny, ?_⟩
      rw [map_add, map_add, Module.End.pow_map_zero_of_le (le_max_left _ _) hnx,
        Module.End.pow_map_zero_of_le (le_max_right _ _) hny, add_zero]
  obtain ⟨n, hn⟩ := hfin (DirectSum.decompose
    (fun p : ℕ ↦ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ p) u)
  rw [DirectSum.decomposeLinearEquiv_symm_apply, Equiv.symm_apply_apply] at hn
  exact ⟨n, hn⟩

/-- **Characteristic-zero exponential formula**: over a field `K` of characteristic `0`,
`λ_F(u) = ∑ᶠ n, (n!)⁻¹ • (a_1^F)^n(u)`. -/
theorem bourbakiMap_eq_finsum_inv_factorial_smul_pow {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (F : BilinForm K V) (u : TensorAlgebra K V) :
    bourbakiMap F u = ∑ᶠ n : ℕ, ((n.factorial : K)⁻¹) • ((pairAnnihilate F 1) ^ n) u := by
  rw [bourbakiMap_eq_finsum_pairAnnihilate]
  refine finsum_congr fun n ↦ ?_
  rw [pairAnnihilate_one_pow, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul K, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]

/-- **Exponential equivalence identity**: over a field `K` of characteristic `0`,
`Module.End.locallyNilpotentExp (pairAnnihilate F 1) _ = bourbakiEquiv F`. -/
theorem locallyNilpotentExp_pairAnnihilate_one_eq_bourbakiEquiv {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (F : BilinForm K V) :
    let _ : Module ℚ (TensorAlgebra K V) := Module.compHom _ (algebraMap ℚ K)
    Module.End.locallyNilpotentExp (pairAnnihilate F 1)
      (exists_pow_pairAnnihilate_one_apply_eq_zero F) = bourbakiEquiv F := by
  let _ : Module ℚ (TensorAlgebra K V) := Module.compHom _ (algebraMap ℚ K)
  ext u
  obtain ⟨N, hN⟩ := exists_pow_pairAnnihilate_one_apply_eq_zero F u
  rw [Module.End.locallyNilpotentExp_apply_eq_sum _ _ hN, bourbakiEquiv_apply,
    bourbakiMap_eq_finsum_inv_factorial_smul_pow]
  have hsupp :
      Function.support (fun n : ℕ ↦ ((n.factorial : K)⁻¹) • ((pairAnnihilate F 1) ^ n) u) ⊆
        Finset.range N := by
    intro n hn
    rw [Function.mem_support] at hn
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hge
    apply hn
    rw [Module.End.pow_map_zero_of_le (Nat.le_of_not_lt hge) hN, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change (algebraMap ℚ K (n.factorial : ℚ)⁻¹) • ((pairAnnihilate F 1) ^ n) u = _
  rw [map_inv₀, map_natCast]

end DividedPowers

/-! ### 3. Alternating Bilinear Forms and Pfaffians (`Corollary 1.17`) -/

end TensorAlgebra

namespace LinearMap.BilinForm

open _root_.LinearMap.BilinForm

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- For an alternating bilinear form `F : BilinForm R M` and any indexed family `x : I → M`, the
Gram matrix `Matrix.of fun i j ↦ F (x i) (x j)` is alternating (`Matrix.IsAlternating`). -/
theorem isAlternating_gramMatrix {I : Type*} {F : BilinForm R M} (hF : F.IsAlt) (x : I → M) :
    (Matrix.of fun i j ↦ F (x i) (x j)).IsAlternating :=
  Matrix.isAlternating_iff.mpr
    ⟨by ext i j; simp [IsAlt.eq_neg hF (x j) (x i)], fun i ↦ by simp [hF.self_eq_zero (x i)]⟩

end LinearMap.BilinForm

namespace TensorAlgebra

open _root_.TensorAlgebra

section Pfaffian

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

section
open PaperLib

/-- For an even index set `Fin (2 * n)`, top-degree pairing permutations `IsPairingPerm (2 * n) n`
coincide with Pfaffian matching permutations `Matrix.IsPfaffianPerm`. -/
theorem isPairingPerm_two_mul_iff_isPfaffianPerm (n : ℕ) (π : Equiv.Perm (Fin (2 * n))) :
    IsPairingPerm (2 * n) n π ↔ Matrix.IsPfaffianPerm π := by
  rw [isPairingPerm_iff, Matrix.isPfaffianPerm_iff]
  refine ⟨fun ⟨_, h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨le_refl (2 * n), h1, h2, fun r₁ ↦ ?_⟩⟩
  rw [Nat.sub_self] at r₁
  exact Fin.elim0 r₁

end

private theorem algebraMapInv_of_mem_pow_range_ι_succ {q : ℕ} {w : TensorAlgebra R M}
    (hw : w ∈ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ (q + 1)) :
    algebraMapInv w = 0 := by
  rw [pow_succ'] at hw
  refine Submodule.mul_induction_on hw ?_ (fun a b ha hb ↦ by rw [map_add, ha, hb, add_zero])
  rintro m ⟨x, rfl⟩ v _
  rw [map_mul]
  have h0 : algebraMapInv (ι R x) = 0 := by simp [algebraMapInv]
  rw [h0, zero_mul]

private theorem algebraMap_algebraMapInv_eq_gradedProj_zero (u : TensorAlgebra R M) :
    algebraMap R (TensorAlgebra R M) (algebraMapInv u) = gradedProj 0 u := by
  classical
  let 𝒜 := fun i : ℕ ↦ LinearMap.range (ι R : M →ₗ[R] TensorAlgebra R M) ^ i
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 u]
  rw [map_sum, map_sum]
  have hsum :
      (∑ q ∈ (DirectSum.decompose 𝒜 u).support,
          algebraMap R (TensorAlgebra R M)
            (algebraMapInv ((DirectSum.decompose 𝒜 u q : TensorAlgebra R M)))) =
        algebraMap R (TensorAlgebra R M) (algebraMapInv (gradedProj 0 u)) := by
    by_cases h0 : (0 : ℕ) ∈ (DirectSum.decompose 𝒜 u).support
    · refine Finset.sum_eq_single 0 ?_ ?_
      · intro q _ hq0
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
        rw [algebraMapInv_of_mem_pow_range_ι_succ (DirectSum.decompose 𝒜 u (k + 1)).2, map_zero]
      · intro hc; exact (hc h0).elim
    · rw [DFinsupp.mem_support_iff, not_not] at h0
      have hz : gradedProj 0 u = 0 := congrArg Subtype.val h0
      rw [hz, map_zero, map_zero]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases hq0 : q = 0
      · subst hq0; rw [show (DirectSum.decompose 𝒜 u 0 : TensorAlgebra R M) = 0 from hz,
          map_zero, map_zero]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
        rw [algebraMapInv_of_mem_pow_range_ι_succ (DirectSum.decompose 𝒜 u (k + 1)).2, map_zero]
  rw [hsum]
  have hmem0 := gradedProj_mem (R := R) (M := M) 0 u
  rw [pow_zero] at hmem0
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp hmem0
  rw [← hr]
  simp [algebraMapInv]

/-- For an alternating bilinear form `F` and vectors `x : Fin (2 * n) → M`, the scalar part
`ω = algebraMapInv (λ_F (x₁ ⊗ ⋯ ⊗ x_{2n}))` equals `algebraMapInv (a_n^F (x₁ ⊗ ⋯ ⊗ x_{2n}))`,
equals the Pfaffian of the Gram matrix `(F (x_i, x_j))`, and satisfies
`det (F (x_i, x_j)) = ω ^ 2`. -/
theorem pfaffian_gramMatrix_and_det_eq_sq {n : ℕ} {F : BilinForm R M} (hF : F.IsAlt)
    (x : Fin (2 * n) → M) :
    let ω := algebraMapInv (bourbakiMap F (tprod R M (2 * n) x))
    ω = algebraMapInv (pairAnnihilate F n (tprod R M (2 * n) x)) ∧
      gradedProj 0 (bourbakiMap F (tprod R M (2 * n) x)) = algebraMap R (TensorAlgebra R M) ω ∧
      ω = (LinearMap.BilinForm.isAlternating_gramMatrix hF x).pfaffian ∧
      (Matrix.of fun i j ↦ F (x i) (x j)).det = ω ^ 2 := by
  intro ω
  have h0 : gradedProj 0 (bourbakiMap F (tprod R M (2 * n) x)) =
      algebraMap R (TensorAlgebra R M) ω :=
    (algebraMap_algebraMapInv_eq_gradedProj_zero _).symm
  have hpair : pairAnnihilate F n (tprod R M (2 * n) x) =
      gradedProj 0 (bourbakiMap F (tprod R M (2 * n) x)) := by
    rw [pairAnnihilate_tprod_of_le F (le_refl (2 * n)), Nat.sub_self]
  have hω1 : ω = algebraMapInv (pairAnnihilate F n (tprod R M (2 * n) x)) := by
    rw [hpair, h0]
    simp [ω, algebraMapInv]
  have hωpf : ω = (LinearMap.BilinForm.isAlternating_gramMatrix hF x).pfaffian := by
    have hsum := gradedProj_bourbakiMap_tprod_eq_sum F (le_refl (2 * n)) x
    rw [Nat.sub_self, h0] at hsum
    have hinv := congrArg (algebraMapInv (R := R) (M := M)) hsum
    have halg : ∀ r : R, algebraMapInv (algebraMap R (TensorAlgebra R M) r) = r := fun r ↦ by
      simp [algebraMapInv]
    rw [halg, map_sum] at hinv
    rw [hinv, PaperLib.Matrix.IsAlternating.pfaffian_eq_sum_isPfaffianPerm]
    refine Finset.sum_bij (fun π _ ↦ π) ?_ (fun _ _ _ _ h ↦ h) ?_ fun π _ ↦ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      exact (isPairingPerm_two_mul_iff_isPfaffianPerm n π).mp hπ
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      exact ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ π,
        (isPairingPerm_two_mul_iff_isPfaffianPerm n π).mpr hπ⟩, rfl⟩
    · have homit1 : omitPairedTprod (R := R) x n (le_refl (2 * n)) π = 1 := by
        rw [omitPairedTprod_def]
        have hcast : ∀ {m : ℕ} (hm : m = 0) (y : Fin m → M),
            tprod R M m y = 1 := by
          intro m hm y
          subst hm
          simp [tprod_apply]
        exact hcast (Nat.sub_self (2 * n)) _
      rw [homit1, smul_smul, ← Algebra.algebraMap_eq_smul_one, halg]
      simp [Matrix.of_apply]
  refine ⟨hω1, h0, hωpf, ?_⟩
  rw [hωpf, (LinearMap.BilinForm.isAlternating_gramMatrix hF x).pfaffian_sq_eq_det]

end Pfaffian

end TensorAlgebra

end Papers.arxiv_2103_09767
