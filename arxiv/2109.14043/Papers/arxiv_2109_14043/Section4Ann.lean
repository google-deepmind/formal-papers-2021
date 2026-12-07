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

public import PaperLib.Algebra.Group.Subgroup.RatLocalizedSubgroup
public import PaperLib.RingTheory.OreLocalization.NonsingularModule.Annihilator
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Papers.arxiv_2109_14043.Defs

import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Section 4 Annihilator-Chain Results for `arxiv-2109.14043`

This module formalizes the annihilator-chain results in Section 4 of John A. Beachy and Mauricio
Medina-Bárcenas, *"The nilpotency of the prime radical of a Goldie module"* (`arXiv:2109.14043v2`),
under standard Lean axioms:

1. **Proposition 4.1 (`maccsacc`)**: If a module `M` satisfies ACC on annihilators, then
   `End_R(M)` satisfies ACC on right annihilators (`HasAnnihilatorACC.hasRightAnnihilatorACC_end`).
2. **Example 4.2**: The Prüfer `p`-group `Rat.PruferGroup p` has endomorphism ring isomorphic to
   the `p`-adic integers `ℤ_[p]` (`pruferEndRingEquivPadicInt`), hence commutative Noetherian with
   ACC on right annihilators, while every submodule is the kernel of an endomorphism and
   `Rat.PruferGroup p` fails ACC on annihilators (`not_hasAnnihilatorACC_pruferGroup`).
3. **Remark 4.6 & Annihilator API**: Full invariance, product vanishing, universal properties, and
   antitonicity for `leftAnnSubmodule` and `rightAnnSubmodule`.
4. **Lemma 4.7 (repaired, `rannintersection`)**: For an `M^(Λ)`-projective module `M`,
   `⨅ i, rightAnnSubmodule (N i) = rightAnnSubmodule (⨆ i, N i)`.
5. **Lemma 4.8 (repaired, `dccannr`)**: Galois double-annihilator identities and DCC on right
   annihilator submodules when `M` is `M^(Λ)`-projective with ACC on annihilators.
6. **Lemma 4.9 (`dccl`)**: Unconditional Galois closure identities between `endSetLeftAnn` and
   kernel intersections, and equivalence of `HasAnnihilatorACC R M` with DCC on
   `{endSetLeftAnn R X | X ⊆ M}`.
7. **Proposition 4.10 (`factorrightacc`)**: Permanence of ACC on annihilators under passing to the
   quotient `M ⧸ rightAnnSubmodule N` for `M^(Λ)`-projective `M`.
8. **Section 4 Remark & Corollary 4.11 (`dccrn`)**: Full invariance of `relLeftAnn` and
   `relRightAnn`, unconditional ACC on `{relLeftAnn N K | K ≤ N}`, and DCC on
   `{relRightAnn N K | K ≤ N}` for `M^(Λ)`-projective `M`.
-/

public section

namespace Papers.arxiv_2109_14043

universe u v w

/-! ### Proposition 4.1: ACC on Annihilators Transfers to Right Annihilators in `End_R(M)` -/

section Proposition41

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

private lemma endSetLeftAnn_biInf_ker_leftAnnihilator (X : Set (Module.End R M)) :
    endSetLeftAnn R (⨅ f ∈ (Ring.leftAnnihilator X : Set (Module.End R M)),
      LinearMap.ker f : Submodule R M) = Ring.leftAnnihilator X := by
  ext g
  simp only [mem_endSetLeftAnn_iff, SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker,
    Ring.mem_leftAnnihilator]
  refine ⟨fun hg h hh ↦ ?_, fun hg m hm ↦ hm g hg⟩
  ext m
  have hhm : ∀ f : Module.End R M, (∀ x ∈ X, f * x = 0) → f (h m) = 0 := by
    intro f hf
    have hfh : f * h = 0 := hf h hh
    simpa [mul_apply_eq_comp] using LinearMap.congr_fun hfh m
  simpa [mul_apply_eq_comp] using hg (h m) hhm

/-- **Proposition 4.1 (`maccsacc`)**: If a left `R`-module `M` satisfies ACC on annihilator
submodules, then its endomorphism ring `Module.End R M` satisfies ACC on right annihilator
ideals. -/
theorem HasAnnihilatorACC.hasRightAnnihilatorACC_end (hM : HasAnnihilatorACC R M) :
    HasRightAnnihilatorACC (Module.End R M) := by
  rw [hasRightAnnihilatorACC_iff_wellFoundedLT_left]
  let φ : {I : Submodule (Module.End R M) (Module.End R M) //
        IsLeftAnnihilatorIdeal (Module.End R M) I} →
      {A : Submodule R M // IsAnnihilatorSubmodule A} :=
    fun I ↦ ⟨⨅ f ∈ (I.1 : Set (Module.End R M)), LinearMap.ker f,
      (isAnnihilatorSubmodule_iff _).mpr ⟨(I.1 : Set (Module.End R M)), rfl⟩⟩
  have hanti : StrictAnti φ := by
    intro I₁ I₂ hlt
    have hle : φ I₂ ≤ φ I₁ := by
      change (⨅ f ∈ (I₂.1 : Set (Module.End R M)), LinearMap.ker f) ≤
        ⨅ f ∈ (I₁.1 : Set (Module.End R M)), LinearMap.ker f
      exact biInf_mono fun f hf ↦ hlt.le hf
    refine lt_of_le_of_ne hle fun heq ↦ hlt.ne ?_
    obtain ⟨X₁, hX₁⟩ := isLeftAnnihilatorIdeal_iff.mp I₁.2
    obtain ⟨X₂, hX₂⟩ := isLeftAnnihilatorIdeal_iff.mp I₂.2
    apply Subtype.ext
    have h1 : endSetLeftAnn R (φ I₁).1 = I₁.1 := by
      change endSetLeftAnn R (⨅ f ∈ (I₁.1 : Set (Module.End R M)),
        LinearMap.ker f : Submodule R M) = I₁.1
      rw [hX₁]
      exact endSetLeftAnn_biInf_ker_leftAnnihilator X₁
    have h2 : endSetLeftAnn R (φ I₂).1 = I₂.1 := by
      change endSetLeftAnn R (⨅ f ∈ (I₂.1 : Set (Module.End R M)),
        LinearMap.ker f : Submodule R M) = I₂.1
      rw [hX₂]
      exact endSetLeftAnn_biInf_ker_leftAnnihilator X₂
    rw [← h1, ← h2, heq]
  exact Subrelation.wf (fun hlt ↦ hanti hlt) (InvImage.wf φ (hasAnnihilatorACC_iff.mp hM))

end Proposition41

/-! ### Example 4.2: The Prüfer `p`-Group and its `p`-Adic Endomorphism Ring -/

section Example42

private noncomputable def pruferGen {p : ℕ} (hp : p.Prime) (k : ℕ) : Rat.PruferGroup p :=
  Rat.pruferQuotientMk p
    ⟨((p : ℚ) ^ k)⁻¹, Rat.inv_natCast_pow_mem_addSubgroupInvPrime hp k⟩

private lemma pruferGen_zero {p : ℕ} (hp : p.Prime) : pruferGen hp 0 = 0 := by
  rw [pruferGen, Rat.pruferQuotientMk_eq_zero_iff, Rat.mem_intSubgroupInInvPrimes,
    AddSubgroup.mem_zmultiples_iff]
  exact ⟨1, by simp⟩

private lemma p_nsmul_pruferGen_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    p • pruferGen hp (k + 1) = pruferGen hp k := by
  rw [pruferGen, pruferGen, ← map_nsmul]
  congr 1
  ext
  rw [AddSubmonoidClass.coe_nsmul, Subtype.coe_mk, Subtype.coe_mk, nsmul_eq_mul, pow_succ',
    mul_inv, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero), one_mul]

private lemma pow_nsmul_pruferGen_add {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∀ d : ℕ, (p ^ d) • pruferGen hp (k + d) = pruferGen hp k
  | 0 => by simp
  | d + 1 => by
      rw [pow_succ', mul_nsmul, ← add_assoc, p_nsmul_pruferGen_succ hp (k + d),
        pow_nsmul_pruferGen_add hp k d]

private lemma pow_nsmul_pruferGen {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ k) • pruferGen hp k = 0 := by
  simpa [pruferGen_zero hp] using pow_nsmul_pruferGen_add hp 0 k

private lemma zsmul_pruferGen_eq_mk {p : ℕ} (hp : p.Prime) (a : ℤ) (k : ℕ)
    (hmem : (a : ℚ) / (p : ℚ) ^ k ∈ Rat.addSubgroupInvPrime p) :
    a • pruferGen hp k = Rat.pruferQuotientMk p ⟨(a : ℚ) / (p : ℚ) ^ k, hmem⟩ := by
  rw [pruferGen, ← map_zsmul]
  refine congrArg (Rat.pruferQuotientMk p) (Subtype.ext ?_)
  simp [div_eq_mul_inv]

private lemma zsmul_pruferGen_eq_zero_iff {p : ℕ} (hp : p.Prime) (a : ℤ) (k : ℕ) :
    a • pruferGen hp k = 0 ↔ ((p : ℤ) ^ k) ∣ a := by
  have hpq : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hmem : (a : ℚ) / (p : ℚ) ^ k ∈ Rat.addSubgroupInvPrime p :=
    (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow hp).mpr ⟨a, k, rfl⟩
  rw [zsmul_pruferGen_eq_mk hp a k hmem, Rat.pruferQuotientMk_eq_zero_iff,
    Rat.mem_intSubgroupInInvPrimes, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, hn⟩
    rw [zsmul_one, Subtype.coe_mk] at hn
    have hq : (n : ℚ) * (p : ℚ) ^ k = (a : ℚ) := by rw [hn, div_mul_cancel₀ _ hpq]
    have hint : n * (p : ℤ) ^ k = a := by exact_mod_cast hq
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [zsmul_one, Subtype.coe_mk, eq_div_iff hpq]
    have hint : n * (p : ℤ) ^ k = a := by linarith
    exact_mod_cast hint

private lemma pruferGen_one_ne_zero {p : ℕ} (hp : p.Prime) :
    pruferGen hp 1 ≠ 0 := by
  intro h
  have h1 : (1 : ℤ) • pruferGen hp 1 = 0 := by simpa using h
  have hdvd : ((p : ℤ) ^ 1) ∣ (1 : ℤ) := (zsmul_pruferGen_eq_zero_iff hp 1 1).mp h1
  rw [pow_one] at hdvd
  have hp1 : p ∣ 1 := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hdvd
  exact hp.ne_one (Nat.dvd_one.mp hp1)

private lemma exists_zsmul_pruferGen {p : ℕ} (hp : p.Prime) (x : Rat.PruferGroup p) :
    ∃ (a : ℤ) (k : ℕ), x = a • pruferGen hp k := by
  obtain ⟨q, rfl⟩ := Rat.pruferQuotientMk_surjective p x
  obtain ⟨a, k, hq⟩ := (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow hp).mp q.2
  refine ⟨a, k, ?_⟩
  have hmem : (a : ℚ) / (p : ℚ) ^ k ∈ Rat.addSubgroupInvPrime p := hq ▸ q.2
  rw [zsmul_pruferGen_eq_mk hp a k hmem]
  congr 1
  exact Subtype.ext hq

private lemma exists_zsmul_pruferGen_of_pow_smul_eq_zero {p : ℕ} (hp : p.Prime)
    {k : ℕ} {x : Rat.PruferGroup p} (hx : (p ^ k) • x = 0) :
    ∃ a : ℤ, x = a • pruferGen hp k := by
  obtain ⟨b, m, rfl⟩ := exists_zsmul_pruferGen hp x
  have h0 : ((p : ℤ) ^ k * b) • pruferGen hp m = 0 := by
    rw [mul_zsmul, ← Nat.cast_pow, natCast_zsmul]
    exact hx
  obtain ⟨a, ha⟩ := (zsmul_pruferGen_eq_zero_iff hp ((p : ℤ) ^ k * b) m).mp h0
  refine ⟨a, ?_⟩
  have hpk : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hpm : (p : ℚ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hq : (b : ℚ) / (p : ℚ) ^ m = (a : ℚ) / (p : ℚ) ^ k := by
    rw [div_eq_div_iff hpm hpk]
    have haq : (p : ℚ) ^ k * (b : ℚ) = (p : ℚ) ^ m * (a : ℚ) := by exact_mod_cast ha
    linarith
  have hm1 : (b : ℚ) / (p : ℚ) ^ m ∈ Rat.addSubgroupInvPrime p :=
    (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow hp).mpr ⟨b, m, rfl⟩
  have hm2 : (a : ℚ) / (p : ℚ) ^ k ∈ Rat.addSubgroupInvPrime p :=
    (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow hp).mpr ⟨a, k, rfl⟩
  rw [zsmul_pruferGen_eq_mk hp b m hm1, zsmul_pruferGen_eq_mk hp a k hm2]
  congr 1
  exact Subtype.ext hq

private lemma zsmul_pruferGen_eq_of_sub_dvd {p : ℕ} (hp : p.Prime) {a b : ℤ} {k : ℕ}
    (h : ((p : ℤ) ^ k) ∣ a - b) :
    a • pruferGen hp k = b • pruferGen hp k := by
  rw [← sub_eq_zero, ← sub_smul]
  exact (zsmul_pruferGen_eq_zero_iff hp (a - b) k).mpr h

private lemma zsmul_pruferGen_eq_zmodVal_of_cast {p : ℕ} [Fact p.Prime] {k : ℕ}
    {a : ℤ} {u : ZMod (p ^ k)} (h : (a : ZMod (p ^ k)) = u) :
    a • pruferGen (Fact.out : p.Prime) k = (u.val : ℤ) • pruferGen (Fact.out : p.Prime) k := by
  refine zsmul_pruferGen_eq_of_sub_dvd Fact.out ?_
  have hz : ((a - (u.val : ℤ) : ℤ) : ZMod (p ^ k)) = 0 := by
    push_cast
    rw [h, ZMod.natCast_zmod_val, sub_self]
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz

private lemma pruferEnd_seq_exists {p : ℕ} (hp : p.Prime)
    (f : Module.End ℤ (Rat.PruferGroup p)) (k : ℕ) :
    ∃ a : ℤ, f (pruferGen hp k) = a • pruferGen hp k := by
  refine exists_zsmul_pruferGen_of_pow_smul_eq_zero hp ?_
  rw [← map_nsmul, pow_nsmul_pruferGen hp k, map_zero]

private lemma pruferEnd_seq_cauchy {p : ℕ} (hp : p.Prime)
    (f : Module.End ℤ (Rat.PruferGroup p)) (n : ℕ) :
    ((p : ℤ) ^ n) ∣
      (pruferEnd_seq_exists hp f (n + 1)).choose - (pruferEnd_seq_exists hp f n).choose := by
  rw [← zsmul_pruferGen_eq_zero_iff hp, sub_smul,
    ← (pruferEnd_seq_exists hp f n).choose_spec, ← p_nsmul_pruferGen_succ hp n,
    smul_comm _ p (pruferGen hp (n + 1)), ← (pruferEnd_seq_exists hp f (n + 1)).choose_spec,
    ← map_nsmul, sub_self]

private noncomputable def pruferEndToPadicIntFun {p : ℕ} [Fact p.Prime]
    (f : Module.End ℤ (Rat.PruferGroup p)) : ℤ_[p] :=
  let hp : p.Prime := Fact.out
  let seq : ℕ → ℤ := fun k ↦ (pruferEnd_seq_exists hp f k).choose
  PadicInt.ofIntSeq seq
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub seq p (pruferEnd_seq_cauchy hp f))

private lemma pruferEndToPadicIntFun_apply_pruferGen {p : ℕ} [Fact p.Prime]
    (f : Module.End ℤ (Rat.PruferGroup p)) (k : ℕ) :
    f (pruferGen (Fact.out : p.Prime) k) =
      ((PadicInt.toZModPow k (pruferEndToPadicIntFun f)).val : ℤ) •
        pruferGen (Fact.out : p.Prime) k := by
  let hp : p.Prime := Fact.out
  let seq : ℕ → ℤ := fun n ↦ (pruferEnd_seq_exists hp f n).choose
  have hmod : (seq k : ZMod (p ^ k)) = PadicInt.toZModPow k (pruferEndToPadicIntFun f) :=
    (PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub seq p (pruferEnd_seq_cauchy hp f) k).symm
  rw [(pruferEnd_seq_exists hp f k).choose_spec]
  exact zsmul_pruferGen_eq_zmodVal_of_cast hmod

private lemma zmodPow_eq_of_zsmul_pruferGen_eq {p : ℕ} [Fact p.Prime] {k : ℕ}
    {u v : ZMod (p ^ k)}
    (h : (u.val : ℤ) • pruferGen (Fact.out : p.Prime) k =
      (v.val : ℤ) • pruferGen (Fact.out : p.Prime) k) :
    u = v := by
  have hdvd : ((p : ℤ) ^ k) ∣ ((u.val : ℤ) - (v.val : ℤ)) := by
    rw [← zsmul_pruferGen_eq_zero_iff (Fact.out : p.Prime), sub_smul, h, sub_self]
  have hz : (((u.val : ℤ) - (v.val : ℤ) : ℤ) : ZMod (p ^ k)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hdvd
  push_cast at hz
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hz
  exact sub_eq_zero.mp hz

private noncomputable def pruferEndToPadicInt (p : ℕ) [Fact p.Prime] :
    Module.End ℤ (Rat.PruferGroup p) →+* ℤ_[p] where
  toFun := pruferEndToPadicIntFun
  map_one' := by
    rw [← PadicInt.ext_of_toZModPow]
    intro k
    refine zmodPow_eq_of_zsmul_pruferGen_eq ?_
    rw [← pruferEndToPadicIntFun_apply_pruferGen (1 : Module.End ℤ (Rat.PruferGroup p)) k]
    have h1 : (1 : Module.End ℤ (Rat.PruferGroup p)) (pruferGen (Fact.out : p.Prime) k) =
        (1 : ℤ) • pruferGen (Fact.out : p.Prime) k := by simp
    rw [h1]
    exact zsmul_pruferGen_eq_zmodVal_of_cast (by simp)
  map_zero' := by
    rw [← PadicInt.ext_of_toZModPow]
    intro k
    refine zmodPow_eq_of_zsmul_pruferGen_eq ?_
    rw [← pruferEndToPadicIntFun_apply_pruferGen (0 : Module.End ℤ (Rat.PruferGroup p)) k]
    simp
  map_add' f g := by
    rw [← PadicInt.ext_of_toZModPow]
    intro k
    refine zmodPow_eq_of_zsmul_pruferGen_eq ?_
    rw [← pruferEndToPadicIntFun_apply_pruferGen (f + g) k, LinearMap.add_apply,
      pruferEndToPadicIntFun_apply_pruferGen f k, pruferEndToPadicIntFun_apply_pruferGen g k,
      ← add_zsmul]
    exact zsmul_pruferGen_eq_zmodVal_of_cast (by push_cast; simp)
  map_mul' f g := by
    rw [← PadicInt.ext_of_toZModPow]
    intro k
    refine zmodPow_eq_of_zsmul_pruferGen_eq ?_
    rw [← pruferEndToPadicIntFun_apply_pruferGen (f * g) k, mul_apply_eq_comp,
      pruferEndToPadicIntFun_apply_pruferGen g k, map_zsmul,
      pruferEndToPadicIntFun_apply_pruferGen f k, smul_smul]
    exact zsmul_pruferGen_eq_zmodVal_of_cast (by push_cast; simp [mul_comm])

private lemma padicInt_toZModPow_smul_eq_of_le {p : ℕ} [Fact p.Prime] (α : ℤ_[p])
    {k l : ℕ} (hkl : k ≤ l) {x : Rat.PruferGroup p} (hx : (p ^ k) • x = 0) :
    ((PadicInt.toZModPow l α).val : ℤ) • x = ((PadicInt.toZModPow k α).val : ℤ) • x := by
  have hcast : ZMod.cast (PadicInt.toZModPow l α) = PadicInt.toZModPow k α :=
    PadicInt.cast_toZModPow k l hkl α
  have hz : ((((PadicInt.toZModPow l α).val : ℤ) -
      ((PadicInt.toZModPow k α).val : ℤ) : ℤ) : ZMod (p ^ k)) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ← ZMod.cast_eq_val, hcast, sub_self]
  obtain ⟨c, hc⟩ : ((p : ℤ) ^ k) ∣
      ((PadicInt.toZModPow l α).val : ℤ) - ((PadicInt.toZModPow k α).val : ℤ) := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  rw [← sub_eq_zero, ← sub_smul, hc, mul_comm, mul_zsmul, ← Nat.cast_pow, natCast_zsmul, hx,
    smul_zero]

private lemma padicInt_toZModPow_smul_indep {p : ℕ} [Fact p.Prime] (α : ℤ_[p])
    {k l : ℕ} {x : Rat.PruferGroup p} (hk : (p ^ k) • x = 0) (hl : (p ^ l) • x = 0) :
    ((PadicInt.toZModPow k α).val : ℤ) • x = ((PadicInt.toZModPow l α).val : ℤ) • x := by
  rcases le_total k l with hkl | hlk
  · exact (padicInt_toZModPow_smul_eq_of_le α hkl hk).symm
  · exact padicInt_toZModPow_smul_eq_of_le α hlk hl

private noncomputable def padicIntToPruferEnd (p : ℕ) [Fact p.Prime] (α : ℤ_[p]) :
    Module.End ℤ (Rat.PruferGroup p) :=
  let hp : p.Prime := Fact.out
  let g : Rat.PruferGroup p →+ Rat.PruferGroup p :=
    { toFun := fun x ↦
        ((PadicInt.toZModPow (Rat.PruferGroup.exists_pow_smul_eq_zero hp x).choose α).val : ℤ) •
          x
      map_zero' := by simp
      map_add' := fun x y ↦ by
        let kx := (Rat.PruferGroup.exists_pow_smul_eq_zero hp x).choose
        let ky := (Rat.PruferGroup.exists_pow_smul_eq_zero hp y).choose
        let kxy := (Rat.PruferGroup.exists_pow_smul_eq_zero hp (x + y)).choose
        have hkx : (p ^ kx) • x = 0 :=
          (Rat.PruferGroup.exists_pow_smul_eq_zero hp x).choose_spec
        have hky : (p ^ ky) • y = 0 :=
          (Rat.PruferGroup.exists_pow_smul_eq_zero hp y).choose_spec
        have hkxy : (p ^ kxy) • (x + y) = 0 :=
          (Rat.PruferGroup.exists_pow_smul_eq_zero hp (x + y)).choose_spec
        let m : ℕ := max (max kx ky) kxy
        have hmx : (p ^ m) • x = 0 := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ((le_max_left kx ky).trans (le_max_left _ kxy))
          dsimp only [m]
          rw [hd, pow_add, mul_nsmul, hkx, smul_zero]
        have hmy : (p ^ m) • y = 0 := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ((le_max_right kx ky).trans (le_max_left _ kxy))
          dsimp only [m]
          rw [hd, pow_add, mul_nsmul, hky, smul_zero]
        have hmxy : (p ^ m) • (x + y) = 0 := by
          rw [smul_add, hmx, hmy, add_zero]
        change ((PadicInt.toZModPow kxy α).val : ℤ) • (x + y) =
          ((PadicInt.toZModPow kx α).val : ℤ) • x + ((PadicInt.toZModPow ky α).val : ℤ) • y
        rw [padicInt_toZModPow_smul_indep α hkxy hmxy, padicInt_toZModPow_smul_indep α hkx hmx,
          padicInt_toZModPow_smul_indep α hky hmy, smul_add] }
  g.toIntLinearMap

private lemma padicIntToPruferEnd_apply_pruferGen {p : ℕ} [Fact p.Prime] (α : ℤ_[p]) (k : ℕ) :
    padicIntToPruferEnd p α (pruferGen (Fact.out : p.Prime) k) =
      ((PadicInt.toZModPow k α).val : ℤ) • pruferGen (Fact.out : p.Prime) k :=
  padicInt_toZModPow_smul_indep α
    (Rat.PruferGroup.exists_pow_smul_eq_zero (Fact.out : p.Prime) _).choose_spec
    (pow_nsmul_pruferGen (Fact.out : p.Prime) k)

private lemma pruferEndToPadicInt_bijective (p : ℕ) [Fact p.Prime] :
    Function.Bijective (pruferEndToPadicInt p) := by
  constructor
  · intro f g hfg
    ext x
    obtain ⟨a, k, rfl⟩ := exists_zsmul_pruferGen (Fact.out : p.Prime) x
    rw [map_zsmul, map_zsmul, pruferEndToPadicIntFun_apply_pruferGen f k,
      pruferEndToPadicIntFun_apply_pruferGen g k]
    exact congrArg
      (fun α ↦ a • ((PadicInt.toZModPow k α).val : ℤ) • pruferGen (Fact.out : p.Prime) k) hfg
  · intro α
    refine ⟨padicIntToPruferEnd p α, ?_⟩
    rw [← PadicInt.ext_of_toZModPow]
    intro k
    refine zmodPow_eq_of_zsmul_pruferGen_eq ?_
    change ((PadicInt.toZModPow k (pruferEndToPadicIntFun (padicIntToPruferEnd p α))).val : ℤ) •
        pruferGen (Fact.out : p.Prime) k = _
    rw [← pruferEndToPadicIntFun_apply_pruferGen (padicIntToPruferEnd p α) k,
      padicIntToPruferEnd_apply_pruferGen α k]

/-- **Example 4.2 (Endomorphism Ring Isomorphism)**: For every prime `p`, the endomorphism ring
`Module.End ℤ (Rat.PruferGroup p)` is isomorphic as a ring to the `p`-adic integers `ℤ_[p]`. -/
noncomputable def pruferEndRingEquivPadicInt (p : ℕ) [Fact p.Prime] :
    Module.End ℤ (Rat.PruferGroup p) ≃+* ℤ_[p] :=
  RingEquiv.ofBijective (pruferEndToPadicInt p) (pruferEndToPadicInt_bijective p)

/-- **Example 4.2 (Commutativity)**: The endomorphism ring of the Prüfer `p`-group is
commutative. -/
theorem pruferEnd_mul_comm (p : ℕ) [Fact p.Prime]
    (f g : Module.End ℤ (Rat.PruferGroup p)) :
    f * g = g * f := by
  apply (pruferEndRingEquivPadicInt p).injective
  rw [map_mul, map_mul, mul_comm]

/-- **Example 4.2 (Noetherianity)**: The endomorphism ring of the Prüfer `p`-group is a
Noetherian ring (being isomorphic to the discrete valuation ring `ℤ_[p]`). -/
theorem isNoetherianRing_end_pruferGroup (p : ℕ) [Fact p.Prime] :
    IsNoetherianRing (Module.End ℤ (Rat.PruferGroup p)) :=
  isNoetherianRing_of_surjective ℤ_[p] (Module.End ℤ (Rat.PruferGroup p))
    (pruferEndRingEquivPadicInt p).symm.toRingHom
    (pruferEndRingEquivPadicInt p).symm.surjective

/-- **Example 4.2 (Right Annihilator ACC)**: The endomorphism ring of the Prüfer `p`-group
satisfies ACC on right annihilators. -/
theorem hasRightAnnihilatorACC_end_pruferGroup (p : ℕ) [Fact p.Prime] :
    HasRightAnnihilatorACC (Module.End ℤ (Rat.PruferGroup p)) := by
  let eOp : ℤ_[p] →+* (Module.End ℤ (Rat.PruferGroup p))ᵐᵒᵖ :=
    { toFun := fun α ↦ MulOpposite.op ((pruferEndRingEquivPadicInt p).symm α)
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun α β ↦ by simp
      map_mul' := fun α β ↦ by rw [← MulOpposite.op_mul, ← map_mul, mul_comm] }
  have hsurj : Function.Surjective eOp := fun y ↦
    ⟨pruferEndRingEquivPadicInt p y.unop, by simp [eOp]⟩
  have _ : IsNoetherianRing (Module.End ℤ (Rat.PruferGroup p))ᵐᵒᵖ :=
    isNoetherianRing_of_surjective ℤ_[p] _ eOp hsurj
  exact hasRightAnnihilatorACC_of_isNoetherianRing_mulOpposite

private lemma pow_smul_eq_zero_of_mem_of_not_mem_pruferGen {p : ℕ} (hp : p.Prime)
    {H : Submodule ℤ (Rat.PruferGroup p)} {k : ℕ} (hm : pruferGen hp (k + 1) ∉ H) :
    ∀ n : ℕ, ∀ a : ℤ, a • pruferGen hp n ∈ H → (p ^ k) • (a • pruferGen hp n) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a ha
    by_cases hnk : n ≤ k
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
      rw [pow_add, mul_nsmul, ← natCast_zsmul (a • _), ← mul_zsmul, mul_comm, mul_zsmul,
        natCast_zsmul, pow_nsmul_pruferGen hp n, smul_zero, smul_zero]
    · push Not at hnk
      by_cases hdiv : (p : ℤ) ∣ a
      · obtain ⟨b, rfl⟩ := hdiv
        obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hrew : ((p : ℤ) * b) • pruferGen hp (n' + 1) = b • pruferGen hp n' := by
          rw [mul_comm, mul_zsmul, natCast_zsmul, p_nsmul_pruferGen_succ hp n']
        rw [hrew] at ha ⊢
        exact ih n' (Nat.lt_succ_self n') b ha
      · exfalso
        have hcop1 : IsCoprime a (p : ℤ) :=
          ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hdiv).symm
        have hcop : ∀ m : ℕ, IsCoprime a ((p : ℤ) ^ m) := fun m ↦ by
          induction m with
          | zero => simpa using isCoprime_one_right
          | succ m ihm => rw [pow_succ]; exact ihm.mul_right hcop1
        obtain ⟨u, v, huv⟩ := hcop n
        have hgn : pruferGen hp n ∈ H := by
          have h1 : pruferGen hp n = u • (a • pruferGen hp n) := by
            calc
              pruferGen hp n = (1 : ℤ) • pruferGen hp n := by simp
              _ = (u * a + v * (p : ℤ) ^ n) • pruferGen hp n := by rw [huv]
              _ = u • (a • pruferGen hp n) + v • ((p ^ n) • pruferGen hp n) := by
                rw [add_zsmul, mul_zsmul, mul_zsmul, ← Nat.cast_pow, natCast_zsmul]
              _ = u • (a • pruferGen hp n) := by
                rw [pow_nsmul_pruferGen hp n, smul_zero, add_zero]
          rw [h1]
          exact H.smul_mem u ha
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hnk
        have hgm : pruferGen hp (k + 1) ∈ H := by
          rw [← pow_nsmul_pruferGen_add hp (k + 1) d, ← hd]
          exact H.nsmul_mem hgn (p ^ d)
        exact hm hgm

/-- **Example 4.2 (Every Submodule Is an Endomorphism Kernel)**: Every `ℤ`-submodule of the
Prüfer `p`-group is the kernel of an endomorphism of `Rat.PruferGroup p`. -/
theorem exists_ker_eq_of_submodule_pruferGroup {p : ℕ} (hp : p.Prime)
    (H : Submodule ℤ (Rat.PruferGroup p)) :
    ∃ f : Module.End ℤ (Rat.PruferGroup p), LinearMap.ker f = H := by
  classical
  by_cases htop : ∀ n : ℕ, pruferGen hp n ∈ H
  · refine ⟨0, ?_⟩
    rw [LinearMap.ker_zero, eq_comm, eq_top_iff]
    intro x _
    obtain ⟨a, k, rfl⟩ := exists_zsmul_pruferGen hp x
    exact H.smul_mem a (htop k)
  · push Not at htop
    let m : ℕ := Nat.find htop
    have hm : pruferGen hp m ∉ H := Nat.find_spec htop
    have hm0 : m ≠ 0 := by
      intro h0
      rw [h0, pruferGen_zero hp] at hm
      exact hm H.zero_mem
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hkm : pruferGen hp (k + 1) ∉ H := by
      rw [hk] at hm
      exact hm
    have hk_in : pruferGen hp k ∈ H := by
      have hlt : k < m := by omega
      exact Classical.not_not.mp (Nat.find_min htop hlt)
    refine ⟨(p ^ k : ℕ) • (LinearMap.id : Module.End ℤ (Rat.PruferGroup p)), ?_⟩
    ext x
    simp only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply]
    constructor
    · intro hx
      obtain ⟨a, rfl⟩ := exists_zsmul_pruferGen_of_pow_smul_eq_zero hp hx
      exact H.smul_mem a hk_in
    · intro hx
      obtain ⟨a, n, rfl⟩ := exists_zsmul_pruferGen hp x
      exact pow_smul_eq_zero_of_mem_of_not_mem_pruferGen hp hkm n a hx

/-- Every `ℤ`-submodule of `Rat.PruferGroup p` is an annihilator submodule. -/
theorem isAnnihilatorSubmodule_pruferGroup {p : ℕ} (hp : p.Prime)
    (H : Submodule ℤ (Rat.PruferGroup p)) :
    IsAnnihilatorSubmodule H := by
  obtain ⟨f, hf⟩ := exists_ker_eq_of_submodule_pruferGroup hp H
  rw [isAnnihilatorSubmodule_iff]
  refine ⟨{f}, ?_⟩
  simp [hf]

/-- **Example 4.2 (Failure of Annihilator ACC)**: For every prime `p`, the Prüfer `p`-group
`Rat.PruferGroup p` does not satisfy ACC on annihilator submodules. -/
theorem not_hasAnnihilatorACC_pruferGroup {p : ℕ} (hp : p.Prime) :
    ¬ HasAnnihilatorACC ℤ (Rat.PruferGroup p) := by
  intro hacc
  let c : ℕ → {A : Submodule ℤ (Rat.PruferGroup p) // IsAnnihilatorSubmodule A} :=
    fun k ↦ ⟨LinearMap.ker ((p ^ k : ℕ) • (LinearMap.id : Module.End ℤ (Rat.PruferGroup p))),
      (isAnnihilatorSubmodule_iff _).mpr
        ⟨{(p ^ k : ℕ) • (LinearMap.id : Module.End ℤ (Rat.PruferGroup p))}, by simp⟩⟩
  have hstrict : ∀ k : ℕ, c k < c (k + 1) := by
    intro k
    refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      simp only [c, LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] at hx ⊢
      rw [pow_succ', mul_comm, mul_nsmul, hx, smul_zero]
    · intro heq
      have hmem : pruferGen hp (k + 1) ∈ (c (k + 1)).1 := by
        simp only [c, LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply]
        exact pow_nsmul_pruferGen hp (k + 1)
      rw [← heq] at hmem
      simp only [c, LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] at hmem
      have h1 : (p ^ k) • pruferGen hp (1 + k) = pruferGen hp 1 :=
        pow_nsmul_pruferGen_add hp 1 k
      rw [add_comm] at h1
      exact pruferGen_one_ne_zero hp (h1 ▸ hmem)
  have hwf : WellFounded (· > · : {A : Submodule ℤ (Rat.PruferGroup p) //
      IsAnnihilatorSubmodule A} → _ → Prop) := hasAnnihilatorACC_iff.mp hacc
  obtain ⟨_, ⟨k, rfl⟩, hmin⟩ := hwf.has_min (Set.range c) ⟨c 0, 0, rfl⟩
  exact hmin (c (k + 1)) ⟨k + 1, rfl⟩ (hstrict k)

end Example42

/-! ### Remark 4.6 & Annihilator Submodule API -/

section Remark46

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- **Remark 4.6**: `leftAnnSubmodule N` is an annihilator submodule of `M`. -/
theorem isAnnihilatorSubmodule_leftAnnSubmodule (N : Submodule R M) :
    IsAnnihilatorSubmodule (leftAnnSubmodule N) := by
  rw [isAnnihilatorSubmodule_iff]
  refine ⟨{f : Module.End R M | LinearMap.range f ≤ N}, ?_⟩
  rw [leftAnnSubmodule_def]
  rfl

/-- **Remark 4.6**: `leftAnnSubmodule N` is a fully invariant submodule of `M`. -/
theorem isFullyInvariant_leftAnnSubmodule (N : Submodule R M) :
    (leftAnnSubmodule N).IsFullyInvariant := by
  intro g m hm
  rw [Submodule.mem_comap, mem_leftAnnSubmodule_iff]
  intro f hf
  have hfg : LinearMap.range (f.comp g) ≤ N :=
    (LinearMap.range_comp_le_range g f).trans hf
  exact (mem_leftAnnSubmodule_iff.mp hm) (f.comp g) hfg

/-- **Remark 4.6**: `(leftAnnSubmodule N)_M N = ⊥`. -/
theorem submoduleProd_leftAnnSubmodule (N : Submodule R M) :
    submoduleProd (leftAnnSubmodule N) N = ⊥ := by
  rw [eq_bot_iff, submoduleProd_le_iff]
  intro f hf
  rintro _ ⟨m, hm, rfl⟩
  rw [Submodule.mem_bot]
  exact (mem_leftAnnSubmodule_iff.mp hm) f hf

/-- **Remark 4.6**: `leftAnnSubmodule N` is the largest submodule `K ≤ M` satisfying `K_M N = ⊥`. -/
theorem le_leftAnnSubmodule_iff {K N : Submodule R M} :
    K ≤ leftAnnSubmodule N ↔ submoduleProd K N = ⊥ := by
  refine ⟨fun h ↦ le_bot_iff.mp ((submoduleProd_mono_left h N).trans
      (submoduleProd_leftAnnSubmodule N).le), fun h m hm ↦ ?_⟩
  rw [mem_leftAnnSubmodule_iff]
  intro f hf
  have hmem : f m ∈ (⊥ : Submodule R M) := h ▸ apply_mem_submoduleProd hf hm
  rwa [Submodule.mem_bot] at hmem

/-- Antitonicity of `leftAnnSubmodule`. -/
theorem leftAnnSubmodule_anti {N₁ N₂ : Submodule R M} (h : N₁ ≤ N₂) :
    leftAnnSubmodule N₂ ≤ leftAnnSubmodule N₁ := by
  intro m hm
  rw [mem_leftAnnSubmodule_iff] at hm ⊢
  exact fun f hf ↦ hm f (hf.trans h)

/-- Antitonicity of `rightAnnSubmodule`. -/
theorem rightAnnSubmodule_anti {N₁ N₂ : Submodule R M} (h : N₁ ≤ N₂) :
    rightAnnSubmodule N₂ ≤ rightAnnSubmodule N₁ := by
  rw [rightAnnSubmodule_def, rightAnnSubmodule_def]
  refine sSup_le_sSup fun K hK ↦ ?_
  exact le_bot_iff.mp ((submoduleProd_mono_left h K).trans hK.le)

/-- **Remark 4.6**: When `M` is `M^(Λ)`-projective, `N_M (rightAnnSubmodule N) = ⊥`. -/
theorem IsCoprodProjective.submoduleProd_rightAnnSubmodule (hM : IsCoprodProjective R M)
    (N : Submodule R M) :
    submoduleProd N (rightAnnSubmodule N) = ⊥ := by
  rw [rightAnnSubmodule_def, hM.submoduleProd_sSup_right, eq_bot_iff]
  exact iSup₂_le fun K hK ↦ hK.le

/-- **Remark 4.6**: When `M` is `M^(Λ)`-projective, `rightAnnSubmodule N` is the largest
submodule `K ≤ M` satisfying `N_M K = ⊥`. -/
theorem IsCoprodProjective.le_rightAnnSubmodule_iff (hM : IsCoprodProjective R M)
    {N K : Submodule R M} :
    K ≤ rightAnnSubmodule N ↔ submoduleProd N K = ⊥ := by
  refine ⟨fun h ↦ le_bot_iff.mp ((submoduleProd_mono_right N h).trans
      (hM.submoduleProd_rightAnnSubmodule N).le), fun h ↦ ?_⟩
  rw [rightAnnSubmodule_def]
  exact le_sSup h

/-- **Remark 4.6**: When `M` is `M^(Λ)`-projective, `rightAnnSubmodule N` is fully invariant. -/
theorem IsCoprodProjective.isFullyInvariant_rightAnnSubmodule (hM : IsCoprodProjective R M)
    (N : Submodule R M) :
    (rightAnnSubmodule N).IsFullyInvariant := by
  intro g
  rw [← Submodule.map_le_iff_le_comap, hM.le_rightAnnSubmodule_iff,
    ← hM.isQuasiProjective.map_submoduleProd, hM.submoduleProd_rightAnnSubmodule,
    Submodule.map_bot]

end Remark46

/-! ### Lemmas 4.7 and 4.8 (Repaired): Right Annihilator Intersections and DCC -/

section Lemmas47And48

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- **Lemma 4.7 (repaired, `rannintersection`)**: For an `M^(Λ)`-projective module `M` and any
family `{N_i}` of submodules of `M`, `⨅ i, rightAnnSubmodule (N i) = rightAnnSubmodule (⨆ i, N i)`.
-/
theorem IsCoprodProjective.iInf_rightAnnSubmodule (hM : IsCoprodProjective R M)
    {ι : Sort*} (N : ι → Submodule R M) :
    (⨅ i, rightAnnSubmodule (N i)) = rightAnnSubmodule (⨆ i, N i) := by
  apply le_antisymm
  · rw [hM.le_rightAnnSubmodule_iff, submoduleProd_iSup_left, eq_bot_iff]
    exact iSup_le fun i ↦
      (submoduleProd_mono_right (N i) (iInf_le _ i)).trans
        (hM.submoduleProd_rightAnnSubmodule (N i)).le
  · exact le_iInf fun i ↦ rightAnnSubmodule_anti (le_iSup N i)

/-- **Lemma 4.8 (repaired, Galois identity 1)**: For an `M^(Λ)`-projective module `M`,
`rightAnnSubmodule (leftAnnSubmodule (rightAnnSubmodule N)) = rightAnnSubmodule N`. -/
theorem IsCoprodProjective.rightAnnSubmodule_leftAnnSubmodule_rightAnnSubmodule
    (hM : IsCoprodProjective R M) (N : Submodule R M) :
    rightAnnSubmodule (leftAnnSubmodule (rightAnnSubmodule N)) = rightAnnSubmodule N := by
  apply le_antisymm
  · exact rightAnnSubmodule_anti
      (le_leftAnnSubmodule_iff.mpr (hM.submoduleProd_rightAnnSubmodule N))
  · rw [hM.le_rightAnnSubmodule_iff]
    exact submoduleProd_leftAnnSubmodule (rightAnnSubmodule N)

/-- **Lemma 4.8 (repaired, Galois identity 2)**: For an `M^(Λ)`-projective module `M`,
`leftAnnSubmodule (rightAnnSubmodule (leftAnnSubmodule N)) = leftAnnSubmodule N`. -/
theorem IsCoprodProjective.leftAnnSubmodule_rightAnnSubmodule_leftAnnSubmodule
    (hM : IsCoprodProjective R M) (N : Submodule R M) :
    leftAnnSubmodule (rightAnnSubmodule (leftAnnSubmodule N)) = leftAnnSubmodule N := by
  apply le_antisymm
  · exact leftAnnSubmodule_anti
      (hM.le_rightAnnSubmodule_iff.mpr (submoduleProd_leftAnnSubmodule N))
  · rw [le_leftAnnSubmodule_iff]
    exact hM.submoduleProd_rightAnnSubmodule (leftAnnSubmodule N)

/-- **Lemma 4.8 (repaired, `dccannr`)**: If `M` is `M^(Λ)`-projective and satisfies ACC on
annihilators, then the poset `{rightAnnSubmodule N | N ≤ M}` satisfies DCC. -/
theorem IsCoprodProjective.wellFoundedLT_rightAnnSubmodule (hM : IsCoprodProjective R M)
    (hacc : HasAnnihilatorACC R M) :
    WellFoundedLT {A : Submodule R M // ∃ N : Submodule R M, A = rightAnnSubmodule N} := by
  let φ : {A : Submodule R M // ∃ N : Submodule R M, A = rightAnnSubmodule N} →
      {B : Submodule R M // IsAnnihilatorSubmodule B} :=
    fun A ↦ ⟨leftAnnSubmodule A.1, isAnnihilatorSubmodule_leftAnnSubmodule A.1⟩
  have hanti : StrictAnti φ := by
    intro A₁ A₂ hlt
    have hle : φ A₂ ≤ φ A₁ := leftAnnSubmodule_anti hlt.le
    refine lt_of_le_of_ne hle fun heq ↦ hlt.ne ?_
    rcases A₁.2 with ⟨N₁, hN₁⟩
    rcases A₂.2 with ⟨N₂, hN₂⟩
    apply Subtype.ext
    have hval : leftAnnSubmodule A₁.1 = leftAnnSubmodule A₂.1 :=
      (congrArg Subtype.val heq).symm
    rw [hN₁, ← hM.rightAnnSubmodule_leftAnnSubmodule_rightAnnSubmodule N₁, ← hN₁, hval, hN₂,
      hM.rightAnnSubmodule_leftAnnSubmodule_rightAnnSubmodule N₂, ← hN₂]
  exact Subrelation.wf (fun hlt ↦ hanti hlt) (InvImage.wf φ (hasAnnihilatorACC_iff.mp hacc))

end Lemmas47And48

/-! ### Lemma 4.9: Unconditional Galois Equivalence with DCC on `endSetLeftAnn` -/

section Lemma49

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- **Lemma 4.9 (`dccl`, Part 1)**: For any subset `X ⊆ M`,
`endSetLeftAnn R (⨅ f ∈ endSetLeftAnn R X, ker f) = endSetLeftAnn R X`. -/
theorem endSetLeftAnn_biInf_ker_endSetLeftAnn (X : Set M) :
    endSetLeftAnn R (⨅ f ∈ endSetLeftAnn R X, LinearMap.ker f : Submodule R M) =
      endSetLeftAnn R X := by
  ext g
  simp only [mem_endSetLeftAnn_iff, SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker]
  refine ⟨fun hg x hx ↦ hg x fun f hf ↦ hf x hx, fun hg m hm ↦ hm g hg⟩

/-- **Lemma 4.9 (`dccl`, Part 2)**: For any subset `Y ⊆ End_R(M)`,
`⨅ f ∈ Y, ker f = ⨅ g ∈ endSetLeftAnn R (⨅ f ∈ Y, ker f), ker g`. -/
theorem biInf_ker_endSetLeftAnn_biInf_ker (Y : Set (Module.End R M)) :
    (⨅ f ∈ Y, LinearMap.ker f) =
      ⨅ g ∈ endSetLeftAnn R (⨅ f ∈ Y, LinearMap.ker f : Submodule R M), LinearMap.ker g := by
  ext m
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, mem_endSetLeftAnn_iff, SetLike.mem_coe]
  refine ⟨fun hm g hg ↦ hg m hm, fun hm f hf ↦ hm f fun x hx ↦ hx f hf⟩

/-- **Lemma 4.9 (`dccl`, Part 3)**: A module `M` satisfies ACC on annihilators if and only if
the poset `{endSetLeftAnn R X | X ⊆ M}` satisfies DCC. -/
theorem hasAnnihilatorACC_iff_wellFoundedLT_endSetLeftAnn :
    HasAnnihilatorACC R M ↔
      WellFoundedLT {I : Ideal (Module.End R M) // ∃ X : Set M, I = endSetLeftAnn R X} := by
  constructor
  · intro hacc
    let φ : {I : Ideal (Module.End R M) // ∃ X : Set M, I = endSetLeftAnn R X} →
        {A : Submodule R M // IsAnnihilatorSubmodule A} :=
      fun I ↦ ⟨⨅ f ∈ (I.1 : Set (Module.End R M)), LinearMap.ker f,
        (isAnnihilatorSubmodule_iff _).mpr ⟨(I.1 : Set (Module.End R M)), rfl⟩⟩
    have hanti : StrictAnti φ := by
      intro I₁ I₂ hlt
      have hle : φ I₂ ≤ φ I₁ := Subtype.mk_le_mk.mpr (biInf_mono fun f hf ↦ hlt.le hf)
      refine lt_of_le_of_ne hle fun heq ↦ hlt.ne ?_
      rcases I₁.2 with ⟨X₁, hX₁⟩
      rcases I₂.2 with ⟨X₂, hX₂⟩
      apply Subtype.ext
      have hval : (φ I₁).1 = (φ I₂).1 := (congrArg Subtype.val heq).symm
      have h1 : endSetLeftAnn R (φ I₁).1 = I₁.1 := by
        change endSetLeftAnn R (⨅ f ∈ (I₁.1 : Set (Module.End R M)),
          LinearMap.ker f : Submodule R M) = I₁.1
        rw [hX₁]
        exact endSetLeftAnn_biInf_ker_endSetLeftAnn X₁
      have h2 : endSetLeftAnn R (φ I₂).1 = I₂.1 := by
        change endSetLeftAnn R (⨅ f ∈ (I₂.1 : Set (Module.End R M)),
          LinearMap.ker f : Submodule R M) = I₂.1
        rw [hX₂]
        exact endSetLeftAnn_biInf_ker_endSetLeftAnn X₂
      rw [← h1, ← h2, hval]
    exact Subrelation.wf (fun hlt ↦ hanti hlt) (InvImage.wf φ (hasAnnihilatorACC_iff.mp hacc))
  · intro hdcc
    rw [hasAnnihilatorACC_iff]
    let ψ : {A : Submodule R M // IsAnnihilatorSubmodule A} →
        {I : Ideal (Module.End R M) // ∃ X : Set M, I = endSetLeftAnn R X} :=
      fun A ↦ ⟨endSetLeftAnn R (A.1 : Set M), ⟨(A.1 : Set M), rfl⟩⟩
    have hanti : StrictAnti ψ := by
      intro A₁ A₂ hlt
      have hle : ψ A₂ ≤ ψ A₁ := fun f hf ↦
        mem_endSetLeftAnn_iff.mpr fun x hx ↦ mem_endSetLeftAnn_iff.mp hf x (hlt.le hx)
      refine lt_of_le_of_ne hle fun heq ↦ hlt.ne ?_
      obtain ⟨Y₁, hY₁⟩ := (isAnnihilatorSubmodule_iff A₁.1).mp A₁.2
      obtain ⟨Y₂, hY₂⟩ := (isAnnihilatorSubmodule_iff A₂.1).mp A₂.2
      apply Subtype.ext
      have hval : endSetLeftAnn R (A₁.1 : Set M) = endSetLeftAnn R (A₂.1 : Set M) :=
        (congrArg Subtype.val heq).symm
      rw [hY₁, biInf_ker_endSetLeftAnn_biInf_ker Y₁, ← hY₁, hval, hY₂,
        ← biInf_ker_endSetLeftAnn_biInf_ker Y₂, ← hY₂]
    exact Subrelation.wf (fun hgt ↦ hanti hgt) (InvImage.wf ψ hdcc)

end Lemma49

/-! ### Proposition 4.10: ACC on Annihilators Passes to `M ⧸ rightAnnSubmodule N` -/

section Proposition410

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

private def quotientEndRingHom {K : Submodule R M} (hK : K.IsFullyInvariant) :
    Module.End R M →+* Module.End R (M ⧸ K) where
  toFun f := K.mapQ K f (hK f)
  map_one' := by ext m; rfl
  map_zero' := by ext m; rfl
  map_add' _ _ := by ext m; rfl
  map_mul' _ _ := by ext m; rfl

private lemma quotientEndRingHom_surjective (hM : IsQuasiProjective R M)
    {K : Submodule R M} (hK : K.IsFullyInvariant) :
    Function.Surjective (quotientEndRingHom hK) := by
  intro fBar
  have hr : LinearMap.range fBar ≤ (⊤ : Submodule R M).map K.mkQ := by
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr K.mkQ_surjective]
    exact le_top
  obtain ⟨f, _, hf⟩ := hM.exists_lift_quotient_end K ⊤ fBar hr
  refine ⟨f, ?_⟩
  ext m
  exact LinearMap.congr_fun hf m

/-- **Proposition 4.10 (`factorrightacc`)**: If `M` is `M^(Λ)`-projective and satisfies ACC on
annihilators, then for any submodule `N ≤ M`, the quotient `M ⧸ rightAnnSubmodule N` satisfies ACC
on annihilators. -/
theorem IsCoprodProjective.hasAnnihilatorACC_quotient_rightAnnSubmodule
    (hM : IsCoprodProjective R M) (hacc : HasAnnihilatorACC R M) (N : Submodule R M) :
    HasAnnihilatorACC R (M ⧸ rightAnnSubmodule N) := by
  let K : Submodule R M := rightAnnSubmodule N
  have hK : K.IsFullyInvariant := hM.isFullyInvariant_rightAnnSubmodule N
  let ρ : Module.End R M →+* Module.End R (M ⧸ K) := quotientEndRingHom hK
  have hρ : Function.Surjective ρ := quotientEndRingHom_surjective hM.isQuasiProjective hK
  have hcomap : ∀ Xbar : Set (M ⧸ K),
      Ideal.comap ρ (endSetLeftAnn R Xbar) =
        endSetLeftAnn R (submoduleProd N (Submodule.span R (K.mkQ ⁻¹' Xbar)) : Set M) := by
    intro Xbar
    let X : Set M := K.mkQ ⁻¹' Xbar
    let L : Submodule R M := Submodule.span R X
    ext f
    rw [Ideal.mem_comap, mem_endSetLeftAnn_iff, mem_endSetLeftAnn_iff]
    have h1 : (∀ y ∈ Xbar, (ρ f) y = 0) ↔ ∀ x ∈ X, f x ∈ K := by
      constructor
      · intro h x hx
        exact (Submodule.Quotient.mk_eq_zero K).mp (h (K.mkQ x) hx)
      · intro h y hy
        obtain ⟨x, rfl⟩ := K.mkQ_surjective y
        exact (Submodule.Quotient.mk_eq_zero K).mpr (h x hy)
    have h2 : (∀ x ∈ X, f x ∈ K) ↔ L.map f ≤ K := by
      rw [Submodule.map_le_iff_le_comap, Submodule.span_le]; rfl
    have h3 : L.map f ≤ K ↔ submoduleProd N (L.map f) = ⊥ := hM.le_rightAnnSubmodule_iff
    have h4 : submoduleProd N (L.map f) = ⊥ ↔ (submoduleProd N L).map f = ⊥ := by
      rw [hM.isQuasiProjective.map_submoduleProd N L f]
    have h5 : (submoduleProd N L).map f = ⊥ ↔ ∀ z ∈ (submoduleProd N L : Set M), f z = 0 := by
      rw [eq_bot_iff, Submodule.map_le_iff_le_comap]
      exact ⟨fun h z hz ↦ (Submodule.mem_bot R).mp (h hz),
        fun h z hz ↦ (Submodule.mem_bot R).mpr (h z hz)⟩
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  rw [hasAnnihilatorACC_iff_wellFoundedLT_endSetLeftAnn]
  have hdccM : WellFoundedLT {J : Ideal (Module.End R M) // ∃ Y : Set M, J = endSetLeftAnn R Y} :=
    hasAnnihilatorACC_iff_wellFoundedLT_endSetLeftAnn.mp hacc
  let φ : {I : Ideal (Module.End R (M ⧸ K)) // ∃ Xbar : Set (M ⧸ K), I = endSetLeftAnn R Xbar} →
      {J : Ideal (Module.End R M) // ∃ Y : Set M, J = endSetLeftAnn R Y} :=
    fun I ↦ ⟨Ideal.comap ρ I.1, by
      rcases I.2 with ⟨Xbar, hXbar⟩
      exact ⟨(submoduleProd N (Submodule.span R (K.mkQ ⁻¹' Xbar)) : Set M),
        hXbar ▸ hcomap Xbar⟩⟩
  have hmono : StrictMono φ := by
    intro I₁ I₂ hlt
    refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq ↦ hlt.ne ?_
    apply Subtype.ext
    ext y
    obtain ⟨f, rfl⟩ := hρ y
    exact SetLike.ext_iff.mp (congrArg Subtype.val heq) f
  exact Subrelation.wf (fun hlt ↦ hmono hlt) (InvImage.wf φ hdccM)

end Proposition410

/-! ### Section 4 Remark & Corollary 4.11: Relative Annihilator Chains -/

section Corollary411

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- **Section 4 Remark**: If `N` is fully invariant in `M`, then `relLeftAnn N K` is fully
invariant in `M`. -/
theorem isFullyInvariant_relLeftAnn {N : Submodule R M} (hN : N.IsFullyInvariant)
    (K : Submodule R M) :
    (relLeftAnn N K).IsFullyInvariant := by
  rw [relLeftAnn_def]
  intro f
  rw [Submodule.comap_inf]
  exact inf_le_inf (isFullyInvariant_leftAnnSubmodule K f) (hN f)

/-- **Section 4 Remark**: If `M` is `M^(Λ)`-projective and `N` is fully invariant in `M`, then
`relRightAnn N K` is fully invariant in `M`. -/
theorem IsCoprodProjective.isFullyInvariant_relRightAnn (hM : IsCoprodProjective R M)
    {N : Submodule R M} (hN : N.IsFullyInvariant) (K : Submodule R M) :
    (relRightAnn N K).IsFullyInvariant := by
  rw [relRightAnn_def]
  intro f
  rw [Submodule.comap_inf]
  exact inf_le_inf (hM.isFullyInvariant_rightAnnSubmodule K f) (hN f)

private lemma biInf_ker_endSetLeftAnn_relLeftAnn_inf (N K : Submodule R M) :
    (⨅ f ∈ (endSetLeftAnn R (relLeftAnn N K : Set M) : Set (Module.End R M)),
      LinearMap.ker f) ⊓ N = relLeftAnn N K := by
  apply le_antisymm
  · rintro m ⟨hm1, hmN⟩
    rw [relLeftAnn_def]
    refine ⟨?_, hmN⟩
    rw [SetLike.mem_coe, mem_leftAnnSubmodule_iff]
    intro f hf
    have hf_mem : f ∈ (endSetLeftAnn R (relLeftAnn N K : Set M) : Set (Module.End R M)) := by
      rw [SetLike.mem_coe, mem_endSetLeftAnn_iff]
      intro x hx
      rw [SetLike.mem_coe, relLeftAnn_def] at hx
      exact (mem_leftAnnSubmodule_iff.mp hx.1) f hf
    simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker] at hm1
    exact hm1 f hf_mem
  · refine le_inf ?_ (by rw [relLeftAnn_def]; exact inf_le_right)
    rw [le_iInf₂_iff]
    intro f hf x hx
    exact (mem_endSetLeftAnn_iff.mp hf) x hx

/-- **Corollary 4.11 (`dccrn`, Part 1 — unconditional)**: If `M` satisfies ACC on annihilators,
then for any submodule `N ≤ M`, the poset `{relLeftAnn N K | K ≤ N}` satisfies ACC. -/
theorem HasAnnihilatorACC.wellFoundedGT_relLeftAnn (hacc : HasAnnihilatorACC R M)
    (N : Submodule R M) :
    WellFoundedGT {A : Submodule R M // ∃ K : Submodule R M, K ≤ N ∧ A = relLeftAnn N K} := by
  let φ : {A : Submodule R M // ∃ K : Submodule R M, K ≤ N ∧ A = relLeftAnn N K} →
      {B : Submodule R M // IsAnnihilatorSubmodule B} :=
    fun A ↦ ⟨⨅ f ∈ (endSetLeftAnn R (A.1 : Set M) : Set (Module.End R M)), LinearMap.ker f,
      (isAnnihilatorSubmodule_iff _).mpr
        ⟨(endSetLeftAnn R (A.1 : Set M) : Set (Module.End R M)), rfl⟩⟩
  have hmono : StrictMono φ := by
    intro A₁ A₂ hlt
    have hle : φ A₁ ≤ φ A₂ := Subtype.mk_le_mk.mpr (biInf_mono fun f hf ↦ by
      rw [SetLike.mem_coe, mem_endSetLeftAnn_iff] at hf ⊢
      exact fun x hx ↦ hf x (hlt.le hx))
    refine lt_of_le_of_ne hle fun heq ↦ hlt.ne ?_
    rcases A₁.2 with ⟨K₁, _, hK₁⟩
    rcases A₂.2 with ⟨K₂, _, hK₂⟩
    apply Subtype.ext
    have hval : (φ A₁).1 = (φ A₂).1 := congrArg Subtype.val heq
    have h1 : (φ A₁).1 ⊓ N = A₁.1 := by
      change (⨅ f ∈ (endSetLeftAnn R (A₁.1 : Set M) : Set (Module.End R M)),
        LinearMap.ker f) ⊓ N = A₁.1
      rw [hK₁]
      exact biInf_ker_endSetLeftAnn_relLeftAnn_inf N K₁
    have h2 : (φ A₂).1 ⊓ N = A₂.1 := by
      change (⨅ f ∈ (endSetLeftAnn R (A₂.1 : Set M) : Set (Module.End R M)),
        LinearMap.ker f) ⊓ N = A₂.1
      rw [hK₂]
      exact biInf_ker_endSetLeftAnn_relLeftAnn_inf N K₂
    rw [← h1, ← h2, hval]
  exact Subrelation.wf (fun hgt ↦ hmono hgt) (InvImage.wf φ (hasAnnihilatorACC_iff.mp hacc))

private lemma IsCoprodProjective.rightAnnSubmodule_leftAnnSubmodule_relRightAnn_inf
    (hM : IsCoprodProjective R M) (N K : Submodule R M) :
    rightAnnSubmodule (leftAnnSubmodule (relRightAnn N K)) ⊓ N = relRightAnn N K := by
  apply le_antisymm
  · have h2 : rightAnnSubmodule (leftAnnSubmodule (relRightAnn N K)) ≤
        rightAnnSubmodule (leftAnnSubmodule (rightAnnSubmodule K)) :=
      rightAnnSubmodule_anti (leftAnnSubmodule_anti (by rw [relRightAnn_def]; exact inf_le_left))
    rw [hM.rightAnnSubmodule_leftAnnSubmodule_rightAnnSubmodule K] at h2
    exact (inf_le_inf_right N h2).trans_eq (relRightAnn_def N K).symm
  · refine le_inf ?_ (by rw [relRightAnn_def]; exact inf_le_right)
    rw [hM.le_rightAnnSubmodule_iff]
    exact submoduleProd_leftAnnSubmodule (relRightAnn N K)

/-- **Corollary 4.11 (`dccrn`, Part 2)**: If `M` is `M^(Λ)`-projective and satisfies ACC on
annihilators, then for any submodule `N ≤ M`, the poset `{relRightAnn N K | K ≤ N}` satisfies
DCC. -/
theorem IsCoprodProjective.wellFoundedLT_relRightAnn (hM : IsCoprodProjective R M)
    (hacc : HasAnnihilatorACC R M) (N : Submodule R M) :
    WellFoundedLT {A : Submodule R M // ∃ K : Submodule R M, K ≤ N ∧ A = relRightAnn N K} := by
  let φ : {A : Submodule R M // ∃ K : Submodule R M, K ≤ N ∧ A = relRightAnn N K} →
      {B : Submodule R M // IsAnnihilatorSubmodule B} :=
    fun A ↦ ⟨leftAnnSubmodule A.1, isAnnihilatorSubmodule_leftAnnSubmodule A.1⟩
  have hanti : StrictAnti φ := by
    intro A₁ A₂ hlt
    refine lt_of_le_of_ne (leftAnnSubmodule_anti hlt.le) fun heq ↦ hlt.ne ?_
    rcases A₁.2 with ⟨K₁, _, hK₁⟩
    rcases A₂.2 with ⟨K₂, _, hK₂⟩
    apply Subtype.ext
    have hval : leftAnnSubmodule A₁.1 = leftAnnSubmodule A₂.1 :=
      (congrArg Subtype.val heq).symm
    rw [hK₁, ← hM.rightAnnSubmodule_leftAnnSubmodule_relRightAnn_inf N K₁, ← hK₁, hval, hK₂,
      hM.rightAnnSubmodule_leftAnnSubmodule_relRightAnn_inf N K₂, ← hK₂]
  exact Subrelation.wf (fun hlt ↦ hanti hlt) (InvImage.wf φ (hasAnnihilatorACC_iff.mp hacc))

end Corollary411

end Papers.arxiv_2109_14043
