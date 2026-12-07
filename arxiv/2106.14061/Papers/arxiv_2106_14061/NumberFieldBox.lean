module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Sittinger, Vickie Chen, "The Density
   of Tuples Restricted by Relatively r-Prime Conditions", arXiv:2106.14061,
   https://arxiv.org/abs/2106.14061. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Brian D. Sittinger and Vickie V. Chen,
"The Density of Tuples Restricted by Relatively r-Prime Conditions", arXiv:2106.14061 (v2),
https://arxiv.org/abs/2106.14061. Original paper copyright (c) 2021 Brian D. Sittinger and
Vickie V. Chen, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/
public import Papers.arxiv_2106_14061.Defs
public import PaperLib.NumberTheory.NumberField.NormValuation
public import Mathlib.NumberTheory.NumberField.Basic

import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Algebraic-Integer Boxes, Chinese Remainder Decompositions, and Ideal Lattice Bounds

This module formalizes the finite box counting, Chinese remainder projections, and ideal-in-box
lattice bounds of Section 2 of Brian D. Sittinger and Vickie V. Chen, *The Density of Tuples
Restricted by Relatively `r`-Prime Conditions* (`arXiv:2106.14061v2`):

1. **Integral-basis boxes**: `integralBox` ($\mathcal{O}_{\mathcal{B}}[M]$) and `tupleBox`
   ($\mathcal{O}_{\mathcal{B}}[M]^m$), with exact cardinalities `(2 * M) ^ n` and
   `(2 * M) ^ (m * n)`.
2. **Restricted and global `H`-wise relative `r`-primality sets**: `primesAboveFinset`,
   `relRPrimeOverSet` ($E_S$), and `relRPrimeSet` ($E$).
3. **CRT projections and Lemma 2.2 / Proposition 2.3**: `prodPrimePow`, `piProj`, `modNProj`,
   `psiMap`, `crtModN`, `psiFactor`, `relRPrimeOverSet_eq_preimage_piProj`, and the corrected
   fiber-counting formula `ncard_relRPrimeOverSet_inter_tupleBox_mul_prodPrimePow`.
4. **Norm and ideal lattice bounds**: `exists_ideal_inter_integralBox_card_le`,
   `ncard_tupleBox_edge_mem_ideal`, and `ncard_tupleBox_edge_eq_zero_le`.

## Main declarations

- `Papers.arxiv_2106_14061.integralBox`, `Papers.arxiv_2106_14061.card_integralBox`
- `Papers.arxiv_2106_14061.tupleBox`, `Papers.arxiv_2106_14061.card_tupleBox`
- `Papers.arxiv_2106_14061.primesAboveFinset`, `Papers.arxiv_2106_14061.relRPrimeOverSet`,
  `Papers.arxiv_2106_14061.relRPrimeSet`
- `Papers.arxiv_2106_14061.piProj`, `Papers.arxiv_2106_14061.modNProj`,
  `Papers.arxiv_2106_14061.psiMap`, `Papers.arxiv_2106_14061.crtModN`,
  `Papers.arxiv_2106_14061.psiFactor`
- `Papers.arxiv_2106_14061.relRPrimeOverSet_eq_preimage_piProj`
- `Papers.arxiv_2106_14061.ncard_relRPrimeOverSet_inter_tupleBox_mul_prodPrimePow`
- `Papers.arxiv_2106_14061.ncard_relRPrimeOverSet_inter_tupleBox_mul_prodPrimePow_div`
- `Papers.arxiv_2106_14061.exists_ideal_inter_integralBox_card_le`

## Source correspondence

- `main.tex` (`arXiv:2106.14061v2`), Section 2:
  - Box definitions (`main.tex` lines 108–110): `integralBox`, `tupleBox`.
  - Set `E_S` and Lemma 2.2 (`main.tex` lines 123–137): `relRPrimeOverSet`, `piProj`,
    `relRPrimeOverSet_eq_preimage_piProj`.
  - Proposition 2.3 and CRT diagram (`main.tex` lines 140–185): `modNProj`, `psiMap`, `crtModN`,
    `psiFactor`, `ncard_relRPrimeOverSet_inter_tupleBox_mul_prodPrimePow`.
  - Ideal norm and box lattice bounds (`main.tex` lines 258–283):
    `exists_ideal_inter_integralBox_card_le`.

## Formalization Notes

- In `arXiv:2106.14061v2`, Proposition 2.3 (`main.tex` line 141, echoed in lines 176 and 183)
  places $p^{rm(n - D_p)}$ inside the inner product over $\mathfrak{p} \mid \langle p \rangle$
  (contradicting line 156, which places $\prod_{p \in S} p^{rm(n - D_p)}$ outside) and includes a
  spurious $\mathfrak{N}(\mathfrak{p}^r)^k$ factor inside $|A_k^{(\mathfrak{p})}|$ (`main.tex`
  line 171). `ncard_relRPrimeOverSet_inter_tupleBox_mul_prodPrimePow` omits the spurious
  $\mathfrak{N}(\mathfrak{p}^r)^k$ factor and places $\prod_{p \in S} p^{rm(n - D_p)}$ outside
  the inner product over $\mathfrak{p} \mid \langle p \rangle$.
-/

public section

namespace Papers.arxiv_2106_14061

open Finset NumberField IsDedekindDomain
open scoped NumberField

/-! ### Integral-basis boxes `O_B[M]` and `O_B[M]^m` -/

section IntegralBox

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- The finite box `O_B[M]` of algebraic integers whose coordinates with respect to an integral
basis `B : Module.Basis ι ℤ (𝓞 K)` lie in `[-M, M) ∩ ℤ`. -/
noncomputable def integralBox (B : Module.Basis ι ℤ (𝓞 K)) (M : ℕ) : Finset (𝓞 K) := by
  classical
  let e : (ι → ℤ) ≃ 𝓞 K := Finsupp.equivFunOnFinite.symm.trans B.repr.symm.toEquiv
  exact (Fintype.piFinset fun _ : ι ↦ Finset.Ico (-(M : ℤ)) M).map e.toEmbedding

/-- Definitional unfolding of `integralBox`. -/
lemma integralBox_def (B : Module.Basis ι ℤ (𝓞 K)) (M : ℕ) :
    integralBox B M = by
      classical
      let e : (ι → ℤ) ≃ 𝓞 K := Finsupp.equivFunOnFinite.symm.trans B.repr.symm.toEquiv
      exact (Fintype.piFinset fun _ : ι ↦ Finset.Ico (-(M : ℤ)) M).map e.toEmbedding := by
  rfl

/-- Membership in `integralBox B M` in terms of `B`-coordinates. -/
@[simp, grind =]
theorem mem_integralBox_iff {B : Module.Basis ι ℤ (𝓞 K)} {M : ℕ} {x : 𝓞 K} :
    x ∈ integralBox B M ↔ ∀ i : ι, -(M : ℤ) ≤ B.repr x i ∧ B.repr x i < M := by
  classical
  rw [integralBox_def]
  let e : (ι → ℤ) ≃ 𝓞 K := Finsupp.equivFunOnFinite.symm.trans B.repr.symm.toEquiv
  change x ∈ (Fintype.piFinset fun _ : ι ↦ Finset.Ico (-(M : ℤ)) M).map e.toEmbedding ↔ _
  rw [Finset.mem_map_equiv, Fintype.mem_piFinset]
  refine forall_congr' fun i ↦ ?_
  simp only [e, Equiv.symm_trans_apply, LinearEquiv.coe_toEquiv_symm, Equiv.symm_symm,
    Finsupp.equivFunOnFinite_apply, Finset.mem_Ico]
  rfl

/-- Cardinality of `integralBox B M`: `|O_B[M]| = (2 * M) ^ [K : ℚ]`. -/
theorem card_integralBox [NumberField K] (B : Module.Basis ι ℤ (𝓞 K)) (M : ℕ) :
    (integralBox B M).card = (2 * M) ^ Module.finrank ℚ K := by
  classical
  rw [integralBox_def, Finset.card_map, Fintype.card_piFinset, Finset.prod_const,
    Finset.card_univ, Int.card_Ico]
  have hlen : ((M : ℤ) - -(M : ℤ)).toNat = 2 * M := by omega
  have hcard : Fintype.card ι = Module.finrank ℚ K := by
    rw [← Module.finrank_eq_card_basis B, NumberField.RingOfIntegers.rank K]
  rw [hlen, hcard]

/-- Monotonicity of `integralBox` with respect to the box bound `M`. -/
theorem integralBox_mono (B : Module.Basis ι ℤ (𝓞 K)) {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    integralBox B M₁ ⊆ integralBox B M₂ := fun _ hx ↦
  mem_integralBox_iff.mpr fun i ↦ by have hi := mem_integralBox_iff.mp hx i; omega

/-- For `1 ≤ M`, `0 ∈ integralBox B M`. -/
theorem zero_mem_integralBox (B : Module.Basis ι ℤ (𝓞 K)) {M : ℕ} (hM : 1 ≤ M) :
    (0 : 𝓞 K) ∈ integralBox B M :=
  mem_integralBox_iff.mpr fun i ↦ by simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]; omega

/-- At `M = 0`, `integralBox B 0` is empty. -/
@[simp]
theorem integralBox_zero [NumberField K] (B : Module.Basis ι ℤ (𝓞 K)) :
    integralBox B 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
  have hdim : 0 < Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis B, NumberField.RingOfIntegers.rank K]
    exact Module.finrank_pos
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hdim
  have hi := mem_integralBox_iff.mp hx i; omega

/-- The tuple box `O_B[M]^m` of `V`-tuples with all entries in `integralBox B M`. -/
noncomputable def tupleBox (B : Module.Basis ι ℤ (𝓞 K)) (V : Type*) [Fintype V] (M : ℕ) :
    Finset (V → 𝓞 K) := by
  classical exact Fintype.piFinset fun _ : V ↦ integralBox B M

/-- Definitional unfolding of `tupleBox`. -/
lemma tupleBox_def (B : Module.Basis ι ℤ (𝓞 K)) (V : Type*) [Fintype V] (M : ℕ) :
    tupleBox B V M = by classical exact Fintype.piFinset fun _ : V ↦ integralBox B M := by
  rfl

/-- Membership in `tupleBox B V M` is coordinatewise membership in `integralBox B M`. -/
@[simp, grind =]
theorem mem_tupleBox_iff {B : Module.Basis ι ℤ (𝓞 K)} {V : Type*} [Fintype V] {M : ℕ}
    {z : V → 𝓞 K} :
    z ∈ tupleBox B V M ↔ ∀ v : V, z v ∈ integralBox B M := by
  classical rw [tupleBox_def]; exact Fintype.mem_piFinset

/-- Cardinality of `tupleBox B V M`: `|O_B[M]^m| = (2 * M) ^ (m * [K : ℚ])`. -/
theorem card_tupleBox [NumberField K] (B : Module.Basis ι ℤ (𝓞 K)) (V : Type*) [Fintype V]
    (M : ℕ) :
    (tupleBox B V M).card = (2 * M) ^ (Fintype.card V * Module.finrank ℚ K) := by
  classical
  rw [tupleBox_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, card_integralBox,
    ← pow_mul, mul_comm (Module.finrank ℚ K)]

/-- Monotonicity of `tupleBox` with respect to the box bound `M`. -/
theorem tupleBox_mono (B : Module.Basis ι ℤ (𝓞 K)) (V : Type*) [Fintype V] {M₁ M₂ : ℕ}
    (h : M₁ ≤ M₂) :
    tupleBox B V M₁ ⊆ tupleBox B V M₂ := fun _ hz ↦
  mem_tupleBox_iff.mpr fun v ↦ integralBox_mono B h (mem_tupleBox_iff.mp hz v)

/-- For `1 ≤ M`, `tupleBox B V M` has positive cardinality. -/
theorem card_tupleBox_pos [NumberField K] (B : Module.Basis ι ℤ (𝓞 K)) (V : Type*) [Fintype V]
    {M : ℕ} (hM : 1 ≤ M) :
    0 < (tupleBox B V M).card := by
  rw [card_tupleBox]; exact pow_pos (by omega) _

end IntegralBox

/-! ### Finite-prime sets `E_S` and global set `E` -/

section RestrictedPrimeSets

section RelRPrimeSet

variable (K : Type*) [Field K]

/-- The global set `E` of `H`-wise relatively `r`-prime tuples `z : V → 𝓞 K`. -/
def relRPrimeSet {j : ℕ} {V : Type*} (H : TauCeti.UniformHypergraph j V) (r : ℕ) :
    Set (V → 𝓞 K) :=
  {z : V → 𝓞 K | UniformHypergraph.IsRelativelyRPrime H r z}

/-- Definitional unfolding of `relRPrimeSet`. -/
lemma relRPrimeSet_def {j : ℕ} {V : Type*} (H : TauCeti.UniformHypergraph j V) (r : ℕ) :
    relRPrimeSet K H r = {z : V → 𝓞 K | UniformHypergraph.IsRelativelyRPrime H r z} := by rfl

end RelRPrimeSet

/-- Membership characterization of `relRPrimeSet`. -/
@[simp, grind =]
theorem mem_relRPrimeSet_iff {K : Type*} [Field K] {j : ℕ} {V : Type*}
    {H : TauCeti.UniformHypergraph j V} {r : ℕ} {z : V → 𝓞 K} :
    z ∈ relRPrimeSet K H r ↔ UniformHypergraph.IsRelativelyRPrime H r z := by rfl

section PrimesAboveFinset

variable (K : Type*) [Field K] [NumberField K]

/-- The finite set of height-one prime ideals of `𝓞 K` lying over the rational integers in `S`.
Non-prime entries of `S` contribute nothing since `primesOverNat K p = ∅` for non-primes. -/
noncomputable def primesAboveFinset (S : Finset ℕ) : Finset (HeightOneSpectrum (𝓞 K)) := by
  classical exact S.biUnion (NumberField.primesOverNat K)

/-- Definitional unfolding of `primesAboveFinset`. -/
lemma primesAboveFinset_def (S : Finset ℕ) :
    primesAboveFinset K S =
      by classical exact S.biUnion (NumberField.primesOverNat K) := by rfl

end PrimesAboveFinset

/-- Membership in `primesAboveFinset K S`. -/
@[simp, grind =]
theorem mem_primesAboveFinset_iff {K : Type*} [Field K] [NumberField K] {S : Finset ℕ}
    {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ primesAboveFinset K S ↔ ∃ p ∈ S, 𝔭 ∈ NumberField.primesOverNat K p := by
  classical rw [primesAboveFinset_def]; exact Finset.mem_biUnion

section OverSets

variable (K : Type*) [Field K] [NumberField K]

/-- Height-one primes lying over distinct natural numbers are disjoint. -/
theorem disjoint_primesOverNat {p q : ℕ} (hpq : p ≠ q) :
    Disjoint (NumberField.primesOverNat K p) (NumberField.primesOverNat K q) := by
  rw [Finset.disjoint_left]; intro 𝔭 hp hq
  rw [NumberField.mem_primesOverNat_iff] at hp hq
  have hassoc : Associated (p : ℤ) (q : ℤ) :=
    Ideal.span_singleton_eq_span_singleton.mp (hp.over.trans hq.over.symm)
  exact hpq (by simpa using Int.associated_iff_natAbs.mp hassoc)

/-- Cardinality of `primesAboveFinset K S` as a sum over `p ∈ S`. -/
theorem card_primesAboveFinset (S : Finset ℕ) :
    (primesAboveFinset K S).card = ∑ p ∈ S, (NumberField.primesOverNat K p).card := by
  classical
  have hbi : primesAboveFinset K S = S.biUnion (NumberField.primesOverNat K) := by ext; simp
  rw [hbi, Finset.card_biUnion]; intro p _ q _ hpq; exact disjoint_primesOverNat K hpq

/-- Monotonicity of `primesAboveFinset` in `S`. -/
theorem primesAboveFinset_mono {S₁ S₂ : Finset ℕ} (h : S₁ ⊆ S₂) :
    primesAboveFinset K S₁ ⊆ primesAboveFinset K S₂ := fun 𝔭 h𝔭 ↦ by
  obtain ⟨p, hp, hp𝔭⟩ := mem_primesAboveFinset_iff.mp h𝔭
  exact mem_primesAboveFinset_iff.mpr ⟨p, h hp, hp𝔭⟩

/-- The set `E_S` of tuples `z : V → 𝓞 K` that are `H`-wise relatively `r`-prime at every
height-one prime lying over a rational prime in `S`. -/
def relRPrimeOverSet {j : ℕ} {V : Type*} (H : TauCeti.UniformHypergraph j V) (r : ℕ)
    (S : Finset ℕ) : Set (V → 𝓞 K) :=
  {z : V → 𝓞 K | ∀ 𝔭 ∈ primesAboveFinset K S, ∀ e ∈ H.edges, ¬ (∀ v ∈ e, z v ∈ 𝔭.asIdeal ^ r)}

/-- Definitional unfolding of `relRPrimeOverSet`. -/
lemma relRPrimeOverSet_def {j : ℕ} {V : Type*} (H : TauCeti.UniformHypergraph j V) (r : ℕ)
    (S : Finset ℕ) :
    relRPrimeOverSet K H r S =
      {z : V → 𝓞 K |
        ∀ 𝔭 ∈ primesAboveFinset K S, ∀ e ∈ H.edges, ¬ (∀ v ∈ e, z v ∈ 𝔭.asIdeal ^ r)} := by
  rfl

end OverSets

/-- Membership characterization of `relRPrimeOverSet K H r S`. -/
@[simp, grind =]
theorem mem_relRPrimeOverSet_iff {K : Type*} [Field K] [NumberField K] {j : ℕ} {V : Type*}
    {H : TauCeti.UniformHypergraph j V} {r : ℕ} {S : Finset ℕ} {z : V → 𝓞 K} :
    z ∈ relRPrimeOverSet K H r S ↔
      ∀ 𝔭 ∈ primesAboveFinset K S, ∀ e ∈ H.edges, ¬ (∀ v ∈ e, z v ∈ 𝔭.asIdeal ^ r) := by
  rfl

/-- Ideal-divisibility characterization of `relRPrimeOverSet K H r S`. -/
theorem mem_relRPrimeOverSet_iff_not_dvd {K : Type*} [Field K] [NumberField K] {j : ℕ}
    {V : Type*} {H : TauCeti.UniformHypergraph j V} {r : ℕ} {S : Finset ℕ} {z : V → 𝓞 K} :
    z ∈ relRPrimeOverSet K H r S ↔
      ∀ p ∈ S, ∀ 𝔭 ∈ NumberField.primesOverNat K p,
        ∀ e ∈ H.edges, ¬ 𝔭.asIdeal ^ r ∣ Ideal.span (z '' (e : Set V)) := by
  rw [mem_relRPrimeOverSet_iff]
  simp only [mem_primesAboveFinset_iff, forall_exists_index, and_imp, Ideal.dvd_iff_le,
    Ideal.span_le, Set.image_subset_iff]
  exact ⟨fun h p hp 𝔭 h𝔭 e he ↦ h 𝔭 p hp h𝔭 e he,
    fun h 𝔭 p hp h𝔭 e he ↦ h p hp 𝔭 h𝔭 e he⟩

section OverSetsCont

variable (K : Type*) [Field K] [NumberField K]

/-- `relRPrimeOverSet` is antitone in the prime set `S`. -/
theorem relRPrimeOverSet_antitone {j : ℕ} {V : Type*} (H : TauCeti.UniformHypergraph j V) (r : ℕ)
    {S₁ S₂ : Finset ℕ} (h : S₁ ⊆ S₂) :
    relRPrimeOverSet K H r S₂ ⊆ relRPrimeOverSet K H r S₁ := fun _ hz ↦
  mem_relRPrimeOverSet_iff.mpr fun 𝔭 h𝔭 ↦
    mem_relRPrimeOverSet_iff.mp hz 𝔭 (primesAboveFinset_mono K h h𝔭)

/-- Height-one prime ideal characterization of `relRPrimeSet`. -/
theorem relRPrimeSet_eq_setOf_forall_heightOneSpectrum {j : ℕ} {V : Type*}
    (H : TauCeti.UniformHypergraph j V) (r : ℕ) :
    relRPrimeSet K H r =
      {z : V → 𝓞 K | ∀ 𝔭 : HeightOneSpectrum (𝓞 K),
        ∀ e ∈ H.edges, ¬ (∀ v ∈ e, z v ∈ 𝔭.asIdeal ^ r)} := by
  ext z
  exact UniformHypergraph.isRelativelyRPrime_iff_heightOneSpectrum
    (NumberField.RingOfIntegers.not_isField K)

/-- The full `H`-wise relatively `r`-prime set `E` is contained in `E_S` for every finite `S`. -/
theorem relRPrimeSet_subset_relRPrimeOverSet {j : ℕ} {V : Type*}
    (H : TauCeti.UniformHypergraph j V) (r : ℕ) (S : Finset ℕ) :
    relRPrimeSet K H r ⊆ relRPrimeOverSet K H r S := by
  intro z hz; rw [relRPrimeSet_eq_setOf_forall_heightOneSpectrum] at hz
  exact mem_relRPrimeOverSet_iff.mpr fun 𝔭 _ ↦ hz 𝔭

end OverSetsCont

end RestrictedPrimeSets

/-! ### CRT projections, commutative diagram, Lemma 2.2, and Proposition 2.3 -/

section CRTAndProp23

variable (K : Type*) [Field K]

/-- The product `N = ∏ p ∈ S, p ^ r` associated with a finite prime set `S` and exponent `r`. -/
def prodPrimePow (S : Finset ℕ) (r : ℕ) : ℕ := ∏ p ∈ S, p ^ r

/-- Definitional unfolding of `prodPrimePow`. -/
lemma prodPrimePow_def (S : Finset ℕ) (r : ℕ) : prodPrimePow S r = ∏ p ∈ S, p ^ r := by rfl

@[simp]
theorem prodPrimePow_empty (r : ℕ) : prodPrimePow ∅ r = 1 := by simp [prodPrimePow_def]

/-- When all entries of `S` are prime, `1 ≤ prodPrimePow S r`. -/
theorem prodPrimePow_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (r : ℕ) :
    1 ≤ prodPrimePow S r :=
  Finset.prod_pos fun p hp ↦ pow_pos (hS p hp).pos r

/-- The reduction modulo `N = prodPrimePow S r` homomorphism
`π_N : (V → 𝓞 K) →+ (V → 𝓞 K ⧸ Ideal.span {(N : 𝓞 K)})`. -/
noncomputable def modNProj (V : Type*) (r : ℕ) (S : Finset ℕ) :
    (V → 𝓞 K) →+ (V → 𝓞 K ⧸ Ideal.span ({((prodPrimePow S r : ℕ) : 𝓞 K)} : Set (𝓞 K))) where
  toFun z v := Ideal.Quotient.mk _ (z v)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- Definitional unfolding of `modNProj`. -/
lemma modNProj_def (V : Type*) (r : ℕ) (S : Finset ℕ) :
    ⇑(modNProj K V r S) = fun (z : V → 𝓞 K) v ↦
      Ideal.Quotient.mk (Ideal.span ({((prodPrimePow S r : ℕ) : 𝓞 K)} : Set (𝓞 K))) (z v) := by
  rfl

@[simp]
lemma modNProj_apply (V : Type*) (r : ℕ) (S : Finset ℕ) (z : V → 𝓞 K) (v : V) :
    modNProj K V r S z v =
      Ideal.Quotient.mk (Ideal.span ({((prodPrimePow S r : ℕ) : 𝓞 K)} : Set (𝓞 K))) (z v) := by
  rfl

private lemma modNProj_surjective (V : Type*) (r : ℕ) (S : Finset ℕ) :
    Function.Surjective (modNProj K V r S) := by
  intro w; choose z hz using fun v ↦ Ideal.Quotient.mk_surjective (w v); exact ⟨z, funext hz⟩

private lemma pairwise_isCoprime_span_pow {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (r : ℕ) :
    Pairwise (Function.onFun IsCoprime
      fun p : S ↦ Ideal.span ({((p.1 ^ r : ℕ) : 𝓞 K)} : Set (𝓞 K))) := by
  intro p q hpq
  have hcop : Nat.Coprime (p.1 ^ r) (q.1 ^ r) :=
    ((Nat.coprime_primes (hS p.1 p.2) (hS q.1 q.2)).mpr (fun h ↦ hpq (Subtype.ext h))).pow r r
  have hcopO : IsCoprime ((p.1 ^ r : ℕ) : 𝓞 K) ((q.1 ^ r : ℕ) : 𝓞 K) := by
    simpa only [algebraMap_int_eq, map_natCast] using
      (Nat.isCoprime_iff_coprime.mpr hcop).map (algebraMap ℤ (𝓞 K))
  exact (Ideal.isCoprime_span_singleton_iff _ _).mpr hcopO

private lemma iInf_span_pow_eq_span_prodPrimePow {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (r : ℕ) :
    (⨅ p : S, Ideal.span ({((p.1 ^ r : ℕ) : 𝓞 K)} : Set (𝓞 K))) =
      Ideal.span ({((prodPrimePow S r : ℕ) : 𝓞 K)} : Set (𝓞 K)) := by
  have hcop := pairwise_isCoprime_span_pow K hS r
  have hinf := Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := (Finset.univ : Finset S))
    (fun p _ q _ hpq ↦ hcop hpq)
  simp only [Finset.mem_univ, iInf_pos] at hinf
  rw [← hinf, Ideal.prod_span_singleton]
  congr 1; simp only [Set.singleton_eq_singleton_iff, prodPrimePow_def, Nat.cast_prod]
  exact Finset.prod_coe_sort S fun p ↦ ((p ^ r : ℕ) : 𝓞 K)

/-- The Chinese remainder isomorphism `(V → 𝓞 K ⧸ (N)) ≃+ (V → ∀ p : S, 𝓞 K ⧸ (p ^ r))`
for `N = prodPrimePow S r`. -/
noncomputable def crtModN (V : Type*) (r : ℕ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (V → 𝓞 K ⧸ Ideal.span ({((prodPrimePow S r : ℕ) : 𝓞 K)} : Set (𝓞 K))) ≃+
      (V → ∀ p : S, 𝓞 K ⧸ Ideal.span ({((p.1 ^ r : ℕ) : 𝓞 K)} : Set (𝓞 K))) :=
  let e₀ : (𝓞 K ⧸ Ideal.span ({((prodPrimePow S r : ℕ) : 𝓞 K)} : Set (𝓞 K))) ≃+*
      (∀ p : S, 𝓞 K ⧸ Ideal.span ({((p.1 ^ r : ℕ) : 𝓞 K)} : Set (𝓞 K))) :=
    (Ideal.quotEquivOfEq (iInf_span_pow_eq_span_prodPrimePow K hS r).symm).trans
      (Ideal.quotientInfRingEquivPiQuotient _ (pairwise_isCoprime_span_pow K hS r))
  AddEquiv.piCongrRight fun _ ↦ e₀.toAddEquiv

@[simp]
lemma crtModN_apply_mk (V : Type*) (r : ℕ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (z : V → 𝓞 K) (v : V) (p : S) :
    crtModN K V r hS (modNProj K V r S z) v p = Ideal.Quotient.mk _ (z v) := by
  simp [crtModN, modNProj_apply, Ideal.quotientInfRingEquivPiQuotient_mk_apply]

variable [NumberField K]

/-- Containment of `(prodPrimePow S r)` in `𝔭^r` for every `𝔭 ∈ primesAboveFinset K S`. -/
lemma span_prodPrimePow_le_pow {r : ℕ} {S : Finset ℕ} (𝔭 : primesAboveFinset K S) :
    Ideal.span ({((prodPrimePow S r : ℕ) : 𝓞 K)} : Set (𝓞 K)) ≤ 𝔭.1.asIdeal ^ r := by
  obtain ⟨p, hpS, hp𝔭⟩ := mem_primesAboveFinset_iff.mp 𝔭.2
  have hp_mem : (p : 𝓞 K) ∈ 𝔭.1.asIdeal := by
    have hmemZ : (p : ℤ) ∈ Ideal.span ({(p : ℤ)} : Set ℤ) :=
      Ideal.subset_span (Set.mem_singleton _)
    rw [(NumberField.mem_primesOverNat_iff.mp hp𝔭).over, Ideal.under_def, Ideal.mem_comap,
      algebraMap_int_eq, map_natCast] at hmemZ
    exact hmemZ
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun q ↦ q ^ r) hpS
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, prodPrimePow_def, hk,
    Nat.cast_mul, Nat.cast_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp_mem r)

/-- Containment of `(p ^ r)` in `𝔭^r` for every `𝔭 ∈ primesOverNat K p`. -/
lemma span_natCast_pow_le_pow {p r : ℕ} (𝔭 : NumberField.primesOverNat K p) :
    Ideal.span ({((p ^ r : ℕ) : 𝓞 K)} : Set (𝓞 K)) ≤ 𝔭.1.asIdeal ^ r := by
  have hp_mem : (p : 𝓞 K) ∈ 𝔭.1.asIdeal := by
    have hmemZ : (p : ℤ) ∈ Ideal.span ({(p : ℤ)} : Set ℤ) :=
      Ideal.subset_span (Set.mem_singleton _)
    rw [(NumberField.mem_primesOverNat_iff.mp 𝔭.2).over, Ideal.under_def, Ideal.mem_comap,
      algebraMap_int_eq, map_natCast] at hmemZ
    exact hmemZ
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Nat.cast_pow]
  exact Ideal.pow_mem_pow hp_mem r

/-- The product reduction homomorphism
`π : (V → 𝓞 K) →+ (V → ∀ 𝔭 : primesAboveFinset K S, 𝓞 K ⧸ 𝔭.1.asIdeal ^ r)`. -/
noncomputable def piProj (V : Type*) (r : ℕ) (S : Finset ℕ) :
    (V → 𝓞 K) →+ (V → ∀ 𝔭 : primesAboveFinset K S, 𝓞 K ⧸ 𝔭.1.asIdeal ^ r) where
  toFun z v 𝔭 := Ideal.Quotient.mk (𝔭.1.asIdeal ^ r) (z v)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- Definitional unfolding of `piProj`. -/
lemma piProj_def (V : Type*) (r : ℕ) (S : Finset ℕ) :
    ⇑(piProj K V r S) = fun (z : V → 𝓞 K) v (𝔭 : primesAboveFinset K S) ↦
      Ideal.Quotient.mk (𝔭.1.asIdeal ^ r) (z v) := by rfl

@[simp]
lemma piProj_apply (V : Type*) (r : ℕ) (S : Finset ℕ) (z : V → 𝓞 K) (v : V)
    (𝔭 : primesAboveFinset K S) :
    piProj K V r S z v 𝔭 = Ideal.Quotient.mk (𝔭.1.asIdeal ^ r) (z v) := by rfl

/-- The canonical quotient homomorphism
`\overline{ψ} : (V → 𝓞 K ⧸ (N)) →+ (V → ∀ 𝔭 : primesAboveFinset K S, 𝓞 K ⧸ 𝔭^r)`. -/
noncomputable def psiMap (V : Type*) (r : ℕ) (S : Finset ℕ) :
    (V → 𝓞 K ⧸ Ideal.span ({((prodPrimePow S r : ℕ) : 𝓞 K)} : Set (𝓞 K))) →+
      (V → ∀ 𝔭 : primesAboveFinset K S, 𝓞 K ⧸ 𝔭.1.asIdeal ^ r) where
  toFun z v 𝔭 := Ideal.Quotient.factor (span_prodPrimePow_le_pow K 𝔭) (z v)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- Definitional unfolding of `psiMap`. -/
lemma psiMap_def (V : Type*) (r : ℕ) (S : Finset ℕ) :
    ⇑(psiMap K V r S) = fun z v (𝔭 : primesAboveFinset K S) ↦
      Ideal.Quotient.factor (span_prodPrimePow_le_pow K 𝔭) (z v) := by rfl

@[simp]
lemma psiMap_apply (V : Type*) (r : ℕ) (S : Finset ℕ)
    (z : V → 𝓞 K ⧸ Ideal.span ({((prodPrimePow S r : ℕ) : 𝓞 K)} : Set (𝓞 K))) (v : V)
    (𝔭 : primesAboveFinset K S) :
    psiMap K V r S z v 𝔭 = Ideal.Quotient.factor (span_prodPrimePow_le_pow K 𝔭) (z v) := by rfl

/-- Commutative factorization `π = \overline{ψ} ∘ π_N`. -/
theorem psiMap_comp_modNProj (V : Type*) (r : ℕ) (S : Finset ℕ) :
    (psiMap K V r S).comp (modNProj K V r S) = piProj K V r S := by
  ext z v 𝔭; simp [Ideal.Quotient.factor_mk]

/-- The primewise projection `ψ` on `∀ p : S, 𝓞 K ⧸ (p^r)` induced by `ψ_p`. -/
noncomputable def psiFactor (V : Type*) (r : ℕ) (S : Finset ℕ) :
    (V → ∀ p : S, 𝓞 K ⧸ Ideal.span ({((p.1 ^ r : ℕ) : 𝓞 K)} : Set (𝓞 K))) →+
      (V → ∀ 𝔭 : primesAboveFinset K S, 𝓞 K ⧸ 𝔭.1.asIdeal ^ r) where
  toFun y v 𝔭 :=
    let p : S := ⟨(mem_primesAboveFinset_iff.mp 𝔭.2).choose,
      (mem_primesAboveFinset_iff.mp 𝔭.2).choose_spec.1⟩
    have hp𝔭 : 𝔭.1 ∈ NumberField.primesOverNat K p.1 :=
      (mem_primesAboveFinset_iff.mp 𝔭.2).choose_spec.2
    Ideal.Quotient.factor (span_natCast_pow_le_pow K ⟨𝔭.1, hp𝔭⟩) (y v p)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- Compatibility of `psiMap` with `psiFactor ∘ crtModN`: `\overline{ψ} = ψ ∘ crtModN`. -/
theorem psiFactor_comp_crtModN (V : Type*) (r : ℕ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (psiFactor K V r S).comp (crtModN K V r hS).toAddMonoidHom = psiMap K V r S := by
  ext z v 𝔭
  obtain ⟨z₀, rfl⟩ := modNProj_surjective K V r S z
  simp [psiFactor, crtModN_apply_mk, Ideal.Quotient.factor_mk]

/-- `piProj` is surjective. -/
theorem piProj_surjective (V : Type*) (r : ℕ) (S : Finset ℕ) :
    Function.Surjective (piProj K V r S) := by
  have hcop : Pairwise (Function.onFun IsCoprime
      fun 𝔭 : primesAboveFinset K S ↦ 𝔭.1.asIdeal ^ r) := fun 𝔭₁ 𝔭₂ hne ↦
    IsDedekindDomain.HeightOneSpectrum.isCoprime_pow_of_ne 𝔭₁.1 𝔭₂.1
      (fun h ↦ hne (Subtype.ext h)) r r
  intro y; choose z hz using fun v ↦ Ideal.pi_quotient_surjective hcop (y v)
  exact ⟨z, funext fun v ↦ funext fun 𝔭 ↦ hz v 𝔭⟩

/-- `psiMap` is surjective. -/
theorem psiMap_surjective (V : Type*) (r : ℕ) (S : Finset ℕ) :
    Function.Surjective (psiMap K V r S) := by
  intro y; obtain ⟨z, rfl⟩ := piProj_surjective K V r S y
  exact ⟨modNProj K V r S z, by simp [← psiMap_comp_modNProj]⟩

/-- Preimage characterization of `relRPrimeOverSet`: it equals the preimage under `piProj` of
the product over `𝔭 ∈ primesAboveFinset K S` of `⋃ k ≤ |V|, zeroIndepTupleSet H (𝓞 K ⧸ 𝔭^r) k`.
-/
theorem relRPrimeOverSet_eq_preimage_piProj {j : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph j V) (r : ℕ) (S : Finset ℕ) :
    relRPrimeOverSet K H r S =
      piProj K V r S ⁻¹'
        {y | ∀ 𝔭 : primesAboveFinset K S, (fun v ↦ y v 𝔭) ∈
          ⋃ k ∈ Finset.Iic (Fintype.card V),
            UniformHypergraph.zeroIndepTupleSet H (𝓞 K ⧸ 𝔭.1.asIdeal ^ r) k} := by
  ext z
  simp only [mem_relRPrimeOverSet_iff, Set.mem_preimage, Set.mem_ofPred_eq, piProj_apply,
    UniformHypergraph.mem_biUnion_zeroIndepTupleSet_iff, Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨fun h 𝔭 ↦ h 𝔭.1 𝔭.2, fun h 𝔭 h𝔭 ↦ h ⟨𝔭, h𝔭⟩⟩

/-- For every rational prime `p`, `∑ 𝔭 | p, f_𝔭 ≤ [K : ℚ]`. -/
theorem sum_inertiaDegNat_le_finrank {p : ℕ} (hp : p.Prime) :
    ∑ 𝔭 ∈ NumberField.primesOverNat K p, NumberField.inertiaDegNat K p 𝔭 ≤
      Module.finrank ℚ K := by
  have _ : Fact p.Prime := ⟨hp⟩
  rw [← NumberField.sum_ramificationIdxNat_mul_inertiaDegNat K p]
  exact Finset.sum_le_sum fun _ h𝔭 ↦
    Nat.le_mul_of_pos_left _ (NumberField.ramificationIdxNat_pos h𝔭)

omit [NumberField K] in
private lemma mem_span_natCast_sub_iff {ι : Type*} [Finite ι]
    (B : Module.Basis ι ℤ (𝓞 K)) (N : ℕ) (x x₀ : 𝓞 K) :
    x - x₀ ∈ Ideal.span ({((N : ℕ) : 𝓞 K)} : Set (𝓞 K)) ↔
      ∀ i : ι, (N : ℤ) ∣ B.repr x i - B.repr x₀ i := by
  rw [Ideal.mem_span_singleton]; constructor
  · rintro ⟨k, hk⟩ i
    have h1 : B.repr (x - x₀) i = B.repr ((N : ℤ) • k) i :=
      congrArg (fun u ↦ B.repr u i) (by simpa [zsmul_eq_mul] using hk)
    rw [map_sub, map_zsmul, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul] at h1
    exact ⟨B.repr k i, h1⟩
  · intro hdvd; choose c hc using hdvd
    let k : 𝓞 K := B.repr.symm (Finsupp.equivFunOnFinite.symm c)
    refine ⟨k, ?_⟩; apply B.repr.injective; ext i
    rw [show (N : 𝓞 K) * k = (N : ℤ) • k by simp, map_sub, map_zsmul, Finsupp.coe_sub,
      Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, LinearEquiv.apply_symm_apply]
    simpa [k] using hc i

private lemma ncard_fiber_modNProj_tupleBox {ι : Type*} [Fintype ι]
    (B : Module.Basis ι ℤ (𝓞 K)) {V : Type*} [Fintype V] {q r : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime)
    (w : V → 𝓞 K ⧸ Ideal.span ({((prodPrimePow S r : ℕ) : 𝓞 K)} : Set (𝓞 K))) :
    (modNProj K V r S ⁻¹' {w} ∩ (tupleBox B V (q * prodPrimePow S r) : Set (V → 𝓞 K))).ncard =
      (2 * q) ^ (Fintype.card V * Module.finrank ℚ K) := by
  classical
  let N := prodPrimePow S r
  let IN := Ideal.span ({((N : ℕ) : 𝓞 K)} : Set (𝓞 K))
  have hN0 : (0 : ℤ) < (N : ℤ) := by exact_mod_cast prodPrimePow_pos hS r
  have hcoord : ∀ y : 𝓞 K ⧸ IN,
      ({x : 𝓞 K | Ideal.Quotient.mk IN x = y} ∩ (integralBox B (q * N) : Set (𝓞 K))).ncard =
        (2 * q) ^ Module.finrank ℚ K := by
    intro y; obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective y
    let r₀ : ι → ℤ := fun i ↦ B.repr x₀ i % (N : ℤ)
    let q₀ : ι → ℤ := fun i ↦ B.repr x₀ i / (N : ℤ)
    have hr₀_ge : ∀ i, 0 ≤ r₀ i := fun i ↦ Int.emod_nonneg _ hN0.ne'
    have hr₀_lt : ∀ i, r₀ i < (N : ℤ) := fun i ↦ Int.emod_lt_of_pos _ hN0
    have hdiv_add : ∀ i, (N : ℤ) * q₀ i + r₀ i = B.repr x₀ i := fun i ↦ Int.mul_ediv_add_emod _ _
    let e : (ι → Finset.Ico (-(q : ℤ)) q) ≃
        ↥({x : 𝓞 K | Ideal.Quotient.mk IN x = Ideal.Quotient.mk IN x₀} ∩
          (integralBox B (q * N) : Set (𝓞 K))) :=
      { toFun := fun l ↦
          ⟨B.repr.symm (Finsupp.equivFunOnFinite.symm fun i ↦ r₀ i + (l i).1 * (N : ℤ)), by
            have hl := fun i ↦ Finset.mem_Ico.mp (l i).2
            rw [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, mem_integralBox_iff,
              Ideal.Quotient.eq, mem_span_natCast_sub_iff K B N]
            refine ⟨fun i ↦ ⟨(l i).1 - q₀ i, ?_⟩, fun i ↦ ?_⟩
            · simp only [LinearEquiv.apply_symm_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
              linarith [hdiv_add i]
            · simp only [LinearEquiv.apply_symm_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
                Nat.cast_mul]
              have h1 := Int.mul_le_mul_of_nonneg_right (hl i).1 hN0.le
              have h2 := Int.mul_le_mul_of_nonneg_right
                (show (l i).1 ≤ (q : ℤ) - 1 by have := (hl i).2; omega) hN0.le
              exact ⟨by linarith [hr₀_ge i], by linarith [hr₀_lt i]⟩⟩
        invFun := fun ⟨x, hx⟩ i ↦
          ⟨(B.repr x i - r₀ i) / (N : ℤ), by
            rw [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, mem_integralBox_iff,
              Ideal.Quotient.eq, mem_span_natCast_sub_iff K B N] at hx
            obtain ⟨k, hk⟩ := hx.1 i; have hbox := hx.2 i; rw [Nat.cast_mul] at hbox
            have hmul : B.repr x i - r₀ i = (N : ℤ) * (k + q₀ i) := by linarith [hdiv_add i]
            rw [hmul, Int.mul_ediv_cancel_left _ hN0.ne', Finset.mem_Ico]
            by_contra hnot
            rcases show k + q₀ i < -(q : ℤ) ∨ (q : ℤ) ≤ k + q₀ i by omega with hlo | hhi
            · have := Int.mul_le_mul_of_nonneg_left (show k + q₀ i ≤ -(q : ℤ) - 1 by omega) hN0.le
              linarith [hr₀_lt i, hbox.1]
            · have := Int.mul_le_mul_of_nonneg_left hhi hN0.le; linarith [hr₀_ge i, hbox.2]⟩
        left_inv := fun l ↦ funext fun i ↦ Subtype.ext <| by
          dsimp only; rw [LinearEquiv.apply_symm_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
            add_sub_cancel_left, Int.mul_ediv_cancel _ hN0.ne']
        right_inv := fun ⟨x, hx⟩ ↦ by
          rw [Set.mem_inter_iff, Set.mem_ofPred_eq, Ideal.Quotient.eq,
            mem_span_natCast_sub_iff K B N] at hx
          apply Subtype.ext; apply B.repr.injective; ext i; dsimp only
          rw [LinearEquiv.apply_symm_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
          obtain ⟨k, hk⟩ := hx.1 i
          have hmul : B.repr x i - r₀ i = (N : ℤ) * (k + q₀ i) := by linarith [hdiv_add i]
          rw [hmul, Int.mul_ediv_cancel_left _ hN0.ne']; linarith [hdiv_add i] }
    rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_pi, Finset.prod_const,
      Finset.card_univ]
    have hIco : Nat.card ↥(Finset.Ico (-(q : ℤ)) q) = 2 * q := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Ico]; omega
    have hdim : Fintype.card ι = Module.finrank ℚ K := by
      rw [← Module.finrank_eq_card_basis B, NumberField.RingOfIntegers.rank K]
    rw [hIco, hdim]
  let fiber := fun v : V ↦
    {x : 𝓞 K | Ideal.Quotient.mk IN x = w v} ∩ (integralBox B (q * N) : Set (𝓞 K))
  let eV : (∀ v : V, ↥(fiber v)) ≃
      ↥(modNProj K V r S ⁻¹' {w} ∩ (tupleBox B V (q * N) : Set (V → 𝓞 K))) :=
    { toFun := fun g ↦ ⟨fun v ↦ (g v).1, by
        rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe,
          mem_tupleBox_iff]; exact ⟨funext fun v ↦ (g v).2.1, fun v ↦ (g v).2.2⟩⟩
      invFun := fun ⟨z, hz⟩ v ↦ ⟨z v, by
        rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe,
          mem_tupleBox_iff] at hz; exact ⟨congrFun hz.1 v, hz.2 v⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr eV.symm, Nat.card_pi]
  simp_rw [fun v ↦ (Nat.card_coe_set_eq (fiber v)).trans (hcoord (w v)),
    Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm (Module.finrank ℚ K)]

private lemma card_fiber_addMonoidHom {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Surjective f) (y : B) :
    (f ⁻¹' {y}).ncard * Nat.card B = Nat.card A := by
  classical
  obtain ⟨x₀, rfl⟩ := hf y
  have hbij : (f ⁻¹' {f x₀}).ncard = Nat.card f.ker := by
    let e : ↥(f ⁻¹' {f x₀}) ≃ ↥f.ker :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x - x₀, by
          rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
          rw [AddMonoidHom.mem_ker, map_sub, hx, sub_self]⟩
        invFun := fun ⟨k, hk⟩ ↦ ⟨k + x₀, by
          rw [Set.mem_preimage, Set.mem_singleton_iff, map_add,
            AddMonoidHom.mem_ker.mp hk, zero_add]⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (sub_add_cancel x x₀)
        right_inv := fun ⟨k, _⟩ ↦ Subtype.ext (add_sub_cancel_right k x₀) }
    rw [← Nat.card_coe_set_eq, Nat.card_congr e]
  choose sec hsec using hf
  let eA : (B × ↥f.ker) ≃ A :=
    { toFun := fun p ↦ sec p.1 + p.2.1
      invFun := fun a ↦ (f a, ⟨a - sec (f a), by
        rw [AddMonoidHom.mem_ker, map_sub, hsec, sub_self]⟩)
      left_inv := fun ⟨b, k, hk⟩ ↦ by
        have hfb : f (sec b + k) = b := by
          rw [map_add, hsec, AddMonoidHom.mem_ker.mp hk, add_zero]
        ext
        · exact hfb
        · dsimp only [Subtype.coe_eta]; rw [hfb]; abel
      right_inv := fun a ↦ add_sub_cancel _ _ }
  rw [hbij, Nat.card_congr eA.symm, Nat.card_prod, mul_comm]

private lemma natCard_quotient_prodPrimePow {S : Finset ℕ} (r : ℕ) :
    Nat.card (𝓞 K ⧸ Ideal.span ({((prodPrimePow S r : ℕ) : 𝓞 K)} : Set (𝓞 K))) =
      ∏ p ∈ S, (p ^ r) ^ Module.finrank ℚ K := by
  rw [← Ideal.absNorm_eq_natCard, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank K,
    prodPrimePow_def, ← Finset.prod_pow]

private lemma natCard_pi_primesAboveFinset {S : Finset ℕ} (r : ℕ) :
    Nat.card (∀ 𝔭 : primesAboveFinset K S, 𝓞 K ⧸ 𝔭.1.asIdeal ^ r) =
      ∏ p ∈ S, p ^ (r * ∑ 𝔭 ∈ NumberField.primesOverNat K p,
        NumberField.inertiaDegNat K p 𝔭) := by
  classical
  rw [Nat.card_pi]
  let g : HeightOneSpectrum (𝓞 K) → ℕ := fun 𝔭 ↦ Ideal.absNorm (𝔭.asIdeal ^ r)
  have hterm : ∀ 𝔭 : primesAboveFinset K S, Nat.card (𝓞 K ⧸ 𝔭.1.asIdeal ^ r) = g 𝔭.1 :=
    fun 𝔭 ↦ by dsimp only [g]; rw [Ideal.absNorm_eq_natCard]
  simp_rw [hterm]; rw [Finset.prod_coe_sort (primesAboveFinset K S) g]
  have hbi : primesAboveFinset K S = S.biUnion (NumberField.primesOverNat K) := by ext; simp
  rw [hbi, Finset.prod_biUnion (fun p _ q _ hpq ↦ disjoint_primesOverNat K hpq)]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have h𝔭 : ∀ 𝔭 ∈ NumberField.primesOverNat K p,
      g 𝔭 = p ^ (r * NumberField.inertiaDegNat K p 𝔭) := fun 𝔭 h𝔭mem ↦ by
    dsimp only [g]
    rw [map_pow, NumberField.absNorm_eq_pow_inertiaDegNat h𝔭mem, ← pow_mul, mul_comm]
  rw [Finset.prod_congr rfl h𝔭, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

private lemma natCard_psiMap_fiber {V : Type*} [Fintype V] {r : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime)
    (y : V → ∀ 𝔭 : primesAboveFinset K S, 𝓞 K ⧸ 𝔭.1.asIdeal ^ r) :
    (psiMap K V r S ⁻¹' {y}).ncard =
      ∏ p ∈ S, (p ^ (r * (Module.finrank ℚ K -
        ∑ 𝔭 ∈ NumberField.primesOverNat K p, NumberField.inertiaDegNat K p 𝔭))) ^
        Fintype.card V := by
  let QN := 𝓞 K ⧸ Ideal.span ({((prodPrimePow S r : ℕ) : 𝓞 K)} : Set (𝓞 K))
  let Q𝔭 := ∀ 𝔭 : primesAboveFinset K S, 𝓞 K ⧸ 𝔭.1.asIdeal ^ r
  have hmul := card_fiber_addMonoidHom (psiMap K V r S) (psiMap_surjective K V r S) y
  have hB : Nat.card (V → Q𝔭) =
      ∏ p ∈ S, (p ^ (r * ∑ 𝔭 ∈ NumberField.primesOverNat K p,
        NumberField.inertiaDegNat K p 𝔭)) ^ Fintype.card V := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := V), natCard_pi_primesAboveFinset K r,
      ← Finset.prod_pow]
  have hA : Nat.card (V → QN) =
      (∏ p ∈ S, (p ^ (r * (Module.finrank ℚ K -
        ∑ 𝔭 ∈ NumberField.primesOverNat K p, NumberField.inertiaDegNat K p 𝔭))) ^
          Fintype.card V) * Nat.card (V → Q𝔭) := by
    rw [hB, Nat.card_fun, Nat.card_eq_fintype_card (α := V), natCard_quotient_prodPrimePow K r,
      ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hle := sum_inertiaDegNat_le_finrank K (hS p hp)
    rw [← mul_pow, ← pow_add, ← mul_add, Nat.sub_add_cancel hle]
    simp only [← pow_mul, mul_assoc]
  rw [hA] at hmul
  exact Nat.mul_right_cancel
    (by rw [hB]; exact Finset.prod_pos fun p hp ↦ pow_pos (pow_pos (hS p hp).pos _) _) hmul

/-- Exact cardinality of `relRPrimeOverSet K H r S ∩ tupleBox B V (q * prodPrimePow S r)`:
`(2 * q) ^ (|V| * [K : ℚ]) * (∏ p ∈ S, p ^ (r * (n - D_p)) ^ |V|) *
∏ p ∈ S, ∏ 𝔭 ∣ (p), ∑ k ≤ |V|, i_k(H) * (N(𝔭^r) - 1) ^ (|V| - k)`. -/
theorem ncard_relRPrimeOverSet_inter_tupleBox_mul_prodPrimePow {ι : Type*} [Fintype ι]
    (B : Module.Basis ι ℤ (𝓞 K)) {j : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph j V) (r : ℕ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (q : ℕ) :
    (relRPrimeOverSet K H r S ∩ ↑(tupleBox B V (q * prodPrimePow S r))).ncard =
      (2 * q) ^ (Fintype.card V * Module.finrank ℚ K) *
        (∏ p ∈ S, (p ^ (r * (Module.finrank ℚ K -
          ∑ 𝔭 ∈ NumberField.primesOverNat K p, NumberField.inertiaDegNat K p 𝔭))) ^
            Fintype.card V) *
        (∏ p ∈ S, ∏ 𝔭 ∈ NumberField.primesOverNat K p,
          ∑ k ∈ Finset.Iic (Fintype.card V),
            UniformHypergraph.indepSetCount H k *
              (Ideal.absNorm (𝔭.asIdeal ^ r) - 1) ^ (Fintype.card V - k)) := by
  classical
  let N := prodPrimePow S r
  let QN := 𝓞 K ⧸ Ideal.span ({((N : ℕ) : 𝓞 K)} : Set (𝓞 K))
  let Good : Set (V → ∀ 𝔭 : primesAboveFinset K S, 𝓞 K ⧸ 𝔭.1.asIdeal ^ r) :=
    {y | ∀ 𝔭 : primesAboveFinset K S, (fun v ↦ y v 𝔭) ∈
      ⋃ k ∈ Finset.Iic (Fintype.card V),
        UniformHypergraph.zeroIndepTupleSet H (𝓞 K ⧸ 𝔭.1.asIdeal ^ r) k}
  have hGood_ncard :
      Good.ncard = ∏ p ∈ S, ∏ 𝔭 ∈ NumberField.primesOverNat K p,
        ∑ k ∈ Finset.Iic (Fintype.card V), UniformHypergraph.indepSetCount H k *
          (Ideal.absNorm (𝔭.asIdeal ^ r) - 1) ^ (Fintype.card V - k) := by
    let e : ↥Good ≃ ∀ 𝔭 : primesAboveFinset K S,
        ↥(⋃ k ∈ Finset.Iic (Fintype.card V),
          UniformHypergraph.zeroIndepTupleSet H (𝓞 K ⧸ 𝔭.1.asIdeal ^ r) k) :=
      { toFun := fun ⟨y, hy⟩ 𝔭 ↦ ⟨fun v ↦ y v 𝔭, hy 𝔭⟩
        invFun := fun f ↦ ⟨fun v ↦ fun 𝔭 ↦ (f 𝔭).1 v, fun 𝔭 ↦ (f 𝔭).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let g : HeightOneSpectrum (𝓞 K) → ℕ := fun 𝔭 ↦
      ∑ k ∈ Finset.Iic (Fintype.card V), UniformHypergraph.indepSetCount H k *
        (Ideal.absNorm (𝔭.asIdeal ^ r) - 1) ^ (Fintype.card V - k)
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_pi]
    have hfac : ∀ 𝔭 : primesAboveFinset K S,
        Nat.card ↥(⋃ k ∈ Finset.Iic (Fintype.card V),
          UniformHypergraph.zeroIndepTupleSet H (𝓞 K ⧸ 𝔭.1.asIdeal ^ r) k) = g 𝔭.1 := by
      intro 𝔭; obtain ⟨p, hpS, hp𝔭⟩ := mem_primesAboveFinset_iff.mp 𝔭.2
      have _ : Finite (𝓞 K ⧸ 𝔭.1.asIdeal ^ r) := Nat.finite_of_card_ne_zero (by
        rw [NumberField.natCard_quotient_pow_eq_pow_inertiaDegNat hp𝔭 r]
        exact (pow_pos (pow_pos (hS p hpS).pos _) r).ne')
      dsimp only [g]
      rw [UniformHypergraph.natCard_biUnion_zeroIndepTupleSet, Ideal.absNorm_eq_natCard]
    simp_rw [hfac]; rw [Finset.prod_coe_sort (primesAboveFinset K S) g]
    have hbi : primesAboveFinset K S = S.biUnion (NumberField.primesOverNat K) := by ext; simp
    rw [hbi, Finset.prod_biUnion (fun p _ q _ hpq ↦ disjoint_primesOverNat K hpq)]
  have _ : Finite QN := Nat.finite_of_card_ne_zero (by
    rw [natCard_quotient_prodPrimePow K r]
    exact (Finset.prod_pos fun p hp ↦ pow_pos (pow_pos (hS p hp).pos r) _).ne')
  let _ : Fintype (V → QN) := Fintype.ofFinite _
  let J : Finset (V → QN) := (psiMap K V r S ⁻¹' Good).toFinset
  have hE : relRPrimeOverSet K H r S ∩ ↑(tupleBox B V (q * N)) =
      (tupleBox B V (q * N) |>.filter fun z ↦ modNProj K V r S z ∈ J : Finset (V → 𝓞 K)) := by
    ext z
    rw [Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff, Finset.mem_coe,
      relRPrimeOverSet_eq_preimage_piProj, Set.mem_preimage, Set.mem_toFinset, Set.mem_preimage,
      ← psiMap_comp_modNProj, AddMonoidHom.coe_comp, Function.comp_apply]
    exact and_comm
  have hfib1 : ∀ w ∈ J, (tupleBox B V (q * N) |>.filter fun z ↦ modNProj K V r S z = w).card =
      (2 * q) ^ (Fintype.card V * Module.finrank ℚ K) := fun w _ ↦ by
    have heq :
        (tupleBox B V (q * N) |>.filter fun z ↦ modNProj K V r S z = w : Finset (V → 𝓞 K)) =
        (modNProj K V r S ⁻¹' {w} ∩ ↑(tupleBox B V (q * N))).toFinset := by ext z; simp [and_comm]
    rw [heq, ← Set.ncard_coe_finset, Set.coe_toFinset]
    exact ncard_fiber_modNProj_tupleBox K B hS w
  have _ : Finite (V → ∀ 𝔭 : primesAboveFinset K S, 𝓞 K ⧸ 𝔭.1.asIdeal ^ r) := by
    have _ : Finite (∀ 𝔭 : primesAboveFinset K S, 𝓞 K ⧸ 𝔭.1.asIdeal ^ r) :=
      Nat.finite_of_card_ne_zero (by
        rw [natCard_pi_primesAboveFinset K r]
        exact (Finset.prod_pos fun p hp ↦ pow_pos (hS p hp).pos _).ne')
    infer_instance
  let _ : Fintype (V → ∀ 𝔭 : primesAboveFinset K S, 𝓞 K ⧸ 𝔭.1.asIdeal ^ r) := Fintype.ofFinite _
  have hJ_card : J.card =
      (∏ p ∈ S, (p ^ (r * (Module.finrank ℚ K -
        ∑ 𝔭 ∈ NumberField.primesOverNat K p, NumberField.inertiaDegNat K p 𝔭))) ^
          Fintype.card V) * Good.ncard := by
    have hJeq : J = Finset.univ.filter fun w : V → QN ↦ psiMap K V r S w ∈ Good.toFinset := by
      ext w; simp [J]
    have hfib2 : ∀ y ∈ Good.toFinset,
        (Finset.univ.filter fun w : V → QN ↦ psiMap K V r S w = y).card =
          ∏ p ∈ S, (p ^ (r * (Module.finrank ℚ K -
            ∑ 𝔭 ∈ NumberField.primesOverNat K p, NumberField.inertiaDegNat K p 𝔭))) ^
              Fintype.card V := fun y _ ↦ by
      have heq : Finset.univ.filter (fun w : V → QN ↦ psiMap K V r S w = y) =
          (psiMap K V r S ⁻¹' {y}).toFinset := by ext w; simp
      rw [heq, ← Set.ncard_coe_finset, Set.coe_toFinset]; exact natCard_psiMap_fiber K hS y
    rw [hJeq, ← Finset.sum_card_fiberwise_eq_card_filter, Finset.sum_congr rfl hfib2,
      Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset, Set.coe_toFinset, mul_comm]
  rw [hE, Set.ncard_coe_finset, ← Finset.sum_card_fiberwise_eq_card_filter,
    Finset.sum_congr rfl hfib1, Finset.sum_const, smul_eq_mul, hJ_card, hGood_ncard]
  ring

/-- Normalized real density ratio of `relRPrimeOverSet K H r S` at box sizes `M = q * N`
(`1 ≤ q`), where `N = prodPrimePow S r`. -/
theorem ncard_relRPrimeOverSet_inter_tupleBox_mul_prodPrimePow_div {ι : Type*} [Fintype ι]
    (B : Module.Basis ι ℤ (𝓞 K)) {j : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph j V) (r : ℕ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {q : ℕ} (hq : 1 ≤ q) :
    ((relRPrimeOverSet K H r S ∩ ↑(tupleBox B V (q * prodPrimePow S r))).ncard : ℝ) /
        ((tupleBox B V (q * prodPrimePow S r)).card : ℝ) =
      ∏ 𝔭 ∈ primesAboveFinset K S,
        UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)) := by
  classical
  let N := prodPrimePow S r
  let n := Module.finrank ℚ K
  let m := Fintype.card V
  let D := fun p ↦ ∑ 𝔭 ∈ NumberField.primesOverNat K p, NumberField.inertiaDegNat K p 𝔭
  have hN1 : 1 ≤ N := prodPrimePow_pos hS r
  have hbi : primesAboveFinset K S = S.biUnion (NumberField.primesOverNat K) := by ext; simp
  have hprod_factor :
      (∏ 𝔭 ∈ primesAboveFinset K S, ((Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) ^ m *
          UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)))) =
        ∏ p ∈ S, ∏ 𝔭 ∈ NumberField.primesOverNat K p,
          ((∑ k ∈ Finset.Iic m, UniformHypergraph.indepSetCount H k *
            (Ideal.absNorm (𝔭.asIdeal ^ r) - 1) ^ (m - k) : ℕ) : ℝ) := by
    rw [hbi, Finset.prod_biUnion (fun p _ q _ hpq ↦ disjoint_primesOverNat K hpq)]
    refine Finset.prod_congr rfl fun p hp ↦ Finset.prod_congr rfl fun 𝔭 h𝔭 ↦ ?_
    have hp_pos : 0 < p := (hS p hp).pos
    have _ : Finite (𝓞 K ⧸ 𝔭.asIdeal ^ r) := Nat.finite_of_card_ne_zero (by
      rw [NumberField.natCard_quotient_pow_eq_pow_inertiaDegNat h𝔭 r]
      exact (pow_pos (pow_pos hp_pos _) r).ne')
    have hloc := UniformHypergraph.natCard_biUnion_zeroIndepTupleSet_div H (𝓞 K ⧸ 𝔭.asIdeal ^ r)
    rw [UniformHypergraph.natCard_biUnion_zeroIndepTupleSet, ← Ideal.absNorm_eq_natCard] at hloc
    have hnorm_pos : (0 : ℝ) < (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) := by
      rw [map_pow, NumberField.absNorm_eq_pow_inertiaDegNat h𝔭]; positivity
    rw [← hloc, mul_div_cancel₀ _ (pow_pos hnorm_pos m).ne']
  have hsplit_norm :
      (∏ 𝔭 ∈ primesAboveFinset K S, (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) ^ m) *
          (∏ p ∈ S, ((p ^ (r * (n - D p))) ^ m : ℝ)) = (N : ℝ) ^ (m * n) := by
    have hfirst : (∏ 𝔭 ∈ primesAboveFinset K S, (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) ^ m) =
        ∏ p ∈ S, ((p ^ (r * D p)) ^ m : ℝ) := by
      rw [hbi, Finset.prod_biUnion (fun p _ q _ hpq ↦ disjoint_primesOverNat K hpq)]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have h𝔭 : ∀ 𝔭 ∈ NumberField.primesOverNat K p, (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) ^ m =
          ((p : ℝ) ^ (r * NumberField.inertiaDegNat K p 𝔭)) ^ m := fun 𝔭 h𝔭mem ↦ by
        rw [map_pow, NumberField.absNorm_eq_pow_inertiaDegNat h𝔭mem, ← pow_mul,
          mul_comm (NumberField.inertiaDegNat K p 𝔭) r]
        push_cast; rfl
      rw [Finset.prod_congr rfl h𝔭, Finset.prod_pow, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
    rw [hfirst, ← Finset.prod_mul_distrib]
    have hprod_eq : ∏ p ∈ S, ((p : ℝ) ^ (r * D p)) ^ m * ((p ^ (r * (n - D p))) ^ m : ℝ) =
        ∏ p ∈ S, ((p : ℝ) ^ r) ^ (m * n) := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hle : D p ≤ n := sum_inertiaDegNat_le_finrank K (hS p hp)
      rw [← mul_pow, ← pow_add, ← mul_add, Nat.add_sub_of_le hle, ← pow_mul, ← pow_mul,
        mul_assoc, mul_comm n m]
    rw [hprod_eq, Finset.prod_pow]; congr 1; simp [N, prodPrimePow_def]
  rw [ncard_relRPrimeOverSet_inter_tupleBox_mul_prodPrimePow K B H r hS q, card_tupleBox]
  push_cast
  have hcast_in :
      ∏ p ∈ S, ∏ 𝔭 ∈ NumberField.primesOverNat K p,
          ((∑ k ∈ Finset.Iic m, UniformHypergraph.indepSetCount H k *
            (Ideal.absNorm (𝔭.asIdeal ^ r) - 1) ^ (m - k) : ℕ) : ℝ) =
        ∏ p ∈ S, ∏ 𝔭 ∈ NumberField.primesOverNat K p,
          ∑ k ∈ Finset.Iic m, (UniformHypergraph.indepSetCount H k : ℝ) *
            ((Ideal.absNorm (𝔭.asIdeal ^ r) - 1 : ℕ) : ℝ) ^ (m - k) := by
    refine Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by push_cast; rfl
  rw [← hcast_in, ← hprod_factor, Finset.prod_mul_distrib]
  have hmul_den :
      ((2 * (q : ℝ)) ^ (m * n) * (∏ p ∈ S, ((p : ℝ) ^ (r * (n - D p))) ^ m) *
          ((∏ 𝔭 ∈ primesAboveFinset K S, (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) ^ m) *
            ∏ 𝔭 ∈ primesAboveFinset K S,
              UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)))) /
        (2 * ((q : ℝ) * (N : ℝ))) ^ (m * n) =
      ∏ 𝔭 ∈ primesAboveFinset K S,
        UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)) := by
    have hrew : (2 * (q : ℝ)) ^ (m * n) * (∏ p ∈ S, ((p : ℝ) ^ (r * (n - D p))) ^ m) *
        ((∏ 𝔭 ∈ primesAboveFinset K S, (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) ^ m) *
          ∏ 𝔭 ∈ primesAboveFinset K S,
            UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ))) =
        (2 * ((q : ℝ) * (N : ℝ))) ^ (m * n) *
          ∏ 𝔭 ∈ primesAboveFinset K S,
            UniformHypergraph.localEulerFactor H (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)) := by
      calc
        _ = (2 * (q : ℝ)) ^ (m * n) *
              ((∏ 𝔭 ∈ primesAboveFinset K S, (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ) ^ m) *
                (∏ p ∈ S, ((p : ℝ) ^ (r * (n - D p))) ^ m)) *
              ∏ 𝔭 ∈ primesAboveFinset K S,
                UniformHypergraph.localEulerFactor H
                  (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)) := by
              ring
        _ = (2 * (q : ℝ)) ^ (m * n) * (N : ℝ) ^ (m * n) *
              ∏ 𝔭 ∈ primesAboveFinset K S,
                UniformHypergraph.localEulerFactor H
                  (1 / (Ideal.absNorm (𝔭.asIdeal ^ r) : ℝ)) := by
              rw [hsplit_norm]
        _ = _ := by rw [← mul_pow, mul_assoc]
    rw [hrew, mul_div_cancel_left₀]
    have hq0 : 0 < q := hq; positivity
  simpa [n, m, D, N] using hmul_den

end CRTAndProp23

/-! ### Ideal norm and box lattice bounds -/

section IdealLatticeBounds

variable (K : Type*) [Field K] [NumberField K]

private lemma normAtPlace_le_two_mul_coordBound {x : K} {A : ℝ}
    (hx : ∀ j : mixedEmbedding.index K,
      |(mixedEmbedding.stdBasis K).repr (mixedEmbedding K x) j| ≤ A)
    (w : InfinitePlace K) :
    mixedEmbedding.normAtPlace w (mixedEmbedding K x) ≤ 2 * A := by
  obtain hw | hw := w.isReal_or_isComplex
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hw, Real.norm_eq_abs,
      ← mixedEmbedding.stdBasis_apply_isReal (mixedEmbedding K x) ⟨w, hw⟩]
    exact (hx (Sum.inl ⟨w, hw⟩)).trans (by
      have h0 := abs_nonneg
        ((mixedEmbedding.stdBasis K).repr (mixedEmbedding K x) (Sum.inl ⟨w, hw⟩))
      linarith [hx (Sum.inl ⟨w, hw⟩)])
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex hw]
    have hre : |((mixedEmbedding K x).2 ⟨w, hw⟩).re| ≤ A := by
      rw [← mixedEmbedding.stdBasis_apply_isComplex_fst]; exact hx _
    have him : |((mixedEmbedding K x).2 ⟨w, hw⟩).im| ≤ A := by
      rw [← mixedEmbedding.stdBasis_apply_isComplex_snd]; exact hx _
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

private lemma exists_stdBasis_coord_gt_of_mem_ideal_ne_zero {I : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    {x y : 𝓞 K} (hxI : x ∈ I) (hyI : y ∈ I) (hne : x ≠ y) :
    ∃ j : mixedEmbedding.index K,
      (Ideal.absNorm I : ℝ) ^ (1 / (Module.finrank ℚ K : ℝ)) / 3 <
        |(mixedEmbedding.stdBasis K).repr (mixedEmbedding K ((x - y : 𝓞 K) : K)) j| := by
  have hnorm_ne : Algebra.norm ℤ (x - y) ≠ 0 := fun h0 ↦ sub_ne_zero.mpr hne <|
    RingOfIntegers.coe_injective (Algebra.norm_eq_zero_iff.mp (by
      rw [← Algebra.coe_norm_int (x - y), h0, Int.cast_zero]))
  have hNI_le : (Ideal.absNorm I : ℝ) ≤ |Algebra.norm ℚ ((x - y : 𝓞 K) : K)| := by
    have hle : Ideal.absNorm I ≤ (Algebra.norm ℤ (x - y)).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hnorm_ne)
        (Int.natCast_dvd.mp (Ideal.absNorm_dvd_norm_of_mem (I.sub_mem hxI hyI)))
    have h1 : ((Algebra.norm ℤ (x - y)).natAbs : ℝ) = |(Algebra.norm ℤ (x - y) : ℝ)| := by
      simp [Int.cast_abs]
    have hnorm : ((Algebra.norm ℤ (x - y)).natAbs : ℝ) =
        |Algebra.norm ℚ ((x - y : 𝓞 K) : K)| := by
      rw [h1, ← Rat.cast_intCast, Algebra.coe_norm_int, Rat.cast_abs]
    exact hnorm ▸ (Nat.cast_le (α := ℝ)).mpr hle
  rw [← InfinitePlace.prod_eq_abs_norm] at hNI_le
  obtain ⟨w₀, _, hw₀_max⟩ := Finset.exists_max_image Finset.univ
    (fun w : InfinitePlace K ↦ w ((x - y : 𝓞 K) : K)) Finset.univ_nonempty
  have hpow_le : (Ideal.absNorm I : ℝ) ≤ (w₀ ((x - y : 𝓞 K) : K)) ^ Module.finrank ℚ K := by
    refine hNI_le.trans ((Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (apply_nonneg w _) _)
      fun w _ ↦ pow_le_pow_left₀ (apply_nonneg w _)
        (hw₀_max w (Finset.mem_univ w)) _).trans_eq ?_)
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hn_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hw₀_ge : (Ideal.absNorm I : ℝ) ^ (1 / (Module.finrank ℚ K : ℝ)) ≤
      w₀ ((x - y : 𝓞 K) : K) := by
    have hrpow : ((w₀ ((x - y : 𝓞 K) : K)) ^ Module.finrank ℚ K) ^
        (1 / (Module.finrank ℚ K : ℝ)) = w₀ ((x - y : 𝓞 K) : K) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (apply_nonneg w₀ _), mul_one_div_cancel hn_pos.ne',
        Real.rpow_one]
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hpow_le (by positivity)).trans_eq hrpow
  have hNI_pos : 0 < Ideal.absNorm I :=
    Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  have hδ_pos : 0 < (Ideal.absNorm I : ℝ) ^ (1 / (Module.finrank ℚ K : ℝ)) / 3 := by positivity
  obtain hw₀ | hw₀ := w₀.isReal_or_isComplex
  · refine ⟨Sum.inl ⟨w₀, hw₀⟩, ?_⟩
    rw [mixedEmbedding.stdBasis_apply_isReal, ← Real.norm_eq_abs,
      ← mixedEmbedding.normAtPlace_apply_of_isReal hw₀, mixedEmbedding.normAtPlace_apply]
    linarith
  · have hsum : (Ideal.absNorm I : ℝ) ^ (1 / (Module.finrank ℚ K : ℝ)) ≤
        |((mixedEmbedding K ((x - y : 𝓞 K) : K)).2 ⟨w₀, hw₀⟩).re| +
          |((mixedEmbedding K ((x - y : 𝓞 K) : K)).2 ⟨w₀, hw₀⟩).im| := by
      refine hw₀_ge.trans ?_
      rw [← mixedEmbedding.normAtPlace_apply, mixedEmbedding.normAtPlace_apply_of_isComplex hw₀]
      exact Complex.norm_le_abs_re_add_abs_im _
    by_cases hre : (Ideal.absNorm I : ℝ) ^ (1 / (Module.finrank ℚ K : ℝ)) / 3 <
        |(mixedEmbedding.stdBasis K).repr (mixedEmbedding K ((x - y : 𝓞 K) : K))
          (Sum.inr ⟨⟨w₀, hw₀⟩, 0⟩)|
    · exact ⟨Sum.inr ⟨⟨w₀, hw₀⟩, 0⟩, hre⟩
    · refine ⟨Sum.inr ⟨⟨w₀, hw₀⟩, 1⟩, ?_⟩
      simp only [mixedEmbedding.stdBasis_apply_isComplex_fst,
        mixedEmbedding.stdBasis_apply_isComplex_snd] at hre ⊢
      linarith

/-- **Box norm bound and ideal-in-box lattice bound**: for any integral basis `B` of `𝓞 K`,
there exist constants `C₁, C₂ > 0` (depending only on `K` and `B`) such that
1. every `x ∈ integralBox B M` satisfies `(Algebra.norm ℤ x).natAbs ≤ C₁ * M ^ [K : ℚ]`, and
2. for every `M ≥ 1` and nonzero ideal `I` with `I.absNorm ≤ C₁ * M ^ [K : ℚ]`,
   `|I ∩ integralBox B M| ≤ C₂ * M ^ [K : ℚ] / I.absNorm`. -/
theorem exists_ideal_inter_integralBox_card_le {ι : Type*} [Fintype ι]
    (B : Module.Basis ι ℤ (𝓞 K)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      (∀ (M : ℕ) (x : 𝓞 K), x ∈ integralBox B M →
        ((Algebra.norm ℤ x).natAbs : ℝ) ≤ C₁ * (M : ℝ) ^ Module.finrank ℚ K) ∧
      (∀ (M : ℕ) (I : Ideal (𝓞 K)), 1 ≤ M → I ≠ ⊥ →
        (Ideal.absNorm I : ℝ) ≤ C₁ * (M : ℝ) ^ Module.finrank ℚ K →
        (((I : Set (𝓞 K)) ∩ ↑(integralBox B M)).ncard : ℝ) ≤
          C₂ * (M : ℝ) ^ Module.finrank ℚ K / (Ideal.absNorm I : ℝ)) := by
  classical
  let n := Module.finrank ℚ K
  let KB : ℝ := 1 + ∑ i : ι, ∑ j : mixedEmbedding.index K,
    |(mixedEmbedding.stdBasis K).repr (mixedEmbedding K ((B i : 𝓞 K) : K)) j|
  have hKB : 1 ≤ KB := by
    have h0 : 0 ≤ ∑ i : ι, ∑ j : mixedEmbedding.index K,
        |(mixedEmbedding.stdBasis K).repr (mixedEmbedding K ((B i : 𝓞 K) : K)) j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hcoord : ∀ (M : ℕ) (x : 𝓞 K), x ∈ integralBox B M → ∀ j : mixedEmbedding.index K,
      |(mixedEmbedding.stdBasis K).repr (mixedEmbedding K (x : K)) j| ≤ KB * (M : ℝ) := by
    intro M x hx j
    have hx_eq : (x : K) = ∑ i : ι, (B.repr x i : ℤ) • ((B i : 𝓞 K) : K) := by
      have hxO : x = ∑ i : ι, (B.repr x i : ℤ) • B i := (B.sum_repr x).symm
      calc (x : K) = (algebraMap (𝓞 K) K) (∑ i : ι, (B.repr x i : ℤ) • B i) := by rw [← hxO]
        _ = ∑ i : ι, (B.repr x i : ℤ) • ((B i : 𝓞 K) : K) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_zsmul]
    have hterm_map (i : ι) :
        (mixedEmbedding.stdBasis K).repr
          (mixedEmbedding K ((B.repr x i : ℤ) • ((B i : 𝓞 K) : K))) =
        (B.repr x i : ℝ) •
          (mixedEmbedding.stdBasis K).repr (mixedEmbedding K ((B i : 𝓞 K) : K)) := by
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, map_smul]
    have hmap : (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (x : K)) j =
        ∑ i : ι, (B.repr x i : ℝ) *
          (mixedEmbedding.stdBasis K).repr (mixedEmbedding K ((B i : 𝓞 K) : K)) j := by
      rw [hx_eq, map_sum, map_sum]; simp_rw [hterm_map]; simp
    rw [hmap]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i ∈ (Finset.univ : Finset ι),
        |(B.repr x i : ℝ) *
          (mixedEmbedding.stdBasis K).repr (mixedEmbedding K ((B i : 𝓞 K) : K)) j| ≤
          (M : ℝ) * ∑ j' : mixedEmbedding.index K,
            |(mixedEmbedding.stdBasis K).repr (mixedEmbedding K ((B i : 𝓞 K) : K)) j'| := by
      intro i _; rw [abs_mul]
      have hi := mem_integralBox_iff.mp hx i
      have hM : |(B.repr x i : ℝ)| ≤ (M : ℝ) :=
        abs_le.mpr ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2.le⟩
      have hj' : |(mixedEmbedding.stdBasis K).repr (mixedEmbedding K ((B i : 𝓞 K) : K)) j| ≤
          ∑ j' : mixedEmbedding.index K,
            |(mixedEmbedding.stdBasis K).repr (mixedEmbedding K ((B i : 𝓞 K) : K)) j'| :=
        Finset.single_le_sum (f := fun j' ↦
          |(mixedEmbedding.stdBasis K).repr (mixedEmbedding K ((B i : 𝓞 K) : K)) j'|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
      exact mul_le_mul hM hj' (abs_nonneg _) (Nat.cast_nonneg M)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg M)
  let C₁ : ℝ := (2 * KB) ^ n
  let C₂ : ℝ := (6 * KB + 3 * C₁ ^ (1 / (n : ℝ))) ^ n
  refine ⟨C₁, C₂, pow_pos (by positivity) n, pow_pos (by positivity) n, ?_, ?_⟩
  · intro M x hx
    have hnorm : ((Algebra.norm ℤ x).natAbs : ℝ) = |Algebra.norm ℚ (x : K)| := by
      have h1 : ((Algebra.norm ℤ x).natAbs : ℝ) = |(Algebra.norm ℤ x : ℝ)| := by
        simp [Int.cast_abs]
      rw [h1, ← Rat.cast_intCast, Algebra.coe_norm_int, Rat.cast_abs]
    rw [hnorm, ← InfinitePlace.prod_eq_abs_norm]
    have hw : ∀ w ∈ (Finset.univ : Finset (InfinitePlace K)),
        (w (x : K)) ^ w.mult ≤ (2 * KB * (M : ℝ)) ^ w.mult := fun w _ ↦ by
      refine pow_le_pow_left₀ (apply_nonneg w _) ?_ _
      rw [← mixedEmbedding.normAtPlace_apply, mul_assoc]
      exact normAtPlace_le_two_mul_coordBound K (hcoord M x hx) w
    refine (Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (apply_nonneg w _) _) hw).trans_eq ?_
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, mul_pow]
  · intro M I hM hI hI_le
    have hNI_pos : (0 : ℝ) < (Ideal.absNorm I : ℝ) := by
      exact_mod_cast Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
    let R : ℝ := (Ideal.absNorm I : ℝ) ^ (1 / (n : ℝ))
    let δ : ℝ := R / 3
    have hR_pos : 0 < R := Real.rpow_pos_of_pos hNI_pos _
    have hδ_pos : 0 < δ := by positivity
    let L : ℕ := ⌈KB * (M : ℝ) / δ⌉₊
    let cell : 𝓞 K → (mixedEmbedding.index K → ℤ) :=
      fun x j ↦ ⌊(mixedEmbedding.stdBasis K).repr (mixedEmbedding K (x : K)) j / δ⌋
    have hinj : Set.InjOn cell ((I : Set (𝓞 K)) ∩ ↑(integralBox B M)) := by
      intro x hx y hy hcell; by_contra hne
      obtain ⟨j, hj⟩ := exists_stdBasis_coord_gt_of_mem_ideal_ne_zero K hI hx.1 hy.1 hne
      have hsub : (mixedEmbedding.stdBasis K).repr (mixedEmbedding K ((x - y : 𝓞 K) : K)) j =
          (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (x : K)) j -
            (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (y : K)) j := by
        rw [show ((x - y : 𝓞 K) : K) = (x : K) - (y : K) from map_sub (algebraMap (𝓞 K) K) x y,
          map_sub, map_sub, Finsupp.coe_sub, Pi.sub_apply]
      have hfl : cell x j = cell y j := congrFun hcell j
      have h1 := Int.floor_le ((mixedEmbedding.stdBasis K).repr (mixedEmbedding K (x : K)) j / δ)
      have h2 := Int.lt_floor_add_one
        ((mixedEmbedding.stdBasis K).repr (mixedEmbedding K (x : K)) j / δ)
      have h3 := Int.floor_le ((mixedEmbedding.stdBasis K).repr (mixedEmbedding K (y : K)) j / δ)
      have h4 := Int.lt_floor_add_one
        ((mixedEmbedding.stdBasis K).repr (mixedEmbedding K (y : K)) j / δ)
      have hlt : |(mixedEmbedding.stdBasis K).repr (mixedEmbedding K (x : K)) j / δ -
          (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (y : K)) j / δ| < 1 := by
        dsimp only [cell] at hfl; rw [hfl] at h1 h2; rw [abs_lt]; constructor <;> linarith
      have hgt : 1 < |(mixedEmbedding.stdBasis K).repr (mixedEmbedding K (x : K)) j / δ -
          (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (y : K)) j / δ| := by
        rw [← sub_div, abs_div, abs_of_pos hδ_pos, one_lt_div hδ_pos, ← hsub]; exact hj
      linarith
    let box : Finset (mixedEmbedding.index K → ℤ) :=
      Fintype.piFinset fun _ ↦ Finset.Icc (-(L : ℤ)) L
    have hmaps : cell '' ((I : Set (𝓞 K)) ∩ ↑(integralBox B M)) ⊆ (box : Set _) := by
      rintro _ ⟨x, hx, rfl⟩
      rw [Finset.mem_coe, Fintype.mem_piFinset]; intro j; rw [Finset.mem_Icc]
      have hdiv_le : |(mixedEmbedding.stdBasis K).repr (mixedEmbedding K (x : K)) j / δ| ≤ L := by
        rw [abs_div, abs_of_pos hδ_pos]
        exact (div_le_div_of_nonneg_right (hcoord M x (Finset.mem_coe.mp hx.2) j)
          hδ_pos.le).trans (Nat.le_ceil _)
      rw [abs_le] at hdiv_le
      exact ⟨Int.le_floor.mpr (by exact_mod_cast hdiv_le.1),
        Int.le_of_lt_add_one (Int.floor_lt.mpr (by push_cast; linarith [hdiv_le.2]))⟩
    have hncard_le : ((I : Set (𝓞 K)) ∩ ↑(integralBox B M)).ncard ≤ box.card := by
      rw [← hinj.ncard_image]
      exact (Set.ncard_le_ncard hmaps).trans (Set.ncard_coe_finset box).le
    have hidx : Fintype.card (mixedEmbedding.index K) = n := by
      rw [← Module.finrank_eq_card_basis (mixedEmbedding.stdBasis K), mixedEmbedding.finrank]
    have hbox_card : box.card = (2 * L + 1) ^ n := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hidx, Int.card_Icc]
      congr 1; omega
    have hL_lt : (L : ℝ) < KB * (M : ℝ) / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hR_le : R ≤ C₁ ^ (1 / (n : ℝ)) * (M : ℝ) := by
      calc R ≤ (C₁ * (M : ℝ) ^ n) ^ (1 / (n : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hI_le (by positivity)
        _ = C₁ ^ (1 / (n : ℝ)) * ((M : ℝ) ^ n) ^ (1 / (n : ℝ)) :=
            Real.mul_rpow (pow_nonneg (by positivity) n) (pow_nonneg hM_pos.le n)
        _ = C₁ ^ (1 / (n : ℝ)) * (M : ℝ) := by
            rw [← Real.rpow_natCast (M : ℝ) n, ← Real.rpow_mul hM_pos.le,
              mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    have hbase : (2 * (L : ℝ) + 1) ≤ (6 * KB + 3 * C₁ ^ (1 / (n : ℝ))) * ((M : ℝ) / R) := by
      have h1 : 1 ≤ C₁ ^ (1 / (n : ℝ)) * ((M : ℝ) / R) := by
        rw [mul_div_assoc', le_div_iff₀ hR_pos, one_mul]; exact hR_le
      have h2 : KB * (M : ℝ) / δ = 3 * KB * ((M : ℝ) / R) := by
        simp only [δ]; field_simp [hR_pos.ne']
      linarith
    have hpow_R : R ^ n = (Ideal.absNorm I : ℝ) := by
      rw [← Real.rpow_natCast R n]; dsimp only [R]
      rw [← Real.rpow_mul hNI_pos.le, one_div_mul_cancel hn_pos.ne', Real.rpow_one]
    calc (((I : Set (𝓞 K)) ∩ ↑(integralBox B M)).ncard : ℝ) ≤ (box.card : ℝ) := by
          exact_mod_cast hncard_le
      _ = (2 * (L : ℝ) + 1) ^ n := by rw [hbox_card]; push_cast; rfl
      _ ≤ ((6 * KB + 3 * C₁ ^ (1 / (n : ℝ))) * ((M : ℝ) / R)) ^ n :=
          pow_le_pow_left₀ (by positivity) hbase n
      _ = C₂ * (M : ℝ) ^ n / (Ideal.absNorm I : ℝ) := by
          rw [mul_pow, div_pow, hpow_R, mul_div_assoc]

end IdealLatticeBounds

section TupleBoxEdgeBounds

variable (K : Type*) [Field K]

/-- For any `j`-element subset `e : Finset V` and nonzero ideal `I`, the number of tuples in
`tupleBox B V M` sending every `v ∈ e` into `I` is
`|(I ∩ integralBox B M)| ^ j * |integralBox B M| ^ (m - j)`. -/
theorem ncard_tupleBox_edge_mem_ideal {ι : Type*} [Fintype ι] (B : Module.Basis ι ℤ (𝓞 K))
    {V : Type*} [Fintype V] (e : Finset V) (I : Ideal (𝓞 K)) (M : ℕ) :
    ({z ∈ (tupleBox B V M : Set (V → 𝓞 K)) | ∀ v ∈ e, z v ∈ I}).ncard =
      ((I : Set (𝓞 K)) ∩ ↑(integralBox B M)).ncard ^ e.card *
        (integralBox B M).card ^ (Fintype.card V - e.card) := by
  classical
  let A : Finset (𝓞 K) := (integralBox B M).filter (· ∈ I)
  have hA_ncard : ((I : Set (𝓞 K)) ∩ ↑(integralBox B M)).ncard = A.card := by
    have heq : (I : Set (𝓞 K)) ∩ ↑(integralBox B M) = (A : Set (𝓞 K)) := by
      ext x; simp [A, and_comm]
    rw [heq, Set.ncard_coe_finset]
  let box : Finset (V → 𝓞 K) := Fintype.piFinset fun v : V ↦ if v ∈ e then A else integralBox B M
  have hbox_eq : {z ∈ (tupleBox B V M : Set (V → 𝓞 K)) | ∀ v ∈ e, z v ∈ I} =
      (box : Set (V → 𝓞 K)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_tupleBox_iff]
    rw [Fintype.mem_piFinset]
    refine ⟨fun ⟨hz, hze⟩ v ↦ ?_, fun hz ↦ ⟨fun v ↦ ?_, fun v hv ↦ ?_⟩⟩
    · split_ifs with hv <;> [exact Finset.mem_filter.mpr ⟨hz v, hze v hv⟩; exact hz v]
    · have hv := hz v; split_ifs at hv <;> [exact (Finset.mem_filter.mp hv).1; exact hv]
    · have hzv := hz v; split_ifs at hzv; exact (Finset.mem_filter.mp hzv).2
  have hcard_if : ∀ v : V, (if v ∈ e then A else integralBox B M).card =
      if v ∈ e then A.card else (integralBox B M).card := fun v ↦ by split_ifs <;> rfl
  have h1 : (∏ v ∈ e, if v ∈ e then A.card else (integralBox B M).card) = A.card ^ e.card := by
    rw [Finset.prod_congr rfl fun v hv ↦ by split_ifs; rfl, Finset.prod_const]
  have h2 : (∏ v ∈ eᶜ, if v ∈ e then A.card else (integralBox B M).card) =
      (integralBox B M).card ^ (Fintype.card V - e.card) := by
    rw [Finset.prod_congr rfl fun v hv ↦ by
        split_ifs with h <;> first | exact absurd h (Finset.mem_compl.mp hv) | rfl,
      Finset.prod_const, Finset.card_compl]
  rw [hbox_eq, Set.ncard_coe_finset, hA_ncard, Fintype.card_piFinset]
  simp_rw [hcard_if]
  rw [← Finset.prod_mul_prod_compl e (fun v ↦ if v ∈ e then A.card else (integralBox B M).card),
    h1, h2]

/-- For any `j`-element subset `e : Finset V`, the number of tuples in `tupleBox B V M` vanishing
on every `v ∈ e` is `(integralBox B M).card ^ (m - j)`. -/
theorem ncard_tupleBox_edge_eq_zero_le {ι : Type*} [Fintype ι] (B : Module.Basis ι ℤ (𝓞 K))
    {V : Type*} [Fintype V] (e : Finset V) {M : ℕ} (hM : 1 ≤ M) :
    ({z ∈ (tupleBox B V M : Set (V → 𝓞 K)) | ∀ v ∈ e, z v = 0}).ncard =
      (integralBox B M).card ^ (Fintype.card V - e.card) := by
  classical
  have hbot := ncard_tupleBox_edge_mem_ideal K B e (⊥ : Ideal (𝓞 K)) M
  have h0 : (((⊥ : Ideal (𝓞 K)) : Set (𝓞 K)) ∩ ↑(integralBox B M)).ncard = 1 := by
    have heq : ((⊥ : Ideal (𝓞 K)) : Set (𝓞 K)) ∩ ↑(integralBox B M) = {0} := by
      ext x
      simp only [SetLike.mem_coe, Submodule.mem_bot, Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ zero_mem_integralBox B hM⟩⟩
    rw [heq, Set.ncard_singleton]
  have heq : {z ∈ (tupleBox B V M : Set (V → 𝓞 K)) | ∀ v ∈ e, z v = 0} =
      {z ∈ (tupleBox B V M : Set (V → 𝓞 K)) | ∀ v ∈ e, z v ∈ (⊥ : Ideal (𝓞 K))} := by ext z; simp
  rw [heq, hbot, h0, one_pow, one_mul]

end TupleBoxEdgeBounds

end Papers.arxiv_2106_14061

end
