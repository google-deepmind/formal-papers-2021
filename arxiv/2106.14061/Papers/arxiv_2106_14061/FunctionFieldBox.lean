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
public import PaperLib.NumberTheory.FunctionField.PolyArith
public import Papers.arxiv_2106_14061.Defs
public import Papers.arxiv_2106_14061.FunctionFieldEnum

import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Polynomial.HeightOneSpectrum

/-!
# Function Field Residue Projections, Proposition 3.3, and Lemma 3.4

This module formalizes the finite-prime and global relative `r`-primality sets over `Fq[X]`,
the Chinese remainder projection diagram, Lemma 3.2, corrected Proposition 3.3, and Lemma 3.4 of
Brian D. Sittinger and Vickie V. Chen, *The Density of Tuples Restricted by Relatively `r`-Prime
Conditions* (`arXiv:2106.14061v2`), for any finite field `Fq` of cardinality `q = Nat.card Fq`:

1. **Relative `r`-primality sets**: `polyRelRPrimeSet` (`E`), `polyRelRPrimeOverSet` (`E_S`), and
   `polyPrimeFailSet` (`K_f = E_{\{f\}}ᶜ`), plus monic-irreducible characterization via
   `HeightOneSpectrum.monicIrreducibleEquiv`.
2. **Lemma 3.2 and Proposition 3.3 (corrected)**: `polyPiProj`, preimage characterization
   (`polyRelRPrimeOverSet_eq_preimage_polyPiProj`), CRT isomorphism for `F = ∏ f ∈ S, f^r`, exact
   cylinder cardinality (`ncard_polyRelRPrimeOverSet_inter_polyTupleBox`), and normalized periodic
   ratio (`polyBoxRatio_polyRelRPrimeOverSet_periodic`).
3. **Lemma 3.4**: `hasPolyDensity_polyRelRPrimeOverSet` and `hasPolyDensity_polyPrimeFailSet`.

## Main declarations

- `Papers.arxiv_2106_14061.polyRelRPrimeSet`,
  `Papers.arxiv_2106_14061.polyRelRPrimeOverSet`,
  `Papers.arxiv_2106_14061.polyPrimeFailSet`
- `Papers.arxiv_2106_14061.polyRelRPrimeSet_iff_forall_monic_irreducible`,
  `Papers.arxiv_2106_14061.polyRelRPrimeSet_subset_polyRelRPrimeOverSet`
- `Papers.arxiv_2106_14061.polyPiProj`,
  `Papers.arxiv_2106_14061.polyRelRPrimeOverSet_eq_preimage_polyPiProj`
- `Papers.arxiv_2106_14061.ncard_polyRelRPrimeOverSet_inter_polyTupleBox`,
  `Papers.arxiv_2106_14061.polyBoxRatio_polyRelRPrimeOverSet_periodic`
- `Papers.arxiv_2106_14061.hasPolyDensity_polyRelRPrimeOverSet`,
  `Papers.arxiv_2106_14061.hasPolyDensity_polyPrimeFailSet`

## Source correspondence

- `main.tex` (`arXiv:2106.14061v2`), Section 3:
  - Restricted set `E_S` and projection `π` (`main.tex` lines 321–329):
    `polyRelRPrimeOverSet`, `polyPiProj`.
  - Lemma 3.2 (`main.tex` lines 333–336): `polyRelRPrimeOverSet_eq_preimage_polyPiProj`.
  - Proposition 3.3 (`main.tex` lines 338–374):
    `ncard_polyRelRPrimeOverSet_inter_polyTupleBox`,
    `polyBoxRatio_polyRelRPrimeOverSet_periodic`.
  - Lemma 3.4 and local failure set `K_f` (`main.tex` lines 378–398, 425–426):
    `hasPolyDensity_polyRelRPrimeOverSet`, `polyPrimeFailSet`, `hasPolyDensity_polyPrimeFailSet`.

## Formalization Notes

- In `arXiv:2106.14061v2`, Proposition 3.3 (`main.tex` line 340, echoed in lines 364, 367, 373)
  includes an extraneous factor `(q^{r deg f})^k` inside the sum for `|A_k^{(f)}|`.
  `ncard_polyRelRPrimeOverSet_inter_polyTupleBox` formalizes the corrected count without that
  factor (witnessed on `(ZMod 2)[X]` by `sec3_residue_count_witness_zmod_two` in
  `FunctionFieldDensity.lean`).
-/

public section

namespace Papers.arxiv_2106_14061

open Finset Filter Polynomial TauCeti.UniformHypergraph
open scoped Topology

section FinitePrimeSet

/-- The set `E` of `H`-wise relatively `r`-prime tuples in `V → Fq[X]`. -/
def polyRelRPrimeSet {Fq : Type*} [CommRing Fq] {j : ℕ} {V : Type*}
    (H : TauCeti.UniformHypergraph j V) (r : ℕ) : Set (V → Fq[X]) :=
  {z : V → Fq[X] | UniformHypergraph.IsRelativelyRPrime H r z}

/-- Definitional unfolding of `polyRelRPrimeSet`. -/
lemma polyRelRPrimeSet_def {Fq : Type*} [CommRing Fq] {j : ℕ} {V : Type*}
    (H : TauCeti.UniformHypergraph j V) (r : ℕ) :
    polyRelRPrimeSet (Fq := Fq) H r =
      {z : V → Fq[X] | UniformHypergraph.IsRelativelyRPrime H r z} := by
  unfold polyRelRPrimeSet; rfl

/-- Membership characterization of `polyRelRPrimeSet`. -/
@[simp, grind =]
lemma mem_polyRelRPrimeSet_iff {Fq : Type*} [CommRing Fq] {j : ℕ} {V : Type*}
    {H : TauCeti.UniformHypergraph j V} {r : ℕ} {z : V → Fq[X]} :
    z ∈ polyRelRPrimeSet (Fq := Fq) H r ↔ UniformHypergraph.IsRelativelyRPrime H r z :=
  Iff.rfl

/-- The set of tuples in `V → Fq[X]` that are `H`-wise relatively `r`-prime with respect to every
polynomial in `S`. -/
def polyRelRPrimeOverSet (Fq : Type*) [CommRing Fq] {j : ℕ} {V : Type*}
    (H : TauCeti.UniformHypergraph j V) (r : ℕ) (S : Finset Fq[X]) : Set (V → Fq[X]) :=
  {z : V → Fq[X] | ∀ f ∈ S, ∀ e ∈ H.edges, ¬ (∀ v ∈ e, f ^ r ∣ z v)}

/-- Definitional unfolding of `polyRelRPrimeOverSet`. -/
lemma polyRelRPrimeOverSet_def (Fq : Type*) [CommRing Fq] {j : ℕ} {V : Type*}
    (H : TauCeti.UniformHypergraph j V) (r : ℕ) (S : Finset Fq[X]) :
    polyRelRPrimeOverSet Fq H r S =
      {z : V → Fq[X] | ∀ f ∈ S, ∀ e ∈ H.edges, ¬ (∀ v ∈ e, f ^ r ∣ z v)} := by
  unfold polyRelRPrimeOverSet; rfl

/-- Membership characterization of `polyRelRPrimeOverSet`. -/
@[simp, grind =]
lemma mem_polyRelRPrimeOverSet_iff {Fq : Type*} [CommRing Fq] {j : ℕ} {V : Type*}
    {H : TauCeti.UniformHypergraph j V} {r : ℕ} {S : Finset Fq[X]} {z : V → Fq[X]} :
    z ∈ polyRelRPrimeOverSet Fq H r S ↔
      ∀ f ∈ S, ∀ e ∈ H.edges, ¬ (∀ v ∈ e, f ^ r ∣ z v) :=
  Iff.rfl

/-- The local failure set `(polyRelRPrimeOverSet Fq H r {f})ᶜ`: tuples having some hyperedge
`e ∈ H.edges` all of whose entries are divisible by `f ^ r`. -/
def polyPrimeFailSet (Fq : Type*) [CommRing Fq] {j : ℕ} {V : Type*}
    (H : TauCeti.UniformHypergraph j V) (r : ℕ) (f : Fq[X]) : Set (V → Fq[X]) :=
  {z : V → Fq[X] | ∃ e ∈ H.edges, ∀ v ∈ e, f ^ r ∣ z v}

/-- Definitional unfolding of `polyPrimeFailSet`. -/
lemma polyPrimeFailSet_def (Fq : Type*) [CommRing Fq] {j : ℕ} {V : Type*}
    (H : TauCeti.UniformHypergraph j V) (r : ℕ) (f : Fq[X]) :
    polyPrimeFailSet Fq H r f = {z : V → Fq[X] | ∃ e ∈ H.edges, ∀ v ∈ e, f ^ r ∣ z v} := by
  unfold polyPrimeFailSet; rfl

/-- Membership characterization of `polyPrimeFailSet`. -/
@[simp, grind =]
lemma mem_polyPrimeFailSet_iff {Fq : Type*} [CommRing Fq] {j : ℕ} {V : Type*}
    {H : TauCeti.UniformHypergraph j V} {r : ℕ} {f : Fq[X]} {z : V → Fq[X]} :
    z ∈ polyPrimeFailSet Fq H r f ↔ ∃ e ∈ H.edges, ∀ v ∈ e, f ^ r ∣ z v :=
  Iff.rfl

/-- `polyPrimeFailSet Fq H r f` is the complement of `polyRelRPrimeOverSet Fq H r {f}`. -/
theorem polyPrimeFailSet_eq_compl (Fq : Type*) [CommRing Fq] {j : ℕ} {V : Type*}
    (H : TauCeti.UniformHypergraph j V) (r : ℕ) (f : Fq[X]) :
    polyPrimeFailSet Fq H r f = (polyRelRPrimeOverSet Fq H r {f})ᶜ := by
  ext z; simp

/-- Monic-irreducible characterization of `polyRelRPrimeSet H r` over any field `Fq`. -/
theorem polyRelRPrimeSet_iff_forall_monic_irreducible {Fq : Type*} [Field Fq] {j : ℕ} {V : Type*}
    {H : TauCeti.UniformHypergraph j V} {r : ℕ} {z : V → Fq[X]} :
    z ∈ polyRelRPrimeSet (Fq := Fq) H r ↔
      ∀ f : Fq[X], f.Monic → Irreducible f → ∀ e ∈ H.edges, ¬ (∀ v ∈ e, f ^ r ∣ z v) := by
  rw [mem_polyRelRPrimeSet_iff,
    UniformHypergraph.isRelativelyRPrime_iff_heightOneSpectrum (Polynomial.not_isField Fq)]
  constructor
  · intro h f hfm hfi e he hall
    let P := IsDedekindDomain.HeightOneSpectrum.monicIrreducibleEquiv ⟨f, hfm, hfi⟩
    refine h P e he fun v hv ↦ ?_
    have hP : P.asIdeal = Ideal.span {f} := by simp [P]
    rw [hP, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact hall v hv
  · intro h P e he hall
    let q := IsDedekindDomain.HeightOneSpectrum.monicIrreducibleEquiv.symm P
    refine h q.1 q.2.1 q.2.2 e he fun v hv ↦ ?_
    have hmem := hall v hv
    rw [← IsDedekindDomain.HeightOneSpectrum.span_monicIrreducibleEquiv_symm P,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
    exact hmem

/-- `E ⊆ E_S` whenever every polynomial in `S` is monic and irreducible. -/
theorem polyRelRPrimeSet_subset_polyRelRPrimeOverSet {Fq : Type*} [Field Fq] {j : ℕ} {V : Type*}
    {H : TauCeti.UniformHypergraph j V} {r : ℕ} {S : Finset Fq[X]}
    (hS : ∀ f ∈ S, f.Monic ∧ Irreducible f) :
    polyRelRPrimeSet (Fq := Fq) H r ⊆ polyRelRPrimeOverSet Fq H r S := by
  intro z hz
  rw [polyRelRPrimeSet_iff_forall_monic_irreducible] at hz
  exact fun f hf ↦ hz f (hS f hf).1 (hS f hf).2

/-- The natural projection `(V → Fq[X]) →+ (V → ∀ f : S, Fq[X] ⧸ Ideal.span {f.1 ^ r})`. -/
noncomputable def polyPiProj (Fq : Type*) [CommRing Fq] (V : Type*) (r : ℕ) (S : Finset Fq[X]) :
    (V → Fq[X]) →+ (V → ∀ f : S, Fq[X] ⧸ Ideal.span {f.1 ^ r}) where
  toFun z v f := Ideal.Quotient.mk (Ideal.span {f.1 ^ r}) (z v)
  map_zero' := by ext v f; simp
  map_add' _ _ := by ext v f; simp

/-- Applying `polyPiProj` reduces coordinatewise modulo `Ideal.span {f.1 ^ r}`. -/
@[simp, grind =]
lemma polyPiProj_apply (Fq : Type*) [CommRing Fq] (V : Type*) (r : ℕ) (S : Finset Fq[X])
    (z : V → Fq[X]) (v : V) (f : S) :
    polyPiProj Fq V r S z v f = Ideal.Quotient.mk (Ideal.span {f.1 ^ r}) (z v) := by
  unfold polyPiProj; rfl

/-- Preimage characterization of `polyRelRPrimeOverSet`: it equals the preimage under `polyPiProj`
of the product over `f : S` of `⋃ k ≤ |V|, zeroIndepTupleSet H (Fq[X] ⧸ Ideal.span {f.1 ^ r}) k`.
-/
theorem polyRelRPrimeOverSet_eq_preimage_polyPiProj (Fq : Type*) [CommRing Fq] {j : ℕ} {V : Type*}
    [Fintype V] (H : TauCeti.UniformHypergraph j V) (r : ℕ) (S : Finset Fq[X]) :
    polyRelRPrimeOverSet Fq H r S =
      polyPiProj Fq V r S ⁻¹'
        {y | ∀ f : S, (fun v ↦ y v f) ∈
          ⋃ k ∈ Finset.Iic (Fintype.card V),
            UniformHypergraph.zeroIndepTupleSet H (Fq[X] ⧸ Ideal.span {f.1 ^ r}) k} := by
  ext z
  simp only [mem_polyRelRPrimeOverSet_iff, Set.mem_preimage, Set.mem_ofPred_eq, Subtype.forall,
    UniformHypergraph.mem_biUnion_zeroIndepTupleSet_iff, polyPiProj_apply,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

private lemma pairwise_isCoprime_pow {Fq : Type*} [Field Fq] {S : Finset Fq[X]}
    (hS : ∀ f ∈ S, f.Monic ∧ Irreducible f) (r : ℕ) :
    Pairwise fun f₁ f₂ : S ↦ IsCoprime (f₁.1 ^ r) (f₂.1 ^ r) := by
  intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hne
  let hP1 := IsDedekindDomain.HeightOneSpectrum.monicIrreducibleEquiv ⟨f₁, hS f₁ hf₁⟩
  let hP2 := IsDedekindDomain.HeightOneSpectrum.monicIrreducibleEquiv ⟨f₂, hS f₂ hf₂⟩
  have hPne : hP1 ≠ hP2 := fun h ↦ hne <| Subtype.ext <|
    (Subtype.ext_iff.mp (IsDedekindDomain.HeightOneSpectrum.monicIrreducibleEquiv.injective h) :
      f₁ = f₂)
  have hcop := IsDedekindDomain.HeightOneSpectrum.isCoprime_pow_of_ne hP1 hP2 hPne r r
  have hid1 : hP1.asIdeal ^ r = Ideal.span {f₁ ^ r} := by simp [hP1, Ideal.span_singleton_pow]
  have hid2 : hP2.asIdeal ^ r = Ideal.span {f₂ ^ r} := by simp [hP2, Ideal.span_singleton_pow]
  rw [hid1, hid2, Ideal.isCoprime_span_singleton_iff] at hcop
  exact hcop

private lemma span_prod_pow_eq_iInf {Fq : Type*} [Field Fq] {S : Finset Fq[X]}
    (hS : ∀ f ∈ S, f.Monic ∧ Irreducible f) (r : ℕ) :
    Ideal.span {∏ f ∈ S, f ^ r} = ⨅ f : S, Ideal.span {f.1 ^ r} := by
  have hcop := pairwise_isCoprime_pow hS r
  rw [← Finset.prod_coe_sort S (fun f ↦ f ^ r)]
  exact (Ideal.iInf_span_singleton (fun i j hij ↦ hcop hij)).symm

private noncomputable def crtQuotientRingEquiv {Fq : Type*} [Field Fq] {S : Finset Fq[X]}
    (hS : ∀ f ∈ S, f.Monic ∧ Irreducible f) (r : ℕ) :
    (Fq[X] ⧸ Ideal.span {∏ f ∈ S, f ^ r}) ≃+* ∀ f : S, Fq[X] ⧸ Ideal.span {f.1 ^ r} :=
  have hcop : Pairwise (Function.onFun IsCoprime fun f : S ↦ Ideal.span {f.1 ^ r}) := by
    intro f₁ f₂ hne
    rw [Function.onFun, Ideal.isCoprime_span_singleton_iff]
    exact pairwise_isCoprime_pow hS r hne
  (Ideal.quotEquivOfEq (span_prod_pow_eq_iInf hS r)).trans
    (Ideal.quotientInfRingEquivPiQuotient (fun f : S ↦ Ideal.span {f.1 ^ r}) hcop)

@[simp]
private lemma crtQuotientRingEquiv_mk_apply {Fq : Type*} [Field Fq] {S : Finset Fq[X]}
    (hS : ∀ f ∈ S, f.Monic ∧ Irreducible f) (r : ℕ) (p : Fq[X]) (f : S) :
    crtQuotientRingEquiv hS r (Ideal.Quotient.mk _ p) f = Ideal.Quotient.mk _ p := rfl

private lemma prod_pow_monic {Fq : Type*} [CommRing Fq] {S : Finset Fq[X]}
    (hS : ∀ f ∈ S, f.Monic ∧ Irreducible f) (r : ℕ) :
    (∏ f ∈ S, f ^ r).Monic :=
  monic_prod_of_monic _ _ fun f hf ↦ (hS f hf).1.pow r

private lemma natDegree_prod_pow {Fq : Type*} [CommRing Fq] {S : Finset Fq[X]}
    (hS : ∀ f ∈ S, f.Monic ∧ Irreducible f) (r : ℕ) :
    (∏ f ∈ S, f ^ r).natDegree = ∑ f ∈ S, r * f.natDegree := by
  rw [natDegree_prod_of_monic _ _ fun f hf ↦ (hS f hf).1.pow r]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  rw [(hS f hf).1.natDegree_pow, mul_comm]

/-- Exact cardinality of `polyRelRPrimeOverSet Fq H r S ∩ polyTupleBox e V (b * q ^ deg F - 1)`
for `1 ≤ b` and `F = ∏ f ∈ S, f ^ r`:
`b ^ |V| * ∏ f ∈ S, ∑ k ≤ |V|, indepSetCount H k * (q ^ (r * deg f) - 1) ^ (|V| - k)`. -/
theorem ncard_polyRelRPrimeOverSet_inter_polyTupleBox {Fq : Type*} [Field Fq] [Finite Fq]
    (e : Fin (Nat.card Fq) ≃ Fq) (he : e 0 = 0) {j : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph j V) (r : ℕ) {S : Finset Fq[X]}
    (hS : ∀ f ∈ S, f.Monic ∧ Irreducible f) {b : ℕ} (hb : 1 ≤ b) :
    (polyRelRPrimeOverSet Fq H r S ∩
        (polyTupleBox e V (b * Nat.card Fq ^ (∏ f ∈ S, f ^ r).natDegree - 1) :
          Set (V → Fq[X]))).ncard =
      b ^ Fintype.card V * ∏ f ∈ S, ∑ k ∈ Finset.Iic (Fintype.card V),
        UniformHypergraph.indepSetCount H k *
          (Nat.card Fq ^ (r * f.natDegree) - 1) ^ (Fintype.card V - k) := by
  classical
  set F := ∏ f ∈ S, f ^ r
  have hFm : F.Monic := prod_pow_monic hS r
  let Q := Nat.card Fq ^ F.natDegree
  have hQ_pos : 0 < Q := pow_pos Nat.card_pos _
  let N := b * Q - 1
  have hN1 : N + 1 = b * Q := Nat.sub_add_cancel (Nat.mul_pos hb hQ_pos)
  let splitFin : Fin (N + 1) ≃ Fin b × Fin Q :=
    { toFun := fun n ↦ (⟨n.1 / Q, (Nat.div_lt_iff_lt_mul hQ_pos).mpr (hN1 ▸ n.2)⟩,
        ⟨n.1 % Q, Nat.mod_lt n.1 hQ_pos⟩)
      invFun := fun p ↦ ⟨p.2.1 + Q * p.1.1, by
        have h1 : p.1.1 + 1 ≤ b := p.1.2
        have h2 : p.2.1 < Q := p.2.2
        have h3 : p.2.1 + Q * p.1.1 < Q * (p.1.1 + 1) := by rw [mul_add, mul_one]; omega
        have h4 : Q * (p.1.1 + 1) ≤ b * Q := by rw [mul_comm Q]; exact Nat.mul_le_mul_right Q h1
        exact (h3.trans_le h4).trans_eq hN1.symm⟩
      left_inv := fun n ↦ Fin.ext (by dsimp; rw [add_comm, Nat.div_add_mod])
      right_inv := fun p ↦ Prod.ext
        (Fin.ext (by
          dsimp; rw [Nat.add_mul_div_left _ _ hQ_pos, Nat.div_eq_of_lt p.2.2, zero_add]))
        (Fin.ext (by dsimp; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.2])) }
  let coordEquiv : Fin (N + 1) ≃ Fin b × (Fq[X] ⧸ Ideal.span {F}) :=
    splitFin.trans (Equiv.sigmaEquivProd _ _ |>.symm |>.trans <|
      Equiv.sigmaCongrRight (fun s ↦ polyModMonicQuotientEquiv he hFm s.1) |>.trans
      (Equiv.sigmaEquivProd _ _))
  have hcoord_snd (n : Fin (N + 1)) :
      (coordEquiv n).2 = Ideal.Quotient.mk (Ideal.span {F}) (polyEnum e n.1) := by
    simp only [coordEquiv, splitFin, Equiv.trans_apply, Equiv.sigmaEquivProd_symm_apply,
      Equiv.sigmaCongrRight_apply, Equiv.sigmaEquivProd_apply, Equiv.coe_fn_mk,
      polyModMonicQuotientEquiv_apply]
    congr 2; rw [add_comm]; exact Nat.div_add_mod n.1 Q
  let boxEquiv : {z : V → Fq[X] // z ∈ polyTupleBox e V N} ≃
      (V → Fin b) × (V → Fq[X] ⧸ Ideal.span {F}) :=
    { toFun := fun z ↦
        (fun v ↦ (coordEquiv ⟨(polyEnumEquiv e he).symm (z.1 v), Nat.lt_succ_iff.mpr <| by
            obtain ⟨n, hn, hzn⟩ := mem_polyTupleBox_iff.mp z.2 v
            rw [← hzn, ← polyEnumEquiv_apply e he, (polyEnumEquiv e he).symm_apply_apply]
            exact hn⟩).1,
          fun v ↦ Ideal.Quotient.mk (Ideal.span {F}) (z.1 v))
      invFun := fun p ↦
        ⟨fun v ↦ polyEnum e (coordEquiv.symm (p.1 v, p.2 v)).1,
          mem_polyTupleBox_iff.mpr fun v ↦
            ⟨(coordEquiv.symm (p.1 v, p.2 v)).1,
              Nat.lt_succ_iff.mp (coordEquiv.symm (p.1 v, p.2 v)).2, rfl⟩⟩
      left_inv := fun z ↦ Subtype.ext <| funext fun v ↦ by
        let n : Fin (N + 1) := ⟨(polyEnumEquiv e he).symm (z.1 v), Nat.lt_succ_iff.mpr <| by
          obtain ⟨m, hm, hzm⟩ := mem_polyTupleBox_iff.mp z.2 v
          rw [← hzm, ← polyEnumEquiv_apply e he, (polyEnumEquiv e he).symm_apply_apply]; exact hm⟩
        have hzv : z.1 v = polyEnum e n.1 := by
          rw [← polyEnumEquiv_apply e he]
          exact ((polyEnumEquiv e he).apply_symm_apply (z.1 v)).symm
        change polyEnum e (coordEquiv.symm ((coordEquiv n).1,
          Ideal.Quotient.mk (Ideal.span {F}) (z.1 v))).1 = z.1 v
        rw [hzv, ← hcoord_snd n, Prod.mk.eta, coordEquiv.symm_apply_apply]
      right_inv := fun p ↦ Prod.ext
        (funext fun v ↦ by
          change (coordEquiv ⟨(polyEnumEquiv e he).symm
            (polyEnum e (coordEquiv.symm (p.1 v, p.2 v)).1), _⟩).1 = p.1 v
          have hinv : (⟨(polyEnumEquiv e he).symm
              (polyEnum e (coordEquiv.symm (p.1 v, p.2 v)).1), by
                rw [← polyEnumEquiv_apply e he, (polyEnumEquiv e he).symm_apply_apply]
                exact (coordEquiv.symm (p.1 v, p.2 v)).2⟩ : Fin (N + 1)) =
              coordEquiv.symm (p.1 v, p.2 v) :=
            Fin.ext (by
              dsimp only
              rw [← polyEnumEquiv_apply e he, (polyEnumEquiv e he).symm_apply_apply])
          rw [hinv, coordEquiv.apply_symm_apply])
        (funext fun v ↦ by
          have h := hcoord_snd (coordEquiv.symm (p.1 v, p.2 v))
          rw [coordEquiv.apply_symm_apply] at h; exact h.symm) }
  let crtEquiv : (V → Fq[X] ⧸ Ideal.span {F}) ≃
      ((f : S) → (V → Fq[X] ⧸ Ideal.span {f.1 ^ r})) :=
    { toFun := fun w f v ↦ crtQuotientRingEquiv hS r (w v) f
      invFun := fun y v ↦ (crtQuotientRingEquiv hS r).symm (fun f ↦ y f v)
      left_inv := fun w ↦ funext fun v ↦ (crtQuotientRingEquiv hS r).left_inv (w v)
      right_inv := fun y ↦ funext fun f ↦ funext fun v ↦
        congrFun ((crtQuotientRingEquiv hS r).right_inv (fun g ↦ y g v)) f }
  let fullEquiv := boxEquiv.trans (Equiv.prodCongr (Equiv.refl _) crtEquiv)
  let target (f : S) : Set (V → Fq[X] ⧸ Ideal.span {f.1 ^ r}) :=
    ⋃ k ∈ Finset.Iic (Fintype.card V),
      UniformHypergraph.zeroIndepTupleSet H (Fq[X] ⧸ Ideal.span {f.1 ^ r}) k
  have hmem_iff (z : {z : V → Fq[X] // z ∈ polyTupleBox e V N}) :
      z.1 ∈ polyRelRPrimeOverSet Fq H r S ↔ ∀ f : S, (fullEquiv z).2 f ∈ target f := by
    rw [polyRelRPrimeOverSet_eq_preimage_polyPiProj]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, fullEquiv, Equiv.trans_apply,
      Equiv.prodCongr_apply, Prod.map_apply, crtEquiv, boxEquiv, Equiv.coe_fn_mk,
      polyPiProj_apply, target, F, crtQuotientRingEquiv_mk_apply]
  have hsubEquiv : ↥(polyRelRPrimeOverSet Fq H r S ∩ (polyTupleBox e V N : Set _)) ≃
      (V → Fin b) × ((f : S) → ↥(target f)) :=
    { toFun := fun z ↦ ⟨(fullEquiv ⟨z.1, z.2.2⟩).1, fun f ↦ ⟨(fullEquiv ⟨z.1, z.2.2⟩).2 f,
        (hmem_iff ⟨z.1, z.2.2⟩).mp z.2.1 f⟩⟩
      invFun := fun p ↦ ⟨(fullEquiv.symm (p.1, fun f ↦ (p.2 f).1)).1,
        ⟨(hmem_iff (fullEquiv.symm (p.1, fun f ↦ (p.2 f).1))).mpr fun f ↦ by
            rw [fullEquiv.apply_symm_apply]; exact (p.2 f).2,
          (fullEquiv.symm (p.1, fun f ↦ (p.2 f).1)).2⟩⟩
      left_inv := fun z ↦ Subtype.ext <| by
        change (fullEquiv.symm (fullEquiv ⟨z.1, z.2.2⟩)).1 = z.1
        rw [fullEquiv.symm_apply_apply]
      right_inv := fun p ↦ Prod.ext
        (by
          have h := congrArg Prod.fst (fullEquiv.apply_symm_apply (p.1, fun f ↦ (p.2 f).1))
          dsimp only; rw [Subtype.coe_eta]; exact h)
        (funext fun f ↦ Subtype.ext <| by
          have h := congrFun
            (congrArg Prod.snd (fullEquiv.apply_symm_apply (p.1, fun g ↦ (p.2 g).1))) f
          dsimp only; rw [Subtype.coe_eta]; exact h) }
  rw [← Nat.card_coe_set_eq, Nat.card_congr hsubEquiv, Nat.card_prod, Nat.card_fun, Nat.card_fin,
    Nat.card_eq_fintype_card (α := V), Nat.card_pi]
  dsimp only [target]
  rw [Finset.prod_coe_sort S fun f ↦ Nat.card ↥(⋃ k ∈ Finset.Iic (Fintype.card V),
    UniformHypergraph.zeroIndepTupleSet H (Fq[X] ⧸ Ideal.span {f ^ r}) k)]
  congr 1
  refine Finset.prod_congr rfl fun f hf ↦ ?_
  have hf_ne : f ^ r ≠ 0 := pow_ne_zero r (hS f hf).1.ne_zero
  have : Finite (Fq[X] ⧸ Ideal.span {f ^ r}) := Nat.finite_of_card_ne_zero (by
    rw [natCard_quotient_span_eq_polyNorm hf_ne]
    exact ne_of_gt (polyNorm_pos_iff.mpr hf_ne))
  rw [UniformHypergraph.natCard_biUnion_zeroIndepTupleSet,
    natCard_quotient_span_eq_polyNorm hf_ne,
    ((hS f hf).1.pow r).polyNorm, natDegree_pow, mul_comm]

/-- At box sizes `N = b * q ^ (deg F) - 1` (`1 ≤ b`, `F = ∏ f ∈ S, f ^ r`),
`polyBoxRatio e V (polyRelRPrimeOverSet Fq H r S) N` equals
`∏ f ∈ S, localEulerFactor H (1 / q ^ (r * deg f))`. -/
theorem polyBoxRatio_polyRelRPrimeOverSet_periodic {Fq : Type*} [Field Fq] [Finite Fq]
    (e : Fin (Nat.card Fq) ≃ Fq) (he : e 0 = 0) {j : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph j V) (r : ℕ) {S : Finset Fq[X]}
    (hS : ∀ f ∈ S, f.Monic ∧ Irreducible f) {b : ℕ} (hb : 1 ≤ b) :
    polyBoxRatio e V (polyRelRPrimeOverSet Fq H r S)
        (b * Nat.card Fq ^ (∏ f ∈ S, f ^ r).natDegree - 1) =
      ∏ f ∈ S, UniformHypergraph.localEulerFactor H
        (1 / (Nat.card Fq : ℝ) ^ (r * f.natDegree)) := by
  let F := ∏ f ∈ S, f ^ r
  have hQ : 1 ≤ Nat.card Fq ^ F.natDegree := pow_pos Nat.card_pos _
  have hN1 : b * Nat.card Fq ^ F.natDegree - 1 + 1 = b * Nat.card Fq ^ F.natDegree :=
    Nat.sub_add_cancel (Nat.mul_pos hb hQ)
  rw [polyBoxRatio_def, card_polyTupleBox he, hN1,
    ncard_polyRelRPrimeOverSet_inter_polyTupleBox e he H r hS hb]
  push_cast
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have hFdeg : F.natDegree = ∑ f ∈ S, r * f.natDegree := natDegree_prod_pow hS r
  have hpow : (Nat.card Fq : ℝ) ^ F.natDegree =
      ∏ f ∈ S, (Nat.card Fq : ℝ) ^ (r * f.natDegree) := by
    rw [hFdeg, Finset.prod_pow_eq_pow_sum]
  rw [mul_pow, hpow, ← Finset.prod_pow,
    mul_div_mul_left _ _ (pow_ne_zero _ hb0), ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun f hf ↦ ?_
  have hf_ne : f ^ r ≠ 0 := pow_ne_zero r (hS f hf).1.ne_zero
  have : Finite (Fq[X] ⧸ Ideal.span {f ^ r}) := Nat.finite_of_card_ne_zero (by
    rw [natCard_quotient_span_eq_polyNorm hf_ne]
    exact ne_of_gt (polyNorm_pos_iff.mpr hf_ne))
  have hcard : Nat.card (Fq[X] ⧸ Ideal.span {f ^ r}) = Nat.card Fq ^ (r * f.natDegree) := by
    rw [natCard_quotient_span_eq_polyNorm hf_ne, ((hS f hf).1.pow r).polyNorm, natDegree_pow,
      mul_comm]
  have hdiv := UniformHypergraph.natCard_biUnion_zeroIndepTupleSet_div H
    (Fq[X] ⧸ Ideal.span {f ^ r})
  rw [UniformHypergraph.natCard_biUnion_zeroIndepTupleSet, hcard] at hdiv
  push_cast at hdiv
  simpa using hdiv

/-- For any finite set `S` of monic irreducible polynomials, `polyRelRPrimeOverSet Fq H r S` has
natural density `∏ f ∈ S, localEulerFactor H (1 / q ^ (r * deg f))`. -/
theorem hasPolyDensity_polyRelRPrimeOverSet {Fq : Type*} [Field Fq] [Finite Fq]
    (e : Fin (Nat.card Fq) ≃ Fq) (he : e 0 = 0) {j : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph j V) (r : ℕ) {S : Finset Fq[X]}
    (hS : ∀ f ∈ S, f.Monic ∧ Irreducible f) :
    HasPolyDensity e V (polyRelRPrimeOverSet Fq H r S)
      (∏ f ∈ S, UniformHypergraph.localEulerFactor H
        (1 / (Nat.card Fq : ℝ) ^ (r * f.natDegree))) := by
  let F := ∏ f ∈ S, f ^ r
  let Q := Nat.card Fq ^ F.natDegree
  let D := ∏ f ∈ S, UniformHypergraph.localEulerFactor H
    (1 / (Nat.card Fq : ℝ) ^ (r * f.natDegree))
  have hQ : 1 ≤ Q := pow_pos Nat.card_pos _
  let g : ℕ → ℝ := fun N ↦ ((polyRelRPrimeOverSet Fq H r S ∩
    (polyTupleBox e V N : Set (V → Fq[X]))).ncard : ℝ)
  have hg_mono : Monotone g := fun N₁ N₂ hN ↦ by
    dsimp only [g]
    exact_mod_cast Set.ncard_le_ncard
      (Set.inter_subset_inter_right _ (Finset.coe_subset.mpr (polyTupleBox_mono e V hN)))
      ((Finset.finite_toSet _).inter_of_right _)
  have hg_mult : ∀ b : ℕ, 1 ≤ b → g (b * Q - 1) = D * (b * (Q : ℝ)) ^ Fintype.card V := by
    intro b hb
    have hper := polyBoxRatio_polyRelRPrimeOverSet_periodic e he H r hS hb
    have hden_pos : 0 < (b * (Q : ℝ)) ^ Fintype.card V :=
      pow_pos (mul_pos (by exact_mod_cast hb) (by exact_mod_cast hQ)) _
    rw [polyBoxRatio_def, card_polyTupleBox he, Nat.sub_add_cancel (Nat.mul_pos hb hQ)] at hper
    push_cast at hper
    exact (div_eq_iff hden_pos.ne').mp hper
  have htend := tendsto_div_add_one_pow_atTop_of_periodic_mul_sub_one hg_mono hQ hg_mult
  rw [hasPolyDensity_iff]
  refine htend.congr fun N ↦ ?_
  rw [polyBoxRatio_def, card_polyTupleBox he]; push_cast; rfl

/-- Natural density `1 - localEulerFactor H (1 / q ^ (r * deg f))` of the local failure set
`polyPrimeFailSet Fq H r f` for any monic irreducible `f : Fq[X]`. -/
theorem hasPolyDensity_polyPrimeFailSet {Fq : Type*} [Field Fq] [Finite Fq]
    (e : Fin (Nat.card Fq) ≃ Fq) (he : e 0 = 0) {j : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph j V) (r : ℕ) {f : Fq[X]} (hfm : f.Monic)
    (hfi : Irreducible f) :
    HasPolyDensity e V (polyPrimeFailSet Fq H r f)
      (1 - UniformHypergraph.localEulerFactor H
        (1 / (Nat.card Fq : ℝ) ^ (r * f.natDegree))) := by
  rw [polyPrimeFailSet_eq_compl]
  refine hasPolyDensity_compl ?_
  simpa using hasPolyDensity_polyRelRPrimeOverSet e he H r (S := {f}) (by simp [hfm, hfi])

end FinitePrimeSet

end Papers.arxiv_2106_14061

end
