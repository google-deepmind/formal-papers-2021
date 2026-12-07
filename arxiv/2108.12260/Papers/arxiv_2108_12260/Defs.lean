module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manideepa Saha, Sucharita Biswas, Angsuman Das, "On Perfectness of Annihilating-Ideal Graph of
\mathbb{Z}_n", arXiv:2108.12260 (2021-08-26), https://arxiv.org/abs/2108.12260,
DOI: 10.22049/cco.2021.27382.1252. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph
public import Mathlib.RingTheory.Ideal.Maps

import Mathlib.RingTheory.Ideal.Int

/-!
# Annihilating-Ideal Graphs of Commutative Rings and $\mathbb{Z}_n$

This module formalizes the annihilating-ideal graph $\mathbb{AG}(R)$ of a commutative semiring
$R$ and its explicit divisor-graph characterization for $R = \mathbb{Z}_n$ (`arXiv:2108.12260v1`),
isolated inside `namespace Papers.arxiv_2108_12260`:

1. **Annihilating-ideal graph of a commutative semiring (`annihilatingIdeals`,
   `annihilatingIdealGraph`)**:
   - The vertex set `annihilatingIdeals R` of nonzero ideals with nonzero annihilator, together
     with existence-of-zero-product characterization, exclusion of `⊤`, emptiness under
     `NoZeroDivisors R`, and perfection for rings without zero divisors (including `ZMod 0`,
     `ZMod 1`, and `ZMod p` for prime `p`).
   - Functorial graph isomorphism `ringEquivAnnihilatingIdealGraphIso` induced by a ring
     isomorphism `e : R ≃+* S`.
2. **Ideals, annihilators, and divisor-graph isomorphism for `ZMod n` (Proposition 1.1)**:
   - Ideal characterization in `ZMod n` (`n ≠ 0`) via `Ideal.span {(m : ZMod n)}` for divisors
     `m ∣ n`, uniqueness `zmod_eq_of_span_natCast_eq`, vanishing/top criteria, annihilators
     `(Ideal.span {(m : ZMod n)}).annihilator = Ideal.span {((n / m : ℕ) : ZMod n)}`, and ideal
     multiplication.
   - Exact vertex and adjacency characterization `zmod_mem_annihilatingIdeals_iff` and
     `zmod_annihilatingIdealGraph_adj_span_iff` valid for all `n : ℕ`.
   - Canonical divisor graph `annihilatingDivisorGraph n` on `{m : ℕ // m ∣ n ∧ 1 < m ∧ m < n}`,
     finiteness and decidable adjacency instances, graph isomorphism `annihilatingIdealGraphIso n`,
     and perfection / odd-hole bridge lemmas.
   - Non-vacuous vertex and adjacency examples on `ZMod 4`, `ZMod 6`, `ZMod 12`, and `ZMod 30`.

## Main declarations

- `Papers.arxiv_2108_12260.annihilatingIdeals`,
  `Papers.arxiv_2108_12260.mem_annihilatingIdeals_iff`,
  `Papers.arxiv_2108_12260.mem_annihilatingIdeals_iff_exists_mul_eq_bot`,
  `Papers.arxiv_2108_12260.top_notMem_annihilatingIdeals`,
  `Papers.arxiv_2108_12260.annihilatingIdeals_eq_empty_of_noZeroDivisors`
- `Papers.arxiv_2108_12260.annihilatingIdealGraph`,
  `Papers.arxiv_2108_12260.annihilatingIdealGraph_adj`,
  `Papers.arxiv_2108_12260.annihilatingIdealGraph_adj_iff_val_ne`,
  `Papers.arxiv_2108_12260.ringEquivAnnihilatingIdealGraphIso`,
  `Papers.arxiv_2108_12260.annihilatingIdealGraph_isPerfect_of_noZeroDivisors`
- `Papers.arxiv_2108_12260.zmod_exists_dvd_span_natCast_eq`,
  `Papers.arxiv_2108_12260.zmod_eq_of_span_natCast_eq`,
  `Papers.arxiv_2108_12260.zmod_span_natCast_eq_bot_iff`,
  `Papers.arxiv_2108_12260.zmod_span_natCast_eq_top_iff`,
  `Papers.arxiv_2108_12260.zmod_annihilator_span_natCast`,
  `Papers.arxiv_2108_12260.zmod_annihilator_span_natCast_ne_bot_iff`,
  `Papers.arxiv_2108_12260.zmod_span_natCast_mul_span_natCast`
- `Papers.arxiv_2108_12260.zmod_mem_annihilatingIdeals_iff`,
  `Papers.arxiv_2108_12260.zmod_span_natCast_mem_annihilatingIdeals`,
  `Papers.arxiv_2108_12260.zmod_annihilatingIdealGraph_adj_span_iff`
- `Papers.arxiv_2108_12260.annihilatingDivisorGraph`,
  `Papers.arxiv_2108_12260.annihilatingDivisorGraph_adj`,
  `Papers.arxiv_2108_12260.annihilatingIdealGraphIso`,
  `Papers.arxiv_2108_12260.isPerfect_annihilatingIdealGraph_zmod_iff_divisorGraph`,
  `Papers.arxiv_2108_12260.hasOddHole_annihilatingIdealGraph_zmod_iff_divisorGraph`,
  `Papers.arxiv_2108_12260.hasOddHole_compl_annihilatingIdealGraph_zmod_iff_divisorGraph`

## Source correspondence

All references are to `arXiv:2108.12260v1`:

- Definition 1.1 (Section 1): `annihilatingIdeals`, `annihilatingIdeals_def`,
  `mem_annihilatingIdeals_iff`, `mem_annihilatingIdeals_iff_exists_mul_eq_bot`,
  `top_notMem_annihilatingIdeals`, `annihilatingIdeals_eq_empty_of_noZeroDivisors`,
  `instIsEmptyAnnihilatingIdeals_of_noZeroDivisors`, `annihilatingIdealGraph`,
  `annihilatingIdealGraph_def`, `annihilatingIdealGraph_adj`,
  `annihilatingIdealGraph_adj_iff_val_ne`, `instDecidableRelAnnihilatingIdealGraphAdj`,
  `map_mem_annihilatingIdeals`, `ringEquivAnnihilatingIdealGraphIso`,
  `ringEquivAnnihilatingIdealGraphIso_apply`, `ringEquivAnnihilatingIdealGraphIso_symm_apply`,
  `annihilatingIdealGraph_isPerfect_of_noZeroDivisors`,
  `annihilatingIdealGraph_isPerfect_zmod_zero`, `annihilatingIdealGraph_isPerfect_zmod_one`,
  `annihilatingIdealGraph_isPerfect_zmod_prime`.
- Proposition 1.1 (Section 1): `zmod_natCast_mem_span_natCast_iff_dvd`,
  `zmod_exists_dvd_span_natCast_eq`, `zmod_eq_of_span_natCast_eq`, `zmod_span_natCast_eq_bot_iff`,
  `zmod_span_natCast_eq_bot_iff_of_dvd`, `zmod_span_natCast_eq_top_iff`,
  `zmod_span_natCast_eq_top_iff_of_dvd`, `zmod_annihilator_span_natCast`,
  `zmod_annihilator_span_natCast_ne_bot_iff`, `zmod_span_natCast_mul_span_natCast`,
  `zmod_mem_annihilatingIdeals_iff`, `zmod_span_natCast_mem_annihilatingIdeals`,
  `zmod_annihilatingIdealGraph_adj_span_iff`, `annihilatingDivisorGraph`,
  `annihilatingDivisorGraph_def`, `annihilatingDivisorGraph_adj`,
  `instFiniteAnnihilatingDivisorVertex`, `instFiniteAnnihilatingIdeals`,
  `instDecidableRelAnnihilatingDivisorGraphAdj`, `annihilatingIdealGraphIso`,
  `annihilatingIdealGraphIso_apply`, `annihilatingIdealGraphIso_symm_apply`,
  `span_annihilatingIdealGraphIso_apply`,
  `isPerfect_annihilatingIdealGraph_zmod_iff_divisorGraph`,
  `hasOddHole_annihilatingIdealGraph_zmod_iff_divisorGraph`,
  `hasOddHole_compl_annihilatingIdealGraph_zmod_iff_divisorGraph`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2108_12260

open SimpleGraph
open PaperLib.SimpleGraph (HasOddHole)

/-! ### Annihilating ideals and the annihilating-ideal graph of a commutative semiring -/

section AnnihilatingIdeals

variable {R : Type*} [CommSemiring R]

variable (R) in
/-- The set of annihilating ideals of a commutative semiring `R`, consisting of all nonzero ideals
`I : Ideal R` whose annihilator `I.annihilator` is also nonzero. -/
@[expose]
def annihilatingIdeals : Set (Ideal R) :=
  {I : Ideal R | I ≠ ⊥ ∧ I.annihilator ≠ ⊥}

/-- Definitional expansion of `annihilatingIdeals`. -/
lemma annihilatingIdeals_def :
    annihilatingIdeals R = {I : Ideal R | I ≠ ⊥ ∧ I.annihilator ≠ ⊥} := rfl

/-- Membership characterization for `annihilatingIdeals`. -/
@[simp, grind =]
theorem mem_annihilatingIdeals_iff {I : Ideal R} :
    I ∈ annihilatingIdeals R ↔ I ≠ ⊥ ∧ I.annihilator ≠ ⊥ :=
  Iff.rfl

/-- An ideal `I` belongs to `annihilatingIdeals R` if and only if `I ≠ ⊥` and there exists a
nonzero ideal `J` such that `I * J = ⊥`. -/
theorem mem_annihilatingIdeals_iff_exists_mul_eq_bot {I : Ideal R} :
    I ∈ annihilatingIdeals R ↔ I ≠ ⊥ ∧ ∃ J : Ideal R, J ≠ ⊥ ∧ I * J = ⊥ := by
  refine ⟨fun ⟨hI, hAnn⟩ ↦ ⟨hI, I.annihilator, hAnn, Submodule.mul_annihilator I⟩, ?_⟩
  rintro ⟨hI, J, hJ, hmul⟩
  refine ⟨hI, fun hbot ↦ hJ ?_⟩
  have hle : J ≤ I.annihilator := Submodule.le_annihilator_iff.mpr (by
    rw [smul_eq_mul, mul_comm, hmul])
  rwa [hbot, le_bot_iff] at hle

/-- The unit ideal `⊤` never belongs to `annihilatingIdeals R`. -/
theorem top_notMem_annihilatingIdeals : (⊤ : Ideal R) ∉ annihilatingIdeals R := by
  intro ⟨_, hAnn⟩
  apply hAnn
  rw [eq_bot_iff]
  intro r hr
  have h1 : r * 1 = 0 := by
    simpa [smul_eq_mul] using Submodule.mem_annihilator.mp hr 1 Submodule.mem_top
  simpa using h1

/-- A commutative semiring with no zero divisors has no annihilating ideals. -/
theorem annihilatingIdeals_eq_empty_of_noZeroDivisors [NoZeroDivisors R] :
    annihilatingIdeals R = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro I ⟨hI, hAnn⟩
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ I, a ≠ (0 : R) := by
    by_contra! h
    exact hI (eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot R).mpr (h x hx))
  obtain ⟨b, hb, hb0⟩ : ∃ b ∈ I.annihilator, b ≠ (0 : R) := by
    by_contra! h
    exact hAnn (eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot R).mpr (h x hx))
  have hba : b * a = 0 := by
    simpa [smul_eq_mul] using Submodule.mem_annihilator.mp hb a ha
  exact (mul_eq_zero.mp hba).elim hb0 ha0

/-- When `R` has no zero divisors, the subtype `annihilatingIdeals R` is empty. -/
scoped instance instIsEmptyAnnihilatingIdeals_of_noZeroDivisors [NoZeroDivisors R] :
    IsEmpty (annihilatingIdeals R) :=
  ⟨fun I ↦ Set.notMem_empty I.1 (annihilatingIdeals_eq_empty_of_noZeroDivisors (R := R) ▸ I.2)⟩

end AnnihilatingIdeals

section AnnihilatingIdealGraph

variable {R : Type*} [CommSemiring R]

variable (R) in
/-- The annihilating-ideal graph `annihilatingIdealGraph R` of a commutative semiring `R`: its
vertices are `annihilatingIdeals R`, and two distinct vertices `I, J` are adjacent if and only if
`I.1 * J.1 = ⊥`. -/
@[expose]
def annihilatingIdealGraph : SimpleGraph (annihilatingIdeals R) where
  Adj I J := I ≠ J ∧ I.1 * J.1 = ⊥
  symm := ⟨fun I J h ↦ ⟨h.1.symm, mul_comm I.1 J.1 ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `annihilatingIdealGraph`. -/
lemma annihilatingIdealGraph_def :
    annihilatingIdealGraph R =
      { Adj := fun I J ↦ I ≠ J ∧ I.1 * J.1 = ⊥
        symm := ⟨fun I J h ↦ ⟨h.1.symm, mul_comm I.1 J.1 ▸ h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `annihilatingIdealGraph`. -/
@[simp, grind =]
theorem annihilatingIdealGraph_adj {I J : annihilatingIdeals R} :
    (annihilatingIdealGraph R).Adj I J ↔ I ≠ J ∧ I.1 * J.1 = ⊥ :=
  Iff.rfl

/-- Adjacency characterization for `annihilatingIdealGraph` in terms of underlying ideal
inequality. -/
theorem annihilatingIdealGraph_adj_iff_val_ne {I J : annihilatingIdeals R} :
    (annihilatingIdealGraph R).Adj I J ↔ I.1 ≠ J.1 ∧ I.1 * J.1 = ⊥ := by
  simp [Subtype.ext_iff]

/-- Decidable adjacency instance for `annihilatingIdealGraph` when ideal equality is decidable. -/
scoped instance instDecidableRelAnnihilatingIdealGraphAdj [DecidableEq (Ideal R)] :
    DecidableRel (annihilatingIdealGraph R).Adj := fun I J ↦
  inferInstanceAs (Decidable (I ≠ J ∧ I.1 * J.1 = ⊥))

/-- The annihilating-ideal graph of any commutative semiring with no zero divisors is empty and
therefore perfect. -/
theorem annihilatingIdealGraph_isPerfect_of_noZeroDivisors [NoZeroDivisors R] :
    (annihilatingIdealGraph R).IsPerfect := by
  have hch : (annihilatingIdealGraph R).IsChordal := fun u ↦ IsEmpty.elim inferInstance u
  exact hch.isPerfect

/-- The annihilating-ideal graph of `ZMod 0` (the integers) is perfect. -/
theorem annihilatingIdealGraph_isPerfect_zmod_zero :
    (annihilatingIdealGraph (ZMod 0)).IsPerfect :=
  annihilatingIdealGraph_isPerfect_of_noZeroDivisors

/-- The annihilating-ideal graph of `ZMod 1` (the zero ring) is perfect. -/
theorem annihilatingIdealGraph_isPerfect_zmod_one :
    (annihilatingIdealGraph (ZMod 1)).IsPerfect := by
  have : NoZeroDivisors (ZMod 1) := ⟨fun _ ↦ .inl (Subsingleton.elim _ _)⟩
  exact annihilatingIdealGraph_isPerfect_of_noZeroDivisors

/-- For any prime `p`, the annihilating-ideal graph of the field `ZMod p` is perfect. -/
theorem annihilatingIdealGraph_isPerfect_zmod_prime {p : ℕ} (hp : p.Prime) :
    (annihilatingIdealGraph (ZMod p)).IsPerfect := by
  have : Fact p.Prime := ⟨hp⟩
  exact annihilatingIdealGraph_isPerfect_of_noZeroDivisors

end AnnihilatingIdealGraph

section Iso

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Pushing forward along a ring isomorphism preserves membership in `annihilatingIdeals`. -/
theorem map_mem_annihilatingIdeals (e : R ≃+* S) {I : Ideal R}
    (hI : I ∈ annihilatingIdeals R) :
    I.map (e : R →+* S) ∈ annihilatingIdeals S := by
  rw [mem_annihilatingIdeals_iff_exists_mul_eq_bot] at hI ⊢
  obtain ⟨hne, J, hJ, hmul⟩ := hI
  refine ⟨fun hbot ↦ hne ?_, J.map (e : R →+* S), fun hbot ↦ hJ ?_, ?_⟩
  · have := congrArg (Ideal.map (e.symm : S →+* R)) hbot
    simpa [Ideal.map_map, RingEquiv.symm_comp, Ideal.map_id] using this
  · have := congrArg (Ideal.map (e.symm : S →+* R)) hbot
    simpa [Ideal.map_map, RingEquiv.symm_comp, Ideal.map_id] using this
  · rw [← Ideal.map_mul, hmul, Ideal.map_bot]

/-- A ring isomorphism `e : R ≃+* S` induces a graph isomorphism between the annihilating-ideal
graphs `annihilatingIdealGraph R` and `annihilatingIdealGraph S`. -/
@[expose]
def ringEquivAnnihilatingIdealGraphIso (e : R ≃+* S) :
    annihilatingIdealGraph R ≃g annihilatingIdealGraph S where
  toFun I := ⟨I.1.map (e : R →+* S), map_mem_annihilatingIdeals e I.2⟩
  invFun J := ⟨J.1.map (e.symm : S →+* R), map_mem_annihilatingIdeals e.symm J.2⟩
  left_inv I := by
    ext x
    simp [Ideal.map_map, RingEquiv.symm_comp]
  right_inv J := by
    ext y
    simp [Ideal.map_map, RingEquiv.comp_symm]
  map_rel_iff' {I J} := by
    change (annihilatingIdealGraph S).Adj
        ⟨I.1.map (e : R →+* S), map_mem_annihilatingIdeals e I.2⟩
        ⟨J.1.map (e : R →+* S), map_mem_annihilatingIdeals e J.2⟩ ↔
      (annihilatingIdealGraph R).Adj I J
    simp only [annihilatingIdealGraph_adj, ne_eq, Subtype.ext_iff]
    constructor
    · rintro ⟨hne, hmul⟩
      refine ⟨fun h ↦ hne (congrArg (Ideal.map (e : R →+* S)) h), ?_⟩
      have h0 : (I.1 * J.1).map (e : R →+* S) = ⊥ := by rwa [Ideal.map_mul]
      have h1 := congrArg (Ideal.map (e.symm : S →+* R)) h0
      simpa [Ideal.map_map, RingEquiv.symm_comp, Ideal.map_id, Ideal.map_bot] using h1
    · rintro ⟨hne, hmul⟩
      refine ⟨fun h ↦ hne ?_, ?_⟩
      · have h1 := congrArg (Ideal.map (e.symm : S →+* R)) h
        simpa [Ideal.map_map, RingEquiv.symm_comp, Ideal.map_id] using h1
      · rw [← Ideal.map_mul, hmul, Ideal.map_bot]

/-- Forward evaluation of `ringEquivAnnihilatingIdealGraphIso`. -/
@[simp]
theorem ringEquivAnnihilatingIdealGraphIso_apply (e : R ≃+* S) (I : annihilatingIdeals R) :
    (ringEquivAnnihilatingIdealGraphIso e I).1 = I.1.map (e : R →+* S) :=
  rfl

/-- Inverse evaluation of `ringEquivAnnihilatingIdealGraphIso`. -/
@[simp]
theorem ringEquivAnnihilatingIdealGraphIso_symm_apply (e : R ≃+* S) (J : annihilatingIdeals S) :
    ((ringEquivAnnihilatingIdealGraphIso e).symm J).1 = J.1.map (e.symm : S →+* R) :=
  rfl

end Iso

/-! ### Ideal characterization and divisor graph of `ZMod n` -/

section IdealCharacterization

/-- Membership of a natural number cast `(a : ZMod n)` in `Ideal.span {(b : ZMod n)}` when `b ∣ n`
is equivalent to `b ∣ a`. -/
theorem zmod_natCast_mem_span_natCast_iff_dvd {n a b : ℕ} (hb : b ∣ n) :
    (a : ZMod n) ∈ Ideal.span {(b : ZMod n)} ↔ b ∣ a := by
  constructor
  · intro ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨c, hc⟩ := ha
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
    have hz : (((a : ℤ) - (b : ℤ) * k : ℤ) : ZMod n) = 0 := by
      push_cast
      rw [hc]
      ring
    have hdvdn : (n : ℤ) ∣ (a : ℤ) - (b : ℤ) * k :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hdvdb : (b : ℤ) ∣ (a : ℤ) - (b : ℤ) * k :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hb) hdvdn
    have hdvda : (b : ℤ) ∣ (a : ℤ) := by
      have := dvd_add hdvdb (dvd_mul_right (b : ℤ) k)
      simpa using this
    exact Int.natCast_dvd_natCast.mp hdvda
  · rintro ⟨k, rfl⟩
    rw [Nat.cast_mul, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _

/-- When `n ≠ 0`, every ideal of `ZMod n` is generated by `(m : ZMod n)` for some divisor
`m ∣ n` satisfying `1 ≤ m ≤ n`. -/
theorem zmod_exists_dvd_span_natCast_eq {n : ℕ} [NeZero n] (I : Ideal (ZMod n)) :
    ∃ m : ℕ, m ∣ n ∧ 1 ≤ m ∧ m ≤ n ∧ I = Ideal.span {(m : ZMod n)} := by
  let f : ℤ →+* ZMod n := Int.castRingHom (ZMod n)
  let J : Ideal ℤ := I.comap f
  let m : ℕ := Ideal.absNorm J
  have hmJ : Ideal.span {(m : ℤ)} = J := Int.ideal_span_absNorm_eq_self J
  have hnJ : (n : ℤ) ∈ J := by
    change f (n : ℤ) ∈ I
    have hzero : f (n : ℤ) = 0 := by
      simp [f]
    rw [hzero]
    exact I.zero_mem
  rw [← hmJ, Ideal.mem_span_singleton] at hnJ
  have hdvd : m ∣ n := Int.natCast_dvd_natCast.mp hnJ
  have hnpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hdvd hnpos
  refine ⟨m, hdvd, hmpos, Nat.le_of_dvd hnpos hdvd, ?_⟩
  have hmap : J.map f = I := Ideal.map_comap_of_surjective f ZMod.intCast_surjective I
  rw [← hmap, ← hmJ, Ideal.map_span, Set.image_singleton]
  simp [f]

/-- Uniqueness of divisor generators in `ZMod n`: if `m₁ ∣ n`, `m₂ ∣ n`, and
`Ideal.span {(m₁ : ZMod n)} = Ideal.span {(m₂ : ZMod n)}`, then `m₁ = m₂`. -/
theorem zmod_eq_of_span_natCast_eq {n m₁ m₂ : ℕ} (hm₁ : m₁ ∣ n) (hm₂ : m₂ ∣ n)
    (heq : Ideal.span {(m₁ : ZMod n)} = Ideal.span {(m₂ : ZMod n)}) : m₁ = m₂ := by
  have h21 : m₂ ∣ m₁ := by
    rw [← zmod_natCast_mem_span_natCast_iff_dvd (n := n) hm₂, ← heq]
    exact Ideal.subset_span rfl
  have h12 : m₁ ∣ m₂ := by
    rw [← zmod_natCast_mem_span_natCast_iff_dvd (n := n) hm₁, heq]
    exact Ideal.subset_span rfl
  exact Nat.dvd_antisymm h12 h21

/-- Characterization of when `Ideal.span {(m : ZMod n)}` is the zero ideal. -/
theorem zmod_span_natCast_eq_bot_iff (n m : ℕ) :
    Ideal.span {(m : ZMod n)} = ⊥ ↔ n ∣ m := by
  rw [Ideal.span_singleton_eq_bot, ZMod.natCast_eq_zero_iff]

/-- For a divisor `m ∣ n`, `Ideal.span {(m : ZMod n)}` is the zero ideal if and only if
`m = n`. -/
theorem zmod_span_natCast_eq_bot_iff_of_dvd {n m : ℕ} (hm : m ∣ n) :
    Ideal.span {(m : ZMod n)} = ⊥ ↔ m = n := by
  rw [zmod_span_natCast_eq_bot_iff]
  exact ⟨fun h ↦ Nat.dvd_antisymm hm h, fun h ↦ h ▸ dvd_rfl⟩

/-- Characterization of when `Ideal.span {(m : ZMod n)}` is the unit ideal `⊤`. -/
theorem zmod_span_natCast_eq_top_iff (n m : ℕ) :
    Ideal.span {(m : ZMod n)} = ⊤ ↔ Nat.Coprime m n := by
  rw [Ideal.span_singleton_eq_top, ZMod.isUnit_iff_coprime]

/-- For a divisor `m ∣ n`, `Ideal.span {(m : ZMod n)}` is the unit ideal `⊤` if and only if
`m = 1`. -/
theorem zmod_span_natCast_eq_top_iff_of_dvd {n m : ℕ} (hm : m ∣ n) :
    Ideal.span {(m : ZMod n)} = ⊤ ↔ m = 1 := by
  rw [zmod_span_natCast_eq_top_iff]
  exact ⟨fun h ↦ Nat.dvd_one.mp (h.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hm),
    fun h ↦ h ▸ Nat.coprime_one_left n⟩

/-- When `n ≠ 0` and `m ∣ n`, the annihilator of `Ideal.span {(m : ZMod n)}` is
`Ideal.span {((n / m : ℕ) : ZMod n)}`. -/
theorem zmod_annihilator_span_natCast {n m : ℕ} [NeZero n] (hm : m ∣ n) :
    (Ideal.span {(m : ZMod n)}).annihilator = Ideal.span {((n / m : ℕ) : ZMod n)} := by
  have hnpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hm hnpos
  have hdvd_div : n / m ∣ n := Nat.div_dvd_of_dvd hm
  ext r
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective r
  rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul,
    zmod_natCast_mem_span_natCast_iff_dvd hdvd_div, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  calc
    n ∣ a * m ↔ m * (n / m) ∣ m * a := by rw [Nat.mul_div_cancel' hm, mul_comm a m]
    _ ↔ n / m ∣ a := Nat.mul_dvd_mul_iff_left hmpos

/-- When `n ≠ 0` and `m ∣ n`, the annihilator of `Ideal.span {(m : ZMod n)}` is nonzero if and
only if `1 < m`. -/
theorem zmod_annihilator_span_natCast_ne_bot_iff {n m : ℕ} [NeZero n] (hm : m ∣ n) :
    (Ideal.span {(m : ZMod n)}).annihilator ≠ ⊥ ↔ 1 < m := by
  rw [ne_eq, zmod_annihilator_span_natCast hm,
    zmod_span_natCast_eq_bot_iff_of_dvd (Nat.div_dvd_of_dvd hm)]
  have hnpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hm hnpos
  constructor
  · intro hne
    by_contra! hle
    have hm1 : m = 1 := by omega
    subst hm1
    exact hne (Nat.div_one n)
  · intro h1 hdiv
    have hmul := Nat.mul_div_cancel' hm
    rw [hdiv] at hmul
    nlinarith

/-- Product of principal ideals generated by natural-number casts in `ZMod n`. -/
theorem zmod_span_natCast_mul_span_natCast (n m₁ m₂ : ℕ) :
    Ideal.span {(m₁ : ZMod n)} * Ideal.span {(m₂ : ZMod n)} =
      Ideal.span {((m₁ * m₂ : ℕ) : ZMod n)} := by
  rw [Ideal.span_singleton_mul_span_singleton, Nat.cast_mul]

end IdealCharacterization

section VertexAndAdjacency

/-- For every `n : ℕ`, the vertex set `annihilatingIdeals (ZMod n)` consists precisely of the
principal ideals `Ideal.span {(m : ZMod n)}` with `m ∣ n` and `1 < m < n`. -/
theorem zmod_mem_annihilatingIdeals_iff {n : ℕ} {I : Ideal (ZMod n)} :
    I ∈ annihilatingIdeals (ZMod n) ↔
      ∃ m : ℕ, m ∣ n ∧ 1 < m ∧ m < n ∧ I = Ideal.span {(m : ZMod n)} := by
  cases n with
  | zero =>
    constructor
    · intro hI
      exact (Set.notMem_empty I
        (annihilatingIdeals_eq_empty_of_noZeroDivisors (R := ZMod 0) ▸ hI)).elim
    · rintro ⟨m, -, -, hm0, -⟩
      omega
  | succ k =>
    have : NeZero (k + 1) := ⟨Nat.succ_ne_zero k⟩
    constructor
    · intro ⟨hI, hAnn⟩
      obtain ⟨m, hm, h1, hn, rfl⟩ := zmod_exists_dvd_span_natCast_eq I
      refine ⟨m, hm, ?_, ?_, rfl⟩
      · exact (zmod_annihilator_span_natCast_ne_bot_iff hm).mp hAnn
      · have hne : m ≠ k + 1 := fun h ↦ hI ((zmod_span_natCast_eq_bot_iff_of_dvd hm).mpr h)
        omega
    · rintro ⟨m, hm, h1, hn, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [ne_eq, zmod_span_natCast_eq_bot_iff_of_dvd hm]
        omega
      · exact (zmod_annihilator_span_natCast_ne_bot_iff hm).mpr h1

/-- If `m ∣ n` and `1 < m < n`, then `Ideal.span {(m : ZMod n)}` is a vertex of
`annihilatingIdealGraph (ZMod n)`. -/
theorem zmod_span_natCast_mem_annihilatingIdeals {n m : ℕ} (hm : m ∣ n) (h1 : 1 < m) (hn : m < n) :
    Ideal.span {(m : ZMod n)} ∈ annihilatingIdeals (ZMod n) :=
  zmod_mem_annihilatingIdeals_iff.mpr ⟨m, hm, h1, hn, rfl⟩

/-- Two distinct divisor vertices `⟨m₁⟩` and `⟨m₂⟩` in `annihilatingIdealGraph (ZMod n)` are
adjacent if and only if `n ∣ m₁ * m₂`. -/
theorem zmod_annihilatingIdealGraph_adj_span_iff {n m₁ m₂ : ℕ} (hm₁ : m₁ ∣ n) (h1₁ : 1 < m₁)
    (hn₁ : m₁ < n) (hm₂ : m₂ ∣ n) (h1₂ : 1 < m₂) (hn₂ : m₂ < n) (hne : m₁ ≠ m₂) :
    (annihilatingIdealGraph (ZMod n)).Adj
        ⟨Ideal.span {(m₁ : ZMod n)}, zmod_span_natCast_mem_annihilatingIdeals hm₁ h1₁ hn₁⟩
        ⟨Ideal.span {(m₂ : ZMod n)}, zmod_span_natCast_mem_annihilatingIdeals hm₂ h1₂ hn₂⟩ ↔
      n ∣ m₁ * m₂ := by
  rw [annihilatingIdealGraph_adj_iff_val_ne, zmod_span_natCast_mul_span_natCast,
    zmod_span_natCast_eq_bot_iff]
  refine ⟨fun h ↦ h.2, fun hdvd ↦ ⟨?_, hdvd⟩⟩
  intro heq
  exact hne (zmod_eq_of_span_natCast_eq hm₁ hm₂ heq)

end VertexAndAdjacency

section DivisorGraph

/-- The canonical divisor graph on proper nontrivial divisors `{m : ℕ // m ∣ n ∧ 1 < m ∧ m < n}`
of `n`, in which distinct vertices `m₁, m₂` are adjacent if and only if `n ∣ m₁.1 * m₂.1`. -/
@[expose]
def annihilatingDivisorGraph (n : ℕ) : SimpleGraph {m : ℕ // m ∣ n ∧ 1 < m ∧ m < n} where
  Adj m₁ m₂ := m₁ ≠ m₂ ∧ n ∣ m₁.1 * m₂.1
  symm := ⟨fun m₁ m₂ h ↦ ⟨h.1.symm, mul_comm m₁.1 m₂.1 ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `annihilatingDivisorGraph`. -/
lemma annihilatingDivisorGraph_def (n : ℕ) :
    annihilatingDivisorGraph n =
      { Adj := fun m₁ m₂ ↦ m₁ ≠ m₂ ∧ n ∣ m₁.1 * m₂.1
        symm := ⟨fun m₁ m₂ h ↦ ⟨h.1.symm, mul_comm m₁.1 m₂.1 ▸ h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `annihilatingDivisorGraph`. -/
@[simp, grind =]
theorem annihilatingDivisorGraph_adj {n : ℕ} {m₁ m₂ : {m : ℕ // m ∣ n ∧ 1 < m ∧ m < n}} :
    (annihilatingDivisorGraph n).Adj m₁ m₂ ↔ m₁ ≠ m₂ ∧ n ∣ m₁.1 * m₂.1 :=
  Iff.rfl

/-- For every `n : ℕ`, the divisor vertex type `{m : ℕ // m ∣ n ∧ 1 < m ∧ m < n}` is finite. -/
scoped instance instFiniteAnnihilatingDivisorVertex (n : ℕ) :
    Finite {m : ℕ // m ∣ n ∧ 1 < m ∧ m < n} :=
  Finite.of_injective (fun m : {m : ℕ // m ∣ n ∧ 1 < m ∧ m < n} ↦ (⟨m.1, m.2.2.2⟩ : Fin n))
    (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h))

/-- Decidable adjacency instance for `annihilatingDivisorGraph`. -/
scoped instance instDecidableRelAnnihilatingDivisorGraphAdj (n : ℕ) :
    DecidableRel (annihilatingDivisorGraph n).Adj := fun m₁ m₂ ↦
  inferInstanceAs (Decidable (m₁ ≠ m₂ ∧ n ∣ m₁.1 * m₂.1))

/-- Canonical graph isomorphism between `annihilatingIdealGraph (ZMod n)` and
`annihilatingDivisorGraph n` for every `n : ℕ`. -/
@[expose]
noncomputable def annihilatingIdealGraphIso (n : ℕ) :
    annihilatingIdealGraph (ZMod n) ≃g annihilatingDivisorGraph n where
  toFun I :=
    let h := zmod_mem_annihilatingIdeals_iff.mp I.2
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.1⟩
  invFun m :=
    ⟨Ideal.span {(m.1 : ZMod n)}, zmod_span_natCast_mem_annihilatingIdeals m.2.1 m.2.2.1 m.2.2.2⟩
  left_inv I := by
    ext x
    have h := (zmod_mem_annihilatingIdeals_iff.mp I.2).choose_spec.2.2.2
    simp [← h]
  right_inv m := by
    ext
    dsimp only
    have h := (zmod_mem_annihilatingIdeals_iff.mp
      (zmod_span_natCast_mem_annihilatingIdeals m.2.1 m.2.2.1 m.2.2.2)).choose_spec
    exact zmod_eq_of_span_natCast_eq h.1 m.2.1 h.2.2.2.symm
  map_rel_iff' {I₁ I₂} := by
    let h1 := zmod_mem_annihilatingIdeals_iff.mp I₁.2
    let h2 := zmod_mem_annihilatingIdeals_iff.mp I₂.2
    change (annihilatingDivisorGraph n).Adj
        ⟨h1.choose, h1.choose_spec.1, h1.choose_spec.2.1, h1.choose_spec.2.2.1⟩
        ⟨h2.choose, h2.choose_spec.1, h2.choose_spec.2.1, h2.choose_spec.2.2.1⟩ ↔
      (annihilatingIdealGraph (ZMod n)).Adj I₁ I₂
    simp only [annihilatingDivisorGraph_adj, annihilatingIdealGraph_adj, ne_eq, Subtype.ext_iff]
    change (h1.choose ≠ h2.choose ∧ n ∣ h1.choose * h2.choose) ↔ I₁.1 ≠ I₂.1 ∧ I₁.1 * I₂.1 = ⊥
    have hsp1 := h1.choose_spec.2.2.2
    have hsp2 := h2.choose_spec.2.2.2
    constructor
    · rintro ⟨hne, hdvd⟩
      refine ⟨fun heq ↦ hne ?_, ?_⟩
      · have hval : Ideal.span {(h1.choose : ZMod n)} = Ideal.span {(h2.choose : ZMod n)} := by
          rw [← hsp1, ← hsp2, heq]
        exact zmod_eq_of_span_natCast_eq h1.choose_spec.1 h2.choose_spec.1 hval
      · rw [hsp1, hsp2, zmod_span_natCast_mul_span_natCast, zmod_span_natCast_eq_bot_iff]
        exact hdvd
    · rintro ⟨hne, hmul⟩
      refine ⟨fun heq ↦ hne ?_, ?_⟩
      · rw [hsp1, hsp2, heq]
      · rw [hsp1, hsp2, zmod_span_natCast_mul_span_natCast,
          zmod_span_natCast_eq_bot_iff] at hmul
        exact hmul

/-- Inverse evaluation of `annihilatingIdealGraphIso`. -/
@[simp]
theorem annihilatingIdealGraphIso_symm_apply (n : ℕ) (m : {m : ℕ // m ∣ n ∧ 1 < m ∧ m < n}) :
    ((annihilatingIdealGraphIso n).symm m).1 = Ideal.span {(m.1 : ZMod n)} :=
  rfl

/-- Forward evaluation of `annihilatingIdealGraphIso` on a divisor ideal vertex. -/
@[simp]
theorem annihilatingIdealGraphIso_apply {n m : ℕ} (hm : m ∣ n) (h1 : 1 < m) (hn : m < n) :
    annihilatingIdealGraphIso n
        ⟨Ideal.span {(m : ZMod n)}, zmod_span_natCast_mem_annihilatingIdeals hm h1 hn⟩ =
      ⟨m, hm, h1, hn⟩ := by
  have hs : (annihilatingIdealGraphIso n).symm ⟨m, hm, h1, hn⟩ =
      ⟨Ideal.span {(m : ZMod n)}, zmod_span_natCast_mem_annihilatingIdeals hm h1 hn⟩ :=
    Subtype.ext (annihilatingIdealGraphIso_symm_apply n ⟨m, hm, h1, hn⟩)
  rw [← hs]
  exact (annihilatingIdealGraphIso n).apply_symm_apply ⟨m, hm, h1, hn⟩

/-- The divisor chosen by `annihilatingIdealGraphIso n` generates the input ideal `I`. -/
@[simp]
theorem span_annihilatingIdealGraphIso_apply (n : ℕ) (I : annihilatingIdeals (ZMod n)) :
    Ideal.span {((annihilatingIdealGraphIso n I).1 : ZMod n)} = I.1 := by
  have hv := congrArg Subtype.val ((annihilatingIdealGraphIso n).symm_apply_apply I)
  rw [annihilatingIdealGraphIso_symm_apply] at hv
  exact hv

/-- For every `n : ℕ`, the vertex set `annihilatingIdeals (ZMod n)` is finite. -/
scoped instance instFiniteAnnihilatingIdeals (n : ℕ) :
    Finite (annihilatingIdeals (ZMod n)) :=
  Finite.of_equiv _ (annihilatingIdealGraphIso n).toEquiv.symm

end DivisorGraph

section Bridges

/-- The annihilating-ideal graph of `ZMod n` is perfect if and only if the divisor graph
`annihilatingDivisorGraph n` is perfect. -/
theorem isPerfect_annihilatingIdealGraph_zmod_iff_divisorGraph (n : ℕ) :
    (annihilatingIdealGraph (ZMod n)).IsPerfect ↔ (annihilatingDivisorGraph n).IsPerfect :=
  (annihilatingIdealGraphIso n).isPerfect_iff

/-- The annihilating-ideal graph of `ZMod n` contains an odd hole if and only if
`annihilatingDivisorGraph n` contains an odd hole. -/
theorem hasOddHole_annihilatingIdealGraph_zmod_iff_divisorGraph (n : ℕ) :
    HasOddHole (annihilatingIdealGraph (ZMod n)) ↔ HasOddHole (annihilatingDivisorGraph n) :=
  PaperLib.SimpleGraph.Iso.hasOddHole_iff (annihilatingIdealGraphIso n)

/-- The complement of the annihilating-ideal graph of `ZMod n` contains an odd hole if and only if
the complement of `annihilatingDivisorGraph n` contains an odd hole. -/
theorem hasOddHole_compl_annihilatingIdealGraph_zmod_iff_divisorGraph (n : ℕ) :
    HasOddHole (annihilatingIdealGraph (ZMod n))ᶜ ↔
      HasOddHole (annihilatingDivisorGraph n)ᶜ :=
  PaperLib.SimpleGraph.Iso.hasOddHole_iff (annihilatingIdealGraphIso n).compl

end Bridges

/-! ### Concrete non-vacuous examples -/

section ConcreteExamples

example : Ideal.span {(2 : ZMod 4)} ∈ annihilatingIdeals (ZMod 4) := by
  simpa only [Nat.cast_ofNat] using
    zmod_span_natCast_mem_annihilatingIdeals (n := 4) (m := 2) (by decide) (by decide) (by decide)

example :
    Ideal.span {(2 : ZMod 6)} ∈ annihilatingIdeals (ZMod 6) ∧
      Ideal.span {(3 : ZMod 6)} ∈ annihilatingIdeals (ZMod 6) ∧
      Ideal.span {(2 : ZMod 6)} ≠ Ideal.span {(3 : ZMod 6)} ∧
      (annihilatingIdealGraph (ZMod 6)).Adj
        ⟨Ideal.span {(2 : ZMod 6)}, by
          simpa only [Nat.cast_ofNat] using
            zmod_span_natCast_mem_annihilatingIdeals (n := 6) (m := 2)
              (by decide) (by decide) (by decide)⟩
        ⟨Ideal.span {(3 : ZMod 6)}, by
          simpa only [Nat.cast_ofNat] using
            zmod_span_natCast_mem_annihilatingIdeals (n := 6) (m := 3)
              (by decide) (by decide) (by decide)⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using
      zmod_span_natCast_mem_annihilatingIdeals (n := 6) (m := 2) (by decide) (by decide) (by decide)
  · simpa only [Nat.cast_ofNat] using
      zmod_span_natCast_mem_annihilatingIdeals (n := 6) (m := 3) (by decide) (by decide) (by decide)
  · intro h
    have heq : (2 : ℕ) = 3 := zmod_eq_of_span_natCast_eq (n := 6) (by decide) (by decide)
      (by simpa only [Nat.cast_ofNat] using h)
    omega
  · change (annihilatingIdealGraph (ZMod 6)).Adj
        ⟨Ideal.span {((2 : ℕ) : ZMod 6)}, _⟩ ⟨Ideal.span {((3 : ℕ) : ZMod 6)}, _⟩
    rw [zmod_annihilatingIdealGraph_adj_span_iff (n := 6) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]

example :
    Ideal.span {(3 : ZMod 12)} ∈ annihilatingIdeals (ZMod 12) ∧
      Ideal.span {(4 : ZMod 12)} ∈ annihilatingIdeals (ZMod 12) ∧
      Ideal.span {(2 : ZMod 12)} ≠ Ideal.span {(3 : ZMod 12)} ∧
      (annihilatingIdealGraph (ZMod 12)).Adj
        ⟨Ideal.span {(3 : ZMod 12)}, by
          simpa only [Nat.cast_ofNat] using
            zmod_span_natCast_mem_annihilatingIdeals (n := 12) (m := 3)
              (by decide) (by decide) (by decide)⟩
        ⟨Ideal.span {(4 : ZMod 12)}, by
          simpa only [Nat.cast_ofNat] using
            zmod_span_natCast_mem_annihilatingIdeals (n := 12) (m := 4)
              (by decide) (by decide) (by decide)⟩ ∧
      ¬ (annihilatingIdealGraph (ZMod 12)).Adj
        ⟨Ideal.span {(2 : ZMod 12)}, by
          simpa only [Nat.cast_ofNat] using
            zmod_span_natCast_mem_annihilatingIdeals (n := 12) (m := 2)
              (by decide) (by decide) (by decide)⟩
        ⟨Ideal.span {(3 : ZMod 12)}, by
          simpa only [Nat.cast_ofNat] using
            zmod_span_natCast_mem_annihilatingIdeals (n := 12) (m := 3)
              (by decide) (by decide) (by decide)⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using
      zmod_span_natCast_mem_annihilatingIdeals (n := 12) (m := 3)
        (by decide) (by decide) (by decide)
  · simpa only [Nat.cast_ofNat] using
      zmod_span_natCast_mem_annihilatingIdeals (n := 12) (m := 4)
        (by decide) (by decide) (by decide)
  · intro h
    have heq : (2 : ℕ) = 3 := zmod_eq_of_span_natCast_eq (n := 12) (by decide) (by decide)
      (by simpa only [Nat.cast_ofNat] using h)
    omega
  · change (annihilatingIdealGraph (ZMod 12)).Adj
        ⟨Ideal.span {((3 : ℕ) : ZMod 12)}, _⟩ ⟨Ideal.span {((4 : ℕ) : ZMod 12)}, _⟩
    rw [zmod_annihilatingIdealGraph_adj_span_iff (n := 12) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
  · change ¬ (annihilatingIdealGraph (ZMod 12)).Adj
        ⟨Ideal.span {((2 : ℕ) : ZMod 12)}, _⟩ ⟨Ideal.span {((3 : ℕ) : ZMod 12)}, _⟩
    rw [zmod_annihilatingIdealGraph_adj_span_iff (n := 12) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    decide

example :
    Ideal.span {(6 : ZMod 30)} ∈ annihilatingIdeals (ZMod 30) ∧
      Ideal.span {(10 : ZMod 30)} ∈ annihilatingIdeals (ZMod 30) ∧
      Ideal.span {(6 : ZMod 30)} ≠ Ideal.span {(10 : ZMod 30)} ∧
      (annihilatingIdealGraph (ZMod 30)).Adj
        ⟨Ideal.span {(6 : ZMod 30)}, by
          simpa only [Nat.cast_ofNat] using
            zmod_span_natCast_mem_annihilatingIdeals (n := 30) (m := 6)
              (by decide) (by decide) (by decide)⟩
        ⟨Ideal.span {(10 : ZMod 30)}, by
          simpa only [Nat.cast_ofNat] using
            zmod_span_natCast_mem_annihilatingIdeals (n := 30) (m := 10)
              (by decide) (by decide) (by decide)⟩ ∧
      ¬ (annihilatingIdealGraph (ZMod 30)).Adj
        ⟨Ideal.span {(3 : ZMod 30)}, by
          simpa only [Nat.cast_ofNat] using
            zmod_span_natCast_mem_annihilatingIdeals (n := 30) (m := 3)
              (by decide) (by decide) (by decide)⟩
        ⟨Ideal.span {(5 : ZMod 30)}, by
          simpa only [Nat.cast_ofNat] using
            zmod_span_natCast_mem_annihilatingIdeals (n := 30) (m := 5)
              (by decide) (by decide) (by decide)⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using
      zmod_span_natCast_mem_annihilatingIdeals (n := 30) (m := 6)
        (by decide) (by decide) (by decide)
  · simpa only [Nat.cast_ofNat] using
      zmod_span_natCast_mem_annihilatingIdeals (n := 30) (m := 10)
        (by decide) (by decide) (by decide)
  · intro h
    have heq : (6 : ℕ) = 10 := zmod_eq_of_span_natCast_eq (n := 30) (by decide) (by decide)
      (by simpa only [Nat.cast_ofNat] using h)
    omega
  · change (annihilatingIdealGraph (ZMod 30)).Adj
        ⟨Ideal.span {((6 : ℕ) : ZMod 30)}, _⟩ ⟨Ideal.span {((10 : ℕ) : ZMod 30)}, _⟩
    rw [zmod_annihilatingIdealGraph_adj_span_iff (n := 30) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    decide
  · change ¬ (annihilatingIdealGraph (ZMod 30)).Adj
        ⟨Ideal.span {((3 : ℕ) : ZMod 30)}, _⟩ ⟨Ideal.span {((5 : ℕ) : ZMod 30)}, _⟩
    rw [zmod_annihilatingIdealGraph_adj_span_iff (n := 30) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    decide

example :
    (annihilatingDivisorGraph 30).Adj
        ⟨6, by decide, by decide, by decide⟩ ⟨10, by decide, by decide, by decide⟩ ∧
      ¬ (annihilatingDivisorGraph 30).Adj
        ⟨3, by decide, by decide, by decide⟩ ⟨5, by decide, by decide, by decide⟩ := by
  decide

end ConcreteExamples

end Papers.arxiv_2108_12260
