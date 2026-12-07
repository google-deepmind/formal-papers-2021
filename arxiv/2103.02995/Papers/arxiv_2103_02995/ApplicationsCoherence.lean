module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert D. Gray, Nik Ruškuc, "ON GROUPS OF
   UNITS OF SPECIAL AND ONE-RELATOR INVERSE MONOIDS", arXiv:2103.02995v2,
   https://arxiv.org/abs/2103.02995, DOI: https://doi.org/10.1017/s1474748023000439. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02995.Applications
public import Papers.arxiv_2103_02995.Basic

import PaperLib.GroupTheory.Torsion.OneRelator.TorsionCoherence
import PaperLib.GroupTheory.Semigroup.ImmEUnitary
import TauCeti.GroupTheory.PresentedGroup

/-!
# Section 7 (Part 2) & Section 8: Positive Presentations, Coherence, and Power Relators

Formalizes the remainder of Section 7 (L2981–3175) and the
concluding power-relator observations of Section 8 (L3192–3194) of Gray and Ruškuc, *On groups
of units of special and one-relator inverse monoids* (`arXiv:2103.02995v2`):

- **Subsection 7.2 (Remark 7.4, L2981–2997)**: the commutator one-relator inverse monoid
  `CommutatorOneRelatorMonoid` whose group of units is trivial and whose right-unit submonoid is
  `Multiplicative (ℕ × ℕ)`, yet admits no free-product decomposition with any `FreeMonoid γ` or
  `FreeInverseMonoid γ`.
- **Subsection 7.3 (Theorem 7.5, Example 7.6, L3011–3116)**: general Tietze
  positive-relator doubling `posDoubledRelSet` / `constructionMonoidMEquivPosDoubled` and
  Grunewald's explicit $10$-generator, $19$-relator strictly positive $E$-unitary presentation
  `GrunewaldPosInverseMonoid` with non-finitely-presented group of units
  (`exists_finite_positive_specialInverseMonoid_units_not_fp`).
- **Subsection 7.4 (Theorems 7.7–7.9, L3134–3175)**:
  equivalence between Baumslag's one-relator coherence conjecture and finite presentability of units
  of $E$-unitary one-relator special inverse monoids (`oneRelatorCoherenceConjecture_of_units_fp`,
  `isCoherent_of_oneRelator_specialInverseMonoid_units_fp`,
  `oneRelatorCoherenceConjecture_iff_eUnitary_units_fp`), plus unconditional finite presentability
  for proper powers $r^m = 1$ ($m > 1$).
- **Section 8 (L3192–3194)**: coincidence of minimal invertible pieces of $r^k = 1$ and $r = 1$
  ($k \ge 1$) for one-relator special monoids via Adjan's overlap closure, and invertibility of
  minimal pieces of $\mathrm{Inv}\langle A \mid r^k = 1 \rangle$ in
  $\mathrm{Inv}\langle A \mid r = 1 \rangle$.

All proofs use standard Lean axioms together with the registered external megatheorems
`PaperLib.SpecialInverseMonoid.isEUnitary_of_isCyclicallyReduced` and
`PaperLib.Group.isCoherent_of_isOneRelatorGroup_of_isOfFinOrder` (with
`SpecialMonoid.adjan_adjanCode_eq_relatorMinimalPieces` proved unconditionally under standard Lean
axioms).
-/

public section

namespace Papers.arxiv_2103_02995

open PaperLib
open scoped commutatorElement
open PaperLib.FreeMonoid (toFreeGroup wordInv)
open FreeMonoid (idempotentChainWord)
open Monoid (Coprod rightUnitSubmonoid)
open Semigroup (BicyclicMonoid IsTwoSidedIdeal IsEUnitary)
open SpecialInverseMonoid (grayEmbedWord grayPrefixWordList grayPrefixFactor
  grayConstructionRelSet grayConstructionAltRelSet grayConstructionEquivAlt)

universe u v

private local instance instDecidableEqFreeMonoidAppsCoh {β : Type*} [DecidableEq β] :
    DecidableEq (FreeMonoid β) := FreeMonoid.toListEquiv.decidableEq

/-! ### 3C. Commutator One-Relator Inverse Monoid $\mathrm{Inv}\langle a, b \mid
a b a^{-1} b^{-1} = 1 \rangle$ -/

private def natProdLift {M : Type*} [Monoid M] (x y : M) (h : Commute x y) :
    Multiplicative (ℕ × ℕ) →* M where
  toFun z := x ^ (Multiplicative.toAdd z).1 * y ^ (Multiplicative.toAdd z).2
  map_one' := by simp
  map_mul' u v := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, pow_add]
    calc x ^ (Multiplicative.toAdd u).1 * x ^ (Multiplicative.toAdd v).1 *
          (y ^ (Multiplicative.toAdd u).2 * y ^ (Multiplicative.toAdd v).2)
        = x ^ (Multiplicative.toAdd u).1 *
          (x ^ (Multiplicative.toAdd v).1 * y ^ (Multiplicative.toAdd u).2) *
          y ^ (Multiplicative.toAdd v).2 := by simp only [mul_assoc]
      _ = x ^ (Multiplicative.toAdd u).1 * y ^ (Multiplicative.toAdd u).2 *
          (x ^ (Multiplicative.toAdd v).1 * y ^ (Multiplicative.toAdd v).2) := by
          rw [(h.pow_pow _ _).eq]; simp only [mul_assoc]

/-- Commutator relator word $a b a^{-1} b^{-1}$ on `Bool` (`false` for $a$, `true` for $b$). -/
def commRelWord : FreeMonoid (Bool × Bool) :=
  FreeMonoid.of (false, true) * FreeMonoid.of (true, true) *
    FreeMonoid.of (false, false) * FreeMonoid.of (true, false)

theorem commRelWord_def : commRelWord =
    FreeMonoid.of (false, true) * FreeMonoid.of (true, true) *
      FreeMonoid.of (false, false) * FreeMonoid.of (true, false) := by rfl

/-- The commutator one-relator special inverse monoid
$\mathrm{Inv}\langle a, b \mid a b a^{-1} b^{-1} = 1 \rangle$. -/
abbrev CommutatorOneRelatorMonoid : Type :=
  SpecialInverseMonoid ({commRelWord} : Set (FreeMonoid (Bool × Bool)))

/-- `commRelWord` is cyclically reduced. -/
theorem isCyclicallyReduced_commRelWord : FreeGroup.IsCyclicallyReduced commRelWord.toList := by
  rw [FreeGroup.isCyclicallyReduced_iff, commRelWord_def]
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append, List.nil_append]
  refine ⟨?_, by decide⟩
  rw [FreeGroup.isReduced_cons_cons, FreeGroup.isReduced_cons_cons, FreeGroup.isReduced_cons_cons]
  exact ⟨by decide, by decide, by decide, FreeGroup.IsReduced.singleton⟩

/-- `CommutatorOneRelatorMonoid` is $E$-unitary. -/
theorem isEUnitary_commutatorOneRelatorMonoid : IsEUnitary CommutatorOneRelatorMonoid :=
  SpecialInverseMonoid.isEUnitary_of_isCyclicallyReduced isCyclicallyReduced_commRelWord

/-- The right-unit submonoid of `CommutatorOneRelatorMonoid` is isomorphic to the rank-$2$ free
commutative monoid `Multiplicative (ℕ × ℕ)`. -/
noncomputable def rightUnitSubmonoidCommutatorEquiv :
    rightUnitSubmonoid CommutatorOneRelatorMonoid ≃* Multiplicative (ℕ × ℕ) := by
  let Q_c : Set (FreeMonoid (Bool × Bool)) := {commRelWord}
  let a : CommutatorOneRelatorMonoid := SpecialInverseMonoid.of Q_c false
  let b : CommutatorOneRelatorMonoid := SpecialInverseMonoid.of Q_c true
  have hrel : a * b * star a * star b = 1 := by
    simpa only [commRelWord_def, map_mul, SpecialInverseMonoid.mkWord_of_true,
      SpecialInverseMonoid.mkWord_of_false, a, b, mul_assoc] using
      SpecialInverseMonoid.mkWord_eq_one_of_mem Q_c (Set.mem_singleton commRelWord)
  have ha_ru : a ∈ rightUnitSubmonoid CommutatorOneRelatorMonoid :=
    Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr
      ⟨b * star a * star b, by simpa only [mul_assoc] using hrel⟩
  have haba_ru : a * b * star a ∈ rightUnitSubmonoid CommutatorOneRelatorMonoid :=
    Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr ⟨star b, hrel⟩
  have hb_ru : b ∈ rightUnitSubmonoid CommutatorOneRelatorMonoid := by
    refine Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr ⟨star (a * b * star a), ?_⟩
    simpa only [star_mul, star_star, star_one, mul_assoc] using congrArg star hrel
  have hinj := SpecialInverseMonoid.toPresentedGroupHom_injOn_rightUnitSubmonoid
    isEUnitary_commutatorOneRelatorMonoid
  let gA := PresentedGroup.mk (toFreeGroup '' Q_c) (FreeGroup.of false)
  let gB := PresentedGroup.mk (toFreeGroup '' Q_c) (FreeGroup.of true)
  have hG_rel : gA * gB * gA⁻¹ * gB⁻¹ = 1 := by
    have hm : PresentedGroup.mk (toFreeGroup '' Q_c) (toFreeGroup commRelWord) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr
        (Subgroup.subset_normalClosure ⟨commRelWord, Set.mem_singleton _, rfl⟩)
    simpa only [commRelWord_def, map_mul, FreeMonoid.toFreeGroup_of_true,
      FreeMonoid.toFreeGroup_of_false, map_inv, gA, gB] using hm
  have hG_conj : gA * gB * gA⁻¹ = gB := mul_inv_eq_one.mp hG_rel
  have hG_comm : gA * gB = gB * gA := by
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using congrArg (· * gA) hG_conj
  have hπa : SpecialInverseMonoid.toPresentedGroupHom Q_c a = gA := by
    change SpecialInverseMonoid.toPresentedGroupHom Q_c (SpecialInverseMonoid.of Q_c false) = _
    rw [SpecialInverseMonoid.toPresentedGroupHom_of]; rfl
  have hπb : SpecialInverseMonoid.toPresentedGroupHom Q_c b = gB := by
    change SpecialInverseMonoid.toPresentedGroupHom Q_c (SpecialInverseMonoid.of Q_c true) = _
    rw [SpecialInverseMonoid.toPresentedGroupHom_of]; rfl
  have hπ_star_a : SpecialInverseMonoid.toPresentedGroupHom Q_c (star a) = gA⁻¹ := by
    rw [← SpecialInverseMonoid.mkWord_of_false, SpecialInverseMonoid.toPresentedGroupHom_mkWord,
      FreeMonoid.toFreeGroup_of_false, map_inv]
  have haba_eq_b : a * b * star a = b := hinj haba_ru hb_ru
    (by rw [map_mul, map_mul, hπa, hπb, hπ_star_a, hG_conj])
  have hab_comm : a * b = b * a := hinj (Submonoid.mul_mem _ ha_ru hb_ru)
    (Submonoid.mul_mem _ hb_ru ha_ru) (by rw [map_mul, map_mul, hπa, hπb, hG_comm])
  let aR : rightUnitSubmonoid CommutatorOneRelatorMonoid := ⟨a, ha_ru⟩
  let bR : rightUnitSubmonoid CommutatorOneRelatorMonoid := ⟨b, hb_ru⟩
  let φ := natProdLift aR bR (Subtype.ext hab_comm)
  let πZ : CommutatorOneRelatorMonoid →* Multiplicative (ℤ × ℤ) :=
    SpecialInverseMonoid.toGroup Q_c
      (f := fun x ↦ if x then Multiplicative.ofAdd (0, 1) else Multiplicative.ofAdd (1, 0))
      fun r hr ↦ by
        rw [Set.mem_singleton_iff.mp hr, commRelWord_def, FreeMonoid.signedToFreeGroup_apply]
        simp only [map_mul, FreeMonoid.toFreeGroup_of_true, FreeMonoid.toFreeGroup_of_false,
          map_inv, FreeGroup.lift_apply_of, ↓reduceIte, Bool.false_eq_true]
        rw [← ofAdd_neg, ← ofAdd_neg, ← ofAdd_add, ← ofAdd_add, ← ofAdd_add]; rfl
  have hπZ_φ : ∀ m n : ℕ, πZ (φ (Multiplicative.ofAdd (m, n))).1 =
      Multiplicative.ofAdd ((m : ℤ), (n : ℤ)) := fun m n ↦ by
    have h1 : πZ a = Multiplicative.ofAdd (1, 0) :=
      SpecialInverseMonoid.toGroup_of Q_c _ false
    have h2 : πZ b = Multiplicative.ofAdd (0, 1) :=
      SpecialInverseMonoid.toGroup_of Q_c _ true
    change πZ (a ^ m * b ^ n) = _
    rw [map_mul, map_pow, map_pow, h1, h2, ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add]; simp
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    have h := congrArg (fun z : rightUnitSubmonoid _ ↦ πZ z.1) hxy
    rw [← ofAdd_toAdd x, ← ofAdd_toAdd y] at h ⊢; rw [hπZ_φ, hπZ_φ] at h
    have hp := Multiplicative.ofAdd.injective h
    exact congrArg Multiplicative.ofAdd
      (Prod.ext (Int.ofNat.inj (congrArg Prod.fst hp)) (Int.ofNat.inj (congrArg Prod.snd hp)))
  have hφ_surj : Function.Surjective φ := fun z ↦ by
    have hz : z.1 ∈ Submonoid.closure (SpecialInverseMonoid.prefixImages Q_c) := by
      rw [← SpecialInverseMonoid.rightUnitSubmonoid_eq_closure_prefixImages Q_c]; exact z.2
    have hsub : Submonoid.closure (SpecialInverseMonoid.prefixImages Q_c) ≤
        (MonoidHom.mrange φ).map (rightUnitSubmonoid CommutatorOneRelatorMonoid).subtype := by
      rw [Submonoid.closure_le]; intro m hm
      rcases SpecialInverseMonoid.mem_prefixImages_iff.mp hm with ⟨r, hr, p, hpr, rfl⟩
      rw [Set.mem_singleton_iff.mp hr, commRelWord_def] at hpr
      have hpr' : p.toList <+:
          [(false, true), (true, true), (false, false), (true, false)] := by
        simpa [FreeMonoid.toList_mul, FreeMonoid.toList_of] using hpr
      have hinits : p.toList ∈ [[], [(false, true)], [(false, true), (true, true)],
          [(false, true), (true, true), (false, false)],
          [(false, true), (true, true), (false, false), (true, false)]] :=
        (List.mem_inits _ _).mpr hpr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hinits
      rcases hinits with h0 | h1 | h2 | h3 | h4
      · rw [FreeMonoid.ext h0]; exact ⟨1, ⟨1, map_one φ⟩, rfl⟩
      · have hp : p = FreeMonoid.of (false, true) :=
          FreeMonoid.ext (by simp [h1, FreeMonoid.toList_of])
        rw [hp, SpecialInverseMonoid.mkWord_of_true]
        exact ⟨aR, ⟨Multiplicative.ofAdd (1, 0), by simp [φ, natProdLift]⟩, rfl⟩
      · have hp : p = FreeMonoid.of (false, true) * FreeMonoid.of (true, true) :=
          FreeMonoid.ext (by simp [h2, FreeMonoid.toList_mul, FreeMonoid.toList_of])
        rw [hp, map_mul, SpecialInverseMonoid.mkWord_of_true, SpecialInverseMonoid.mkWord_of_true]
        exact ⟨aR * bR, ⟨Multiplicative.ofAdd (1, 1), by simp [φ, natProdLift]⟩, rfl⟩
      · have hp : p = FreeMonoid.of (false, true) * FreeMonoid.of (true, true) *
            FreeMonoid.of (false, false) :=
          FreeMonoid.ext (by simp [h3, FreeMonoid.toList_mul, FreeMonoid.toList_of])
        rw [hp, map_mul, map_mul, SpecialInverseMonoid.mkWord_of_true,
          SpecialInverseMonoid.mkWord_of_true, SpecialInverseMonoid.mkWord_of_false]
        change a * b * star a ∈ _; rw [haba_eq_b]
        exact ⟨bR, ⟨Multiplicative.ofAdd (0, 1), by simp [φ, natProdLift]⟩, rfl⟩
      · have hp : p = commRelWord := by
          rw [commRelWord_def]
          exact FreeMonoid.ext (by simp [h4, FreeMonoid.toList_mul, FreeMonoid.toList_of])
        rw [hp, SpecialInverseMonoid.mkWord_eq_one_of_mem Q_c (Set.mem_singleton commRelWord)]
        exact ⟨1, ⟨1, map_one φ⟩, rfl⟩
    rcases hsub hz with ⟨y, ⟨x, rfl⟩, hyz⟩; exact ⟨x, Subtype.ext hyz⟩
  exact (MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm

/-- The rank-$2$ free commutative monoid `Multiplicative (ℕ × ℕ)` is finitely presented. -/
theorem isFinitelyPresented_multiplicative_nat_prod :
    Monoid.IsFinitelyPresented (Multiplicative (ℕ × ℕ)) := by
  let R : FreeMonoid (Fin 2) → FreeMonoid (Fin 2) → Prop :=
    fun u v ↦ u = FreeMonoid.of 0 * FreeMonoid.of 1 ∧ v = FreeMonoid.of 1 * FreeMonoid.of 0
  have hfin : Set.Finite {p : FreeMonoid (Fin 2) × FreeMonoid (Fin 2) | R p.1 p.2} :=
    (Set.finite_singleton (FreeMonoid.of 0 * FreeMonoid.of 1,
      FreeMonoid.of 1 * FreeMonoid.of 0)).subset fun ⟨_, _⟩ ⟨hu, hv⟩ ↦ Prod.ext hu hv
  let toPM := natProdLift (PresentedMonoid.of R 0) (PresentedMonoid.of R 1)
    (PresentedMonoid.mk_eq_mk_of_rel ⟨rfl, rfl⟩)
  let fromPM : PresentedMonoid R →* Multiplicative (ℕ × ℕ) :=
    PresentedMonoid.lift (fun i : Fin 2 ↦ match i with
        | 0 => Multiplicative.ofAdd (1, 0) | 1 => Multiplicative.ofAdd (0, 1))
      fun u v ⟨hu, hv⟩ ↦ by subst hu; subst hv; simp [← ofAdd_add]
  refine Monoid.isFinitelyPresented_iff.mpr ⟨2, R, hfin, ⟨MonoidHom.toMulEquiv toPM fromPM ?_
    (PresentedMonoid.ext R fun i ↦ by fin_cases i <;> simp [toPM, fromPM, natProdLift])⟩⟩
  refine MonoidHom.ext fun x ↦ ?_
  rw [← ofAdd_toAdd x]; rcases Multiplicative.toAdd x with ⟨m, n⟩
  change fromPM (PresentedMonoid.of R 0 ^ m * PresentedMonoid.of R 1 ^ n) =
    Multiplicative.ofAdd (m, n)
  have h0 : fromPM (PresentedMonoid.of R 0) = Multiplicative.ofAdd (1, 0) :=
    PresentedMonoid.lift_of _ _
  have h1 : fromPM (PresentedMonoid.of R 1) = Multiplicative.ofAdd (0, 1) :=
    PresentedMonoid.lift_of _ _
  rw [map_mul, map_pow, map_pow, h0, h1, ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add]; simp

/-- The right-unit submonoid of `CommutatorOneRelatorMonoid` is finitely presented. -/
theorem isFinitelyPresented_rightUnitSubmonoid_commutatorOneRelatorMonoid :
    Monoid.IsFinitelyPresented (rightUnitSubmonoid CommutatorOneRelatorMonoid) :=
  isFinitelyPresented_multiplicative_nat_prod.of_mulEquiv rightUnitSubmonoidCommutatorEquiv.symm

/-- The group of units of `CommutatorOneRelatorMonoid` is trivial. -/
theorem subsingleton_units_commutatorOneRelatorMonoid :
    Subsingleton CommutatorOneRelatorMonoidˣ := ⟨fun u₁ u₂ ↦ by
  suffices h1 : ∀ u : CommutatorOneRelatorMonoidˣ, u = 1 by rw [h1 u₁, h1 u₂]
  intro u
  have hu : (u : CommutatorOneRelatorMonoid) ∈ rightUnitSubmonoid CommutatorOneRelatorMonoid :=
    Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr ⟨↑u⁻¹, u.mul_inv⟩
  have hinv : (↑u⁻¹ : CommutatorOneRelatorMonoid) ∈ rightUnitSubmonoid CommutatorOneRelatorMonoid :=
    Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr ⟨u, u.inv_mul⟩
  have hmul : rightUnitSubmonoidCommutatorEquiv (⟨u, hu⟩ * ⟨↑u⁻¹, hinv⟩) = 1 := by
    rw [show (⟨(u : CommutatorOneRelatorMonoid), hu⟩ : rightUnitSubmonoid _) * ⟨↑u⁻¹, hinv⟩ = 1 from
      Subtype.ext u.mul_inv, map_one]
  rw [map_mul] at hmul; have hadd := congrArg Multiplicative.toAdd hmul
  have hfst : (Multiplicative.toAdd (rightUnitSubmonoidCommutatorEquiv ⟨u, hu⟩)).1 = 0 := by
    have hf := congrArg Prod.fst hadd; simp only [toAdd_mul, toAdd_one, Prod.fst_add,
      Prod.fst_zero, Nat.add_eq_zero_iff] at hf; exact hf.1
  have hsnd : (Multiplicative.toAdd (rightUnitSubmonoidCommutatorEquiv ⟨u, hu⟩)).2 = 0 := by
    have hs := congrArg Prod.snd hadd; simp only [toAdd_mul, toAdd_one, Prod.snd_add,
      Prod.snd_zero, Nat.add_eq_zero_iff] at hs; exact hs.1
  exact Units.ext (congrArg Subtype.val (rightUnitSubmonoidCommutatorEquiv.injective
    ((Multiplicative.toAdd.injective (Prod.ext hfst hsnd)).trans (map_one _).symm)))⟩

/-- The group of units of `CommutatorOneRelatorMonoid` is finitely presented. -/
theorem isFinitelyPresented_units_commutatorOneRelatorMonoid :
    Group.IsFinitelyPresented CommutatorOneRelatorMonoidˣ := by
  have := subsingleton_units_commutatorOneRelatorMonoid
  exact Group.isFinitelyPresented_iff_monoid_isFinitelyPresented.mpr
    (Monoid.isFinitelyPresented_of_finite CommutatorOneRelatorMonoidˣ)

private def coprodSubsingletonLeftEquiv {G : Type u} {N : Type v} [Monoid G] [Monoid N]
    [Subsingleton G] : Coprod G N ≃* N :=
  MonoidHom.toMulEquiv (Coprod.lift (1 : G →* N) (MonoidHom.id N)) Coprod.inr
    (Coprod.hom_ext (MonoidHom.ext fun g ↦ by rw [Subsingleton.elim g 1]; simp)
      (MonoidHom.ext fun n ↦ by simp))
    (MonoidHom.ext fun n ↦ by simp)

/-- Even though both `CommutatorOneRelatorMonoidˣ` and
`rightUnitSubmonoid CommutatorOneRelatorMonoid` are finitely presented, for every alphabet `γ`
there is no isomorphism `rightUnitSubmonoid CommutatorOneRelatorMonoid ≃*
CommutatorOneRelatorMonoidˣ ∗ FreeMonoid γ`. -/
theorem not_rightUnitSubmonoid_commutator_mulEquiv_coprod_freeMonoid (γ : Type v) :
    ¬ Nonempty (rightUnitSubmonoid CommutatorOneRelatorMonoid ≃*
      Coprod CommutatorOneRelatorMonoidˣ (FreeMonoid γ)) := by
  rintro ⟨e₀⟩
  have := subsingleton_units_commutatorOneRelatorMonoid
  let e : Multiplicative (ℕ × ℕ) ≃* FreeMonoid γ :=
    rightUnitSubmonoidCommutatorEquiv.symm.trans (e₀.trans coprodSubsingletonLeftEquiv)
  by_cases hsub : Subsingleton γ
  · let u := e (Multiplicative.ofAdd (1, 0)); let v := e (Multiplicative.ofAdd (0, 1))
    have hu_ne : u ≠ 1 := fun h ↦ absurd (congrArg Prod.fst (Multiplicative.ofAdd.injective
      (e.injective (h.trans (map_one e).symm)))) (by decide)
    have hv_ne : v ≠ 1 := fun h ↦ absurd (congrArg Prod.snd (Multiplicative.ofAdd.injective
      (e.injective (h.trans (map_one e).symm)))) (by decide)
    cases hlist : u.toList with
    | nil => exact hu_ne (FreeMonoid.ext hlist)
    | cons c₀ _ =>
      have hpow_eq : ∀ w : FreeMonoid γ, w = FreeMonoid.of c₀ ^ w.toList.length := fun w ↦ by
        induction w using FreeMonoid.inductionOn' with
        | one => simp
        | of_mul c rest ih =>
          rw [hsub.elim c c₀, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
            List.length_cons, pow_succ', ← ih]
      have hpow_comm : u ^ v.toList.length = v ^ u.toList.length := by
        conv_lhs => rw [hpow_eq u]
        conv_rhs => rw [hpow_eq v]
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      have heq : Multiplicative.ofAdd (1, 0) ^ v.toList.length =
          Multiplicative.ofAdd (0, 1) ^ u.toList.length :=
        e.injective (by simpa only [map_pow] using hpow_comm)
      rw [← ofAdd_nsmul, ← ofAdd_nsmul] at heq
      have hfst : v.toList.length = 0 := by
        simpa [hlist] using congrArg Prod.fst (Multiplicative.ofAdd.injective heq)
      exact hv_ne (FreeMonoid.ext (List.length_eq_zero_iff.mp hfst))
  · rw [not_subsingleton_iff_nontrivial] at hsub
    rcases exists_pair_ne γ with ⟨x, y, hxy⟩
    have hcomm : FreeMonoid.of x * FreeMonoid.of y = FreeMonoid.of y * FreeMonoid.of x := by
      calc FreeMonoid.of x * FreeMonoid.of y
          = e (e.symm (FreeMonoid.of x) * e.symm (FreeMonoid.of y)) := by simp
        _ = e (e.symm (FreeMonoid.of y) * e.symm (FreeMonoid.of x)) := congrArg e (mul_comm _ _)
        _ = FreeMonoid.of y * FreeMonoid.of x := by simp
    have hlist := congrArg FreeMonoid.toList hcomm
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
      List.cons.injEq] at hlist
    exact hxy hlist.1

/-- For every alphabet `γ`, there is also no isomorphism
`rightUnitSubmonoid CommutatorOneRelatorMonoid ≃*
CommutatorOneRelatorMonoidˣ ∗ FreeInverseMonoid γ`. -/
theorem not_rightUnitSubmonoid_commutator_mulEquiv_coprod_freeInverseMonoid (γ : Type v) :
    ¬ Nonempty (rightUnitSubmonoid CommutatorOneRelatorMonoid ≃*
      Coprod CommutatorOneRelatorMonoidˣ (FreeInverseMonoid γ)) := by
  rintro ⟨e₀⟩
  have := subsingleton_units_commutatorOneRelatorMonoid
  let e : Multiplicative (ℕ × ℕ) ≃* FreeInverseMonoid γ :=
    rightUnitSubmonoidCommutatorEquiv.symm.trans (e₀.trans coprodSubsingletonLeftEquiv)
  by_cases hemp : IsEmpty γ
  · have htriv : ∀ z : FreeInverseMonoid γ, z = 1 := fun z ↦ by
      obtain ⟨w, rfl⟩ := FreeInverseMonoid.surjective_mk z
      cases hw : w.toList with
      | nil => rw [show w = 1 from FreeMonoid.ext hw, map_one]
      | cons p _ => exact hemp.elim p.1
    exact absurd (congrArg Prod.fst (Multiplicative.ofAdd.injective
      (e.injective ((htriv (e (Multiplicative.ofAdd (1, 0)))).trans (map_one e).symm)))) (by decide)
  · rw [not_isEmpty_iff] at hemp; rcases hemp with ⟨c₀⟩
    let x := FreeInverseMonoid.of c₀; let y := star (FreeInverseMonoid.of c₀)
    have hxy_comm : x * y = y * x := by
      calc x * y = e (e.symm x * e.symm y) := by simp
        _ = e (e.symm y * e.symm x) := congrArg e (mul_comm _ _)
        _ = y * x := by simp
    let πB : FreeInverseMonoid γ →* BicyclicMonoid :=
      FreeInverseMonoid.lift fun _ ↦ BicyclicMonoid.p
    have hπ_xy := congrArg πB hxy_comm
    have hπx : πB x = BicyclicMonoid.p := FreeInverseMonoid.lift_of _ c₀
    have hπy : πB y = BicyclicMonoid.q :=
      (InverseSemigroup.map_star πB.toMulHom x).trans (by simp [hπx])
    rw [map_mul, map_mul, hπx, hπy] at hπ_xy
    exact BicyclicMonoid.not_comm hπ_xy

/-! ## 4. Positive-Relator Special Inverse Monoid with Non-FP Group of Units -/

/-- Positive-alphabet doubling map sending each signed letter `p : Option α × Bool` to the
strictly positive letter `(p, true)` on the doubled alphabet `Option α × Bool`. -/
def posDoubleWord {α : Type u} :
    FreeMonoid (Option α × Bool) →* FreeMonoid ((Option α × Bool) × Bool) := posSignedEmbed

theorem posDoubleWord_def {α : Type u} : (posDoubleWord (α := α)) = posSignedEmbed := by rfl

@[simp] theorem posDoubleWord_of {α : Type u} (p : Option α × Bool) :
    posDoubleWord (FreeMonoid.of p) = FreeMonoid.of (p, true) := by simp [posDoubleWord]

/-- Strictly positive relator set on the doubled alphabet `Option α × Bool` obtained from
`grayConstructionAltRelSet A W r₁ Q'` by replacing formal inverses with doubled generators and
adjoining `t t' = 1`. -/
def posDoubledRelSet {α : Type u} (A : List α) (W : List (FreeMonoid (α × Bool)))
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool))) :
    Set (FreeMonoid ((Option α × Bool) × Bool)) :=
  insert (posDoubleWord (FreeMonoid.of (none, true) * FreeMonoid.of (none, false)))
    (posDoubleWord '' grayConstructionAltRelSet A W r₁ Q')

theorem posDoubledRelSet_def {α : Type u} (A : List α) (W : List (FreeMonoid (α × Bool)))
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool))) :
    posDoubledRelSet A W r₁ Q' =
      insert (posDoubleWord (FreeMonoid.of (none, true) * FreeMonoid.of (none, false)))
        (posDoubleWord '' grayConstructionAltRelSet A W r₁ Q') := by rfl

/-- Finiteness of `posDoubledRelSet A W r₁ Q'` whenever `Q'` is finite. -/
theorem finite_posDoubledRelSet {α : Type u} (A : List α) (W : List (FreeMonoid (α × Bool)))
    (r₁ : FreeMonoid (α × Bool)) {Q' : Set (FreeMonoid (α × Bool))} (hQ' : Q'.Finite) :
    (posDoubledRelSet A W r₁ Q').Finite := by
  rw [posDoubledRelSet_def]
  have halt : (grayConstructionAltRelSet A W r₁ Q').Finite := by
    rw [SpecialInverseMonoid.grayConstructionAltRelSet_def]
    exact (((hQ'.insert r₁).image _).union ((List.finite_toSet _).image _))
  exact (halt.image _).insert _

/-- Every relator in `posDoubledRelSet A W r₁ Q'` is nonempty, strictly positive, and cyclically
reduced whenever `r₁ ≠ 1` and every `q ∈ Q'` is nonempty. -/
theorem posDoubledRelSet_positive_and_cyclicallyReduced {α : Type u} (A : List α)
    (W : List (FreeMonoid (α × Bool))) {r₁ : FreeMonoid (α × Bool)} (hr₁ : r₁ ≠ 1)
    {Q' : Set (FreeMonoid (α × Bool))} (hQ' : ∀ q ∈ Q', q ≠ 1) :
    ∀ r ∈ posDoubledRelSet A W r₁ Q',
      r ≠ 1 ∧ (∀ p ∈ r.toList, p.2 = true) ∧ FreeGroup.IsCyclicallyReduced r.toList := by
  have hpos_ne : ∀ u : FreeMonoid (Option α × Bool), u ≠ 1 → posDoubleWord u ≠ 1 := by
    intro u hu h1; apply hu; apply FreeMonoid.ext
    have hl := congrArg FreeMonoid.toList h1
    rwa [posDoubleWord_def, toList_posSignedEmbed, FreeMonoid.toList_one, List.map_eq_nil_iff] at hl
  intro r hr
  have hpos : ∀ p ∈ r.toList, p.2 = true := by
    rcases hr with rfl | ⟨u, -, rfl⟩ <;> exact forall_snd_true_of_posSignedEmbed _
  refine ⟨?_, hpos, isCyclicallyReduced_of_forall_snd_true hpos⟩
  rcases hr with rfl | ⟨u, hu, rfl⟩
  · exact hpos_ne _ (by intro h; have := congrArg FreeMonoid.toList h; simp at this)
  · refine hpos_ne u ?_
    rcases hu with ⟨q, hq, rfl⟩ | ⟨v, hv, rfl⟩
    · intro h1
      have hq1 : q = 1 := grayEmbedWord_injective (h1.trans (map_one _).symm)
      rcases hq with rfl | hq' <;> [exact hr₁ hq1; exact hQ' q hq' hq1]
    · intro h1
      have hv1 : v = 1 := FreeMonoid.ext <| by
        have hl := congrArg FreeMonoid.toList h1
        rw [FreeMonoid.toList_mul] at hl; exact (List.append_eq_nil_iff.mp hl).1
      rw [SpecialInverseMonoid.grayPrefixWordList_def] at hv
      rcases List.mem_append.mp hv with h12 | h3
      · rcases List.mem_append.mp h12 with h1' | h2'
        · rcases List.mem_map.mp h1' with ⟨_, -, rfl⟩
          have := congrArg FreeMonoid.toList hv1; simp at this
        · rcases List.mem_map.mp h2' with ⟨_, -, rfl⟩
          have := congrArg FreeMonoid.toList hv1; simp at this
      · rcases List.mem_map.mp h3 with ⟨_, -, rfl⟩
        have := congrArg FreeMonoid.toList hv1; simp at this

/-- Tietze positive-relator doubling isomorphism: when `hA : ∀ a : α, a ∈ A` and `hW : W ≠ []`,
`ConstructionMonoidM A W r₁ Q'` is canonically isomorphic to the strictly-positive-relator
special inverse monoid `SpecialInverseMonoid (posDoubledRelSet A W r₁ Q')`. -/
def constructionMonoidMEquivPosDoubled {α : Type u} (A : List α) (hA : ∀ a : α, a ∈ A)
    {W : List (FreeMonoid (α × Bool))} (hW : W ≠ [])
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool))) :
    ConstructionMonoidM A W r₁ Q' ≃* SpecialInverseMonoid (posDoubledRelSet A W r₁ Q') := by
  let Q_alt := grayConstructionAltRelSet A W r₁ Q'; let Q_pos := posDoubledRelSet A W r₁ Q'
  have hstar_pos : ∀ x : Option α,
      SpecialInverseMonoid.of Q_pos (x, false) = star (SpecialInverseMonoid.of Q_pos (x, true)) :=
    fun x ↦ InverseMonoid.eq_star_of_mul_eq_one <| by
      have hmem : posDoubleWord (FreeMonoid.of (x, true) * FreeMonoid.of (x, false)) ∈ Q_pos := by
        cases x with
        | none => exact Set.mem_insert _ _
        | some a =>
          refine Set.mem_insert_of_mem _
            (Set.mem_image_of_mem _ (Or.inr ⟨FreeMonoid.of (some a, true), ?_, rfl⟩))
          rw [SpecialInverseMonoid.grayPrefixWordList_def]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨a, hA a, rfl⟩))
      simpa only [map_mul, posDoubleWord_of, SpecialInverseMonoid.mkWord_of_true] using
        SpecialInverseMonoid.mkWord_eq_one_of_mem Q_pos hmem
  have heval_pos : ∀ u : FreeMonoid (Option α × Bool),
      FreeInverseMonoid.evalSignedWord (fun x ↦ SpecialInverseMonoid.of Q_pos (x, true)) u =
        SpecialInverseMonoid.mkWord Q_pos (posDoubleWord u) := fun u ↦ by
    induction u using FreeMonoid.inductionOn' with
    | one => simp
    | of_mul p v ih => rcases p with ⟨x, false | true⟩ <;> simp [ih, hstar_pos]
  let φ : SpecialInverseMonoid Q_alt →* SpecialInverseMonoid Q_pos :=
    SpecialInverseMonoid.lift Q_alt (f := fun x ↦ SpecialInverseMonoid.of Q_pos (x, true))
      fun u hu ↦ by
        rw [heval_pos]
        exact SpecialInverseMonoid.mkWord_eq_one_of_mem Q_pos
          (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hu))
  let g : Option α × Bool → SpecialInverseMonoid Q_alt := fun p ↦
    if p.2 then SpecialInverseMonoid.of Q_alt p.1 else star (SpecialInverseMonoid.of Q_alt p.1)
  have heval_alt : ∀ u : FreeMonoid (Option α × Bool),
      FreeInverseMonoid.evalSignedWord g (posDoubleWord u) = SpecialInverseMonoid.mkWord Q_alt u :=
    fun u ↦ by
      induction u using FreeMonoid.inductionOn' with
      | one => simp
      | of_mul p v ih => rcases p with ⟨x, false | true⟩ <;> simp [g, ih]
  have ht_one : SpecialInverseMonoid.of Q_alt none * star (SpecialInverseMonoid.of Q_alt none) =
      1 := by
    rcases List.exists_mem_of_ne_nil W hW with ⟨w, hw⟩
    let u := FreeMonoid.of (none, true) * grayEmbedWord w * FreeMonoid.of (none, false)
    have hu_mem : u * wordInv u ∈ Q_alt := Or.inr ⟨u, by
      rw [SpecialInverseMonoid.grayPrefixWordList_def]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨w, hw, rfl⟩)), rfl⟩
    have hru :
        SpecialInverseMonoid.of Q_alt none ∈ rightUnitSubmonoid (SpecialInverseMonoid Q_alt) :=
      Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr
        ⟨SpecialInverseMonoid.mkWord _ (grayEmbedWord w * FreeMonoid.of (none, false) * wordInv u),
          by simpa only [u, map_mul, SpecialInverseMonoid.mkWord_of_true, mul_assoc] using
            SpecialInverseMonoid.mkWord_eq_one_of_mem Q_alt hu_mem⟩
    exact Monoid.mem_rightUnitSubmonoid_iff_mul_star_eq_one.mp hru
  let ψ : SpecialInverseMonoid Q_pos →* SpecialInverseMonoid Q_alt :=
    SpecialInverseMonoid.lift Q_pos (f := g) fun r hr ↦ by
      rcases hr with rfl | ⟨u, hu, rfl⟩
      · rw [heval_alt]; simpa using ht_one
      · rw [heval_alt]; exact SpecialInverseMonoid.mkWord_eq_one_of_mem Q_alt hu
  refine (constructionMonoidMEquivAlt A W r₁ Q').trans <|
    MonoidHom.toMulEquiv φ ψ (SpecialInverseMonoid.hom_ext Q_alt fun x ↦ ?_)
      (SpecialInverseMonoid.hom_ext Q_pos fun ⟨x, b⟩ ↦ ?_)
  · change ψ (φ (SpecialInverseMonoid.of Q_alt x)) = _
    rw [SpecialInverseMonoid.lift_of, SpecialInverseMonoid.lift_of]; simp [g]; rfl
  · cases b
    · have hψ : ψ (SpecialInverseMonoid.of Q_pos (x, false)) =
          star (SpecialInverseMonoid.of Q_alt x) := SpecialInverseMonoid.lift_of Q_pos _ (x, false)
      have hφ_st : φ (star (SpecialInverseMonoid.of Q_alt x)) =
          star (φ (SpecialInverseMonoid.of Q_alt x)) :=
        InverseSemigroup.map_star φ.toMulHom (SpecialInverseMonoid.of Q_alt x)
      change φ (ψ (SpecialInverseMonoid.of Q_pos (x, false))) = _
      rw [hψ, hφ_st, hstar_pos]; simp [φ]; rfl
    · change φ (ψ (SpecialInverseMonoid.of Q_pos (x, true))) = _
      rw [SpecialInverseMonoid.lift_of]; simp [g, φ]; rfl

/-! ### Grunewald's Explicit $10$-Generator, $19$-Relator Positive Example -/

/-- The $4$-element alphabet list `[inl true, inl false, inr true, inr false]` on `Bool ⊕ Bool`. -/
def grunewaldAlphabetList : List (Bool ⊕ Bool) :=
  [Sum.inl true, Sum.inl false, Sum.inr true, Sum.inr false]

/-- Cross-factor commutator word $c_i d_j c_i^{-1} d_j^{-1}$ on `Bool ⊕ Bool`. -/
def grunewaldCommWord (a b : Bool) : FreeMonoid ((Bool ⊕ Bool) × Bool) :=
  FreeMonoid.of (Sum.inl a, true) * FreeMonoid.of (Sum.inr b, true) *
    FreeMonoid.of (Sum.inl a, false) * FreeMonoid.of (Sum.inr b, false)

/-- Remaining $3$ commutator words complementing `grunewaldCommWord true true`. -/
def grunewaldRemCommSet : Set (FreeMonoid ((Bool ⊕ Bool) × Bool)) :=
  {grunewaldCommWord true false, grunewaldCommWord false true, grunewaldCommWord false false}

/-- Symmetric $6$-word list $\{c_1 d_1, c_2, d_2, d_1^{-1} c_1^{-1}, c_2^{-1}, d_2^{-1}\}$
generating Grunewald's non-finitely-presented subgroup inside $F_2 \times F_2$. -/
def grunewaldSymmWordList : List (FreeMonoid ((Bool ⊕ Bool) × Bool)) :=
  [FreeMonoid.of (Sum.inl true, true) * FreeMonoid.of (Sum.inr true, true),
   FreeMonoid.of (Sum.inl false, true), FreeMonoid.of (Sum.inr false, true),
   FreeMonoid.of (Sum.inr true, false) * FreeMonoid.of (Sum.inl true, false),
   FreeMonoid.of (Sum.inl false, false), FreeMonoid.of (Sum.inr false, false)]

private abbrev gGenC (i : Bool) : FreeMonoid ((Option (Bool ⊕ Bool) × Bool) × Bool) :=
  FreeMonoid.of ((some (Sum.inl i), true), true)

private abbrev gGenCapC (i : Bool) : FreeMonoid ((Option (Bool ⊕ Bool) × Bool) × Bool) :=
  FreeMonoid.of ((some (Sum.inl i), false), true)

private abbrev gGenD (j : Bool) : FreeMonoid ((Option (Bool ⊕ Bool) × Bool) × Bool) :=
  FreeMonoid.of ((some (Sum.inr j), true), true)

private abbrev gGenCapD (j : Bool) : FreeMonoid ((Option (Bool ⊕ Bool) × Bool) × Bool) :=
  FreeMonoid.of ((some (Sum.inr j), false), true)

private abbrev gGenT : FreeMonoid ((Option (Bool ⊕ Bool) × Bool) × Bool) :=
  FreeMonoid.of ((none, true), true)

private abbrev gGenCapT : FreeMonoid ((Option (Bool ⊕ Bool) × Bool) × Bool) :=
  FreeMonoid.of ((none, false), true)

/-- Explicit $19$-element positive relator list on the $10$-element alphabet
`Option (Bool ⊕ Bool) × Bool`: `c_i C_i = 1`, `C_i c_i = 1`, `d_i D_i = 1`, `D_i d_i = 1`,
`t T = 1`, `c_i d_j C_i D_j = 1`, `t c_2 T t C_2 T = 1`, `t C_2 T t c_2 T = 1`,
`t d_2 T t D_2 T = 1`, `t D_2 T t d_2 T = 1`, `t c_1 d_1 T t D_1 C_1 T = 1`, and
`t D_1 C_1 T t c_1 d_1 T = 1`. -/
def grunewaldExplicitPosRelList : List (FreeMonoid ((Option (Bool ⊕ Bool) × Bool) × Bool)) :=
  [gGenC true * gGenCapC true, gGenCapC true * gGenC true,
   gGenC false * gGenCapC false, gGenCapC false * gGenC false,
   gGenD true * gGenCapD true, gGenCapD true * gGenD true,
   gGenD false * gGenCapD false, gGenCapD false * gGenD false,
   gGenT * gGenCapT,
   gGenC true * gGenD true * gGenCapC true * gGenCapD true,
   gGenC true * gGenD false * gGenCapC true * gGenCapD false,
   gGenC false * gGenD true * gGenCapC false * gGenCapD true,
   gGenC false * gGenD false * gGenCapC false * gGenCapD false,
   gGenT * gGenC false * gGenCapT * gGenT * gGenCapC false * gGenCapT,
   gGenT * gGenCapC false * gGenCapT * gGenT * gGenC false * gGenCapT,
   gGenT * gGenD false * gGenCapT * gGenT * gGenCapD false * gGenCapT,
   gGenT * gGenCapD false * gGenCapT * gGenT * gGenD false * gGenCapT,
   gGenT * gGenC true * gGenD true * gGenCapT * gGenT * gGenCapD true * gGenCapC true * gGenCapT,
   gGenT * gGenCapD true * gGenCapC true * gGenCapT * gGenT * gGenC true * gGenD true * gGenCapT]

/-- Explicit $19$-relator strictly positive relator set `{r | r ∈ grunewaldExplicitPosRelList}`. -/
def grunewaldExplicitPosRelSet : Set (FreeMonoid ((Option (Bool ⊕ Bool) × Bool) × Bool)) :=
  {r | r ∈ grunewaldExplicitPosRelList}

theorem grunewaldExplicitPosRelSet_def :
    grunewaldExplicitPosRelSet = {r | r ∈ grunewaldExplicitPosRelList} := by rfl

/-- The Tietze-doubled positive relator set `posDoubledRelSet` for Grunewald's input coincides
with `grunewaldExplicitPosRelSet`. -/
theorem posDoubledRelSet_grunewald_eq :
    posDoubledRelSet grunewaldAlphabetList grunewaldSymmWordList
      (grunewaldCommWord true true) grunewaldRemCommSet = grunewaldExplicitPosRelSet := by
  let L_src : List (FreeMonoid ((Option (Bool ⊕ Bool) × Bool) × Bool)) :=
    posDoubleWord (FreeMonoid.of (none, true) * FreeMonoid.of (none, false)) ::
      ([grunewaldCommWord true true, grunewaldCommWord true false,
        grunewaldCommWord false true, grunewaldCommWord false false].map
          (fun q ↦ posDoubleWord (grayEmbedWord q)) ++
        (grayPrefixWordList grunewaldAlphabetList grunewaldSymmWordList).map
          (fun u ↦ posDoubleWord (u * wordInv u)))
  have hmem_src : ∀ r, r ∈ posDoubledRelSet grunewaldAlphabetList grunewaldSymmWordList
      (grunewaldCommWord true true) grunewaldRemCommSet ↔ r ∈ L_src := by
    intro r
    simp only [posDoubledRelSet_def, SpecialInverseMonoid.grayConstructionAltRelSet_def,
      grunewaldRemCommSet, L_src, Set.mem_insert_iff, Set.mem_image, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_ofPred, List.mem_cons, List.mem_append, List.mem_map]
    exact ⟨by rintro (rfl | ⟨u, (⟨q, hq, rfl⟩ | ⟨v, hv, rfl⟩), rfl⟩);
              exacts [Or.inl rfl, Or.inr (Or.inl ⟨q, by simpa using hq, rfl⟩),
                Or.inr (Or.inr ⟨v, hv, rfl⟩)],
      by rintro (rfl | ⟨q, hq, rfl⟩ | ⟨v, hv, rfl⟩);
         exacts [Or.inl rfl, Or.inr ⟨grayEmbedWord q, Or.inl ⟨q, by simpa using hq, rfl⟩, rfl⟩,
           Or.inr ⟨v * wordInv v, Or.inr ⟨v, hv, rfl⟩, rfl⟩]⟩
  let L1 : List (List ((Option (Bool ⊕ Bool) × Bool) × Bool)) := L_src.map FreeMonoid.toList
  let L2 : List (List ((Option (Bool ⊕ Bool) × Bool) × Bool)) :=
    grunewaldExplicitPosRelList.map FreeMonoid.toList
  have hL_mem_iff : (∀ xs ∈ L1, xs ∈ L2) ∧ (∀ xs ∈ L2, xs ∈ L1) := by
    dsimp only [L1, L2, L_src, grunewaldExplicitPosRelList, gGenC, gGenCapC, gGenD, gGenCapD,
      gGenT, gGenCapT]
    simp only [posDoubleWord_def, grunewaldAlphabetList, grunewaldSymmWordList,
      grunewaldCommWord, SpecialInverseMonoid.grayPrefixWordList_def, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, map_mul, FreeMonoid.wordInv_mul, FreeMonoid.wordInv_of,
      FreeMonoid.signedInv_mk, SpecialInverseMonoid.grayEmbedWord_of, posSignedEmbed_of,
      FreeMonoid.toList_mul, FreeMonoid.toList_of, Bool.not_true, Bool.not_false]
    decide
  ext r
  rw [hmem_src, grunewaldExplicitPosRelSet_def, Set.mem_ofPred_eq,
    ← List.mem_map_of_injective FreeMonoid.toListEquiv.injective (l := L_src),
    ← List.mem_map_of_injective FreeMonoid.toListEquiv.injective (l := grunewaldExplicitPosRelList)]
  exact ⟨fun hr ↦ hL_mem_iff.1 r.toList hr, fun hr ↦ hL_mem_iff.2 r.toList hr⟩

/-- The $10$-generator, $19$-relator strictly positive special inverse monoid from Grunewald's
subgroup of $F_2 \times F_2$. -/
abbrev GrunewaldPosInverseMonoid : Type := SpecialInverseMonoid grunewaldExplicitPosRelSet

private lemma mem_grunewaldAlphabetList (x : Bool ⊕ Bool) : x ∈ grunewaldAlphabetList := by
  rcases x with (_ | _) | (_ | _) <;> decide

private lemma symm_grunewaldSymmWordList :
    ∀ w ∈ grunewaldSymmWordList, wordInv w ∈ grunewaldSymmWordList := by decide

/-- The $10$-generator alphabet `Option (Bool ⊕ Bool) × Bool` has cardinality $10$, and
`grunewaldExplicitPosRelSet` is finite. -/
theorem finite_grunewaldExplicitPosRelSet :
    Fintype.card (Option (Bool ⊕ Bool) × Bool) = 10 ∧ grunewaldExplicitPosRelSet.Finite :=
  ⟨by decide, List.finite_toSet grunewaldExplicitPosRelList⟩

/-- Every relator in `grunewaldExplicitPosRelSet` is nonempty, strictly positive, and cyclically
reduced. -/
theorem grunewaldExplicitPosRelSet_positive_and_cyclicallyReduced :
    ∀ r ∈ grunewaldExplicitPosRelSet,
      r ≠ 1 ∧ (∀ p ∈ r.toList, p.2 = true) ∧ FreeGroup.IsCyclicallyReduced r.toList := by
  rw [← posDoubledRelSet_grunewald_eq]
  refine posDoubledRelSet_positive_and_cyclicallyReduced _ _ (by decide) ?_
  rintro q (rfl | rfl | rfl) <;> decide

private def grunewaldPosEquivConstruction :
    ConstructionMonoidM grunewaldAlphabetList grunewaldSymmWordList
      (grunewaldCommWord true true) grunewaldRemCommSet ≃* GrunewaldPosInverseMonoid :=
  (constructionMonoidMEquivPosDoubled grunewaldAlphabetList mem_grunewaldAlphabetList
    (by decide : grunewaldSymmWordList ≠ []) (grunewaldCommWord true true)
    grunewaldRemCommSet).trans
    (SpecialInverseMonoid.equivOfConEq (by rw [posDoubledRelSet_grunewald_eq]))

/-- `GrunewaldPosInverseMonoid` is $E$-unitary. -/
theorem isEUnitary_grunewaldPosInverseMonoid : IsEUnitary GrunewaldPosInverseMonoid :=
  isEUnitary_of_mulEquiv grunewaldPosEquivConstruction
    (isEUnitary_constructionMonoidM grunewaldAlphabetList mem_grunewaldAlphabetList
      grunewaldSymmWordList (grunewaldCommWord true true) grunewaldRemCommSet)

private lemma toFreeGroup_grunewaldCommWord (a b : Bool) :
    toFreeGroup (grunewaldCommWord a b) =
      ⁅FreeGroup.of (Sum.inl a : Bool ⊕ Bool), FreeGroup.of (Sum.inr b : Bool ⊕ Bool)⁆ := by
  simp only [grunewaldCommWord, commutatorElement_def, map_mul,
    FreeMonoid.toFreeGroup_of_true, FreeMonoid.toFreeGroup_of_false, mul_assoc]

/-- The group of units of `GrunewaldPosInverseMonoid` is not finitely presented. -/
theorem not_isFinitelyPresented_units_grunewaldPosInverseMonoid :
    ¬ Group.IsFinitelyPresented GrunewaldPosInverseMonoidˣ := by
  intro hfpU
  have himg_rels : toFreeGroup '' insert (grunewaldCommWord true true) grunewaldRemCommSet =
      Group.freeGroupBoolProdRelators := by
    ext g
    simp only [Set.mem_image, Set.mem_insert_iff, grunewaldRemCommSet, Set.mem_singleton_iff,
      Group.mem_freeGroupBoolProdRelators_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, rfl | rfl | rfl | rfl, rfl⟩
      exacts [⟨true, true, (toFreeGroup_grunewaldCommWord true true).symm⟩,
        ⟨true, false, (toFreeGroup_grunewaldCommWord true false).symm⟩,
        ⟨false, true, (toFreeGroup_grunewaldCommWord false true).symm⟩,
        ⟨false, false, (toFreeGroup_grunewaldCommWord false false).symm⟩]
    · rintro ⟨a, b, rfl⟩; cases a <;> cases b
      exacts [⟨_, Or.inr (Or.inr (Or.inr rfl)), toFreeGroup_grunewaldCommWord false false⟩,
        ⟨_, Or.inr (Or.inr (Or.inl rfl)), toFreeGroup_grunewaldCommWord false true⟩,
        ⟨_, Or.inr (Or.inl rfl), toFreeGroup_grunewaldCommWord true false⟩,
        ⟨_, Or.inl rfl, toFreeGroup_grunewaldCommWord true true⟩]
  let eK : ConstructionGroupK (grunewaldCommWord true true) grunewaldRemCommSet ≃*
      (FreeGroup Bool × FreeGroup Bool) :=
    (PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure himg_rels)).trans
      Group.freeGroupBoolProdEquivPresentedGroup.symm
  let relsK := toFreeGroup '' insert (grunewaldCommWord true true) grunewaldRemCommSet
  have heK_inl : ∀ a : Bool, eK (PresentedGroup.mk relsK (FreeGroup.of (Sum.inl a))) =
      (FreeGroup.of a, 1) := fun a ↦ by
    change Group.freeGroupBoolProdEquivPresentedGroup.symm
      (PresentedGroup.equivOfNormalClosureEq _ (PresentedGroup.mk _ _)) = _
    rw [PresentedGroup.equivOfNormalClosureEq_mk]
    exact Group.freeGroupBoolProdEquivPresentedGroup_symm_of_inl a
  have heK_inr : ∀ b : Bool, eK (PresentedGroup.mk relsK (FreeGroup.of (Sum.inr b))) =
      (1, FreeGroup.of b) := fun b ↦ by
    change Group.freeGroupBoolProdEquivPresentedGroup.symm
      (PresentedGroup.equivOfNormalClosureEq _ (PresentedGroup.mk _ _)) = _
    rw [PresentedGroup.equivOfNormalClosureEq_mk]
    exact Group.freeGroupBoolProdEquivPresentedGroup_symm_of_inr b
  let HW : Subgroup (ConstructionGroupK (grunewaldCommWord true true) grunewaldRemCommSet) :=
    Subgroup.closure {g | ∃ w ∈ grunewaldSymmWordList,
      PresentedGroup.mk relsK (toFreeGroup w) = g}
  have hmap_HW : HW.map eK.toMonoidHom = Group.grunewaldSubgroup := by
    dsimp only [HW]; rw [MonoidHom.map_closure, Group.grunewaldSubgroup_eq_closure]
    refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      simp only [grunewaldSymmWordList, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [map_mul, FreeMonoid.toFreeGroup_of_true, MulEquiv.coe_toMonoidHom,
          heK_inl, heK_inr, Prod.mk_mul_mk, mul_one, one_mul]
        exact Subgroup.subset_closure (Set.mem_insert _ _)
      · simp only [FreeMonoid.toFreeGroup_of_true, MulEquiv.coe_toMonoidHom, heK_inl]
        exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · simp only [FreeMonoid.toFreeGroup_of_true, MulEquiv.coe_toMonoidHom, heK_inr]
        exact Subgroup.subset_closure
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      · simp only [map_mul, FreeMonoid.toFreeGroup_of_false, map_inv, MulEquiv.coe_toMonoidHom,
          heK_inl, heK_inr]
        rw [show ((1 : FreeGroup Bool), FreeGroup.of true)⁻¹ * (FreeGroup.of true, 1)⁻¹ =
          ((FreeGroup.of true, FreeGroup.of true) : FreeGroup Bool × FreeGroup Bool)⁻¹ by
          rw [← mul_inv_rev]; simp]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (Set.mem_insert _ _))
      · simp only [FreeMonoid.toFreeGroup_of_false, map_inv, MulEquiv.coe_toMonoidHom, heK_inl]
        exact Subgroup.inv_mem _
          (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      · simp only [FreeMonoid.toFreeGroup_of_false, map_inv, MulEquiv.coe_toMonoidHom, heK_inr]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · rintro p (rfl | rfl | hp3)
      · refine Subgroup.subset_closure ⟨_, ⟨FreeMonoid.of (Sum.inl true, true) *
          FreeMonoid.of (Sum.inr true, true), by simp [grunewaldSymmWordList], rfl⟩, ?_⟩
        simp only [map_mul, FreeMonoid.toFreeGroup_of_true, MulEquiv.coe_toMonoidHom,
          heK_inl, heK_inr, Prod.mk_mul_mk, mul_one, one_mul]
      · refine Subgroup.subset_closure ⟨_, ⟨FreeMonoid.of (Sum.inl false, true),
          by simp [grunewaldSymmWordList], rfl⟩, ?_⟩
        simp only [FreeMonoid.toFreeGroup_of_true, MulEquiv.coe_toMonoidHom, heK_inl]
      · rw [Set.mem_singleton_iff] at hp3; subst hp3
        refine Subgroup.subset_closure ⟨_, ⟨FreeMonoid.of (Sum.inr false, true),
          by simp [grunewaldSymmWordList], rfl⟩, ?_⟩
        simp only [FreeMonoid.toFreeGroup_of_true, MulEquiv.coe_toMonoidHom, heK_inr]
  let eHW : HW ≃* Group.grunewaldSubgroup :=
    (Subgroup.equivMapOfInjective HW eK.toMonoidHom eK.injective).trans
      (MulEquiv.subgroupCongr hmap_HW)
  let eUnits : GrunewaldPosInverseMonoidˣ ≃*
      Coprod (ConstructionGroupK (grunewaldCommWord true true) grunewaldRemCommSet) HW :=
    (Units.mapEquiv grunewaldPosEquivConstruction.symm).trans
      (unitsConstructionSymmetricEquiv grunewaldAlphabetList mem_grunewaldAlphabetList
        symm_grunewaldSymmWordList (grunewaldCommWord true true) grunewaldRemCommSet)
  have hfpCoprod : Monoid.IsFinitelyPresented
      (Coprod (ConstructionGroupK (grunewaldCommWord true true) grunewaldRemCommSet) HW) :=
    (Monoid.isFinitelyPresented_congr eUnits).mp
      (Group.isFinitelyPresented_iff_monoid_isFinitelyPresented.mp hfpU)
  have hfpHW : Group.IsFinitelyPresented HW :=
    Group.isFinitelyPresented_iff_monoid_isFinitelyPresented.mpr hfpCoprod.of_coprod_right
  exact Group.not_isFinitelyPresented_grunewaldSubgroup ((groupFP_congr eHW).mp hfpHW)

/-- There exists a finitely presented $E$-unitary special inverse monoid on a finite alphabet
`Fin n` with finite relator set `R` consisting of nonempty, strictly positive, cyclically reduced
words whose group of units is not finitely presented. -/
theorem exists_finite_positive_specialInverseMonoid_units_not_fp :
    ∃ (n : ℕ) (R : Set (FreeMonoid (Fin n × Bool))),
      R.Finite ∧
        (∀ r ∈ R, r ≠ 1 ∧ (∀ p ∈ r.toList, p.2 = true) ∧ FreeGroup.IsCyclicallyReduced r.toList) ∧
        IsEUnitary (SpecialInverseMonoid R) ∧
        ¬ Group.IsFinitelyPresented (SpecialInverseMonoid R)ˣ := by
  let e10 : Option (Bool ⊕ Bool) × Bool ≃ Fin 10 :=
    Fintype.equivFinOfCardEq finite_grunewaldExplicitPosRelSet.1
  let R10 : Set (FreeMonoid (Fin 10 × Bool)) := mapSignedEquiv e10 '' grunewaldExplicitPosRelSet
  let eMon : GrunewaldPosInverseMonoid ≃* SpecialInverseMonoid R10 :=
    specialInverseMonoidCongr e10 grunewaldExplicitPosRelSet
  refine ⟨10, R10, finite_grunewaldExplicitPosRelSet.2.image _, ?_,
    isEUnitary_of_mulEquiv eMon isEUnitary_grunewaldPosInverseMonoid, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨hne, hpos, _⟩ := grunewaldExplicitPosRelSet_positive_and_cyclicallyReduced r hr
    have hpos' : ∀ p ∈ (mapSignedEquiv e10 r).toList, p.2 = true := by
      intro p hp; rw [toList_mapSignedEquiv] at hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hpos q hq
    exact ⟨fun h1 ↦ hne ((mapSignedEquiv e10).injective (h1.trans (map_one _).symm)),
      hpos', isCyclicallyReduced_of_forall_snd_true hpos'⟩
  · rw [← groupFP_congr (Units.mapEquiv eMon)]
    exact not_isFinitelyPresented_units_grunewaldPosInverseMonoid

/-! ## 5. Coherence of One-Relator Groups and Finite Presentability of Units -/

/-- If every $E$-unitary one-relator special inverse monoid over a finite alphabet `Fin n` has a
finitely presented group of units, then Baumslag's one-relator coherence conjecture holds. -/
theorem oneRelatorCoherenceConjecture_of_eUnitary_units_fp
    (h : ∀ (n : ℕ) (r : FreeMonoid (Fin n × Bool)),
      IsEUnitary (SpecialInverseMonoid ({r} : Set (FreeMonoid (Fin n × Bool)))) →
      Group.IsFinitelyPresented (SpecialInverseMonoid ({r} : Set (FreeMonoid (Fin n × Bool))))ˣ) :
    Group.OneRelatorCoherenceConjecture := by
  rw [Group.oneRelatorCoherenceConjecture_def]; intro n r_grp
  cases n with
  | zero =>
    have : Subsingleton (PresentedGroup ({r_grp} : Set (FreeGroup (Fin 0)))) := ⟨fun x y ↦ by
      suffices h1 : ∀ z : PresentedGroup ({r_grp} : Set (FreeGroup (Fin 0))), z = 1 by
        rw [h1 x, h1 y]
      refine fun z ↦ QuotientGroup.induction_on z fun w ↦ ?_
      have hw1 : w = 1 := FreeGroup.induction_on w rfl (fun i ↦ i.elim0)
        (fun i _ ↦ i.elim0) (fun _ _ ha hb ↦ by rw [ha, hb, mul_one])
      rw [hw1]; rfl⟩
    exact Group.isCoherent_of_finite
  | succ m =>
    rw [Group.isCoherent_iff]; intro H hFG
    obtain ⟨r₁, hr₁⟩ := FreeMonoid.toFreeGroup_surjective r_grp
    let eK : ConstructionGroupK r₁ ∅ ≃* PresentedGroup ({r_grp} : Set (FreeGroup (Fin (m + 1)))) :=
      PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure (by simp [hr₁]))
    let H' : Subgroup (ConstructionGroupK r₁ ∅) := H.comap eK.toMonoidHom
    have hmap : H'.map eK.toMonoidHom = H := by
      ext x; simp only [H', Subgroup.mem_map, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨eK.symm x, by simpa using hx, by simp⟩⟩
    let eSub : H' ≃* H := (Subgroup.equivMapOfInjective H' eK.toMonoidHom eK.injective).trans
      (MulEquiv.subgroupCongr hmap)
    have hH'_fg : H'.FG := by
      have : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hFG
      exact (Group.fg_iff_subgroup_fg H').mp
        (Group.fg_of_surjective (f := eSub.symm.toMonoidHom) eSub.symm.surjective)
    classical
    rcases (Subgroup.fg_iff H').mp hH'_fg with ⟨S, hS_cl, hS_fin⟩
    let πK : FreeMonoid (Fin (m + 1) × Bool) →* ConstructionGroupK r₁ ∅ :=
      (PresentedGroup.mk _).comp toFreeGroup
    have hπK_surj : Function.Surjective πK :=
      QuotientGroup.mk_surjective.comp FreeMonoid.toFreeGroup_surjective
    let W₀ := hS_fin.toFinset.toList.map fun g ↦ (hπK_surj g).choose
    let W := W₀ ++ W₀.map wordInv
    have hW_symm : ∀ w ∈ W, wordInv w ∈ W := fun w hw ↦ by
      rcases List.mem_append.mp hw with hw₀ | hwinv
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨w, hw₀, rfl⟩)
      · rcases List.mem_map.mp hwinv with ⟨u, hu, rfl⟩
        rw [FreeMonoid.wordInv_wordInv]; exact List.mem_append_left _ hu
    have hHW_eq : Subgroup.closure {g : ConstructionGroupK r₁ ∅ |
        ∃ w ∈ W, PresentedGroup.mk (toFreeGroup '' insert r₁ ∅) (toFreeGroup w) = g} = H' := by
      rw [← hS_cl]
      refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
      · rintro _ ⟨w, hw, rfl⟩
        rcases List.mem_append.mp hw with hw₀ | hwinv
        · rcases List.mem_map.mp hw₀ with ⟨g, hg, rfl⟩
          change πK _ ∈ Subgroup.closure S; rw [(hπK_surj g).choose_spec]
          exact Subgroup.subset_closure (by simpa using hg)
        · rcases List.mem_map.mp hwinv with ⟨_, hu, rfl⟩
          rcases List.mem_map.mp hu with ⟨g, hg, rfl⟩
          change πK (wordInv _) ∈ Subgroup.closure S
          have hs : πK (hπK_surj g).choose = g := (hπK_surj g).choose_spec
          have hinv_π : πK (wordInv (hπK_surj g).choose) = g⁻¹ := by
            simp only [πK, MonoidHom.comp_apply, FreeMonoid.toFreeGroup_wordInv, map_inv] at hs ⊢
            rw [hs]
          rw [hinv_π]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simpa using hg))
      · exact fun g hg ↦ Subgroup.subset_closure ⟨(hπK_surj g).choose,
          List.mem_append_left _ (List.mem_map.mpr ⟨g, by simpa using hg, rfl⟩),
          (hπK_surj g).choose_spec⟩
    let A := List.finRange (m + 1)
    have hA : ∀ a : Fin (m + 1), a ∈ A := List.mem_finRange
    let w_rel := grayPrefixFactor A W * grayEmbedWord r₁
    let eFin : Option (Fin (m + 1)) ≃ Fin (m + 2) := Fintype.equivFinOfCardEq (by simp)
    let w_fin : FreeMonoid (Fin (m + 2) × Bool) := mapSignedEquiv eFin w_rel
    let eMon : ConstructionMonoidM A W r₁ ∅ ≃* SpecialInverseMonoid ({w_fin} : Set _) :=
      (SpecialInverseMonoid.equivOfConEq (by rw [grayConstructionRelSet_empty])).trans
        ((specialInverseMonoidCongr eFin {w_rel}).trans
          (SpecialInverseMonoid.equivOfConEq (by rw [Set.image_singleton])))
    have hfp_units : Group.IsFinitelyPresented (ConstructionMonoidM A W r₁ ∅)ˣ :=
      (groupFP_congr (Units.mapEquiv eMon)).mpr
        (h (m + 2) w_fin (isEUnitary_of_mulEquiv eMon (isEUnitary_constructionMonoidM A hA W r₁ ∅)))
    have hfp_coprod : Monoid.IsFinitelyPresented (Coprod (ConstructionGroupK r₁ ∅)
        (Subgroup.closure {g | ∃ w ∈ W,
          PresentedGroup.mk (toFreeGroup '' insert r₁ ∅) (toFreeGroup w) = g})) :=
      (Monoid.isFinitelyPresented_congr (unitsConstructionSymmetricEquiv A hA hW_symm r₁ ∅)).mp
        (Group.isFinitelyPresented_iff_monoid_isFinitelyPresented.mp hfp_units)
    have hfp_sub : Group.IsFinitelyPresented (Subgroup.closure {g : ConstructionGroupK r₁ ∅ |
        ∃ w ∈ W, PresentedGroup.mk (toFreeGroup '' insert r₁ ∅) (toFreeGroup w) = g}) :=
      Group.isFinitelyPresented_iff_monoid_isFinitelyPresented.mpr hfp_coprod.of_coprod_right
    exact (groupFP_congr eSub).mp ((groupFP_congr (MulEquiv.subgroupCongr hHW_eq)).mp hfp_sub)

/-- If all one-relator special inverse monoids over finite alphabets have finitely presented groups
of units, then Baumslag's one-relator coherence conjecture holds. -/
theorem oneRelatorCoherenceConjecture_of_units_fp
    (h : ∀ (n : ℕ) (r : FreeMonoid (Fin n × Bool)),
      Group.IsFinitelyPresented (SpecialInverseMonoid ({r} : Set (FreeMonoid (Fin n × Bool))))ˣ) :
    Group.OneRelatorCoherenceConjecture :=
  oneRelatorCoherenceConjecture_of_eUnitary_units_fp fun n r _ ↦ h n r

/-- Class-level consequence: if all $E$-unitary one-relator special inverse monoids on finite
alphabets have finitely presented groups of units, then every one-relator group `G` is coherent. -/
theorem isCoherent_of_oneRelator_specialInverseMonoid_units_fp
    (h : ∀ (n : ℕ) (r : FreeMonoid (Fin n × Bool)),
      IsEUnitary (SpecialInverseMonoid ({r} : Set (FreeMonoid (Fin n × Bool)))) →
      Group.IsFinitelyPresented (SpecialInverseMonoid ({r} : Set (FreeMonoid (Fin n × Bool))))ˣ)
    (G : Type u) [Group G] [Group.IsOneRelatorGroup G] :
    Group.IsCoherent G :=
  Group.oneRelatorCoherenceConjecture_iff_forall.mp
    (oneRelatorCoherenceConjecture_of_eUnitary_units_fp h) G

/-- Universe-polymorphic equivalence between Baumslag's one-relator coherence conjecture and finite
presentability of the group of units of every $E$-unitary one-relator special inverse monoid over
an arbitrary alphabet `α : Type u`. -/
theorem oneRelatorCoherenceConjecture_iff_forall_eUnitary_units_fp :
    Group.OneRelatorCoherenceConjecture ↔
      ∀ (α : Type u) (r : FreeMonoid (α × Bool)),
        IsEUnitary (SpecialInverseMonoid ({r} : Set (FreeMonoid (α × Bool)))) →
        Group.IsFinitelyPresented (SpecialInverseMonoid ({r} : Set (FreeMonoid (α × Bool))))ˣ := by
  refine ⟨fun hORC α r hE ↦ ?_, fun h ↦ oneRelatorCoherenceConjecture_of_eUnitary_units_fp
    fun n r hE ↦ ?_⟩
  · have : Group.IsOneRelatorGroup
        (PresentedGroup (toFreeGroup '' ({r} : Set (FreeMonoid (α × Bool))))) := by
      rw [Set.image_singleton]; exact Group.isOneRelatorGroup_presentedGroup_singleton _
    have : Group.IsCoherent
        (PresentedGroup (toFreeGroup '' ({r} : Set (FreeMonoid (α × Bool))))) :=
      Group.oneRelatorCoherenceConjecture_iff_forall.mp hORC _
    exact isFinitelyPresented_units_of_isEUnitary_of_isCoherent (Set.finite_singleton r) hE
  · let eU : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let rU : FreeMonoid (ULift.{u} (Fin n) × Bool) := mapSignedEquiv eU r
    let eMon : SpecialInverseMonoid ({r} : Set _) ≃* SpecialInverseMonoid ({rU} : Set _) :=
      (specialInverseMonoidCongr eU {r}).trans
        (SpecialInverseMonoid.equivOfConEq (by rw [Set.image_singleton]))
    exact (groupFP_congr (Units.mapEquiv eMon)).mpr
      (h (ULift.{u} (Fin n)) rU (isEUnitary_of_mulEquiv eMon hE))

/-- Equivalence between Baumslag's one-relator coherence conjecture and finite presentability of
the group of units of every $E$-unitary one-relator special inverse monoid on `Fin n`. -/
theorem oneRelatorCoherenceConjecture_iff_eUnitary_units_fp :
    Group.OneRelatorCoherenceConjecture ↔
      ∀ (n : ℕ) (r : FreeMonoid (Fin n × Bool)),
        IsEUnitary (SpecialInverseMonoid ({r} : Set (FreeMonoid (Fin n × Bool)))) →
        Group.IsFinitelyPresented
          (SpecialInverseMonoid ({r} : Set (FreeMonoid (Fin n × Bool))))ˣ :=
  ⟨fun hORC n r hE ↦
      oneRelatorCoherenceConjecture_iff_forall_eUnitary_units_fp.mp hORC (Fin n) r hE,
    oneRelatorCoherenceConjecture_of_eUnitary_units_fp⟩

/-- Positive proper-power theorem: for every proper power relator $r^m = 1$ ($m > 1$), if the
one-relator special inverse monoid `SpecialInverseMonoid {r ^ m}` is $E$-unitary, then its group of
units is finitely presented. -/
theorem isFinitelyPresented_units_pow_of_isEUnitary {α : Type u}
    (r : FreeMonoid (α × Bool)) {m : ℕ} (hm : 1 < m)
    (hE : IsEUnitary (SpecialInverseMonoid ({r ^ m} : Set (FreeMonoid (α × Bool))))) :
    Group.IsFinitelyPresented
      (SpecialInverseMonoid ({r ^ m} : Set (FreeMonoid (α × Bool))))ˣ := by
  have himg : toFreeGroup '' ({r ^ m} : Set (FreeMonoid (α × Bool))) = {(toFreeGroup r) ^ m} := by
    rw [Set.image_singleton, map_pow]
  have : Group.IsCoherent (PresentedGroup ({(toFreeGroup r) ^ m} : Set (FreeGroup α))) :=
    PresentedGroup.isCoherent_of_singleton_pow (toFreeGroup r) (Nat.succ_le_of_lt hm)
  have : Group.IsCoherent
      (PresentedGroup (toFreeGroup '' ({r ^ m} : Set (FreeMonoid (α × Bool))))) :=
    Group.IsCoherent.of_mulEquiv
      (PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure himg.symm))
  exact isFinitelyPresented_units_of_isEUnitary_of_isCoherent (Set.finite_singleton (r ^ m)) hE

/-- Cyclically reduced corollary for proper powers: if `r` is cyclically reduced and `1 < m`, then
`SpecialInverseMonoid {r ^ m}` is both $E$-unitary and has a finitely presented group of units. -/
theorem isEUnitary_and_isFinitelyPresented_units_pow_of_isCyclicallyReduced {α : Type u}
    {r : FreeMonoid (α × Bool)} (hr : FreeGroup.IsCyclicallyReduced r.toList) {m : ℕ} (hm : 1 < m) :
    IsEUnitary (SpecialInverseMonoid ({r ^ m} : Set (FreeMonoid (α × Bool)))) ∧
      Group.IsFinitelyPresented
        (SpecialInverseMonoid ({r ^ m} : Set (FreeMonoid (α × Bool))))ˣ := by
  have hE := SpecialInverseMonoid.isEUnitary_pow_of_isCyclicallyReduced hr m
  exact ⟨hE, isFinitelyPresented_units_pow_of_isEUnitary r hm hE⟩

/-! ## 6. Concluding Observations: Power Relators and Minimal Pieces -/

/-- For every `r : FreeMonoid α` and `1 ≤ k`, the Adjan overlap closures of `{r ^ k}` and `{r}`
coincide. -/
theorem adjanClosure_singleton_pow_eq {α : Type u} (r : FreeMonoid α) {k : ℕ} (hk : 1 ≤ k) :
    FreeMonoid.adjanClosure ({r ^ k} : Set (FreeMonoid α)) =
      FreeMonoid.adjanClosure ({r} : Set (FreeMonoid α)) := by
  refine le_antisymm ?_ ?_
  · rw [FreeMonoid.adjanClosure_le_iff (FreeMonoid.hasPropertyA_adjanClosure _),
      Set.singleton_subset_iff]
    exact Submonoid.pow_mem _ (FreeMonoid.subset_adjanClosure _ (Set.mem_singleton r)) k
  · rw [FreeMonoid.adjanClosure_le_iff (FreeMonoid.hasPropertyA_adjanClosure _),
      Set.singleton_subset_iff]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hmem : r ^ (m + 1) ∈ FreeMonoid.adjanClosure ({r ^ (m + 1)} : Set (FreeMonoid α)) :=
      FreeMonoid.subset_adjanClosure _ (Set.mem_singleton _)
    have hprop := FreeMonoid.hasPropertyA_iff.mp
      (FreeMonoid.hasPropertyA_adjanClosure ({r ^ (m + 1)} : Set (FreeMonoid α)))
    exact (hprop r (r ^ m) r (by rwa [← pow_succ']) (by rwa [← pow_succ])).1

/-- For one-relator special monoid presentations (`1 ≤ k`), the sets of minimal invertible pieces
of `Mon⟨A | r^k = 1⟩` and `Mon⟨A | r = 1⟩` coincide. -/
theorem specialMonoid_relatorMinimalPieces_pow_eq {α : Type u} (r : FreeMonoid α)
    {k : ℕ} (hk : 1 ≤ k) :
    SpecialMonoid.relatorMinimalPieces ({r ^ k} : Set (FreeMonoid α)) =
      SpecialMonoid.relatorMinimalPieces ({r} : Set (FreeMonoid α)) := by
  rw [← SpecialMonoid.adjan_adjanCode_eq_relatorMinimalPieces (r ^ k),
    ← SpecialMonoid.adjan_adjanCode_eq_relatorMinimalPieces r,
    FreeMonoid.adjanCode_def, FreeMonoid.adjanCode_def, adjanClosure_singleton_pow_eq r hk]

/-- For one-relator special inverse monoid presentations (`k : ℕ`), every minimal invertible piece
of `Inv⟨A | r^k = 1⟩` represents a two-sided unit in `Inv⟨A | r = 1⟩`. -/
theorem isUnit_mk_of_mem_relatorMinimalPieces_pow {α : Type u} (r : FreeMonoid (α × Bool))
    (k : ℕ) {p : FreeMonoid (α × Bool)}
    (hp : p ∈ relatorMinimalPieces ({r ^ k} : Set (FreeMonoid (α × Bool)))) :
    IsUnit (SpecialInverseMonoid.mkWord ({r} : Set (FreeMonoid (α × Bool))) p) := by
  let π : SpecialInverseMonoid ({r ^ k} : Set _) →* SpecialInverseMonoid ({r} : Set _) :=
    SpecialInverseMonoid.lift ({r ^ k} : Set _) (f := SpecialInverseMonoid.of {r}) fun w hw ↦ by
      rw [Set.mem_singleton_iff.mp hw, SpecialInverseMonoid.evalSignedWord_of, map_pow,
        SpecialInverseMonoid.mkWord_eq_one_of_mem _ (Set.mem_singleton r), one_pow]
  rcases mem_relatorMinimalPieces_iff.mp hp with ⟨w, hw, hp_mem⟩
  have hu : IsUnit (SpecialInverseMonoid.mkWord ({r ^ k} : Set _) p) :=
    (isMinimalInvertible_of_mem_relatorMinPieceList hw hp_mem).2.1
  have hπp : π (SpecialInverseMonoid.mkWord ({r ^ k} : Set _) p) =
      SpecialInverseMonoid.mkWord ({r} : Set _) p := by
    rw [SpecialInverseMonoid.lift_mkWord, SpecialInverseMonoid.evalSignedWord_of]
  exact hπp ▸ hu.map π

end Papers.arxiv_2103_02995
end
