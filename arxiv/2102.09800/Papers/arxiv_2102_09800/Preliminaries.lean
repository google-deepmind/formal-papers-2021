module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Kleinfeld, Yoav Segev, "A short
   characterization of the Octonions", arXiv:2102.09800v4, https://arxiv.org/abs/2102.09800, DOI:
   https://doi.org/10.1080/00927872.2021.1943425. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_09800.Defs
public import PaperLib.Algebra.NonAssociative.Division
import Mathlib.RingTheory.SimpleRing.Field
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Associator

/-!
# Preliminaries for *A short characterization of the Octonions*

Bridge lemmas for Definitions 2.1 and Hypotheses 1.2, Remark 3.4, Facts 2.2, Lemmas 2.3–2.6, and
Proposition 1.4(1)–(2) from Erwin Kleinfeld and Yoav Segev, *A short characterization of the
Octonions* (`arXiv:2102.09800v4`).
-/

public section

namespace Papers.arxiv_2102_09800

open NonAssocRing

/-! ### 1. Definition 2.1 and Hypothesis Bridge Lemmas -/

section Bridges

/-- Characterization of an alternative ring via vanishing of right and left repeated associators
`(x, y, y) = 0` and `(y, y, x) = 0` (Definitions 2.1(3)). -/
theorem isAlternative_iff_assoc (R : Type*) [NonUnitalNonAssocRing R] :
    IsAlternative R ↔ (∀ x y : R, assoc x y y = 0) ∧ (∀ x y : R, assoc y y x = 0) := by
  simp only [assoc_apply]
  exact (isAlternative_iff R).trans
    ⟨fun ⟨hl, hr⟩ ↦
      ⟨fun x y ↦ isRightAlternative_iff_associator_eq_zero.mp hr x y,
        fun x y ↦ isLeftAlternative_iff_associator_eq_zero.mp hl y x⟩,
      fun ⟨hr, hl⟩ ↦
        ⟨isLeftAlternative_iff_associator_eq_zero.mpr fun x y ↦ hl y x,
          isRightAlternative_iff_associator_eq_zero.mpr fun x y ↦ hr x y⟩⟩

/-- In an alternative ring `R`, membership in `NonAssocRing.nucleus R` is equivalent to left
nuclearity `∀ x y : R, assoc n x y = 0` (Definitions 2.1(4)). -/
theorem mem_nucleus_iff_left {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R] {n : R} :
    n ∈ NonAssocRing.nucleus R ↔ ∀ x y : R, assoc n x y = 0 := by
  simp only [assoc_apply]
  rw [← NonAssocRing.leftNucleus_eq_nucleus, NonAssocRing.mem_leftNucleus_iff]

/-- In an alternative ring `R`, membership in `NonAssocRing.nucleus R` is equivalent to middle
nuclearity `∀ x y : R, assoc x n y = 0` (Definitions 2.1(4)). -/
theorem mem_nucleus_iff_middle {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R] {n : R} :
    n ∈ NonAssocRing.nucleus R ↔ ∀ x y : R, assoc x n y = 0 := by
  simp only [assoc_apply]
  rw [← NonAssocRing.middleNucleus_eq_nucleus, NonAssocRing.mem_middleNucleus_iff]

/-- In an alternative ring `R`, membership in `NonAssocRing.nucleus R` is equivalent to right
nuclearity `∀ x y : R, assoc x y n = 0` (Definitions 2.1(4)). -/
theorem mem_nucleus_iff_right {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R] {n : R} :
    n ∈ NonAssocRing.nucleus R ↔ ∀ x y : R, assoc x y n = 0 := by
  simp only [assoc_apply]
  rw [← NonAssocRing.rightNucleus_eq_nucleus, NonAssocRing.mem_rightNucleus_iff]

/-- Membership in the center `NonAssocRing.assocCenter R` is equivalent to membership in
`NonAssocRing.nucleus R` together with vanishing commutators `∀ x : R, comm c x = 0`
(Definitions 2.1(5)). -/
theorem mem_assocCenter_iff_nucleus_comm {R : Type*} [NonUnitalNonAssocRing R] {c : R} :
    c ∈ NonAssocRing.assocCenter R ↔ c ∈ NonAssocRing.nucleus R ∧ ∀ x : R, comm c x = 0 := by
  rw [NonAssocRing.mem_assocCenter_iff]
  simp only [comm_apply]
  exact and_congr_right fun _ ↦
    ⟨fun h x ↦ sub_eq_zero.mpr (h x), fun h x ↦ sub_eq_zero.mp (h x)⟩

/-- Membership in `NonAssocRing.commCenterSubring R` coincides with membership in
`commCenterSet R` (Definitions 2.1(6)). -/
theorem mem_commCenterSubring_iff_mem_commCenterSet {R : Type*} [NonUnitalNonAssocRing R]
    [IsAlternative R] {z : R} :
    z ∈ NonAssocRing.commCenterSubring R ↔ z ∈ commCenterSet R := by
  rw [NonAssocRing.mem_commCenterSubring_iff, mem_commCenterSet_iff]
  simp only [comm_apply]
  exact ⟨fun h x ↦ sub_eq_zero.mpr (h x), fun h x ↦ sub_eq_zero.mp (h x)⟩

/-- Equivalent formulation of `HypB R` over `NonAssocRing.commCenterSubring R`. -/
theorem hypB_iff_commCenterSubring {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R] :
    HypB R ↔ ∀ x : R, ∀ y z : NonAssocRing.commCenterSubring R, (x * y) * z = x * (y * z) := by
  rw [hypB_iff]
  refine ⟨fun h x y z ↦ h x ⟨y.1, mem_commCenterSubring_iff_mem_commCenterSet.mp y.2⟩
      ⟨z.1, mem_commCenterSubring_iff_mem_commCenterSet.mp z.2⟩,
    fun h x y z ↦ h x ⟨y.1, mem_commCenterSubring_iff_mem_commCenterSet.mpr y.2⟩
      ⟨z.1, mem_commCenterSubring_iff_mem_commCenterSet.mpr z.2⟩⟩

/-- Equip a non-unital nonassociative ring possessing a two-sided identity `e` with a unital
`NonAssocRing` structure having `1 = e`. -/
@[instance_reducible]
def nonAssocRingOfIdentity {R : Type*} [NonUnitalNonAssocRing R] (e : R)
    (heL : ∀ x : R, e * x = x) (heR : ∀ x : R, x * e = x) : NonAssocRing R where
  __ := (inferInstance : NonUnitalNonAssocRing R)
  one := e
  one_mul := heL
  mul_one := heR
  natCast n := n • e
  natCast_zero := zero_nsmul e
  natCast_succ n := succ_nsmul e n
  intCast z := z • e
  intCast_ofNat n := natCast_zsmul e n
  intCast_negSucc n := negSucc_zsmul e n

/-- In a unital nonassociative ring, `HypH3 R` is equivalent to `HypH3Unital R`. -/
theorem hypH3_iff_unital {R : Type*} [NonAssocRing R] : HypH3 R ↔ HypH3Unital R := by
  rw [hypH3_iff, hypH3Unital_iff]
  exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, ⟨1, one_mul, mul_one⟩, h3⟩⟩

/-- If `R` has a two-sided identity and `NonAssocRing.nucleus R` is a simple ring, then `R` is
nontrivial. -/
theorem nontrivial_of_isSimpleRing_nucleus {R : Type*} [NonUnitalNonAssocRing R]
    (he : ∃ e : R, (∀ x : R, e * x = x) ∧ (∀ x : R, x * e = x))
    (hsimple : IsSimpleRing (NonAssocRing.nucleus R)) : Nontrivial R := by
  obtain ⟨e, -, heR⟩ := he
  refine ⟨⟨e, 0, fun he0 ↦ hsimple.simple.bot_ne_top (SetLike.ext fun x ↦ ?_)⟩⟩
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  have hx0 : x = 0 := Subtype.ext (calc (x : R) = (x : R) * e := (heR x).symm
    _ = (x : R) * 0 := by rw [he0]
    _ = 0 := mul_zero _)
  rw [hx0]
  exact zero_mem ⊥

/-- A unital nonassociative ring satisfying `HypH3Unital R` is nontrivial. -/
theorem nontrivial_of_hypH3Unital {R : Type*} [NonAssocRing R] (hH3 : HypH3Unital R) :
    Nontrivial R :=
  nontrivial_of_isSimpleRing_nucleus ⟨1, one_mul, mul_one⟩ (hypH3Unital_iff.mp hH3).2

private def adjoinOneSubring {R : Type*} [NonAssocRing R] (S : NonUnitalSubring R) : Subring R where
  carrier := {x : R | ∃ (n : ℤ) (s : R), s ∈ S ∧ x = (n : R) + s}
  zero_mem' := ⟨0, 0, zero_mem S, by simp⟩
  one_mem' := ⟨1, 0, zero_mem S, by simp⟩
  add_mem' := by
    rintro _ _ ⟨n, s, hs, rfl⟩ ⟨m, t, ht, rfl⟩
    refine ⟨n + m, s + t, add_mem hs ht, ?_⟩
    rw [Int.cast_add]
    abel
  neg_mem' := by
    rintro _ ⟨n, s, hs, rfl⟩
    refine ⟨-n, -s, neg_mem hs, ?_⟩
    rw [Int.cast_neg]
    abel
  mul_mem' := by
    rintro _ _ ⟨n, s, hs, rfl⟩ ⟨m, t, ht, rfl⟩
    refine ⟨n * m, n • t + m • s + s * t,
      add_mem (add_mem (zsmul_mem ht n) (zsmul_mem hs m)) (mul_mem hs ht), ?_⟩
    rw [add_mul, mul_add, mul_add, ← Int.cast_mul, zsmul_eq_mul, zsmul_eq_mul' s m]
    abel

private lemma adjoinOneSubring_comm {R : Type*} [NonAssocRing R] (S : NonUnitalSubring R)
    (hcomm : ∀ a b : S, a * b = b * a) (a b : adjoinOneSubring S) : a * b = b * a := by
  obtain ⟨n, s, hs, ha⟩ := a.2
  obtain ⟨m, t, ht, hb⟩ := b.2
  apply Subtype.ext
  change a.1 * b.1 = b.1 * a.1
  rw [ha, hb, add_mul, mul_add, mul_add, add_mul, mul_add, mul_add,
    ← Int.cast_mul, ← Int.cast_mul, mul_comm n m, ← zsmul_eq_mul, ← zsmul_eq_mul,
    ← zsmul_eq_mul' s m, ← zsmul_eq_mul' t n]
  have hst : s * t = t * s := congrArg Subtype.val (hcomm ⟨s, hs⟩ ⟨t, ht⟩)
  rw [hst]
  abel

/-- In a unital nonassociative ring `R`, `HypT2 R` is equivalent to associativity of every
commutative unital `Subring R` together with absence of `2`-torsion. -/
theorem hypT2_iff_unitalSubring {R : Type*} [NonAssocRing R] :
    HypT2 R ↔
      (∀ S : Subring R, (∀ a b : S, a * b = b * a) → Std.Associative (· * · : S → S → S)) ∧
        (∀ x : R, (2 : ℕ) • x = 0 → x = 0) := by
  rw [hypT2_iff]
  refine and_congr_left' ⟨fun h S hcomm ↦ ?_, fun h S hcomm ↦ ?_⟩
  · obtain ⟨hass⟩ := h S.toNonUnitalSubring fun a b ↦ hcomm a b
    exact ⟨fun a b c ↦ hass a b c⟩
  · let U := adjoinOneSubring S
    obtain ⟨hass⟩ := h U (adjoinOneSubring_comm S hcomm)
    have hmem : ∀ x ∈ S, x ∈ U := fun x hx ↦ ⟨0, x, hx, by simp⟩
    refine ⟨fun a b c ↦ Subtype.ext ?_⟩
    have hmul := hass ⟨a.1, hmem a.1 a.2⟩ ⟨b.1, hmem b.1 b.2⟩ ⟨c.1, hmem c.1 c.2⟩
    exact congrArg (Subtype.val : U → R) hmul

end Bridges

/-! ### 2. Remark 3.4: Left-or-Right Non-Zero-Divisor Equivalence under `(A)` -/

section Remark34

variable {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]

/-- **Remark 3.4**: when every nonzero commutator is not a zero divisor (`HypA R`), an element `r`
is not a zero divisor if and only if it is both not a left zero divisor and not a right zero
divisor. -/
theorem not_zero_divisor_iff_left_and_right (hA : HypA R) {r : R} :
    IsNotZeroDivisor r ↔ IsNotLeftZeroDivisor r ∧ IsNotRightZeroDivisor r := by
  refine ⟨fun hr ↦ ?_, fun h ↦ isNotZeroDivisor_iff.mpr (Or.inl h.1)⟩
  rcases isNotZeroDivisor_iff.mp hr with hl | hright
  · obtain ⟨hr0, hl'⟩ := isNotLeftZeroDivisor_iff.mp hl
    refine ⟨hl, isNotRightZeroDivisor_iff.mpr ⟨hr0, fun s hsr ↦ ?_⟩⟩
    by_contra hs0
    have hcomm : comm r s = r * s := by simp [comm_apply, hsr]
    have hcomm_ne : comm r s ≠ 0 := fun hc0 ↦ hs0 (hl' s (hcomm.symm.trans hc0))
    have hsq_ne := (hypA_iff.mp hA r s hcomm_ne).mul_self_ne_zero
    have hr_mem : r ∈ NonUnitalSubring.closure ({r, s} : Set R) :=
      NonUnitalSubring.subset_closure (by simp)
    have hs_mem : s ∈ NonUnitalSubring.closure ({r, s} : Set R) :=
      NonUnitalSubring.subset_closure (by simp)
    have hsq_zero : comm r s * comm r s = 0 := by
      calc comm r s * comm r s
          = (r * s) * (r * s) := by rw [hcomm]
        _ = ((r * s) * r) * s := (mul_assoc_of_mem_closure_pair
            (mul_mem hr_mem hs_mem) hr_mem hs_mem).symm
        _ = (r * (s * r)) * s := by rw [mul_assoc_of_mem_closure_pair hr_mem hs_mem hr_mem]
        _ = 0 := by rw [hsr, mul_zero, zero_mul]
    exact hsq_ne hsq_zero
  · obtain ⟨hr0, hr'⟩ := isNotRightZeroDivisor_iff.mp hright
    refine ⟨isNotLeftZeroDivisor_iff.mpr ⟨hr0, fun s hrs ↦ ?_⟩, hright⟩
    by_contra hs0
    have hcomm : comm r s = -(s * r) := by simp [comm_apply, hrs]
    have hcomm_ne : comm r s ≠ 0 := fun hc0 ↦
      hs0 (hr' s (neg_eq_zero.mp (hcomm.symm.trans hc0)))
    have hsq_ne := (hypA_iff.mp hA r s hcomm_ne).mul_self_ne_zero
    have hr_mem : r ∈ NonUnitalSubring.closure ({r, s} : Set R) :=
      NonUnitalSubring.subset_closure (by simp)
    have hs_mem : s ∈ NonUnitalSubring.closure ({r, s} : Set R) :=
      NonUnitalSubring.subset_closure (by simp)
    have hsq_zero : comm r s * comm r s = 0 := by
      calc comm r s * comm r s
          = (-(s * r)) * (-(s * r)) := by rw [hcomm]
        _ = (s * r) * (s * r) := neg_mul_neg _ _
        _ = ((s * r) * s) * r := (mul_assoc_of_mem_closure_pair
            (mul_mem hs_mem hr_mem) hs_mem hr_mem).symm
        _ = (s * (r * s)) * r := by rw [mul_assoc_of_mem_closure_pair hs_mem hr_mem hs_mem]
        _ = 0 := by rw [hrs, mul_zero, zero_mul]
    exact hsq_ne hsq_zero

end Remark34

/-! ### 3. Facts 2.2 -/

section Facts22

variable {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]

/-- **Facts 2.2(1)** (Kleinfeld 1953, Theorem 3.1): for every commutator `v = comm a b` in an
alternative ring, `v^4 = rightMulPow (comm a b) 3` lies in `NonAssocRing.nucleus R`. -/
theorem fact_2_2_1 (a b : R) : rightMulPow (comm a b) 3 ∈ NonAssocRing.nucleus R := by
  rw [comm_apply]
  exact fourth_pow_commutator_mem_nucleus a b

/-- **Facts 2.2(2)** (Kleinfeld 1953, Theorem 3.1): for every commutator `v = comm a b` and all
`y, z ∈ R`, `(v^2, y, z) * v = 0`. -/
theorem fact_2_2_2 (a b y z : R) : assoc (comm a b * comm a b) y z * comm a b = 0 := by
  rw [assoc_apply, comm_apply]
  exact associator_sq_commutator_mul_eq_zero a b y z

/-- **Facts 2.2(3)** (Artin's theorem): any subring of an alternative ring generated by two
elements `x, y` is associative. -/
theorem fact_2_2_3 (x y : R) :
    Std.Associative
      (· * · : NonUnitalSubring.closure ({x, y} : Set R) →
        NonUnitalSubring.closure ({x, y} : Set R) →
        NonUnitalSubring.closure ({x, y} : Set R)) :=
  ⟨fun a b c ↦ Subtype.ext (mul_assoc_of_mem_closure_pair a.2 b.2 c.2)⟩

end Facts22

/-! ### 4. Lemma 2.3: Properties of the Commutative Center -/

section Lemma23

variable {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]

/-- **Lemma 2.3(1)**: if `comm x y = 0` and `z ∈ NonAssocRing.commCenterSubring R`, then `x * z`
and `z * x` both commute with `y`. -/
theorem lem_2_3_1 {x y z : R} (hxy : comm x y = 0) (hz : z ∈ NonAssocRing.commCenterSubring R) :
    comm (x * z) y = 0 ∧ comm (z * x) y = 0 := by
  rw [comm_apply] at hxy ⊢
  have hz' := mem_commCenterSubring_iff.mp hz
  have hxy' : x * y = y * x := sub_eq_zero.mp hxy
  have h3xyz : (3 : ℕ) • associator x y z = 0 := by
    have hid := commutator_mul_sub_eq_three_nsmul_associator x y z
    rw [← hz' (x * y), ← hz' y, ← hz' x] at hid
    simp only [sub_self, mul_zero, zero_mul] at hid
    exact hid.symm
  have h3zxy : (3 : ℕ) • associator z x y = 0 := by
    rw [associator_cycle_left, associator_cycle_left]
    exact h3xyz
  have hzxy : (z * x) * y - y * (z * x) = 0 := by
    have hid := commutator_mul_sub_eq_three_nsmul_associator z x y
    rw [hxy', hz' y, h3zxy] at hid
    simp only [sub_self, mul_zero, zero_mul, sub_zero] at hid
    exact hid
  refine ⟨?_, ?_⟩
  · rw [← hz' x]
    exact hzxy
  · rw [comm_apply]
    exact hzxy

/-- **Lemma 2.3(2)**: `NonAssocRing.commCenterSubring R` is multiplicatively closed (a subring of
`R`), and `NonAssocRing.assocCenter R` is contained in `NonAssocRing.commCenterSubring R`. -/
theorem lem_2_3_2 :
    (∀ x y : R, x ∈ NonAssocRing.commCenterSubring R → y ∈ NonAssocRing.commCenterSubring R →
      x * y ∈ NonAssocRing.commCenterSubring R) ∧
      NonAssocRing.assocCenter R ≤ NonAssocRing.commCenterSubring R :=
  ⟨fun _ _ hx hy ↦ mul_mem hx hy, assocCenter_le_commCenterSubring R⟩

/-- **Lemma 2.3(3)**: if `3x = 0 → x = 0` for all `x ∈ R` (`HypT1 R`), then the commutative
center `NonAssocRing.commCenterSubring R` equals the center `NonAssocRing.assocCenter R`. -/
theorem lem_2_3_3 (hT1 : HypT1 R) :
    NonAssocRing.commCenterSubring R = NonAssocRing.assocCenter R :=
  commCenterSubring_eq_assocCenter_of_three_torsion_free R (hypT1_iff.mp hT1)

end Lemma23

/-! ### 5. Lemma 2.4: Nuclear–Associator Identities -/

section Lemma24

variable {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]

/-- **Lemma 2.4(1)**: `[N, R] ⊆ N`, i.e., `comm n r ∈ NonAssocRing.nucleus R` for `n ∈ nucleus R`
and `r ∈ R`. -/
theorem lem_2_4_1 {n : R} (hn : n ∈ NonAssocRing.nucleus R) (r : R) :
    comm n r ∈ NonAssocRing.nucleus R := by
  rw [comm_apply]
  exact commutator_nucleus_left_mem_nucleus hn r

/-- **Lemma 2.4(2)**: nuclear elements commute with associators (`n * assoc x y z = assoc x y z * n`
for `n ∈ NonAssocRing.nucleus R`). -/
theorem lem_2_4_2 {n : R} (hn : n ∈ NonAssocRing.nucleus R) (x y z : R) :
    n * assoc x y z = assoc x y z * n := by
  rw [assoc_apply]
  exact nucleus_mul_associator_eq_associator_mul hn x y z

/-- **Lemma 2.4(3)**: for `n ∈ NonAssocRing.nucleus R`,
`comm w n * assoc x y z = -(comm x n * assoc w y z)`, and for `n' ∈ NonAssocRing.nucleus R`,
`comm n' n * assoc x y z = 0`. -/
theorem lem_2_4_3 {n : R} (hn : n ∈ NonAssocRing.nucleus R) (w x y z : R) :
    comm w n * assoc x y z = -(comm x n * assoc w y z) ∧
      ∀ n' ∈ NonAssocRing.nucleus R, comm n' n * assoc x y z = 0 := by
  have h_gen : ∀ u : R, comm u n * assoc x y z = -(comm x n * assoc u y z) := by
    intro u
    rw [assoc_apply, assoc_apply]
    have hun_nuc : comm u n ∈ NonAssocRing.nucleus R := by
      rw [comm_apply]; exact commutator_nucleus_mem_nucleus hn u
    have hxn_nuc : comm x n ∈ NonAssocRing.nucleus R := by
      rw [comm_apply]; exact commutator_nucleus_mem_nucleus hn x
    have huxn_nuc : comm (u * x) n ∈ NonAssocRing.nucleus R := by
      rw [comm_apply]; exact commutator_nucleus_mem_nucleus hn (u * x)
    have hux_id : comm u n * x = comm (u * x) n - u * comm x n := by
      have hid := commutator_mul_sub_eq_three_nsmul_associator u x n
      have hn_right := mem_rightNucleus_iff.mp (mem_nucleus_iff.mp hn).2.2
      rw [hn_right u x, nsmul_zero] at hid
      exact sub_eq_zero.mp <| by
        calc comm u n * x - (comm (u * x) n - u * comm x n)
            = -((u * x) * n - n * (u * x) - u * (x * n - n * x) - (u * n - n * u) * x) := by
              simp only [comm_apply]; abel
          _ = 0 := by rw [hid, neg_zero]
    calc comm u n * associator x y z
        = associator (comm u n * x) y z :=
          (associator_nucleus_mul_left hun_nuc x y z).symm
      _ = associator (comm (u * x) n - u * comm x n) y z := by rw [hux_id]
      _ = associator (comm (u * x) n) y z - associator (u * comm x n) y z := by
          rw [sub_eq_add_neg, TauCeti.associator_add_left,
            show associator (-(u * comm x n)) y z = -associator (u * comm x n) y z by
              simp only [associator_apply, neg_mul]; abel,
            ← sub_eq_add_neg]
      _ = 0 - comm x n * associator u y z := by
          rw [mem_leftNucleus_iff.mp (mem_nucleus_iff.mp huxn_nuc).1 y z,
            associator_mul_nucleus_left hxn_nuc u y z]
      _ = -(comm x n * associator u y z) := zero_sub _
  refine ⟨h_gen w, fun n' hn' ↦ ?_⟩
  rw [h_gen n', assoc_apply, mem_leftNucleus_iff.mp (mem_nucleus_iff.mp hn').1 y z, mul_zero,
    neg_zero]

/-- **Lemma 2.4(4)**: if `R` is not associative and nonzero elements of `NonAssocRing.nucleus R`
are not zero divisors in `R`, then `NonAssocRing.nucleus R` is commutative. -/
theorem lem_2_4_4 (hna : ¬ Std.Associative (· * · : R → R → R))
    (hnzd : ∀ n ∈ NonAssocRing.nucleus R, n ≠ 0 → IsNotZeroDivisor n)
    (n n' : NonAssocRing.nucleus R) : n * n' = n' * n := by
  have hex : ∃ x y z : R, assoc x y z ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hna ⟨fun x y z ↦ sub_eq_zero.mp ?_⟩
    have hxyz := hall x y z
    rw [assoc_def] at hxyz
    exact hxyz
  obtain ⟨x, y, z, hassoc⟩ := hex
  have hc_nuc : comm (n' : R) (n : R) ∈ NonAssocRing.nucleus R := by
    rw [comm_apply]; exact commutator_nucleus_mem_nucleus n.2 (n' : R)
  have hzero : comm (n' : R) (n : R) * assoc x y z = 0 :=
    (lem_2_4_3 n.2 (n' : R) x y z).2 (n' : R) n'.2
  have hc0 : comm (n' : R) (n : R) = 0 := by
    by_contra hcne
    rcases isNotZeroDivisor_iff.mp (hnzd _ hc_nuc hcne) with hl | hr
    · exact hassoc ((isNotLeftZeroDivisor_iff.mp hl).2 (assoc x y z) hzero)
    · have hzero' : assoc x y z * comm (n' : R) (n : R) = 0 :=
        (lem_2_4_2 hc_nuc x y z).symm.trans hzero
      exact hassoc ((isNotRightZeroDivisor_iff.mp hr).2 (assoc x y z) hzero')
  rw [comm_apply] at hc0
  exact Subtype.ext (sub_eq_zero.mp hc0).symm

/-- **Lemma 2.4(5)**: for `n ∈ NonAssocRing.nucleus R`, `comm w n * (comm w n * assoc x y z) = 0`
and `(comm w n * comm w n) * assoc x y z = 0`. -/
theorem lem_2_4_5 {n : R} (hn : n ∈ NonAssocRing.nucleus R) (w x y z : R) :
    comm w n * (comm w n * assoc x y z) = 0 ∧ (comm w n * comm w n) * assoc x y z = 0 := by
  have hwn_nuc : comm w n ∈ NonAssocRing.nucleus R := by
    rw [comm_apply]; exact commutator_nucleus_mem_nucleus hn w
  have hxn_nuc : comm x n ∈ NonAssocRing.nucleus R := by
    rw [comm_apply]; exact commutator_nucleus_mem_nucleus hn x
  have h1 : comm w n * (comm w n * assoc x y z) = 0 := by
    have hswap : assoc w y z = -assoc y w z := by
      simp only [assoc_apply]; exact associator_swap_left y w z
    have hww : assoc w w z = 0 := by
      simp only [assoc_apply]; exact associator_self_left w z
    calc comm w n * (comm w n * assoc x y z)
        = comm w n * (-(comm x n * assoc w y z)) := by rw [(lem_2_4_3 hn w x y z).1]
      _ = -(comm w n * (comm x n * assoc w y z)) := mul_neg _ _
      _ = -(comm w n * (assoc w y z * comm x n)) := by rw [lem_2_4_2 hxn_nuc w y z]
      _ = -((comm w n * assoc w y z) * comm x n) := by
          rw [mem_leftNucleus_iff_mul_assoc.mp (mem_nucleus_iff.mp hwn_nuc).1]
      _ = -((comm w n * (-assoc y w z)) * comm x n) := by rw [hswap]
      _ = -((-(comm w n * assoc y w z)) * comm x n) := by rw [mul_neg]
      _ = -((-(-(comm y n * assoc w w z))) * comm x n) := by rw [(lem_2_4_3 hn w y w z).1]
      _ = 0 := by rw [hww, mul_zero, neg_zero, neg_zero, zero_mul, neg_zero]
  refine ⟨h1, ?_⟩
  rw [mem_leftNucleus_iff_mul_assoc.mp (mem_nucleus_iff.mp hwn_nuc).1, h1]

end Lemma24

/-! ### 6. Lemmas 2.5 and 2.6 -/

section Lemmas25to26

/-- **Lemma 2.5**: if no nonzero commutator of `R` is nilpotent and nonzero elements of
`NonAssocRing.nucleus R` are not zero divisors in `R` (`HypH2 R`), then every nonzero commutator
in `R` is not a zero divisor in `R` (`HypA R`). -/
theorem lem_2_5 {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R] (hH2 : HypH2 R) :
    HypA R := by
  obtain ⟨hnonnil, hnzd⟩ := hypH2_iff.mp hH2
  rw [hypA_iff]
  intro a b hv
  set v := comm a b
  have hv4_nuc : rightMulPow v 3 ∈ NonAssocRing.nucleus R := fact_2_2_1 a b
  have hv4_ne : rightMulPow v 3 ≠ 0 := hnonnil a b hv 3
  rcases isNotZeroDivisor_iff.mp (hnzd (rightMulPow v 3) hv4_nuc hv4_ne) with hl | hr
  · refine isNotZeroDivisor_iff.mpr (Or.inl (isNotLeftZeroDivisor_iff.mpr ⟨hv, fun t hvt ↦ ?_⟩))
    refine (isNotLeftZeroDivisor_iff.mp hl).2 t ?_
    have hv_mem : v ∈ NonUnitalSubring.closure ({v, t} : Set R) :=
      NonUnitalSubring.subset_closure (by simp)
    have ht_mem : t ∈ NonUnitalSubring.closure ({v, t} : Set R) :=
      NonUnitalSubring.subset_closure (by simp)
    have hv2_mem := mul_mem hv_mem hv_mem
    have hv3_mem := mul_mem hv_mem hv2_mem
    calc rightMulPow v 3 * t
        = (v * (v * (v * v))) * t := by rw [rightMulPow_three]
      _ = (v * ((v * v) * v)) * t := by
          rw [mul_assoc_of_mem_closure_pair hv_mem hv_mem hv_mem]
      _ = ((v * (v * v)) * v) * t := by
          rw [mul_assoc_of_mem_closure_pair hv_mem hv2_mem hv_mem]
      _ = (v * (v * v)) * (v * t) :=
          mul_assoc_of_mem_closure_pair hv3_mem hv_mem ht_mem
      _ = 0 := by rw [hvt, mul_zero]
  · refine isNotZeroDivisor_iff.mpr (Or.inr (isNotRightZeroDivisor_iff.mpr ⟨hv, fun t htv ↦ ?_⟩))
    refine (isNotRightZeroDivisor_iff.mp hr).2 t ?_
    have hv_mem : v ∈ NonUnitalSubring.closure ({v, t} : Set R) :=
      NonUnitalSubring.subset_closure (by simp)
    have ht_mem : t ∈ NonUnitalSubring.closure ({v, t} : Set R) :=
      NonUnitalSubring.subset_closure (by simp)
    have hv2_mem := mul_mem hv_mem hv_mem
    have hv3_mem := mul_mem hv_mem hv2_mem
    calc t * rightMulPow v 3
        = t * (v * (v * (v * v))) := by rw [rightMulPow_three]
      _ = (t * v) * (v * (v * v)) :=
          (mul_assoc_of_mem_closure_pair ht_mem hv_mem hv3_mem).symm
      _ = 0 := by rw [htv, zero_mul]

/-- **Lemma 2.6** (unital form): in a unital, non-associative alternative ring `R` satisfying
`HypH3Unital R`, the nucleus `NonAssocRing.nucleus R` is a field and every nonzero commutator is
not a zero divisor in `R` (`HypA R`). -/
theorem lem_2_6_unital {R : Type*} [NonAssocRing R] [IsAlternative R]
    (hna : ¬ Std.Associative (· * · : R → R → R)) (hH3 : HypH3Unital R) :
    IsField (NonAssocRing.nucleus R) ∧ HypA R := by
  obtain ⟨hnonnil, hsimple⟩ := hypH3Unital_iff.mp hH3
  let I : TwoSidedIdeal (NonAssocRing.nucleus R) :=
    TwoSidedIdeal.mk'
      {n : NonAssocRing.nucleus R | ∀ x y z : R, (n : R) * assoc x y z = 0}
      (fun x y z ↦ by simp)
      (fun {n₁ n₂} hx hy x y z ↦ by
        change ((n₁ : R) + (n₂ : R)) * assoc x y z = 0
        rw [add_mul, hx, hy, add_zero])
      (fun {n} hx x y z ↦ by
        change (-(n : R)) * assoc x y z = 0
        rw [neg_mul, hx, neg_zero])
      (fun {n' n} hn x y z ↦ by
        change ((n' : R) * (n : R)) * assoc x y z = 0
        rw [mem_leftNucleus_iff_mul_assoc.mp (mem_nucleus_iff.mp n'.2).1, hn, mul_zero])
      (fun {n n'} hn x y z ↦ by
        change ((n : R) * (n' : R)) * assoc x y z = 0
        rw [mem_leftNucleus_iff_mul_assoc.mp (mem_nucleus_iff.mp n.2).1,
          lem_2_4_2 n'.2 x y z,
          ← mem_rightNucleus_iff_mul_assoc.mp (mem_nucleus_iff.mp n'.2).2.2,
          hn, zero_mul])
  have hI_bot : I = ⊥ := by
    rcases eq_bot_or_eq_top I with hbot | htop
    · exact hbot
    · exfalso
      have h1 : (1 : NonAssocRing.nucleus R) ∈ I := by rw [htop]; trivial
      rw [TwoSidedIdeal.mem_mk'] at h1
      refine hna ⟨fun x y z ↦ sub_eq_zero.mp ?_⟩
      have h1' := h1 x y z
      rw [coe_one_nucleus, one_mul, assoc_def] at h1'
      exact h1'
  have hcomm_nuc : ∀ n₁ n₂ : NonAssocRing.nucleus R, n₁ * n₂ = n₂ * n₁ := by
    intro n₁ n₂
    have hc_nuc : comm (n₁ : R) (n₂ : R) ∈ NonAssocRing.nucleus R := by
      rw [comm_apply]; exact commutator_nucleus_mem_nucleus n₂.2 (n₁ : R)
    let d : NonAssocRing.nucleus R := ⟨comm (n₁ : R) (n₂ : R), hc_nuc⟩
    have hd_mem : d ∈ I := by
      rw [TwoSidedIdeal.mem_mk']
      intro x y z
      exact (lem_2_4_3 n₂.2 (n₁ : R) x y z).2 (n₁ : R) n₁.2
    rw [hI_bot, TwoSidedIdeal.mem_bot] at hd_mem
    have hd0 : comm (n₁ : R) (n₂ : R) = 0 := congrArg Subtype.val hd_mem
    rw [comm_apply] at hd0
    exact Subtype.ext (sub_eq_zero.mp hd0)
  let instCommNuc : CommRing (NonAssocRing.nucleus R) :=
    { (inferInstance : Ring (NonAssocRing.nucleus R)) with mul_comm := hcomm_nuc }
  have hfN : IsField (NonAssocRing.nucleus R) :=
    (@isSimpleRing_iff_isField (NonAssocRing.nucleus R) instCommNuc).mp hsimple
  refine ⟨hfN, lem_2_5 (hypH2_iff.mpr ⟨hnonnil, fun n hn hn0 ↦ ?_⟩)⟩
  let u : NonAssocRing.nucleus R := ⟨n, hn⟩
  have hu0 : u ≠ 0 := fun h ↦ hn0 (congrArg Subtype.val h)
  obtain ⟨v, huv⟩ := hfN.mul_inv_cancel hu0
  have hvu : (v : R) * n = 1 := by
    have hv1 : v * u = 1 := (hcomm_nuc v u).trans huv
    exact congrArg Subtype.val hv1
  refine isNotZeroDivisor_iff.mpr (Or.inl (isNotLeftZeroDivisor_iff.mpr ⟨hn0, fun t hnt ↦ ?_⟩))
  calc t = 1 * t := (one_mul t).symm
    _ = ((v : R) * n) * t := by rw [hvu]
    _ = (v : R) * (n * t) :=
        mem_leftNucleus_iff_mul_assoc.mp (mem_nucleus_iff.mp v.2).1 n t
    _ = 0 := by rw [hnt, mul_zero]

/-- **Lemma 2.6**: in a non-associative alternative ring `R` satisfying `HypH3 R`, the nucleus
`NonAssocRing.nucleus R` is a field with two-sided identity `e ∈ nucleus R` and every nonzero
commutator is not a zero divisor in `R` (`HypA R`). -/
theorem lem_2_6 {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]
    (hna : ¬ Std.Associative (· * · : R → R → R)) (hH3 : HypH3 R) :
    (∃ e ∈ NonAssocRing.nucleus R, e ≠ 0 ∧ (∀ x : R, e * x = x) ∧ (∀ x : R, x * e = x) ∧
      (∀ n₁ ∈ NonAssocRing.nucleus R, ∀ n₂ ∈ NonAssocRing.nucleus R, n₁ * n₂ = n₂ * n₁) ∧
      ∀ n ∈ NonAssocRing.nucleus R, n ≠ 0 →
        ∃ v ∈ NonAssocRing.nucleus R, n * v = e ∧ v * n = e) ∧ HypA R := by
  obtain ⟨hnonnil, ⟨e, heL, heR⟩, hsimple⟩ := hypH3_iff.mp hH3
  let instR : NonAssocRing R := nonAssocRingOfIdentity e heL heR
  obtain ⟨hfN, hA⟩ := @lem_2_6_unital R instR ‹IsAlternative R› hna
    (@hypH3Unital_iff R instR |>.mpr ⟨hnonnil, hsimple⟩)
  have he0 : e ≠ 0 := by
    intro he0
    obtain ⟨x, y, hxy⟩ := hfN.exists_pair_ne
    apply hxy
    have hz : ∀ z : NonAssocRing.nucleus R, z = 0 := fun z ↦ Subtype.ext <| by
      calc (z : R) = (z : R) * e := (heR z.1).symm
        _ = (z : R) * 0 := by rw [he0]
        _ = 0 := mul_zero _
    rw [hz x, hz y]
  refine ⟨⟨e, @NonAssocRing.one_mem_nucleus R instR, he0, heL, heR,
    fun n₁ hn₁ n₂ hn₂ ↦ congrArg Subtype.val (hfN.mul_comm ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩),
    fun n hn hn0 ↦ ?_⟩, hA⟩
  let u : NonAssocRing.nucleus R := ⟨n, hn⟩
  have hu0 : u ≠ 0 := fun h ↦ hn0 (congrArg Subtype.val h)
  obtain ⟨v, huv⟩ := hfN.mul_inv_cancel hu0
  exact ⟨v.1, v.2, congrArg Subtype.val huv, congrArg Subtype.val ((hfN.mul_comm v u).trans huv)⟩

end Lemmas25to26

/-! ### 7. Proposition 1.4(1) and (2) -/

section Proposition14

/-- **Proposition 1.4(1)** (from `(H2)`): if an alternative ring `R` satisfies `HypH2 R`, then `R`
satisfies `HypA R`. -/
theorem prop_1_4_1_of_hypH2 {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]
    (hH2 : HypH2 R) : HypA R :=
  lem_2_5 hH2

/-- **Proposition 1.4(1)**: if a non-associative alternative ring `R` satisfies
`HypH2 R ∨ HypH3 R`, then `R` satisfies `HypA R`. -/
theorem prop_1_4_1 {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]
    (hna : ¬ Std.Associative (· * · : R → R → R)) (h : HypH2 R ∨ HypH3 R) : HypA R :=
  h.elim lem_2_5 fun h3 ↦ (lem_2_6 hna h3).2

/-- **Proposition 1.4(1)** (unital form): if a unital, non-associative alternative ring `R`
satisfies `HypH2 R ∨ HypH3Unital R`, then `R` satisfies `HypA R`. -/
theorem prop_1_4_1_unital {R : Type*} [NonAssocRing R] [IsAlternative R]
    (hna : ¬ Std.Associative (· * · : R → R → R)) (h : HypH2 R ∨ HypH3Unital R) : HypA R :=
  h.elim lem_2_5 fun h3 ↦ (lem_2_6_unital hna h3).2

/-- **Proposition 1.4(2)** (unital form): if a unital, non-associative alternative ring `R`
satisfies `HypH3Unital R`, then its center `NonAssocRing.assocCenter R` is a field. -/
theorem prop_1_4_2_unital {R : Type*} [NonAssocRing R] [IsAlternative R]
    (hna : ¬ Std.Associative (· * · : R → R → R)) (hH3 : HypH3Unital R) :
    IsField (NonAssocRing.assocCenter R) := by
  obtain ⟨hfN, _⟩ := lem_2_6_unital hna hH3
  have hnuc_le_center : NonAssocRing.nucleus R ≤ NonAssocRing.assocCenter R := by
    intro n hn
    refine mem_assocCenter_iff.mpr ⟨hn, fun r ↦ ?_⟩
    have hc_nuc : comm n r ∈ NonAssocRing.nucleus R := by
      rw [comm_apply]; exact commutator_nucleus_left_mem_nucleus hn r
    have hc0 : comm n r = 0 := by
      by_contra hcne
      let u : NonAssocRing.nucleus R := ⟨comm n r, hc_nuc⟩
      have hu0 : u ≠ 0 := fun h ↦ hcne (congrArg Subtype.val h)
      have hu2_ne : u * u ≠ 0 := fun h ↦ by
        obtain ⟨inv_u, hinv⟩ := hfN.mul_inv_cancel hu0
        have h0 : inv_u * (u * u) = 0 := by rw [h, mul_zero]
        rw [← mul_assoc, hfN.mul_comm inv_u u, hinv, one_mul] at h0
        exact hu0 h0
      obtain ⟨w, hw⟩ := hfN.mul_inv_cancel hu2_ne
      have hw_mul : (w : R) * (comm n r * comm n r) = 1 :=
        congrArg Subtype.val ((hfN.mul_comm w (u * u)).trans hw)
      refine hna ⟨fun x y z ↦ sub_eq_zero.mp ?_⟩
      have hcomm_neg : comm r n = -comm n r := by
        simp only [comm_apply]
        abel
      have hsq_ann : (comm n r * comm n r) * assoc x y z = 0 := by
        have h245 := (lem_2_4_5 hn r x y z).2
        rwa [hcomm_neg, neg_mul_neg] at h245
      calc x * y * z - x * (y * z)
          = assoc x y z := (assoc_def x y z).symm
        _ = 1 * assoc x y z := (one_mul _).symm
        _ = ((w : R) * (comm n r * comm n r)) * assoc x y z := by rw [hw_mul]
        _ = (w : R) * ((comm n r * comm n r) * assoc x y z) :=
            mem_leftNucleus_iff_mul_assoc.mp (mem_nucleus_iff.mp w.2).1 _ _
        _ = 0 := by rw [hsq_ann, mul_zero]
    rw [comm_apply] at hc0
    exact sub_eq_zero.mp hc0
  let e : NonAssocRing.assocCenter R ≃+* NonAssocRing.nucleus R :=
    { toFun := fun c ↦ ⟨c.1, (mem_assocCenter_iff.mp c.2).1⟩
      invFun := fun n ↦ ⟨n.1, hnuc_le_center n.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact e.toMulEquiv.isField hfN

/-- **Proposition 1.4(2)**: if a non-associative alternative ring `R` satisfies `HypH3 R`, then
its center `NonAssocRing.assocCenter R` is a field with two-sided identity `e ∈ assocCenter R`. -/
theorem prop_1_4_2 {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]
    (hna : ¬ Std.Associative (· * · : R → R → R)) (hH3 : HypH3 R) :
    ∃ e ∈ NonAssocRing.assocCenter R, e ≠ 0 ∧ (∀ x : R, e * x = x) ∧ (∀ x : R, x * e = x) ∧
      ∀ c ∈ NonAssocRing.assocCenter R, c ≠ 0 →
        ∃ d ∈ NonAssocRing.assocCenter R, c * d = e ∧ d * c = e := by
  obtain ⟨hnonnil, ⟨e, heL, heR⟩, hsimple⟩ := hypH3_iff.mp hH3
  let instR : NonAssocRing R := nonAssocRingOfIdentity e heL heR
  have hfZ := @prop_1_4_2_unital R instR ‹IsAlternative R› hna
    (@hypH3Unital_iff R instR |>.mpr ⟨hnonnil, hsimple⟩)
  have he0 : e ≠ 0 := by
    intro he0
    obtain ⟨x, y, hxy⟩ := hfZ.exists_pair_ne
    apply hxy
    have hz : ∀ z : NonAssocRing.assocCenter R, z = 0 := fun z ↦ Subtype.ext <| by
      calc (z : R) = (z : R) * e := (heR z.1).symm
        _ = (z : R) * 0 := by rw [he0]
        _ = 0 := mul_zero _
    rw [hz x, hz y]
  refine ⟨e, @NonAssocRing.one_mem_assocCenter R instR, he0, heL, heR, fun c hc hc0 ↦ ?_⟩
  let u : NonAssocRing.assocCenter R := ⟨c, hc⟩
  have hu0 : u ≠ 0 := fun h ↦ hc0 (congrArg Subtype.val h)
  obtain ⟨d, hcd⟩ := hfZ.mul_inv_cancel hu0
  exact ⟨d.1, d.2, congrArg Subtype.val hcd, congrArg Subtype.val ((hfZ.mul_comm d u).trans hcd)⟩

end Proposition14

end Papers.arxiv_2102_09800

end
