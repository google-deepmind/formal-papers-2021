/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenan Fan, Huang Fang, Michael P.
   Friedlander, "Cardinality-constrained structured data-fitting problems", arXiv:2107.11373v2
   (2021-07-23), https://arxiv.org/abs/2107.11373. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2107_11373.Defs

/-!
# Common Vector Atomic Dictionaries and Structural Properties

Formalization of the vector atomic dictionaries in Section 3, Table 1
and Section 6.1: signed canonical unit vectors and the
nonnegative canonical cone, with their atomic gauges, support functions, exposed atoms, atomic
supports, and atomic cardinalities.

## Main declarations

* **Signed canonical unit vectors (`ℓ¹` / `ℓ^∞`)**: `Papers.arxiv_2107_11373.signedUnitVectors`,
  `Papers.arxiv_2107_11373.isFinite_signedUnitVectors`,
  `Papers.arxiv_2107_11373.isCompact_signedUnitVectors`,
  `Papers.arxiv_2107_11373.isCentrosymmetric_signedUnitVectors`,
  `Papers.arxiv_2107_11373.zero_mem_convexHull_signedUnitVectors`,
  `Papers.arxiv_2107_11373.supportFun_signedUnitVectors`,
  `Papers.arxiv_2107_11373.erealSupportFun_signedUnitVectors`,
  `Papers.arxiv_2107_11373.exposedAtoms_signedUnitVectors`,
  `Papers.arxiv_2107_11373.atomicGauge_signedUnitVectors`,
  `Papers.arxiv_2107_11373.signedUnitSupport`,
  `Papers.arxiv_2107_11373.isAtomicSupport_signedUnitSupport`,
  `Papers.arxiv_2107_11373.eq_signedUnitSupport_of_isAtomicSupport`,
  `Papers.arxiv_2107_11373.encard_signedUnitSupport`,
  `Papers.arxiv_2107_11373.atomicCard_signedUnitVectors`.
* **Nonnegative canonical cone**: `Papers.arxiv_2107_11373.nonnegCanonicalCone`,
  `Papers.arxiv_2107_11373.convex_nonnegCanonicalCone`,
  `Papers.arxiv_2107_11373.zero_mem_nonnegCanonicalCone`,
  `Papers.arxiv_2107_11373.mem_nonnegCanonicalCone_iff_forall_nonneg`,
  `Papers.arxiv_2107_11373.atomicGauge_nonnegCanonicalCone`,
  `Papers.arxiv_2107_11373.erealSupportFun_nonnegCanonicalCone`,
  `Papers.arxiv_2107_11373.mem_cone_posSingle_of_forall_nonneg_ne_zero`,
  `Papers.arxiv_2107_11373.mem_span_nnreal_posSingle_of_forall_nonneg`,
  `Papers.arxiv_2107_11373.not_exists_isAtomicSupport_nonnegCanonicalCone`.

## Source correspondence

Read against `main.tex` (`arXiv:2107.11373v2`):
* `\label{tab:common-atoms}` (Rows 1 and 2) and `\label{eq-signed-e}`:
  `Papers.arxiv_2107_11373.signedUnitVectors`, `Papers.arxiv_2107_11373.nonnegCanonicalCone`,
  and their gauge, support, exposed atom, atomic support, and cardinality formulas.

## Formalization Notes

* In `arXiv:2107.11373v2`, Table 1 Row 1 (`main.tex:308-309`) lists
  `\mathrm{supp}_{\mathcal{A}}(x) = \mathrm{cone}(\{e_i \mid x_i > 0\})` for
  `\mathcal{A} = \mathrm{cone}(\{e_1, \dots, e_n\})`. Since `\gamma_{\mathcal{A}}(x) = 0` for
  `x \ge 0`, no nonzero nonnegative `x` admits an atomic support
  (`Papers.arxiv_2107_11373.not_exists_isAtomicSupport_nonnegCanonicalCone`), whereas nonzero
  `x \ge 0` lie in `Convex.cone {e_i | 0 < x i}` and all `x \ge 0` lie in
  `Submodule.span NNReal {e_i | 0 < x i}`.
-/

public section

noncomputable section

open Bornology Filter Set Topology
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2107_11373

section SignedUnitVectors

/-! ### 1. Signed Canonical Unit Vectors (`ℓ¹` / `ℓ^∞`) -/

/-- Signed canonical unit vectors `{±e₁, ..., ±eₙ}` in `EuclideanSpace ℝ (Fin n)`. -/
def signedUnitVectors (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ i : Fin n, x = EuclideanSpace.single i 1 ∨ x = -EuclideanSpace.single i 1}
/-- Definitional formula for `Papers.arxiv_2107_11373.signedUnitVectors`. -/
theorem signedUnitVectors_def (n : ℕ) :
    signedUnitVectors n =
      {x | ∃ i : Fin n, x = EuclideanSpace.single i 1 ∨ x = -EuclideanSpace.single i 1} := by rfl
/-- Membership characterization for `Papers.arxiv_2107_11373.signedUnitVectors`. -/
@[simp, grind =] theorem mem_signedUnitVectors_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ signedUnitVectors n ↔
      ∃ i : Fin n, x = EuclideanSpace.single i 1 ∨ x = -EuclideanSpace.single i 1 := by rfl

private lemma nonempty_signedUnitVectors {n : ℕ} (hn : 0 < n) : (signedUnitVectors n).Nonempty :=
  ⟨EuclideanSpace.single ⟨0, hn⟩ 1, ⟨0, hn⟩, .inl rfl⟩

/-- `signedUnitVectors n` is finite for every `n : ℕ`. -/
theorem isFinite_signedUnitVectors (n : ℕ) : (signedUnitVectors n).Finite := by
  have heq : signedUnitVectors n =
      Set.range (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) ∪
        Set.range (fun i : Fin n ↦ -EuclideanSpace.single i (1 : ℝ)) := by
    ext x; simp only [mem_signedUnitVectors_iff, mem_union, mem_range]
    exact ⟨fun ⟨i, h⟩ ↦ h.elim (fun hx ↦ .inl ⟨i, hx.symm⟩) (fun hx ↦ .inr ⟨i, hx.symm⟩),
      fun h ↦ h.elim (fun ⟨i, hx⟩ ↦ ⟨i, .inl hx.symm⟩) (fun ⟨i, hx⟩ ↦ ⟨i, .inr hx.symm⟩)⟩
  exact heq ▸ (Set.finite_range _).union (Set.finite_range _)

/-- `signedUnitVectors n` is compact for every `n : ℕ`. -/
theorem isCompact_signedUnitVectors (n : ℕ) : IsCompact (signedUnitVectors n) :=
  (isFinite_signedUnitVectors n).isCompact

/-- `signedUnitVectors n` is centrosymmetric. -/
theorem isCentrosymmetric_signedUnitVectors (n : ℕ) :
    IsCentrosymmetric (signedUnitVectors n) := fun x ↦ by
  simp only [mem_signedUnitVectors_iff]
  constructor <;> rintro ⟨i, h | h⟩ <;> refine ⟨i, ?_⟩
  · exact Or.inr (by rw [h])
  · exact Or.inl (by rw [h, neg_neg])
  · exact Or.inr (by rw [neg_eq_iff_eq_neg.1 h])
  · exact Or.inl (by rw [neg_eq_iff_eq_neg.1 h, neg_neg])

/-- When `0 < n`, `0 ∈ convexHull ℝ (signedUnitVectors n)`. -/
theorem zero_mem_convexHull_signedUnitVectors {n : ℕ} (hn : 0 < n) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ convexHull ℝ (signedUnitVectors n) := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hcomb := convex_convexHull ℝ (signedUnitVectors n)
    (subset_convexHull ℝ _ (⟨⟨0, hn⟩, .inl rfl⟩ : e ∈ signedUnitVectors n))
    (subset_convexHull ℝ _ (⟨⟨0, hn⟩, .inr rfl⟩ : -e ∈ signedUnitVectors n))
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  simpa [smul_neg] using hcomb

private lemma inner_signedUnitVectors_le_piNorm {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ signedUnitVectors n) (z : EuclideanSpace ℝ (Fin n)) :
    ⟪a, z⟫_ℝ ≤ ‖z.ofLp‖ := by
  obtain ⟨i, rfl | rfl⟩ := (mem_signedUnitVectors_iff).1 ha
  · rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    exact (le_abs_self (z i)).trans (norm_le_pi_norm z.ofLp i)
  · rw [inner_neg_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    exact (neg_le_abs (z i)).trans (norm_le_pi_norm z.ofLp i)

/-- Real support function of `signedUnitVectors n` equals the `ℓ^∞` norm `‖z.ofLp‖`. -/
theorem supportFun_signedUnitVectors (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    Convex.supportFun (signedUnitVectors n) z = ‖z.ofLp‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : signedUnitVectors 0 = ∅ := by ext a; exact ⟨fun ⟨i, _⟩ ↦ Fin.elim0 i, False.elim⟩
    rw [hemp, Convex.supportFun_def, Set.image_empty, Real.sSup_empty,
      Subsingleton.elim z 0, WithLp.ofLp_zero, norm_zero]
  · have hAne := nonempty_signedUnitVectors hn
    have hAbd := (isCompact_signedUnitVectors n).isBounded
    have Habs : ∀ i : Fin n, |z i| ≤ Convex.supportFun (signedUnitVectors n) z := fun i ↦ by
      rw [abs_le]; refine ⟨?_, ?_⟩
      · have hle := Convex.inner_le_supportFun hAbd
          (⟨i, .inr rfl⟩ : -EuclideanSpace.single i (1 : ℝ) ∈ signedUnitVectors n) z
        rw [inner_neg_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul] at hle
        linarith
      · have hle := Convex.inner_le_supportFun hAbd
          (⟨i, .inl rfl⟩ : EuclideanSpace.single i (1 : ℝ) ∈ signedUnitVectors n) z
        rwa [EuclideanSpace.inner_single_left, conj_trivial, one_mul] at hle
    have hnn : 0 ≤ Convex.supportFun (signedUnitVectors n) z :=
      (abs_nonneg (z ⟨0, hn⟩)).trans (Habs ⟨0, hn⟩)
    exact le_antisymm ((Convex.supportFun_le_iff hAne hAbd).2 fun _ ha ↦
      inner_signedUnitVectors_le_piNorm ha z) ((pi_norm_le_iff_of_nonneg hnn).2 Habs)

/-- For `0 < n`, `Convex.erealSupportFun (signedUnitVectors n) z = (‖z.ofLp‖ : EReal)`. -/
theorem erealSupportFun_signedUnitVectors {n : ℕ} (hn : 0 < n) (z : EuclideanSpace ℝ (Fin n)) :
    Convex.erealSupportFun (signedUnitVectors n) z = (‖z.ofLp‖ : EReal) := by
  rw [← Convex.coe_supportFun_eq_erealSupportFun (nonempty_signedUnitVectors hn)
    (isCompact_signedUnitVectors n).isBounded, supportFun_signedUnitVectors]

/-- For `0 < n`, the atoms of `signedUnitVectors n` exposed by `z` are those achieving
`‖z.ofLp‖`. -/
theorem exposedAtoms_signedUnitVectors {n : ℕ} (hn : 0 < n) (z : EuclideanSpace ℝ (Fin n)) :
    Convex.exposedAtoms (signedUnitVectors n) z =
      {a ∈ signedUnitVectors n | ⟪a, z⟫_ℝ = ‖z.ofLp‖} := by
  ext a; simp [Convex.mem_exposedAtoms_iff, erealSupportFun_signedUnitVectors hn]

/-- Canonical signed support set `{(sign (x i)) • e_i | x i ≠ 0}` for `x`. -/
def signedUnitSupport {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {a | ∃ i : Fin n, x i ≠ 0 ∧ a = (if 0 < x i then (1 : ℝ) else -1) • EuclideanSpace.single i 1}
/-- Definitional formula for `Papers.arxiv_2107_11373.signedUnitSupport`. -/
theorem signedUnitSupport_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    signedUnitSupport x =
      {a | ∃ i : Fin n, x i ≠ 0 ∧
        a = (if 0 < x i then (1 : ℝ) else -1) • EuclideanSpace.single i 1} := by rfl
/-- Membership characterization for `Papers.arxiv_2107_11373.signedUnitSupport`. -/
@[simp, grind =] theorem mem_signedUnitSupport_iff {n : ℕ} {x a : EuclideanSpace ℝ (Fin n)} :
    a ∈ signedUnitSupport x ↔ ∃ i : Fin n, x i ≠ 0 ∧
      a = (if 0 < x i then (1 : ℝ) else -1) • EuclideanSpace.single i 1 := by rfl

private lemma finsupp_finset_sum_apply {α β ι : Type*} [AddCommMonoid β] (s : Finset ι)
    (f : ι → α →₀ β) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.applyAddHom a) f s

private def posSignedAtom {n : ℕ} (i : Fin n) : signedUnitVectors n :=
  ⟨EuclideanSpace.single i 1, ⟨i, .inl rfl⟩⟩

private def negSignedAtom {n : ℕ} (i : Fin n) : signedUnitVectors n :=
  ⟨-EuclideanSpace.single i 1, ⟨i, .inr rfl⟩⟩

private def coordSignedAtom {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    signedUnitVectors n :=
  ⟨(if 0 < x i then (1 : ℝ) else -1) • EuclideanSpace.single i 1,
    by by_cases h : 0 < x i <;> [exact ⟨i, .inl (by simp [h])⟩; exact ⟨i, .inr (by simp [h])⟩]⟩

private lemma signedUnitAtom_eq_iff {n : ℕ} {i j : Fin n} (s₁ s₂ : ℝ) (hs₁ : s₁ = 1 ∨ s₁ = -1)
    (h : s₁ • EuclideanSpace.single i (1 : ℝ) = s₂ • EuclideanSpace.single j (1 : ℝ)) :
    i = j ∧ s₁ = s₂ := by
  have hi := congrFun (congrArg WithLp.ofLp h) i
  by_cases hij : i = j
  · subst hij; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply,
      ↓reduceIte, mul_one] at hi; exact ⟨rfl, hi⟩
  · exfalso; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply,
      ↓reduceIte, hij, mul_one, mul_zero] at hi
    rcases hs₁ with rfl | rfl <;> norm_num at hi

private lemma posSignedAtom_inj {n : ℕ} {i j : Fin n} :
    posSignedAtom i = posSignedAtom j ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hv : (1 : ℝ) • EuclideanSpace.single i (1 : ℝ) =
      (1 : ℝ) • EuclideanSpace.single j (1 : ℝ) := by
    simpa [posSignedAtom] using congrArg Subtype.val h
  exact (signedUnitAtom_eq_iff 1 1 (.inl rfl) hv).1

private lemma negSignedAtom_inj {n : ℕ} {i j : Fin n} :
    negSignedAtom i = negSignedAtom j ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hv : (-1 : ℝ) • EuclideanSpace.single i (1 : ℝ) =
      (-1 : ℝ) • EuclideanSpace.single j (1 : ℝ) := by
    simpa [negSignedAtom, neg_one_smul] using congrArg Subtype.val h
  exact (signedUnitAtom_eq_iff (-1) (-1) (.inr rfl) hv).1

private lemma posSignedAtom_ne_negSignedAtom {n : ℕ} (i j : Fin n) :
    posSignedAtom i ≠ negSignedAtom j := by
  intro h
  have hv : (1 : ℝ) • EuclideanSpace.single i (1 : ℝ) =
      (-1 : ℝ) • EuclideanSpace.single j (1 : ℝ) := by
    simpa [posSignedAtom, negSignedAtom, neg_one_smul] using congrArg Subtype.val h
  linarith [(signedUnitAtom_eq_iff 1 (-1) (.inl rfl) hv).2]

private lemma eq_posSignedAtom_or_negSignedAtom {n : ℕ} (a : signedUnitVectors n) :
    ∃ j : Fin n, a = posSignedAtom j ∨ a = negSignedAtom j := by
  obtain ⟨j, hj | hj⟩ := (mem_signedUnitVectors_iff).1 a.2
  · exact ⟨j, .inl (Subtype.ext hj)⟩
  · exact ⟨j, .inr (Subtype.ext hj)⟩

private noncomputable def signedUnitSupportFinsupp {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    signedUnitVectors n →₀ ℝ := by
  classical exact ∑ i : Fin n, Finsupp.single (coordSignedAtom x i) |x i|

private lemma signedUnitSupportFinsupp_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (a : signedUnitVectors n) :
    signedUnitSupportFinsupp x a =
      ∑ i : Fin n, if coordSignedAtom x i = a then |x i| else 0 := by
  classical
  rw [signedUnitSupportFinsupp, finsupp_finset_sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Finsupp.single_apply]

private lemma signedUnitSupportFinsupp_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (a : signedUnitVectors n) : 0 ≤ signedUnitSupportFinsupp x a := by
  rw [signedUnitSupportFinsupp_apply]
  exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity

private lemma signedUnitSupportFinsupp_sum_smul {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (signedUnitSupportFinsupp x).sum (fun a r ↦ r • (a : EuclideanSpace ℝ (Fin n))) = x := by
  classical
  let eval : (signedUnitVectors n →₀ ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Finsupp.linearCombination ℝ Subtype.val
  have heval : eval (signedUnitSupportFinsupp x) =
      (signedUnitSupportFinsupp x).sum (fun a r ↦ r • (a : EuclideanSpace ℝ (Fin n))) := by
    simp [eval, Finsupp.linearCombination_apply]
  rw [← heval, signedUnitSupportFinsupp, map_sum]; ext j
  change (WithLp.ofLp (∑ i : Fin n, eval (Finsupp.single (coordSignedAtom x i) |x i|))) j = x j
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp only [eval, coordSignedAtom, Finsupp.linearCombination_single, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one]
    by_cases h : 0 < x j <;> [simp [h, abs_of_pos h]; simp [h, abs_of_nonpos (not_lt.1 h)]]
  · intro i _ hij
    by_cases h : 0 < x i <;>
      simp [eval, coordSignedAtom, Finsupp.linearCombination_single, h, hij.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma signedUnitSupportFinsupp_sum_weights {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (signedUnitSupportFinsupp x).sum (fun _ r ↦ r) = ∑ i : Fin n, |x i| := by
  classical
  let wt : (signedUnitVectors n →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (fun _ ↦ (1 : ℝ))
  have hwt : wt (signedUnitSupportFinsupp x) =
      (signedUnitSupportFinsupp x).sum (fun _ r ↦ r) := by
    simp [wt, Finsupp.linearCombination_apply]
  rw [← hwt, signedUnitSupportFinsupp, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [wt, Finsupp.linearCombination_single]

/-- The atomic gauge of `signedUnitVectors n` equals the `ℓ¹` norm `∑ i, |x i|`. -/
theorem atomicGauge_signedUnitVectors (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Convex.atomicGauge (signedUnitVectors n) x = ((∑ i : Fin n, |x i| : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [← signedUnitSupportFinsupp_sum_weights x]
    exact Convex.atomicGauge_le_of_finsupp (signedUnitSupportFinsupp_nonneg x)
      (signedUnitSupportFinsupp_sum_smul x)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [show x = 0 from Subsingleton.elim x 0]
    · set z : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 fun i ↦ if 0 ≤ x i then (1 : ℝ) else -1
      have hz_pol : z ∈ Convex.realPolar (signedUnitVectors n) := by
        rw [Convex.mem_realPolar_iff_erealSupportFun_le_one, erealSupportFun_signedUnitVectors hn,
          ← EReal.coe_one, EReal.coe_le_coe_iff]
        exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by
          by_cases h : 0 ≤ x i <;> simp [z, h]
      have hinner : ⟪x, z⟫_ℝ = ∑ i : Fin n, |x i| := by
        rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RCLike.inner_apply, conj_trivial]
        by_cases h : 0 ≤ x i
        · simp [z, h, abs_of_nonneg h]
        · simp [z, h, abs_of_neg (not_le.1 h)]
      have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ _)
        (Convex.atomicGauge (signedUnitVectors n)) x z
      rw [Convex.fenchelConjugate_atomicGauge_eq_erealIndicator,
        TauCeti.erealIndicator_of_mem hz_pol, innerₗ_apply_apply, hinner] at hfy
      exact EReal.sub_nonpos.1 hfy

/-- `signedUnitSupport x` is an atomic support of `x` with respect to `signedUnitVectors n`. -/
theorem isAtomicSupport_signedUnitSupport {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Convex.IsAtomicSupport (signedUnitVectors n) x (signedUnitSupport x) := by
  refine ⟨fun _ ⟨i, _, ha⟩ ↦ ha ▸ (coordSignedAtom x i).2, ?_, signedUnitSupportFinsupp x,
    signedUnitSupportFinsupp_nonneg x, ?_, signedUnitSupportFinsupp_sum_smul x,
    by rw [signedUnitSupportFinsupp_sum_weights, atomicGauge_signedUnitVectors]⟩
  · have himg : signedUnitSupport x =
        (fun i : Fin n ↦ (coordSignedAtom x i : EuclideanSpace ℝ (Fin n))) ''
          {i : Fin n | x i ≠ 0} := by
      ext a; simp only [mem_signedUnitSupport_iff, mem_image, mem_ofPred_eq, coordSignedAtom]
      exact ⟨fun ⟨i, hi, ha⟩ ↦ ⟨i, hi, ha.symm⟩, fun ⟨i, hi, ha⟩ ↦ ⟨i, hi, ha.symm⟩⟩
    exact himg ▸ (Set.toFinite _).image _
  · intro a; rw [signedUnitSupportFinsupp_apply]
    have hunique : ∀ i j : Fin n, coordSignedAtom x i = coordSignedAtom x j → i = j := fun i j h ↦
      (signedUnitAtom_eq_iff _ _ (by split_ifs <;> simp) (congrArg Subtype.val h)).1
    constructor
    · rintro ⟨i, hi0, hai⟩
      have hai' : coordSignedAtom x i = a := Subtype.ext hai.symm
      rw [Finset.sum_eq_single i]
      · simp [hai', abs_pos.2 hi0]
      · intro j _ hji
        simp [show coordSignedAtom x j ≠ a from fun hja ↦ hji (hunique j i (hja.trans hai'.symm))]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro hpos; by_contra hnot
      have hzero : (∑ i : Fin n, if coordSignedAtom x i = a then |x i| else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases heq : coordSignedAtom x i = a
        · have hxi : x i = 0 := by
            by_contra hi0; exact hnot ⟨i, hi0, (congrArg Subtype.val heq).symm⟩
          simp [heq, hxi]
        · simp [heq]
      linarith

private lemma sum_support_ite_eq {n : ℕ} (c : signedUnitVectors n →₀ ℝ)
    (b : signedUnitVectors n) : (∑ a ∈ c.support, if a = b then c a else 0) = c b := by
  classical
  rw [Finset.sum_ite_eq']
  by_cases hb : b ∈ c.support <;> [simp [hb]; simp [hb, Finsupp.notMem_support_iff.1 hb]]

private lemma finsupp_signedUnit_coord {n : ℕ} (c : signedUnitVectors n →₀ ℝ) (i : Fin n) :
    (c.sum fun a r ↦ r • (a : EuclideanSpace ℝ (Fin n))) i =
      c (posSignedAtom i) - c (negSignedAtom i) := by
  classical
  change (WithLp.ofLp (c.sum fun a r ↦ r • (a : EuclideanSpace ℝ (Fin n)))) i = _
  rw [Finsupp.sum, WithLp.ofLp_sum, Finset.sum_apply, ← sum_support_ite_eq c (posSignedAtom i),
    ← sum_support_ite_eq c (negSignedAtom i), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  obtain ⟨j, rfl | rfl⟩ := eq_posSignedAtom_or_negSignedAtom a
  · simp only [posSignedAtom_inj, posSignedAtom_ne_negSignedAtom, ↓reduceIte, sub_zero]
    by_cases hji : j = i <;> [subst hji; skip] <;> simp [posSignedAtom, *]
  · simp only [(posSignedAtom_ne_negSignedAtom _ _).symm, negSignedAtom_inj, ↓reduceIte, zero_sub]
    by_cases hji : j = i <;> [subst hji; skip] <;> simp [negSignedAtom, *]

private lemma finsupp_signedUnit_sum_weights {n : ℕ} (c : signedUnitVectors n →₀ ℝ) :
    c.sum (fun _ r ↦ r) = ∑ i : Fin n, (c (posSignedAtom i) + c (negSignedAtom i)) := by
  classical
  rw [Finsupp.sum]
  have hrhs : ∑ i : Fin n, (c (posSignedAtom i) + c (negSignedAtom i)) =
      ∑ a ∈ c.support, ∑ i : Fin n, ((if a = posSignedAtom i then c a else 0) +
        (if a = negSignedAtom i then c a else 0)) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_add_distrib, sum_support_ite_eq, sum_support_ite_eq]
  rw [hrhs]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  obtain ⟨j, rfl | rfl⟩ := eq_posSignedAtom_or_negSignedAtom a
  · rw [Finset.sum_eq_single j]
    · simp [posSignedAtom_ne_negSignedAtom]
    · intro i _ hij; simp [posSignedAtom_inj, hij.symm, posSignedAtom_ne_negSignedAtom]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [Finset.sum_eq_single j]
    · simp [(posSignedAtom_ne_negSignedAtom j j).symm]
    · intro i _ hij; simp [(posSignedAtom_ne_negSignedAtom i j).symm, negSignedAtom_inj, hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Uniqueness of atomic support for `signedUnitVectors n`: every `IsAtomicSupport` equals
`signedUnitSupport x`. -/
theorem eq_signedUnitSupport_of_isAtomicSupport {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : Convex.IsAtomicSupport (signedUnitVectors n) x S) : S = signedUnitSupport x := by
  obtain ⟨hSA, _, c, hc, hsupp, hsum, hgauge⟩ := hS
  rw [atomicGauge_signedUnitVectors, EReal.coe_eq_coe_iff, finsupp_signedUnit_sum_weights] at hgauge
  have hcoord (i : Fin n) : x i = c (posSignedAtom i) - c (negSignedAtom i) := by
    rw [← hsum, finsupp_signedUnit_coord]
  have hle_i (i : Fin n) : |x i| ≤ c (posSignedAtom i) + c (negSignedAtom i) := by
    rw [hcoord i]
    exact (abs_sub _ _).trans_eq
      (by rw [abs_of_nonneg (hc (posSignedAtom i)), abs_of_nonneg (hc (negSignedAtom i))])
  have hcoord_eq (i : Fin n) : |x i| = c (posSignedAtom i) + c (negSignedAtom i) := by
    by_contra hne
    have hlt : ∑ j : Fin n, |x j| < ∑ j : Fin n, (c (posSignedAtom j) + c (negSignedAtom j)) :=
      Finset.sum_lt_sum (fun j _ ↦ hle_i j) ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle_i i) hne⟩
    linarith
  have hc_pos (i : Fin n) : c (posSignedAtom i) = if 0 < x i then x i else 0 := by
    have h1 := hcoord i; have h2 := hcoord_eq i
    have hnn := hc (negSignedAtom i); have hnn' := hc (posSignedAtom i)
    by_cases h : 0 < x i <;> [rw [abs_of_pos h] at h2; rw [abs_of_nonpos (not_lt.1 h)] at h2] <;>
      simp [h] <;> linarith
  have hc_neg (i : Fin n) : c (negSignedAtom i) = if x i < 0 then -x i else 0 := by
    have h1 := hcoord i; have h2 := hcoord_eq i
    have hnn := hc (negSignedAtom i); have hnn' := hc (posSignedAtom i)
    by_cases h : x i < 0 <;> [rw [abs_of_neg h] at h2; rw [abs_of_nonneg (not_lt.1 h)] at h2] <;>
      simp [h] <;> linarith
  ext a; rw [mem_signedUnitSupport_iff]; constructor
  · intro haS
    have haA : a ∈ signedUnitVectors n := hSA haS
    have hpos : 0 < c ⟨a, haA⟩ := (hsupp ⟨a, haA⟩).1 haS
    obtain ⟨i, hi | hi⟩ := eq_posSignedAtom_or_negSignedAtom ⟨a, haA⟩
    · rw [hi, hc_pos i] at hpos
      have hx_pos : 0 < x i := by by_contra h; simp [h] at hpos
      exact ⟨i, hx_pos.ne', by simpa [posSignedAtom, hx_pos] using congrArg Subtype.val hi⟩
    · rw [hi, hc_neg i] at hpos
      have hx_neg : x i < 0 := by by_contra h; simp [h] at hpos
      exact ⟨i, hx_neg.ne,
        by simpa [negSignedAtom, not_lt.2 hx_neg.le] using congrArg Subtype.val hi⟩
  · rintro ⟨i, hi0, rfl⟩
    by_cases h : 0 < x i
    · simpa [posSignedAtom, h] using (hsupp (posSignedAtom i)).2 (by simp [hc_pos i, h])
    · have hlt : x i < 0 := lt_of_le_of_ne (not_lt.1 h) hi0
      simpa [negSignedAtom, h] using (hsupp (negSignedAtom i)).2 (by simp [hc_neg i, hlt])

/-- The extended cardinality of `signedUnitSupport x` equals the number of nonzero coordinates of
`x`. -/
theorem encard_signedUnitSupport {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (signedUnitSupport x).encard =
      ((Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card : ℕ∞) := by
  classical
  let φ : {i : Fin n // x i ≠ 0} → EuclideanSpace ℝ (Fin n) := fun i ↦
    (if 0 < x i.1 then (1 : ℝ) else -1) • EuclideanSpace.single i.1 1
  have hinj : Function.Injective φ := fun i j hij ↦
    Subtype.ext (signedUnitAtom_eq_iff _ _ (by split_ifs <;> simp) hij).1
  have hrange : Set.range φ = signedUnitSupport x := by
    ext a; simp only [Set.mem_range, Subtype.exists, mem_signedUnitSupport_iff, φ]
    exact ⟨fun ⟨i, hi, ha⟩ ↦ ⟨i, hi, ha.symm⟩, fun ⟨i, hi, ha⟩ ↦ ⟨i, hi, ha.symm⟩⟩
  rw [← hrange, hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_subtype]

/-- The atomic cardinality of `signedUnitVectors n` at `x` equals the number of nonzero
coordinates `‖x‖₀`. -/
theorem atomicCard_signedUnitVectors (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Convex.atomicCard (signedUnitVectors n) x =
      ((Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card : ℕ∞) := by
  classical
  refine le_antisymm
    ((isAtomicSupport_signedUnitSupport x).encard_ge_atomicCard.trans_eq
      (encard_signedUnitSupport x)) ?_
  rw [Convex.atomicCard_def]
  refine le_sInf fun m ⟨c, _, hsum, hm⟩ ↦ hm ▸ ?_
  norm_cast
  have hcoord : ∀ k : Fin n, x k = c (posSignedAtom k) - c (negSignedAtom k) := fun k ↦ by
    rw [← hsum, finsupp_signedUnit_coord]
  let g : {i : Fin n // x i ≠ 0} → c.support := fun i ↦
    ⟨if c (posSignedAtom i.1) = 0 then negSignedAtom i.1 else posSignedAtom i.1, by
      rw [Finsupp.mem_support_iff]
      by_cases hp : c (posSignedAtom i.1) = 0
      · simp only [hp, ↓reduceIte]
        intro hn0; exact i.2 (by rw [hcoord i.1, hp, hn0, sub_self])
      · simp [hp]⟩
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    have hv := congrArg Subtype.val hij; dsimp only [g] at hv
    apply Subtype.ext
    by_cases hp : c (posSignedAtom i.1) = 0 <;> by_cases hq : c (posSignedAtom j.1) = 0
    · simp only [hp, hq, ↓reduceIte, negSignedAtom_inj] at hv; exact hv
    · simp only [hp, hq, ↓reduceIte] at hv
      exact absurd hv.symm (posSignedAtom_ne_negSignedAtom _ _)
    · simp only [hp, hq, ↓reduceIte] at hv
      exact absurd hv (posSignedAtom_ne_negSignedAtom _ _)
    · simp only [hp, hq, ↓reduceIte, posSignedAtom_inj] at hv; exact hv
  have hcard := Fintype.card_le_of_injective g hg_inj
  rwa [Fintype.card_subtype, Fintype.card_coe] at hcard

end SignedUnitVectors

section NonnegCanonicalCone

/-! ### 2. Nonnegative Canonical Cone -/

/-- Nonnegative canonical cone `Convex.cone {e₁, ..., eₙ}` in `EuclideanSpace ℝ (Fin n)`. -/
def nonnegCanonicalCone (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Convex.cone {x | ∃ i : Fin n, x = EuclideanSpace.single i 1}
/-- Definitional formula for `Papers.arxiv_2107_11373.nonnegCanonicalCone`. -/
theorem nonnegCanonicalCone_def (n : ℕ) :
    nonnegCanonicalCone n = Convex.cone {x | ∃ i : Fin n, x = EuclideanSpace.single i 1} := by rfl
/-- Membership characterization for `Papers.arxiv_2107_11373.nonnegCanonicalCone`. -/
@[simp, grind =] theorem mem_nonnegCanonicalCone_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ nonnegCanonicalCone n ↔
      x ∈ Convex.cone {x | ∃ i : Fin n, x = EuclideanSpace.single i 1} := by rfl

/-- `nonnegCanonicalCone n` is convex. -/
theorem convex_nonnegCanonicalCone (n : ℕ) : Convex ℝ (nonnegCanonicalCone n) :=
  Convex.convex_cone _

/-- When `0 < n`, `0 ∈ nonnegCanonicalCone n`. -/
theorem zero_mem_nonnegCanonicalCone {n : ℕ} (hn : 0 < n) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ nonnegCanonicalCone n := by
  rw [nonnegCanonicalCone_def, Convex.cone_def]
  exact subset_convexHull ℝ _ (Convex.zero_mem_ray_of_nonempty
    ⟨EuclideanSpace.single ⟨0, hn⟩ 1, ⟨⟨0, hn⟩, rfl⟩⟩)

private lemma eq_sum_posSingle_of_forall_nonneg {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin n, 0 ≤ x i) :
    x = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < x i),
      x i • EuclideanSpace.single i (1 : ℝ) := by
  classical
  let P : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 0 < x i
  ext j
  change x j = (WithLp.ofLp (∑ i ∈ P, x i • EuclideanSpace.single i (1 : ℝ))) j
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  by_cases hj : j ∈ P
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij.symm]
    · intro hnot; exact absurd hj hnot
  · have hxj : x j = 0 := le_antisymm
      (not_lt.1 fun hpos ↦ hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hpos⟩)) (hx j)
    rw [hxj, eq_comm]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
    simp [hij.symm]

/-- Every nonzero nonnegative vector `x` lies in `Convex.cone {e_i | 0 < x i}`. -/
theorem mem_cone_posSingle_of_forall_nonneg_ne_zero {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin n, 0 ≤ x i) (hx0 : x ≠ 0) :
    x ∈ Convex.cone {a | ∃ i : Fin n, 0 < x i ∧ a = EuclideanSpace.single i 1} := by
  classical
  let Apos : Set (EuclideanSpace ℝ (Fin n)) :=
    {a | ∃ i : Fin n, 0 < x i ∧ a = EuclideanSpace.single i 1}
  change x ∈ Convex.cone Apos
  let P : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 0 < x i
  have hP_ne : P.Nonempty := by
    by_contra hP; rw [Finset.not_nonempty_iff_eq_empty] at hP
    exact hx0 (by rw [eq_sum_posSingle_of_forall_nonneg hx]; simp [P, hP])
  obtain ⟨i₀, hi₀⟩ := hP_ne
  set S : ℝ := ∑ i ∈ P, x i
  have hS_pos : 0 < S := lt_of_lt_of_le (Finset.mem_filter.1 hi₀).2
    (Finset.single_le_sum (fun i hi ↦ (Finset.mem_filter.1 hi).2.le) hi₀)
  have hsum1 : ∑ i ∈ P, x i / S = 1 := by rw [← Finset.sum_div]; exact div_self hS_pos.ne'
  have hx_eq : x = P.centerMass (fun i ↦ x i / S)
      (fun i ↦ S • EuclideanSpace.single i (1 : ℝ)) := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1]
    refine (eq_sum_posSingle_of_forall_nonneg hx).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [smul_smul, div_mul_cancel₀ _ hS_pos.ne']
  rw [Convex.cone_def, hx_eq]
  exact P.centerMass_mem_convexHull
    (fun i hi ↦ div_nonneg (Finset.mem_filter.1 hi).2.le hS_pos.le)
    (hsum1.symm ▸ zero_lt_one)
    (fun i hi ↦ (Convex.mem_ray_iff).2
      ⟨S, hS_pos.le, _, ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩, rfl⟩)

/-- Every nonnegative vector `x` (including `x = 0`) lies in the `NNReal`-submodule span of the
positive-coordinate canonical unit vectors `{e_i | 0 < x i}`. -/
theorem mem_span_nnreal_posSingle_of_forall_nonneg {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin n, 0 ≤ x i) :
    x ∈ Submodule.span NNReal {a | ∃ i : Fin n, 0 < x i ∧ a = EuclideanSpace.single i 1} := by
  classical
  let Apos : Set (EuclideanSpace ℝ (Fin n)) :=
    {a | ∃ i : Fin n, 0 < x i ∧ a = EuclideanSpace.single i 1}
  change x ∈ Submodule.span NNReal Apos
  have hx_eq : x = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < x i),
      (⟨x i, hx i⟩ : NNReal) • EuclideanSpace.single i (1 : ℝ) :=
    (eq_sum_posSingle_of_forall_nonneg hx).trans (Finset.sum_congr rfl fun i _ ↦
      (NNReal.smul_def (⟨x i, hx i⟩ : NNReal) (EuclideanSpace.single i (1 : ℝ))).symm)
  rw [hx_eq]
  exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩)

/-- For `0 < n`, `x ∈ nonnegCanonicalCone n` iff all coordinates of `x` are nonnegative. -/
theorem mem_nonnegCanonicalCone_iff_forall_nonneg {n : ℕ} (hn : 0 < n)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ nonnegCanonicalCone n ↔ ∀ i : Fin n, 0 ≤ x i := by
  constructor
  · intro hx
    rw [nonnegCanonicalCone_def, Convex.cone_def] at hx
    have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 ≤ y i} := by
      intro u hu v hv a b ha hb _ i
      simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
      exact add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb (hv i))
    have hsub :
        Convex.ray {z : EuclideanSpace ℝ (Fin n) | ∃ i : Fin n, z = EuclideanSpace.single i 1} ⊆
          {y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 ≤ y i} := by
      rintro y hy j
      obtain ⟨t, ht, _, ⟨i, rfl⟩, rfl⟩ := (Convex.mem_ray_iff).1 hy
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      split_ifs <;> [exact mul_nonneg ht zero_le_one; exact (mul_zero t).ge]
    exact convexHull_min hsub hconv hx
  · intro hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact zero_mem_nonnegCanonicalCone hn
    · have hmem := mem_cone_posSingle_of_forall_nonneg_ne_zero hx hx0
      rw [nonnegCanonicalCone_def, Convex.cone_def]
      rw [Convex.cone_def] at hmem
      refine convexHull_mono (fun y hy ↦ ?_) hmem
      obtain ⟨t, ht, _, ⟨i, _, rfl⟩, rfl⟩ := (Convex.mem_ray_iff).1 hy
      exact (Convex.mem_ray_iff).2 ⟨t, ht, _, ⟨i, rfl⟩, rfl⟩

private lemma ereal_nonpos_of_forall_pos_le_coe {u : EReal}
    (h : ∀ r : ℝ, 0 < r → u ≤ (r : EReal)) : u ≤ 0 := by
  cases u with
  | bot => exact bot_le
  | top => exact absurd (top_le_iff.1 (h 1 zero_lt_one)) (EReal.coe_ne_top 1)
  | coe s =>
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; by_contra hs
    linarith [EReal.coe_le_coe_iff.1 (h (s / 2) (half_pos (not_le.1 hs)))]

/-- For `0 < n`, `Convex.atomicGauge (nonnegCanonicalCone n) x` equals the indicator of the
nonnegative orthant `{y | ∀ i, 0 ≤ y i}`. -/
theorem atomicGauge_nonnegCanonicalCone {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    Convex.atomicGauge (nonnegCanonicalCone n) x =
      TauCeti.erealIndicator {y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 ≤ y i} x := by
  have hAne : (nonnegCanonicalCone n).Nonempty := ⟨0, zero_mem_nonnegCanonicalCone hn⟩
  by_cases hx : ∀ i : Fin n, 0 ≤ x i
  · rw [TauCeti.erealIndicator_of_mem hx]
    refine le_antisymm (ereal_nonpos_of_forall_pos_le_coe fun r hr ↦ ?_)
      (Convex.atomicGauge_nonneg _ _)
    have hx_mem : (r⁻¹ • x) ∈ nonnegCanonicalCone n :=
      (mem_nonnegCanonicalCone_iff_forall_nonneg hn).2 fun i ↦ mul_nonneg (inv_pos.2 hr).le (hx i)
    have hsum : (Finsupp.single (⟨r⁻¹ • x, hx_mem⟩ : nonnegCanonicalCone n) r).sum
        (fun b s ↦ s • (b : EuclideanSpace ℝ (Fin n))) = x := by
      rw [Finsupp.sum_single_index (by simp)]
      exact smul_inv_smul₀ hr.ne' x
    have hle := Convex.atomicGauge_le_of_finsupp (A := nonnegCanonicalCone n)
      (c := Finsupp.single ⟨r⁻¹ • x, hx_mem⟩ r)
      (fun b ↦ by rw [Finsupp.single_apply]; split_ifs <;> linarith) hsum
    rwa [Finsupp.sum_single_index rfl] at hle
  · rw [TauCeti.erealIndicator_of_notMem hx]; by_contra hne_top
    have hcone := (Convex.atomicGauge_ne_top_iff_mem_cone hAne x).1 hne_top
    rw [Convex.cone_def] at hcone
    have hsub : Convex.ray (nonnegCanonicalCone n) ⊆ nonnegCanonicalCone n := by
      rintro _ hy; obtain ⟨t, ht, a, ha, rfl⟩ := (Convex.mem_ray_iff).1 hy
      rw [mem_nonnegCanonicalCone_iff_forall_nonneg hn] at ha ⊢
      exact fun i ↦ mul_nonneg ht (ha i)
    exact hx ((mem_nonnegCanonicalCone_iff_forall_nonneg hn).1
      (convexHull_min hsub (convex_nonnegCanonicalCone n) hcone))

/-- For `0 < n`, `Convex.erealSupportFun (nonnegCanonicalCone n) z` equals the indicator of the
nonpositive orthant `{w | ∀ i, w i ≤ 0}`. -/
theorem erealSupportFun_nonnegCanonicalCone {n : ℕ} (hn : 0 < n) (z : EuclideanSpace ℝ (Fin n)) :
    Convex.erealSupportFun (nonnegCanonicalCone n) z =
      TauCeti.erealIndicator {w : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, w i ≤ 0} z := by
  by_cases hz : ∀ i : Fin n, z i ≤ 0
  · rw [TauCeti.erealIndicator_of_mem hz]
    refine le_antisymm (Convex.erealSupportFun_le_iff.2 fun a ha ↦ ?_)
      (by simpa using Convex.le_erealSupportFun (zero_mem_nonnegCanonicalCone hn) z)
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff, PiLp.inner_apply]
    have ha' := (mem_nonnegCanonicalCone_iff_forall_nonneg hn).1 ha
    exact Finset.sum_nonpos fun i _ ↦ by
      rw [RCLike.inner_apply, conj_trivial]
      exact mul_nonpos_of_nonpos_of_nonneg (hz i) (ha' i)
  · rw [TauCeti.erealIndicator_of_notMem hz, EReal.eq_top_iff_forall_lt]
    push Not at hz; obtain ⟨i, hi⟩ := hz; intro M
    let t : ℝ := (max M 0 + 1) / z i
    have ht : 0 ≤ t := div_nonneg (by positivity) hi.le
    have hmem : t • EuclideanSpace.single i (1 : ℝ) ∈ nonnegCanonicalCone n := by
      rw [mem_nonnegCanonicalCone_iff_forall_nonneg hn]; intro j
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      split_ifs <;> [exact mul_nonneg ht zero_le_one; exact (mul_zero t).ge]
    have hlt : (M : EReal) < (⟪t • EuclideanSpace.single i (1 : ℝ), z⟫_ℝ : EReal) := by
      rw [real_inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul,
        EReal.coe_lt_coe_iff]
      linarith [div_mul_cancel₀ (max M 0 + 1) hi.ne', le_max_left M 0]
    exact hlt.trans_le (Convex.le_erealSupportFun hmem z)

/-- For `0 < n` and any nonzero nonnegative vector `x`, no subset `S` satisfies
`Convex.IsAtomicSupport (nonnegCanonicalCone n) x S` because
`Convex.atomicGauge (nonnegCanonicalCone n) x = 0`. -/
theorem not_exists_isAtomicSupport_nonnegCanonicalCone {n : ℕ} (hn : 0 < n)
    {x : EuclideanSpace ℝ (Fin n)} (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx0 : x ≠ 0) :
    ¬ ∃ S, Convex.IsAtomicSupport (nonnegCanonicalCone n) x S := by
  rintro ⟨S, _, _, c, hc, _, hsum, hgauge⟩
  rw [atomicGauge_nonnegCanonicalCone hn, TauCeti.erealIndicator_of_mem hx_nn,
    ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hgauge
  have hc0 : ∀ a ∈ c.support, c a = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hc a).1 hgauge
  exact hx0 (hsum ▸ Finset.sum_eq_zero fun a ha ↦ by dsimp only; rw [hc0 a ha, zero_smul])

end NonnegCanonicalCone

end Papers.arxiv_2107_11373

end
