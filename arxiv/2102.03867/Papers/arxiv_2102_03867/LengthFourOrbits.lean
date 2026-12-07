module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey B. Remmel and
   Sittipong Thamrongpairoj, "Positional Marked Patterns in Permutations",
   arXiv:2102.03867 (v4), https://arxiv.org/abs/2102.03867 (DOI: 10.46298/dmtcs.7171).
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2102_03867.Symmetries

/-!
# Equivalence Classes of Positional Marked Patterns of Length Four: Dihedral Orbits

Formalization of the 16 dihedral orbit representatives of `S_4^*` (Section 4, Figure 7
`\label{allrep4}`) and the disproof of the Section 5 line 1608 variant (`134\underline{2}` vs
`\underline{2}413`) from Jeffrey B. Remmel and Sittipong Thamrongpairoj, *Positional Marked Patterns
in Permutations*, `arXiv:2102.03867v4` (`pmp.tex`).

## Main declarations

- **Geometric equivalence classes of `S_4^*` (Figure 7 `\label{allrep4}`)**:
  `MarkedPattern.d4OrbitFinset`, `MarkedPattern.len4OrbitReps`,
  `MarkedPattern.card_len4OrbitReps`, `MarkedPattern.card_ofSize_four`,
  `MarkedPattern.len4OrbitReps_subset_ofSize_four`,
  `MarkedPattern.pairwiseDisjoint_orbit_len4OrbitReps`,
  `MarkedPattern.biUnion_d4OrbitFinset_len4OrbitReps`,
  `MarkedPattern.existsUnique_len4OrbitReps_mem_orbit`,
  `MarkedPattern.exists_len4OrbitReps_isPmpWilfEquivalent`.
- **Four-index match characterizations and Section 5 typo disproof**:
  `hasPmpMatch_pmp1342At4_iff`, `hasPmpMatch_pmp2413At1_iff`,
  `MarkedPattern.not_isPmpWilfEquivalent_pmp1342At4_pmp2413At1`.

## Source correspondence

Corresponds to Section 4 (`\label{yoyo}`, lines 1056–1083) and Section 5 closing remark
(lines 1608–1619) of `arXiv:2102.03867v4` (`pmp.tex`):
- Section 4, Figure 7 (`\label{allrep4}`): `MarkedPattern.len4OrbitReps`,
  `MarkedPattern.card_len4OrbitReps`, `MarkedPattern.card_ofSize_four`,
  `MarkedPattern.pairwiseDisjoint_orbit_len4OrbitReps`,
  `MarkedPattern.existsUnique_len4OrbitReps_mem_orbit`.
- Section 5 closing remark (lines 1608–1615):
  `MarkedPattern.not_isPmpWilfEquivalent_pmp1342At4_pmp2413At1`.

## Formalization notes

- **Section 5 closing remark (line 1608)**: Section 4 (line 1396, Figure 9 `\label{conj2}`)
  conjectures the equivalence of `13\underline{4}2` and `\underline{2}413` (matching their shared
  polynomials in Section 4.1), whereas Section 5 (line 1608) writes `134\underline{2}` and
  `\underline{2}413`; the latter pair fails `pmp`-Wilf equivalence at `n = 6` (`x^2` coefficients
  `43` vs `44`, proved in `MarkedPattern.not_isPmpWilfEquivalent_pmp1342At4_pmp2413At1`).
-/

@[expose] public section

namespace Papers.arxiv_2102_03867

open Equiv (Perm)

/-! ### 1. Sixteen Geometric Orbit Representatives of `S_4^*` -/

namespace MarkedPattern

section OrbitsSizeFour

/-- Acting by `DihedralGroup 4` preserves the size of a positional marked pattern. -/
@[simp, grind =] theorem size_smul (g : DihedralGroup 4) (τ : MarkedPattern) :
    (g • τ).size = τ.size := by
  have hr : ∀ i : ZMod 4, (DihedralGroup.r i • τ).size = τ.size := fun i ↦ by
    fin_cases i
    · erw [r_zero_smul]
    · erw [r_one_smul]; simp
    · erw [r_two_smul]; simp
    · erw [r_three_smul]; simp
  have hsr : ∀ i : ZMod 4, (DihedralGroup.sr i • τ).size = τ.size := fun i ↦ by
    fin_cases i
    · erw [sr_zero_smul]; simp
    · erw [sr_one_smul]; simp
    · erw [sr_two_smul]; simp
    · erw [sr_three_smul]; simp
  rcases g with i | i
  · exact hr i
  · exact hsr i

/-- The finite `DihedralGroup 4` orbit of a positional marked pattern `τ`. -/
def d4OrbitFinset (τ : MarkedPattern) : Finset MarkedPattern :=
  (Finset.univ : Finset (DihedralGroup 4)).image (· • τ)

theorem d4OrbitFinset_def (τ : MarkedPattern) :
    d4OrbitFinset τ = (Finset.univ : Finset (DihedralGroup 4)).image (· • τ) := rfl

@[simp, grind =] theorem mem_d4OrbitFinset_iff {x τ : MarkedPattern} :
    x ∈ d4OrbitFinset τ ↔ x ∈ MulAction.orbit (DihedralGroup 4) τ := by
  rw [d4OrbitFinset_def, Finset.mem_image]
  simp only [Finset.mem_univ, true_and, MulAction.mem_orbit_iff]

/-- Coercing `d4OrbitFinset τ` to `Set MarkedPattern` yields `MulAction.orbit (DihedralGroup 4) τ`.
-/
@[simp] theorem coe_d4OrbitFinset (τ : MarkedPattern) :
    (d4OrbitFinset τ : Set MarkedPattern) = MulAction.orbit (DihedralGroup 4) τ := by
  ext x; simp

/-- Every element in `d4OrbitFinset τ` has the same size as `τ`. -/
theorem d4OrbitFinset_subset_ofSize {k : ℕ} {τ : MarkedPattern} (hτ : τ ∈ ofSize k) :
    d4OrbitFinset τ ⊆ ofSize k := by
  intro x hx
  rcases MulAction.mem_orbit_iff.mp (mem_d4OrbitFinset_iff.mp hx) with ⟨g, rfl⟩
  rw [mem_ofSize, size_smul]
  exact mem_ofSize.mp hτ

private def d4OrbitList (τ : MarkedPattern) : List MarkedPattern :=
  [τ, τ.rotate90, τ.revComplement, τ.rotate90.rotate90.rotate90,
   τ.inv, τ.complement, τ.inv.rotate90.rotate90, τ.reverse]

private lemma toFinset_d4OrbitList (τ : MarkedPattern) :
    (d4OrbitList τ).toFinset = d4OrbitFinset τ := by
  ext x
  rw [List.mem_toFinset, mem_d4OrbitFinset_iff, MulAction.mem_orbit_iff]
  simp only [d4OrbitList, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨DihedralGroup.r 0, r_zero_smul x⟩
    · exact ⟨DihedralGroup.r 3, r_three_smul τ⟩
    · exact ⟨DihedralGroup.r 2, r_two_smul τ⟩
    · exact ⟨DihedralGroup.r 1, r_one_smul τ⟩
    · exact ⟨DihedralGroup.sr 0, sr_zero_smul τ⟩
    · exact ⟨DihedralGroup.sr 1, sr_one_smul τ⟩
    · exact ⟨DihedralGroup.sr 2, sr_two_smul τ⟩
    · exact ⟨DihedralGroup.sr 3, sr_three_smul τ⟩
  · rintro ⟨g, rfl⟩
    have hr : ∀ i : ZMod 4, (DihedralGroup.r i • τ) = τ ∨
        (DihedralGroup.r i • τ) = τ.rotate90 ∨
        (DihedralGroup.r i • τ) = τ.revComplement ∨
        (DihedralGroup.r i • τ) = τ.rotate90.rotate90.rotate90 := fun i ↦ by
      fin_cases i
      · exact Or.inl (by erw [r_zero_smul])
      · exact Or.inr (Or.inr (Or.inr (by erw [r_one_smul])))
      · exact Or.inr (Or.inr (Or.inl (by erw [r_two_smul])))
      · exact Or.inr (Or.inl (by erw [r_three_smul]))
    have hsr : ∀ i : ZMod 4, (DihedralGroup.sr i • τ) = τ.inv ∨
        (DihedralGroup.sr i • τ) = τ.complement ∨
        (DihedralGroup.sr i • τ) = τ.inv.rotate90.rotate90 ∨
        (DihedralGroup.sr i • τ) = τ.reverse := fun i ↦ by
      fin_cases i
      · exact Or.inl (by erw [sr_zero_smul])
      · exact Or.inr (Or.inl (by erw [sr_one_smul]))
      · exact Or.inr (Or.inr (Or.inl (by erw [sr_two_smul])))
      · exact Or.inr (Or.inr (Or.inr (by erw [sr_three_smul])))
    rcases g with i | i
    · rcases hr i with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases hsr i with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

private def pmpCode (τ : MarkedPattern) : ℕ × List ℕ :=
  (τ.mark.val, (List.finRange τ.pattern.size).map fun i ↦ (τ.pattern.perm i).val)

private lemma pmpCode_injective : Function.Injective pmpCode := by
  intro τ₁ τ₂ h
  rcases Prod.mk.inj h with ⟨hm, hl⟩
  have hlen : ((List.finRange τ₁.pattern.size).map
        fun i ↦ (τ₁.pattern.perm i).val).length =
      ((List.finRange τ₂.pattern.size).map
        fun i ↦ (τ₂.pattern.perm i).val).length := congrArg List.length hl
  simp only [List.length_map, List.length_finRange] at hlen
  have hsz : τ₁.size = τ₂.size := by simpa only [size_def] using hlen
  refine eq_of_size_eq hsz (fun i ↦ ?_) hm
  have hi1 : i.val < ((List.finRange τ₁.pattern.size).map
      fun j ↦ (τ₁.pattern.perm j).val).length := by
    simp only [List.length_map, List.length_finRange]; exact i.isLt
  have hget := congrArg (fun l : List ℕ ↦ l[i.val]?) hl
  simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem (hl ▸ hi1),
    Option.some.injEq, List.getElem_map, List.getElem_finRange] at hget
  refine Eq.trans ?_ (hget.trans ?_)
  · exact congrArg (fun k : Fin τ₁.pattern.size ↦ (τ₁.pattern.perm k).val) (Fin.ext rfl)
  · exact congrArg (fun k : Fin τ₂.pattern.size ↦ (τ₂.pattern.perm k).val) (Fin.ext rfl)

private lemma disjoint_d4OrbitFinset_of_notMem {r₁ r₂ : MarkedPattern}
    (h : r₂ ∉ d4OrbitFinset r₁) : Disjoint (d4OrbitFinset r₁) (d4OrbitFinset r₂) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rcases MulAction.mem_orbit_iff.mp (mem_d4OrbitFinset_iff.mp hx1) with ⟨g₁, rfl⟩
  rcases MulAction.mem_orbit_iff.mp (mem_d4OrbitFinset_iff.mp hx2) with ⟨g₂, heq⟩
  refine h (mem_d4OrbitFinset_iff.mpr (MulAction.mem_orbit_iff.mpr ⟨g₂⁻¹ * g₁, ?_⟩))
  rw [mul_smul, ← heq, inv_smul_smul]

/-- The 16 geometric equivalence-class representatives of `S_4^*` under `DihedralGroup 4`. -/
def len4OrbitReps : Finset MarkedPattern :=
  { pmp1234At1, pmp1234At2, pmp1243At1, pmp1243At2,
    pmp1243At3, pmp1432At1, pmp1432At2, pmp1432At3,
    pmp2143At1, pmp1342At1, pmp1342At2, pmp1342At3,
    pmp1342At4, pmp2413At1, pmp1324At1, pmp1324At2 }

theorem len4OrbitReps_def :
    len4OrbitReps =
      { pmp1234At1, pmp1234At2, pmp1243At1, pmp1243At2,
        pmp1243At3, pmp1432At1, pmp1432At2, pmp1432At3,
        pmp2143At1, pmp1342At1, pmp1342At2, pmp1342At3,
        pmp1342At4, pmp2413At1, pmp1324At1, pmp1324At2 } := rfl

private def len4OrbitRepList : List MarkedPattern :=
  [ pmp1234At1, pmp1234At2, pmp1243At1, pmp1243At2,
    pmp1243At3, pmp1432At1, pmp1432At2, pmp1432At3,
    pmp2143At1, pmp1342At1, pmp1342At2, pmp1342At3,
    pmp1342At4, pmp2413At1, pmp1324At1, pmp1324At2 ]

private lemma toFinset_len4OrbitRepList : len4OrbitRepList.toFinset = len4OrbitReps := by
  ext x
  simp [len4OrbitRepList, len4OrbitReps_def]

private def pmpReverseCode (c : ℕ × List ℕ) : ℕ × List ℕ :=
  (c.2.length - 1 - c.1, c.2.reverse)

private def pmpComplementCode (c : ℕ × List ℕ) : ℕ × List ℕ :=
  (c.1, c.2.map fun x ↦ c.2.length - 1 - x)

private def pmpInvCode (c : ℕ × List ℕ) : ℕ × List ℕ :=
  (c.2[c.1]?.getD 0, (List.range c.2.length).map fun y ↦ c.2.idxOf y)

private def pmpRotate90Code (c : ℕ × List ℕ) : ℕ × List ℕ :=
  pmpInvCode (pmpReverseCode c)

private lemma pmpCode_reverse (τ : MarkedPattern) :
    pmpCode τ.reverse = pmpReverseCode (pmpCode τ) := by
  refine Prod.ext ?_ ?_
  · simp only [pmpCode, pmpReverseCode, mark_reverse, Fin.val_rev, List.length_map,
      List.length_finRange]
    omega
  · simp only [pmpCode, pmpReverseCode, pattern_reverse, PatternPerm.size_reverse,
      List.length_map, List.length_finRange, ← List.map_reverse]
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_finRange, List.length_finRange]
    have hi' : i < τ.pattern.size := by simpa only [List.length_map, List.length_finRange] using hi
    have hidx : (⟨τ.pattern.size - 1 - i, by omega⟩ : Fin τ.pattern.size) =
        (⟨i, hi'⟩ : Fin τ.pattern.size).rev := by
      ext; simp [Fin.val_rev]; omega
    have hperm := congrArg Fin.val (PatternPerm.perm_reverse_apply τ.pattern ⟨i, hi'⟩)
    rw [← hidx] at hperm
    refine Eq.trans ?_ (hperm.trans ?_)
    · exact congrArg (fun k : Fin τ.pattern.reverse.size ↦ (τ.pattern.reverse.perm k).val)
        (Fin.ext rfl)
    · exact congrArg (fun k : Fin τ.pattern.size ↦ (τ.pattern.perm k).val) (Fin.ext rfl)

private lemma pmpCode_complement (τ : MarkedPattern) :
    pmpCode τ.complement = pmpComplementCode (pmpCode τ) := by
  refine Prod.ext rfl ?_
  simp only [pmpCode, pmpComplementCode, pattern_complement, PatternPerm.size_complement,
    List.length_map, List.length_finRange, List.map_map]
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply]
  have hi' : i < τ.pattern.size := by simpa only [List.length_map, List.length_finRange] using hi
  have hperm := congrArg Fin.val (PatternPerm.perm_complement_apply τ.pattern ⟨i, hi'⟩)
  rw [Fin.val_rev] at hperm
  have h2 : τ.pattern.size - (↑(τ.pattern.perm ⟨i, hi'⟩) + 1) =
      τ.pattern.size - 1 - ↑(τ.pattern.perm ⟨i, hi'⟩) := by omega
  refine Eq.trans ?_ ((hperm.trans h2).trans ?_)
  · exact congrArg (fun k : Fin τ.pattern.complement.size ↦ (τ.pattern.complement.perm k).val)
      (Fin.ext rfl)
  · exact congrArg (fun k : Fin τ.pattern.size ↦ τ.pattern.size - 1 - (τ.pattern.perm k).val)
      (Fin.ext rfl)

private lemma pmpCode_revComplement (τ : MarkedPattern) :
    pmpCode τ.revComplement = pmpComplementCode (pmpReverseCode (pmpCode τ)) := by
  rw [revComplement_def, pmpCode_complement, pmpCode_reverse]

private lemma pmpCode_inv (τ : MarkedPattern) : pmpCode τ.inv = pmpInvCode (pmpCode τ) := by
  refine Prod.ext ?_ ?_
  · simp only [pmpCode, pmpInvCode, mark_inv]
    have hlt : τ.mark.val < ((List.finRange τ.pattern.size).map
        fun i ↦ (τ.pattern.perm i).val).length := by
      simp
    rw [List.getElem?_eq_getElem hlt]
    simp only [Option.getD_some, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
  · simp only [pmpCode, pmpInvCode, pattern_inv, PatternPerm.size_inv,
      List.length_map, List.length_finRange]
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
    have hi' : i < τ.pattern.size := by simpa only [List.length_map, List.length_finRange] using hi
    have hmem : i ∈ (List.finRange τ.pattern.size).map (fun j ↦ (τ.pattern.perm j).val) := by
      rw [List.mem_map]
      exact ⟨τ.pattern.perm.symm ⟨i, hi'⟩, List.mem_finRange _, by simp⟩
    have hidx := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk] at hidx
    have hperm : τ.pattern.perm ⟨((List.finRange τ.pattern.size).map
        (fun j ↦ (τ.pattern.perm j).val)).idxOf i,
        by simpa using List.idxOf_lt_length_iff.mpr hmem⟩ = ⟨i, hi'⟩ :=
      Fin.ext hidx
    have hsymm : τ.pattern.perm.symm ⟨i, hi'⟩ =
        ⟨((List.finRange τ.pattern.size).map
          (fun j ↦ (τ.pattern.perm j).val)).idxOf i,
          by simpa using List.idxOf_lt_length_iff.mpr hmem⟩ :=
      (Equiv.symm_apply_eq τ.pattern.perm).mpr hperm.symm
    exact congrArg Fin.val hsymm

private lemma pmpCode_rotate90 (τ : MarkedPattern) :
    pmpCode τ.rotate90 = pmpRotate90Code (pmpCode τ) := by
  rw [rotate90_def, pmpRotate90Code, pmpCode_inv, pmpCode_reverse]

private def d4OrbitCodeList (c : ℕ × List ℕ) : List (ℕ × List ℕ) :=
  let r1 := pmpRotate90Code c
  let r2 := pmpComplementCode (pmpReverseCode c)
  let r3 := pmpRotate90Code r2
  let s0 := pmpInvCode c
  let s1 := pmpComplementCode c
  let s2 := pmpRotate90Code (pmpRotate90Code s0)
  let s3 := pmpReverseCode c
  [c, r1, r2, r3, s0, s1, s2, s3]

private lemma map_pmpCode_d4OrbitList (τ : MarkedPattern) :
    (d4OrbitList τ).map pmpCode = d4OrbitCodeList (pmpCode τ) := by
  have hrot3 : pmpCode τ.rotate90.rotate90.rotate90 =
      pmpRotate90Code (pmpComplementCode (pmpReverseCode (pmpCode τ))) := by
    calc pmpCode τ.rotate90.rotate90.rotate90
        = pmpRotate90Code (pmpCode τ.rotate90.rotate90) := pmpCode_rotate90 _
      _ = pmpRotate90Code (pmpCode τ.revComplement) := by rw [rotate90_rotate90]
      _ = pmpRotate90Code (pmpComplementCode (pmpReverseCode (pmpCode τ))) := by
        rw [pmpCode_revComplement]
  simp only [d4OrbitList, List.map_cons, List.map_nil, d4OrbitCodeList,
    pmpCode_rotate90, pmpCode_revComplement, pmpCode_inv, pmpCode_complement, pmpCode_reverse,
    hrot3]

private def len4RepCodeList : List (ℕ × List ℕ) :=
  [ (0, [0, 1, 2, 3]), (1, [0, 1, 2, 3]), (0, [0, 1, 3, 2]), (1, [0, 1, 3, 2]),
    (2, [0, 1, 3, 2]), (0, [0, 3, 2, 1]), (1, [0, 3, 2, 1]), (2, [0, 3, 2, 1]),
    (0, [1, 0, 3, 2]), (0, [0, 2, 3, 1]), (1, [0, 2, 3, 1]), (2, [0, 2, 3, 1]),
    (3, [0, 2, 3, 1]), (0, [1, 3, 0, 2]), (0, [0, 2, 1, 3]), (1, [0, 2, 1, 3]) ]

private lemma map_pmpCode_len4OrbitRepList :
    len4OrbitRepList.map pmpCode = len4RepCodeList := by
  simp only [len4OrbitRepList, len4RepCodeList, List.map_cons, List.map_nil]
  rfl

private lemma nodup_len4RepCodeList : len4RepCodeList.Nodup := by decide

private lemma nodup_len4OrbitRepList : len4OrbitRepList.Nodup :=
  List.Nodup.of_map pmpCode (map_pmpCode_len4OrbitRepList ▸ nodup_len4RepCodeList)

/-- There are exactly `16` representatives in `len4OrbitReps`. -/
@[simp, grind =] theorem card_len4OrbitReps : len4OrbitReps.card = 16 := by
  rw [← toFinset_len4OrbitRepList, List.toFinset_card_of_nodup nodup_len4OrbitRepList]
  rfl

/-- There are `4! * 4 = 96` positional marked patterns of length `4`. -/
theorem card_ofSize_four : (ofSize 4).card = 96 := by
  rw [card_ofSize (by decide)]; decide

/-- Every representative in `len4OrbitReps` belongs to `ofSize 4`. -/
theorem len4OrbitReps_subset_ofSize_four : len4OrbitReps ⊆ ofSize 4 := by
  intro τ hτ
  rw [← toFinset_len4OrbitRepList, List.mem_toFinset] at hτ
  rw [mem_ofSize, size_def]
  have hcode : (pmpCode τ).2.length = 4 := by
    have hmem : pmpCode τ ∈ len4RepCodeList :=
      map_pmpCode_len4OrbitRepList ▸ List.mem_map_of_mem hτ
    have hall : len4RepCodeList.all (fun c ↦ decide (c.2.length = 4)) = true := by decide
    exact decide_eq_true_iff.mp (List.all_eq_true.mp hall _ hmem)
  simpa [pmpCode] using hcode

private lemma disjoint_orbit_codes_check :
    len4RepCodeList.all (fun c₁ ↦ len4RepCodeList.all
      (fun c₂ ↦ decide (c₁ = c₂) || !((d4OrbitCodeList c₁).contains c₂))) := by
  decide

/-- The finite `DihedralGroup 4` orbits of the 16 representatives in `len4OrbitReps` are pairwise
disjoint. -/
theorem pairwiseDisjoint_d4OrbitFinset_len4OrbitReps :
    (len4OrbitReps : Set MarkedPattern).PairwiseDisjoint d4OrbitFinset := by
  intro r₁ hr₁ r₂ hr₂ hne
  apply disjoint_d4OrbitFinset_of_notMem
  rw [Finset.mem_coe, ← toFinset_len4OrbitRepList, List.mem_toFinset] at hr₁ hr₂
  rw [← toFinset_d4OrbitList, List.mem_toFinset]
  intro hmem
  have hr1c : pmpCode r₁ ∈ len4RepCodeList :=
    map_pmpCode_len4OrbitRepList ▸ List.mem_map_of_mem hr₁
  have hr2c : pmpCode r₂ ∈ len4RepCodeList :=
    map_pmpCode_len4OrbitRepList ▸ List.mem_map_of_mem hr₂
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp disjoint_orbit_codes_check _ hr1c) _ hr2c
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at h2
  rcases h2 with heq | hnot
  · exact hne (pmpCode_injective heq)
  · exact hnot (map_pmpCode_d4OrbitList r₁ ▸ List.mem_map_of_mem hmem)

/-- The `DihedralGroup 4` orbits of the 16 representatives in `len4OrbitReps` are pairwise
disjoint. -/
theorem pairwiseDisjoint_orbit_len4OrbitReps :
    (len4OrbitReps : Set MarkedPattern).PairwiseDisjoint (MulAction.orbit (DihedralGroup 4)) := by
  intro r₁ hr₁ r₂ hr₂ hne
  change Disjoint (MulAction.orbit (DihedralGroup 4) r₁) (MulAction.orbit (DihedralGroup 4) r₂)
  rw [← coe_d4OrbitFinset, ← coe_d4OrbitFinset, Finset.disjoint_coe]
  exact pairwiseDisjoint_d4OrbitFinset_len4OrbitReps hr₁ hr₂ hne

private lemma card_d4OrbitFinset_eq_dedup (τ : MarkedPattern) :
    (d4OrbitFinset τ).card = (d4OrbitCodeList (pmpCode τ)).dedup.length := by
  rw [← toFinset_d4OrbitList, ← Finset.card_image_of_injective _ pmpCode_injective]
  have heq : (d4OrbitList τ).toFinset.image pmpCode =
      ((d4OrbitList τ).map pmpCode).dedup.toFinset := by
    ext c
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_dedup, List.mem_map]
  rw [heq, List.toFinset_card_of_nodup (List.nodup_dedup _), map_pmpCode_d4OrbitList]

private lemma sum_orbit_cards_len4RepCodeList :
    (len4RepCodeList.map (fun c ↦ (d4OrbitCodeList c).dedup.length)).sum = 96 := by
  decide

private lemma sum_eq_of_forall_eq {α : Type*} :
    ∀ (l : List α) (f g : α → ℕ), (∀ x ∈ l, f x = g x) → (l.map f).sum = (l.map g).sum
  | [], _, _, _ => rfl
  | x :: xs, f, g, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [h x List.mem_cons_self,
      sum_eq_of_forall_eq xs f g fun y hy ↦ h y (List.mem_cons_of_mem x hy)]

/-- The disjoint union of the `DihedralGroup 4` orbits of `len4OrbitReps` is all of `ofSize 4`. -/
theorem biUnion_d4OrbitFinset_len4OrbitReps :
    len4OrbitReps.biUnion d4OrbitFinset = ofSize 4 := by
  refine Finset.eq_of_subset_of_card_le
    (Finset.biUnion_subset.mpr fun r hr ↦
      d4OrbitFinset_subset_ofSize (len4OrbitReps_subset_ofSize_four hr)) ?_
  rw [card_ofSize_four, Finset.card_biUnion pairwiseDisjoint_d4OrbitFinset_len4OrbitReps,
    ← toFinset_len4OrbitRepList, List.sum_toFinset _ nodup_len4OrbitRepList]
  have hsum : (len4OrbitRepList.map (fun r ↦ (d4OrbitFinset r).card)).sum = 96 := by
    rw [sum_eq_of_forall_eq len4OrbitRepList (fun r ↦ (d4OrbitFinset r).card)
      (fun r ↦ (d4OrbitCodeList (pmpCode r)).dedup.length)
      fun r _ ↦ card_d4OrbitFinset_eq_dedup r]
    have hcomp : ∀ xs : List MarkedPattern,
        (xs.map (fun r ↦ (d4OrbitCodeList (pmpCode r)).dedup.length)) =
          (xs.map pmpCode).map (fun c ↦ (d4OrbitCodeList c).dedup.length) := fun xs ↦ by
      induction xs with
      | nil => rfl
      | cons y ys ih => simp only [List.map_cons, ih]
    rw [hcomp len4OrbitRepList, map_pmpCode_len4OrbitRepList]
    exact sum_orbit_cards_len4RepCodeList
  exact hsum.ge

/-- Every positional marked pattern of length `4` belongs to the `DihedralGroup 4` orbit of a
unique representative in `len4OrbitReps`. -/
theorem existsUnique_len4OrbitReps_mem_orbit {τ : MarkedPattern} (hτ : τ ∈ ofSize 4) :
    ∃! r, r ∈ len4OrbitReps ∧ τ ∈ MulAction.orbit (DihedralGroup 4) r := by
  rw [← biUnion_d4OrbitFinset_len4OrbitReps, Finset.mem_biUnion] at hτ
  rcases hτ with ⟨r, hr, hmem⟩
  refine ⟨r, ⟨hr, mem_d4OrbitFinset_iff.mp hmem⟩, fun r' ⟨hr', hmem'⟩ ↦ ?_⟩
  by_contra hne
  have hdisj := pairwiseDisjoint_d4OrbitFinset_len4OrbitReps hr' hr hne
  exact Finset.disjoint_left.mp hdisj (mem_d4OrbitFinset_iff.mpr hmem') hmem

/-- There are exactly `16` distinct `DihedralGroup 4` orbits in `S_4^*`. -/
theorem card_image_d4OrbitFinset_len4OrbitReps :
    (len4OrbitReps.image d4OrbitFinset).card = 16 := by
  rw [Finset.card_image_of_injOn, card_len4OrbitReps]
  intro r₁ hr₁ r₂ hr₂ heq
  by_contra hne
  have hdisj := pairwiseDisjoint_d4OrbitFinset_len4OrbitReps hr₁ hr₂ hne
  have hself : r₁ ∈ d4OrbitFinset r₁ := mem_d4OrbitFinset_iff.mpr (MulAction.mem_orbit_self r₁)
  exact Finset.disjoint_left.mp hdisj hself (heq ▸ hself)

/-- Every positional marked pattern in `ofSize 4` is `pmp`-Wilf equivalent to a
representative in `len4OrbitReps` lying in its `DihedralGroup 4` orbit. -/
theorem exists_len4OrbitReps_isPmpWilfEquivalent {τ : MarkedPattern} (hτ : τ ∈ ofSize 4) :
    ∃ r ∈ len4OrbitReps, τ.IsPmpWilfEquivalent r := by
  obtain ⟨r, ⟨hr, horb⟩, _⟩ := existsUnique_len4OrbitReps_mem_orbit hτ
  exact ⟨r, hr, (isPmpWilfEquivalent_of_mem_orbit horb).symm⟩

end OrbitsSizeFour

end MarkedPattern

/-! ### 2. Conjectural Equivalence Predicates and Section 5 Typo Disproof -/

section FourIndexHelpers

private def pos4Idx {α : Type*} (i j k l : α) : Fin 4 → α
  | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k | ⟨3, _⟩ => l

private lemma hasPmpMatch_quad_char {n : ℕ} {σ : Perm (Fin n)} {τ : MarkedPattern}
    (hsz : τ.size = 4) (m a b c d : Fin 4) (hm : τ.mark.val = m.val)
    (ha : (τ.pattern.perm (a.cast hsz.symm)).val = 0)
    (hb : (τ.pattern.perm (b.cast hsz.symm)).val = 1)
    (hc : (τ.pattern.perm (c.cast hsz.symm)).val = 2)
    (hd : (τ.pattern.perm (d.cast hsz.symm)).val = 3) (ℓ : Fin n) :
    HasPmpMatch σ τ ℓ ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ pos4Idx i j k l m = ℓ ∧
        σ (pos4Idx i j k l a) < σ (pos4Idx i j k l b) ∧
        σ (pos4Idx i j k l b) < σ (pos4Idx i j k l c) ∧
        σ (pos4Idx i j k l c) < σ (pos4Idx i j k l d) := by
  cases τ with | mk pat mk => cases pat with | mk sz hszp p =>
    dsimp only [MarkedPattern.size_mk] at hsz; subst hsz
    have hm' : mk = m := Fin.ext hm
    have ha' : p a = 0 := Fin.ext ha; have hb' : p b = 1 := Fin.ext hb
    have hc' : p c = 2 := Fin.ext hc; have hd' : p d = 3 := Fin.ext hd
    have h0 : p.symm 0 = a := (Equiv.symm_apply_eq p).mpr ha'.symm
    have h1 : p.symm 1 = b := (Equiv.symm_apply_eq p).mpr hb'.symm
    have h2 : p.symm 2 = c := (Equiv.symm_apply_eq p).mpr hc'.symm
    have h3 : p.symm 3 = d := (Equiv.symm_apply_eq p).mpr hd'.symm
    rw [hasPmpMatch_iff]
    constructor
    · rintro ⟨e, he, hiso⟩
      let e' : Fin 4 ↪o Fin n := e; have he' : e' m = ℓ := hm' ▸ he
      have hpos : ∀ t : Fin 4, pos4Idx (e' 0) (e' 1) (e' 2) (e' 3) t = e' t := fun t ↦ by
        fin_cases t <;> rfl
      refine ⟨e' 0, e' 1, e' 2, e' 3, e'.strictMono (by decide : (0 : Fin 4) < 1),
        e'.strictMono (by decide : (1 : Fin 4) < 2),
        e'.strictMono (by decide : (2 : Fin 4) < 3), by rw [hpos, he'], ?_, ?_, ?_⟩
      · rw [hpos, hpos]; exact (hiso a b).mpr (by change p a < p b; rw [ha', hb']; decide)
      · rw [hpos, hpos]; exact (hiso b c).mpr (by change p b < p c; rw [hb', hc']; decide)
      · rw [hpos, hpos]; exact (hiso c d).mpr (by change p c < p d; rw [hc', hd']; decide)
    · rintro ⟨i, j, k, l, hij, hjk, hkl, hℓ, hab, hbc, hcd⟩
      have hsm_pos : StrictMono (pos4Idx i j k l) := by
        rw [Fin.strictMono_iff_lt_succ]; intro t; fin_cases t <;> assumption
      have hsm_val : StrictMono (fun x : Fin 4 ↦ σ (pos4Idx i j k l (p.symm x))) := by
        rw [Fin.strictMono_iff_lt_succ]; intro t; fin_cases t
        · simpa [h0, h1] using hab
        · simpa [h1, h2] using hbc
        · simpa [h2, h3] using hcd
      let emb : Fin 4 ↪o Fin n := OrderEmbedding.ofStrictMono (pos4Idx i j k l) hsm_pos
      refine ⟨emb, ?_, fun u v ↦ ?_⟩
      · change pos4Idx i j k l mk = ℓ; rw [hm', hℓ]
      · have hlt : σ (pos4Idx i j k l (p.symm (p u))) < σ (pos4Idx i j k l (p.symm (p v))) ↔
            p u < p v := hsm_val.lt_iff_lt
        have hu : p.symm (p u) = u := Equiv.symm_apply_apply p u
        have hv : p.symm (p v) = v := Equiv.symm_apply_apply p v
        rw [hu, hv] at hlt
        exact hlt

/-- `σ` has a `134\underline{2}`-match at `ℓ` iff there exist `i < j < k < ℓ` with
`σ i < σ ℓ < σ j < σ k`. -/
theorem hasPmpMatch_pmp1342At4_iff {n : ℕ} (σ : Perm (Fin n)) (ℓ : Fin n) :
    HasPmpMatch σ MarkedPattern.pmp1342At4 ℓ ↔
      ∃ i j k : Fin n, i < j ∧ j < k ∧ k < ℓ ∧ σ i < σ ℓ ∧ σ ℓ < σ j ∧ σ j < σ k := by
  rw [hasPmpMatch_quad_char MarkedPattern.size_pmp1342At4 3 0 3 1 2 rfl
    (MarkedPattern.val_perm_perm1342 0) (MarkedPattern.val_perm_perm1342 3)
    (MarkedPattern.val_perm_perm1342 1) (MarkedPattern.val_perm_perm1342 2)]
  exact ⟨fun ⟨i, j, k, _, h1, h2, h3, rfl, h4, h5, h6⟩ ↦ ⟨i, j, k, h1, h2, h3, h4, h5, h6⟩,
    fun ⟨i, j, k, h1, h2, h3, h4, h5, h6⟩ ↦ ⟨i, j, k, ℓ, h1, h2, h3, rfl, h4, h5, h6⟩⟩

/-- `σ` has a `\underline{2}413`-match at `ℓ` iff there exist `ℓ < j < k < l` with
`σ k < σ ℓ < σ l < σ j`. -/
theorem hasPmpMatch_pmp2413At1_iff {n : ℕ} (σ : Perm (Fin n)) (ℓ : Fin n) :
    HasPmpMatch σ MarkedPattern.pmp2413At1 ℓ ↔
      ∃ j k l : Fin n, ℓ < j ∧ j < k ∧ k < l ∧ σ k < σ ℓ ∧ σ ℓ < σ l ∧ σ l < σ j := by
  rw [hasPmpMatch_quad_char MarkedPattern.size_pmp2413At1 0 2 0 3 1 rfl
    (PatternPerm.val_perm_perm2413 2) (PatternPerm.val_perm_perm2413 0)
    (PatternPerm.val_perm_perm2413 3) (PatternPerm.val_perm_perm2413 1)]
  exact ⟨fun ⟨_, j, k, l, h1, h2, h3, rfl, h4, h5, h6⟩ ↦ ⟨j, k, l, h1, h2, h3, h4, h5, h6⟩,
    fun ⟨j, k, l, h1, h2, h3, h4, h5, h6⟩ ↦ ⟨ℓ, j, k, l, h1, h2, h3, rfl, h4, h5, h6⟩⟩

end FourIndexHelpers

namespace MarkedPattern

section Disproof1342At4

private lemma card_filter_perm_fin6 (P : Equiv.Perm (Fin 6) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ a : Fin 6,
        (Finset.univ.filter (fun τ : Equiv.Perm (Fin 5) ↦
          P (Equiv.Perm.decomposeFin.symm (a, τ)))).card := by
  simp_rw [Finset.card_filter]
  rw [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]

private def quad1342At4 (a b c d : Fin 6) : Bool := a < d && d < b && b < c

private def fastCount1342At4 (σ : Equiv.Perm (Fin 6)) : ℕ :=
  let v0 := σ 0; let v1 := σ 1; let v2 := σ 2; let v3 := σ 3; let v4 := σ 4; let v5 := σ 5
  (if quad1342At4 v0 v1 v2 v3 then 1 else 0) +
  (if quad1342At4 v0 v1 v2 v4 || quad1342At4 v0 v1 v3 v4 ||
      quad1342At4 v0 v2 v3 v4 || quad1342At4 v1 v2 v3 v4 then 1 else 0) +
  (if quad1342At4 v0 v1 v2 v5 || quad1342At4 v0 v1 v3 v5 ||
      quad1342At4 v0 v1 v4 v5 || quad1342At4 v0 v2 v3 v5 ||
      quad1342At4 v0 v2 v4 v5 || quad1342At4 v0 v3 v4 v5 ||
      quad1342At4 v1 v2 v3 v5 || quad1342At4 v1 v2 v4 v5 ||
      quad1342At4 v1 v3 v4 v5 || quad1342At4 v2 v3 v4 v5 then 1 else 0)

private def quad2413At1 (a b c d : Fin 6) : Bool := c < a && a < d && d < b

private def fastCount2413At1 (σ : Equiv.Perm (Fin 6)) : ℕ :=
  let v0 := σ 0; let v1 := σ 1; let v2 := σ 2; let v3 := σ 3; let v4 := σ 4; let v5 := σ 5
  (if quad2413At1 v0 v1 v2 v3 || quad2413At1 v0 v1 v2 v4 ||
      quad2413At1 v0 v1 v2 v5 || quad2413At1 v0 v1 v3 v4 ||
      quad2413At1 v0 v1 v3 v5 || quad2413At1 v0 v1 v4 v5 ||
      quad2413At1 v0 v2 v3 v4 || quad2413At1 v0 v2 v3 v5 ||
      quad2413At1 v0 v2 v4 v5 || quad2413At1 v0 v3 v4 v5 then 1 else 0) +
  (if quad2413At1 v1 v2 v3 v4 || quad2413At1 v1 v2 v3 v5 ||
      quad2413At1 v1 v2 v4 v5 || quad2413At1 v1 v3 v4 v5 then 1 else 0) +
  (if quad2413At1 v2 v3 v4 v5 then 1 else 0)

private lemma triples_lt_fin6_bool :
    ∀ ℓ i j k : Fin 6,
      decide (i < j ∧ j < k ∧ k < ℓ) =
        decide ((ℓ = 3 ∧ i = 0 ∧ j = 1 ∧ k = 2) ∨
          (ℓ = 4 ∧ ((i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
            (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3))) ∨
          (ℓ = 5 ∧ ((i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
            (i = 0 ∧ j = 1 ∧ k = 4) ∨ (i = 0 ∧ j = 2 ∧ k = 3) ∨
            (i = 0 ∧ j = 2 ∧ k = 4) ∨ (i = 0 ∧ j = 3 ∧ k = 4) ∨
            (i = 1 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 4) ∨
            (i = 1 ∧ j = 3 ∧ k = 4) ∨ (i = 2 ∧ j = 3 ∧ k = 4)))) := by
  decide

private lemma triples_lt_fin6 {ℓ i j k : Fin 6} :
    i < j ∧ j < k ∧ k < ℓ ↔
      (ℓ = 3 ∧ i = 0 ∧ j = 1 ∧ k = 2) ∨
      (ℓ = 4 ∧ ((i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
        (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3))) ∨
      (ℓ = 5 ∧ ((i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
        (i = 0 ∧ j = 1 ∧ k = 4) ∨ (i = 0 ∧ j = 2 ∧ k = 3) ∨
        (i = 0 ∧ j = 2 ∧ k = 4) ∨ (i = 0 ∧ j = 3 ∧ k = 4) ∨
        (i = 1 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 4) ∨
        (i = 1 ∧ j = 3 ∧ k = 4) ∨ (i = 2 ∧ j = 3 ∧ k = 4))) := by
  simpa only [decide_eq_decide] using triples_lt_fin6_bool ℓ i j k

private lemma triples_gt_fin6_bool :
    ∀ ℓ j k l : Fin 6,
      decide (ℓ < j ∧ j < k ∧ k < l) =
        decide ((ℓ = 0 ∧ ((j = 1 ∧ k = 2 ∧ l = 3) ∨ (j = 1 ∧ k = 2 ∧ l = 4) ∨
            (j = 1 ∧ k = 2 ∧ l = 5) ∨ (j = 1 ∧ k = 3 ∧ l = 4) ∨
            (j = 1 ∧ k = 3 ∧ l = 5) ∨ (j = 1 ∧ k = 4 ∧ l = 5) ∨
            (j = 2 ∧ k = 3 ∧ l = 4) ∨ (j = 2 ∧ k = 3 ∧ l = 5) ∨
            (j = 2 ∧ k = 4 ∧ l = 5) ∨ (j = 3 ∧ k = 4 ∧ l = 5))) ∨
          (ℓ = 1 ∧ ((j = 2 ∧ k = 3 ∧ l = 4) ∨ (j = 2 ∧ k = 3 ∧ l = 5) ∨
            (j = 2 ∧ k = 4 ∧ l = 5) ∨ (j = 3 ∧ k = 4 ∧ l = 5))) ∨
          (ℓ = 2 ∧ j = 3 ∧ k = 4 ∧ l = 5)) := by
  decide

private lemma triples_gt_fin6 {ℓ j k l : Fin 6} :
    ℓ < j ∧ j < k ∧ k < l ↔
      (ℓ = 0 ∧ ((j = 1 ∧ k = 2 ∧ l = 3) ∨ (j = 1 ∧ k = 2 ∧ l = 4) ∨
        (j = 1 ∧ k = 2 ∧ l = 5) ∨ (j = 1 ∧ k = 3 ∧ l = 4) ∨
        (j = 1 ∧ k = 3 ∧ l = 5) ∨ (j = 1 ∧ k = 4 ∧ l = 5) ∨
        (j = 2 ∧ k = 3 ∧ l = 4) ∨ (j = 2 ∧ k = 3 ∧ l = 5) ∨
        (j = 2 ∧ k = 4 ∧ l = 5) ∨ (j = 3 ∧ k = 4 ∧ l = 5))) ∨
      (ℓ = 1 ∧ ((j = 2 ∧ k = 3 ∧ l = 4) ∨ (j = 2 ∧ k = 3 ∧ l = 5) ∨
        (j = 2 ∧ k = 4 ∧ l = 5) ∨ (j = 3 ∧ k = 4 ∧ l = 5))) ∨
      (ℓ = 2 ∧ j = 3 ∧ k = 4 ∧ l = 5) := by
  simpa only [decide_eq_decide] using triples_gt_fin6_bool ℓ j k l

private lemma pmpCount_pmp1342At4_eq_fast (σ : Equiv.Perm (Fin 6)) :
    pmpCount σ pmp1342At4 = fastCount1342At4 σ := by
  rw [pmpCount_def, pmpMatchSet_def, Finset.card_filter, Fin.sum_univ_six]
  simp only [hasPmpMatch_pmp1342At4_iff]
  have h0 : ¬ ∃ i j k : Fin 6, i < j ∧ j < k ∧ k < 0 ∧ σ i < σ 0 ∧ σ 0 < σ j ∧ σ j < σ k := by
    rintro ⟨i, j, k, hij, hjk, hk, _⟩
    exact absurd (Fin.lt_trans hij (Fin.lt_trans hjk hk)) (Fin.not_lt_zero _)
  have h1 : ¬ ∃ i j k : Fin 6, i < j ∧ j < k ∧ k < 1 ∧ σ i < σ 1 ∧ σ 1 < σ j ∧ σ j < σ k := by
    rintro ⟨i, j, k, hij, hjk, hk, _⟩
    have hlt : i.val < j.val ∧ j.val < k.val ∧ k.val < 1 := ⟨hij, hjk, hk⟩
    omega
  have h2 : ¬ ∃ i j k : Fin 6, i < j ∧ j < k ∧ k < 2 ∧ σ i < σ 2 ∧ σ 2 < σ j ∧ σ j < σ k := by
    rintro ⟨i, j, k, hij, hjk, hk, _⟩
    have hlt : i.val < j.val ∧ j.val < k.val ∧ k.val < 2 := ⟨hij, hjk, hk⟩
    omega
  have h3 : (∃ i j k : Fin 6, i < j ∧ j < k ∧ k < 3 ∧ σ i < σ 3 ∧ σ 3 < σ j ∧ σ j < σ k) ↔
      quad1342At4 (σ 0) (σ 1) (σ 2) (σ 3) = true := by
    simp only [quad1342At4, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨i, j, k, hij, hjk, hk, h1, h2, h3⟩
      have ht := triples_lt_fin6.mp ⟨hij, hjk, hk⟩
      simp only [Fin.reduceEq, false_and, or_false, true_and] at ht
      rcases ht with ⟨rfl, rfl, rfl⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨ha, hb⟩, hc⟩; exact ⟨0, 1, 2, by decide, by decide, by decide, ha, hb, hc⟩
  have h4 : (∃ i j k : Fin 6, i < j ∧ j < k ∧ k < 4 ∧ σ i < σ 4 ∧ σ 4 < σ j ∧ σ j < σ k) ↔
      (quad1342At4 (σ 0) (σ 1) (σ 2) (σ 4) || quad1342At4 (σ 0) (σ 1) (σ 3) (σ 4) ||
       quad1342At4 (σ 0) (σ 2) (σ 3) (σ 4) || quad1342At4 (σ 1) (σ 2) (σ 3) (σ 4)) = true := by
    simp only [quad1342At4, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨i, j, k, hij, hjk, hk, h1, h2, h3⟩
      have ht := triples_lt_fin6.mp ⟨hij, hjk, hk⟩
      simp only [Fin.reduceEq, false_and, false_or, true_and, or_false] at ht
      rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl (Or.inl (Or.inl ⟨⟨h1, h2⟩, h3⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩))
      · exact Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)
      · exact Or.inr ⟨⟨h1, h2⟩, h3⟩
    · rintro (((⟨⟨ha, hb⟩, hc⟩ | ⟨⟨ha, hb⟩, hc⟩) | ⟨⟨ha, hb⟩, hc⟩) | ⟨⟨ha, hb⟩, hc⟩)
      · exact ⟨0, 1, 2, by decide, by decide, by decide, ha, hb, hc⟩
      · exact ⟨0, 1, 3, by decide, by decide, by decide, ha, hb, hc⟩
      · exact ⟨0, 2, 3, by decide, by decide, by decide, ha, hb, hc⟩
      · exact ⟨1, 2, 3, by decide, by decide, by decide, ha, hb, hc⟩
  have h5 : (∃ i j k : Fin 6, i < j ∧ j < k ∧ k < 5 ∧ σ i < σ 5 ∧ σ 5 < σ j ∧ σ j < σ k) ↔
      (quad1342At4 (σ 0) (σ 1) (σ 2) (σ 5) || quad1342At4 (σ 0) (σ 1) (σ 3) (σ 5) ||
       quad1342At4 (σ 0) (σ 1) (σ 4) (σ 5) || quad1342At4 (σ 0) (σ 2) (σ 3) (σ 5) ||
       quad1342At4 (σ 0) (σ 2) (σ 4) (σ 5) || quad1342At4 (σ 0) (σ 3) (σ 4) (σ 5) ||
       quad1342At4 (σ 1) (σ 2) (σ 3) (σ 5) || quad1342At4 (σ 1) (σ 2) (σ 4) (σ 5) ||
       quad1342At4 (σ 1) (σ 3) (σ 4) (σ 5) || quad1342At4 (σ 2) (σ 3) (σ 4) (σ 5)) = true := by
    simp only [quad1342At4, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨i, j, k, hij, hjk, hk, h1, h2, h3⟩
      have ht := triples_lt_fin6.mp ⟨hij, hjk, hk⟩
      simp only [Fin.reduceEq, false_and, false_or, true_and] at ht
      rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          ⟨⟨h1, h2⟩, h3⟩))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          ⟨⟨h1, h2⟩, h3⟩))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          ⟨⟨h1, h2⟩, h3⟩)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩))
      · exact Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)
      · exact Or.inr ⟨⟨h1, h2⟩, h3⟩
    · rintro (((((((((⟨⟨ha, hb⟩, hc⟩ | ⟨⟨ha, hb⟩, hc⟩) | ⟨⟨ha, hb⟩, hc⟩) | ⟨⟨ha, hb⟩, hc⟩) |
          ⟨⟨ha, hb⟩, hc⟩) | ⟨⟨ha, hb⟩, hc⟩) | ⟨⟨ha, hb⟩, hc⟩) | ⟨⟨ha, hb⟩, hc⟩) |
          ⟨⟨ha, hb⟩, hc⟩) | ⟨⟨ha, hb⟩, hc⟩)
      · exact ⟨0, 1, 2, by decide, by decide, by decide, ha, hb, hc⟩
      · exact ⟨0, 1, 3, by decide, by decide, by decide, ha, hb, hc⟩
      · exact ⟨0, 1, 4, by decide, by decide, by decide, ha, hb, hc⟩
      · exact ⟨0, 2, 3, by decide, by decide, by decide, ha, hb, hc⟩
      · exact ⟨0, 2, 4, by decide, by decide, by decide, ha, hb, hc⟩
      · exact ⟨0, 3, 4, by decide, by decide, by decide, ha, hb, hc⟩
      · exact ⟨1, 2, 3, by decide, by decide, by decide, ha, hb, hc⟩
      · exact ⟨1, 2, 4, by decide, by decide, by decide, ha, hb, hc⟩
      · exact ⟨1, 3, 4, by decide, by decide, by decide, ha, hb, hc⟩
      · exact ⟨2, 3, 4, by decide, by decide, by decide, ha, hb, hc⟩
  simp only [h0, h1, h2, h3, h4, h5, ite_false, zero_add, fastCount1342At4]

private lemma pmpCount_pmp2413At1_eq_fast (σ : Equiv.Perm (Fin 6)) :
    pmpCount σ pmp2413At1 = fastCount2413At1 σ := by
  rw [pmpCount_def, pmpMatchSet_def, Finset.card_filter, Fin.sum_univ_six]
  simp only [hasPmpMatch_pmp2413At1_iff]
  have h3 : ¬ ∃ j k l : Fin 6, 3 < j ∧ j < k ∧ k < l ∧ σ k < σ 3 ∧ σ 3 < σ l ∧ σ l < σ j := by
    rintro ⟨j, k, l, h1, h2, h3, _⟩
    have hlt : 3 < j.val ∧ j.val < k.val ∧ k.val < l.val := ⟨h1, h2, h3⟩
    have hl := l.isLt
    omega
  have h4 : ¬ ∃ j k l : Fin 6, 4 < j ∧ j < k ∧ k < l ∧ σ k < σ 4 ∧ σ 4 < σ l ∧ σ l < σ j := by
    rintro ⟨j, k, l, h1, h2, h3, _⟩
    have hlt : 4 < j.val ∧ j.val < k.val ∧ k.val < l.val := ⟨h1, h2, h3⟩
    have hl := l.isLt
    omega
  have h5 : ¬ ∃ j k l : Fin 6, 5 < j ∧ j < k ∧ k < l ∧ σ k < σ 5 ∧ σ 5 < σ l ∧ σ l < σ j := by
    rintro ⟨j, k, l, h1, h2, h3, _⟩
    have hlt : 5 < j.val ∧ j.val < k.val ∧ k.val < l.val := ⟨h1, h2, h3⟩
    have hl := l.isLt
    omega
  have h2 : (∃ j k l : Fin 6, 2 < j ∧ j < k ∧ k < l ∧ σ k < σ 2 ∧ σ 2 < σ l ∧ σ l < σ j) ↔
      quad2413At1 (σ 2) (σ 3) (σ 4) (σ 5) = true := by
    simp only [quad2413At1, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨j, k, l, hj, hk, hl, h1, h2, h3⟩
      have ht := triples_gt_fin6.mp ⟨hj, hk, hl⟩
      simp only [Fin.reduceEq, false_and, false_or, true_and] at ht
      rcases ht with ⟨rfl, rfl, rfl⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨ha, hb⟩, hc⟩; exact ⟨3, 4, 5, by decide, by decide, by decide, ha, hb, hc⟩
  have h1 : (∃ j k l : Fin 6, 1 < j ∧ j < k ∧ k < l ∧ σ k < σ 1 ∧ σ 1 < σ l ∧ σ l < σ j) ↔
      (quad2413At1 (σ 1) (σ 2) (σ 3) (σ 4) || quad2413At1 (σ 1) (σ 2) (σ 3) (σ 5) ||
       quad2413At1 (σ 1) (σ 2) (σ 4) (σ 5) || quad2413At1 (σ 1) (σ 3) (σ 4) (σ 5)) = true := by
    simp only [quad2413At1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨j, k, l, hj, hk, hl, h1, h2, h3⟩
      have ht := triples_gt_fin6.mp ⟨hj, hk, hl⟩
      simp only [Fin.reduceEq, false_and, false_or, true_and, or_false] at ht
      rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl (Or.inl (Or.inl ⟨⟨h1, h2⟩, h3⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩))
      · exact Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)
      · exact Or.inr ⟨⟨h1, h2⟩, h3⟩
    · rintro (((⟨⟨ha, hb⟩, hc⟩ | ⟨⟨ha, hb⟩, hc⟩) | ⟨⟨ha, hb⟩, hc⟩) | ⟨⟨ha, hb⟩, hc⟩)
      · exact ⟨2, 3, 4, by decide, by decide, by decide, ha, hb, hc⟩
      · exact ⟨2, 3, 5, by decide, by decide, by decide, ha, hb, hc⟩
      · exact ⟨2, 4, 5, by decide, by decide, by decide, ha, hb, hc⟩
      · exact ⟨3, 4, 5, by decide, by decide, by decide, ha, hb, hc⟩
  have h0 : (∃ j k l : Fin 6, 0 < j ∧ j < k ∧ k < l ∧ σ k < σ 0 ∧ σ 0 < σ l ∧ σ l < σ j) ↔
      (quad2413At1 (σ 0) (σ 1) (σ 2) (σ 3) || quad2413At1 (σ 0) (σ 1) (σ 2) (σ 4) ||
       quad2413At1 (σ 0) (σ 1) (σ 2) (σ 5) || quad2413At1 (σ 0) (σ 1) (σ 3) (σ 4) ||
       quad2413At1 (σ 0) (σ 1) (σ 3) (σ 5) || quad2413At1 (σ 0) (σ 1) (σ 4) (σ 5) ||
       quad2413At1 (σ 0) (σ 2) (σ 3) (σ 4) || quad2413At1 (σ 0) (σ 2) (σ 3) (σ 5) ||
       quad2413At1 (σ 0) (σ 2) (σ 4) (σ 5) || quad2413At1 (σ 0) (σ 3) (σ 4) (σ 5)) = true := by
    simp only [quad2413At1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨j, k, l, hj, hk, hl, h1, h2, h3⟩
      have ht := triples_gt_fin6.mp ⟨hj, hk, hl⟩
      simp only [Fin.reduceEq, false_and, true_and, or_false] at ht
      rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          ⟨⟨h1, h2⟩, h3⟩))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          ⟨⟨h1, h2⟩, h3⟩))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          ⟨⟨h1, h2⟩, h3⟩)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩))
      · exact Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)
      · exact Or.inr ⟨⟨h1, h2⟩, h3⟩
    · rintro (((((((((⟨⟨ha, hb⟩, hc⟩ | ⟨⟨ha, hb⟩, hc⟩) | ⟨⟨ha, hb⟩, hc⟩) | ⟨⟨ha, hb⟩, hc⟩) |
          ⟨⟨ha, hb⟩, hc⟩) | ⟨⟨ha, hb⟩, hc⟩) | ⟨⟨ha, hb⟩, hc⟩) | ⟨⟨ha, hb⟩, hc⟩) |
          ⟨⟨ha, hb⟩, hc⟩) | ⟨⟨ha, hb⟩, hc⟩)
      · exact ⟨1, 2, 3, by decide, by decide, by decide, ha, hb, hc⟩
      · exact ⟨1, 2, 4, by decide, by decide, by decide, ha, hb, hc⟩
      · exact ⟨1, 2, 5, by decide, by decide, by decide, ha, hb, hc⟩
      · exact ⟨1, 3, 4, by decide, by decide, by decide, ha, hb, hc⟩
      · exact ⟨1, 3, 5, by decide, by decide, by decide, ha, hb, hc⟩
      · exact ⟨1, 4, 5, by decide, by decide, by decide, ha, hb, hc⟩
      · exact ⟨2, 3, 4, by decide, by decide, by decide, ha, hb, hc⟩
      · exact ⟨2, 3, 5, by decide, by decide, by decide, ha, hb, hc⟩
      · exact ⟨2, 4, 5, by decide, by decide, by decide, ha, hb, hc⟩
      · exact ⟨3, 4, 5, by decide, by decide, by decide, ha, hb, hc⟩
  simp only [h0, h1, h2, h3, h4, h5, ite_false, add_zero, fastCount2413At1]

private lemma card_pmpCount_pmp1342At4_fin6_two :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 6) ↦ pmpCount σ pmp1342At4 = 2)).card = 43 := by
  simp_rw [pmpCount_pmp1342At4_eq_fast]
  rw [card_filter_perm_fin6, Fin.sum_univ_six]
  have h0 : (Finset.univ.filter (fun τ : Equiv.Perm (Fin 5) ↦
      fastCount1342At4 (Equiv.Perm.decomposeFin.symm (0, τ)) = 2)).card = 25 := by decide
  have h1 : (Finset.univ.filter (fun τ : Equiv.Perm (Fin 5) ↦
      fastCount1342At4 (Equiv.Perm.decomposeFin.symm (1, τ)) = 2)).card = 10 := by decide
  have h2 : (Finset.univ.filter (fun τ : Equiv.Perm (Fin 5) ↦
      fastCount1342At4 (Equiv.Perm.decomposeFin.symm (2, τ)) = 2)).card = 2 := by decide
  have h3 : (Finset.univ.filter (fun τ : Equiv.Perm (Fin 5) ↦
      fastCount1342At4 (Equiv.Perm.decomposeFin.symm (3, τ)) = 2)).card = 2 := by decide
  have h4 : (Finset.univ.filter (fun τ : Equiv.Perm (Fin 5) ↦
      fastCount1342At4 (Equiv.Perm.decomposeFin.symm (4, τ)) = 2)).card = 2 := by decide
  have h5 : (Finset.univ.filter (fun τ : Equiv.Perm (Fin 5) ↦
      fastCount1342At4 (Equiv.Perm.decomposeFin.symm (5, τ)) = 2)).card = 2 := by decide
  rw [h0, h1, h2, h3, h4, h5]

private lemma card_pmpCount_pmp2413At1_fin6_two :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 6) ↦ pmpCount σ pmp2413At1 = 2)).card = 44 := by
  simp_rw [pmpCount_pmp2413At1_eq_fast]
  rw [card_filter_perm_fin6, Fin.sum_univ_six]
  have h0 : (Finset.univ.filter (fun τ : Equiv.Perm (Fin 5) ↦
      fastCount2413At1 (Equiv.Perm.decomposeFin.symm (0, τ)) = 2)).card = 2 := by decide
  have h1 : (Finset.univ.filter (fun τ : Equiv.Perm (Fin 5) ↦
      fastCount2413At1 (Equiv.Perm.decomposeFin.symm (1, τ)) = 2)).card = 13 := by decide
  have h2 : (Finset.univ.filter (fun τ : Equiv.Perm (Fin 5) ↦
      fastCount2413At1 (Equiv.Perm.decomposeFin.symm (2, τ)) = 2)).card = 15 := by decide
  have h3 : (Finset.univ.filter (fun τ : Equiv.Perm (Fin 5) ↦
      fastCount2413At1 (Equiv.Perm.decomposeFin.symm (3, τ)) = 2)).card = 10 := by decide
  have h4 : (Finset.univ.filter (fun τ : Equiv.Perm (Fin 5) ↦
      fastCount2413At1 (Equiv.Perm.decomposeFin.symm (4, τ)) = 2)).card = 2 := by decide
  have h5 : (Finset.univ.filter (fun τ : Equiv.Perm (Fin 5) ↦
      fastCount2413At1 (Equiv.Perm.decomposeFin.symm (5, τ)) = 2)).card = 2 := by decide
  rw [h0, h1, h2, h3, h4, h5]

/-- `134\underline{2}` and `\underline{2}413` are not `pmp`-Wilf equivalent: at `n = 6`, the
`pmpCount = 2` fiber has cardinality `43` for `134\underline{2}` and `44` for `\underline{2}413`.
-/
theorem not_isPmpWilfEquivalent_pmp1342At4_pmp2413At1 :
    ¬ pmp1342At4.IsPmpWilfEquivalent pmp2413At1 := by
  intro h
  have hfib := (isPmpWilfEquivalent_iff_card_filter pmp1342At4 pmp2413At1).mp h 6 2
  rw [card_pmpCount_pmp1342At4_fin6_two, card_pmpCount_pmp2413At1_fin6_two] at hfib
  omega

end Disproof1342At4

end MarkedPattern

end Papers.arxiv_2102_03867
