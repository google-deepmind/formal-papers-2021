module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias Kotsireas, Christoph Koutschan,
   "Legendre pairs of lengths $\ell \equiv 0$ (mod $3$)", arXiv:2101.03116v3,
   https://arxiv.org/abs/2101.03116, DOI: https://doi.org/10.1002/jcd.21806. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Finset.LexRanking
public import PaperLib.Combinatorics.LegendrePair.TwoCirculantHadamard
public import Papers.arxiv_2101_03116.OrbitFiltering
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Dihedral Orbit Symmetry and Kernel-Reducible Pair Certification

Formalizes the dihedral and shift-by-`ℓ/3` orbit symmetries together with the kernel-reducible
Legendre-pair, cubic-PSD, and lexicographic-rank certification engine for `arXiv:2101.03116v3` under
standard Lean axioms.

## Source Correspondence

- Section 4.1 (`main.tex`, lines 487–490 and 547–556): cyclic shift and dihedral symmetry
  `ρ(σ(A))` via negation `x ↦ -x` on `ZMod ℓ` (`shift_seqOfZModSupport`,
  `reverse_shift_one_seqOfZModSupport`, `image_neg_orbitUnion`), and shift-by-`ℓ/3` orbit
  invariance when `h ≡ 1 (mod 3)` (`image_add_div_three_orbitUnion`).
- Section 4 (`main.tex`, lines 457–740): kernel-reducible Legendre-pair and `Finset.lexRank`
  certification (`fastThreeOrbitReps`, `fastLexChosenReps`, `fastOrbitSeqList`,
  `fastIsLegendrePairBool`, `fastCubicPsdSeqList`, `certify_reps_legendrePair`,
  `certify_lex_legendrePair`).
-/

public section

namespace Papers.arxiv_2101_03116

open PeriodicSeq PaperLib

/-! ### Dihedral Orbit Symmetry and Shift Invariance -/

private lemma seqOfZModSupport_congr {ℓ : ℕ} {S T : Finset (ZMod ℓ)} (posSign : Bool)
    (i j : Fin ℓ) (h : oneBasedZMod i ∈ S ↔ oneBasedZMod j ∈ T) :
    seqOfZModSupport S posSign i = seqOfZModSupport T posSign j := by
  rw [seqOfZModSupport_def, seqOfZModSupport_def]; dsimp only
  by_cases hi : oneBasedZMod i ∈ S
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hi hc, ite_eq_left_iff.mpr fun hc ↦ absurd (h.mp hi) hc]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hi,
      ite_eq_right_iff.mpr fun hc ↦ absurd (h.mpr hc) hi]

/-- Forward cyclic shift `shift k` translates the `ZMod ℓ` support of `seqOfZModSupport` by
`+ k`. -/
theorem shift_seqOfZModSupport {ℓ : ℕ} [NeZero ℓ] (k : ℕ) (S : Finset (ZMod ℓ)) (posSign : Bool) :
    shift k (seqOfZModSupport S posSign) =
      seqOfZModSupport (S.image (· + (k : ZMod ℓ))) posSign := by
  funext i; rw [shift_apply]; apply seqOfZModSupport_congr
  have hk_le : k % ℓ ≤ i.val + ℓ := by
    have := Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne ℓ)); omega
  have hidx : oneBasedZMod (⟨(i.val + ℓ - k % ℓ) % ℓ,
      Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin ℓ) = oneBasedZMod i - (k : ZMod ℓ) := by
    simp only [oneBasedZMod_def, ZMod.natCast_mod, Nat.cast_sub hk_le, Nat.cast_add,
      ZMod.natCast_self, add_zero]; ring
  rw [hidx, Finset.mem_image]
  exact ⟨fun h ↦ ⟨oneBasedZMod i - (k : ZMod ℓ), h, sub_add_cancel _ _⟩,
    fun ⟨y, hy, hy_eq⟩ ↦ by rwa [← hy_eq, add_sub_cancel_right]⟩

/-- Dihedral symmetry `reverse (shift 1 ·)` negates the `ZMod ℓ` support `S ↦ -S`. -/
theorem reverse_shift_one_seqOfZModSupport {ℓ : ℕ} [NeZero ℓ] (S : Finset (ZMod ℓ))
    (posSign : Bool) :
    reverse (shift 1 (seqOfZModSupport S posSign)) = seqOfZModSupport (S.image (- ·)) posSign := by
  funext i; rw [reverse_apply, shift_seqOfZModSupport]; apply seqOfZModSupport_congr
  have hi_le : i.val + 1 ≤ ℓ := i.isLt
  have hrev : oneBasedZMod (Fin.rev i) = -oneBasedZMod i + 1 := by
    simp only [oneBasedZMod_def, Fin.val_rev, Nat.cast_sub hi_le, ZMod.natCast_self,
      Nat.cast_add, Nat.cast_one]; ring
  rw [hrev, Finset.mem_image, Finset.mem_image, Nat.cast_one]
  exact ⟨fun ⟨y, hy, hy_eq⟩ ↦ ⟨y, hy, by linear_combination -hy_eq⟩,
    fun ⟨y, hy, hy_eq⟩ ↦ ⟨y, hy, by linear_combination -hy_eq⟩⟩

/-- Negating an `H`-orbit union commutes with `orbitUnion H`. -/
theorem image_neg_orbitUnion {ℓ : ℕ} (H : Subgroup (ZMod ℓ)ˣ) (reps : Finset (ZMod ℓ)) :
    (orbitUnion H reps).image (- ·) = orbitUnion H (reps.image (- ·)) := by
  ext x; simp only [Finset.mem_image, mem_orbitUnion_iff]
  exact ⟨fun ⟨y, ⟨r, hr, h, hh, hry⟩, hyx⟩ ↦ ⟨-r, ⟨r, hr, rfl⟩, h, hh, by rw [mul_neg, hry, hyx]⟩,
    fun ⟨r', ⟨r, hr, hr'⟩, h, hh, hrx⟩ ↦
      ⟨(h : ZMod ℓ) * r, ⟨r, hr, h, hh, rfl⟩, by rw [← hrx, ← hr', mul_neg]⟩⟩

/-- When `ℓ = 3 * m` and every `h ∈ H` is `1 (mod 3)`, translating by `m : ZMod ℓ` commutes with
`orbitUnion H`. -/
theorem image_add_div_three_orbitUnion {ℓ m : ℕ} (hℓ : ℓ = 3 * m) (H : Subgroup (ZMod ℓ)ˣ)
    (hmod : ∀ h ∈ H, ((h : (ZMod ℓ)ˣ) : ZMod ℓ).val % 3 = 1) (reps : Finset (ZMod ℓ)) :
    (orbitUnion H reps).image (· + (m : ZMod ℓ)) =
      orbitUnion H (reps.image (· + (m : ZMod ℓ))) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have : NeZero ℓ := ⟨by omega⟩
  have hfix : ∀ h ∈ H, ((h : (ZMod ℓ)ˣ) : ZMod ℓ) * (m : ZMod ℓ) = (m : ZMod ℓ) := fun h hh ↦ by
    set v := ((h : (ZMod ℓ)ˣ) : ZMod ℓ).val; set q := v / 3
    have hv : v = 3 * q + 1 := by have := hmod h hh; omega
    have hvm : v * m = ℓ * q + m := by rw [hv, hℓ]; ring
    calc ((h : (ZMod ℓ)ˣ) : ZMod ℓ) * (m : ZMod ℓ) = (v : ZMod ℓ) * (m : ZMod ℓ) := by
          rw [ZMod.natCast_zmod_val]
      _ = ((v * m : ℕ) : ZMod ℓ) := (Nat.cast_mul v m).symm
      _ = ((ℓ * q + m : ℕ) : ZMod ℓ) := by rw [hvm]
      _ = (m : ZMod ℓ) := by simp [Nat.cast_add, Nat.cast_mul]
  ext x; simp only [Finset.mem_image, mem_orbitUnion_iff]
  refine ⟨fun ⟨y, ⟨r, hr, h, hh, hry⟩, hyx⟩ ↦ ⟨r + (m : ZMod ℓ), ⟨r, hr, rfl⟩, h, hh, ?_⟩,
    fun ⟨r', ⟨r, hr, hr'⟩, h, hh, hrx⟩ ↦ ⟨(h : ZMod ℓ) * r, ⟨r, hr, h, hh, rfl⟩, ?_⟩⟩
  · rw [mul_add, hry, hfix h hh, hyx]
  · rw [← hrx, ← hr', mul_add, hfix h hh]

/-! ### Fast Kernel-Reducible Legendre-Pair and LexRank Certification Engine -/

/-- Minimum-element representatives of all size-`3` nonzero `{1, u₁, u₂}`-orbits in ascending
order. -/
@[expose] def fastThreeOrbitReps (ℓ u₁ u₂ : ℕ) : List ℕ :=
  (fastNonzeroOrbitsOfSize ℓ u₁ u₂ 3).map fun o ↦ o.headD 0

/-- Orbit-representative list obtained by appending the `r`-th lexicographic `k`-subset of
`fastThreeOrbitReps ℓ u₁ u₂` to `fixedReps`. -/
@[expose] def fastLexChosenReps (ℓ u₁ u₂ : ℕ) (fixedReps : List ℕ) (k r : ℕ) : List ℕ :=
  let threeReps := fastThreeOrbitReps ℓ u₁ u₂
  fixedReps ++ (Finset.fastLexUnrankList threeReps.length k r).map fun idx ↦ threeReps.getD idx 0

/-- Fast length-`ℓ` `±1` sequence list generated by `{1, u₁, u₂}`-orbits of `reps`. -/
@[expose] def fastOrbitSeqList (ℓ u₁ u₂ : ℕ) (reps : List ℕ) (posSign : Bool) : List ℤ :=
  let marks := sortDedupNat (simpleFlatMap (fun r ↦ [r % ℓ, (u₁ * r) % ℓ, (u₂ * r) % ℓ]) reps)
  let hitVal : ℤ := if posSign then 1 else -1
  let missVal : ℤ := if posSign then -1 else 1
  simpleMap (fun i ↦ if marks.elem ((i + 1) % ℓ) then hitVal else missVal) (List.range ℓ)

/-- Definitional expansion of `fastOrbitSeqList`. -/
theorem fastOrbitSeqList_def (ℓ u₁ u₂ : ℕ) (reps : List ℕ) (posSign : Bool) :
    fastOrbitSeqList ℓ u₁ u₂ reps posSign =
      let m := sortDedupNat (simpleFlatMap (fun r ↦ [r % ℓ, (u₁ * r) % ℓ, (u₂ * r) % ℓ]) reps)
      simpleMap (fun i ↦ if m.elem ((i + 1) % ℓ) then (if posSign then (1 : ℤ) else -1)
        else (if posSign then (-1 : ℤ) else 1)) (List.range ℓ) := rfl

/-- Tail-recursive accumulator for `fastDotInt`. -/
@[expose] def fastDotIntAux (acc : ℤ) : List ℤ → List ℤ → ℤ
  | x :: xs, y :: ys => fastDotIntAux (acc + x * y) xs ys
  | _, _ => acc

/-- Inner product of two integer lists. -/
@[expose] def fastDotInt (xs ys : List ℤ) : ℤ := fastDotIntAux 0 xs ys

/-- Definitional expansion of `fastDotInt`. -/
theorem fastDotInt_def (xs ys : List ℤ) : fastDotInt xs ys = fastDotIntAux 0 xs ys := rfl

/-- Fast boolean checker certifying whether two integer lists form a Legendre pair. -/
@[expose] def fastIsLegendrePairBool (xs ys : List ℤ) : Bool :=
  (xs.length == ys.length) && (xs.length % 2 == 1) &&
  xs.all (fun x ↦ (x == 1) || (x == -1)) && ys.all (fun y ↦ (y == 1) || (y == -1)) &&
  (List.range ((xs.length - 1) / 2)).all fun k ↦
    let s := k + 1
    fastDotInt xs (xs.drop s ++ xs.take s) + fastDotInt ys (ys.drop s ++ ys.take s) == -2

/-- Definitional expansion of `fastIsLegendrePairBool`. -/
theorem fastIsLegendrePairBool_def (xs ys : List ℤ) :
    fastIsLegendrePairBool xs ys =
      ((xs.length == ys.length) && (xs.length % 2 == 1) &&
        xs.all (fun x ↦ (x == 1) || (x == -1)) && ys.all (fun y ↦ (y == 1) || (y == -1)) &&
        (List.range ((xs.length - 1) / 2)).all fun k ↦
          fastDotInt xs (xs.drop (k + 1) ++ xs.take (k + 1)) +
            fastDotInt ys (ys.drop (k + 1) ++ ys.take (k + 1)) == -2) := rfl

/-- Fast evaluator of `cubicPsdNat (compressOfEq 3 m hℓ a)` directly from `List.ofFn a`. -/
@[expose] def fastCubicPsdSeqList (m : ℕ) (xs : List ℤ) : ℕ :=
  let sumAt (j : ℕ) : ℤ := ((List.range m).map fun i ↦ xs.getD (3 * i + j) 0).sum
  fastCubicPsdInt (sumAt 0) (sumAt 1) (sumAt 2)

/-- Definitional expansion of `fastCubicPsdSeqList`. -/
theorem fastCubicPsdSeqList_def (m : ℕ) (xs : List ℤ) :
    fastCubicPsdSeqList m xs = fastCubicPsdInt
      (((List.range m).map fun i ↦ xs.getD (3 * i + 0) 0).sum)
      (((List.range m).map fun i ↦ xs.getD (3 * i + 1) 0).sum)
      (((List.range m).map fun i ↦ xs.getD (3 * i + 2) 0).sum) := rfl

/-- Bridge theorem identifying `List.ofFn` of an orbit-generated `seqOfZModSupport` sequence with
`fastOrbitSeqList`. -/
theorem ofFn_seqOfZModSupport_orbitUnion_eq {ℓ u₁ u₂ : ℕ}
    (h : checkOrder3Triple ℓ u₁ u₂ = true) (reps : List ℕ) (posSign : Bool) :
    List.ofFn (seqOfZModSupport (orbitUnion (subgroupOfOrder3Triple ℓ u₁ u₂ h)
        (reps.map (fun x : ℕ ↦ (x : ZMod ℓ))).toFinset) posSign) =
      fastOrbitSeqList ℓ u₁ u₂ reps posSign := by
  rcases checkOrder3Triple_eq_true_iff.mp h with ⟨_, _, hu2l, _, _⟩
  have : NeZero ℓ := ⟨by omega⟩
  apply List.ext_getElem
  · simp [fastOrbitSeqList, simpleMap_eq_map]
  · intro i hi₁ _
    have hi : i < ℓ := by simpa using hi₁
    simp only [List.getElem_ofFn, fastOrbitSeqList, simpleMap_eq_map, simpleFlatMap_eq_flatMap,
      List.getElem_map, List.getElem_range, seqOfZModSupport_def, List.elem_eq_mem]
    have hcast_rhs : ((i : ZMod ℓ) + 1).val = (i + 1) % ℓ := by
      rw [show ((i : ZMod ℓ) + 1) = ((i + 1 : ℕ) : ZMod ℓ) by push_cast; rfl, ZMod.val_natCast]
    have hmem_iff : (oneBasedZMod (⟨i, hi⟩ : Fin ℓ) ∈
        orbitUnion (subgroupOfOrder3Triple ℓ u₁ u₂ h)
          (reps.map (fun x : ℕ ↦ (x : ZMod ℓ))).toFinset) ↔
        (i + 1) % ℓ ∈ sortDedupNat (reps.flatMap fun r ↦ [r % ℓ, (u₁ * r) % ℓ, (u₂ * r) % ℓ]) := by
      simp only [mem_orbitUnion_iff, mem_subgroupOfOrder3Triple_iff, List.mem_toFinset,
        List.mem_map, mem_sortDedupNat, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false, oneBasedZMod_def]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨r, hr, rfl⟩, _, rfl | rfl | rfl, hmul⟩
        · exact ⟨r, hr, Or.inl (by simpa [ZMod.val_natCast, hcast_rhs] using
            (congrArg ZMod.val hmul).symm)⟩
        · refine ⟨r, hr, Or.inr (Or.inl ?_)⟩
          have hv := congrArg ZMod.val hmul
          rwa [coe_unitOfOrder3Left, ← Nat.cast_mul, ZMod.val_natCast, hcast_rhs, eq_comm] at hv
        · refine ⟨r, hr, Or.inr (Or.inr ?_)⟩
          have hv := congrArg ZMod.val hmul
          rwa [coe_unitOfOrder3Right, ← Nat.cast_mul, ZMod.val_natCast, hcast_rhs, eq_comm] at hv
      · rintro ⟨r, hr, h1 | h2 | h3⟩
        · exact ⟨(r : ZMod ℓ), ⟨r, hr, rfl⟩, 1, Or.inl rfl, ZMod.val_injective ℓ
            (by simpa [ZMod.val_natCast, hcast_rhs] using h1.symm)⟩
        · refine ⟨(r : ZMod ℓ), ⟨r, hr, rfl⟩, unitOfOrder3Left ℓ u₁ u₂ h, Or.inr (Or.inl rfl),
            ZMod.val_injective ℓ ?_⟩
          rw [coe_unitOfOrder3Left, ← Nat.cast_mul, ZMod.val_natCast, hcast_rhs]; exact h2.symm
        · refine ⟨(r : ZMod ℓ), ⟨r, hr, rfl⟩, unitOfOrder3Right ℓ u₁ u₂ h, Or.inr (Or.inr rfl),
            ZMod.val_injective ℓ ?_⟩
          rw [coe_unitOfOrder3Right, ← Nat.cast_mul, ZMod.val_natCast, hcast_rhs]; exact h3.symm
    by_cases hm : (i + 1) % ℓ ∈
        sortDedupNat (reps.flatMap fun r ↦ [r % ℓ, (u₁ * r) % ℓ, (u₂ * r) % ℓ]) <;>
      simp [hm, hmem_iff.mpr, mt hmem_iff.mp]

private lemma fastDotIntAux_ofFn :
    ∀ {ℓ : ℕ} (acc : ℤ) (f g : Fin ℓ → ℤ),
      fastDotIntAux acc (List.ofFn f) (List.ofFn g) = acc + ∑ i : Fin ℓ, f i * g i
  | 0, acc, _, _ => by simp [fastDotIntAux]
  | _ + 1, acc, f, g => by
    simp only [List.ofFn_succ, fastDotIntAux,
      fastDotIntAux_ofFn _ (fun i ↦ f i.succ) (fun i ↦ g i.succ), Fin.sum_univ_succ]; ring

private lemma fastDotInt_ofFn {ℓ : ℕ} (f g : Fin ℓ → ℤ) :
    fastDotInt (List.ofFn f) (List.ofFn g) = ∑ i : Fin ℓ, f i * g i := by
  simpa [fastDotInt] using fastDotIntAux_ofFn 0 f g

private lemma drop_append_take_ofFn {ℓ : ℕ} (a : Fin ℓ → ℤ) {s : ℕ} (hs : s ≤ ℓ) :
    (List.ofFn a).drop s ++ (List.ofFn a).take s =
      List.ofFn (fun i : Fin ℓ ↦ a (cyclicAdd i s)) := by
  apply List.ext_getElem
  · simp; omega
  · intro i _ hi₂
    have hi : i < ℓ := by simpa using hi₂
    rw [List.getElem_ofFn]
    by_cases hlt : i < ((List.ofFn a).drop s).length
    · rw [List.getElem_append_left hlt, List.getElem_drop, List.getElem_ofFn]
      have hlen : ((List.ofFn a).drop s).length = ℓ - s := by simp
      congr 1; ext; simp only [cyclicAdd_val, Nat.mod_eq_of_lt (by omega : i + s < ℓ)]; omega
    · rw [List.getElem_append_right (Nat.not_lt.mp hlt), List.getElem_take, List.getElem_ofFn]
      have hlen : ((List.ofFn a).drop s).length = ℓ - s := by simp
      congr 1; ext; simp only [cyclicAdd_val]
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega : i + s - ℓ < ℓ)]; omega

/-- Soundness of `fastIsLegendrePairBool`: if `fastIsLegendrePairBool xs ys = true` for
`xs = List.ofFn a` and `ys = List.ofFn b`, then `IsLegendrePair a b` holds. -/
theorem isLegendrePair_of_fastIsLegendrePairBool {ℓ : ℕ} {a b : Fin ℓ → ℤ}
    {xs ys : List ℤ} (ha : List.ofFn a = xs) (hb : List.ofFn b = ys)
    (hcert : fastIsLegendrePairBool xs ys = true) : IsLegendrePair a b := by
  subst ha hb
  simp only [fastIsLegendrePairBool, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.all_eq_true, List.length_ofFn, List.mem_range] at hcert
  rcases hcert with ⟨⟨⟨⟨_, hodd⟩, hsignA⟩, hsignB⟩, hpaf⟩
  refine ⟨Nat.odd_iff.mpr hodd, isSignSeq_iff.mpr fun i ↦ hsignA (a i) (List.mem_ofFn.mpr ⟨i, rfl⟩),
    isSignSeq_iff.mpr fun i ↦ hsignB (b i) (List.mem_ofFn.mpr ⟨i, rfl⟩), fun s hs₁ hs₂ ↦ ?_⟩
  have hle : s ≤ ℓ := by omega
  have hk := hpaf (s - 1) (by omega)
  rwa [show s - 1 + 1 = s by omega, drop_append_take_ofFn a hle, drop_append_take_ofFn b hle,
    fastDotInt_ofFn, fastDotInt_ofFn, ← paf_eq_sum_cyclicAdd, ← paf_eq_sum_cyclicAdd] at hk

private lemma list_range_map_sum_eq_fin_sum :
    ∀ (m : ℕ) (f : ℕ → ℤ), ((List.range m).map f).sum = ∑ i : Fin m, f i.val
  | 0, _ => by simp
  | m + 1, f => by
    rw [List.range_succ, List.map_append, List.sum_append, list_range_map_sum_eq_fin_sum m f,
      Fin.sum_univ_castSucc]; simp

/-- Exact agreement between `cubicPsdNat (compressOfEq 3 m hℓ a)` and `fastCubicPsdSeqList m xs`. -/
theorem cubicPsdNat_compressOfEq_eq_fastCubicPsdSeqList {ℓ m : ℕ} (hℓ : ℓ = 3 * m)
    {a : Fin ℓ → ℤ} {xs : List ℤ} (ha : List.ofFn a = xs) :
    cubicPsdNat (compressOfEq 3 m hℓ a) = fastCubicPsdSeqList m xs := by
  subst ha; rw [fastCubicPsdSeqList, fastCubicPsdInt_eq_cubicPsdNat]
  congr 1; funext j
  have hsum : ∀ (r : ℕ) (hr : r < 3),
      ((List.range m).map fun i ↦ (List.ofFn a).getD (3 * i + r) 0).sum =
        compressOfEq 3 m hℓ a ⟨r, hr⟩ := fun r hr ↦ by
    rw [list_range_map_sum_eq_fin_sum, compressOfEq_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlt : 3 * i.val + r < ℓ := by have := i.isLt; omega
    simp [List.getD_eq_getElem?_getD, hlt]
  fin_cases j <;> exact (hsum _ (by decide)).symm

/-- Fast binomial bound helper converting `decide (r < Nat.fastChoose n k) = true` to
`r < n.choose k`. -/
theorem lt_choose_of_lt_fastChoose {n k r : ℕ}
    (h : decide (r < Nat.fastChoose n k) = true) : r < n.choose k := by
  rw [← Nat.fastChoose_eq_choose]; exact of_decide_eq_true h

/-- Master certification theorem for orbit-representative pairs `(repsA, repsB)`. -/
theorem certify_reps_legendrePair {ℓ u₁ u₂ : ℕ} (h : checkOrder3Triple ℓ u₁ u₂ = true)
    (repsA repsB : List ℕ) (posSign : Bool)
    (hcert : fastIsLegendrePairBool (fastOrbitSeqList ℓ u₁ u₂ repsA posSign)
      (fastOrbitSeqList ℓ u₁ u₂ repsB posSign) = true) :
    let H := subgroupOfOrder3Triple ℓ u₁ u₂ h
    let a := seqOfZModSupport
      (orbitUnion H (repsA.map (fun x : ℕ ↦ (x : ZMod ℓ))).toFinset) posSign
    let b := seqOfZModSupport
      (orbitUnion H (repsB.map (fun x : ℕ ↦ (x : ZMod ℓ))).toFinset) posSign
    IsLegendrePair a b ∧ (∀ t ∈ H, IsSeqMultiplier a t ∧ IsSeqMultiplier b t) ∧
      (twoCirculantHadamard a b).IsHadamard ∧
      ∀ m (hℓ : ℓ = 3 * m),
        cubicPsdNat (compressOfEq 3 m hℓ a) =
          fastCubicPsdSeqList m (fastOrbitSeqList ℓ u₁ u₂ repsA posSign) ∧
        cubicPsdNat (compressOfEq 3 m hℓ b) =
          fastCubicPsdSeqList m (fastOrbitSeqList ℓ u₁ u₂ repsB posSign) := by
  rcases checkOrder3Triple_eq_true_iff.mp h with ⟨_, _, hu2l, _, _⟩
  have : NeZero ℓ := ⟨by omega⟩
  have ha := ofFn_seqOfZModSupport_orbitUnion_eq h repsA posSign
  have hb := ofFn_seqOfZModSupport_orbitUnion_eq h repsB posSign
  have hlp := isLegendrePair_of_fastIsLegendrePairBool ha hb hcert
  refine ⟨hlp, fun t ht ↦ ⟨isSeqMultiplier_seqOfZModSupport_orbitUnion _ _ posSign ht,
      isSeqMultiplier_seqOfZModSupport_orbitUnion _ _ posSign ht⟩,
    hlp.isHadamard_twoCirculantHadamard, fun m hℓ ↦
      ⟨cubicPsdNat_compressOfEq_eq_fastCubicPsdSeqList hℓ ha,
       cubicPsdNat_compressOfEq_eq_fastCubicPsdSeqList hℓ hb⟩⟩

/-- Master certification theorem for lexicographically ranked `k`-subsets `(rA, rB)` of the
size-`3` orbits of `subgroupOfOrder3Triple ℓ u₁ u₂ h`. -/
theorem certify_lex_legendrePair {ℓ u₁ u₂ : ℕ} (h : checkOrder3Triple ℓ u₁ u₂ = true)
    (fixedReps : List ℕ) (k rA rB : ℕ) (posSign : Bool)
    (hrA : rA < (fastThreeOrbitReps ℓ u₁ u₂).length.choose k)
    (hrB : rB < (fastThreeOrbitReps ℓ u₁ u₂).length.choose k)
    (hcert : fastIsLegendrePairBool
      (fastOrbitSeqList ℓ u₁ u₂ (fastLexChosenReps ℓ u₁ u₂ fixedReps k rA) posSign)
      (fastOrbitSeqList ℓ u₁ u₂ (fastLexChosenReps ℓ u₁ u₂ fixedReps k rB) posSign) = true) :
    let H := subgroupOfOrder3Triple ℓ u₁ u₂ h
    let n := (fastThreeOrbitReps ℓ u₁ u₂).length
    let repsA := fastLexChosenReps ℓ u₁ u₂ fixedReps k rA
    let repsB := fastLexChosenReps ℓ u₁ u₂ fixedReps k rB
    let a := seqOfZModSupport
      (orbitUnion H (repsA.map (fun x : ℕ ↦ (x : ZMod ℓ))).toFinset) posSign
    let b := seqOfZModSupport
      (orbitUnion H (repsB.map (fun x : ℕ ↦ (x : ZMod ℓ))).toFinset) posSign
    IsLegendrePair a b ∧ (∀ t ∈ H, IsSeqMultiplier a t ∧ IsSeqMultiplier b t) ∧
      (twoCirculantHadamard a b).IsHadamard ∧
      Finset.lexRank (Finset.fastLexUnrankFinset n k rA) = rA ∧
      Finset.lexRank (Finset.fastLexUnrankFinset n k rB) = rB ∧
      ∀ m (hℓ : ℓ = 3 * m),
        cubicPsdNat (compressOfEq 3 m hℓ a) =
          fastCubicPsdSeqList m (fastOrbitSeqList ℓ u₁ u₂ repsA posSign) ∧
        cubicPsdNat (compressOfEq 3 m hℓ b) =
          fastCubicPsdSeqList m (fastOrbitSeqList ℓ u₁ u₂ repsB posSign) := by
  rcases certify_reps_legendrePair h
    (fastLexChosenReps ℓ u₁ u₂ fixedReps k rA)
    (fastLexChosenReps ℓ u₁ u₂ fixedReps k rB) posSign hcert with ⟨hlp, hmul, hhad, hcub⟩
  exact ⟨hlp, hmul, hhad, Finset.lexRank_fastLexUnrankFinset hrA,
    Finset.lexRank_fastLexUnrankFinset hrB, hcub⟩

end Papers.arxiv_2101_03116

end
