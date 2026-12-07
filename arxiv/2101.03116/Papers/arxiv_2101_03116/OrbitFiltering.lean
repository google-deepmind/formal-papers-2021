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

public import Papers.arxiv_2101_03116.MultiplierOrbits
public import PaperLib.Combinatorics.LegendrePair.FinCompression
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Orbit-Compatible Cubic PSD Filtering and Example 2

Formalizes Algorithm 2 (orbit-compatible cubic power-spectral-density filtering), its
kernel-reducible computational evaluators (`fastNonzeroOrbits`, `fastOrbitCountMod3`,
`fastOrbitCompatibleCubicPsd`), the equivalence and soundness theorems for both `+1`-encoded and
`-1`-encoded unions of nonzero `H`-orbits, and Example 2 (`ℓ = 117`, `H₁ = {1, 16, 22}`) for
`arXiv:2101.03116v3` under standard Lean axioms.

## Source Correspondence

- Algorithm 2 (``, `main.tex`, lines 314–339): determination of cubic PSD values
  `PSD(A, ℓ / 3)` compatible with prescribed orbit-size multiplicities of `H`
  (`orbitSplitTriplesFromCounts`, `orbitCompatibleCubicPsd`), fast kernel-reducible evaluators
  (`fastOrbitList`, `fastNonzeroOrbits`, `fastOrbitCountMod3`, `fastOrbitCompatibleCubicPsd`), and
  soundness (`cubicPsdNat_mem_orbitCompatibleCubicPsd`).
- Example 2 (``, `main.tex`, lines 341–363): verification of the mod-`3`
  orbit counts and `61`-element compatible PSD list for `ℓ = 117` and `H₁ = {1, 16, 22}`,
  excluding `[112, 124]` for both `[(1, 2), (3, 19)]` and `[(1, 1), (3, 19)]`.
-/

public section

namespace Papers.arxiv_2101_03116

open PeriodicSeq

/-! ### Algorithm 2: Orbit-Compatible Cubic PSD Filtering -/

/-- Pure recursive enumeration of accumulated weighted residue counts `(w₁, w₂, w₀)` from an
orbit-count function `counts s j` and size-multiplicity specification `sc`. -/
@[expose] def orbitSplitTriplesFromCounts (counts : ℕ → ℕ → ℕ) :
    List (ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | [] => [(0, 0, 0)]
  | (s, c) :: rest =>
    let n₀ := counts s 0
    let n₁ := counts s 1
    let n₂ := counts s 2
    let pairs := simpleFlatMap (fun k₁ ↦
      simpleFilterMap (fun k₂ ↦
        if Nat.ble (k₁ + k₂) c && Nat.ble (c - k₁ - k₂) n₀ then some (k₁, k₂) else none)
        (List.range (min c n₂ + 1)))
      (List.range (min c n₁ + 1))
    let tail := orbitSplitTriplesFromCounts counts rest
    simpleFlatMap (fun (k₁, k₂) ↦
      simpleMap (fun (w₁, w₂, w₀) ↦ (s * k₁ + w₁, s * k₂ + w₂, s * (c - k₁ - k₂) + w₀)) tail)
      pairs

/-- Finite set of potential `PSD(A, ℓ / 3)` values compatible with choosing `c_i` nonzero
`H`-orbits of size `s_i` for each `(s_i, c_i) ∈ sc`. -/
noncomputable def orbitCompatibleCubicPsd (ℓ : ℕ) (H : Subgroup (ZMod ℓ)ˣ)
    (sc : List (ℕ × ℕ)) : Finset ℕ :=
  ((orbitSplitTriplesFromCounts (orbitCountMod3 ℓ H) sc).map fun (w₁, w₂, w₀) ↦
    let m : ℤ := (ℓ / 3 : ℕ)
    cubicPsdNat ![-m + 2 * (w₁ : ℤ), -m + 2 * (w₂ : ℤ), -m + 2 * (w₀ : ℤ)]).toFinset

/-- Explicit tuple-based membership characterization of `orbitCompatibleCubicPsd ℓ H sc`. -/
theorem mem_orbitCompatibleCubicPsd_iff {ℓ : ℕ} {H : Subgroup (ZMod ℓ)ˣ} {sc : List (ℕ × ℕ)}
    {P : ℕ} :
    P ∈ orbitCompatibleCubicPsd ℓ H sc ↔
      ∃ w ∈ orbitSplitTriplesFromCounts (orbitCountMod3 ℓ H) sc,
        P = cubicPsdNat ![-((ℓ / 3 : ℕ) : ℤ) + 2 * (w.1 : ℤ),
          -((ℓ / 3 : ℕ) : ℤ) + 2 * (w.2.1 : ℤ), -((ℓ / 3 : ℕ) : ℤ) + 2 * (w.2.2 : ℤ)] := by
  simp only [orbitCompatibleCubicPsd, List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨⟨w₁, w₂, w₀⟩, hw, hP⟩ ↦ ⟨(w₁, w₂, w₀), hw, hP.symm⟩,
    fun ⟨⟨w₁, w₂, w₀⟩, hw, hP⟩ ↦ ⟨(w₁, w₂, w₀), hw, hP.symm⟩⟩

/-! ### Fast Kernel-Reducible Orbit and Cubic PSD Evaluators -/

/-- Sorted deduplicated list of `{x mod ℓ, (u₁ * x) mod ℓ, (u₂ * x) mod ℓ}`. -/
@[expose] def fastOrbitList (ℓ u₁ u₂ x : ℕ) : List ℕ :=
  sortDedupNat [x % ℓ, (u₁ * x) % ℓ, (u₂ * x) % ℓ]

/-- Computable list of nonzero `{1, u₁, u₂}`-orbits on `{1, ..., ℓ - 1}`, sorted in ascending
order of their minimum elements, with each orbit sorted in ascending order. -/
@[expose] def fastNonzeroOrbits (ℓ u₁ u₂ : ℕ) : List (List ℕ) :=
  simpleFilterMap (fun x ↦
    if (fastOrbitList ℓ u₁ u₂ x).headD 0 == x then some (fastOrbitList ℓ u₁ u₂ x) else none)
    (simpleMap (· + 1) (List.range (ℓ - 1)))

/-- Computable filter of nonzero `{1, u₁, u₂}`-orbits having size `sz`. -/
@[expose] def fastNonzeroOrbitsOfSize (ℓ u₁ u₂ sz : ℕ) : List (List ℕ) :=
  (fastNonzeroOrbits ℓ u₁ u₂).filter fun o ↦ o.length == sz

/-- Computable count of nonzero `{1, u₁, u₂}`-orbits of size `sz`. -/
@[expose] def fastNonzeroOrbitCount (ℓ u₁ u₂ sz : ℕ) : ℕ :=
  (fastNonzeroOrbitsOfSize ℓ u₁ u₂ sz).length

/-- Computable count of nonzero `{1, u₁, u₂}`-orbits of size `s` with all elements `≡ j (mod 3)`. -/
@[expose] def fastOrbitCountMod3 (ℓ u₁ u₂ s j : ℕ) : ℕ :=
  ((fastNonzeroOrbits ℓ u₁ u₂).filter fun o ↦
    (o.length == s) && o.all (fun x ↦ x % 3 == j)).length

/-- Fast integer evaluator for `a₁² + a₂² + a₃² - a₁ a₂ - a₁ a₃ - a₂ a₃`. -/
@[expose] def fastCubicPsdInt (a₁ a₂ a₃ : ℤ) : ℕ :=
  (a₁ * a₁ + a₂ * a₂ + a₃ * a₃ - a₁ * a₂ - a₁ * a₃ - a₂ * a₃).toNat

/-- `fastCubicPsdInt a₁ a₂ a₃` equals `cubicPsdNat ![a₁, a₂, a₃]`. -/
theorem fastCubicPsdInt_eq_cubicPsdNat (a₁ a₂ a₃ : ℤ) :
    fastCubicPsdInt a₁ a₂ a₃ = cubicPsdNat ![a₁, a₂, a₃] := by
  rw [fastCubicPsdInt, cubicPsdNat_def]; simp [sq]

/-- Fast kernel-reducible implementation returning the sorted deduplicated list of potential
`PSD(A, ℓ / 3)` values compatible with `sc` for `{1, u₁, u₂}`. -/
@[expose] def fastOrbitCompatibleCubicPsd (ℓ u₁ u₂ : ℕ) (sc : List (ℕ × ℕ)) : List ℕ :=
  sortDedupNat (simpleMap
    (fun (w₁, w₂, w₀) ↦
      let m : ℤ := (ℓ / 3 : ℕ)
      fastCubicPsdInt (-m + 2 * (w₁ : ℤ)) (-m + 2 * (w₂ : ℤ)) (-m + 2 * (w₀ : ℤ)))
    (orbitSplitTriplesFromCounts (fastOrbitCountMod3 ℓ u₁ u₂) sc))

/-! ### Equivalence and Soundness of Orbit-Compatible Filtering -/

private lemma eq_of_pairwise_lt_of_forall_mem {l₁ l₂ : List ℕ}
    (hp₁ : l₁.Pairwise (· < ·)) (hp₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ z, z ∈ l₁ ↔ z ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exact absurd ((hmem b).mpr List.mem_cons_self) (by simp)
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) (by simp)
    | cons b bs =>
      rw [List.pairwise_cons] at hp₁ hp₂
      have hab : a = b := by
        rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | habs
        · rfl
        · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hbas
          · rfl
          · exact absurd (lt_trans (hp₂.1 a habs) (hp₁.1 b hbas)) (lt_irrefl _)
      subst hab; congr 1
      refine ih hp₁.2 hp₂.2 fun z ↦ ⟨fun hza ↦ ?_, fun hzb ↦ ?_⟩
      · rcases List.mem_cons.mp ((hmem z).mp (List.mem_cons_of_mem a hza)) with rfl | hz
        · exact absurd (hp₁.1 z hza) (lt_irrefl _)
        · exact hz
      · rcases List.mem_cons.mp ((hmem z).mpr (List.mem_cons_of_mem a hzb)) with rfl | hz
        · exact absurd (hp₂.1 z hzb) (lt_irrefl _)
        · exact hz

private lemma toFinset_fastOrbitList {ℓ u₁ u₂ x : ℕ}
    (h : checkOrder3Triple ℓ u₁ u₂ = true) :
    ((fastOrbitList ℓ u₁ u₂ x).map (fun y : ℕ ↦ (y : ZMod ℓ))).toFinset =
      orbitOfUnitSubgroup (subgroupOfOrder3Triple ℓ u₁ u₂ h) (x : ZMod ℓ) := by
  ext z
  simp only [fastOrbitList, List.mem_toFinset, List.mem_map, mem_sortDedupNat, List.mem_cons,
    List.not_mem_nil, or_false, mem_orbitOfUnitSubgroup_iff, mem_subgroupOfOrder3Triple_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, rfl | rfl | rfl, rfl⟩
    · exact ⟨1, Or.inl rfl, by simp [ZMod.natCast_mod]⟩
    · exact ⟨unitOfOrder3Left ℓ u₁ u₂ h, Or.inr (Or.inl rfl),
        by simp [ZMod.natCast_mod, Nat.cast_mul]⟩
    · exact ⟨unitOfOrder3Right ℓ u₁ u₂ h, Or.inr (Or.inr rfl),
        by simp [ZMod.natCast_mod, Nat.cast_mul]⟩
  · rintro ⟨_, rfl | rfl | rfl, rfl⟩
    · exact ⟨x % ℓ, Or.inl rfl, by simp [ZMod.natCast_mod]⟩
    · exact ⟨(u₁ * x) % ℓ, Or.inr (Or.inl rfl), by simp [ZMod.natCast_mod, Nat.cast_mul]⟩
    · exact ⟨(u₂ * x) % ℓ, Or.inr (Or.inr rfl), by simp [ZMod.natCast_mod, Nat.cast_mul]⟩

private lemma fastOrbitList_lt {ℓ u₁ u₂ x y : ℕ}
    (h : checkOrder3Triple ℓ u₁ u₂ = true) (hy : y ∈ fastOrbitList ℓ u₁ u₂ x) : y < ℓ := by
  rcases checkOrder3Triple_eq_true_iff.mp h with ⟨_, _, hu2l, _, _⟩
  simp only [fastOrbitList, mem_sortDedupNat, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl <;> exact Nat.mod_lt _ (by omega)

private lemma map_toFinset_fastNonzeroOrbits_spec {ℓ u₁ u₂ : ℕ}
    (h : checkOrder3Triple ℓ u₁ u₂ = true) :
    ((fastNonzeroOrbits ℓ u₁ u₂).map fun o ↦ (o.map (fun y : ℕ ↦ (y : ZMod ℓ))).toFinset).Nodup ∧
      ((fastNonzeroOrbits ℓ u₁ u₂).map fun o ↦
        (o.map (fun y : ℕ ↦ (y : ZMod ℓ))).toFinset).toFinset =
        nonzeroOrbits ℓ (subgroupOfOrder3Triple ℓ u₁ u₂ h) ∧
      ∀ o ∈ fastNonzeroOrbits ℓ u₁ u₂, o.Pairwise (· < ·) ∧ (∀ y ∈ o, 1 ≤ y ∧ y < ℓ) ∧
        ((o.map (fun y : ℕ ↦ (y : ZMod ℓ))).toFinset).card = o.length := by
  rcases checkOrder3Triple_eq_true_iff.mp h with ⟨_, _, hu2l, _, _⟩
  have : NeZero ℓ := ⟨by omega⟩
  let H := subgroupOfOrder3Triple ℓ u₁ u₂ h
  have ho_props : ∀ o ∈ fastNonzeroOrbits ℓ u₁ u₂,
      ∃ x, 1 ≤ x ∧ x < ℓ ∧ o = fastOrbitList ℓ u₁ u₂ x ∧ o.headD 0 = x := by
    intro o ho
    simp only [fastNonzeroOrbits, simpleFilterMap_eq_filterMap, simpleMap_eq_map,
      List.mem_filterMap, List.mem_map, List.mem_range] at ho
    rcases ho with ⟨_, ⟨i, hi, rfl⟩, hif⟩
    by_cases hhead : ((fastOrbitList ℓ u₁ u₂ (i + 1)).headD 0 == i + 1) = true
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hhead hc] at hif
      have ho_eq : o = fastOrbitList ℓ u₁ u₂ (i + 1) := (Option.some.inj hif).symm
      exact ⟨i + 1, by omega, by omega, ho_eq, ho_eq ▸ beq_iff_eq.mp hhead⟩
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hhead] at hif; cases hif
  have ho_detail : ∀ o ∈ fastNonzeroOrbits ℓ u₁ u₂, o.Pairwise (· < ·) ∧
      (∀ y ∈ o, 1 ≤ y ∧ y < ℓ) ∧ ((o.map (fun y : ℕ ↦ (y : ZMod ℓ))).toFinset).card = o.length := by
    intro o ho; rcases ho_props o ho with ⟨x, hx1, hxl, rfl, _⟩
    refine ⟨pairwise_lt_sortDedupNat _, fun y hy ↦ ⟨?_, fastOrbitList_lt h hy⟩, ?_⟩
    · have hOrb : orbitOfUnitSubgroup H (x : ZMod ℓ) ∈ nonzeroOrbits ℓ H := by
        refine mem_nonzeroOrbits_iff.mpr ⟨(x : ZMod ℓ), fun h0 ↦ ?_, rfl⟩
        have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt hxl, ZMod.val_zero] at hv; omega
      by_contra hy0; have hyz : y = 0 := by omega
      subst hyz
      have hmem : (0 : ZMod ℓ) ∈ orbitOfUnitSubgroup H (x : ZMod ℓ) := by
        rw [← toFinset_fastOrbitList h, List.mem_toFinset]
        simpa using List.mem_map_of_mem (f := fun y : ℕ ↦ (y : ZMod ℓ)) hy
      exact zero_notMem_of_mem_nonzeroOrbits hOrb hmem
    · rw [List.toFinset_card_of_nodup, List.length_map]
      refine (pairwise_lt_sortDedupNat _).nodup.map_on fun a ha b hb hab ↦ ?_
      have hv := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt (fastOrbitList_lt h ha),
        ZMod.val_natCast_of_lt (fastOrbitList_lt h hb)] at hv
  refine ⟨?_, ?_, ho_detail⟩
  · have hnodup_o : (fastNonzeroOrbits ℓ u₁ u₂).Nodup := by
      rw [fastNonzeroOrbits, simpleFilterMap_eq_filterMap, simpleMap_eq_map]
      refine List.Nodup.filterMap (fun a b z ha hb ↦ ?_)
        (List.nodup_range.map fun a b hab ↦ by omega)
      by_cases hha : ((fastOrbitList ℓ u₁ u₂ a).headD 0 == a) = true
      · by_cases hhb : ((fastOrbitList ℓ u₁ u₂ b).headD 0 == b) = true
        · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hha hc] at ha
          rw [ite_eq_left_iff.mpr fun hc ↦ absurd hhb hc] at hb
          have hab : fastOrbitList ℓ u₁ u₂ a = fastOrbitList ℓ u₁ u₂ b :=
            (Option.some.inj ha).trans (Option.some.inj hb).symm
          exact (beq_iff_eq.mp hha).symm.trans
            ((congrArg (fun l ↦ l.headD 0) hab).trans (beq_iff_eq.mp hhb))
        · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hhb] at hb; cases hb
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hha] at ha; cases ha
    refine hnodup_o.map_on fun o₁ ho₁ o₂ ho₂ heq ↦ ?_
    rcases ho_detail o₁ ho₁ with ⟨hp₁, hb₁, _⟩
    rcases ho_detail o₂ ho₂ with ⟨hp₂, hb₂, _⟩
    refine eq_of_pairwise_lt_of_forall_mem hp₁ hp₂ fun z ↦ ⟨fun hz₁ ↦ ?_, fun hz₂ ↦ ?_⟩
    · have hmem : (z : ZMod ℓ) ∈ (o₂.map (fun y : ℕ ↦ (y : ZMod ℓ))).toFinset :=
        heq ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hz₁)
      rcases List.mem_map.mp (List.mem_toFinset.mp hmem) with ⟨w, hw, hwz⟩
      have hv := congrArg ZMod.val hwz
      rw [ZMod.val_natCast_of_lt (hb₂ w hw).2, ZMod.val_natCast_of_lt (hb₁ z hz₁).2] at hv
      exact hv ▸ hw
    · have hmem : (z : ZMod ℓ) ∈ (o₁.map (fun y : ℕ ↦ (y : ZMod ℓ))).toFinset :=
        heq.symm ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hz₂)
      rcases List.mem_map.mp (List.mem_toFinset.mp hmem) with ⟨w, hw, hwz⟩
      have hv := congrArg ZMod.val hwz
      rw [ZMod.val_natCast_of_lt (hb₁ w hw).2, ZMod.val_natCast_of_lt (hb₂ z hz₂).2] at hv
      exact hv ▸ hw
  · ext O; simp only [List.mem_toFinset, List.mem_map, mem_nonzeroOrbits_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨o, ho, rfl⟩
      rcases ho_props o ho with ⟨x, _, hxl, rfl, _⟩
      refine ⟨(x : ZMod ℓ), fun h0 ↦ ?_, (toFinset_fastOrbitList h).symm⟩
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hxl, ZMod.val_zero] at hv; omega
    · rintro ⟨z, hz0, rfl⟩
      let S := (orbitOfUnitSubgroup H z).image ZMod.val
      have hS_ne : S.Nonempty :=
        ⟨z.val, Finset.mem_image_of_mem _ (self_mem_orbitOfUnitSubgroup H z)⟩
      set x := S.min' hS_ne
      rcases Finset.mem_image.mp (Finset.min'_mem S hS_ne) with ⟨w, hw_orb, hw_val⟩
      have hw_eq : w.val = x := hw_val
      have horb_eq : orbitOfUnitSubgroup H (x : ZMod ℓ) = orbitOfUnitSubgroup H z := by
        rw [← hw_eq, ZMod.natCast_zmod_val]; exact orbitOfUnitSubgroup_eq_of_mem hw_orb
      have hxl : x < ℓ := hw_eq ▸ ZMod.val_lt w
      have hx1 : 1 ≤ x := by
        have hw0 : w ≠ 0 := fun h0 ↦ zero_notMem_of_mem_nonzeroOrbits
          (mem_nonzeroOrbits_iff.mpr ⟨z, hz0, rfl⟩) (h0 ▸ hw_orb)
        have hv0 : w.val ≠ 0 := fun h0 ↦ hw0 (ZMod.val_injective ℓ (by simpa using h0))
        omega
      have hhead : ((fastOrbitList ℓ u₁ u₂ x).headD 0 == x) = true := by
        rw [beq_iff_eq]
        have hpw : (fastOrbitList ℓ u₁ u₂ x).Pairwise (· < ·) := pairwise_lt_sortDedupNat _
        have hx_in : x ∈ fastOrbitList ℓ u₁ u₂ x := by
          simp [fastOrbitList, mem_sortDedupNat, Nat.mod_eq_of_lt hxl]
        have hle_all : ∀ y ∈ fastOrbitList ℓ u₁ u₂ x, x ≤ y := fun y hy ↦ by
          have hy_lt := fastOrbitList_lt h hy
          have hy_orb : (y : ZMod ℓ) ∈ orbitOfUnitSubgroup H z := by
            rw [← horb_eq, ← toFinset_fastOrbitList h, List.mem_toFinset]
            exact List.mem_map_of_mem hy
          exact Finset.min'_le S y (Finset.mem_image.mpr ⟨(y : ZMod ℓ), hy_orb,
            ZMod.val_natCast_of_lt hy_lt⟩)
        cases hlist : fastOrbitList ℓ u₁ u₂ x with
        | nil => rw [hlist] at hx_in; cases hx_in
        | cons a as =>
          rw [hlist, List.pairwise_cons] at hpw
          simp only [List.headD_cons]
          have hxa : x ≤ a := hle_all a (hlist ▸ List.mem_cons_self)
          rcases List.mem_cons.mp (hlist ▸ hx_in) with rfl | hmem
          · rfl
          · have hax := hpw.1 x hmem; omega
      refine ⟨fastOrbitList ℓ u₁ u₂ x, ?_, (toFinset_fastOrbitList h).trans horb_eq⟩
      simp only [fastNonzeroOrbits, simpleFilterMap_eq_filterMap, simpleMap_eq_map,
        List.mem_filterMap, List.mem_map, List.mem_range]
      exact ⟨x, ⟨x - 1, by omega, by omega⟩, by rw [ite_eq_left_iff.mpr fun hc ↦ absurd hhead hc]⟩

/-- Exact agreement between `fastNonzeroOrbitCount` and the number of nonzero orbits of size
`sz`. -/
theorem fastNonzeroOrbitCount_eq_card_filter {ℓ u₁ u₂ : ℕ}
    (h : checkOrder3Triple ℓ u₁ u₂ = true) (sz : ℕ) :
    fastNonzeroOrbitCount ℓ u₁ u₂ sz =
      ((nonzeroOrbits ℓ (subgroupOfOrder3Triple ℓ u₁ u₂ h)).filter fun O ↦ O.card = sz).card := by
  rcases map_toFinset_fastNonzeroOrbits_spec h with ⟨hnodup, htoFin, hdetail⟩
  have hnodup_f : (((fastNonzeroOrbits ℓ u₁ u₂).filter fun o ↦ o.length == sz).map
      fun o ↦ (o.map (fun y : ℕ ↦ (y : ZMod ℓ))).toFinset).Nodup :=
    hnodup.sublist ((List.filter_sublist (l := fastNonzeroOrbits ℓ u₁ u₂)).map _)
  rw [fastNonzeroOrbitCount, fastNonzeroOrbitsOfSize, ← htoFin,
    ← List.length_map (f := fun o : List ℕ ↦ (o.map (fun y : ℕ ↦ (y : ZMod ℓ))).toFinset),
    ← List.toFinset_card_of_nodup hnodup_f]
  congr 1; ext O
  rw [List.mem_toFinset, Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_map]
  refine ⟨fun ⟨o, ho_f, hO⟩ ↦ ?_, fun ⟨⟨o, ho, hO⟩, hcard⟩ ↦ ?_⟩
  · rcases List.mem_filter.mp ho_f with ⟨ho, hlen⟩
    exact ⟨⟨o, ho, hO⟩, hO ▸ (hdetail o ho).2.2.trans (beq_iff_eq.mp hlen)⟩
  · exact ⟨o, List.mem_filter.mpr
      ⟨ho, beq_iff_eq.mpr ((hdetail o ho).2.2.symm.trans (hO ▸ hcard))⟩, hO⟩

/-- Exact agreement between `fastOrbitCountMod3` and `orbitCountMod3`. -/
theorem fastOrbitCountMod3_eq_orbitCountMod3 {ℓ u₁ u₂ : ℕ}
    (h : checkOrder3Triple ℓ u₁ u₂ = true) (s j : ℕ) :
    fastOrbitCountMod3 ℓ u₁ u₂ s j =
      orbitCountMod3 ℓ (subgroupOfOrder3Triple ℓ u₁ u₂ h) s j := by
  rcases map_toFinset_fastNonzeroOrbits_spec h with ⟨hnodup, htoFin, hdetail⟩
  let pFast : List ℕ → Bool := fun o ↦ (o.length == s) && o.all (fun x ↦ x % 3 == j)
  let pSet : Finset (ZMod ℓ) → Prop := fun O ↦ O.card = s ∧ ∀ x ∈ O, x.val % 3 = j
  have hiff : ∀ o ∈ fastNonzeroOrbits ℓ u₁ u₂,
      pFast o = true ↔ pSet ((o.map (fun y : ℕ ↦ (y : ZMod ℓ))).toFinset) := fun o ho ↦ by
    rcases hdetail o ho with ⟨_, hb, hcard⟩
    simp only [pFast, pSet, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    rw [hcard]
    refine and_congr_right fun _ ↦ ⟨fun hall z hz ↦ ?_, fun hall y hy ↦ ?_⟩
    · rcases List.mem_map.mp (List.mem_toFinset.mp hz) with ⟨y, hy, rfl⟩
      rw [ZMod.val_natCast_of_lt (hb y hy).2]; exact hall y hy
    · have hv := hall (y : ZMod ℓ) (List.mem_toFinset.mpr (List.mem_map_of_mem hy))
      rwa [ZMod.val_natCast_of_lt (hb y hy).2] at hv
  have hnodup_f : (((fastNonzeroOrbits ℓ u₁ u₂).filter pFast).map
      fun o ↦ (o.map (fun y : ℕ ↦ (y : ZMod ℓ))).toFinset).Nodup :=
    hnodup.sublist ((List.filter_sublist (l := fastNonzeroOrbits ℓ u₁ u₂)).map _)
  rw [fastOrbitCountMod3, orbitCountMod3_def, ← htoFin,
    ← List.length_map (f := fun o : List ℕ ↦ (o.map (fun y : ℕ ↦ (y : ZMod ℓ))).toFinset),
    ← List.toFinset_card_of_nodup hnodup_f]
  congr 1; ext O
  rw [List.mem_toFinset, Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_map]
  refine ⟨fun ⟨o, ho_f, hO⟩ ↦ ?_, fun ⟨⟨o, ho, hO⟩, hp⟩ ↦ ?_⟩
  · rcases List.mem_filter.mp ho_f with ⟨ho, hp⟩
    exact ⟨⟨o, ho, hO⟩, hO ▸ (hiff o ho).mp hp⟩
  · exact ⟨o, List.mem_filter.mpr ⟨ho, (hiff o ho).mpr (hO ▸ hp)⟩, hO⟩

/-- Exact set equality between `fastOrbitCompatibleCubicPsd` and `orbitCompatibleCubicPsd`. -/
theorem toFinset_fastOrbitCompatibleCubicPsd_eq {ℓ u₁ u₂ : ℕ}
    (h : checkOrder3Triple ℓ u₁ u₂ = true) (sc : List (ℕ × ℕ)) :
    (fastOrbitCompatibleCubicPsd ℓ u₁ u₂ sc).toFinset =
      orbitCompatibleCubicPsd ℓ (subgroupOfOrder3Triple ℓ u₁ u₂ h) sc := by
  have hcnt : fastOrbitCountMod3 ℓ u₁ u₂ = orbitCountMod3 ℓ (subgroupOfOrder3Triple ℓ u₁ u₂ h) := by
    funext s j; exact fastOrbitCountMod3_eq_orbitCountMod3 h s j
  ext P
  simp only [fastOrbitCompatibleCubicPsd, orbitCompatibleCubicPsd, simpleMap_eq_map,
    List.mem_toFinset, mem_sortDedupNat, List.mem_map, hcnt, fastCubicPsdInt_eq_cubicPsdNat]

private lemma list_sum_fst_nodup {L : List (ℕ × ℕ)} (hnodup : (L.map Prod.fst).Nodup)
    (g : ℕ → ℕ) : (L.map fun p ↦ p.1 * g p.1).sum = ∑ s ∈ (L.map Prod.fst).toFinset, s * g s := by
  induction L with
  | nil => simp
  | cons p rest ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hnot, hnd⟩
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (List.mem_toFinset.not.mpr hnot), ih hnd]

/-- Soundness of orbit-compatible cubic PSD filtering: for `ℓ = 3 * m` (`0 < m`) and any subgroup
`H ≤ (ZMod ℓ)ˣ` whose elements satisfy `h ≡ 1 (mod 3)`, if `𝒪 ⊆ nonzeroOrbits ℓ H` has orbit-size
counts given by `sc`, then the `3`-compressed cubic PSD of `seqOfZModSupport (𝒪.biUnion id) posSign`
belongs to `orbitCompatibleCubicPsd ℓ H sc` for both `posSign = true` and `posSign = false`. -/
theorem cubicPsdNat_mem_orbitCompatibleCubicPsd {ℓ m : ℕ} (hm : 0 < m) (hℓ : ℓ = 3 * m)
    (H : Subgroup (ZMod ℓ)ˣ) (hmod : ∀ h ∈ H, ((h : (ZMod ℓ)ˣ) : ZMod ℓ).val % 3 = 1)
    {𝒪 : Finset (Finset (ZMod ℓ))} (h𝒪 : 𝒪 ⊆ nonzeroOrbits ℓ H)
    (sc : List (ℕ × ℕ)) (hnodup : (sc.map Prod.fst).Nodup)
    (hcount : ∀ p ∈ sc, (𝒪.filter fun O ↦ O.card = p.1).card = p.2)
    (hcovers : ∀ O ∈ 𝒪, O.card ∈ sc.map Prod.fst) (posSign : Bool) :
    cubicPsdNat (compressOfEq 3 m hℓ (seqOfZModSupport (𝒪.biUnion id) posSign)) ∈
      orbitCompatibleCubicPsd ℓ H sc := by
  have : NeZero ℓ := ⟨by omega⟩
  have hdvd : 3 ∣ ℓ := ⟨m, hℓ⟩
  let S := 𝒪.biUnion id
  suffices htrue : cubicPsdNat (compressOfEq 3 m hℓ (seqOfZModSupport S true)) ∈
      orbitCompatibleCubicPsd ℓ H sc by
    cases posSign
    · have hneg_seq : seqOfZModSupport S false = -seqOfZModSupport S true := by
        funext i; by_cases hi : oneBasedZMod i ∈ S <;> simp [hi]
      have hneg_comp : compressOfEq 3 m hℓ (-seqOfZModSupport S true) =
          -compressOfEq 3 m hℓ (seqOfZModSupport S true) := by
        funext j; simp [compressOfEq_apply, Finset.sum_neg_distrib]
      have hneg_psd : ∀ 𝒜 : Fin 3 → ℤ, cubicPsdNat (-𝒜) = cubicPsdNat 𝒜 := fun 𝒜 ↦ by
        rw [cubicPsdNat_def, cubicPsdNat_def]; congr 1; simp only [Pi.neg_apply]; ring
      rwa [hneg_seq, hneg_comp, hneg_psd]
    · exact htrue
  have hcomp_entry : ∀ j : Fin 3,
      compressOfEq 3 m hℓ (seqOfZModSupport S true) j =
        -(m : ℤ) + 2 * ((S.filter fun x ↦ x.val % 3 = (j.val + 1) % 3).card : ℤ) := by
    intro j
    let r := (j.val + 1) % 3
    let idx (i : Fin m) : Fin ℓ := ⟨3 * i.val + j.val,
      hℓ ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (3 * i.val))
        (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 3 i.isLt)⟩
    let f (i : Fin m) : ZMod ℓ := oneBasedZMod (idx i)
    have hf_inj : Function.Injective f := fun i₁ i₂ heq ↦ by
      have hinj := (oneBasedZModEquiv ℓ).injective heq
      ext; have := congrArg Fin.val hinj; dsimp only [idx] at this; omega
    let R : Finset (ZMod ℓ) := Finset.univ.filter fun x ↦ x.val % 3 = r
    have himg : Finset.univ.image f = R := by
      ext x; simp only [R, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, rfl⟩
        have hc : f i = ((3 * i.val + j.val + 1 : ℕ) : ZMod ℓ) := by
          simp only [f, idx, oneBasedZMod_def]; push_cast; ring
        rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd]; dsimp only [r]; omega
      · intro hxr
        let u := (oneBasedZModEquiv ℓ).symm x
        have hu_eq : oneBasedZMod u = x := oneBasedZMod_symm_oneBasedZModEquiv ℓ x
        have hu_mod : (u.val + 1) % 3 = r := by
          have hv : (((u.val + 1 : ℕ) : ZMod ℓ)).val % 3 = r := by
            rw [← hu_eq, oneBasedZMod_def] at hxr
            simpa [Nat.cast_add, Nat.cast_one] using hxr
          rwa [ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd] at hv
        have hj_lt := j.isLt; have hu_lt := u.isLt
        refine ⟨⟨u.val / 3, by omega⟩, ?_⟩
        have hidx_u : idx ⟨u.val / 3, by omega⟩ = u := by ext; dsimp only [idx]; omega
        dsimp only [f]; rw [hidx_u, hu_eq]
    have hR_card : R.card = m := by
      rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    rw [compressOfEq_apply]
    have hsum_eq : (∑ i : Fin m, seqOfZModSupport S true (idx i)) =
        ∑ x ∈ R, (-1 + if x ∈ S then (2 : ℤ) else 0) := by
      rw [← himg, Finset.sum_image fun a _ b _ hab ↦ hf_inj hab]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [seqOfZModSupport_true_apply]; dsimp only [f]; split_ifs <;> norm_num
    change (∑ i : Fin m, seqOfZModSupport S true (idx i)) = _
    rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_filter, Finset.sum_const]
    have hfilt_eq : R.filter (· ∈ S) = S.filter (fun x ↦ x.val % 3 = (j.val + 1) % 3) := by
      ext x; simp [R, r, and_comm]
    rw [hfilt_eq, hR_card]; simp only [nsmul_eq_mul]; omega
  have horb_const : ∀ O ∈ 𝒪, O.Nonempty ∧ ∃ r < 3, ∀ y ∈ O, y.val % 3 = r := fun O hO ↦ by
    rcases mem_nonzeroOrbits_iff.mp (h𝒪 hO) with ⟨x, _, rfl⟩
    refine ⟨⟨x, self_mem_orbitOfUnitSubgroup H x⟩, x.val % 3, Nat.mod_lt _ (by omega),
      fun y hy ↦ ?_⟩
    rcases mem_orbitOfUnitSubgroup_iff.mp hy with ⟨h, hh, rfl⟩
    exact val_mul_mod_three_eq hdvd H hmod hh x
  let kSub (s r : ℕ) : ℕ := (𝒪.filter fun O ↦ O.card = s ∧ ∀ y ∈ O, y.val % 3 = r).card
  have hk_le : ∀ s r, kSub s r ≤ orbitCountMod3 ℓ H s r := fun s r ↦ by
    rw [orbitCountMod3_def]
    exact Finset.card_le_card fun O hO ↦ by
      simp only [Finset.mem_filter] at hO ⊢; exact ⟨h𝒪 hO.1, hO.2⟩
  have hk_sum : ∀ s, kSub s 1 + kSub s 2 + kSub s 0 = (𝒪.filter fun O ↦ O.card = s).card := by
    intro s
    set A := 𝒪.filter fun O ↦ O.card = s
    have hAsub : ∀ r, (𝒪.filter fun O ↦ O.card = s ∧ ∀ y ∈ O, y.val % 3 = r) =
        A.filter (fun O ↦ ∀ y ∈ O, y.val % 3 = r) := fun r ↦ by ext O; simp [A, and_assoc]
    simp only [kSub, hAsub]
    have hdisj12 : Disjoint (A.filter fun O ↦ ∀ y ∈ O, y.val % 3 = 1)
        (A.filter fun O ↦ ∀ y ∈ O, y.val % 3 = 2) := by
      rw [Finset.disjoint_left]; intro O h1 h2
      rcases (horb_const O (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).1 with ⟨x, hx⟩
      have := (Finset.mem_filter.mp h1).2 x hx; have := (Finset.mem_filter.mp h2).2 x hx; omega
    have hdisj0 : Disjoint ((A.filter fun O ↦ ∀ y ∈ O, y.val % 3 = 1) ∪
        (A.filter fun O ↦ ∀ y ∈ O, y.val % 3 = 2)) (A.filter fun O ↦ ∀ y ∈ O, y.val % 3 = 0) := by
      rw [Finset.disjoint_left]; intro O h12 h0
      rcases (horb_const O (Finset.mem_filter.mp (Finset.mem_filter.mp h0).1).1).1 with ⟨x, hx⟩
      have := (Finset.mem_filter.mp h0).2 x hx
      rcases Finset.mem_union.mp h12 with h1 | h2 <;>
        [have := (Finset.mem_filter.mp h1).2 x hx; have := (Finset.mem_filter.mp h2).2 x hx] <;>
        omega
    rw [← Finset.card_union_of_disjoint hdisj12, ← Finset.card_union_of_disjoint hdisj0]
    congr 1; ext O; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ by rcases h with (⟨hOA, _⟩ | ⟨hOA, _⟩) | ⟨hOA, _⟩ <;> exact hOA, fun hOA ↦ ?_⟩
    rcases (horb_const O (Finset.mem_filter.mp hOA).1).2 with ⟨r, hr3, hr_all⟩
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
    · exact Or.inr ⟨hOA, hr_all⟩
    · exact Or.inl (Or.inl ⟨hOA, hr_all⟩)
    · exact Or.inl (Or.inr ⟨hOA, hr_all⟩)
  have hsplit_mem : ∀ (L : List (ℕ × ℕ)),
      (∀ p ∈ L, (𝒪.filter fun O ↦ O.card = p.1).card = p.2) →
      ((L.map fun p ↦ p.1 * kSub p.1 1).sum, (L.map fun p ↦ p.1 * kSub p.1 2).sum,
        (L.map fun p ↦ p.1 * kSub p.1 0).sum) ∈
          orbitSplitTriplesFromCounts (orbitCountMod3 ℓ H) L := by
    intro L; induction L with
    | nil => intro _; simp [orbitSplitTriplesFromCounts]
    | cons p rest ih =>
      rcases p with ⟨s, c⟩; intro hL
      have hc : kSub s 1 + kSub s 2 + kSub s 0 = c :=
        (hk_sum s).trans (hL (s, c) List.mem_cons_self)
      have htail := ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
      simp only [orbitSplitTriplesFromCounts, simpleFlatMap_eq_flatMap,
        simpleFilterMap_eq_filterMap, simpleMap_eq_map, List.mem_flatMap, List.mem_map,
        List.mem_filterMap, List.mem_range]
      refine ⟨(kSub s 1, kSub s 2), ⟨kSub s 1, ?_, kSub s 2, ?_, ?_⟩, (_, _, _), htail, ?_⟩
      · have := hk_le s 1; omega
      · have := hk_le s 2; omega
      · have hle0 := hk_le s 0
        have hcond : (Nat.ble (kSub s 1 + kSub s 2) c &&
            Nat.ble (c - kSub s 1 - kSub s 2) (orbitCountMod3 ℓ H s 0)) = true := by
          simp only [Bool.and_eq_true, Nat.ble_eq]; omega
        rw [ite_eq_left_iff.mpr fun hnc ↦ absurd hcond hnc]
      · have hsub0 : c - kSub s 1 - kSub s 2 = kSub s 0 := by omega
        simp [hsub0]
  have hw_eq : ∀ r < 3, (sc.map fun p ↦ p.1 * kSub p.1 r).sum =
      (S.filter fun y ↦ y.val % 3 = r).card := fun r _ ↦ by
    have hpdisj : (𝒪 : Set (Finset (ZMod ℓ))).PairwiseDisjoint
        (fun O ↦ O.filter fun y ↦ y.val % 3 = r) := fun O₁ h₁ O₂ h₂ hne ↦
      (disjoint_of_mem_nonzeroOrbits (h𝒪 h₁) (h𝒪 h₂) hne).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hbiU : S.filter (fun y ↦ y.val % 3 = r) =
        𝒪.biUnion (fun O ↦ O.filter fun y ↦ y.val % 3 = r) := by
      ext y; simp only [S, Finset.mem_biUnion, Finset.mem_filter, id_eq]
      exact ⟨fun ⟨⟨O, hO, hy⟩, hr⟩ ↦ ⟨O, hO, hy, hr⟩, fun ⟨O, hO, hy, hr⟩ ↦ ⟨⟨O, hO, hy⟩, hr⟩⟩
    rw [hbiU, Finset.card_biUnion hpdisj]
    have hcard_orb : ∀ O ∈ 𝒪, (O.filter fun y ↦ y.val % 3 = r).card =
        if ∀ y ∈ O, y.val % 3 = r then O.card else 0 := fun O hO ↦ by
      split_ifs with hall
      · rw [Finset.filter_true_of_mem hall]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rcases (horb_const O hO).2 with ⟨r₀, _, hr₀⟩
        exact fun y hy hyr ↦ hall fun z hz ↦ (hr₀ z hz).trans ((hr₀ y hy).symm.trans hyr)
    rw [Finset.sum_congr rfl hcard_orb, ← Finset.sum_filter, list_sum_fst_nodup hnodup (kSub · r)]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := 𝒪.filter fun O ↦ ∀ y ∈ O, y.val % 3 = r)
      (t := (sc.map Prod.fst).toFinset) (g := Finset.card) (f := Finset.card)
      (fun O hO ↦ List.mem_toFinset.mpr (hcovers O (Finset.mem_filter.mp hO).1))
    rw [← hfib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hf_eq : ((𝒪.filter fun O ↦ ∀ y ∈ O, y.val % 3 = r).filter fun O ↦ O.card = s) =
        𝒪.filter (fun O ↦ O.card = s ∧ ∀ y ∈ O, y.val % 3 = r) := by
      ext O; simp only [Finset.mem_filter]; tauto
    rw [hf_eq, Finset.sum_congr rfl (fun O hO ↦ (Finset.mem_filter.mp hO).2.1),
      Finset.sum_const, smul_eq_mul, mul_comm]
  rw [mem_orbitCompatibleCubicPsd_iff]
  refine ⟨(_, _, _), hsplit_mem sc hcount, ?_⟩
  have hdiv : ℓ / 3 = m := by omega
  simp only [hdiv, hw_eq 1 (by omega), hw_eq 2 (by omega), hw_eq 0 (by omega)]
  congr 1; funext j
  fin_cases j
  · exact hcomp_entry 0
  · exact hcomp_entry 1
  · exact hcomp_entry 2

/-! ### Example for Length `117` and Subgroup `H₁ = {1, 16, 22}` -/

/-- First order-`3` subgroup `H₁ = {1, 16, 22}` of `(ZMod 117)ˣ`. -/
def subgroup117H1 : Subgroup (ZMod 117)ˣ := subgroupOfOrder3Triple 117 16 22 (by rfl)

/-- Sorted `61`-element list of compatible `PSD(A, 39)` values produced for `ℓ = 117` and `H₁`. -/
@[expose] def expectedCubicPsd117H1 : List ℕ :=
  [28, 64, 100, 172, 208, 244, 316, 388, 496, 532, 604, 676, 784, 892, 964, 1036,
   1072, 1108, 1216, 1252, 1324, 1396, 1468, 1612, 1648, 1684, 1756, 1792, 1828,
   1900, 1936, 2044, 2116, 2188, 2224, 2368, 2404, 2476, 2512, 2548, 2692, 2764,
   2800, 2836, 2908, 3052, 3088, 3268, 3376, 3412, 3484, 3556, 3628, 3664, 3700,
   3844, 3952, 3988, 4132, 4348, 4564]

/-- Verification of the mod-`3` orbit counts `n_{1,j}` and `n_{2,j}` for `ℓ = 117` and `H₁`. -/
theorem orbitCountMod3_117_H1 :
    orbitCountMod3 117 subgroup117H1 1 0 = 2 ∧ orbitCountMod3 117 subgroup117H1 1 1 = 0 ∧
    orbitCountMod3 117 subgroup117H1 1 2 = 0 ∧ orbitCountMod3 117 subgroup117H1 3 0 = 12 ∧
    orbitCountMod3 117 subgroup117H1 3 1 = 13 ∧ orbitCountMod3 117 subgroup117H1 3 2 = 13 := by
  have h117 : checkOrder3Triple 117 16 22 = true := by rfl
  simp only [subgroup117H1, ← fastOrbitCountMod3_eq_orbitCountMod3 h117]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Both `[(1, 2), (3, 19)]` and `[(1, 1), (3, 19)]` yield the `61`-element compatible PSD list
`expectedCubicPsd117H1`, excluding `112` and `124`. -/
theorem orbitCompatibleCubicPsd_117_H1_excludes_112_124 :
    expectedCubicPsd117H1.length = 61 ∧
    fastOrbitCompatibleCubicPsd 117 16 22 [(1, 2), (3, 19)] = expectedCubicPsd117H1 ∧
    fastOrbitCompatibleCubicPsd 117 16 22 [(1, 1), (3, 19)] = expectedCubicPsd117H1 ∧
    112 ∉ orbitCompatibleCubicPsd 117 subgroup117H1 [(1, 2), (3, 19)] ∧
    124 ∉ orbitCompatibleCubicPsd 117 subgroup117H1 [(1, 2), (3, 19)] ∧
    112 ∉ orbitCompatibleCubicPsd 117 subgroup117H1 [(1, 1), (3, 19)] ∧
    124 ∉ orbitCompatibleCubicPsd 117 subgroup117H1 [(1, 1), (3, 19)] := by
  have h117 : checkOrder3Triple 117 16 22 = true := by rfl
  have h2 : fastOrbitCompatibleCubicPsd 117 16 22 [(1, 2), (3, 19)] = expectedCubicPsd117H1 :=
    beq_iff_eq.mp rfl
  have h1 : fastOrbitCompatibleCubicPsd 117 16 22 [(1, 1), (3, 19)] = expectedCubicPsd117H1 :=
    beq_iff_eq.mp rfl
  refine ⟨rfl, h2, h1, ?_, ?_, ?_, ?_⟩ <;>
    simp only [subgroup117H1, ← toFinset_fastOrbitCompatibleCubicPsd_eq h117, h2, h1,
      List.mem_toFinset] <;> decide

end Papers.arxiv_2101_03116

end
