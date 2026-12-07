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

public import PaperLib.GroupTheory.Semigroup.AdjanComputable
public import PaperLib.GroupTheory.Semigroup.AdjanMakanin
public import PaperLib.GroupTheory.Semigroup.Benois
public import Papers.arxiv_2103_02995.Basic

/-!
# Section 4 (Parts 1 & 2): Adjan Overlap Background and Benois Piece Decomposition

Formalizes the first half of Section 4 (L1551–1768) of Gray and Ruškuc,
*On groups of units of special and one-relator inverse monoids* (`arXiv:2103.02995v2`):

## Main declarations

- **Adjan overlap algorithm background and examples** (L1572–1693):
  - `bicyclic_adjanClosure_example` (L1609): for `R = {bc}` on `FreeMonoid Bool`,
    `adjanClosure R = Submonoid.closure {bc}`, `bbcc = 1` in `SpecialMonoid R`, yet
    `bbcc ∉ adjanClosure R`;
  - `adjan_main_oneRelator` (Theorem 4.1, L1668–1674): for any one-relator special
    monoid `SpecialMonoid {r}`, `adjanDecompose r = minInvertiblePieces (mk {r}) r _`,
    `lallementCode [r] = adjanCode {r} = relatorMinimalPieces {r}`, and the computable
    one-relator presentation `PaperLib.GroupTheory.Semigroup.AdjanComputableGroup r` is canonically
    isomorphic to `(SpecialMonoid {r})ˣ` via `PaperLib.GroupTheory.Semigroup.adjanComputableHom r`;
  - `adjan_fails_multiRelator_example` (Example 4.2, L1685–1693): on
    `SpecialMonoid.adjanCounterexampleRels = {ab, cabd, cdd}`, `adjanCode` fails to detect `c = 1`
    and `d = 1`, while generators `a` and `b` are *not* invertible.
- **Benois algorithm setup and correctness** (L1722–1768):
  - `benoisSigma`, `benoisV`, `benoisSigmaList`, `isBenoisCut`, `benoisDecompose`;
  - `benoisDecompose_prod` (equation `(23)`) and `benoisDecompose_proper_prefix_iff` /
    `benoisDecompose_prefix_iff` (equation `(24)`);
  - `benois_pieces_isUnit` and `benoisDecompose_isUnit` (Lemma 4.3, L1742–1753);
  - `benoisPieceFactorisation`, `decidableMemBenoisV`, and `benoisDecompose_spec`
    (Lemma 4.4, L1759–1766).

Partial free-reduction closure `benoisSclo`, refinement of Adjan's algorithm
(Theorem 4.5), `i`-overlap-freeness on reduced relators, and the O'Hare monoid example
(Example 4.21) are formalized in `Papers.arxiv_2103_02995.BenoisClosure`.

## Source correspondence

- Theorem 4.1 (L1668–1674): `adjan_main_oneRelator` (every declaration in this
  module, including `SpecialMonoid.bijective_makaninGroupHom` and
  `SpecialMonoid.adjan_adjanCode_eq_relatorMinimalPieces`, uses standard Lean axioms only).
- Example 4.2 (L1685–1693): `adjan_fails_multiRelator_example`.
- Equations `(23)`–`(24)`, Lemma 4.3, and Lemma 4.4 (L1728–1766): `benoisDecompose_prod`,
  `benoisDecompose_proper_prefix_iff`, `benoisDecompose_prefix_iff`, `benois_pieces_isUnit`,
  `benoisDecompose_isUnit`, `benoisPieceFactorisation`, `decidableMemBenoisV`,
  `benoisDecompose_spec`.

## Formalization notes

- In Example 4.2 (L1692, `arXiv:2103.02995v2`), for
  `Mon⟨a, b, c, d | ab = 1, cabd = 1, cdd = 1⟩`, after observing `c = 1` and `d = 1`, the source
  states `"From this it follows that all the letters here are invertible"`. Substituting
  `c = d = 1` reduces the presentation to the bicyclic monoid `Mon⟨a, b | ab = 1⟩`, in which `a`
  and `b` are not two-sided units; `adjan_fails_multiRelator_example` establishes both `c = 1 ∧
  d = 1` and `¬ IsUnit a ∧ ¬ IsUnit b`.
-/

public section

namespace Papers.arxiv_2103_02995

open PaperLib
open PaperLib.GroupTheory.Semigroup

universe u

private local instance instDecidableEqFreeMonoidBenois {β : Type*} [DecidableEq β] :
    DecidableEq (FreeMonoid β) :=
  FreeMonoid.toListEquiv.decidableEq

/-! ## 1. Adjan Algorithm Background, One-Relator Theorem, and Multi-Relator Counterexample -/

private lemma length_pow_bc (n : ℕ) :
    (((FreeMonoid.of true * FreeMonoid.of false : FreeMonoid Bool) ^ n).toList).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, FreeMonoid.toList_mul, List.length_append, ih]
    rfl

/-- For the bicyclic monoid presentation `R = {bc}` on `FreeMonoid Bool`, the Adjan closure
`adjanClosure R` equals `{bc}^*`, the word `bbcc` evaluates to `1` (hence is invertible) in
`SpecialMonoid R`, yet `bbcc ∉ adjanClosure R`. -/
theorem bicyclic_adjanClosure_example :
    let b : FreeMonoid Bool := FreeMonoid.of true
    let c : FreeMonoid Bool := FreeMonoid.of false
    let R : Set (FreeMonoid Bool) := {b * c}
    FreeMonoid.adjanClosure R = Submonoid.closure {b * c} ∧
      SpecialMonoid.mk R (b * b * c * c) = 1 ∧
      IsUnit (SpecialMonoid.mk R (b * b * c * c)) ∧
      b * b * c * c ∉ FreeMonoid.adjanClosure R := by
  dsimp only
  let b : FreeMonoid Bool := FreeMonoid.of true
  let c : FreeMonoid Bool := FreeMonoid.of false
  let R : Set (FreeMonoid Bool) := {b * c}
  have h1 : (1 : FreeMonoid Bool) ∉ R := by
    rw [Set.mem_singleton_iff]
    decide
  have hadj : FreeMonoid.adjanClosure R = Submonoid.closure {b * c} :=
    FreeMonoid.adjanClosure_eq_of_isOverlapFree h1 FreeMonoid.isOverlapFree_singleton_bool
  have hbc : SpecialMonoid.mk R (b * c) = 1 :=
    SpecialMonoid.mk_eq_one_of_mem (Set.mem_singleton (b * c))
  have hbbcc : SpecialMonoid.mk R (b * b * c * c) = 1 := by
    calc SpecialMonoid.mk R (b * b * c * c)
        = SpecialMonoid.mk R b * SpecialMonoid.mk R (b * c) * SpecialMonoid.mk R c := by
            simp [map_mul, mul_assoc]
      _ = 1 := by rw [hbc, mul_one, ← map_mul, hbc]
  have hnot : b * b * c * c ∉ FreeMonoid.adjanClosure R := by
    rw [hadj, Submonoid.mem_closure_singleton]
    rintro ⟨n, hn⟩
    have hlen : (((b * c) ^ n).toList).length = ((b * b * c * c).toList).length :=
      congrArg (fun w : FreeMonoid Bool ↦ w.toList.length) hn
    rw [length_pow_bc] at hlen
    have h4 : ((b * b * c * c).toList).length = 4 := rfl
    have hn2 : n = 2 := by omega
    subst hn2
    revert hn
    decide
  exact ⟨hadj, hbbcc, hbbcc ▸ isUnit_one, hnot⟩

/-- **Theorem 4.1** (Adjan's theorem for one-relator special monoids, Adjan 1966,
Ch. III, Thm. 7, L1668–1674): for `[DecidableEq α]`, the computable Adjan–Lallement algorithm
(`adjanDecompose r`, `FreeMonoid.lallementCode [r]`) computes the decomposition of `r`
into minimal invertible pieces and the code `relatorMinimalPieces {r}`, yielding the computable
one-relator presentation `AdjanComputableGroup r` canonically isomorphic to
`(SpecialMonoid {r})ˣ` via `adjanComputableHom r`. -/
theorem adjan_main_oneRelator {α : Type u} [DecidableEq α] (r : FreeMonoid α) :
    adjanDecompose r =
        FreeMonoid.minInvertiblePieces (SpecialMonoid.mk ({r} : Set (FreeMonoid α))) r
          (by rw [SpecialMonoid.mk_eq_one_of_mem (Set.mem_singleton r)]; exact isUnit_one) ∧
      (FreeMonoid.lallementCode [r] : Set (FreeMonoid α)) =
        FreeMonoid.adjanCode ({r} : Set (FreeMonoid α)) ∧
      FreeMonoid.adjanCode ({r} : Set (FreeMonoid α)) =
        SpecialMonoid.relatorMinimalPieces ({r} : Set (FreeMonoid α)) ∧
      Function.Bijective (adjanComputableHom r) ∧
      Group.IsOneRelatorGroup (SpecialMonoid ({r} : Set (FreeMonoid α)))ˣ := by
  have hlal : (FreeMonoid.lallementCode [r] : Set (FreeMonoid α)) =
      FreeMonoid.adjanCode ({r} : Set (FreeMonoid α)) := by
    have hset : ({w : FreeMonoid α | w ∈ [r]} : Set (FreeMonoid α)) = {r} := by
      ext w; simp
    simpa only [hset] using FreeMonoid.lallementCode_eq_adjanCode [r]
  exact ⟨adjanDecompose_eq_minInvertiblePieces r,
    hlal,
    SpecialMonoid.adjan_adjanCode_eq_relatorMinimalPieces r,
    bijective_adjanComputableHom r,
    SpecialMonoid.isOneRelatorGroup_units_of_singleton r⟩

/-- Multi-relator failure of Adjan's overlap algorithm on
`Mon⟨a, b, c, d | ab = 1, cabd = 1, cdd = 1⟩` (`SpecialMonoid.adjanCounterexampleRels`):
the relator set is overlap-free so `adjanCode` equals `adjanCounterexampleRels` and misses that
`c = 1` and `d = 1` are invertible (`cdd ∈ adjanCode \ relatorMinimalPieces`), while `a` and `b`
generate an isomorphic copy of `Semigroup.BicyclicMonoid` and are *not* invertible. -/
theorem adjan_fails_multiRelator_example :
    let R := SpecialMonoid.adjanCounterexampleRels
    let cdd : FreeMonoid (Fin 4) := FreeMonoid.of 2 * FreeMonoid.of 3 * FreeMonoid.of 3
    FreeMonoid.IsOverlapFree R ∧
      FreeMonoid.adjanCode R = R ∧
      cdd ∈ FreeMonoid.adjanCode R \ SpecialMonoid.relatorMinimalPieces R ∧
      FreeMonoid.of (3 : Fin 4) ∉ FreeMonoid.adjanClosure R ∧
      SpecialMonoid.of R 2 = 1 ∧
      SpecialMonoid.of R 3 = 1 ∧
      IsUnit (SpecialMonoid.of R 3) ∧
      ¬ IsUnit (SpecialMonoid.of R 0) ∧
      ¬ IsUnit (SpecialMonoid.of R 1) := by
  dsimp only
  let R := SpecialMonoid.adjanCounterexampleRels
  let cdd : FreeMonoid (Fin 4) := FreeMonoid.of 2 * FreeMonoid.of 3 * FreeMonoid.of 3
  have hcdd_mem : cdd ∈ FreeMonoid.adjanCode R := by
    rw [SpecialMonoid.adjanCounterexample_adjanCode_eq, SpecialMonoid.adjanCounterexampleRels_def]
    simp [cdd]
  have hcdd_not_min : cdd ∉ SpecialMonoid.relatorMinimalPieces R := by
    rw [SpecialMonoid.mem_relatorMinimalPieces_iff]
    rintro ⟨r, _, hmem⟩
    exact SpecialMonoid.adjanCounterexample_not_isMinimalInvertible_cdd
      (FreeMonoid.isMinimalInvertible_of_mem_minInvertiblePieces _ hmem)
  obtain ⟨hc1, hd1⟩ := SpecialMonoid.adjanCounterexample_of_two_eq_one
  obtain ⟨ha, hb⟩ := SpecialMonoid.adjanCounterexample_not_isUnit_zero_and_one
  exact ⟨SpecialMonoid.isOverlapFree_adjanCounterexampleRels,
    SpecialMonoid.adjanCounterexample_adjanCode_eq,
    ⟨hcdd_mem, hcdd_not_min⟩,
    SpecialMonoid.adjanCounterexample_not_mem_adjanClosure.2,
    hc1, hd1, hd1 ▸ isUnit_one, ha, hb⟩

/-! ## 2. Benois Algorithm Setup and Decidable Piece Decomposition -/

/-- Set `Σ = ⋃_{r ∈ Q} (pref(r) ∪ pref(r⁻¹))` of all prefixes of relators in `Q` and their formal
inverses in `FreeMonoid (α × Bool)`. -/
def benoisSigma {α : Type u} (Q : Set (FreeMonoid (α × Bool))) :
    Set (FreeMonoid (α × Bool)) :=
  {p | ∃ r ∈ Q, p.toList <+: r.toList ∨ p.toList <+: (FreeMonoid.wordInv r).toList}

/-- Definitional unfolding of `benoisSigma`. -/
theorem benoisSigma_def {α : Type u} (Q : Set (FreeMonoid (α × Bool))) :
    benoisSigma Q =
      {p | ∃ r ∈ Q, p.toList <+: r.toList ∨ p.toList <+: (FreeMonoid.wordInv r).toList} := by
  rfl

/-- Membership characterization for `benoisSigma`. -/
theorem mem_benoisSigma_iff {α : Type u} {Q : Set (FreeMonoid (α × Bool))}
    {p : FreeMonoid (α × Bool)} :
    p ∈ benoisSigma Q ↔
      ∃ r ∈ Q, p.toList <+: r.toList ∨ p.toList <+: (FreeMonoid.wordInv r).toList := by
  rw [benoisSigma_def]
  rfl

/-- Submonoid `V = red(Σ^*) ≤ FreeGroup α` generated by the free-group images of `benoisSigma Q`. -/
def benoisV {α : Type u} (Q : Set (FreeMonoid (α × Bool))) : Submonoid (FreeGroup α) :=
  Submonoid.closure (FreeMonoid.toFreeGroup '' benoisSigma Q)

/-- Definitional unfolding of `benoisV`. -/
theorem benoisV_def {α : Type u} (Q : Set (FreeMonoid (α × Bool))) :
    benoisV Q = Submonoid.closure (FreeMonoid.toFreeGroup '' benoisSigma Q) := by
  rfl

/-- Membership in `benoisV Q` is equivalent to being the free-group reduction of a word in
`Submonoid.closure (benoisSigma Q)`. -/
theorem mem_benoisV_iff {α : Type u} {Q : Set (FreeMonoid (α × Bool))} {g : FreeGroup α} :
    g ∈ benoisV Q ↔
      ∃ w ∈ Submonoid.closure (benoisSigma Q), FreeMonoid.toFreeGroup w = g := by
  rw [benoisV_def, ← MonoidHom.map_mclosure]
  exact Submonoid.mem_map

/-- Computable finite generator set `Finset (FreeMonoid (α × Bool))` of all prefixes of `r` and
`wordInv r` for a finite list of relators `R`. -/
def benoisSigmaList {α : Type u} [DecidableEq α]
    (R : List (FreeMonoid (α × Bool))) : Finset (FreeMonoid (α × Bool)) :=
  ((R.flatMap fun r ↦
    r.toList.inits ++ (FreeMonoid.wordInv r).toList.inits).toFinset).map
    ⟨FreeMonoid.ofList, fun _ _ h ↦ by simpa using congrArg FreeMonoid.toList h⟩

/-- Definitional unfolding of `benoisSigmaList`. -/
theorem benoisSigmaList_def {α : Type u} [DecidableEq α]
    (R : List (FreeMonoid (α × Bool))) :
    benoisSigmaList R =
      ((R.flatMap fun r ↦
        r.toList.inits ++ (FreeMonoid.wordInv r).toList.inits).toFinset).map
        ⟨FreeMonoid.ofList, fun _ _ h ↦ by simpa using congrArg FreeMonoid.toList h⟩ := by
  rfl

/-- Membership in `benoisSigmaList R` coincides with membership in `benoisSigma {w | w ∈ R}`. -/
@[simp] theorem mem_benoisSigmaList_iff {α : Type u} [DecidableEq α]
    {R : List (FreeMonoid (α × Bool))} {p : FreeMonoid (α × Bool)} :
    p ∈ benoisSigmaList R ↔ p ∈ benoisSigma {w | w ∈ R} := by
  rw [benoisSigmaList_def, Finset.mem_map, mem_benoisSigma_iff]
  constructor
  · rintro ⟨l, hl, rfl⟩
    rw [List.mem_toFinset, List.mem_flatMap] at hl
    rcases hl with ⟨r, hr, hlr⟩
    rw [List.mem_append, List.mem_inits, List.mem_inits] at hlr
    refine ⟨r, hr, ?_⟩
    change (FreeMonoid.ofList l).toList <+: r.toList ∨
      (FreeMonoid.ofList l).toList <+: (FreeMonoid.wordInv r).toList
    rwa [FreeMonoid.toList_ofList]
  · rintro ⟨r, hr, hpref⟩
    refine ⟨p.toList, ?_, FreeMonoid.ofList_toList p⟩
    rw [List.mem_toFinset, List.mem_flatMap]
    exact ⟨r, hr, by rwa [List.mem_append, List.mem_inits, List.mem_inits]⟩

/-- Set coercion of `benoisSigmaList R` equals `benoisSigma {w | w ∈ R}`. -/
@[simp] theorem coe_benoisSigmaList {α : Type u} [DecidableEq α]
    (R : List (FreeMonoid (α × Bool))) :
    (benoisSigmaList R : Set (FreeMonoid (α × Bool))) = benoisSigma {w | w ∈ R} := by
  ext p
  exact mem_benoisSigmaList_iff

/-- Computable Boolean Benois cut test checking `(toFreeGroup p)⁻¹ ∈ benoisV {w | w ∈ R}` via
Benois' finite-state saturation decision procedure on `FreeGroup α`. -/
def isBenoisCut {α : Type u} [DecidableEq α] (R : List (FreeMonoid (α × Bool)))
    (p : FreeMonoid (α × Bool)) : Bool :=
  FreeGroup.decideMemSubmonoidClosure ((benoisSigmaList R).image FreeMonoid.toFreeGroup)
    (FreeMonoid.toFreeGroup p)⁻¹

/-- Definitional unfolding of `isBenoisCut`. -/
theorem isBenoisCut_def {α : Type u} [DecidableEq α] (R : List (FreeMonoid (α × Bool)))
    (p : FreeMonoid (α × Bool)) :
    isBenoisCut R p =
      FreeGroup.decideMemSubmonoidClosure ((benoisSigmaList R).image FreeMonoid.toFreeGroup)
        (FreeMonoid.toFreeGroup p)⁻¹ := by
  rfl

/-- `isBenoisCut R p` evaluates to `true` iff `(toFreeGroup p)⁻¹ ∈ benoisV {w | w ∈ R}`. -/
@[simp] theorem isBenoisCut_eq_true_iff {α : Type u} [DecidableEq α]
    (R : List (FreeMonoid (α × Bool))) (p : FreeMonoid (α × Bool)) :
    isBenoisCut R p = true ↔ (FreeMonoid.toFreeGroup p)⁻¹ ∈ benoisV {w | w ∈ R} := by
  rw [isBenoisCut_def, FreeGroup.decideMemSubmonoidClosure_eq_true_iff, Finset.coe_image,
    coe_benoisSigmaList, benoisV_def]

private def splitAtCuts {β : Type*} (cut : List β → Bool) :
    List β → List β → List (List β)
  | [], [] => []
  | cur, [] => [cur]
  | cur, x :: xs =>
    let cur' := cur ++ [x]
    if !xs.isEmpty && cut cur' then
      cur' :: splitAtCuts (fun p ↦ cut (cur' ++ p)) [] xs
    else
      splitAtCuts cut cur' xs

private lemma splitAtCuts_flatten {β : Type*} (cut : List β → Bool) (cur rem : List β) :
    (splitAtCuts cut cur rem).flatten = cur ++ rem := by
  induction rem generalizing cut cur with
  | nil =>
    cases cur <;> simp [splitAtCuts]
  | cons x xs ih =>
    simp only [splitAtCuts]
    split_ifs
    · simp [ih, List.append_assoc]
    · simpa [List.append_assoc] using ih cut (cur ++ [x])

private lemma splitAtCuts_mem_ne_nil {β : Type*} (cut : List β → Bool) (cur rem : List β) :
    ∀ u ∈ splitAtCuts cut cur rem, u ≠ [] := by
  induction rem generalizing cut cur with
  | nil =>
    cases cur with
    | nil => simp [splitAtCuts]
    | cons y ys =>
      intro u hu
      simp only [splitAtCuts, List.mem_singleton] at hu
      rw [hu]
      exact List.cons_ne_nil y ys
  | cons x xs ih =>
    intro u hu
    simp only [splitAtCuts] at hu
    split_ifs at hu
    · simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · simp
      · exact ih _ [] u hu
    · exact ih cut (cur ++ [x]) u hu

private lemma splitAtCuts_ne_nil_of_rem_ne_nil {β : Type*} (cut : List β → Bool)
    (cur rem : List β) (hrem : rem ≠ []) :
    splitAtCuts cut cur rem ≠ [] := by
  intro hnil
  have hflat := splitAtCuts_flatten cut cur rem
  rw [hnil, List.flatten_nil] at hflat
  have hlen := congrArg List.length hflat
  simp only [List.length_nil, List.length_append] at hlen
  exact hrem (List.length_eq_zero_iff.mp (by omega))

private lemma splitAtCuts_proper_prefix_iff {β : Type*} (cut : List β → Bool) (cur rem : List β)
    (hcur : ∀ q : List β, q <+: cur → q ≠ [] → cut q = false)
    {p : List β} (hp_pref : p <+: cur ++ rem) (hp_ne : p ≠ []) (hp_lt : p ≠ cur ++ rem) :
    cut p = true ↔
      ∃ L₁ L₂ : List (List β),
        splitAtCuts cut cur rem = L₁ ++ L₂ ∧ L₁ ≠ [] ∧ L₂ ≠ [] ∧ L₁.flatten = p := by
  induction rem generalizing cut cur p with
  | nil =>
    rw [List.append_nil] at hp_pref hp_lt
    have hfalse : cut p = false := hcur p hp_pref hp_ne
    rw [hfalse]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨L₁, L₂, hsplit, hL₁, hL₂, _⟩
    cases cur with
    | nil =>
      simp only [splitAtCuts] at hsplit
      exact hL₁ (List.append_eq_nil_iff.mp hsplit.symm).1
    | cons y ys =>
      simp only [splitAtCuts] at hsplit
      have hlen := congrArg List.length hsplit
      simp only [List.length_singleton, List.length_append] at hlen
      have h1 : 0 < L₁.length := List.length_pos_iff.mpr hL₁
      have h2 : 0 < L₂.length := List.length_pos_iff.mpr hL₂
      omega
  | cons x xs ih =>
    let cur' := cur ++ [x]
    have hp_pref' : p <+: cur' ++ xs := by simpa [cur', List.append_assoc] using hp_pref
    have hp_lt' : p ≠ cur' ++ xs := by simpa [cur', List.append_assoc] using hp_lt
    simp only [splitAtCuts]
    split_ifs with hcond
    · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hcond
      obtain ⟨hxs_ne, hcut_cur'⟩ := hcond
      rcases Nat.lt_trichotomy p.length cur'.length with hlt | heq | hgt
      · have hp_le_cur : p.length ≤ cur.length := by
          simp only [cur', List.length_append, List.length_singleton] at hlt
          omega
        have hp_cur : p <+: cur := by
          rcases hp_pref with ⟨t, ht⟩
          have htake := congrArg (List.take p.length) ht
          rw [List.take_left, List.take_append_of_le_length hp_le_cur] at htake
          exact htake ▸ List.take_prefix p.length cur
        rw [hcur p hp_cur hp_ne]
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨L₁, L₂, hsplit, hL₁, _, hflat⟩
        cases L₁ with
        | nil => exact hL₁ rfl
        | cons u us =>
          have hu : u = cur' := (List.cons.inj hsplit).1.symm
          subst hu
          simp only [List.flatten_cons] at hflat
          have hlen := congrArg List.length hflat
          simp only [List.length_append] at hlen
          omega
      · have hp_eq_cur' : p = cur' := by
          rcases hp_pref' with ⟨t, ht⟩
          have htake := congrArg (List.take p.length) ht
          rw [List.take_left, heq, List.take_left] at htake
          exact htake
        subst hp_eq_cur'
        rw [hcut_cur']
        simp only [true_iff]
        refine ⟨[cur'], splitAtCuts (fun q ↦ cut (cur' ++ q)) [] xs, rfl,
          List.cons_ne_nil _ _,
          splitAtCuts_ne_nil_of_rem_ne_nil _ [] xs hxs_ne, by simp⟩
      · rcases hp_pref' with ⟨t, ht⟩
        have hdrop := congrArg (List.drop cur'.length) ht
        rw [List.drop_left, List.drop_append_of_le_length (Nat.le_of_lt hgt)] at hdrop
        let p' := p.drop cur'.length
        have hp_decomp : p = cur' ++ p' := by
          have htake := congrArg (List.take cur'.length) ht
          rw [List.take_left, List.take_append_of_le_length (Nat.le_of_lt hgt)] at htake
          calc p = p.take cur'.length ++ p.drop cur'.length := (List.take_append_drop _ _).symm
            _ = cur' ++ p' := by rw [htake]
        have hp'_ne : p' ≠ [] := by
          intro hnil
          rw [hnil, List.append_nil] at hp_decomp
          have hlen := congrArg List.length hp_decomp
          omega
        have hp'_pref : p' <+: xs := ⟨t, hdrop⟩
        have hp'_lt : p' ≠ xs := by
          intro heq'
          exact hp_lt' (by rw [hp_decomp, heq'])
        have hvac : ∀ q : List β, q <+: ([] : List β) → q ≠ [] → cut (cur' ++ q) = false := by
          intro q hq hq_ne
          exact False.elim (hq_ne (List.prefix_nil.mp hq))
        have hrec := ih (fun q ↦ cut (cur' ++ q)) [] hvac
          (by simpa using hp'_pref) hp'_ne (by simpa using hp'_lt)
        rw [hp_decomp, hrec]
        constructor
        · rintro ⟨L₁', L₂', hsplit', hL₁', hL₂', hflat'⟩
          exact ⟨cur' :: L₁', L₂', by rw [hsplit', List.cons_append],
            List.cons_ne_nil _ _, hL₂', by simp [hflat']⟩
        · rintro ⟨L₁, L₂, hsplit, hL₁, hL₂, hflat⟩
          cases L₁ with
          | nil => exact False.elim (hL₁ rfl)
          | cons u us =>
            obtain ⟨rfl, htail⟩ := List.cons.inj hsplit
            simp only [List.flatten_cons] at hflat
            have hus_flat : us.flatten = p' := List.append_cancel_left hflat
            have hus_ne : us ≠ [] := by
              intro hnil
              rw [hnil, List.flatten_nil] at hus_flat
              exact hp'_ne hus_flat.symm
            exact ⟨us, L₂, htail, hus_ne, hL₂, hus_flat⟩
    · rcases xs with _ | ⟨x₂, xs₂⟩
      · rw [List.append_nil] at hp_pref' hp_lt'
        have hp_le_cur : p.length ≤ cur.length := by
          rcases hp_pref' with ⟨t, ht⟩
          have hlen := congrArg List.length ht
          simp only [cur', List.length_append, List.length_singleton] at hlen
          by_cases ht0 : t = []
          · subst ht0
            rw [List.append_nil] at ht
            exact False.elim (hp_lt' ht)
          · have ht_pos : 0 < t.length := List.length_pos_iff.mpr ht0
            omega
        have hp_cur : p <+: cur := by
          rcases hp_pref with ⟨t, ht⟩
          have htake := congrArg (List.take p.length) ht
          rw [List.take_left, List.take_append_of_le_length hp_le_cur] at htake
          exact htake ▸ List.take_prefix p.length cur
        rw [hcur p hp_cur hp_ne]
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨L₁, L₂, hsplit, hL₁, hL₂, _⟩
        have hcur'_ne : cur ++ [x] ≠ [] := by simp
        cases hce : cur ++ [x] with
        | nil => exact hcur'_ne hce
        | cons y ys =>
          simp only [hce, splitAtCuts] at hsplit
          have hlen := congrArg List.length hsplit
          simp only [List.length_singleton, List.length_append] at hlen
          have h1 : 0 < L₁.length := List.length_pos_iff.mpr hL₁
          have h2 : 0 < L₂.length := List.length_pos_iff.mpr hL₂
          omega
      · have hcut_false : cut cur' = false := by
          cases hc : cut cur'
          · rfl
          · exfalso
            apply hcond
            simp [cur', hc]
        have hcur' : ∀ q : List β, q <+: cur' → q ≠ [] → cut q = false := by
          intro q hq hq_ne
          rcases hq with ⟨t, ht⟩
          by_cases ht0 : t = []
          · subst ht0
            rw [List.append_nil] at ht
            rw [ht]
            exact hcut_false
          · have hq_le : q.length ≤ cur.length := by
              have hlen := congrArg List.length ht
              have ht_pos : 0 < t.length := List.length_pos_iff.mpr ht0
              simp only [cur', List.length_append, List.length_singleton] at hlen
              omega
            have hq_cur : q <+: cur := by
              have htake := congrArg (List.take q.length) ht
              rw [List.take_left, List.take_append_of_le_length hq_le] at htake
              exact htake ▸ List.take_prefix q.length cur
            exact hcur q hq_cur hq_ne
        exact ih cut cur' hcur' hp_pref' hp_ne hp_lt'

/-- Computable Benois decomposition of a word `r` with respect to a finite relator list `R`,
reading `r` from left to right and cutting at every nonempty proper prefix `p` with
`(toFreeGroup p)⁻¹ ∈ benoisV {w | w ∈ R}` (and ending at `r` when `r ≠ 1`). -/
def benoisDecompose {α : Type u} [DecidableEq α] (R : List (FreeMonoid (α × Bool)))
    (r : FreeMonoid (α × Bool)) : List (FreeMonoid (α × Bool)) :=
  (splitAtCuts (fun l ↦ isBenoisCut R (FreeMonoid.ofList l)) [] r.toList).map FreeMonoid.ofList

private lemma benoisDecompose_def {α : Type u} [DecidableEq α] (R : List (FreeMonoid (α × Bool)))
    (r : FreeMonoid (α × Bool)) :
    benoisDecompose R r =
      (splitAtCuts (fun l ↦ isBenoisCut R (FreeMonoid.ofList l)) [] r.toList).map
        FreeMonoid.ofList :=
  rfl

/-- `benoisDecompose R 1` is the empty list. -/
@[simp] theorem benoisDecompose_one {α : Type u} [DecidableEq α]
    (R : List (FreeMonoid (α × Bool))) :
    benoisDecompose R 1 = [] := by
  rw [benoisDecompose_def]
  rfl

private lemma prod_map_ofList {β : Type*} (L : List (List β)) :
    (L.map FreeMonoid.ofList).prod = FreeMonoid.ofList L.flatten := by
  induction L with
  | nil => rfl
  | cons u us ih =>
    rw [List.map_cons, List.prod_cons, ih, List.flatten_cons]
    exact FreeMonoid.ext (by simp [FreeMonoid.toList_mul])

/-- Every piece produced by `benoisDecompose R r` is nonempty (`≠ 1`). -/
theorem ne_one_of_mem_benoisDecompose {α : Type u} [DecidableEq α]
    {R : List (FreeMonoid (α × Bool))} {r u : FreeMonoid (α × Bool)}
    (hu : u ∈ benoisDecompose R r) : u ≠ 1 := by
  rw [benoisDecompose_def, List.mem_map] at hu
  rcases hu with ⟨l, hl, rfl⟩
  intro h1
  exact splitAtCuts_mem_ne_nil _ [] r.toList l hl (by simpa using congrArg FreeMonoid.toList h1)

/-- The Benois pieces multiply back to the input word `r`: `(benoisDecompose R r).prod = r`. -/
@[simp] theorem benoisDecompose_prod {α : Type u} [DecidableEq α]
    (R : List (FreeMonoid (α × Bool))) (r : FreeMonoid (α × Bool)) :
    (benoisDecompose R r).prod = r := by
  rw [benoisDecompose_def, prod_map_ofList, splitAtCuts_flatten, List.nil_append,
    FreeMonoid.ofList_toList]

/-- Proper-prefix marking characterization for `benoisDecompose R r`: a nonempty proper prefix `p`
of `r` satisfies `(toFreeGroup p)⁻¹ ∈ benoisV {w | w ∈ R}` if and only if `p` is the product of a
nonempty prefix of `benoisDecompose R r`. -/
theorem benoisDecompose_proper_prefix_iff {α : Type u} [DecidableEq α]
    (R : List (FreeMonoid (α × Bool))) {r p : FreeMonoid (α × Bool)}
    (hp_pref : p.toList <+: r.toList) (hp_ne : p ≠ 1) (hp_lt : p ≠ r) :
    (FreeMonoid.toFreeGroup p)⁻¹ ∈ benoisV {w | w ∈ R} ↔
      ∃ L₁ L₂ : List (FreeMonoid (α × Bool)),
        benoisDecompose R r = L₁ ++ L₂ ∧ L₁ ≠ [] ∧ L₁.prod = p := by
  rw [← isBenoisCut_eq_true_iff]
  let cut : List (α × Bool) → Bool := fun l ↦ isBenoisCut R (FreeMonoid.ofList l)
  have hcut_p : isBenoisCut R p = cut p.toList := by
    simp [cut, FreeMonoid.ofList_toList]
  rw [hcut_p]
  have hvac : ∀ q : List (α × Bool), q <+: ([] : List (α × Bool)) → q ≠ [] → cut q = false := by
    intro q hq hq_ne
    exact False.elim (hq_ne (List.prefix_nil.mp hq))
  have hp_list_ne : p.toList ≠ [] := fun h ↦ hp_ne (FreeMonoid.ext h)
  have hp_list_lt : p.toList ≠ [] ++ r.toList := fun h ↦ hp_lt (FreeMonoid.ext h)
  rw [splitAtCuts_proper_prefix_iff cut [] r.toList hvac (by simpa using hp_pref)
    hp_list_ne hp_list_lt]
  constructor
  · rintro ⟨M₁, M₂, hsplit, hM₁, _, hflat⟩
    refine ⟨M₁.map FreeMonoid.ofList, M₂.map FreeMonoid.ofList, ?_, ?_, ?_⟩
    · rw [benoisDecompose_def, hsplit, List.map_append]
    · simpa using hM₁
    · rw [prod_map_ofList, hflat, FreeMonoid.ofList_toList]
  · rintro ⟨L₁, L₂, hsplit, hL₁, hprod⟩
    let S := splitAtCuts cut [] r.toList
    have hmap : S.map FreeMonoid.ofList = L₁ ++ L₂ := by
      rwa [benoisDecompose_def] at hsplit
    let M₁ := S.take L₁.length
    let M₂ := S.drop L₁.length
    have hS : S = M₁ ++ M₂ := (List.take_append_drop L₁.length S).symm
    have hlen_le : L₁.length ≤ S.length := by
      have hlen := congrArg List.length hmap
      simp only [List.length_map, List.length_append] at hlen
      omega
    have hM₁_map : M₁.map FreeMonoid.ofList = L₁ := by
      have htake := congrArg (List.take L₁.length) hmap
      rw [← List.map_take, List.take_left] at htake
      exact htake
    have hM₂_map : M₂.map FreeMonoid.ofList = L₂ := by
      have hdrop := congrArg (List.drop L₁.length) hmap
      rw [← List.map_drop, List.drop_left] at hdrop
      exact hdrop
    have hM₁_ne : M₁ ≠ [] := by
      intro hnil
      rw [hnil, List.map_nil] at hM₁_map
      exact hL₁ hM₁_map.symm
    have hM₂_ne : M₂ ≠ [] := by
      intro hnil
      rw [hnil, List.map_nil] at hM₂_map
      subst hM₂_map
      rw [List.append_nil] at hsplit
      rw [← hsplit, benoisDecompose_prod] at hprod
      exact hp_lt hprod.symm
    have hflat : M₁.flatten = p.toList := by
      have hp1 : (M₁.map FreeMonoid.ofList).prod = p := by rw [hM₁_map, hprod]
      rw [prod_map_ofList] at hp1
      simpa using congrArg FreeMonoid.toList hp1
    exact ⟨M₁, M₂, hS, hM₁_ne, hM₂_ne, hflat⟩

/-- Full prefix marking characterization for a relator `r ∈ R`: for *every* nonempty prefix `p` of
`r` (including `p = r`), `(toFreeGroup p)⁻¹ ∈ benoisV {w | w ∈ R}` holds if and only if `p` is the
product of a nonempty prefix `L₁` of `benoisDecompose R r`. -/
theorem benoisDecompose_prefix_iff {α : Type u} [DecidableEq α]
    {R : List (FreeMonoid (α × Bool))} {r p : FreeMonoid (α × Bool)}
    (hr : r ∈ R) (hp_pref : p.toList <+: r.toList) (hp_ne : p ≠ 1) :
    (FreeMonoid.toFreeGroup p)⁻¹ ∈ benoisV {w | w ∈ R} ↔
      ∃ L₁ L₂ : List (FreeMonoid (α × Bool)),
        benoisDecompose R r = L₁ ++ L₂ ∧ L₁ ≠ [] ∧ L₁.prod = p := by
  by_cases hp_eq : p = r
  · subst hp_eq
    have hrinv_sigma : FreeMonoid.wordInv p ∈ benoisSigma {w | w ∈ R} :=
      ⟨p, hr, Or.inr (List.prefix_refl _)⟩
    have hrinv_V : (FreeMonoid.toFreeGroup p)⁻¹ ∈ benoisV {w | w ∈ R} := by
      rw [← FreeMonoid.toFreeGroup_wordInv, benoisV_def]
      exact Submonoid.subset_closure ⟨FreeMonoid.wordInv p, hrinv_sigma, rfl⟩
    rw [iff_true_intro hrinv_V, true_iff]
    have hdec_ne : benoisDecompose R p ≠ [] := by
      intro hnil
      have hprod := benoisDecompose_prod R p
      rw [hnil, List.prod_nil] at hprod
      exact hp_ne hprod.symm
    exact ⟨benoisDecompose R p, [], (List.append_nil _).symm, hdec_ne, benoisDecompose_prod R p⟩
  · exact benoisDecompose_proper_prefix_iff R hp_pref hp_ne hp_eq

/-! ### Soundness of Benois Pieces and Decidability -/

/-- Every word in `benoisSigma Q` maps into `Monoid.rightUnitSubmonoid (SpecialInverseMonoid Q)`. -/
theorem mk_mem_rightUnits_of_mem_benoisSigma {α : Type u} {Q : Set (FreeMonoid (α × Bool))}
    {w : FreeMonoid (α × Bool)} (hw : w ∈ benoisSigma Q) :
    SpecialInverseMonoid.mkWord Q w ∈ Monoid.rightUnitSubmonoid (SpecialInverseMonoid Q) := by
  rcases hw with ⟨r, hr, hpref | hpref⟩
  · rcases hpref with ⟨t, ht⟩
    have hr_eq : r = w * FreeMonoid.ofList t :=
      FreeMonoid.ext (by simpa [FreeMonoid.toList_mul] using ht.symm)
    refine Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr
      ⟨SpecialInverseMonoid.mkWord Q (FreeMonoid.ofList t), ?_⟩
    rw [← map_mul, ← hr_eq, SpecialInverseMonoid.mkWord_eq_one_of_mem _ hr]
  · rcases hpref with ⟨t, ht⟩
    have hr_eq : FreeMonoid.wordInv r = w * FreeMonoid.ofList t :=
      FreeMonoid.ext (by simpa [FreeMonoid.toList_mul] using ht.symm)
    refine Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr
      ⟨SpecialInverseMonoid.mkWord Q (FreeMonoid.ofList t), ?_⟩
    rw [← map_mul, ← hr_eq, SpecialInverseMonoid.mkWord_wordInv,
      SpecialInverseMonoid.mkWord_eq_one_of_mem _ hr, star_one]

/-- Every word in `Submonoid.closure (benoisSigma Q)` represents a right-invertible element of
`SpecialInverseMonoid Q`. -/
theorem mk_mem_rightUnits_of_mem_closure_benoisSigma {α : Type u}
    {Q : Set (FreeMonoid (α × Bool))} {w : FreeMonoid (α × Bool)}
    (hw : w ∈ Submonoid.closure (benoisSigma Q)) :
    SpecialInverseMonoid.mkWord Q w ∈ Monoid.rightUnitSubmonoid (SpecialInverseMonoid Q) := by
  have hle : Submonoid.closure (benoisSigma Q) ≤
      (Monoid.rightUnitSubmonoid (SpecialInverseMonoid Q)).comap (SpecialInverseMonoid.mkWord Q) :=
    Submonoid.closure_le.mpr fun _ hu ↦ mk_mem_rightUnits_of_mem_benoisSigma hu
  exact hle hw

private lemma mk_freeGroupToWord_mem_rightUnits_of_mem_benoisV {α : Type u} [DecidableEq α]
    {Q : Set (FreeMonoid (α × Bool))} {g : FreeGroup α} (hg : g ∈ benoisV Q) :
    SpecialInverseMonoid.mkWord Q (freeGroupToWord g) ∈
      Monoid.rightUnitSubmonoid (SpecialInverseMonoid Q) := by
  obtain ⟨w, hw, rfl⟩ := mem_benoisV_iff.mp hg
  have hw_right := mk_mem_rightUnits_of_mem_closure_benoisSigma hw
  rw [← redWord_def, mk_redWord_eq_of_mem_rightUnits hw_right]
  exact hw_right

/-- Every prefix `p` of a relator `r ∈ Q` satisfying `(toFreeGroup p)⁻¹ ∈ benoisV Q` represents an
invertible element (two-sided unit) of `SpecialInverseMonoid Q`. -/
theorem isUnit_mk_of_prefix_of_inv_mem_benoisV {α : Type u} {Q : Set (FreeMonoid (α × Bool))}
    {r p : FreeMonoid (α × Bool)} (hr : r ∈ Q) (hp_pref : p.toList <+: r.toList)
    (hpV : (FreeMonoid.toFreeGroup p)⁻¹ ∈ benoisV Q) :
    IsUnit (SpecialInverseMonoid.mkWord Q p) := by
  classical
  have hp_right : SpecialInverseMonoid.mkWord Q p ∈
      Monoid.rightUnitSubmonoid (SpecialInverseMonoid Q) :=
    mk_mem_rightUnits_of_mem_benoisSigma ⟨r, hr, Or.inl hp_pref⟩
  have hred_p : SpecialInverseMonoid.mkWord Q (redWord p) = SpecialInverseMonoid.mkWord Q p :=
    mk_redWord_eq_of_mem_rightUnits hp_right
  have hisRed_red : FreeGroup.IsReduced (redWord p).toList := by
    rw [redWord_def, toList_freeGroupToWord]
    exact FreeGroup.isReduced_toWord
  have hisRed_inv : FreeGroup.IsReduced (FreeMonoid.wordInv (redWord p)).toList := by
    rw [← FreeMonoid.isRewriteIrreducible_freeGroupCancelRel_iff,
      FreeMonoid.isRewriteIrreducible_freeGroupCancelRel_wordInv_iff,
      FreeMonoid.isRewriteIrreducible_freeGroupCancelRel_iff]
    exact hisRed_red
  have hinv_word : FreeMonoid.wordInv (redWord p) =
      freeGroupToWord (FreeMonoid.toFreeGroup p)⁻¹ := by
    calc FreeMonoid.wordInv (redWord p)
        = redWord (FreeMonoid.wordInv (redWord p)) :=
          (redWord_eq_self_of_isReduced hisRed_inv).symm
      _ = freeGroupToWord (FreeMonoid.toFreeGroup p)⁻¹ := by
          rw [redWord_def, FreeMonoid.toFreeGroup_wordInv, toFreeGroup_redWord]
  have hstar_eq : star (SpecialInverseMonoid.mkWord Q p) =
      SpecialInverseMonoid.mkWord Q (freeGroupToWord (FreeMonoid.toFreeGroup p)⁻¹) := by
    rw [← hred_p, ← SpecialInverseMonoid.mkWord_wordInv, hinv_word]
  have hstar_right : star (SpecialInverseMonoid.mkWord Q p) ∈
      Monoid.rightUnitSubmonoid (SpecialInverseMonoid Q) := by
    rw [hstar_eq]
    exact mk_freeGroupToWord_mem_rightUnits_of_mem_benoisV hpV
  have hmul_right : SpecialInverseMonoid.mkWord Q p * star (SpecialInverseMonoid.mkWord Q p) = 1 :=
    Monoid.mem_rightUnitSubmonoid_iff_mul_star_eq_one.mp hp_right
  have hmul_left :
      star (SpecialInverseMonoid.mkWord Q p) * SpecialInverseMonoid.mkWord Q p = 1 := by
    simpa only [star_star] using
      Monoid.mem_rightUnitSubmonoid_iff_mul_star_eq_one.mp hstar_right
  exact
    ⟨⟨SpecialInverseMonoid.mkWord Q p, star (SpecialInverseMonoid.mkWord Q p),
        hmul_right, hmul_left⟩,
      rfl⟩

/-- Any decomposition `L` of a relator `r ∈ Q` (`L.prod = r`) whose nonempty proper prefix products
all satisfy `(toFreeGroup p)⁻¹ ∈ benoisV Q` consists entirely of invertible pieces in
`SpecialInverseMonoid Q`. -/
theorem benois_pieces_isUnit {α : Type u} {Q : Set (FreeMonoid (α × Bool))}
    {r : FreeMonoid (α × Bool)} (hr : r ∈ Q) {L : List (FreeMonoid (α × Bool))}
    (hprod : L.prod = r)
    (hcuts : ∀ L₁ L₂ : List (FreeMonoid (α × Bool)),
      L = L₁ ++ L₂ → L₁ ≠ [] → L₂ ≠ [] → (FreeMonoid.toFreeGroup L₁.prod)⁻¹ ∈ benoisV Q)
    {u : FreeMonoid (α × Bool)} (hu : u ∈ L) :
    IsUnit (SpecialInverseMonoid.mkWord Q u) := by
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hu
  have hpref_unit : ∀ A B : List (FreeMonoid (α × Bool)),
      L₁ ++ u :: L₂ = A ++ B → IsUnit (SpecialInverseMonoid.mkWord Q A.prod) := by
    intro A B hAB
    by_cases hA : A = []
    · subst hA
      simp
    · by_cases hB : B = []
      · subst hB
        rw [List.append_nil] at hAB
        rw [← hAB, hprod, SpecialInverseMonoid.mkWord_eq_one_of_mem _ hr]
        exact isUnit_one
      · have hApref : A.prod.toList <+: r.toList := by
          refine ⟨B.prod.toList, ?_⟩
          rw [← FreeMonoid.toList_mul, ← List.prod_append, ← hAB, hprod]
        exact isUnit_mk_of_prefix_of_inv_mem_benoisV hr hApref (hcuts A B hAB hA hB)
  have huL₁ : IsUnit (SpecialInverseMonoid.mkWord Q L₁.prod) :=
    hpref_unit L₁ (u :: L₂) rfl
  have huL₁u : IsUnit (SpecialInverseMonoid.mkWord Q (L₁ ++ [u]).prod) :=
    hpref_unit (L₁ ++ [u]) L₂ (by simp)
  rw [List.prod_append, List.prod_singleton, map_mul] at huL₁u
  rcases huL₁ with ⟨v, hv⟩
  rcases huL₁u with ⟨w, hw⟩
  have hu_eq : SpecialInverseMonoid.mkWord Q u = ↑(v⁻¹ * w) := by
    calc SpecialInverseMonoid.mkWord Q u
        = ↑v⁻¹ * (↑v * SpecialInverseMonoid.mkWord Q u) := by simp
      _ = ↑v⁻¹ * ↑w := by rw [hv, hw]
      _ = ↑(v⁻¹ * w) := by simp
  rw [hu_eq]
  exact Units.isUnit _

/-- Every piece computed by `benoisDecompose R r` for `r ∈ R` represents a unit in
`SpecialInverseMonoid {w | w ∈ R}`. -/
theorem benoisDecompose_isUnit {α : Type u} [DecidableEq α]
    {R : List (FreeMonoid (α × Bool))} {r u : FreeMonoid (α × Bool)}
    (hr : r ∈ R) (hu : u ∈ benoisDecompose R r) :
    IsUnit (SpecialInverseMonoid.mkWord {w | w ∈ R} u) := by
  refine benois_pieces_isUnit hr (benoisDecompose_prod R r) (fun L₁ L₂ hsplit hL₁ hL₂ ↦ ?_) hu
  cases L₁ with
  | nil => exact False.elim (hL₁ rfl)
  | cons a as =>
    cases L₂ with
    | nil => exact False.elim (hL₂ rfl)
    | cons b bs =>
      have ha_mem : a ∈ benoisDecompose R r := by
        rw [hsplit]
        exact List.mem_append_left _ List.mem_cons_self
      have hb_mem : b ∈ benoisDecompose R r := by
        rw [hsplit]
        exact List.mem_append_right _ List.mem_cons_self
      have ha_ne : a ≠ 1 := ne_one_of_mem_benoisDecompose ha_mem
      have hb_ne : b ≠ 1 := ne_one_of_mem_benoisDecompose hb_mem
      have hL₁_ne : (a :: as).prod ≠ 1 := by
        intro h1
        have hlen := congrArg (fun w : FreeMonoid (α × Bool) ↦ w.toList.length) h1
        simp only [List.prod_cons, FreeMonoid.toList_mul, List.length_append,
          FreeMonoid.toList_one, List.length_nil] at hlen
        exact ha_ne (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)))
      have hL₁_lt : (a :: as).prod ≠ r := by
        intro heq
        have hprod := benoisDecompose_prod R r
        rw [hsplit, List.prod_append, heq] at hprod
        have hlen := congrArg (fun w : FreeMonoid (α × Bool) ↦ w.toList.length) hprod
        simp only [List.prod_cons, FreeMonoid.toList_mul, List.length_append] at hlen
        exact hb_ne (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)))
      have hL₁_pref : (a :: as).prod.toList <+: r.toList := by
        refine ⟨(b :: bs).prod.toList, ?_⟩
        rw [← FreeMonoid.toList_mul, ← List.prod_append, ← hsplit, benoisDecompose_prod]
      exact (benoisDecompose_proper_prefix_iff R hL₁_pref hL₁_ne hL₁_lt).mpr
        ⟨a :: as, b :: bs, hsplit, List.cons_ne_nil _ _, rfl⟩

/-- Canonical `PieceFactorisation` produced by `benoisDecompose R` on a finite list of relators
`R : List (FreeMonoid (α × Bool))`. -/
@[expose] def benoisPieceFactorisation {α : Type u} [DecidableEq α]
    (R : List (FreeMonoid (α × Bool))) : PieceFactorisation α (Fin R.length) where
  rel i := R[i]
  pieces i := benoisDecompose R R[i]
  prod_eq i := benoisDecompose_prod R R[i]
  isUnit_piece i {_} hp := by
    have hset : Set.range (fun j : Fin R.length ↦ R[j]) = {w | w ∈ R} := by
      ext w
      simp [List.mem_iff_getElem, Fin.exists_iff]
    rw [hset]
    exact benoisDecompose_isUnit (List.getElem_mem _) hp

/-- Relator projection of `benoisPieceFactorisation R`. -/
@[simp] theorem benoisPieceFactorisation_rel {α : Type u} [DecidableEq α]
    (R : List (FreeMonoid (α × Bool))) (i : Fin R.length) :
    (benoisPieceFactorisation R).rel i = R[i] :=
  rfl

/-- Piece-list projection of `benoisPieceFactorisation R`. -/
@[simp] theorem benoisPieceFactorisation_pieces {α : Type u} [DecidableEq α]
    (R : List (FreeMonoid (α × Bool))) (i : Fin R.length) :
    (benoisPieceFactorisation R).pieces i = benoisDecompose R R[i] :=
  rfl

/-- Computable decidability of `g ∈ benoisV {w | w ∈ R}` for any finite presentation `R`, obtained
from Benois' theorem on finitely generated submonoids of `FreeGroup α`. -/
@[instance_reducible]
def decidableMemBenoisV {α : Type u} [DecidableEq α]
    (R : List (FreeMonoid (α × Bool))) :
    DecidablePred (· ∈ benoisV {w | w ∈ R}) :=
  fun g ↦ decidable_of_iff
    (FreeGroup.decideMemSubmonoidClosure ((benoisSigmaList R).image FreeMonoid.toFreeGroup) g =
      true)
    (by rw [FreeGroup.decideMemSubmonoidClosure_eq_true_iff, Finset.coe_image,
      coe_benoisSigmaList, benoisV_def])

/-- Combined specification of the computable Benois decomposition `benoisDecompose R r` for
`r ∈ R`: it multiplies to `r`, marks every nonempty prefix `p` satisfying
`(toFreeGroup p)⁻¹ ∈ benoisV {w | w ∈ R}`, and decomposes `r` into nonempty invertible pieces in
`SpecialInverseMonoid {w | w ∈ R}`. -/
theorem benoisDecompose_spec {α : Type u} [DecidableEq α]
    (R : List (FreeMonoid (α × Bool))) {r : FreeMonoid (α × Bool)} (hr : r ∈ R) :
    (benoisDecompose R r).prod = r ∧
      (∀ u ∈ benoisDecompose R r,
        u ≠ 1 ∧ IsUnit (SpecialInverseMonoid.mkWord {w | w ∈ R} u)) ∧
      (∀ p : FreeMonoid (α × Bool), p.toList <+: r.toList → p ≠ 1 →
        ((FreeMonoid.toFreeGroup p)⁻¹ ∈ benoisV {w | w ∈ R} ↔
          ∃ L₁ L₂ : List (FreeMonoid (α × Bool)),
            benoisDecompose R r = L₁ ++ L₂ ∧ L₁ ≠ [] ∧ L₁.prod = p)) :=
  ⟨benoisDecompose_prod R r,
    fun _ hu ↦ ⟨ne_one_of_mem_benoisDecompose hu, benoisDecompose_isUnit hr hu⟩,
    fun _ hp_pref hp_ne ↦ benoisDecompose_prefix_iff hr hp_pref hp_ne⟩

end Papers.arxiv_2103_02995
end
