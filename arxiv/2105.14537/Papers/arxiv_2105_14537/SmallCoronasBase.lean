module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shai Haran,
"Meditations on the Farey Fractal", arXiv:2105.14537 (v2),
https://arxiv.org/abs/2105.14537. Original paper copyright (c) 2021 Shai Haran,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2105_14537.CoronaOperators

/-!
# Enumerable DNA Codes, Degree Enumeration, and Small-Corona Checkers

Pure computable DNA enumeration (`enumByDeg`), finite equivalence `coronaDegEquivCode`, and
boundary-path checkers supporting `Papers.arxiv_2105_14537.SmallCoronas` for
Shai Haran, *Meditations on the Farey Fractal* (`arXiv:2105.14537v2`), proved under standard Lean
axioms.

## Main declarations

- `SmallCoronas.IntVec`, `SmallCoronas.DNACode`, `SmallCoronas.evalCodePath`,
  `SmallCoronas.enumByDeg`, `SmallCoronas.evalDNA_codeToDNA_vertexList`,
  `SmallCoronas.coronaDegEquivCode`, `SmallCoronas.enumCodeEquivCoronaDeg`,
  `SmallCoronas.fintypeCoronaDeg`, `SmallCoronas.isMaxIdx`, `SmallCoronas.isClosedMaxIdx`,
  `SmallCoronas.isOpenEdgeIdx`, `SmallCoronas.openEdgeCount`, `SmallCoronas.hZeroPath`,
  `SmallCoronas.hOnePath`, `SmallCoronas.commutesOffDiagPath`.
-/

public section

namespace Papers.arxiv_2105_14537

namespace IdealSet

namespace SmallCoronas

/-! ### Part 1: Pure Computable Vertex Paths, Boundary Composition, and DNA Enumeration -/

/-- A concrete integer vector representing one layer $\nu \in \mathbb{Z}^d$ of corona DNA. -/
abbrev IntVec : Type := List ℤ

/-- A concrete DNA list `(λ_c^{ht(c)}, ..., λ_c^1)` represented as nested `List ℤ`. -/
abbrev DNACode : Type := List IntVec

/-- Pure computable boundary vertex path `[c_0, ..., c_m]` of $\nu_n$ (`n : ℤ`) as raw `(ℕ × ℕ)`
pairs `(x, y)` starting at `(1, 0)` and ending at `(0, 1)`. -/
@[expose] def intPath (n : ℤ) : List (ℕ × ℕ) :=
  let k := n.natAbs + 1
  if 0 ≤ n then
    (1, 0) :: ((List.range k).map (fun i ↦ (1, i + 1)) ++ [(0, 1)])
  else
    (1, 0) :: ((List.range k).reverse.map (fun i ↦ (i + 1, 1)) ++ [(0, 1)])

/-- Pure computable helper for `compPath`. -/
@[expose] def compAux : (ℕ × ℕ) → List (ℕ × ℕ) → IntVec → List (ℕ × ℕ)
  | _, [], _ => []
  | _, _ :: _, [] => []
  | u, w :: t, n :: ν =>
    ((intPath n).tail.map fun p ↦ (p.1 * u.1 + p.2 * w.1, p.1 * u.2 + p.2 * w.2)) ++
      compAux w t ν

/-- Pure computable edge-matrix composition `c ∘ ν` on boundary vertex paths. -/
@[expose] def compPath : List (ℕ × ℕ) → IntVec → List (ℕ × ℕ)
  | [], _ => []
  | a :: t, ν => a :: compAux a t ν

/-- Target degree `m` of a `DNACode` starting from boundary degree `d`. -/
@[expose] def codeTargetDeg : ℕ → DNACode → ℕ
  | d, [] => d
  | _, ν :: L => codeTargetDeg (2 * ν.length + (ν.map Int.natAbs).sum) L

/-- Exact decidable validity predicate for a `DNACode` starting from degree `d`. -/
@[expose] def validCodeFrom : ℕ → DNACode → Bool
  | _, [] => true
  | d, ν :: L => (ν.length == d) && validCodeFrom (2 * ν.length + (ν.map Int.natAbs).sum) L

/-- Exact decidable validity predicate for a full `DNACode` (`validCodeFrom 1`). -/
@[expose] def validCode (L : DNACode) : Bool := validCodeFrom 1 L

/-- Evaluate a `DNACode` to its raw `(ℕ × ℕ)` boundary vertex path. -/
@[expose] def evalCodePath (L : DNACode) : List (ℕ × ℕ) :=
  L.foldl compPath [(1, 0), (0, 1)]

/-- Generate all `IntVec`s of length `len` and $\ell^1$ norm `sum`. -/
@[expose] def genIntVecs : ℕ → ℕ → List IntVec
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | len + 1, s =>
    (List.range (s + 1)).flatMap fun a ↦
      if a = 0 then (genIntVecs len s).map (0 :: ·)
      else
        (genIntVecs len (s - a)).map (-(a : ℤ) :: ·) ++
        (genIntVecs len (s - a)).map ((a : ℤ) :: ·)

/-- Structural-fuel helper for `enumByDeg`, enabling fast kernel reduction under `decide`. -/
@[expose] def enumByDegFuel : ℕ → ℕ → List (DNACode × List (ℕ × ℕ))
  | 0, _ => []
  | _ + 1, 0 => []
  | _ + 1, 1 => [([], [(1, 0), (0, 1)])]
  | fuel + 1, m + 2 =>
    let deg := m + 2
    (List.range (deg / 2 + 1)).flatMap fun bm ↦
      if 0 < bm ∧ 2 * bm ≤ deg then
        (enumByDegFuel fuel bm).flatMap fun ⟨code, path⟩ ↦
          (genIntVecs bm (deg - 2 * bm)).map fun ν ↦ (code ++ [ν], compPath path ν)
      else []

/-- Enumerate all `(code, path)` pairs of coronas of exact degree `m`, ordered by height. -/
@[expose] def enumByDeg (m : ℕ) : List (DNACode × List (ℕ × ℕ)) :=
  enumByDegFuel (m + 1) m

private lemma mem_genIntVecs_iff (len s : ℕ) (ν : IntVec) :
    ν ∈ genIntVecs len s ↔ ν.length = len ∧ (ν.map Int.natAbs).sum = s := by
  induction len generalizing s ν with
  | zero =>
    cases s with
    | zero => cases ν <;> simp [genIntVecs]
    | succ s =>
      simp only [genIntVecs, List.mem_nil_iff, false_iff, not_and]
      intro hlen; rw [List.length_eq_zero_iff.mp hlen]; simp
  | succ len ih =>
    cases ν with
    | nil =>
      simp only [genIntVecs, List.mem_flatMap, List.mem_range, List.length_nil]
      constructor
      · rintro ⟨a, _, hmem⟩; split_ifs at hmem
        · simp at hmem
        · simp only [List.mem_append, List.mem_map] at hmem
          rcases hmem with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp at h
      · intro ⟨h0, _⟩; exact absurd h0 (Nat.succ_ne_zero len).symm
    | cons x xs =>
      simp only [genIntVecs, List.mem_flatMap, List.mem_range, Nat.lt_succ_iff, List.length_cons,
        List.map_cons, List.sum_cons]
      constructor
      · rintro ⟨a, ha, hmem⟩
        split_ifs at hmem with ha0
        · subst ha0; rcases List.mem_map.mp hmem with ⟨ys, hys, heq⟩
          rcases List.cons.inj heq with ⟨rfl, rfl⟩
          obtain ⟨hl, hs⟩ := (ih s ys).mp hys
          exact ⟨by omega, by simp [hs]⟩
        · rcases List.mem_append.mp hmem with h1 | h2
          · rcases List.mem_map.mp h1 with ⟨ys, hys, heq⟩
            rcases List.cons.inj heq with ⟨hx_eq, rfl⟩
            obtain ⟨hl, hs⟩ := (ih (s - a) ys).mp hys
            refine ⟨by omega, ?_⟩
            rw [← hx_eq, Int.natAbs_neg, Int.natAbs_natCast, hs]; omega
          · rcases List.mem_map.mp h2 with ⟨ys, hys, heq⟩
            rcases List.cons.inj heq with ⟨hx_eq, rfl⟩
            obtain ⟨hl, hs⟩ := (ih (s - a) ys).mp hys
            refine ⟨by omega, ?_⟩
            rw [← hx_eq, Int.natAbs_natCast, hs]; omega
      · rintro ⟨hlen, hsum⟩
        have hx_le : x.natAbs ≤ s := by omega
        refine ⟨x.natAbs, hx_le, ?_⟩
        by_cases hx0 : x.natAbs = 0
        · have hx_eq : x = 0 := Int.natAbs_eq_zero.mp hx0
          subst hx_eq
          simp only [Int.natAbs_zero, ↓reduceIte, List.mem_map]
          exact ⟨xs, (ih s xs).mpr ⟨by omega, by simpa using hsum⟩, rfl⟩
        · simp only [hx0, ↓reduceIte, List.mem_append, List.mem_map]
          have hxs : xs ∈ genIntVecs len (s - x.natAbs) :=
            (ih (s - x.natAbs) xs).mpr ⟨by omega, by omega⟩
          rcases Int.natAbs_eq x with hx_pos | hx_neg
          · exact .inr ⟨xs, hxs, congrArg (· :: xs) hx_pos.symm⟩
          · refine .inl ⟨xs, hxs, congrArg (· :: xs) ?_⟩; omega

private lemma validCode_snoc (L : DNACode) (ν : IntVec) :
    validCode (L ++ [ν]) = true ↔
      validCode L = true ∧ ν.length = codeTargetDeg 1 L := by
  have aux : ∀ (d : ℕ) (L : DNACode),
      validCodeFrom d (L ++ [ν]) = true ↔
        validCodeFrom d L = true ∧ ν.length = codeTargetDeg d L := by
    intro d L; induction L generalizing d with
    | nil => simp [validCodeFrom, codeTargetDeg]
    | cons a L ih =>
      simp only [List.cons_append, validCodeFrom, Bool.and_eq_true, beq_iff_eq, codeTargetDeg, ih]
      tauto
  exact aux 1 L

private lemma codeTargetDeg_evalCodePath_length :
    ∀ (d : ℕ) (L : DNACode) (acc : List (ℕ × ℕ)),
      acc.length = d + 1 → validCodeFrom d L = true →
      (L.foldl compPath acc).length = codeTargetDeg d L + 1 := by
  intro d L; induction L generalizing d with
  | nil => intro acc hacc _; simpa [codeTargetDeg] using hacc
  | cons ν L ih =>
    intro acc hacc hvalid
    simp only [validCodeFrom, Bool.and_eq_true, beq_iff_eq] at hvalid
    have hcomp_len : ∀ (u : ℕ × ℕ) (t : List (ℕ × ℕ)) (w : IntVec),
        t.length = w.length →
        (compAux u t w).length = 2 * w.length + (w.map Int.natAbs).sum := by
      intro u t w; induction w generalizing u t with
      | nil => intro ht; cases t <;> simp_all [compAux]
      | cons n w ihw =>
        intro ht; cases t with
        | nil => simp at ht
        | cons v t =>
          simp only [compAux, List.length_append, List.length_map, List.length_tail]
          have hin : (intPath n).length = n.natAbs + 3 := by
            dsimp [intPath]; split_ifs <;> simp
          have htail : (compAux v t w).length =
              2 * w.length + (w.map Int.natAbs).sum := ihw v t (by simpa using ht)
          rw [hin, htail]
          change n.natAbs + 3 - 1 + (2 * w.length + (w.map Int.natAbs).sum) =
            2 * (w.length + 1) + (n.natAbs + (w.map Int.natAbs).sum)
          omega
    have hstep : (compPath acc ν).length = (2 * ν.length + (ν.map Int.natAbs).sum) + 1 := by
      cases acc with
      | nil => simp at hacc
      | cons a t =>
        simp only [compPath, List.length_cons]
        rw [hcomp_len a t ν (by simp at hacc; omega)]
    rw [List.foldl_cons, codeTargetDeg]
    exact ih _ (compPath acc ν) hstep hvalid.2

private lemma one_le_codeTargetDeg_of_valid {d : ℕ} {L : DNACode}
    (hv : validCodeFrom d L = true) (hd : 1 ≤ d) : 1 ≤ codeTargetDeg d L := by
  induction L generalizing d with
  | nil => exact hd
  | cons ν L ih =>
    simp only [validCodeFrom, Bool.and_eq_true, beq_iff_eq] at hv; exact ih hv.2 (by omega)

private lemma two_le_codeTargetDeg_of_valid {d : ℕ} {L : DNACode}
    (hv : validCodeFrom d L = true) (hd : 2 ≤ d) : 2 ≤ codeTargetDeg d L := by
  induction L generalizing d with
  | nil => exact hd
  | cons ν L ih =>
    simp only [validCodeFrom, Bool.and_eq_true, beq_iff_eq] at hv; exact ih hv.2 (by omega)

private lemma codeTargetDeg_snoc (d : ℕ) (L : DNACode) (ν : IntVec) :
    codeTargetDeg d (L ++ [ν]) = 2 * ν.length + (ν.map Int.natAbs).sum := by
  induction L generalizing d with | nil => rfl | cons _ _ ih => exact ih _

private lemma list_flatMap_congr_left {α β : Type*} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons]; rw [h a (by simp), ih (fun b hb ↦ h b (by simp [hb]))]

private lemma enumByDegFuel_eq_of_lt :
    ∀ (fuel₁ fuel₂ m : ℕ), m < fuel₁ → m < fuel₂ →
      enumByDegFuel fuel₁ m = enumByDegFuel fuel₂ m := by
  intro fuel₁; induction fuel₁ with
  | zero => intro _ _ h _; omega
  | succ f₁ ih =>
    intro fuel₂ m hm₁ hm₂; cases fuel₂ with
    | zero => omega
    | succ f₂ =>
      rcases m with _ | _ | m'
      · rfl
      · rfl
      · simp only [enumByDegFuel]; refine list_flatMap_congr_left fun bm _ ↦ ?_
        split_ifs with hcond <;> [rw [ih f₂ bm (by omega) (by omega)]; rfl]

private lemma enumByDeg_zero : enumByDeg 0 = [] := rfl
private lemma enumByDeg_one : enumByDeg 1 = [([], [(1, 0), (0, 1)])] := rfl
private lemma enumByDeg_succ_succ (m : ℕ) :
    enumByDeg (m + 2) =
      (List.range ((m + 2) / 2 + 1)).flatMap fun bm ↦
        if 0 < bm ∧ 2 * bm ≤ m + 2 then
          (enumByDeg bm).flatMap fun ⟨code, path⟩ ↦
            (genIntVecs bm (m + 2 - 2 * bm)).map fun ν ↦ (code ++ [ν], compPath path ν)
        else [] := by
  change enumByDegFuel (m + 3) (m + 2) = _
  simp only [enumByDegFuel]
  refine list_flatMap_congr_left fun bm _ ↦ ?_
  split_ifs with hbm
  · rw [enumByDegFuel_eq_of_lt (m + 2) (bm + 1) bm (by omega) (by omega)]; rfl
  · rfl

lemma mem_enumByDeg_iff (m : ℕ) (L : DNACode) (p : List (ℕ × ℕ)) :
    (L, p) ∈ enumByDeg m ↔ validCode L = true ∧ codeTargetDeg 1 L = m ∧ p = evalCodePath L := by
  induction m using Nat.strong_induction_on generalizing L p with
  | ind m ih =>
    rcases m with _ | m
    · simp only [enumByDeg_zero, List.mem_nil_iff, false_iff, not_and]
      intro hv hm
      have := one_le_codeTargetDeg_of_valid hv (by omega); omega
    · rcases m with _ | m'
      · simp only [Nat.zero_add, enumByDeg_one, List.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨rfl, rfl, rfl⟩
        · rintro ⟨hv, hm, hp⟩
          cases L with
          | nil => exact ⟨rfl, hp⟩
          | cons ν L =>
            exfalso
            simp only [validCode, validCodeFrom, Bool.and_eq_true, beq_iff_eq] at hv
            have h2 := two_le_codeTargetDeg_of_valid hv.2 (by omega)
            simp only [codeTargetDeg] at hm; omega
      · change (L, p) ∈ enumByDeg (m' + 2) ↔
          validCode L = true ∧ codeTargetDeg 1 L = m' + 2 ∧ p = evalCodePath L
        rw [enumByDeg_succ_succ]
        simp only [List.mem_flatMap, List.mem_range]
        constructor
        · rintro ⟨bm, _, hrest⟩
          split_ifs at hrest with hbm
          · rcases List.mem_flatMap.mp hrest with ⟨⟨code, path⟩, hmem, hmap⟩
            rcases List.mem_map.mp hmap with ⟨ν, hν, heq⟩
            cases heq
            obtain ⟨hv, hdeg, rfl⟩ := (ih bm (by omega) code path).mp hmem
            obtain ⟨hνlen, hνsum⟩ := (mem_genIntVecs_iff bm (m' + 2 - 2 * bm) ν).mp hν
            have hv' : validCode (code ++ [ν]) = true :=
              (validCode_snoc code ν).mpr ⟨hv, hνlen.trans hdeg.symm⟩
            have hdeg' : codeTargetDeg 1 (code ++ [ν]) = m' + 2 := by
              rw [codeTargetDeg_snoc, hνlen, hνsum]; omega
            exact ⟨hv', hdeg', by simp [evalCodePath, List.foldl_append]⟩
          · simp at hrest
        · rintro ⟨hv, hdeg, hp⟩
          induction L using List.reverseRecOn with
          | nil => simp [codeTargetDeg] at hdeg
          | append_singleton code ν _ =>
            obtain ⟨hv_code, hνlen⟩ := (validCode_snoc code ν).mp hv
            set bm := codeTargetDeg 1 code
            have hdeg_eq : 2 * bm + (ν.map Int.natAbs).sum = m' + 2 := by
              rw [codeTargetDeg_snoc, hνlen] at hdeg; exact hdeg
            have hbm1 : 1 ≤ bm := one_le_codeTargetDeg_of_valid hv_code (by omega)
            have hbm_lt : bm < (m' + 2) / 2 + 1 := by omega
            refine ⟨bm, hbm_lt, ?_⟩
            have hbm_cond : 0 < bm ∧ 2 * bm ≤ m' + 2 := ⟨hbm1, by omega⟩
            rw [ite_eq_left hbm_cond, List.mem_flatMap]
            refine ⟨(code, evalCodePath code), (ih bm (by omega) code (evalCodePath code)).mpr
              ⟨hv_code, rfl, rfl⟩, List.mem_map.mpr ⟨ν,
                (mem_genIntVecs_iff bm (m' + 2 - 2 * bm) ν).mpr ⟨hνlen, by omega⟩,
                Prod.ext rfl ?_⟩⟩
            change compPath (evalCodePath code) ν = p
            rw [hp]; simp [evalCodePath, List.foldl_append]

/-! ### Part 2: Bridging `DNACode` / `evalCodePath` to `Corona.evalDNA` and `vertexList` -/

/-- Canonical map from `DNACode` to dependent DNA lists `List (Σ d : ℕ, Fin d → ℤ)`. -/
@[expose] def codeToDNA (L : DNACode) : List (Σ d : ℕ, Fin d → ℤ) :=
  L.map fun ν ↦ ⟨ν.length, fun i ↦ ν[i.1]⟩

/-- Canonical inverse map from dependent DNA lists to `DNACode`. -/
@[expose] def dnaToCode (L : List (Σ d : ℕ, Fin d → ℤ)) : DNACode :=
  L.map fun ⟨_, ν⟩ ↦ List.ofFn ν

@[simp] lemma dnaToCode_codeToDNA (L : DNACode) : dnaToCode (codeToDNA L) = L := by
  induction L with
  | nil => rfl
  | cons ν L ih =>
    simp only [codeToDNA, dnaToCode, List.map_cons, List.cons.injEq]
    exact ⟨List.ext_getElem (by simp) (fun i hi _ ↦ by simp), ih⟩

private lemma sigma_vec_eq_of_len {d₁ d₂ : ℕ} (ν₁ : Fin d₁ → ℤ) (ν₂ : Fin d₂ → ℤ)
    (hd : d₁ = d₂) (hval : ∀ i : Fin d₁, ν₁ i = ν₂ (i.cast hd)) :
    (⟨d₁, ν₁⟩ : Σ d : ℕ, Fin d → ℤ) = ⟨d₂, ν₂⟩ := by
  subst hd; congr 1; funext i; exact hval i

lemma codeToDNA_dnaToCode (L : List (Σ d : ℕ, Fin d → ℤ)) : codeToDNA (dnaToCode L) = L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rcases a with ⟨d, ν⟩
    simp only [dnaToCode, codeToDNA, List.map_cons, List.cons.injEq]
    exact ⟨sigma_vec_eq_of_len _ _ List.length_ofFn fun i ↦ by
      simp [List.getElem_ofFn]; rfl, ih⟩

@[simp] lemma vecL1Norm_codeVec (ν : IntVec) :
    vecL1Norm (fun i : Fin ν.length ↦ ν[i.1]) = (ν.map Int.natAbs).sum := by
  rw [vecL1Norm_def]
  induction ν with
  | nil => simp
  | cons x xs ih =>
    change (∑ i : Fin (xs.length + 1), (x :: xs)[i.1].natAbs) = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    exact congrArg (x.natAbs + ·) ih

lemma isValidDNAFrom_codeToDNA (d : ℕ) (L : DNACode) :
    Corona.IsValidDNAFrom d (codeToDNA L) ↔ validCodeFrom d L = true := by
  induction L generalizing d with
  | nil => simp [codeToDNA, validCodeFrom]
  | cons ν L ih =>
    simp only [codeToDNA, List.map_cons, Corona.isValidDNAFrom_cons, validCodeFrom,
      Bool.and_eq_true, beq_iff_eq, vecL1Norm_codeVec]
    exact and_congr_right fun _ ↦ ih _

theorem isValidDNA_codeToDNA (L : DNACode) :
    Corona.IsValidDNA (codeToDNA L) ↔ validCode L = true :=
  isValidDNAFrom_codeToDNA 1 L

theorem validCode_dnaToCode {L : List (Σ d : ℕ, Fin d → ℤ)} (h : Corona.IsValidDNA L) :
    validCode (dnaToCode L) = true := by
  rw [← isValidDNA_codeToDNA, codeToDNA_dnaToCode]; exact h

private lemma vertexPairs_intIdeal (n : ℤ) :
    (intIdeal n).vertexList.map (fun v ↦ (v.x, v.y)) = intPath n := by
  dsimp [intPath]; split_ifs with hn
  · rw [vertexList_intIdeal_nonneg hn]
    simp only [List.map_cons, List.map_append, List.map_map, FareyVertex.zero_x, FareyVertex.zero_y,
      FareyVertex.infty_x, FareyVertex.infty_y, List.cons.injEq, List.map_nil, true_and]
    exact congrArg (· ++ [(0, 1)]) (List.map_congr_left fun k _ ↦ rfl)
  · rw [vertexList_intIdeal_nonpos (le_of_not_ge hn)]
    simp only [List.map_cons, List.map_append, List.map_map, FareyVertex.zero_x, FareyVertex.zero_y,
      FareyVertex.infty_x, FareyVertex.infty_y, List.cons.injEq, List.map_nil, true_and]
    exact congrArg (· ++ [(0, 1)]) (List.map_congr_left fun k _ ↦ rfl)

private lemma compAux_eq_flatMap (c : IdealSet) (ν : Fin c.m → ℤ) :
    ∀ (k : ℕ) (hk : k ≤ c.m),
      compAux
          ((c.vertex ⟨c.m - k, by omega⟩).x, (c.vertex ⟨c.m - k, by omega⟩).y)
          (((List.finRange c.m).drop (c.m - k)).map fun i ↦
            ((c.vertex i.succ).x, (c.vertex i.succ).y))
          (((List.finRange c.m).drop (c.m - k)).map ν) =
        ((List.finRange c.m).drop (c.m - k)).flatMap fun i ↦
          ((intIdeal (ν i)).vertexList.tail.map (·.act (c.edgeMat i))).map
            (fun v ↦ (v.x, v.y)) := by
  intro k; induction k with
  | zero =>
    intro hk
    have hsub : c.m - 0 = c.m := Nat.sub_zero c.m
    simp only [hsub, List.drop_of_length_le (by simp : (List.finRange c.m).length ≤ c.m),
      List.map_nil, compAux, List.flatMap_nil]
  | succ k ih =>
    intro hk
    have hidx_lt : c.m - (k + 1) < c.m := by omega
    have hidx_lt' : c.m - (k + 1) < (List.finRange c.m).length := by simpa using hidx_lt
    let i0 : Fin c.m := ⟨c.m - (k + 1), hidx_lt⟩
    rw [← List.getElem_cons_drop hidx_lt']
    simp only [List.getElem_finRange, List.map_cons, List.flatMap_cons]
    have hi0_eq : c.m - (k + 1) + 1 = c.m - k := by omega
    have ih' := ih (by omega)
    have hcast : (⟨c.m - k, by omega⟩ : Fin (c.m + 1)) = i0.succ :=
      Fin.ext (by simp [i0]; omega)
    have htail_eq : compAux ((c.vertex i0.succ).x, (c.vertex i0.succ).y)
          (((List.finRange c.m).drop (c.m - (k + 1) + 1)).map fun i ↦
            ((c.vertex i.succ).x, (c.vertex i.succ).y))
          (((List.finRange c.m).drop (c.m - (k + 1) + 1)).map ν) =
        ((List.finRange c.m).drop (c.m - (k + 1) + 1)).flatMap fun i ↦
          ((intIdeal (ν i)).vertexList.tail.map (·.act (c.edgeMat i))).map
            (fun v ↦ (v.x, v.y)) := by
      simpa only [hi0_eq, hcast] using ih'
    change compAux ((c.vertex i0.castSucc).x, (c.vertex i0.castSucc).y)
      (((c.vertex i0.succ).x, (c.vertex i0.succ).y) :: _) (_ :: _) = _
    rw [compAux, htail_eq]; congr 1
    have hvp : intPath (ν i0) = (intIdeal (ν i0)).vertexList.map (fun v ↦ (v.x, v.y)) :=
      (vertexPairs_intIdeal (ν i0)).symm
    have htail : (intIdeal (ν i0)).vertexList.tail.map (fun v ↦ (v.x, v.y)) =
        ((intIdeal (ν i0)).vertexList.map (fun v ↦ (v.x, v.y))).tail := by
      cases (intIdeal (ν i0)).vertexList <;> rfl
    change List.map (fun p ↦ (p.1 * (c.vertex i0.castSucc).x + p.2 * (c.vertex i0.succ).x,
        p.1 * (c.vertex i0.castSucc).y + p.2 * (c.vertex i0.succ).y))
      (intPath (ν i0)).tail =
      List.map (fun v ↦ (v.x, v.y)) ((intIdeal (ν i0)).vertexList.tail.map (·.act (c.edgeMat i0)))
    rw [hvp, ← htail, List.map_map, List.map_map]
    refine List.map_congr_left fun v _ ↦ ?_
    dsimp only [Function.comp_def]
    ext <;> apply Int.ofNat_inj.mp <;>
      simp [FareyVertex.act_x, FareyVertex.act_y, edgeMat_00, edgeMat_01, edgeMat_10, edgeMat_11]

private lemma vertexPairs_compVec (c : IdealSet) (ν : Fin c.m → ℤ) :
    (c.compVec ν).vertexList.map (fun v ↦ (v.x, v.y)) =
      compPath (c.vertexList.map (fun v ↦ (v.x, v.y))) (List.ofFn ν) := by
  rw [compVec_def, vertexList_comp, List.map_cons]
  have hvl : c.vertexList.map (fun v ↦ (v.x, v.y)) =
      ((c.vertex 0).x, (c.vertex 0).y) ::
        ((List.finRange c.m).map fun i ↦ ((c.vertex i.succ).x, (c.vertex i.succ).y)) := by
    refine List.ext_getElem (by simp [length_vertexList]) fun t ht _ ↦ ?_
    cases t with
    | zero => simp [vertex_def]
    | succ t =>
      simp [vertex_def]
  rw [hvl, compPath, c.vertex_zero, FareyVertex.zero_x, FareyVertex.zero_y]
  congr 1
  have hdrop := compAux_eq_flatMap c ν c.m le_rfl
  have hz : (⟨c.m - c.m, by omega⟩ : Fin (c.m + 1)) = 0 := Fin.ext (by simp)
  have hdrop0 : compAux
        ((c.vertex 0).x, (c.vertex 0).y)
        (((List.finRange c.m).drop (c.m - c.m)).map fun i ↦
          ((c.vertex i.succ).x, (c.vertex i.succ).y))
        (((List.finRange c.m).drop (c.m - c.m)).map ν) =
      ((List.finRange c.m).drop (c.m - c.m)).flatMap fun i ↦
        ((intIdeal (ν i)).vertexList.tail.map (·.act (c.edgeMat i))).map
          (fun v ↦ (v.x, v.y)) := by
    simpa only [hz] using hdrop
  rw [c.vertex_zero, FareyVertex.zero_x, FareyVertex.zero_y, Nat.sub_self, List.drop_zero] at hdrop0
  have hof : List.ofFn ν = (List.finRange c.m).map ν :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hof, hdrop0]
  simp [List.map_flatMap]

theorem evalDNA_codeToDNA_vertexList (L : DNACode) (hL : validCode L = true) :
    (Corona.evalDNA (codeToDNA L)).1.vertexList.map (fun v ↦ (v.x, v.y)) = evalCodePath L := by
  suffices aux : ∀ (L : DNACode) (acc : Corona),
      validCodeFrom acc.1.m L = true →
      (Corona.evalDNAFrom acc (codeToDNA L)).1.vertexList.map (fun v ↦ (v.x, v.y)) =
        L.foldl compPath (acc.1.vertexList.map (fun v ↦ (v.x, v.y))) by
    have h1 : validCodeFrom (⟨empty, isCorona_empty⟩ : Corona).1.m L = true := by
      change validCodeFrom empty.m L = true
      rw [m_empty]; exact hL
    have he := aux L ⟨empty, isCorona_empty⟩ h1
    have hem : empty.vertexList.map (fun v ↦ (v.x, v.y)) = [(1, 0), (0, 1)] := by
      have hs : empty.sortedList = [] := by simp [sortedList_def]
      simp [vertexList_def, hs]
    exact he.trans (by rw [hem]; rfl)
  intro L; induction L with
  | nil => intro acc _; rfl
  | cons ν L ih =>
    intro acc hv
    simp only [validCodeFrom, Bool.and_eq_true, beq_iff_eq] at hv
    simp only [List.foldl_cons]
    have hcons : codeToDNA (ν :: L) = ⟨ν.length, fun i ↦ ν[i.1]⟩ :: codeToDNA L := rfl
    rw [hcons, Corona.evalDNAFrom_cons_eq hv.1]
    let f : Fin acc.1.m → ℤ := (fun i : Fin ν.length ↦ ν[i.1]) ∘ Fin.cast hv.1.symm
    have hm_comp : (compVecCorona acc f).1.m = 2 * ν.length + (ν.map Int.natAbs).sum := by
      change (acc.1.compVec f).m = _
      rw [m_compVec, vecL1Norm_def]
      have hcast : (∑ i : Fin acc.1.m, (ν[(i.cast hv.1.symm).1]).natAbs) =
          ∑ i : Fin ν.length, (ν[i.1]).natAbs :=
        Equiv.sum_comp (finCongr hv.1.symm) fun i : Fin ν.length ↦ (ν[i.1]).natAbs
      rw [show (∑ i : Fin acc.1.m, (f i).natAbs) =
        ∑ i : Fin acc.1.m, (ν[(i.cast hv.1.symm).1]).natAbs from rfl,
        hcast, ← vecL1Norm_def, vecL1Norm_codeVec]
      omega
    have hrec := ih _ (hm_comp ▸ hv.2)
    rw [hrec]; congr 1
    have hcomp := vertexPairs_compVec acc.1 f
    change (compVecCorona acc f).1.vertexList.map (fun v ↦ (v.x, v.y)) =
      compPath (acc.1.vertexList.map (fun v ↦ (v.x, v.y))) ν
    rw [show (compVecCorona acc f).1 = acc.1.compVec f from rfl, hcomp]
    congr 1
    refine List.ext_getElem (by simp [hv.1]) fun i hi _ ↦ ?_
    rw [List.getElem_ofFn]; rfl

theorem m_evalDNA_codeToDNA (L : DNACode) (hL : validCode L = true) :
    (Corona.evalDNA (codeToDNA L)).1.m = codeTargetDeg 1 L := by
  have hm := congrArg List.length (evalDNA_codeToDNA_vertexList L hL)
  rw [List.length_map, length_vertexList] at hm
  have hlen := codeTargetDeg_evalCodePath_length 1 L [(1, 0), (0, 1)] rfl hL
  dsimp [evalCodePath] at hm; omega

theorem eq_of_vertexPairs_eq {c₁ c₂ : IdealSet}
    (h : c₁.vertexList.map (fun v ↦ (v.x, v.y)) = c₂.vertexList.map (fun v ↦ (v.x, v.y))) :
    c₁ = c₂ := by
  have hv : c₁.vertexList = c₂.vertexList :=
    List.map_injective_iff.mpr (fun a b hab ↦
      FareyVertex.ext (congrArg Prod.fst hab) (congrArg Prod.snd hab)) h
  ext v
  have hv_mem := congrArg (fun l : List FareyVertex ↦ (v : FareyVertex) ∈ l) hv
  rw [mem_carrier, mem_carrier]
  simpa only [vertexList_def, List.mem_cons, List.mem_append, List.mem_map, List.mem_nil_iff,
    or_false, mem_sortedList, PosRatPair.toVertex_ne_zero, PosRatPair.toVertex_ne_infty,
    false_or, or_false, PosRatPair.toVertex_inj, exists_eq_right] using iff_of_eq hv_mem

theorem evalDNA_codeToDNA_inj {L₁ L₂ : DNACode} (h₁ : validCode L₁ = true)
    (h₂ : validCode L₂ = true) (heq : evalCodePath L₁ = evalCodePath L₂) : L₁ = L₂ := by
  have hc : Corona.evalDNA (codeToDNA L₁) = Corona.evalDNA (codeToDNA L₂) :=
    Subtype.ext (eq_of_vertexPairs_eq ((evalDNA_codeToDNA_vertexList L₁ h₁).trans
      (heq.trans (evalDNA_codeToDNA_vertexList L₂ h₂).symm)))
  have hd := congrArg Corona.dnaList hc
  rw [Corona.dnaList_evalDNA ((isValidDNA_codeToDNA L₁).mpr h₁),
      Corona.dnaList_evalDNA ((isValidDNA_codeToDNA L₂).mpr h₂)] at hd
  exact (dnaToCode_codeToDNA L₁).symm.trans ((congrArg dnaToCode hd).trans (dnaToCode_codeToDNA L₂))

private lemma nodup_flatMap_of_disjoint {α β : Type*} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∈ f b → False) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (by simp), ih hl.2 (fun b hb ↦ hf b (by simp [hb]))
      (fun b hb c hc hbc ↦ hdisj b (by simp [hb]) c (by simp [hc]) hbc), fun x hxa y hxt hxy ↦ ?_⟩
    subst hxy
    rcases List.mem_flatMap.mp hxt with ⟨b, hbt, hxb⟩
    exact hdisj a (by simp) b (by simp [hbt]) (fun hab ↦ hl.1 (hab ▸ hbt)) x hxa hxb

private lemma nodup_genIntVecs (len s : ℕ) : (genIntVecs len s).Nodup := by
  induction len generalizing s with
  | zero => cases s <;> simp [genIntVecs]
  | succ len ih =>
    simp only [genIntVecs]
    refine nodup_flatMap_of_disjoint List.nodup_range ?_ ?_
    · intro a _
      split_ifs with ha0
      · exact (ih s).map (fun _ _ h ↦ (List.cons.inj h).2)
      · refine List.nodup_append.mpr ⟨(ih _).map (fun _ _ h ↦ (List.cons.inj h).2),
          (ih _).map (fun _ _ h ↦ (List.cons.inj h).2), ?_⟩
        intro x hx1 y hy2 hxy
        subst hxy
        rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hy2 with ⟨_, _, heq⟩
        have := (List.cons.inj heq).1; omega
    · intro a _ b _ hab x hxa hxb
      split_ifs at hxa <;> split_ifs at hxb
      · subst_vars; exact hab rfl
      · rcases List.mem_map.mp hxa with ⟨_, _, rfl⟩
        rcases List.mem_append.mp hxb with h | h <;>
          rcases List.mem_map.mp h with ⟨_, _, heq⟩ <;>
          have := (List.cons.inj heq).1 <;> omega
      · rcases List.mem_map.mp hxb with ⟨_, _, rfl⟩
        rcases List.mem_append.mp hxa with h | h <;>
          rcases List.mem_map.mp h with ⟨_, _, heq⟩ <;>
          have := (List.cons.inj heq).1 <;> omega
      · rcases List.mem_append.mp hxa with h1 | h1 <;>
          rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩ <;>
        rcases List.mem_append.mp hxb with h2 | h2 <;>
          rcases List.mem_map.mp h2 with ⟨_, _, heq⟩ <;>
          have := (List.cons.inj heq).1 <;> exact hab (by omega)

lemma nodup_enumByDeg_codes (m : ℕ) : ((enumByDeg m).map Prod.fst).Nodup := by
  suffices aux : ∀ n : ℕ, ((enumByDeg n).map Prod.fst).Nodup from aux m
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n'
    · simp [enumByDeg_zero]
    · simp [enumByDeg_one]
    · rw [enumByDeg_succ_succ]
      simp only [List.map_flatMap]
      refine nodup_flatMap_of_disjoint List.nodup_range ?_ ?_
      · intro bm _
        split_ifs with hbm
        · have hmap_eq : (List.flatMap
              (fun x : DNACode × List (ℕ × ℕ) ↦
                List.map (fun ν ↦ (x.1 ++ [ν], compPath x.2 ν)) (genIntVecs bm (n' + 2 - 2 * bm)))
              (enumByDeg bm)).map Prod.fst =
              (enumByDeg bm).flatMap (fun x ↦
                (genIntVecs bm (n' + 2 - 2 * bm)).map (fun ν ↦ x.1 ++ [ν])) := by
            rw [List.map_flatMap]; simp [List.map_map, Function.comp_def]
          rw [hmap_eq]
          have hnodup_bm : (enumByDeg bm).Nodup :=
            (ih bm (by omega)).of_map Prod.fst
          refine nodup_flatMap_of_disjoint hnodup_bm ?_ ?_
          · intro ⟨code, path⟩ _
            exact (nodup_genIntVecs bm _).map
              (fun ν₁ ν₂ (h : code ++ [ν₁] = code ++ [ν₂]) ↦ by
                have := List.append_cancel_left h; simpa using this)
          · intro ⟨c₁, p₁⟩ h₁ ⟨c₂, p₂⟩ h₂ hne x hx₁ hx₂
            rcases List.mem_map.mp hx₁ with ⟨ν₁, _, rfl⟩
            rcases List.mem_map.mp hx₂ with ⟨ν₂, _, heq⟩
            have heq' : c₂ ++ [ν₂] = c₁ ++ [ν₁] := heq
            have hc12 : c₂ = c₁ ∧ [ν₂] = [ν₁] := List.append_inj' heq' rfl
            have hp₁ := ((mem_enumByDeg_iff bm c₁ p₁).mp h₁).2.2
            have hp₂ := ((mem_enumByDeg_iff bm c₂ p₂).mp h₂).2.2
            exact hne (Prod.ext hc12.1.symm (by rw [hp₁, hp₂, hc12.1]))
        · exact List.nodup_nil
      · intro bm₁ _ bm₂ _ hne x hx₁ hx₂
        split_ifs at hx₁ with hbm₁ <;> split_ifs at hx₂ with hbm₂
        · rcases List.mem_map.mp hx₁ with ⟨⟨code₁, path₁⟩, hc₁, rfl⟩
          rcases List.mem_map.mp hx₂ with ⟨⟨code₂, path₂⟩, hc₂, heq0⟩
          rcases List.mem_flatMap.mp hc₁ with ⟨⟨c₁, p₁⟩, _, hmap₁⟩
          rcases List.mem_map.mp hmap₁ with ⟨ν₁, hν₁, heq1⟩
          rcases List.mem_flatMap.mp hc₂ with ⟨⟨c₂, p₂⟩, _, hmap₂⟩
          rcases List.mem_map.mp hmap₂ with ⟨ν₂, hν₂, heq2⟩
          obtain ⟨hl₁, _⟩ := (mem_genIntVecs_iff bm₁ _ ν₁).mp hν₁
          obtain ⟨hl₂, _⟩ := (mem_genIntVecs_iff bm₂ _ ν₂).mp hν₂
          have h1 : code₁ = c₁ ++ [ν₁] := congrArg Prod.fst heq1.symm
          have h2 : code₂ = c₂ ++ [ν₂] := congrArg Prod.fst heq2.symm
          have heq : c₂ ++ [ν₂] = c₁ ++ [ν₁] := by rw [← h1, ← h2]; exact heq0
          have hc12 : c₂ = c₁ ∧ [ν₂] = [ν₁] := List.append_inj' heq rfl
          have hν_eq : ν₂ = ν₁ := List.singleton_inj.mp hc12.2
          exact hne (by rw [← hl₁, ← hl₂, hν_eq])
        · simp at hx₂
        · simp at hx₁
        · simp at hx₁

/-! ### Part 3: Finite Equivalence `CoronaDeg m ≃ Code` and Pure Boundary Checkers -/

/-- Canonical finite equivalence between degree-`m` coronas and valid `DNACode`s of degree `m`. -/
@[expose] noncomputable def coronaDegEquivCode (m : ℕ) :
    CoronaDeg m ≃ {L : DNACode // validCode L = true ∧ codeTargetDeg 1 L = m} where
  toFun c :=
    ⟨dnaToCode c.1.dnaList, validCode_dnaToCode (Corona.isValidDNA_dnaList c.1), by
      have hm := m_evalDNA_codeToDNA (dnaToCode c.1.dnaList)
        (validCode_dnaToCode (Corona.isValidDNA_dnaList c.1))
      rw [codeToDNA_dnaToCode, Corona.evalDNA_dnaList] at hm
      exact hm.symm.trans c.2⟩
  invFun L :=
    ⟨Corona.evalDNA (codeToDNA L.1),
      (m_evalDNA_codeToDNA L.1 L.2.1).trans L.2.2⟩
  left_inv c := by
    apply Subtype.ext; apply Subtype.ext
    change (Corona.evalDNA (codeToDNA (dnaToCode c.1.dnaList))).1 = c.1.1
    rw [codeToDNA_dnaToCode, Corona.evalDNA_dnaList]
  right_inv L := by
    apply Subtype.ext
    dsimp only
    rw [Corona.dnaList_evalDNA ((isValidDNA_codeToDNA L.1).mpr L.2.1), dnaToCode_codeToDNA]

/-- Equivalence between enumerated codes `(enumByDeg m).map Prod.fst` and `CoronaDeg m`. -/
@[expose] noncomputable def enumCodeEquivCoronaDeg (m : ℕ) :
    {L : DNACode // L ∈ (enumByDeg m).map Prod.fst} ≃ CoronaDeg m :=
  (Equiv.subtypeEquivRight fun L ↦ by
    simp only [List.mem_map]
    refine ⟨fun ⟨x, hp, hx⟩ ↦ ?_, fun ⟨hv, hm⟩ ↦
      ⟨(L, evalCodePath L), (mem_enumByDeg_iff m L (evalCodePath L)).mpr ⟨hv, hm, rfl⟩, rfl⟩⟩
    obtain ⟨hv, hm, _⟩ := (mem_enumByDeg_iff m x.1 x.2).mp hp
    rw [← hx]; exact ⟨hv, hm⟩).trans (coronaDegEquivCode m).symm

/-- Canonical `Fintype` structure on `CoronaDeg m` backed by `enumByDeg m`. -/
@[instance_reducible] noncomputable def fintypeCoronaDeg (m : ℕ) : Fintype (CoronaDeg m) :=
  Fintype.ofEquiv {L : DNACode // L ∈ (enumByDeg m).map Prod.fst} (enumCodeEquivCoronaDeg m)

attribute [local instance] fintypeCoronaDeg

lemma card_coronaDeg_eq_enumByDeg_length (m : ℕ) :
    Fintype.card (CoronaDeg m) = (enumByDeg m).length := by
  have hc := Fintype.card_congr (enumCodeEquivCoronaDeg m)
  have hmem : Fintype.card {L : DNACode // L ∈ (enumByDeg m).map Prod.fst} =
      ((enumByDeg m).map Prod.fst).toFinset.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ List.mem_toFinset.symm)
  rw [← hc, hmem, List.toFinset_card_of_nodup (nodup_enumByDeg_codes m), List.length_map]

/-- Raw `(ℕ × ℕ)` boundary vertex pairs of an `IdealSet`. -/
@[expose] def vertexPairs (c : IdealSet) : List (ℕ × ℕ) := c.vertexList.map fun v ↦ (v.x, v.y)

lemma length_vertexPairs (c : IdealSet) : (vertexPairs c).length = c.m + 1 := by
  simp [vertexPairs, length_vertexList]

lemma vertexPairs_mem_enumByDeg {m : ℕ} (c : CoronaDeg m) :
    vertexPairs c.1.1 ∈ (enumByDeg m).map Prod.snd := by
  let code := dnaToCode c.1.dnaList
  have hvalid : validCode code = true := validCode_dnaToCode (Corona.isValidDNA_dnaList c.1)
  have hvp : evalCodePath code = vertexPairs c.1.1 := by
    rw [← evalDNA_codeToDNA_vertexList code hvalid]
    change (Corona.evalDNA (codeToDNA (dnaToCode c.1.dnaList))).1.vertexList.map
      (fun v ↦ (v.x, v.y)) = _
    rw [codeToDNA_dnaToCode, Corona.evalDNA_dnaList]; rfl
  have hm : codeTargetDeg 1 code = m := by
    have := m_evalDNA_codeToDNA code hvalid
    change (Corona.evalDNA (codeToDNA (dnaToCode c.1.dnaList))).1.m = _ at this
    rw [codeToDNA_dnaToCode, Corona.evalDNA_dnaList] at this; exact this.symm.trans c.2
  exact List.mem_map.mpr ⟨(code, vertexPairs c.1.1),
    (mem_enumByDeg_iff m code (vertexPairs c.1.1)).mpr ⟨hvalid, hm, hvp.symm⟩, rfl⟩

private lemma exists_coronaDeg_of_mem_enumByDeg_snd {m : ℕ} {p : List (ℕ × ℕ)}
    (hp : p ∈ (enumByDeg m).map Prod.snd) :
    ∃ c : CoronaDeg m, vertexPairs c.1.1 = p := by
  rcases List.mem_map.mp hp with ⟨⟨L, p'⟩, hmem, hp_eq⟩
  dsimp only at hp_eq; subst hp_eq
  obtain ⟨hv, hm, rfl⟩ := (mem_enumByDeg_iff m L p').mp hmem
  exact ⟨⟨Corona.evalDNA (codeToDNA L), (m_evalDNA_codeToDNA L hv).trans hm⟩,
    evalDNA_codeToDNA_vertexList L hv⟩

/-- Pure computable test whether interior vertex index `k` is maximal in path `p`. -/
@[expose] def isMaxIdx (p : List (ℕ × ℕ)) (k : ℕ) : Bool :=
  0 < k && k + 1 < p.length &&
    match p[k - 1]?, p[k]?, p[k + 1]? with
    | some a, some b, some c => b.1 == a.1 + c.1 && b.2 == a.2 + c.2
    | _, _, _ => false

/-- Pure computable test whether interior vertex index `k` in path `p` of degree `m` is closed. -/
@[expose] def isClosedMaxIdx (m : ℕ) (p : List (ℕ × ℕ)) (k : ℕ) : Bool :=
  isMaxIdx p k && ((enumByDeg (m - 1)).map Prod.snd).contains (p.eraseIdx k)

/-- Pure computable test whether edge index `i` in path `p` of degree `m` is open. -/
@[expose] def isOpenEdgeIdx (m : ℕ) (p : List (ℕ × ℕ)) (i : ℕ) : Bool :=
  match p[i]?, p[i + 1]? with
  | some a, some b =>
    let w := (a.1 + b.1, a.2 + b.2)
    ((enumByDeg (m + 1)).map Prod.snd).contains (p.take (i + 1) ++ [w] ++ p.drop (i + 1))
  | _, _ => false

/-- Pure computable count of open edges on path `p` of degree `m`. -/
@[expose] def openEdgeCount (m : ℕ) (p : List (ℕ × ℕ)) : ℕ :=
  ((List.range m).filter (isOpenEdgeIdx m p)).length

/-- Pure computable `h^0` discrepancy on path `p` of degree `m`. -/
@[expose] def hZeroPath (m : ℕ) (p : List (ℕ × ℕ)) : ℕ :=
  let maxIdxs := (List.range p.length).filter (isMaxIdx p)
  maxIdxs.length - (maxIdxs.filter (isClosedMaxIdx m p)).length

/-- Pure computable `h^1` discrepancy on path `p` of degree `m`. -/
@[expose] def hOnePath (m : ℕ) (p : List (ℕ × ℕ)) : ℕ :=
  if m ≤ 1 then 0 else
    let maxIdxs := (List.range p.length).filter (isMaxIdx p)
    2 * maxIdxs.length - openEdgeCount m p

/-- Pure computable off-diagonal commutation check on path `p` of degree `m`. -/
@[expose] def commutesOffDiagPath (m : ℕ) (p : List (ℕ × ℕ)) : Bool :=
  let pathsM := (enumByDeg m).map Prod.snd
  (List.range m).all fun i ↦
    match p[i]?, p[i + 1]? with
    | some a, some b =>
      let w := (a.1 + b.1, a.2 + b.2)
      let pIns := p.take (i + 1) ++ [w] ++ p.drop (i + 1)
      ((List.range p.length).filter (isMaxIdx p)).all fun k ↦
        if k == i || k == i + 1 then true else
          let kIns := if k < i then k else k + 1
          let pSwap := pIns.eraseIdx kIns
          if pathsM.contains pSwap then
            isOpenEdgeIdx m p i == isClosedMaxIdx m p k
          else true
    | _, _ => true

lemma isMaxIdx_iff {c : IdealSet} {k : Fin (c.m + 1)} :
    isMaxIdx (vertexPairs c) k.1 = true ↔
      ∃ v ∈ c.maxSet, c.vertex k = (v : FareyVertex) := by
  have hget : ∀ (j : ℕ) (hj : j < c.m + 1),
      (vertexPairs c)[j]? = some ((c.vertex ⟨j, hj⟩).x, (c.vertex ⟨j, hj⟩).y) := fun j hj ↦ by
    have hj_len : j < (vertexPairs c).length := by rw [length_vertexPairs]; exact hj
    rw [List.getElem?_eq_getElem hj_len]
    simp only [vertexPairs, List.getElem_map, vertex_def]
  constructor
  · intro h
    simp only [isMaxIdx, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hk0, hkm_len⟩, hmatch⟩
    have hkm : k.1 < c.m := by rw [length_vertexPairs] at hkm_len; omega
    rw [hget (k.1 - 1) (by omega), hget k.1 k.2, hget (k.1 + 1) (by omega)] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    obtain ⟨w, hw, hwk⟩ := c.vertex_posRat_of_interior hk0 hkm
    refine ⟨w, (c.mem_maxSet_iff_eq_add_adjacent hw hwk.symm).mpr ⟨hk0, hkm, ?_, ?_⟩, hwk.symm⟩
    · have := congrArg FareyVertex.x hwk; dsimp at this; rw [this]; exact hmatch.1
    · have := congrArg FareyVertex.y hwk; dsimp at this; rw [this]; exact hmatch.2
  · rintro ⟨v, hv, hvk⟩
    obtain ⟨hk0, hkm, hvx, hvy⟩ :=
      (c.mem_maxSet_iff_eq_add_adjacent (maxSet_subset c hv) hvk).mp hv
    simp only [isMaxIdx, Bool.and_eq_true, decide_eq_true_eq, length_vertexPairs, hk0,
      show k.1 + 1 < c.m + 1 by omega, true_and]
    rw [hget (k.1 - 1) (by omega), hget k.1 k.2, hget (k.1 + 1) (by omega)]
    simp only [Bool.and_eq_true, beq_iff_eq]
    rw [hvk]; exact ⟨hvx, hvy⟩

private lemma vertexPairs_eraseMax {c : IdealSet} {v : PosRatPair} (hv : v ∈ c.maxSet)
    {k : Fin (c.m + 1)} (hk : c.vertex k = (v : FareyVertex)) :
    vertexPairs (c.eraseMax hv) = (vertexPairs c).eraseIdx k.1 := by
  have hk_len : k.1 < (vertexPairs c).length := by rw [length_vertexPairs]; exact k.2
  refine List.ext_getElem ?_ fun j hj1 hj2 ↦ ?_
  · rw [length_vertexPairs, List.length_eraseIdx_of_lt hk_len, length_vertexPairs, m_eraseMax]
    have := c.one_le_m; omega
  · have hj_m : j < (c.eraseMax hv).m + 1 := by simpa [length_vertexPairs] using hj1
    simp only [vertexPairs, List.getElem_map, List.getElem_eraseIdx]
    have hv_eq := vertex_eraseMax hv hk ⟨j, hj_m⟩
    change (c.eraseMax hv).vertexList[j]'(by rw [length_vertexList]; exact hj_m) = _ at hv_eq
    split_ifs with hjk <;> simp only [hjk, ↓reduceIte] at hv_eq <;>
      exact Prod.ext (congrArg FareyVertex.x hv_eq) (congrArg FareyVertex.y hv_eq)

private lemma vertexPairs_insertMediant {c : IdealSet} (i : Fin c.m) :
    vertexPairs (c.insertMediant i) =
      (vertexPairs c).take (i.1 + 1) ++
        [((c.vertex i.castSucc).x + (c.vertex i.succ).x,
          (c.vertex i.castSucc).y + (c.vertex i.succ).y)] ++
        (vertexPairs c).drop (i.1 + 1) := by
  simp only [vertexPairs, vertexList_insertMediant, List.map_append, List.map_take,
    List.map_drop, List.map_cons, List.map_nil]
  rfl

lemma isClosedMaxIdx_iff {m : ℕ} (c : CoronaDeg m) {k : Fin (c.1.1.m + 1)} :
    isClosedMaxIdx m (vertexPairs c.1.1) k.1 = true ↔
      ∃ v ∈ c.1.1.closedMax, c.1.1.vertex k = (v : FareyVertex) := by
  by_cases hmax : isMaxIdx (vertexPairs c.1.1) k.1 = true
  · obtain ⟨v, hv_max, hvk⟩ := isMaxIdx_iff.mp hmax
    simp only [isClosedMaxIdx, hmax, Bool.true_and, List.contains_eq_mem, decide_eq_true_eq,
      ← vertexPairs_eraseMax hv_max hvk]
    constructor
    · intro hmem
      obtain ⟨c', hc'p⟩ := exists_coronaDeg_of_mem_enumByDeg_snd hmem
      have hce : c'.1.1 = c.1.1.eraseMax hv_max := eq_of_vertexPairs_eq hc'p
      exact ⟨v, mem_closedMax.mpr ⟨hv_max, hce ▸ c'.1.2⟩, hvk⟩
    · rintro ⟨w, hw_cl, hwk⟩
      obtain ⟨hw_max, hw_cor⟩ := mem_closedMax.mp hw_cl
      have hvw : v = w := PosRatPair.toVertex_injective (hvk.symm.trans hwk)
      subst hvw
      exact vertexPairs_mem_enumByDeg
        ⟨⟨c.1.1.eraseMax hv_max, hw_cor⟩, by rw [m_eraseMax, c.2]⟩
  · simp only [isClosedMaxIdx, Bool.and_eq_true, hmax, Bool.false_eq_true, false_and, false_iff]
    rintro ⟨v, hv_cl, hvk⟩
    exact hmax (isMaxIdx_iff.mpr ⟨v, c.1.1.closedMax_subset_maxSet hv_cl, hvk⟩)

lemma isOpenEdgeIdx_iff {m : ℕ} (c : CoronaDeg m) (i : Fin c.1.1.m) :
    isOpenEdgeIdx m (vertexPairs c.1.1) i.1 = true ↔ i ∈ c.1.1.openEdges := by
  have hi_len1 : i.1 < (vertexPairs c.1.1).length := by
    rw [length_vertexPairs]; omega
  have hi_len2 : i.1 + 1 < (vertexPairs c.1.1).length := by
    rw [length_vertexPairs]; omega
  rw [isOpenEdgeIdx, List.getElem?_eq_getElem hi_len1, List.getElem?_eq_getElem hi_len2]
  have hpi : (vertexPairs c.1.1)[i.1]'hi_len1 =
      ((c.1.1.vertex i.castSucc).x, (c.1.1.vertex i.castSucc).y) := by
    simp [vertexPairs, vertex_def]
  have hpi1 : (vertexPairs c.1.1)[i.1 + 1]'hi_len2 =
      ((c.1.1.vertex i.succ).x, (c.1.1.vertex i.succ).y) := by
    simp [vertexPairs, vertex_def]
  rw [hpi, hpi1]
  dsimp only
  rw [← vertexPairs_insertMediant i, List.contains_eq_mem, decide_eq_true_eq, mem_openEdges]
  constructor
  · intro hmem
    obtain ⟨c', hc'p⟩ := exists_coronaDeg_of_mem_enumByDeg_snd hmem
    rw [← eq_of_vertexPairs_eq hc'p]
    exact c'.1.2
  · intro hcor
    exact vertexPairs_mem_enumByDeg
      ⟨⟨c.1.1.insertMediant i, hcor⟩, by rw [m_insertMediant, c.2]⟩

private lemma maxIdxs_card_eq {c : IdealSet} :
    ((List.range (vertexPairs c).length).filter (isMaxIdx (vertexPairs c))).length =
      c.maxSet.card := by
  rw [length_vertexPairs]
  have hcard1 : ((List.range (c.m + 1)).filter (isMaxIdx (vertexPairs c))).length =
      (Finset.univ.filter fun k : Fin (c.m + 1) ↦ isMaxIdx (vertexPairs c) k.1 = true).card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    refine Finset.card_bij (fun k hk ↦ ⟨k, by
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hk; exact hk.1⟩)
      ?_ ?_ ?_
    · intro k hk
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hk
      simp [hk.2]
    · intro a _ b _ hab
      exact congrArg Fin.val hab
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨k.1, by simp [List.mem_toFinset, List.mem_range, k.2, hk], Fin.ext rfl⟩
  rw [hcard1]
  refine Finset.card_bij
    (fun k hk ↦ (isMaxIdx_iff.mp (Finset.mem_filter.mp hk).2).choose) ?_ ?_ ?_
  · intro k hk
    exact (isMaxIdx_iff.mp (Finset.mem_filter.mp hk).2).choose_spec.1
  · intro k₁ hk₁ k₂ hk₂ heq
    have hs₁ := (isMaxIdx_iff.mp (Finset.mem_filter.mp hk₁).2).choose_spec.2
    have hs₂ := (isMaxIdx_iff.mp (Finset.mem_filter.mp hk₂).2).choose_spec.2
    exact c.vertex_injective (hs₁.trans (heq ▸ hs₂.symm))
  · intro v hv
    obtain ⟨k, hk⟩ := c.mem_range_vertex_iff.mpr (.inr (.inr ⟨v, maxSet_subset c hv, rfl⟩))
    have hmax_k : isMaxIdx (vertexPairs c) k.1 = true := isMaxIdx_iff.mpr ⟨v, hv, hk⟩
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax_k⟩, ?_⟩
    have hs := (isMaxIdx_iff.mp hmax_k).choose_spec.2
    exact PosRatPair.toVertex_injective (hs.symm.trans hk)

private lemma closedMaxIdxs_card_eq {m : ℕ} (c : CoronaDeg m) :
    (((List.range (vertexPairs c.1.1).length).filter (isMaxIdx (vertexPairs c.1.1))).filter
      (isClosedMaxIdx m (vertexPairs c.1.1))).length = c.1.1.closedMax.card := by
  rw [length_vertexPairs]
  have hcard1 : (((List.range (c.1.1.m + 1)).filter (isMaxIdx (vertexPairs c.1.1))).filter
        (isClosedMaxIdx m (vertexPairs c.1.1))).length =
      (Finset.univ.filter fun k : Fin (c.1.1.m + 1) ↦
        isClosedMaxIdx m (vertexPairs c.1.1) k.1 = true).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_range.filter _).filter _)]
    refine Finset.card_bij (fun k hk ↦ ⟨k, by
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hk; exact hk.1.1⟩)
      ?_ ?_ ?_
    · intro k hk
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hk
      simp [hk.2]
    · intro a _ b _ hab
      exact congrArg Fin.val hab
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hmax : isMaxIdx (vertexPairs c.1.1) k.1 = true := by
        simp only [isClosedMaxIdx, Bool.and_eq_true] at hk; exact hk.1
      exact ⟨k.1, by simp [List.mem_toFinset, List.mem_range, k.2, hmax, hk],
        Fin.ext rfl⟩
  rw [hcard1]
  refine Finset.card_bij
    (fun k hk ↦ ((isClosedMaxIdx_iff c).mp (Finset.mem_filter.mp hk).2).choose) ?_ ?_ ?_
  · intro k hk
    exact ((isClosedMaxIdx_iff c).mp (Finset.mem_filter.mp hk).2).choose_spec.1
  · intro k₁ hk₁ k₂ hk₂ heq
    have hs₁ := ((isClosedMaxIdx_iff c).mp (Finset.mem_filter.mp hk₁).2).choose_spec.2
    have hs₂ := ((isClosedMaxIdx_iff c).mp (Finset.mem_filter.mp hk₂).2).choose_spec.2
    exact c.1.1.vertex_injective (hs₁.trans (heq ▸ hs₂.symm))
  · intro v hv
    obtain ⟨k, hk⟩ := c.1.1.mem_range_vertex_iff.mpr
      (.inr (.inr ⟨v, c.1.1.closedMax_subset_maxSet hv |> maxSet_subset _, rfl⟩))
    have hcl_k : isClosedMaxIdx m (vertexPairs c.1.1) k.1 = true :=
      (isClosedMaxIdx_iff c).mpr ⟨v, hv, hk⟩
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl_k⟩, ?_⟩
    have hs := ((isClosedMaxIdx_iff c).mp hcl_k).choose_spec.2
    exact PosRatPair.toVertex_injective (hs.symm.trans hk)

lemma openEdgeCount_eq {m : ℕ} (c : CoronaDeg m) :
    openEdgeCount m (vertexPairs c.1.1) = c.1.1.openEdges.card := by
  have : c.1.1.m = m := c.2
  rw [openEdgeCount, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_bij (fun i hi ↦ ⟨i, by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hi; omega⟩) ?_ ?_ ?_
  · intro i hi
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hi
    exact (isOpenEdgeIdx_iff c ⟨i, by omega⟩).mp hi.2
  · intro a _ b _ hab; exact congrArg Fin.val hab
  · intro i hi
    exact ⟨i.1, by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
      exact ⟨by have := i.2; omega, (isOpenEdgeIdx_iff c i).mpr hi⟩, Fin.ext rfl⟩

lemma hZeroPath_eq {m : ℕ} (c : CoronaDeg m) (hcn : c.1.1.carrier.Nonempty) :
    hZeroPath m (vertexPairs c.1.1) = c.1.1.hZero := by
  dsimp only [hZeroPath]
  rw [maxIdxs_card_eq, closedMaxIdxs_card_eq c, hZero_def,
    card_maxSet_eq_card_Phi_add_one hcn]
  omega

lemma hOnePath_eq {m : ℕ} (c : CoronaDeg m) (hm2 : 2 ≤ m) (hcn : c.1.1.carrier.Nonempty) :
    hOnePath m (vertexPairs c.1.1) = c.1.1.hOne := by
  have hm_lt : ¬ m ≤ 1 := by omega
  rw [hOnePath, ite_eq_right hm_lt]
  dsimp only
  rw [maxIdxs_card_eq, openEdgeCount_eq c, hOne_def, card_maxSet_eq_card_Phi_add_one hcn]
  omega

lemma swapCoronaSet_vertexPairs {c : IdealSet} (i : Fin c.m) {v : PosRatPair}
    (hv : v ∈ c.maxSet) (hne : v ≠ (c.isFareyEdge_vertex i).mediant.mother)
    {k : Fin (c.m + 1)} (hk : c.vertex k = (v : FareyVertex)) :
    k.1 ≠ i.1 ∧ k.1 ≠ i.1 + 1 ∧
      vertexPairs (swapCoronaSet c i v hv hne) =
        ((vertexPairs c).take (i.1 + 1) ++
          [((c.vertex i.castSucc).x + (c.vertex i.succ).x,
            (c.vertex i.castSucc).y + (c.vertex i.succ).y)] ++
          (vertexPairs c).drop (i.1 + 1)).eraseIdx (if k.1 < i.1 then k.1 else k.1 + 1) := by
  have hc_ne : c.carrier.Nonempty := ⟨v, maxSet_subset c hv⟩
  have hmo : k.1 ≠ i.1 ∧ k.1 ≠ i.1 + 1 := by
    have hiff := mediant_mother_eq_iff_indices c hc_ne hv hk i
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · exact hne (hiff.mpr (.inr h1.symm)).symm
    · exact hne (hiff.mpr (.inl (by omega))).symm
  have hki := hmo.1; have hki1 := hmo.2
  have hv_ins : v ∈ (c.insertMediant i).maxSet := by
    rw [maxSet_insertMediant c i]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hv⟩)
  let kIns : Fin ((c.insertMediant i).m + 1) :=
    ⟨if k.1 < i.1 then k.1 else k.1 + 1, by
      have := m_insertMediant c i; have := k.2; split_ifs <;> omega⟩
  have hkIns : (c.insertMediant i).vertex kIns = (v : FareyVertex) := by
    rw [vertex_insertMediant]
    by_cases hlt : k.1 < i.1
    · simp only [kIns, hlt, ↓reduceIte, hlt.le, ↓reduceDIte]
      exact hk
    · simp only [kIns, hlt, ↓reduceIte, show ¬ k.1 + 1 ≤ i.1 by omega, ↓reduceDIte,
        show k.1 + 1 ≠ i.1 + 1 by omega]
      exact (congrArg c.vertex (Fin.ext rfl)).trans hk
  have hsw : swapCoronaSet c i v hv hne = (c.insertMediant i).eraseMax hv_ins := by
    ext u; simp only [mem_carrier, mem_swapCoronaSet, mem_eraseMax, mem_insertMediant]
  refine ⟨hki, hki1, ?_⟩
  rw [hsw, vertexPairs_eraseMax hv_ins hkIns, vertexPairs_insertMediant i]

lemma commutesOffDiag_of_path {m : ℕ} (c : CoronaDeg m)
    (hpath : commutesOffDiagPath m (vertexPairs c.1.1) = true) :
    CommutesOffDiag c.1.1 := by
  intro i v hv hne hswap
  have : c.1.1.m = m := c.2
  obtain ⟨k, hk⟩ := c.1.1.mem_range_vertex_iff.mpr
    (.inr (.inr ⟨v, maxSet_subset c.1.1 hv, rfl⟩))
  obtain ⟨hki, hki1, hsw_vp⟩ := swapCoronaSet_vertexPairs i hv hne hk
  have hi_range : i.1 ∈ List.range m := List.mem_range.mpr (by have := i.2; omega)
  have hk_mem : k.1 ∈
      (List.range (vertexPairs c.1.1).length).filter (isMaxIdx (vertexPairs c.1.1)) :=
    List.mem_filter.mpr
      ⟨List.mem_range.mpr (by rw [length_vertexPairs]; exact k.2), isMaxIdx_iff.mpr ⟨v, hv, hk⟩⟩
  simp only [commutesOffDiagPath, List.all_eq_true] at hpath
  have h1 := hpath i.1 hi_range
  have hi_len1 : i.1 < (vertexPairs c.1.1).length := by rw [length_vertexPairs]; omega
  have hi_len2 : i.1 + 1 < (vertexPairs c.1.1).length := by rw [length_vertexPairs]; omega
  rw [List.getElem?_eq_getElem hi_len1, List.getElem?_eq_getElem hi_len2] at h1
  have hpi : (vertexPairs c.1.1)[i.1]'hi_len1 =
      ((c.1.1.vertex i.castSucc).x, (c.1.1.vertex i.castSucc).y) := by
    simp [vertexPairs, vertex_def]
  have hpi1 : (vertexPairs c.1.1)[i.1 + 1]'hi_len2 =
      ((c.1.1.vertex i.succ).x, (c.1.1.vertex i.succ).y) := by
    simp [vertexPairs, vertex_def]
  rw [hpi, hpi1] at h1
  dsimp only at h1
  have h2 := List.all_eq_true.mp h1 k.1 hk_mem
  have hfalse : (k.1 == i.1 || k.1 == i.1 + 1) = false := by
    simp [beq_false_of_ne hki, beq_false_of_ne hki1]
  rw [hfalse, ite_eq_right (by decide)] at h2
  have hswap_m : (swapCoronaSet c.1.1 i v hv hne).m = m := by
    have hc1 := c.1.1.m_def; have hc2 := (swapCoronaSet c.1.1 i v hv hne).m_def
    have hc1' := c.1.1.card_def; have hc2' := (swapCoronaSet c.1.1 i v hv hne).card_def
    have hcard : (swapCoronaSet c.1.1 i v hv hne).card = c.1.1.card := by
      have hv_ins : v ∈ (c.1.1.insertMediant i).maxSet := by
        rw [maxSet_insertMediant c.1.1 i]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hv⟩)
      have hsw : swapCoronaSet c.1.1 i v hv hne = (c.1.1.insertMediant i).eraseMax hv_ins := by
        ext u; simp only [mem_carrier, mem_swapCoronaSet, mem_eraseMax, mem_insertMediant]
      have hcard_ins : (c.1.1.insertMediant i).card = c.1.1.card + 1 := by
        have := (c.1.1.insertMediant i).m_def; have := (c.1.1.insertMediant i).card_def
        have := m_insertMediant c.1.1 i; omega
      have : 0 < (c.1.1.insertMediant i).card :=
        Finset.card_pos.mpr ⟨v, maxSet_subset _ hv_ins⟩
      rw [hsw, card_eraseMax hv_ins, hcard_ins]; omega
    omega
  have hcont : ((enumByDeg m).map Prod.snd).contains
      (((vertexPairs c.1.1).take (i.1 + 1) ++
          [((c.1.1.vertex i.castSucc).x + (c.1.1.vertex i.succ).x,
            (c.1.1.vertex i.castSucc).y + (c.1.1.vertex i.succ).y)] ++
          (vertexPairs c.1.1).drop (i.1 + 1)).eraseIdx
        (if k.1 < i.1 then k.1 else k.1 + 1)) = true := by
    rw [← hsw_vp, List.contains_eq_mem, decide_eq_true_eq]
    exact vertexPairs_mem_enumByDeg ⟨⟨swapCoronaSet c.1.1 i v hv hne, hswap⟩, hswap_m⟩
  rw [ite_eq_left hcont, beq_iff_eq] at h2
  rw [← isOpenEdgeIdx_iff c i, h2, isClosedMaxIdx_iff c]
  constructor
  · rintro ⟨w, hw_cl, hwk⟩
    rwa [PosRatPair.toVertex_injective (hk.symm.trans hwk)]
  · intro hv_cl; exact ⟨v, hv_cl, hk⟩

end SmallCoronas

end IdealSet

end Papers.arxiv_2105_14537

end
