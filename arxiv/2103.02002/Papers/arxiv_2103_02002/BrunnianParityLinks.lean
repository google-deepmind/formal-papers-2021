module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Baudot, "On Information Links",
   arXiv:2103.02002 (v3), https://arxiv.org/abs/2103.02002, DOI:
   https://doi.org/10.1007/978-3-030-80209-7_68. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.arxiv_2103_02002.ConditionalInformation
public import Papers.arxiv_2103_02002.KirkwoodSuperposition

/-!
# Brunnian Parity Distributions and Hypercube Geometry

Formalization of the Boolean parity distributions, $k$-hypercube and Boolean-lattice covering
geometry (Figures 1–2), and fiber cardinality identities from Section 3 (*Information $k$-links*)
of Pierre Baudot, *On Information Links* (`arXiv:2103.02002v3`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.02002».trueCoords`, `Papers.«arxiv-2103.02002».xorParity`,
  `Papers.«arxiv-2103.02002».brunnianParityProb`, `Papers.«arxiv-2103.02002».brunnianParityPMF`,
  `Papers.«arxiv-2103.02002».brunnianParityMeasure`,
  `Papers.«arxiv-2103.02002».brunnianParityMeasure_apply_singleton`: Boolean parity and the two
  chiral $k$-Brunnian parity probability distributions with their `PMF` and `Measure`
  representations and singleton real-measure evaluation.
- `Papers.«arxiv-2103.02002».card_filter_restrict_and_xorParity_eq`,
  `Papers.«arxiv-2103.02002».card_filter_xorParity_eq`: fiber cardinality and parity-splitting
  identities on `Fin k → Bool`.
- `Papers.«arxiv-2103.02002».hammingDist_update_not`,
  `Papers.«arxiv-2103.02002».xorParity_ne_of_hypercubeGraph_adj`,
  `Papers.«arxiv-2103.02002».brunnianParityProb_hypercubeGraph_adj_alternating`,
  `Papers.«arxiv-2103.02002».trueCoords_covBy_iff`: alternating probability coloring on
  `SimpleGraph.hypercubeGraph k` and Hasse covering relation on the Boolean lattice
  `Finset (Fin k)`.
- `Papers.«arxiv-2103.02002».trueCoords_card_add_card`,
  `Papers.«arxiv-2103.02002».xorParity_eq_iff_even_hammingDist`,
  `Papers.«arxiv-2103.02002».brunnianParityProb_eq_iff_even_hammingDist`,
  `Papers.«arxiv-2103.02002».two_le_hammingDist_of_brunnianParityProb_eq`,
  `Papers.«arxiv-2103.02002».brunnianParityProb_three_eq_iff_hammingDist_eq_two`,
  `Papers.«arxiv-2103.02002».brunnianParityProb_four_hammingDist`,
  `Papers.«arxiv-2103.02002».exists_brunnianParityProb_four_eq_hammingDist_four`: Hamming-distance
  parity characterizations for general $k$ and $k = 3, 4$.

## Source correspondence

In `paper1_GSI2021.tex`, Section 3 (lines 106–199):
- Figures 1 & 2 (`\label{3-links}`, `\label{4-links}`, lines 108–136):
  `hammingDist_update_not`, `xorParity_ne_of_hypercubeGraph_adj`,
  `brunnianParityProb_hypercubeGraph_adj_alternating`, `trueCoords_covBy_iff`,
  `trueCoords_card_add_card`, `xorParity_eq_iff_even_hammingDist`,
  `brunnianParityProb_eq_iff_even_hammingDist`, `two_le_hammingDist_of_brunnianParityProb_eq`,
  `brunnianParityProb_three_eq_iff_hammingDist_eq_two`, `brunnianParityProb_four_hammingDist`,
  `exists_brunnianParityProb_four_eq_hammingDist_four`.
- General $k$-Brunnian link parity laws and fiber counts (lines 186–199):
  `trueCoords`, `xorParity`, `card_filter_restrict_and_xorParity_eq`,
  `card_filter_xorParity_eq`, `brunnianParityProb`, `brunnianParityPMF`,
  `brunnianParityMeasure`, `brunnianParityMeasure_apply_singleton`.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_02002

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

section ParityAndHypercube

/-- The finset of coordinates `i : Fin k` at which `x : Fin k → Bool` takes `true`. -/
@[expose] def trueCoords {k : ℕ} (x : Fin k → Bool) : Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k ↦ x i = true)

/-- Definitional unfolding of `trueCoords`. -/
lemma trueCoords_def {k : ℕ} (x : Fin k → Bool) :
    trueCoords x = Finset.univ.filter (fun i : Fin k ↦ x i = true) := rfl

/-- Membership in `trueCoords x` holds if and only if `x i = true`. -/
@[simp, grind =]
lemma mem_trueCoords {k : ℕ} {x : Fin k → Bool} {i : Fin k} :
    i ∈ trueCoords x ↔ x i = true := by simp [trueCoords_def]

/-- The set `trueCoords (fun _ ↦ false)` is empty. -/
@[simp, grind =]
lemma trueCoords_const_false (k : ℕ) : trueCoords (fun _ : Fin k ↦ false) = ∅ := by ext i; simp

/-- Updating coordinate `i` of `x` to `true` inserts `i` into `trueCoords x`. -/
lemma trueCoords_update_true {k : ℕ} (x : Fin k → Bool) (i : Fin k) :
    trueCoords (Function.update x i true) = insert i (trueCoords x) := by
  ext j; by_cases hji : j = i <;> simp [hji]

/-- Updating coordinate `i` of `x` to `false` erases `i` from `trueCoords x`. -/
lemma trueCoords_update_false {k : ℕ} (x : Fin k → Bool) (i : Fin k) :
    trueCoords (Function.update x i false) = (trueCoords x).erase i := by
  ext j; by_cases hji : j = i <;> simp [hji]

/-- **Figure 2 Hasse covering characterization on the Boolean lattice**: `trueCoords x` is covered
by `trueCoords y` in the subset-inclusion order on `Finset (Fin k)` if and only if `x` and `y` are
adjacent in `SimpleGraph.hypercubeGraph k` and `trueCoords x` has strictly smaller cardinality than
`trueCoords y`. -/
theorem trueCoords_covBy_iff {k : ℕ} {x y : Fin k → Bool} :
    trueCoords x ⋖ trueCoords y ↔
      (SimpleGraph.hypercubeGraph k).Adj x y ∧ (trueCoords x).card < (trueCoords y).card := by
  constructor
  · intro hcov
    have hlt : trueCoords x < trueCoords y := hcov.lt
    have hsub : trueCoords x ⊆ trueCoords y := hlt.le
    rcases (Finset.ssubset_iff_of_subset hsub).mp hlt with ⟨i, hi_y, hi_nx⟩
    have hyi : y i = true := mem_trueCoords.mp hi_y
    have hxi : x i = false := Bool.eq_false_iff.mpr fun ht ↦ hi_nx (mem_trueCoords.mpr ht)
    have hEq : insert i (trueCoords x) = trueCoords y := by
      have hins_sub : insert i (trueCoords x) ⊆ trueCoords y := Finset.insert_subset hi_y hsub
      have hssub : trueCoords x ⊂ insert i (trueCoords x) := Finset.ssubset_insert hi_nx
      by_contra hne
      have hlt2 : insert i (trueCoords x) < trueCoords y := lt_of_le_of_ne hins_sub hne
      exact hcov.2 hssub hlt2
    have hupdate : y = Function.update x i (!x i) := by
      ext j
      by_cases hji : j = i
      · subst hji; rw [Function.update_self, hyi, hxi, Bool.not_false]
      · rw [Function.update_of_ne hji]
        have hj_iff : y j = true ↔ x j = true := by
          have hm := Finset.ext_iff.mp hEq j
          simp only [Finset.mem_insert, mem_trueCoords, hji, false_or] at hm
          exact hm.symm
        cases hyj : y j <;> cases hxj : x j <;> simp_all
    refine ⟨SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i, hupdate⟩,
      Finset.card_lt_card hlt⟩
  · rintro ⟨hadj, hcard⟩
    rcases SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp hadj with ⟨i, rfl⟩
    cases hxi : x i
    · have hi_nx : i ∉ trueCoords x := by simp [hxi]
      have hupd : trueCoords (Function.update x i (!false)) = insert i (trueCoords x) := by
        rw [Bool.not_false, trueCoords_update_true]
      rw [hupd]
      refine ⟨Finset.ssubset_insert hi_nx, fun C hC1 hC2 ↦ ?_⟩
      have hcard_xC := Finset.card_lt_card hC1
      have hcard_Cins := Finset.card_lt_card hC2
      rw [Finset.card_insert_of_notMem hi_nx] at hcard_Cins
      omega
    · rw [hxi, Bool.not_true, trueCoords_update_false] at hcard
      have hle : ((trueCoords x).erase i).card ≤ (trueCoords x).card :=
        Finset.card_le_card (Finset.erase_subset i (trueCoords x))
      omega

/-- The Boolean XOR parity of `x : Fin k → Bool` (`true` if `(trueCoords x).card` is odd). -/
@[expose] def xorParity {k : ℕ} (x : Fin k → Bool) : Bool := decide (Odd (trueCoords x).card)

/-- Definitional unfolding of `xorParity`. -/
lemma xorParity_def {k : ℕ} (x : Fin k → Bool) :
    xorParity x = decide (Odd (trueCoords x).card) := rfl

/-- `xorParity x = true` if and only if `(trueCoords x).card` is odd. -/
@[simp, grind =]
lemma xorParity_eq_true_iff {k : ℕ} {x : Fin k → Bool} :
    xorParity x = true ↔ Odd (trueCoords x).card := by simp [xorParity_def]

/-- `xorParity x = false` if and only if `(trueCoords x).card` is even. -/
@[simp, grind =]
lemma xorParity_eq_false_iff {k : ℕ} {x : Fin k → Bool} :
    xorParity x = false ↔ Even (trueCoords x).card := by simp [xorParity_def, Nat.not_odd_iff_even]

/-- The all-`false` tuple has `xorParity` equal to `false`. -/
@[simp, grind =]
theorem xorParity_const_false (k : ℕ) : xorParity (fun _ : Fin k ↦ false) = false := by
  simp [xorParity_def]

/-- Flipping a single coordinate `i` of `x : Fin k → Bool` negates `xorParity x`. -/
@[simp, grind =]
theorem xorParity_update {k : ℕ} (x : Fin k → Bool) (i : Fin k) :
    xorParity (Function.update x i (!x i)) = !xorParity x := by
  have hodd : Odd (trueCoords (Function.update x i (!x i))).card ↔ ¬ Odd (trueCoords x).card := by
    cases hxi : x i
    · have hnot : i ∉ trueCoords x := by simp [hxi]
      rw [Bool.not_false, trueCoords_update_true, Finset.card_insert_of_notMem hnot,
        Nat.odd_add_one]
    · have hmem : i ∈ trueCoords x := by simp [hxi]
      have hcard : (trueCoords x).card = ((trueCoords x).erase i).card + 1 :=
        (Finset.card_erase_add_one hmem).symm
      rw [Bool.not_true, trueCoords_update_false, hcard, Nat.odd_add_one, not_not]
  rw [Bool.eq_iff_iff]; simp [hodd]

private lemma update_not_involutive {k : ℕ} (x : Fin k → Bool) (i : Fin k) :
    Function.update (Function.update x i (!x i)) i (!(Function.update x i (!x i) i)) = x := by
  ext j; by_cases hji : j = i <;> [ (subst hji; simp); simp [hji] ]

/-- For any coordinate subset `S : Finset (Fin k)` and `xS : S → Bool`, the fiber
`{x : Fin k → Bool | S.restrict x = xS}` has cardinality `2 ^ (k - S.card)`. -/
private lemma card_filter_restrict_eq {k : ℕ} (S : Finset (Fin k)) (xS : S → Bool) :
    (Finset.univ.filter (fun x : Fin k → Bool ↦ S.restrict x = xS)).card = 2 ^ (k - S.card) := by
  let e : {x : Fin k → Bool // S.restrict x = xS} ≃ ((Sᶜ : Finset (Fin k)) → Bool) :=
    { toFun := fun x i ↦ x.1 i.1
      invFun := fun y ↦ ⟨fun i ↦ if hi : i ∈ S then xS ⟨i, hi⟩ else y ⟨i, Finset.mem_compl.mpr hi⟩,
        by ext ⟨i, hi⟩; simp [hi]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by ext i; dsimp; split_ifs with hi <;> [ (rw [← hx]; rfl); rfl ]
      right_inv := fun y ↦ by
        ext ⟨i, hi⟩; have hi' : i ∉ S := Finset.mem_compl.mp hi; simp [hi'] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_of_subtype (Finset.univ.filter (fun x : Fin k → Bool ↦ S.restrict x = xS))
    (fun x ↦ by simp), Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    Finset.card_compl, Fintype.card_fin] at hcard
  exact hcard

/-- For any proper coordinate subset `S ≠ Finset.univ`, `xS : S → Bool`, and `b : Bool`, exactly
`2 ^ (k - 1 - S.card)` tuples in the fiber `S.restrict x = xS` satisfy `xorParity x = b`. -/
theorem card_filter_restrict_and_xorParity_eq {k : ℕ} {S : Finset (Fin k)} (hS : S ≠ Finset.univ)
    (xS : S → Bool) (b : Bool) :
    (Finset.univ.filter (fun x : Fin k → Bool ↦ S.restrict x = xS ∧ xorParity x = b)).card =
      2 ^ (k - 1 - S.card) := by
  rcases Finset.nonempty_iff_ne_empty.mpr
    (by simp [Finset.compl_eq_empty_iff, hS] : (Sᶜ : Finset (Fin k)) ≠ ∅) with ⟨i₀, hi₀⟩
  have hi₀S : i₀ ∉ S := Finset.mem_compl.mp hi₀
  let F := Finset.univ.filter (fun x : Fin k → Bool ↦ S.restrict x = xS)
  have hF_split : F.card =
      (F.filter (fun x ↦ xorParity x = b)).card + (F.filter (fun x ↦ ¬(xorParity x = b))).card :=
    (Finset.card_filter_add_card_filter_not (fun x ↦ xorParity x = b)).symm
  have hbij : (F.filter (fun x ↦ xorParity x = b)).card =
      (F.filter (fun x ↦ ¬(xorParity x = b))).card := by
    refine Finset.card_bij' (fun x _ ↦ Function.update x i₀ (!x i₀))
      (fun x _ ↦ Function.update x i₀ (!x i₀)) ?_ ?_
      (fun x _ ↦ update_not_involutive x i₀) (fun x _ ↦ update_not_involutive x i₀)
    · intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxF, hxb⟩
      have hxS : S.restrict x = xS := (Finset.mem_filter.mp hxF).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · ext ⟨j, hj⟩; have hji₀ : j ≠ i₀ := fun h ↦ hi₀S (h ▸ hj)
        simpa [Finset.restrict, hji₀] using congrFun hxS ⟨j, hj⟩
      · rw [xorParity_update, hxb]; exact Bool.not_ne_self b
    · intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxF, hxb⟩
      have hxS : S.restrict x = xS := (Finset.mem_filter.mp hxF).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · ext ⟨j, hj⟩; have hji₀ : j ≠ i₀ := fun h ↦ hi₀S (h ▸ hj)
        simpa [Finset.restrict, hji₀] using congrFun hxS ⟨j, hj⟩
      · rw [xorParity_update]; cases h : xorParity x <;> cases b <;> simp_all
  have hF_card : F.card = 2 ^ (k - S.card) := card_filter_restrict_eq S xS
  have hlt : S.card < k := by
    have hle : S.card ≤ Fintype.card (Fin k) := Finset.card_le_univ S; rw [Fintype.card_fin] at hle
    exact lt_of_le_of_ne hle fun hEq ↦ hS (Finset.eq_univ_of_card S (by simpa using hEq))
  have hexp : k - S.card = (k - 1 - S.card) + 1 := by omega
  have hfilter_eq : F.filter (fun x ↦ xorParity x = b) =
      Finset.univ.filter (fun x : Fin k → Bool ↦ S.restrict x = xS ∧ xorParity x = b) :=
    Finset.filter_filter _ _ _
  rw [← hfilter_eq] at *; rw [hF_card, hexp, pow_succ, ← hbij] at hF_split; omega

/-- For `1 ≤ k` and `b : Bool`, `2 ^ (k - 1)` elements of `Fin k → Bool` have `xorParity x = b`. -/
theorem card_filter_xorParity_eq {k : ℕ} (hk : 1 ≤ k) (b : Bool) :
    (Finset.univ.filter (fun x : Fin k → Bool ↦ xorParity x = b)).card = 2 ^ (k - 1) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hempty : (∅ : Finset (Fin k)) ≠ Finset.univ := Finset.univ_nonempty.ne_empty.symm
  let x₀ : (∅ : Finset (Fin k)) → Bool := fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)
  have h := card_filter_restrict_and_xorParity_eq hempty x₀ b
  have hfilt : Finset.univ.filter (fun x : Fin k → Bool ↦
      (∅ : Finset (Fin k)).restrict x = x₀ ∧ xorParity x = b) =
      Finset.univ.filter (fun x : Fin k → Bool ↦ xorParity x = b) :=
    Finset.filter_congr fun x _ ↦ by simp [Subsingleton.elim ((∅ : Finset (Fin k)).restrict x) x₀]
  simpa [hfilt] using h

/-- The $k$-Brunnian parity probability distribution on `Fin k → Bool` of chirality `b : Bool`. -/
@[expose] def brunnianParityProb (k : ℕ) (b : Bool) (x : Fin k → Bool) : ℝ :=
  if xorParity x = b then 1 / (2 : ℝ) ^ (k - 1) else 0

/-- Definitional unfolding of `brunnianParityProb`. -/
lemma brunnianParityProb_def (k : ℕ) (b : Bool) (x : Fin k → Bool) :
    brunnianParityProb k b x = if xorParity x = b then 1 / (2 : ℝ) ^ (k - 1) else 0 := rfl

/-- The $k$-Brunnian parity distribution is pointwise nonnegative. -/
theorem brunnianParityProb_nonneg (k : ℕ) (b : Bool) (x : Fin k → Bool) :
    0 ≤ brunnianParityProb k b x := by
  rw [brunnianParityProb_def]; split_ifs <;> [positivity; exact le_rfl]

/-- For `1 ≤ k`, the atomic probabilities of `brunnianParityProb k b` sum to `1`. -/
@[simp, grind =]
theorem sum_brunnianParityProb_eq_one {k : ℕ} (hk : 1 ≤ k) (b : Bool) :
    ∑ x : Fin k → Bool, brunnianParityProb k b x = 1 := by
  simp only [brunnianParityProb_def, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [card_filter_xorParity_eq hk b, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_one_div_cancel (pow_ne_zero (k - 1) (by norm_num))

/-- For `1 ≤ k` and `b : Bool`, `brunnianParityProb k b` is a valid probability distribution. -/
theorem isProbDist_brunnianParityProb {k : ℕ} (hk : 1 ≤ k) (b : Bool) :
    IsProbDist (brunnianParityProb k b) :=
  isProbDist_iff.mpr ⟨brunnianParityProb_nonneg k b, sum_brunnianParityProb_eq_one hk b⟩

/-- The `PMF (Fin k → Bool)` carrier of the $k$-Brunnian parity probability distribution. -/
@[expose] def brunnianParityPMF (k : ℕ) (hk : 1 ≤ k) (b : Bool) : PMF (Fin k → Bool) :=
  (isProbDist_brunnianParityProb (k := k) hk b).toPMF

/-- Definitional unfolding of `brunnianParityPMF`. -/
lemma brunnianParityPMF_def (k : ℕ) (hk : 1 ≤ k) (b : Bool) :
    brunnianParityPMF k hk b = (isProbDist_brunnianParityProb (k := k) hk b).toPMF := rfl

/-- Evaluating `(brunnianParityPMF k hk b x).toReal` recovers `brunnianParityProb k b x`. -/
@[simp, grind =]
theorem toReal_brunnianParityPMF_apply {k : ℕ} (hk : 1 ≤ k) (b : Bool) (x : Fin k → Bool) :
    (brunnianParityPMF k hk b x).toReal = brunnianParityProb k b x :=
  (isProbDist_brunnianParityProb hk b).toReal_toPMF_apply x

/-- The probability `Measure (Fin k → Bool)` carrier of the $k$-Brunnian parity distribution. -/
@[expose] def brunnianParityMeasure (k : ℕ) (hk : 1 ≤ k) (b : Bool) : Measure (Fin k → Bool) :=
  (brunnianParityPMF k hk b).toMeasure

/-- Definitional unfolding of `brunnianParityMeasure`. -/
lemma brunnianParityMeasure_def (k : ℕ) (hk : 1 ≤ k) (b : Bool) :
    brunnianParityMeasure k hk b = (brunnianParityPMF k hk b).toMeasure := rfl

instance instIsProbabilityMeasureBrunnianParityMeasure {k : ℕ} (hk : 1 ≤ k) (b : Bool) :
    IsProbabilityMeasure (brunnianParityMeasure k hk b) := by
  dsimp [brunnianParityMeasure]; infer_instance

/-- Evaluating `(brunnianParityMeasure k hk b).real {x}` recovers `brunnianParityProb k b x`. -/
@[simp, grind =]
theorem brunnianParityMeasure_apply_singleton {k : ℕ} (hk : 1 ≤ k) (b : Bool)
    (x : Fin k → Bool) :
    (brunnianParityMeasure k hk b).real {x} = brunnianParityProb k b x := by
  rw [Measure.real, brunnianParityMeasure_def,
    (brunnianParityPMF k hk b).toMeasure_apply_singleton x (measurableSet_singleton x),
    toReal_brunnianParityPMF_apply]

/-- The two chiral $k$-Brunnian parity distributions are distinct for all `k : ℕ`. -/
theorem brunnianParityProb_false_ne_true (k : ℕ) :
    brunnianParityProb k false ≠ brunnianParityProb k true := by
  intro hEq; have heval := congrFun hEq (fun _ : Fin k ↦ false)
  simp only [brunnianParityProb_def, xorParity_const_false, ↓reduceIte, Bool.false_eq_true] at heval
  exact (one_div_ne_zero (pow_ne_zero (k - 1) (by norm_num : (2 : ℝ) ≠ 0))) heval

/-- Flipping coordinate `i` of `x : Fin k → Bool` gives a vertex at Hamming distance `1`. -/
theorem hammingDist_update_not {k : ℕ} (x : Fin k → Bool) (i : Fin k) :
    hammingDist x (Function.update x i (!x i)) = 1 := by
  rw [hammingDist, Finset.card_eq_one]; refine ⟨i, ?_⟩; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  by_cases hji : j = i <;> [ (subst hji; simp); simp [hji] ]

/-- Adjacent vertices in `SimpleGraph.hypercubeGraph k` have opposite Boolean parities
(`xorParity`). -/
theorem xorParity_ne_of_hypercubeGraph_adj {k : ℕ} {x y : Fin k → Bool}
    (hadj : (SimpleGraph.hypercubeGraph k).Adj x y) : xorParity x ≠ xorParity y := by
  rcases SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp hadj with ⟨i, rfl⟩
  rw [xorParity_update]; exact (Bool.not_ne_self (xorParity x)).symm

/-- **Bipartite probability covering property of `brunnianParityProb`**: along any edge of
`SimpleGraph.hypercubeGraph k`, mass $1 / 2^{k-1}$ connects only to mass $0$, and conversely. -/
theorem brunnianParityProb_hypercubeGraph_adj_alternating {k : ℕ} (b : Bool)
    {x y : Fin k → Bool} (hadj : (SimpleGraph.hypercubeGraph k).Adj x y) :
    (brunnianParityProb k b x = 1 / (2 : ℝ) ^ (k - 1) ↔ brunnianParityProb k b y = 0) ∧
      (brunnianParityProb k b x = 0 ↔ brunnianParityProb k b y = 1 / (2 : ℝ) ^ (k - 1)) := by
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (k - 1) := by positivity
  rcases SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp hadj with ⟨i, rfl⟩
  simp only [brunnianParityProb_def, xorParity_update]
  cases xorParity x <;> cases b <;>
    first
      | exact ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl⟩,
          ⟨fun h ↦ by dsimp at h; linarith, fun h ↦ by dsimp at h; linarith⟩⟩
      | exact ⟨⟨fun h ↦ by dsimp at h; linarith, fun h ↦ by dsimp at h; linarith⟩,
          ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

/-- For any `x, y : Fin k → Bool`, `(trueCoords x).card + (trueCoords y).card` equals
`2 * (trueCoords x ∩ trueCoords y).card + hammingDist x y`. -/
theorem trueCoords_card_add_card {k : ℕ} (x y : Fin k → Bool) :
    (trueCoords x).card + (trueCoords y).card =
      2 * (trueCoords x ∩ trueCoords y).card + hammingDist x y := by
  have hx := (Finset.card_inter_add_card_sdiff (trueCoords x) (trueCoords y)).symm
  have hy := (Finset.card_inter_add_card_sdiff (trueCoords y) (trueCoords x)).symm
  rw [Finset.inter_comm (trueCoords y) (trueCoords x)] at hy
  have hdisj : Disjoint (trueCoords x \ trueCoords y) (trueCoords y \ trueCoords x) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hunion : (trueCoords x \ trueCoords y) ∪ (trueCoords y \ trueCoords x) =
      Finset.univ.filter (fun i : Fin k ↦ x i ≠ y i) := by
    ext i; simp only [Finset.mem_union, Finset.mem_sdiff, mem_trueCoords, Finset.mem_filter,
      Finset.mem_univ, true_and]; cases x i <;> cases y i <;> simp
  have hham : hammingDist x y =
      (trueCoords x \ trueCoords y).card + (trueCoords y \ trueCoords x).card := by
    rw [hammingDist, ← hunion, Finset.card_union_of_disjoint hdisj]
  omega

/-- Two binary tuples `x, y : Fin k → Bool` have equal parity iff their Hamming distance is even. -/
theorem xorParity_eq_iff_even_hammingDist {k : ℕ} (x y : Fin k → Bool) :
    xorParity x = xorParity y ↔ Even (hammingDist x y) := by
  have hsum := trueCoords_card_add_card x y
  rw [Bool.eq_iff_iff, xorParity_eq_true_iff, xorParity_eq_true_iff]
  simp only [Nat.odd_iff, Nat.even_iff]; omega

/-- Two binary tuples `x, y : Fin k → Bool` have equal probability under `brunnianParityProb k b`
if and only if their Hamming distance is even. -/
theorem brunnianParityProb_eq_iff_even_hammingDist (k : ℕ) (b : Bool) (x y : Fin k → Bool) :
    brunnianParityProb k b x = brunnianParityProb k b y ↔ Even (hammingDist x y) := by
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (k - 1) := by positivity
  rw [← xorParity_eq_iff_even_hammingDist, brunnianParityProb_def, brunnianParityProb_def]
  cases xorParity x <;> cases xorParity y <;> cases b <;>
    first | exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩ |
      exact ⟨fun h ↦ by dsimp at h; linarith, fun h ↦ Bool.noConfusion h⟩

/-- Distinct vertices `x ≠ y : Fin k → Bool` of equal `brunnianParityProb k b` mass have even
Hamming distance at least `2`. -/
theorem two_le_hammingDist_of_brunnianParityProb_eq {k : ℕ} {b : Bool} {x y : Fin k → Bool}
    (hne : x ≠ y) (hprob : brunnianParityProb k b x = brunnianParityProb k b y) :
    Even (hammingDist x y) ∧ 2 ≤ hammingDist x y := by
  have hev := (brunnianParityProb_eq_iff_even_hammingDist k b x y).mp hprob
  have hpos : 0 < hammingDist x y := hammingDist_pos.mpr hne
  rcases hev with ⟨m, hm⟩; exact ⟨⟨m, hm⟩, by omega⟩

/-- On the 3-cube `Fin 3 → Bool`, distinct vertices `x ≠ y` have equal probability under
`brunnianParityProb 3 b` if and only if `hammingDist x y = 2`. -/
theorem brunnianParityProb_three_eq_iff_hammingDist_eq_two (b : Bool) {x y : Fin 3 → Bool}
    (hne : x ≠ y) :
    brunnianParityProb 3 b x = brunnianParityProb 3 b y ↔ hammingDist x y = 2 := by
  rw [brunnianParityProb_eq_iff_even_hammingDist]
  have hpos : 0 < hammingDist x y := hammingDist_pos.mpr hne
  have hle : hammingDist x y ≤ 3 := by simpa using (hammingDist_le_card_fintype (x := x) (y := y))
  exact ⟨fun ⟨m, hm⟩ ↦ by omega, fun h2 ↦ h2 ▸ even_two⟩

/-- On the 4-cube `Fin 4 → Bool`, distinct vertices `x ≠ y` with equal probability under
`brunnianParityProb 4 b` have Hamming distance `2` or `4` (clarifying Figure 2). -/
theorem brunnianParityProb_four_hammingDist (b : Bool) {x y : Fin 4 → Bool}
    (hne : x ≠ y) (hprob : brunnianParityProb 4 b x = brunnianParityProb 4 b y) :
    hammingDist x y = 2 ∨ hammingDist x y = 4 := by
  have ⟨⟨m, hm⟩, hge⟩ := two_le_hammingDist_of_brunnianParityProb_eq hne hprob
  have hle : hammingDist x y ≤ 4 := by simpa using (hammingDist_le_card_fintype (x := x) (y := y))
  omega

/-- Antipodal pairs on the 4-cube witness that `hammingDist x y = 4` occurs among distinct vertices
of equal `brunnianParityProb 4 b` probability. -/
theorem exists_brunnianParityProb_four_eq_hammingDist_four (b : Bool) :
    ∃ x y : Fin 4 → Bool, x ≠ y ∧ brunnianParityProb 4 b x = brunnianParityProb 4 b y ∧
      hammingDist x y = 4 := by
  refine ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h 0), ?_, by decide⟩
  rw [brunnianParityProb_eq_iff_even_hammingDist]
  have h4 : hammingDist (fun _ : Fin 4 ↦ false) (fun _ ↦ true) = 4 := by decide
  rw [h4]; exact ⟨2, by norm_num⟩

end ParityAndHypercube

end Papers.arxiv_2103_02002

end
