module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Marc A. Schweitzer, Lukas
   Troska, "A Dimension-Oblivious Domain Decomposition Method Based on Space-Filling Curves",
   arXiv:2110.11211, https://arxiv.org/abs/2110.11211, DOI: https://doi.org/10.1137/21m1454481.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Holder.HilbertCurve.Discrete
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2110_11211.CombinationMethod

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-!
# Space-Filling Curve Grid Ordering, Balanced 1D Partitioning, and Algebraic Coarse Restriction

Formalizes the anisotropic discrete Hilbert-curve ordering, balanced contiguous 1D partitioning,
and `q`-per-subdomain algebraic coarse restriction of Section 3 (`method.tex`) from M. Griebel,
M. A. Schweitzer, and L. Troska, *"A dimension-oblivious domain decomposition method based on
space-filling curves"*, SISC 2023 (`arXiv:2110.11211v3`) under standard Lean axioms:

1. **Anisotropic interior grid embedding and discrete Hilbert ordering**: interior grid carrier
   `Papers.arxiv_2110_11211.AnisoInteriorGrid`, finest isotropic resolution
   `Papers.arxiv_2110_11211.sfcMaxLevel`, dyadic cube embedding
   `Papers.arxiv_2110_11211.anisoGridToCube`, injective discrete Hilbert keys
   `Papers.arxiv_2110_11211.hilbertGridKey`, strict total comparison order
   `Papers.arxiv_2110_11211.hilbertGridLt`, and strictly monotone enumeration equivalence
   `Papers.arxiv_2110_11211.hilbertGridEquiv`.
2. **Balanced contiguous 1D partitioning and initial disjoint subdomains**: block sizes
   `Papers.arxiv_2110_11211.balancedBlockSize` differing by at most `1`, cumulative offsets
   `Papers.arxiv_2110_11211.balancedBlockOffset`, contiguous index blocks
   `Papers.arxiv_2110_11211.balancedBlock`, and induced disjoint subdomains
   `Papers.arxiv_2110_11211.sfcDisjointSubdomain` partitioning any finite index set `V`.
3. **Algebraic `q`-per-subdomain coarse space restriction**: coarse sub-block sizes
   `Papers.arxiv_2110_11211.sfcCoarseBlockSize`, coarse cells
   `Papers.arxiv_2110_11211.sfcCoarseSubdomain`, piecewise-constant indicator restriction
   matrices `Papers.arxiv_2110_11211.sfcCoarseRestriction` and
   `Papers.arxiv_2110_11211.sfcCoarseRestrictionFlat`, orthogonal diagonal Gram identity
   `R_0 R_0ᵀ = diag(Ñ_{i, m})`, prolongation injectivity (full row rank), and constant
   reproduction.

## Main declarations

- `Papers.arxiv_2110_11211.AnisoInteriorGrid`, `Papers.arxiv_2110_11211.sfcMaxLevel`,
  `Papers.arxiv_2110_11211.anisoGridToCube`, `Papers.arxiv_2110_11211.hilbertGridKey`,
  `Papers.arxiv_2110_11211.hilbertGridLt`, `Papers.arxiv_2110_11211.hilbertGridEquiv`,
  `Papers.arxiv_2110_11211.hilbertGridEquiv_strictMono`.
- `Papers.arxiv_2110_11211.balancedBlockSize`, `Papers.arxiv_2110_11211.balancedBlockOffset`,
  `Papers.arxiv_2110_11211.balancedBlock`, `Papers.arxiv_2110_11211.sum_balancedBlockSize`,
  `Papers.arxiv_2110_11211.abs_balancedBlockSize_sub_le`,
  `Papers.arxiv_2110_11211.existsUnique_mem_balancedBlock`,
  `Papers.arxiv_2110_11211.sfcDisjointSubdomain`,
  `Papers.arxiv_2110_11211.biUnion_sfcDisjointSubdomain`.
- `Papers.arxiv_2110_11211.sfcCoarseBlockSize`, `Papers.arxiv_2110_11211.sfcCoarseBlock`,
  `Papers.arxiv_2110_11211.sfcCoarseSubdomain`,
  `Papers.arxiv_2110_11211.sfcCoarseRestriction`,
  `Papers.arxiv_2110_11211.sfcCoarseRestrictionFlat`,
  `Papers.arxiv_2110_11211.sfcCoarseRestriction_transpose_mulVec_injective`,
  `Papers.arxiv_2110_11211.sfcCoarseRestriction_transpose_mulVec_one`,
  `Papers.arxiv_2110_11211.sfcCoarseRestriction_mul_transpose`.

## Source correspondence

- `method.tex`:
  - Lines 122–143 & 363–381, ``, ``: `AnisoInteriorGrid`,
    `card_anisoInteriorGrid`, `sfcMaxLevel`, `anisoGridToCube`, `hilbertGridKey`,
    `hilbertGridLt`, `isStrictTotalOrder_hilbertGridLt`, `hilbertGridEquiv`,
    `hilbertGridEquiv_strictMono`.
  - Lines 138–143 & 370–372, ``: `balancedBlockSize`, `balancedBlockOffset`,
    `balancedBlock`, `sum_balancedBlockSize`, `abs_balancedBlockSize_sub_le`,
    `disjoint_balancedBlock`, `biUnion_balancedBlock`, `existsUnique_mem_balancedBlock`,
    `sfcDisjointSubdomain`, `disjoint_sfcDisjointSubdomain`, `biUnion_sfcDisjointSubdomain`.
  - Lines 282–309 & 377, ``: `sfcCoarseBlockSize`, `sfcCoarseBlock`,
    `sfcCoarseSubdomain`, `sfcCoarseRestriction`, `sfcCoarseRestrictionFlat`,
    `sfcCoarseRestriction_transpose_mulVec_injective`,
    `sfcCoarseRestriction_transpose_mulVec_one`, `sfcCoarseRestriction_mul_transpose`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_11211

open PaperLib
open scoped Matrix

/-! ### 1. Anisotropic Grid Embedding and Discrete Hilbert Curve Ordering -/

section HilbertOrdering
/-- Finite carrier of interior Dirichlet grid indices `0 ≤ k_j < 2 ^ l_j - 1` for level `l`. -/
abbrev AnisoInteriorGrid {d : ℕ} (l : Fin d → ℕ) : Type := ∀ j : Fin d, Fin (2 ^ l j - 1)
/-- Cardinality of `AnisoInteriorGrid l` equals `interiorGridDOF l`. -/
theorem card_anisoInteriorGrid {d : ℕ} (l : Fin d → ℕ) :
    Fintype.card (AnisoInteriorGrid l) = interiorGridDOF l := by
  rw [Fintype.card_pi, interiorGridDOF_def]; simp

/-- Finest isotropic Hilbert-curve resolution `max_j l_j` associated to `l : Fin d → ℕ`. -/
def sfcMaxLevel {d : ℕ} (l : Fin d → ℕ) : ℕ := Finset.univ.sup l
theorem sfcMaxLevel_def {d : ℕ} (l : Fin d → ℕ) : sfcMaxLevel l = Finset.univ.sup l := by rfl
@[simp, grind =] theorem sfcMaxLevel_le_iff {d : ℕ} (l : Fin d → ℕ) (n : ℕ) :
    sfcMaxLevel l ≤ n ↔ ∀ j : Fin d, l j ≤ n := by rw [sfcMaxLevel_def]; simp
/-- Every coordinate level `l j` is bounded above by `sfcMaxLevel l`. -/
theorem le_sfcMaxLevel {d : ℕ} (l : Fin d → ℕ) (j : Fin d) : l j ≤ sfcMaxLevel l := by
  rw [sfcMaxLevel_def]; exact Finset.le_sup (f := l) (Finset.mem_univ j)

section LevelBound
variable {d n : ℕ} {l : Fin d → ℕ}
/-- Scaled coordinate embedding `((x j).1 + 1) * 2 ^ (n - l j)` into `Fin d → Fin (2 ^ n)`. -/
def anisoGridToCube (hl : ∀ j, l j ≤ n) (x : ∀ j : Fin d, Fin (2 ^ l j - 1)) :
    Fin d → Fin (2 ^ n) :=
  fun j ↦ ⟨((x j).1 + 1) * 2 ^ (n - l j), by
    have hlt : (x j).1 + 1 < 2 ^ l j := by have := (x j).2; omega
    calc ((x j).1 + 1) * 2 ^ (n - l j)
        < 2 ^ l j * 2 ^ (n - l j) := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
      _ = 2 ^ n := by rw [← Nat.pow_add, Nat.add_sub_of_le (hl j)]⟩
theorem anisoGridToCube_def (hl : ∀ j, l j ≤ n) (x : ∀ j : Fin d, Fin (2 ^ l j - 1))
    (j : Fin d) : (anisoGridToCube hl x j).1 = ((x j).1 + 1) * 2 ^ (n - l j) := by rfl
@[simp, grind =] theorem val_anisoGridToCube_apply (hl : ∀ j, l j ≤ n)
    (x : ∀ j : Fin d, Fin (2 ^ l j - 1)) (j : Fin d) :
    (anisoGridToCube hl x j).1 = ((x j).1 + 1) * 2 ^ (n - l j) := by rfl
/-- `anisoGridToCube` is injective for every level bound `∀ j, l j ≤ n`. -/
theorem anisoGridToCube_injective (hl : ∀ j, l j ≤ n) :
    Function.Injective (anisoGridToCube hl) := by
  intro x y hxy; funext j
  have hj := congrArg Fin.val (congrFun hxy j)
  rw [val_anisoGridToCube_apply, val_anisoGridToCube_apply] at hj
  have hcancel := Nat.mul_right_cancel (Nat.two_pow_pos (n - l j)) hj
  exact Fin.ext (by omega)

/-- Discrete Hilbert-curve key in `Fin (2 ^ (d * n))` assigned to `x` at resolution `n`. -/
def hilbertGridKey (hl : ∀ j, l j ≤ n) (x : ∀ j : Fin d, Fin (2 ^ l j - 1)) :
    Fin (2 ^ (d * n)) :=
  HilbertCurve.hilbertDiscreteInv d n (anisoGridToCube hl x)
theorem hilbertGridKey_def (hl : ∀ j, l j ≤ n) (x : ∀ j : Fin d, Fin (2 ^ l j - 1)) :
    hilbertGridKey hl x = HilbertCurve.hilbertDiscreteInv d n (anisoGridToCube hl x) := by rfl
/-- Distinct anisotropic interior grid points have distinct discrete Hilbert keys. -/
theorem hilbertGridKey_injective (hl : ∀ j, l j ≤ n) :
    Function.Injective (hilbertGridKey hl) := by
  exact (Function.LeftInverse.injective (HilbertCurve.hilbertDiscrete_hilbertDiscreteInv d n)).comp
    (anisoGridToCube_injective hl)
end LevelBound

/-- Strict space-filling curve comparison relation on `∀ j : Fin d, Fin (2 ^ l j - 1)` induced
by discrete Hilbert keys at resolution `sfcMaxLevel l`. -/
def hilbertGridLt {d : ℕ} (l : Fin d → ℕ) (x y : ∀ j : Fin d, Fin (2 ^ l j - 1)) : Prop :=
  hilbertGridKey (le_sfcMaxLevel l) x < hilbertGridKey (le_sfcMaxLevel l) y
theorem hilbertGridLt_def {d : ℕ} (l : Fin d → ℕ) (x y : ∀ j : Fin d, Fin (2 ^ l j - 1)) :
    hilbertGridLt l x y ↔
      hilbertGridKey (le_sfcMaxLevel l) x < hilbertGridKey (le_sfcMaxLevel l) y := by rfl
@[simp, grind =] theorem hilbertGridLt_iff {d : ℕ} (l : Fin d → ℕ)
    (x y : ∀ j : Fin d, Fin (2 ^ l j - 1)) :
    hilbertGridLt l x y ↔
      hilbertGridKey (le_sfcMaxLevel l) x < hilbertGridKey (le_sfcMaxLevel l) y := by rfl
/-- `hilbertGridLt l` is a strict total order on the anisotropic interior grid. -/
theorem isStrictTotalOrder_hilbertGridLt {d : ℕ} (l : Fin d → ℕ) :
    IsStrictTotalOrder (∀ j : Fin d, Fin (2 ^ l j - 1)) (hilbertGridLt l) where
  trichotomous x y hxy hyx := by
    rw [hilbertGridLt_iff] at hxy hyx
    exact hilbertGridKey_injective (le_sfcMaxLevel l)
      (le_antisymm (not_lt.mp hyx) (not_lt.mp hxy))
  irrefl _ h := by rw [hilbertGridLt_iff] at h; exact lt_irrefl _ h
  trans _ _ _ h₁ h₂ := by rw [hilbertGridLt_iff] at h₁ h₂ ⊢; exact lt_trans h₁ h₂

/-- Sorted space-filling curve bijection `Fin (interiorGridDOF l) ≃ AnisoInteriorGrid l`
enumerating interior grid points in ascending order of their discrete Hilbert keys at resolution
`sfcMaxLevel l`. -/
noncomputable def hilbertGridEquiv {d : ℕ} (l : Fin d → ℕ) :
    Fin (interiorGridDOF l) ≃ (∀ j : Fin d, Fin (2 ^ l j - 1)) :=
  let S : Finset (Fin (2 ^ (d * sfcMaxLevel l))) :=
    Finset.univ.map ⟨hilbertGridKey (le_sfcMaxLevel l),
      hilbertGridKey_injective (le_sfcMaxLevel l)⟩
  have hS : S.card = interiorGridDOF l := by
    rw [Finset.card_map, Finset.card_univ, card_anisoInteriorGrid]
  let eImg : (∀ j : Fin d, Fin (2 ^ l j - 1)) ≃ S :=
    (Equiv.ofInjective (hilbertGridKey (le_sfcMaxLevel l))
      (hilbertGridKey_injective (le_sfcMaxLevel l))).trans
      (Equiv.subtypeEquivRight fun k ↦ by simp [S])
  (S.orderIsoOfFin hS).toEquiv.trans eImg.symm
/-- `hilbertGridEquiv l` enumerates grid points strictly monotonically by discrete Hilbert key. -/
theorem hilbertGridEquiv_strictMono {d : ℕ} (l : Fin d → ℕ) :
    StrictMono (fun r ↦ hilbertGridKey (le_sfcMaxLevel l) (hilbertGridEquiv l r)) := by
  let S : Finset (Fin (2 ^ (d * sfcMaxLevel l))) :=
    Finset.univ.map ⟨hilbertGridKey (le_sfcMaxLevel l),
      hilbertGridKey_injective (le_sfcMaxLevel l)⟩
  have hS : S.card = interiorGridDOF l := by
    rw [Finset.card_map, Finset.card_univ, card_anisoInteriorGrid]
  have hkey : ∀ r : Fin (interiorGridDOF l),
      hilbertGridKey (le_sfcMaxLevel l) (hilbertGridEquiv l r) = S.orderEmbOfFin hS r :=
    fun r ↦ by simp [hilbertGridEquiv, S, Equiv.apply_ofInjective_symm]
  intro r₁ r₂ hr; dsimp only; rw [hkey r₁, hkey r₂]; exact (S.orderEmbOfFin hS).strictMono hr
@[grind =] theorem hilbertGridLt_hilbertGridEquiv_iff {d : ℕ} (l : Fin d → ℕ)
    {r₁ r₂ : Fin (interiorGridDOF l)} :
    hilbertGridLt l (hilbertGridEquiv l r₁) (hilbertGridEquiv l r₂) ↔ r₁ < r₂ := by
  rw [hilbertGridLt_iff]; exact (hilbertGridEquiv_strictMono l).lt_iff_lt
end HilbertOrdering

/-! ### 2. Balanced Contiguous 1D Partitioning and Initial Disjoint Subdomains -/

section BalancedPartition
/-- Size `Ñ_i = ⌊N / P⌋ + [i < N mod P]` of the `i`-th balanced contiguous 1D block. -/
def balancedBlockSize (N P : ℕ) (i : Fin P) : ℕ := N / P + if i.1 < N % P then 1 else 0
theorem balancedBlockSize_def (N P : ℕ) (i : Fin P) :
    balancedBlockSize N P i = N / P + if i.1 < N % P then 1 else 0 := by rfl
@[simp, grind =] theorem balancedBlockSize_of_lt_mod {N P : ℕ} {i : Fin P} (h : i.1 < N % P) :
    balancedBlockSize N P i = N / P + 1 := by rw [balancedBlockSize_def]; simp [h]
@[simp, grind =] theorem balancedBlockSize_of_mod_le {N P : ℕ} {i : Fin P} (h : N % P ≤ i.1) :
    balancedBlockSize N P i = N / P := by rw [balancedBlockSize_def]; simp [not_lt.mpr h]
/-- When `P` divides `N` (`N % P = 0`), every balanced block has exact size `N / P`. -/
theorem balancedBlockSize_of_dvd {N P : ℕ} (h : N % P = 0) (i : Fin P) :
    balancedBlockSize N P i = N / P := balancedBlockSize_of_mod_le (by omega)
private lemma div_le_balancedBlockSize (N P : ℕ) (i : Fin P) :
    N / P ≤ balancedBlockSize N P i := by rw [balancedBlockSize_def]; omega
private lemma balancedBlockSize_le_div_add_one (N P : ℕ) (i : Fin P) :
    balancedBlockSize N P i ≤ N / P + 1 := by rw [balancedBlockSize_def]; split_ifs <;> omega
/-- Load-balance bound: any two balanced block sizes differ by at most `1`. -/
theorem abs_balancedBlockSize_sub_le (N P : ℕ) (i j : Fin P) :
    |(balancedBlockSize N P i : ℤ) - (balancedBlockSize N P j : ℤ)| ≤ 1 := by
  have hi1 := div_le_balancedBlockSize N P i; have hi2 := balancedBlockSize_le_div_add_one N P i
  have hj1 := div_le_balancedBlockSize N P j; have hj2 := balancedBlockSize_le_div_add_one N P j
  rw [abs_le]; omega
/-- Whenever `P ≤ N`, every balanced block has size at least `1`. -/
theorem balancedBlockSize_pos {N P : ℕ} (hPN : P ≤ N) (i : Fin P) :
    1 ≤ balancedBlockSize N P i := by
  exact le_trans (Nat.div_pos hPN (lt_of_le_of_lt (Nat.zero_le i.1) i.2))
    (div_le_balancedBlockSize N P i)

/-- Cumulative starting offset `∑_{j < i} Ñ_j` of the `i`-th balanced 1D block. -/
def balancedBlockOffset (N P : ℕ) (i : Fin P) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), balancedBlockSize N P j
theorem balancedBlockOffset_def (N P : ℕ) (i : Fin P) :
    balancedBlockOffset N P i = ∑ j ∈ Finset.univ.filter (· < i), balancedBlockSize N P j := by rfl
@[simp, grind =] theorem balancedBlockOffset_zero (N P : ℕ) [NeZero P] :
    balancedBlockOffset N P 0 = 0 := by
  rw [balancedBlockOffset_def]
  exact Finset.sum_eq_zero fun j hj ↦ (Nat.not_lt_zero j.1 (Finset.mem_filter.mp hj).2).elim
/-- For `1 ≤ P`, the sum of all `P` balanced block sizes equals `N`. -/
theorem sum_balancedBlockSize {N P : ℕ} (hP : 1 ≤ P) :
    ∑ i : Fin P, balancedBlockSize N P i = N := by
  simp only [balancedBlockSize_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Finset.sum_boole, Nat.cast_id]
  have hrem_lt : N % P < P := Nat.mod_lt N hP
  have hcard : (Finset.univ.filter fun x : Fin P ↦ x.1 < N % P).card = N % P := by
    refine (Finset.card_bij (t := Finset.range (N % P)) (fun x _ ↦ x.1)
      (fun x hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ heq ↦ Fin.ext heq) fun m hm ↦ ?_).trans (Finset.card_range _)
    rw [Finset.mem_range] at hm
    exact ⟨⟨m, lt_trans hm hrem_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
  rw [hcard]; exact Nat.div_add_mod N P
private lemma sum_filter_le_eq_offset_add_size (N P : ℕ) (i : Fin P) :
    (∑ j ∈ Finset.univ.filter (· ≤ i), balancedBlockSize N P j) =
      balancedBlockOffset N P i + balancedBlockSize N P i := by
  have hfilter : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun h ↦ le_iff_eq_or_lt.mp h, fun h ↦ h.elim le_of_eq le_of_lt⟩
  rw [hfilter, Finset.sum_insert (by simp), add_comm, balancedBlockOffset_def]
private lemma balancedBlockOffset_add_size_le_offset_of_lt {N P : ℕ} {i j : Fin P} (hij : i < j) :
    balancedBlockOffset N P i + balancedBlockSize N P i ≤ balancedBlockOffset N P j := by
  rw [← sum_filter_le_eq_offset_add_size, balancedBlockOffset_def]
  exact Finset.sum_le_sum_of_subset fun k hk ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_of_le_of_lt (Finset.mem_filter.mp hk).2 hij⟩
/-- Every balanced block fits inside `0, ..., N - 1`:
`balancedBlockOffset N P i + balancedBlockSize N P i ≤ N`. -/
theorem balancedBlockOffset_add_size_le {N P : ℕ} (i : Fin P) :
    balancedBlockOffset N P i + balancedBlockSize N P i ≤ N := by
  have hP : 1 ≤ P := lt_of_le_of_lt (Nat.zero_le i.1) i.2
  calc balancedBlockOffset N P i + balancedBlockSize N P i
      = ∑ j ∈ Finset.univ.filter (· ≤ i), balancedBlockSize N P j :=
        (sum_filter_le_eq_offset_add_size N P i).symm
    _ ≤ ∑ j : Fin P, balancedBlockSize N P j :=
        Finset.sum_le_sum_of_subset fun j _ ↦ Finset.mem_univ j
    _ = N := sum_balancedBlockSize hP
private lemma card_filter_val_Ico {N a m : ℕ} (h : a + m ≤ N) :
    (Finset.univ.filter fun x : Fin N ↦ a ≤ x.1 ∧ x.1 < a + m).card = m := by
  symm
  refine (Finset.card_range m).symm.trans
    (Finset.card_bij
      (fun r hr ↦ (⟨a + r, by rw [Finset.mem_range] at hr; omega⟩ : Fin N)) ?_ ?_ ?_)
  · intro r hr; rw [Finset.mem_range] at hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro _ _ _ _ heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
  · intro x hx; rw [Finset.mem_filter] at hx
    exact ⟨x.1 - a, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩

/-- The `i`-th contiguous balanced 1D index block
`[balancedBlockOffset N P i, balancedBlockOffset N P i + balancedBlockSize N P i)` in `Fin N`. -/
def balancedBlock (N P : ℕ) (i : Fin P) : Finset (Fin N) :=
  Finset.univ.filter fun x : Fin N ↦
    balancedBlockOffset N P i ≤ x.1 ∧
      x.1 < balancedBlockOffset N P i + balancedBlockSize N P i
theorem balancedBlock_def (N P : ℕ) (i : Fin P) :
    balancedBlock N P i = Finset.univ.filter fun x : Fin N ↦
      balancedBlockOffset N P i ≤ x.1 ∧
        x.1 < balancedBlockOffset N P i + balancedBlockSize N P i := by rfl
@[simp, grind =] theorem mem_balancedBlock {N P : ℕ} {i : Fin P} {x : Fin N} :
    x ∈ balancedBlock N P i ↔
      balancedBlockOffset N P i ≤ x.1 ∧
        x.1 < balancedBlockOffset N P i + balancedBlockSize N P i := by simp [balancedBlock_def]
@[simp, grind =] theorem card_balancedBlock (N P : ℕ) (i : Fin P) :
    (balancedBlock N P i).card = balancedBlockSize N P i := by
  exact card_filter_val_Ico (balancedBlockOffset_add_size_le i)
/-- Distinct subdomains `i ≠ j` own disjoint contiguous blocks in `Fin N`. -/
theorem disjoint_balancedBlock {N P : ℕ} {i j : Fin P} (hij : i ≠ j) :
    Disjoint (balancedBlock N P i) (balancedBlock N P j) := by
  rw [Finset.disjoint_left]; intro x hxi hxj; rw [mem_balancedBlock] at hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle := balancedBlockOffset_add_size_le_offset_of_lt (N := N) hlt; omega
  · have hle := balancedBlockOffset_add_size_le_offset_of_lt (N := N) hgt; omega
/-- For `1 ≤ P`, the `P` balanced blocks cover all of `Fin N`. -/
theorem biUnion_balancedBlock {N P : ℕ} (hP : 1 ≤ P) :
    Finset.univ.biUnion (balancedBlock N P) = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_biUnion (fun i _ j _ hij ↦ disjoint_balancedBlock hij)]
  simp only [card_balancedBlock, Fintype.card_fin]; exact sum_balancedBlockSize hP
/-- Whenever `P ≤ N`, every balanced block `balancedBlock N P i` is nonempty. -/
theorem balancedBlock_nonempty {N P : ℕ} (hPN : P ≤ N) (i : Fin P) :
    (balancedBlock N P i).Nonempty := by
  rw [← Finset.card_pos, card_balancedBlock]; exact balancedBlockSize_pos hPN i
/-- For `1 ≤ P`, every index `x : Fin N` belongs to a unique balanced block. -/
theorem existsUnique_mem_balancedBlock {N P : ℕ} (hP : 1 ≤ P) (x : Fin N) :
    ∃! i : Fin P, x ∈ balancedBlock N P i := by
  have hmem : x ∈ Finset.univ.biUnion (balancedBlock N P) := by
    rw [biUnion_balancedBlock hP]; exact Finset.mem_univ x
  rcases Finset.mem_biUnion.mp hmem with ⟨i, _, hi⟩
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hji; exact Finset.disjoint_left.mp (disjoint_balancedBlock hji) hj hi

section DisjointSubdomain
variable {N : ℕ} {V : Type*}
/-- The `i`-th initial disjoint subdomain `Ω̃_i ⊆ V` induced by a bijection `σ : Fin N ≃ V`. -/
def sfcDisjointSubdomain (σ : Fin N ≃ V) (P : ℕ) (i : Fin P) : Finset V :=
  (balancedBlock N P i).map σ.toEmbedding
theorem sfcDisjointSubdomain_def (σ : Fin N ≃ V) (P : ℕ) (i : Fin P) :
    sfcDisjointSubdomain σ P i = (balancedBlock N P i).map σ.toEmbedding := by rfl
@[simp, grind =] theorem mem_sfcDisjointSubdomain {σ : Fin N ≃ V} {P : ℕ} {i : Fin P} {v : V} :
    v ∈ sfcDisjointSubdomain σ P i ↔ σ.symm v ∈ balancedBlock N P i := by
  rw [sfcDisjointSubdomain_def, Finset.mem_map_equiv]
@[simp, grind =] theorem card_sfcDisjointSubdomain (σ : Fin N ≃ V) (P : ℕ) (i : Fin P) :
    (sfcDisjointSubdomain σ P i).card = balancedBlockSize N P i := by
  rw [sfcDisjointSubdomain_def, Finset.card_map, card_balancedBlock]
/-- Initial space-filling curve subdomains `Ω̃_i` and `Ω̃_j` are disjoint for `i ≠ j`. -/
theorem disjoint_sfcDisjointSubdomain (σ : Fin N ≃ V) {P : ℕ} {i j : Fin P} (hij : i ≠ j) :
    Disjoint (sfcDisjointSubdomain σ P i) (sfcDisjointSubdomain σ P j) := by
  rw [Finset.disjoint_left]; intro v h1 h2; rw [mem_sfcDisjointSubdomain] at h1 h2
  exact Finset.disjoint_left.mp (disjoint_balancedBlock hij) h1 h2
/-- Whenever `P ≤ N`, every initial disjoint subdomain `Ω̃_i` is nonempty. -/
theorem sfcDisjointSubdomain_nonempty {P : ℕ} (hPN : P ≤ N) (σ : Fin N ≃ V) (i : Fin P) :
    (sfcDisjointSubdomain σ P i).Nonempty := by
  rw [sfcDisjointSubdomain_def]; exact (balancedBlock_nonempty hPN i).map
end DisjointSubdomain

/-- For `1 ≤ P`, the initial disjoint space-filling curve subdomains partition `V`. -/
theorem biUnion_sfcDisjointSubdomain {N : ℕ} {V : Type*} [Fintype V] [DecidableEq V] {P : ℕ}
    (hP : 1 ≤ P) (σ : Fin N ≃ V) :
    Finset.univ.biUnion (sfcDisjointSubdomain σ P) = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_sfcDisjointSubdomain, iff_true]
  obtain ⟨i, hi, -⟩ := existsUnique_mem_balancedBlock hP (σ.symm v); exact ⟨i, hi⟩
end BalancedPartition

/-! ### 3. Algebraic `q`-Per-Subdomain Coarse Partition and Restriction -/

section CoarseRestriction
/-- Size `Ñ_{i, m}` of the `m`-th balanced coarse sub-block within subdomain `i`. -/
def sfcCoarseBlockSize (N P q : ℕ) (i : Fin P) (m : Fin q) : ℕ :=
  balancedBlockSize (balancedBlockSize N P i) q m
theorem sfcCoarseBlockSize_def (N P q : ℕ) (i : Fin P) (m : Fin q) :
    sfcCoarseBlockSize N P q i m = balancedBlockSize (balancedBlockSize N P i) q m := by rfl
/-- Whenever `1 ≤ P`, `1 ≤ q`, and `q ≤ N / P`, every coarse sub-block has size at least `1`. -/
theorem sfcCoarseBlockSize_pos {N P q : ℕ} (hP : 1 ≤ P) (hq : 1 ≤ q) (hqN : q ≤ N / P)
    (i : Fin P) (m : Fin q) : 1 ≤ sfcCoarseBlockSize N P q i m := by
  have hq_le_div : q ≤ N / P := (Nat.le_div_iff_mul_le hP).mpr ((Nat.le_div_iff_mul_le hP).mp hqN)
  have hq_le_blk := le_trans hq_le_div (div_le_balancedBlockSize N P i)
  rw [sfcCoarseBlockSize_def]
  exact le_trans (Nat.div_pos hq_le_blk hq) (div_le_balancedBlockSize _ q m)
/-- For `1 ≤ q`, the `q` coarse sub-block sizes in subdomain `i` sum to
`balancedBlockSize N P i`. -/
theorem sum_sfcCoarseBlockSize {N P q : ℕ} (hq : 1 ≤ q) (i : Fin P) :
    ∑ m : Fin q, sfcCoarseBlockSize N P q i m = balancedBlockSize N P i := by
  simp only [sfcCoarseBlockSize_def]; exact sum_balancedBlockSize hq

/-- The `(i, m)`-th contiguous coarse 1D index sub-block `Ω̃_{i, m}` in `Fin N`. -/
def sfcCoarseBlock (N P q : ℕ) (i : Fin P) (m : Fin q) : Finset (Fin N) :=
  Finset.univ.filter fun x : Fin N ↦
    balancedBlockOffset N P i + balancedBlockOffset (balancedBlockSize N P i) q m ≤ x.1 ∧
      x.1 < balancedBlockOffset N P i + balancedBlockOffset (balancedBlockSize N P i) q m +
        sfcCoarseBlockSize N P q i m
theorem sfcCoarseBlock_def (N P q : ℕ) (i : Fin P) (m : Fin q) :
    sfcCoarseBlock N P q i m = Finset.univ.filter fun x : Fin N ↦
      balancedBlockOffset N P i + balancedBlockOffset (balancedBlockSize N P i) q m ≤ x.1 ∧
        x.1 < balancedBlockOffset N P i + balancedBlockOffset (balancedBlockSize N P i) q m +
          sfcCoarseBlockSize N P q i m := by rfl
@[simp, grind =] theorem mem_sfcCoarseBlock {N P q : ℕ} {i : Fin P} {m : Fin q} {x : Fin N} :
    x ∈ sfcCoarseBlock N P q i m ↔
      balancedBlockOffset N P i + balancedBlockOffset (balancedBlockSize N P i) q m ≤ x.1 ∧
        x.1 < balancedBlockOffset N P i + balancedBlockOffset (balancedBlockSize N P i) q m +
          sfcCoarseBlockSize N P q i m := by simp [sfcCoarseBlock_def]
@[simp, grind =] theorem card_sfcCoarseBlock (N P q : ℕ) (i : Fin P) (m : Fin q) :
    (sfcCoarseBlock N P q i m).card = sfcCoarseBlockSize N P q i m := by
  have h1 := balancedBlockOffset_add_size_le (N := N) i
  have h2 := balancedBlockOffset_add_size_le (N := balancedBlockSize N P i) m
  exact card_filter_val_Ico (by rw [sfcCoarseBlockSize_def]; omega)
private lemma sfcCoarseBlock_subset_balancedBlock (N P q : ℕ) (i : Fin P) (m : Fin q) :
    sfcCoarseBlock N P q i m ⊆ balancedBlock N P i := by
  have hsub := balancedBlockOffset_add_size_le (N := balancedBlockSize N P i) m
  intro x hx; rw [mem_sfcCoarseBlock, sfcCoarseBlockSize_def] at hx; rw [mem_balancedBlock]; omega
private lemma disjoint_sfcCoarseBlock {N P q : ℕ} {im₁ im₂ : Fin P × Fin q} (hne : im₁ ≠ im₂) :
    Disjoint (sfcCoarseBlock N P q im₁.1 im₁.2) (sfcCoarseBlock N P q im₂.1 im₂.2) := by
  by_cases hi : im₁.1 = im₂.1
  · have hm : im₁.2 ≠ im₂.2 := fun hm ↦ hne (Prod.ext hi hm)
    rw [Finset.disjoint_left]; intro x h1 h2
    rw [mem_sfcCoarseBlock, sfcCoarseBlockSize_def] at h1 h2; rw [hi] at h1
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · have := balancedBlockOffset_add_size_le_offset_of_lt (N := balancedBlockSize N P im₂.1) hlt
      omega
    · have := balancedBlockOffset_add_size_le_offset_of_lt (N := balancedBlockSize N P im₂.1) hgt
      omega
  · exact Disjoint.mono (sfcCoarseBlock_subset_balancedBlock N P q im₁.1 im₁.2)
      (sfcCoarseBlock_subset_balancedBlock N P q im₂.1 im₂.2) (disjoint_balancedBlock hi)
private lemma biUnion_sfcCoarseBlock_subblock {N P q : ℕ} (hq : 1 ≤ q) (i : Fin P) :
    (Finset.univ : Finset (Fin q)).biUnion (sfcCoarseBlock N P q i) = balancedBlock N P i := by
  refine Finset.eq_of_subset_of_card_le
    (Finset.biUnion_subset.mpr fun m _ ↦ sfcCoarseBlock_subset_balancedBlock N P q i m) ?_
  rw [Finset.card_biUnion (fun m₁ _ m₂ _ hne ↦
    disjoint_sfcCoarseBlock (im₁ := (i, m₁)) (im₂ := (i, m₂)) (fun h ↦ hne (Prod.mk.inj h).2))]
  simp only [card_sfcCoarseBlock, card_balancedBlock]
  exact le_of_eq (sum_sfcCoarseBlockSize hq i).symm
private lemma biUnion_sfcCoarseBlock {N P q : ℕ} (hP : 1 ≤ P) (hq : 1 ≤ q) :
    (Finset.univ : Finset (Fin P × Fin q)).biUnion
      (fun im ↦ sfcCoarseBlock N P q im.1 im.2) = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_biUnion (fun im₁ _ im₂ _ hne ↦ disjoint_sfcCoarseBlock hne)]
  simp only [card_sfcCoarseBlock, Fintype.card_fin]
  rw [Fintype.sum_prod_type]; simp_rw [sum_sfcCoarseBlockSize hq]; exact sum_balancedBlockSize hP

section CoarseSubdomain
variable {N : ℕ} {V : Type*}
/-- The `(i, m)`-th coarse grid cell `Ω̃_{i, m} ⊆ V` induced by `σ : Fin N ≃ V`. -/
def sfcCoarseSubdomain (σ : Fin N ≃ V) (P q : ℕ) (i : Fin P) (m : Fin q) : Finset V :=
  (sfcCoarseBlock N P q i m).map σ.toEmbedding
theorem sfcCoarseSubdomain_def (σ : Fin N ≃ V) (P q : ℕ) (i : Fin P) (m : Fin q) :
    sfcCoarseSubdomain σ P q i m = (sfcCoarseBlock N P q i m).map σ.toEmbedding := by rfl
@[simp, grind =] theorem mem_sfcCoarseSubdomain {σ : Fin N ≃ V} {P q : ℕ} {i : Fin P} {m : Fin q}
    {v : V} : v ∈ sfcCoarseSubdomain σ P q i m ↔ σ.symm v ∈ sfcCoarseBlock N P q i m := by
  rw [sfcCoarseSubdomain_def, Finset.mem_map_equiv]
@[simp, grind =] theorem card_sfcCoarseSubdomain (σ : Fin N ≃ V) (P q : ℕ) (i : Fin P)
    (m : Fin q) : (sfcCoarseSubdomain σ P q i m).card = sfcCoarseBlockSize N P q i m := by
  rw [sfcCoarseSubdomain_def, Finset.card_map, card_sfcCoarseBlock]
/-- Every coarse cell `Ω̃_{i, m}` is contained in its parent initial subdomain `Ω̃_i`. -/
theorem sfcCoarseSubdomain_subset_sfcDisjointSubdomain (σ : Fin N ≃ V) (P q : ℕ) (i : Fin P)
    (m : Fin q) : sfcCoarseSubdomain σ P q i m ⊆ sfcDisjointSubdomain σ P i := by
  rw [sfcCoarseSubdomain_def, sfcDisjointSubdomain_def]
  exact Finset.map_subset_map.mpr (sfcCoarseBlock_subset_balancedBlock N P q i m)
/-- Distinct coarse cells `im₁ ≠ im₂` in `Fin P × Fin q` are disjoint. -/
theorem disjoint_sfcCoarseSubdomain (σ : Fin N ≃ V) {P q : ℕ} {im₁ im₂ : Fin P × Fin q}
    (hne : im₁ ≠ im₂) :
    Disjoint (sfcCoarseSubdomain σ P q im₁.1 im₁.2) (sfcCoarseSubdomain σ P q im₂.1 im₂.2) := by
  rw [Finset.disjoint_left]; intro v h1 h2; rw [mem_sfcCoarseSubdomain] at h1 h2
  exact Finset.disjoint_left.mp (disjoint_sfcCoarseBlock hne) h1 h2
/-- For `1 ≤ P` and `1 ≤ q`, every `v : V` belongs to a unique coarse cell `im : Fin P × Fin q`. -/
theorem existsUnique_mem_sfcCoarseSubdomain {P q : ℕ} (hP : 1 ≤ P) (hq : 1 ≤ q) (σ : Fin N ≃ V)
    (v : V) : ∃! im : Fin P × Fin q, v ∈ sfcCoarseSubdomain σ P q im.1 im.2 := by
  have hmem : σ.symm v ∈ (Finset.univ : Finset (Fin P × Fin q)).biUnion
      (fun im ↦ sfcCoarseBlock N P q im.1 im.2) := by
    rw [biUnion_sfcCoarseBlock hP hq]; exact Finset.mem_univ _
  rcases Finset.mem_biUnion.mp hmem with ⟨im, _, him⟩
  refine ⟨im, mem_sfcCoarseSubdomain.mpr him, fun im' him' ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (disjoint_sfcCoarseSubdomain σ hne) him'
    (mem_sfcCoarseSubdomain.mpr him)
end CoarseSubdomain

/-- For `1 ≤ q`, the `q` coarse cells in subdomain `i` partition `Ω̃_i`. -/
theorem biUnion_sfcCoarseSubdomain_subblock {N P q : ℕ} {V : Type*} [DecidableEq V] (hq : 1 ≤ q)
    (σ : Fin N ≃ V) (i : Fin P) :
    (Finset.univ : Finset (Fin q)).biUnion (sfcCoarseSubdomain σ P q i) =
      sfcDisjointSubdomain σ P i := by
  ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_sfcCoarseSubdomain,
    mem_sfcDisjointSubdomain, ← biUnion_sfcCoarseBlock_subblock hq i]
/-- For `1 ≤ P` and `1 ≤ q`, the `P * q` coarse cells partition `V`. -/
theorem biUnion_sfcCoarseSubdomain {N P q : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (hP : 1 ≤ P)
    (hq : 1 ≤ q) (σ : Fin N ≃ V) : (Finset.univ : Finset (Fin P × Fin q)).biUnion
      (fun im ↦ sfcCoarseSubdomain σ P q im.1 im.2) = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_sfcCoarseSubdomain, iff_true]
  have hmem : σ.symm v ∈ (Finset.univ : Finset (Fin P × Fin q)).biUnion
      (fun im ↦ sfcCoarseBlock N P q im.1 im.2) := by
    rw [biUnion_sfcCoarseBlock hP hq]; exact Finset.mem_univ _
  rcases Finset.mem_biUnion.mp hmem with ⟨im, _, him⟩; exact ⟨im, him⟩

section CoarseMatrix
variable {N : ℕ} {V : Type*} [DecidableEq V]
/-- Algebraic piecewise-constant coarse restriction matrix `R_0 ∈ ℝ^{(Fin P × Fin q) × V}` with
indicator rows for the coarse cells `Ω̃_{i, m}`. -/
def sfcCoarseRestriction (σ : Fin N ≃ V) (P q : ℕ) : Matrix (Fin P × Fin q) V ℝ :=
  Matrix.of fun im v ↦ if v ∈ sfcCoarseSubdomain σ P q im.1 im.2 then 1 else 0
theorem sfcCoarseRestriction_def (σ : Fin N ≃ V) (P q : ℕ) : sfcCoarseRestriction σ P q =
    Matrix.of fun im v ↦ if v ∈ sfcCoarseSubdomain σ P q im.1 im.2 then 1 else 0 := by rfl
@[simp, grind =] theorem sfcCoarseRestriction_apply (σ : Fin N ≃ V) (P q : ℕ) (im : Fin P × Fin q)
    (v : V) : sfcCoarseRestriction σ P q im v =
      if v ∈ sfcCoarseSubdomain σ P q im.1 im.2 then 1 else 0 := by rfl

/-- Flattened `Fin (P * q) × V` algebraic coarse restriction matrix obtained from
`sfcCoarseRestriction` via `finProdFinEquiv`. -/
def sfcCoarseRestrictionFlat (σ : Fin N ≃ V) (P q : ℕ) : Matrix (Fin (P * q)) V ℝ :=
  (sfcCoarseRestriction σ P q).submatrix finProdFinEquiv.symm id
theorem sfcCoarseRestrictionFlat_def (σ : Fin N ≃ V) (P q : ℕ) :
    sfcCoarseRestrictionFlat σ P q =
      (sfcCoarseRestriction σ P q).submatrix finProdFinEquiv.symm id := by rfl
@[simp, grind =] theorem sfcCoarseRestrictionFlat_apply (σ : Fin N ≃ V) (P q : ℕ)
    (r : Fin (P * q)) (v : V) : sfcCoarseRestrictionFlat σ P q r v =
      if v ∈ sfcCoarseSubdomain σ P q (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 then 1
      else 0 := by rfl
@[grind =] theorem sfcCoarseRestrictionFlat_finProdFinEquiv (σ : Fin N ≃ V) (P q : ℕ)
    (i : Fin P) (m : Fin q) (v : V) :
    sfcCoarseRestrictionFlat σ P q (finProdFinEquiv (i, m)) v =
      if v ∈ sfcCoarseSubdomain σ P q i m then 1 else 0 := by simp

private lemma sfcCoarseRestriction_transpose_mulVec_apply_of_mem {P q : ℕ} (σ : Fin N ≃ V)
    (w : Fin P × Fin q → ℝ) {im : Fin P × Fin q} {v : V}
    (hv : v ∈ sfcCoarseSubdomain σ P q im.1 im.2) :
    ((sfcCoarseRestriction σ P q)ᵀ *ᵥ w) v = w im := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ im' : Fin P × Fin q,
      (sfcCoarseRestriction σ P q)ᵀ v im' * w im' = if im' = im then w im else 0 := fun im' ↦ by
    rw [Matrix.transpose_apply, sfcCoarseRestriction_apply]
    by_cases heq : im' = im
    · subst heq; simp [hv]
    · simp [heq, Finset.disjoint_left.mp (disjoint_sfcCoarseSubdomain σ (Ne.symm heq)) hv]
  simp_rw [hterm]; simp
/-- Full row rank of the coarse restriction matrix: for `1 ≤ P`, `1 ≤ q`, and `q ≤ N / P`, the
prolongation map `(sfcCoarseRestriction σ P q)ᵀ.mulVec` is injective. -/
theorem sfcCoarseRestriction_transpose_mulVec_injective {P q : ℕ} (hP : 1 ≤ P) (hq : 1 ≤ q)
    (hqN : q ≤ N / P) (σ : Fin N ≃ V) :
    Function.Injective (sfcCoarseRestriction σ P q)ᵀ.mulVec := by
  intro w₁ w₂ heq; funext im
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by
    rw [card_sfcCoarseSubdomain (σ := σ)]; exact sfcCoarseBlockSize_pos hP hq hqN im.1 im.2)
  rw [← sfcCoarseRestriction_transpose_mulVec_apply_of_mem σ w₁ hv,
    ← sfcCoarseRestriction_transpose_mulVec_apply_of_mem σ w₂ hv, heq]
/-- Coarse constant reproduction: for `1 ≤ P` and `1 ≤ q`, the coarse prolongation
`(sfcCoarseRestriction σ P q)ᵀ` maps the all-ones coarse vector to the all-ones fine vector. -/
theorem sfcCoarseRestriction_transpose_mulVec_one {P q : ℕ} (hP : 1 ≤ P) (hq : 1 ≤ q)
    (σ : Fin N ≃ V) : (sfcCoarseRestriction σ P q)ᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
  funext v; obtain ⟨im, him, -⟩ := existsUnique_mem_sfcCoarseSubdomain hP hq σ v
  exact sfcCoarseRestriction_transpose_mulVec_apply_of_mem σ (fun _ ↦ (1 : ℝ)) him
end CoarseMatrix

/-- Orthogonal Gram matrix of the coarse restriction: `R_0 R_0ᵀ` is the diagonal matrix of coarse
cell sizes `sfcCoarseBlockSize N P q i m`. -/
theorem sfcCoarseRestriction_mul_transpose {N : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Fin N ≃ V) (P q : ℕ) : sfcCoarseRestriction σ P q * (sfcCoarseRestriction σ P q)ᵀ =
      Matrix.diagonal fun im ↦ (sfcCoarseBlockSize N P q im.1 im.2 : ℝ) := by
  ext im₁ im₂; rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases heq : im₁ = im₂
  · subst heq; simp only [sfcCoarseRestriction_apply, Matrix.transpose_apply, ↓reduceIte]
    have hprod : ∀ v : V,
        (if v ∈ sfcCoarseSubdomain σ P q im₁.1 im₁.2 then (1 : ℝ) else 0) *
          (if v ∈ sfcCoarseSubdomain σ P q im₁.1 im₁.2 then (1 : ℝ) else 0) =
        if v ∈ sfcCoarseSubdomain σ P q im₁.1 im₁.2 then (1 : ℝ) else 0 := fun _ ↦ by
      split_ifs <;> ring
    simp_rw [hprod]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, card_sfcCoarseSubdomain]
  · simp only [heq, ↓reduceIte, sfcCoarseRestriction_apply, Matrix.transpose_apply]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv₁ : v ∈ sfcCoarseSubdomain σ P q im₁.1 im₁.2
    · simp [hv₁, Finset.disjoint_left.mp (disjoint_sfcCoarseSubdomain σ heq) hv₁]
    · simp [hv₁]
end CoarseRestriction

end Papers.arxiv_2110_11211
