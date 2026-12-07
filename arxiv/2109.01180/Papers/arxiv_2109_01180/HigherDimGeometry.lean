module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Q Le, Edward Smith, "Observations on cycles
   in a variant of the Collatz Graph", arXiv:2109.01180 (v4), https://arxiv.org/abs/2109.01180.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01180.RotationsAndUniqueness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# N-Dimensional Geometric Objects Representing Cycles (`arXiv:2109.01180v4`)

This module formalizes Section 4 of Q Le and Edward Smith,
*Observations on cycles in a variant of the Collatz Graph* (`arXiv:2109.01180v4`):

1. **Coordinate embedding into $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) and cyclic shift
   isometry**:
   - `tupleToEuclidean` and `tupleToEuclideanOfLen`: interprets an $n$-tuple
     $Y = (y_1, \dots, y_n)$ as a point in `EuclideanSpace ℝ (Fin n)`.
   - `cyclicShiftLinearIsometry`: the linear isometry on `EuclideanSpace ℝ (Fin n)` induced by
     `finRotate`, satisfying `tupleToEuclideanOfLen_rotateLeft` and fixing the main diagonal
     $x_1 = x_2 = \dots = x_n$ (`cyclicShiftLinearIsometry_fix_diagonal`).
2. **Closed polygonal chain and Observation 2**:
   - `dualPolygonVertex` ($R^k(Y)$ in $\mathbb{R}^n$), `dualPolygonEdge` ($L_k$ from
     $R^{k-1}(Y)$ to $R^k(Y)$), and `dualPolygonEdgeLength` ($|L_k| = \mathrm{dist}(R^{k-1}(Y),
     R^k(Y))$).
   - **Observation 2** (`observation2_dualPolygonEdgeLength_eq`,
     `observation2_dualPolygonEdgeLength_one_indexed`): for every $n$-tuple $Y$ and all
     $1 \le k \le n$, $|L_k| = |L_{k+1}|$ (with periodic closure $L_{n+1} = L_1$).
3. **Theorem 5 — Unique dual geometric object for each cycle**:
   - `DualPolygonObject n`: the closed polygonal configuration in `EuclideanSpace ℝ (Fin n)`
     consisting of the vertex multiset $\{R^i(Y) \mid 0 \le i < n\}$ and directed edge multiset
     $\{(R^i(Y), R^{i+1}(Y)) \mid 0 \le i < n\}$.
   - **Theorem 5** (`thm5_dualPolygon_wellDefined_of_rotateLeft`,
     `thm5_dualPolygon_wellDefined_of_iterate_rotateLeft`, `thm5_dualPolygon_injective`):
     `dualPolygonObject` is invariant under cyclic rotations $R^k(Y)$ and injective up to
     cyclic rotation, establishing a one-to-one correspondence between LCF-satisfying cycles
     (Theorem 3) and their dual objects in $\mathbb{R}^n$.
4. **Conjecture 3, equivalence with Conjecture 2, and diagonal rotational
   invariance (`main.tex:467`)**:
   - **Conjecture 3** (`GeometricZeroAxisConjecture`): excluding the all-twos point
     $(2, 2, \dots, 2)$, every vertex of the dual polygon of an LCF-satisfying cycle vanishes on
     at least one coordinate axis ($\exists i, v_i = 0$).
   - Equivalence `zeroEntryConjecture_iff_geometricZeroAxisConjecture` with `ZeroEntryConjecture`
     (Conjecture 2), and consequence
     `geometricZeroAxisConjecture_implies_no_nontrivial_classic_cycle` for classical Collatz
     cycles.
   - **Diagonal rotation invariance** (`DiagonalRotationInvarianceConjecture` and its proof
     `diagonalRotationInvarianceConjecture_holds`): for every $n \ge 3$, every dual polygon
     object is invariant under a nontrivial proper rotation ($SO(n)$) fixing the diagonal line
     $x_1 = x_2 = \dots = x_n$ pointwise.

## Main declarations

- `tupleToEuclidean`, `tupleToEuclideanOfLen`, `tupleToEuclideanOfLen_injective`,
  `cyclicShiftLinearIsometry`, `tupleToEuclideanOfLen_rotateLeft`,
  `cyclicShiftLinearIsometry_fix_diagonal`.
- `dualPolygonVertex`, `dualPolygonEdge`, `dualPolygonEdgeLength`,
  `observation2_dualPolygonEdgeLength_eq`, `observation2_dualPolygonEdgeLength_one_indexed`.
- `DualPolygonObject`, `dualPolygonObject`, `DualPolygonObject.mapIsometry`,
  `thm5_dualPolygon_wellDefined_of_rotateLeft`,
  `thm5_dualPolygon_wellDefined_of_iterate_rotateLeft`,
  `thm5_dualPolygon_injective` (Theorem 5).
- `GeometricZeroAxisConjecture` (Conjecture 3),
  `zeroEntryConjecture_iff_geometricZeroAxisConjecture`,
  `geometricZeroAxisConjecture_implies_no_nontrivial_classic_cycle`,
  `DiagonalRotationInvarianceConjecture`, `diagonalRotationInvarianceConjecture_holds`.

## Source correspondence

- Section 4, Observation 2: `observation2_dualPolygonEdgeLength_eq`,
  `observation2_dualPolygonEdgeLength_one_indexed`.
- Section 4, Theorem 5: `DualPolygonObject`, `dualPolygonObject`,
  `thm5_dualPolygon_wellDefined_of_rotateLeft`, `thm5_dualPolygon_injective`.
- Section 4, Conjecture 3: `GeometricZeroAxisConjecture`,
  `zeroEntryConjecture_iff_geometricZeroAxisConjecture`,
  `geometricZeroAxisConjecture_implies_no_nontrivial_classic_cycle`.
- Section 4, Diagonal rotational invariance (`main.tex:467`):
  `DiagonalRotationInvarianceConjecture`, `diagonalRotationInvarianceConjecture_holds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_01180

/-! ### 1. Coordinate Embedding into $\mathbb{R}^n$ and Cyclic Shift Isometry -/

/-- Interpret an $n$-tuple $Y = (y_1, \dots, y_n)$ of natural numbers as a coordinate vector in
$\mathbb{R}^n = \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$. -/
def tupleToEuclidean (Y : List ℕ) : EuclideanSpace ℝ (Fin Y.length) :=
  WithLp.toLp 2 fun i ↦ (Y[i] : ℝ)

/-- Interpret a list $Y$ with known length $Y.\mathrm{length} = n$ as a point in
`EuclideanSpace ℝ (Fin n)`. -/
def tupleToEuclideanOfLen {n : ℕ} (Y : List ℕ) (hlen : Y.length = n) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (Y[i.1]'(hlen ▸ i.2) : ℝ)

@[simp]
theorem tupleToEuclidean_apply (Y : List ℕ) (i : Fin Y.length) :
    tupleToEuclidean Y i = (Y[i] : ℝ) :=
  rfl

@[simp]
theorem tupleToEuclideanOfLen_apply {n : ℕ} (Y : List ℕ) (hlen : Y.length = n) (i : Fin n) :
    tupleToEuclideanOfLen Y hlen i = (Y[i.1]'(hlen ▸ i.2) : ℝ) :=
  rfl

/-- `tupleToEuclideanOfLen` is injective on lists of fixed length $n$. -/
theorem tupleToEuclideanOfLen_injective {n : ℕ} {X Y : List ℕ}
    (hX : X.length = n) (hY : Y.length = n)
    (heq : tupleToEuclideanOfLen X hX = tupleToEuclideanOfLen Y hY) :
    X = Y := by
  refine List.ext_getElem (hX.trans hY.symm) fun i hiX hiY ↦ ?_
  have hcoord := congrFun (congrArg WithLp.ofLp heq) ⟨i, hX ▸ hiX⟩
  simp only [tupleToEuclideanOfLen_apply] at hcoord
  exact_mod_cast hcoord

/-- Left cyclic coordinate shift on `EuclideanSpace ℝ (Fin n)` as a linear isometry equivalence. -/
noncomputable def cyclicShiftLinearIsometry (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate n).symm

@[simp]
theorem cyclicShiftLinearIsometry_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    cyclicShiftLinearIsometry n x i = x (finRotate n i) :=
  rfl

/-- Left cyclic rotation `rotateLeft` on tuples corresponds to `cyclicShiftLinearIsometry` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem tupleToEuclideanOfLen_rotateLeft {n : ℕ} (Y : List ℕ) (hlen : Y.length = n) :
    tupleToEuclideanOfLen (rotateLeft Y) ((rotateLeft_length Y).trans hlen) =
      cyclicShiftLinearIsometry n (tupleToEuclideanOfLen Y hlen) := by
  ext i
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    cases Y with
    | nil => simp at hlen
    | cons y Y' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [cyclicShiftLinearIsometry_apply, tupleToEuclideanOfLen_apply, rotateLeft_cons]
      by_cases hlast : i = Fin.last m
      · subst hlast
        have hrot_last : finRotate (m + 1) (Fin.last m) = 0 := finRotate_last
        simp [hrot_last, hlen]
      · have hilt : i.1 < m :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h ↦ hlast (Fin.ext h))
        have hrot_lt : finRotate (m + 1) i = ⟨i.1 + 1, Nat.succ_lt_succ hilt⟩ :=
          finRotate_of_lt hilt
        have hilt' : i.1 < Y'.length := hlen ▸ hilt
        simp [hrot_lt, List.getElem_append_left hilt']

/-- Every point on the main diagonal $x_1 = x_2 = \dots = x_n$ is fixed by
`cyclicShiftLinearIsometry n`. -/
theorem cyclicShiftLinearIsometry_fix_diagonal {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (hdiag : ∀ i j : Fin n, x i = x j) :
    cyclicShiftLinearIsometry n x = x := by
  ext i
  exact hdiag (finRotate n i) i

/-! ### 2. Closed Polygonal Chain and Observation 2 -/

/-- The $k$-th vertex ($0$-indexed) of the dual polygon of $Y$ in `EuclideanSpace ℝ (Fin n)`,
corresponding to $R^k(Y)$. -/
def dualPolygonVertex {n : ℕ} (Y : List ℕ) (hlen : Y.length = n) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  tupleToEuclideanOfLen (rotateLeft^[k] Y) ((iterate_rotateLeft_length k Y).trans hlen)

@[simp]
theorem dualPolygonVertex_zero {n : ℕ} (Y : List ℕ) (hlen : Y.length = n) :
    dualPolygonVertex Y hlen 0 = tupleToEuclideanOfLen Y hlen :=
  rfl

theorem dualPolygonVertex_succ {n : ℕ} (Y : List ℕ) (hlen : Y.length = n) (k : ℕ) :
    dualPolygonVertex Y hlen (k + 1) =
      cyclicShiftLinearIsometry n (dualPolygonVertex Y hlen k) := by
  unfold dualPolygonVertex
  have h1 : rotateLeft^[k + 1] Y = rotateLeft (rotateLeft^[k] Y) :=
    Function.iterate_succ_apply' rotateLeft k Y
  have h2 := tupleToEuclideanOfLen_rotateLeft (rotateLeft^[k] Y)
    ((iterate_rotateLeft_length k Y).trans hlen)
  calc
    tupleToEuclideanOfLen (rotateLeft^[k + 1] Y) _ =
        tupleToEuclideanOfLen (rotateLeft (rotateLeft^[k] Y)) _ := by
      congr 1
    _ = cyclicShiftLinearIsometry n (tupleToEuclideanOfLen (rotateLeft^[k] Y) _) := h2

/-- Periodicity of `dualPolygonVertex`: shifting $k$ by $n = |Y|$ returns to the same vertex. -/
theorem dualPolygonVertex_add_length {n : ℕ} (Y : List ℕ) (hlen : Y.length = n) (k : ℕ) :
    dualPolygonVertex Y hlen (k + n) = dualPolygonVertex Y hlen k := by
  unfold dualPolygonVertex
  congr 1
  rw [Nat.add_comm, Function.iterate_add_apply, ← hlen, ← iterate_rotateLeft_length k Y,
    iterate_rotateLeft_self_length]

/-- The $k$-th directed edge ($0$-indexed) of the dual polygon of $Y$: from $R^k(Y)$ to
$R^{k+1}(Y)$. -/
def dualPolygonEdge {n : ℕ} (Y : List ℕ) (hlen : Y.length = n) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (dualPolygonVertex Y hlen k, dualPolygonVertex Y hlen (k + 1))

/-- Euclidean edge length $|L_{k+1}| = \mathrm{dist}(R^k(Y), R^{k+1}(Y))$ in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def dualPolygonEdgeLength {n : ℕ} (Y : List ℕ) (hlen : Y.length = n) (k : ℕ) : ℝ :=
  dist (dualPolygonVertex Y hlen k) (dualPolygonVertex Y hlen (k + 1))

/-- **Observation 2 (`Lemma`)**: For any $n$-tuple $Y$ and all $k \in \mathbb{N}$, consecutive
edges of the dual polygon have equal Euclidean length: $|L_{k+1}| = |L_{k+2}|$. -/
theorem observation2_dualPolygonEdgeLength_eq {n : ℕ} (Y : List ℕ) (hlen : Y.length = n) (k : ℕ) :
    dualPolygonEdgeLength Y hlen k = dualPolygonEdgeLength Y hlen (k + 1) := by
  unfold dualPolygonEdgeLength
  rw [dualPolygonVertex_succ Y hlen (k + 1), dualPolygonVertex_succ Y hlen k]
  exact ((cyclicShiftLinearIsometry n).dist_map _ _).symm

/-- 1-indexed form of **Observation 2 (`Lemma`)**: for $1 \le k \le n$, the $k$-th edge from
$R^{k-1}(Y)$ to $R^k(Y)$ and the $(k+1)$-st edge from $R^k(Y)$ to $R^{k+1}(Y)$ have equal
length (with $L_{n+1} = L_1$ since $R^n(Y) = Y$). -/
theorem observation2_dualPolygonEdgeLength_one_indexed {n : ℕ} (Y : List ℕ) (hlen : Y.length = n)
    {k : ℕ} (hk1 : 1 ≤ k) (_hk2 : k ≤ n) :
    dualPolygonEdgeLength Y hlen (k - 1) = dualPolygonEdgeLength Y hlen k := by
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
  simpa [hk_eq] using observation2_dualPolygonEdgeLength_eq Y hlen (k - 1)

/-! ### 3. Theorem 5: Unique Dual Geometric Object in $\mathbb{R}^n$ -/

/-- The geometric object in $\mathbb{R}^n = \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$
associated to a closed polygonal chain of $n$-tuples: its multiset of vertices and multiset of
directed edges. -/
structure DualPolygonObject (n : ℕ) where
  /-- Multiset of vertices $R^i(Y)$ ($0 \le i < n$) in `EuclideanSpace ℝ (Fin n)`. -/
  vertices : Multiset (EuclideanSpace ℝ (Fin n))
  /-- Multiset of directed edges $(R^i(Y), R^{i+1}(Y))$ ($0 \le i < n$). -/
  edges : Multiset (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))

@[ext]
theorem DualPolygonObject.ext {n : ℕ} {P Q : DualPolygonObject n}
    (hv : P.vertices = Q.vertices) (he : P.edges = Q.edges) :
    P = Q := by
  cases P
  cases Q
  simp only [DualPolygonObject.mk.injEq]
  exact ⟨hv, he⟩

/-- Construct the dual $n$-dimensional polygonal object of a tuple $Y$ of length $n$. -/
def dualPolygonObject {n : ℕ} (Y : List ℕ) (hlen : Y.length = n) : DualPolygonObject n where
  vertices := (List.range n).map (dualPolygonVertex Y hlen)
  edges := (List.range n).map (dualPolygonEdge Y hlen)

theorem mem_dualPolygonObject_vertices_iff {n : ℕ} (Y : List ℕ) (hlen : Y.length = n)
    (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ (dualPolygonObject Y hlen).vertices ↔ ∃ i < n, dualPolygonVertex Y hlen i = v := by
  simp [dualPolygonObject]

/-- Shifting a list of length $n$ with a periodic function $f(i + n) = f(i)$ preserves the
multiset of values over `List.range n`. -/
private theorem multiset_map_range_succ_of_periodic {α : Type*} (n : ℕ) (f : ℕ → α)
    (hper : ∀ k, f (k + n) = f k) :
    ((List.range n).map (fun i ↦ f (i + 1)) : Multiset α) =
      ((List.range n).map f : Multiset α) := by
  cases n with
  | zero => simp
  | succ m =>
    have h1 : (List.range (m + 1)).map (fun i ↦ f (i + 1)) =
        (List.range m).map (fun i ↦ f (i + 1)) ++ [f (m + 1)] := by
      rw [List.range_succ, List.map_append, List.map_singleton]
    have h2 : (List.range (m + 1)).map f =
        f 0 :: (List.range m).map (fun i ↦ f (i + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    rw [h1, h2, ← zero_add (m + 1), hper 0]
    exact Multiset.coe_eq_coe.mpr (List.perm_append_singleton _ _)

/-- **Theorem 5 (`DualShape`, well-definedness under cyclic rotation)**: Left cyclic rotation
$R(Y)$ produces the exact same `DualPolygonObject n` in `EuclideanSpace ℝ (Fin n)`. -/
theorem thm5_dualPolygon_wellDefined_of_rotateLeft {n : ℕ} (Y : List ℕ) (hlen : Y.length = n) :
    dualPolygonObject (rotateLeft Y) ((rotateLeft_length Y).trans hlen) =
      dualPolygonObject Y hlen := by
  have hv_fn : dualPolygonVertex (rotateLeft Y) ((rotateLeft_length Y).trans hlen) =
      fun i ↦ dualPolygonVertex Y hlen (i + 1) := by
    funext i
    unfold dualPolygonVertex
    congr 1
  have he_fn : dualPolygonEdge (rotateLeft Y) ((rotateLeft_length Y).trans hlen) =
      fun i ↦ dualPolygonEdge Y hlen (i + 1) := by
    funext i
    simp only [dualPolygonEdge, hv_fn]
  ext1
  · simp only [dualPolygonObject, hv_fn]
    exact multiset_map_range_succ_of_periodic n (dualPolygonVertex Y hlen)
      (dualPolygonVertex_add_length Y hlen)
  · simp only [dualPolygonObject, he_fn]
    exact multiset_map_range_succ_of_periodic n (dualPolygonEdge Y hlen) fun k ↦ by
      simp only [dualPolygonEdge, dualPolygonVertex_add_length]
      congr 1
      rw [Nat.add_right_comm k n 1, dualPolygonVertex_add_length]

/-- Iterated rotation invariance of `dualPolygonObject`: for every $k \in \mathbb{N}$,
$R^k(Y)$ generates the same `DualPolygonObject n` as $Y$. -/
theorem thm5_dualPolygon_wellDefined_of_iterate_rotateLeft {n : ℕ} (Y : List ℕ)
    (hlen : Y.length = n) (k : ℕ) :
    dualPolygonObject (rotateLeft^[k] Y) ((iterate_rotateLeft_length k Y).trans hlen) =
      dualPolygonObject Y hlen := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : dualPolygonObject (rotateLeft^[k + 1] Y)
        ((iterate_rotateLeft_length (k + 1) Y).trans hlen) =
        dualPolygonObject (rotateLeft (rotateLeft^[k] Y))
          ((rotateLeft_length (rotateLeft^[k] Y)).trans
            ((iterate_rotateLeft_length k Y).trans hlen)) := by
      congr 1
      exact Function.iterate_succ_apply' rotateLeft k Y
    rw [hstep,
      thm5_dualPolygon_wellDefined_of_rotateLeft _ ((iterate_rotateLeft_length k Y).trans hlen),
      ih]

/-- **Theorem 5 (`DualShape`, injectivity up to cyclic rotation)**: For $n \ge 1$, two
$n$-tuples $Y_1, Y_2$ have the same `DualPolygonObject n` in `EuclideanSpace ℝ (Fin n)` if and
only if $Y_2$ is a cyclic rotation $R^l(Y_1)$ ($0 \le l < n$) of $Y_1$. -/
theorem thm5_dualPolygon_injective {n : ℕ} (hn : 1 ≤ n) {Y₁ Y₂ : List ℕ}
    (h₁ : Y₁.length = n) (h₂ : Y₂.length = n) :
    dualPolygonObject Y₁ h₁ = dualPolygonObject Y₂ h₂ ↔
      ∃ l < n, Y₂ = rotateLeft^[l] Y₁ := by
  constructor
  · intro heq
    have hmem₂ : tupleToEuclideanOfLen Y₂ h₂ ∈ (dualPolygonObject Y₂ h₂).vertices := by
      rw [mem_dualPolygonObject_vertices_iff]
      exact ⟨0, by omega, rfl⟩
    rw [← heq, mem_dualPolygonObject_vertices_iff] at hmem₂
    obtain ⟨l, hl, hvl⟩ := hmem₂
    refine ⟨l, hl, ?_⟩
    exact tupleToEuclideanOfLen_injective h₂ ((iterate_rotateLeft_length l Y₁).trans h₁) hvl.symm
  · rintro ⟨l, -, rfl⟩
    exact (thm5_dualPolygon_wellDefined_of_iterate_rotateLeft Y₁ h₁ l).symm

/-! ### 4. Conjecture 3 (Geometric Zero-Axis Conjecture) and Equivalence with Conjecture 2 -/

/-- **Conjecture 3 (`Conjecture4`)**: Excluding the all-twos point $(2, 2, \dots, 2)$, every
vertex of the dual polygon object of an LCF-satisfying tuple in $\mathbb{R}^n$ vanishes on at
least one coordinate axis ($\exists i : \mathrm{Fin}\,n, v_i = 0$). -/
def GeometricZeroAxisConjecture : Prop :=
  ∀ (n : ℕ) (_hn : 1 ≤ n) (Y : List ℕ) (hlen : Y.length = n),
    SatisfiesLCF Y →
      dualPolygonObject Y hlen ≠ dualPolygonObject (List.replicate n 2) (List.length_replicate) →
      ∀ v ∈ (dualPolygonObject Y hlen).vertices, ∃ i : Fin n, v i = 0

/-- Definitional unfolding of `GeometricZeroAxisConjecture`. -/
lemma geometricZeroAxisConjecture_def :
    GeometricZeroAxisConjecture =
      (∀ (n : ℕ) (_hn : 1 ≤ n) (Y : List ℕ) (hlen : Y.length = n),
        SatisfiesLCF Y →
          dualPolygonObject Y hlen ≠
            dualPolygonObject (List.replicate n 2) (List.length_replicate) →
          ∀ v ∈ (dualPolygonObject Y hlen).vertices, ∃ i : Fin n, v i = 0) :=
  rfl

/-- Helper: a tuple $Y$ of length $n$ equals `List.replicate n 2` if and only if
`dualPolygonObject Y hlen = dualPolygonObject (List.replicate n 2) _`. -/
theorem dualPolygonObject_eq_replicate_two_iff {n : ℕ} (hn : 1 ≤ n) {Y : List ℕ}
    (hlen : Y.length = n) :
    dualPolygonObject Y hlen =
      dualPolygonObject (List.replicate n 2) (List.length_replicate) ↔
      Y = List.replicate n 2 := by
  rw [thm5_dualPolygon_injective hn hlen List.length_replicate]
  constructor
  · rintro ⟨l, hl, hrot⟩
    have hrot_rep : ∀ m : ℕ, rotateLeft^[m] (List.replicate n 2) = List.replicate n 2 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih]
        cases n with
        | zero => rfl
        | succ k => simp [List.replicate_succ, rotateLeft_cons, ← List.replicate_succ']
    have hback := congrArg (fun Z ↦ rotateLeft^[n - l] Z) hrot.symm
    rw [hrot_rep, ← Function.iterate_add_apply] at hback
    have hsum : n - l + l = Y.length := by omega
    rw [hsum, iterate_rotateLeft_self_length] at hback
    exact hback
  · rintro rfl
    exact ⟨0, by omega, rfl⟩

/-- Equivalence stated in Section 4: `ZeroEntryConjecture` (Conjecture 2) holds if and only if
`GeometricZeroAxisConjecture` (Conjecture 3) holds. -/
theorem zeroEntryConjecture_iff_geometricZeroAxisConjecture :
    ZeroEntryConjecture ↔ GeometricZeroAxisConjecture := by
  constructor
  · intro hconj2 n hn Y hlen hsat hobj_ne v hv
    rw [mem_dualPolygonObject_vertices_iff] at hv
    obtain ⟨k, -, rfl⟩ := hv
    have hY_ne : Y ≠ List.replicate n 2 :=
      fun hrep ↦ hobj_ne ((dualPolygonObject_eq_replicate_two_iff hn hlen).mpr hrep)
    have hrot_sat : SatisfiesLCF (rotateLeft^[k] Y) :=
      thm2_satisfiesLCF_iterate_rotateLeft hsat k
    have hrot_ne : rotateLeft^[k] Y ≠ List.replicate (rotateLeft^[k] Y).length 2 := by
      intro hrep
      rw [iterate_rotateLeft_length, hlen] at hrep
      have heq_obj : dualPolygonObject Y hlen =
          dualPolygonObject (List.replicate n 2) List.length_replicate := by
        rw [← thm5_dualPolygon_wellDefined_of_iterate_rotateLeft Y hlen k]
        congr 1
      exact hobj_ne heq_obj
    have h0_mem : 0 ∈ rotateLeft^[k] Y := hconj2 (rotateLeft^[k] Y) hrot_sat hrot_ne
    obtain ⟨idx, hidx_lt, hidx_val⟩ := List.mem_iff_getElem.mp h0_mem
    have hidx_n : idx < n := by
      rw [← hlen, ← iterate_rotateLeft_length k Y]
      exact hidx_lt
    refine ⟨⟨idx, hidx_n⟩, ?_⟩
    simp [dualPolygonVertex, hidx_val]
  · intro hconj3 Y hsat hne
    have hn : 1 ≤ Y.length := List.length_pos_iff.mpr hsat.1
    have hobj_ne : dualPolygonObject Y rfl ≠
        dualPolygonObject (List.replicate Y.length 2) List.length_replicate :=
      fun heq ↦ hne ((dualPolygonObject_eq_replicate_two_iff hn rfl).mp heq)
    have hv0 : dualPolygonVertex Y rfl 0 ∈ (dualPolygonObject Y rfl).vertices := by
      rw [mem_dualPolygonObject_vertices_iff]
      exact ⟨0, hn, rfl⟩
    obtain ⟨i, hi⟩ := hconj3 Y.length hn Y rfl hsat hobj_ne _ hv0
    simp only [dualPolygonVertex_zero, tupleToEuclideanOfLen_apply, Nat.cast_eq_zero] at hi
    rw [← hi]
    exact List.getElem_mem i.2

/-- Conditional consequence stated in Section 4: assuming `GeometricZeroAxisConjecture`, any
LCF-satisfying tuple whose entries are all positive ($y_i \ge 1$, the condition for classical
Collatz cycles) must equal $(2, 2, \dots, 2)$ and have $F_L(Y) = 1$. -/
theorem geometricZeroAxisConjecture_implies_no_nontrivial_classic_cycle
    (hconj : GeometricZeroAxisConjecture) {Y : List ℕ} (hY : SatisfiesLCF Y)
    (hpos : ∀ y ∈ Y, 1 ≤ y) :
    Y = List.replicate Y.length 2 ∧ loosenedCollatzFunction Y = 1 :=
  zeroEntryConjecture_implies_all_pos_eq_replicate_two
    (zeroEntryConjecture_iff_geometricZeroAxisConjecture.mpr hconj) hY hpos

/-! ### 5. Rotational Symmetry About the Main Diagonal ($x_1 = x_2 = \dots = x_n$) -/

/-- Image of a `DualPolygonObject n` under a linear isometry equivalence of
`EuclideanSpace ℝ (Fin n)`. -/
def DualPolygonObject.mapIsometry {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (P : DualPolygonObject n) : DualPolygonObject n where
  vertices := P.vertices.map T
  edges := P.edges.map (Prod.map T T)

/-- `dualPolygonObject Y hlen` is invariant under `cyclicShiftLinearIsometry n`. -/
theorem dualPolygonObject_mapIsometry_cyclicShift {n : ℕ} (Y : List ℕ) (hlen : Y.length = n) :
    (dualPolygonObject Y hlen).mapIsometry (cyclicShiftLinearIsometry n) =
      dualPolygonObject Y hlen := by
  have hmap : (dualPolygonObject Y hlen).mapIsometry (cyclicShiftLinearIsometry n) =
      dualPolygonObject (rotateLeft Y) ((rotateLeft_length Y).trans hlen) := by
    ext1
    · simp only [DualPolygonObject.mapIsometry, dualPolygonObject, Multiset.map_coe,
        List.map_map, Function.comp_def, ← dualPolygonVertex_succ]
      congr 1
    · simp only [DualPolygonObject.mapIsometry, dualPolygonObject, Multiset.map_coe,
        List.map_map, Function.comp_def]
      congr 1
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_map, Prod.map_apply, dualPolygonEdge, ← dualPolygonVertex_succ]
      refine Prod.ext ?_ ?_ <;> (unfold dualPolygonVertex; congr 1)
  rw [hmap, thm5_dualPolygon_wellDefined_of_rotateLeft]

/-- **Diagonal Rotation Invariance Conjecture (`main.tex:467`)**: For every dimension $n \ge 3$
and every $n$-tuple $Y$ satisfying the LCF, the dual geometric object `dualPolygonObject Y hlen`
in $\mathbb{R}^n$ is invariant under some nontrivial proper rotation $T \in SO(n)$ fixing the
main diagonal line $x_1 = x_2 = \dots = x_n$ pointwise. -/
def DiagonalRotationInvarianceConjecture : Prop :=
  ∀ (n : ℕ) (_hn : 3 ≤ n) (Y : List ℕ) (hlen : Y.length = n),
    SatisfiesLCF Y →
      ∃ T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        T ≠ LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)) ∧
          LinearMap.det T.toLinearMap = 1 ∧
          (∀ x : EuclideanSpace ℝ (Fin n), (∀ i j : Fin n, x i = x j) → T x = x) ∧
          (dualPolygonObject Y hlen).mapIsometry T = dualPolygonObject Y hlen

/-- Definitional unfolding of `DiagonalRotationInvarianceConjecture`. -/
lemma diagonalRotationInvarianceConjecture_def :
    DiagonalRotationInvarianceConjecture =
      (∀ (n : ℕ) (_hn : 3 ≤ n) (Y : List ℕ) (hlen : Y.length = n),
        SatisfiesLCF Y →
          ∃ T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
            T ≠ LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)) ∧
              LinearMap.det T.toLinearMap = 1 ∧
              (∀ x : EuclideanSpace ℝ (Fin n), (∀ i j : Fin n, x i = x j) → T x = x) ∧
              (dualPolygonObject Y hlen).mapIsometry T = dualPolygonObject Y hlen) :=
  rfl

/-- Proof of `DiagonalRotationInvarianceConjecture` (`main.tex:467`): for every $n \ge 3$, the
squared cyclic coordinate shift
`T = (cyclicShiftLinearIsometry n).trans (cyclicShiftLinearIsometry n)`
is a nontrivial proper rotation ($\det T = 1$) fixing the main diagonal $x_1 = x_2 = \dots = x_n$
pointwise and leaving `dualPolygonObject Y hlen` invariant. -/
theorem diagonalRotationInvarianceConjecture_holds :
    DiagonalRotationInvarianceConjecture := by
  intro n hn Y hlen _hsat
  let S := cyclicShiftLinearIsometry n
  let T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := S.trans S
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro hrefl
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
    have hm : 2 ≤ m := by omega
    let v : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 fun i : Fin (m + 1) ↦ (i.1 : ℝ)
    have hv := congrFun (congrArg WithLp.ofLp (congrArg (fun f ↦ f v) hrefl)) ⟨0, by omega⟩
    have h0 : finRotate (m + 1) ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
      finRotate_of_lt (by omega : 0 < m)
    have h1 : finRotate (m + 1) ⟨1, by omega⟩ = ⟨2, by omega⟩ :=
      finRotate_of_lt (by omega : 1 < m)
    simp only [T, S, v, LinearIsometryEquiv.trans_apply, cyclicShiftLinearIsometry_apply,
      LinearIsometryEquiv.coe_refl, id_eq, h0, h1] at hv
    norm_num at hv
  · have hcomp : T.toLinearMap = S.toLinearMap.comp S.toLinearMap := rfl
    rw [hcomp, LinearMap.det_comp]
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b]
    have hmat : LinearMap.toMatrix b b S.toLinearMap =
        (1 : Matrix (Fin n) (Fin n) ℝ).submatrix (finRotate n) id := by
      ext i j
      simp only [b, S, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
        EuclideanSpace.basisFun_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq, eq_comm]
      change (EuclideanSpace.single j (1 : ℝ)) (finRotate n i) = _
      simp [eq_comm]
    rw [hmat, Matrix.det_permute (finRotate n) (1 : Matrix (Fin n) (Fin n) ℝ), Matrix.det_one,
      mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (finRotate n)) with hs | hs <;> simp [hs]
  · intro x hdiag
    simp only [T, S, LinearIsometryEquiv.trans_apply]
    rw [cyclicShiftLinearIsometry_fix_diagonal x hdiag,
      cyclicShiftLinearIsometry_fix_diagonal x hdiag]
  · simp only [T, S, DualPolygonObject.mapIsometry, LinearIsometryEquiv.trans_apply]
    have hstep := dualPolygonObject_mapIsometry_cyclicShift Y hlen
    have hverts : (dualPolygonObject Y hlen).vertices.map
        (cyclicShiftLinearIsometry n ∘ cyclicShiftLinearIsometry n) =
        (dualPolygonObject Y hlen).vertices := by
      have hv1 : (dualPolygonObject Y hlen).vertices.map (cyclicShiftLinearIsometry n) =
          (dualPolygonObject Y hlen).vertices :=
        congrArg DualPolygonObject.vertices hstep
      rw [← Multiset.map_map, hv1, hv1]
    have hedges : (dualPolygonObject Y hlen).edges.map
        (Prod.map (fun x ↦ cyclicShiftLinearIsometry n (cyclicShiftLinearIsometry n x))
          (fun x ↦ cyclicShiftLinearIsometry n (cyclicShiftLinearIsometry n x))) =
        (dualPolygonObject Y hlen).edges := by
      have he1 : (dualPolygonObject Y hlen).edges.map
          (Prod.map (cyclicShiftLinearIsometry n) (cyclicShiftLinearIsometry n)) =
          (dualPolygonObject Y hlen).edges :=
        congrArg DualPolygonObject.edges hstep
      have hcomp_prod : Prod.map
          (fun x ↦ cyclicShiftLinearIsometry n (cyclicShiftLinearIsometry n x))
          (fun x ↦ cyclicShiftLinearIsometry n (cyclicShiftLinearIsometry n x)) =
          (Prod.map (cyclicShiftLinearIsometry n) (cyclicShiftLinearIsometry n)) ∘
            (Prod.map (cyclicShiftLinearIsometry n) (cyclicShiftLinearIsometry n)) := by
        ext p <;> rfl
      rw [hcomp_prod, ← Multiset.map_map, he1, he1]
    ext1
    · exact hverts
    · exact hedges

end Papers.arxiv_2109_01180
