module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. C. Divi, C. V. Verhoosel, F. Auricchio,
   A. Reali, E. H. van Brummelen, "Topology-preserving Scan-based Immersed Isogeometric
   Analysis", arXiv:2106.12347, https://arxiv.org/abs/2106.12347, DOI:
   https://doi.org/10.1016/j.cma.2022.114648. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12347.WindowTopology

import PaperLib.Combinatorics.CubicalComplex.FaceVector.Basic

/-!
# Concrete 2D Benchmarks for Moving-Window Topological Comparison and Filtering

Fast incremental 2D cubical Euler-characteristic evaluator (`listEulerChar2`) and concrete
$5 \times 5$ binary image benchmarks witnessing the three topological comparison cases of Figure 7
and the boundary-masking and window-radius sensitivity behavior of Figures 8–10.

## Main declarations

- `VoxelTopology.faceOfVoxel`, `VoxelTopology.voxelFaceCompat2`,
  `VoxelTopology.listEulerChar2`, `VoxelTopology.voxelEulerChar_toFinset_eq_listEulerChar2`:
  verified incremental face-link Euler-characteristic evaluator on 2D voxel lists.
- `VoxelTopology.dims5`, `VoxelTopology.center5`, `VoxelTopology.liftPts`: $5 \times 5$ grid
  coordinates and list-backed voxel regions.
- `VoxelTopology.benchV1`, `VoxelTopology.benchS1`, `VoxelTopology.benchS2`,
  `VoxelTopology.benchV3`, `VoxelTopology.benchS3`: concrete 2D benchmark pairs.
- `VoxelTopology.windowCompare_benchV1_benchS1`,
  `VoxelTopology.windowCompare_benchV1_benchS2`,
  `VoxelTopology.windowCompare_benchV3_benchS3`,
  `VoxelTopology.boundaryMask_benchV3_benchS3_r2`,
  `VoxelTopology.windowCompare_benchV3_filterMask_r2`,
  `VoxelTopology.windowCompare_benchV3_filterMask_r1`,
  `VoxelTopology.windowCompare_benchV3_filterMask_r3`: verified Figure 7 and Figure 10 theorems.

## Source correspondence

- Figure 7 (`chapters/comparison.tex`):
  - Row 1 (equivalent topology under geometric change): `VoxelTopology.benchV1`,
    `VoxelTopology.benchS1`, `VoxelTopology.windowCompare_benchV1_benchS1`.
  - Row 2 (topology loss via filled hole): `VoxelTopology.benchS2`,
    `VoxelTopology.windowCompare_benchV1_benchS2`.
  - Row 3 (false mismatch from boundary spillover): `VoxelTopology.benchV3`,
    `VoxelTopology.benchS3`, `VoxelTopology.windowCompare_benchV3_benchS3`.
- Figures 8–10 (`chapters/adaptive_segmentation.tex`, Sections 3.1.3 and 3.3):
  `VoxelTopology.boundaryMask_benchV3_benchS3_r2`,
  `VoxelTopology.windowCompare_benchV3_filterMask_r2`, and window-radius behavior for
  $r \in \{1, 2, 3\}$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_12347.VoxelTopology

section IncrementalEuler2D

/-- Subcube of `voxelSubcube dims v` obtained by setting each free coordinate `⟨i, v i⟩` to
`f i : Option Bool`. -/
@[expose] def faceOfVoxel {d : ℕ} (dims : Fin d → ℕ) (v : VoxelIndex dims)
    (f : Fin d → Option Bool) : Subcube (GridCoord dims) :=
  ⟨fun ⟨i, m⟩ ↦
    if m.val < (v i).val then some true
    else if m.val = (v i).val then f i
    else some false⟩

/-- Evaluating `faceOfVoxel dims v f` at its center coordinate `⟨i, v i⟩` returns `f i`. -/
@[simp]
lemma faceOfVoxel_apply_self {d : ℕ} (dims : Fin d → ℕ) (v : VoxelIndex dims)
    (f : Fin d → Option Bool) (i : Fin d) :
    faceOfVoxel dims v f ⟨i, v i⟩ = f i := by
  simp [faceOfVoxel]

/-- The local face parameterization `faceOfVoxel dims v` is injective. -/
lemma faceOfVoxel_inj {d : ℕ} (dims : Fin d → ℕ) (v : VoxelIndex dims) :
    Function.Injective (faceOfVoxel dims v) := by
  intro f g hfg
  funext i
  simpa [faceOfVoxel_apply_self] using congrArg (fun c : Subcube (GridCoord dims) ↦ c ⟨i, v i⟩) hfg

/-- Every `faceOfVoxel dims v f` is a subface of `voxelSubcube dims v`. -/
lemma faceOfVoxel_le_voxelSubcube {d : ℕ} (dims : Fin d → ℕ) (v : VoxelIndex dims)
    (f : Fin d → Option Bool) : faceOfVoxel dims v f ≤ voxelSubcube dims v := by
  intro ⟨i, m⟩ b hv
  rw [voxelSubcube_apply] at hv
  change (if m.val < (v i).val then some true
    else if m.val = (v i).val then f i
    else some false) = some b
  by_cases hlt : m.val < (v i).val
  · rw [ite_eq_left hlt] at hv ⊢; exact hv
  · rw [ite_eq_right hlt] at hv ⊢
    by_cases heq : m.val = (v i).val
    · rw [ite_eq_left heq] at hv; cases hv
    · rw [ite_eq_right heq] at hv ⊢; exact hv

/-- Every subface `c ≤ voxelSubcube dims v` arises as `faceOfVoxel dims v f`. -/
lemma exists_faceOfVoxel_of_le {d : ℕ} {dims : Fin d → ℕ} {v : VoxelIndex dims}
    {c : Subcube (GridCoord dims)} (hc : c ≤ voxelSubcube dims v) :
    ∃ f : Fin d → Option Bool, c = faceOfVoxel dims v f := by
  refine ⟨fun i ↦ c ⟨i, v i⟩, Subcube.ext fun ⟨i, m⟩ ↦ ?_⟩
  change c ⟨i, m⟩ =
    if m.val < (v i).val then some true
    else if m.val = (v i).val then c ⟨i, v i⟩
    else some false
  by_cases hlt : m.val < (v i).val
  · rw [ite_eq_left hlt]
    exact hc ⟨i, m⟩ true (by rw [voxelSubcube_apply, ite_eq_left hlt])
  · rw [ite_eq_right hlt]
    by_cases heq : m.val = (v i).val
    · rw [ite_eq_left heq]
      exact congrArg (fun x ↦ c ⟨i, x⟩) (Fin.ext heq)
    · rw [ite_eq_right heq]
      exact hc ⟨i, m⟩ false (by rw [voxelSubcube_apply, ite_eq_right hlt, ite_eq_right heq])

/-- Dimension of a 2D voxel face equals the number of `none` entries in `(p.1, p.2)`. -/
lemma dim_faceOfVoxel_two {dims : Fin 2 → ℕ} (v : VoxelIndex dims)
    (p : Option Bool × Option Bool) :
    (faceOfVoxel dims v ![p.1, p.2]).dim =
      (if p.1.isNone then 1 else 0) + (if p.2.isNone then 1 else 0) := by
  have hfree : (faceOfVoxel dims v ![p.1, p.2]).freeSet =
      (fun i : Fin 2 ↦ (⟨i, v i⟩ : GridCoord dims)) '' {i | ![p.1, p.2] i = none} := by
    ext ⟨i, m⟩
    simp only [Subcube.mem_freeSet_iff, faceOfVoxel, Subcube.coe_mk, Set.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · intro h
      split_ifs at h with hlt heq
      exact ⟨i, h, congrArg (fun x ↦ (⟨i, x⟩ : GridCoord dims)) (Fin.ext heq.symm)⟩
    · rintro ⟨j, hj, hij⟩
      have hax : j = i := congrArg GridCoord.axis hij
      subst hax
      have hm : v j = m :=
        Fin.ext (by simpa using congrArg (fun x : GridCoord dims ↦ (x.pos : ℕ)) hij)
      simp [← hm, hj]
  have hset_eq : {i : Fin 2 | ![p.1, p.2] i = none} =
      ((Finset.univ.filter fun i : Fin 2 ↦ ![p.1, p.2] i = none) : Set (Fin 2)) := by
    ext i; simp
  rw [Subcube.dim_def, hfree,
    Set.ncard_image_of_injective _ (fun _ _ h ↦ congrArg GridCoord.axis h),
    hset_eq, Set.ncard_coe_finset]
  have hset : (Finset.univ.filter fun i : Fin 2 ↦ ![p.1, p.2] i = none).card =
      (Finset.univ.filter fun i : Fin 2 ↦ (![p.1, p.2] i).isNone = true).card := by
    congr 1; ext i; cases ![p.1, p.2] i <;> simp
  rw [hset, Finset.card_filter, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  cases p.1 <;> cases p.2 <;> simp

/-- Boolean 1D compatibility test between face option `o : Option Bool` on voxel coordinate `a`
and neighboring voxel coordinate `b`. -/
def axisFaceCompat (a b : ℕ) : Option Bool → Bool
  | none => b == a
  | some false => b == a || b + 1 == a
  | some true => b == a || a + 1 == b

/-- Correctness characterization of `axisFaceCompat`. -/
lemma axisFaceCompat_eq_true_iff {a b : ℕ} : ∀ o : Option Bool,
    axisFaceCompat a b o = true ↔
      match o with
      | none => b = a
      | some false => b = a ∨ b + 1 = a
      | some true => b = a ∨ a + 1 = b
  | none => by simp [axisFaceCompat]
  | some false => by simp [axisFaceCompat]
  | some true => by simp [axisFaceCompat]

/-- Boolean 2D face-inclusion predicate: `true` iff
`faceOfVoxel dims v ![p.1, p.2] ≤ voxelSubcube dims u`. -/
def voxelFaceCompat2 {dims : Fin 2 → ℕ} (v : VoxelIndex dims)
    (p : Option Bool × Option Bool) (u : VoxelIndex dims) : Bool :=
  axisFaceCompat (v 0).val (u 0).val p.1 && axisFaceCompat (v 1).val (u 1).val p.2

private lemma faceOfVoxel_le_voxelSubcube_iff_axis {d : ℕ} {dims : Fin d → ℕ}
    {v u : VoxelIndex dims} {f : Fin d → Option Bool} :
    faceOfVoxel dims v f ≤ voxelSubcube dims u ↔
      ∀ i : Fin d, match f i with
        | none => (u i).val = (v i).val
        | some false => (u i).val = (v i).val ∨ (u i).val + 1 = (v i).val
        | some true => (u i).val = (v i).val ∨ (v i).val + 1 = (u i).val := by
  constructor
  · intro h i
    cases hfi : f i with
    | none =>
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hfalse := h ⟨i, v i⟩ false (by
          rw [voxelSubcube_apply, ite_eq_right (by omega), ite_eq_right (by omega)])
        simp [faceOfVoxel_apply_self, hfi] at hfalse
      · have htrue := h ⟨i, v i⟩ true (by rw [voxelSubcube_apply, ite_eq_left hgt])
        simp [faceOfVoxel_apply_self, hfi] at htrue
    | some b =>
      cases b
      · by_contra hnot
        have hcases : (v i).val < (u i).val ∨ (u i).val + 1 < (v i).val := by omega
        rcases hcases with hgt | hlt2
        · have htrue := h ⟨i, v i⟩ true (by rw [voxelSubcube_apply, ite_eq_left hgt])
          simp [faceOfVoxel_apply_self, hfi] at htrue
        · let m : Fin (dims i) := ⟨(u i).val + 1, by have := (v i).isLt; omega⟩
          have hfalse := h ⟨i, m⟩ false (by
            rw [voxelSubcube_apply, ite_eq_right (by dsimp [m]; omega),
              ite_eq_right (by dsimp [m]; omega)])
          change (if m.val < (v i).val then some true
            else if m.val = (v i).val then f i
            else some false) = some false at hfalse
          rw [ite_eq_left (by dsimp [m]; omega)] at hfalse
          cases hfalse
      · by_contra hnot
        have hcases : (u i).val < (v i).val ∨ (v i).val + 1 < (u i).val := by omega
        rcases hcases with hlt | hgt2
        · have hfalse := h ⟨i, v i⟩ false (by
            rw [voxelSubcube_apply, ite_eq_right (by omega), ite_eq_right (by omega)])
          simp [faceOfVoxel_apply_self, hfi] at hfalse
        · let m : Fin (dims i) := ⟨(v i).val + 1, by have := (u i).isLt; omega⟩
          have htrue := h ⟨i, m⟩ true (by
            rw [voxelSubcube_apply, ite_eq_left (by dsimp [m]; omega)])
          change (if m.val < (v i).val then some true
            else if m.val = (v i).val then f i
            else some false) = some true at htrue
          rw [ite_eq_right (by dsimp [m]; omega), ite_eq_right (by dsimp [m]; omega)] at htrue
          cases htrue
  · intro h ⟨i, m⟩ b hub
    have hi := h i
    rw [voxelSubcube_apply] at hub
    dsimp [faceOfVoxel]
    cases hfi : f i with
    | none =>
      rw [hfi] at hi
      simp only at hi
      split_ifs at hub ⊢ <;> omega
    | some b' =>
      rw [hfi] at hi
      cases b'
      · rcases hi with heq | hsucc
        · split_ifs at hub ⊢ <;> omega
        · split_ifs at hub ⊢ with h1 h2 <;> simp_all <;> omega
      · rcases hi with heq | hsucc
        · split_ifs at hub ⊢ <;> omega
        · split_ifs at hub ⊢ with h1 h2 <;> simp_all <;> omega

/-- `voxelFaceCompat2 v p u = true` iff the 2D face `faceOfVoxel dims v ![p.1, p.2]` is a face of
`voxelSubcube dims u`. -/
lemma voxelFaceCompat2_eq_true_iff {dims : Fin 2 → ℕ} (v : VoxelIndex dims)
    (p : Option Bool × Option Bool) (u : VoxelIndex dims) :
    voxelFaceCompat2 v p u = true ↔ faceOfVoxel dims v ![p.1, p.2] ≤ voxelSubcube dims u := by
  rw [faceOfVoxel_le_voxelSubcube_iff_axis, Fin.forall_fin_two]
  simp only [voxelFaceCompat2, Bool.and_eq_true, axisFaceCompat_eq_true_iff,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rcases p with ⟨_ | (_ | _), _ | (_ | _)⟩ <;> rfl

/-- All `9` local face types `Option Bool × Option Bool` of a 2D voxel. -/
def allFacePairs : List (Option Bool × Option Bool) :=
  [ (none, none), (none, some false), (none, some true),
    (some false, none), (some false, some false), (some false, some true),
    (some true, none), (some true, some false), (some true, some true) ]

private lemma nodup_allFacePairs : allFacePairs.Nodup := by decide

private lemma mem_allFacePairs (p : Option Bool × Option Bool) : p ∈ allFacePairs := by
  rcases p with ⟨a, b⟩
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> decide

/-- Number of free coordinates (`none`) in a 2D face signature `(p.1, p.2)`. -/
def freeCount2 (p : Option Bool × Option Bool) : ℕ :=
  (if p.1.isNone then 1 else 0) + (if p.2.isNone then 1 else 0)

/-- Computable 2D voxel list membership using only natural-number coordinate equality. -/
def memVoxel2 {dims : Fin 2 → ℕ} (v : VoxelIndex dims) : List (VoxelIndex dims) → Bool
  | [] => false
  | u :: us => ((u 0).val == (v 0).val && (u 1).val == (v 1).val) || memVoxel2 v us

private lemma memVoxel2_eq_true_iff {dims : Fin 2 → ℕ} (v : VoxelIndex dims) :
    ∀ vs : List (VoxelIndex dims), memVoxel2 v vs = true ↔ v ∈ vs
  | [] => by simp [memVoxel2]
  | u :: us => by
    rw [memVoxel2, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
      memVoxel2_eq_true_iff v us, List.mem_cons]
    refine or_congr ?_ Iff.rfl
    exact ⟨fun ⟨h0, h1⟩ ↦ funext (Fin.cases (Fin.ext h0.symm)
      (fun j ↦ by rw [Subsingleton.elim j 0]; exact Fin.ext h1.symm)),
      fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- Link Euler characteristic of `v` with the cubical complex of `vs`. -/
def linkEuler2 {dims : Fin 2 → ℕ} (vs : List (VoxelIndex dims))
    (v : VoxelIndex dims) : ℤ :=
  (allFacePairs.map fun p ↦
    if vs.any (voxelFaceCompat2 v p) then (-1 : ℤ) ^ freeCount2 p else 0).sum

/-- Verified incremental Euler-characteristic evaluator on a list of 2D voxels. -/
def listEulerChar2 (dims : Fin 2 → ℕ) : List (VoxelIndex dims) → ℤ
  | [] => 0
  | v :: vs =>
    if memVoxel2 v vs then listEulerChar2 dims vs
    else listEulerChar2 dims vs + 1 - linkEuler2 vs v

private lemma eulerChar_cube_inf_eq_linkEuler2 {dims : Fin 2 → ℕ}
    (vs : List (VoxelIndex dims)) (v : VoxelIndex dims) :
    (CubicalComplex.cube (voxelSubcube dims v) (Subcube.isFiniteDim_of_finite _) ⊓
      toCubicalComplex dims vs.toFinset).eulerChar = linkEuler2 vs v := by
  classical
  let K := CubicalComplex.cube (voxelSubcube dims v) (Subcube.isFiniteDim_of_finite _) ⊓
    toCubicalComplex dims vs.toFinset
  have hK : K.cells.Finite := Set.toFinite _
  rw [CubicalComplex.eulerChar_eq_sum_toFinset hK]
  let hitPairs := allFacePairs.filter fun p ↦ vs.any (voxelFaceCompat2 v p)
  have hhit_nodup : hitPairs.Nodup := nodup_allFacePairs.filter _
  have hsum : ∑ c ∈ hK.toFinset, (-1 : ℤ) ^ c.dim =
      ∑ p ∈ hitPairs.toFinset, (-1 : ℤ) ^ (freeCount2 p) := by
    refine Finset.sum_bij (fun c hc ↦ (c ⟨0, v 0⟩, c ⟨1, v 1⟩))
      (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ h ↦ ?_) (fun p hp ↦ ?_) (fun c hc ↦ ?_)
    · have hcK : c ∈ K := hK.mem_toFinset.mp hc
      obtain ⟨hcv, hu⟩ := CubicalComplex.mem_inf_iff.mp hcK
      rw [CubicalComplex.mem_cube_iff] at hcv
      rw [mem_toCubicalComplex_iff] at hu
      obtain ⟨u, hu_mem, hcu⟩ := hu
      rw [List.mem_toFinset] at hu_mem
      obtain ⟨f, rfl⟩ := exists_faceOfVoxel_of_le hcv
      have hf : f = ![f 0, f 1] := funext (Fin.cases rfl (fun j ↦ by
        rw [Subsingleton.elim j 0]; rfl))
      have hcompat : voxelFaceCompat2 v (f 0, f 1) u = true :=
        (voxelFaceCompat2_eq_true_iff v (f 0, f 1) u).mpr (hf ▸ hcu)
      simp only [faceOfVoxel_apply_self, List.mem_toFinset, hitPairs, List.mem_filter]
      exact ⟨mem_allFacePairs _, List.any_eq_true.mpr ⟨u, hu_mem, hcompat⟩⟩
    · have hc₁K := (CubicalComplex.mem_inf_iff.mp (hK.mem_toFinset.mp hc₁)).1
      have hc₂K := (CubicalComplex.mem_inf_iff.mp (hK.mem_toFinset.mp hc₂)).1
      rw [CubicalComplex.mem_cube_iff] at hc₁K hc₂K
      obtain ⟨f₁, rfl⟩ := exists_faceOfVoxel_of_le hc₁K
      obtain ⟨f₂, rfl⟩ := exists_faceOfVoxel_of_le hc₂K
      simp only [faceOfVoxel_apply_self, Prod.mk.injEq] at h
      congr 1
      funext i
      fin_cases i <;> [exact h.1; exact h.2]
    · simp only [List.mem_toFinset, hitPairs, List.mem_filter, List.any_eq_true] at hp
      obtain ⟨_, u, hu, hcompat⟩ := hp
      refine ⟨faceOfVoxel dims v ![p.1, p.2], ?_, ?_⟩
      · rw [hK.mem_toFinset]
        exact CubicalComplex.mem_inf_iff.mpr
          ⟨CubicalComplex.mem_cube_iff.mpr (faceOfVoxel_le_voxelSubcube dims v _),
            mem_toCubicalComplex_iff.mpr ⟨u, List.mem_toFinset.mpr hu,
              (voxelFaceCompat2_eq_true_iff v p u).mp hcompat⟩⟩
      · simp [faceOfVoxel_apply_self]
    · have hcK := (CubicalComplex.mem_inf_iff.mp (hK.mem_toFinset.mp hc)).1
      rw [CubicalComplex.mem_cube_iff] at hcK
      obtain ⟨f, rfl⟩ := exists_faceOfVoxel_of_le hcK
      have hf : f = ![f 0, f 1] := funext (Fin.cases rfl (fun j ↦ by
        rw [Subsingleton.elim j 0]; rfl))
      conv_lhs => rw [hf]
      rw [dim_faceOfVoxel_two v (f 0, f 1)]
      simp [faceOfVoxel_apply_self, freeCount2]
  rw [hsum, List.sum_toFinset _ hhit_nodup]
  change (hitPairs.map fun p ↦ (-1 : ℤ) ^ freeCount2 p).sum = linkEuler2 vs v
  rw [linkEuler2]
  dsimp only [hitPairs]
  clear hsum hhit_nodup hitPairs hK K
  induction allFacePairs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.filter_cons]
    by_cases hp : vs.any (voxelFaceCompat2 v p) = true
    · rw [ite_eq_left hp, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, hp]
      simp only [ite_true, ih]
    · have hp' : vs.any (voxelFaceCompat2 v p) = false := Bool.eq_false_iff.mpr hp
      rw [ite_eq_right hp, List.map_cons, List.sum_cons, hp']
      simp only [Bool.false_eq_true, ite_false, zero_add, ih]

/-- Equivalence between `voxelEulerChar dims l.toFinset` and the fast computable evaluator
`listEulerChar2 dims l`. -/
theorem voxelEulerChar_toFinset_eq_listEulerChar2 (dims : Fin 2 → ℕ)
    (l : List (VoxelIndex dims)) :
    voxelEulerChar dims l.toFinset = listEulerChar2 dims l := by
  classical
  induction l with
  | nil => simp [listEulerChar2]
  | cons v vs ih =>
    rw [listEulerChar2]
    by_cases hv : memVoxel2 v vs = true
    · have hv_mem : v ∈ vs := (memVoxel2_eq_true_iff v vs).mp hv
      have hset : (v :: vs).toFinset = vs.toFinset := by ext u; simp [hv_mem]
      rw [ite_eq_left hv, hset, ih]
    · have hv_nmem : v ∉ vs := fun hm ↦ hv ((memVoxel2_eq_true_iff v vs).mpr hm)
      have hv' : v ∉ vs.toFinset := by simpa using hv_nmem
      rw [ite_eq_right hv, List.toFinset_cons, voxelEulerChar_def, toCubicalComplex_insert]
      have hval := CubicalComplex.eulerChar_sup_add_inf
        (CubicalComplex.finite_cells_cube (voxelSubcube dims v)
          (Subcube.isFiniteDim_of_finite _))
        (finite_cells_toCubicalComplex dims vs.toFinset)
      rw [CubicalComplex.eulerChar_cube, eulerChar_cube_inf_eq_linkEuler2,
        ← voxelEulerChar_def, ih] at hval
      omega

end IncrementalEuler2D

section Benchmarks5x5

/-- `5 × 5` 2D voxel grid bounds. -/
@[expose] def dims5 : Fin 2 → ℕ := fun _ ↦ 5

/-- Construct a `5 × 5` voxel from coordinate pair `(x, y) : Fin 5 × Fin 5`. -/
def mkV2 (p : Fin 5 × Fin 5) : VoxelIndex dims5 := ![p.1, p.2]

/-- Center voxel `(2, 2)` of the `5 × 5` grid. -/
def center5 : VoxelIndex dims5 := mkV2 (2, 2)

/-- Lift a list of `Fin 5 × Fin 5` pairs to a `Finset (VoxelIndex dims5)`. -/
def liftPts (pts : List (Fin 5 × Fin 5)) : Finset (VoxelIndex dims5) :=
  (pts.map mkV2).toFinset

private def allPts5 : List (Fin 5 × Fin 5) :=
  (List.finRange 5).flatMap fun x ↦ (List.finRange 5).map fun y ↦ (x, y)

private def adjPair5 (p q : Fin 5 × Fin 5) : Bool :=
  p != q &&
    (Int.natAbs ((p.1 : ℤ) - (q.1 : ℤ)) ≤ 1) &&
    (Int.natAbs ((p.2 : ℤ) - (q.2 : ℤ)) ≤ 1)

private lemma mkV2_injective : Function.Injective mkV2 := by
  intro p q hpq
  ext1
  · exact congrFun hpq 0
  · exact congrFun hpq 1

private lemma mkV2_surjective : Function.Surjective mkV2 := fun v ↦
  ⟨(v 0, v 1), funext fun i ↦ by fin_cases i <;> rfl⟩

private lemma adjPair5_eq_true_iff (p q : Fin 5 × Fin 5) :
    adjPair5 p q = true ↔ (voxelGraph dims5).Adj (mkV2 p) (mkV2 q) := by
  rw [voxelGraph_adj_iff, mkV2_injective.ne_iff, Fin.forall_fin_two]
  simp only [adjPair5, mkV2, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, ne_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, and_assoc]

private def bfsStep5 (pts acc : List (Fin 5 × Fin 5)) : List (Fin 5 × Fin 5) :=
  acc ++ pts.filter fun q ↦ q ∉ acc && acc.any fun p ↦ adjPair5 p q

private def bfs5 (pts : List (Fin 5 × Fin 5)) (r : Fin 5 × Fin 5) : ℕ → List (Fin 5 × Fin 5)
  | 0 => [r]
  | n + 1 => bfsStep5 pts (bfs5 pts r n)

private lemma reachable_of_mem_bfs5 {pts : List (Fin 5 × Fin 5)} {r : Fin 5 × Fin 5}
    (hr : r ∈ pts) :
    ∀ n {q : Fin 5 × Fin 5}, q ∈ bfs5 pts r n →
      ∃ hq : mkV2 q ∈ liftPts pts,
        ((voxelGraph dims5).induce (liftPts pts : Set (VoxelIndex dims5))).Reachable
          ⟨mkV2 r, List.mem_toFinset.mpr (List.mem_map_of_mem hr)⟩ ⟨mkV2 q, hq⟩
  | 0, q, hq => by
    rw [bfs5, List.mem_singleton] at hq
    subst hq
    exact ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hr), SimpleGraph.Reachable.refl _⟩
  | n + 1, q, hq => by
    rw [bfs5, bfsStep5, List.mem_append, List.mem_filter] at hq
    rcases hq with hq | ⟨hq_pts, hcond⟩
    · exact reachable_of_mem_bfs5 hr n hq
    · simp only [Bool.and_eq_true, List.any_eq_true] at hcond
      obtain ⟨_, p, hp_acc, hadj⟩ := hcond
      obtain ⟨hp_lift, hreach⟩ := reachable_of_mem_bfs5 hr n hp_acc
      have hq_lift : mkV2 q ∈ liftPts pts := List.mem_toFinset.mpr (List.mem_map_of_mem hq_pts)
      exact ⟨hq_lift, hreach.trans (SimpleGraph.Adj.reachable
        ((adjPair5_eq_true_iff p q).mp hadj :
          ((voxelGraph dims5).induce (liftPts pts : Set _)).Adj
            ⟨mkV2 p, hp_lift⟩ ⟨mkV2 q, hq_lift⟩))⟩

private lemma preconnected_liftPts_of_bfs5 {pts : List (Fin 5 × Fin 5)} {r : Fin 5 × Fin 5}
    (hr : r ∈ pts) (n : ℕ) (hsub : pts.all (· ∈ bfs5 pts r n) = true) :
    ((voxelGraph dims5).induce (liftPts pts : Set (VoxelIndex dims5))).Preconnected := by
  intro ⟨u, hu⟩ ⟨v, hv⟩
  rw [liftPts, Finset.mem_coe, List.mem_toFinset, List.mem_map] at hu hv
  obtain ⟨pu, hpu, rfl⟩ := hu
  obtain ⟨pv, hpv, rfl⟩ := hv
  rw [List.all_eq_true] at hsub
  obtain ⟨_, hru⟩ := reachable_of_mem_bfs5 hr n (by simpa using hsub pu hpu)
  obtain ⟨_, hrv⟩ := reachable_of_mem_bfs5 hr n (by simpa using hsub pv hpv)
  exact hru.symm.trans hrv

private lemma liftPts_compl_eq (pts : List (Fin 5 × Fin 5)) :
    (liftPts pts)ᶜ = liftPts (allPts5.filter (· ∉ pts)) := by
  have hall : ∀ v : VoxelIndex dims5, ∃ p ∈ allPts5, mkV2 p = v := fun v ↦ by
    refine ⟨(v 0, v 1), ?_, ?_⟩
    · simp only [allPts5, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
      exact ⟨v 0, v 1, rfl⟩
    · funext i; fin_cases i <;> rfl
  ext v
  obtain ⟨p, hp_all, rfl⟩ := hall v
  simp only [Finset.mem_compl, liftPts, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · intro hnot
    exact ⟨p, ⟨hp_all, fun hp_pts ↦ hnot ⟨p, hp_pts, rfl⟩⟩, rfl⟩
  · rintro ⟨q, ⟨_, hq_not⟩, hqp⟩ hmem
    obtain ⟨q', hq', hqq'⟩ := hmem
    have : q = q' := mkV2_injective (hqp.trans hqq'.symm)
    exact hq_not (this ▸ hq')

private lemma connectedRegions_liftPts_eq (allPts : List (Fin 5 × Fin 5))
    (parts : List (List (Fin 5 × Fin 5)))
    (hne : (parts.all fun r ↦ !r.isEmpty) = true)
    (hconn : (parts.all fun r ↦ match r with
      | [] => false
      | a :: _ => r.all (· ∈ bfs5 r a 16)) = true)
    (hiso : (parts.all fun r ↦ r.all fun p ↦ allPts.all fun q ↦ !adjPair5 p q || (q ∈ r)) = true)
    (hcov1 : (allPts.all fun p ↦ parts.any fun r ↦ p ∈ r) = true)
    (hcov2 : (parts.all fun r ↦ r.all fun p ↦ p ∈ allPts) = true) :
    connectedRegions dims5 (liftPts allPts) = (parts.map liftPts).toFinset := by
  refine connectedRegions_eq_of_partition ?_ ?_ ?_ ?_
  · intro R hR
    simp only [List.mem_toFinset, List.mem_map] at hR
    obtain ⟨r, hr, rfl⟩ := hR
    have hrne := List.all_eq_true.mp hne r hr
    cases r with
    | nil => simp at hrne
    | cons a _ =>
      exact ⟨mkV2 a, List.mem_toFinset.mpr (List.mem_map_of_mem List.mem_cons_self)⟩
  · intro R hR
    simp only [List.mem_toFinset, List.mem_map] at hR
    obtain ⟨r, hr, rfl⟩ := hR
    have hcr := List.all_eq_true.mp hconn r hr
    cases r with
    | nil => simp at hcr
    | cons a t =>
      exact preconnected_liftPts_of_bfs5 List.mem_cons_self 16 (by simpa using hcr)
  · intro R hR u hu v hv hadj
    simp only [List.mem_toFinset, List.mem_map] at hR
    obtain ⟨r, hr, rfl⟩ := hR
    rw [liftPts, List.mem_toFinset, List.mem_map] at hu hv ⊢
    obtain ⟨p, hp, rfl⟩ := hu
    obtain ⟨q, hq, rfl⟩ := hv
    have hiso_r :=
      List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hiso r hr) p hp) q hq
    rw [← adjPair5_eq_true_iff] at hadj
    have hq_in : q ∈ r := by simpa [hadj] using hiso_r
    exact ⟨q, hq_in, rfl⟩
  · ext v
    simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map, id_eq]
    constructor
    · rintro ⟨R, ⟨r, hr, rfl⟩, hvR⟩
      rw [liftPts, List.mem_toFinset, List.mem_map] at hvR ⊢
      obtain ⟨p, hp, rfl⟩ := hvR
      have hp_all := List.all_eq_true.mp (List.all_eq_true.mp hcov2 r hr) p hp
      exact ⟨p, by simpa using hp_all, rfl⟩
    · intro hv
      rw [liftPts, List.mem_toFinset, List.mem_map] at hv
      obtain ⟨p, hp, rfl⟩ := hv
      have hp_parts := List.all_eq_true.mp hcov1 p hp
      simp only [List.any_eq_true, decide_eq_true_eq] at hp_parts
      obtain ⟨r, hr, hpr⟩ := hp_parts
      refine ⟨liftPts r, ⟨r, hr, rfl⟩, ?_⟩
      rw [liftPts, List.mem_toFinset, List.mem_map]
      exact ⟨p, hpr, rfl⟩

private lemma eulerChar_liftPts_eq (pts : List (Fin 5 × Fin 5)) :
    voxelEulerChar dims5 (liftPts pts) = listEulerChar2 dims5 (pts.map mkV2) :=
  voxelEulerChar_toFinset_eq_listEulerChar2 dims5 (pts.map mkV2)

private lemma eulerBuckets_card_pair {V R₁ R₂ : Finset (VoxelIndex dims5)} {c₁ c₂ : ℤ}
    (c : ℤ) (hcr : connectedRegions dims5 V = {R₁, R₂}) (hne : R₁ ≠ R₂)
    (he₁ : voxelEulerChar dims5 R₁ = c₁) (he₂ : voxelEulerChar dims5 R₂ = c₂) :
    (eulerBuckets dims5 V c).card =
      (if c₁ = c then 1 else 0) + (if c₂ = c then 1 else 0) := by
  classical
  have hmem : ∀ R, R ∈ eulerBuckets dims5 V c ↔
      (R = R₁ ∧ c₁ = c) ∨ (R = R₂ ∧ c₂ = c) := by
    intro R
    simp only [mem_eulerBuckets_iff, hcr, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hc⟩
      · exact Or.inl ⟨rfl, he₁.symm.trans hc⟩
      · exact Or.inr ⟨rfl, he₂.symm.trans hc⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl rfl, he₁⟩
      · exact ⟨Or.inr rfl, he₂⟩
  by_cases h1 : c₁ = c <;> by_cases h2 : c₂ = c
  · have hset : eulerBuckets dims5 V c = {R₁, R₂} := by
      ext R; simp [hmem, h1, h2]
    rw [hset, Finset.card_pair hne, ite_eq_left h1, ite_eq_left h2]
  · have hset : eulerBuckets dims5 V c = {R₁} := by
      ext R; simp [hmem, h1, h2]
    rw [hset, Finset.card_singleton, ite_eq_left h1, ite_eq_right h2]
  · have hset : eulerBuckets dims5 V c = {R₂} := by
      ext R; simp [hmem, h1, h2]
    rw [hset, Finset.card_singleton, ite_eq_right h1, ite_eq_left h2]
  · have hset : eulerBuckets dims5 V c = ∅ := by
      ext R; simp [hmem, h1, h2]
    rw [hset, Finset.card_empty, ite_eq_right h1, ite_eq_right h2]

private lemma eulerBuckets_card_triple {V R₁ R₂ R₃ : Finset (VoxelIndex dims5)}
    {c₁ c₂ c₃ : ℤ} (c : ℤ) (hcr : connectedRegions dims5 V = {R₁, R₂, R₃})
    (h12 : R₁ ≠ R₂) (h13 : R₁ ≠ R₃) (h23 : R₂ ≠ R₃)
    (he₁ : voxelEulerChar dims5 R₁ = c₁) (he₂ : voxelEulerChar dims5 R₂ = c₂)
    (he₃ : voxelEulerChar dims5 R₃ = c₃) :
    (eulerBuckets dims5 V c).card =
      (if c₁ = c then 1 else 0) + (if c₂ = c then 1 else 0) + (if c₃ = c then 1 else 0) := by
  classical
  have h1 : (eulerBuckets dims5 V c).card =
      (({R₁, R₂, R₃} : Finset _).filter fun R ↦ voxelEulerChar dims5 R = c).card := by
    congr 1; ext R; simp [hcr]
  rw [h1, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton,
    he₁, he₂, he₃]
  by_cases h₁ : c₁ = c <;> by_cases h₂ : c₂ = c <;> by_cases h₃ : c₃ = c <;>
    simp [h₁, h₂, h₃, h12, h13, h23]

/-- 8-voxel ring around `(1, 1)` on the `5 × 5` grid (`χ = 0`). -/
def r2RingPts : List (Fin 5 × Fin 5) :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2)]

/-- Solid `3 × 3` square obtained by filling `(1, 1)` in `r2RingPts` (`χ = 1`). -/
def r2FilledPts : List (Fin 5 × Fin 5) :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

/-- Single isolated foreground voxel `(4, 4)` (`χ = 1`). -/
def r1DotPts : List (Fin 5 × Fin 5) := [(4, 4)]

/-- Two-voxel foreground bar `{(4, 3), (4, 4)}` (`χ = 1`). -/
def r1BarPts : List (Fin 5 × Fin 5) := [(4, 3), (4, 4)]

/-- Single-voxel hole `(1, 1)` inside `r2RingPts` (`χ = 1`). -/
def holePts : List (Fin 5 × Fin 5) := [(1, 1)]

/-- Isolated foreground corner voxel `(4, 0)` (`χ = 1`). -/
def r1CornerPts : List (Fin 5 × Fin 5) := [(4, 0)]

/-- Outer-ring spillover voxel `(4, 4)` (`χ = 1`). -/
def r3SpillPts : List (Fin 5 × Fin 5) := [(4, 4)]

/-- Ring `r2RingPts` with an inner-window geometry shift `(1, 3)` (`χ = 0`). -/
def r2ShiftedPts : List (Fin 5 × Fin 5) := r2RingPts ++ [(1, 3)]

/-- Reference `5 × 5` voxel image pairing the 8-voxel ring `r2RingPts` (around hole `(1, 1)`)
with the isolated voxel `r1DotPts = [(4, 4)]`. -/
def benchV1 : Finset (VoxelIndex dims5) := liftPts (r2RingPts ++ r1DotPts)

/-- Geometrically perturbed `5 × 5` voxel image replacing `r1DotPts` in `benchV1` by the
two-voxel bar `r1BarPts = [(4, 3), (4, 4)]` while preserving topological equivalence. -/
def benchS1 : Finset (VoxelIndex dims5) := liftPts (r2RingPts ++ r1BarPts)

/-- Hole-filled `5 × 5` voxel image replacing the ring `r2RingPts` in `benchV1` by the solid
`3 × 3` block `r2FilledPts`. -/
def benchS2 : Finset (VoxelIndex dims5) := liftPts (r2FilledPts ++ r1DotPts)

/-- Reference `5 × 5` voxel image pairing the 8-voxel ring `r2RingPts` with the isolated corner
voxel `r1CornerPts = [(4, 0)]`. -/
def benchV3 : Finset (VoxelIndex dims5) := liftPts (r2RingPts ++ r1CornerPts)

/-- Perturbed `5 × 5` voxel image combining an inner-window geometry shift `(1, 3)` on
`r2RingPts` (`r2ShiftedPts`) with an outer-ring spillover voxel `r3SpillPts = [(4, 4)]`. -/
def benchS3 : Finset (VoxelIndex dims5) := liftPts (r2ShiftedPts ++ r1CornerPts ++ r3SpillPts)

private lemma liftPts_ne_of_disj {a b : List (Fin 5 × Fin 5)}
    (ha : a ≠ []) (hdisj : (a.all fun p ↦ !(p ∈ b)) = true) :
    liftPts a ≠ liftPts b := by
  intro heq
  cases a with
  | nil => exact (ha rfl).elim
  | cons p _ =>
    have h1 : mkV2 p ∈ liftPts b :=
      heq ▸ List.mem_toFinset.mpr (List.mem_map_of_mem List.mem_cons_self)
    rw [liftPts, List.mem_toFinset, List.mem_map] at h1
    obtain ⟨q, hq, hqp⟩ := h1
    have hqp' := mkV2_injective hqp
    subst hqp'
    have hno := List.all_eq_true.mp hdisj q List.mem_cons_self
    simp [hq] at hno

private lemma benchV1_cr :
    connectedRegions dims5 benchV1 = {liftPts r2RingPts, liftPts r1DotPts} := by
  have h := connectedRegions_liftPts_eq (r2RingPts ++ r1DotPts) [r2RingPts, r1DotPts]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa [benchV1, List.toFinset_cons] using h

private lemma benchS1_cr :
    connectedRegions dims5 benchS1 = {liftPts r2RingPts, liftPts r1BarPts} := by
  have h := connectedRegions_liftPts_eq (r2RingPts ++ r1BarPts) [r2RingPts, r1BarPts]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa [benchS1, List.toFinset_cons] using h

private lemma benchS2_cr :
    connectedRegions dims5 benchS2 = {liftPts r2FilledPts, liftPts r1DotPts} := by
  have h := connectedRegions_liftPts_eq (r2FilledPts ++ r1DotPts) [r2FilledPts, r1DotPts]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa [benchS2, List.toFinset_cons] using h

private lemma benchV1_compl_cr :
    connectedRegions dims5 benchV1ᶜ =
      {liftPts holePts, liftPts (allPts5.filter (· ∉ r2RingPts ++ r1DotPts ++ holePts))} := by
  rw [benchV1, liftPts_compl_eq]
  have h := connectedRegions_liftPts_eq (allPts5.filter (· ∉ r2RingPts ++ r1DotPts))
    [holePts, allPts5.filter (· ∉ r2RingPts ++ r1DotPts ++ holePts)]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa [List.toFinset_cons] using h

private lemma benchS1_compl_cr :
    connectedRegions dims5 benchS1ᶜ =
      {liftPts holePts, liftPts (allPts5.filter (· ∉ r2RingPts ++ r1BarPts ++ holePts))} := by
  rw [benchS1, liftPts_compl_eq]
  have h := connectedRegions_liftPts_eq (allPts5.filter (· ∉ r2RingPts ++ r1BarPts))
    [holePts, allPts5.filter (· ∉ r2RingPts ++ r1BarPts ++ holePts)]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa [List.toFinset_cons] using h

private lemma euler_r2Ring : voxelEulerChar dims5 (liftPts r2RingPts) = 0 := by
  rw [eulerChar_liftPts_eq]; rfl

private lemma euler_r2Filled : voxelEulerChar dims5 (liftPts r2FilledPts) = 1 := by
  rw [eulerChar_liftPts_eq]; rfl

private lemma euler_r1Dot : voxelEulerChar dims5 (liftPts r1DotPts) = 1 := by
  rw [eulerChar_liftPts_eq]; rfl

private lemma euler_r1Bar : voxelEulerChar dims5 (liftPts r1BarPts) = 1 := by
  rw [eulerChar_liftPts_eq]; rfl

private lemma euler_hole : voxelEulerChar dims5 (liftPts holePts) = 1 := by
  rw [eulerChar_liftPts_eq]; rfl

private lemma euler_r1Corner : voxelEulerChar dims5 (liftPts r1CornerPts) = 1 := by
  rw [eulerChar_liftPts_eq]; rfl

private lemma euler_r3Spill : voxelEulerChar dims5 (liftPts r3SpillPts) = 1 := by
  rw [eulerChar_liftPts_eq]; rfl

private lemma euler_r2Shifted : voxelEulerChar dims5 (liftPts r2ShiftedPts) = 0 := by
  rw [eulerChar_liftPts_eq]; rfl

private lemma euler_outerV1 :
    voxelEulerChar dims5 (liftPts (allPts5.filter (· ∉ r2RingPts ++ r1DotPts ++ holePts))) = 1 := by
  rw [eulerChar_liftPts_eq]; rfl

private lemma euler_outerS1 :
    voxelEulerChar dims5 (liftPts (allPts5.filter (· ∉ r2RingPts ++ r1BarPts ++ holePts))) = 1 := by
  rw [eulerChar_liftPts_eq]; rfl

private lemma euler_outerV3 :
    voxelEulerChar dims5
      (liftPts (allPts5.filter (· ∉ r2RingPts ++ r1CornerPts ++ holePts))) = 1 := by
  rw [eulerChar_liftPts_eq]; rfl

private lemma euler_outerF3 :
    voxelEulerChar dims5
      (liftPts (allPts5.filter (· ∉ r2ShiftedPts ++ r1CornerPts ++ holePts))) = 1 := by
  rw [eulerChar_liftPts_eq]; rfl

/-- **Topological invariance under geometric perturbation**: `benchV1 ≠ benchS1`, yet
`windowCompare dims5 benchV1 benchS1 = true`. -/
theorem windowCompare_benchV1_benchS1 :
    benchV1 ≠ benchS1 ∧ windowCompare dims5 benchV1 benchS1 = true := by
  refine ⟨?_, ?_⟩
  · intro heq
    have h43 : mkV2 (4, 3) ∈ benchS1 :=
      List.mem_toFinset.mpr (List.mem_map_of_mem (by decide : (4, 3) ∈ r2RingPts ++ r1BarPts))
    rw [← heq] at h43
    simp only [benchV1, liftPts, List.mem_toFinset, List.mem_map] at h43
    obtain ⟨q, hq, hqe⟩ := h43
    have hq_eq : q = (4, 3) := mkV2_injective hqe
    subst hq_eq
    revert hq; decide
  · rw [windowCompare_eq_true_iff]
    have hV1 : ∀ c, (eulerBuckets dims5 benchV1 c).card =
        (if (0 : ℤ) = c then 1 else 0) + (if (1 : ℤ) = c then 1 else 0) :=
      fun c ↦ eulerBuckets_card_pair c benchV1_cr
        (liftPts_ne_of_disj (by decide) (by decide)) euler_r2Ring euler_r1Dot
    have hS1 : ∀ c, (eulerBuckets dims5 benchS1 c).card =
        (if (0 : ℤ) = c then 1 else 0) + (if (1 : ℤ) = c then 1 else 0) :=
      fun c ↦ eulerBuckets_card_pair c benchS1_cr
        (liftPts_ne_of_disj (by decide) (by decide)) euler_r2Ring euler_r1Bar
    have hV1c : ∀ c, (eulerBuckets dims5 benchV1ᶜ c).card =
        (if (1 : ℤ) = c then 1 else 0) + (if (1 : ℤ) = c then 1 else 0) :=
      fun c ↦ eulerBuckets_card_pair c benchV1_compl_cr
        (liftPts_ne_of_disj (by decide) (by decide)) euler_hole euler_outerV1
    have hS1c : ∀ c, (eulerBuckets dims5 benchS1ᶜ c).card =
        (if (1 : ℤ) = c then 1 else 0) + (if (1 : ℤ) = c then 1 else 0) :=
      fun c ↦ eulerBuckets_card_pair c benchS1_compl_cr
        (liftPts_ne_of_disj (by decide) (by decide)) euler_hole euler_outerS1
    exact ⟨fun c ↦ by rw [hV1 c, hS1 c], fun c ↦ by rw [hV1c c, hS1c c]⟩

/-- **Topological mismatch under hole filling**: replacing the hollow ring `r2RingPts` by the
solid square `r2FilledPts` yields `windowCompare dims5 benchV1 benchS2 = false`. -/
theorem windowCompare_benchV1_benchS2 :
    windowCompare dims5 benchV1 benchS2 = false := by
  by_contra hne
  have ht : windowCompare dims5 benchV1 benchS2 = true := Bool.eq_true_of_not_eq_false hne
  rw [windowCompare_eq_true_iff] at ht
  have h1 := ht.1 0
  rw [eulerBuckets_card_pair 0 benchV1_cr (liftPts_ne_of_disj (by decide) (by decide))
      euler_r2Ring euler_r1Dot,
    eulerBuckets_card_pair 0 benchS2_cr (liftPts_ne_of_disj (by decide) (by decide))
      euler_r2Filled euler_r1Dot] at h1
  simp at h1

private lemma benchV3_cr :
    connectedRegions dims5 benchV3 = {liftPts r2RingPts, liftPts r1CornerPts} := by
  have h := connectedRegions_liftPts_eq (r2RingPts ++ r1CornerPts) [r2RingPts, r1CornerPts]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa [benchV3, List.toFinset_cons] using h

private lemma benchS3_cr :
    connectedRegions dims5 benchS3 =
      {liftPts r2ShiftedPts, liftPts r1CornerPts, liftPts r3SpillPts} := by
  have h := connectedRegions_liftPts_eq (r2ShiftedPts ++ r1CornerPts ++ r3SpillPts)
    [r2ShiftedPts, r1CornerPts, r3SpillPts]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa [benchS3, List.toFinset_cons] using h

/-- **Unfiltered boundary-spillover mismatch**: the outer-ring spillover voxel `(4, 4)` in
`benchS3` adds a spurious `χ = 1` component, yielding
`windowCompare dims5 benchV3 benchS3 = false`. -/
theorem windowCompare_benchV3_benchS3 :
    windowCompare dims5 benchV3 benchS3 = false := by
  by_contra hne
  have ht : windowCompare dims5 benchV3 benchS3 = true := Bool.eq_true_of_not_eq_false hne
  rw [windowCompare_eq_true_iff] at ht
  have h1 := ht.1 1
  rw [eulerBuckets_card_pair 1 benchV3_cr (liftPts_ne_of_disj (by decide) (by decide))
      euler_r2Ring euler_r1Corner,
    eulerBuckets_card_triple 1 benchS3_cr
      (liftPts_ne_of_disj (by decide) (by decide))
      (liftPts_ne_of_disj (by decide) (by decide))
      (liftPts_ne_of_disj (by decide) (by decide))
      euler_r2Shifted euler_r1Corner euler_r3Spill] at h1
  simp at h1

private def inInner5 (r : ℕ) (p : Fin 5 × Fin 5) : Bool :=
  r != 0 && (Int.natAbs ((p.1 : ℤ) - 2) ≤ r - 1) && (Int.natAbs ((p.2 : ℤ) - 2) ≤ r - 1)

private lemma disjoint_liftPts_innerWindow_iff (pts : List (Fin 5 × Fin 5)) (r : ℕ) :
    Disjoint (liftPts pts) (innerWindow dims5 r center5) ↔
      pts.all (fun p ↦ !inInner5 r p) = true := by
  rw [Finset.disjoint_left, List.all_eq_true]
  constructor
  · intro hdisj p hp
    have hnot : mkV2 p ∉ innerWindow dims5 r center5 :=
      fun hm ↦ hdisj (List.mem_toFinset.mpr (List.mem_map_of_mem hp)) hm
    cases r with
    | zero => simp [inInner5]
    | succ s =>
      rw [innerWindow_succ, mem_movingWindow_iff, Fin.forall_fin_two] at hnot
      simp [inInner5, mkV2, center5] at hnot ⊢
      omega
  · intro hall v hv hwin
    simp only [liftPts, List.mem_toFinset, List.mem_map] at hv
    obtain ⟨p, hp, rfl⟩ := hv
    have hp_out := hall p hp
    cases r with
    | zero => simp at hwin
    | succ s =>
      rw [innerWindow_succ, mem_movingWindow_iff, Fin.forall_fin_two] at hwin
      simp [inInner5, mkV2, center5] at hp_out hwin
      omega

private lemma mem_allPts5 (p : Fin 5 × Fin 5) : p ∈ allPts5 := by
  simp only [allPts5, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨p.1, p.2, rfl⟩

private lemma symmDiff_mem_of_all (A B C : List (Fin 5 × Fin 5))
    (h : (allPts5.all fun p ↦
      (decide (p ∈ A) != decide (p ∈ B)) == decide (p ∈ C)) = true) :
    symmDiff (liftPts A) (liftPts B) = liftPts C := by
  ext v
  obtain ⟨p, rfl⟩ := mkV2_surjective v
  have hp := List.all_eq_true.mp h p (mem_allPts5 p)
  simp only [Finset.mem_symmDiff, liftPts, List.mem_toFinset, List.mem_map,
    mkV2_injective.eq_iff, exists_eq_right]
  cases ha : decide (p ∈ A) <;> cases hb : decide (p ∈ B) <;> cases hc : decide (p ∈ C) <;>
    simp_all

private lemma filterMask_mem_of_all (M V S T : List (Fin 5 × Fin 5))
    (h : (allPts5.all fun p ↦
      ((decide (p ∈ M) && decide (p ∈ V)) ||
       (!decide (p ∈ M) && decide (p ∈ S))) == decide (p ∈ T)) = true) :
    ((liftPts M ∩ liftPts V) ∪ ((liftPts M)ᶜ ∩ liftPts S)) = liftPts T := by
  ext v
  obtain ⟨p, rfl⟩ := mkV2_surjective v
  have hp := List.all_eq_true.mp h p (mem_allPts5 p)
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl, liftPts,
    List.mem_toFinset, List.mem_map, mkV2_injective.eq_iff, exists_eq_right]
  cases hm : decide (p ∈ M) <;> cases hv : decide (p ∈ V) <;>
    cases hs : decide (p ∈ S) <;> cases ht : decide (p ∈ T) <;> simp_all

private lemma symmDiff_benchV3_benchS3 :
    symmDiff benchV3 benchS3 = liftPts [(1, 3), (4, 4)] :=
  symmDiff_mem_of_all _ _ _ (by decide)

private lemma symmDiff_benchV3_benchS3_cr :
    connectedRegions dims5 (symmDiff benchV3 benchS3) =
      {liftPts [(1, 3)], liftPts [(4, 4)]} := by
  rw [symmDiff_benchV3_benchS3]
  have h := connectedRegions_liftPts_eq [(1, 3), (4, 4)] [[(1, 3)], [(4, 4)]]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa [List.toFinset_cons] using h

private lemma boundaryMask_eq_of_cr {V S : Finset (VoxelIndex dims5)}
    {R₁ R₂ : Finset (VoxelIndex dims5)} (hcr : connectedRegions dims5 (symmDiff V S) = {R₁, R₂})
    (hne : R₁ ≠ R₂) (he₁ : voxelEulerChar dims5 R₁ = 1) (he₂ : voxelEulerChar dims5 R₂ = 1)
    {r : ℕ} :
    boundaryMask dims5 r center5 V S =
      (if Disjoint R₁ (innerWindow dims5 r center5) then R₁ else ∅) ∪
      (if Disjoint R₂ (innerWindow dims5 r center5) then R₂ else ∅) := by
  classical
  rw [boundaryMask_def]
  have hmem : eulerBuckets dims5 (symmDiff V S) 1 = {R₁, R₂} := by
    ext R
    simp only [mem_eulerBuckets_iff, hcr, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h.elim (fun h' ↦ h' ▸ he₁) (fun h' ↦ h' ▸ he₂)⟩⟩
  rw [hmem]
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
    id_eq, Finset.mem_union]
  constructor
  · rintro ⟨R, ⟨rfl | rfl, hdisj⟩, hx⟩
    · exact Or.inl (by simp [hdisj, hx])
    · exact Or.inr (by simp [hdisj, hx])
  · rintro (h | h)
    · split_ifs at h with hd
      · exact ⟨R₁, ⟨Or.inl rfl, hd⟩, h⟩
      · simp at h
    · split_ifs at h with hd
      · exact ⟨R₂, ⟨Or.inr rfl, hd⟩, h⟩
      · simp at h

private lemma euler_pt13 : voxelEulerChar dims5 (liftPts [(1, 3)]) = 1 := by
  rw [eulerChar_liftPts_eq]; rfl

private lemma euler_pt44 : voxelEulerChar dims5 (liftPts [(4, 4)]) = 1 := by
  rw [eulerChar_liftPts_eq]; rfl

/-- **Outer-ring spillover isolation at radius `r = 2`**: `boundaryMask` at `center5` isolates
solely the outer-ring spillover voxel `(4, 4)` and leaves the interior geometry shift `(1, 3)`
unmasked. -/
theorem boundaryMask_benchV3_benchS3_r2 :
    boundaryMask dims5 2 center5 benchV3 benchS3 = liftPts [(4, 4)] := by
  rw [boundaryMask_eq_of_cr symmDiff_benchV3_benchS3_cr
    (liftPts_ne_of_disj (by decide) (by decide)) euler_pt13 euler_pt44]
  have h1 : ¬ Disjoint (liftPts [(1, 3)]) (innerWindow dims5 2 center5) := by
    rw [disjoint_liftPts_innerWindow_iff]; decide
  have h2 : Disjoint (liftPts [(4, 4)]) (innerWindow dims5 2 center5) := by
    rw [disjoint_liftPts_innerWindow_iff]; decide
  rw [ite_eq_right h1, ite_eq_left h2, Finset.empty_union]

private def benchF3 : Finset (VoxelIndex dims5) := liftPts (r2ShiftedPts ++ r1CornerPts)

private lemma filterMask_benchV3_benchS3_r2_eq :
    filterMask dims5 2 center5 benchV3 benchS3 = benchF3 := by
  rw [filterMask_def, boundaryMask_benchV3_benchS3_r2]
  exact filterMask_mem_of_all _ _ _ _ (by decide)

private lemma benchF3_cr :
    connectedRegions dims5 benchF3 = {liftPts r2ShiftedPts, liftPts r1CornerPts} := by
  have h := connectedRegions_liftPts_eq (r2ShiftedPts ++ r1CornerPts) [r2ShiftedPts, r1CornerPts]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa [benchF3, List.toFinset_cons] using h

private lemma benchV3_compl_cr :
    connectedRegions dims5 benchV3ᶜ =
      {liftPts holePts, liftPts (allPts5.filter (· ∉ r2RingPts ++ r1CornerPts ++ holePts))} := by
  rw [benchV3, liftPts_compl_eq]
  have h := connectedRegions_liftPts_eq (allPts5.filter (· ∉ r2RingPts ++ r1CornerPts))
    [holePts, allPts5.filter (· ∉ r2RingPts ++ r1CornerPts ++ holePts)]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa [List.toFinset_cons] using h

private lemma benchF3_compl_cr :
    connectedRegions dims5 benchF3ᶜ =
      {liftPts holePts, liftPts (allPts5.filter (· ∉ r2ShiftedPts ++ r1CornerPts ++ holePts))} := by
  rw [benchF3, liftPts_compl_eq]
  have h := connectedRegions_liftPts_eq (allPts5.filter (· ∉ r2ShiftedPts ++ r1CornerPts))
    [holePts, allPts5.filter (· ∉ r2ShiftedPts ++ r1CornerPts ++ holePts)]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa [List.toFinset_cons] using h

/-- **Boundary-spillover filtering at radius `r = 2`**: applying `filterMask` to `benchS3`
around `center5` produces a strictly intermediate image (`≠ benchV3` and `≠ benchS3`) that
restores topological equivalence
`windowCompare dims5 benchV3 (filterMask dims5 2 center5 benchV3 benchS3) = true`. -/
theorem windowCompare_benchV3_filterMask_r2 :
    let F := filterMask dims5 2 center5 benchV3 benchS3
    F ≠ benchV3 ∧ F ≠ benchS3 ∧ windowCompare dims5 benchV3 F = true := by
  dsimp only
  rw [filterMask_benchV3_benchS3_r2_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have h13 : mkV2 (1, 3) ∈ benchF3 :=
      List.mem_toFinset.mpr (List.mem_map_of_mem (by decide : (1, 3) ∈ r2ShiftedPts ++ r1CornerPts))
    rw [heq] at h13
    simp only [benchV3, liftPts, List.mem_toFinset, List.mem_map, mkV2_injective.eq_iff,
      exists_eq_right] at h13
    revert h13; decide
  · intro heq
    have h44 : mkV2 (4, 4) ∈ benchS3 := List.mem_toFinset.mpr
      (List.mem_map_of_mem (by decide : (4, 4) ∈ r2ShiftedPts ++ r1CornerPts ++ r3SpillPts))
    rw [← heq] at h44
    simp only [benchF3, liftPts, List.mem_toFinset, List.mem_map, mkV2_injective.eq_iff,
      exists_eq_right] at h44
    revert h44; decide
  · rw [windowCompare_eq_true_iff]
    have hV3 : ∀ c, (eulerBuckets dims5 benchV3 c).card =
        (if (0 : ℤ) = c then 1 else 0) + (if (1 : ℤ) = c then 1 else 0) :=
      fun c ↦ eulerBuckets_card_pair c benchV3_cr
        (liftPts_ne_of_disj (by decide) (by decide)) euler_r2Ring euler_r1Corner
    have hF3 : ∀ c, (eulerBuckets dims5 benchF3 c).card =
        (if (0 : ℤ) = c then 1 else 0) + (if (1 : ℤ) = c then 1 else 0) :=
      fun c ↦ eulerBuckets_card_pair c benchF3_cr
        (liftPts_ne_of_disj (by decide) (by decide)) euler_r2Shifted euler_r1Corner
    have hV3c : ∀ c, (eulerBuckets dims5 benchV3ᶜ c).card =
        (if (1 : ℤ) = c then 1 else 0) + (if (1 : ℤ) = c then 1 else 0) :=
      fun c ↦ eulerBuckets_card_pair c benchV3_compl_cr
        (liftPts_ne_of_disj (by decide) (by decide)) euler_hole euler_outerV3
    have hF3c : ∀ c, (eulerBuckets dims5 benchF3ᶜ c).card =
        (if (1 : ℤ) = c then 1 else 0) + (if (1 : ℤ) = c then 1 else 0) :=
      fun c ↦ eulerBuckets_card_pair c benchF3_compl_cr
        (liftPts_ne_of_disj (by decide) (by decide)) euler_hole euler_outerF3
    exact ⟨fun c ↦ by rw [hV3 c, hF3 c], fun c ↦ by rw [hV3c c, hF3c c]⟩

/-- Window-radius sensitivity (`r = 1`): shrinking the inner window to `{(2, 2)}` causes
`boundaryMask` to mask both `(1, 3)` and `(4, 4)`, reverting `filterMask` to `benchV3`. -/
theorem windowCompare_benchV3_filterMask_r1 :
    boundaryMask dims5 1 center5 benchV3 benchS3 = liftPts [(1, 3), (4, 4)] ∧
      filterMask dims5 1 center5 benchV3 benchS3 = benchV3 ∧
      windowCompare dims5 benchV3 (filterMask dims5 1 center5 benchV3 benchS3) = true := by
  have hmask : boundaryMask dims5 1 center5 benchV3 benchS3 = liftPts [(1, 3), (4, 4)] := by
    rw [boundaryMask_eq_of_cr symmDiff_benchV3_benchS3_cr
      (liftPts_ne_of_disj (by decide) (by decide)) euler_pt13 euler_pt44]
    have h1 : Disjoint (liftPts [(1, 3)]) (innerWindow dims5 1 center5) := by
      rw [disjoint_liftPts_innerWindow_iff]; decide
    have h2 : Disjoint (liftPts [(4, 4)]) (innerWindow dims5 1 center5) := by
      rw [disjoint_liftPts_innerWindow_iff]; decide
    rw [ite_eq_left h1, ite_eq_left h2]
    ext v
    simp [liftPts]
  have hfilt : filterMask dims5 1 center5 benchV3 benchS3 = benchV3 := by
    rw [filterMask_def, hmask]
    exact filterMask_mem_of_all _ _ _ _ (by decide)
  exact ⟨hmask, hfilt, by rw [hfilt, windowCompare_self]⟩

/-- Window-radius sensitivity (`r = 3`): expanding the inner window to cover the entire `5 × 5`
grid empties `boundaryMask`, leaving `filterMask` equal to `benchS3` and `windowCompare = false`. -/
theorem windowCompare_benchV3_filterMask_r3 :
    boundaryMask dims5 3 center5 benchV3 benchS3 = ∅ ∧
      filterMask dims5 3 center5 benchV3 benchS3 = benchS3 ∧
      windowCompare dims5 benchV3 (filterMask dims5 3 center5 benchV3 benchS3) = false := by
  have hmask : boundaryMask dims5 3 center5 benchV3 benchS3 = ∅ := by
    rw [boundaryMask_eq_of_cr symmDiff_benchV3_benchS3_cr
      (liftPts_ne_of_disj (by decide) (by decide)) euler_pt13 euler_pt44]
    have h1 : ¬ Disjoint (liftPts [(1, 3)]) (innerWindow dims5 3 center5) := by
      rw [disjoint_liftPts_innerWindow_iff]; decide
    have h2 : ¬ Disjoint (liftPts [(4, 4)]) (innerWindow dims5 3 center5) := by
      rw [disjoint_liftPts_innerWindow_iff]; decide
    rw [ite_eq_right h1, ite_eq_right h2, Finset.empty_union]
  have hfilt : filterMask dims5 3 center5 benchV3 benchS3 = benchS3 := by
    rw [filterMask_def, hmask]
    simp
  exact ⟨hmask, hfilt, by rw [hfilt]; exact windowCompare_benchV3_benchS3⟩

end Benchmarks5x5

end Papers.arxiv_2106_12347.VoxelTopology
