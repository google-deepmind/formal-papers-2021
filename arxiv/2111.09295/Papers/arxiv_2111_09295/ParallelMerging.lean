module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas Lenseth, Boris Goldfarb, "Merging
   discrete Morse vector fields: a case of stubborn geometric parallelization", arXiv:2111.09295
   (v1), https://arxiv.org/abs/2111.09295, DOI: https://doi.org/10.3390/a14120360. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09295.CubicalDiscreteMorse
public import Papers.arxiv_2111_09295.ProcessLowerStars

import Mathlib.Tactic

/-!
# General Parallelization and Merging Theorems for Uniformly `k`-Local Gradient Fields

This module formalizes the general parallelization and merging results of Sections 2 and 3 of
Douglas Lenseth and Boris Goldfarb, *"Merging discrete Morse vector fields: a case of stubborn
geometric parallelization"*, `arXiv:2111.09295v2`, under standard Lean axioms.

## Main declarations

- **Uniform `k`-locality and neighborhood invariance**:
  `IsUniformlyLocal`, `isUniformlyLocal_processLowerStars`, `cubicalNbhd_add`,
  `cubicalNbhd_eq_of_le_nbhd`, `cubicalNbhd_inf_eq`, `cubicalNbhd_cube_le_of_mem_nbhd`.
- **Section 2 disjoint union merging**:
  `disjointUnion_merging` (`PropRef{BQA}`).
- **Section 3 parallelization theorems, antithetic position, and non-vacuity witness**:
  `parallel_merging_global_overlap` (`ThmRef{NEJCHCB}`, second formula),
  `parallel_merging_first_formula_repaired` (`ThmRef{NEJCHCB}`, repaired first formula),
  `parallel_merging_intersection_corollary` (`CorRef{MNIH}`),
  `twoSetParallelMerge`, `twoSetParallelMerge_eq`,
  `twoSetParallelMerge_snd_eq_criticalCells`,
  `exists_discreteMorseFunction_twoSetParallelMerge` (Algorithm 1),
  `IsAntithetic` (`DefRef{NAT}`), `parallel_merging_antithetic` (`CorRef{NEJCHCB}`), and
  `parallel_merging_nonvacuity_witness`.

## Source correspondence

- Definition `klocal` and Example `mki`: `IsUniformlyLocal`, `isUniformlyLocal_processLowerStars`.
- Proposition `BQA`: `disjointUnion_merging`.
- Theorem `NEJCHCB`, Corollary `MNIH`, and Algorithm 1:
  `parallel_merging_global_overlap`, `parallel_merging_first_formula_repaired`,
  `parallel_merging_intersection_corollary`, `twoSetParallelMerge`, `twoSetParallelMerge_eq`,
  `twoSetParallelMerge_snd_eq_criticalCells`, `exists_discreteMorseFunction_twoSetParallelMerge`.
- Definition `NAT` and Corollary `NEJCHCB`: `IsAntithetic`, `parallel_merging_antithetic`.

## Formalization Notes

- **`ThmRef{NEJCHCB}` (first formula, line 683 of `stubbornly.tex`)**:
  the unedited formula `(V(U[k]) ∪ V(W[k])) \ ((V(U[k]) ∪ V(W[k])) \ V(U[2k+1] ∩ W[2k+1]))`
  equals `(V(U[k]) ∪ V(W[k])) ∩ V(U[2k+1] ∩ W[2k+1])` and excludes valid boundary pairs
  outside `U[2k+1] ∩ W[2k+1]`. Repaired in `parallel_merging_first_formula_repaired`.
-/

@[expose] public section

namespace Papers.arxiv_2111_09295

section NeighborhoodInvariance
variable {ι : Type*}

/-- Every `n`-neighborhood `cubicalNbhd K L n` of a subcomplex `L ≤ K` is contained in `K`. -/
theorem cubicalNbhd_le_self {K L : CubicalComplex ι} (hLK : L ≤ K) :
    ∀ n : ℕ, cubicalNbhd K L n ≤ K
  | 0 => hLK
  | n + 1 => cubicalStar_le_left K (cubicalNbhd K L n)

/-- Every cell of `L` belongs to `cubicalNbhd K L n` whenever `L ≤ K`. -/
theorem le_cubicalNbhd_self {K L : CubicalComplex ι} (hLK : L ≤ K) :
    ∀ n : ℕ, L ≤ cubicalNbhd K L n
  | 0 => le_rfl
  | n + 1 =>
    (le_cubicalNbhd_self hLK n).trans (le_cubicalStar_self (cubicalNbhd_le_self hLK n))

/-- For every positive radius `1 ≤ k`, `cubicalNbhd K L k` is contained in `K`. -/
theorem cubicalNbhd_le_self_of_pos (K L : CubicalComplex ι) :
    ∀ {k : ℕ}, 1 ≤ k → cubicalNbhd K L k ≤ K
  | 0, hk => (Nat.not_succ_le_zero 0 hk).elim
  | k + 1, _ => cubicalStar_le_left K (cubicalNbhd K L k)

/-- Iterated cubical neighborhood composition law: `(L[m])[n] = L[m + n]`. -/
theorem cubicalNbhd_add (K L : CubicalComplex ι) (m n : ℕ) :
    cubicalNbhd K (cubicalNbhd K L m) n = cubicalNbhd K L (m + n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cubicalNbhd_succ, ih, ← Nat.add_assoc]; rfl

/-- Monotonicity of `cubicalNbhd K · n` in the seed subcomplex. -/
theorem cubicalNbhd_mono_right (K : CubicalComplex ι) {L₁ L₂ : CubicalComplex ι} (hL : L₁ ≤ L₂) :
    ∀ n : ℕ, cubicalNbhd K L₁ n ≤ cubicalNbhd K L₂ n
  | 0 => hL
  | n + 1 => cubicalStar_mono_right K (cubicalNbhd_mono_right K hL n)

/-- Monotonicity of `cubicalNbhd · L n` in the ambient cubical complex. -/
theorem cubicalNbhd_mono_left {K₁ K₂ : CubicalComplex ι} (hK : K₁ ≤ K₂) (L : CubicalComplex ι) :
    ∀ n : ℕ, cubicalNbhd K₁ L n ≤ cubicalNbhd K₂ L n
  | 0 => le_rfl
  | n + 1 =>
    (cubicalStar_mono_left hK (cubicalNbhd K₁ L n)).trans
      (cubicalStar_mono_right K₂ (cubicalNbhd_mono_left hK L n))

/-- Monotonicity of `cubicalNbhd K L ·` in the radius when `L ≤ K`. -/
theorem cubicalNbhd_mono_radius {K L : CubicalComplex ι} (hLK : L ≤ K) {m n : ℕ} (hmn : m ≤ n) :
    cubicalNbhd K L m ≤ cubicalNbhd K L n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [← cubicalNbhd_add]
  exact le_cubicalNbhd_self (cubicalNbhd_le_self hLK m) k

/-- Monotonicity of `cubicalNbhd K L ·` for all positive radii `1 ≤ m ≤ n`. -/
theorem cubicalNbhd_mono_radius_of_pos (K L : CubicalComplex ι) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    cubicalNbhd K L m ≤ cubicalNbhd K L n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    have hmr : m ≤ m + r := Nat.le_add_right m r
    rw [← Nat.add_assoc, cubicalNbhd_succ]
    exact (ih hmr).trans (le_cubicalStar_self (cubicalNbhd_le_self_of_pos K L (by omega)))

/-- If `K' ≤ K` and `cubicalNbhd K L n ≤ K'`, then for every radius `m ≤ n` the intrinsic
`m`-neighborhood of `L` in `K'` agrees with the ambient `m`-neighborhood of `L` in `K`. -/
theorem cubicalNbhd_eq_of_le_nbhd {K K' L : CubicalComplex ι} (hK' : K' ≤ K)
    {n : ℕ} (hn : cubicalNbhd K L n ≤ K') :
    ∀ {m : ℕ}, m ≤ n → cubicalNbhd K' L m = cubicalNbhd K L m
  | 0, _ => rfl
  | m + 1, hm => by
    have ih := cubicalNbhd_eq_of_le_nbhd hK' hn (Nat.le_of_succ_le hm)
    refine le_antisymm ?_ ?_
    · rw [cubicalNbhd_succ, ih]
      exact cubicalStar_mono_left hK' (cubicalNbhd K L m)
    · intro τ hτ
      rw [cubicalNbhd_succ, mem_cubicalStar_iff] at hτ ⊢
      obtain ⟨_, σ, hσK, ⟨v, hv, hvσ⟩, hτσ⟩ := hτ
      have hσ_succ : σ ∈ cubicalNbhd K L (m + 1) := by
        rw [cubicalNbhd_succ, mem_cubicalStar_iff]
        exact ⟨hσK, σ, hσK, ⟨v, hv, hvσ⟩, le_rfl⟩
      have hσK' : σ ∈ K' :=
        hn (cubicalNbhd_mono_radius_of_pos K L (Nat.succ_pos m) hm hσ_succ)
      rw [ih]
      exact ⟨K'.mem_of_le hσK' hτσ, σ, hσK', ⟨v, hv, hvσ⟩, hτσ⟩

/-- If `K₁ ≤ K`, `K₂ ≤ K`, and `cubicalNbhd K L n ≤ K₂`, then for every `m ≤ n` the intrinsic
`m`-neighborhood of `L` in `K₁ ⊓ K₂` equals the intrinsic `m`-neighborhood of `L` in `K₁`. -/
theorem cubicalNbhd_inf_eq {K K₁ K₂ L : CubicalComplex ι} (hK₁ : K₁ ≤ K) (hK₂ : K₂ ≤ K)
    {n : ℕ} (hn : cubicalNbhd K L n ≤ K₂) :
    ∀ {m : ℕ}, m ≤ n → cubicalNbhd (K₁ ⊓ K₂) L m = cubicalNbhd K₁ L m
  | 0, _ => rfl
  | m + 1, hm => by
    have ih := cubicalNbhd_inf_eq hK₁ hK₂ hn (Nat.le_of_succ_le hm)
    refine le_antisymm ?_ ?_
    · rw [cubicalNbhd_succ, ih]
      exact cubicalStar_mono_left inf_le_left (cubicalNbhd K₁ L m)
    · intro τ hτ
      rw [cubicalNbhd_succ, mem_cubicalStar_iff] at hτ ⊢
      obtain ⟨hτ₁, σ, hσ₁, ⟨v, hv, hvσ⟩, hτσ⟩ := hτ
      have hσ_amb : σ ∈ cubicalNbhd K L (m + 1) := by
        rw [cubicalNbhd_succ, mem_cubicalStar_iff]
        exact ⟨hK₁ hσ₁, σ, hK₁ hσ₁, ⟨v, cubicalNbhd_mono_left hK₁ L m hv, hvσ⟩, le_rfl⟩
      have hσ₂ : σ ∈ K₂ :=
        hn (cubicalNbhd_mono_radius_of_pos K L (Nat.succ_pos m) hm hσ_amb)
      rw [ih]
      exact ⟨⟨hτ₁, K₂.mem_of_le hσ₂ hτσ⟩, σ, ⟨hσ₁, hσ₂⟩, ⟨v, hv, hvσ⟩, hτσ⟩

/-- If `σ ∈ cubicalNbhd K A m` with `A ≤ K`, then for every `k : ℕ`, the `k`-neighborhood of
`cube σ` in `K` is contained in `cubicalNbhd K A (m + k)`. -/
theorem cubicalNbhd_cube_le_of_mem_nbhd {K A : CubicalComplex ι} (hA : A ≤ K)
    {σ : Subcube ι} {m : ℕ} (hσm : σ ∈ cubicalNbhd K A m) (k : ℕ) :
    cubicalNbhd K (CubicalComplex.cube σ (K.isFiniteDim_of_mem (cubicalNbhd_le_self hA m hσm)))
      k ≤ cubicalNbhd K A (m + k) := by
  induction k with
  | zero =>
    intro τ hτ
    rw [cubicalNbhd_zero, CubicalComplex.mem_cube_iff] at hτ
    exact (cubicalNbhd K A m).mem_of_le hσm hτ
  | succ k ih =>
    rw [cubicalNbhd_succ, ← Nat.add_assoc]
    exact cubicalStar_mono_right K ih

/-- Every discrete vector field algorithm `V : CubicalComplex ι → Set (CubicalCellPair ι)` on
subcomplexes `L ≤ K_amb` is **uniformly `k`-local** (`DefRef{klocal}`) with locality radius
`k ≥ 1` when every matched pair lies in `L`, `V L` is realized by a discrete Morse function on
each finite `L ≤ K_amb`, and membership of any pair `p` with `p.face ∈ L` depends solely on the
intrinsic `k`-neighborhood of `p.face` in `L`. -/
structure IsUniformlyLocal {ι : Type*} (K_amb : CubicalComplex ι)
    (V : CubicalComplex ι → Set (CubicalCellPair ι)) (k : ℕ) : Prop where
  /-- Locality radius satisfies `k ≥ 1`. -/
  k_pos : 1 ≤ k
  /-- Every matched pair belongs to the input cubical subcomplex `L ≤ K_amb`. -/
  coface_mem : ∀ ⦃L : CubicalComplex ι⦄, L ≤ K_amb → ∀ ⦃p : CubicalCellPair ι⦄,
    p ∈ V L → p.coface ∈ L
  /-- On every finite subcomplex `L ≤ K_amb`, `V L` is the gradient field of a discrete Morse
  function on `L`. -/
  isGradient : ∀ ⦃L : CubicalComplex ι⦄, L ≤ K_amb → L.cells.Finite →
    ∃ f : CubicalDiscreteMorseFunction L, f.vectorField.pairs = V L
  /-- Membership of `p` depends solely on `cubicalNbhd L (cube p.face) k` for subcomplexes
  `L ≤ K_amb` containing `p.face`. -/
  local_eq : ∀ ⦃L₁ L₂ : CubicalComplex ι⦄, L₁ ≤ K_amb → L₂ ≤ K_amb →
    ∀ ⦃p : CubicalCellPair ι⦄, p.face ∈ L₁ → p.face ∈ L₂ →
    cubicalNbhd L₁ (CubicalComplex.cube p.face p.isFiniteDim_face) k =
      cubicalNbhd L₂ (CubicalComplex.cube p.face p.isFiniteDim_face) k →
    (p ∈ V L₁ ↔ p ∈ V L₂)

/-- Every matched pair of a uniformly `k`-local algorithm has its face in the subcomplex `L`. -/
theorem IsUniformlyLocal.face_mem {K_amb : CubicalComplex ι}
    {V : CubicalComplex ι → Set (CubicalCellPair ι)} {k : ℕ}
    (hV : IsUniformlyLocal K_amb V k) {L : CubicalComplex ι} (hLK : L ≤ K_amb)
    {p : CubicalCellPair ι} (hp : p ∈ V L) : p.face ∈ L :=
  L.mem_of_le (hV.coface_mem hLK hp) p.face_le

/-- **Uniform `1`-Locality of `ProcessLowerStars` (`ExRefName{mki}`)**: for any cubical complex
`K` and vertex function `g : (ι → Bool) → ℝ` injective on `K.vertexSet`,
`processLowerStars · g` is uniformly `1`-local on subcomplexes of `K`. -/
theorem isUniformlyLocal_processLowerStars (K : CubicalComplex ι) (g : (ι → Bool) → ℝ)
    (hg : Set.InjOn g K.vertexSet) :
    IsUniformlyLocal K (fun L ↦ processLowerStars L g) 1 where
  k_pos := le_rfl
  coface_mem := fun _ _ _ hp ↦ by
    obtain ⟨x, hxL, hpx⟩ := mem_processLowerStars_iff.mp hp
    exact (mem_lowerStar_of_mem_lowerStarPairs hxL hpx).2.1
  isGradient := fun _ hLK hLfin ↦ by
    obtain ⟨f, hfV, _⟩ := exists_discreteMorseFunction_processLowerStars hLfin
      (hg.mono (CubicalComplex.vertexSet_mono hLK))
    exact ⟨f, hfV⟩
  local_eq := fun _ _ hL₁ hL₂ _ _ _ hstar ↦
    processLowerStars_uniformlyLocal_one
      (hg.mono (CubicalComplex.vertexSet_mono hL₁))
      (hg.mono (CubicalComplex.vertexSet_mono hL₂))
      hstar fun _ _ ↦ rfl

end NeighborhoodInvariance

section DisjointUnionAndParallelTheorems
variable {ι : Type*}

private theorem isUniformlyLocal_mem_nbhd_iff {V : CubicalComplex ι → Set (CubicalCellPair ι)}
    {k : ℕ} {K A : CubicalComplex ι} (hV : IsUniformlyLocal K V k) (hAK : A ≤ K)
    {p : CubicalCellPair ι} (hpA : p.face ∈ A) :
    p ∈ V K ↔ p ∈ V (cubicalNbhd K A k) := by
  have hle : cubicalNbhd K (CubicalComplex.cube p.face p.isFiniteDim_face) k ≤
      cubicalNbhd K A k := by
    simpa using cubicalNbhd_cube_le_of_mem_nbhd hAK (m := 0) hpA k
  have hN_le := cubicalNbhd_le_self hAK k
  have hpK : p.face ∈ K := hAK hpA
  have hpN : p.face ∈ cubicalNbhd K A k := le_cubicalNbhd_self hAK k hpA
  exact (hV.local_eq hN_le le_rfl hpN hpK
    (cubicalNbhd_eq_of_le_nbhd hN_le hle le_rfl)).symm

private theorem isUniformlyLocal_mem_two_k_add_one_iff
    {V : CubicalComplex ι → Set (CubicalCellPair ι)} {k : ℕ} {K A : CubicalComplex ι}
    (hV : IsUniformlyLocal K V k) (hAK : A ≤ K) {p : CubicalCellPair ι}
    (hpAk : p ∈ V (cubicalNbhd K A k)) :
    p ∈ V (cubicalNbhd K A (2 * k + 1)) ↔ p ∈ V K := by
  have hNk_le := cubicalNbhd_le_self hAK k
  have hN2_le := cubicalNbhd_le_self hAK (2 * k + 1)
  have hp_face : p.face ∈ cubicalNbhd K A k := hV.face_mem hNk_le hpAk
  have hp_face2 : p.face ∈ cubicalNbhd K A (2 * k + 1) :=
    cubicalNbhd_mono_radius hAK (by omega) hp_face
  have hpK : p.face ∈ K := hNk_le hp_face
  have hle : cubicalNbhd K (CubicalComplex.cube p.face p.isFiniteDim_face) k ≤
      cubicalNbhd K A (2 * k + 1) :=
    (cubicalNbhd_cube_le_of_mem_nbhd hAK hp_face k).trans
      (cubicalNbhd_mono_radius hAK (by omega))
  exact hV.local_eq hN2_le le_rfl hp_face2 hpK (cubicalNbhd_eq_of_le_nbhd hN2_le hle le_rfl)

/-- **Proposition (`PropRef{BQA}`)**: if a cubical complex `K` is a disjoint union of subcomplexes
`C i` (no cell of `C i` shares a vertex with any cell of `C j` for `i ≠ j`), then for any
uniformly `k`-local algorithm `V`, `V K = ⋃ i, V (C i)`. -/
theorem disjointUnion_merging {V : CubicalComplex ι → Set (CubicalCellPair ι)} {k : ℕ}
    {K : CubicalComplex ι} (hV : IsUniformlyLocal K V k) {J : Type*} (C : J → CubicalComplex ι)
    (hcov : K = ⨆ i, C i)
    (hdisj : ∀ ⦃i j : J⦄, i ≠ j → ∀ ⦃σ : Subcube ι⦄, σ ∈ C i →
      ∀ ⦃v : ι → Bool⦄, v ∈ (C j).vertexSet → v ∉ σ.verts) :
    V K = ⋃ i : J, V (C i) := by
  have hle : ∀ i : J, C i ≤ K := fun i ↦ hcov ▸ le_iSup C i
  have hmemK : ∀ ⦃σ : Subcube ι⦄, σ ∈ K ↔ ∃ i : J, σ ∈ C i := fun {σ} ↦ by
    rw [hcov]
    exact ⟨fun h ↦ by obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Set.mem_iUnion₂.mp h; exact ⟨i, hi⟩,
      fun ⟨i, hi⟩ ↦ Set.mem_iUnion₂.mpr ⟨C i, ⟨i, rfl⟩, hi⟩⟩
  have hnbhd : ∀ (i : J) (L : CubicalComplex ι) (hL : L ≤ C i) (n : ℕ),
      cubicalNbhd K L n ≤ C i := by
    intro i L hL n
    induction n with
    | zero => exact hL
    | succ n ih =>
      intro τ hτ
      rw [cubicalNbhd_succ, mem_cubicalStar_iff] at hτ
      obtain ⟨_, σ, hσK, ⟨v, hv, hvσ⟩, hτσ⟩ := hτ
      obtain ⟨j, hσj⟩ := hmemK.mp hσK
      have hv_ci : v ∈ (C i).vertexSet := (C i).mem_vertexSet_iff.mpr (ih hv)
      have hij : i = j := by
        by_contra hne
        exact hdisj (Ne.symm hne) hσj hv_ci hvσ
      subst hij
      exact (C i).mem_of_le hσj hτσ
  ext p
  rw [Set.mem_iUnion]
  constructor
  · intro hpK
    have hpfK : p.face ∈ K := hV.face_mem le_rfl hpK
    obtain ⟨i, hpi⟩ := hmemK.mp hpfK
    refine ⟨i, (hV.local_eq le_rfl (hle i) hpfK hpi ?_).mp hpK⟩
    exact (cubicalNbhd_eq_of_le_nbhd (hle i)
      (hnbhd i (CubicalComplex.cube p.face p.isFiniteDim_face)
        (CubicalComplex.cube_le_iff.mpr hpi) k) le_rfl).symm
  · rintro ⟨i, hpi⟩
    have hpf_i : p.face ∈ C i := hV.face_mem (hle i) hpi
    refine (hV.local_eq le_rfl (hle i) (hle i hpf_i) hpf_i ?_).mpr hpi
    exact (cubicalNbhd_eq_of_le_nbhd (hle i)
      (hnbhd i (CubicalComplex.cube p.face p.isFiniteDim_face)
        (CubicalComplex.cube_le_iff.mpr hpf_i) k) le_rfl).symm

/-- **Main Parallelization Theorem — Second Formula (`ThmRef{NEJCHCB}`)**: for any uniformly
`k`-local algorithm `V` (`k ≥ 1`) on a complex `K = U ⊔ W`,
`V K = ((V(U[k]) ∪ V(W[k])) \ (V(U[k]) \ V(U[2k+1]))) \ (V(W[k]) \ V(W[2k+1]))`. -/
theorem parallel_merging_global_overlap {V : CubicalComplex ι → Set (CubicalCellPair ι)} {k : ℕ}
    {K U W : CubicalComplex ι} (hV : IsUniformlyLocal K V k) (hK : K = U ⊔ W) :
    V K = ((V (cubicalNbhd K U k) ∪ V (cubicalNbhd K W k)) \
      (V (cubicalNbhd K U k) \ V (cubicalNbhd K U (2 * k + 1)))) \
      (V (cubicalNbhd K W k) \ V (cubicalNbhd K W (2 * k + 1))) := by
  have hUK : U ≤ K := hK ▸ le_sup_left
  have hWK : W ≤ K := hK ▸ le_sup_right
  ext p
  simp only [Set.mem_sdiff, Set.mem_union]
  constructor
  · intro hpK
    have hp_faceK : p.face ∈ K := hV.face_mem le_rfl hpK
    rw [hK] at hp_faceK
    have hunion : p ∈ V (cubicalNbhd K U k) ∨ p ∈ V (cubicalNbhd K W k) := by
      rcases hp_faceK with hpU | hpW
      · exact Or.inl ((isUniformlyLocal_mem_nbhd_iff hV hUK hpU).mp hpK)
      · exact Or.inr ((isUniformlyLocal_mem_nbhd_iff hV hWK hpW).mp hpK)
    refine ⟨⟨hunion, ?_⟩, ?_⟩
    · rintro ⟨hpUk, hpU2⟩
      exact hpU2 ((isUniformlyLocal_mem_two_k_add_one_iff hV hUK hpUk).mpr hpK)
    · rintro ⟨hpWk, hpW2⟩
      exact hpW2 ((isUniformlyLocal_mem_two_k_add_one_iff hV hWK hpWk).mpr hpK)
  · rintro ⟨⟨hpUk | hpWk, hnoU⟩, hnoW⟩
    · by_cases hpU2 : p ∈ V (cubicalNbhd K U (2 * k + 1))
      · exact (isUniformlyLocal_mem_two_k_add_one_iff hV hUK hpUk).mp hpU2
      · exact (hnoU ⟨hpUk, hpU2⟩).elim
    · by_cases hpW2 : p ∈ V (cubicalNbhd K W (2 * k + 1))
      · exact (isUniformlyLocal_mem_two_k_add_one_iff hV hWK hpWk).mp hpW2
      · exact (hnoW ⟨hpWk, hpW2⟩).elim

/-- **Overlap Intersection Parallelization Corollary (`CorRef{MNIH}`) and Repaired First Formula
of `ThmRef{NEJCHCB}`**: for any uniformly `k`-local algorithm `V` (`k ≥ 1`) on `K = U ⊔ W`,
`V K = (V(U[k]) ∪ V(W[k])) \ (V(U[k] ⊓ W[k]) \ V(U[2k+1] ⊓ W[2k+1]))`. -/
theorem parallel_merging_intersection_corollary
    {V : CubicalComplex ι → Set (CubicalCellPair ι)} {k : ℕ} {K U W : CubicalComplex ι}
    (hV : IsUniformlyLocal K V k) (hK : K = U ⊔ W) :
    V K = (V (cubicalNbhd K U k) ∪ V (cubicalNbhd K W k)) \
      (V (cubicalNbhd K U k ⊓ cubicalNbhd K W k) \
        V (cubicalNbhd K U (2 * k + 1) ⊓ cubicalNbhd K W (2 * k + 1))) := by
  have hUK : U ≤ K := hK ▸ le_sup_left
  have hWK : W ≤ K := hK ▸ le_sup_right
  have hUkK : cubicalNbhd K U k ≤ K := cubicalNbhd_le_self hUK k
  have hWkK : cubicalNbhd K W k ≤ K := cubicalNbhd_le_self hWK k
  have hU2K : cubicalNbhd K U (2 * k + 1) ≤ K := cubicalNbhd_le_self hUK (2 * k + 1)
  have hIK : cubicalNbhd K U k ⊓ cubicalNbhd K W k ≤ K := inf_le_left.trans hUkK
  have hI2K : cubicalNbhd K U (2 * k + 1) ⊓ cubicalNbhd K W (2 * k + 1) ≤ K :=
    inf_le_left.trans hU2K
  have hsub_union : ∀ p : CubicalCellPair ι,
      p ∈ V K → p ∈ V (cubicalNbhd K U k) ∪ V (cubicalNbhd K W k) := by
    intro p hpK
    have hp_faceK : p.face ∈ K := hV.face_mem le_rfl hpK
    rw [hK] at hp_faceK
    rcases hp_faceK with hpU | hpW
    · exact Or.inl ((isUniformlyLocal_mem_nbhd_iff hV hUK hpU).mp hpK)
    · exact Or.inr ((isUniformlyLocal_mem_nbhd_iff hV hWK hpW).mp hpK)
  have hmis_not_in_K : ∀ p : CubicalCellPair ι,
      p ∈ V (cubicalNbhd K U k ⊓ cubicalNbhd K W k) →
      p ∉ V (cubicalNbhd K U (2 * k + 1) ⊓ cubicalNbhd K W (2 * k + 1)) →
      p ∉ V K := by
    intro p hp_inter hnot2 hpK
    have hp_face := hV.face_mem hIK hp_inter
    have hp_face2 : p.face ∈ cubicalNbhd K U (2 * k + 1) ⊓ cubicalNbhd K W (2 * k + 1) :=
      ⟨cubicalNbhd_mono_radius hUK (by omega) hp_face.1,
        cubicalNbhd_mono_radius hWK (by omega) hp_face.2⟩
    have hleU : cubicalNbhd K (CubicalComplex.cube p.face p.isFiniteDim_face) k ≤
        cubicalNbhd K U (2 * k + 1) :=
      (cubicalNbhd_cube_le_of_mem_nbhd hUK hp_face.1 k).trans
        (cubicalNbhd_mono_radius hUK (by omega))
    have hleW : cubicalNbhd K (CubicalComplex.cube p.face p.isFiniteDim_face) k ≤
        cubicalNbhd K W (2 * k + 1) :=
      (cubicalNbhd_cube_le_of_mem_nbhd hWK hp_face.2 k).trans
        (cubicalNbhd_mono_radius hWK (by omega))
    have heq2 := cubicalNbhd_eq_of_le_nbhd hI2K (le_inf hleU hleW) le_rfl
    exact hnot2 ((hV.local_eq hI2K le_rfl hp_face2 (hIK hp_face) heq2).mpr hpK)
  have herr_in_mis : ∀ p : CubicalCellPair ι,
      p ∈ V (cubicalNbhd K U k) ∪ V (cubicalNbhd K W k) → p ∉ V K →
      p ∈ V (cubicalNbhd K U k ⊓ cubicalNbhd K W k) ∧
        p ∉ V (cubicalNbhd K U (2 * k + 1) ⊓ cubicalNbhd K W (2 * k + 1)) := by
    intro p hpU_or_W hnotK
    rcases hpU_or_W with hpUk | hpWk
    · have hp_notU : p.face ∉ U := fun h ↦
        hnotK ((isUniformlyLocal_mem_nbhd_iff hV hUK h).mpr hpUk)
      have hpfUk : p.face ∈ cubicalNbhd K U k := hV.face_mem hUkK hpUk
      have hpW : p.face ∈ W := by
        have hmem := hUkK hpfUk
        rw [hK] at hmem
        exact Or.resolve_left hmem hp_notU
      have hpfWk : p.face ∈ cubicalNbhd K W k := le_cubicalNbhd_self hWK k hpW
      have hpfI2 : p.face ∈ cubicalNbhd K U (2 * k + 1) ⊓ cubicalNbhd K W (2 * k + 1) :=
        ⟨cubicalNbhd_mono_radius hUK (by omega) hpfUk,
          cubicalNbhd_mono_radius hWK (by omega) hpfWk⟩
      have hleWk : cubicalNbhd K (CubicalComplex.cube p.face p.isFiniteDim_face) k ≤
          cubicalNbhd K W k := by
        simpa using cubicalNbhd_cube_le_of_mem_nbhd hWK (m := 0) hpW k
      have heq_inter : cubicalNbhd (cubicalNbhd K U k ⊓ cubicalNbhd K W k)
            (CubicalComplex.cube p.face p.isFiniteDim_face) k =
          cubicalNbhd (cubicalNbhd K U k) (CubicalComplex.cube p.face p.isFiniteDim_face) k :=
        cubicalNbhd_inf_eq hUkK hWkK hleWk le_rfl
      have hleU2 : cubicalNbhd K (CubicalComplex.cube p.face p.isFiniteDim_face) k ≤
          cubicalNbhd K U (2 * k + 1) :=
        (cubicalNbhd_cube_le_of_mem_nbhd hUK hpfUk k).trans
          (cubicalNbhd_mono_radius hUK (by omega))
      have hleW2 : cubicalNbhd K (CubicalComplex.cube p.face p.isFiniteDim_face) k ≤
          cubicalNbhd K W (2 * k + 1) :=
        hleWk.trans (cubicalNbhd_mono_radius hWK (by omega))
      have heq2 := cubicalNbhd_eq_of_le_nbhd hI2K (le_inf hleU2 hleW2) le_rfl
      exact ⟨(hV.local_eq hIK hUkK ⟨hpfUk, hpfWk⟩ hpfUk heq_inter).mpr hpUk,
        fun h ↦ hnotK ((hV.local_eq hI2K le_rfl hpfI2 (hUkK hpfUk) heq2).mp h)⟩
    · have hp_notW : p.face ∉ W := fun h ↦
        hnotK ((isUniformlyLocal_mem_nbhd_iff hV hWK h).mpr hpWk)
      have hpfWk : p.face ∈ cubicalNbhd K W k := hV.face_mem hWkK hpWk
      have hpU : p.face ∈ U := by
        have hmem := hWkK hpfWk
        rw [hK] at hmem
        exact Or.resolve_right hmem hp_notW
      have hpfUk : p.face ∈ cubicalNbhd K U k := le_cubicalNbhd_self hUK k hpU
      have hpfI2 : p.face ∈ cubicalNbhd K U (2 * k + 1) ⊓ cubicalNbhd K W (2 * k + 1) :=
        ⟨cubicalNbhd_mono_radius hUK (by omega) hpfUk,
          cubicalNbhd_mono_radius hWK (by omega) hpfWk⟩
      have hleUk : cubicalNbhd K (CubicalComplex.cube p.face p.isFiniteDim_face) k ≤
          cubicalNbhd K U k := by
        simpa using cubicalNbhd_cube_le_of_mem_nbhd hUK (m := 0) hpU k
      have heq_inter : cubicalNbhd (cubicalNbhd K U k ⊓ cubicalNbhd K W k)
            (CubicalComplex.cube p.face p.isFiniteDim_face) k =
          cubicalNbhd (cubicalNbhd K W k) (CubicalComplex.cube p.face p.isFiniteDim_face) k := by
        rw [inf_comm]
        exact cubicalNbhd_inf_eq hWkK hUkK hleUk le_rfl
      have hleU2 : cubicalNbhd K (CubicalComplex.cube p.face p.isFiniteDim_face) k ≤
          cubicalNbhd K U (2 * k + 1) :=
        hleUk.trans (cubicalNbhd_mono_radius hUK (by omega))
      have hleW2 : cubicalNbhd K (CubicalComplex.cube p.face p.isFiniteDim_face) k ≤
          cubicalNbhd K W (2 * k + 1) :=
        (cubicalNbhd_cube_le_of_mem_nbhd hWK hpfWk k).trans
          (cubicalNbhd_mono_radius hWK (by omega))
      have heq2 := cubicalNbhd_eq_of_le_nbhd hI2K (le_inf hleU2 hleW2) le_rfl
      exact ⟨(hV.local_eq hIK hWkK ⟨hpfUk, hpfWk⟩ hpfWk heq_inter).mpr hpWk,
        fun h ↦ hnotK ((hV.local_eq hI2K le_rfl hpfI2 (hWkK hpfWk) heq2).mp h)⟩
  ext p
  simp only [Set.mem_sdiff, Set.mem_union]
  constructor
  · intro hpK
    exact ⟨hsub_union p hpK, fun ⟨h1, h2⟩ ↦ hmis_not_in_K p h1 h2 hpK⟩
  · rintro ⟨hun, hno⟩
    by_contra hnotK
    exact hno (herr_in_mis p hun hnotK)

/-- **Repaired First Formula of `ThmRef{NEJCHCB}`**: replacing the outer union in the subtrahend of
the first display of `ThmRef{NEJCHCB}` with the intersection `V(U[k] ⊓ W[k])` yields the exact
ambient discrete vector field `V K`. -/
theorem parallel_merging_first_formula_repaired
    {V : CubicalComplex ι → Set (CubicalCellPair ι)} {k : ℕ} {K U W : CubicalComplex ι}
    (hV : IsUniformlyLocal K V k) (hK : K = U ⊔ W) :
    V K = (V (cubicalNbhd K U k) ∪ V (cubicalNbhd K W k)) \
      (V (cubicalNbhd K U k ⊓ cubicalNbhd K W k) \
        V (cubicalNbhd K U (2 * k + 1) ⊓ cubicalNbhd K W (2 * k + 1))) :=
  parallel_merging_intersection_corollary hV hK

/-- **Algorithm 1 (`twoSetParallelMerge`, `stubbornly.tex`)**:
two-set parallelization algorithm computing `(V, C)` from `U`, `W`, `k`, and algorithm `V_alg`. -/
def twoSetParallelMerge (V : CubicalComplex ι → Set (CubicalCellPair ι))
    (k : ℕ) (K U W : CubicalComplex ι) :
    Set (CubicalCellPair ι) × Set (Subcube ι) :=
  let a1k := V (cubicalNbhd K U k)
  let a2k := V (cubicalNbhd K W k)
  let v12 := a1k ∪ a2k
  let u12k := cubicalNbhd K U k ⊓ cubicalNbhd K W k
  let u12_2k1 := cubicalNbhd K U (2 * k + 1) ⊓ cubicalNbhd K W (2 * k + 1)
  let a12k := V u12k
  let a12_2k1 := V u12_2k1
  let d := a12k \ a12_2k1
  let vOut := v12 \ d
  let usedCells : Set (Subcube ι) :=
    {σ : Subcube ι | ∃ p ∈ vOut, σ = p.face ∨ σ = p.coface}
  let cOut := K.cells \ usedCells
  (vOut, cOut)

/-- **Correctness of Algorithm 1**: for any uniformly `k`-local algorithm `V` (`k ≥ 1`) and
covering `K = U ⊔ W`, `twoSetParallelMerge V k K U W` reproduces both `V K` and the critical
set `K.cells \ {σ | ∃ p ∈ V K, σ = p.face ∨ σ = p.coface}`. -/
theorem twoSetParallelMerge_eq {V : CubicalComplex ι → Set (CubicalCellPair ι)} {k : ℕ}
    {K U W : CubicalComplex ι} (hV : IsUniformlyLocal K V k) (hK : K = U ⊔ W) :
    (twoSetParallelMerge V k K U W).1 = V K ∧
    (twoSetParallelMerge V k K U W).2 =
      K.cells \ {σ : Subcube ι | ∃ p ∈ V K, σ = p.face ∨ σ = p.coface} := by
  have hv : (twoSetParallelMerge V k K U W).1 = V K :=
    (parallel_merging_intersection_corollary hV hK).symm
  refine ⟨hv, ?_⟩
  change K.cells \ {σ : Subcube ι |
      ∃ p ∈ (twoSetParallelMerge V k K U W).1, σ = p.face ∨ σ = p.coface} = _
  rw [hv]

/-- **Critical-cell identification for Algorithm 1**: for any discrete Morse function `f` on `K`
realizing `V K`, the second component of `twoSetParallelMerge V k K U W` equals
`f.criticalCells`. -/
theorem twoSetParallelMerge_snd_eq_criticalCells
    {V : CubicalComplex ι → Set (CubicalCellPair ι)} {k : ℕ} {K U W : CubicalComplex ι}
    (hV : IsUniformlyLocal K V k) (hK : K = U ⊔ W)
    (f : CubicalDiscreteMorseFunction K) (hf : f.vectorField.pairs = V K) :
    (twoSetParallelMerge V k K U W).2 = f.criticalCells := by
  rw [(twoSetParallelMerge_eq hV hK).2]
  ext σ
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, CubicalDiscreteMorseFunction.mem_criticalCells_iff,
    ← CubicalDiscreteVectorField.mem_pairs_iff, hf, not_exists, not_and, not_or]

/-- On every finite covering `K = U ⊔ W`, Algorithm 1 returns both the vector field and critical
cells of a discrete Morse function on `K`. -/
theorem exists_discreteMorseFunction_twoSetParallelMerge
    {V : CubicalComplex ι → Set (CubicalCellPair ι)} {k : ℕ} {K U W : CubicalComplex ι}
    (hV : IsUniformlyLocal K V k) (hK : K = U ⊔ W) (hKfin : K.cells.Finite) :
    ∃ f : CubicalDiscreteMorseFunction K,
      f.vectorField.pairs = (twoSetParallelMerge V k K U W).1 ∧
      f.criticalCells = (twoSetParallelMerge V k K U W).2 := by
  obtain ⟨f, hf⟩ := hV.isGradient le_rfl hKfin
  exact ⟨f, hf.trans (twoSetParallelMerge_eq hV hK).1.symm,
    (twoSetParallelMerge_snd_eq_criticalCells hV hK f hf).symm⟩

/-- **Antithetic Position (`DefRef{NAT}`)**: two subcomplexes `U` and `W` of `K` are in
**antithetic position** if `(U ⊓ W)[n] = U[n] ⊓ W[n]` for all `n : ℕ`. -/
def IsAntithetic (K U W : CubicalComplex ι) : Prop :=
  ∀ n : ℕ, cubicalNbhd K (U ⊓ W) n = cubicalNbhd K U n ⊓ cubicalNbhd K W n

/-- **Antithetic Parallelization Corollary (`CorRef{NEJCHCB}`)**: when `U` and `W` are in
antithetic position in `K = U ⊔ W` and `V` is uniformly `k`-local (`k ≥ 1`),
`V K = (V(U[k]) ∪ V(W[k])) \ (V((U ⊓ W)[k]) \ V((U ⊓ W)[2k + 1]))`. -/
theorem parallel_merging_antithetic {V : CubicalComplex ι → Set (CubicalCellPair ι)} {k : ℕ}
    {K U W : CubicalComplex ι} (hV : IsUniformlyLocal K V k) (hK : K = U ⊔ W)
    (hant : IsAntithetic K U W) :
    V K = (V (cubicalNbhd K U k) ∪ V (cubicalNbhd K W k)) \
      (V (cubicalNbhd K (U ⊓ W) k) \ V (cubicalNbhd K (U ⊓ W) (2 * k + 1))) := by
  rw [hant k, hant (2 * k + 1)]
  exact parallel_merging_intersection_corollary hV hK

end DisjointUnionAndParallelTheorems

section NonVacuityWitness

private def lEdge1 : Subcube (Fin 2) where
  coeff := ![none, some false]

private def lEdge2 : Subcube (Fin 2) where
  coeff := ![some true, none]

private def lVertex0 : Fin 2 → Bool := ![false, false]
private def lVertex1 : Fin 2 → Bool := ![true, false]
private def lVertex2 : Fin 2 → Bool := ![true, true]

private def lWeight : (Fin 2 → Bool) → ℝ := fun x ↦
  if x 0 then (if x 1 then 2 else 3) else 1

private lemma lEdge1_isFiniteDim : lEdge1.IsFiniteDim :=
  Subcube.isFiniteDim_iff.mpr (Set.toFinite _)

private lemma lEdge2_isFiniteDim : lEdge2.IsFiniteDim :=
  Subcube.isFiniteDim_iff.mpr (Set.toFinite _)

private lemma mem_verts_lEdge1 {x : Fin 2 → Bool} :
    x ∈ lEdge1.verts ↔ x = lVertex0 ∨ x = lVertex1 := by
  rw [Subcube.mem_verts_iff]
  constructor
  · intro hx
    have hx1 : x 1 = false := hx 1 false rfl
    cases hx0 : x 0 <;> [left; right] <;> ext i <;> fin_cases i <;> assumption
  · rintro (rfl | rfl) i b hb <;> fin_cases i <;> simp_all [lEdge1, lVertex0, lVertex1]

private lemma mem_verts_lEdge2 {x : Fin 2 → Bool} :
    x ∈ lEdge2.verts ↔ x = lVertex1 ∨ x = lVertex2 := by
  rw [Subcube.mem_verts_iff]
  constructor
  · intro hx
    have hx0 : x 0 = true := hx 0 true rfl
    cases hx1 : x 1 <;> [left; right] <;> ext i <;> fin_cases i <;> assumption
  · rintro (rfl | rfl) i b hb <;> fin_cases i <;> simp_all [lEdge2, lVertex1, lVertex2]

private lemma lEdge1_dim : lEdge1.dim = 1 := by
  have hfs : lEdge1.freeSet = {0} := by
    ext i; fin_cases i <;> simp [Subcube.mem_freeSet_iff, lEdge1]
  rw [Subcube.dim_def, hfs, Set.ncard_singleton]

private lemma lEdge2_dim : lEdge2.dim = 1 := by
  have hfs : lEdge2.freeSet = {1} := by
    ext i; fin_cases i <;> simp [Subcube.mem_freeSet_iff, lEdge2]
  rw [Subcube.dim_def, hfs, Set.ncard_singleton]

private lemma lVertex_ne :
    lVertex0 ≠ lVertex1 ∧ lVertex1 ≠ lVertex2 ∧ lVertex0 ≠ lVertex2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrFun h 0; simp [lVertex0, lVertex1] at this
  · have := congrFun h 1; simp [lVertex1, lVertex2] at this
  · have := congrFun h 0; simp [lVertex0, lVertex2] at this

private lemma cellSignature_pair {e : Subcube (Fin 2)} (hfin : e.IsFiniteDim)
    {u v : Fin 2 → Bool} (huv : u ≠ v) (hvu : lWeight v < lWeight u)
    (hverts : ∀ x, x ∈ e.verts ↔ x = u ∨ x = v) :
    cellSignature lWeight e = [lWeight u, lWeight v] := by
  classical
  let instV : Fintype e.verts := (verts_finite_of_isFiniteDim hfin).fintype
  rw [cellSignature_of_isFiniteDim lWeight hfin instV]
  have hv : @Set.toFinset _ e.verts instV = {u, v} := by
    ext z; rw [@Set.mem_toFinset _ _ instV, hverts]; simp
  set s : Finset ℝ := {lWeight u, lWeight v}
  have himg : (@Set.toFinset _ e.verts instV).image lWeight = s := by
    rw [hv]; ext r; simp only [s, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨by rintro ⟨z, rfl | rfl, rfl⟩ <;> simp, fun h ↦ ?_⟩
    rcases h with rfl | rfl
    · exact ⟨u, Or.inl rfl, rfl⟩
    · exact ⟨v, Or.inr rfl, rfl⟩
  rw [himg]
  have hpair := s.pairwise_sort (· ≥ ·)
  have hnodup : (s.sort (· ≥ ·)).Nodup := s.sort_nodup _
  have hmem : ∀ x, x ∈ s.sort (· ≥ ·) ↔ x = lWeight u ∨ x = lWeight v := fun x ↦ by
    simp only [s, Finset.mem_sort, Finset.mem_insert, Finset.mem_singleton]
  generalize hl : s.sort (· ≥ ·) = l at hpair hnodup hmem
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, w⟩⟩⟩
  · exact absurd ((hmem (lWeight u)).mpr (Or.inl rfl)) (by simp)
  · have hy := (hmem (lWeight v)).mpr (Or.inr rfl)
    have hx := (hmem (lWeight u)).mpr (Or.inl rfl)
    simp only [List.mem_singleton] at hy hx
    linarith
  · have hx := (hmem x).mp (by simp)
    have hy := (hmem y).mp (by simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hnodup.1.1
    · rfl
    · have hrel : lWeight v ≥ lWeight u := (List.pairwise_cons.mp hpair).1 (lWeight u) (by simp)
      linarith
    · exact absurd rfl hnodup.1.1
  · have hx := (hmem x).mp (by simp); have hy := (hmem y).mp (by simp)
    have hz := (hmem z).mp (by simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> tauto

/-- **Concrete non-vacuity witness for cubical `ParallelMerging`**: on a 2-edge L-complex `K` in
`{false, true}²` (`U` = horizontal edge, `W` = vertical edge, `K = U ⊔ W`), constructs a vertex
function `g` with `¬ Function.Injective g` yet `Set.InjOn g K.vertexSet`, proving that
`processLowerStars · g` is uniformly `1`-local on `K`, `U` and `W` are proper nontrivial antithetic
subcomplexes where naive merging fails, and `twoSetParallelMerge_eq`,
`exists_discreteMorseFunction_twoSetParallelMerge`, and `parallel_merging_antithetic` are jointly
satisfied. -/
theorem parallel_merging_nonvacuity_witness :
    ∃ (K U W : CubicalComplex (Fin 2)) (g : (Fin 2 → Bool) → ℝ),
      let V : CubicalComplex (Fin 2) → Set (CubicalCellPair (Fin 2)) :=
        fun L ↦ processLowerStars L g
      K = U ⊔ W ∧ K.cells.Finite ∧ U ≠ ⊥ ∧ W ≠ ⊥ ∧ U ≠ K ∧ W ≠ K ∧
        ¬ Function.Injective g ∧ Set.InjOn g K.vertexSet ∧
        IsUniformlyLocal K V 1 ∧ IsAntithetic K U W ∧
        V K ≠ V U ∪ V W ∧
        (twoSetParallelMerge V 1 K U W).1 = V K ∧
        (∃ f : CubicalDiscreteMorseFunction K,
          f.vectorField.pairs = (twoSetParallelMerge V 1 K U W).1 ∧
          f.criticalCells = (twoSetParallelMerge V 1 K U W).2) ∧
        V K = (V (cubicalNbhd K U 1) ∪ V (cubicalNbhd K W 1)) \
          (V (cubicalNbhd K (U ⊓ W) 1) \ V (cubicalNbhd K (U ⊓ W) 3)) := by
  classical
  let U : CubicalComplex (Fin 2) := CubicalComplex.cube lEdge1 lEdge1_isFiniteDim
  let W : CubicalComplex (Fin 2) := CubicalComplex.cube lEdge2 lEdge2_isFiniteDim
  let K : CubicalComplex (Fin 2) := U ⊔ W
  let V : CubicalComplex (Fin 2) → Set (CubicalCellPair (Fin 2)) :=
    fun L ↦ processLowerStars L lWeight
  have hKfin : K.cells.Finite := lEdge1_isFiniteDim.finite_Iic.union lEdge2_isFiniteDim.finite_Iic
  have he12 : lEdge1 ≠ lEdge2 := fun h ↦ by
    have := congrArg (fun σ : Subcube (Fin 2) ↦ σ 0) h; simp [lEdge1, lEdge2] at this
  have he1_le_2 : ¬ lEdge1 ≤ lEdge2 := fun h ↦ by
    have hv := Subcube.le_iff_verts_subset.mp h (mem_verts_lEdge1.mpr (Or.inl rfl))
    rcases mem_verts_lEdge2.mp hv with h0 | h0
    · exact lVertex_ne.1 h0
    · exact lVertex_ne.2.2 h0
  have he2_le_1 : ¬ lEdge2 ≤ lEdge1 := fun h ↦ by
    have hv := Subcube.le_iff_verts_subset.mp h (mem_verts_lEdge2.mpr (Or.inr rfl))
    rcases mem_verts_lEdge1.mp hv with h0 | h0
    · exact lVertex_ne.2.2.symm h0
    · exact lVertex_ne.2.1.symm h0
  have hUne : U ≠ ⊥ := fun h ↦ by
    have hmem : lEdge1 ∈ U := CubicalComplex.mem_cube_iff.mpr le_rfl
    rw [h] at hmem; exact hmem
  have hWne : W ≠ ⊥ := fun h ↦ by
    have hmem : lEdge2 ∈ W := CubicalComplex.mem_cube_iff.mpr le_rfl
    rw [h] at hmem; exact hmem
  have hUKne : U ≠ K := fun h ↦ by
    have hmem : lEdge2 ∈ K := Or.inr (CubicalComplex.mem_cube_iff.mpr le_rfl)
    rw [← h] at hmem; exact he2_le_1 (CubicalComplex.mem_cube_iff.mp hmem)
  have hWKne : W ≠ K := fun h ↦ by
    have hmem : lEdge1 ∈ K := Or.inl (CubicalComplex.mem_cube_iff.mpr le_rfl)
    rw [← h] at hmem; exact he1_le_2 (CubicalComplex.mem_cube_iff.mp hmem)
  have hnot_inj : ¬ Function.Injective lWeight := fun hinj ↦ by
    have heq : lWeight ![false, false] = lWeight ![false, true] := by simp [lWeight]
    exact absurd (congrFun (hinj heq) 1) (by decide)
  have hKverts : K.vertexSet = {lVertex0, lVertex1, lVertex2} := by
    ext x
    rw [CubicalComplex.mem_vertexSet_iff]
    constructor
    · rintro (hxU | hxW)
      · exact (mem_verts_lEdge1.mp
            (Subcube.vertex_le_iff.mp (CubicalComplex.mem_cube_iff.mp hxU))).elim
          (fun h ↦ Or.inl h) (fun h ↦ Or.inr (Or.inl h))
      · exact (mem_verts_lEdge2.mp
            (Subcube.vertex_le_iff.mp (CubicalComplex.mem_cube_iff.mp hxW))).elim
          (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr h))
    · rintro (rfl | rfl | rfl)
      · exact Or.inl (CubicalComplex.mem_cube_iff.mpr
          (Subcube.vertex_le_iff.mpr (mem_verts_lEdge1.mpr (Or.inl rfl))))
      · exact Or.inl (CubicalComplex.mem_cube_iff.mpr
          (Subcube.vertex_le_iff.mpr (mem_verts_lEdge1.mpr (Or.inr rfl))))
      · exact Or.inr (CubicalComplex.mem_cube_iff.mpr
          (Subcube.vertex_le_iff.mpr (mem_verts_lEdge2.mpr (Or.inr rfl))))
  have hval : lWeight lVertex0 = 1 ∧ lWeight lVertex1 = 3 ∧ lWeight lVertex2 = 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [lWeight, lVertex0, lVertex1, lVertex2]
  have hinjOn : Set.InjOn lWeight K.vertexSet := by
    intro x hx y hy hxy
    rw [hKverts] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | rfl | linarith [hval.1, hval.2.1, hval.2.2]
  have hV : IsUniformlyLocal K V 1 := isUniformlyLocal_processLowerStars K lWeight hinjOn
  have hnbhd_K : ∀ A : CubicalComplex (Fin 2), A ≤ K → lVertex1 ∈ A.vertexSet →
      cubicalNbhd K A 1 = K := fun A hAK hv1A ↦ by
    refine le_antisymm (cubicalNbhd_le_self hAK 1) ?_
    rintro τ (hτU | hτW)
    · rw [cubicalNbhd_one, mem_cubicalStar_iff]
      exact ⟨Or.inl hτU, lEdge1, Or.inl (CubicalComplex.mem_cube_iff.mpr le_rfl),
        ⟨lVertex1, hv1A, mem_verts_lEdge1.mpr (Or.inr rfl)⟩, CubicalComplex.mem_cube_iff.mp hτU⟩
    · rw [cubicalNbhd_one, mem_cubicalStar_iff]
      exact ⟨Or.inr hτW, lEdge2, Or.inr (CubicalComplex.mem_cube_iff.mpr le_rfl),
        ⟨lVertex1, hv1A, mem_verts_lEdge2.mpr (Or.inl rfl)⟩, CubicalComplex.mem_cube_iff.mp hτW⟩
  have hv1U : lVertex1 ∈ U.vertexSet :=
    CubicalComplex.mem_vertexSet_iff.mpr (CubicalComplex.mem_cube_iff.mpr
      (Subcube.vertex_le_iff.mpr (mem_verts_lEdge1.mpr (Or.inr rfl))))
  have hv1W : lVertex1 ∈ W.vertexSet :=
    CubicalComplex.mem_vertexSet_iff.mpr (CubicalComplex.mem_cube_iff.mpr
      (Subcube.vertex_le_iff.mpr (mem_verts_lEdge2.mpr (Or.inl rfl))))
  have hant : IsAntithetic K U W := by
    have hnbhd_succ : ∀ (A : CubicalComplex (Fin 2)), A ≤ K → lVertex1 ∈ A.vertexSet →
        ∀ n : ℕ, cubicalNbhd K A (n + 1) = K := by
      intro A hAK hv1 n
      induction n with
      | zero => exact hnbhd_K A hAK hv1
      | succ n ih =>
        rw [cubicalNbhd_succ, ih]
        exact hnbhd_K K le_rfl (CubicalComplex.vertexSet_mono le_sup_left hv1U)
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      rw [hnbhd_succ (U ⊓ W) (inf_le_left.trans le_sup_left)
          (by rw [CubicalComplex.vertexSet_inf]; exact ⟨hv1U, hv1W⟩) n,
        hnbhd_succ U le_sup_left hv1U n, hnbhd_succ W le_sup_right hv1W n, inf_idem]
  have hnaive_ne : V K ≠ V U ∪ V W := by
    let p2 : CubicalCellPair (Fin 2) :=
      ⟨Subcube.vertex lVertex1, lEdge2,
        Subcube.vertex_le_iff.mpr (mem_verts_lEdge2.mpr (Or.inl rfl)),
        by rw [lEdge2_dim, Subcube.dim_vertex]⟩
    have hsub_K : ∀ {σ : Subcube (Fin 2)}, σ ∈ K → σ.dim ≤ 1 := by
      intro σ hσ
      rcases hσ with hσ | hσ <;> have hle := CubicalComplex.mem_cube_iff.mp hσ
      · exact (lEdge1_isFiniteDim.dim_mono hle).trans lEdge1_dim.le
      · exact (lEdge2_isFiniteDim.dim_mono hle).trans lEdge2_dim.le
    have hlowW : lowerStar W lWeight lVertex1 = {Subcube.vertex lVertex1, lEdge2} := by
      ext σ; simp only [mem_lowerStar_iff, CubicalComplex.mem_cells_iff,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hσe2, hv1σ, _⟩
        have hσe2' : σ ≤ lEdge2 := CubicalComplex.mem_cube_iff.mp hσe2
        have hdim : σ.dim ≤ 1 := (lEdge2_isFiniteDim.dim_mono hσe2').trans lEdge2_dim.le
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdim with h0 | h1
        · obtain ⟨y, rfl⟩ := (lEdge2_isFiniteDim.mono hσe2').dim_eq_zero_iff.mp h0
          rw [Subcube.verts_vertex, Set.mem_singleton_iff] at hv1σ
          exact Or.inl (congrArg Subcube.vertex hv1σ.symm)
        · exact Or.inr (lEdge2_isFiniteDim.eq_of_le_of_dim_eq hσe2' (by rw [lEdge2_dim, h1]))
      · rintro (rfl | rfl)
        · refine ⟨CubicalComplex.mem_cube_iff.mpr
            (Subcube.vertex_le_iff.mpr (mem_verts_lEdge2.mpr (Or.inl rfl))), by simp,
            fun y hy ↦ ?_⟩
          rw [Subcube.verts_vertex, Set.mem_singleton_iff] at hy; rw [hy]
        · refine ⟨CubicalComplex.mem_cube_iff.mpr le_rfl,
            mem_verts_lEdge2.mpr (Or.inl rfl), fun y hy ↦ ?_⟩
          rcases mem_verts_lEdge2.mp hy with rfl | rfl <;> linarith [hval.2.1, hval.2.2]
    have hp2W : p2 ∈ V W := by
      refine mem_processLowerStars_iff.mpr ⟨lVertex1, hv1W, ?_⟩
      let L : Finset (Subcube (Fin 2)) := {Subcube.vertex lVertex1, lEdge2}
      rw [lowerStarPairs_eq_of_finset (L := L) (by simpa [L] using hlowW)]
      have hc1 : L.filter (fun σ ↦ σ.dim = 1) = {lEdge2} := by
        ext σ; simp only [L, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hs⟩ <;> [simp at hs; rfl]
        · rintro rfl; exact ⟨Or.inr rfl, lEdge2_dim⟩
      have h1 : (L.filter fun σ ↦ σ.dim = 1).Nonempty := ⟨lEdge2, hc1 ▸ Finset.mem_singleton_self _⟩
      have hmin : minCellByG lWeight (L.filter fun σ ↦ σ.dim = 1) h1 = lEdge2 :=
        Finset.mem_singleton.mp (hc1 ▸ minCellByG_mem (g := lWeight) h1)
      have hpair : Subcube.vertex lVertex1 ≤ minCellByG lWeight (L.filter fun σ ↦ σ.dim = 1) h1 ∧
          (minCellByG lWeight (L.filter fun σ ↦ σ.dim = 1) h1).dim =
            (Subcube.vertex lVertex1).dim + 1 := by
        rw [hmin]; exact ⟨p2.face_le, p2.dim_eq⟩
      rw [runLowerStarFinset_of_nonempty lWeight lVertex1 L (Finset.mem_insert_self _ _) h1 hpair]
      dsimp only
      set used₀ : Finset (Subcube (Fin 2)) :=
        insert (Subcube.vertex lVertex1) {minCellByG lWeight (L.filter fun σ ↦ σ.dim = 1) h1}
      have hpq1 : readyCofacesIn L used₀
          (minCellByG lWeight (L.filter fun σ ↦ σ.dim = 1) h1) = ∅ := by
        ext z; simp only [mem_readyCofacesIn, L, used₀, hmin, Finset.mem_insert,
          Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) _ hdim _ <;> [simp at hdim; (rw [lEdge2_dim] at hdim; omega)]
      have hpq0 : (L.filter fun σ ↦ σ.dim = 1).erase
          (minCellByG lWeight (L.filter fun σ ↦ σ.dim = 1) h1) = ∅ := by
        rw [hmin, hc1, Finset.erase_singleton]
      rw [hpq1, hpq0, runLowerStarLoop_eq_done lWeight L used₀ ∅ ∅ _ ∅
        ⟨Finset.empty_subset _, Finset.empty_subset _⟩ Finset.not_nonempty_empty
        Finset.not_nonempty_empty]
      simp only [Finset.coe_singleton, Set.mem_singleton_iff]
      ext1 <;> [rfl; exact hmin.symm]
    have hlowK : lowerStar K lWeight lVertex1 = {Subcube.vertex lVertex1, lEdge1, lEdge2} := by
      ext σ; simp only [mem_lowerStar_iff, CubicalComplex.mem_cells_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hσK, hv1σ, _⟩
        have hfin := K.isFiniteDim_of_mem hσK
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hsub_K hσK) with h0 | h1
        · obtain ⟨y, rfl⟩ := hfin.dim_eq_zero_iff.mp h0
          rw [Subcube.verts_vertex, Set.mem_singleton_iff] at hv1σ
          exact Or.inl (congrArg Subcube.vertex hv1σ.symm)
        · rcases hσK with hσU | hσW
          · exact Or.inr (Or.inl (lEdge1_isFiniteDim.eq_of_le_of_dim_eq
              (CubicalComplex.mem_cube_iff.mp hσU) (by rw [lEdge1_dim, h1])))
          · exact Or.inr (Or.inr (lEdge2_isFiniteDim.eq_of_le_of_dim_eq
              (CubicalComplex.mem_cube_iff.mp hσW) (by rw [lEdge2_dim, h1])))
      · rintro (rfl | rfl | rfl)
        · refine ⟨Or.inl (CubicalComplex.mem_cube_iff.mpr
            (Subcube.vertex_le_iff.mpr (mem_verts_lEdge1.mpr (Or.inr rfl)))), by simp,
            fun y hy ↦ ?_⟩
          rw [Subcube.verts_vertex, Set.mem_singleton_iff] at hy; rw [hy]
        · refine ⟨Or.inl (CubicalComplex.mem_cube_iff.mpr le_rfl),
            mem_verts_lEdge1.mpr (Or.inr rfl), fun y hy ↦ ?_⟩
          rcases mem_verts_lEdge1.mp hy with rfl | rfl <;> linarith [hval.1, hval.2.1]
        · refine ⟨Or.inr (CubicalComplex.mem_cube_iff.mpr le_rfl),
            mem_verts_lEdge2.mpr (Or.inl rfl), fun y hy ↦ ?_⟩
          rcases mem_verts_lEdge2.mp hy with rfl | rfl <;> linarith [hval.2.1, hval.2.2]
    let p1 : CubicalCellPair (Fin 2) :=
      ⟨Subcube.vertex lVertex1, lEdge1,
        Subcube.vertex_le_iff.mpr (mem_verts_lEdge1.mpr (Or.inr rfl)),
        by rw [lEdge1_dim, Subcube.dim_vertex]⟩
    have hp1K : p1 ∈ V K := by
      refine mem_processLowerStars_iff.mpr
        ⟨lVertex1, CubicalComplex.vertexSet_mono le_sup_left hv1U, ?_⟩
      let L : Finset (Subcube (Fin 2)) := {Subcube.vertex lVertex1, lEdge1, lEdge2}
      rw [lowerStarPairs_eq_of_finset (L := L) (by simpa [L] using hlowK)]
      have hc1 : L.filter (fun σ ↦ σ.dim = 1) = {lEdge1, lEdge2} := by
        ext σ; simp only [L, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hs⟩ <;> [simp at hs; exact Or.inl rfl; exact Or.inr rfl]
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), lEdge1_dim⟩
          · exact ⟨Or.inr (Or.inr rfl), lEdge2_dim⟩
      have h1 : (L.filter fun σ ↦ σ.dim = 1).Nonempty := ⟨lEdge1, hc1 ▸ Finset.mem_insert_self _ _⟩
      have hsig1 : cellSignature lWeight lEdge1 = [3, 1] := by
        rw [← hval.2.1, ← hval.1]
        exact cellSignature_pair lEdge1_isFiniteDim lVertex_ne.1.symm
          (by linarith [hval.1, hval.2.1]) fun x ↦ (mem_verts_lEdge1).trans or_comm
      have hsig2 : cellSignature lWeight lEdge2 = [3, 2] := by
        rw [← hval.2.1, ← hval.2.2]
        exact cellSignature_pair lEdge2_isFiniteDim lVertex_ne.2.1
          (by linarith [hval.2.1, hval.2.2]) fun x ↦ mem_verts_lEdge2
      have hmin : minCellByG lWeight (L.filter fun σ ↦ σ.dim = 1) h1 = lEdge1 := by
        have hm : minCellByG lWeight (L.filter fun σ ↦ σ.dim = 1) h1 ∈
            ({lEdge1, lEdge2} : Finset (Subcube (Fin 2))) := by
          rw [← hc1]; exact minCellByG_mem (g := lWeight) h1
        rcases Finset.mem_insert.mp hm with h | h
        · exact h
        · exfalso
          have h2 := Finset.mem_singleton.mp h
          have hle' :=
            minCellByG_min (g := lWeight) h1 (by rw [hc1]; exact Finset.mem_insert_self _ _)
          rw [h2, hsig1, hsig2] at hle'
          rcases hle' with hlex | heq
          · have h2 : ∀ {a b c d : ℝ},
                List.Lex (· < ·) [a, b] [c, d] → a < c ∨ (a = c ∧ b < d) := by
              intro a b c d h
              cases h with
              | rel hr => exact Or.inl hr
              | cons ht =>
                cases ht with
                | rel hr => exact Or.inr ⟨rfl, hr⟩
                | cons ht' => cases ht'
            rcases h2 hlex with hr | ⟨_, hr⟩ <;> linarith
          · norm_num at heq
      have hpair : Subcube.vertex lVertex1 ≤ minCellByG lWeight (L.filter fun σ ↦ σ.dim = 1) h1 ∧
          (minCellByG lWeight (L.filter fun σ ↦ σ.dim = 1) h1).dim =
            (Subcube.vertex lVertex1).dim + 1 := by
        rw [hmin]; exact ⟨p1.face_le, p1.dim_eq⟩
      rw [runLowerStarFinset_of_nonempty lWeight lVertex1 L (Finset.mem_insert_self _ _) h1 hpair]
      dsimp only
      set τ₀ := minCellByG lWeight (L.filter fun σ ↦ σ.dim = 1) h1
      set used₀ : Finset (Subcube (Fin 2)) := insert (Subcube.vertex lVertex1) {τ₀}
      have hpq1 : readyCofacesIn L used₀ τ₀ = ∅ := by
        ext z; simp only [mem_readyCofacesIn, L, used₀, τ₀, hmin, Finset.mem_insert,
          Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl | rfl) _ hdim _
        · simp at hdim
        · rw [lEdge1_dim] at hdim; omega
        · rw [lEdge1_dim, lEdge2_dim] at hdim; omega
      have hpq0 : (L.filter fun σ ↦ σ.dim = 1).erase τ₀ = {lEdge2} := by
        rw [show τ₀ = lEdge1 from hmin, hc1]
        ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hz, h⟩ ↦ h.resolve_left hz, fun h ↦ by subst h; exact ⟨he12.symm, Or.inr rfl⟩⟩
      rw [hpq1, hpq0]
      have hv_ne_e2 : Subcube.vertex lVertex1 ≠ lEdge2 := fun h ↦ by
        have := congrArg Subcube.dim h; rw [Subcube.dim_vertex, lEdge2_dim] at this; omega
      have hsub0 : (∅ : Finset (Subcube (Fin 2))) ⊆ L \ used₀ ∧
          ({lEdge2} : Finset (Subcube (Fin 2))) ⊆ L \ used₀ :=
        ⟨Finset.empty_subset _, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr
          ⟨by simp [L], by simpa [used₀, τ₀, hmin, he12.symm] using hv_ne_e2.symm⟩)⟩
      have hpq0ne : ({lEdge2} : Finset (Subcube (Fin 2))).Nonempty := Finset.singleton_nonempty _
      rw [runLowerStarLoop_eq_step2 lWeight L used₀ ∅ {lEdge2} _ ∅ hsub0
        Finset.not_nonempty_empty hpq0ne]
      have hmin2 : minCellByG lWeight ({lEdge2} : Finset (Subcube (Fin 2))) hpq0ne = lEdge2 :=
        Finset.mem_singleton.mp (minCellByG_mem (g := lWeight) hpq0ne)
      rw [hmin2, Finset.erase_singleton]
      have hpq1' : readyCofacesIn L (insert lEdge2 used₀) lEdge2 = ∅ := by
        ext z; simp only [mem_readyCofacesIn, L, used₀, τ₀, hmin, Finset.mem_insert,
          Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl | rfl) _ hdim _
        · simp at hdim
        · rw [lEdge1_dim, lEdge2_dim] at hdim; omega
        · rw [lEdge2_dim] at hdim; omega
      rw [hpq1', runLowerStarLoop_eq_done lWeight L (insert lEdge2 used₀) ∅ ∅ _ _
        ⟨Finset.empty_subset _, Finset.empty_subset _⟩ Finset.not_nonempty_empty
        Finset.not_nonempty_empty]
      simp only [Finset.coe_singleton, Set.mem_singleton_iff]
      ext1 <;> [rfl; exact hmin.symm]
    intro heq
    have hp2K : p2 ∈ V K := heq ▸ Or.inr hp2W
    have hpart := processLowerStars_partition hKfin hinjOn
    exact he12 (congrArg CubicalCellPair.coface (hpart.2.2.1 hp1K hp2K rfl))
  exact ⟨K, U, W, lWeight, rfl, hKfin, hUne, hWne, hUKne, hWKne, hnot_inj, hinjOn, hV, hant,
    hnaive_ne, (twoSetParallelMerge_eq hV rfl).1,
    exists_discreteMorseFunction_twoSetParallelMerge hV rfl hKfin,
    parallel_merging_antithetic hV rfl hant⟩

end NonVacuityWitness

end Papers.arxiv_2111_09295
