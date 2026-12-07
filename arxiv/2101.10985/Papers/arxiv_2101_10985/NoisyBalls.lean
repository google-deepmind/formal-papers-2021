module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter E. Frenkel, "Classical simulations of
   communication channels", arXiv:2101.10985 (v4), https://arxiv.org/abs/2101.10985, DOI:
   https://doi.org/10.22331/q-2022-06-29-751. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10985.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Simulation of Noisy Balls and Ellipsoids

Formalizes Section 1.2 ("Noisy balls") of Péter E. Frenkel, *Classical simulations of
communication channels* (`arXiv:2101.10985v4`), including the `δ`-noisy channel with state space
`S`, affine image simulation, the symmetric `n`-linear Lorentz bracket on `ℝ ⊕ ℝ^d`, the bipartite
supply–demand coupling theorem, and Theorem 1.5 (``) for `L_{n/(n-1)}` unit balls
(`n > 0` even) and ellipsoids of arbitrary affine dimension `≥ 1`.

## Main declarations
- `Papers.arxiv_2101_10985.deltaChannelOfConvexBody`: `δ`-noisy channel with state space `S` and
  origin `O`.
- `Papers.arxiv_2101_10985.canSimulate_deltaChannel_affine_image`: affine images of `δ`-noisy
  channels are simulated by the preimage `δ`-noisy channel.
- `Papers.arxiv_2101_10985.lpUnitBall`, `Papers.arxiv_2101_10985.lorentzBracket`: unit ball of
  the `ℓ_p` norm and the `n`-ary Lorentz bracket `{(c_1, v_1), ..., (c_n, v_n)}`.
- `Papers.arxiv_2101_10985.exists_bipartite_coupling`: bipartite supply–demand theorem
  (Lovász–Plummer, Corollary 2.1.5).
- `Papers.arxiv_2101_10985.canSimulate_deltaChannel_lpBall`: Theorem 1.5(1) simulating the
  `δ`-noisy `L_{n/(n-1)}` ball by `deltaClassicalChannel n δ`.
- `Papers.arxiv_2101_10985.signDim_lpBall_le`: Theorem 1.5(2) bounding the signalling dimension of
  the `L_{n/(n-1)}` unit ball by `n`.
- `Papers.arxiv_2101_10985.canSimulate_deltaChannel_ellipsoid`,
  `Papers.arxiv_2101_10985.signDim_ellipsoid_eq_two`: Theorem 1.5(3) for ellipsoids of dimension
  at least `1`.

## Source correspondence
- `deltaChannelOfConvexBody`, `canSimulate_deltaChannel_affine_image`:
  `main.tex`, Section 1.2 (lines 228–232).
- `lpUnitBall`, `lorentzBracket` and its multilinearity/positivity/diagonal inequalities:
  `main.tex`, Section 1.2 (lines 234, 245–246).
- `exists_bipartite_coupling`: `main.tex`, Section 1.2 (line 276),
  citing Lovász–Plummer, Corollary 2.1.5.
- `canSimulate_deltaChannel_lpBall`, `signDim_lpBall_le`, `canSimulate_deltaChannel_ellipsoid`,
  `signDim_ellipsoid_eq_two`: `main.tex`, Section 1.2,
  Theorem 1.5 (``, lines 234–287).

## Formalization Notes
None.
-/

namespace Papers.arxiv_2101_10985

open scoped BigOperators Matrix

public section

/-! ### `δ`-Noisy Channel with State Space `S` and Affine Images -/

/-- The `δ`-noisy channel with state space `S` and origin `O` affords transition matrices
`(e i (O + (1 - δ) • (x j - O)))` where `e` is an affine partition of unity on `S` and
`x j ∈ S` for all `j`. -/
@[expose] def deltaChannelOfConvexBody {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Set V) (O : V) (δ : ℝ) : Channel :=
  fun k l ↦ {A | ∃ (e : Fin k → V →ᵃ[ℝ] ℝ) (x : Fin l → V),
    (∀ i, ∀ y ∈ S, 0 ≤ e i y) ∧ ∑ i, e i = AffineMap.const ℝ V (1 : ℝ) ∧ (∀ j, x j ∈ S) ∧
    A = Matrix.of fun i j ↦ e i (O + (1 - δ) • (x j - O))}

/-- Definitional expansion of `deltaChannelOfConvexBody`. -/
theorem deltaChannelOfConvexBody_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Set V) (O : V) (δ : ℝ) (k l : ℕ) :
    deltaChannelOfConvexBody S O δ k l = {A | ∃ (e : Fin k → V →ᵃ[ℝ] ℝ) (x : Fin l → V),
      (∀ i, ∀ y ∈ S, 0 ≤ e i y) ∧ ∑ i, e i = AffineMap.const ℝ V (1 : ℝ) ∧ (∀ j, x j ∈ S) ∧
      A = Matrix.of fun i j ↦ e i (O + (1 - δ) • (x j - O))} := rfl

/-- Membership characterization for `deltaChannelOfConvexBody`. -/
@[simp]
theorem mem_deltaChannelOfConvexBody_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : Set V} {O : V} {δ : ℝ} {k l : ℕ} {A : Matrix (Fin k) (Fin l) ℝ} :
    A ∈ deltaChannelOfConvexBody S O δ k l ↔ ∃ (e : Fin k → V →ᵃ[ℝ] ℝ) (x : Fin l → V),
      (∀ i, ∀ y ∈ S, 0 ≤ e i y) ∧ ∑ i, e i = AffineMap.const ℝ V (1 : ℝ) ∧ (∀ j, x j ∈ S) ∧
      A = Matrix.of fun i j ↦ e i (O + (1 - δ) • (x j - O)) := Iff.rfl

/-- At `δ = 0`, `deltaChannelOfConvexBody S O 0` affords `(e i (x j))`, the noiseless channel
with state space `S`. -/
theorem deltaChannelOfConvexBody_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Set V) (O : V) (k l : ℕ) :
    deltaChannelOfConvexBody S O 0 k l = {A | ∃ (e : Fin k → V →ᵃ[ℝ] ℝ) (x : Fin l → V),
      (∀ i, ∀ y ∈ S, 0 ≤ e i y) ∧ ∑ i, e i = AffineMap.const ℝ V (1 : ℝ) ∧ (∀ j, x j ∈ S) ∧
      A = Matrix.of fun i j ↦ e i (x j)} := by
  ext A; simp only [mem_deltaChannelOfConvexBody_iff, sub_zero, one_smul, add_sub_cancel]; rfl

private theorem affineMap_sum_apply {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] {ι : Type*} (s : Finset ι) (g : ι → V₁ →ᵃ[ℝ] V₂) (x : V₁) :
    (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  exact Finset.induction_on s rfl fun a s ha ih ↦ by
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg ((g a) x + ·) ih

/-- If `S' = f '' S` and `O' = f O` for an affine map `f`, then the `δ`-noisy channel with state
space `S'` can be simulated by the `δ`-noisy channel with state space `S`. -/
theorem canSimulate_deltaChannel_affine_image {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] (f : V₁ →ᵃ[ℝ] V₂) (S : Set V₁) (O : V₁) (δ : ℝ) :
    CanSimulate (deltaChannelOfConvexBody (f '' S) (f O) δ)
      (deltaChannelOfConvexBody S O δ) := by
  classical
  intro k l _ _ A hA; apply subset_convexHull ℝ
  rcases hA with ⟨e, y, he_nonneg, he_sum, hy_mem, rfl⟩
  choose x hxS hfx using hy_mem
  refine ⟨fun i ↦ (e i).comp f, x, fun i z hz ↦ he_nonneg i (f z) ⟨z, hz, rfl⟩, ?_, hxS, ?_⟩
  · ext v; rw [affineMap_sum_apply]; simp only [AffineMap.comp_apply, ← affineMap_sum_apply]
    exact congrArg (fun g : V₂ →ᵃ[ℝ] ℝ ↦ g (f v)) he_sum
  · ext i j; simp only [Matrix.of_apply, AffineMap.comp_apply]; congr 1
    have h1 : O + (1 - δ) • (x j - O) = ((1 - δ) • (x j -ᵥ O)) +ᵥ O := by
      rw [vadd_eq_add, add_comm]; rfl
    rw [h1, f.map_vadd, map_smul, AffineMap.linear_apply_vsub, vadd_eq_add, add_comm, hfx j]; rfl

/-! ### `ℓ_p` Unit Ball and Symmetric Multilinear Lorentz Bracket -/

/-- The unit ball `{x ∈ ℝ^d | ∑ r, |x r| ^ p ≤ 1}` of the `ℓ_p` norm. -/
@[expose] def lpUnitBall (d : ℕ) (p : ℝ) : Set (Fin d → ℝ) := {x | ∑ r : Fin d, |x r| ^ p ≤ 1}

/-- Definitional expansion of `lpUnitBall`. -/
theorem lpUnitBall_def (d : ℕ) (p : ℝ) :
    lpUnitBall d p = {x : Fin d → ℝ | ∑ r : Fin d, |x r| ^ p ≤ 1} := rfl

/-- Membership characterization for `lpUnitBall`. -/
@[simp]
theorem mem_lpUnitBall_iff {d : ℕ} {p : ℝ} {x : Fin d → ℝ} :
    x ∈ lpUnitBall d p ↔ ∑ r : Fin d, |x r| ^ p ≤ 1 := Iff.rfl

/-- The origin belongs to `lpUnitBall d p` whenever `0 < p`. -/
theorem zero_mem_lpUnitBall {d : ℕ} {p : ℝ} (hp : 0 < p) : (0 : Fin d → ℝ) ∈ lpUnitBall d p := by
  simp [lpUnitBall, Real.zero_rpow hp.ne']

/-- The `n`-ary symmetric multilinear Lorentz bracket
`{(c_1, v_1), ..., (c_n, v_n)} = ∏ m, c_m - ∑ r, ∏ m, v_m r` on `ℝ × (Fin d → ℝ)`. -/
@[expose] def lorentzBracket {d n : ℕ} (e : Fin n → ℝ × (Fin d → ℝ)) : ℝ :=
  (∏ m : Fin n, (e m).1) - ∑ r : Fin d, ∏ m : Fin n, (e m).2 r

/-- Definitional expansion of `lorentzBracket`. -/
theorem lorentzBracket_def {d n : ℕ} (e : Fin n → ℝ × (Fin d → ℝ)) :
    lorentzBracket e = (∏ m : Fin n, (e m).1) - ∑ r : Fin d, ∏ m : Fin n, (e m).2 r := rfl

/-- Evaluation formula for `lorentzBracket`. -/
@[simp]
theorem lorentzBracket_apply {d n : ℕ} (e : Fin n → ℝ × (Fin d → ℝ)) :
    lorentzBracket e = (∏ m : Fin n, (e m).1) - ∑ r : Fin d, ∏ m : Fin n, (e m).2 r := rfl

/-- `lorentzBracket` is invariant under permutations of its `n` arguments. -/
theorem lorentzBracket_perm {d n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Fin n → ℝ × (Fin d → ℝ)) :
    lorentzBracket (e ∘ σ) = lorentzBracket e := by
  simp only [lorentzBracket_apply, Function.comp_apply, Equiv.prod_comp σ (fun m ↦ (e m).1)]
  congr 1; exact Finset.sum_congr rfl fun r _ ↦ Equiv.prod_comp σ (fun m ↦ (e m).2 r)

/-- `{(1, 0), ..., (1, 0)} = 1` when `0 < n`. -/
theorem lorentzBracket_one {d n : ℕ} (hn : 0 < n) :
    lorentzBracket (fun _ : Fin n ↦ ((1 : ℝ), (0 : Fin d → ℝ))) = 1 := by
  simp only [lorentzBracket_apply, Finset.prod_const_one]
  rw [Finset.sum_eq_zero, sub_zero]
  intro r _; exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) rfl

private theorem lorentzBracket_update_eq {d n : ℕ} (e : Fin n → ℝ × (Fin d → ℝ)) (m : Fin n)
    (u : ℝ × (Fin d → ℝ)) :
    lorentzBracket (Function.update e m u) =
      u.1 * (∏ x ∈ Finset.univ.erase m, (e x).1) -
        ∑ r : Fin d, u.2 r * (∏ x ∈ Finset.univ.erase m, (e x).2 r) := by
  simp only [lorentzBracket_apply]
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (Function.update e m u i).1)
    (Finset.mem_univ m), Function.update_self]
  congr 1
  · congr 1; exact Finset.prod_congr rfl fun x hx ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (Function.update e m u i).2 r)
      (Finset.mem_univ m), Function.update_self]
    congr 1; exact Finset.prod_congr rfl fun x hx ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]

/-- `lorentzBracket` is additive in each slot. -/
theorem lorentzBracket_update_add {d n : ℕ} (e : Fin n → ℝ × (Fin d → ℝ)) (m : Fin n)
    (a b : ℝ × (Fin d → ℝ)) :
    lorentzBracket (Function.update e m (a + b)) =
      lorentzBracket (Function.update e m a) + lorentzBracket (Function.update e m b) := by
  simp only [lorentzBracket_update_eq, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]; ring

/-- `lorentzBracket` is homogeneous in each slot. -/
theorem lorentzBracket_update_smul {d n : ℕ} (e : Fin n → ℝ × (Fin d → ℝ)) (m : Fin n)
    (t : ℝ) (a : ℝ × (Fin d → ℝ)) :
    lorentzBracket (Function.update e m (t • a)) =
      t * lorentzBracket (Function.update e m a) := by
  simp only [lorentzBracket_update_eq, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]; ring

/-- Multilinear expansion of `lorentzBracket` over a finite sum in all `n` arguments. -/
theorem lorentzBracket_sum_all {d n : ℕ} {ι : Type*} [Fintype ι] (f : ι → ℝ × (Fin d → ℝ)) :
    lorentzBracket (fun _ : Fin n ↦ ∑ i : ι, f i) =
      ∑ I : Fin n → ι, lorentzBracket (fun m ↦ f (I m)) := by
  simp only [lorentzBracket_apply, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
    Fintype.prod_sum, Finset.sum_sub_distrib]
  congr 1; rw [Finset.sum_comm]

private theorem sum_ite_mul_prod_erase {n k : ℕ} (g : Fin k → ℝ) (m₀ : Fin n) (i : Fin k) :
    (∑ I : Fin n → Fin k, (if I m₀ = i then g i else 0) *
      ∏ m ∈ Finset.univ.erase m₀, g (I m)) =
      g i * ∏ _ ∈ Finset.univ.erase m₀, ∑ j : Fin k, g j := by
  let h : Fin n → Fin k → ℝ := fun m j ↦ if m = m₀ then (if j = i then g i else 0) else g j
  have hprod : (∏ m : Fin n, ∑ j : Fin k, h m j) =
      g i * ∏ _ ∈ Finset.univ.erase m₀, ∑ j : Fin k, g j := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
    simp only [h, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    congr 1; exact Finset.prod_congr rfl fun m hm ↦ by simp [(Finset.mem_erase.mp hm).1]
  rw [← hprod, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]; simp only [h, ↓reduceIte]
  congr 1; exact Finset.prod_congr rfl fun m hm ↦ by simp [(Finset.mem_erase.mp hm).1]

/-- Averaging `lorentzBracket (fun m ↦ f (I m))` weighted by the multiplicity of `i` in `I`
recovers `(f i).1` when `∑ i, f i = (1, 0)` and `2 ≤ n`. -/
theorem sum_lorentzBracket_mul_count_div {d n k : ℕ} (hn : 2 ≤ n)
    (f : Fin k → ℝ × (Fin d → ℝ)) (hf : ∑ i : Fin k, f i = ((1 : ℝ), (0 : Fin d → ℝ)))
    (i : Fin k) :
    (∑ I : Fin n → Fin k, lorentzBracket (fun m ↦ f (I m)) *
      (((Finset.univ.filter fun m : Fin n ↦ I m = i).card : ℝ) / (n : ℝ))) = (f i).1 := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hf1 : ∑ j : Fin k, (f j).1 = 1 := by
    have := congrArg Prod.fst hf; simpa [Prod.fst_sum] using this
  have hf2 : ∀ r : Fin d, ∑ j : Fin k, (f j).2 r = 0 := fun r ↦ by
    have := congrArg (fun p : ℝ × (Fin d → ℝ) ↦ p.2 r) hf
    simpa [Prod.snd_sum, Finset.sum_apply] using this
  have hinner : ∀ m₀ : Fin n,
      (∑ I : Fin n → Fin k, lorentzBracket (fun m ↦ f (I m)) *
        (if I m₀ = i then (1 : ℝ) else 0)) = (f i).1 := fun m₀ ↦ by
    have hsplit : ∀ I : Fin n → Fin k,
        lorentzBracket (fun m ↦ f (I m)) * (if I m₀ = i then (1 : ℝ) else 0) =
          (if I m₀ = i then (f i).1 else 0) * (∏ m ∈ Finset.univ.erase m₀, (f (I m)).1) -
            ∑ r : Fin d, (if I m₀ = i then (f i).2 r else 0) *
              (∏ m ∈ Finset.univ.erase m₀, (f (I m)).2 r) := fun I ↦ by
      simp only [lorentzBracket_apply]
      rw [← Finset.mul_prod_erase Finset.univ (fun m ↦ (f (I m)).1) (Finset.mem_univ m₀)]
      simp_rw [← Finset.mul_prod_erase Finset.univ (fun m ↦ (f (I m)).2 _) (Finset.mem_univ m₀)]
      split_ifs with hm
      · rw [hm]; ring
      · simp only [mul_zero, zero_mul, Finset.sum_const_zero, sub_self]
    simp_rw [hsplit, Finset.sum_sub_distrib]; rw [Finset.sum_comm]
    rw [sum_ite_mul_prod_erase (fun j ↦ (f j).1) m₀ i, hf1]
    obtain ⟨m₁, hm₁⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ m₀)]; simp; omega)
    have hprod0 : (∏ _ ∈ Finset.univ.erase m₀, (0 : ℝ)) = 0 := Finset.prod_eq_zero hm₁ rfl
    have h2 : ∑ r : Fin d, ∑ I : Fin n → Fin k,
        (if I m₀ = i then (f i).2 r else 0) * ∏ m ∈ Finset.univ.erase m₀, (f (I m)).2 r = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        rw [sum_ite_mul_prod_erase (fun j ↦ (f j).2 r) m₀ i, hf2 r, hprod0, mul_zero]
    rw [h2]; simp
  have hcard : ∀ I : Fin n → Fin k,
      ((Finset.univ.filter fun m : Fin n ↦ I m = i).card : ℝ) =
        ∑ m : Fin n, if I m = i then (1 : ℝ) else 0 := fun I ↦ by
    rw [Finset.card_filter, Nat.cast_sum]; simp
  simp_rw [hcard, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]; simp_rw [hinner]; simp [hn_ne]

private theorem sum_abs_prod_rpow_le {d m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : 0 < p)
    (v : Fin m → Fin d → ℝ) :
    (∑ r : Fin d, |∏ i : Fin m, v i r| ^ (p / (m : ℝ))) ^ ((m : ℝ) / p) ≤
      ∏ i : Fin m, (∑ r : Fin d, |v i r| ^ p) ^ (1 / p) := by
  induction m, hm using Nat.le_induction with
  | base => simp only [Nat.cast_one, div_one, one_div, Fin.prod_univ_one]; exact le_rfl
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    set P : ℝ := ((k + 1 : ℕ) : ℝ) / (k : ℝ)
    set Q : ℝ := ((k + 1 : ℕ) : ℝ)
    have hPQ : P.HolderConjugate Q := by
      rw [Real.holderConjugate_iff]
      exact ⟨by dsimp [P]; rw [one_lt_div hk_pos]; push_cast; linarith,
        by dsimp [P, Q]; push_cast; field_simp⟩
    have hsum_eq : (∑ r : Fin d, |∏ i : Fin (k + 1), v i r| ^ (p / ((k + 1 : ℕ) : ℝ))) =
        ∑ r : Fin d, (|∏ i : Fin k, v (Fin.castSucc i) r| ^ (p / ((k + 1 : ℕ) : ℝ))) *
          (|v (Fin.last k) r| ^ (p / ((k + 1 : ℕ) : ℝ))) :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [Fin.prod_univ_castSucc, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    have hP_exp : ∀ r : Fin d, (|∏ i : Fin k, v (Fin.castSucc i) r| ^
        (p / ((k + 1 : ℕ) : ℝ))) ^ P = |∏ i : Fin k, v (Fin.castSucc i) r| ^ (p / (k : ℝ)) :=
      fun r ↦ by rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; dsimp [P]; field_simp
    have hQ_exp : ∀ r : Fin d,
        (|v (Fin.last k) r| ^ (p / ((k + 1 : ℕ) : ℝ))) ^ Q = |v (Fin.last k) r| ^ p :=
      fun r ↦ by rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; dsimp [Q]; field_simp
    rw [hsum_eq]
    have hstep1 := Real.inner_le_Lp_mul_Lq (s := Finset.univ)
      (f := fun r : Fin d ↦ |∏ i : Fin k, v (Fin.castSucc i) r| ^ (p / ((k + 1 : ℕ) : ℝ)))
      (g := fun r : Fin d ↦ |v (Fin.last k) r| ^ (p / ((k + 1 : ℕ) : ℝ))) hPQ
    simp only [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), hP_exp, hQ_exp] at hstep1
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun r _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _))
      hstep1 (show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / p by positivity)
    rw [Real.mul_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
        (Real.rpow_nonneg (Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _),
      ← Real.rpow_mul (Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (abs_nonneg _) _)] at hpow
    have h1P : (1 / P) * (((k + 1 : ℕ) : ℝ) / p) = (k : ℝ) / p := by dsimp [P]; field_simp
    have h1Q : (1 / Q) * (((k + 1 : ℕ) : ℝ) / p) = 1 / p := by dsimp [Q]; field_simp
    rw [h1P, h1Q] at hpow
    calc (∑ r : Fin d, (|∏ i : Fin k, v (Fin.castSucc i) r| ^ (p / ((k + 1 : ℕ) : ℝ))) *
          (|v (Fin.last k) r| ^ (p / ((k + 1 : ℕ) : ℝ)))) ^ (((k + 1 : ℕ) : ℝ) / p)
        ≤ (∑ r : Fin d, |∏ i : Fin k, v (Fin.castSucc i) r| ^ (p / (k : ℝ))) ^ ((k : ℝ) / p) *
            (∑ r : Fin d, |v (Fin.last k) r| ^ p) ^ (1 / p) := hpow
      _ ≤ (∏ i : Fin k, (∑ r : Fin d, |v (Fin.castSucc i) r| ^ p) ^ (1 / p)) *
            (∑ r : Fin d, |v (Fin.last k) r| ^ p) ^ (1 / p) :=
          mul_le_mul_of_nonneg_right (ih fun i ↦ v (Fin.castSucc i))
            (Real.rpow_nonneg (Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
      _ = ∏ i : Fin (k + 1), (∑ r : Fin d, |v i r| ^ p) ^ (1 / p) := by rw [Fin.prod_univ_castSucc]

/-- Nonnegativity of `lorentzBracket e` when `‖(e m).2‖_n ≤ (e m).1` for every `m : Fin n`. -/
theorem lorentzBracket_nonneg_of_norm_le {d n : ℕ} (hn : 1 ≤ n)
    (e : Fin n → ℝ × (Fin d → ℝ))
    (he : ∀ m : Fin n, 0 ≤ (e m).1 ∧
      (∑ r : Fin d, |(e m).2 r| ^ (n : ℝ)) ^ ((n : ℝ)⁻¹) ≤ (e m).1) :
    0 ≤ lorentzBracket e := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hholder := sum_abs_prod_rpow_le hn hn_pos (fun m ↦ (e m).2)
  rw [div_self hn_pos.ne'] at hholder; simp only [Real.rpow_one, one_div] at hholder
  have hprod_le : ∀ s : Finset (Fin n),
      ∏ m ∈ s, (∑ r : Fin d, |(e m).2 r| ^ (n : ℝ)) ^ ((n : ℝ)⁻¹) ≤ ∏ m ∈ s, (e m).1 := fun s ↦
    Finset.induction_on s le_rfl fun a s ha ih ↦ by
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (he a).2 ih (Finset.prod_nonneg fun m _ ↦ Real.rpow_nonneg
        (Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _) (he a).1
  have hsum_le : ∑ r : Fin d, ∏ m : Fin n, (e m).2 r ≤ ∏ m : Fin n, (e m).1 :=
    (Finset.sum_le_sum fun r _ ↦ le_abs_self _).trans (hholder.trans (hprod_le Finset.univ))
  simp only [lorentzBracket_apply]; linarith

/-- Diagonal upper bound `{e, ..., e} ≤ min_{x ∈ B_{n/(n-1)}} e(x)` for `n > 0` even. -/
theorem lorentzBracket_diag_le_eval {d n : ℕ} (hn_even : Even n) (hn_pos : 0 < n)
    {c : ℝ} {v x : Fin d → ℝ}
    (hv : (∑ r : Fin d, |v r| ^ (n : ℝ)) ^ ((n : ℝ)⁻¹) ≤ min c (1 - c))
    (hx : x ∈ lpUnitBall d ((n : ℝ) / ((n : ℝ) - 1))) :
    lorentzBracket (fun _ : Fin n ↦ (c, v)) ≤ c + ∑ r : Fin d, v r * x r := by
  have hn2 : 2 ≤ n := by obtain ⟨k, hk⟩ := hn_even; omega
  have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  set a : ℝ := (∑ r : Fin d, |v r| ^ (n : ℝ)) ^ ((n : ℝ)⁻¹)
  have ha_nonneg : 0 ≤ a := Real.rpow_nonneg
    (Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  have ha_le_c : a ≤ c := le_trans hv (min_le_left _ _)
  have ha_le_1c : a ≤ 1 - c := le_trans hv (min_le_right _ _)
  have heven_pow : ∀ r : Fin d, (v r) ^ n = |v r| ^ (n : ℝ) := fun r ↦ by
    obtain ⟨k, hk⟩ := hn_even; rw [Real.rpow_natCast, hk, ← two_mul, pow_mul, pow_mul, sq_abs]
  have hsum_pow : ∑ r : Fin d, (v r) ^ n = a ^ n := by
    simp_rw [heven_pow]
    exact (Real.rpow_inv_natCast_pow
      (Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hn_pos.ne').symm
  have hbr : lorentzBracket (fun _ : Fin n ↦ (c, v)) = c ^ n - a ^ n := by
    simp only [lorentzBracket_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hsum_pow]
  have hgeom : c ^ n - a ^ n ≤ c - a := by
    have hfactor : c ^ n - a ^ n = (c - a) * ∑ t ∈ Finset.range n, c ^ t * a ^ (n - 1 - t) := by
      rw [← geom_sum₂_mul c a n, mul_comm]
    have hle_bin : ∑ t ∈ Finset.range n, c ^ t * a ^ (n - 1 - t) ≤ (c + a) ^ (n - 1) := by
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), add_pow]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have hch : (1 : ℝ) ≤ ((n - 1).choose t : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt
          (Nat.choose_pos (by have := Finset.mem_range.mp ht; omega))
      have hterm_nonneg : 0 ≤ c ^ t * a ^ (n - 1 - t) :=
        mul_nonneg (pow_nonneg (le_trans ha_nonneg ha_le_c) _) (pow_nonneg ha_nonneg _)
      rw [Nat.add_sub_cancel]; nlinarith
    have hca1 : (c + a) ^ (n - 1) ≤ 1 :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans_eq (one_pow _)
    rw [hfactor]; nlinarith
  have hholder_neg : -(∑ r : Fin d, v r * x r) ≤ a := by
    set p : ℝ := (n : ℝ)
    set q : ℝ := (n : ℝ) / ((n : ℝ) - 1)
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      exact ⟨by dsimp [p]; linarith, by dsimp [p, q]; field_simp; ring⟩
    have h1 := Real.inner_le_Lp_mul_Lq (s := Finset.univ) (f := fun r ↦ -v r) (g := x) hpq
    simp only [abs_neg, one_div] at h1
    have hq_pos : 0 < q⁻¹ := inv_pos.mpr (by dsimp [q]; exact div_pos (by linarith) (by linarith))
    have hx_norm : (∑ r : Fin d, |x r| ^ q) ^ q⁻¹ ≤ 1 :=
      (Real.rpow_le_rpow (Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hx hq_pos.le).trans_eq (Real.one_rpow _)
    have hneg_eq : ∑ r : Fin d, -v r * x r = -(∑ r : Fin d, v r * x r) := by
      simp [Finset.sum_neg_distrib]
    rw [hneg_eq] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hx_norm ha_nonneg).trans_eq (mul_one a))
  linarith

/-- Dual norm bound: if `c + ∑ r, v r * x r ≥ 0` on `lpUnitBall d (n / (n - 1))`, then
`‖v‖_n ≤ c`. -/
theorem norm_le_of_affine_nonneg_on_lpUnitBall {d n : ℕ} (hn : 2 ≤ n)
    {c : ℝ} {v : Fin d → ℝ}
    (hnonneg : ∀ x ∈ lpUnitBall d ((n : ℝ) / ((n : ℝ) - 1)), 0 ≤ c + ∑ r : Fin d, v r * x r) :
    (∑ r : Fin d, |v r| ^ (n : ℝ)) ^ ((n : ℝ)⁻¹) ≤ c := by
  set p : ℝ := (n : ℝ)
  set q : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  have hp2 : (2 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast hn
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := div_pos hp_pos (by linarith)
  set Sv : ℝ := ∑ r : Fin d, |v r| ^ p
  have hSv_nonneg : 0 ≤ Sv := Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rcases eq_or_lt_of_le hSv_nonneg with hSv0 | hSv_pos
  · rw [← hSv0, Real.zero_rpow (inv_ne_zero hp_pos.ne')]
    simpa using hnonneg 0 (zero_mem_lpUnitBall hq_pos)
  · set a : ℝ := Sv ^ p⁻¹
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hSv_pos _
    let x : Fin d → ℝ := fun r ↦ if v r = 0 then 0 else -(v r * |v r| ^ (p - 2) / a ^ (p - 1))
    have hSv_ap : Sv = a ^ p := by
      dsimp [a]; rw [← Real.rpow_mul hSv_nonneg, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
    have hx_mem : x ∈ lpUnitBall d q := by
      rw [mem_lpUnitBall_iff]
      have hterm : ∀ r : Fin d, |x r| ^ q = |v r| ^ p / Sv := fun r ↦ by
        dsimp [x]; split_ifs with hvr
        · simp [hvr, Real.zero_rpow hq_pos.ne', Real.zero_rpow hp_pos.ne']
        · have habs_pos : 0 < |v r| := abs_pos.mpr hvr
          have habs_x : |-(v r * |v r| ^ (p - 2) / a ^ (p - 1))| =
              |v r| ^ (p - 1) / a ^ (p - 1) := by
            rw [abs_neg, abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos habs_pos _),
              abs_of_pos (Real.rpow_pos_of_pos ha_pos _)]
            congr 1
            calc |v r| * |v r| ^ (p - 2)
                = |v r| ^ (1 : ℝ) * |v r| ^ (p - 2) := by rw [Real.rpow_one]
              _ = |v r| ^ (1 + (p - 2)) := (Real.rpow_add habs_pos _ _).symm
              _ = |v r| ^ (p - 1) := by ring_nf
          rw [habs_x, Real.div_rpow (Real.rpow_nonneg habs_pos.le _)
              (Real.rpow_nonneg ha_pos.le _),
            ← Real.rpow_mul habs_pos.le, ← Real.rpow_mul ha_pos.le]
          have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
          have hpq_mul : (p - 1) * q = p := by dsimp [p, q]; rw [mul_div_cancel₀ (n : ℝ) hn1]
          rw [hpq_mul, hSv_ap]
      simp_rw [hterm, ← Finset.sum_div]; rw [div_self hSv_pos.ne']
    have hdot : ∑ r : Fin d, v r * x r = -a := by
      have hterm : ∀ r : Fin d, v r * x r = -(|v r| ^ p / a ^ (p - 1)) := fun r ↦ by
        dsimp [x]; split_ifs with hvr
        · simp [hvr, Real.zero_rpow hp_pos.ne']
        · have habs_pos : 0 < |v r| := abs_pos.mpr hvr
          have hv2 : v r * v r = |v r| ^ (2 : ℝ) := by rw [← sq, ← sq_abs, Real.rpow_two]
          calc v r * -(v r * |v r| ^ (p - 2) / a ^ (p - 1))
              = -((v r * v r) * |v r| ^ (p - 2) / a ^ (p - 1)) := by ring
            _ = -(|v r| ^ (2 : ℝ) * |v r| ^ (p - 2) / a ^ (p - 1)) := by rw [hv2]
            _ = -(|v r| ^ (2 + (p - 2)) / a ^ (p - 1)) := by rw [← Real.rpow_add habs_pos]
            _ = -(|v r| ^ p / a ^ (p - 1)) := by ring_nf
      simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.sum_div]
      have hap : a ^ p = a * a ^ (p - 1) := by
        calc a ^ p = a ^ (1 + (p - 1)) := by ring_nf
          _ = a ^ (1 : ℝ) * a ^ (p - 1) := Real.rpow_add ha_pos _ _
          _ = a * a ^ (p - 1) := by rw [Real.rpow_one]
      have hap1_ne : a ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
      change -(Sv / a ^ (p - 1)) = -a; rw [hSv_ap, hap, mul_div_cancel_right₀ _ hap1_ne]
    have h0 := hnonneg x hx_mem; linarith

/-! ### Bipartite Supply–Demand Coupling Theorem -/

private theorem sum_sorted_telescoping {L : List ℝ} (hmono : ∀ {i j}, i ≤ j → L.get i ≤ L.get j)
    (h0 : ∀ h : 0 < L.length, L[0] = 0) {x : ℝ} (hx : x ∈ L) :
    let lvl : ℕ → ℝ := fun r ↦ if h : r < L.length then L[r] else 0
    ∑ r ∈ Finset.range (L.length - 1),
      (lvl (r + 1) - lvl r) * (if lvl r < x then (1 : ℝ) else 0) = x := by
  intro lvl
  obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [← Finset.sum_range_add_sum_Ico
    (fun r ↦ (lvl (r + 1) - lvl r) * (if lvl r < L[k] then (1 : ℝ) else 0))
    (Nat.le_sub_one_of_lt hk_lt)]
  have hhead : ∑ r ∈ Finset.range k,
      (lvl (r + 1) - lvl r) * (if lvl r < L[k] then (1 : ℝ) else 0) = L[k] := by
    have heq : ∀ r ∈ Finset.range k,
        (lvl (r + 1) - lvl r) * (if lvl r < L[k] then (1 : ℝ) else 0) =
          lvl (r + 1) - lvl r := fun r hr ↦ by
      have hrk : r < k := Finset.mem_range.mp hr
      have hr_lt : r < L.length := lt_trans hrk hk_lt
      have hr1_le : r + 1 ≤ k := Nat.succ_le_of_lt hrk
      have hr1_lt : r + 1 < L.length := lt_of_le_of_lt hr1_le hk_lt
      simp only [lvl, hr_lt, hr1_lt, ↓reduceDIte]
      split_ifs with hlt
      · ring
      · have h1 := hmono (i := ⟨r, hr_lt⟩) (j := ⟨r + 1, hr1_lt⟩) (Nat.le_succ r)
        have h2 := hmono (i := ⟨r + 1, hr1_lt⟩) (j := ⟨k, hk_lt⟩) hr1_le
        simp only [List.get_eq_getElem] at h1 h2; linarith
    rw [Finset.sum_congr rfl heq, Finset.sum_range_sub lvl k]
    have h0_lt : 0 < L.length := lt_of_le_of_lt (Nat.zero_le k) hk_lt
    simp only [lvl, hk_lt, h0_lt, ↓reduceDIte, h0 h0_lt, sub_zero]
  have htail : ∑ r ∈ Finset.Ico k (L.length - 1),
      (lvl (r + 1) - lvl r) * (if lvl r < L[k] then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr_lt : r < L.length := Nat.lt_of_lt_pred (Finset.mem_Ico.mp hr).2
    have hle : L[k] ≤ L[r] := hmono (Fin.mk_le_mk.mpr (Finset.mem_Ico.mp hr).1)
    simp only [lvl, hr_lt, ↓reduceDIte,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr hle h)), mul_zero]
  rw [hhead, htail, add_zero]

private theorem sum_mul_eq_sum_range_level {ι : Type*} [Fintype ι] {L : List ℝ}
    (hmono : ∀ {i j}, i ≤ j → L.get i ≤ L.get j) (h0 : ∀ h : 0 < L.length, L[0] = 0)
    (g P : ι → ℝ) (hg : ∀ i, g i ∈ L) :
    let lvl : ℕ → ℝ := fun r ↦ if h : r < L.length then L[r] else 0
    ∑ i : ι, g i * P i = ∑ r ∈ Finset.range (L.length - 1),
      (lvl (r + 1) - lvl r) * ∑ i : ι, P i * (if lvl r < g i then (1 : ℝ) else 0) := by
  intro lvl
  have h1 : ∀ i : ι, g i * P i = ∑ r ∈ Finset.range (L.length - 1),
      (lvl (r + 1) - lvl r) * (P i * (if lvl r < g i then (1 : ℝ) else 0)) := fun i ↦ by
    calc g i * P i = (∑ r ∈ Finset.range (L.length - 1),
          (lvl (r + 1) - lvl r) * (if lvl r < g i then 1 else 0)) * P i := by
            rw [sum_sorted_telescoping hmono h0 (hg i)]
      _ = ∑ r ∈ Finset.range (L.length - 1),
          (lvl (r + 1) - lvl r) * (P i * (if lvl r < g i then 1 else 0)) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  simp_rw [h1]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.mul_sum]

private theorem sum_adj_fst_eq {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    (Adj : U → V → Prop) [DecidableRel Adj] (x : {p : U × V // Adj p.1 p.2} → ℝ) (u : U) :
    (∑ v : V, if h : Adj u v then x ⟨(u, v), h⟩ else 0) =
      ∑ e : {p : U × V // Adj p.1 p.2}, if e.1.1 = u then x e else 0 := by
  let s := Finset.univ.filter fun v : V ↦ Adj u v
  rw [← Finset.sum_subset (Finset.filter_subset (fun v ↦ Adj u v) Finset.univ)
    (fun v _ hv ↦ by simp [Finset.mem_filter] at hv; simp [hv]),
    ← Finset.sum_attach s (fun v ↦ if h : Adj u v then x ⟨(u, v), h⟩ else 0),
    ← Finset.sum_filter]
  refine Finset.sum_nbij (fun v ↦ ⟨(u, v.1), (Finset.mem_filter.mp v.2).2⟩)
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun v₁ _ v₂ _ heq ↦ Subtype.ext (Prod.mk.inj (Subtype.mk.inj heq)).2)
    (fun e he ↦ ?_) (fun v _ ↦ by
      have hadj : Adj u v.1 := (Finset.mem_filter.mp v.2).2; simp only [hadj, ↓reduceDIte])
  have heu : e.1.1 = u := (Finset.mem_filter.mp he).2
  exact ⟨⟨e.1.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heu ▸ e.2⟩⟩,
    Finset.mem_univ _, Subtype.ext (Prod.ext heu.symm rfl)⟩

/-- Bipartite supply–demand theorem (Lovász–Plummer, Corollary 2.1.5): given probability weights `P`
on `U` and `Q` on `V` and an adjacency relation `Adj : U → V → Prop` satisfying the supply
condition `∑ u ∈ T, P u ≤ ∑ v ∈ N(T), Q v` for every `T : Finset U`, there exists a joint
probability coupling `W : U → V → ℝ` supported on `{(u, v) | Adj u v}` with marginals `P` and
`Q`. -/
theorem exists_bipartite_coupling {U V : Type*} [Fintype U] [Fintype V]
    {P : U → ℝ} {Q : V → ℝ} (Adj : U → V → Prop) [DecidableRel Adj]
    (hP_sum : ∑ u, P u = 1) (hQ_nonneg : ∀ v, 0 ≤ Q v) (hQ_sum : ∑ v, Q v = 1)
    (hHall : ∀ T : Finset U,
      ∑ u ∈ T, P u ≤ ∑ v ∈ Finset.univ.filter (fun v ↦ ∃ u ∈ T, Adj u v), Q v) :
    ∃ W : U → V → ℝ,
      (∀ u v, 0 ≤ W u v) ∧ (∀ u v, ¬ Adj u v → W u v = 0) ∧
      (∀ u, ∑ v, W u v = P u) ∧ (∀ v, ∑ u, W u v = Q v) := by
  classical
  let E := {p : U × V // Adj p.1 p.2}
  let M := E ⊕ (U ⊕ U) ⊕ (V ⊕ V)
  let D : Matrix M E ℝ := Matrix.of fun m e ↦ match m with
    | Sum.inl e' => if e' = e then -1 else 0
    | Sum.inr (Sum.inl (Sum.inl u)) => if e.1.1 = u then 1 else 0
    | Sum.inr (Sum.inl (Sum.inr u)) => if e.1.1 = u then -1 else 0
    | Sum.inr (Sum.inr (Sum.inl v)) => if e.1.2 = v then 1 else 0
    | Sum.inr (Sum.inr (Sum.inr v)) => if e.1.2 = v then -1 else 0
  let d : M → ℝ := fun m ↦ match m with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl (Sum.inl u)) => P u
    | Sum.inr (Sum.inl (Sum.inr u)) => -P u
    | Sum.inr (Sum.inr (Sum.inl v)) => Q v
    | Sum.inr (Sum.inr (Sum.inr v)) => -Q v
  have hex : ∃ x : E → ℝ, D *ᵥ x ≤ d := by
    rw [Matrix.exists_mulVec_le_iff_not_exists_dual]
    rintro ⟨w, hw_nonneg, hw_dual, hw_neg⟩
    let α : U → ℝ := fun u ↦
      w (Sum.inr (Sum.inl (Sum.inl u))) - w (Sum.inr (Sum.inl (Sum.inr u)))
    let β : V → ℝ := fun v ↦
      w (Sum.inr (Sum.inr (Sum.inl v))) - w (Sum.inr (Sum.inr (Sum.inr v)))
    have hadj_ge : ∀ u v, Adj u v → 0 ≤ α u + β v := fun u v hadj ↦ by
      let e : E := ⟨(u, v), hadj⟩
      have h0 : (Dᵀ *ᵥ w) e = 0 := congrFun hw_dual e
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, D, Matrix.of_apply, M] at h0
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type] at h0
      simp only [ite_mul, zero_mul, neg_one_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at h0
      have hw0 : 0 ≤ w (Sum.inl e) := hw_nonneg (Sum.inl e)
      dsimp [α, β]; linarith
    have hdot_lt : ∑ u, α u * P u + ∑ v, β v * Q v < 0 := by
      simp only [dotProduct, d, M] at hw_neg
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type] at hw_neg
      simp only [mul_zero, Finset.sum_const_zero, zero_add] at hw_neg
      have hsum_u : (∑ u : U, w (Sum.inr (Sum.inl (Sum.inl u))) * P u) +
          (∑ u : U, w (Sum.inr (Sum.inl (Sum.inr u))) * -P u) = ∑ u : U, α u * P u := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ ↦ by dsimp [α]; ring
      have hsum_v : (∑ v : V, w (Sum.inr (Sum.inr (Sum.inl v))) * Q v) +
          (∑ v : V, w (Sum.inr (Sum.inr (Sum.inr v))) * -Q v) = ∑ v : V, β v * Q v := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ ↦ by dsimp [β]; ring
      linarith
    let c : ℝ := 1 + ∑ u : U, |α u| + ∑ v : V, |β v|
    let α' : U → ℝ := fun u ↦ α u + c
    let β' : V → ℝ := fun v ↦ β v - c
    have hα'_pos : ∀ u, 0 < α' u := fun u ↦ by
      have := Finset.single_le_sum (f := fun u' ↦ |α u'|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ u)
      have := neg_abs_le (α u); have : 0 ≤ ∑ v', |β v'| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      dsimp [α', c]; linarith
    have hβ'_neg : ∀ v, 0 < -β' v := fun v ↦ by
      have := Finset.single_le_sum (f := fun v' ↦ |β v'|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ v)
      have := le_abs_self (β v); have : 0 ≤ ∑ u', |α u'| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      dsimp [β', c]; linarith
    have hshift_sum : ∑ u, α' u * P u + ∑ v, β' v * Q v < 0 := by
      have h1 : ∑ u, α' u * P u = ∑ u, α u * P u + c * ∑ u, P u := by
        simp only [α', add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      have h2 : ∑ v, β' v * Q v = ∑ v, β v * Q v - c * ∑ v, Q v := by
        simp only [β', sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [h1, h2, hP_sum, hQ_sum]; linarith
    let S_vals : Finset ℝ :=
      insert 0 (Finset.univ.image α' ∪ Finset.univ.image (fun v ↦ -β' v))
    let L : List ℝ := S_vals.sort (· ≤ ·)
    have hL_mono : ∀ {i j}, i ≤ j → L.get i ≤ L.get j := fun hij ↦
      (Finset.pairwise_sort S_vals (· ≤ ·)).rel_get_of_le hij
    have hL0 : ∀ h : 0 < L.length, L[0] = 0 := fun h ↦ by
      obtain ⟨k, _, hk_eq⟩ := List.mem_iff_getElem.mp
        ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self (0 : ℝ) _))
      have hle1 : L[0] ≤ L[k] := hL_mono (Fin.mk_le_mk.mpr (Nat.zero_le k))
      have hle2 : (0 : ℝ) ≤ L[0] := by
        rcases Finset.mem_insert.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h)) with
          heq | hor
        · exact heq.ge
        · rcases Finset.mem_union.mp hor with hu | hv
          · obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp hu; exact hu_eq ▸ (hα'_pos u).le
          · obtain ⟨v, _, hv_eq⟩ := Finset.mem_image.mp hv; exact hv_eq ▸ (hβ'_neg v).le
      linarith
    have hlevel : ∀ t : ℝ,
        ∑ u, P u * (if t < α' u then (1 : ℝ) else 0) ≥
          ∑ v, Q v * (if t < -β' v then (1 : ℝ) else 0) := fun t ↦ by
      let T : Finset U := Finset.univ.filter (fun u ↦ α' u ≤ t)
      let R : Finset V := Finset.univ.filter (fun v ↦ -t ≤ β' v)
      have hNR : Finset.univ.filter (fun v ↦ ∃ u ∈ T, Adj u v) ⊆ R := fun v hv ↦ by
        obtain ⟨u, huT, hadj⟩ := (Finset.mem_filter.mp hv).2
        have hut : α' u ≤ t := (Finset.mem_filter.mp huT).2
        have := hadj_ge u v hadj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, by dsimp [α', β'] at hut ⊢; linarith⟩
      have hTR : ∑ u ∈ T, P u ≤ ∑ v ∈ R, Q v :=
        (hHall T).trans (Finset.sum_le_sum_of_subset_of_nonneg hNR fun v _ _ ↦ hQ_nonneg v)
      have hP_compl : ∑ u, P u * (if t < α' u then (1 : ℝ) else 0) = 1 - ∑ u ∈ T, P u := by
        have h1 : (∑ u : U, P u * (if t < α' u then (1 : ℝ) else 0)) + ∑ u ∈ T, P u = ∑ u, P u := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u ↦ α' u ≤ t) P, add_comm]
          congr 1
          have hfilt : Finset.univ.filter (fun u ↦ ¬ α' u ≤ t) =
              Finset.univ.filter (fun u ↦ t < α' u) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
          rw [hfilt, Finset.sum_filter]
          exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
        linarith
      have hQ_compl : ∑ v, Q v * (if t < -β' v then (1 : ℝ) else 0) = 1 - ∑ v ∈ R, Q v := by
        have h1 : (∑ v : V, Q v * (if t < -β' v then (1 : ℝ) else 0)) + ∑ v ∈ R, Q v =
            ∑ v, Q v := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v ↦ -t ≤ β' v) Q, add_comm]
          congr 1
          have hfilt : Finset.univ.filter (fun v ↦ ¬ -t ≤ β' v) =
              Finset.univ.filter (fun v ↦ t < -β' v) := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
            constructor <;> intro h <;> linarith
          rw [hfilt, Finset.sum_filter]
          exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
        linarith
      linarith
    let lvl : ℕ → ℝ := fun r ↦ if h : r < L.length then L[r] else 0
    have hα_exp := sum_mul_eq_sum_range_level hL_mono hL0 α' P fun u ↦
      (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)))
    have hβ_exp := sum_mul_eq_sum_range_level hL_mono hL0 (fun v ↦ -β' v) Q fun v ↦
      (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)))
    have hstep : ∑ v, (-β' v) * Q v ≤ ∑ u, α' u * P u := by
      rw [hα_exp, hβ_exp]; refine Finset.sum_le_sum fun r hr ↦ ?_
      have hr1_lt : r + 1 < L.length := Nat.add_lt_of_lt_sub (Finset.mem_range.mp hr)
      have hr0_lt : r < L.length := Nat.lt_of_succ_lt hr1_lt
      have hdiff : 0 ≤ lvl (r + 1) - lvl r := by
        simp only [lvl, hr1_lt, hr0_lt, ↓reduceDIte]
        have h1 := hL_mono (i := ⟨r, hr0_lt⟩) (j := ⟨r + 1, hr1_lt⟩) (Nat.le_succ r)
        simp only [List.get_eq_getElem] at h1; linarith
      exact mul_le_mul_of_nonneg_left (hlevel (lvl r)) hdiff
    have hneg_β : ∑ v, (-β' v) * Q v = -(∑ v, β' v * Q v) := by simp [Finset.sum_neg_distrib]
    linarith
  obtain ⟨x, hx⟩ := hex
  refine ⟨fun u v ↦ if h : Adj u v then x ⟨(u, v), h⟩ else 0, ?_, fun u v h ↦ by simp [h], ?_, ?_⟩
  · intro u v; dsimp only; split_ifs with h
    · have h0 := hx (Sum.inl ⟨(u, v), h⟩)
      simp only [Matrix.mulVec, dotProduct, D, d, Matrix.of_apply, ite_mul, neg_one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0; linarith
    · exact le_rfl
  · intro u
    have hle := hx (Sum.inr (Sum.inl (Sum.inl u)))
    have hge := hx (Sum.inr (Sum.inl (Sum.inr u)))
    simp only [Matrix.mulVec, dotProduct, D, d, Matrix.of_apply, ite_mul, one_mul, neg_one_mul,
      zero_mul] at hle hge
    have hneg_sum : (∑ e : E, if e.1.1 = u then -x e else 0) =
        -(∑ e : E, if e.1.1 = u then x e else 0) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
    rw [sum_adj_fst_eq Adj x u] at *; linarith
  · intro v
    have hle := hx (Sum.inr (Sum.inr (Sum.inl v)))
    have hge := hx (Sum.inr (Sum.inr (Sum.inr v)))
    simp only [Matrix.mulVec, dotProduct, D, d, Matrix.of_apply, ite_mul, one_mul, neg_one_mul,
      zero_mul] at hle hge
    have hsum_eq : (∑ u : U, if h : Adj u v then x ⟨(u, v), h⟩ else 0) =
        ∑ e : E, if e.1.2 = v then x e else 0 := by
      rw [sum_adj_fst_eq (fun v' u' ↦ Adj u' v') (fun e ↦ x ⟨(e.1.2, e.1.1), e.2⟩) v]
      refine Fintype.sum_bijective
        (fun e : {p : V × U // Adj p.2 p.1} ↦ (⟨(e.1.2, e.1.1), e.2⟩ : E))
        ⟨fun e₁ e₂ heq ↦ Subtype.ext (Prod.ext (Prod.mk.inj (Subtype.mk.inj heq)).2
          (Prod.mk.inj (Subtype.mk.inj heq)).1),
         fun e ↦ ⟨⟨(e.1.2, e.1.1), e.2⟩, rfl⟩⟩ _ _ (fun _ ↦ rfl)
    have hneg_sum : (∑ e : E, if e.1.2 = v then -x e else 0) =
        -(∑ e : E, if e.1.2 = v then x e else 0) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
    rw [hsum_eq] at *; linarith

/-! ### Theorem 1.5: Noisy `L_{n/(n-1)}` Balls and Ellipsoids -/

private theorem convexCombination_deltaClassical_of_fiber_support {n k l : ℕ}
    (hn : 0 < n) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (I : Fin n → Fin k) (B' : Matrix (Fin k) (Fin l) ℝ)
    (hB'_col : IsColStochastic B')
    (hB'_supp : ∀ i ∉ Finset.univ.image I, ∀ j, B' i j = 0) :
    δ • (Matrix.of fun i (_ : Fin l) ↦
      ((Finset.univ.filter fun m : Fin n ↦ I m = i).card : ℝ) / (n : ℝ)) +
      (1 - δ) • B' ∈ convexHull ℝ (deltaClassicalChannel n δ k l) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let E : Matrix (Fin k) (Fin n) ℝ := Matrix.of fun i m ↦ if I m = i then 1 else 0
  let X_of : (Fin l → Fin n) → Matrix (Fin n) (Fin l) ℝ := fun s ↦
    Matrix.of fun m j ↦ if m = s j then 1 - ((n : ℝ) - 1) * (δ / (n : ℝ)) else δ / (n : ℝ)
  have hEX_mem : ∀ s : Fin l → Fin n, E * X_of s ∈ deltaClassicalChannel n δ k l := fun s ↦ by
    refine ⟨E, X_of s, isZeroOneStochastic_of_map I, ⟨⟨fun m j ↦ ?_, fun j ↦ ?_⟩, s, fun _ _ ↦ rfl⟩,
      rfl⟩
    · dsimp [X_of]; split_ifs
      · have : ((n : ℝ) - 1) * (δ / (n : ℝ)) = δ - δ / (n : ℝ) := by field_simp
        have : 0 ≤ δ / (n : ℝ) := div_nonneg hδ0 hn_pos.le; linarith
      · exact div_nonneg hδ0 hn_pos.le
    · dsimp [X_of]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (s j))]
      simp only [↓reduceIte]
      have h1 : ∀ m ∈ Finset.univ.erase (s j),
          (if m = s j then 1 - ((n : ℝ) - 1) * (δ / (n : ℝ)) else δ / (n : ℝ)) = δ / (n : ℝ) :=
        fun m hm ↦ by simp [(Finset.mem_erase.mp hm).1]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]; ring
  let fiber : Fin k → Finset (Fin n) := fun i ↦ Finset.univ.filter fun m : Fin n ↦ I m = i
  let q : Fin l → Fin n → ℝ := fun j m ↦ B' (I m) j / ((fiber (I m)).card : ℝ)
  have hq_fiber : ∀ j i, (∑ m : Fin n, if I m = i then q j m else 0) = B' i j := fun j i ↦ by
    by_cases hi : i ∈ Finset.univ.image I
    · obtain ⟨m₀, _, rfl⟩ := Finset.mem_image.mp hi
      have hcard_pos : (0 : ℝ) < ((fiber (I m₀)).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, rfl⟩⟩)
      have h1 : (∑ m ∈ fiber (I m₀), q j m) =
          ∑ m ∈ fiber (I m₀), B' (I m₀) j / ((fiber (I m₀)).card : ℝ) :=
        Finset.sum_congr rfl fun m hm ↦ by simp [q, (Finset.mem_filter.mp hm).2]
      rw [← Finset.sum_filter, h1, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
    · exact (Finset.sum_eq_zero fun m _ ↦ by
        have hne : I m ≠ i := fun h ↦ hi (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, h⟩)
        simp [hne]).trans (hB'_supp i hi j).symm
  have hq_sum : ∀ j, ∑ m : Fin n, q j m = 1 := fun j ↦ by
    calc ∑ m : Fin n, q j m = ∑ m : Fin n, ∑ i : Fin k, if I m = i then q j m else 0 :=
          Finset.sum_congr rfl fun m _ ↦ by simp
      _ = ∑ i : Fin k, ∑ m : Fin n, if I m = i then q j m else 0 := Finset.sum_comm
      _ = ∑ i : Fin k, B' i j := Finset.sum_congr rfl fun i _ ↦ hq_fiber j i
      _ = 1 := hB'_col.2 j
  let w : (Fin l → Fin n) → ℝ := fun s ↦ ∏ j : Fin l, q j (s j)
  have hw_nonneg : ∀ s, 0 ≤ w s := fun s ↦ Finset.prod_nonneg fun j _ ↦
    div_nonneg (hB'_col.1 (I (s j)) j) (Nat.cast_nonneg _)
  have hw_sum : ∑ s : Fin l → Fin n, w s = 1 := by dsimp [w]; rw [← Fintype.prod_sum]; simp [hq_sum]
  have hcomb : ∑ s : Fin l → Fin n, w s • (E * X_of s) =
      δ • (Matrix.of fun i (_ : Fin l) ↦ ((fiber i).card : ℝ) / (n : ℝ)) + (1 - δ) • B' := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.of_apply, smul_eq_mul, E, X_of]
    have hEX_entry : ∀ s : Fin l → Fin n,
        (∑ m : Fin n, (if I m = i then (1 : ℝ) else 0) *
          (if m = s j then 1 - ((n : ℝ) - 1) * (δ / (n : ℝ)) else δ / (n : ℝ))) =
          δ * (((fiber i).card : ℝ) / (n : ℝ)) +
            (1 - δ) * (if I (s j) = i then (1 : ℝ) else 0) := fun s ↦ by
      have hterm : ∀ m : Fin n,
          (if I m = i then (1 : ℝ) else 0) *
            (if m = s j then 1 - ((n : ℝ) - 1) * (δ / (n : ℝ)) else δ / (n : ℝ)) =
            (if I m = i then δ / (n : ℝ) else 0) +
              (if m = s j then (if I (s j) = i then 1 - δ else 0) else 0) := fun m ↦ by
        split_ifs with hIm hms hIs <;> subst_vars <;> first | contradiction | (field_simp; ring)
      simp_rw [hterm, Finset.sum_add_distrib]
      have hcard_i : (∑ m : Fin n, if I m = i then δ / (n : ℝ) else 0) =
          δ * (((fiber i).card : ℝ) / (n : ℝ)) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; dsimp [fiber]; ring
      rw [hcard_i]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; split_ifs <;> ring
    simp_rw [hEX_entry, mul_add, Finset.sum_add_distrib]
    have hleft : (∑ s : Fin l → Fin n, w s * (δ * (((fiber i).card : ℝ) / (n : ℝ)))) =
        δ * (((fiber i).card : ℝ) / (n : ℝ)) := by rw [← Finset.sum_mul, hw_sum, one_mul]
    have hright : (∑ s : Fin l → Fin n, w s * ((1 - δ) * (if I (s j) = i then (1 : ℝ) else 0))) =
        (1 - δ) * B' i j := by
      have h1 : ∀ s : Fin l → Fin n,
          w s * ((1 - δ) * (if I (s j) = i then (1 : ℝ) else 0)) =
            (1 - δ) * (∏ j' : Fin l,
              if j' = j then (if I (s j') = i then q j' (s j') else 0) else q j' (s j')) :=
        fun s ↦ by
          dsimp [w]
          rw [← Finset.mul_prod_erase Finset.univ (fun j' ↦ q j' (s j')) (Finset.mem_univ j)]
          conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          simp only [↓reduceIte]
          have herase : ∏ j' ∈ Finset.univ.erase j,
              (if j' = j then (if I (s j') = i then q j' (s j') else 0) else q j' (s j')) =
                ∏ j' ∈ Finset.univ.erase j, q j' (s j') :=
            Finset.prod_congr rfl fun j' hj' ↦ by simp [(Finset.mem_erase.mp hj').1]
          rw [herase]; split_ifs <;> ring
      simp_rw [h1, ← Finset.mul_sum]; congr 1
      have hps := Fintype.prod_sum (fun j' : Fin l ↦ fun m : Fin n ↦
        if j' = j then (if I m = i then q j' m else 0) else q j' m)
      rw [← hps, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]; simp only [↓reduceIte]
      rw [Finset.prod_eq_one (fun j' hj' ↦ by simp [(Finset.mem_erase.mp hj').1, hq_sum j']),
        mul_one, hq_fiber j i]
    rw [hleft, hright]
  rw [← hcomb]
  exact (convex_convexHull ℝ (deltaClassicalChannel n δ k l)).sum_mem
    (fun s _ ↦ hw_nonneg s) hw_sum (fun s _ ↦ subset_convexHull ℝ _ (hEX_mem s))

/-- **Theorem 1.5(1)** (``): for an even positive integer `n` and `0 ≤ δ ≤ 1`, the
`δ`-noisy channel with state space `S = {x ∈ ℝ^d | ‖x‖_{n/(n-1)} ≤ 1}` can be simulated by the
`δ`-noisy classical channel with `n` states. -/
theorem canSimulate_deltaChannel_lpBall {n : ℕ} (hn_even : Even n) (hn_pos : 0 < n)
    (d : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    CanSimulate (deltaChannelOfConvexBody (lpUnitBall d ((n : ℝ) / ((n : ℝ) - 1))) 0 δ)
      (deltaClassicalChannel n δ) := by
  have hn2 : 2 ≤ n := by obtain ⟨k, hk⟩ := hn_even; omega
  set q : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  have hq_pos : 0 < q := by
    dsimp [q]; have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    exact div_pos (by linarith) (by linarith)
  intro k l hk hl A hA
  rcases hA with ⟨e, x, he_nonneg, he_sum, hx_mem, rfl⟩
  let c : Fin k → ℝ := fun i ↦ e i 0
  let v : Fin k → Fin d → ℝ := fun i r ↦ (e i).linear (Pi.single r 1)
  have he_eval : ∀ (i : Fin k) (y : Fin d → ℝ), e i y = c i + ∑ r : Fin d, v i r * y r := by
    intro i y
    have hy : y = ∑ r : Fin d, y r • Pi.single r (1 : ℝ) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    have h1 : e i y = e i (y +ᵥ (0 : Fin d → ℝ)) := by simp
    rw [h1, (e i).map_vadd, vadd_eq_add, add_comm]; congr 1
    conv_lhs => rw [hy]
    rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have he_sum_apply : ∀ y : Fin d → ℝ, ∑ i : Fin k, e i y = 1 := fun y ↦ by
    rw [← affineMap_sum_apply]; exact congrArg (fun g : (Fin d → ℝ) →ᵃ[ℝ] ℝ ↦ g y) he_sum
  have hc_sum : ∑ i : Fin k, c i = 1 := he_sum_apply 0
  have hv_sum : ∀ r : Fin d, ∑ i : Fin k, v i r = 0 := fun r ↦ by
    have h0 := he_sum_apply (Pi.single r 1)
    simp_rw [he_eval] at h0
    have h2 : ∑ i : Fin k, ∑ r' : Fin d, v i r' * (Pi.single (M := fun _ : Fin d ↦ ℝ) r 1) r' =
        ∑ i : Fin k, v i r := Finset.sum_congr rfl fun i _ ↦ by
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_add_distrib, hc_sum, h2] at h0; linarith
  have hv_norm : ∀ i : Fin k,
      0 ≤ c i ∧ (∑ r : Fin d, |v i r| ^ (n : ℝ)) ^ ((n : ℝ)⁻¹) ≤ c i := fun i ↦
    ⟨by simpa [c] using he_nonneg i 0 (zero_mem_lpUnitBall hq_pos),
      norm_le_of_affine_nonneg_on_lpUnitBall hn2 fun y hy ↦ by
        rw [← he_eval i y]; exact he_nonneg i y hy⟩
  let C : Matrix (Fin k) (Fin l) ℝ := Matrix.of fun i _ ↦ c i
  let A' : Matrix (Fin k) (Fin l) ℝ := Matrix.of fun i j ↦ e i (x j)
  have hA_decomp : (Matrix.of fun i j ↦ e i (0 + (1 - δ) • (x j - 0))) =
      δ • C + (1 - δ) • A' := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, C, A',
      sub_zero, zero_add, he_eval, Pi.smul_apply]
    have : ∑ r : Fin d, v i r * ((1 - δ) * x j r) = (1 - δ) * ∑ r : Fin d, v i r * x j r := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [this]; ring
  let f : Fin k → ℝ × (Fin d → ℝ) := fun i ↦ (c i, v i)
  let p : (Fin n → Fin k) → ℝ := fun I ↦ lorentzBracket (fun m ↦ f (I m))
  have hp_nonneg : ∀ I, 0 ≤ p I := fun I ↦
    lorentzBracket_nonneg_of_norm_le hn_pos (fun m ↦ f (I m)) fun m ↦ hv_norm (I m)
  have hf_sum : ∑ i : Fin k, f i = ((1 : ℝ), (0 : Fin d → ℝ)) := by
    ext <;> simp [f, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, hc_sum, hv_sum]
  have hp_sum : ∑ I : Fin n → Fin k, p I = 1 := by
    change ∑ I : Fin n → Fin k, lorentzBracket (fun m ↦ f (I m)) = 1
    rw [← lorentzBracket_sum_all f, hf_sum]; exact lorentzBracket_one hn_pos
  let D : (Fin n → Fin k) → Matrix (Fin k) (Fin l) ℝ := fun I ↦
    Matrix.of fun i _ ↦ ((Finset.univ.filter fun m : Fin n ↦ I m = i).card : ℝ) / (n : ℝ)
  have hsum_D : ∑ I : Fin n → Fin k, p I • D I = C := by
    ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, D, C, Matrix.of_apply]
    exact sum_lorentzBracket_mul_count_div hn2 f hf_sum i
  have hHall_j : ∀ (j : Fin l) (T : Finset (Fin n → Fin k)),
      ∑ I ∈ T, p I ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ∃ I ∈ T, ∃ m, I m = i), A' i j := by
    intro j T
    let R : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ ∃ I ∈ T, ∃ m, I m = i)
    let TR : Finset (Fin n → Fin k) := Finset.univ.filter (fun I ↦ ∀ m, I m ∈ R)
    have hsub : T ⊆ TR := fun I hIT ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ I, fun m ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨I, hIT, m, rfl⟩⟩⟩
    have hsum_TR : ∑ I ∈ TR, p I =
        lorentzBracket (fun _ : Fin n ↦ (∑ i ∈ R, c i, fun r ↦ ∑ i ∈ R, v i r)) := by
      let g : R → ℝ × (Fin d → ℝ) := fun i ↦ f i.1
      have hg_sum : ∑ i : R, g i = (∑ i ∈ R, c i, fun r ↦ ∑ i ∈ R, v i r) := by
        ext
        · simp only [g, f, Prod.fst_sum]; exact Finset.sum_attach R c
        · simp only [g, f, Prod.snd_sum, Finset.sum_apply]
          exact Finset.sum_attach R (fun i ↦ v i _)
      rw [← hg_sum, lorentzBracket_sum_all g]; symm
      refine Finset.sum_nbij (fun (I : Fin n → R) (m : Fin n) ↦ (I m).1)
        (fun I _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m ↦ (I m).2⟩)
        (fun I₁ _ I₂ _ heq ↦ funext fun m ↦ Subtype.ext (congrFun heq m))
        (fun I hI ↦ ⟨fun m ↦ ⟨I m, (Finset.mem_filter.mp hI).2 m⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have heq_sum : ∀ y : Fin d → ℝ,
        (∑ i ∈ R, c i) + ∑ r : Fin d, (∑ i ∈ R, v i r) * y r = ∑ i ∈ R, e i y := fun y ↦ by
      simp_rw [he_eval, Finset.sum_add_distrib, Finset.sum_mul]; congr 1; rw [Finset.sum_comm]
    have hnormR_1 : (∑ r : Fin d, |(∑ i ∈ R, v i r)| ^ (n : ℝ)) ^ ((n : ℝ)⁻¹) ≤ ∑ i ∈ R, c i :=
      norm_le_of_affine_nonneg_on_lpUnitBall hn2 fun y hy ↦ by
        rw [heq_sum]; exact Finset.sum_nonneg fun i _ ↦ he_nonneg i y hy
    have hnormR_2 :
        (∑ r : Fin d, |(∑ i ∈ R, v i r)| ^ (n : ℝ)) ^ ((n : ℝ)⁻¹) ≤ 1 - ∑ i ∈ R, c i := by
      have habs : ∀ r : Fin d, |-(∑ i ∈ R, v i r)| = |∑ i ∈ R, v i r| := fun _ ↦ abs_neg _
      simp_rw [← habs]
      refine norm_le_of_affine_nonneg_on_lpUnitBall hn2 fun y hy ↦ ?_
      have h1 : (1 - ∑ i ∈ R, c i) + ∑ r : Fin d, -(∑ i ∈ R, v i r) * y r = 1 - ∑ i ∈ R, e i y := by
        simp_rw [neg_mul, Finset.sum_neg_distrib]; linarith [heq_sum y]
      have hle1 : ∑ i ∈ R, e i y ≤ ∑ i : Fin k, e i y :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦ he_nonneg i y hy
      linarith [he_sum_apply y]
    calc ∑ I ∈ T, p I ≤ ∑ I ∈ TR, p I :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun I _ _ ↦ hp_nonneg I
      _ = lorentzBracket (fun _ : Fin n ↦ (∑ i ∈ R, c i, fun r ↦ ∑ i ∈ R, v i r)) := hsum_TR
      _ ≤ (∑ i ∈ R, c i) + ∑ r : Fin d, (∑ i ∈ R, v i r) * x j r :=
          lorentzBracket_diag_le_eval hn_even hn_pos (le_min hnormR_1 hnormR_2) (hx_mem j)
      _ = ∑ i ∈ R, A' i j := heq_sum (x j)
  have hcoup : ∀ j : Fin l, ∃ W : (Fin n → Fin k) → Fin k → ℝ,
      (∀ I i, 0 ≤ W I i) ∧ (∀ I i, ¬ (∃ m, I m = i) → W I i = 0) ∧
      (∀ I, ∑ i, W I i = p I) ∧ (∀ i, ∑ I, W I i = A' i j) := fun j ↦
    exists_bipartite_coupling (fun (I : Fin n → Fin k) (i : Fin k) ↦ ∃ m, I m = i)
      hp_sum (fun i ↦ he_nonneg i (x j) (hx_mem j)) (he_sum_apply (x j)) (hHall_j j)
  choose W hW_nonneg hW_supp hW_row hW_col using hcoup
  let B' : (Fin n → Fin k) → Matrix (Fin k) (Fin l) ℝ := fun I ↦ Matrix.of fun i j ↦
    if p I = 0 then (if i = I ⟨0, hn_pos⟩ then 1 else 0) else W j I i / p I
  have hB'_col : ∀ I, IsColStochastic (B' I) := fun I ↦ ⟨fun i j ↦ by
    dsimp [B']; split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact div_nonneg (hW_nonneg j I i) (hp_nonneg I), fun j ↦ by
    dsimp [B']; split_ifs with hp0
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · rw [← Finset.sum_div, hW_row j I, div_self hp0]⟩
  have hB'_supp : ∀ I, ∀ i ∉ Finset.univ.image I, ∀ j, B' I i j = 0 := fun I i hi j ↦ by
    dsimp [B']
    have hno : ¬ ∃ m, I m = i := fun ⟨m, hm⟩ ↦ hi (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hm⟩)
    split_ifs with hp0 heq
    · exfalso; exact hi (Finset.mem_image.mpr ⟨⟨0, hn_pos⟩, Finset.mem_univ _, heq.symm⟩)
    · rfl
    · rw [hW_supp j I i hno, zero_div]
  have hsum_B' : ∑ I : Fin n → Fin k, p I • B' I = A' := by
    ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, B', Matrix.of_apply]
    have hterm : ∀ I : Fin n → Fin k,
        p I * (if p I = 0 then (if i = I ⟨0, hn_pos⟩ then 1 else 0) else W j I i / p I) =
          W j I i := fun I ↦ by
      by_cases hp0 : p I = 0
      · simp only [hp0, ↓reduceIte, zero_mul]
        have hle : W j I i ≤ ∑ i' : Fin k, W j I i' :=
          Finset.single_le_sum (fun i' _ ↦ hW_nonneg j I i') (Finset.mem_univ i)
        linarith [hW_nonneg j I i, hW_row j I]
      · simp only [hp0, ↓reduceIte]; exact mul_div_cancel₀ _ hp0
    simp_rw [hterm, hW_col j i]
  have hA_eq : (Matrix.of fun i j ↦ e i (0 + (1 - δ) • (x j - 0))) =
      ∑ I : Fin n → Fin k, p I • (δ • D I + (1 - δ) • B' I) := by
    rw [hA_decomp]; simp_rw [smul_add, Finset.sum_add_distrib, smul_smul, mul_comm (p _) _,
      ← smul_smul, ← Finset.smul_sum, hsum_D, hsum_B']
  rw [hA_eq]
  exact (convex_convexHull ℝ (deltaClassicalChannel n δ k l)).sum_mem
    (fun I _ ↦ hp_nonneg I) hp_sum
    (fun I _ ↦ convexCombination_deltaClassical_of_fiber_support
      hn_pos hδ0 hδ1 I (B' I) (hB'_col I) (hB'_supp I))

/-- **Theorem 1.5(2)** (``): for an even positive integer `n`, the signalling dimension
of the `L_{n/(n-1)}` unit ball is at most `n`. -/
theorem signDim_lpBall_le {n : ℕ} (hn_even : Even n) (hn_pos : 0 < n) (d : ℕ) :
    signDim (deltaChannelOfConvexBody (lpUnitBall d ((n : ℝ) / ((n : ℝ) - 1))) 0 0) ≤ n := by
  refine signDim_le hn_pos fun k l hk hl A hA ↦ ?_
  rw [← deltaClassicalChannel_zero hk]
  exact canSimulate_deltaChannel_lpBall hn_even hn_pos d le_rfl zero_le_one k l hk hl hA

/-- **Theorem 1.5(3), noisy part** (``): any `δ`-noisy ellipsoid `f '' lpUnitBall r 2`
can be simulated by the `δ`-noisy classical bit `deltaClassicalChannel 2 δ`. -/
theorem canSimulate_deltaChannel_ellipsoid {W : Type*} [AddCommGroup W] [Module ℝ W]
    {r : ℕ} (f : (Fin r → ℝ) →ᵃ[ℝ] W) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    CanSimulate (deltaChannelOfConvexBody (f '' lpUnitBall r 2) (f 0) δ)
      (deltaClassicalChannel 2 δ) := by
  have h2 : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
  refine (canSimulate_deltaChannel_affine_image f (lpUnitBall r 2) 0 δ).trans ?_
  rw [← h2]; exact canSimulate_deltaChannel_lpBall (by decide) (by decide) r hδ0 hδ1

/-- **Theorem 1.5(3), signalling dimension** (``): an ellipsoid `f '' lpUnitBall r 2`
of dimension `r ≥ 1` (with `f` injective) has signalling dimension `2`. -/
theorem signDim_ellipsoid_eq_two {W : Type*} [AddCommGroup W] [Module ℝ W]
    {r : ℕ} (hr : 1 ≤ r) {f : (Fin r → ℝ) →ᵃ[ℝ] W} (hf : Function.Injective f) :
    signDim (deltaChannelOfConvexBody (f '' lpUnitBall r 2) (f 0) 0) = 2 := by
  have hsim2 : CanSimulate (deltaChannelOfConvexBody (f '' lpUnitBall r 2) (f 0) 0)
      (classicalChannel 2) := fun k l hk hl A hA ↦ by
    rw [← deltaClassicalChannel_zero hk]
    exact canSimulate_deltaChannel_ellipsoid f le_rfl zero_le_one k l hk hl hA
  refine le_antisymm (signDim_le (by decide) hsim2) ?_
  refine le_signDim ⟨2, by decide, hsim2⟩ fun m hm_pos hm_lt hsim_m ↦ ?_
  have hm1 : m = 1 := by omega
  subst hm1
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective f.linear
    (LinearMap.ker_eq_bot.mpr ((AffineMap.linear_injective_iff f).mpr hf))
  let i₀ : Fin r := ⟨0, hr⟩
  let u₀ : Fin r → ℝ := Pi.single i₀ 1
  have hu₀_mem : u₀ ∈ lpUnitBall r 2 := by
    rw [mem_lpUnitBall_iff]; simp [u₀, Pi.single_apply, Finset.sum_ite_eq']
  have hneg_u₀_mem : -u₀ ∈ lpUnitBall r 2 := by
    rw [mem_lpUnitBall_iff]; simp [u₀, Pi.single_apply, Finset.sum_ite_eq']
  let φ : W →ₗ[ℝ] ℝ := (LinearMap.proj i₀).comp L
  have hφ_f : ∀ x : Fin r → ℝ, φ (f x - f 0) = x i₀ := fun x ↦ by
    have hfx : f x - f 0 = f.linear x := by
      have h1 : f x = f (x +ᵥ (0 : Fin r → ℝ)) := by simp
      rw [h1, f.map_vadd]; simp [vadd_eq_add]
    rw [hfx]; exact congrFun (congrArg (fun g ↦ g x) hL) i₀
  let e₀ : W →ᵃ[ℝ] ℝ :=
    { toFun := fun w ↦ (1 + φ (w - f 0)) / 2, linear := (1 / 2 : ℝ) • φ
      map_vadd' := fun u w ↦ by
        simp only [vadd_eq_add, add_sub_right_comm, map_add, map_sub, LinearMap.smul_apply,
          smul_eq_mul]; ring }
  let e₁ : W →ᵃ[ℝ] ℝ :=
    { toFun := fun w ↦ (1 - φ (w - f 0)) / 2, linear := -(1 / 2 : ℝ) • φ
      map_vadd' := fun u w ↦ by
        simp only [vadd_eq_add, add_sub_right_comm, map_add, map_sub, LinearMap.smul_apply,
          smul_eq_mul]; ring }
  let e : Fin 2 → W →ᵃ[ℝ] ℝ := ![e₀, e₁]
  let y : Fin 2 → W := ![f (-u₀), f u₀]
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ e i (f 0 + (1 - (0 : ℝ)) • (y j - f 0))
  have hA_mem : A ∈ deltaChannelOfConvexBody (f '' lpUnitBall r 2) (f 0) 0 2 2 := by
    refine ⟨e, y, fun i w hw ↦ ?_, ?_, fun j ↦ ?_, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := hw
      have hx_le : |x i₀| ≤ 1 := by
        have hsq : |x i₀| ^ (2 : ℝ) ≤ 1 :=
          (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            (Finset.mem_univ i₀)).trans hx
        rw [Real.rpow_two] at hsq; nlinarith [abs_nonneg (x i₀)]
      have hbound := abs_le.mp hx_le
      fin_cases i
      · dsimp [e, e₀]; rw [hφ_f x]; linarith
      · dsimp [e, e₁]; rw [hφ_f x]; linarith
    · ext w; simp [e, e₀, e₁, Fin.sum_univ_two]; ring
    · fin_cases j
      · exact ⟨-u₀, hneg_u₀_mem, rfl⟩
      · exact ⟨u₀, hu₀_mem, rfl⟩
  have hanti_le : ∀ B ∈ convexHull ℝ (classicalChannel 1 2 2), B 0 1 + B 1 0 ≤ 1 := by
    refine convexHull_min (s := classicalChannel 1 2 2)
      (t := {B : Matrix (Fin 2) (Fin 2) ℝ | B 0 1 + B 1 0 ≤ 1}) (fun M hM ↦ ?_) ?_
    · obtain ⟨⟨hM_col, _⟩, S, hScard, hSzero⟩ := hM
      simp only [Set.mem_ofPred_eq]
      by_cases h0 : (0 : Fin 2) ∈ S
      · have h1_not : (1 : Fin 2) ∉ S := fun h1 ↦ by
          have hcard2 : 2 ≤ S.card :=
            (Finset.card_le_card
              (Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr h1))).trans' (by simp)
          omega
        rw [hSzero 1 h1_not 0, add_zero]; exact hM_col.le_one 0 1
      · rw [hSzero 0 h0 1, zero_add]; exact hM_col.le_one 1 0
    · intro M₁ h₁ M₂ h₂ a b ha hb hab
      simp only [Set.mem_ofPred_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h₁ h₂ ⊢
      nlinarith
  have hA_val := hanti_le A (hsim_m 2 2 (by decide) (by decide) hA_mem)
  have hA_eval : A 0 1 + A 1 0 = 2 := by
    simp only [A, Matrix.of_apply, sub_zero, one_smul, add_sub_cancel, e, e₀, e₁, y,
      Matrix.cons_val_zero, Matrix.cons_val_one, AffineMap.coe_mk, hφ_f, u₀, Pi.neg_apply,
      Pi.single_eq_same]; norm_num
  linarith

end

end Papers.arxiv_2101_10985
