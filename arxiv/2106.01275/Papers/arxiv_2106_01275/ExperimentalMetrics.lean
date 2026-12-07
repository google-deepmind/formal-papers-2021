module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Switzer, Andreas Stathopoulos, Eloy
   Romero, Jesse Laeuchli, Kostas Orginos, "Probing for the Trace Estimation of a Permuted
   Matrix Inverse Corresponding to a Lattice Displacement", arXiv:2106.01275 (v2),
   https://arxiv.org/abs/2106.01275. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2106_01275.ClearancesAndTiling

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Spin-Color Dilution, Variance Speedups, Clearance Shells, and Normalized Relative Error

This module formalizes the experimental methodology and variance/error metrics of Section 4
(``) of `arXiv:2106.01275v2`:

- **Spin-color dilution (``, Section 4.2)**: Kronecker product
  `spinColorProbingMatrix color = probingMatrix color ⊗ₖ (1 : Matrix (Fin 12) (Fin 12) R)`,
  producing $12m$ probing columns (`card_spinColorProbingCols`), exact outer-product support
  `spinColorProbingMatrix_mul_transpose`, complete intra-site ($a \ne b$) annihilation
  (`spinColorProbing_intraSite_annihilated`) and inter-color annihilation
  (`spinColorProbing_interColor_annihilated`), and exact trace recovery
  (`trace_eq_sum_spinColorProbing`).
- **Variance speedups (``, ``)**:
  `speedupOverHutchinson` and `speedupOverCP` indexed directly by the color codomain sizes $m$,
  $m_0$, $m_p$, positivity and single-color lower bound (`one_le_speedupOverHutchinson_one`), and
  their exact quotient identity `speedupOverCP_eq_div_speedupOverHutchinson`.
- **Uncleared neighbor shells (``)**: punctured displaced distance-$k$ shell
  `torusDispShell`, nonemptiness `torusDispShell_nonempty`, `unclearedDispNeighbors`, and
  `avgUnclearedDispPercent`, proving exact clearance (`= 0`) whenever
  $\|p - p_0\|_{1,\mathrm{tor}} + k \le k_0$ (`avgUnclearedDispPercent_eq_zero_of_clearance`).
- **Normalized relative error (``)**: `normalizedRelError`, non-negativity,
  positive scale invariance $M \mapsto c • M$ (`normalizedRelError_smul`), and speedup identity
  `normalizedRelError_sq_mul_speedup`.

## Main declarations

- `Papers.arxiv_2106_01275.spinColorProbingMatrix`,
  `Papers.arxiv_2106_01275.card_spinColorProbingCols`,
  `Papers.arxiv_2106_01275.spinColorProbing_intraSite_annihilated`,
  `Papers.arxiv_2106_01275.spinColorProbing_interColor_annihilated`,
  `Papers.arxiv_2106_01275.trace_eq_sum_spinColorProbing`
- `Papers.arxiv_2106_01275.speedupOverHutchinson`,
  `Papers.arxiv_2106_01275.speedupOverCP`,
  `Papers.arxiv_2106_01275.speedupOverCP_eq_div_speedupOverHutchinson`
- `Papers.arxiv_2106_01275.torusDispShell`,
  `Papers.arxiv_2106_01275.torusDispShell_nonempty`,
  `Papers.arxiv_2106_01275.unclearedDispNeighbors`,
  `Papers.arxiv_2106_01275.avgUnclearedDispPercent`,
  `Papers.arxiv_2106_01275.avgUnclearedDispPercent_eq_zero_of_clearance`
- `Papers.arxiv_2106_01275.normalizedRelError`,
  `Papers.arxiv_2106_01275.normalizedRelError_smul`,
  `Papers.arxiv_2106_01275.normalizedRelError_sq_mul_speedup`

## Source correspondence

- `Sections/Experiments.tex` (`arXiv:2106.01275v2`):
  Section 4.1–4.2 (spin-color dilution, lines 39–40), `` (lines 47–50),
  `` (lines 78–83), `` (lines 120–128).
- `Tables/ClearanceTable.tex`: `` (lines 1–22).

## Formalization Notes

None.
-/

public section

open scoped Kronecker Matrix
open Combinatorics.Grid SimpleGraph

namespace Papers.arxiv_2106_01275

section SpinColorDilution

/-- Spin-color diluted probing matrix: Kronecker product of the spatial probing matrix
`probingMatrix color` with the $12 \times 12$ spin-color identity. -/
def spinColorProbingMatrix {V R : Type*} {m : ℕ} [NonAssocSemiring R]
    (color : V → Fin m) : Matrix (V × Fin 12) (Fin m × Fin 12) R :=
  probingMatrix color ⊗ₖ (1 : Matrix (Fin 12) (Fin 12) R)

/-- Definitional unfolding of `spinColorProbingMatrix`. -/
lemma spinColorProbingMatrix_def {V R : Type*} {m : ℕ} [NonAssocSemiring R]
    (color : V → Fin m) :
    spinColorProbingMatrix (R := R) color =
      probingMatrix color ⊗ₖ (1 : Matrix (Fin 12) (Fin 12) R) := by rfl

/-- Entry evaluation of `spinColorProbingMatrix`. -/
@[simp, grind =]
lemma spinColorProbingMatrix_apply {V R : Type*} {m : ℕ} [NonAssocSemiring R]
    (color : V → Fin m) (u : V) (a : Fin 12) (j : Fin m) (c : Fin 12) :
    (spinColorProbingMatrix (R := R) color) (u, a) (j, c) =
      probingVec color j u * (if a = c then (1 : R) else 0) := by
  simp [spinColorProbingMatrix_def, Matrix.one_apply]

/-- Spin-color dilution multiplies the number of probing columns (linear solves) by `12`. -/
theorem card_spinColorProbingCols (m : ℕ) :
    Fintype.card (Fin m × Fin 12) = 12 * m := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- Outer-product support of spin-color diluted probing vectors: entry $((u, a), (v, b))$ of
$H_{\mathrm{sc}} H_{\mathrm{sc}}^T$ is $1$ iff $\mathrm{color}(u) = \mathrm{color}(v)$ and $a = b$,
and $0$ otherwise. -/
@[simp, grind =]
lemma spinColorProbingMatrix_mul_transpose {V R : Type*} {m : ℕ} [NonAssocSemiring R]
    (color : V → Fin m) (u v : V) (a b : Fin 12) :
    (spinColorProbingMatrix (R := R) color * (spinColorProbingMatrix (R := R) color)ᵀ)
      (u, a) (v, b) = if color u = color v ∧ a = b then 1 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ j : Fin m,
      (∑ c : Fin 12,
        (spinColorProbingMatrix (R := R) color) (u, a) (j, c) *
        ((spinColorProbingMatrix (R := R) color)ᵀ) (j, c) (v, b)) =
        probingVec color j u * (probingVec color j v * if a = b then 1 else 0) := by
    intro j
    rw [Finset.sum_eq_single a]
    · simp only [Matrix.transpose_apply, spinColorProbingMatrix_apply, ↓reduceIte, mul_one]
      by_cases hab : a = b
      · subst hab; simp
      · have hba : b ≠ a := fun h ↦ hab h.symm
        simp [hab, hba]
    · intro c _ hca
      have hac : a ≠ c := fun h ↦ hca h.symm
      simp [hac]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  simp_rw [hinner]
  rw [Finset.sum_eq_single (color u)]
  · rw [probingVec_apply_eq (R := R) rfl, one_mul]
    by_cases huv : color u = color v <;> by_cases hab : a = b
    · rw [probingVec_apply_eq (R := R) huv.symm, ite_eq_left_iff.2 (fun h ↦ absurd hab h),
        one_mul, ite_eq_left_iff.2 (fun h ↦ absurd ⟨huv, hab⟩ h)]
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hab), mul_zero,
        ite_eq_right_iff.2 (fun h ↦ absurd h.2 hab)]
    · rw [probingVec_apply_ne (R := R) (Ne.symm huv), zero_mul,
        ite_eq_right_iff.2 (fun h ↦ absurd h.1 huv)]
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hab), mul_zero,
        ite_eq_right_iff.2 (fun h ↦ absurd h.2 hab)]
  · intro j _ hj; rw [probingVec_apply_ne (R := R) (Ne.symm hj), zero_mul]
  · intro hm; exact False.elim (hm (Finset.mem_univ (color u)))

/-- Hadamard filter of spin-color diluted probing vectors. -/
@[grind =]
lemma hadamard_spinColorProbingMatrix_mul_transpose {V R : Type*} {m : ℕ} [NonAssocSemiring R]
    (M : Matrix (V × Fin 12) (V × Fin 12) R) (color : V → Fin m) (u v : V) (a b : Fin 12) :
    (M ⊙ (spinColorProbingMatrix (R := R) color *
      (spinColorProbingMatrix (R := R) color)ᵀ)) (u, a) (v, b) =
      if color u = color v ∧ a = b then M (u, a) (v, b) else 0 := by
  rw [Matrix.hadamard_apply, spinColorProbingMatrix_mul_transpose]
  split_ifs <;> simp

/-- Intra-site spin-color annihilation: for every lattice site $u$ and distinct spin-color
indices $a \ne b$, entry $((u, a), (u, b))$ is annihilated by spin-color dilution. -/
theorem spinColorProbing_intraSite_annihilated {V R : Type*} {m : ℕ} [NonAssocSemiring R]
    (M : Matrix (V × Fin 12) (V × Fin 12) R) (color : V → Fin m) (u : V) {a b : Fin 12}
    (hab : a ≠ b) :
    (M ⊙ (spinColorProbingMatrix (R := R) color *
      (spinColorProbingMatrix (R := R) color)ᵀ)) (u, a) (u, b) = 0 := by
  rw [hadamard_spinColorProbingMatrix_mul_transpose,
    ite_eq_right_iff.2 (fun h ↦ absurd h.2 hab)]

/-- Inter-color annihilation under spin-color dilution: whenever $\mathrm{color}(u) \ne
\mathrm{color}(v)$, every spin-color block entry $((u, a), (v, b))$ is annihilated. -/
theorem spinColorProbing_interColor_annihilated {V R : Type*} {m : ℕ} [NonAssocSemiring R]
    (M : Matrix (V × Fin 12) (V × Fin 12) R) (color : V → Fin m) {u v : V}
    (huv : color u ≠ color v) (a b : Fin 12) :
    (M ⊙ (spinColorProbingMatrix (R := R) color *
      (spinColorProbingMatrix (R := R) color)ᵀ)) (u, a) (v, b) = 0 := by
  rw [hadamard_spinColorProbingMatrix_mul_transpose,
    ite_eq_right_iff.2 (fun h ↦ absurd h.1 huv)]

/-- Exact trace recovery via spin-color diluted probing vectors: whenever `color` separates every
nonzero inter-site entry of $M$, summing the $12m$ probing quadratic forms recovers
$\mathrm{Tr}(M)$. -/
theorem trace_eq_sum_spinColorProbing {V R : Type*} {m : ℕ} [Fintype V] [CommSemiring R]
    (M : Matrix (V × Fin 12) (V × Fin 12) R) (color : V → Fin m)
    (hcol : ∀ u v : V, ∀ a b : Fin 12, u ≠ v → M (u, a) (v, b) ≠ 0 → color u ≠ color v) :
    (∑ jc : Fin m × Fin 12,
      dotProduct (fun p ↦ spinColorProbingMatrix (R := R) color p jc)
        (M *ᵥ fun p ↦ spinColorProbingMatrix (R := R) color p jc)) =
      Matrix.trace M := by
  classical
  let col : V × Fin 12 → Fin (m * 12) := fun x ↦ finProdFinEquiv (color x.1, x.2)
  have hcol' : ∀ p q : V × Fin 12, p ≠ q → M p q ≠ 0 → col p ≠ col q := by
    rintro ⟨u, a⟩ ⟨v, b⟩ hpq hM heq
    have hinj := finProdFinEquiv.injective heq
    have h1 : color u = color v := congrArg Prod.fst hinj
    have h2 : a = b := congrArg Prod.snd hinj
    by_cases huv : u = v
    · exact hpq (Prod.ext huv h2)
    · exact hcol u v a b huv hM h1
  have hsum := sum_dotProduct_probingVec M col hcol'
  refine Eq.trans ?_ hsum
  refine Fintype.sum_equiv finProdFinEquiv _ _ fun ⟨j, c⟩ ↦ ?_
  have hvec : (fun p : V × Fin 12 ↦ spinColorProbingMatrix (R := R) color p (j, c)) =
      probingVec (R := R) col (finProdFinEquiv (j, c)) := by
    ext ⟨u, a⟩
    rw [spinColorProbingMatrix_apply, probingVec_def]
    have hiff : col (u, a) = finProdFinEquiv (j, c) ↔ color u = j ∧ a = c :=
      finProdFinEquiv.injective.eq_iff.trans Prod.ext_iff
    by_cases hu : color u = j <;> by_cases ha : a = c
    · rw [probingVec_apply_eq (R := R) (hiff.2 ⟨hu, ha⟩)]
      simp [hu, ha]
    · rw [probingVec_apply_ne (R := R) (fun h ↦ ha (hiff.1 h).2)]
      simp [ha]
    · rw [probingVec_apply_ne (R := R) (fun h ↦ hu (hiff.1 h).1)]
      simp [hu]
    · rw [probingVec_apply_ne (R := R) (fun h ↦ hu (hiff.1 h).1)]
      simp [hu, ha]
  rw [hvec]

end SpinColorDilution

section VarianceSpeedup

/-- Speedup of $m$-color probing over unprobed Hutchinson estimation:
$\frac{v(M)}{m \cdot v(M \odot H H^T)}$. -/
noncomputable def speedupOverHutchinson {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (M : Matrix V V ℝ) (color : V → Fin m) : ℝ :=
  hutchinsonVariance M / ((m : ℝ) * hutchinsonVariance (probedMatrix M color))

/-- Definitional unfolding of `speedupOverHutchinson`. -/
lemma speedupOverHutchinson_def {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (M : Matrix V V ℝ) (color : V → Fin m) :
    speedupOverHutchinson M color =
      hutchinsonVariance M / ((m : ℝ) * hutchinsonVariance (probedMatrix M color)) := by rfl

/-- Speedup of $m_p$-color displacement probing over $m_0$-color classical probing:
$\frac{v(M \odot H_0 H_0^T) \cdot m_0}{v(M \odot H_p H_p^T) \cdot m_p}$. -/
noncomputable def speedupOverCP {V : Type*} [Fintype V] [DecidableEq V] {m₀ mₚ : ℕ}
    (M : Matrix V V ℝ) (color₀ : V → Fin m₀) (colorₚ : V → Fin mₚ) : ℝ :=
  (hutchinsonVariance (probedMatrix M color₀) * (m₀ : ℝ)) /
    (hutchinsonVariance (probedMatrix M colorₚ) * (mₚ : ℝ))

/-- Definitional unfolding of `speedupOverCP`. -/
lemma speedupOverCP_def {V : Type*} [Fintype V] [DecidableEq V] {m₀ mₚ : ℕ}
    (M : Matrix V V ℝ) (color₀ : V → Fin m₀) (colorₚ : V → Fin mₚ) :
    speedupOverCP M color₀ colorₚ =
      (hutchinsonVariance (probedMatrix M color₀) * (m₀ : ℝ)) /
        (hutchinsonVariance (probedMatrix M colorₚ) * (mₚ : ℝ)) := by rfl

/-- Exact quotient identity relating `speedupOverCP` to the ratio of `speedupOverHutchinson`
values. -/
theorem speedupOverCP_eq_div_speedupOverHutchinson {V : Type*} [Fintype V] [DecidableEq V]
    {m₀ mₚ : ℕ} (M : Matrix V V ℝ) (color₀ : V → Fin m₀) (colorₚ : V → Fin mₚ)
    (hvar : hutchinsonVariance M ≠ 0)
    (hvar₀ : hutchinsonVariance (probedMatrix M color₀) ≠ 0)
    (hvarₚ : hutchinsonVariance (probedMatrix M colorₚ) ≠ 0)
    (hm₀ : m₀ ≠ 0) (hmₚ : mₚ ≠ 0) :
    speedupOverCP M color₀ colorₚ =
      speedupOverHutchinson M colorₚ / speedupOverHutchinson M color₀ := by
  rw [speedupOverCP_def, speedupOverHutchinson_def, speedupOverHutchinson_def]
  have hm₀' : (m₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm₀
  have hmₚ' : (mₚ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hmₚ
  field_simp

/-- `speedupOverHutchinson M color` is strictly positive whenever $m > 0$ and the probed residual
variance is positive. -/
theorem speedupOverHutchinson_pos {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (M : Matrix V V ℝ) (color : V → Fin m) (hm : 0 < m)
    (hpos : 0 < hutchinsonVariance (probedMatrix M color)) :
    0 < speedupOverHutchinson M color := by
  rw [speedupOverHutchinson_def]
  have hM : 0 < hutchinsonVariance M :=
    lt_of_lt_of_le hpos (hutchinsonVariance_probedMatrix_le M color)
  exact div_pos hM (mul_pos (Nat.cast_pos.2 hm) hpos)

/-- With a single probing color (`Fin 1`), any positive residual variance gives
`1 ≤ speedupOverHutchinson M color`. -/
theorem one_le_speedupOverHutchinson_one {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (color : V → Fin 1)
    (hpos : 0 < hutchinsonVariance (probedMatrix M color)) :
    1 ≤ speedupOverHutchinson M color := by
  rw [speedupOverHutchinson_def, Nat.cast_one, one_mul, le_div_iff₀ hpos, one_mul]
  exact hutchinsonVariance_probedMatrix_le M color

end VarianceSpeedup

section ClearanceShells

/-- Punctured displaced distance-$k$ shell on $\mathbb{Z}^d_D$: all vertices $y \ne x$ at toroidal
$\ell_1$ distance exactly $k$ from $\{x + p, x - p\}$. -/
def torusDispShell {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)]
    (x p : (i : Fin d) → ZMod (D i)) (k : ℕ) : Finset ((i : Fin d) → ZMod (D i)) :=
  Finset.univ.filter fun y ↦
    y ≠ x ∧ min (torusL1Dist (x + p) y) (torusL1Dist (x - p) y) = k

/-- Definitional unfolding of `torusDispShell`. -/
lemma torusDispShell_def {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)]
    (x p : (i : Fin d) → ZMod (D i)) (k : ℕ) :
    torusDispShell D x p k = Finset.univ.filter fun y ↦
      y ≠ x ∧ min (torusL1Dist (x + p) y) (torusL1Dist (x - p) y) = k := by rfl

/-- Membership characterization for `torusDispShell`. -/
@[simp, grind =]
lemma mem_torusDispShell {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)]
    {x p y : (i : Fin d) → ZMod (D i)} {k : ℕ} :
    y ∈ torusDispShell D x p k ↔
      y ≠ x ∧ min (torusL1Dist (x + p) y) (torusL1Dist (x - p) y) = k := by
  simp [torusDispShell_def]

/-- Nonemptiness of the punctured displaced shell `torusDispShell` on any no-wraparound torus
(`0 < p + k` and `2 * (p + k) < D ⟨0, hd⟩`), ensuring a positive denominator in
`nodeUnclearedDispPercent`. -/
theorem torusDispShell_nonempty {d : ℕ} (hd : 0 < d) (D : Fin d → ℕ) [∀ i, NeZero (D i)]
    (x : (i : Fin d) → ZMod (D i)) {p k : ℕ} (hpk_pos : 0 < p + k)
    (hD0 : 2 * (p + k) < D ⟨0, hd⟩) :
    (torusDispShell D x (torusProj D (dispAxisVec d hd p)) k).Nonempty := by
  let y : (i : Fin d) → ZMod (D i) := x + torusProj D (intAxisPoint d ⟨0, hd⟩ ((p + k : ℕ) : ℤ))
  refine ⟨y, (mem_torusDispShell D).2 ⟨?_, ?_⟩⟩
  · intro heq
    have hproj : torusProj D (intAxisPoint d ⟨0, hd⟩ ((p + k : ℕ) : ℤ)) = torusProj D 0 := by
      rw [map_zero]
      simpa [y] using congrArg (fun v ↦ v - x) heq
    have hlt : ∀ i : Fin d, D i = 0 ∨
        (intAxisPoint d ⟨0, hd⟩ ((p + k : ℕ) : ℤ) i - (0 : Fin d → ℤ) i).natAbs < D i := fun i ↦ by
      right
      by_cases hi : i = ⟨0, hd⟩
      · subst hi
        simp only [intAxisPoint_apply, ↓reduceIte, Pi.zero_apply, sub_zero, Int.natAbs_natCast]
        omega
      · simp only [intAxisPoint_apply, hi, ↓reduceIte, Pi.zero_apply, sub_zero, Int.natAbs_zero]
        exact NeZero.pos (D i)
    have hzero := (torusProj_eq_iff_natAbs_lt hlt).1 hproj
    have h0 := congrArg (fun f : Fin d → ℤ ↦ f ⟨0, hd⟩) hzero
    simp only [intAxisPoint_apply, ↓reduceIte, Pi.zero_apply] at h0
    omega
  · have hplus : torusL1Dist (x + torusProj D (dispAxisVec d hd p)) y = k := by
      dsimp only [y]
      rw [torusL1Dist_add_left, dispAxisVec_def, torusL1Dist_torusProj_eq_of_two_mul_lt]
      · rw [intL1Dist_def]
        have hsub : intAxisPoint d ⟨0, hd⟩ (p : ℤ) - intAxisPoint d ⟨0, hd⟩ ((p + k : ℕ) : ℤ) =
            intAxisPoint d ⟨0, hd⟩ (-(k : ℤ)) := by
          ext i; simp only [Pi.sub_apply, intAxisPoint_apply]; split_ifs <;> omega
        rw [hsub, intL1Norm_intAxisPoint, Int.natAbs_neg, Int.natAbs_natCast]
      · intro i
        right
        by_cases hi : i = ⟨0, hd⟩
        · subst hi
          simp only [intAxisPoint_apply, ↓reduceIte]
          omega
        · simp only [intAxisPoint_apply, hi, ↓reduceIte, sub_zero, Int.natAbs_zero, mul_zero]
          exact NeZero.pos (D i)
    have hminus : k ≤ torusL1Dist (x - torusProj D (dispAxisVec d hd p)) y := by
      have hcoord : (ZMod.valMinAbs
          (((x - torusProj D (dispAxisVec d hd p)) - y) ⟨0, hd⟩)).natAbs ≤
          torusL1Dist (x - torusProj D (dispAxisVec d hd p)) y := by
        rw [torusL1Dist_def]
        exact natAbs_valMinAbs_le_torusL1Norm _ ⟨0, hd⟩
      refine le_trans ?_ hcoord
      have heval : ((x - torusProj D (dispAxisVec d hd p)) - y) ⟨0, hd⟩ =
          -(((2 * p + k : ℕ) : ℤ) : ZMod (D ⟨0, hd⟩)) := by
        simp only [y, Pi.sub_apply, Pi.add_apply, torusProj_apply, dispAxisVec_apply,
          intAxisPoint_apply, ↓reduceIte]
        push_cast
        ring
      rw [heval, ZMod.natAbs_valMinAbs_neg]
      set N : ℕ := D ⟨0, hd⟩
      set m : ℕ := 2 * p + k
      by_cases hm : 2 * m ≤ N
      · have hspec : ZMod.valMinAbs ((m : ℤ) : ZMod N) = (m : ℤ) :=
          (ZMod.valMinAbs_spec ((m : ℤ) : ZMod N) (m : ℤ)).2 ⟨rfl, by constructor <;> omega⟩
        rw [hspec]; omega
      · have hcast : ((m : ℤ) : ZMod N) = (((m : ℤ) - (N : ℤ) : ℤ) : ZMod N) := by simp
        have hspec : ZMod.valMinAbs ((m : ℤ) : ZMod N) = (m : ℤ) - (N : ℤ) :=
          (ZMod.valMinAbs_spec ((m : ℤ) : ZMod N) ((m : ℤ) - (N : ℤ))).2
            ⟨hcast, by constructor <;> omega⟩
        rw [hspec]; omega
    rw [hplus, min_eq_left hminus]

/-- Every vertex in `torusDispShell D x p k` lies in `torusDispNeighborhood D x p k`. -/
lemma torusDispShell_subset_torusDispNeighborhood {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)]
    (x p : (i : Fin d) → ZMod (D i)) (k : ℕ) :
    torusDispShell D x p k ⊆ torusDispNeighborhood D x p k := by
  intro y hy
  rw [mem_torusDispShell] at hy
  rw [mem_torusDispNeighborhood]
  rcases min_cases (torusL1Dist (x + p) y) (torusL1Dist (x - p) y) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- Under the clearance bound $\|p - p_0\|_{1,\mathrm{tor}} + k \le k_0$, the shell
`torusDispShell D x p k` is contained in `torusDispNeighborhood D x p₀ k₀`. -/
theorem torusDispShell_subset_of_l1_le {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)]
    (x p p₀ : (i : Fin d) → ZMod (D i)) {k k₀ : ℕ} (hk : torusL1Dist p p₀ + k ≤ k₀) :
    torusDispShell D x p k ⊆ torusDispNeighborhood D x p₀ k₀ := by
  intro y hy
  rw [mem_torusDispShell] at hy
  have hyN : y ∈ torusDispNeighborhood D x p (k₀ - torusL1Dist p p₀) := by
    rw [mem_torusDispNeighborhood]
    rcases min_cases (torusL1Dist (x + p) y) (torusL1Dist (x - p) y) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hsub := torusDispNeighborhood_add_subset_of_l1_le D x p₀ (p - p₀)
    (by rw [← torusL1Dist_def]) (by omega : torusL1Dist p p₀ ≤ k₀)
  rw [add_sub_cancel] at hsub
  exact hsub hyN

/-- Uncleared distance-$k$ neighbors of vertex $x$ under `color`: vertices in
`torusDispShell D x p k` sharing `color x`. -/
def unclearedDispNeighbors {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)] {m : ℕ}
    (color : ((i : Fin d) → ZMod (D i)) → Fin m)
    (x p : (i : Fin d) → ZMod (D i)) (k : ℕ) : Finset ((i : Fin d) → ZMod (D i)) :=
  (torusDispShell D x p k).filter fun y ↦ color y = color x

/-- Definitional unfolding of `unclearedDispNeighbors`. -/
lemma unclearedDispNeighbors_def {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)] {m : ℕ}
    (color : ((i : Fin d) → ZMod (D i)) → Fin m)
    (x p : (i : Fin d) → ZMod (D i)) (k : ℕ) :
    unclearedDispNeighbors D color x p k =
      (torusDispShell D x p k).filter fun y ↦ color y = color x := by rfl

/-- Per-node percentage of uncleared displaced distance-$k$ neighbors. -/
noncomputable def nodeUnclearedDispPercent {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)] {m : ℕ}
    (color : ((i : Fin d) → ZMod (D i)) → Fin m)
    (x p : (i : Fin d) → ZMod (D i)) (k : ℕ) : ℝ :=
  100 * ((unclearedDispNeighbors D color x p k).card : ℝ) /
    ((torusDispShell D x p k).card : ℝ)

/-- Definitional unfolding of `nodeUnclearedDispPercent`. -/
lemma nodeUnclearedDispPercent_def {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)] {m : ℕ}
    (color : ((i : Fin d) → ZMod (D i)) → Fin m)
    (x p : (i : Fin d) → ZMod (D i)) (k : ℕ) :
    nodeUnclearedDispPercent D color x p k =
      100 * ((unclearedDispNeighbors D color x p k).card : ℝ) /
        ((torusDispShell D x p k).card : ℝ) := by rfl

/-- Lattice-wide average percentage of uncleared distance-$k$ neighbors. -/
noncomputable def avgUnclearedDispPercent {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)] {m : ℕ}
    (color : ((i : Fin d) → ZMod (D i)) → Fin m)
    (p : (i : Fin d) → ZMod (D i)) (k : ℕ) : ℝ :=
  (∑ x : (i : Fin d) → ZMod (D i), nodeUnclearedDispPercent D color x p k) /
    (Fintype.card ((i : Fin d) → ZMod (D i)) : ℝ)

/-- Definitional unfolding of `avgUnclearedDispPercent`. -/
lemma avgUnclearedDispPercent_def {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)] {m : ℕ}
    (color : ((i : Fin d) → ZMod (D i)) → Fin m)
    (p : (i : Fin d) → ZMod (D i)) (k : ℕ) :
    avgUnclearedDispPercent D color p k =
      (∑ x : (i : Fin d) → ZMod (D i), nodeUnclearedDispPercent D color x p k) /
        (Fintype.card ((i : Fin d) → ZMod (D i)) : ℝ) := by rfl

/-- Exact shell clearance: for any proper coloring `c` of `torusDispGraph D p₀ k₀` and any
displacement $p$ and distance $k$ satisfying $\|p - p_0\|_{1,\mathrm{tor}} + k \le k_0$, every node
has zero uncleared neighbors at distance $k$. -/
theorem unclearedDispNeighbors_eq_empty_of_clearance {d : ℕ} (D : Fin d → ℕ)
    [∀ i, NeZero (D i)] (p₀ : (i : Fin d) → ZMod (D i)) (k₀ m : ℕ)
    (c : (torusDispGraph D p₀ k₀).Coloring (Fin m))
    (x p : (i : Fin d) → ZMod (D i)) {k : ℕ} (hk : torusL1Dist p p₀ + k ≤ k₀) :
    unclearedDispNeighbors D c x p k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro y hy
  rw [unclearedDispNeighbors_def, Finset.mem_filter] at hy
  have hne : y ≠ x := (mem_torusDispShell D).1 hy.1 |>.1
  have hyN : y ∈ torusDispNeighborhood D x p₀ k₀ :=
    torusDispShell_subset_of_l1_le D x p p₀ hk hy.1
  exact c.valid ((torusDispGraph_adj D p₀ x y k₀).2 ⟨hne.symm, hyN⟩) hy.2.symm

/-- Exact zero-percentage clearance guarantee: whenever $\|p - p_0\|_{1,\mathrm{tor}} + k \le k_0$,
the average uncleared percentage `avgUnclearedDispPercent D c p k` is identically `0`. -/
theorem avgUnclearedDispPercent_eq_zero_of_clearance {d : ℕ} (D : Fin d → ℕ)
    [∀ i, NeZero (D i)] (p₀ : (i : Fin d) → ZMod (D i)) (k₀ m : ℕ)
    (c : (torusDispGraph D p₀ k₀).Coloring (Fin m))
    (p : (i : Fin d) → ZMod (D i)) {k : ℕ} (hk : torusL1Dist p p₀ + k ≤ k₀) :
    avgUnclearedDispPercent D c p k = 0 := by
  rw [avgUnclearedDispPercent_def]
  have hzero : ∀ x : (i : Fin d) → ZMod (D i), nodeUnclearedDispPercent D c x p k = 0 := by
    intro x
    rw [nodeUnclearedDispPercent_def,
      unclearedDispNeighbors_eq_empty_of_clearance D p₀ k₀ m c x p hk]
    simp
  simp [hzero]

/-- Whenever every distance-$k$ shell is nonempty, `avgUnclearedDispPercent` lies in $[0, 100]$. -/
theorem avgUnclearedDispPercent_nonneg_and_le {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)]
    {m : ℕ} (color : ((i : Fin d) → ZMod (D i)) → Fin m)
    (p : (i : Fin d) → ZMod (D i)) (k : ℕ)
    (hshell : ∀ x, (torusDispShell D x p k).Nonempty) :
    0 ≤ avgUnclearedDispPercent D color p k ∧ avgUnclearedDispPercent D color p k ≤ 100 := by
  have hnode : ∀ x : (i : Fin d) → ZMod (D i),
      0 ≤ nodeUnclearedDispPercent D color x p k ∧
        nodeUnclearedDispPercent D color x p k ≤ 100 := by
    intro x
    rw [nodeUnclearedDispPercent_def]
    have hpos : (0 : ℝ) < ((torusDispShell D x p k).card : ℝ) :=
      Nat.cast_pos.2 (hshell x).card_pos
    refine ⟨div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hpos.le, ?_⟩
    rw [div_le_iff₀ hpos]
    have hle : (unclearedDispNeighbors D color x p k).card ≤ (torusDispShell D x p k).card :=
      Finset.card_filter_le _ _
    have hle' : ((unclearedDispNeighbors D color x p k).card : ℝ) ≤
        ((torusDispShell D x p k).card : ℝ) := Nat.cast_le.2 hle
    linarith
  have hNpos : (0 : ℝ) < (Fintype.card ((i : Fin d) → ZMod (D i)) : ℝ) :=
    Nat.cast_pos.2 Fintype.card_pos
  rw [avgUnclearedDispPercent_def]
  refine ⟨div_nonneg (Finset.sum_nonneg fun x _ ↦ (hnode x).1) hNpos.le, ?_⟩
  rw [div_le_iff₀ hNpos]
  calc
    (∑ x : (i : Fin d) → ZMod (D i), nodeUnclearedDispPercent D color x p k)
      ≤ ∑ _x : (i : Fin d) → ZMod (D i), (100 : ℝ) :=
        Finset.sum_le_sum fun x _ ↦ (hnode x).2
    _ = 100 * (Fintype.card ((i : Fin d) → ZMod (D i)) : ℝ) := by
        simp [mul_comm]

end ClearanceShells

section NormalizedRelativeError

/-- Normalized relative error metric
$\frac{\sqrt{v(M \odot H_p H_p^T) \cdot \frac{m_p}{M_{\max}}}}{\mathrm{Tr}(M)}$. -/
noncomputable def normalizedRelError {V : Type*} [Fintype V] [DecidableEq V] {mₚ : ℕ}
    (M : Matrix V V ℝ) (color : V → Fin mₚ) (M_max : ℕ) : ℝ :=
  Real.sqrt (hutchinsonVariance (probedMatrix M color) * (mₚ : ℝ) / (M_max : ℝ)) /
    Matrix.trace M

/-- Definitional unfolding of `normalizedRelError`. -/
lemma normalizedRelError_def {V : Type*} [Fintype V] [DecidableEq V] {mₚ : ℕ}
    (M : Matrix V V ℝ) (color : V → Fin mₚ) (M_max : ℕ) :
    normalizedRelError M color M_max =
      Real.sqrt (hutchinsonVariance (probedMatrix M color) * (mₚ : ℝ) / (M_max : ℝ)) /
        Matrix.trace M := by rfl

/-- `normalizedRelError` is strictly positive whenever $m_p > 0$, $M_{\max} > 0$, the probed
residual variance is positive, and $\mathrm{Tr}(M) > 0$. -/
theorem normalizedRelError_pos {V : Type*} [Fintype V] [DecidableEq V] {mₚ : ℕ}
    (M : Matrix V V ℝ) (color : V → Fin mₚ) {M_max : ℕ} (hm : 0 < mₚ) (hMmax : 0 < M_max)
    (hvar : 0 < hutchinsonVariance (probedMatrix M color)) (htr : 0 < Matrix.trace M) :
    0 < normalizedRelError M color M_max := by
  rw [normalizedRelError_def]
  exact div_pos (Real.sqrt_pos.2 (div_pos (mul_pos hvar (Nat.cast_pos.2 hm))
    (Nat.cast_pos.2 hMmax))) htr

/-- Positive scale invariance of `normalizedRelError`: for $c > 0$ and $\mathrm{Tr}(M) \ne 0$,
rescaling $M \mapsto c • M$ leaves `normalizedRelError` unchanged, normalizing trace magnitudes
across different displacements. -/
theorem normalizedRelError_smul {V : Type*} [Fintype V] [DecidableEq V] {mₚ : ℕ}
    {c : ℝ} (hc : 0 < c) (M : Matrix V V ℝ) (color : V → Fin mₚ) (M_max : ℕ)
    (htr : Matrix.trace M ≠ 0) :
    normalizedRelError (c • M) color M_max = normalizedRelError M color M_max := by
  rw [normalizedRelError_def, normalizedRelError_def, probedMatrix_smul,
    hutchinsonVariance_smul, Matrix.trace_smul, smul_eq_mul]
  have harg : c ^ 2 * hutchinsonVariance (probedMatrix M color) * (mₚ : ℝ) / (M_max : ℝ) =
      c ^ 2 * (hutchinsonVariance (probedMatrix M color) * (mₚ : ℝ) / (M_max : ℝ)) := by
    ring
  rw [harg, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hcne : c ≠ 0 := hc.ne'
  field_simp

/-- Relation between `normalizedRelError` and `speedupOverHutchinson`:
$\mathrm{NormRE}(M, p)^2 \cdot M_{\max} \cdot \mathrm{Speedup}(M, p) =
\frac{v(M)}{\mathrm{Tr}(M)^2}$. -/
theorem normalizedRelError_sq_mul_speedup {V : Type*} [Fintype V] [DecidableEq V] {mₚ : ℕ}
    (M : Matrix V V ℝ) (color : V → Fin mₚ) (M_max : ℕ)
    (htr : Matrix.trace M ≠ 0) (hvar : hutchinsonVariance (probedMatrix M color) ≠ 0)
    (hmp : mₚ ≠ 0) (hMmax : M_max ≠ 0) :
    normalizedRelError M color M_max ^ 2 * (M_max : ℝ) * speedupOverHutchinson M color =
      hutchinsonVariance M / Matrix.trace M ^ 2 := by
  rw [normalizedRelError_def, speedupOverHutchinson_def, div_pow]
  have hnonneg : 0 ≤ hutchinsonVariance (probedMatrix M color) * (mₚ : ℝ) / (M_max : ℝ) :=
    div_nonneg (mul_nonneg (hutchinsonVariance_nonneg (probedMatrix M color))
      (Nat.cast_nonneg mₚ)) (Nat.cast_nonneg M_max)
  rw [Real.sq_sqrt hnonneg]
  have hmp' : (mₚ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hmp
  have hMmax' : (M_max : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hMmax
  field_simp

end NormalizedRelativeError

end Papers.arxiv_2106_01275
