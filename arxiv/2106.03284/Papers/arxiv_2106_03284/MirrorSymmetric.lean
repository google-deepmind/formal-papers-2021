module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Exactly solvable discrete time
   birth and death processes", arXiv:2106.03284, https://arxiv.org/abs/2106.03284, DOI:
   https://doi.org/10.1063/5.0079228. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03284.KrawtchoukHahn
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Mirror-Symmetric Birth-and-Death Processes, Dual Systems, and Remarks

Formalization under standard Lean axioms of Section 6 (`Mirror symmetric Birth and Death`,
`main.tex:1451–1636`), Section 6.1 (`Dual systems`, `main.tex:1638–1652`), and Section 7
(`Comments`, `main.tex:1654–1661`) of Ryu Sasaki,
*Exactly solvable discrete time birth and death processes*, `arXiv:2106.03284v1`:

1. **Anti-diagonal matrix `J` (`\eqref{Jdef}`) and general mirror symmetry (`\eqref{lrsym1}`–
   `\eqref{lrsym2}`)**: involution `J^2 = 1`, `Jᵀ = J`, `IsColStochasticMatrix J`, symmetry
   `IsMirrorSymmetricRates`, `\phi_0(N - x) = \phi_0(x)`, commutation of `J` with `L_{BD}`,
   `\widetilde{\mathcal H}`, and `L`, and general eigenvector parity dichotomy via
   `eq_of_finDiffMatrix_mulVec_eq`.
2. **Symmetric Krawtchouk (`p = 1 / 2`, `\eqref{mirkra}`) and Symmetric Hahn (`a = b`,
   `\eqref{mirhah}`)**: terminating Pfaff (`₂F₁`) and `${}_3F_2(1)` transformations, exact rates
   and norms, and parity reflections `\check P_n(N - x) = (-1)^n \check P_n(x)`.
3. **Mirror and symmetrized operators (`L_{BD}^M`, `L^M`, `L^S`)**: non-negative-semidefiniteness
   of `L_{BD}^M = L_{BD} J` (`1 ≤ N`), stochasticity and spectrum of `L^M = L J`, and stochasticity,
   odd-mode annihilation (`κ_S(2n + 1) = 0`), even-mode IVP/transition expansion (`1 ≤ ℓ`,
   `\eqref{dtbdsol2S}`), and one-step erasure of antisymmetric parts (`L^S P^{AS} = 0`) for
   `L^S = (1 / 2) • (L + L^M)`.
4. **Dual systems (`§6.1`), Section 7 remarks, and witnesses**: rate reversal `(B^d, D^d)`,
   `J`-conjugation of `L_{BD}`, `L`, `\widetilde{\mathcal H}`, eigensystem transfer
   (`finBD_dual_eigenvector_transfer`), and `N = 2` Krawtchouk and Hahn concrete witnesses.

## Source correspondence and errata

`main.tex`, Sections 6 (`1451–1636`), 6.1 (`1638–1652`), and 7
(`1654–1661`). Errata: None (at `ℓ = 0`, `0 ^ 0 = 1` in `κ_S(2n+1)^ℓ` explains why
`\eqref{dtbdsol2S}` restricts to `1 ≤ ℓ`).
-/

public section

namespace Papers.arxiv_2106_03284

open Filter Finset Polynomial
open scoped BigOperators Matrix Topology

/-! ### 1. Anti-diagonal reflection matrix `J` (`\eqref{Jdef}`, `lines 1547–1549`) -/

section AntiDiagJ

/-- Anti-diagonal reflection matrix `J` on `Fin (N + 1)`: `J x y = 1` if `x + y = N`, else `0`. -/
def finAntiDiagJ (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun x y ↦ if (x : ℕ) + (y : ℕ) = N then 1 else 0

lemma finAntiDiagJ_def (N : ℕ) :
    finAntiDiagJ N =
      Matrix.of fun (x y : Fin (N + 1)) ↦ if (x : ℕ) + (y : ℕ) = N then 1 else 0 := by rfl

@[simp, grind =]
lemma finAntiDiagJ_apply (N : ℕ) (x y : Fin (N + 1)) :
    finAntiDiagJ N x y = if (x : ℕ) + (y : ℕ) = N then 1 else 0 := by rfl

private lemma add_val_eq_iff_eq_rev {N : ℕ} (x y : Fin (N + 1)) :
    (x : ℕ) + (y : ℕ) = N ↔ y = x.rev := by
  rw [Fin.ext_iff, Fin.val_rev]; have hx := x.isLt; have hy := y.isLt; omega

private lemma add_val_eq_iff_rev_eq {N : ℕ} (x y : Fin (N + 1)) :
    (x : ℕ) + (y : ℕ) = N ↔ x = y.rev := by
  rw [Fin.ext_iff, Fin.val_rev]; have hx := x.isLt; have hy := y.isLt; omega

lemma finAntiDiagJ_apply_eq_ite_rev (N : ℕ) (x y : Fin (N + 1)) :
    finAntiDiagJ N x y = if y = x.rev then 1 else 0 := by
  simp only [finAntiDiagJ_apply, add_val_eq_iff_eq_rev]

@[simp, grind =]
theorem finAntiDiagJ_mulVec (N : ℕ) (v : Fin (N + 1) → ℝ) (x : Fin (N + 1)) :
    (finAntiDiagJ N).mulVec v x = v x.rev := by
  rw [Matrix.mulVec, dotProduct]
  simp_rw [finAntiDiagJ_apply_eq_ite_rev]
  simp

lemma finAntiDiagJ_mulVec_apply (N : ℕ) (v : Fin (N + 1) → ℝ) (x : Fin (N + 1)) :
    (finAntiDiagJ N).mulVec v x = v ⟨N - (x : ℕ), by omega⟩ := by
  rw [finAntiDiagJ_mulVec]
  exact congrArg v (Fin.ext (by have := x.isLt; dsimp [Fin.rev]; omega))

@[simp, grind =]
theorem finAntiDiagJ_transpose (N : ℕ) : (finAntiDiagJ N)ᵀ = finAntiDiagJ N := by
  ext x y; simp [finAntiDiagJ_apply, add_comm]

@[simp, grind =]
theorem finAntiDiagJ_mul_self (N : ℕ) : finAntiDiagJ N * finAntiDiagJ N = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [finAntiDiagJ_apply_eq_ite_rev]
  rw [sum_eq_single x.rev]
  · simp [Fin.rev_rev, eq_comm]
  · intro z _ hne; simp [hne]
  · simp

theorem finAntiDiagJ_mul_apply {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (x y : Fin (N + 1)) : (finAntiDiagJ N * M) x y = M x.rev y := by
  rw [Matrix.mul_apply]; simp_rw [finAntiDiagJ_apply_eq_ite_rev]; simp

theorem mul_finAntiDiagJ_apply {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (x y : Fin (N + 1)) : (M * finAntiDiagJ N) x y = M x y.rev := by
  rw [Matrix.mul_apply]; simp_rw [finAntiDiagJ_apply, add_val_eq_iff_rev_eq]; simp

theorem finAntiDiagJ_mul_mul_finAntiDiagJ_apply {N : ℕ}
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (x y : Fin (N + 1)) :
    (finAntiDiagJ N * M * finAntiDiagJ N) x y = M x.rev y.rev := by
  rw [mul_finAntiDiagJ_apply, finAntiDiagJ_mul_apply]

/-- `finAntiDiagJ N` is column-stochastic. -/
theorem finAntiDiagJ_isColStochasticMatrix (N : ℕ) : IsColStochasticMatrix (finAntiDiagJ N) := by
  refine isColStochasticMatrix_iff.mpr ⟨fun x y ↦ ?_, fun y ↦ ?_⟩
  · rw [finAntiDiagJ_apply]; split_ifs <;> norm_num
  · simp_rw [finAntiDiagJ_apply, add_val_eq_iff_rev_eq]; simp

end AntiDiagJ

/-! ### 2. General mirror-symmetric BD rates and parity dichotomy (`lines 1457–1464`) -/

section MirrorSymmetricRates

variable {N : ℕ} {B D Bbar Dbar : ℕ → ℝ}

/-- Mirror symmetry of birth and death rates on `{0, ..., N}` (`\eqref{lrsym1}`). -/
def IsMirrorSymmetricRates (N : ℕ) (B D : ℕ → ℝ) : Prop :=
  ∀ x ≤ N, D (N - x) = B x ∧ B (N - x) = D x

lemma isMirrorSymmetricRates_def (N : ℕ) (B D : ℕ → ℝ) :
    IsMirrorSymmetricRates N B D = (∀ x ≤ N, D (N - x) = B x ∧ B (N - x) = D x) := by rfl

@[grind =]
lemma isMirrorSymmetricRates_iff :
    IsMirrorSymmetricRates N B D ↔ ∀ x ≤ N, D (N - x) = B x ∧ B (N - x) = D x := by rfl

lemma IsMirrorSymmetricRates.D_sub (h : IsMirrorSymmetricRates N B D) {x : ℕ} (hx : x ≤ N) :
    D (N - x) = B x := (h x hx).1

lemma IsMirrorSymmetricRates.B_sub (h : IsMirrorSymmetricRates N B D) {x : ℕ} (hx : x ≤ N) :
    B (N - x) = D x := (h x hx).2

lemma IsMirrorSymmetricRates.mul_left (h : IsMirrorSymmetricRates N B D) (c : ℝ) :
    IsMirrorSymmetricRates N (fun x ↦ c * B x) (fun x ↦ c * D x) := fun x hx ↦
  ⟨by dsimp only; rw [h.D_sub hx], by dsimp only; rw [h.B_sub hx]⟩

/-- Ground-state weight symmetry `\phi_0(N - x)^2 = \phi_0(x)^2` under mirror symmetry
(`\eqref{lrsym2}`). -/
theorem IsMirrorSymmetricRates.finPhi0Sq_rev (hBD : IsFinContBDRates N B D)
    (hm : IsMirrorSymmetricRates N B D) {x : ℕ} (hx : x ≤ N) :
    (finPhi0 B D (N - x)) ^ 2 = (finPhi0 B D x) ^ 2 := by
  rw [hBD.finPhi0_sq (Nat.sub_le N x), hBD.finPhi0_sq hx]
  have htot : (∏ y ∈ range N, (B y / D (y + 1))) = 1 := by
    rw [prod_div_distrib]
    have hnum : ∏ y ∈ range N, B y = ∏ y ∈ range N, D (y + 1) := by
      rw [← prod_range_reflect B N]
      refine prod_congr rfl fun y hy ↦ ?_
      have hyN : y < N := mem_range.mp hy
      have hsub : N - 1 - y = N - (y + 1) := by omega
      rw [hsub, hm.B_sub hyN]
    rw [hnum, div_self]
    exact prod_ne_zero_iff.mpr fun y hy ↦
      (hBD.D_pos (Nat.succ_pos y) (mem_range.mp hy)).ne'
  have hsplit : (∏ y ∈ range N, (B y / D (y + 1))) =
      (∏ y ∈ range x, (B y / D (y + 1))) *
        ∏ y ∈ range (N - x), (B (x + y) / D (x + y + 1)) := by
    have hxN : x + (N - x) = N := Nat.add_sub_of_le hx
    nth_rw 1 [← hxN]
    exact prod_range_add (fun y ↦ B y / D (y + 1)) x (N - x)
  have htail : (∏ y ∈ range (N - x), (B (x + y) / D (x + y + 1))) =
      (∏ z ∈ range (N - x), (B z / D (z + 1)))⁻¹ := by
    rw [← prod_inv_distrib, ← prod_range_reflect (fun y ↦ B (x + y) / D (x + y + 1)) (N - x)]
    refine prod_congr rfl fun z hz ↦ ?_
    have hzNx : z < N - x := mem_range.mp hz
    have h1 : x + (N - x - 1 - z) = N - (z + 1) := by omega
    have h2 : N - (z + 1) + 1 = N - z := by omega
    rw [h1, h2, hm.B_sub (by omega), hm.D_sub (by omega), inv_div]
  rw [htot, htail] at hsplit
  exact inv_injective (eq_inv_of_mul_eq_one_right hsplit.symm)

/-- Ground-state symmetry `\phi_0(N - x) = \phi_0(x)` under mirror symmetry. -/
theorem IsMirrorSymmetricRates.finPhi0_rev (hBD : IsFinContBDRates N B D)
    (hm : IsMirrorSymmetricRates N B D) {x : ℕ} (hx : x ≤ N) :
    finPhi0 B D (N - x) = finPhi0 B D x := by
  have h1 : 0 ≤ finPhi0 B D (N - x) := by rw [finPhi0_apply]; exact Real.sqrt_nonneg _
  have h2 : 0 ≤ finPhi0 B D x := by rw [finPhi0_apply]; exact Real.sqrt_nonneg _
  exact (sq_eq_sq₀ h1 h2).mp (hm.finPhi0Sq_rev hBD hx)

theorem IsMirrorSymmetricRates.finStationaryDist_rev (hBD : IsFinContBDRates N B D)
    (hm : IsMirrorSymmetricRates N B D) (x : Fin (N + 1)) :
    finStationaryDist N B D x.rev = finStationaryDist N B D x := by
  rw [finStationaryDist_apply, finStationaryDist_apply, Fin.val_rev,
    show N + 1 - ((x : ℕ) + 1) = N - (x : ℕ) by omega,
    hm.finPhi0Sq_rev hBD (Nat.le_of_lt_succ x.isLt)]

private lemma finContBDMatrix_conj_J_raw (N : ℕ) (B D : ℕ → ℝ) :
    finAntiDiagJ N * finContBDMatrix N B D * finAntiDiagJ N =
      finContBDMatrix N (fun x ↦ D (N - x)) (fun x ↦ B (N - x)) := by
  ext x y
  rw [finAntiDiagJ_mul_mul_finAntiDiagJ_apply, finContBDMatrix_apply, finContBDMatrix_apply,
    Fin.val_rev, Fin.val_rev]
  have hx := x.isLt; have hy := y.isLt
  rw [show N + 1 - ((x : ℕ) + 1) = N - (x : ℕ) by omega,
    show N + 1 - ((y : ℕ) + 1) = N - (y : ℕ) by omega]
  split_ifs <;> first | omega | ring

private lemma finDiscreteBDMatrix_conj_J_raw (N : ℕ) (Bbar Dbar : ℕ → ℝ) :
    finAntiDiagJ N * finDiscreteBDMatrix N Bbar Dbar * finAntiDiagJ N =
      finDiscreteBDMatrix N (fun x ↦ Dbar (N - x)) (fun x ↦ Bbar (N - x)) := by
  ext x y
  rw [finAntiDiagJ_mul_mul_finAntiDiagJ_apply, finDiscreteBDMatrix_apply,
    finDiscreteBDMatrix_apply, Fin.val_rev, Fin.val_rev]
  have hx := x.isLt; have hy := y.isLt
  rw [show N + 1 - ((x : ℕ) + 1) = N - (x : ℕ) by omega,
    show N + 1 - ((y : ℕ) + 1) = N - (y : ℕ) by omega]
  split_ifs <;> first | omega | ring

/-- Commutation `J * L_{BD} = L_{BD} * J` under mirror symmetry. -/
theorem IsMirrorSymmetricRates.finAntiDiagJ_mul_finContBDMatrix
    (hm : IsMirrorSymmetricRates N B D) :
    finAntiDiagJ N * finContBDMatrix N B D = finContBDMatrix N B D * finAntiDiagJ N := by
  have hconj : finAntiDiagJ N * finContBDMatrix N B D * finAntiDiagJ N =
      finContBDMatrix N B D := by
    rw [finContBDMatrix_conj_J_raw]
    ext x y; rw [finContBDMatrix_apply, finContBDMatrix_apply]
    have hy : (y : ℕ) ≤ N := Nat.le_of_lt_succ y.isLt
    simp only [hm.D_sub hy, hm.B_sub hy]
  calc finAntiDiagJ N * finContBDMatrix N B D
      = (finAntiDiagJ N * finContBDMatrix N B D) * (finAntiDiagJ N * finAntiDiagJ N) := by
        rw [finAntiDiagJ_mul_self, Matrix.mul_one]
    _ = (finAntiDiagJ N * finContBDMatrix N B D * finAntiDiagJ N) * finAntiDiagJ N := by
        rw [← Matrix.mul_assoc]
    _ = finContBDMatrix N B D * finAntiDiagJ N := by rw [hconj]

/-- Commutation `J * \widetilde{\mathcal H} = \widetilde{\mathcal H} * J` under mirror symmetry.
-/
theorem IsMirrorSymmetricRates.finAntiDiagJ_mul_finDiffMatrix (hm : IsMirrorSymmetricRates N B D) :
    finAntiDiagJ N * finDiffMatrix N B D = finDiffMatrix N B D * finAntiDiagJ N := by
  rw [finDiffMatrix_eq_neg_transpose, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
  have h := congrArg Matrix.transpose hm.finAntiDiagJ_mul_finContBDMatrix
  rw [Matrix.transpose_mul, Matrix.transpose_mul, finAntiDiagJ_transpose] at h
  exact h.symm

/-- Commutation `J * L = L * J` for discrete-time rates under mirror symmetry. -/
theorem IsMirrorSymmetricRates.finAntiDiagJ_mul_finDiscreteBDMatrix
    (hm : IsMirrorSymmetricRates N Bbar Dbar) :
    finAntiDiagJ N * finDiscreteBDMatrix N Bbar Dbar =
      finDiscreteBDMatrix N Bbar Dbar * finAntiDiagJ N := by
  have hconj : finAntiDiagJ N * finDiscreteBDMatrix N Bbar Dbar * finAntiDiagJ N =
      finDiscreteBDMatrix N Bbar Dbar := by
    rw [finDiscreteBDMatrix_conj_J_raw]
    ext x y; rw [finDiscreteBDMatrix_apply, finDiscreteBDMatrix_apply]
    have hy : (y : ℕ) ≤ N := Nat.le_of_lt_succ y.isLt
    simp only [hm.D_sub hy, hm.B_sub hy]
  calc finAntiDiagJ N * finDiscreteBDMatrix N Bbar Dbar
      = (finAntiDiagJ N * finDiscreteBDMatrix N Bbar Dbar) *
          (finAntiDiagJ N * finAntiDiagJ N) := by rw [finAntiDiagJ_mul_self, Matrix.mul_one]
    _ = (finAntiDiagJ N * finDiscreteBDMatrix N Bbar Dbar * finAntiDiagJ N) *
          finAntiDiagJ N := by rw [← Matrix.mul_assoc]
    _ = finDiscreteBDMatrix N Bbar Dbar * finAntiDiagJ N := by rw [hconj]

theorem IsMirrorSymmetricRates.finAntiDiagJ_mul_finDiscreteBDMatrix_mul
    (hm : IsMirrorSymmetricRates N B D) (t_S : ℝ) :
    finAntiDiagJ N * finDiscreteBDMatrix N (fun x ↦ t_S * B x) (fun x ↦ t_S * D x) =
      finDiscreteBDMatrix N (fun x ↦ t_S * B x) (fun x ↦ t_S * D x) * finAntiDiagJ N :=
  (hm.mul_left t_S).finAntiDiagJ_mul_finDiscreteBDMatrix

/-- General parity dichotomy for any eigenvector of `finDiffMatrix` under mirror symmetry, proved
via uniqueness of 0-normalized eigenvectors `eq_of_finDiffMatrix_mulVec_eq`. -/
theorem IsMirrorSymmetricRates.finDiffMatrix_eigenvector_parity_dichotomy
    (hBD : IsFinContBDRates N B D) (hm : IsMirrorSymmetricRates N B D)
    {v : Fin (N + 1) → ℝ} {E : ℝ} (heig : (finDiffMatrix N B D).mulVec v = E • v) :
    (∀ x : Fin (N + 1), v ⟨N - (x : ℕ), by omega⟩ = v x) ∨
      (∀ x : Fin (N + 1), v ⟨N - (x : ℕ), by omega⟩ = -v x) := by
  let w : Fin (N + 1) → ℝ := (finAntiDiagJ N).mulVec v
  have hwe : (finDiffMatrix N B D).mulVec w = E • w := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, ← hm.finAntiDiagJ_mul_finDiffMatrix, ← Matrix.mulVec_mulVec, heig,
      Matrix.mulVec_smul]
  rcases eq_or_ne (v 0) 0 with hv0 | hv0
  · obtain rfl : v = 0 := eq_zero_of_finDiffMatrix_mulVec_eq hBD heig hv0
    exact Or.inl fun _ ↦ rfl
  · let c : ℝ := w 0 / v 0
    have hc0 : (c • v) 0 = w 0 := by
      simp [c, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hv0]
    have hw_eq : w = c • v := eq_of_finDiffMatrix_mulVec_eq hBD hwe
      (by rw [Matrix.mulVec_smul, heig, smul_comm]) hc0.symm
    have hv_sq : v = (c ^ 2) • v := by
      calc v = (finAntiDiagJ N).mulVec ((finAntiDiagJ N).mulVec v) := by
              rw [Matrix.mulVec_mulVec, finAntiDiagJ_mul_self, Matrix.one_mulVec]
        _ = (finAntiDiagJ N).mulVec (c • v) := by rw [← hw_eq]
        _ = c • w := by rw [Matrix.mulVec_smul]
        _ = c • (c • v) := by rw [hw_eq]
        _ = (c ^ 2) • v := by rw [smul_smul, sq]
    have hsq1 : c ^ 2 = 1 := by
      have h0 := congr_fun hv_sq 0
      simp only [Pi.smul_apply, smul_eq_mul] at h0
      exact mul_right_cancel₀ hv0 (by linear_combination -h0)
    rcases sq_eq_one_iff.mp hsq1 with hc | hc
    · refine Or.inl fun x ↦ ?_
      have hx := congr_fun hw_eq x
      rw [hc, one_smul] at hx
      simpa only [w, finAntiDiagJ_mulVec_apply] using hx
    · refine Or.inr fun x ↦ ?_
      have hx := congr_fun hw_eq x
      rw [hc, neg_one_smul] at hx
      simpa only [w, finAntiDiagJ_mulVec_apply, Pi.neg_apply] using hx

/-- Action of `J` on any parity-symmetric eigenpolynomial `P n` (`\eqref{Jdef}`). -/
theorem finAntiDiagJ_mulVec_of_parity (N : ℕ) (P : ℕ → ℕ → ℝ) (n : ℕ)
    (hpar : ∀ x ≤ N, P n (N - x) = (-1 : ℝ) ^ n * P n x) :
    (finAntiDiagJ N).mulVec (fun y : Fin (N + 1) ↦ P n y) =
      (-1 : ℝ) ^ n • (fun x : Fin (N + 1) ↦ P n x) := by
  ext x
  rw [finAntiDiagJ_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  exact hpar x (Nat.le_of_lt_succ x.isLt)

/-- Action of `J` on `\hat{\phi}_0(x) \hat{\phi}_n(x)` under mirror symmetry and `P n` parity. -/
theorem IsMirrorSymmetricRates.finAntiDiagJ_mulVec_finPhiHat_mul {P : ℕ → ℕ → ℝ} {E d : ℕ → ℝ}
    (hSys : IsFinBDEigensystem N B D P E d)
    (hm : IsMirrorSymmetricRates N B D) (n : Fin (N + 1))
    (hpar : ∀ x ≤ N, P n (N - x) = (-1 : ℝ) ^ (n : ℕ) * P n x) :
    (finAntiDiagJ N).mulVec (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) =
      (-1 : ℝ) ^ (n : ℕ) •
        (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) := by
  ext x
  rw [finAntiDiagJ_mulVec_apply, Pi.smul_apply, smul_eq_mul, finPhiHat_apply, finPhiHat_apply,
    finPhiHat_apply, finPhiHat_apply]
  have hx : (x : ℕ) ≤ N := Nat.le_of_lt_succ x.isLt
  rw [hSys.P_zero (Nat.sub_le N x), hSys.P_zero hx, hm.finPhi0_rev hSys.bd hx, hpar x hx]
  ring

end MirrorSymmetricRates

/-! ### 3. Symmetric Krawtchouk (`p = 1 / 2`) and Symmetric Hahn (`a = b`) (`lines 1465–1515`) -/

section MirrorKrawtchoukHahn

private lemma ascPochhammer_eval_ne_zero_of_le_real {z : ℝ} {m n : ℕ} (hmn : m ≤ n)
    (hn : (ascPochhammer ℝ n).eval z ≠ 0) : (ascPochhammer ℝ m).eval z ≠ 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hmul := congrArg (Polynomial.eval z) (ascPochhammer_mul (S := ℝ) m r)
  simp only [eval_mul, eval_comp, eval_add, eval_X, eval_natCast] at hmul
  intro h0; exact hn (by rw [← hmul, h0, zero_mul])

private lemma ascPochhammer_pos_of_pos_real {a : ℝ} (ha : 0 < a) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval a := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)

/-- Terminating Pfaff transformation formula (`lines 1484–1486`, Andrews–Askey–Roy p. 79) for
`a = -(n : ℝ)` with `c ≠ 0, -1, ..., -(n - 1)` and `x ≠ 1`. -/
theorem terminating_pfaff_2F1_eq {n : ℕ} {b c x : ℝ} (hc : (ascPochhammer ℝ n).eval c ≠ 0)
    (hx : x ≠ 1) :
    Hypergeometric.terminatingGeneralized n ![-(n : ℝ), b] ![c] x =
      (1 - x) ^ n * Hypergeometric.terminatingGeneralized n ![-(n : ℝ), c - b] ![c]
        (x / (x - 1)) := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have hfact_ne : ∀ k : ℕ, (k.factorial : ℝ) ≠ 0 := fun k ↦ Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hexp_rhs :
      (1 - x) ^ n * Hypergeometric.terminatingGeneralized n ![-(n : ℝ), c - b] ![c]
          (x / (x - 1)) =
        (1 - x) ^ n * ∑ k ∈ range (n + 1), ∑ j ∈ range (k + 1),
          ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (x / (x - 1)) ^ k) *
            ((-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval b /
              (((k - j).factorial : ℝ) * (j.factorial : ℝ) * (ascPochhammer ℝ j).eval c)) := by
    congr 1; rw [Hypergeometric.terminatingGeneralized_def]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← mul_sum, Hypergeometric.sum_ratio_chuVandermonde k b
      (ascPochhammer_eval_ne_zero_of_le_real hkn hc)]; ring
  rw [hexp_rhs, mul_sum]
  have hswap :
      (∑ k ∈ range (n + 1), (1 - x) ^ n * ∑ j ∈ range (k + 1),
          ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (x / (x - 1)) ^ k) *
            ((-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval b /
              (((k - j).factorial : ℝ) * (j.factorial : ℝ) * (ascPochhammer ℝ j).eval c))) =
        ∑ j ∈ range (n + 1), ∑ r ∈ range (n - j + 1),
          (1 - x) ^ n * (((ascPochhammer ℝ (j + r)).eval (-(n : ℝ)) * (x / (x - 1)) ^ (j + r)) *
            ((-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval b /
              (((j + r - j).factorial : ℝ) * (j.factorial : ℝ) *
                (ascPochhammer ℝ j).eval c))) := by
    have hpull : ∀ k : ℕ, (1 - x) ^ n * ∑ j ∈ range (k + 1),
        ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (x / (x - 1)) ^ k) *
          ((-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval b /
            (((k - j).factorial : ℝ) * (j.factorial : ℝ) * (ascPochhammer ℝ j).eval c)) =
        ∑ j ∈ range (k + 1), (1 - x) ^ n *
          (((ascPochhammer ℝ k).eval (-(n : ℝ)) * (x / (x - 1)) ^ k) *
            ((-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval b /
              (((k - j).factorial : ℝ) * (j.factorial : ℝ) * (ascPochhammer ℝ j).eval c))) :=
      fun k ↦ mul_sum _ _ _
    simp_rw [hpull]
    trans ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
        if j ≤ k then (1 - x) ^ n *
          (((ascPochhammer ℝ k).eval (-(n : ℝ)) * (x / (x - 1)) ^ k) *
            ((-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval b /
              (((k - j).factorial : ℝ) * (j.factorial : ℝ) *
                (ascPochhammer ℝ j).eval c))) else 0
    · rw [sum_comm]; refine sum_congr rfl fun k hk ↦ ?_
      have hkN := mem_range.mp hk
      rw [← sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [mem_range, mem_filter]; omega
    · refine sum_congr rfl fun j hj ↦ ?_
      have hjN := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [← sum_filter]; symm
      refine sum_nbij (fun r ↦ j + r)
        (fun r hr ↦ by simp only [mem_range] at hr; simp only [mem_filter, mem_range]; omega)
        (fun _ _ _ _ h ↦ by dsimp at h; omega)
        (fun k hk ↦ by
          simp only [mem_coe, mem_filter, mem_range] at hk
          exact ⟨k - j, mem_coe.mpr (mem_range.mpr (by omega)), by dsimp; omega⟩)
        (fun _ _ ↦ rfl)
  rw [hswap, Hypergeometric.terminatingGeneralized_def]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hcj := ascPochhammer_eval_ne_zero_of_le_real hjn hc
  have hmul_eval : ∀ r : ℕ, (ascPochhammer ℝ (j + r)).eval (-(n : ℝ)) =
      (ascPochhammer ℝ j).eval (-(n : ℝ)) *
        (ascPochhammer ℝ r).eval (-((n - j : ℕ) : ℝ)) := fun r ↦ by
    have h := congrArg (Polynomial.eval (-(n : ℝ))) (ascPochhammer_mul (S := ℝ) j r)
    simp only [eval_mul, eval_comp, eval_add, eval_X, eval_natCast] at h
    rw [← h, show -(n : ℝ) + (j : ℝ) = -((n - j : ℕ) : ℝ) by rw [Nat.cast_sub hjn]; ring]
  have hneg_eval : ∀ r : ℕ, (ascPochhammer ℝ r).eval (-((n - j : ℕ) : ℝ)) =
      (-1 : ℝ) ^ r * (r.factorial : ℝ) * ((n - j).choose r : ℝ) := fun r ↦ by
    rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]
  have hinner :
      (∑ r ∈ range (n - j + 1), (1 - x) ^ n *
          (((ascPochhammer ℝ (j + r)).eval (-(n : ℝ)) * (x / (x - 1)) ^ (j + r)) *
            ((-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval b /
              (((j + r - j).factorial : ℝ) * (j.factorial : ℝ) *
                (ascPochhammer ℝ j).eval c)))) =
        ((ascPochhammer ℝ j).eval (-(n : ℝ)) * (ascPochhammer ℝ j).eval b /
            ((j.factorial : ℝ) * (ascPochhammer ℝ j).eval c)) *
          ((1 - x) ^ (n - j) * ((1 - x) ^ j * (x / (x - 1)) ^ j * (-1 : ℝ) ^ j)) *
          ∑ r ∈ range (n - j + 1),
            ((-x / (x - 1)) ^ r * (1 : ℝ) ^ (n - j - r) * ((n - j).choose r : ℝ)) := by
    rw [mul_sum]; refine sum_congr rfl fun r _ ↦ ?_
    rw [Nat.add_sub_cancel_left, hmul_eval r, hneg_eval r, pow_add (x / (x - 1)) j r,
      show (1 - x) ^ n = (1 - x) ^ (n - j) * (1 - x) ^ j by
        rw [← pow_add, Nat.sub_add_cancel hjn],
      one_pow, mul_one, show (-x / (x - 1)) ^ r = (-1 : ℝ) ^ r * (x / (x - 1)) ^ r by
        rw [show -x / (x - 1) = (-1) * (x / (x - 1)) by ring, mul_pow]]
    field_simp [hfact_ne j, hfact_ne r, hcj]
  have hbinom : (∑ r ∈ range (n - j + 1),
      ((-x / (x - 1)) ^ r * (1 : ℝ) ^ (n - j - r) * ((n - j).choose r : ℝ))) =
      (1 / (1 - x)) ^ (n - j) := by
    rw [← add_pow (-x / (x - 1)) 1 (n - j)]
    congr 1; field_simp [hx1, h1x]; ring
  rw [hinner, hbinom, Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp1 : (1 - x) ^ (n - j) * (1 / (1 - x)) ^ (n - j) = 1 := by
    rw [← mul_pow, mul_one_div_cancel h1x, one_pow]
  have hp2 : (1 - x) ^ j * (x / (x - 1)) ^ j * (-1 : ℝ) ^ j = x ^ j := by
    rw [← mul_pow, ← mul_pow]; congr 1; field_simp [hx1]; ring
  rw [hp2, show ((ascPochhammer ℝ j).eval (-(n : ℝ)) * (ascPochhammer ℝ j).eval b /
      ((j.factorial : ℝ) * (ascPochhammer ℝ j).eval c)) * ((1 - x) ^ (n - j) * x ^ j) *
      (1 / (1 - x)) ^ (n - j) =
      ((ascPochhammer ℝ j).eval (-(n : ℝ)) * (ascPochhammer ℝ j).eval b /
        ((j.factorial : ℝ) * (ascPochhammer ℝ j).eval c)) * x ^ j *
        ((1 - x) ^ (n - j) * (1 / (1 - x)) ^ (n - j)) by ring,
    hp1, mul_one]
  ring

/-- Symmetric Krawtchouk (`p = 1 / 2`) satisfies `IsMirrorSymmetricRates`, `\eqref{mirkra}`. -/
theorem krawtchouk_isMirrorSymmetricRates (N : ℕ) :
    IsMirrorSymmetricRates N (krawtchoukB N (1 / 2)) (krawtchoukD (1 / 2)) := by
  intro x hx
  simp only [krawtchoukB_apply, krawtchoukD_apply, Nat.cast_sub hx]
  constructor <;> ring

/-- Explicit formulas for symmetric Krawtchouk (`p = 1 / 2`) rates, ground-state weight,
normalization constants, and mirror parity `\check P_n(N - x) = (-1)^n \check P_n(x)`
(`\eqref{mirkra}`, `lines 1466–1480`). -/
theorem krawtchouk_half_formulas (N : ℕ) :
    (∀ x : ℕ, krawtchoukB N (1 / 2) x = ((N : ℝ) - x) / 2) ∧
    (∀ x : ℕ, krawtchoukD (1 / 2) x = (x : ℝ) / 2) ∧
    (∀ x ≤ N, (finPhi0 (krawtchoukB N (1 / 2)) (krawtchoukD (1 / 2)) x) ^ 2 =
      (N.choose x : ℝ)) ∧
    (∀ n : ℕ, (krawtchoukDNorm N (1 / 2) n) ^ 2 = (N.choose n : ℝ) * (2 : ℝ)⁻¹ ^ N) ∧
    (∀ n ≤ N, ∀ x ≤ N,
      krawtchoukP N (1 / 2) n (N - x) = (-1 : ℝ) ^ n * krawtchoukP N (1 / 2) n x) := by
  refine ⟨fun x ↦ by simp [krawtchoukB_apply]; ring, fun x ↦ by simp [krawtchoukD_apply]; ring,
    fun x hx ↦ ?_, fun n ↦ ?_, fun n hn x hx ↦ ?_⟩
  · rw [krawtchouk_finPhi0_sq (by norm_num) (by norm_num) hx]; norm_num
  · rw [krawtchoukDNorm_sq (by norm_num) (by norm_num)]; norm_num
  · simpa [krawtchoukP_apply] using
      Hypergeometric.krawtchoukHypergeom_half_sub (K := ℝ) hn hx

theorem krawtchoukP_half_rev {N n x : ℕ} (hn : n ≤ N) (hx : x ≤ N) :
    krawtchoukP N (1 / 2) n (N - x) = (-1 : ℝ) ^ n * krawtchoukP N (1 / 2) n x :=
  (krawtchouk_half_formulas N).2.2.2.2 n hn x hx

/-- Terminating `${}_3F_2(1)` transformation formula (`lines 1510–1514`, Andrews–Askey–Roy p. 142)
via Chu–Vandermonde convolution. -/
theorem terminating_3F2_one_eq {n : ℕ} {a b d e : ℝ}
    (hd : (ascPochhammer ℝ n).eval d ≠ 0) (he : (ascPochhammer ℝ n).eval e ≠ 0)
    (hae : (ascPochhammer ℝ n).eval (a + 1 - (n : ℝ) - e) ≠ 0) :
    Hypergeometric.terminatingGeneralized n ![-(n : ℝ), a, b] ![d, e] 1 =
      ((ascPochhammer ℝ n).eval (e - a) / (ascPochhammer ℝ n).eval e) *
        Hypergeometric.terminatingGeneralized n ![-(n : ℝ), a, d - b]
          ![d, a + 1 - (n : ℝ) - e] 1 := by
  have hfact_ne : ∀ k : ℕ, (k.factorial : ℝ) ≠ 0 := fun k ↦ Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hrefl : ∀ (m : ℕ) (z : ℝ),
      (-1 : ℝ) ^ m * (ascPochhammer ℝ m).eval (1 - (m : ℝ) - z) = (ascPochhammer ℝ m).eval z :=
    fun m ↦ by
      induction m with
      | zero => intro _; simp
      | succ k ih =>
        intro z
        have hadd1 : (ascPochhammer ℝ (k + 1)).eval z = z * (ascPochhammer ℝ k).eval (z + 1) := by
          have h := congrArg (Polynomial.eval z) (ascPochhammer_mul (S := ℝ) 1 k)
          simp only [eval_mul, eval_comp, eval_add, eval_X, eval_natCast, ascPochhammer_one] at h
          rw [add_comm 1 k, Nat.cast_one] at h; exact h.symm
        rw [pow_succ', show 1 - ((k + 1 : ℕ) : ℝ) - z = 1 - (k : ℝ) - (z + 1) by push_cast; ring,
          ascPochhammer_succ_eval, hadd1, show 1 - (k : ℝ) - (z + 1) + (k : ℝ) = -z by ring]
        linear_combination z * ih (z + 1)
  have hexp :
      Hypergeometric.terminatingGeneralized n ![-(n : ℝ), a, d - b]
          ![d, a + 1 - (n : ℝ) - e] 1 =
        ∑ k ∈ range (n + 1), ∑ j ∈ range (k + 1),
          ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval a /
              (ascPochhammer ℝ k).eval (a + 1 - (n : ℝ) - e)) *
            ((-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval b /
              (((k - j).factorial : ℝ) * (j.factorial : ℝ) * (ascPochhammer ℝ j).eval d)) := by
    rw [Hypergeometric.terminatingGeneralized_def]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_pow, mul_one]
    rw [← mul_sum, Hypergeometric.sum_ratio_chuVandermonde k b
      (ascPochhammer_eval_ne_zero_of_le_real hkn hd)]
    field_simp [hfact_ne k, ascPochhammer_eval_ne_zero_of_le_real hkn hae,
      ascPochhammer_eval_ne_zero_of_le_real hkn hd]
  rw [hexp]
  have hswap :
      (∑ k ∈ range (n + 1), ∑ j ∈ range (k + 1),
          ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval a /
              (ascPochhammer ℝ k).eval (a + 1 - (n : ℝ) - e)) *
            ((-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval b /
              (((k - j).factorial : ℝ) * (j.factorial : ℝ) * (ascPochhammer ℝ j).eval d))) =
        ∑ j ∈ range (n + 1), ∑ r ∈ range (n - j + 1),
          ((ascPochhammer ℝ (j + r)).eval (-(n : ℝ)) * (ascPochhammer ℝ (j + r)).eval a /
              (ascPochhammer ℝ (j + r)).eval (a + 1 - (n : ℝ) - e)) *
            ((-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval b /
              (((j + r - j).factorial : ℝ) * (j.factorial : ℝ) *
                (ascPochhammer ℝ j).eval d)) := by
    trans ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
        if j ≤ k then
          ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval a /
              (ascPochhammer ℝ k).eval (a + 1 - (n : ℝ) - e)) *
            ((-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval b /
              (((k - j).factorial : ℝ) * (j.factorial : ℝ) *
                (ascPochhammer ℝ j).eval d)) else 0
    · rw [sum_comm]; refine sum_congr rfl fun k hk ↦ ?_
      have hkN := mem_range.mp hk
      rw [← sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [mem_range, mem_filter]; omega
    · refine sum_congr rfl fun j hj ↦ ?_
      have hjN := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [← sum_filter]; symm
      refine sum_nbij (fun r ↦ j + r)
        (fun r hr ↦ by simp only [mem_range] at hr; simp only [mem_filter, mem_range]; omega)
        (fun _ _ _ _ h ↦ by dsimp at h; omega)
        (fun k hk ↦ by
          simp only [mem_coe, mem_filter, mem_range] at hk
          exact ⟨k - j, mem_coe.mpr (mem_range.mpr (by omega)), by dsimp; omega⟩)
        (fun _ _ ↦ rfl)
  rw [hswap, mul_sum, Hypergeometric.terminatingGeneralized_def]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hdj := ascPochhammer_eval_ne_zero_of_le_real hjn hd
  have haej := ascPochhammer_eval_ne_zero_of_le_real hjn hae
  have hae_split : (ascPochhammer ℝ n).eval (a + 1 - (n : ℝ) - e) =
      (ascPochhammer ℝ j).eval (a + 1 - (n : ℝ) - e) *
        (ascPochhammer ℝ (n - j)).eval (a + 1 - (n : ℝ) - e + (j : ℝ)) := by
    have h := congrArg (Polynomial.eval (a + 1 - (n : ℝ) - e))
      (ascPochhammer_mul (S := ℝ) j (n - j))
    simp only [eval_mul, eval_comp, eval_add, eval_X, eval_natCast] at h
    rw [Nat.add_sub_of_le hjn] at h; exact h.symm
  have hae_tail : (ascPochhammer ℝ (n - j)).eval (a + 1 - (n : ℝ) - e + (j : ℝ)) ≠ 0 := by
    intro h0; exact hae (by rw [hae_split, h0, mul_zero])
  have he_split : (ascPochhammer ℝ n).eval e =
      (ascPochhammer ℝ j).eval e * (ascPochhammer ℝ (n - j)).eval (e + (j : ℝ)) := by
    have h := congrArg (Polynomial.eval e) (ascPochhammer_mul (S := ℝ) j (n - j))
    simp only [eval_mul, eval_comp, eval_add, eval_X, eval_natCast] at h
    rw [Nat.add_sub_of_le hjn] at h; exact h.symm
  have he_tail : (ascPochhammer ℝ (n - j)).eval (e + (j : ℝ)) ≠ 0 := by
    intro h0; exact he (by rw [he_split, h0, mul_zero])
  have hmul_eval : ∀ (z : ℝ) (r : ℕ), (ascPochhammer ℝ (j + r)).eval z =
      (ascPochhammer ℝ j).eval z * (ascPochhammer ℝ r).eval (z + (j : ℝ)) := fun z r ↦ by
    have h := congrArg (Polynomial.eval z) (ascPochhammer_mul (S := ℝ) j r)
    simp only [eval_mul, eval_comp, eval_add, eval_X, eval_natCast] at h; exact h.symm
  have hneg_eval : ∀ r : ℕ, (ascPochhammer ℝ r).eval (-((n - j : ℕ) : ℝ)) =
      (-1 : ℝ) ^ r * (r.factorial : ℝ) * ((n - j).choose r : ℝ) := fun r ↦ by
    rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]
  have hinner :
      (∑ r ∈ range (n - j + 1),
          ((ascPochhammer ℝ (j + r)).eval (-(n : ℝ)) * (ascPochhammer ℝ (j + r)).eval a /
              (ascPochhammer ℝ (j + r)).eval (a + 1 - (n : ℝ) - e)) *
            ((-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval b /
              (((j + r - j).factorial : ℝ) * (j.factorial : ℝ) *
                (ascPochhammer ℝ j).eval d))) =
        (((ascPochhammer ℝ j).eval (-(n : ℝ)) * (ascPochhammer ℝ j).eval a *
            (-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval b /
            ((j.factorial : ℝ) * (ascPochhammer ℝ j).eval (a + 1 - (n : ℝ) - e) *
              (ascPochhammer ℝ j).eval d)) * ((n - j).factorial : ℝ)) *
          ∑ r ∈ range (n - j + 1),
            (-1 : ℝ) ^ r * (ascPochhammer ℝ r).eval (a + (j : ℝ)) /
              (((n - j - r).factorial : ℝ) * (r.factorial : ℝ) *
                (ascPochhammer ℝ r).eval (a + 1 - (n : ℝ) - e + (j : ℝ))) := by
    rw [mul_sum]; refine sum_congr rfl fun r hr ↦ ?_
    have hrnj : r ≤ n - j := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have har := ascPochhammer_eval_ne_zero_of_le_real hrnj hae_tail
    have hchoose : (((n - j).choose r : ℝ) * (r.factorial : ℝ) * ((n - j - r).factorial : ℝ)) =
        ((n - j).factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrnj
    have hcr_ne : (((n - j).choose r : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hrnj).ne'
    rw [Nat.add_sub_cancel_left, hmul_eval (-(n : ℝ)) r,
      show -(n : ℝ) + (j : ℝ) = -((n - j : ℕ) : ℝ) by rw [Nat.cast_sub hjn]; ring,
      hneg_eval r, hmul_eval a r, hmul_eval (a + 1 - (n : ℝ) - e) r, ← hchoose]
    field_simp [hfact_ne j, hfact_ne r, hfact_ne (n - j - r), hdj, haej, har, hcr_ne]
  rw [hinner, Hypergeometric.sum_ratio_chuVandermonde (n - j) (a + (j : ℝ)) hae_tail]
  have hnum_refl : (ascPochhammer ℝ (n - j)).eval (a + 1 - (n : ℝ) - e + (j : ℝ) - (a + (j : ℝ))) =
      (-1 : ℝ) ^ (n - j) * (ascPochhammer ℝ (n - j)).eval (e + (j : ℝ)) := by
    have hsq : (-1 : ℝ) ^ (n - j) * (-1 : ℝ) ^ (n - j) = 1 := by rw [← mul_pow]; norm_num
    rw [show a + 1 - (n : ℝ) - e + (j : ℝ) - (a + (j : ℝ)) =
        1 - ((n - j : ℕ) : ℝ) - (e + (j : ℝ)) by rw [Nat.cast_sub hjn]; ring,
      ← hrefl (n - j) (e + (j : ℝ)), ← mul_assoc, hsq, one_mul]
  have hden_refl : (ascPochhammer ℝ (n - j)).eval (a + 1 - (n : ℝ) - e + (j : ℝ)) =
      (-1 : ℝ) ^ (n - j) * (ascPochhammer ℝ (n - j)).eval (e - a) := by
    have harg : a + 1 - (n : ℝ) - e + (j : ℝ) = 1 - ((n - j : ℕ) : ℝ) - (e - a) := by
      rw [Nat.cast_sub hjn]; ring
    have hsq : (-1 : ℝ) ^ (n - j) * (-1 : ℝ) ^ (n - j) = 1 := by rw [← mul_pow]; norm_num
    rw [harg, ← hrefl (n - j) (e - a), ← mul_assoc, hsq, one_mul]
  have haej_refl : (ascPochhammer ℝ j).eval (a + 1 - (n : ℝ) - e) =
      (-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval (e - a + ((n - j : ℕ) : ℝ)) := by
    have harg : a + 1 - (n : ℝ) - e = 1 - (j : ℝ) - (e - a + ((n - j : ℕ) : ℝ)) := by
      rw [Nat.cast_sub hjn]; ring
    have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
    rw [harg, ← hrefl j (e - a + ((n - j : ℕ) : ℝ)), ← mul_assoc, hsq, one_mul]
  have hea_split' : (ascPochhammer ℝ n).eval (e - a) =
      (ascPochhammer ℝ (n - j)).eval (e - a) *
        (ascPochhammer ℝ j).eval (e - a + ((n - j : ℕ) : ℝ)) := by
    have h := congrArg (Polynomial.eval (e - a)) (ascPochhammer_mul (S := ℝ) (n - j) j)
    simp only [eval_mul, eval_comp, eval_add, eval_X, eval_natCast] at h
    rw [Nat.sub_add_cancel hjn] at h; exact h.symm
  have hden_refl' : (-1 : ℝ) ^ (n - j) * (ascPochhammer ℝ (n - j)).eval (e - a) ≠ 0 := by
    rw [← hden_refl]; exact hae_tail
  have hne_ea1 : (ascPochhammer ℝ (n - j)).eval (e - a) ≠ 0 := right_ne_zero_of_mul hden_refl'
  have hne_ea2 : (ascPochhammer ℝ j).eval (e - a + ((n - j : ℕ) : ℝ)) ≠ 0 := by
    intro h0; exact haej (by rw [haej_refl, h0, mul_zero])
  have hej_ne : (ascPochhammer ℝ j).eval e ≠ 0 := ascPochhammer_eval_ne_zero_of_le_real hjn he
  rw [hnum_refl, hden_refl, Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one]
  rw [he_split, hea_split', haej_refl]
  field_simp [hfact_ne j, hfact_ne (n - j), hdj, hej_ne, he_tail, hne_ea1, hne_ea2,
    pow_ne_zero (n - j) (by norm_num : (-1 : ℝ) ≠ 0), pow_ne_zero j (by norm_num : (-1 : ℝ) ≠ 0)]

/-- Symmetric Hahn (`a = b`) satisfies `IsMirrorSymmetricRates`, `\eqref{mirhah}`. -/
theorem hahn_isMirrorSymmetricRates (N : ℕ) (a : ℝ) :
    IsMirrorSymmetricRates N (hahnB N a) (hahnD N a) := by
  intro x hx
  simp only [hahnB_apply, hahnD_apply, Nat.cast_sub hx]
  constructor <;> ring

/-- Explicit formulas for symmetric Hahn (`a = b > 0`) rates, energy spectrum, ground-state
weight, normalization constants, and mirror parity `\check P_n(N - x) = (-1)^n \check P_n(x)`
(`\eqref{mirhah}`, `lines 1489–1507`). -/
theorem hahn_diag_formulas (N : ℕ) {a : ℝ} (ha : 0 < a) :
    (∀ x : ℕ, hahnB N a x = ((x : ℝ) + a) * ((N : ℝ) - x)) ∧
    (∀ x : ℕ, hahnD N a x = (x : ℝ) * (a + (N : ℝ) - x)) ∧
    (∀ n : ℕ, hahnE a a n = (n : ℝ) * ((n : ℝ) + 2 * a - 1)) ∧
    (∀ x ≤ N, (finPhi0 (hahnB N a) (hahnD N a) x) ^ 2 =
      (N.choose x : ℝ) * (ascPochhammer ℝ x).eval a *
        (ascPochhammer ℝ (N - x)).eval a / (ascPochhammer ℝ N).eval a) ∧
    (∀ {n : ℕ}, n ≤ N → (2 * a ≠ 1 ∨ 1 ≤ n) →
      (hahnDNorm N a a n) ^ 2 =
        ((N.choose n : ℝ) * (2 * (n : ℝ) + 2 * a - 1) * (ascPochhammer ℝ N).eval (2 * a) /
            (ascPochhammer ℝ (N + 1)).eval ((n : ℝ) + 2 * a - 1)) *
          ((ascPochhammer ℝ N).eval a / (ascPochhammer ℝ N).eval (2 * a))) ∧
    (∀ n ≤ N, ∀ x ≤ N, hahnP N a a n (N - x) = (-1 : ℝ) ^ n * hahnP N a a n x) := by
  refine ⟨fun x ↦ by simp [hahnB_apply], fun x ↦ by simp [hahnD_apply],
    fun n ↦ by simp only [hahnE_apply]; ring, fun x hx ↦ hahn_finPhi0_sq ha ha hx,
    fun {n} hn hpole ↦ ?_, fun n hn x hx ↦ ?_⟩
  · have h := hahnDNorm_sq_eq hn ha ha (by simpa only [← two_mul] using hpole)
    have ha_n : (ascPochhammer ℝ n).eval a ≠ 0 := (ascPochhammer_pos_of_pos_real ha n).ne'
    rw [h, show a + a = 2 * a by ring,
      show 2 * (n : ℝ) + a + a - 1 = 2 * (n : ℝ) + 2 * a - 1 by ring,
      show (n : ℝ) + a + a - 1 = (n : ℝ) + 2 * a - 1 by ring]
    field_simp [ha_n]
  · simpa [hahnP_apply] using
      Hypergeometric.hahnHypergeom_diag_sub (K := ℝ) hn hx
        (ascPochhammer_pos_of_pos_real ha n).ne'

theorem hahnP_diag_rev {N n x : ℕ} {a : ℝ} (ha : 0 < a) (hn : n ≤ N) (hx : x ≤ N) :
    hahnP N a a n (N - x) = (-1 : ℝ) ^ n * hahnP N a a n x :=
  (hahn_diag_formulas N ha).2.2.2.2.2 n hn x hx

end MirrorKrawtchoukHahn

/-! ### 4. Mirror continuous generator `L_{BD}^M = L_{BD} J` (`lines 1517–1563`) -/

section MirrorContBD

variable {N : ℕ} {B D : ℕ → ℝ} {P : ℕ → ℕ → ℝ} {E d : ℕ → ℝ}

/-- Mirror continuous-time birth-and-death generator `L_{BD}^M = L_{BD} J` (`\eqref{Jdef}`). -/
def finMirrorContBDMatrix (N : ℕ) (B D : ℕ → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  finContBDMatrix N B D * finAntiDiagJ N

lemma finMirrorContBDMatrix_def (N : ℕ) (B D : ℕ → ℝ) :
    finMirrorContBDMatrix N B D = finContBDMatrix N B D * finAntiDiagJ N := by rfl

@[simp, grind =]
lemma finMirrorContBDMatrix_apply (N : ℕ) (B D : ℕ → ℝ) (x y : Fin (N + 1)) :
    finMirrorContBDMatrix N B D x y = finContBDMatrix N B D x y.rev := by
  rw [finMirrorContBDMatrix_def, mul_finAntiDiagJ_apply]

theorem finMirrorContBDMatrix_mulVec_eq (N : ℕ) (B D : ℕ → ℝ) (p : Fin (N + 1) → ℝ) :
    (finMirrorContBDMatrix N B D).mulVec p =
      (finContBDMatrix N B D).mulVec ((finAntiDiagJ N).mulVec p) := by
  rw [finMirrorContBDMatrix_def, Matrix.mulVec_mulVec]

/-- Inner-point forward rate formula for `L_{BD}^M` (`\eqref{BDeqM}`). -/
theorem finMirrorContBDMatrix_mulVec_inner (N : ℕ) (B D : ℕ → ℝ) (p : Fin (N + 1) → ℝ)
    {x : Fin (N + 1)} (hx₁ : 1 ≤ (x : ℕ)) (hx₂ : (x : ℕ) + 1 ≤ N) :
    (finMirrorContBDMatrix N B D).mulVec p x =
      -(B x + D x) * p ⟨N - (x : ℕ), by omega⟩ +
        B ((x : ℕ) - 1) * p ⟨N - (x : ℕ) + 1, by omega⟩ +
        D ((x : ℕ) + 1) * p ⟨N - (x : ℕ) - 1, by omega⟩ := by
  rw [finMirrorContBDMatrix_mulVec_eq, finContBDMatrix_mulVec_inner N B D _ hx₁ hx₂,
    finAntiDiagJ_mulVec_apply, finAntiDiagJ_mulVec_apply, finAntiDiagJ_mulVec_apply]
  have hx := x.isLt
  have h1 : (⟨N - ((x : ℕ) - 1), by omega⟩ : Fin (N + 1)) = ⟨N - (x : ℕ) + 1, by omega⟩ := by
    ext; dsimp; omega
  have h2 : (⟨N - ((x : ℕ) + 1), by omega⟩ : Fin (N + 1)) = ⟨N - (x : ℕ) - 1, by omega⟩ := by
    ext; dsimp; omega
  rw [h1, h2]

/-- Left-endpoint (`0`) forward rate formula for `L_{BD}^M` when `1 ≤ N` and `D 0 = 0`. -/
theorem finMirrorContBDMatrix_mulVec_zero (hN : 1 ≤ N) (hD₀ : D 0 = 0)
    (p : Fin (N + 1) → ℝ) :
    (finMirrorContBDMatrix N B D).mulVec p 0 =
      -B 0 * p ⟨N, by omega⟩ + D 1 * p ⟨N - 1, by omega⟩ := by
  rw [finMirrorContBDMatrix_mulVec_eq, finContBDMatrix_mulVec_zero hN hD₀,
    finAntiDiagJ_mulVec_apply, finAntiDiagJ_mulVec_apply]
  have h1 : (⟨N - ((0 : Fin (N + 1)) : ℕ), by omega⟩ : Fin (N + 1)) = ⟨N, by omega⟩ := by
    ext; simp
  have h2 : (⟨N - ((⟨1, by omega⟩ : Fin (N + 1)) : ℕ), by omega⟩ : Fin (N + 1)) =
      ⟨N - 1, by omega⟩ := by ext; simp
  rw [h1, h2]

/-- Right-endpoint (`Fin.last N`) forward rate formula for `L_{BD}^M` when `1 ≤ N` and
`B N = 0`. -/
theorem finMirrorContBDMatrix_mulVec_last (hN : 1 ≤ N) (hB_N : B N = 0)
    (p : Fin (N + 1) → ℝ) :
    (finMirrorContBDMatrix N B D).mulVec p (Fin.last N) =
      B (N - 1) * p ⟨1, by omega⟩ - D N * p 0 := by
  rw [finMirrorContBDMatrix_mulVec_eq, finContBDMatrix_mulVec_last hN hB_N,
    finAntiDiagJ_mulVec_apply, finAntiDiagJ_mulVec_apply]
  have h1 : (⟨N - ((⟨N - 1, by omega⟩ : Fin (N + 1)) : ℕ), by omega⟩ : Fin (N + 1)) =
      ⟨1, by omega⟩ := by ext; dsimp; omega
  have h2 : (⟨N - ((Fin.last N : Fin (N + 1)) : ℕ), by omega⟩ : Fin (N + 1)) = 0 := by
    ext; simp
  rw [h1, h2]

/-- Eigenvalue equation `(L_{BD}^M \hat\phi_0 \hat\phi_n) = -(-1)^n \mathcal E(n) \hat\phi_0
\hat\phi_n` (`lines 1558–1559`). -/
theorem IsFinBDEigensystem.finMirrorContBDMatrix_mulVec_finPhiHat_mul
    (hSys : IsFinBDEigensystem N B D P E d) (hm : IsMirrorSymmetricRates N B D)
    (n : Fin (N + 1)) (hpar : ∀ x ≤ N, P n (N - x) = (-1 : ℝ) ^ (n : ℕ) * P n x) :
    (finMirrorContBDMatrix N B D).mulVec
        (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) =
      (-(-1 : ℝ) ^ (n : ℕ) * E n) •
        (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) := by
  rw [finMirrorContBDMatrix_mulVec_eq, hm.finAntiDiagJ_mulVec_finPhiHat_mul hSys n hpar,
    Matrix.mulVec_smul, hSys.finContBDMatrix_mulVec_finPhiHat_mul n, smul_smul]
  congr 1; ring

/-- `L_{BD}^M` has a strictly positive eigenvalue `E 1 > 0` whenever `1 ≤ N` and `P 1` is odd
(`lines 1561–1562`), so `L_{BD}^M` is not negative semi-definite and does not generate a continuous
Markov semigroup. -/
theorem IsFinBDEigensystem.finMirrorContBDMatrix_not_negSemidef
    (hSys : IsFinBDEigensystem N B D P E d) (hm : IsMirrorSymmetricRates N B D) (hN : 1 ≤ N)
    (hpar1 : ∀ x ≤ N, P 1 (N - x) = (-1 : ℝ) ^ 1 * P 1 x) :
    ∃ (v : Fin (N + 1) → ℝ) (μ : ℝ), v ≠ 0 ∧ 0 < μ ∧
      (finMirrorContBDMatrix N B D).mulVec v = μ • v := by
  let n1 : Fin (N + 1) := ⟨1, by omega⟩
  let v : Fin (N + 1) → ℝ := fun x ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n1 x
  refine ⟨v, E 1, fun hv0 ↦ ?_, hSys.E_pos le_rfl hN, ?_⟩
  · have h0 : v 0 = 0 := by simpa using congr_fun hv0 0
    have h0n : finPhiHat B D P d n1 0 = d 1 := by
      simpa [n1] using hSys.finPhiHat_at_zero hN
    have hp : 0 < v 0 := mul_pos (hSys.finPhiHat_zero_pos 0)
      (by simpa only [Fin.val_zero, h0n] using hSys.d_pos hN)
    linarith
  · have h := hSys.finMirrorContBDMatrix_mulVec_finPhiHat_mul hm n1 hpar1
    simpa [v, n1] using h

end MirrorContBD

/-! ### 5. Mirror discrete-time Markov matrix `L^M = L J` (`lines 1566–1596`) -/

section MirrorDiscreteBD

variable {N : ℕ} {B D Bbar Dbar : ℕ → ℝ} {P : ℕ → ℕ → ℝ} {E d : ℕ → ℝ}

/-- Mirror discrete-time Markov transition matrix `L^M = L J` (`\eqref{MLndef1}`). -/
def finMirrorDiscreteBDMatrix (N : ℕ) (Bbar Dbar : ℕ → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  finDiscreteBDMatrix N Bbar Dbar * finAntiDiagJ N

lemma finMirrorDiscreteBDMatrix_def (N : ℕ) (Bbar Dbar : ℕ → ℝ) :
    finMirrorDiscreteBDMatrix N Bbar Dbar = finDiscreteBDMatrix N Bbar Dbar * finAntiDiagJ N :=
  by rfl

@[simp, grind =]
lemma finMirrorDiscreteBDMatrix_apply (N : ℕ) (Bbar Dbar : ℕ → ℝ) (x y : Fin (N + 1)) :
    finMirrorDiscreteBDMatrix N Bbar Dbar x y = finDiscreteBDMatrix N Bbar Dbar x y.rev := by
  rw [finMirrorDiscreteBDMatrix_def, mul_finAntiDiagJ_apply]

/-- Anti-diagonal entry `L^M_{x, N - x} = 1 - \bar B(x) - \bar D(x)` (`\eqref{MLndef1}`). -/
theorem finMirrorDiscreteBDMatrix_antidiag (N : ℕ) (Bbar Dbar : ℕ → ℝ) (x : Fin (N + 1)) :
    finMirrorDiscreteBDMatrix N Bbar Dbar x x.rev = 1 - Bbar x - Dbar x := by
  rw [finMirrorDiscreteBDMatrix_apply, Fin.rev_rev, finDiscreteBDMatrix_diag]

/-- Sub-anti-diagonal entry `L^M_{x + 1, N - x} = \bar B(x)` (`\eqref{MLndef1}`). -/
theorem finMirrorDiscreteBDMatrix_succ_rev (N : ℕ) (Bbar Dbar : ℕ → ℝ) (x : Fin N) :
    finMirrorDiscreteBDMatrix N Bbar Dbar x.succ x.castSucc.rev = Bbar x := by
  rw [finMirrorDiscreteBDMatrix_apply, Fin.rev_rev, finDiscreteBDMatrix_succ_castSucc]

/-- Super-anti-diagonal entry `L^M_{x - 1, N - x} = \bar D(x)` (`\eqref{MLndef1}`). -/
theorem finMirrorDiscreteBDMatrix_castSucc_rev (N : ℕ) (Bbar Dbar : ℕ → ℝ) (x : Fin N) :
    finMirrorDiscreteBDMatrix N Bbar Dbar x.castSucc x.succ.rev = Dbar ((x : ℕ) + 1) := by
  rw [finMirrorDiscreteBDMatrix_apply, Fin.rev_rev, finDiscreteBDMatrix_castSucc_succ]

/-- Tri-anti-diagonality of `L^M`: entries vanish outside `|x + y - N| ≤ 1` (`\eqref{MLndef1}`).
-/
theorem finMirrorDiscreteBDMatrix_eq_zero_of_ne_antidiag (N : ℕ) (Bbar Dbar : ℕ → ℝ)
    {x y : Fin (N + 1)} (h : (x : ℕ) + (y : ℕ) + 1 < N ∨ N + 1 < (x : ℕ) + (y : ℕ)) :
    finMirrorDiscreteBDMatrix N Bbar Dbar x y = 0 := by
  rw [finMirrorDiscreteBDMatrix_apply]
  apply finDiscreteBDMatrix_eq_zero_of_two_le_abs_sub
  rw [Fin.val_rev]
  have hx := x.isLt; have hy := y.isLt
  rcases h with hlt | hgt <;> [rw [abs_of_neg]; rw [abs_of_pos]] <;> omega

/-- `L^M` is column-stochastic whenever `(Bbar, Dbar)` are admissible discrete BD rates. -/
theorem IsFinDiscreteBDRates.isColStochasticMatrix_mirror
    (h : IsFinDiscreteBDRates N Bbar Dbar) :
    IsColStochasticMatrix (finMirrorDiscreteBDMatrix N Bbar Dbar) :=
  h.isColStochasticMatrix.mul (finAntiDiagJ_isColStochasticMatrix N)

/-- Eigenvalue equation and `[-1, 1]` spectral bound for `L^M` (`\eqref{eigvalM}`). -/
theorem IsFinBDEigensystem.finMirrorDiscreteBDMatrix_eigenvector
    (hSys : IsFinBDEigensystem N B D P E d) (hm : IsMirrorSymmetricRates N B D)
    {t_S : ℝ} (ht : 0 < t_S) (hbdd : ∀ x ≤ N, t_S * (B x + D x) < 1)
    (n : Fin (N + 1)) (hpar : ∀ x ≤ N, P n (N - x) = (-1 : ℝ) ^ (n : ℕ) * P n x) :
    let L_M := finMirrorDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let κ_M : ℝ := (-1 : ℝ) ^ (n : ℕ) * (1 - t_S * E n)
    L_M.mulVec (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) =
      κ_M • (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) ∧
      -1 ≤ κ_M ∧ κ_M ≤ 1 := by
  intro L_M κ_M
  have hL_eig := (finDiscreteBD_ivp_and_transition hSys ht hbdd (fun _ ↦ 0)).1 n
  have hM_eig : L_M.mulVec
      (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) =
      κ_M • (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) := by
    dsimp [L_M, κ_M]
    rw [finMirrorDiscreteBDMatrix_def, ← Matrix.mulVec_mulVec,
      hm.finAntiDiagJ_mulVec_finPhiHat_mul hSys n hpar, Matrix.mulVec_smul, hL_eig, smul_smul,
      mul_comm]
  have hStoch := (hSys.bd.isFinDiscreteBDRates_mul ht hbdd).isColStochasticMatrix_mirror
  have hv_ne : (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) ≠ 0 := by
    intro h0
    have h00 : finPhiHat B D P d 0 0 * finPhiHat B D P d n 0 = 0 := by
      simpa using congr_fun h0 0
    have hnN : (n : ℕ) ≤ N := Nat.le_of_lt_succ n.isLt
    have h0n : finPhiHat B D P d n 0 = d n := by simpa using hSys.finPhiHat_at_zero hnN
    have hp : 0 < finPhiHat B D P d 0 0 * finPhiHat B D P d n 0 :=
      mul_pos (hSys.finPhiHat_zero_pos 0) (by rw [h0n]; exact hSys.d_pos hnN)
    linarith
  exact ⟨hM_eig, hStoch.eigenvalue_mem_Icc hv_ne hM_eig⟩

end MirrorDiscreteBD

/-! ### 6. Symmetrized Markov matrix `L^S = (1 / 2) • (L + L^M)` (`lines 1598–1632`) -/

section SymDiscreteBD

variable {N : ℕ} {B D Bbar Dbar : ℕ → ℝ} {P : ℕ → ℕ → ℝ} {E d : ℕ → ℝ}

private lemma tendsto_sum_univ_sym {M : ℕ} {α : Type*} {l : Filter α} {f : Fin (M + 1) → α → ℝ}
    {g : Fin (M + 1) → ℝ} (hf : ∀ n, Tendsto (f n) l (𝓝 (g n))) :
    Tendsto (fun a ↦ ∑ n : Fin (M + 1), f n a) l (𝓝 (∑ n : Fin (M + 1), g n)) :=
  ((continuous_finsetSum univ fun n _ ↦ continuous_apply n).tendsto g).comp
    (tendsto_pi_nhds.mpr hf)

/-- Symmetrized Markov matrix `L^S = (1 / 2) • (L + L^M)` (`\eqref{Slndef1}`). -/
noncomputable def finSymDiscreteBDMatrix (N : ℕ) (Bbar Dbar : ℕ → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (1 / 2 : ℝ) • (finDiscreteBDMatrix N Bbar Dbar + finMirrorDiscreteBDMatrix N Bbar Dbar)

lemma finSymDiscreteBDMatrix_def (N : ℕ) (Bbar Dbar : ℕ → ℝ) :
    finSymDiscreteBDMatrix N Bbar Dbar =
      (1 / 2 : ℝ) • (finDiscreteBDMatrix N Bbar Dbar + finMirrorDiscreteBDMatrix N Bbar Dbar) :=
  by rfl

@[simp, grind =]
lemma finSymDiscreteBDMatrix_apply (N : ℕ) (Bbar Dbar : ℕ → ℝ) (x y : Fin (N + 1)) :
    finSymDiscreteBDMatrix N Bbar Dbar x y =
      (1 / 2 : ℝ) * (finDiscreteBDMatrix N Bbar Dbar x y +
        finDiscreteBDMatrix N Bbar Dbar x y.rev) := by
  rw [finSymDiscreteBDMatrix_def, Matrix.smul_apply, Matrix.add_apply,
    finMirrorDiscreteBDMatrix_apply, smul_eq_mul]

/-- Factorization `L^S = (1 / 2) • (L * (1 + J))` (`\eqref{Slndef1}`). -/
theorem finSymDiscreteBDMatrix_eq_half_mul (N : ℕ) (Bbar Dbar : ℕ → ℝ) :
    finSymDiscreteBDMatrix N Bbar Dbar =
      (1 / 2 : ℝ) • (finDiscreteBDMatrix N Bbar Dbar * (1 + finAntiDiagJ N)) := by
  rw [finSymDiscreteBDMatrix_def, Matrix.mul_add, Matrix.mul_one, finMirrorDiscreteBDMatrix_def]

/-- Symmetrized eigenvalues `\kappa_S(n) = (1 / 2) (1 + (-1)^n) (1 - t_S \mathcal E(n))`
(`\eqref{eigvalS}`). -/
noncomputable def finSymKappa (E : ℕ → ℝ) (t_S : ℝ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 + (-1 : ℝ) ^ n) * (1 - t_S * E n)

lemma finSymKappa_def (E : ℕ → ℝ) (t_S : ℝ) :
    finSymKappa E t_S = fun n ↦ (1 / 2 : ℝ) * (1 + (-1 : ℝ) ^ n) * (1 - t_S * E n) := by rfl

@[simp, grind =]
lemma finSymKappa_apply (E : ℕ → ℝ) (t_S : ℝ) (n : ℕ) :
    finSymKappa E t_S n = (1 / 2 : ℝ) * (1 + (-1 : ℝ) ^ n) * (1 - t_S * E n) := by rfl

@[grind =]
theorem finSymKappa_odd (E : ℕ → ℝ) (t_S : ℝ) (n : ℕ) :
    finSymKappa E t_S (2 * n + 1) = 0 := by
  simp [finSymKappa_apply, pow_add, pow_mul]

@[grind =]
theorem finSymKappa_even (E : ℕ → ℝ) (t_S : ℝ) (n : ℕ) :
    finSymKappa E t_S (2 * n) = 1 - t_S * E (2 * n) := by
  simp [finSymKappa_apply, pow_mul]
  ring

/-- Antisymmetric part `\mathcal P^{AS}(x) = (1 / 2) (\mathcal P(x) - \mathcal P(N - x))`
(`line 1627`). -/
noncomputable def finAntisymPart (N : ℕ) (p : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  (1 / 2 : ℝ) • ((1 - finAntiDiagJ N).mulVec p)

lemma finAntisymPart_def (N : ℕ) (p : Fin (N + 1) → ℝ) :
    finAntisymPart N p = (1 / 2 : ℝ) • ((1 - finAntiDiagJ N).mulVec p) := by rfl

@[simp, grind =]
lemma finAntisymPart_apply (N : ℕ) (p : Fin (N + 1) → ℝ) (x : Fin (N + 1)) :
    finAntisymPart N p x = (1 / 2 : ℝ) * (p x - p x.rev) := by
  simp [finAntisymPart_def, Matrix.sub_mulVec]

lemma finAntisymPart_apply_sub (N : ℕ) (p : Fin (N + 1) → ℝ) (x : Fin (N + 1)) :
    finAntisymPart N p x = (1 / 2 : ℝ) * (p x - p ⟨N - (x : ℕ), by omega⟩) := by
  rw [finAntisymPart_apply]
  congr 2
  exact congrArg p (Fin.ext (by have := x.isLt; dsimp [Fin.rev]; omega))

/-- `L^S` is column-stochastic whenever `(Bbar, Dbar)` are admissible discrete BD rates. -/
theorem IsFinDiscreteBDRates.isColStochasticMatrix_sym
    (h : IsFinDiscreteBDRates N Bbar Dbar) :
    IsColStochasticMatrix (finSymDiscreteBDMatrix N Bbar Dbar) := by
  have hL := h.isColStochasticMatrix
  have hM := h.isColStochasticMatrix_mirror
  refine isColStochasticMatrix_iff.mpr ⟨fun x y ↦ ?_, fun y ↦ ?_⟩
  · rw [finSymDiscreteBDMatrix_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    exact mul_nonneg (by norm_num) (add_nonneg (hL.nonneg x y) (hM.nonneg x y))
  · simp_rw [finSymDiscreteBDMatrix_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      ← mul_sum, sum_add_distrib, hL.col_sum_eq_one y, hM.col_sum_eq_one y]
    norm_num

/-- One-step erasure of the antisymmetric part: `(L^S).mulVec \mathcal P^{AS} = 0`
(`lines 1627–1632`). -/
theorem finSymDiscreteBDMatrix_mulVec_finAntisymPart (N : ℕ) (Bbar Dbar : ℕ → ℝ)
    (p : Fin (N + 1) → ℝ) :
    (finSymDiscreteBDMatrix N Bbar Dbar).mulVec (finAntisymPart N p) = 0 := by
  rw [finSymDiscreteBDMatrix_eq_half_mul, finAntisymPart_def, Matrix.mulVec_smul,
    Matrix.smul_mulVec]
  have hidJ : (1 + finAntiDiagJ N) * (1 - finAntiDiagJ N) = 0 := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      finAntiDiagJ_mul_self]
    abel
  have hzero : (finDiscreteBDMatrix N Bbar Dbar * (1 + finAntiDiagJ N)) *
      (1 - finAntiDiagJ N) = 0 := by
    rw [Matrix.mul_assoc, hidJ, Matrix.mul_zero]
  rw [Matrix.mulVec_mulVec p (finDiscreteBDMatrix N Bbar Dbar * (1 + finAntiDiagJ N))
    (1 - finAntiDiagJ N), hzero, Matrix.zero_mulVec, smul_zero, smul_zero]

/-- Eigenvalue equation, `[-1, 1]` spectral bound, even-mode `ℓ`-step IVP expansion (`1 ≤ ℓ`,
`\eqref{dtbdsol2S}`), even-mode transition kernel (`1 ≤ ℓ`), and stationary relaxation for `L^S`
(`lines 1598–1624`). -/
theorem IsFinBDEigensystem.finSymDiscreteBD_ivp_and_transition
    (hSys : IsFinBDEigensystem N B D P E d) (hm : IsMirrorSymmetricRates N B D)
    {t_S : ℝ} (ht : 0 < t_S) (hbdd : ∀ x ≤ N, t_S * (B x + D x) < 1)
    (hpar : ∀ n ≤ N, ∀ x ≤ N, P n (N - x) = (-1 : ℝ) ^ n * P n x)
    (p₀ : Fin (N + 1) → ℝ) :
    let L_S := finSymDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let κ_S := finSymKappa E t_S
    (∀ n : Fin (N + 1),
      L_S.mulVec (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) =
        κ_S n • (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x)) ∧
      κ_S 0 = 1 ∧ (∀ n : Fin (N + 1), -1 ≤ κ_S n ∧ κ_S n ≤ 1) ∧
      (∀ n : Fin (N + 1), n ≠ 0 → |κ_S n| < 1) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → ∀ x : Fin (N + 1),
        ((L_S ^ ℓ).mulVec p₀) x = finPhiHat B D P d 0 x * ∑ k : Fin (N / 2 + 1),
          finExpansionCoeff N B D P d p₀ ⟨2 * (k : ℕ), by have hk := k.isLt; omega⟩ *
            (κ_S (2 * k)) ^ ℓ * finPhiHat B D P d (2 * k) x) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → ∀ x y : Fin (N + 1),
        (L_S ^ ℓ) x y = finPhiHat B D P d 0 x * (finPhiHat B D P d 0 y)⁻¹ *
          ∑ k : Fin (N / 2 + 1),
            (κ_S (2 * k)) ^ ℓ * finPhiHat B D P d (2 * k) x * finPhiHat B D P d (2 * k) y) ∧
      (IsFinProbDist p₀ → (∀ ℓ, IsFinProbDist ((L_S ^ ℓ).mulVec p₀)) ∧
        ∀ x, Tendsto (fun ℓ ↦ ((L_S ^ ℓ).mulVec p₀) x) atTop
          (𝓝 (finStationaryDist N B D x))) ∧
      ∀ x y, Tendsto (fun ℓ ↦ (L_S ^ ℓ) x y) atTop (𝓝 (finStationaryDist N B D x)) := by
  intro L_S κ_S
  have hDisc := finDiscreteBD_ivp_and_transition hSys ht hbdd p₀
  have hL_eig := hDisc.1
  have hκ_lt_all := hDisc.2.2.1
  have hM_eig : ∀ n : Fin (N + 1),
      (finMirrorDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)).mulVec
          (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) =
        ((-1 : ℝ) ^ (n : ℕ) * (1 - t_S * E n)) •
          (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) := fun n ↦
    (hSys.finMirrorDiscreteBDMatrix_eigenvector hm ht hbdd n
      (hpar n (Nat.le_of_lt_succ n.isLt))).1
  have hS_eig : ∀ n : Fin (N + 1),
      L_S.mulVec (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) =
        κ_S n • (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) := fun n ↦ by
    dsimp [L_S, κ_S]
    rw [finSymDiscreteBDMatrix_def, Matrix.smul_mulVec, Matrix.add_mulVec, hL_eig n, hM_eig n,
      ← add_smul, smul_smul, finSymKappa_apply]
    congr 1; ring
  have hκS0 : κ_S 0 = 1 := by simp [κ_S, finSymKappa_apply, hSys.E_zero]; norm_num
  have hStoch : IsColStochasticMatrix L_S :=
    (hSys.bd.isFinDiscreteBDRates_mul ht hbdd).isColStochasticMatrix_sym
  have hv_ne : ∀ n : Fin (N + 1),
      (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) ≠ 0 := by
    intro n h0
    have h00 : finPhiHat B D P d 0 0 * finPhiHat B D P d n 0 = 0 := by
      simpa using congr_fun h0 0
    have hnN : (n : ℕ) ≤ N := Nat.le_of_lt_succ n.isLt
    have h0n : finPhiHat B D P d n 0 = d n := by simpa using hSys.finPhiHat_at_zero hnN
    have hp : 0 < finPhiHat B D P d 0 0 * finPhiHat B D P d n 0 :=
      mul_pos (hSys.finPhiHat_zero_pos 0) (by rw [h0n]; exact hSys.d_pos hnN)
    linarith
  have hκS_Icc : ∀ n : Fin (N + 1), -1 ≤ κ_S n ∧ κ_S n ≤ 1 := fun n ↦
    hStoch.eigenvalue_mem_Icc (hv_ne n) (hS_eig n)
  have hκS_lt : ∀ n : Fin (N + 1), n ≠ 0 → |κ_S n| < 1 := by
    intro n hn0
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk2 : (n : ℕ) = 2 * k := by omega
      have hκ_eq : κ_S n = 1 - t_S * E n := by
        dsimp [κ_S]; rw [hk2, finSymKappa_even, ← hk2]
      rw [hκ_eq]; exact hκ_lt_all n hn0
    · have hκ_eq : κ_S n = 0 := by dsimp [κ_S]; rw [hk, finSymKappa_odd]
      rw [hκ_eq, abs_zero]; norm_num
  have hpow_all : ∀ (q₀ : Fin (N + 1) → ℝ) (ℓ : ℕ) (x : Fin (N + 1)),
      ((L_S ^ ℓ).mulVec q₀) x = finPhiHat B D P d 0 x * ∑ n : Fin (N + 1),
        finExpansionCoeff N B D P d q₀ n * (κ_S n) ^ ℓ * finPhiHat B D P d n x := by
    intro q₀ ℓ
    induction ℓ with
    | zero =>
      intro x; simpa [finContBDSol_apply] using (congr_fun (hSys.finContBDSol_zero q₀) x).symm
    | succ m ih =>
      intro x
      rw [pow_succ', ← Matrix.mulVec_mulVec, show (L_S ^ m).mulVec q₀ = ∑ n : Fin (N + 1),
          (finExpansionCoeff N B D P d q₀ n * (κ_S n) ^ m) •
            (fun z : Fin (N + 1) ↦ finPhiHat B D P d 0 z * finPhiHat B D P d n z) from by
        ext z; rw [ih z, mul_sum, Finset.sum_apply]
        exact sum_congr rfl fun n _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring,
        Matrix.mulVec_sum, Finset.sum_apply, mul_sum]
      refine sum_congr rfl fun n _ ↦ ?_
      rw [Matrix.mulVec_smul, hS_eig n, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        pow_succ]; ring
  have hsum_even : ∀ (q₀ : Fin (N + 1) → ℝ) (ℓ : ℕ), 1 ≤ ℓ → ∀ x : Fin (N + 1),
      (∑ n : Fin (N + 1), finExpansionCoeff N B D P d q₀ n * (κ_S n) ^ ℓ *
          finPhiHat B D P d n x) =
        ∑ k : Fin (N / 2 + 1),
          finExpansionCoeff N B D P d q₀ ⟨2 * (k : ℕ), by have hk := k.isLt; omega⟩ *
            (κ_S (2 * k)) ^ ℓ * finPhiHat B D P d (2 * k) x := by
    intro q₀ ℓ hℓ x
    have hsplit : (∑ n : Fin (N + 1), finExpansionCoeff N B D P d q₀ n * (κ_S n) ^ ℓ *
          finPhiHat B D P d n x) =
        ∑ n ∈ univ.filter (fun n : Fin (N + 1) ↦ Even (n : ℕ)),
          finExpansionCoeff N B D P d q₀ n * (κ_S n) ^ ℓ * finPhiHat B D P d n x := by
      symm; refine sum_filter_of_ne fun n _ hne ↦ ?_
      by_contra hnot
      have hodd : Odd (n : ℕ) := Nat.not_even_iff_odd.mp hnot
      rcases hodd with ⟨k, hk⟩
      have hκ0 : κ_S n = 0 := by dsimp [κ_S]; rw [hk, finSymKappa_odd]
      exact hne (by rw [hκ0, zero_pow (by omega : ℓ ≠ 0), mul_zero, zero_mul])
    rw [hsplit]
    symm
    refine sum_nbij (fun k : Fin (N / 2 + 1) ↦ ⟨2 * (k : ℕ), by have hk := k.isLt; omega⟩)
      (fun k _ ↦ by
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨k, by omega⟩)
      (fun k₁ _ k₂ _ h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; ext; omega)
      (fun n hn ↦ by
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hn
        rcases hn with ⟨k, hk⟩
        have hnN := n.isLt
        refine ⟨⟨k, by omega⟩, mem_coe.mpr (mem_univ _), ?_⟩
        ext; dsimp; omega)
      (fun _ _ ↦ rfl)
  have hpow_even : ∀ (q₀ : Fin (N + 1) → ℝ) (ℓ : ℕ), 1 ≤ ℓ → ∀ x : Fin (N + 1),
      ((L_S ^ ℓ).mulVec q₀) x = finPhiHat B D P d 0 x * ∑ k : Fin (N / 2 + 1),
        finExpansionCoeff N B D P d q₀ ⟨2 * (k : ℕ), by have hk := k.isLt; omega⟩ *
          (κ_S (2 * k)) ^ ℓ * finPhiHat B D P d (2 * k) x := fun q₀ ℓ hℓ x ↦ by
    rw [hpow_all q₀ ℓ x, hsum_even q₀ ℓ hℓ x]
  have htendsto : ∀ {q₀ : Fin (N + 1) → ℝ}, IsFinProbDist q₀ → ∀ x,
      Tendsto (fun ℓ ↦ ((L_S ^ ℓ).mulVec q₀) x) atTop (𝓝 (finStationaryDist N B D x)) := by
    intro q₀ hq₀ x
    simp_rw [hpow_all q₀ _ x]
    have hstat : finStationaryDist N B D x = finPhiHat B D P d 0 x *
        ∑ n : Fin (N + 1), if n = 0 then finPhiHat B D P d 0 x else 0 := by
      simp [← hSys.finPhiHat_zero_sq x, sq]
    rw [hstat]
    refine tendsto_const_nhds.mul (tendsto_sum_univ_sym fun n ↦ ?_)
    rcases eq_or_ne n 0 with rfl | hne
    · simp only [↓reduceIte, Fin.val_zero, hκS0, one_pow,
        hSys.finExpansionCoeff_zero_of_isFinProbDist hq₀, one_mul]
      exact tendsto_const_nhds
    · simpa [hne] using (tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (hκS_lt n hne))).mul tendsto_const_nhds
  refine ⟨hS_eig, hκS0, hκS_Icc, hκS_lt, fun ℓ hℓ x ↦ hpow_even p₀ ℓ hℓ x, fun ℓ hℓ x y ↦ ?_,
    fun hp₀ ↦ ⟨fun ℓ ↦ hStoch.isFinProbDist_pow_mulVec ℓ hp₀, htendsto hp₀⟩, fun x y ↦ ?_⟩
  · rw [← pow_mulVec_single_one L_S ℓ x y, hpow_even (Pi.single y 1) ℓ hℓ x, mul_assoc]
    congr 1; rw [mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
    have hcoeff :
        finExpansionCoeff N B D P d (Pi.single y 1) ⟨2 * (k : ℕ), by have hk := k.isLt; omega⟩ =
          finPhiHat B D P d (2 * k) y * (finPhiHat B D P d 0 y)⁻¹ := by
      simp [finExpansionCoeff_apply, Pi.single_apply]
    rw [hcoeff]; ring
  · simp_rw [← pow_mulVec_single_one L_S _ x y]
    exact htendsto (isFinProbDist_single y) x

/-- Explicit symmetric Krawtchouk (`p = 1 / 2`) mirror and symmetrized Markov systems. -/
theorem krawtchouk_mirror_and_sym (N : ℕ) {t_S : ℝ} (ht : 0 < t_S)
    (hbdd : ∀ x ≤ N, t_S * (krawtchoukB N (1 / 2) x + krawtchoukD (1 / 2) x) < 1)
    (p₀ : Fin (N + 1) → ℝ) :
    let B := krawtchoukB N (1 / 2); let D := krawtchoukD (1 / 2)
    let P := krawtchoukP N (1 / 2); let d := krawtchoukDNorm N (1 / 2)
    let L_M := finMirrorDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let L_S := finSymDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let κ_S := finSymKappa krawtchoukE t_S
    IsColStochasticMatrix L_M ∧ IsColStochasticMatrix L_S ∧
      (∀ n : Fin (N + 1), L_M.mulVec
        (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) =
          ((-1 : ℝ) ^ (n : ℕ) * (1 - t_S * krawtchoukE n)) •
            (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x)) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → ∀ x : Fin (N + 1),
        ((L_S ^ ℓ).mulVec p₀) x = finPhiHat B D P d 0 x * ∑ k : Fin (N / 2 + 1),
          finExpansionCoeff N B D P d p₀ ⟨2 * (k : ℕ), by have hk := k.isLt; omega⟩ *
            (κ_S (2 * k)) ^ ℓ * finPhiHat B D P d (2 * k) x) ∧
      L_S.mulVec (finAntisymPart N p₀) = 0 := by
  have hSys := krawtchouk_isFinBDEigensystem N (p := 1 / 2) (by norm_num) (by norm_num)
  have hm := krawtchouk_isMirrorSymmetricRates N
  have hpar : ∀ n ≤ N, ∀ x ≤ N,
      krawtchoukP N (1 / 2) n (N - x) = (-1 : ℝ) ^ n * krawtchoukP N (1 / 2) n x :=
    fun n hn x hx ↦ krawtchoukP_half_rev hn hx
  have hS := hSys.finSymDiscreteBD_ivp_and_transition hm ht hbdd hpar p₀
  have hDisc := hSys.bd.isFinDiscreteBDRates_mul ht hbdd
  exact ⟨hDisc.isColStochasticMatrix_mirror, hDisc.isColStochasticMatrix_sym,
    fun n ↦ (hSys.finMirrorDiscreteBDMatrix_eigenvector hm ht hbdd n
      (hpar n (Nat.le_of_lt_succ n.isLt))).1,
    fun ℓ hℓ x ↦ hS.2.2.2.2.1 ℓ hℓ x, finSymDiscreteBDMatrix_mulVec_finAntisymPart N _ _ p₀⟩

/-- Explicit symmetric Hahn (`a = b > 0`) mirror and symmetrized Markov systems. -/
theorem hahn_mirror_and_sym (N : ℕ) {a t_S : ℝ} (ha : 0 < a) (ht : 0 < t_S)
    (hbdd : ∀ x ≤ N, t_S * (hahnB N a x + hahnD N a x) < 1) (p₀ : Fin (N + 1) → ℝ) :
    let B := hahnB N a; let D := hahnD N a; let P := hahnP N a a
    let E := hahnE a a; let d := hahnDNorm N a a
    let L_M := finMirrorDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let L_S := finSymDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let κ_S := finSymKappa E t_S
    IsColStochasticMatrix L_M ∧ IsColStochasticMatrix L_S ∧
      (∀ n : Fin (N + 1), L_M.mulVec
        (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) =
          ((-1 : ℝ) ^ (n : ℕ) * (1 - t_S * E n)) •
            (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x)) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → ∀ x : Fin (N + 1),
        ((L_S ^ ℓ).mulVec p₀) x = finPhiHat B D P d 0 x * ∑ k : Fin (N / 2 + 1),
          finExpansionCoeff N B D P d p₀ ⟨2 * (k : ℕ), by have hk := k.isLt; omega⟩ *
            (κ_S (2 * k)) ^ ℓ * finPhiHat B D P d (2 * k) x) ∧
      L_S.mulVec (finAntisymPart N p₀) = 0 := by
  have hSys := hahn_isFinBDEigensystem N ha ha
  have hm := hahn_isMirrorSymmetricRates N a
  have hpar : ∀ n ≤ N, ∀ x ≤ N, hahnP N a a n (N - x) = (-1 : ℝ) ^ n * hahnP N a a n x :=
    fun n hn x hx ↦ hahnP_diag_rev ha hn hx
  have hS := hSys.finSymDiscreteBD_ivp_and_transition hm ht hbdd hpar p₀
  have hDisc := hSys.bd.isFinDiscreteBDRates_mul ht hbdd
  exact ⟨hDisc.isColStochasticMatrix_mirror, hDisc.isColStochasticMatrix_sym,
    fun n ↦ (hSys.finMirrorDiscreteBDMatrix_eigenvector hm ht hbdd n
      (hpar n (Nat.le_of_lt_succ n.isLt))).1,
    fun ℓ hℓ x ↦ hS.2.2.2.2.1 ℓ hℓ x, finSymDiscreteBDMatrix_mulVec_finAntisymPart N _ _ p₀⟩

end SymDiscreteBD

/-! ### 7. Dual systems (`§6.1`, `lines 1638–1652`) and Section 7 remarks (`1654–1661`) -/

section DualSystems

variable {N : ℕ} {B D Bbar Dbar : ℕ → ℝ} {P : ℕ → ℕ → ℝ} {E d : ℕ → ℝ}

/-- Dual birth rate `B^d(x) = D(N - x)` (`line 1647`). -/
def dualRatesB (N : ℕ) (D : ℕ → ℝ) (x : ℕ) : ℝ := D (N - x)

lemma dualRatesB_def (N : ℕ) (D : ℕ → ℝ) : dualRatesB N D = fun x ↦ D (N - x) := by rfl

@[simp, grind =]
lemma dualRatesB_apply (N : ℕ) (D : ℕ → ℝ) (x : ℕ) : dualRatesB N D x = D (N - x) := by rfl

/-- Dual death rate `D^d(x) = B(N - x)` (`line 1647`). -/
def dualRatesD (N : ℕ) (B : ℕ → ℝ) (x : ℕ) : ℝ := B (N - x)

lemma dualRatesD_def (N : ℕ) (B : ℕ → ℝ) : dualRatesD N B = fun x ↦ B (N - x) := by rfl

@[simp, grind =]
lemma dualRatesD_apply (N : ℕ) (B : ℕ → ℝ) (x : ℕ) : dualRatesD N B x = B (N - x) := by rfl

theorem dualRatesB_involutive (N : ℕ) (B : ℕ → ℝ) {x : ℕ} (hx : x ≤ N) :
    dualRatesB N (dualRatesD N B) x = B x := by
  simp [Nat.sub_sub_self hx]

theorem dualRatesD_involutive (N : ℕ) (D : ℕ → ℝ) {x : ℕ} (hx : x ≤ N) :
    dualRatesD N (dualRatesB N D) x = D x := by
  simp [Nat.sub_sub_self hx]

/-- Dual of admissible continuous-time BD rates is admissible. -/
theorem IsFinContBDRates.dual (h : IsFinContBDRates N B D) :
    IsFinContBDRates N (dualRatesB N D) (dualRatesD N B) := by
  refine isFinContBDRates_iff.mpr ⟨?_, ?_, fun x hx ↦ ?_, fun x hx1 hx2 ↦ ?_⟩
  · simpa [dualRatesD_apply] using h.B_last
  · simpa [dualRatesB_apply] using h.D_zero
  · rw [dualRatesB_apply]; exact h.D_pos (by omega) (Nat.sub_le N x)
  · rw [dualRatesD_apply]; exact h.B_pos (by omega)

/-- Dual of admissible discrete-time BD rates is admissible. -/
theorem IsFinDiscreteBDRates.dual (h : IsFinDiscreteBDRates N Bbar Dbar) :
    IsFinDiscreteBDRates N (dualRatesB N Dbar) (dualRatesD N Bbar) := by
  refine isFinDiscreteBDRates_iff.mpr ⟨?_, ?_, fun x hx ↦ ?_, fun x hx1 hx2 ↦ ?_, fun x hx ↦ ?_⟩
  · simpa [dualRatesD_apply] using h.Bbar_last
  · simpa [dualRatesB_apply] using h.Dbar_zero
  · rw [dualRatesB_apply]; exact h.Dbar_pos (by omega) (Nat.sub_le N x)
  · rw [dualRatesD_apply]; exact h.Bbar_pos (by omega)
  · rw [dualRatesB_apply, dualRatesD_apply, add_comm]; exact h.add_lt_one (Nat.sub_le N x)

/-- Conjugation `J L_{BD} J = L_{BD}^d` (`line 1642`). -/
theorem finContBDMatrix_conj_J (N : ℕ) (B D : ℕ → ℝ) :
    finAntiDiagJ N * finContBDMatrix N B D * finAntiDiagJ N =
      finContBDMatrix N (dualRatesB N D) (dualRatesD N B) :=
  finContBDMatrix_conj_J_raw N B D

/-- Conjugation `J L J = L^d` (`line 1642`). -/
theorem finDiscreteBDMatrix_conj_J (N : ℕ) (Bbar Dbar : ℕ → ℝ) :
    finAntiDiagJ N * finDiscreteBDMatrix N Bbar Dbar * finAntiDiagJ N =
      finDiscreteBDMatrix N (dualRatesB N Dbar) (dualRatesD N Bbar) :=
  finDiscreteBDMatrix_conj_J_raw N Bbar Dbar

/-- Conjugation `J \widetilde{\mathcal H} J = \widetilde{\mathcal H}^d`. -/
theorem finDiffMatrix_conj_J (N : ℕ) (B D : ℕ → ℝ) :
    finAntiDiagJ N * finDiffMatrix N B D * finAntiDiagJ N =
      finDiffMatrix N (dualRatesB N D) (dualRatesD N B) := by
  rw [finDiffMatrix_eq_neg_transpose, finDiffMatrix_eq_neg_transpose]
  have h := congrArg (fun M ↦ -Matrix.transpose M) (finContBDMatrix_conj_J N B D)
  simpa only [Matrix.transpose_mul, finAntiDiagJ_transpose, Matrix.mul_assoc,
    Matrix.mul_neg, Matrix.neg_mul] using h

/-- Dual-system eigenvector transport (`line 1650`): `J` maps eigenvectors of `L_{BD}`, `L`, and
`\widetilde{\mathcal H}` to eigenvectors of their duals with the same eigenvalues. -/
theorem finBD_dual_eigenvector_transfer (N : ℕ) (B D Bbar Dbar : ℕ → ℝ) (v : Fin (N + 1) → ℝ)
    (μ : ℝ) :
    ((finContBDMatrix N B D).mulVec v = μ • v ↔
      (finContBDMatrix N (dualRatesB N D) (dualRatesD N B)).mulVec ((finAntiDiagJ N).mulVec v) =
        μ • ((finAntiDiagJ N).mulVec v)) ∧
    ((finDiscreteBDMatrix N Bbar Dbar).mulVec v = μ • v ↔
      (finDiscreteBDMatrix N (dualRatesB N Dbar) (dualRatesD N Bbar)).mulVec
        ((finAntiDiagJ N).mulVec v) = μ • ((finAntiDiagJ N).mulVec v)) ∧
    ((finDiffMatrix N B D).mulVec v = μ • v ↔
      (finDiffMatrix N (dualRatesB N D) (dualRatesD N B)).mulVec ((finAntiDiagJ N).mulVec v) =
        μ • ((finAntiDiagJ N).mulVec v)) := by
  have helper : ∀ (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ),
      M.mulVec v = μ • v ↔
        (finAntiDiagJ N * M * finAntiDiagJ N).mulVec ((finAntiDiagJ N).mulVec v) =
          μ • ((finAntiDiagJ N).mulVec v) := fun M ↦ by
    have hvec : (finAntiDiagJ N * M * finAntiDiagJ N).mulVec ((finAntiDiagJ N).mulVec v) =
        (finAntiDiagJ N).mulVec (M.mulVec v) := by
      rw [← Matrix.mulVec_mulVec _ (finAntiDiagJ N * M) (finAntiDiagJ N),
        Matrix.mulVec_mulVec v (finAntiDiagJ N) (finAntiDiagJ N), finAntiDiagJ_mul_self,
        Matrix.one_mulVec, ← Matrix.mulVec_mulVec v (finAntiDiagJ N) M]
    rw [hvec]
    constructor
    · intro hM; rw [hM, Matrix.mulVec_smul]
    · intro hJM
      have h' := congrArg (finAntiDiagJ N).mulVec hJM
      rwa [Matrix.mulVec_mulVec, finAntiDiagJ_mul_self, Matrix.one_mulVec,
        Matrix.mulVec_smul, Matrix.mulVec_mulVec, finAntiDiagJ_mul_self, Matrix.one_mulVec] at h'
  exact ⟨finContBDMatrix_conj_J N B D ▸ helper (finContBDMatrix N B D),
    finDiscreteBDMatrix_conj_J N Bbar Dbar ▸ helper (finDiscreteBDMatrix N Bbar Dbar),
    finDiffMatrix_conj_J N B D ▸ helper (finDiffMatrix N B D)⟩

/-- Ground-state norm symmetry of dual systems: `\phi_0^d(x)^2 \propto \phi_0(N - x)^2`. -/
theorem IsFinContBDRates.dual_finPhi0_sq_mul (h : IsFinContBDRates N B D) {x : ℕ}
    (hx : x ≤ N) :
    (finPhi0 (dualRatesB N D) (dualRatesD N B) x) ^ 2 * (finPhi0 B D N) ^ 2 =
      (finPhi0 B D (N - x)) ^ 2 := by
  rw [h.dual.finPhi0_sq hx, h.finPhi0_sq le_rfl, h.finPhi0_sq (Nat.sub_le N x)]
  have hsplit : (∏ y ∈ range N, (B y / D (y + 1))) =
      (∏ y ∈ range (N - x), (B y / D (y + 1))) *
        ∏ y ∈ range x, (B (N - x + y) / D (N - x + y + 1)) := by
    have hNx : N - x + x = N := Nat.sub_add_cancel hx
    nth_rw 1 [← hNx]
    exact prod_range_add (fun y ↦ B y / D (y + 1)) (N - x) x
  have htail : (∏ y ∈ range x, (dualRatesB N D y / dualRatesD N B (y + 1))) *
      (∏ y ∈ range x, (B (N - x + y) / D (N - x + y + 1))) = 1 := by
    rw [← prod_range_reflect (fun y ↦ dualRatesB N D y / dualRatesD N B (y + 1)) x,
      ← prod_mul_distrib]
    refine prod_eq_one fun y hy ↦ ?_
    have hyx : y < x := mem_range.mp hy
    simp only [dualRatesB_apply, dualRatesD_apply]
    have h1 : N - (x - 1 - y) = N - x + y + 1 := by omega
    have h2 : N - (x - 1 - y + 1) = N - x + y := by omega
    rw [h1, h2]
    have hBne := (h.B_pos (by omega : N - x + y < N)).ne'
    have hDne := (h.D_pos (by omega : 1 ≤ N - x + y + 1) (by omega)).ne'
    field_simp [hBne, hDne]
  calc (∏ y ∈ range x, (dualRatesB N D y / dualRatesD N B (y + 1))) *
        (∏ y ∈ range N, (B y / D (y + 1)))
      = (∏ y ∈ range (N - x), (B y / D (y + 1))) *
          ((∏ y ∈ range x, (dualRatesB N D y / dualRatesD N B (y + 1))) *
            ∏ y ∈ range x, (B (N - x + y) / D (N - x + y + 1))) := by rw [hsplit]; ring
    _ = ∏ y ∈ range (N - x), (B y / D (y + 1)) := by rw [htail, mul_one]

/-- Self-duality criterion (`line 1652`): `(B, D)` is mirror symmetric iff its dual rates agree
with `(B, D)` on `{0, ..., N}`. -/
theorem isMirrorSymmetricRates_iff_dual (N : ℕ) (B D : ℕ → ℝ) :
    IsMirrorSymmetricRates N B D ↔
      ∀ x ≤ N, dualRatesB N D x = B x ∧ dualRatesD N B x = D x := by
  rfl

end DualSystems

/-! ### 8. Concrete non-vacuity witnesses (`N = 2` Krawtchouk and Hahn) -/

section Witnesses

/-- Concrete non-vacuity witness for symmetric Krawtchouk (`N = 2`, `p = 1 / 2`, `t_S = 1 / 2`):
explicit matrix `L^S`, eigenvalues `κ_S = (1, 0, 0)`, and 1-step exact stationary convergence for
every initial probability distribution `p₀`. -/
theorem mirrorSymmetric_krawtchouk_witness :
    let B := krawtchoukB 2 (1 / 2); let D := krawtchoukD (1 / 2)
    let L_S := finSymDiscreteBDMatrix 2 (fun z ↦ (1 / 2 : ℝ) * B z) (fun z ↦ (1 / 2 : ℝ) * D z)
    let κ_S := finSymKappa krawtchoukE (1 / 2)
    IsMirrorSymmetricRates 2 B D ∧
      IsColStochasticMatrix L_S ∧
      L_S = !![1 / 4, 1 / 4, 1 / 4; 1 / 2, 1 / 2, 1 / 2; 1 / 4, 1 / 4, 1 / 4] ∧
      κ_S 0 = 1 ∧ κ_S 1 = 0 ∧ κ_S 2 = 0 ∧
      (∀ p₀ : Fin 3 → ℝ, IsFinProbDist p₀ → L_S.mulVec p₀ = ![1 / 4, 1 / 2, 1 / 4]) := by
  intro B D L_S κ_S
  have hm := krawtchouk_isMirrorSymmetricRates 2
  have hbdd : ∀ x ≤ 2, (1 / 2 : ℝ) * (B x + D x) < 1 := fun x hx ↦ by
    interval_cases x <;> norm_num [B, D, krawtchoukB_apply, krawtchoukD_apply]
  have hStoch :=
    ((krawtchouk_isFinContBDRates (N := 2) (by norm_num) (by norm_num)).isFinDiscreteBDRates_mul
      (by norm_num) hbdd).isColStochasticMatrix_sym
  have hLS : L_S = !![1 / 4, 1 / 4, 1 / 4; 1 / 2, 1 / 2, 1 / 2; 1 / 4, 1 / 4, 1 / 4] := by
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp [L_S, finSymDiscreteBDMatrix_apply, finDiscreteBDMatrix_apply, B, D,
        krawtchoukB_apply, krawtchoukD_apply] <;>
      norm_num
  have hκ0 : κ_S 0 = 1 := by norm_num [κ_S, finSymKappa_apply, krawtchoukE_apply]
  have hκ1 : κ_S 1 = 0 := by norm_num [κ_S, finSymKappa_apply, krawtchoukE_apply]
  have hκ2 : κ_S 2 = 0 := by norm_num [κ_S, finSymKappa_apply, krawtchoukE_apply]
  refine ⟨hm, hStoch, hLS, hκ0, hκ1, hκ2, fun p₀ hp₀ ↦ ?_⟩
  rw [hLS]
  have hsum : p₀ 0 + p₀ 1 + p₀ 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hp₀.sum_eq_one
  ext x
  fin_cases x <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith

/-- Concrete non-vacuity witness for symmetric Hahn (`N = 2`, `a = b = 1`, `t_S = 1 / 8`):
mirror symmetry, stochasticity of `L^M` and `L^S`, eigenvalues `κ_S(0) = 1`, `κ_S(1) = 0`,
`κ_S(2) = 1 / 4`, and antisymmetric erasure `L^S P^{AS} = 0`. -/
theorem mirrorSymmetric_hahn_witness :
    let B := hahnB 2 1; let D := hahnD 2 1; let E := hahnE 1 1
    let L_M := finMirrorDiscreteBDMatrix 2 (fun z ↦ (1 / 8 : ℝ) * B z) (fun z ↦ (1 / 8 : ℝ) * D z)
    let L_S := finSymDiscreteBDMatrix 2 (fun z ↦ (1 / 8 : ℝ) * B z) (fun z ↦ (1 / 8 : ℝ) * D z)
    let κ_S := finSymKappa E (1 / 8)
    IsMirrorSymmetricRates 2 B D ∧
      IsColStochasticMatrix L_M ∧
      IsColStochasticMatrix L_S ∧
      κ_S 0 = 1 ∧ κ_S 1 = 0 ∧ κ_S 2 = 1 / 4 ∧
      (∀ p₀ : Fin 3 → ℝ, L_S.mulVec (finAntisymPart 2 p₀) = 0) := by
  intro B D E L_M L_S κ_S
  have hm := hahn_isMirrorSymmetricRates 2 1
  have hbdd : ∀ x ≤ 2, (1 / 8 : ℝ) * (B x + D x) < 1 := fun x hx ↦ by
    interval_cases x <;> norm_num [B, D, hahnB_apply, hahnD_apply]
  have hDisc :=
    (hahn_isFinContBDRates (N := 2) (by norm_num) (by norm_num)).isFinDiscreteBDRates_mul
      (by norm_num) hbdd
  have hκ0 : κ_S 0 = 1 := by dsimp [κ_S, E]; norm_num [finSymKappa_apply, hahnE_apply]
  have hκ1 : κ_S 1 = 0 := by dsimp [κ_S, E]; norm_num [finSymKappa_apply, hahnE_apply]
  have hκ2 : κ_S 2 = 1 / 4 := by dsimp [κ_S, E]; norm_num [finSymKappa_apply, hahnE_apply]
  exact ⟨hm, hDisc.isColStochasticMatrix_mirror, hDisc.isColStochasticMatrix_sym,
    hκ0, hκ1, hκ2, fun p₀ ↦ finSymDiscreteBDMatrix_mulVec_finAntisymPart 2 _ _ p₀⟩

end Witnesses

end Papers.arxiv_2106_03284
