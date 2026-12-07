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

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2106_03284.NatBirthDeath

/-!
# Bounded Symmetric Jacobi Operators and Cyclic-`e₀` Completeness on `ℓ²(ℕ)`

Formalization under standard Lean axioms of the Hilbert-space spectral theory of the semi-infinite
Jacobi operator `\mathcal H` in Section 3 (`Discrete time Birth and Death process`) of Ryu Sasaki,
*Exactly solvable discrete time birth and death processes*, `arXiv:2106.03284v1`
(`main.tex`, lines 432–623), on `ℓ²(ℕ)` (`lp (fun _ : ℕ ↦ ℝ) 2`):

1. **Bounded symmetric continuous linear realization of `\mathcal H` on `ℓ²(ℕ)`**:
   `natSymHamiltonianCLM` when `B x + D x ≤ M`, expanded inner product formula, real symmetry,
   quadratic-form factorization (`∑' x, (natUpperAOp B D ψ x)^2`) and upper bound (`2 * M * ‖ψ‖^2`),
   eigenvalue bounds `0 ≤ E ≤ 2 * M`, strict positivity `0 < E` orthogonal to `natPhi0`, and
   orthogonality of distinct-eigenvalue eigenfunctions.
2. **Master Jacobi cyclic-`e₀` completeness theorem (`natJacobiHilbertBasis`)**:
   any orthonormal `ℓ²(ℕ)` eigenfamily `{u α}_{α : ι}` satisfying `HasSum (fun α ↦ (u α 0) ^ 2) 1`
   forms a complete `HilbertBasis ι ℝ (lp (fun _ : ℕ ↦ ℝ) 2)`, yielding pointwise resolution of the
   identity, Parseval expansion, and the spectral representation of `natSymHamiltonianEntry`.

## Main declarations

* `Papers.arxiv_2106_03284.natSymHamiltonianCLM`,
  `Papers.arxiv_2106_03284.inner_natSymHamiltonianCLM_eq_tsum`,
  `Papers.arxiv_2106_03284.natSymHamiltonianCLM_symm`,
  `Papers.arxiv_2106_03284.inner_natSymHamiltonianCLM_self`,
  `Papers.arxiv_2106_03284.inner_natSymHamiltonianCLM_self_le`,
  `Papers.arxiv_2106_03284.IsNatContBDRates.eigenvalue_mem_Icc_of_natSymHamiltonianOp`,
  `Papers.arxiv_2106_03284.IsNatContBDRates.eigenvalue_pos_of_orthogonal_natPhi0`,
  `Papers.arxiv_2106_03284.IsNatContBDRates.tsum_mul_eq_zero_of_natSymHamiltonianOp_eq`,
  `Papers.arxiv_2106_03284.IsNatContBDRates.tsum_natPhi0_sq_mul_eq_zero_of_natDiffOp_eq`.
* `Papers.arxiv_2106_03284.natJacobiHilbertBasis`,
  `Papers.arxiv_2106_03284.natJacobiHilbertBasis_apply`,
  `Papers.arxiv_2106_03284.natJacobiHilbertBasis_hasSum_mul`,
  `Papers.arxiv_2106_03284.natJacobiHilbertBasis_hasSum_parseval`,
  `Papers.arxiv_2106_03284.natJacobiHilbertBasis_hasSum_symHamiltonianEntry`.

## Source correspondence

`main.tex`, Section 3 (`\label{sec:dtbd}`, lines 432–623):
* `\label{Hdef}`,
  `\label{normphin}` (`lines 438–515`): `natSymHamiltonianCLM` through
  `IsNatContBDRates.tsum_natPhi0_sq_mul_eq_zero_of_natDiffOp_eq`.
* `\label{theo3}`, `\label{Hspe}` (`lines 548–623`): `natJacobiHilbertBasis`,
  `natJacobiHilbertBasis_hasSum_mul`, `natJacobiHilbertBasis_hasSum_parseval`,
  `natJacobiHilbertBasis_hasSum_symHamiltonianEntry`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_03284

open Filter
open scoped BigOperators ENNReal InnerProductSpace Topology lp

/-! ### 1. Bounded symmetric realization of `\mathcal H` on `ℓ²(ℕ)` -/

section BoundedJacobi

variable {B D : ℕ → ℝ} {M : ℝ}

private lemma sqrt_mul_le_of_add_le {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haM : a ≤ M) (hbM : b ≤ M) : Real.sqrt (a * b) ≤ M := by
  have hM0 : 0 ≤ M := ha.trans haM
  calc
    Real.sqrt (a * b) ≤ Real.sqrt (M * M) := Real.sqrt_le_sqrt (mul_le_mul haM hbM hb hM0)
    _ = M := Real.sqrt_mul_self hM0

lemma memℓp_two_iff_summable_sq {ι : Type*} {f : ι → ℝ} :
    Memℓp f 2 ↔ Summable (fun x ↦ (f x) ^ 2) := by
  rw [memℓp_gen_iff (by norm_num)]
  simp [ENNReal.toReal_ofNat, Real.norm_eq_abs]

lemma summable_abs_mul_of_memℓp_two {ι : Type*} {f g : ι → ℝ} (hf : Memℓp f 2)
    (hg : Memℓp g 2) : Summable (fun x ↦ |f x * g x|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun x ↦ ?_)
    ((memℓp_two_iff_summable_sq.mp hf).add (memℓp_two_iff_summable_sq.mp hg))
  rw [abs_mul]
  nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]

lemma summable_mul_of_memℓp_two {ι : Type*} {f g : ι → ℝ} (hf : Memℓp f 2) (hg : Memℓp g 2) :
    Summable (fun x ↦ f x * g x) :=
  (summable_abs_mul_of_memℓp_two hf hg).of_abs

private lemma memℓp_two_mul_of_abs_le {g ψ : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ x, |g x| ≤ C) (hψ : Memℓp ψ 2) : Memℓp (fun x ↦ g x * ψ x) 2 := by
  rw [memℓp_two_iff_summable_sq]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun x ↦ ?_)
    ((memℓp_two_iff_summable_sq.mp hψ).mul_left (C ^ 2))
  rw [mul_pow]
  have hg_sq : (g x) ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs (g x), ← sq_abs C, abs_of_nonneg hC]
    exact pow_le_pow_left₀ (abs_nonneg _) (hg x) 2
  exact mul_le_mul_of_nonneg_right hg_sq (sq_nonneg _)

private lemma memℓp_two_shift_succ {f : ℕ → ℝ} (hf : Memℓp f 2) :
    Memℓp (fun x ↦ f (x + 1)) 2 := by
  rw [memℓp_two_iff_summable_sq] at hf ⊢
  exact (summable_nat_add_iff 1).mpr hf

private lemma memℓp_two_shift_pred {f : ℕ → ℝ} (hf : Memℓp f 2) :
    Memℓp (fun x ↦ if x = 0 then 0 else f (x - 1)) 2 := by
  rw [memℓp_two_iff_summable_sq] at hf ⊢
  rw [← summable_nat_add_iff 1]
  simpa using hf

lemma memℓp_two_natUpperAOp (hB : ∀ x, 0 ≤ B x) (hD : ∀ x, 0 ≤ D x)
    (hM : ∀ x, B x + D x ≤ M) {ψ : ℕ → ℝ} (hψ : Memℓp ψ 2) :
    Memℓp (natUpperAOp B D ψ) 2 := by
  have h1 : Memℓp (fun x ↦ Real.sqrt (B x) * ψ x) 2 :=
    memℓp_two_mul_of_abs_le (Real.sqrt_nonneg M) (fun x ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((le_add_of_nonneg_right (hD x)).trans (hM x))) hψ
  have h2 : Memℓp (fun x ↦ Real.sqrt (D (x + 1)) * ψ (x + 1)) 2 :=
    memℓp_two_mul_of_abs_le (Real.sqrt_nonneg M) (fun x ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((le_add_of_nonneg_left (hB (x + 1))).trans (hM (x + 1))))
      (memℓp_two_shift_succ hψ)
  rw [natUpperAOp_def]
  exact h1.sub h2

lemma memℓp_two_natSymHamiltonianOp (hB : ∀ x, 0 ≤ B x) (hD : ∀ x, 0 ≤ D x)
    (hM : ∀ x, B x + D x ≤ M) {ψ : ℕ → ℝ} (hψ : Memℓp ψ 2) :
    Memℓp (natSymHamiltonianOp B D ψ) 2 := by
  have hM0 : 0 ≤ M := le_trans (add_nonneg (hB 0) (hD 0)) (hM 0)
  have h1 : Memℓp (fun x ↦ (B x + D x) * ψ x) 2 :=
    memℓp_two_mul_of_abs_le hM0
      (fun x ↦ by rw [abs_of_nonneg (add_nonneg (hB x) (hD x))]; exact hM x) hψ
  have h2 : Memℓp (fun x ↦ Real.sqrt (B x * D (x + 1)) * ψ (x + 1)) 2 :=
    memℓp_two_mul_of_abs_le hM0 (fun x ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact sqrt_mul_le_of_add_le (hB x) (hD (x + 1))
        ((le_add_of_nonneg_right (hD x)).trans (hM x))
        ((le_add_of_nonneg_left (hB (x + 1))).trans (hM (x + 1))))
      (memℓp_two_shift_succ hψ)
  have h3 : Memℓp (fun x ↦
      (if x = 0 then 0 else Real.sqrt (B (x - 1) * D x)) *
        (if x = 0 then 0 else ψ (x - 1))) 2 :=
    memℓp_two_mul_of_abs_le hM0 (fun x ↦ by
      rcases eq_or_ne x 0 with rfl | hne
      · simpa using hM0
      · simp only [hne, ↓reduceIte, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact sqrt_mul_le_of_add_le (hB (x - 1)) (hD x)
          ((le_add_of_nonneg_right (hD (x - 1))).trans (hM (x - 1)))
          ((le_add_of_nonneg_left (hB x)).trans (hM x)))
      (memℓp_two_shift_pred hψ)
  have hfn : natSymHamiltonianOp B D ψ =
      fun x ↦ (B x + D x) * ψ x - Real.sqrt (B x * D (x + 1)) * ψ (x + 1) -
        (if x = 0 then 0 else Real.sqrt (B (x - 1) * D x)) *
          (if x = 0 then 0 else ψ (x - 1)) := by
    ext x; rw [natSymHamiltonianOp_apply]
    rcases eq_or_ne x 0 with rfl | hne <;> simp [*]
  rw [hfn]; exact (h1.sub h2).sub h3

private lemma norm_natSymHamiltonianOp_le_three_mul (hB : ∀ x, 0 ≤ B x) (hD : ∀ x, 0 ≤ D x)
    (hM : ∀ x, B x + D x ≤ M) (ψ : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖(⟨natSymHamiltonianOp B D ψ, memℓp_two_natSymHamiltonianOp hB hD hM ψ.2⟩ :
      lp (fun _ : ℕ ↦ ℝ) 2)‖ ≤ 3 * M * ‖ψ‖ := by
  have hM0 : 0 ≤ M := le_trans (add_nonneg (hB 0) (hD 0)) (hM 0)
  have hpR : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine lp.norm_le_of_tsum_le hpR (mul_nonneg (by positivity) (norm_nonneg ψ)) ?_
  have hnorm_sq : ∑' x, (ψ x) ^ 2 = ‖ψ‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.norm_eq_abs] using (lp.norm_rpow_eq_tsum hpR ψ).symm
  have hsum_ψ : Summable (fun x ↦ (ψ x) ^ 2) := memℓp_two_iff_summable_sq.mp ψ.2
  have hsum_succ : Summable (fun x ↦ (ψ (x + 1)) ^ 2) := (summable_nat_add_iff 1).mpr hsum_ψ
  have htsum_succ : ∑' x, (ψ (x + 1)) ^ 2 ≤ ∑' x, (ψ x) ^ 2 := by
    rw [hsum_ψ.tsum_eq_zero_add]; exact le_add_of_nonneg_left (sq_nonneg _)
  have hsum_pred : Summable (fun x ↦ if x = 0 then (0 : ℝ) else (ψ (x - 1)) ^ 2) := by
    rw [← summable_nat_add_iff 1]; simpa using hsum_ψ
  have htsum_pred : (∑' x, if x = 0 then (0 : ℝ) else (ψ (x - 1)) ^ 2) = ∑' x, (ψ x) ^ 2 := by
    rw [hsum_pred.tsum_eq_zero_add]; simp
  have hterm : ∀ x, ‖natSymHamiltonianOp B D ψ x‖ ^ (2 : ℝ≥0∞).toReal ≤
      3 * (M ^ 2 * (ψ x) ^ 2 + M ^ 2 * (ψ (x + 1)) ^ 2 +
        M ^ 2 * (if x = 0 then (0 : ℝ) else (ψ (x - 1)) ^ 2)) := fun x ↦ by
    have hpow : ‖natSymHamiltonianOp B D ψ x‖ ^ (2 : ℝ≥0∞).toReal =
        (natSymHamiltonianOp B D ψ x) ^ 2 := by simp [ENNReal.toReal_ofNat, Real.norm_eq_abs]
    rw [hpow, natSymHamiltonianOp_apply]
    set u := (B x + D x) * ψ x
    set v := Real.sqrt (B x * D (x + 1)) * ψ (x + 1)
    set w := if x = 0 then 0 else Real.sqrt (B (x - 1) * D x) * ψ (x - 1)
    have huvw : (u - v - w) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2 + w ^ 2) := by
      nlinarith [sq_nonneg (u + v), sq_nonneg (u + w), sq_nonneg (v - w)]
    have hu : u ^ 2 ≤ M ^ 2 * (ψ x) ^ 2 := by
      have hle : |B x + D x| ≤ M := by
        rw [abs_of_nonneg (add_nonneg (hB x) (hD x))]; exact hM x
      rw [show u ^ 2 = (B x + D x) ^ 2 * (ψ x) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by rwa [abs_of_nonneg hM0])) (sq_nonneg _)
    have hv : v ^ 2 ≤ M ^ 2 * (ψ (x + 1)) ^ 2 := by
      have hsq := sqrt_mul_le_of_add_le (hB x) (hD (x + 1))
        ((le_add_of_nonneg_right (hD x)).trans (hM x))
        ((le_add_of_nonneg_left (hB (x + 1))).trans (hM (x + 1)))
      rw [show v ^ 2 = (Real.sqrt (B x * D (x + 1))) ^ 2 * (ψ (x + 1)) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2) (sq_nonneg _)
    have hw : w ^ 2 ≤ M ^ 2 * (if x = 0 then (0 : ℝ) else (ψ (x - 1)) ^ 2) := by
      rcases eq_or_ne x 0 with rfl | hne
      · simp [w]
      · simp only [w, hne, ↓reduceIte]
        have hsq := sqrt_mul_le_of_add_le (hB (x - 1)) (hD x)
          ((le_add_of_nonneg_right (hD (x - 1))).trans (hM (x - 1)))
          ((le_add_of_nonneg_left (hB x)).trans (hM x))
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2) (sq_nonneg _)
    nlinarith
  have hrhs_sum : Summable (fun x ↦ 3 * (M ^ 2 * (ψ x) ^ 2 + M ^ 2 * (ψ (x + 1)) ^ 2 +
      M ^ 2 * (if x = 0 then (0 : ℝ) else (ψ (x - 1)) ^ 2))) :=
    (((hsum_ψ.mul_left _).add (hsum_succ.mul_left _)).add (hsum_pred.mul_left _)).mul_left 3
  have hlhs_sum := (memℓp_two_natSymHamiltonianOp hB hD hM ψ.2).summable hpR
  rw [show (3 * M * ‖ψ‖) ^ (2 : ℝ≥0∞).toReal = (3 * M * ‖ψ‖) ^ 2 by simp [ENNReal.toReal_ofNat]]
  calc
    ∑' x, ‖natSymHamiltonianOp B D ψ x‖ ^ (2 : ℝ≥0∞).toReal
      ≤ ∑' x, 3 * (M ^ 2 * (ψ x) ^ 2 + M ^ 2 * (ψ (x + 1)) ^ 2 +
          M ^ 2 * (if x = 0 then (0 : ℝ) else (ψ (x - 1)) ^ 2)) :=
        Summable.tsum_le_tsum hterm hlhs_sum hrhs_sum
    _ = 3 * (M ^ 2 * ∑' x, (ψ x) ^ 2 + M ^ 2 * ∑' x, (ψ (x + 1)) ^ 2 +
          M ^ 2 * ∑' x, (if x = 0 then (0 : ℝ) else (ψ (x - 1)) ^ 2)) := by
        rw [tsum_mul_left, Summable.tsum_add ((hsum_ψ.mul_left _).add (hsum_succ.mul_left _))
          (hsum_pred.mul_left _), Summable.tsum_add (hsum_ψ.mul_left _) (hsum_succ.mul_left _),
          tsum_mul_left, tsum_mul_left, tsum_mul_left]
    _ ≤ 3 * (M ^ 2 * ‖ψ‖ ^ 2 + M ^ 2 * ‖ψ‖ ^ 2 + M ^ 2 * ‖ψ‖ ^ 2) := by
        rw [htsum_pred, hnorm_sq]
        have hle : M ^ 2 * ∑' x, (ψ (x + 1)) ^ 2 ≤ M ^ 2 * ‖ψ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hnorm_sq ▸ htsum_succ) (sq_nonneg M)
        nlinarith [sq_nonneg M, sq_nonneg ‖ψ‖]
    _ = (3 * M * ‖ψ‖) ^ 2 := by ring

/-- Bounded symmetric continuous linear operator `\mathcal H : \ell^2(\mathbb N) \toL[\mathbb R]
\ell^2(\mathbb N)` induced by `natSymHamiltonianOp B D` when `0 ≤ B x`, `0 ≤ D x`, and
`B x + D x ≤ M`. -/
noncomputable def natSymHamiltonianCLM (hB : ∀ x, 0 ≤ B x) (hD : ∀ x, 0 ≤ D x)
    (hM : ∀ x, B x + D x ≤ M) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨natSymHamiltonianOp B D ψ, memℓp_two_natSymHamiltonianOp hB hD hM ψ.2⟩
      map_add' := fun φ ψ ↦ by ext x; exact natSymHamiltonianOp_add B D φ ψ x
      map_smul' := fun c ψ ↦ by ext x; exact natSymHamiltonianOp_const_mul B D c ψ x }
    (3 * M) (norm_natSymHamiltonianOp_le_three_mul hB hD hM)

@[simp, grind =]
lemma natSymHamiltonianCLM_apply (hB : ∀ x, 0 ≤ B x) (hD : ∀ x, 0 ≤ D x)
    (hM : ∀ x, B x + D x ≤ M) (ψ : lp (fun _ : ℕ ↦ ℝ) 2) (x : ℕ) :
    natSymHamiltonianCLM hB hD hM ψ x = natSymHamiltonianOp B D ψ x := by rfl

/-- Expanded inner product formula for `natSymHamiltonianCLM` on `ℓ²(ℕ)`. -/
theorem inner_natSymHamiltonianCLM_eq_tsum (hB : ∀ x, 0 ≤ B x) (hD : ∀ x, 0 ≤ D x)
    (hM : ∀ x, B x + D x ≤ M) (φ ψ : lp (fun _ : ℕ ↦ ℝ) 2) :
    inner ℝ (natSymHamiltonianCLM hB hD hM φ) ψ =
      ∑' x, ((B x + D x) * φ x * ψ x -
        Real.sqrt (B x * D (x + 1)) * (φ (x + 1) * ψ x + φ x * ψ (x + 1))) := by
  have hM0 : 0 ≤ M := le_trans (add_nonneg (hB 0) (hD 0)) (hM 0)
  have hs1 : Summable (fun x ↦ (B x + D x) * φ x * ψ x) :=
    summable_mul_of_memℓp_two
      (memℓp_two_mul_of_abs_le hM0
        (fun x ↦ by rw [abs_of_nonneg (add_nonneg (hB x) (hD x))]; exact hM x) φ.2) ψ.2
  have hs2 : Summable (fun x ↦ Real.sqrt (B x * D (x + 1)) * φ (x + 1) * ψ x) :=
    summable_mul_of_memℓp_two
      (memℓp_two_mul_of_abs_le hM0 (fun x ↦ by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact sqrt_mul_le_of_add_le (hB x) (hD (x + 1))
          ((le_add_of_nonneg_right (hD x)).trans (hM x))
          ((le_add_of_nonneg_left (hB (x + 1))).trans (hM (x + 1))))
        (memℓp_two_shift_succ φ.2)) ψ.2
  have hs3_mem :
      Memℓp (fun x ↦ if x = 0 then 0 else Real.sqrt (B (x - 1) * D x) * φ (x - 1)) 2 := by
    have hprod := memℓp_two_mul_of_abs_le (ψ := fun x ↦ if x = 0 then 0 else φ (x - 1)) hM0
      (g := fun x ↦ if x = 0 then 0 else Real.sqrt (B (x - 1) * D x))
      (fun x ↦ by
        rcases eq_or_ne x 0 with rfl | hne
        · simpa using hM0
        · simp only [hne, ↓reduceIte, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact sqrt_mul_le_of_add_le (hB (x - 1)) (hD x)
            ((le_add_of_nonneg_right (hD (x - 1))).trans (hM (x - 1)))
            ((le_add_of_nonneg_left (hB x)).trans (hM x)))
      (memℓp_two_shift_pred φ.2)
    have hfn : (fun x ↦ if x = 0 then 0 else Real.sqrt (B (x - 1) * D x) * φ (x - 1)) =
        fun x ↦ (if x = 0 then 0 else Real.sqrt (B (x - 1) * D x)) *
          (if x = 0 then 0 else φ (x - 1)) := by
      ext x; rcases eq_or_ne x 0 with rfl | hne <;> simp [*]
    rwa [hfn]
  have hs3 : Summable (fun x ↦
      (if x = 0 then 0 else Real.sqrt (B (x - 1) * D x) * φ (x - 1)) * ψ x) :=
    summable_mul_of_memℓp_two hs3_mem ψ.2
  have hs3_shift : (∑' x, (if x = 0 then 0 else Real.sqrt (B (x - 1) * D x) * φ (x - 1)) * ψ x) =
      ∑' x, Real.sqrt (B x * D (x + 1)) * φ x * ψ (x + 1) := by
    rw [hs3.tsum_eq_zero_add]; simp
  have hs3' : Summable (fun x ↦ Real.sqrt (B x * D (x + 1)) * φ x * ψ (x + 1)) := by
    have hiff : (fun x ↦ Real.sqrt (B x * D (x + 1)) * φ x * ψ (x + 1)) =
        fun x ↦ (if x + 1 = 0 then 0 else Real.sqrt (B (x + 1 - 1) * D (x + 1)) *
          φ (x + 1 - 1)) * ψ (x + 1) := by ext x; simp
    rw [hiff]; exact (summable_nat_add_iff 1).mpr hs3
  have hfn : (fun x ↦ inner ℝ (natSymHamiltonianCLM hB hD hM φ x) (ψ x)) =
      fun x ↦ ((B x + D x) * φ x * ψ x - Real.sqrt (B x * D (x + 1)) * φ (x + 1) * ψ x) -
        (if x = 0 then 0 else Real.sqrt (B (x - 1) * D x) * φ (x - 1)) * ψ x := by
    ext x
    simp only [RCLike.inner_apply, conj_trivial, natSymHamiltonianCLM_apply,
      natSymHamiltonianOp_apply]
    ring
  calc
    inner ℝ (natSymHamiltonianCLM hB hD hM φ) ψ
      = ∑' x, inner ℝ (natSymHamiltonianCLM hB hD hM φ x) (ψ x) := lp.inner_eq_tsum _ _
    _ = ∑' x, (((B x + D x) * φ x * ψ x - Real.sqrt (B x * D (x + 1)) * φ (x + 1) * ψ x) -
          (if x = 0 then 0 else Real.sqrt (B (x - 1) * D x) * φ (x - 1)) * ψ x) := by rw [hfn]
    _ = (∑' x, (B x + D x) * φ x * ψ x) -
          ((∑' x, Real.sqrt (B x * D (x + 1)) * φ (x + 1) * ψ x) +
            ∑' x, Real.sqrt (B x * D (x + 1)) * φ x * ψ (x + 1)) := by
        rw [Summable.tsum_sub (hs1.sub hs2) hs3, Summable.tsum_sub hs1 hs2, hs3_shift]; ring
    _ = ∑' x, ((B x + D x) * φ x * ψ x -
          Real.sqrt (B x * D (x + 1)) * (φ (x + 1) * ψ x + φ x * ψ (x + 1))) := by
        rw [← Summable.tsum_add hs2 hs3', ← Summable.tsum_sub hs1 (hs2.add hs3')]
        exact tsum_congr fun x ↦ by ring

/-- Real symmetry of `\mathcal H` on `ℓ²(ℕ)`: `⟪\mathcal H φ, ψ⟫ = ⟪φ, \mathcal H ψ⟫`. -/
theorem natSymHamiltonianCLM_symm (hB : ∀ x, 0 ≤ B x) (hD : ∀ x, 0 ≤ D x)
    (hM : ∀ x, B x + D x ≤ M) (φ ψ : lp (fun _ : ℕ ↦ ℝ) 2) :
    inner ℝ (natSymHamiltonianCLM hB hD hM φ) ψ =
      inner ℝ φ (natSymHamiltonianCLM hB hD hM ψ) := by
  rw [real_inner_comm _ φ, inner_natSymHamiltonianCLM_eq_tsum, inner_natSymHamiltonianCLM_eq_tsum]
  exact tsum_congr fun x ↦ by ring

private lemma summable_mul_sq_of_le {w ψ : ℕ → ℝ} (hw : ∀ x, 0 ≤ w x) (hwM : ∀ x, w x ≤ M)
    (hψ : Summable (fun x ↦ (ψ x) ^ 2)) : Summable (fun x ↦ w x * (ψ x) ^ 2) :=
  Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hw x) (sq_nonneg _))
    (fun x ↦ mul_le_mul_of_nonneg_right (hwM x) (sq_nonneg _)) (hψ.mul_left M)

/-- Positive semi-definite quadratic-form factorization `\mathcal H = {}^t\mathcal A \mathcal A`
on `ℓ²(ℕ)`: `⟪\psi, \mathcal H \psi⟫ = \sum_{x=0}^\infty (\mathcal A \psi)(x)^2`. -/
theorem inner_natSymHamiltonianCLM_self (hB : ∀ x, 0 ≤ B x) (hD : ∀ x, 0 ≤ D x)
    (hD₀ : D 0 = 0) (hM : ∀ x, B x + D x ≤ M) (ψ : lp (fun _ : ℕ ↦ ℝ) 2) :
    inner ℝ ψ (natSymHamiltonianCLM hB hD hM ψ) =
      ∑' x, (natUpperAOp B D ψ x) ^ 2 := by
  have hM0 : 0 ≤ M := le_trans (add_nonneg (hB 0) (hD 0)) (hM 0)
  have hsum_ψ : Summable (fun x ↦ (ψ x) ^ 2) := memℓp_two_iff_summable_sq.mp ψ.2
  have hsB := summable_mul_sq_of_le hB
    (fun x ↦ (le_add_of_nonneg_right (hD x)).trans (hM x)) hsum_ψ
  have hsD := summable_mul_sq_of_le hD
    (fun x ↦ (le_add_of_nonneg_left (hB x)).trans (hM x)) hsum_ψ
  have hsD_shift : ∑' x, D x * (ψ x) ^ 2 = ∑' x, D (x + 1) * (ψ (x + 1)) ^ 2 := by
    rw [hsD.tsum_eq_zero_add]; simp [hD₀]
  have hsD1 : Summable (fun x ↦ D (x + 1) * (ψ (x + 1)) ^ 2) := (summable_nat_add_iff 1).mpr hsD
  have hsCross : Summable (fun x ↦ 2 * Real.sqrt (B x * D (x + 1)) * ψ x * ψ (x + 1)) :=
    summable_mul_of_memℓp_two
      (memℓp_two_mul_of_abs_le (C := 2 * M) (by positivity) (fun x ↦ by
        rw [abs_of_nonneg (by positivity)]
        have hsq := sqrt_mul_le_of_add_le (hB x) (hD (x + 1))
          ((le_add_of_nonneg_right (hD x)).trans (hM x))
          ((le_add_of_nonneg_left (hB (x + 1))).trans (hM (x + 1)))
        linarith) ψ.2)
      (memℓp_two_shift_succ ψ.2)
  rw [real_inner_comm, inner_natSymHamiltonianCLM_eq_tsum]
  have hfn1 : (fun x ↦ (B x + D x) * ψ x * ψ x -
      Real.sqrt (B x * D (x + 1)) * (ψ (x + 1) * ψ x + ψ x * ψ (x + 1))) =
      fun x ↦ (B x * (ψ x) ^ 2 + D x * (ψ x) ^ 2) -
        2 * Real.sqrt (B x * D (x + 1)) * ψ x * ψ (x + 1) := by ext x; ring
  have hfn2 : (fun x ↦ (natUpperAOp B D ψ x) ^ 2) =
      fun x ↦ (B x * (ψ x) ^ 2 + D (x + 1) * (ψ (x + 1)) ^ 2) -
        2 * Real.sqrt (B x * D (x + 1)) * ψ x * ψ (x + 1) := by
    ext x
    rw [natUpperAOp_apply, sub_sq, mul_pow, mul_pow, Real.sq_sqrt (hB x),
      Real.sq_sqrt (hD (x + 1)), Real.sqrt_mul (hB x)]
    ring
  rw [hfn1, hfn2, Summable.tsum_sub (hsB.add hsD) hsCross,
    Summable.tsum_sub (hsB.add hsD1) hsCross, Summable.tsum_add hsB hsD,
    Summable.tsum_add hsB hsD1, hsD_shift]

/-- Quadratic-form upper bound `⟪\psi, \mathcal H \psi⟫ ≤ 2 * M * ‖\psi‖^2` on `ℓ²(ℕ)` when
`0 ≤ B x`, `0 ≤ D x`, `D 0 = 0`, and `B x + D x ≤ M`. -/
theorem inner_natSymHamiltonianCLM_self_le (hB : ∀ x, 0 ≤ B x) (hD : ∀ x, 0 ≤ D x)
    (hD₀ : D 0 = 0) (hM : ∀ x, B x + D x ≤ M) (ψ : lp (fun _ : ℕ ↦ ℝ) 2) :
    inner ℝ ψ (natSymHamiltonianCLM hB hD hM ψ) ≤ 2 * M * ‖ψ‖ ^ 2 := by
  have hpR : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hnorm_sq : ∑' x, (ψ x) ^ 2 = ‖ψ‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.norm_eq_abs] using (lp.norm_rpow_eq_tsum hpR ψ).symm
  have hsum_ψ : Summable (fun x ↦ (ψ x) ^ 2) := memℓp_two_iff_summable_sq.mp ψ.2
  have hsB := summable_mul_sq_of_le hB
    (fun x ↦ (le_add_of_nonneg_right (hD x)).trans (hM x)) hsum_ψ
  have hsD := summable_mul_sq_of_le hD
    (fun x ↦ (le_add_of_nonneg_left (hB x)).trans (hM x)) hsum_ψ
  have hsD1 : Summable (fun x ↦ D (x + 1) * (ψ (x + 1)) ^ 2) := (summable_nat_add_iff 1).mpr hsD
  have hsD_shift : ∑' x, D (x + 1) * (ψ (x + 1)) ^ 2 = ∑' x, D x * (ψ x) ^ 2 := by
    rw [hsD.tsum_eq_zero_add]; simp [hD₀]
  have hsA : Summable (fun x ↦ (natUpperAOp B D ψ x) ^ 2) :=
    memℓp_two_iff_summable_sq.mp (memℓp_two_natUpperAOp hB hD hM ψ.2)
  have hsBD := summable_mul_sq_of_le (fun x ↦ add_nonneg (hB x) (hD x)) hM hsum_ψ
  rw [inner_natSymHamiltonianCLM_self hB hD hD₀ hM ψ]
  calc
    ∑' x, (natUpperAOp B D ψ x) ^ 2
      ≤ ∑' x, 2 * (B x * (ψ x) ^ 2 + D (x + 1) * (ψ (x + 1)) ^ 2) := by
        refine Summable.tsum_le_tsum (fun x ↦ ?_) hsA ((hsB.add hsD1).mul_left 2)
        rw [natUpperAOp_apply]
        have hsqB : (Real.sqrt (B x) * ψ x) ^ 2 = B x * (ψ x) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (hB x)]
        have hsqD : (Real.sqrt (D (x + 1)) * ψ (x + 1)) ^ 2 = D (x + 1) * (ψ (x + 1)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (hD (x + 1))]
        nlinarith [sq_nonneg (Real.sqrt (B x) * ψ x + Real.sqrt (D (x + 1)) * ψ (x + 1))]
    _ = 2 * ∑' x, (B x + D x) * (ψ x) ^ 2 := by
        rw [tsum_mul_left, Summable.tsum_add hsB hsD1, hsD_shift, ← Summable.tsum_add hsB hsD]
        congr 1; exact tsum_congr fun x ↦ by ring
    _ ≤ 2 * ∑' x, M * (ψ x) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Summable.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_right (hM x) (sq_nonneg _))
            hsBD (hsum_ψ.mul_left M))
          (zero_le_two : (0 : ℝ) ≤ 2)
    _ = 2 * M * ‖ψ‖ ^ 2 := by rw [tsum_mul_left, hnorm_sq]; ring

/-- Every nonzero `ℓ²(ℕ)` eigenfunction of `natSymHamiltonianOp B D` with `B x + D x ≤ M` has
real eigenvalue satisfying `0 ≤ E ≤ 2 * M`. -/
theorem IsNatContBDRates.eigenvalue_mem_Icc_of_natSymHamiltonianOp (hBD : IsNatContBDRates B D)
    (hM : ∀ x, B x + D x ≤ M) {ψ : ℕ → ℝ} (hψ_mem : Memℓp ψ 2) (hψ_ne : ψ ≠ 0) {E : ℝ}
    (heig : ∀ x, natSymHamiltonianOp B D ψ x = E * ψ x) :
    0 ≤ E ∧ E ≤ 2 * M := by
  let v : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨ψ, hψ_mem⟩
  have hv_ne : v ≠ 0 := fun h0 ↦ hψ_ne (congrArg Subtype.val h0)
  have hTv : natSymHamiltonianCLM hBD.B_nonneg hBD.D_nonneg hM v = E • v := by ext x; exact heig x
  have hnorm_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  refine ⟨?_, ?_⟩
  · have hnn : 0 ≤ inner ℝ v (natSymHamiltonianCLM hBD.B_nonneg hBD.D_nonneg hM v) := by
      rw [inner_natSymHamiltonianCLM_self hBD.B_nonneg hBD.D_nonneg hBD.D_zero hM v]
      exact tsum_nonneg fun x ↦ sq_nonneg _
    rw [hTv, inner_smul_right, real_inner_self_eq_norm_sq] at hnn
    exact nonneg_of_mul_nonneg_left hnn hnorm_sq_pos
  · have hle := inner_natSymHamiltonianCLM_self_le hBD.B_nonneg hBD.D_nonneg hBD.D_zero hM v
    rw [hTv, inner_smul_right, real_inner_self_eq_norm_sq] at hle
    exact le_of_mul_le_mul_right hle hnorm_sq_pos

/-- Every nonzero `ℓ²(ℕ)` eigenfunction `ψ` of `natSymHamiltonianOp B D` orthogonal to the
square-summable ground state `natPhi0 B D` has strictly positive eigenvalue `0 < E`. -/
theorem IsNatContBDRates.eigenvalue_pos_of_orthogonal_natPhi0 (hBD : IsNatContBDRates B D)
    (hM : ∀ x, B x + D x ≤ M) (hphi0 : Summable fun x ↦ (natPhi0 B D x) ^ 2)
    {ψ : ℕ → ℝ} (hψ_mem : Memℓp ψ 2) (hψ_ne : ψ ≠ 0) {E : ℝ}
    (heig : ∀ x, natSymHamiltonianOp B D ψ x = E * ψ x)
    (horth : ∑' x, natPhi0 B D x * ψ x = 0) : 0 < E := by
  obtain ⟨hE0, _⟩ := hBD.eigenvalue_mem_Icc_of_natSymHamiltonianOp hM hψ_mem hψ_ne heig
  refine lt_of_le_of_ne hE0 (Ne.symm fun hE_zero ↦ ?_)
  let v : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨ψ, hψ_mem⟩
  have hTv : natSymHamiltonianCLM hBD.B_nonneg hBD.D_nonneg hM v = 0 := by
    ext x; rw [natSymHamiltonianCLM_apply, heig x, hE_zero]; simp
  have hquad : ∑' x, (natUpperAOp B D ψ x) ^ 2 = 0 := by
    rw [← inner_natSymHamiltonianCLM_self hBD.B_nonneg hBD.D_nonneg hBD.D_zero hM v, hTv,
      inner_zero_right]
  have hsum_sq : Summable (fun x ↦ (natUpperAOp B D ψ x) ^ 2) :=
    memℓp_two_iff_summable_sq.mp (memℓp_two_natUpperAOp hBD.B_nonneg hBD.D_nonneg hM hψ_mem)
  have hstep : ∀ x, Real.sqrt (B x) * ψ x = Real.sqrt (D (x + 1)) * ψ (x + 1) := fun x ↦ by
    have hle : (natUpperAOp B D ψ x) ^ 2 ≤ 0 := by
      rw [← hquad]; exact hsum_sq.le_tsum x fun y _ ↦ sq_nonneg _
    have hzero := sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    rw [natUpperAOp_apply] at hzero
    exact sub_eq_zero.mp hzero
  have hprop : ∀ x, ψ x = ψ 0 * natPhi0 B D x := fun x ↦ by
    induction x with
    | zero => simp
    | succ k ih =>
      have hD : Real.sqrt (D (k + 1)) ≠ 0 := (Real.sqrt_pos.mpr (hBD.D_pos (by omega))).ne'
      have hk := hstep k; rw [ih] at hk
      rw [hBD.natPhi0_succ k]
      have hmul : Real.sqrt (D (k + 1)) * ψ (k + 1) =
          Real.sqrt (D (k + 1)) * (ψ 0 * (natPhi0 B D k *
            (Real.sqrt (B k) / Real.sqrt (D (k + 1))))) := by
        calc
          Real.sqrt (D (k + 1)) * ψ (k + 1) = Real.sqrt (B k) * (ψ 0 * natPhi0 B D k) := hk.symm
          _ = ψ 0 * natPhi0 B D k *
                (Real.sqrt (B k) * (Real.sqrt (D (k + 1)) / Real.sqrt (D (k + 1)))) := by
              rw [div_self hD]; ring
          _ = Real.sqrt (D (k + 1)) * (ψ 0 * (natPhi0 B D k *
                (Real.sqrt (B k) / Real.sqrt (D (k + 1))))) := by ring
      exact mul_left_cancel₀ hD hmul
  have horth' : ψ 0 * ∑' x, (natPhi0 B D x) ^ 2 = 0 := by
    have hfn : (fun x ↦ natPhi0 B D x * ψ x) = fun x ↦ ψ 0 * (natPhi0 B D x) ^ 2 := by
      ext x; rw [hprop x]; ring
    rw [hfn, tsum_mul_left] at horth; exact horth
  have hψ0 : ψ 0 = 0 :=
    (mul_eq_zero.mp horth').resolve_right (hBD.tsum_natPhi0_sq_pos hphi0).ne'
  exact hψ_ne (funext fun x ↦ by rw [hprop x, hψ0, zero_mul]; rfl)

/-- Orthogonality of `ℓ²(ℕ)` eigenfunctions of `natSymHamiltonianOp B D` corresponding to
distinct eigenvalues `E₁ ≠ E₂`. -/
theorem IsNatContBDRates.tsum_mul_eq_zero_of_natSymHamiltonianOp_eq (hBD : IsNatContBDRates B D)
    (hM : ∀ x, B x + D x ≤ M) {φ₁ φ₂ : ℕ → ℝ} (h₁ : Memℓp φ₁ 2) (h₂ : Memℓp φ₂ 2) {E₁ E₂ : ℝ}
    (heig₁ : ∀ x, natSymHamiltonianOp B D φ₁ x = E₁ * φ₁ x)
    (heig₂ : ∀ x, natSymHamiltonianOp B D φ₂ x = E₂ * φ₂ x) (hne : E₁ ≠ E₂) :
    ∑' x, φ₁ x * φ₂ x = 0 := by
  let v₁ : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨φ₁, h₁⟩
  let v₂ : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨φ₂, h₂⟩
  have hTv₁ : natSymHamiltonianCLM hBD.B_nonneg hBD.D_nonneg hM v₁ = E₁ • v₁ := by
    ext x; exact heig₁ x
  have hTv₂ : natSymHamiltonianCLM hBD.B_nonneg hBD.D_nonneg hM v₂ = E₂ • v₂ := by
    ext x; exact heig₂ x
  have hsymm := natSymHamiltonianCLM_symm hBD.B_nonneg hBD.D_nonneg hM v₁ v₂
  rw [hTv₁, hTv₂, inner_smul_left, inner_smul_right, conj_trivial] at hsymm
  have hsub : (E₁ - E₂) * inner ℝ v₁ v₂ = 0 := by linarith
  have hinner0 : inner ℝ v₁ v₂ = 0 := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  rw [real_inner_comm, lp.inner_eq_tsum] at hinner0
  simpa [v₁, v₂] using hinner0

/-- Weighted orthogonality with respect to `(natPhi0 B D x) ^ 2` for eigenfunctions `P₁, P₂` of
`natDiffOp B D` corresponding to distinct eigenvalues `E₁ ≠ E₂`. -/
theorem IsNatContBDRates.tsum_natPhi0_sq_mul_eq_zero_of_natDiffOp_eq (hBD : IsNatContBDRates B D)
    (hM : ∀ x, B x + D x ≤ M) {P₁ P₂ : ℕ → ℝ}
    (h₁ : Memℓp (fun x ↦ natPhi0 B D x * P₁ x) 2)
    (h₂ : Memℓp (fun x ↦ natPhi0 B D x * P₂ x) 2) {E₁ E₂ : ℝ}
    (heig₁ : ∀ x, natDiffOp B D P₁ x = E₁ * P₁ x)
    (heig₂ : ∀ x, natDiffOp B D P₂ x = E₂ * P₂ x) (hne : E₁ ≠ E₂) :
    ∑' x, (natPhi0 B D x) ^ 2 * P₁ x * P₂ x = 0 := by
  have hsym₁ : ∀ x, natSymHamiltonianOp B D (fun y ↦ natPhi0 B D y * P₁ y) x =
      E₁ * (natPhi0 B D x * P₁ x) := fun x ↦ by
    rw [hBD.natSymHamiltonianOp_natPhi0_mul, heig₁ x]; ring
  have hsym₂ : ∀ x, natSymHamiltonianOp B D (fun y ↦ natPhi0 B D y * P₂ y) x =
      E₂ * (natPhi0 B D x * P₂ x) := fun x ↦ by
    rw [hBD.natSymHamiltonianOp_natPhi0_mul, heig₂ x]; ring
  have horth := hBD.tsum_mul_eq_zero_of_natSymHamiltonianOp_eq hM h₁ h₂ hsym₁ hsym₂ hne
  have hfn : (fun x ↦ (natPhi0 B D x) ^ 2 * P₁ x * P₂ x) =
      fun x ↦ (natPhi0 B D x * P₁ x) * (natPhi0 B D x * P₂ x) := funext fun x ↦ by ring
  rw [hfn, horth]

end BoundedJacobi

/-! ### 2. Master Jacobi cyclic-`e₀` completeness theorem -/

section JacobiCompleteness

variable {B D : ℕ → ℝ} {M : ℝ} {ι : Type*}

private lemma pi_single_one_eq_ite (y x : ℕ) :
    (Pi.single y (1 : ℝ) : ℕ → ℝ) x = if x = y then 1 else 0 := by
  rcases eq_or_ne x y with rfl | hne <;> simp [*]

private lemma natSymHamiltonianOp_pi_single_one (B D : ℕ → ℝ) (y x : ℕ) :
    natSymHamiltonianOp B D (Pi.single y (1 : ℝ)) x = natSymHamiltonianEntry B D x y := by
  rw [natSymHamiltonianOp_apply, natSymHamiltonianEntry_apply,
    pi_single_one_eq_ite, pi_single_one_eq_ite]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [↓reduceIte, sub_zero, zero_add]; rcases y with _ | _ | m <;> simp
  · simp only [hx0, ↓reduceIte, pi_single_one_eq_ite]
    rcases eq_or_ne x y with rfl | h0
    · have h1 : ¬ (x + 1 = x) := by omega
      have h2 : ¬ (x - 1 = x) := by omega
      simp only [↓reduceIte, h1, h2, mul_one, mul_zero, sub_zero]
    · simp only [h0, ↓reduceIte, mul_zero, zero_sub]
      by_cases h1 : x + 1 = y
      · subst h1; have h2 : ¬ (x - 1 = x + 1) := by omega
        simp only [↓reduceIte, h2, mul_one, mul_zero, sub_zero]
      · by_cases h2 : x = y + 1
        · subst h2; have h3 : y + 1 - 1 = y := by omega
          simp only [h1, h3, ↓reduceIte]; ring
        · have h3 : ¬ (x - 1 = y) := by omega
          simp only [h1, h2, h3, ↓reduceIte]; ring

private lemma natSymHamiltonianOp_lp_single_one (B D : ℕ → ℝ) (y x : ℕ) :
    natSymHamiltonianOp B D (lp.single (E := fun _ : ℕ ↦ ℝ) 2 y (1 : ℝ)) x =
      natSymHamiltonianEntry B D x y := by
  have hfn : ((lp.single (E := fun _ : ℕ ↦ ℝ) 2 y (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) : ℕ → ℝ) =
      Pi.single y (1 : ℝ) := funext fun z ↦ lp.single_apply (E := fun _ : ℕ ↦ ℝ) 2 y (1 : ℝ) z
  rw [hfn, natSymHamiltonianOp_pi_single_one]

private lemma natJacobiHilbertBasis_aux (hBD : IsNatContBDRates B D)
    (hM : ∀ x, B x + D x ≤ M) {u : ι → ℕ → ℝ} {ev : ι → ℝ} (hu_mem : ∀ α, Memℓp (u α) 2)
    (hu_norm : ∀ α, ∑' x, (u α x) ^ 2 = 1)
    (hu_ortho : ∀ α β, α ≠ β → ∑' x, u α x * u β x = 0)
    (hu_eig : ∀ α x, natSymHamiltonianOp B D (u α) x = ev α * u α x)
    (hu_zero : HasSum (fun α ↦ (u α 0) ^ 2) 1) :
    let v : ι → lp (fun _ : ℕ ↦ ℝ) 2 := fun α ↦ ⟨u α, hu_mem α⟩
    Orthonormal ℝ v ∧ ⊤ ≤ (Submodule.span ℝ (Set.range v)).topologicalClosure := by
  intro v
  have hv : Orthonormal ℝ v := by
    refine ⟨fun α ↦ ?_, fun α β hne ↦ ?_⟩
    · have hsq : ‖v α‖ ^ 2 = 1 ^ 2 := by
        rw [one_pow, ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
        have hfn : (fun x ↦ inner ℝ ((v α : ℕ → ℝ) x) ((v α : ℕ → ℝ) x)) =
            fun x ↦ (u α x) ^ 2 := funext fun x ↦ by simp [v, sq]
        rw [hfn]; exact hu_norm α
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    · dsimp only; rw [real_inner_comm, lp.inner_eq_tsum]; simpa [v] using hu_ortho α β hne
  refine ⟨hv, ?_⟩
  let K : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    (Submodule.span ℝ (Set.range v)).topologicalClosure
  let T := natSymHamiltonianCLM hBD.B_nonneg hBD.D_nonneg hM
  have he0_mem : lp.single 2 0 (1 : ℝ) ∈ K := by
    classical
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    let c : lp (fun _ : ι ↦ ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
      hv.orthogonalFamily.linearIsometry
    let a : lp (fun _ : ι ↦ ℝ) 2 :=
      ⟨fun α ↦ u α 0, memℓp_two_iff_summable_sq.mpr hu_zero.summable⟩
    have ha_sum : HasSum (fun α ↦ (u α 0) • v α) (c a) := by
      simpa [c, OrthogonalFamily.hasSum_linearIsometry, LinearIsometry.toSpanSingleton_apply]
        using hv.orthogonalFamily.hasSum_linearIsometry a
    have hca_mem : c a ∈ K :=
      mem_closure_of_tendsto ha_sum (Filter.Eventually.of_forall fun s ↦
        Submodule.sum_mem _ fun α _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self α)))
    have hinner_v_e0 : ∀ α, inner ℝ (v α) e₀ = u α 0 := fun α ↦ by
      rw [lp.inner_single_right]; simp [v]
    have hinner_ca_e0 : inner ℝ (c a) e₀ = 1 := by
      have hs := ha_sum.mapL (innerSL ℝ e₀)
      simp only [innerSL_apply_apply] at hs
      rw [real_inner_comm (c a) e₀] at hs
      have hfn : (fun α ↦ inner ℝ e₀ ((u α 0) • v α)) = fun α ↦ (u α 0) ^ 2 := by
        ext α; rw [inner_smul_right, real_inner_comm (v α) e₀, hinner_v_e0 α, sq]
      rw [hfn] at hs; exact hs.unique hu_zero
    have hnorm_ca : inner ℝ (c a) (c a) = 1 := by
      rw [real_inner_self_eq_norm_sq, LinearIsometry.norm_map, ← real_inner_self_eq_norm_sq,
        lp.inner_eq_tsum]
      have hfn : (fun α ↦ inner ℝ ((a : ι → ℝ) α) ((a : ι → ℝ) α)) = fun α ↦ (u α 0) ^ 2 :=
        funext fun α ↦ by simp [a, sq]
      rw [hfn]; exact hu_zero.tsum_eq
    have hnorm_e0 : inner ℝ e₀ e₀ = 1 := by
      rw [real_inner_self_eq_norm_sq, lp.norm_single (by norm_num)]; norm_num
    have hdiff_sq : ‖e₀ - c a‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        hnorm_e0, hnorm_ca, real_inner_comm (c a) e₀, hinner_ca_e0]; ring
    have heq : e₀ = c a := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
    change e₀ ∈ K; rwa [heq]
  have hK_inv : ∀ w ∈ K, T w ∈ K := by
    have hspan : (Submodule.span ℝ (Set.range v) : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ⊆
        T ⁻¹' (K : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
      change Submodule.span ℝ (Set.range v) ≤ K.comap T.toLinearMap
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨α, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe]
      have hTv : T (v α) = ev α • v α := by ext x; exact hu_eig α x
      rw [hTv]
      exact K.smul_mem (ev α)
        (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self α)))
    have hclosed : IsClosed (T ⁻¹' (K : Set (lp (fun _ : ℕ ↦ ℝ) 2))) :=
      (Submodule.isClosed_topologicalClosure _).preimage T.continuous
    exact fun w hw ↦ closure_minimal hspan hclosed hw
  have hsingle_mem : ∀ x : ℕ, lp.single 2 x (1 : ℝ) ∈ K := fun x ↦ by
    induction x using Nat.strongRecOn with
    | ind n ih =>
      rcases n with _ | _ | k
      · exact he0_mem
      · have hT0 : T (lp.single 2 0 (1 : ℝ)) ∈ K := hK_inv _ he0_mem
        have hdecomp : T (lp.single 2 0 (1 : ℝ)) = (B 0 + D 0) • lp.single 2 0 (1 : ℝ) -
            Real.sqrt (B 0 * D 1) • lp.single 2 1 (1 : ℝ) := by
          ext z
          simp only [T, natSymHamiltonianCLM_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
            Pi.smul_apply, lp.single_apply, smul_eq_mul, natSymHamiltonianOp_lp_single_one,
            natSymHamiltonianEntry_apply, pi_single_one_eq_ite]
          rcases z with _ | _ | m <;> simp
        have hterm : Real.sqrt (B 0 * D 1) • lp.single 2 1 (1 : ℝ) ∈ K := by
          have hsub := K.sub_mem (K.smul_mem (B 0 + D 0) he0_mem) hT0
          rwa [hdecomp, sub_sub_cancel] at hsub
        have hpos : Real.sqrt (B 0 * D 1) ≠ 0 :=
          (Real.sqrt_pos.mpr (mul_pos (hBD.B_pos 0) (hBD.D_pos (by omega)))).ne'
        simpa [smul_smul, inv_mul_cancel₀ hpos] using K.smul_mem (Real.sqrt (B 0 * D 1))⁻¹ hterm
      · have hk : lp.single 2 k (1 : ℝ) ∈ K := ih k (by omega)
        have hk1 : lp.single 2 (k + 1) (1 : ℝ) ∈ K := ih (k + 1) (by omega)
        have hTk1 : T (lp.single 2 (k + 1) (1 : ℝ)) ∈ K := hK_inv _ hk1
        have hdecomp : T (lp.single 2 (k + 1) (1 : ℝ)) =
            (B (k + 1) + D (k + 1)) • lp.single 2 (k + 1) (1 : ℝ) -
              Real.sqrt (B (k + 1) * D (k + 2)) • lp.single 2 (k + 2) (1 : ℝ) -
              Real.sqrt (B k * D (k + 1)) • lp.single 2 k (1 : ℝ) := by
          ext z
          simp only [T, natSymHamiltonianCLM_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
            Pi.smul_apply, lp.single_apply, smul_eq_mul, natSymHamiltonianOp_lp_single_one,
            natSymHamiltonianEntry_apply, pi_single_one_eq_ite]
          rcases eq_or_ne z (k + 1) with hz1 | hz1
          · subst hz1; have h3 : ¬ (k + 1 = k) := by omega
            have h4 : ¬ (k + 1 = k + 2) := by omega
            simp only [↓reduceIte, h3, h4]; ring
          · rcases eq_or_ne z (k + 2) with hz2 | hz2
            · subst hz2; have h2 : ¬ (k + 2 = k) := by omega
              have h3 : ¬ (k + 2 + 1 = k + 1) := by omega
              simp only [hz1, h2, h3, ↓reduceIte]; ring
            · rcases eq_or_ne z k with hz0 | hz0
              · subst hz0; simp only [hz1, hz2, ↓reduceIte]; ring
              · have h1 : ¬ (z + 1 = k + 1) := by omega
                simp only [hz1, hz2, hz0, h1, ↓reduceIte]; ring
        have hterm : Real.sqrt (B (k + 1) * D (k + 2)) • lp.single 2 (k + 2) (1 : ℝ) ∈ K := by
          have hsub := K.sub_mem (K.sub_mem (K.smul_mem (B (k + 1) + D (k + 1)) hk1)
            (K.smul_mem (Real.sqrt (B k * D (k + 1))) hk)) hTk1
          have hrew : (B (k + 1) + D (k + 1)) • lp.single 2 (k + 1) (1 : ℝ) -
              Real.sqrt (B k * D (k + 1)) • lp.single 2 k (1 : ℝ) -
              T (lp.single 2 (k + 1) (1 : ℝ)) =
              Real.sqrt (B (k + 1) * D (k + 2)) • lp.single 2 (k + 2) (1 : ℝ) := by
            rw [hdecomp]; abel
          rwa [hrew] at hsub
        have hpos : Real.sqrt (B (k + 1) * D (k + 2)) ≠ 0 :=
          (Real.sqrt_pos.mpr (mul_pos (hBD.B_pos (k + 1)) (hBD.D_pos (by omega)))).ne'
        simpa [smul_smul, inv_mul_cancel₀ hpos] using
          K.smul_mem (Real.sqrt (B (k + 1) * D (k + 2)))⁻¹ hterm
  refine le_of_eq (eq_top_iff.mpr ?_).symm
  rintro f -
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    (lp.hasSum_single ENNReal.ofNat_ne_top f)
    (Filter.Eventually.of_forall fun s ↦ K.sum_mem fun x _ ↦ ?_)
  rw [show lp.single (E := fun _ : ℕ ↦ ℝ) 2 x (f x) =
    (f x) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 x (1 : ℝ) by
      simpa using lp.single_smul (E := fun _ : ℕ ↦ ℝ) 2 x (f x) (1 : ℝ)]
  exact K.smul_mem (f x) (hsingle_mem x)

/-- **Master Jacobi Cyclic-`e₀` Completeness Theorem**: any orthonormal family `{u α}_{α : ι}` of
`ℓ²(ℕ)` eigenfunctions of `natSymHamiltonianOp B D` (with `IsNatContBDRates B D` and
`B x + D x ≤ M`) satisfying the left-endpoint completeness identity
`HasSum (fun α ↦ (u α 0) ^ 2) 1` forms a complete `HilbertBasis ι ℝ (lp (fun _ : ℕ ↦ ℝ) 2)`. -/
noncomputable def natJacobiHilbertBasis (hBD : IsNatContBDRates B D) (hM : ∀ x, B x + D x ≤ M)
    {u : ι → ℕ → ℝ} {ev : ι → ℝ} (hu_mem : ∀ α, Memℓp (u α) 2)
    (hu_norm : ∀ α, ∑' x, (u α x) ^ 2 = 1) (hu_ortho : ∀ α β, α ≠ β → ∑' x, u α x * u β x = 0)
    (hu_eig : ∀ α x, natSymHamiltonianOp B D (u α) x = ev α * u α x)
    (hu_zero : HasSum (fun α ↦ (u α 0) ^ 2) 1) : HilbertBasis ι ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  HilbertBasis.mk (v := fun α ↦ ⟨u α, hu_mem α⟩)
    (natJacobiHilbertBasis_aux hBD hM hu_mem hu_norm hu_ortho hu_eig hu_zero).1
    (natJacobiHilbertBasis_aux hBD hM hu_mem hu_norm hu_ortho hu_eig hu_zero).2

@[simp]
lemma natJacobiHilbertBasis_apply (hBD : IsNatContBDRates B D) (hM : ∀ x, B x + D x ≤ M)
    {u : ι → ℕ → ℝ} {ev : ι → ℝ} (hu_mem : ∀ α, Memℓp (u α) 2)
    (hu_norm : ∀ α, ∑' x, (u α x) ^ 2 = 1) (hu_ortho : ∀ α β, α ≠ β → ∑' x, u α x * u β x = 0)
    (hu_eig : ∀ α x, natSymHamiltonianOp B D (u α) x = ev α * u α x)
    (hu_zero : HasSum (fun α ↦ (u α 0) ^ 2) 1) (α : ι) :
    (natJacobiHilbertBasis hBD hM hu_mem hu_norm hu_ortho hu_eig hu_zero α : ℕ → ℝ) = u α := by
  rw [natJacobiHilbertBasis]
  exact congrArg (fun w : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (w : ℕ → ℝ))
    (congrFun (HilbertBasis.coe_mk _ _) α)

/-- Pointwise resolution of the identity for any `HilbertBasis` of `ℓ²(ℕ)`:
`\sum_\alpha u_\alpha(x) u_\alpha(y) = \delta_{x, y}`. -/
theorem natJacobiHilbertBasis_hasSum_mul (b : HilbertBasis ι ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (x y : ℕ) : HasSum (fun α ↦ (b α : ℕ → ℝ) x * (b α : ℕ → ℝ) y) (if x = y then 1 else 0) := by
  classical
  let ex : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 x (1 : ℝ)
  let ey : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 y (1 : ℝ)
  have h := b.hasSum_inner_mul_inner ex ey
  have hfn : (fun α ↦ inner ℝ ex (b α) * inner ℝ (b α) ey) =
      fun α ↦ (b α : ℕ → ℝ) x * (b α : ℕ → ℝ) y := by
    ext α; simp only [ex, ey]; rw [lp.inner_single_left, lp.inner_single_right]; simp
  have hval : inner ℝ ex ey = if x = y then 1 else 0 := by
    simp only [ex, ey]; rw [lp.inner_single_left, lp.single_apply, pi_single_one_eq_ite]
    rcases eq_or_ne x y with rfl | hne <;> simp [*]
  rwa [hfn, hval] at h

/-- Pointwise Parseval expansion for any `f` with `Memℓp f 2` in a `HilbertBasis` of `ℓ²(ℕ)`. -/
theorem natJacobiHilbertBasis_hasSum_parseval (b : HilbertBasis ι ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {f : ℕ → ℝ} (hf : Memℓp f 2) (x : ℕ) :
    HasSum (fun α ↦ (∑' y, (b α : ℕ → ℝ) y * f y) * (b α : ℕ → ℝ) x) (f x) := by
  classical
  let ex : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 x (1 : ℝ)
  let fv : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨f, hf⟩
  have h := b.hasSum_inner_mul_inner ex fv
  have hfn : (fun α ↦ inner ℝ ex (b α) * inner ℝ (b α) fv) =
      fun α ↦ (∑' y, (b α : ℕ → ℝ) y * f y) * (b α : ℕ → ℝ) x := by
    ext α; simp only [ex, fv]; rw [lp.inner_single_left, lp.inner_eq_tsum]; simp [mul_comm]
  have hval : inner ℝ ex fv = f x := by
    simp only [ex, fv]; rw [lp.inner_single_left]; simp
  rwa [hfn, hval] at h

/-- Spectral representation of `natSymHamiltonianEntry B D x y` for any `HilbertBasis` of
eigenfunctions of `natSymHamiltonianOp B D`. -/
theorem natJacobiHilbertBasis_hasSum_symHamiltonianEntry (hBD : IsNatContBDRates B D)
    (hM : ∀ x, B x + D x ≤ M) (b : HilbertBasis ι ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) {ev : ι → ℝ}
    (hb_eig : ∀ α x, natSymHamiltonianOp B D (b α) x = ev α * (b α : ℕ → ℝ) x) (x y : ℕ) :
    HasSum (fun α ↦ ev α * (b α : ℕ → ℝ) x * (b α : ℕ → ℝ) y)
      (natSymHamiltonianEntry B D x y) := by
  classical
  let T := natSymHamiltonianCLM hBD.B_nonneg hBD.D_nonneg hM
  let ex : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 x (1 : ℝ)
  let ey : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 y (1 : ℝ)
  have h := b.hasSum_inner_mul_inner ex (T ey)
  have hfn : (fun α ↦ inner ℝ ex (b α) * inner ℝ (b α) (T ey)) =
      fun α ↦ ev α * (b α : ℕ → ℝ) x * (b α : ℕ → ℝ) y := by
    ext α
    have h1 : inner ℝ ex (b α) = (b α : ℕ → ℝ) x := by
      simp only [ex]; rw [lp.inner_single_left]; simp
    have h2 : inner ℝ (b α) (T ey) = ev α * (b α : ℕ → ℝ) y := by
      simp only [T, ey]
      rw [← natSymHamiltonianCLM_symm hBD.B_nonneg hBD.D_nonneg hM, lp.inner_single_right]
      simp [hb_eig α y]
    rw [h1, h2]; ring
  have hval : inner ℝ ex (T ey) = natSymHamiltonianEntry B D x y := by
    simp only [ex, ey, T]
    rw [lp.inner_single_left]
    simp [natSymHamiltonianCLM_apply, natSymHamiltonianOp_lp_single_one]
  rwa [hfn, hval] at h

end JacobiCompleteness

end Papers.arxiv_2106_03284
