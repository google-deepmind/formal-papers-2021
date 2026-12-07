module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephan Mohr, Yuji Nakatsukasa, Carolina
   Urzúa-Torres, "Full operator preconditioning and the accuracy of solving linear systems",
   arXiv:2105.07963v1, https://arxiv.org/abs/2105.07963v1, DOI:
   https://doi.org/10.1093/imanum/drad104. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SpectralScale
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
public import PaperLib.Analysis.Spectral.HilbertScale
public import Papers.arxiv_2105_07963.Spectral
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.HilbertBasis
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Span

import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.PSeries

/-!
# Ultraspherical Assembly, Continuous Hilbert-Space Preconditioners, and Section 4 Erratum

Formalization of Section 4.2 (Olver–Townsend assembly) and Section 4.3 (continuous Hilbert-space
interpretation and erratum) of Mohr, Nakatsukasa, and Urzúa-Torres,
*Full operator preconditioning and the accuracy of solving linear systems* (`arXiv:2105.07963v1`,
`main_plain.tex`, lines 1180–1361):

1. **Ultraspherical multiplication & Olver–Townsend assembly (Sec. 4.2)**:
   `gegenbauerProjCoeff`, `ultrasphericalMulMatrix` ($\mathbf{M}_\lambda(a)$ with exact bandwidth
   `2 * deg(a) + 1`), `sum_convChain_smul_eq`, recursive assembly `ultrasphericalPrecondMatrix`
   ($\tilde{\mathbf{L}}$) proved exact for polynomial trial vectors and banded independently of `n`,
   right diagonal preconditioner `olverTownsendRightPrecond` ($\mathbf{R}$) canceling
   $\mathbf{D}_N$ to an exact shift-by-`N` identity matrix, bordered system
   `ultrasphericalBorderedMatrix` ($\tilde{\mathbf{A}}(n)$), `eq:identity-plus-compact-spectral`
   (`ultrasphericalBorderedMatrix_mul_olverTownsendRightPrecond_eq_one_add` and interior-row
   cancellation `ultrasphericalCompactPerturbation_interior_eq`), weighted Hilbert spaces
   `ellTwoWeighted lam`, and operator-norm `O(1)` condition-number convergence
   (`tendsto_condNumber_of_tendsto_opNorm` and `dirichletFirstOrder_ellTwo_convergence_witness`).
2. **Continuous Hilbert-space FOP preconditioners & Section 4 Erratum (Sec. 4.3)**:
   Bounded linear preconditioners `spectralRl` (`L²(ρ^(N)) →L[ℝ] L²(ρ⁰)`) and `spectralRr`
   (`L²(ρ⁰) →L[ℝ] L²(ρ⁰)`), `spectralRl(C_k^(N)) = T_k`, the exact Chebyshev–ultraspherical
   matrix identity `chebyshev_ultraspherical_change`, `L²(ρ⁰) ≃ₗᵢ[ℝ] ℓ²` continuity of
   `I + K` (`chebyshevL2ToLpEquiv`, `id_add_compact_continuous_on_chebyshevL2`), and the
   Section 4 Erratum refuting $\mathcal{R}_l \frac{d^N}{dx^N} \mathcal{R}_r = \mathcal{I}$
   routed directly through `spectralRr` (`rl_derivN_rr_chebyshevT` and
   `erratum_rl_derivN_rr_ne_id`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2105_07963`:
* `gegenbauerProjCoeff`, `gegenbauerProjCoeff_eq_intervalIntegral`,
  `ultrasphericalMulMatrix`, `ultrasphericalMulMatrix_eq_zero_of_band`,
  `ultrasphericalMulMatrix_mulVec_single`, `sum_convChain_smul_eq`,
  `ultrasphericalPrecondMatrix`, `ultrasphericalPrecondMatrix_mulVec_single_exact`,
  `ultrasphericalPrecondMatrix_banded`, `olverTownsendRightPrecond`,
  `ultrasphericalDiffMatrix_mul_olverTownsendRightPrecond`, `ultrasphericalBorderedMatrix`,
  `ultrasphericalCompactPerturbation`,
  `ultrasphericalBorderedMatrix_mul_olverTownsendRightPrecond_eq_one_add`,
  `ultrasphericalCompactPerturbation_interior_eq`, `ellTwoWeight`, `ellTwoWeighted`,
  `ellTwoWeighted_norm_sq`, `tendsto_condNumber_of_tendsto_opNorm`,
  `dirichletFirstOrder_ellTwo_convergence_witness`.
* `rlScale`, `rrScale`, `gegenbauerLp`, `chebyshevTLp`, `spectralRl`, `spectralRl_gegenbauer`,
  `chebyshev_ultraspherical_change`, `chebyshevL2ToLpEquiv`,
  `id_add_compact_continuous_on_chebyshevL2`, `spectralRr`, `spectralRr_chebyshevT`,
  `chebyshevPolyToLp`, `jacobiPolyToLp`, `chebyshevDerivNLp`, `rl_derivN_rr_chebyshevT`,
  `erratum_rl_derivN_rr_ne_id`.

## Source correspondence

`main_plain.tex`, Section 4 (``):
* Sec. 4.2 (``, ``,
  ``, lines 1225–1255): `ultrasphericalMulMatrix`,
  `ultrasphericalPrecondMatrix`, `olverTownsendRightPrecond`, `ultrasphericalBorderedMatrix`,
  `ultrasphericalBorderedMatrix_mul_olverTownsendRightPrecond_eq_one_add`, `ellTwoWeighted`,
  `tendsto_condNumber_of_tendsto_opNorm`.
* Sec. 4.3 (``, ``,
  ``, lines 1316–1321, line 1327): `spectralRl`, `spectralRr`,
  `chebyshev_ultraspherical_change`, `id_add_compact_continuous_on_chebyshevL2`,
  `rl_derivN_rr_chebyshevT`, `erratum_rl_derivN_rr_ne_id`.

## Formalization Notes

* Line 1327 asserts $\mathcal{R}_l \frac{d^N}{dx^N} \mathcal{R}_r = \mathcal{I} : L^2(\rho^{(0)})
  \to L^2(\rho^{(0)})$. Actually $\mathcal{R}_l \frac{d^N}{dx^N} \mathcal{R}_r$ is the left shift
  by $N$ sending $T_k \mapsto 0$ for $k < N$ and $T_k \mapsto T_{k - N}$ for $k \ge N$, so it is
  not the identity on any $T_k$ (`erratum_rl_derivN_rr_ne_id`).
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2105_07963

open MeasureTheory Polynomial

/-! ### 1. Ultraspherical Multiplication and Olver–Townsend Assembly -/

section OlverTownsendAssembly

private lemma integral_jacobiMeasure_gegenbauer_mul (lam : ℝ) (p q : ℝ[X]) :
    (∫ x, p.eval x * q.eval x ∂(jacobiMeasure (lam - 1 / 2) (lam - 1 / 2))) =
      ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (lam - 1 / 2) * p.eval x * q.eval x := by
  rw [integral_jacobiMeasure_eq_intervalIntegral]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by rw [ae_iff]; simp
  filter_upwards [hne] with x _ hx
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
  rw [jacobiWeight_def, show 1 - x ^ 2 = (1 - x) * (1 + x) by ring,
    Real.mul_rpow (sub_nonneg.mpr hx.2) (by linarith [hx.1])]
  ring

/-- `C^{(lam)}` projection `(C_i^λ, p)_{L²(ρ^λ)} / ‖C_i^λ‖²` against `jacobiMeasure`. -/
noncomputable def gegenbauerProjCoeff (lam : ℝ) (p : ℝ[X]) (i : ℕ) : ℝ :=
  (∫ x, (gegenbauerPoly ℝ lam i).eval x * p.eval x
      ∂(jacobiMeasure (lam - 1 / 2) (lam - 1 / 2))) /
    gegenbauerNormSq lam i

/-- Interval-integral formula for `gegenbauerProjCoeff`. -/
theorem gegenbauerProjCoeff_eq_intervalIntegral (lam : ℝ) (p : ℝ[X]) (i : ℕ) :
    gegenbauerProjCoeff lam p i =
      (∫ x in (-1 : ℝ)..1,
        (1 - x ^ 2) ^ (lam - 1 / 2) * (gegenbauerPoly ℝ lam i).eval x * p.eval x) /
        gegenbauerNormSq lam i := by
  rw [gegenbauerProjCoeff, integral_jacobiMeasure_gegenbauer_mul]

/-- Polynomial basis expansion in `{C_0^λ, …, C_d^λ}` for `0 < lam`. -/
private theorem poly_eq_sum_gegenbauer {lam : ℝ} (hlam : 0 < lam) (d : ℕ) (p : ℝ[X])
    (hp : p.natDegree ≤ d) :
    p = ∑ i : Fin (d + 1), C (gegenbauerProjCoeff lam p i.1) * gegenbauerPoly ℝ lam i.1 := by
  have hμ : ∀ m : ℕ, -1 < lam - 1 / 2 := fun _ ↦ by linarith
  let μ := jacobiMeasure (lam - 1 / 2) (lam - 1 / 2)
  have hex : ∀ m : ℕ, ∀ q : ℝ[X], q.natDegree ≤ m →
      ∃ c : Fin (m + 1) → ℝ, q = ∑ i : Fin (m + 1), C (c i) * gegenbauerPoly ℝ lam i.1 := by
    intro m
    induction m with
    | zero =>
      intro q hq
      have hqc : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hq
      refine ⟨fun _ ↦ q.coeff 0, ?_⟩
      simpa using hqc
    | succ m ih =>
      intro q hq
      by_cases hqm : q.natDegree ≤ m
      · obtain ⟨c, hc⟩ := ih q hqm
        refine ⟨fun i ↦ if hi : i.1 < m + 1 then c ⟨i.1, hi⟩ else 0, ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last,
          lt_self_iff_false, map_zero, zero_mul, add_zero]
        exact hc
      · have hdeg : q.natDegree = m + 1 := by omega
        have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hqm
        let g := gegenbauerPoly ℝ lam (m + 1)
        have hg_deg : g.natDegree = m + 1 := natDegree_gegenbauerPoly hlam (m + 1)
        have hg0 : g ≠ 0 := fun h0 ↦ by simp [h0] at hg_deg
        have hq_coeff : q.coeff (m + 1) ≠ 0 := by rw [← hdeg]; exact leadingCoeff_ne_zero.mpr hq0
        have hg_coeff : g.coeff (m + 1) ≠ 0 := by rw [← hg_deg]; exact leadingCoeff_ne_zero.mpr hg0
        let lead := q.coeff (m + 1) / g.coeff (m + 1)
        have hlead_ne : lead ≠ 0 := div_ne_zero hq_coeff hg_coeff
        let q' := q - C lead * g
        have hCg_deg : (C lead * g).natDegree = m + 1 := by
          rw [natDegree_C_mul hlead_ne, hg_deg]
        have hCg0 : C lead * g ≠ 0 := mul_ne_zero (C_ne_zero.mpr hlead_ne) hg0
        have hq'_deg : q'.natDegree ≤ m := by
          by_cases hq'0 : q' = 0
          · simp [hq'0]
          · have hdeg_eq : q.degree = (C lead * g).degree := by
              rw [degree_eq_natDegree hq0, degree_eq_natDegree hCg0, hdeg, hCg_deg]
            have hlc_eq : q.leadingCoeff = (C lead * g).leadingCoeff := by
              simp only [leadingCoeff, hdeg, hCg_deg, coeff_C_mul, lead]
              exact (div_mul_cancel₀ _ hg_coeff).symm
            have hlt := degree_sub_lt_left hdeg_eq hq0 hlc_eq
            rw [degree_eq_natDegree hq'0, degree_eq_natDegree hq0, hdeg, Nat.cast_lt] at hlt
            omega
        obtain ⟨c, hc⟩ := ih q' hq'_deg
        refine ⟨fun i ↦ if hi : i.1 < m + 1 then c ⟨i.1, hi⟩ else lead, ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last,
          lt_self_iff_false]
        rw [← hc]
        dsimp [q', g]; ring
  obtain ⟨c, hc⟩ := hex d p hp
  have hc_eq : ∀ i : Fin (d + 1), c i = gegenbauerProjCoeff lam p i.1 := fun i ↦ by
    have hmeas : (∫ x, (gegenbauerPoly ℝ lam i.1).eval x * p.eval x ∂μ) =
        ∑ k : Fin (d + 1), c k *
          ∫ x, (gegenbauerPoly ℝ lam i.1).eval x * (gegenbauerPoly ℝ lam k.1).eval x ∂μ := by
      have hfun_m : (fun x ↦ (gegenbauerPoly ℝ lam i.1).eval x * p.eval x) =
          fun x ↦ ∑ k : Fin (d + 1),
            (C (c k) * gegenbauerPoly ℝ lam i.1 * gegenbauerPoly ℝ lam k.1).eval x := by
        ext x; conv_lhs => rw [hc]; simp only [eval_finsetSum, eval_mul, eval_C, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [eval_mul, eval_C]; ring
      rw [hfun_m, MeasureTheory.integral_finsetSum Finset.univ
        (fun k _ ↦ integrable_eval_jacobiMeasure (hμ 0) (hμ 0) _)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [eval_mul, eval_C]; ring
    have hsum : ∑ k : Fin (d + 1), c k *
          ∫ x, (gegenbauerPoly ℝ lam i.1).eval x * (gegenbauerPoly ℝ lam k.1).eval x ∂μ =
        ∑ k : Fin (d + 1), if k = i then c i * gegenbauerNormSq lam i.1 else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_jacobiMeasure_gegenbauer_mul]
      by_cases hki : k = i
      · subst hki; simp [gegenbauerNormSq_def, sq, mul_assoc]
      · rw [integral_gegenbauerPoly_mul_eq_zero hlam (fun h ↦ hki (Fin.ext h.symm)), mul_zero]
        simp [hki]
    rw [gegenbauerProjCoeff, hmeas, hsum, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have hpos := (gegenbauerNormSq_pos hlam i.1).ne'
    field_simp [hpos]
  conv_lhs => rw [hc]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [hc_eq i]

/-- Ultraspherical multiplication matrix `M_λ(a)[i, j]` (`0` gives Chebyshev multiplication). -/
noncomputable def ultrasphericalMulMatrix (lam : ℕ) (a : ℝ[X]) (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  if lam = 0 then chebyshevMulMatrix a n
  else Matrix.of fun i j ↦ gegenbauerProjCoeff (lam : ℝ) (a * gegenbauerPoly ℝ (lam : ℝ) j.1) i.1

/-- **Bandedness of ultraspherical multiplication matrices**: `M_λ(a)[i, j] = 0` whenever
`Int.natAbs ((i : ℤ) - (j : ℤ)) > a.natDegree` (bandwidth `2 * a.natDegree + 1`). -/
theorem ultrasphericalMulMatrix_eq_zero_of_band (lam : ℕ) (a : ℝ[X]) (n : ℕ) {i j : Fin n}
    (hij : a.natDegree < Int.natAbs ((i : ℤ) - (j : ℤ))) :
    ultrasphericalMulMatrix lam a n i j = 0 := by
  by_cases hlam0 : lam = 0
  · subst hlam0; simpa [ultrasphericalMulMatrix] using chebyshevMulMatrix_eq_zero_of_band a n hij
  · have hlam : (0 : ℝ) < lam := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hlam0)
    let μ := jacobiMeasure ((lam : ℝ) - 1 / 2) ((lam : ℝ) - 1 / 2)
    simp only [ultrasphericalMulMatrix, hlam0, ↓reduceIte, Matrix.of_apply, gegenbauerProjCoeff]
    have horth_lt : ∀ {u v : ℕ}, u + a.natDegree < v →
        ∫ x, (gegenbauerPoly ℝ (lam : ℝ) v).eval x *
          (a * gegenbauerPoly ℝ (lam : ℝ) u).eval x ∂μ = 0 := by
      intro u v huv
      let d := u + a.natDegree
      have hdeg : (a * gegenbauerPoly ℝ (lam : ℝ) u).natDegree ≤ d := by
        refine natDegree_mul_le.trans ?_
        rw [natDegree_gegenbauerPoly hlam u]; omega
      have hsum := poly_eq_sum_gegenbauer hlam d (a * gegenbauerPoly ℝ (lam : ℝ) u) hdeg
      have hfun : (fun x ↦ (gegenbauerPoly ℝ (lam : ℝ) v).eval x *
            (a * gegenbauerPoly ℝ (lam : ℝ) u).eval x) =
          fun x ↦ ∑ k : Fin (d + 1),
            (C (gegenbauerProjCoeff (lam : ℝ) (a * gegenbauerPoly ℝ (lam : ℝ) u) k.1) *
              gegenbauerPoly ℝ (lam : ℝ) v * gegenbauerPoly ℝ (lam : ℝ) k.1).eval x := by
        ext x
        conv_lhs => rw [hsum]
        simp only [eval_finsetSum, eval_mul, eval_C, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hfun, MeasureTheory.integral_finsetSum Finset.univ
        (fun k _ ↦ integrable_eval_jacobiMeasure (by linarith) (by linarith) _)]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hconst : (fun x ↦ (C (gegenbauerProjCoeff (lam : ℝ)
            (a * gegenbauerPoly ℝ (lam : ℝ) u) k.1) * gegenbauerPoly ℝ (lam : ℝ) v *
            gegenbauerPoly ℝ (lam : ℝ) k.1).eval x) =
          fun x ↦ gegenbauerProjCoeff (lam : ℝ) (a * gegenbauerPoly ℝ (lam : ℝ) u) k.1 *
            ((gegenbauerPoly ℝ (lam : ℝ) v).eval x * (gegenbauerPoly ℝ (lam : ℝ) k.1).eval x) := by
        ext x; simp only [eval_mul, eval_C]; ring
      rw [hconst, integral_const_mul, integral_jacobiMeasure_gegenbauer_mul,
        integral_gegenbauerPoly_mul_eq_zero hlam (by omega), mul_zero]
    rcases lt_or_gt_of_ne (show i.1 ≠ j.1 by omega) with hlt | hgt
    · have hji : i.1 + a.natDegree < j.1 := by omega
      have hcomm : (fun x ↦ (gegenbauerPoly ℝ (lam : ℝ) i.1).eval x *
            (a * gegenbauerPoly ℝ (lam : ℝ) j.1).eval x) =
          fun x ↦ (gegenbauerPoly ℝ (lam : ℝ) j.1).eval x *
            (a * gegenbauerPoly ℝ (lam : ℝ) i.1).eval x := by
        ext x; simp only [eval_mul]; ring
      rw [hcomm, horth_lt hji, zero_div]
    · have hij' : j.1 + a.natDegree < i.1 := by omega
      rw [horth_lt hij', zero_div]

/-- Exact action of `ultrasphericalMulMatrix lam a n` for `1 ≤ lam` and `j + deg(a) < n`. -/
theorem ultrasphericalMulMatrix_mulVec_single {lam : ℕ} (hlam : 1 ≤ lam) (a : ℝ[X]) (n : ℕ)
    {j : Fin n} (hj : j.1 + a.natDegree < n) :
    ∑ i : Fin n, ultrasphericalMulMatrix lam a n i j • gegenbauerPoly ℝ (lam : ℝ) i.1 =
      a * gegenbauerPoly ℝ (lam : ℝ) j.1 := by
  have hlam' : (0 : ℝ) < lam := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hdeg : (a * gegenbauerPoly ℝ (lam : ℝ) j.1).natDegree ≤ n - 1 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_gegenbauerPoly hlam' j.1]; omega
  have hsum := poly_eq_sum_gegenbauer hlam' (n - 1) (a * gegenbauerPoly ℝ (lam : ℝ) j.1) hdeg
  have hfin : n = (n - 1) + 1 := by omega
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr hfin.symm
  have h1 : a * gegenbauerPoly ℝ (lam : ℝ) j.1 =
      ∑ i : Fin n, C (gegenbauerProjCoeff (lam : ℝ)
        (a * gegenbauerPoly ℝ (lam : ℝ) j.1) i.1) * gegenbauerPoly ℝ (lam : ℝ) i.1 := by
    conv_lhs => rw [hsum]
    refine Fintype.sum_equiv e _ _ fun m ↦ ?_
    simp [e]
  conv_rhs => rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [ultrasphericalMulMatrix, show lam ≠ 0 by omega, smul_eq_C_mul]

/-- Exact basis-conversion action of `convChain r steps n` on any polynomial vector `v` in the
order-`r` basis (`0` denotes Chebyshev `T`): applying `convChain r steps n` produces the exact
order-`(r + steps)` coordinates of the same polynomial. -/
theorem sum_convChain_smul_eq (r steps n : ℕ) (v : Fin n → ℝ) :
    ∑ i : Fin n, (convChain r steps n *ᵥ v) i •
        (if r + steps = 0 then Chebyshev.T ℝ i.1 else
          gegenbauerPoly ℝ ((r + steps : ℕ) : ℝ) i.1) =
      ∑ j : Fin n, v j •
        (if r = 0 then Chebyshev.T ℝ j.1 else gegenbauerPoly ℝ (r : ℝ) j.1) := by
  induction steps with
  | zero => simp
  | succ s ih =>
    rw [← ih]
    have hstep : ∑ i : Fin n, (convChain r (s + 1) n *ᵥ v) i •
          (if r + (s + 1) = 0 then Chebyshev.T ℝ i.1 else
            gegenbauerPoly ℝ ((r + (s + 1) : ℕ) : ℝ) i.1) =
        ∑ k : Fin n, (convChain r s n *ᵥ v) k •
          ∑ i : Fin n, convStepMatrix (r + s) n i k •
            (if r + (s + 1) = 0 then Chebyshev.T ℝ i.1 else
              gegenbauerPoly ℝ ((r + (s + 1) : ℕ) : ℝ) i.1) := by
      rw [convChain_succ, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      conv_lhs =>
        arg 2; ext i
        rw [mul_comm (convStepMatrix (r + s) n i k) _, mul_smul]
      simp only [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.smul_sum]
    rw [hstep]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    by_cases hrs : r + s = 0
    · simp only [hrs, ↓reduceIte, show r + (s + 1) = 1 by omega, Nat.succ_ne_zero, Nat.cast_one,
        convStepMatrix_zero]
      exact (T_eq_sum_convMatrixS0 n k).symm
    · have hpos : (0 : ℝ) < ((r + s : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrs)
      have hcast : ((r + s : ℕ) : ℝ) + 1 = ((r + (s + 1) : ℕ) : ℝ) := by push_cast; ring
      simp only [hrs, ↓reduceIte, show r + (s + 1) ≠ 0 by omega,
        convStepMatrix_of_ne_zero hrs]
      have hg := (gegenbauerPoly_eq_sum_convMatrixS hpos n k).symm
      simpa only [hcast] using hg

/-- **Olver–Townsend preconditioned spectral matrix** (`eq:preconditioned-matrix-spectral`,
line 1217): `L̃ = D_N + ∑ r < N, S_{N - 1} ⋯ S_r M_r(a_r) D_r`. -/
noncomputable def ultrasphericalPrecondMatrix (N : ℕ) (a : Fin N → ℝ[X]) (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ultrasphericalDiffMatrix N n +
    ∑ r : Fin N, convChain r.1 (N - r.1) n * ultrasphericalMulMatrix r.1 (a r) n *
      ultrasphericalDiffMatrix r.1 n

/-- **Exactness of `ultrasphericalPrecondMatrix` on polynomial trial vectors**: for `1 ≤ N` and any
column `j` with `∀ r : Fin N, j.1 + (a r).natDegree < n + r.1`, column `j` of
`ultrasphericalPrecondMatrix N a n` expresses `diffOpPoly N a (T ℝ j)` exactly in `{C_0^N, …,
C_{n - 1}^N}`. -/
theorem ultrasphericalPrecondMatrix_mulVec_single_exact {N : ℕ} (hN : 1 ≤ N) (a : Fin N → ℝ[X])
    (n : ℕ) {j : Fin n} (hj : ∀ r : Fin N, j.1 + (a r).natDegree < n + r.1) :
    ∑ i : Fin n, ultrasphericalPrecondMatrix N a n i j • gegenbauerPoly ℝ (N : ℝ) i.1 =
      diffOpPoly N a (Chebyshev.T ℝ j.1) := by
  let e : Fin n → ℝ := Pi.single j 1
  have hcol : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n), M i j = (M *ᵥ e) i := fun M i ↦ by
    simp [Matrix.mulVec_single, e]
  simp only [ultrasphericalPrecondMatrix, Matrix.add_apply, Matrix.sum_apply, add_smul,
    Finset.sum_add_distrib, Finset.sum_smul, diffOpPoly_apply]
  congr 1
  · exact (iterate_derivative_T_eq_sum_ultrasphericalDiffMatrix hN j).symm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr_lt : r.1 < N := r.isLt
    have hjr := hj r
    let v : Fin n → ℝ := ultrasphericalDiffMatrix r.1 n *ᵥ e
    have hv_eq : ∑ l : Fin n, v l •
        (if r.1 = 0 then Chebyshev.T ℝ l.1 else gegenbauerPoly ℝ (r.1 : ℝ) l.1) =
        Polynomial.derivative^[r.1] (Chebyshev.T ℝ j.1) := by
      by_cases hr0 : r.1 = 0
      · simp [v, e, hr0, Matrix.mulVec_single, Matrix.one_apply]
      · have hr1 : 1 ≤ r.1 := Nat.pos_of_ne_zero hr0
        simp only [hr0, ↓reduceIte]
        have hcol_v : ∀ l : Fin n, v l = ultrasphericalDiffMatrix r.1 n l j := fun l ↦ by
          simpa [v] using (hcol (ultrasphericalDiffMatrix r.1 n) l).symm
        simp_rw [hcol_v]
        exact (iterate_derivative_T_eq_sum_ultrasphericalDiffMatrix hr1 j).symm
    let w : Fin n → ℝ := ultrasphericalMulMatrix r.1 (a r) n *ᵥ v
    have hw_eq : ∑ k : Fin n, w k •
        (if r.1 = 0 then Chebyshev.T ℝ k.1 else gegenbauerPoly ℝ (r.1 : ℝ) k.1) =
        a r * Polynomial.derivative^[r.1] (Chebyshev.T ℝ j.1) := by
      have hw_sum : ∑ k : Fin n, w k •
          (if r.1 = 0 then Chebyshev.T ℝ k.1 else gegenbauerPoly ℝ (r.1 : ℝ) k.1) =
          ∑ l : Fin n, v l • ∑ k : Fin n, ultrasphericalMulMatrix r.1 (a r) n k l •
            (if r.1 = 0 then Chebyshev.T ℝ k.1 else gegenbauerPoly ℝ (r.1 : ℝ) k.1) := by
        simp only [w, Matrix.mulVec, dotProduct, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [mul_comm (ultrasphericalMulMatrix r.1 (a r) n _ l) (v l), mul_smul]
        exact (Finset.smul_sum).symm
      rw [hw_sum]
      by_cases hr0 : r.1 = 0
      · simp only [hr0, ↓reduceIte] at hv_eq ⊢
        have hjl : v j = 1 := by simp [v, e, hr0, Matrix.mulVec_single]
        have h_other : ∀ l : Fin n, l ≠ j → v l = 0 := fun l hl ↦ by
          simp [v, e, hr0, Matrix.mulVec_single, hl]
        rw [Fintype.sum_eq_single j fun l hl ↦ by rw [h_other l hl, zero_smul], hjl, one_smul]
        rw [hr0] at hjr
        simp only [ultrasphericalMulMatrix, ↓reduceIte, Function.iterate_zero, id_eq]
        exact chebyshevMulMatrix_mulVec_single (a r) n (by omega)
      · have hr1 : 1 ≤ r.1 := Nat.pos_of_ne_zero hr0
        simp only [hr0, ↓reduceIte] at hv_eq ⊢
        by_cases hjr_lt : j.1 < r.1
        · have hv0 : ∀ l : Fin n, v l = 0 := fun l ↦ by
            rw [show v l = ultrasphericalDiffMatrix r.1 n l j from by
              simp [v, e, Matrix.mulVec_single]]
            exact ultrasphericalDiffMatrix_eq_zero_of_ne hr1 (by omega)
          have hderiv0 : Polynomial.derivative^[r.1] (Chebyshev.T ℝ j.1) = 0 :=
            iterate_derivative_T_of_lt hjr_lt
          simp [hv0, hderiv0]
        · let l₀ : Fin n := ⟨j.1 - r.1, by omega⟩
          have hl₀ : j.1 = l₀.1 + r.1 := by dsimp [l₀]; omega
          have h_other : ∀ l : Fin n, l ≠ l₀ → v l = 0 := fun l hl ↦ by
            rw [show v l = ultrasphericalDiffMatrix r.1 n l j from by
              simp [v, e, Matrix.mulVec_single]]
            exact ultrasphericalDiffMatrix_eq_zero_of_ne hr1
              (fun h ↦ hl (Fin.ext (by dsimp [l₀]; omega)))
          rw [Fintype.sum_eq_single l₀ fun l hl ↦ by rw [h_other l hl, zero_smul]]
          rw [ultrasphericalMulMatrix_mulVec_single hr1 (a r) n (by dsimp [l₀]; omega)]
          have hv_l0 : ∑ l : Fin n, v l • gegenbauerPoly ℝ (r.1 : ℝ) l.1 =
              v l₀ • gegenbauerPoly ℝ (r.1 : ℝ) l₀.1 :=
            Fintype.sum_eq_single l₀ fun l hl ↦ by rw [h_other l hl, zero_smul]
          rw [hv_l0] at hv_eq
          rw [← mul_smul_comm, hv_eq]
    have hchain := sum_convChain_smul_eq r.1 (N - r.1) n w
    have hrN : r.1 + (N - r.1) = N := by omega
    rw [hrN] at hchain
    simp only [show N ≠ 0 by omega, ↓reduceIte] at hchain
    have heq_vec : ∀ i : Fin n,
        (convChain r.1 (N - r.1) n * ultrasphericalMulMatrix r.1 (a r) n *
          ultrasphericalDiffMatrix r.1 n) i j =
          (convChain r.1 (N - r.1) n *ᵥ w) i := fun i ↦ by
      rw [hcol (convChain r.1 (N - r.1) n * ultrasphericalMulMatrix r.1 (a r) n *
        ultrasphericalDiffMatrix r.1 n) i, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
    simp_rw [heq_vec]
    exact hchain.trans hw_eq

/-- **Bandedness of `ultrasphericalPrecondMatrix`**: for bandwidth `2 * N + dmax` where
`∀ r, (a r).natDegree ≤ dmax`, every entry with `2 * N + dmax < |i - j|` vanishes. -/
theorem ultrasphericalPrecondMatrix_banded (N : ℕ) (a : Fin N → ℝ[X]) (n dmax : ℕ)
    (hd : ∀ r : Fin N, (a r).natDegree ≤ dmax) {i j : Fin n}
    (hij : 2 * N + dmax < Int.natAbs ((i : ℤ) - (j : ℤ))) :
    ultrasphericalPrecondMatrix N a n i j = 0 := by
  rw [ultrasphericalPrecondMatrix, Matrix.add_apply, Matrix.sum_apply]
  have hD : ultrasphericalDiffMatrix N n i j = 0 := by
    by_cases hN0 : N = 0
    · subst hN0
      have hne : i ≠ j := fun h ↦ by subst h; simp at hij
      simp [hne]
    · exact ultrasphericalDiffMatrix_eq_zero_of_ne (Nat.pos_of_ne_zero hN0) (by omega)
  have hterms : ∀ r ∈ Finset.univ,
      (convChain r.1 (N - r.1) n * ultrasphericalMulMatrix r.1 (a r) n *
        ultrasphericalDiffMatrix r.1 n) i j = 0 := fun r _ ↦ by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k.1 + r.1 = j.1
    · rw [Matrix.mul_apply]
      have hmid : ∑ l : Fin n, convChain r.1 (N - r.1) n i l *
          ultrasphericalMulMatrix r.1 (a r) n l k = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        by_cases hl : i.1 ≤ l.1 ∧ l.1 ≤ i.1 + 2 * (N - r.1)
        · have hband : (a r).natDegree < Int.natAbs ((l : ℤ) - (k : ℤ)) := by
            have := hd r; omega
          rw [ultrasphericalMulMatrix_eq_zero_of_band r.1 (a r) n hband, mul_zero]
        · rw [convChain_eq_zero_of_not_band r.1 (N - r.1) n hl, zero_mul]
      rw [hmid, zero_mul]
    · have hD0 : ultrasphericalDiffMatrix r.1 n k j = 0 := by
        by_cases hr0 : r.1 = 0
        · have hne : k ≠ j := fun h ↦ hk (by subst h; omega)
          simp [hr0, hne]
        · exact ultrasphericalDiffMatrix_eq_zero_of_ne (Nat.pos_of_ne_zero hr0) (Ne.symm hk)
      rw [hD0, mul_zero]
  rw [hD, zero_add, Finset.sum_eq_zero hterms]

/-- Olver–Townsend right diagonal preconditioner `R` (`eq:olver-townsend-right`, line 1230):
`R = 1/(2^(N-1)(N-1)!) diag(1,…,1, 1/N, 1/(N+1), …)`. -/
noncomputable def olverTownsendRightPrecond (N n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun k : Fin n ↦
    ((2 : ℝ) ^ (N - 1) * ((N - 1).factorial : ℝ))⁻¹ * if k.1 < N then 1 else (k.1 : ℝ)⁻¹

/-- **Exact shift-by-`N` cancellation**: for `1 ≤ N`, `D_N * R` has `1` on the `N`-th superdiagonal
(`j = i + N`) and `0` everywhere else. -/
theorem ultrasphericalDiffMatrix_mul_olverTownsendRightPrecond {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    (i j : Fin n) :
    (ultrasphericalDiffMatrix N n * olverTownsendRightPrecond N n) i j =
      if j.1 = i.1 + N then 1 else 0 := by
  rw [olverTownsendRightPrecond, Matrix.mul_diagonal]
  simp only [ultrasphericalDiffMatrix_of_ne_zero (show N ≠ 0 by omega)]
  split_ifs with hij hjN
  · omega
  · have hjpos : (j.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac : ((2 : ℝ) ^ (N - 1) * ((N - 1).factorial : ℝ)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    field_simp [hfac, hjpos]
  · ring
  · ring

/-- Bordered Olver–Townsend system matrix `Ã(n)` (`main_plain.tex` line 1226) placing the `N`
boundary condition rows `B(T_j)` above the first `n - N` rows of `ultrasphericalPrecondMatrix`. -/
noncomputable def ultrasphericalBorderedMatrix (n N : ℕ) (B : ℝ[X] →ₗ[ℝ] Fin N → ℝ)
    (a : Fin N → ℝ[X]) : Matrix (Fin n) (Fin n) ℝ :=
  chebyshevBorderedMatrix n N B (ultrasphericalPrecondMatrix N a n)

/-- Compact-perturbation matrix `K_n := Ã(n) * R_n - I_n` (`eq:identity-plus-compact-spectral`,
`main_plain.tex` line 1237). -/
noncomputable def ultrasphericalCompactPerturbation (n N : ℕ) (B : ℝ[X] →ₗ[ℝ] Fin N → ℝ)
    (a : Fin N → ℝ[X]) : Matrix (Fin n) (Fin n) ℝ :=
  ultrasphericalBorderedMatrix n N B a * olverTownsendRightPrecond N n - 1

/-- **Identity-plus-perturbation decomposition (`eq:identity-plus-compact-spectral`, line 1237)**:
`Ã(n) * R_n = I_n + K_n`. -/
theorem ultrasphericalBorderedMatrix_mul_olverTownsendRightPrecond_eq_one_add (n N : ℕ)
    (B : ℝ[X] →ₗ[ℝ] Fin N → ℝ) (a : Fin N → ℝ[X]) :
    ultrasphericalBorderedMatrix n N B a * olverTownsendRightPrecond N n =
      1 + ultrasphericalCompactPerturbation n N B a := by
  simp [ultrasphericalCompactPerturbation]

/-- **Exact interior cancellation of `D_N * R_n` against `I_n` (`main_plain.tex` lines
1230–1238)**: for `1 ≤ N` and every interior row `i` with `N ≤ i`, the leading-order product
`(D_N * R_n)[i - N, j]` cancels `I_n[i, j]` identically, so `K_n[i, j]` consists purely of the
lower-order ultraspherical terms `r < N`. -/
theorem ultrasphericalCompactPerturbation_interior_eq {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    (B : ℝ[X] →ₗ[ℝ] Fin N → ℝ) (a : Fin N → ℝ[X]) {i j : Fin n} (hi : N ≤ i.1) :
    ultrasphericalCompactPerturbation n N B a i j =
      ∑ r : Fin N,
        (convChain r.1 (N - r.1) n * ultrasphericalMulMatrix r.1 (a r) n *
          ultrasphericalDiffMatrix r.1 n * olverTownsendRightPrecond N n)
          ⟨i.1 - N, by omega⟩ j := by
  have hnot : ¬ (i.1 < N) := by omega
  have hrow :
      (ultrasphericalBorderedMatrix n N B a * olverTownsendRightPrecond N n) i j =
        (ultrasphericalPrecondMatrix N a n * olverTownsendRightPrecond N n)
          ⟨i.1 - N, by omega⟩ j := by
    simp only [Matrix.mul_apply, ultrasphericalBorderedMatrix, chebyshevBorderedMatrix_apply,
      hnot, ↓reduceDIte]
  rw [ultrasphericalCompactPerturbation, Matrix.sub_apply, hrow, ultrasphericalPrecondMatrix,
    Matrix.add_mul, Matrix.sum_mul, Matrix.add_apply, Matrix.sum_apply,
    ultrasphericalDiffMatrix_mul_olverTownsendRightPrecond hN n]
  have hid : (if j.1 = (i.1 - N) + N then (1 : ℝ) else 0) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    rw [Nat.sub_add_cancel hi, Matrix.one_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (Fin.ext h1.symm))
    · exact False.elim (h1 (congrArg Fin.val h2).symm)
    · rfl
  rw [hid]
  exact add_sub_cancel_left _ _

end OlverTownsendAssembly

/-! ### 2. Continuous Hilbert-Space FOP Preconditioners and Section 4 Erratum -/

section ContinuousHilbertFOP

private lemma neg_one_lt_nat_sub_half {N : ℕ} (hN : 1 ≤ N) : (-1 : ℝ) < (N : ℝ) - 1 / 2 := by
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

private lemma gegenbauerNormSq_step_le {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    gegenbauerNormSq (N : ℝ) k ≤ gegenbauerNormSq (N : ℝ) (k + 1) := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [gegenbauerNormSq_eq hNp k, gegenbauerNormSq_eq hNp (k + 1)]
  have hpi : 0 < Real.pi * (2 : ℝ) ^ (1 - 2 * (N : ℝ)) :=
    mul_pos Real.pi_pos (Real.rpow_pos_of_pos two_pos _)
  have hGpos : 0 < Real.Gamma ((k : ℝ) + 2 * (N : ℝ)) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hGsucc : Real.Gamma (((k + 1 : ℕ) : ℝ) + 2 * (N : ℝ)) =
      ((k : ℝ) + 2 * (N : ℝ)) * Real.Gamma ((k : ℝ) + 2 * (N : ℝ)) := by
    rw [show (((k + 1 : ℕ) : ℝ) + 2 * (N : ℝ)) = ((k : ℝ) + 2 * (N : ℝ)) + 1 by push_cast; ring,
      Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) k])]
  have hkfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hkfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hGamN_pos : 0 < Real.Gamma (N : ℝ) := Real.Gamma_pos_of_pos hNp
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [hGsucc, hkfac]
  have hnum_le : ((k : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) + (N : ℝ)) ≤
      ((k : ℝ) + 2 * (N : ℝ)) * ((k : ℝ) + (N : ℝ)) := by
    push_cast; nlinarith
  have hden1 : 0 < (k.factorial : ℝ) * ((k : ℝ) + (N : ℝ)) * (Real.Gamma (N : ℝ)) ^ 2 := by
    positivity
  have hden2 : 0 < ((k : ℝ) + 1) * (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) + (N : ℝ)) *
      (Real.Gamma (N : ℝ)) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hrew1 : Real.pi * (2 : ℝ) ^ (1 - 2 * (N : ℝ)) * Real.Gamma ((k : ℝ) + 2 * (N : ℝ)) *
      (((k : ℝ) + 1) * (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) + (N : ℝ)) *
        (Real.Gamma (N : ℝ)) ^ 2) =
      (Real.pi * (2 : ℝ) ^ (1 - 2 * (N : ℝ)) * Real.Gamma ((k : ℝ) + 2 * (N : ℝ)) *
        (k.factorial : ℝ) * (Real.Gamma (N : ℝ)) ^ 2) *
      (((k : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) + (N : ℝ))) := by ring
  have hrew2 : Real.pi * (2 : ℝ) ^ (1 - 2 * (N : ℝ)) *
      (((k : ℝ) + 2 * (N : ℝ)) * Real.Gamma ((k : ℝ) + 2 * (N : ℝ))) *
      ((k.factorial : ℝ) * ((k : ℝ) + (N : ℝ)) * (Real.Gamma (N : ℝ)) ^ 2) =
      (Real.pi * (2 : ℝ) ^ (1 - 2 * (N : ℝ)) * Real.Gamma ((k : ℝ) + 2 * (N : ℝ)) *
        (k.factorial : ℝ) * (Real.Gamma (N : ℝ)) ^ 2) *
      (((k : ℝ) + 2 * (N : ℝ)) * ((k : ℝ) + (N : ℝ))) := by ring
  rw [hrew1, hrew2]
  exact mul_le_mul_of_nonneg_left hnum_le (by positivity)

private lemma gegenbauerNormSq_zero_le {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    gegenbauerNormSq (N : ℝ) 0 ≤ gegenbauerNormSq (N : ℝ) k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (gegenbauerNormSq_step_le hN k)

/-- Orthonormal-to-standard basis rescaling sequence `‖T_k‖ / ‖C_k^(N)‖` for `R_l`. -/
noncomputable def rlScale (N k : ℕ) : ℝ :=
  Real.sqrt (TauCeti.chebyshevTNormSq k) / Real.sqrt (gegenbauerNormSq (N : ℝ) k)

/-- Uniform upper bound on `rlScale N` for `1 ≤ N`. -/
theorem rlScale_bounded {N : ℕ} (hN : 1 ≤ N) :
    ∃ C : ℝ, ∀ k : ℕ, |rlScale N k| ≤ C := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hg0 : 0 < Real.sqrt (gegenbauerNormSq (N : ℝ) 0) :=
    Real.sqrt_pos.mpr (gegenbauerNormSq_pos hNp 0)
  refine ⟨Real.sqrt Real.pi / Real.sqrt (gegenbauerNormSq (N : ℝ) 0), fun k ↦ ?_⟩
  rw [rlScale, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hcheb : TauCeti.chebyshevTNormSq k ≤ Real.pi := by
    by_cases hk : k = 0
    · subst hk; rw [TauCeti.chebyshevTNormSq_zero]
    · rw [TauCeti.chebyshevTNormSq_of_ne_zero hk]; linarith [Real.pi_pos]
  exact div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hcheb) hg0
    (Real.sqrt_le_sqrt (gegenbauerNormSq_zero_le hN k))

/-- `ℓ^∞` membership of `rlScale N` for `1 ≤ N`. -/
theorem rlScale_memLp_top {N : ℕ} (hN : 1 ≤ N) : Memℓp (rlScale N) ⊤ := by
  obtain ⟨C, hC⟩ := rlScale_bounded hN
  exact memℓp_infty ⟨C, by rintro _ ⟨i, rfl⟩; simpa [Real.norm_eq_abs] using hC i⟩

/-- Diagonal scaling sequence `1/(2^(N-1)(N-1)!) * (1 if k < N else 1/k)` for `R_r`. -/
noncomputable def rrScale (N k : ℕ) : ℝ :=
  ((2 : ℝ) ^ (N - 1) * ((N - 1).factorial : ℝ))⁻¹ * if k < N then 1 else (k : ℝ)⁻¹

/-- Uniform upper bound on `rrScale N`. -/
theorem rrScale_bounded (N : ℕ) :
    ∃ C : ℝ, ∀ k : ℕ, |rrScale N k| ≤ C := by
  let c0 : ℝ := ((2 : ℝ) ^ (N - 1) * ((N - 1).factorial : ℝ))⁻¹
  have hc0 : 0 ≤ c0 := by positivity
  refine ⟨c0, fun k ↦ ?_⟩
  rw [rrScale, abs_of_nonneg (by positivity)]
  have hinv : (if k < N then (1 : ℝ) else (k : ℝ)⁻¹) ≤ 1 := by
    split_ifs with hk
    · exact le_rfl
    · by_cases hk0 : k = 0
      · simp [hk0]
      · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.pos_of_ne_zero hk0)
  simpa [c0] using mul_le_mul_of_nonneg_left hinv hc0

/-- Spectral weight `(1 + k^2)^(1/2)` generating the weighted Sobolev sequence space `ℓ²_λ`
(`main_plain.tex` line 1244). -/
noncomputable def ellTwoWeight (k : ℕ) : ℝ :=
  Real.sqrt (1 + (k : ℝ) ^ 2)

theorem ellTwoWeight_pos (k : ℕ) : 0 < ellTwoWeight k :=
  Real.sqrt_pos.mpr (by positivity)

theorem one_le_ellTwoWeight (k : ℕ) : 1 ≤ ellTwoWeight k := by
  rw [ellTwoWeight, Real.le_sqrt (by norm_num) (by positivity)]
  nlinarith [sq_nonneg (k : ℝ)]

/-- Weighted Hilbert sequence space `ℓ²_λ` (`main_plain.tex` lines 1243–1245) realized as a
fractional Hilbert scale on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
abbrev ellTwoWeighted (lam : ℝ) : Type :=
  HilbertBasis.HilbertScale HilbertBasis.stdL2Basis ellTwoWeight ellTwoWeight_pos lam

/-- Squared norm formula `‖u‖_{ℓ²_λ}^2 = ∑' k, (1 + k^2)^λ * (u k)^2` (`main_plain.tex` line
1244). -/
theorem ellTwoWeighted_norm_sq (lam : ℝ) (u : ellTwoWeighted lam) :
    ‖u‖ ^ 2 = ∑' k : ℕ, (1 + (k : ℝ) ^ 2) ^ lam * (u.val k) ^ 2 := by
  rw [HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm,
    HilbertBasis.stdL2Basis.hilbertScaleNorm_sq (fun k ↦ (ellTwoWeight_pos k).le) lam u.val]
  refine tsum_congr fun k ↦ ?_
  simp only [HilbertBasis.stdL2Basis_repr_apply, ellTwoWeight]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    show (1 / 2 : ℝ) * (2 * lam) = lam by ring]

/-- **Operator-norm convergence implies `O(1)` condition-number convergence (`main_plain.tex`
lines 1249–1255)**: if a sequence of bounded operators `T_n : E →L[ℝ] E` on a complete real
normed space (such as `ellTwoWeighted lam` for `0 ≤ lam`) converges in operator norm to an
invertible operator `e : E ≃L[ℝ] E` (e.g. `I + K` with `K` compact and injective), then for all
sufficiently large `n`, `T_n` is invertible and its condition number `‖T_n‖ * ‖T_n⁻¹‖` converges
to `‖e‖ * ‖e⁻¹‖ = O(1)`. -/
theorem tendsto_condNumber_of_tendsto_opNorm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (e : E ≃L[ℝ] E) (T : ℕ → (E →L[ℝ] E))
    (hT : Filter.Tendsto (fun n ↦ ‖T n - (e : E →L[ℝ] E)‖) Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ,
      (∀ n ≥ N₀, ∃ e_n : E ≃L[ℝ] E,
        (e_n : E →L[ℝ] E) = T n ∧
        ‖(e_n.symm : E →L[ℝ] E)‖ ≤
          ‖(e.symm : E →L[ℝ] E)‖ / (1 - ‖(e.symm : E →L[ℝ] E)‖ * ‖(e : E →L[ℝ] E) - T n‖)) ∧
      (∀ e_seq : ℕ → E ≃L[ℝ] E,
        (∀ n ≥ N₀, (e_seq n : E →L[ℝ] E) = T n) →
        Filter.Tendsto
          (fun n ↦ ‖T n‖ * ‖((e_seq n).symm : E →L[ℝ] E)‖)
          Filter.atTop
          (nhds (‖(e : E →L[ℝ] E)‖ * ‖(e.symm : E →L[ℝ] E)‖))) := by
  let invE : E →L[ℝ] E := (e.symm : E →L[ℝ] E)
  let c : ℝ := ‖invE‖
  have hc_nn : 0 ≤ c := norm_nonneg invE
  have hsmall : ∀ᶠ n in Filter.atTop, c * ‖(e : E →L[ℝ] E) - T n‖ < 1 / 2 := by
    have hlim : Filter.Tendsto (fun n ↦ c * ‖(e : E →L[ℝ] E) - T n‖) Filter.atTop (nhds 0) := by
      have hT' : Filter.Tendsto (fun n ↦ ‖(e : E →L[ℝ] E) - T n‖) Filter.atTop (nhds 0) := by
        simpa only [norm_sub_rev] using hT
      simpa using hT'.const_mul c
    exact (tendsto_order.mp hlim).2 (1 / 2) (by norm_num)
  rw [Filter.eventually_atTop] at hsmall
  obtain ⟨N₀, hN₀⟩ := hsmall
  have hinv_at : ∀ n, c * ‖(e : E →L[ℝ] E) - T n‖ < 1 →
      ∃ e_n : E ≃L[ℝ] E,
        (e_n : E →L[ℝ] E) = T n ∧
        ‖(e_n.symm : E →L[ℝ] E)‖ ≤
          c / (1 - c * ‖(e : E →L[ℝ] E) - T n‖) ∧
        ‖(e_n.symm : E →L[ℝ] E) - invE‖ ≤
          c * (c * ‖(e : E →L[ℝ] E) - T n‖) / (1 - c * ‖(e : E →L[ℝ] E) - T n‖) := by
    intro n hn_lt
    let X : E →L[ℝ] E := invE.comp ((e : E →L[ℝ] E) - T n)
    have hX_le : ‖X‖ ≤ c * ‖(e : E →L[ℝ] E) - T n‖ := ContinuousLinearMap.opNorm_comp_le _ _
    have hX_lt1 : ‖X‖ < 1 := hX_le.trans_lt hn_lt
    have hsum_X : Summable fun k : ℕ ↦ X ^ k := summable_geometric_of_norm_lt_one hX_lt1
    let S : E →L[ℝ] E := ∑' k : ℕ, X ^ k
    have hS_left : (1 - X) * S = 1 := by
      have hmul : X * S = ∑' k : ℕ, X ^ (k + 1) := by
        rw [← hsum_X.tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        rw [pow_succ']
      have hsplit : S = 1 + ∑' k : ℕ, X ^ (k + 1) := by
        change ∑' k : ℕ, X ^ k = 1 + ∑' k : ℕ, X ^ (k + 1)
        rw [hsum_X.tsum_eq_zero_add, pow_zero]
      rw [sub_mul, one_mul, hmul, hsplit, add_sub_cancel_right]
    have hS_right : S * (1 - X) = 1 := by
      have hmul : S * X = ∑' k : ℕ, X ^ (k + 1) := by
        rw [← hsum_X.tsum_mul_right]
        refine tsum_congr fun k ↦ ?_
        rw [pow_succ]
      have hsplit : S = 1 + ∑' k : ℕ, X ^ (k + 1) := by
        change ∑' k : ℕ, X ^ k = 1 + ∑' k : ℕ, X ^ (k + 1)
        rw [hsum_X.tsum_eq_zero_add, pow_zero]
      rw [mul_sub, mul_one, hmul, hsplit, add_sub_cancel_right]
    have hTn_eq : T n = (e : E →L[ℝ] E).comp (1 - X) := by
      ext v
      rw [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self]
      change T n v = e (v - e.symm (e v - T n v))
      rw [map_sub, e.apply_symm_apply (e v - T n v), sub_sub_cancel]
    let invTn : E →L[ℝ] E := S.comp invE
    have hleft_inv : ∀ v : E, invTn (T n v) = v := fun v ↦ by
      have h1 : invE (T n v) = (1 - X) v := by
        rw [hTn_eq, ContinuousLinearMap.comp_apply]
        exact e.symm_apply_apply _
      change S (invE (T n v)) = v
      rw [h1]
      exact congrFun (congrArg DFunLike.coe hS_right) v
    have hright_inv : ∀ v : E, T n (invTn v) = v := fun v ↦ by
      have h1 : (1 - X) (S (invE v)) = invE v :=
        congrFun (congrArg DFunLike.coe hS_left) (invE v)
      change T n (S (invE v)) = v
      rw [hTn_eq, ContinuousLinearMap.comp_apply, h1]
      exact e.apply_symm_apply v
    let e_n : E ≃L[ℝ] E :=
      { toLinearEquiv :=
          { toFun := T n
            map_add' := map_add (T n)
            map_smul' := map_smul (T n)
            invFun := invTn
            left_inv := hleft_inv
            right_inv := hright_inv }
        continuous_toFun := (T n).continuous
        continuous_invFun := invTn.continuous }
    have hpow_norm : ∀ k : ℕ, ‖X ^ k‖ ≤ ‖X‖ ^ k := fun k ↦ by
      induction k with
      | zero =>
        rw [pow_zero, pow_zero]
        exact ContinuousLinearMap.norm_id_le
      | succ k ih =>
        rw [pow_succ, pow_succ]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right ih (norm_nonneg X))
    have hS_norm : ‖S‖ ≤ (1 - ‖X‖)⁻¹ := by
      have hX_norm_lt1 : ‖‖X‖‖ < 1 := by simpa using hX_lt1
      have hsum_X_norm : Summable fun k : ℕ ↦ ‖X ^ k‖ :=
        (summable_geometric_of_norm_lt_one hX_norm_lt1).of_nonneg_of_le
          (fun _ ↦ norm_nonneg _) hpow_norm
      have hle : ‖S‖ ≤ ∑' k : ℕ, ‖X‖ ^ k :=
        (norm_tsum_le_tsum_norm hsum_X_norm).trans
          (hsum_X_norm.tsum_le_tsum hpow_norm
            (summable_geometric_of_norm_lt_one hX_norm_lt1))
      rw [tsum_geometric_of_lt_one (norm_nonneg X) hX_lt1] at hle
      exact hle
    have hden_pos : 0 < 1 - c * ‖(e : E →L[ℝ] E) - T n‖ := by linarith
    have hinv_le1 : (1 - ‖X‖)⁻¹ ≤ (1 - c * ‖(e : E →L[ℝ] E) - T n‖)⁻¹ :=
      inv_anti₀ hden_pos (by linarith)
    have hsymm_norm : ‖(e_n.symm : E →L[ℝ] E)‖ ≤ c / (1 - c * ‖(e : E →L[ℝ] E) - T n‖) := by
      have hcomp : ‖invTn‖ ≤ ‖S‖ * ‖invE‖ := ContinuousLinearMap.opNorm_comp_le S invE
      calc
        ‖(e_n.symm : E →L[ℝ] E)‖ = ‖invTn‖ := rfl
        _ ≤ ‖S‖ * c := hcomp
        _ ≤ (1 - c * ‖(e : E →L[ℝ] E) - T n‖)⁻¹ * c :=
          mul_le_mul_of_nonneg_right (hS_norm.trans hinv_le1) hc_nn
        _ = c / (1 - c * ‖(e : E →L[ℝ] E) - T n‖) := by rw [div_eq_inv_mul]
    have hdiff_eq : (e_n.symm : E →L[ℝ] E) - invE = (S * X).comp invE := by
      have hSX : S - 1 = S * X := by
        have h1 : S * (1 - X) = 1 := hS_right
        rw [mul_sub, mul_one] at h1
        exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp h1).trans (add_comm _ _))
      ext v
      change invTn v - invE v = (S * X) (invE v)
      have hsub := congrFun (congrArg DFunLike.coe hSX) (invE v)
      simpa [invTn, sub_apply, one_apply_eq_self] using hsub
    have hdiff_norm : ‖(e_n.symm : E →L[ℝ] E) - invE‖ ≤
        c * (c * ‖(e : E →L[ℝ] E) - T n‖) / (1 - c * ‖(e : E →L[ℝ] E) - T n‖) := by
      rw [hdiff_eq]
      calc
        ‖(S * X).comp invE‖ ≤ ‖S * X‖ * c := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖S‖ * ‖X‖) * c :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le S X) hc_nn
        _ ≤ ((1 - c * ‖(e : E →L[ℝ] E) - T n‖)⁻¹ * (c * ‖(e : E →L[ℝ] E) - T n‖)) * c := by
          refine mul_le_mul_of_nonneg_right ?_ hc_nn
          exact mul_le_mul (hS_norm.trans hinv_le1) hX_le (norm_nonneg X)
            (inv_nonneg.mpr hden_pos.le)
        _ = c * (c * ‖(e : E →L[ℝ] E) - T n‖) / (1 - c * ‖(e : E →L[ℝ] E) - T n‖) := by
          rw [div_eq_inv_mul]; ring
    exact ⟨e_n, rfl, hsymm_norm, hdiff_norm⟩
  refine ⟨N₀, fun n hn ↦ ?_, fun e_seq he_seq ↦ ?_⟩
  · obtain ⟨e_n, he_n, hsymm, _⟩ := hinv_at n ((hN₀ n hn).trans (by norm_num))
    exact ⟨e_n, he_n, hsymm⟩
  · have hT_norm : Filter.Tendsto (fun n ↦ ‖T n‖) Filter.atTop (nhds ‖(e : E →L[ℝ] E)‖) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hT
      rw [Real.norm_eq_abs]
      exact abs_norm_sub_norm_le (T n) (e : E →L[ℝ] E)
    have hsymm_tendsto :
        Filter.Tendsto
          (fun n ↦ ‖((e_seq n).symm : E →L[ℝ] E)‖)
          Filter.atTop (nhds c) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound : Filter.Tendsto
          (fun n ↦ c * (c * ‖(e : E →L[ℝ] E) - T n‖) / (1 - c * ‖(e : E →L[ℝ] E) - T n‖))
          Filter.atTop (nhds 0) := by
        have hnum : Filter.Tendsto (fun n ↦ c * (c * ‖(e : E →L[ℝ] E) - T n‖))
            Filter.atTop (nhds 0) := by
          have hT' : Filter.Tendsto (fun n ↦ ‖(e : E →L[ℝ] E) - T n‖) Filter.atTop (nhds 0) := by
            simpa only [norm_sub_rev] using hT
          simpa using (hT'.const_mul c).const_mul c
        have hden : Filter.Tendsto (fun n ↦ 1 - c * ‖(e : E →L[ℝ] E) - T n‖)
            Filter.atTop (nhds 1) := by
          have hT' : Filter.Tendsto (fun n ↦ ‖(e : E →L[ℝ] E) - T n‖) Filter.atTop (nhds 0) := by
            simpa only [norm_sub_rev] using hT
          simpa using tendsto_const_nhds.sub (hT'.const_mul c)
        exact (hnum.div hden one_ne_zero).trans_eq (by simp)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      rw [Filter.eventually_atTop]
      refine ⟨N₀, fun n hn ↦ ?_⟩
      obtain ⟨e_n, he_n, _, hdiff⟩ := hinv_at n ((hN₀ n hn).trans (by norm_num))
      have heq_inv : (e_seq n).symm = e_n.symm := by
        ext v
        have h1 : (e_seq n) ((e_seq n).symm v) = (e_seq n) (e_n.symm v) := by
          rw [(e_seq n).apply_symm_apply v]
          symm
          change (e_seq n : E →L[ℝ] E) (e_n.symm v) = v
          rw [he_seq n hn, ← he_n]
          exact e_n.apply_symm_apply v
        exact (e_seq n).injective h1
      rw [heq_inv, Real.norm_eq_abs]
      exact (abs_norm_sub_norm_le _ _).trans hdiff
    exact hT_norm.mul hsymm_tendsto

/-- **Concrete Dirichlet `O(1)` condition-number witness (`main_plain.tex` lines 1248–1255)**:
for `d/dx` (`N = 1`, `a = 0`) with right Dirichlet boundary `u(1) = 0` (`B p = ![p.eval 1]`) at
`λ = 0` (`ellTwoWeighted 0`), the bordered preconditioned operators `T_n = I + K_n` (whose top-left
`n × n` block is `Ã(n) * R_n`) converge in operator norm to an invertible rank-one perturbation
`I + K` on `lp (fun _ : ℕ ↦ ℝ) 2`, so `‖T_n‖ * ‖T_n⁻¹‖ → ‖I + K‖ * ‖(I + K)⁻¹‖ = O(1)`. -/
theorem dirichletFirstOrder_ellTwo_convergence_witness :
    let B : ℝ[X] →ₗ[ℝ] Fin 1 → ℝ :=
      { toFun := fun p ↦ ![p.eval 1]
        map_add' := fun p q ↦ by ext i; fin_cases i; simp
        map_smul' := fun r p ↦ by ext i; fin_cases i; simp }
    (∀ (n : ℕ) (i j : Fin n),
      (ultrasphericalBorderedMatrix n 1 B 0 * olverTownsendRightPrecond 1 n) i j =
        (1 : Matrix (Fin n) (Fin n) ℝ) i j +
          if i.1 = 0 then (if j.1 = 0 then 0 else rrScale 1 j.1) else 0) ∧
    ∃ (K : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (e : lp (fun _ : ℕ ↦ ℝ) 2 ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (T : ℕ → (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)),
      IsCompactOperator K ∧
      (e : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) = ContinuousLinearMap.id ℝ _ + K ∧
      Filter.Tendsto (fun n ↦ ‖T n - (e : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)‖)
        Filter.atTop (nhds 0) := by
  dsimp only
  have hmat : ∀ (n : ℕ) (i j : Fin n),
      (ultrasphericalBorderedMatrix n 1
        { toFun := fun p ↦ ![p.eval 1]
          map_add' := fun p q ↦ by ext i; fin_cases i; simp
          map_smul' := fun r p ↦ by ext i; fin_cases i; simp } 0 *
        olverTownsendRightPrecond 1 n) i j =
        (1 : Matrix (Fin n) (Fin n) ℝ) i j +
          if i.1 = 0 then (if j.1 = 0 then 0 else rrScale 1 j.1) else 0 := by
    intro n i j
    by_cases hi0 : i.1 = 0
    · simp only [Matrix.mul_apply, ultrasphericalBorderedMatrix, chebyshevBorderedMatrix_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Chebyshev.T_eval_one,
        olverTownsendRightPrecond, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply, hi0, rrScale]
      simp only [Nat.zero_lt_one, ↓reduceDIte, Matrix.cons_val_fin_one]
      by_cases hij : i = j
      · subst hij
        simp [hi0]
      · have hj0 : j.1 ≠ 0 := fun h ↦ hij (Fin.ext (hi0.trans h.symm))
        simp only [hij, ↓reduceIte, hj0, show ¬ j.1 < 1 by omega]
        ring
    · have hi1 : 1 ≤ i.1 := by omega
      rw [ultrasphericalBorderedMatrix_mul_olverTownsendRightPrecond_eq_one_add,
        Matrix.add_apply, ultrasphericalCompactPerturbation_interior_eq le_rfl n _ _ hi1]
      have hmul0 : ultrasphericalMulMatrix 0 0 n = 0 := by
        simp [ultrasphericalMulMatrix]
      simp [hi0, hmul0]
  let seqW : ℕ → ℝ := fun k ↦ if k = 0 then 0 else rrScale 1 k
  have hsum_rr : Summable fun k : ℕ ↦ seqW k ^ 2 := by
    have hbase : Summable fun k : ℕ ↦ ((k : ℝ) ^ (2 : ℝ))⁻¹ :=
      Real.summable_nat_rpow_inv.2 (by norm_num)
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hbase
    by_cases hk0 : k = 0
    · subst hk0
      simp [seqW]
    · simp [seqW, hk0, rrScale]
  let w : lp (fun _ : ℕ ↦ ℝ) 2 :=
    ⟨seqW, (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mpr
      (by simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hsum_rr)⟩
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let K : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    (innerSL ℝ w).smulRight e0
  have hKw0 : inner ℝ w e0 = 0 := by
    rw [lp.inner_eq_tsum]
    have hterm : (fun k : ℕ ↦ inner ℝ (w k) (e0 k)) = fun _ ↦ 0 := by
      ext k
      by_cases hk : k = 0
      · subst hk
        simp [w, seqW]
      · simp [e0, lp.single_apply, hk]
    rw [hterm, tsum_zero]
  let e : lp (fun _ : ℕ ↦ ℝ) 2 ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    { toLinearEquiv :=
        { toFun := fun u ↦ u + K u
          map_add' := fun u v ↦ by simp only [map_add]; abel
          map_smul' := fun r u ↦ by simp only [map_smul, RingHom.id_apply, smul_add]
          invFun := fun f ↦ f - K f
          left_inv := fun u ↦ by
            have hK2 : K (K u) = 0 := by
              change inner ℝ w (inner ℝ w u • e0) • e0 = 0
              rw [inner_smul_right, hKw0, mul_zero, zero_smul]
            ext k
            simp [map_add, hK2]
          right_inv := fun f ↦ by
            have hK2 : K (K f) = 0 := by
              change inner ℝ w (inner ℝ w f • e0) • e0 = 0
              rw [inner_smul_right, hKw0, mul_zero, zero_smul]
            ext k
            simp [map_sub, hK2] }
      continuous_toFun := (ContinuousLinearMap.id ℝ _ + K).continuous
      continuous_invFun := (ContinuousLinearMap.id ℝ _ - K).continuous }
  let wTrunc : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦
    ⟨fun k : ℕ ↦ if k < n then seqW k else 0,
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mpr
        (by
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum_rr
          simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
          split_ifs
          · exact le_rfl
          · simp [sq_nonneg])⟩
  let T : ℕ → (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := fun n ↦
    ContinuousLinearMap.id ℝ _ + (innerSL ℝ (wTrunc n)).smulRight e0
  have hK_compact : IsCompactOperator K := by
    have hlin : IsCompactOperator (innerSL ℝ w) :=
      isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ w)
    exact hlin.continuous_comp (continuous_id.smul continuous_const)
  have hT_tendsto :
      Filter.Tendsto (fun n ↦ ‖T n - (e : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)‖)
        Filter.atTop (nhds 0) := by
    have hw_tendsto : Filter.Tendsto (fun n ↦ ‖wTrunc n - w‖) Filter.atTop (nhds 0) := by
      have hsq_tendsto : Filter.Tendsto (fun n ↦ ‖wTrunc n - w‖ ^ 2) Filter.atTop (nhds 0) := by
        have htail : Filter.Tendsto
            (fun n ↦ ∑' k : ℕ, (if k < n then (0 : ℝ) else seqW k ^ 2))
            Filter.atTop (nhds 0) := by
          have hdiff_tendsto : Filter.Tendsto
              (fun n ↦ (∑' k : ℕ, seqW k ^ 2) - ∑ k ∈ Finset.range n, seqW k ^ 2)
              Filter.atTop (nhds 0) := by
            have h0 := (tendsto_const_nhds (x := ∑' k : ℕ, seqW k ^ 2)).sub
              hsum_rr.hasSum.tendsto_sum_nat
            rwa [sub_self] at h0
          refine hdiff_tendsto.congr fun n ↦ ?_
          rw [← hsum_rr.sum_add_tsum_nat_add n]
          have hnonneg : ∀ k : ℕ, 0 ≤ if k < n then (0 : ℝ) else seqW k ^ 2 := fun k ↦ by
            split_ifs <;> simp [sq_nonneg]
          have hle_rr : ∀ k : ℕ,
              (if k < n then (0 : ℝ) else seqW k ^ 2) ≤ seqW k ^ 2 := fun k ↦ by
            split_ifs <;> simp [sq_nonneg]
          have htail_eq : (∑' k : ℕ, seqW (k + n) ^ 2) =
              ∑' k : ℕ, if k < n then (0 : ℝ) else seqW k ^ 2 := by
            rw [← (Summable.of_nonneg_of_le hnonneg hle_rr hsum_rr).sum_add_tsum_nat_add n]
            have h0 : ∑ i ∈ Finset.range n, (if i < n then (0 : ℝ) else seqW i ^ 2) = 0 :=
              Finset.sum_eq_zero fun i hi ↦ ite_eq_left (Finset.mem_range.mp hi)
            rw [h0, zero_add]
            refine tsum_congr fun k ↦ ?_
            rw [ite_eq_right (by omega)]
          linarith
        refine htail.congr fun n ↦ ?_
        rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
        refine tsum_congr fun k ↦ ?_
        simp only [lp.coeFn_sub, Pi.sub_apply, wTrunc, w, RCLike.inner_apply, conj_trivial]
        split_ifs <;> ring
      rw [← Real.sqrt_zero]
      exact (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto |>.congr fun n ↦
        Real.sqrt_sq (norm_nonneg _)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hw_tendsto.mul_const ‖e0‖)
    have hdiff_op : T n - (e : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) =
        (innerSL ℝ (wTrunc n - w)).smulRight e0 := by
      ext u k
      change (u k + inner ℝ (wTrunc n) u * e0 k) - (u k + inner ℝ w u * e0 k) =
        inner ℝ (wTrunc n - w) u * e0 k
      rw [inner_sub_left]
      ring
    rw [hdiff_op]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      fun u ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul,
      Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (wTrunc n - w) u)
      (norm_nonneg e0)).trans_eq (by ring)
  exact ⟨hmat, K, e, T, hK_compact, rfl, hT_tendsto⟩

lemma jacobi_param_gt_neg_one {N : ℕ} (hN : 1 ≤ N) : -1 < (N : ℝ) - 1 / 2 := by
  have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  linarith

/-- Continuous `L²(ρ^(N))` element representing the ultraspherical polynomial `C_k^(N)`. -/
noncomputable def gegenbauerLp {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    Lp ℝ 2 (jacobiMeasure ((N : ℝ) - 1 / 2) ((N : ℝ) - 1 / 2)) :=
  (memLp_two_eval_jacobiMeasure (jacobi_param_gt_neg_one hN)
    (jacobi_param_gt_neg_one hN) (gegenbauerPoly ℝ (N : ℝ) k)).toLp _

/-- Continuous `L²(ρ⁰)` element representing the Chebyshev polynomial `T_k`. -/
noncomputable def chebyshevTLp (k : ℕ) : Lp ℝ 2 Chebyshev.measureT :=
  TauCeti.polynomialEvalChebyshevLp ℝ (Chebyshev.T ℝ k)

private lemma gegenbauerLp_eq_smul_basis {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    gegenbauerLp hN k =
      Real.sqrt (gegenbauerNormSq (N : ℝ) k) •
        gegenbauerHilbertBasis ℝ (Nat.cast_pos.mpr hN) k := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (memLp_two_eval_jacobiMeasure (jacobi_param_gt_neg_one hN)
    (jacobi_param_gt_neg_one hN) (gegenbauerPoly ℝ (N : ℝ) k)),
    coeFn_gegenbauerHilbertBasis ℝ hNp k,
    Lp.coeFn_smul (Real.sqrt (gegenbauerNormSq (N : ℝ) k))
      (gegenbauerHilbertBasis ℝ hNp k)] with x hx1 hx2 hx3
  have hsqrt_ne : Real.sqrt (gegenbauerNormSq (N : ℝ) k) ≠ 0 :=
    (Real.sqrt_pos.mpr (gegenbauerNormSq_pos hNp k)).ne'
  calc
    (gegenbauerLp hN k : ℝ → ℝ) x = (gegenbauerPoly ℝ (N : ℝ) k).eval x := hx1
    _ = Real.sqrt (gegenbauerNormSq (N : ℝ) k) *
          (orthonormalGegenbauerPoly (N : ℝ) k).eval x := by
        rw [orthonormalGegenbauerPoly_def, eval_mul, eval_C]
        field_simp [hsqrt_ne]
    _ = Real.sqrt (gegenbauerNormSq (N : ℝ) k) * (gegenbauerHilbertBasis ℝ hNp k x) := by
        rw [hx2, Algebra.algebraMap_self, RingHom.id_apply]
    _ = (⇑(Real.sqrt (gegenbauerNormSq (N : ℝ) k) • gegenbauerHilbertBasis ℝ hNp k) x) := by
        rw [hx3, Pi.smul_apply, smul_eq_mul]

private lemma chebyshevTLp_eq_smul_basis (k : ℕ) :
    chebyshevTLp k =
      Real.sqrt (TauCeti.chebyshevTNormSq k) • TauCeti.chebyshevTHilbertBasis ℝ k := by
  rw [chebyshevTLp, TauCeti.polynomialEvalChebyshevLp_T ℝ k, TauCeti.coe_chebyshevTHilbertBasis]

/-- **Continuous left basis-change preconditioner** (`eq:spectral-rl`, line 1267):
bounded linear operator `R_l : L²(ρ^(N)) →L[ℝ] L²(ρ⁰)` sending `C_k^(N) ↦ T_k`. -/
noncomputable def spectralRl (N : ℕ) (hN : 1 ≤ N) :
    Lp ℝ 2 (jacobiMeasure ((N : ℝ) - 1 / 2) ((N : ℝ) - 1 / 2)) →L[ℝ]
      Lp ℝ 2 Chebyshev.measureT :=
  let bN := gegenbauerHilbertBasis ℝ (Nat.cast_pos.mpr hN)
  let b0 := TauCeti.chebyshevTHilbertBasis ℝ
  b0.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lp.diagonalCLM (p := 2) ⟨rlScale N, rlScale_memLp_top hN⟩).comp
      bN.repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- **Left preconditioner basis-change property** (`eq:spectral-rl`):
`spectralRl N hN (gegenbauerLp hN k) = chebyshevTLp k`. -/
theorem spectralRl_gegenbauer {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    spectralRl N hN (gegenbauerLp hN k) = chebyshevTLp k := by
  let bN := gegenbauerHilbertBasis ℝ (Nat.cast_pos.mpr hN)
  let b0 := TauCeti.chebyshevTHilbertBasis ℝ
  have hcomp : ∀ x, spectralRl N hN x =
      b0.repr.symm (lp.diagonalCLM (p := 2) ⟨rlScale N, rlScale_memLp_top hN⟩ (bN.repr x)) :=
    fun _ ↦ rfl
  rw [gegenbauerLp_eq_smul_basis hN k, chebyshevTLp_eq_smul_basis k, hcomp]
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hg_ne : Real.sqrt (gegenbauerNormSq (N : ℝ) k) ≠ 0 :=
    (Real.sqrt_pos.mpr (gegenbauerNormSq_pos hNp k)).ne'
  rw [map_smul, bN.repr_self, map_smul, lp.diagonalCLM_single (p := 2)]
  have hsingle : (lp.single 2 k ((⟨rlScale N, rlScale_memLp_top hN⟩ :
      lp (fun _ : ℕ ↦ ℝ) ⊤) k * 1) : lp (fun _ : ℕ ↦ ℝ) 2) =
      rlScale N k • (lp.single 2 k (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) := by
    ext i
    simp [lp.single_apply, Pi.single_apply]
  rw [hsingle, map_smul, map_smul, b0.repr_symm_single, smul_smul, rlScale]
  congr 1
  field_simp [hg_ne]

/-- **Continuous Chebyshev–ultraspherical change-of-basis theorem**
(`eq:chebyshev-ultraspherical-change`, line 1291): for every polynomial `p : ℝ[X]`, its normalized
ultraspherical projection `(C_j^(N), p)_{L²(ρ^N)} / ‖C_j^(N)‖²` equals the normalized Chebyshev
projection `(T_j, R_l p)_{L²(ρ⁰)} / ‖T_j‖²`. -/
theorem chebyshev_ultraspherical_change {N : ℕ} (hN : 1 ≤ N) (p : ℝ[X]) (j : ℕ) :
    chebyshevProjCoeff
        (spectralRl N hN
          ((memLp_two_eval_jacobiMeasure (jacobi_param_gt_neg_one hN)
            (jacobi_param_gt_neg_one hN) p).toLp _)) j =
      gegenbauerProjCoeff (N : ℝ) p j := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let μ := jacobiMeasure ((N : ℝ) - 1 / 2) ((N : ℝ) - 1 / 2)
  let d := p.natDegree
  let c : ℕ → ℝ := gegenbauerProjCoeff (N : ℝ) p
  have hp_sum := poly_eq_sum_gegenbauer hNp d p le_rfl
  let pLp : Lp ℝ 2 μ :=
    (memLp_two_eval_jacobiMeasure (jacobi_param_gt_neg_one hN)
      (jacobi_param_gt_neg_one hN) p).toLp _
  have hae_sum_g : ∀ s : Finset (Fin (d + 1)),
      (⇑(∑ m ∈ s, c m.1 • gegenbauerLp hN m.1) : ℝ → ℝ) =ᵐ[μ]
        fun x ↦ ∑ m ∈ s, c m.1 * (gegenbauerPoly ℝ (N : ℝ) m.1).eval x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      simpa using hx
    | @insert m s hms ih =>
      rw [Finset.sum_insert hms]
      have hadd := Lp.coeFn_add (c m.1 • gegenbauerLp hN m.1)
        (∑ k ∈ s, c k.1 • gegenbauerLp hN k.1)
      have hsmul := Lp.coeFn_smul (c m.1) (gegenbauerLp hN m.1)
      have hmem := (memLp_two_eval_jacobiMeasure (jacobi_param_gt_neg_one hN)
        (jacobi_param_gt_neg_one hN) (gegenbauerPoly ℝ (N : ℝ) m.1)).coeFn_toLp
      filter_upwards [hadd, hsmul, hmem, ih] with x hx_add hx_smul hx_m hx_ih
      change (⇑(c m.1 • gegenbauerLp hN m.1 + ∑ k ∈ s, c k.1 • gegenbauerLp hN k.1) : ℝ → ℝ) x = _
      rw [hx_add, Pi.add_apply, hx_smul, Pi.smul_apply, smul_eq_mul, gegenbauerLp, hx_m, hx_ih,
        Finset.sum_insert hms]
  have hp_eq : pLp = ∑ m : Fin (d + 1), c m.1 • gegenbauerLp hN m.1 := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_two_eval_jacobiMeasure (jacobi_param_gt_neg_one hN)
      (jacobi_param_gt_neg_one hN) p), hae_sum_g Finset.univ] with x hx1 hx2
    rw [hx1, hx2]
    conv_lhs => rw [hp_sum]
    simp [eval_finsetSum, eval_mul, eval_C, c]
  have hrl_eq : spectralRl N hN pLp = ∑ m : Fin (d + 1), c m.1 • chebyshevTLp m.1 := by
    rw [hp_eq, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, spectralRl_gegenbauer hN m.1]
  have hae_sum_t : ∀ s : Finset (Fin (d + 1)),
      (⇑(∑ m ∈ s, c m.1 • chebyshevTLp m.1) : ℝ → ℝ) =ᵐ[Chebyshev.measureT]
        fun x ↦ ∑ m ∈ s, c m.1 * (Chebyshev.T ℝ m.1).eval x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 Chebyshev.measureT] with x hx
      simpa using hx
    | @insert m s hms ih =>
      rw [Finset.sum_insert hms]
      have hadd := Lp.coeFn_add (c m.1 • chebyshevTLp m.1) (∑ k ∈ s, c k.1 • chebyshevTLp k.1)
      have hsmul := Lp.coeFn_smul (c m.1) (chebyshevTLp m.1)
      have hmem := TauCeti.coeFn_polynomialEvalChebyshevLp ℝ (Chebyshev.T ℝ m.1)
      filter_upwards [hadd, hsmul, hmem, ih] with x hx_add hx_smul hx_m hx_ih
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at hx_m
      change (⇑(c m.1 • chebyshevTLp m.1 + ∑ k ∈ s, c k.1 • chebyshevTLp k.1) : ℝ → ℝ) x = _
      rw [hx_add, Pi.add_apply, hx_smul, Pi.smul_apply, smul_eq_mul, chebyshevTLp, hx_m, hx_ih,
        Finset.sum_insert hms]
  have hcoeff_rl : chebyshevProjCoeff (spectralRl N hN pLp) j =
      if j < d + 1 then c j else 0 := by
    rw [chebyshevProjCoeff_def]
    have hint : ∫ x, (Chebyshev.T ℝ j).eval x * (spectralRl N hN pLp) x ∂Chebyshev.measureT =
        ∫ x, (Chebyshev.T ℝ j).eval x *
          (∑ m ∈ Finset.range (d + 1), c m * (Chebyshev.T ℝ m).eval x) ∂Chebyshev.measureT := by
      refine integral_congr_ae ?_
      filter_upwards [hae_sum_t Finset.univ] with x hx
      have hx' : (spectralRl N hN pLp : ℝ → ℝ) x =
          ∑ m ∈ Finset.range (d + 1), c m * (Chebyshev.T ℝ m).eval x := by
        rw [hrl_eq, hx, Fin.sum_univ_eq_sum_range (fun m ↦ c m * (Chebyshev.T ℝ m).eval x)]
      rw [hx']
    rw [hint, ← chebyshevProjCoeff_def, chebyshevProjCoeff_sum_T]
    simp [Finset.mem_range]
  rw [hcoeff_rl]
  by_cases hj : j < d + 1
  · simp [hj, c]
  · simp only [hj, ↓reduceIte]
    symm
    rw [gegenbauerProjCoeff]
    have hfun : (fun x ↦ (gegenbauerPoly ℝ (N : ℝ) j).eval x * p.eval x) =
        fun x ↦ ∑ m : Fin (d + 1),
          (C (c m.1) * gegenbauerPoly ℝ (N : ℝ) j * gegenbauerPoly ℝ (N : ℝ) m.1).eval x := by
      ext x
      conv_lhs => rw [hp_sum]
      simp only [eval_finsetSum, eval_mul, eval_C, Finset.mul_sum, c]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hfun, MeasureTheory.integral_finsetSum Finset.univ
      (fun m _ ↦ integrable_eval_jacobiMeasure (by linarith) (by linarith) _)]
    have h0 : ∑ m : Fin (d + 1), ∫ x,
        (C (c m.1) * gegenbauerPoly ℝ (N : ℝ) j * gegenbauerPoly ℝ (N : ℝ) m.1).eval x ∂μ = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hconst : (fun x ↦ (C (c m.1) * gegenbauerPoly ℝ (N : ℝ) j *
            gegenbauerPoly ℝ (N : ℝ) m.1).eval x) =
          fun x ↦ c m.1 * ((gegenbauerPoly ℝ (N : ℝ) j).eval x *
            (gegenbauerPoly ℝ (N : ℝ) m.1).eval x) := by
        ext x; simp only [eval_mul, eval_C]; ring
      rw [hconst, integral_const_mul, integral_jacobiMeasure_gegenbauer_mul,
        integral_gegenbauerPoly_mul_eq_zero hNp (by omega), mul_zero]
    rw [h0, zero_div]

/-- Canonical linear isometric equivalence `L²(ρ⁰) ≃ₗᵢ[ℝ] ℓ²` (`main_plain.tex` lines
1319–1320) induced by the orthonormal Chebyshev basis `(TauCeti.chebyshevTHilbertBasis ℝ)`. -/
noncomputable def chebyshevL2ToLpEquiv :
    Lp ℝ 2 Chebyshev.measureT ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  (TauCeti.chebyshevTHilbertBasis ℝ).repr

/-- **Continuity of `I + K` on `L²(ρ⁰)` via `L²(ρ⁰) ≃ₗᵢ[ℝ] ℓ²` (`main_plain.tex` lines
1316–1321)**: if `K_op : L²(ρ⁰) →L[ℝ] L²(ρ⁰)` is a compact operator (or conjugated from a compact
operator on `ℓ²` via `chebyshevL2ToLpEquiv`), then `I + K_op : L²(ρ⁰) →L[ℝ] L²(ρ⁰)` is a
bounded (continuous) linear operator on `L²(ρ⁰)`. -/
theorem id_add_compact_continuous_on_chebyshevL2
    (K_op : Lp ℝ 2 Chebyshev.measureT →L[ℝ] Lp ℝ 2 Chebyshev.measureT)
    (hK : IsCompactOperator K_op) :
    Continuous
      (ContinuousLinearMap.id ℝ (Lp ℝ 2 Chebyshev.measureT) + K_op) ∧
    IsCompactOperator
      (⇑(chebyshevL2ToLpEquiv.toLinearIsometry.toContinuousLinearMap.comp
        (K_op.comp chebyshevL2ToLpEquiv.symm.toLinearIsometry.toContinuousLinearMap))) :=
  ⟨(ContinuousLinearMap.id ℝ (Lp ℝ 2 Chebyshev.measureT) + K_op).continuous,
    (hK.clm_comp chebyshevL2ToLpEquiv.toLinearIsometry.toContinuousLinearMap).comp_clm
      chebyshevL2ToLpEquiv.symm.toLinearIsometry.toContinuousLinearMap⟩

/-- **Continuous right diagonal preconditioner** (`eq:spectral-rr`, line 1308):
bounded linear operator `R_r : L²(ρ⁰) →L[ℝ] L²(ρ⁰)` acting on `T_k`. -/
noncomputable def spectralRr (N : ℕ) :
    Lp ℝ 2 Chebyshev.measureT →L[ℝ] Lp ℝ 2 Chebyshev.measureT :=
  (TauCeti.chebyshevTHilbertBasis ℝ).spectralMultiplier (rrScale N) (rrScale_bounded N)

/-- Explicit action of `spectralRr` on each Chebyshev basis element `T_k` (`eq:spectral-rr`). -/
theorem spectralRr_chebyshevT (N k : ℕ) :
    spectralRr N (chebyshevTLp k) = rrScale N k • chebyshevTLp k := by
  rw [spectralRr, chebyshevTLp_eq_smul_basis k, map_smul,
    (TauCeti.chebyshevTHilbertBasis ℝ).spectralMultiplier_apply_basis, smul_comm]

/-- Canonical embedding of real polynomials `p : ℝ[X]` into `L²(ρ⁰)`. -/
noncomputable def chebyshevPolyToLp (p : ℝ[X]) : Lp ℝ 2 Chebyshev.measureT :=
  TauCeti.polynomialEvalChebyshevLp ℝ p

/-- Canonical embedding of real polynomials `p : ℝ[X]` into `L²(ρ^(N))` for `1 ≤ N`. -/
noncomputable def jacobiPolyToLp {N : ℕ} (hN : 1 ≤ N) (p : ℝ[X]) :
    Lp ℝ 2 (jacobiMeasure ((N : ℝ) - 1 / 2) ((N : ℝ) - 1 / 2)) :=
  (memLp_two_eval_jacobiMeasure (jacobi_param_gt_neg_one hN)
    (jacobi_param_gt_neg_one hN) p).toLp _

theorem chebyshevPolyToLp_injective : Function.Injective chebyshevPolyToLp := by
  intro p q hpq
  have hae := TauCeti.coeFn_polynomialEvalChebyshevLp ℝ p
  have hae' := TauCeti.coeFn_polynomialEvalChebyshevLp ℝ q
  rw [chebyshevPolyToLp] at hpq
  rw [hpq] at hae
  have hcoeff : ∀ j : ℕ, chebyshevProjCoeff (fun x ↦ p.eval x) j =
      chebyshevProjCoeff (fun x ↦ q.eval x) j := fun j ↦ by
    rw [chebyshevProjCoeff_def, chebyshevProjCoeff_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hae, hae'] with x hx1 hx2
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hx1 hx2
    exact congrArg (fun y ↦ (Chebyshev.T ℝ j).eval x * y) (hx1.symm.trans hx2)
  let d := max p.natDegree q.natDegree
  have hp_mem : p ∈ Polynomial.degreeLE ℝ d :=
    Polynomial.mem_degreeLE.mpr
      (Polynomial.degree_le_natDegree.trans (by exact_mod_cast le_max_left _ _))
  have hq_mem : q ∈ Polynomial.degreeLE ℝ d :=
    Polynomial.mem_degreeLE.mpr
      (Polynomial.degree_le_natDegree.trans (by exact_mod_cast le_max_right _ _))
  rw [Chebyshev.eq_sum_chebyshevReprCoeff_mul_T hp_mem,
    Chebyshev.eq_sum_chebyshevReprCoeff_mul_T hq_mem]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  have hrep : ∀ r : ℝ[X], (hr : r ∈ Polynomial.degreeLE ℝ d) →
      Chebyshev.chebyshevReprCoeff d r hr j = chebyshevProjCoeff (fun x ↦ r.eval x) j.1 := by
    intro r hr
    have hsum := Chebyshev.eq_sum_chebyshevReprCoeff_mul_T hr
    have hev : (fun x ↦ r.eval x) =
        fun x ↦ ∑ m ∈ Finset.range (d + 1),
          (if hm : m < d + 1 then Chebyshev.chebyshevReprCoeff d r hr ⟨m, hm⟩ else 0) *
            (Chebyshev.T ℝ m).eval x := by
      ext x
      conv_lhs => rw [hsum]
      simp only [eval_finsetSum, eval_mul, eval_C]
      rw [← Fin.sum_univ_eq_sum_range (fun m ↦
        (if hm : m < d + 1 then Chebyshev.chebyshevReprCoeff d r hr ⟨m, hm⟩ else 0) *
          (Chebyshev.T ℝ m).eval x)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [dite_eq_left m.2]
    rw [hev, chebyshevProjCoeff_sum_T]
    simp [j.2]
  rw [hrep p hp_mem, hrep q hq_mem, hcoeff j.1]

/-- `N`-th derivative operator `d^N/dx^N` acting on polynomial representatives in `L²(ρ⁰)` and
landing in `L²(ρ^(N))`. -/
noncomputable def chebyshevDerivNLp {N : ℕ} (hN : 1 ≤ N) (u : Lp ℝ 2 Chebyshev.measureT) :
    Lp ℝ 2 (jacobiMeasure ((N : ℝ) - 1 / 2) ((N : ℝ) - 1 / 2)) := by
  classical
  exact if h : ∃ p : ℝ[X], chebyshevPolyToLp p = u then
    jacobiPolyToLp hN (Polynomial.derivative^[N] (Classical.choose h))
  else 0

theorem chebyshevDerivNLp_chebyshevPolyToLp {N : ℕ} (hN : 1 ≤ N) (p : ℝ[X]) :
    chebyshevDerivNLp hN (chebyshevPolyToLp p) =
      jacobiPolyToLp hN (Polynomial.derivative^[N] p) := by
  classical
  have hex : ∃ q : ℝ[X], chebyshevPolyToLp q = chebyshevPolyToLp p := ⟨p, rfl⟩
  simp only [chebyshevDerivNLp, dite_eq_left hex]
  rw [chebyshevPolyToLp_injective (Classical.choose_spec hex)]

theorem spectralRr_chebyshevTLp_eq (N k : ℕ) :
    spectralRr N (chebyshevTLp k) = chebyshevPolyToLp (C (rrScale N k) * Chebyshev.T ℝ k) := by
  rw [spectralRr_chebyshevT N k]
  apply Lp.ext
  have h1 := Lp.coeFn_smul (rrScale N k) (chebyshevTLp k)
  have h2 := TauCeti.coeFn_polynomialEvalChebyshevLp ℝ (Chebyshev.T ℝ k)
  have h3 := TauCeti.coeFn_polynomialEvalChebyshevLp ℝ (C (rrScale N k) * Chebyshev.T ℝ k)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1, Pi.smul_apply, smul_eq_mul, chebyshevTLp, hx2, chebyshevPolyToLp, hx3]
  simp [eval_mul, eval_C]

/-- **Exact action of `R_l ∘ d^N/dx^N ∘ R_r` on `T_k` (`main_plain.tex` line 1327)**: routed
directly through `spectralRr`, `chebyshevDerivNLp`, and `spectralRl`, the composition is the
**left shift by `N`**, mapping `T_k ↦ 0` for `k < N` and `T_k ↦ T_{k - N}` for `N ≤ k`. -/
theorem rl_derivN_rr_chebyshevT {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    spectralRl N hN (chebyshevDerivNLp hN (spectralRr N (chebyshevTLp k))) =
      if k < N then 0 else chebyshevTLp (k - N) := by
  rw [spectralRr_chebyshevTLp_eq N k, chebyshevDerivNLp_chebyshevPolyToLp hN]
  split_ifs with hk
  · have hzero : Polynomial.derivative^[N] (C (rrScale N k) * Chebyshev.T ℝ k) = 0 := by
      rw [iterate_derivative_C_mul, iterate_derivative_T_of_lt hk, mul_zero]
    have hp0 : jacobiPolyToLp hN (Polynomial.derivative^[N] (C (rrScale N k) * Chebyshev.T ℝ k)) =
        0 := by
      rw [hzero]
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (memLp_two_eval_jacobiMeasure (jacobi_param_gt_neg_one hN)
        (jacobi_param_gt_neg_one hN) 0),
        Lp.coeFn_zero ℝ 2 (jacobiMeasure ((N : ℝ) - 1 / 2) ((N : ℝ) - 1 / 2))] with x hx1 hx2
      rw [jacobiPolyToLp] at *
      rw [hx1, hx2, eval_zero, Pi.zero_apply]
    rw [hp0, map_zero]
  · have hkN : N ≤ k := Nat.le_of_not_lt hk
    have hpoly : Polynomial.derivative^[N] (C (rrScale N k) * Chebyshev.T ℝ k) =
        gegenbauerPoly ℝ (N : ℝ) (k - N) := by
      rw [iterate_derivative_C_mul, iterate_derivative_T_eq_gegenbauer hN hkN, ← mul_assoc, ← C_mul]
      have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac : ((2 : ℝ) ^ (N - 1) * ((N - 1).factorial : ℝ)) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      have hrr : rrScale N k = ((2 : ℝ) ^ (N - 1) * ((N - 1).factorial : ℝ))⁻¹ * (k : ℝ)⁻¹ := by
        simp [rrScale, hk]
      rw [hrr]
      have h1 : ((2 : ℝ) ^ (N - 1) * ((N - 1).factorial : ℝ))⁻¹ * (k : ℝ)⁻¹ *
          ((2 : ℝ) ^ (N - 1) * ((N - 1).factorial : ℝ) * (k : ℝ)) = 1 := by
        field_simp [hfac, hkpos]
      rw [h1, C_1, one_mul]
    have hp_eq :
        jacobiPolyToLp hN (Polynomial.derivative^[N] (C (rrScale N k) * Chebyshev.T ℝ k)) =
          gegenbauerLp hN (k - N) := by
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (memLp_two_eval_jacobiMeasure (jacobi_param_gt_neg_one hN)
          (jacobi_param_gt_neg_one hN)
          (Polynomial.derivative^[N] (C (rrScale N k) * Chebyshev.T ℝ k))),
        MemLp.coeFn_toLp (memLp_two_eval_jacobiMeasure (jacobi_param_gt_neg_one hN)
          (jacobi_param_gt_neg_one hN) (gegenbauerPoly ℝ (N : ℝ) (k - N)))] with x hx1 hx2
      rw [jacobiPolyToLp, gegenbauerLp, hx1, hx2, hpoly]
    rw [hp_eq, spectralRl_gegenbauer hN (k - N)]

/-- **Section 4 Erratum (`main_plain.tex` line 1327)**: routed directly through `spectralRr`, for
EVERY `N ≥ 1` and EVERY `k : ℕ`, `R_l (d^N/dx^N (R_r T_k)) ≠ T_k` in `L²(ρ⁰)` (`T_k ↦ 0` for
`k < N` and `T_k ↦ T_{k - N}` for `k ≥ N`), refuting `R_l (d^N/dx^N) R_r = I`. -/
theorem erratum_rl_derivN_rr_ne_id {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    spectralRl N hN (chebyshevDerivNLp hN (spectralRr N (chebyshevTLp k))) ≠
      chebyshevTLp k := by
  rw [rl_derivN_rr_chebyshevT hN k]
  have hne0 : ∀ m : ℕ, chebyshevTLp m ≠ 0 := fun m h0 ↦ by
    rw [chebyshevTLp_eq_smul_basis m, smul_eq_zero] at h0
    rcases h0 with hs | hb
    · exact (Real.sqrt_pos.mpr (TauCeti.chebyshevTNormSq_pos m)).ne' hs
    · have h1 := congrArg (‖·‖) hb
      rw [(TauCeti.chebyshevTHilbertBasis ℝ).orthonormal.norm_eq_one, norm_zero] at h1
      exact one_ne_zero h1
  split_ifs with hk
  · exact (hne0 k).symm
  · intro heq
    have hinner := congrArg (inner ℝ (chebyshevTLp (k - N))) heq
    have horth := orthonormal_iff_ite.mp (TauCeti.chebyshevTHilbertBasis ℝ).orthonormal
    rw [chebyshevTLp_eq_smul_basis (k - N), chebyshevTLp_eq_smul_basis k,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      horth, horth] at hinner
    simp only [starRingEnd_apply, star_trivial, ↓reduceIte, mul_one,
      show k - N ≠ k by omega, mul_zero] at hinner
    have hpos : 0 < Real.sqrt (TauCeti.chebyshevTNormSq (k - N)) ^ 2 :=
      pow_pos (Real.sqrt_pos.mpr (TauCeti.chebyshevTNormSq_pos (k - N))) 2
    linarith [show Real.sqrt (TauCeti.chebyshevTNormSq (k - N)) *
        Real.sqrt (TauCeti.chebyshevTNormSq (k - N)) =
      Real.sqrt (TauCeti.chebyshevTNormSq (k - N)) ^ 2 by ring]

end ContinuousHilbertFOP

end Papers.arxiv_2105_07963
