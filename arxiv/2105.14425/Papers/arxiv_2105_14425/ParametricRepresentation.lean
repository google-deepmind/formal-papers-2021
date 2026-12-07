module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erich Cavalcanti, "Feynman Amplitudes in Periodically Compactified Spaces -- Spin 0",
arXiv:2105.14425 (v2), https://arxiv.org/abs/2105.14425, DOI: 10.1103/PhysRevD.104.085019.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2105_14425.AmplitudeDefs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2105_14425.GaussianIntegrals
import Papers.arxiv_2105_14425.JacobiTheta
import Papers.arxiv_2105_14425.ProperTimeIntegrals

/-!
# Schwinger Parametric Representation and Loop Mode Elimination

Derivation of the compactified Schwinger parametric representation for scalar Feynman amplitudes on
`ℝ^{D - d} × ∏_{α=1}^d S^1_{L_α}` (`arXiv:2105.14425v2`, Section 2), proved under standard Lean
axioms:

1. **Schwinger proper-time propagator identity**: `integrableOn_schwinger_propagator`,
   `schwinger_propagator_integral`, `schwinger_propagator_integral_of_mass_pos`.
2. **Internal non-compact momentum Gaussian integration**: `integral_internal_momentum_gaussian`.
3. **Reference-vertex shift and global momentum-conservation factorization**:
   `sum_inner_eq_shiftedVertex_add_last`, `sum_matsubara_mul_eq_shiftedVertex_add_last`,
   `vertex_shift_factorization`.
4. **Shifted vertex Gaussian integration and Symanzik prefactor assembly**:
   `integral_shiftedVertex_gaussian`, `noncompact_prefactor_mul_det`.
5. **Compact-circle Matsubara orthogonality and pretreatment equivalence**:
   `integral_Ioc_cexp_matsubaraFreq`, `pretreatmentIntegrand`, `pretreatmentAmplitude`,
   `pretreatmentIntegrand_eq_withDeltasIntegrand`, `pretreatmentAmplitude_eq_withDeltasAmplitude`.
6. **Edge relabeling invariance and trailing spanning-tree existence**: `relabelEdges`,
   `symanzikU_relabelEdges`, `symanzikV_relabelEdges`, `exists_relabelEdges_isTrailingSpanningTree`,
   `withDeltasIntegrand_relabelEdges`, `withDeltasAmplitude_relabelEdges`.
7. **Kronecker-delta loop elimination and Todorov simplification**:
   `summable_compactifiedLoopSum`, `withDeltasIntegrand_eq_compactifiedIntegrand`,
   `withDeltasAmplitude_eq_compactifiedAmplitude`, `compactifiedIntegrand_eq_simplified`,
   `compactifiedAmplitude_eq_simplified`, `withDeltasAmplitude_eq_simplified`,
   `exists_relabelEdges_withDeltasAmplitude_eq_simplified`.

## Source correspondence

`CompactifiedParametricRepresentation.tex` (`arXiv:2105.14425v2`),
Section 2 (``, lines 57–411):
- Schwinger propagator representation (Eq. 87): `schwinger_propagator_integral`.
- Internal momentum Gaussian integral (Eqs. 127–133): `integral_internal_momentum_gaussian`.
- Reference-vertex coordinate shift and global conservation factorization (Eqs. 150–196):
  `sum_inner_eq_shiftedVertex_add_last`, `sum_matsubara_mul_eq_shiftedVertex_add_last`,
  `vertex_shift_factorization`.
- Shifted vertex Gaussian integral and Symanzik polynomial assembly to
  `` (Eqs. 233–258): `integral_shiftedVertex_gaussian`,
  `noncompact_prefactor_mul_det`, `pretreatmentIntegrand`, `pretreatmentAmplitude`.
- Compact-circle character orthogonality to `` (Eqs. 261–305):
  `integral_Ioc_cexp_matsubaraFreq`, `pretreatmentIntegrand_eq_withDeltasIntegrand`,
  `pretreatmentAmplitude_eq_withDeltasAmplitude`.
- Edge relabeling to a trailing spanning tree (lines 344–345): `relabelEdges`,
  `symanzikU_relabelEdges`, `symanzikV_relabelEdges`, `exists_relabelEdges_isTrailingSpanningTree`.
- Kronecker-delta elimination and Todorov simplification to `` and
  `` (Eqs. 308–408): `summable_compactifiedLoopSum`,
  `withDeltasIntegrand_eq_compactifiedIntegrand`, `withDeltasAmplitude_eq_compactifiedAmplitude`,
  `compactifiedIntegrand_eq_simplified`, `compactifiedAmplitude_eq_simplified`,
  `withDeltasAmplitude_eq_simplified`.

## Formalization Notes

None in Section 2.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators Graph RealInnerProductSpace Topology

namespace Papers.arxiv_2105_14425

/-! ### 1. Schwinger Propagator Identity -/

/-- Integrability of the Schwinger proper-time exponential representation on `(0, ∞)` when the
Euclidean propagator denominator is strictly positive. -/
theorem integrableOn_schwinger_propagator {Dnc d : ℕ} (k : EuclideanSpace ℝ (Fin Dnc))
    (nk : Fin d → ℤ) (Llen : Fin d → ℝ) (m : ℝ)
    (ha : 0 < ‖k‖ ^ 2 + (∑ α : Fin d, (matsubaraFreq (Llen α) (nk α)) ^ 2) + m ^ 2) :
    IntegrableOn
      (fun u : ℝ ↦
        Real.exp (- u * (‖k‖ ^ 2 + (∑ α : Fin d, (matsubaraFreq (Llen α) (nk α)) ^ 2) + m ^ 2)))
      (Ioi 0) := by
  have h := integrableOn_Ioi_rpow_sub_one_mul_exp_neg zero_lt_one ha
  refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [sub_self, Real.rpow_zero, one_mul]
  congr 1
  ring

/-- Schwinger proper-time integral identity for a Euclidean scalar propagator with compactified
Matsubara frequencies. -/
theorem schwinger_propagator_integral {Dnc d : ℕ} (k : EuclideanSpace ℝ (Fin Dnc))
    (nk : Fin d → ℤ) (Llen : Fin d → ℝ) (m : ℝ)
    (ha : 0 < ‖k‖ ^ 2 + (∑ α : Fin d, (matsubaraFreq (Llen α) (nk α)) ^ 2) + m ^ 2) :
    ∫ u in Ioi (0 : ℝ),
      Real.exp (- u * (‖k‖ ^ 2 + (∑ α : Fin d, (matsubaraFreq (Llen α) (nk α)) ^ 2) + m ^ 2)) =
      1 / (‖k‖ ^ 2 + (∑ α : Fin d, (matsubaraFreq (Llen α) (nk α)) ^ 2) + m ^ 2) := by
  let a : ℝ := ‖k‖ ^ 2 + (∑ α : Fin d, (matsubaraFreq (Llen α) (nk α)) ^ 2) + m ^ 2
  have hcongr :
      (∫ u in Ioi (0 : ℝ), Real.exp (- u * a)) =
        ∫ u in Ioi (0 : ℝ), u ^ ((1 : ℝ) - 1) * Real.exp (-a * u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [sub_self, Real.rpow_zero, one_mul]
    congr 1
    ring
  rw [hcongr, integral_Ioi_rpow_sub_one_mul_exp_neg zero_lt_one ha, Real.Gamma_one, one_mul,
    Real.rpow_neg_one, one_div]

/-- Specialization of `schwinger_propagator_integral` when the mass `m` is strictly positive. -/
theorem schwinger_propagator_integral_of_mass_pos {Dnc d : ℕ} (k : EuclideanSpace ℝ (Fin Dnc))
    (nk : Fin d → ℤ) (Llen : Fin d → ℝ) {m : ℝ} (hm : 0 < m) :
    ∫ u in Ioi (0 : ℝ),
      Real.exp (- u * (‖k‖ ^ 2 + (∑ α : Fin d, (matsubaraFreq (Llen α) (nk α)) ^ 2) + m ^ 2)) =
      1 / (‖k‖ ^ 2 + (∑ α : Fin d, (matsubaraFreq (Llen α) (nk α)) ^ 2) + m ^ 2) :=
  schwinger_propagator_integral k nk Llen m (by positivity)

/-! ### 2. Internal Non-Compact Momentum Gaussian Integral -/

private lemma prod_rpow_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, (f i) ^ r) = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ← Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Gaussian Fourier integral over an internal non-compact Euclidean momentum `k_i ∈ ℝ^{D - d}`
for `0 < u_i`. -/
theorem integral_internal_momentum_gaussian {Dnc n I : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (i : Fin I) {u_i : ℝ} (hu_i : 0 < u_i)
    (y : Fin (n + 1) → EuclideanSpace ℝ (Fin Dnc)) :
    ((1 / (2 * Real.pi) ^ Dnc : ℝ) : ℂ) *
      ∫ k : EuclideanSpace ℝ (Fin Dnc),
        Complex.exp (-(u_i : ℂ) * (‖k‖ ^ 2 : ℝ) +
          Complex.I * (inner ℝ (∑ v : Fin (n + 1), (incidenceMatrix G v i : ℝ) • y v) k : ℝ)) =
      ((Real.exp (- ‖∑ v : Fin (n + 1), (incidenceMatrix G v i : ℝ) • y v‖ ^ 2 / (4 * u_i)) /
        (4 * Real.pi * u_i) ^ ((Dnc : ℝ) / 2) : ℝ) : ℂ) := by
  let ξ : EuclideanSpace ℝ (Fin Dnc) := ∑ v : Fin (n + 1), (incidenceMatrix G v i : ℝ) • y v
  let e : (Fin Dnc → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin Dnc) := MeasurableEquiv.toLp 2 (Fin Dnc → ℝ)
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin Dnc)
  rw [← he.integral_comp']
  have hint :
      (fun x : Fin Dnc → ℝ ↦
        Complex.exp (-(u_i : ℂ) * (‖e x‖ ^ 2 : ℝ) + Complex.I * (inner ℝ ξ (e x) : ℝ))) =
      fun x : Fin Dnc → ℝ ↦
        ∏ μ : Fin Dnc,
          Complex.exp (-(u_i : ℂ) * (x μ : ℂ) ^ 2 + Complex.I * (ξ.ofLp μ : ℂ) * (x μ : ℂ)) := by
    ext x
    rw [← Complex.exp_sum]
    congr 1
    have hnorm : ((‖e x‖ ^ 2 : ℝ) : ℂ) = ∑ μ : Fin Dnc, (x μ : ℂ) ^ 2 := by
      have hR : ‖e x‖ ^ 2 = ∑ μ : Fin Dnc, (x μ) ^ 2 := by
        simp [e, PiLp.norm_sq_eq_of_L2]
      exact_mod_cast hR
    have hinner : ((inner ℝ ξ (e x) : ℝ) : ℂ) = ∑ μ : Fin Dnc, (ξ.ofLp μ : ℂ) * (x μ : ℂ) := by
      have hR : inner ℝ ξ (e x) = ∑ μ : Fin Dnc, ξ.ofLp μ * x μ := by
        simp [e, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
      exact_mod_cast hR
    rw [hnorm, hinner, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ by ring
  rw [hint, integral_fintype_prod_volume_eq_prod
    (f := fun μ (t : ℝ) ↦
      Complex.exp (-(u_i : ℂ) * (t : ℂ) ^ 2 + Complex.I * (ξ.ofLp μ : ℂ) * (t : ℂ)))]
  have heval : ∀ μ : Fin Dnc,
      (∫ t : ℝ, Complex.exp (-(u_i : ℂ) * (t : ℂ) ^ 2 + Complex.I * (ξ.ofLp μ : ℂ) * (t : ℂ))) =
        (((Real.pi / u_i) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          ((Real.exp (-(ξ.ofLp μ) ^ 2 / (4 * u_i)) : ℝ) : ℂ) := by
    intro μ
    rw [integral_cexp_neg_mul_sq_add_I_mul hu_i (ξ.ofLp μ)]
    congr 1
    · rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hu_i.le)]
    · rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
  simp_rw [heval]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.ofReal_pow, ← Complex.ofReal_prod, ← Real.exp_sum]
  have hsum_sq : (∑ μ : Fin Dnc, -(ξ.ofLp μ) ^ 2 / (4 * u_i)) = - ‖ξ‖ ^ 2 / (4 * u_i) := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib, PiLp.norm_sq_eq_of_L2]
    simp
  rw [hsum_sq, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hpre :
      (1 / (2 * Real.pi) ^ Dnc) * ((Real.pi / u_i) ^ (1 / 2 : ℝ)) ^ Dnc =
        1 / (4 * Real.pi * u_i) ^ ((Dnc : ℝ) / 2) := by
    have h1 : ((Real.pi / u_i) ^ (1 / 2 : ℝ)) ^ Dnc = (Real.pi / u_i) ^ ((Dnc : ℝ) / 2) := by
      rw [← Real.rpow_natCast ((Real.pi / u_i) ^ (1 / 2 : ℝ)) Dnc,
        ← Real.rpow_mul (div_nonneg Real.pi_pos.le hu_i.le)]
      congr 1
      ring
    have h2 : (2 * Real.pi) ^ Dnc = ((2 * Real.pi) ^ 2) ^ ((Dnc : ℝ) / 2) := by
      rw [← Real.rpow_natCast (2 * Real.pi) Dnc,
        ← Real.rpow_natCast_mul (by positivity) 2 ((Dnc : ℝ) / 2)]
      congr 1
      push_cast
      ring
    rw [h1, h2, one_div, ← Real.inv_rpow (by positivity),
      ← Real.mul_rpow (by positivity) (div_nonneg Real.pi_pos.le hu_i.le),
      one_div, ← Real.inv_rpow (by positivity)]
    congr 1
    field_simp [Real.pi_ne_zero, hu_i.ne']
    norm_num
  calc (1 / (2 * Real.pi) ^ Dnc) * (((Real.pi / u_i) ^ (1 / 2 : ℝ)) ^ Dnc *
          Real.exp (- ‖ξ‖ ^ 2 / (4 * u_i)))
      = ((1 / (2 * Real.pi) ^ Dnc) * ((Real.pi / u_i) ^ (1 / 2 : ℝ)) ^ Dnc) *
          Real.exp (- ‖ξ‖ ^ 2 / (4 * u_i)) := by ring
    _ = (1 / (4 * Real.pi * u_i) ^ ((Dnc : ℝ) / 2)) *
          Real.exp (- ‖ξ‖ ^ 2 / (4 * u_i)) := by rw [hpre]
    _ = Real.exp (- ‖ξ‖ ^ 2 / (4 * u_i)) / (4 * Real.pi * u_i) ^ ((Dnc : ℝ) / 2) := by ring

/-! ### 3. Reference-Vertex Shift and Global Momentum-Conservation Factorization -/

/-- Decomposition of the total non-compact vertex phase `∑_v ⟪y_v, P_v⟫` into the shifted-vertex
phase on `Fin n` plus the global momentum-conservation term at `Fin.last n`. -/
theorem sum_inner_eq_shiftedVertex_add_last {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y pFull : Fin (n + 1) → E) :
    ∑ v : Fin (n + 1), inner ℝ (y v) (pFull v) =
      (∑ v : Fin n, inner ℝ (shiftedVertex y v) (pFull v.castSucc)) +
        inner ℝ (y (Fin.last n)) (∑ v : Fin (n + 1), pFull v) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := pFull), inner_add_right, inner_sum]
  simp only [shiftedVertex_apply, inner_sub_left, Finset.sum_sub_distrib]
  abel

/-- Decomposition of the total compactified Matsubara vertex phase into shifted coordinates on
`Fin n` plus the global mode-conservation term at `Fin.last n`. -/
theorem sum_matsubara_mul_eq_shiftedVertex_add_last {d n : ℕ} (z : Fin d → Fin (n + 1) → ℝ)
    (Llen : Fin d → ℝ) (npFull : Fin d → Fin (n + 1) → ℤ) :
    (∑ v : Fin (n + 1), ∑ α : Fin d, z α v * matsubaraFreq (Llen α) (npFull α v)) =
      (∑ v : Fin n, ∑ α : Fin d,
          shiftedVertex (z α) v * matsubaraFreq (Llen α) (npFull α v.castSucc)) +
        ∑ α : Fin d, z α (Fin.last n) *
          ∑ v : Fin (n + 1), matsubaraFreq (Llen α) (npFull α v) := by
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (n + 1)))),
    Finset.sum_comm (s := (Finset.univ : Finset (Fin n))), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc (f := fun v ↦ matsubaraFreq (Llen α) (npFull α v)),
    mul_add, Finset.mul_sum]
  simp only [shiftedVertex_apply, sub_mul, Finset.sum_sub_distrib]
  ring

/-- Full factorization of the Schwinger vertex integrand under the reference-vertex coordinate shift
`y_v = ȳ_v + y_V`, `z_v^(α) = z̄_v^(α) + z_V^(α)`, isolating the `y_V` and `z_V^(α)` global
conservation phases from the `ȳ` and `z̄` integrand. -/
theorem vertex_shift_factorization {Dnc d n I : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (mass u : Fin I → ℝ) (Llen : Fin d → ℝ)
    (pFull : Fin (n + 1) → EuclideanSpace ℝ (Fin Dnc)) (npFull : Fin d → Fin (n + 1) → ℤ)
    (y : Fin (n + 1) → EuclideanSpace ℝ (Fin Dnc)) (z : Fin d → Fin (n + 1) → ℝ)
    (nk : Fin d → Fin I → ℤ) :
    Complex.exp (-((∑ i : Fin I, u i * (mass i) ^ 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((∑ v : Fin (n + 1), ∑ α : Fin d,
          z α v * matsubaraFreq (Llen α) (npFull α v) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((∑ v : Fin (n + 1), inner ℝ (y v) (pFull v) : ℝ) : ℂ)) *
        (∏ i : Fin I,
          ((Real.exp (- ‖∑ v : Fin (n + 1), (incidenceMatrix G v i : ℝ) • y v‖ ^ 2 / (4 * u i)) /
            (4 * Real.pi * u i) ^ ((Dnc : ℝ) / 2) : ℝ) : ℂ)) *
        (∏ i : Fin I,
          Complex.exp (-((u i * ∑ α : Fin d, (matsubaraFreq (Llen α) (nk α i)) ^ 2 : ℝ) : ℂ) +
            Complex.I * ((∑ v : Fin (n + 1), ∑ α : Fin d,
              z α v * (incidenceMatrix G v i : ℝ) * matsubaraFreq (Llen α) (nk α i) : ℝ) : ℂ))) =
      (Complex.exp (-Complex.I * ((∑ α : Fin d, z α (Fin.last n) *
            ∑ v : Fin (n + 1), matsubaraFreq (Llen α) (npFull α v) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I *
            ((inner ℝ (y (Fin.last n)) (∑ v : Fin (n + 1), pFull v) : ℝ) : ℂ))) *
        (Complex.exp (-((∑ i : Fin I, u i * (mass i) ^ 2 : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((∑ v : Fin n, ∑ α : Fin d,
            shiftedVertex (z α) v * matsubaraFreq (Llen α) (npFull α v.castSucc) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((∑ v : Fin n,
            inner ℝ (shiftedVertex y v) (pFull v.castSucc) : ℝ) : ℂ)) *
          (∏ i : Fin I,
            ((Real.exp (- ‖∑ v : Fin n, reducedIncidence G v i • shiftedVertex y v‖ ^ 2 /
                (4 * u i)) /
              (4 * Real.pi * u i) ^ ((Dnc : ℝ) / 2) : ℝ) : ℂ)) *
          (∏ i : Fin I,
            Complex.exp (-((u i * ∑ α : Fin d, (matsubaraFreq (Llen α) (nk α i)) ^ 2 : ℝ) : ℂ) +
              Complex.I * ((∑ v : Fin n, ∑ α : Fin d,
                shiftedVertex (z α) v * reducedIncidence G v i *
                  matsubaraFreq (Llen α) (nk α i) : ℝ) : ℂ)))) := by
  have hy_phase :
      Complex.exp (-Complex.I * ((∑ v : Fin (n + 1), inner ℝ (y v) (pFull v) : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((∑ v : Fin n,
            inner ℝ (shiftedVertex y v) (pFull v.castSucc) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I *
            ((inner ℝ (y (Fin.last n)) (∑ v : Fin (n + 1), pFull v) : ℝ) : ℂ)) := by
    rw [sum_inner_eq_shiftedVertex_add_last, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hz_phase :
      Complex.exp (-Complex.I * ((∑ v : Fin (n + 1), ∑ α : Fin d,
          z α v * matsubaraFreq (Llen α) (npFull α v) : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((∑ v : Fin n, ∑ α : Fin d,
            shiftedVertex (z α) v * matsubaraFreq (Llen α) (npFull α v.castSucc) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((∑ α : Fin d, z α (Fin.last n) *
            ∑ v : Fin (n + 1), matsubaraFreq (Llen α) (npFull α v) : ℝ) : ℂ)) := by
    rw [sum_matsubara_mul_eq_shiftedVertex_add_last, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hy_gauss : ∀ i : Fin I,
      ∑ v : Fin (n + 1), (incidenceMatrix G v i : ℝ) • y v =
        ∑ v : Fin n, reducedIncidence G v i • shiftedVertex y v :=
    sum_incidenceMatrix_smul G y
  have hz_int : ∀ i : Fin I,
      (∑ v : Fin (n + 1), ∑ α : Fin d,
          z α v * (incidenceMatrix G v i : ℝ) * matsubaraFreq (Llen α) (nk α i)) =
        ∑ v : Fin n, ∑ α : Fin d,
          shiftedVertex (z α) v * reducedIncidence G v i * matsubaraFreq (Llen α) (nk α i) := by
    intro i
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (n + 1)))),
      Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hmul := congrArg (· * matsubaraFreq (Llen α) (nk α i))
      (sum_incidenceMatrix_mul G (z α) i)
    simpa only [Finset.sum_mul, mul_comm (z α _) _, mul_comm (shiftedVertex (z α) _) _,
      mul_assoc] using hmul
  simp_rw [hy_phase, hz_phase, hy_gauss, hz_int]
  ring

/-! ### 4. Shifted Vertex Gaussian Integration and Symanzik Prefactor -/

/-- Multivariate Gaussian integral over shifted non-compact vertex positions
`ȳ : Fin n → EuclideanSpace ℝ (Fin Dnc)` in terms of `reducedLaplacian`, `symanzikU`, and
`symanzikV`. -/
theorem integral_shiftedVertex_gaussian {Dnc n I : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (hconn : (spanningTreeFinset G).Nonempty)
    {u : Fin I → ℝ} (hu : ∀ i, 0 < u i) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) :
    ∫ ybar : Fin n → EuclideanSpace ℝ (Fin Dnc),
      Complex.exp (-Complex.I * (∑ v : Fin n, inner ℝ (ybar v) (p v) : ℝ) -
        (∑ i : Fin I, ‖∑ v : Fin n, reducedIncidence G v i • ybar v‖ ^ 2 / (4 * u i) : ℝ)) =
      (((4 * Real.pi) ^ ((Dnc : ℝ) * (n : ℝ) / 2) /
          ((reducedLaplacian G u).det) ^ ((Dnc : ℝ) / 2) *
        Real.exp (- (symanzikV G u p / symanzikU G u)) : ℝ) : ℂ) := by
  have hpos : (reducedLaplacian G u).PosDef := posDef_reducedLaplacian G hconn hu
  have hU_pos : 0 < symanzikU G u := symanzikU_pos G hconn hu
  have hint :
      (fun ybar : Fin n → EuclideanSpace ℝ (Fin Dnc) ↦
        Complex.exp (-Complex.I * (∑ v : Fin n, inner ℝ (ybar v) (p v) : ℝ) -
          (∑ i : Fin I, ‖∑ v : Fin n, reducedIncidence G v i • ybar v‖ ^ 2 / (4 * u i) : ℝ))) =
      fun ybar : Fin n → EuclideanSpace ℝ (Fin Dnc) ↦
        Complex.exp (-Complex.I * ∑ v : Fin n, inner ℝ (ybar v) (p v) -
          (1 / 4 : ℂ) * ∑ v₁ : Fin n, ∑ v₂ : Fin n,
            (reducedLaplacian G u v₁ v₂ : ℂ) * inner ℝ (ybar v₁) (ybar v₂)) := by
    ext ybar
    congr 1
    rw [sum_norm_sq_div_eq_reducedLaplacian G u ybar]
    push_cast
    rfl
  rw [hint, integral_cexp_neg_half_quadraticForm hpos p]
  have hdet_pos : 0 < (reducedLaplacian G u).det := hpos.det_pos
  have hpre :
      (((4 * Real.pi) ^ (Dnc * n : ℝ) / (reducedLaplacian G u).det ^ (Dnc : ℝ) : ℝ) : ℂ) ^
          (1 / 2 : ℂ) =
        (((4 * Real.pi) ^ ((Dnc : ℝ) * (n : ℝ) / 2) /
            ((reducedLaplacian G u).det) ^ ((Dnc : ℝ) / 2) : ℝ) : ℂ) := by
    have hnn1 : 0 ≤ (4 * Real.pi) ^ ((Dnc : ℝ) * (n : ℝ)) := Real.rpow_nonneg (by positivity) _
    have hnn2 : 0 ≤ (reducedLaplacian G u).det ^ (Dnc : ℝ) := Real.rpow_nonneg hdet_pos.le _
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (div_nonneg hnn1 hnn2)]
    congr 1
    rw [Real.div_rpow hnn1 hnn2, ← Real.rpow_mul (by positivity), ← Real.rpow_mul hdet_pos.le]
    ring_nf
  have hexp :
      Complex.exp (-∑ v₁ : Fin n, ∑ v₂ : Fin n,
          ((reducedLaplacian G u)⁻¹ v₁ v₂ : ℂ) * inner ℝ (p v₁) (p v₂)) =
        ((Real.exp (- (symanzikV G u p / symanzikU G u)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    rw [symanzikV_def, mul_div_cancel_left₀ _ hU_pos.ne']
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ by ring
  rw [hpre, hexp, ← Complex.ofReal_mul]

/-- Algebraic combination of the internal momentum Gaussian prefactors and the shifted-vertex
determinant factor into `(4π)^{-(D - d)L / 2} U(u)^{-(D - d) / 2}`. -/
theorem noncompact_prefactor_mul_det {Dnc n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (hconn : (spanningTreeFinset G).Nonempty) {u : Fin (L + n) → ℝ} (hu : ∀ i, 0 < u i) :
    (∏ i : Fin (L + n), 1 / (4 * Real.pi * u i) ^ ((Dnc : ℝ) / 2)) *
        ((4 * Real.pi) ^ ((Dnc : ℝ) * (n : ℝ) / 2) /
          ((reducedLaplacian G u).det) ^ ((Dnc : ℝ) / 2)) =
      1 / ((4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2) * (symanzikU G u) ^ ((Dnc : ℝ) / 2)) := by
  have hdet_pos : 0 < (reducedLaplacian G u).det := (posDef_reducedLaplacian G hconn hu).det_pos
  have hprod_den :
      (∏ i : Fin (L + n), (4 * Real.pi * u i) ^ ((Dnc : ℝ) / 2)) =
        (4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2) *
          (4 * Real.pi) ^ ((Dnc : ℝ) * (n : ℝ) / 2) *
          (∏ i : Fin (L + n), u i) ^ ((Dnc : ℝ) / 2) := by
    have hsplit : ∀ i : Fin (L + n),
        (4 * Real.pi * u i) ^ ((Dnc : ℝ) / 2) =
          (4 * Real.pi) ^ ((Dnc : ℝ) / 2) * (u i) ^ ((Dnc : ℝ) / 2) :=
      fun i ↦ Real.mul_rpow (by positivity) (hu i).le
    simp_rw [hsplit]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      prod_rpow_nonneg Finset.univ (fun i _ ↦ (hu i).le) ((Dnc : ℝ) / 2)]
    congr 1
    rw [← Real.rpow_natCast ((4 * Real.pi) ^ ((Dnc : ℝ) / 2)) (L + n),
      ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
    congr 1
    push_cast
    ring
  have hU_rpow :
      (symanzikU G u) ^ ((Dnc : ℝ) / 2) =
        (∏ i : Fin (L + n), u i) ^ ((Dnc : ℝ) / 2) *
          ((reducedLaplacian G u).det) ^ ((Dnc : ℝ) / 2) := by
    rw [symanzikU_def,
      Real.mul_rpow (Finset.prod_nonneg fun i _ ↦ (hu i).le) hdet_pos.le]
  have hprod_inv :
      (∏ i : Fin (L + n), 1 / (4 * Real.pi * u i) ^ ((Dnc : ℝ) / 2)) =
        1 / ∏ i : Fin (L + n), (4 * Real.pi * u i) ^ ((Dnc : ℝ) / 2) := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  have h4n_ne : (4 * Real.pi) ^ ((Dnc : ℝ) * (n : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have h4L_ne : (4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hu_rpow_ne : (∏ i : Fin (L + n), u i) ^ ((Dnc : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ hu i) _).ne'
  have hdet_rpow_ne : ((reducedLaplacian G u).det) ^ ((Dnc : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hdet_pos _).ne'
  rw [hprod_inv, hprod_den, hU_rpow]
  field_simp [h4n_ne, h4L_ne, hu_rpow_ne, hdet_rpow_ne]

/-! ### 5. Compact-Circle Matsubara Orthogonality and Pretreatment Equivalence -/

/-- Orthogonality of Matsubara Fourier modes on the compactified circle `(0, L_α]` for `0 < L_α`. -/
theorem integral_Ioc_cexp_matsubaraFreq {Lα : ℝ} (hLα : 0 < Lα) (m : ℤ) :
    ∫ z in Set.Ioc (0 : ℝ) Lα,
      Complex.exp (-Complex.I * (matsubaraFreq Lα m : ℂ) * (z : ℂ)) =
      if m = 0 then (Lα : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le hLα.le]
  by_cases hm : m = 0
  · subst hm
    simp [Complex.real_smul]
  · simp only [hm, ↓reduceIte]
    let c : ℂ := -Complex.I * (matsubaraFreq Lα m : ℂ)
    have hc : c ≠ 0 := by
      refine mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ?_
      rw [Complex.ofReal_ne_zero, matsubaraFreq_def]
      exact mul_ne_zero (div_ne_zero (by positivity) hLα.ne') (Int.cast_ne_zero.mpr hm)
    have hfun :
        (fun z : ℝ ↦ Complex.exp (-Complex.I * (matsubaraFreq Lα m : ℂ) * (z : ℂ))) =
          fun z : ℝ ↦ Complex.exp (c * z) := rfl
    rw [hfun, integral_exp_mul_complex hc]
    have hcL : c * (Lα : ℂ) = (-m : ℤ) * (2 * Real.pi * Complex.I) := by
      dsimp only [c]
      rw [matsubaraFreq_def]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hLα.ne']
    have hexp1 : Complex.exp (c * (Lα : ℂ)) = 1 := by
      rw [hcL, Complex.exp_int_mul, Complex.exp_two_pi_mul_I]
      simp
    simp [hexp1]

/-- Pretreatment Schwinger integrand retaining compactified circle integrals over
`z̄^(α) ∈ (0, L_α]^n` inside the Matsubara mode sum. -/
def pretreatmentIntegrand (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (u : Fin (L + n) → ℝ) : ℂ :=
  ((C_G *
      (Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
        (4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2)) *
      (Real.exp (- (symanzikV G u p / symanzikU G u)) /
        (symanzikU G u) ^ ((Dnc : ℝ) / 2)) : ℝ) : ℂ) *
    (((1 / (∏ α : Fin d, Llen α) ^ (L + n) : ℝ) : ℂ) *
      ∑' nk : Fin d → Fin (L + n) → ℤ,
        ∏ α : Fin d,
          ∫ zbar in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioc (0 : ℝ) (Llen α)),
            Complex.exp (-Complex.I *
                ((∑ v : Fin n, zbar v * matsubaraFreq (Llen α) (np α v) : ℝ) : ℂ)) *
              Complex.exp (-((∑ i : Fin (L + n),
                    u i * (matsubaraFreq (Llen α) (nk α i)) ^ 2 : ℝ) : ℂ) +
                Complex.I * ((∑ v : Fin n, ∑ i : Fin (L + n),
                  zbar v * reducedIncidence G v i *
                    matsubaraFreq (Llen α) (nk α i) : ℝ) : ℂ)))

/-- Definitional expansion of `Papers.arxiv_2105_14425.pretreatmentIntegrand`. -/
theorem pretreatmentIntegrand_def (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (u : Fin (L + n) → ℝ) :
    pretreatmentIntegrand Dnc C_G G mass Llen p np u =
      ((C_G *
          (Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
            (4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2)) *
          (Real.exp (- (symanzikV G u p / symanzikU G u)) /
            (symanzikU G u) ^ ((Dnc : ℝ) / 2)) : ℝ) : ℂ) *
        (((1 / (∏ α : Fin d, Llen α) ^ (L + n) : ℝ) : ℂ) *
          ∑' nk : Fin d → Fin (L + n) → ℤ,
            ∏ α : Fin d,
              ∫ zbar in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioc (0 : ℝ) (Llen α)),
                Complex.exp (-Complex.I *
                    ((∑ v : Fin n, zbar v * matsubaraFreq (Llen α) (np α v) : ℝ) : ℂ)) *
                  Complex.exp (-((∑ i : Fin (L + n),
                        u i * (matsubaraFreq (Llen α) (nk α i)) ^ 2 : ℝ) : ℂ) +
                    Complex.I * ((∑ v : Fin n, ∑ i : Fin (L + n),
                      zbar v * reducedIncidence G v i *
                        matsubaraFreq (Llen α) (nk α i) : ℝ) : ℂ))) := by
  rfl

/-- Compactified Feynman amplitude defined by integrating `pretreatmentIntegrand` over
`(0, ∞)^I`. -/
def pretreatmentAmplitude (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ) : ℂ :=
  ∫ u in posOrthant (L + n), pretreatmentIntegrand Dnc C_G G mass Llen p np u

/-- Definitional expansion of `Papers.arxiv_2105_14425.pretreatmentAmplitude`. -/
theorem pretreatmentAmplitude_def (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ) :
    pretreatmentAmplitude Dnc C_G G mass Llen p np =
      ∫ u in posOrthant (L + n), pretreatmentIntegrand Dnc C_G G mass Llen p np u := by
  rfl

private lemma summable_exp_neg_mul_sq_int {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℤ ↦ Real.exp (-c * (k : ℝ) ^ 2) := by
  let Y : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c / Real.pi
  have hY : Y.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i; exact h)
    have hpos : 0 < c / Real.pi * (x 0) ^ 2 :=
      mul_pos (div_pos hc Real.pi_pos) (sq_pos_of_ne_zero hx0)
    simp only [Y, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply, star_trivial]
    convert hpos using 1
    ring
  have hc_sum := summable_cexp_neg_quadraticForm hY zero_lt_one 0 0
  let e : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  have he := e.summable_iff.mpr hc_sum
  refine (Complex.reCLM.summable he).congr fun k ↦ ?_
  simp only [Function.comp_apply, Complex.reCLM_apply, e, Equiv.funUnique_symm_apply]
  have hk : (uniqueElim k : Fin 1 → ℤ) = fun _ : Fin 1 ↦ k := by
    ext i
    fin_cases i
    simp
  rw [hk]
  have hexp :
      -Real.pi * 1 * dotProduct (fun i : Fin 1 ↦ ((fun _ : Fin 1 ↦ k) i : ℝ) + (0 : Fin 1 → ℝ) i)
          (Y *ᵥ fun i : Fin 1 ↦ ((fun _ : Fin 1 ↦ k) i : ℝ) + (0 : Fin 1 → ℝ) i) =
        -c * (k : ℝ) ^ 2 := by
    simp only [Y, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.zero_apply, add_zero,
      Matrix.of_apply]
    field_simp [Real.pi_ne_zero]
  have hz :
      Complex.exp (-Real.pi * ((1 : ℝ) : ℂ) *
          dotProduct (fun i : Fin 1 ↦ (k : ℝ) + (0 : Fin 1 → ℝ) i)
            (Y *ᵥ fun i : Fin 1 ↦ (k : ℝ) + (0 : Fin 1 → ℝ) i) +
          2 * Real.pi * Complex.I * dotProduct (0 : Fin 1 → ℝ) (fun _ : Fin 1 ↦ (k : ℝ))) =
        (Real.exp (-c * (k : ℝ) ^ 2) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    rw [← hexp]
    simp [dotProduct]
  rw [hz, Complex.ofReal_re]

private lemma summable_and_tsum_pi_prod_of_nonneg {ι : Type*} :
    ∀ (d : ℕ) {f : Fin d → ι → ℝ},
      (∀ α x, 0 ≤ f α x) → (∀ α, Summable (f α)) →
      Summable (fun x : Fin d → ι ↦ ∏ α : Fin d, f α (x α)) ∧
        (∑' x : Fin d → ι, ∏ α : Fin d, f α (x α)) = ∏ α : Fin d, ∑' y : ι, f α y
  | 0, _, _, _ => ⟨(hasSum_fintype _).summable, by simp⟩
  | m + 1, f, hf_nn, hf_sum => by
    obtain ⟨hsum_tail, htsum_tail⟩ :=
      summable_and_tsum_pi_prod_of_nonneg m (f := fun j ↦ f j.succ)
        (fun j ↦ hf_nn j.succ) (fun j ↦ hf_sum j.succ)
    let e : ι × (Fin m → ι) ≃ (Fin (m + 1) → ι) := Fin.consEquiv (fun _ ↦ ι)
    let g : ι × (Fin m → ι) → ℝ := fun p ↦ f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j)
    have hg_eq : (fun p : ι × (Fin m → ι) ↦ ∏ α : Fin (m + 1), f α (e p α)) = g := by
      ext p
      simp [e, g, Fin.prod_univ_succ]
    have hg_sum : Summable g := by
      refine (summable_prod_of_nonneg (f := g) fun p ↦
        mul_nonneg (hf_nn 0 p.1) (Finset.prod_nonneg fun j _ ↦ hf_nn j.succ (p.2 j))).mpr ⟨?_, ?_⟩
      · intro y₀
        exact hsum_tail.mul_left (f 0 y₀)
      · dsimp only [g]
        simp_rw [tsum_mul_left]
        exact (hf_sum 0).mul_right _
    refine ⟨e.summable_iff.mp (hg_sum.congr fun p ↦ (congrFun hg_eq p).symm), ?_⟩
    rw [← e.tsum_eq, show (∑' p, ∏ α : Fin (m + 1), f α (e p α)) = ∑' p, g p from
      tsum_congr (congrFun hg_eq), hg_sum.tsum_prod' (fun y₀ ↦ hsum_tail.mul_left (f 0 y₀))]
    dsimp only [g]
    simp_rw [tsum_mul_left]
    rw [tsum_mul_right, htsum_tail, Fin.prod_univ_succ]

private lemma summable_withDeltasModeTerm {n I : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) {u : Fin I → ℝ} (hu : ∀ i, 0 < u i)
    {Lα : ℝ} (hLα : 0 < Lα) (npα : Fin n → ℤ) :
    Summable fun nk : Fin I → ℤ ↦
      if ∀ v : Fin n, npα v = ∑ i : Fin I, incidenceMatrix G v.castSucc i * nk i then
        Real.exp (- ∑ i : Fin I, u i * (matsubaraFreq Lα (nk i)) ^ 2) * Lα ^ n
      else 0 := by
  have hfac_sum : ∀ i : Fin I,
      Summable fun k : ℤ ↦ Real.exp (- (u i * (2 * Real.pi / Lα) ^ 2) * (k : ℝ) ^ 2) := by
    intro i
    exact summable_exp_neg_mul_sq_int (mul_pos (hu i) (sq_pos_of_pos (div_pos (by positivity) hLα)))
  have hprod_sum :
      Summable fun nk : Fin I → ℤ ↦
        (∏ i : Fin I, Real.exp (- (u i * (2 * Real.pi / Lα) ^ 2) * (nk i : ℝ) ^ 2)) * Lα ^ n :=
    (summable_and_tsum_pi_prod_of_nonneg I
      (fun _ _ ↦ (Real.exp_pos _).le) hfac_sum).1.mul_right (Lα ^ n)
  refine Summable.of_nonneg_of_le (fun nk ↦ ?_) (fun nk ↦ ?_) hprod_sum
  · split_ifs
    · positivity
    · exact le_rfl
  · split_ifs
    · rw [← Real.exp_sum]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_of_eq ?_)) (by positivity)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [matsubaraFreq_def]
      ring
    · positivity

private lemma integral_pi_Ioc_cexp_matsubara {n I : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (u : Fin I → ℝ) {Lα : ℝ} (hLα : 0 < Lα)
    (npα : Fin n → ℤ) (nk : Fin I → ℤ) :
    ∫ zbar in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioc (0 : ℝ) Lα),
      Complex.exp (-Complex.I * ((∑ v : Fin n, zbar v * matsubaraFreq Lα (npα v) : ℝ) : ℂ)) *
        Complex.exp (-((∑ i : Fin I, u i * (matsubaraFreq Lα (nk i)) ^ 2 : ℝ) : ℂ) +
          Complex.I * ((∑ v : Fin n, ∑ i : Fin I,
            zbar v * reducedIncidence G v i * matsubaraFreq Lα (nk i) : ℝ) : ℂ)) =
      (((if ∀ v : Fin n, npα v = ∑ i : Fin I, incidenceMatrix G v.castSucc i * nk i then
          Real.exp (- ∑ i : Fin I, u i * (matsubaraFreq Lα (nk i)) ^ 2) * Lα ^ n
        else 0) : ℝ) : ℂ) := by
  let m : Fin n → ℤ := fun v ↦ npα v - ∑ i : Fin I, incidenceMatrix G v.castSucc i * nk i
  have hint :
      (fun zbar : Fin n → ℝ ↦
        Complex.exp (-Complex.I * ((∑ v : Fin n, zbar v * matsubaraFreq Lα (npα v) : ℝ) : ℂ)) *
          Complex.exp (-((∑ i : Fin I, u i * (matsubaraFreq Lα (nk i)) ^ 2 : ℝ) : ℂ) +
            Complex.I * ((∑ v : Fin n, ∑ i : Fin I,
              zbar v * reducedIncidence G v i * matsubaraFreq Lα (nk i) : ℝ) : ℂ))) =
      fun zbar : Fin n → ℝ ↦
        ((Real.exp (- ∑ i : Fin I, u i * (matsubaraFreq Lα (nk i)) ^ 2) : ℝ) : ℂ) *
          ∏ v : Fin n, Complex.exp (-Complex.I * (matsubaraFreq Lα (m v) : ℂ) * (zbar v : ℂ)) := by
    ext zbar
    rw [Complex.ofReal_exp, ← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hm_eq : ∀ v : Fin n,
        matsubaraFreq Lα (m v) =
          matsubaraFreq Lα (npα v) -
            ∑ i : Fin I, reducedIncidence G v i * matsubaraFreq Lα (nk i) := by
      intro v
      simp only [m, matsubaraFreq_def, reducedIncidence_apply, Int.cast_sub, Int.cast_sum,
        Int.cast_mul, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hv_sum :
        -Complex.I * ((∑ v : Fin n, zbar v * matsubaraFreq Lα (npα v) : ℝ) : ℂ) +
          Complex.I * ((∑ v : Fin n, ∑ i : Fin I,
            zbar v * reducedIncidence G v i * matsubaraFreq Lα (nk i) : ℝ) : ℂ) =
          ∑ v : Fin n, -Complex.I * (matsubaraFreq Lα (m v) : ℂ) * (zbar v : ℂ) := by
      simp_rw [hm_eq]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hfactor :
          (∑ i : Fin I, (zbar v : ℂ) * (reducedIncidence G v i : ℂ) *
              (matsubaraFreq Lα (nk i) : ℂ)) =
            (zbar v : ℂ) * ∑ i : Fin I, (reducedIncidence G v i : ℂ) *
              (matsubaraFreq Lα (nk i) : ℂ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfactor]
      ring
    rw [Complex.ofReal_neg]
    linear_combination hv_sum
  rw [hint, integral_const_mul]
  have hmeas :
      (volume : Measure (Fin n → ℝ)).restrict (Set.pi Set.univ fun _ : Fin n ↦ Set.Ioc (0 : ℝ) Lα) =
        Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) Lα)) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [hmeas, integral_fintype_prod_eq_prod
    (f := fun v (z : ℝ) ↦ Complex.exp (-Complex.I * (matsubaraFreq Lα (m v) : ℂ) * (z : ℂ)))]
  simp_rw [integral_Ioc_cexp_matsubaraFreq hLα]
  have hprod :
      (∏ v : Fin n, (if m v = 0 then (Lα : ℂ) else 0)) =
        if ∀ v : Fin n, npα v = ∑ i : Fin I, incidenceMatrix G v.castSucc i * nk i then
          (Lα : ℂ) ^ n
        else 0 := by
    have hiff : ∀ v : Fin n,
        (m v = 0) ↔ npα v = ∑ i : Fin I, incidenceMatrix G v.castSucc i * nk i :=
      fun v ↦ sub_eq_zero
    by_cases hall : ∀ v : Fin n, npα v = ∑ i : Fin I, incidenceMatrix G v.castSucc i * nk i
    · have hm0 : ∀ v : Fin n, m v = 0 := fun v ↦ (hiff v).mpr (hall v)
      simp [hall, hm0]
    · simp only [hall, ↓reduceIte]
      push Not at hall
      obtain ⟨v₀, hv₀⟩ := hall
      have hmv₀ : m v₀ ≠ 0 := fun h ↦ hv₀ ((hiff v₀).mp h)
      exact Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [hmv₀])
  rw [hprod]
  split_ifs
  · push_cast
    rfl
  · simp

/-- Equivalence of `pretreatmentIntegrand` and `withDeltasIntegrand` on the positive orthant via
compact-circle Matsubara mode orthogonality. -/
theorem pretreatmentIntegrand_eq_withDeltasIntegrand (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    {Llen : Fin d → ℝ} (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    {u : Fin (L + n) → ℝ} (hu : u ∈ posOrthant (L + n)) (hLlen : ∀ α, 0 < Llen α) :
    pretreatmentIntegrand Dnc C_G G mass Llen p np u =
      (withDeltasIntegrand Dnc C_G G mass Llen p np u : ℂ) := by
  rw [pretreatmentIntegrand_def, withDeltasIntegrand_def]
  let f : Fin d → (Fin (L + n) → ℤ) → ℝ := fun α nk ↦
    if ∀ v : Fin n, np α v = ∑ i : Fin (L + n), incidenceMatrix G v.castSucc i * nk i then
      Real.exp (- ∑ i : Fin (L + n), u i * (matsubaraFreq (Llen α) (nk i)) ^ 2) * (Llen α) ^ n
    else 0
  have heval : ∀ (nk : Fin d → Fin (L + n) → ℤ),
      (∏ α : Fin d,
        ∫ zbar in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioc (0 : ℝ) (Llen α)),
          Complex.exp (-Complex.I *
              ((∑ v : Fin n, zbar v * matsubaraFreq (Llen α) (np α v) : ℝ) : ℂ)) *
            Complex.exp (-((∑ i : Fin (L + n),
                  u i * (matsubaraFreq (Llen α) (nk α i)) ^ 2 : ℝ) : ℂ) +
              Complex.I * ((∑ v : Fin n, ∑ i : Fin (L + n),
                zbar v * reducedIncidence G v i *
                  matsubaraFreq (Llen α) (nk α i) : ℝ) : ℂ))) =
        (((∏ α : Fin d, f α (nk α)) : ℝ) : ℂ) := by
    intro nk
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun α _ ↦
      integral_pi_Ioc_cexp_matsubara G u (hLlen α) (np α) (nk α)
  simp_rw [heval]
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  congr 1
  have hf_nn : ∀ α nk, 0 ≤ f α nk := by
    intro α nk
    dsimp only [f]
    split_ifs
    · have hL := hLlen α
      positivity
    · exact le_rfl
  have hf_sum : ∀ α, Summable (f α) :=
    fun α ↦ summable_withDeltasModeTerm G (mem_posOrthant.mp hu) (hLlen α) (np α)
  rw [(summable_and_tsum_pi_prod_of_nonneg d hf_nn hf_sum).2, Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_pow, Finset.prod_div_distrib, Finset.prod_const_one]

/-- Equality of `pretreatmentAmplitude` and `withDeltasAmplitude` when all compactification lengths
`L_α` are strictly positive. -/
theorem pretreatmentAmplitude_eq_withDeltasAmplitude (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    {Llen : Fin d → ℝ} (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (hLlen : ∀ α, 0 < Llen α) :
    pretreatmentAmplitude Dnc C_G G mass Llen p np =
      (withDeltasAmplitude Dnc C_G G mass Llen p np : ℂ) := by
  rw [pretreatmentAmplitude_def, withDeltasAmplitude_def]
  refine (setIntegral_congr_fun (measurableSet_posOrthant (L + n)) fun u hu ↦
    pretreatmentIntegrand_eq_withDeltasIntegrand Dnc C_G G mass p np hu hLlen).trans ?_
  exact integral_ofReal

/-! ### 6. Edge Relabeling Invariance and Trailing Spanning-Tree Existence -/

/-- Relabels the internal edges of an oriented multigraph `G : DirectedMultigraph V E₁` along an
equivalence `σ : E₂ ≃ E₁`. -/
def relabelEdges {V E₁ E₂ : Type*} (σ : E₂ ≃ E₁) (G : DirectedMultigraph V E₁) :
    DirectedMultigraph V E₂ where
  src e := G.src (σ e)
  tgt e := G.tgt (σ e)

/-- Definitional expansion of `Papers.arxiv_2105_14425.relabelEdges`. -/
theorem relabelEdges_def {V E₁ E₂ : Type*} (σ : E₂ ≃ E₁) (G : DirectedMultigraph V E₁) :
    relabelEdges σ G = ⟨fun e ↦ G.src (σ e), fun e ↦ G.tgt (σ e)⟩ := by
  rfl

@[simp, grind =]
theorem relabelEdges_src {V E₁ E₂ : Type*} (σ : E₂ ≃ E₁) (G : DirectedMultigraph V E₁) (e : E₂) :
    (relabelEdges σ G).src e = G.src (σ e) := by
  rfl

@[simp, grind =]
theorem relabelEdges_tgt {V E₁ E₂ : Type*} (σ : E₂ ≃ E₁) (G : DirectedMultigraph V E₁) (e : E₂) :
    (relabelEdges σ G).tgt e = G.tgt (σ e) := by
  rfl

private lemma reducedLaplacian_relabelEdges {n I₁ I₂ : ℕ} (σ : Fin I₂ ≃ Fin I₁)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I₁)) (u : Fin I₁ → ℝ) :
    reducedLaplacian (relabelEdges σ G) (u ∘ σ) = reducedLaplacian G u := by
  ext v₁ v₂
  simp only [reducedLaplacian_apply, Function.comp_apply]
  have hinc : ∀ (v : Fin n) (e : Fin I₂),
      reducedIncidence (relabelEdges σ G) v e = reducedIncidence G v (σ e) := by
    intro v e
    simp [reducedIncidence_apply, incidenceMatrix_apply]
  simp_rw [hinc]
  exact σ.sum_comp fun i ↦ reducedIncidence G v₁ i * reducedIncidence G v₂ i / u i

/-- Invariance of the first Symanzik polynomial `symanzikU` under arbitrary relabeling of internal
edges. -/
theorem symanzikU_relabelEdges {n I₁ I₂ : ℕ} (σ : Fin I₂ ≃ Fin I₁)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I₁)) (u : Fin I₁ → ℝ) :
    symanzikU (relabelEdges σ G) (u ∘ σ) = symanzikU G u := by
  rw [symanzikU_def, symanzikU_def, reducedLaplacian_relabelEdges]
  congr 1
  exact σ.prod_comp u

/-- Invariance of the second Symanzik polynomial `symanzikV` under arbitrary relabeling of internal
edges. -/
theorem symanzikV_relabelEdges {n I₁ I₂ : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ : Fin I₂ ≃ Fin I₁)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I₁)) (u : Fin I₁ → ℝ) (q : Fin n → E) :
    symanzikV (relabelEdges σ G) (u ∘ σ) q = symanzikV G u q := by
  rw [symanzikV_def, symanzikV_def, symanzikU_relabelEdges, reducedLaplacian_relabelEdges]

private def restrictGraphRelabelIso {V E₁ E₂ : Type*} (σ : E₂ ≃ E₁)
    (G : DirectedMultigraph V E₁) (S : Finset E₂) (T : Finset E₁)
    (hST : ∀ e : E₂, e ∈ S ↔ σ e ∈ T) :
    Graph.Iso ((relabelEdges σ G).restrictGraph S) (G.restrictGraph T) where
  vertexEquiv :=
    { toFun := fun v ↦ ⟨v.1, by simp⟩
      invFun := fun v ↦ ⟨v.1, by simp⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  edgeEquiv :=
    { toFun := fun e ↦
        ⟨σ e.1, by
          rw [G.restrictGraph_edgeSet]
          exact (hST e.1).mp (by simpa [(relabelEdges σ G).restrictGraph_edgeSet] using e.2)⟩
      invFun := fun e ↦
        ⟨σ.symm e.1, by
          rw [(relabelEdges σ G).restrictGraph_edgeSet]
          have heT : e.1 ∈ T := by simpa [G.restrictGraph_edgeSet] using e.2
          exact (hST (σ.symm e.1)).mpr (by simpa using heT)⟩
      left_inv := fun e ↦ Subtype.ext (σ.symm_apply_apply e.1)
      right_inv := fun e ↦ Subtype.ext (σ.apply_symm_apply e.1) }
  map_isLink_iff e x y := by
    rw [G.restrictGraph_isLink, (relabelEdges σ G).restrictGraph_isLink, hST e.1]
    rfl

/-- Every connected Feynman multigraph admits an edge relabeling placing a spanning 1-tree in the
trailing `n = V - 1` edge positions. -/
theorem exists_relabelEdges_isTrailingSpanningTree {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (hconn : (spanningTreeFinset G).Nonempty) :
    ∃ σ : Fin (L + n) ≃ Fin (L + n), IsTrailingSpanningTree (relabelEdges σ G) := by
  classical
  obtain ⟨T, hT_mem⟩ := hconn
  rw [mem_spanningTreeFinset] at hT_mem
  have hT_card : T.card = n := by
    have hV : V(G.restrictGraph T).ncard = n + 1 := by
      rw [G.restrictGraph_vertexSet, Set.ncard_univ, Nat.card_fin]
    have hE : E(G.restrictGraph T).ncard = T.card := by
      rw [G.restrictGraph_edgeSet, Set.ncard_coe_finset]
    have hid := hT_mem.ncard_vertexSet_eq_ncard_edgeSet_add_one
    omega
  let e₀ : {i : Fin (L + n) // i ∈ trailingTreeEdges n L} ≃ {i : Fin (L + n) // i ∈ T} :=
    Fintype.equivOfCardEq
      (by rw [Fintype.card_coe (trailingTreeEdges n L), Fintype.card_coe T,
        card_trailingTreeEdges, hT_card])
  let σ : Fin (L + n) ≃ Fin (L + n) := Equiv.extendSubtype e₀
  refine ⟨σ, ?_⟩
  rw [isTrailingSpanningTree_def]
  have hST : ∀ e : Fin (L + n), e ∈ trailingTreeEdges n L ↔ σ e ∈ T := by
    intro e
    exact ⟨fun he ↦ Equiv.extendSubtype_mem e₀ e he,
      fun hσe ↦ by_contra fun he ↦ Equiv.extendSubtype_not_mem e₀ e he hσe⟩
  exact (Graph.Iso.isTree_iff (restrictGraphRelabelIso σ G (trailingTreeEdges n L) T hST)).mpr
    hT_mem

/-- Invariance of `withDeltasIntegrand` under arbitrary relabeling of internal edges. -/
theorem withDeltasIntegrand_relabelEdges (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (σ : Fin (L + n) ≃ Fin (L + n)) (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (mass : Fin (L + n) → ℝ) (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc))
    (np : Fin d → Fin n → ℤ) (u : Fin (L + n) → ℝ) :
    withDeltasIntegrand Dnc C_G (relabelEdges σ G) (mass ∘ σ) Llen p np (u ∘ σ) =
      withDeltasIntegrand Dnc C_G G mass Llen p np u := by
  rw [withDeltasIntegrand_def, withDeltasIntegrand_def, symanzikU_relabelEdges,
    symanzikV_relabelEdges]
  have hmass :
      (∑ i : Fin (L + n), (u ∘ σ) i * ((mass ∘ σ) i) ^ 2) =
        ∑ i : Fin (L + n), u i * (mass i) ^ 2 :=
    σ.sum_comp fun i ↦ u i * (mass i) ^ 2
  rw [hmass]
  congr 1
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  congr 1
  let e_nk : (Fin (L + n) → ℤ) ≃ (Fin (L + n) → ℤ) := Equiv.arrowCongr σ.symm (Equiv.refl ℤ)
  rw [← e_nk.tsum_eq]
  refine tsum_congr fun nk ↦ ?_
  have hcond :
      (∀ v : Fin n,
          np α v =
            ∑ i : Fin (L + n), incidenceMatrix (relabelEdges σ G) v.castSucc i * e_nk nk i) ↔
        ∀ v : Fin n, np α v = ∑ i : Fin (L + n), incidenceMatrix G v.castSucc i * nk i := by
    refine forall_congr' fun v ↦ ?_
    have hsum :
        (∑ i : Fin (L + n), incidenceMatrix (relabelEdges σ G) v.castSucc i * e_nk nk i) =
          ∑ i : Fin (L + n), incidenceMatrix G v.castSucc i * nk i := by
      have hterm : ∀ i : Fin (L + n),
          incidenceMatrix (relabelEdges σ G) v.castSucc i * e_nk nk i =
            incidenceMatrix G v.castSucc (σ i) * nk (σ i) := by
        intro i
        simp [e_nk, Equiv.arrowCongr_apply, incidenceMatrix_apply]
      simp_rw [hterm]
      exact σ.sum_comp fun i ↦ incidenceMatrix G v.castSucc i * nk i
    rw [hsum]
  have hfreq :
      (∑ i : Fin (L + n), (u ∘ σ) i * (matsubaraFreq (Llen α) (e_nk nk i)) ^ 2) =
        ∑ i : Fin (L + n), u i * (matsubaraFreq (Llen α) (nk i)) ^ 2 := by
    have hterm : ∀ i : Fin (L + n),
        (u ∘ σ) i * (matsubaraFreq (Llen α) (e_nk nk i)) ^ 2 =
          u (σ i) * (matsubaraFreq (Llen α) (nk (σ i))) ^ 2 := by
      intro i
      simp [e_nk, Equiv.arrowCongr_apply]
    simp_rw [hterm]
    exact σ.sum_comp fun i ↦ u i * (matsubaraFreq (Llen α) (nk i)) ^ 2
  rw [hfreq]
  simp only [hcond]

/-- Invariance of `withDeltasAmplitude` under arbitrary relabeling of internal edges. -/
theorem withDeltasAmplitude_relabelEdges (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (σ : Fin (L + n) ≃ Fin (L + n)) (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (mass : Fin (L + n) → ℝ) (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc))
    (np : Fin d → Fin n → ℤ) :
    withDeltasAmplitude Dnc C_G (relabelEdges σ G) (mass ∘ σ) Llen p np =
      withDeltasAmplitude Dnc C_G G mass Llen p np := by
  rw [withDeltasAmplitude_def, withDeltasAmplitude_def]
  let e_u : (Fin (L + n) → ℝ) ≃ᵐ (Fin (L + n) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (L + n) ↦ ℝ) σ.symm
  have hmp : MeasurePreserving e_u volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin (L + n) ↦ ℝ) σ.symm
  have he_apply : ∀ u : Fin (L + n) → ℝ, e_u u = u ∘ σ := by
    intro u
    ext i
    simpa [e_u] using
      MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β := fun _ ↦ ℝ) u (σ i)
  have hpre : e_u ⁻¹' posOrthant (L + n) = posOrthant (L + n) := by
    ext u
    simp only [Set.mem_preimage, he_apply, mem_posOrthant, Function.comp_apply]
    exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩
  rw [← hmp.setIntegral_preimage_emb e_u.measurableEmbedding, hpre]
  refine setIntegral_congr_fun (measurableSet_posOrthant (L + n)) fun u _ ↦ ?_
  rw [he_apply, withDeltasIntegrand_relabelEdges]

/-! ### 7. Kronecker-Delta Loop Elimination and Todorov Simplification -/

/-- Absolute summability of the loop Matsubara lattice sum in `compactifiedIntegrand` for positive
Schwinger parameters `u ∈ posOrthant (L + n)` and positive compactification length `L_α > 0`. -/
theorem summable_compactifiedLoopSum {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    {u : Fin (L + n) → ℝ} (hu : u ∈ posOrthant (L + n))
    {Lα : ℝ} (hLα : 0 < Lα) (npα : Fin n → ℤ) :
    Summable fun w : Fin L → ℤ ↦
      Real.exp (- (4 * Real.pi ^ 2 / Lα ^ 2) *
        dotProduct
          (fun ℓ ↦ (w ℓ : ℝ) -
            ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (npα v : ℝ))) ℓ)
          (loopMatrix G u *ᵥ
            fun ℓ ↦ (w ℓ : ℝ) -
              ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (npα v : ℝ))) ℓ)) := by
  have hY : (loopMatrix G u).PosDef := posDef_loopMatrix G (mem_posOrthant.mp hu)
  have ht : 0 < 4 * Real.pi / Lα ^ 2 := by positivity
  let g : Fin L → ℝ :=
    fun ℓ ↦ - ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (npα v : ℝ))) ℓ
  have hc := summable_cexp_neg_quadraticForm hY ht g 0
  refine (Complex.reCLM.summable hc).congr fun w ↦ ?_
  simp only [Complex.reCLM_apply]
  have harg :
      -Real.pi * (4 * Real.pi / Lα ^ 2) *
          dotProduct (fun ℓ ↦ (w ℓ : ℝ) + g ℓ)
            (loopMatrix G u *ᵥ fun ℓ ↦ (w ℓ : ℝ) + g ℓ) =
        - (4 * Real.pi ^ 2 / Lα ^ 2) *
          dotProduct
            (fun ℓ ↦ (w ℓ : ℝ) -
              ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (npα v : ℝ))) ℓ)
            (loopMatrix G u *ᵥ
              fun ℓ ↦ (w ℓ : ℝ) -
                ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (npα v : ℝ))) ℓ) := by
    have hfun :
        (fun ℓ ↦ (w ℓ : ℝ) + g ℓ) =
          fun ℓ ↦ (w ℓ : ℝ) -
            ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (npα v : ℝ))) ℓ := by
      ext ℓ
      simp [g, sub_eq_add_neg]
    rw [hfun]
    ring
  have hz :
      Complex.exp (-Real.pi * ((4 * Real.pi / Lα ^ 2 : ℝ) : ℂ) *
            dotProduct (fun ℓ ↦ (w ℓ : ℝ) + g ℓ)
              (loopMatrix G u *ᵥ fun ℓ ↦ (w ℓ : ℝ) + g ℓ) +
          2 * Real.pi * Complex.I * dotProduct (0 : Fin L → ℝ) (fun ℓ ↦ (w ℓ : ℝ))) =
        (Real.exp (- (4 * Real.pi ^ 2 / Lα ^ 2) *
          dotProduct
            (fun ℓ ↦ (w ℓ : ℝ) -
              ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (npα v : ℝ))) ℓ)
            (loopMatrix G u *ᵥ
              fun ℓ ↦ (w ℓ : ℝ) -
                ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (npα v : ℝ))) ℓ)) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    rw [← harg]
    simp [dotProduct]
  rw [hz, Complex.ofReal_re]

private def splitModesEquiv (n L : ℕ) :
    (Fin L → ℤ) × (Fin n → ℤ) ≃ (Fin (L + n) → ℤ) where
  toFun p := Fin.addCases p.1 p.2
  invFun nk := (fun ℓ ↦ nk (Fin.castAdd n ℓ), fun v₀ ↦ nk (Fin.natAdd L v₀))
  left_inv p := by ext <;> simp
  right_inv nk := by
    ext i
    refine Fin.addCases (fun ℓ ↦ ?_) (fun v₀ ↦ ?_) i <;> simp

/-- Elimination of the `n = V - 1` trailing tree Matsubara mode sums via the vertex Kronecker deltas
and unimodularity of `treeIncidence`, yielding `compactifiedIntegrand`. -/
theorem withDeltasIntegrand_eq_compactifiedIntegrand (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    (mass : Fin (L + n) → ℝ) {Llen : Fin d → ℝ}
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    {u : Fin (L + n) → ℝ} (hLlen : ∀ α, 0 < Llen α) (hu : u ∈ posOrthant (L + n)) :
    withDeltasIntegrand Dnc C_G G mass Llen p np u =
      compactifiedIntegrand Dnc C_G G mass Llen p np u := by
  have hu_pos : ∀ i, 0 < u i := mem_posOrthant.mp hu
  rw [withDeltasIntegrand_def, compactifiedIntegrand_def]
  congr 1
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  have hLα : 0 < Llen α := hLlen α
  rw [← (splitModesEquiv n L).tsum_eq]
  have hex := fun w : Fin L → ℤ ↦ existsUnique_treeModes G hT (np α) w
  let sol : (Fin L → ℤ) → (Fin n → ℤ) := fun w ↦ Classical.choose (hex w)
  have hsol_spec : ∀ w : Fin L → ℤ, ∀ v : Fin n,
      np α v =
        (∑ ℓ : Fin L, incidenceMatrix G v.castSucc (Fin.castAdd n ℓ) * w ℓ) +
          ∑ v₀ : Fin n, incidenceMatrix G v.castSucc (Fin.natAdd L v₀) * sol w v₀ :=
    fun w ↦ (Classical.choose_spec (hex w)).1
  have hsol_uniq : ∀ (w : Fin L → ℤ) (nkTree : Fin n → ℤ),
      (∀ v : Fin n,
        np α v =
          (∑ ℓ : Fin L, incidenceMatrix G v.castSucc (Fin.castAdd n ℓ) * w ℓ) +
            ∑ v₀ : Fin n, incidenceMatrix G v.castSucc (Fin.natAdd L v₀) * nkTree v₀) →
      nkTree = sol w :=
    fun w nkTree h ↦ (Classical.choose_spec (hex w)).2 nkTree h
  let ι : (Fin L → ℤ) → (Fin L → ℤ) × (Fin n → ℤ) := fun w ↦ (w, sol w)
  have hι_inj : Function.Injective ι := fun _ _ h ↦ congrArg Prod.fst h
  let term : (Fin L → ℤ) × (Fin n → ℤ) → ℝ := fun q ↦
    if ∀ v : Fin n,
        np α v = ∑ i : Fin (L + n), incidenceMatrix G v.castSucc i * splitModesEquiv n L q i then
      Real.exp (- ∑ i : Fin (L + n), u i * (matsubaraFreq (Llen α) (splitModesEquiv n L q i)) ^ 2) *
        (Llen α) ^ n
    else 0
  have hsupp : Function.support term ⊆ Set.range ι := by
    intro ⟨w, nkTree⟩ hmem
    rw [Function.mem_support] at hmem
    have hcond : ∀ v : Fin n,
        np α v =
          ∑ i : Fin (L + n),
            incidenceMatrix G v.castSucc i * splitModesEquiv n L (w, nkTree) i := by
      dsimp only [term] at hmem
      exact Classical.byContradiction fun hnc ↦
        hmem (ite_eq_right_iff.mpr fun hc ↦ absurd hc hnc)
    have hcond' : ∀ v : Fin n,
        np α v =
          (∑ ℓ : Fin L, incidenceMatrix G v.castSucc (Fin.castAdd n ℓ) * w ℓ) +
            ∑ v₀ : Fin n, incidenceMatrix G v.castSucc (Fin.natAdd L v₀) * nkTree v₀ := by
      intro v
      simpa [splitModesEquiv, Fin.sum_univ_add] using hcond v
    exact ⟨w, Prod.ext rfl (hsol_uniq w nkTree hcond').symm⟩
  change (1 / (Llen α) ^ (L + n)) * (∑' q, term q) = _
  rw [← hι_inj.tsum_eq hsupp]
  let ωp : Fin n → ℝ := fun v ↦ matsubaraFreq (Llen α) (np α v)
  have hterm_eval : ∀ w : Fin L → ℤ,
      term (ι w) =
        Real.exp (- treeQuadForm G u ωp +
            dotProduct (loopLinearVec G u ωp) ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u ωp)) *
          Real.exp (- (4 * Real.pi ^ 2 / (Llen α) ^ 2) *
            dotProduct
              (fun ℓ ↦ (w ℓ : ℝ) -
                ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np α v : ℝ))) ℓ)
              (loopMatrix G u *ᵥ
                fun ℓ ↦ (w ℓ : ℝ) -
                  ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np α v : ℝ))) ℓ)) *
          (Llen α) ^ n := by
    intro w
    have hcond : ∀ v : Fin n,
        np α v =
          ∑ i : Fin (L + n), incidenceMatrix G v.castSucc i * splitModesEquiv n L (ι w) i := by
      intro v
      simpa [ι, splitModesEquiv, Fin.sum_univ_add] using hsol_spec w v
    dsimp only [term]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    congr 1
    let ωw : Fin L → ℝ := fun ℓ ↦ matsubaraFreq (Llen α) (w ℓ)
    have hsol_real :
        (fun v₀ : Fin n ↦ matsubaraFreq (Llen α) (sol w v₀)) =
          (treeIncidenceReal G)⁻¹ *ᵥ (ωp - loopIncidenceReal G *ᵥ ωw) := by
      have hmul :
          treeIncidenceReal G *ᵥ (fun v₀ : Fin n ↦ matsubaraFreq (Llen α) (sol w v₀)) =
            ωp - loopIncidenceReal G *ᵥ ωw := by
        ext v
        have hv : ((np α v : ℤ) : ℝ) =
            ((∑ ℓ : Fin L, incidenceMatrix G v.castSucc (Fin.castAdd n ℓ) * w ℓ : ℤ) : ℝ) +
              ((∑ v₀ : Fin n,
                incidenceMatrix G v.castSucc (Fin.natAdd L v₀) * sol w v₀ : ℤ) : ℝ) := by
          exact_mod_cast hsol_spec w v
        push_cast at hv
        simp only [Matrix.mulVec, dotProduct, treeIncidenceReal_apply, treeIncidence_apply,
          loopIncidenceReal_apply, Pi.sub_apply, ωp, ωw, matsubaraFreq_def, hv, mul_add,
          Finset.mul_sum]
        have h1 :
            (∑ ℓ : Fin L, (incidenceMatrix G v.castSucc (Fin.castAdd n ℓ) : ℝ) *
                (2 * Real.pi / Llen α * (w ℓ : ℝ))) =
              ∑ ℓ : Fin L, 2 * Real.pi / Llen α *
                ((incidenceMatrix G v.castSucc (Fin.castAdd n ℓ) : ℝ) * (w ℓ : ℝ)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        have h2 :
            (∑ v₀ : Fin n, (incidenceMatrix G v.castSucc (Fin.natAdd L v₀) : ℝ) *
                (2 * Real.pi / Llen α * (sol w v₀ : ℝ))) =
              ∑ v₀ : Fin n, 2 * Real.pi / Llen α *
                ((incidenceMatrix G v.castSucc (Fin.natAdd L v₀) : ℝ) * (sol w v₀ : ℝ)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h1, h2]
        ring
      have hinv := congrArg ((treeIncidenceReal G)⁻¹ *ᵥ ·) hmul
      rwa [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (Ne.isUnit (treeIncidenceReal_det_ne_zero G hT)),
        Matrix.one_mulVec] at hinv
    have hexp_split :
        - (∑ i : Fin (L + n), u i * (matsubaraFreq (Llen α) (splitModesEquiv n L (ι w) i)) ^ 2) =
          - ((∑ ℓ : Fin L, u (Fin.castAdd n ℓ) * (ωw ℓ) ^ 2) +
              ∑ v₀ : Fin n, u (Fin.natAdd L v₀) *
                ((treeIncidenceReal G)⁻¹ *ᵥ (ωp - loopIncidenceReal G *ᵥ ωw)) v₀ ^ 2) := by
      rw [Fin.sum_univ_add]
      congr 1
      congr 1
      · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        simp [ι, splitModesEquiv, ωw]
      · refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
        simp only [ι, splitModesEquiv, Equiv.coe_fn_mk, Fin.addCases_right]
        rw [congrFun hsol_real v₀]
    rw [hexp_split, quadForm_loopMatrix_sub_eq G hu_pos ωp ωw, add_comm, Real.exp_add]
    congr 2
    have hdiff :
        ωw - (loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u ωp =
          (2 * Real.pi / Llen α) •
            fun ℓ ↦ (w ℓ : ℝ) -
              ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np α v : ℝ))) ℓ := by
      have hωp : ωp = (2 * Real.pi / Llen α) • fun v ↦ (np α v : ℝ) := by
        ext v; simp [ωp]
      rw [hωp, loopLinearVec_smul_q, Matrix.mulVec_smul]
      ext ℓ
      simp only [ωw, matsubaraFreq_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hdiff, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  simp_rw [hterm_eval, mul_assoc]
  rw [tsum_mul_left]
  simp_rw [tsum_mul_right]
  rw [pow_add]
  have hLn_ne : (Llen α) ^ n ≠ 0 := pow_ne_zero n hLα.ne'
  dsimp only [ωp]
  field_simp [hLn_ne, pow_ne_zero L hLα.ne']

/-- Amplitude-level Kronecker-delta loop elimination: `withDeltasAmplitude = compactifiedAmplitude`
when `IsTrailingSpanningTree G` and `∀ α, 0 < Llen α`. -/
theorem withDeltasAmplitude_eq_compactifiedAmplitude (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    (mass : Fin (L + n) → ℝ) {Llen : Fin d → ℝ}
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (hLlen : ∀ α, 0 < Llen α) :
    withDeltasAmplitude Dnc C_G G mass Llen p np =
      compactifiedAmplitude Dnc C_G G mass Llen p np := by
  rw [withDeltasAmplitude_def, compactifiedAmplitude_def]
  exact setIntegral_congr_fun (measurableSet_posOrthant (L + n)) fun u hu ↦
    withDeltasIntegrand_eq_compactifiedIntegrand Dnc C_G G hT mass p np hLlen hu

/-- Todorov Schur-complement simplification of `compactifiedIntegrand` combining non-compact and
compactified external momenta into `symanzikV G u (fullExternalMomentum Llen p np)`. -/
theorem compactifiedIntegrand_eq_simplified (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    (mass : Fin (L + n) → ℝ) (Llen : Fin d → ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    {u : Fin (L + n) → ℝ} (hu : u ∈ posOrthant (L + n)) :
    compactifiedIntegrand Dnc C_G G mass Llen p np u =
      compactifiedSimplifiedIntegrand Dnc C_G G mass Llen p np u := by
  have hu_pos : ∀ i, 0 < u i := mem_posOrthant.mp hu
  rw [compactifiedIntegrand_def, compactifiedSimplifiedIntegrand_def]
  have hschur : ∀ α : Fin d,
      - treeQuadForm G u (fun v ↦ matsubaraFreq (Llen α) (np α v)) +
        dotProduct (loopLinearVec G u (fun v ↦ matsubaraFreq (Llen α) (np α v)))
          ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ matsubaraFreq (Llen α) (np α v))) =
        - (symanzikV G u (fun v ↦ matsubaraFreq (Llen α) (np α v)) / symanzikU G u) := by
    intro α
    linarith [symanzikV_div_symanzikU_eq_schur G hT hu_pos
      (fun v ↦ matsubaraFreq (Llen α) (np α v))]
  simp_rw [hschur]
  have hprod :
      (∏ α : Fin d,
          (1 / (Llen α) ^ L) *
            Real.exp (- (symanzikV G u (fun v ↦ matsubaraFreq (Llen α) (np α v)) / symanzikU G u)) *
            ∑' w : Fin L → ℤ,
              Real.exp (- (4 * Real.pi ^ 2 / (Llen α) ^ 2) *
                dotProduct
                  (fun ℓ ↦ (w ℓ : ℝ) -
                    ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np α v : ℝ))) ℓ)
                  (loopMatrix G u *ᵥ
                    fun ℓ ↦ (w ℓ : ℝ) -
                      ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np α v : ℝ))) ℓ))) =
        (∏ α : Fin d,
            Real.exp (- (symanzikV G u (fun v ↦ matsubaraFreq (Llen α) (np α v)) /
              symanzikU G u))) *
          ∏ α : Fin d,
            ((1 / (Llen α) ^ L) *
              ∑' w : Fin L → ℤ,
                Real.exp (- (4 * Real.pi ^ 2 / (Llen α) ^ 2) *
                  dotProduct
                    (fun ℓ ↦ (w ℓ : ℝ) -
                      ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np α v : ℝ))) ℓ)
                    (loopMatrix G u *ᵥ
                      fun ℓ ↦ (w ℓ : ℝ) -
                        ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np α v : ℝ))) ℓ))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun α _ ↦ by ring
  rw [hprod, ← Real.exp_sum, ← mul_assoc]
  congr 1
  rw [mul_assoc, div_mul_eq_mul_div, ← Real.exp_add, symanzikV_fullExternalMomentum]
  congr 2
  congr 1
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, add_div]
  ring

/-- Amplitude-level Todorov simplification:
`compactifiedAmplitude = compactifiedSimplifiedAmplitude` when `IsTrailingSpanningTree G`. -/
theorem compactifiedAmplitude_eq_simplified (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    (mass : Fin (L + n) → ℝ) (Llen : Fin d → ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ) :
    compactifiedAmplitude Dnc C_G G mass Llen p np =
      compactifiedSimplifiedAmplitude Dnc C_G G mass Llen p np := by
  rw [compactifiedAmplitude_def, compactifiedSimplifiedAmplitude_def]
  exact setIntegral_congr_fun (measurableSet_posOrthant (L + n)) fun u hu ↦
    compactifiedIntegrand_eq_simplified Dnc C_G G hT mass Llen p np hu

/-- Transitive equality `withDeltasAmplitude = compactifiedSimplifiedAmplitude` when
`IsTrailingSpanningTree G` and `∀ α, 0 < Llen α`. -/
theorem withDeltasAmplitude_eq_simplified (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    (mass : Fin (L + n) → ℝ) {Llen : Fin d → ℝ}
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (hLlen : ∀ α, 0 < Llen α) :
    withDeltasAmplitude Dnc C_G G mass Llen p np =
      compactifiedSimplifiedAmplitude Dnc C_G G mass Llen p np :=
  (withDeltasAmplitude_eq_compactifiedAmplitude Dnc C_G G hT mass p np hLlen).trans
    (compactifiedAmplitude_eq_simplified Dnc C_G G hT mass Llen p np)

/-- For any connected Feynman multigraph `G` and positive compactification lengths `Llen`, there
exists an internal-edge relabeling `σ` placing a spanning tree in the trailing `n` edges and
identifying `withDeltasAmplitude` with `compactifiedSimplifiedAmplitude` of the relabeled graph. -/
theorem exists_relabelEdges_withDeltasAmplitude_eq_simplified (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (hconn : (spanningTreeFinset G).Nonempty) (mass : Fin (L + n) → ℝ) {Llen : Fin d → ℝ}
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (hLlen : ∀ α, 0 < Llen α) :
    ∃ σ : Fin (L + n) ≃ Fin (L + n),
      IsTrailingSpanningTree (relabelEdges σ G) ∧
        withDeltasAmplitude Dnc C_G G mass Llen p np =
          compactifiedSimplifiedAmplitude Dnc C_G (relabelEdges σ G) (mass ∘ σ) Llen p np := by
  obtain ⟨σ, hT⟩ := exists_relabelEdges_isTrailingSpanningTree G hconn
  refine ⟨σ, hT, ?_⟩
  rw [← withDeltasAmplitude_relabelEdges Dnc C_G σ G mass Llen p np]
  exact withDeltasAmplitude_eq_simplified Dnc C_G (relabelEdges σ G) hT (mass ∘ σ) p np hLlen

end Papers.arxiv_2105_14425

end
