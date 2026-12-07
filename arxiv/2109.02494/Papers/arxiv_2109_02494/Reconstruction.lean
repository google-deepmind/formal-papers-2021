module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Stable Gabor
   phase retrieval in Gaussian shift-invariant spaces via biorthogonality", arXiv:2109.02494v4,
   https://arxiv.org/abs/2109.02494, DOI: https://doi.org/10.1007/s00365-023-09629-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02494.JacobiTheta

/-!
# Uniqueness and Explicit Reconstruction from Spectrogram Measurements

Formalization of Section 3.1 (`sec:uaer`) of Grohs–Liehr (*Constr. Approx.* 59 (2024), 61–111,
`arXiv:2109.02494v4`):

- **Proposition 3.1** (`prop:tensorproduct_properties`): local and global recovery of a signal
  $f : \mathbb{R} \to \mathbb{C}$ up to unimodular phase from its tensor product
  $f_\omega(t) = f(t - \omega)\overline{f(t)}$, including multi-point phase synchronization
  (`localTensorRec`, `tensorSyncPhase`, `tensorSyncPhasePrefix`, `prop_tensorproduct_part4`).
- **Proposition 3.3** (`prop:invariance_tensor_product`): invariance of Gaussian shift-invariant
  spaces $V_\beta^\infty(\varphi^\sigma)$ under the tensor-product map $f \mapsto f_\omega \in
  V_{\beta/2}^\infty(\varphi^\sigma_\omega)$.
- **Proposition 3.4** (`prop:fourier_identity`): Fourier–Plancherel identity connecting the
  spectrogram slice $t \mapsto |\mathcal{V}_g f(x, t)|^2$ to the inner product
  $\langle f_\omega, T_x g_\omega \rangle$.
- **Corollary 3.5** (`cor:tp_expansion`): biorthogonal expansion of $f_\omega$ from spectrogram
  measurements on $\frac{\beta}{2}\mathbb{Z} \times \mathbb{R}$ and global phase uniqueness.
- **Theorem 3.6** (`thm:explicit_reconstruction`): explicit reconstruction formula for
  $f(p + \omega)$ and $f_0(p)$ from spectrogram measurements on $\frac{\beta}{2}\mathbb{Z}
  \times \mathbb{R}$.

## Verified source discrepancies
- **Proposition 3.1 (Part 2)**: the source statement assumes agreement on the half-segment
  $D^r = \{(p + \omega, \omega) : 0 \le \omega \le r\}$ and concludes agreement up to phase for
  all $|\omega| \le r$; this holds on $[p, p + r]$ (`prop_tensorproduct_part2_pos`) and holds on
  $[p - r, p + r]$ when agreement holds on $[-r, r]$ (`prop_tensorproduct_part2_symm`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex Filter Set InnerProductSpace
open scoped ENNReal FourierTransform ComplexConjugate Real Topology

namespace Papers.arxiv_2109_02494

/-! ### 1. Tensor Product Inversion and Phase Synchronization (`prop:tensorproduct_properties`) -/

private lemma ofReal_norm_sq_ne_zero {z : ℂ} (hz : z ≠ 0) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))

private lemma mul_star_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma cpow_neg_half_ofReal_norm_sq {z : ℂ} (hz : z ≠ 0) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) = (((‖z‖ : ℝ)⁻¹ : ℝ) : ℂ) := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (sq_nonneg ‖z‖)]
  congr 1
  rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hpos.le,
    show (2 : ℕ) * -(1 / 2 : ℝ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]

/-- Algebraic tensor-product inversion: if $f_0(p) \neq 0$, then for every $\omega$,
$f(p + \omega) = \frac{f(p)}{|f(p)|^2} \overline{f_\omega(p + \omega)}$. -/
theorem prop_tensorproduct_part1_alg (f : ℝ → ℂ) {p : ℝ} (hp : tensorProd f 0 p ≠ 0) (ω : ℝ) :
    f (p + ω) = (f p / ((‖f p‖ ^ 2 : ℝ) : ℂ)) * star (tensorProd f ω (p + ω)) := by
  rw [tensorProd_zero] at hp
  rw [tensorProd_apply, add_sub_cancel_right, star_mul', star_star]
  calc f (p + ω)
      = (((‖f p‖ ^ 2 : ℝ) : ℂ) / ((‖f p‖ ^ 2 : ℝ) : ℂ)) * f (p + ω) := by
          rw [div_self hp, one_mul]
    _ = ((f p * star (f p)) / ((‖f p‖ ^ 2 : ℝ) : ℂ)) * f (p + ω) := by
          rw [mul_star_eq_ofReal_norm_sq]
    _ = (f p / ((‖f p‖ ^ 2 : ℝ) : ℂ)) * (star (f p) * f (p + ω)) := by ring

/-- Local tensor-product inversion using the principal square root: if $f_0(p) \neq 0$, then for
every $\omega \in \mathbb{R}$,
$f(p + \omega) = \tau f_0(p)^{-1/2} \overline{f_\omega(p + \omega)}$ with
$\tau = f(p) / |f(p)|$. -/
theorem prop_tensorproduct_part1 (f : ℝ → ℂ) {p : ℝ} (hp : tensorProd f 0 p ≠ 0) (ω : ℝ) :
    f (p + ω) =
      (f p / (‖f p‖ : ℂ)) * ((tensorProd f 0 p) ^ (-(1 / 2 : ℂ))) *
        star (tensorProd f ω (p + ω)) := by
  have hp0 := hp
  rw [tensorProd_zero] at hp0
  have hfp : f p ≠ 0 := by intro h0; apply hp0; simp [h0]
  rw [prop_tensorproduct_part1_alg f hp ω, tensorProd_zero, cpow_neg_half_ofReal_norm_sq hfp]
  congr 1
  rw [Complex.ofReal_pow, Complex.ofReal_inv, sq]
  have hn : (‖f p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hfp)
  field_simp [hn]

private lemma sameUpToPhaseOn_of_tensorProd {f h : ℝ → ℂ} {p : ℝ} {S : Set ℝ}
    (hp : tensorProd f 0 p ≠ 0) (hpS : p ∈ S)
    (hagree : ∀ t ∈ S, tensorProd h (t - p) t = tensorProd f (t - p) t) :
    SameUpToPhaseOn S f h := by
  have h0 : tensorProd h 0 p = tensorProd f 0 p := by
    simpa only [sub_self] using hagree p hpS
  have hhp : tensorProd h 0 p ≠ 0 := h0.symm ▸ hp
  have hp0 := hp
  rw [tensorProd_zero] at hp0
  have hfp : f p ≠ 0 := by intro hzero; apply hp0; simp [hzero]
  have hnorm_sq : ‖h p‖ ^ 2 = ‖f p‖ ^ 2 := by
    have h1 := h0; rw [tensorProd_zero, tensorProd_zero] at h1
    exact Complex.ofReal_injective h1
  have hnorm_eq : ‖h p‖ = ‖f p‖ := by nlinarith [norm_nonneg (h p), norm_nonneg (f p)]
  have hhp_ne : h p ≠ 0 := norm_ne_zero_iff.mp (hnorm_eq.symm ▸ norm_ne_zero_iff.mpr hfp)
  let τ : ℂ := (f p / (‖f p‖ : ℂ)) * star (h p / (‖h p‖ : ℂ))
  have hτ_norm : ‖τ‖ = 1 := by
    dsimp only [τ]
    rw [norm_mul, norm_star, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hfp), div_self (norm_ne_zero_iff.mpr hhp_ne), mul_one]
  refine ⟨τ, hτ_norm, fun t ht ↦ ?_⟩
  have htp : p + (t - p) = t := add_sub_cancel p t
  have hf_eq := prop_tensorproduct_part1_alg f hp (t - p)
  have hh_eq := prop_tensorproduct_part1_alg h hhp (t - p)
  rw [htp] at hf_eq hh_eq
  rw [hf_eq, hh_eq, hagree t ht]
  have hconj_h : star (h p / (‖h p‖ : ℂ)) = star (h p) / (‖h p‖ : ℂ) := by
    rw [div_eq_mul_inv, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal,
      div_eq_mul_inv]
  have hmul_h : star (h p) * h p = ((‖h p‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, mul_star_eq_ofReal_norm_sq]
  dsimp only [τ]
  rw [hconj_h]
  calc f p / ((‖f p‖ ^ 2 : ℝ) : ℂ) * star (tensorProd f (t - p) t)
      = (f p / ((‖f p‖ : ℂ) * (‖h p‖ : ℂ))) * (((‖h p‖ ^ 2 : ℝ) : ℂ) / ((‖h p‖ ^ 2 : ℝ) : ℂ)) *
          star (tensorProd f (t - p) t) := by
        rw [div_self (ofReal_norm_sq_ne_zero hhp_ne), mul_one, ← hnorm_eq,
          ← Complex.ofReal_mul, sq]
    _ = (f p / ((‖f p‖ : ℂ) * (‖h p‖ : ℂ))) * ((star (h p) * h p) / ((‖h p‖ ^ 2 : ℝ) : ℂ)) *
          star (tensorProd f (t - p) t) := by rw [hmul_h]
    _ = f p / (‖f p‖ : ℂ) * (star (h p) / (‖h p‖ : ℂ)) *
          (h p / ((‖h p‖ ^ 2 : ℝ) : ℂ) * star (tensorProd f (t - p) t)) := by ring

/-- Positive-ray tensor-product uniqueness: if $f_0(p) \neq 0$ and $h_\omega(p + \omega) =
$f_\omega(p + \omega)$ for all $\omega \in [0, r]$ ($r \ge 0$), then $f$ and $h$ agree up to a
unimodular constant on $[p, p + r]$. -/
theorem prop_tensorproduct_part2_pos {f h : ℝ → ℂ} {p r : ℝ} (hp : tensorProd f 0 p ≠ 0)
    (hr : 0 ≤ r) (hagree : ∀ ω ∈ Set.Icc 0 r, tensorProd h ω (p + ω) = tensorProd f ω (p + ω)) :
    SameUpToPhaseOn (Set.Icc p (p + r)) f h :=
  sameUpToPhaseOn_of_tensorProd hp ⟨le_rfl, by linarith⟩ fun t ht ↦ by
    simpa only [add_sub_cancel] using hagree (t - p) ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩

/-- Symmetric-interval tensor-product uniqueness: if $f_0(p) \neq 0$ and $h_\omega(p + \omega) =
$f_\omega(p + \omega)$ for all $\omega \in [-r, r]$ ($r \ge 0$), then $f$ and $h$ agree up to a
unimodular constant on $[p - r, p + r]$. -/
theorem prop_tensorproduct_part2_symm {f h : ℝ → ℂ} {p r : ℝ} (hp : tensorProd f 0 p ≠ 0)
    (hr : 0 ≤ r) (hagree : ∀ ω ∈ Set.Icc (-r) r, tensorProd h ω (p + ω) = tensorProd f ω (p + ω)) :
    SameUpToPhaseOn (Set.Icc (p - r) (p + r)) f h :=
  sameUpToPhaseOn_of_tensorProd hp ⟨by linarith, by linarith⟩ fun t ht ↦ by
    simpa only [add_sub_cancel] using
      hagree (t - p) ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Global tensor-product uniqueness: if $f_\omega(t) = h_\omega(t)$ for all
$\omega, t \in \mathbb{R}$, then $f$ and $h$ agree up to a global unimodular constant on
$\mathbb{R}$. -/
theorem prop_tensorproduct_part3 {f h : ℝ → ℂ}
    (hagree : ∀ ω t : ℝ, tensorProd f ω t = tensorProd h ω t) : SameUpToPhase f h := by
  by_cases hf_ex : ∃ p : ℝ, f p ≠ 0
  · obtain ⟨p, hfp⟩ := hf_ex
    have hp : tensorProd f 0 p ≠ 0 := by
      rw [tensorProd_zero]; exact ofReal_norm_sq_ne_zero hfp
    obtain ⟨τ, hτ, hmem⟩ :=
      sameUpToPhaseOn_of_tensorProd (S := Set.univ) hp trivial fun t _ ↦ (hagree (t - p) t).symm
    exact ⟨τ, hτ, fun t ↦ hmem t trivial⟩
  · have hf0 : ∀ p : ℝ, f p = 0 := fun p ↦ Classical.not_not.mp fun hp ↦ hf_ex ⟨p, hp⟩
    refine ⟨1, norm_one, fun t ↦ ?_⟩
    have hh0 : h t = 0 := by
      have h0 := hagree 0 t
      rw [tensorProd_zero, tensorProd_zero, hf0 t] at h0
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Complex.ofReal_zero] at h0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_injective h0.symm))
    rw [hf0 t, hh0, mul_zero]

/-- Local tensor-product reconstruction $L_j(\omega) = F(p_j, 0)^{-1/2} \overline{F(p_j + \omega,
\omega)}$ around node $p_j$. -/
def localTensorRec (f : ℝ → ℂ) (pj ω : ℝ) : ℂ :=
  (((‖f pj‖ : ℝ)⁻¹ : ℝ) : ℂ) * star (tensorProd f ω (pj + ω))

theorem localTensorRec_def (f : ℝ → ℂ) (pj ω : ℝ) :
    localTensorRec f pj ω = (((‖f pj‖ : ℝ)⁻¹ : ℝ) : ℂ) * star (tensorProd f ω (pj + ω)) := rfl

/-- Synchronization phase $\nu_j = L_j(p_{j+1} - p_j) / |L_j(p_{j+1} - p_j)|$ ($0$-based index
$j < J - 1$) matching adjacent local reconstructions. -/
def tensorSyncPhase {J : ℕ} (f : ℝ → ℂ) (p : Fin J → ℝ) (j : ℕ) : ℂ :=
  if hj : j + 1 < J then
    let v := localTensorRec f (p ⟨j, by omega⟩) (p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩)
    v / (‖v‖ : ℂ)
  else 1

theorem tensorSyncPhase_def {J : ℕ} (f : ℝ → ℂ) (p : Fin J → ℝ) (j : ℕ) :
    tensorSyncPhase f p j =
      if hj : j + 1 < J then
        let v := localTensorRec f (p ⟨j, by omega⟩) (p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩)
        v / (‖v‖ : ℂ)
      else 1 := rfl

/-- Accumulated synchronization phase product $\nu_0 \cdots \nu_{j-1}$ matching
$\nu_1 \cdots \nu_{j-1}$ in $1$-based indexing (`tensorSyncPhasePrefix f p j = ∏ i < j, ν_i`). -/
def tensorSyncPhasePrefix {J : ℕ} (f : ℝ → ℂ) (p : Fin J → ℝ) (j : ℕ) : ℂ :=
  ∏ i ∈ Finset.range j, tensorSyncPhase f p i

theorem tensorSyncPhasePrefix_def {J : ℕ} (f : ℝ → ℂ) (p : Fin J → ℝ) (j : ℕ) :
    tensorSyncPhasePrefix f p j = ∏ i ∈ Finset.range j, tensorSyncPhase f p i := rfl

private lemma localTensorRec_eq (f : ℝ → ℂ) (pj ω : ℝ) :
    localTensorRec f pj ω = (star (f pj) / (‖f pj‖ : ℂ)) * f (pj + ω) := by
  rw [localTensorRec_def, tensorProd_apply, add_sub_cancel_right, star_mul', star_star,
    Complex.ofReal_inv, div_eq_mul_inv]
  ring

private lemma tensorSyncPhase_eq {J : ℕ} {f : ℝ → ℂ} {p : Fin J → ℝ}
    (hnonvan : ∀ j : Fin J, f (p j) ≠ 0) {j : ℕ} (hj : j + 1 < J) :
    tensorSyncPhase f p j =
      (star (f (p ⟨j, by omega⟩)) / (‖f (p ⟨j, by omega⟩)‖ : ℂ)) *
        (f (p ⟨j + 1, hj⟩) / (‖f (p ⟨j + 1, hj⟩)‖ : ℂ)) := by
  rw [tensorSyncPhase_def, dite_eq_left hj]
  dsimp only
  have h1 := hnonvan ⟨j, by omega⟩
  have hv : localTensorRec f (p ⟨j, by omega⟩) (p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩) =
      (star (f (p ⟨j, by omega⟩)) / (‖f (p ⟨j, by omega⟩)‖ : ℂ)) * f (p ⟨j + 1, hj⟩) := by
    rw [localTensorRec_eq, add_sub_cancel]
  have hv_norm : ‖(star (f (p ⟨j, by omega⟩)) / (‖f (p ⟨j, by omega⟩)‖ : ℂ)) *
      f (p ⟨j + 1, hj⟩)‖ = ‖f (p ⟨j + 1, hj⟩)‖ := by
    rw [norm_mul, norm_div, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h1), one_mul]
  rw [hv, hv_norm]
  ring

private lemma tensorSyncPhasePrefix_eq {J : ℕ} (hJ : 0 < J) {f : ℝ → ℂ} {p : Fin J → ℝ}
    (hnonvan : ∀ j : Fin J, f (p j) ≠ 0) {j : ℕ} (hj : j < J) :
    tensorSyncPhasePrefix f p j =
      (star (f (p ⟨0, hJ⟩)) / (‖f (p ⟨0, hJ⟩)‖ : ℂ)) *
        (f (p ⟨j, hj⟩) / (‖f (p ⟨j, hj⟩)‖ : ℂ)) := by
  induction j with
  | zero =>
    rw [tensorSyncPhasePrefix_def, Finset.range_zero, Finset.prod_empty]
    have h0 := hnonvan ⟨0, hJ⟩
    have hn0 : (‖f (p ⟨0, hJ⟩)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
    have hmul : star (f (p ⟨0, hJ⟩)) * f (p ⟨0, hJ⟩) = ((‖f (p ⟨0, hJ⟩)‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, mul_star_eq_ofReal_norm_sq]
    rw [div_mul_div_comm, hmul, sq, Complex.ofReal_mul, div_self (mul_ne_zero hn0 hn0)]
  | succ k ih =>
    rw [tensorSyncPhasePrefix_def, Finset.prod_range_succ, ← tensorSyncPhasePrefix_def,
      ih (by omega), tensorSyncPhase_eq hnonvan hj]
    have hk := hnonvan ⟨k, by omega⟩
    have hnk : (‖f (p ⟨k, by omega⟩)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
    have hmul : f (p ⟨k, by omega⟩) * star (f (p ⟨k, by omega⟩)) =
        ((‖f (p ⟨k, by omega⟩)‖ ^ 2 : ℝ) : ℂ) := mul_star_eq_ofReal_norm_sq _
    calc ((star (f (p ⟨0, hJ⟩)) / (‖f (p ⟨0, hJ⟩)‖ : ℂ)) *
            (f (p ⟨k, by omega⟩) / (‖f (p ⟨k, by omega⟩)‖ : ℂ))) *
          ((star (f (p ⟨k, by omega⟩)) / (‖f (p ⟨k, by omega⟩)‖ : ℂ)) *
            (f (p ⟨k + 1, hj⟩) / (‖f (p ⟨k + 1, hj⟩)‖ : ℂ)))
        = (star (f (p ⟨0, hJ⟩)) / (‖f (p ⟨0, hJ⟩)‖ : ℂ)) *
            ((f (p ⟨k, by omega⟩) * star (f (p ⟨k, by omega⟩))) /
              ((‖f (p ⟨k, by omega⟩)‖ : ℂ) * (‖f (p ⟨k, by omega⟩)‖ : ℂ))) *
            (f (p ⟨k + 1, hj⟩) / (‖f (p ⟨k + 1, hj⟩)‖ : ℂ)) := by ring
      _ = (star (f (p ⟨0, hJ⟩)) / (‖f (p ⟨0, hJ⟩)‖ : ℂ)) * 1 *
            (f (p ⟨k + 1, hj⟩) / (‖f (p ⟨k + 1, hj⟩)‖ : ℂ)) := by
          rw [hmul, sq, Complex.ofReal_mul, div_self (mul_ne_zero hnk hnk)]
      _ = _ := by ring

/-- Multi-point phase-synchronized tensor-product reconstruction: given $J \ge 2$ points
$p_0 < p_1 < \dots < p_{J-1}$ with $f(p_j) \neq 0$, there exists a global unimodular constant
$\tau \in \mathbb{T}$ such that on every subinterval $[p_j, p_{j+1}]$,
$f(t) = \tau (\nu_0 \cdots \nu_{j-1}) L_j(t - p_j)$, with unique subinterval assignment on
$[p_0, p_{J-1})$. -/
theorem prop_tensorproduct_part4 {J : ℕ} (hJ : 2 ≤ J) {f : ℝ → ℂ} {p : Fin J → ℝ}
    (hp_mono : StrictMono p) (hnonvan : ∀ j : Fin J, f (p j) ≠ 0) :
    ∃ τ : ℂ, ‖τ‖ = 1 ∧
      (∀ (j : Fin J) (hj : j.1 + 1 < J) {t : ℝ}, t ∈ Set.Icc (p j) (p ⟨j.1 + 1, hj⟩) →
        f t = τ * tensorSyncPhasePrefix f p j.1 * localTensorRec f (p j) (t - p j)) ∧
      (∀ t ∈ Set.Ico (p ⟨0, by omega⟩) (p ⟨J - 1, by omega⟩),
        ∃! j : Fin J, ∃ hj : j.1 + 1 < J,
          t ∈ Set.Ico (p j) (p ⟨j.1 + 1, hj⟩) ∧
          f t = τ * tensorSyncPhasePrefix f p j.1 * localTensorRec f (p j) (t - p j)) := by
  have hJ0 : 0 < J := by omega
  have h0 := hnonvan ⟨0, hJ0⟩
  let τ : ℂ := f (p ⟨0, hJ0⟩) / (‖f (p ⟨0, hJ0⟩)‖ : ℂ)
  have hτ_norm : ‖τ‖ = 1 := by
    dsimp only [τ]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h0)]
  have hrec : ∀ (j : Fin J) (hj : j.1 + 1 < J) {t : ℝ}, t ∈ Set.Icc (p j) (p ⟨j.1 + 1, hj⟩) →
      f t = τ * tensorSyncPhasePrefix f p j.1 * localTensorRec f (p j) (t - p j) := by
    intro j _ t _
    have hfj := hnonvan j
    have hnj : (‖f (p j)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hfj)
    have hmul : f (p j) * star (f (p j)) = ((‖f (p j)‖ ^ 2 : ℝ) : ℂ) :=
      mul_star_eq_ofReal_norm_sq _
    have hfin : (⟨j.1, j.2⟩ : Fin J) = j := Fin.eta j j.2
    rw [tensorSyncPhasePrefix_eq hJ0 hnonvan j.2, hfin, localTensorRec_eq, add_sub_cancel]
    dsimp only [τ]
    have hpref : (f (p ⟨0, hJ0⟩) / (‖f (p ⟨0, hJ0⟩)‖ : ℂ)) *
        (star (f (p ⟨0, hJ0⟩)) / (‖f (p ⟨0, hJ0⟩)‖ : ℂ)) = 1 := by
      have hn0 : (‖f (p ⟨0, hJ0⟩)‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [div_mul_div_comm, mul_star_eq_ofReal_norm_sq, sq, Complex.ofReal_mul,
        div_self (mul_ne_zero hn0 hn0)]
    symm
    calc (f (p ⟨0, hJ0⟩) / (‖f (p ⟨0, hJ0⟩)‖ : ℂ)) *
          ((star (f (p ⟨0, hJ0⟩)) / (‖f (p ⟨0, hJ0⟩)‖ : ℂ)) *
            (f (p j) / (‖f (p j)‖ : ℂ))) *
          ((star (f (p j)) / (‖f (p j)‖ : ℂ)) * f t)
        = ((f (p ⟨0, hJ0⟩) / (‖f (p ⟨0, hJ0⟩)‖ : ℂ)) *
            (star (f (p ⟨0, hJ0⟩)) / (‖f (p ⟨0, hJ0⟩)‖ : ℂ))) *
            ((f (p j) * star (f (p j))) / ((‖f (p j)‖ : ℂ) * (‖f (p j)‖ : ℂ))) * f t := by
          ring
      _ = 1 * 1 * f t := by
          rw [hpref, hmul, sq, Complex.ofReal_mul, div_self (mul_ne_zero hnj hnj)]
      _ = f t := by ring
  refine ⟨τ, hτ_norm, hrec, fun t ht ↦ ?_⟩
  let S : Finset (Fin J) := Finset.univ.filter fun j : Fin J ↦ j.1 + 1 < J ∧ p j ≤ t
  have hS0 : (⟨0, hJ0⟩ : Fin J) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by dsimp; omega), ht.1⟩
  let j₀ : Fin J := S.max' ⟨_, hS0⟩
  have hj₀_mem := Finset.mem_filter.mp (S.max'_mem ⟨_, hS0⟩)
  have hj₀ : j₀.1 + 1 < J := hj₀_mem.2.1
  have hlt_next : t < p ⟨j₀.1 + 1, hj₀⟩ := by
    by_cases hlast : j₀.1 + 1 = J - 1
    · have hfin : (⟨j₀.1 + 1, hj₀⟩ : Fin J) = ⟨J - 1, by omega⟩ := Fin.ext hlast
      simpa only [hfin] using ht.2
    · by_contra hle
      push Not at hle
      have hsucc : (⟨j₀.1 + 1, hj₀⟩ : Fin J) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by dsimp; omega), hle⟩
      have hmax := Finset.le_max' S _ hsucc
      exact absurd (Fin.le_def.mp hmax) (by dsimp; omega)
  have ht_Ico : t ∈ Set.Ico (p j₀) (p ⟨j₀.1 + 1, hj₀⟩) := ⟨hj₀_mem.2.2, hlt_next⟩
  refine ⟨j₀, ⟨hj₀, ht_Ico, hrec j₀ hj₀ ⟨ht_Ico.1, ht_Ico.2.le⟩⟩, ?_⟩
  rintro j' ⟨hj', ht', _⟩
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : p ⟨j'.1 + 1, hj'⟩ ≤ p j₀ := hp_mono.monotone (Fin.le_def.mpr (by dsimp; omega))
    linarith [ht'.2, hj₀_mem.2.2]
  · have hle : p ⟨j₀.1 + 1, hj₀⟩ ≤ p j' := hp_mono.monotone (Fin.le_def.mpr (by dsimp; omega))
    linarith [hlt_next, ht'.1]

/-! ### 2. Invariance of $V_\beta^\infty(\varphi^\sigma)$ Under Tensor Products
(`prop:invariance_tensor_product`) -/

private lemma gaussianPhi_shift_mul_star_shift {σ : ℝ} (hσ : σ ≠ 0) (β ω t : ℝ) (n k : ℤ) :
    gaussianPhi σ (t - ω - β * n) * star (gaussianPhi σ (t - β * k)) =
      ((Real.exp (-(β * ((n : ℝ) - (k : ℝ)) + ω) ^ 2 / (4 * σ ^ 2)) *
        Real.exp (ω ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
        tensorProd (gaussianPhi σ) ω (t - β / 2 * ((n + k : ℤ) : ℝ)) := by
  rw [star_gaussianPhi,
    show t - ω - β * (n : ℝ) = t - (β * (n : ℝ) + ω) by ring,
    gaussianPhi_mul_shift hσ (β * (n : ℝ) + ω) (β * (k : ℝ)) t,
    tensorProd_gaussianPhi hσ ω (t - β / 2 * ((n + k : ℤ) : ℝ)),
    Gabor.translateFun_apply, Complex.ofReal_mul, mul_assoc, ← mul_assoc _ _ (gaussianPhi _ _),
    ← Complex.ofReal_mul, ← Real.exp_add,
    show ω ^ 2 / (4 * σ ^ 2) + -ω ^ 2 / (4 * σ ^ 2) = 0 by ring, Real.exp_zero,
    Complex.ofReal_one, one_mul]
  congr 1
  · congr 2; ring
  · congr 1; push_cast; ring

private lemma memWienerShiftSpace_gaussianPhi {σ : ℝ} (hσ : 0 < σ) :
    Gabor.MemWienerShiftSpace (gaussianPhi σ) :=
  Gabor.memWienerShiftSpace_of_exp_decay (continuous_gaussianPhi σ).aestronglyMeasurable
    zero_lt_one (Real.exp_pos (σ ^ 2 / 2)).le fun t ↦ by
      rw [norm_gaussianPhi, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      rw [neg_div]
      have hsq : 0 ≤ (|t| - σ ^ 2) ^ 2 / (2 * σ ^ 2) := div_nonneg (sq_nonneg _) (by positivity)
      have habs : |t| ^ 2 = t ^ 2 := sq_abs t
      have hdiff : σ ^ 2 / 2 + -1 * |t| - -(t ^ 2 / (2 * σ ^ 2)) =
          (|t| - σ ^ 2) ^ 2 / (2 * σ ^ 2) := by field_simp [hσ.ne']; linarith
      linarith

private lemma summable_gaussianPhi_shift_bound {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    (C₀ u : ℝ) :
    Summable fun n : ℤ ↦ C₀ * ‖gaussianPhi σ (u - β * n)‖ := by
  obtain ⟨_, _, hMφ⟩ := (memWienerShiftSpace_gaussianPhi hσ).summable_shift_scaled hβ
  have hcomp : ((fun k : ℤ ↦ ‖gaussianPhi σ (u + β * (k : ℝ))‖) ∘ Equiv.neg ℤ) =
      fun n : ℤ ↦ ‖gaussianPhi σ (u - β * (n : ℝ))‖ := by
    funext n; simp [Function.comp_apply, sub_eq_add_neg]
  have hs : Summable fun n : ℤ ↦ ‖gaussianPhi σ (u - β * (n : ℝ))‖ := by
    rw [← hcomp]; exact (Equiv.neg ℤ).summable_iff.mpr (hMφ u).1
  exact hs.mul_left C₀

/-- Tensor-product invariance of Gaussian shift-invariant spaces:
if $f \in V_\beta^\infty(\varphi^\sigma)$ ($\sigma, \beta > 0$), then for every $\omega$,
$f_\omega \in V_{\beta/2}^\infty(\varphi^\sigma_\omega)$. -/
theorem prop_invariance_tensor_product {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) {f : ℝ → ℂ}
    (hf : InShiftSpace ⊤ β (gaussianPhi σ) f) (ω : ℝ) :
    InShiftSpace ⊤ (β / 2) (tensorProd (gaussianPhi σ) ω) (tensorProd f ω) := by
  obtain ⟨c, hc_inf, hsum_f⟩ := hf
  obtain ⟨C_raw, hC_raw⟩ := hc_inf.bddAbove
  set C₀ : ℝ := max C_raw 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hc_bd : ∀ n : ℤ, ‖c n‖ ≤ C₀ := fun n ↦ le_max_of_le_left (hC_raw ⟨n, rfl⟩)
  let A : ℤ → ℤ → ℝ := fun n k ↦
    Real.exp (-(β * ((n : ℝ) - (k : ℝ)) + ω) ^ 2 / (4 * σ ^ 2)) * Real.exp (ω ^ 2 / (4 * σ ^ 2))
  let d : ℤ → ℂ := fun l ↦ ∑' n : ℤ, ((A n (l - n) : ℝ) : ℂ) * c n * star (c (l - n))
  have hA_nonneg : ∀ n k : ℤ, 0 ≤ A n k := fun n k ↦ by dsimp only [A]; positivity
  have hA_sum_bdd : ∃ M_A : ℝ, 0 ≤ M_A ∧ ∀ l : ℤ,
      Summable (fun n : ℤ ↦ A n (l - n)) ∧ (∑' n : ℤ, A n (l - n)) ≤ M_A := by
    have hσ2 : 0 < Real.sqrt 2 * σ := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ
    have hβ2 : 0 < 2 * β := mul_pos zero_lt_two hβ
    obtain ⟨M₀, hM₀, hM₀_spec⟩ := (memWienerShiftSpace_gaussianPhi hσ2).summable_shift_scaled hβ2
    refine ⟨Real.exp (ω ^ 2 / (4 * σ ^ 2)) * M₀, by positivity, fun l ↦ ?_⟩
    have hA_eq : ∀ n : ℤ, A n (l - n) =
        Real.exp (ω ^ 2 / (4 * σ ^ 2)) *
          ‖gaussianPhi (Real.sqrt 2 * σ) ((ω - β * (l : ℝ)) + (2 * β) * (n : ℝ))‖ := fun n ↦ by
      dsimp only [A]
      rw [norm_gaussianPhi, mul_comm, mul_pow, Real.sq_sqrt zero_le_two]
      congr 2; push_cast; field_simp [hσ.ne']; ring
    simp_rw [hA_eq]
    exact ⟨(hM₀_spec (ω - β * l)).1.mul_left _,
      tsum_mul_left.trans_le (mul_le_mul_of_nonneg_left (hM₀_spec (ω - β * l)).2 (by positivity))⟩
  obtain ⟨M_A, hM_A0, hM_A⟩ := hA_sum_bdd
  refine ⟨d, ?_, fun t ↦ ?_⟩
  · refine memℓp_infty ⟨C₀ ^ 2 * M_A, ?_⟩
    rintro _ ⟨l, rfl⟩
    have hmaj : Summable fun n : ℤ ↦ C₀ ^ 2 * A n (l - n) := (hM_A l).1.mul_left (C₀ ^ 2)
    have hle : ∀ n : ℤ, ‖((A n (l - n) : ℝ) : ℂ) * c n * star (c (l - n))‖ ≤
        C₀ ^ 2 * A n (l - n) := fun n ↦ by
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (hA_nonneg n (l - n))]
      calc A n (l - n) * ‖c n‖ * ‖c (l - n)‖
          ≤ A n (l - n) * C₀ * C₀ := by
            gcongr
            · exact hc_bd n
            · exact hc_bd (l - n)
        _ = C₀ ^ 2 * A n (l - n) := by ring
    exact (norm_tsum_le_tsum_norm (hmaj.of_norm_bounded hle).norm).trans
      (((hmaj.of_norm_bounded hle).norm.tsum_le_tsum hle hmaj).trans_eq
        (by rw [tsum_mul_left]) |>.trans (mul_le_mul_of_nonneg_left (hM_A l).2 (sq_nonneg C₀)))
  · let a : ℤ → ℂ := fun n ↦ c n * gaussianPhi σ (t - ω - β * n)
    let b : ℤ → ℂ := fun k ↦ star (c k * gaussianPhi σ (t - β * k))
    have ha_sum : HasSum a (f (t - ω)) := hsum_f (t - ω)
    have hb_sum : HasSum b (star (f t)) := (hsum_f t).star
    have ha_norm : Summable fun n : ℤ ↦ ‖a n‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ by
          dsimp only [a]; rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hc_bd n) (norm_nonneg _))
        (summable_gaussianPhi_shift_bound hσ hβ C₀ (t - ω))
    have hb_norm : Summable fun k : ℤ ↦ ‖b k‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ by
          dsimp only [b]; rw [norm_star, norm_mul]
          exact mul_le_mul_of_nonneg_right (hc_bd k) (norm_nonneg _))
        (summable_gaussianPhi_shift_bound hσ hβ C₀ t)
    have hprod_sum : HasSum (fun nk : ℤ × ℤ ↦ a nk.1 * b nk.2) (tensorProd f ω t) := by
      rw [tensorProd_apply]
      exact ha_sum.mul hb_sum (summable_mul_of_summable_norm ha_norm hb_norm)
    let e : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun ln ↦ (ln.2, ln.1 - ln.2)
        invFun := fun nk ↦ (nk.1 + nk.2, nk.1)
        left_inv := fun ⟨l, n⟩ ↦ by ext <;> simp
        right_inv := fun ⟨n, k⟩ ↦ by ext <;> simp }
    have hreidx : HasSum (fun ln : ℤ × ℤ ↦ a (e ln).1 * b (e ln).2) (tensorProd f ω t) :=
      (e.hasSum_iff).2 hprod_sum
    have hrow : ∀ l : ℤ, HasSum (fun n : ℤ ↦ a (e (l, n)).1 * b (e (l, n)).2)
        (d l * tensorProd (gaussianPhi σ) ω (t - β / 2 * l)) := fun l ↦ by
      have hterm : ∀ n : ℤ, a (e (l, n)).1 * b (e (l, n)).2 =
          (((A n (l - n) : ℝ) : ℂ) * c n * star (c (l - n))) *
            tensorProd (gaussianPhi σ) ω (t - β / 2 * l) := fun n ↦ by
        change (c n * gaussianPhi σ (t - ω - β * n)) *
            star (c (l - n) * gaussianPhi σ (t - β * ((l - n : ℤ) : ℝ))) =
          (((A n (l - n) : ℝ) : ℂ) * c n * star (c (l - n))) *
            tensorProd (gaussianPhi σ) ω (t - β / 2 * l)
        rw [star_mul']
        calc (c n * gaussianPhi σ (t - ω - β * n)) *
              (star (c (l - n)) * star (gaussianPhi σ (t - β * ((l - n : ℤ) : ℝ))))
            = (c n * star (c (l - n))) *
                (gaussianPhi σ (t - ω - β * n) *
                  star (gaussianPhi σ (t - β * ((l - n : ℤ) : ℝ)))) := by ring
          _ = (c n * star (c (l - n))) * (((A n (l - n) : ℝ) : ℂ) *
                tensorProd (gaussianPhi σ) ω (t - β / 2 * ((n + (l - n) : ℤ) : ℝ))) := by
              rw [gaussianPhi_shift_mul_star_shift hσ.ne' β ω t n (l - n)]
          _ = (((A n (l - n) : ℝ) : ℂ) * c n * star (c (l - n))) *
                tensorProd (gaussianPhi σ) ω (t - β / 2 * l) := by
              rw [show ((n + (l - n) : ℤ) : ℝ) = (l : ℝ) by push_cast; ring]; ring
      simp_rw [hterm]
      have hs_row : Summable fun n : ℤ ↦ ((A n (l - n) : ℝ) : ℂ) * c n * star (c (l - n)) := by
        have hmaj : Summable fun n : ℤ ↦ C₀ ^ 2 * A n (l - n) := (hM_A l).1.mul_left (C₀ ^ 2)
        exact hmaj.of_norm_bounded fun n ↦ by
          rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
            Real.norm_of_nonneg (hA_nonneg n (l - n))]
          calc A n (l - n) * ‖c n‖ * ‖c (l - n)‖
              ≤ A n (l - n) * C₀ * C₀ := by
                gcongr
                · exact hc_bd n
                · exact hc_bd (l - n)
            _ = C₀ ^ 2 * A n (l - n) := by ring
      exact hs_row.hasSum.mul_right _
    exact hreidx.prod_fiberwise hrow

/-! ### 3. Spectrogram Fourier Identity (`prop:fourier_identity`) -/

/-- Square-integrability of $u \mapsto f(u)\overline{g(u - x)}$ for bounded measurable $f$ and
$g \in L^2(\mathbb{R})$. -/
theorem memLp_two_mul_star_shift {f g : ℝ → ℂ} (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} (hf_bd : ∀ t : ℝ, ‖f t‖ ≤ M) (hg : MemLp g 2 volume) (x : ℝ) :
    MemLp (fun u : ℝ ↦ f u * star (g (u - x))) 2 volume := by
  set M₀ : ℝ := max M 0
  have hg_tr : MemLp (fun u : ℝ ↦ g (u - x)) 2 volume :=
    hg.comp_measurePreserving (measurePreserving_sub_right volume x)
  refine (hg_tr.norm.const_mul M₀).mono'
    (hf_meas.mul (continuous_star.comp_aestronglyMeasurable hg_tr.aestronglyMeasurable))
    (Eventually.of_forall fun u ↦ ?_)
  rw [norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_right ((hf_bd u).trans (le_max_left M 0)) (norm_nonneg _)

/-- $L^2$ Plancherel version of the spectrogram Fourier identity:
for $f \in L^\infty(\mathbb{R})$ and $g \in L^2(\mathbb{R})$, setting
$h_x(u) = f(u)\overline{g(u - x)} \in L^2(\mathbb{R})$, the Fourier transform of
$t \mapsto |\mathcal{F}_{L^2} h_x(t)|^2$ at $\omega$ equals
$\langle f_\omega, T_x g_\omega \rangle$. -/
theorem prop_fourier_identity_lp {f g : ℝ → ℂ} (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} (hf_bd : ∀ t : ℝ, ‖f t‖ ≤ M) (hg : MemLp g 2 volume) (x ω : ℝ) :
    𝓕 (fun t : ℝ ↦
        ((‖(Lp.fourierTransformₗᵢ ℝ ℂ
          ((memLp_two_mul_star_shift hf_meas hf_bd hg x).toLp
            (fun u : ℝ ↦ f u * star (g (u - x))))) t‖ ^ 2 : ℝ) : ℂ)) ω =
      ∫ u : ℝ, tensorProd f ω u * star (Gabor.translateFun x (tensorProd g ω) u) := by
  let h₁ : ℝ → ℂ := fun u ↦ f u * star (g (u - x))
  have hh₁ : MemLp h₁ 2 volume := memLp_two_mul_star_shift hf_meas hf_bd hg x
  let u₁ : Lp ℂ 2 (volume : Measure ℝ) := hh₁.toLp h₁
  let F₁ : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ u₁
  have hplanch :
      ⟪(Lp.fourierTransformₗᵢ ℝ ℂ) (Gabor.translateLp (-ω) u₁), F₁⟫_ℂ =
        ⟪Gabor.translateLp (-ω) u₁, u₁⟫_ℂ :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map (Gabor.translateLp (-ω) u₁) u₁
  have hleft :
      ⟪(Lp.fourierTransformₗᵢ ℝ ℂ) (Gabor.translateLp (-ω) u₁), F₁⟫_ℂ =
        𝓕 (fun t : ℝ ↦ ((‖F₁ t‖ ^ 2 : ℝ) : ℂ)) ω := by
    rw [Gabor.fourierTransform_translateLp (-ω) u₁, neg_neg, L2.inner_def, Real.fourier_eq']
    refine integral_congr_ae ?_
    filter_upwards [Gabor.coeFn_modulateLp ω F₁] with t ht
    rw [ht, Gabor.modulateFun_apply, RCLike.inner_apply, starRingEnd_apply, star_mul',
      Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    have hnorm_sq : (F₁ : ℝ → ℂ) t * star ((F₁ : ℝ → ℂ) t) =
        (((‖(F₁ : ℝ → ℂ) t‖ ^ 2 : ℝ) : ℂ)) := mul_star_eq_ofReal_norm_sq _
    have hexp_eq : Complex.exp (2 * Real.pi * (-Complex.I) * (ω : ℂ) * (t : ℂ)) =
        Complex.exp (((-2 * Real.pi * (ω * t) : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [← Complex.star_def, hexp_eq]
    calc (F₁ : ℝ → ℂ) t *
          (Complex.exp (((-2 * Real.pi * (ω * t) : ℝ) : ℂ) * Complex.I) *
            star ((F₁ : ℝ → ℂ) t))
        = Complex.exp (((-2 * Real.pi * (ω * t) : ℝ) : ℂ) * Complex.I) *
            ((F₁ : ℝ → ℂ) t * star ((F₁ : ℝ → ℂ) t)) := by ring
      _ = _ := by rw [hnorm_sq]
  have hright :
      ⟪Gabor.translateLp (-ω) u₁, u₁⟫_ℂ =
        ∫ u : ℝ, tensorProd f ω u * star (Gabor.translateFun x (tensorProd g ω) u) := by
    rw [L2.inner_def]
    have hshift_int :
        (∫ u : ℝ, inner ℂ ((Gabor.translateLp (-ω) u₁ : ℝ → ℂ) u) ((u₁ : ℝ → ℂ) u)) =
          ∫ u : ℝ, h₁ u * star (h₁ (u + ω)) := by
      refine integral_congr_ae ?_
      filter_upwards [Gabor.coeFn_translateLp_toLp (-ω) hh₁, hh₁.coeFn_toLp] with u h2 h1
      rw [h2, h1, Gabor.translateFun_apply, RCLike.inner_apply, starRingEnd_apply, sub_neg_eq_add]
    rw [hshift_int, ← integral_sub_right_eq_self (fun u : ℝ ↦ h₁ u * star (h₁ (u + ω))) ω]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [h₁]
    rw [sub_add_cancel, tensorProd_apply, Gabor.translateFun_apply, tensorProd_apply,
      star_mul', star_star, star_mul', star_star]
    have hsub : u - x - ω = u - ω - x := by ring
    rw [hsub]; ring
  exact hleft.symm.trans (hplanch.trans hright)

/-- Spectrogram Fourier identity:
for every bounded measurable $f$ and every $g \in L^2(\mathbb{R})$ such that
$u \mapsto f(u)\overline{g(u - x)}$ is integrable,
$\mathcal{F}(|\mathcal{V}_g f(x, \cdot)|^2)(\omega) =
\langle f_\omega, T_x g_\omega \rangle$. -/
theorem prop_fourier_identity {f g : ℝ → ℂ} (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} (hf_bd : ∀ t : ℝ, ‖f t‖ ≤ M) (hg : MemLp g 2 volume) {x : ℝ}
    (hint : Integrable (fun u : ℝ ↦ f u * star (g (u - x))) volume) (ω : ℝ) :
    𝓕 (fun t : ℝ ↦ ((‖Gabor.stftFun g f x t‖ ^ 2 : ℝ) : ℂ)) ω =
      ∫ u : ℝ, tensorProd f ω u * star (Gabor.translateFun x (tensorProd g ω) u) := by
  let hh₁ := memLp_two_mul_star_shift hf_meas hf_bd hg x
  have hstft_eq : ∀ t : ℝ, Gabor.stftFun g f x t =
      𝓕 (fun u : ℝ ↦ f u * star (g (u - x))) t := fun t ↦ by
    rw [Gabor.stftFun_apply, Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    have hexp : Complex.exp (((-2 * Real.pi * (t * u) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * (t : ℂ)) := by
      congr 1; push_cast; ring
    rw [hexp]; ring
  have hae_ft : (⇑(Lp.fourierTransformₗᵢ ℝ ℂ
      (hh₁.toLp (fun u : ℝ ↦ f u * star (g (u - x))))) : ℝ → ℂ) =ᵐ[volume]
      𝓕 (fun u : ℝ ↦ f u * star (g (u - x))) :=
    hint.coeFn_fourier_toLp hh₁
  have hae : (fun t : ℝ ↦ ((‖Gabor.stftFun g f x t‖ ^ 2 : ℝ) : ℂ)) =ᵐ[volume]
      fun t : ℝ ↦
        ((‖(Lp.fourierTransformₗᵢ ℝ ℂ
          (hh₁.toLp (fun u : ℝ ↦ f u * star (g (u - x))))) t‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [hae_ft] with t ht
    rw [hstft_eq t, ht]
  rw [← prop_fourier_identity_lp hf_meas hf_bd hg x ω, Real.fourier_eq', Real.fourier_eq']
  refine integral_congr_ae ?_
  filter_upwards [hae] with t ht
  rw [ht]

/-- Spectrogram Fourier identity for the Gaussian window $\varphi^\sigma$:
for every bounded measurable $f$, $\sigma > 0$, and $x, \omega \in \mathbb{R}$,
$\mathcal{F}(|\mathcal{G}_\sigma f(x, \cdot)|^2)(\omega) =
\langle f_\omega, T_x \varphi^\sigma_\omega \rangle$. -/
theorem prop_fourier_identity_gaussian {σ : ℝ} (hσ : 0 < σ) {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {M : ℝ} (hf_bd : ∀ t : ℝ, ‖f t‖ ≤ M)
    (x ω : ℝ) :
    𝓕 (fun t : ℝ ↦ ((‖gaborTransform σ f x t‖ ^ 2 : ℝ) : ℂ)) ω =
      ∫ u : ℝ, tensorProd f ω u *
        star (Gabor.translateFun x (tensorProd (gaussianPhi σ) ω) u) := by
  set M₀ : ℝ := max M 0
  have hint : Integrable (fun u : ℝ ↦ f u * star (gaussianPhi σ (u - x))) volume := by
    have hdom : Integrable (fun u : ℝ ↦ M₀ * ‖gaussianPhi σ (u - x)‖) volume :=
      ((integrable_gaussianPhi hσ).norm.comp_sub_right x).const_mul M₀
    refine hdom.mono'
      (hf_meas.mul (continuous_star.comp ((continuous_gaussianPhi σ).comp
        (continuous_id.sub continuous_const))).aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ ?_)
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_right ((hf_bd u).trans (le_max_left M 0)) (norm_nonneg _)
  simp_rw [gaborTransform_def]
  exact prop_fourier_identity hf_meas hf_bd (memLp_two_gaussianPhi hσ) hint ω

/-! ### 4. Biorthogonal Tensor Expansion and Explicit Reconstruction
(`cor:tp_expansion`, `thm:explicit_reconstruction`) -/

private lemma continuous_sum_gaussianPhi_shifts (σ β : ℝ) (s : Finset ℤ) (c : ℤ → ℂ) :
    Continuous fun u : ℝ ↦ ∑ n ∈ s, c n * gaussianPhi σ (u - β * n) := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | cons a s' _ ih =>
    simp only [Finset.sum_cons]
    have h1 : Continuous fun u : ℝ ↦ c a * gaussianPhi σ (u - β * (a : ℝ)) :=
      continuous_const.mul ((continuous_gaussianPhi σ).comp (continuous_id.sub continuous_const))
    exact h1.add ih

private lemma hasSum_split_Icc_tendsto {g : ℤ → ℂ} {z : ℂ} (hg : HasSum g z) :
    Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g n) atTop (𝓝 z) := by
  have hnat : Summable fun m : ℕ ↦ g (m : ℤ) := hg.summable.comp_injective Nat.cast_injective
  have hneg : Summable fun m : ℕ ↦ g (-(m + 1 : ℤ)) :=
    hg.summable.comp_injective fun _ _ h ↦ by omega
  have hfin : ∀ M : ℕ, (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g n) =
      (∑ m ∈ Finset.range (M + 1), g (m : ℤ)) +
        ∑ m ∈ Finset.range M, g (-(m + 1 : ℤ)) := fun M ↦ by
    induction M with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
          insert (-((k + 1 : ℕ) : ℤ))
            (insert (((k + 1 : ℕ) : ℤ)) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
        Finset.sum_range_succ (fun m : ℕ ↦ g (m : ℤ)) (k + 1),
        Finset.sum_range_succ (fun m : ℕ ↦ g (-(m + 1 : ℤ))) k,
        show (-((k + 1 : ℕ) : ℤ)) = -((k : ℤ) + 1) by push_cast; ring]
      ring
  simp_rw [hfin, ← hg.tsum_eq, tsum_of_nat_of_neg_add_one hnat hneg]
  exact (hnat.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).add
    hneg.hasSum.tendsto_sum_nat

private lemma inShiftSpace_gaussianPhi_meas_bdd {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) {f : ℝ → ℂ}
    (hf : InShiftSpace ⊤ β (gaussianPhi σ) f) :
    AEStronglyMeasurable f volume ∧ ∃ M : ℝ, ∀ t : ℝ, ‖f t‖ ≤ M := by
  obtain ⟨c, hc_inf, hsum_f⟩ := hf
  obtain ⟨C_raw, hC_raw⟩ := hc_inf.bddAbove
  set C₀ : ℝ := max C_raw 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hc_bd : ∀ n : ℤ, ‖c n‖ ≤ C₀ := fun n ↦ le_max_of_le_left (hC_raw ⟨n, rfl⟩)
  obtain ⟨Mφ, _, hMφ⟩ := (memWienerShiftSpace_gaussianPhi hσ).summable_shift_scaled hβ
  have hmaj : ∀ u : ℝ, Summable (fun n : ℤ ↦ C₀ * ‖gaussianPhi σ (u - β * n)‖) ∧
      (∑' n : ℤ, C₀ * ‖gaussianPhi σ (u - β * n)‖) ≤ C₀ * Mφ := fun u ↦ by
    have hs := summable_gaussianPhi_shift_bound hσ hβ 1 u
    simp only [one_mul] at hs
    have ht : (∑' n : ℤ, ‖gaussianPhi σ (u - β * (n : ℝ))‖) =
        ∑' k : ℤ, ‖gaussianPhi σ (u + β * (k : ℝ))‖ := by
      rw [← (Equiv.neg ℤ).tsum_eq (fun k : ℤ ↦ ‖gaussianPhi σ (u + β * (k : ℝ))‖)]
      exact tsum_congr fun n ↦ by simp [sub_eq_add_neg]
    exact ⟨hs.mul_left C₀, tsum_mul_left.trans_le (mul_le_mul_of_nonneg_left (ht ▸ (hMφ u).2) hC₀)⟩
  have hbdd : ∀ u : ℝ, ‖f u‖ ≤ C₀ * Mφ := fun u ↦ by
    rw [← (hsum_f u).tsum_eq]
    exact (norm_tsum_le_tsum_norm (hsum_f u).summable.norm).trans
      (((hsum_f u).summable.norm.tsum_le_tsum (fun n ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hc_bd n) (norm_nonneg _))
        (hmaj u).1).trans (hmaj u).2)
  have hmeas : AEStronglyMeasurable f volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun M : ℕ ↦ (continuous_sum_gaussianPhi_shifts σ β (Finset.Icc (-(M : ℤ)) (M : ℤ)) c)
        |>.aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ hasSum_split_Icc_tendsto (hsum_f u))
  exact ⟨hmeas, C₀ * Mφ, hbdd⟩

private lemma gabor_fourier_integral_eq {σ : ℝ} (hσ : 0 < σ) {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {M : ℝ} (hf_bd : ∀ t : ℝ, ‖f t‖ ≤ M)
    (x ω : ℝ) :
    (∫ s : ℝ, ((‖gaborTransform σ f x s‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (ω : ℂ))) =
      ∫ u : ℝ, tensorProd f ω u *
        star (Gabor.translateFun x (tensorProd (gaussianPhi σ) ω) u) := by
  rw [← prop_fourier_identity_gaussian hσ hf_meas hf_bd x ω, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  have hexp : Complex.exp (((-2 * Real.pi * (ω * s) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (ω : ℂ)) := by
    congr 1; push_cast; ring
  rw [hexp]; ring

/-- Biorthogonal tensor-product expansion of $f_\omega$: for
$f \in V_\beta^\infty(\varphi^\sigma)$,
$f_\omega(t) = \sum_{n \in \mathbb{Z}} \left(\int_{\mathbb{R}}
|\mathcal{G}_\sigma f(\frac{\beta}{2}n, s)|^2 e^{-2\pi i \omega s}\,ds\right)
T_{\frac{\beta}{2}n}\widetilde{\varphi_\omega}(t)$. -/
theorem cor_tp_expansion {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) {f : ℝ → ℂ}
    (hf : InShiftSpace ⊤ β (gaussianPhi σ) f) (ω t : ℝ) :
    HasSum (fun n : ℤ ↦
        (∫ s : ℝ, ((‖gaborTransform σ f (β / 2 * n) s‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (ω : ℂ))) *
        Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) t)
      (tensorProd f ω t) := by
  obtain ⟨hf_meas, M, hf_bd⟩ := inShiftSpace_gaussianPhi_meas_bdd hσ hβ hf
  have hfw : InShiftSpace ⊤ (β / 2) (tensorProd (gaussianPhi σ) ω) (tensorProd f ω) :=
    prop_invariance_tensor_product hσ hβ hf ω
  refine (hasSum_biorthogonal_tensorProd_gaussianPhi hσ hβ ω hfw t).congr_fun fun n ↦ ?_
  rw [gabor_fourier_integral_eq hσ hf_meas hf_bd (β / 2 * n) ω]

/-- Boundedness ($\ell^\infty$) of the spectrogram Fourier coefficients
$n \mapsto \int_{\mathbb{R}} |\mathcal{G}_\sigma f(\frac{\beta}{2}n, s)|^2
e^{-2\pi i \omega s}\,ds$ for $f \in V_\beta^\infty(\varphi^\sigma)$. -/
theorem cor_tp_expansion_coeff_memℓp {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) {f : ℝ → ℂ}
    (hf : InShiftSpace ⊤ β (gaussianPhi σ) f) (ω : ℝ) :
    Memℓp (fun n : ℤ ↦
      ∫ s : ℝ, ((‖gaborTransform σ f (β / 2 * n) s‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (ω : ℂ))) ⊤ := by
  obtain ⟨hf_meas, M, hf_bd⟩ := inShiftSpace_gaussianPhi_meas_bdd hσ hβ hf
  set M₀ : ℝ := max M 0
  have hσ' : 0 < σ / Real.sqrt 2 := div_pos hσ (Real.sqrt_pos.mpr zero_lt_two)
  let Iφw : ℝ := ∫ u : ℝ, ‖tensorProd (gaussianPhi σ) ω u‖
  refine memℓp_infty ⟨M₀ ^ 2 * Iφw, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [gabor_fourier_integral_eq hσ hf_meas hf_bd (β / 2 * n) ω]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint : Integrable (fun u : ℝ ↦
      M₀ ^ 2 * ‖tensorProd (gaussianPhi σ) ω (u - β / 2 * n)‖) volume := by
    have htp_int : Integrable (fun u : ℝ ↦ ‖tensorProd (gaussianPhi σ) ω u‖) volume := by
      have heq : (fun u : ℝ ↦ ‖tensorProd (gaussianPhi σ) ω u‖) =
          fun u : ℝ ↦ Real.exp (-ω ^ 2 / (4 * σ ^ 2)) *
            ‖gaussianPhi (σ / Real.sqrt 2) (u - ω / 2)‖ := by
        funext u
        rw [tensorProd_gaussianPhi hσ.ne' ω u, Gabor.translateFun_apply, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [heq]
      exact ((integrable_gaussianPhi hσ').norm.comp_sub_right (ω / 2)).const_mul _
    exact (htp_int.comp_sub_right (β / 2 * n)).const_mul (M₀ ^ 2)
  have hle : ∀ u : ℝ, ‖tensorProd f ω u *
        star (Gabor.translateFun (β / 2 * n) (tensorProd (gaussianPhi σ) ω) u)‖ ≤
      M₀ ^ 2 * ‖tensorProd (gaussianPhi σ) ω (u - β / 2 * n)‖ := fun u ↦ by
    rw [norm_mul, norm_star, Gabor.translateFun_apply, tensorProd_apply, norm_mul, norm_star]
    have h1 : ‖f (u - ω)‖ ≤ M₀ := (hf_bd (u - ω)).trans (le_max_left M 0)
    have h2 : ‖f u‖ ≤ M₀ := (hf_bd u).trans (le_max_left M 0)
    have h12 : ‖f (u - ω)‖ * ‖f u‖ ≤ M₀ ^ 2 := by
      rw [sq]; exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_right M 0)
    exact mul_le_mul_of_nonneg_right h12 (norm_nonneg _)
  have hmeas_g : Continuous fun u : ℝ ↦
      star (Gabor.translateFun (β / 2 * n) (tensorProd (gaussianPhi σ) ω) u) := by
    simp_rw [Gabor.translateFun_apply, tensorProd_gaussianPhi hσ.ne' ω, Gabor.translateFun_apply]
    exact continuous_star.comp (continuous_const.mul
      ((continuous_gaussianPhi (σ / Real.sqrt 2)).comp
        ((continuous_id.sub continuous_const).sub continuous_const)))
  have hmeas_f : AEStronglyMeasurable (tensorProd f ω) volume := by
    rw [funext (tensorProd_apply f ω)]
    exact (hf_meas.comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume ω).quasiMeasurePreserving).mul
      (continuous_star.comp_aestronglyMeasurable hf_meas)
  have hint_lhs := hint.mono' (hmeas_f.mul hmeas_g.aestronglyMeasurable).norm
    (Eventually.of_forall fun u ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hle u)
  exact (integral_mono hint_lhs hint hle).trans_eq (by
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun u : ℝ ↦ ‖tensorProd (gaussianPhi σ) ω u‖) (β / 2 * n)])

/-- Uniqueness from spectrogram slices on parallel vertical lines:
if $f, h \in V_\beta^\infty(\varphi^\sigma)$ satisfy
$|\mathcal{G}_\sigma f(\frac{\beta}{2}n, t)| = |\mathcal{G}_\sigma h(\frac{\beta}{2}n, t)|$ for all
$n \in \mathbb{Z}$ and $t \in \mathbb{R}$, then $f$ and $h$ agree up to a global unimodular
constant. -/
theorem cor_tp_expansion_uniqueness {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) {f h : ℝ → ℂ}
    (hf : InShiftSpace ⊤ β (gaussianPhi σ) f) (hh : InShiftSpace ⊤ β (gaussianPhi σ) h)
    (hspec : ∀ (n : ℤ) (s : ℝ),
      ‖gaborTransform σ f (β / 2 * n) s‖ = ‖gaborTransform σ h (β / 2 * n) s‖) :
    SameUpToPhase f h := by
  refine prop_tensorproduct_part3 fun ω t ↦ ?_
  have hsum_f := cor_tp_expansion hσ hβ hf ω t
  have hsum_h := cor_tp_expansion hσ hβ hh ω t
  have hcongr : (fun n : ℤ ↦
        (∫ s : ℝ, ((‖gaborTransform σ f (β / 2 * n) s‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (ω : ℂ))) *
        Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) t) =
      fun n : ℤ ↦
        (∫ s : ℝ, ((‖gaborTransform σ h (β / 2 * n) s‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (ω : ℂ))) *
        Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) t := by
    funext n; simp_rw [hspec n]
  rw [hcongr] at hsum_f
  exact hsum_f.unique hsum_h

/-- Explicit global reconstruction formula in $V_\beta^\infty(\varphi^\sigma)$:
for $f \in V_\beta^\infty(\varphi^\sigma)$ and $p \in \mathbb{R}$ with $f(p) \neq 0$, there exists
a unimodular constant $\tau \in \mathbb{T}$ such that for every $\omega \in \mathbb{R}$,
$f(p + \omega) = \tau |f_0(p)|^{-1/2} \sum_{n \in \mathbb{Z}} \left(\int_{\mathbb{R}}
|\mathcal{G}_\sigma f(\frac{\beta}{2}n, s)|^2 e^{2\pi i \omega s}\,ds\right)
T_{\frac{\beta}{2}n}\widetilde{\varphi_\omega}(p + \omega)$, and
$f_0(p) = \sum_{n \in \mathbb{Z}} \left(\int_{\mathbb{R}}
|\mathcal{G}_\sigma f(\frac{\beta}{2}n, s)|^2\,ds\right)
T_{\frac{\beta}{2}n}\widetilde{\varphi_0}(p)$. -/
theorem thm_explicit_reconstruction {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) {f : ℝ → ℂ}
    (hf : InShiftSpace ⊤ β (gaussianPhi σ) f) {p : ℝ} (hp : f p ≠ 0) :
    ∃ τ : ℂ, ‖τ‖ = 1 ∧
      (∀ ω : ℝ, HasSum (fun n : ℤ ↦
          (τ * ((tensorProd f 0 p) ^ (-(1 / 2 : ℂ)))) *
            ((∫ s : ℝ, ((‖gaborTransform σ f (β / 2 * n) s‖ ^ 2 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (s : ℂ))) *
            Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) (p + ω)))
        (f (p + ω))) ∧
      HasSum (fun n : ℤ ↦
          (∫ s : ℝ, ((‖gaborTransform σ f (β / 2 * n) s‖ ^ 2 : ℝ) : ℂ)) *
          Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β 0) p)
        (tensorProd f 0 p) := by
  have hp0 : tensorProd f 0 p ≠ 0 := by
    rw [tensorProd_zero]; exact ofReal_norm_sq_ne_zero hp
  let τ : ℂ := f p / (‖f p‖ : ℂ)
  have hτ_norm : ‖τ‖ = 1 := by
    dsimp only [τ]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hp)]
  refine ⟨τ, hτ_norm, fun ω ↦ ?_, ?_⟩
  · have hstar_sum := (cor_tp_expansion hσ hβ hf ω (p + ω)).star
    have hmul_sum := hstar_sum.mul_left (τ * ((tensorProd f 0 p) ^ (-(1 / 2 : ℂ))))
    rw [← prop_tensorproduct_part1 f hp0 ω] at hmul_sum
    refine hmul_sum.congr_fun fun n ↦ ?_
    congr 1
    rw [star_mul']
    congr 1
    · rw [Complex.star_def, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    · symm
      rw [Gabor.translateFun_apply, Complex.star_def, Complex.conj_eq_iff_im]
      exact dualTensorGaussian_im_eq_zero hσ hβ ω _
  · refine (cor_tp_expansion hσ hβ hf 0 p).congr_fun fun n ↦ ?_
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    simp

end Papers.arxiv_2109_02494
end
