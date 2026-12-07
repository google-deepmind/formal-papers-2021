module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Jiang, Xianlin Zeng, Jian Sun, Jie
   Chen, Lihua Xie, "Distributed stochastic proximal algorithm with random reshuffling for
   non-smooth finite-sum optimization", arXiv:2111.03820, https://arxiv.org/abs/2111.03820.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03820.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Appendix Lemmas for DPG-RR (`arXiv:2111.03820v2`)

Formalizes Appendix A (`Some vital Lemmas`) and the sampling-without-replacement tail-sum bound
used in Appendix D of Xia Jiang, Xianlin Zeng, Jian Sun, Jie Chen, and Lihua Xie, *Distributed
stochastic proximal algorithm with random reshuffling for non-smooth finite-sum optimization*
(`arXiv:2111.03820v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2111_03820.pk_lemma_witness`, `Papers.arxiv_2111_03820.pk_lemma`,
  `Papers.arxiv_2111_03820.pk_lemma_sub_smul`: `ε`-subgradient representation of `ε`-inexact
  proximal steps via Brøndsted–Rockafellar.
* `Papers.arxiv_2111_03820.polyGeoSum`,
  `Papers.arxiv_2111_03820.summable_natPow_mul_geometric`,
  `Papers.arxiv_2111_03820.poly_lemma`,
  `Papers.arxiv_2111_03820.summable_sqrt_geometric_mul_pow`: summability of polynomial-geometric
  series.
* `Papers.arxiv_2111_03820.permSampleMean`, `Papers.arxiv_2111_03820.xavelem_mean`,
  `Papers.arxiv_2111_03820.xavelem_var_cleared`, `Papers.arxiv_2111_03820.xavelem_var`,
  `Papers.arxiv_2111_03820.xavelem_pmf`, `Papers.arxiv_2111_03820.xavelem_tail_sum_sq`,
  `Papers.arxiv_2111_03820.xavelem_tail_sum_sq_integral`: mean, variance, and tail-sum second
  moments for sampling without replacement over `ProbabilityTheory.uniformPermPMF`.
* `Papers.arxiv_2111_03820.usseq`: Schmidt–Le Roux–Bach quadratic sequence inequality.

## Source correspondence

Read against `TNNLS-2021-P-19414.R1.tex` (`arXiv:2111.03820v2`):

* `Lemma \ref{pk_lemma}` & `\eqref{pt_range}` (L1073–1080): `pk_lemma_witness`, `pk_lemma`,
  `pk_lemma_sub_smul`.
* `Lemma \ref{poly_lemma}` & `\eqref{kn_poly}` (L1096–1105): `polyGeoSum`,
  `summable_natPow_mul_geometric`, `poly_lemma`, `summable_sqrt_geometric_mul_pow`.
* `Lemma \ref{xavelem}` (L1107–1112) & `\eqref{sumnablaf}` (L1366–1380):
  `integral_uniformPermPMF`, `permSampleMean`, `xavelem_mean`, `xavelem_var_cleared`,
  `xavelem_var`, `xavelem_pmf`, `xavelem_tail_eq`, `xavelem_tail_sum_sq`,
  `xavelem_tail_sum_sq_integral`.
* `Lemma \ref{usseq}` (L1114–1123): `usseq`.

## Formalization Notes

* `xavelem_var` and `xavelem_pmf` make explicit the sample-size condition `2 ≤ n` guarding division
  by `n - 1` (`xavelem_mean` and `xavelem_var_cleared` hold for all `1 ≤ n`); see
  `README.md#formalization-notes` Item 1(3).
-/

public section

namespace Papers.arxiv_2111_03820

open Filter MeasureTheory PaperLib Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### Lemma `pk_lemma`: `ε`-subgradient representation of `ε`-inexact proximal points -/

section PkLemma

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Explicit witness form of the `ε`-inexact proximal decomposition: if
`xBar ∈ inexactProxReal φ γ ε y`, then `p := proximalReal φ γ y - xBar` satisfies
`‖p‖ ≤ √(2 * γ * ε)`, and `γ⁻¹ • (y - xBar - p)` lies both in `∂φ(proximalReal φ γ y)` and in
`∂_ε φ(xBar)`. -/
theorem pk_lemma_witness {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (hcont : Continuous φ)
    {γ ε : ℝ} (hγ : 0 < γ) {y xBar : H} (hx : xBar ∈ inexactProxReal φ γ ε y) :
    ‖proximalReal φ γ y - xBar‖ ≤ Real.sqrt (2 * γ * ε) ∧
      γ⁻¹ • (y - xBar - (proximalReal φ γ y - xBar)) ∈
        TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) (proximalReal φ γ y) ∧
      γ⁻¹ • (y - xBar - (proximalReal φ γ y - xBar)) ∈
        TauCeti.epsSubdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) ε xBar := by
  have hτ : 0 < γ.toNNReal := Real.toNNReal_pos.mpr hγ
  have hcoe : (γ.toNNReal : ℝ) = γ := Real.coe_toNNReal γ hγ.le
  set zStar := proximalReal φ γ y
  have hstrong := TauCeti.apply_proximalMap_add_add_le_apply_add (TauCeti.isProper_coe φ)
    (convex_epigraph_coe hφ) (lowerSemicontinuous_coe hcont) hτ y xBar
  rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hcoe,
    ← proximalReal_def, norm_sub_rev y zStar, norm_sub_rev xBar zStar, norm_sub_rev y xBar]
    at hstrong
  have hinex := (mem_inexactProxReal_iff).mp hx zStar
  have hp_norm : ‖zStar - xBar‖ ≤ Real.sqrt (2 * γ * ε) := Real.le_sqrt_of_sq_le <| by
    linarith [(div_le_iff₀ (by positivity : 0 < 2 * γ)).mp
      (by linarith : ‖zStar - xBar‖ ^ 2 / (2 * γ) ≤ ε)]
  have hres : y - xBar - (zStar - xBar) = y - zStar := by abel
  have hsub_exact : γ⁻¹ • (y - zStar) ∈
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) zStar := by
    simpa only [hcoe, ← proximalReal_def] using TauCeti.smul_sub_proximalMap_mem_subdifferential
      (TauCeti.isProper_coe φ) (convex_epigraph_coe hφ) (lowerSemicontinuous_coe hcont) hτ y
  have hsub_eps : γ⁻¹ • (y - zStar) ∈
      TauCeti.epsSubdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) ε xBar := by
    rw [mem_epsSubdiff_real_iff]; intro q
    have hq_exact := mem_subdiff_real_iff.mp hsub_exact q
    have hid : (‖xBar - y‖ ^ 2 - ‖zStar - y‖ ^ 2) / (2 * γ) =
        ‖xBar - zStar‖ ^ 2 / (2 * γ) - γ⁻¹ * ⟪y - zStar, xBar - zStar⟫ := by
      rw [show xBar - y = (xBar - zStar) - (y - zStar) by abel, norm_sub_sq_real,
        norm_sub_rev zStar y, real_inner_comm (xBar - zStar) (y - zStar)]
      field_simp; ring
    have hinner_diff : ⟪γ⁻¹ • (y - zStar), q - xBar⟫ =
        ⟪γ⁻¹ • (y - zStar), q - zStar⟫ - γ⁻¹ * ⟪y - zStar, xBar - zStar⟫ := by
      rw [show q - xBar = (q - zStar) - (xBar - zStar) by abel]
      simp only [inner_sub_right, real_inner_smul_left]; ring
    linarith [show 0 ≤ ‖xBar - zStar‖ ^ 2 / (2 * γ) by positivity,
      show (‖xBar - y‖ ^ 2 - ‖zStar - y‖ ^ 2) / (2 * γ) ≤ ε + φ zStar - φ xBar by
        rw [sub_div]; linarith]
  exact ⟨hp_norm, by rwa [hres], by rwa [hres]⟩

/-- If `xBar` is an `ε`-inexact proximal point of continuous convex `φ` at `y` with parameter
`γ > 0`, then there exists `p : H` with `‖p‖ ≤ √(2 * γ * ε)` and
`γ⁻¹ • (y - xBar - p) ∈ ∂_ε φ(xBar)`. -/
theorem pk_lemma {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (hcont : Continuous φ)
    {γ ε : ℝ} (hγ : 0 < γ) {y xBar : H} (hx : xBar ∈ inexactProxReal φ γ ε y) :
    ∃ p : H, ‖p‖ ≤ Real.sqrt (2 * γ * ε) ∧
      γ⁻¹ • (y - xBar - p) ∈
        TauCeti.epsSubdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) ε xBar :=
  let hw := pk_lemma_witness hφ hcont hγ hx
  ⟨proximalReal φ γ y - xBar, hw.1, hw.2.2⟩

/-- Expanded gradient-step form of `pk_lemma` at `y = xPrev - γ • (gBar + e)`. -/
theorem pk_lemma_sub_smul {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (hcont : Continuous φ)
    {γ ε : ℝ} (hγ : 0 < γ) {xPrev gBar e xBar : H}
    (hx : xBar ∈ inexactProxReal φ γ ε (xPrev - γ • (gBar + e))) :
    ∃ p : H, ‖p‖ ≤ Real.sqrt (2 * γ * ε) ∧
      γ⁻¹ • (xPrev - xBar - γ • gBar - γ • e - p) ∈
        TauCeti.epsSubdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) ε xBar := by
  obtain ⟨p, hp_norm, hp_eps⟩ := pk_lemma hφ hcont hγ hx
  refine ⟨p, hp_norm, ?_⟩
  convert hp_eps using 2
  rw [smul_add]; abel

end PkLemma

/-! ### Lemma `poly_lemma`: summability of polynomial-geometric series -/

section PolyLemma

/-- Polynomial-geometric series `S_N^ζ = ∑_{k=1}^∞ k^N ζ^k`. -/
noncomputable def polyGeoSum (N : ℕ) (ζ : ℝ) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ N * ζ ^ (k + 1)

/-- Definitional formula for `polyGeoSum`. -/
theorem polyGeoSum_def (N : ℕ) (ζ : ℝ) :
    polyGeoSum N ζ = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ N * ζ ^ (k + 1) := by rfl

/-- Nonnegativity of `polyGeoSum N ζ` for `0 ≤ ζ`. -/
theorem polyGeoSum_nonneg {N : ℕ} {ζ : ℝ} (hζ : 0 ≤ ζ) : 0 ≤ polyGeoSum N ζ := by
  rw [polyGeoSum_def]; exact tsum_nonneg fun k ↦ by positivity

/-- Summability of `k ↦ k^N * ζ^k` on `ℕ` for `0 ≤ ζ < 1`. -/
theorem summable_natPow_mul_geometric (N : ℕ) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ N * ζ ^ k) :=
  summable_pow_mul_geometric_of_norm_lt_one N (by rwa [Real.norm_of_nonneg hζ0])

/-- Shifted summability of `k ↦ (k + 1)^N * ζ^(k + 1)` on `ℕ` for `0 ≤ ζ < 1`. -/
theorem summable_succ_natPow_mul_geometric (N : ℕ) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ N * ζ ^ (k + 1)) := by
  simpa using (summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ) ^ N * ζ ^ k) 1).mpr
    (summable_natPow_mul_geometric N hζ0 hζ1)

/-- For every `ζ ∈ (0, 1)` and polynomial `p_k = ∑_{j=0}^N c_j k^j`, the series
`∑_{k=1}^∞ p_k ζ^k` is summable. -/
theorem poly_lemma {ζ : ℝ} (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) (c : Fin (N + 1) → ℝ) :
    Summable (fun k : ℕ ↦
      (∑ j : Fin (N + 1), c j * ((k + 1 : ℕ) : ℝ) ^ j.val) * ζ ^ (k + 1)) := by
  simp_rw [Finset.sum_mul, mul_assoc]
  exact summable_sum fun j _ ↦
    (summable_succ_natPow_mul_geometric j.val hζ.1.le hζ.2).mul_left (c j)

/-- Summability of `k ↦ k^N * (√ζ)^k` on `ℕ` for `0 ≤ ζ < 1`. -/
theorem summable_sqrt_geometric_mul_pow (N : ℕ) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ N * (Real.sqrt ζ) ^ k) :=
  summable_natPow_mul_geometric N (Real.sqrt_nonneg ζ)
    (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hζ0 hζ1)

/-- Shifted summability of `k ↦ (k + 1)^N * (√ζ)^(k + 1)` on `ℕ` for `0 ≤ ζ < 1`. -/
theorem summable_succ_sqrt_geometric_mul_pow (N : ℕ) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ N * (Real.sqrt ζ) ^ (k + 1)) := by
  simpa using (summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ) ^ N * (Real.sqrt ζ) ^ k) 1).mpr
    (summable_sqrt_geometric_mul_pow N hζ0 hζ1)

end PolyLemma

/-! ### Lemma `xavelem` and `\eqref{sumnablaf}`: sampling without replacement -/

section XaveLem

/-- Bridge from the Bochner integral over `(ProbabilityTheory.uniformPermPMF n).toMeasure` (using
`instMeasurableSpacePerm n`) to the uniform average over `Equiv.Perm (Fin n)` for vectors. -/
theorem integral_uniformPermPMF {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g : Equiv.Perm (Fin n) → E) :
    ∫ σ, g σ ∂(ProbabilityTheory.uniformPermPMF n).toMeasure =
      ((Nat.factorial n : ℝ))⁻¹ • ∑ σ : Equiv.Perm (Fin n), g σ := by
  have : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  rw [PMF.integral_eq_sum]
  simp only [ProbabilityTheory.uniformPermPMF_apply_toReal, ← Finset.smul_sum]

/-- Bridge from the Bochner integral over `(ProbabilityTheory.uniformPermPMF n).toMeasure` to the
uniform average over `Equiv.Perm (Fin n)` for real-valued functions. -/
theorem integral_uniformPermPMF_real {n : ℕ} (f : Equiv.Perm (Fin n) → ℝ) :
    ∫ σ, f σ ∂(ProbabilityTheory.uniformPermPMF n).toMeasure =
      ((Nat.factorial n : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin n), f σ := by
  simpa [smul_eq_mul] using integral_uniformPermPMF (n := n) f

/-- Sample average `X̄_σ = k⁻¹ • ∑_{i < k} X_{σ(i)}` of the first `k` coordinates of `X` under
permutation `σ : Equiv.Perm (Fin n)`. -/
noncomputable def permSampleMean {H : Type*} [AddCommGroup H] [Module ℝ H]
    {n : ℕ} (X : Fin n → H) (k : ℕ) (σ : Equiv.Perm (Fin n)) : H :=
  (k : ℝ)⁻¹ • ∑ i : Fin n, if i.val < k then X (σ i) else 0

/-- Definitional formula for `permSampleMean`. -/
theorem permSampleMean_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    {n : ℕ} (X : Fin n → H) (k : ℕ) (σ : Equiv.Perm (Fin n)) :
    permSampleMean X k σ = (k : ℝ)⁻¹ • ∑ i : Fin n, if i.val < k then X (σ i) else 0 := by rfl

/-- When `k ≤ n`, `permSampleMean X k σ` equals the average over `Fin k`. -/
theorem permSampleMean_eq_sum_fin {H : Type*} [AddCommGroup H] [Module ℝ H]
    {n k : ℕ} (X : Fin n → H) (hkn : k ≤ n) (σ : Equiv.Perm (Fin n)) :
    permSampleMean X k σ =
      (k : ℝ)⁻¹ • ∑ i : Fin k, X (σ ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩) := by
  rw [permSampleMean_def]; congr 1; rw [← Finset.sum_filter]; symm
  refine Finset.sum_nbij (fun i : Fin k ↦ ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun _ _ _ _ heq ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq))
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma card_filter_lt_eq {n k : ℕ} (hkn : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).card = k :=
  (Finset.card_nbij (fun i : Fin n ↦ i.val)
    (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
    fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hkn⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩).trans
    (Finset.card_range k)

private lemma inv_fact_smul_sum_perm_apply {H : Type*} [AddCommGroup H] [Module ℝ H]
    {n : ℕ} (hn : 1 ≤ n) (f : Fin n → H) (i : Fin n) :
    ((Nat.factorial n : ℝ))⁻¹ • ∑ σ : Equiv.Perm (Fin n), f (σ i) =
      (n : ℝ)⁻¹ • ∑ j : Fin n, f j := by
  have hns : n • ∑ σ : Equiv.Perm (Fin n), f (σ i) = Nat.factorial n • ∑ j : Fin n, f j := calc
    n • ∑ σ : Equiv.Perm (Fin n), f (σ i)
        = ∑ _j : Fin n, ∑ σ : Equiv.Perm (Fin n), f (σ i) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    _ = ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), f (σ j) := Finset.sum_congr rfl fun j _ ↦
          Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun σ ↦ by simp
    _ = ∑ _σ : Equiv.Perm (Fin n), ∑ j : Fin n, f j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun σ _ ↦ Fintype.sum_equiv σ _ _ fun _ ↦ rfl
    _ = Nat.factorial n • ∑ j : Fin n, f j := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf0 : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcast := congrArg (fun x : H ↦ ((n : ℝ) * (Nat.factorial n : ℝ))⁻¹ • x) hns
  simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at hcast
  rwa [show ((n : ℝ) * (Nat.factorial n : ℝ))⁻¹ * n = ((Nat.factorial n : ℝ))⁻¹ by field_simp,
    show ((n : ℝ) * (Nat.factorial n : ℝ))⁻¹ * Nat.factorial n = (n : ℝ)⁻¹ by field_simp]
    at hcast

private lemma sum_perm_inner_offdiag {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (Y : Fin n → H) (hY : ∑ a : Fin n, Y a = 0) {i j : Fin n} (hij : i ≠ j) :
    ((n : ℝ) - 1) * ∑ σ : Equiv.Perm (Fin n), ⟪Y (σ i), Y (σ j)⟫ =
      - ∑ σ : Equiv.Perm (Fin n), ‖Y (σ i)‖ ^ 2 := by
  have heq : ∀ j' ∈ Finset.univ.erase i, ∑ σ : Equiv.Perm (Fin n), ⟪Y (σ i), Y (σ j')⟫ =
      ∑ σ : Equiv.Perm (Fin n), ⟪Y (σ i), Y (σ j)⟫ := fun j' hj' ↦
    Fintype.sum_equiv (Equiv.mulRight (Equiv.swap j' j)) _ _ fun σ ↦ by
      simp [Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hj').1.symm hij]
  have hcard : ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt), Nat.cast_one]
  calc ((n : ℝ) - 1) * ∑ σ : Equiv.Perm (Fin n), ⟪Y (σ i), Y (σ j)⟫
      = ∑ σ : Equiv.Perm (Fin n), ⟪Y (σ i), ∑ j' ∈ Finset.univ.erase i, Y (σ j')⟫ := by
        rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl heq,
          Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ (inner_sum _ _ _).symm
    _ = ∑ σ : Equiv.Perm (Fin n), ⟪Y (σ i), - Y (σ i)⟫ := Finset.sum_congr rfl fun σ _ ↦
        congrArg (⟪Y (σ i), ·⟫) <| eq_neg_of_add_eq_zero_right <| by
          rw [Finset.add_sum_erase Finset.univ (fun j' ↦ Y (σ j')) (Finset.mem_univ i),
            Fintype.sum_equiv σ _ _ fun _ ↦ rfl, hY]
    _ = - ∑ σ : Equiv.Perm (Fin n), ‖Y (σ i)‖ ^ 2 := by
        simp [inner_neg_right, Finset.sum_neg_distrib]

/-- The average of `permSampleMean X k σ` over all permutations `σ : Equiv.Perm (Fin n)` equals
the full sample mean `xBar`. -/
theorem xavelem_mean {H : Type*} [AddCommGroup H] [Module ℝ H] {n k : ℕ}
    (X : Fin n → H) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((Nat.factorial n : ℝ))⁻¹ • ∑ σ : Equiv.Perm (Fin n), permSampleMean X k σ =
      (n : ℝ)⁻¹ • ∑ i : Fin n, X i := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < k)
  simp_rw [show ∀ σ : Equiv.Perm (Fin n), permSampleMean X k σ = (k : ℝ)⁻¹ • ∑ i ∈ S, X (σ i)
      from fun σ ↦ by rw [permSampleMean_def, Finset.sum_filter], ← Finset.smul_sum]
  rw [smul_comm ((Nat.factorial n : ℝ))⁻¹ (k : ℝ)⁻¹, Finset.sum_comm, Finset.smul_sum,
    Finset.sum_congr rfl fun i _ ↦ inv_fact_smul_sum_perm_apply (hk.trans hkn) X i,
    Finset.sum_const, card_filter_lt_eq hkn, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hk0, one_smul]

/-- Cleared-denominator variance identity for uniform sampling without replacement, valid for all
`1 ≤ k ≤ n` (including `n = 1`). -/
theorem xavelem_var_cleared {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n k : ℕ} (X : Fin n → H) (hk : 1 ≤ k) (hkn : k ≤ n) :
    let xBar := (n : ℝ)⁻¹ • ∑ i : Fin n, X i
    let sigmaSq := (n : ℝ)⁻¹ * ∑ i : Fin n, ‖X i - xBar‖ ^ 2
    (k : ℝ) * ((n : ℝ) - 1) *
        (((Nat.factorial n : ℝ))⁻¹ *
          ∑ σ : Equiv.Perm (Fin n), ‖permSampleMean X k σ - xBar‖ ^ 2) =
      ((n : ℝ) - k) * sigmaSq := by
  intro xBar sigmaSq
  have hn : 1 ≤ n := hk.trans hkn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf0 : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  let Y : Fin n → H := fun i ↦ X i - xBar
  have hY_sum : ∑ i : Fin n, Y i = 0 := by
    simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, xBar, smul_smul, mul_inv_cancel₀ hn0, one_smul, sub_self]
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < k)
  have hScard : S.card = k := card_filter_lt_eq hkn
  have hnorm_sq : ∀ σ : Equiv.Perm (Fin n), ‖permSampleMean X k σ - xBar‖ ^ 2 =
      (k : ℝ)⁻¹ ^ 2 * ∑ i ∈ S, ∑ j ∈ S, ⟪Y (σ i), Y (σ j)⟫ := fun σ ↦ by
    have hxB : xBar = (k : ℝ)⁻¹ • ∑ _i ∈ S, xBar := by
      rw [Finset.sum_const, hScard, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hk0, one_smul]
    rw [show permSampleMean X k σ - xBar = (k : ℝ)⁻¹ • ∑ i ∈ S, Y (σ i) by
        conv_lhs => rw [permSampleMean_def, ← Finset.sum_filter, hxB, ← smul_sub,
          ← Finset.sum_sub_distrib],
      norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, ← real_inner_self_eq_norm_sq,
      sum_inner]; exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _)
  have hdiag : ∀ i : Fin n,
      ∑ σ : Equiv.Perm (Fin n), ‖Y (σ i)‖ ^ 2 = (Nat.factorial n : ℝ) * sigmaSq := fun i ↦ by
    have h0 := inv_fact_smul_sum_perm_apply hn (fun a : Fin n ↦ ‖Y a‖ ^ 2) i
    simp only [smul_eq_mul] at h0; dsimp only [Y, sigmaSq] at h0 ⊢; rw [← h0]; field_simp
  set T : ℝ := ∑ σ : Equiv.Perm (Fin n), ∑ i ∈ S, ∑ j ∈ S, ⟪Y (σ i), Y (σ j)⟫
  have hsum_ij :
      ((n : ℝ) - 1) * T = (k : ℝ) * ((n : ℝ) - k) * (Nat.factorial n : ℝ) * sigmaSq := by
    have houter : ∀ i ∈ S, ((n : ℝ) - 1) * ∑ j ∈ S, ∑ σ : Equiv.Perm (Fin n), ⟪Y (σ i), Y (σ j)⟫ =
        ((n : ℝ) - k) * (Nat.factorial n : ℝ) * sigmaSq := fun i hi ↦ by
      rw [← Finset.add_sum_erase S _ hi, mul_add,
        show ((n : ℝ) - 1) * ∑ σ : Equiv.Perm (Fin n), ⟪Y (σ i), Y (σ i)⟫ =
          ((n : ℝ) - 1) * ((Nat.factorial n : ℝ) * sigmaSq) by
          simpa only [real_inner_self_eq_norm_sq] using congrArg (((n : ℝ) - 1) * ·) (hdiag i),
        Finset.mul_sum, Finset.sum_congr rfl fun j hj ↦ by
          rw [sum_perm_inner_offdiag Y hY_sum (Finset.ne_of_mem_erase hj).symm, hdiag i],
        Finset.sum_const, Finset.card_erase_of_mem hi, hScard, nsmul_eq_mul,
        Nat.cast_sub hk, Nat.cast_one]; ring
    dsimp only [T]; rw [Finset.sum_comm]
    conv_lhs => arg 2; arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.mul_sum, Finset.sum_congr rfl houter, Finset.sum_const, hScard, nsmul_eq_mul]; ring
  simp_rw [hnorm_sq, ← Finset.mul_sum]
  rw [show (k : ℝ) * ((n : ℝ) - 1) * (((Nat.factorial n : ℝ))⁻¹ * ((k : ℝ)⁻¹ ^ 2 * T)) =
      (k : ℝ) * (k : ℝ)⁻¹ ^ 2 * (Nat.factorial n : ℝ)⁻¹ * (((n : ℝ) - 1) * T) by ring, hsum_ij]
  field_simp

/-- For `2 ≤ n` and `1 ≤ k ≤ n`, the variance of `permSampleMean X k σ` over uniform permutations
is `(n - k) / (k * (n - 1)) * σ²`. -/
theorem xavelem_var {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n k : ℕ} (X : Fin n → H) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    let xBar := (n : ℝ)⁻¹ • ∑ i : Fin n, X i
    let sigmaSq := (n : ℝ)⁻¹ * ∑ i : Fin n, ‖X i - xBar‖ ^ 2
    ((Nat.factorial n : ℝ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), ‖permSampleMean X k σ - xBar‖ ^ 2 =
      ((n : ℝ) - k) / ((k : ℝ) * ((n : ℝ) - 1)) * sigmaSq := by
  have hcl := xavelem_var_cleared X hk hkn; dsimp only at hcl ⊢
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (Nat.cast_pos.mpr hk).ne'
    (by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]))]; linarith

/-- Mean and variance identities for `permSampleMean X k σ` integrated against
`(ProbabilityTheory.uniformPermPMF n).toMeasure`. -/
theorem xavelem_pmf {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n k : ℕ} (X : Fin n → H) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    let xBar := (n : ℝ)⁻¹ • ∑ i : Fin n, X i
    let sigmaSq := (n : ℝ)⁻¹ * ∑ i : Fin n, ‖X i - xBar‖ ^ 2
    ∫ σ, permSampleMean X k σ ∂(ProbabilityTheory.uniformPermPMF n).toMeasure = xBar ∧
      ∫ σ, ‖permSampleMean X k σ - xBar‖ ^ 2
        ∂(ProbabilityTheory.uniformPermPMF n).toMeasure =
        ((n : ℝ) - k) / ((k : ℝ) * ((n : ℝ) - 1)) * sigmaSq :=
  ⟨by rw [integral_uniformPermPMF]; exact xavelem_mean X hk hkn,
    by rw [integral_uniformPermPMF_real]; exact xavelem_var X hn hk hkn⟩

private def tailShiftPerm (n k : ℕ) (hk : k < n) : Equiv.Perm (Fin n) where
  toFun i := if h : i.val + k < n then ⟨i.val + k, h⟩ else ⟨i.val + k - n, by omega⟩
  invFun j := if h : k ≤ j.val then ⟨j.val - k, by omega⟩ else ⟨j.val + (n - k), by omega⟩
  left_inv i := by ext; simp only [apply_dite Fin.val]; split_ifs <;> omega
  right_inv j := by ext; simp only [apply_dite Fin.val]; split_ifs <;> omega

private lemma tailShiftPerm_lt_iff {n k : ℕ} (hk : k < n) (i : Fin n) :
    k ≤ (tailShiftPerm n k hk i).val ↔ i.val < n - k := by
  dsimp only [tailShiftPerm, Equiv.coe_fn_mk]; split_ifs <;> simp <;> omega

private lemma sum_tail_eq_sum_permSampleMean {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n k : ℕ} (X : Fin n → H) (hk : k < n) :
    ∑ σ : Equiv.Perm (Fin n), ‖∑ i : Fin n, if k ≤ i.val then X (σ i) else 0‖ ^ 2 =
      ((n - k : ℕ) : ℝ) ^ 2 *
        ∑ σ : Equiv.Perm (Fin n), ‖permSampleMean X (n - k) σ‖ ^ 2 := by
  have hm_ne : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hperm : ∑ σ : Equiv.Perm (Fin n), ‖∑ i : Fin n, if k ≤ i.val then X (σ i) else 0‖ ^ 2 =
      ∑ σ : Equiv.Perm (Fin n), ‖∑ i : Fin n, if i.val < n - k then X (σ i) else 0‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.mulRight (tailShiftPerm n k hk)) _ _ fun σ ↦ congrArg (· ^ 2) <|
      congrArg norm <| (Fintype.sum_equiv (tailShiftPerm n k hk) _ _ fun j ↦ by
        simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, tailShiftPerm_lt_iff hk j]).symm
  rw [hperm, Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [show ∑ i : Fin n, (if i.val < n - k then X (σ i) else 0) =
      ((n - k : ℕ) : ℝ) • permSampleMean X (n - k) σ by
    rw [permSampleMean_def, smul_smul, mul_inv_cancel₀ hm_ne, one_smul],
    norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_pow]

/-- Exact variance decomposition for the tail sum `∑_{i=k}^{n-1} X_{σ(i)}`. -/
theorem xavelem_tail_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n k : ℕ} (X : Fin n → H) (hn : 2 ≤ n) (hk : k < n) :
    let xBar := (n : ℝ)⁻¹ • ∑ i : Fin n, X i
    let sigmaSq := (n : ℝ)⁻¹ * ∑ i : Fin n, ‖X i - xBar‖ ^ 2
    ((Nat.factorial n : ℝ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), ‖∑ i : Fin n, if k ≤ i.val then X (σ i) else 0‖ ^ 2 =
      ((n : ℝ) - k) ^ 2 * ‖xBar‖ ^ 2 + ((n : ℝ) - k) * (k : ℝ) / ((n : ℝ) - 1) * sigmaSq := by
  intro xBar sigmaSq
  have hmean := xavelem_mean X (by omega : 1 ≤ n - k) (Nat.sub_le n k)
  have hvar := xavelem_var X hn (by omega : 1 ≤ n - k) (Nat.sub_le n k); dsimp only at hvar
  have hf0 : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsm : ∑ σ : Equiv.Perm (Fin n), permSampleMean X (n - k) σ =
      (Nat.factorial n : ℝ) • xBar := by
    dsimp only [xBar]; rw [← hmean, smul_smul, mul_inv_cancel₀ hf0, one_smul]
  have hsq_sum : ∑ σ : Equiv.Perm (Fin n), ‖permSampleMean X (n - k) σ‖ ^ 2 =
      (Nat.factorial n : ℝ) * ‖xBar‖ ^ 2 +
        ∑ σ : Equiv.Perm (Fin n), ‖permSampleMean X (n - k) σ - xBar‖ ^ 2 := by
    simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← sum_inner, hsm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  rw [sum_tail_eq_sum_permSampleMean X hk, mul_left_comm, hsq_sum, mul_add, ← mul_assoc,
    inv_mul_cancel₀ hf0, one_mul, hvar, Nat.cast_sub hk.le]; dsimp only [xBar, sigmaSq]
  field_simp [sub_ne_zero.mpr (by exact_mod_cast hk.ne' : (n : ℝ) ≠ k),
    show (n : ℝ) - 1 ≠ 0 by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]]
  ring

/-- Equality between the `if k ≤ i.val` tail sum on `Fin n` and the `Finset.Ico k n` sum. -/
theorem sum_ite_le_eq_sum_Ico {H : Type*} [AddCommMonoid H] {n k : ℕ}
    (X : Fin n → H) (σ : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, if k ≤ i.val then X (σ i) else 0) =
      ∑ i ∈ Finset.Ico k n, if hi : i < n then X (σ ⟨i, hi⟩) else 0 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_nbij (fun i : Fin n ↦ i.val)
    (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
    fun i _ ↦ by simp [i.isLt]

private lemma six_mul_sum_rev_sq_range (n : ℕ) :
    6 * ∑ k ∈ Finset.range n, ((n : ℝ) - k) ^ 2 = (n : ℝ) * (n + 1) * (2 * n + 1) := by
  induction n with | zero => simp | succ n ih =>
    rw [Finset.sum_range_succ', Nat.cast_zero, sub_zero, show ∑ k ∈ Finset.range n,
      (((n + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) ^ 2 = ∑ k ∈ Finset.range n, ((n : ℝ) - k) ^ 2 from
        Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring, mul_add, ih]; push_cast; ring

private lemma six_mul_sum_mul_sub_range (n : ℕ) :
    6 * ∑ k ∈ Finset.range n, ((n : ℝ) - k) * (k : ℝ) =
      ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) := by
  induction n with | zero => simp | succ n ih =>
    have htri : 6 * ∑ k ∈ Finset.range n, (k : ℝ) = 3 * ((n : ℝ) - 1) * (n : ℝ) := by
      clear ih; induction n with
      | zero => simp | succ m ihm => rw [Finset.sum_range_succ, mul_add, ihm]; push_cast; ring
    rw [Finset.sum_range_succ, show ∑ k ∈ Finset.range n, (((n + 1 : ℕ) : ℝ) - k) * k =
      ∑ k ∈ Finset.range n, ((n : ℝ) - k) * k + ∑ k ∈ Finset.range n, (k : ℝ) by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring,
      mul_add, mul_add, ih, htri]; push_cast; ring

/-- For `2 ≤ n`, summing the second moments of uniform-permutation tail sums over
`k ∈ Finset.range n` yields at most `(3 * n / 4) * ‖∑ i, X i‖ ^ 2 + (n ^ 2 / 4) * σ²`. -/
theorem xavelem_tail_sum_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (X : Fin n → H) (hn : 2 ≤ n) :
    let xBar := (n : ℝ)⁻¹ • ∑ i : Fin n, X i
    let sigmaSq := (n : ℝ)⁻¹ * ∑ i : Fin n, ‖X i - xBar‖ ^ 2
    ∑ k ∈ Finset.range n, ((Nat.factorial n : ℝ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), ‖∑ i : Fin n, if k ≤ i.val then X (σ i) else 0‖ ^ 2 ≤
      (3 * (n : ℝ) / 4) * ‖∑ i : Fin n, X i‖ ^ 2 + ((n : ℝ) ^ 2 / 4) * sigmaSq := by
  intro xBar sigmaSq
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsum_eq : ∑ k ∈ Finset.range n, ((Nat.factorial n : ℝ))⁻¹ *
      ∑ σ : Equiv.Perm (Fin n), ‖∑ i : Fin n, if k ≤ i.val then X (σ i) else 0‖ ^ 2 =
      ((n : ℝ) * (n + 1) * (2 * n + 1) / 6 * (n : ℝ)⁻¹ ^ 2) * ‖∑ i : Fin n, X i‖ ^ 2 +
        ((n : ℝ) * (n + 1) / 6) * sigmaSq := by
    dsimp only [xBar, sigmaSq]
    rw [Finset.sum_congr rfl fun k hk ↦ xavelem_tail_eq X hn (Finset.mem_range.mp hk),
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      show ∑ k ∈ Finset.range n, ((n : ℝ) - k) ^ 2 = (n : ℝ) * (n + 1) * (2 * n + 1) / 6 by
        linarith [six_mul_sum_rev_sq_range n],
      show ∑ k ∈ Finset.range n, ((n : ℝ) - k) * (k : ℝ) / ((n : ℝ) - 1) =
        (n : ℝ) * (n + 1) / 6 by
        rw [← Finset.sum_div, div_eq_iff (by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn])]
        linarith [six_mul_sum_mul_sub_range n],
      show ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i‖ ^ 2 = (n : ℝ)⁻¹ ^ 2 * ‖∑ i : Fin n, X i‖ ^ 2 by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow]]
    ring
  have hcoeff1 : (n : ℝ) * (n + 1) * (2 * n + 1) / 6 * (n : ℝ)⁻¹ ^ 2 ≤ 3 * (n : ℝ) / 4 := by
    rw [show (n : ℝ) * (n + 1) * (2 * n + 1) / 6 * (n : ℝ)⁻¹ ^ 2 =
        ((n : ℝ) + 1) * (2 * n + 1) / (6 * n) by field_simp [hn_pos.ne'],
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
  rw [hsum_eq]
  exact add_le_add (mul_le_mul_of_nonneg_right hcoeff1 (sq_nonneg _))
    (mul_le_mul_of_nonneg_right
      (by nlinarith [show (2 : ℝ) ≤ n by exact_mod_cast hn] :
        (n : ℝ) * (n + 1) / 6 ≤ (n : ℝ) ^ 2 / 4)
      (mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

/-- Integral form of `xavelem_tail_sum_sq` under `(ProbabilityTheory.uniformPermPMF n).toMeasure`.
-/
theorem xavelem_tail_sum_sq_integral {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (X : Fin n → H) (hn : 2 ≤ n) :
    let xBar := (n : ℝ)⁻¹ • ∑ i : Fin n, X i
    let sigmaSq := (n : ℝ)⁻¹ * ∑ i : Fin n, ‖X i - xBar‖ ^ 2
    ∑ k ∈ Finset.range n,
        ∫ σ, ‖∑ i : Fin n, if k ≤ i.val then X (σ i) else 0‖ ^ 2
          ∂(ProbabilityTheory.uniformPermPMF n).toMeasure ≤
      (3 * (n : ℝ) / 4) * ‖∑ i : Fin n, X i‖ ^ 2 + ((n : ℝ) ^ 2 / 4) * sigmaSq := by
  simp_rw [integral_uniformPermPMF_real]; exact xavelem_tail_sum_sq X hn

end XaveLem

/-! ### Lemma `usseq`: running-maximum bound for quadratic sequence recursions -/

section UsSeq

/-- Running-maximum quadratic sequence bound: if a nonnegative sequence `u` satisfies
`u 0 ^ 2 ≤ S 0` and `u T ^ 2 ≤ S T + ∑ t=1^T lam t * u t` for `1 ≤ T` with `S` monotone and
`lam ≥ 0`, then `u T ≤ (1 / 2) * ∑ t=1^T lam t + √(S T + ((1 / 2) * ∑ t=1^T lam t)^2)` for all `T`.
-/
theorem usseq {u S lam : ℕ → ℝ} (hu_nonneg : ∀ t, 0 ≤ u t) (hS_mono : Monotone S)
    (h0 : u 0 ^ 2 ≤ S 0) (hlam_nonneg : ∀ t, 0 ≤ lam t)
    (hrec : ∀ T, 1 ≤ T → u T ^ 2 ≤ S T + ∑ t ∈ Finset.Icc 1 T, lam t * u t) (T : ℕ) :
    u T ≤ (1 / 2) * ∑ t ∈ Finset.Icc 1 T, lam t +
      Real.sqrt (S T + ((1 / 2) * ∑ t ∈ Finset.Icc 1 T, lam t) ^ 2) := by
  have hne : (Finset.Iic T).Nonempty := ⟨0, Finset.mem_Iic.mpr (Nat.zero_le T)⟩
  set v : ℝ := (Finset.Iic T).sup' hne u
  have huT_le : u T ≤ v := Finset.le_sup' u (Finset.mem_Iic.mpr le_rfl)
  have hv_nonneg : 0 ≤ v := (hu_nonneg T).trans huT_le
  obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_sup' hne u
  have hkT : k ≤ T := Finset.mem_Iic.mp hk_mem
  have hv_sq : v ^ 2 ≤ S T + (∑ t ∈ Finset.Icc 1 T, lam t) * v := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · linarith [hS_mono (Nat.zero_le T), show v ^ 2 = u 0 ^ 2 by rw [← hk_eq],
        mul_nonneg (Finset.sum_nonneg (s := Finset.Icc 1 T) fun t _ ↦ hlam_nonneg t) hv_nonneg]
    · have hsum_k : ∑ t ∈ Finset.Icc 1 k, lam t * u t ≤ (∑ t ∈ Finset.Icc 1 T, lam t) * v :=
        (Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' u (Finset.mem_Iic.mpr ((Finset.mem_Icc.mp ht).2.trans hkT)))
          (hlam_nonneg t)).trans <| (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right hkT) fun t _ _ ↦
          mul_nonneg (hlam_nonneg t) hv_nonneg).trans_eq (Finset.sum_mul _ _ _).symm
      linarith [hrec k hk_pos, hS_mono hkT, show v ^ 2 = u k ^ 2 by rw [← hk_eq]]
  set B : ℝ := (1 / 2) * ∑ t ∈ Finset.Icc 1 T, lam t
  have hcomp : (v - B) ^ 2 ≤ S T + B ^ 2 := by
    rw [show ∑ t ∈ Finset.Icc 1 T, lam t = 2 * B by simp only [B]; ring] at hv_sq
    linarith [show (v - B) ^ 2 = v ^ 2 - 2 * B * v + B ^ 2 by ring]
  linarith [Real.le_sqrt_of_sq_le hcomp]

end UsSeq

end Papers.arxiv_2111_03820
