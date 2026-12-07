module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai, Xibi Chen,
   Changhao Liu, Fan Yang, Robert Schober, H. Vincent Poor, "Active RIS vs. Passive RIS: Which
   Will Prevail in 6G?", arXiv:2103.15154 (v8), https://arxiv.org/abs/2103.15154, DOI:
   https://doi.org/10.1109/TCOMM.2022.3231893. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_15154.Alg1Convergence
public import Papers.arxiv_2103_15154.Alg2FixedZeta
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sequential Consensus Convergence of Algorithm 2

Formalizes the sequential penalty-continuation convergence of Algorithm 2 (Section VI-A),
building on `Alg1Convergence` and `Alg2FixedZeta`:
1. doubling penalty schedule `alg2DoublingZeta` (`ζ_t = 10^{-3} * 2^t → ∞`);
2. uniform Lipschitz / residual bounds along bounded trajectories;
3. sequential consensus theorem (`alg2_bounded_consensus_of_tendsto`) proving vanishing splitting
   residual, vanishing penalty term, and vanishing objective gap `q - f` as `ζ_t → ∞`;
4. non-degenerate `M = N = K = 2` witness with non-zero self-interference and linearly
   independent RIS-user channels (`exists_alg2_bounded_consensus_witness`).

## Main declarations

* `alg2DoublingZeta`, `alg2DoublingZeta_pos`, `alg2DoublingZeta_succ`,
  `tendsto_alg2DoublingZeta_atTop`
* `alg2_bounded_consensus_of_tendsto`, `exists_alg2_bounded_consensus_witness`,
  `exists_alg2_doubling_convergent_not_localOpt`

## Source correspondence

Corresponds to `ActiveRIS-double.tex` (`arXiv:2103.15154v8`):
* Section VI-A: Algorithm 2 large-`ζ` consensus with increasing penalty
  schedule (`alg2DoublingZeta`).

## Formalization Notes

* **Section VI-A (Algorithm 2 local-optimality claim)**: `alg2FixedZeta_tendsto_ciInf` and
  `alg2_bounded_consensus_of_tendsto` prove fixed-`ζ` descent and bounded-iterate consensus as
  `ζ_t → ∞`, while `exists_alg2_doubling_convergent_not_localOpt` constructs a non-degenerate
  `M = N = K = 2` Algorithm 2 trajectory (`φ⁰ = (φ')⁰ = ψ^{opt}`, `ζ_t = 10^{-3} · 2^t`) whose
  iterates converge to a consensus point `φ*` that is not a local minimizer of `(P_4)`.
-/

public section

namespace Papers.arxiv_2103_15154

private def alg2ScaleZ : ℤ := 100000000

private def alg2DivIvZ (a b c d : ℤ) : ℤ × ℤ :=
  let l1 := a / c
  let l2 := a / d
  let l3 := b / c
  let l4 := b / d
  let u1 := -((-a) / c)
  let u2 := -((-a) / d)
  let u3 := -((-b) / c)
  let u4 := -((-b) / d)
  (min (min l1 l2) (min l3 l4), max (max u1 u2) (max u3 u4))

private def alg2StepIvZ (t : ℕ) (st : ℤ × ℤ × ℤ × ℤ × Bool) : ℤ × ℤ × ℤ × ℤ × Bool :=
  let D := alg2ScaleZ
  let halfD : ℤ := 50000000
  let lo_p := st.1
  let lo_q := st.2.2.1
  let hi_q := st.2.2.2.1
  let ok := st.2.2.2.2
  let zn : ℤ := (2 : ℤ) ^ t
  let zd : ℤ := 1000
  let num_lo := (zn * D * lo_q - zd * D * (D + hi_q)) * D
  let num_hi := (zn * D * hi_q - zd * D * (D + lo_q)) * D
  let den_lo := (D + lo_q) ^ 2 * zd + zn * (D * D)
  let den_hi := (D + hi_q) ^ 2 * zd + zn * (D * D)
  let p_iv := alg2DivIvZ num_lo num_hi den_lo den_hi
  let n_lo_p := p_iv.1
  let n_hi_p := p_iv.2
  let c1 := n_lo_p + halfD
  let c2 := n_hi_p + halfD
  let sq_max := max (c1 ^ 2) (c2 ^ 2)
  let sq_min := if c1 ≤ 0 ∧ 0 ≤ c2 then (0 : ℤ) else min (c1 ^ 2) (c2 ^ 2)
  let poly_lo := halfD ^ 2 - sq_max
  let poly_hi := halfD ^ 2 - sq_min
  let qnum_lo := (zn * D * n_lo_p + zd * poly_lo) * D
  let qnum_hi := (zn * D * n_hi_p + zd * poly_hi) * D
  let qden_lo := (if n_hi_p ≤ 0 then n_hi_p ^ 2 else (0 : ℤ)) * zd + zn * (D * D)
  let qden_hi := max (n_lo_p ^ 2) (n_hi_p ^ 2) * zd + zn * (D * D)
  let q_iv := alg2DivIvZ qnum_lo qnum_hi qden_lo qden_hi
  let n_lo_q := q_iv.1
  let n_hi_q := q_iv.2
  let ok_next := decide (ok = true ∧ 0 ≤ D + lo_q ∧ n_hi_p ≤ 0 ∧ -D ≤ lo_p ∧
    -D ≤ n_lo_p ∧ -D ≤ n_lo_q ∧ n_hi_q ≤ 0)
  (n_lo_p, n_hi_p, n_lo_q, n_hi_q, ok_next)

private def alg2RunIvZ : ℕ → ℤ × ℤ × ℤ × ℤ × Bool
  | 0 => (-alg2ScaleZ, -alg2ScaleZ, -alg2ScaleZ, -alg2ScaleZ, true)
  | t + 1 => alg2StepIvZ t (alg2RunIvZ t)

noncomputable section

open Filter
open scoped Topology ComplexOrder Matrix

/-- Algorithm 2 doubling penalty schedule `ζ_t = 10^{-3} * 2^t`. -/
def alg2DoublingZeta (t : ℕ) : ℝ :=
  (1e-3 : ℝ) * (2 : ℝ) ^ t

lemma alg2DoublingZeta_def :
    alg2DoublingZeta = fun t : ℕ ↦ (1e-3 : ℝ) * (2 : ℝ) ^ t := by rfl

@[simp] lemma alg2DoublingZeta_apply (t : ℕ) :
    alg2DoublingZeta t = (1e-3 : ℝ) * (2 : ℝ) ^ t := by rfl

lemma alg2DoublingZeta_pos (t : ℕ) : 0 < alg2DoublingZeta t := by
  rw [alg2DoublingZeta_apply]
  positivity

lemma alg2DoublingZeta_succ (t : ℕ) :
    alg2DoublingZeta (t + 1) = 2 * alg2DoublingZeta t := by
  rw [alg2DoublingZeta_apply, alg2DoublingZeta_apply]
  ring

/-- Doubling penalty schedule `ζ_t = 10^{-3} * 2^t` diverges to `∞`. -/
theorem tendsto_alg2DoublingZeta_atTop : Tendsto alg2DoublingZeta atTop atTop := by
  rw [alg2DoublingZeta_def]
  exact Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

private lemma tendsto_pen_and_vecNormSq_of_sq_bound {α : Type*} {l : Filter α} {N : ℕ}
    (C : ℝ) {ζ : α → ℝ} (hζ_pos : ∀ᶠ a in l, 0 < ζ a) (hζ_top : Tendsto ζ l atTop)
    {u v : α → Fin N → ℂ}
    (hbd : ∀ᶠ a in l, (ζ a) ^ 2 * vecNormSq (u a - v a) ≤ C) :
    Tendsto (fun a ↦ ζ a * vecNormSq (u a - v a)) l (𝓝 0) ∧
      Tendsto (fun a ↦ vecNormSq (u a - v a)) l (𝓝 0) := by
  have hpen : Tendsto (fun a ↦ ζ a * vecNormSq (u a - v a)) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop hζ_top : Tendsto (fun a ↦ C / ζ a) l (𝓝 0))
      (hζ_pos.mono fun _ ha ↦ mul_nonneg ha.le (vecNormSq_nonneg _)) ?_
    filter_upwards [hζ_pos, hbd] with a ha hba
    rw [le_div_iff₀ ha]
    nlinarith
  have hsq : Tendsto (fun a ↦ vecNormSq (u a - v a)) l (𝓝 0) := by
    have hζ2 : Tendsto (fun a ↦ (ζ a) ^ 2) l atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hζ_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop hζ2 : Tendsto (fun a ↦ C / (ζ a) ^ 2) l (𝓝 0))
      (Eventually.of_forall fun _ ↦ vecNormSq_nonneg _) ?_
    filter_upwards [hζ_pos, hbd] with a ha hba
    rw [le_div_iff₀ (pow_pos ha 2), mul_comm]
    exact hba
  exact ⟨hpen, hsq⟩

private lemma siMatrixHk_mulVec_norm_le (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) {R : ℝ} (hR : 0 ≤ R) {φ : Fin sys.N → ℂ}
    (hφ : ∀ i, ‖φ i‖ ≤ R) (k : Fin sys.K) (i : Fin sys.N) :
    ‖((siMatrixHk sys H k)ᴴ *ᵥ φ) i‖ ≤
      (∑ k' : Fin sys.K, ∑ i' : Fin sys.N, ∑ j : Fin sys.N, ‖siMatrixHk sys H k' j i'‖) * R := by
  let M : ℝ := ∑ k' : Fin sys.K, ∑ i' : Fin sys.N, ∑ j : Fin sys.N, ‖siMatrixHk sys H k' j i'‖
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∑ j : Fin sys.N, ‖star (siMatrixHk sys H k j i) * φ j‖ ≤
      (∑ j : Fin sys.N, ‖siMatrixHk sys H k j i‖) * R := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_left (hφ j) (norm_nonneg _)
  have hsumk : ∑ j : Fin sys.N, ‖siMatrixHk sys H k j i‖ ≤ M := by
    have hi : ∑ j : Fin sys.N, ‖siMatrixHk sys H k j i‖ ≤
        ∑ i' : Fin sys.N, ∑ j : Fin sys.N, ‖siMatrixHk sys H k j i'‖ :=
      Finset.single_le_sum (f := fun i' ↦ ∑ j : Fin sys.N, ‖siMatrixHk sys H k j i'‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    have hk : ∑ i' : Fin sys.N, ∑ j : Fin sys.N, ‖siMatrixHk sys H k j i'‖ ≤ M :=
      Finset.single_le_sum (f := fun k' ↦ ∑ i' : Fin sys.N, ∑ j : Fin sys.N,
          ‖siMatrixHk sys H k' j i'‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ k)
    exact hi.trans hk
  exact hterm.trans (mul_le_mul_of_nonneg_right hsumk hR)

private lemma siBilinCostF_sub_siCostF_le (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt : Fin sys.N → ℂ) {R : ℝ} (hR : 0 ≤ R)
    {u v : Fin sys.N → ℂ} (hu : ∀ i, ‖u i‖ ≤ R) :
    let L : ℝ :=
      (∑ k : Fin sys.K, ∑ i : Fin sys.N, ∑ j : Fin sys.N, ‖siMatrixHk sys H k j i‖) * R
    let B₀ : ℝ := R + L * R + ∑ i : Fin sys.N, ‖ψOpt i‖
    |siBilinCostF sys H ψOpt u v - siCostF sys H ψOpt u| ≤
      L ^ 2 * vecNormSq (v - u) +
        2 * L * B₀ * Real.sqrt ((sys.N : ℝ) * vecNormSq (v - u)) := by
  intro L B₀
  have hL : 0 ≤ L := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hR
  have hB₀ : 0 ≤ B₀ := add_nonneg (add_nonneg hR (mul_nonneg hL hR))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hHk (k : Fin sys.K) (i : Fin sys.N) : ‖((siMatrixHk sys H k)ᴴ *ᵥ u) i‖ ≤ L :=
    siMatrixHk_mulVec_norm_le sys H hR hu k i
  by_cases hK : sys.K = 0
  · have hzero : siBilinCostF sys H ψOpt u v = 0 := by rw [siBilinCostF_apply]; simp [hK]
    have hzero' : siCostF sys H ψOpt u = 0 := by rw [siCostF_apply]; simp [hK]
    rw [hzero, hzero', sub_self, abs_zero]
    have := vecNormSq_nonneg (v - u)
    positivity
  · have hK_pos : (0 : ℝ) < sys.K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    rw [← siBilinCostF_diag sys H ψOpt u, siBilinCostF_apply, siBilinCostF_apply,
      ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (div_pos one_pos hK_pos)]
    have huser (k : Fin sys.K) :
        |vecNormSq (u + Matrix.diagonal v *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ u) - ψOpt) -
          vecNormSq (u + Matrix.diagonal u *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ u) - ψOpt)| ≤
          L ^ 2 * vecNormSq (v - u) +
            2 * L * B₀ * Real.sqrt ((sys.N : ℝ) * vecNormSq (v - u)) := by
      let a := u + Matrix.diagonal v *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ u) - ψOpt
      let b := u + Matrix.diagonal u *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ u) - ψOpt
      change |vecNormSq a - vecNormSq b| ≤ _
      rw [vecNormSq_apply, vecNormSq_apply, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hcoord (i : Fin sys.N) : |‖a i‖ ^ 2 - ‖b i‖ ^ 2| ≤
          L ^ 2 * ‖(v - u) i‖ ^ 2 + 2 * L * B₀ * ‖(v - u) i‖ := by
        have hdiff : ‖a i - b i‖ ≤ L * ‖(v - u) i‖ := by
          have hd : a i - b i = ((siMatrixHk sys H k)ᴴ *ᵥ u) i * (v - u) i := by
            simp only [a, b, Pi.sub_apply, Pi.add_apply, Matrix.mulVec_diagonal]
            ring
          rw [hd, norm_mul]
          exact mul_le_mul_of_nonneg_right (hHk k i) (norm_nonneg _)
        have hb : ‖b i‖ ≤ B₀ := by
          simp only [b, Pi.sub_apply, Pi.add_apply, Matrix.mulVec_diagonal]
          have hψ : ‖ψOpt i‖ ≤ ∑ i' : Fin sys.N, ‖ψOpt i'‖ :=
            Finset.single_le_sum (f := fun i' ↦ ‖ψOpt i'‖) (fun _ _ ↦ norm_nonneg _)
              (Finset.mem_univ i)
          have hprod : ‖u i * ((siMatrixHk sys H k)ᴴ *ᵥ u) i‖ ≤ L * R := by
            rw [norm_mul, mul_comm]
            exact mul_le_mul (hHk k i) (hu i) (norm_nonneg _) hL
          exact (norm_sub_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add (hu i) hprod)) hψ)
        have hsq : |‖a i‖ ^ 2 - ‖b i‖ ^ 2| = |‖a i‖ - ‖b i‖| * (‖a i‖ + ‖b i‖) := by
          rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
            mul_comm]
        have hrev : |‖a i‖ - ‖b i‖| ≤ L * ‖(v - u) i‖ :=
          (abs_norm_sub_norm_le _ _).trans hdiff
        have hsum_ab : ‖a i‖ + ‖b i‖ ≤ L * ‖(v - u) i‖ + 2 * B₀ := by
          have ha : ‖a i‖ ≤ ‖a i - b i‖ + ‖b i‖ := by
            simpa [sub_add_cancel] using norm_add_le (a i - b i) (b i)
          linarith
        have hmul : |‖a i‖ - ‖b i‖| * (‖a i‖ + ‖b i‖) ≤
            (L * ‖(v - u) i‖) * (L * ‖(v - u) i‖ + 2 * B₀) :=
          mul_le_mul hrev hsum_ab (add_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg hL (norm_nonneg _))
        rw [hsq]
        linarith [show (L * ‖(v - u) i‖) * (L * ‖(v - u) i‖ + 2 * B₀) =
          L ^ 2 * ‖(v - u) i‖ ^ 2 + 2 * L * B₀ * ‖(v - u) i‖ by ring]
      have hsum_i : ∑ i : Fin sys.N, |‖a i‖ ^ 2 - ‖b i‖ ^ 2| ≤
          L ^ 2 * vecNormSq (v - u) + 2 * L * B₀ * ∑ i : Fin sys.N, ‖(v - u) i‖ := by
        refine (Finset.sum_le_sum fun i _ ↦ hcoord i).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, vecNormSq_apply]
      have hcs : ∑ i : Fin sys.N, ‖(v - u) i‖ ≤
          Real.sqrt ((sys.N : ℝ) * vecNormSq (v - u)) := by
        have hcs2 : (∑ i : Fin sys.N, (1 : ℝ) * ‖(v - u) i‖) ^ 2 ≤
            (∑ _i : Fin sys.N, (1 : ℝ) ^ 2) * ∑ i : Fin sys.N, ‖(v - u) i‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_one, ← vecNormSq_apply] at hcs2
        exact Real.le_sqrt_of_sq_le hcs2
      have h2LB : 0 ≤ 2 * L * B₀ := by positivity
      exact hsum_i.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs h2LB))
    have hsum_le : |∑ k : Fin sys.K,
        (vecNormSq (u + Matrix.diagonal v *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ u) - ψOpt) -
          vecNormSq (u + Matrix.diagonal u *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ u) - ψOpt))| ≤
        (sys.K : ℝ) * (L ^ 2 * vecNormSq (v - u) +
          2 * L * B₀ * Real.sqrt ((sys.N : ℝ) * vecNormSq (v - u))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ k : Fin sys.K, |vecNormSq (u + Matrix.diagonal v *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ u) - ψOpt) -
            vecNormSq (u + Matrix.diagonal u *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ u) - ψOpt)|
            ≤ ∑ _k : Fin sys.K, (L ^ 2 * vecNormSq (v - u) +
                2 * L * B₀ * Real.sqrt ((sys.N : ℝ) * vecNormSq (v - u))) :=
              Finset.sum_le_sum fun k _ ↦ huser k
        _ = (sys.K : ℝ) * _ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    calc
      1 / (sys.K : ℝ) * |∑ k : Fin sys.K,
          (vecNormSq (u + Matrix.diagonal v *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ u) - ψOpt) -
            vecNormSq (u + Matrix.diagonal u *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ u) - ψOpt))|
          ≤ 1 / (sys.K : ℝ) * ((sys.K : ℝ) * (L ^ 2 * vecNormSq (v - u) +
              2 * L * B₀ * Real.sqrt ((sys.N : ℝ) * vecNormSq (v - u)))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = L ^ 2 * vecNormSq (v - u) +
            2 * L * B₀ * Real.sqrt ((sys.N : ℝ) * vecNormSq (v - u)) := by
          field_simp [hK_pos.ne']

private lemma vecNormSq_siPhiPrimeConsensusResidual_le (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt : Fin sys.N → ℂ)
    {R : ℝ} (hR : 0 ≤ R) {u : Fin sys.N → ℂ} (hu : ∀ i, ‖u i‖ ≤ R) :
    let M : ℝ := ∑ k : Fin sys.K, ∑ i : Fin sys.N, ∑ j : Fin sys.N, ‖siMatrixHk sys H k j i‖
    let L : ℝ := M * R
    let D : ℝ := ∑ i : Fin sys.N, ‖ψOpt i‖ + R + L * R
    vecNormSq (siPhiPrimeConsensusResidual sys H ψOpt u) ≤ (sys.N : ℝ) * (L * D) ^ 2 := by
  intro M L D
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hL : 0 ≤ L := mul_nonneg hM hR
  have hD : 0 ≤ D := add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hR)
    (mul_nonneg hL hR)
  have hHk (k : Fin sys.K) (i : Fin sys.N) : ‖((siMatrixHk sys H k)ᴴ *ᵥ u) i‖ ≤ L :=
    siMatrixHk_mulVec_norm_le sys H hR hu k i
  have hv_le (k : Fin sys.K) (i : Fin sys.N) :
      ‖(ψOpt - u - siMatD sys H u k *ᵥ u) i‖ ≤ D := by
    simp only [Pi.sub_apply, siMatD_apply, Matrix.mulVec_diagonal]
    have h1a : ‖ψOpt i - u i‖ ≤ ‖ψOpt i‖ + ‖u i‖ := norm_sub_le _ _
    have h1b : ‖ψOpt i - u i - ((siMatrixHk sys H k)ᴴ *ᵥ u) i * u i‖ ≤
        ‖ψOpt i - u i‖ + ‖((siMatrixHk sys H k)ᴴ *ᵥ u) i * u i‖ := norm_sub_le _ _
    have h2 : ‖ψOpt i‖ ≤ ∑ i' : Fin sys.N, ‖ψOpt i'‖ :=
      Finset.single_le_sum (f := fun i' ↦ ‖ψOpt i'‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    have h4 : ‖((siMatrixHk sys H k)ᴴ *ᵥ u) i * u i‖ ≤ L * R := by
      rw [norm_mul]
      exact mul_le_mul (hHk k i) (hu i) (norm_nonneg _) hL
    linarith [hu i]
  have hcoord (i : Fin sys.N) : ‖siPhiPrimeConsensusResidual sys H ψOpt u i‖ ≤ L * D := by
    rw [siPhiPrimeConsensusResidual_apply]
    by_cases hK : sys.K = 0
    · have hzero : siPhiPrimeConsensusResidual sys H ψOpt u i = 0 := by
        rw [siPhiPrimeConsensusResidual_apply]
        simp [hK]
      rw [← siPhiPrimeConsensusResidual_apply, hzero, norm_zero]
      exact mul_nonneg hL hD
    · have hK_pos : (0 : ℝ) < sys.K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
      have hterm (k : Fin sys.K) :
          ‖((siMatD sys H u k)ᴴ *ᵥ (ψOpt - u - siMatD sys H u k *ᵥ u)) i‖ ≤ L * D := by
        have hvk : ‖(ψOpt - u - siMatD sys H u k *ᵥ u) i‖ ≤ D := hv_le k i
        rw [siMatD_apply, Matrix.diagonal_conjTranspose, Matrix.mulVec_diagonal,
          Pi.star_apply, norm_mul, norm_star]
        rw [siMatD_apply] at hvk
        exact mul_le_mul (hHk k i) hvk (norm_nonneg _) hL
      have hsum :
          ‖∑ k : Fin sys.K,
              ((siMatD sys H u k)ᴴ *ᵥ (ψOpt - u - siMatD sys H u k *ᵥ u)) i‖ ≤
            (sys.K : ℝ) * (L * D) := by
        refine (norm_sum_le _ _).trans ?_
        calc
          ∑ k : Fin sys.K,
              ‖((siMatD sys H u k)ᴴ *ᵥ (ψOpt - u - siMatD sys H u k *ᵥ u)) i‖
              ≤ ∑ _k : Fin sys.K, L * D := Finset.sum_le_sum fun k _ ↦ hterm k
          _ = (sys.K : ℝ) * (L * D) := by simp
      rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, norm_mul, norm_div, norm_one,
        Complex.norm_natCast]
      calc
        1 / (sys.K : ℝ) *
            ‖∑ k : Fin sys.K, ((siMatD sys H u k)ᴴ *ᵥ (ψOpt - u - siMatD sys H u k *ᵥ u)) i‖
            ≤ 1 / (sys.K : ℝ) * ((sys.K : ℝ) * (L * D)) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = L * D := by field_simp [hK_pos.ne']
  rw [vecNormSq_apply]
  have hLD : 0 ≤ L * D := mul_nonneg hL hD
  calc
    ∑ i : Fin sys.N, ‖siPhiPrimeConsensusResidual sys H ψOpt u i‖ ^ 2
        ≤ ∑ _i : Fin sys.N, (L * D) ^ 2 := Finset.sum_le_sum fun i _ ↦
          sq_le_sq' (by linarith [norm_nonneg (siPhiPrimeConsensusResidual sys H ψOpt u i)])
            (hcoord i)
    _ = (sys.N : ℝ) * (L * D) ^ 2 := by simp

/-- **Algorithm 2 sequential consensus theorem**: for any penalty schedule
`ζ t → ∞` with `0 < ζ t` (e.g. `alg2DoublingZeta`) and alternating updates that remain
bounded, the splitting residual `‖(φ')^{t+1} - φ^{t+1}‖^2`, penalty term
`ζ_t ‖(φ')^{t+1} - φ^{t+1}‖^2`, and objective gap `q(ζ_t, φ^{t+1}, (φ')^{t+1}) - f(φ^{t+1})`
all vanish as `t → ∞`. -/
theorem alg2_bounded_consensus_of_tendsto (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt : Fin sys.N → ℂ)
    {ζ : ℕ → ℝ} (hζ_pos : ∀ t, 0 < ζ t) (hζ_top : Tendsto ζ atTop atTop)
    {φ φ' : ℕ → Fin sys.N → ℂ}
    (hstep_phi' : ∀ t, φ' (t + 1) = siPhiPrimeUpdate sys H ψOpt (ζ t) (φ (t + 1)))
    (hbdd : ∃ R : ℝ, ∀ t i, ‖φ t i‖ ≤ R) :
    Tendsto (fun t ↦ vecNormSq (φ' (t + 1) - φ (t + 1))) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ζ t * vecNormSq (φ' (t + 1) - φ (t + 1))) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ siPenalizedCostQ sys H ψOpt (ζ t) (φ (t + 1)) (φ' (t + 1)) -
        siCostF sys H ψOpt (φ (t + 1))) atTop (𝓝 0) := by
  by_cases hN : sys.N = 0
  · have hzero : ∀ t, vecNormSq (φ' (t + 1) - φ (t + 1)) = 0 := fun t ↦ by
      rw [vecNormSq_apply]
      simp [hN]
    have hcost : ∀ t, siPenalizedCostQ sys H ψOpt (ζ t) (φ (t + 1)) (φ' (t + 1)) -
        siCostF sys H ψOpt (φ (t + 1)) = 0 := fun t ↦ by
      have hph : φ' (t + 1) = φ (t + 1) := funext fun i ↦ Fin.elim0 (hN ▸ i)
      rw [hph, siPenalizedCostQ_diag, sub_self]
    simp_rw [hzero, mul_zero, hcost]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
  · rcases hbdd with ⟨R, hR⟩
    have hR_nonneg : 0 ≤ R :=
      (norm_nonneg (φ 0 ⟨0, Nat.pos_of_ne_zero hN⟩)).trans (hR 0 _)
    let M : ℝ := ∑ k : Fin sys.K, ∑ i : Fin sys.N, ∑ j : Fin sys.N, ‖siMatrixHk sys H k j i‖
    let L : ℝ := M * R
    let D : ℝ := ∑ i : Fin sys.N, ‖ψOpt i‖ + R + L * R
    let C : ℝ := (sys.N : ℝ) * (L * D) ^ 2
    have hC_bound (t : ℕ) :
        (ζ t) ^ 2 * vecNormSq (φ' (t + 1) - φ (t + 1)) ≤ C := by
      rw [hstep_phi' t]
      exact (sq_penalty_mul_vecNormSq_siPhiPrimeUpdate_le sys H ψOpt (hζ_pos t)
        (φ (t + 1))).trans (vecNormSq_siPhiPrimeConsensusResidual_le sys H ψOpt hR_nonneg
        (hR (t + 1)))
    have ⟨hpen, hsq⟩ := tendsto_pen_and_vecNormSq_of_sq_bound C (Eventually.of_forall hζ_pos) hζ_top
      (Eventually.of_forall hC_bound)
    have hbilin : Tendsto (fun t ↦ siBilinCostF sys H ψOpt (φ (t + 1)) (φ' (t + 1)) -
        siCostF sys H ψOpt (φ (t + 1))) atTop (𝓝 0) := by
      let B₀ : ℝ := R + L * R + ∑ i : Fin sys.N, ‖ψOpt i‖
      have hlim_env : Tendsto (fun t ↦ L ^ 2 * vecNormSq (φ' (t + 1) - φ (t + 1)) +
          2 * L * B₀ * Real.sqrt ((sys.N : ℝ) * vecNormSq (φ' (t + 1) - φ (t + 1))))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun t ↦ L ^ 2 * vecNormSq (φ' (t + 1) - φ (t + 1))) atTop (𝓝 0) := by
          simpa only [mul_zero] using hsq.const_mul (L ^ 2)
        have h2 : Tendsto (fun t ↦ 2 * L * B₀ *
            Real.sqrt ((sys.N : ℝ) * vecNormSq (φ' (t + 1) - φ (t + 1)))) atTop (𝓝 0) := by
          have hs : Tendsto (fun t ↦ Real.sqrt ((sys.N : ℝ) * vecNormSq (φ' (t + 1) - φ (t + 1))))
              atTop (𝓝 (Real.sqrt ((sys.N : ℝ) * 0))) :=
            (hsq.const_mul (sys.N : ℝ)).sqrt
          rw [mul_zero, Real.sqrt_zero] at hs
          simpa only [mul_zero] using hs.const_mul (2 * L * B₀)
        simpa only [add_zero] using h1.add h2
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_env
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs]
      exact siBilinCostF_sub_siCostF_le sys H ψOpt hR_nonneg (hR (t + 1))
    have hgap : Tendsto (fun t ↦ siPenalizedCostQ sys H ψOpt (ζ t) (φ (t + 1)) (φ' (t + 1)) -
        siCostF sys H ψOpt (φ (t + 1))) atTop (𝓝 0) := by
      have heq : ∀ t, siPenalizedCostQ sys H ψOpt (ζ t) (φ (t + 1)) (φ' (t + 1)) -
          siCostF sys H ψOpt (φ (t + 1)) =
          (siBilinCostF sys H ψOpt (φ (t + 1)) (φ' (t + 1)) - siCostF sys H ψOpt (φ (t + 1))) +
            ζ t * vecNormSq (φ' (t + 1) - φ (t + 1)) := fun t ↦ by
        rw [siPenalizedCostQ_apply]
        ring
      simp_rw [heq]
      simpa only [add_zero] using hbilin.add hpen
    exact ⟨hsq, hpen, hgap⟩

/-- Joint non-vacuity witness for Algorithm 2 fixed-`ζ` and sequential consensus on a
non-degenerate `M = N = K = 2` system with non-zero self-interference `H = (1/2) I_2` and linearly
independent RIS-user channels: `φ₀ = (1, 1)` attains `siCostF = 0` and stays invariant under
`siPhiUpdate` and `siPhiPrimeUpdate` for every `ζ > 0`, realizing
`alg2_bounded_consensus_of_tendsto` along `alg2DoublingZeta`. -/
theorem exists_alg2_bounded_consensus_witness :
    ∃ (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
      (ψOpt : Fin sys.N → ℂ) (φ φ' : ℕ → Fin sys.N → ℂ),
      sys.M = 2 ∧ sys.N = 2 ∧ sys.K = 2 ∧
      H ≠ 0 ∧ (∀ k n, sys.f k n ≠ 0) ∧
      (∀ ζ : ℝ, 0 < ζ →
        siPhiUpdate sys H ψOpt ζ (fun _ ↦ 1) = (fun _ ↦ 1) ∧
        siPhiPrimeUpdate sys H ψOpt ζ (fun _ ↦ 1) = (fun _ ↦ 1)) ∧
      siCostF sys H ψOpt (fun _ ↦ 1) = 0 ∧
      (∀ t, φ (t + 1) = siPhiUpdate sys H ψOpt (alg2DoublingZeta t) (φ' t)) ∧
      (∀ t, φ' (t + 1) = siPhiPrimeUpdate sys H ψOpt (alg2DoublingZeta t) (φ (t + 1))) ∧
      (∃ R : ℝ, ∀ t i, ‖φ t i‖ ≤ R) ∧
      Tendsto (fun t ↦ vecNormSq (φ' (t + 1) - φ (t + 1))) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ alg2DoublingZeta t * vecNormSq (φ' (t + 1) - φ (t + 1))) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ siPenalizedCostQ sys H ψOpt (alg2DoublingZeta t)
          (φ (t + 1)) (φ' (t + 1)) - siCostF sys H ψOpt (φ (t + 1))) atTop (𝓝 0) := by
  let sys : ActiveRISSystem :=
    { M := 2, N := 2, K := 2, G := 1,
      h := fun k m ↦ if k = m then 1 else 0,
      f := fun k n ↦ if k = 0 then 1 else if n = 0 then 1 else -1,
      σsq := 1, σvsq := 1, pBsMax := 1, pAMax := 1,
      hσsq := one_pos, hσvsq := one_pos, hP_bs := one_pos, hP_a := one_pos }
  let H : Matrix (Fin sys.N) (Fin sys.N) ℂ := (1 / 2 : ℂ) • 1
  let ψOpt : Fin sys.N → ℂ := fun _ ↦ 3 / 2
  have hH_ne : H ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin sys.N) (Fin sys.N) ℂ ↦ M 0 0) h0
    simp [H] at h00
  have hf_ne : ∀ k n, sys.f k n ≠ 0 := by
    intro k n
    fin_cases k <;> fin_cases n <;> simp [sys]
  have hupd : ∀ ζ : ℝ, 0 < ζ →
      siPhiUpdate sys H ψOpt ζ (fun _ ↦ 1) = (fun _ ↦ 1) ∧
      siPhiPrimeUpdate sys H ψOpt ζ (fun _ ↦ 1) = (fun _ ↦ 1) := by
    intro ζ hζ
    have hden1 : (9 / 4 + ζ : ℝ) ≠ 0 := by linarith
    have hden2 : (1 / 4 + ζ : ℝ) ≠ 0 := by linarith
    have hmatB : siPhiMatrix sys H ζ (fun _ ↦ 1) = ((9 / 4 + ζ : ℝ) : ℂ) • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sys, H, siPhiMatrix_apply, siMatB_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring
    have hinvB : (siPhiMatrix sys H ζ (fun _ ↦ 1))⁻¹ = ((9 / 4 + ζ : ℝ)⁻¹ : ℂ) • 1 := by
      rw [hmatB]
      apply Matrix.inv_eq_left_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hden1,
        Complex.ofReal_one, one_smul]
    have hphi : siPhiUpdate sys H ψOpt ζ (fun _ ↦ 1) = (fun _ ↦ 1) := by
      funext i
      rw [siPhiUpdate_apply, hinvB, siPhiRHS_apply]
      fin_cases i <;>
        simp [sys, H, ψOpt, siMatB_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        · norm_cast
          field_simp [hden1]
          ring
    have hmatD : siPhiPrimeMatrix sys H ζ (fun _ ↦ 1) = ((1 / 4 + ζ : ℝ) : ℂ) • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sys, H, siPhiPrimeMatrix_apply, siMatD_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] <;>
        ring
    have hinvD : (siPhiPrimeMatrix sys H ζ (fun _ ↦ 1))⁻¹ = ((1 / 4 + ζ : ℝ)⁻¹ : ℂ) • 1 := by
      rw [hmatD]
      apply Matrix.inv_eq_left_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hden2,
        Complex.ofReal_one, one_smul]
    have hphiprime : siPhiPrimeUpdate sys H ψOpt ζ (fun _ ↦ 1) = (fun _ ↦ 1) := by
      funext i
      rw [siPhiPrimeUpdate_apply, hinvD, siPhiPrimeRHS_apply]
      fin_cases i <;>
        simp [sys, H, ψOpt, siMatD_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        · norm_cast
          field_simp [hden2]
          ring
    exact ⟨hphi, hphiprime⟩
  have hcost : siCostF sys H ψOpt (fun _ ↦ 1) = 0 := by
    simp [sys, H, ψOpt, siCostF_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  let φ : ℕ → Fin sys.N → ℂ := fun _ _ ↦ 1
  let φ' : ℕ → Fin sys.N → ℂ := fun _ _ ↦ 1
  have hstep1 : ∀ t, φ (t + 1) = siPhiUpdate sys H ψOpt (alg2DoublingZeta t) (φ' t) :=
    fun t ↦ (hupd (alg2DoublingZeta t) (alg2DoublingZeta_pos t)).1.symm
  have hstep2 : ∀ t, φ' (t + 1) = siPhiPrimeUpdate sys H ψOpt (alg2DoublingZeta t) (φ (t + 1)) :=
    fun t ↦ (hupd (alg2DoublingZeta t) (alg2DoublingZeta_pos t)).2.symm
  have hbdd : ∃ R : ℝ, ∀ t i, ‖φ t i‖ ≤ R := ⟨1, fun _ _ ↦ by norm_num [φ]⟩
  have hcons := alg2_bounded_consensus_of_tendsto sys H ψOpt alg2DoublingZeta_pos
    tendsto_alg2DoublingZeta_atTop hstep2 hbdd
  exact ⟨sys, H, ψOpt, φ, φ', rfl, rfl, rfl, hH_ne, hf_ne, hupd, hcost, hstep1, hstep2, hbdd,
    hcons.1, hcons.2.1, hcons.2.2⟩

private lemma int_ediv_cast_le (m : ℤ) {n : ℤ} (hn : 0 < n) :
    ((m / n : ℤ) : ℝ) ≤ (m : ℝ) / (n : ℝ) := by
  have hn0 : n ≠ 0 := hn.ne'
  have hmod : 0 ≤ m % n := Int.emod_nonneg m hn0
  have hdiv : n * (m / n) + m % n = m := Int.mul_ediv_add_emod m n
  have hle : n * (m / n) ≤ m := by linarith
  have hle_r : (n : ℝ) * ((m / n : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact (le_div_iff₀' hnr).mpr hle_r

private lemma div_cast_le_neg_ediv (m : ℤ) {n : ℤ} (hn : 0 < n) :
    (m : ℝ) / (n : ℝ) ≤ ((-((-m) / n : ℤ) : ℤ) : ℝ) := by
  have h := int_ediv_cast_le (-m) hn
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

private lemma alg2DivIvZ_sound {a b c d : ℤ} {x y : ℝ}
    (hax : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ))
    (hc0 : 0 < c) (hcy : (c : ℝ) ≤ y) (hyd : y ≤ (d : ℝ)) :
    ((alg2DivIvZ a b c d).1 : ℝ) ≤ x / y ∧ x / y ≤ ((alg2DivIvZ a b c d).2 : ℝ) := by
  have hcr : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc0
  have hd0 : 0 < d := by
    have : (c : ℝ) ≤ (d : ℝ) := hcy.trans hyd
    exact_mod_cast hcr.trans_le this
  have hy0 : 0 < y := hcr.trans_le hcy
  have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hlo1 : min ((a : ℝ) / (c : ℝ)) ((a : ℝ) / (d : ℝ)) ≤ x / y := by
    have hxy : (a : ℝ) / y ≤ x / y := div_le_div_of_nonneg_right hax hy0.le
    rcases le_or_gt (a : ℝ) 0 with ha | ha
    · have hac : (a : ℝ) / (c : ℝ) ≤ (a : ℝ) / y := by
        rw [div_le_div_iff₀ hcr hy0]
        exact mul_le_mul_of_nonpos_left hcy ha
      exact (min_le_left _ _).trans (hac.trans hxy)
    · have had : (a : ℝ) / (d : ℝ) ≤ (a : ℝ) / y :=
        div_le_div_of_nonneg_left ha.le hy0 hyd
      exact (min_le_right _ _).trans (had.trans hxy)
  have hhi1 : x / y ≤ max ((b : ℝ) / (c : ℝ)) ((b : ℝ) / (d : ℝ)) := by
    have hxy : x / y ≤ (b : ℝ) / y := div_le_div_of_nonneg_right hxb hy0.le
    rcases le_or_gt (b : ℝ) 0 with hb | hb
    · have hbd : (b : ℝ) / y ≤ (b : ℝ) / (d : ℝ) := by
        rw [div_le_div_iff₀ hy0 hdr]
        exact mul_le_mul_of_nonpos_left hyd hb
      exact hxy.trans (hbd.trans (le_max_right _ _))
    · have hbc : (b : ℝ) / y ≤ (b : ℝ) / (c : ℝ) :=
        div_le_div_of_nonneg_left hb.le hcr hcy
      exact hxy.trans (hbc.trans (le_max_left _ _))
  refine ⟨?_, ?_⟩
  · have hm : ((alg2DivIvZ a b c d).1 : ℝ) ≤ min ((a : ℝ) / (c : ℝ)) ((a : ℝ) / (d : ℝ)) := by
      simp only [alg2DivIvZ, Int.cast_min]
      refine (min_le_left _ _).trans (min_le_min (int_ediv_cast_le a hc0)
        (int_ediv_cast_le a hd0))
    exact hm.trans hlo1
  · have hm : max ((b : ℝ) / (c : ℝ)) ((b : ℝ) / (d : ℝ)) ≤ ((alg2DivIvZ a b c d).2 : ℝ) := by
      simp only [alg2DivIvZ, Int.cast_max]
      refine (max_le_max (div_cast_le_neg_ediv b hc0) (div_cast_le_neg_ediv b hd0)).trans
        (le_max_right _ _)
    exact hhi1.trans hm

private def alg2CounterStepPhi (z y : ℝ) : ℝ :=
  (z * y - (1 + y)) / ((1 + y) ^ 2 + z)

private def alg2CounterStepPhiPrime (z x : ℝ) : ℝ :=
  (z * x + x * (-1 - x)) / (x ^ 2 + z)

private def alg2XYSeq : ℕ → ℝ × ℝ
  | 0 => (-1, -1)
  | t + 1 =>
    let x := alg2CounterStepPhi (alg2DoublingZeta t) (alg2XYSeq t).2
    (x, alg2CounterStepPhiPrime (alg2DoublingZeta t) x)

private lemma alg2StepPhiZ_sound (t : ℕ) (lo_q hi_q : ℤ) (y : ℝ)
    (hDloq : 0 ≤ alg2ScaleZ + lo_q)
    (hy_lo : (lo_q : ℝ) ≤ (alg2ScaleZ : ℝ) * y)
    (hy_hi : (alg2ScaleZ : ℝ) * y ≤ (hi_q : ℝ)) :
    let D := alg2ScaleZ
    let zn : ℤ := (2 : ℤ) ^ t
    let zd : ℤ := 1000
    let p_iv := alg2DivIvZ ((zn * D * lo_q - zd * D * (D + hi_q)) * D)
      ((zn * D * hi_q - zd * D * (D + lo_q)) * D)
      ((D + lo_q) ^ 2 * zd + zn * (D * D)) ((D + hi_q) ^ 2 * zd + zn * (D * D))
    (p_iv.1 : ℝ) ≤ (D : ℝ) * alg2CounterStepPhi (alg2DoublingZeta t) y ∧
      (D : ℝ) * alg2CounterStepPhi (alg2DoublingZeta t) y ≤ (p_iv.2 : ℝ) := by
  intro D zn zd p_iv
  have hD_pos : (0 : ℝ) < (D : ℝ) := by norm_num [D, alg2ScaleZ]
  have hzn_nn : (0 : ℝ) ≤ (zn : ℝ) := by dsimp [zn]; push_cast; positivity
  have hzd_nn : (0 : ℝ) ≤ (zd : ℝ) := by norm_num [zd]
  have hz_eq : (zn : ℝ) / (zd : ℝ) = alg2DoublingZeta t := by
    rw [alg2DoublingZeta_apply]; push_cast [zn, zd]; ring
  set Y : ℝ := (D : ℝ) * y
  have h1q_r : (0 : ℝ) ≤ (D : ℝ) + (lo_q : ℝ) := by exact_mod_cast hDloq
  have hD1Y_lo : 0 ≤ (D : ℝ) + Y := by linarith
  have hD1Y_hi : (D : ℝ) + Y ≤ (D : ℝ) + (hi_q : ℝ) := by linarith
  have hnum_p_lo : (((zn * D * lo_q - zd * D * (D + hi_q)) * D : ℤ) : ℝ) ≤
      ((zn : ℝ) * (D : ℝ) * Y - (zd : ℝ) * (D : ℝ) * ((D : ℝ) + Y)) * (D : ℝ) := by
    have ha : (zn : ℝ) * (D : ℝ) * (lo_q : ℝ) ≤ (zn : ℝ) * (D : ℝ) * Y :=
      mul_le_mul_of_nonneg_left hy_lo (mul_nonneg hzn_nn hD_pos.le)
    have hb : (zd : ℝ) * (D : ℝ) * ((D : ℝ) + Y) ≤
        (zd : ℝ) * (D : ℝ) * ((D : ℝ) + (hi_q : ℝ)) :=
      mul_le_mul_of_nonneg_left hD1Y_hi (mul_nonneg hzd_nn hD_pos.le)
    have hc := mul_le_mul_of_nonneg_right (by linarith :
      (zn : ℝ) * (D : ℝ) * (lo_q : ℝ) - (zd : ℝ) * (D : ℝ) * ((D : ℝ) + (hi_q : ℝ)) ≤
        (zn : ℝ) * (D : ℝ) * Y - (zd : ℝ) * (D : ℝ) * ((D : ℝ) + Y)) hD_pos.le
    push_cast; exact hc
  have hnum_p_hi :
      ((zn : ℝ) * (D : ℝ) * Y - (zd : ℝ) * (D : ℝ) * ((D : ℝ) + Y)) * (D : ℝ) ≤
      (((zn * D * hi_q - zd * D * (D + lo_q)) * D : ℤ) : ℝ) := by
    have ha : (zn : ℝ) * (D : ℝ) * Y ≤ (zn : ℝ) * (D : ℝ) * (hi_q : ℝ) :=
      mul_le_mul_of_nonneg_left hy_hi (mul_nonneg hzn_nn hD_pos.le)
    have hb : (zd : ℝ) * (D : ℝ) * ((D : ℝ) + (lo_q : ℝ)) ≤
        (zd : ℝ) * (D : ℝ) * ((D : ℝ) + Y) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hzd_nn hD_pos.le)
    have hc := mul_le_mul_of_nonneg_right (by linarith :
      (zn : ℝ) * (D : ℝ) * Y - (zd : ℝ) * (D : ℝ) * ((D : ℝ) + Y) ≤
        (zn : ℝ) * (D : ℝ) * (hi_q : ℝ) - (zd : ℝ) * (D : ℝ) * ((D : ℝ) + (lo_q : ℝ))) hD_pos.le
    push_cast; exact hc
  have hden_p_pos : 0 < (D + lo_q) ^ 2 * zd + zn * (D * D) := by
    have hsq : 0 ≤ (D + lo_q) ^ 2 * zd := mul_nonneg (sq_nonneg _) (by decide)
    have hzn_pos : 0 < zn := pow_pos (by decide) t
    have hDD : 0 < D * D := by norm_num [D, alg2ScaleZ]
    linarith [mul_pos hzn_pos hDD]
  have hden_p_lo : (((D + lo_q) ^ 2 * zd + zn * (D * D) : ℤ) : ℝ) ≤
      ((D : ℝ) + Y) ^ 2 * (zd : ℝ) + (zn : ℝ) * ((D : ℝ) * (D : ℝ)) := by
    have hsq : ((D : ℝ) + (lo_q : ℝ)) ^ 2 ≤ ((D : ℝ) + Y) ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul (by linarith) (by linarith) h1q_r hD1Y_lo
    have hmul := mul_le_mul_of_nonneg_right hsq hzd_nn
    push_cast; linarith
  have hden_p_hi : ((D : ℝ) + Y) ^ 2 * (zd : ℝ) + (zn : ℝ) * ((D : ℝ) * (D : ℝ)) ≤
      (((D + hi_q) ^ 2 * zd + zn * (D * D) : ℤ) : ℝ) := by
    have hsq : ((D : ℝ) + Y) ^ 2 ≤ ((D : ℝ) + (hi_q : ℝ)) ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul hD1Y_hi hD1Y_hi hD1Y_lo (hD1Y_lo.trans hD1Y_hi)
    have hmul := mul_le_mul_of_nonneg_right hsq hzd_nn
    push_cast; linarith
  have hp_iv := alg2DivIvZ_sound hnum_p_lo hnum_p_hi hden_p_pos hden_p_lo hden_p_hi
  have hDx_eq : (D : ℝ) * alg2CounterStepPhi (alg2DoublingZeta t) y =
      (((zn : ℝ) * (D : ℝ) * Y - (zd : ℝ) * (D : ℝ) * ((D : ℝ) + Y)) * (D : ℝ)) /
        (((D : ℝ) + Y) ^ 2 * (zd : ℝ) + (zn : ℝ) * ((D : ℝ) * (D : ℝ))) := by
    have hden_ne : ((D : ℝ) + Y) ^ 2 * (zd : ℝ) + (zn : ℝ) * ((D : ℝ) * (D : ℝ)) ≠ 0 := by
      have : (0 : ℝ) < ((D + lo_q) ^ 2 * zd + zn * (D * D) : ℤ) := by exact_mod_cast hden_p_pos
      linarith
    have hden2_ne : (1 + y) ^ 2 + alg2DoublingZeta t ≠ 0 := by
      linarith [alg2DoublingZeta_pos t, sq_nonneg (1 + y)]
    rw [alg2CounterStepPhi, ← hz_eq]
    dsimp only [Y]
    have hzd_ne : (zd : ℝ) ≠ 0 := by norm_num [zd]
    have hD_ne : (D : ℝ) ≠ 0 := hD_pos.ne'
    field_simp [hden_ne, hden2_ne, hzd_ne, hD_ne]
  rw [hDx_eq]
  exact hp_iv

private lemma alg2StepPhiPrimeZ_sound (t : ℕ) (n_lo_p n_hi_p : ℤ) (x : ℝ)
    (hhip0 : n_hi_p ≤ 0)
    (hx_lo : (n_lo_p : ℝ) ≤ (alg2ScaleZ : ℝ) * x)
    (hx_hi : (alg2ScaleZ : ℝ) * x ≤ (n_hi_p : ℝ)) :
    let D := alg2ScaleZ
    let halfD : ℤ := 50000000
    let zn : ℤ := (2 : ℤ) ^ t
    let zd : ℤ := 1000
    let c1 := n_lo_p + halfD
    let c2 := n_hi_p + halfD
    let sq_max := max (c1 ^ 2) (c2 ^ 2)
    let sq_min := if c1 ≤ 0 ∧ 0 ≤ c2 then (0 : ℤ) else min (c1 ^ 2) (c2 ^ 2)
    let q_iv := alg2DivIvZ ((zn * D * n_lo_p + zd * (halfD ^ 2 - sq_max)) * D)
      ((zn * D * n_hi_p + zd * (halfD ^ 2 - sq_min)) * D)
      ((if n_hi_p ≤ 0 then n_hi_p ^ 2 else (0 : ℤ)) * zd + zn * (D * D))
      (max (n_lo_p ^ 2) (n_hi_p ^ 2) * zd + zn * (D * D))
    (q_iv.1 : ℝ) ≤ (D : ℝ) * alg2CounterStepPhiPrime (alg2DoublingZeta t) x ∧
      (D : ℝ) * alg2CounterStepPhiPrime (alg2DoublingZeta t) x ≤ (q_iv.2 : ℝ) := by
  intro D halfD zn zd c1 c2 sq_max sq_min q_iv
  have hD_pos : (0 : ℝ) < (D : ℝ) := by norm_num [D, alg2ScaleZ]
  have hzn_nn : (0 : ℝ) ≤ (zn : ℝ) := by dsimp [zn]; push_cast; positivity
  have hzd_nn : (0 : ℝ) ≤ (zd : ℝ) := by norm_num [zd]
  have hz_eq : (zn : ℝ) / (zd : ℝ) = alg2DoublingZeta t := by
    rw [alg2DoublingZeta_apply]; push_cast [zn, zd]; ring
  set X : ℝ := (D : ℝ) * x
  have hc1 : (c1 : ℝ) ≤ X + (halfD : ℝ) := by push_cast [c1]; linarith
  have hc2 : X + (halfD : ℝ) ≤ (c2 : ℝ) := by push_cast [c2]; linarith
  have hsq_le : (X + (halfD : ℝ)) ^ 2 ≤ (sq_max : ℝ) := by
    have habs : |X + (halfD : ℝ)| ≤ max |(c1 : ℝ)| |(c2 : ℝ)| := by
      rw [abs_le]
      exact ⟨(neg_le_neg (le_max_left |(c1 : ℝ)| |(c2 : ℝ)|)).trans
        ((neg_abs_le (c1 : ℝ)).trans hc1),
        hc2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    have hsq' : (X + (halfD : ℝ)) ^ 2 ≤ max ((c1 : ℝ) ^ 2) ((c2 : ℝ) ^ 2) := by
      rcases le_total |(c1 : ℝ)| |(c2 : ℝ)| with h | h
      · rw [max_eq_right h] at habs
        exact (sq_le_sq.mpr habs).trans (le_max_right _ _)
      · rw [max_eq_left h] at habs
        exact (sq_le_sq.mpr habs).trans (le_max_left _ _)
    push_cast [sq_max]; exact hsq'
  have hsq_ge : (sq_min : ℝ) ≤ (X + (halfD : ℝ)) ^ 2 := by
    by_cases h0 : c1 ≤ 0 ∧ 0 ≤ c2
    · simp only [sq_min, h0, and_self, ↓reduceIte, Int.cast_zero]
      exact sq_nonneg _
    · simp only [sq_min, h0, ↓reduceIte, Int.cast_min, Int.cast_pow]
      rcases not_and_or.mp h0 with h | h
      · have hc1_pos : (0 : ℝ) < (c1 : ℝ) := by exact_mod_cast lt_of_not_ge h
        have hsq : (c1 : ℝ) ^ 2 ≤ (X + (halfD : ℝ)) ^ 2 := by
          rw [sq, sq]; exact mul_self_le_mul_self hc1_pos.le hc1
        exact (min_le_left _ _).trans hsq
      · have hc2_neg : (c2 : ℝ) < 0 := by exact_mod_cast lt_of_not_ge h
        have hsq : (c2 : ℝ) ^ 2 ≤ (X + (halfD : ℝ)) ^ 2 := by
          rw [← neg_sq (c2 : ℝ), ← neg_sq (X + (halfD : ℝ)), sq, sq]
          exact mul_self_le_mul_self (by linarith) (by linarith)
        exact (min_le_right _ _).trans hsq
  have hpoly_eq : X * (-(D : ℝ) - X) = (halfD : ℝ) ^ 2 - (X + (halfD : ℝ)) ^ 2 := by
    have hhalf : (D : ℝ) = 2 * (halfD : ℝ) := by norm_num [D, halfD, alg2ScaleZ]
    rw [hhalf]; ring
  have hq_num_lo : (((zn * D * n_lo_p + zd * (halfD ^ 2 - sq_max)) * D : ℤ) : ℝ) ≤
      ((zn : ℝ) * (D : ℝ) * X + (zd : ℝ) * (X * (-(D : ℝ) - X))) * (D : ℝ) := by
    have ha : (zn : ℝ) * (D : ℝ) * (n_lo_p : ℝ) ≤ (zn : ℝ) * (D : ℝ) * X :=
      mul_le_mul_of_nonneg_left hx_lo (mul_nonneg hzn_nn hD_pos.le)
    have hb : (zd : ℝ) * ((halfD : ℝ) ^ 2 - (sq_max : ℝ)) ≤
        (zd : ℝ) * (X * (-(D : ℝ) - X)) := by
      rw [hpoly_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hzd_nn
    have hc := mul_le_mul_of_nonneg_right (add_le_add ha hb) hD_pos.le
    push_cast; exact hc
  have hq_num_hi :
      ((zn : ℝ) * (D : ℝ) * X + (zd : ℝ) * (X * (-(D : ℝ) - X))) * (D : ℝ) ≤
      (((zn * D * n_hi_p + zd * (halfD ^ 2 - sq_min)) * D : ℤ) : ℝ) := by
    have ha : (zn : ℝ) * (D : ℝ) * X ≤ (zn : ℝ) * (D : ℝ) * (n_hi_p : ℝ) :=
      mul_le_mul_of_nonneg_left hx_hi (mul_nonneg hzn_nn hD_pos.le)
    have hb : (zd : ℝ) * (X * (-(D : ℝ) - X)) ≤
        (zd : ℝ) * ((halfD : ℝ) ^ 2 - (sq_min : ℝ)) := by
      rw [hpoly_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hzd_nn
    have hc := mul_le_mul_of_nonneg_right (add_le_add ha hb) hD_pos.le
    push_cast; exact hc
  set qden_lo_z : ℤ := (if n_hi_p ≤ 0 then n_hi_p ^ 2 else (0 : ℤ)) * zd + zn * (D * D)
  set qden_hi_z : ℤ := max (n_lo_p ^ 2) (n_hi_p ^ 2) * zd + zn * (D * D)
  have hqden_pos : 0 < qden_lo_z := by
    simp only [qden_lo_z, hhip0, ↓reduceIte]
    have h1 : 0 ≤ n_hi_p ^ 2 * zd := mul_nonneg (sq_nonneg _) (by decide)
    have hzn : 0 < zn := pow_pos (by decide) t
    have hDD : 0 < D * D := by norm_num [D, alg2ScaleZ]
    linarith [mul_pos hzn hDD]
  have hqden_lo : (qden_lo_z : ℝ) ≤
      X ^ 2 * (zd : ℝ) + (zn : ℝ) * ((D : ℝ) * (D : ℝ)) := by
    simp only [qden_lo_z, hhip0, ↓reduceIte]
    have hhip_r : (n_hi_p : ℝ) ≤ 0 := by exact_mod_cast hhip0
    have hsq : (n_hi_p : ℝ) ^ 2 ≤ X ^ 2 := by
      rw [← neg_sq (n_hi_p : ℝ), ← neg_sq X, sq, sq]
      exact mul_self_le_mul_self (by linarith) (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hsq hzd_nn
    push_cast [zn, zd]; linarith
  have hqden_hi : X ^ 2 * (zd : ℝ) + (zn : ℝ) * ((D : ℝ) * (D : ℝ)) ≤ (qden_hi_z : ℝ) := by
    have hsqx : X ^ 2 ≤ max ((n_lo_p : ℝ) ^ 2) ((n_hi_p : ℝ) ^ 2) := by
      have habs : |X| ≤ max |(n_lo_p : ℝ)| |(n_hi_p : ℝ)| := by
        rw [abs_le]
        exact ⟨(neg_le_neg (le_max_left |(n_lo_p : ℝ)| |(n_hi_p : ℝ)|)).trans
          ((neg_abs_le (n_lo_p : ℝ)).trans hx_lo),
          hx_hi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
      rcases le_total |(n_lo_p : ℝ)| |(n_hi_p : ℝ)| with h | h
      · rw [max_eq_right h] at habs
        exact (sq_le_sq.mpr habs).trans (le_max_right _ _)
      · rw [max_eq_left h] at habs
        exact (sq_le_sq.mpr habs).trans (le_max_left _ _)
    have hmul := mul_le_mul_of_nonneg_right hsqx hzd_nn
    push_cast [qden_hi_z, zn, zd]; linarith
  have hq_iv := alg2DivIvZ_sound hq_num_lo hq_num_hi hqden_pos hqden_lo hqden_hi
  have hDy_eq : (D : ℝ) * alg2CounterStepPhiPrime (alg2DoublingZeta t) x =
      (((zn : ℝ) * (D : ℝ) * X + (zd : ℝ) * (X * (-(D : ℝ) - X))) * (D : ℝ)) /
        (X ^ 2 * (zd : ℝ) + (zn : ℝ) * ((D : ℝ) * (D : ℝ))) := by
    have hden_ne : X ^ 2 * (zd : ℝ) + (zn : ℝ) * ((D : ℝ) * (D : ℝ)) ≠ 0 := by
      have : (0 : ℝ) < (qden_lo_z : ℝ) := by exact_mod_cast hqden_pos
      linarith
    have hden2_ne : x ^ 2 + alg2DoublingZeta t ≠ 0 := by
      linarith [alg2DoublingZeta_pos t, sq_nonneg x]
    rw [alg2CounterStepPhiPrime, ← hz_eq]
    dsimp only [X]
    have hzd_ne : (zd : ℝ) ≠ 0 := by norm_num [zd]
    have hD_ne : (D : ℝ) ≠ 0 := hD_pos.ne'
    field_simp [hden_ne, hden2_ne, hzd_ne, hD_ne]
  rw [hDy_eq]
  exact hq_iv

private lemma alg2RunIvZ_sound (t : ℕ) (hok : (alg2RunIvZ t).2.2.2.2 = true) :
    ((alg2RunIvZ t).1 : ℝ) ≤ (alg2ScaleZ : ℝ) * (alg2XYSeq t).1 ∧
      (alg2ScaleZ : ℝ) * (alg2XYSeq t).1 ≤ ((alg2RunIvZ t).2.1 : ℝ) ∧
      ((alg2RunIvZ t).2.2.1 : ℝ) ≤ (alg2ScaleZ : ℝ) * (alg2XYSeq t).2 ∧
      (alg2ScaleZ : ℝ) * (alg2XYSeq t).2 ≤ ((alg2RunIvZ t).2.2.2.1 : ℝ) ∧
      (-1 : ℝ) ≤ (alg2XYSeq t).1 ∧ (alg2XYSeq t).1 ≤ 0 ∧
      (-1 : ℝ) ≤ (alg2XYSeq t).2 ∧ (alg2XYSeq t).2 ≤ 0 := by
  induction t with
  | zero =>
    simp [alg2RunIvZ, alg2XYSeq, alg2ScaleZ]
  | succ t ih =>
    have hok' := hok
    simp only [alg2RunIvZ, alg2StepIvZ, decide_eq_true_eq] at hok'
    rcases hok' with ⟨hok_prev, hDloq, hhip0, _, hDlop1, hDloq1, hhiq0⟩
    obtain ⟨_, _, hqy1, hqy2, _, _, _, _⟩ := ih hok_prev
    have hp := alg2StepPhiZ_sound t (alg2RunIvZ t).2.2.1 (alg2RunIvZ t).2.2.2.1
      (alg2XYSeq t).2 hDloq hqy1 hqy2
    dsimp only at hp
    have hxp1 : ((alg2RunIvZ (t + 1)).1 : ℝ) ≤ (alg2ScaleZ : ℝ) * (alg2XYSeq (t + 1)).1 :=
      hp.1
    have hxp2 : (alg2ScaleZ : ℝ) * (alg2XYSeq (t + 1)).1 ≤ ((alg2RunIvZ (t + 1)).2.1 : ℝ) :=
      hp.2
    have hq := alg2StepPhiPrimeZ_sound t (alg2RunIvZ (t + 1)).1 (alg2RunIvZ (t + 1)).2.1
      (alg2XYSeq (t + 1)).1 hhip0 hxp1 hxp2
    dsimp only at hq
    have hyq1 : ((alg2RunIvZ (t + 1)).2.2.1 : ℝ) ≤ (alg2ScaleZ : ℝ) * (alg2XYSeq (t + 1)).2 :=
      hq.1
    have hyq2 : (alg2ScaleZ : ℝ) * (alg2XYSeq (t + 1)).2 ≤ ((alg2RunIvZ (t + 1)).2.2.2.1 : ℝ) :=
      hq.2
    have hD_pos : (0 : ℝ) < (alg2ScaleZ : ℝ) := by norm_num [alg2ScaleZ]
    have hxp_ge1 : (-1 : ℝ) ≤ (alg2XYSeq (t + 1)).1 := by
      have : -(alg2ScaleZ : ℝ) ≤ ((alg2RunIvZ (t + 1)).1 : ℝ) := by exact_mod_cast hDlop1
      nlinarith
    have hxp_le0 : (alg2XYSeq (t + 1)).1 ≤ 0 := by
      have : ((alg2RunIvZ (t + 1)).2.1 : ℝ) ≤ 0 := by exact_mod_cast hhip0
      nlinarith
    have hyq_ge1 : (-1 : ℝ) ≤ (alg2XYSeq (t + 1)).2 := by
      have : -(alg2ScaleZ : ℝ) ≤ ((alg2RunIvZ (t + 1)).2.2.1 : ℝ) := by exact_mod_cast hDloq1
      nlinarith
    have hyq_le0 : (alg2XYSeq (t + 1)).2 ≤ 0 := by
      have : ((alg2RunIvZ (t + 1)).2.2.2.1 : ℝ) ≤ 0 := by exact_mod_cast hhiq0
      nlinarith
    exact ⟨hxp1, hxp2, hyq1, hyq2, hxp_ge1, hxp_le0, hyq_ge1, hyq_le0⟩

private def alg2Check19 : Bool :=
  let r := alg2RunIvZ 19
  r.2.2.2.2 && decide (-40300000 ≤ r.1) && decide (r.2.1 ≤ -40000000) &&
    decide (-40200000 ≤ r.2.2.1) && decide (r.2.2.2.1 ≤ -39900000)

private lemma alg2Check19_eq : alg2Check19 = true := by decide

private lemma alg2RunIvZ_19_ok : (alg2RunIvZ 19).2.2.2.2 = true := by
  have h := alg2Check19_eq
  simp only [alg2Check19, Bool.and_eq_true] at h
  exact h.1.1.1.1

private lemma alg2RunIvZ_19_bounds :
    (-40300000 : ℤ) ≤ (alg2RunIvZ 19).1 ∧ (alg2RunIvZ 19).2.1 ≤ (-40000000 : ℤ) ∧
    (-40200000 : ℤ) ≤ (alg2RunIvZ 19).2.2.1 ∧ (alg2RunIvZ 19).2.2.2.1 ≤ (-39900000 : ℤ) := by
  have h := alg2Check19_eq
  simp only [alg2Check19, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private lemma alg2RunIvZ_ok_le_19 (t : ℕ) (ht : t ≤ 19) : (alg2RunIvZ t).2.2.2.2 = true := by
  have hback : ∀ m, (alg2RunIvZ (m + 1)).2.2.2.2 = true → (alg2RunIvZ m).2.2.2.2 = true := by
    intro m hm
    simp only [alg2RunIvZ, alg2StepIvZ, decide_eq_true_eq] at hm
    exact hm.1
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht
  induction k generalizing t with
  | zero =>
    have h19 : t = 19 := by omega
    simpa [h19] using alg2RunIvZ_19_ok
  | succ k ih =>
    exact hback t (ih (t + 1) (by omega) (by omega))

private lemma alg2CounterStepPhi_sub_le {z y : ℝ} (hz : 0 < z) (hy1 : -1 ≤ y) (hy2 : y ≤ 0) :
    |alg2CounterStepPhi z y - y| ≤ 2 / z := by
  have hden : z ≤ (1 + y) ^ 2 + z := by nlinarith [sq_nonneg (1 + y)]
  have hden_pos : 0 < (1 + y) ^ 2 + z := by linarith
  have hdiff : alg2CounterStepPhi z y - y =
      (-(1 + y) - (1 + y) ^ 2 * y) / ((1 + y) ^ 2 + z) := by
    rw [alg2CounterStepPhi]
    field_simp [hden_pos.ne']
    ring
  have hnum : |-(1 + y) - (1 + y) ^ 2 * y| ≤ 2 := by
    have h1 : 0 ≤ 1 + y := by linarith
    have h2 : 1 + y ≤ 1 := by linarith
    have h3 : (1 + y) ^ 2 ≤ 1 := by nlinarith
    rw [abs_le]
    constructor <;> nlinarith
  rw [hdiff, abs_div, abs_of_pos hden_pos]
  exact (div_le_div_of_nonneg_right hnum hden_pos.le).trans
    (div_le_div_of_nonneg_left zero_le_two hz hden)

private lemma alg2CounterStepPhiPrime_sub_le {z x : ℝ} (hz : 0 < z) (hx1 : -1 ≤ x) (hx2 : x ≤ 0) :
    |alg2CounterStepPhiPrime z x - x| ≤ 2 / z := by
  have hden : z ≤ x ^ 2 + z := by linarith [sq_nonneg x]
  have hden_pos : 0 < x ^ 2 + z := by linarith
  have hdiff : alg2CounterStepPhiPrime z x - x =
      (x * (-1 - x) - x ^ 3) / (x ^ 2 + z) := by
    rw [alg2CounterStepPhiPrime]
    field_simp [hden_pos.ne']
    ring
  have hnum : |x * (-1 - x) - x ^ 3| ≤ 2 := by
    have h1 : -1 ≤ -1 - x := by linarith
    have h2 : -1 - x ≤ 0 := by linarith
    have h3 : -1 ≤ x ^ 3 := by nlinarith [sq_nonneg x]
    have h4 : x ^ 3 ≤ 0 := by nlinarith [sq_nonneg x]
    rw [abs_le]
    constructor <;> nlinarith
  rw [hdiff, abs_div, abs_of_pos hden_pos]
  exact (div_le_div_of_nonneg_right hnum hden_pos.le).trans
    (div_le_div_of_nonneg_left zero_le_two hz hden)

private lemma alg2DoublingZeta_19_add (k : ℕ) :
    500 * (2 : ℝ) ^ k ≤ alg2DoublingZeta (19 + k) := by
  rw [alg2DoublingZeta_apply, pow_add]
  have : (1e-3 : ℝ) * (2 : ℝ) ^ 19 = 524.288 := by norm_num
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]

private lemma alg2XYSeq_19_bounds :
    (-403 / 1000 : ℝ) ≤ (alg2XYSeq 19).1 ∧ (alg2XYSeq 19).1 ≤ (-400 / 1000 : ℝ) ∧
    (-402 / 1000 : ℝ) ≤ (alg2XYSeq 19).2 ∧ (alg2XYSeq 19).2 ≤ (-399 / 1000 : ℝ) := by
  have hs19 := alg2RunIvZ_sound 19 alg2RunIvZ_19_ok
  have hb19 := alg2RunIvZ_19_bounds
  have hD : (alg2ScaleZ : ℝ) = 100000000 := by norm_num [alg2ScaleZ]
  have h1 : (-40300000 : ℝ) ≤ (alg2ScaleZ : ℝ) * (alg2XYSeq 19).1 :=
    (by exact_mod_cast hb19.1 : (-40300000 : ℝ) ≤ _).trans hs19.1
  have h2 : (alg2ScaleZ : ℝ) * (alg2XYSeq 19).1 ≤ (-40000000 : ℝ) :=
    hs19.2.1.trans (by exact_mod_cast hb19.2.1)
  have h3 : (-40200000 : ℝ) ≤ (alg2ScaleZ : ℝ) * (alg2XYSeq 19).2 :=
    (by exact_mod_cast hb19.2.2.1 : (-40200000 : ℝ) ≤ _).trans hs19.2.2.1
  have h4 : (alg2ScaleZ : ℝ) * (alg2XYSeq 19).2 ≤ (-39900000 : ℝ) :=
    hs19.2.2.2.1.trans (by exact_mod_cast hb19.2.2.2)
  rw [hD] at h1 h2 h3 h4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma alg2XYSeq_tail_bounds (k : ℕ) :
    |(alg2XYSeq (19 + k)).1 - (alg2XYSeq 19).1| ≤
        (4 / 1000 : ℝ) + (8 / 500 : ℝ) * (1 - (1 / 2 : ℝ) ^ k) ∧
      |(alg2XYSeq (19 + k)).2 - (alg2XYSeq 19).1| ≤
        (4 / 1000 : ℝ) + (8 / 500 : ℝ) * (1 - (1 / 2 : ℝ) ^ k) ∧
      -1 ≤ (alg2XYSeq (19 + k)).1 ∧ (alg2XYSeq (19 + k)).1 ≤ 0 ∧
      -1 ≤ (alg2XYSeq (19 + k)).2 ∧ (alg2XYSeq (19 + k)).2 ≤ 0 := by
  have hs19 := alg2RunIvZ_sound 19 alg2RunIvZ_19_ok
  have h19 := alg2XYSeq_19_bounds
  induction k with
  | zero =>
    have hyx : |(alg2XYSeq 19).2 - (alg2XYSeq 19).1| ≤ 4 / 1000 := by
      rw [abs_le]; constructor <;> linarith [h19.1, h19.2.1, h19.2.2.1, h19.2.2.2]
    refine ⟨by norm_num, ?_, hs19.2.2.2.2.1, hs19.2.2.2.2.2.1, hs19.2.2.2.2.2.2.1,
      hs19.2.2.2.2.2.2.2⟩
    simpa using hyx.trans (by norm_num : (4 / 1000 : ℝ) ≤ (4 / 1000 : ℝ) + (8 / 500 : ℝ) * (1 - 1))
  | succ k ih =>
    rcases ih with ⟨_, hky, hkx1, hkx2, hky1, hky2⟩
    have hz_ge : 500 * (2 : ℝ) ^ k ≤ alg2DoublingZeta (19 + k) := alg2DoublingZeta_19_add k
    have hz_pos : 0 < alg2DoublingZeta (19 + k) := alg2DoublingZeta_pos (19 + k)
    have h2z : 2 / alg2DoublingZeta (19 + k) ≤ (2 / 500 : ℝ) * (1 / 2 : ℝ) ^ k := by
      calc
        2 / alg2DoublingZeta (19 + k) ≤ 2 / (500 * (2 : ℝ) ^ k) :=
          div_le_div_of_nonneg_left zero_le_two (by positivity) hz_ge
        _ = (2 / 500 : ℝ) * (1 / 2 : ℝ) ^ k := by
          rw [one_div, inv_pow]; ring
    have hx_step : |(alg2XYSeq (19 + (k + 1))).1 - (alg2XYSeq (19 + k)).2| ≤
        (2 / 500 : ℝ) * (1 / 2 : ℝ) ^ k := by
      rw [show 19 + (k + 1) = (19 + k) + 1 by omega]
      exact (alg2CounterStepPhi_sub_le hz_pos hky1 hky2).trans h2z
    have hkx_next : |(alg2XYSeq (19 + (k + 1))).1 - (alg2XYSeq 19).1| ≤
        (4 / 1000 : ℝ) + (8 / 500 : ℝ) * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by
      calc
        |(alg2XYSeq (19 + (k + 1))).1 - (alg2XYSeq 19).1|
            ≤ |(alg2XYSeq (19 + (k + 1))).1 - (alg2XYSeq (19 + k)).2| +
                |(alg2XYSeq (19 + k)).2 - (alg2XYSeq 19).1| := abs_sub_le _ _ _
        _ ≤ (2 / 500 : ℝ) * (1 / 2 : ℝ) ^ k +
              ((4 / 1000 : ℝ) + (8 / 500 : ℝ) * (1 - (1 / 2 : ℝ) ^ k)) :=
          add_le_add hx_step hky
        _ ≤ (4 / 1000 : ℝ) + (8 / 500 : ℝ) * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by
          rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
    have hpow_le1 : 1 - (1 / 2 : ℝ) ^ (k + 1) ≤ 1 :=
      sub_le_self _ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1))
    have hnx1 : -1 ≤ (alg2XYSeq (19 + (k + 1))).1 := by
      have hbd : |(alg2XYSeq (19 + (k + 1))).1 - (alg2XYSeq 19).1| ≤ 4 / 1000 + 8 / 500 :=
        hkx_next.trans
          (add_le_add le_rfl (mul_le_of_le_one_right (by norm_num) hpow_le1))
      linarith [(abs_le.mp hbd).1, h19.1]
    have hnx2 : (alg2XYSeq (19 + (k + 1))).1 ≤ 0 := by
      have hbd : |(alg2XYSeq (19 + (k + 1))).1 - (alg2XYSeq 19).1| ≤ 4 / 1000 + 8 / 500 :=
        hkx_next.trans
          (add_le_add le_rfl (mul_le_of_le_one_right (by norm_num) hpow_le1))
      linarith [(abs_le.mp hbd).2, h19.2.1]
    have hy_step : |(alg2XYSeq (19 + (k + 1))).2 - (alg2XYSeq (19 + (k + 1))).1| ≤
        (2 / 500 : ℝ) * (1 / 2 : ℝ) ^ k := by
      rw [show 19 + (k + 1) = (19 + k) + 1 by omega]
      exact (alg2CounterStepPhiPrime_sub_le hz_pos hnx1 hnx2).trans h2z
    have hky_next : |(alg2XYSeq (19 + (k + 1))).2 - (alg2XYSeq 19).1| ≤
        (4 / 1000 : ℝ) + (8 / 500 : ℝ) * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by
      calc
        |(alg2XYSeq (19 + (k + 1))).2 - (alg2XYSeq 19).1|
            ≤ |(alg2XYSeq (19 + (k + 1))).2 - (alg2XYSeq (19 + (k + 1))).1| +
                |(alg2XYSeq (19 + (k + 1))).1 - (alg2XYSeq 19).1| := abs_sub_le _ _ _
        _ ≤ (2 / 500 : ℝ) * (1 / 2 : ℝ) ^ k +
              ((2 / 500 : ℝ) * (1 / 2 : ℝ) ^ k +
                ((4 / 1000 : ℝ) + (8 / 500 : ℝ) * (1 - (1 / 2 : ℝ) ^ k))) :=
          add_le_add hy_step (by
            calc
              |(alg2XYSeq (19 + (k + 1))).1 - (alg2XYSeq 19).1|
                  ≤ |(alg2XYSeq (19 + (k + 1))).1 - (alg2XYSeq (19 + k)).2| +
                      |(alg2XYSeq (19 + k)).2 - (alg2XYSeq 19).1| := abs_sub_le _ _ _
              _ ≤ _ := add_le_add hx_step hky)
        _ = (4 / 1000 : ℝ) + (8 / 500 : ℝ) * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by
          rw [pow_succ]; ring
    have hny1 : -1 ≤ (alg2XYSeq (19 + (k + 1))).2 := by
      have hbd : |(alg2XYSeq (19 + (k + 1))).2 - (alg2XYSeq 19).1| ≤ 4 / 1000 + 8 / 500 :=
        hky_next.trans
          (add_le_add le_rfl (mul_le_of_le_one_right (by norm_num) hpow_le1))
      linarith [(abs_le.mp hbd).1, h19.1]
    have hny2 : (alg2XYSeq (19 + (k + 1))).2 ≤ 0 := by
      have hbd : |(alg2XYSeq (19 + (k + 1))).2 - (alg2XYSeq 19).1| ≤ 4 / 1000 + 8 / 500 :=
        hky_next.trans
          (add_le_add le_rfl (mul_le_of_le_one_right (by norm_num) hpow_le1))
      linarith [(abs_le.mp hbd).2, h19.2.1]
    exact ⟨hkx_next, hky_next, hnx1, hnx2, hny1, hny2⟩

/-- **Counterexample to local optimality of `(P_4)` in Algorithm 2 (Section VI-A)**:
there exists a non-degenerate `M = N = K = 2` active RIS system with non-zero self-interference
`H ≠ 0` and `∀ k n, sys.f k n ≠ 0` such that the exact Algorithm 2 sequence
(`φ⁰ = (φ')⁰ = ψ^{opt}`, `ζ_t = 10^{-3} · 2^t`) is bounded, satisfies asymptotic consensus
(`φ' - φ → 0`, `ζ_t ‖φ' - φ‖² → 0`, `q - f → 0`), and converges to a consensus limit `φ*`,
**yet** `φ*` is **not** a local minimizer (or global minimizer) of `(P_4)` (`siCostF`):
every neighborhood of `φ*` contains a point `φ'` with
`siCostF sys H ψOpt φ' < siCostF sys H ψOpt φ*`. -/
theorem exists_alg2_doubling_convergent_not_localOpt :
    ∃ (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
      (ψOpt : Fin sys.N → ℂ) (φ φ' : ℕ → Fin sys.N → ℂ) (φStar : Fin sys.N → ℂ),
      sys.M = 2 ∧ sys.N = 2 ∧ sys.K = 2 ∧
      H ≠ 0 ∧ (∀ k n, sys.f k n ≠ 0) ∧
      φ 0 = ψOpt ∧ φ' 0 = ψOpt ∧
      (∀ t, φ (t + 1) = siPhiUpdate sys H ψOpt (alg2DoublingZeta t) (φ' t)) ∧
      (∀ t, φ' (t + 1) = siPhiPrimeUpdate sys H ψOpt (alg2DoublingZeta t) (φ (t + 1))) ∧
      (∃ R : ℝ, ∀ t i, ‖φ t i‖ ≤ R) ∧
      Tendsto φ atTop (𝓝 φStar) ∧
      Tendsto φ' atTop (𝓝 φStar) ∧
      Tendsto (fun t ↦ vecNormSq (φ' (t + 1) - φ (t + 1))) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ alg2DoublingZeta t * vecNormSq (φ' (t + 1) - φ (t + 1))) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ siPenalizedCostQ sys H ψOpt (alg2DoublingZeta t)
          (φ (t + 1)) (φ' (t + 1)) - siCostF sys H ψOpt (φ (t + 1))) atTop (𝓝 0) ∧
      siCostF sys H ψOpt (fun _ ↦ -(1 / 2 : ℂ)) < siCostF sys H ψOpt φStar ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ φ_better : Fin sys.N → ℂ,
          (∀ i, ‖φ_better i - φStar i‖ < ε) ∧
          siCostF sys H ψOpt φ_better < siCostF sys H ψOpt φStar := by
  let sys : ActiveRISSystem :=
    { M := 2, N := 2, K := 2, G := 1,
      h := fun k m ↦ if k = m then 1 else 0,
      f := fun k n ↦ if k = 0 then 1 else if n = 0 then 1 else -1,
      σsq := 1, σvsq := 1, pBsMax := 1, pAMax := 1,
      hσsq := one_pos, hσvsq := one_pos, hP_bs := one_pos, hP_a := one_pos }
  let H : Matrix (Fin sys.N) (Fin sys.N) ℂ := 1
  let ψOpt : Fin sys.N → ℂ := fun _ ↦ -1
  have hH_ne : H ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin sys.N) (Fin sys.N) ℂ ↦ M 0 0) h0
    simp [H] at h00
  have hf_ne : ∀ k n, sys.f k n ≠ 0 := by
    intro k n
    fin_cases k <;> fin_cases n <;> simp [sys]
  have hphi_upd (ζ : ℝ) (hζ : 0 < ζ) (y : ℝ) :
      siPhiUpdate sys H ψOpt ζ (fun _ ↦ (y : ℂ)) =
        fun _ ↦ ((alg2CounterStepPhi ζ y : ℝ) : ℂ) := by
    have hden : (1 + y) ^ 2 + ζ ≠ 0 := by positivity
    have hmat : siPhiMatrix sys H ζ (fun _ ↦ (y : ℂ)) =
        (((1 + y) ^ 2 + ζ : ℝ) : ℂ) • (1 : Matrix (Fin sys.N) (Fin sys.N) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sys, H, siPhiMatrix_apply, siMatB_apply, Matrix.mul_apply,
          Fin.sum_univ_two] <;> ring
    have hinv : (siPhiMatrix sys H ζ (fun _ ↦ (y : ℂ)))⁻¹ =
        ((((1 + y) ^ 2 + ζ)⁻¹ : ℝ) : ℂ) • 1 := by
      rw [hmat]
      apply Matrix.inv_eq_left_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hden, Complex.ofReal_one, one_smul]
    have hrhs : siPhiRHS sys H ψOpt ζ (fun _ ↦ (y : ℂ)) =
        fun _ ↦ ((ζ * y - (1 + y) : ℝ) : ℂ) := by
      funext i
      fin_cases i <;>
        · simp [sys, H, ψOpt, siPhiRHS_apply, siMatB_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two]
          ring
    funext i
    rw [siPhiUpdate_apply, hinv, hrhs, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul, alg2CounterStepPhi,
      div_eq_inv_mul]
  have hphip_upd (ζ : ℝ) (hζ : 0 < ζ) (x : ℝ) :
      siPhiPrimeUpdate sys H ψOpt ζ (fun _ ↦ (x : ℂ)) =
        fun _ ↦ ((alg2CounterStepPhiPrime ζ x : ℝ) : ℂ) := by
    have hden : x ^ 2 + ζ ≠ 0 := by positivity
    have hmat : siPhiPrimeMatrix sys H ζ (fun _ ↦ (x : ℂ)) =
        ((x ^ 2 + ζ : ℝ) : ℂ) • (1 : Matrix (Fin sys.N) (Fin sys.N) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sys, H, siPhiPrimeMatrix_apply, siMatD_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] <;> ring
    have hinv : (siPhiPrimeMatrix sys H ζ (fun _ ↦ (x : ℂ)))⁻¹ =
        (((x ^ 2 + ζ)⁻¹ : ℝ) : ℂ) • 1 := by
      rw [hmat]
      apply Matrix.inv_eq_left_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hden, Complex.ofReal_one, one_smul]
    have hrhs : siPhiPrimeRHS sys H ψOpt ζ (fun _ ↦ (x : ℂ)) =
        fun _ ↦ ((ζ * x + x * (-1 - x) : ℝ) : ℂ) := by
      funext i
      fin_cases i <;>
        · simp [sys, H, ψOpt, siPhiPrimeRHS_apply, siMatD_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two]
          ring
    funext i
    rw [siPhiPrimeUpdate_apply, hinv, hrhs, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul, alg2CounterStepPhiPrime,
      div_eq_inv_mul]
  let φ : ℕ → Fin sys.N → ℂ := fun t _ ↦ ((alg2XYSeq t).1 : ℂ)
  let φ' : ℕ → Fin sys.N → ℂ := fun t _ ↦ ((alg2XYSeq t).2 : ℂ)
  have h0_phi : φ 0 = ψOpt := by funext i; simp [φ, alg2XYSeq, ψOpt]
  have h0_phip : φ' 0 = ψOpt := by funext i; simp [φ', alg2XYSeq, ψOpt]
  have hstep1 : ∀ t, φ (t + 1) = siPhiUpdate sys H ψOpt (alg2DoublingZeta t) (φ' t) := fun t ↦ by
    change (fun _ ↦ ((alg2CounterStepPhi (alg2DoublingZeta t) (alg2XYSeq t).2 : ℝ) : ℂ)) =
      siPhiUpdate sys H ψOpt (alg2DoublingZeta t) (fun _ ↦ ((alg2XYSeq t).2 : ℂ))
    exact (hphi_upd (alg2DoublingZeta t) (alg2DoublingZeta_pos t) (alg2XYSeq t).2).symm
  have hstep2 : ∀ t, φ' (t + 1) = siPhiPrimeUpdate sys H ψOpt (alg2DoublingZeta t) (φ (t + 1)) :=
    fun t ↦ by
      change (fun _ ↦ ((alg2CounterStepPhiPrime (alg2DoublingZeta t)
          (alg2XYSeq (t + 1)).1 : ℝ) : ℂ)) =
        siPhiPrimeUpdate sys H ψOpt (alg2DoublingZeta t) (fun _ ↦ ((alg2XYSeq (t + 1)).1 : ℂ))
      exact (hphip_upd (alg2DoublingZeta t) (alg2DoublingZeta_pos t) (alg2XYSeq (t + 1)).1).symm
  have hxy_range : ∀ t, -1 ≤ (alg2XYSeq t).1 ∧ (alg2XYSeq t).1 ≤ 0 ∧
      -1 ≤ (alg2XYSeq t).2 ∧ (alg2XYSeq t).2 ≤ 0 := by
    intro t
    by_cases ht : t ≤ 19
    · exact (alg2RunIvZ_sound t (alg2RunIvZ_ok_le_19 t ht)).2.2.2.2
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 19 ≤ t)
      exact (alg2XYSeq_tail_bounds k).2.2
  have hbdd : ∃ R : ℝ, ∀ t i, ‖φ t i‖ ≤ R := by
    refine ⟨1, fun t i ↦ ?_⟩
    simp only [φ, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_le]
    exact ⟨(hxy_range t).1, (hxy_range t).2.1.trans zero_le_one⟩
  have hcons := alg2_bounded_consensus_of_tendsto sys H ψOpt alg2DoublingZeta_pos
    tendsto_alg2DoublingZeta_atTop hstep2 hbdd
  have hcauchy : CauchySeq (fun t ↦ (alg2XYSeq t).1) := by
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) ((2 : ℝ) ^ 19) (by norm_num) ?_
    intro n
    by_cases hn : n < 19
    · have hdiff_le : dist (alg2XYSeq n).1 (alg2XYSeq (n + 1)).1 ≤ 2 := by
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [(hxy_range n).1, (hxy_range n).2.1,
          (hxy_range (n + 1)).1, (hxy_range (n + 1)).2.1]
      have hpow18 : (1 / 2 : ℝ) ^ (18 : ℕ) ≤ (1 / 2 : ℝ) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hpow : (2 : ℝ) ≤ ((2 : ℝ) ^ 19) * (1 / 2 : ℝ) ^ n := by
        calc
          (2 : ℝ) = ((2 : ℝ) ^ 19) * (1 / 2 : ℝ) ^ (18 : ℕ) := by norm_num
          _ ≤ ((2 : ℝ) ^ 19) * (1 / 2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left hpow18 (by positivity)
      exact hdiff_le.trans hpow
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 19 ≤ n)
      have hz_ge := alg2DoublingZeta_19_add k
      have hz_pos := alg2DoublingZeta_pos (19 + k)
      have h2z : 2 / alg2DoublingZeta (19 + k) ≤ (2 / 500 : ℝ) * (1 / 2 : ℝ) ^ k := by
        calc
          2 / alg2DoublingZeta (19 + k) ≤ 2 / (500 * (2 : ℝ) ^ k) :=
            div_le_div_of_nonneg_left zero_le_two (by positivity) hz_ge
          _ = (2 / 500 : ℝ) * (1 / 2 : ℝ) ^ k := by rw [one_div, inv_pow]; ring
      have hx_step : |(alg2XYSeq (19 + k + 1)).1 - (alg2XYSeq (19 + k)).2| ≤
          (2 / 500 : ℝ) * (1 / 2 : ℝ) ^ k :=
        (alg2CounterStepPhi_sub_le hz_pos (hxy_range (19 + k)).2.2.1
          (hxy_range (19 + k)).2.2.2).trans h2z
      have hy_prev : |(alg2XYSeq (19 + k)).2 - (alg2XYSeq (19 + k)).1| ≤
          (4 / 500 : ℝ) * (1 / 2 : ℝ) ^ k := by
        cases k with
        | zero =>
          have h19 := alg2XYSeq_19_bounds
          have : |(alg2XYSeq 19).2 - (alg2XYSeq 19).1| ≤ 4 / 1000 := by
            rw [abs_le]; constructor <;> linarith [h19.1, h19.2.1, h19.2.2.1, h19.2.2.2]
          linarith
        | succ k' =>
          have hz'_ge := alg2DoublingZeta_19_add k'
          have hz'_pos := alg2DoublingZeta_pos (19 + k')
          have h2z' : 2 / alg2DoublingZeta (19 + k') ≤ (2 / 500 : ℝ) * (1 / 2 : ℝ) ^ k' := by
            calc
              2 / alg2DoublingZeta (19 + k') ≤ 2 / (500 * (2 : ℝ) ^ k') :=
                div_le_div_of_nonneg_left zero_le_two (by positivity) hz'_ge
              _ = (2 / 500 : ℝ) * (1 / 2 : ℝ) ^ k' := by rw [one_div, inv_pow]; ring
          have hy' : |(alg2XYSeq (19 + k' + 1)).2 - (alg2XYSeq (19 + k' + 1)).1| ≤
              (2 / 500 : ℝ) * (1 / 2 : ℝ) ^ k' :=
            (alg2CounterStepPhiPrime_sub_le hz'_pos (hxy_range (19 + k' + 1)).1
              (hxy_range (19 + k' + 1)).2.1).trans h2z'
          have hhalf :
              (2 / 500 : ℝ) * (1 / 2 : ℝ) ^ k' = (4 / 500 : ℝ) * (1 / 2 : ℝ) ^ (k' + 1) := by
            rw [pow_succ]; ring
          rw [show 19 + (k' + 1) = 19 + k' + 1 by omega]
          exact hy'.trans_eq hhalf
      have hdist : dist (alg2XYSeq (19 + k)).1 (alg2XYSeq (19 + k + 1)).1 ≤
          (1 : ℝ) * (1 / 2 : ℝ) ^ k := by
        rw [Real.dist_eq, abs_sub_comm]
        exact (abs_sub_le _ (alg2XYSeq (19 + k)).2 _).trans (by
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k])
      have hpow_eq : (1 : ℝ) * (1 / 2 : ℝ) ^ k =
          ((2 : ℝ) ^ 19) * (1 / 2 : ℝ) ^ (19 + k) := by
        rw [pow_add]; ring
      exact hdist.trans_eq hpow_eq
  obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  let φStar : Fin sys.N → ℂ := fun _ ↦ (xStar : ℂ)
  have hφ_lim : Tendsto φ atTop (𝓝 φStar) := by
    rw [tendsto_pi_nhds]
    intro i
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hxStar
  have hφ'_lim : Tendsto φ' atTop (𝓝 φStar) := by
    have hdiff0 : Tendsto (fun t ↦ φ' (t + 1) - φ (t + 1)) atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro i
      change Tendsto (fun t ↦ (φ' (t + 1) - φ (t + 1)) i) atTop (𝓝 (0 : ℂ))
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsq : Tendsto (fun t ↦ ‖(φ' (t + 1) - φ (t + 1)) i‖ ^ 2) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcons.1
          (fun _ ↦ sq_nonneg _) (fun t ↦ ?_)
        rw [vecNormSq_apply]
        exact Finset.single_le_sum (f := fun j ↦ ‖(φ' (t + 1) - φ (t + 1)) j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
    have hshift : Tendsto (fun t ↦ φ (t + 1)) atTop (𝓝 φStar) :=
      hφ_lim.comp (tendsto_add_atTop_nat 1)
    have hsum : Tendsto (fun t ↦ φ' (t + 1)) atTop (𝓝 φStar) := by
      simpa using hdiff0.add hshift
    exact (tendsto_add_atTop_iff_nat 1).mp hsum
  have hxStar_bounds : (-430 / 1000 : ℝ) ≤ xStar ∧ xStar ≤ (-380 / 1000 : ℝ) := by
    have h19 := alg2XYSeq_19_bounds
    have htail_ev : ∀ᶠ t in atTop,
        (-430 / 1000 : ℝ) ≤ (alg2XYSeq t).1 ∧ (alg2XYSeq t).1 ≤ (-380 / 1000 : ℝ) := by
      rw [eventually_atTop]
      refine ⟨19, fun t ht ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      have hpow_le1 : 1 - (1 / 2 : ℝ) ^ k ≤ 1 :=
        sub_le_self _ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k)
      have hbd := (alg2XYSeq_tail_bounds k).1.trans
        (add_le_add le_rfl (mul_le_of_le_one_right (by norm_num) hpow_le1))
      rw [abs_le] at hbd
      exact ⟨by linarith [h19.1], by linarith [h19.2.1]⟩
    exact ⟨ge_of_tendsto hxStar (htail_ev.mono fun _ h ↦ h.1),
      le_of_tendsto hxStar (htail_ev.mono fun _ h ↦ h.2)⟩
  have hcost_real (x : ℝ) :
      siCostF sys H ψOpt (fun _ ↦ (x : ℂ)) = 2 * (x + x ^ 2 + 1) ^ 2 := by
    have hnorm : ‖((x : ℂ) + (x : ℂ) * (x : ℂ) + 1)‖ ^ 2 = (x + x ^ 2 + 1) ^ 2 := by
      rw [show (x : ℂ) + (x : ℂ) * (x : ℂ) + 1 = ((x + x ^ 2 + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp [sys, H, ψOpt, siCostF_apply, vecNormSq_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, hnorm]
    ring
  have hmin_lt : siCostF sys H ψOpt (fun _ ↦ -(1 / 2 : ℂ)) < siCostF sys H ψOpt φStar := by
    have hneg : (fun _ : Fin sys.N ↦ -(1 / 2 : ℂ)) = fun _ ↦ (((-(1 / 2) : ℝ) : ℂ)) := by
      funext _; push_cast; rfl
    rw [hneg, hcost_real]
    change 2 * (-(1 / 2 : ℝ) + (-(1 / 2 : ℝ)) ^ 2 + 1) ^ 2 < siCostF sys H ψOpt φStar
    rw [show φStar = fun _ ↦ (xStar : ℂ) from rfl, hcost_real]
    have hx_val : xStar + xStar ^ 2 + 1 = (xStar + 1 / 2) ^ 2 + 3 / 4 := by ring
    have hx_pos : 0 < xStar + xStar ^ 2 + 1 := by linarith [sq_nonneg (xStar + 1 / 2)]
    have hgap : (-(1 / 2 : ℝ) + (-(1 / 2 : ℝ)) ^ 2 + 1) < xStar + xStar ^ 2 + 1 := by
      nlinarith [hxStar_bounds.2]
    nlinarith
  refine ⟨sys, H, ψOpt, φ, φ', φStar, rfl, rfl, rfl, hH_ne, hf_ne, h0_phi, h0_phip, hstep1,
    hstep2, hbdd, hφ_lim, hφ'_lim, hcons.1, hcons.2.1, hcons.2.2, hmin_lt, ?_⟩
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 100)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ_le : δ ≤ 1 / 100 := min_le_right _ _
  let x' : ℝ := xStar - δ
  refine ⟨fun _ ↦ (x' : ℂ), fun i ↦ ?_, ?_⟩
  · simp only [φStar]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, show x' - xStar = -δ by ring,
      abs_neg, abs_of_pos hδ_pos]
    exact hδ_lt_ε
  · rw [hcost_real]
    rw [show φStar = fun _ ↦ (xStar : ℂ) from rfl, hcost_real]
    have h1 : 0 < x' + x' ^ 2 + 1 := by
      have : x' + x' ^ 2 + 1 = (x' + 1 / 2) ^ 2 + 3 / 4 := by ring
      linarith [sq_nonneg (x' + 1 / 2)]
    have h2 : x' + x' ^ 2 + 1 < xStar + xStar ^ 2 + 1 := by
      have : (xStar + xStar ^ 2 + 1) - (x' + x' ^ 2 + 1) = δ * (1 + xStar + x') := by
        dsimp only [x']; ring
      have hpos_fac : 0 < 1 + xStar + x' := by
        dsimp only [x']; linarith [hxStar_bounds.1]
      linarith [mul_pos hδ_pos hpos_fac]
    nlinarith

end

end Papers.arxiv_2103_15154
