module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Descombes, Boris Pioline, "On the
   existence of scaling multi-centered black holes", arXiv:2110.06652 (v3),
   https://arxiv.org/abs/2110.06652, DOI: https://doi.org/10.1007/s00023-022-01185-x. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_06652.HiggsSelfStability

import Papers.arxiv_2110_06652.NonAbelianKempfNessAux
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Abelian Kempf–Ness Existence of D-Term Solutions for King-Stable Quiver Representations

This module proves the forward direction of King's non-Abelian Kempf–Ness correspondence
(King 1994, Proposition 6.5, cited in Section 3.1 of Descombes and Pioline,
*On the existence of scaling multi-centered black holes*, `arXiv:2110.06652v3`):
every complex quiver representation `φ : TauCeti.dimensionRepSpace ℂ V d` that is
King `ζ`-stable (`TauCeti.IsKingStable ζ φ.toQuiverRep`) lies in the `TauCeti.GaugeGroup` orbit
of a solution to the Fayet–Iliopoulos D-term equations `IsDTermSolution ζ`.

## Main declarations

* `Papers.arxiv_2110_06652.exists_gauge_isDTermSolution_of_isKingStable`: King's Proposition 6.5
  (forward direction), guaranteeing a gauge-equivalent D-term solution for any King-stable
  complex quiver representation on a finite quiver.
* `Papers.arxiv_2110_06652.isPotentialSolution_gauge_smul`: gauge invariance of F-term criticality
  `IsPotentialSolution ν`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_06652

open Quiver Topology Filter Matrix
open scoped BigOperators Topology ComplexOrder Matrix.Norms.Frobenius

universe u v

section NonAbelianKempfNess

private theorem tendsto_sum_finset {α : Type*} (s : Finset α) (f : α → ℕ → ℝ) (g : α → ℝ)
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (g a))) :
    Tendsto (fun n ↦ ∑ a ∈ s, f a n) atTop (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s hni ih =>
    have hadd : Tendsto (fun n ↦ f a n + ∑ b ∈ s, f b n) atTop
        (𝓝 (g a + ∑ b ∈ s, g b)) :=
      (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    simpa only [Finset.sum_insert hni] using hadd

private theorem tendsto_sum_finset_complex {α : Type*} (s : Finset α) (f : α → ℕ → ℂ)
    (g : α → ℂ) (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (g a))) :
    Tendsto (fun n ↦ ∑ a ∈ s, f a n) atTop (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s hni ih =>
    have hadd : Tendsto (fun n ↦ f a n + ∑ b ∈ s, f b n) atTop
        (𝓝 (g a + ∑ b ∈ s, g b)) :=
      (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    simpa only [Finset.sum_insert hni] using hadd

private theorem tendsto_matrix_entry {m n : ℕ} {f : ℕ → Matrix (Fin m) (Fin n) ℂ}
    {M : Matrix (Fin m) (Fin n) ℂ} (hf : Tendsto f atTop (𝓝 M)) (i : Fin m) (j : Fin n) :
    Tendsto (fun k ↦ f k i j) atTop (𝓝 (M i j)) := by
  have hf' : Tendsto (fun k i' j' ↦ f k i' j') atTop (𝓝 (fun i' j' ↦ M i' j')) := hf
  exact (continuous_apply j).continuousAt.tendsto.comp
    ((continuous_apply i).continuousAt.tendsto.comp hf')

private theorem kempfNessFunc_coercive {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ}
    {ζ : V → ℝ} {φ : TauCeti.dimensionRepSpace ℂ V d}
    (hstab : TauCeti.IsKingStable ζ φ.toQuiverRep) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ C₀ : ℝ, ∀ A : HermTuple V d,
      (∀ i : V, (A i).IsHermitian) → (∑ i : V, ((A i).trace).re) = 0 →
      c₁ * ‖A‖ - C₀ ≤ kempfNessFunc ζ φ A := by
  classical
  have hdim_pos : 0 < ∑ i : V, d i := by
    have hp := (TauCeti.isKingStable_iff.mp hstab).1
    rw [TauCeti.QuiverSubrep.totalDim_top] at hp
    simp_rw [dimVector_toQuiverRep] at hp
    exact hp
  have hVne : Nonempty V := by
    by_contra hne
    have h0 : (∑ i : V, d i) = 0 := Finset.sum_eq_zero fun i ↦ (hne ⟨i⟩).elim
    omega
  by_contra hnot
  push Not at hnot
  choose A hA_herm hA_tr hA_lt using
    fun n : ℕ ↦ hnot (1 / ((n : ℝ) + 1)) (by positivity) (n : ℝ)
  let Cζ : ℝ := ∑ i : V, |ζ i| * (d i : ℝ)
  have hCζ_nonneg : 0 ≤ Cζ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hlin_lower (B : HermTuple V d) : -Cζ * ‖B‖ ≤ kempfNessFunc ζ φ B := by
    have hsum_nn : 0 ≤ ∑ a : Total V, arrowNormSq ((expHalfGauge B • φ) a.left a.right a.hom) :=
      Finset.sum_nonneg fun _ _ ↦ arrowNormSq_nonneg _
    have htr_bd : |∑ i : V, ζ i * ((B i).trace).re| ≤ Cζ * ‖B‖ := by
      calc
        |∑ i : V, ζ i * ((B i).trace).re|
          ≤ ∑ i : V, |ζ i * ((B i).trace).re| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : V, |ζ i| * |((B i).trace).re| := by simp_rw [abs_mul]
        _ ≤ ∑ i : V, |ζ i| * ((d i : ℝ) * ‖B‖) := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              ((abs_re_trace_le_card_mul_norm (B i)).trans
                (mul_le_mul_of_nonneg_left (norm_le_pi_norm B i) (Nat.cast_nonneg _)))
              (abs_nonneg _)
        _ = Cζ * ‖B‖ := by
            dsimp only [Cζ]; simp_rw [← mul_assoc, ← Finset.sum_mul]
    rw [kempfNessFunc_def]
    linarith [neg_abs_le (∑ i : V, ζ i * ((B i).trace).re)]
  have htend_norm : Tendsto (fun n ↦ ‖A n‖) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro R
    obtain ⟨N, hN⟩ := exists_nat_gt (max 0 R * (Cζ + 1))
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 : -Cζ * ‖A n‖ < (1 / ((n : ℝ) + 1)) * ‖A n‖ - (n : ℝ) :=
      (hlin_lower (A n)).trans_lt (hA_lt n)
    have h2 : (1 / ((n : ℝ) + 1)) * ‖A n‖ ≤ 1 * ‖A n‖ :=
      mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (by linarith) (by positivity)) (norm_nonneg _)
    have h3 : (n : ℝ) < (Cζ + 1) * ‖A n‖ := by linarith
    have hnR : max 0 R * (Cζ + 1) < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
    have h4 : (Cζ + 1) * max 0 R < (Cζ + 1) * ‖A n‖ := by linarith
    have h5 : max 0 R < ‖A n‖ := lt_of_mul_lt_mul_left h4 (by positivity)
    exact ((le_max_right 0 R).trans_lt h5).le
  obtain ⟨N₀, hN₀⟩ := (tendsto_atTop_atTop.mp htend_norm) 1
  let A' : ℕ → HermTuple V d := fun n ↦ A (n + N₀)
  have hr_pos (n : ℕ) : 0 < ‖A' n‖ := lt_of_lt_of_le one_pos (hN₀ (n + N₀) (Nat.le_add_left N₀ n))
  let r : ℕ → ℝ := fun n ↦ ‖A' n‖
  let Ahat : ℕ → HermTuple V d := fun n ↦ (r n)⁻¹ • A' n
  have hAhat_herm (n : ℕ) (i : V) : (Ahat n i).IsHermitian :=
    isHermitian_smul_real (hA_herm (n + N₀) i) (r n)⁻¹
  have hAhat_norm (n : ℕ) : ‖Ahat n‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos n).le),
      inv_mul_cancel₀ (hr_pos n).ne']
  have hAhat_tr (n : ℕ) : ∑ i : V, ((Ahat n i).trace).re = 0 := by
    have htr_i (i : V) : ((Ahat n i).trace).re = (r n)⁻¹ * ((A' n i).trace).re := by
      change ((((r n)⁻¹ : ℝ) • A' n i).trace).re = _
      rw [← Complex.coe_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    simp_rw [htr_i, ← Finset.mul_sum]
    rw [show (∑ i : V, (A' n i).trace.re) = 0 from hA_tr (n + N₀), mul_zero]
  let U : ℕ → ∀ i : V, Matrix (Fin (d i)) (Fin (d i)) ℂ :=
    fun n i ↦ (hAhat_herm n i).eigenvectorUnitary
  let lam : ℕ → ∀ i : V, Fin (d i) → ℝ :=
    fun n i ↦ (hAhat_herm n i).eigenvalues
  let Kcomp :
      Set ((∀ i : V, Matrix (Fin (d i)) (Fin (d i)) ℂ) × (∀ i : V, Fin (d i) → ℝ)) :=
    (Set.pi Set.univ fun i ↦ (Matrix.unitaryGroup (Fin (d i)) ℂ : Set _)) ×ˢ
      (Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1)
  have hKcomp_compact : IsCompact Kcomp :=
    (isCompact_univ_pi fun i ↦ isCompact_unitaryGroup_fin (d i)).prod
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hmem_Kcomp (n : ℕ) : (U n, lam n) ∈ Kcomp := by
    refine ⟨fun i _ ↦ (hAhat_herm n i).eigenvectorUnitary.2, fun i _ k _ ↦ ?_⟩
    have hsq_le : lam n i k ^ 2 ≤ 1 := by
      calc
        lam n i k ^ 2 ≤ ∑ l : Fin (d i), lam n i l ^ 2 :=
          Finset.single_le_sum (fun l _ ↦ sq_nonneg _) (Finset.mem_univ k)
        _ = matNormSq (Ahat n i) := (herm_frobenius_norm_sq_eq_sum_sq_eigenvalues _).symm
        _ = ‖Ahat n i‖ ^ 2 := matNormSq_eq_norm_sq (Ahat n i)
        _ ≤ ‖Ahat n‖ ^ 2 := by
            gcongr; exact norm_le_pi_norm (Ahat n) i
        _ = 1 := by rw [hAhat_norm n, one_pow]
    exact abs_le_of_sq_le_sq' (by simpa using hsq_le) zero_le_one
  have : Countable V := Finite.to_countable
  have (i : V) : FirstCountableTopology (Matrix (Fin (d i)) (Fin (d i)) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin (d i) → Fin (d i) → ℂ))
  obtain ⟨⟨Uinf, laminf⟩, hinf_mem, σ, hσ_mono, hσ_tend⟩ :=
    hKcomp_compact.tendsto_subseq hmem_Kcomp
  have hU_tend : ∀ i : V, Tendsto (fun n ↦ U (σ n) i) atTop (𝓝 (Uinf i)) := fun i ↦
    (continuous_apply i).continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.comp hσ_tend)
  have hlam_tend : ∀ i : V, ∀ k : Fin (d i),
      Tendsto (fun n ↦ lam (σ n) i k) atTop (𝓝 (laminf i k)) := fun i k ↦
    (continuous_apply k).continuousAt.tendsto.comp
      ((continuous_apply i).continuousAt.tendsto.comp
        (continuous_snd.continuousAt.tendsto.comp hσ_tend))
  have hsum0_inf : ∑ i : V, ∑ k : Fin (d i), laminf i k = 0 := by
    have ht : Tendsto (fun n ↦ ∑ i : V, ∑ k : Fin (d i), lam (σ n) i k) atTop
        (𝓝 (∑ i : V, ∑ k : Fin (d i), laminf i k)) :=
      tendsto_sum_finset Finset.univ _ _ fun i _ ↦
        tendsto_sum_finset Finset.univ _ _ fun k _ ↦ hlam_tend i k
    have hzero : (fun n ↦ ∑ i : V, ∑ k : Fin (d i), lam (σ n) i k) = fun _ ↦ (0 : ℝ) :=
      funext fun n ↦ by
        have htr_lam (i : V) : ∑ k : Fin (d i), lam (σ n) i k = ((Ahat (σ n) i).trace).re :=
          (herm_trace_eq_sum_eigenvalues (hAhat_herm (σ n) i)).symm
        simp_rw [htr_lam]
        exact hAhat_tr (σ n)
    rw [hzero] at ht
    have h : (0 : ℝ) = ∑ i : V, ∑ k : Fin (d i), laminf i k :=
      tendsto_nhds_unique tendsto_const_nhds ht
    exact h.symm
  have hsum_sq_inf : 1 ≤ ∑ i : V, ∑ k : Fin (d i), laminf i k ^ 2 := by
    have hsq_ge (n : ℕ) : 1 ≤ ∑ i : V, ∑ k : Fin (d i), lam (σ n) i k ^ 2 := by
      have hnorm1 : ‖Ahat (σ n)‖ = 1 := hAhat_norm (σ n)
      obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun i : V ↦ ‖Ahat (σ n) i‖₊)
      have hni₁ : ‖Ahat (σ n) i₁‖ = 1 := by
        have hle : ‖Ahat (σ n) i₁‖ ≤ 1 := hnorm1 ▸ norm_le_pi_norm (Ahat (σ n)) i₁
        have hge : 1 ≤ ‖Ahat (σ n) i₁‖ := by
          rw [← hnorm1, Pi.norm_def]
          have hle_sup : Finset.univ.sup (fun b : V ↦ ‖Ahat (σ n) b‖₊) ≤ ‖Ahat (σ n) i₁‖₊ :=
            Finset.sup_le fun i _ ↦ by
              rw [← hi₁]
              exact Finset.le_sup' (fun j : V ↦ ‖Ahat (σ n) j‖₊) (Finset.mem_univ i)
          exact NNReal.coe_le_coe.mpr hle_sup
        exact le_antisymm hle hge
      calc
        (1 : ℝ) = ‖Ahat (σ n) i₁‖ ^ 2 := by rw [hni₁, one_pow]
        _ = matNormSq (Ahat (σ n) i₁) := (matNormSq_eq_norm_sq (Ahat (σ n) i₁)).symm
        _ = ∑ k : Fin (d i₁), lam (σ n) i₁ k ^ 2 :=
            herm_frobenius_norm_sq_eq_sum_sq_eigenvalues _
        _ ≤ ∑ i : V, ∑ k : Fin (d i), lam (σ n) i k ^ 2 :=
            Finset.single_le_sum (s := Finset.univ)
              (f := fun i : V ↦ ∑ k : Fin (d i), lam (σ n) i k ^ 2)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (Finset.mem_univ i₁)
    have ht : Tendsto (fun n ↦ ∑ i : V, ∑ k : Fin (d i), lam (σ n) i k ^ 2) atTop
        (𝓝 (∑ i : V, ∑ k : Fin (d i), laminf i k ^ 2)) :=
      tendsto_sum_finset Finset.univ _ _ fun i _ ↦
        tendsto_sum_finset Finset.univ _ _ fun k _ ↦ (hlam_tend i k).pow 2
    exact ge_of_tendsto ht (Eventually.of_forall hsq_ge)
  let Uinf_u : ∀ i : V, Matrix.unitaryGroup (Fin (d i)) ℂ :=
    fun i ↦ ⟨Uinf i, hinf_mem.1 i trivial⟩
  let g_inf : TauCeti.GaugeGroup ℂ (fun i : V ↦ Fin (d i) → ℂ) :=
    gaugeOfUnits fun i ↦ unitaryToUnits (Uinf_u i)
  let ψinf : TauCeti.dimensionRepSpace ℂ V d := g_inf⁻¹ • φ
  have hstab_ψinf : TauCeti.IsKingStable ζ ψinf.toQuiverRep :=
    (TauCeti.isKingStable_congr (TauCeti.RepSpace.isoOfSmulEq g_inf⁻¹ rfl) ζ).mp hstab
  have hmono_inf : ∀ (a : Total V) (l : Fin (d a.right)) (k : Fin (d a.left)),
      LinearMap.toMatrix' (ψinf a.left a.right a.hom) l k ≠ 0 →
      laminf a.right l ≤ laminf a.left k := by
    intro a l k hne
    by_contra hlt
    push Not at hlt
    let M₀ := LinearMap.toMatrix' (φ a.left a.right a.hom)
    have hψ_eq : LinearMap.toMatrix' (ψinf a.left a.right a.hom) =
        (Uinf a.right)ᴴ * M₀ * (Uinf a.left) := by
      dsimp only [ψinf, g_inf]
      rw [toMatrix'_gaugeOfUnits_inv_smul, unitaryToUnits_inv_val, unitaryToUnits_val]
    let Mn (n : ℕ) : Matrix (Fin (d a.right)) (Fin (d a.left)) ℂ :=
      (U (σ n) a.right)ᴴ * M₀ * (U (σ n) a.left)
    have hMn_entry : Tendsto (fun n ↦ Mn n l k) atTop
        (𝓝 (LinearMap.toMatrix' (ψinf a.left a.right a.hom) l k)) := by
      rw [hψ_eq]
      simp only [Mn, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine tendsto_sum_finset_complex Finset.univ _ _ fun p _ ↦
        (tendsto_sum_finset_complex Finset.univ _ _ fun q _ ↦ ?_).mul ?_
      · exact (continuous_star.continuousAt.tendsto.comp
          (tendsto_matrix_entry (hU_tend a.right) q l)).mul tendsto_const_nhds
      · exact tendsto_matrix_entry (hU_tend a.left) p k
    have hMn_tend : Tendsto (fun n ↦ ‖Mn n l k‖ ^ 2) atTop
        (𝓝 (‖LinearMap.toMatrix' (ψinf a.left a.right a.hom) l k‖ ^ 2)) :=
      (hMn_entry.norm).pow 2
    let c₀ : ℝ := ‖LinearMap.toMatrix' (ψinf a.left a.right a.hom) l k‖ ^ 2 / 2
    have hc₀_pos : 0 < c₀ := by positivity
    have hev_c₀ : ∀ᶠ n in atTop, c₀ ≤ ‖Mn n l k‖ ^ 2 :=
      hMn_tend (Ici_mem_nhds (by have h := hc₀_pos; dsimp only [c₀] at h ⊢; linarith))
    let ε : ℝ := (laminf a.right l - laminf a.left k) / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    have hev_ε : ∀ᶠ n in atTop, ε ≤ lam (σ n) a.right l - lam (σ n) a.left k :=
      ((hlam_tend a.right l).sub (hlam_tend a.left k)) (Ici_mem_nhds (by dsimp only [ε]; linarith))
    have hr_tend : Tendsto (fun n ↦ r (σ n)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun B ↦ by
        obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp htend_norm B
        exact ⟨N, fun n hn ↦ hN (σ n + N₀) (by have hle : n ≤ σ n := hσ_mono.id_le n; omega)⟩
    have hterm_le (n : ℕ) :
        ‖Mn n l k‖ ^ 2 * Real.exp (r (σ n) * (lam (σ n) a.right l - lam (σ n) a.left k)) ≤
        (1 + Cζ) * r (σ n) := by
      have hA_eq (i : V) : A' (σ n) i = r (σ n) • Ahat (σ n) i := by
        simp [Ahat, r, smul_smul, mul_inv_cancel₀ (hr_pos (σ n)).ne']
      have hspec :
          matNormSq (LinearMap.toMatrix' ((expHalfGauge (A' (σ n)) • φ) a.left a.right a.hom)) =
          ∑ l' : Fin (d a.right), ∑ k' : Fin (d a.left),
            ‖Mn n l' k'‖ ^ 2 *
              Real.exp (r (σ n) * (lam (σ n) a.right l' - lam (σ n) a.left k')) := by
        have hsm : (1 / 2 : ℂ) • A' (σ n) a.right =
            (((r (σ n) / 2 : ℝ) : ℂ)) • Ahat (σ n) a.right := by
          rw [hA_eq a.right, ← Complex.coe_smul, smul_smul]; congr 1; push_cast; ring
        have hsmL : -((1 / 2 : ℂ) • A' (σ n) a.left) =
            -(((r (σ n) / 2 : ℝ) : ℂ)) • Ahat (σ n) a.left := by
          rw [hA_eq a.left, ← Complex.coe_smul, smul_smul, ← neg_smul]; congr 1; push_cast; ring
        rw [toMatrix'_expHalfGauge_smul, hsm, hsmL]
        exact matNormSq_herm_t_spectral (hAhat_herm (σ n) a.right) (hAhat_herm (σ n) a.left)
          M₀ (r (σ n))
      have hsingle :
          ‖Mn n l k‖ ^ 2 * Real.exp (r (σ n) * (lam (σ n) a.right l - lam (σ n) a.left k)) ≤
          ∑ b : Total V, arrowNormSq ((expHalfGauge (A' (σ n)) • φ) b.left b.right b.hom) := by
        have hs1 : ‖Mn n l k‖ ^ 2 *
            Real.exp (r (σ n) * (lam (σ n) a.right l - lam (σ n) a.left k)) ≤
            ∑ k' : Fin (d a.left),
              ‖Mn n l k'‖ ^ 2 *
                Real.exp (r (σ n) * (lam (σ n) a.right l - lam (σ n) a.left k')) :=
          Finset.single_le_sum (s := Finset.univ)
            (f := fun k' : Fin (d a.left) ↦
              ‖Mn n l k'‖ ^ 2 * Real.exp (r (σ n) * (lam (σ n) a.right l - lam (σ n) a.left k')))
            (fun _ _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
            (Finset.mem_univ k)
        have hs2 : (∑ k' : Fin (d a.left), ‖Mn n l k'‖ ^ 2 *
              Real.exp (r (σ n) * (lam (σ n) a.right l - lam (σ n) a.left k'))) ≤
            matNormSq
              (LinearMap.toMatrix' ((expHalfGauge (A' (σ n)) • φ) a.left a.right a.hom)) := by
          rw [hspec]
          exact Finset.single_le_sum (s := Finset.univ)
            (f := fun l' : Fin (d a.right) ↦ ∑ k' : Fin (d a.left),
              ‖Mn n l' k'‖ ^ 2 *
                Real.exp (r (σ n) * (lam (σ n) a.right l' - lam (σ n) a.left k')))
            (fun (l' : Fin (d a.right)) _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
            (Finset.mem_univ l)
        rw [matNormSq_eq_arrowNormSq] at hs2
        exact (hs1.trans hs2).trans
          (Finset.single_le_sum (s := Finset.univ)
            (f := fun b : Total V ↦
              arrowNormSq ((expHalfGauge (A' (σ n)) • φ) b.left b.right b.hom))
            (fun _ _ ↦ arrowNormSq_nonneg _) (Finset.mem_univ a))
      have hkn_bd :
          ∑ b : Total V, arrowNormSq ((expHalfGauge (A' (σ n)) • φ) b.left b.right b.hom) ≤
          (1 + Cζ) * r (σ n) := by
        have hk1 : kempfNessFunc ζ φ (A' (σ n)) <
            (1 / ((σ n + N₀ : ℕ) + 1 : ℝ)) * r (σ n) - ((σ n + N₀ : ℕ) : ℝ) :=
          hA_lt (σ n + N₀)
        have hk2 :
            (1 / ((σ n + N₀ : ℕ) + 1 : ℝ)) * r (σ n) - ((σ n + N₀ : ℕ) : ℝ) ≤ r (σ n) := by
          have hle1 : (1 / ((σ n + N₀ : ℕ) + 1 : ℝ)) * r (σ n) ≤ 1 * r (σ n) :=
            mul_le_mul_of_nonneg_right
              (div_le_one_of_le₀ (by linarith) (by positivity)) (hr_pos (σ n)).le
          linarith [show (0 : ℝ) ≤ (σ n + N₀ : ℕ) from Nat.cast_nonneg _]
        have htr_bd : -(Cζ * r (σ n)) ≤ ∑ i : V, ζ i * ((A' (σ n) i).trace).re := by
          have h1 : |∑ i : V, ζ i * ((A' (σ n) i).trace).re| ≤ Cζ * r (σ n) := by
            calc
              |∑ i : V, ζ i * ((A' (σ n) i).trace).re|
                ≤ ∑ i : V, |ζ i| * |((A' (σ n) i).trace).re| := by
                  simpa only [abs_mul] using
                    Finset.abs_sum_le_sum_abs (fun i : V ↦ ζ i * ((A' (σ n) i).trace).re)
                      Finset.univ
              _ ≤ ∑ i : V, |ζ i| * ((d i : ℝ) * r (σ n)) := by
                  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
                    ((abs_re_trace_le_card_mul_norm (A' (σ n) i)).trans
                      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (A' (σ n)) i)
                        (Nat.cast_nonneg _)))
                    (abs_nonneg _)
              _ = Cζ * r (σ n) := by
                  dsimp only [Cζ]; simp_rw [← mul_assoc, ← Finset.sum_mul]
          linarith [neg_abs_le (∑ i : V, ζ i * ((A' (σ n) i).trace).re)]
        rw [kempfNessFunc_def] at hk1
        linarith
      exact hsingle.trans hkn_bd
    have hcontra : ∀ᶠ n in atTop, r (σ n) ≤ 4 * (1 + Cζ) / (c₀ * ε ^ 2) := by
      filter_upwards [hev_c₀, hev_ε] with n hcn hεn
      have hr0 : 0 < r (σ n) := hr_pos (σ n)
      have hexp_ge : (ε * r (σ n) / 2) ^ 2 ≤
          Real.exp (r (σ n) * (lam (σ n) a.right l - lam (σ n) a.left k)) := by
        have h1 : 1 + ε * r (σ n) / 2 ≤ Real.exp (ε * r (σ n) / 2) := by
          linarith [Real.add_one_le_exp (ε * r (σ n) / 2)]
        have h2 : 0 ≤ ε * r (σ n) / 2 := by positivity
        have h3 : (ε * r (σ n) / 2) ^ 2 ≤ (Real.exp (ε * r (σ n) / 2)) ^ 2 := by nlinarith
        have h4 : (Real.exp (ε * r (σ n) / 2)) ^ 2 = Real.exp (ε * r (σ n)) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have h5 : Real.exp (ε * r (σ n)) ≤
            Real.exp (r (σ n) * (lam (σ n) a.right l - lam (σ n) a.left k)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        linarith
      have hquad : c₀ * (ε * r (σ n) / 2) ^ 2 ≤ (1 + Cζ) * r (σ n) :=
        (mul_le_mul hcn hexp_ge (by positivity) (by positivity)).trans (hterm_le n)
      have hquad2 : (c₀ * ε ^ 2 / 4) * r (σ n) ^ 2 ≤ (1 + Cζ) * r (σ n) := by linarith
      have hlin : (c₀ * ε ^ 2 / 4) * r (σ n) ≤ 1 + Cζ := by nlinarith
      rw [le_div_iff₀ (by positivity)]
      linarith
    obtain ⟨n, hn1, hn2⟩ :=
      (hcontra.and (hr_tend (Ioi_mem_atTop (4 * (1 + Cζ) / (c₀ * ε ^ 2))))).exists
    exact hn2.not_ge hn1
  have hδ_pos : 0 < ∑ i : V, ∑ k : Fin (d i), ζ i * laminf i k :=
    king_stable_abel_sum_pos hstab_ψinf laminf hsum0_inf hsum_sq_inf hmono_inf
  let δ := ∑ i : V, ∑ k : Fin (d i), ζ i * laminf i k
  have htr_tend : Tendsto (fun n ↦ ∑ i : V, ζ i * ((Ahat (σ n) i).trace).re) atTop (𝓝 δ) := by
    have hrew : (fun n ↦ ∑ i : V, ζ i * ((Ahat (σ n) i).trace).re) =
        fun n ↦ ∑ i : V, ∑ k : Fin (d i), ζ i * lam (σ n) i k := funext fun n ↦ by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [herm_trace_eq_sum_eigenvalues (hAhat_herm (σ n) i), Finset.mul_sum]
    rw [hrew]
    exact tendsto_sum_finset Finset.univ _ _ fun i _ ↦
      tendsto_sum_finset Finset.univ _ _ fun k _ ↦ tendsto_const_nhds.mul (hlam_tend i k)
  have hev_δ : ∀ᶠ n in atTop, δ / 2 ≤ ∑ i : V, ζ i * ((Ahat (σ n) i).trace).re :=
    htr_tend (Ici_mem_nhds (by linarith))
  have hev_small : ∀ᶠ n in atTop, 1 / ((σ n + N₀ : ℕ) + 1 : ℝ) < δ / 2 := by
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / δ)
    refine eventually_atTop.mpr ⟨M, fun n hn ↦ ?_⟩
    have h1 : (2 / δ) < ((σ n + N₀ : ℕ) + 1 : ℝ) := by
      have hle_n : n ≤ σ n := hσ_mono.id_le n
      have hle : M ≤ σ n + N₀ + 1 := by omega
      exact hM.trans_le (by exact_mod_cast hle)
    have h2 : (2 : ℝ) < δ * ((σ n + N₀ : ℕ) + 1 : ℝ) := by
      linarith [(div_lt_iff₀ hδ_pos).mp h1]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  obtain ⟨n, hn1, hn2⟩ := (hev_δ.and hev_small).exists
  have hA_eq (i : V) : A' (σ n) i = r (σ n) • Ahat (σ n) i := by
    simp [Ahat, r, smul_smul, mul_inv_cancel₀ (hr_pos (σ n)).ne']
  have htr_lower : (δ / 2) * r (σ n) ≤ ∑ i : V, ζ i * ((A' (σ n) i).trace).re := by
    have htr_s : (∑ i : V, ζ i * ((A' (σ n) i).trace).re) =
        r (σ n) * ∑ i : V, ζ i * ((Ahat (σ n) i).trace).re := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hA_eq i, ← Complex.coe_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      ring
    rw [htr_s]
    nlinarith [hr_pos (σ n)]
  have hkn_lower : (δ / 2) * r (σ n) ≤ kempfNessFunc ζ φ (A' (σ n)) := by
    have hnn :
        0 ≤ ∑ a : Total V, arrowNormSq ((expHalfGauge (A' (σ n)) • φ) a.left a.right a.hom) :=
      Finset.sum_nonneg fun _ _ ↦ arrowNormSq_nonneg _
    rw [kempfNessFunc_def]
    linarith
  have hk_lt := hA_lt (σ n + N₀)
  have hlt1 : (δ / 2) * r (σ n) < (1 / ((σ n + N₀ : ℕ) + 1 : ℝ)) * r (σ n) - ((σ n + N₀ : ℕ) : ℝ) :=
    hkn_lower.trans_lt hk_lt
  have hlt2 : (1 / ((σ n + N₀ : ℕ) + 1 : ℝ)) * r (σ n) < (δ / 2) * r (σ n) :=
    mul_lt_mul_of_pos_right hn2 (hr_pos (σ n))
  linarith [show (0 : ℝ) ≤ (σ n + N₀ : ℕ) from Nat.cast_nonneg _]

private theorem kempfNessFunc_shift_eq {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ}
    {ζ : V → ℝ} (htop0 : ∑ i : V, ζ i * (d i : ℝ) = 0)
    (φ : TauCeti.dimensionRepSpace ℂ V d) (A : HermTuple V d) (c : ℝ) :
    kempfNessFunc ζ φ (fun i ↦ A i + (c : ℂ) • 1) = kempfNessFunc ζ φ A := by
  let A' : HermTuple V d := fun i ↦ A i + (c : ℂ) • 1
  have hexp_scalar (i : V) (s : ℝ) :
      NormedSpace.exp ((s : ℂ) • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ)) =
        (Real.exp s : ℂ) • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
    have hdiag : ((s : ℂ) • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ)) =
        Matrix.diagonal (fun _ ↦ (s : ℂ)) := by
      ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]
    have hdiag' : ((Real.exp s : ℂ) • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ)) =
        Matrix.diagonal (fun _ ↦ (Real.exp s : ℂ)) := by
      ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hdiag, hdiag', Matrix.exp_diagonal]
    congr 1; ext k
    change (Pi.evalRingHom (fun _ : Fin (d i) ↦ ℂ) k)
      (NormedSpace.exp (fun _ ↦ (s : ℂ))) = _
    rw [NormedSpace.map_exp (Pi.evalRingHom (fun _ : Fin (d i) ↦ ℂ) k) (continuous_apply k)]
    change NormedSpace.exp (s : ℂ) = _
    rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]
  have hexp_shift (i : V) :
      NormedSpace.exp ((1 / 2 : ℂ) • A' i) =
      (Real.exp (c / 2) : ℂ) • NormedSpace.exp ((1 / 2 : ℂ) • A i) := by
    have hadd : (1 / 2 : ℂ) • A' i =
        (1 / 2 : ℂ) • A i + ((c / 2 : ℝ) : ℂ) • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
      dsimp only [A']; rw [smul_add, smul_smul]; congr 2; push_cast; ring
    have hcomm : Commute ((1 / 2 : ℂ) • A i)
        (((c / 2 : ℝ) : ℂ) • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ)) :=
      (Commute.one_right _).smul_right _
    rw [hadd, Matrix.exp_add_of_commute _ _ hcomm, hexp_scalar i (c / 2),
      Algebra.mul_smul_comm, mul_one]
  have hexp_shift_neg (i : V) :
      NormedSpace.exp (-((1 / 2 : ℂ) • A' i)) =
      (Real.exp (-(c / 2)) : ℂ) • NormedSpace.exp (-((1 / 2 : ℂ) • A i)) := by
    have hadd : -((1 / 2 : ℂ) • A' i) =
        -((1 / 2 : ℂ) • A i) +
          ((-(c / 2) : ℝ) : ℂ) • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
      dsimp only [A']; rw [smul_add, neg_add, ← neg_smul, ← neg_smul, smul_smul]
      congr 2; push_cast; ring
    have hcomm : Commute (-((1 / 2 : ℂ) • A i))
        (((-(c / 2) : ℝ) : ℂ) • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ)) :=
      (Commute.one_right _).smul_right _
    rw [hadd, Matrix.exp_add_of_commute _ _ hcomm, hexp_scalar i (-(c / 2)),
      Algebra.mul_smul_comm, mul_one]
  have hrep_eq : expHalfGauge A' • φ = expHalfGauge A • φ := by
    refine TauCeti.RepSpace.ext fun i j e ↦ LinearMap.toMatrix'.injective ?_
    have hL := toMatrix'_expHalfGauge_smul A' φ ⟨i, j, e⟩
    have hR := toMatrix'_expHalfGauge_smul A φ ⟨i, j, e⟩
    dsimp only at hL hR
    rw [hL, hR, hexp_shift j, hexp_shift_neg i, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, Complex.ofReal_one, one_smul]
  have htr_eq : (∑ i : V, ζ i * ((A' i).trace).re) = ∑ i : V, ζ i * ((A i).trace).re := by
    have htr_i (i : V) : ((A' i).trace).re = ((A i).trace).re + c * (d i : ℝ) := by
      simp [A', Matrix.trace_add, Matrix.trace_smul]
    simp_rw [htr_i, mul_add, Finset.sum_add_distrib, show ∀ i : V,
      ζ i * (c * (d i : ℝ)) = c * (ζ i * (d i : ℝ)) from fun _ ↦ by ring,
      ← Finset.mul_sum, htop0, mul_zero, add_zero]
  rw [kempfNessFunc_def, kempfNessFunc_def, hrep_eq, htr_eq]

private theorem kempfNess_perturbation_ge {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ}
    {ζ : V → ℝ} {φ : TauCeti.dimensionRepSpace ℂ V d}
    {Astar : HermTuple V d} (hAstar_herm : ∀ i : V, (Astar i).IsHermitian)
    (hmin_all : ∀ B : HermTuple V d, (∀ i : V, (B i).IsHermitian) →
      kempfNessFunc ζ φ Astar ≤ kempfNessFunc ζ φ B)
    (X : HermTuple V d) (hX : ∀ i : V, (X i).IsHermitian) (t : ℝ) :
    (∑ a : Total V, arrowNormSq ((expHalfGauge Astar • φ) a.left a.right a.hom)) ≤
      (∑ a : Total V,
        arrowNormSq ((expHalfGauge (t • X) • (expHalfGauge Astar • φ)) a.left a.right a.hom)) +
      t * ∑ i : V, ζ i * ((X i).trace).re := by
  let ψ := expHalfGauge Astar • φ
  let gt : ∀ i : V, (Matrix (Fin (d i)) (Fin (d i)) ℂ)ˣ := fun i ↦
    expMatrixUnit (((t / 2 : ℝ) : ℂ) • X i) * expMatrixUnit ((1 / 2 : ℂ) • Astar i)
  let Pt : ∀ i : V, Matrix (Fin (d i)) (Fin (d i)) ℂ := fun i ↦ (gt i).1ᴴ * (gt i).1
  have hPt_posDef (i : V) : (Pt i).PosDef := by
    refine Matrix.PosDef.conjTranspose_mul_self (gt i).1 fun v₁ v₂ hmul ↦ ?_
    have h1 := congrArg ((gt i)⁻¹.1 *ᵥ ·) hmul
    simpa [Matrix.mulVec_mulVec] using h1
  choose Bt hBt_herm hBt_exp using fun i : V ↦ exists_herm_exp_eq_of_posDef (hPt_posDef i)
  have hmin := hmin_all Bt hBt_herm
  have hnorm_eq :
      (∑ a : Total V, arrowNormSq ((expHalfGauge Bt • φ) a.left a.right a.hom)) =
      ∑ a : Total V, arrowNormSq ((expHalfGauge (t • X) • ψ) a.left a.right a.hom) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← matNormSq_eq_arrowNormSq, ← matNormSq_eq_arrowNormSq]
    let Fa := LinearMap.toMatrix' (φ a.left a.right a.hom)
    have hLHS :
        matNormSq (LinearMap.toMatrix' ((expHalfGauge Bt • φ) a.left a.right a.hom)) =
        ((Pt a.right * Fa * NormedSpace.exp (-Bt a.left) * Faᴴ).trace).re := by
      rw [toMatrix'_expHalfGauge_smul, matNormSq_eq_re_trace_conjTranspose_mul]
      let ER := NormedSpace.exp ((1 / 2 : ℂ) • Bt a.right)
      let EL := NormedSpace.exp (-((1 / 2 : ℂ) • Bt a.left))
      have hconjR : ERᴴ = ER := by
        simpa [ER] using (isHermitian_smul_real (hBt_herm a.right) (1 / 2)).exp.eq
      have hconjL : ELᴴ = EL := by
        simpa [EL, neg_smul] using (isHermitian_smul_real (hBt_herm a.left) (-(1 / 2))).exp.eq
      have hsqR : ER * ER = Pt a.right := by
        dsimp only [ER]
        rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul,
          show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, one_smul, hBt_exp a.right]
      have hsqL : EL * EL = NormedSpace.exp (-Bt a.left) := by
        dsimp only [EL]
        rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← neg_add, ← add_smul,
          show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, one_smul]
      have htr :
          ((ER * Fa * EL)ᴴ * (ER * Fa * EL)).trace =
          (Pt a.right * Fa * NormedSpace.exp (-Bt a.left) * Faᴴ).trace := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hconjR, hconjL,
          Matrix.trace_mul_comm]
        have hstep1 :
            ER * Fa * EL * (EL * (Faᴴ * ER)) =
            ER * (Fa * (EL * EL) * Faᴴ) * ER := by
          simp only [Matrix.mul_assoc]
        have hstep2 :
            ER * (ER * (Fa * NormedSpace.exp (-Bt a.left) * Faᴴ)) =
            (ER * ER) * (Fa * NormedSpace.exp (-Bt a.left) * Faᴴ) := by
          simp only [Matrix.mul_assoc]
        have hstep3 :
            Pt a.right * (Fa * NormedSpace.exp (-Bt a.left) * Faᴴ) =
            Pt a.right * Fa * NormedSpace.exp (-Bt a.left) * Faᴴ := by
          simp only [Matrix.mul_assoc]
        rw [hstep1, hsqL, Matrix.trace_mul_comm, hstep2, hsqR, hstep3]
      exact congrArg Complex.re htr
    have hRHS :
        matNormSq (LinearMap.toMatrix' ((expHalfGauge (t • X) • ψ) a.left a.right a.hom)) =
        ((Pt a.right * Fa * NormedSpace.exp (-Bt a.left) * Faᴴ).trace).re := by
      have hsm : expHalfGauge (t • X) • ψ = gaugeOfUnits gt • φ :=
        expHalfGauge_smul_smul_eq X Astar t φ
      rw [hsm, toMatrix'_gaugeOfUnits_smul, matNormSq_eq_re_trace_conjTranspose_mul]
      have hinv_L : (gt a.left)⁻¹.1 * ((gt a.left)⁻¹.1)ᴴ =
          NormedSpace.exp (-Bt a.left) := by
        have hmul1 : Pt a.left * ((gt a.left)⁻¹.1 * ((gt a.left)⁻¹.1)ᴴ) = 1 := by
          calc
            (gt a.left).1ᴴ * (gt a.left).1 * ((gt a.left)⁻¹.1 * ((gt a.left)⁻¹.1)ᴴ)
              = (gt a.left).1ᴴ * ((gt a.left).1 * (gt a.left)⁻¹.1) * ((gt a.left)⁻¹.1)ᴴ := by
                simp only [Matrix.mul_assoc]
            _ = (gt a.left).1ᴴ * ((gt a.left)⁻¹.1)ᴴ := by simp
            _ = ((gt a.left)⁻¹.1 * (gt a.left).1)ᴴ := by rw [Matrix.conjTranspose_mul]
            _ = 1 := by simp
        have hinv_B : NormedSpace.exp (-Bt a.left) * Pt a.left = 1 := by
          rw [← hBt_exp a.left,
            ← Matrix.exp_add_of_commute _ _ ((Commute.refl (Bt a.left)).neg_left),
            neg_add_cancel, NormedSpace.exp_zero]
        calc
          (gt a.left)⁻¹.1 * ((gt a.left)⁻¹.1)ᴴ
            = (NormedSpace.exp (-Bt a.left) * Pt a.left) *
                ((gt a.left)⁻¹.1 * ((gt a.left)⁻¹.1)ᴴ) := by rw [hinv_B, Matrix.one_mul]
          _ = NormedSpace.exp (-Bt a.left) *
                (Pt a.left * ((gt a.left)⁻¹.1 * ((gt a.left)⁻¹.1)ᴴ)) := by
              simp only [Matrix.mul_assoc]
          _ = NormedSpace.exp (-Bt a.left) := by rw [hmul1, Matrix.mul_one]
      have htr :
          (((gt a.right).1 * Fa * (gt a.left)⁻¹.1)ᴴ *
              ((gt a.right).1 * Fa * (gt a.left)⁻¹.1)).trace =
          (Pt a.right * Fa * NormedSpace.exp (-Bt a.left) * Faᴴ).trace := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.trace_mul_comm]
        have hstep1 :
            (gt a.right).1 * Fa * (gt a.left)⁻¹.1 *
              (((gt a.left)⁻¹.1)ᴴ * (Faᴴ * (gt a.right).1ᴴ)) =
            ((gt a.right).1 * Fa * ((gt a.left)⁻¹.1 * ((gt a.left)⁻¹.1)ᴴ) * Faᴴ) *
              (gt a.right).1ᴴ := by
          simp only [Matrix.mul_assoc]
        have hstep2 :
            ((gt a.right).1ᴴ * ((gt a.right).1 * Fa * NormedSpace.exp (-Bt a.left) * Faᴴ)) =
            (Pt a.right * Fa * NormedSpace.exp (-Bt a.left) * Faᴴ) := by
          dsimp only [Pt]; simp only [Matrix.mul_assoc]
        rw [hstep1, hinv_L, Matrix.trace_mul_comm]
        exact congrArg Matrix.trace hstep2
      exact congrArg Complex.re htr
    exact hLHS.trans hRHS.symm
  have htr_Bt (i : V) : ((Bt i).trace).re = ((Astar i).trace).re + t * ((X i).trace).re := by
    have hdet1 : Complex.exp (Bt i).trace = (Pt i).det := by
      rw [← herm_det_exp (hBt_herm i), hBt_exp i]
    have hdet2 : (Pt i).det =
        Complex.exp ((Astar i).trace + (t : ℂ) * (X i).trace) := by
      have hconjX : (NormedSpace.exp (((t / 2 : ℝ) : ℂ) • X i))ᴴ =
          NormedSpace.exp (((t / 2 : ℝ) : ℂ) • X i) := by
        simpa using (isHermitian_smul_real (hX i) (t / 2)).exp.eq
      have hconjA : (NormedSpace.exp ((1 / 2 : ℂ) • Astar i))ᴴ =
          NormedSpace.exp ((1 / 2 : ℂ) • Astar i) := by
        simpa using (isHermitian_smul_real (hAstar_herm i) (1 / 2)).exp.eq
      have hPt_eq : Pt i =
          NormedSpace.exp ((1 / 2 : ℂ) • Astar i) *
            NormedSpace.exp ((t : ℂ) • X i) *
            NormedSpace.exp ((1 / 2 : ℂ) • Astar i) := by
        dsimp only [Pt, gt]
        simp only [Units.val_mul, expMatrixUnit_val, Matrix.conjTranspose_mul, hconjX, hconjA,
          Matrix.mul_assoc]
        have hexp_t :
            NormedSpace.exp (((t / 2 : ℝ) : ℂ) • X i) *
              NormedSpace.exp (((t / 2 : ℝ) : ℂ) • X i) =
            NormedSpace.exp ((t : ℂ) • X i) := by
          rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
          congr 2; push_cast; ring
        have hstep :
            NormedSpace.exp ((1 / 2 : ℂ) • Astar i) *
              (NormedSpace.exp (((t / 2 : ℝ) : ℂ) • X i) *
                (NormedSpace.exp (((t / 2 : ℝ) : ℂ) • X i) *
                  NormedSpace.exp ((1 / 2 : ℂ) • Astar i))) =
            NormedSpace.exp ((1 / 2 : ℂ) • Astar i) *
              (NormedSpace.exp (((t / 2 : ℝ) : ℂ) • X i) *
                NormedSpace.exp (((t / 2 : ℝ) : ℂ) • X i)) *
              NormedSpace.exp ((1 / 2 : ℂ) • Astar i) := by
          simp only [Matrix.mul_assoc]
        rw [hstep, hexp_t]; simp only [Matrix.mul_assoc]
      have hdetA : (NormedSpace.exp ((1 / 2 : ℂ) • Astar i)).det =
          Complex.exp (((1 / 2 : ℂ) • Astar i).trace) := by
        simpa using herm_det_exp (isHermitian_smul_real (hAstar_herm i) (1 / 2))
      rw [hPt_eq, Matrix.det_mul, Matrix.det_mul, hdetA,
        herm_det_exp (isHermitian_smul_real (hX i) t),
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [Matrix.trace_smul, smul_eq_mul]
      ring
    have hre_eq : Real.exp ((Bt i).trace.re) =
        Real.exp (((Astar i).trace).re + t * ((X i).trace).re) := by
      have h1 : Complex.exp (((Bt i).trace.re : ℝ) : ℂ) =
          Complex.exp ((((Astar i).trace).re + t * ((X i).trace).re : ℝ) : ℂ) := by
        rw [← herm_trace_re (hBt_herm i)]
        rw [herm_trace_re (hAstar_herm i), herm_trace_re (hX i)] at hdet2
        simpa [Complex.ofReal_add, Complex.ofReal_mul] using hdet1.trans hdet2
      rw [← Complex.ofReal_exp, ← Complex.ofReal_exp] at h1
      exact Complex.ofReal_injective h1
    exact Real.exp_injective hre_eq
  rw [kempfNessFunc_def, kempfNessFunc_def] at hmin
  rw [hnorm_eq] at hmin
  simp_rw [htr_Bt, mul_add, Finset.sum_add_distrib, show ∀ i : V,
    ζ i * (t * ((X i).trace).re) = t * (ζ i * ((X i).trace).re) from fun _ ↦ by ring,
    ← Finset.mul_sum] at hmin
  linarith

private theorem kempfNess_perturbation_hasDerivAt {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ}
    (ζ : V → ℝ) (ψ : TauCeti.dimensionRepSpace ℂ V d)
    (X : HermTuple V d) (hX : ∀ i : V, (X i).IsHermitian) :
    HasDerivAt
      (fun t : ℝ ↦
        (∑ a : Total V, arrowNormSq ((expHalfGauge (t • X) • ψ) a.left a.right a.hom)) +
          t * ∑ i : V, ζ i * ((X i).trace).re)
      ((∑ a : Total V, ∑ l : Fin (d a.right), ∑ k : Fin (d a.left),
          ‖(((hX a.right).eigenvectorUnitary : Matrix (Fin (d a.right)) (Fin (d a.right)) ℂ)ᴴ *
            LinearMap.toMatrix' (ψ a.left a.right a.hom) *
            ((hX a.left).eigenvectorUnitary :
              Matrix (Fin (d a.left)) (Fin (d a.left)) ℂ)) l k‖ ^ 2 *
          ((hX a.right).eigenvalues l - (hX a.left).eigenvalues k)) +
        ∑ i : V, ζ i * ((X i).trace).re)
      0 := by
  have hf_eq :
      (fun t : ℝ ↦
        (∑ a : Total V, arrowNormSq ((expHalfGauge (t • X) • ψ) a.left a.right a.hom)) +
          t * ∑ i : V, ζ i * ((X i).trace).re) =
      fun t : ℝ ↦
        (∑ a : Total V, ∑ l : Fin (d a.right), ∑ k : Fin (d a.left),
          ‖(((hX a.right).eigenvectorUnitary :
              Matrix (Fin (d a.right)) (Fin (d a.right)) ℂ)ᴴ *
            LinearMap.toMatrix' (ψ a.left a.right a.hom) *
            ((hX a.left).eigenvectorUnitary :
              Matrix (Fin (d a.left)) (Fin (d a.left)) ℂ)) l k‖ ^ 2 *
          Real.exp (t * ((hX a.right).eigenvalues l - (hX a.left).eigenvalues k))) +
        t * ∑ i : V, ζ i * ((X i).trace).re := funext fun t ↦ by
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← matNormSq_eq_arrowNormSq, toMatrix'_expHalfGauge_smul]
    have hsmR : (1 / 2 : ℂ) • (t • X) a.right = ((t / 2 : ℝ) : ℂ) • X a.right := by
      rw [Pi.smul_apply, ← Complex.coe_smul, smul_smul]; congr 1
      push_cast; ring
    have hsmL : -((1 / 2 : ℂ) • (t • X) a.left) = -((t / 2 : ℝ) : ℂ) • X a.left := by
      rw [Pi.smul_apply, ← Complex.coe_smul, smul_smul, ← neg_smul]; congr 1
      push_cast; ring
    rw [hsmR, hsmL]
    exact matNormSq_herm_t_spectral (hX a.right) (hX a.left)
      (LinearMap.toMatrix' (ψ a.left a.right a.hom)) t
  rw [hf_eq]
  refine (HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun l _ ↦
    HasDerivAt.fun_sum fun k _ ↦ ?_).add ?_
  · let c := ‖(((hX a.right).eigenvectorUnitary :
        Matrix (Fin (d a.right)) (Fin (d a.right)) ℂ)ᴴ *
      LinearMap.toMatrix' (ψ a.left a.right a.hom) *
      ((hX a.left).eigenvectorUnitary :
        Matrix (Fin (d a.left)) (Fin (d a.left)) ℂ)) l k‖ ^ 2
    let lamDiff := (hX a.right).eigenvalues l - (hX a.left).eigenvalues k
    have hlin : HasDerivAt (fun t : ℝ ↦ t * lamDiff) lamDiff 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const lamDiff
    have hexp : HasDerivAt (fun t : ℝ ↦ c * Real.exp (t * lamDiff)) (c * lamDiff) 0 := by
      simpa [zero_mul, Real.exp_zero, mul_one] using
        ((Real.hasDerivAt_exp _).comp (0 : ℝ) hlin).const_mul c
    exact hexp
  · simpa using (hasDerivAt_id (0 : ℝ)).mul_const (∑ i : V, ζ i * ((X i).trace).re)

/-- **King's Proposition 6.5 (forward direction, non-Abelian Kempf–Ness)**: every complex quiver
representation `φ : TauCeti.dimensionRepSpace ℂ V d` on a finite quiver that is King `ζ`-stable
(`TauCeti.IsKingStable ζ φ.toQuiverRep`) lies in the `TauCeti.GaugeGroup` orbit of a solution to
the Fayet–Iliopoulos D-term equations `IsDTermSolution ζ`. -/
theorem exists_gauge_isDTermSolution_of_isKingStable {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] (ζ : V → ℝ) {d : V → ℕ}
    (φ : TauCeti.dimensionRepSpace ℂ V d)
    (hstab : TauCeti.IsKingStable ζ φ.toQuiverRep) :
    ∃ g : TauCeti.GaugeGroup ℂ (fun i : V ↦ Fin (d i) → ℂ), IsDTermSolution ζ (g • φ) := by
  classical
  have htop0 : ∑ i : V, ζ i * (d i : ℝ) = 0 := by
    have h0 := (TauCeti.isKingStable_iff.mp hstab).2.1
    rw [TauCeti.kingPairing_top] at h0
    refine h0.symm.trans ?_ |>.symm
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dimVector_toQuiverRep]
  have hdim_pos : 0 < ∑ i : V, d i := by
    have hp := (TauCeti.isKingStable_iff.mp hstab).1
    rw [TauCeti.QuiverSubrep.totalDim_top] at hp
    simp_rw [dimVector_toQuiverRep] at hp
    exact hp
  have hdimR_pos : (0 : ℝ) < ∑ i : V, (d i : ℝ) := by exact_mod_cast hdim_pos
  obtain ⟨c₁, hc₁_pos, C₀, hcoerc⟩ := kempfNessFunc_coercive hstab
  let HermSet : Set (HermTuple V d) := {A | ∀ i : V, (A i).IsHermitian}
  let TraceZeroSet : Set (HermTuple V d) := {A | ∑ i : V, ((A i).trace).re = 0}
  let H : Set (HermTuple V d) := HermSet ∩ TraceZeroSet
  have hHerm_closed : IsClosed HermSet := by
    change IsClosed {A : HermTuple V d | ∀ i, (A i)ᴴ = A i}
    rw [show {A : HermTuple V d | ∀ i, (A i)ᴴ = A i} = ⋂ i : V, {A | (A i)ᴴ = A i} by
      ext A; simp]
    exact isClosed_iInter fun i ↦
      isClosed_eq (continuous_conjTranspose_matrix.comp (continuous_apply i)) (continuous_apply i)
  have hTr_closed : IsClosed TraceZeroSet := by
    have hsumR (s : Finset V) (f : V → HermTuple V d → ℝ)
        (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s hni ih =>
        rw [show (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x from
          funext fun x ↦ Finset.sum_insert hni]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    have hsumC (i : V) (s : Finset (Fin (d i))) (f : Fin (d i) → HermTuple V d → ℂ)
        (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s hni ih =>
        rw [show (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x from
          funext fun x ↦ Finset.sum_insert hni]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    have hcont : Continuous (fun A : HermTuple V d ↦ ∑ i : V, ((A i).trace).re) := by
      refine hsumR Finset.univ (fun i A ↦ ((A i).trace).re) fun i _ ↦ ?_
      refine Complex.continuous_re.comp ?_
      simp only [Matrix.trace, Matrix.diag]
      exact hsumC i Finset.univ (fun k A ↦ A i k k) fun k _ ↦
        (continuous_apply_apply k k).comp (continuous_apply i)
    exact isClosed_eq hcont continuous_const
  have hH_closed : IsClosed H := hHerm_closed.inter hTr_closed
  let Rrad : ℝ := (|kempfNessFunc ζ φ 0| + |C₀| + 1) / c₁
  let K : Set (HermTuple V d) := H ∩ Metric.closedBall 0 Rrad
  have h0H : (0 : HermTuple V d) ∈ H :=
    ⟨fun i ↦ by simp, by simp [TraceZeroSet]⟩
  have h0K : (0 : HermTuple V d) ∈ K :=
    ⟨h0H, Metric.mem_closedBall.mpr (by rw [dist_self]; dsimp only [Rrad]; positivity)⟩
  obtain ⟨Astar, hAstarK, hminK⟩ :=
    ((isCompact_closedBall (0 : HermTuple V d) Rrad).inter_left hH_closed).exists_isMinOn
      ⟨0, h0K⟩ (continuous_kempfNessFunc ζ φ).continuousOn
  have hAstar_herm : ∀ i : V, (Astar i).IsHermitian := hAstarK.1.1
  have hminH : ∀ A ∈ H, kempfNessFunc ζ φ Astar ≤ kempfNessFunc ζ φ A := fun A hAH ↦ by
    by_cases hball : A ∈ Metric.closedBall (0 : HermTuple V d) Rrad
    · exact hminK ⟨hAH, hball⟩
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hball
      have hcr : |kempfNessFunc ζ φ 0| + |C₀| + 1 < c₁ * ‖A‖ := by
        have h := mul_lt_mul_of_pos_left hball hc₁_pos
        rwa [show c₁ * Rrad = |kempfNessFunc ζ φ 0| + |C₀| + 1 from
          mul_div_cancel₀ _ hc₁_pos.ne'] at h
      have hmin0 : kempfNessFunc ζ φ Astar ≤ kempfNessFunc ζ φ 0 := hminK h0K
      linarith [hcoerc A hAH.1 hAH.2, le_abs_self (kempfNessFunc ζ φ 0), le_abs_self C₀]
  have hmin_all : ∀ A : HermTuple V d, (∀ i : V, (A i).IsHermitian) →
      kempfNessFunc ζ φ Astar ≤ kempfNessFunc ζ φ A := fun A hAherm ↦ by
    let c : ℝ := -(∑ i : V, ((A i).trace).re) / (∑ i : V, (d i : ℝ))
    let A' : HermTuple V d := fun i ↦ A i + (c : ℂ) • 1
    have hA'_herm : ∀ i : V, (A' i).IsHermitian := fun i ↦ by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, (hAherm i).eq,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
        Complex.conj_ofReal]
    have hA'_tr : ∑ i : V, ((A' i).trace).re = 0 := by
      have htr_i (i : V) : ((A' i).trace).re = ((A i).trace).re + c * (d i : ℝ) := by
        simp [A', Matrix.trace_add, Matrix.trace_smul]
      simp_rw [htr_i, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp only [c]
      rw [div_mul_cancel₀ _ hdimR_pos.ne', add_neg_cancel]
    exact (kempfNessFunc_shift_eq htop0 φ A c).symm ▸ hminH A' ⟨hA'_herm, hA'_tr⟩
  let ψ : TauCeti.dimensionRepSpace ℂ V d := expHalfGauge Astar • φ
  have hvar (X : HermTuple V d) (hX : ∀ i : V, (X i).IsHermitian) :
      (∑ i : V, ((X i * dTermMatrix ζ ψ i).trace).re) = 0 := by
    let f : ℝ → ℝ := fun t ↦
      (∑ a : Total V, arrowNormSq ((expHalfGauge (t • X) • ψ) a.left a.right a.hom)) +
        t * ∑ i : V, ζ i * ((X i).trace).re
    have hf_ge (t : ℝ) : f 0 ≤ f t := by
      have h0 : f 0 = ∑ a : Total V, arrowNormSq (ψ a.left a.right a.hom) := by
        dsimp only [f]
        rw [zero_smul, expHalfGauge_zero, one_smul, zero_mul, add_zero]
      rw [h0]
      exact kempfNess_perturbation_ge hAstar_herm hmin_all X hX t
    have hloc : IsLocalMin f 0 := Filter.Eventually.of_forall hf_ge
    have hderiv0 : deriv f 0 = 0 := hloc.deriv_eq_zero
    have hhas := kempfNess_perturbation_hasDerivAt ζ ψ X hX
    have hval0 := hhas.deriv.symm.trans hderiv0
    rw [sum_trace_mul_dTermMatrix_spectral ζ ψ X hX]
    linarith
  have hD_zero : ∀ i : V, dTermMatrix ζ ψ i = 0 := fun i ↦ by
    have h0 := hvar (fun j ↦ dTermMatrix ζ ψ j) (fun j ↦ isHermitian_dTermMatrix ζ ψ j)
    have hre_sq (j : V) :
        ((dTermMatrix ζ ψ j * dTermMatrix ζ ψ j).trace).re = matNormSq (dTermMatrix ζ ψ j) := by
      conv_lhs => arg 1; arg 1; arg 1; rw [← (isHermitian_dTermMatrix ζ ψ j).eq]
      exact (matNormSq_eq_re_trace_conjTranspose_mul _).symm
    simp_rw [hre_sq] at h0
    have hi0 : matNormSq (dTermMatrix ζ ψ i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ matNormSq_nonneg _).mp h0 i (Finset.mem_univ i)
    exact (matNormSq_eq_zero_iff _).mp hi0
  refine ⟨expHalfGauge Astar, ?_⟩
  rw [isDTermSolution_def]
  dsimp only
  intro i
  have hi := congrArg Matrix.toLin' (hD_zero i)
  rw [toLin'_dTermMatrix, map_zero, sub_eq_zero] at hi
  exact hi

/-- Gauge invariance of F-term criticality `IsPotentialSolution ν`. -/
theorem isPotentialSolution_gauge_smul {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ} {ν : SimpleCycle V → ℂ}
    (g : TauCeti.GaugeGroup ℂ (fun i ↦ Fin (d i) → ℂ))
    {φ : TauCeti.dimensionRepSpace ℂ V d} (hsol : IsPotentialSolution ν φ) :
    IsPotentialSolution ν (g • φ) := by
  rw [isPotentialSolution_iff_forall_potentialDirectionalDeriv_eq_zero] at hsol ⊢
  intro δφ
  have hd1 := hasDerivAt_potentialTraceVal ν (g • φ) δφ
  have hd2 := hasDerivAt_potentialTraceVal ν φ (g⁻¹ • δφ)
  have hfun : (fun t : ℂ ↦ potentialTraceVal ν ((g • φ) + t • δφ)) =
      fun t : ℂ ↦ potentialTraceVal ν (φ + t • (g⁻¹ • δφ)) := funext fun t ↦ by
    have hsm : (g • φ) + t • δφ = g • (φ + t • (g⁻¹ • δφ)) := by
      rw [smul_add, smul_comm g t (g⁻¹ • δφ), smul_inv_smul]
    rw [hsm, potentialTraceVal_smul]
  rw [hfun] at hd1
  exact (hd1.unique hd2).trans (hsol (g⁻¹ • δφ))

end NonAbelianKempfNess

end Papers.arxiv_2110_06652
