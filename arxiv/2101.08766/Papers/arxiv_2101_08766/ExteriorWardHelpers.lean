module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Marguet, Elisabeth Agoritsas,
   Léonie Canet, Vivien Lecomte, "Supersymmetries in non-equilibrium Langevin dynamics",
   arXiv:2101.08766 (v4), https://arxiv.org/abs/2101.08766, DOI:
   https://doi.org/10.1103/PhysRevE.104.044120. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08766.DiscreteTimeReversal
public import Papers.arxiv_2101_08766.GaussianWitnessHelpers
public import Papers.arxiv_2101_08766.GrassmannActions
public import Papers.arxiv_2101_08766.WitnessEvaluators

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Witness Evaluators and Helpers for Exterior-Algebra and Stochastic Ward Witnesses

Reusable Berezin–Lebesgue Gaussian evaluation and integrability helpers supporting the
unconditional $K = 2$ and $K = 3$ witnesses in `WardIdentitiesTimeReversal` and `CorrelatedNoise`.
-/

public section

open scoped Matrix
open ProbabilityTheory MeasureTheory Superalgebra

namespace Papers.arxiv_2101_08766

section ExteriorWardHelpers

/-- Canonical `ℝ`-algebra embedding of the real `2 * K`-generator Grassmann algebra into
`ComplexGrassmannAlgebra K`. -/
noncomputable def realToComplexGrassmann (K : ℕ) :
    ExteriorAlgebra ℝ (Fin K ⊕ Fin K → ℝ) →ₐ[ℝ] ComplexGrassmannAlgebra K :=
  ExteriorAlgebra.lift ℝ
    ⟨{ toFun := fun v ↦ ExteriorAlgebra.ι ℂ (fun x ↦ (v x : ℂ))
       map_add' := fun u v ↦ by
         have hfun : (fun x ↦ ((u + v) x : ℂ)) = (fun x ↦ (u x : ℂ)) + fun x ↦ (v x : ℂ) := by
           ext x; simp
         rw [hfun]; exact (ExteriorAlgebra.ι ℂ).map_add _ _
       map_smul' := fun r v ↦ by
         have hfun : (fun x ↦ ((r • v) x : ℂ)) = (r : ℂ) • fun x ↦ (v x : ℂ) := by
           ext x; simp
         rw [hfun, RingHom.id_apply, (ExteriorAlgebra.ι ℂ).map_smul]
         rfl },
     fun v ↦ ExteriorAlgebra.ι_sq_zero _⟩

@[simp]
theorem realToComplexGrassmann_ι_inl (K : ℕ) (p : Fin K) :
    realToComplexGrassmann K (ExteriorAlgebra.ι ℝ (Pi.single (Sum.inl p) (1 : ℝ))) =
      grassmannGen K p := by
  dsimp only [realToComplexGrassmann]
  rw [ExteriorAlgebra.lift_ι_apply]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, grassmannGen_def]
  congr 1; ext x
  rcases x with q | q
  · by_cases h : p = q <;> simp [h]
  · simp

@[simp]
theorem realToComplexGrassmann_ι_inr (K : ℕ) (p : Fin K) :
    realToComplexGrassmann K (ExteriorAlgebra.ι ℝ (Pi.single (Sum.inr p) (1 : ℝ))) =
      grassmannConjGen K p := by
  dsimp only [realToComplexGrassmann]
  rw [ExteriorAlgebra.lift_ι_apply]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, grassmannConjGen_def]
  congr 1; ext x
  rcases x with q | q
  · simp
  · by_cases h : p = q <;> simp [h]

/-- Real-valued Berezin–Lebesgue Grassmann path-integral functional induced by
`pathExpectation K (corrSusyWeight K 1 T η)` via expansion in `grassmannBasis K`. -/
noncomputable def berezinPathFunctional (K : ℕ) (T : ℝ) (η : (Fin K → ℝ) → Fin K → ℝ) :
    ExteriorAlgebra ℝ (Fin K ⊕ Fin K → ℝ) →ₗ[ℝ] ℝ where
  toFun ω := (∑ S : Finset (Fin (2 * K)),
    (grassmannBasis K).ExteriorAlgebra.repr (realToComplexGrassmann K ω) S *
      pathExpectation K (corrSusyWeight K 1 T η)
        (fun _ _ ↦ (grassmannBasis K).ExteriorAlgebra S)).re
  map_add' ω₁ ω₂ := by
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib,
      Complex.add_re]
  map_smul' r ω := by
    have hsm : realToComplexGrassmann K (r • ω) =
        (r : ℂ) • realToComplexGrassmann K ω := map_smul (realToComplexGrassmann K) r ω
    simp only [hsm, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, Complex.re_ofReal_mul, RingHom.id_apply]

private lemma grassmannBasis_empty (K : ℕ) :
    (grassmannBasis K).ExteriorAlgebra ∅ = 1 := by
  rw [ExteriorAlgebra.basis_apply_ofCard (grassmannBasis K) (n := 0) Finset.card_empty]
  simp [ExteriorAlgebra.ιMulti_family]

private lemma grassmannBasis_singleton (K : ℕ) (i : Fin (2 * K)) :
    (grassmannBasis K).ExteriorAlgebra {i} = ExteriorAlgebra.ι ℂ (grassmannBasis K i) := by
  rw [ExteriorAlgebra.basis_apply_ofCard (grassmannBasis K) (n := 1) (Finset.card_singleton i)]
  simp only [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ,
    List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, Function.comp_apply]
  have hmem : Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofCard (Finset.card_singleton i)) 0 ∈
      Set.powersetCard.ofCard (Finset.card_singleton i) :=
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mp (Set.mem_range_self 0)
  rw [Finset.mem_singleton.mp (Set.powersetCard.mem_coe_iff.mpr hmem)]

@[simp]
theorem berezinPathFunctional_one (K : ℕ) (T : ℝ) (η : (Fin K → ℝ) → Fin K → ℝ) :
    berezinPathFunctional K T η 1 = (pathExpectation K (corrSusyWeight K 1 T η) 1).re := by
  dsimp only [berezinPathFunctional, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_one, ← grassmannBasis_empty K, Module.Basis.repr_self,
    Finset.sum_eq_single (∅ : Finset (Fin (2 * K)))]
  · simp only [Finsupp.single_eq_same, one_mul, grassmannBasis_empty]
    rfl
  · intro S _ hS; simp [hS.symm]
  · simp

theorem berezinPathFunctional_gen_mul_conjGen (K : ℕ) (T : ℝ) (η : (Fin K → ℝ) → Fin K → ℝ)
    (p₁ p₂ : Fin K) :
    berezinPathFunctional K T η
        (ExteriorAlgebra.ι ℝ (Pi.single (Sum.inl p₁) (1 : ℝ)) *
          ExteriorAlgebra.ι ℝ (Pi.single (Sum.inr p₂) (1 : ℝ))) =
      (pathExpectation K (corrSusyWeight K 1 T η)
        (fun _ _ ↦ grassmannGen K p₁ * grassmannConjGen K p₂)).re := by
  dsimp only [berezinPathFunctional, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_mul, realToComplexGrassmann_ι_inl, realToComplexGrassmann_ι_inr]
  let i₁ : Fin (2 * K) := ⟨2 * p₁.val + 1, by omega⟩
  let i₂ : Fin (2 * K) := ⟨2 * p₂.val, by omega⟩
  have hne : i₁ ≠ i₂ := by
    intro h
    have hv := congr_arg Fin.val h
    dsimp [i₁, i₂] at hv
    omega
  have hdisj : Disjoint ({i₁} : Finset (Fin (2 * K))) {i₂} := Finset.disjoint_singleton.mpr hne
  let s₁ : Set.powersetCard (Fin (2 * K)) 1 := ⟨{i₁}, Finset.card_singleton i₁⟩
  let s₂ : Set.powersetCard (Fin (2 * K)) 1 := ⟨{i₂}, Finset.card_singleton i₂⟩
  have hm := ExteriorAlgebra.basis_mul_of_disjoint (grassmannBasis K) s₁ s₂ hdisj
  have hmul : grassmannGen K p₁ * grassmannConjGen K p₂ =
      ((Set.powersetCard.permOfDisjoint (s := s₁) (t := s₂) hdisj).sign : ℂ) •
        (grassmannBasis K).ExteriorAlgebra ({i₁, i₂} : Finset (Fin (2 * K))) := by
    rw [← ι_grassmannBasis_odd K p₁, ← ι_grassmannBasis_even K p₂,
      ← grassmannBasis_singleton K i₁, ← grassmannBasis_singleton K i₂]
    simpa [s₁, s₂, Set.powersetCard.disjUnion, Finset.disjUnion_eq_union,
      Finset.singleton_union, Units.smul_def, Int.cast_smul_eq_zsmul] using hm
  simp only [hmul, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, pathExpectation_const_smul]

/-- Second moment `⟨h₀²⟩ = 8π² ≠ 0` and vanishing mean `⟨h₀⟩ = 0` for the $K = 2$ unit
Ornstein–Uhlenbeck noise `η = id`. -/
theorem fin2_id_h0_sq_eval :
    let W := corrSusyWeight 2 1 1 (id : (Fin 2 → ℝ) → Fin 2 → ℝ)
    pathExpectation 2 W (fun h k ↦ hAlg 2 0 h k * hAlg 2 0 h k) = (8 * Real.pi ^ 2 : ℂ) ∧
    pathExpectation 2 W (fun h k ↦ hAlg 2 0 h k) = 0 := by
  intro W
  have hd : ∀ p : Fin 2, (0 : ℝ) < (fun _ ↦ 1) p := fun _ ↦ one_pos
  let dI : Fin 2 → Fin 2 → ℝ := !![1, 0; 0, 1]
  have hlin := fin2_linear_diff_fd dI
  have hid_eq : (id : (Fin 2 → ℝ) → Fin 2 → ℝ) =
      fun h ↦ ![dI 0 0 * h 0 + dI 0 1 * h 1, dI 1 0 * h 0 + dI 1 1 * h 1] := by
    ext h i; fin_cases i <;> simp [dI]
  obtain ⟨_, hI_fd, _, _⟩ := hid_eq ▸ hlin
  have hM_eq (h : Fin 2 → ℝ) : corrSusyMat 2 id h = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext p q; rw [corrSusyMat_def, Matrix.of_apply, hI_fd h p q]
    fin_cases p <;> fin_cases q <;> simp [dI]
  have hη_sq (h : Fin 2 → ℝ) :
      (∑ p : Fin 2, ((id : (Fin 2 → ℝ) → Fin 2 → ℝ) h p : ℂ) ^ 2 /
        (4 * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ))) =
        ∑ p : Fin 2, (1 / 4 : ℂ) * (h p : ℂ) ^ 2 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [id]; ring
  have hgauss : (∫ h : Fin 2 → ℝ, Complex.exp (-∑ p : Fin 2, ((1 / 4 : ℝ) : ℂ) * (h p : ℂ) ^ 2)) =
      (4 * Real.pi : ℂ) := by
    rw [show (∫ h : Fin 2 → ℝ, Complex.exp (-∑ p : Fin 2, ((1 / 4 : ℝ) : ℂ) * (h p : ℂ) ^ 2)) =
        ∫ v : Fin 2 → ℝ, Complex.exp (-∑ i : Fin 2, (1 / 4 : ℂ) * (v i : ℂ) ^ 2 +
          ∑ i : Fin 2, (0 : Fin 2 → ℂ) i * (v i : ℂ)) by simp,
      GaussianFourier.integral_cexp_neg_sum_mul_add (b := fun _ : Fin 2 ↦ (1 / 4 : ℂ))
        (fun _ ↦ by norm_num) 0, Fin.prod_univ_two]
    simp only [Pi.zero_apply, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_div,
      Complex.exp_zero, mul_one]
    rw [← Complex.cpow_add _ _ (by norm_num [Real.pi_ne_zero])]; norm_num; ring
  have hsq : pathExpectation 2 W (fun h k ↦ hAlg 2 0 h k * hAlg 2 0 h k) =
      (8 * Real.pi ^ 2 : ℂ) := by
    rw [pathExpectation_def, pathIntegral_def]
    have hk (h : Fin 2 → ℝ) : ∫ k : Fin 2 → ℝ,
        berezinIntegral 2 ((hAlg 2 0 h k * hAlg 2 0 h k) * W h k) =
        (Real.pi : ℂ) * ((h 0 : ℂ) ^ 2 *
          Complex.exp (-∑ p : Fin 2, ((1 / 4 : ℝ) : ℂ) * (h p : ℂ) ^ 2)) := by
      have hB (k : Fin 2 → ℝ) : berezinIntegral 2 ((hAlg 2 0 h k * hAlg 2 0 h k) * W h k) =
          (h 0 : ℂ) ^ 2 * Complex.exp (-corrSusyBos 2 (Matrix.diagonal (fun _ ↦ 1)) 1 id h k) := by
        dsimp only [W]
        rw [hAlg_def, ← map_mul, ← Algebra.smul_def, corrSusyWeight_eq_smul_exp, map_smul,
          map_smul, berezinIntegral_exp_quadratic, hM_eq, Matrix.det_one, smul_eq_mul, smul_eq_mul,
          mul_one, ← Matrix.diagonal_one, ← sq]
      simp_rw [hB, MeasureTheory.integral_const_mul, diag_cexp_k_int hd one_pos id h, hη_sq]
      rw [show (∏ _p : Fin 2, (Real.pi / (((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ))) ^ (1 / 2 : ℂ)) =
        (Real.pi : ℂ) by simp]
      push_cast; ring
    simp_rw [hk, MeasureTheory.integral_const_mul,
      integral_sq_mul_cexp_diag (b := fun _ : Fin 2 ↦ (1 / 4 : ℝ)) (fun _ ↦ by norm_num) 0,
      hgauss]
    norm_num; ring
  have hmean : pathExpectation 2 W (fun h k ↦ hAlg 2 0 h k) = 0 := by
    rw [pathExpectation_def, pathIntegral_def]
    have hbos (h k : Fin 2 → ℝ) : corrSusyBos 2 1 1 id (-h) (-k) = corrSusyBos 2 1 1 id h k := by
      simp [corrSusyBos_def]
    have hwt (h k : Fin 2 → ℝ) :
        corrSusyWeight 2 1 1 id (-h) (-k) = corrSusyWeight 2 1 1 id h k := by
      simp only [corrSusyWeight_eq_smul_exp, hbos, hM_eq]
    have hf (h k : Fin 2 → ℝ) :
        berezinIntegral 2 (hAlg 2 0 (-h) (-k) * corrSusyWeight 2 1 1 id (-h) (-k)) =
          -berezinIntegral 2 (hAlg 2 0 h k * corrSusyWeight 2 1 1 id h k) := by
      rw [hAlg_def, Pi.neg_apply, Complex.ofReal_neg, map_neg, neg_mul, hwt, map_neg, hAlg_def]
    have hflip :
        (∫ h : Fin 2 → ℝ, ∫ k : Fin 2 → ℝ,
          berezinIntegral 2 (hAlg 2 0 h k * corrSusyWeight 2 1 1 id h k)) =
        -(∫ h : Fin 2 → ℝ, ∫ k : Fin 2 → ℝ,
          berezinIntegral 2 (hAlg 2 0 h k * corrSusyWeight 2 1 1 id h k)) := by
      calc
        (∫ h : Fin 2 → ℝ, ∫ k : Fin 2 → ℝ,
            berezinIntegral 2 (hAlg 2 0 h k * corrSusyWeight 2 1 1 id h k))
            = ∫ h : Fin 2 → ℝ, ∫ k : Fin 2 → ℝ,
                berezinIntegral 2 (hAlg 2 0 (-h) k * corrSusyWeight 2 1 1 id (-h) k) := by
              rw [← integral_neg_eq_self]
        _ = ∫ h : Fin 2 → ℝ, ∫ k : Fin 2 → ℝ,
              berezinIntegral 2 (hAlg 2 0 (-h) (-k) * corrSusyWeight 2 1 1 id (-h) (-k)) := by
            refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
            exact (integral_neg_eq_self (μ := volume)
              (fun k ↦ berezinIntegral 2 (hAlg 2 0 (-h) k * corrSusyWeight 2 1 1 id (-h) k))).symm
        _ = ∫ h : Fin 2 → ℝ,
              -(∫ k : Fin 2 → ℝ,
                berezinIntegral 2 (hAlg 2 0 h k * corrSusyWeight 2 1 1 id h k)) := by
            refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
            simp_rw [hf, integral_neg]
        _ = -(∫ h : Fin 2 → ℝ, ∫ k : Fin 2 → ℝ,
              berezinIntegral 2 (hAlg 2 0 h k * corrSusyWeight 2 1 1 id h k)) := integral_neg _
    exact CharZero.eq_neg_self_iff.mp hflip
  exact ⟨hsq, hmean⟩

/-- Parity-cancellation of the single-point field expectation `⟨h_p⟩ = 0` for any odd-symmetric
noise `η (-h) = -η h` with even Grassmann matrix `corrSusyMat K η (-h) = corrSusyMat K η h`. -/
theorem odd_h_pathExpectation_eq_zero {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (T : ℝ)
    (η : (Fin K → ℝ) → Fin K → ℝ) (hη_odd : ∀ h, η (-h) = -η h)
    (hMat_even : ∀ h, corrSusyMat K η (-h) = corrSusyMat K η h) (p : Fin K) :
    pathExpectation K (corrSusyWeight K D T η) (fun h k ↦ hAlg K p h k) = 0 := by
  rw [pathExpectation_def, pathIntegral_def]
  have hbos (h k : Fin K → ℝ) : corrSusyBos K D T η (-h) (-k) = corrSusyBos K D T η h k := by
    simp only [corrSusyBos_def, hη_odd, Pi.neg_apply, Complex.ofReal_neg, neg_mul, mul_neg,
      neg_neg]
  have hwt (h k : Fin K → ℝ) : corrSusyWeight K D T η (-h) (-k) = corrSusyWeight K D T η h k := by
    simp only [corrSusyWeight_eq_smul_exp, hbos, hMat_even]
  have hf (h k : Fin K → ℝ) :
      berezinIntegral K (hAlg K p (-h) (-k) * corrSusyWeight K D T η (-h) (-k)) =
        -berezinIntegral K (hAlg K p h k * corrSusyWeight K D T η h k) := by
    rw [hAlg_def, Pi.neg_apply, Complex.ofReal_neg, map_neg, neg_mul, hwt, map_neg, hAlg_def]
  have hflip :
      (∫ h : Fin K → ℝ, ∫ k : Fin K → ℝ,
        berezinIntegral K (hAlg K p h k * corrSusyWeight K D T η h k)) =
      -(∫ h : Fin K → ℝ, ∫ k : Fin K → ℝ,
        berezinIntegral K (hAlg K p h k * corrSusyWeight K D T η h k)) := by
    calc
      (∫ h : Fin K → ℝ, ∫ k : Fin K → ℝ,
          berezinIntegral K (hAlg K p h k * corrSusyWeight K D T η h k))
          = ∫ h : Fin K → ℝ, ∫ k : Fin K → ℝ,
              berezinIntegral K (hAlg K p (-h) k * corrSusyWeight K D T η (-h) k) := by
            rw [← integral_neg_eq_self]
      _ = ∫ h : Fin K → ℝ, ∫ k : Fin K → ℝ,
            berezinIntegral K (hAlg K p (-h) (-k) * corrSusyWeight K D T η (-h) (-k)) := by
          refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
          exact (integral_neg_eq_self (μ := volume)
            (fun k ↦ berezinIntegral K (hAlg K p (-h) k * corrSusyWeight K D T η (-h) k))).symm
      _ = ∫ h : Fin K → ℝ,
            -(∫ k : Fin K → ℝ,
              berezinIntegral K (hAlg K p h k * corrSusyWeight K D T η h k)) := by
          refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
          simp_rw [hf, integral_neg]
      _ = -(∫ h : Fin K → ℝ, ∫ k : Fin K → ℝ,
            berezinIntegral K (hAlg K p h k * corrSusyWeight K D T η h k)) := integral_neg _
  exact CharZero.eq_neg_self_iff.mp hflip

theorem fin2_diag_one_eq : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ ↦ 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma fin2_pi_sqrt_prod :
    (∏ _p : Fin 2, (Real.pi / (((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ))) ^ (1 / 2 : ℂ)) =
      (Real.pi : ℂ) := by
  simp

private lemma fin2_one_pos_quad (v : Fin 2 → ℝ) :
    (1 : ℝ) * ∑ p : Fin 2, (v p) ^ 2 ≤
      ∑ p : Fin 2, ∑ q : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) p q * v p * v q := by
  rw [fin2_diag_one_eq]; exact diag_pos_quad (K := 2) (d := fun _ ↦ 1) (fun _ ↦ le_rfl) v

/-- Joint $C^2$ differentiability and Schwarz symmetry for a `(u, gradH)` drift/potential pair. -/
abbrev SmoothDriftPair {K : ℕ} (u gradH : (Fin K → ℝ) → Fin K → ℝ) : Prop :=
  (∀ h p, DifferentiableAt ℝ (fun v ↦ u v p) h) ∧
  (∀ h p, DifferentiableAt ℝ (fun v ↦ gradH v p) h) ∧
  (∀ h a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h) ∧
  (∀ h a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h) ∧
  (∀ h a b c, fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single b 1)) h (Pi.single c 1) =
    fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ u y a) v (Pi.single c 1)) h (Pi.single b 1)) ∧
  (∀ h a b c,
    fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single b 1)) h (Pi.single c 1) =
    fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ gradH y a) v (Pi.single c 1)) h (Pi.single b 1))

theorem fin2_kibp_h (η : (Fin 2 → ℝ) → Fin 2 → ℝ) (p₁ : Fin 2) :
    IsKIBPAdmissible 2 (fun h k ↦ hAlg 2 p₁ h k * corrSusyWeight 2 1 1 η h k) := by
  simpa only [hAlg_def] using kibp_const_susy (K := 2) (D := 1) (T := 1)
    Matrix.isSymm_one one_pos one_pos fin2_one_pos_quad η
    (fun h ↦ algebraMap ℂ (ComplexGrassmannAlgebra 2) (h p₁ : ℂ))

theorem fin2_lin_diff (A : Fin 2 → Fin 2 → ℝ) (f : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (hf : f = fun h ↦ ![A 0 0 * h 0 + A 0 1 * h 1, A 1 0 * h 0 + A 1 1 * h 1]) :
    (∀ h p, DifferentiableAt ℝ (fun v ↦ f v p) h) ∧
    (∀ h a b, fderiv ℝ (fun v ↦ f v a) h (Pi.single b 1) = A a b) ∧
    (∀ h a b, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ f y a) v (Pi.single b 1)) h) ∧
    (∀ h a b c, fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ f y a) v (Pi.single b 1)) h (Pi.single c 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ f y a) v (Pi.single c 1)) h (Pi.single b 1)) := by
  subst hf; exact fin2_linear_diff_fd A

/-- Closed-form $K = 2$ evaluation and BRST admissibility for the unit Ornstein–Uhlenbeck noise
`η = id`: `Z = 4π²`, `⟨Ψ₀ \bar{Ψ}₀⟩ = -4π²`. -/
theorem fin2_id_brst_eval :
    let W := corrSusyWeight 2 1 1 (id : (Fin 2 → ℝ) → Fin 2 → ℝ)
    pathExpectation 2 W 1 = (4 * Real.pi ^ 2 : ℂ) ∧
    pathExpectation 2 W (fun _ _ ↦ grassmannGen 2 0 * grassmannConjGen 2 0) =
      -(4 * Real.pi ^ 2 : ℂ) ∧
    (∀ h p, DifferentiableAt ℝ (fun v ↦ (id : (Fin 2 → ℝ) → Fin 2 → ℝ) v p) h) ∧
    (∀ h p q, DifferentiableAt ℝ
      (fun v ↦ fderiv ℝ (fun y ↦ (id : (Fin 2 → ℝ) → Fin 2 → ℝ) y p) v (Pi.single q 1)) h) ∧
    (∀ h p q r,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ (id : (Fin 2 → ℝ) → Fin 2 → ℝ) y p) v (Pi.single q 1))
        h (Pi.single r 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ (id : (Fin 2 → ℝ) → Fin 2 → ℝ) y p) v (Pi.single r 1))
        h (Pi.single q 1)) ∧
    (∀ h, Integrable (fun k ↦ berezinIntegral 2
      ((hAlg 2 0 h k * hHatAlg 2 0 h k) * W h k))) ∧
    (∀ h, Integrable (fun k ↦ berezinIntegral 2
      ((grassmannGen 2 0 * grassmannConjGen 2 0) * W h k))) ∧
    Integrable (fun h ↦ ∫ k, berezinIntegral 2
      ((hAlg 2 0 h k * hHatAlg 2 0 h k) * W h k)) ∧
    Integrable (fun h ↦ ∫ k, berezinIntegral 2
      ((grassmannGen 2 0 * grassmannConjGen 2 0) * W h k)) ∧
    ∀ r, IsHIBPAdmissible 2 (fun h k ↦ grassmannGen 2 r *
      ((hAlg 2 0 h k * grassmannConjGen 2 0) * W h k)) := by
  intro W
  have hd : ∀ p : Fin 2, (0 : ℝ) < (fun _ ↦ 1) p := fun _ ↦ one_pos
  let dI : Fin 2 → Fin 2 → ℝ := !![1, 0; 0, 1]
  obtain ⟨hI_diff, hI_fd, hI_diff2, hSchwarz_I⟩ := fin2_lin_diff dI id
    (funext fun h ↦ by ext i; fin_cases i <;> simp [dI])
  have hM_eq (h : Fin 2 → ℝ) : corrSusyMat 2 id h = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext p q
    rw [corrSusyMat_def, Matrix.of_apply, hI_fd h p q]
    fin_cases p <;> fin_cases q <;> simp [dI]
  have h_bd (h : Fin 2 → ℝ) (p : Fin 2) : |(id : (Fin 2 → ℝ) → Fin 2 → ℝ) h p| ≤
      1 * ∑ q : Fin 2, |h q| := by
    rw [one_mul, Fin.sum_univ_two]; fin_cases p <;> dsimp [id] <;> rw [abs_le] <;> constructor <;>
      linarith [neg_abs_le (h 0), neg_abs_le (h 1), le_abs_self (h 0), le_abs_self (h 1)]
  have h_lb (h : Fin 2 → ℝ) : (1 / 4 : ℝ) * ∑ p : Fin 2, (h p) ^ 2 ≤
      ∑ p : Fin 2, ((id : (Fin 2 → ℝ) → Fin 2 → ℝ) h p) ^ 2 / (4 * 1 * 1) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [id]; linarith
  have hgauss : (∫ h : Fin 2 → ℝ, Complex.exp (-∑ p : Fin 2, (1 / 4 : ℂ) * (h p : ℂ) ^ 2)) =
      (4 * Real.pi : ℂ) := by
    rw [show (∫ h : Fin 2 → ℝ, Complex.exp (-∑ p : Fin 2, (1 / 4 : ℂ) * (h p : ℂ) ^ 2)) =
        ∫ v : Fin 2 → ℝ, Complex.exp (-∑ i : Fin 2, (1 / 4 : ℂ) * (v i : ℂ) ^ 2 +
          ∑ i : Fin 2, (0 : Fin 2 → ℂ) i * (v i : ℂ)) by simp,
      GaussianFourier.integral_cexp_neg_sum_mul_add (b := fun _ : Fin 2 ↦ (1 / 4 : ℂ))
        (fun _ ↦ by norm_num) 0, Fin.prod_univ_two]
    simp only [Pi.zero_apply, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_div,
      Complex.exp_zero, mul_one]
    rw [← Complex.cpow_add _ _ (by norm_num [Real.pi_ne_zero])]; norm_num; ring
  have hη_sq (h : Fin 2 → ℝ) :
      (∑ p : Fin 2, ((id : (Fin 2 → ℝ) → Fin 2 → ℝ) h p : ℂ) ^ 2 /
        (4 * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ))) =
        ∑ p : Fin 2, (1 / 4 : ℂ) * (h p : ℂ) ^ 2 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [id]; ring
  have hZ : pathExpectation 2 W 1 = (4 * Real.pi ^ 2 : ℂ) := by
    rw [pathExpectation_def, pathIntegral_def]
    have hk (h : Fin 2 → ℝ) : ∫ k : Fin 2 → ℝ, berezinIntegral 2 (W h k) =
        (Real.pi : ℂ) * Complex.exp (-∑ p : Fin 2, (1 / 4 : ℂ) * (h p : ℂ) ^ 2) := by
      have hB (k : Fin 2 → ℝ) : berezinIntegral 2 (W h k) =
          Complex.exp (-corrSusyBos 2 (Matrix.diagonal (fun _ ↦ 1)) 1 id h k) := by
        dsimp only [W]
        rw [corrSusyWeight_eq_smul_exp, map_smul, berezinIntegral_exp_quadratic, hM_eq,
          Matrix.det_one, smul_eq_mul, mul_one, fin2_diag_one_eq]
      simp_rw [hB, diag_cexp_k_int hd one_pos id h, fin2_pi_sqrt_prod, hη_sq]
    simp_rw [Pi.one_apply, one_mul, hk, MeasureTheory.integral_const_mul, hgauss]; ring
  have hG : pathExpectation 2 W (fun _ _ ↦ grassmannGen 2 0 * grassmannConjGen 2 0) =
      -(4 * Real.pi ^ 2 : ℂ) := by
    rw [pathExpectation_def, pathIntegral_def]
    have hswap : grassmannGen 2 0 * grassmannConjGen 2 0 =
        -(grassmannConjGen 2 0 * grassmannGen 2 0) := grassmannGen_mul_grassmannConjGen 2 0 0
    have hk (h : Fin 2 → ℝ) : ∫ k : Fin 2 → ℝ, berezinIntegral 2
        ((grassmannGen 2 0 * grassmannConjGen 2 0) * W h k) =
        -(Real.pi : ℂ) * Complex.exp (-∑ p : Fin 2, (1 / 4 : ℂ) * (h p : ℂ) ^ 2) := by
      have hB (k : Fin 2 → ℝ) : berezinIntegral 2
          ((grassmannGen 2 0 * grassmannConjGen 2 0) * W h k) =
          -Complex.exp (-corrSusyBos 2 (Matrix.diagonal (fun _ ↦ 1)) 1 id h k) := by
        dsimp only [W]
        rw [corrSusyWeight_eq_smul_exp, hswap, neg_mul, mul_smul_comm, map_neg, map_smul,
          berezinIntegral_conjGen_mul_gen_exp_quadratic, hM_eq, Matrix.adjugate_one,
          Matrix.one_apply_eq, smul_eq_mul, mul_one, fin2_diag_one_eq]
      simp_rw [hB, MeasureTheory.integral_neg, diag_cexp_k_int hd one_pos id h,
        fin2_pi_sqrt_prod, hη_sq]
      ring
    simp_rw [hk, MeasureTheory.integral_const_mul, hgauss]; ring
  have hadm := susy_brst_admissible_one id 1 hM_eq hI_diff dI hI_fd
    (by norm_num : (0 : ℝ) < 1 / 4) zero_le_one h_bd h_lb 0 0
  exact ⟨hZ, hG, hI_diff, hI_diff2, hSchwarz_I, hadm.1, hadm.2.1, hadm.2.2.1, hadm.2.2.2.1,
    hadm.2.2.2.2⟩

/-- Closed-form $K = 2$ Gaussian integrals for the rotational Ornstein–Uhlenbeck noise
`η h = ![-h 1 + h 0, h 0 + h 1]`: partition function `Z = 4π²` and quadratic expectations
`⟨h_s f⟩`. -/
theorem fin2_ou_eval_helpers :
    let u : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h ↦ ![-h 1, h 0]
    let gradH : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h ↦ h
    let η : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h p ↦ u h p + gradH h p
    let W := corrSusyWeight 2 1 1 η
    pathExpectation 2 W 1 = (4 * Real.pi ^ 2 : ℂ) ∧
    (∀ (r s : Fin 2) (c : ℂ) (f : (Fin 2 → ℝ) → ℝ),
      (∀ h : Fin 2 → ℝ, (h s : ℂ) * (f h : ℂ) = (c / 2) * (h r : ℂ) ^ 2) →
      pathExpectation 2 W (fun h k ↦ hAlg 2 s h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 2) (f h : ℂ)) = c * (2 * Real.pi ^ 2 : ℂ)) ∧
    pathExpectation 2 W (fun h k ↦ hAlg 2 0 h k) = 0 := by
  intro u gradH η W
  have hd : ∀ p : Fin 2, (0 : ℝ) < (fun _ ↦ 1) p := fun _ ↦ one_pos
  let dη : Fin 2 → Fin 2 → ℝ := !![1, -1; 1, 1]
  obtain ⟨_, hη_fd, _, _⟩ := fin2_lin_diff dη η
    (funext fun h ↦ by ext i; fin_cases i <;> simp [η, u, gradH, dη]; ring)
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), -1; 1, 1]
  have hM_det : M.det = 2 := by rw [Matrix.det_fin_two]; norm_num [M]
  have hM_eq (h : Fin 2 → ℝ) : corrSusyMat 2 η h = M := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [corrSusyMat_def, hη_fd, dη, M]
  have hη_sq (h : Fin 2 → ℝ) :
      (∑ p : Fin 2, (η h p : ℂ) ^ 2 / (4 * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ))) =
        ∑ p : Fin 2, (1 / 2 : ℂ) * (h p : ℂ) ^ 2 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [η, u, gradH]; ring
  have hgauss_base : (∫ h : Fin 2 → ℝ, Complex.exp (-∑ p : Fin 2, (1 / 2 : ℂ) * (h p : ℂ) ^ 2)) =
      (2 * Real.pi : ℂ) := by
    rw [show (∫ h : Fin 2 → ℝ, Complex.exp (-∑ p : Fin 2, (1 / 2 : ℂ) * (h p : ℂ) ^ 2)) =
        ∫ v : Fin 2 → ℝ, Complex.exp (-∑ i : Fin 2, (1 / 2 : ℂ) * (v i : ℂ) ^ 2 +
          ∑ i : Fin 2, (0 : Fin 2 → ℂ) i * (v i : ℂ)) by simp,
      GaussianFourier.integral_cexp_neg_sum_mul_add (b := fun _ : Fin 2 ↦ (1 / 2 : ℂ))
        (fun _ ↦ by norm_num) 0, Fin.prod_univ_two]
    simp only [Pi.zero_apply, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_div,
      Complex.exp_zero, mul_one]
    rw [← Complex.cpow_add _ _ (by norm_num [Real.pi_ne_zero])]; norm_num; ring
  have hZ_val : pathExpectation 2 W 1 = (4 * Real.pi ^ 2 : ℂ) := by
    rw [pathExpectation_def, pathIntegral_def]
    have hk (h : Fin 2 → ℝ) : ∫ k : Fin 2 → ℝ, berezinIntegral 2 (W h k) =
        (2 * Real.pi : ℂ) * Complex.exp (-∑ p : Fin 2, (1 / 2 : ℂ) * (h p : ℂ) ^ 2) := by
      simp_rw [show W h = corrSusyWeight 2 1 1 η h from rfl, corrSusyWeight_eq_smul_exp,
        map_smul, berezinIntegral_exp_quadratic, smul_eq_mul, hM_eq, hM_det,
        MeasureTheory.integral_mul_const, fin2_diag_one_eq, diag_cexp_k_int hd one_pos η h,
        fin2_pi_sqrt_prod, hη_sq]; ring
    simp_rw [Pi.one_apply, one_mul, hk, MeasureTheory.integral_const_mul, hgauss_base]; ring
  have h_eval_sq (r s : Fin 2) (c : ℂ) (f : (Fin 2 → ℝ) → ℝ)
      (hf : ∀ h : Fin 2 → ℝ, (h s : ℂ) * (f h : ℂ) = (c / 2) * (h r : ℂ) ^ 2) :
      pathExpectation 2 W (fun h k ↦ hAlg 2 s h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 2) (f h : ℂ)) = c * (2 * Real.pi ^ 2 : ℂ) := by
    rw [pathExpectation_def, pathIntegral_def]
    have hk (h : Fin 2 → ℝ) : ∫ k : Fin 2 → ℝ, berezinIntegral 2 ((hAlg 2 s h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 2) (f h : ℂ)) * W h k) =
        ((Real.pi : ℂ) * c) * ((h r : ℂ) ^ 2 *
          Complex.exp (-∑ p : Fin 2, ((1 / 2 : ℝ) : ℂ) * (h p : ℂ) ^ 2)) := by
      have hB (k : Fin 2 → ℝ) : berezinIntegral 2 ((hAlg 2 s h k *
          algebraMap ℂ (ComplexGrassmannAlgebra 2) (f h : ℂ)) * W h k) = (c * (h r : ℂ) ^ 2) *
          Complex.exp (-corrSusyBos 2 (Matrix.diagonal (fun _ ↦ 1)) 1 η h k) := by
        dsimp only [W]; rw [hAlg_def, ← map_mul, ← Algebra.smul_def, corrSusyWeight_eq_smul_exp,
          map_smul, map_smul, berezinIntegral_exp_quadratic, smul_eq_mul, smul_eq_mul, hM_eq,
          hM_det, fin2_diag_one_eq, hf h]; ring
      simp_rw [hB]; have hk2 := (diag_k_affine_int hd one_pos η h (c * (h r : ℂ) ^ 2) 0).2
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_div,
        mul_zero, sub_zero] at hk2
      rw [fin2_pi_sqrt_prod, hη_sq] at hk2; rw [hk2]; push_cast; ring
    simp_rw [hk, MeasureTheory.integral_const_mul,
      integral_sq_mul_cexp_diag (b := fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) r,
      show (∫ h : Fin 2 → ℝ, Complex.exp (-∑ p : Fin 2, ((1 / 2 : ℝ) : ℂ) * (h p : ℂ) ^ 2)) =
        (2 * Real.pi : ℂ) by push_cast; exact hgauss_base]
    norm_num; ring
  have hmean : pathExpectation 2 W (fun h k ↦ hAlg 2 0 h k) = 0 :=
    odd_h_pathExpectation_eq_zero 1 1 η
      (fun h ↦ by ext i; fin_cases i <;> simp [η, u, gradH] <;> ring)
      (fun h ↦ by rw [hM_eq (-h), hM_eq h]) 0
  exact ⟨hZ_val, h_eval_sq, hmean⟩

/-- Partition-function nonvanishing and non-zero correlation evaluation for the $K = 2$ causal
witness `η h = ![3 * h 0 + h 1, 4 * h 0 + 3 * h 1]`. -/
theorem fin2_causal_eval_helpers :
    let u : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h ↦ ![-h 0 - h 1, 2 * h 0 + h 1]
    let gradH : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h ↦ ![4 * h 0 + 2 * h 1, 2 * h 0 + 2 * h 1]
    let η : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h p ↦ u h p + gradH h p
    let W := corrSusyWeight 2 1 1 η
    pathExpectation 2 W 1 ≠ 0 ∧
    pathExpectation 2 W (fun h k ↦ hAlg 2 1 h k *
      algebraMap ℂ (ComplexGrassmannAlgebra 2) (u h 0 : ℂ)) ≠ 0 ∧
    pathExpectation 2 W (fun h k ↦ hAlg 2 1 h k *
      algebraMap ℂ (ComplexGrassmannAlgebra 2) (gradH h 0 : ℂ)) ≠ 0 := by
  intro u gradH η W
  have hd : ∀ p : Fin 2, (0 : ℝ) < (fun _ ↦ 1) p := fun _ ↦ one_pos
  let dη : Fin 2 → Fin 2 → ℝ := !![3, 1; 4, 3]
  obtain ⟨hu_diff, _, _, _⟩ := fin2_lin_diff !![-1, -1; 2, 1] u
    (funext fun h ↦ by ext i; fin_cases i <;> simp [u]; ring)
  obtain ⟨hg_diff, _, _, _⟩ := fin2_lin_diff !![4, 2; 2, 2] gradH
    (funext fun h ↦ by ext i; fin_cases i <;> simp [gradH])
  obtain ⟨hη_diff, hη_fd, _, _⟩ := fin2_lin_diff dη η
    (funext fun h ↦ by ext i; fin_cases i <;> · simp [η, u, gradH, dη]; ring)
  have hη_c : Continuous η := continuous_pi fun p ↦
    continuous_iff_continuousAt.mpr fun h ↦ (hη_diff h p).continuousAt
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![(3 : ℂ), 1; 4, 3]
  have hM_eq (h : Fin 2 → ℝ) : corrSusyMat 2 η h = M := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [corrSusyMat_def, hη_fd, dη, M]
  have hM_det : M.det ≠ 0 := by rw [Matrix.det_fin_two]; norm_num [M]
  have hη_lb (h : Fin 2 → ℝ) :
      (1 / 8 : ℝ) * ∑ p : Fin 2, (h p) ^ 2 ≤ ∑ p : Fin 2, (η h p) ^ 2 / (4 * 1 * 1) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [η, u, gradH]
    nlinarith [sq_nonneg (49 * h 0 + 30 * h 1), sq_nonneg (h 1)]
  have hη_ub (h : Fin 2 → ℝ) : ∑ p : Fin 2, (η h p) ^ 2 / 4 ≤ 10 * ∑ p : Fin 2, (h p) ^ 2 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [η, u, gradH]
    nlinarith [sq_nonneg (h 0 - h 1), sq_nonneg (h 1)]
  have hη_bd (h : Fin 2 → ℝ) (p : Fin 2) : |η h p| ≤ 7 * ∑ q : Fin 2, |h q| := by
    rw [Fin.sum_univ_two]; fin_cases p <;> dsimp [η, u, gradH] <;> rw [abs_le] <;> constructor <;>
      linarith [neg_abs_le (h 0), neg_abs_le (h 1), le_abs_self (h 0), le_abs_self (h 1)]
  have hZ0_ne := fin2_integral_cexp_quad_ne_zero η hη_c (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (0 : ℝ) < 10) (by simpa using hη_lb) hη_ub
  have hZ_ne : pathExpectation 2 W 1 ≠ 0 := by
    rw [pathExpectation_def, pathIntegral_def]
    have hk (h : Fin 2 → ℝ) : ∫ k : Fin 2 → ℝ, berezinIntegral 2 (W h k) =
        (5 * Real.pi : ℂ) * Complex.exp (-∑ p : Fin 2, (η h p : ℂ) ^ 2 / 4) := by
      simp_rw [show W h = corrSusyWeight 2 1 1 η h from rfl, corrSusyWeight_eq_smul_exp,
        map_smul, berezinIntegral_exp_quadratic, smul_eq_mul, hM_eq,
        show M.det = 5 by rw [Matrix.det_fin_two]; norm_num [M],
        MeasureTheory.integral_mul_const, fin2_diag_one_eq, diag_cexp_k_int hd one_pos η h,
        fin2_pi_sqrt_prod]; simp only [Complex.ofReal_one, mul_one]; ring
    simp_rw [Pi.one_apply, one_mul, hk, MeasureTheory.integral_const_mul]
    exact mul_ne_zero (by simp [Real.pi_ne_zero]) hZ0_ne
  have hbd_u0 (h : Fin 2 → ℝ) : |h 1 * u h 0| ≤ 2 * (1 + ∑ p : Fin 2, (h p) ^ 2) := by
    rw [abs_le]; constructor <;> simp [u, Fin.sum_univ_two] <;>
      nlinarith [sq_nonneg (h 0 + h 1), sq_nonneg (h 0 - h 1), sq_nonneg (h 0), sq_nonneg (h 1)]
  have hbd_g0 (h : Fin 2 → ℝ) : |h 1 * gradH h 0| ≤ 4 * (1 + ∑ p : Fin 2, (h p) ^ 2) := by
    rw [abs_le]; constructor <;> simp [gradH, Fin.sum_univ_two] <;>
      nlinarith [sq_nonneg (h 0 + h 1), sq_nonneg (h 0 - h 1), sq_nonneg (h 0), sq_nonneg (h 1)]
  obtain ⟨h01, h10, h7⟩ : (0 : ℝ) < 1 / 8 ∧ (0 : ℝ) < 10 ∧ (0 : ℝ) ≤ 7 := by norm_num
  have hu0_ne := fin2_pathExpectation_h1_lin_ne_zero η M hM_eq hM_det hη_diff dη hη_fd h01 h10 h7
    hη_bd (by simpa using hη_lb) hη_ub (fun h ↦ u h 0)
    (continuous_iff_continuousAt.mpr fun h ↦ (hu_diff h 0).continuousAt) hbd_u0 (4 / 5) (-2 / 5)
    (4 / 5) (by norm_num) fun h ↦
      by rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [η, u, gradH, dη]; ring
  have hg0_ne := fin2_pathExpectation_h1_lin_ne_zero η M hM_eq hM_det hη_diff dη hη_fd h01 h10 h7
    hη_bd (by simpa using hη_lb) hη_ub (fun h ↦ gradH h 0)
    (continuous_iff_continuousAt.mpr fun h ↦ (hg_diff h 0).continuousAt) hbd_g0 (4 / 5) (-4 / 5)
    (4 / 5) (by norm_num) fun h ↦
      by rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [η, u, gradH, dη]; ring
  exact ⟨hZ_ne, hu0_ne, hg0_ne⟩

/-- Integrability and non-degenerate second-moment / vanishing-mean bounds for the $K = 3$
correlated-noise witness in `CorrelatedNoise`. -/
theorem fin3_corr_witness_extra :
    let D : Matrix (Fin 3) (Fin 3) ℝ := !![(2 : ℝ), 1, 0; 1, 2, 0; 0, 0, 1]
    let u : (Fin 3 → ℝ) → Fin 3 → ℝ := fun h ↦ ![-h 0 - 2 * h 2, 0, h 0 + h 2]
    let gradH : (Fin 3 → ℝ) → Fin 3 → ℝ := fun h ↦ ![h 0 + h 2, h 1, h 0 + 2 * h 2]
    let η : (Fin 3 → ℝ) → Fin 3 → ℝ := fun v p ↦ u v p + ∑ j, D p j * gradH v j
    let W := corrSusyWeight 3 D 1 η
    pathExpectation 3 W (fun h k ↦ hAlg 3 2 h k * hAlg 3 2 h k) ≠ 0 ∧
    pathExpectation 3 W (fun h k ↦ hAlg 3 2 h k) = 0 ∧
    (∀ p₂ : Fin 3, (∀ h, Integrable (fun k ↦ berezinIntegral 3 ((hAlg 3 2 h k *
      algebraMap ℂ (ComplexGrassmannAlgebra 3) (∑ l : Fin 3, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ))) *
        corrAdjSusyWeight 3 D 1 u gradH h k))) ∧
      Integrable (fun h ↦ ∫ k, berezinIntegral 3 ((hAlg 3 2 h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 3) (∑ l : Fin 3, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ))) *
          corrAdjSusyWeight 3 D 1 u gradH h k))) ∧
    ((∀ h, Integrable (fun k ↦ berezinIntegral 3 ((hAlg 3 2 h k *
      algebraMap ℂ (ComplexGrassmannAlgebra 3) (gradH h 0 : ℂ)) *
        corrAdjSusyWeight 3 D 1 u gradH h k))) ∧
      Integrable (fun h ↦ ∫ k, berezinIntegral 3 ((hAlg 3 2 h k *
        algebraMap ℂ (ComplexGrassmannAlgebra 3) (gradH h 0 : ℂ)) *
          corrAdjSusyWeight 3 D 1 u gradH h k))) := by
  intro D u gradH η W
  have hDeq : D = fin3CorrD := fin3CorrD_eq.symm
  let du : Fin 3 → Fin 3 → ℝ := !![-1, 0, -2; 0, 0, 0; 1, 0, 1]
  let dg : Fin 3 → Fin 3 → ℝ := !![1, 0, 1; 0, 1, 0; 1, 0, 2]
  let dη : Fin 3 → Fin 3 → ℝ := !![1, 1, 0; 1, 2, 1; 2, 0, 3]
  obtain ⟨_, hu_fd, _, _⟩ := fin3_lin_diff du u
    (funext fun h ↦ by ext i; fin_cases i <;> simp [u, du]; ring)
  obtain ⟨_, hg_fd, _, _⟩ := fin3_lin_diff dg gradH
    (funext fun h ↦ by ext i; fin_cases i <;> simp [gradH, dg])
  let η₀ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun h ↦ ![h 0 + h 1, h 0 + 2 * h 1 + h 2, 2 * h 0 + 3 * h 2]
  obtain ⟨_, hη₀_fd, _, _⟩ := fin3_lin_diff dη η₀
    (funext fun h ↦ by ext i; fin_cases i <;> simp [η₀, dη])
  have hη_eq (h : Fin 3 → ℝ) : η h = η₀ h := by
    ext i; fin_cases i <;> simp [η, η₀, D, u, gradH, Fin.sum_univ_three] <;> ring
  have hη_fd (h : Fin 3 → ℝ) (a b : Fin 3) : fderiv ℝ (fun v ↦ η v a) h (Pi.single b 1) = dη a b :=
    by simp_rw [hη_eq]; exact hη₀_fd h a b
  let M : Matrix (Fin 3) (Fin 3) ℂ := !![(1 : ℂ), 1, 0; 1, 2, 1; 2, 0, 3]
  let B : Matrix (Fin 3) (Fin 3) ℂ := !![(3 : ℂ), 1, 0; 1, 2, 0; 4, 1, 1]
  have hM_eq (h : Fin 3 → ℝ) : corrSusyMat 3 η h = M := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [corrSusyMat_def, hη_fd, dη, M]
  have hB_eq (h : Fin 3 → ℝ) : corrAdjSusyMat 3 fin3CorrD u gradH h = B := by
    ext r q; fin_cases r <;> fin_cases q <;>
      simp [corrAdjSusyMat_def, Fin.sum_univ_three, ← hDeq, D, hg_fd, hu_fd, du, dg, B] <;> norm_num
  have hM_det : M.det = 5 := by rw [Matrix.det_fin_three]; norm_num [M]
  have hsum0 (h : Fin 3 → ℝ) : (∑ p : Fin 3, (u h p : ℂ) * (gradH h p : ℂ)) = 0 := by
    rw [Fin.sum_univ_three]; simp [u, gradH]; ring
  have hbos' (h k : Fin 3 → ℝ) : corrAdjSusyBos 3 fin3CorrD 1 u gradH h k =
      corrSusyBos 3 fin3CorrD 1 η₀ h k := by
    have hηp (p : Fin 3) :
        (u h p : ℂ) + ∑ q, (fin3CorrD p q : ℂ) * (gradH h q : ℂ) = (η₀ h p : ℂ) := by
      rw [← hDeq]; exact_mod_cast congrFun (hη_eq h) p
    simp_rw [corrAdjSusyBos_def, corrSusyBos_def, hsum0, mul_zero, sub_zero, hηp]
  have hW_eq : W = corrSusyWeight 3 fin3CorrD 1 η := by simp only [W, hDeq]
  have hsq_ne : pathExpectation 3 W (fun h k ↦ hAlg 3 2 h k * hAlg 3 2 h k) ≠ 0 := by
    rw [hW_eq]; simpa only [hAlg_def, ← map_mul, zero_add, zero_mul] using
      fin3_witness_heval_ne η hη_eq M hM_eq hM_det 0 0 1 (fun h ↦ h 2)
        (fun _ ↦ by ring) (by norm_num)
  have hmean : pathExpectation 3 W (fun h k ↦ hAlg 3 2 h k) = 0 :=
    odd_h_pathExpectation_eq_zero D 1 η
      (fun h ↦ by ext i; fin_cases i <;> simp [hη_eq, η₀] <;> ring)
      (fun h ↦ by rw [hM_eq (-h), hM_eq h]) 2
  have hscalar := fin3_witness_scalar_int u gradH B hB_eq hbos'
  have hu_int (p₂ : Fin 3) := hscalar (fun h ↦ (h 2 : ℂ) *
      ∑ l : Fin 3, (D⁻¹ p₂ l : ℂ) * (u h l : ℂ)) (by fun_prop) (C := 3 * ∑ l : Fin 3, |D⁻¹ p₂ l|)
    fun h ↦ by
      have hu_bd (l : Fin 3) : |h 2 * u h l| ≤ 3 * (1 + ∑ p, (h p) ^ 2) := by
        rw [Fin.sum_univ_three, abs_le]; fin_cases l <;> constructor <;> simp [u] <;>
          nlinarith [sq_nonneg (h 0 + h 2), sq_nonneg (h 0 - h 2), sq_nonneg (h 0), sq_nonneg (h 2)]
      simp only [Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
      calc |h 2 * ∑ l, D⁻¹ p₂ l * u h l|
          = |∑ l, D⁻¹ p₂ l * (h 2 * u h l)| := by
            rw [Finset.mul_sum]; exact congrArg abs (Finset.sum_congr rfl fun l _ ↦ by ring)
        _ ≤ ∑ l, |D⁻¹ p₂ l| * |h 2 * u h l| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun l _ ↦ abs_mul _ _)
        _ ≤ (3 * ∑ l, |D⁻¹ p₂ l|) * (1 + ∑ p, (h p) ^ 2) := by
            rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_le_sum fun l _ ↦
              (mul_le_mul_of_nonneg_left (hu_bd l) (abs_nonneg _)).trans_eq (by ring)
  have hg_int := hscalar (fun h ↦ (h 2 : ℂ) * (gradH h 0 : ℂ)) (by fun_prop) (C := 2) fun h ↦ by
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, Fin.sum_univ_three, abs_le]
    constructor <;> simp [gradH] <;>
      nlinarith [sq_nonneg (h 0 + h 2), sq_nonneg (h 0 - h 2), sq_nonneg (h 0), sq_nonneg (h 2)]
  exact ⟨hsq_ne, hmean, fun p₂ ↦ by
      simpa only [hAlg_def, ← map_mul, ← hDeq] using hu_int p₂,
    by simpa only [hAlg_def, ← map_mul, ← hDeq] using hg_int⟩

/-- Admissibility and Jacobian-balance bundle for the $K = 2$ rotational Ornstein–Uhlenbeck
witness in `WardIdentitiesTimeReversal`. -/
theorem fin2_ou_admissibility :
    let u : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h ↦ ![-h 1, h 0]
    let gradH : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h ↦ h
    let η : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h p ↦ u h p + gradH h p
    let ηRev : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h p ↦ -u h p + gradH h p
    (∀ h, (corrSusyMat 2 η h).det =
      Complex.exp (((1 : ℂ)⁻¹) * ∑ p : Fin 2, (u h p : ℂ) * (gradH h p : ℂ)) *
        (corrAdjSusyMat 2 1 u gradH h).det) ∧
    (∀ h : Fin 2 → ℝ, (∑ p : Fin 2, (u h p - gradH h p) ^ 2) =
      ∑ p : Fin 2, (ηRev (h ∘ Equiv.refl (Fin 2)) p) ^ 2) ∧
    (∀ (h : Fin 2 → ℝ) (p' q' : Fin 2),
      corrAdjSusyMat 2 1 u gradH h ((Equiv.refl (Fin 2)).symm q') ((Equiv.refl (Fin 2)).symm p') =
        corrSusyMat 2 ηRev (h ∘ Equiv.refl (Fin 2)) p' q') ∧
    SmoothDriftPair u gradH ∧
    (∀ h p, DifferentiableAt ℝ (fun v ↦ η v p) h) ∧
    (∀ h p q, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ η y p) v (Pi.single q 1)) h) ∧
    (∀ h p q r, fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ η y p) v (Pi.single q 1)) h (Pi.single r 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ η y p) v (Pi.single r 1)) h (Pi.single q 1)) ∧
    (∀ h p, DifferentiableAt ℝ (fun v ↦ ηRev v p) h) ∧
    (∀ h p q, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun y ↦ ηRev y p) v (Pi.single q 1)) h) ∧
    (∀ h p q r,
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ ηRev y p) v (Pi.single q 1)) h (Pi.single r 1) =
      fderiv ℝ (fun v ↦ fderiv ℝ (fun y ↦ ηRev y p) v (Pi.single r 1)) h (Pi.single q 1)) := by
  intro u gradH η ηRev
  let du : Fin 2 → Fin 2 → ℝ := !![0, -1; 1, 0]
  let dg : Fin 2 → Fin 2 → ℝ := !![1, 0; 0, 1]
  let dη : Fin 2 → Fin 2 → ℝ := !![1, -1; 1, 1]
  let dηR : Fin 2 → Fin 2 → ℝ := !![1, 1; -1, 1]
  obtain ⟨hu_diff, hu_fd, hu_diff2, hSchwarz_u⟩ := fin2_lin_diff du u
    (funext fun h ↦ by ext i; fin_cases i <;> simp [u, du])
  obtain ⟨hg_diff, hg_fd, hg_diff2, hSchwarz_gradH⟩ := fin2_lin_diff dg gradH
    (funext fun h ↦ by ext i; fin_cases i <;> simp [gradH, dg])
  obtain ⟨hη_diff, hη_fd, hη_diff2, hSchwarz_η⟩ := fin2_lin_diff dη η
    (funext fun h ↦ by ext i; fin_cases i <;> simp [η, u, gradH, dη]; ring)
  obtain ⟨hηR_diff, hηR_fd, hηR_diff2, hSchwarz_ηR⟩ := fin2_lin_diff dηR ηRev
    (funext fun h ↦ by ext i; fin_cases i <;> simp [ηRev, u, gradH, dηR]; ring)
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), -1; 1, 1]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 1; -1, 1]
  have hM_eq (h : Fin 2 → ℝ) : corrSusyMat 2 η h = M := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [corrSusyMat_def, hη_fd, dη, M]
  have hB_eq (h : Fin 2 → ℝ) : corrAdjSusyMat 2 1 u gradH h = M := by
    ext r q; simp only [corrAdjSusyMat_def, Matrix.of_apply, Matrix.one_apply]
    fin_cases r <;> fin_cases q <;> simp [hg_fd, hu_fd, du, dg, M]
  have hMRev_eq (h : Fin 2 → ℝ) : corrSusyMat 2 ηRev h = B := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [corrSusyMat_def, hηR_fd, dηR, B]
  have hsum0 (h : Fin 2 → ℝ) : (∑ p : Fin 2, (u h p : ℂ) * (gradH h p : ℂ)) = 0 := by
    rw [Fin.sum_univ_two]; simp [u, gradH]; ring
  have hDetEq : ∀ h, (corrSusyMat 2 η h).det =
      Complex.exp (((1 : ℂ)⁻¹) * ∑ p : Fin 2, (u h p : ℂ) * (gradH h p : ℂ)) *
        (corrAdjSusyMat 2 1 u gradH h).det := fun h ↦ by
    rw [hM_eq, hB_eq, hsum0, mul_zero, Complex.exp_zero, one_mul]
  have hMat (h : Fin 2 → ℝ) (p' q' : Fin 2) :
      corrAdjSusyMat 2 1 u gradH h ((Equiv.refl (Fin 2)).symm q') ((Equiv.refl (Fin 2)).symm p') =
        corrSusyMat 2 ηRev (h ∘ Equiv.refl (Fin 2)) p' q' := by
    simp only [Equiv.refl_symm, Equiv.coe_refl, Function.comp_id, hB_eq, hMRev_eq]
    fin_cases p' <;> fin_cases q' <;> norm_num [M, B]
  have hSumSq (h : Fin 2 → ℝ) : (∑ p : Fin 2, (u h p - gradH h p) ^ 2) =
      ∑ p : Fin 2, (ηRev (h ∘ Equiv.refl (Fin 2)) p) ^ 2 :=
    Finset.sum_congr rfl fun p _ ↦ by simp [ηRev]; ring
  exact ⟨hDetEq, hSumSq, hMat, ⟨hu_diff, hg_diff, hu_diff2, hg_diff2, hSchwarz_u, hSchwarz_gradH⟩,
    hη_diff, hη_diff2, hSchwarz_η, hηR_diff, hηR_diff2, hSchwarz_ηR⟩

/-- Admissibility bundle for the $K = 2$ rotational Ornstein–Uhlenbeck witness (BRST, PS₁, PS₂,
and time-reversed BRST). -/
theorem fin2_ou_integrability :
    let u : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h ↦ ![-h 1, h 0]
    let gradH : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h ↦ h
    let η : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h p ↦ u h p + gradH h p
    let ηRev : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h p ↦ -u h p + gradH h p
    ((∀ h, Integrable (fun k ↦ berezinIntegral 2
      ((hAlg 2 0 h k * hHatAlg 2 0 h k) * corrSusyWeight 2 1 1 η h k))) ∧
     (∀ h, Integrable (fun k ↦ berezinIntegral 2
       ((grassmannGen 2 0 * grassmannConjGen 2 0) * corrSusyWeight 2 1 1 η h k))) ∧
     Integrable (fun h ↦ ∫ k, berezinIntegral 2
       ((hAlg 2 0 h k * hHatAlg 2 0 h k) * corrSusyWeight 2 1 1 η h k)) ∧
     Integrable (fun h ↦ ∫ k, berezinIntegral 2
       ((grassmannGen 2 0 * grassmannConjGen 2 0) * corrSusyWeight 2 1 1 η h k)) ∧
     ∀ r, IsHIBPAdmissible 2 (fun h k ↦ grassmannGen 2 r *
       ((hAlg 2 0 h k * grassmannConjGen 2 0) * corrSusyWeight 2 1 1 η h k))) ∧
    ((∀ q h, Integrable (fun k ↦ berezinIntegral 2
      ((hAlg 2 1 h k * algebraMap ℂ (ComplexGrassmannAlgebra 2)
        (∑ l : Fin 2, ((1⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) q l : ℂ) * (u h l : ℂ))) *
        corrAdjSusyWeight 2 1 1 u gradH h k))) ∧
     (∀ q h, Integrable (fun k ↦ berezinIntegral 2
       (((1 : ℂ) • (hAlg 2 1 h k * hHatAlg 2 q h k)) * corrAdjSusyWeight 2 1 1 u gradH h k))) ∧
     (∀ q h, Integrable (fun k ↦ berezinIntegral 2
       (((1 : ℂ) • (grassmannConjGen 2 1 * grassmannGen 2 q)) *
         corrAdjSusyWeight 2 1 1 u gradH h k))) ∧
     (∀ q, Integrable (fun h ↦ ∫ k, berezinIntegral 2
       ((hAlg 2 1 h k * algebraMap ℂ (ComplexGrassmannAlgebra 2)
         (∑ l : Fin 2, ((1⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) q l : ℂ) * (u h l : ℂ))) *
         corrAdjSusyWeight 2 1 1 u gradH h k))) ∧
     (∀ q, Integrable (fun h ↦ ∫ k, berezinIntegral 2
       (((1 : ℂ) • (hAlg 2 1 h k * hHatAlg 2 q h k)) * corrAdjSusyWeight 2 1 1 u gradH h k))) ∧
     (∀ q, Integrable (fun h ↦ ∫ k, berezinIntegral 2
       (((1 : ℂ) • (grassmannConjGen 2 1 * grassmannGen 2 q)) *
         corrAdjSusyWeight 2 1 1 u gradH h k))) ∧
     (∀ q r, IsHIBPAdmissible 2 (fun h k ↦ (corrPs1DerivDisc 2 1 1 u).cH r *
       ((hAlg 2 1 h k * grassmannGen 2 q) * corrAdjSusyWeight 2 1 1 u gradH h k))) ∧
     (∀ q r, IsKIBPAdmissible 2 (fun h k ↦ (corrPs1DerivDisc 2 1 1 u).cK r h *
       ((hAlg 2 1 h k * grassmannGen 2 q) * corrAdjSusyWeight 2 1 1 u gradH h k)))) ∧
    ((∀ h, Integrable (fun k ↦ berezinIntegral 2
      ((hAlg 2 0 h k * algebraMap ℂ (ComplexGrassmannAlgebra 2) (gradH h 0 : ℂ)) *
        corrAdjSusyWeight 2 1 1 u gradH h k))) ∧
     (∀ h, Integrable (fun k ↦ berezinIntegral 2
       (((1 : ℂ) • (hAlg 2 0 h k * hHatAlg 2 0 h k)) * corrAdjSusyWeight 2 1 1 u gradH h k))) ∧
     (∀ h, Integrable (fun k ↦ berezinIntegral 2
       (((1 : ℂ) • (grassmannConjGen 2 0 * grassmannGen 2 0)) *
         corrAdjSusyWeight 2 1 1 u gradH h k))) ∧
     Integrable (fun h ↦ ∫ k, berezinIntegral 2
       ((hAlg 2 0 h k * algebraMap ℂ (ComplexGrassmannAlgebra 2) (gradH h 0 : ℂ)) *
         corrAdjSusyWeight 2 1 1 u gradH h k)) ∧
     Integrable (fun h ↦ ∫ k, berezinIntegral 2
       (((1 : ℂ) • (hAlg 2 0 h k * hHatAlg 2 0 h k)) * corrAdjSusyWeight 2 1 1 u gradH h k)) ∧
     Integrable (fun h ↦ ∫ k, berezinIntegral 2
       (((1 : ℂ) • (grassmannConjGen 2 0 * grassmannGen 2 0)) *
         corrAdjSusyWeight 2 1 1 u gradH h k)) ∧
     (∀ r, IsHIBPAdmissible 2 (fun h k ↦ (corrPs2DerivDisc 2 1 gradH).cH r *
       ((hAlg 2 0 h k * grassmannGen 2 0) * corrAdjSusyWeight 2 1 1 u gradH h k))) ∧
     (∀ r, IsKIBPAdmissible 2 (fun h k ↦ (corrPs2DerivDisc 2 1 gradH).cK r h *
       ((hAlg 2 0 h k * grassmannGen 2 0) * corrAdjSusyWeight 2 1 1 u gradH h k)))) ∧
    (∀ r' : Fin 2,
      (∀ h, Integrable (fun k ↦ berezinIntegral 2
        ((hAlg 2 r' h k * hHatAlg 2 0 h k) * corrSusyWeight 2 1 1 ηRev h k))) ∧
      (∀ h, Integrable (fun k ↦ berezinIntegral 2
        ((grassmannGen 2 r' * grassmannConjGen 2 0) * corrSusyWeight 2 1 1 ηRev h k))) ∧
      Integrable (fun h ↦ ∫ k, berezinIntegral 2
        ((hAlg 2 r' h k * hHatAlg 2 0 h k) * corrSusyWeight 2 1 1 ηRev h k)) ∧
      Integrable (fun h ↦ ∫ k, berezinIntegral 2
        ((grassmannGen 2 r' * grassmannConjGen 2 0) * corrSusyWeight 2 1 1 ηRev h k)) ∧
      ∀ r, IsHIBPAdmissible 2 (fun h k ↦ grassmannGen 2 r *
        ((hAlg 2 r' h k * grassmannConjGen 2 0) * corrSusyWeight 2 1 1 ηRev h k))) := by
  intro u gradH η ηRev
  let du : Fin 2 → Fin 2 → ℝ := !![0, -1; 1, 0]
  let dg : Fin 2 → Fin 2 → ℝ := !![1, 0; 0, 1]
  let dη : Fin 2 → Fin 2 → ℝ := !![1, -1; 1, 1]
  let dηR : Fin 2 → Fin 2 → ℝ := !![1, 1; -1, 1]
  obtain ⟨hu_diff, hu_fd, _, _⟩ := fin2_lin_diff du u
    (funext fun h ↦ by ext i; fin_cases i <;> simp [u, du])
  obtain ⟨hg_diff, hg_fd, _, _⟩ := fin2_lin_diff dg gradH
    (funext fun h ↦ by ext i; fin_cases i <;> simp [gradH, dg])
  obtain ⟨hη_diff, hη_fd, _, _⟩ := fin2_lin_diff dη η
    (funext fun h ↦ by ext i; fin_cases i <;> simp [η, u, gradH, dη]; ring)
  obtain ⟨hηR_diff, hηR_fd, _, _⟩ := fin2_lin_diff dηR ηRev
    (funext fun h ↦ by ext i; fin_cases i <;> simp [ηRev, u, gradH, dηR]; ring)
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), -1; 1, 1]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 1; -1, 1]
  have hM_eq (h : Fin 2 → ℝ) : corrSusyMat 2 η h = M := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [corrSusyMat_def, hη_fd, dη, M]
  have hB_eq (h : Fin 2 → ℝ) : corrAdjSusyMat 2 1 u gradH h = M := by
    ext r q; simp only [corrAdjSusyMat_def, Matrix.of_apply, Matrix.one_apply]
    fin_cases r <;> fin_cases q <;> simp [hg_fd, hu_fd, du, dg, M]
  have hMRev_eq (h : Fin 2 → ℝ) : corrSusyMat 2 ηRev h = B := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [corrSusyMat_def, hηR_fd, dηR, B]
  have hsum0 (h : Fin 2 → ℝ) : (∑ p : Fin 2, (u h p : ℂ) * (gradH h p : ℂ)) = 0 := by
    rw [Fin.sum_univ_two]; simp [u, gradH]; ring
  have hη_lb (h : Fin 2 → ℝ) :
      (1 / 2 : ℝ) * ∑ p : Fin 2, (h p) ^ 2 ≤ ∑ p : Fin 2, (η h p) ^ 2 / (4 * 1 * 1) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [η, u, gradH]; linarith
  have hηR_lb (h : Fin 2 → ℝ) :
      (1 / 2 : ℝ) * ∑ p : Fin 2, (h p) ^ 2 ≤ ∑ p : Fin 2, (ηRev h p) ^ 2 / (4 * 1 * 1) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [ηRev, u, gradH]; linarith
  have hη_bd (h : Fin 2 → ℝ) (p : Fin 2) : |η h p| ≤ 1 * ∑ q : Fin 2, |h q| := by
    rw [one_mul, Fin.sum_univ_two]; fin_cases p <;> dsimp [η, u, gradH] <;> rw [abs_le] <;>
      constructor <;>
        linarith [neg_abs_le (h 0), neg_abs_le (h 1), le_abs_self (h 0), le_abs_self (h 1)]
  have hηR_bd (h : Fin 2 → ℝ) (p : Fin 2) : |ηRev h p| ≤ 1 * ∑ q : Fin 2, |h q| := by
    rw [one_mul, Fin.sum_univ_two]; fin_cases p <;> dsimp [ηRev, u, gradH] <;> rw [abs_le] <;>
      constructor <;>
        linarith [neg_abs_le (h 0), neg_abs_le (h 1), le_abs_self (h 0), le_abs_self (h 1)]
  have hbrst_η := susy_brst_admissible_one η M hM_eq hη_diff dη hη_fd
    (by norm_num : (0 : ℝ) < 1 / 2) zero_le_one hη_bd hη_lb 0 0
  have hps1 := adj_ps1_admissible_one u gradH M hB_eq hsum0 hu_diff hg_diff dη hη_fd
    (by norm_num : (0 : ℝ) < 1 / 2) zero_le_one hη_bd hη_lb 1 (Cf := 1) fun q h ↦ by
      fin_cases q <;> rw [abs_le] <;> constructor <;> simp [u, Fin.sum_univ_two] <;>
        nlinarith [sq_nonneg (h 0 + h 1), sq_nonneg (h 0 - h 1), sq_nonneg (h 0), sq_nonneg (h 1)]
  have hps2 := adj_ps2_admissible_one u gradH M hB_eq hsum0 hu_diff hg_diff dη hη_fd
    (by norm_num : (0 : ℝ) < 1 / 2) zero_le_one hη_bd hη_lb 0 0 (Cf := 1) fun h ↦ by
      rw [abs_le]; constructor <;> simp [gradH, Fin.sum_univ_two] <;>
        nlinarith [sq_nonneg (h 0), sq_nonneg (h 1)]
  have hR (r' : Fin 2) := susy_brst_admissible_one ηRev B hMRev_eq hηR_diff dηR hηR_fd
    (by norm_num : (0 : ℝ) < 1 / 2) zero_le_one hηR_bd hηR_lb r' 0
  exact ⟨hbrst_η, hps1, hps2, hR⟩

/-- Admissibility, causality, and Jacobian-balance bundle for the $K = 2$ causal witness in
`WardIdentitiesTimeReversal`. -/
theorem fin2_causal_admissibility :
    let u : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h ↦ ![-h 0 - h 1, 2 * h 0 + h 1]
    let gradH : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h ↦ ![4 * h 0 + 2 * h 1, 2 * h 0 + 2 * h 1]
    let timeIdx : Fin 2 → ℕ := ![0, 1]
    let η : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h p ↦ u h p + gradH h p
    (∀ h r q, timeIdx r < timeIdx q → corrAdjSusyMat 2 1 u gradH h r q = 0) ∧
    (∀ h, (corrAdjSusyMat 2 1 u gradH h).det ≠ 0) ∧
    (∀ h, (corrSusyMat 2 η h).det =
      Complex.exp (((1 : ℂ)⁻¹) * ∑ p : Fin 2, (u h p : ℂ) * (gradH h p : ℂ)) *
        (corrAdjSusyMat 2 1 u gradH h).det) ∧
    SmoothDriftPair u gradH ∧
    ((∀ q h, Integrable (fun k ↦ berezinIntegral 2
      ((hAlg 2 1 h k * algebraMap ℂ (ComplexGrassmannAlgebra 2)
        (∑ l : Fin 2, ((1⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) q l : ℂ) * (u h l : ℂ))) *
        corrAdjSusyWeight 2 1 1 u gradH h k))) ∧
     (∀ q h, Integrable (fun k ↦ berezinIntegral 2
       (((1 : ℂ) • (hAlg 2 1 h k * hHatAlg 2 q h k)) * corrAdjSusyWeight 2 1 1 u gradH h k))) ∧
     (∀ q h, Integrable (fun k ↦ berezinIntegral 2
       (((1 : ℂ) • (grassmannConjGen 2 1 * grassmannGen 2 q)) *
         corrAdjSusyWeight 2 1 1 u gradH h k))) ∧
     (∀ q, Integrable (fun h ↦ ∫ k, berezinIntegral 2
       ((hAlg 2 1 h k * algebraMap ℂ (ComplexGrassmannAlgebra 2)
         (∑ l : Fin 2, ((1⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) q l : ℂ) * (u h l : ℂ))) *
         corrAdjSusyWeight 2 1 1 u gradH h k))) ∧
     (∀ q, Integrable (fun h ↦ ∫ k, berezinIntegral 2
       (((1 : ℂ) • (hAlg 2 1 h k * hHatAlg 2 q h k)) * corrAdjSusyWeight 2 1 1 u gradH h k))) ∧
     (∀ q, Integrable (fun h ↦ ∫ k, berezinIntegral 2
       (((1 : ℂ) • (grassmannConjGen 2 1 * grassmannGen 2 q)) *
         corrAdjSusyWeight 2 1 1 u gradH h k))) ∧
     (∀ q r, IsHIBPAdmissible 2 (fun h k ↦ (corrPs1DerivDisc 2 1 1 u).cH r *
       ((hAlg 2 1 h k * grassmannGen 2 q) * corrAdjSusyWeight 2 1 1 u gradH h k))) ∧
     (∀ q r, IsKIBPAdmissible 2 (fun h k ↦ (corrPs1DerivDisc 2 1 1 u).cK r h *
       ((hAlg 2 1 h k * grassmannGen 2 q) * corrAdjSusyWeight 2 1 1 u gradH h k)))) ∧
    ((∀ h, Integrable (fun k ↦ berezinIntegral 2
      ((hAlg 2 1 h k * algebraMap ℂ (ComplexGrassmannAlgebra 2) (gradH h 0 : ℂ)) *
        corrAdjSusyWeight 2 1 1 u gradH h k))) ∧
     (∀ h, Integrable (fun k ↦ berezinIntegral 2
       (((1 : ℂ) • (hAlg 2 1 h k * hHatAlg 2 0 h k)) * corrAdjSusyWeight 2 1 1 u gradH h k))) ∧
     (∀ h, Integrable (fun k ↦ berezinIntegral 2
       (((1 : ℂ) • (grassmannConjGen 2 1 * grassmannGen 2 0)) *
         corrAdjSusyWeight 2 1 1 u gradH h k))) ∧
     Integrable (fun h ↦ ∫ k, berezinIntegral 2
       ((hAlg 2 1 h k * algebraMap ℂ (ComplexGrassmannAlgebra 2) (gradH h 0 : ℂ)) *
         corrAdjSusyWeight 2 1 1 u gradH h k)) ∧
     Integrable (fun h ↦ ∫ k, berezinIntegral 2
       (((1 : ℂ) • (hAlg 2 1 h k * hHatAlg 2 0 h k)) * corrAdjSusyWeight 2 1 1 u gradH h k)) ∧
     Integrable (fun h ↦ ∫ k, berezinIntegral 2
       (((1 : ℂ) • (grassmannConjGen 2 1 * grassmannGen 2 0)) *
         corrAdjSusyWeight 2 1 1 u gradH h k)) ∧
     (∀ r, IsHIBPAdmissible 2 (fun h k ↦ (corrPs2DerivDisc 2 1 gradH).cH r *
       ((hAlg 2 1 h k * grassmannGen 2 0) * corrAdjSusyWeight 2 1 1 u gradH h k))) ∧
     (∀ r, IsKIBPAdmissible 2 (fun h k ↦ (corrPs2DerivDisc 2 1 gradH).cK r h *
       ((hAlg 2 1 h k * grassmannGen 2 0) * corrAdjSusyWeight 2 1 1 u gradH h k)))) := by
  intro u gradH timeIdx η
  let du : Fin 2 → Fin 2 → ℝ := !![-1, -1; 2, 1]
  let dg : Fin 2 → Fin 2 → ℝ := !![4, 2; 2, 2]
  let dη : Fin 2 → Fin 2 → ℝ := !![3, 1; 4, 3]
  obtain ⟨hu_diff, hu_fd, hu_diff2, hSchwarz_u⟩ := fin2_lin_diff du u
    (funext fun h ↦ by ext i; fin_cases i <;> simp [u, du]; ring)
  obtain ⟨hg_diff, hg_fd, hg_diff2, hSchwarz_gradH⟩ := fin2_lin_diff dg gradH
    (funext fun h ↦ by ext i; fin_cases i <;> simp [gradH, dg])
  obtain ⟨_, hη_fd, _, _⟩ := fin2_lin_diff dη η
    (funext fun h ↦ by ext i; fin_cases i <;> · simp [η, u, gradH, dη]; ring)
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![(3 : ℂ), 1; 4, 3]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![(5 : ℂ), 0; 3, 1]
  have hM_eq (h : Fin 2 → ℝ) : corrSusyMat 2 η h = M := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [corrSusyMat_def, hη_fd, dη, M]
  have hB_eq (h : Fin 2 → ℝ) : corrAdjSusyMat 2 1 u gradH h = B := by
    ext r q; simp only [corrAdjSusyMat_def, Matrix.of_apply, Matrix.one_apply]
    fin_cases r <;> fin_cases q <;> simp [hg_fd, hu_fd, du, dg, B] <;> norm_num
  have hTri : ∀ h r q, timeIdx r < timeIdx q → corrAdjSusyMat 2 1 u gradH h r q = 0 := by
    intro h r q hlt; fin_cases r <;> fin_cases q <;> simp [timeIdx] at hlt; rw [hB_eq]; norm_num [B]
  have hDet : ∀ h, (corrAdjSusyMat 2 1 u gradH h).det ≠ 0 := fun h ↦ by
    rw [hB_eq, Matrix.det_fin_two]; norm_num [B]
  have hsum0 (h : Fin 2 → ℝ) : (∑ p : Fin 2, (u h p : ℂ) * (gradH h p : ℂ)) = 0 := by
    rw [Fin.sum_univ_two]; simp [u, gradH]; ring
  have hDetEq : ∀ h, (corrSusyMat 2 η h).det =
      Complex.exp (((1 : ℂ)⁻¹) * ∑ p : Fin 2, (u h p : ℂ) * (gradH h p : ℂ)) *
        (corrAdjSusyMat 2 1 u gradH h).det := fun h ↦ by
    rw [hM_eq, hB_eq, hsum0, mul_zero, Complex.exp_zero, one_mul, Matrix.det_fin_two,
      Matrix.det_fin_two]; norm_num [M, B]
  have hη_lb (h : Fin 2 → ℝ) :
      (1 / 8 : ℝ) * ∑ p : Fin 2, (h p) ^ 2 ≤ ∑ p : Fin 2, (η h p) ^ 2 / (4 * 1 * 1) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [η, u, gradH]
    nlinarith [sq_nonneg (49 * h 0 + 30 * h 1), sq_nonneg (h 1)]
  have hη_bd (h : Fin 2 → ℝ) (p : Fin 2) : |η h p| ≤ 7 * ∑ q : Fin 2, |h q| := by
    rw [Fin.sum_univ_two]; fin_cases p <;> dsimp [η, u, gradH] <;> rw [abs_le] <;> constructor <;>
      linarith [neg_abs_le (h 0), neg_abs_le (h 1), le_abs_self (h 0), le_abs_self (h 1)]
  have hbd_u0 (h : Fin 2 → ℝ) : |h 1 * u h 0| ≤ 2 * (1 + ∑ p : Fin 2, (h p) ^ 2) := by
    rw [abs_le]; constructor <;> simp [u, Fin.sum_univ_two] <;>
      nlinarith [sq_nonneg (h 0 + h 1), sq_nonneg (h 0 - h 1), sq_nonneg (h 0), sq_nonneg (h 1)]
  have hbd_g0 (h : Fin 2 → ℝ) : |h 1 * gradH h 0| ≤ 4 * (1 + ∑ p : Fin 2, (h p) ^ 2) := by
    rw [abs_le]; constructor <;> simp [gradH, Fin.sum_univ_two] <;>
      nlinarith [sq_nonneg (h 0 + h 1), sq_nonneg (h 0 - h 1), sq_nonneg (h 0), sq_nonneg (h 1)]
  obtain ⟨h01, h7⟩ : (0 : ℝ) < 1 / 8 ∧ (0 : ℝ) ≤ 7 := by norm_num
  have hps1 := adj_ps1_admissible_one u gradH B hB_eq hsum0 hu_diff hg_diff dη hη_fd h01 h7
    hη_bd hη_lb 1 (Cf := 2) fun q h ↦ by
      fin_cases q; · exact hbd_u0 h
      · rw [abs_le]; constructor <;> simp [u, Fin.sum_univ_two] <;>
          nlinarith [sq_nonneg (h 0 + h 1), sq_nonneg (h 0 - h 1), sq_nonneg (h 0), sq_nonneg (h 1)]
  have hps2 := adj_ps2_admissible_one u gradH B hB_eq hsum0 hu_diff hg_diff dη hη_fd h01 h7
    hη_bd hη_lb 1 0 (Cf := 4) hbd_g0
  exact ⟨hTri, hDet, hDetEq, ⟨hu_diff, hg_diff, hu_diff2, hg_diff2, hSchwarz_u, hSchwarz_gradH⟩,
    hps1, hps2⟩

/-- Stationarity divergence condition for the $K = 2$ rotational Ornstein–Uhlenbeck system. -/
theorem fin2_ou_stat :
    let u : (Fin 2 → ℝ) → Fin 2 → ℝ := fun h ↦ ![-h 1, h 0]
    let H : (Fin 2 → ℝ) → ℝ := fun h ↦ (1 / 2 : ℝ) * ((h 0) ^ 2 + (h 1) ^ 2)
    ∀ h, StationaryDivergenceCondition H u 1 h := by
  intro u H h
  have hH_cp (i : Fin 2) : coordPartial i H h = h i := by
    rw [coordPartial_eq_deriv_update]; fin_cases i <;> simp [H]
  obtain ⟨hu_diff, hu_fd, _, _⟩ := fin2_lin_diff !![0, -1; 1, 0] u
    (funext fun v ↦ by ext i; fin_cases i <;> simp [u])
  rw [stationaryDivergenceCondition_iff, Fin.sum_univ_two, Fin.sum_univ_two, hH_cp 0, hH_cp 1]
  simp only [coordPartial, (hu_diff h 0).lineDeriv_eq_fderiv, (hu_diff h 1).lineDeriv_eq_fderiv]
  rw [hu_fd h 0 0, hu_fd h 1 1]; simp [u]; ring

/-- Matrix, causality, admissibility, and evaluation setup for the $K = 3$ correlated-noise witness
in `CorrelatedNoise`. -/
theorem fin3_corr_witness_setup :
    let D : Matrix (Fin 3) (Fin 3) ℝ := !![(2 : ℝ), 1, 0; 1, 2, 0; 0, 0, 1]
    let u : (Fin 3 → ℝ) → Fin 3 → ℝ := fun h ↦ ![-h 0 - 2 * h 2, 0, h 0 + h 2]
    let gradH : (Fin 3 → ℝ) → Fin 3 → ℝ := fun h ↦ ![h 0 + h 2, h 1, h 0 + 2 * h 2]
    let timeIdx : Fin 3 → ℕ := ![0, 0, 1]
    let η : (Fin 3 → ℝ) → Fin 3 → ℝ := fun v p ↦ u v p + ∑ j, D p j * gradH v j
    let W := corrSusyWeight 3 D 1 η
    D.IsSymm ∧ D.det ≠ 0 ∧ (∀ p₂ : Fin 3, D 0 p₂ ≠ 0 → timeIdx p₂ < timeIdx 2) ∧
    (∀ h r q', timeIdx r < timeIdx q' → corrAdjSusyMat 3 D u gradH h r q' = 0) ∧
    (∀ h, (corrAdjSusyMat 3 D u gradH h).det ≠ 0) ∧
    (∀ h, (corrSusyMat 3 η h).det = Complex.exp (((1 : ℂ)⁻¹) *
      ∑ p : Fin 3, (u h p : ℂ) * (gradH h p : ℂ)) * (corrAdjSusyMat 3 D u gradH h).det) ∧
    pathExpectation 3 W 1 ≠ 0 ∧
    pathExpectation 3 W (fun h k ↦ hAlg 3 2 h k *
      algebraMap ℂ (ComplexGrassmannAlgebra 3) (u h 0 : ℂ)) ≠ 0 ∧
    pathExpectation 3 W (fun h k ↦ hAlg 3 2 h k *
      algebraMap ℂ (ComplexGrassmannAlgebra 3) (gradH h 0 : ℂ)) ≠ 0 ∧
    grassmannConjGen 3 2 * ∑ p₂ : Fin 3, (D 0 p₂ : ℂ) • grassmannGen 3 p₂ ≠ 0 ∧
    SmoothDriftPair u gradH ∧
    (∀ p₂ : Fin 3, (∀ h, Integrable (fun k ↦ berezinIntegral 3 (((1 : ℂ) •
      (hAlg 3 2 h k * hHatAlg 3 p₂ h k)) * corrAdjSusyWeight 3 D 1 u gradH h k))) ∧
      Integrable (fun h ↦ ∫ k, berezinIntegral 3 (((1 : ℂ) •
        (hAlg 3 2 h k * hHatAlg 3 p₂ h k)) * corrAdjSusyWeight 3 D 1 u gradH h k))) ∧
    (∀ p₂ : Fin 3, (∀ h, Integrable (fun k ↦ berezinIntegral 3 (((1 : ℂ) •
      (grassmannConjGen 3 2 * grassmannGen 3 p₂)) * corrAdjSusyWeight 3 D 1 u gradH h k))) ∧
      Integrable (fun h ↦ ∫ k, berezinIntegral 3 (((1 : ℂ) •
        (grassmannConjGen 3 2 * grassmannGen 3 p₂)) * corrAdjSusyWeight 3 D 1 u gradH h k))) ∧
    (∀ p₂ r, IsHIBPAdmissible 3 (fun h k ↦ (corrPs1DerivDisc 3 D 1 u).cH r *
      ((hAlg 3 2 h k * grassmannGen 3 p₂) * corrAdjSusyWeight 3 D 1 u gradH h k))) ∧
    (∀ r, IsHIBPAdmissible 3 (fun h k ↦ (corrPs2DerivDisc 3 1 gradH).cH r *
      ((hAlg 3 2 h k * grassmannGen 3 0) * corrAdjSusyWeight 3 D 1 u gradH h k))) ∧
    (∀ p₂ r, IsKIBPAdmissible 3 (fun h k ↦ (corrPs1DerivDisc 3 D 1 u).cK r h *
      ((hAlg 3 2 h k * grassmannGen 3 p₂) * corrAdjSusyWeight 3 D 1 u gradH h k))) ∧
    (∀ r, IsKIBPAdmissible 3 (fun h k ↦ (corrPs2DerivDisc 3 1 gradH).cK r h *
      ((hAlg 3 2 h k * grassmannGen 3 0) * corrAdjSusyWeight 3 D 1 u gradH h k))) ∧
    IsKIBPAdmissible 3 (fun h k ↦ hAlg 3 2 h k * corrSusyWeight 3 D 1 η h k) := by
  intro D u gradH timeIdx η W
  have hDeq : D = fin3CorrD := fin3CorrD_eq.symm
  have hD : D.IsSymm := by ext p q; fin_cases p <;> fin_cases q <;> rfl
  have hD_det : D.det ≠ 0 := by rw [Matrix.det_fin_three]; norm_num [D]
  have hlt : ∀ p₂ : Fin 3, D 0 p₂ ≠ 0 → timeIdx p₂ < timeIdx 2 := fun p₂ hp ↦ by
    fin_cases p₂ <;> simp [D, timeIdx] at hp ⊢
  let du : Fin 3 → Fin 3 → ℝ := !![-1, 0, -2; 0, 0, 0; 1, 0, 1]
  let dg : Fin 3 → Fin 3 → ℝ := !![1, 0, 1; 0, 1, 0; 1, 0, 2]
  let dη : Fin 3 → Fin 3 → ℝ := !![1, 1, 0; 1, 2, 1; 2, 0, 3]
  obtain ⟨hu_diff, hu_fd, hu_diff2, hSchwarz_u⟩ := fin3_lin_diff du u
    (funext fun h ↦ by ext i; fin_cases i <;> simp [u, du]; ring)
  obtain ⟨hg_diff, hg_fd, hg_diff2, hSchwarz_gradH⟩ := fin3_lin_diff dg gradH
    (funext fun h ↦ by ext i; fin_cases i <;> simp [gradH, dg])
  let η₀ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun h ↦ ![h 0 + h 1, h 0 + 2 * h 1 + h 2, 2 * h 0 + 3 * h 2]
  obtain ⟨hη₀_diff, hη₀_fd, _, _⟩ := fin3_lin_diff dη η₀
    (funext fun h ↦ by ext i; fin_cases i <;> simp [η₀, dη])
  have hη_eq (h : Fin 3 → ℝ) : η h = η₀ h := by
    ext i; fin_cases i <;> simp [η, η₀, D, u, gradH, Fin.sum_univ_three] <;> ring
  have hη_fd (h : Fin 3 → ℝ) (a b : Fin 3) : fderiv ℝ (fun v ↦ η v a) h (Pi.single b 1) = dη a b :=
    by simp_rw [hη_eq]; exact hη₀_fd h a b
  let M : Matrix (Fin 3) (Fin 3) ℂ := !![(1 : ℂ), 1, 0; 1, 2, 1; 2, 0, 3]
  let B : Matrix (Fin 3) (Fin 3) ℂ := !![(3 : ℂ), 1, 0; 1, 2, 0; 4, 1, 1]
  have hM_eq (h : Fin 3 → ℝ) : corrSusyMat 3 η h = M := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [corrSusyMat_def, hη_fd, dη, M]
  have hB_eq (h : Fin 3 → ℝ) : corrAdjSusyMat 3 D u gradH h = B := by
    ext r q; fin_cases r <;> fin_cases q <;>
      simp [corrAdjSusyMat_def, Fin.sum_univ_three, D, hg_fd, hu_fd, du, dg, B] <;> norm_num
  have hM_det : M.det = 5 := by rw [Matrix.det_fin_three]; norm_num [M]
  have hB_det : B.det = 5 := by rw [Matrix.det_fin_three]; norm_num [B]
  have hTri : ∀ h r q', timeIdx r < timeIdx q' → corrAdjSusyMat 3 D u gradH h r q' = 0 := by
    intro h r q' hlt'; fin_cases r <;> fin_cases q' <;> dsimp only [Fin.isValue] at hlt' ⊢ <;>
      simp [timeIdx] at hlt' <;> rw [hB_eq] <;> norm_num [B]
  have hDet : ∀ h, (corrAdjSusyMat 3 D u gradH h).det ≠ 0 := fun h ↦ by rw [hB_eq, hB_det]; norm_num
  have hsum0 (h : Fin 3 → ℝ) : (∑ p : Fin 3, (u h p : ℂ) * (gradH h p : ℂ)) = 0 := by
    rw [Fin.sum_univ_three]; simp [u, gradH]; ring
  have hDetEq : ∀ h, (corrSusyMat 3 η h).det = Complex.exp (((1 : ℂ)⁻¹) *
      ∑ p : Fin 3, (u h p : ℂ) * (gradH h p : ℂ)) * (corrAdjSusyMat 3 D u gradH h).det :=
    fun h ↦ by rw [hM_eq, hB_eq, hsum0, mul_zero, Complex.exp_zero, one_mul, hM_det, hB_det]
  have hbos (h k : Fin 3 → ℝ) : corrAdjSusyBos 3 D 1 u gradH h k = corrSusyBos 3 D 1 η₀ h k := by
    have hηp (p : Fin 3) : (u h p : ℂ) + ∑ q, (D p q : ℂ) * (gradH h q : ℂ) = (η₀ h p : ℂ) :=
      by exact_mod_cast congrFun (hη_eq h) p
    simp_rw [corrAdjSusyBos_def, corrSusyBos_def, hsum0, mul_zero, sub_zero, hηp]
  let heval := fin3_witness_heval_ne η hη_eq M hM_eq hM_det
  have hW_eq : W = corrSusyWeight 3 fin3CorrD 1 η := by simp only [W, hDeq]
  have hZ_ne : pathExpectation 3 W 1 ≠ 0 := by
    rw [hW_eq]; change pathExpectation 3 (corrSusyWeight 3 fin3CorrD 1 η) (fun _ _ ↦ 1) ≠ 0
    simpa [show (1 : ℂ) + 0 = 1 by ring] using
      heval 1 0 0 (fun _ ↦ 0) (fun _ ↦ by simp) (by norm_num)
  have hu0_ne : pathExpectation 3 W (fun h k ↦ hAlg 3 2 h k *
      algebraMap ℂ (ComplexGrassmannAlgebra 3) (u h 0 : ℂ)) ≠ 0 := by
    rw [hW_eq]; simpa only [hAlg_def, ← map_mul, zero_add] using
      heval 0 (-1) (-2) (fun h ↦ u h 0) (fun h ↦ by simp [u]; ring) (by norm_num)
  have hg0_ne : pathExpectation 3 W (fun h k ↦ hAlg 3 2 h k *
      algebraMap ℂ (ComplexGrassmannAlgebra 3) (gradH h 0 : ℂ)) ≠ 0 := by
    rw [hW_eq]; simpa only [hAlg_def, ← map_mul, zero_add] using
      heval 0 1 1 (fun h ↦ gradH h 0) (fun h ↦ by simp [gradH]; ring) (by norm_num)
  have hB_eq' : ∀ h, corrAdjSusyMat 3 fin3CorrD u gradH h = B := fun h ↦ hDeq ▸ hB_eq h
  have hbos' : ∀ h k, corrAdjSusyBos 3 fin3CorrD 1 u gradH h k = corrSusyBos 3 fin3CorrD 1
      (fun v ↦ ![v 0 + v 1, v 0 + 2 * v 1 + v 2, 2 * v 0 + 3 * v 2]) h k :=
    fun h k ↦ hDeq ▸ hbos h k
  have hhat := fin3_witness_hat_int u gradH B hB_eq' hbos'
  have hgrass := fin3_witness_grass_int u gradH B hB_eq' hbos'
  have hhibp := fin3_witness_adj_hibp u gradH B hB_eq' hsum0 hu_diff hu_fd hg_diff hg_fd
    (fun h ↦ hDeq ▸ hη_eq h) dη hη₀_diff hη₀_fd
  have hD_pos := hDeq ▸ fin3CorrD_pos_quad
  have hksd : IsKIBPAdmissible 3 (fun h k ↦ hAlg 3 2 h k * corrSusyWeight 3 D 1 η h k) := by
    simpa only [hAlg_def] using kibp_const_susy hD one_pos one_pos hD_pos η
      (fun h ↦ algebraMap ℂ (ComplexGrassmannAlgebra 3) (h 2 : ℂ))
  refine ⟨hD, hD_det, hlt, hTri, hDet, hDetEq, hZ_ne, hu0_ne, hg0_ne, hDeq ▸ fin3_witness_grass_ne,
    ⟨hu_diff, hg_diff, hu_diff2, hg_diff2, hSchwarz_u, hSchwarz_gradH⟩,
    fun p₂ ↦ by simpa only [← hDeq, ← Complex.ofReal_one] using hhat p₂,
    fun p₂ ↦ by simpa only [← hDeq, ← Complex.ofReal_one] using hgrass p₂,
    fun p₂ r ↦ by simpa only [corrPs1DerivDisc_cH, Complex.ofReal_one, ← hDeq] using hhibp p₂ r,
    fun r ↦ by simpa only [corrPs2DerivDisc_cH, Complex.ofReal_one, ← hDeq] using hhibp 0 r,
    fun p₂ r ↦ ps1_kibp_adj hD one_pos one_pos hD_pos u gradH 2 p₂ r,
    fun r ↦ ps2_kibp_adj hD one_pos one_pos hD_pos u gradH 2 0 r, hksd⟩

end ExteriorWardHelpers

end Papers.arxiv_2101_08766

