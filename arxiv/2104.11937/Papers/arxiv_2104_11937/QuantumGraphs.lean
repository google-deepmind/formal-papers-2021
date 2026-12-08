module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. G. Amosov, A. S. Mokeev, A. N. Pechen,
   "Non-commutative graphs based on finite-infinite system couplings: quantum error correction
   for a qubit coupled to a coherent field", arXiv:2104.11937 (v1),
   https://arxiv.org/abs/2104.11937, DOI: https://doi.org/10.1103/PhysRevA.103.042407. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11937.Prerequisites.Analysis.InnerProductSpace.GazeauKlauder
public import PaperLib.InformationTheory.QuantumChannel.Basic
public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
public import TauCeti.Analysis.InnerProductSpace.UltraweakTopology

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Quantum Channels, Non-Commutative Operator Graphs, and Quantum Anticliques

Formalizes Section 2 (L86–146) of Amosov, Mokeev, and Pechen (`arXiv:2104.11937v1`):
non-commutative operator graphs, WOT and ultraweak closures, Knill–Laflamme equivalence and
closure invariance for quantum anticliques, Kraus families, projection-measurement channels,
time-evolved channels, and unitary-orbit operator spaces.
-/

public section
noncomputable section

open Filter Topology
open scoped ComplexOrder InnerProduct InnerProductSpace

namespace Submodule
export PaperLib.Submodule (IsOperatorSystem isOperatorSystem_iff)
end Submodule

namespace Papers.arxiv_2104_11937

universe u v w

/-! ### Non-Commutative Graphs and Weak Operator Closure -/

section WOTClosure
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma ofCLM_wot_sum {ι : Type*} (s : Finset ι) (f : ι → (H →L[ℂ] H)) :
    (∑ k ∈ s, ContinuousLinearMapWOT.ofCLM (f k)) =
      ContinuousLinearMapWOT.ofCLM (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [ContinuousLinearMapWOT.ofCLM_zero]
  | cons _ _ _ ih => simp only [Finset.sum_cons, ih, ContinuousLinearMapWOT.ofCLM_add]

/-- A `ℂ`-submodule `V` of bounded operators is a non-commutative graph if `†`-closed and unital. -/
def IsNoncommutativeGraph [CompleteSpace H] (V : Submodule ℂ (H →L[ℂ] H)) : Prop :=
  (∀ A ∈ V, A† ∈ V) ∧ (1 : H →L[ℂ] H) ∈ V
@[simp] theorem isNoncommutativeGraph_iff [CompleteSpace H] {V : Submodule ℂ (H →L[ℂ] H)} :
    IsNoncommutativeGraph V ↔ (∀ A ∈ V, A† ∈ V) ∧ (1 : H →L[ℂ] H) ∈ V := by rfl
theorem noncommutativeGraph_iff_isOperatorSystem [CompleteSpace H]
    (V : Submodule ℂ (H →L[ℂ] H)) : IsNoncommutativeGraph V ↔ V.IsOperatorSystem := by
  rw [isNoncommutativeGraph_iff, Submodule.isOperatorSystem_iff, and_comm]
  simp only [ContinuousLinearMap.star_eq_adjoint]

theorem wotClosureSubmodule_mono {V W : Submodule ℂ (H →L[ℂ] H)} (hVW : V ≤ W) :
    InnerProductSpace.wotClosureSubmodule V ≤ InnerProductSpace.wotClosureSubmodule W := by
  intro A hA
  rw [InnerProductSpace.mem_wotClosureSubmodule_iff] at hA ⊢
  exact closure_mono (Set.image_mono hVW) hA

variable [CompleteSpace H]

theorem ultraweakClosureSubmodule_mono {V W : Submodule ℂ (H →L[ℂ] H)} (hVW : V ≤ W) :
    QuantumInfo.ultraweakClosureSubmodule V ≤ QuantumInfo.ultraweakClosureSubmodule W :=
  fun _ hA ↦ closure_mono (Set.image_mono hVW) hA
theorem star_mem_wotClosureSubmodule {V : Submodule ℂ (H →L[ℂ] H)}
    (hstar : ∀ A ∈ V, star A ∈ V) {A : H →L[ℂ] H}
    (hA : A ∈ InnerProductSpace.wotClosureSubmodule V) :
    star A ∈ InnerProductSpace.wotClosureSubmodule V := by
  have hof (X : H →L[ℂ] H) : ContinuousLinearMapWOT.ofCLM (star X) =
      star (ContinuousLinearMapWOT.ofCLM X) := by ext x; simp [ContinuousLinearMapWOT.star_apply]
  rw [InnerProductSpace.mem_wotClosureSubmodule_iff] at hA ⊢
  rw [hof]
  refine (closure_minimal ?_ (isClosed_closure.preimage continuous_star)) hA
  rintro _ ⟨B, hB, rfl⟩; rw [Set.mem_preimage, ← hof]
  exact subset_closure ⟨star B, hstar B hB, rfl⟩
theorem star_mem_ultraweakClosureSubmodule {V : Submodule ℂ (H →L[ℂ] H)}
    (hstar : ∀ A ∈ V, star A ∈ V) {A : H →L[ℂ] H}
    (hA : A ∈ QuantumInfo.ultraweakClosureSubmodule V) :
    star A ∈ QuantumInfo.ultraweakClosureSubmodule V := by
  rw [QuantumInfo.mem_ultraweakClosureSubmodule_iff] at hA ⊢
  refine (closure_minimal ?_ (isClosed_closure.preimage continuous_star)) hA
  rintro _ ⟨B, hB, rfl⟩; exact subset_closure ⟨star B, hstar B hB, rfl⟩
end WOTClosure

/-! ### Quantum Anticliques and Knill–Laflamme Equivalence -/

section PaperAnticliques
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `K` is a quantum anticlique for `V` if `QuantumInfo.IsQuantumAnticlique V K` and `2 ≤ dim K`. -/
def IsPaperQuantumAnticlique (V : Submodule ℂ (H →L[ℂ] H)) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] : Prop :=
  QuantumInfo.IsQuantumAnticlique V K ∧ (2 : Cardinal) ≤ Module.rank ℂ K
@[simp] theorem isPaperQuantumAnticlique_iff {V : Submodule ℂ (H →L[ℂ] H)} {K : Submodule ℂ H}
    [K.HasOrthogonalProjection] : IsPaperQuantumAnticlique V K ↔
      QuantumInfo.IsQuantumAnticlique V K ∧ (2 : Cardinal) ≤ Module.rank ℂ K := by rfl
/-- Any finite-dimensional bound `2 ≤ Module.finrank ℂ K` implies
`(2 : Cardinal) ≤ Module.rank ℂ K`. -/
theorem two_le_rank_of_two_le_finrank {K : Submodule ℂ H} (hdim : 2 ≤ Module.finrank ℂ K) :
    (2 : Cardinal) ≤ Module.rank ℂ K := by
  have hne : Module.finrank ℂ K ≠ 0 := by omega
  have hlt : Module.rank ℂ K < Cardinal.aleph0 := by
    by_contra hge
    rw [not_lt] at hge
    exact hne (Cardinal.toNat_eq_zero.2 (Or.inr hge))
  have hcast : ((Module.finrank ℂ K : ℕ) : Cardinal) = Module.rank ℂ K :=
    Cardinal.cast_toNat_of_lt_aleph0 hlt
  rw [← hcast]
  exact_mod_cast hdim
private lemma ne_bot_of_two_le_rank {K : Submodule ℂ H} (hdim : (2 : Cardinal) ≤ Module.rank ℂ K) :
    K ≠ ⊥ := fun hbot ↦ by
  rw [hbot, rank_bot] at hdim
  exact absurd hdim (not_le.mpr (by norm_num : (0 : Cardinal) < 2))
theorem IsPaperQuantumAnticlique.ne_bot {V : Submodule ℂ (H →L[ℂ] H)} {K : Submodule ℂ H}
    [K.HasOrthogonalProjection] (h : IsPaperQuantumAnticlique V K) : K ≠ ⊥ :=
  ne_bot_of_two_le_rank h.2
theorem isPaperQuantumAnticlique_iff_knillLaflamme {V : Submodule ℂ (H →L[ℂ] H)}
    (h1 : (1 : H →L[ℂ] H) ∈ V) {K : Submodule ℂ H} [K.HasOrthogonalProjection] :
    IsPaperQuantumAnticlique V K ↔ (2 : Cardinal) ≤ Module.rank ℂ K ∧
      ∀ A ∈ V, ∃ c : ℂ, K.starProjection ∘L A ∘L K.starProjection = c • K.starProjection :=
  ⟨fun h ↦ ⟨h.2, (QuantumInfo.isQuantumAnticlique_iff_exists_scalar h1 h.ne_bot).1 h.1⟩,
    fun ⟨hdim, hKL⟩ ↦ ⟨(QuantumInfo.isQuantumAnticlique_iff_exists_scalar h1
      (ne_bot_of_two_le_rank hdim)).2 hKL, hdim⟩⟩
theorem IsPaperQuantumAnticlique.mono {V W : Submodule ℂ (H →L[ℂ] H)} (hVW : V ≤ W)
    (h1 : (1 : H →L[ℂ] H) ∈ V) {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    (hW : IsPaperQuantumAnticlique W K) : IsPaperQuantumAnticlique V K := ⟨hW.1.mono hVW h1, hW.2⟩

private lemma forall_exists_scalar_wotClosure [CompleteSpace H] {S : Set (H →L[ℂ] H)}
    {K : Submodule ℂ H} [K.HasOrthogonalProjection] (hK : K ≠ ⊥)
    (hS : ∀ A ∈ S, ∃ c : ℂ, K.starProjection ∘L A ∘L K.starProjection = c • K.starProjection)
    {A : H →L[ℂ] H}
    (hA : ContinuousLinearMapWOT.ofCLM A ∈ closure (ContinuousLinearMapWOT.ofCLM '' S)) :
    ∃ c : ℂ, K.starProjection ∘L A ∘L K.starProjection = c • K.starProjection := by
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  let u : H := ((‖x₀‖⁻¹ : ℝ) : ℂ) • x₀
  have hu_proj : K.starProjection u = u :=
    Submodule.starProjection_eq_self_iff.2 (K.smul_mem _ hx₀)
  have hn : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx₀_ne)]
  have hu_inner : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hn]; simp
  let P (x y : H) (T : H →WOT[ℂ] H) : Prop :=
    ⟪K.starProjection x, T (K.starProjection y)⟫_ℂ = ⟪u, T u⟫_ℂ * ⟪x, K.starProjection y⟫_ℂ
  have hclosed : IsClosed { T : H →WOT[ℂ] H | ∀ x y, P x y T } := by
    rw [show { T : H →WOT[ℂ] H | ∀ x y, P x y T } = ⋂ x, ⋂ y, { T | P x y T } from
      by ext; simp]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_eq
      (ContinuousLinearMapWOT.continuous_inner_apply continuous_id _ _)
      ((ContinuousLinearMapWOT.continuous_inner_apply continuous_id u u).mul continuous_const)
  have hsub : ContinuousLinearMapWOT.ofCLM '' S ⊆ { T : H →WOT[ℂ] H | ∀ x y, P x y T } := by
    rintro _ ⟨B, hB, rfl⟩; obtain ⟨c, hc⟩ := hS B hB
    have hcu : ⟪u, B u⟫_ℂ = c := by
      have hs : ⟪u, K.starProjection (B u)⟫_ℂ = ⟪K.starProjection u, B u⟫_ℂ :=
        (Submodule.starProjection_isSymmetric K u (B u)).symm
      have h1 := congrArg (fun T : H →L[ℂ] H ↦ ⟪u, T u⟫_ℂ) hc
      simp only [ContinuousLinearMap.comp_apply, smul_apply, inner_smul_right, hu_proj] at h1
      rwa [hs, hu_proj, hu_inner, mul_one] at h1
    intro x y; have hxy := congrArg (fun T : H →L[ℂ] H ↦ ⟪x, T y⟫_ℂ) hc
    have hs : ⟪K.starProjection x, B (K.starProjection y)⟫_ℂ =
        ⟪x, K.starProjection (B (K.starProjection y))⟫_ℂ :=
      Submodule.starProjection_isSymmetric K x (B (K.starProjection y))
    change ⟪K.starProjection x, B (K.starProjection y)⟫_ℂ =
      ⟪u, B u⟫_ℂ * ⟪x, K.starProjection y⟫_ℂ
    rw [hs, hcu]; simpa [ContinuousLinearMap.comp_apply, inner_smul_right] using hxy
  refine ⟨⟪u, A u⟫_ℂ, ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_⟩
  have hs : ⟪x, K.starProjection (A (K.starProjection y))⟫_ℂ =
      ⟪K.starProjection x, A (K.starProjection y)⟫_ℂ :=
    (Submodule.starProjection_isSymmetric K x (A (K.starProjection y))).symm
  simp only [ContinuousLinearMap.comp_apply, smul_apply, inner_smul_right]
  rw [hs]; exact (closure_minimal hsub hclosed) hA x y

theorem IsPaperQuantumAnticlique.ultraweakClosure [CompleteSpace H] {V : Submodule ℂ (H →L[ℂ] H)}
    (h1 : (1 : H →L[ℂ] H) ∈ V) {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    (hV : IsPaperQuantumAnticlique V K) :
    IsPaperQuantumAnticlique (QuantumInfo.ultraweakClosureSubmodule V) K :=
  ⟨hV.1.ultraweakClosure h1 hV.ne_bot, hV.2⟩
theorem IsPaperQuantumAnticlique.wotClosure [CompleteSpace H] {V : Submodule ℂ (H →L[ℂ] H)}
    (h1 : (1 : H →L[ℂ] H) ∈ V) {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    (hV : IsPaperQuantumAnticlique V K) :
    IsPaperQuantumAnticlique (InnerProductSpace.wotClosureSubmodule V) K :=
  ⟨(QuantumInfo.isQuantumAnticlique_iff_exists_scalar
    (InnerProductSpace.le_wotClosureSubmodule V h1) hV.ne_bot).2
    fun _ hA ↦ forall_exists_scalar_wotClosure hV.ne_bot
      ((QuantumInfo.isQuantumAnticlique_iff_exists_scalar h1 hV.ne_bot).1 hV.1)
      (InnerProductSpace.mem_wotClosureSubmodule_iff.1 hA), hV.2⟩
theorem isPaperQuantumAnticlique_wotClosure_of_knillLaflamme [CompleteSpace H]
    {V : Submodule ℂ (H →L[ℂ] H)}
    (h1 : (1 : H →L[ℂ] H) ∈ InnerProductSpace.wotClosureSubmodule V)
    {K : Submodule ℂ H} [K.HasOrthogonalProjection] (hdim : (2 : Cardinal) ≤ Module.rank ℂ K)
    (hKL : ∀ A ∈ V, ∃ c : ℂ, K.starProjection ∘L A ∘L K.starProjection = c • K.starProjection) :
    IsPaperQuantumAnticlique (InnerProductSpace.wotClosureSubmodule V) K :=
  (isPaperQuantumAnticlique_iff_knillLaflamme h1).2 ⟨hdim, fun _ hA ↦
    forall_exists_scalar_wotClosure (ne_bot_of_two_le_rank hdim) hKL
      (InnerProductSpace.mem_wotClosureSubmodule_iff.1 hA)⟩
theorem isPaperQuantumAnticlique_ultraweakClosure_of_knillLaflamme [CompleteSpace H]
    {V : Submodule ℂ (H →L[ℂ] H)} (h1 : (1 : H →L[ℂ] H) ∈ QuantumInfo.ultraweakClosureSubmodule V)
    {K : Submodule ℂ H} [K.HasOrthogonalProjection] (hdim : (2 : Cardinal) ≤ Module.rank ℂ K)
    (hKL : ∀ A ∈ V, ∃ c : ℂ, K.starProjection ∘L A ∘L K.starProjection = c • K.starProjection) :
    IsPaperQuantumAnticlique (QuantumInfo.ultraweakClosureSubmodule V) K :=
  (isPaperQuantumAnticlique_iff_knillLaflamme h1).2 ⟨hdim, fun _ hA ↦
    forall_exists_scalar_wotClosure (ne_bot_of_two_le_rank hdim) hKL
      (InnerProductSpace.mem_wotClosureSubmodule_iff.1
        (InnerProductSpace.ultraweakClosureSubmodule_le_wotClosureSubmodule V hA))⟩
end PaperAnticliques

/-! ### Kraus Families, Orthogonal Resolutions, and Projection Measurements -/

section KrausAndMeasurements
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A family `V : κ → (H →L[ℂ] H)` is a Kraus family if `∑' k, (V k)† ∘L V k = 1` in WOT. -/
def IsKrausFamily {κ : Type v} (V : κ → (H →L[ℂ] H)) : Prop :=
  HasSum (fun k ↦ ContinuousLinearMapWOT.ofCLM ((V k)† ∘L V k)) 1
theorem isKrausFamily_def {κ : Type v} (V : κ → (H →L[ℂ] H)) :
    IsKrausFamily V = HasSum (fun k ↦ ContinuousLinearMapWOT.ofCLM ((V k)† ∘L V k)) 1 := by rfl
theorem isKrausFamily_iff_inner {κ : Type v} {V : κ → (H →L[ℂ] H)} :
    IsKrausFamily V ↔ ∀ x y : H, HasSum (fun k ↦ ⟪V k y, V k x⟫_ℂ) ⟪y, x⟫_ℂ := by
  rw [isKrausFamily_def, HasSum, ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
  refine forall₂_congr fun x y ↦ ?_
  have hsum : (fun s : Finset κ ↦ ⟪y, (∑ k ∈ s, ContinuousLinearMapWOT.ofCLM ((V k)† ∘L V k)) x⟫_ℂ)
      = fun s : Finset κ ↦ ∑ k ∈ s, ⟪V k y, V k x⟫_ℂ := by
    funext s; rw [ofCLM_wot_sum, ContinuousLinearMapWOT.ofCLM_apply, sum_apply, inner_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  simp [HasSum, hsum]
theorem isKrausFamily_iff_fintype {κ : Type v} [Fintype κ] {V : κ → (H →L[ℂ] H)} :
    IsKrausFamily V ↔ ∑ k, (V k)† ∘L V k = 1 := by
  rw [isKrausFamily_def]
  have hsum : HasSum (fun k ↦ ContinuousLinearMapWOT.ofCLM ((V k)† ∘L V k))
      (ContinuousLinearMapWOT.ofCLM (∑ k, (V k)† ∘L V k)) := by
    rw [← ofCLM_wot_sum]; exact hasSum_fintype _
  refine ⟨fun h ↦ ?_, fun h ↦ by rwa [h, ContinuousLinearMapWOT.ofCLM_one] at hsum⟩
  rw [← ContinuousLinearMapWOT.ofCLM_one] at h
  exact (ContinuousLinearMapWOT.ofCLM_injective (h.unique hsum)).symm
theorem IsKrausFamily.hasSum_norm_sq {κ : Type v} {V : κ → (H →L[ℂ] H)}
    (hV : IsKrausFamily V) (x : H) : HasSum (fun k ↦ ‖V k x‖ ^ 2) (‖x‖ ^ 2) := by
  have hcoe (v : H) : Complex.reCLM ⟪v, v⟫_ℂ = ‖v‖ ^ 2 := by
    simp [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K, sq, Complex.mul_re]
  rw [HasSum, ← hcoe x, show (fun s : Finset κ ↦ ∑ k ∈ s, ‖V k x‖ ^ 2) =
    Complex.reCLM ∘ fun s : Finset κ ↦ ∑ k ∈ s, ⟪V k x, V k x⟫_ℂ from
      funext fun s ↦ by simp only [Function.comp_def, map_sum, hcoe]]
  exact (Complex.reCLM.continuous.tendsto _).comp ((isKrausFamily_iff_inner.1 hV) x x)

private lemma kraus_summable_inner {κ : Type v} {V : κ → (H →L[ℂ] H)} (hV : IsKrausFamily V)
    (A : H →L[ℂ] H) (y x : H) : Summable (fun k ↦ ⟪V k y, A (V k x)⟫_ℂ) := by
  refine Summable.of_norm_bounded
    ((((hV.hasSum_norm_sq y).summable.add (hV.hasSum_norm_sq x).summable).div_const 2).mul_left ‖A‖)
    fun k ↦ (norm_inner_le_norm _ _).trans ?_
  calc ‖V k y‖ * ‖A (V k x)‖ ≤ ‖V k y‖ * (‖A‖ * ‖V k x‖) := by gcongr; exact A.le_opNorm _
    _ ≤ ‖A‖ * ((‖V k y‖ ^ 2 + ‖V k x‖ ^ 2) / 2) := by
        rw [mul_left_comm]; gcongr; linarith [two_mul_le_add_sq ‖V k y‖ ‖V k x‖]

private lemma kraus_norm_finset_sum_le {κ : Type v} {V : κ → (H →L[ℂ] H)} (hV : IsKrausFamily V)
    (A : H →L[ℂ] H) (s : Finset κ) (y x : H) :
    ‖∑ k ∈ s, ⟪V k y, A (V k x)⟫_ℂ‖ ≤ ‖A‖ * ‖y‖ * ‖x‖ := by
  have hsy := hV.hasSum_norm_sq y; have hsx := hV.hasSum_norm_sq x
  have hsum_le : ∑ k ∈ s, ‖V k y‖ * ‖V k x‖ ≤ ‖y‖ * ‖x‖ := le_of_sq_le_sq
    ((Finset.sum_mul_sq_le_sq_mul_sq s _ _).trans ((mul_le_mul
      ((hsy.summable.sum_le_tsum s fun _ _ ↦ sq_nonneg _).trans_eq hsy.tsum_eq)
      ((hsx.summable.sum_le_tsum s fun _ _ ↦ sq_nonneg _).trans_eq hsx.tsum_eq)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)))
    (mul_nonneg (norm_nonneg y) (norm_nonneg x))
  calc ‖∑ k ∈ s, ⟪V k y, A (V k x)⟫_ℂ‖ ≤ ∑ k ∈ s, ‖⟪V k y, A (V k x)⟫_ℂ‖ := norm_sum_le s _
    _ ≤ ∑ k ∈ s, ‖A‖ * (‖V k y‖ * ‖V k x‖) := Finset.sum_le_sum fun k _ ↦
        (norm_inner_le_norm _ _).trans <| by rw [mul_left_comm]; gcongr; exact A.le_opNorm _
    _ = ‖A‖ * ∑ k ∈ s, ‖V k y‖ * ‖V k x‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ ‖A‖ * ‖y‖ * ‖x‖ := by rw [mul_assoc]; gcongr

/-- Dual (Heisenberg-picture) Kraus channel `A ↦ ∑' k, (V k)† ∘L A ∘L V k`. -/
def krausDualChannel {κ : Type v} (V : κ → (H →L[ℂ] H)) (hV : IsKrausFamily V)
    (A : H →L[ℂ] H) : H →L[ℂ] H :=
  InnerProductSpace.continuousLinearMapOfBilin <| (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun x y ↦ star (∑' k, ⟪V k y, A (V k x)⟫_ℂ))
    (fun x₁ x₂ y ↦ by simp_rw [map_add, inner_add_right]; rw [(kraus_summable_inner hV A y x₁
      ).tsum_add (kraus_summable_inner hV A y x₂), star_add])
    (fun c x y ↦ by simp_rw [map_smul, inner_smul_right, ← smul_eq_mul]; rw [(kraus_summable_inner
      hV A y x).tsum_const_smul c, star_smul, starRingEnd_apply])
    (fun x y₁ y₂ ↦ by simp_rw [map_add, inner_add_left]; rw [(kraus_summable_inner hV A y₁ x
      ).tsum_add (kraus_summable_inner hV A y₂ x), star_add])
    (fun c x y ↦ by simp_rw [map_smul, inner_smul_left, ← smul_eq_mul, starRingEnd_apply]; rw
      [(kraus_summable_inner hV A y x).tsum_const_smul (star c), star_smul, star_star]; simp)
  ).mkContinuous₂ ‖A‖ fun x y ↦ by
    simp only [LinearMap.mk₂'ₛₗ_apply, norm_star]; rw [mul_right_comm]
    exact le_of_tendsto (kraus_summable_inner hV A y x).hasSum.norm
      (Eventually.of_forall fun s ↦ kraus_norm_finset_sum_le hV A s y x)

@[simp, grind =] theorem inner_krausDualChannel {κ : Type v} (V : κ → (H →L[ℂ] H))
    (hV : IsKrausFamily V) (A : H →L[ℂ] H) (y x : H) :
    ⟪y, krausDualChannel V hV A x⟫_ℂ = ∑' k, ⟪V k y, A (V k x)⟫_ℂ := by
  rw [← inner_conj_symm]
  simp [krausDualChannel, InnerProductSpace.continuousLinearMapOfBilin_apply]

theorem hasSum_wot_krausDualChannel {κ : Type v} (V : κ → (H →L[ℂ] H)) (hV : IsKrausFamily V)
    (A : H →L[ℂ] H) : HasSum (fun k ↦ ContinuousLinearMapWOT.ofCLM ((V k)† ∘L A ∘L V k))
      (ContinuousLinearMapWOT.ofCLM (krausDualChannel V hV A)) := by
  rw [HasSum, ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]; intro x y
  have hsum : (fun s : Finset κ ↦
        ⟪y, (∑ k ∈ s, ContinuousLinearMapWOT.ofCLM ((V k)† ∘L A ∘L V k)) x⟫_ℂ) =
      fun s : Finset κ ↦ ∑ k ∈ s, ⟪V k y, A (V k x)⟫_ℂ := by
    funext s; rw [ofCLM_wot_sum, ContinuousLinearMapWOT.ofCLM_apply, sum_apply, inner_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [ContinuousLinearMap.adjoint_inner_right]
  rw [hsum, ContinuousLinearMapWOT.ofCLM_apply, inner_krausDualChannel]
  exact (kraus_summable_inner hV A y x).hasSum

/-- Finite Schrödinger-picture Kraus channel `ρ ↦ ∑ k, V k ∘L ρ ∘L (V k)†`. -/
def finKrausChannel {κ : Type v} [Fintype κ] (V : κ → (H →L[ℂ] H)) (ρ : H →L[ℂ] H) :
    H →L[ℂ] H := ∑ k, V k ∘L ρ ∘L (V k)†
@[simp] theorem finKrausChannel_apply {κ : Type v} [Fintype κ] (V : κ → (H →L[ℂ] H))
    (ρ : H →L[ℂ] H) (x : H) : finKrausChannel V ρ x = ∑ k, V k (ρ (((V k)†) x)) := by
  simp [finKrausChannel, sum_apply]

/-- The algebraic Kraus operator span `span_ℂ { (V k)† ∘L V j | k j : κ }`. -/
def krausSpan {κ : Type v} (V : κ → (H →L[ℂ] H)) : Submodule ℂ (H →L[ℂ] H) :=
  Submodule.span ℂ { T : H →L[ℂ] H | ∃ k j : κ, T = (V k)† ∘L V j }
theorem krausSpan_def {κ : Type v} (V : κ → (H →L[ℂ] H)) :
    krausSpan V = Submodule.span ℂ { T : H →L[ℂ] H | ∃ k j : κ, T = (V k)† ∘L V j } := by rfl

/-- Ultraweak closure of `krausSpan V`. -/
def krausUltraweakGraph {κ : Type v} (V : κ → (H →L[ℂ] H)) : Submodule ℂ (H →L[ℂ] H) :=
  QuantumInfo.ultraweakClosureSubmodule (krausSpan V)
theorem krausUltraweakGraph_def {κ : Type v} (V : κ → (H →L[ℂ] H)) :
    krausUltraweakGraph V = QuantumInfo.ultraweakClosureSubmodule (krausSpan V) := by rfl

/-- WOT closure of `krausSpan V`. -/
def krausWOTGraph {κ : Type v} (V : κ → (H →L[ℂ] H)) : Submodule ℂ (H →L[ℂ] H) :=
  InnerProductSpace.wotClosureSubmodule (krausSpan V)
theorem krausWOTGraph_def {κ : Type v} (V : κ → (H →L[ℂ] H)) :
    krausWOTGraph V = InnerProductSpace.wotClosureSubmodule (krausSpan V) := by rfl

theorem star_mem_krausSpan {κ : Type v} (V : κ → (H →L[ℂ] H)) {A : H →L[ℂ] H}
    (hA : A ∈ krausSpan V) : star A ∈ krausSpan V := by
  rw [krausSpan_def] at hA ⊢
  induction hA using Submodule.span_induction with
  | mem _ hx => obtain ⟨k, j, rfl⟩ := hx; rw [ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
                exact Submodule.subset_span ⟨j, k, rfl⟩
  | zero => simp
  | add _ _ _ _ hx hy => rw [star_add]; exact add_mem hx hy
  | smul c _ _ hx => rw [star_smul]; exact Submodule.smul_mem _ (star c) hx

private lemma one_mem_krausUltraweakGraph {κ : Type v} {V : κ → (H →L[ℂ] H)}
    (hV : IsKrausFamily V) : (1 : H →L[ℂ] H) ∈ krausUltraweakGraph V := by
  rw [krausUltraweakGraph_def, QuantumInfo.mem_ultraweakClosureSubmodule_iff]
  let f : Finset κ → H →L[ℂ] H := fun s ↦ ∑ k ∈ s, (V k)† ∘L V k
  have hf_norm (s : Finset κ) : ‖f s‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_; rw [one_mul]
    by_cases hx0 : f s x = 0; · simp [hx0]
    have hcomp : ⟪f s x, f s x⟫_ℂ = ∑ k ∈ s, ⟪V k (f s x), (1 : H →L[ℂ] H) (V k x)⟫_ℂ := by
      simp only [f, sum_apply, inner_sum, one_apply_eq_self]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    have h1 : ‖(1 : H →L[ℂ] H)‖ * ‖f s x‖ * ‖x‖ ≤ ‖f s x‖ * ‖x‖ := by
      calc ‖(1 : H →L[ℂ] H)‖ * ‖f s x‖ * ‖x‖ ≤ 1 * ‖f s x‖ * ‖x‖ := by
              gcongr; exact ContinuousLinearMap.norm_id_le
        _ = ‖f s x‖ * ‖x‖ := by rw [one_mul]
    have h := (kraus_norm_finset_sum_le hV 1 s (f s x) x).trans h1
    rw [← hcomp, inner_self_eq_norm_sq_to_K] at h
    have hpos := norm_pos_iff.mpr hx0
    nlinarith [show ‖f s x‖ ^ 2 ≤ ‖f s x‖ * ‖x‖ by simpa using h]
  have hwot : Tendsto (fun s ↦ ContinuousLinearMapWOT.ofCLM (f s)) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM (1 : H →L[ℂ] H))) := by
    rw [show (fun s : Finset κ ↦ ContinuousLinearMapWOT.ofCLM (f s)) =
      fun s : Finset κ ↦ ∑ k ∈ s, ContinuousLinearMapWOT.ofCLM ((V k)† ∘L V k) from
      funext fun s ↦ (ofCLM_wot_sum s _).symm, ContinuousLinearMapWOT.ofCLM_one]; exact hV
  exact mem_closure_of_tendsto
    ((TauCeti.ContinuousLinearMapUltraweak.tendsto_iff_tendsto_toWOT_of_eventually_norm_le
      (f := fun s ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM (f s))
      (A := TauCeti.ContinuousLinearMapUltraweak.ofCLM 1) (C := 1)
      (Eventually.of_forall hf_norm)).2 hwot)
    (Eventually.of_forall fun s ↦
      ⟨f s, Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span ⟨k, k, rfl⟩, rfl⟩)

theorem isOperatorSystem_krausUltraweakGraph {κ : Type v} {V : κ → (H →L[ℂ] H)}
    (hV : IsKrausFamily V) : (krausUltraweakGraph V).IsOperatorSystem :=
  (Submodule.isOperatorSystem_iff _).2 ⟨one_mem_krausUltraweakGraph hV,
    fun _ hA ↦ star_mem_ultraweakClosureSubmodule (fun _ hB ↦ star_mem_krausSpan V hB) hA⟩
theorem isOperatorSystem_krausWOTGraph {κ : Type v} {V : κ → (H →L[ℂ] H)}
    (hV : IsKrausFamily V) : (krausWOTGraph V).IsOperatorSystem :=
  (Submodule.isOperatorSystem_iff _).2
    ⟨InnerProductSpace.ultraweakClosureSubmodule_le_wotClosureSubmodule _
        (one_mem_krausUltraweakGraph hV),
      fun _ hA ↦ star_mem_wotClosureSubmodule (fun _ hB ↦ star_mem_krausSpan V hB) hA⟩

/-- An orthogonal resolution of the identity: pairwise orthogonal self-adjoint projections summing
to `1` in WOT. -/
structure IsOrthogonalResolution {κ : Type v} (P : κ → (H →L[ℂ] H)) : Prop where
  /-- Each `P k` is idempotent. -/
  idem : ∀ k, P k ∘L P k = P k
  /-- Each `P k` is self-adjoint. -/
  selfAdjoint : ∀ k, IsSelfAdjoint (P k)
  /-- Distinct projections are orthogonal. -/
  ortho : ∀ ⦃k j⦄, k ≠ j → P k ∘L P j = 0
  /-- The projections sum to `1` in WOT. -/
  hasSum_one : HasSum (fun k ↦ ContinuousLinearMapWOT.ofCLM (P k)) 1

theorem IsOrthogonalResolution.isKrausFamily {κ : Type v} {P : κ → (H →L[ℂ] H)}
    (hP : IsOrthogonalResolution P) : IsKrausFamily P := by
  have hterm (k : κ) : (P k)† ∘L P k = P k := by
    rw [← ContinuousLinearMap.star_eq_adjoint, (hP.selfAdjoint k).star_eq, hP.idem k]
  rw [isKrausFamily_def]; simpa [hterm] using hP.hasSum_one

theorem krausSpan_eq_span_range_of_isOrthogonalResolution {κ : Type v} {P : κ → (H →L[ℂ] H)}
    (hP : IsOrthogonalResolution P) : krausSpan P = Submodule.span ℂ (Set.range P) := by
  have hdiag (k : κ) : (P k)† ∘L P k = P k := by
    rw [← ContinuousLinearMap.star_eq_adjoint, (hP.selfAdjoint k).star_eq, hP.idem k]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨k, j, rfl⟩; by_cases h : k = j
    · subst h; rw [hdiag k]; exact Submodule.subset_span ⟨k, rfl⟩
    · rw [← ContinuousLinearMap.star_eq_adjoint, (hP.selfAdjoint k).star_eq, hP.ortho h]
      exact zero_mem _
  · rintro _ ⟨k, rfl⟩; rw [← hdiag k]; exact Submodule.subset_span ⟨k, k, rfl⟩

theorem krausWOTGraph_eq_of_isOrthogonalResolution {κ : Type v} {P : κ → (H →L[ℂ] H)}
    (hP : IsOrthogonalResolution P) :
    krausWOTGraph P = InnerProductSpace.wotClosureSubmodule (Submodule.span ℂ (Set.range P)) := by
  rw [krausWOTGraph_def, krausSpan_eq_span_range_of_isOrthogonalResolution hP]
theorem krausUltraweakGraph_eq_of_isOrthogonalResolution {κ : Type v} {P : κ → (H →L[ℂ] H)}
    (hP : IsOrthogonalResolution P) : krausUltraweakGraph P =
      QuantumInfo.ultraweakClosureSubmodule (Submodule.span ℂ (Set.range P)) := by
  rw [krausUltraweakGraph_def, krausSpan_eq_span_range_of_isOrthogonalResolution hP]

/-- Projection-measurement channel `Φ_P(ρ) = ∑' k, P k ∘L ρ ∘L P k`. -/
def projMeasurement {κ : Type v} (P : κ → (H →L[ℂ] H)) (hP : IsOrthogonalResolution P)
    (ρ : H →L[ℂ] H) : H →L[ℂ] H := krausDualChannel P hP.isKrausFamily ρ
theorem projMeasurement_def {κ : Type v} (P : κ → (H →L[ℂ] H)) (hP : IsOrthogonalResolution P)
    (ρ : H →L[ℂ] H) : projMeasurement P hP ρ = krausDualChannel P hP.isKrausFamily ρ := by rfl
theorem hasSum_wot_projMeasurement {κ : Type v} (P : κ → (H →L[ℂ] H))
    (hP : IsOrthogonalResolution P) (ρ : H →L[ℂ] H) :
    HasSum (fun k ↦ ContinuousLinearMapWOT.ofCLM (P k ∘L ρ ∘L P k))
      (ContinuousLinearMapWOT.ofCLM (projMeasurement P hP ρ)) := by
  have hterm (k : κ) : (P k)† ∘L ρ ∘L P k = P k ∘L ρ ∘L P k := by
    rw [← ContinuousLinearMap.star_eq_adjoint, (hP.selfAdjoint k).star_eq]
  simpa [projMeasurement, hterm] using hasSum_wot_krausDualChannel P hP.isKrausFamily ρ
theorem projMeasurement_eq_sum {κ : Type v} [Fintype κ] (P : κ → (H →L[ℂ] H))
    (hP : IsOrthogonalResolution P) (ρ : H →L[ℂ] H) :
    projMeasurement P hP ρ = ∑ k, P k ∘L ρ ∘L P k := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  rw [projMeasurement_def, inner_krausDualChannel, tsum_fintype]; simp only [sum_apply, inner_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      (hP.selfAdjoint k).star_eq]

/-- Time-evolved orthogonal projection `U t ∘L P k ∘L (U t)†`. -/
def evolvedProj {κ : Type v} (U : ℝ → (H →L[ℂ] H)) (P : κ → (H →L[ℂ] H)) (t : ℝ) (k : κ) :
    H →L[ℂ] H := U t ∘L P k ∘L (U t)†
theorem evolvedProj_def {κ : Type v} (U : ℝ → (H →L[ℂ] H)) (P : κ → (H →L[ℂ] H))
    (t : ℝ) (k : κ) : evolvedProj U P t k = U t ∘L P k ∘L (U t)† := by rfl
@[simp] theorem evolvedProj_apply {κ : Type v} (U : ℝ → (H →L[ℂ] H)) (P : κ → (H →L[ℂ] H))
    (t : ℝ) (k : κ) (x : H) : evolvedProj U P t k x = U t (P k (((U t)†) x)) := by rfl

theorem isOrthogonalResolution_evolvedProj {κ : Type v} {U : ℝ → (H →L[ℂ] H)}
    (hU : ∀ t, U t ∈ unitary (H →L[ℂ] H)) {P : κ → (H →L[ℂ] H)} (hP : IsOrthogonalResolution P)
    (t : ℝ) : IsOrthogonalResolution (evolvedProj U P t) := by
  have hL : (U t)† * U t = 1 := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact (Unitary.mem_iff.1 (hU t)).1
  have hR : U t ∘L (U t)† = 1 := by
    rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint]
    exact (Unitary.mem_iff.1 (hU t)).2
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k j hkj ↦ ?_, ?_⟩
  · simp only [evolvedProj, ← ContinuousLinearMap.mul_def, mul_assoc]
    rw [← mul_assoc ((U t)†), hL, one_mul, ← mul_assoc (P k),
      ContinuousLinearMap.mul_def (P k), hP.idem k]
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, evolvedProj,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      (hP.selfAdjoint k).star_eq, ContinuousLinearMap.comp_assoc]
  · simp only [evolvedProj, ← ContinuousLinearMap.mul_def, mul_assoc]
    rw [← mul_assoc ((U t)†), hL, one_mul, ← mul_assoc (P k),
      ContinuousLinearMap.mul_def (P k), hP.ortho hkj, zero_mul, mul_zero]
  · rw [HasSum, ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]; intro x y
    have hsumP := hP.hasSum_one
    rw [HasSum, ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto] at hsumP
    have hcoe : (fun s : Finset κ ↦ ⟪y, (∑ k ∈ s, ContinuousLinearMapWOT.ofCLM
          (evolvedProj U P t k)) x⟫_ℂ) = fun s : Finset κ ↦
        ⟪((U t)†) y, (∑ k ∈ s, ContinuousLinearMapWOT.ofCLM (P k)) (((U t)†) x)⟫_ℂ := by
      funext s; rw [ofCLM_wot_sum, ofCLM_wot_sum, ContinuousLinearMapWOT.ofCLM_apply,
        ContinuousLinearMapWOT.ofCLM_apply, sum_apply, sum_apply, inner_sum, inner_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp [evolvedProj_apply, ← ContinuousLinearMap.adjoint_inner_left]
    have h1 : ⟪((U t)†) y, (1 : H →WOT[ℂ] H) (((U t)†) x)⟫_ℂ = ⟪y, (1 : H →WOT[ℂ] H) x⟫_ℂ := by
      rw [ContinuousLinearMapWOT.one_apply, ContinuousLinearMapWOT.one_apply,
        ContinuousLinearMap.adjoint_inner_left]
      simpa using congrArg (fun T : H →L[ℂ] H ↦ ⟪y, T x⟫_ℂ) hR
    rw [hcoe, ← h1]; exact hsumP (((U t)†) x) (((U t)†) y)

/-- Time-evolved projection-measurement channel `Φ^t(ρ) = ∑' k, U_t P_k U_t† ρ U_t P_k U_t†`. -/
def evolvedProjMeasurement {κ : Type v} (U : ℝ → (H →L[ℂ] H)) (P : κ → (H →L[ℂ] H))
    (hU : ∀ t, U t ∈ unitary (H →L[ℂ] H)) (hP : IsOrthogonalResolution P) (t : ℝ)
    (ρ : H →L[ℂ] H) : H →L[ℂ] H :=
  projMeasurement (evolvedProj U P t) (isOrthogonalResolution_evolvedProj hU hP t) ρ
theorem evolvedProjMeasurement_def {κ : Type v} (U : ℝ → (H →L[ℂ] H)) (P : κ → (H →L[ℂ] H))
    (hU : ∀ t, U t ∈ unitary (H →L[ℂ] H)) (hP : IsOrthogonalResolution P) (t : ℝ)
    (ρ : H →L[ℂ] H) : evolvedProjMeasurement U P hU hP t ρ =
      projMeasurement (evolvedProj U P t) (isOrthogonalResolution_evolvedProj hU hP t) ρ := by rfl
theorem hasSum_wot_evolvedProjMeasurement {κ : Type v} (U : ℝ → (H →L[ℂ] H))
    (P : κ → (H →L[ℂ] H)) (hU : ∀ t, U t ∈ unitary (H →L[ℂ] H)) (hP : IsOrthogonalResolution P)
    (t : ℝ) (ρ : H →L[ℂ] H) : HasSum (fun k ↦ ContinuousLinearMapWOT.ofCLM
        (evolvedProj U P t k ∘L ρ ∘L evolvedProj U P t k))
      (ContinuousLinearMapWOT.ofCLM (evolvedProjMeasurement U P hU hP t ρ)) :=
  hasSum_wot_projMeasurement _ (isOrthogonalResolution_evolvedProj hU hP t) ρ
theorem evolvedProjMeasurement_eq_sum {κ : Type v} [Fintype κ] (U : ℝ → (H →L[ℂ] H))
    (P : κ → (H →L[ℂ] H)) (hU : ∀ t, U t ∈ unitary (H →L[ℂ] H)) (hP : IsOrthogonalResolution P)
    (t : ℝ) (ρ : H →L[ℂ] H) : evolvedProjMeasurement U P hU hP t ρ =
      ∑ k, evolvedProj U P t k ∘L ρ ∘L evolvedProj U P t k :=
  projMeasurement_eq_sum _ (isOrthogonalResolution_evolvedProj hU hP t) ρ
end KrausAndMeasurements

/-! ### Unitary-Orbit Operator Spaces -/

section UnitaryOrbits
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Algebraic `ℂ`-span of unitary orbits `U t ∘L P a ∘L (U t)†`. -/
def unitaryOrbitSpan {α : Type v} (U : ℝ → (H →L[ℂ] H)) (P : α → (H →L[ℂ] H)) :
    Submodule ℂ (H →L[ℂ] H) :=
  Submodule.span ℂ { T : H →L[ℂ] H | ∃ (t : ℝ) (a : α), T = U t ∘L P a ∘L (U t)† }
theorem unitaryOrbitSpan_def {α : Type v} (U : ℝ → (H →L[ℂ] H)) (P : α → (H →L[ℂ] H)) :
    unitaryOrbitSpan U P =
      Submodule.span ℂ { T : H →L[ℂ] H | ∃ (t : ℝ) (a : α), T = U t ∘L P a ∘L (U t)† } := by rfl
theorem mem_unitaryOrbitSpan {α : Type v} (U : ℝ → (H →L[ℂ] H)) (P : α → (H →L[ℂ] H))
    (t : ℝ) (a : α) : U t ∘L P a ∘L (U t)† ∈ unitaryOrbitSpan U P :=
  Submodule.subset_span ⟨t, a, rfl⟩

/-- Ultraweak closure of the unitary-orbit span `unitaryOrbitSpan U P`. -/
def unitaryOrbitUltraweakGraph {α : Type v} (U : ℝ → (H →L[ℂ] H)) (P : α → (H →L[ℂ] H)) :
    Submodule ℂ (H →L[ℂ] H) := QuantumInfo.ultraweakClosureSubmodule (unitaryOrbitSpan U P)
theorem unitaryOrbitUltraweakGraph_def {α : Type v} (U : ℝ → (H →L[ℂ] H))
    (P : α → (H →L[ℂ] H)) : unitaryOrbitUltraweakGraph U P =
      QuantumInfo.ultraweakClosureSubmodule (unitaryOrbitSpan U P) := by rfl

/-- Weak operator topology (WOT) closure of the unitary-orbit span `unitaryOrbitSpan U P`. -/
def unitaryOrbitWOTGraph {α : Type v} (U : ℝ → (H →L[ℂ] H)) (P : α → (H →L[ℂ] H)) :
    Submodule ℂ (H →L[ℂ] H) := InnerProductSpace.wotClosureSubmodule (unitaryOrbitSpan U P)
theorem unitaryOrbitWOTGraph_def {α : Type v} (U : ℝ → (H →L[ℂ] H)) (P : α → (H →L[ℂ] H)) :
    unitaryOrbitWOTGraph U P =
      InnerProductSpace.wotClosureSubmodule (unitaryOrbitSpan U P) := by rfl

theorem star_mem_unitaryOrbitSpan {α : Type v} (U : ℝ → (H →L[ℂ] H)) {P : α → (H →L[ℂ] H)}
    (hP : ∀ a, IsSelfAdjoint (P a)) {A : H →L[ℂ] H} (hA : A ∈ unitaryOrbitSpan U P) :
    star A ∈ unitaryOrbitSpan U P := by
  rw [unitaryOrbitSpan_def] at hA ⊢
  induction hA using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨t, a, rfl⟩ := hx
    rw [show star (U t ∘L P a ∘L (U t)†) = U t ∘L P a ∘L (U t)† by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
        ← ContinuousLinearMap.star_eq_adjoint, (hP a).star_eq, ContinuousLinearMap.comp_assoc]]
    exact Submodule.subset_span ⟨t, a, rfl⟩
  | zero => simp
  | add _ _ _ _ hx hy => rw [star_add]; exact add_mem hx hy
  | smul c _ _ hx => rw [star_smul]; exact Submodule.smul_mem _ (star c) hx
theorem star_mem_unitaryOrbitUltraweakGraph {α : Type v} (U : ℝ → (H →L[ℂ] H))
    {P : α → (H →L[ℂ] H)} (hP : ∀ a, IsSelfAdjoint (P a)) {A : H →L[ℂ] H}
    (hA : A ∈ unitaryOrbitUltraweakGraph U P) : star A ∈ unitaryOrbitUltraweakGraph U P :=
  star_mem_ultraweakClosureSubmodule (fun _ hB ↦ star_mem_unitaryOrbitSpan U hP hB) hA
theorem star_mem_unitaryOrbitWOTGraph {α : Type v} (U : ℝ → (H →L[ℂ] H))
    {P : α → (H →L[ℂ] H)} (hP : ∀ a, IsSelfAdjoint (P a)) {A : H →L[ℂ] H}
    (hA : A ∈ unitaryOrbitWOTGraph U P) : star A ∈ unitaryOrbitWOTGraph U P :=
  star_mem_wotClosureSubmodule (fun _ hB ↦ star_mem_unitaryOrbitSpan U hP hB) hA
theorem isOperatorSystem_unitaryOrbitUltraweakGraph_iff_one_mem {α : Type v}
    (U : ℝ → (H →L[ℂ] H)) {P : α → (H →L[ℂ] H)} (hP : ∀ a, IsSelfAdjoint (P a)) :
    (unitaryOrbitUltraweakGraph U P).IsOperatorSystem ↔
      (1 : H →L[ℂ] H) ∈ unitaryOrbitUltraweakGraph U P :=
  (Submodule.isOperatorSystem_iff _).trans
    ⟨fun h ↦ h.1, fun h1 ↦ ⟨h1, fun _ hA ↦ star_mem_unitaryOrbitUltraweakGraph U hP hA⟩⟩
theorem isOperatorSystem_unitaryOrbitWOTGraph_iff_one_mem {α : Type v} (U : ℝ → (H →L[ℂ] H))
    {P : α → (H →L[ℂ] H)} (hP : ∀ a, IsSelfAdjoint (P a)) :
    (unitaryOrbitWOTGraph U P).IsOperatorSystem ↔ (1 : H →L[ℂ] H) ∈ unitaryOrbitWOTGraph U P :=
  (Submodule.isOperatorSystem_iff _).trans
    ⟨fun h ↦ h.1, fun h1 ↦ ⟨h1, fun _ hA ↦ star_mem_unitaryOrbitWOTGraph U hP hA⟩⟩

private lemma krausSpan_evolvedProj_le_unitaryOrbitSpan {κ : Type v} (U : ℝ → (H →L[ℂ] H))
    (hU : ∀ t, U t ∈ unitary (H →L[ℂ] H)) {P : κ → (H →L[ℂ] H)} (hP : IsOrthogonalResolution P)
    (t : ℝ) : krausSpan (evolvedProj U P t) ≤ unitaryOrbitSpan U P := by
  rw [krausSpan_eq_span_range_of_isOrthogonalResolution
    (isOrthogonalResolution_evolvedProj hU hP t)]
  exact Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact mem_unitaryOrbitSpan U P t k)

theorem isOperatorSystem_unitaryOrbitWOTGraph_of_isOrthogonalResolution {κ : Type v}
    (U : ℝ → (H →L[ℂ] H)) (hU : ∀ t, U t ∈ unitary (H →L[ℂ] H)) {P : κ → (H →L[ℂ] H)}
    (hP : IsOrthogonalResolution P) : (unitaryOrbitWOTGraph U P).IsOperatorSystem :=
  (isOperatorSystem_unitaryOrbitWOTGraph_iff_one_mem U hP.selfAdjoint).2
    (wotClosureSubmodule_mono (krausSpan_evolvedProj_le_unitaryOrbitSpan U hU hP 0)
      (isOperatorSystem_krausWOTGraph
        (isOrthogonalResolution_evolvedProj hU hP 0).isKrausFamily).one_mem)
theorem isOperatorSystem_unitaryOrbitUltraweakGraph_of_isOrthogonalResolution {κ : Type v}
    (U : ℝ → (H →L[ℂ] H)) (hU : ∀ t, U t ∈ unitary (H →L[ℂ] H)) {P : κ → (H →L[ℂ] H)}
    (hP : IsOrthogonalResolution P) : (unitaryOrbitUltraweakGraph U P).IsOperatorSystem :=
  (isOperatorSystem_unitaryOrbitUltraweakGraph_iff_one_mem U hP.selfAdjoint).2
    (ultraweakClosureSubmodule_mono (krausSpan_evolvedProj_le_unitaryOrbitSpan U hU hP 0)
      (isOperatorSystem_krausUltraweakGraph
        (isOrthogonalResolution_evolvedProj hU hP 0).isKrausFamily).one_mem)

private lemma knillLaflamme_unitaryOrbitSpan_iff {α : Type v} {U : ℝ → (H →L[ℂ] H)}
    {P : α → (H →L[ℂ] H)} {K : Submodule ℂ H} [K.HasOrthogonalProjection] :
    (∀ A ∈ unitaryOrbitSpan U P,
        ∃ c : ℂ, K.starProjection ∘L A ∘L K.starProjection = c • K.starProjection) ↔
      ∀ (t : ℝ) (a : α),
        ∃ c : ℂ, K.starProjection ∘L (U t ∘L P a ∘L (U t)†) ∘L K.starProjection =
          c • K.starProjection := by
  refine ⟨fun h t a ↦ h _ (mem_unitaryOrbitSpan U P t a), fun h A hA ↦ ?_⟩
  rw [unitaryOrbitSpan_def] at hA
  induction hA using Submodule.span_induction with
  | mem _ hx => obtain ⟨t, a, rfl⟩ := hx; exact h t a
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ hx hy => obtain ⟨cx, hcx⟩ := hx; obtain ⟨cy, hcy⟩ := hy; exact ⟨cx + cy, by
      simp [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, hcx, hcy, add_smul]⟩
  | smul c _ _ hx => obtain ⟨cx, hcx⟩ := hx; exact ⟨c * cx, by
      simp [ContinuousLinearMap.smul_comp, hcx, mul_smul]⟩

theorem isPaperQuantumAnticlique_unitaryOrbitWOTGraph_iff {α : Type v} (U : ℝ → (H →L[ℂ] H))
    (P : α → (H →L[ℂ] H)) (h1 : (1 : H →L[ℂ] H) ∈ unitaryOrbitWOTGraph U P)
    {K : Submodule ℂ H} [K.HasOrthogonalProjection] :
    IsPaperQuantumAnticlique (unitaryOrbitWOTGraph U P) K ↔
      (2 : Cardinal) ≤ Module.rank ℂ K ∧ ∀ (t : ℝ) (a : α),
        ∃ c : ℂ, K.starProjection ∘L (U t ∘L P a ∘L (U t)†) ∘L K.starProjection =
          c • K.starProjection :=
  ⟨fun h ↦ ⟨h.2, fun t a ↦ ((isPaperQuantumAnticlique_iff_knillLaflamme h1).1 h).2 _
      (InnerProductSpace.le_wotClosureSubmodule _ (mem_unitaryOrbitSpan U P t a))⟩,
    fun ⟨hdim, hgen⟩ ↦ isPaperQuantumAnticlique_wotClosure_of_knillLaflamme h1 hdim
      (knillLaflamme_unitaryOrbitSpan_iff.2 hgen)⟩
theorem isPaperQuantumAnticlique_unitaryOrbitUltraweakGraph_iff {α : Type v}
    (U : ℝ → (H →L[ℂ] H)) (P : α → (H →L[ℂ] H))
    (h1 : (1 : H →L[ℂ] H) ∈ unitaryOrbitUltraweakGraph U P)
    {K : Submodule ℂ H} [K.HasOrthogonalProjection] :
    IsPaperQuantumAnticlique (unitaryOrbitUltraweakGraph U P) K ↔
      (2 : Cardinal) ≤ Module.rank ℂ K ∧ ∀ (t : ℝ) (a : α),
        ∃ c : ℂ, K.starProjection ∘L (U t ∘L P a ∘L (U t)†) ∘L K.starProjection =
          c • K.starProjection :=
  ⟨fun h ↦ ⟨h.2, fun t a ↦ ((isPaperQuantumAnticlique_iff_knillLaflamme h1).1 h).2 _
      (QuantumInfo.le_ultraweakClosureSubmodule _ (mem_unitaryOrbitSpan U P t a))⟩,
    fun ⟨hdim, hgen⟩ ↦ isPaperQuantumAnticlique_ultraweakClosure_of_knillLaflamme h1 hdim
      (knillLaflamme_unitaryOrbitSpan_iff.2 hgen)⟩
theorem isPaperQuantumAnticlique_evolvedProjMeasurement_iff {κ : Type v}
    (U : ℝ → (H →L[ℂ] H)) (hU : ∀ t, U t ∈ unitary (H →L[ℂ] H)) {P : κ → (H →L[ℂ] H)}
    (hP : IsOrthogonalResolution P) {K : Submodule ℂ H} [K.HasOrthogonalProjection] :
    IsPaperQuantumAnticlique (unitaryOrbitWOTGraph U P) K ↔
      ∀ t : ℝ, IsPaperQuantumAnticlique (krausWOTGraph (evolvedProj U P t)) K := by
  have h1all := (isOperatorSystem_unitaryOrbitWOTGraph_of_isOrthogonalResolution U hU hP).one_mem
  have h1t (t : ℝ) := (isOperatorSystem_krausWOTGraph
    (isOrthogonalResolution_evolvedProj hU hP t).isKrausFamily).one_mem
  refine ⟨fun h t ↦ h.mono (wotClosureSubmodule_mono
      (krausSpan_evolvedProj_le_unitaryOrbitSpan U hU hP t)) (h1t t), fun hall ↦ ?_⟩
  rw [isPaperQuantumAnticlique_unitaryOrbitWOTGraph_iff U P h1all]
  refine ⟨(hall 0).2, fun t k ↦ ?_⟩
  have hmem : evolvedProj U P t k ∈ krausWOTGraph (evolvedProj U P t) := by
    rw [krausWOTGraph_eq_of_isOrthogonalResolution (isOrthogonalResolution_evolvedProj hU hP t)]
    exact InnerProductSpace.le_wotClosureSubmodule _ (Submodule.subset_span ⟨k, rfl⟩)
  exact ((isPaperQuantumAnticlique_iff_knillLaflamme (h1t t)).1 (hall t)).2 _ hmem
end UnitaryOrbits

/-! ### Non-Degenerate Finite-Dimensional Witness -/

section Witness
open InnerProductSpace (rankOne rankOne_apply)

private abbrev WitnessH : Type := EuclideanSpace ℂ (Fin 4)
private def wBasis (i : Fin 4) : WitnessH := EuclideanSpace.basisFun (Fin 4) ℂ i
private lemma wBasis_norm (i : Fin 4) : ‖wBasis i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 4) ℂ).orthonormal.1 i
private lemma wBasis_inner (i j : Fin 4) : ⟪wBasis i, wBasis j⟫_ℂ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin 4) ℂ).orthonormal i j
private lemma wBasis_sum : ∑ i : Fin 4, rankOne ℂ (wBasis i) (wBasis i) = 1 :=
  (EuclideanSpace.basisFun (Fin 4) ℂ).sum_rankOne_eq_id
private lemma wBasis_ext {A B : WitnessH →L[ℂ] WitnessH}
    (h : ∀ i : Fin 4, A (wBasis i) = B (wBasis i)) : A = B := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hx : x = ∑ i : Fin 4, ⟪wBasis i, x⟫_ℂ • wBasis i := by
    simpa [sum_apply, rankOne_apply] using (DFunLike.congr_fun wBasis_sum x).symm
  rw [hx, map_sum, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp only [map_smul, h i]

private def wU0 (t : ℝ) : WitnessH := (Real.cos t : ℂ) • wBasis 0 + (Real.sin t : ℂ) • wBasis 1
private def wU1 (t : ℝ) : WitnessH := (-(Real.sin t : ℂ)) • wBasis 0 + (Real.cos t : ℂ) • wBasis 1
private def wU (t : ℝ) : WitnessH →L[ℂ] WitnessH :=
  rankOne ℂ (wU0 t) (wBasis 0) + rankOne ℂ (wU1 t) (wBasis 1) +
    rankOne ℂ (wBasis 2) (wBasis 2) + rankOne ℂ (wBasis 3) (wBasis 3)
private lemma wU_apply (t : ℝ) (i : Fin 4) : wU t (wBasis i) =
    match i with | 0 => wU0 t | 1 => wU1 t | 2 => wBasis 2 | 3 => wBasis 3 := by
  fin_cases i <;> simp [wU, rankOne_apply, wBasis_inner, wBasis_norm]
private lemma wU_adj_apply (t : ℝ) (i : Fin 4) : ((wU t)†) (wBasis i) = match i with
    | 0 => (Real.cos t : ℂ) • wBasis 0 + (-(Real.sin t : ℂ)) • wBasis 1
    | 1 => (Real.sin t : ℂ) • wBasis 0 + (Real.cos t : ℂ) • wBasis 1
    | 2 => wBasis 2 | 3 => wBasis 3 := by
  have hadj : (wU t)† = rankOne ℂ (wBasis 0) (wU0 t) + rankOne ℂ (wBasis 1) (wU1 t) +
      rankOne ℂ (wBasis 2) (wBasis 2) + rankOne ℂ (wBasis 3) (wBasis 3) := by simp [wU]
  fin_cases i <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin, hadj,
    rankOne_apply, wU0, wU1, wBasis_inner, wBasis_norm]
private lemma wU_unitary (t : ℝ) : wU t ∈ unitary (WitnessH →L[ℂ] WitnessH) := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint]
  have hcs : Complex.cos (t : ℂ) ^ 2 + Complex.sin (t : ℂ) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq (t : ℂ)
  refine ⟨wBasis_ext fun i ↦ ?_, wBasis_ext fun i ↦ ?_⟩ <;>
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
          ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, one_apply_eq_self,
          wU_apply, wU_adj_apply, wU0, wU1, map_add, map_smul, map_neg, smul_add, smul_neg,
          neg_smul, smul_smul, Complex.ofReal_cos, Complex.ofReal_sin] <;> try rfl
      · (conv_rhs => rw [← one_smul ℂ (wBasis 0), ← hcs]); module
      · (conv_rhs => rw [← one_smul ℂ (wBasis 1), ← hcs]); module

private def wK : Submodule ℂ WitnessH := Submodule.span ℂ {wBasis 2, wBasis 3}
private lemma wK_proj : wK.starProjection =
    rankOne ℂ (wBasis 2) (wBasis 2) + rankOne ℂ (wBasis 3) (wBasis 3) := by
  have hK_orth (i : Fin 4) (hi : i = 0 ∨ i = 1) : wBasis i ∈ wKᗮ :=
    (Submodule.mem_orthogonal wK _).2 fun v hv ↦ by
      obtain ⟨_, _, _, _, rfl⟩ := Submodule.mem_span_pair.1 hv
      rw [inner_add_left, inner_smul_left, inner_smul_left, wBasis_inner, wBasis_inner]
      rcases hi with rfl | rfl <;> simp
  refine wBasis_ext fun i ↦ ?_; fin_cases i
  · simpa [rankOne_apply, wBasis_inner] using
      (Submodule.starProjection_apply_eq_zero_iff wK).2 (hK_orth 0 (Or.inl rfl))
  · simpa [rankOne_apply, wBasis_inner] using
      (Submodule.starProjection_apply_eq_zero_iff wK).2 (hK_orth 1 (Or.inr rfl))
  · simpa [rankOne_apply, wBasis_inner, wBasis_norm] using
      (Submodule.starProjection_eq_self_iff (K := wK)).2 (Submodule.subset_span (by simp))
  · simpa [rankOne_apply, wBasis_inner, wBasis_norm] using
      (Submodule.starProjection_eq_self_iff (K := wK)).2 (Submodule.subset_span (by simp))
private def wP : Fin 3 → (WitnessH →L[ℂ] WitnessH) :=
  ![rankOne ℂ (wBasis 0) (wBasis 0), rankOne ℂ (wBasis 1) (wBasis 1), wK.starProjection]
private lemma wP_res : IsOrthogonalResolution wP := by
  refine ⟨fun k ↦ wBasis_ext fun i ↦ ?_, fun k ↦ ?_, fun k j hkj ↦ wBasis_ext fun i ↦ ?_, ?_⟩
  · fin_cases k <;> fin_cases i <;>
      simp [wP, rankOne_apply, wBasis_inner, wBasis_norm, wK_proj]
  · fin_cases k <;> first | exact isSelfAdjoint_starProjection wK |
      simp [wP, IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  · fin_cases k <;> fin_cases j <;> try contradiction
    all_goals (fin_cases i <;>
      simp [wP, wK_proj, rankOne_apply, wBasis_inner, wBasis_norm])
  · have hsum : ∑ k : Fin 3, wP k = 1 := by
      rw [Fin.sum_univ_three]
      simp only [wP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, wK_proj]
      simpa [Fin.sum_univ_four, add_assoc] using wBasis_sum
    rw [← ContinuousLinearMapWOT.ofCLM_one, ← hsum, ← ofCLM_wot_sum]; exact hasSum_fintype _

/-- Non-degenerate finite-dimensional witness on `EuclideanSpace ℂ (Fin 4)` with `dim K = 2`. -/
theorem exists_unitaryOrbit_operatorSystem_and_paperQuantumAnticlique :
    ∃ (U : ℝ → (EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)))
      (P : Fin 3 → (EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)))
      (K : Submodule ℂ (EuclideanSpace ℂ (Fin 4))) (_ : K.HasOrthogonalProjection),
      (∀ t, U t ∈ unitary (EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4))) ∧
      IsOrthogonalResolution P ∧ U (Real.pi / 2) ∘L P 0 ∘L (U (Real.pi / 2))† ≠ P 0 ∧
      Module.finrank ℂ K = 2 ∧ (unitaryOrbitWOTGraph U P).IsOperatorSystem ∧
      (unitaryOrbitUltraweakGraph U P).IsOperatorSystem ∧
      IsPaperQuantumAnticlique (unitaryOrbitWOTGraph U P) K ∧
      IsPaperQuantumAnticlique (unitaryOrbitUltraweakGraph U P) K := by
  have hdyn : wU (Real.pi / 2) ∘L wP 0 ∘L (wU (Real.pi / 2))† ≠ wP 0 := by
    intro heq
    have hval := congrArg (fun T : WitnessH →L[ℂ] WitnessH ↦ ⟪wBasis 1, T (wBasis 1)⟫_ℂ) heq
    simp [ContinuousLinearMap.comp_apply, wU_adj_apply, Real.cos_pi_div_two, Real.sin_pi_div_two,
      wP, rankOne_apply, wBasis_inner, wBasis_norm, wU_apply, wU0] at hval
  have hfin : Module.finrank ℂ wK = 2 := by
    let v : Fin 2 → WitnessH := ![wBasis 2, wBasis 3]
    have hv : Orthonormal ℂ v := orthonormal_iff_ite.2 fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [v, wBasis_inner, wBasis_norm]
    have hr : Set.range v = {wBasis 2, wBasis 3} := Set.ext fun y ↦
      ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp [v],
        by rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩
    rw [show wK = Submodule.span ℂ (Set.range v) by rw [hr]; rfl,
      finrank_span_eq_card hv.linearIndependent, Fintype.card_fin]
  have hWOT := isOperatorSystem_unitaryOrbitWOTGraph_of_isOrthogonalResolution wU wU_unitary wP_res
  have hUlt :=
    isOperatorSystem_unitaryOrbitUltraweakGraph_of_isOrthogonalResolution wU wU_unitary wP_res
  have hgen (t : ℝ) (k : Fin 3) : ∃ c : ℂ,
      wK.starProjection ∘L (wU t ∘L wP k ∘L (wU t)†) ∘L wK.starProjection =
        c • wK.starProjection := by
    have hKU : wK.starProjection ∘L wU t = wK.starProjection := wBasis_ext fun i ↦ by
      have horth2 (a b : ℂ) (j : Fin 4) (hj : j = 2 ∨ j = 3) :
          ⟪wBasis j, a • wBasis 0 + b • wBasis 1⟫_ℂ = 0 := by
        rw [inner_add_right, inner_smul_right, inner_smul_right, wBasis_inner, wBasis_inner]
        rcases hj with rfl | rfl <;> simp
      fin_cases i
      · rw [ContinuousLinearMap.comp_apply, wU_apply, wK_proj, add_apply, add_apply,
          rankOne_apply, rankOne_apply, rankOne_apply, rankOne_apply, wU0,
          horth2 _ _ 2 (Or.inl rfl), horth2 _ _ 3 (Or.inr rfl), wBasis_inner, wBasis_inner]
        simp
      · rw [ContinuousLinearMap.comp_apply, wU_apply, wK_proj, add_apply, add_apply,
          rankOne_apply, rankOne_apply, rankOne_apply, rankOne_apply, wU1,
          horth2 _ _ 2 (Or.inl rfl), horth2 _ _ 3 (Or.inr rfl), wBasis_inner, wBasis_inner]
        simp
      · simp [wU_apply]
      · simp [wU_apply]
    have hUK : (wU t)† ∘L wK.starProjection = wK.starProjection := by
      have hsa : (wK.starProjection)† = wK.starProjection := by
        rw [← ContinuousLinearMap.star_eq_adjoint, (isSelfAdjoint_starProjection wK).star_eq]
      have h := congrArg ContinuousLinearMap.adjoint hKU
      rwa [ContinuousLinearMap.adjoint_comp, hsa] at h
    rw [show wK.starProjection ∘L (wU t ∘L wP k ∘L (wU t)†) ∘L wK.starProjection =
        (wK.starProjection ∘L wU t) ∘L wP k ∘L ((wU t)† ∘L wK.starProjection) by
          simp only [ContinuousLinearMap.comp_assoc], hKU, hUK]
    refine ⟨if k = 2 then 1 else 0, wBasis_ext fun i ↦ ?_⟩
    fin_cases k <;> fin_cases i <;> simp [wP, wK_proj, rankOne_apply, wBasis_inner, wBasis_norm]
  exact ⟨wU, wP, wK, inferInstance, wU_unitary, wP_res, hdyn, hfin, hWOT, hUlt,
    (isPaperQuantumAnticlique_unitaryOrbitWOTGraph_iff wU wP hWOT.one_mem).2
      ⟨two_le_rank_of_two_le_finrank (by omega), hgen⟩,
    (isPaperQuantumAnticlique_unitaryOrbitUltraweakGraph_iff wU wP hUlt.one_mem).2
      ⟨two_le_rank_of_two_le_finrank (by omega), hgen⟩⟩
end Witness

end Papers.arxiv_2104_11937
end
