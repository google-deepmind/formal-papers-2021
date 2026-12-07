module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung Hyuck Hong, Jaeyong Park, Sung-Jin
   Kim, Junil Choi, "Hybrid Beamforming for Intelligent Reflecting Surface Aided Millimeter Wave
   MIMO Systems", arXiv:2105.13647 (v5), https://arxiv.org/abs/2105.13647, DOI:
   https://doi.org/10.1109/TWC.2022.3157880. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13647.ActivePathNorms

import TauCeti.Analysis.InnerProductSpace.SingularValues


/-!
# IRS-Adjusted Total Channel, Ideal Limit, and Effective Channel Convergence

This module formalizes the IRS-adjusted total channel `proposedTotalChannel`, the ideal
rank-`(N_path^TR + 1)` active-path diagonal limit channel `idealActiveChannel`, the exact
singular-value characterization `singularValueOf_activeSubmatrix_eq` for submatrices capturing
nonzero active paths, and the general effective-channel spectral efficiency convergence theorem
`tendsto_maxSpectralEfficiency_effectiveChannel_of_captures` (Section III.C, Eq. (33)) from
`arXiv:2105.13647v5`.

## Main declarations

- `proposedTotalChannel`, `idealActiveChannel`: IRS-adjusted total channel `H_tot⋆` and ideal
  active-path diagonal channel `D_ideal`.
- `singularValueOf_activeSubmatrix_eq`: exact singular values of an active-path submatrix.
- `tendsto_maxSpectralEfficiency_effectiveChannel_of_captures`: general effective-channel
  convergence `R_max(H_eff⋆) → R_max(D_ideal)` and `|R_max(H_eff⋆) - R_max(H_tot⋆)| → 0` for
  any column selections capturing the top `Ns` nonzero active paths.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2105_13647

/-! ### IRS-Adjusted Total Channel and Ideal Active Limit -/

/-- IRS-adjusted total channel `H_tot⋆ = H_TR + H_IR Φ⋆ H_TI` aligned to the dominant
`TI → IR` path pair `(j₀ = 0, m₀ = 0)` (Eq. (23), Eq. (25)). -/
def proposedTotalChannel {nTR nIR nTI : ℕ} (hnIR : 0 < nIR) (hnTI : 0 < nTI)
    (rH rV mH mV tH tV : ℕ) (ρ : ℝ)
    (P_TR : ChannelPathData nTR) (P_IR : ChannelPathData nIR) (P_TI : ChannelPathData nTI) :
    Matrix (Fin rH × Fin rV) (Fin tH × Fin tV) ℂ :=
  let m₀ : Fin nIR := ⟨0, hnIR⟩
  let j₀ : Fin nTI := ⟨0, hnTI⟩
  totalChannel
    (svChannel rH rV tH tV ρ P_TR)
    (svChannel rH rV mH mV ρ P_IR)
    (proposedIrsMatrix mH mV ρ (P_TI.azR j₀) (P_TI.elR j₀) (P_IR.azT m₀) (P_IR.elT m₀))
    (svChannel mH mV tH tV ρ P_TI)

theorem proposedTotalChannel_def {nTR nIR nTI : ℕ} (hnIR : 0 < nIR) (hnTI : 0 < nTI)
    (rH rV mH mV tH tV : ℕ) (ρ : ℝ)
    (P_TR : ChannelPathData nTR) (P_IR : ChannelPathData nIR) (P_TI : ChannelPathData nTI) :
    proposedTotalChannel hnIR hnTI rH rV mH mV tH tV ρ P_TR P_IR P_TI =
      totalChannel
        (svChannel rH rV tH tV ρ P_TR)
        (svChannel rH rV mH mV ρ P_IR)
        (proposedIrsMatrix mH mV ρ
          (P_TI.azR ⟨0, hnTI⟩) (P_TI.elR ⟨0, hnTI⟩)
          (P_IR.azT ⟨0, hnIR⟩) (P_IR.elT ⟨0, hnIR⟩))
        (svChannel mH mV tH tV ρ P_TI) := by rfl

/-- Ideal active-path diagonal limit channel `D_ideal` of dimension `max Ns (nTR + 1)` with
diagonal entries `g ℓ` for `ℓ < nTR + 1` and `0` beyond. -/
def idealActiveChannel {nTR : ℕ} (Ns : ℕ) (g : Fin (nTR + 1) → ℂ) :
    Matrix (Fin (max Ns (nTR + 1))) (Fin (max Ns (nTR + 1))) ℂ :=
  Matrix.diagonal (fun ℓ : Fin (max Ns (nTR + 1)) ↦
    if h : (ℓ : ℕ) < nTR + 1 then g ⟨ℓ, h⟩ else 0)

theorem idealActiveChannel_def {nTR : ℕ} (Ns : ℕ) (g : Fin (nTR + 1) → ℂ) :
    idealActiveChannel Ns g =
      Matrix.diagonal (fun ℓ : Fin (max Ns (nTR + 1)) ↦
        if h : (ℓ : ℕ) < nTR + 1 then g ⟨ℓ, h⟩ else 0) := by rfl

/-! ### Singular Values of Captured Active Submatrices -/

/-- Exact singular values of a submatrix `(activeCoeffMatrix hnIR hnTI g).submatrix p c` whenever
`p` and `c` capture every nonzero active path in the first `Ns` sorted positions. -/
theorem singularValueOf_activeSubmatrix_eq {nTR nIR nTI rRF tRF Ns : ℕ}
    (hnIR : 0 < nIR) (hnTI : 0 < nTI)
    (g : Fin (nTR + 1) → ℂ) (π : Fin (nTR + 1) ≃ Fin (nTR + 1))
    (hπ : Antitone (fun a ↦ ‖g (π a)‖))
    (p : Fin rRF ↪ Fin (nTR + nIR)) (c : Fin tRF ↪ Fin (nTR + nTI))
    (hcapR : ∀ a : Fin (nTR + 1), (a : ℕ) < Ns → 0 < ‖g (π a)‖ →
      activeRxIdx hnIR (π a) ∈ Set.range p)
    (hcapT : ∀ a : Fin (nTR + 1), (a : ℕ) < Ns → 0 < ‖g (π a)‖ →
      activeTxIdx hnTI (π a) ∈ Set.range c)
    (ℓ : Fin Ns) :
    singularValueOf ((activeCoeffMatrix hnIR hnTI g).submatrix p c) ℓ =
      if h : (ℓ : ℕ) < nTR + 1 then ‖g (π ⟨ℓ, h⟩)‖ else 0 := by
  classical
  let S_cap : Finset (Fin (nTR + 1)) := Finset.univ.filter fun x ↦
    activeRxIdx hnIR x ∈ Set.range p ∧ activeTxIdx hnTI x ∈ Set.range c
  let i_of : S_cap → Fin rRF := fun x ↦
    Classical.choose ((Finset.mem_filter.mp x.2).2.1)
  let j_of : S_cap → Fin tRF := fun x ↦
    Classical.choose ((Finset.mem_filter.mp x.2).2.2)
  have hi_eq : ∀ x : S_cap, p (i_of x) = activeRxIdx hnIR x.1 :=
    fun x ↦ Classical.choose_spec ((Finset.mem_filter.mp x.2).2.1)
  have hj_eq : ∀ x : S_cap, c (j_of x) = activeTxIdx hnTI x.1 :=
    fun x ↦ Classical.choose_spec ((Finset.mem_filter.mp x.2).2.2)
  have hi_inj : Function.Injective i_of := fun x y hxy ↦ by
    apply Subtype.ext
    apply (activeRxIdx hnIR).injective
    rw [← hi_eq x, ← hi_eq y, hxy]
  have hj_inj : Function.Injective j_of := fun x y hxy ↦ by
    apply Subtype.ext
    apply (activeTxIdx hnTI).injective
    rw [← hj_eq x, ← hj_eq y, hxy]
  let U_sub : Matrix (Fin rRF) S_cap ℂ := Matrix.of fun i x ↦ if i = i_of x then 1 else 0
  let V_sub : Matrix (Fin tRF) S_cap ℂ := Matrix.of fun j x ↦ if j = j_of x then 1 else 0
  let d_sub : S_cap → ℂ := fun x ↦ g x.1
  have hU_sub : IsSemiUnitary U_sub := by
    rw [isSemiUnitary_iff]
    ext x y
    simp only [U_sub, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      rw [Finset.sum_eq_single (i_of x)]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i = i_of x
      · subst hi
        have hne : i_of x ≠ i_of y := fun h ↦ hxy (hi_inj h)
        simp [hne]
      · simp [hi]
  have hV_sub : IsSemiUnitary V_sub := by
    rw [isSemiUnitary_iff]
    ext x y
    simp only [V_sub, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      rw [Finset.sum_eq_single (j_of x)]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j = j_of x
      · subst hj
        have hne : j_of x ≠ j_of y := fun h ↦ hxy (hj_inj h)
        simp [hne]
      · simp [hj]
  have hfac : (activeCoeffMatrix hnIR hnTI g).submatrix p c =
      U_sub * Matrix.diagonal d_sub * V_subᴴ := by
    ext i j
    rw [Matrix.submatrix_apply, activeCoeffMatrix_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, U_sub, V_sub, Matrix.of_apply, Matrix.conjTranspose_apply,
      d_sub]
    have hcollapse : ∀ x : S_cap,
        (if i = i_of x then (1 : ℂ) else 0) * g x.1 *
          star (if j = j_of x then (1 : ℂ) else 0) =
        if p i = activeRxIdx hnIR x.1 ∧ c j = activeTxIdx hnTI x.1 then g x.1 else 0 := by
      intro x
      have h1 : (i = i_of x) ↔ (p i = activeRxIdx hnIR x.1) :=
        ⟨fun h ↦ by rw [h, hi_eq], fun h ↦ p.injective (h.trans (hi_eq x).symm)⟩
      have h2 : (j = j_of x) ↔ (c j = activeTxIdx hnTI x.1) :=
        ⟨fun h ↦ by rw [h, hj_eq], fun h ↦ c.injective (h.trans (hj_eq x).symm)⟩
      by_cases hi : i = i_of x <;> by_cases hj : j = j_of x
      · subst hi; subst hj; simp [hi_eq x, hj_eq x]
      · simp [hi, hj, show c j ≠ activeTxIdx hnTI x.1 from fun h ↦ hj (h2.mpr h)]
      · simp [hi, show p i ≠ activeRxIdx hnIR x.1 from fun h ↦ hi (h1.mpr h)]
      · simp [hi, show p i ≠ activeRxIdx hnIR x.1 from fun h ↦ hi (h1.mpr h)]
    simp_rw [hcollapse]
    rw [Finset.sum_coe_sort S_cap (fun x ↦
      if p i = activeRxIdx hnIR x ∧ c j = activeTxIdx hnTI x then g x else 0)]
    dsimp only [S_cap]
    rw [Finset.sum_filter]
    symm
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hp : p i = activeRxIdx hnIR x ∧ c j = activeTxIdx hnTI x
    · have hmem : activeRxIdx hnIR x ∈ Set.range p ∧ activeTxIdx hnTI x ∈ Set.range c :=
        ⟨⟨i, hp.1⟩, ⟨j, hp.2⟩⟩
      simp [hp, hmem]
    · simp [hp]
  obtain ⟨σ_cap, hσ_cap⟩ := exists_antitone_perm (fun x : S_cap ↦ ‖d_sub x‖)
  have hsv :=
    singularValueOf_semiUnitary_mul_diagonal_mul_conjTranspose hU_sub hV_sub d_sub σ_cap hσ_cap
  rw [hfac]
  by_cases hℓS : (ℓ : ℕ) < Fintype.card S_cap
  · rw [hsv.1 ℓ hℓS]
    by_cases hℓN : (ℓ : ℕ) < nTR + 1
    · simp only [hℓN, ↓reduceDIte]
      refine le_antisymm ?_ ?_
      · let f : Fin (ℓ + 1) → Fin (nTR + 1) := fun k ↦
          π.symm (σ_cap ⟨k, lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt hℓS)⟩).1
        have hf_inj : Function.Injective f := fun a b hab ↦ by
          have hab' := σ_cap.injective (Subtype.ext (π.symm.injective hab))
          exact Fin.ext (congrArg (Fin.val : Fin (Fintype.card S_cap) → ℕ) hab')
        have hnot : ∃ k : Fin (ℓ + 1), (ℓ : ℕ) ≤ (f k : ℕ) := by
          by_contra hc
          push Not at hc
          let g' : Fin (ℓ + 1) → Fin ℓ := fun k ↦ ⟨f k, hc k⟩
          have hg'_inj : Function.Injective g' := fun a b hab ↦
            hf_inj (Fin.ext (congrArg (Fin.val : Fin ℓ → ℕ) hab))
          have hcard := Fintype.card_le_of_injective g' hg'_inj
          simp at hcard
        obtain ⟨k, hk⟩ := hnot
        have hk1 : ‖d_sub (σ_cap ⟨ℓ, hℓS⟩)‖ ≤
            ‖d_sub (σ_cap ⟨k, lt_of_lt_of_le k.isLt hℓS⟩)‖ :=
          hσ_cap (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ k.isLt))
        have hk2 : ‖g (π (f k))‖ ≤ ‖g (π ⟨ℓ, hℓN⟩)‖ := hπ (Fin.mk_le_mk.mpr hk)
        have hkeq : ‖d_sub (σ_cap ⟨k, lt_of_lt_of_le k.isLt hℓS⟩)‖ = ‖g (π (f k))‖ := by
          simp [d_sub, f]
        linarith [hk1, hk2, hkeq]
      · by_cases hpos : 0 < ‖g (π ⟨ℓ, hℓN⟩)‖
        · have hmem : ∀ a : Fin (ℓ + 1), (π ⟨a, lt_of_lt_of_le a.isLt hℓN⟩) ∈ S_cap := by
            intro a
            have haNs : (a : ℕ) < Ns := lt_of_lt_of_le a.isLt ℓ.isLt
            have hga : 0 < ‖g (π ⟨a, lt_of_lt_of_le a.isLt hℓN⟩)‖ :=
              lt_of_lt_of_le hpos (hπ (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ a.isLt)))
            simp only [S_cap, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hcapR ⟨a, lt_of_lt_of_le a.isLt hℓN⟩ haNs hga,
              hcapT ⟨a, lt_of_lt_of_le a.isLt hℓN⟩ haNs hga⟩
          let f : Fin (ℓ + 1) → Fin (Fintype.card S_cap) := fun a ↦
            σ_cap.symm ⟨π ⟨a, lt_of_lt_of_le a.isLt hℓN⟩, hmem a⟩
          have hf_inj : Function.Injective f := fun a b hab ↦ by
            have hab' :=
              congrArg Fin.val (π.injective (congrArg Subtype.val (σ_cap.symm.injective hab)))
            exact Fin.ext hab'
          have hnot : ∃ a : Fin (ℓ + 1), (ℓ : ℕ) ≤ (f a : ℕ) := by
            by_contra hc
            push Not at hc
            let g' : Fin (ℓ + 1) → Fin ℓ := fun a ↦ ⟨f a, hc a⟩
            have hg'_inj : Function.Injective g' := fun a b hab ↦
              hf_inj (Fin.ext (congrArg (Fin.val : Fin ℓ → ℕ) hab))
            have hcard := Fintype.card_le_of_injective g' hg'_inj
            simp at hcard
          obtain ⟨a, ha⟩ := hnot
          have ha1 : ‖g (π ⟨ℓ, hℓN⟩)‖ ≤ ‖g (π ⟨a, lt_of_lt_of_le a.isLt hℓN⟩)‖ :=
            hπ (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ a.isLt))
          have ha2 : ‖d_sub (σ_cap (f a))‖ ≤ ‖d_sub (σ_cap ⟨ℓ, hℓS⟩)‖ :=
            hσ_cap (Fin.mk_le_mk.mpr ha)
          have haeq : ‖d_sub (σ_cap (f a))‖ = ‖g (π ⟨a, lt_of_lt_of_le a.isLt hℓN⟩)‖ := by
            simp [d_sub, f]
          linarith [ha1, ha2, haeq]
        · have h0 : ‖g (π ⟨ℓ, hℓN⟩)‖ = 0 :=
            le_antisymm (not_lt.mp hpos) (norm_nonneg _)
          rw [h0]
          exact norm_nonneg _
    · simp only [hℓN, ↓reduceDIte]
      have hcard_le : Fintype.card S_cap ≤ nTR + 1 := by
        simpa [Fintype.card_coe] using Finset.card_le_univ S_cap
      omega
  · rw [hsv.2 ℓ (not_lt.mp hℓS)]
    by_cases hℓN : (ℓ : ℕ) < nTR + 1
    · simp only [hℓN, ↓reduceDIte]
      by_contra hne
      have hpos : 0 < ‖g (π ⟨ℓ, hℓN⟩)‖ :=
        lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ hne (by rw [← h0])
      have hmem : ∀ a : Fin (ℓ + 1), (π ⟨a, lt_of_lt_of_le a.isLt hℓN⟩) ∈ S_cap := by
        intro a
        have haNs : (a : ℕ) < Ns := lt_of_lt_of_le a.isLt ℓ.isLt
        have hga : 0 < ‖g (π ⟨a, lt_of_lt_of_le a.isLt hℓN⟩)‖ :=
          lt_of_lt_of_le hpos (hπ (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ a.isLt)))
        simp only [S_cap, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hcapR ⟨a, lt_of_lt_of_le a.isLt hℓN⟩ haNs hga,
          hcapT ⟨a, lt_of_lt_of_le a.isLt hℓN⟩ haNs hga⟩
      let f : Fin (ℓ + 1) → S_cap := fun a ↦
        ⟨π ⟨a, lt_of_lt_of_le a.isLt hℓN⟩, hmem a⟩
      have hf_inj : Function.Injective f := fun a b hab ↦
        Fin.ext (congrArg (Fin.val : Fin (nTR + 1) → ℕ)
          (π.injective (congrArg Subtype.val hab)))
      have hcard := Fintype.card_le_of_injective f hf_inj
      simp only [Fintype.card_fin] at hcard
      omega
    · simp only [hℓN, ↓reduceDIte]

/-! ### Effective-Channel Spectral Efficiency Convergence -/

/-- General effective-channel spectral efficiency convergence: for ANY sequences of column
selectors `p k : Fin rRF ↪ Fin (nTR + nIR)` and `c k : Fin tRF ↪ Fin (nTR + nTI)` that
eventually capture all nonzero active paths up to `Ns`, `R_max(W_RFᴴ H_tot⋆ F_RF)` converges to
`R_max(D_ideal)` and `|R_max(W_RFᴴ H_tot⋆ F_RF) - R_max(H_tot⋆)| → 0` (Eq. (33)). -/
theorem tendsto_maxSpectralEfficiency_effectiveChannel_of_captures {ι : Type*} {l : Filter ι}
    {nTR nIR nTI rRF tRF Ns : ℕ} {rH rV mH mV tH tV : ι → ℕ} {ρ : ℝ}
    {P_TR : ChannelPathData nTR} {P_IR : ChannelPathData nIR} {P_TI : ChannelPathData nTI}
    (hrPos : ∀ᶠ k in l, 0 < rH k ∧ 0 < rV k)
    (hmPos : ∀ᶠ k in l, 0 < mH k ∧ 0 < mV k)
    (htPos : ∀ᶠ k in l, 0 < tH k ∧ 0 < tV k)
    (hrTop : Filter.Tendsto (fun k ↦ rH k * rV k) l Filter.atTop)
    (hmTop : Filter.Tendsto (fun k ↦ mH k * mV k) l Filter.atTop)
    (htTop : Filter.Tendsto (fun k ↦ tH k * tV k) l Filter.atTop)
    (hnIR : 0 < nIR) (hnTI : 0 < nTI)
    {σSq Ptx : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ Ptx)
    (hNs_r : Ns ≤ rRF) (hNs_t : Ns ≤ tRF)
    (hrNs : ∀ᶠ k in l, Ns ≤ rH k * rV k)
    (htNs : ∀ᶠ k in l, Ns ≤ tH k * tV k)
    (hNonAlias : ∀ (m : Fin nIR) (p : Fin nTI), (m, p) ≠ (⟨0, hnIR⟩, ⟨0, hnTI⟩) →
      SpatialFreqNonAliased ρ (diffFreqF P_IR P_TI m p) (diffFreqG P_IR P_TI m p)
        (diffFreqF P_IR P_TI ⟨0, hnIR⟩ ⟨0, hnTI⟩)
        (diffFreqG P_IR P_TI ⟨0, hnIR⟩ ⟨0, hnTI⟩))
    (hAllR : ∀ a b : Fin (nTR + nIR), a ≠ b →
      AnglePairNonAliased ρ (candidateRxAngles P_TR P_IR a).1 (candidateRxAngles P_TR P_IR a).2
        (candidateRxAngles P_TR P_IR b).1 (candidateRxAngles P_TR P_IR b).2)
    (hAllT : ∀ a b : Fin (nTR + nTI), a ≠ b →
      AnglePairNonAliased ρ (candidateTxAngles P_TR P_TI a).1 (candidateTxAngles P_TR P_TI a).2
        (candidateTxAngles P_TR P_TI b).1 (candidateTxAngles P_TR P_TI b).2)
    (p : ι → (Fin rRF ↪ Fin (nTR + nIR))) (c : ι → (Fin tRF ↪ Fin (nTR + nTI)))
    (π : Fin (nTR + 1) ≃ Fin (nTR + 1))
    (hπ : Antitone (fun a ↦
      ‖activePathGains P_TR (P_TI.gain ⟨0, hnTI⟩) (P_IR.gain ⟨0, hnIR⟩) (π a)‖))
    (hcapR : ∀ᶠ k in l, ∀ a : Fin (nTR + 1), (a : ℕ) < Ns →
      0 < ‖activePathGains P_TR (P_TI.gain ⟨0, hnTI⟩) (P_IR.gain ⟨0, hnIR⟩) (π a)‖ →
      activeRxIdx hnIR (π a) ∈ Set.range (p k))
    (hcapT : ∀ᶠ k in l, ∀ a : Fin (nTR + 1), (a : ℕ) < Ns →
      0 < ‖activePathGains P_TR (P_TI.gain ⟨0, hnTI⟩) (P_IR.gain ⟨0, hnIR⟩) (π a)‖ →
      activeTxIdx hnTI (π a) ∈ Set.range (c k)) :
    let m₀ : Fin nIR := ⟨0, hnIR⟩
    let j₀ : Fin nTI := ⟨0, hnTI⟩
    let H_tot_star := fun k ↦
      proposedTotalChannel hnIR hnTI (rH k) (rV k) (mH k) (mV k) (tH k) (tV k) ρ P_TR P_IR P_TI
    let W_RF_star := fun k ↦ selectCols (candidateRxArray (rH k) (rV k) ρ P_TR P_IR) (p k)
    let F_RF_star := fun k ↦ selectCols (candidateTxArray (tH k) (tV k) ρ P_TR P_TI) (c k)
    let H_eff_star := fun k ↦ effectiveChannel (W_RF_star k) (H_tot_star k) (F_RF_star k)
    Filter.Tendsto (fun k ↦ maxSpectralEfficiency σSq Ptx Ns (H_eff_star k)) l
      (nhds (maxSpectralEfficiency σSq Ptx Ns
        (idealActiveChannel Ns (activePathGains P_TR (P_TI.gain j₀) (P_IR.gain m₀))))) ∧
    Filter.Tendsto (fun k ↦ |maxSpectralEfficiency σSq Ptx Ns (H_eff_star k) -
      maxSpectralEfficiency σSq Ptx Ns (H_tot_star k)|) l (nhds 0) := by
  intro m₀ j₀ H_tot_star W_RF_star F_RF_star H_eff_star
  let D_ideal := idealActiveChannel Ns (activePathGains P_TR (P_TI.gain j₀) (P_IR.gain m₀))
  let g := activePathGains P_TR (P_TI.gain j₀) (P_IR.gain m₀)
  let A_r := fun k ↦ candidateRxArray (rH k) (rV k) ρ P_TR P_IR
  let A_t := fun k ↦ candidateTxArray (tH k) (tV k) ρ P_TR P_TI
  let C_act : Matrix (Fin (nTR + nIR)) (Fin (nTR + nTI)) ℂ := activeCoeffMatrix hnIR hnTI g
  let H_lim := fun k ↦ A_r k * C_act * (A_t k)ᴴ
  have hAr_gram : Filter.Tendsto (fun k ↦ frobeniusNormSq ((A_r k)ᴴ * A_r k - 1)) l (nhds 0) :=
    (tendsto_upaGram_sub_one (fun a ↦ (candidateRxAngles P_TR P_IR a).1)
      (fun a ↦ (candidateRxAngles P_TR P_IR a).2) hrPos hrTop hAllR).congr fun k ↦ by
        simp only [A_r, candidateRxArray_def]
  have hAt_gram : Filter.Tendsto (fun k ↦ frobeniusNormSq ((A_t k)ᴴ * A_t k - 1)) l (nhds 0) :=
    (tendsto_upaGram_sub_one (fun a ↦ (candidateTxAngles P_TR P_TI a).1)
      (fun a ↦ (candidateTxAngles P_TR P_TI a).2) htPos htTop hAllT).congr fun k ↦ by
        simp only [A_t, candidateTxArray_def]
  have hH_err : Filter.Tendsto (fun k ↦ frobeniusNormSq (H_tot_star k - H_lim k)) l (nhds 0) := by
    have h1 := tendsto_frobeniusNormSq_adjustedTotalChannel_sub (rH := rH) (rV := rV)
      (tH := tH) (tV := tV) (P_TR := P_TR) hmPos hmTop hnIR hnTI hNonAlias
    refine h1.congr fun k ↦ ?_
    have hadj := adjustedChannelLimit_eq_candidate_mul (rH := rH k) (rV := rV k)
      (tH := tH k) (tV := tV k) hnIR hnTI ρ P_TR P_IR P_TI (P_TI.gain j₀) (P_IR.gain m₀)
    dsimp only at hadj
    rw [adjustedChannelLimit_def] at hadj
    dsimp only [H_tot_star, H_lim, A_r, A_t, C_act, g]
    rw [proposedTotalChannel_def, hadj]
  have hAr_14 : ∀ᶠ k in l, frobeniusNormSq ((A_r k)ᴴ * A_r k - 1) ≤ 1 / 4 :=
    (hAr_gram.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4))).mono
      fun k hk ↦ by
        simp only [Real.dist_eq, sub_zero, abs_of_nonneg (frobeniusNormSq_nonneg _)] at hk
        exact hk.le
  have hAt_14 : ∀ᶠ k in l, frobeniusNormSq ((A_t k)ᴴ * A_t k - 1) ≤ 1 / 4 :=
    (hAt_gram.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4))).mono
      fun k hk ↦ by
        simp only [Real.dist_eq, sub_zero, abs_of_nonneg (frobeniusNormSq_nonneg _)] at hk
        exact hk.le
  have hAr_frob : ∀ k, frobeniusNormSq (A_r k) ≤ ((nTR + nIR : ℕ) : ℝ) := fun k ↦ by
    simpa [Fintype.card_fin] using
      frobeniusNormSq_upaDict_le (A_r k) (candidateRxArray_apply (rH k) (rV k) ρ P_TR P_IR)
  have hAt_frob : ∀ k, frobeniusNormSq (A_t k) ≤ ((nTR + nTI : ℕ) : ℝ) := fun k ↦ by
    simpa [Fintype.card_fin] using
      frobeniusNormSq_upaDict_le (A_t k) (candidateTxArray_apply (tH k) (tV k) ρ P_TR P_TI)
  have hW_frob : ∀ k, frobeniusNormSq (W_RF_star k) ≤ (rRF : ℝ) := fun k ↦ by
    simpa [Fintype.card_fin] using frobeniusNormSq_upaDict_le (W_RF_star k)
      (fun u j ↦ by dsimp only [W_RF_star]; rw [selectCols_apply, candidateRxArray_apply])
  have hF_frob : ∀ k, frobeniusNormSq (F_RF_star k) ≤ (tRF : ℝ) := fun k ↦ by
    simpa [Fintype.card_fin] using frobeniusNormSq_upaDict_le (F_RF_star k)
      (fun v j ↦ by dsimp only [F_RF_star]; rw [selectCols_apply, candidateTxArray_apply])
  let M_sub := fun k ↦ C_act.submatrix (p k) (c k)
  have heff_err : Filter.Tendsto (fun k ↦ frobeniusNormSq (H_eff_star k - M_sub k)) l (nhds 0) := by
    let errBound : ι → ℝ := fun k ↦
      2 * ((rRF : ℝ) * frobeniusNormSq (H_tot_star k - H_lim k) * (tRF : ℝ)) +
      2 * (2 * ((rRF : ℝ) * (2 * (((nTR + nIR : ℝ) * frobeniusNormSq ((A_r k)ᴴ * A_r k - 1)) *
        (frobeniusNormSq C_act * (nTR + nTI : ℝ))) +
        2 * ((nTR + nIR : ℝ) * frobeniusNormSq C_act *
        ((nTR + nTI : ℝ) * frobeniusNormSq ((A_t k)ᴴ * A_t k - 1)))) * (tRF : ℝ)) +
      2 * (2 * (((nTR + nIR : ℝ) * frobeniusNormSq ((A_r k)ᴴ * A_r k - 1)) *
        ((nTR + nIR : ℝ) * frobeniusNormSq C_act * (nTR + nTI : ℝ)) * (tRF : ℝ)) +
        2 * ((rRF : ℝ) * ((nTR + nIR : ℝ) * frobeniusNormSq C_act * (nTR + nTI : ℝ)) *
        ((nTR + nTI : ℝ) * frobeniusNormSq ((A_t k)ᴴ * A_t k - 1)))))
    have hlim0 : Filter.Tendsto errBound l (nhds 0) := by
      have ht1 := ((hH_err.const_mul (rRF : ℝ)).mul_const (tRF : ℝ)).const_mul 2
      have hAr1 := ((hAr_gram.const_mul (nTR + nIR : ℝ)).mul_const
        (frobeniusNormSq C_act * (nTR + nTI : ℝ)))
      have hAt1 := ((hAt_gram.const_mul (nTR + nTI : ℝ)).const_mul
        ((nTR + nIR : ℝ) * frobeniusNormSq C_act))
      have ht2 := (((((hAr1.const_mul 2).add (hAt1.const_mul 2)).const_mul (rRF : ℝ)).mul_const
        (tRF : ℝ)).const_mul 2)
      have hAr2 := (((hAr_gram.const_mul (nTR + nIR : ℝ)).mul_const
        ((nTR + nIR : ℝ) * frobeniusNormSq C_act * (nTR + nTI : ℝ))).mul_const
        (tRF : ℝ)).const_mul 2
      have hAt2 := ((hAt_gram.const_mul (nTR + nTI : ℝ)).const_mul
        ((rRF : ℝ) * ((nTR + nIR : ℝ) * frobeniusNormSq C_act * (nTR + nTI : ℝ)))).const_mul 2
      have ht3 := (hAr2.add hAt2).const_mul 2
      have hcomb := ht1.add ((ht2.add ht3).const_mul 2)
      simpa only [errBound, zero_mul, mul_zero, add_zero] using hcomb
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ frobeniusNormSq_nonneg _) ?_ hlim0
    filter_upwards [hAr_14, hAt_14] with k hkR hkT
    obtain ⟨Qr, hQr, hQr_err⟩ := exists_isSemiUnitary_frobenius_close_of_gram_close (A_r k) hkR
    obtain ⟨Qt, hQt, hQt_err⟩ := exists_isSemiUnitary_frobenius_close_of_gram_close (A_t k) hkT
    let Qr_sub := selectCols Qr (p k)
    let Qt_sub := selectCols Qt (c k)
    let H_Q := Qr * C_act * Qtᴴ
    have hMsub_eq : Qr_subᴴ * H_Q * Qt_sub = M_sub k := by
      have h1 : Qr_subᴴ * Qr = Matrix.of (fun i a ↦ if p k i = a then (1 : ℂ) else 0) := by
        ext i a
        have hm : (Qr_subᴴ * Qr) i a = (Qrᴴ * Qr) (p k i) a := by
          simp [Qr_sub, selectCols_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [hm, (isSemiUnitary_iff Qr).mp hQr, Matrix.one_apply]
        rfl
      have h2 : Qtᴴ * Qt_sub = Matrix.of (fun b j ↦ if b = c k j then (1 : ℂ) else 0) := by
        ext b j
        have hm : (Qtᴴ * Qt_sub) b j = (Qtᴴ * Qt) b (c k j) := by
          simp [Qt_sub, selectCols_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [hm, (isSemiUnitary_iff Qt).mp hQt, Matrix.one_apply]
        rfl
      ext i j
      calc (Qr_subᴴ * (Qr * C_act * Qtᴴ) * Qt_sub) i j
          = ((Qr_subᴴ * Qr) * C_act * (Qtᴴ * Qt_sub)) i j := by simp only [Matrix.mul_assoc]
        _ = C_act (p k i) (c k j) := by
            rw [h1, h2]
            simp [Matrix.mul_apply, Matrix.of_apply]
    have hsplit : H_eff_star k - M_sub k =
        (W_RF_star k)ᴴ * (H_tot_star k - H_lim k) * F_RF_star k +
        ((W_RF_star k)ᴴ * (H_lim k - H_Q) * F_RF_star k +
          (((W_RF_star k)ᴴ - Qr_subᴴ) * H_Q * F_RF_star k +
            Qr_subᴴ * H_Q * (F_RF_star k - Qt_sub))) := by
      rw [← hMsub_eq]
      simp only [H_eff_star, effectiveChannel_def, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_assoc]
      abel
    have hC_nn : 0 ≤ frobeniusNormSq C_act := frobeniusNormSq_nonneg _
    have hAr_nn : 0 ≤ frobeniusNormSq ((A_r k)ᴴ * A_r k - 1) := frobeniusNormSq_nonneg _
    have hAt_nn : 0 ≤ frobeniusNormSq ((A_t k)ᴴ * A_t k - 1) := frobeniusNormSq_nonneg _
    have hHQ_nn : 0 ≤ frobeniusNormSq H_Q := frobeniusNormSq_nonneg _
    have hHlim_nn : 0 ≤ frobeniusNormSq (H_tot_star k - H_lim k) := frobeniusNormSq_nonneg _
    have hQr_frob : frobeniusNormSq Qr = (nTR + nIR : ℝ) := by
      apply Complex.ofReal_injective
      rw [frobeniusNormSq_eq_trace_conjTranspose_mul, (isSemiUnitary_iff Qr).mp hQr]
      simp
    have hQt_frob : frobeniusNormSq Qt = (nTR + nTI : ℝ) := by
      apply Complex.ofReal_injective
      rw [frobeniusNormSq_eq_trace_conjTranspose_mul, (isSemiUnitary_iff Qt).mp hQt]
      simp
    have hQr_sub_frob : frobeniusNormSq Qr_sub = (rRF : ℝ) := by
      have hQr_sub_semi : IsSemiUnitary Qr_sub := by
        have hsvd := isSemiUnitary_svdTruncCols ((isSemiUnitary_iff Qr).mp hQr) (p k)
        rwa [svdTruncCols_def, ← selectCols_def] at hsvd
      apply Complex.ofReal_injective
      rw [frobeniusNormSq_eq_trace_conjTranspose_mul, (isSemiUnitary_iff Qr_sub).mp hQr_sub_semi]
      simp
    have hHQ_frob : frobeniusNormSq H_Q ≤
        (nTR + nIR : ℝ) * frobeniusNormSq C_act * (nTR + nTI : ℝ) := by
      calc frobeniusNormSq (Qr * C_act * Qtᴴ)
          ≤ frobeniusNormSq (Qr * C_act) * frobeniusNormSq Qtᴴ := frobeniusNormSq_mul_le _ _
        _ ≤ (frobeniusNormSq Qr * frobeniusNormSq C_act) * frobeniusNormSq Qt := by
            rw [frobeniusNormSq_conjTranspose]
            exact mul_le_mul_of_nonneg_right (frobeniusNormSq_mul_le _ _)
              (frobeniusNormSq_nonneg _)
        _ = _ := by rw [hQr_frob, hQt_frob]
    have hHlim_HQ : frobeniusNormSq (H_lim k - H_Q) ≤
        2 * (((nTR + nIR : ℝ) * frobeniusNormSq ((A_r k)ᴴ * A_r k - 1)) *
          (frobeniusNormSq C_act * (nTR + nTI : ℝ))) +
        2 * ((nTR + nIR : ℝ) * frobeniusNormSq C_act *
          ((nTR + nTI : ℝ) * frobeniusNormSq ((A_t k)ᴴ * A_t k - 1))) := by
      have hs : H_lim k - H_Q =
          (A_r k - Qr) * (C_act * (A_t k)ᴴ) + Qr * C_act * ((A_t k)ᴴ - Qtᴴ) := by
        simp only [H_lim, H_Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
      rw [hs]
      refine (frobeniusNormSq_add_le _ _).trans (add_le_add ?_ ?_)
      · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have h1 : frobeniusNormSq (A_r k - Qr) ≤
            (nTR + nIR : ℝ) * frobeniusNormSq ((A_r k)ᴴ * A_r k - 1) :=
          hQr_err.trans (mul_le_mul_of_nonneg_right (by simpa using hAr_frob k) hAr_nn)
        have h2 : frobeniusNormSq (C_act * (A_t k)ᴴ) ≤
            frobeniusNormSq C_act * (nTR + nTI : ℝ) := by
          refine (frobeniusNormSq_mul_le _ _).trans ?_
          rw [frobeniusNormSq_conjTranspose]
          exact mul_le_mul_of_nonneg_left (by simpa using hAt_frob k) hC_nn
        exact (frobeniusNormSq_mul_le _ _).trans
          (mul_le_mul h1 h2 (frobeniusNormSq_nonneg _) (by positivity))
      · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have h1 : frobeniusNormSq (Qr * C_act) ≤ (nTR + nIR : ℝ) * frobeniusNormSq C_act :=
          (frobeniusNormSq_mul_le _ _).trans (mul_le_mul_of_nonneg_right hQr_frob.le hC_nn)
        have h2 : frobeniusNormSq ((A_t k)ᴴ - Qtᴴ) ≤
            (nTR + nTI : ℝ) * frobeniusNormSq ((A_t k)ᴴ * A_t k - 1) := by
          rw [← Matrix.conjTranspose_sub, frobeniusNormSq_conjTranspose]
          exact hQt_err.trans (mul_le_mul_of_nonneg_right (by simpa using hAt_frob k) hAt_nn)
        exact (frobeniusNormSq_mul_le _ _).trans
          (mul_le_mul h1 h2 (frobeniusNormSq_nonneg _) (by positivity))
    have hb1 : frobeniusNormSq ((W_RF_star k)ᴴ * (H_tot_star k - H_lim k) * F_RF_star k) ≤
        (rRF : ℝ) * frobeniusNormSq (H_tot_star k - H_lim k) * (tRF : ℝ) := by
      refine (frobeniusNormSq_mul_le _ _).trans
        (mul_le_mul ?_ (hF_frob k) (frobeniusNormSq_nonneg _) (by positivity))
      refine (frobeniusNormSq_mul_le _ _).trans ?_
      rw [frobeniusNormSq_conjTranspose]
      exact mul_le_mul_of_nonneg_right (hW_frob k) (frobeniusNormSq_nonneg _)
    have hb2 : frobeniusNormSq ((W_RF_star k)ᴴ * (H_lim k - H_Q) * F_RF_star k) ≤
        (rRF : ℝ) * (2 * (((nTR + nIR : ℝ) * frobeniusNormSq ((A_r k)ᴴ * A_r k - 1)) *
          (frobeniusNormSq C_act * (nTR + nTI : ℝ))) +
          2 * ((nTR + nIR : ℝ) * frobeniusNormSq C_act *
          ((nTR + nTI : ℝ) * frobeniusNormSq ((A_t k)ᴴ * A_t k - 1)))) * (tRF : ℝ) := by
      refine (frobeniusNormSq_mul_le _ _).trans
        (mul_le_mul ?_ (hF_frob k) (frobeniusNormSq_nonneg _) (by positivity))
      refine (frobeniusNormSq_mul_le _ _).trans ?_
      rw [frobeniusNormSq_conjTranspose]
      exact mul_le_mul (hW_frob k) hHlim_HQ (frobeniusNormSq_nonneg _) (by positivity)
    have hb3 : frobeniusNormSq (((W_RF_star k)ᴴ - Qr_subᴴ) * H_Q * F_RF_star k) ≤
        ((nTR + nIR : ℝ) * frobeniusNormSq ((A_r k)ᴴ * A_r k - 1)) *
          ((nTR + nIR : ℝ) * frobeniusNormSq C_act * (nTR + nTI : ℝ)) * (tRF : ℝ) := by
      have hWQ : frobeniusNormSq ((W_RF_star k)ᴴ - Qr_subᴴ) ≤
          (nTR + nIR : ℝ) * frobeniusNormSq ((A_r k)ᴴ * A_r k - 1) := by
        rw [← Matrix.conjTranspose_sub, frobeniusNormSq_conjTranspose]
        exact (frobeniusNormSq_selectCols_sub_le (A_r k) Qr (p k)).trans
          (hQr_err.trans (mul_le_mul_of_nonneg_right (by simpa using hAr_frob k) hAr_nn))
      refine (frobeniusNormSq_mul_le _ _).trans
        (mul_le_mul ?_ (hF_frob k) (frobeniusNormSq_nonneg _) (by positivity))
      exact (frobeniusNormSq_mul_le _ _).trans
        (mul_le_mul hWQ hHQ_frob hHQ_nn (by positivity))
    have hb4 : frobeniusNormSq (Qr_subᴴ * H_Q * (F_RF_star k - Qt_sub)) ≤
        (rRF : ℝ) * ((nTR + nIR : ℝ) * frobeniusNormSq C_act * (nTR + nTI : ℝ)) *
          ((nTR + nTI : ℝ) * frobeniusNormSq ((A_t k)ᴴ * A_t k - 1)) := by
      have hFQ : frobeniusNormSq (F_RF_star k - Qt_sub) ≤
          (nTR + nTI : ℝ) * frobeniusNormSq ((A_t k)ᴴ * A_t k - 1) :=
        (frobeniusNormSq_selectCols_sub_le (A_t k) Qt (c k)).trans
          (hQt_err.trans (mul_le_mul_of_nonneg_right (by simpa using hAt_frob k) hAt_nn))
      refine (frobeniusNormSq_mul_le _ _).trans
        (mul_le_mul ?_ hFQ (frobeniusNormSq_nonneg _) (by positivity))
      refine (frobeniusNormSq_mul_le _ _).trans ?_
      rw [frobeniusNormSq_conjTranspose, hQr_sub_frob]
      exact mul_le_mul_of_nonneg_left hHQ_frob (Nat.cast_nonneg _)
    rw [hsplit]
    refine (frobeniusNormSq_add_le _ _).trans
      (add_le_add (mul_le_mul_of_nonneg_left hb1 (by norm_num))
      (mul_le_mul_of_nonneg_left ((frobeniusNormSq_add_le _ _).trans (add_le_add
        (mul_le_mul_of_nonneg_left hb2 (by norm_num))
        (mul_le_mul_of_nonneg_left ((frobeniusNormSq_add_le _ _).trans (add_le_add
          (mul_le_mul_of_nonneg_left hb3 (by norm_num))
          (mul_le_mul_of_nonneg_left hb4 (by norm_num)))) (by norm_num)))) (by norm_num)))
  have heff_lim : Filter.Tendsto (fun k ↦ maxSpectralEfficiency σSq Ptx Ns (H_eff_star k)) l
      (nhds (maxSpectralEfficiency σSq Ptx Ns D_ideal)) := by
    have hD_sv : ∀ ℓ : Fin Ns,
        singularValueOf D_ideal ℓ =
          if h : (ℓ : ℕ) < nTR + 1 then ‖g (π ⟨ℓ, h⟩)‖ else 0 := by
      intro ℓ
      let nDim := max Ns (nTR + 1)
      let σ_act : Fin nDim ≃ Fin nDim :=
        { toFun := fun i ↦ if h : (i : ℕ) < nTR + 1 then ⟨(π ⟨i, h⟩ : ℕ), by omega⟩ else i
          invFun := fun i ↦ if h : (i : ℕ) < nTR + 1 then ⟨(π.symm ⟨i, h⟩ : ℕ), by omega⟩ else i
          left_inv := fun i ↦ by
            by_cases h : (i : ℕ) < nTR + 1
            · simp [h, (π ⟨i, h⟩).isLt]
            · simp [h]
          right_inv := fun i ↦ by
            by_cases h : (i : ℕ) < nTR + 1
            · simp [h, (π.symm ⟨i, h⟩).isLt]
            · simp [h] }
      have hσ_lt : ∀ {x : Fin nDim} (hx : (x : ℕ) < nTR + 1),
          σ_act x = ⟨(π ⟨x, hx⟩ : ℕ), by omega⟩ := fun hx ↦ by
        simp only [σ_act, Equiv.coe_fn_mk, hx, ↓reduceDIte]
      have hσ_ge : ∀ {x : Fin nDim} (hx : ¬ (x : ℕ) < nTR + 1),
          σ_act x = x := fun hx ↦ by simp only [σ_act, Equiv.coe_fn_mk, hx, ↓reduceDIte]
      have hσ_anti : Antitone (fun ℓ' : Fin nDim ↦
          ‖(if h : (σ_act ℓ' : ℕ) < nTR + 1 then g ⟨σ_act ℓ', h⟩ else 0)‖) := by
        intro a b hab
        dsimp only
        by_cases ha : (a : ℕ) < nTR + 1
        · by_cases hb : (b : ℕ) < nTR + 1
          · have ha' : (σ_act a : ℕ) < nTR + 1 := by rw [hσ_lt ha]; exact (π ⟨a, ha⟩).isLt
            have hb' : (σ_act b : ℕ) < nTR + 1 := by rw [hσ_lt hb]; exact (π ⟨b, hb⟩).isLt
            simp only [ha', hb', ↓reduceDIte]
            have ha_eq : (⟨(σ_act a : ℕ), ha'⟩ : Fin (nTR + 1)) = π ⟨a, ha⟩ := by
              ext; change (σ_act a : ℕ) = (π ⟨a, ha⟩ : ℕ); rw [hσ_lt ha]
            have hb_eq : (⟨(σ_act b : ℕ), hb'⟩ : Fin (nTR + 1)) = π ⟨b, hb⟩ := by
              ext; change (σ_act b : ℕ) = (π ⟨b, hb⟩ : ℕ); rw [hσ_lt hb]
            rw [ha_eq, hb_eq]
            exact hπ (Fin.mk_le_mk.mpr hab)
          · have ha' : (σ_act a : ℕ) < nTR + 1 := by rw [hσ_lt ha]; exact (π ⟨a, ha⟩).isLt
            have hb' : ¬ (σ_act b : ℕ) < nTR + 1 := by rw [hσ_ge hb]; exact hb
            simp only [ha', hb', ↓reduceDIte, norm_zero]
            exact norm_nonneg _
        · have hb : ¬ (b : ℕ) < nTR + 1 := by omega
          have ha' : ¬ (σ_act a : ℕ) < nTR + 1 := by rw [hσ_ge ha]; exact ha
          have hb' : ¬ (σ_act b : ℕ) < nTR + 1 := by rw [hσ_ge hb]; exact hb
          simp only [ha', hb', ↓reduceDIte, le_rfl]
      let ℓ' : Fin nDim := ⟨ℓ, by omega⟩
      rw [singularValueOf_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
      have hdiag := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin nDim) ℂ)
        (fun i : Fin nDim ↦ if h : (i : ℕ) < nTR + 1 then g ⟨i, h⟩ else 0) σ_act hσ_anti ℓ'
      dsimp only [D_ideal]
      rw [idealActiveChannel_def, hdiag]
      by_cases h : (ℓ : ℕ) < nTR + 1
      · have hlt : (σ_act ℓ' : ℕ) < nTR + 1 := by rw [hσ_lt h]; exact (π ⟨ℓ', h⟩).isLt
        simp only [hlt, h, ↓reduceDIte]
        congr 2; apply Fin.ext; change (σ_act ℓ' : ℕ) = (π ⟨ℓ, h⟩ : ℕ); rw [hσ_lt h]
      · have hge : ¬ (σ_act ℓ' : ℕ) < nTR + 1 := by rw [hσ_ge h]; exact h
        simp only [hge, h, ↓reduceDIte, norm_zero]
    let B : ℝ := Real.sqrt (frobeniusNormSq C_act)
    have hM_bdd : ∀ (k : ι) (ℓ : Fin Ns), singularValueOf (M_sub k) ℓ ≤ B := fun k ℓ ↦ by
      calc singularValueOf (M_sub k) ℓ ≤ singularValueOf (M_sub k) 0 :=
            singularValueOf_antitone _ (Nat.zero_le _)
        _ ≤ Real.sqrt (frobeniusNormSq (M_sub k)) := by
            have h0 := abs_singularValueOf_sub_le_sqrt_frobeniusNormSq (M_sub k) 0 0
            have hz : singularValueOf (0 : Matrix (Fin rRF) (Fin tRF) ℂ) 0 = 0 := by
              simp [singularValueOf_def]
            rw [hz, sub_zero, sub_zero, abs_of_nonneg (singularValueOf_nonneg _ _)] at h0
            exact h0
        _ ≤ B := Real.sqrt_le_sqrt (frobeniusNormSq_submatrix_le C_act (p k) (c k))
    have hsqrt : Filter.Tendsto (fun k ↦ Real.sqrt (frobeniusNormSq (H_eff_star k - M_sub k)))
        l (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp heff_err
    have hsqrt_le1 : ∀ᶠ k in l, Real.sqrt (frobeniusNormSq (H_eff_star k - M_sub k)) ≤ 1 :=
      (hsqrt.eventually (Metric.ball_mem_nhds 0 one_pos)).mono fun k hk ↦ by
        simp only [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hk
        exact hk.le
    have hMaj : Filter.Tendsto (fun k ↦ (Ptx / (σSq * Real.log 2)) * ((Ns : ℝ) * (2 * B + 1)) *
        Real.sqrt (frobeniusNormSq (H_eff_star k - M_sub k))) l (nhds 0) := by
      simpa only [mul_zero] using
        hsqrt.const_mul ((Ptx / (σSq * Real.log 2)) * ((Ns : ℝ) * (2 * B + 1)))
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hMaj
    filter_upwards [hcapR, hcapT, hsqrt_le1] with k hkR hkT h1
    rw [Real.norm_eq_abs]
    have hLip := abs_maxSpectralEfficiency_sub_le hσ hP (m₁ := Fin rRF) (n₁ := Fin tRF)
      (m₂ := Fin (max Ns (nTR + 1))) (n₂ := Fin (max Ns (nTR + 1)))
      (by simpa [Fintype.card_fin] using hNs_r) (by simpa [Fintype.card_fin] using hNs_t)
      (by simp) (by simp) (H_eff_star k) D_ideal
    refine hLip.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_
      (div_nonneg hP (mul_nonneg hσ.le (Real.log_pos (by norm_num)).le))
    have hsum_le : ∑ ℓ : Fin Ns,
        |(singularValueOf (H_eff_star k) ℓ) ^ 2 - (singularValueOf D_ideal ℓ) ^ 2| ≤
        ∑ _ℓ : Fin Ns, (2 * B + 1) * Real.sqrt (frobeniusNormSq (H_eff_star k - M_sub k)) := by
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      have hsv_eq : singularValueOf D_ideal ℓ = singularValueOf (M_sub k) ℓ :=
        (hD_sv ℓ).trans
          (singularValueOf_activeSubmatrix_eq hnIR hnTI g π hπ (p k) (c k)
            hkR hkT ℓ).symm
      rw [hsv_eq]
      refine (abs_singularValueOf_sq_sub_le_of_frobeniusNormSq (H_eff_star k) (M_sub k) ℓ).trans
        (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      have hsub := abs_singularValueOf_sub_le_sqrt_frobeniusNormSq (H_eff_star k) (M_sub k) ℓ
      have hHeff_le : singularValueOf (H_eff_star k) ℓ ≤ B + 1 := by
        linarith [(abs_le.mp hsub).2, hM_bdd k ℓ]
      linarith [hM_bdd k ℓ]
    refine hsum_le.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]
  have hR_TR : ∀ s₁ s₂ : Fin nTR, s₁ ≠ s₂ →
      AnglePairNonAliased ρ (P_TR.azR s₁) (P_TR.elR s₁) (P_TR.azR s₂) (P_TR.elR s₂) :=
    fun s₁ s₂ hne ↦ by
      have h := hAllR (Fin.castAdd nIR s₁) (Fin.castAdd nIR s₂) fun heq ↦
        hne (Fin.ext (by simpa [Fin.val_castAdd] using congrArg Fin.val heq))
      rwa [candidateRxAngles_castAdd, candidateRxAngles_castAdd] at h
  have hR_TR_IR : ∀ s : Fin nTR,
      AnglePairNonAliased ρ (P_TR.azR s) (P_TR.elR s)
        (P_IR.azR ⟨0, hnIR⟩) (P_IR.elR ⟨0, hnIR⟩) := fun s ↦ by
    have h := hAllR (Fin.castAdd nIR s) (Fin.natAdd nTR ⟨0, hnIR⟩) fun heq ↦ by
      have hv := congrArg Fin.val heq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    rwa [candidateRxAngles_castAdd, candidateRxAngles_natAdd] at h
  have hT_TR : ∀ s₁ s₂ : Fin nTR, s₁ ≠ s₂ →
      AnglePairNonAliased ρ (P_TR.azT s₁) (P_TR.elT s₁) (P_TR.azT s₂) (P_TR.elT s₂) :=
    fun s₁ s₂ hne ↦ by
      have h := hAllT (Fin.castAdd nTI s₁) (Fin.castAdd nTI s₂) fun heq ↦
        hne (Fin.ext (by simpa [Fin.val_castAdd] using congrArg Fin.val heq))
      rwa [candidateTxAngles_castAdd, candidateTxAngles_castAdd] at h
  have hT_TR_TI : ∀ s : Fin nTR,
      AnglePairNonAliased ρ (P_TR.azT s) (P_TR.elT s)
        (P_TI.azT ⟨0, hnTI⟩) (P_TI.elT ⟨0, hnTI⟩) := fun s ↦ by
    have h := hAllT (Fin.castAdd nTI s) (Fin.natAdd nTR ⟨0, hnTI⟩) fun heq ↦ by
      have hv := congrArg Fin.val heq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    rwa [candidateTxAngles_castAdd, candidateTxAngles_natAdd] at h
  have htot_lim := tendsto_maxSpectralEfficiency_adjustedTotalChannel hrPos hmPos htPos hrTop hmTop
    htTop hnIR hnTI hσ hP hrNs htNs hNonAlias hR_TR hR_TR_IR hT_TR hT_TR_TI
  simp_rw [← proposedTotalChannel_def] at htot_lim
  rw [← idealActiveChannel_def] at htot_lim
  refine ⟨heff_lim, ?_⟩
  have hsub := (heff_lim.sub htot_lim).abs
  rw [sub_self, abs_zero] at hsub
  exact hsub

end Papers.arxiv_2105_13647

end
