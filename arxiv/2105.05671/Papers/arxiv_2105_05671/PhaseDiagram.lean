module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadiusz Bochniak, Leszek Hadasz,
   Piotr Korcyl, Błażej Ruba, "Dynamics of a lattice 2-group gauge theory model",
   arXiv:2105.05671 (v2), https://arxiv.org/abs/2105.05671, DOI: 10.1007/JHEP09(2021)068.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05671.Duality

/-!
# Four-Corner Phase Diagram, RG Fixed Points, and Symmetry Restoration

This module formalizes the four renormalization-group fixed-point regimes of Section 2.4
(`main.tex:345-365`) and the analytical order-parameter scaling and phase-distinction laws of
Section 3.3 (`\label{sec:MC3}`, `main.tex:465-520`) of `arXiv:2105.05671v2`:
- Topological-sector Boltzmann state sums and expectations (`sectorStateSum`, `sectorPartitionFn`,
  `sectorExpectation`), and exact independence of $\langle P_\mu \rangle$ from both $J_2$ and the
  topological charge sector $Q$ (`sectorExpectation_polyakovLoopAvg_eq_wegner`, `main.tex:503`).
- Exact fixed-point laws for $\langle P_\mu \rangle$: $\langle P_\mu^2 \rangle_{s, 0, J_2} =
  V_\perp^{-1} \to 0$ at $J_1 = 0$ (`sectorExpectation_polyakovLoopAvg_sq_at_J1_zero`, Eq. (3.7))
  and $P_\mu = 1 > 0$ on the $J_1 = \infty$ flat-link manifold
  (`polyakovLoopAvg_eq_one_of_plaquette_eq_zero`, Eq. (3.8)).
- Exact fixed-point and symmetry-restoration laws for $\langle P_{\mu\nu} \rangle$:
  1. At $J_2 = 0$, for every $J_1 \in \mathbb{R}$ and every topological sector $s$,
     $\langle P_{\mu\nu}^2 \rangle_{s, J_1, 0} = V_\perp^{-1} \to 0$
     (`sectorExpectation_polyakovPlaneAvg_sq_at_J2_zero`, Eq. (3.9)).
  2. At $J_1 = 0$ in any topologically charged sector with $Q_\mu = -1$ (`s p.1.1 = true`),
     $\langle P_{\mu\nu}^2 \rangle_{s, 0, J_2} = V_\perp^{-1} \to 0$ for all $J_2 \in \mathbb{R}$
     (`sectorExpectation_polyakovPlaneAvg_sq_at_J1_zero_charged`) and also on the $J_2 = \infty$
     flat-cube manifold (`flatCubeExpectation_polyakovPlaneAvg_sq_charged`, `main.tex:345, 514`,
     Eq. (3.10)).
  3. On the $J_2 = \infty$ flat-cube manifold (`cubeObservable = 0`), $P_{\mu\nu} = 1 > 0$
     whenever either $Q_\mu = Q_\nu = 1$ (Eq. (3.11)) or all plaquettes vanish ($J_1 = \infty$, any
     sector $Q$, Eq. (3.12)) (`polyakovPlaneAvg_eq_one_of_cubeObservable_eq_zero`).

## Main declarations

- `sectorExpectation`, `sectorExpectation_polyakovLoopAvg_eq_wegner`,
  `sectorExpectation_polyakovLoopAvg_sq_at_J1_zero`, `polyakovLoopAvg_eq_one_of_plaquette_eq_zero`.
- `polyakovSurfaceSum_singleLinkMove_snd_self`,
  `polyakovPlane_singleLinkMove_snd_self_of_charged`, `polyakovPlaneAvg_sq_eq_sum`.
- `sectorExpectation_polyakovPlaneAvg_sq_at_J2_zero`,
  `sectorExpectation_polyakovPlaneAvg_sq_at_J1_zero_charged`,
  `flatCubeExpectation_polyakovPlaneAvg_sq_charged`,
  `polyakovPlaneAvg_eq_one_of_cubeObservable_eq_zero`.

## Source correspondence

- `main.tex:345-363`, `474-518`: all declarations above.

## Formalization Notes

None in the analytical RG fixed-point statements (numerical Monte Carlo curves and Table 1 at
intermediate couplings $(0.43, 0.46) \times (0.10, 1.10)$ are empirical simulation outputs; their
analytical RG fixed-point limits $(0, 0), (\infty, 0), (0, \infty), (\infty, \infty)$ and transverse
scaling laws $V_\perp^{-1/2} \propto L_3^{-1/2}$ are proved exactly here).
-/

@[expose] public section

namespace Papers.arxiv_2105_05671

/-! ### 1. Topological-Sector Expectations and $\langle P_\mu \rangle$ Fixed Points -/

instance instNonemptyTransverseHyperplane {D : ℕ} {L : Fin D → ℕ}
    (μ : Fin D) : Nonempty (TransverseHyperplane D L μ) :=
  ⟨⟨0, rfl⟩⟩

instance instNonemptyTransversePlaneComplement {D : ℕ} {L : Fin D → ℕ}
    (p : OrientedPair D) : Nonempty (TransversePlaneComplement D L p) :=
  ⟨⟨0, ⟨rfl, rfl⟩⟩⟩

/-- Indicator weight picking out a single topological sector $s$. -/
def sectorIndicator {D : ℕ} [DecidableEq (TopologicalSector D)] (s : TopologicalSector D)
    (s' : TopologicalSector D) : ℂ :=
  if s' = s then 1 else 0

@[simp]
theorem sectorIndicator_self {D : ℕ} [DecidableEq (TopologicalSector D)]
    (s : TopologicalSector D) : sectorIndicator s s = 1 := by
  simp [sectorIndicator]

/-- Unnormalized state sum restricted to fake-flat configurations in topological sector $s$. -/
noncomputable def sectorStateSum {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (s : TopologicalSector D) (J₁ J₂ : ℝ) (O : GaugeConfig D L → ℂ) : ℂ :=
  stateSum (sectorIndicator s) J₁ J₂ O

/-- Partition function restricted to topological sector $s$. -/
noncomputable def sectorPartitionFn {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (s : TopologicalSector D) (J₁ J₂ : ℝ) : ℂ :=
  partitionFn (D := D) (L := L) (sectorIndicator s) J₁ J₂

/-- Normalized Boltzmann expectation in topological sector $s$. -/
noncomputable def sectorExpectation {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (s : TopologicalSector D) (J₁ J₂ : ℝ) (O : GaugeConfig D L → ℂ) : ℂ :=
  expectation (sectorIndicator s) J₁ J₂ O

theorem sectorIndicator_def {D : ℕ} [DecidableEq (TopologicalSector D)]
    (s s' : TopologicalSector D) :
    sectorIndicator s s' = if s' = s then 1 else 0 := rfl

theorem sectorStateSum_def {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (s : TopologicalSector D) (J₁ J₂ : ℝ) (O : GaugeConfig D L → ℂ) :
    sectorStateSum s J₁ J₂ O = stateSum (sectorIndicator s) J₁ J₂ O := rfl

theorem sectorPartitionFn_def {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (s : TopologicalSector D) (J₁ J₂ : ℝ) :
    sectorPartitionFn (L := L) s J₁ J₂ = partitionFn (D := D) (L := L) (sectorIndicator s) J₁ J₂ :=
  rfl

theorem sectorExpectation_def {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (s : TopologicalSector D) (J₁ J₂ : ℝ) (O : GaugeConfig D L → ℂ) :
    sectorExpectation s J₁ J₂ O = expectation (sectorIndicator s) J₁ J₂ O := rfl

private lemma sum_eq_zero_of_involutive_neg {α : Type*} (S : Finset α) (T Tinv : α → α)
    (g : α → ℂ) (hmem1 : ∀ c ∈ S, T c ∈ S) (hmem2 : ∀ c ∈ S, Tinv c ∈ S)
    (hcan1 : ∀ c, Tinv (T c) = c) (hcan2 : ∀ c, T (Tinv c) = c)
    (hneg : ∀ c ∈ S, g (T c) = -g c) :
    ∑ c ∈ S, g c = 0 := by
  have hbij : ∑ c ∈ S, g c = ∑ c ∈ S, g (T c) := by
    symm
    refine Finset.sum_bij (fun c _ ↦ T c) hmem1 ?_ ?_ fun _ _ ↦ rfl
    · intro c₁ _ c₂ _ heq
      simpa [hcan1] using congrArg Tinv heq
    · intro c hc
      exact ⟨Tinv c, hmem2 c hc, hcan2 c⟩
  have h2 : ∑ c ∈ S, g c = -∑ c ∈ S, g c :=
    calc
      ∑ c ∈ S, g c = ∑ c ∈ S, g (T c) := hbij
      _ = ∑ c ∈ S, -g c := Finset.sum_congr rfl hneg
      _ = -∑ c ∈ S, g c := Finset.sum_neg_distrib g
  linear_combination h2 / 2

theorem sectorPartitionFn_pos {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (s : TopologicalSector D) (J₁ J₂ : ℝ) :
    0 < (sectorPartitionFn (L := L) s J₁ J₂).re ∧ sectorPartitionFn (L := L) s J₁ J₂ ≠ 0 := by
  unfold sectorPartitionFn
  simp_rw [partitionFn_def]
  have hfac := stateSum_factorization (L := L) (sectorIndicator s) J₁ J₂
    (O₁ := fun _ ↦ 1) (O₂ := fun _ ↦ 1) (fun _ _ _ ↦ rfl) ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  simp only [one_mul] at hfac
  have hsum : (∑ s' : TopologicalSector D, sectorIndicator s s' * sectorWeight (L := L)
      (fun _ ↦ 1) J₂ s') = ((realSectorPartitionWeight (L := L) J₂ s : ℝ) : ℂ) := by
    simp only [sectorIndicator, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, sectorWeight_def, faceSectorWeight_def, realSectorPartitionWeight_def, mul_one,
      ← Complex.ofReal_sum]
  rw [hfac, hsum]
  have hweg_eq : wegnerStateSum (D := D) (L := L) (fun _ ↦ 1) J₁ =
      ((∑ b : WegnerConfig D L, Real.exp (-J₁ * plaquetteAction (wegnerToLink b)) : ℝ) : ℂ) := by
    simp only [wegnerStateSum_def, mul_one, ← Complex.ofReal_sum]
  rw [hweg_eq]
  have hreal :
      ((2 ^ (Fintype.card (TorusSite D L) - 1) : ℂ) *
        ((∑ b : WegnerConfig D L, Real.exp (-J₁ * plaquetteAction (wegnerToLink b)) : ℝ) : ℂ) *
        ((realSectorPartitionWeight (L := L) J₂ s : ℝ) : ℂ)) =
      (((2 ^ (Fintype.card (TorusSite D L) - 1) : ℝ) *
        (∑ b : WegnerConfig D L, Real.exp (-J₁ * plaquetteAction (wegnerToLink b))) *
        realSectorPartitionWeight (L := L) J₂ s : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hreal]
  have hpos_prod : 0 < (2 ^ (Fintype.card (TorusSite D L) - 1) : ℝ) *
      (∑ b : WegnerConfig D L, Real.exp (-J₁ * plaquetteAction (wegnerToLink b))) *
      realSectorPartitionWeight (L := L) J₂ s := by
    have hpos_b : 0 < ∑ b : WegnerConfig D L,
        Real.exp (-J₁ * plaquetteAction (wegnerToLink b)) :=
      Finset.sum_pos (fun b _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hpos_w := realSectorPartitionWeight_pos (L := L) J₂ s
    positivity
  exact ⟨by rw [Complex.ofReal_re]; exact hpos_prod, by exact_mod_cast ne_of_gt hpos_prod⟩

/-- Exact factorization for $\langle P_\mu \rangle$ (`main.tex:503`): in every topological sector
$s$ and for all couplings $(J_1, J_2)$, $\langle P_\mu \rangle_{s, J_1, J_2}$ equals the Wegner
expectation $\langle P_\mu \rangle_{\mathrm{Wegner}}(J_1)$, independent of $J_2$ and $s$. -/
theorem sectorExpectation_polyakovLoopAvg_eq_wegner {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (s : TopologicalSector D) (J₁ J₂ : ℝ) (μ : Fin D) :
    sectorExpectation (L := L) s J₁ J₂ (fun cfg ↦ ((polyakovLoopAvg cfg.m μ : ℝ) : ℂ)) =
      wegnerExpectation (L := L) (fun m ↦ ((polyakovLoopAvg m μ : ℝ) : ℂ)) J₁ := by
  unfold sectorExpectation
  refine expectation_plaquette_eq_wegnerExpectation (L := L) (sectorIndicator s) J₁ J₂
    (O₁ := fun m ↦ ((polyakovLoopAvg m μ : ℝ) : ℂ)) ?_ ?_
  · intro m₁ m₂ hplaq
    simp [polyakovLoopAvg_eq_of_plaquette_eq hplaq μ]
  · simp only [sectorIndicator, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    have hcast : sectorWeight (L := L) (fun _ ↦ 1) J₂ s =
        ((realSectorPartitionWeight (L := L) J₂ s : ℝ) : ℂ) := by
      simp only [sectorWeight_def, faceSectorWeight_def, realSectorPartitionWeight_def, mul_one,
        ← Complex.ofReal_sum]
    rw [hcast]
    exact_mod_cast ne_of_gt (realSectorPartitionWeight_pos J₂ s)

/-- At $J_1 = \infty$ (`plaquette m = 0` everywhere), $P_\mu(m) = 1 > 0$ identically across all
sectors and volumes (`main.tex:330, 506`, Eq. (3.8)). -/
theorem polyakovLoopAvg_eq_one_of_plaquette_eq_zero {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    {m : LinkField D L} (hflat : ∀ p x, plaquette m p x = 0) (μ : Fin D) :
    polyakovLoopAvg m μ = 1 := by
  simp_rw [polyakovLoopAvg_def]
  have hconst : ∀ x : TransverseHyperplane D L μ,
      polyakovLoop m μ x.1 = polyakovLoop m μ 0 :=
    fun x ↦ polyakovLoop_eq_of_plaquette_eq_zero hflat μ x.1 0
  simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_ne : ((Fintype.card (TransverseHyperplane D L μ) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  rw [← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul, norm_polyakovLoop]

/-- At $J_1 = 0$ (`main.tex:503-505`, Eq. (3.7)), for every $J_2 \in \mathbb{R}$, every
topological sector $s$, and every $\mu$ with $L_\mu \ge 2$, $\langle P_\mu^2 \rangle_{s, 0, J_2}
= V_\perp^{-1}$. -/
theorem sectorExpectation_polyakovLoopAvg_sq_at_J1_zero {D : ℕ} {L : Fin D → ℕ}
    [∀ ν, NeZero (L ν)] (s : TopologicalSector D) (J₂ : ℝ) (μ : Fin D) (hLμ : 2 ≤ L μ) :
    sectorExpectation (L := L) s 0 J₂ (fun cfg ↦ (((polyakovLoopAvg cfg.m μ) ^ 2 : ℝ) : ℂ)) =
      (((Fintype.card (TransverseHyperplane D L μ) : ℝ)⁻¹ : ℝ) : ℂ) := by
  let cV : ℂ := ((Fintype.card (TransverseHyperplane D L μ) : ℕ) : ℂ)⁻¹ ^ 2
  have hsq : ∀ cfg : GaugeConfig D L,
      (((polyakovLoopAvg cfg.m μ) ^ 2 : ℝ) : ℂ) =
        cV * ∑ xy : TransverseHyperplane D L μ × TransverseHyperplane D L μ,
          polyakovLoop cfg.m μ xy.1.1 * (polyakovLoop cfg.m μ xy.2.1)⁻¹ := by
    intro cfg
    rw [Complex.ofReal_pow, polyakovLoopAvg_sq_eq_sum, Fintype.sum_prod_type]
  unfold sectorExpectation
  simp_rw [expectation_def]
  have hnum : stateSum (L := L) (sectorIndicator s) 0 J₂
      (fun cfg ↦ (((polyakovLoopAvg cfg.m μ) ^ 2 : ℝ) : ℂ)) =
      cV * ((Fintype.card (TransverseHyperplane D L μ) : ℂ) *
        sectorPartitionFn (L := L) s 0 J₂) := by
    simp_rw [stateSum_def]
    simp only [hsq]
    have hpull : ∀ cfg : GaugeConfig D L,
        sectorIndicator s (sectorOfLink cfg.m) *
          ((Real.exp (-totalAction 0 J₂ cfg) : ℝ) : ℂ) *
          (cV * ∑ xy : TransverseHyperplane D L μ × TransverseHyperplane D L μ,
            polyakovLoop cfg.m μ xy.1.1 * (polyakovLoop cfg.m μ xy.2.1)⁻¹) =
        cV * ∑ xy : TransverseHyperplane D L μ × TransverseHyperplane D L μ,
          sectorIndicator s (sectorOfLink cfg.m) *
            ((Real.exp (-totalAction 0 J₂ cfg) : ℝ) : ℂ) *
            (polyakovLoop cfg.m μ xy.1.1 * (polyakovLoop cfg.m μ xy.2.1)⁻¹) := by
      intro cfg
      rw [← mul_assoc, mul_comm _ cV, mul_assoc, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun cfg _ ↦ hpull cfg, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    have hoff : ∀ (x y : TransverseHyperplane D L μ), x ≠ y →
        (∑ cfg ∈ fakeFlatFinset D L,
          sectorIndicator s (sectorOfLink cfg.m) *
            ((Real.exp (-totalAction 0 J₂ cfg) : ℝ) : ℂ) *
            (polyakovLoop cfg.m μ x.1 * (polyakovLoop cfg.m μ y.1)⁻¹)) = 0 := by
      intro x y hne
      let T : GaugeConfig D L → GaugeConfig D L := singleLinkMove μ x.1 1
      let Tinv : GaugeConfig D L → GaugeConfig D L := singleLinkMove μ x.1 (-1)
      let g : GaugeConfig D L → ℂ := fun cfg ↦
        sectorIndicator s (sectorOfLink cfg.m) *
          ((Real.exp (-totalAction 0 J₂ cfg) : ℝ) : ℂ) *
          (polyakovLoop cfg.m μ x.1 * (polyakovLoop cfg.m μ y.1)⁻¹)
      refine sum_eq_zero_of_involutive_neg (fakeFlatFinset D L) T Tinv g
        (fun cfg hcfg ↦ (mem_fakeFlatFinset _).mpr
          (isFakeFlat_linkMove _ ((mem_fakeFlatFinset _).mp hcfg)))
        (fun cfg hcfg ↦ (mem_fakeFlatFinset _).mpr
          (isFakeFlat_linkMove _ ((mem_fakeFlatFinset _).mp hcfg)))
        (fun c ↦ singleLinkMove_neg_self μ x.1 1 c)
        (fun c ↦ by simpa using singleLinkMove_neg_self μ x.1 (-1) c) ?_
      intro cfg hcfg
      rw [mem_fakeFlatFinset] at hcfg
      have hsec_T : sectorOfLink (T cfg).m = sectorOfLink cfg.m := sectorOfLink_linkMove _ cfg
      have hact_T : totalAction 0 J₂ (T cfg) = totalAction 0 J₂ cfg := by
        simp [totalAction_def, T, singleLinkMove_def, cubeAction_linkMove _ hcfg]
      have hpx : polyakovLoop (T cfg).m μ x.1 = -polyakovLoop cfg.m μ x.1 := by
        have hps : polyakovSum (T cfg).m μ x.1 = polyakovSum cfg.m μ x.1 + 2 := by
          unfold T
          simp_rw [polyakovSum_def, singleLinkMove_def]
          simp only [linkMove_m, true_and, Finset.sum_add_distrib]
          congr 1
          have huniq : ∀ j : Fin (L μ),
              (x.1 + (j : ℕ) • unitVec L μ = x.1) ↔ j = ⟨0, by omega⟩ := by
            intro j
            constructor
            · intro hj
              have hc := congrFun hj μ
              rw [shift_unitVec_eq_withCoord, withCoord_same, x.2, zero_add] at hc
              have hv := congrArg ZMod.val hc
              rw [ZMod.val_cast_of_lt j.isLt, ZMod.val_zero] at hv
              exact Fin.ext hv
            · rintro rfl
              simp
          have hterm : ∀ j : Fin (L μ),
              2 * (if x.1 + (j : ℕ) • unitVec L μ = x.1 then (1 : ZMod 4) else 0) =
              if j = ⟨0, by omega⟩ then 2 else 0 := by
            intro j
            by_cases hj : j = ⟨0, by omega⟩
            · subst hj
              simp
            · have hs : x.1 + (j : ℕ) • unitVec L μ ≠ x.1 := fun h ↦ hj ((huniq j).mp h)
              simp only [hs, hj, ite_false, mul_zero]
          simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [polyakovLoop_eq_I_pow, polyakovLoop_eq_I_pow, hps, I_pow_zmod4_add]
        have hv2 : (2 : ZMod 4).val = 2 := rfl
        rw [hv2, Complex.I_sq]
        ring
      have hpy : polyakovLoop (T cfg).m μ y.1 = polyakovLoop cfg.m μ y.1 := by
        have hps : polyakovSum (T cfg).m μ y.1 = polyakovSum cfg.m μ y.1 := by
          unfold T
          simp_rw [polyakovSum_def, singleLinkMove_def]
          simp only [linkMove_m, true_and, Finset.sum_add_distrib, add_eq_left]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne_site : y.1 + (j : ℕ) • unitVec L μ ≠ x.1 := by
            intro heq
            apply hne
            apply Subtype.ext
            funext ν
            by_cases hν : ν = μ
            · subst hν
              rw [x.2, y.2]
            · have hc := congrFun heq ν
              simp only [Pi.add_apply, Pi.smul_apply, unitVec_apply_ne L hν, smul_zero,
                add_zero] at hc
              exact hc.symm
          simp only [hne_site, ite_false, mul_zero]
        rw [polyakovLoop_eq_I_pow, polyakovLoop_eq_I_pow, hps]
      simp only [g, hsec_T, hact_T, hpx, hpy]
      ring
    have hrow : ∀ x : TransverseHyperplane D L μ,
        (∑ y : TransverseHyperplane D L μ,
          ∑ cfg ∈ fakeFlatFinset D L,
            sectorIndicator s (sectorOfLink cfg.m) *
              ((Real.exp (-totalAction 0 J₂ cfg) : ℝ) : ℂ) *
              (polyakovLoop cfg.m μ x.1 * (polyakovLoop cfg.m μ y.1)⁻¹)) =
        sectorPartitionFn (L := L) s 0 J₂ := by
      intro x
      rw [Finset.sum_eq_single x]
      · unfold sectorPartitionFn
        simp_rw [partitionFn_def, stateSum_def]
        refine Finset.sum_congr rfl fun cfg _ ↦ ?_
        have hne0 : polyakovLoop cfg.m μ x.1 ≠ 0 := by
          intro h0
          have hn := norm_polyakovLoop cfg.m μ x.1
          rw [h0, norm_zero] at hn
          norm_num at hn
        rw [mul_inv_cancel₀ hne0]
      · intro y _ hyx
        exact hoff x y hyx.symm
      · intro habs
        exact absurd (Finset.mem_univ x) habs
    simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hnum]
  change (cV * ((Fintype.card (TransverseHyperplane D L μ) : ℂ) *
        sectorPartitionFn (L := L) s 0 J₂)) /
      sectorPartitionFn (L := L) s 0 J₂ =
    (((Fintype.card (TransverseHyperplane D L μ) : ℝ)⁻¹ : ℝ) : ℂ)
  have hp_ne := (sectorPartitionFn_pos (L := L) s 0 J₂).2
  have hc_ne : ((Fintype.card (TransverseHyperplane D L μ) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  rw [← mul_assoc, mul_div_assoc, div_self hp_ne, mul_one]
  simp only [cV]
  push_cast
  field_simp [hc_ne]

/-! ### 2. Polyakov-Surface Fixed Points and Electric 2-Form Symmetry Restoration -/

private lemma parallelTransport_add_two_mul {D : ℕ} {L : Fin D → ℕ}
    (m ψ : LinkField D L) (z : TorusSite D L) (steps : List (Fin D × Bool)) :
    parallelTransport (fun μ x ↦ m μ x + 2 * ψ μ x) z steps = parallelTransport m z steps := by
  induction steps generalizing z with
  | nil => rfl
  | cons s rest ih =>
    rw [parallelTransport_cons, parallelTransport_cons, ih]
    congr 1
    simp_rw [stepFactor_def]
    cases s.2
    · simp
    · simp

private lemma zmod_val_neg_one_succ (n : ℕ) [NeZero n] :
    (-1 : ZMod n).val + 1 = n := by
  have hlt : (-1 : ZMod n).val < n := ZMod.val_lt (-1)
  by_contra hne
  have hlt' : (-1 : ZMod n).val + 1 < n := by omega
  have hcast : (((-1 : ZMod n).val + 1 : ℕ) : ZMod n) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, neg_add_cancel]
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_cast_of_lt hlt', ZMod.val_zero] at hval
  omega

private lemma parallelTransport_replicate_false_eq_zmod4Sign_sum {D : ℕ} {L : Fin D → ℕ}
    (m : LinkField D L) (x : TorusSite D L) (μ : Fin D) (k : ℕ) :
    parallelTransport m (x + k • unitVec L μ) (List.replicate k (μ, false)) =
      zmod4Sign (∑ i ∈ Finset.range k, m μ (x + i • unitVec L μ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, parallelTransport_cons, Finset.sum_range_succ, zmod4Sign_add]
    have hsite : stepSite (x + (k + 1) • unitVec L μ) (μ, false) = x + k • unitVec L μ := by
      simp only [stepSite_def, Bool.false_eq_true, ite_false, succ_nsmul]
      abel
    have hfac : stepFactor m (x + (k + 1) • unitVec L μ) (μ, false) =
        zmod4Sign (m μ (x + k • unitVec L μ)) := by
      simp only [stepFactor_def, Bool.false_eq_true, ite_false, succ_nsmul, ← add_assoc,
        add_sub_cancel_right]
    rw [hsite, hfac, ih, mul_comm]

/-- Exact transformation law of $\Sigma_{\mu\nu}(x)$ under `singleLinkMove p.1.2 x 1` at the
basepoint $x$: shifts $\Sigma_{\mu\nu}(x)$ by $(Q_\mu - 1)(-1)^{m_\nu(x)}$. -/
theorem polyakovSurfaceSum_singleLinkMove_snd_self {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    {cfg : GaugeConfig D L} (hff : IsFakeFlat cfg) (p : OrientedPair D) (x : TorusSite D L) :
    polyakovSurfaceSum (singleLinkMove p.1.2 x 1 cfg) x p (canonicalPlanePathSystem x p) =
      polyakovSurfaceSum cfg x p (canonicalPlanePathSystem x p) +
        (zmod4Sign (polyakovSum cfg.m p.1.1 x) - 1) * zmod4Sign (cfg.m p.1.2 x) := by
  let ψ : LinkField D L := fun ρ y ↦ if ρ = p.1.2 ∧ y = x then 1 else 0
  change polyakovSurfaceSum (linkMove ψ cfg) x p (canonicalPlanePathSystem x p) = _
  simp_rw [polyakovSurfaceSum_def]
  simp only [linkMove_m, parallelTransport_add_two_mul]
  have hn_eq : ∀ y : TorusSite D L, (linkMove ψ cfg).n p y =
      cfg.n p y + linkMoveFaceShift cfg.m ψ p y := fun _ ↦ rfl
  simp only [hn_eq, mul_add, Finset.sum_add_distrib]
  congr 1
  have hne12 : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  have hshift : ∀ ab : ZMod (L p.1.1) × ZMod (L p.1.2),
      linkMoveFaceShift cfg.m ψ p (planeSite x p ab.1 ab.2) =
        (if ab = (-1, 0) then
          zmod4Sign (cfg.m p.1.1 (planeSite x p (-1) 0)) * zmod4Sign (cfg.m p.1.2 x)
        else 0) -
        (if ab = (0, 0) then zmod4Sign (cfg.m p.1.2 x) else 0) := by
    intro ⟨a, b⟩
    have hcov : linkMoveFaceShift cfg.m ψ p (planeSite x p a b) =
        zmod4Sign (cfg.m p.1.1 (planeSite x p a b)) *
          (zmod4Sign (cfg.m p.1.2 (planeSite x p a b + unitVec L p.1.1)) *
            ψ p.1.2 (planeSite x p a b + unitVec L p.1.1)) -
        zmod4Sign (cfg.m p.1.2 (planeSite x p a b)) * ψ p.1.2 (planeSite x p a b) := by
      simp_rw [linkMoveFaceShift_def]
      have hplaq := zmod4Sign_add_eq_of_sub_even (hff.isFakeFlatLink p (planeSite x p a b))
      have hψ1 : ∀ z, ψ p.1.1 z = 0 := fun z ↦ by simp [ψ, hne12]
      rw [hψ1, hψ1, mul_zero, mul_zero, zero_add, sub_zero, ← hplaq, zmod4Sign_add, mul_assoc]
    rw [hcov, ← planeSite_add_one_fst]
    have heq1 : (planeSite x p (a + 1) b = x) ↔ (a, b) = (-1, 0) := by
      rw [planeSite_eq_base_iff, Prod.mk.injEq]
      exact ⟨fun ⟨ha, hb⟩ ↦ ⟨eq_neg_of_add_eq_zero_left ha, hb⟩,
        fun ⟨ha, hb⟩ ↦ ⟨by rw [ha, neg_add_cancel], hb⟩⟩
    have heq0 : (planeSite x p a b = x) ↔ (a, b) = (0, 0) := by
      rw [planeSite_eq_base_iff, Prod.mk.injEq]
    congr 1
    · by_cases h1 : (a, b) = (-1, 0)
      · have hab : a = -1 ∧ b = 0 := Prod.mk.inj h1
        rcases hab with ⟨rfl, rfl⟩
        simp [ψ]
      · have hs1 : planeSite x p (a + 1) b ≠ x := fun h ↦ h1 (heq1.mp h)
        simp [ψ, hs1, h1]
    · by_cases h0 : (a, b) = (0, 0)
      · have hs0 : planeSite x p a b = x := heq0.mpr h0
        simp [ψ, hs0, h0]
      · have hs0 : planeSite x p a b ≠ x := fun h ↦ h0 (heq0.mp h)
        simp [ψ, hs0, h0]
  simp only [hshift, mul_sub, Finset.sum_sub_distrib]
  have hsum1 :
      (∑ ab : ZMod (L p.1.1) × ZMod (L p.1.2),
        parallelTransport cfg.m (planeSite x p ab.1 ab.2)
          ((canonicalPlanePathSystem x p).steps ab.1 ab.2) *
        if ab = (-1, 0) then
          zmod4Sign (cfg.m p.1.1 (planeSite x p (-1) 0)) * zmod4Sign (cfg.m p.1.2 x)
        else 0) =
      zmod4Sign (polyakovSum cfg.m p.1.1 x) * zmod4Sign (cfg.m p.1.2 x) := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    set r : ℕ := (-1 : ZMod (L p.1.1)).val
    have hsteps : (canonicalPlanePathSystem x p).steps (-1) 0 =
        List.replicate r (p.1.1, false) := by
      simp [r]
    have hsite : planeSite x p (-1) 0 = x + r • unitVec L p.1.1 := by
      simp [planeSite_def, r]
    rw [hsteps, hsite, parallelTransport_replicate_false_eq_zmod4Sign_sum, ← mul_assoc,
      ← zmod4Sign_add, ← Finset.sum_range_succ, zmod_val_neg_one_succ (L p.1.1),
      ← Fin.sum_univ_eq_sum_range]
    rfl
  have hsum0 :
      (∑ ab : ZMod (L p.1.1) × ZMod (L p.1.2),
        parallelTransport cfg.m (planeSite x p ab.1 ab.2)
          ((canonicalPlanePathSystem x p).steps ab.1 ab.2) *
        if ab = (0, 0) then zmod4Sign (cfg.m p.1.2 x) else 0) =
      zmod4Sign (cfg.m p.1.2 x) := by
    simp [mul_ite]
  rw [hsum1, hsum0]
  ring

/-- In any topologically charged sector with $Q_\mu = -1$ (`sectorOfLink cfg.m p.1.1 = true`),
`singleLinkMove p.1.2 x 1` flips the sign of $p_{\mu\nu}(x)$ (`main.tex:345, 514`). -/
theorem polyakovPlane_singleLinkMove_snd_self_of_charged {D : ℕ} {L : Fin D → ℕ}
    [∀ ν, NeZero (L ν)] {cfg : GaugeConfig D L} (hff : IsFakeFlat cfg) (p : OrientedPair D)
    (hQ : sectorOfLink cfg.m p.1.1 = true) (x : TorusSite D L) :
    polyakovPlane (singleLinkMove p.1.2 x 1 cfg) p x = -polyakovPlane cfg p x := by
  have htwo0 : 2 * polyakovSum cfg.m p.1.1 0 = 2 := by
    have hodd : (polyakovSum cfg.m p.1.1 0).val % 2 = 1 := of_decide_eq_true hQ
    have hgen : ∀ z : ZMod 4, z.val % 2 = 1 → 2 * z = 2 := by decide
    exact hgen (polyakovSum cfg.m p.1.1 0) hodd
  have htwox : 2 * polyakovSum cfg.m p.1.1 x = 2 := by
    rw [two_mul_polyakovSum_eq_of_isFakeFlatLink hff.isFakeFlatLink p.1.1 x 0, htwo0]
  have hshift2 :
      (zmod4Sign (polyakovSum cfg.m p.1.1 x) - 1) * zmod4Sign (cfg.m p.1.2 x) = 2 := by
    have hgen : ∀ a b : ZMod 4, 2 * a = 2 → (zmod4Sign a - 1) * zmod4Sign b = 2 := by decide
    exact hgen (polyakovSum cfg.m p.1.1 x) (cfg.m p.1.2 x) htwox
  simp_rw [polyakovPlane_def]
  rw [polyakovPlaneWith_eq_I_pow, polyakovPlaneWith_eq_I_pow,
    polyakovSurfaceSum_singleLinkMove_snd_self hff p x, hshift2, I_pow_zmod4_add]
  have hv2 : (2 : ZMod 4).val = 2 := rfl
  rw [hv2, Complex.I_sq]
  ring

/-- For distinct transverse plane basepoints $x \neq y$, `singleLinkMove p.1.2 x.1 1` leaves
$p_{\mu\nu}(y.1)$ completely unchanged. -/
theorem polyakovPlane_singleLinkMove_snd_ne {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (cfg : GaugeConfig D L) (p : OrientedPair D)
    {x y : TransversePlaneComplement D L p} (hne : x ≠ y) :
    polyakovPlane (singleLinkMove p.1.2 x.1 1 cfg) p y.1 = polyakovPlane cfg p y.1 := by
  simp_rw [polyakovPlane_def, polyakovPlaneWith_def]
  have hsum :
      polyakovSurfaceSum (singleLinkMove p.1.2 x.1 1 cfg) y.1 p
        (canonicalPlanePathSystem y.1 p) =
      polyakovSurfaceSum cfg y.1 p (canonicalPlanePathSystem y.1 p) := by
    let ψ : LinkField D L := fun ρ z ↦ if ρ = p.1.2 ∧ z = x.1 then 1 else 0
    change polyakovSurfaceSum (linkMove ψ cfg) y.1 p (canonicalPlanePathSystem y.1 p) = _
    simp_rw [polyakovSurfaceSum_def]
    simp only [linkMove_m, parallelTransport_add_two_mul]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
    congr 1
    -- Show linkMoveFaceShift vanishes on the (μ, ν)-plane through y.1
    have hnot_in_plane : ∀ z : TorusSite D L,
        (∀ ρ : Fin D, ρ ≠ p.1.1 → ρ ≠ p.1.2 → z ρ = y.1 ρ) → z ≠ x.1 := by
      intro z hz heq
      apply hne
      apply Subtype.ext
      funext ρ
      by_cases h1 : ρ = p.1.1
      · subst h1
        rw [x.2.1, y.2.1]
      · by_cases h2 : ρ = p.1.2
        · subst h2
          rw [x.2.2, y.2.2]
        · exact (congrFun heq ρ).symm.trans (hz ρ h1 h2)
    have hbase : ∀ (c : ZMod (L p.1.1)) (d : ZMod (L p.1.2)) (ρ : Fin D),
        ρ ≠ p.1.1 → ρ ≠ p.1.2 → (planeSite y.1 p c d) ρ = y.1 ρ := by
      intro c d ρ h1 h2
      simp [planeSite_def, unitVec_apply_ne L h1, unitVec_apply_ne L h2]
    have hz0 : planeSite y.1 p a b ≠ x.1 := hnot_in_plane _ (hbase a b)
    have hz1 : planeSite y.1 p a b + unitVec L p.1.1 ≠ x.1 := by
      rw [← planeSite_add_one_fst]
      exact hnot_in_plane _ (hbase (a + 1) b)
    have hz2 : planeSite y.1 p a b + unitVec L p.1.2 ≠ x.1 := by
      rw [← planeSite_add_one_snd]
      exact hnot_in_plane _ (hbase a (b + 1))
    have hshift0 : linkMoveFaceShift cfg.m ψ p (planeSite y.1 p a b) = 0 := by
      simp_rw [linkMoveFaceShift_def]
      simp [ψ, hz0, hz1, hz2]
    change cfg.n p (planeSite y.1 p a b) + linkMoveFaceShift cfg.m ψ p (planeSite y.1 p a b) =
      cfg.n p (planeSite y.1 p a b)
    rw [hshift0, add_zero]
  rw [hsum]

private lemma polyakovPlane_mul_self {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    {cfg : GaugeConfig D L} (hff : IsFakeFlat cfg) (p : OrientedPair D) (z : TorusSite D L) :
    polyakovPlane cfg p z * polyakovPlane cfg p z = 1 := by
  simp_rw [polyakovPlane_def]
  rcases polyakovPlaneWith_eq_one_or_neg_one hff z p (canonicalPlanePathSystem z p) with h1 | hm1
  · rw [h1, mul_one]
  · rw [hm1]
    ring

/-- Squared averaged Polyakov plane expansion on fake-flat configurations:
$P_{\mu\nu}^2 = V_\perp^{-2} \sum_{x, y} p_{\mu\nu}(x) p_{\mu\nu}(y)$. -/
theorem polyakovPlaneAvg_sq_eq_sum {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    {cfg : GaugeConfig D L} (hff : IsFakeFlat cfg) (p : OrientedPair D) :
    (((polyakovPlaneAvg cfg p) ^ 2 : ℝ) : ℂ) =
      ((Fintype.card (TransversePlaneComplement D L p) : ℕ) : ℂ)⁻¹ ^ 2 *
        ∑ xy : TransversePlaneComplement D L p × TransversePlaneComplement D L p,
          polyakovPlane cfg p xy.1.1 * polyakovPlane cfg p xy.2.1 := by
  simp_rw [polyakovPlaneAvg_def]
  set z : ℂ := ((Fintype.card (TransversePlaneComplement D L p) : ℕ) : ℂ)⁻¹ *
    ∑ x : TransversePlaneComplement D L p, polyakovPlane cfg p x.1
  have hz_conj : starRingEnd ℂ z = z := by
    simp only [z, map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases polyakovPlaneWith_eq_one_or_neg_one hff x.1 p (canonicalPlanePathSystem x.1 p) with
      h1 | hm1
    · change starRingEnd ℂ (polyakovPlaneWith cfg x.1 p _) = polyakovPlaneWith cfg x.1 p _
      rw [h1, map_one]
    · change starRingEnd ℂ (polyakovPlaneWith cfg x.1 p _) = polyakovPlaneWith cfg x.1 p _
      rw [hm1, map_neg, map_one]
  have hnorm_sq : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * z := by
    have hcm := Complex.mul_conj z
    rw [hz_conj, Complex.normSq_eq_norm_sq] at hcm
    exact hcm.symm
  rw [hnorm_sq]
  simp only [z]
  rw [Fintype.sum_prod_type]
  calc
    (((Fintype.card (TransversePlaneComplement D L p) : ℕ) : ℂ)⁻¹ *
        ∑ x : TransversePlaneComplement D L p, polyakovPlane cfg p x.1) *
      (((Fintype.card (TransversePlaneComplement D L p) : ℕ) : ℂ)⁻¹ *
        ∑ y : TransversePlaneComplement D L p, polyakovPlane cfg p y.1) =
      ((Fintype.card (TransversePlaneComplement D L p) : ℕ) : ℂ)⁻¹ ^ 2 *
        ((∑ x : TransversePlaneComplement D L p, polyakovPlane cfg p x.1) *
          ∑ y : TransversePlaneComplement D L p, polyakovPlane cfg p y.1) := by ring
    _ = ((Fintype.card (TransversePlaneComplement D L p) : ℕ) : ℂ)⁻¹ ^ 2 *
        ∑ x : TransversePlaneComplement D L p, ∑ y : TransversePlaneComplement D L p,
          polyakovPlane cfg p x.1 * polyakovPlane cfg p y.1 := by
      congr 1
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _

/-- At $J_2 = 0$ (`main.tex:496, 513`, Eq. (3.9)), for every $J_1 \in \mathbb{R}$ and every
topological sector $s$, $\langle P_{\mu\nu}^2 \rangle_{s, J_1, 0} = V_\perp^{-1}$. -/
theorem sectorExpectation_polyakovPlaneAvg_sq_at_J2_zero {D : ℕ} {L : Fin D → ℕ}
    [∀ ν, NeZero (L ν)] (s : TopologicalSector D) (J₁ : ℝ) (p : OrientedPair D) :
    sectorExpectation (L := L) s J₁ 0 (fun cfg ↦ (((polyakovPlaneAvg cfg p) ^ 2 : ℝ) : ℂ)) =
      (((Fintype.card (TransversePlaneComplement D L p) : ℝ)⁻¹ : ℝ) : ℂ) := by
  let cV : ℂ := ((Fintype.card (TransversePlaneComplement D L p) : ℕ) : ℂ)⁻¹ ^ 2
  unfold sectorExpectation
  simp_rw [expectation_def]
  have hnum : stateSum (L := L) (sectorIndicator s) J₁ 0
      (fun cfg ↦ (((polyakovPlaneAvg cfg p) ^ 2 : ℝ) : ℂ)) =
      cV * ((Fintype.card (TransversePlaneComplement D L p) : ℂ) *
        sectorPartitionFn (L := L) s J₁ 0) := by
    simp_rw [stateSum_def]
    have hcongr : ∀ cfg ∈ fakeFlatFinset D L,
        sectorIndicator s (sectorOfLink cfg.m) *
          ((Real.exp (-totalAction J₁ 0 cfg) : ℝ) : ℂ) *
          (((polyakovPlaneAvg cfg p) ^ 2 : ℝ) : ℂ) =
        cV * ∑ xy : TransversePlaneComplement D L p × TransversePlaneComplement D L p,
          sectorIndicator s (sectorOfLink cfg.m) *
            ((Real.exp (-totalAction J₁ 0 cfg) : ℝ) : ℂ) *
            (polyakovPlane cfg p xy.1.1 * polyakovPlane cfg p xy.2.1) := by
      intro cfg hcfg
      rw [mem_fakeFlatFinset] at hcfg
      rw [polyakovPlaneAvg_sq_eq_sum hcfg p]
      change sectorIndicator s (sectorOfLink cfg.m) *
          ((Real.exp (-totalAction J₁ 0 cfg) : ℝ) : ℂ) * (cV * _) = _
      rw [← mul_assoc, mul_comm _ cV, mul_assoc, Finset.mul_sum]
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    have hoff : ∀ (x y : TransversePlaneComplement D L p), x ≠ y →
        (∑ cfg ∈ fakeFlatFinset D L,
          sectorIndicator s (sectorOfLink cfg.m) *
            ((Real.exp (-totalAction J₁ 0 cfg) : ℝ) : ℂ) *
            (polyakovPlane cfg p x.1 * polyakovPlane cfg p y.1)) = 0 := by
      intro x y hne
      let T : GaugeConfig D L → GaugeConfig D L := singleFaceMove p x.1 2
      let g : GaugeConfig D L → ℂ := fun cfg ↦
        sectorIndicator s (sectorOfLink cfg.m) *
          ((Real.exp (-totalAction J₁ 0 cfg) : ℝ) : ℂ) *
          (polyakovPlane cfg p x.1 * polyakovPlane cfg p y.1)
      have hev : IsEvenFaceField (fun q z ↦ if q = p ∧ z = x.1 then (2 : ZMod 4) else 0) := by
        intro q z
        dsimp only
        split_ifs
        · decide
        · simp
      have hmem : ∀ cfg ∈ fakeFlatFinset D L, T cfg ∈ fakeFlatFinset D L := by
        intro cfg hcfg
        rw [mem_fakeFlatFinset] at hcfg ⊢
        simp only [T, singleFaceMove_def]
        exact isFakeFlat_faceMove hev hcfg
      refine sum_eq_zero_of_involutive_neg (fakeFlatFinset D L) T T g hmem hmem
        (fun c ↦ singleFaceMove_two_self p x.1 c) (fun c ↦ singleFaceMove_two_self p x.1 c) ?_
      intro cfg _
      have hact : totalAction J₁ 0 (T cfg) = totalAction J₁ 0 cfg := by
        simp [totalAction_def, T, singleFaceMove_def]
      have hpx : polyakovPlane (T cfg) p x.1 = -polyakovPlane cfg p x.1 := by
        have hps : polyakovSurfaceSum (T cfg) x.1 p (canonicalPlanePathSystem x.1 p) =
            polyakovSurfaceSum cfg x.1 p (canonicalPlanePathSystem x.1 p) + 2 := by
          simp_rw [polyakovSurfaceSum_def, T, singleFaceMove_def, faceMove_def]
          simp only [Pi.add_apply, true_and, mul_add, Finset.sum_add_distrib]
          congr 1
          have hterm : ∀ ab : ZMod (L p.1.1) × ZMod (L p.1.2),
              parallelTransport cfg.m (planeSite x.1 p ab.1 ab.2)
                ((canonicalPlanePathSystem x.1 p).steps ab.1 ab.2) *
              (if planeSite x.1 p ab.1 ab.2 = x.1 then (2 : ZMod 4) else 0) =
              if ab = (0, 0) then 2 else 0 := by
            intro ⟨a, b⟩
            have heq0 : (planeSite x.1 p a b = x.1) ↔ (a, b) = (0, 0) := by
              rw [planeSite_eq_base_iff, Prod.mk.injEq]
            by_cases hab : (a, b) = (0, 0)
            · have hs0 : planeSite x.1 p a b = x.1 := heq0.mpr hab
              have hab' : a = 0 ∧ b = 0 := Prod.mk.inj hab
              rcases hab' with ⟨rfl, rfl⟩
              simp [hs0]
            · have hs0 : planeSite x.1 p a b ≠ x.1 := fun h ↦ hab (heq0.mp h)
              simp [hs0, hab]
          simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        simp_rw [polyakovPlane_def]
        rw [polyakovPlaneWith_eq_I_pow, polyakovPlaneWith_eq_I_pow, hps, I_pow_zmod4_add]
        have hv2 : (2 : ZMod 4).val = 2 := rfl
        rw [hv2, Complex.I_sq]
        ring
      have hpy : polyakovPlane (T cfg) p y.1 = polyakovPlane cfg p y.1 := by
        simp_rw [polyakovPlane_def, polyakovPlaneWith_def]
        have hps : polyakovSurfaceSum (T cfg) y.1 p (canonicalPlanePathSystem y.1 p) =
            polyakovSurfaceSum cfg y.1 p (canonicalPlanePathSystem y.1 p) := by
          simp_rw [polyakovSurfaceSum_def, T, singleFaceMove_def, faceMove_def]
          refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
          congr 1
          have hne_site : planeSite y.1 p a b ≠ x.1 := by
            intro heq
            apply hne
            apply Subtype.ext
            funext ρ
            by_cases h1 : ρ = p.1.1
            · subst h1
              rw [x.2.1, y.2.1]
            · by_cases h2 : ρ = p.1.2
              · subst h2
                rw [x.2.2, y.2.2]
              · have hc := congrFun heq ρ
                simp only [planeSite_def, Pi.add_apply, Pi.smul_apply, unitVec_apply_ne L h1,
                  unitVec_apply_ne L h2, smul_zero, add_zero] at hc
                exact hc.symm
          simp [hne_site]
        rw [hps]
      have hsec_T : sectorOfLink (T cfg).m = sectorOfLink cfg.m := rfl
      simp only [g, hsec_T, hact, hpx, hpy]
      ring
    have hrow : ∀ x : TransversePlaneComplement D L p,
        (∑ y : TransversePlaneComplement D L p,
          ∑ cfg ∈ fakeFlatFinset D L,
            sectorIndicator s (sectorOfLink cfg.m) *
              ((Real.exp (-totalAction J₁ 0 cfg) : ℝ) : ℂ) *
              (polyakovPlane cfg p x.1 * polyakovPlane cfg p y.1)) =
        sectorPartitionFn (L := L) s J₁ 0 := by
      intro x
      rw [Finset.sum_eq_single x]
      · unfold sectorPartitionFn
        simp_rw [partitionFn_def, stateSum_def]
        refine Finset.sum_congr rfl fun cfg hcfg ↦ ?_
        rw [mem_fakeFlatFinset] at hcfg
        rw [polyakovPlane_mul_self hcfg p x.1]
      · intro y _ hyx
        exact hoff x y hyx.symm
      · intro habs
        exact absurd (Finset.mem_univ x) habs
    simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hnum]
  change (cV * ((Fintype.card (TransversePlaneComplement D L p) : ℂ) *
        sectorPartitionFn (L := L) s J₁ 0)) /
      sectorPartitionFn (L := L) s J₁ 0 =
    (((Fintype.card (TransversePlaneComplement D L p) : ℝ)⁻¹ : ℝ) : ℂ)
  have hp_ne := (sectorPartitionFn_pos (L := L) s J₁ 0).2
  have hc_ne : ((Fintype.card (TransversePlaneComplement D L p) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  rw [← mul_assoc, mul_div_assoc, div_self hp_ne, mul_one]
  simp only [cV]
  push_cast
  field_simp [hc_ne]

/-- Exact Electric 2-Form Symmetry Restoration Theorem (`main.tex:345, 514`, Eq. (3.10)):
at $J_1 = 0$, in any topological sector $s$ with $Q_\mu = -1$ (`s p.1.1 = true`),
$\langle P_{\mu\nu}^2 \rangle_{s, 0, J_2} = V_\perp^{-1}$ for **every** $J_2 \in \mathbb{R}$
(including arbitrarily large $J_2 > J_2^{\mathrm{crit}}$)! -/
theorem sectorExpectation_polyakovPlaneAvg_sq_at_J1_zero_charged {D : ℕ} {L : Fin D → ℕ}
    [∀ ν, NeZero (L ν)] {s : TopologicalSector D} (J₂ : ℝ) (p : OrientedPair D)
    (hQ : s p.1.1 = true) :
    sectorExpectation (L := L) s 0 J₂ (fun cfg ↦ (((polyakovPlaneAvg cfg p) ^ 2 : ℝ) : ℂ)) =
      (((Fintype.card (TransversePlaneComplement D L p) : ℝ)⁻¹ : ℝ) : ℂ) := by
  let cV : ℂ := ((Fintype.card (TransversePlaneComplement D L p) : ℕ) : ℂ)⁻¹ ^ 2
  unfold sectorExpectation
  simp_rw [expectation_def]
  have hnum : stateSum (L := L) (sectorIndicator s) 0 J₂
      (fun cfg ↦ (((polyakovPlaneAvg cfg p) ^ 2 : ℝ) : ℂ)) =
      cV * ((Fintype.card (TransversePlaneComplement D L p) : ℂ) *
        sectorPartitionFn (L := L) s 0 J₂) := by
    simp_rw [stateSum_def]
    have hcongr : ∀ cfg ∈ fakeFlatFinset D L,
        sectorIndicator s (sectorOfLink cfg.m) *
          ((Real.exp (-totalAction 0 J₂ cfg) : ℝ) : ℂ) *
          (((polyakovPlaneAvg cfg p) ^ 2 : ℝ) : ℂ) =
        cV * ∑ xy : TransversePlaneComplement D L p × TransversePlaneComplement D L p,
          sectorIndicator s (sectorOfLink cfg.m) *
            ((Real.exp (-totalAction 0 J₂ cfg) : ℝ) : ℂ) *
            (polyakovPlane cfg p xy.1.1 * polyakovPlane cfg p xy.2.1) := by
      intro cfg hcfg
      rw [mem_fakeFlatFinset] at hcfg
      rw [polyakovPlaneAvg_sq_eq_sum hcfg p]
      change sectorIndicator s (sectorOfLink cfg.m) *
          ((Real.exp (-totalAction 0 J₂ cfg) : ℝ) : ℂ) * (cV * _) = _
      rw [← mul_assoc, mul_comm _ cV, mul_assoc, Finset.mul_sum]
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    have hoff : ∀ (x y : TransversePlaneComplement D L p), x ≠ y →
        (∑ cfg ∈ fakeFlatFinset D L,
          sectorIndicator s (sectorOfLink cfg.m) *
            ((Real.exp (-totalAction 0 J₂ cfg) : ℝ) : ℂ) *
            (polyakovPlane cfg p x.1 * polyakovPlane cfg p y.1)) = 0 := by
      intro x y hne
      let T : GaugeConfig D L → GaugeConfig D L := singleLinkMove p.1.2 x.1 1
      let Tinv : GaugeConfig D L → GaugeConfig D L := singleLinkMove p.1.2 x.1 (-1)
      let g : GaugeConfig D L → ℂ := fun cfg ↦
        sectorIndicator s (sectorOfLink cfg.m) *
          ((Real.exp (-totalAction 0 J₂ cfg) : ℝ) : ℂ) *
          (polyakovPlane cfg p x.1 * polyakovPlane cfg p y.1)
      have hmem1 : ∀ cfg ∈ fakeFlatFinset D L, T cfg ∈ fakeFlatFinset D L := by
        intro cfg hcfg
        rw [mem_fakeFlatFinset] at hcfg ⊢
        simp only [T, singleLinkMove_def]
        exact isFakeFlat_linkMove _ hcfg
      have hmem2 : ∀ cfg ∈ fakeFlatFinset D L, Tinv cfg ∈ fakeFlatFinset D L := by
        intro cfg hcfg
        rw [mem_fakeFlatFinset] at hcfg ⊢
        simp only [Tinv, singleLinkMove_def]
        exact isFakeFlat_linkMove _ hcfg
      refine sum_eq_zero_of_involutive_neg (fakeFlatFinset D L) T Tinv g hmem1 hmem2
        (fun c ↦ singleLinkMove_neg_self p.1.2 x.1 1 c)
        (fun c ↦ by simpa using singleLinkMove_neg_self p.1.2 x.1 (-1) c) ?_
      intro cfg hcfg
      rw [mem_fakeFlatFinset] at hcfg
      have hsec_T : sectorOfLink (singleLinkMove p.1.2 x.1 1 cfg).m = sectorOfLink cfg.m := by
        rw [singleLinkMove_def]
        exact sectorOfLink_linkMove _ cfg
      by_cases hsec : sectorOfLink cfg.m = s
      · have hact_T : totalAction 0 J₂ (singleLinkMove p.1.2 x.1 1 cfg) =
            totalAction 0 J₂ cfg := by
          simp [totalAction_def, singleLinkMove_def, cubeAction_linkMove _ hcfg]
        have hQ_cfg : sectorOfLink cfg.m p.1.1 = true := by rw [hsec, hQ]
        have hpx := polyakovPlane_singleLinkMove_snd_self_of_charged hcfg p hQ_cfg x.1
        have hpy := polyakovPlane_singleLinkMove_snd_ne cfg p hne
        simp only [g, T, hsec_T, sectorIndicator, hsec, ite_true, hact_T, hpx, hpy]
        ring
      · simp [g, T, hsec_T, sectorIndicator, hsec]
    have hrow : ∀ x : TransversePlaneComplement D L p,
        (∑ y : TransversePlaneComplement D L p,
          ∑ cfg ∈ fakeFlatFinset D L,
            sectorIndicator s (sectorOfLink cfg.m) *
              ((Real.exp (-totalAction 0 J₂ cfg) : ℝ) : ℂ) *
              (polyakovPlane cfg p x.1 * polyakovPlane cfg p y.1)) =
        sectorPartitionFn (L := L) s 0 J₂ := by
      intro x
      rw [Finset.sum_eq_single x]
      · unfold sectorPartitionFn
        simp_rw [partitionFn_def, stateSum_def]
        refine Finset.sum_congr rfl fun cfg hcfg ↦ ?_
        rw [mem_fakeFlatFinset] at hcfg
        rw [polyakovPlane_mul_self hcfg p x.1]
      · intro y _ hyx
        exact hoff x y hyx.symm
      · intro habs
        exact absurd (Finset.mem_univ x) habs
    simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hnum]
  change (cV * ((Fintype.card (TransversePlaneComplement D L p) : ℂ) *
        sectorPartitionFn (L := L) s 0 J₂)) /
      sectorPartitionFn (L := L) s 0 J₂ =
    (((Fintype.card (TransversePlaneComplement D L p) : ℝ)⁻¹ : ℝ) : ℂ)
  have hp_ne := (sectorPartitionFn_pos (L := L) s 0 J₂).2
  have hc_ne : ((Fintype.card (TransversePlaneComplement D L p) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  rw [← mul_assoc, mul_div_assoc, div_self hp_ne, mul_one]
  simp only [cV]
  push_cast
  field_simp [hc_ne]

/-- Finset of fake-flat $S_2$-minimizing (`cubeObservable = 0`) configurations in topological
sector $s$, representing the $(J_1 = 0, J_2 = \infty)$ RG fixed-point ensemble (`main.tex:345,
361`). -/
def flatCubeSectorFinset (D : ℕ) (L : Fin D → ℕ) [∀ ν, NeZero (L ν)]
    (s : TopologicalSector D) : Finset (GaugeConfig D L) :=
  (fakeFlatFinset D L).filter (fun cfg ↦
    sectorOfLink cfg.m = s ∧ ∀ t z, cubeObservable cfg t z = 0)

theorem flatCubeSectorFinset_nonempty {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (s : TopologicalSector D) : (flatCubeSectorFinset D L s).Nonempty := by
  refine ⟨⟨canonicalSectorLink s, 0⟩, ?_⟩
  simp only [flatCubeSectorFinset, Finset.mem_filter, mem_fakeFlatFinset]
  refine ⟨isFakeFlat_canonicalSectorLink s, sectorOfLink_canonicalSectorLink s, fun t z ↦ ?_⟩
  simp [cubeObservable_def]

/-- Strict $(J_1 = 0, J_2 = \infty)$ RG fixed-point symmetry restoration (`main.tex:345, 361,
514`): the uniform expectation of $P_{\mu\nu}^2$ over the $S_2$-minimizing manifold in any charged
sector with $Q_\mu = -1$ equals $V_\perp^{-1}$. -/
theorem flatCubeExpectation_polyakovPlaneAvg_sq_charged {D : ℕ} {L : Fin D → ℕ}
    [∀ ν, NeZero (L ν)] {s : TopologicalSector D} (p : OrientedPair D) (hQ : s p.1.1 = true) :
    ((∑ cfg ∈ flatCubeSectorFinset D L s, (polyakovPlaneAvg cfg p) ^ 2) /
      ((flatCubeSectorFinset D L s).card : ℝ)) =
      (Fintype.card (TransversePlaneComplement D L p) : ℝ)⁻¹ := by
  -- Cast to ℂ and apply the exact same singleLinkMove bijection on flatCubeSectorFinset
  have hc_pos : 0 < (flatCubeSectorFinset D L s).card :=
    Finset.card_pos.mpr (flatCubeSectorFinset_nonempty s)
  have hc_ne : ((flatCubeSectorFinset D L s).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt hc_pos)
  apply Complex.ofReal_injective
  push_cast
  let cV : ℂ := ((Fintype.card (TransversePlaneComplement D L p) : ℕ) : ℂ)⁻¹ ^ 2
  have hsum :
      (∑ cfg ∈ flatCubeSectorFinset D L s, (((polyakovPlaneAvg cfg p) ^ 2 : ℝ) : ℂ)) =
        cV * ((Fintype.card (TransversePlaneComplement D L p) : ℂ) *
          ((flatCubeSectorFinset D L s).card : ℂ)) := by
    have hcongr : ∀ cfg ∈ flatCubeSectorFinset D L s,
        (((polyakovPlaneAvg cfg p) ^ 2 : ℝ) : ℂ) =
          cV * ∑ xy : TransversePlaneComplement D L p × TransversePlaneComplement D L p,
            polyakovPlane cfg p xy.1.1 * polyakovPlane cfg p xy.2.1 := by
      intro cfg hcfg
      simp only [flatCubeSectorFinset, Finset.mem_filter, mem_fakeFlatFinset] at hcfg
      exact polyakovPlaneAvg_sq_eq_sum hcfg.1 p
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    have hoff : ∀ (x y : TransversePlaneComplement D L p), x ≠ y →
        (∑ cfg ∈ flatCubeSectorFinset D L s,
          polyakovPlane cfg p x.1 * polyakovPlane cfg p y.1) = 0 := by
      intro x y hne
      let T : GaugeConfig D L → GaugeConfig D L := singleLinkMove p.1.2 x.1 1
      let Tinv : GaugeConfig D L → GaugeConfig D L := singleLinkMove p.1.2 x.1 (-1)
      let g : GaugeConfig D L → ℂ := fun cfg ↦ polyakovPlane cfg p x.1 * polyakovPlane cfg p y.1
      have hmem_T : ∀ (v : ZMod 4) (c : GaugeConfig D L),
          c ∈ flatCubeSectorFinset D L s →
          singleLinkMove p.1.2 x.1 v c ∈ flatCubeSectorFinset D L s := by
        intro v c hc
        simp only [flatCubeSectorFinset, Finset.mem_filter, mem_fakeFlatFinset] at hc ⊢
        rw [singleLinkMove_def]
        refine ⟨isFakeFlat_linkMove _ hc.1, ?_, fun t z ↦ ?_⟩
        · rw [sectorOfLink_linkMove]
          exact hc.2.1
        · rw [cubeObservable_linkMove _ hc.1]
          exact hc.2.2 t z
      refine sum_eq_zero_of_involutive_neg (flatCubeSectorFinset D L s) T Tinv g
        (fun c hc ↦ hmem_T 1 c hc) (fun c hc ↦ hmem_T (-1) c hc)
        (fun c ↦ singleLinkMove_neg_self p.1.2 x.1 1 c)
        (fun c ↦ by simpa using singleLinkMove_neg_self p.1.2 x.1 (-1) c) ?_
      intro cfg hcfg
      simp only [flatCubeSectorFinset, Finset.mem_filter, mem_fakeFlatFinset] at hcfg
      have hQ_cfg : sectorOfLink cfg.m p.1.1 = true := by rw [hcfg.2.1, hQ]
      have hpx := polyakovPlane_singleLinkMove_snd_self_of_charged hcfg.1 p hQ_cfg x.1
      have hpy := polyakovPlane_singleLinkMove_snd_ne cfg p hne
      simp only [g, T, hpx, hpy]
      ring
    have hrow : ∀ x : TransversePlaneComplement D L p,
        (∑ y : TransversePlaneComplement D L p,
          ∑ cfg ∈ flatCubeSectorFinset D L s,
            polyakovPlane cfg p x.1 * polyakovPlane cfg p y.1) =
        ((flatCubeSectorFinset D L s).card : ℂ) := by
      intro x
      rw [Finset.sum_eq_single x]
      · have h1 : ∀ cfg ∈ flatCubeSectorFinset D L s,
            polyakovPlane cfg p x.1 * polyakovPlane cfg p x.1 = 1 := by
          intro cfg hcfg
          simp only [flatCubeSectorFinset, Finset.mem_filter, mem_fakeFlatFinset] at hcfg
          exact polyakovPlane_mul_self hcfg.1 p x.1
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      · intro y _ hyx
        exact hoff x y hyx.symm
      · intro habs
        exact absurd (Finset.mem_univ x) habs
    simp [hrow]
  simp only [Complex.ofReal_pow] at hsum
  rw [hsum, ← mul_assoc, mul_div_assoc, div_self hc_ne, mul_one]
  have hvp_ne : ((Fintype.card (TransversePlaneComplement D L p) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  simp only [cV]
  field_simp [hvp_ne]

/-- On the $J_2 = \infty$ flat-cube manifold (`cubeObservable = 0`), whenever either all plaquettes
vanish ($J_1 = \infty$, any sector $Q$, Eq. (3.12)) or $Q_\mu = Q_\nu = 1$ (Eq. (3.11)),
$P_{\mu\nu}(\mathrm{cfg}) = 1 > 0$ identically (`main.tex:345, 515-516`). -/
theorem polyakovPlaneAvg_eq_one_of_cubeObservable_eq_zero {D : ℕ} {L : Fin D → ℕ}
    [∀ ν, NeZero (L ν)] {cfg : GaugeConfig D L} (hff : IsFakeFlat cfg)
    (hcubes : ∀ t z, cubeObservable cfg t z = 0) (p : OrientedPair D)
    (hcond : (∀ q z, plaquette cfg.m q z = 0) ∨
      (topologicalCharge cfg.m p.1.1 = 1 ∧ topologicalCharge cfg.m p.1.2 = 1)) :
    polyakovPlaneAvg cfg p = 1 := by
  simp_rw [polyakovPlaneAvg_def]
  have hconst : ∀ x : TransversePlaneComplement D L p,
      polyakovPlane cfg p x.1 = polyakovPlane cfg p 0 :=
    fun x ↦ polyakovPlane_const_of_cubeObservable_eq_zero hff hcubes p hcond x.1 0
  simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hvp_ne : ((Fintype.card (TransversePlaneComplement D L p) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  rw [← mul_assoc, inv_mul_cancel₀ hvp_ne, one_mul]
  simp_rw [polyakovPlane_def]
  rcases polyakovPlaneWith_eq_one_or_neg_one hff 0 p (canonicalPlanePathSystem 0 p) with h1 | hm1
  · rw [h1, norm_one]
  · rw [hm1, norm_neg, norm_one]

end Papers.arxiv_2105_05671
