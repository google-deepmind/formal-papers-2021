module

/- Source paper provenance: Formalization adapted from Fatemeh Esmaeelzadeh,
"The square integrable representations on generalized Weyl-Heisenberg groups", arXiv:2102.08719
(arXiv:2102.08719v1, https://arxiv.org/abs/2102.08719), dedicated to the public domain under
CC0 1.0 Universal (https://creativecommons.org/publicdomain/zero/1.0/). -/

public import Papers.arxiv_2102_08719.SchrodingerRep
public import PaperLib.Analysis.Fourier.PontryaginPlancherel
public import PaperLib.Topology.Algebra.Group.PontryaginDuality
public import PaperLib.MeasureTheory.Group.SemidirectProduct
public import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Examples and Applications of Generalized Weyl–Heisenberg Representations

Section 4 (*Examples and applications*, `ssquar.int._GWH.tex` lines 252–274) of Fatemeh
Esmaeelzadeh, *The square integrable representations on generalized Weyl-Heisenberg groups*
(`arXiv:2102.08719v1`):
1. **Example 4.1** ($H = \{e\}$): `gwhPUnitEquivStandard`, `standardWeylRep`,
   `coeFn_schrodingerRep_punit`, irreducibility, orthogonality, square-integrability.
2. **Example 4.2** ($E(n) = \mathrm{SO}(n) \times_\tau \mathbb{R}^n$): `soAction n`,
   `deltaH_soAction`, `dualAction_soAction_piRealMulEquiv`, `euclideanSchrodingerRep n` on
   $L^2(\mathbb{R}^n)$, irreducibility, orthogonality, square-integrability, and
   `counterexample_example42_omitted_z` refuting the $z$-omitted formula on line 267.
3. **Example 4.3** ($\mathbb{H}(\mathbb{R}^n)$): `ClassicalHeisenberg n`, `gwhPUnitPiRealEquiv n`,
   `heisenbergSchrodingerRep n`, irreducibility, orthogonality, square-integrability.
4. **Non-vacuity** (`examples_nonvacuity`): joint witness on $E(2)$ and
   $\mathbb{H}(\mathbb{R}^2)$.

## Source notes (Ex. 4.2)
Line 262 writes `$\hat{\tau_\sigma}((\omega)$`; line 264 writes $\sigma_{\sigma_2}$ for
$\sigma_1 \sigma_2$; line 267 omits $z$ in $\pi(\sigma, x, \omega, z)f(\xi)$, restored as
`(z : ℂ)` in `coeFn_euclideanSchrodingerRep` and refuted when omitted in
`counterexample_example42_omitted_z`.
-/

public section
namespace Papers.arxiv_2102_08719
open Filter Function MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal InnerProductSpace Matrix NNReal

/-! ### 0. Private Transport Helpers for Unitary Representations -/

section TransportHelpers
private noncomputable def lpEquivOfMeasurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β)
    (he : MeasurePreserving e μ ν) : Lp (α := α) ℂ 2 μ ≃ₗᵢ[ℂ] Lp (α := β) ℂ 2 ν :=
  let fwd := Lp.compMeasurePreservingₗᵢ ℂ (⇑e.symm) (he.symm e)
  let bwd := Lp.compMeasurePreservingₗᵢ ℂ (⇑e) he
  { toLinearMap := fwd.toLinearMap, invFun := bwd, norm_map' := fwd.norm_map
    left_inv := fun F ↦ Lp.ext <| by
      filter_upwards [Lp.coeFn_compMeasurePreserving (fwd F) he,
        he.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving F (he.symm e))]
        with _ h1 h2; simpa [bwd] using h1.trans h2
    right_inv := fun G ↦ Lp.ext <| by
      filter_upwards [Lp.coeFn_compMeasurePreserving (bwd G) (he.symm e),
        (he.symm e).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving G he)]
        with _ h1 h2; simpa [fwd, bwd] using h1.trans h2 }

variable {G₁ G₂ E₁ E₂ : Type*} [Group G₁] [Group G₂] [NormedAddCommGroup E₁]
  [InnerProductSpace ℂ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂]
  [InnerProductSpace ℂ E₂] [CompleteSpace E₂]

private noncomputable def transportUnitaryRep (e : G₁ →* G₂) (U : E₁ ≃ₗᵢ[ℂ] E₂)
    (π : G₂ →* unitary (E₂ →L[ℂ] E₂)) : G₁ →* unitary (E₁ →L[ℂ] E₁) :=
  Unitary.linearIsometryEquiv.symm.toMonoidHom.comp
    { toFun := fun g ↦ (U.trans (Unitary.linearIsometryEquiv (π (e g)))).trans U.symm
      map_one' := LinearIsometryEquiv.ext fun _ ↦ by simp
      map_mul' := fun g₁ g₂ ↦ LinearIsometryEquiv.ext fun v ↦ by
        simp [LinearIsometryEquiv.trans_apply] }

private theorem inner_transportUnitaryRep (e : G₁ →* G₂) (U : E₁ ≃ₗᵢ[ℂ] E₂)
    (π : G₂ →* unitary (E₂ →L[ℂ] E₂)) (g : G₁) (ψ φ : E₁) :
    ⟪(transportUnitaryRep e U π g : E₁ →L[ℂ] E₁) ψ, φ⟫_ℂ =
      ⟪(π (e g) : E₂ →L[ℂ] E₂) (U ψ), U φ⟫_ℂ := by
  change ⟪U.symm ((π (e g) : E₂ →L[ℂ] E₂) (U ψ)), φ⟫_ℂ = _
  rw [← U.inner_map_map, U.apply_symm_apply]

private theorem isIrreducible_transportUnitaryRep {e : G₁ →* G₂} (he : Surjective e)
    (U : E₁ ≃ₗᵢ[ℂ] E₂) {π : G₂ →* unitary (E₂ →L[ℂ] E₂)} (hπ : IsIrreducibleUnitaryRep π) :
    IsIrreducibleUnitaryRep (transportUnitaryRep e U π) := by
  rw [isIrreducibleUnitaryRep_def] at hπ ⊢; intro M hM_closed hM_inv
  let N : Submodule ℂ E₂ := M.map U.toLinearMap
  have hN_set : (N : Set E₂) = U.toHomeomorph.symm ⁻¹' (M : Set E₁) := Set.ext fun w ↦
    ⟨fun ⟨_, hv, hvw⟩ ↦ hvw ▸ by simpa using hv, fun hw ↦ ⟨U.symm w, hw, U.apply_symm_apply w⟩⟩
  have hN_inv : ∀ g₂, ∀ w ∈ N, (π g₂ : E₂ →L[ℂ] E₂) w ∈ N := by
    rintro g₂ _ ⟨v, hv, rfl⟩; obtain ⟨g₁, rfl⟩ := he g₂
    exact ⟨(transportUnitaryRep e U π g₁ : E₁ →L[ℂ] E₁) v, hM_inv g₁ v hv, U.apply_symm_apply _⟩
  rcases hπ N (hN_set ▸ hM_closed.preimage U.toHomeomorph.symm.continuous) hN_inv with h | h
  · exact Or.inl <| eq_bot_iff.mpr fun v hv ↦ (Submodule.mem_bot ℂ).mpr <| U.injective
      (((Submodule.mem_bot ℂ).mp (h ▸ (⟨v, hv, rfl⟩ : U v ∈ N))).trans (map_zero U).symm)
  · exact Or.inr <| eq_top_iff.mpr fun v _ ↦ by
      rcases (h ▸ Submodule.mem_top : U v ∈ N) with ⟨_, hv', hvv'⟩; rwa [← U.injective hvv']

section MeasureTransport
variable [TopologicalSpace G₁] [TopologicalSpace G₂] [MeasurableSpace G₁] [MeasurableSpace G₂]
  [BorelSpace G₁] [BorelSpace G₂]
private theorem orthogonality_transportUnitaryRep (e : G₁ ≃ₜ* G₂) (U : E₁ ≃ₗᵢ[ℂ] E₂)
    (π : G₂ →* unitary (E₂ →L[ℂ] E₂)) (μ₁ : Measure G₁) (μ₂ : Measure G₂) (hμ : μ₂ = μ₁.map e)
    (horth : ∀ φ' ψ' : E₂, Integrable (fun g₂ ↦ ‖⟪(π g₂ : _ →L[ℂ] _) ψ', φ'⟫_ℂ‖ ^ 2) μ₂ ∧
      ∫ g₂, ‖⟪(π g₂ : _ →L[ℂ] _) ψ', φ'⟫_ℂ‖ ^ 2 ∂μ₂ = ‖φ'‖ ^ 2 * ‖ψ'‖ ^ 2) (φ ψ : E₁) :
    Integrable (fun g₁ ↦ ‖⟪(transportUnitaryRep e.toMonoidHom U π g₁ : _ →L[ℂ] _)
        ψ, φ⟫_ℂ‖ ^ 2) μ₁ ∧
      ∫ g₁, ‖⟪(transportUnitaryRep e.toMonoidHom U π g₁ : _ →L[ℂ] _) ψ, φ⟫_ℂ‖ ^ 2 ∂μ₁ =
        ‖φ‖ ^ 2 * ‖ψ‖ ^ 2 := by
  obtain ⟨hint, heq⟩ := horth (U φ) (U ψ); rw [hμ] at hint heq
  have hmp := integral_map (map_continuous e).measurable.aemeasurable hint.aestronglyMeasurable
  rw [heq, U.norm_map, U.norm_map] at hmp
  refine ⟨(hint.comp_measurable (map_continuous e).measurable).congr (Eventually.of_forall
    fun _ ↦ by simp only [Function.comp_apply, inner_transportUnitaryRep]; rfl),
    (integral_congr_ae (Eventually.of_forall fun _ ↦ by
      rw [inner_transportUnitaryRep]; rfl)).trans hmp.symm⟩

private theorem isSquareIntegrable_transportUnitaryRep (e : G₁ ≃ₜ* G₂) (U : E₁ ≃ₗᵢ[ℂ] E₂)
    (π : G₂ →* unitary (E₂ →L[ℂ] E₂)) (μ₁ : Measure G₁) (μ₂ : Measure G₂) (hμ : μ₂ = μ₁.map e)
    (hsq : IsSquareIntegrableRep π μ₂) :
    IsSquareIntegrableRep (transportUnitaryRep e.toMonoidHom U π) μ₁ := by
  rw [isSquareIntegrableRep_def] at hsq ⊢
  obtain ⟨ψ₂, hψ₂_mem⟩ := hsq.2; rw [isWaveletVector_def] at hψ₂_mem
  refine ⟨isIrreducible_transportUnitaryRep e.surjective U hsq.1, U.symm ψ₂,
    (isWaveletVector_def _ _ _).mpr ⟨fun h0 ↦ hψ₂_mem.1
      (U.symm.injective (h0.trans (map_zero U.symm).symm)), fun f₁ ↦ ?_⟩⟩
  have hm := hψ₂_mem.2 (U f₁); rw [hμ] at hm
  exact (hm.comp_of_map (map_continuous e).measurable.aemeasurable).ae_eq (Eventually.of_forall
    fun _ ↦ by dsimp [Function.comp]; rw [inner_transportUnitaryRep, U.apply_symm_apply]; rfl)
end MeasureTransport
end TransportHelpers

/-! ### 1. Example 4.1: Trivial $H = \{e\}$ and the Standard Weyl–Heisenberg Group -/

section Example41
/-- On $H = \mathrm{PUnit}$ with trivial action $\tau = 1$, $\delta_H$ is identically $1$. -/
@[simp] theorem deltaH_punit {K : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (h : PUnit.{1}) : deltaH (1 : PUnit.{1} →* MulAut K) h = 1 := by
  rw [Subsingleton.elim h 1, map_one]
/-- On $H = \mathrm{PUnit}$ with trivial action $\tau = 1$, the dual action is trivial. -/
theorem dualAction_punit {K : Type*} [CommGroup K] [TopologicalSpace K]
    (h : PUnit.{1}) (ω : PontryaginDual K) :
    dualAction (1 : PUnit.{1} →* MulAut K) h ω = ω := by
  rw [Subsingleton.elim h 1, map_one, MulAut.one_apply]
/-- Standard Weyl–Heisenberg twist
$\theta : K \to* \mathrm{MulAut}(\widehat{K} \times \mathbb{T})$. -/
noncomputable def standardWeylTwist (K : Type*) [CommGroup K] [TopologicalSpace K] :
    K →* MulAut (PontryaginDual K × Circle) where
  toFun k :=
    { toFun := fun p ↦ (p.1, p.1 k * p.2), invFun := fun p ↦ (p.1, (p.1 k)⁻¹ * p.2)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (inv_mul_cancel_left _ _)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (mul_inv_cancel_left _ _)
      map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Prod.ext rfl (by simp [mul_mul_mul_comm]) }
  map_one' := MulEquiv.ext fun ⟨_, _⟩ ↦ Prod.ext rfl (by simp)
  map_mul' _ _ := MulEquiv.ext fun ⟨_, _⟩ ↦ Prod.ext rfl (by simp [mul_assoc])
theorem standardWeylTwist_def (K : Type*) [CommGroup K] [TopologicalSpace K] (k : K) :
    ⇑(standardWeylTwist K k) = fun p : PontryaginDual K × Circle ↦ (p.1, p.1 k * p.2) := by rfl
instance instContinuousActionStandardWeylTwist (K : Type*) [CommGroup K] [TopologicalSpace K]
    [LocallyCompactSpace K] :
    SemidirectProduct.ContinuousAction (standardWeylTwist K) where
  continuous_apply := (continuous_fst.comp continuous_snd).prodMk
    (((continuous_eval (F := K →ₜ* Circle)).comp ((continuous_fst.comp continuous_snd).prodMk
      continuous_fst)).mul (continuous_snd.comp continuous_snd))
/-- The **standard Weyl–Heisenberg group** $K \times_\theta (\widehat{K} \times \mathbb{T})$. -/
abbrev StandardWeylHeisenberg (K : Type*) [CommGroup K] [TopologicalSpace K] : Type _ :=
  SemidirectProduct (PontryaginDual K × Circle) K (standardWeylTwist K)
/-- Topological group isomorphism $G_1 = \mathrm{PUnit} \times_1 K \simeqₜ^* K$. -/
def gTauPUnitEquiv (K : Type*) [CommGroup K] [TopologicalSpace K] :
    GTau PUnit.{1} K 1 ≃ₜ* K where
  toFun x := x.left; invFun k := ⟨k, ()⟩
  left_inv x := SemidirectProduct.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl; map_mul' _ _ := by simp
  continuous_toFun := SemidirectProduct.continuous_left
  continuous_invFun := SemidirectProduct.continuous_mk continuous_id continuous_const
/-- **Example 4.1 group identification**: `GWHGroup PUnit K 1 ≃ₜ* StandardWeylHeisenberg K`. -/
noncomputable def gwhPUnitEquivStandard (K : Type*) [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [LocallyCompactSpace K] :
    GWHGroup PUnit.{1} K 1 ≃ₜ* StandardWeylHeisenberg K :=
  SemidirectProduct.congrContinuousMulEquiv (ContinuousMulEquiv.refl _) (gTauPUnitEquiv K)
    fun x ⟨ω, z⟩ ↦ by
      change (dualAction (1 : PUnit.{1} →* MulAut K) x.right ω,
        dualAction (1 : PUnit.{1} →* MulAut K) x.right ω x.left * z) = (ω, ω x.left * z)
      rw [dualAction_punit]

section Example41Ops
variable {K : Type*} [CommGroup K] [TopologicalSpace K]
@[simp] theorem standardWeylTwist_apply (k : K) (ω : PontryaginDual K) (z : Circle) :
    standardWeylTwist K k (ω, z) = (ω, ω k * z) := by rfl
/-- Construct an element $(k, \omega, z)$ in `StandardWeylHeisenberg K`. -/
def mkStandardWeyl (k : K) (ω : PontryaginDual K) (z : Circle) : StandardWeylHeisenberg K :=
  ⟨(ω, z), k⟩
theorem mkStandardWeyl_def (k : K) (ω : PontryaginDual K) (z : Circle) :
    mkStandardWeyl k ω z = ⟨(ω, z), k⟩ := by rfl
theorem mkStandardWeyl_mul (k₁ k₂ : K) (ω₁ ω₂ : PontryaginDual K) (z₁ z₂ : Circle) :
    mkStandardWeyl k₁ ω₁ z₁ * mkStandardWeyl k₂ ω₂ z₂ =
      mkStandardWeyl (k₁ * k₂) (ω₁ * ω₂) (ω₂ k₁ * z₁ * z₂) := by
  rw [mkStandardWeyl_def, mkStandardWeyl_def, mkStandardWeyl_def]
  refine SemidirectProduct.ext (Prod.ext rfl ?_) rfl
  rw [SemidirectProduct.mul_left, standardWeylTwist_apply, Prod.snd_mul, mul_assoc, mul_left_comm]
@[simp] theorem gTauPUnitEquiv_apply (x : GTau PUnit.{1} K 1) :
    gTauPUnitEquiv K x = x.left := by rfl
@[simp] theorem gTauPUnitEquiv_symm_apply (k : K) :
    (gTauPUnitEquiv K).symm k = ⟨k, ()⟩ := by rfl
theorem gwhPUnitEquivStandard_def [IsTopologicalGroup K] [LocallyCompactSpace K]
    (x : GWHGroup PUnit.{1} K 1) :
    gwhPUnitEquivStandard K x = mkStandardWeyl (gwhK x) (gwhOmega x) (gwhZ x) := by
  rw [gwhPUnitEquivStandard, SemidirectProduct.congrContinuousMulEquiv_apply]; rfl
@[simp] theorem gwhPUnitEquivStandard_apply [IsTopologicalGroup K] [LocallyCompactSpace K]
    (h : PUnit.{1}) (k : K) (ω : PontryaginDual K) (z : Circle) :
    gwhPUnitEquivStandard K (mkGWH h k ω z) = mkStandardWeyl k ω z := by
  rw [gwhPUnitEquivStandard_def, gwhK_mkGWH, gwhOmega_mkGWH, gwhZ_mkGWH]
@[simp] theorem gwhPUnitEquivStandard_symm_apply [IsTopologicalGroup K] [LocallyCompactSpace K]
    (k : K) (ω : PontryaginDual K) (z : Circle) :
    (gwhPUnitEquivStandard K).symm (mkStandardWeyl k ω z) = mkGWH () k ω z := by
  rw [gwhPUnitEquivStandard, SemidirectProduct.congrContinuousMulEquiv_symm_apply]; rfl
end Example41Ops

section Example41Rep
variable {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  [LocallyCompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
/-- **Example 4.1 pointwise formula** (`ssquar.int._GWH.tex`, Eq. (4.1) on line 256):
$\pi(e, k, \omega, z)f(\xi) = z\,\xi(k)\,\overline{\omega(k)}\,f(\xi\overline{\omega})$. -/
theorem coeFn_schrodingerRep_punit (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (k : K) (ω : PontryaginDual K) (z : Circle) (f : Lp ℂ 2 (PontryaginDual.dualMeasure μK)) :
    (⇑((schrodingerRep (1 : PUnit.{1} →* MulAut K) μK (mkGWH () k ω z) :
        Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
          Lp ℂ 2 (PontryaginDual.dualMeasure μK)) f) : PontryaginDual K → ℂ)
      =ᵐ[PontryaginDual.dualMeasure μK] fun ξ ↦ (z : ℂ) * ((ξ k : Circle) : ℂ) *
        star ((ω k : Circle) : ℂ) * (f : PontryaginDual K → ℂ) (ξ * ω⁻¹) := by
  filter_upwards [coeFn_schrodingerRep_apply (1 : PUnit.{1} →* MulAut K) μK
    (mkGWH () k ω z) f] with ξ hξ
  rw [hξ, gwhH_mkGWH, gwhK_mkGWH, gwhOmega_mkGWH, gwhZ_mkGWH, deltaH_punit, Units.val_one,
    NNReal.coe_one, Real.one_rpow, Complex.ofReal_one, one_mul, inv_one, dualAction_punit]
/-- The Schrödinger representation transported directly to `StandardWeylHeisenberg K`. -/
noncomputable def standardWeylRep (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular] :
    StandardWeylHeisenberg K →* unitary (Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
      Lp ℂ 2 (PontryaginDual.dualMeasure μK)) :=
  (schrodingerRep (1 : PUnit.{1} →* MulAut K) μK).comp (gwhPUnitEquivStandard K).symm.toMonoidHom
@[simp] theorem standardWeylRep_apply (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x : StandardWeylHeisenberg K) : standardWeylRep μK x =
      schrodingerRep (1 : PUnit.{1} →* MulAut K) μK ((gwhPUnitEquivStandard K).symm x) := by rfl
theorem coeFn_standardWeylRep (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (k : K) (ω : PontryaginDual K) (z : Circle) (f : Lp ℂ 2 (PontryaginDual.dualMeasure μK)) :
    (⇑((standardWeylRep μK (mkStandardWeyl k ω z) :
        Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
          Lp ℂ 2 (PontryaginDual.dualMeasure μK)) f) : PontryaginDual K → ℂ)
      =ᵐ[PontryaginDual.dualMeasure μK] fun ξ ↦ (z : ℂ) * ((ξ k : Circle) : ℂ) *
        star ((ω k : Circle) : ℂ) * (f : PontryaginDual K → ℂ) (ξ * ω⁻¹) := by
  rw [standardWeylRep_apply, gwhPUnitEquivStandard_symm_apply]
  exact coeFn_schrodingerRep_punit μK k ω z f
/-- **Example 4.1 irreducibility**: `schrodingerRep 1 μK` is irreducible. -/
theorem isIrreducible_schrodingerRep_punit [SecondCountableTopology K] (μK : Measure K)
    [μK.IsHaarMeasure] :
    IsIrreducibleUnitaryRep (schrodingerRep (1 : PUnit.{1} →* MulAut K) μK) :=
  isIrreducible_schrodingerRep_of_compactSpace (1 : PUnit.{1} →* MulAut K) μK
/-- **Example 4.1 irreducibility on `StandardWeylHeisenberg K`**. -/
theorem isIrreducible_standardWeylRep [SecondCountableTopology K] (μK : Measure K)
    [μK.IsHaarMeasure] : IsIrreducibleUnitaryRep (standardWeylRep μK) := by
  rw [isIrreducibleUnitaryRep_def]; intro M hM_closed hM_inv
  refine (isIrreducibleUnitaryRep_def _).mp (isIrreducible_schrodingerRep_punit μK)
    M hM_closed fun g v hv ↦ ?_
  simpa [standardWeylRep_apply] using hM_inv (gwhPUnitEquivStandard K g) v hv

section Example41Orth
variable [SecondCountableTopology K] [MeasurableSpace (GTau PUnit.{1} K 1)]
  [BorelSpace (GTau PUnit.{1} K 1)] [MeasurableSpace (GWHGroup PUnit.{1} K 1)]
  [BorelSpace (GWHGroup PUnit.{1} K 1)]
/-- **Example 4.1 orthogonality**: normalized orthogonality identity for `schrodingerRep 1 μK`. -/
theorem orthogonality_schrodingerRep_punit (μK : Measure K) [μK.IsHaarMeasure]
    (φ ψ : Lp ℂ 2 (PontryaginDual.dualMeasure μK)) :
    let μ := gwhHaarMeasure 1 (PontryaginDual.dualMeasure μK) μK (TauCeti.haarProb PUnit.{1})
    Integrable (fun x : GWHGroup PUnit.{1} K 1 ↦
        ‖⟪(schrodingerRep 1 μK x : _ →L[ℂ] _) ψ, φ⟫_ℂ‖ ^ 2) μ ∧
      ∫ x : GWHGroup PUnit.{1} K 1, ‖⟪(schrodingerRep 1 μK x : _ →L[ℂ] _) ψ, φ⟫_ℂ‖ ^ 2 ∂μ =
        ‖φ‖ ^ 2 * ‖ψ‖ ^ 2 := integral_norm_sq_inner_schrodingerRep_haarProb 1 μK φ ψ
/-- **Example 4.1 square-integrability**: `schrodingerRep 1 μK` is square-integrable. -/
theorem isSquareIntegrable_schrodingerRep_punit (μK : Measure K) [μK.IsHaarMeasure] :
    IsSquareIntegrableRep (schrodingerRep (1 : PUnit.{1} →* MulAut K) μK)
      (gwhHaarMeasure 1 (PontryaginDual.dualMeasure μK) μK (TauCeti.haarProb PUnit.{1})) :=
  (isSquareIntegrable_schrodingerRep_iff_compactSpace 1 μK _).mpr inferInstance
end Example41Orth
end Example41Rep
end Example41

/-! ### 2. Example 4.2: Euclidean Group $E(n) = \mathrm{SO}(n) \times_\tau \mathbb{R}^n$ -/

section Example42
/-- Canonical Lebesgue Haar measure on `Multiplicative (Fin n → ℝ)`. -/
noncomputable def piRealHaarMeasure (n : ℕ) : Measure (Multiplicative (Fin n → ℝ)) :=
  (volume : Measure (Fin n → ℝ)).map (PontryaginDual.toMultiplicativeHomeomorph (Fin n → ℝ))
theorem piRealHaarMeasure_def (n : ℕ) : piRealHaarMeasure n =
    (volume : Measure (Fin n → ℝ)).map (PontryaginDual.toMultiplicativeHomeomorph (Fin n → ℝ)) :=
  by rfl
instance isHaarMeasure_piRealHaarMeasure (n : ℕ) : (piRealHaarMeasure n).IsHaarMeasure :=
  PontryaginDual.isHaarMeasure_map_ofAdd (volume : Measure (Fin n → ℝ))
instance regular_piRealHaarMeasure (n : ℕ) : (piRealHaarMeasure n).Regular :=
  Measure.Regular.map (PontryaginDual.toMultiplicativeHomeomorph (Fin n → ℝ))

/-- Orthogonal matrix action $\tau : \mathrm{SO}(n) \to* \mathrm{MulAut}(\mathbb{R}^n)$. -/
def soAction (n : ℕ) :
    Matrix.specialOrthogonalGroup (Fin n) ℝ →* MulAut (Multiplicative (Fin n → ℝ)) where
  toFun σ :=
    { toFun := fun x ↦ Multiplicative.ofAdd (σ.1 *ᵥ Multiplicative.toAdd x)
      invFun := fun x ↦ Multiplicative.ofAdd (σ⁻¹.1 *ᵥ Multiplicative.toAdd x)
      left_inv := fun _ ↦ Multiplicative.toAdd.injective <| by
        simp [Matrix.mulVec_mulVec, ← Submonoid.coe_mul]
      right_inv := fun _ ↦ Multiplicative.toAdd.injective <| by
        simp [Matrix.mulVec_mulVec, ← Submonoid.coe_mul]
      map_mul' := fun _ _ ↦ Multiplicative.toAdd.injective <| by simp [Matrix.mulVec_add] }
  map_one' := MulEquiv.ext fun _ ↦ Multiplicative.toAdd.injective <| by simp
  map_mul' _ _ := MulEquiv.ext fun _ ↦ Multiplicative.toAdd.injective <| by
    simp [Matrix.mulVec_mulVec]
theorem soAction_def (n : ℕ) (σ : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ⇑(soAction n σ) = fun x ↦ Multiplicative.ofAdd (σ.1 *ᵥ Multiplicative.toAdd x) := by rfl
@[simp] theorem soAction_apply (n : ℕ) (σ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (x : Multiplicative (Fin n → ℝ)) :
    soAction n σ x = Multiplicative.ofAdd (σ.1 *ᵥ Multiplicative.toAdd x) := by rfl
theorem toAdd_soAction_apply (n : ℕ) (σ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (x : Multiplicative (Fin n → ℝ)) :
    Multiplicative.toAdd (soAction n σ x) = σ.1 *ᵥ Multiplicative.toAdd x := by rfl
instance instContinuousActionSoAction (n : ℕ) : SemidirectProduct.ContinuousAction (soAction n) :=
  ⟨continuous_ofAdd.comp ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
    (continuous_toAdd.comp continuous_snd))⟩

/-- The **Euclidean group** $E(n) = \mathrm{SO}(n) \times_\tau \mathbb{R}^n$. -/
abbrev EuclideanGroup (n : ℕ) : Type _ :=
  GTau (Matrix.specialOrthogonalGroup (Fin n) ℝ) (Multiplicative (Fin n → ℝ)) (soAction n)
/-- Multiplication law in $E(n)$ (`ssquar.int._GWH.tex`, line 262). -/
theorem euclideanGroup_mul (n : ℕ) (x₁ x₂ : EuclideanGroup n) :
    (x₁ * x₂).right = x₁.right * x₂.right ∧ Multiplicative.toAdd (x₁ * x₂).left =
      Multiplicative.toAdd x₁.left + x₁.right.1 *ᵥ Multiplicative.toAdd x₂.left :=
  ⟨gTau_mul_right x₁ x₂, by rw [gTau_mul_left, toAdd_mul, toAdd_soAction_apply]⟩
/-- Multiplication in $\mathbb{H}(E(n))$ (`ssquar.int._GWH.tex`, line 264; correcting
$\sigma_{\sigma_2}$ to $\sigma_1 \sigma_2$). -/
theorem gwhEuclidean_mul (n : ℕ) (σ₁ σ₂ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (x₁ x₂ : Multiplicative (Fin n → ℝ))
    (ω₁ ω₂ : PontryaginDual (Multiplicative (Fin n → ℝ))) (z₁ z₂ : Circle) :
    mkGWH (τ := soAction n) σ₁ x₁ ω₁ z₁ * mkGWH σ₂ x₂ ω₂ z₂ =
      mkGWH (σ₁ * σ₂) (x₁ * soAction n σ₁ x₂) (ω₁ * dualAction (soAction n) σ₁ ω₂)
        (dualAction (soAction n) σ₁ ω₂ x₁ * z₁ * z₂) := mkGWH_mul σ₁ σ₂ x₁ x₂ ω₁ ω₂ z₁ z₂
/-- Haar scaling factor of `soAction n σ` is $1$ by compactness of $\mathrm{SO}(n)$. -/
theorem mulEquivHaarChar_soAction (n : ℕ) (σ : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    mulEquivHaarChar
      (SemidirectProduct.continuousMulEquivOfContinuousAction (soAction n) σ) = 1 :=
  SemidirectProduct.mulEquivHaarChar_eq_one_of_compactSpace_right (soAction n) σ
/-- **Example 4.2 Haar modulus**: $\delta_{\mathrm{SO}(n)}(\sigma) = 1$. -/
@[simp] theorem deltaH_soAction (n : ℕ) (σ : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    deltaH (soAction n) σ = 1 := by
  ext1; rw [Units.val_one, val_deltaH_apply, mulEquivHaarChar_soAction, inv_one]

/-- Under self-duality `PontryaginDual.piRealMulEquiv n`, $\hat{\tau}_\sigma = \tau_\sigma$
since $(\sigma^{-1})^{\mathsf{T}} = \sigma$. -/
theorem dualAction_soAction_piRealMulEquiv (n : ℕ)
    (σ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (ω : Multiplicative (Fin n → ℝ)) :
    dualAction (soAction n) σ (PontryaginDual.piRealMulEquiv n ω) =
      PontryaginDual.piRealMulEquiv n (soAction n σ ω) := by
  refine PontryaginDual.ext fun x ↦ ?_
  rw [dualAction_apply_apply, PontryaginDual.piRealMulEquiv_apply,
    PontryaginDual.piRealMulEquiv_apply, toAdd_soAction_apply, toAdd_soAction_apply]
  have hinv : σ⁻¹.1 = σ.1ᵀ := by
    change (star σ).1 = σ.1ᵀ; rw [Matrix.specialUnitaryGroup.coe_star,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  congr 2
  change (Multiplicative.toAdd ω) ⬝ᵥ (σ⁻¹.1 *ᵥ Multiplicative.toAdd x) =
    (σ.1 *ᵥ Multiplicative.toAdd ω) ⬝ᵥ Multiplicative.toAdd x
  rw [hinv, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
theorem piRealMulEquiv_symm_dualAction_soAction (n : ℕ)
    (σ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (ξ : PontryaginDual (Multiplicative (Fin n → ℝ))) :
    (PontryaginDual.piRealMulEquiv n).symm (dualAction (soAction n) σ ξ) =
      soAction n σ ((PontryaginDual.piRealMulEquiv n).symm ξ) := by
  apply (PontryaginDual.piRealMulEquiv n).injective
  rw [ContinuousMulEquiv.apply_symm_apply, ← dualAction_soAction_piRealMulEquiv,
    ContinuousMulEquiv.apply_symm_apply]

private noncomputable def piRealDualHomeomorph (n : ℕ) :
    (Fin n → ℝ) ≃ₜ PontryaginDual (Multiplicative (Fin n → ℝ)) :=
  (PontryaginDual.toMultiplicativeHomeomorph (Fin n → ℝ)).trans
    (PontryaginDual.piRealMulEquiv n).toHomeomorph
private theorem piRealChar_mul_star (n : ℕ) (x ξ ω : Fin n → ℝ) :
    (((piRealDualHomeomorph n ξ) (Multiplicative.ofAdd x) : Circle) : ℂ) *
      star (((PontryaginDual.piRealMulEquiv n (Multiplicative.ofAdd ω))
        (Multiplicative.ofAdd x) : Circle) : ℂ) =
      (Real.fourierChar (∑ i : Fin n, x i * (ξ i - ω i)) : ℂ) := by
  rw [RCLike.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul]; congr 1
  change PontryaginDual.piRealMulEquiv n (Multiplicative.ofAdd ξ) (Multiplicative.ofAdd x) *
    (PontryaginDual.piRealMulEquiv n (Multiplicative.ofAdd ω) (Multiplicative.ofAdd x))⁻¹ = _
  simp only [PontryaginDual.piRealMulEquiv_apply, AddCircle.toCircle_apply_mk, div_one,
    ← Real.fourierChar_apply', ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg, ← Finset.sum_sub_distrib, toAdd_ofAdd]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)

section Example42Rep
variable (n : ℕ) [md₁ : MeasurableSpace (PontryaginDual (Multiplicative (Fin n → ℝ)))]
  [hBd₁ : BorelSpace (PontryaginDual (Multiplicative (Fin n → ℝ)))]
private theorem dualMeasure_piReal_eq : PontryaginDual.dualMeasure (piRealHaarMeasure n) =
    (volume : Measure (Fin n → ℝ)).map (piRealDualHomeomorph n) := by
  obtain rfl : md₁ = borel _ := hBd₁.measurable_eq
  let _ := borel (PontryaginDual (Multiplicative (Fin n → ℝ)))
  have hcong : ∀ (mK : MeasurableSpace (Multiplicative (Fin n → ℝ))), mK = borel _ →
      let _ := mK; ∀ (_ : BorelSpace (Multiplicative (Fin n → ℝ)))
        (μ : Measure (Multiplicative (Fin n → ℝ))) (_ : μ.IsHaarMeasure) (_ : μ.Regular),
        μ = (volume : Measure (Fin n → ℝ)).map (PontryaginDual.toMultiplicativeHomeomorph _) →
        PontryaginDual.dualMeasure μ = μ.map (PontryaginDual.piRealMulEquiv n) := by
    intro mK hmK; subst hmK; intro _ _ μ _ _ hμ; subst hμ
    exact PontryaginDual.dualMeasure_multiplicative_pi_real n
  rw [hcong inferInstance BorelSpace.measurable_eq inferInstance (piRealHaarMeasure n)
      (isHaarMeasure_piRealHaarMeasure n) (regular_piRealHaarMeasure n) (piRealHaarMeasure_def n),
    piRealHaarMeasure_def, Measure.map_map
      (map_continuous (PontryaginDual.piRealMulEquiv n)).measurable
      (PontryaginDual.toMultiplicativeHomeomorph (Fin n → ℝ)).continuous.measurable]; rfl
private theorem measurePreserving_piRealDualHomeomorph :
    MeasurePreserving (piRealDualHomeomorph n) (volume : Measure (Fin n → ℝ))
      (PontryaginDual.dualMeasure (piRealHaarMeasure n)) :=
  ⟨(piRealDualHomeomorph n).continuous.measurable, (dualMeasure_piReal_eq n).symm⟩
/-- Canonical unitary identification $L^2(\mathbb{R}^n) \simeq_{\mathrm{li}}
L^2(\widehat{\mathbb{R}^n}, \mu_{\widehat{\mathbb{R}^n}})$ via `piRealMulEquiv n`. -/
noncomputable def piRealDualLpEquiv : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) ≃ₗᵢ[ℂ]
    Lp ℂ 2 (PontryaginDual.dualMeasure (piRealHaarMeasure n)) :=
  lpEquivOfMeasurePreserving (piRealDualHomeomorph n).toMeasurableEquiv
    (measurePreserving_piRealDualHomeomorph n)

private theorem coeFn_transportPiReal {H G : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [Group G] (τ : H →* MulAut (Multiplicative (Fin n → ℝ)))
    [SemidirectProduct.ContinuousAction τ] (e : G →* GWHGroup H (Multiplicative (Fin n → ℝ)) τ)
    (g : G) (h : H) (x ω : Fin n → ℝ) (z : Circle)
    (he_eq : e g = mkGWH h (Multiplicative.ofAdd x)
      (PontryaginDual.piRealMulEquiv n (Multiplicative.ofAdd ω)) z)
    (hδ : deltaH τ h = 1) (warp : (Fin n → ℝ) → Fin n → ℝ)
    (hwarp_qmp : QuasiMeasurePreserving warp volume volume)
    (hwarp_eq : ∀ ξ : Fin n → ℝ, dualAction τ h⁻¹ (piRealDualHomeomorph n ξ *
        (PontryaginDual.piRealMulEquiv n (Multiplicative.ofAdd ω))⁻¹) =
      piRealDualHomeomorph n (warp ξ)) (f : Lp ℂ 2 (volume : Measure (Fin n → ℝ))) :
    (⇑((transportUnitaryRep e (piRealDualLpEquiv n)
      (schrodingerRep τ (piRealHaarMeasure n)) g).1 f) : (Fin n → ℝ) → ℂ)
      =ᵐ[volume] fun ξ ↦ (z : ℂ) * (Real.fourierChar (∑ i : Fin n, x i * (ξ i - ω i)) : ℂ) *
        (f : (Fin n → ℝ) → ℂ) (warp ξ) := by
  let μK := piRealHaarMeasure n; let he := measurePreserving_piRealDualHomeomorph n
  let d := (piRealDualHomeomorph n).toMeasurableEquiv
  have hL : (transportUnitaryRep e (piRealDualLpEquiv n) (schrodingerRep τ μK) g).1 f =
      Lp.compMeasurePreserving (⇑(piRealDualHomeomorph n)) he
        ((schrodingerRep τ μK (e g)).1 (piRealDualLpEquiv n f)) := rfl
  have hR : piRealDualLpEquiv n f = Lp.compMeasurePreserving (⇑d.symm) (he.symm d) f := rfl
  filter_upwards [Lp.coeFn_compMeasurePreserving
      ((schrodingerRep τ μK (e g)).1 (piRealDualLpEquiv n f)) he,
    he.quasiMeasurePreserving.ae_eq_comp
      (coeFn_schrodingerRep_apply τ μK (e g) (piRealDualLpEquiv n f)),
    hwarp_qmp.ae_eq_comp (he.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f (he.symm d)))] with ξ hξ1 hξ2 hξ3
  simp only [Function.comp_apply] at hξ2 hξ3
  rw [hL, hξ1, Function.comp_apply, hξ2, he_eq]
  simp only [gwhH_mkGWH, gwhK_mkGWH, gwhOmega_mkGWH, gwhZ_mkGWH, hδ, Units.val_one,
    NNReal.coe_one, Real.one_rpow, Complex.ofReal_one, one_mul]
  rw [hwarp_eq ξ, hR, hξ3, (show d.symm (piRealDualHomeomorph n (warp ξ)) = warp ξ from
      (piRealDualHomeomorph n).symm_apply_apply (warp ξ)),
    show ∀ a b c d' : ℂ, a * b * c * d' = a * (b * c) * d' from fun _ _ _ _ ↦ by ring,
    piRealChar_mul_star n x ξ ω]

/-- **Example 4.2 representation on $L^2(\mathbb{R}^n)$**. -/
noncomputable def euclideanSchrodingerRep :
    GWHGroup (Matrix.specialOrthogonalGroup (Fin n) ℝ) (Multiplicative (Fin n → ℝ))
        (soAction n) →* unitary (Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (Fin n → ℝ))) :=
  transportUnitaryRep (MonoidHom.id _) (piRealDualLpEquiv n)
    (schrodingerRep (soAction n) (piRealHaarMeasure n))
theorem euclideanSchrodingerRep_apply
    (g : GWHGroup (Matrix.specialOrthogonalGroup (Fin n) ℝ) (Multiplicative (Fin n → ℝ))
      (soAction n)) (f : Lp ℂ 2 (volume : Measure (Fin n → ℝ))) :
    (euclideanSchrodingerRep n g : _ →L[ℂ] _) f = (piRealDualLpEquiv n).symm
      ((schrodingerRep (soAction n) (piRealHaarMeasure n) g : _ →L[ℂ] _)
        (piRealDualLpEquiv n f)) := by rfl
/-- **Example 4.2 pointwise formula on $L^2(\mathbb{R}^n)$** (`ssquar.int._GWH.tex`, line 267,
including `(z : ℂ)` omitted in display). -/
theorem coeFn_euclideanSchrodingerRep (σ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (x ω : Fin n → ℝ) (z : Circle) (f : Lp ℂ 2 (volume : Measure (Fin n → ℝ))) :
    (⇑((euclideanSchrodingerRep n (mkGWH σ (Multiplicative.ofAdd x)
          (PontryaginDual.piRealMulEquiv n (Multiplicative.ofAdd ω)) z) :
        Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →L[ℂ]
          Lp ℂ 2 (volume : Measure (Fin n → ℝ))) f) : (Fin n → ℝ) → ℂ)
      =ᵐ[volume] fun ξ ↦ (z : ℂ) * (Real.fourierChar (∑ i : Fin n, x i * (ξ i - ω i)) : ℂ) *
        (f : (Fin n → ℝ) → ℂ) (σ⁻¹.1 *ᵥ (ξ - ω)) := by
  have hdet : LinearMap.det (Matrix.toLin' σ⁻¹.1) = 1 :=
    (LinearMap.det_toLin' _).trans (Matrix.mem_specialOrthogonalGroup_iff.mp σ⁻¹.2).2
  have hmp : MeasurePreserving (fun ξ : Fin n → ℝ ↦ σ⁻¹.1 *ᵥ (ξ - ω)) volume volume := by
    rw [show (fun ξ : Fin n → ℝ ↦ σ⁻¹.1 *ᵥ (ξ - ω)) = (· + -(σ⁻¹.1 *ᵥ ω)) ∘ Matrix.toLin' σ⁻¹.1
      from funext fun _ ↦ by simp [sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg]]
    exact MeasurePreserving.comp ⟨by fun_prop, map_add_right_eq_self _ _⟩
      ⟨(Matrix.toLin' σ⁻¹.1).continuous_of_finiteDimensional.measurable, by
        simpa [hdet] using Real.map_linearMap_volume_pi_eq_smul_volume_pi
          (f := Matrix.toLin' σ⁻¹.1) (by rw [hdet]; exact one_ne_zero)⟩
  refine coeFn_transportPiReal n (soAction n) (MonoidHom.id _) _ σ x ω z rfl (deltaH_soAction n σ)
    _ hmp.quasiMeasurePreserving (fun ξ ↦ ?_) f
  change dualAction (soAction n) σ⁻¹ (PontryaginDual.piRealMulEquiv n (Multiplicative.ofAdd ξ) *
    (PontryaginDual.piRealMulEquiv n (Multiplicative.ofAdd ω))⁻¹) = _
  rw [← map_inv, ← map_mul, ← div_eq_mul_inv, ← ofAdd_sub, dualAction_soAction_piRealMulEquiv,
    soAction_apply]; rfl
/-- **Example 4.2 irreducibility** of `schrodingerRep (soAction n)`. -/
theorem isIrreducible_schrodingerRep_euclidean :
    IsIrreducibleUnitaryRep (schrodingerRep (soAction n) (piRealHaarMeasure n)) :=
  isIrreducible_schrodingerRep_of_compactSpace (soAction n) (piRealHaarMeasure n)
/-- **Example 4.2 irreducibility on $L^2(\mathbb{R}^n)$**. -/
theorem isIrreducible_euclideanSchrodingerRep :
    IsIrreducibleUnitaryRep (euclideanSchrodingerRep n) :=
  isIrreducible_transportUnitaryRep Function.surjective_id (piRealDualLpEquiv n)
    (isIrreducible_schrodingerRep_euclidean n)

section Example42Orth
variable [MeasurableSpace (Matrix.specialOrthogonalGroup (Fin n) ℝ)]
  [BorelSpace (Matrix.specialOrthogonalGroup (Fin n) ℝ)] [MeasurableSpace (EuclideanGroup n)]
  [BorelSpace (EuclideanGroup n)]
  [MeasurableSpace (GWHGroup (Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (Multiplicative (Fin n → ℝ)) (soAction n))]
  [BorelSpace (GWHGroup (Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (Multiplicative (Fin n → ℝ)) (soAction n))]
/-- **Example 4.2 orthogonality** on $L^2(\widehat{\mathbb{R}^n})$. -/
theorem orthogonality_schrodingerRep_euclidean
    (φ ψ : Lp ℂ 2 (PontryaginDual.dualMeasure (piRealHaarMeasure n))) :
    let μ := gwhHaarMeasure (soAction n) (PontryaginDual.dualMeasure (piRealHaarMeasure n))
      (piRealHaarMeasure n) (TauCeti.haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ))
    Integrable (fun x ↦ ‖⟪(schrodingerRep (soAction n) (piRealHaarMeasure n) x : _ →L[ℂ] _)
        ψ, φ⟫_ℂ‖ ^ 2) μ ∧
      ∫ x, ‖⟪(schrodingerRep (soAction n) (piRealHaarMeasure n) x : _ →L[ℂ] _) ψ, φ⟫_ℂ‖ ^ 2 ∂μ =
        ‖φ‖ ^ 2 * ‖ψ‖ ^ 2 :=
  integral_norm_sq_inner_schrodingerRep_haarProb (soAction n) (piRealHaarMeasure n) φ ψ
/-- **Example 4.2 square-integrability** of `schrodingerRep (soAction n)`. -/
theorem isSquareIntegrable_schrodingerRep_euclidean :
    IsSquareIntegrableRep (schrodingerRep (soAction n) (piRealHaarMeasure n))
      (gwhHaarMeasure (soAction n) (PontryaginDual.dualMeasure (piRealHaarMeasure n))
        (piRealHaarMeasure n) (TauCeti.haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ))) :=
  (isSquareIntegrable_schrodingerRep_iff_compactSpace (soAction n) (piRealHaarMeasure n)
    (TauCeti.haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ))).mpr inferInstance
/-- **Example 4.2 orthogonality** of `euclideanSchrodingerRep n` on $\mathbb{H}(E(n))$. -/
theorem orthogonality_euclideanSchrodingerRep (φ ψ : Lp ℂ 2 (volume : Measure (Fin n → ℝ))) :
    let μ := gwhHaarMeasure (soAction n) (PontryaginDual.dualMeasure (piRealHaarMeasure n))
      (piRealHaarMeasure n) (TauCeti.haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ))
    Integrable (fun x ↦ ‖⟪(euclideanSchrodingerRep n x : _ →L[ℂ] _) ψ, φ⟫_ℂ‖ ^ 2) μ ∧
      ∫ x, ‖⟪(euclideanSchrodingerRep n x : _ →L[ℂ] _) ψ, φ⟫_ℂ‖ ^ 2 ∂μ = ‖φ‖ ^ 2 * ‖ψ‖ ^ 2 :=
  orthogonality_transportUnitaryRep (ContinuousMulEquiv.refl _) (piRealDualLpEquiv n)
    (schrodingerRep (soAction n) (piRealHaarMeasure n)) _ _ Measure.map_id.symm
    (orthogonality_schrodingerRep_euclidean n) φ ψ
/-- **Example 4.2 square-integrability**: `euclideanSchrodingerRep n` on $\mathbb{H}(E(n))$. -/
theorem isSquareIntegrable_euclideanSchrodingerRep :
    IsSquareIntegrableRep (euclideanSchrodingerRep n)
      (gwhHaarMeasure (soAction n) (PontryaginDual.dualMeasure (piRealHaarMeasure n))
        (piRealHaarMeasure n) (TauCeti.haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ))) :=
  isSquareIntegrable_transportUnitaryRep (ContinuousMulEquiv.refl _) (piRealDualLpEquiv n)
    (schrodingerRep (soAction n) (piRealHaarMeasure n)) _ _ Measure.map_id.symm
    (isSquareIntegrable_schrodingerRep_euclidean n)
end Example42Orth

/-- Literal $z$-independent operator family matching the display on line 267 of
`ssquar.int._GWH.tex`, obtained by fixing $z = 1$ in `euclideanSchrodingerRep n`. -/
noncomputable def euclideanSchrodingerOmittedZ
    (g : GWHGroup (Matrix.specialOrthogonalGroup (Fin n) ℝ) (Multiplicative (Fin n → ℝ))
      (soAction n)) :
    Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →L[ℂ] Lp ℂ 2 (volume : Measure (Fin n → ℝ)) :=
  (euclideanSchrodingerRep n (mkGWH (gwhH g) (gwhK g) (gwhOmega g) 1) : _ →L[ℂ] _)
/-- Definitional unfolding of `euclideanSchrodingerOmittedZ`. -/
theorem euclideanSchrodingerOmittedZ_def
    (g : GWHGroup (Matrix.specialOrthogonalGroup (Fin n) ℝ) (Multiplicative (Fin n → ℝ))
      (soAction n)) :
    euclideanSchrodingerOmittedZ n g =
      (euclideanSchrodingerRep n (mkGWH (gwhH g) (gwhK g) (gwhOmega g) 1) : _ →L[ℂ] _) := by
  rfl
/-- Pointwise formula for `euclideanSchrodingerOmittedZ`, matching the literal $z$-omitted
display on line 267 of `ssquar.int._GWH.tex`. -/
theorem coeFn_euclideanSchrodingerOmittedZ (σ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (x ω : Fin n → ℝ) (z : Circle) (f : Lp ℂ 2 (volume : Measure (Fin n → ℝ))) :
    (⇑(euclideanSchrodingerOmittedZ n (mkGWH σ (Multiplicative.ofAdd x)
          (PontryaginDual.piRealMulEquiv n (Multiplicative.ofAdd ω)) z) f) :
        (Fin n → ℝ) → ℂ) =ᵐ[volume]
      fun ξ ↦ (Real.fourierChar (∑ i : Fin n, x i * (ξ i - ω i)) : ℂ) *
        (f : (Fin n → ℝ) → ℂ) (σ⁻¹.1 *ᵥ (ξ - ω)) := by
  rw [euclideanSchrodingerOmittedZ_def, gwhH_mkGWH, gwhK_mkGWH, gwhOmega_mkGWH]
  filter_upwards [coeFn_euclideanSchrodingerRep n σ x ω 1 f] with ξ hξ
  simpa [Circle.coe_one] using hξ
end Example42Rep

/-- **Section 4 Example 4.2 discrepancy witness**: on $n = 2$, any operator family $\pi_0$ matching
the $z$-omitted formula $\pi_0(\sigma, x, \omega, z)f(\xi) = e^{2\pi i x \cdot (\xi - \omega)}
f(\sigma^{-1}(\xi - \omega))$ on line 267 of `ssquar.int._GWH.tex` fails to be multiplicative
on $\mathbb{H}(E(2))$ (in particular `euclideanSchrodingerOmittedZ 2` violates multiplicativity on
`g₁ * g₂` and disagrees with `euclideanSchrodingerRep 2` at `z = -1`). -/
theorem counterexample_example42_omitted_z :
    let SO₂ := Matrix.specialOrthogonalGroup (Fin 2) ℝ
    let _ := borel (PontryaginDual (Multiplicative (Fin 2 → ℝ)))
    have _ : BorelSpace (PontryaginDual (Multiplicative (Fin 2 → ℝ))) := ⟨rfl⟩
    let g₁ : GWHGroup SO₂ (Multiplicative (Fin 2 → ℝ)) (soAction 2) :=
      mkGWH 1 (Multiplicative.ofAdd ![1 / 2, 0]) 1 1
    let g₂ : GWHGroup SO₂ (Multiplicative (Fin 2 → ℝ)) (soAction 2) :=
      mkGWH 1 1 (PontryaginDual.piRealMulEquiv 2 (Multiplicative.ofAdd ![1, 0])) 1
    let g₀ : GWHGroup SO₂ (Multiplicative (Fin 2 → ℝ)) (soAction 2) := mkGWH 1 1 1 (-1)
    (∃ f : Lp ℂ 2 (volume : Measure (Fin 2 → ℝ)), f ≠ 0) ∧
      (∀ (σ : SO₂) (x ω : Fin 2 → ℝ) (z : Circle)
          (f : Lp ℂ 2 (volume : Measure (Fin 2 → ℝ))),
        (⇑(euclideanSchrodingerOmittedZ 2 (mkGWH σ (Multiplicative.ofAdd x)
            (PontryaginDual.piRealMulEquiv 2 (Multiplicative.ofAdd ω)) z) f) :
          (Fin 2 → ℝ) → ℂ) =ᵐ[volume]
          fun ξ ↦ (Real.fourierChar (∑ i : Fin 2, x i * (ξ i - ω i)) : ℂ) *
            (f : (Fin 2 → ℝ) → ℂ) (σ⁻¹.1 *ᵥ (ξ - ω))) ∧
      ∀ (π₀ : GWHGroup SO₂ (Multiplicative (Fin 2 → ℝ)) (soAction 2) →
          Lp ℂ 2 (volume : Measure (Fin 2 → ℝ)) →L[ℂ] Lp ℂ 2 (volume : Measure (Fin 2 → ℝ))),
        (∀ (σ : SO₂) (x ω : Fin 2 → ℝ) (z : Circle)
            (f : Lp ℂ 2 (volume : Measure (Fin 2 → ℝ))),
          (⇑(π₀ (mkGWH σ (Multiplicative.ofAdd x)
              (PontryaginDual.piRealMulEquiv 2 (Multiplicative.ofAdd ω)) z) f) :
            (Fin 2 → ℝ) → ℂ) =ᵐ[volume]
            fun ξ ↦ (Real.fourierChar (∑ i : Fin 2, x i * (ξ i - ω i)) : ℂ) *
              (f : (Fin 2 → ℝ) → ℂ) (σ⁻¹.1 *ᵥ (ξ - ω))) →
        ∀ f : Lp ℂ 2 (volume : Measure (Fin 2 → ℝ)), f ≠ 0 →
          π₀ (g₁ * g₂) f ≠ π₀ g₁ (π₀ g₂ f) ∧
            π₀ g₀ f ≠ (euclideanSchrodingerRep 2 g₀ : _ →L[ℂ] _) f := by
  intro SO₂ _ _ g₁ g₂ g₀
  obtain ⟨ψ₀, hψ₀_ne⟩ := exists_ne_zero_lp_pontryaginDual (piRealHaarMeasure 2)
  refine ⟨⟨(piRealDualLpEquiv 2).symm ψ₀, fun h0 ↦
      hψ₀_ne ((piRealDualLpEquiv 2).symm.injective (h0.trans (map_zero _).symm))⟩,
    fun σ x ω z f ↦ coeFn_euclideanSchrodingerOmittedZ 2 σ x ω z f, fun π₀ hπ₀ f hf ↦ ?_⟩
  have hchar_pos : Real.fourierChar (1 / 2 : ℝ) = (-1 : Circle) := Circle.ext <| by
    rw [Real.fourierChar_apply,
      show ((2 * Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one]
  have hchar_neg : ((Real.fourierChar (-1 / 2 : ℝ) : Circle) : ℂ) = (-1 : ℂ) := by
    rw [Real.fourierChar_apply,
      show ((2 * Real.pi * (-1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hmul : g₁ * g₂ = mkGWH 1 (Multiplicative.ofAdd ![1 / 2, 0])
      (PontryaginDual.piRealMulEquiv 2 (Multiplicative.ofAdd ![1, 0])) (-1) := by
    dsimp only [g₁, g₂]
    rw [gwhEuclidean_mul]
    simp only [map_one, MulAut.one_apply, one_mul, mul_one]
    congr 1
    rw [PontryaginDual.piRealMulEquiv_apply, AddCircle.toCircle_apply_mk, div_one,
      ← Real.fourierChar_apply']
    simp only [toAdd_ofAdd, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, mul_zero, add_zero]
    exact hchar_pos
  have h12_1 : (⇑(π₀ g₁ (π₀ g₂ f)) : (Fin 2 → ℝ) → ℂ) =ᵐ[volume] fun ξ ↦
      (Real.fourierChar (1 / 2 * ξ 0) : ℂ) * (⇑(π₀ g₂ f) : (Fin 2 → ℝ) → ℂ) ξ := by
    filter_upwards [hπ₀ 1 ![1 / 2, 0] 0 1 (π₀ g₂ f)] with ξ hξ
    simp only [ofAdd_zero, map_one, Pi.zero_apply, sub_zero, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero,
      inv_one, OneMemClass.coe_one, Matrix.one_mulVec] at hξ
    exact hξ
  have h12_2 : (⇑(π₀ g₂ f) : (Fin 2 → ℝ) → ℂ) =ᵐ[volume] fun ξ ↦
      (f : (Fin 2 → ℝ) → ℂ) (ξ - ![1, 0]) := by
    filter_upwards [hπ₀ 1 0 ![1, 0] 1 f] with ξ hξ
    simp only [ofAdd_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      AddChar.map_zero_eq_one, Circle.coe_one, one_mul, inv_one, OneMemClass.coe_one,
      Matrix.one_mulVec] at hξ
    exact hξ
  have hprod : (⇑(π₀ (g₁ * g₂) f) : (Fin 2 → ℝ) → ℂ) =ᵐ[volume] fun ξ ↦
      -(Real.fourierChar (1 / 2 * ξ 0) : ℂ) * (f : (Fin 2 → ℝ) → ℂ) (ξ - ![1, 0]) := by
    filter_upwards [hπ₀ 1 ![1 / 2, 0] ![1, 0] (-1) f] with ξ hξ
    rw [hmul, hξ]
    have hsum : ∑ i : Fin 2, ![1 / 2, 0] i * (ξ i - ![1, 0] i) =
        1 / 2 * ξ 0 + (-1 / 2 : ℝ) := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; ring
    rw [show ((1 : SO₂)⁻¹.1 *ᵥ (ξ - ![1, 0])) = ξ - ![1, 0] by simp, hsum,
      AddChar.map_add_eq_mul, Circle.coe_mul, hchar_neg]; ring
  constructor
  · intro heq
    have hzero_shift : (fun ξ : Fin 2 → ℝ ↦ (f : (Fin 2 → ℝ) → ℂ) (ξ - ![1, 0])) =ᵐ[volume] 0 := by
      filter_upwards [h12_1, h12_2, hprod] with ξ ha hb hc
      have hpt : -(Real.fourierChar (1 / 2 * ξ 0) : ℂ) * (f : (Fin 2 → ℝ) → ℂ) (ξ - ![1, 0]) =
          (Real.fourierChar (1 / 2 * ξ 0) : ℂ) * (f : (Fin 2 → ℝ) → ℂ) (ξ - ![1, 0]) := by
        rw [← hc, heq, ha, hb]
      have hmul0 : (2 * (Real.fourierChar (1 / 2 * ξ 0) : ℂ)) *
          (f : (Fin 2 → ℝ) → ℂ) (ξ - ![1, 0]) = 0 := by linear_combination -hpt
      have hne0 : (2 * (Real.fourierChar (1 / 2 * ξ 0) : ℂ)) ≠ 0 :=
        mul_ne_zero (by norm_num) (Circle.coe_ne_zero _)
      exact (mul_eq_zero.mp hmul0).resolve_left hne0
    have hqmp : QuasiMeasurePreserving (fun η : Fin 2 → ℝ ↦ η + ![1, 0]) volume volume :=
      ⟨(by fun_prop : Measurable (fun η : Fin 2 → ℝ ↦ η + ![1, 0])).aemeasurable,
        (map_add_right_eq_self volume (![1, 0] : Fin 2 → ℝ)).absolutelyContinuous⟩
    have hf0 : f = 0 := Lp.ext <| by
      filter_upwards [hqmp.ae_eq_comp hzero_shift, Lp.coeFn_zero ℂ 2 volume] with η h1 h2
      dsimp only [Function.comp_apply] at h1
      rw [add_sub_cancel_right] at h1
      exact h1.trans h2.symm
    exact hf hf0
  · intro heq
    have h1 := hπ₀ 1 0 0 (-1) f
    have h2 := coeFn_euclideanSchrodingerRep 2 1 0 0 (-1) f
    have hf0 : f = 0 := Lp.ext <| by
      filter_upwards [h1, h2, Lp.coeFn_zero ℂ 2 volume] with ξ ha hb hc
      have hpt : (f : (Fin 2 → ℝ) → ℂ) ξ = -(f : (Fin 2 → ℝ) → ℂ) ξ := by
        have hpt0 : (⇑(π₀ g₀ f) : (Fin 2 → ℝ) → ℂ) ξ =
            (⇑((euclideanSchrodingerRep 2 g₀ :
              Lp ℂ 2 (volume : Measure (Fin 2 → ℝ)) →L[ℂ]
                Lp ℂ 2 (volume : Measure (Fin 2 → ℝ))) f) : (Fin 2 → ℝ) → ℂ) ξ :=
          congrArg (fun u : Lp ℂ 2 (volume : Measure (Fin 2 → ℝ)) ↦ (u : (Fin 2 → ℝ) → ℂ) ξ) heq
        simp only [ofAdd_zero, map_one, Pi.zero_apply, sub_zero, zero_mul,
          Finset.sum_const_zero, AddChar.map_zero_eq_one, Circle.coe_one, one_mul,
          inv_one, OneMemClass.coe_one, Matrix.one_mulVec, Circle.coe_neg, neg_one_mul] at ha hb
        exact ha.symm.trans (hpt0.trans hb)
      have h2f : (2 : ℂ) * (f : (Fin 2 → ℝ) → ℂ) ξ = 0 := by linear_combination hpt
      exact ((mul_eq_zero.mp h2f).resolve_left (by norm_num)).trans hc.symm
    exact hf hf0
end Example42

/-! ### 3. Example 4.3: The Classical Heisenberg Group $\mathbb{H}(\mathbb{R}^n)$ -/

section Example43
/-- Classical Heisenberg twist
$\theta : \mathbb{R}^n \to* \mathrm{MulAut}(\mathbb{R}^n \times \mathbb{T})$. -/
noncomputable def classicalHeisenbergTwist (n : ℕ) :
    Multiplicative (Fin n → ℝ) →* MulAut (Multiplicative (Fin n → ℝ) × Circle) where
  toFun x :=
    { toFun := fun p ↦ (p.1, p.2 * Real.fourierChar
        (∑ i : Fin n, Multiplicative.toAdd x i * Multiplicative.toAdd p.1 i))
      invFun := fun p ↦ (p.1, p.2 * (Real.fourierChar
        (∑ i : Fin n, Multiplicative.toAdd x i * Multiplicative.toAdd p.1 i))⁻¹)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (mul_inv_cancel_right _ _)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (inv_mul_cancel_right _ _)
      map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Prod.ext rfl (by
        simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, Pi.add_apply, mul_add,
          Finset.sum_add_distrib, AddChar.map_add_eq_mul]; ac_rfl) }
  map_one' := MulEquiv.ext fun ⟨_, _⟩ ↦ Prod.ext rfl (by simp)
  map_mul' _ _ := MulEquiv.ext fun ⟨_, _⟩ ↦ Prod.ext rfl (by
    simp only [MulAut.mul_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_mul, Pi.add_apply,
      add_mul, Finset.sum_add_distrib, AddChar.map_add_eq_mul]; ac_rfl)
theorem classicalHeisenbergTwist_def (n : ℕ) (x : Multiplicative (Fin n → ℝ)) :
    ⇑(classicalHeisenbergTwist n x) = fun p : Multiplicative (Fin n → ℝ) × Circle ↦ (p.1, p.2 *
      Real.fourierChar (∑ i : Fin n, Multiplicative.toAdd x i * Multiplicative.toAdd p.1 i)) :=
  by rfl
@[simp] theorem classicalHeisenbergTwist_apply (n : ℕ) (x y : Multiplicative (Fin n → ℝ))
    (z : Circle) : classicalHeisenbergTwist n x (y, z) = (y, z * Real.fourierChar
      (∑ i : Fin n, Multiplicative.toAdd x i * Multiplicative.toAdd y i)) := by rfl
instance instContinuousActionClassicalHeisenbergTwist (n : ℕ) :
    SemidirectProduct.ContinuousAction (classicalHeisenbergTwist n) where
  continuous_apply := (continuous_fst.comp continuous_snd).prodMk
    ((continuous_snd.comp continuous_snd).mul (Real.continuous_fourierChar.comp (by fun_prop)))
/-- The **classical Heisenberg group**
$\mathbb{H}(\mathbb{R}^n) = \mathbb{R}^n \times_\theta (\mathbb{R}^n \times \mathbb{T})$. -/
abbrev ClassicalHeisenberg (n : ℕ) : Type _ :=
  SemidirectProduct (Multiplicative (Fin n → ℝ) × Circle) (Multiplicative (Fin n → ℝ))
    (classicalHeisenbergTwist n)
/-- Construct an element $(x, \omega, z)$ in `ClassicalHeisenberg n`. -/
def mkClassicalHeisenberg (n : ℕ) (x ω : Multiplicative (Fin n → ℝ)) (z : Circle) :
    ClassicalHeisenberg n := ⟨(ω, z), x⟩
theorem mkClassicalHeisenberg_def (n : ℕ) (x ω : Multiplicative (Fin n → ℝ)) (z : Circle) :
    mkClassicalHeisenberg n x ω z = ⟨(ω, z), x⟩ := by rfl
/-- Explicit group multiplication in `ClassicalHeisenberg n`. -/
theorem mkClassicalHeisenberg_mul (n : ℕ) (x₁ x₂ ω₁ ω₂ : Multiplicative (Fin n → ℝ))
    (z₁ z₂ : Circle) : mkClassicalHeisenberg n x₁ ω₁ z₁ * mkClassicalHeisenberg n x₂ ω₂ z₂ =
      mkClassicalHeisenberg n (x₁ * x₂) (ω₁ * ω₂) (z₁ * z₂ * Real.fourierChar
        (∑ i : Fin n, Multiplicative.toAdd x₁ i * Multiplicative.toAdd ω₂ i)) := by
  rw [mkClassicalHeisenberg_def, mkClassicalHeisenberg_def, mkClassicalHeisenberg_def]
  refine SemidirectProduct.ext (Prod.ext rfl ?_) rfl
  rw [SemidirectProduct.mul_left, classicalHeisenbergTwist_apply, Prod.snd_mul, mul_assoc]

/-- Topological group isomorphism
$\mathbb{H}(\mathrm{PUnit} \times_1 \mathbb{R}^n) \simeqₜ^* \mathbb{H}(\mathbb{R}^n)$. -/
noncomputable def gwhPUnitPiRealEquiv (n : ℕ) :
    GWHGroup PUnit.{1} (Multiplicative (Fin n → ℝ)) 1 ≃ₜ* ClassicalHeisenberg n :=
  let eLeft : PontryaginDual (Multiplicative (Fin n → ℝ)) × Circle ≃ₜ*
      Multiplicative (Fin n → ℝ) × Circle :=
    { toMulEquiv := (PontryaginDual.piRealMulEquiv n).symm.toMulEquiv.prodCongr (MulEquiv.refl _)
      continuous_toFun := ((map_continuous (PontryaginDual.piRealMulEquiv n).symm).comp
        continuous_fst).prodMk continuous_snd
      continuous_invFun := ((map_continuous (PontryaginDual.piRealMulEquiv n)).comp
        continuous_fst).prodMk continuous_snd }
  (gwhPUnitEquivStandard (Multiplicative (Fin n → ℝ))).trans
    (SemidirectProduct.congrContinuousMulEquiv eLeft (ContinuousMulEquiv.refl _) fun x ⟨ω, z⟩ ↦ by
      have hchar : ω x = Real.fourierChar (∑ i : Fin n, Multiplicative.toAdd x i *
          Multiplicative.toAdd ((PontryaginDual.piRealMulEquiv n).symm ω) i) := by
        conv_lhs => rw [← (PontryaginDual.piRealMulEquiv n).apply_symm_apply ω]
        rw [PontryaginDual.piRealMulEquiv_apply, AddCircle.toCircle_apply_mk, div_one,
          ← Real.fourierChar_apply']
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      change ((PontryaginDual.piRealMulEquiv n).symm ω, ω x * z) =
        ((PontryaginDual.piRealMulEquiv n).symm ω, z * Real.fourierChar _)
      rw [hchar, mul_comm]; rfl)
theorem gwhPUnitPiRealEquiv_def (n : ℕ) (g : GWHGroup PUnit.{1} (Multiplicative (Fin n → ℝ)) 1) :
    gwhPUnitPiRealEquiv n g = mkClassicalHeisenberg n (gwhK g)
      ((PontryaginDual.piRealMulEquiv n).symm (gwhOmega g)) (gwhZ g) := by
  rw [gwhPUnitPiRealEquiv, ContinuousMulEquiv.trans_apply, gwhPUnitEquivStandard_def,
    SemidirectProduct.congrContinuousMulEquiv_apply]; rfl
@[simp] theorem gwhPUnitPiRealEquiv_apply (n : ℕ) (h : PUnit.{1})
    (x ω : Multiplicative (Fin n → ℝ)) (z : Circle) :
    gwhPUnitPiRealEquiv n (mkGWH h x (PontryaginDual.piRealMulEquiv n ω) z) =
      mkClassicalHeisenberg n x ω z := by
  rw [gwhPUnitPiRealEquiv_def, gwhK_mkGWH, gwhOmega_mkGWH, gwhZ_mkGWH,
    ContinuousMulEquiv.symm_apply_apply]
@[simp] theorem gwhPUnitPiRealEquiv_symm_apply (n : ℕ) (x ω : Multiplicative (Fin n → ℝ))
    (z : Circle) : (gwhPUnitPiRealEquiv n).symm (mkClassicalHeisenberg n x ω z) =
      mkGWH () x (PontryaginDual.piRealMulEquiv n ω) z := by
  rw [ContinuousMulEquiv.symm_apply_eq, gwhPUnitPiRealEquiv_apply]

/-- Unweighted product Haar measure on `ClassicalHeisenberg n`. -/
noncomputable def classicalHeisenbergHaarMeasure (n : ℕ)
    [MeasurableSpace (ClassicalHeisenberg n)] : Measure (ClassicalHeisenberg n) :=
  (((piRealHaarMeasure n).prod (TauCeti.haarProb Circle)).prod (piRealHaarMeasure n)).map
    (SemidirectProduct.homeomorphProd (φ := classicalHeisenbergTwist n)).symm
theorem classicalHeisenbergHaarMeasure_def (n : ℕ)
    [MeasurableSpace (ClassicalHeisenberg n)] : classicalHeisenbergHaarMeasure n =
      (((piRealHaarMeasure n).prod (TauCeti.haarProb Circle)).prod (piRealHaarMeasure n)).map
        (SemidirectProduct.homeomorphProd (φ := classicalHeisenbergTwist n)).symm := by rfl

section Example43Rep
variable (n : ℕ) [MeasurableSpace (PontryaginDual (Multiplicative (Fin n → ℝ)))]
  [BorelSpace (PontryaginDual (Multiplicative (Fin n → ℝ)))]
/-- **Example 4.3 Schrödinger representation** of $\mathbb{H}(\mathbb{R}^n)$ on
$L^2(\mathbb{R}^n)$. -/
noncomputable def heisenbergSchrodingerRep :
    ClassicalHeisenberg n →* unitary (Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (Fin n → ℝ))) :=
  transportUnitaryRep (gwhPUnitPiRealEquiv n).symm.toMonoidHom (piRealDualLpEquiv n)
    (schrodingerRep (1 : PUnit.{1} →* MulAut (Multiplicative (Fin n → ℝ))) (piRealHaarMeasure n))
theorem heisenbergSchrodingerRep_apply (g : ClassicalHeisenberg n)
    (f : Lp ℂ 2 (volume : Measure (Fin n → ℝ))) :
    (heisenbergSchrodingerRep n g : _ →L[ℂ] _) f = (piRealDualLpEquiv n).symm
      ((schrodingerRep (1 : PUnit.{1} →* MulAut (Multiplicative (Fin n → ℝ)))
        (piRealHaarMeasure n) ((gwhPUnitPiRealEquiv n).symm g) : _ →L[ℂ] _)
        (piRealDualLpEquiv n f)) := by rfl
/-- **Example 4.3 pointwise formula on $L^2(\mathbb{R}^n)$** (`ssquar.int._GWH.tex`, line 272):
$\pi(x, \omega, z)f(\xi) = z\,e^{2\pi i x \cdot (\xi - \omega)}\,f(\xi - \omega)$. -/
theorem coeFn_heisenbergSchrodingerRep (x ω : Multiplicative (Fin n → ℝ)) (z : Circle)
    (f : Lp ℂ 2 (volume : Measure (Fin n → ℝ))) :
    (⇑((heisenbergSchrodingerRep n (mkClassicalHeisenberg n x ω z) :
        Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →L[ℂ]
          Lp ℂ 2 (volume : Measure (Fin n → ℝ))) f) : (Fin n → ℝ) → ℂ)
      =ᵐ[volume] fun ξ ↦ (z : ℂ) * (Real.fourierChar (∑ i : Fin n,
          Multiplicative.toAdd x i * (ξ i - Multiplicative.toAdd ω i)) : ℂ) *
        (f : (Fin n → ℝ) → ℂ) (ξ - Multiplicative.toAdd ω) := by
  refine coeFn_transportPiReal n (1 : PUnit.{1} →* MulAut _)
    (gwhPUnitPiRealEquiv n).symm.toMonoidHom (mkClassicalHeisenberg n x ω z) ()
    (Multiplicative.toAdd x) (Multiplicative.toAdd ω) z ?_ (deltaH_punit ())
    (fun ξ ↦ ξ - Multiplicative.toAdd ω)
    ⟨(by fun_prop : Measurable (fun ξ : Fin n → ℝ ↦ ξ - Multiplicative.toAdd ω)).aemeasurable,
      by simp_rw [sub_eq_add_neg]; rw [map_add_right_eq_self]⟩ (fun ξ ↦ ?_) f
  · change (gwhPUnitPiRealEquiv n).symm (mkClassicalHeisenberg n x ω z) = _; simp [ofAdd_toAdd]
  · change dualAction (1 : PUnit.{1} →* MulAut _) ()⁻¹
      (PontryaginDual.piRealMulEquiv n (Multiplicative.ofAdd ξ) *
        (PontryaginDual.piRealMulEquiv n (Multiplicative.ofAdd (Multiplicative.toAdd ω)))⁻¹) = _
    rw [dualAction_punit, ← map_inv, ← map_mul, ← div_eq_mul_inv, ← ofAdd_sub]; rfl
/-- **Example 4.3 irreducibility** of `heisenbergSchrodingerRep n`. -/
theorem isIrreducible_heisenbergSchrodingerRep :
    IsIrreducibleUnitaryRep (heisenbergSchrodingerRep n) :=
  isIrreducible_transportUnitaryRep (gwhPUnitPiRealEquiv n).symm.surjective
    (piRealDualLpEquiv n) (isIrreducible_schrodingerRep_punit (piRealHaarMeasure n))

section Example43Orth
variable [MeasurableSpace (ClassicalHeisenberg n)] [BorelSpace (ClassicalHeisenberg n)]
/-- `classicalHeisenbergHaarMeasure n` is the pushforward of `gwhHaarMeasure` along
`gwhPUnitPiRealEquiv n`. -/
theorem classicalHeisenbergHaarMeasure_eq_map_gwhHaarMeasure
    [MeasurableSpace (GTau PUnit.{1} (Multiplicative (Fin n → ℝ)) 1)]
    [BorelSpace (GTau PUnit.{1} (Multiplicative (Fin n → ℝ)) 1)]
    [MeasurableSpace (GWHGroup PUnit.{1} (Multiplicative (Fin n → ℝ)) 1)]
    [BorelSpace (GWHGroup PUnit.{1} (Multiplicative (Fin n → ℝ)) 1)] :
    classicalHeisenbergHaarMeasure n =
      (gwhHaarMeasure (1 : PUnit.{1} →* MulAut (Multiplicative (Fin n → ℝ)))
        (PontryaginDual.dualMeasure (piRealHaarMeasure n))
        (piRealHaarMeasure n) (TauCeti.haarProb PUnit.{1})).map (gwhPUnitPiRealEquiv n) := by
  let μK := piRealHaarMeasure n; let μT := TauCeti.haarProb Circle
  let μH := TauCeti.haarProb PUnit.{1}; let ν := PontryaginDual.dualMeasure μK
  let eS := ⇑(PontryaginDual.piRealMulEquiv n).symm
  let hS := SemidirectProduct.homeomorphProd (φ := classicalHeisenbergTwist n)
  have heS : Measurable eS := (map_continuous (PontryaginDual.piRealMulEquiv n).symm).measurable
  have hmL : Measurable (Prod.map eS (id : Circle → Circle)) := heS.prodMap measurable_id
  have hν : (ν.prod μT).map (Prod.map eS (id : Circle → Circle)) = μK.prod μT := by
    rw [← Measure.map_prod_map ν μT heS measurable_id, Measure.map_id]; dsimp only [ν]
    rw [dualMeasure_piReal_eq n,
      Measure.map_map heS (piRealDualHomeomorph n).continuous.measurable,
      show eS ∘ ⇑(piRealDualHomeomorph n) =
        ⇑(PontryaginDual.toMultiplicativeHomeomorph (Fin n → ℝ)) from
        funext fun _ ↦ (PontryaginDual.piRealMulEquiv n).symm_apply_apply _]; rfl
  rw [gwhHaarMeasure_eq_map_prod (1 : PUnit.{1} →* MulAut _) ν μK μH,
    Measure.map_map (map_continuous (gwhPUnitPiRealEquiv n)).measurable
      (gwhHomeomorphProd (τ := (1 : PUnit.{1} →* _))).symm.continuous.measurable,
    show (⇑(gwhPUnitPiRealEquiv n) ∘ ⇑(gwhHomeomorphProd (τ := (1 : PUnit.{1} →* _))).symm) =
      ⇑hS.symm ∘ Prod.map (Prod.map eS id) Prod.fst from funext fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by
      simp [gwhPUnitPiRealEquiv_def, mkClassicalHeisenberg_def, hS, eS],
    ← Measure.map_map hS.symm.continuous.measurable (hmL.prodMap measurable_fst),
    ← Measure.map_prod_map (ν.prod μT) (μK.prod μH) hmL measurable_fst,
    hν, Measure.map_fst_prod, measure_univ, one_smul]; rfl
instance isHaarMeasure_classicalHeisenbergHaarMeasure :
    (classicalHeisenbergHaarMeasure n).IsHaarMeasure := by
  let _ := borel (GTau PUnit.{1} (Multiplicative (Fin n → ℝ)) 1)
  have _ : BorelSpace (GTau PUnit.{1} (Multiplicative (Fin n → ℝ)) 1) := ⟨rfl⟩
  let _ := borel (GWHGroup PUnit.{1} (Multiplicative (Fin n → ℝ)) 1)
  have _ : BorelSpace (GWHGroup PUnit.{1} (Multiplicative (Fin n → ℝ)) 1) := ⟨rfl⟩
  rw [classicalHeisenbergHaarMeasure_eq_map_gwhHaarMeasure n]
  exact (gwhPUnitPiRealEquiv n).isHaarMeasure_map _
private theorem gwh_measure_eq_map_classical
    [MeasurableSpace (GTau PUnit.{1} (Multiplicative (Fin n → ℝ)) 1)]
    [BorelSpace (GTau PUnit.{1} (Multiplicative (Fin n → ℝ)) 1)]
    [MeasurableSpace (GWHGroup PUnit.{1} (Multiplicative (Fin n → ℝ)) 1)]
    [BorelSpace (GWHGroup PUnit.{1} (Multiplicative (Fin n → ℝ)) 1)] :
    gwhHaarMeasure (1 : PUnit.{1} →* MulAut (Multiplicative (Fin n → ℝ)))
      (PontryaginDual.dualMeasure (piRealHaarMeasure n)) (piRealHaarMeasure n)
      (TauCeti.haarProb PUnit.{1}) =
      (classicalHeisenbergHaarMeasure n).map (gwhPUnitPiRealEquiv n).symm := by
  rw [classicalHeisenbergHaarMeasure_eq_map_gwhHaarMeasure n,
    Measure.map_map (map_continuous (gwhPUnitPiRealEquiv n).symm).measurable
      (map_continuous (gwhPUnitPiRealEquiv n)).measurable,
    show (⇑(gwhPUnitPiRealEquiv n).symm ∘ ⇑(gwhPUnitPiRealEquiv n)) = id from
      funext fun g ↦ (gwhPUnitPiRealEquiv n).symm_apply_apply g, Measure.map_id]
/-- **Example 4.3 orthogonality** on $\mathbb{H}(\mathbb{R}^n)$. -/
theorem orthogonality_heisenbergSchrodingerRep (φ ψ : Lp ℂ 2 (volume : Measure (Fin n → ℝ))) :
    let μ := classicalHeisenbergHaarMeasure n
    Integrable (fun x ↦ ‖⟪(heisenbergSchrodingerRep n x : _ →L[ℂ] _) ψ, φ⟫_ℂ‖ ^ 2) μ ∧
      ∫ x, ‖⟪(heisenbergSchrodingerRep n x : _ →L[ℂ] _) ψ, φ⟫_ℂ‖ ^ 2 ∂μ = ‖φ‖ ^ 2 * ‖ψ‖ ^ 2 := by
  let _ := borel (GTau PUnit.{1} (Multiplicative (Fin n → ℝ)) 1)
  have _ : BorelSpace (GTau PUnit.{1} (Multiplicative (Fin n → ℝ)) 1) := ⟨rfl⟩
  let _ := borel (GWHGroup PUnit.{1} (Multiplicative (Fin n → ℝ)) 1)
  have _ : BorelSpace (GWHGroup PUnit.{1} (Multiplicative (Fin n → ℝ)) 1) := ⟨rfl⟩
  exact orthogonality_transportUnitaryRep (gwhPUnitPiRealEquiv n).symm (piRealDualLpEquiv n)
    (schrodingerRep (1 : PUnit.{1} →* MulAut _) (piRealHaarMeasure n))
    (classicalHeisenbergHaarMeasure n) _ (gwh_measure_eq_map_classical n)
    (fun φ' ψ' ↦ orthogonality_schrodingerRep_punit (piRealHaarMeasure n) φ' ψ') φ ψ
/-- **Example 4.3 square-integrability**: `heisenbergSchrodingerRep n` on
$\mathbb{H}(\mathbb{R}^n)$. -/
theorem isSquareIntegrable_heisenbergSchrodingerRep :
    IsSquareIntegrableRep (heisenbergSchrodingerRep n) (classicalHeisenbergHaarMeasure n) := by
  let _ := borel (GTau PUnit.{1} (Multiplicative (Fin n → ℝ)) 1)
  have _ : BorelSpace (GTau PUnit.{1} (Multiplicative (Fin n → ℝ)) 1) := ⟨rfl⟩
  let _ := borel (GWHGroup PUnit.{1} (Multiplicative (Fin n → ℝ)) 1)
  have _ : BorelSpace (GWHGroup PUnit.{1} (Multiplicative (Fin n → ℝ)) 1) := ⟨rfl⟩
  exact isSquareIntegrable_transportUnitaryRep (gwhPUnitPiRealEquiv n).symm (piRealDualLpEquiv n)
    (schrodingerRep (1 : PUnit.{1} →* MulAut _) (piRealHaarMeasure n))
    (classicalHeisenbergHaarMeasure n) _ (gwh_measure_eq_map_classical n)
    (isSquareIntegrable_schrodingerRep_punit (piRealHaarMeasure n))
end Example43Orth
end Example43Rep
end Example43

/-! ### 4. Non-Vacuity Witness for $n = 2$ -/

section NonVacuity
/-- **Section 4 non-vacuity witness** for $n = 2$ on $E(2)$ and $\mathbb{H}(\mathbb{R}^2)$. -/
theorem examples_nonvacuity :
    let SO₂ := Matrix.specialOrthogonalGroup (Fin 2) ℝ
    let _ := borel SO₂; have _ : BorelSpace SO₂ := ⟨rfl⟩
    let _ := borel (PontryaginDual (Multiplicative (Fin 2 → ℝ)))
    have _ : BorelSpace (PontryaginDual (Multiplicative (Fin 2 → ℝ))) := ⟨rfl⟩
    let _ := borel (EuclideanGroup 2); have _ : BorelSpace (EuclideanGroup 2) := ⟨rfl⟩
    let _ := borel (GWHGroup SO₂ (Multiplicative (Fin 2 → ℝ)) (soAction 2))
    have _ : BorelSpace (GWHGroup SO₂ (Multiplicative (Fin 2 → ℝ)) (soAction 2)) := ⟨rfl⟩
    let _ := borel (ClassicalHeisenberg 2); have _ : BorelSpace (ClassicalHeisenberg 2) := ⟨rfl⟩
    Nontrivial (Lp ℂ 2 (volume : Measure (Fin 2 → ℝ))) ∧
      (∃ σ : SO₂, ∃ x : Multiplicative (Fin 2 → ℝ), soAction 2 σ x ≠ x) ∧
      IsIrreducibleUnitaryRep (euclideanSchrodingerRep 2) ∧
      IsSquareIntegrableRep (euclideanSchrodingerRep 2)
        (gwhHaarMeasure (soAction 2) (PontryaginDual.dualMeasure (piRealHaarMeasure 2))
          (piRealHaarMeasure 2) (TauCeti.haarProb SO₂)) ∧
      (∃ g₁ g₂ : ClassicalHeisenberg 2, g₁ * g₂ ≠ g₂ * g₁) ∧
      IsIrreducibleUnitaryRep (heisenbergSchrodingerRep 2) ∧
      IsSquareIntegrableRep (heisenbergSchrodingerRep 2) (classicalHeisenbergHaarMeasure 2) := by
  intro SO₂ _ _ _ _ _ _ _ _ _ _
  obtain ⟨ψ₀, hψ₀_ne⟩ := exists_ne_zero_lp_pontryaginDual (piRealHaarMeasure 2)
  let σneg : SO₂ := ⟨(-1 : Matrix (Fin 2) (Fin 2) ℝ), by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    exact ⟨by simp, by simp [Matrix.det_neg]⟩⟩
  refine ⟨⟨⟨_, 0, fun h0 ↦ hψ₀_ne ((piRealDualLpEquiv 2).symm.injective
    (h0.trans (map_zero _).symm))⟩⟩, ⟨σneg, Multiplicative.ofAdd ![1, 0], fun heq ↦ ?_⟩,
    isIrreducible_euclideanSchrodingerRep 2, isSquareIntegrable_euclideanSchrodingerRep 2,
    ⟨mkClassicalHeisenberg 2 (Multiplicative.ofAdd ![1 / 4, 0]) 1 1,
      mkClassicalHeisenberg 2 1 (Multiplicative.ofAdd ![1, 0]) 1, fun heq ↦ ?_⟩,
    isIrreducible_heisenbergSchrodingerRep 2, isSquareIntegrable_heisenbergSchrodingerRep 2⟩
  · have h0 := congrArg (fun u : Multiplicative (Fin 2 → ℝ) ↦ Multiplicative.toAdd u 0) heq
    simp [σneg, Matrix.mulVec, dotProduct] at h0; norm_num at h0
  · have him := congrArg (fun g : ClassicalHeisenberg 2 ↦ (g.left.2 : ℂ).im) heq
    rw [mkClassicalHeisenberg_mul, mkClassicalHeisenberg_mul] at him
    simp only [mkClassicalHeisenberg_def, mul_one, one_mul, toAdd_one, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, Fin.sum_univ_two, toAdd_ofAdd, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero, Real.fourierChar_apply,
      Complex.exp_ofReal_mul_I_im,
      show (2 * Real.pi * (1 / 4 : ℝ)) = Real.pi / 2 by ring, Real.sin_pi_div_two] at him
    norm_num at him
end NonVacuity

end Papers.arxiv_2102_08719
