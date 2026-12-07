module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Faustino, "On fractional
   semidiscrete Dirac operators of L\'evy-Leblond type", arXiv:2105.00355,
   https://arxiv.org/abs/2105.00355, DOI: https://doi.org/10.1002/mana.202100234. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00355.BrillouinZone
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Discrete Convolution, Duality, and Fourier Convolution Identities

Dagger-reflection involution $\widetilde{\Phi}(x) = [\Phi(-x)]^\dagger$, well-definedness and
mapping properties of the discrete convolution $\Psi \star_h \Phi$ on polynomially bounded and
discrete Schwartz lattice spaces, sesquilinear duality and discrete Fourier convolution theorems,
scalar-kernel specializations, and explicit Schwartz counterexamples for the un-swapped Clifford
identities in Section 2.2 of Nelson Faustino, *On fractional semidiscrete Dirac operators of
Lévy-Leblond type* (`arXiv:2105.00355v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_00355.tildeConj_tildeConj`, `IsRapidDecayLattice.tildeConj`,
  `schwartzTildeConj`, `discreteFourierPeriodic_tildeConj`, `discreteFourier_tildeConj`:
  involution, Schwartz continuity, and Fourier $\dagger$-intertwining of $\widetilde{\Phi}$.
* `Papers.arxiv_2105_00355.summable_norm_discreteConv_tempered_schwartz`,
  `isTemperedGrowthLattice_discreteConv`, `temperedDiscreteConv`,
  `isRapidDecayLattice_discreteConv`, `schwartzDiscreteConv`,
  `summable_norm_discreteConv_of_summable_norm`, `tsum_norm_discreteConv_le`,
  `tsum_norm_discreteConv_algebraMap_le`: Peetre-inequality and $\ell_1$ well-definedness, norm
  bounds, and mapping properties of $\star_h$.
* `Papers.arxiv_2105_00355.lpInner_discreteConv_left_of_summable`, `lpInner_discreteConv_left`,
  `lpInner_discreteConv_left_of_L2`, `temperedDistDiscreteConv`,
  `discreteFourierPeriodic_discreteConv`, `discreteFourier_discreteConv`,
  `discreteFourier_discreteConv_of_mem_range_algebraMap`: repaired Clifford duality, induced
  $\mathcal{S}'$ convolution, discrete Fourier convolution theorem, and scalar-kernel symmetry.
* `Papers.arxiv_2105_00355.discreteConv_duality_counterexample`,
  `discreteFourier_discreteConv_counterexample`: explicit Schwartz counterexamples for the two
  Section 2.2 convolution formulas when Clifford factors are un-swapped or $(2\pi)^{n/2}$ is
  omitted.

## Source correspondence

* Section 2.2, eq. `discreteConvolution` (`LevyLeblond_Preprint.tex:385-404`): `tildeConj`,
  `schwartzTildeConj`, `discreteFourier_tildeConj`, `temperedDiscreteConv`, `schwartzDiscreteConv`,
  `temperedDistDiscreteConv`, `lpInner_discreteConv_left`, `discreteFourier_discreteConv`.
* Sections 4.1 & 5.1 (`LevyLeblond_Preprint.tex:695,999-1000`):
  `discreteConv_comm_of_mem_range_algebraMap`, `discreteConv_algebraMap_left`,
  `discreteConv_algebraMap_right`, `discreteFourier_discreteConv_of_mem_range_algebraMap`.

## Formalization Notes

* Section 2.2 (`LevyLeblond_Preprint.tex:392`, `arXiv:2105.00355v2`) writes the convolution
  duality identity as $\langle \Psi \star_h \Phi, g \rangle_h = \langle \Psi, \widetilde{\Phi}
  \star_h g \rangle_h$. Under eq. `discreteConvolution` (`(\Psi \star_h \Phi)(x) = \sum_y h^n
  \Phi(y)\Psi(x - y)`), $(\widetilde{\Phi} \star_h g)(z) = \sum_u h^n g(u)\widetilde{\Phi}(z - u)$
  places $g$ on the left of $[\Phi(y)]^\dagger$ rather than on the right; for $n \ge 1$ and $h > 0$,
  `discreteConv_duality_counterexample` exhibits Schwartz point-masses where the written identity
  fails. Reversing the right-hand convolution arguments to $g \star_h \widetilde{\Phi}$ yields the
  valid identity $\langle \Psi \star_h \Phi, g \rangle_h = \langle \Psi, g \star_h \widetilde{\Phi}
  \rangle_h$ (`lpInner_discreteConv_left`).
* Section 2.2 (`LevyLeblond_Preprint.tex:396-403`, `arXiv:2105.00355v2`) writes
  $\mathcal{F}_h[\Psi \star_h \Phi] = (\mathcal{F}_h \Psi)(\mathcal{F}_h \Phi)$ on $Q_h$ (and writes
  $\langle \cdot, \cdot \rangle_h$ in place of $\langle \cdot, \cdot \rangle_{Q_h}$ at line 401).
  With the normalization $h^n / (2\pi)^{n/2}$ of eq. `discreteFh`, convolution carries a factor
  $(2\pi)^{n/2}$ and left multiplication by $\Phi(y)$ reverses the non-commuting Clifford factors to
  $(2\pi)^{n/2}(\mathcal{F}_h \Phi)(\mathcal{F}_h \Psi)$ (`discreteFourier_discreteConv`). For
  $n \ge 1$ and $h > 0$, `discreteFourier_discreteConv_counterexample` shows that both the exact
  display $(\mathcal{F}_h \Psi)(\mathcal{F}_h \Phi)$ and the rescaled un-swapped product
  $(2\pi)^{n/2}(\mathcal{F}_h \Psi)(\mathcal{F}_h \Phi)$ fail at $\xi = 0 \in Q_h$, whereas scalar
  kernels in $\mathbb{C} \cdot 1$ commute (`discreteFourier_discreteConv_of_mem_range_algebraMap`).
-/

public section
open scoped ComplexConjugate Topology ENNReal NNReal
namespace Papers.arxiv_2105_00355

open MeasureTheory Filter

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev ClN (n : ℕ) := ClComplex n n
private abbrev Lat (n : ℕ) (h : ℝ) := latticeSubgroup n h

/-! ### 1. Dagger-Reflection Involution `tildeConj` and Discrete Fourier Conjugation -/

/-- The dagger-reflection operator `tildeConj` is an involution. -/
@[simp] theorem tildeConj_tildeConj {n p q : ℕ} {h : ℝ}
    (Φ : latticeSubgroup n h → ClComplex p q) : tildeConj (tildeConj Φ) = Φ := by
  ext x; simp

/-- Rapid decay on $h\mathbb{Z}^n$ is preserved by `tildeConj`. -/
theorem IsRapidDecayLattice.tildeConj {n p q : ℕ} {h : ℝ}
    {Φ : latticeSubgroup n h → ClComplex p q} (hΦ : IsRapidDecayLattice Φ) :
    IsRapidDecayLattice (Papers.arxiv_2105_00355.tildeConj Φ) := by
  rw [isRapidDecayLattice_iff_nat] at hΦ ⊢
  intro k
  obtain ⟨C, hC0, hC⟩ := hΦ k
  refine ⟨C, hC0, fun x ↦ ?_⟩
  simpa [tildeConj_apply, norm_neg, norm_dagConj] using hC (-x)

/-- Conjugate-linear involution $\Phi \mapsto \widetilde{\Phi}$ on `SchwartzLattice`. -/
noncomputable def schwartzTildeConj {n p q : ℕ} {h : ℝ} :
    SchwartzLattice n h (ClComplex p q) →ₗ⋆[ℂ] SchwartzLattice n h (ClComplex p q) where
  toFun Φ := ⟨tildeConj Φ, Φ.2.tildeConj⟩
  map_add' Φ₁ Φ₂ := DFunLike.ext _ _ fun x ↦ by
    change tildeConj (⇑(Φ₁ + Φ₂)) x = tildeConj Φ₁ x + tildeConj Φ₂ x
    simp [tildeConj_apply, map_add]
  map_smul' z Φ := DFunLike.ext _ _ fun x ↦ by
    change tildeConj (⇑(z • Φ)) x = starRingEnd ℂ z • tildeConj Φ x
    simp [tildeConj_apply]

/-- Underlying lattice function of `schwartzTildeConj Φ`. -/
theorem coe_schwartzTildeConj {n p q : ℕ} {h : ℝ}
    (Φ : SchwartzLattice n h (ClComplex p q)) :
    ⇑(schwartzTildeConj Φ) = tildeConj ⇑Φ := by rfl

@[simp, grind =] theorem schwartzTildeConj_apply {n p q : ℕ} {h : ℝ}
    (Φ : SchwartzLattice n h (ClComplex p q)) (x : latticeSubgroup n h) :
    schwartzTildeConj Φ x = dagConj (Φ (-x)) := by
  rw [coe_schwartzTildeConj, tildeConj_apply]

@[simp] theorem schwartzTildeConj_schwartzTildeConj {n p q : ℕ} {h : ℝ}
    (Φ : SchwartzLattice n h (ClComplex p q)) :
    schwartzTildeConj (schwartzTildeConj Φ) = Φ :=
  DFunLike.ext _ _ fun x ↦ by simp

/-- Each Schwartz seminorm is preserved isometrically by `schwartzTildeConj`. -/
theorem schwartzLatticeSeminorm_schwartzTildeConj {n p q : ℕ} {h : ℝ} (k : ℕ)
    (Φ : SchwartzLattice n h (ClComplex p q)) :
    schwartzLatticeSeminorm n h (ClComplex p q) k (schwartzTildeConj Φ) =
      schwartzLatticeSeminorm n h (ClComplex p q) k Φ := by
  rw [schwartzLatticeSeminorm_apply, schwartzLatticeSeminorm_apply]
  refine (Equiv.neg (Lat n h)).iSup_congr fun x ↦ ?_
  simp [Equiv.neg_apply, norm_neg, norm_dagConj]

/-- Continuity of `schwartzTildeConj` for the `WithSeminorms` Fréchet topology. -/
theorem continuous_schwartzTildeConj {n p q : ℕ} {h : ℝ} :
    Continuous (schwartzTildeConj (n := n) (p := p) (q := q) (h := h)) := by
  let realLin : SchwartzLattice n h (ClComplex p q) →ₗ[ℝ] SchwartzLattice n h (ClComplex p q) :=
    { toFun := schwartzTildeConj
      map_add' := map_add schwartzTildeConj
      map_smul' := fun r Φ ↦ DFunLike.ext _ _ fun x ↦ by
        rw [schwartzTildeConj_apply, SchwartzLattice.coe_real_smul, Pi.smul_apply,
          dagConj.map_smulₛₗ, Complex.conj_ofReal, RingHom.id_apply,
          SchwartzLattice.coe_real_smul, Pi.smul_apply, schwartzTildeConj_apply] }
  let semR : SeminormFamily ℝ (SchwartzLattice n h (ClComplex p q)) ℕ := fun k ↦
    { toFun := schwartzLatticeSeminorm n h (ClComplex p q) k
      map_zero' := map_zero (schwartzLatticeSeminorm n h (ClComplex p q) k)
      add_le' := map_add_le_add (schwartzLatticeSeminorm n h (ClComplex p q) k)
      neg' := map_neg_eq_map (schwartzLatticeSeminorm n h (ClComplex p q) k)
      smul' := fun r Φ ↦ by
        rw [show r • Φ = (r : ℂ) • Φ from DFunLike.ext _ _ fun _ ↦ rfl,
          map_smul_eq_mul, Complex.norm_real] }
  have hwsR : WithSeminorms semR := by
    have hwsC := schwartzLattice_withSeminorms n h (ClComplex p q)
    rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf] at hwsC ⊢; exact hwsC
  exact hwsR.continuous_of_isBounded hwsR realLin fun k ↦
    ⟨{k}, 1, fun Φ ↦ by
      simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
      exact (schwartzLatticeSeminorm_schwartzTildeConj k Φ).le⟩

private theorem norm_cexp_I_mul_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Summability of the discrete Fourier series summands for an $\ell_1$ lattice function. -/
theorem summable_exp_inner_smul_of_summable_norm {n : ℕ} {h : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Φ : latticeSubgroup n h → E}
    (hΦ : Summable (fun x : latticeSubgroup n h ↦ ‖Φ x‖)) (ξ : EuclideanSpace ℝ (Fin n)) :
    Summable (fun x : latticeSubgroup n h ↦
      Complex.exp (Complex.I * (@inner ℝ _ _ (x : EuclideanSpace ℝ (Fin n)) ξ : ℂ)) • Φ x) :=
  Summable.of_norm <| by
    refine hΦ.congr fun x ↦ ?_
    rw [norm_smul, norm_cexp_I_mul_ofReal, one_mul]

/-- Periodic discrete Fourier transform intertwines `tildeConj` with `dagConj` at every
momentum $\xi \in \mathbb{R}^n$. -/
theorem discreteFourierPeriodic_tildeConj {n p q : ℕ} (h : ℝ)
    (Φ : latticeSubgroup n h → ClComplex p q) (ξ : EuclideanSpace ℝ (Fin n)) :
    discreteFourierPeriodic h (tildeConj Φ) ξ = dagConj (discreteFourierPeriodic h Φ ξ) := by
  rw [discreteFourierPeriodic_def, discreteFourierPeriodic_def, dagConj.map_smulₛₗ,
    Complex.conj_ofReal]
  congr 1
  rw [← (Equiv.neg (Lat n h)).tsum_eq]
  have hterm : (fun y : Lat n h ↦
      Complex.exp (Complex.I * (@inner ℝ _ _ (((Equiv.neg (Lat n h) y : Lat n h) : Rn n)) ξ : ℂ)) •
        tildeConj Φ (Equiv.neg (Lat n h) y)) =
      fun y : Lat n h ↦ dagConjRealCLE p q
        (Complex.exp (Complex.I * (@inner ℝ _ _ (y : Rn n) ξ : ℂ)) • Φ y) := by
    ext y
    rw [Equiv.neg_apply, tildeConj_apply, neg_neg, dagConjRealCLE_apply, dagConj.map_smulₛₗ,
      ← Complex.exp_conj]
    congr 2
    simp [inner_neg_left]
  rw [hterm, ← (dagConjRealCLE p q).map_tsum, dagConjRealCLE_apply]

/-- Discrete Fourier transform $\mathcal{F}_h$ intertwines `tildeConj` with `dagConj` at every
momentum $\xi \in \mathbb{R}^n$. -/
theorem discreteFourier_tildeConj {n p q : ℕ} (h : ℝ)
    (Φ : latticeSubgroup n h → ClComplex p q) (ξ : EuclideanSpace ℝ (Fin n)) :
    discreteFourier h (tildeConj Φ) ξ = dagConj (discreteFourier h Φ ξ) := by
  by_cases hξ : ξ ∈ brillouinZone n h
  · rw [discreteFourier_of_mem _ hξ, discreteFourier_of_mem _ hξ,
      discreteFourierPeriodic_tildeConj]
  · rw [discreteFourier_of_notMem _ hξ, discreteFourier_of_notMem _ hξ, map_zero]

/-! ### 2. Well-Definedness and Mapping Properties of `discreteConv` -/

private theorem schwartz_rapidDecay {n : ℕ} {h : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (Φ : SchwartzLattice n h E) :
    IsRapidDecayLattice ⇑Φ := Φ.2

private theorem tempered_growth {n : ℕ} {h : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (Ψ : TemperedGrowthLattice n h E) :
    IsTemperedGrowthLattice ⇑Ψ := Ψ.2

private theorem one_add_norm_add_sq_le {n : ℕ} (u v : Rn n) :
    1 + ‖u + v‖ ^ 2 ≤ 2 * (1 + ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2) := by
  have h1 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), mul_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖v‖)]

private theorem one_add_norm_sub_sq_pow_le {n : ℕ} (u v : Rn n) (k : ℕ) :
    (1 + ‖u - v‖ ^ 2) ^ k ≤ 2 ^ k * (1 + ‖u‖ ^ 2) ^ k * (1 + ‖v‖ ^ 2) ^ k := by
  have h1 : 1 + ‖u - v‖ ^ 2 ≤ 2 * (1 + ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2) := by
    simpa [sub_eq_add_neg, norm_neg] using one_add_norm_add_sq_le u (-v)
  calc (1 + ‖u - v‖ ^ 2) ^ k
      ≤ (2 * (1 + ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ = 2 ^ k * (1 + ‖u‖ ^ 2) ^ k * (1 + ‖v‖ ^ 2) ^ k := by rw [mul_pow, mul_pow]

private theorem one_add_norm_sq_pow_le_sub {n : ℕ} (x y : Rn n) (k : ℕ) :
    (1 + ‖x‖ ^ 2) ^ k ≤ 2 ^ k * (1 + ‖y‖ ^ 2) ^ k * (1 + ‖x - y‖ ^ 2) ^ k := by
  have h1 : 1 + ‖x‖ ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2) * (1 + ‖x - y‖ ^ 2) := by
    simpa [add_sub_cancel] using one_add_norm_add_sq_le y (x - y)
  calc (1 + ‖x‖ ^ 2) ^ k
      ≤ (2 * (1 + ‖y‖ ^ 2) * (1 + ‖x - y‖ ^ 2)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ = 2 ^ k * (1 + ‖y‖ ^ 2) ^ k * (1 + ‖x - y‖ ^ 2) ^ k := by rw [mul_pow, mul_pow]

/-- Pointwise absolute summability of the discrete convolution series for $\Psi$ of tempered
growth and $\Phi$ in `SchwartzLattice` ($h > 0$). -/
theorem summable_norm_discreteConv_tempered_schwartz {n p q : ℕ} {h : ℝ} (hh : 0 < h)
    (Ψ : TemperedGrowthLattice n h (ClComplex p q)) (Φ : SchwartzLattice n h (ClComplex p q))
    (x : latticeSubgroup n h) :
    Summable (fun y : latticeSubgroup n h ↦ ‖Φ y * Ψ (x - y)‖) := by
  obtain ⟨k, C, hC0, hC⟩ := isTemperedGrowthLattice_iff_nat.mp (tempered_growth Ψ)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
    (((schwartz_rapidDecay Φ).summable_weight_mul_norm hh k).mul_left
      (Real.sqrt (2 ^ (p + q)) * C * 2 ^ k * (1 + ‖(x : Rn n)‖ ^ 2) ^ k))
  have hΨxy : ‖Ψ (x - y)‖ ≤
      C * (2 ^ k * (1 + ‖(x : Rn n)‖ ^ 2) ^ k * (1 + ‖(y : Rn n)‖ ^ 2) ^ k) :=
    (hC (x - y)).trans <| mul_le_mul_of_nonneg_left
      (by simpa [AddSubgroup.coe_sub] using one_add_norm_sub_sq_pow_le (x : Rn n) (y : Rn n) k) hC0
  calc ‖Φ y * Ψ (x - y)‖
      ≤ Real.sqrt (2 ^ (p + q)) * ‖Φ y‖ * ‖Ψ (x - y)‖ := norm_mul_le (Φ y) (Ψ (x - y))
    _ ≤ Real.sqrt (2 ^ (p + q)) * ‖Φ y‖ *
          (C * (2 ^ k * (1 + ‖(x : Rn n)‖ ^ 2) ^ k * (1 + ‖(y : Rn n)‖ ^ 2) ^ k)) :=
        mul_le_mul_of_nonneg_left hΨxy (by positivity)
    _ = (Real.sqrt (2 ^ (p + q)) * C * 2 ^ k * (1 + ‖(x : Rn n)‖ ^ 2) ^ k) *
          ((1 + ‖(y : Rn n)‖ ^ 2) ^ k * ‖Φ y‖) := by ring

/-- Discrete convolution of a polynomially bounded sequence $\Psi$ with a discrete Schwartz
function $\Phi$ has polynomial tempered growth ($h > 0$). -/
theorem isTemperedGrowthLattice_discreteConv {n p q : ℕ} {h : ℝ} (hh : 0 < h)
    (Ψ : TemperedGrowthLattice n h (ClComplex p q)) (Φ : SchwartzLattice n h (ClComplex p q)) :
    IsTemperedGrowthLattice (discreteConv h Ψ Φ) := by
  obtain ⟨k, C, hC0, hC⟩ := isTemperedGrowthLattice_iff_nat.mp (tempered_growth Ψ)
  let S : ℝ := ∑' y : Lat n h, (1 + ‖(y : Rn n)‖ ^ 2) ^ k * ‖Φ y‖
  have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  refine isTemperedGrowthLattice_iff_nat.mpr
    ⟨k, h ^ n * Real.sqrt (2 ^ (p + q)) * C * 2 ^ k * S, by positivity, fun x ↦ ?_⟩
  let cx : ℝ := Real.sqrt (2 ^ (p + q)) * C * 2 ^ k * (1 + ‖(x : Rn n)‖ ^ 2) ^ k
  have hterm (y : Lat n h) : ‖Φ y * Ψ (x - y)‖ ≤ cx * ((1 + ‖(y : Rn n)‖ ^ 2) ^ k * ‖Φ y‖) := by
    have hΨxy : ‖Ψ (x - y)‖ ≤
        C * (2 ^ k * (1 + ‖(x : Rn n)‖ ^ 2) ^ k * (1 + ‖(y : Rn n)‖ ^ 2) ^ k) :=
      (hC (x - y)).trans <| mul_le_mul_of_nonneg_left
        (by simpa [AddSubgroup.coe_sub] using one_add_norm_sub_sq_pow_le (x : Rn n) (y : Rn n) k)
        hC0
    calc ‖Φ y * Ψ (x - y)‖
        ≤ Real.sqrt (2 ^ (p + q)) * ‖Φ y‖ * ‖Ψ (x - y)‖ := norm_mul_le (Φ y) (Ψ (x - y))
      _ ≤ Real.sqrt (2 ^ (p + q)) * ‖Φ y‖ *
            (C * (2 ^ k * (1 + ‖(x : Rn n)‖ ^ 2) ^ k * (1 + ‖(y : Rn n)‖ ^ 2) ^ k)) :=
          mul_le_mul_of_nonneg_left hΨxy (by positivity)
      _ = cx * ((1 + ‖(y : Rn n)‖ ^ 2) ^ k * ‖Φ y‖) := by dsimp [cx]; ring
  calc ‖discreteConv h Ψ Φ x‖
      = h ^ n * ‖∑' y : Lat n h, Φ y * Ψ (x - y)‖ := by
        rw [discreteConv_def, norm_smul, Real.norm_of_nonneg (pow_nonneg hh.le n)]
    _ ≤ h ^ n * ∑' y : Lat n h, ‖Φ y * Ψ (x - y)‖ :=
        mul_le_mul_of_nonneg_left
          (norm_tsum_le_tsum_norm (summable_norm_discreteConv_tempered_schwartz hh Ψ Φ x))
          (pow_nonneg hh.le n)
    _ ≤ h ^ n * ∑' y : Lat n h, cx * ((1 + ‖(y : Rn n)‖ ^ 2) ^ k * ‖Φ y‖) :=
        mul_le_mul_of_nonneg_left
          (Summable.tsum_le_tsum hterm (summable_norm_discreteConv_tempered_schwartz hh Ψ Φ x)
            (((schwartz_rapidDecay Φ).summable_weight_mul_norm hh k).mul_left cx))
          (pow_nonneg hh.le n)
    _ = h ^ n * (cx * S) := by rw [tsum_mul_left]
    _ = h ^ n * Real.sqrt (2 ^ (p + q)) * C * 2 ^ k * S *
          (1 + ‖(x : Rn n)‖ ^ 2) ^ k := by dsimp [cx]; ring

/-- Bundled discrete convolution $\Psi \star_h \Phi \in \mathrm{TemperedGrowthLattice}$
($h > 0$). -/
noncomputable def temperedDiscreteConv {n p q : ℕ} {h : ℝ} (hh : 0 < h)
    (Ψ : TemperedGrowthLattice n h (ClComplex p q)) (Φ : SchwartzLattice n h (ClComplex p q)) :
    TemperedGrowthLattice n h (ClComplex p q) :=
  ⟨discreteConv h Ψ Φ, isTemperedGrowthLattice_discreteConv hh Ψ Φ⟩

@[simp, grind =] theorem temperedDiscreteConv_apply {n p q : ℕ} {h : ℝ} (hh : 0 < h)
    (Ψ : TemperedGrowthLattice n h (ClComplex p q)) (Φ : SchwartzLattice n h (ClComplex p q))
    (x : latticeSubgroup n h) :
    temperedDiscreteConv hh Ψ Φ x = discreteConv h Ψ Φ x := by rfl

/-- Discrete convolution of two discrete Schwartz functions is rapidly decaying ($h > 0$). -/
theorem isRapidDecayLattice_discreteConv {n p q : ℕ} {h : ℝ} (hh : 0 < h)
    (Ψ Φ : SchwartzLattice n h (ClComplex p q)) :
    IsRapidDecayLattice (discreteConv h Ψ Φ) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := isRapidDecayLattice_iff_nat.mp (schwartz_rapidDecay Ψ) 0
  let hΨ_temp : TemperedGrowthLattice n h (ClComplex p q) :=
    ⟨⇑Ψ, isTemperedGrowthLattice_iff_nat.mpr ⟨0, C₀, hC₀0, fun z ↦ by simpa using hC₀ z⟩⟩
  refine isRapidDecayLattice_iff_nat.mpr fun k ↦ ?_
  obtain ⟨CΨ, hCΨ0, hCΨ⟩ := isRapidDecayLattice_iff_nat.mp (schwartz_rapidDecay Ψ) k
  let S : ℝ := ∑' y : Lat n h, (1 + ‖(y : Rn n)‖ ^ 2) ^ k * ‖Φ y‖
  have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  let ck : ℝ := Real.sqrt (2 ^ (p + q)) * 2 ^ k * CΨ
  refine ⟨h ^ n * ck * S, by positivity, fun x ↦ ?_⟩
  have hsum_xy : Summable (fun y : Lat n h ↦ ‖Φ y * Ψ (x - y)‖) :=
    summable_norm_discreteConv_tempered_schwartz hh hΨ_temp Φ x
  have hterm (y : Lat n h) :
      (1 + ‖(x : Rn n)‖ ^ 2) ^ k * ‖Φ y * Ψ (x - y)‖ ≤
        ck * ((1 + ‖(y : Rn n)‖ ^ 2) ^ k * ‖Φ y‖) := by
    have hpeetre : (1 + ‖(x : Rn n)‖ ^ 2) ^ k ≤
        2 ^ k * (1 + ‖(y : Rn n)‖ ^ 2) ^ k * (1 + ‖((x - y : Lat n h) : Rn n)‖ ^ 2) ^ k := by
      simpa [AddSubgroup.coe_sub] using one_add_norm_sq_pow_le_sub (x : Rn n) (y : Rn n) k
    calc (1 + ‖(x : Rn n)‖ ^ 2) ^ k * ‖Φ y * Ψ (x - y)‖
        ≤ (2 ^ k * (1 + ‖(y : Rn n)‖ ^ 2) ^ k * (1 + ‖((x - y : Lat n h) : Rn n)‖ ^ 2) ^ k) *
            (Real.sqrt (2 ^ (p + q)) * ‖Φ y‖ * ‖Ψ (x - y)‖) :=
          mul_le_mul hpeetre (norm_mul_le (Φ y) (Ψ (x - y))) (norm_nonneg _) (by positivity)
      _ = Real.sqrt (2 ^ (p + q)) * 2 ^ k * ((1 + ‖(y : Rn n)‖ ^ 2) ^ k * ‖Φ y‖) *
            ((1 + ‖((x - y : Lat n h) : Rn n)‖ ^ 2) ^ k * ‖Ψ (x - y)‖) := by ring
      _ ≤ Real.sqrt (2 ^ (p + q)) * 2 ^ k * ((1 + ‖(y : Rn n)‖ ^ 2) ^ k * ‖Φ y‖) * CΨ :=
          mul_le_mul_of_nonneg_left (hCΨ (x - y)) (by positivity)
      _ = ck * ((1 + ‖(y : Rn n)‖ ^ 2) ^ k * ‖Φ y‖) := by dsimp [ck]; ring
  calc (1 + ‖(x : Rn n)‖ ^ 2) ^ k * ‖discreteConv h Ψ Φ x‖
      = h ^ n * ((1 + ‖(x : Rn n)‖ ^ 2) ^ k * ‖∑' y : Lat n h, Φ y * Ψ (x - y)‖) := by
        rw [discreteConv_def, norm_smul, Real.norm_of_nonneg (pow_nonneg hh.le n)]; ring
    _ ≤ h ^ n * ((1 + ‖(x : Rn n)‖ ^ 2) ^ k * ∑' y : Lat n h, ‖Φ y * Ψ (x - y)‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_xy) (by positivity))
          (pow_nonneg hh.le n)
    _ = h ^ n * ∑' y : Lat n h, (1 + ‖(x : Rn n)‖ ^ 2) ^ k * ‖Φ y * Ψ (x - y)‖ := by
        rw [← tsum_mul_left]
    _ ≤ h ^ n * ∑' y : Lat n h, ck * ((1 + ‖(y : Rn n)‖ ^ 2) ^ k * ‖Φ y‖) :=
        mul_le_mul_of_nonneg_left
          (Summable.tsum_le_tsum hterm (hsum_xy.mul_left _)
            (((schwartz_rapidDecay Φ).summable_weight_mul_norm hh k).mul_left ck))
          (pow_nonneg hh.le n)
    _ = h ^ n * ck * S := by rw [tsum_mul_left]; dsimp [ck, S]; ring

/-- Bundled discrete convolution $\Psi \star_h \Phi \in \mathcal{S}(h\mathbb{Z}^n)$ ($h > 0$). -/
noncomputable def schwartzDiscreteConv {n p q : ℕ} {h : ℝ} (hh : 0 < h)
    (Ψ Φ : SchwartzLattice n h (ClComplex p q)) : SchwartzLattice n h (ClComplex p q) :=
  ⟨discreteConv h Ψ Φ, isRapidDecayLattice_discreteConv hh Ψ Φ⟩

@[simp, grind =] theorem schwartzDiscreteConv_apply {n p q : ℕ} {h : ℝ} (hh : 0 < h)
    (Ψ Φ : SchwartzLattice n h (ClComplex p q)) (x : latticeSubgroup n h) :
    schwartzDiscreteConv hh Ψ Φ x = discreteConv h Ψ Φ x := by rfl

private def convShearEquiv (n : ℕ) (h : ℝ) :
    latticeSubgroup n h × latticeSubgroup n h ≃ latticeSubgroup n h × latticeSubgroup n h where
  toFun p := (p.1 - p.2, p.2)
  invFun q := (q.1 + q.2, q.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

private theorem summable_prod_norm_mul_sub {n p q : ℕ} {h : ℝ}
    {Ψ Φ : Lat n h → ClComplex p q} (hΨ : Summable (fun x ↦ ‖Ψ x‖))
    (hΦ : Summable (fun y ↦ ‖Φ y‖)) :
    Summable (fun p : Lat n h × Lat n h ↦ ‖Φ p.2‖ * ‖Ψ (p.1 - p.2)‖) := by
  rw [← (convShearEquiv n h).symm.summable_iff]
  have hprod : Summable (fun q : Lat n h × Lat n h ↦ ‖Ψ q.1‖ * ‖Φ q.2‖) :=
    hΨ.mul_of_nonneg hΦ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  refine hprod.congr fun q ↦ ?_
  simp [convShearEquiv, mul_comm]

/-- Young's $\ell_1 \star \ell_1 \to \ell_1$ summability for `discreteConv`. -/
theorem summable_norm_discreteConv_of_summable_norm {n p q : ℕ} (h : ℝ)
    {Ψ Φ : latticeSubgroup n h → ClComplex p q}
    (hΨ : Summable (fun x : latticeSubgroup n h ↦ ‖Ψ x‖))
    (hΦ : Summable (fun y : latticeSubgroup n h ↦ ‖Φ y‖)) :
    Summable (fun x : latticeSubgroup n h ↦ ‖discreteConv h Ψ Φ x‖) := by
  have hprod : Summable (fun p : Lat n h × Lat n h ↦ ‖Φ p.2 * Ψ (p.1 - p.2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun p ↦ by simpa [mul_assoc] using norm_mul_le (Φ p.2) (Ψ (p.1 - p.2)))
      ((summable_prod_norm_mul_sub hΨ hΦ).mul_left (Real.sqrt (2 ^ (p + q))))
  obtain ⟨hslice, hiter⟩ := (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp hprod
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
    (hiter.mul_left |h ^ n|)
  rw [discreteConv_def, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hslice x)) (abs_nonneg _)

/-- Young's $\ell_1$ convolution bound
$\sum_{x \in h\mathbb{Z}^n} \|(\Psi \star_h \Phi)(x)\| \le h^n \sqrt{2^{p+q}}
\bigl(\sum_y \|\Phi(y)\|\bigr)\bigl(\sum_z \|\Psi(z)\|\bigr)$ for $h \ge 0$. -/
theorem tsum_norm_discreteConv_le {n p q : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {Ψ Φ : latticeSubgroup n h → ClComplex p q}
    (hΨ : Summable (fun x : latticeSubgroup n h ↦ ‖Ψ x‖))
    (hΦ : Summable (fun y : latticeSubgroup n h ↦ ‖Φ y‖)) :
    (∑' x : latticeSubgroup n h, ‖discreteConv h Ψ Φ x‖) ≤
      h ^ n * Real.sqrt (2 ^ (p + q)) * (∑' y : latticeSubgroup n h, ‖Φ y‖) *
        (∑' z : latticeSubgroup n h, ‖Ψ z‖) := by
  have hprod_norm : Summable (fun r : Lat n h × Lat n h ↦ ‖Φ r.2‖ * ‖Ψ (r.1 - r.2)‖) :=
    summable_prod_norm_mul_sub hΨ hΦ
  obtain ⟨hslice_norm, hiter_norm⟩ :=
    (summable_prod_of_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)).mp hprod_norm
  have hpt (x : Lat n h) :
      ‖discreteConv h Ψ Φ x‖ ≤
        (h ^ n * Real.sqrt (2 ^ (p + q))) * ∑' y : Lat n h, ‖Φ y‖ * ‖Ψ (x - y)‖ := by
    have hslice : Summable (fun y : Lat n h ↦ ‖Φ y * Ψ (x - y)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun y ↦ by simpa [mul_assoc] using norm_mul_le (Φ y) (Ψ (x - y)))
        ((hslice_norm x).mul_left (Real.sqrt (2 ^ (p + q))))
    calc ‖discreteConv h Ψ Φ x‖
        = h ^ n * ‖∑' y : Lat n h, Φ y * Ψ (x - y)‖ := by
          rw [discreteConv_def, norm_smul, Real.norm_of_nonneg (pow_nonneg hh n)]
      _ ≤ h ^ n * ∑' y : Lat n h, ‖Φ y * Ψ (x - y)‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hslice) (pow_nonneg hh n)
      _ ≤ h ^ n * ∑' y : Lat n h, Real.sqrt (2 ^ (p + q)) * (‖Φ y‖ * ‖Ψ (x - y)‖) :=
          mul_le_mul_of_nonneg_left
            (Summable.tsum_le_tsum
              (fun y ↦ by simpa [mul_assoc] using norm_mul_le (Φ y) (Ψ (x - y)))
              hslice ((hslice_norm x).mul_left (Real.sqrt (2 ^ (p + q)))))
            (pow_nonneg hh n)
      _ = (h ^ n * Real.sqrt (2 ^ (p + q))) * ∑' y : Lat n h, ‖Φ y‖ * ‖Ψ (x - y)‖ := by
          rw [tsum_mul_left, mul_assoc]
  calc (∑' x : Lat n h, ‖discreteConv h Ψ Φ x‖)
      ≤ ∑' x : Lat n h,
          (h ^ n * Real.sqrt (2 ^ (p + q))) * ∑' y : Lat n h, ‖Φ y‖ * ‖Ψ (x - y)‖ :=
        Summable.tsum_le_tsum hpt (summable_norm_discreteConv_of_summable_norm h hΨ hΦ)
          (hiter_norm.mul_left _)
    _ = (h ^ n * Real.sqrt (2 ^ (p + q))) *
          ∑' x : Lat n h, ∑' y : Lat n h, ‖Φ y‖ * ‖Ψ (x - y)‖ := tsum_mul_left
    _ = (h ^ n * Real.sqrt (2 ^ (p + q))) *
          ∑' r : Lat n h × Lat n h, ‖Φ r.2‖ * ‖Ψ (r.1 - r.2)‖ := by
        rw [hprod_norm.tsum_prod]
    _ = (h ^ n * Real.sqrt (2 ^ (p + q))) *
          ∑' q : Lat n h × Lat n h, ‖Ψ q.1‖ * ‖Φ q.2‖ := by
        rw [← (convShearEquiv n h).symm.tsum_eq]
        congr 1; exact tsum_congr fun q ↦ by simp [convShearEquiv, mul_comm]
    _ = (h ^ n * Real.sqrt (2 ^ (p + q))) *
          ((∑' z : Lat n h, ‖Ψ z‖) * (∑' y : Lat n h, ‖Φ y‖)) := by
        rw [hΨ.tsum_mul_tsum hΦ
          (hΨ.mul_of_nonneg hΦ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))]
    _ = h ^ n * Real.sqrt (2 ^ (p + q)) * (∑' y : Lat n h, ‖Φ y‖) *
          (∑' z : Lat n h, ‖Ψ z‖) := by ring

/-! ### 3. Repaired Sesquilinear Duality and Discrete Fourier Convolution Theorem -/

/-- General sesquilinear duality $\langle \Psi \star_h \Phi, g \rangle_h = \langle \Psi,
g \star_h \widetilde{\Phi} \rangle_h$ under joint absolute summability. -/
theorem lpInner_discreteConv_left_of_summable {n : ℕ} (h : ℝ)
    {Ψ Φ g : latticeSubgroup n h → ClComplex n n}
    (hsum : Summable (fun p : latticeSubgroup n h × latticeSubgroup n h ↦
      ‖Φ p.2‖ * ‖Ψ (p.1 - p.2)‖ * ‖g p.1‖)) :
    lpInner h (discreteConv h Ψ Φ) g = lpInner h Ψ (discreteConv h g (tildeConj Φ)) := by
  let F : Lat n h × Lat n h → ClN n := fun p ↦ (dagConj (Ψ (p.1 - p.2)) * dagConj (Φ p.2)) * g p.1
  let G : Lat n h × Lat n h → ClN n := fun q ↦ dagConj (Ψ q.1) * (dagConj (Φ q.2) * g (q.1 + q.2))
  have hF_norm : Summable (fun p : Lat n h × Lat n h ↦ ‖F p‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (hsum.mul_left (Real.sqrt (2 ^ (n + n)) * Real.sqrt (2 ^ (n + n))))
    have h1 := norm_mul_le (dagConj (Ψ (p.1 - p.2)) * dagConj (Φ p.2)) (g p.1)
    have h2 : ‖dagConj (Ψ (p.1 - p.2)) * dagConj (Φ p.2)‖ ≤
        Real.sqrt (2 ^ (n + n)) * ‖Φ p.2‖ * ‖Ψ (p.1 - p.2)‖ := by
      rw [← dagConj_mul, norm_dagConj]
      exact norm_mul_le (Φ p.2) (Ψ (p.1 - p.2))
    calc ‖F p‖
        ≤ Real.sqrt (2 ^ (n + n)) * ‖dagConj (Ψ (p.1 - p.2)) * dagConj (Φ p.2)‖ * ‖g p.1‖ := h1
      _ ≤ Real.sqrt (2 ^ (n + n)) *
            (Real.sqrt (2 ^ (n + n)) * ‖Φ p.2‖ * ‖Ψ (p.1 - p.2)‖) * ‖g p.1‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2 (by positivity)) (norm_nonneg _)
      _ = (Real.sqrt (2 ^ (n + n)) * Real.sqrt (2 ^ (n + n))) *
            (‖Φ p.2‖ * ‖Ψ (p.1 - p.2)‖ * ‖g p.1‖) := by ring
  have hF : Summable F := hF_norm.of_norm
  have hFG_eq (q : Lat n h × Lat n h) : F ((convShearEquiv n h).symm q) = G q := by
    dsimp [F, G, convShearEquiv]
    rw [add_sub_cancel_right, mul_assoc]
  have hG : Summable G := ((convShearEquiv n h).symm.summable_iff.mpr hF).congr hFG_eq
  have hsum_G : Summable (fun q : Lat n h × Lat n h ↦ ‖Φ q.2‖ * ‖Ψ q.1‖ * ‖g (q.1 + q.2)‖) := by
    refine ((convShearEquiv n h).symm.summable_iff.mpr hsum).congr fun q ↦ ?_
    dsimp [convShearEquiv]; rw [add_sub_cancel_right]
  have hlhs : lpInner h (discreteConv h Ψ Φ) g =
      ((h ^ n : ℝ) : ℂ) • (((h ^ n : ℝ) : ℂ) • ∑' p : Lat n h × Lat n h, F p) := by
    rw [lpInner_def, hF.tsum_prod]
    congr 1
    rw [← tsum_const_smul'' ((h ^ n : ℝ) : ℂ)]
    refine tsum_congr fun x ↦ ?_
    rw [discreteConv_def, clComplex_real_smul, dagConj.map_smulₛₗ, Complex.conj_ofReal,
      smul_mul_assoc]
    congr 1
    by_cases hgx : g x = 0
    · simp [F, hgx]
    · have hpos : 0 < ‖g x‖ := norm_pos_iff.mpr hgx
      have hslice_norm : Summable (fun y : Lat n h ↦ ‖Φ y‖ * ‖Ψ (x - y)‖) :=
        (((hsum.prod_factor x).mul_right ‖g x‖⁻¹).congr fun y ↦
          mul_inv_cancel_right₀ hpos.ne' (‖Φ y‖ * ‖Ψ (x - y)‖))
      have hslice : Summable (fun y : Lat n h ↦ Φ y * Ψ (x - y)) :=
        Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun y ↦ by simpa [mul_assoc] using norm_mul_le (Φ y) (Ψ (x - y)))
          (hslice_norm.mul_left (Real.sqrt (2 ^ (n + n))))
      have hslice_dag : Summable (fun y : Lat n h ↦ dagConj (Ψ (x - y)) * dagConj (Φ y)) := by
        refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun y ↦ ?_) (hslice_norm.mul_left (Real.sqrt (2 ^ (n + n))))
        rw [← dagConj_mul, norm_dagConj]
        simpa [mul_assoc] using norm_mul_le (Φ y) (Ψ (x - y))
      calc dagConj (∑' y : Lat n h, Φ y * Ψ (x - y)) * g x
          = (∑' y : Lat n h, dagConj (Ψ (x - y)) * dagConj (Φ y)) * g x := by
            rw [← dagConjRealCLE_apply, (dagConjRealCLE n n).map_tsum]
            congr 1; exact tsum_congr fun y ↦ by rw [dagConjRealCLE_apply, dagConj_mul]
        _ = ∑' y : Lat n h, F (x, y) := by
            rw [← clMulRightCLM_apply, (clMulRightCLM (g x)).map_tsum hslice_dag]
            exact tsum_congr fun y ↦ clMulRightCLM_apply _ _
  have hrhs : lpInner h Ψ (discreteConv h g (tildeConj Φ)) =
      ((h ^ n : ℝ) : ℂ) • (((h ^ n : ℝ) : ℂ) • ∑' q : Lat n h × Lat n h, G q) := by
    rw [lpInner_def, hG.tsum_prod]
    congr 1
    rw [← tsum_const_smul'' ((h ^ n : ℝ) : ℂ)]
    refine tsum_congr fun z ↦ ?_
    rw [discreteConv_def, clComplex_real_smul, mul_smul_comm]
    congr 1
    have hneg_tsum : (∑' u : Lat n h, tildeConj Φ u * g (z - u)) =
        ∑' y : Lat n h, dagConj (Φ y) * g (z + y) := by
      rw [← (Equiv.neg (Lat n h)).tsum_eq]
      exact tsum_congr fun y ↦ by simp [Equiv.neg_apply, tildeConj_apply, sub_neg_eq_add]
    rw [hneg_tsum]
    by_cases hΨz : Ψ z = 0
    · simp [G, hΨz]
    · have hpos : 0 < ‖Ψ z‖ := norm_pos_iff.mpr hΨz
      have hslice_norm : Summable (fun y : Lat n h ↦ ‖Φ y‖ * ‖g (z + y)‖) := by
        refine ((hsum_G.prod_factor z).mul_right ‖Ψ z‖⁻¹).congr fun y ↦ ?_
        have hmul : ‖Φ y‖ * ‖Ψ z‖ * ‖g (z + y)‖ * ‖Ψ z‖⁻¹ =
            (‖Φ y‖ * ‖g (z + y)‖) * (‖Ψ z‖ * ‖Ψ z‖⁻¹) := by ring
        rw [hmul, mul_inv_cancel₀ hpos.ne', mul_one]
      have hslice : Summable (fun y : Lat n h ↦ dagConj (Φ y) * g (z + y)) :=
        Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun y ↦ by
            simpa [norm_dagConj, mul_assoc] using norm_mul_le (dagConj (Φ y)) (g (z + y)))
          (hslice_norm.mul_left (Real.sqrt (2 ^ (n + n))))
      rw [← clMulLeftCLM_apply, (clMulLeftCLM (dagConj (Ψ z))).map_tsum hslice]
      exact tsum_congr fun y ↦ clMulLeftCLM_apply _ _
  rw [hlhs, hrhs, ← (convShearEquiv n h).symm.tsum_eq]
  simp_rw [hFG_eq]

/-- Repaired sesquilinear duality $\langle \Psi \star_h \Phi, g \rangle_h = \langle \Psi,
g \star_h \widetilde{\Phi} \rangle_h$ for $\Psi \in \mathrm{TemperedGrowthLattice}$ and
$\Phi, g \in \mathcal{S}(h\mathbb{Z}^n)$ ($h > 0$). -/
theorem lpInner_discreteConv_left {n : ℕ} {h : ℝ} (hh : 0 < h)
    (Ψ : TemperedGrowthLattice n h (ClComplex n n))
    (Φ g : SchwartzLattice n h (ClComplex n n)) :
    lpInner h (discreteConv h Ψ Φ) g = lpInner h Ψ (discreteConv h g (tildeConj Φ)) := by
  apply lpInner_discreteConv_left_of_summable
  obtain ⟨k, C, hC0, hC⟩ := isTemperedGrowthLattice_iff_nat.mp (tempered_growth Ψ)
  have hprod : Summable (fun p : Lat n h × Lat n h ↦
      ((1 + ‖(p.1 : Rn n)‖ ^ 2) ^ k * ‖g p.1‖) *
        ((1 + ‖(p.2 : Rn n)‖ ^ 2) ^ k * ‖Φ p.2‖)) :=
    ((schwartz_rapidDecay g).summable_weight_mul_norm hh k).mul_of_nonneg
      ((schwartz_rapidDecay Φ).summable_weight_mul_norm hh k)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_)
    (hprod.mul_left (C * 2 ^ k))
  have hΨp : ‖Ψ (p.1 - p.2)‖ ≤
      C * (2 ^ k * (1 + ‖(p.1 : Rn n)‖ ^ 2) ^ k * (1 + ‖(p.2 : Rn n)‖ ^ 2) ^ k) :=
    (hC (p.1 - p.2)).trans <| mul_le_mul_of_nonneg_left
      (by simpa [AddSubgroup.coe_sub] using
        one_add_norm_sub_sq_pow_le (p.1 : Rn n) (p.2 : Rn n) k) hC0
  calc ‖Φ p.2‖ * ‖Ψ (p.1 - p.2)‖ * ‖g p.1‖
      ≤ ‖Φ p.2‖ *
          (C * (2 ^ k * (1 + ‖(p.1 : Rn n)‖ ^ 2) ^ k * (1 + ‖(p.2 : Rn n)‖ ^ 2) ^ k)) *
            ‖g p.1‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hΨp (norm_nonneg _)) (norm_nonneg _)
    _ = (C * 2 ^ k) * (((1 + ‖(p.1 : Rn n)‖ ^ 2) ^ k * ‖g p.1‖) *
          ((1 + ‖(p.2 : Rn n)‖ ^ 2) ^ k * ‖Φ p.2‖)) := by ring

/-- Repaired sesquilinear duality $\langle \Psi \star_h \Phi, g \rangle_h = \langle \Psi,
g \star_h \widetilde{\Phi} \rangle_h$ for $\Psi, g \in \ell_2(h\mathbb{Z}^n)$ and
$\Phi \in \mathcal{S}(h\mathbb{Z}^n)$ ($h > 0$). -/
theorem lpInner_discreteConv_left_of_L2 {n : ℕ} {h : ℝ} (hh : 0 < h)
    (Ψ g : L2Lattice n h) (Φ : SchwartzLattice n h (ClComplex n n)) :
    lpInner h (discreteConv h (⇑Ψ) Φ) (⇑g) =
      lpInner h (⇑Ψ) (discreteConv h (⇑g) (tildeConj Φ)) := by
  apply lpInner_discreteConv_left_of_summable
  have h1 : Summable (fun p : Lat n h × Lat n h ↦
      ‖(Ψ : Lat n h → ClN n) (p.1 - p.2)‖ ^ 2 * ‖Φ p.2‖) := by
    rw [← (convShearEquiv n h).symm.summable_iff]
    refine ((L2Lattice.summable_norm_sq hh Ψ).mul_of_nonneg
      ((schwartz_rapidDecay Φ).summable_norm hh)
      (fun _ ↦ sq_nonneg _) (fun _ ↦ norm_nonneg _)).congr fun q ↦ ?_
    dsimp [convShearEquiv]; rw [add_sub_cancel_right]
  have h2 : Summable (fun p : Lat n h × Lat n h ↦
      ‖(g : Lat n h → ClN n) p.1‖ ^ 2 * ‖Φ p.2‖) :=
    (L2Lattice.summable_norm_sq hh g).mul_of_nonneg
      ((schwartz_rapidDecay Φ).summable_norm hh)
      (fun _ ↦ sq_nonneg _) (fun _ ↦ norm_nonneg _)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_)
    ((h1.add h2).mul_left (1 / 2))
  have hamgm := two_mul_le_add_sq ‖(Ψ : Lat n h → ClN n) (p.1 - p.2)‖
    ‖(g : Lat n h → ClN n) p.1‖
  nlinarith [norm_nonneg (Φ p.2)]

/-- Induced discrete convolution action of $\Phi \in \mathcal{S}(h\mathbb{Z}^n)$ on a tempered
distribution $T \in \mathcal{S}'(h\mathbb{Z}^n)$ via `temperedDistEquiv` ($h > 0$). -/
noncomputable def temperedDistDiscreteConv {n : ℕ} {h : ℝ} (hh : 0 < h)
    (T : TemperedDistLattice n h) (Φ : SchwartzLattice n h (ClComplex n n)) :
    TemperedDistLattice n h :=
  temperedDistEquiv n hh (temperedDiscreteConv hh ((temperedDistEquiv n hh).symm T) Φ)

/-- Distributional duality characterization $(T \star_h \Phi)(g) = T(g \star_h \widetilde{\Phi})$
for `temperedDistDiscreteConv` ($h > 0$). -/
theorem temperedDistDiscreteConv_apply {n : ℕ} {h : ℝ} (hh : 0 < h)
    (T : TemperedDistLattice n h) (Φ g : SchwartzLattice n h (ClComplex n n)) :
    temperedDistDiscreteConv hh T Φ g = T (schwartzDiscreteConv hh g (schwartzTildeConj Φ)) := by
  let Ψ := (temperedDistEquiv n hh).symm T
  have hT : temperedDistEquiv n hh Ψ = T := (temperedDistEquiv n hh).apply_symm_apply T
  change temperedDistEquiv n hh (temperedDiscreteConv hh Ψ Φ) g = _
  rw [temperedDistEquiv_apply]
  have hd : lpInner h (⇑g) (⇑(temperedDiscreteConv hh Ψ Φ)) =
      lpInner h (⇑(schwartzDiscreteConv hh g (schwartzTildeConj Φ))) Ψ := by
    calc lpInner h (⇑g) (discreteConv h Ψ Φ)
        = dagConj (lpInner h (discreteConv h Ψ Φ) g) := (dagConj_lpInner h _ _).symm
      _ = dagConj (lpInner h Ψ (discreteConv h g (tildeConj Φ))) := by
          rw [lpInner_discreteConv_left hh Ψ Φ g]
      _ = lpInner h (discreteConv h g (tildeConj Φ)) Ψ := dagConj_lpInner h _ _
      _ = lpInner h (discreteConv h g ⇑(schwartzTildeConj Φ)) Ψ := by rw [coe_schwartzTildeConj]
  exact hd.trans ((temperedDistEquiv_apply n hh Ψ _).symm.trans
    (congrFun (congrArg DFunLike.coe hT) _))

private def convSwapShearEquiv (n : ℕ) (h : ℝ) :
    latticeSubgroup n h × latticeSubgroup n h ≃ latticeSubgroup n h × latticeSubgroup n h where
  toFun p := (p.2, p.1 - p.2)
  invFun r := (r.2 + r.1, r.1)
  left_inv p := by ext <;> simp
  right_inv r := by ext <;> simp

/-- Repaired periodic discrete Fourier convolution identity:
$\mathcal{F}_h^{\mathrm{per}}(\Psi \star_h \Phi)(\xi) =
(2\pi)^{n/2} \mathcal{F}_h^{\mathrm{per}}(\Phi)(\xi) \mathcal{F}_h^{\mathrm{per}}(\Psi)(\xi)$
for $\ell_1$ lattice sequences $\Psi, \Phi$. -/
theorem discreteFourierPeriodic_discreteConv {n p q : ℕ} (h : ℝ)
    {Ψ Φ : latticeSubgroup n h → ClComplex p q}
    (hΨ : Summable (fun x : latticeSubgroup n h ↦ ‖Ψ x‖))
    (hΦ : Summable (fun y : latticeSubgroup n h ↦ ‖Φ y‖))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    discreteFourierPeriodic h (discreteConv h Ψ Φ) ξ =
      (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) •
        (discreteFourierPeriodic h Φ ξ * discreteFourierPeriodic h Ψ ξ) := by
  let e : Lat n h → ℂ := fun x ↦ Complex.exp (Complex.I * (@inner ℝ _ _ (x : Rn n) ξ : ℂ))
  have he_add (z y : Lat n h) : e (z + y) = e z * e y := by
    dsimp [e]
    rw [inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
  let u : Lat n h → ClComplex p q := fun y ↦ e y • Φ y
  let v : Lat n h → ClComplex p q := fun z ↦ e z • Ψ z
  have hu : Summable u := summable_exp_inner_smul_of_summable_norm hΦ ξ
  have hv : Summable v := summable_exp_inner_smul_of_summable_norm hΨ ξ
  let P : Lat n h × Lat n h → ClComplex p q := fun r ↦ u r.1 * v r.2
  have hP : Summable P := by
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      ((hΦ.mul_of_nonneg hΨ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_left
        (Real.sqrt (2 ^ (p + q))))
    dsimp [P, u, v]
    rw [smul_mul_smul_comm, norm_smul, norm_mul, norm_cexp_I_mul_ofReal,
      norm_cexp_I_mul_ofReal, one_mul, one_mul]
    simpa [mul_assoc] using norm_mul_le (Φ r.1) (Ψ r.2)
  let M : Lat n h × Lat n h → ClComplex p q := fun p ↦ e p.1 • (Φ p.2 * Ψ (p.1 - p.2))
  have hMP_eq (r : Lat n h × Lat n h) : M ((convSwapShearEquiv n h).symm r) = P r := by
    dsimp [M, P, u, v, convSwapShearEquiv]
    rw [add_sub_cancel_right, he_add r.2 r.1, mul_comm (e r.2) (e r.1), ← smul_mul_smul_comm]
  have hM : Summable M := ((convSwapShearEquiv n h).summable_iff.mpr hP).congr fun p ↦ by
    simpa using (hMP_eq (convSwapShearEquiv n h p)).symm
  have hprod_norm : Summable (fun p : Lat n h × Lat n h ↦ ‖Φ p.2 * Ψ (p.1 - p.2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun p ↦ by simpa [mul_assoc] using norm_mul_le (Φ p.2) (Ψ (p.1 - p.2)))
      ((summable_prod_norm_mul_sub hΨ hΦ).mul_left (Real.sqrt (2 ^ (p + q))))
  obtain ⟨hslice_norm, _⟩ := (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp hprod_norm
  let c_2pi : ℝ := (2 * Real.pi) ^ ((n : ℝ) / 2)
  let c_h : ℝ := h ^ n / c_2pi
  have hc_2pi : 0 < c_2pi := Real.rpow_pos_of_pos Real.two_pi_pos ((n : ℝ) / 2)
  have hconst : c_h * h ^ n = c_2pi * (c_h * c_h) := by
    dsimp [c_h]; field_simp [hc_2pi.ne']
  have htsum_lhs : (∑' x : Lat n h, e x • discreteConv h Ψ Φ x) =
      ((h ^ n : ℝ) : ℂ) • ∑' p : Lat n h × Lat n h, M p := by
    rw [hM.tsum_prod, ← tsum_const_smul'' ((h ^ n : ℝ) : ℂ)]
    refine tsum_congr fun x ↦ ?_
    rw [discreteConv_def, clComplex_real_smul, smul_comm (e x) ((h ^ n : ℝ) : ℂ)]
    congr 1
    exact ((hslice_norm x).of_norm.tsum_const_smul (e x)).symm
  rw [discreteFourierPeriodic_def, discreteFourierPeriodic_def, discreteFourierPeriodic_def]
  change (c_h : ℂ) • (∑' x : Lat n h, e x • discreteConv h Ψ Φ x) =
    (c_2pi : ℂ) • (((c_h : ℂ) • ∑' y : Lat n h, u y) * ((c_h : ℂ) • ∑' z : Lat n h, v z))
  rw [htsum_lhs, smul_smul, ← Complex.ofReal_mul, hconst, Complex.ofReal_mul,
    Complex.ofReal_mul, ← smul_smul (c_2pi : ℂ), smul_mul_smul_comm]
  congr 2
  calc ∑' p : Lat n h × Lat n h, M p
      = ∑' r : Lat n h × Lat n h, M ((convSwapShearEquiv n h).symm r) :=
        ((convSwapShearEquiv n h).symm.tsum_eq M).symm
    _ = ∑' r : Lat n h × Lat n h, P r := tsum_congr hMP_eq
    _ = ∑' y : Lat n h, ∑' z : Lat n h, u y * v z := hP.tsum_prod
    _ = ∑' y : Lat n h, clMulRightCLM (∑' z : Lat n h, v z) (u y) := tsum_congr fun y ↦ by
        rw [clMulRightCLM_apply, ← clMulLeftCLM_apply, (clMulLeftCLM (u y)).map_tsum hv]
        exact tsum_congr fun z ↦ (clMulLeftCLM_apply (u y) (v z)).symm
    _ = (∑' y : Lat n h, u y) * (∑' z : Lat n h, v z) := by
        rw [← (clMulRightCLM (∑' z : Lat n h, v z)).map_tsum hu, clMulRightCLM_apply]

/-- Repaired discrete Fourier convolution identity:
$\mathcal{F}_h(\Psi \star_h \Phi)(\xi) = (2\pi)^{n/2} \mathcal{F}_h(\Phi)(\xi)
\mathcal{F}_h(\Psi)(\xi)$ at every momentum $\xi \in \mathbb{R}^n$ for $\ell_1$ sequences
$\Psi, \Phi$. -/
theorem discreteFourier_discreteConv {n p q : ℕ} (h : ℝ)
    {Ψ Φ : latticeSubgroup n h → ClComplex p q}
    (hΨ : Summable (fun x : latticeSubgroup n h ↦ ‖Ψ x‖))
    (hΦ : Summable (fun y : latticeSubgroup n h ↦ ‖Φ y‖))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    discreteFourier h (discreteConv h Ψ Φ) ξ =
      (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) •
        (discreteFourier h Φ ξ * discreteFourier h Ψ ξ) := by
  by_cases hξ : ξ ∈ brillouinZone n h
  · rw [discreteFourier_of_mem _ hξ, discreteFourier_of_mem _ hξ, discreteFourier_of_mem _ hξ,
      discreteFourierPeriodic_discreteConv h hΨ hΦ ξ]
  · rw [discreteFourier_of_notMem _ hξ, discreteFourier_of_notMem _ hξ,
      discreteFourier_of_notMem _ hξ, mul_zero, smul_zero]

/-- Discrete Fourier convolution theorem specialized to `SchwartzLattice` ($h > 0$). -/
theorem discreteFourier_schwartzDiscreteConv {n p q : ℕ} {h : ℝ} (hh : 0 < h)
    (Ψ Φ : SchwartzLattice n h (ClComplex p q)) (ξ : EuclideanSpace ℝ (Fin n)) :
    discreteFourier h (schwartzDiscreteConv hh Ψ Φ) ξ =
      (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) •
        (discreteFourier h Φ ξ * discreteFourier h Ψ ξ) :=
  discreteFourier_discreteConv h ((schwartz_rapidDecay Ψ).summable_norm hh)
    ((schwartz_rapidDecay Φ).summable_norm hh) ξ

/-- Scalar-kernel symmetry $\Psi \star_h \Phi = \Phi \star_h \Psi$ when $\Phi$ takes values in
the central scalar subalgebra $\mathbb{C} \cdot 1$. -/
theorem discreteConv_comm_of_mem_range_algebraMap {n p q : ℕ} (h : ℝ)
    (Ψ : latticeSubgroup n h → ClComplex p q) {Φ : latticeSubgroup n h → ClComplex p q}
    (hΦ : ∀ y : latticeSubgroup n h, Φ y ∈ Set.range (algebraMap ℂ (ClComplex p q)))
    (x : latticeSubgroup n h) :
    discreteConv h Ψ Φ x = discreteConv h Φ Ψ x := by
  rw [discreteConv_def, discreteConv_def]
  congr 1
  let subEq : Lat n h ≃ Lat n h :=
    { toFun := fun y ↦ x - y
      invFun := fun y ↦ x - y
      left_inv := fun y ↦ sub_sub_cancel x y
      right_inv := fun y ↦ sub_sub_cancel x y }
  rw [← subEq.tsum_eq]
  refine tsum_congr fun y ↦ ?_
  dsimp [subEq]
  rw [sub_sub_cancel]
  obtain ⟨z, hz⟩ := hΦ (x - y)
  rw [← hz, Algebra.commutes]

/-- Evaluation of `discreteConv` against a complex scalar kernel in the second argument. -/
theorem discreteConv_algebraMap_left {n p q : ℕ} (h : ℝ)
    (Ψ : latticeSubgroup n h → ClComplex p q) (K : latticeSubgroup n h → ℂ)
    (x : latticeSubgroup n h) :
    discreteConv h Ψ (fun y ↦ algebraMap ℂ (ClComplex p q) (K y)) x =
      (h ^ n : ℝ) • ∑' y : latticeSubgroup n h, K y • Ψ (x - y) := by
  rw [discreteConv_def]
  congr 1

/-- Evaluation of `discreteConv` against a complex scalar kernel in the first argument (matching
eq. `discreteConvolutionHeat` in Section 4.1). -/
theorem discreteConv_algebraMap_right {n p q : ℕ} (h : ℝ)
    (K : latticeSubgroup n h → ℂ) (Φ : latticeSubgroup n h → ClComplex p q)
    (x : latticeSubgroup n h) :
    discreteConv h (fun y ↦ algebraMap ℂ (ClComplex p q) (K y)) Φ x =
      (h ^ n : ℝ) • ∑' y : latticeSubgroup n h, K (x - y) • Φ y := by
  rw [discreteConv_def]
  congr 1; exact tsum_congr fun y ↦ by rw [← Algebra.commutes, Algebra.smul_def]

/-- Sharp $\ell_1$ convolution bound without the Clifford dimension factor for a complex scalar
kernel $K$:
$\sum_{x \in h\mathbb{Z}^n} \|(\Psi \star_h K)(x)\| \le h^n \bigl(\sum_y \|K(y)\|\bigr)
\bigl(\sum_z \|\Psi(z)\|\bigr)$ for $h \ge 0$. -/
theorem tsum_norm_discreteConv_algebraMap_le {n p q : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {Ψ : latticeSubgroup n h → ClComplex p q} {K : latticeSubgroup n h → ℂ}
    (hΨ : Summable (fun z : latticeSubgroup n h ↦ ‖Ψ z‖))
    (hK : Summable (fun y : latticeSubgroup n h ↦ ‖K y‖)) :
    (∑' x : latticeSubgroup n h,
      ‖discreteConv h Ψ (fun y ↦ algebraMap ℂ (ClComplex p q) (K y)) x‖) ≤
      h ^ n * (∑' y : latticeSubgroup n h, ‖K y‖) * (∑' z : latticeSubgroup n h, ‖Ψ z‖) := by
  have hprod_norm : Summable (fun r : Lat n h × Lat n h ↦ ‖K r.2‖ * ‖Ψ (r.1 - r.2)‖) := by
    rw [← (convShearEquiv n h).symm.summable_iff]
    refine (hΨ.mul_of_nonneg hK (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr
      fun q ↦ ?_
    simp [convShearEquiv, mul_comm]
  obtain ⟨hslice_norm, hiter_norm⟩ :=
    (summable_prod_of_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)).mp hprod_norm
  have hpt (x : Lat n h) :
      ‖discreteConv h Ψ (fun y ↦ algebraMap ℂ (ClComplex p q) (K y)) x‖ ≤
        h ^ n * ∑' y : Lat n h, ‖K y‖ * ‖Ψ (x - y)‖ := by
    rw [discreteConv_algebraMap_left, norm_smul, Real.norm_of_nonneg (pow_nonneg hh n)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hh n)
    have hsum_x : Summable (fun y : Lat n h ↦ ‖K y • Ψ (x - y)‖) :=
      (hslice_norm x).congr fun y ↦ (norm_smul (K y) (Ψ (x - y))).symm
    exact (norm_tsum_le_tsum_norm hsum_x).trans_eq
      (tsum_congr fun y ↦ norm_smul (K y) (Ψ (x - y)))
  have hsum_lhs : Summable (fun x : Lat n h ↦
      ‖discreteConv h Ψ (fun y ↦ algebraMap ℂ (ClComplex p q) (K y)) x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (hiter_norm.mul_left (h ^ n))
  calc (∑' x : Lat n h, ‖discreteConv h Ψ (fun y ↦ algebraMap ℂ (ClComplex p q) (K y)) x‖)
      ≤ ∑' x : Lat n h, h ^ n * ∑' y : Lat n h, ‖K y‖ * ‖Ψ (x - y)‖ :=
        Summable.tsum_le_tsum hpt hsum_lhs (hiter_norm.mul_left (h ^ n))
    _ = h ^ n * ∑' x : Lat n h, ∑' y : Lat n h, ‖K y‖ * ‖Ψ (x - y)‖ := tsum_mul_left
    _ = h ^ n * ∑' r : Lat n h × Lat n h, ‖K r.2‖ * ‖Ψ (r.1 - r.2)‖ := by
        rw [hprod_norm.tsum_prod]
    _ = h ^ n * ∑' q : Lat n h × Lat n h, ‖Ψ q.1‖ * ‖K q.2‖ := by
        rw [← (convShearEquiv n h).symm.tsum_eq]
        congr 1; exact tsum_congr fun q ↦ by simp [convShearEquiv, mul_comm]
    _ = h ^ n * ((∑' z : Lat n h, ‖Ψ z‖) * (∑' y : Lat n h, ‖K y‖)) := by
        rw [hΨ.tsum_mul_tsum hK
          (hΨ.mul_of_nonneg hK (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))]
    _ = h ^ n * (∑' y : Lat n h, ‖K y‖) * (∑' z : Lat n h, ‖Ψ z‖) := by ring

private theorem commute_discreteFourierPeriodic_of_mem_range_algebraMap {n p q : ℕ} (h : ℝ)
    {Φ : Lat n h → ClComplex p q} (hΦ : Summable (fun y ↦ ‖Φ y‖))
    (hΦ_range : ∀ y, Φ y ∈ Set.range (algebraMap ℂ (ClComplex p q)))
    (ξ : Rn n) (b : ClComplex p q) :
    discreteFourierPeriodic h Φ ξ * b = b * discreteFourierPeriodic h Φ ξ := by
  let L : ClComplex p q →L[ℂ] ClComplex p q := clMulRightCLM b - clMulLeftCLM b
  suffices h0 : L (discreteFourierPeriodic h Φ ξ) = 0 by
    dsimp only [L] at h0
    rw [sub_apply, clMulRightCLM_apply, clMulLeftCLM_apply, sub_eq_zero] at h0
    exact h0
  rw [discreteFourierPeriodic_def, L.map_smul,
    L.map_tsum (summable_exp_inner_smul_of_summable_norm hΦ ξ)]
  have hpt (x : Lat n h) :
      L (Complex.exp (Complex.I * (@inner ℝ _ _ (x : Rn n) ξ : ℂ)) • Φ x) = 0 := by
    rw [L.map_smul]
    obtain ⟨z, hzx⟩ := hΦ_range x
    dsimp only [L]
    rw [sub_apply, clMulRightCLM_apply, clMulLeftCLM_apply,
      ← hzx, Algebra.commutes, sub_self, smul_zero]
  simp_rw [hpt, tsum_zero, smul_zero]

/-- Periodic discrete Fourier convolution specialization for scalar-valued kernels in
$\mathbb{C} \cdot 1$, where $(\mathcal{F}_h^{\mathrm{per}} \Phi)(\xi)$ and
$(\mathcal{F}_h^{\mathrm{per}} \Psi)(\xi)$ commute. -/
theorem discreteFourierPeriodic_discreteConv_of_mem_range_algebraMap {n p q : ℕ} (h : ℝ)
    {Ψ Φ : latticeSubgroup n h → ClComplex p q}
    (hΨ : Summable (fun x : latticeSubgroup n h ↦ ‖Ψ x‖))
    (hΦ : Summable (fun y : latticeSubgroup n h ↦ ‖Φ y‖))
    (hΦ_range : ∀ y : latticeSubgroup n h, Φ y ∈ Set.range (algebraMap ℂ (ClComplex p q)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    discreteFourierPeriodic h (discreteConv h Ψ Φ) ξ =
      (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) •
        (discreteFourierPeriodic h Ψ ξ * discreteFourierPeriodic h Φ ξ) := by
  rw [discreteFourierPeriodic_discreteConv h hΨ hΦ ξ,
    commute_discreteFourierPeriodic_of_mem_range_algebraMap h hΦ hΦ_range ξ]

/-- Discrete Fourier convolution specialization for scalar-valued kernels in $\mathbb{C} \cdot 1$
(used in Sections 4.1 and 5.1): $\mathcal{F}_h(\Psi \star_h \Phi)(\xi) =
(2\pi)^{n/2} \mathcal{F}_h(\Psi)(\xi) \mathcal{F}_h(\Phi)(\xi)$. -/
theorem discreteFourier_discreteConv_of_mem_range_algebraMap {n p q : ℕ} (h : ℝ)
    {Ψ Φ : latticeSubgroup n h → ClComplex p q}
    (hΨ : Summable (fun x : latticeSubgroup n h ↦ ‖Ψ x‖))
    (hΦ : Summable (fun y : latticeSubgroup n h ↦ ‖Φ y‖))
    (hΦ_range : ∀ y : latticeSubgroup n h, Φ y ∈ Set.range (algebraMap ℂ (ClComplex p q)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    discreteFourier h (discreteConv h Ψ Φ) ξ =
      (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) •
        (discreteFourier h Ψ ξ * discreteFourier h Φ ξ) := by
  by_cases hξ : ξ ∈ brillouinZone n h
  · rw [discreteFourier_of_mem _ hξ, discreteFourier_of_mem _ hξ, discreteFourier_of_mem _ hξ,
      discreteFourierPeriodic_discreteConv_of_mem_range_algebraMap h hΨ hΦ hΦ_range ξ]
  · rw [discreteFourier_of_notMem _ hξ, discreteFourier_of_notMem _ hξ,
      discreteFourier_of_notMem _ hξ, mul_zero, smul_zero]

/-! ### 4. Genuine-Carrier Schwartz Counterexamples for Section 2.2 Errata -/

/-- Zero momentum $0 \in \mathbb{R}^n$ belongs to the Brillouin zone $Q_h$ for $h > 0$. -/
theorem zero_mem_brillouinZone {n : ℕ} {h : ℝ} (hh : 0 < h) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ brillouinZone n h := by
  rw [mem_brillouinZone_iff]
  intro j
  have hpos : 0 < Real.pi / h := div_pos Real.pi_pos hh
  simp [Set.mem_Ioc, hpos, hpos.le]

private theorem dagConj_eSpatialNeg (n : ℕ) (j : Fin n) :
    dagConj (eSpatialNeg n j) = -eSpatialNeg n j := by
  apply embedSpatial_injective n
  rw [← dagConj_embedSpatial, map_neg, embedSpatial_eSpatialNeg,
    dagConj_eGen_neg (by dsimp; omega)]

private theorem eSpatialPos_mul_self (n : ℕ) (j : Fin n) :
    eSpatialPos n j * eSpatialPos n j = 1 := by
  have h := eSpatialPos_anticomm (n := n) j j
  simp only [↓reduceIte] at h
  have h2 : (2 : ℂ) • (eSpatialPos n j * eSpatialPos n j) = (2 : ℂ) • (1 : ClN n) := by
    rw [two_smul, two_smul, h]; norm_num
  exact smul_right_injective (ClN n) two_ne_zero h2

private theorem eSpatialNeg_mul_eSpatialPos_ne_zero (n : ℕ) (j : Fin n) :
    eSpatialNeg n j * eSpatialPos n j ≠ 0 := fun h0 ↦ by
  have hen0 : eSpatialNeg n j = 0 := by
    calc eSpatialNeg n j
        = eSpatialNeg n j * (eSpatialPos n j * eSpatialPos n j) := by
          rw [eSpatialPos_mul_self, mul_one]
      _ = (eSpatialNeg n j * eSpatialPos n j) * eSpatialPos n j := (mul_assoc ..).symm
      _ = 0 := by rw [h0, zero_mul]
  have hnorm : ‖eSpatialNeg n j‖ = 1 := by
    rw [← norm_embedSpatial n, embedSpatial_eSpatialNeg, norm_eGen]
  rw [hen0, norm_zero] at hnorm
  norm_num at hnorm

private theorem eSpatialPos_mul_eSpatialNeg (n : ℕ) (j : Fin n) :
    eSpatialPos n j * eSpatialNeg n j = -(eSpatialNeg n j * eSpatialPos n j) :=
  eq_neg_of_add_eq_zero_right (eSpatialNeg_mul_eSpatialPos_add j j)

private theorem discreteConv_schwartzSingle_zero {n p q : ℕ} (h : ℝ)
    (a b : ClComplex p q) :
    discreteConv h (schwartzSingle n h 0 a) (schwartzSingle n h 0 b) =
      ⇑(schwartzSingle n h 0 ((h ^ n : ℝ) • (b * a))) := by
  ext x
  rw [discreteConv_def, schwartzSingle_apply, tsum_eq_single 0]
  · by_cases hx : x = 0 <;> simp [schwartzSingle_apply, hx, clComplex_real_smul]
  · intro y hy; simp [schwartzSingle_apply, hy]

private theorem tildeConj_schwartzSingle_zero {n p q : ℕ} (h : ℝ) (b : ClComplex p q) :
    tildeConj (⇑(schwartzSingle n h 0 b)) = ⇑(schwartzSingle n h 0 (dagConj b)) := by
  ext x; simp only [tildeConj_apply, schwartzSingle_apply, neg_eq_zero]; split_ifs <;> simp

private theorem lpInner_schwartzSingle_zero {n : ℕ} (h : ℝ) (a b : ClComplex n n) :
    lpInner h (schwartzSingle n h 0 a) (schwartzSingle n h 0 b) =
      ((h ^ n : ℝ) : ℂ) • (dagConj a * b) := by
  rw [lpInner_def, tsum_eq_single 0]
  · simp [schwartzSingle_apply]
  · intro x hx; simp [schwartzSingle_apply, hx]

private theorem discreteFourier_schwartzSingle_zero {n p q : ℕ} {h : ℝ} (hh : 0 < h)
    (a : ClComplex p q) :
    discreteFourier h (schwartzSingle n h 0 a) 0 =
      ((h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) • a := by
  rw [discreteFourier_of_mem _ (zero_mem_brillouinZone hh), discreteFourierPeriodic_def,
    tsum_eq_single 0]
  · simp [schwartzSingle_apply]
  · intro x hx; simp [schwartzSingle_apply, hx]

/-- Explicit `SchwartzLattice` counterexample to the un-swapped duality formula
$\langle \Psi \star_h \Phi, g \rangle_h = \langle \Psi, \widetilde{\Phi} \star_h g \rangle_h$ in
`LevyLeblond_Preprint.tex:392` (`arXiv:2105.00355v2`) for every $n \ge 1$ and $h > 0$. -/
theorem discreteConv_duality_counterexample {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    let Ψ : SchwartzLattice n h (ClComplex n n) := schwartzSingle n h 0 1
    let Φ : SchwartzLattice n h (ClComplex n n) :=
      schwartzSingle n h 0 (eSpatialNeg n ⟨0, hn⟩)
    let g : SchwartzLattice n h (ClComplex n n) :=
      schwartzSingle n h 0 (eSpatialPos n ⟨0, hn⟩)
    lpInner h (discreteConv h Ψ Φ) g ≠ lpInner h Ψ (discreteConv h (tildeConj Φ) g) := by
  intro Ψ Φ g heq
  set j₀ : Fin n := ⟨0, hn⟩
  set en := eSpatialNeg n j₀
  set ep := eSpatialPos n j₀
  have hlhs : lpInner h (discreteConv h Ψ Φ) g =
      ((- (h ^ n * h ^ n) : ℝ) : ℂ) • (en * ep) := by
    dsimp only [Ψ, Φ, g, en, ep, j₀]
    rw [discreteConv_schwartzSingle_zero, lpInner_schwartzSingle_zero, mul_one,
      clComplex_real_smul, dagConj.map_smulₛₗ, Complex.conj_ofReal, dagConj_eSpatialNeg,
      smul_mul_assoc, neg_mul, smul_neg, smul_neg, smul_smul, ← Complex.ofReal_mul,
      ← neg_smul, ← Complex.ofReal_neg]
  have hrhs : lpInner h Ψ (discreteConv h (tildeConj Φ) g) =
      ((h ^ n * h ^ n : ℝ) : ℂ) • (en * ep) := by
    dsimp only [Ψ, Φ, g, en, ep, j₀]
    rw [tildeConj_schwartzSingle_zero, discreteConv_schwartzSingle_zero,
      lpInner_schwartzSingle_zero, dagConj_one, one_mul, clComplex_real_smul,
      dagConj_eSpatialNeg, mul_neg, eSpatialPos_mul_eSpatialNeg, neg_neg, smul_smul,
      ← Complex.ofReal_mul]
  rw [hlhs, hrhs] at heq
  have hzero : (((h ^ n * h ^ n + h ^ n * h ^ n : ℝ) : ℂ)) • (en * ep) = 0 := by
    rw [Complex.ofReal_add, add_smul]
    exact add_eq_zero_iff_eq_neg.mpr (by simpa [Complex.ofReal_neg, neg_smul] using heq.symm)
  rcases smul_eq_zero.mp hzero with hsc | hprod
  · have hpos : 0 < h ^ n * h ^ n + h ^ n * h ^ n := by
      have hhn : 0 < h ^ n := pow_pos hh n; positivity
    exact hpos.ne' (Complex.ofReal_eq_zero.mp hsc)
  · exact eSpatialNeg_mul_eSpatialPos_ne_zero n j₀ hprod

/-- Explicit `SchwartzLattice` counterexample at $\xi = 0 \in Q_h$ to the Fourier convolution
formula $\mathcal{F}_h[\Psi \star_h \Phi] = (\mathcal{F}_h \Psi)(\mathcal{F}_h \Phi)$ in
`LevyLeblond_Preprint.tex:402` (`arXiv:2105.00355v2`) for every $n \ge 1$ and $h > 0$, showing
that both the missing $(2\pi)^{n/2}$ factor and the un-swapped Clifford factor order fail
independently. -/
theorem discreteFourier_discreteConv_counterexample {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    let Ψ : SchwartzLattice n h (ClComplex n n) :=
      schwartzSingle n h 0 (eSpatialNeg n ⟨0, hn⟩)
    let Φ : SchwartzLattice n h (ClComplex n n) :=
      schwartzSingle n h 0 (eSpatialPos n ⟨0, hn⟩)
    (0 : EuclideanSpace ℝ (Fin n)) ∈ brillouinZone n h ∧
      discreteFourier h (discreteConv h Ψ Φ) 0 ≠
        discreteFourier h Ψ 0 * discreteFourier h Φ 0 ∧
      discreteFourier h (discreteConv h Ψ Φ) 0 ≠
        (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) •
          (discreteFourier h Ψ 0 * discreteFourier h Φ 0) ∧
      discreteFourier h (discreteConv h Ψ Φ) 0 ≠
        discreteFourier h Φ 0 * discreteFourier h Ψ 0 := by
  intro Ψ Φ
  set j₀ : Fin n := ⟨0, hn⟩
  set en := eSpatialNeg n j₀
  set ep := eSpatialPos n j₀
  let c_2pi : ℝ := (2 * Real.pi) ^ ((n : ℝ) / 2)
  let c_h : ℝ := h ^ n / c_2pi
  have hc_2pi_gt_one : 1 < c_2pi := by
    dsimp [c_2pi]
    have h2pi : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
    have hexp : 0 < (n : ℝ) / 2 := by
      have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      linarith
    exact Real.one_lt_rpow h2pi hexp
  have hc_2pi : 0 < c_2pi := zero_lt_one.trans hc_2pi_gt_one
  have hc_h : 0 < c_h := div_pos (pow_pos hh n) hc_2pi
  have hFΨ : discreteFourier h Ψ 0 = (c_h : ℂ) • en := discreteFourier_schwartzSingle_zero hh en
  have hFΦ : discreteFourier h Φ 0 = (c_h : ℂ) • ep := discreteFourier_schwartzSingle_zero hh ep
  have hΨΦ : discreteFourier h Ψ 0 * discreteFourier h Φ 0 =
      ((c_h * c_h : ℝ) : ℂ) • (en * ep) := by
    rw [hFΨ, hFΦ, smul_mul_smul_comm, ← Complex.ofReal_mul]
  have hΦΨ : discreteFourier h Φ 0 * discreteFourier h Ψ 0 =
      ((- (c_h * c_h) : ℝ) : ℂ) • (en * ep) := by
    rw [hFΦ, hFΨ, smul_mul_smul_comm, eSpatialPos_mul_eSpatialNeg, smul_neg, ← Complex.ofReal_mul,
      Complex.ofReal_neg, neg_smul]
  have hlhs : discreteFourier h (discreteConv h Ψ Φ) 0 =
      ((- (c_2pi * (c_h * c_h)) : ℝ) : ℂ) • (en * ep) := by
    rw [discreteFourier_discreteConv h ((schwartz_rapidDecay Ψ).summable_norm hh)
      ((schwartz_rapidDecay Φ).summable_norm hh) 0, hΦΨ]
    change (c_2pi : ℂ) • (((- (c_h * c_h) : ℝ) : ℂ) • (en * ep)) = _
    rw [smul_smul, ← Complex.ofReal_mul, mul_neg]
  have hne_smul {a b : ℝ} (hab : a ≠ b) :
      ((a : ℝ) : ℂ) • (en * ep) ≠ ((b : ℝ) : ℂ) • (en * ep) := fun heq ↦ by
    have hsub : (((a - b : ℝ) : ℂ)) • (en * ep) = 0 := by
      rw [Complex.ofReal_sub, sub_smul, sub_eq_zero]; exact heq
    rcases smul_eq_zero.mp hsub with hsc | hprod
    · exact hab (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hsc))
    · exact eSpatialNeg_mul_eSpatialPos_ne_zero n j₀ hprod
  refine ⟨zero_mem_brillouinZone hh, ?_, ?_, ?_⟩
  · rw [hlhs, hΨΦ]
    exact hne_smul (by nlinarith [mul_pos hc_h hc_h, mul_pos hc_2pi (mul_pos hc_h hc_h)])
  · rw [hlhs, hΨΦ]
    change ((- (c_2pi * (c_h * c_h)) : ℝ) : ℂ) • (en * ep) ≠
      (c_2pi : ℂ) • (((c_h * c_h : ℝ) : ℂ) • (en * ep))
    rw [smul_smul, ← Complex.ofReal_mul]
    exact hne_smul (by nlinarith [mul_pos hc_2pi (mul_pos hc_h hc_h)])
  · rw [hlhs, hΦΨ]
    exact hne_smul (by nlinarith [mul_pos hc_h hc_h])

end Papers.arxiv_2105_00355
