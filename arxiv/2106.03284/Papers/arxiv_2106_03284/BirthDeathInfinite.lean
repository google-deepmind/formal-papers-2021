module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Exactly solvable discrete time
   birth and death processes", arXiv:2106.03284, https://arxiv.org/abs/2106.03284, DOI:
   https://doi.org/10.1063/5.0079228. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2106_03284.NatJacobiSpectral

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Semi-Infinite Spectral Birth-and-Death Solutions and Asymptotics

Formalization under standard Lean axioms of the spectral initial-value, transition-probability,
and spectral-representation theorems of Section 3 (`Discrete time Birth and Death process`) of Ryu
Sasaki, *Exactly solvable discrete time birth and death processes*, `arXiv:2106.03284v1`
(`main.tex`, lines 548–709), on the semi-infinite lattice `ℕ`.

## Main declarations

* `Papers.arxiv_2106_03284.memℓp_two_div_of_support_finite`, `natDiscreteBD_ivp_of_hilbertBasis`,
  `natContBD_ivp_of_hilbertBasis`, `natContBD_ivp_of_support_finite`,
  `natDiscreteBD_ivp_of_support_finite`, `natBD_spectral_representations`,
  `natBD_singleComponent_spectral_representations`, `natContBD_singleComponent_ivp`,
  `natDiscreteBD_singleComponent_ivp`, `tsum_sq_mul_eq_of_threeTermRecurrence`,
  `natContBDRates_geometric_witness`.

## Source correspondence & errata

`main.tex`, Section 3 (`\label{sec:dtbd}`, lines 548–709):
`\label{theo3}`, `\label{piapp}` (`lines 548–575`);
`\label{theo4}`, `\label{dtbdsol2}` (`lines 578–604`); `\label{theoSpe}`, `\label{theo5}`
(`lines 605–709`). On `ℕ`, the Hilbert-space expansion `\eqref{cndef}` in `\label{theo3}` and
`\label{theo4}` requires `Memℓp (fun y ↦ p₀ y / \hat\phi_0(y)) 2`, which holds unconditionally for
all finitely supported initial distributions and point masses `\delta_{\cdot, y}` (see
`Papers/arxiv_2106_03284/README.md` and `Papers/arxiv_2106_03284/QMeixnerCharlier.lean`).
-/

public section

namespace Papers.arxiv_2106_03284

open Filter Finset
open scoped BigOperators ENNReal InnerProductSpace Topology lp

variable {B D : ℕ → ℝ} {M : ℝ} {ι : Type*}

private lemma and_of_imp {P Q : Prop} (hp : P) (hq : P → Q) : P ∧ Q := ⟨hp, hq hp⟩

private lemma hasSum_mul_hilbertBasis_repr_symm (b : HilbertBasis ι ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (c : lp (fun _ : ι ↦ ℝ) 2) (x : ℕ) :
    HasSum (fun α ↦ c α * (b α : ℕ → ℝ) x) ((b.repr.symm c : ℕ → ℝ) x) := by
  classical
  have h := b.hasSum_inner_mul_inner (lp.single 2 x (1 : ℝ)) (b.repr.symm c)
  have hfn : (fun α ↦ inner ℝ (lp.single 2 x (1 : ℝ)) (b α) * inner ℝ (b α) (b.repr.symm c)) =
      fun α ↦ c α * (b α : ℕ → ℝ) x := by
    ext α; rw [lp.inner_single_left, ← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    simp [mul_comm]
  rwa [hfn, show inner ℝ (lp.single 2 x (1 : ℝ)) (b.repr.symm c) = (b.repr.symm c : ℕ → ℝ) x by
    rw [lp.inner_single_left]; simp] at h

private lemma hilbertBasis_col_memℓp (b : HilbertBasis ι ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (x : ℕ) :
    Memℓp (fun α ↦ (b α : ℕ → ℝ) x) 2 := by
  classical
  rw [show (fun α ↦ (b α : ℕ → ℝ) x) = (b.repr (lp.single 2 x (1 : ℝ)) : ι → ℝ) by
    ext α; rw [b.repr_apply_apply, lp.inner_single_right]; simp]
  exact (b.repr (lp.single 2 x (1 : ℝ))).2

private lemma memℓp_two_hilbertBasis_coeff (b : HilbertBasis ι ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {q : ℕ → ℝ} (hq : Memℓp q 2) : Memℓp (fun α ↦ ∑' y, (b α : ℕ → ℝ) y * q y) 2 := by
  let qv : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨q, hq⟩
  rw [show (fun α ↦ ∑' y, (b α : ℕ → ℝ) y * q y) = (b.repr qv : ι → ℝ) from funext fun α ↦ by
    rw [b.repr_apply_apply, lp.inner_eq_tsum]; simp [qv, mul_comm]]
  exact (b.repr qv).2

private lemma memℓp_two_mul_of_abs_le {c g : ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ α, |g α| ≤ C) (hc : Memℓp c 2) : Memℓp (fun α ↦ c α * g α) 2 := by
  rw [memℓp_two_iff_summable_sq] at hc ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun α ↦ ?_) (hc.mul_right (C ^ 2))
  rw [mul_pow, ← sq_abs (g α), ← sq_abs C, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hg α) 2) (sq_nonneg _)

private lemma eigenvalue_mem_Icc_of_hilbertBasis (hBD : IsNatContBDRates B D)
    (hM : ∀ x, B x + D x ≤ M) (b : HilbertBasis ι ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) {ev : ι → ℝ}
    (hb_eig : ∀ α x, natSymHamiltonianOp B D (b α) x = ev α * (b α : ℕ → ℝ) x) (α : ι) :
    0 ≤ ev α ∧ ev α ≤ 2 * M :=
  hBD.eigenvalue_mem_Icc_of_natSymHamiltonianOp hM (b α).2
    (fun h0 ↦ by
      have hb0 : b α = 0 := by ext x; exact congrFun h0 x
      have h1 := b.orthonormal.1 α; simp [hb0] at h1) (hb_eig α)

private lemma natSymHamiltonianOp_repr_symm (hBD : IsNatContBDRates B D)
    (hM : ∀ x, B x + D x ≤ M) (b : HilbertBasis ι ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) {ev : ι → ℝ}
    (hb_eig : ∀ α x, natSymHamiltonianOp B D (b α) x = ev α * (b α : ℕ → ℝ) x)
    (q : lp (fun _ : ι ↦ ℝ) 2) (x : ℕ) :
    natSymHamiltonianOp B D (b.repr.symm q) x = ∑' α, q α * ev α * (b α : ℕ → ℝ) x := by
  classical
  let T := natSymHamiltonianCLM hBD.B_nonneg hBD.D_nonneg hM
  have hsum := ((b.hasSum_repr_symm q).mapL T).mapL (innerSL ℝ (lp.single 2 x (1 : ℝ)))
  rw [show natSymHamiltonianOp B D (b.repr.symm q) x =
    (innerSL ℝ (lp.single 2 x (1 : ℝ))) (T (b.repr.symm q)) by
      rw [innerSL_apply_apply, lp.inner_single_left]; simp [T], ← hsum.tsum_eq]
  refine tsum_congr fun α ↦ ?_
  have hTb : T (b α) = ev α • b α := by ext z; simpa [T] using hb_eig α z
  simp only [map_smul, hTb, innerSL_apply_apply, lp.inner_single_left, smul_eq_mul,
    RCLike.inner_apply, conj_trivial]; ring

private lemma tendsto_tsum_hilbertBasis_of_le_one {γ : Type*} {𝓕 : Filter γ}
    (b : HilbertBasis ι ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) {c : ι → ℝ} (hc : Memℓp c 2)
    {w : γ → ι → ℝ} {w_inf : ι → ℝ} (hw_lim : ∀ α, Tendsto (fun s ↦ w s α) 𝓕 (𝓝 (w_inf α)))
    (hw_le : ∀ᶠ s in 𝓕, ∀ α, |w s α| ≤ 1) (x : ℕ) :
    Tendsto (fun s ↦ ∑' α, c α * w s α * (b α : ℕ → ℝ) x) 𝓕
      (𝓝 (∑' α, c α * w_inf α * (b α : ℕ → ℝ) x)) :=
  tendsto_tsum_of_dominated_convergence
    (summable_abs_mul_of_memℓp_two hc (hilbertBasis_col_memℓp b x))
    (fun α ↦ ((hw_lim α).const_mul (c α)).mul_const ((b α : ℕ → ℝ) x))
    (hw_le.mono fun s hs α ↦ by
      rw [Real.norm_eq_abs, show |c α * w s α * (b α : ℕ → ℝ) x| =
        |w s α| * |c α * (b α : ℕ → ℝ) x| by rw [abs_mul, abs_mul, abs_mul]; ring]
      exact mul_le_of_le_one_left (abs_nonneg _) (hs α))

private lemma tendsto_tsum_hilbertBasis_ground {γ : Type*} {𝓕 : Filter γ}
    (b : HilbertBasis ι ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) {c : ι → ℝ} (hc : Memℓp c 2) {α₀ : ι}
    {w : γ → ι → ℝ} (hw₀ : ∀ s, w s α₀ = 1)
    (hw_lim : ∀ α, α ≠ α₀ → Tendsto (fun s ↦ w s α) 𝓕 (𝓝 0))
    (hw_le : ∀ᶠ s in 𝓕, ∀ α, |w s α| ≤ 1) (x : ℕ) :
    Tendsto (fun s ↦ ∑' α, c α * w s α * (b α : ℕ → ℝ) x) 𝓕
      (𝓝 (c α₀ * (b α₀ : ℕ → ℝ) x)) := by
  classical
  have h := tendsto_tsum_hilbertBasis_of_le_one b hc (w_inf := fun α ↦ if α = α₀ then 1 else 0)
    (fun α ↦ by
      split_ifs with h0
      · subst h0; simp only [hw₀]; exact tendsto_const_nhds
      · exact hw_lim α h0) hw_le x
  rwa [show (fun α ↦ c α * (if α = α₀ then (1 : ℝ) else 0) * (b α : ℕ → ℝ) x) =
      fun α ↦ if α = α₀ then c α₀ * (b α₀ : ℕ → ℝ) x else 0 from funext fun α ↦ by
    by_cases h0 : α = α₀
    · subst h0; simp
    · simp [h0], tsum_ite_eq] at h

private lemma tsum_mul_ite_div (f g : ℕ → ℝ) (y : ℕ) :
    (∑' z, f z * ((if z = y then (1 : ℝ) else 0) / g z)) = f y * (g y)⁻¹ := by
  rw [show (fun z ↦ f z * ((if z = y then (1 : ℝ) else 0) / g z)) =
      fun z ↦ if z = y then f y * (g y)⁻¹ else 0 from funext fun z ↦ by
    rcases eq_or_ne z y with rfl | hne
    · simp [div_eq_mul_inv]
    · simp [hne], tsum_ite_eq]

/-- Any finitely supported sequence `p₀ : ℕ → ℝ` satisfies `Memℓp (fun y ↦ p₀ y / φ y) 2` for
every weight `φ : ℕ → ℝ`. -/
lemma memℓp_two_div_of_support_finite {p₀ φ : ℕ → ℝ} (hfin : (Function.support p₀).Finite) :
    Memℓp (fun y ↦ p₀ y / φ y) 2 :=
  (memℓp_zero (hfin.subset fun _ hy hp0 ↦ hy (by simp [hp0]))).of_exponent_ge zero_le_two

private lemma memℓp_two_ite_div (φ : ℕ → ℝ) (y : ℕ) :
    Memℓp (fun z ↦ (if z = y then (1 : ℝ) else 0) / φ z) 2 :=
  memℓp_two_div_of_support_finite ((Set.finite_singleton y).subset fun z hz ↦ by
    rw [Set.mem_singleton_iff]; by_contra hne
    exact hz (by simp [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]))

private lemma ground_basis_props (hBD : IsNatContBDRates B D) (φ₀ : ℕ → ℝ)
    (hb_zero : ∀ x, φ₀ x = natPhi0 B D x / Real.sqrt (∑' y, (natPhi0 B D y) ^ 2))
    (hphi0_sum : Summable fun y ↦ (natPhi0 B D y) ^ 2) :
    (∀ x, 0 < φ₀ x) ∧ (∀ x, (φ₀ x) ^ 2 = natStationaryDist B D x) ∧
      (∀ x, φ₀ x = natPhi0 B D x * (Real.sqrt (∑' z, (natPhi0 B D z) ^ 2))⁻¹) ∧
      ∀ (g : ℕ → ℝ) y,
        φ₀ y * g y = natPhi0 B D y * ((Real.sqrt (∑' z, (natPhi0 B D z) ^ 2))⁻¹ * g y) := by
  have hZ : 0 < ∑' y, (natPhi0 B D y) ^ 2 := hBD.tsum_natPhi0_sq_pos hphi0_sum
  exact ⟨fun x ↦ hb_zero x ▸ div_pos (hBD.natPhi0_pos x) (Real.sqrt_pos.mpr hZ),
    fun x ↦ by rw [hb_zero x, div_pow, Real.sq_sqrt hZ.le, natStationaryDist_apply],
    fun x ↦ by rw [hb_zero x, div_eq_mul_inv], fun g y ↦ by rw [hb_zero y, div_eq_mul_inv]; ring⟩

/-- General `ι`-indexed discrete-time birth-and-death initial value problem, `c α₀ = 1` and
probability conservation for initial probability laws, `ℓ`-step transition probability, and
convergence as `ℓ → ∞` to `natStationaryDist`. -/
theorem natDiscreteBD_ivp_of_hilbertBasis (hBD : IsNatContBDRates B D) (hM : ∀ x, B x + D x ≤ M)
    {t_S : ℝ} (ht : 0 < t_S) (htM : t_S * M < 1) (b : HilbertBasis ι ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {ev : ι → ℝ} {α₀ : ι} (hb_eig : ∀ α x, natSymHamiltonianOp B D (b α) x = ev α * (b α : ℕ → ℝ) x)
    (hb_zero : ∀ x, (b α₀ : ℕ → ℝ) x = natPhi0 B D x / Real.sqrt (∑' y, (natPhi0 B D y) ^ 2))
    (hphi0_sum : Summable fun y ↦ (natPhi0 B D y) ^ 2)
    (hev₀ : ev α₀ = 0) (hev_pos : ∀ α, α ≠ α₀ → 0 < ev α) :
    let L := natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z);
    let κ : ι → ℝ := fun α ↦ 1 - t_S * ev α; let φ₀ : ℕ → ℝ := fun x ↦ (b α₀ : ℕ → ℝ) x;
    (κ α₀ = 1 ∧ ∀ α, α ≠ α₀ → |κ α| < 1) ∧
    (∀ α x, natMarkovStep L (fun y ↦ φ₀ y * (b α : ℕ → ℝ) y) x =
      κ α * (φ₀ x * (b α : ℕ → ℝ) x)) ∧
    (∀ {p₀ : ℕ → ℝ}, Memℓp (fun y ↦ p₀ y / φ₀ y) 2 →
      let c : ι → ℝ := fun α ↦ ∑' y, (b α : ℕ → ℝ) y * (p₀ y / φ₀ y);
      (∀ ℓ x, (natMarkovStep L)^[ℓ] p₀ x = φ₀ x * ∑' α, c α * (κ α) ^ ℓ * (b α : ℕ → ℝ) x) ∧
      (∀ x, Tendsto (fun ℓ ↦ (natMarkovStep L)^[ℓ] p₀ x) atTop
        (𝓝 (c α₀ * natStationaryDist B D x))) ∧
      (IsNatProbDist p₀ → c α₀ = 1 ∧ (∀ ℓ, IsNatProbDist ((natMarkovStep L)^[ℓ] p₀)) ∧
        ∀ x, Tendsto (fun ℓ ↦ (natMarkovStep L)^[ℓ] p₀ x) atTop
          (𝓝 (natStationaryDist B D x)))) ∧
    (∀ ℓ x y, natMarkovKernelPow L ℓ x y =
      φ₀ x * (φ₀ y)⁻¹ * ∑' α, (κ α) ^ ℓ * (b α : ℕ → ℝ) x * (b α : ℕ → ℝ) y) ∧
    (∀ x y, Tendsto (fun ℓ ↦ natMarkovKernelPow L ℓ x y) atTop (𝓝 (natStationaryDist B D x))) := by
  intro L κ φ₀
  obtain ⟨hφ₀_pos, hφ₀_sq, hφ₀_eq, hφ₀_mul⟩ := ground_basis_props hBD φ₀ hb_zero hphi0_sum
  have hev_bound := eigenvalue_mem_Icc_of_hilbertBasis hBD hM b hb_eig
  have hκ_le_one : ∀ α, |κ α| ≤ 1 := fun α ↦ abs_le.mpr
    ⟨by have := mul_le_mul_of_nonneg_left (hev_bound α).2 ht.le; dsimp [κ]; linarith,
      by have := mul_nonneg ht.le (hev_bound α).1; dsimp [κ]; linarith⟩
  have hκ_strict : ∀ α, α ≠ α₀ → |κ α| < 1 := fun α hne ↦ abs_lt.mpr
    ⟨by have := mul_le_mul_of_nonneg_left (hev_bound α).2 ht.le; dsimp [κ]; linarith,
      by have := mul_pos ht (hev_pos α hne); dsimp [κ]; linarith⟩
  have hL_stoch := (hBD.isNatDiscreteBDRates_mul_of_le ht hM htM).isNatColStochastic
  have hL_eig : ∀ α x, natMarkovStep L (fun y ↦ φ₀ y * (b α : ℕ → ℝ) y) x =
      κ α * (φ₀ x * (b α : ℕ → ℝ) x) := fun α x ↦ by
    rw [funext (hφ₀_mul (b α)), hBD.natMarkovStep_natDiscreteBDKernel_natPhi0_mul,
      natSymHamiltonianOp_const_mul, hb_eig α x, hφ₀_mul (b α) x]; dsimp [κ]; ring
  refine ⟨⟨by simp [κ, hev₀], hκ_strict⟩, hL_eig, and_of_imp ?_ fun hivp ↦
    ⟨fun ℓ x y ↦ ?_, fun x y ↦ ?_⟩⟩
  · intro p₀ hp₀ c
    have hc_mem : Memℓp c 2 := memℓp_two_hilbertBasis_coeff b hp₀
    have hQℓ_mem : ∀ ℓ : ℕ, Memℓp (fun α ↦ c α * (κ α) ^ ℓ) 2 := fun ℓ ↦
      memℓp_two_mul_of_abs_le zero_le_one
        (fun α ↦ by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hκ_le_one α)) hc_mem
    have hiter : ∀ ℓ x,
        (natMarkovStep L)^[ℓ] p₀ x = φ₀ x * ∑' α, c α * (κ α) ^ ℓ * (b α : ℕ → ℝ) x := by
      intro ℓ; induction ℓ with
      | zero =>
        intro x; simp only [Function.iterate_zero_apply, pow_zero, mul_one]
        rw [(natJacobiHilbertBasis_hasSum_parseval b hp₀ x).tsum_eq]
        exact (mul_div_cancel₀ _ (hφ₀_pos x).ne').symm
      | succ k ih =>
        intro x; rw [Function.iterate_succ_apply']
        let qk : lp (fun _ : ι ↦ ℝ) 2 := ⟨fun α ↦ c α * (κ α) ^ k, hQℓ_mem k⟩
        rw [show (natMarkovStep L)^[k] p₀ = fun y ↦
            natPhi0 B D y * ((Real.sqrt (∑' z, (natPhi0 B D z) ^ 2))⁻¹ * (b.repr.symm qk) y) by
            ext y; rw [ih y, (hasSum_mul_hilbertBasis_repr_symm b qk y).tsum_eq,
              hφ₀_mul (b.repr.symm qk) y],
          hBD.natMarkovStep_natDiscreteBDKernel_natPhi0_mul, natSymHamiltonianOp_const_mul]
        have hs1 := (hasSum_mul_hilbertBasis_repr_symm b qk x).summable
        have hs2 : Summable (fun α ↦ (qk : ι → ℝ) α * ev α * (b α : ℕ → ℝ) x) := by
          have h2M : 0 ≤ 2 * M := by linarith [(hev_bound α₀).1, (hev_bound α₀).2]
          exact (hasSum_mul_hilbertBasis_repr_symm b ⟨_, memℓp_two_mul_of_abs_le h2M
            (fun α ↦ by rw [abs_of_nonneg (hev_bound α).1]; exact (hev_bound α).2)
            (hQℓ_mem k)⟩ x).summable
        have htsum_diff : (b.repr.symm qk : ℕ → ℝ) x -
            t_S * natSymHamiltonianOp B D (b.repr.symm qk) x =
            ∑' α, c α * (κ α) ^ (k + 1) * (b α : ℕ → ℝ) x := by
          rw [← (hasSum_mul_hilbertBasis_repr_symm b qk x).tsum_eq,
            natSymHamiltonianOp_repr_symm hBD hM b hb_eig qk x, ← tsum_mul_left,
            ← Summable.tsum_sub hs1 (hs2.mul_left t_S)]
          refine tsum_congr fun α ↦ ?_
          have hqk : (qk : ι → ℝ) α = c α * (κ α) ^ k := rfl
          rw [hqk]; dsimp [κ]; rw [pow_succ]; ring
        rw [← htsum_diff, hφ₀_eq x]; ring
    have hlim_gen : ∀ x, Tendsto (fun ℓ ↦ (natMarkovStep L)^[ℓ] p₀ x) atTop
        (𝓝 (c α₀ * natStationaryDist B D x)) := fun x ↦ by
      have hmul := (tendsto_tsum_hilbertBasis_ground b hc_mem (w := fun ℓ α ↦ (κ α) ^ ℓ)
        (fun ℓ ↦ by simp [κ, hev₀])
        (fun α hne ↦ tendsto_pow_atTop_nhds_zero_of_abs_lt_one (hκ_strict α hne))
        (Filter.Eventually.of_forall fun ℓ α ↦ by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hκ_le_one α)) x).const_mul (φ₀ x)
      rw [show φ₀ x * (c α₀ * (b α₀ : ℕ → ℝ) x) = c α₀ * natStationaryDist B D x by
        change φ₀ x * (c α₀ * φ₀ x) = _; rw [← hφ₀_sq x]; ring] at hmul
      rwa [show (fun ℓ ↦ (natMarkovStep L)^[ℓ] p₀ x) =
        fun ℓ ↦ φ₀ x * ∑' α, c α * (κ α) ^ ℓ * (b α : ℕ → ℝ) x from funext fun ℓ ↦ hiter ℓ x]
    refine ⟨hiter, hlim_gen, fun hp₀_prob ↦ ?_⟩
    have hc0 : c α₀ = 1 := by
      dsimp [c]; rw [show (fun y ↦ (b α₀ : ℕ → ℝ) y * (p₀ y / φ₀ y)) = p₀ from
        funext fun y ↦ mul_div_cancel₀ (p₀ y) (hφ₀_pos y).ne', hp₀_prob.tsum_eq_one]
    exact ⟨hc0, fun ℓ ↦ hL_stoch.isNatProbDist_iterate_natMarkovStep ℓ hp₀_prob,
      fun x ↦ by simpa [hc0] using hlim_gen x⟩
  · rw [← hL_stoch.natMarkovStep_iterate_ite_one ℓ x y, (hivp (memℓp_two_ite_div φ₀ y)).1 ℓ x]
    rw [show (∑' α, (∑' z, (b α : ℕ → ℝ) z *
        ((if z = y then (1 : ℝ) else 0) / φ₀ z)) * (κ α) ^ ℓ * (b α : ℕ → ℝ) x) =
        (φ₀ y)⁻¹ * ∑' α, (κ α) ^ ℓ * (b α : ℕ → ℝ) x * (b α : ℕ → ℝ) y by
      rw [← tsum_mul_left]; exact tsum_congr fun α ↦ by rw [tsum_mul_ite_div]; ring]; ring
  · have hlim := ((hivp (memℓp_two_ite_div φ₀ y)).2.2 (isNatProbDist_ite y)).2.2 x
    rwa [show (fun ℓ ↦ natMarkovKernelPow L ℓ x y) =
      fun ℓ ↦ (natMarkovStep L)^[ℓ] (fun z ↦ if z = y then (1 : ℝ) else 0) x from
        funext fun ℓ ↦ (hL_stoch.natMarkovStep_iterate_ite_one ℓ x y).symm]

/-- General `ι`-indexed continuous-time birth-and-death initial value problem, nonnegativity via
Trotter time-discretization, `c α₀ = 1` and probability conservation for initial probability
distributions, continuous-time transition probability kernel, and convergence as `t → ∞` to
`natStationaryDist`. -/
theorem natContBD_ivp_of_hilbertBasis (hBD : IsNatContBDRates B D) (hM : ∀ x, B x + D x ≤ M)
    (b : HilbertBasis ι ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) {ev : ι → ℝ} {α₀ : ι}
    (hb_eig : ∀ α x, natSymHamiltonianOp B D (b α) x = ev α * (b α : ℕ → ℝ) x)
    (hb_zero : ∀ x, (b α₀ : ℕ → ℝ) x = natPhi0 B D x / Real.sqrt (∑' y, (natPhi0 B D y) ^ 2))
    (hphi0_sum : Summable fun y ↦ (natPhi0 B D y) ^ 2)
    (hev₀ : ev α₀ = 0) (hev_pos : ∀ α, α ≠ α₀ → 0 < ev α) :
    let φ₀ : ℕ → ℝ := fun x ↦ (b α₀ : ℕ → ℝ) x;
    let K_ct : ℝ → ℕ → ℕ → ℝ := fun t x y ↦
      φ₀ x * (φ₀ y)⁻¹ * ∑' α, Real.exp (-ev α * t) * (b α : ℕ → ℝ) x * (b α : ℕ → ℝ) y;
    (∀ α x, natMarkovStep (natContBDKernel B D) (fun y ↦ φ₀ y * (b α : ℕ → ℝ) y) x =
      -ev α * (φ₀ x * (b α : ℕ → ℝ) x)) ∧
    (∀ {p₀ : ℕ → ℝ}, Memℓp (fun y ↦ p₀ y / φ₀ y) 2 →
      let c : ι → ℝ := fun α ↦ ∑' y, (b α : ℕ → ℝ) y * (p₀ y / φ₀ y);
      let P_ct : ℝ → ℕ → ℝ := fun t x ↦
        φ₀ x * ∑' α, c α * Real.exp (-ev α * t) * (b α : ℕ → ℝ) x;
      (∀ x, P_ct 0 x = p₀ x) ∧
      (∀ t ≥ 0, ∀ x, HasDerivAt (fun s ↦ P_ct s x)
        (natMarkovStep (natContBDKernel B D) (P_ct t) x) t) ∧
      (∀ t ≥ 0, HasSum (P_ct t) (c α₀)) ∧ ((∀ y, 0 ≤ p₀ y) → ∀ t ≥ 0, ∀ x, 0 ≤ P_ct t x) ∧
      (∀ x, Tendsto (fun t ↦ P_ct t x) atTop (𝓝 (c α₀ * natStationaryDist B D x))) ∧
      (IsNatProbDist p₀ → c α₀ = 1 ∧ (∀ t ≥ 0, IsNatProbDist (P_ct t)) ∧
        ∀ x, Tendsto (fun t ↦ P_ct t x) atTop (𝓝 (natStationaryDist B D x)))) ∧
    (∀ x y, K_ct 0 x y = if x = y then 1 else 0) ∧ (∀ t ≥ 0, IsNatColStochastic (K_ct t)) ∧
    (∀ t ≥ 0, ∀ x y, HasDerivAt (fun s ↦ K_ct s x y)
      (natMarkovStep (natContBDKernel B D) (fun z ↦ K_ct t z y) x) t) ∧
    (∀ x y, Tendsto (fun t ↦ K_ct t x y) atTop (𝓝 (natStationaryDist B D x))) := by
  intro φ₀ K_ct
  obtain ⟨hφ₀_pos, hφ₀_sq, hφ₀_eq, hφ₀_mul⟩ := ground_basis_props hBD φ₀ hb_zero hphi0_sum
  have hev_bound := eigenvalue_mem_Icc_of_hilbertBasis hBD hM b hb_eig
  have hLBD_eig : ∀ α x, natMarkovStep (natContBDKernel B D) (fun y ↦ φ₀ y * (b α : ℕ → ℝ) y) x =
      -ev α * (φ₀ x * (b α : ℕ → ℝ) x) := fun α x ↦ by
    rw [funext (hφ₀_mul (b α)), hBD.natMarkovStep_natContBDKernel_natPhi0_mul,
      natSymHamiltonianOp_const_mul, hb_eig α x, hφ₀_mul (b α) x]; ring
  let P_delta : ℝ → ℕ → ℕ → ℝ := fun t x y ↦
    φ₀ x * ∑' α, (∑' z, (b α : ℕ → ℝ) z * ((if z = y then (1 : ℝ) else 0) / φ₀ z)) *
      Real.exp (-ev α * t) * (b α : ℕ → ℝ) x
  have hK_eq : ∀ t x y, K_ct t x y = P_delta t x y := fun t x y ↦ by
    dsimp [K_ct, P_delta]
    rw [show (∑' α, (∑' z, (b α : ℕ → ℝ) z *
        ((if z = y then (1 : ℝ) else 0) / φ₀ z)) * Real.exp (-ev α * t) * (b α : ℕ → ℝ) x) =
        (φ₀ y)⁻¹ * ∑' α, Real.exp (-ev α * t) * (b α : ℕ → ℝ) x * (b α : ℕ → ℝ) y by
      rw [← tsum_mul_left]; exact tsum_congr fun α ↦ by rw [tsum_mul_ite_div]; ring]; ring
  refine ⟨hLBD_eig, and_of_imp ?_ fun hivp ↦ ⟨fun x y ↦ ?_, fun t ht ↦ ?_, fun t ht x y ↦ ?_,
    fun x y ↦ ?_⟩⟩
  · intro p₀ hp₀ c P_ct
    have hc_mem : Memℓp c 2 := memℓp_two_hilbertBasis_coeff b hp₀
    have hQt_mem : ∀ t ≥ 0, Memℓp (fun α ↦ c α * Real.exp (-ev α * t)) 2 := fun t ht ↦
      memℓp_two_mul_of_abs_le zero_le_one (fun α ↦ by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hev_bound α).1) ht)) hc_mem
    have hPct_repr : ∀ t (ht : 0 ≤ t) x, P_ct t x =
        φ₀ x * (b.repr.symm ⟨fun α ↦ c α * Real.exp (-ev α * t), hQt_mem t ht⟩ : ℕ → ℝ) x :=
      fun t ht x ↦ congrArg (φ₀ x * ·)
        (hasSum_mul_hilbertBasis_repr_symm b ⟨_, hQt_mem t ht⟩ x).tsum_eq
    have hinit : ∀ x, P_ct 0 x = p₀ x := fun x ↦ by
      dsimp [P_ct]; simp only [mul_zero, Real.exp_zero, mul_one]
      rw [(natJacobiHilbertBasis_hasSum_parseval b hp₀ x).tsum_eq]
      exact mul_div_cancel₀ _ (hφ₀_pos x).ne'
    have hode : ∀ t ≥ 0, ∀ x, HasDerivAt (fun s ↦ P_ct s x)
        (natMarkovStep (natContBDKernel B D) (P_ct t) x) t := fun t ht x ↦ by
      let u : ι → ℝ := fun α ↦ 2 * M * Real.exp (2 * M) * |c α * (b α : ℕ → ℝ) x|
      let g : ι → ℝ → ℝ := fun α s ↦ c α * Real.exp (-ev α * s) * (b α : ℕ → ℝ) x
      let g' : ι → ℝ → ℝ := fun α s ↦ c α * (-ev α * Real.exp (-ev α * s)) * (b α : ℕ → ℝ) x
      have hu : Summable u :=
        (summable_abs_mul_of_memℓp_two hc_mem (hilbertBasis_col_memℓp b x)).mul_left _
      have hg : ∀ α s, s ∈ Set.Ioi (-1 : ℝ) → HasDerivAt (g α) (g' α s) s := fun α s _ ↦
        (((hasDerivAt_id s).const_mul (-ev α)).exp.const_mul (c α)).mul_const
          ((b α : ℕ → ℝ) x) |>.congr_deriv (by simp only [id_eq]; ring)
      have hg' : ∀ α s, s ∈ Set.Ioi (-1 : ℝ) → ‖g' α s‖ ≤ u α := fun α s hs ↦ by
        have habs : |g' α s| = |ev α| * Real.exp (-ev α * s) * |c α * (b α : ℕ → ℝ) x| := by
          have hdef : g' α s = (-ev α) * Real.exp (-ev α * s) * (c α * (b α : ℕ → ℝ) x) := by
            change c α * (-ev α * Real.exp (-ev α * s)) * (b α : ℕ → ℝ) x = _; ring
          rw [hdef, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
        rw [Real.norm_eq_abs, habs]
        have hev_le : |ev α| ≤ 2 * M := by
          rw [abs_of_nonneg (hev_bound α).1]; exact (hev_bound α).2
        have hM0 : 0 ≤ M := (hBD.add_pos 0).le.trans (hM 0)
        have hexp_le : Real.exp (-ev α * s) ≤ Real.exp (2 * M) := Real.exp_le_exp.mpr
          (by have hs' : -1 < s := hs; nlinarith [(hev_bound α).1, (hev_bound α).2])
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hev_le hexp_le (Real.exp_pos _).le (by positivity)) (abs_nonneg _)
      have hg0 : Summable (fun α ↦ g α 0) := by
        simpa [g] using (hasSum_mul_hilbertBasis_repr_symm b ⟨c, hc_mem⟩ x).summable
      convert (hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi hg hg'
        (Set.mem_Ioi.mpr (by norm_num)) hg0 (Set.mem_Ioi.mpr (by linarith))).const_mul (φ₀ x)
        using 1
      let qt : lp (fun _ : ι ↦ ℝ) 2 := ⟨fun α ↦ c α * Real.exp (-ev α * t), hQt_mem t ht⟩
      rw [show P_ct t = fun y ↦
          natPhi0 B D y * ((Real.sqrt (∑' z, (natPhi0 B D z) ^ 2))⁻¹ * (b.repr.symm qt) y) by
          ext y; rw [hPct_repr t ht y, hφ₀_mul (b.repr.symm qt) y],
        hBD.natMarkovStep_natContBDKernel_natPhi0_mul, natSymHamiltonianOp_const_mul,
        natSymHamiltonianOp_repr_symm hBD hM b hb_eig qt x,
        show (∑' α, g' α t) = -(∑' α, (qt : ι → ℝ) α * ev α * (b α : ℕ → ℝ) x) by
          rw [← tsum_neg]; refine tsum_congr fun α ↦ ?_
          have hqt : (qt : ι → ℝ) α = c α * Real.exp (-ev α * t) := rfl
          change c α * (-ev α * Real.exp (-ev α * t)) * (b α : ℕ → ℝ) x = _; rw [hqt]; ring,
        hφ₀_eq x]; ring
    have hmass : ∀ t ≥ 0, HasSum (P_ct t) (c α₀) := fun t ht ↦ by
      let qt : lp (fun _ : ι ↦ ℝ) 2 := ⟨fun α ↦ c α * Real.exp (-ev α * t), hQt_mem t ht⟩
      let Q := b.repr.symm qt
      have hinner := lp.hasSum_inner (𝕜 := ℝ) (b α₀) Q
      have hqt0 : (qt : ι → ℝ) α₀ = c α₀ * Real.exp (-ev α₀ * t) := rfl
      rwa [show (fun x ↦ inner ℝ ((b α₀ : ℕ → ℝ) x) ((Q : ℕ → ℝ) x)) = P_ct t by
          ext x; rw [hPct_repr t ht x]; exact mul_comm _ _,
        show inner ℝ (b α₀) Q = c α₀ by
          rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply, hqt0, hev₀]; simp]
        at hinner
    have hnonneg : (∀ y, 0 ≤ p₀ y) → ∀ t ≥ 0, ∀ x, 0 ≤ P_ct t x := fun hp₀_nn t ht x ↦ by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · rw [hinit x]; exact hp₀_nn x
      · have hM_pos : 0 < M := lt_of_lt_of_le (hBD.add_pos 0) (hM 0)
        have hcast : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
        let seq : ℕ → ℝ := fun m ↦
          φ₀ x * ∑' α, c α * (1 + (-ev α * t) / (m : ℝ)) ^ m * (b α : ℕ → ℝ) x
        have hev_nn : ∀ᶠ m : ℕ in atTop, 0 ≤ seq m := by
          refine (hcast.eventually_gt_atTop (t * M)).mono fun m hm ↦ ?_
          have hm_pos : (0 : ℝ) < m := lt_trans (mul_pos ht_pos hM_pos) hm
          have htS_pos : 0 < t / (m : ℝ) := div_pos ht_pos hm_pos
          have htSM : (t / (m : ℝ)) * M < 1 := by rwa [div_mul_eq_mul_div, div_lt_one hm_pos]
          let Lm := natDiscreteBDKernel (fun z ↦ (t / (m : ℝ)) * B z)
            (fun z ↦ (t / (m : ℝ)) * D z)
          have hLm_stoch := (hBD.isNatDiscreteBDRates_mul_of_le htS_pos hM htSM).isNatColStochastic
          have hiter_nn : ∀ k y, 0 ≤ (natMarkovStep Lm)^[k] p₀ y := fun k ↦ by
            induction k with
            | zero => exact hp₀_nn
            | succ r ihr =>
              intro y; rw [Function.iterate_succ_apply']; exact hLm_stoch.natMarkovStep_nonneg ihr y
          have hdisc := (natDiscreteBD_ivp_of_hilbertBasis hBD hM htS_pos htSM b hb_eig hb_zero
            hphi0_sum hev₀ hev_pos).2.2.1 hp₀ |>.1 m x
          rw [show seq m = (natMarkovStep Lm)^[m] p₀ x by
            rw [hdisc]; dsimp [seq]; congr 1; exact tsum_congr fun α ↦ by congr 2; ring]
          exact hiter_nn m x
        have hseq_lim : Tendsto seq atTop (𝓝 (P_ct t x)) :=
          (tendsto_tsum_hilbertBasis_of_le_one b hc_mem
            (w := fun (m : ℕ) α ↦ (1 + (-ev α * t) / (m : ℝ)) ^ m)
            (fun α ↦ Real.tendsto_one_add_div_pow_exp (-ev α * t))
            ((hcast.eventually_gt_atTop (t * M)).mono fun m hm α ↦ by
              have hm_pos : (0 : ℝ) < m := lt_trans (mul_pos ht_pos hM_pos) hm
              have hdiv_le : ev α * t / (m : ℝ) ≤ 2 :=
                (div_le_iff₀ hm_pos).mpr (by nlinarith [(hev_bound α).2])
              have hdiv_nn : 0 ≤ ev α * t / (m : ℝ) :=
                div_nonneg (mul_nonneg (hev_bound α).1 ht_pos.le) hm_pos.le
              rw [abs_pow]; refine pow_le_one₀ (abs_nonneg _) ?_
              rw [neg_mul, neg_div, ← sub_eq_add_neg, abs_le]; exact ⟨by linarith, by linarith⟩)
            x).const_mul (φ₀ x)
        exact ge_of_tendsto hseq_lim hev_nn
    have hlim_gen : ∀ x, Tendsto (fun t ↦ P_ct t x) atTop
        (𝓝 (c α₀ * natStationaryDist B D x)) := fun x ↦ by
      have hmul := (tendsto_tsum_hilbertBasis_ground b hc_mem (w := fun t α ↦ Real.exp (-ev α * t))
        (fun t ↦ by simp [hev₀])
        (fun α hne ↦ Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (hev_pos α hne)) tendsto_id))
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht α ↦ by
          rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hev_bound α).1) ht))
        x).const_mul (φ₀ x)
      rwa [show φ₀ x * (c α₀ * (b α₀ : ℕ → ℝ) x) = c α₀ * natStationaryDist B D x by
        change φ₀ x * (c α₀ * φ₀ x) = _; rw [← hφ₀_sq x]; ring] at hmul
    refine ⟨hinit, hode, hmass, hnonneg, hlim_gen, fun hp₀_prob ↦ ?_⟩
    have hc0 : c α₀ = 1 := by
      dsimp [c]
      rw [show (fun y ↦ (b α₀ : ℕ → ℝ) y * (p₀ y / φ₀ y)) = p₀ from
        funext fun y ↦ mul_div_cancel₀ (p₀ y) (hφ₀_pos y).ne', hp₀_prob.tsum_eq_one]
    exact ⟨hc0, fun t ht ↦ isNatProbDist_iff.mpr ⟨hnonneg hp₀_prob.nonneg t ht, hc0 ▸ hmass t ht⟩,
      fun x ↦ by simpa [hc0] using hlim_gen x⟩
  · rw [hK_eq 0 x y]; exact (hivp (memℓp_two_ite_div φ₀ y)).1 x
  · refine isNatColStochastic_iff_forall_isNatProbDist.mpr fun y ↦ ?_
    simpa only [funext fun x ↦ hK_eq t x y] using
      ((hivp (memℓp_two_ite_div φ₀ y)).2.2.2.2.2 (isNatProbDist_ite y)).2.1 t ht
  · simpa only [funext fun s ↦ hK_eq s x y, funext fun z ↦ hK_eq t z y] using
      (hivp (memℓp_two_ite_div φ₀ y)).2.1 t ht x
  · simpa only [funext fun t ↦ hK_eq t x y] using
      ((hivp (memℓp_two_ite_div φ₀ y)).2.2.2.2.2 (isNatProbDist_ite y)).2.2 x

/-- Unconditional continuous-time birth-and-death initial value problem and convergence to
`natStationaryDist` for any finitely supported initial probability distribution `p₀` on `ℕ`. -/
theorem natContBD_ivp_of_support_finite (hBD : IsNatContBDRates B D) (hM : ∀ x, B x + D x ≤ M)
    (b : HilbertBasis ι ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) {ev : ι → ℝ} {α₀ : ι}
    (hb_eig : ∀ α x, natSymHamiltonianOp B D (b α) x = ev α * (b α : ℕ → ℝ) x)
    (hb_zero : ∀ x, (b α₀ : ℕ → ℝ) x = natPhi0 B D x / Real.sqrt (∑' y, (natPhi0 B D y) ^ 2))
    (hphi0_sum : Summable fun y ↦ (natPhi0 B D y) ^ 2) (hev₀ : ev α₀ = 0)
    (hev_pos : ∀ α, α ≠ α₀ → 0 < ev α) {p₀ : ℕ → ℝ} (hp₀_prob : IsNatProbDist p₀)
    (hp₀_fin : (Function.support p₀).Finite) :
    let φ₀ : ℕ → ℝ := fun x ↦ (b α₀ : ℕ → ℝ) x;
    let c : ι → ℝ := fun α ↦ ∑' y, (b α : ℕ → ℝ) y * (p₀ y / φ₀ y);
    let P_ct : ℝ → ℕ → ℝ := fun t x ↦ φ₀ x * ∑' α, c α * Real.exp (-ev α * t) * (b α : ℕ → ℝ) x;
    c α₀ = 1 ∧ (∀ x, P_ct 0 x = p₀ x) ∧
      (∀ t ≥ 0, ∀ x, HasDerivAt (fun s ↦ P_ct s x)
        (natMarkovStep (natContBDKernel B D) (P_ct t) x) t) ∧
      (∀ t ≥ 0, IsNatProbDist (P_ct t)) ∧
      (∀ x, Tendsto (fun t ↦ P_ct t x) atTop (𝓝 (natStationaryDist B D x))) := by
  obtain ⟨hinit, hode, _, _, _, hprob⟩ :=
    (natContBD_ivp_of_hilbertBasis hBD hM b hb_eig hb_zero hphi0_sum hev₀ hev_pos).2.1
      (memℓp_two_div_of_support_finite hp₀_fin)
  exact ⟨(hprob hp₀_prob).1, hinit, hode, (hprob hp₀_prob).2.1, (hprob hp₀_prob).2.2⟩

/-- Unconditional discrete-time birth-and-death initial value problem and convergence to
`natStationaryDist` for any finitely supported initial probability distribution `p₀` on `ℕ`. -/
theorem natDiscreteBD_ivp_of_support_finite (hBD : IsNatContBDRates B D) (hM : ∀ x, B x + D x ≤ M)
    {t_S : ℝ} (ht : 0 < t_S) (htM : t_S * M < 1) (b : HilbertBasis ι ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {ev : ι → ℝ} {α₀ : ι} (hb_eig : ∀ α x, natSymHamiltonianOp B D (b α) x = ev α * (b α : ℕ → ℝ) x)
    (hb_zero : ∀ x, (b α₀ : ℕ → ℝ) x = natPhi0 B D x / Real.sqrt (∑' y, (natPhi0 B D y) ^ 2))
    (hphi0_sum : Summable fun y ↦ (natPhi0 B D y) ^ 2) (hev₀ : ev α₀ = 0)
    (hev_pos : ∀ α, α ≠ α₀ → 0 < ev α) {p₀ : ℕ → ℝ} (hp₀_prob : IsNatProbDist p₀)
    (hp₀_fin : (Function.support p₀).Finite) :
    let L := natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z);
    let κ : ι → ℝ := fun α ↦ 1 - t_S * ev α; let φ₀ : ℕ → ℝ := fun x ↦ (b α₀ : ℕ → ℝ) x;
    let c : ι → ℝ := fun α ↦ ∑' y, (b α : ℕ → ℝ) y * (p₀ y / φ₀ y);
    c α₀ = 1 ∧
      (∀ ℓ x, (natMarkovStep L)^[ℓ] p₀ x = φ₀ x * ∑' α, c α * (κ α) ^ ℓ * (b α : ℕ → ℝ) x) ∧
      (∀ ℓ, IsNatProbDist ((natMarkovStep L)^[ℓ] p₀)) ∧
      (∀ x, Tendsto (fun ℓ ↦ (natMarkovStep L)^[ℓ] p₀ x) atTop (𝓝 (natStationaryDist B D x))) := by
  obtain ⟨hiter, _, hprob⟩ :=
    (natDiscreteBD_ivp_of_hilbertBasis hBD hM ht htM b hb_eig hb_zero hphi0_sum hev₀ hev_pos).2.2.1
      (memℓp_two_div_of_support_finite hp₀_fin)
  exact ⟨(hprob hp₀_prob).1, hiter, (hprob hp₀_prob).2.1, (hprob hp₀_prob).2.2⟩

/-- Spectral representations of `natSymHamiltonianEntry`, `natContBDKernel`, and
`natDiscreteBDKernel` for any `HilbertBasis` of eigenfunctions of `natSymHamiltonianOp B D`. -/
theorem natBD_spectral_representations (hBD : IsNatContBDRates B D) (hM : ∀ x, B x + D x ≤ M)
    (b : HilbertBasis ι ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) {ev : ι → ℝ} {α₀ : ι}
    (hb_eig : ∀ α x, natSymHamiltonianOp B D (b α) x = ev α * (b α : ℕ → ℝ) x)
    (hb_zero : ∀ x, (b α₀ : ℕ → ℝ) x = natPhi0 B D x / Real.sqrt (∑' y, (natPhi0 B D y) ^ 2))
    (hphi0_sum : Summable fun y ↦ (natPhi0 B D y) ^ 2) (t_S : ℝ) (x y : ℕ) :
    let φ₀ : ℕ → ℝ := fun z ↦ (b α₀ : ℕ → ℝ) z; let κ : ι → ℝ := fun α ↦ 1 - t_S * ev α;
    HasSum (fun α ↦ ev α * (b α : ℕ → ℝ) x * (b α : ℕ → ℝ) y) (natSymHamiltonianEntry B D x y) ∧
    HasSum (fun α ↦ -φ₀ x * ev α * (b α : ℕ → ℝ) x * (b α : ℕ → ℝ) y * (φ₀ y)⁻¹)
      (natContBDKernel B D x y) ∧
    HasSum (fun α ↦ φ₀ x * κ α * (b α : ℕ → ℝ) x * (b α : ℕ → ℝ) y * (φ₀ y)⁻¹)
      (natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z) x y) := by
  intro φ₀ κ
  obtain ⟨hφ₀_pos, _, _, _⟩ := ground_basis_props hBD φ₀ hb_zero hphi0_sum
  have hZ : 0 < ∑' z, (natPhi0 B D z) ^ 2 := hBD.tsum_natPhi0_sq_pos hphi0_sum
  have hH := natJacobiHilbertBasis_hasSum_symHamiltonianEntry hBD hM b hb_eig x y
  have hL_BD : HasSum (fun α ↦ -φ₀ x * ev α * (b α : ℕ → ℝ) x * (b α : ℕ → ℝ) y * (φ₀ y)⁻¹)
      (natContBDKernel B D x y) := by
    have hsmul := (hH.mul_left (-φ₀ x)).mul_right (φ₀ y)⁻¹
    rw [show -φ₀ x * natSymHamiltonianEntry B D x y * (φ₀ y)⁻¹ = natContBDKernel B D x y by
      dsimp [φ₀]; rw [hb_zero x, hb_zero y, hBD.natContBDKernel_eq_neg_natPhi0_mul x y]
      field_simp [(Real.sqrt_pos.mpr hZ).ne', hBD.natPhi0_ne_zero y]] at hsmul
    convert hsmul using 1; ext α; ring
  have hid_scaled : HasSum (fun α ↦ φ₀ x * (b α : ℕ → ℝ) x * (b α : ℕ → ℝ) y * (φ₀ y)⁻¹)
      (if x = y then 1 else 0) := by
    have hsmul := ((natJacobiHilbertBasis_hasSum_mul b x y).mul_left (φ₀ x)).mul_right (φ₀ y)⁻¹
    rw [show φ₀ x * (if x = y then (1 : ℝ) else 0) * (φ₀ y)⁻¹ = if x = y then 1 else 0 by
      rcases eq_or_ne x y with rfl | hne
      · simp only [↓reduceIte, mul_one]; exact mul_inv_cancel₀ (hφ₀_pos x).ne'
      · simp [hne]] at hsmul
    convert hsmul using 1; ext α; ring
  refine ⟨hH, hL_BD, ?_⟩
  rw [natDiscreteBDKernel_mul_eq]
  convert hid_scaled.add (hL_BD.mul_left t_S) using 1; ext α; dsimp [κ]; ring

private lemma singleComponent_hilbertBasis_setup (hBD : IsNatContBDRates B D)
    (hM : ∀ x, B x + D x ≤ M) {P : ℕ → ℕ → ℝ} {E d : ℕ → ℝ} (hP_zero : ∀ x, P 0 x = 1)
    (hP_eval0 : ∀ n, P n 0 = 1) (hP_eig : ∀ n x, natDiffOp B D (P n) x = E n * P n x)
    (hd_pos : ∀ n, 0 < d n) (hd_sum : HasSum (fun n ↦ (d n) ^ 2) 1)
    (hφ_mem : ∀ n, Memℓp (fun x ↦ d n * natPhi0 B D x * P n x) 2)
    (hφ_norm : ∀ n, ∑' x, (d n * natPhi0 B D x * P n x) ^ 2 = 1) (hE_inj : Function.Injective E) :
    ∃ (b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)),
      (∀ n, (b n : ℕ → ℝ) = fun x ↦ d n * natPhi0 B D x * P n x) ∧
      (∀ n x, natSymHamiltonianOp B D (b n) x = E n * (b n : ℕ → ℝ) x) ∧
      (Summable fun y ↦ (natPhi0 B D y) ^ 2) ∧ d 0 = 1 / Real.sqrt (∑' y, (natPhi0 B D y) ^ 2) ∧
      (∀ x, (b 0 : ℕ → ℝ) x = natPhi0 B D x / Real.sqrt (∑' y, (natPhi0 B D y) ^ 2)) := by
  let φ : ℕ → ℕ → ℝ := fun n x ↦ d n * natPhi0 B D x * P n x
  have hφ_eig : ∀ n x, natSymHamiltonianOp B D (φ n) x = E n * φ n x := fun n x ↦ by
    rw [show φ n = fun y ↦ d n * (natPhi0 B D y * P n y) from funext fun y ↦ by dsimp [φ]; ring,
      natSymHamiltonianOp_const_mul, hBD.natSymHamiltonianOp_natPhi0_mul, hP_eig n x]; ring
  have hφ_ortho : ∀ m n, m ≠ n → ∑' x, φ m x * φ n x = 0 := fun m n hne ↦
    hBD.tsum_mul_eq_zero_of_natSymHamiltonianOp_eq hM (hφ_mem m) (hφ_mem n)
      (hφ_eig m) (hφ_eig n) fun hE ↦ hne (hE_inj hE)
  have hφ_zero_sq : (fun n ↦ (φ n 0) ^ 2) = fun n ↦ (d n) ^ 2 := funext fun n ↦ by
    simp [φ, hP_eval0 n]
  let b := natJacobiHilbertBasis hBD hM hφ_mem hφ_norm hφ_ortho hφ_eig (hφ_zero_sq ▸ hd_sum)
  have hb_apply : ∀ n, (b n : ℕ → ℝ) = φ n := fun n ↦
    natJacobiHilbertBasis_apply hBD hM hφ_mem hφ_norm hφ_ortho hφ_eig (hφ_zero_sq ▸ hd_sum) n
  have hphi0_sum : Summable fun y ↦ (natPhi0 B D y) ^ 2 := by
    rw [show (fun y ↦ (natPhi0 B D y) ^ 2) =
      fun y ↦ ((d 0) ^ 2)⁻¹ * (d 0 * natPhi0 B D y * P 0 y) ^ 2 by
        ext y; rw [hP_zero y]; field_simp [(hd_pos 0).ne']]
    exact (memℓp_two_iff_summable_sq.mp (hφ_mem 0)).mul_left _
  have hd0_eq : d 0 = 1 / Real.sqrt (∑' y, (natPhi0 B D y) ^ 2) := by
    have hn0 := hφ_norm 0
    rw [show (fun x ↦ (d 0 * natPhi0 B D x * P 0 x) ^ 2) =
      fun x ↦ (d 0) ^ 2 * (natPhi0 B D x) ^ 2 by ext x; rw [hP_zero x]; ring, tsum_mul_left] at hn0
    have hZ : 0 < ∑' y, (natPhi0 B D y) ^ 2 := hBD.tsum_natPhi0_sq_pos hphi0_sum
    exact eq_one_div_of_mul_eq_one_left
      ((sq_eq_sq₀ (mul_nonneg (hd_pos 0).le (Real.sqrt_nonneg _)) zero_le_one).mp
        (by rw [mul_pow, Real.sq_sqrt hZ.le, hn0]; norm_num))
  refine ⟨b, hb_apply, fun n x ↦ by rw [hb_apply n]; exact hφ_eig n x, hphi0_sum, hd0_eq,
    fun x ↦ ?_⟩
  rw [hb_apply 0]; dsimp [φ]; rw [hP_zero x, hd0_eq, one_div, mul_one, inv_mul_eq_div]

/-- Single-component spectral representations of `natSymHamiltonianEntry`, `natContBDKernel`, and
`natDiscreteBDKernel` on `ℕ`, in both `\hat\phi_n` and `natStationaryDist * (d n ^ 2 / d 0 ^ 2) *
P n x * P n y` forms. -/
theorem natBD_singleComponent_spectral_representations (hBD : IsNatContBDRates B D)
    (hM : ∀ x, B x + D x ≤ M) {P : ℕ → ℕ → ℝ} {E d : ℕ → ℝ} (hP_zero : ∀ x, P 0 x = 1)
    (hP_eval0 : ∀ n, P n 0 = 1) (hP_eig : ∀ n x, natDiffOp B D (P n) x = E n * P n x)
    (hd_pos : ∀ n, 0 < d n) (hd_sum : HasSum (fun n ↦ (d n) ^ 2) 1)
    (hφ_mem : ∀ n, Memℓp (fun x ↦ d n * natPhi0 B D x * P n x) 2)
    (hφ_norm : ∀ n, ∑' x, (d n * natPhi0 B D x * P n x) ^ 2 = 1)
    (hE_inj : Function.Injective E) (t_S : ℝ) (x y : ℕ) :
    let φ : ℕ → ℕ → ℝ := fun n z ↦ d n * natPhi0 B D z * P n z;
    let κ : ℕ → ℝ := fun n ↦ 1 - t_S * E n;
    HasSum (fun n ↦ E n * φ n x * φ n y) (natSymHamiltonianEntry B D x y) ∧
    HasSum (fun n ↦ -φ 0 x * E n * φ n x * φ n y * (φ 0 y)⁻¹) (natContBDKernel B D x y) ∧
    HasSum (fun n ↦ -natStationaryDist B D x * E n * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y)
      (natContBDKernel B D x y) ∧
    HasSum (fun n ↦ φ 0 x * κ n * φ n x * φ n y * (φ 0 y)⁻¹)
      (natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z) x y) ∧
    HasSum (fun n ↦ natStationaryDist B D x * κ n * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y)
      (natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z) x y) := by
  intro φ κ
  obtain ⟨b, hb_apply, hb_eig, hphi0_sum, hd0_eq, hb_zero⟩ :=
    singleComponent_hilbertBasis_setup hBD hM hP_zero hP_eval0 hP_eig hd_pos hd_sum
      hφ_mem hφ_norm hE_inj
  obtain ⟨hH, hL_BD, hL⟩ :=
    natBD_spectral_representations hBD hM b hb_eig hb_zero hphi0_sum t_S x y
  have hZ : 0 < ∑' z, (natPhi0 B D z) ^ 2 := hBD.tsum_natPhi0_sq_pos hphi0_sum
  have hstat : natStationaryDist B D x = (d 0) ^ 2 * (natPhi0 B D x) ^ 2 := by
    rw [natStationaryDist_apply, hd0_eq, div_pow, one_pow, Real.sq_sqrt hZ.le, one_div_mul_eq_div]
  have hterm : ∀ n, φ 0 x * φ n x * φ n y * (φ 0 y)⁻¹ =
      natStationaryDist B D x * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y := fun n ↦ by
    dsimp [φ]; rw [hP_zero x, hP_zero y, mul_one, mul_one, hstat]
    field_simp [(hd_pos 0).ne', hBD.natPhi0_ne_zero y]
  have hL_BD' : HasSum (fun n ↦ -φ 0 x * E n * φ n x * φ n y * (φ 0 y)⁻¹)
      (natContBDKernel B D x y) := by simpa only [hb_apply] using hL_BD
  have hL' : HasSum (fun n ↦ φ 0 x * κ n * φ n x * φ n y * (φ 0 y)⁻¹)
      (natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z) x y) := by
    simpa only [hb_apply] using hL
  refine ⟨by simpa only [hb_apply] using hH, hL_BD', ?_, hL', ?_⟩
  · convert hL_BD' using 1; ext n; linear_combination -E n * (hterm n).symm
  · convert hL' using 1; ext n; linear_combination κ n * (hterm n).symm

/-- **Single-Component Continuous-Time Birth-and-Death Solution**: establishes the continuous-time
initial value problem, `c 0 = 1` and probability conservation for initial probability laws,
transition probability kernel, and convergence as `t → ∞` to `natStationaryDist B D x`. -/
theorem natContBD_singleComponent_ivp (hBD : IsNatContBDRates B D) (hM : ∀ x, B x + D x ≤ M)
    {P : ℕ → ℕ → ℝ} {E d : ℕ → ℝ} (hP_zero : ∀ x, P 0 x = 1) (hP_eval0 : ∀ n, P n 0 = 1)
    (hP_eig : ∀ n x, natDiffOp B D (P n) x = E n * P n x) (hd_pos : ∀ n, 0 < d n)
    (hd_sum : HasSum (fun n ↦ (d n) ^ 2) 1)
    (hφ_mem : ∀ n, Memℓp (fun x ↦ d n * natPhi0 B D x * P n x) 2)
    (hφ_norm : ∀ n, ∑' x, (d n * natPhi0 B D x * P n x) ^ 2 = 1)
    (hE_zero : E 0 = 0) (hE_pos : ∀ n, 1 ≤ n → 0 < E n) (hE_inj : Function.Injective E) :
    let φ : ℕ → ℕ → ℝ := fun n x ↦ d n * natPhi0 B D x * P n x;
    let K_ct : ℝ → ℕ → ℕ → ℝ := fun t x y ↦
      φ 0 x * (φ 0 y)⁻¹ * ∑' n, Real.exp (-E n * t) * φ n x * φ n y;
    (∀ n x, natMarkovStep (natContBDKernel B D) (fun y ↦ φ 0 y * φ n y) x =
      -E n * (φ 0 x * φ n x)) ∧
    (∀ {p₀ : ℕ → ℝ}, Memℓp (fun y ↦ p₀ y / φ 0 y) 2 →
      let c : ℕ → ℝ := fun n ↦ ∑' y, φ n y * (p₀ y / φ 0 y);
      let P_ct : ℝ → ℕ → ℝ := fun t x ↦ φ 0 x * ∑' n, c n * Real.exp (-E n * t) * φ n x;
      (∀ x, P_ct 0 x = p₀ x) ∧
      (∀ t ≥ 0, ∀ x, HasDerivAt (fun s ↦ P_ct s x)
        (natMarkovStep (natContBDKernel B D) (P_ct t) x) t) ∧
      (∀ t ≥ 0, HasSum (P_ct t) (c 0)) ∧ ((∀ y, 0 ≤ p₀ y) → ∀ t ≥ 0, ∀ x, 0 ≤ P_ct t x) ∧
      (∀ x, Tendsto (fun t ↦ P_ct t x) atTop (𝓝 (c 0 * natStationaryDist B D x))) ∧
      (IsNatProbDist p₀ → c 0 = 1 ∧ (∀ t ≥ 0, IsNatProbDist (P_ct t)) ∧
        ∀ x, Tendsto (fun t ↦ P_ct t x) atTop (𝓝 (natStationaryDist B D x)))) ∧
    (∀ x y, K_ct 0 x y = if x = y then 1 else 0) ∧ (∀ t ≥ 0, IsNatColStochastic (K_ct t)) ∧
    (∀ t ≥ 0, ∀ x y, HasDerivAt (fun s ↦ K_ct s x y)
      (natMarkovStep (natContBDKernel B D) (fun z ↦ K_ct t z y) x) t) ∧
    (∀ x y, Tendsto (fun t ↦ K_ct t x y) atTop (𝓝 (natStationaryDist B D x))) := by
  intro φ K_ct
  obtain ⟨b, hb_apply, hb_eig, hphi0_sum, _, hb_zero⟩ :=
    singleComponent_hilbertBasis_setup hBD hM hP_zero hP_eval0 hP_eig hd_pos hd_sum
      hφ_mem hφ_norm hE_inj
  obtain ⟨heig, hivp, hK0, hKstoch, hKode, hKlim⟩ :=
    natContBD_ivp_of_hilbertBasis hBD hM b hb_eig hb_zero hphi0_sum hE_zero
      (fun n hn ↦ hE_pos n (Nat.one_le_iff_ne_zero.mpr hn))
  refine ⟨by simpa only [hb_apply] using heig, fun hp₀ ↦ ?_, by simpa only [hb_apply] using hK0,
    by simpa only [hb_apply] using hKstoch, by simpa only [hb_apply] using hKode,
    by simpa only [hb_apply] using hKlim⟩
  simpa only [hb_apply] using hivp (by simpa only [hb_apply] using hp₀)

/-- **Single-Component Discrete-Time Birth-and-Death Solution**: establishes eigenvalue bounds
`|\kappa(n)| < 1` (`n ≥ 1`), the `ℓ`-step initial value problem, `c 0 = 1` and probability
conservation, the `ℓ`-step transition probability, and convergence as `ℓ → ∞` to
`natStationaryDist B D x`. -/
theorem natDiscreteBD_singleComponent_ivp (hBD : IsNatContBDRates B D) (hM : ∀ x, B x + D x ≤ M)
    {t_S : ℝ} (ht : 0 < t_S) (htM : t_S * M < 1) {P : ℕ → ℕ → ℝ} {E d : ℕ → ℝ}
    (hP_zero : ∀ x, P 0 x = 1) (hP_eval0 : ∀ n, P n 0 = 1)
    (hP_eig : ∀ n x, natDiffOp B D (P n) x = E n * P n x) (hd_pos : ∀ n, 0 < d n)
    (hd_sum : HasSum (fun n ↦ (d n) ^ 2) 1)
    (hφ_mem : ∀ n, Memℓp (fun x ↦ d n * natPhi0 B D x * P n x) 2)
    (hφ_norm : ∀ n, ∑' x, (d n * natPhi0 B D x * P n x) ^ 2 = 1)
    (hE_zero : E 0 = 0) (hE_pos : ∀ n, 1 ≤ n → 0 < E n) (hE_inj : Function.Injective E) :
    let L := natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z);
    let φ : ℕ → ℕ → ℝ := fun n x ↦ d n * natPhi0 B D x * P n x;
    let κ : ℕ → ℝ := fun n ↦ 1 - t_S * E n;
    (κ 0 = 1 ∧ ∀ n, 1 ≤ n → |κ n| < 1) ∧
    (∀ n x, natMarkovStep L (fun y ↦ φ 0 y * φ n y) x = κ n * (φ 0 x * φ n x)) ∧
    (∀ {p₀ : ℕ → ℝ}, Memℓp (fun y ↦ p₀ y / φ 0 y) 2 →
      let c : ℕ → ℝ := fun n ↦ ∑' y, φ n y * (p₀ y / φ 0 y);
      (∀ ℓ x, (natMarkovStep L)^[ℓ] p₀ x = φ 0 x * ∑' n, c n * (κ n) ^ ℓ * φ n x) ∧
      (∀ x, Tendsto (fun ℓ ↦ (natMarkovStep L)^[ℓ] p₀ x) atTop
        (𝓝 (c 0 * natStationaryDist B D x))) ∧
      (IsNatProbDist p₀ → c 0 = 1 ∧ (∀ ℓ, IsNatProbDist ((natMarkovStep L)^[ℓ] p₀)) ∧
        ∀ x, Tendsto (fun ℓ ↦ (natMarkovStep L)^[ℓ] p₀ x) atTop
          (𝓝 (natStationaryDist B D x)))) ∧
    (∀ ℓ x y, natMarkovKernelPow L ℓ x y =
      φ 0 x * (φ 0 y)⁻¹ * ∑' n, (κ n) ^ ℓ * φ n x * φ n y) ∧
    (∀ x y, Tendsto (fun ℓ ↦ natMarkovKernelPow L ℓ x y) atTop (𝓝 (natStationaryDist B D x))) := by
  intro L φ κ
  obtain ⟨b, hb_apply, hb_eig, hphi0_sum, _, hb_zero⟩ :=
    singleComponent_hilbertBasis_setup hBD hM hP_zero hP_eval0 hP_eig hd_pos hd_sum
      hφ_mem hφ_norm hE_inj
  obtain ⟨⟨hκ0, hκ_lt⟩, heig, hivp, hker, hlim⟩ :=
    natDiscreteBD_ivp_of_hilbertBasis hBD hM ht htM b hb_eig hb_zero hphi0_sum hE_zero
      (fun n hn ↦ hE_pos n (Nat.one_le_iff_ne_zero.mpr hn))
  refine ⟨⟨hκ0, fun n hn ↦ hκ_lt n (Nat.one_le_iff_ne_zero.mp hn)⟩,
    by simpa only [hb_apply] using heig, fun hp₀ ↦ ?_, by simpa only [hb_apply] using hker, hlim⟩
  simpa only [hb_apply] using hivp (by simpa only [hb_apply] using hp₀)

/-- **Semi-Infinite Three-Term Recurrence Norm-Ratio Theorem**: if `P : ℕ → ℕ → ℝ` (`P 0 x = 1`)
satisfies `\eta(x) P_n(x) = A_n (P_{n+1}(x) - P_n(x)) + C_n (P_{n-1}(x) - P_n(x))` with `A n ≠ 0`,
`x ↦ \phi_0(x) P_n(x) \in \ell^2(\mathbb N)`, and pairwise orthogonality of `\{\phi_0 P_n\}`, then
`A_n \|\phi_0 P_{n+1}\|^2 = C_{n+1} \|\phi_0 P_n\|^2` and
`\|\phi_0 P_n\|^2 = (\prod_{k < n} C_{k+1}/A_k) \|\phi_0\|^2`. -/
theorem tsum_sq_mul_eq_of_threeTermRecurrence {P : ℕ → ℕ → ℝ} {η φ₀ A C : ℕ → ℝ}
    (hP_zero : ∀ x, P 0 x = 1) (hA_ne : ∀ n, A n ≠ 0)
    (hrec : ∀ n x, η x * P n x = A n * (P (n + 1) x - P n x) + C n * (P (n - 1) x - P n x))
    (hmem : ∀ n, Memℓp (fun x ↦ φ₀ x * P n x) 2)
    (horth : ∀ m n, m ≠ n → (∑' x, (φ₀ x * P m x) * (φ₀ x * P n x)) = 0) :
    (∀ n, A n * (∑' x, (φ₀ x * P (n + 1) x) ^ 2) = C (n + 1) * (∑' x, (φ₀ x * P n x) ^ 2)) ∧
    (∀ n, ∑' x, (φ₀ x * P n x) ^ 2 =
      (∏ k ∈ Finset.range n, (C (k + 1) / A k)) * (∑' x, (φ₀ x) ^ 2)) := by
  let ψ : ℕ → ℕ → ℝ := fun n x ↦ φ₀ x * P n x
  have hsum_pair : ∀ a b, Summable (fun x ↦ ψ a x * ψ b x) := fun a b ↦
    summable_mul_of_memℓp_two (hmem a) (hmem b)
  have hlin : ∀ (a b : ℝ) (p r s u : ℕ), r ≠ s → u ≠ s →
      (∑' x, ((a * (ψ p x * ψ p x) - a * (ψ r x * ψ s x)) +
        (b * (ψ u x * ψ s x) - b * (ψ r x * ψ s x)))) = a * ∑' x, (ψ p x) ^ 2 :=
    fun a b p r s u hrs hus ↦ by
      have hs1 := ((hsum_pair p p).mul_left a).sub ((hsum_pair r s).mul_left a)
      have hs2 := ((hsum_pair u s).mul_left b).sub ((hsum_pair r s).mul_left b)
      rw [Summable.tsum_add hs1 hs2,
        Summable.tsum_sub ((hsum_pair p p).mul_left a) ((hsum_pair r s).mul_left a),
        Summable.tsum_sub ((hsum_pair u s).mul_left b) ((hsum_pair r s).mul_left b),
        tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left, horth r s hrs, horth u s hus,
        show (fun x ↦ ψ p x * ψ p x) = fun x ↦ (ψ p x) ^ 2 from funext fun x ↦ (sq _).symm]
      ring
  have hstep : ∀ n, A n * (∑' x, (ψ (n + 1) x) ^ 2) = C (n + 1) * (∑' x, (ψ n x) ^ 2) := fun n ↦ by
    have h1 : (∑' x, (η x * ψ n x) * ψ (n + 1) x) = A n * (∑' x, (ψ (n + 1) x) ^ 2) := by
      rw [show (fun x ↦ (η x * ψ n x) * ψ (n + 1) x) =
        fun x ↦ (A n * (ψ (n + 1) x * ψ (n + 1) x) - A n * (ψ n x * ψ (n + 1) x)) +
          (C n * (ψ (n - 1) x * ψ (n + 1) x) - C n * (ψ n x * ψ (n + 1) x)) by
          ext x; have hr := congrArg (fun z ↦ φ₀ x * z * ψ (n + 1) x) (hrec n x)
          dsimp [ψ] at hr ⊢; linear_combination hr]
      exact hlin (A n) (C n) (n + 1) n (n + 1) (n - 1) (by omega) (by omega)
    have h2 : (∑' x, (η x * ψ n x) * ψ (n + 1) x) = C (n + 1) * (∑' x, (ψ n x) ^ 2) := by
      rw [show (fun x ↦ (η x * ψ n x) * ψ (n + 1) x) =
        fun x ↦ (C (n + 1) * (ψ n x * ψ n x) - C (n + 1) * (ψ (n + 1) x * ψ n x)) +
          (A (n + 1) * (ψ (n + 2) x * ψ n x) - A (n + 1) * (ψ (n + 1) x * ψ n x)) by
          ext x; have hr := congrArg (fun z ↦ ψ n x * (φ₀ x * z)) (hrec (n + 1) x)
          simp only [Nat.add_sub_cancel] at hr; dsimp [ψ] at hr ⊢; linear_combination hr]
      exact hlin (C (n + 1)) (A (n + 1)) n (n + 1) n (n + 2) (by omega) (by omega)
    linarith
  refine ⟨hstep, fun n ↦ ?_⟩
  induction n with
  | zero => simp [hP_zero]
  | succ k ih =>
    rw [Finset.prod_range_succ,
      ← mul_div_cancel_left₀ (∑' x, (φ₀ x * P (k + 1) x) ^ 2) (hA_ne k), hstep k,
      mul_div_right_comm, ih]; ring

/-- Concrete intended-domain non-vacuity witness for semi-infinite continuous-time and
discrete-time birth-and-death rates (`B x = 1 / 4`, `D x = 1 / 2` for `x ≥ 1`, `t_S = 1`),
exhibiting admissible rates, bounded total rate `B x + D x ≤ 3 / 4`, exact ground state
`\phi_0(x) = (1 / \sqrt 2)^x`, stationary geometric law `\pi(x) = (1 / 2)^{x + 1}`, and
annihilation by `natUpperAOp`, `natSymHamiltonianOp`, and `natContBDKernel`. -/
theorem natContBDRates_geometric_witness :
    let B : ℕ → ℝ := fun _ ↦ 1 / 4; let D : ℕ → ℝ := fun x ↦ if x = 0 then 0 else 1 / 2;
    IsNatContBDRates B D ∧ (∀ x, B x + D x ≤ 3 / 4) ∧
      IsNatDiscreteBDRates (fun x ↦ 1 * B x) (fun x ↦ 1 * D x) ∧
      (∀ x, (natPhi0 B D x) ^ 2 = (1 / 2 : ℝ) ^ x) ∧ IsNatProbDist (natStationaryDist B D) ∧
      (∀ x, natStationaryDist B D x = (1 / 2 : ℝ) ^ (x + 1)) ∧
      (∀ x, natUpperAOp B D (natPhi0 B D) x = 0) ∧
      (∀ x, natSymHamiltonianOp B D (natPhi0 B D) x = 0) ∧
      (∀ x, natMarkovStep (natContBDKernel B D) (natStationaryDist B D) x = 0) := by
  intro B D
  have hBD : IsNatContBDRates B D := isNatContBDRates_iff.mpr
    ⟨by simp [D], fun _ ↦ by norm_num [B],
      fun x hx ↦ by norm_num [D, Nat.one_le_iff_ne_zero.mp hx]⟩
  have hM : ∀ x, B x + D x ≤ 3 / 4 := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hne <;> norm_num [B, D, *]
  have hphi_sq : ∀ x, (natPhi0 B D x) ^ 2 = (1 / 2 : ℝ) ^ x := fun x ↦ by
    rw [hBD.natPhi0_sq x, show (fun y ↦ B y / D (y + 1)) = fun _ ↦ (1 / 2 : ℝ) from
      funext fun y ↦ by norm_num [B, D], Finset.prod_const, Finset.card_range]
  have hsum_phi : Summable fun x ↦ (natPhi0 B D x) ^ 2 := by
    simp_rw [hphi_sq]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htsum_phi : ∑' x, (natPhi0 B D x) ^ 2 = 2 := by
    simp_rw [hphi_sq]; rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  exact ⟨hBD, hM, hBD.isNatDiscreteBDRates_mul_of_le zero_lt_one hM (by norm_num), hphi_sq,
    hBD.isNatProbDist_natStationaryDist hsum_phi,
    fun x ↦ by rw [natStationaryDist_apply, hphi_sq x, htsum_phi, pow_succ]; ring,
    hBD.natUpperAOp_natPhi0, hBD.natSymHamiltonianOp_natPhi0,
    hBD.natMarkovStep_natContBDKernel_natStationaryDist⟩

end Papers.arxiv_2106_03284
