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

public import Papers.arxiv_2106_03284.BirthDeathInfinite

import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Two-Component Semi-Infinite Birth-and-Death Spectral Theory

Formalization under standard Lean axioms of the general two-component spectral theory of Section 5
(`Explicit Examples II`) of Ryu Sasaki, *Exactly solvable discrete time birth and death processes*,
`arXiv:2106.03284v1` (`main.tex`, lines 1046–1244), on the
semi-infinite lattice `ℕ` (`ℤ_{≥ 0}`).

When a continuous-time birth-and-death generator `(B, D)` on `ℕ` is intertwined with a partner
generator `(B^{(-)}, D^{(-)})` via `B(x) D(x + 1) = α^2 B^{(-)}(x) D^{(-)}(x + 1)` and
`B(x) + D(x) + α (B^{(-)}(x) + D^{(-)}(x)) = β` (`α > 0`), the alternating partner ground state
`\phi_0^{(-)}(x) = (-1)^x \phi_0^{(B^{(-)}, D^{(-)})}(x)` transports `natDiffOp Bminus Dminus`
eigenfunctions `P^{(-)}_n` with eigenvalues `\mathcal E^{(-)}(n)` into second-component
eigenfunctions `\phi_n^{(-)}(x) = \phi_0^{(-)}(x) P^{(-)}_n(x)` of `natSymHamiltonianOp B D` with
eigenvalues `\mathcal E'(n) = \beta - \alpha \mathcal E^{(-)}(n)`. Together with `\{\hat\phi_n\}`,
the normalized partner family `\{\hat\phi_n^{(-)}\}` forms an orthonormal `HilbertBasis (ℕ ⊕ ℕ)` of
`ℓ²(ℕ)` whenever `\sum_n d_n^2 + \sum_n (d_n^{(-)})^2 = 1`.

## Main declarations

* `Papers.arxiv_2106_03284.natPhi0Minus`,
  `Papers.arxiv_2106_03284.IsNatContBDRates.neg_one_pow_mul_natPhi0Minus_pos`,
  `Papers.arxiv_2106_03284.natTwoComponent_rate_bounds`,
  `Papers.arxiv_2106_03284.natSymHamiltonianOp_intertwine`,
  `Papers.arxiv_2106_03284.natSymHamiltonianOp_intertwine_dual`,
  `Papers.arxiv_2106_03284.natSymHamiltonianOp_natPhi0Minus_mul`.
* `Papers.arxiv_2106_03284.natTwoComponent_orthogonality`,
  `Papers.arxiv_2106_03284.natTwoComponent_partner_eigenvalue_bounds`,
  `Papers.arxiv_2106_03284.natTwoComponentHilbertBasis`.
* `Papers.arxiv_2106_03284.natTwoComponent_contBD_ivp`,
  `Papers.arxiv_2106_03284.natTwoComponent_contBD_ivp_of_support_finite`,
  `Papers.arxiv_2106_03284.natTwoComponent_discreteBD_ivp`,
  `Papers.arxiv_2106_03284.natTwoComponent_discreteBD_ivp_of_support_finite`,
  `Papers.arxiv_2106_03284.natTwoComponent_spectral_representations`,
  `Papers.arxiv_2106_03284.natTwoComponent_minus_discreteBD_ivp`,
  `Papers.arxiv_2106_03284.natTwoComponent_minus_contBD_ivp`,
  `Papers.arxiv_2106_03284.natTwoComponent_intertwine_qCharlier_witness`.

## Source correspondence

`main.tex`, Section 5 (`\label{ex2}`, lines 1046–1244):
* `\label{qMsup}` (`lines 1083–1103`): `natPhi0Minus`,
  `IsNatContBDRates.neg_one_pow_mul_natPhi0Minus_pos`, `natSymHamiltonianOp_intertwine`,
  `natSymHamiltonianOp_intertwine_dual`, `natSymHamiltonianOp_natPhi0Minus_mul`.
* `\label{qM:orthorel0}`, `\label{qM:orthorel2}` (`lines 1104–1120`):
  `natTwoComponent_orthogonality`, `natTwoComponent_partner_eigenvalue_bounds`,
  `natTwoComponentHilbertBasis`.
* `\label{theo51}`, `\label{qMdualtranprob}`
  (`lines 1123–1147`): `natTwoComponent_contBD_ivp`,
  `natTwoComponent_contBD_ivp_of_support_finite`.
* `\label{theo52}`, `\label{DTqMdualtranprob}` (`lines 1152–1172`):
  `natTwoComponent_discreteBD_ivp`, `natTwoComponent_discreteBD_ivp_of_support_finite`.
* `\label{theoSpe2}`, `\label{Hspe2}` (`lines 1174–1205`):
  `natTwoComponent_spectral_representations`.
* `\label{theo53}`, `\label{DTqMdualtranprob-}`
  (`lines 1211–1243`): `natTwoComponent_minus_discreteBD_ivp`,
  `natTwoComponent_minus_contBD_ivp`.

## Formalization Notes

In `\label{theo51}` (`\eqref{cnqM}`), and `\label{theo53}` (`\eqref{cnqM-}`),
expanding a general initial distribution `p₀ : ℕ → ℝ` in the `ℓ²(ℕ)` eigenbasis requires the
Hilbert-space condition `Memℓp (fun y ↦ p₀ y / \hat\phi_0(y)) 2` (respectively
`Memℓp (fun y ↦ p₀ y / \hat\phi_0^{(-)}(y)) 2`), which holds automatically for every finitely
supported initial probability distribution and for all point-mass transition kernels, whereas
heavy-tailed initial laws can fail to have convergent `c_n` series (see the `q`-Charlier geometric
initial-law counterexample in `Papers/arxiv_2106_03284/QMeixnerCharlier.lean` and
`Papers/arxiv_2106_03284/README.md`).
-/

public section

namespace Papers.arxiv_2106_03284

open Filter Finset
open scoped BigOperators ENNReal InnerProductSpace Topology lp

/-! ### 1. Alternating partner ground state and Jacobi intertwining -/

section PartnerIntertwining

variable {B D Bminus Dminus : ℕ → ℝ} {α β : ℝ}

/-- Alternating partner ground-state weight
`\phi_0^{(-)}(x) = (-1)^x \sqrt{\prod_{y < x} B^{(-)}(y) / D^{(-)}(y + 1)}`. -/
noncomputable def natPhi0Minus (Bminus Dminus : ℕ → ℝ) (x : ℕ) : ℝ :=
  (-1 : ℝ) ^ x * natPhi0 Bminus Dminus x

lemma natPhi0Minus_def (Bminus Dminus : ℕ → ℝ) :
    natPhi0Minus Bminus Dminus = fun x ↦ (-1 : ℝ) ^ x * natPhi0 Bminus Dminus x := by rfl

@[simp, grind =]
lemma natPhi0Minus_apply (Bminus Dminus : ℕ → ℝ) (x : ℕ) :
    natPhi0Minus Bminus Dminus x = (-1 : ℝ) ^ x * natPhi0 Bminus Dminus x := by rfl

@[grind =]
lemma natPhi0Minus_zero (Bminus Dminus : ℕ → ℝ) :
    natPhi0Minus Bminus Dminus 0 = 1 := by simp [natPhi0Minus_apply]

private lemma neg_one_pow_sq (x : ℕ) : ((-1 : ℝ) ^ x) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

private lemma neg_one_pow_mul_self (x : ℕ) : (-1 : ℝ) ^ x * (-1 : ℝ) ^ x = 1 := by
  rw [← sq, neg_one_pow_sq]

lemma natPhi0Minus_sq (Bminus Dminus : ℕ → ℝ) (x : ℕ) :
    (natPhi0Minus Bminus Dminus x) ^ 2 = (natPhi0 Bminus Dminus x) ^ 2 := by
  rw [natPhi0Minus_apply, mul_pow, neg_one_pow_sq, one_mul]

lemma IsNatContBDRates.natPhi0Minus_sq_eq_prod (hBDm : IsNatContBDRates Bminus Dminus) (x : ℕ) :
    (natPhi0Minus Bminus Dminus x) ^ 2 =
      ∏ y ∈ Finset.range x, (Bminus y / Dminus (y + 1)) := by
  rw [natPhi0Minus_sq, hBDm.natPhi0_sq]

lemma neg_one_pow_mul_natPhi0Minus (Bminus Dminus : ℕ → ℝ) (x : ℕ) :
    (-1 : ℝ) ^ x * natPhi0Minus Bminus Dminus x = natPhi0 Bminus Dminus x := by
  rw [natPhi0Minus_apply, ← mul_assoc, neg_one_pow_mul_self, one_mul]

/-- Sign property `(-1)^x \phi_0^{(-)}(x) > 0` for admissible partner rates `(Bminus, Dminus)`. -/
theorem IsNatContBDRates.neg_one_pow_mul_natPhi0Minus_pos
    (hBDm : IsNatContBDRates Bminus Dminus) (x : ℕ) :
    0 < (-1 : ℝ) ^ x * natPhi0Minus Bminus Dminus x := by
  rw [neg_one_pow_mul_natPhi0Minus]
  exact hBDm.natPhi0_pos x

lemma IsNatContBDRates.natPhi0Minus_ne_zero (hBDm : IsNatContBDRates Bminus Dminus) (x : ℕ) :
    natPhi0Minus Bminus Dminus x ≠ 0 := by
  rw [natPhi0Minus_apply]
  exact mul_ne_zero (pow_ne_zero x (by norm_num)) (hBDm.natPhi0_ne_zero x)

theorem IsNatContBDRates.natPhi0Minus_succ (hBDm : IsNatContBDRates Bminus Dminus) (x : ℕ) :
    natPhi0Minus Bminus Dminus (x + 1) =
      -natPhi0Minus Bminus Dminus x * (Real.sqrt (Bminus x) / Real.sqrt (Dminus (x + 1))) := by
  rw [natPhi0Minus_apply, natPhi0Minus_apply, pow_succ, hBDm.natPhi0_succ]
  ring

@[simp]
lemma memℓp_two_neg_one_pow_mul_iff {f : ℕ → ℝ} :
    Memℓp (fun x ↦ (-1 : ℝ) ^ x * f x) 2 ↔ Memℓp f 2 := by
  simp only [memℓp_two_iff_summable_sq, mul_pow, neg_one_pow_sq, one_mul]

lemma memℓp_two_natPhi0Minus_mul_iff {u : ℕ → ℝ} :
    Memℓp (fun x ↦ natPhi0Minus Bminus Dminus x * u x) 2 ↔
      Memℓp (fun x ↦ natPhi0 Bminus Dminus x * u x) 2 := by
  simp only [memℓp_two_iff_summable_sq, mul_pow, natPhi0Minus_sq]

/-- Under the two-component sum identity `B x + D x + α * (Bminus x + Dminus x) = β` with `α > 0`
and admissible rates, `0 < β`, `B x + D x ≤ β`, and `Bminus x + Dminus x ≤ α⁻¹ * β`. -/
theorem natTwoComponent_rate_bounds (hBD : IsNatContBDRates B D)
    (hBDm : IsNatContBDRates Bminus Dminus) (hα : 0 < α)
    (hsum : ∀ x, B x + D x + α * (Bminus x + Dminus x) = β) :
    0 < β ∧ (∀ x, B x + D x ≤ β) ∧ (∀ x, Bminus x + Dminus x ≤ α⁻¹ * β) := by
  have hβ : 0 < β := by
    have h0 := hsum 0; have h1 := hBD.add_pos 0; have h2 := mul_pos hα (hBDm.add_pos 0); linarith
  refine ⟨hβ, fun x ↦ by have := hsum x; have := mul_pos hα (hBDm.add_pos x); linarith, fun x ↦ ?_⟩
  have hx := hsum x; have hp := hBD.add_pos x
  have hle : α * (Bminus x + Dminus x) ≤ β := by linarith
  calc
    Bminus x + Dminus x = α⁻¹ * (α * (Bminus x + Dminus x)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
    _ ≤ α⁻¹ * β := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hα).le

/-- **Master Jacobi Intertwining Theorem**: if `B(x) D(x + 1) = α^2 B^{(-)}(x) D^{(-)}(x + 1)` and
`B(x) + D(x) + α (B^{(-)}(x) + D^{(-)}(x)) = β` with `0 ≤ α`, then alternating-sign conjugation
intertwines `natSymHamiltonianOp B D` with `β I - α natSymHamiltonianOp Bminus Dminus`. -/
theorem natSymHamiltonianOp_intertwine (hα : 0 ≤ α)
    (hprod : ∀ x, B x * D (x + 1) = α ^ 2 * (Bminus x * Dminus (x + 1)))
    (hsum : ∀ x, B x + D x + α * (Bminus x + Dminus x) = β) (ψ : ℕ → ℝ) (x : ℕ) :
    natSymHamiltonianOp B D (fun y ↦ (-1 : ℝ) ^ y * ψ y) x =
      (-1 : ℝ) ^ x * (β * ψ x - α * natSymHamiltonianOp Bminus Dminus ψ x) := by
  have hsqrt : ∀ z, Real.sqrt (B z * D (z + 1)) = α * Real.sqrt (Bminus z * Dminus (z + 1)) :=
    fun z ↦ by rw [hprod z, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα]
  rcases x with _ | k
  · simp only [natSymHamiltonianOp_zero, pow_zero, pow_one, one_mul]
    rw [hsqrt 0]
    linear_combination ψ 0 * hsum 0
  · simp only [natSymHamiltonianOp_succ]
    rw [hsqrt (k + 1), hsqrt k]
    have hp1 : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by rw [pow_succ]; ring
    have hp2 : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by rw [pow_add]; norm_num
    rw [hp1, hp2]
    linear_combination -((-1 : ℝ) ^ k) * ψ (k + 1) * hsum (k + 1)

/-- Dual intertwining identity for `natSymHamiltonianOp Bminus Dminus` when `0 < α`:
`(Bminus, Dminus)` satisfies the same intertwining relation with `(B, D)` and parameters
`(α⁻¹, α⁻¹ * β)`. -/
theorem natSymHamiltonianOp_intertwine_dual (hα : 0 < α)
    (hprod : ∀ x, B x * D (x + 1) = α ^ 2 * (Bminus x * Dminus (x + 1)))
    (hsum : ∀ x, B x + D x + α * (Bminus x + Dminus x) = β) (ψ : ℕ → ℝ) (x : ℕ) :
    (∀ z, Bminus z * Dminus (z + 1) = (α⁻¹) ^ 2 * (B z * D (z + 1))) ∧
    (∀ z, Bminus z + Dminus z + α⁻¹ * (B z + D z) = α⁻¹ * β) ∧
    natSymHamiltonianOp Bminus Dminus (fun y ↦ (-1 : ℝ) ^ y * ψ y) x =
      (-1 : ℝ) ^ x * (α⁻¹ * β * ψ x - α⁻¹ * natSymHamiltonianOp B D ψ x) := by
  have hprod' : ∀ z, Bminus z * Dminus (z + 1) = (α⁻¹) ^ 2 * (B z * D (z + 1)) := fun z ↦ by
    rw [hprod z]; field_simp [hα.ne']
  have hsum' : ∀ z, Bminus z + Dminus z + α⁻¹ * (B z + D z) = α⁻¹ * β := fun z ↦ by
    have hz : α⁻¹ * (B z + D z + α * (Bminus z + Dminus z)) = α⁻¹ * β :=
      congrArg (α⁻¹ * ·) (hsum z)
    field_simp [hα.ne'] at hz ⊢; linarith
  exact ⟨hprod', hsum', natSymHamiltonianOp_intertwine (inv_pos.mpr hα).le hprod' hsum' ψ x⟩

/-- **Partner Eigenfunction Transport**: any eigenfunction `u` of `natDiffOp Bminus Dminus` with
eigenvalue `Eminus` yields an eigenfunction `x ↦ natPhi0Minus Bminus Dminus x * u x` of
`natSymHamiltonianOp B D` with eigenvalue `β - α * Eminus`. -/
theorem natSymHamiltonianOp_natPhi0Minus_mul (hBDm : IsNatContBDRates Bminus Dminus) (hα : 0 ≤ α)
    (hprod : ∀ x, B x * D (x + 1) = α ^ 2 * (Bminus x * Dminus (x + 1)))
    (hsum : ∀ x, B x + D x + α * (Bminus x + Dminus x) = β)
    {u : ℕ → ℝ} {Eminus : ℝ} (hu : ∀ x, natDiffOp Bminus Dminus u x = Eminus * u x) (x : ℕ) :
    natSymHamiltonianOp B D (fun y ↦ natPhi0Minus Bminus Dminus y * u y) x =
      (β - α * Eminus) * (natPhi0Minus Bminus Dminus x * u x) := by
  have hfn : (fun y ↦ natPhi0Minus Bminus Dminus y * u y) =
      fun y ↦ (-1 : ℝ) ^ y * (natPhi0 Bminus Dminus y * u y) :=
    funext fun y ↦ by rw [natPhi0Minus_apply, mul_assoc]
  rw [hfn, natSymHamiltonianOp_intertwine hα hprod hsum,
    hBDm.natSymHamiltonianOp_natPhi0_mul u x, hu x, natPhi0Minus_apply]
  ring

end PartnerIntertwining

/-! ### 2. Mutual and cross-orthogonality, partner eigenvalue bounds, and `ℕ ⊕ ℕ` completeness -/

section TwoComponentCompleteness

variable {B D Bminus Dminus : ℕ → ℝ} {α β M : ℝ}
variable {P Pminus : ℕ → ℕ → ℝ} {E Eminus d dminus : ℕ → ℝ}

private lemma tsum_sum_eq_add_and_single {f : ℕ ⊕ ℕ → ℝ} (hf : Summable f) :
    Summable (fun n ↦ f (Sum.inl n)) ∧ Summable (fun n ↦ f (Sum.inr n)) ∧
      (∑' s, f s) = (∑' n, f (Sum.inl n)) + (∑' n, f (Sum.inr n)) ∧
      (∑' s, f s) = ∑' n, (f (Sum.inl n) + f (Sum.inr n)) := by
  have h₁ : Summable (f ∘ Sum.inl) := hf.comp_injective Sum.inl_injective
  have h₂ : Summable (f ∘ Sum.inr) := hf.comp_injective Sum.inr_injective
  have hsum_eq : (∑' s, f s) = (∑' n, f (Sum.inl n)) + (∑' n, f (Sum.inr n)) :=
    Summable.tsum_sum h₁ h₂
  exact ⟨h₁, h₂, hsum_eq, hsum_eq.trans (Summable.tsum_add h₁ h₂).symm⟩

/-- **Mutual and Cross-Orthogonality Relations** (`\eqref{qM:orthorel0}`–`\eqref{qM:orthorel2}`):
orthogonality within `\{\phi_n\}`, orthogonality within `\{\phi_n^{(-)}\}`, and cross-orthogonality
`(\phi_n, \phi_m^{(-)}) = 0` for all `n, m : ℕ`. -/
theorem natTwoComponent_orthogonality (hBD : IsNatContBDRates B D)
    (hBDm : IsNatContBDRates Bminus Dminus) (hα : 0 < α)
    (hprod : ∀ x, B x * D (x + 1) = α ^ 2 * (Bminus x * Dminus (x + 1)))
    (hsum : ∀ x, B x + D x + α * (Bminus x + Dminus x) = β)
    (hP_eig : ∀ n x, natDiffOp B D (P n) x = E n * P n x)
    (hPm_eig : ∀ n x, natDiffOp Bminus Dminus (Pminus n) x = Eminus n * Pminus n x)
    (hE_inj : Function.Injective E) (hEm_inj : Function.Injective Eminus)
    (hE_sep : ∀ n m, E n ≠ β - α * Eminus m)
    (hd_pos : ∀ n, 0 < d n) (hdm_pos : ∀ n, 0 < dminus n)
    (hφ_mem : ∀ n, Memℓp (fun x ↦ natPhi0 B D x * P n x) 2)
    (hφ_norm : ∀ n, (d n) ^ 2 * (∑' x, (natPhi0 B D x * P n x) ^ 2) = 1)
    (hφm_mem : ∀ n, Memℓp (fun x ↦ natPhi0Minus Bminus Dminus x * Pminus n x) 2)
    (hφm_norm : ∀ n, (dminus n) ^ 2 * (∑' x, (natPhi0Minus Bminus Dminus x * Pminus n x) ^ 2) = 1) :
    (∀ n m, ∑' x, (natPhi0 B D x * P n x) * (natPhi0 B D x * P m x) =
      if n = m then ((d n) ^ 2)⁻¹ else 0) ∧
    (∀ n m, ∑' x, (natPhi0Minus Bminus Dminus x * Pminus n x) *
        (natPhi0Minus Bminus Dminus x * Pminus m x) =
      if n = m then ((dminus n) ^ 2)⁻¹ else 0) ∧
    (∀ n m, ∑' x, (natPhi0 B D x * P n x) * (natPhi0Minus Bminus Dminus x * Pminus m x) = 0) := by
  obtain ⟨_, hB_le, _⟩ := natTwoComponent_rate_bounds hBD hBDm hα hsum
  have heig_p : ∀ n x, natSymHamiltonianOp B D (fun y ↦ natPhi0 B D y * P n y) x =
      E n * (natPhi0 B D x * P n x) := fun n x ↦ by
    rw [hBD.natSymHamiltonianOp_natPhi0_mul, hP_eig n x]; ring
  have heig_m : ∀ m x,
      natSymHamiltonianOp B D (fun y ↦ natPhi0Minus Bminus Dminus y * Pminus m y) x =
        (β - α * Eminus m) * (natPhi0Minus Bminus Dminus x * Pminus m x) :=
    fun m x ↦ natSymHamiltonianOp_natPhi0Minus_mul hBDm hα.le hprod hsum (hPm_eig m) x
  refine ⟨fun n m ↦ ?_, fun n m ↦ ?_, fun n m ↦
    hBD.tsum_mul_eq_zero_of_natSymHamiltonianOp_eq hB_le (hφ_mem n) (hφm_mem m)
      (heig_p n) (heig_m m) (hE_sep n m)⟩
  · rcases eq_or_ne n m with rfl | hne
    · simp only [↓reduceIte, ← sq]
      have hd2 : (d n) ^ 2 ≠ 0 := pow_ne_zero 2 (hd_pos n).ne'
      exact mul_left_cancel₀ hd2 (by rw [hφ_norm n, mul_inv_cancel₀ hd2])
    · simp only [hne, ↓reduceIte]
      exact hBD.tsum_mul_eq_zero_of_natSymHamiltonianOp_eq hB_le (hφ_mem n) (hφ_mem m)
        (heig_p n) (heig_p m) fun hE ↦ hne (hE_inj hE)
  · rcases eq_or_ne n m with rfl | hne
    · simp only [↓reduceIte, ← sq]
      have hdm2 : (dminus n) ^ 2 ≠ 0 := pow_ne_zero 2 (hdm_pos n).ne'
      exact mul_left_cancel₀ hdm2 (by rw [hφm_norm n, mul_inv_cancel₀ hdm2])
    · simp only [hne, ↓reduceIte]
      refine hBD.tsum_mul_eq_zero_of_natSymHamiltonianOp_eq hB_le (hφm_mem n) (hφm_mem m)
        (heig_m n) (heig_m m) fun hEq ↦ hne (hEm_inj ?_)
      have hmul : α * Eminus n = α * Eminus m := by linarith
      exact mul_left_cancel₀ hα.ne' hmul

/-- Automatic strict positivity `0 < β - α * Eminus m` and upper bound `β - α * Eminus m ≤ 2 * M`
for all partner eigenvalues of `natSymHamiltonianOp B D` whenever `B x + D x ≤ M`. -/
theorem natTwoComponent_partner_eigenvalue_bounds (hBD : IsNatContBDRates B D)
    (hBDm : IsNatContBDRates Bminus Dminus) (hα : 0 < α)
    (hprod : ∀ x, B x * D (x + 1) = α ^ 2 * (Bminus x * Dminus (x + 1)))
    (hsum : ∀ x, B x + D x + α * (Bminus x + Dminus x) = β) (hM : ∀ x, B x + D x ≤ M)
    (hP_zero : ∀ x, P 0 x = 1) (hPm_eval0 : ∀ m, Pminus m 0 = 1)
    (hPm_eig : ∀ m x, natDiffOp Bminus Dminus (Pminus m) x = Eminus m * Pminus m x)
    (hE_zero : E 0 = 0) (hE_sep : ∀ n m, E n ≠ β - α * Eminus m)
    (hφ_mem : ∀ n, Memℓp (fun x ↦ natPhi0 B D x * P n x) 2)
    (hφm_mem : ∀ m, Memℓp (fun x ↦ natPhi0Minus Bminus Dminus x * Pminus m x) 2) (m : ℕ) :
    0 < β - α * Eminus m ∧ β - α * Eminus m ≤ 2 * M := by
  let ψm : ℕ → ℝ := fun x ↦ natPhi0Minus Bminus Dminus x * Pminus m x
  have hψm_ne : ψm ≠ 0 := fun h0 ↦ by have h00 := congrFun h0 0; simp [ψm, hPm_eval0 m] at h00
  have heig_m : ∀ x, natSymHamiltonianOp B D ψm x = (β - α * Eminus m) * ψm x :=
    natSymHamiltonianOp_natPhi0Minus_mul hBDm hα.le hprod hsum (hPm_eig m)
  have hphi0_mem : Memℓp (natPhi0 B D) 2 := by simpa [hP_zero] using hφ_mem 0
  have hphi0_sum : Summable fun x ↦ (natPhi0 B D x) ^ 2 := memℓp_two_iff_summable_sq.mp hphi0_mem
  have h0_eig : ∀ x, natSymHamiltonianOp B D (natPhi0 B D) x = 0 * natPhi0 B D x := fun x ↦ by
    rw [hBD.natSymHamiltonianOp_natPhi0, zero_mul]
  have horth : ∑' x, natPhi0 B D x * ψm x = 0 :=
    hBD.tsum_mul_eq_zero_of_natSymHamiltonianOp_eq hM hphi0_mem (hφm_mem m) h0_eig heig_m
      (hE_zero ▸ hE_sep 0 m)
  exact ⟨hBD.eigenvalue_pos_of_orthogonal_natPhi0 hM hphi0_sum (hφm_mem m) hψm_ne heig_m horth,
    (hBD.eigenvalue_mem_Icc_of_natSymHamiltonianOp hM (hφm_mem m) hψm_ne heig_m).2⟩

private lemma natTwoComponentHilbertBasis_aux (hBD : IsNatContBDRates B D)
    (hBDm : IsNatContBDRates Bminus Dminus) (hα : 0 < α)
    (hprod : ∀ x, B x * D (x + 1) = α ^ 2 * (Bminus x * Dminus (x + 1)))
    (hsum : ∀ x, B x + D x + α * (Bminus x + Dminus x) = β)
    (hP_eval0 : ∀ n, P n 0 = 1) (hP_eig : ∀ n x, natDiffOp B D (P n) x = E n * P n x)
    (hPm_eval0 : ∀ n, Pminus n 0 = 1)
    (hPm_eig : ∀ n x, natDiffOp Bminus Dminus (Pminus n) x = Eminus n * Pminus n x)
    (hE_inj : Function.Injective E) (hEm_inj : Function.Injective Eminus)
    (hE_sep : ∀ n m, E n ≠ β - α * Eminus m)
    (hd_pos : ∀ n, 0 < d n) (hdm_pos : ∀ n, 0 < dminus n)
    (hφ_mem : ∀ n, Memℓp (fun x ↦ natPhi0 B D x * P n x) 2)
    (hφ_norm : ∀ n, (d n) ^ 2 * (∑' x, (natPhi0 B D x * P n x) ^ 2) = 1)
    (hφm_mem : ∀ n, Memℓp (fun x ↦ natPhi0Minus Bminus Dminus x * Pminus n x) 2)
    (hφm_norm : ∀ n, (dminus n) ^ 2 * (∑' x, (natPhi0Minus Bminus Dminus x * Pminus n x) ^ 2) = 1)
    (hd_sum : Summable (fun n ↦ (d n) ^ 2)) (hdm_sum : Summable (fun n ↦ (dminus n) ^ 2))
    (hd_part : (∑' n, (d n) ^ 2) + (∑' n, (dminus n) ^ 2) = 1) :
    let u : ℕ ⊕ ℕ → ℕ → ℝ := Sum.elim (fun n x ↦ d n * natPhi0 B D x * P n x)
      (fun m x ↦ dminus m * natPhi0Minus Bminus Dminus x * Pminus m x);
    let ev : ℕ ⊕ ℕ → ℝ := Sum.elim E (fun m ↦ β - α * Eminus m);
    (∀ x, B x + D x ≤ β) ∧ (∀ s, Memℓp (u s) 2) ∧ (∀ s, ∑' x, (u s x) ^ 2 = 1) ∧
      (∀ s₁ s₂, s₁ ≠ s₂ → ∑' x, u s₁ x * u s₂ x = 0) ∧
      (∀ s x, natSymHamiltonianOp B D (u s) x = ev s * u s x) ∧
      HasSum (fun s ↦ (u s 0) ^ 2) 1 := by
  intro u ev
  obtain ⟨_, hB_le, _⟩ := natTwoComponent_rate_bounds hBD hBDm hα hsum
  obtain ⟨horth_p, horth_m, horth_cross⟩ :=
    natTwoComponent_orthogonality hBD hBDm hα hprod hsum hP_eig hPm_eig hE_inj hEm_inj hE_sep
      hd_pos hdm_pos hφ_mem hφ_norm hφm_mem hφm_norm
  refine ⟨hB_le, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (n | m) <;> rw [memℓp_two_iff_summable_sq]
    · rw [show (fun x ↦ (u (Sum.inl n) x) ^ 2) =
        fun x ↦ (d n) ^ 2 * (natPhi0 B D x * P n x) ^ 2 from funext fun x ↦ by dsimp [u]; ring]
      exact (memℓp_two_iff_summable_sq.mp (hφ_mem n)).mul_left _
    · rw [show (fun x ↦ (u (Sum.inr m) x) ^ 2) =
        fun x ↦ (dminus m) ^ 2 * (natPhi0Minus Bminus Dminus x * Pminus m x) ^ 2 from
          funext fun x ↦ by dsimp [u]; ring]
      exact (memℓp_two_iff_summable_sq.mp (hφm_mem m)).mul_left _
  · rintro (n | m)
    · rw [show (fun x ↦ (u (Sum.inl n) x) ^ 2) =
        fun x ↦ (d n) ^ 2 * (natPhi0 B D x * P n x) ^ 2 from funext fun x ↦ by dsimp [u]; ring,
        tsum_mul_left, hφ_norm n]
    · rw [show (fun x ↦ (u (Sum.inr m) x) ^ 2) =
        fun x ↦ (dminus m) ^ 2 * (natPhi0Minus Bminus Dminus x * Pminus m x) ^ 2 from
          funext fun x ↦ by dsimp [u]; ring, tsum_mul_left, hφm_norm m]
  · rintro (n | n) (m | m) hne
    · have hnm : n ≠ m := fun h ↦ hne (congrArg Sum.inl h)
      rw [show (fun x ↦ u (Sum.inl n) x * u (Sum.inl m) x) =
        fun x ↦ (d n * d m) * ((natPhi0 B D x * P n x) * (natPhi0 B D x * P m x)) from
          funext fun x ↦ by dsimp [u]; ring,
        tsum_mul_left, horth_p n m, ite_eq_right_iff.mpr fun h ↦ (hnm h).elim, mul_zero]
    · rw [show (fun x ↦ u (Sum.inl n) x * u (Sum.inr m) x) =
        fun x ↦ (d n * dminus m) * ((natPhi0 B D x * P n x) *
          (natPhi0Minus Bminus Dminus x * Pminus m x)) from funext fun x ↦ by dsimp [u]; ring,
        tsum_mul_left, horth_cross n m, mul_zero]
    · rw [show (fun x ↦ u (Sum.inr n) x * u (Sum.inl m) x) =
        fun x ↦ (d m * dminus n) * ((natPhi0 B D x * P m x) *
          (natPhi0Minus Bminus Dminus x * Pminus n x)) from funext fun x ↦ by dsimp [u]; ring,
        tsum_mul_left, horth_cross m n, mul_zero]
    · have hnm : n ≠ m := fun h ↦ hne (congrArg Sum.inr h)
      rw [show (fun x ↦ u (Sum.inr n) x * u (Sum.inr m) x) =
        fun x ↦ (dminus n * dminus m) *
          ((natPhi0Minus Bminus Dminus x * Pminus n x) *
            (natPhi0Minus Bminus Dminus x * Pminus m x)) from funext fun x ↦ by dsimp [u]; ring,
        tsum_mul_left, horth_m n m, ite_eq_right_iff.mpr fun h ↦ (hnm h).elim, mul_zero]
  · rintro (n | m) x
    · rw [show u (Sum.inl n) = fun y ↦ d n * (natPhi0 B D y * P n y) from
          funext fun y ↦ by dsimp [u]; ring,
        natSymHamiltonianOp_const_mul, hBD.natSymHamiltonianOp_natPhi0_mul, hP_eig n x]
      dsimp [ev, u]; ring
    · rw [show u (Sum.inr m) = fun y ↦ dminus m * (natPhi0Minus Bminus Dminus y * Pminus m y) from
          funext fun y ↦ by dsimp [u]; ring,
        natSymHamiltonianOp_const_mul,
        natSymHamiltonianOp_natPhi0Minus_mul hBDm hα.le hprod hsum (hPm_eig m) x]
      dsimp [ev, u]; ring
  · have hinl : HasSum ((fun s : ℕ ⊕ ℕ ↦ (u s 0) ^ 2) ∘ Sum.inl) (∑' n, (d n) ^ 2) := by
      simpa [Function.comp_def, u, hP_eval0] using hd_sum.hasSum
    have hinr : HasSum ((fun s : ℕ ⊕ ℕ ↦ (u s 0) ^ 2) ∘ Sum.inr) (∑' m, (dminus m) ^ 2) := by
      simpa [Function.comp_def, u, hPm_eval0] using hdm_sum.hasSum
    exact hd_part ▸ hinl.sum hinr

/-- **Two-Component Jacobi `HilbertBasis`**: the combined family `Sum.elim \hat\phi \hat\phi^{(-)}`
indexed by `ℕ ⊕ ℕ` forms a complete orthonormal `HilbertBasis (ℕ ⊕ ℕ) ℝ (lp (fun _ : ℕ ↦ ℝ) 2)`
whenever `\sum_n d_n^2 + \sum_n (d_n^{(-)})^2 = 1`. -/
noncomputable def natTwoComponentHilbertBasis (hBD : IsNatContBDRates B D)
    (hBDm : IsNatContBDRates Bminus Dminus) (hα : 0 < α)
    (hprod : ∀ x, B x * D (x + 1) = α ^ 2 * (Bminus x * Dminus (x + 1)))
    (hsum : ∀ x, B x + D x + α * (Bminus x + Dminus x) = β)
    (hP_eval0 : ∀ n, P n 0 = 1) (hP_eig : ∀ n x, natDiffOp B D (P n) x = E n * P n x)
    (hPm_eval0 : ∀ n, Pminus n 0 = 1)
    (hPm_eig : ∀ n x, natDiffOp Bminus Dminus (Pminus n) x = Eminus n * Pminus n x)
    (hE_inj : Function.Injective E) (hEm_inj : Function.Injective Eminus)
    (hE_sep : ∀ n m, E n ≠ β - α * Eminus m)
    (hd_pos : ∀ n, 0 < d n) (hdm_pos : ∀ n, 0 < dminus n)
    (hφ_mem : ∀ n, Memℓp (fun x ↦ natPhi0 B D x * P n x) 2)
    (hφ_norm : ∀ n, (d n) ^ 2 * (∑' x, (natPhi0 B D x * P n x) ^ 2) = 1)
    (hφm_mem : ∀ n, Memℓp (fun x ↦ natPhi0Minus Bminus Dminus x * Pminus n x) 2)
    (hφm_norm : ∀ n, (dminus n) ^ 2 * (∑' x, (natPhi0Minus Bminus Dminus x * Pminus n x) ^ 2) = 1)
    (hd_sum : Summable (fun n ↦ (d n) ^ 2)) (hdm_sum : Summable (fun n ↦ (dminus n) ^ 2))
    (hd_part : (∑' n, (d n) ^ 2) + (∑' n, (dminus n) ^ 2) = 1) :
    HilbertBasis (ℕ ⊕ ℕ) ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  let h := natTwoComponentHilbertBasis_aux hBD hBDm hα hprod hsum hP_eval0 hP_eig hPm_eval0
    hPm_eig hE_inj hEm_inj hE_sep hd_pos hdm_pos hφ_mem hφ_norm hφm_mem hφm_norm hd_sum hdm_sum
    hd_part
  natJacobiHilbertBasis hBD h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

@[simp]
lemma natTwoComponentHilbertBasis_inl (hBD : IsNatContBDRates B D)
    (hBDm : IsNatContBDRates Bminus Dminus) (hα : 0 < α)
    (hprod : ∀ x, B x * D (x + 1) = α ^ 2 * (Bminus x * Dminus (x + 1)))
    (hsum : ∀ x, B x + D x + α * (Bminus x + Dminus x) = β)
    (hP_eval0 : ∀ n, P n 0 = 1) (hP_eig : ∀ n x, natDiffOp B D (P n) x = E n * P n x)
    (hPm_eval0 : ∀ n, Pminus n 0 = 1)
    (hPm_eig : ∀ n x, natDiffOp Bminus Dminus (Pminus n) x = Eminus n * Pminus n x)
    (hE_inj : Function.Injective E) (hEm_inj : Function.Injective Eminus)
    (hE_sep : ∀ n m, E n ≠ β - α * Eminus m)
    (hd_pos : ∀ n, 0 < d n) (hdm_pos : ∀ n, 0 < dminus n)
    (hφ_mem : ∀ n, Memℓp (fun x ↦ natPhi0 B D x * P n x) 2)
    (hφ_norm : ∀ n, (d n) ^ 2 * (∑' x, (natPhi0 B D x * P n x) ^ 2) = 1)
    (hφm_mem : ∀ n, Memℓp (fun x ↦ natPhi0Minus Bminus Dminus x * Pminus n x) 2)
    (hφm_norm : ∀ n, (dminus n) ^ 2 * (∑' x, (natPhi0Minus Bminus Dminus x * Pminus n x) ^ 2) = 1)
    (hd_sum : Summable (fun n ↦ (d n) ^ 2)) (hdm_sum : Summable (fun n ↦ (dminus n) ^ 2))
    (hd_part : (∑' n, (d n) ^ 2) + (∑' n, (dminus n) ^ 2) = 1) (n x : ℕ) :
    (natTwoComponentHilbertBasis hBD hBDm hα hprod hsum hP_eval0 hP_eig hPm_eval0 hPm_eig
      hE_inj hEm_inj hE_sep hd_pos hdm_pos hφ_mem hφ_norm hφm_mem hφm_norm hd_sum hdm_sum hd_part
      (Sum.inl n) : ℕ → ℝ) x = d n * natPhi0 B D x * P n x := by
  dsimp only [natTwoComponentHilbertBasis]; rw [natJacobiHilbertBasis_apply]; rfl

@[simp]
lemma natTwoComponentHilbertBasis_inr (hBD : IsNatContBDRates B D)
    (hBDm : IsNatContBDRates Bminus Dminus) (hα : 0 < α)
    (hprod : ∀ x, B x * D (x + 1) = α ^ 2 * (Bminus x * Dminus (x + 1)))
    (hsum : ∀ x, B x + D x + α * (Bminus x + Dminus x) = β)
    (hP_eval0 : ∀ n, P n 0 = 1) (hP_eig : ∀ n x, natDiffOp B D (P n) x = E n * P n x)
    (hPm_eval0 : ∀ n, Pminus n 0 = 1)
    (hPm_eig : ∀ n x, natDiffOp Bminus Dminus (Pminus n) x = Eminus n * Pminus n x)
    (hE_inj : Function.Injective E) (hEm_inj : Function.Injective Eminus)
    (hE_sep : ∀ n m, E n ≠ β - α * Eminus m)
    (hd_pos : ∀ n, 0 < d n) (hdm_pos : ∀ n, 0 < dminus n)
    (hφ_mem : ∀ n, Memℓp (fun x ↦ natPhi0 B D x * P n x) 2)
    (hφ_norm : ∀ n, (d n) ^ 2 * (∑' x, (natPhi0 B D x * P n x) ^ 2) = 1)
    (hφm_mem : ∀ n, Memℓp (fun x ↦ natPhi0Minus Bminus Dminus x * Pminus n x) 2)
    (hφm_norm : ∀ n, (dminus n) ^ 2 * (∑' x, (natPhi0Minus Bminus Dminus x * Pminus n x) ^ 2) = 1)
    (hd_sum : Summable (fun n ↦ (d n) ^ 2)) (hdm_sum : Summable (fun n ↦ (dminus n) ^ 2))
    (hd_part : (∑' n, (d n) ^ 2) + (∑' n, (dminus n) ^ 2) = 1) (m x : ℕ) :
    (natTwoComponentHilbertBasis hBD hBDm hα hprod hsum hP_eval0 hP_eig hPm_eval0 hPm_eig
      hE_inj hEm_inj hE_sep hd_pos hdm_pos hφ_mem hφ_norm hφm_mem hφm_norm hd_sum hdm_sum hd_part
      (Sum.inr m) : ℕ → ℝ) x = dminus m * natPhi0Minus Bminus Dminus x * Pminus m x := by
  dsimp only [natTwoComponentHilbertBasis]; rw [natJacobiHilbertBasis_apply]; rfl

end TwoComponentCompleteness

/-! ### 3. Two-Component Theorems 5.1–5.4 and Intended-Domain Witness -/

section TwoComponentTheorems

variable {B D Bminus Dminus : ℕ → ℝ} {α β M Mminus : ℝ}
variable {P Pminus : ℕ → ℕ → ℝ} {E Eminus d dminus : ℕ → ℝ}

private lemma twoComponent_hilbertBasis_setup (hBD : IsNatContBDRates B D)
    (hBDm : IsNatContBDRates Bminus Dminus) (hα : 0 < α)
    (hprod : ∀ x, B x * D (x + 1) = α ^ 2 * (Bminus x * Dminus (x + 1)))
    (hsum : ∀ x, B x + D x + α * (Bminus x + Dminus x) = β)
    (hP_zero : ∀ x, P 0 x = 1) (hP_eval0 : ∀ n, P n 0 = 1)
    (hP_eig : ∀ n x, natDiffOp B D (P n) x = E n * P n x)
    (hPm_eval0 : ∀ n, Pminus n 0 = 1)
    (hPm_eig : ∀ n x, natDiffOp Bminus Dminus (Pminus n) x = Eminus n * Pminus n x)
    (hE_inj : Function.Injective E) (hEm_inj : Function.Injective Eminus)
    (hE_sep : ∀ n m, E n ≠ β - α * Eminus m)
    (hd_pos : ∀ n, 0 < d n) (hdm_pos : ∀ n, 0 < dminus n)
    (hφ_mem : ∀ n, Memℓp (fun x ↦ natPhi0 B D x * P n x) 2)
    (hφ_norm : ∀ n, (d n) ^ 2 * (∑' x, (natPhi0 B D x * P n x) ^ 2) = 1)
    (hφm_mem : ∀ n, Memℓp (fun x ↦ natPhi0Minus Bminus Dminus x * Pminus n x) 2)
    (hφm_norm : ∀ n, (dminus n) ^ 2 * (∑' x, (natPhi0Minus Bminus Dminus x * Pminus n x) ^ 2) = 1)
    (hd_sum : Summable (fun n ↦ (d n) ^ 2)) (hdm_sum : Summable (fun n ↦ (dminus n) ^ 2))
    (hd_part : (∑' n, (d n) ^ 2) + (∑' n, (dminus n) ^ 2) = 1) :
    ∃ b : HilbertBasis (ℕ ⊕ ℕ) ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
      (∀ n, (b (Sum.inl n) : ℕ → ℝ) = fun x ↦ d n * natPhi0 B D x * P n x) ∧
      (∀ m, (b (Sum.inr m) : ℕ → ℝ) =
        fun x ↦ dminus m * natPhi0Minus Bminus Dminus x * Pminus m x) ∧
      (∀ s x, natSymHamiltonianOp B D (b s) x =
        Sum.elim E (fun m ↦ β - α * Eminus m) s * (b s : ℕ → ℝ) x) ∧
      (Summable fun y ↦ (natPhi0 B D y) ^ 2) ∧ d 0 = 1 / Real.sqrt (∑' y, (natPhi0 B D y) ^ 2) ∧
      (∀ x, (b (Sum.inl 0) : ℕ → ℝ) x = natPhi0 B D x / Real.sqrt (∑' y, (natPhi0 B D y) ^ 2)) := by
  let b := natTwoComponentHilbertBasis hBD hBDm hα hprod hsum hP_eval0 hP_eig hPm_eval0
    hPm_eig hE_inj hEm_inj hE_sep hd_pos hdm_pos hφ_mem hφ_norm hφm_mem hφm_norm hd_sum
    hdm_sum hd_part
  have hinl : ∀ n, (b (Sum.inl n) : ℕ → ℝ) = fun x ↦ d n * natPhi0 B D x * P n x := fun n ↦
    funext <| natTwoComponentHilbertBasis_inl hBD hBDm hα hprod hsum hP_eval0 hP_eig hPm_eval0
      hPm_eig hE_inj hEm_inj hE_sep hd_pos hdm_pos hφ_mem hφ_norm hφm_mem hφm_norm hd_sum hdm_sum
      hd_part n
  have hinr : ∀ m, (b (Sum.inr m) : ℕ → ℝ) =
      fun x ↦ dminus m * natPhi0Minus Bminus Dminus x * Pminus m x := fun m ↦
    funext <| natTwoComponentHilbertBasis_inr hBD hBDm hα hprod hsum hP_eval0 hP_eig hPm_eval0
      hPm_eig hE_inj hEm_inj hE_sep hd_pos hdm_pos hφ_mem hφ_norm hφm_mem hφm_norm hd_sum hdm_sum
      hd_part m
  have heig : ∀ s x, natSymHamiltonianOp B D (b s) x =
      Sum.elim E (fun m ↦ β - α * Eminus m) s * (b s : ℕ → ℝ) x := by
    rintro (n | m) x
    · rw [hinl n, show (fun y ↦ d n * natPhi0 B D y * P n y) =
          fun y ↦ d n * (natPhi0 B D y * P n y) from funext fun y ↦ by ring,
        natSymHamiltonianOp_const_mul, hBD.natSymHamiltonianOp_natPhi0_mul, hP_eig n x]
      dsimp; ring
    · rw [hinr m, show (fun y ↦ dminus m * natPhi0Minus Bminus Dminus y * Pminus m y) =
          fun y ↦ dminus m * (natPhi0Minus Bminus Dminus y * Pminus m y) from
          funext fun y ↦ by ring, natSymHamiltonianOp_const_mul,
        natSymHamiltonianOp_natPhi0Minus_mul hBDm hα.le hprod hsum (hPm_eig m) x]
      dsimp; ring
  have hphi0_sum : Summable fun y ↦ (natPhi0 B D y) ^ 2 := by
    rw [show (fun y ↦ (natPhi0 B D y) ^ 2) =
      fun y ↦ (natPhi0 B D y * P 0 y) ^ 2 from funext fun y ↦ by rw [hP_zero y, mul_one]]
    exact memℓp_two_iff_summable_sq.mp (hφ_mem 0)
  have hd0_eq : d 0 = 1 / Real.sqrt (∑' y, (natPhi0 B D y) ^ 2) := by
    have hn0 := hφ_norm 0
    rw [show (fun x ↦ (natPhi0 B D x * P 0 x) ^ 2) = fun x ↦ (natPhi0 B D x) ^ 2 from
      funext fun x ↦ by rw [hP_zero x, mul_one]] at hn0
    have hZ : 0 < ∑' y, (natPhi0 B D y) ^ 2 := hBD.tsum_natPhi0_sq_pos hphi0_sum
    exact eq_one_div_of_mul_eq_one_left
      ((sq_eq_sq₀ (mul_nonneg (hd_pos 0).le (Real.sqrt_nonneg _)) zero_le_one).mp
        (by rw [mul_pow, Real.sq_sqrt hZ.le, hn0]; norm_num))
  refine ⟨b, hinl, hinr, heig, hphi0_sum, hd0_eq, fun x ↦ ?_⟩
  rw [hinl 0]; dsimp only; rw [hP_zero x, hd0_eq, one_div, mul_one, inv_mul_eq_div]

private lemma hilbertBasis_col_memℓp_sum (b : HilbertBasis (ℕ ⊕ ℕ) ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (x : ℕ) : Memℓp (fun s : ℕ ⊕ ℕ ↦ (b s : ℕ → ℝ) x) 2 := by
  classical
  rw [show (fun s : ℕ ⊕ ℕ ↦ (b s : ℕ → ℝ) x) =
    (b.repr (lp.single 2 x (1 : ℝ)) : ℕ ⊕ ℕ → ℝ) from funext fun s ↦ by
      rw [b.repr_apply_apply, lp.inner_single_right]; simp]
  exact (b.repr (lp.single 2 x (1 : ℝ))).2

private lemma memℓp_two_sum_coeff (b : HilbertBasis (ℕ ⊕ ℕ) ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {q : ℕ → ℝ} (hq : Memℓp q 2) :
    Memℓp (fun s : ℕ ⊕ ℕ ↦ ∑' y, (b s : ℕ → ℝ) y * q y) 2 := by
  let qv : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨q, hq⟩
  rw [show (fun s : ℕ ⊕ ℕ ↦ ∑' y, (b s : ℕ → ℝ) y * q y) = (b.repr qv : ℕ ⊕ ℕ → ℝ) from
    funext fun s ↦ by rw [b.repr_apply_apply, lp.inner_eq_tsum]; simp [qv, mul_comm]]
  exact (b.repr qv).2

private lemma tsum_sum_eq_single_of_memℓp (b : HilbertBasis (ℕ ⊕ ℕ) ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {q : ℕ ⊕ ℕ → ℝ} (hq : Memℓp q 2) {w : ℕ ⊕ ℕ → ℝ} (hw : ∃ C, 0 ≤ C ∧ ∀ s, |w s| ≤ C)
    (x : ℕ) :
    (∑' s : ℕ ⊕ ℕ, q s * w s * (b s : ℕ → ℝ) x) =
      ∑' n, (q (Sum.inl n) * w (Sum.inl n) * (b (Sum.inl n) : ℕ → ℝ) x +
        q (Sum.inr n) * w (Sum.inr n) * (b (Sum.inr n) : ℕ → ℝ) x) := by
  obtain ⟨C, hC0, hwC⟩ := hw
  have hqw : Memℓp (fun s ↦ q s * w s) 2 := by
    rw [memℓp_two_iff_summable_sq] at hq ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun s ↦ ?_) (hq.mul_right (C ^ 2))
    rw [mul_pow, ← sq_abs (w s), ← sq_abs C, abs_of_nonneg hC0]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hwC s) 2) (sq_nonneg _)
  exact (tsum_sum_eq_add_and_single
    (summable_mul_of_memℓp_two hqw (hilbertBasis_col_memℓp_sum b x))).2.2.2

private lemma tsum_sum_eq_single_of_col (b : HilbertBasis (ℕ ⊕ ℕ) ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    {w : ℕ ⊕ ℕ → ℝ} (hw : ∃ C, 0 ≤ C ∧ ∀ s, |w s| ≤ C) (x y : ℕ) :
    (∑' s : ℕ ⊕ ℕ, w s * (b s : ℕ → ℝ) x * (b s : ℕ → ℝ) y) =
      ∑' n, (w (Sum.inl n) * (b (Sum.inl n) : ℕ → ℝ) x * (b (Sum.inl n) : ℕ → ℝ) y +
        w (Sum.inr n) * (b (Sum.inr n) : ℕ → ℝ) x * (b (Sum.inr n) : ℕ → ℝ) y) := by
  obtain ⟨C, hC0, hwC⟩ := hw
  have hwx : Memℓp (fun s ↦ w s * (b s : ℕ → ℝ) x) 2 := by
    rw [memℓp_two_iff_summable_sq]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun s ↦ ?_)
      ((memℓp_two_iff_summable_sq.mp (hilbertBasis_col_memℓp_sum b x)).mul_left (C ^ 2))
    rw [mul_pow, ← sq_abs (w s), ← sq_abs C, abs_of_nonneg hC0]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hwC s) 2) (sq_nonneg _)
  exact (tsum_sum_eq_add_and_single
    (summable_mul_of_memℓp_two hwx (hilbertBasis_col_memℓp_sum b y))).2.2.2

private lemma factor_tsum_left_right (a b : ℝ) (f : ℕ → ℝ) :
    (∑' n, a * f n * b) = a * (∑' n, f n) * b := by
  rw [tsum_mul_right, tsum_mul_left]

private lemma mul_add_tsum_mul_right (a b : ℝ) (f g : ℕ → ℝ) :
    a * ((∑' n, f n) + (∑' n, g n)) * b = (∑' n, a * f n * b) + (∑' n, a * g n * b) := by
  rw [mul_add, add_mul, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_right, ← tsum_mul_right]

private lemma twoComponent_ev_bounds (hBD : IsNatContBDRates B D)
    (hBDm : IsNatContBDRates Bminus Dminus) (hα : 0 < α)
    (hprod : ∀ x, B x * D (x + 1) = α ^ 2 * (Bminus x * Dminus (x + 1)))
    (hsum : ∀ x, B x + D x + α * (Bminus x + Dminus x) = β) (hM : ∀ x, B x + D x ≤ M)
    (hP_zero : ∀ x, P 0 x = 1) (hP_eval0 : ∀ n, P n 0 = 1)
    (hP_eig : ∀ n x, natDiffOp B D (P n) x = E n * P n x)
    (hPm_eval0 : ∀ n, Pminus n 0 = 1)
    (hPm_eig : ∀ n x, natDiffOp Bminus Dminus (Pminus n) x = Eminus n * Pminus n x)
    (hE_zero : E 0 = 0) (hE_pos : ∀ n, 1 ≤ n → 0 < E n) (hE_sep : ∀ n m, E n ≠ β - α * Eminus m)
    (hd_pos : ∀ n, 0 < d n) (hφ_mem : ∀ n, Memℓp (fun x ↦ natPhi0 B D x * P n x) 2)
    (hφm_mem : ∀ n, Memℓp (fun x ↦ natPhi0Minus Bminus Dminus x * Pminus n x) 2) :
    (∀ n, 0 < β - α * Eminus n ∧ β - α * Eminus n ≤ 2 * M) ∧
    (∀ s, 0 ≤ Sum.elim E (fun m ↦ β - α * Eminus m) s) ∧
    (∀ s, Sum.elim E (fun m ↦ β - α * Eminus m) s ≤ 2 * M) ∧
    (∀ s, s ≠ Sum.inl 0 → 0 < Sum.elim E (fun m ↦ β - α * Eminus m) s) := by
  have hE'_bnd := natTwoComponent_partner_eigenvalue_bounds hBD hBDm hα hprod hsum hM hP_zero
    hPm_eval0 hPm_eig hE_zero hE_sep hφ_mem hφm_mem
  refine ⟨hE'_bnd, ?_, ?_, ?_⟩
  · rintro (n | m)
    · rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
      · simp [hE_zero]
      · exact (hE_pos n hn).le
    · exact (hE'_bnd m).1.le
  · rintro (n | m)
    · exact (hBD.eigenvalue_mem_Icc_of_natSymHamiltonianOp hM
        (ψ := fun x ↦ d n * natPhi0 B D x * P n x) (E := E n)
        (by
          rw [memℓp_two_iff_summable_sq, show (fun x ↦ (d n * natPhi0 B D x * P n x) ^ 2) =
            fun x ↦ (d n) ^ 2 * (natPhi0 B D x * P n x) ^ 2 from funext fun x ↦ by ring]
          exact (memℓp_two_iff_summable_sq.mp (hφ_mem n)).mul_left _)
        (fun h0 ↦ by have h00 := congrFun h0 0; simp [hP_eval0 n, (hd_pos n).ne'] at h00)
        (fun z ↦ by
          rw [show (fun w ↦ d n * natPhi0 B D w * P n w) = fun w ↦ d n * (natPhi0 B D w * P n w)
              from funext fun w ↦ by ring,
            natSymHamiltonianOp_const_mul, hBD.natSymHamiltonianOp_natPhi0_mul, hP_eig n z]
          ring)).2
    · exact (hE'_bnd m).2
  · rintro (n | m) hne
    · exact hE_pos n (Nat.one_le_iff_ne_zero.mpr fun h ↦ hne (congrArg Sum.inl h))
    · exact (hE'_bnd m).1

/-- **Theorem 5.1 (`\label{theo51}` — Continuous-Time Two-Component IVP and Transition Kernel)**:
establishes `\eqref{cBDsolqM}`, `\eqref{cnqM}`, Kolmogorov forward `HasDerivAt`, probability
conservation (`c 0 = 1`, `IsNatProbDist (P_ct t)`), `\eqref{qMdualtranprob}` for `t ≥ 0`, and
asymptotic convergence to `natStationaryDist B D x`. -/
theorem natTwoComponent_contBD_ivp (hBD : IsNatContBDRates B D)
    (hBDm : IsNatContBDRates Bminus Dminus) (hα : 0 < α)
    (hprod : ∀ x, B x * D (x + 1) = α ^ 2 * (Bminus x * Dminus (x + 1)))
    (hsum : ∀ x, B x + D x + α * (Bminus x + Dminus x) = β)
    (hP_zero : ∀ x, P 0 x = 1) (hP_eval0 : ∀ n, P n 0 = 1)
    (hP_eig : ∀ n x, natDiffOp B D (P n) x = E n * P n x)
    (hPm_eval0 : ∀ n, Pminus n 0 = 1)
    (hPm_eig : ∀ n x, natDiffOp Bminus Dminus (Pminus n) x = Eminus n * Pminus n x)
    (hE_zero : E 0 = 0) (hE_pos : ∀ n, 1 ≤ n → 0 < E n) (hE_inj : Function.Injective E)
    (hEm_inj : Function.Injective Eminus) (hE_sep : ∀ n m, E n ≠ β - α * Eminus m)
    (hd_pos : ∀ n, 0 < d n) (hdm_pos : ∀ n, 0 < dminus n)
    (hφ_mem : ∀ n, Memℓp (fun x ↦ natPhi0 B D x * P n x) 2)
    (hφ_norm : ∀ n, (d n) ^ 2 * (∑' x, (natPhi0 B D x * P n x) ^ 2) = 1)
    (hφm_mem : ∀ n, Memℓp (fun x ↦ natPhi0Minus Bminus Dminus x * Pminus n x) 2)
    (hφm_norm : ∀ n, (dminus n) ^ 2 * (∑' x, (natPhi0Minus Bminus Dminus x * Pminus n x) ^ 2) = 1)
    (hd_sum : Summable (fun n ↦ (d n) ^ 2)) (hdm_sum : Summable (fun n ↦ (dminus n) ^ 2))
    (hd_part : (∑' n, (d n) ^ 2) + (∑' n, (dminus n) ^ 2) = 1) :
    let φhat : ℕ → ℕ → ℝ := fun n x ↦ d n * natPhi0 B D x * P n x;
    let φhat_m : ℕ → ℕ → ℝ := fun n x ↦ dminus n * natPhi0Minus Bminus Dminus x * Pminus n x;
    let E' : ℕ → ℝ := fun n ↦ β - α * Eminus n;
    let K_ct : ℝ → ℕ → ℕ → ℝ := fun t x y ↦
      φhat 0 x * (φhat 0 y)⁻¹ *
        ∑' n, (Real.exp (-E n * t) * φhat n x * φhat n y +
          Real.exp (-E' n * t) * φhat_m n x * φhat_m n y);
    (∀ n, 0 < E' n ∧ E' n ≤ 2 * β) ∧
    (∀ {p₀ : ℕ → ℝ}, Memℓp (fun y ↦ p₀ y / φhat 0 y) 2 →
      let c : ℕ → ℝ := fun n ↦ ∑' y, φhat n y * (p₀ y / φhat 0 y);
      let c_m : ℕ → ℝ := fun n ↦ ∑' y, φhat_m n y * (p₀ y / φhat 0 y);
      let P_ct : ℝ → ℕ → ℝ := fun t x ↦
        φhat 0 x * ∑' n, (c n * Real.exp (-E n * t) * φhat n x +
          c_m n * Real.exp (-E' n * t) * φhat_m n x);
      (∀ x, P_ct 0 x = p₀ x) ∧
      (∀ t ≥ 0, ∀ x, HasDerivAt (fun s ↦ P_ct s x)
        (natMarkovStep (natContBDKernel B D) (P_ct t) x) t) ∧
      (∀ t ≥ 0, HasSum (P_ct t) (c 0)) ∧
      ((∀ y, 0 ≤ p₀ y) → ∀ t ≥ 0, ∀ x, 0 ≤ P_ct t x) ∧
      (∀ x, Tendsto (fun t ↦ P_ct t x) atTop (𝓝 (c 0 * natStationaryDist B D x))) ∧
      (IsNatProbDist p₀ → c 0 = 1 ∧ (∀ t ≥ 0, IsNatProbDist (P_ct t)) ∧
        ∀ x, Tendsto (fun t ↦ P_ct t x) atTop (𝓝 (natStationaryDist B D x)))) ∧
    (∀ x y, K_ct 0 x y = if x = y then 1 else 0) ∧
    (∀ t ≥ 0, IsNatColStochastic (K_ct t)) ∧
    (∀ t ≥ 0, ∀ x y, HasDerivAt (fun s ↦ K_ct s x y)
      (natMarkovStep (natContBDKernel B D) (fun z ↦ K_ct t z y) x) t) ∧
    (∀ x y, Tendsto (fun t ↦ K_ct t x y) atTop (𝓝 (natStationaryDist B D x))) := by
  intro φhat φhat_m E' K_ct
  obtain ⟨_, hB_le, _⟩ := natTwoComponent_rate_bounds hBD hBDm hα hsum
  obtain ⟨b, hb_inl, hb_inr, heig, hphi0_sum, _, hb_zero⟩ :=
    twoComponent_hilbertBasis_setup hBD hBDm hα hprod hsum hP_zero hP_eval0 hP_eig hPm_eval0
      hPm_eig hE_inj hEm_inj hE_sep hd_pos hdm_pos hφ_mem hφ_norm hφm_mem hφm_norm hd_sum
      hdm_sum hd_part
  obtain ⟨hE'_bnd, hev_nn, hev_le, hev_pos⟩ :=
    twoComponent_ev_bounds hBD hBDm hα hprod hsum hB_le hP_zero hP_eval0 hP_eig hPm_eval0 hPm_eig
      hE_zero hE_pos hE_sep hd_pos hφ_mem hφm_mem
  obtain ⟨_, hivp, hK0, hKstoch, hKode, hKlim⟩ :=
    natContBD_ivp_of_hilbertBasis hBD hB_le b heig hb_zero hphi0_sum hE_zero hev_pos
  have hw_exp : ∀ t : ℝ, ∃ C, 0 ≤ C ∧ ∀ s, |Real.exp (-Sum.elim E E' s * t)| ≤ C := fun t ↦ by
    refine ⟨Real.exp (2 * β * |t|), (Real.exp_pos _).le, fun s ↦ ?_⟩
    rw [abs_of_pos (Real.exp_pos _)]
    have hs := hev_le s
    exact Real.exp_le_exp.mpr (by have := neg_le_abs t; nlinarith [hev_nn s, abs_nonneg t])
  have hK_eq : ∀ t x y,
      (fun x ↦ (b (Sum.inl 0) : ℕ → ℝ) x) x * ((fun x ↦ (b (Sum.inl 0) : ℕ → ℝ) x) y)⁻¹ *
        ∑' s : ℕ ⊕ ℕ, Real.exp (-Sum.elim E E' s * t) * (b s : ℕ → ℝ) x * (b s : ℕ → ℝ) y =
      K_ct t x y := fun t x y ↦ by
    rw [tsum_sum_eq_single_of_col b (hw_exp t) x y]; simp only [hb_inl, hb_inr]; rfl
  refine ⟨hE'_bnd, ?_, fun x y ↦ hK_eq 0 x y ▸ hK0 x y,
    fun t ht ↦ (funext₂ (hK_eq t)) ▸ hKstoch t ht, fun t ht x y ↦ ?_,
    fun x y ↦ (hKlim x y).congr (fun t ↦ hK_eq t x y)⟩
  · intro p₀ hp₀ c c_m P_ct
    have hp₀' : Memℓp (fun y ↦ p₀ y / (fun x ↦ (b (Sum.inl 0) : ℕ → ℝ) x) y) 2 := by
      simpa only [hb_inl 0] using hp₀
    have hc_mem := memℓp_two_sum_coeff b hp₀'
    have hP_eq : ∀ t x,
        (fun x ↦ (b (Sum.inl 0) : ℕ → ℝ) x) x * ∑' s : ℕ ⊕ ℕ,
          (∑' y, (b s : ℕ → ℝ) y * (p₀ y / (fun x ↦ (b (Sum.inl 0) : ℕ → ℝ) x) y)) *
            Real.exp (-Sum.elim E E' s * t) * (b s : ℕ → ℝ) x = P_ct t x := fun t x ↦ by
      rw [tsum_sum_eq_single_of_memℓp b hc_mem (hw_exp t) x]; simp only [hb_inl, hb_inr]; rfl
    obtain ⟨hinit, hode, hmass, hnonneg, hlim_gen, hprob⟩ := hivp hp₀'
    have hc0_eq :
        (∑' y, (b (Sum.inl 0) : ℕ → ℝ) y * (p₀ y / (fun x ↦ (b (Sum.inl 0) : ℕ → ℝ) x) y)) =
          c 0 := by simp only [hb_inl 0]; rfl
    refine ⟨fun x ↦ (hP_eq 0 x).symm.trans (hinit x), fun t ht x ↦ ?_,
      fun t ht ↦ hc0_eq ▸ ((funext (hP_eq t)) ▸ hmass t ht),
      fun hp₀_nn t ht x ↦ hP_eq t x ▸ hnonneg hp₀_nn t ht x,
      fun x ↦ hc0_eq ▸ (hlim_gen x).congr (fun t ↦ hP_eq t x), fun hp₀_prob ↦ ?_⟩
    · exact ((hode t ht x).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ (hP_eq s x).symm)).congr_deriv
        (congrArg (fun f ↦ natMarkovStep (natContBDKernel B D) f x) (funext (hP_eq t)))
    · obtain ⟨hc0', hprob_t, hlim'⟩ := hprob hp₀_prob
      exact ⟨hc0_eq ▸ hc0', fun t ht ↦ (funext (hP_eq t)) ▸ hprob_t t ht,
        fun x ↦ (hlim' x).congr (fun t ↦ hP_eq t x)⟩
  · exact ((hKode t ht x y).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (hK_eq s x y).symm)).congr_deriv
      (congrArg (fun f ↦ natMarkovStep (natContBDKernel B D) f x) (funext fun z ↦ hK_eq t z y))

/-- Unconditional finitely supported initial-law corollary of Theorem 5.1. -/
theorem natTwoComponent_contBD_ivp_of_support_finite (hBD : IsNatContBDRates B D)
    (hBDm : IsNatContBDRates Bminus Dminus) (hα : 0 < α)
    (hprod : ∀ x, B x * D (x + 1) = α ^ 2 * (Bminus x * Dminus (x + 1)))
    (hsum : ∀ x, B x + D x + α * (Bminus x + Dminus x) = β)
    (hP_zero : ∀ x, P 0 x = 1) (hP_eval0 : ∀ n, P n 0 = 1)
    (hP_eig : ∀ n x, natDiffOp B D (P n) x = E n * P n x)
    (hPm_eval0 : ∀ n, Pminus n 0 = 1)
    (hPm_eig : ∀ n x, natDiffOp Bminus Dminus (Pminus n) x = Eminus n * Pminus n x)
    (hE_zero : E 0 = 0) (hE_pos : ∀ n, 1 ≤ n → 0 < E n) (hE_inj : Function.Injective E)
    (hEm_inj : Function.Injective Eminus) (hE_sep : ∀ n m, E n ≠ β - α * Eminus m)
    (hd_pos : ∀ n, 0 < d n) (hdm_pos : ∀ n, 0 < dminus n)
    (hφ_mem : ∀ n, Memℓp (fun x ↦ natPhi0 B D x * P n x) 2)
    (hφ_norm : ∀ n, (d n) ^ 2 * (∑' x, (natPhi0 B D x * P n x) ^ 2) = 1)
    (hφm_mem : ∀ n, Memℓp (fun x ↦ natPhi0Minus Bminus Dminus x * Pminus n x) 2)
    (hφm_norm : ∀ n, (dminus n) ^ 2 * (∑' x, (natPhi0Minus Bminus Dminus x * Pminus n x) ^ 2) = 1)
    (hd_sum : Summable (fun n ↦ (d n) ^ 2)) (hdm_sum : Summable (fun n ↦ (dminus n) ^ 2))
    (hd_part : (∑' n, (d n) ^ 2) + (∑' n, (dminus n) ^ 2) = 1)
    {p₀ : ℕ → ℝ} (hp₀_prob : IsNatProbDist p₀) (hp₀_fin : (Function.support p₀).Finite) :
    let φhat : ℕ → ℕ → ℝ := fun n x ↦ d n * natPhi0 B D x * P n x;
    let φhat_m : ℕ → ℕ → ℝ := fun n x ↦ dminus n * natPhi0Minus Bminus Dminus x * Pminus n x;
    let E' : ℕ → ℝ := fun n ↦ β - α * Eminus n;
    let c : ℕ → ℝ := fun n ↦ ∑' y, φhat n y * (p₀ y / φhat 0 y);
    let c_m : ℕ → ℝ := fun n ↦ ∑' y, φhat_m n y * (p₀ y / φhat 0 y);
    let P_ct : ℝ → ℕ → ℝ := fun t x ↦
      φhat 0 x * ∑' n, (c n * Real.exp (-E n * t) * φhat n x +
        c_m n * Real.exp (-E' n * t) * φhat_m n x);
    c 0 = 1 ∧ (∀ x, P_ct 0 x = p₀ x) ∧
      (∀ t ≥ 0, ∀ x, HasDerivAt (fun s ↦ P_ct s x)
        (natMarkovStep (natContBDKernel B D) (P_ct t) x) t) ∧
      (∀ t ≥ 0, IsNatProbDist (P_ct t)) ∧
      (∀ x, Tendsto (fun t ↦ P_ct t x) atTop (𝓝 (natStationaryDist B D x))) := by
  obtain ⟨hinit, hode, _, _, _, hprob⟩ :=
    (natTwoComponent_contBD_ivp hBD hBDm hα hprod hsum hP_zero hP_eval0 hP_eig hPm_eval0 hPm_eig
      hE_zero hE_pos hE_inj hEm_inj hE_sep hd_pos hdm_pos hφ_mem hφ_norm hφm_mem hφm_norm hd_sum
      hdm_sum hd_part).2.1 (memℓp_two_div_of_support_finite hp₀_fin)
  exact ⟨(hprob hp₀_prob).1, hinit, hode, (hprob hp₀_prob).2.1, (hprob hp₀_prob).2.2⟩

/-- **Theorem 5.2 (`\label{theo52}` — Discrete-Time Two-Component IVP and Transition Kernel)**:
for `0 < t_S` and `t_S * M < 1` (with `∀ x, B x + D x ≤ M`), establishes `|\kappa(n)| < 1`
(`n ≥ 1`), `|\kappa^{(-)}(n)| < 1`, `\eqref{DTcBDsolqM}`, `\eqref{DTqMdualtranprob}`, probability
conservation, and convergence as `ℓ → ∞` to `natStationaryDist B D x`. -/
theorem natTwoComponent_discreteBD_ivp (hBD : IsNatContBDRates B D)
    (hBDm : IsNatContBDRates Bminus Dminus) (hα : 0 < α)
    (hprod : ∀ x, B x * D (x + 1) = α ^ 2 * (Bminus x * Dminus (x + 1)))
    (hsum : ∀ x, B x + D x + α * (Bminus x + Dminus x) = β) (hM : ∀ x, B x + D x ≤ M)
    {t_S : ℝ} (ht : 0 < t_S) (htM : t_S * M < 1)
    (hP_zero : ∀ x, P 0 x = 1) (hP_eval0 : ∀ n, P n 0 = 1)
    (hP_eig : ∀ n x, natDiffOp B D (P n) x = E n * P n x)
    (hPm_eval0 : ∀ n, Pminus n 0 = 1)
    (hPm_eig : ∀ n x, natDiffOp Bminus Dminus (Pminus n) x = Eminus n * Pminus n x)
    (hE_zero : E 0 = 0) (hE_pos : ∀ n, 1 ≤ n → 0 < E n) (hE_inj : Function.Injective E)
    (hEm_inj : Function.Injective Eminus) (hE_sep : ∀ n m, E n ≠ β - α * Eminus m)
    (hd_pos : ∀ n, 0 < d n) (hdm_pos : ∀ n, 0 < dminus n)
    (hφ_mem : ∀ n, Memℓp (fun x ↦ natPhi0 B D x * P n x) 2)
    (hφ_norm : ∀ n, (d n) ^ 2 * (∑' x, (natPhi0 B D x * P n x) ^ 2) = 1)
    (hφm_mem : ∀ n, Memℓp (fun x ↦ natPhi0Minus Bminus Dminus x * Pminus n x) 2)
    (hφm_norm : ∀ n, (dminus n) ^ 2 * (∑' x, (natPhi0Minus Bminus Dminus x * Pminus n x) ^ 2) = 1)
    (hd_sum : Summable (fun n ↦ (d n) ^ 2)) (hdm_sum : Summable (fun n ↦ (dminus n) ^ 2))
    (hd_part : (∑' n, (d n) ^ 2) + (∑' n, (dminus n) ^ 2) = 1) :
    let L := natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z);
    let φhat : ℕ → ℕ → ℝ := fun n x ↦ d n * natPhi0 B D x * P n x;
    let φhat_m : ℕ → ℕ → ℝ := fun n x ↦ dminus n * natPhi0Minus Bminus Dminus x * Pminus n x;
    let E' : ℕ → ℝ := fun n ↦ β - α * Eminus n;
    let κ : ℕ → ℝ := fun n ↦ 1 - t_S * E n;
    let κ_m : ℕ → ℝ := fun n ↦ 1 - t_S * E' n;
    (κ 0 = 1 ∧ (∀ n, 1 ≤ n → |κ n| < 1) ∧ ∀ n, |κ_m n| < 1) ∧
    (∀ {p₀ : ℕ → ℝ}, Memℓp (fun y ↦ p₀ y / φhat 0 y) 2 →
      let c : ℕ → ℝ := fun n ↦ ∑' y, φhat n y * (p₀ y / φhat 0 y);
      let c_m : ℕ → ℝ := fun n ↦ ∑' y, φhat_m n y * (p₀ y / φhat 0 y);
      (∀ ℓ x, (natMarkovStep L)^[ℓ] p₀ x =
        φhat 0 x * ∑' n, (c n * (κ n) ^ ℓ * φhat n x + c_m n * (κ_m n) ^ ℓ * φhat_m n x)) ∧
      (∀ x, Tendsto (fun ℓ ↦ (natMarkovStep L)^[ℓ] p₀ x) atTop
        (𝓝 (c 0 * natStationaryDist B D x))) ∧
      (IsNatProbDist p₀ → c 0 = 1 ∧ (∀ ℓ, IsNatProbDist ((natMarkovStep L)^[ℓ] p₀)) ∧
        ∀ x, Tendsto (fun ℓ ↦ (natMarkovStep L)^[ℓ] p₀ x) atTop
          (𝓝 (natStationaryDist B D x)))) ∧
    (∀ ℓ x y, natMarkovKernelPow L ℓ x y =
      φhat 0 x * (φhat 0 y)⁻¹ *
        ∑' n, ((κ n) ^ ℓ * φhat n x * φhat n y + (κ_m n) ^ ℓ * φhat_m n x * φhat_m n y)) ∧
    (∀ x y, Tendsto (fun ℓ ↦ natMarkovKernelPow L ℓ x y) atTop (𝓝 (natStationaryDist B D x))) := by
  intro L φhat φhat_m E' κ κ_m
  obtain ⟨b, hb_inl, hb_inr, heig, hphi0_sum, _, hb_zero⟩ :=
    twoComponent_hilbertBasis_setup hBD hBDm hα hprod hsum hP_zero hP_eval0 hP_eig hPm_eval0
      hPm_eig hE_inj hEm_inj hE_sep hd_pos hdm_pos hφ_mem hφ_norm hφm_mem hφm_norm hd_sum
      hdm_sum hd_part
  obtain ⟨_, _, _, hev_pos⟩ :=
    twoComponent_ev_bounds hBD hBDm hα hprod hsum hM hP_zero hP_eval0 hP_eig hPm_eval0 hPm_eig
      hE_zero hE_pos hE_sep hd_pos hφ_mem hφm_mem
  obtain ⟨⟨_, hκ_strict⟩, _, hivp, hker, hlim⟩ :=
    natDiscreteBD_ivp_of_hilbertBasis hBD hM ht htM b heig hb_zero hphi0_sum hE_zero hev_pos
  have hκ_le : ∀ s : ℕ ⊕ ℕ, |1 - t_S * Sum.elim E E' s| ≤ 1 := fun s ↦ by
    rcases eq_or_ne s (Sum.inl 0) with rfl | hne
    · simp [hE_zero]
    · exact (hκ_strict s hne).le
  have hw : ∀ ℓ : ℕ, ∃ C, 0 ≤ C ∧ ∀ s, |(1 - t_S * Sum.elim E E' s) ^ ℓ| ≤ C := fun ℓ ↦
    ⟨1, zero_le_one, fun s ↦ by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hκ_le s)⟩
  refine ⟨⟨by simp [κ, hE_zero],
    fun n hn ↦ hκ_strict (Sum.inl n) (fun h ↦ by cases h; omega),
    fun n ↦ hκ_strict (Sum.inr n) (by simp)⟩, ?_, ?_, hlim⟩
  · intro p₀ hp₀ c c_m
    have hp₀' : Memℓp (fun y ↦ p₀ y / (fun x ↦ (b (Sum.inl 0) : ℕ → ℝ) x) y) 2 := by
      simpa only [hb_inl 0] using hp₀
    have hc_mem := memℓp_two_sum_coeff b hp₀'
    obtain ⟨hiter, hlim_gen, hprob⟩ := hivp hp₀'
    have hc0_eq :
        (∑' y, (b (Sum.inl 0) : ℕ → ℝ) y * (p₀ y / (fun x ↦ (b (Sum.inl 0) : ℕ → ℝ) x) y)) =
          c 0 := by simp only [hb_inl 0]; rfl
    refine ⟨fun ℓ x ↦ ?_, fun x ↦ hc0_eq ▸ hlim_gen x, fun hp₀_prob ↦ ?_⟩
    · rw [hiter ℓ x, tsum_sum_eq_single_of_memℓp b hc_mem (hw ℓ) x]
      simp only [hb_inl, hb_inr]; rfl
    · obtain ⟨hc0', hprob_l, hlim'⟩ := hprob hp₀_prob
      exact ⟨hc0_eq ▸ hc0', hprob_l, hlim'⟩
  · intro ℓ x y
    rw [hker ℓ x y, tsum_sum_eq_single_of_col b (hw ℓ) x y]
    simp only [hb_inl, hb_inr]; rfl

/-- Unconditional finitely supported initial-law corollary of Theorem 5.2. -/
theorem natTwoComponent_discreteBD_ivp_of_support_finite (hBD : IsNatContBDRates B D)
    (hBDm : IsNatContBDRates Bminus Dminus) (hα : 0 < α)
    (hprod : ∀ x, B x * D (x + 1) = α ^ 2 * (Bminus x * Dminus (x + 1)))
    (hsum : ∀ x, B x + D x + α * (Bminus x + Dminus x) = β) (hM : ∀ x, B x + D x ≤ M)
    {t_S : ℝ} (ht : 0 < t_S) (htM : t_S * M < 1)
    (hP_zero : ∀ x, P 0 x = 1) (hP_eval0 : ∀ n, P n 0 = 1)
    (hP_eig : ∀ n x, natDiffOp B D (P n) x = E n * P n x)
    (hPm_eval0 : ∀ n, Pminus n 0 = 1)
    (hPm_eig : ∀ n x, natDiffOp Bminus Dminus (Pminus n) x = Eminus n * Pminus n x)
    (hE_zero : E 0 = 0) (hE_pos : ∀ n, 1 ≤ n → 0 < E n) (hE_inj : Function.Injective E)
    (hEm_inj : Function.Injective Eminus) (hE_sep : ∀ n m, E n ≠ β - α * Eminus m)
    (hd_pos : ∀ n, 0 < d n) (hdm_pos : ∀ n, 0 < dminus n)
    (hφ_mem : ∀ n, Memℓp (fun x ↦ natPhi0 B D x * P n x) 2)
    (hφ_norm : ∀ n, (d n) ^ 2 * (∑' x, (natPhi0 B D x * P n x) ^ 2) = 1)
    (hφm_mem : ∀ n, Memℓp (fun x ↦ natPhi0Minus Bminus Dminus x * Pminus n x) 2)
    (hφm_norm : ∀ n, (dminus n) ^ 2 * (∑' x, (natPhi0Minus Bminus Dminus x * Pminus n x) ^ 2) = 1)
    (hd_sum : Summable (fun n ↦ (d n) ^ 2)) (hdm_sum : Summable (fun n ↦ (dminus n) ^ 2))
    (hd_part : (∑' n, (d n) ^ 2) + (∑' n, (dminus n) ^ 2) = 1)
    {p₀ : ℕ → ℝ} (hp₀_prob : IsNatProbDist p₀) (hp₀_fin : (Function.support p₀).Finite) :
    let L := natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z);
    let φhat : ℕ → ℕ → ℝ := fun n x ↦ d n * natPhi0 B D x * P n x;
    let φhat_m : ℕ → ℕ → ℝ := fun n x ↦ dminus n * natPhi0Minus Bminus Dminus x * Pminus n x;
    let E' : ℕ → ℝ := fun n ↦ β - α * Eminus n;
    let κ : ℕ → ℝ := fun n ↦ 1 - t_S * E n;
    let κ_m : ℕ → ℝ := fun n ↦ 1 - t_S * E' n;
    let c : ℕ → ℝ := fun n ↦ ∑' y, φhat n y * (p₀ y / φhat 0 y);
    let c_m : ℕ → ℝ := fun n ↦ ∑' y, φhat_m n y * (p₀ y / φhat 0 y);
    c 0 = 1 ∧
      (∀ ℓ x, (natMarkovStep L)^[ℓ] p₀ x =
        φhat 0 x * ∑' n, (c n * (κ n) ^ ℓ * φhat n x + c_m n * (κ_m n) ^ ℓ * φhat_m n x)) ∧
      (∀ ℓ, IsNatProbDist ((natMarkovStep L)^[ℓ] p₀)) ∧
      (∀ x, Tendsto (fun ℓ ↦ (natMarkovStep L)^[ℓ] p₀ x) atTop (𝓝 (natStationaryDist B D x))) := by
  obtain ⟨hiter, _, hprob⟩ :=
    (natTwoComponent_discreteBD_ivp hBD hBDm hα hprod hsum hM ht htM hP_zero hP_eval0 hP_eig
      hPm_eval0 hPm_eig hE_zero hE_pos hE_inj hEm_inj hE_sep hd_pos hdm_pos hφ_mem hφ_norm hφm_mem
      hφm_norm hd_sum hdm_sum hd_part).2.1 (memℓp_two_div_of_support_finite hp₀_fin)
  exact ⟨(hprob hp₀_prob).1, hiter, (hprob hp₀_prob).2.1, (hprob hp₀_prob).2.2⟩

/-- **Theorem 5.3 (`\label{theoSpe2}` — Two-Component Spectral Representations)**:
establishes `\eqref{Hspe2}` and the spectral expansions of `natContBDKernel B D x y` and
`natDiscreteBDKernel (t_S * B) (t_S * D) x y` in both the orthonormal `(\hat\phi, \hat\phi^{(-)})`
form (`lines 1184–1186, 1194–1196`) and the polynomial `(P, P^{(-)})` form
(`lines 1188–1192, 1198–1202`). -/
theorem natTwoComponent_spectral_representations (hBD : IsNatContBDRates B D)
    (hBDm : IsNatContBDRates Bminus Dminus) (hα : 0 < α)
    (hprod : ∀ x, B x * D (x + 1) = α ^ 2 * (Bminus x * Dminus (x + 1)))
    (hsum : ∀ x, B x + D x + α * (Bminus x + Dminus x) = β)
    (hP_zero : ∀ x, P 0 x = 1) (hP_eval0 : ∀ n, P n 0 = 1)
    (hP_eig : ∀ n x, natDiffOp B D (P n) x = E n * P n x)
    (hPm_eval0 : ∀ n, Pminus n 0 = 1)
    (hPm_eig : ∀ n x, natDiffOp Bminus Dminus (Pminus n) x = Eminus n * Pminus n x)
    (hE_inj : Function.Injective E) (hEm_inj : Function.Injective Eminus)
    (hE_sep : ∀ n m, E n ≠ β - α * Eminus m)
    (hd_pos : ∀ n, 0 < d n) (hdm_pos : ∀ n, 0 < dminus n)
    (hφ_mem : ∀ n, Memℓp (fun x ↦ natPhi0 B D x * P n x) 2)
    (hφ_norm : ∀ n, (d n) ^ 2 * (∑' x, (natPhi0 B D x * P n x) ^ 2) = 1)
    (hφm_mem : ∀ n, Memℓp (fun x ↦ natPhi0Minus Bminus Dminus x * Pminus n x) 2)
    (hφm_norm : ∀ n, (dminus n) ^ 2 * (∑' x, (natPhi0Minus Bminus Dminus x * Pminus n x) ^ 2) = 1)
    (hd_sum : Summable (fun n ↦ (d n) ^ 2)) (hdm_sum : Summable (fun n ↦ (dminus n) ^ 2))
    (hd_part : (∑' n, (d n) ^ 2) + (∑' n, (dminus n) ^ 2) = 1) (t_S : ℝ) (x y : ℕ) :
    let φhat : ℕ → ℕ → ℝ := fun n z ↦ d n * natPhi0 B D z * P n z;
    let φhat_m : ℕ → ℕ → ℝ := fun n z ↦ dminus n * natPhi0Minus Bminus Dminus z * Pminus n z;
    let E' : ℕ → ℝ := fun n ↦ β - α * Eminus n;
    let κ : ℕ → ℝ := fun n ↦ 1 - t_S * E n;
    let κ_m : ℕ → ℝ := fun n ↦ 1 - t_S * E' n;
    let W_m : ℕ → ℕ → ℝ := fun x y ↦
      (natPhi0 B D x * natPhi0Minus Bminus Dminus x) *
        (natPhi0Minus Bminus Dminus y / natPhi0 B D y);
    (natSymHamiltonianEntry B D x y =
      (∑' n, E n * φhat n x * φhat n y) + (∑' n, E' n * φhat_m n x * φhat_m n y)) ∧
    (natContBDKernel B D x y =
      -φhat 0 x * ((∑' n, E n * φhat n x * φhat n y) +
        (∑' n, E' n * φhat_m n x * φhat_m n y)) * (φhat 0 y)⁻¹) ∧
    (natContBDKernel B D x y =
      -natStationaryDist B D x * (∑' n, E n * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y) -
        W_m x y * ∑' n, E' n * (dminus n) ^ 2 * Pminus n x * Pminus n y) ∧
    (natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z) x y =
      φhat 0 x * ((∑' n, κ n * φhat n x * φhat n y) +
        (∑' n, κ_m n * φhat_m n x * φhat_m n y)) * (φhat 0 y)⁻¹) ∧
    (natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z) x y =
      natStationaryDist B D x * (∑' n, κ n * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y) +
        W_m x y * ∑' n, κ_m n * (dminus n) ^ 2 * Pminus n x * Pminus n y) := by
  intro φhat φhat_m E' κ κ_m W_m
  obtain ⟨_, hB_le, _⟩ := natTwoComponent_rate_bounds hBD hBDm hα hsum
  obtain ⟨b, hb_inl, hb_inr, heig, hphi0_sum, hd0_eq, hb_zero⟩ :=
    twoComponent_hilbertBasis_setup hBD hBDm hα hprod hsum hP_zero hP_eval0 hP_eig hPm_eval0
      hPm_eig hE_inj hEm_inj hE_sep hd_pos hdm_pos hφ_mem hφ_norm hφm_mem hφm_norm hd_sum
      hdm_sum hd_part
  obtain ⟨hH, _, hL⟩ := natBD_spectral_representations hBD hB_le b heig hb_zero hphi0_sum t_S x y
  have hZ : 0 < ∑' z, (natPhi0 B D z) ^ 2 := hBD.tsum_natPhi0_sq_pos hphi0_sum
  have hstat : natStationaryDist B D x = (d 0) ^ 2 * (natPhi0 B D x) ^ 2 := by
    rw [natStationaryDist_apply, hd0_eq, div_pow, one_pow, Real.sq_sqrt hZ.le, one_div_mul_eq_div]
  have hH_eq : natSymHamiltonianEntry B D x y =
      (∑' n, E n * φhat n x * φhat n y) + (∑' n, E' n * φhat_m n x * φhat_m n y) := by
    rw [← hH.tsum_eq, (tsum_sum_eq_add_and_single hH.summable).2.2.1]
    simp only [hb_inl, hb_inr]; rfl
  have hL_BD_1 : natContBDKernel B D x y =
      -φhat 0 x * ((∑' n, E n * φhat n x * φhat n y) +
        (∑' n, E' n * φhat_m n x * φhat_m n y)) * (φhat 0 y)⁻¹ := by
    rw [← hH_eq, hBD.natContBDKernel_eq_neg_natPhi0_mul x y]
    dsimp [φhat]; rw [hP_zero x, hP_zero y, mul_one, mul_one]
    field_simp [(hd_pos 0).ne', hBD.natPhi0_ne_zero y]
  have hL_1 : natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z) x y =
      φhat 0 x * ((∑' n, κ n * φhat n x * φhat n y) +
        (∑' n, κ_m n * φhat_m n x * φhat_m n y)) * (φhat 0 y)⁻¹ := by
    rw [← hL.tsum_eq, (tsum_sum_eq_add_and_single hL.summable).2.2.1]
    dsimp only; simp only [hb_inl, hb_inr]; rw [mul_add_tsum_mul_right]
    congr 1 <;> refine tsum_congr fun n ↦ by dsimp [κ, κ_m, E']; ring
  have hpoly_p : ∀ w : ℕ → ℝ,
      φhat 0 x * (∑' n, w n * φhat n x * φhat n y) * (φhat 0 y)⁻¹ =
      natStationaryDist B D x * ∑' n, w n * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y := fun w ↦ by
    rw [← factor_tsum_left_right, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp [φhat]; rw [hP_zero x, hP_zero y, mul_one, mul_one, hstat]
    field_simp [(hd_pos 0).ne', hBD.natPhi0_ne_zero y]
  have hpoly_m : ∀ w : ℕ → ℝ,
      φhat 0 x * (∑' n, w n * φhat_m n x * φhat_m n y) * (φhat 0 y)⁻¹ =
      W_m x y * ∑' n, w n * (dminus n) ^ 2 * Pminus n x * Pminus n y := fun w ↦ by
    rw [← factor_tsum_left_right, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp [φhat, φhat_m, W_m]; rw [hP_zero x, hP_zero y, mul_one, mul_one]
    field_simp [(hd_pos 0).ne', hBD.natPhi0_ne_zero y]
  refine ⟨hH_eq, hL_BD_1, ?_, hL_1, ?_⟩
  · rw [hL_BD_1, show -φhat 0 x * ((∑' n, E n * φhat n x * φhat n y) +
        (∑' n, E' n * φhat_m n x * φhat_m n y)) * (φhat 0 y)⁻¹ =
      -(φhat 0 x * (∑' n, E n * φhat n x * φhat n y) * (φhat 0 y)⁻¹) -
        φhat 0 x * (∑' n, E' n * φhat_m n x * φhat_m n y) * (φhat 0 y)⁻¹ by ring,
      hpoly_p E, hpoly_m E']; ring
  · rw [hL_1, show φhat 0 x * ((∑' n, κ n * φhat n x * φhat n y) +
        (∑' n, κ_m n * φhat_m n x * φhat_m n y)) * (φhat 0 y)⁻¹ =
      φhat 0 x * (∑' n, κ n * φhat n x * φhat n y) * (φhat 0 y)⁻¹ +
        φhat 0 x * (∑' n, κ_m n * φhat_m n x * φhat_m n y) * (φhat 0 y)⁻¹ by ring,
      hpoly_p κ, hpoly_m κ_m]

private lemma twoComponent_dual_params (hα : 0 < α)
    (hprod : ∀ x, B x * D (x + 1) = α ^ 2 * (Bminus x * Dminus (x + 1)))
    (hsum : ∀ x, B x + D x + α * (Bminus x + Dminus x) = β)
    (hE_sep : ∀ n m, E n ≠ β - α * Eminus m)
    (hφ_mem : ∀ n, Memℓp (fun x ↦ natPhi0 B D x * P n x) 2)
    (hφ_norm : ∀ n, (d n) ^ 2 * (∑' x, (natPhi0 B D x * P n x) ^ 2) = 1)
    (hφm_mem : ∀ n, Memℓp (fun x ↦ natPhi0Minus Bminus Dminus x * Pminus n x) 2)
    (hφm_norm : ∀ n, (dminus n) ^ 2 * (∑' x, (natPhi0Minus Bminus Dminus x * Pminus n x) ^ 2) = 1)
    (hd_part : (∑' n, (d n) ^ 2) + (∑' n, (dminus n) ^ 2) = 1) :
    (∀ z, Bminus z * Dminus (z + 1) = (α⁻¹) ^ 2 * (B z * D (z + 1))) ∧
    (∀ z, Bminus z + Dminus z + α⁻¹ * (B z + D z) = α⁻¹ * β) ∧
    (∀ m n, Eminus m ≠ α⁻¹ * β - α⁻¹ * E n) ∧
    (∀ n, Memℓp (fun x ↦ natPhi0 Bminus Dminus x * Pminus n x) 2) ∧
    (∀ n, (dminus n) ^ 2 * (∑' x, (natPhi0 Bminus Dminus x * Pminus n x) ^ 2) = 1) ∧
    (∀ n, Memℓp (fun x ↦ natPhi0Minus B D x * P n x) 2) ∧
    (∀ n, (d n) ^ 2 * (∑' x, (natPhi0Minus B D x * P n x) ^ 2) = 1) ∧
    (∑' n, (dminus n) ^ 2) + (∑' n, (d n) ^ 2) = 1 := by
  have hdual := natSymHamiltonianOp_intertwine_dual hα hprod hsum (fun _ ↦ 0) 0
  refine ⟨hdual.1, hdual.2.1, fun m n hEq ↦ hE_sep n m ?_,
    fun n ↦ memℓp_two_natPhi0Minus_mul_iff.mp (hφm_mem n),
    fun n ↦ by simpa only [mul_pow, natPhi0Minus_sq] using hφm_norm n,
    fun n ↦ memℓp_two_natPhi0Minus_mul_iff.mpr (hφ_mem n),
    fun n ↦ by simpa only [mul_pow, natPhi0Minus_sq] using hφ_norm n, by linarith⟩
  have hmul : α * Eminus m = α * (α⁻¹ * β - α⁻¹ * E n) := congrArg (α * ·) hEq
  field_simp [hα.ne'] at hmul; linarith

private lemma neg_one_pow_inv_eq (y : ℕ) : ((-1 : ℝ) ^ y)⁻¹ = (-1 : ℝ) ^ y :=
  inv_eq_of_mul_eq_one_right (neg_one_pow_mul_self y)

private lemma minus_coeff_tsum_eq {f g p₀ : ℕ → ℝ} :
    (∑' y, ((-1 : ℝ) ^ y * f y) * (p₀ y / ((-1 : ℝ) ^ y * g y))) =
      ∑' y, f y * (p₀ y / g y) := tsum_congr fun y ↦ by
  rw [div_eq_mul_inv, mul_inv, neg_one_pow_inv_eq]
  have hpow := neg_one_pow_mul_self y
  calc
    (-1 : ℝ) ^ y * f y * (p₀ y * ((-1 : ℝ) ^ y * (g y)⁻¹))
      = ((-1 : ℝ) ^ y * (-1 : ℝ) ^ y) * (f y * (p₀ y * (g y)⁻¹)) := by ring
    _ = f y * (p₀ y * (g y)⁻¹) := by rw [hpow, one_mul]

private lemma minus_kernel_term_eq (g f₁ f₂ : ℕ → ℝ) (w₁ w₂ : ℝ) (x y : ℕ) :
    ((-1 : ℝ) ^ x * g x) * ((-1 : ℝ) ^ y * g y)⁻¹ *
      (w₁ * ((-1 : ℝ) ^ x * f₁ x) * ((-1 : ℝ) ^ y * f₁ y) +
        w₂ * ((-1 : ℝ) ^ x * f₂ x) * ((-1 : ℝ) ^ y * f₂ y)) =
      g x * (g y)⁻¹ * (w₁ * f₁ x * f₁ y + w₂ * f₂ x * f₂ y) := by
  rw [mul_inv, neg_one_pow_inv_eq]
  have hpx := neg_one_pow_mul_self x; have hpy := neg_one_pow_mul_self y
  calc
    (-1 : ℝ) ^ x * g x * ((-1 : ℝ) ^ y * (g y)⁻¹) *
        (w₁ * ((-1 : ℝ) ^ x * f₁ x) * ((-1 : ℝ) ^ y * f₁ y) +
          w₂ * ((-1 : ℝ) ^ x * f₂ x) * ((-1 : ℝ) ^ y * f₂ y))
      = ((-1 : ℝ) ^ x * (-1 : ℝ) ^ x) * ((-1 : ℝ) ^ y * (-1 : ℝ) ^ y) *
          (g x * (g y)⁻¹ * (w₁ * f₁ x * f₁ y + w₂ * f₂ x * f₂ y)) := by ring
    _ = g x * (g y)⁻¹ * (w₁ * f₁ x * f₁ y + w₂ * f₂ x * f₂ y) := by rw [hpx, hpy]; ring

private lemma minus_kernel_single_eq (g f : ℕ → ℝ) (w : ℝ) (x y : ℕ) :
    ((-1 : ℝ) ^ x * g x) * (w * ((-1 : ℝ) ^ x * f x) * ((-1 : ℝ) ^ y * f y)) *
        ((-1 : ℝ) ^ y * g y)⁻¹ = g x * (w * f x * f y) * (g y)⁻¹ := by
  rw [mul_inv, neg_one_pow_inv_eq]
  have hpx := neg_one_pow_mul_self x; have hpy := neg_one_pow_mul_self y
  calc
    (-1 : ℝ) ^ x * g x * (w * ((-1 : ℝ) ^ x * f x) * ((-1 : ℝ) ^ y * f y)) *
        ((-1 : ℝ) ^ y * (g y)⁻¹)
      = ((-1 : ℝ) ^ x * (-1 : ℝ) ^ x) * ((-1 : ℝ) ^ y * (-1 : ℝ) ^ y) *
          (g x * (w * f x * f y) * (g y)⁻¹) := by ring
    _ = g x * (w * f x * f y) * (g y)⁻¹ := by rw [hpx, hpy]; ring

private lemma minus_series_eq (g : ℕ → ℝ) (a b : ℕ → ℝ) (f₁ f₂ : ℕ → ℕ → ℝ) (x : ℕ) :
    ((-1 : ℝ) ^ x * g x) *
      ∑' n, (a n * ((-1 : ℝ) ^ x * f₁ n x) + b n * ((-1 : ℝ) ^ x * f₂ n x)) =
      g x * ∑' n, (a n * f₁ n x + b n * f₂ n x) := by
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hpow := neg_one_pow_mul_self x
  calc
    (-1 : ℝ) ^ x * g x * (a n * ((-1 : ℝ) ^ x * f₁ n x) + b n * ((-1 : ℝ) ^ x * f₂ n x))
      = ((-1 : ℝ) ^ x * (-1 : ℝ) ^ x) * (g x * (a n * f₁ n x + b n * f₂ n x)) := by ring
    _ = g x * (a n * f₁ n x + b n * f₂ n x) := by rw [hpow, one_mul]

private lemma neg_one_pow_mul_phi0_factor (a b : ℕ → ℝ) (c : ℝ) (x : ℕ) :
    c * a x * b x = (-1 : ℝ) ^ x * (c * ((-1 : ℝ) ^ x * a x) * b x) := by
  have hpow := neg_one_pow_mul_self x
  calc
    c * a x * b x = ((-1 : ℝ) ^ x * (-1 : ℝ) ^ x) * (c * a x * b x) := by rw [hpow, one_mul]
    _ = (-1 : ℝ) ^ x * (c * ((-1 : ℝ) ^ x * a x) * b x) := by ring

/-- **Theorem 5.4 (`\label{theo53}` — Partner Discrete-Time BD System `(B^{(-)}, D^{(-)})`)**:
deduces `\eqref{DTcBDsolqM-}`, `\eqref{cnqM-}`, `\eqref{DTqMdualtranprob-}`, `line 1231`,
probability conservation, and convergence to `natStationaryDist Bminus Dminus x` directly from
Theorems 5.2–5.3 applied to `(Bminus, Dminus)` with `(α⁻¹, α⁻¹ * β)`, cancelling `(-1)^x`
between `\phi_0^{(-)}(x) = (-1)^x \phi_0^{(B^{(-)}, D^{(-)})}(x)` and `(-1)^x \hat\phi_n(x)`. -/
theorem natTwoComponent_minus_discreteBD_ivp (hBD : IsNatContBDRates B D)
    (hBDm : IsNatContBDRates Bminus Dminus) (hα : 0 < α)
    (hprod : ∀ x, B x * D (x + 1) = α ^ 2 * (Bminus x * Dminus (x + 1)))
    (hsum : ∀ x, B x + D x + α * (Bminus x + Dminus x) = β)
    (hMm : ∀ x, Bminus x + Dminus x ≤ Mminus) {t_S : ℝ} (ht : 0 < t_S) (htM : t_S * Mminus < 1)
    (hP_eval0 : ∀ n, P n 0 = 1) (hP_eig : ∀ n x, natDiffOp B D (P n) x = E n * P n x)
    (hPm_zero : ∀ x, Pminus 0 x = 1) (hPm_eval0 : ∀ n, Pminus n 0 = 1)
    (hPm_eig : ∀ n x, natDiffOp Bminus Dminus (Pminus n) x = Eminus n * Pminus n x)
    (hEm_zero : Eminus 0 = 0) (hEm_pos : ∀ n, 1 ≤ n → 0 < Eminus n)
    (hE_inj : Function.Injective E) (hEm_inj : Function.Injective Eminus)
    (hE_sep : ∀ n m, E n ≠ β - α * Eminus m)
    (hd_pos : ∀ n, 0 < d n) (hdm_pos : ∀ n, 0 < dminus n)
    (hφ_mem : ∀ n, Memℓp (fun x ↦ natPhi0 B D x * P n x) 2)
    (hφ_norm : ∀ n, (d n) ^ 2 * (∑' x, (natPhi0 B D x * P n x) ^ 2) = 1)
    (hφm_mem : ∀ n, Memℓp (fun x ↦ natPhi0Minus Bminus Dminus x * Pminus n x) 2)
    (hφm_norm : ∀ n, (dminus n) ^ 2 * (∑' x, (natPhi0Minus Bminus Dminus x * Pminus n x) ^ 2) = 1)
    (hd_sum : Summable (fun n ↦ (d n) ^ 2)) (hdm_sum : Summable (fun n ↦ (dminus n) ^ 2))
    (hd_part : (∑' n, (d n) ^ 2) + (∑' n, (dminus n) ^ 2) = 1) :
    let Lm := natDiscreteBDKernel (fun z ↦ t_S * Bminus z) (fun z ↦ t_S * Dminus z);
    let φhat : ℕ → ℕ → ℝ := fun n x ↦ d n * natPhi0 B D x * P n x;
    let φhat_m : ℕ → ℕ → ℝ := fun n x ↦ dminus n * natPhi0Minus Bminus Dminus x * Pminus n x;
    let E_plus' : ℕ → ℝ := fun n ↦ α⁻¹ * β - α⁻¹ * E n;
    let κ_m_main : ℕ → ℝ := fun n ↦ 1 - t_S * Eminus n;
    let κ_plus : ℕ → ℝ := fun n ↦ 1 - t_S * E_plus' n;
    (κ_m_main 0 = 1 ∧ (∀ n, 1 ≤ n → |κ_m_main n| < 1) ∧ ∀ n, |κ_plus n| < 1) ∧
    (∀ {p₀ : ℕ → ℝ}, Memℓp (fun y ↦ p₀ y / φhat_m 0 y) 2 →
      let cbar : ℕ → ℝ := fun n ↦ ∑' y, φhat_m n y * (p₀ y / φhat_m 0 y);
      let c_plus : ℕ → ℝ := fun n ↦ ∑' y, φhat n y * (p₀ y / φhat_m 0 y);
      (∀ ℓ x, (natMarkovStep Lm)^[ℓ] p₀ x =
        φhat_m 0 x *
          ∑' n, (cbar n * (κ_m_main n) ^ ℓ * φhat_m n x +
            c_plus n * (κ_plus n) ^ ℓ * φhat n x)) ∧
      (∀ x, Tendsto (fun ℓ ↦ (natMarkovStep Lm)^[ℓ] p₀ x) atTop
        (𝓝 (cbar 0 * natStationaryDist Bminus Dminus x))) ∧
      (IsNatProbDist p₀ → cbar 0 = 1 ∧ (∀ ℓ, IsNatProbDist ((natMarkovStep Lm)^[ℓ] p₀)) ∧
        ∀ x, Tendsto (fun ℓ ↦ (natMarkovStep Lm)^[ℓ] p₀ x) atTop
          (𝓝 (natStationaryDist Bminus Dminus x)))) ∧
    (∀ ℓ x y, natMarkovKernelPow Lm ℓ x y =
      φhat_m 0 x * (φhat_m 0 y)⁻¹ *
        ∑' n, ((κ_m_main n) ^ ℓ * φhat_m n x * φhat_m n y +
          (κ_plus n) ^ ℓ * φhat n x * φhat n y)) ∧
    (∀ x y, Lm x y =
      φhat_m 0 x * ((∑' n, κ_m_main n * φhat_m n x * φhat_m n y) +
        (∑' n, κ_plus n * φhat n x * φhat n y)) * (φhat_m 0 y)⁻¹) ∧
    (∀ x y, Tendsto (fun ℓ ↦ natMarkovKernelPow Lm ℓ x y) atTop
      (𝓝 (natStationaryDist Bminus Dminus x))) := by
  intro Lm φhat φhat_m E_plus' κ_m_main κ_plus
  obtain ⟨hprod', hsum', hE_sep', hφm_mem', hφm_norm', hφ_mem', hφ_norm', hd_part'⟩ :=
    twoComponent_dual_params hα hprod hsum hE_sep hφ_mem hφ_norm hφm_mem hφm_norm hd_part
  obtain ⟨hκ, hivp, hker, hlim⟩ :=
    natTwoComponent_discreteBD_ivp hBDm hBD (inv_pos.mpr hα) hprod' hsum' hMm ht htM
      hPm_zero hPm_eval0 hPm_eig hP_eval0 hP_eig hEm_zero hEm_pos hEm_inj hE_inj hE_sep'
      hdm_pos hd_pos hφm_mem' hφm_norm' hφ_mem' hφ_norm' hdm_sum hd_sum hd_part'
  have hspe := natTwoComponent_spectral_representations hBDm hBD (inv_pos.mpr hα) hprod' hsum'
    hPm_zero hPm_eval0 hPm_eig hP_eval0 hP_eig hEm_inj hE_inj hE_sep' hdm_pos hd_pos
    hφm_mem' hφm_norm' hφ_mem' hφ_norm' hdm_sum hd_sum hd_part' t_S
  have hsm : ∀ n z, dminus n * natPhi0 Bminus Dminus z * Pminus n z =
      (-1 : ℝ) ^ z * φhat_m n z := fun n z ↦ by
    simpa [φhat_m, natPhi0Minus_apply] using
      neg_one_pow_mul_phi0_factor (natPhi0 Bminus Dminus) (Pminus n) (dminus n) z
  have hsp : ∀ n z, d n * natPhi0Minus B D z * P n z = (-1 : ℝ) ^ z * φhat n z := fun n z ↦ by
    dsimp [φhat]; rw [natPhi0Minus_apply]; ring
  refine ⟨hκ, ?_, fun ℓ x y ↦ ?_, fun x y ↦ ?_, hlim⟩
  · intro p₀ hp₀ cbar c_plus
    have hp₀' : Memℓp (fun y ↦ p₀ y / (dminus 0 * natPhi0 Bminus Dminus y * Pminus 0 y)) 2 := by
      rw [show (fun y ↦ p₀ y / (dminus 0 * natPhi0 Bminus Dminus y * Pminus 0 y)) =
        fun y ↦ (-1 : ℝ) ^ y * (p₀ y / φhat_m 0 y) from funext fun y ↦ by
          rw [hsm 0 y, div_eq_mul_inv, mul_inv, neg_one_pow_inv_eq]; ring]
      exact memℓp_two_neg_one_pow_mul_iff.mpr hp₀
    obtain ⟨hiter, hlim_gen, hprob⟩ := hivp hp₀'
    have hcm : ∀ n, (∑' y, (dminus n * natPhi0 Bminus Dminus y * Pminus n y) *
        (p₀ y / (dminus 0 * natPhi0 Bminus Dminus y * Pminus 0 y))) = cbar n := fun n ↦ by
      simp_rw [hsm n, hsm 0]; exact minus_coeff_tsum_eq
    have hcp : ∀ n, (∑' y, (d n * natPhi0Minus B D y * P n y) *
        (p₀ y / (dminus 0 * natPhi0 Bminus Dminus y * Pminus 0 y))) = c_plus n := fun n ↦ by
      simp_rw [hsp n, hsm 0]; exact minus_coeff_tsum_eq
    refine ⟨fun ℓ x ↦ ?_, fun x ↦ hcm 0 ▸ hlim_gen x, fun hp₀_prob ↦ ?_⟩
    · rw [hiter ℓ x]; dsimp only; simp_rw [hcm, hcp, hsm _ x, hsp _ x]
      convert minus_series_eq (φhat_m 0) (fun n ↦ cbar n * (κ_m_main n) ^ ℓ)
        (fun n ↦ c_plus n * (κ_plus n) ^ ℓ) φhat_m φhat x using 2
    · obtain ⟨hc0', hprob_l, hlim'⟩ := hprob hp₀_prob
      exact ⟨hcm 0 ▸ hc0', hprob_l, hlim'⟩
  · rw [hker ℓ x y]; dsimp only; rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [hsm 0 x, hsm 0 y, hsm n x, hsm n y, hsp n x, hsp n y]
    exact minus_kernel_term_eq (φhat_m 0) (φhat_m n) (φhat n)
      ((κ_m_main n) ^ ℓ) ((κ_plus n) ^ ℓ) x y
  · obtain ⟨_, _, _, hL_1, _⟩ := hspe x y
    change Lm x y = _ at hL_1
    rw [hL_1]; dsimp only; rw [mul_add_tsum_mul_right, mul_add_tsum_mul_right]
    congr 1 <;> refine tsum_congr fun n ↦ ?_
    · rw [hsm 0 x, hsm 0 y, hsm n x, hsm n y]
      simpa only [κ_m_main] using minus_kernel_single_eq (φhat_m 0) (φhat_m n) (κ_m_main n) x y
    · rw [hsm 0 x, hsm 0 y, hsp n x, hsp n y]
      simpa only [κ_plus, E_plus'] using
        minus_kernel_single_eq (φhat_m 0) (φhat n) (κ_plus n) x y

/-- Continuous-time partner version of Theorem 5.4 (`lines 1242–1243`), obtained by applying
Theorem 5.1 to `(Bminus, Dminus)` with `(α⁻¹, α⁻¹ * β)` and cancelling `(-1)^x`. -/
theorem natTwoComponent_minus_contBD_ivp (hBD : IsNatContBDRates B D)
    (hBDm : IsNatContBDRates Bminus Dminus) (hα : 0 < α)
    (hprod : ∀ x, B x * D (x + 1) = α ^ 2 * (Bminus x * Dminus (x + 1)))
    (hsum : ∀ x, B x + D x + α * (Bminus x + Dminus x) = β)
    (hP_eval0 : ∀ n, P n 0 = 1) (hP_eig : ∀ n x, natDiffOp B D (P n) x = E n * P n x)
    (hPm_zero : ∀ x, Pminus 0 x = 1) (hPm_eval0 : ∀ n, Pminus n 0 = 1)
    (hPm_eig : ∀ n x, natDiffOp Bminus Dminus (Pminus n) x = Eminus n * Pminus n x)
    (hEm_zero : Eminus 0 = 0) (hEm_pos : ∀ n, 1 ≤ n → 0 < Eminus n)
    (hE_inj : Function.Injective E) (hEm_inj : Function.Injective Eminus)
    (hE_sep : ∀ n m, E n ≠ β - α * Eminus m)
    (hd_pos : ∀ n, 0 < d n) (hdm_pos : ∀ n, 0 < dminus n)
    (hφ_mem : ∀ n, Memℓp (fun x ↦ natPhi0 B D x * P n x) 2)
    (hφ_norm : ∀ n, (d n) ^ 2 * (∑' x, (natPhi0 B D x * P n x) ^ 2) = 1)
    (hφm_mem : ∀ n, Memℓp (fun x ↦ natPhi0Minus Bminus Dminus x * Pminus n x) 2)
    (hφm_norm : ∀ n, (dminus n) ^ 2 * (∑' x, (natPhi0Minus Bminus Dminus x * Pminus n x) ^ 2) = 1)
    (hd_sum : Summable (fun n ↦ (d n) ^ 2)) (hdm_sum : Summable (fun n ↦ (dminus n) ^ 2))
    (hd_part : (∑' n, (d n) ^ 2) + (∑' n, (dminus n) ^ 2) = 1) :
    let φhat : ℕ → ℕ → ℝ := fun n x ↦ d n * natPhi0 B D x * P n x;
    let φhat_m : ℕ → ℕ → ℝ := fun n x ↦ dminus n * natPhi0Minus Bminus Dminus x * Pminus n x;
    let E_plus' : ℕ → ℝ := fun n ↦ α⁻¹ * β - α⁻¹ * E n;
    let Km_ct : ℝ → ℕ → ℕ → ℝ := fun t x y ↦
      φhat_m 0 x * (φhat_m 0 y)⁻¹ *
        ∑' n, (Real.exp (-Eminus n * t) * φhat_m n x * φhat_m n y +
          Real.exp (-E_plus' n * t) * φhat n x * φhat n y);
    (∀ n, 0 < E_plus' n ∧ E_plus' n ≤ 2 * (α⁻¹ * β)) ∧
    (∀ {p₀ : ℕ → ℝ}, Memℓp (fun y ↦ p₀ y / φhat_m 0 y) 2 →
      let cbar : ℕ → ℝ := fun n ↦ ∑' y, φhat_m n y * (p₀ y / φhat_m 0 y);
      let c_plus : ℕ → ℝ := fun n ↦ ∑' y, φhat n y * (p₀ y / φhat_m 0 y);
      let P_ct : ℝ → ℕ → ℝ := fun t x ↦
        φhat_m 0 x * ∑' n, (cbar n * Real.exp (-Eminus n * t) * φhat_m n x +
          c_plus n * Real.exp (-E_plus' n * t) * φhat n x);
      (∀ x, P_ct 0 x = p₀ x) ∧
      (∀ t ≥ 0, ∀ x, HasDerivAt (fun s ↦ P_ct s x)
        (natMarkovStep (natContBDKernel Bminus Dminus) (P_ct t) x) t) ∧
      (∀ t ≥ 0, HasSum (P_ct t) (cbar 0)) ∧
      ((∀ y, 0 ≤ p₀ y) → ∀ t ≥ 0, ∀ x, 0 ≤ P_ct t x) ∧
      (∀ x, Tendsto (fun t ↦ P_ct t x) atTop (𝓝 (cbar 0 * natStationaryDist Bminus Dminus x))) ∧
      (IsNatProbDist p₀ → cbar 0 = 1 ∧ (∀ t ≥ 0, IsNatProbDist (P_ct t)) ∧
        ∀ x, Tendsto (fun t ↦ P_ct t x) atTop (𝓝 (natStationaryDist Bminus Dminus x)))) ∧
    (∀ x y, Km_ct 0 x y = if x = y then 1 else 0) ∧
    (∀ t ≥ 0, IsNatColStochastic (Km_ct t)) ∧
    (∀ t ≥ 0, ∀ x y, HasDerivAt (fun s ↦ Km_ct s x y)
      (natMarkovStep (natContBDKernel Bminus Dminus) (fun z ↦ Km_ct t z y) x) t) ∧
    (∀ x y, Tendsto (fun t ↦ Km_ct t x y) atTop (𝓝 (natStationaryDist Bminus Dminus x))) := by
  intro φhat φhat_m E_plus' Km_ct
  obtain ⟨hprod', hsum', hE_sep', hφm_mem', hφm_norm', hφ_mem', hφ_norm', hd_part'⟩ :=
    twoComponent_dual_params hα hprod hsum hE_sep hφ_mem hφ_norm hφm_mem hφm_norm hd_part
  obtain ⟨hE_bnd, hivp, hK0, hKstoch, hKode, hKlim⟩ :=
    natTwoComponent_contBD_ivp hBDm hBD (inv_pos.mpr hα) hprod' hsum' hPm_zero hPm_eval0
      hPm_eig hP_eval0 hP_eig hEm_zero hEm_pos hEm_inj hE_inj hE_sep' hdm_pos hd_pos hφm_mem'
      hφm_norm' hφ_mem' hφ_norm' hdm_sum hd_sum hd_part'
  have hsm : ∀ n z, dminus n * natPhi0 Bminus Dminus z * Pminus n z =
      (-1 : ℝ) ^ z * φhat_m n z := fun n z ↦ by
    simpa [φhat_m, natPhi0Minus_apply] using
      neg_one_pow_mul_phi0_factor (natPhi0 Bminus Dminus) (Pminus n) (dminus n) z
  have hsp : ∀ n z, d n * natPhi0Minus B D z * P n z = (-1 : ℝ) ^ z * φhat n z := fun n z ↦ by
    dsimp [φhat]; rw [natPhi0Minus_apply]; ring
  have hK_eq : ∀ t x y,
      (fun n x ↦ dminus n * natPhi0 Bminus Dminus x * Pminus n x) 0 x *
        ((fun n x ↦ dminus n * natPhi0 Bminus Dminus x * Pminus n x) 0 y)⁻¹ *
        ∑' n, (Real.exp (-Eminus n * t) *
            (fun n x ↦ dminus n * natPhi0 Bminus Dminus x * Pminus n x) n x *
            (fun n x ↦ dminus n * natPhi0 Bminus Dminus x * Pminus n x) n y +
          Real.exp (-E_plus' n * t) * (fun n x ↦ d n * natPhi0Minus B D x * P n x) n x *
            (fun n x ↦ d n * natPhi0Minus B D x * P n x) n y) = Km_ct t x y := fun t x y ↦ by
    dsimp only [Km_ct]; rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [hsm 0 x, hsm 0 y, hsm n x, hsm n y, hsp n x, hsp n y]
    exact minus_kernel_term_eq (φhat_m 0) (φhat_m n) (φhat n)
      (Real.exp (-Eminus n * t)) (Real.exp (-E_plus' n * t)) x y
  refine ⟨hE_bnd, ?_, fun x y ↦ hK_eq 0 x y ▸ hK0 x y,
    fun t ht ↦ (funext₂ (hK_eq t)) ▸ hKstoch t ht, fun t ht x y ↦ ?_,
    fun x y ↦ (hKlim x y).congr (fun t ↦ hK_eq t x y)⟩
  · intro p₀ hp₀ cbar c_plus P_ct
    have hp₀' : Memℓp (fun y ↦ p₀ y / (dminus 0 * natPhi0 Bminus Dminus y * Pminus 0 y)) 2 := by
      rw [show (fun y ↦ p₀ y / (dminus 0 * natPhi0 Bminus Dminus y * Pminus 0 y)) =
        fun y ↦ (-1 : ℝ) ^ y * (p₀ y / φhat_m 0 y) from funext fun y ↦ by
          rw [hsm 0 y, div_eq_mul_inv, mul_inv, neg_one_pow_inv_eq]; ring]
      exact memℓp_two_neg_one_pow_mul_iff.mpr hp₀
    obtain ⟨hinit, hode, hmass, hnonneg, hlim_gen, hprob⟩ := hivp hp₀'
    have hcm : ∀ n, (∑' y, (dminus n * natPhi0 Bminus Dminus y * Pminus n y) *
        (p₀ y / (dminus 0 * natPhi0 Bminus Dminus y * Pminus 0 y))) = cbar n := fun n ↦ by
      simp_rw [hsm n, hsm 0]; exact minus_coeff_tsum_eq
    have hcp : ∀ n, (∑' y, (d n * natPhi0Minus B D y * P n y) *
        (p₀ y / (dminus 0 * natPhi0 Bminus Dminus y * Pminus 0 y))) = c_plus n := fun n ↦ by
      simp_rw [hsp n, hsm 0]; exact minus_coeff_tsum_eq
    have hP_eq : ∀ t x,
        (fun n x ↦ dminus n * natPhi0 Bminus Dminus x * Pminus n x) 0 x *
          ∑' n, ((∑' y, (dminus n * natPhi0 Bminus Dminus y * Pminus n y) *
              (p₀ y / (dminus 0 * natPhi0 Bminus Dminus y * Pminus 0 y))) *
            Real.exp (-Eminus n * t) *
              (fun n x ↦ dminus n * natPhi0 Bminus Dminus x * Pminus n x) n x +
          (∑' y, (d n * natPhi0Minus B D y * P n y) *
              (p₀ y / (dminus 0 * natPhi0 Bminus Dminus y * Pminus 0 y))) *
            Real.exp (-E_plus' n * t) *
              (fun n x ↦ d n * natPhi0Minus B D x * P n x) n x) = P_ct t x := fun t x ↦ by
      dsimp only [P_ct]; rw [hsm 0 x]; simp_rw [hcm, hcp, hsm _ x, hsp _ x]
      convert minus_series_eq (φhat_m 0) (fun n ↦ cbar n * Real.exp (-Eminus n * t))
        (fun n ↦ c_plus n * Real.exp (-E_plus' n * t)) φhat_m φhat x using 2
    refine ⟨fun x ↦ (hP_eq 0 x).symm.trans (hinit x), fun t ht x ↦ ?_,
      fun t ht ↦ hcm 0 ▸ ((funext (hP_eq t)) ▸ hmass t ht),
      fun hp₀_nn t ht x ↦ hP_eq t x ▸ hnonneg hp₀_nn t ht x,
      fun x ↦ hcm 0 ▸ (hlim_gen x).congr (fun t ↦ hP_eq t x), fun hp₀_prob ↦ ?_⟩
    · exact ((hode t ht x).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ (hP_eq s x).symm)).congr_deriv
        (congrArg (fun f ↦ natMarkovStep (natContBDKernel Bminus Dminus) f x) (funext (hP_eq t)))
    · obtain ⟨hc0', hprob_t, hlim'⟩ := hprob hp₀_prob
      exact ⟨hcm 0 ▸ hc0', fun t ht ↦ (funext (hP_eq t)) ▸ hprob_t t ht,
        fun x ↦ (hlim' x).congr (fun t ↦ hP_eq t x)⟩
  · exact ((hKode t ht x y).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (hK_eq s x y).symm)).congr_deriv
      (congrArg (fun f ↦ natMarkovStep (natContBDKernel Bminus Dminus) f x)
        (funext fun z ↦ hK_eq t z y))

/-- Concrete intended-domain witness for the two-component Jacobi intertwining identities using the
$q$-Charlier rates (`q = 1 / 2`, `a = 2`, `α = 2`, `β = 3`):
`B x = 2 * (1 / 2) ^ x`, `D x = 1 - (1 / 2) ^ x`, `Bminus x = (1 / 2) * (1 / 2) ^ x`,
`Dminus x = 1 - (1 / 2) ^ x`, verifying `IsNatContBDRates`, both intertwining laws,
boundedness `B x + D x ≤ 3`, and sign alternation `(-1)^x \phi_0^{(-)}(x) > 0`. -/
theorem natTwoComponent_intertwine_qCharlier_witness :
    let q : ℝ := 1 / 2; let a : ℝ := 2;
    let B : ℕ → ℝ := fun x ↦ a * q ^ x;
    let D : ℕ → ℝ := fun x ↦ 1 - q ^ x;
    let Bminus : ℕ → ℝ := fun x ↦ a⁻¹ * q ^ x;
    let Dminus : ℕ → ℝ := fun x ↦ 1 - q ^ x;
    IsNatContBDRates B D ∧ IsNatContBDRates Bminus Dminus ∧
      (∀ x, B x * D (x + 1) = a ^ 2 * (Bminus x * Dminus (x + 1))) ∧
      (∀ x, B x + D x + a * (Bminus x + Dminus x) = 1 + a) ∧
      (∀ x, B x + D x ≤ 1 + a) ∧ (∀ x, Bminus x + Dminus x ≤ a⁻¹ * (1 + a)) ∧
      (∀ x, 0 < (-1 : ℝ) ^ x * natPhi0Minus Bminus Dminus x) := by
  intro q a B D Bminus Dminus
  have hq0 : (0 : ℝ) < q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  have hBD : IsNatContBDRates B D := isNatContBDRates_iff.mpr
    ⟨by simp [D], fun x ↦ mul_pos (by norm_num [a]) (pow_pos hq0 x), fun x hx ↦ by
      have hlt : q ^ x < 1 := pow_lt_one₀ hq0.le hq1 (Nat.one_le_iff_ne_zero.mp hx)
      dsimp [D]; linarith⟩
  have hBDm : IsNatContBDRates Bminus Dminus := isNatContBDRates_iff.mpr
    ⟨by simp [Dminus], fun x ↦ mul_pos (by norm_num [a]) (pow_pos hq0 x), fun x hx ↦ by
      have hlt : q ^ x < 1 := pow_lt_one₀ hq0.le hq1 (Nat.one_le_iff_ne_zero.mp hx)
      dsimp [Dminus]; linarith⟩
  have hprod : ∀ x, B x * D (x + 1) = a ^ 2 * (Bminus x * Dminus (x + 1)) := fun x ↦ by
    dsimp [B, D, Bminus, Dminus, a]; ring
  have hsum : ∀ x, B x + D x + a * (Bminus x + Dminus x) = 1 + a := fun x ↦ by
    dsimp [B, D, Bminus, Dminus, a]; ring
  obtain ⟨_, hBle, hBmle⟩ := natTwoComponent_rate_bounds hBD hBDm (by norm_num [a]) hsum
  exact ⟨hBD, hBDm, hprod, hsum, hBle, hBmle, hBDm.neg_one_pow_mul_natPhi0Minus_pos⟩

end TwoComponentTheorems

end Papers.arxiv_2106_03284
