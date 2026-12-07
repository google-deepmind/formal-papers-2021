module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michał Białończyk, Fernando Javier Gómez-Ruiz, Adolfo del Campo,
"Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains at Finite
Temperature: Exact Results", arXiv:2105.05055 (v2), https://arxiv.org/abs/2105.05055,
New J. Phys. 23, 093033 (2021), https://doi.org/10.1088/1367-2630/ac23f0.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05055.FockBasis
public import Papers.arxiv_2105_05055.SectorFourier

/-!
# Parity-Sector Real-Space to Momentum-Space XY Hamiltonians

This module connects the Jordan–Wigner spin-chain Hamiltonian `xySpinHamiltonian` on each
spin-parity subspace (`posSpinParityProj` and `negSpinParityProj`) to the momentum-space
quadratic fermion Hamiltonians `posFermionHamiltonian` and `negFermionHamiltonian`, and formalizes
the Section 2 (``) counterexample to the literal non-Hermitian momentum pairing
term $c_k^\dagger c_{-k}^\dagger + c_k c_{-k}$.

## Main declarations

* `Papers.arxiv_2105_05055.sectorRealSpaceFermionHamiltonian`: real-space quadratic fermion
  Hamiltonian with sector boundary sign $hb \in \{-1, 1\}$.
* `Papers.arxiv_2105_05055.posSector_realSpace_eq_posFermionHamiltonian`,
  `Papers.arxiv_2105_05055.negSector_realSpace_eq_negFermionHamiltonian`: exact Fourier
  diagonalization identities in real space for the positive ($hb = -1$) and negative ($hb = +1$)
  parity sectors.
* `Papers.arxiv_2105_05055.posSpinParityProj_mul_xySpinHamiltonian`,
  `Papers.arxiv_2105_05055.negSpinParityProj_mul_xySpinHamiltonian`: parity-projected
  identifications with `xySpinHamiltonian (2 * m) γ g`.
* `Papers.arxiv_2105_05055.commute_posSpinParityProj_posFermionHamiltonian`,
  `Papers.arxiv_2105_05055.commute_negSpinParityProj_negFermionHamiltonian`: commutation of the
  spin-chain parity projectors with `posFermionHamiltonian` and `negFermionHamiltonian`.
* `Papers.arxiv_2105_05055.literalMomentumPairing`,
  `Papers.arxiv_2105_05055.posFermionHamiltonianLiteral`,
  `Papers.arxiv_2105_05055.not_isHermitian_literalMomentumPairing`,
  `Papers.arxiv_2105_05055.not_isHermitian_posFermionHamiltonianLiteral`: non-Hermiticity
  counterexamples for Section 2's literal pairing order $c_k^\dagger c_{-k}^\dagger + c_k c_{-k}$.

## Source correspondence

* Section 2 (``, lines 142–182): `sectorRealSpaceFermionHamiltonian`,
  `posSector_realSpace_eq_posFermionHamiltonian`, `negSector_realSpace_eq_negFermionHamiltonian`,
  `posSpinParityProj_mul_xySpinHamiltonian`, `negSpinParityProj_mul_xySpinHamiltonian`,
  `literalMomentumPairing`, `posFermionHamiltonianLiteral`,
  `not_isHermitian_literalMomentumPairing`, `not_isHermitian_posFermionHamiltonianLiteral`.

## Formalization Notes

* In Section 2 (``, lines 148 and 180), the momentum-space pairing interaction in
  $H(\gamma, g)$ and $H^-(\gamma, g)$ is printed as $c_k^\dagger c_{-k}^\dagger + c_k c_{-k}$
  rather than the Hermitian conjugate sum $c_k^\dagger c_{-k}^\dagger + c_{-k} c_k$ (which flips
  sign since $\{c_k, c_{-k}\} = 0$). Whenever $\gamma \sin k \neq 0$, `literalMomentumPairing` fails
  to be Hermitian (`not_isHermitian_literalMomentumPairing`), and at $m = 1, \gamma = 1, g = 0$ the
  literal Hamiltonian `posFermionHamiltonianLiteral 1 1 0 (posMomentumFermion 1)` is non-Hermitian
  and disagrees with `posFermionHamiltonian` (`not_isHermitian_posFermionHamiltonianLiteral`).
-/

public section
noncomputable section

open scoped Matrix

namespace Papers.arxiv_2105_05055

/-! ### 1. Real-Space Sector Fermion Hamiltonian and Fourier Quadratic Bridge -/

section RealSpaceFourierBridge

/-- Real-space quadratic fermion Hamiltonian on $N$ sites with boundary phase factor `hb : ℂ`
(`hb = -1` for antiperiodic positive-parity sector, `hb = 1` for periodic negative-parity sector).
-/
def sectorRealSpaceFermionHamiltonian (N : ℕ) [NeZero N] {n : Type*} [Fintype n] [DecidableEq n]
    (γ g : ℝ) (hb : ℂ) (c : Fin N → Matrix n n ℂ) : Matrix n n ℂ :=
  -(∑ r : Fin (N - 1),
      let i : Fin N := ⟨r.1, by omega⟩
      let i1 : Fin N := ⟨r.1 + 1, by omega⟩
      (c i)ᴴ * c i1 + (c i1)ᴴ * c i +
        (γ : ℂ) • ((c i)ᴴ * (c i1)ᴴ + c i1 * c i)) -
    hb • ((c ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩)ᴴ * c ⟨0, NeZero.pos N⟩ +
      (c ⟨0, NeZero.pos N⟩)ᴴ * c ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ +
      (γ : ℂ) • ((c ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩)ᴴ *
          (c ⟨0, NeZero.pos N⟩)ᴴ +
        c ⟨0, NeZero.pos N⟩ * c ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩)) -
    (g : ℂ) • ∑ i : Fin N, (1 - (2 : ℂ) • ((c i)ᴴ * c i))

/-- Definitional expansion of `sectorRealSpaceFermionHamiltonian`. -/
theorem sectorRealSpaceFermionHamiltonian_def (N : ℕ) [NeZero N] {n : Type*} [Fintype n]
    [DecidableEq n] (γ g : ℝ) (hb : ℂ) (c : Fin N → Matrix n n ℂ) :
    sectorRealSpaceFermionHamiltonian N γ g hb c =
      -(∑ r : Fin (N - 1),
          let i : Fin N := ⟨r.1, by omega⟩
          let i1 : Fin N := ⟨r.1 + 1, by omega⟩
          (c i)ᴴ * c i1 + (c i1)ᴴ * c i +
            (γ : ℂ) • ((c i)ᴴ * (c i1)ᴴ + c i1 * c i)) -
        hb • ((c ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩)ᴴ * c ⟨0, NeZero.pos N⟩ +
          (c ⟨0, NeZero.pos N⟩)ᴴ * c ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ +
          (γ : ℂ) • ((c ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩)ᴴ *
              (c ⟨0, NeZero.pos N⟩)ᴴ +
            c ⟨0, NeZero.pos N⟩ * c ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩)) -
        (g : ℂ) • ∑ i : Fin N, (1 - (2 : ℂ) • ((c i)ᴴ * c i)) := by rfl

private def bond_left_equiv {N : ℕ} (hN : 0 < N) :
    Fin (N - 1) ⊕ Unit ≃ Fin N where
  toFun
    | Sum.inl r => ⟨r.1, by omega⟩
    | Sum.inr () => ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  invFun j := if hj : j.1 < N - 1 then Sum.inl ⟨j.1, hj⟩ else Sum.inr ()
  left_inv x := by
    rcases x with r | ⟨⟩
    · simp [r.isLt]
    · simp
  right_inv j := by
    by_cases hj : j.1 < N - 1
    · simp [hj]
    · have hj_eq : j.1 = N - 1 := by have := j.isLt; omega
      simp [Fin.ext_iff, hj_eq]

private lemma fourier_hopping_forward {m : ℕ} (hm : 0 < m) {n ι : Type*} [Fintype n]
    [Fintype ι] [DecidableEq ι] (U : Matrix (Fin (2 * m)) ι ℂ) (hU : Uᴴ * U = 1)
    (θ : ι → ℝ) (hb : ℂ)
    (hU_succ : ∀ (r : Fin (2 * m - 1)) (p : ι),
      U ⟨r.1 + 1, by have := r.isLt; omega⟩ p =
        Complex.exp (Complex.I * (θ p : ℂ)) * U ⟨r.1, by omega⟩ p)
    (hU_bd : ∀ p : ι,
      hb * U ⟨0, by omega⟩ p =
        Complex.exp (Complex.I * (θ p : ℂ)) * U ⟨2 * m - 1, by omega⟩ p)
    (d : ι → Matrix n n ℂ) :
    let c := carTransform U d
    (∑ r : Fin (2 * m - 1),
        (c ⟨r.1, by omega⟩)ᴴ * c ⟨r.1 + 1, by have := r.isLt; omega⟩) +
      hb • ((c ⟨2 * m - 1, by omega⟩)ᴴ * c ⟨0, by omega⟩) =
      ∑ p : ι, Complex.exp (Complex.I * (θ p : ℂ)) • ((d p)ᴴ * d p) := by
  intro c
  let j0 : Fin (2 * m - 1) ⊕ Unit → Fin (2 * m) := bond_left_equiv (by omega : 0 < 2 * m)
  let j1 : Fin (2 * m - 1) ⊕ Unit → Fin (2 * m)
    | Sum.inl r => ⟨r.1 + 1, by have := r.isLt; omega⟩
    | Sum.inr () => ⟨0, by omega⟩
  let sb : Fin (2 * m - 1) ⊕ Unit → ℂ
    | Sum.inl _ => 1
    | Sum.inr () => hb
  have hshift (b : Fin (2 * m - 1) ⊕ Unit) (q : ι) :
      sb b * U (j1 b) q = Complex.exp (Complex.I * (θ q : ℂ)) * U (j0 b) q := by
    rcases b with r | ⟨⟩
    · dsimp only [sb, j1, j0, bond_left_equiv]
      rw [one_mul]
      exact hU_succ r q
    · exact hU_bd q
  have hsum_b :
      (∑ r : Fin (2 * m - 1),
          (c ⟨r.1, by omega⟩)ᴴ * c ⟨r.1 + 1, by have := r.isLt; omega⟩) +
        hb • ((c ⟨2 * m - 1, by omega⟩)ᴴ * c ⟨0, by omega⟩) =
        ∑ b : Fin (2 * m - 1) ⊕ Unit, sb b • ((c (j0 b))ᴴ * c (j1 b)) := by
    rw [Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [sb, j0, j1, bond_left_equiv]
      exact (one_smul ℂ _).symm
    · rw [Fintype.sum_unique (ι := Unit)]
      rfl
  rw [hsum_b]
  have hexpand :
      (∑ b : Fin (2 * m - 1) ⊕ Unit, sb b • ((c (j0 b))ᴴ * c (j1 b))) =
        ∑ b : Fin (2 * m - 1) ⊕ Unit, ∑ p : ι, ∑ q : ι,
          (sb b * star (U (j0 b) p) * U (j1 b) q) • ((d p)ᴴ * d q) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [c, carTransform_apply, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
    rw [Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
  rw [hexpand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  have hq_sum :
      (∑ q : ι, ∑ b : Fin (2 * m - 1) ⊕ Unit,
          (sb b * star (U (j0 b) p) * U (j1 b) q) • ((d p)ᴴ * d q)) =
        ∑ q : ι, (if p = q then Complex.exp (Complex.I * (θ q : ℂ)) else 0) •
          ((d p)ᴴ * d q) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    have hcoeff :
        (∑ b : Fin (2 * m - 1) ⊕ Unit, sb b * star (U (j0 b) p) * U (j1 b) q) =
          Complex.exp (Complex.I * (θ q : ℂ)) *
            ∑ j : Fin (2 * m), star (U j p) * U j q := by
      have hterm :
          (∑ b : Fin (2 * m - 1) ⊕ Unit, sb b * star (U (j0 b) p) * U (j1 b) q) =
            ∑ b : Fin (2 * m - 1) ⊕ Unit,
              Complex.exp (Complex.I * (θ q : ℂ)) * (star (U (j0 b) p) * U (j0 b) q) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        calc sb b * star (U (j0 b) p) * U (j1 b) q
            = star (U (j0 b) p) * (sb b * U (j1 b) q) := by ring
          _ = star (U (j0 b) p) * (Complex.exp (Complex.I * (θ q : ℂ)) * U (j0 b) q) := by
                rw [hshift b q]
          _ = Complex.exp (Complex.I * (θ q : ℂ)) * (star (U (j0 b) p) * U (j0 b) q) := by ring
      rw [hterm, ← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv (bond_left_equiv (by omega : 0 < 2 * m)) _ _ fun _ ↦ rfl
    have horth : ∑ j : Fin (2 * m), star (U j p) * U j q = if p = q then 1 else 0 := by
      have h := congr_fun₂ hU p q
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    rw [hcoeff, horth]
    split_ifs <;> simp
  rw [hq_sum]
  simp

private lemma fourier_pairing_forward {m : ℕ} (hm : 0 < m) {n ι : Type*} [Fintype n]
    [Fintype ι] [DecidableEq ι] (U : Matrix (Fin (2 * m)) ι ℂ) (hU : Uᴴ * U = 1)
    (θ : ι → ℝ) (neg : ι → ι) (hb : ℂ) (hs_real : star hb = hb)
    (hU_succ : ∀ (r : Fin (2 * m - 1)) (p : ι),
      U ⟨r.1 + 1, by have := r.isLt; omega⟩ p =
        Complex.exp (Complex.I * (θ p : ℂ)) * U ⟨r.1, by omega⟩ p)
    (hU_bd : ∀ p : ι,
      hb * U ⟨0, by omega⟩ p =
        Complex.exp (Complex.I * (θ p : ℂ)) * U ⟨2 * m - 1, by omega⟩ p)
    (hU_star : ∀ (j : Fin (2 * m)) (p : ι), star (U j p) = Complex.I * U j (neg p))
    (hexp_neg : ∀ p : ι,
      Complex.exp (Complex.I * (θ (neg p) : ℂ)) = Complex.exp (-Complex.I * (θ p : ℂ)))
    (d : ι → Matrix n n ℂ) :
    let c := carTransform U d
    (∑ r : Fin (2 * m - 1),
        (c ⟨r.1, by omega⟩)ᴴ * (c ⟨r.1 + 1, by have := r.isLt; omega⟩)ᴴ) +
      hb • ((c ⟨2 * m - 1, by omega⟩)ᴴ * (c ⟨0, by omega⟩)ᴴ) =
      ∑ p : ι, (Complex.I * Complex.exp (Complex.I * (θ p : ℂ))) •
        ((d p)ᴴ * (d (neg p))ᴴ) := by
  intro c
  let j0 : Fin (2 * m - 1) ⊕ Unit → Fin (2 * m) := bond_left_equiv (by omega : 0 < 2 * m)
  let j1 : Fin (2 * m - 1) ⊕ Unit → Fin (2 * m)
    | Sum.inl r => ⟨r.1 + 1, by have := r.isLt; omega⟩
    | Sum.inr () => ⟨0, by omega⟩
  let sb : Fin (2 * m - 1) ⊕ Unit → ℂ
    | Sum.inl _ => 1
    | Sum.inr () => hb
  have hsb_real (b : Fin (2 * m - 1) ⊕ Unit) : star (sb b) = sb b := by
    rcases b with _ | ⟨⟩
    · simp [sb]
    · exact hs_real
  have hshift_star (b : Fin (2 * m - 1) ⊕ Unit) (q : ι) :
      sb b * star (U (j1 b) q) =
        Complex.exp (-Complex.I * (θ q : ℂ)) * star (U (j0 b) q) := by
    have hs : sb b * U (j1 b) q = Complex.exp (Complex.I * (θ q : ℂ)) * U (j0 b) q := by
      rcases b with r | ⟨⟩
      · dsimp only [sb, j1, j0, bond_left_equiv]
        rw [one_mul]
        exact hU_succ r q
      · exact hU_bd q
    have hconj := congrArg star hs
    rw [star_mul, hsb_real b, mul_comm (star (U (j1 b) q)), star_mul,
      mul_comm (star (U (j0 b) q)), Complex.star_def, ← Complex.exp_conj] at hconj
    have harg : (starRingEnd ℂ) (Complex.I * (θ q : ℂ)) = -Complex.I * (θ q : ℂ) := by
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rwa [harg] at hconj
  have hsum_b :
      (∑ r : Fin (2 * m - 1),
          (c ⟨r.1, by omega⟩)ᴴ * (c ⟨r.1 + 1, by have := r.isLt; omega⟩)ᴴ) +
        hb • ((c ⟨2 * m - 1, by omega⟩)ᴴ * (c ⟨0, by omega⟩)ᴴ) =
        ∑ b : Fin (2 * m - 1) ⊕ Unit, sb b • ((c (j0 b))ᴴ * (c (j1 b))ᴴ) := by
    rw [Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [sb, j0, j1, bond_left_equiv]
      exact (one_smul ℂ _).symm
    · rw [Fintype.sum_unique (ι := Unit)]
      rfl
  rw [hsum_b]
  have hexpand :
      (∑ b : Fin (2 * m - 1) ⊕ Unit, sb b • ((c (j0 b))ᴴ * (c (j1 b))ᴴ)) =
        ∑ b : Fin (2 * m - 1) ⊕ Unit, ∑ p : ι, ∑ q : ι,
          (sb b * star (U (j0 b) p) * star (U (j1 b) q)) • ((d p)ᴴ * (d q)ᴴ) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [c, carTransform_apply, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
    rw [Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
  rw [hexpand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  have hq_sum :
      (∑ q : ι, ∑ b : Fin (2 * m - 1) ⊕ Unit,
          (sb b * star (U (j0 b) p) * star (U (j1 b) q)) • ((d p)ᴴ * (d q)ᴴ)) =
        ∑ q : ι,
          (if neg p = q then Complex.I * Complex.exp (-Complex.I * (θ q : ℂ)) else 0) •
            ((d p)ᴴ * (d q)ᴴ) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    have hcoeff :
        (∑ b : Fin (2 * m - 1) ⊕ Unit, sb b * star (U (j0 b) p) * star (U (j1 b) q)) =
          (Complex.I * Complex.exp (-Complex.I * (θ q : ℂ))) *
            ∑ j : Fin (2 * m), star (U j q) * U j (neg p) := by
      have hterm :
          (∑ b : Fin (2 * m - 1) ⊕ Unit, sb b * star (U (j0 b) p) * star (U (j1 b) q)) =
            ∑ b : Fin (2 * m - 1) ⊕ Unit,
              (Complex.I * Complex.exp (-Complex.I * (θ q : ℂ))) *
                (star (U (j0 b) q) * U (j0 b) (neg p)) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        calc sb b * star (U (j0 b) p) * star (U (j1 b) q)
            = star (U (j0 b) p) * (sb b * star (U (j1 b) q)) := by ring
          _ = (Complex.I * U (j0 b) (neg p)) *
                (Complex.exp (-Complex.I * (θ q : ℂ)) * star (U (j0 b) q)) := by
                  rw [hU_star (j0 b) p, hshift_star b q]
          _ = (Complex.I * Complex.exp (-Complex.I * (θ q : ℂ))) *
                (star (U (j0 b) q) * U (j0 b) (neg p)) := by ring
      rw [hterm, ← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv (bond_left_equiv (by omega : 0 < 2 * m)) _ _ fun _ ↦ rfl
    have horth : ∑ j : Fin (2 * m), star (U j q) * U j (neg p) = if q = neg p then 1 else 0 := by
      have h := congr_fun₂ hU q (neg p)
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    rw [hcoeff, horth]
    by_cases hqp : neg p = q
    · subst hqp; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (hqp h.symm).elim,
        ite_eq_right_iff.mpr fun h ↦ (hqp h).elim, mul_zero]
  rw [hq_sum]
  have hexp_neg' : Complex.exp (-(Complex.I * (θ (neg p) : ℂ))) =
      Complex.exp (Complex.I * (θ p : ℂ)) := by
    rw [Complex.exp_neg, hexp_neg p, ← Complex.exp_neg]
    congr 1; ring
  simp [hexp_neg']

private lemma fourier_realSpace_quadratic_eq {m : ℕ} [NeZero m] {n ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] (U : Matrix (Fin (2 * m)) ι ℂ)
    (hU : Uᴴ * U = 1) (hcard : Fintype.card ι = 2 * m)
    (θ : ι → ℝ) (neg : ι → ι) (hb : ℂ) (hs_real : star hb = hb)
    (hU_succ : ∀ (r : Fin (2 * m - 1)) (p : ι),
      U ⟨r.1 + 1, by have := r.isLt; omega⟩ p =
        Complex.exp (Complex.I * (θ p : ℂ)) * U ⟨r.1, by omega⟩ p)
    (hU_bd : ∀ p : ι,
      hb * U ⟨0, NeZero.pos (2 * m)⟩ p =
        Complex.exp (Complex.I * (θ p : ℂ)) *
          U ⟨2 * m - 1, Nat.sub_lt (NeZero.pos (2 * m)) Nat.one_pos⟩ p)
    (hU_star : ∀ (j : Fin (2 * m)) (p : ι), star (U j p) = Complex.I * U j (neg p))
    (hexp_neg : ∀ p : ι,
      Complex.exp (Complex.I * (θ (neg p) : ℂ)) = Complex.exp (-Complex.I * (θ p : ℂ)))
    (γ g : ℝ) (d : ι → Matrix n n ℂ) :
    sectorRealSpaceFermionHamiltonian (2 * m) γ g hb (carTransform U d) =
      (∑ p : ι, (((-2 * Real.cos (θ p) : ℝ) : ℂ) • ((d p)ᴴ * d p) -
        (g : ℂ) • (1 - (2 : ℂ) • ((d p)ᴴ * d p)))) -
      (γ : ℂ) • (∑ p : ι,
        ((Complex.I * Complex.exp (Complex.I * (θ p : ℂ))) • ((d p)ᴴ * (d (neg p))ᴴ) +
          (-Complex.I * Complex.exp (-Complex.I * (θ p : ℂ))) • (d (neg p) * d p))) := by
  have hm : 0 < m := NeZero.pos m
  let c := carTransform U d
  have hhop_fwd := fourier_hopping_forward hm U hU θ hb hU_succ hU_bd d
  have hhop_bwd :
      (∑ r : Fin (2 * m - 1),
          (c ⟨r.1 + 1, by have := r.isLt; omega⟩)ᴴ * c ⟨r.1, by omega⟩) +
        hb • ((c ⟨0, by omega⟩)ᴴ * c ⟨2 * m - 1, by omega⟩) =
        ∑ p : ι, Complex.exp (-Complex.I * (θ p : ℂ)) • ((d p)ᴴ * d p) := by
    have hconj := congrArg Matrix.conjTranspose hhop_fwd
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hs_real] at hconj
    rw [hconj]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hpair_fwd := fourier_pairing_forward hm U hU θ neg hb hs_real hU_succ hU_bd hU_star
    hexp_neg d
  have hpair_bwd :
      (∑ r : Fin (2 * m - 1),
          c ⟨r.1 + 1, by have := r.isLt; omega⟩ * c ⟨r.1, by omega⟩) +
        hb • (c ⟨0, by omega⟩ * c ⟨2 * m - 1, by omega⟩) =
        ∑ p : ι, (-Complex.I * Complex.exp (-Complex.I * (θ p : ℂ))) • (d (neg p) * d p) := by
    have hconj := congrArg Matrix.conjTranspose hpair_fwd
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hs_real] at hconj
    rw [hconj]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    simp only [star_mul, Complex.star_def, Complex.conj_I, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal]
    ring
  have hsplit_hop :
      (∑ r : Fin (2 * m - 1),
          ((c ⟨r.1, by omega⟩)ᴴ * c ⟨r.1 + 1, by have := r.isLt; omega⟩ +
            (c ⟨r.1 + 1, by have := r.isLt; omega⟩)ᴴ * c ⟨r.1, by omega⟩ +
            (γ : ℂ) • ((c ⟨r.1, by omega⟩)ᴴ * (c ⟨r.1 + 1, by have := r.isLt; omega⟩)ᴴ +
              c ⟨r.1 + 1, by have := r.isLt; omega⟩ * c ⟨r.1, by omega⟩))) +
        hb • ((c ⟨2 * m - 1, by omega⟩)ᴴ * c ⟨0, by omega⟩ +
          (c ⟨0, by omega⟩)ᴴ * c ⟨2 * m - 1, by omega⟩ +
          (γ : ℂ) • ((c ⟨2 * m - 1, by omega⟩)ᴴ * (c ⟨0, by omega⟩)ᴴ +
            c ⟨0, by omega⟩ * c ⟨2 * m - 1, by omega⟩)) =
        (((∑ r : Fin (2 * m - 1),
              (c ⟨r.1, by omega⟩)ᴴ * c ⟨r.1 + 1, by have := r.isLt; omega⟩) +
            hb • ((c ⟨2 * m - 1, by omega⟩)ᴴ * c ⟨0, by omega⟩)) +
          ((∑ r : Fin (2 * m - 1),
              (c ⟨r.1 + 1, by have := r.isLt; omega⟩)ᴴ * c ⟨r.1, by omega⟩) +
            hb • ((c ⟨0, by omega⟩)ᴴ * c ⟨2 * m - 1, by omega⟩))) +
          (γ : ℂ) • (((∑ r : Fin (2 * m - 1),
                (c ⟨r.1, by omega⟩)ᴴ * (c ⟨r.1 + 1, by have := r.isLt; omega⟩)ᴴ) +
              hb • ((c ⟨2 * m - 1, by omega⟩)ᴴ * (c ⟨0, by omega⟩)ᴴ)) +
            ((∑ r : Fin (2 * m - 1),
                c ⟨r.1 + 1, by have := r.isLt; omega⟩ * c ⟨r.1, by omega⟩) +
              hb • (c ⟨0, by omega⟩ * c ⟨2 * m - 1, by omega⟩))) := by
    simp only [Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, smul_smul, mul_comm hb (γ : ℂ)]
    abel
  have hcos_sum :
      -((∑ p : ι, Complex.exp (Complex.I * (θ p : ℂ)) • ((d p)ᴴ * d p)) +
          ∑ p : ι, Complex.exp (-Complex.I * (θ p : ℂ)) • ((d p)ᴴ * d p)) =
        ∑ p : ι, ((-2 * Real.cos (θ p) : ℝ) : ℂ) • ((d p)ᴴ * d p) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← add_smul, ← neg_smul]
    congr 1
    have hcos : Complex.cos (θ p : ℂ) =
        (Complex.exp (Complex.I * (θ p : ℂ)) + Complex.exp (-Complex.I * (θ p : ℂ))) / 2 := by
      rw [Complex.cos]; congr 1; ring_nf
    rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_cos, hcos]
    ring
  have hnum : ∑ i : Fin (2 * m), (1 - (2 : ℂ) • ((c i)ᴴ * c i)) =
      ∑ p : ι, (1 - (2 : ℂ) • ((d p)ᴴ * d p)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, hcard, ← Finset.smul_sum,
      ← Finset.smul_sum, sum_conjTranspose_mul_carTransform hU d]
  have hpair_sum :
      (∑ p : ι, (Complex.I * Complex.exp (Complex.I * (θ p : ℂ))) • ((d p)ᴴ * (d (neg p))ᴴ)) +
        ∑ p : ι, (-Complex.I * Complex.exp (-Complex.I * (θ p : ℂ))) • (d (neg p) * d p) =
      ∑ p : ι,
        ((Complex.I * Complex.exp (Complex.I * (θ p : ℂ))) • ((d p)ᴴ * (d (neg p))ᴴ) +
          (-Complex.I * Complex.exp (-Complex.I * (θ p : ℂ))) • (d (neg p) * d p)) :=
    Finset.sum_add_distrib.symm
  have hsub_neg (a b d : Matrix n n ℂ) : -a - b - d = -(a + b) - d := by abel
  rw [sectorRealSpaceFermionHamiltonian_def]
  dsimp only
  rw [hsub_neg, hsplit_hop, hhop_fwd, hhop_bwd, hpair_fwd, hpair_bwd, hnum, Finset.smul_sum,
    hpair_sum]
  calc -((∑ p : ι, Complex.exp (Complex.I * (θ p : ℂ)) • ((d p)ᴴ * d p) +
            ∑ p : ι, Complex.exp (-Complex.I * (θ p : ℂ)) • ((d p)ᴴ * d p)) +
          (γ : ℂ) • _) -
        ∑ p : ι, (g : ℂ) • (1 - (2 : ℂ) • ((d p)ᴴ * d p))
      = (-((∑ p : ι, Complex.exp (Complex.I * (θ p : ℂ)) • ((d p)ᴴ * d p)) +
            ∑ p : ι, Complex.exp (-Complex.I * (θ p : ℂ)) • ((d p)ᴴ * d p)) -
          ∑ p : ι, (g : ℂ) • (1 - (2 : ℂ) • ((d p)ᴴ * d p))) - (γ : ℂ) • _ := by abel
    _ = (∑ p : ι, ((-2 * Real.cos (θ p) : ℝ) : ℂ) • ((d p)ᴴ * d p) -
          ∑ p : ι, (g : ℂ) • (1 - (2 : ℂ) • ((d p)ᴴ * d p))) - (γ : ℂ) • _ := by rw [hcos_sum]
    _ = _ := by rw [Finset.sum_sub_distrib]

private lemma fourier_entry_star {m : ℕ} (θ θ' : ℝ) (j : ℕ)
    (hθ : Complex.exp (Complex.I * (θ' : ℂ)) = Complex.exp (-Complex.I * (θ : ℂ))) :
    star ((Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) / ((Real.sqrt (2 * m) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))) =
      Complex.I *
        ((Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) / ((Real.sqrt (2 * m) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (θ' : ℂ) * (j : ℂ))) := by
  have hi : Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) =
      star (Complex.exp (-Complex.I * (Real.pi : ℂ) / 4)) := by
    have hi_exp : Complex.I = Complex.exp (Complex.I * (Real.pi : ℂ) / 2) := by
      rw [show Complex.I * (Real.pi : ℂ) / 2 = (Real.pi / 2 : ℝ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      simp
    conv_lhs => arg 1; rw [hi_exp]
    rw [← Complex.exp_add, Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  have hexp_j : Complex.exp (Complex.I * (θ' : ℂ) * (j : ℂ)) =
      Complex.exp (-Complex.I * (θ : ℂ) * (j : ℂ)) := by
    rw [mul_comm (Complex.I * (θ' : ℂ)), mul_comm (-Complex.I * (θ : ℂ)),
      Complex.exp_nat_mul, Complex.exp_nat_mul, hθ]
  have hstar_j : star (Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))) =
      Complex.exp (-Complex.I * (θ : ℂ) * (j : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast]
  rw [star_mul, star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hstar_j,
    hexp_j, ← hi]
  ring

private lemma pair_number_algebra {n : Type*} [Fintype n] [DecidableEq n] (_γ g k : ℝ)
    (ck cmk : Matrix n n ℂ) (hcar : cmk * cmkᴴ + cmkᴴ * cmk = 1) :
    ((-2 * Real.cos k : ℝ) : ℂ) • (ckᴴ * ck) - (g : ℂ) • (1 - (2 : ℂ) • (ckᴴ * ck)) +
      (((-2 * Real.cos k : ℝ) : ℂ) • (cmkᴴ * cmk) - (g : ℂ) • (1 - (2 : ℂ) • (cmkᴴ * cmk))) =
      ((2 * (g - Real.cos k) : ℝ) : ℂ) • (ckᴴ * ck - cmk * cmkᴴ) -
        ((2 * Real.cos k : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  have hcmk : cmkᴴ * cmk = 1 - cmk * cmkᴴ := eq_sub_of_add_eq' hcar
  rw [hcmk]
  simp only [smul_sub, smul_smul]
  have h1 : (((-2 * Real.cos k : ℝ) : ℂ) + (g : ℂ) * 2) =
      ((2 * (g - Real.cos k) : ℝ) : ℂ) := by push_cast; ring
  have h2 : (-((-2 * Real.cos k : ℝ) : ℂ) - (g : ℂ) * 2) =
      -((2 * (g - Real.cos k) : ℝ) : ℂ) := by push_cast; ring
  have h3 : -((g : ℂ) • (1 : Matrix n n ℂ)) + (((-2 * Real.cos k : ℝ) : ℂ) • 1 -
      ((g : ℂ) • 1 - ((g : ℂ) * 2) • 1)) =
      -((2 * Real.cos k : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    rw [← neg_smul, ← sub_smul, ← sub_smul, ← add_smul]
    congr 1; push_cast; ring
  calc ((-2 * Real.cos k : ℝ) : ℂ) • (ckᴴ * ck) - ((g : ℂ) • 1 - ((g : ℂ) * 2) • (ckᴴ * ck)) +
        (((-2 * Real.cos k : ℝ) : ℂ) • 1 - ((-2 * Real.cos k : ℝ) : ℂ) • (cmk * cmkᴴ) -
          ((g : ℂ) • 1 - (((g : ℂ) * 2) • 1 - ((g : ℂ) * 2) • (cmk * cmkᴴ))))
      = (((-2 * Real.cos k : ℝ) : ℂ) + (g : ℂ) * 2) • (ckᴴ * ck) +
          (-((-2 * Real.cos k : ℝ) : ℂ) - (g : ℂ) * 2) • (cmk * cmkᴴ) +
          (-((g : ℂ) • (1 : Matrix n n ℂ)) + (((-2 * Real.cos k : ℝ) : ℂ) • 1 -
            ((g : ℂ) • 1 - ((g : ℂ) * 2) • 1))) := by
          rw [add_smul, sub_smul, neg_smul]; abel
    _ = ((2 * (g - Real.cos k) : ℝ) : ℂ) • (ckᴴ * ck) -
          ((2 * (g - Real.cos k) : ℝ) : ℂ) • (cmk * cmkᴴ) -
          ((2 * Real.cos k : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
          rw [h1, h2, h3]; simp only [neg_smul]; abel

private lemma pair_pairing_algebra {n : Type*} [Fintype n] (γ k : ℝ) (ck cmk : Matrix n n ℂ)
    (hanti_c : cmk * ck = -(ck * cmk)) (hanti_d : cmkᴴ * ckᴴ = -(ckᴴ * cmkᴴ)) :
    -((γ : ℂ) •
      (((Complex.I * Complex.exp (Complex.I * (k : ℂ))) • (ckᴴ * cmkᴴ) +
          (-Complex.I * Complex.exp (-Complex.I * (k : ℂ))) • (cmk * ck)) +
        ((Complex.I * Complex.exp (-Complex.I * (k : ℂ))) • (cmkᴴ * ckᴴ) +
          (-Complex.I * Complex.exp (Complex.I * (k : ℂ))) • (ck * cmk)))) =
      ((2 * (γ * Real.sin k) : ℝ) : ℂ) • (ckᴴ * cmkᴴ + cmk * ck) := by
  have hc1 : Complex.I * Complex.exp (-Complex.I * (k : ℂ)) -
      Complex.I * Complex.exp (Complex.I * (k : ℂ)) = (2 * Real.sin k : ℂ) := by
    rw [show Complex.I * (k : ℂ) = (k : ℝ) * Complex.I by ring,
      show -Complex.I * (k : ℂ) = ((-k : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    linear_combination -2 * Complex.sin (k : ℂ) * Complex.I_sq
  have h1 : -((γ : ℂ) • ((Complex.I * Complex.exp (Complex.I * (k : ℂ))) • (ckᴴ * cmkᴴ) +
      (Complex.I * Complex.exp (-Complex.I * (k : ℂ))) • (-(ckᴴ * cmkᴴ)))) =
      ((2 * (γ * Real.sin k) : ℝ) : ℂ) • (ckᴴ * cmkᴴ) := by
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul, smul_smul, ← neg_smul]
    congr 1
    rw [show -((γ : ℂ) * (Complex.I * Complex.exp (Complex.I * (k : ℂ)) -
        Complex.I * Complex.exp (-Complex.I * (k : ℂ)))) =
        (γ : ℂ) * (Complex.I * Complex.exp (-Complex.I * (k : ℂ)) -
          Complex.I * Complex.exp (Complex.I * (k : ℂ))) by ring, hc1]
    push_cast; ring
  have h2 : -((γ : ℂ) • ((-Complex.I * Complex.exp (-Complex.I * (k : ℂ))) • (cmk * ck) +
      (-Complex.I * Complex.exp (Complex.I * (k : ℂ))) • (-(cmk * ck)))) =
      ((2 * (γ * Real.sin k) : ℝ) : ℂ) • (cmk * ck) := by
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul, smul_smul, ← neg_smul]
    congr 1
    rw [show -((γ : ℂ) * (-Complex.I * Complex.exp (-Complex.I * (k : ℂ)) -
        -Complex.I * Complex.exp (Complex.I * (k : ℂ)))) =
        (γ : ℂ) * (Complex.I * Complex.exp (-Complex.I * (k : ℂ)) -
          Complex.I * Complex.exp (Complex.I * (k : ℂ))) by ring, hc1]
    push_cast; ring
  have hck : ck * cmk = -(cmk * ck) := by rw [hanti_c, neg_neg]
  rw [hanti_d, hck]
  have hsplit : -((γ : ℂ) •
      (((Complex.I * Complex.exp (Complex.I * (k : ℂ))) • (ckᴴ * cmkᴴ) +
          (-Complex.I * Complex.exp (-Complex.I * (k : ℂ))) • (cmk * ck)) +
        ((Complex.I * Complex.exp (-Complex.I * (k : ℂ))) • (-(ckᴴ * cmkᴴ)) +
          (-Complex.I * Complex.exp (Complex.I * (k : ℂ))) • (-(cmk * ck))))) =
      -((γ : ℂ) • ((Complex.I * Complex.exp (Complex.I * (k : ℂ))) • (ckᴴ * cmkᴴ) +
        (Complex.I * Complex.exp (-Complex.I * (k : ℂ))) • (-(ckᴴ * cmkᴴ)))) +
      -((γ : ℂ) • ((-Complex.I * Complex.exp (-Complex.I * (k : ℂ))) • (cmk * ck) +
        (-Complex.I * Complex.exp (Complex.I * (k : ℂ))) • (-(cmk * ck)))) := by
    simp only [smul_add, smul_neg, neg_add_rev, neg_neg]
    abel
  rw [hsplit, h1, h2, ← smul_add]

private lemma sum_cos_posMomentum_eq_zero (m : ℕ) :
    ∑ j : Fin m, Real.cos (posMomentum m j) = 0 := by
  have hneg : ∑ j : Fin m, Real.cos (posMomentum m j) =
      -∑ j : Fin m, Real.cos (posMomentum m j) := by
    calc ∑ j : Fin m, Real.cos (posMomentum m j)
        = ∑ j : Fin m, Real.cos (posMomentum m (Fin.rev j)) :=
          (Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl).symm
      _ = ∑ j : Fin m, -Real.cos (posMomentum m j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [posMomentum_rev, Real.cos_pi_sub]
      _ = -∑ j : Fin m, Real.cos (posMomentum m j) := by rw [Finset.sum_neg_distrib]
  linarith

private lemma sum_cos_negMomentum_eq_zero (m : ℕ) :
    ∑ j : Fin (m - 1), Real.cos (negMomentum m j) = 0 := by
  have hneg : ∑ j : Fin (m - 1), Real.cos (negMomentum m j) =
      -∑ j : Fin (m - 1), Real.cos (negMomentum m j) := by
    calc ∑ j : Fin (m - 1), Real.cos (negMomentum m j)
        = ∑ j : Fin (m - 1), Real.cos (negMomentum m (Fin.rev j)) :=
          (Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl).symm
      _ = ∑ j : Fin (m - 1), -Real.cos (negMomentum m j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [negMomentum_rev, Real.cos_pi_sub]
      _ = -∑ j : Fin (m - 1), Real.cos (negMomentum m j) := by rw [Finset.sum_neg_distrib]
  linarith

/-- Positive-parity sector real-space fermionic Hamiltonian with antiperiodic boundary sign
`hb = -1` equals `posFermionHamiltonian m γ g (posMomentumFermion m)`. -/
theorem posSector_realSpace_eq_posFermionHamiltonian (m : ℕ) [NeZero m] (γ g : ℝ) :
    sectorRealSpaceFermionHamiltonian (2 * m) γ g (-1) (jwFermion (2 * m)) =
      posFermionHamiltonian m γ g (posMomentumFermion m) := by
  have hm : 0 < m := NeZero.pos m
  have hu := (posFourierMatrix_unitary m hm).2
  have hcard : Fintype.card (FullPosMomentumIdx m) = 2 * m := by
    rw [Fintype.card_sum, Fintype.card_fin, two_mul]
  have hjw : jwFermion (2 * m) = carTransform (posFourierMatrix m) (posMomentumFermion m) :=
    funext fun j ↦ by
      rw [jwFermion_eq_fourier_posMomentumFermion m hm j, carTransform_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [posFourierMatrix_apply]
  have hsucc : ∀ (r : Fin (2 * m - 1)) (p : FullPosMomentumIdx m),
      posFourierMatrix m ⟨r.1 + 1, by have := r.isLt; omega⟩ p =
        Complex.exp (Complex.I * (fullPosMomentum m p : ℂ)) *
          posFourierMatrix m ⟨r.1, by omega⟩ p := by
    intro r p
    simp only [posFourierMatrix_apply, Nat.cast_add, Nat.cast_one]
    have hexp : Complex.exp (Complex.I * (fullPosMomentum m p : ℂ) * ((r.1 : ℂ) + 1)) =
        Complex.exp (Complex.I * (fullPosMomentum m p : ℂ)) *
          Complex.exp (Complex.I * (fullPosMomentum m p : ℂ) * (r.1 : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hbd : ∀ p : FullPosMomentumIdx m,
      (-1 : ℂ) * posFourierMatrix m ⟨0, by omega⟩ p =
        Complex.exp (Complex.I * (fullPosMomentum m p : ℂ)) *
          posFourierMatrix m ⟨2 * m - 1, by omega⟩ p := by
    intro p
    obtain ⟨z, hz⟩ := two_mul_m_mul_fullPosMomentum m hm p
    have h2m : Complex.exp (Complex.I * (fullPosMomentum m p : ℂ) * ((2 * m : ℕ) : ℂ)) = -1 := by
      have harg : Complex.I * (fullPosMomentum m p : ℂ) * ((2 * m : ℕ) : ℂ) =
          (2 * (z : ℂ) + 1) * (Real.pi * Complex.I) := by
        have hcz : (2 * m : ℂ) * (fullPosMomentum m p : ℂ) = (2 * z + 1) * (Real.pi : ℂ) := by
          exact_mod_cast hz
        push_cast; linear_combination Complex.I * hcz
      rw [harg, add_mul, one_mul, Complex.exp_add, Complex.exp_pi_mul_I,
        show (2 : ℂ) * (z : ℂ) * (Real.pi * Complex.I) =
          (z : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I, one_mul]
    simp only [posFourierMatrix_apply, Nat.cast_zero, mul_zero, Complex.exp_zero, mul_one]
    have hcast : (((2 * m - 1 : ℕ) : ℂ) + 1) = ((2 * m : ℕ) : ℂ) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
    have hexp : Complex.exp (Complex.I * (fullPosMomentum m p : ℂ)) *
        Complex.exp (Complex.I * (fullPosMomentum m p : ℂ) * ((2 * m - 1 : ℕ) : ℂ)) = -1 := by
      rw [← Complex.exp_add,
        show Complex.I * (fullPosMomentum m p : ℂ) +
          Complex.I * (fullPosMomentum m p : ℂ) * ((2 * m - 1 : ℕ) : ℂ) =
          Complex.I * (fullPosMomentum m p : ℂ) * (((2 * m - 1 : ℕ) : ℂ) + 1) by ring,
        hcast, h2m]
    calc (-1 : ℂ) * (Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) / ((Real.sqrt (2 * m) : ℝ) : ℂ))
        = (Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) / ((Real.sqrt (2 * m) : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (fullPosMomentum m p : ℂ)) *
              Complex.exp (Complex.I * (fullPosMomentum m p : ℂ) *
                ((2 * m - 1 : ℕ) : ℂ))) := by rw [hexp]; ring
      _ = _ := by ring
  have hexp_neg : ∀ p : FullPosMomentumIdx m,
      Complex.exp (Complex.I * (fullPosMomentum m (Sum.swap p) : ℂ)) =
        Complex.exp (-Complex.I * (fullPosMomentum m p : ℂ)) := by
    intro p; rcases p with j | j <;> simp [neg_neg]
  have hstar : ∀ (j : Fin (2 * m)) (p : FullPosMomentumIdx m),
      star (posFourierMatrix m j p) = Complex.I * posFourierMatrix m j (Sum.swap p) := by
    intro j p
    simp only [posFourierMatrix_apply]
    exact fourier_entry_star (fullPosMomentum m p) (fullPosMomentum m (Sum.swap p)) j.1
      (hexp_neg p)
  rw [hjw, fourier_realSpace_quadratic_eq (posFourierMatrix m) hu hcard
    (fullPosMomentum m) Sum.swap (-1) (by simp) hsucc hbd hstar hexp_neg γ g
    (posMomentumFermion m)]
  have hc := isCARFamily_posMomentumFermion m hm
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.smul_sum, ← Finset.sum_sub_distrib,
    posFermionHamiltonian_def]
  have hterm :
      ∑ j : Fin m,
        ((((-2 * Real.cos (fullPosMomentum m (Sum.inl j)) : ℝ) : ℂ) •
            ((posMomentumFermion m (Sum.inl j))ᴴ * posMomentumFermion m (Sum.inl j)) -
            (g : ℂ) • (1 - (2 : ℂ) •
              ((posMomentumFermion m (Sum.inl j))ᴴ * posMomentumFermion m (Sum.inl j)))) +
          (((-2 * Real.cos (fullPosMomentum m (Sum.inr j)) : ℝ) : ℂ) •
            ((posMomentumFermion m (Sum.inr j))ᴴ * posMomentumFermion m (Sum.inr j)) -
            (g : ℂ) • (1 - (2 : ℂ) •
              ((posMomentumFermion m (Sum.inr j))ᴴ * posMomentumFermion m (Sum.inr j)))) -
          (γ : ℂ) •
            (((Complex.I * Complex.exp (Complex.I * (fullPosMomentum m (Sum.inl j) : ℂ))) •
                ((posMomentumFermion m (Sum.inl j))ᴴ *
                  (posMomentumFermion m (Sum.swap (Sum.inl j)))ᴴ) +
              (-Complex.I * Complex.exp (-Complex.I * (fullPosMomentum m (Sum.inl j) : ℂ))) •
                (posMomentumFermion m (Sum.swap (Sum.inl j)) *
                  posMomentumFermion m (Sum.inl j))) +
            ((Complex.I * Complex.exp (Complex.I * (fullPosMomentum m (Sum.inr j) : ℂ))) •
                ((posMomentumFermion m (Sum.inr j))ᴴ *
                  (posMomentumFermion m (Sum.swap (Sum.inr j)))ᴴ) +
              (-Complex.I * Complex.exp (-Complex.I * (fullPosMomentum m (Sum.inr j) : ℂ))) •
                (posMomentumFermion m (Sum.swap (Sum.inr j)) *
                  posMomentumFermion m (Sum.inr j))))) =
        ∑ j : Fin m,
          (carPairHamiltonian γ g (posMomentum m j)
            (posMomentumFermion m (Sum.inl j)) (posMomentumFermion m (Sum.inr j)) -
            ((2 * Real.cos (posMomentum m j) : ℝ) : ℂ) • (1 : _)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [fullPosMomentum_apply_inl, fullPosMomentum_apply_inr, Real.cos_neg, Sum.swap_inl,
      Sum.swap_inr, Complex.ofReal_neg, mul_neg]
    rw [show -(Complex.I * (posMomentum m j : ℂ)) = -Complex.I * (posMomentum m j : ℂ) by ring,
      show -(-Complex.I * (posMomentum m j : ℂ)) = Complex.I * (posMomentum m j : ℂ) by ring]
    have hnum := pair_number_algebra γ g (posMomentum m j) (posMomentumFermion m (Sum.inl j))
      (posMomentumFermion m (Sum.inr j)) (hc.mul_conjTranspose_self (Sum.inr j))
    have hpair := pair_pairing_algebra γ (posMomentum m j) (posMomentumFermion m (Sum.inl j))
      (posMomentumFermion m (Sum.inr j)) (hc.mul_eq_neg_mul (Sum.inr j) (Sum.inl j))
      (hc.conjTranspose_mul_eq_neg (Sum.inr j) (Sum.inl j))
    rw [sub_eq_add_neg _ ((γ : ℂ) • _), hnum, hpair, carPairHamiltonian_def]
    abel
  rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_smul]
  have hcos0 : ∑ j : Fin m, ((2 * Real.cos (posMomentum m j) : ℝ) : ℂ) = 0 := by
    simp_rw [← Complex.ofReal_sum, ← Finset.mul_sum, sum_cos_posMomentum_eq_zero, mul_zero,
      Complex.ofReal_zero]
  rw [hcos0, zero_smul, sub_zero]

private def fullNegSwap {m : ℕ} : FullNegMomentumIdx m → FullNegMomentumIdx m
  | Sum.inl (Sum.inl j) => Sum.inl (Sum.inr j)
  | Sum.inl (Sum.inr j) => Sum.inl (Sum.inl j)
  | Sum.inr b => Sum.inr b

/-- Negative-parity sector real-space fermionic Hamiltonian with periodic boundary sign
`hb = 1` equals `negFermionHamiltonian m γ g (negMomentumFermion m)`. -/
theorem negSector_realSpace_eq_negFermionHamiltonian (m : ℕ) [NeZero m] (γ g : ℝ) :
    sectorRealSpaceFermionHamiltonian (2 * m) γ g 1 (jwFermion (2 * m)) =
      negFermionHamiltonian m γ g (negMomentumFermion m) := by
  have hm : 0 < m := NeZero.pos m
  have hu := (negFourierMatrix_unitary m hm).2
  have hcard : Fintype.card (FullNegMomentumIdx m) = 2 * m := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    omega
  have hjw : jwFermion (2 * m) = carTransform (negFourierMatrix m) (negMomentumFermion m) :=
    funext fun j ↦ by
      rw [jwFermion_eq_fourier_negMomentumFermion m hm j, carTransform_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [negFourierMatrix_apply]
  have hsucc : ∀ (r : Fin (2 * m - 1)) (p : FullNegMomentumIdx m),
      negFourierMatrix m ⟨r.1 + 1, by have := r.isLt; omega⟩ p =
        Complex.exp (Complex.I * (fullNegMomentum m p : ℂ)) *
          negFourierMatrix m ⟨r.1, by omega⟩ p := by
    intro r p
    simp only [negFourierMatrix_apply, Nat.cast_add, Nat.cast_one]
    have hexp : Complex.exp (Complex.I * (fullNegMomentum m p : ℂ) * ((r.1 : ℂ) + 1)) =
        Complex.exp (Complex.I * (fullNegMomentum m p : ℂ)) *
          Complex.exp (Complex.I * (fullNegMomentum m p : ℂ) * (r.1 : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hbd : ∀ p : FullNegMomentumIdx m,
      (1 : ℂ) * negFourierMatrix m ⟨0, by omega⟩ p =
        Complex.exp (Complex.I * (fullNegMomentum m p : ℂ)) *
          negFourierMatrix m ⟨2 * m - 1, by omega⟩ p := by
    intro p
    obtain ⟨z, hz⟩ := two_mul_m_mul_fullNegMomentum m hm p
    have h2m : Complex.exp (Complex.I * (fullNegMomentum m p : ℂ) * ((2 * m : ℕ) : ℂ)) = 1 := by
      have harg : Complex.I * (fullNegMomentum m p : ℂ) * ((2 * m : ℕ) : ℂ) =
          (z : ℂ) * (2 * Real.pi * Complex.I) := by
        have hcz : (2 * m : ℂ) * (fullNegMomentum m p : ℂ) = 2 * z * (Real.pi : ℂ) := by
          exact_mod_cast hz
        push_cast; linear_combination Complex.I * hcz
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp only [negFourierMatrix_apply, Nat.cast_zero, mul_zero, Complex.exp_zero, mul_one]
    have hcast : (((2 * m - 1 : ℕ) : ℂ) + 1) = ((2 * m : ℕ) : ℂ) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
    have hexp : Complex.exp (Complex.I * (fullNegMomentum m p : ℂ)) *
        Complex.exp (Complex.I * (fullNegMomentum m p : ℂ) * ((2 * m - 1 : ℕ) : ℂ)) = 1 := by
      rw [← Complex.exp_add,
        show Complex.I * (fullNegMomentum m p : ℂ) +
          Complex.I * (fullNegMomentum m p : ℂ) * ((2 * m - 1 : ℕ) : ℂ) =
          Complex.I * (fullNegMomentum m p : ℂ) * (((2 * m - 1 : ℕ) : ℂ) + 1) by ring,
        hcast, h2m]
    calc (1 : ℂ) * (Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) / ((Real.sqrt (2 * m) : ℝ) : ℂ))
        = (Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) / ((Real.sqrt (2 * m) : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (fullNegMomentum m p : ℂ)) *
              Complex.exp (Complex.I * (fullNegMomentum m p : ℂ) *
                ((2 * m - 1 : ℕ) : ℂ))) := by rw [hexp]; ring
      _ = _ := by ring
  have hexp_neg : ∀ p : FullNegMomentumIdx m,
      Complex.exp (Complex.I * (fullNegMomentum m (fullNegSwap p) : ℂ)) =
        Complex.exp (-Complex.I * (fullNegMomentum m p : ℂ)) := by
    intro p
    rcases p with (j | j) | (_ | _)
    · simp only [fullNegSwap, fullNegMomentum_apply_inl_inr, fullNegMomentum_apply_inl_inl,
        Complex.ofReal_neg, mul_neg]
      congr 1; ring
    · simp only [fullNegSwap, fullNegMomentum_apply_inl_inl, fullNegMomentum_apply_inl_inr,
        Complex.ofReal_neg, mul_neg]
      congr 1; ring
    · simp only [fullNegSwap, fullNegMomentum_apply_inr_false, Complex.ofReal_zero, mul_zero]
    · simp only [fullNegSwap, fullNegMomentum_apply_inr_true]
      rw [mul_comm Complex.I, Complex.exp_pi_mul_I, neg_mul, Complex.exp_neg,
        mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hstar : ∀ (j : Fin (2 * m)) (p : FullNegMomentumIdx m),
      star (negFourierMatrix m j p) = Complex.I * negFourierMatrix m j (fullNegSwap p) := by
    intro j p
    simp only [negFourierMatrix_apply]
    exact fourier_entry_star (fullNegMomentum m p) (fullNegMomentum m (fullNegSwap p)) j.1
      (hexp_neg p)
  rw [hjw, fourier_realSpace_quadratic_eq (negFourierMatrix m) hu hcard
    (fullNegMomentum m) fullNegSwap 1 (by simp) hsucc hbd hstar hexp_neg γ g
    (negMomentumFermion m)]
  have hc := isCARFamily_negMomentumFermion m hm
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_bool]
  have hpair_bd (b : Bool) :
      (Complex.I * Complex.exp (Complex.I * (fullNegMomentum m (Sum.inr b) : ℂ))) •
          ((negMomentumFermion m (Sum.inr b))ᴴ *
            (negMomentumFermion m (fullNegSwap (Sum.inr b)))ᴴ) +
        (-Complex.I * Complex.exp (-Complex.I * (fullNegMomentum m (Sum.inr b) : ℂ))) •
          (negMomentumFermion m (fullNegSwap (Sum.inr b)) *
            negMomentumFermion m (Sum.inr b)) = 0 := by
    simp only [fullNegSwap, hc.conjTranspose_mul_conjTranspose_self (Sum.inr b),
      hc.mul_self (Sum.inr b), smul_zero, add_zero]
  have hc0 : carBoundaryHamiltonian (g - 1) (negMomentumFermion m (Sum.inr false)) =
      ((-2 * Real.cos 0 : ℝ) : ℂ) •
          ((negMomentumFermion m (Sum.inr false))ᴴ * negMomentumFermion m (Sum.inr false)) -
        (g : ℂ) • (1 - (2 : ℂ) •
          ((negMomentumFermion m (Sum.inr false))ᴴ * negMomentumFermion m (Sum.inr false))) +
        (1 : _) := by
    have hone : (1 : Matrix (Fin (2 * m) → Fin 2) (Fin (2 * m) → Fin 2) ℂ) =
        negMomentumFermion m (Sum.inr false) * (negMomentumFermion m (Sum.inr false))ᴴ +
          (negMomentumFermion m (Sum.inr false))ᴴ * negMomentumFermion m (Sum.inr false) :=
      (hc.mul_conjTranspose_self (Sum.inr false)).symm
    rw [carBoundaryHamiltonian_def, Real.cos_zero,
      show ((-2 * (1 : ℝ) : ℝ) : ℂ) = (-2 : ℂ) by norm_num, hone,
      Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_sub, smul_sub, smul_add,
      smul_smul, mul_two, add_smul, neg_smul,
      two_smul ℂ ((negMomentumFermion m (Sum.inr false))ᴴ * negMomentumFermion m (Sum.inr false))]
    abel
  have hcpi : carBoundaryHamiltonian (g + 1) (negMomentumFermion m (Sum.inr true)) =
      ((-2 * Real.cos Real.pi : ℝ) : ℂ) •
          ((negMomentumFermion m (Sum.inr true))ᴴ * negMomentumFermion m (Sum.inr true)) -
        (g : ℂ) • (1 - (2 : ℂ) •
          ((negMomentumFermion m (Sum.inr true))ᴴ * negMomentumFermion m (Sum.inr true))) -
        (1 : _) := by
    have hone : (1 : Matrix (Fin (2 * m) → Fin 2) (Fin (2 * m) → Fin 2) ℂ) =
        negMomentumFermion m (Sum.inr true) * (negMomentumFermion m (Sum.inr true))ᴴ +
          (negMomentumFermion m (Sum.inr true))ᴴ * negMomentumFermion m (Sum.inr true) :=
      (hc.mul_conjTranspose_self (Sum.inr true)).symm
    rw [carBoundaryHamiltonian_def, Real.cos_pi,
      show ((-2 * (-1 : ℝ) : ℝ) : ℂ) = (2 : ℂ) by norm_num, hone,
      Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul, smul_sub, smul_sub, smul_add,
      smul_smul, mul_two, add_smul,
      two_smul ℂ ((negMomentumFermion m (Sum.inr true))ᴴ * negMomentumFermion m (Sum.inr true))]
    abel
  have hint_sum :
      ((∑ j : Fin (m - 1),
          (((-2 * Real.cos (fullNegMomentum m (Sum.inl (Sum.inl j))) : ℝ) : ℂ) •
              ((negMomentumFermion m (Sum.inl (Sum.inl j)))ᴴ *
                negMomentumFermion m (Sum.inl (Sum.inl j))) -
            (g : ℂ) • (1 - (2 : ℂ) •
              ((negMomentumFermion m (Sum.inl (Sum.inl j)))ᴴ *
                negMomentumFermion m (Sum.inl (Sum.inl j)))))) +
        ∑ j : Fin (m - 1),
          (((-2 * Real.cos (fullNegMomentum m (Sum.inl (Sum.inr j))) : ℝ) : ℂ) •
              ((negMomentumFermion m (Sum.inl (Sum.inr j)))ᴴ *
                negMomentumFermion m (Sum.inl (Sum.inr j))) -
            (g : ℂ) • (1 - (2 : ℂ) •
              ((negMomentumFermion m (Sum.inl (Sum.inr j)))ᴴ *
                negMomentumFermion m (Sum.inl (Sum.inr j)))))) -
        (γ : ℂ) •
          ((∑ j : Fin (m - 1),
              ((Complex.I * Complex.exp
                  (Complex.I * (fullNegMomentum m (Sum.inl (Sum.inl j)) : ℂ))) •
                ((negMomentumFermion m (Sum.inl (Sum.inl j)))ᴴ *
                  (negMomentumFermion m (fullNegSwap (Sum.inl (Sum.inl j))))ᴴ) +
              (-Complex.I * Complex.exp
                  (-Complex.I * (fullNegMomentum m (Sum.inl (Sum.inl j)) : ℂ))) •
                (negMomentumFermion m (fullNegSwap (Sum.inl (Sum.inl j))) *
                  negMomentumFermion m (Sum.inl (Sum.inl j))))) +
            ∑ j : Fin (m - 1),
              ((Complex.I * Complex.exp
                  (Complex.I * (fullNegMomentum m (Sum.inl (Sum.inr j)) : ℂ))) •
                ((negMomentumFermion m (Sum.inl (Sum.inr j)))ᴴ *
                  (negMomentumFermion m (fullNegSwap (Sum.inl (Sum.inr j))))ᴴ) +
              (-Complex.I * Complex.exp
                  (-Complex.I * (fullNegMomentum m (Sum.inl (Sum.inr j)) : ℂ))) •
                (negMomentumFermion m (fullNegSwap (Sum.inl (Sum.inr j))) *
                  negMomentumFermion m (Sum.inl (Sum.inr j))))) =
        ∑ j : Fin (m - 1),
          carPairHamiltonian γ g (negMomentum m j)
            (negMomentumFermion m (Sum.inl (Sum.inl j)))
            (negMomentumFermion m (Sum.inl (Sum.inr j))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    have hterm :
        ∑ j : Fin (m - 1),
          ((((-2 * Real.cos (fullNegMomentum m (Sum.inl (Sum.inl j))) : ℝ) : ℂ) •
              ((negMomentumFermion m (Sum.inl (Sum.inl j)))ᴴ *
                negMomentumFermion m (Sum.inl (Sum.inl j))) -
            (g : ℂ) • (1 - (2 : ℂ) •
              ((negMomentumFermion m (Sum.inl (Sum.inl j)))ᴴ *
                negMomentumFermion m (Sum.inl (Sum.inl j))))) +
          (((-2 * Real.cos (fullNegMomentum m (Sum.inl (Sum.inr j))) : ℝ) : ℂ) •
              ((negMomentumFermion m (Sum.inl (Sum.inr j)))ᴴ *
                negMomentumFermion m (Sum.inl (Sum.inr j))) -
            (g : ℂ) • (1 - (2 : ℂ) •
              ((negMomentumFermion m (Sum.inl (Sum.inr j)))ᴴ *
                negMomentumFermion m (Sum.inl (Sum.inr j))))) -
          (γ : ℂ) •
            (((Complex.I * Complex.exp
                  (Complex.I * (fullNegMomentum m (Sum.inl (Sum.inl j)) : ℂ))) •
                ((negMomentumFermion m (Sum.inl (Sum.inl j)))ᴴ *
                  (negMomentumFermion m (fullNegSwap (Sum.inl (Sum.inl j))))ᴴ) +
              (-Complex.I * Complex.exp
                  (-Complex.I * (fullNegMomentum m (Sum.inl (Sum.inl j)) : ℂ))) •
                (negMomentumFermion m (fullNegSwap (Sum.inl (Sum.inl j))) *
                  negMomentumFermion m (Sum.inl (Sum.inl j)))) +
            ((Complex.I * Complex.exp
                  (Complex.I * (fullNegMomentum m (Sum.inl (Sum.inr j)) : ℂ))) •
                ((negMomentumFermion m (Sum.inl (Sum.inr j)))ᴴ *
                  (negMomentumFermion m (fullNegSwap (Sum.inl (Sum.inr j))))ᴴ) +
              (-Complex.I * Complex.exp
                  (-Complex.I * (fullNegMomentum m (Sum.inl (Sum.inr j)) : ℂ))) •
                (negMomentumFermion m (fullNegSwap (Sum.inl (Sum.inr j))) *
                  negMomentumFermion m (Sum.inl (Sum.inr j)))))) =
          ∑ j : Fin (m - 1),
            (carPairHamiltonian γ g (negMomentum m j)
                (negMomentumFermion m (Sum.inl (Sum.inl j)))
                (negMomentumFermion m (Sum.inl (Sum.inr j))) -
              ((2 * Real.cos (negMomentum m j) : ℝ) : ℂ) • (1 : _)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [fullNegMomentum_apply_inl_inl, fullNegMomentum_apply_inl_inr, Real.cos_neg,
        fullNegSwap, Complex.ofReal_neg, mul_neg]
      rw [show -(Complex.I * (negMomentum m j : ℂ)) = -Complex.I * (negMomentum m j : ℂ) by ring,
        show -(-Complex.I * (negMomentum m j : ℂ)) = Complex.I * (negMomentum m j : ℂ) by ring]
      have hnum := pair_number_algebra γ g (negMomentum m j)
        (negMomentumFermion m (Sum.inl (Sum.inl j)))
        (negMomentumFermion m (Sum.inl (Sum.inr j)))
        (hc.mul_conjTranspose_self (Sum.inl (Sum.inr j)))
      have hpair := pair_pairing_algebra γ (negMomentum m j)
        (negMomentumFermion m (Sum.inl (Sum.inl j)))
        (negMomentumFermion m (Sum.inl (Sum.inr j)))
        (hc.mul_eq_neg_mul (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inl j)))
        (hc.conjTranspose_mul_eq_neg (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inl j)))
      rw [sub_eq_add_neg _ ((γ : ℂ) • _), hnum, hpair, carPairHamiltonian_def]
      abel
    rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_smul]
    have hcos0 : ∑ j : Fin (m - 1), ((2 * Real.cos (negMomentum m j) : ℝ) : ℂ) = 0 := by
      simp_rw [← Complex.ofReal_sum, ← Finset.mul_sum, sum_cos_negMomentum_eq_zero, mul_zero,
        Complex.ofReal_zero]
    rw [hcos0, zero_smul, sub_zero]
  rw [hpair_bd true, hpair_bd false, add_zero, add_zero]
  rw [negFermionHamiltonian_def, ← hint_sum, hc0, hcpi]
  simp only [fullNegMomentum_apply_inr_false, fullNegMomentum_apply_inr_true, smul_add]
  abel

end RealSpaceFourierBridge

/-! ### 2. Spin-Chain Parity Projector Identifications and Commutation -/

section ParityProjectedHamiltonian

/-- On the positive-parity subspace, `posSpinParityProj (2 * m) * xySpinHamiltonian (2 * m) γ g`
equals `posSpinParityProj (2 * m) * posFermionHamiltonian m γ g (posMomentumFermion m)`. -/
theorem posSpinParityProj_mul_xySpinHamiltonian (m : ℕ) [NeZero m] (γ g : ℝ) :
    posSpinParityProj (2 * m) * xySpinHamiltonian (2 * m) γ g =
      posSpinParityProj (2 * m) * posFermionHamiltonian m γ g (posMomentumFermion m) := by
  have hm : 0 < m := NeZero.pos m
  have hN : 2 ≤ 2 * m := by omega
  rw [← posSector_realSpace_eq_posFermionHamiltonian m γ g,
    xySpinHamiltonian_eq_jwFermion (2 * m) hN γ g, sectorRealSpaceFermionHamiltonian_def,
    Matrix.mul_sub, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub,
    ← Matrix.mul_assoc, posSpinParityProj_mul_spinChainParity]
  dsimp only
  rw [Matrix.mul_smul, neg_one_smul]
  simp only [Matrix.mul_neg]
  abel

/-- On the negative-parity subspace, `negSpinParityProj (2 * m) * xySpinHamiltonian (2 * m) γ g`
equals `negSpinParityProj (2 * m) * negFermionHamiltonian m γ g (negMomentumFermion m)`. -/
theorem negSpinParityProj_mul_xySpinHamiltonian (m : ℕ) [NeZero m] (γ g : ℝ) :
    negSpinParityProj (2 * m) * xySpinHamiltonian (2 * m) γ g =
      negSpinParityProj (2 * m) * negFermionHamiltonian m γ g (negMomentumFermion m) := by
  have hm : 0 < m := NeZero.pos m
  have hN : 2 ≤ 2 * m := by omega
  rw [← negSector_realSpace_eq_negFermionHamiltonian m γ g,
    xySpinHamiltonian_eq_jwFermion (2 * m) hN γ g, sectorRealSpaceFermionHamiltonian_def,
    Matrix.mul_sub, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub,
    ← Matrix.mul_assoc, negSpinParityProj_mul_spinChainParity]
  dsimp only
  rw [Matrix.mul_smul, one_smul, Matrix.neg_mul]
  abel

private lemma commute_carTotalParity_mul {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] {c : ι → Matrix n n ℂ} (hc : IsCARFamily c)
    {A B : Matrix n n ℂ} (hA : carTotalParity hc * A = -(A * carTotalParity hc))
    (hB : carTotalParity hc * B = -(B * carTotalParity hc)) :
    Commute (carTotalParity hc) (A * B) := by
  rw [Commute, SemiconjBy, ← Matrix.mul_assoc, hA, neg_mul, Matrix.mul_assoc, hB,
    Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

private lemma commute_carTotalParity_carPairHamiltonian {n ι : Type*} [Fintype n]
    [DecidableEq n] [Fintype ι] [DecidableEq ι] {c : ι → Matrix n n ℂ} (hc : IsCARFamily c)
    (γ g k : ℝ) (i j : ι) :
    Commute (carTotalParity hc) (carPairHamiltonian γ g k (c i) (c j)) := by
  rw [carPairHamiltonian_def]
  have h1 := commute_carTotalParity_mul hc (hc.carTotalParity_mul_create i)
    (hc.carTotalParity_mul_annihilate i)
  have h2 := commute_carTotalParity_mul hc (hc.carTotalParity_mul_annihilate j)
    (hc.carTotalParity_mul_create j)
  have h3 := commute_carTotalParity_mul hc (hc.carTotalParity_mul_create i)
    (hc.carTotalParity_mul_create j)
  have h4 := commute_carTotalParity_mul hc (hc.carTotalParity_mul_annihilate j)
    (hc.carTotalParity_mul_annihilate i)
  exact ((h1.sub_right h2).smul_right _).add_right ((h3.add_right h4).smul_right _)

private lemma commute_carTotalParity_carBoundaryHamiltonian {n ι : Type*} [Fintype n]
    [DecidableEq n] [Fintype ι] [DecidableEq ι] {c : ι → Matrix n n ℂ} (hc : IsCARFamily c)
    (ε : ℝ) (i : ι) :
    Commute (carTotalParity hc) (carBoundaryHamiltonian ε (c i)) := by
  rw [carBoundaryHamiltonian_def]
  have h1 := commute_carTotalParity_mul hc (hc.carTotalParity_mul_create i)
    (hc.carTotalParity_mul_annihilate i)
  have h2 := commute_carTotalParity_mul hc (hc.carTotalParity_mul_annihilate i)
    (hc.carTotalParity_mul_create i)
  exact (h1.sub_right h2).smul_right _

/-- `posSpinParityProj (2 * m)` commutes with
`posFermionHamiltonian m γ g (posMomentumFermion m)`. -/
theorem commute_posSpinParityProj_posFermionHamiltonian (m : ℕ) [NeZero m] (γ g : ℝ) :
    Commute (posSpinParityProj (2 * m)) (posFermionHamiltonian m γ g (posMomentumFermion m)) := by
  have hm : 0 < m := NeZero.pos m
  rw [posSpinParityProj_def]
  refine ((Commute.one_left _).add_left ?_).smul_left _
  rw [← carTotalParity_posMomentumFermion m hm, posFermionHamiltonian_def]
  exact Commute.sum_right Finset.univ _ _ fun j _ ↦
    commute_carTotalParity_carPairHamiltonian (isCARFamily_posMomentumFermion m hm) γ g
      (posMomentum m j) (Sum.inl j) (Sum.inr j)

/-- `negSpinParityProj (2 * m)` commutes with
`negFermionHamiltonian m γ g (negMomentumFermion m)`. -/
theorem commute_negSpinParityProj_negFermionHamiltonian (m : ℕ) [NeZero m] (γ g : ℝ) :
    Commute (negSpinParityProj (2 * m)) (negFermionHamiltonian m γ g (negMomentumFermion m)) := by
  have hm : 0 < m := NeZero.pos m
  rw [negSpinParityProj_def]
  refine ((Commute.one_left _).sub_left ?_).smul_left _
  rw [← carTotalParity_negMomentumFermion m hm, negFermionHamiltonian_def]
  have hc := isCARFamily_negMomentumFermion m hm
  have hs := Commute.sum_right Finset.univ _ _ fun j _ ↦
    commute_carTotalParity_carPairHamiltonian hc γ g (negMomentum m j)
      (Sum.inl (Sum.inl j)) (Sum.inl (Sum.inr j))
  exact (hs.add_right
    (commute_carTotalParity_carBoundaryHamiltonian hc (g - 1) (Sum.inr false))).add_right
    (commute_carTotalParity_carBoundaryHamiltonian hc (g + 1) (Sum.inr true))

end ParityProjectedHamiltonian

/-! ### 3. Section 2 Momentum-Space Literal Pairing Erratum -/

section LiteralMomentumErratum

/-- Literal momentum-space pairing interaction from Section 2 (``, lines 148
and 180) with printed annihilation order $c_k c_{-k}$ rather than $(c_k^\dagger c_{-k}^\dagger)
^\dagger = c_{-k} c_k$. -/
def literalMomentumPairing {n : Type*} [Fintype n] (γ k : ℝ) (ck cmk : Matrix n n ℂ) :
    Matrix n n ℂ :=
  ((2 * (γ * Real.sin k) : ℝ) : ℂ) • (ckᴴ * cmkᴴ + ck * cmk)

/-- Definitional expansion of `literalMomentumPairing`. -/
theorem literalMomentumPairing_def {n : Type*} [Fintype n] (γ k : ℝ) (ck cmk : Matrix n n ℂ) :
    literalMomentumPairing γ k ck cmk =
      ((2 * (γ * Real.sin k) : ℝ) : ℂ) • (ckᴴ * cmkᴴ + ck * cmk) := by rfl

/-- Literal positive-parity momentum Hamiltonian using `literalMomentumPairing` instead of the
Hermitian pairing in `carPairHamiltonian`. -/
def posFermionHamiltonianLiteral (m : ℕ) {n : Type*} [Fintype n] (γ g : ℝ)
    (c : FullPosMomentumIdx m → Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ j : Fin m,
    (((2 * (g - Real.cos (posMomentum m j)) : ℝ) : ℂ) •
        ((c (Sum.inl j))ᴴ * c (Sum.inl j) - c (Sum.inr j) * (c (Sum.inr j))ᴴ) +
      literalMomentumPairing γ (posMomentum m j) (c (Sum.inl j)) (c (Sum.inr j)))

/-- Definitional expansion of `posFermionHamiltonianLiteral`. -/
theorem posFermionHamiltonianLiteral_def (m : ℕ) {n : Type*} [Fintype n]
    (γ g : ℝ) (c : FullPosMomentumIdx m → Matrix n n ℂ) :
    posFermionHamiltonianLiteral m γ g c =
      ∑ j : Fin m,
        (((2 * (g - Real.cos (posMomentum m j)) : ℝ) : ℂ) •
            ((c (Sum.inl j))ᴴ * c (Sum.inl j) - c (Sum.inr j) * (c (Sum.inr j))ᴴ) +
          literalMomentumPairing γ (posMomentum m j) (c (Sum.inl j)) (c (Sum.inr j))) := by rfl

/-- Whenever $\gamma \sin k \neq 0$, `literalMomentumPairing γ k ck cmk` fails to be Hermitian
for any two-mode CAR pair `(ck, cmk)` on a nonempty index space `n`. -/
theorem not_isHermitian_literalMomentumPairing {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {γ k : ℝ} (hγk : γ * Real.sin k ≠ 0) {ck cmk : Matrix n n ℂ}
    (hc : IsCARFamily (fun b : Fin 2 ↦ if b = 0 then ck else cmk)) :
    ¬ (literalMomentumPairing γ k ck cmk).IsHermitian := by
  intro hHerm
  obtain ⟨Ω, hunit, hvac⟩ := hc.exists_unit_vacuum_of_nonempty
  have hck0 : ck *ᵥ Ω = 0 := by simpa using hvac 0
  have hcmk0 : cmk *ᵥ Ω = 0 := by simpa using hvac 1
  have hanti : cmk * ck = -(ck * cmk) := by simpa using hc.mul_eq_neg_mul 1 0
  have hanti' : cmkᴴ * ckᴴ = -(ckᴴ * cmkᴴ) := by simpa using hc.conjTranspose_mul_eq_neg 1 0
  have hdiff : literalMomentumPairing γ k ck cmk - (literalMomentumPairing γ k ck cmk)ᴴ =
      ((4 * (γ * Real.sin k) : ℝ) : ℂ) • (ckᴴ * cmkᴴ + ck * cmk) := by
    rw [literalMomentumPairing_def, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose, hanti, hanti', ← smul_sub]
    have hsub : (ckᴴ * cmkᴴ + ck * cmk) - (-(ck * cmk) + -(ckᴴ * cmkᴴ)) =
        (2 : ℂ) • (ckᴴ * cmkᴴ + ck * cmk) := by
      rw [two_smul]; abel
    rw [hsub, smul_smul]
    congr 1; push_cast; ring
  have hdiff0 : literalMomentumPairing γ k ck cmk - (literalMomentumPairing γ k ck cmk)ᴴ = 0 := by
    rw [hHerm.eq, sub_self]
  have hmulVec0 :
      (((4 * (γ * Real.sin k) : ℝ) : ℂ) • (ckᴴ * cmkᴴ + ck * cmk)) *ᵥ
        (cmkᴴ *ᵥ (ckᴴ *ᵥ Ω)) = 0 := by
    rw [← hdiff, hdiff0, Matrix.zero_mulVec]
  have hcross : cmk *ᵥ (ckᴴ *ᵥ Ω) = 0 := by
    have h10 : cmk * ckᴴ = -(ckᴴ * cmk) := by
      simpa using hc.mul_conjTranspose_of_ne (by decide : (1 : Fin 2) ≠ 0)
    rw [Matrix.mulVec_mulVec, h10, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hcmk0,
      Matrix.mulVec_zero, neg_zero]
  have hstep1 : cmk *ᵥ (cmkᴴ *ᵥ (ckᴴ *ᵥ Ω)) = ckᴴ *ᵥ Ω := by
    have h11 : cmk * cmkᴴ = 1 - cmkᴴ * cmk := by
      simpa using hc.mul_conjTranspose_eq_one_sub 1
    rw [Matrix.mulVec_mulVec, h11, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      hcross, Matrix.mulVec_zero, sub_zero]
  have hstep2 : (ck * cmk) *ᵥ (cmkᴴ *ᵥ (ckᴴ *ᵥ Ω)) = Ω := by
    have h00 : ck * ckᴴ = 1 - ckᴴ * ck := by
      simpa using hc.mul_conjTranspose_eq_one_sub 0
    rw [← Matrix.mulVec_mulVec, hstep1, Matrix.mulVec_mulVec, h00, Matrix.sub_mulVec,
      Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hck0, Matrix.mulVec_zero, sub_zero]
  have hstep3 : (ckᴴ * cmkᴴ) *ᵥ (cmkᴴ *ᵥ (ckᴴ *ᵥ Ω)) = 0 := by
    have hnil : cmkᴴ * cmkᴴ = 0 := by
      simpa using hc.conjTranspose_mul_conjTranspose_self 1
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (cmkᴴ), hnil, Matrix.zero_mulVec,
      Matrix.mulVec_zero]
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, hstep3, hstep2, zero_add] at hmulVec0
  have hdot := congrArg (fun v : n → ℂ ↦ star Ω ⬝ᵥ v) hmulVec0
  rw [dotProduct_smul, hunit, dotProduct_zero, smul_eq_mul, mul_one] at hdot
  have hre : (4 * (γ * Real.sin k) : ℝ) = 0 := by exact_mod_cast hdot
  exact hγk (by linarith)

/-- At $m = 1, \gamma = 1, g = 0$, Section 2's literal momentum-space Hamiltonian
`posFermionHamiltonianLiteral 1 1 0 (posMomentumFermion 1)` fails to be Hermitian and therefore
differs from `posFermionHamiltonian 1 1 0 (posMomentumFermion 1)`. -/
theorem not_isHermitian_posFermionHamiltonianLiteral :
    ¬ (posFermionHamiltonianLiteral 1 1 0 (posMomentumFermion 1)).IsHermitian := by
  have hk : posMomentum 1 0 = Real.pi / 2 := by
    simp [posMomentum_def]
  have heq : posFermionHamiltonianLiteral 1 1 0 (posMomentumFermion 1) =
      literalMomentumPairing 1 (Real.pi / 2) (posMomentumFermion 1 (Sum.inl 0))
        (posMomentumFermion 1 (Sum.inr 0)) := by
    rw [posFermionHamiltonianLiteral_def, Fin.sum_univ_one]
    simp [hk]
  rw [heq]
  exact not_isHermitian_literalMomentumPairing (by simp [Real.sin_pi_div_two])
    ((isCARFamily_posMomentumFermion 1 one_pos).pair_of_ne Sum.inl_ne_inr)

/-- Concrete discrepancy between `posFermionHamiltonianLiteral` and `posFermionHamiltonian` at
$m = 1, \gamma = 1, g = 0$. -/
theorem posFermionHamiltonianLiteral_ne_posFermionHamiltonian :
    posFermionHamiltonianLiteral 1 1 0 (posMomentumFermion 1) ≠
      posFermionHamiltonian 1 1 0 (posMomentumFermion 1) := by
  intro heq
  apply not_isHermitian_posFermionHamiltonianLiteral
  rw [heq, posFermionHamiltonian_def, Fin.sum_univ_one]
  exact isHermitian_carPairHamiltonian 1 0 (posMomentum 1 0)
    (posMomentumFermion 1 (Sum.inl 0)) (posMomentumFermion 1 (Sum.inr 0))

end LiteralMomentumErratum

end Papers.arxiv_2105_05055
