module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. Beachy, Mauricio Medina-Bárcenas,
   "The nilpotency of the prime radical of a Goldie module", arXiv:2109.14043,
   https://arxiv.org/abs/2109.14043. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_14043.Defs

import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Papers.arxiv_2109_14043.DccCounterRing

/-!
# Counterexamples to Unamended Lemma 4.8 DCC and Corollary 4.11 Right Half (`arxiv-2109.14043`)

Using `DccVec` and `DccRing` from `Papers.arxiv_2109_14043.DccCounterRing`, this module proves
under standard Lean axioms that the `M^(Λ)`-projectivity hypothesis is genuinely necessary for the
DCC conclusions of both Lemma 4.8 and the right half of Corollary 4.11 in John A. Beachy and
Mauricio Medina-Bárcenas, *"The nilpotency of the prime radical of a Goldie module"*
(`arXiv:2109.14043v2`):

- `counterexample_lemma_4_8_dcc`: There exists a ring `R` and left `R`-module `M` satisfying
  `HasAnnihilatorACC R M` for which `{rightAnnSubmodule N | N ≤ M}` does not satisfy DCC.
- `counterexample_cor_4_11_right`: There exists a ring `R`, left `R`-module `M` satisfying
  `HasAnnihilatorACC R M`, and fully invariant submodule `N ≤ M` (here `N = ⊤`) for which
  `{relRightAnn N K | K ≤ N}` does not satisfy DCC.
-/

public section

namespace Papers.arxiv_2109_14043

/-! ### Part 1: Endomorphism Ring of `DccVec` and `HasAnnihilatorACC DccRing DccVec` -/

private lemma dcc_smul_rat (f : Module.End DccRing DccVec) (r : ℚ) (m : DccVec) :
    f (r • m) = r • f m := by
  have h1 : rOf { d0 := r, lw := r, lv := r } • m = r • m := by
    apply DccVec.ext <;> simp
  have h2 : rOf { d0 := r, lw := r, lv := r } • f m = r • f m := by
    apply DccVec.ext <;> simp
  rw [← h1, map_smul, h2]

private lemma dcc_comm (f : Module.End DccRing DccVec) (p : DccParam) (m : DccVec) :
    f (evalParam p m) = evalParam p (f m) := by
  simpa [rOf_smul] using f.map_smul (rOf p) m

private lemma dccVec_decomp_top (m : DccVec) :
    m = m.top0 • DccVec.topBasis0 + m.top1 • DccVec.topBasis1 + m.top2 • DccVec.topBasis2 +
      m.u0 • DccVec.uBasis0 + m.u1 • DccVec.uBasis1 + m.u2 • DccVec.uBasis2 +
      ⟨0, 0, 0, 0, 0, 0, m.v, 0, 0, 0⟩ + ⟨0, 0, 0, 0, 0, 0, 0, m.w, 0, 0⟩ +
      ⟨0, 0, 0, 0, 0, 0, 0, 0, m.g, 0⟩ + ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, m.h⟩ := by
  apply DccVec.ext <;> simp

private lemma dcc_end_eq (f : Module.End DccRing DccVec) :
    ∃ (lam c d : ℚ), ∀ m : DccVec,
      f m = lam • m + c • DccVec.opX m + d • DccVec.opY m := by
  let pProj : DccParam := { lv := 1 }
  let pTop : DccParam := { d0 := 1, lw := 1 }
  let pqv (k : ℕ) : DccParam := { qv := Finsupp.single k 1 }
  let pqw (ik : ℕ × ℕ) : DccParam := { qw := Finsupp.single ik 1 }
  let pqg (ik : ℕ × ℕ) : DccParam := { qg := Finsupp.single ik 1 }
  let pqh (ik : ℕ × ℕ) : DccParam := { qh := Finsupp.single ik 1 }
  let pC00 : DccParam := { c00 := 1 }
  let pC01 : DccParam := { c01 := 1 }
  let pC02 : DccParam := { c02 := 1 }
  let pC10 : DccParam := { c10 := 1 }
  let pC20 : DccParam := { c20 := 1 }
  let pA1 : DccParam := { d0 := 1 }
  let pA2 : DccParam := { d1 := 1 }
  let pA3 : DccParam := { d2 := 1 }
  let lam : ℚ := (f DccVec.uBasis0).u0
  let c : ℚ := (f DccVec.topBasis0).u0
  let d : ℚ := (f DccVec.topBasis1).u0
  refine ⟨lam, c, d, fun m ↦ ?_⟩
  have hProj_vw : ∀ x : DccVec, evalParam pProj x = 0 →
      x.v = 0 ∧ x.w = 0 := by
    intro x hx
    exact ⟨by simpa [pProj] using congrArg DccVec.v hx,
      by simpa [pProj] using congrArg DccVec.w hx⟩
  have hTop_only : ∀ x : DccVec, evalParam pTop x = 0 →
      x.top0 = 0 ∧ x.top1 = 0 ∧ x.top2 = 0 ∧
      x.u0 = 0 ∧ x.u1 = 0 ∧ x.u2 = 0 ∧ x.g = 0 ∧ x.h = 0 := by
    intro x hx
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [pTop] using congrArg DccVec.top0 hx
    · simpa [pTop] using congrArg DccVec.top1 hx
    · simpa [pTop] using congrArg DccVec.top2 hx
    · simpa [pTop] using congrArg DccVec.u0 hx
    · simpa [pTop] using congrArg DccVec.u1 hx
    · simpa [pTop] using congrArg DccVec.u2 hx
    · simpa [pTop] using congrArg DccVec.g hx
    · simpa [pTop] using congrArg DccVec.h hx
  have hf_u0_top : (f DccVec.uBasis0).top0 = 0 ∧ (f DccVec.uBasis0).top1 = 0 ∧
      (f DccVec.uBasis0).top2 = 0 := by
    have h0 := dcc_comm f pC00 DccVec.uBasis0
    have h1 := dcc_comm f pC01 DccVec.uBasis0
    have h2 := dcc_comm f pC02 DccVec.uBasis0
    have z0 : evalParam pC00 DccVec.uBasis0 = 0 := by
      apply DccVec.ext <;> simp [pC00]
    have z1 : evalParam pC01 DccVec.uBasis0 = 0 := by
      apply DccVec.ext <;> simp [pC01]
    have z2 : evalParam pC02 DccVec.uBasis0 = 0 := by
      apply DccVec.ext <;> simp [pC02]
    rw [z0, map_zero] at h0
    rw [z1, map_zero] at h1
    rw [z2, map_zero] at h2
    refine ⟨?_, ?_, ?_⟩
    · simpa [pC00] using congrArg DccVec.u0 h0.symm
    · simpa [pC01] using congrArg DccVec.u0 h1.symm
    · simpa [pC02] using congrArg DccVec.u0 h2.symm
  have hf_u0 : f DccVec.uBasis0 = lam • DccVec.uBasis0 := by
    have hp : evalParam pProj (f DccVec.uBasis0) = 0 := by
      rw [← dcc_comm]
      have z : evalParam pProj DccVec.uBasis0 = 0 := by
        apply DccVec.ext <;> simp [pProj]
      rw [z, map_zero]
    have hvw := hProj_vw _ hp
    have hA1 : evalParam pA1 (f DccVec.uBasis0) = f DccVec.uBasis0 := by
      rw [← dcc_comm]
      have z : evalParam pA1 DccVec.uBasis0 = DccVec.uBasis0 := by
        apply DccVec.ext <;> simp [pA1]
      rw [z]
    have hu1 : (f DccVec.uBasis0).u1 = 0 := by
      simpa [pA1] using (congrArg DccVec.u1 hA1).symm
    have hu2 : (f DccVec.uBasis0).u2 = 0 := by
      simpa [pA1] using (congrArg DccVec.u2 hA1).symm
    have hqg_eq : ∀ ik, (f DccVec.uBasis0).g ik = 0 := fun ik ↦ by
      have hg := dcc_comm f (pqg ik) DccVec.uBasis0
      have z : evalParam (pqg ik) DccVec.uBasis0 = 0 := by
        apply DccVec.ext <;> simp [pqg]
      rw [z, map_zero] at hg
      simpa [pqg] using congrArg DccVec.u0 hg.symm
    have hqh_eq : ∀ ik, (f DccVec.uBasis0).h ik = 0 := fun ik ↦ by
      have hh := dcc_comm f (pqh ik) DccVec.uBasis0
      have z : evalParam (pqh ik) DccVec.uBasis0 = 0 := by
        apply DccVec.ext <;> simp [pqh]
      rw [z, map_zero] at hh
      simpa [pqh] using congrArg DccVec.u0 hh.symm
    have hqg : (f DccVec.uBasis0).g = 0 := by ext ik; exact hqg_eq ik
    have hqh : (f DccVec.uBasis0).h = 0 := by ext ik; exact hqh_eq ik
    apply DccVec.ext <;> simp [hf_u0_top.1, hf_u0_top.2.1, hf_u0_top.2.2,
      hu1, hu2, hvw.1, hvw.2, lam, hqg, hqh]
  have hf_top0 : f DccVec.topBasis0 = lam • DccVec.topBasis0 + c • DccVec.uBasis0 := by
    have hp : evalParam pProj (f DccVec.topBasis0) = 0 := by
      rw [← dcc_comm]
      have z : evalParam pProj DccVec.topBasis0 = 0 := by
        apply DccVec.ext <;> simp [pProj]
      rw [z, map_zero]
    have hvw := hProj_vw _ hp
    have hqg_eq : ∀ ik, (f DccVec.topBasis0).g ik = 0 := fun ik ↦ by
      have hg := dcc_comm f (pqg ik) DccVec.topBasis0
      have z : evalParam (pqg ik) DccVec.topBasis0 = 0 := by
        apply DccVec.ext <;> simp [pqg]
      rw [z, map_zero] at hg
      simpa [pqg] using congrArg DccVec.u0 hg.symm
    have hqh_eq : ∀ ik, (f DccVec.topBasis0).h ik = 0 := fun ik ↦ by
      have hh := dcc_comm f (pqh ik) DccVec.topBasis0
      have z : evalParam (pqh ik) DccVec.topBasis0 = 0 := by
        apply DccVec.ext <;> simp [pqh]
      rw [z, map_zero] at hh
      simpa [pqh] using congrArg DccVec.u0 hh.symm
    have hA1 : evalParam pA1 (f DccVec.topBasis0) = f DccVec.topBasis0 := by
      rw [← dcc_comm]
      have z : evalParam pA1 DccVec.topBasis0 = DccVec.topBasis0 := by
        apply DccVec.ext <;> simp [pA1]
      rw [z]
    have ht2 : (f DccVec.topBasis0).top2 = 0 := by
      simpa [pA1] using (congrArg DccVec.top2 hA1).symm
    have hu1 : (f DccVec.topBasis0).u1 = 0 := by
      simpa [pA1] using (congrArg DccVec.u1 hA1).symm
    have hu2 : (f DccVec.topBasis0).u2 = 0 := by
      simpa [pA1] using (congrArg DccVec.u2 hA1).symm
    have ht0 : (f DccVec.topBasis0).top0 = lam := by
      have h0 := dcc_comm f pC00 DccVec.topBasis0
      have z : evalParam pC00 DccVec.topBasis0 = DccVec.uBasis0 := by
        apply DccVec.ext <;> simp [pC00]
      rw [z, hf_u0] at h0
      simpa [pC00] using congrArg DccVec.u0 h0.symm
    have ht1 : (f DccVec.topBasis0).top1 = 0 := by
      have h1 := dcc_comm f pC01 DccVec.topBasis0
      have z : evalParam pC01 DccVec.topBasis0 = 0 := by
        apply DccVec.ext <;> simp [pC01]
      rw [z, map_zero] at h1
      simpa [pC01] using congrArg DccVec.u0 h1.symm
    have hqg : (f DccVec.topBasis0).g = 0 := by ext ik; exact hqg_eq ik
    have hqh : (f DccVec.topBasis0).h = 0 := by ext ik; exact hqh_eq ik
    apply DccVec.ext <;> simp [ht0, ht1, ht2, hu1, hu2, hvw.1, hvw.2, c, hqg, hqh]
  have hf_top1 : f DccVec.topBasis1 = lam • DccVec.topBasis1 + d • DccVec.uBasis0 := by
    have hp : evalParam pProj (f DccVec.topBasis1) = 0 := by
      rw [← dcc_comm]
      have z : evalParam pProj DccVec.topBasis1 = 0 := by
        apply DccVec.ext <;> simp [pProj]
      rw [z, map_zero]
    have hvw := hProj_vw _ hp
    have hqg_eq : ∀ ik, (f DccVec.topBasis1).g ik = 0 := fun ik ↦ by
      have hg := dcc_comm f (pqg ik) DccVec.topBasis1
      have z : evalParam (pqg ik) DccVec.topBasis1 = 0 := by
        apply DccVec.ext <;> simp [pqg]
      rw [z, map_zero] at hg
      simpa [pqg] using congrArg DccVec.u0 hg.symm
    have hqh_eq : ∀ ik, (f DccVec.topBasis1).h ik = 0 := fun ik ↦ by
      have hh := dcc_comm f (pqh ik) DccVec.topBasis1
      have z : evalParam (pqh ik) DccVec.topBasis1 = 0 := by
        apply DccVec.ext <;> simp [pqh]
      rw [z, map_zero] at hh
      simpa [pqh] using congrArg DccVec.u0 hh.symm
    have hA1 : evalParam pA1 (f DccVec.topBasis1) = f DccVec.topBasis1 := by
      rw [← dcc_comm]
      have z : evalParam pA1 DccVec.topBasis1 = DccVec.topBasis1 := by
        apply DccVec.ext <;> simp [pA1]
      rw [z]
    have ht2 : (f DccVec.topBasis1).top2 = 0 := by
      simpa [pA1] using (congrArg DccVec.top2 hA1).symm
    have hu1 : (f DccVec.topBasis1).u1 = 0 := by
      simpa [pA1] using (congrArg DccVec.u1 hA1).symm
    have hu2 : (f DccVec.topBasis1).u2 = 0 := by
      simpa [pA1] using (congrArg DccVec.u2 hA1).symm
    have ht0 : (f DccVec.topBasis1).top0 = 0 := by
      have h0 := dcc_comm f pC00 DccVec.topBasis1
      have z : evalParam pC00 DccVec.topBasis1 = 0 := by
        apply DccVec.ext <;> simp [pC00]
      rw [z, map_zero] at h0
      simpa [pC00] using congrArg DccVec.u0 h0.symm
    have ht1 : (f DccVec.topBasis1).top1 = lam := by
      have h1 := dcc_comm f pC01 DccVec.topBasis1
      have z : evalParam pC01 DccVec.topBasis1 = DccVec.uBasis0 := by
        apply DccVec.ext <;> simp [pC01]
      rw [z, hf_u0] at h1
      simpa [pC01] using congrArg DccVec.u0 h1.symm
    have hqg : (f DccVec.topBasis1).g = 0 := by ext ik; exact hqg_eq ik
    have hqh : (f DccVec.topBasis1).h = 0 := by ext ik; exact hqh_eq ik
    apply DccVec.ext <;> simp [ht0, ht1, ht2, hu1, hu2, hvw.1, hvw.2, d, hqg, hqh]
  have hf_u1 : f DccVec.uBasis1 = lam • DccVec.uBasis1 := by
    have h := dcc_comm f pC10 DccVec.topBasis0
    have z : evalParam pC10 DccVec.topBasis0 = DccVec.uBasis1 := by
      apply DccVec.ext <;> simp [pC10]
    rw [z, hf_top0] at h
    have hz : evalParam pC10 (lam • DccVec.topBasis0 + c • DccVec.uBasis0) =
        lam • DccVec.uBasis1 := by
      apply DccVec.ext <;> simp [pC10]
    rw [h, hz]
  have hf_u2 : f DccVec.uBasis2 = lam • DccVec.uBasis2 := by
    have h := dcc_comm f pC20 DccVec.topBasis0
    have z : evalParam pC20 DccVec.topBasis0 = DccVec.uBasis2 := by
      apply DccVec.ext <;> simp [pC20]
    rw [z, hf_top0] at h
    have hz : evalParam pC20 (lam • DccVec.topBasis0 + c • DccVec.uBasis0) =
        lam • DccVec.uBasis2 := by
      apply DccVec.ext <;> simp [pC20]
    rw [h, hz]
  have hf_top2 : f DccVec.topBasis2 =
      lam • DccVec.topBasis2 + c • DccVec.uBasis1 + d • DccVec.uBasis2 := by
    have hp : evalParam pProj (f DccVec.topBasis2) = 0 := by
      rw [← dcc_comm]
      have z : evalParam pProj DccVec.topBasis2 = 0 := by
        apply DccVec.ext <;> simp [pProj]
      rw [z, map_zero]
    have hvw := hProj_vw _ hp
    have hqg_eq : ∀ ik, (f DccVec.topBasis2).g ik = 0 := fun ik ↦ by
      have hg := dcc_comm f (pqg ik) DccVec.topBasis2
      have z : evalParam (pqg ik) DccVec.topBasis2 = 0 := by
        apply DccVec.ext <;> simp [pqg]
      rw [z, map_zero] at hg
      simpa [pqg] using congrArg DccVec.u0 hg.symm
    have hqh_eq : ∀ ik, (f DccVec.topBasis2).h ik = 0 := fun ik ↦ by
      have hh := dcc_comm f (pqh ik) DccVec.topBasis2
      have z : evalParam (pqh ik) DccVec.topBasis2 = 0 := by
        apply DccVec.ext <;> simp [pqh]
      rw [z, map_zero] at hh
      simpa [pqh] using congrArg DccVec.u0 hh.symm
    have ht0 : (f DccVec.topBasis2).top0 = 0 := by
      have h0 := dcc_comm f pC00 DccVec.topBasis2
      have z : evalParam pC00 DccVec.topBasis2 = 0 := by
        apply DccVec.ext <;> simp [pC00]
      rw [z, map_zero] at h0
      simpa [pC00] using congrArg DccVec.u0 h0.symm
    have ht1 : (f DccVec.topBasis2).top1 = 0 := by
      have h1 := dcc_comm f pC01 DccVec.topBasis2
      have z : evalParam pC01 DccVec.topBasis2 = 0 := by
        apply DccVec.ext <;> simp [pC01]
      rw [z, map_zero] at h1
      simpa [pC01] using congrArg DccVec.u0 h1.symm
    have ht2 : (f DccVec.topBasis2).top2 = lam := by
      have h2 := dcc_comm f pC02 DccVec.topBasis2
      have z : evalParam pC02 DccVec.topBasis2 = DccVec.uBasis0 := by
        apply DccVec.ext <;> simp [pC02]
      rw [z, hf_u0] at h2
      simpa [pC02] using congrArg DccVec.u0 h2.symm
    have hu0 : (f DccVec.topBasis2).u0 = 0 := by
      have h0 := dcc_comm f pA1 DccVec.topBasis2
      have z : evalParam pA1 DccVec.topBasis2 = 0 := by
        apply DccVec.ext <;> simp [pA1]
      rw [z, map_zero] at h0
      simpa [pA1] using congrArg DccVec.u0 h0.symm
    have hu1 : (f DccVec.topBasis2).u1 = c := by
      have h1 := dcc_comm f pA2 DccVec.topBasis2
      have z : evalParam pA2 DccVec.topBasis2 = DccVec.topBasis0 := by
        apply DccVec.ext <;> simp [pA2]
      rw [z, hf_top0] at h1
      simpa [pA2, c] using congrArg DccVec.u0 h1.symm
    have hu2 : (f DccVec.topBasis2).u2 = d := by
      have h2 := dcc_comm f pA3 DccVec.topBasis2
      have z : evalParam pA3 DccVec.topBasis2 = DccVec.topBasis1 := by
        apply DccVec.ext <;> simp [pA3]
      rw [z, hf_top1] at h2
      simpa [pA3, d] using congrArg DccVec.u0 h2.symm
    have hqg : (f DccVec.topBasis2).g = 0 := by ext ik; exact hqg_eq ik
    have hqh : (f DccVec.topBasis2).h = 0 := by ext ik; exact hqh_eq ik
    apply DccVec.ext <;> simp [ht0, ht1, ht2, hu0, hu1, hu2, hvw.1, hvw.2, hqg, hqh]
  have hf_vPart : ∀ vv : ℕ →₀ ℚ,
      let x : DccVec := ⟨0, 0, 0, 0, 0, 0, vv, 0, 0, 0⟩
      f x = lam • x := by
    intro vv
    let x : DccVec := ⟨0, 0, 0, 0, 0, 0, vv, 0, 0, 0⟩
    have hp : evalParam pTop (f x) = 0 := by
      rw [← dcc_comm]
      have z : evalParam pTop x = 0 := by apply DccVec.ext <;> simp [pTop, x]
      rw [z, map_zero]
    have hto := hTop_only _ hp
    have hw0 : (f x).w = 0 := by
      ext ik
      have hw := dcc_comm f (pqw ik) x
      have z : evalParam (pqw ik) x = 0 := by apply DccVec.ext <;> simp [pqw, x]
      rw [z, map_zero] at hw
      simpa [pqw] using congrArg DccVec.u0 hw.symm
    have hv_eq : ∀ k, (f x).v k = lam * vv k := fun k ↦ by
      have hv := dcc_comm f (pqv k) x
      have z : evalParam (pqv k) x = vv k • DccVec.uBasis0 := by
        apply DccVec.ext <;> simp [pqv, x]
      rw [z, dcc_smul_rat, hf_u0] at hv
      have hu0 := congrArg DccVec.u0 hv
      simpa [pqv, mul_comm] using hu0.symm
    have hv : (f x).v = lam • vv := by ext k; simpa using hv_eq k
    apply DccVec.ext <;> simp [x, hto, hw0, hv]
  have hf_wPart : ∀ ww : (ℕ × ℕ) →₀ ℚ,
      let x : DccVec := ⟨0, 0, 0, 0, 0, 0, 0, ww, 0, 0⟩
      f x = lam • x := by
    intro ww
    let x : DccVec := ⟨0, 0, 0, 0, 0, 0, 0, ww, 0, 0⟩
    have hp : evalParam pTop (f x) = 0 := by
      rw [← dcc_comm]
      have z : evalParam pTop x = 0 := by apply DccVec.ext <;> simp [pTop, x]
      rw [z, map_zero]
    have hto := hTop_only _ hp
    have hv0 : (f x).v = 0 := by
      ext k
      have hv := dcc_comm f (pqv k) x
      have z : evalParam (pqv k) x = 0 := by apply DccVec.ext <;> simp [pqv, x]
      rw [z, map_zero] at hv
      simpa [pqv] using congrArg DccVec.u0 hv.symm
    have hw_eq : ∀ ik, (f x).w ik = lam * ww ik := fun ik ↦ by
      have hw := dcc_comm f (pqw ik) x
      have z : evalParam (pqw ik) x = ww ik • DccVec.uBasis0 := by
        apply DccVec.ext <;> simp [pqw, x]
      rw [z, dcc_smul_rat, hf_u0] at hw
      have hu0 := congrArg DccVec.u0 hw
      simpa [pqw, mul_comm] using hu0.symm
    have hw : (f x).w = lam • ww := by ext ik; simpa using hw_eq ik
    apply DccVec.ext <;> simp [x, hto, hv0, hw]
  have hf_gPart : ∀ gg : (ℕ × ℕ) →₀ ℚ,
      let x : DccVec := ⟨0, 0, 0, 0, 0, 0, 0, 0, gg, 0⟩
      f x = lam • x := by
    intro gg
    let x : DccVec := ⟨0, 0, 0, 0, 0, 0, 0, 0, gg, 0⟩
    have hp : evalParam pProj (f x) = 0 := by
      rw [← dcc_comm]
      have z : evalParam pProj x = 0 := by apply DccVec.ext <;> simp [pProj, x]
      rw [z, map_zero]
    have hvw := hProj_vw _ hp
    have hC0 : (f x).top0 = 0 := by
      have h0 := dcc_comm f pC00 x
      have z : evalParam pC00 x = 0 := by apply DccVec.ext <;> simp [pC00, x]
      rw [z, map_zero] at h0
      simpa [pC00] using congrArg DccVec.u0 h0.symm
    have hC1 : (f x).top1 = 0 := by
      have h1 := dcc_comm f pC01 x
      have z : evalParam pC01 x = 0 := by apply DccVec.ext <;> simp [pC01, x]
      rw [z, map_zero] at h1
      simpa [pC01] using congrArg DccVec.u0 h1.symm
    have hC2 : (f x).top2 = 0 := by
      have h2 := dcc_comm f pC02 x
      have z : evalParam pC02 x = 0 := by apply DccVec.ext <;> simp [pC02, x]
      rw [z, map_zero] at h2
      simpa [pC02] using congrArg DccVec.u0 h2.symm
    have hu0 : (f x).u0 = 0 := by
      have h0 := dcc_comm f pA1 x
      have z : evalParam pA1 x = 0 := by apply DccVec.ext <;> simp [pA1, x]
      rw [z, map_zero] at h0
      simpa [pA1] using congrArg DccVec.u0 h0.symm
    have hu1 : (f x).u1 = 0 := by
      have h1 := dcc_comm f pA2 x
      have z : evalParam pA2 x = 0 := by apply DccVec.ext <;> simp [pA2, x]
      rw [z, map_zero] at h1
      simpa [pA2] using congrArg DccVec.u0 h1.symm
    have hu2 : (f x).u2 = 0 := by
      have h2 := dcc_comm f pA3 x
      have z : evalParam pA3 x = 0 := by apply DccVec.ext <;> simp [pA3, x]
      rw [z, map_zero] at h2
      simpa [pA3] using congrArg DccVec.u0 h2.symm
    have hh0 : (f x).h = 0 := by
      ext ik
      have hh := dcc_comm f (pqh ik) x
      have z : evalParam (pqh ik) x = 0 := by apply DccVec.ext <;> simp [pqh, x]
      rw [z, map_zero] at hh
      simpa [pqh] using congrArg DccVec.u0 hh.symm
    have hg_eq : ∀ ik, (f x).g ik = lam * gg ik := fun ik ↦ by
      have hg := dcc_comm f (pqg ik) x
      have z : evalParam (pqg ik) x = gg ik • DccVec.uBasis0 := by
        apply DccVec.ext <;> simp [pqg, x]
      rw [z, dcc_smul_rat, hf_u0] at hg
      have hu := congrArg DccVec.u0 hg
      simpa [pqg, mul_comm] using hu.symm
    have hg : (f x).g = lam • gg := by ext ik; simpa using hg_eq ik
    apply DccVec.ext <;> simp [x, hC0, hC1, hC2, hu0, hu1, hu2, hvw.1, hvw.2, hh0, hg]
  have hf_hPart : ∀ hh : (ℕ × ℕ) →₀ ℚ,
      let x : DccVec := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, hh⟩
      f x = lam • x := by
    intro hh
    let x : DccVec := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, hh⟩
    have hp : evalParam pProj (f x) = 0 := by
      rw [← dcc_comm]
      have z : evalParam pProj x = 0 := by apply DccVec.ext <;> simp [pProj, x]
      rw [z, map_zero]
    have hvw := hProj_vw _ hp
    have hC0 : (f x).top0 = 0 := by
      have h0 := dcc_comm f pC00 x
      have z : evalParam pC00 x = 0 := by apply DccVec.ext <;> simp [pC00, x]
      rw [z, map_zero] at h0
      simpa [pC00] using congrArg DccVec.u0 h0.symm
    have hC1 : (f x).top1 = 0 := by
      have h1 := dcc_comm f pC01 x
      have z : evalParam pC01 x = 0 := by apply DccVec.ext <;> simp [pC01, x]
      rw [z, map_zero] at h1
      simpa [pC01] using congrArg DccVec.u0 h1.symm
    have hC2 : (f x).top2 = 0 := by
      have h2 := dcc_comm f pC02 x
      have z : evalParam pC02 x = 0 := by apply DccVec.ext <;> simp [pC02, x]
      rw [z, map_zero] at h2
      simpa [pC02] using congrArg DccVec.u0 h2.symm
    have hu0 : (f x).u0 = 0 := by
      have h0 := dcc_comm f pA1 x
      have z : evalParam pA1 x = 0 := by apply DccVec.ext <;> simp [pA1, x]
      rw [z, map_zero] at h0
      simpa [pA1] using congrArg DccVec.u0 h0.symm
    have hu1 : (f x).u1 = 0 := by
      have h1 := dcc_comm f pA2 x
      have z : evalParam pA2 x = 0 := by apply DccVec.ext <;> simp [pA2, x]
      rw [z, map_zero] at h1
      simpa [pA2] using congrArg DccVec.u0 h1.symm
    have hu2 : (f x).u2 = 0 := by
      have h2 := dcc_comm f pA3 x
      have z : evalParam pA3 x = 0 := by apply DccVec.ext <;> simp [pA3, x]
      rw [z, map_zero] at h2
      simpa [pA3] using congrArg DccVec.u0 h2.symm
    have hg0 : (f x).g = 0 := by
      ext ik
      have hg := dcc_comm f (pqg ik) x
      have z : evalParam (pqg ik) x = 0 := by apply DccVec.ext <;> simp [pqg, x]
      rw [z, map_zero] at hg
      simpa [pqg] using congrArg DccVec.u0 hg.symm
    have hh_eq : ∀ ik, (f x).h ik = lam * hh ik := fun ik ↦ by
      have hhh := dcc_comm f (pqh ik) x
      have z : evalParam (pqh ik) x = hh ik • DccVec.uBasis0 := by
        apply DccVec.ext <;> simp [pqh, x]
      rw [z, dcc_smul_rat, hf_u0] at hhh
      have hu := congrArg DccVec.u0 hhh
      simpa [pqh, mul_comm] using hu.symm
    have hh_vec : (f x).h = lam • hh := by ext ik; simpa using hh_eq ik
    apply DccVec.ext <;> simp [x, hC0, hC1, hC2, hu0, hu1, hu2, hvw.1, hvw.2, hg0, hh_vec]
  conv_lhs => rw [dccVec_decomp_top m]
  simp only [map_add, dcc_smul_rat, hf_top0, hf_top1, hf_top2, hf_u0, hf_u1, hf_u2,
    hf_vPart m.v, hf_wPart m.w, hf_gPart m.g, hf_hPart m.h]
  apply DccVec.ext <;> simp <;> ring

private noncomputable def endFromScalars (lam c d : ℚ) : Module.End DccRing DccVec where
  toFun m := lam • m + c • DccVec.opX m + d • DccVec.opY m
  map_add' x y := by
    simp only [smul_add, map_add]
    abel
  map_smul' s x := by
    obtain ⟨p, rfl⟩ := dccRing_eq_rOf s
    simp only [RingHom.id_apply, rOf_smul]
    rw [map_add, map_add, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
    have hx : DccVec.opX (evalParam p x) = evalParam p (DccVec.opX x) := by
      apply DccVec.ext <;> simp
    have hy : DccVec.opY (evalParam p x) = evalParam p (DccVec.opY x) := by
      apply DccVec.ext <;> simp
    rw [hx, hy]

private noncomputable def topProj : DccVec →ₗ[ℚ] (ℚ × ℚ × ℚ) where
  toFun m := (m.top0, m.top1, m.top2)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private lemma mem_ker_topProj_iff {m : DccVec} :
    m ∈ LinearMap.ker topProj ↔ m.top0 = 0 ∧ m.top1 = 0 ∧ m.top2 = 0 := by
  simp [topProj, Prod.ext_iff]

private theorem hasAnnihilatorACC_dccVec : HasAnnihilatorACC DccRing DccVec := by
  classical
  let toQMod : Submodule DccRing DccVec → Submodule ℚ DccVec := fun A ↦
    { carrier := A.1
      zero_mem' := A.zero_mem
      add_mem' := fun ha hb ↦ A.add_mem ha hb
      smul_mem' := fun r x hx ↦ by
        have h := A.smul_mem (rOf { d0 := r, lw := r, lv := r }) hx
        have heq : rOf { d0 := r, lw := r, lv := r } • x = r • x := by
          apply DccVec.ext <;> simp
        rwa [← heq] }
  let kerTop := LinearMap.ker topProj
  let rank : {A : Submodule DccRing DccVec // IsAnnihilatorSubmodule A} → ℕ := fun A ↦
    (if kerTop ≤ toQMod A.1 then 4 else 0) + Module.finrank ℚ ((toQMod A.1).map topProj)
  have hker_ne_bot : kerTop ≠ ⊥ := by
    intro hbot
    have hv : DccVec.vBasis 0 ∈ kerTop := by
      rw [mem_ker_topProj_iff]; simp
    rw [hbot, Submodule.mem_bot] at hv
    have := congrArg (fun x : DccVec ↦ x.v 0) hv
    simp at this
  have hbnd : ∀ W : Submodule ℚ (ℚ × ℚ × ℚ), Module.finrank ℚ W ≤ 3 := fun W ↦ by
    have := Submodule.finrank_le W
    simpa using this
  have hrank_le : ∀ A : {A : Submodule DccRing DccVec // IsAnnihilatorSubmodule A},
      rank A ≤ 7 := fun A ↦ by
    have := hbnd ((toQMod A.1).map topProj)
    dsimp only [rank]
    split_ifs <;> omega
  have hcase : ∀ A : {A : Submodule DccRing DccVec // IsAnnihilatorSubmodule A},
      kerTop ≤ toQMod A.1 ∨ toQMod A.1 ⊓ kerTop = ⊥ := by
    intro A
    rcases (isAnnihilatorSubmodule_iff A.1).mp A.2 with ⟨Y, hY⟩
    by_cases hall : ∀ f ∈ Y, (f DccVec.uBasis0).u0 = 0
    · left
      intro m hm
      change m ∈ A.1
      rw [hY, Submodule.mem_iInf]
      intro f
      rw [Submodule.mem_iInf]
      intro hfY
      rw [LinearMap.mem_ker]
      obtain ⟨lam, c, d, hfeq⟩ := dcc_end_eq f
      have hlam : lam = 0 := by
        have h := hfeq DccVec.uBasis0
        have hu0 : (f DccVec.uBasis0).u0 = lam := by
          have := congrArg DccVec.u0 h
          simpa using this
        rw [hall f hfY] at hu0
        exact hu0.symm
      rw [hfeq, hlam, zero_smul, zero_add]
      obtain ⟨ht0, ht1, ht2⟩ := mem_ker_topProj_iff.mp hm
      apply DccVec.ext <;> simp [ht0, ht1, ht2]
    · push Not at hall
      obtain ⟨f, hfY, hfne⟩ := hall
      obtain ⟨lam, c, d, hfeq⟩ := dcc_end_eq f
      have hlam : lam ≠ 0 := by
        intro h0
        apply hfne
        have := congrArg DccVec.u0 (hfeq DccVec.uBasis0)
        simpa [h0] using this
      right
      rw [eq_bot_iff]
      rintro m ⟨hmA, hmK⟩
      change m ∈ A.1 at hmA
      rw [hY, Submodule.mem_iInf] at hmA
      have hfm : f m = 0 := by
        have hm' := hmA f
        rw [Submodule.mem_iInf] at hm'
        exact hm' hfY
      rw [hfeq] at hfm
      obtain ⟨ht0, ht1, ht2⟩ := mem_ker_topProj_iff.mp hmK
      have hopX : DccVec.opX m = 0 := by
        apply DccVec.ext <;> simp [ht0, ht2]
      have hopY : DccVec.opY m = 0 := by
        apply DccVec.ext <;> simp [ht1, ht2]
      rw [hopX, hopY, smul_zero, smul_zero, add_zero, add_zero, smul_eq_zero] at hfm
      exact (Submodule.mem_bot _).mpr (hfm.resolve_left hlam)
  have hmono : ∀ {A₁ A₂ : {A : Submodule DccRing DccVec // IsAnnihilatorSubmodule A}},
      A₁ < A₂ → rank A₁ < rank A₂ := by
    intro A₁ A₂ hlt
    have hqlt : toQMod A₁.1 < toQMod A₂.1 := hlt
    rcases hcase A₁ with h1 | h1 <;> rcases hcase A₂ with h2 | h2
    · have hmap : (toQMod A₁.1).map topProj < (toQMod A₂.1).map topProj := by
        refine lt_of_le_of_ne (Submodule.map_mono hqlt.le)
          fun heq ↦ hqlt.ne (le_antisymm hqlt.le ?_)
        intro x hx
        have hmem : topProj x ∈ (toQMod A₁.1).map topProj :=
          heq ▸ Submodule.mem_map_of_mem hx
        rcases Submodule.mem_map.mp hmem with ⟨y, hy1, hyx⟩
        have hker : x - y ∈ kerTop := by rw [LinearMap.mem_ker, map_sub, hyx, sub_self]
        have hadd : x = y + (x - y) := by abel
        rw [hadd]
        exact (toQMod A₁.1).add_mem hy1 (h1 hker)
      have hflt := Submodule.finrank_lt_finrank_of_lt hmap
      simp only [rank, h1, h2, ↓reduceIte]
      omega
    · exfalso
      exact hker_ne_bot (le_bot_iff.mp ((le_inf (le_trans h1 hqlt.le) le_rfl).trans h2.le))
    · have hb1 := hbnd ((toQMod A₁.1).map topProj)
      have hn1 : ¬ kerTop ≤ toQMod A₁.1 := fun hle ↦
        hker_ne_bot (le_bot_iff.mp ((le_inf hle le_rfl).trans h1.le))
      simp only [rank, hn1, h2, ↓reduceIte]
      omega
    · have hmap : (toQMod A₁.1).map topProj < (toQMod A₂.1).map topProj := by
        refine lt_of_le_of_ne (Submodule.map_mono hqlt.le)
          fun heq ↦ hqlt.ne (le_antisymm hqlt.le ?_)
        intro x hx
        have hmem : topProj x ∈ (toQMod A₁.1).map topProj :=
          heq ▸ Submodule.mem_map_of_mem hx
        rcases Submodule.mem_map.mp hmem with ⟨y, hy1, hyx⟩
        have hker : x - y ∈ toQMod A₂.1 ⊓ kerTop :=
          ⟨(toQMod A₂.1).sub_mem hx (hqlt.le hy1), by
            change x - y ∈ LinearMap.ker topProj
            rw [LinearMap.mem_ker, map_sub, hyx, sub_self]⟩
        rw [h2, Submodule.mem_bot, sub_eq_zero] at hker
        rwa [hker]
      have hflt := Submodule.finrank_lt_finrank_of_lt hmap
      have hn1 : ¬ kerTop ≤ toQMod A₁.1 := fun hle ↦
        hker_ne_bot (le_bot_iff.mp ((le_inf hle le_rfl).trans h1.le))
      have hn2 : ¬ kerTop ≤ toQMod A₂.1 := fun hle ↦
        hker_ne_bot (le_bot_iff.mp ((le_inf hle le_rfl).trans h2.le))
      simp only [rank, hn1, hn2, ↓reduceIte]
      omega
  have hanti : ∀ {A₁ A₂ : {A : Submodule DccRing DccVec // IsAnnihilatorSubmodule A}},
      A₁ < A₂ → 7 - rank A₂ < 7 - rank A₁ := by
    intro A₁ A₂ hlt
    have h1 := hmono hlt
    have h2 := hrank_le A₂
    omega
  rw [hasAnnihilatorACC_iff]
  exact Subrelation.wf (fun h ↦ hanti h)
    (InvImage.wf (fun A ↦ 7 - rank A) wellFounded_lt)

/-! ### Part 2: Strictly Descending Right Annihilator Chain `rightAnnSubmodule (subN n) = subB n` -/

private noncomputable def subN (n : ℕ) : Submodule DccRing DccVec :=
  Submodule.span DccRing {(n : ℚ) • DccVec.topBasis0 - DccVec.topBasis1}

private def subB (n : ℕ) : Submodule DccRing DccVec where
  carrier :=
    {m : DccVec | m.top0 = 0 ∧ m.top1 = 0 ∧ m.top2 = 0 ∧ ∀ k < n, m.v k = 0}
  zero_mem' := ⟨by simp, by simp, by simp, fun _ _ ↦ by simp⟩
  add_mem' ha hb :=
    ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2.1, hb.2.2.1],
      fun k hk ↦ by simp [ha.2.2.2 k hk, hb.2.2.2 k hk]⟩
  smul_mem' s m hm := by
    obtain ⟨p, rfl⟩ := dccRing_eq_rOf s
    rw [rOf_smul]
    refine ⟨?_, ?_, ?_, fun k hk ↦ ?_⟩
    · simp [hm.1, hm.2.2.1]
    · simp [hm.2.1, hm.2.2.1]
    · simp [hm.2.2.1]
    · simp [hm.2.2.2 k hk]

private lemma subB_strictAnti : StrictAnti subB := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  refine lt_of_le_of_ne (fun m hm ↦
    ⟨hm.1, hm.2.1, hm.2.2.1, fun k hk ↦ hm.2.2.2 k (Nat.lt_succ_of_lt hk)⟩) ?_
  intro heq
  have hv : DccVec.vBasis n ∈ subB n :=
    ⟨by simp, by simp, by simp, fun k hk ↦ by simp [Finsupp.single_eq_of_ne hk.ne]⟩
  rw [← heq] at hv
  have h1 := hv.2.2.2 n (Nat.lt_succ_self n)
  simp at h1

private lemma subN_mem (n : ℕ) :
    (n : ℚ) • DccVec.topBasis0 - DccVec.topBasis1 ∈ subN n :=
  Submodule.subset_span rfl

private lemma range_le_span_top_zero {f : Module.End DccRing DccVec} {x : DccVec}
    (hx : x.top0 = 0 ∧ x.top1 = 0 ∧ x.top2 = 0)
    (hf : LinearMap.range f ≤ Submodule.span DccRing {x}) :
    ∃ c d : ℚ, ∀ m : DccVec, f m = c • DccVec.opX m + d • DccVec.opY m := by
  obtain ⟨lam, c, d, hfeq⟩ := dcc_end_eq f
  have h0 : f DccVec.topBasis0 ∈ Submodule.span DccRing {x} := hf ⟨DccVec.topBasis0, rfl⟩
  rw [Submodule.mem_span_singleton] at h0
  rcases h0 with ⟨s, hs⟩
  obtain ⟨p, rfl⟩ := dccRing_eq_rOf s
  rw [rOf_smul] at hs
  have htop := congrArg DccVec.top0 hs
  have ht0 : (evalParam p x).top0 = 0 := by simp [hx.1, hx.2.2]
  have hft0 : (f DccVec.topBasis0).top0 = lam := by
    have := congrArg DccVec.top0 (hfeq DccVec.topBasis0)
    simpa using this
  rw [ht0, hft0] at htop
  subst htop
  refine ⟨c, d, fun m ↦ ?_⟩
  rw [hfeq m, zero_smul, zero_add]

private lemma singleton_le_rightAnn_of_zero {n : ℕ} {x : DccVec}
    (h : ∀ f : Module.End DccRing DccVec,
      LinearMap.range f ≤ Submodule.span DccRing {x} →
      f ((n : ℚ) • DccVec.topBasis0 - DccVec.topBasis1) = 0) :
    x ∈ rightAnnSubmodule (subN n) := by
  have hle : Submodule.span DccRing {x} ≤ rightAnnSubmodule (subN n) := by
    rw [rightAnnSubmodule_def]
    refine le_sSup ?_
    change submoduleProd (subN n) (Submodule.span DccRing {x}) = ⊥
    rw [eq_bot_iff, submoduleProd_le_iff]
    intro f hf
    rintro _ ⟨y, hy, rfl⟩
    rw [subN, SetLike.mem_coe, Submodule.mem_span_singleton] at hy
    rcases hy with ⟨s, rfl⟩
    rw [LinearMap.map_smul]
    have hfN : f ((n : ℚ) • DccVec.topBasis0 - DccVec.topBasis1) = 0 := h f hf
    rw [hfN, smul_zero, Submodule.mem_bot]
  exact hle (Submodule.subset_span rfl)

private lemma range_le_span_top_zero_topBasis2 {f : Module.End DccRing DccVec} {x : DccVec}
    (hx : x.top0 = 0 ∧ x.top1 = 0 ∧ x.top2 = 0)
    (hf : LinearMap.range f ≤ Submodule.span DccRing {x}) :
    ∃ (c d : ℚ) (p : DccParam),
      (∀ m : DccVec, f m = c • DccVec.opX m + d • DccVec.opY m) ∧
      evalParam p x = f DccVec.topBasis2 := by
  obtain ⟨c, d, hfeq⟩ := range_le_span_top_zero hx hf
  have h2 : f DccVec.topBasis2 ∈ Submodule.span DccRing {x} := hf ⟨DccVec.topBasis2, rfl⟩
  rw [Submodule.mem_span_singleton] at h2
  rcases h2 with ⟨s, hs⟩
  obtain ⟨p, rfl⟩ := dccRing_eq_rOf s
  rw [rOf_smul] at hs
  exact ⟨c, d, p, hfeq, hs⟩

private lemma zero_end_of_range_le_of_top_u_vw_zero {f : Module.End DccRing DccVec} {x : DccVec}
    (hx : x.top0 = 0 ∧ x.top1 = 0 ∧ x.top2 = 0 ∧
      x.u1 = 0 ∧ x.u2 = 0 ∧ x.v = 0 ∧ x.w = 0)
    (hf : LinearMap.range f ≤ Submodule.span DccRing {x}) :
    ∀ m : DccVec, f m = 0 := by
  obtain ⟨c, d, p, hfeq, hs⟩ := range_le_span_top_zero_topBasis2 ⟨hx.1, hx.2.1, hx.2.2.1⟩ hf
  have hu1 := congrArg DccVec.u1 hs
  have hu2 := congrArg DccVec.u2 hs
  have hc : c = 0 := by
    simpa [hfeq, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.2.1, hx.2.2.2.2.2.2] using
      hu1.symm
  have hd : d = 0 := by
    simpa [hfeq, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1, hx.2.2.2.2.2.2] using
      hu2.symm
  intro m
  rw [hfeq m, hc, hd, zero_smul, zero_smul, add_zero]

private lemma zero_end_of_range_le_u0 {f : Module.End DccRing DccVec}
    (hf : LinearMap.range f ≤ Submodule.span DccRing {DccVec.uBasis0}) :
    ∀ m : DccVec, f m = 0 :=
  zero_end_of_range_le_of_top_u_vw_zero (by simp) hf

private lemma gBasis_mem_rightAnn (n : ℕ) (ik : ℕ × ℕ) :
    DccVec.gBasis ik ∈ rightAnnSubmodule (subN n) :=
  singleton_le_rightAnn_of_zero fun _ hf ↦
    zero_end_of_range_le_of_top_u_vw_zero (by simp) hf _

private lemma hBasis_mem_rightAnn (n : ℕ) (ik : ℕ × ℕ) :
    DccVec.hBasis ik ∈ rightAnnSubmodule (subN n) :=
  singleton_le_rightAnn_of_zero fun _ hf ↦
    zero_end_of_range_le_of_top_u_vw_zero (by simp) hf _

private lemma wBasis_mem_rightAnn (n : ℕ) (ik : ℕ × ℕ) :
    DccVec.wBasis ik ∈ rightAnnSubmodule (subN n) := by
  refine singleton_le_rightAnn_of_zero fun f hf ↦ ?_
  obtain ⟨c, d, p, hfeq, hs⟩ := range_le_span_top_zero_topBasis2 (by simp) hf
  have hg := congrArg (fun x : DccVec ↦ x.g ik) hs
  have hu1 := congrArg DccVec.u1 hs
  have hu2 := congrArg DccVec.u2 hs
  have hg0 : (f DccVec.topBasis2).g ik = 0 := by simp [hfeq]
  have hpew : p.lw * 0 + 0 - (if ik.1 < ik.2 then p.beta ik * 1 else 0) = 0 := by
    simpa [hg0] using hg
  by_cases hik : ik.1 < ik.2
  · have hbeta : p.beta ik = 0 := by
      have : -(p.beta ik * 1) = 0 := by simpa [hik] using hpew
      linarith
    have hc : c = 0 := by
      have h1 : (p.beta.sum fun j r ↦ if j.1 < j.2 then r * Finsupp.single ik 1 j else 0) = c := by
        simpa [hfeq] using hu1
      have h1' : (if ik.1 < ik.2 then p.beta ik else 0) = c := by
        rw [← h1]
        by_cases hm : ik ∈ p.beta.support
        · rw [Finsupp.sum_eq_single ik
            (fun j _ hj ↦ by simp [Finsupp.single_eq_of_ne hj]) (fun _ ↦ by simp)]
          simp
        · rw [Finsupp.notMem_support_iff.mp hm, ite_self, Finsupp.sum]
          exact (Finset.sum_eq_zero fun j hj ↦ by
            have hne : j ≠ ik := fun h ↦ hm (h ▸ hj)
            simp [Finsupp.single_eq_of_ne hne]).symm
      simp only [hik, hbeta, ↓reduceIte] at h1'
      exact h1'.symm
    have hd : d = 0 := by
      have h2' : (p.beta.sum fun j r ↦
          if j.1 < j.2 then (j.1 : ℚ) * r * Finsupp.single ik 1 j else 0) = d := by
        simpa [hfeq] using hu2
      have h2'' : (if ik.1 < ik.2 then (ik.1 : ℚ) * p.beta ik else 0) = d := by
        rw [← h2']
        by_cases hm : ik ∈ p.beta.support
        · rw [Finsupp.sum_eq_single ik
            (fun j _ hj ↦ by simp [Finsupp.single_eq_of_ne hj]) (fun _ ↦ by simp)]
          simp
        · rw [Finsupp.notMem_support_iff.mp hm, mul_zero, ite_self, Finsupp.sum]
          exact (Finset.sum_eq_zero fun j hj ↦ by
            have hne : j ≠ ik := fun h ↦ hm (h ▸ hj)
            simp [Finsupp.single_eq_of_ne hne]).symm
      simp only [hik, hbeta, mul_zero, ↓reduceIte] at h2''
      exact h2''.symm
    rw [hfeq, hc, hd, zero_smul, zero_smul, add_zero]
  · have hc : c = 0 := by
      have h1 : (p.beta.sum fun j r ↦ if j.1 < j.2 then r * Finsupp.single ik 1 j else 0) = c := by
        simpa [hfeq] using hu1
      have h1' : (0 : ℚ) = c := by
        rw [← h1, Finsupp.sum]
        exact (Finset.sum_eq_zero fun j _ ↦ by
          by_cases hj : j = ik
          · subst hj; simp [hik]
          · simp [Finsupp.single_eq_of_ne hj]).symm
      exact h1'.symm
    have hd : d = 0 := by
      have h2' : (p.beta.sum fun j r ↦
          if j.1 < j.2 then (j.1 : ℚ) * r * Finsupp.single ik 1 j else 0) = d := by
        simpa [hfeq] using hu2
      have h2'' : (0 : ℚ) = d := by
        rw [← h2', Finsupp.sum]
        exact (Finset.sum_eq_zero fun j _ ↦ by
          by_cases hj : j = ik
          · subst hj; simp [hik]
          · simp [Finsupp.single_eq_of_ne hj]).symm
      exact h2''.symm
    rw [hfeq, hc, hd, zero_smul, zero_smul, add_zero]

private lemma uBasis0_mem_rightAnn (n : ℕ) :
    DccVec.uBasis0 ∈ rightAnnSubmodule (subN n) :=
  singleton_le_rightAnn_of_zero fun _ hf ↦ zero_end_of_range_le_u0 hf _

private lemma uBasis1_mem_rightAnn (n : ℕ) :
    DccVec.uBasis1 ∈ rightAnnSubmodule (subN n) := by
  let x : DccVec := DccVec.uBasis1 + DccVec.gBasis (0, 1)
  have hx : x ∈ rightAnnSubmodule (subN n) := by
    refine singleton_le_rightAnn_of_zero fun f hf ↦ ?_
    obtain ⟨c, d, p, hfeq, hs⟩ := range_le_span_top_zero_topBasis2 (by simp [x]) hf
    have hg := congrArg (fun y : DccVec ↦ y.g (0, 1)) hs
    have hu1 := congrArg DccVec.u1 hs
    have hu2 := congrArg DccVec.u2 hs
    have hlw : p.lw = 0 := by simpa [x, hfeq] using hg
    have hc : c = 0 := by simpa [x, hfeq, hlw] using hu1.symm
    have hd : d = 0 := by simpa [x, hfeq, hlw] using hu2.symm
    rw [hfeq, hc, hd, zero_smul, zero_smul, add_zero]
  have hsub : x - DccVec.gBasis (0, 1) = DccVec.uBasis1 := by
    apply DccVec.ext <;> simp [x]
  rw [← hsub]
  exact (rightAnnSubmodule (subN n)).sub_mem hx (gBasis_mem_rightAnn n (0, 1))

private lemma uBasis2_mem_rightAnn (n : ℕ) :
    DccVec.uBasis2 ∈ rightAnnSubmodule (subN n) := by
  let x : DccVec := DccVec.uBasis2 + DccVec.gBasis (0, 1)
  have hx : x ∈ rightAnnSubmodule (subN n) := by
    refine singleton_le_rightAnn_of_zero fun f hf ↦ ?_
    obtain ⟨c, d, p, hfeq, hs⟩ := range_le_span_top_zero_topBasis2 (by simp [x]) hf
    have hg := congrArg (fun y : DccVec ↦ y.g (0, 1)) hs
    have hu1 := congrArg DccVec.u1 hs
    have hu2 := congrArg DccVec.u2 hs
    have hlw : p.lw = 0 := by simpa [x, hfeq] using hg
    have hc : c = 0 := by simpa [x, hfeq, hlw] using hu1.symm
    have hd : d = 0 := by simpa [x, hfeq, hlw] using hu2.symm
    rw [hfeq, hc, hd, zero_smul, zero_smul, add_zero]
  have hsub : x - DccVec.gBasis (0, 1) = DccVec.uBasis2 := by
    apply DccVec.ext <;> simp [x]
  rw [← hsub]
  exact (rightAnnSubmodule (subN n)).sub_mem hx (gBasis_mem_rightAnn n (0, 1))

private lemma vBasis_mem_rightAnn_self (n : ℕ) :
    DccVec.vBasis n ∈ rightAnnSubmodule (subN n) := by
  refine singleton_le_rightAnn_of_zero fun f hf ↦ ?_
  obtain ⟨c, d, p, hfeq, hs⟩ := range_le_span_top_zero_topBasis2 (by simp) hf
  have hu1 := congrArg DccVec.u1 hs
  have hu2 := congrArg DccVec.u2 hs
  have h1 : p.delta n = c := by
    have ha : (p.delta.sum fun k r ↦ r * Finsupp.single n 1 k) = c := by
      simpa [hfeq] using hu1
    rw [← ha]
    by_cases hm : n ∈ p.delta.support
    · rw [Finsupp.sum_eq_single n
        (fun j _ hj ↦ by simp [Finsupp.single_eq_of_ne hj]) (fun _ ↦ by simp)]
      simp
    · rw [Finsupp.notMem_support_iff.mp hm, Finsupp.sum]
      exact (Finset.sum_eq_zero fun j hj ↦ by
        have hne : j ≠ n := fun h ↦ hm (h ▸ hj)
        simp [Finsupp.single_eq_of_ne hne]).symm
  have h2' : (n : ℚ) * p.delta n = d := by
    have ha : (p.delta.sum fun k r ↦ (k : ℚ) * r * Finsupp.single n 1 k) = d := by
      simpa [hfeq] using hu2
    rw [← ha]
    by_cases hm : n ∈ p.delta.support
    · rw [Finsupp.sum_eq_single n
        (fun j _ hj ↦ by simp [Finsupp.single_eq_of_ne hj]) (fun _ ↦ by simp)]
      simp
    · rw [Finsupp.notMem_support_iff.mp hm, mul_zero, Finsupp.sum]
      exact (Finset.sum_eq_zero fun j hj ↦ by
        have hne : j ≠ n := fun h ↦ hm (h ▸ hj)
        simp [Finsupp.single_eq_of_ne hne]).symm
  have hd : d = (n : ℚ) * c := by rw [← h2', h1]
  rw [hfeq, hd]
  (apply DccVec.ext <;> simp); ring

private lemma vBasis_mem_rightAnn_of_le {n m : ℕ} (hnm : n ≤ m) :
    DccVec.vBasis m ∈ rightAnnSubmodule (subN n) := by
  rcases eq_or_lt_of_le hnm with rfl | hlt
  · exact vBasis_mem_rightAnn_self n
  · let x : DccVec := DccVec.vBasis m + DccVec.wBasis (n, m)
    have hx : x ∈ rightAnnSubmodule (subN n) := by
      refine singleton_le_rightAnn_of_zero fun f hf ↦ ?_
      obtain ⟨c, d, p, hfeq, hs⟩ := range_le_span_top_zero_topBasis2 (by simp [x]) hf
      have hh := congrArg (fun y : DccVec ↦ y.h (n, m)) hs
      have hu1 := congrArg DccVec.u1 hs
      have hu2 := congrArg DccVec.u2 hs
      have hh0 : (evalParam p x).h (n, m) = p.delta m := by
        simp [x, hlt]
      have hfh0 : (f DccVec.topBasis2).h (n, m) = 0 := by
        simp [hfeq]
      have hdm : p.delta m = 0 := by rw [hh0, hfh0] at hh; exact hh
      have h1 : p.beta (n, m) = c := by
        have ha : (p.delta.sum fun k r ↦ r * Finsupp.single m 1 k) +
            (p.beta.sum fun ik r ↦
              if ik.1 < ik.2 then r * Finsupp.single (n, m) 1 ik else 0) = c := by
          simpa [x, hfeq] using hu1
        have hd_zero : (p.delta.sum fun k r ↦ r * Finsupp.single m 1 k) = 0 := by
          by_cases hm : m ∈ p.delta.support
          · rw [Finsupp.sum_eq_single m
              (fun j _ hj ↦ by simp [Finsupp.single_eq_of_ne hj]) (fun _ ↦ by simp)]
            simp [hdm]
          · rw [Finsupp.sum]
            exact Finset.sum_eq_zero fun j hj ↦ by
              have hne : j ≠ m := fun h ↦ hm (h ▸ hj)
              simp [Finsupp.single_eq_of_ne hne]
        have hb_eq : (p.beta.sum fun ik r ↦
            if ik.1 < ik.2 then r * Finsupp.single (n, m) 1 ik else 0) = p.beta (n, m) := by
          by_cases hm : (n, m) ∈ p.beta.support
          · rw [Finsupp.sum_eq_single (n, m)
              (fun j _ hj ↦ by simp [Finsupp.single_eq_of_ne hj]) (fun _ ↦ by simp)]
            simp [hlt]
          · rw [Finsupp.notMem_support_iff.mp hm, Finsupp.sum]
            exact Finset.sum_eq_zero fun j hj ↦ by
              have hne : j ≠ (n, m) := fun h ↦ hm (h ▸ hj)
              simp [Finsupp.single_eq_of_ne hne]
        rw [hd_zero, zero_add, hb_eq] at ha
        exact ha
      have h2' : (n : ℚ) * p.beta (n, m) = d := by
        have ha : (p.delta.sum fun k r ↦ (k : ℚ) * r * Finsupp.single m 1 k) +
            (p.beta.sum fun ik r ↦
              if ik.1 < ik.2 then (ik.1 : ℚ) * r * Finsupp.single (n, m) 1 ik else 0) = d := by
          simpa [x, hfeq] using hu2
        have hd_zero : (p.delta.sum fun k r ↦ (k : ℚ) * r * Finsupp.single m 1 k) = 0 := by
          by_cases hm : m ∈ p.delta.support
          · rw [Finsupp.sum_eq_single m
              (fun j _ hj ↦ by simp [Finsupp.single_eq_of_ne hj]) (fun _ ↦ by simp)]
            simp [hdm]
          · rw [Finsupp.sum]
            exact Finset.sum_eq_zero fun j hj ↦ by
              have hne : j ≠ m := fun h ↦ hm (h ▸ hj)
              simp [Finsupp.single_eq_of_ne hne]
        have hb_eq : (p.beta.sum fun ik r ↦
            if ik.1 < ik.2 then (ik.1 : ℚ) * r * Finsupp.single (n, m) 1 ik else 0) =
            (n : ℚ) * p.beta (n, m) := by
          by_cases hm : (n, m) ∈ p.beta.support
          · rw [Finsupp.sum_eq_single (n, m)
              (fun j _ hj ↦ by simp [Finsupp.single_eq_of_ne hj]) (fun _ ↦ by simp)]
            simp [hlt]
          · rw [Finsupp.notMem_support_iff.mp hm, mul_zero, Finsupp.sum]
            exact Finset.sum_eq_zero fun j hj ↦ by
              have hne : j ≠ (n, m) := fun h ↦ hm (h ▸ hj)
              simp [Finsupp.single_eq_of_ne hne]
        rw [hd_zero, zero_add, hb_eq] at ha
        exact ha
      have hd : d = (n : ℚ) * c := by rw [← h2', h1]
      rw [hfeq, hd]
      (apply DccVec.ext <;> simp); ring
    have hsub : x - DccVec.wBasis (n, m) = DccVec.vBasis m := by
      apply DccVec.ext <;> simp [x]
    rw [← hsub]
    exact (rightAnnSubmodule (subN n)).sub_mem hx (wBasis_mem_rightAnn n (n, m))

private noncomputable def vVec : (ℕ →₀ ℚ) →ₗ[ℚ] DccVec where
  toFun vv := ⟨0, 0, 0, 0, 0, 0, vv, 0, 0, 0⟩
  map_add' _ _ := by apply DccVec.ext <;> simp
  map_smul' _ _ := by apply DccVec.ext <;> simp

private noncomputable def wVec : ((ℕ × ℕ) →₀ ℚ) →ₗ[ℚ] DccVec where
  toFun ww := ⟨0, 0, 0, 0, 0, 0, 0, ww, 0, 0⟩
  map_add' _ _ := by apply DccVec.ext <;> simp
  map_smul' _ _ := by apply DccVec.ext <;> simp

private noncomputable def gVec : ((ℕ × ℕ) →₀ ℚ) →ₗ[ℚ] DccVec where
  toFun gg := ⟨0, 0, 0, 0, 0, 0, 0, 0, gg, 0⟩
  map_add' _ _ := by apply DccVec.ext <;> simp
  map_smul' _ _ := by apply DccVec.ext <;> simp

private noncomputable def hVec : ((ℕ × ℕ) →₀ ℚ) →ₗ[ℚ] DccVec where
  toFun hh := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, hh⟩
  map_add' _ _ := by apply DccVec.ext <;> simp
  map_smul' _ _ := by apply DccVec.ext <;> simp

private lemma qSmul_mem_rightAnn (n : ℕ) (r : ℚ) {x : DccVec}
    (hx : x ∈ rightAnnSubmodule (subN n)) :
    r • x ∈ rightAnnSubmodule (subN n) := by
  have h : rOf { d0 := r, lw := r, lv := r } • x = r • x := by
    apply DccVec.ext <;> simp
  rw [← h]
  exact (rightAnnSubmodule (subN n)).smul_mem _ hx

private lemma finsupp_v_mem_rightAnn (n : ℕ) (vv : ℕ →₀ ℚ) (hvv : ∀ k < n, vv k = 0) :
    vVec vv ∈ rightAnnSubmodule (subN n) := by
  classical
  have hsum : vVec vv = ∑ k ∈ vv.support, vv k • DccVec.vBasis k := by
    conv_lhs => rw [← Finsupp.sum_single vv]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    apply DccVec.ext <;> simp [vVec]
  rw [hsum]
  refine (rightAnnSubmodule (subN n)).sum_mem fun k hk ↦ ?_
  have hne : vv k ≠ 0 := Finsupp.mem_support_iff.mp hk
  have hle : n ≤ k := by
    by_contra hlt
    exact hne (hvv k (Nat.lt_of_not_ge hlt))
  exact qSmul_mem_rightAnn n (vv k) (vBasis_mem_rightAnn_of_le hle)

private lemma finsupp_w_mem_rightAnn (n : ℕ) (ww : (ℕ × ℕ) →₀ ℚ) :
    wVec ww ∈ rightAnnSubmodule (subN n) := by
  induction ww using Finsupp.induction_linear with
  | zero =>
      have hz : wVec 0 = 0 := by apply DccVec.ext <;> simp [wVec]
      rw [hz]
      exact (rightAnnSubmodule (subN n)).zero_mem
  | add f g hf hg =>
      rw [map_add]
      exact (rightAnnSubmodule (subN n)).add_mem hf hg
  | single ik r =>
      have h : wVec (Finsupp.single ik r) = r • DccVec.wBasis ik := by
        apply DccVec.ext <;> simp [wVec, Finsupp.smul_single]
      rw [h]
      exact qSmul_mem_rightAnn n r (wBasis_mem_rightAnn n ik)

private lemma finsupp_g_mem_rightAnn (n : ℕ) (gg : (ℕ × ℕ) →₀ ℚ) :
    gVec gg ∈ rightAnnSubmodule (subN n) := by
  induction gg using Finsupp.induction_linear with
  | zero =>
      have hz : gVec 0 = 0 := by apply DccVec.ext <;> simp [gVec]
      rw [hz]
      exact (rightAnnSubmodule (subN n)).zero_mem
  | add f g hf hg =>
      rw [map_add]
      exact (rightAnnSubmodule (subN n)).add_mem hf hg
  | single ik r =>
      have h : gVec (Finsupp.single ik r) = r • DccVec.gBasis ik := by
        apply DccVec.ext <;> simp [gVec, Finsupp.smul_single]
      rw [h]
      exact qSmul_mem_rightAnn n r (gBasis_mem_rightAnn n ik)

private lemma finsupp_h_mem_rightAnn (n : ℕ) (hh : (ℕ × ℕ) →₀ ℚ) :
    hVec hh ∈ rightAnnSubmodule (subN n) := by
  induction hh using Finsupp.induction_linear with
  | zero =>
      have hz : hVec 0 = 0 := by apply DccVec.ext <;> simp [hVec]
      rw [hz]
      exact (rightAnnSubmodule (subN n)).zero_mem
  | add f g hf hg =>
      rw [map_add]
      exact (rightAnnSubmodule (subN n)).add_mem hf hg
  | single ik r =>
      have h : hVec (Finsupp.single ik r) = r • DccVec.hBasis ik := by
        apply DccVec.ext <;> simp [hVec, Finsupp.smul_single]
      rw [h]
      exact qSmul_mem_rightAnn n r (hBasis_mem_rightAnn n ik)

private lemma subB_le_rightAnn (n : ℕ) : subB n ≤ rightAnnSubmodule (subN n) := by
  intro m hm
  obtain ⟨ht0, ht1, ht2, hv⟩ := hm
  have hm_eq : m = m.u0 • DccVec.uBasis0 + m.u1 • DccVec.uBasis1 + m.u2 • DccVec.uBasis2 +
      vVec m.v + wVec m.w + gVec m.g + hVec m.h := by
    conv_lhs => rw [dccVec_decomp_top m]
    rw [ht0, ht1, ht2]
    apply DccVec.ext <;> simp [vVec, wVec, gVec, hVec]
  rw [hm_eq]
  refine add_mem (add_mem (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact qSmul_mem_rightAnn n m.u0 (uBasis0_mem_rightAnn n)
  · exact qSmul_mem_rightAnn n m.u1 (uBasis1_mem_rightAnn n)
  · exact qSmul_mem_rightAnn n m.u2 (uBasis2_mem_rightAnn n)
  · exact finsupp_v_mem_rightAnn n m.v hv
  · exact finsupp_w_mem_rightAnn n m.w
  · exact finsupp_g_mem_rightAnn n m.g
  · exact finsupp_h_mem_rightAnn n m.h

private lemma endFromScalars_range_le_of {K : Submodule DccRing DccVec}
    {c d : ℚ} (h0 : DccVec.uBasis0 ∈ K) (h12 : c • DccVec.uBasis1 + d • DccVec.uBasis2 ∈ K) :
    LinearMap.range (endFromScalars 0 c d) ≤ K := by
  have hq : ∀ r : ℚ, ∀ x ∈ K, r • x ∈ K := by
    intro r x hx
    have h : rOf { d0 := r, lw := r, lv := r } • x = r • x := by
      apply DccVec.ext <;> simp
    rw [← h]
    exact K.smul_mem _ hx
  rintro _ ⟨m, rfl⟩
  have heq : endFromScalars 0 c d m =
      (c * m.top0 + d * m.top1) • DccVec.uBasis0 +
        m.top2 • (c • DccVec.uBasis1 + d • DccVec.uBasis2) := by
    apply DccVec.ext <;> simp [endFromScalars] <;>
      ring
  rw [heq]
  exact K.add_mem (hq _ _ h0) (hq _ _ h12)

private lemma rightAnn_le_subB (n : ℕ) : rightAnnSubmodule (subN n) ≤ subB n := by
  rw [rightAnnSubmodule_def]
  refine sSup_le fun K hK ↦ ?_
  change submoduleProd (subN n) K = ⊥ at hK
  have hkill : ∀ (c d : ℚ), LinearMap.range (endFromScalars 0 c d) ≤ K →
      (endFromScalars 0 c d) ((n : ℚ) • DccVec.topBasis0 - DccVec.topBasis1) = 0 := by
    intro c d hrange
    have hmem : (endFromScalars 0 c d) ((n : ℚ) • DccVec.topBasis0 - DccVec.topBasis1) ∈
        submoduleProd (subN n) K :=
      apply_mem_submoduleProd hrange (subN_mem n)
    rw [hK, Submodule.mem_bot] at hmem
    exact hmem
  have hq : ∀ r : ℚ, ∀ x ∈ K, r • x ∈ K := by
    intro r x hx
    have h : rOf { d0 := r, lw := r, lv := r } • x = r • x := by
      apply DccVec.ext <;> simp
    rw [← h]
    exact K.smul_mem _ hx
  intro m hmK
  have htop_zero : m.top0 = 0 ∧ m.top1 = 0 ∧ m.top2 = 0 := by
    have hpair : DccVec.uBasis0 ∈ K → DccVec.uBasis2 ∈ K → False := by
      intro h0 h2
      have h12 : (0 : ℚ) • DccVec.uBasis1 + (1 : ℚ) • DccVec.uBasis2 ∈ K := by
        simpa using h2
      have hk := hkill 0 1 (endFromScalars_range_le_of h0 h12)
      have hu0 := congrArg DccVec.u0 hk
      simp [endFromScalars] at hu0
    refine ⟨?_, ?_, ?_⟩
    · by_contra hne
      have h0 : DccVec.uBasis0 ∈ K := by
        have hmem := K.smul_mem (rOf { c00 := m.top0⁻¹ }) hmK
        have heq : rOf { c00 := m.top0⁻¹ } • m = DccVec.uBasis0 := by
          apply DccVec.ext <;> simp [inv_mul_cancel₀ hne]
        rwa [heq] at hmem
      have h2 : DccVec.uBasis2 ∈ K := by
        have hmem := K.smul_mem (rOf { c20 := m.top0⁻¹ }) hmK
        have heq : rOf { c20 := m.top0⁻¹ } • m = DccVec.uBasis2 := by
          apply DccVec.ext <;> simp [inv_mul_cancel₀ hne]
        rwa [heq] at hmem
      exact hpair h0 h2
    · by_contra hne
      have h0 : DccVec.uBasis0 ∈ K := by
        have hmem := K.smul_mem (rOf { c01 := m.top1⁻¹ }) hmK
        have heq : rOf { c01 := m.top1⁻¹ } • m = DccVec.uBasis0 := by
          apply DccVec.ext <;> simp [inv_mul_cancel₀ hne]
        rwa [heq] at hmem
      have h2 : DccVec.uBasis2 ∈ K := by
        have hmem := K.smul_mem (rOf { c21 := m.top1⁻¹ }) hmK
        have heq : rOf { c21 := m.top1⁻¹ } • m = DccVec.uBasis2 := by
          apply DccVec.ext <;> simp [inv_mul_cancel₀ hne]
        rwa [heq] at hmem
      exact hpair h0 h2
    · by_contra hne
      have h0 : DccVec.uBasis0 ∈ K := by
        have hmem := K.smul_mem (rOf { c02 := m.top2⁻¹ }) hmK
        have heq : rOf { c02 := m.top2⁻¹ } • m = DccVec.uBasis0 := by
          apply DccVec.ext <;> simp [inv_mul_cancel₀ hne]
        rwa [heq] at hmem
      have h2 : DccVec.uBasis2 ∈ K := by
        have hmem := K.smul_mem (rOf { c22 := m.top2⁻¹ }) hmK
        have heq : rOf { c22 := m.top2⁻¹ } • m = DccVec.uBasis2 := by
          apply DccVec.ext <;> simp [inv_mul_cancel₀ hne]
        rwa [heq] at hmem
      exact hpair h0 h2
  refine ⟨htop_zero.1, htop_zero.2.1, htop_zero.2.2, fun k hk ↦ ?_⟩
  by_contra hvk
  have h0 : DccVec.uBasis0 ∈ K := by
    have hmem := K.smul_mem (rOf { qv := Finsupp.single k (m.v k)⁻¹ }) hmK
    have heq : rOf { qv := Finsupp.single k (m.v k)⁻¹ } • m = DccVec.uBasis0 := by
      apply DccVec.ext <;> simp [inv_mul_cancel₀ hvk]
    rwa [heq] at hmem
  by_cases hmw : ∀ i < k, m.w (i, k) = 0
  · have h12 : (1 : ℚ) • DccVec.uBasis1 + (k : ℚ) • DccVec.uBasis2 ∈ K := by
      have hmem := K.smul_mem (rOf { delta := Finsupp.single k (m.v k)⁻¹ }) hmK
      have hu1 : (evalParam { delta := Finsupp.single k (m.v k)⁻¹ } m).u1 = 1 := by
        simp [inv_mul_cancel₀ hvk]
      have hu2 : (evalParam { delta := Finsupp.single k (m.v k)⁻¹ } m).u2 = (k : ℚ) := by
        simp [mul_assoc, inv_mul_cancel₀ hvk]
      have hh : (evalParam { delta := Finsupp.single k (m.v k)⁻¹ } m).h = 0 := by
        ext ik
        simp only [evalParam_h, zero_smul, zero_add, wToH_apply, Finsupp.coe_zero, Pi.zero_apply]
        split_ifs with hik
        · by_cases h2 : ik.2 = k
          · rcases ik with ⟨i₁, i₂⟩
            dsimp only at hik h2
            subst h2
            simp [hmw i₁ hik]
          · simp [Finsupp.single_eq_of_ne h2]
        · rfl
      have heq : rOf { delta := Finsupp.single k (m.v k)⁻¹ } • m =
          (1 : ℚ) • DccVec.uBasis1 + (k : ℚ) • DccVec.uBasis2 := by
        apply DccVec.ext <;> simp [hu1, hu2, hh]
      rwa [heq] at hmem
    have hrange := endFromScalars_range_le_of h0 h12
    have hk0 := hkill 1 (k : ℚ) hrange
    have hu0 := congrArg DccVec.u0 hk0
    simp [endFromScalars] at hu0
    have hneq : (n : ℚ) ≠ (k : ℚ) := Nat.cast_injective.ne hk.ne'
    exact hneq (by linarith)
  · push Not at hmw
    obtain ⟨i, hi, hmwi⟩ := hmw
    have hprod : m.v k * m.w (i, k) ≠ 0 := mul_ne_zero hvk hmwi
    have hmem := K.smul_mem (rOf {
      alpha := Finsupp.single (i, k) (m.w (i, k))
      beta := Finsupp.single (i, k) (m.v k) }) hmK
    have hu1 : (evalParam {
        alpha := Finsupp.single (i, k) (m.w (i, k))
        beta := Finsupp.single (i, k) (m.v k) } m).u1 = m.v k * m.w (i, k) := by
      simp [hi]
    have hu2 : (evalParam {
        alpha := Finsupp.single (i, k) (m.w (i, k))
        beta := Finsupp.single (i, k) (m.v k) } m).u2 = m.v k * m.w (i, k) * (i : ℚ) := by
      simp [hi]; ring
    have hg : (evalParam {
        alpha := Finsupp.single (i, k) (m.w (i, k))
        beta := Finsupp.single (i, k) (m.v k) } m).g = 0 := by
      ext ab
      simp only [evalParam_g, zero_smul, zero_add, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hab : ab = (i, k)
      · subst hab; simp [hi, mul_comm]
      · simp [Ne.symm hab]
    have heq : rOf {
        alpha := Finsupp.single (i, k) (m.w (i, k))
        beta := Finsupp.single (i, k) (m.v k) } • m =
        (m.v k * m.w (i, k)) • ((1 : ℚ) • DccVec.uBasis1 + (i : ℚ) • DccVec.uBasis2) := by
      apply DccVec.ext <;> simp [hu1, hu2, hg]
    rw [heq] at hmem
    have h12 : (1 : ℚ) • DccVec.uBasis1 + (i : ℚ) • DccVec.uBasis2 ∈ K := by
      have hqmem := hq (m.v k * m.w (i, k))⁻¹ _ hmem
      rwa [smul_smul, inv_mul_cancel₀ hprod, one_smul] at hqmem
    have hrange := endFromScalars_range_le_of h0 h12
    have hk0 := hkill 1 (i : ℚ) hrange
    have hu0 := congrArg DccVec.u0 hk0
    simp [endFromScalars] at hu0
    have hneq : (n : ℚ) ≠ (i : ℚ) := Nat.cast_injective.ne (hi.trans hk).ne'
    exact hneq (by linarith)

private theorem rightAnn_subN_eq_subB (n : ℕ) :
    rightAnnSubmodule (subN n) = subB n :=
  le_antisymm (rightAnn_le_subB n) (subB_le_rightAnn n)

/-! ### Part 3: Public Disproof Theorems for Lemma 4.8 DCC and Corollary 4.11 Right Half -/

/-- Counterexample to the unamended DCC assertion of Lemma 4.8 (`dccannr`,
`prime_radical_14Jan22_.tex:497-503`): without `IsCoprodProjective R M`, there exists a module
`M` satisfying `HasAnnihilatorACC R M` for which `{rightAnnSubmodule N | N ≤ M}` does not
satisfy the descending chain condition. -/
theorem counterexample_lemma_4_8_dcc :
    ∃ (R : Type) (_ : Ring R) (M : Type) (_ : AddCommGroup M) (_ : Module R M),
      HasAnnihilatorACC R M ∧
      ¬ WellFoundedLT {A : Submodule R M // ∃ N : Submodule R M, A = rightAnnSubmodule N} := by
  refine ⟨DccRing, inferInstance, DccVec, inferInstance, inferInstance,
    hasAnnihilatorACC_dccVec, fun hwf ↦ ?_⟩
  let seq : ℕ → {A : Submodule DccRing DccVec // ∃ N : Submodule DccRing DccVec,
      A = rightAnnSubmodule N} :=
    fun n ↦ ⟨subB n, subN n, (rightAnn_subN_eq_subB n).symm⟩
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ := hwf.has_min (Set.range seq) ⟨seq 0, 0, rfl⟩
  have hlt : seq (n + 1) < seq n := subB_strictAnti (Nat.lt_succ_self n)
  exact hmin (seq (n + 1)) ⟨n + 1, rfl⟩ hlt

/-- Counterexample to the unamended right-annihilator DCC assertion of Corollary 4.11 (`dccrn`,
`prime_radical_14Jan22_.tex:551-563`): without `IsCoprodProjective R M`, there exists a module
`M` satisfying `HasAnnihilatorACC R M` and a fully invariant submodule `N ≤ M` (here `N = ⊤`)
for which `{relRightAnn N K | K ≤ N}` does not satisfy the descending chain condition. -/
theorem counterexample_cor_4_11_right :
    ∃ (R : Type) (_ : Ring R) (M : Type) (_ : AddCommGroup M) (_ : Module R M)
      (N : Submodule R M),
      HasAnnihilatorACC R M ∧ N.IsFullyInvariant ∧
      ¬ WellFoundedLT {A : Submodule R M //
        ∃ K : Submodule R M, K ≤ N ∧ A = relRightAnn N K} := by
  refine ⟨DccRing, inferInstance, DccVec, inferInstance, inferInstance, ⊤,
    hasAnnihilatorACC_dccVec, isFullyInvariant_top, fun hwf ↦ ?_⟩
  let seq : ℕ → {A : Submodule DccRing DccVec //
      ∃ K : Submodule DccRing DccVec, K ≤ ⊤ ∧ A = relRightAnn ⊤ K} :=
    fun n ↦ ⟨subB n, subN n, le_top, by
      rw [relRightAnn_def, inf_top_eq, rightAnn_subN_eq_subB n]⟩
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ := hwf.has_min (Set.range seq) ⟨seq 0, 0, rfl⟩
  have hlt : seq (n + 1) < seq n := subB_strictAnti (Nat.lt_succ_self n)
  exact hmin (seq (n + 1)) ⟨n + 1, rfl⟩ hlt

end Papers.arxiv_2109_14043
