module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ceballos, David A. Towers, "Abelian
   subalgebras and ideals of maximal dimension in Leibniz algebras", arXiv:2105.06797 (v1),
   https://arxiv.org/abs/2105.06797. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06797.Substructures
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Solvability, Supersolvability, Nilradical, Radical, Filiformity, and Invariants

This module develops lower central series ideals, derived series, solvability, supersolvability
(including the intermediate-ideal dimension-one-step lemma), nilpotent and solvable ideals, the
nilradical $N(L)$ and solvable radical $R(L)$, Barnes's maximal subalgebra theorem,
$p$-filiformity, $k$-abelianness, and the maximal abelian dimension invariants $\alpha(L)$ and
$\beta(L)$ for right Leibniz algebras under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_06797.lowerCentralSeriesIdeal`, `Papers.arxiv_2105_06797.derivedIdeal`,
  `Papers.arxiv_2105_06797.lowerPower`, `Papers.arxiv_2105_06797.derivedSeries`,
  `Papers.arxiv_2105_06797.derivedSeriesIdeal`, `Papers.arxiv_2105_06797.IsSolvable`,
  `Papers.arxiv_2105_06797.IsSupersolvable`: series, solvability, and supersolvability.
- `Papers.arxiv_2105_06797.Ideal.IsNilpotent`, `Papers.arxiv_2105_06797.nilradical`,
  `Papers.arxiv_2105_06797.Ideal.IsSolvable`, `Papers.arxiv_2105_06797.radical`,
  `Papers.arxiv_2105_06797.barnes_finrank_of_isNilpotent_of_isCoatom`: nilpotent and solvable
  ideals, nilradical and solvable radical over Noetherian modules, and Barnes's theorem.
- `Papers.arxiv_2105_06797.IsPFiliform`, `Papers.arxiv_2105_06797.IsNullFiliform`,
  `Papers.arxiv_2105_06797.IsFiliform`, `Papers.arxiv_2105_06797.IsKAbelian`,
  `Papers.arxiv_2105_06797.alpha`, `Papers.arxiv_2105_06797.beta`: $p$-filiform and
  $k$-abelian predicates, and maximal abelian subalgebra/ideal dimension invariants.

## Source correspondence

- `main.tex` (`arXiv:2105.06797v1`), Section 1 (Introduction,
  lines 44--66): supersolvability, lower central and derived series, solvability, nilradical
  $N(L)$ and solvable radical $R(L)$, $p$-filiformity, $k$-abelianness, and invariants
  $\alpha(L)$, $\beta(L)$.
- `main.tex` (`arXiv:2105.06797v1`), Sections 2--3 (lines 144,
  154--163, 247, 282, 311): Barnes's maximal subalgebra theorem, minimal ideals of solvable
  algebras, and supersolvable intermediate-ideal theorem.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_06797

universe u v w

/-! ### 1. Lower central series ideals, derived series, solvability, and supersolvability -/

section SeriesDefs

variable (R : Type u) (L : Type v) [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- The `k`-th term of the lower central series bundled as a two-sided `Ideal R L`. -/
@[expose] def lowerCentralSeriesIdeal (k : ℕ) : Ideal R L where
  toSubmodule := RightLeibnizAlgebra.lowerCentralSeries R L k
  lie_mem_left' := by
    intro x y hx
    exact RightLeibnizAlgebra.lowerCentralSeries_succ_le k
      (RightLeibnizAlgebra.lie_mem_bracketSubmodule hx Submodule.mem_top)
  lie_mem_right' := by
    intro x y hy
    have hle := RightLeibnizAlgebra.bracketSubmodule_lowerCentralSeries_le (R := R) (A := L) 0 k
    rw [Nat.zero_add] at hle
    exact RightLeibnizAlgebra.lowerCentralSeries_succ_le k
      (hle (RightLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top hy))

/-- The derived ideal `L^2 = [L, L]` as a two-sided `Ideal R L`. -/
@[expose] def derivedIdeal : Ideal R L := lowerCentralSeriesIdeal R L 1

/-- 1-indexed lower central power `L^i := lowerCentralSeries R L (i - 1)`, matching the paper's
convention `L^1 = L` and `L^{i+1} = [L^i, L]`. -/
@[expose] def lowerPower (i : ℕ) : Submodule R L :=
  RightLeibnizAlgebra.lowerCentralSeries R L (i - 1)

/-- 0-indexed derived series `L^{(0)} = ⊤`, `L^{(k+1)} = [L^{(k)}, L^{(k)}]`. -/
@[expose] def derivedSeries : ℕ → Submodule R L
  | 0 => ⊤
  | k + 1 => RightLeibnizAlgebra.bracketSubmodule R L (derivedSeries k) (derivedSeries k)

/-- Each term of `derivedSeries R L` bundled as a two-sided ideal of `L`. -/
@[expose] def derivedSeriesIdeal : ℕ → Ideal R L
  | 0 => ⊤
  | k + 1 => (derivedSeriesIdeal k).derived

/-- A right Leibniz `R`-algebra `L` is solvable if `derivedSeries R L k = ⊥` for some `k`. -/
@[expose] def IsSolvable : Prop := ∃ k : ℕ, derivedSeries R L k = ⊥

end SeriesDefs

section SeriesProps

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

@[simp] theorem lowerCentralSeriesIdeal_toSubmodule (k : ℕ) :
    (lowerCentralSeriesIdeal R L k).toSubmodule =
      RightLeibnizAlgebra.lowerCentralSeries R L k := rfl

@[simp] theorem derivedIdeal_toSubmodule :
    (derivedIdeal R L).toSubmodule = RightLeibnizAlgebra.lowerCentralSeries R L 1 := rfl

theorem lie_mem_derivedIdeal (x y : L) : ⁅x, y⁆ ∈ derivedIdeal R L :=
  RightLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top

theorem leibnizKernel_le_derivedIdeal : leibnizKernel R L ≤ derivedIdeal R L :=
  leibnizKernel_le_iff.mpr fun x ↦ lie_mem_derivedIdeal x x

/-- Any subalgebra containing `L^2` is a two-sided ideal of `L`. -/
@[expose] def Ideal.ofDerivedLe (S : Subalgebra R L)
    (h : RightLeibnizAlgebra.lowerCentralSeries R L 1 ≤ S.toSubmodule) : Ideal R L where
  toSubmodule := S.toSubmodule
  lie_mem_left' := by intro x y _; exact h (lie_mem_derivedIdeal x y)
  lie_mem_right' := by intro x y _; exact h (lie_mem_derivedIdeal x y)

@[simp] theorem Ideal.ofDerivedLe_toSubmodule (S : Subalgebra R L) (h) :
    (Ideal.ofDerivedLe S h).toSubmodule = S.toSubmodule := rfl
@[simp] theorem Ideal.ofDerivedLe_toSubalgebra (S : Subalgebra R L) (h) :
    (Ideal.ofDerivedLe S h).toSubalgebra = S := rfl

/-- `Z(L) ⊓ L^2` is always contained in the Frattini ideal `φ(L)`. -/
theorem center_inf_derived_le_frattiniIdeal :
    centerIdeal R L ⊓ derivedIdeal R L ≤ frattiniIdeal R L := by
  rw [le_frattiniIdeal_iff]
  intro M hM
  by_cases hZM : (centerIdeal R L).toSubalgebra ≤ M
  · exact le_trans inf_le_left (Subalgebra.toSubmodule_le_toSubmodule.mpr hZM)
  · have hlt : M < M ⊔ (centerIdeal R L).toSubalgebra :=
      lt_of_le_of_ne le_sup_left (fun heq ↦ hZM (heq ▸ le_sup_right))
    have htop : M.toSubmodule ⊔ RightLeibnizAlgebra.center R L = ⊤ := by
      rw [← centerIdeal_toSubmodule, ← Subalgebra.sup_ideal_toSubmodule, hM.2 _ hlt,
        Subalgebra.top_toSubmodule]
    have hL2 : RightLeibnizAlgebra.lowerCentralSeries R L 1 ≤ M.toSubmodule := by
      rw [RightLeibnizAlgebra.lowerCentralSeries_succ, RightLeibnizAlgebra.lowerCentralSeries_zero,
        ← htop, RightLeibnizAlgebra.bracketSubmodule_le_iff]
      intro x hx y hy
      obtain ⟨m₁, hm₁, z₁, hz₁, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨m₂, hm₂, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hy
      rw [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add, hz₁.1 (m₂ + z₂), hz₂.2 m₁,
        add_zero, add_zero]
      exact M.lie_mem hm₁ hm₂
    exact le_trans inf_le_right hL2

@[simp] theorem lowerPower_one : lowerPower R L 1 = ⊤ := rfl
@[simp] theorem lowerPower_two :
    lowerPower R L 2 = RightLeibnizAlgebra.lowerCentralSeries R L 1 := rfl
theorem lowerPower_succ_of_one_le {i : ℕ} (hi : 1 ≤ i) :
    lowerPower R L (i + 1) =
      RightLeibnizAlgebra.bracketSubmodule R L (lowerPower R L i) ⊤ := by
  rw [lowerPower, lowerPower, Nat.add_sub_cancel]
  have h1 : i - 1 + 1 = i := Nat.sub_add_cancel hi
  conv_lhs => rw [← h1, RightLeibnizAlgebra.lowerCentralSeries_succ]
theorem lowerPower_antitone : Antitone (lowerPower R L) :=
  fun _ _ h ↦ RightLeibnizAlgebra.lowerCentralSeries_antitone (Nat.sub_le_sub_right h 1)

/-- Pushforward of `bracketSubmodule` along any `RightLeibnizHom`. -/
theorem map_bracketSubmodule {L₂ : Type w} [RightLeibnizRing L₂] [RightLeibnizAlgebra R L₂]
    (f : RightLeibnizHom R L L₂) (U V : Submodule R L) :
    (RightLeibnizAlgebra.bracketSubmodule R L U V).map f.toLinearMap =
      RightLeibnizAlgebra.bracketSubmodule R L₂ (U.map f.toLinearMap) (V.map f.toLinearMap) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap, RightLeibnizAlgebra.bracketSubmodule_le_iff]
    intro u hu v hv
    change f ⁅u, v⁆ ∈
      RightLeibnizAlgebra.bracketSubmodule R L₂ (U.map f.toLinearMap) (V.map f.toLinearMap)
    rw [f.map_lie]
    exact RightLeibnizAlgebra.lie_mem_bracketSubmodule
      (Submodule.mem_map_of_mem hu) (Submodule.mem_map_of_mem hv)
  · rw [RightLeibnizAlgebra.bracketSubmodule_le_iff]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact ⟨⁅u, v⁆, RightLeibnizAlgebra.lie_mem_bracketSubmodule hu hv, f.map_lie u v⟩

theorem map_lowerCentralSeries_of_surjective {L₂ : Type w} [RightLeibnizRing L₂]
    [RightLeibnizAlgebra R L₂] {f : RightLeibnizHom R L L₂} (hf : Function.Surjective f) (k : ℕ) :
    (RightLeibnizAlgebra.lowerCentralSeries R L k).map f.toLinearMap =
      RightLeibnizAlgebra.lowerCentralSeries R L₂ k := by
  have htop : (⊤ : Submodule R L).map f.toLinearMap = ⊤ :=
    Submodule.eq_top_iff'.mpr fun y ↦ by obtain ⟨x, rfl⟩ := hf y; exact ⟨x, trivial, rfl⟩
  induction k with
  | zero => exact htop
  | succ k ih =>
    rw [RightLeibnizAlgebra.lowerCentralSeries_succ, map_bracketSubmodule, ih, htop,
      RightLeibnizAlgebra.lowerCentralSeries_succ]

@[simp] theorem derivedSeries_zero : derivedSeries R L 0 = ⊤ := rfl
@[simp] theorem derivedSeries_succ (k : ℕ) :
    derivedSeries R L (k + 1) =
      RightLeibnizAlgebra.bracketSubmodule R L (derivedSeries R L k) (derivedSeries R L k) := rfl
theorem derivedSeries_one_eq_lowerCentralSeries_one :
    derivedSeries R L 1 = RightLeibnizAlgebra.lowerCentralSeries R L 1 := rfl

@[simp] theorem derivedSeriesIdeal_toSubmodule (k : ℕ) :
    (derivedSeriesIdeal R L k).toSubmodule = derivedSeries R L k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [derivedSeriesIdeal, ih]

theorem derivedSeries_succ_le (k : ℕ) : derivedSeries R L (k + 1) ≤ derivedSeries R L k := by
  rw [← derivedSeriesIdeal_toSubmodule, ← derivedSeriesIdeal_toSubmodule]
  exact Ideal.toSubmodule_le_toSubmodule.mpr (derivedSeriesIdeal R L k).derived_le

theorem derivedSeries_antitone : Antitone (derivedSeries R L) :=
  antitone_nat_of_succ_le derivedSeries_succ_le

theorem derivedSeries_le_lowerCentralSeries (k : ℕ) :
    derivedSeries R L k ≤ RightLeibnizAlgebra.lowerCentralSeries R L k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact RightLeibnizAlgebra.bracketSubmodule_mono ih le_top

theorem map_derivedSeries_le {L₂ : Type w} [RightLeibnizRing L₂] [RightLeibnizAlgebra R L₂]
    (f : RightLeibnizHom R L L₂) (k : ℕ) :
    (derivedSeries R L k).map f.toLinearMap ≤ derivedSeries R L₂ k := by
  induction k with
  | zero => exact le_top
  | succ k ih => rw [derivedSeries_succ, map_bracketSubmodule]; exact
      RightLeibnizAlgebra.bracketSubmodule_mono ih ih

theorem map_derivedSeries_of_surjective {L₂ : Type w} [RightLeibnizRing L₂]
    [RightLeibnizAlgebra R L₂] {f : RightLeibnizHom R L L₂} (hf : Function.Surjective f) (k : ℕ) :
    (derivedSeries R L k).map f.toLinearMap = derivedSeries R L₂ k := by
  induction k with
  | zero =>
    exact Submodule.eq_top_iff'.mpr fun y ↦ by obtain ⟨x, rfl⟩ := hf y; exact ⟨x, trivial, rfl⟩
  | succ k ih => rw [derivedSeries_succ, map_bracketSubmodule, ih, derivedSeries_succ]

@[simp] theorem derivedSeriesIdeal_map_mkQ (J : Ideal R L) (k : ℕ) :
    (derivedSeriesIdeal R L k).map J.mkQ = derivedSeriesIdeal R (L ⧸ J.toSubmodule) k := by
  rw [← Ideal.toSubmodule_inj, Ideal.map_toSubmodule_of_surjective J.mkQ_surjective,
    derivedSeriesIdeal_toSubmodule, derivedSeriesIdeal_toSubmodule]
  exact map_derivedSeries_of_surjective J.mkQ_surjective k

theorem isSolvable_def : IsSolvable R L ↔ ∃ k : ℕ, derivedSeries R L k = ⊥ := Iff.rfl

/-- Every nilpotent right Leibniz algebra is solvable. -/
theorem isSolvable_of_isNilpotent
    (h : RightLeibnizAlgebra.IsNilpotent R L) : IsSolvable R L := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, le_bot_iff.mp (hk ▸ derivedSeries_le_lowerCentralSeries k)⟩

/-- Subalgebras of a solvable right Leibniz algebra are solvable. -/
theorem IsSolvable.subalgebra (h : IsSolvable R L) (S : Subalgebra R L) : IsSolvable R ↥S := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, le_bot_iff.mp fun x hx ↦ ?_⟩
  have hmem : S.incl x ∈ derivedSeries R L k :=
    map_derivedSeries_le S.incl k (Submodule.mem_map_of_mem hx)
  rw [hk, Submodule.mem_bot] at hmem
  exact (Submodule.mem_bot R).mpr (S.incl_injective hmem)

/-- Surjective homomorphic images of a solvable right Leibniz algebra are solvable. -/
theorem IsSolvable.of_surjective {L₂ : Type w} [RightLeibnizRing L₂] [RightLeibnizAlgebra R L₂]
    {f : RightLeibnizHom R L L₂} (hf : Function.Surjective f) (h : IsSolvable R L) :
    IsSolvable R L₂ := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [← map_derivedSeries_of_surjective hf k, hk, Submodule.map_bot]⟩

/-- Quotients of a solvable right Leibniz algebra are solvable. -/
theorem IsSolvable.quotient (h : IsSolvable R L) (J : Ideal R L) :
    IsSolvable R (L ⧸ J.toSubmodule) :=
  h.of_surjective J.mkQ_surjective

/-- Solvability is closed under extensions by ideals. -/
theorem isSolvable_of_ideal_and_quotient {J : Ideal R L} (hJ : IsSolvable R ↥J.toSubalgebra)
    (hQ : IsSolvable R (L ⧸ J.toSubmodule)) : IsSolvable R L := by
  obtain ⟨m, hm⟩ := hQ
  obtain ⟨n, hn⟩ := hJ
  have hleJ : derivedSeries R L m ≤ J.toSubmodule := by
    intro x hx
    have hmem : J.mkQ x ∈ (⊥ : Submodule R (L ⧸ J.toSubmodule)) := by
      rw [← hm, ← map_derivedSeries_of_surjective J.mkQ_surjective m]
      exact Submodule.mem_map_of_mem hx
    exact (J.mkQ_eq_zero_iff).mp ((Submodule.mem_bot R).mp hmem)
  let inclA : RightLeibnizHom R ↥J.toSubalgebra L := J.toSubalgebra.incl
  have hstep : ∀ t : ℕ,
      derivedSeries R L (m + t) ≤ (derivedSeries R ↥J.toSubalgebra t).map inclA.toLinearMap := by
    intro t
    induction t with
    | zero =>
      rw [Nat.add_zero, derivedSeries_zero]
      intro x hx
      exact ⟨⟨x, hleJ hx⟩, trivial, rfl⟩
    | succ t ih =>
      rw [Nat.add_succ, derivedSeries_succ, derivedSeries_succ, map_bracketSubmodule inclA]
      exact RightLeibnizAlgebra.bracketSubmodule_mono ih ih
  exact ⟨m + n, le_bot_iff.mp (by simpa [hn] using hstep n)⟩

/-- Every minimal ideal of a solvable right Leibniz algebra is abelian. -/
theorem minimal_ideal_isAbelian_of_isSolvable {J : Ideal R L} (hsolv : IsSolvable R L)
    (hmin : J.IsMinimal) : J.IsAbelian := by
  rw [← Ideal.derived_eq_bot_iff]
  rcases hmin.eq_bot_or_eq J.derived_le with hbot | heq
  · exact hbot
  · exfalso
    have hall : ∀ k : ℕ, J.toSubmodule ≤ derivedSeries R L k := by
      intro k
      induction k with
      | zero => exact le_top
      | succ k ih =>
        rw [derivedSeries_succ, ← heq, Ideal.derived_toSubmodule]
        exact RightLeibnizAlgebra.bracketSubmodule_mono ih ih
    obtain ⟨k, hk⟩ := hsolv
    exact hmin.1 (Ideal.toSubmodule_inj.mp (le_bot_iff.mp (hk ▸ hall k)))

end SeriesProps

section MinimalIdealField

variable {F : Type u} {L : Type v} [Field F] [RightLeibnizRing L] [RightLeibnizAlgebra F L]
  [FiniteDimensional F L]

/-- Over a field, every nonzero ideal of a finite-dimensional right Leibniz algebra contains a
minimal ideal of `L`. -/
theorem exists_isMinimal_ideal_le_of_ne_bot {K : Ideal F L} (hK : K ≠ ⊥) :
    ∃ J : Ideal F L, J ≤ K ∧ J.IsMinimal := by
  let S : Set ℕ := {d : ℕ | ∃ J : Ideal F L, J ≤ K ∧ J ≠ ⊥ ∧ Module.finrank F ↥J.toSubmodule = d}
  have hne : S.Nonempty := ⟨Module.finrank F ↥K.toSubmodule, K, le_rfl, hK, rfl⟩
  obtain ⟨J, hJK, hJne, _⟩ := Nat.sInf_mem hne
  refine ⟨J, hJK, Ideal.isMinimal_iff.mpr ⟨hJne, fun I hIJ ↦ ?_⟩⟩
  by_contra hIne
  have hlt : Module.finrank F ↥I.toSubmodule < Module.finrank F ↥J.toSubmodule :=
    Submodule.finrank_lt_finrank_of_lt (Ideal.toSubmodule_lt_toSubmodule.mpr hIJ)
  have hge : sInf S ≤ Module.finrank F ↥I.toSubmodule :=
    Nat.sInf_le (s := S) ⟨I, le_trans hIJ.le hJK, hIne, rfl⟩
  omega

theorem exists_isMinimal_ideal [Nontrivial L] :
    ∃ J : Ideal F L, J.IsMinimal := by
  have htop : (⊤ : Ideal F L) ≠ ⊥ := by
    intro h
    obtain ⟨x, y, hxy⟩ := exists_pair_ne L
    have hx : x = 0 := Ideal.mem_bot.mp (h ▸ Ideal.mem_top x)
    have hy : y = 0 := Ideal.mem_bot.mp (h ▸ Ideal.mem_top y)
    exact hxy (hx.trans hy.symm)
  obtain ⟨J, _, hJ⟩ := exists_isMinimal_ideal_le_of_ne_bot htop
  exact ⟨J, hJ⟩

end MinimalIdealField

section SupersolvableDef

/-- Supersolvability of a finite-dimensional right Leibniz algebra `L` over a field `F`: existence
of an ideal flag `0 = L_0 ⊂ L_1 ⊂ ⋯ ⊂ L_n = L` with `dim L_i = i`. -/
@[expose] def IsSupersolvable (F : Type u) (L : Type v) [Field F] [RightLeibnizRing L]
    [RightLeibnizAlgebra F L] : Prop :=
  FiniteDimensional F L ∧
    ∃ f : Fin (Module.finrank F L + 1) → Ideal F L,
      Monotone f ∧ ∀ i : Fin (Module.finrank F L + 1), Module.finrank F ↥(f i).toSubmodule = i.val

end SupersolvableDef

section SupersolvableProps

variable {F : Type u} {L : Type v} [Field F] [RightLeibnizRing L] [RightLeibnizAlgebra F L]

theorem isSupersolvable_def :
    IsSupersolvable F L ↔
      FiniteDimensional F L ∧
        ∃ f : Fin (Module.finrank F L + 1) → Ideal F L, Monotone f ∧
          ∀ i : Fin (Module.finrank F L + 1), Module.finrank F ↥(f i).toSubmodule = i.val :=
  Iff.rfl

theorem IsSupersolvable.finiteDimensional (hsup : IsSupersolvable F L) :
    FiniteDimensional F L := hsup.1

/-- Every supersolvable right Leibniz algebra is solvable. -/
theorem IsSupersolvable.isSolvable (hsup : IsSupersolvable F L) : IsSolvable F L := by
  let n := Module.finrank F L
  obtain ⟨hfd, f, hmono, hdim⟩ := hsup
  have hf0 : f 0 = ⊥ := by
    rw [← Ideal.toSubmodule_inj, Ideal.bot_toSubmodule]
    exact Submodule.finrank_eq_zero.mp (hdim 0)
  have hflast : f (Fin.last n) = ⊤ := by
    rw [← Ideal.toSubmodule_inj, Ideal.top_toSubmodule]
    exact Submodule.eq_top_of_finrank_eq (hdim (Fin.last n))
  have hstep : ∀ i : Fin n, (f i.succ).derived ≤ f i.castSucc := by
    intro i
    have hle : (f i.castSucc).toSubmodule ≤ (f i.succ).toSubmodule :=
      Ideal.toSubmodule_le_toSubmodule.mpr (hmono (Fin.castSucc_le_succ i))
    have hlt : ¬ ((f i.succ).toSubmodule ≤ (f i.castSucc).toSubmodule) := by
      intro hge
      have heq := le_antisymm hge hle
      have hd1 := hdim i.succ
      have hd0 := hdim i.castSucc
      rw [heq, hd0, Fin.val_succ, Fin.val_castSucc] at hd1
      omega
    obtain ⟨v, hv1, hv0⟩ := Set.not_subset.mp hlt
    have hspan_gt : (f i.castSucc).toSubmodule < (f i.castSucc).toSubmodule ⊔ (F ∙ v) :=
      lt_of_le_of_ne le_sup_left (fun heq ↦ hv0 (heq ▸ Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self v)))
    have hspan_le : (f i.castSucc).toSubmodule ⊔ (F ∙ v) ≤ (f i.succ).toSubmodule :=
      sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hv1)
    have hspan_eq : (f i.castSucc).toSubmodule ⊔ (F ∙ v) = (f i.succ).toSubmodule := by
      apply Submodule.eq_of_le_of_finrank_eq hspan_le
      have hgt := Submodule.finrank_lt_finrank_of_lt hspan_gt
      have hle_dim := Submodule.finrank_mono hspan_le
      rw [hdim i.castSucc, Fin.val_castSucc] at hgt
      have hdsucc : Module.finrank F ↥(f i.succ).toSubmodule = i.val + 1 := by
        simpa [Fin.val_succ] using hdim i.succ
      omega
    have hvv : ⁅v, v⁆ ∈ f i.castSucc := by
      have hvv1 : ⁅v, v⁆ ∈ (f i.succ).toSubmodule := (f i.succ).lie_mem_left hv1
      rw [← hspan_eq, Submodule.mem_sup] at hvv1
      obtain ⟨u, hu, w, hw, huw⟩ := hvv1
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have h0 : ⁅v, ⁅v, v⁆⁆ = 0 := RightLeibnizRing.lie_lie_self v v
      rw [← huw, RightLeibnizRing.lie_add, RightLeibnizAlgebra.lie_smul, ← huw, smul_add,
        smul_smul] at h0
      have hc2 : (c * c) • v ∈ f i.castSucc := by
        have hmem : ⁅v, u⁆ + c • u ∈ f i.castSucc :=
          (f i.castSucc).add_mem ((f i.castSucc).lie_mem_right hu)
            ((f i.castSucc).smul_mem c hu)
        have hneg : (c * c) • v = -(⁅v, u⁆ + c • u) :=
          eq_neg_of_add_eq_zero_right (by simpa [add_assoc, add_comm] using h0)
        rw [hneg]
        exact (f i.castSucc).neg_mem hmem
      rcases eq_or_ne c 0 with rfl | hc
      · simpa [← huw] using hu
      · exfalso
        have hcc : c * c ≠ 0 := mul_ne_zero hc hc
        have hinv := (f i.castSucc).smul_mem (c * c)⁻¹ hc2
        rw [smul_smul, inv_mul_cancel₀ hcc, one_smul] at hinv
        exact hv0 hinv
    rw [← Ideal.toSubmodule_le_toSubmodule, Ideal.derived_toSubmodule, ← hspan_eq,
      RightLeibnizAlgebra.bracketSubmodule_le_iff]
    intro x hx y hy
    obtain ⟨u₁, hu₁, w₁, hw₁, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨u₂, hu₂, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hw₂
    rw [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add, RightLeibnizAlgebra.smul_lie,
      RightLeibnizRing.lie_add, RightLeibnizAlgebra.lie_smul, RightLeibnizAlgebra.lie_smul]
    exact (f i.castSucc).add_mem
      ((f i.castSucc).add_mem ((f i.castSucc).lie_mem_left hu₁)
        ((f i.castSucc).smul_mem c₂ ((f i.castSucc).lie_mem_left hu₁)))
      ((f i.castSucc).smul_mem c₁ ((f i.castSucc).add_mem ((f i.castSucc).lie_mem_right hu₂)
        ((f i.castSucc).smul_mem c₂ hvv)))
  have hchain : ∀ k : ℕ, (hk : k ≤ n) →
      derivedSeries F L k ≤ (f ⟨n - k, by omega⟩).toSubmodule := by
    intro k hk
    induction k with
    | zero =>
      have hlast : (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := rfl
      rw [derivedSeries_zero, hlast, hflast, Ideal.top_toSubmodule]
    | succ k ih =>
      let idx : Fin n := ⟨n - (k + 1), by omega⟩
      have hsucc : idx.succ = ⟨n - k, by omega⟩ := by ext; simp [idx]; omega
      have hcast : idx.castSucc = ⟨n - (k + 1), by omega⟩ := rfl
      rw [derivedSeries_succ, ← hcast]
      refine le_trans (RightLeibnizAlgebra.bracketSubmodule_mono (ih (by omega)) (ih (by omega))) ?_
      rw [← hsucc, ← Ideal.derived_toSubmodule]
      exact Ideal.toSubmodule_le_toSubmodule.mpr (hstep idx)
  refine ⟨n, le_bot_iff.mp ?_⟩
  have hzero : (⟨n - n, by omega⟩ : Fin (n + 1)) = 0 := by ext; simp
  simpa [hzero, hf0] using hchain n le_rfl

/-- Supersolvable intermediate-ideal lemma: between any two ideals `J < K` in a supersolvable right
Leibniz algebra, there exists an ideal `C` with `J < C ≤ K` and `dim C = dim J + 1`. -/
theorem IsSupersolvable.exists_ideal_finrank_eq_succ (hsup : IsSupersolvable F L)
    {J K : Ideal F L} (hJK : J < K) :
    ∃ C : Ideal F L, J < C ∧ C ≤ K ∧
      Module.finrank F ↥C.toSubmodule = Module.finrank F ↥J.toSubmodule + 1 := by
  let n := Module.finrank F L
  obtain ⟨hfd, f, hmono, hdim⟩ := hsup
  let g : Fin (n + 1) → Ideal F L := fun i ↦ J ⊔ (K ⊓ f i)
  have hf0 : f 0 = ⊥ := by
    rw [← Ideal.toSubmodule_inj, Ideal.bot_toSubmodule]
    exact Submodule.finrank_eq_zero.mp (hdim 0)
  have hflast : f (Fin.last n) = ⊤ := by
    rw [← Ideal.toSubmodule_inj, Ideal.top_toSubmodule]
    exact Submodule.eq_top_of_finrank_eq (hdim (Fin.last n))
  have hg0 : g 0 = J := by simp [g, hf0]
  have hglast : g (Fin.last n) = K := by simp [g, hflast, sup_eq_right.mpr hJK.le]
  have hgstep : ∀ i : Fin n,
      Module.finrank F ↥(g i.succ).toSubmodule ≤
        Module.finrank F ↥(g i.castSucc).toSubmodule + 1 := by
    intro i
    have hfi : f i.castSucc ≤ f i.succ := hmono (Fin.castSucc_le_succ i)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (K ⊓ f i.succ).toSubmodule (f i.castSucc).toSubmodule
    have h1_inf : (K ⊓ f i.succ).toSubmodule ⊓ (f i.castSucc).toSubmodule =
        (K ⊓ f i.castSucc).toSubmodule := by
      rw [← Ideal.inf_toSubmodule, inf_assoc, inf_eq_right.mpr hfi]
    have h1_sup : Module.finrank F ↥((K ⊓ f i.succ).toSubmodule ⊔ (f i.castSucc).toSubmodule) ≤
        i.val + 1 := by
      have hle : (K ⊓ f i.succ).toSubmodule ⊔ (f i.castSucc).toSubmodule ≤ (f i.succ).toSubmodule :=
        sup_le inf_le_right (Ideal.toSubmodule_le_toSubmodule.mpr hfi)
      simpa [hdim i.succ] using Submodule.finrank_mono hle
    rw [h1_inf, hdim i.castSucc, Fin.val_castSucc] at h1
    have hKstep : Module.finrank F ↥(K ⊓ f i.succ).toSubmodule ≤
        Module.finrank F ↥(K ⊓ f i.castSucc).toSubmodule + 1 := by omega
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq
      (g i.castSucc).toSubmodule (K ⊓ f i.succ).toSubmodule
    have h2_sup : (g i.castSucc).toSubmodule ⊔ (K ⊓ f i.succ).toSubmodule =
        (g i.succ).toSubmodule := by
      simp only [g, ← Ideal.sup_toSubmodule, sup_assoc]
      congr 2
      exact sup_eq_right.mpr (inf_le_inf_left K hfi)
    have h2_inf : Module.finrank F ↥(K ⊓ f i.castSucc).toSubmodule ≤
        Module.finrank F ↥((g i.castSucc).toSubmodule ⊓ (K ⊓ f i.succ).toSubmodule) := by
      apply Submodule.finrank_mono
      exact le_inf (le_sup_right : (K ⊓ f i.castSucc).toSubmodule ≤ (g i.castSucc).toSubmodule)
        (Ideal.toSubmodule_le_toSubmodule.mpr (inf_le_inf_left K hfi))
    rw [h2_sup] at h2
    omega
  have hlt_dim : Module.finrank F ↥J.toSubmodule < Module.finrank F ↥K.toSubmodule :=
    Submodule.finrank_lt_finrank_of_lt (Ideal.toSubmodule_lt_toSubmodule.mpr hJK)
  have hex : ∀ m : ℕ, (hm : m ≤ n) →
      Module.finrank F ↥J.toSubmodule + 1 ≤ Module.finrank F ↥(g ⟨m, by omega⟩).toSubmodule →
      ∃ i : Fin (n + 1),
        Module.finrank F ↥(g i).toSubmodule = Module.finrank F ↥J.toSubmodule + 1 := by
    intro m hm hge
    induction m with
    | zero =>
      have h0 : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
      rw [h0, hg0] at hge; omega
    | succ m ih =>
      by_cases hprev : Module.finrank F ↥J.toSubmodule + 1 ≤
          Module.finrank F ↥(g ⟨m, by omega⟩).toSubmodule
      · exact ih (by omega) hprev
      · refine ⟨⟨m + 1, by omega⟩, ?_⟩
        have hst := hgstep ⟨m, by omega⟩
        change Module.finrank F ↥(g ⟨m + 1, by omega⟩).toSubmodule ≤
          Module.finrank F ↥(g ⟨m, by omega⟩).toSubmodule + 1 at hst
        omega
  have hlast_dim : Module.finrank F ↥J.toSubmodule + 1 ≤
      Module.finrank F ↥(g ⟨n, by omega⟩).toSubmodule := by
    have hn : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := rfl
    rw [hn, hglast]; exact hlt_dim
  obtain ⟨i, hi⟩ := hex n le_rfl hlast_dim
  refine ⟨g i, lt_of_le_of_ne le_sup_left ?_, sup_le hJK.le inf_le_left, hi⟩
  intro heq
  rw [← heq] at hi
  omega

end SupersolvableProps

/-! ### 2. Nilpotent ideals, nilradical, and Barnes's lemma -/

section NilradicalAndBarnes

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- A two-sided ideal `J` is nilpotent if `↥J.toSubalgebra` is a nilpotent right Leibniz algebra. -/
@[expose] def Ideal.IsNilpotent (J : Ideal R L) : Prop :=
  RightLeibnizAlgebra.IsNilpotent R ↥J.toSubalgebra

private theorem map_incl_top (J : Ideal R L) :
    (⊤ : Submodule R ↥J.toSubalgebra).map J.toSubalgebra.incl.toLinearMap = J.toSubmodule := by
  ext x
  exact ⟨fun ⟨a, _, ha⟩ ↦ ha ▸ a.2, fun hx ↦ ⟨⟨x, hx⟩, trivial, rfl⟩⟩

private theorem idealLCS_lie_mem_left_aux (J : Ideal R L) (K : Ideal R L)
    {w z : L} (hw : w ∈ RightLeibnizAlgebra.bracketSubmodule R L K.toSubmodule J.toSubmodule) :
    ⁅w, z⁆ ∈ RightLeibnizAlgebra.bracketSubmodule R L K.toSubmodule J.toSubmodule := by
  change w ∈ Submodule.span R _ at hw
  refine Submodule.span_induction (p := fun a _ ↦
    ⁅a, z⁆ ∈ RightLeibnizAlgebra.bracketSubmodule R L K.toSubmodule J.toSubmodule)
    ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    rw [RightLeibnizRing.lie_right_leibniz]
    exact Submodule.add_mem _
      (RightLeibnizAlgebra.lie_mem_bracketSubmodule (K.lie_mem_left hu) hv)
      (RightLeibnizAlgebra.lie_mem_bracketSubmodule hu (J.lie_mem_left hv))
  · rw [RightLeibnizRing.zero_lie]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [RightLeibnizRing.add_lie]; exact Submodule.add_mem _ ha hb
  · intro r a _ ha; rw [RightLeibnizAlgebra.smul_lie]; exact Submodule.smul_mem _ r ha

private theorem idealLCS_lie_mem_right_aux (J : Ideal R L) (K : Ideal R L)
    (hJK : RightLeibnizAlgebra.bracketSubmodule R L J.toSubmodule K.toSubmodule ≤
      RightLeibnizAlgebra.bracketSubmodule R L K.toSubmodule J.toSubmodule)
    {z w : L} (hw : w ∈ RightLeibnizAlgebra.bracketSubmodule R L K.toSubmodule J.toSubmodule) :
    ⁅z, w⁆ ∈ RightLeibnizAlgebra.bracketSubmodule R L K.toSubmodule J.toSubmodule := by
  change w ∈ Submodule.span R _ at hw
  refine Submodule.span_induction (p := fun a _ ↦
    ⁅z, a⁆ ∈ RightLeibnizAlgebra.bracketSubmodule R L K.toSubmodule J.toSubmodule)
    ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    rw [RightLeibnizRing.lie_leibniz]
    exact Submodule.sub_mem _
      (RightLeibnizAlgebra.lie_mem_bracketSubmodule (K.lie_mem_right hu) hv)
      (hJK (RightLeibnizAlgebra.lie_mem_bracketSubmodule (J.lie_mem_right hv) hu))
  · rw [RightLeibnizRing.lie_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [RightLeibnizRing.lie_add]; exact Submodule.add_mem _ ha hb
  · intro r a _ ha; rw [RightLeibnizAlgebra.lie_smul]; exact Submodule.smul_mem _ r ha

theorem map_incl_lowerCentralSeries_succ_le (J : Ideal R L) (m : ℕ) :
    RightLeibnizAlgebra.bracketSubmodule R L J.toSubmodule
        ((RightLeibnizAlgebra.lowerCentralSeries R ↥J.toSubalgebra m).map
          J.toSubalgebra.incl.toLinearMap) ≤
      RightLeibnizAlgebra.bracketSubmodule R L
        ((RightLeibnizAlgebra.lowerCentralSeries R ↥J.toSubalgebra m).map
          J.toSubalgebra.incl.toLinearMap) J.toSubmodule := by
  rw [← map_incl_top J, ← map_bracketSubmodule, ← map_bracketSubmodule]
  apply Submodule.map_mono
  have hle := RightLeibnizAlgebra.bracketSubmodule_lowerCentralSeries_le
    (R := R) (A := ↥J.toSubalgebra) 0 m
  simpa using hle

/-- Auxiliary builder for `idealLowerCentralSeries`. -/
@[expose] def idealLCSAux (J : Ideal R L) :
    ∀ m : ℕ, { K : Ideal R L // K.toSubmodule =
      (RightLeibnizAlgebra.lowerCentralSeries R ↥J.toSubalgebra m).map
        J.toSubalgebra.incl.toLinearMap }
  | 0 => ⟨J, by rw [RightLeibnizAlgebra.lowerCentralSeries_zero, map_incl_top J]⟩
  | m + 1 =>
    let K := (idealLCSAux J m).1
    have hK : K.toSubmodule =
        (RightLeibnizAlgebra.lowerCentralSeries R ↥J.toSubalgebra m).map
          J.toSubalgebra.incl.toLinearMap := (idealLCSAux J m).2
    have hJK : RightLeibnizAlgebra.bracketSubmodule R L J.toSubmodule K.toSubmodule ≤
        RightLeibnizAlgebra.bracketSubmodule R L K.toSubmodule J.toSubmodule := by
      rw [hK]; exact map_incl_lowerCentralSeries_succ_le J m
    let K' : Ideal R L :=
      { toSubmodule := RightLeibnizAlgebra.bracketSubmodule R L K.toSubmodule J.toSubmodule
        lie_mem_left' := by intro w z hw; exact idealLCS_lie_mem_left_aux J K hw
        lie_mem_right' := by intro z w hw; exact idealLCS_lie_mem_right_aux J K hJK hw }
    have hK' : K'.toSubmodule =
        (RightLeibnizAlgebra.lowerCentralSeries R ↥J.toSubalgebra (m + 1)).map
          J.toSubalgebra.incl.toLinearMap := by
      change RightLeibnizAlgebra.bracketSubmodule R L K.toSubmodule J.toSubmodule = _
      rw [RightLeibnizAlgebra.lowerCentralSeries_succ, map_bracketSubmodule, hK, map_incl_top J]
    ⟨K', hK'⟩

/-- Each term of the lower central series of an ideal `J` is itself a two-sided ideal of the
ambient right Leibniz algebra `L`. -/
@[expose] def idealLowerCentralSeries (J : Ideal R L) (m : ℕ) : Ideal R L :=
  (idealLCSAux J m).1

@[simp] theorem idealLowerCentralSeries_zero (J : Ideal R L) : idealLowerCentralSeries J 0 = J :=
  rfl

@[simp] theorem idealLowerCentralSeries_succ_toSubmodule (J : Ideal R L) (m : ℕ) :
    (idealLowerCentralSeries J (m + 1)).toSubmodule =
      RightLeibnizAlgebra.bracketSubmodule R L
        (idealLowerCentralSeries J m).toSubmodule J.toSubmodule :=
  rfl

private theorem map_incl_lowerCentralSeries_eq (J : Ideal R L) (m : ℕ) :
    (RightLeibnizAlgebra.lowerCentralSeries R ↥J.toSubalgebra m).map
      J.toSubalgebra.incl.toLinearMap = (idealLowerCentralSeries J m).toSubmodule :=
  (idealLCSAux J m).2.symm

theorem Ideal.isNilpotent_iff {J : Ideal R L} :
    J.IsNilpotent ↔ ∃ m : ℕ, idealLowerCentralSeries J m = ⊥ := by
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩⟩
  · rw [← Ideal.toSubmodule_inj, ← map_incl_lowerCentralSeries_eq J m, hm, Submodule.map_bot,
      Ideal.bot_toSubmodule]
  · refine le_bot_iff.mp fun x hx ↦ ?_
    have hmem : J.toSubalgebra.incl x ∈ (idealLowerCentralSeries J m).toSubmodule := by
      rw [← map_incl_lowerCentralSeries_eq J m]
      exact Submodule.mem_map_of_mem hx
    rw [hm, Ideal.bot_toSubmodule, Submodule.mem_bot] at hmem
    exact (Submodule.mem_bot R).mpr (J.toSubalgebra.incl_injective hmem)

@[simp] theorem Ideal.isNilpotent_bot : (⊥ : Ideal R L).IsNilpotent :=
  Ideal.isNilpotent_iff.mpr ⟨0, idealLowerCentralSeries_zero ⊥⟩

theorem Ideal.IsNilpotent.mono {I₁ I₂ : Ideal R L} (h : I₁ ≤ I₂) (h₂ : I₂.IsNilpotent) :
    I₁.IsNilpotent := by
  rw [Ideal.isNilpotent_iff] at h₂ ⊢
  obtain ⟨m, hm⟩ := h₂
  have hle : ∀ k, (idealLowerCentralSeries I₁ k).toSubmodule ≤
      (idealLowerCentralSeries I₂ k).toSubmodule := by
    intro k
    induction k with
    | zero => simpa using (Ideal.toSubmodule_le_toSubmodule.mpr h)
    | succ k ih =>
      rw [idealLowerCentralSeries_succ_toSubmodule, idealLowerCentralSeries_succ_toSubmodule]
      exact RightLeibnizAlgebra.bracketSubmodule_mono ih h
  have hm0 : (idealLowerCentralSeries I₁ m).toSubmodule ≤ ⊥ := by
    have := hle m
    rw [hm, Ideal.bot_toSubmodule] at this
    exact this
  exact ⟨m, Ideal.toSubmodule_inj.mp (le_bot_iff.mp hm0)⟩

private def leftNormed : ∀ m : ℕ, (Fin (m + 1) → L) → L
  | 0, f => f 0
  | m + 1, f => ⁅leftNormed m (f ∘ Fin.castSucc), f (Fin.last (m + 1))⁆

private theorem idealLCS_le_span_leftNormed {J : Ideal R L} {S : Set L}
    (hS : J.toSubmodule ≤ Submodule.span R S) (m : ℕ) :
    (idealLowerCentralSeries J m).toSubmodule ≤
      Submodule.span R {w : L | ∃ f : Fin (m + 1) → L, (∀ i, f i ∈ S) ∧ leftNormed m f = w} := by
  induction m with
  | zero =>
    rw [idealLowerCentralSeries_zero]
    refine le_trans hS (Submodule.span_mono fun x hx ↦ ⟨fun _ ↦ x, fun _ ↦ hx, rfl⟩)
  | succ m ih =>
    rw [idealLowerCentralSeries_succ_toSubmodule, RightLeibnizAlgebra.bracketSubmodule_le_iff]
    intro u hu v hv
    have hu' := ih hu
    have hv' := hS hv
    refine Submodule.span_induction (p := fun x _ ↦
      ⁅x, v⁆ ∈ Submodule.span R
        {w : L | ∃ f : Fin (m + 2) → L, (∀ i, f i ∈ S) ∧ leftNormed (m + 1) f = w})
      ?_ ?_ ?_ ?_ hu'
    · rintro _ ⟨f, hfS, rfl⟩
      refine Submodule.span_induction (p := fun y _ ↦
        ⁅leftNormed m f, y⁆ ∈ Submodule.span R
          {w : L | ∃ g : Fin (m + 2) → L, (∀ i, g i ∈ S) ∧ leftNormed (m + 1) g = w})
        ?_ ?_ ?_ ?_ hv'
      · intro y hy
        refine Submodule.subset_span ⟨Fin.snoc f y, ?_, ?_⟩
        · intro i; refine Fin.lastCases (by simpa using hy) (fun j ↦ by simpa using hfS j) i
        · simp [leftNormed]
      · rw [RightLeibnizRing.lie_zero]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb; rw [RightLeibnizRing.lie_add]; exact Submodule.add_mem _ ha hb
      · intro r a _ ha; rw [RightLeibnizAlgebra.lie_smul]; exact Submodule.smul_mem _ r ha
    · rw [RightLeibnizRing.zero_lie]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [RightLeibnizRing.add_lie]; exact Submodule.add_mem _ ha hb
    · intro r a _ ha; rw [RightLeibnizAlgebra.smul_lie]; exact Submodule.smul_mem _ r ha

private theorem leftNormed_mem_lowerCentralSeries (I : Ideal R L) :
    ∀ (m a : ℕ) (f : Fin (m + 1) → L) [DecidablePred (· ∈ I)],
      a + 1 ≤ (Finset.univ.filter (fun i : Fin (m + 1) ↦ f i ∈ I)).card →
      leftNormed m f ∈ idealLowerCentralSeries I a
  | 0, a, f, _, hcard => by
    have hle : (Finset.univ.filter (fun i : Fin 1 ↦ f i ∈ I)).card ≤ 1 := by
      calc (Finset.univ.filter (fun i : Fin 1 ↦ f i ∈ I)).card
          ≤ (Finset.univ : Finset (Fin 1)).card := Finset.card_filter_le _ _
        _ = 1 := Fintype.card_fin 1
    have hc : a + 1 ≤ (Finset.univ.filter (fun i : Fin 1 ↦ f i ∈ I)).card := hcard
    have ha : a = 0 := by omega
    subst ha
    have hpos : 0 < (Finset.univ.filter (fun i : Fin 1 ↦ f i ∈ I)).card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    rw [idealLowerCentralSeries_zero]
    exact (Finset.mem_filter.mp hi).2
  | m + 1, a, f, inst, hcard => by
    have hsplit : (Finset.univ.filter (fun i : Fin (m + 2) ↦ f i ∈ I)).card =
        (Finset.univ.filter (fun j : Fin (m + 1) ↦ (f ∘ Fin.castSucc) j ∈ I)).card +
          (if f (Fin.last (m + 1)) ∈ I then 1 else 0) := by
      let s₁ := Finset.univ.filter (fun i : Fin (m + 2) ↦ f i ∈ I)
      let s₀ := Finset.univ.filter (fun j : Fin (m + 1) ↦ (f ∘ Fin.castSucc) j ∈ I)
      have hcard₀ : s₀.card = (s₀.map Fin.castSuccEmb).card := (Finset.card_map _).symm
      have heq_if : s₁ = if f (Fin.last (m + 1)) ∈ I then
          insert (Fin.last (m + 1)) (s₀.map Fin.castSuccEmb) else s₀.map Fin.castSuccEmb := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · by_cases hlast : f (Fin.last (m + 1)) ∈ I <;>
            simp [s₁, s₀, hlast]
        · intro j
          by_cases hlast : f (Fin.last (m + 1)) ∈ I <;>
            simp [s₁, s₀, hlast]
      rw [show (Finset.univ.filter (fun i : Fin (m + 2) ↦ f i ∈ I)).card = s₁.card from rfl,
        show (Finset.univ.filter (fun j : Fin (m + 1) ↦ (f ∘ Fin.castSucc) j ∈ I)).card =
          s₀.card from rfl, heq_if]
      split_ifs with hlast
      · rw [Finset.card_insert_of_notMem (by simp), ← hcard₀, add_comm]
      · rw [← hcard₀, add_zero]
    have hcard' : a + 1 ≤ (Finset.univ.filter (fun i : Fin (m + 2) ↦ f i ∈ I)).card := hcard
    rcases a with _ | a'
    · rw [idealLowerCentralSeries_zero]
      change ⁅leftNormed m (f ∘ Fin.castSucc), f (Fin.last (m + 1))⁆ ∈ I
      by_cases hlast : f (Fin.last (m + 1)) ∈ I
      · exact I.lie_mem_right hlast
      · simp only [hlast, ↓reduceIte, add_zero] at hsplit
        have hc0 : 0 + 1 ≤
            (Finset.univ.filter (fun j : Fin (m + 1) ↦ (f ∘ Fin.castSucc) j ∈ I)).card := by
          omega
        have hprev := leftNormed_mem_lowerCentralSeries I m 0 (f ∘ Fin.castSucc) hc0
        rw [idealLowerCentralSeries_zero] at hprev
        exact I.lie_mem_left hprev
    · by_cases hlast : f (Fin.last (m + 1)) ∈ I
      · simp only [hlast, ↓reduceIte] at hsplit
        have hc : a' + 1 ≤
            (Finset.univ.filter (fun j : Fin (m + 1) ↦ (f ∘ Fin.castSucc) j ∈ I)).card := by
          omega
        have hprev := leftNormed_mem_lowerCentralSeries I m a' (f ∘ Fin.castSucc) hc
        rw [← Ideal.mem_toSubmodule, idealLowerCentralSeries_succ_toSubmodule]
        exact RightLeibnizAlgebra.lie_mem_bracketSubmodule hprev hlast
      · simp only [hlast, ↓reduceIte, add_zero] at hsplit
        have hc : a' + 1 + 1 ≤
            (Finset.univ.filter (fun j : Fin (m + 1) ↦ (f ∘ Fin.castSucc) j ∈ I)).card := by
          omega
        exact (idealLowerCentralSeries I (a' + 1)).lie_mem_left
          (leftNormed_mem_lowerCentralSeries I m (a' + 1) (f ∘ Fin.castSucc) hc)

/-- The sum of two nilpotent ideals of a right Leibniz algebra is a nilpotent ideal. -/
theorem Ideal.IsNilpotent.sup {I₁ I₂ : Ideal R L} (h₁ : I₁.IsNilpotent) (h₂ : I₂.IsNilpotent) :
    (I₁ ⊔ I₂).IsNilpotent := by
  classical
  rw [Ideal.isNilpotent_iff] at h₁ h₂ ⊢
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  refine ⟨a + b, Ideal.toSubmodule_inj.mp (le_bot_iff.mp ?_)⟩
  have hspan : (I₁ ⊔ I₂).toSubmodule ≤ Submodule.span R ((I₁ : Set L) ∪ (I₂ : Set L)) := by
    rw [Ideal.sup_toSubmodule]
    exact sup_le (fun x hx ↦ Submodule.subset_span (Or.inl hx))
      (fun x hx ↦ Submodule.subset_span (Or.inr hx))
  refine le_trans (idealLCS_le_span_leftNormed hspan (a + b)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨f, hf, rfl⟩
  have huniv : (Finset.univ : Finset (Fin (a + b + 1))) =
      Finset.univ.filter (fun i ↦ f i ∈ I₁) ∪ Finset.univ.filter (fun i ↦ f i ∈ I₂) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact hf i
  have hcard : a + b + 1 ≤
      (Finset.univ.filter (fun i ↦ f i ∈ I₁)).card +
        (Finset.univ.filter (fun i ↦ f i ∈ I₂)).card := by
    have hc := Finset.card_union_le (Finset.univ.filter (fun i ↦ f i ∈ I₁))
      (Finset.univ.filter (fun i ↦ f i ∈ I₂))
    rw [← huniv, Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  by_cases hc1 : a + 1 ≤ (Finset.univ.filter (fun i ↦ f i ∈ I₁)).card
  · have hm := leftNormed_mem_lowerCentralSeries I₁ (a + b) a f hc1
    rw [ha] at hm; exact hm
  · have hc2 : b + 1 ≤ (Finset.univ.filter (fun i ↦ f i ∈ I₂)).card := by omega
    have hm := leftNormed_mem_lowerCentralSeries I₂ (a + b) b f hc2
    rw [hb] at hm; exact hm

end NilradicalAndBarnes

section NilradicalDef

/-- The nilradical `N(L)` of a right Leibniz algebra `L`, defined as the supremum of all nilpotent
ideals of `L`. -/
@[expose] def nilradical (R : Type u) (L : Type v) [CommRing R] [RightLeibnizRing L]
    [RightLeibnizAlgebra R L] : Ideal R L :=
  sSup {J : Ideal R L | J.IsNilpotent}

end NilradicalDef

section NilradicalAndBarnesProps

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

theorem le_nilradical_of_isNilpotent {J : Ideal R L} (hJ : J.IsNilpotent) :
    J ≤ nilradical R L :=
  le_sSup hJ

/-- Over a Noetherian `R`-module `L`, `nilradical R L` is itself a nilpotent ideal. -/
theorem isNilpotent_nilradical [IsNoetherian R L] : (nilradical R L).IsNilpotent := by
  classical
  have hfinset : ∀ s : Finset (Submodule R L),
      (↑s : Set (Submodule R L)) ⊆ Ideal.toSubmodule '' {J : Ideal R L | J.IsNilpotent} →
      ∃ K : Ideal R L, K.IsNilpotent ∧ (⨆ q ∈ s, q) ≤ K.toSubmodule := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact ⟨⊥, Ideal.isNilpotent_bot, by simp⟩
    | insert q t _ ih =>
      obtain ⟨J, hJ, rfl⟩ := hs (Finset.mem_insert_self q t)
      obtain ⟨K, hK, htK⟩ := ih (Set.Subset.trans (by simp) hs)
      refine ⟨J ⊔ K, hJ.sup hK, ?_⟩
      rw [Finset.iSup_insert, Ideal.sup_toSubmodule]
      exact sup_le le_sup_left (le_trans htK le_sup_right)
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (nilradical R L).toSubmodule
  have hexT : ∀ A : Finset L, (↑A : Set L) ⊆ (nilradical R L : Set L) →
      ∃ K : Ideal R L, K.IsNilpotent ∧ (↑A : Set L) ⊆ (K : Set L) := by
    intro A hA
    induction A using Finset.induction_on with
    | empty => exact ⟨⊥, Ideal.isNilpotent_bot, by simp⟩
    | insert x B _ ih =>
      have hx : x ∈ sSup (Ideal.toSubmodule '' {J : Ideal R L | J.IsNilpotent}) :=
        hA (Finset.mem_insert_self x B)
      obtain ⟨s, hs, hxs⟩ := Submodule.mem_sSup_iff_exists_finset.mp hx
      obtain ⟨K₁, hK₁, hsK₁⟩ := hfinset s hs
      obtain ⟨K₂, hK₂, hBK₂⟩ := ih (Set.Subset.trans (by simp) hA)
      refine ⟨K₁ ⊔ K₂, hK₁.sup hK₂, ?_⟩
      rintro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyB
      · exact (Ideal.toSubmodule_le_toSubmodule.mpr le_sup_left) (hsK₁ hxs)
      · exact (Ideal.toSubmodule_le_toSubmodule.mpr le_sup_right) (hBK₂ hyB)
  have hsubT : (↑T : Set L) ⊆ (nilradical R L : Set L) := by
    intro x hx
    change x ∈ (nilradical R L).toSubmodule
    rw [← hT]
    exact Submodule.subset_span hx
  obtain ⟨K, hKnil, hTK⟩ := hexT T hsubT
  have hle : nilradical R L ≤ K := by
    rw [← Ideal.toSubmodule_le_toSubmodule, ← hT, Submodule.span_le]
    exact hTK
  exact hKnil.mono hle

@[simp] theorem le_nilradical_iff [IsNoetherian R L] {J : Ideal R L} :
    J ≤ nilradical R L ↔ J.IsNilpotent :=
  ⟨fun h ↦ isNilpotent_nilradical.mono h, le_nilradical_of_isNilpotent⟩

end NilradicalAndBarnesProps

section RadicalDef

/-- A two-sided ideal `J` of a right Leibniz algebra `L` is solvable if `↥J.toSubalgebra` is a
solvable right Leibniz algebra. -/
@[expose] def Ideal.IsSolvable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L]
    [RightLeibnizAlgebra R L] (J : Ideal R L) : Prop :=
  Papers.arxiv_2105_06797.IsSolvable R ↥J.toSubalgebra

/-- The solvable radical `R(L)` of a right Leibniz algebra `L`, defined as the supremum of all
solvable ideals of `L`. -/
@[expose] def radical (R : Type u) (L : Type v) [CommRing R] [RightLeibnizRing L]
    [RightLeibnizAlgebra R L] : Ideal R L :=
  sSup {J : Ideal R L | J.IsSolvable}

end RadicalDef

section RadicalAndBarnesProps

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- Definitional characterization of `Ideal.IsSolvable`. -/
theorem Ideal.isSolvable_iff {J : Ideal R L} :
    J.IsSolvable ↔ Papers.arxiv_2105_06797.IsSolvable R ↥J.toSubalgebra :=
  Iff.rfl

/-- Unfolding characterization of `radical R L` as the supremum of solvable ideals. -/
theorem radical_def : radical R L = sSup {J : Ideal R L | J.IsSolvable} :=
  rfl

/-- The zero ideal is solvable. -/
theorem Ideal.isSolvable_bot : (⊥ : Ideal R L).IsSolvable :=
  isSolvable_of_isNilpotent Ideal.isNilpotent_bot

/-- Every nilpotent ideal is solvable. -/
theorem Ideal.IsNilpotent.isSolvable {J : Ideal R L} (hJ : J.IsNilpotent) : J.IsSolvable :=
  isSolvable_of_isNilpotent hJ

/-- Any ideal contained in a solvable ideal is solvable. -/
theorem Ideal.IsSolvable.mono {J K : Ideal R L} (hK : K.IsSolvable) (hle : J ≤ K) :
    J.IsSolvable := by
  let f : RightLeibnizHom R ↥J.toSubalgebra ↥K.toSubalgebra :=
    { toLinearMap := Submodule.inclusion (Ideal.toSubmodule_le_toSubmodule.mpr hle)
      map_lie' := fun _ _ ↦ rfl }
  have hmap : ∀ k : ℕ, (derivedSeries R ↥J.toSubalgebra k).map f.toLinearMap ≤
      derivedSeries R ↥K.toSubalgebra k := map_derivedSeries_le f
  obtain ⟨k, hk⟩ := hK
  refine ⟨k, le_bot_iff.mp fun x hx ↦ ?_⟩
  have hx' : f x ∈ derivedSeries R ↥K.toSubalgebra k := hmap k (Submodule.mem_map_of_mem hx)
  rw [hk, Submodule.mem_bot] at hx'
  have hxval : (x : L) = 0 := congrArg Subtype.val hx'
  exact (Submodule.mem_bot R).mpr (Subtype.ext hxval)

private theorem derived_sup_le_sup_left (I₁ I₂ : Ideal R L) :
    ∀ m : ℕ, (derivedSeries R ↥(I₁ ⊔ I₂).toSubalgebra m).map
        (I₁ ⊔ I₂).toSubalgebra.incl.toLinearMap ≤
      I₁.toSubmodule ⊔ (derivedSeries R ↥I₂.toSubalgebra m).map
        I₂.toSubalgebra.incl.toLinearMap
  | 0 => by
    rw [derivedSeries_zero, derivedSeries_zero, map_incl_top, map_incl_top, Ideal.sup_toSubmodule]
  | m + 1 => by
    have ih := derived_sup_le_sup_left I₁ I₂ m
    rw [derivedSeries_succ, map_bracketSubmodule]
    refine le_trans (RightLeibnizAlgebra.bracketSubmodule_mono ih ih) ?_
    rw [RightLeibnizAlgebra.bracketSubmodule_sup_left,
      RightLeibnizAlgebra.bracketSubmodule_sup_right,
      RightLeibnizAlgebra.bracketSubmodule_sup_right]
    refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
    · rw [RightLeibnizAlgebra.bracketSubmodule_le_iff]
      exact fun _ hx _ _ ↦ Submodule.mem_sup_left (I₁.lie_mem_left hx)
    · rw [RightLeibnizAlgebra.bracketSubmodule_le_iff]
      exact fun _ hx _ _ ↦ Submodule.mem_sup_left (I₁.lie_mem_left hx)
    · rw [RightLeibnizAlgebra.bracketSubmodule_le_iff]
      exact fun _ _ _ hy ↦ Submodule.mem_sup_left (I₁.lie_mem_right hy)
    · rw [derivedSeries_succ, map_bracketSubmodule]
      exact le_sup_right

private theorem derived_le_of_map_incl_le {S : Subalgebra R L} {J : Ideal R L} {m : ℕ}
    (hle : (derivedSeries R ↥S m).map S.incl.toLinearMap ≤ J.toSubmodule) :
    ∀ n : ℕ, (derivedSeries R ↥S (m + n)).map S.incl.toLinearMap ≤
      (derivedSeries R ↥J.toSubalgebra n).map J.toSubalgebra.incl.toLinearMap
  | 0 => by rw [Nat.add_zero, derivedSeries_zero, map_incl_top]; exact hle
  | n + 1 => by
    have ih := derived_le_of_map_incl_le hle n
    rw [Nat.add_succ, derivedSeries_succ, derivedSeries_succ, map_bracketSubmodule,
      map_bracketSubmodule]
    exact RightLeibnizAlgebra.bracketSubmodule_mono ih ih

/-- The sum of two solvable ideals is a solvable ideal. -/
theorem Ideal.IsSolvable.sup {I₁ I₂ : Ideal R L} (h₁ : I₁.IsSolvable) (h₂ : I₂.IsSolvable) :
    (I₁ ⊔ I₂).IsSolvable := by
  obtain ⟨n, hn⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  have hm' : (derivedSeries R ↥(I₁ ⊔ I₂).toSubalgebra m).map
      (I₁ ⊔ I₂).toSubalgebra.incl.toLinearMap ≤ I₁.toSubmodule := by
    have hle := derived_sup_le_sup_left I₁ I₂ m
    rw [hm, Submodule.map_bot, sup_bot_eq] at hle
    exact hle
  have hmn := derived_le_of_map_incl_le hm' n
  rw [hn, Submodule.map_bot] at hmn
  refine ⟨m + n, le_bot_iff.mp fun x hx ↦ ?_⟩
  have hx' : (I₁ ⊔ I₂).toSubalgebra.incl x ∈ (⊥ : Submodule R L) :=
    hmn (Submodule.mem_map_of_mem hx)
  rw [Submodule.mem_bot] at hx'
  exact (Submodule.mem_bot R).mpr ((I₁ ⊔ I₂).toSubalgebra.incl_injective hx')

/-- Every solvable ideal is contained in `radical R L`. -/
theorem le_radical_of_isSolvable {J : Ideal R L} (hJ : J.IsSolvable) :
    J ≤ radical R L :=
  le_sSup hJ

/-- Over a Noetherian `R`-module `L`, `radical R L` is itself a solvable ideal. -/
theorem isSolvable_radical [IsNoetherian R L] : (radical R L).IsSolvable := by
  classical
  have hfinset : ∀ s : Finset (Submodule R L),
      (↑s : Set (Submodule R L)) ⊆ Ideal.toSubmodule '' {J : Ideal R L | J.IsSolvable} →
      ∃ K : Ideal R L, K.IsSolvable ∧ (⨆ q ∈ s, q) ≤ K.toSubmodule := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact ⟨⊥, Ideal.isSolvable_bot, by simp⟩
    | insert q t _ ih =>
      obtain ⟨J, hJ, rfl⟩ := hs (Finset.mem_insert_self q t)
      obtain ⟨K, hK, htK⟩ := ih (Set.Subset.trans (by simp) hs)
      refine ⟨J ⊔ K, hJ.sup hK, ?_⟩
      rw [Finset.iSup_insert, Ideal.sup_toSubmodule]
      exact sup_le le_sup_left (le_trans htK le_sup_right)
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (radical R L).toSubmodule
  have hexT : ∀ A : Finset L, (↑A : Set L) ⊆ (radical R L : Set L) →
      ∃ K : Ideal R L, K.IsSolvable ∧ (↑A : Set L) ⊆ (K : Set L) := by
    intro A hA
    induction A using Finset.induction_on with
    | empty => exact ⟨⊥, Ideal.isSolvable_bot, by simp⟩
    | insert x B _ ih =>
      have hx : x ∈ sSup (Ideal.toSubmodule '' {J : Ideal R L | J.IsSolvable}) :=
        hA (Finset.mem_insert_self x B)
      obtain ⟨s, hs, hxs⟩ := Submodule.mem_sSup_iff_exists_finset.mp hx
      obtain ⟨K₁, hK₁, hsK₁⟩ := hfinset s hs
      obtain ⟨K₂, hK₂, hBK₂⟩ := ih (Set.Subset.trans (by simp) hA)
      refine ⟨K₁ ⊔ K₂, hK₁.sup hK₂, ?_⟩
      rintro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyB
      · exact (Ideal.toSubmodule_le_toSubmodule.mpr le_sup_left) (hsK₁ hxs)
      · exact (Ideal.toSubmodule_le_toSubmodule.mpr le_sup_right) (hBK₂ hyB)
  have hsubT : (↑T : Set L) ⊆ (radical R L : Set L) := by
    intro x hx
    change x ∈ (radical R L).toSubmodule
    rw [← hT]
    exact Submodule.subset_span hx
  obtain ⟨K, hKsolv, hTK⟩ := hexT T hsubT
  have hle : radical R L ≤ K := by
    rw [← Ideal.toSubmodule_le_toSubmodule, ← hT, Submodule.span_le]
    exact hTK
  exact hKsolv.mono hle

@[simp] theorem le_radical_iff [IsNoetherian R L] {J : Ideal R L} :
    J ≤ radical R L ↔ J.IsSolvable :=
  ⟨fun h ↦ isSolvable_radical.mono h, le_radical_of_isSolvable⟩

/-- The nilradical is always contained in the solvable radical. -/
theorem nilradical_le_radical : nilradical R L ≤ radical R L :=
  sSup_le fun _ hJ ↦ le_radical_of_isSolvable hJ.isSolvable

/-- Barnes's theorem for nilpotent right Leibniz algebras: every maximal subalgebra `M` of a
nilpotent right Leibniz algebra contains the derived ideal `L^2`. -/
theorem derived_le_of_isNilpotent_of_isCoatom (hnil : RightLeibnizAlgebra.IsNilpotent R L)
    {M : Subalgebra R L} (hmax : IsCoatom M) :
    RightLeibnizAlgebra.lowerCentralSeries R L 1 ≤ M.toSubmodule := by
  obtain ⟨n, hn⟩ := hnil
  have h0 : ¬ (RightLeibnizAlgebra.lowerCentralSeries R L 0 ≤ M.toSubmodule) := by
    rw [RightLeibnizAlgebra.lowerCentralSeries_zero, top_le_iff, ← Subalgebra.top_toSubmodule,
      Subalgebra.toSubmodule_inj]
    exact hmax.1
  have hex : ∀ m : ℕ, RightLeibnizAlgebra.lowerCentralSeries R L m ≤ M.toSubmodule →
      ∃ k : ℕ, ¬ (RightLeibnizAlgebra.lowerCentralSeries R L k ≤ M.toSubmodule) ∧
        RightLeibnizAlgebra.lowerCentralSeries R L (k + 1) ≤ M.toSubmodule := by
    intro m hm
    induction m with
    | zero => exact absurd hm h0
    | succ m ih =>
      by_cases hprev : RightLeibnizAlgebra.lowerCentralSeries R L m ≤ M.toSubmodule
      · exact ih hprev
      · exact ⟨m, hprev, hm⟩
  obtain ⟨k, hk_not, hk_le⟩ := hex n (hn ▸ bot_le)
  rcases k with _ | m
  · exact hk_le
  · have hlt : M < M ⊔ (lowerCentralSeriesIdeal R L (m + 1)).toSubalgebra :=
      lt_of_le_of_ne le_sup_left (fun heq ↦ hk_not
        (Subalgebra.toSubmodule_le_toSubmodule.mpr (heq ▸ le_sup_right)))
    have htop : M.toSubmodule ⊔ RightLeibnizAlgebra.lowerCentralSeries R L (m + 1) = ⊤ := by
      rw [← lowerCentralSeriesIdeal_toSubmodule, ← Subalgebra.sup_ideal_toSubmodule, hmax.2 _ hlt,
        Subalgebra.top_toSubmodule]
    rw [RightLeibnizAlgebra.lowerCentralSeries_succ, RightLeibnizAlgebra.lowerCentralSeries_zero,
      ← htop, RightLeibnizAlgebra.bracketSubmodule_sup_left,
      RightLeibnizAlgebra.bracketSubmodule_sup_right,
      RightLeibnizAlgebra.bracketSubmodule_sup_right]
    refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
    · rw [RightLeibnizAlgebra.bracketSubmodule_le_iff]
      exact fun _ hx _ hy ↦ M.lie_mem hx hy
    · refine le_trans (RightLeibnizAlgebra.bracketSubmodule_mono le_top le_rfl) ?_
      refine le_trans (RightLeibnizAlgebra.bracketSubmodule_lowerCentralSeries_le 0 (m + 1)) ?_
      simpa using hk_le
    · refine le_trans (RightLeibnizAlgebra.bracketSubmodule_mono le_rfl le_top) hk_le
    · refine le_trans (RightLeibnizAlgebra.bracketSubmodule_mono le_rfl le_top) hk_le

/-- Every maximal subalgebra of a nilpotent right Leibniz algebra is a two-sided ideal. -/
@[expose] def barnesIdealOfIsNilpotentOfIsCoatom (hnil : RightLeibnizAlgebra.IsNilpotent R L)
    {M : Subalgebra R L} (hmax : IsCoatom M) : Ideal R L :=
  Ideal.ofDerivedLe M (derived_le_of_isNilpotent_of_isCoatom hnil hmax)

@[simp] theorem barnes_ideal_of_isNilpotent_of_isCoatom_toSubalgebra
    (hnil : RightLeibnizAlgebra.IsNilpotent R L) {M : Subalgebra R L} (hmax : IsCoatom M) :
    (barnesIdealOfIsNilpotentOfIsCoatom hnil hmax).toSubalgebra = M := rfl

end RadicalAndBarnesProps

section BarnesField

variable {F : Type u} {L : Type v} [Field F] [RightLeibnizRing L] [RightLeibnizAlgebra F L]

/-- Every nontrivial right Leibniz algebra over a field contains a 1-dimensional abelian
subalgebra. -/
theorem exists_one_dim_isAbelian_subalgebra [Nontrivial L] :
    ∃ A : Subalgebra F L, A.IsAbelian ∧ Module.finrank F ↥A.toSubmodule = 1 := by
  classical
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  let w : L := if ⁅x, x⁆ = 0 then x else ⁅x, x⁆
  have hw0 : w ≠ 0 := by
    dsimp [w]; split_ifs with hxx
    · exact hx
    · exact hxx
  have hww : ⁅w, w⁆ = 0 := by
    dsimp [w]; split_ifs with hxx
    · exact hxx
    · exact RightLeibnizRing.lie_lie_self ⁅x, x⁆ x
  have hlie : ∀ a ∈ (F ∙ w), ∀ b ∈ (F ∙ w), ⁅a, b⁆ = 0 := by
    intro a ha b hb
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hb
    rw [RightLeibnizAlgebra.smul_lie, RightLeibnizAlgebra.lie_smul, hww, smul_zero, smul_zero]
  exact ⟨Subalgebra.ofSubmoduleOfLieZero (F ∙ w) hlie,
    Subalgebra.isAbelian_ofSubmoduleOfLieZero (F ∙ w) hlie, finrank_span_singleton hw0⟩

/-- If an ideal `J` of a right Leibniz algebra over a field is also a maximal subalgebra, then
`L ⧸ J.toSubmodule` has dimension `1`. -/
theorem Ideal.finrank_quotient_eq_one_of_isCoatom {J : Ideal F L}
    (hmax : IsCoatom J.toSubalgebra) : Module.finrank F (L ⧸ J.toSubmodule) = 1 := by
  have hbot : IsCoatom (⊥ : Subalgebra F (L ⧸ J.toSubmodule)) := by
    rw [← Subalgebra.map_mkQ_self J]
    exact (Subalgebra.isCoatom_map_mkQ_iff le_rfl).mpr hmax
  have : Nontrivial (L ⧸ J.toSubmodule) := by
    refine (Submodule.Quotient.nontrivial_iff).mpr ?_
    intro htop
    exact hmax.1 (Subalgebra.toSubmodule_inj.mp htop)
  obtain ⟨A, _, hAdim⟩ := exists_one_dim_isAbelian_subalgebra (F := F) (L := L ⧸ J.toSubmodule)
  have hAne : A ≠ ⊥ := by
    intro hA
    rw [hA, Subalgebra.bot_toSubmodule, finrank_bot] at hAdim
    exact Nat.zero_ne_one hAdim
  have hAtop : A = ⊤ := hbot.2 _ (bot_lt_iff_ne_bot.mpr hAne)
  rw [hAtop, Subalgebra.top_toSubmodule] at hAdim
  simpa using hAdim

/-- Over a field, every maximal subalgebra `M` of a finite-dimensional nilpotent right Leibniz
algebra has codimension `1`. -/
theorem barnes_finrank_of_isNilpotent_of_isCoatom [FiniteDimensional F L]
    (hnil : RightLeibnizAlgebra.IsNilpotent F L) {M : Subalgebra F L} (hmax : IsCoatom M) :
    Module.finrank F ↥M.toSubmodule + 1 = Module.finrank F L := by
  let J := barnesIdealOfIsNilpotentOfIsCoatom hnil hmax
  have hq : Module.finrank F (L ⧸ J.toSubmodule) = 1 :=
    Ideal.finrank_quotient_eq_one_of_isCoatom (J := J) hmax
  have hadd := Submodule.finrank_quotient_add_finrank J.toSubmodule
  change Module.finrank F (L ⧸ J.toSubmodule) + Module.finrank F ↥M.toSubmodule =
    Module.finrank F L at hadd
  omega

end BarnesField

/-! ### 3. p-filiform, k-abelian, and invariants alpha(L) and beta(L) -/

section FiliformAndInvariants

section

variable (F : Type u) (L : Type v) [Field F] [RightLeibnizRing L] [RightLeibnizAlgebra F L]

/-- A finite-dimensional nilpotent right Leibniz algebra `L` of dimension `n` is `p`-filiform if
`p ≤ n` and `dim(L^i) = n - p - i + 1` for all `2 ≤ i ≤ n - p + 1` (written in `ℕ` as
`n - p + 1 - i`, using 1-indexed `lowerPower F L i`). -/
@[expose] def IsPFiliform (p : ℕ) : Prop :=
  FiniteDimensional F L ∧ RightLeibnizAlgebra.IsNilpotent F L ∧ p ≤ Module.finrank F L ∧
    ∀ i : ℕ, 2 ≤ i → i ≤ Module.finrank F L - p + 1 →
      Module.finrank F ↥(lowerPower F L i) = Module.finrank F L - p + 1 - i

/-- Null-filiform right Leibniz algebra (`0`-filiform). -/
@[expose] def IsNullFiliform : Prop := IsPFiliform F L 0

/-- Filiform right Leibniz algebra (`1`-filiform). -/
@[expose] def IsFiliform : Prop := IsPFiliform F L 1

/-- Maximal dimension `α(L)` of an abelian subalgebra of `L`. -/
noncomputable def alpha : ℕ :=
  sSup {d : ℕ | ∃ A : Subalgebra F L, A.IsAbelian ∧ Module.finrank F ↥A.toSubmodule = d}

/-- Maximal dimension `β(L)` of an abelian two-sided ideal of `L`. -/
noncomputable def beta : ℕ :=
  sSup {d : ℕ | ∃ B : Ideal F L, B.IsAbelian ∧ Module.finrank F ↥B.toSubmodule = d}

end

/-- `L` is `k`-abelian if `k` is the smallest positive integer such that `L^k` (1-indexed) is
abelian. -/
@[expose] def IsKAbelian (R : Type u) (L : Type v) [CommRing R] [RightLeibnizRing L]
    [RightLeibnizAlgebra R L] (k : ℕ) : Prop :=
  1 ≤ k ∧ (lowerCentralSeriesIdeal R L (k - 1)).IsAbelian ∧
    ∀ j : ℕ, 1 ≤ j → j < k → ¬ (lowerCentralSeriesIdeal R L (j - 1)).IsAbelian

theorem isKAbelian_iff {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L]
    [RightLeibnizAlgebra R L] {k : ℕ} :
    IsKAbelian R L k ↔
      1 ≤ k ∧ (lowerCentralSeriesIdeal R L (k - 1)).IsAbelian ∧
        ∀ j : ℕ, 1 ≤ j → j < k → ¬ (lowerCentralSeriesIdeal R L (j - 1)).IsAbelian := Iff.rfl

section

variable {F : Type u} {L : Type v} [Field F] [RightLeibnizRing L] [RightLeibnizAlgebra F L]

private theorem alpha_set_nonempty :
    {d : ℕ | ∃ A : Subalgebra F L, A.IsAbelian ∧ Module.finrank F ↥A.toSubmodule = d}.Nonempty :=
  ⟨0, ⊥, Subalgebra.isAbelian_bot, by simp⟩

private theorem beta_set_nonempty :
    {d : ℕ | ∃ B : Ideal F L, B.IsAbelian ∧ Module.finrank F ↥B.toSubmodule = d}.Nonempty :=
  ⟨0, ⊥, Ideal.isAbelian_bot, by simp⟩

private theorem alpha_set_bddAbove [FiniteDimensional F L] :
    BddAbove
      {d : ℕ | ∃ A : Subalgebra F L, A.IsAbelian ∧ Module.finrank F ↥A.toSubmodule = d} := by
  refine ⟨Module.finrank F L, ?_⟩
  rintro _ ⟨A, _, rfl⟩; exact Submodule.finrank_le A.toSubmodule

private theorem beta_set_bddAbove [FiniteDimensional F L] :
    BddAbove
      {d : ℕ | ∃ B : Ideal F L, B.IsAbelian ∧ Module.finrank F ↥B.toSubmodule = d} := by
  refine ⟨Module.finrank F L, ?_⟩
  rintro _ ⟨B, _, rfl⟩; exact Submodule.finrank_le B.toSubmodule

/-- Over a finite-dimensional right Leibniz algebra, there exists an abelian subalgebra achieving
dimension `alpha F L`. -/
theorem exists_isAbelian_subalgebra_finrank_eq_alpha [FiniteDimensional F L] :
    ∃ A : Subalgebra F L, A.IsAbelian ∧ Module.finrank F ↥A.toSubmodule = alpha F L :=
  Nat.sSup_mem alpha_set_nonempty alpha_set_bddAbove

/-- Over a finite-dimensional right Leibniz algebra, there exists an abelian ideal achieving
dimension `beta F L`. -/
theorem exists_isAbelian_ideal_finrank_eq_beta [FiniteDimensional F L] :
    ∃ B : Ideal F L, B.IsAbelian ∧ Module.finrank F ↥B.toSubmodule = beta F L :=
  Nat.sSup_mem beta_set_nonempty beta_set_bddAbove

theorem finrank_le_alpha_of_isAbelian [FiniteDimensional F L] {A : Subalgebra F L}
    (hA : A.IsAbelian) : Module.finrank F ↥A.toSubmodule ≤ alpha F L :=
  le_csSup alpha_set_bddAbove ⟨A, hA, rfl⟩

theorem finrank_le_beta_of_isAbelian [FiniteDimensional F L] {B : Ideal F L}
    (hB : B.IsAbelian) : Module.finrank F ↥B.toSubmodule ≤ beta F L :=
  le_csSup beta_set_bddAbove ⟨B, hB, rfl⟩

theorem alpha_le_iff [FiniteDimensional F L] {k : ℕ} :
    alpha F L ≤ k ↔ ∀ A : Subalgebra F L, A.IsAbelian → Module.finrank F ↥A.toSubmodule ≤ k :=
  ⟨fun h _ hA ↦ le_trans (finrank_le_alpha_of_isAbelian hA) h,
    fun h ↦ csSup_le alpha_set_nonempty fun _ ⟨A, hA, hd⟩ ↦ hd ▸ h A hA⟩

theorem beta_le_iff [FiniteDimensional F L] {k : ℕ} :
    beta F L ≤ k ↔ ∀ B : Ideal F L, B.IsAbelian → Module.finrank F ↥B.toSubmodule ≤ k :=
  ⟨fun h _ hB ↦ le_trans (finrank_le_beta_of_isAbelian hB) h,
    fun h ↦ csSup_le beta_set_nonempty fun _ ⟨B, hB, hd⟩ ↦ hd ▸ h B hB⟩

theorem eq_alpha_iff [FiniteDimensional F L] {k : ℕ} :
    alpha F L = k ↔ (∃ A : Subalgebra F L, A.IsAbelian ∧ Module.finrank F ↥A.toSubmodule = k) ∧
      (∀ A : Subalgebra F L, A.IsAbelian → Module.finrank F ↥A.toSubmodule ≤ k) :=
  ⟨fun h ↦ ⟨h ▸ exists_isAbelian_subalgebra_finrank_eq_alpha, alpha_le_iff.mp h.le⟩,
    fun ⟨⟨_, hA, hAk⟩, hle⟩ ↦ le_antisymm (alpha_le_iff.mpr hle)
      (hAk ▸ finrank_le_alpha_of_isAbelian hA)⟩

theorem eq_beta_iff [FiniteDimensional F L] {k : ℕ} :
    beta F L = k ↔ (∃ B : Ideal F L, B.IsAbelian ∧ Module.finrank F ↥B.toSubmodule = k) ∧
      (∀ B : Ideal F L, B.IsAbelian → Module.finrank F ↥B.toSubmodule ≤ k) :=
  ⟨fun h ↦ ⟨h ▸ exists_isAbelian_ideal_finrank_eq_beta, beta_le_iff.mp h.le⟩,
    fun ⟨⟨_, hB, hBk⟩, hle⟩ ↦ le_antisymm (beta_le_iff.mpr hle)
      (hBk ▸ finrank_le_beta_of_isAbelian hB)⟩

theorem beta_le_alpha [FiniteDimensional F L] : beta F L ≤ alpha F L := by
  obtain ⟨B, hB, hBdim⟩ := exists_isAbelian_ideal_finrank_eq_beta (F := F) (L := L)
  rw [← hBdim]
  exact finrank_le_alpha_of_isAbelian hB

theorem alpha_le_finrank [FiniteDimensional F L] : alpha F L ≤ Module.finrank F L :=
  alpha_le_iff.mpr fun A _ ↦ Submodule.finrank_le A.toSubmodule

theorem one_le_alpha_of_nontrivial [FiniteDimensional F L] [Nontrivial L] : 1 ≤ alpha F L := by
  obtain ⟨A, hA, hAdim⟩ := exists_one_dim_isAbelian_subalgebra (F := F) (L := L)
  rw [← hAdim]; exact finrank_le_alpha_of_isAbelian hA

theorem one_le_beta_of_isSolvable [FiniteDimensional F L] [Nontrivial L]
    (hsolv : IsSolvable F L) : 1 ≤ beta F L := by
  obtain ⟨J, hmin⟩ := exists_isMinimal_ideal (F := F) (L := L)
  have hJab := minimal_ideal_isAbelian_of_isSolvable hsolv hmin
  have hne : J.toSubmodule ≠ ⊥ := fun h ↦ hmin.1 (Ideal.toSubmodule_inj.mp h)
  have : Nontrivial ↥J.toSubmodule := (Submodule.nontrivial_iff_ne_bot).mpr hne
  have hpos : 1 ≤ Module.finrank F ↥J.toSubmodule :=
    Nat.succ_le_of_lt Module.finrank_pos
  exact le_trans hpos (finrank_le_beta_of_isAbelian hJab)

end

end FiliformAndInvariants

end Papers.arxiv_2105_06797
