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

public import Papers.arxiv_2105_06797.Series
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Multivariate Fitting Decomposition, Engel Subalgebras, and Commuting $2 \times 2$ Bounds

This module establishes multivariate Fitting decomposition for commuting families of endomorphisms
on finite-dimensional vector spaces, the Engel subalgebra and Cartan-style Fitting decomposition
relative to self-idealising abelian subalgebras of finite-dimensional right Leibniz algebras, the
common-eigenvector theorem over algebraically closed fields, and the dimension bound `dim D ≤ 2`
for commuting subspaces of endomorphisms of a 2-dimensional space, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_06797.fittingNull`,
  `Papers.arxiv_2105_06797.exists_fitting_isCompl_of_commute`: multivariate Fitting null
  component and Fitting decomposition for commuting sets of endomorphisms.
- `Papers.arxiv_2105_06797.engelSubalgebra`,
  `Papers.arxiv_2105_06797.fittingNull_eq_of_isAbelian_of_idealiser_eq_self`,
  `Papers.arxiv_2105_06797.fitting_decomposition_of_isAbelian_of_idealiser_eq_self`:
  Engel subalgebras and Cartan Fitting decomposition `L = A ⊕ L₁` for self-idealising abelian
  subalgebras.
- `Papers.arxiv_2105_06797.exists_common_eigenvector_of_commute`,
  `Papers.arxiv_2105_06797.finrank_le_two_of_commute_dim_two`: common eigenvector over an
  algebraically closed field and the `2 × 2` commuting endomorphism dimension bound.

## Source correspondence

- `main.tex` (`arXiv:2105.06797v1`), Sections 2--3 (lines 126,
  200--238): multivariate Fitting decomposition relative to a self-idealising abelian subalgebra,
  common eigenvectors over algebraically closed fields, and the dimension bound on commuting
  endomorphisms of a 2-dimensional space.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_06797

universe u v

/-! ### 1. Multivariate Fitting decomposition and commuting endomorphisms -/

section FittingAndCommuting

section FittingNullDef

variable (F : Type u) (V : Type v) [Field F] [AddCommGroup V] [Module F V]

/-- Fitting null component `⨅ f ∈ S, ⨆ k, ker (f ^ k)` for a family `S` of linear endomorphisms.
-/
@[expose] def fittingNull (S : Set (Module.End F V)) : Submodule F V :=
  ⨅ f ∈ S, ⨆ k : ℕ, LinearMap.ker (f ^ k)

end FittingNullDef

section FittingNullProps

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

private theorem mul_apply_eq_comp (f g : Module.End F V) (v : V) :
    (f * g) v = f (g v) := rfl

theorem mem_fittingNull_iff {S : Set (Module.End F V)} {v : V} :
    v ∈ fittingNull F V S ↔ ∀ f ∈ S, ∃ k : ℕ, (f ^ k) v = 0 := by
  simp only [fittingNull, Submodule.mem_iInf]
  refine forall₂_congr fun f _ ↦ ?_
  have hdir : Directed (· ≤ ·) (fun k : ℕ ↦ LinearMap.ker (f ^ k)) :=
    Monotone.directed_le f.iterateKer.monotone
  rw [Submodule.mem_iSup_of_directed _ hdir]
  simp only [LinearMap.mem_ker]

/-- If `S` is a commuting family of linear endomorphisms, `fittingNull F V S` is `S`-invariant. -/
theorem fittingNull_map_le {S : Set (Module.End F V)}
    (hcomm : ∀ f ∈ S, ∀ g ∈ S, Commute f g) {g : Module.End F V} (hg : g ∈ S) :
    (fittingNull F V S).map g ≤ fittingNull F V S := by
  rintro _ ⟨v, hv, rfl⟩
  change g v ∈ fittingNull F V S
  have hv' : v ∈ fittingNull F V S := hv
  rw [mem_fittingNull_iff] at hv' ⊢
  intro f hf
  obtain ⟨k, hk⟩ := hv' f hf
  refine ⟨k, ?_⟩
  rw [← mul_apply_eq_comp, (Commute.pow_left (hcomm f hf g hg) k).eq, mul_apply_eq_comp, hk,
    map_zero]

private def restrictEnd (g : Module.End F V) (U : Submodule F V)
    (hg : U.map g ≤ U) : Module.End F U :=
  g.restrict fun _ hx ↦ hg (Submodule.mem_map_of_mem hx)

private theorem restrictEnd_pow (g : Module.End F V) (U : Submodule F V) (hg : U.map g ≤ U)
    (k : ℕ) (x : U) : ((restrictEnd g U hg ^ k) x : V) = (g ^ k) (x : V) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    change (g ((restrictEnd g U hg ^ k) x : V)) = g ((g ^ k) (x : V))
    rw [ih]

private theorem fittingNull_restrictEnd_map {S : Set (Module.End F V)}
    (U : Submodule F V) (hUinv : ∀ f ∈ S, U.map f ≤ U) (hnull : fittingNull F V S ≤ U) :
    (fittingNull F U {restrictEnd f U (hUinv f hf) | (f) (hf : f ∈ S)}).map U.subtype =
      fittingNull F V S := by
  ext x; constructor
  · rintro ⟨⟨u, hu⟩, hmem, rfl⟩
    have hmem' :
        (⟨u, hu⟩ : U) ∈ fittingNull F U {restrictEnd f U (hUinv f hf) | (f) (hf : f ∈ S)} :=
      hmem
    rw [mem_fittingNull_iff] at hmem' ⊢
    intro f hf
    obtain ⟨k, hk⟩ := hmem' (restrictEnd f U (hUinv f hf)) ⟨f, hf, rfl⟩
    refine ⟨k, ?_⟩
    have := congrArg Subtype.val hk
    rwa [restrictEnd_pow] at this
  · intro hx
    refine ⟨⟨x, hnull hx⟩, ?_, rfl⟩
    change
      (⟨x, hnull hx⟩ : U) ∈ fittingNull F U {restrictEnd f U (hUinv f hf) | (f) (hf : f ∈ S)}
    rw [mem_fittingNull_iff]
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨k, hk⟩ := mem_fittingNull_iff.mp hx f hf
    refine ⟨k, Subtype.ext ?_⟩
    rw [restrictEnd_pow]; exact hk

/-- Multivariate Fitting decomposition: for any commuting set `S` of linear endomorphisms on a
finite-dimensional vector space `V`, `V` decomposes as `fittingNull F V S ⊕ V₁`, where `V₁` is
`S`-invariant and `V₁ = ⨆ f ∈ S, V₁.map f`. -/
theorem exists_fitting_isCompl_of_commute [FiniteDimensional F V] (S : Set (Module.End F V))
    (hcomm : ∀ f ∈ S, ∀ g ∈ S, Commute f g) :
    ∃ V₁ : Submodule F V, IsCompl (fittingNull F V S) V₁ ∧
      (∀ f ∈ S, V₁.map f ≤ V₁) ∧ V₁ = ⨆ f ∈ S, V₁.map f := by
  classical
  have aux : ∀ (n : ℕ) (W : Type v) [AddCommGroup W] [Module F W] [FiniteDimensional F W],
      Module.finrank F W = n →
      ∀ (T : Set (Module.End F W)), (∀ f ∈ T, ∀ g ∈ T, Commute f g) →
      ∃ W₁ : Submodule F W, IsCompl (fittingNull F W T) W₁ ∧
        (∀ f ∈ T, W₁.map f ≤ W₁) ∧ W₁ = ⨆ f ∈ T, W₁.map f := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ _ _ hn T hTcomm
      by_cases hnil : ∃ f₀ ∈ T, ¬ (∀ w : W, ∃ k : ℕ, (f₀ ^ k) w = 0)
      · obtain ⟨f₀, hf₀T, hf₀not⟩ := hnil
        let U₀ : Submodule F W := ⨆ k : ℕ, LinearMap.ker (f₀ ^ k)
        let U₁ : Submodule F W := ⨅ k : ℕ, LinearMap.range (f₀ ^ k)
        have hcomp : IsCompl U₀ U₁ := LinearMap.isCompl_iSup_ker_pow_iInf_range_pow f₀
        have hU₀lt : U₀ < ⊤ := by
          rw [lt_top_iff_ne_top]
          intro htop
          apply hf₀not
          intro w
          have hw : w ∈ U₀ := htop ▸ Submodule.mem_top
          have hdir : Directed (· ≤ ·) (fun k : ℕ ↦ LinearMap.ker (f₀ ^ k)) :=
            Monotone.directed_le f₀.iterateKer.monotone
          have ⟨k, hk⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp hw
          exact ⟨k, LinearMap.mem_ker.mp hk⟩
        have hU₀dim : Module.finrank F U₀ < n := hn ▸ Submodule.finrank_lt hU₀lt.ne
        have hU₀inv : ∀ g ∈ T, U₀.map g ≤ U₀ := by
          rintro g hg _ ⟨w, hw, rfl⟩
          have hdir : Directed (· ≤ ·) (fun k : ℕ ↦ LinearMap.ker (f₀ ^ k)) :=
            Monotone.directed_le f₀.iterateKer.monotone
          have hw'' : w ∈ ⨆ k : ℕ, LinearMap.ker (f₀ ^ k) := hw
          have ⟨k, hk⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp hw''
          refine (Submodule.mem_iSup_of_directed _ hdir).mpr ⟨k, ?_⟩
          rw [LinearMap.mem_ker, ← mul_apply_eq_comp,
            (Commute.pow_left (hTcomm f₀ hf₀T g hg) k).eq, mul_apply_eq_comp,
            LinearMap.mem_ker.mp hk, map_zero]
        have hU₁inv : ∀ g ∈ T, U₁.map g ≤ U₁ := by
          rintro g hg _ ⟨w, hw, rfl⟩
          have hw'' : w ∈ ⨅ k : ℕ, LinearMap.range (f₀ ^ k) := hw
          rw [Submodule.mem_iInf] at hw'' ⊢
          intro k
          obtain ⟨y, hy⟩ := hw'' k
          refine ⟨g y, ?_⟩
          rw [← mul_apply_eq_comp, (Commute.pow_left (hTcomm f₀ hf₀T g hg) k).eq,
            mul_apply_eq_comp, hy]
        have hU₁f₀ : U₁.map f₀ = U₁ := by
          refine le_antisymm (hU₁inv f₀ hf₀T) ?_
          intro x hx
          obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp f₀.eventually_iInf_range_pow_eq
          have hkeq : U₁ = LinearMap.range (f₀ ^ (k + 1)) := by
            change ⨅ m, LinearMap.range (f₀ ^ m) = _
            exact hk (k + 1) (Nat.le_succ k)
          have hkeq0 : U₁ = LinearMap.range (f₀ ^ k) := by
            change ⨅ m, LinearMap.range (f₀ ^ m) = _
            exact hk k le_rfl
          have hx1 : x ∈ LinearMap.range (f₀ ^ (k + 1)) := hkeq ▸ hx
          obtain ⟨y, hy⟩ := hx1
          rw [pow_succ', mul_apply_eq_comp] at hy
          refine ⟨(f₀ ^ k) y, ?_, hy⟩
          rw [hkeq0]; exact LinearMap.mem_range_self _ y
        have hnullU₀ : fittingNull F W T ≤ U₀ := iInf₂_le f₀ hf₀T
        let T₀ : Set (Module.End F U₀) := {restrictEnd g U₀ (hU₀inv g hg) | (g) (hg : g ∈ T)}
        have hT₀comm : ∀ a ∈ T₀, ∀ b ∈ T₀, Commute a b := by
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
          ext ⟨x, _⟩
          exact DFunLike.congr_fun (hTcomm a ha b hb).eq x
        obtain ⟨W₁, hW₁comp, hW₁inv, hW₁map⟩ :=
          ih (Module.finrank F U₀) hU₀dim U₀ rfl T₀ hT₀comm
        let V₁ : Submodule F W := W₁.map U₀.subtype ⊔ U₁
        have hnull_eq : W₁.map U₀.subtype ⊔ fittingNull F W T = U₀ := by
          rw [← fittingNull_restrictEnd_map U₀ hU₀inv hnullU₀, sup_comm,
            ← Submodule.map_sup, hW₁comp.codisjoint.eq_top, Submodule.map_top, U₀.range_subtype]
        have hnull_disj : Disjoint (fittingNull F W T) (W₁.map U₀.subtype) := by
          rw [← fittingNull_restrictEnd_map U₀ hU₀inv hnullU₀, disjoint_iff]
          rw [← Submodule.map_inf _ U₀.injective_subtype, hW₁comp.disjoint.eq_bot,
            Submodule.map_bot]
        refine ⟨V₁, isCompl_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
        · rw [disjoint_iff, eq_bot_iff]
          intro x ⟨hxnull, hxV₁⟩
          have hxV₁' : x ∈ W₁.map U₀.subtype ⊔ U₁ := hxV₁
          rw [Submodule.mem_sup] at hxV₁'
          obtain ⟨w, hw, u, hu, hwu⟩ := hxV₁'
          have hu_sub : u = x - w := eq_sub_of_add_eq' hwu
          have hwU₀ : w ∈ U₀ := by obtain ⟨w₀, _, rfl⟩ := hw; exact w₀.2
          have hxU₀ : x ∈ U₀ := hnullU₀ hxnull
          have hu0 : u = 0 := (Submodule.mem_bot F).mp
            (hcomp.disjoint.le_bot ⟨hu_sub ▸ U₀.sub_mem hxU₀ hwU₀, hu⟩)
          rw [hu0, add_zero] at hwu
          rw [hwu] at hw
          exact hnull_disj.le_bot ⟨hxnull, hw⟩
        · rw [codisjoint_iff, eq_top_iff]
          have h1 : (⊤ : Submodule F W) ≤ U₀ ⊔ U₁ := hcomp.codisjoint.eq_top.symm.le
          have h2 : U₀ ⊔ U₁ = fittingNull F W T ⊔ V₁ := by
            rw [← hnull_eq, sup_comm (W₁.map U₀.subtype), sup_assoc]
          exact h2 ▸ h1
        · intro g hg
          rw [Submodule.map_sup]
          refine sup_le (le_trans ?_ le_sup_left) (le_trans (hU₁inv g hg) le_sup_right)
          rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          exact ⟨restrictEnd g U₀ (hU₀inv g hg) u,
            hW₁inv _ ⟨g, hg, rfl⟩ (Submodule.mem_map_of_mem hu), rfl⟩
        · refine le_antisymm ?_ (iSup₂_le fun g hg ↦ ?_)
          · refine sup_le ?_ ?_
            · have hW₁sub : W₁ ≤ ⨆ (h ∈ T₀), W₁.map h := hW₁map.le
              intro x hx
              obtain ⟨u, hu, rfl⟩ := hx
              have hu' : u ∈ ⨆ h ∈ T₀, W₁.map h := hW₁sub hu
              have hmap : (⨆ h ∈ T₀, W₁.map h).map U₀.subtype ≤
                  ⨆ g ∈ T, (W₁.map U₀.subtype ⊔ U₁).map g := by
                rw [Submodule.map_iSup]
                refine iSup_le fun h ↦ ?_
                rw [Submodule.map_iSup]
                refine iSup_le ?_
                rintro ⟨g, hg, rfl⟩
                refine le_iSup₂_of_le g hg ?_
                rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
                exact ⟨(v : W), Submodule.mem_sup_left ⟨v, hv, rfl⟩, rfl⟩
              exact hmap (Submodule.mem_map_of_mem hu')
            · exact le_iSup₂_of_le f₀ hf₀T (hU₁f₀ ▸ Submodule.map_mono le_sup_right)
          · have hin : V₁.map g ≤ V₁ := by
              rw [Submodule.map_sup]
              refine sup_le (le_trans ?_ le_sup_left) (le_trans (hU₁inv g hg) le_sup_right)
              rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
              exact ⟨restrictEnd g U₀ (hU₀inv g hg) u,
                hW₁inv _ ⟨g, hg, rfl⟩ (Submodule.mem_map_of_mem hu), rfl⟩
            exact hin
      · push Not at hnil
        have htop : fittingNull F W T = ⊤ :=
          eq_top_iff.mpr fun w _ ↦ mem_fittingNull_iff.mpr fun f hf ↦ hnil f hf w
        exact ⟨⊥, htop ▸ isCompl_top_bot, fun _ _ ↦ by simp, by
          simp only [Submodule.map_bot, iSup_bot]⟩
  exact aux (Module.finrank F V) V rfl S hcomm

end FittingNullProps

/-! ### 2. Engel subalgebras and Cartan Fitting decomposition -/

section LeibnizFitting

section

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- Right multiplications by mutually centralizing elements commute. -/
theorem rightMul_commute_of_lie_eq_zero {a b : L} (_hab : ⁅a, b⁆ = 0) (hba : ⁅b, a⁆ = 0) :
    Commute (RightLeibnizAlgebra.rightMul R L a) (RightLeibnizAlgebra.rightMul R L b) := by
  ext x
  change ⁅⁅x, b⁆, a⁆ = ⁅⁅x, a⁆, b⁆
  have h := RightLeibnizRing.lie_leibniz x b a
  rw [hba, RightLeibnizRing.lie_zero] at h
  exact (sub_eq_zero.mp h.symm)

private theorem derivation_pow_lie_eq_zero (D : RightLeibnizDerivation R L) :
    ∀ N : ℕ, ∀ x y : L, ∀ n m : ℕ, n + m = N →
      ((D : L →ₗ[R] L) ^ n) x = 0 → ((D : L →ₗ[R] L) ^ m) y = 0 →
      ((D : L →ₗ[R] L) ^ N) ⁅x, y⁆ = 0 := by
  intro N
  induction N with
  | zero =>
    intro x y n m hnm hx hy
    obtain rfl : n = 0 := by omega
    obtain rfl : m = 0 := by omega
    simp only [pow_zero, one_apply_eq_self] at hx hy ⊢
    rw [hx, RightLeibnizRing.zero_lie]
  | succ N ih =>
    intro x y n m hnm hx hy
    have hD : ((D : L →ₗ[R] L) ^ N) (D ⁅x, y⁆) = 0 := by
      rw [RightLeibnizDerivation.map_lie, map_add]
      have h1 : ((D : L →ₗ[R] L) ^ N) ⁅D x, y⁆ = 0 := by
        rcases n with _ | n'
        · simp only [pow_zero, one_apply_eq_self] at hx
          rw [hx, map_zero, RightLeibnizRing.zero_lie, map_zero]
        · apply ih (D x) y n' m (by omega) _ hy
          change ((D : L →ₗ[R] L) ^ n' * (D : L →ₗ[R] L)) x = 0
          rw [← pow_succ]
          exact hx
      have h2 : ((D : L →ₗ[R] L) ^ N) ⁅x, D y⁆ = 0 := by
        rcases m with _ | m'
        · simp only [pow_zero, one_apply_eq_self] at hy
          rw [hy, map_zero, RightLeibnizRing.lie_zero, map_zero]
        · apply ih x (D y) n m' (by omega) hx _
          change ((D : L →ₗ[R] L) ^ m' * (D : L →ₗ[R] L)) y = 0
          rw [← pow_succ]
          exact hy
      rw [h1, h2, add_zero]
    rw [pow_succ]
    exact hD

end

/-- The Engel subalgebra `E_L(A) = {x ∈ L | ∀ a ∈ A, ∃ k, (R_a ^ k) x = 0}` relative to an
abelian subalgebra `A : Subalgebra F L`. -/
@[expose] def engelSubalgebra (F : Type u) (L : Type v) [Field F] [RightLeibnizRing L]
    [RightLeibnizAlgebra F L] (A : Subalgebra F L) : Subalgebra F L where
  toSubmodule := fittingNull F L {RightLeibnizAlgebra.rightMul F L a | (a) (_ha : a ∈ A)}
  lie_mem' := by
    intro x y hx hy
    change x ∈ fittingNull F L {RightLeibnizAlgebra.rightMul F L a | (a) (_ha : a ∈ A)} at hx
    change y ∈ fittingNull F L {RightLeibnizAlgebra.rightMul F L a | (a) (_ha : a ∈ A)} at hy
    change ⁅x, y⁆ ∈ fittingNull F L {RightLeibnizAlgebra.rightMul F L a | (a) (_ha : a ∈ A)}
    rw [mem_fittingNull_iff] at hx hy ⊢
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨n, hn⟩ := hx (RightLeibnizAlgebra.rightMul F L a) ⟨a, ha, rfl⟩
    obtain ⟨m, hm⟩ := hy (RightLeibnizAlgebra.rightMul F L a) ⟨a, ha, rfl⟩
    exact ⟨n + m, derivation_pow_lie_eq_zero (RightLeibnizAlgebra.rightMulDeriv F L a)
      (n + m) x y n m rfl hn hm⟩

section

variable {F : Type u} [Field F]

@[simp] theorem engelSubalgebra_toSubmodule {L : Type v} [RightLeibnizRing L]
    [RightLeibnizAlgebra F L] (A : Subalgebra F L) :
    (engelSubalgebra F L A).toSubmodule =
      fittingNull F L {RightLeibnizAlgebra.rightMul F L a | (a) (_ha : a ∈ A)} := rfl

theorem le_engelSubalgebra_of_isAbelian {L : Type v} [RightLeibnizRing L]
    [RightLeibnizAlgebra F L] {A : Subalgebra F L} (hA : A.IsAbelian) :
    A ≤ engelSubalgebra F L A := by
  intro x hx
  rw [← Subalgebra.mem_toSubmodule, engelSubalgebra_toSubmodule, mem_fittingNull_iff]
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨1, by simpa using Subalgebra.isAbelian_iff.mp hA x hx a ha⟩

/-- Common kernel theorem for a commuting family of nilpotent linear endomorphisms on a nontrivial
finite-dimensional vector space. -/
theorem exists_ne_zero_forall_apply_eq_zero_of_commute {W : Type v} [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] [Nontrivial W] (S : Set (Module.End F W))
    (hcomm : ∀ f ∈ S, ∀ g ∈ S, Commute f g)
    (hnil : ∀ f ∈ S, ∀ w : W, ∃ k : ℕ, (f ^ k) w = 0) :
    ∃ w : W, w ≠ 0 ∧ ∀ f ∈ S, f w = 0 := by
  classical
  let m : ℕ := Module.finrank F (Submodule.span F S)
  have aux : ∀ (k : ℕ) (U : Type v) [AddCommGroup U] [Module F U]
      [FiniteDimensional F U] [Nontrivial U]
      (T : Set (Module.End F U)),
      Module.finrank F (Submodule.span F T) = k →
      (∀ f ∈ T, ∀ g ∈ T, Commute f g) →
      (∀ f ∈ T, ∀ u : U, ∃ r : ℕ, (f ^ r) u = 0) →
      ∃ u : U, u ≠ 0 ∧ ∀ f ∈ T, f u = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro U _ _ _ _ T hk hTcomm hTnil
      by_cases hzero : ∀ f ∈ T, f = (0 : Module.End F U)
      · obtain ⟨u, hu⟩ := exists_ne (0 : U)
        exact ⟨u, hu, fun f hf ↦ by rw [hzero f hf, LinearMap.zero_apply]⟩
      · push Not at hzero
        obtain ⟨f₀, hf₀T, hf₀ne⟩ := hzero
        have hker_nontriv : Nontrivial (LinearMap.ker f₀) := by
          rw [Submodule.nontrivial_iff_ne_bot, Ne, LinearMap.ker_eq_bot]
          intro hinj
          have hbij : Function.Bijective f₀ :=
            ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
          obtain ⟨u, hu⟩ := exists_ne (0 : U)
          obtain ⟨r, hr⟩ := hTnil f₀ hf₀T u
          have hr' : (f₀^[r]) u = 0 := by simpa [pow_apply_eq_iterate] using hr
          exact hu ((Function.Bijective.iterate hbij r).injective (by simpa using hr'))
        have hker_inv : ∀ g ∈ T, (LinearMap.ker f₀).map g ≤ LinearMap.ker f₀ := by
          intro g hg _ hug
          obtain ⟨u, hu, hu'⟩ := hug
          rw [← hu']
          rw [LinearMap.mem_ker, ← mul_apply_eq_comp, (hTcomm f₀ hf₀T g hg).eq,
            mul_apply_eq_comp, LinearMap.mem_ker.mp hu, map_zero]
        let K := LinearMap.ker f₀
        let T' : Set (Module.End F K) :=
          {restrictEnd g K (hker_inv g hg) | (g) (hg : g ∈ T)}
        let φ : Submodule.span F T →ₗ[F] Module.End F K :=
          { toFun := fun g ↦ restrictEnd g.1 K (fun _ ⟨u, hu, huu⟩ ↦ by
              subst huu
              have hinv : ∀ h ∈ Submodule.span F T, K.map h ≤ K := by
                intro h hh
                induction hh using Submodule.span_induction with
                | mem x hx => exact hker_inv x hx
                | zero => simp
                | add x y _ _ hx hy =>
                  rintro _ ⟨v, hv, hv'⟩
                  rw [← hv']
                  exact K.add_mem (hx ⟨v, hv, rfl⟩) (hy ⟨v, hv, rfl⟩)
                | smul r x _ hx =>
                  rintro _ ⟨v, hv, hv'⟩
                  rw [← hv']
                  exact K.smul_mem r (hx ⟨v, hv, rfl⟩)
              exact hinv g.1 g.2 ⟨u, hu, rfl⟩)
            map_add' := fun a b ↦ by ext ⟨u, _⟩; rfl
            map_smul' := fun r a ↦ by ext ⟨u, _⟩; rfl }
        have hspan_le : Submodule.span F T' ≤ LinearMap.range φ := by
          rw [Submodule.span_le]
          rintro _ ⟨g, hg, rfl⟩
          refine ⟨⟨g, Submodule.subset_span hg⟩, by ext ⟨u, _⟩; rfl⟩
        have hf₀_ker : (⟨f₀, Submodule.subset_span hf₀T⟩ : Submodule.span F T) ∈
            LinearMap.ker φ := by
          rw [LinearMap.mem_ker]
          ext ⟨u, hu⟩
          exact LinearMap.mem_ker.mp hu
        have hf₀_ne0 : (⟨f₀, Submodule.subset_span hf₀T⟩ : Submodule.span F T) ≠ 0 :=
          fun h ↦ hf₀ne (congrArg Subtype.val h)
        have hker_nontriv2 : Nontrivial (LinearMap.ker φ) :=
          (Submodule.nontrivial_iff_ne_bot).mpr
            ((Submodule.ne_bot_iff _).mpr ⟨_, hf₀_ker, hf₀_ne0⟩)
        have hker_pos : 0 < Module.finrank F (LinearMap.ker φ) := Module.finrank_pos
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        have hT'_lt : Module.finrank F (Submodule.span F T') < k := by
          have hle := Submodule.finrank_mono hspan_le
          omega
        have hT'comm : ∀ a ∈ T', ∀ b ∈ T', Commute a b := by
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
          ext ⟨u, _⟩
          exact DFunLike.congr_fun (hTcomm a ha b hb).eq u
        have hT'nil : ∀ a ∈ T', ∀ u : K, ∃ r : ℕ, (a ^ r) u = 0 := by
          rintro _ ⟨a, ha, rfl⟩ ⟨u, hu⟩
          obtain ⟨r, hr⟩ := hTnil a ha u
          exact ⟨r, Subtype.ext (by rw [restrictEnd_pow]; exact hr)⟩
        obtain ⟨⟨w, hwK⟩, hw0, hwT'⟩ :=
          ih (Module.finrank F (Submodule.span F T')) hT'_lt K T' rfl hT'comm hT'nil
        refine ⟨w, fun h ↦ hw0 (Subtype.ext h), fun g hg ↦ ?_⟩
        exact congrArg Subtype.val (hwT' _ ⟨g, hg, rfl⟩)
  exact aux m W S rfl hcomm hnil

/-- If `A` is an abelian subalgebra of a finite-dimensional right Leibniz algebra `L` that is
self-idealising (`A.idealiser = A`), then `fittingNull` relative to `A` equals `A`. -/
theorem fittingNull_eq_of_isAbelian_of_idealiser_eq_self {L : Type v} [RightLeibnizRing L]
    [RightLeibnizAlgebra F L] [FiniteDimensional F L] {A : Subalgebra F L} (hA : A.IsAbelian)
    (hid : A.idealiser = A) :
    fittingNull F L {RightLeibnizAlgebra.rightMul F L a | (a) (_ha : a ∈ A)} = A.toSubmodule := by
  have hle : A.toSubmodule ≤
      fittingNull F L {RightLeibnizAlgebra.rightMul F L a | (a) (_ha : a ∈ A)} :=
    le_engelSubalgebra_of_isAbelian hA
  refine le_antisymm ?_ hle
  let E := engelSubalgebra F L A
  have hAE : A ≤ E := le_engelSubalgebra_of_isAbelian hA
  by_contra hnot
  have hnot' : E.toSubmodule ≠ A.toSubmodule := fun h ↦ hnot (h ▸ le_rfl)
  have hlt : A.toSubmodule < E.toSubmodule := lt_of_le_of_ne hle (Ne.symm hnot')
  let A_in_E : Submodule F E.toSubmodule := A.toSubmodule.comap E.toSubmodule.subtype
  have hne_top : A_in_E ≠ ⊤ := by
    intro htop
    have hE_le_A : E.toSubmodule ≤ A.toSubmodule := by
      intro x hx
      have hx' : (⟨x, hx⟩ : E.toSubmodule) ∈ A_in_E := htop ▸ Submodule.mem_top
      exact hx'
    exact hlt.ne (le_antisymm hle hE_le_A)
  let Q := E.toSubmodule ⧸ A_in_E
  have : Nontrivial Q := (Submodule.Quotient.nontrivial_iff).mpr hne_top
  have hcomm_E : ∀ a ∈ A, ∀ b ∈ A,
      Commute (RightLeibnizAlgebra.rightMul F L a) (RightLeibnizAlgebra.rightMul F L b) :=
    fun a ha b hb ↦ rightMul_commute_of_lie_eq_zero
      (Subalgebra.isAbelian_iff.mp hA a ha b hb) (Subalgebra.isAbelian_iff.mp hA b hb a ha)
  have hEinv : ∀ (a : L), a ∈ A →
      E.toSubmodule.map (RightLeibnizAlgebra.rightMul F L a) ≤ E.toSubmodule := by
    rintro a ha _ ⟨u, hu, rfl⟩
    exact E.lie_mem hu (hAE ha)
  have hAinv : ∀ (a : L) (ha : a ∈ A), A_in_E ≤ A_in_E.comap
      (restrictEnd (RightLeibnizAlgebra.rightMul F L a) E.toSubmodule (hEinv a ha)) := by
    intro a ha ⟨x, _⟩ hxA
    change ⁅x, a⁆ ∈ A
    rw [Subalgebra.isAbelian_iff.mp hA x hxA a ha]
    exact zero_mem A
  let mapQ : ∀ (a : L) (ha : a ∈ A), Module.End F Q := fun a ha ↦
    Submodule.mapQ A_in_E A_in_E
      (restrictEnd (RightLeibnizAlgebra.rightMul F L a) E.toSubmodule (hEinv a ha)) (hAinv a ha)
  let S_Q : Set (Module.End F Q) := {mapQ a ha | (a) (ha : a ∈ A)}
  have hQcomm : ∀ f ∈ S_Q, ∀ g ∈ S_Q, Commute f g := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    apply LinearMap.ext
    intro q
    change mapQ a ha (mapQ b hb q) = mapQ b hb (mapQ a ha q)
    induction q using Submodule.Quotient.induction_on with | _ u =>
    change Submodule.Quotient.mk (⟨⁅⁅u.1, b⁆, a⁆, _⟩ : E.toSubmodule) =
      Submodule.Quotient.mk (⟨⁅⁅u.1, a⁆, b⁆, _⟩ : E.toSubmodule)
    congr 2
    exact DFunLike.congr_fun (hcomm_E a ha b hb).eq u.1
  have hQnil : ∀ f ∈ S_Q, ∀ q : Q, ∃ k : ℕ, (f ^ k) q = 0 := by
    rintro _ ⟨a, ha, rfl⟩ q
    induction q using Submodule.Quotient.induction_on with | _ u =>
    have huE : (u : L) ∈ fittingNull F L
        {RightLeibnizAlgebra.rightMul F L a | (a) (_ha : a ∈ A)} := u.2
    rw [mem_fittingNull_iff] at huE
    obtain ⟨k, hk⟩ := huE (RightLeibnizAlgebra.rightMul F L a) ⟨a, ha, rfl⟩
    refine ⟨k, ?_⟩
    have hpow : ∀ r : ℕ, (mapQ a ha ^ r) (Submodule.Quotient.mk u) =
        Submodule.Quotient.mk ((restrictEnd (RightLeibnizAlgebra.rightMul F L a) E.toSubmodule
          (hEinv a ha) ^ r) u) := by
      intro r
      induction r with
      | zero => rfl
      | succ r ihr => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ihr]; rfl
    rw [hpow k, Submodule.Quotient.mk_eq_zero]
    change ((restrictEnd (RightLeibnizAlgebra.rightMul F L a) E.toSubmodule
      (hEinv a ha) ^ k) u : L) ∈ A
    rw [restrictEnd_pow, hk]
    exact zero_mem A
  have : FiniteDimensional F Q := inferInstance
  obtain ⟨q, hq0, hqS⟩ := exists_ne_zero_forall_apply_eq_zero_of_commute S_Q hQcomm hQnil
  obtain ⟨⟨x, hxE⟩, rfl⟩ := Submodule.Quotient.mk_surjective A_in_E q
  have hxA : x ∉ A := fun hxA ↦ hq0 ((Submodule.Quotient.mk_eq_zero A_in_E).mpr hxA)
  have hright : ∀ b ∈ A, ⁅x, b⁆ ∈ A := by
    intro b hb
    have h0 := hqS (mapQ b hb) ⟨b, hb, rfl⟩
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  have hleft : ∀ a ∈ A, ⁅a, x⁆ ∈ A := by
    intro a ha
    have hmem_id : ⁅a, x⁆ ∈ A.idealiser := by
      rw [Subalgebra.mem_idealiser_iff]
      intro b hb
      have h1 : ⁅⁅a, x⁆, b⁆ = 0 := by
        rw [RightLeibnizRing.lie_right_leibniz, Subalgebra.isAbelian_iff.mp hA a ha b hb,
          RightLeibnizRing.zero_lie, zero_add,
          Subalgebra.isAbelian_iff.mp hA a ha ⁅x, b⁆ (hright b hb)]
      have h2 : ⁅b, ⁅a, x⁆⁆ = 0 := by
        rw [RightLeibnizRing.lie_leibniz, Subalgebra.isAbelian_iff.mp hA b hb a ha,
          RightLeibnizRing.zero_lie, zero_sub]
        have h3 : ⁅⁅b, x⁆, a⁆ = 0 := by
          rw [RightLeibnizRing.lie_right_leibniz, Subalgebra.isAbelian_iff.mp hA b hb a ha,
            RightLeibnizRing.zero_lie, zero_add,
            Subalgebra.isAbelian_iff.mp hA b hb ⁅x, a⁆ (hright a ha)]
        rw [h3, neg_zero]
      rw [h1, h2]
      exact ⟨zero_mem A, zero_mem A⟩
    rwa [hid] at hmem_id
  have hx_id : x ∈ A.idealiser :=
    Subalgebra.mem_idealiser_iff.mpr fun b hb ↦ ⟨hright b hb, hleft b hb⟩
  rw [hid] at hx_id
  exact hxA hx_id

/-- Fitting decomposition relative to an abelian subalgebra `A` with `A.idealiser = A`:
`L = A ⊕ L₁` with `[L₁, A] = L₁` and `L₁ ≤ L^2`. -/
theorem fitting_decomposition_of_isAbelian_of_idealiser_eq_self {L : Type v} [RightLeibnizRing L]
    [RightLeibnizAlgebra F L] [FiniteDimensional F L] {A : Subalgebra F L} (hA : A.IsAbelian)
    (hid : A.idealiser = A) :
    ∃ L₁ : Submodule F L, IsCompl A.toSubmodule L₁ ∧
      RightLeibnizAlgebra.bracketSubmodule F L L₁ A.toSubmodule = L₁ ∧
      L₁ ≤ RightLeibnizAlgebra.lowerCentralSeries F L 1 := by
  let S : Set (Module.End F L) := {RightLeibnizAlgebra.rightMul F L a | (a) (ha : a ∈ A)}
  have hcomm : ∀ f ∈ S, ∀ g ∈ S, Commute f g := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact rightMul_commute_of_lie_eq_zero
      (Subalgebra.isAbelian_iff.mp hA a ha b hb) (Subalgebra.isAbelian_iff.mp hA b hb a ha)
  obtain ⟨L₁, hcomp, hinv, hmap⟩ := exists_fitting_isCompl_of_commute S hcomm
  rw [fittingNull_eq_of_isAbelian_of_idealiser_eq_self hA hid] at hcomp
  have hbr : RightLeibnizAlgebra.bracketSubmodule F L L₁ A.toSubmodule = L₁ := by
    refine le_antisymm ?_ ?_
    · rw [RightLeibnizAlgebra.bracketSubmodule_le_iff]
      intro x hx a ha
      exact hinv (RightLeibnizAlgebra.rightMul F L a) ⟨a, ha, rfl⟩ (Submodule.mem_map_of_mem hx)
    · conv_lhs => rw [hmap]
      refine iSup₂_le ?_
      rintro _ ⟨a, ha, rfl⟩ _ ⟨x, hx, rfl⟩
      exact RightLeibnizAlgebra.lie_mem_bracketSubmodule hx ha
  have hL2 : L₁ ≤ RightLeibnizAlgebra.lowerCentralSeries F L 1 := by
    rw [← hbr, RightLeibnizAlgebra.lowerCentralSeries_succ,
      RightLeibnizAlgebra.lowerCentralSeries_zero]
    exact RightLeibnizAlgebra.bracketSubmodule_mono le_top le_top
  exact ⟨L₁, hcomp, hbr, hL2⟩

/-- Over an algebraically closed field, any commuting family of linear endomorphisms on a
nontrivial finite-dimensional vector space admits a common eigenvector. -/
theorem exists_common_eigenvector_of_commute [IsAlgClosed F] {W : Type v} [AddCommGroup W]
    [Module F W] [FiniteDimensional F W] [Nontrivial W] (S : Set (Module.End F W))
    (hcomm : ∀ f ∈ S, ∀ g ∈ S, Commute f g) :
    ∃ (w : W) (μ : Module.End F W → F), w ≠ 0 ∧ ∀ f ∈ S, f w = μ f • w := by
  classical
  let m : ℕ := Module.finrank F W
  have aux : ∀ (n : ℕ) (U : Type v) [AddCommGroup U] [Module F U] [FiniteDimensional F U]
      [Nontrivial U], Module.finrank F U = n →
      ∀ (T : Set (Module.End F U)), (∀ f ∈ T, ∀ g ∈ T, Commute f g) →
      ∃ (u : U) (μ : Module.End F U → F), u ≠ 0 ∧ ∀ f ∈ T, f u = μ f • u := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U _ _ _ _ hn T hTcomm
      by_cases hscalar : ∀ f ∈ T, ∃ c : F, f = c • LinearMap.id
      · choose c hc using fun f : T ↦ hscalar f.1 f.2
        obtain ⟨u, hu⟩ := exists_ne (0 : U)
        refine ⟨u, fun f ↦ if hf : f ∈ T then c ⟨f, hf⟩ else 0, hu, fun f hf ↦ ?_⟩
        simp only [hf, ↓reduceDIte]
        exact DFunLike.congr_fun (hc ⟨f, hf⟩) u
      · push Not at hscalar
        obtain ⟨f₀, hf₀T, hf₀not⟩ := hscalar
        obtain ⟨c₀, hc₀⟩ := Module.End.exists_eigenvalue f₀
        let E₀ : Submodule F U := f₀.eigenspace c₀
        have hE₀_nontriv : Nontrivial E₀ := Submodule.nontrivial_iff_ne_bot.mpr hc₀
        have hE₀_lt : E₀ < ⊤ := by
          rw [lt_top_iff_ne_top]
          intro htop
          apply hf₀not c₀
          ext u
          have hu : u ∈ E₀ := htop ▸ Submodule.mem_top
          exact Module.End.mem_eigenspace_iff.mp hu
        have hE₀_dim : Module.finrank F E₀ < n := hn ▸ Submodule.finrank_lt hE₀_lt.ne
        have hE₀_inv : ∀ g ∈ T, E₀.map g ≤ E₀ := by
          intro g hg _ hug
          obtain ⟨u, hu, hu'⟩ := hug
          rw [← hu']
          have hu'' : u ∈ f₀.eigenspace c₀ := hu
          rw [Module.End.mem_eigenspace_iff] at hu'' ⊢
          rw [← mul_apply_eq_comp, (hTcomm f₀ hf₀T g hg).eq, mul_apply_eq_comp, hu'', map_smul]
        let T₀ : Set (Module.End F E₀) := {restrictEnd g E₀ (hE₀_inv g hg) | (g) (hg : g ∈ T)}
        have hT₀comm : ∀ a ∈ T₀, ∀ b ∈ T₀, Commute a b := by
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
          ext ⟨u, _⟩
          exact DFunLike.congr_fun (hTcomm a ha b hb).eq u
        obtain ⟨⟨u, huE₀⟩, μ₀, hu0, huT₀⟩ := ih (Module.finrank F E₀) hE₀_dim E₀ rfl T₀ hT₀comm
        refine ⟨u, fun f ↦ if hf : f ∈ T then μ₀ (restrictEnd f E₀ (hE₀_inv f hf)) else 0,
          fun h ↦ hu0 (Subtype.ext h), fun f hf ↦ ?_⟩
        simp only [hf, ↓reduceDIte]
        exact congrArg Subtype.val (huT₀ _ ⟨f, hf, rfl⟩)
  exact aux m W rfl S hcomm

/-- Every commuting subspace `D` of endomorphisms of a 2-dimensional vector space has dimension at
most `2`. -/
theorem finrank_le_two_of_commute_dim_two {W : Type v} [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (hdim : Module.finrank F W = 2)
    (D : Submodule F (Module.End F W)) (hcomm : ∀ f ∈ D, ∀ g ∈ D, Commute f g) :
    Module.finrank F D ≤ 2 := by
  by_cases hscalar : ∀ f ∈ D, ∃ c : F, f = c • LinearMap.id
  · have hle : D ≤ F ∙ (LinearMap.id : Module.End F W) := by
      intro f hf
      obtain ⟨c, rfl⟩ := hscalar f hf
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
    have hid0 : (LinearMap.id : Module.End F W) ≠ 0 := by
      intro h
      let b := Module.finBasisOfFinrankEq F W hdim
      have h0 : b 0 = 0 := by
        have h1 : (LinearMap.id : Module.End F W) (b 0) = (0 : Module.End F W) (b 0) :=
          DFunLike.congr_fun h (b 0)
        simpa using h1
      exact b.ne_zero 0 h0
    exact le_trans (Submodule.finrank_mono hle) (by rw [finrank_span_singleton hid0]; norm_num)
  · push Not at hscalar
    obtain ⟨f₀, hf₀D, hf₀not⟩ := hscalar
    have hex : ∃ v : W, LinearIndependent F ![v, f₀ v] := by
      by_contra hno
      push Not at hno
      have hcol : ∀ w : W, ∃ c : F, f₀ w = c • w := by
        intro w
        by_cases hw0 : w = 0
        · subst hw0; exact ⟨0, by simp⟩
        · have hdep := hno w
          rw [Fintype.linearIndependent_iff] at hdep
          push Not at hdep
          obtain ⟨g, hg0, hne0⟩ := hdep
          have hg1 : g 1 ≠ 0 := by
            intro hg10
            have h0 : g 0 = 0 := by
              have hgsum : g 0 • w + g 1 • f₀ w = 0 := by simpa [Fin.sum_univ_two] using hg0
              rw [hg10, zero_smul, add_zero] at hgsum
              exact (smul_eq_zero.mp hgsum).resolve_right hw0
            obtain ⟨i, hi⟩ := hne0
            fin_cases i
            · exact hi h0
            · exact hi hg10
          refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
          have hgsum : g 0 • w + g 1 • f₀ w = 0 := by simpa [Fin.sum_univ_two] using hg0
          have h1 : g 1 • f₀ w = -(g 0 • w) := eq_neg_of_add_eq_zero_right hgsum
          have h2 := congrArg (fun z ↦ (g 1)⁻¹ • z) h1
          simp only [smul_smul, inv_mul_cancel₀ hg1, one_smul, smul_neg] at h2
          simpa [neg_mul] using h2
      let b := Module.finBasisOfFinrankEq F W hdim
      obtain ⟨c₀, hc₀⟩ := hcol (b 0)
      obtain ⟨c₁, hc₁⟩ := hcol (b 1)
      obtain ⟨c, hc⟩ := hcol (b 0 + b 1)
      have hsum : c₀ • b 0 + c₁ • b 1 = c • b 0 + c • b 1 := by
        rw [← hc₀, ← hc₁, ← map_add, hc, smul_add]
      have hlin : (c₀ - c) • b 0 + (c₁ - c) • b 1 = 0 := by
        rw [sub_smul, sub_smul]
        have := sub_eq_zero.mpr hsum
        abel_nf at this ⊢
        exact this
      have hcoords : c₀ - c = 0 ∧ c₁ - c = 0 := by
        have hli := b.linearIndependent
        rw [Fintype.linearIndependent_iff] at hli
        have hli0 := hli (fun i : Fin 2 ↦ if i = 0 then c₀ - c else c₁ - c)
          (by simpa [Fin.sum_univ_two] using hlin)
        exact ⟨by simpa using hli0 0, by simpa using hli0 1⟩
      have hc0eq : c₀ = c₁ := by rw [sub_eq_zero.mp hcoords.1, sub_eq_zero.mp hcoords.2]
      apply hf₀not c₀
      apply b.ext
      intro i; fin_cases i
      · exact hc₀
      · change f₀ (b 1) = (c₀ • (LinearMap.id : Module.End F W)) (b 1)
        rw [hc₁, hc0eq]; rfl
    obtain ⟨v, hv⟩ := hex
    let b : Module.Basis (Fin 2) F W :=
      basisOfLinearIndependentOfCardEqFinrank hv (by rw [hdim, Fintype.card_fin])
    have hb0 : b 0 = v := by simp [b, basisOfLinearIndependentOfCardEqFinrank]
    have hb1 : b 1 = f₀ v := by simp [b, basisOfLinearIndependentOfCardEqFinrank]
    have hD_le : D ≤ Submodule.span F ({LinearMap.id, f₀} : Set (Module.End F W)) := by
      intro g hg
      let α : F := b.repr (g v) 0
      let β : F := b.repr (g v) 1
      have hgv : g v = α • v + β • f₀ v := by
        have hsum := b.sum_repr (g v)
        rw [Fin.sum_univ_two, hb0, hb1] at hsum
        exact hsum.symm
      have hgf0v : g (f₀ v) = (α • (LinearMap.id : Module.End F W) + β • f₀) (f₀ v) := by
        calc g (f₀ v) = (g * f₀) v := rfl
          _ = (f₀ * g) v := by rw [(hcomm g hg f₀ hf₀D).eq]
          _ = f₀ (g v) := rfl
          _ = f₀ (α • v + β • f₀ v) := by rw [hgv]
          _ = α • f₀ v + β • f₀ (f₀ v) := by rw [map_add, map_smul, map_smul]
          _ = (α • (LinearMap.id : Module.End F W) + β • f₀) (f₀ v) := by
            simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
      have hgeq : g = α • (LinearMap.id : Module.End F W) + β • f₀ := by
        apply b.ext
        intro i; fin_cases i
        · change g (b 0) = (α • (LinearMap.id : Module.End F W) + β • f₀) (b 0)
          rw [hb0, hgv]; simp
        · change g (b 1) = (α • (LinearMap.id : Module.End F W) + β • f₀) (b 1)
          rw [hb1, hgf0v]
      rw [hgeq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ α (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ β (Submodule.subset_span (by simp)))
    have hfin : ({LinearMap.id, f₀} : Set (Module.End F W)).Finite := by simp
    exact le_trans (Submodule.finrank_mono hD_le)
      (le_trans (finrank_span_le_ncard _ hfin) (Set.ncard_insert_le _ _ |>.trans (by simp)))

end

end LeibnizFitting

end FittingAndCommuting

end Papers.arxiv_2105_06797
