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

public import Papers.arxiv_2105_05671.Defs

/-!
# Non-Spherical Wilson Surfaces on CW-Complexes (Appendix A)

This module formalizes Appendix A (`\label{app:surface}`, `main.tex:555-584`) of
`arXiv:2105.05671v2`:
field configurations on a pointed CW-complex valued in an arbitrary crossed module
$\mathbb{G} = (\mathcal{E}, \Phi, \Delta, \rhd)$ (`IsCrossedModule`), represented via
`CrossedModuleHom` out of the relative homotopy crossed module $\partial : \pi_2(X, X_1, *) \to
\pi_1(X_1, *)$ together with the surjective Hurewicz homomorphisms $h_2 : \pi_2(X, X_1, *) \to
H_2(X, X_1)$ and $h_1 : \pi_1(X_1, *) \to H_1(X_1)$ (`RelativeHurewiczData`).

We prove:
1. Inverse closure of the relative Hurewicz kernel generators $\{(\gamma \rhd \tau)\tau^{-1}\}$, so
   every $\sigma_0 \in \ker(h_2)$ is a finite product $\prod_{i=1}^n (\gamma_i \rhd \tau_i)
   \tau_i^{-1}$ (`mem_ker_h2_iff_list_prod`, `main.tex:566, 574`).
2. For any relative cycle $\sigma$ ($\partial_H(h_2(\sigma)) = 1$), $\Delta(\varphi_\sigma) \in
   \mathrm{im}(\Delta) \cap [\mathcal{E}, \mathcal{E}]$, hence $\varepsilon_{\partial\sigma} = 1$
   and $\varphi_\sigma \in \ker(\Delta)$ whenever $\mathrm{im}(\Delta) \cap [\mathcal{E},
   \mathcal{E}] = \{1\}$ (in particular whenever $\mathcal{E}$ is abelian, `main.tex:568`).
3. Gauge invariance of $\varphi_\sigma$ under $\varphi_\sigma \mapsto \xi_{b(\sigma)} \rhd
   (\psi_{\partial\sigma}^{(\varepsilon)} \varphi_\sigma)$ (Eq. (A.1)) when $\mathcal{E}$ acts
   trivially on $\ker(\Delta)$ (`wilsonSurface_gauge_invariant`, `main.tex:570-573`), using the
   commutativity of $\ker(\Delta)$ (`IsCrossedModule.instCommGroupKer`).
4. Cycle-representative independence $\varphi_{\sigma'} = \varphi_\sigma$ via Eq. (A.2) under
   either of the two sufficient conditions of `main.tex:578-584`:
   - flatness $\varepsilon_{\partial\tau} = 1$ for all $\tau$ ($J_1 = \infty$), or
   - triviality of the $\mathcal{E}$-action along $\varepsilon_\gamma$, which holds automatically
     when $\mathrm{im}(\Delta)$ acts trivially on $\Phi$ and the descended cokernel holonomy
     $\overline{\varepsilon} : \pi_1(X_1, *) \to \pi_1(\Delta) = \mathcal{E}/\mathrm{im}(\Delta)$
     is trivial ($Q = 1$).
5. Concrete non-vacuous instantiation on the paper's crossed module `zmod4DoubleHom` over the
   2-torus CW-complex (`torusHurewiczData`).

## Main declarations

- `RelativeHurewiczData`, `mem_ker_h2_iff_list_prod`.
- `bdy_phi_mem_range_inf_commutator_of_cycle`, `phi_mem_ker_of_cycle`, `phi_mem_ker_of_cycle_comm`.
- `wilsonSurface_gauge_invariant`, `phi_mul_ker_eq_list_prod`.
- `phi_indep_of_rep_of_flat`, `phi_indep_of_rep_of_trivial_piOne`.
- `torusHurewiczData`, `exists_nontrivial_zmod4_wilsonSurface`.

## Source correspondence

- `main.tex:559-567`: `RelativeHurewiczData`, `peifferGenSet_inv_mem`, `mem_ker_h2_iff_list_prod`.
- `main.tex:568-573`, Eq. (A.1): `bdy_phi_mem_range_inf_commutator_of_cycle`,
  `phi_mem_ker_of_cycle`, `wilsonSurface_gauge_invariant`.
- `main.tex:574-584`, Eq. (A.2): `phi_mul_ker_eq_list_prod`, `phi_indep_of_rep_of_flat`,
  `phi_indep_of_rep_of_trivial_action`, `phi_indep_of_rep_of_trivial_piOne`, `torusHurewiczData`.

## Formalization Notes

None in Appendix A.
-/

@[expose] public section

namespace Papers.arxiv_2105_05671

open PaperLib

/-! ### 1. Commutative Hurewicz Diagram and Kernel Generator Products -/

/-- Generator set $\{(\gamma \rhd \tau)\tau^{-1}\}$ of the relative Hurewicz kernel $\ker(h_2)$
(`main.tex:566`). -/
def peifferGenSet (π₁ π₂ : Type*) [Group π₁] [Group π₂] [MulDistribMulAction π₁ π₂] : Set π₂ :=
  { x | ∃ (γ : π₁) (τ : π₂), x = (γ • τ) * τ⁻¹ }

/-- The generator set $\{(\gamma \rhd \tau)\tau^{-1}\}$ is closed under group inversion:
$((\gamma \rhd \tau)\tau^{-1})^{-1} =
  (\gamma^{-1} \rhd (\gamma \rhd \tau))(\gamma \rhd \tau)^{-1}$. -/
theorem peifferGenSet_inv_mem {π₁ π₂ : Type*} [Group π₁] [Group π₂] [MulDistribMulAction π₁ π₂]
    {x : π₂} (hx : x ∈ peifferGenSet π₁ π₂) : x⁻¹ ∈ peifferGenSet π₁ π₂ := by
  rcases hx with ⟨γ, τ, rfl⟩
  refine ⟨γ⁻¹, γ • τ, ?_⟩
  rw [inv_smul_smul, mul_inv_rev, inv_inv]

@[simp]
theorem one_mem_peifferGenSet (π₁ π₂ : Type*) [Group π₁] [Group π₂] [MulDistribMulAction π₁ π₂] :
    (1 : π₂) ∈ peifferGenSet π₁ π₂ :=
  ⟨1, 1, by simp⟩

/-- Commutative diagram of Appendix A (`main.tex:560-567`) linking the relative homotopy crossed
module $\partial : \pi_2(X, X_1, *) \to \pi_1(X_1, *)$ to both homology via the Hurewicz
homomorphisms $(h_2, h_1)$ and a target crossed module $\Delta : \Phi \to \mathcal{E}$ via a flat
2-group field $(\varphi, \varepsilon)$. -/
structure RelativeHurewiczData
    {Φ E π₂ π₁ H₂ H₁ : Type*}
    [Group Φ] [Group E] [MulDistribMulAction E Φ]
    [Group π₂] [Group π₁] [MulDistribMulAction π₁ π₂]
    [Group H₂] [Group H₁]
    (Δ : Φ →* E) [IsCrossedModule Δ]
    (bdy : π₂ →* π₁) [IsCrossedModule bdy] where
  /-- Flat crossed-module homomorphism $(\varphi, \varepsilon) : (\pi_2 \to \pi_1) \to
  (\Phi \to \mathcal{E})$. -/
  field : CrossedModuleHom bdy Δ
  /-- Relative Hurewicz homomorphism $h_2 : \pi_2(X, X_1, *) \to H_2(X, X_1)$. -/
  h₂ : π₂ →* H₂
  /-- Absolute 1-skeleton Hurewicz homomorphism $h_1 : \pi_1(X_1, *) \to H_1(X_1)$. -/
  h₁ : π₁ →* H₁
  /-- Homological connecting boundary $\partial_H : H_2(X, X_1) \to H_1(X_1)$. -/
  bdyH : H₂ →* H₁
  /-- Surjectivity of $h_2$ (`main.tex:566`). -/
  h₂_surj : Function.Surjective h₂
  /-- Surjectivity of $h_1$ (`main.tex:566`). -/
  h₁_surj : Function.Surjective h₁
  /-- Commutativity $\partial_H \circ h_2 = h_1 \circ \partial$ (`main.tex:568`). -/
  comm_hurewicz : ∀ σ : π₂, bdyH (h₂ σ) = h₁ (bdy σ)
  /-- Hurewicz theorem on $X_1$: $\ker(h_1) = [\pi_1, \pi_1]$ (`main.tex:566`). -/
  ker_h₁ : h₁.ker = commutator π₁
  /-- Relative Hurewicz theorem: $\ker(h_2)$ is generated by $\{(\gamma \rhd \tau)\tau^{-1}\}$
  (`main.tex:566`). -/
  ker_h₂ : h₂.ker = Subgroup.closure (peifferGenSet π₁ π₂)

section GeneralCrossedModule

variable {Φ E π₂ π₁ H₂ H₁ : Type*}
  [Group Φ] [Group E] [MulDistribMulAction E Φ]
  [Group π₂] [Group π₁] [MulDistribMulAction π₁ π₂]
  [Group H₂] [Group H₁]
  {Δ : Φ →* E} [IsCrossedModule Δ]
  {bdy : π₂ →* π₁} [IsCrossedModule bdy]

/-- Shorthand $\varphi : \pi_2 \to \Phi$ for the top component of `D.field`. -/
def RelativeHurewiczData.φ (D : RelativeHurewiczData (H₂ := H₂) (H₁ := H₁) Δ bdy) : π₂ →* Φ :=
  D.field.homTop

/-- Shorthand $\varepsilon : \pi_1 \to \mathcal{E}$ for the base component of `D.field`. -/
def RelativeHurewiczData.ε (D : RelativeHurewiczData (H₂ := H₂) (H₁ := H₁) Δ bdy) : π₁ →* E :=
  D.field.homBot

/-- Every $\sigma_0 \in \ker(h_2)$ is a finite product $\prod_{i=1}^n (\gamma_i \rhd \tau_i)
\tau_i^{-1}$ (`main.tex:574`). -/
theorem mem_ker_h2_iff_list_prod (D : RelativeHurewiczData (H₂ := H₂) (H₁ := H₁) Δ bdy)
    (σ₀ : π₂) :
    σ₀ ∈ D.h₂.ker ↔
      ∃ l : List (π₁ × π₂), σ₀ = (l.map (fun p ↦ (p.1 • p.2) * p.2⁻¹)).prod := by
  rw [D.ker_h₂]
  constructor
  · intro hmem
    induction hmem using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨γ, τ, rfl⟩
      exact ⟨[(γ, τ)], by simp⟩
    | one =>
      exact ⟨[], rfl⟩
    | mul x y _ _ ihx ihy =>
      rcases ihx with ⟨lx, rfl⟩
      rcases ihy with ⟨ly, rfl⟩
      exact ⟨lx ++ ly, by simp [List.map_append, List.prod_append]⟩
    | inv x _ ihx =>
      rcases ihx with ⟨l, rfl⟩
      -- Reverse the list and invert each generator via peifferGenSet_inv_mem
      have hrev : ∀ l' : List (π₁ × π₂),
          ∃ l_inv : List (π₁ × π₂),
            ((l'.map (fun p ↦ (p.1 • p.2) * p.2⁻¹)).prod)⁻¹ =
              (l_inv.map (fun p ↦ (p.1 • p.2) * p.2⁻¹)).prod := by
        intro l'
        induction l' with
        | nil => exact ⟨[], by simp⟩
        | cons p rest ih =>
          rcases ih with ⟨l_rest, hrest⟩
          refine ⟨l_rest ++ [(p.1⁻¹, p.1 • p.2)], ?_⟩
          simp only [List.map_cons, List.prod_cons, mul_inv_rev, hrest, List.map_append,
            List.prod_append, List.prod_cons, List.map_nil, List.prod_nil, mul_one,
            inv_smul_smul, inv_inv]
      exact hrev l
  · rintro ⟨l, rfl⟩
    induction l with
    | nil => exact Subgroup.one_mem _
    | cons p rest ih =>
      simp only [List.map_cons, List.prod_cons]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨p.1, p.2, rfl⟩) ih

/-! ### 2. Cycle Condition and Gauge Invariance (Eq. (A.1)) -/

/-- If $\sigma \in \pi_2$ represents a relative cycle ($\partial_H(h_2(\sigma)) = 1$), then
$\Delta(\varphi_\sigma) \in \mathrm{im}(\Delta) \cap [\mathcal{E}, \mathcal{E}]$
(`main.tex:568`). -/
theorem bdy_phi_mem_range_inf_commutator_of_cycle
    (D : RelativeHurewiczData (H₂ := H₂) (H₁ := H₁) Δ bdy) {σ : π₂}
    (hcyc : D.bdyH (D.h₂ σ) = 1) :
    Δ (D.φ σ) ∈ Δ.range ⊓ commutator E := by
  refine ⟨⟨D.φ σ, rfl⟩, ?_⟩
  have hker : bdy σ ∈ D.h₁.ker := by
    rw [MonoidHom.mem_ker, ← D.comm_hurewicz, hcyc]
  rw [D.ker_h₁] at hker
  rw [RelativeHurewiczData.φ, D.field.comm_bdy]
  have hmap : (commutator π₁).map D.ε ≤ commutator E := by
    rw [commutator_def, commutator_def, Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top
  exact hmap ⟨bdy σ, hker, rfl⟩

/-- When $\mathrm{im}(\Delta) \cap [\mathcal{E}, \mathcal{E}] = \bot$, every relative cycle
$\sigma$ satisfies $\varepsilon_{\partial\sigma} = 1$ and $\varphi_\sigma \in \ker(\Delta)$
(`main.tex:568`). -/
theorem phi_mem_ker_of_cycle (D : RelativeHurewiczData (H₂ := H₂) (H₁ := H₁) Δ bdy)
    (htriv : Δ.range ⊓ commutator E = ⊥) {σ : π₂} (hcyc : D.bdyH (D.h₂ σ) = 1) :
    D.ε (bdy σ) = 1 ∧ D.φ σ ∈ Δ.ker := by
  have hmem := bdy_phi_mem_range_inf_commutator_of_cycle D hcyc
  rw [htriv, Subgroup.mem_bot] at hmem
  refine ⟨?_, MonoidHom.mem_ker.mpr hmem⟩
  rw [RelativeHurewiczData.ε, ← D.field.comm_bdy]
  exact hmem

/-- Corollary for any crossed module whose base group $\mathcal{E}$ is commutative (including
`zmod4DoubleHom`, `main.tex:568`). -/
theorem phi_mem_ker_of_cycle_of_comm {Φ' E' : Type*} [Group Φ'] [CommGroup E']
    [MulDistribMulAction E' Φ'] {Δ' : Φ' →* E'} [IsCrossedModule Δ']
    (D : RelativeHurewiczData (H₂ := H₂) (H₁ := H₁) Δ' bdy) {σ : π₂}
    (hcyc : D.bdyH (D.h₂ σ) = 1) :
    D.ε (bdy σ) = 1 ∧ D.φ σ ∈ Δ'.ker := by
  refine phi_mem_ker_of_cycle D ?_ hcyc
  rw [commutator_eq_bot, inf_bot_eq]

/-- Gauge-transformation law Eq. (A.1) (`main.tex:570-573`):
when $\mathcal{E}$ acts trivially on $\ker(\Delta)$, any 1-form gauge parameter homomorphism
$\psi^{(1)} : \pi_1 \to \ker(\Delta)$ (which equals $\psi^{(\varepsilon)}$ because all $\varepsilon$
actions on $\ker(\Delta)$ are trivial) vanishes on $\partial\sigma \in [\pi_1, \pi_1]$ by
commutativity of $\ker(\Delta)$, and the basepoint action of $\xi \in \mathcal{E}$ on
$\varphi_\sigma \in \ker(\Delta)$ is trivial, so $\xi \rhd (\psi_{\partial\sigma} \cdot
\varphi_\sigma) = \varphi_\sigma$. -/
theorem wilsonSurface_gauge_invariant
    (D : RelativeHurewiczData (H₂ := H₂) (H₁ := H₁) Δ bdy)
    (htriv_inter : Δ.range ⊓ commutator E = ⊥)
    (htriv_ker : ∀ (g : E) {k : Φ}, k ∈ Δ.ker → g • k = k)
    (ξ : E) (ψ : π₁ →* Δ.ker) {σ : π₂} (hcyc : D.bdyH (D.h₂ σ) = 1) :
    ξ • ((ψ (bdy σ) : Φ) * D.φ σ) = D.φ σ := by
  have hφ_ker : D.φ σ ∈ Δ.ker := (phi_mem_ker_of_cycle D htriv_inter hcyc).2
  have hbdy_comm : bdy σ ∈ commutator π₁ := by
    rw [← D.ker_h₁, MonoidHom.mem_ker, ← D.comm_hurewicz, hcyc]
  have hψ_one : ψ (bdy σ) = 1 := by
    have hle : commutator π₁ ≤ ψ.ker := by
      rw [commutator_def]
      refine Subgroup.commutator_le.mpr fun a _ b _ ↦ ?_
      rw [MonoidHom.mem_ker, map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        (Subtype.ext (IsCrossedModule.mul_comm_of_mem_ker (ψ a).2 (ψ b : Φ)))
    exact hle hbdy_comm
  rw [hψ_one, Subgroup.coe_one, one_mul]
  exact htriv_ker ξ hφ_ker

/-! ### 3. Homology-Class Independence (Eq. (A.2)) -/

/-- Expansion of $\varphi_{\sigma_0}$ for $\sigma_0 \in \ker(h_2)$ as a product of Peiffer-type
commutators $\prod_{i=1}^n (\varepsilon_{\gamma_i} \rhd \varphi_{\tau_i})\varphi_{\tau_i}^{-1}$
(`main.tex:575-577`, Eq. (A.2)). -/
theorem phi_mul_ker_eq_list_prod (D : RelativeHurewiczData (H₂ := H₂) (H₁ := H₁) Δ bdy)
    {σ σ' : π₂} (hrep : D.h₂ σ' = D.h₂ σ) :
    ∃ l : List (π₁ × π₂),
      D.φ σ' = D.φ σ *
        (l.map (fun p ↦ (D.ε p.1 • D.φ p.2) * (D.φ p.2)⁻¹)).prod := by
  have hker : σ⁻¹ * σ' ∈ D.h₂.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hrep, inv_mul_cancel]
  rcases (mem_ker_h2_iff_list_prod D (σ⁻¹ * σ')).mp hker with ⟨l, hl⟩
  refine ⟨l, ?_⟩
  have hσ' : σ' = σ * (σ⁻¹ * σ') := by group
  rw [hσ', map_mul, hl]
  congr 1
  clear hl hker hσ'
  induction l with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, map_inv]
    rw [ih, RelativeHurewiczData.φ, RelativeHurewiczData.ε, D.field.homTop_smul]

/-- Condition 1 for homology-class independence (`main.tex:580`, corresponding to $J_1 = \infty$):
if $\mathcal{E}$ acts trivially on $\ker(\Delta)$ and $\varepsilon_{\partial\tau} = 1$ for all
$\tau \in \pi_2$, then $\varphi_{\sigma'} = \varphi_\sigma$ whenever
$h_2(\sigma') = h_2(\sigma)$. -/
theorem phi_indep_of_rep_of_flat (D : RelativeHurewiczData (H₂ := H₂) (H₁ := H₁) Δ bdy)
    (htriv_ker : ∀ (g : E) {k : Φ}, k ∈ Δ.ker → g • k = k)
    (hflat : ∀ τ : π₂, D.ε (bdy τ) = 1) {σ σ' : π₂} (hrep : D.h₂ σ' = D.h₂ σ) :
    D.φ σ' = D.φ σ := by
  rcases phi_mul_ker_eq_list_prod D hrep with ⟨l, hl⟩
  rw [hl]
  clear hl
  suffices h1 : (l.map (fun p ↦ (D.ε p.1 • D.φ p.2) * (D.φ p.2)⁻¹)).prod = 1 by
    rw [h1, mul_one]
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.prod_cons]
    have hker_τ : D.φ p.2 ∈ Δ.ker := by
      rw [MonoidHom.mem_ker, RelativeHurewiczData.φ, D.field.comm_bdy]
      exact hflat p.2
    rw [ih, mul_one, htriv_ker (D.ε p.1) hker_τ, mul_inv_cancel]

/-- Condition 2a for homology-class independence (`main.tex:581`): if every $\varepsilon_\gamma$
acts trivially on $\Phi$, then $\varphi_{\sigma'} = \varphi_\sigma$ whenever
$h_2(\sigma') = h_2(\sigma)$. -/
theorem phi_indep_of_rep_of_trivial_action (D : RelativeHurewiczData (H₂ := H₂) (H₁ := H₁) Δ bdy)
    (hact : ∀ (γ : π₁) (x : Φ), D.ε γ • x = x) {σ σ' : π₂} (hrep : D.h₂ σ' = D.h₂ σ) :
    D.φ σ' = D.φ σ := by
  rcases phi_mul_ker_eq_list_prod D hrep with ⟨l, hl⟩
  rw [hl]
  clear hl
  suffices h1 : (l.map (fun p ↦ (D.ε p.1 • D.φ p.2) * (D.φ p.2)⁻¹)).prod = 1 by
    rw [h1, mul_one]
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih, mul_one, hact, mul_inv_cancel]

/-- Condition 2b (`main.tex:581`, corresponding to trivial topological charge $Q = 1$):
if $\mathrm{im}(\Delta)$ acts trivially on $\Phi$ (satisfied by `zmod4DoubleHom` via
`zmod4DoubleHom_range_smul_trivial`) and the descended cokernel holonomy
$\overline{\varepsilon} : \pi_1 \to \pi_1(\Delta) = \mathcal{E}/\mathrm{im}(\Delta)$ is trivial,
then $\varphi_{\sigma'} = \varphi_\sigma$ whenever $h_2(\sigma') = h_2(\sigma)$. -/
theorem phi_indep_of_rep_of_trivial_piOne (D : RelativeHurewiczData (H₂ := H₂) (H₁ := H₁) Δ bdy)
    (hrange_triv : ∀ t s : Φ, Δ t • s = s)
    (hhol : ∀ γ : π₁, IsPrecrossedModule.mkPiOne Δ (D.ε γ) = 1)
    {σ σ' : π₂} (hrep : D.h₂ σ' = D.h₂ σ) :
    D.φ σ' = D.φ σ := by
  refine phi_indep_of_rep_of_trivial_action D (fun γ x ↦ ?_) hrep
  rcases (IsPrecrossedModule.mkPiOne_eq_one_iff (bdy := Δ)).mp (hhol γ) with ⟨t, ht⟩
  rw [← ht]
  exact hrange_triv t x

end GeneralCrossedModule

/-! ### 4. Concrete Non-Vacuous Instantiation on `zmod4DoubleHom` -/

/-- Trivial multiplicative action of `Multiplicative (ZMod 2)` on `Multiplicative ℤ` for the
minimal cellular 2-cycle model. -/
local instance instTrivActionZMod2Int :
    MulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative ℤ) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

local instance instIsCrossedModuleOneZMod2Int :
    IsCrossedModule (1 : Multiplicative ℤ →* Multiplicative (ZMod 2)) :=
  isCrossedModule_iff.mpr
    ⟨fun g t ↦ by
      change (1 : Multiplicative (ZMod 2)) = g * 1 * g⁻¹
      group,
    fun t s ↦ by
      change s = t * s * t⁻¹
      rw [mul_comm t s, mul_inv_cancel_right]⟩

/-- Concrete instantiation of `RelativeHurewiczData` for `zmod4DoubleHom` carrying a non-trivial
even surface charge `n₀ = 2` (`⟨Multiplicative.ofAdd 2⟩ ≠ 1` in `ZMod4Top`), witnessing
simultaneous satisfaction of all Appendix A hypotheses (`main.tex:568-583`). -/
def torusHurewiczData :
    RelativeHurewiczData
      (H₂ := Multiplicative ℤ) (H₁ := Multiplicative (ZMod 2))
      zmod4DoubleHom (1 : Multiplicative ℤ →* Multiplicative (ZMod 2)) where
  field :=
    { homTop :=
        { toFun := fun k ↦ ⟨Multiplicative.ofAdd ((Multiplicative.toAdd k) • (2 : ZMod 4))⟩
          map_one' := by
            ext
            change Multiplicative.ofAdd ((0 : ℤ) • (2 : ZMod 4)) = 1
            simp
          map_mul' := fun a b ↦ by
            ext
            change Multiplicative.ofAdd
              ((Multiplicative.toAdd a + Multiplicative.toAdd b) • (2 : ZMod 4)) =
              Multiplicative.ofAdd (Multiplicative.toAdd a • (2 : ZMod 4)) *
                Multiplicative.ofAdd (Multiplicative.toAdd b • (2 : ZMod 4))
            rw [add_zsmul, ofAdd_add] }
      homBot :=
        { toFun := fun g ↦ Multiplicative.ofAdd (2 * ((Multiplicative.toAdd g).val : ZMod 4))
          map_one' := by simp
          map_mul' := fun a b ↦ by
            rcases (show Multiplicative.toAdd a = 0 ∨ Multiplicative.toAdd a = 1 by
              generalize Multiplicative.toAdd a = x; revert x; decide) with ha | ha
            · rcases (show Multiplicative.toAdd b = 0 ∨ Multiplicative.toAdd b = 1 by
                generalize Multiplicative.toAdd b = y; revert y; decide) with hb | hb
              · change Multiplicative.ofAdd
                  (2 * (((Multiplicative.toAdd a + Multiplicative.toAdd b).val : ZMod 4))) = _
                rw [ha, hb]
                decide
              · change Multiplicative.ofAdd
                  (2 * (((Multiplicative.toAdd a + Multiplicative.toAdd b).val : ZMod 4))) = _
                rw [ha, hb]
                decide
            · rcases (show Multiplicative.toAdd b = 0 ∨ Multiplicative.toAdd b = 1 by
                generalize Multiplicative.toAdd b = y; revert y; decide) with hb | hb
              · change Multiplicative.ofAdd
                  (2 * (((Multiplicative.toAdd a + Multiplicative.toAdd b).val : ZMod 4))) = _
                rw [ha, hb]
                decide
              · change Multiplicative.ofAdd
                  (2 * (((Multiplicative.toAdd a + Multiplicative.toAdd b).val : ZMod 4))) = _
                rw [ha, hb]
                decide }
      comm_bdy' := fun k ↦ by
        change Multiplicative.ofAdd (2 * (Multiplicative.toAdd k • (2 : ZMod 4))) =
          Multiplicative.ofAdd (2 * ((0 : ZMod 2).val : ZMod 4))
        have h2 : 2 * (Multiplicative.toAdd k • (2 : ZMod 4)) = 0 := by
          have hcomm : 2 * (Multiplicative.toAdd k • (2 : ZMod 4)) =
              Multiplicative.toAdd k • ((2 : ZMod 4) + 2) := by
            rw [two_mul, smul_add]
          have hz : (2 : ZMod 4) + 2 = 0 := by decide
          rw [hcomm, hz, smul_zero]
        rw [h2]
        rfl
      map_smul' := fun g k ↦ by
        symm
        apply zmod4DoubleHom_smul_of_mem_ker
        rw [MonoidHom.mem_ker]
        change Multiplicative.ofAdd (2 * (Multiplicative.toAdd k • (2 : ZMod 4))) = 1
        have h2 : 2 * (Multiplicative.toAdd k • (2 : ZMod 4)) = 0 := by
          have hcomm : 2 * (Multiplicative.toAdd k • (2 : ZMod 4)) =
              Multiplicative.toAdd k • ((2 : ZMod 4) + 2) := by
            rw [two_mul, smul_add]
          have hz : (2 : ZMod 4) + 2 = 0 := by decide
          rw [hcomm, hz, smul_zero]
        rw [h2, ofAdd_zero] }
  h₂ := MonoidHom.id _
  h₁ := MonoidHom.id _
  bdyH := 1
  h₂_surj := Function.surjective_id
  h₁_surj := Function.surjective_id
  comm_hurewicz := fun _ ↦ rfl
  ker_h₁ := by
    rw [MonoidHom.ker_id, commutator_eq_bot]
  ker_h₂ := by
    rw [MonoidHom.ker_id]
    symm
    rw [Subgroup.closure_eq_bot_iff]
    rintro x ⟨γ, τ, rfl⟩
    exact mul_inv_cancel τ

/-- Non-vacuity witness: the fundamental 2-cycle $\sigma = 1 \in \mathbb{Z}$ in
`torusHurewiczData` is a non-trivial gauge-invariant Wilson surface observable with value
$-1 \in \{\pm 1\} \cong \ker(\Delta)$ (`⟨Multiplicative.ofAdd 2⟩ ≠ 1`). -/
theorem exists_nontrivial_zmod4_wilsonSurface :
    ∃ σ : Multiplicative ℤ,
      torusHurewiczData.bdyH (torusHurewiczData.h₂ σ) = 1 ∧
        torusHurewiczData.φ σ ≠ 1 ∧
        ∀ (ξ : Multiplicative (ZMod 4))
          (ψ : Multiplicative (ZMod 2) →* zmod4DoubleHom.ker),
          ξ • ((ψ ((1 : Multiplicative ℤ →* Multiplicative (ZMod 2)) σ) : ZMod4Top) *
            torusHurewiczData.φ σ) = torusHurewiczData.φ σ := by
  refine ⟨Multiplicative.ofAdd 1, rfl, ?_, fun ξ ψ ↦ ?_⟩
  · intro h1
    have hv : (torusHurewiczData.φ (Multiplicative.ofAdd 1)).val = 1 := congrArg ZMod4Top.val h1
    change Multiplicative.ofAdd ((1 : ℤ) • (2 : ZMod 4)) = Multiplicative.ofAdd 0 at hv
    have h20 : (2 : ZMod 4) = 0 := by simpa using Multiplicative.ofAdd.injective hv
    revert h20
    decide
  · apply wilsonSurface_gauge_invariant torusHurewiczData
    · rw [commutator_eq_bot, inf_bot_eq]
    · exact fun g _ hk ↦ zmod4DoubleHom_smul_of_mem_ker g hk
    · rfl

end Papers.arxiv_2105_05671
