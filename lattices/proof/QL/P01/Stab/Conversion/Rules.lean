/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Simon.Hides
public import QL.Quantum.Uniform.Rules
public import QLStatement.P01.Lemmas.Groups.Hilbert
public import QLStatement.P01.Lemmas.Five.Hiding

/-! # Registers and states that hide a subgroup (Definitions 3.1, 4.1; Sections 32.1, 32.2)

A `G`-register is a finite type of basis states with a `Sieve.Representation`; its controlled action is `Ket.ctl Δ.act`.
The product `K E` of a subgroup and a normal subgroup is `K ⊔ E`. -/

public section

namespace QL

open Crypto Crypto.Quantum Matrix QL.Ket QL.Sieve F2
open scoped Kronecker

/-- The theorem of Pythagoras. -/
theorem Ket.sum_nsq_of_orthogonal {A B : Type} [Fintype A] [Fintype B] {f : A → B → ℂ}
    (orth : Pairwise fun a a' => braket (f a) (f a') = 0) : ∑ a, nsq (f a) = nsq (∑ a, f a) := by
  rw [← Complex.ofReal_inj, ← braket_self, braket_sum_left, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [braket_sum_right, Fintype.sum_eq_single a fun _ ne => orth ne.symm, braket_self]

/-- Unit vectors with an inner product close to `1` are close. -/
theorem Ket.knorm_sub_le_sqrt {A : Type} [Fintype A] {φ ψ : A → ℂ} (hφ : nsq φ = 1) (hψ : nsq ψ = 1) {x : ℝ}
    (h : 1 - x ≤ (braket ψ φ).re) : knorm (φ - ψ) ≤ √(2 * x) := by
  rw [knorm_eq_sqrt, ← neg_sub, nsq_neg, nsq_sub, hφ, hψ]
  exact Real.sqrt_le_sqrt (by linarith)

/-- The uniform superposition of the members of `s`. -/
@[expose] noncomputable def Ket.uniformOn {A : Type} [DecidableEq A] (s : Finset A) : A → ℂ :=
  ((√s.card : ℝ) : ℂ)⁻¹ • ∑ a ∈ s, ket a

variable {G G' Y Y' Z Ω J : Type} [Group G] [Group G'] [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  [Fintype Z] [DecidableEq Z] [Fintype Ω] [DecidableEq Ω] [Fintype J] [DecidableEq J]

namespace Sieve.Representation

open F2

/-- The representation `(g_j)_j ↦ ⨂ j, Δ_j(g_j)` of the product of the groups. -/
@[expose]
def pi {G Y : J → Type} [∀ j, Group (G j)] [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (Δ : ∀ j, Representation (G j) (Y j)) :
    Representation (∀ j, G j) (∀ j, Y j) where
  act g := piKron fun j => (Δ j).act (g j)
  act_one := by ext; simp [piKron, Representation.act_one, one_apply, Finset.prod_boole, funext_iff]
  act_mul g h := by ext; simp [piKron, Representation.act_mul, mul_apply, Finset.prod_univ_sum, Finset.prod_mul_distrib]
  unitary g := piKron_isometry fun j => (Δ j).unitary (g j)

/-- The same for two factors. -/
@[expose] def prod (Δ : Representation G Y) (Δ' : Representation G' Y') : Representation (G × G') (Y × Y') where
  act g := Δ.act g.1 ⊗ₖ Δ'.act g.2
  act_one := by simp [Representation.act_one]
  act_mul g h := by simp [Representation.act_mul, mul_kronecker_mul]
  unitary g := (Δ.unitary _).kronecker (Δ'.unitary _)

/-- The representation `∑ ω, |ω⟩⟨ω| ⊗ Δ_ω`. -/
@[expose] def ctl (Δ : Ω → Representation G Y) : Representation G (Ω × Y) where
  act g := Ket.ctl fun ω => (Δ ω).act g
  act_one := by simp [Representation.act_one]
  act_mul g h := by simp [Representation.act_mul, ctl_mul]
  unitary g := isUnitary_ctl fun _ => (Δ _).unitary g

/-- The representation on a register after further qubits, on which the group does not act. -/
@[expose] def after (Δ : Representation G Y) (Z : Type) [Fintype Z] [DecidableEq Z] : Representation G (Z × Y) :=
  ctl fun _ => Δ

/-- `Δ(M)` fixes `Ξ`. -/
@[expose] def Fixes (Δ : Representation G Y) (M : Subgroup G) (Ξ : Y → ℂ) : Prop := ∀ u ∈ M, Δ.act u *ᵥ Ξ = Ξ

/-- On such a vector `Δ(g)` depends only on the coset `g M`. -/
theorem Fixes.act_eq {Δ : Representation G Y} {M : Subgroup G} {Ξ : Y → ℂ} (h : Δ.Fixes M Ξ) {g g' : G}
    (e : g⁻¹ * g' ∈ M) :
    Δ.act g' *ᵥ Ξ = Δ.act g *ᵥ Ξ := by
  conv_rhs => rw [← h _ e, mulVec_mulVec, ← Δ.act_mul, mul_inv_cancel_left]

end Sieve.Representation

namespace Stab

/-- The element of `G^J` with the component `g` where `y_j = 1`, and `1` elsewhere. -/
@[expose] def select (y : J → ZMod 2) : G →* (J → G) where
  toFun g j := if y j = 1 then g else 1
  map_one' := by ext; simp
  map_mul' g h := by ext j; by_cases e : y j = 1 <;> simp [e]

/-- The representation `∑ y, |y⟩⟨y| ⊗ Δ_y` controlled by `y`, which the circuits `Action.byBits` carry out (Definition
32.3). Registers, their controlled actions and `c_Φ` are `Representation`, `Ket.ctl Δ.act` and
`Representation.coeff`. -/
@[expose] def byBits {Y : J → Type} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] (Δ : ∀ j, Representation G (Y j)) :
    Representation G ((J → ZMod 2) × ∀ j, Y j) :=
  .ctl fun y => (Representation.pi Δ).comp (select y)

/-- `ψ` is a unit vector within `δ` of a state that hides `K`. -/
structure Within (Δ : Representation G Y) (K : Subgroup G) (δ : ℝ) (ψ : Y → ℂ) : Prop where
  unit : nsq ψ = 1
  near : ∃ Φ, Hides Δ K Φ ∧ knorm (ψ - Φ) ≤ δ

end Stab

namespace Sieve

open F2

variable {Δ : Representation G Y} {K : Subgroup G} {Φ : Y → ℂ}

open Classical in
theorem hides_iff : Hides Δ K Φ ↔ nsq Φ = 1 ∧ ∀ g, braket Φ (Δ.act g *ᵥ Φ) = if g ∈ K then 1 else 0 :=
  ⟨fun h => ⟨h.nsq_eq, fun g => by split; exacts [h.one g ‹_›, h.zero g ‹_›]⟩,
    fun h => ⟨fun g hg => (h.2 g).trans (ite_eq_left hg), fun g hg => (h.2 g).trans (ite_eq_right hg)⟩⟩

/-- PAPER. Section 32, first paragraph: the elements of the orbit of a state that hides `K` are pairwise orthogonal
(`HidesIn.cosets` on a register). -/
theorem hides_cosets (h : Hides Δ K Φ) (g g' : G) : ((g : G ⧸ K) = g' → Δ.act g *ᵥ Φ = Δ.act g' *ᵥ Φ) ∧
    ((g : G ⧸ K) ≠ g' → braket (Δ.act g *ᵥ Φ) (Δ.act g' *ᵥ Φ) = 0) := by
  rw [ne_eq, QuotientGroup.eq]
  exact ⟨fun e => (Representation.Fixes.act_eq (fun _ => h.fixed) e).symm,
    fun e => (h.braket_act g g').trans (ite_eq_right e)⟩

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The representation on the Hilbert space of the register. -/
@[expose] noncomputable def Representation.onSpace (Δ : Representation G Y) :
    G →* EuclideanSpace ℂ Y ≃ₗᵢ[ℂ] EuclideanSpace ℂ Y where
  toFun g :=
    { toFun ψ := .toLp 2 (Δ.act g *ᵥ ψ.ofLp)
      invFun ψ := .toLp 2 (Δ.act g⁻¹ *ᵥ ψ.ofLp)
      map_add' _ _ := by simp [mulVec_add]
      map_smul' _ _ := by simp [mulVec_smul]
      left_inv ψ := by simp [← Δ.act_mul, Δ.act_one]
      right_inv ψ := by simp [← Δ.act_mul, Δ.act_one]
      norm_map' ψ := by
        exact (norm_toLp _).trans ((knorm_mulVec_of_isometry _ (Δ.unitary g) _).trans (norm_toLp _).symm) }
  map_one' := by ext; simp [Δ.act_one]
  map_mul' _ _ := by ext; simp [Δ.act_mul]

theorem hidesIn_onSpace : HidesIn Δ.onSpace K (.toLp 2 Φ) ↔ Hides Δ K Φ :=
  ⟨fun h => ⟨fun g hg => (inner_toLp ..).symm.trans (h.one g hg), fun g hg => (inner_toLp ..).symm.trans (h.zero g hg)⟩,
    fun h => ⟨norm_toLp_eq_one h.nsq_eq, fun g hg => (inner_toLp ..).trans (h.one g hg),
      fun g hg => (inner_toLp ..).trans (h.zero g hg)⟩⟩

/-- PAPER. Definition 3.1, Definition 4.1: on the Hilbert space of a register, `Hides` is `HidesIn`. -/
theorem exists_onSpace (Δ : Representation G Y) : ∃ Δ' : G →* EuclideanSpace ℂ Y ≃ₗᵢ[ℂ] EuclideanSpace ℂ Y,
    (∀ g ψ, (Δ' g ψ).ofLp = Δ.act g *ᵥ ψ.ofLp) ∧ ∀ K Φ, HidesIn Δ' K Φ ↔ Hides Δ K Φ.ofLp :=
  ⟨Δ.onSpace, fun _ _ => rfl, fun _ _ => hidesIn_onSpace⟩

variable {Δ : G →* H ≃ₗᵢ[ℂ] H} {Φ : H}

open Classical in
theorem HidesIn.inner_act (h : HidesIn Δ K Φ) (g g' : G) :
    inner ℂ (Δ g Φ) (Δ g' Φ) = if g⁻¹ * g' ∈ K then 1 else 0 := by
  have shift : Δ g' Φ = Δ g (Δ (g⁻¹ * g') Φ) := by
    rw [← mul_inv_cancel_left g g', map_mul, inv_mul_cancel_left]; rfl
  rw [shift, LinearIsometryEquiv.inner_map_map]
  split
  exacts [h.one _ ‹_›, h.zero _ ‹_›]

/-- PAPER. After Definition 3.1: `Δ(g) Φ` depends only on the coset `g K`, and the states for distinct cosets are
orthogonal. -/
theorem HidesIn.cosets (h : HidesIn Δ K Φ) (g g' : G) :
    ((g : G ⧸ K) = g' → Δ g Φ = Δ g' Φ) ∧ ((g : G ⧸ K) ≠ g' → inner ℂ (Δ g Φ) (Δ g' Φ) = 0) := by
  rw [ne_eq, QuotientGroup.eq]
  refine ⟨fun hK => ?_, fun hK => (h.inner_act g g').trans (ite_eq_right hK)⟩
  exact (inner_eq_one_iff_of_norm_eq_one (by simpa using h.unit) (by simpa using h.unit)).1
    ((h.inner_act g g').trans (ite_eq_left hK))

end Hilbert

end Sieve

namespace Stab

theorem HidesUnder.hides {Δ : Representation G Y} {K : Subgroup G} {Φ : Y → ℂ} (h : HidesUnder Δ.act K Φ) :
    Hides Δ K Φ :=
  have ⟨_, same, hides⟩ := h
  ⟨fun g hg => same ▸ hides.one g hg, fun g hg => same ▸ hides.zero g hg⟩

/-- PAPER. Lemma 32.4 (b): the functions `c_Φ` are multiplied. -/
theorem hidesUnder_pi {J : Type} [Fintype J] [DecidableEq J] {G Y : J → Type} [∀ j, Group (G j)] [∀ j, Fintype (Y j)]
    [∀ j, DecidableEq (Y j)] {Δ : ∀ j, Representation (G j) (Y j)} {K : ∀ j, Subgroup (G j)} {Φ : ∀ j, Y j → ℂ}
    (h : ∀ j, Hides (Δ j) (K j) (Φ j)) :
    HidesUnder (fun g : ∀ j, G j => of fun x y : ∀ j, Y j => ∏ j, (Δ j).act (g j) (x j) (y j)) (.pi Set.univ K)
      fun x => ∏ j, Φ j (x j) := by
  have product g : braket (tensorOfFamily Φ) ((Representation.pi Δ).act g *ᵥ tensorOfFamily Φ) = ∏ j,
      braket (Φ j) ((Δ j).act (g j) *ᵥ Φ j) := by
    rw [Representation.pi, piKron_mulVec_tensorOfFamily, braket_tensorOfFamily]
  refine ⟨.pi Δ, rfl, fun g hg => (product g).trans (Finset.prod_eq_one fun j _ => (h j).one _ (hg j trivial)),
    fun g hg => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, g j ∉ K j := by simpa [Subgroup.mem_pi] using hg
  exact (product g).trans (Finset.prod_eq_zero (Finset.mem_univ j) ((h j).zero _ hj))

/-- PAPER. Lemma 32.4 (c): the functions `c_Φ` are averaged with the weights `|α_ω|²`. -/
theorem hidesUnder_ctl {Δ : Ω → Representation G Y} {K : Subgroup G} {Φ : Ω → Y → ℂ} {α : Ω → ℂ}
    (unit : ∑ ω, ‖α ω‖ ^ 2 = 1) (h : ∀ ω, α ω ≠ 0 → Hides (Δ ω) K (Φ ω)) :
    HidesUnder (fun g => of fun x y : Ω × Y => if x.1 = y.1 then (Δ x.1).act g x.2 y.2 else 0) K
      (∑ ω, α ω • tensorOfTwo (ket ω) (Φ ω)) := by
  have mean g :
      braket (∑ ω, α ω • tensorOfTwo (ket ω) (Φ ω))
        ((Representation.ctl Δ).act g *ᵥ ∑ ω, α ω • tensorOfTwo (ket ω) (Φ ω)) =
      ∑ ω, (‖α ω‖ ^ 2 : ℝ) * braket (Φ ω) ((Δ ω).act g *ᵥ Φ ω) := by
    simp [Representation.ctl, mulVec_sum, mulVec_smul, ctl_mulVec_tensorOfTwo_ket, braket_sum_left, braket_sum_right,
      braket_smul_left, braket_smul_right, braket_tensorOfTwo, braket_ket, ← mul_assoc, Complex.mul_conj']
  refine ⟨.ctl Δ, rfl, fun g hg => ?_, fun g hg => (mean g).trans (Finset.sum_eq_zero fun ω _ => ?_)⟩
  · rw [mean, ← Complex.ofReal_one, ← unit, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun ω _ => by by_cases h₀ : α ω = 0 <;> simp [h₀, (h ω _).one g hg]
  · by_cases h₀ : α ω = 0 <;> simp [h₀, (h ω _).zero g hg]

end Stab

namespace Sieve

open F2

variable {Δ : Representation G Y} {K : Subgroup G} {Φ : Y → ℂ}

namespace Hides

theorem fixes (h : Hides Δ K Φ) {M : Subgroup G} (hM : M ≤ K) : Δ.Fixes M Φ := fun _ hu => h.fixed (hM hu)

theorem within (h : Hides Δ K Φ) : Stab.Within Δ K 0 Φ :=
  ⟨h.nsq_eq, Φ, h, by simp [knorm_eq_sqrt, nsq_zero]⟩

/-- `Stab.hidesUnder_pi`, for the representation `Representation.pi`. -/
theorem pi {G Y : J → Type} [∀ j, Group (G j)] [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    {Δ : ∀ j, Representation (G j) (Y j)} {K : ∀ j, Subgroup (G j)} {Φ : ∀ j, Y j → ℂ}
    (h : ∀ j, Hides (Δ j) (K j) (Φ j)) :
    Hides (Representation.pi Δ) (Subgroup.pi Set.univ K) (tensorOfFamily Φ) :=
  Stab.HidesUnder.hides (Stab.hidesUnder_pi h)

/-- `Stab.hidesUnder_ctl`, for the representation `Representation.ctl`. -/
theorem ctl {Δ : Ω → Representation G Y} {Φ : Ω → Y → ℂ} {α : Ω → ℂ} (hα : ∑ ω, ‖α ω‖ ^ 2 = 1)
    (h : ∀ ω, α ω ≠ 0 → Hides (Δ ω) K (Φ ω)) :
    Hides (Representation.ctl Δ) K (∑ ω, α ω • tensorOfTwo (ket ω) (Φ ω)) :=
  Stab.HidesUnder.hides (Stab.hidesUnder_ctl hα h)

/-- The basis states are renamed. -/
theorem regroup {Δ' : Representation G Y'} (h : Hides Δ K Φ) (E : Y' ≃ Y)
    (act : ∀ g, (Δ.act g).submatrix E E = Δ'.act g) :
    Hides Δ' K (Φ ∘ E) := by
  have e (v : Y → ℂ) : funMatrix E.symm *ᵥ v = v ∘ E := funMatrix_mulVec E.apply_symm_apply E.symm_apply_apply v
  refine e Φ ▸ h.map (funMatrix_isometry E.symm.injective) fun g => ext_iff_mulVec.2 fun v => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, e, e, ← act, submatrix_mulVec_equiv]
  simp [Function.comp_def]

/-- `pi` for two factors. -/
theorem prod {Δ' : Representation G' Y'} {K' : Subgroup G'} {Φ' : Y' → ℂ} (h : Hides Δ K Φ) (h' : Hides Δ' K' Φ') :
    Hides (Δ.prod Δ') (K.prod K') (tensorOfTwo Φ Φ') := by
  let : ∀ b : Bool, Group (cond b G G') := Bool.rec ‹_› ‹_›
  let : ∀ b : Bool, Fintype (cond b Y Y') := Bool.rec ‹_› ‹_›
  let : ∀ b : Bool, DecidableEq (cond b Y Y') := Bool.rec ‹_› ‹_›
  have both := pi (G := (cond · G G')) (Y := (cond · Y Y')) (Δ := Bool.rec Δ' Δ) (K := Bool.rec K' K)
    (Φ := Bool.rec Φ' Φ) (Bool.rec h' h)
  let pair : G × G' →* ∀ b : Bool, cond b G G' :=
    ⟨⟨fun g => Bool.rec g.2 g.1, funext (Bool.rec rfl rfl)⟩, fun _ _ => funext (Bool.rec rfl rfl)⟩
  let states : Y × Y' ≃ ∀ b : Bool, cond b Y Y' :=
    ⟨fun y => Bool.rec y.2 y.1, fun y => (y true, y false), fun _ => rfl, fun _ => funext (Bool.rec rfl rfl)⟩
  convert (both.comp pair).regroup (Δ' := Δ.prod Δ') states fun g => ?_ using 1
  · exact Subgroup.ext fun g =>
      ⟨fun hg => Bool.rec (fun _ => hg.2) fun _ => hg.1, fun hg => ⟨hg true trivial, hg false trivial⟩⟩
  · exact funext fun _ => by rw [Function.comp, tensorOfFamily_apply, Fintype.prod_bool]; rfl
  · ext
    simp only [Representation.comp, Representation.pi, piKron, submatrix_apply, of_apply, Fintype.prod_bool]
    rfl

end Hides

end Sieve

namespace Stab.Within

variable {Δ : Representation G Y} {K : Subgroup G} {δ δ' : ℝ} {ψ : Y → ℂ}

theorem mono (h : Within Δ K δ ψ) (le : δ ≤ δ') : Within Δ K δ' ψ :=
  ⟨h.unit, h.near.imp fun _ h => ⟨h.1, h.2.trans le⟩⟩

theorem nonneg (h : Within Δ K δ ψ) : 0 ≤ δ := have ⟨_, _, le⟩ := h.near; (knorm_nonneg _).trans le

/-- An isometry that maps the states that hide `K` to within `δ'` of states that hide `K'`. -/
theorem map (h : Within Δ K δ ψ) {Δ' : Representation G' Y'} {K' : Subgroup G'} {S : Matrix Y' Y ℂ} (hS : Sᴴ * S = 1)
    (conv : ∀ Φ, Hides Δ K Φ → Within Δ' K' δ' (S *ᵥ Φ)) : Within Δ' K' (δ + δ') (S *ᵥ ψ) := by
  obtain ⟨Φ, hΦ, le⟩ := h.near
  obtain ⟨Φ', hΦ', le'⟩ := (conv Φ hΦ).near
  refine ⟨(nsq_mulVec_of_isometry _ hS _).trans h.unit, Φ', hΦ', (knorm_sub_le _ (S *ᵥ Φ) _).trans (add_le_add ?_ le')⟩
  rwa [← mulVec_sub, knorm_mulVec_of_isometry _ hS]

theorem regroup {Δ' : Representation G Y'} (h : Within Δ K δ ψ) (E : Y' ≃ Y)
    (act : ∀ g, (Δ.act g).submatrix E E = Δ'.act g) :
    Within Δ' K δ (ψ ∘ E) :=
  have ⟨Φ, hΦ, le⟩ := h.near
  ⟨(nsq_comp_equiv E ψ).trans h.unit, _, hΦ.regroup E act, (knorm_comp_equiv E (ψ - Φ)).trans_le le⟩

end Stab.Within

end QL
