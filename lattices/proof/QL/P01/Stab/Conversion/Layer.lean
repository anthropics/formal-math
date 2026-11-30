/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Stab.Conversion.Components
import QL.Algebra.AddChar.Basic
import QL.Quantum.Built.Simon.Fourier
public import QL.P01.Stab.Conversion.Relations
import QL.Comb.Fun
import QL.Quantum.Stages.Rules.Forms
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import QL.Num.ZMod.Basic
public import QL.Ket.Operator.Embeds

/-! # Subgroup state conversion for central subquotients; embedding into the regular representation; lifting (Sections
32.3, 32.4) -/

public section

namespace QL.Stab

open Crypto Crypto.Quantum Matrix QL.Ket QL.Sieve F2
open scoped Kronecker

variable {G Y : Type} [Group G] [Fintype Y] [DecidableEq Y] {μ w n : ℕ}

theorem Covers.isLayer {A A' : Subgroup G} {φ : V μ → G} (h : Covers A A' φ) (normal : A.Normal) : IsLayer A A' φ :=
  ⟨normal, h.normal', h.le, h.mem, h.hom, h.onto⟩

open Staged in
theorem Action.Is.mat_estimate {Γ : Type} [Enc Γ] {T : Action Γ Y} {e : G → Γ} {Δ : Representation G Y} (h : T.Is e Δ)
    (φ : V μ → G) : (estimate T fun z => e (φ z)).mat = sampleOp Δ φ := by
  simp only [estimate, ↓mat_seq_clean, ↓mat_clean_seq, mat_seq, mat_onFst_const, mat_step, mat_onSnd, mat_given, h _,
    sampleOp]

namespace IsLayer

variable {A A' K : Subgroup G} {φ : V μ → G} (h : IsLayer A A' φ)
include h

theorem covers : Covers A A' φ := ⟨h.normal', h.le, h.mem, h.hom, h.onto⟩

theorem sq_mem {a : G} (ha : a ∈ A) : a ^ 2 ∈ A' := by
  have := h.normal'
  obtain ⟨z, hz⟩ := h.covers.exists_mk ha
  rw [← QuotientGroup.eq_one_iff, sq, QuotientGroup.mk_mul, ← hz, ← h.covers.mk_add, ZModModule.add_self,
    QuotientGroup.eq_one_iff]
  exact h.covers.zero_mem

omit h in
/-- PAPER. Before Definition 32.7: `A / A'` is an elementary abelian `2`-group. -/
theorem elementaryAbelian (h : IsLayer A A' φ) :
    AbelianOver A A' ∧ ∀ a ∈ A, a ^ 2 ∈ A' := ⟨h.covers.abelianOver, fun _ => h.sq_mem⟩

/-- The preimage of `(K ∩ A) / A'` in `𝔽₂^μ`. -/
private def preimage (K : Subgroup G) : Submodule (ZMod 2) (V μ) :=
  have := h.covers.normal_subgroupOf
  AddSubgroup.toZModSubmodule 2
    (Subgroup.toAddSubgroup' (((K.subgroupOf A).map (QuotientGroup.mk' _)).comap h.covers.induced))

/-- `{z : φ(z) ∈ K}` is a subspace, the preimage of `(K ∩ A) / A'`. -/
private theorem mem_preimage (hK : A' ≤ K) {z} : z ∈ h.preimage K ↔ φ z ∈ K :=
  ⟨fun ⟨a, ha, e⟩ => by
    simpa [Subgroup.mem_subgroupOf] using K.mul_mem ha (hK (QuotientGroup.eq (a := a) (b := ⟨φ z, h.mem z⟩).1 e)),
    fun hz => ⟨⟨φ z, h.mem z⟩, hz, rfl⟩⟩

/-- Modulo `K` the `φ(z)` multiply as the `z` add, … -/
theorem mul_mem_iff (hK : A' ≤ K) (z z') : φ z * φ z' ∈ K ↔ φ (z + z') ∈ K := by
  simpa using K.mul_mem_cancel_right (y := φ (z + z')) (hK (h.hom z z'))

/-- … and have order at most two. -/
theorem inv_mul_mem_iff (hK : A' ≤ K) (z z') : (φ z)⁻¹ * φ z' ∈ K ↔ φ (z + z') ∈ K := by
  have two : φ z * φ z ∈ K := (h.mul_mem_iff hK z z).2 (ZModModule.add_self z ▸ hK h.covers.zero_mem)
  rw [← h.mul_mem_iff hK, ← K.mul_mem_cancel_left two]
  simp [mul_assoc]

/-- An element of `K A` lies in `K φ(v)` for some `v`. -/
theorem exists_mul (hK : A' ≤ K) {g : G} (hg : g ∈ K ⊔ A) : ∃ k ∈ K, ∃ v, g = k * φ v := by
  have := h.normal
  obtain ⟨k, hk, a, ha, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hg
  obtain ⟨v, hv⟩ := h.onto a ha
  exact ⟨k * (a * (φ v)⁻¹), mul_mem hk (hK (h.normal'.mem_comm hv)), v, by group⟩

omit h in
/-- PAPER. Definition 32.7: the characters of `A` that are trivial on `A'` are identified with vectors. -/
theorem exists_charEquiv (h : IsLayer A A' φ) : ∃ e : {η // IsChar A' φ η} ≃ Chars A A',
    ∀ η z, ((e η).1 ⟨φ z, h.mem z⟩ : ℂ) = sgn (η.1 ⬝ᵥ z) := by
  have sgn_inj : ∀ a b : ZMod 2, sgn a = sgn b → a = b := by decide
  let sign (η : V μ) : AddChar (V μ) ℂ :=
    { toFun z := sgn (η ⬝ᵥ z)
      map_zero_eq_one' := by simp
      map_add_eq_mul' z z' := by simp [dotProduct_add, AddChar.map_add_eq_mul] }
  have inj : Function.Injective sign := fun η η' e => funext fun i => sgn_inj _ _ <| by
    simpa [sign] using DFunLike.congr_fun e (Pi.single i 1)
  have onto : Function.Surjective sign :=
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, (AddChar.card_eq (α := V μ)).symm⟩).2
  refine h.covers.exists_charEquiv (ψ := fun η : {η // IsChar A' φ η} => sign η.1) (inj.comp Subtype.val_injective)
    fun c => ⟨?_, fun hc => ?_⟩
  · rintro ⟨η, rfl⟩ z hz
    simp [sign, η.2 z hz]
  · obtain ⟨η, rfl⟩ := onto c
    exact ⟨⟨η, fun z hz => sgn_inj _ _ (by simpa [sign] using hc z hz)⟩, rfl⟩

/-- The identification of the characters of `A` that are trivial on `A'` with vectors `η`. -/
@[expose] noncomputable def charEquiv : {η // IsChar A' φ η} ≃ Chars A A' := h.exists_charEquiv.choose

theorem charEquiv_apply (η z) : ((h.charEquiv η).1 ⟨φ z, h.mem z⟩ : ℂ) = sgn (η.1 ⬝ᵥ z) :=
  h.exists_charEquiv.choose_spec η z

open Classical in
/-- The operator `P_η` for `η ∈ 𝔽₂^μ`. -/
@[expose] noncomputable def proj [Finite G] (Δ : Representation G Y) (η : V μ) : Matrix Y Y ℂ :=
  if hη : IsChar A' φ η then Stab.proj Δ (h.charEquiv ⟨η, hη⟩).1 else 0

variable {Δ : Representation G Y} {Ξ : Y → ℂ}

/-- `Δ(φ(z)) Ξ` depends only on `z` modulo `S = {z : φ(z) ∈ A'}`, as `Δ(A')` fixes `Ξ`. -/
private theorem act_add (hΞ : Δ.Fixes A' Ξ) (z) {s} (hs : s ∈ h.preimage A') :
    Δ.act (φ (z + s)) *ᵥ Ξ = Δ.act (φ z) *ᵥ Ξ :=
  (hΞ.act_eq (by simpa [mul_assoc] using mul_mem (h.hom z s) (inv_mem ((h.mem_preimage le_rfl).1 hs)))).symm

/-- The coefficient `2^(-μ) ∑ z, (-1)^(η·z) Δ(φ(z)) Ξ` of `|η⟩` is `P_η Ξ`; both are `0` if `η` is not
orthogonal to `S`. -/
theorem component_eq [Finite G] (hΞ : Δ.Fixes A' Ξ) (η : V μ) : component Δ φ η *ᵥ Ξ = h.proj Δ η *ᵥ Ξ := by
  rw [component_mulVec, proj]
  split
  · next hη =>
    simp [h.covers.proj_mulVec hΞ, h.charEquiv_apply]
  · next hη =>
    obtain ⟨s, hs, one⟩ : ∃ s ∈ h.preimage A', sgn (η ⬝ᵥ s) = -1 := by
      obtain ⟨s, hs, ne⟩ : ∃ s, φ s ∈ A' ∧ η ⬝ᵥ s ≠ 0 := by simpa [IsChar] using hη
      exact ⟨s, (h.mem_preimage le_rfl).2 hs, ite_eq_right ne⟩
    have shift := Equiv.sum_comp (Equiv.addRight s) fun z => (sgn (η ⬝ᵥ z) : ℂ) • Δ.act (φ z) *ᵥ Ξ
    simp only [Equiv.coe_addRight, h.act_add hΞ _ hs, dotProduct_add, AddChar.map_add_eq_mul, one, mul_neg_one,
      Int.cast_neg, neg_smul,
      Finset.sum_neg_distrib, neg_eq_self] at shift
    rw [shift, smul_zero, zero_mulVec]

theorem trivialOn_iff (hK : A' ≤ K) (η : {η // IsChar A' φ η}) :
    TrivialOn (h.charEquiv η).1 K ↔ IsChar K φ η.1 := by
  have sign : ∀ a : ZMod 2, sgn a = 1 ↔ a = 0 := by decide
  refine (h.covers.trivialOn_iff hK _).trans (forall₂_congr fun z _ => ?_)
  rw [← Units.val_eq_one, h.charEquiv_apply, Int.cast_eq_one, sign]

private theorem eq_charEquiv {e : {η // IsChar A' φ η} ≃ Chars A A'}
    (he : ∀ η z, ((e η).1 ⟨φ z, h.mem z⟩ : ℂ) = sgn (η.1 ⬝ᵥ z)) : e = h.charEquiv :=
  Equiv.ext fun η => Subtype.ext (MonoidHom.ext fun v => h.covers.char_ext h.le
    (fun z _ => Units.ext ((he η z).trans (h.charEquiv_apply η z).symm)) v v.2)

/-- Proof of 32.8, for the operator of the circuit. The statement is `estimation`. -/
theorem sampleOp_mulVec [Finite G] (hΞ : Δ.Fixes A' Ξ) :
    sampleOp Δ φ *ᵥ tensorOfTwo (ket 0) Ξ = ∑ η, tensorOfTwo (ket η) (h.proj Δ η *ᵥ Ξ) := by
  ext x
  simp [Sieve.sampleOp_mulVec, h.component_eq hΞ, tensorOfTwo_apply, Pi.single_apply]

open Classical in
omit h in
/-- PAPER. Lemma 32.8, with (32.2), for the circuit `estimate`; `e` is the identification of Definition 32.7
(`exists_charEquiv`). -/
theorem estimation (h : IsLayer A A' φ) [Finite G] {e : {η // IsChar A' φ η} ≃ Chars A A'}
    (he : ∀ η z, ((e η).1 ⟨φ z, h.mem z⟩ : ℂ) = sgn (η.1 ⬝ᵥ z)) {Γ : Type} [Enc Γ] {code : G → Γ} {T : Action Γ Y}
    (acts : T.Is code Δ) (fixed : ∀ u ∈ A', Δ.act u *ᵥ Ξ = Ξ) :
    let P (η : V μ) := if hη : IsChar A' φ η then Stab.proj Δ (e ⟨η, hη⟩).1 else 0
    (estimate T fun z => code (φ z)).mat *ᵥ tensorOfTwo (ket 0) Ξ = ∑ η, tensorOfTwo (ket η) (P η *ᵥ Ξ) := by
  obtain rfl := h.eq_charEquiv he
  exact acts.mat_estimate φ ▸ h.sampleOp_mulVec fixed

/-- Proof of 32.9: the `η` that are trivial on `K ∩ A` form a subspace of dimension `μ'` with `2^μ' = |A| / |K ∩ A|`. -/
theorem exists_dual [Finite G] (hK : A' ≤ K) : ∃ W : Submodule (ZMod 2) (V μ), (∀ η, η ∈ W ↔ IsChar K φ η) ∧
    2 ^ Module.finrank (ZMod 2) W * Nat.card (K ⊓ A :) = Nat.card A := by
  have := h.covers.normal_subgroupOf
  let 𝒦 := AddSubgroup.toZModSubmodule 2 (h.preimage K).toAddSubgroup
  refine ⟨𝒦.perp, fun η => forall_congr' fun z => imp_congr (h.mem_preimage hK) (dotProduct_comm z η).congr_left, ?_⟩
  let H := (K.subgroupOf A).map (QuotientGroup.mk' (A'.subgroupOf A))
  have index : (H.comap h.covers.induced).index = (K.subgroupOf A).index := by
    rw [Subgroup.index_comap_of_surjective _ h.covers.induced_surjective, Subgroup.index_map_eq _
      (QuotientGroup.mk'_surjective _) (by rw [QuotientGroup.ker_mk']; exact Subgroup.comap_mono hK)]
  have card : Nat.card 𝒦.perp = (H.comap h.covers.induced).index := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := 𝒦)) ?_
    rw [Submodule.card_perp_mul_card]
    exact .trans (by simp) (H.comap h.covers.induced).index_mul_card.symm
  rw [← (K.subgroupOf A).index_mul_card, ← index, ← card, ← Subgroup.inf_subgroupOf_right,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv]
  exact congrArg (· * _) ((Module.natCard_eq_pow_finrank (K := ZMod 2)).trans (by rw [Nat.card_zmod])).symm

omit h in
/-- PAPER. After Proposition 32.9: if the subquotient is not central, `G` acts nontrivially by conjugation on the
characters of `A / A'`. -/
theorem exists_char_conj_ne (h : IsLayer A A' φ) [Finite G] (hc : ¬ Central A A') : ∃ (g : G) (η : Chars A A') (a : A),
    η.1 ⟨g * a * g⁻¹, h.normal.conj_mem a a.2 g⟩ ≠ η.1 a := by
  obtain ⟨g, a, ha, hg⟩ : ∃ g, ∃ a ∈ A, g * a * g⁻¹ * a⁻¹ ∉ A' := by simpa [Central] using hc
  obtain ⟨η, hη⟩ := h.covers.abelianOver.exists_char_ne (v := ⟨g * a * g⁻¹, h.normal.conj_mem a ha g⟩ * ⟨a, ha⟩⁻¹) hg
  exact ⟨g, η, ⟨a, ha⟩, by rwa [map_mul, map_inv, ne_eq, mul_inv_eq_one] at hη⟩

/-! ### The components `P_η Φ`, `η ∈ 𝔽₂^μ` -/

/-- By Lemma 32.5 (a) the squared norms of the `P_η Φ` add up to `1`. -/
theorem sum_nsq_proj [Finite G] (hK : A' ≤ K) (hΞ : Hides Δ K Ξ) : ∑ η, nsq (h.proj Δ η *ᵥ Ξ) = 1 := by
  classical
  rw [← Stab.sum_nsq_proj hΞ h.covers.abelianOver hK, ← h.charEquiv.sum_comp]
  refine (Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun η hη => ?_) fun η => ?_).symm
  · have other : ¬ IsChar A' φ η := by simpa using hη
    simp [proj, other, nsq_zero]
  · rw [proj, dite_eq_left η.2]

theorem coeff_component [Finite G] (hΞ : Δ.Fixes A' Ξ) (central : ∀ χ : Chars A A', CentralCoeff Δ K Ξ χ.1) (η : V μ) :
    (∀ k ∈ K, ∀ v, Δ.coeff (component Δ φ η *ᵥ Ξ) (k * φ v) = sgn (η ⬝ᵥ v) * nsq (component Δ φ η *ᵥ Ξ)) ∧
      ∀ g ∉ K ⊔ A, Δ.coeff (component Δ φ η *ᵥ Ξ) g = 0 := by
  rw [h.component_eq hΞ, proj]
  split
  · next hη =>
    have c := central (h.charEquiv ⟨η, hη⟩)
    exact ⟨fun k hk v => (c.1 k hk ⟨_, h.mem v⟩).trans (by rw [h.charEquiv_apply]; rfl), c.2⟩
  · simp [Representation.coeff, braket, nsq_zero]

end IsLayer

/-! ## Proposition 32.9 (a) -/

section Registers

variable {Y : Fin w → Type}

/-- The qubits of `y`, and the registers `Y j` with the qubits of the `η_j`; `Node` is the case of equal registers. -/
abbrev Nodes (μ : ℕ) (Y : Fin w → Type) : Type := V w × ∀ j, V μ × Y j

/-- The fresh qubits are in the state `|0⟩`; `fresh` is the case of equal registers. -/
@[expose] def freshAll (μ : ℕ) (x : ∀ j, Y j) : Nodes μ Y := (0, fun j => (0, x j))

theorem fresh_injective : (freshAll μ : (∀ j, Y j) → _).Injective := fun a b e => by
  simpa [freshAll, funext_iff] using e

variable [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]

/-- The representation controlled by `y`. -/
@[expose] def nodeRep (μ : ℕ) (Δ : ∀ j, Representation G (Y j)) : Representation G (Nodes μ Y) :=
  byBits fun j => (Δ j).after (V μ)

/-- Phase estimation on each register. -/
@[expose] noncomputable def phases (φ : V μ → G) (Δ : ∀ j, Representation G (Y j)) : Matrix (Nodes μ Y) (Nodes μ Y) ℂ :=
  1 ⊗ₖ piKron fun j => sampleOp (Δ j) φ

/-- The operations of Construction 4.3 and of Proposition 32.9 (a): phase estimation; `y(η)` is computed into the fresh
qubits. -/
@[expose] noncomputable def centralOp (y : (Fin w → V μ) → V w) (φ : V μ → G) (Δ : ∀ j, Representation G (Y j)) :
    Matrix (Nodes μ Y) (Nodes μ Y) ℂ :=
  funMatrix (fun x => (x.1 + y fun j => (x.2 j).1, x.2)) * phases φ Δ

theorem isUnitary_phases (φ : V μ → G) (Δ : ∀ j, Representation G (Y j)) : IsUnitary (phases φ Δ) :=
  IsUnitary.one.kronecker (piKron_isometry fun _ => isUnitary_sampleOp ..)

theorem isUnitary_centralOp (y : (Fin w → V μ) → V w) (φ : V μ → G) (Δ : ∀ j, Representation G (Y j)) :
    IsUnitary (centralOp y φ Δ) :=
  IsUnitary.mul (funMatrix_isometry fun (_, _) (_, _) h => by
    obtain ⟨h, rfl⟩ := Prod.mk.inj h
    exact Prod.ext (add_right_cancel h) rfl) (isUnitary_phases φ Δ)

theorem fresh_mulVec (Φ : ∀ j, Y j → ℂ) :
    funMatrix (freshAll μ) *ᵥ tensorOfFamily Φ =
      tensorOfTwo (ket 0) (tensorOfFamily fun j => tensorOfTwo (ket 0) (Φ j)) := by
  ext ⟨y, x⟩
  by_cases h : y = 0 ∧ ∀ j, (x j).1 = 0
  · obtain ⟨rfl, h⟩ := h
    rw [show x = fun j => (0, (x j).2) from funext fun j => Prod.ext (h j) rfl]
    refine (funMatrix_mulVec_apply fresh_injective _ fun j => (x j).2).trans ?_
    simp [tensorOfTwo_apply, tensorOfFamily_apply]
  · rw [funMatrix_mulVec_of_ne fun a e => h (by cases e; simp)]
    simp [tensorOfTwo_apply, tensorOfFamily_apply, Pi.single_apply, Finset.prod_ite_zero]
    grind

theorem nodeRep_act (Δ : ∀ j, Representation G (Y j)) (g : G) :
    (nodeRep μ Δ).act g = ctl fun y => piKron fun j => 1 ⊗ₖ (Δ j).act (if y j = 1 then g else 1) := by
  simp only [← ctl_const]
  rfl

theorem nodeRep_mulVec (Δ : ∀ j, Representation G (Y j)) (g : G) (y : V w) (u : Fin w → V μ → ℂ) (Φ : ∀ j, Y j → ℂ) :
    (nodeRep μ Δ).act g *ᵥ tensorOfTwo (ket y) (tensorOfFamily fun j => tensorOfTwo (u j) (Φ j)) =
      tensorOfTwo (ket y)
        (tensorOfFamily fun j => tensorOfTwo (u j) ((Δ j).act (if y j = 1 then g else 1) *ᵥ Φ j)) := by
  simp only [nodeRep_act, ctl_mulVec_tensorOfTwo_ket, piKron_mulVec_tensorOfFamily, kronecker_mulVec_tensorOfTwo,
    one_mulVec]

/-! ### Registers that lie in larger registers -/

theorem embeds_sampleOp {R R' : Type} [Fintype R] [DecidableEq R] [Fintype R'] [DecidableEq R'] {pad : R → R'}
    {Δ' : Representation G R'} {Δ : Representation G R} (acts : ∀ g, Embeds pad (Δ'.act g) (Δ.act g)) (φ : V μ → G) :
    Embeds (Prod.map id pad) (sampleOp Δ' φ) (sampleOp Δ φ) :=
  have turn := (Intertwines.refl (F2.walsh μ)).kronecker (.one pad)
  (turn.mul (.ctl fun _ => acts _)).mul turn

section
variable {Y' : Fin w → Type} [∀ j, Fintype (Y' j)] [∀ j, DecidableEq (Y' j)] {pad : ∀ j, Y j → Y' j}

/-- The basis states of the given registers among those of the larger registers. -/
abbrev padNodes (μ : ℕ) (pad : ∀ j, Y j → Y' j) : Nodes μ Y → Nodes μ Y' :=
  Prod.map id (Pi.map fun j => Prod.map id (pad j))

variable {Δ' : ∀ j, Representation G (Y' j)} {Δ : ∀ j, Representation G (Y j)}
  (acts : ∀ j g, Embeds (pad j) ((Δ' j).act g) ((Δ j).act g))
include acts

theorem embeds_nodeRep (g : G) : Embeds (padNodes μ pad) ((nodeRep μ Δ').act g) ((nodeRep μ Δ).act g) := by
  simp only [nodeRep_act]
  exact .ctl fun y => .piKron fun j => (Intertwines.one id).kronecker (acts j _)

theorem embeds_phases (φ : V μ → G) : Embeds (padNodes μ pad) (phases φ Δ') (phases φ Δ) :=
  (Intertwines.one id).kronecker (.piKron fun j => embeds_sampleOp (acts j) φ)

theorem embeds_centralOp (y) (φ : V μ → G) : Embeds (padNodes μ pad) (centralOp y φ Δ') (centralOp y φ Δ) :=
  .mul (.funMatrix fun _ => rfl) (embeds_phases acts φ)

end

section Central

variable {y : (Fin w → V μ) → V w} {φ : V μ → G} {Δ : ∀ j, Representation G (Y j)} {Φ : ∀ j, Y j → ℂ}
  {P : ∀ j, V μ → Y j → ℂ} (write : ∀ j, sampleOp (Δ j) φ *ᵥ tensorOfTwo (ket 0) (Φ j) =
    ∑ η, tensorOfTwo (ket η) (P j η))
include write

/-- The state that `centralOp` produces, if phase estimation writes `η` beside the component `P j η` of `Φ j`. -/
theorem centralOp_mulVec : centralOp y φ Δ *ᵥ tensorOfTwo (ket 0) (tensorOfFamily fun j => tensorOfTwo (ket 0) (Φ j)) =
    ∑ η : Fin w → V μ, tensorOfTwo (ket (y η)) (tensorOfFamily fun j => tensorOfTwo (ket (η j)) (P j (η j))) := by
  rw [centralOp, phases, ← mulVec_mulVec, kronecker_mulVec_tensorOfTwo, piKron_mulVec_tensorOfFamily, one_mulVec]
  refine (funMatrix_mulVec (g := fun x => (x.1 - y fun j => (x.2 j).1, x.2)) (fun _ => by simp)
    (fun _ => by simp) _).trans (funext fun ⟨v, x⟩ => ?_)
  rw [Finset.sum_apply, Fintype.sum_eq_single fun j => (x j).1]
  · simp [write, tensorOfTwo_apply, tensorOfFamily_apply, Pi.single_apply, sub_eq_zero]
  · intro η hη
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hη
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [tensorOfTwo_apply, hj.symm]))

/-- The common argument of Propositions 4.4 and 32.9 (a). An element of `K'` acts on the
components for `η` like a sign `(-1)^(η·v)`, and these signs cancel along the relation `y(η)`. -/
theorem hides_centralOp_of_components {K' : Subgroup G} (hy : ∀ η, IsRelation η (y η))
    (norm : ∀ j, ∑ η, nsq (P j η) = 1)
    (inside : ∀ g ∈ K', ∃ v, ∀ j η, (Δ j).coeff (P j η) g = sgn (η ⬝ᵥ v) * nsq (P j η))
    (outside : ∀ g ∉ K', ∀ j η, (Δ j).coeff (P j η) g = 0) :
    Hides (nodeRep μ Δ) K'
      (centralOp y φ Δ *ᵥ tensorOfTwo (ket 0) (tensorOfFamily fun j => tensorOfTwo (ket 0) (Φ j))) := by
  have coeff g :
      (nodeRep μ Δ).coeff
        (centralOp y φ Δ *ᵥ tensorOfTwo (ket 0) (tensorOfFamily fun j => tensorOfTwo (ket 0) (Φ j))) g =
      ∑ η : Fin w → V μ, ∏ j, (Δ j).coeff (P j (η j)) (if y η j = 1 then g else 1) := by
    simp only [Representation.coeff, centralOp_mulVec write, mulVec_sum, nodeRep_mulVec, braket_sum_left,
      braket_sum_right, braket_tensorOfTwo, braket_tensorOfFamily, braket_ket]
    refine Finset.sum_congr rfl fun η _ => (Fintype.sum_eq_single η fun η' hη => ?_).trans (by simp)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hη
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]))
  refine ⟨fun g hg => ?_, fun g hg => (coeff g).trans (Finset.sum_eq_zero fun η _ => ?_)⟩
  · obtain ⟨v, hv⟩ := inside g hg
    have factor η j : (Δ j).coeff (P j (η j)) (if y η j = 1 then g else 1) =
        sgn ((y η j • η j) ⬝ᵥ v) * nsq (P j (η j)) := by
      split_ifs with hj
      · rw [hv, hj, one_smul]
      · simp [(ZMod.two_cases _).resolve_right hj, Representation.coeff, Representation.act_one, braket_self]
    have signs η : ∏ j, (sgn ((y η j • η j) ⬝ᵥ v) : ℂ) = 1 := by
      rw [← Int.cast_prod, ← AddChar.map_sum, ← sum_dotProduct, (hy η).2]
      simp
    refine (coeff g).trans ?_
    simp only [factor, Finset.prod_mul_distrib, signs, one_mul]
    rw [← Fintype.prod_sum fun j η => (nsq (P j η) : ℂ)]
    simp only [← Complex.ofReal_sum, norm, Complex.ofReal_one, Finset.prod_const_one]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 (hy η).1
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [ite_eq_left ((ZMod.two_cases _).resolve_left hj), outside g hg]

end Central

/-- Proof of 32.9 (a), for the operators, for every `w` and every choice of `y`. The statement is
`IsLayer.converts_central`. -/
theorem IsLayer.hides_centralOp [Finite G] {A A' K : Subgroup G} {φ : V μ → G} (h : IsLayer A A' φ) (hK : A' ≤ K)
    (hc : Central A A') {y : (Fin w → V μ) → V w} (hy : ∀ η, IsRelation η (y η))
    {Δ : ∀ j, Representation G (Y j)} {Φ : ∀ j, Y j → ℂ} (hΦ : ∀ j, Hides (Δ j) K (Φ j)) :
    Hides (nodeRep μ Δ) (K ⊔ A) (centralOp y φ Δ *ᵥ funMatrix (freshAll μ) *ᵥ tensorOfFamily Φ) := by
  have fixes j := (hΦ j).fixes hK
  have := h.normal
  have := h.normal'
  have coeff j η := h.component_eq (fixes j) η ▸
    h.coeff_component (fixes j) (components_central (hΦ j) h.le hK hc) η
  rw [fresh_mulVec]
  refine hides_centralOp_of_components (fun j => h.sampleOp_mulVec (fixes j)) hy (fun j => ?_) (fun g hg => ?_)
    fun g hg j η => (coeff j η).2 g hg
  · exact h.sum_nsq_proj hK (hΦ j)
  · obtain ⟨k, hk, v, rfl⟩ := h.exists_mul hK hg
    exact ⟨v, fun j η => (coeff j η).1 k hk v⟩

end Registers

/-! ## Group registers -/

/-- The right regular representation `ϱ(g) |a⟩ = |a g⁻¹⟩` on the group register; `e` represents the elements of `G` by
bit strings. -/
@[expose] def regular (e : G ≃ V n) : Representation G (V n) where
  act g := funMatrix fun a => e (e.symm a * g⁻¹)
  act_one := by simp
  act_mul g h := by simp [mul_assoc]
  unitary g := funMatrix_isometry fun a b h => by simpa using h

/-- The operator of the circuit `embedding` (Definition 32.10): Hadamard gates on a fresh group register and then the
controlled action. The group register is `V n` with `regular e`. -/
@[expose] noncomputable def embed (e : G ≃ V n) (Δ : Representation G Y) : Matrix (V n × Y) Y ℂ :=
  ctl (fun a => Δ.act (e.symm a)) * walsh n ⊗ₖ (1 : Matrix Y Y ℂ) * funMatrix fun y : Y => ((0 : V n), y)

theorem embed_mulVec_apply (e : G ≃ V n) (Δ : Representation G Y) (Φ : Y → ℂ) (x : V n × Y) :
    (embed e Δ *ᵥ Φ) x = (√2 : ℂ)⁻¹ ^ n * (Δ.act (e.symm x.1) *ᵥ Φ) x.2 := by
  rw [embed, ← mulVec_mulVec, ← mulVec_mulVec, ← ket_tensorOfTwo, kronecker_mulVec_tensorOfTwo, one_mulVec,
    ctl_mulVec_tensorOfTwo]
  simp [walsh]

theorem embed_isometry (e : G ≃ V n) (Δ : Representation G Y) : (embed e Δ)ᴴ * embed e Δ = 1 :=
  mul_isometry ((isUnitary_ctl fun a => Δ.unitary (e.symm a)).mul (isUnitary_walsh.kronecker .one))
    (funMatrix_isometry fun _ _ h => (Prod.mk.inj h).2)

theorem embed_mulVec [Fintype G] (e : G ≃ V n) (Δ : Representation G Y) (Φ : Y → ℂ) :
    embed e Δ *ᵥ Φ = (√2 : ℂ)⁻¹ ^ n • ∑ a : G, tensorOfTwo (ket (e a)) (Δ.act a *ᵥ Φ) := by
  ext x
  classical
  obtain ⟨a, ha⟩ := e.surjective x.1
  simp [embed_mulVec_apply, Finset.sum_apply, tensorOfTwo_apply, Pi.single_apply, ← ha]

private theorem regular_mulVec (e : G ≃ V n) (g a : G) : (regular e).act g *ᵥ ket (e a) = ket (e (a * g⁻¹)) := by
  ext v; simp [regular, funMatrix_apply, Pi.single_apply]

/-- Proof of 32.11: `(ϱ(g) ⊗ 1) Φ^ϱ = 2^(-n/2) ∑ a, |a⟩ ⊗ Δ(a g) Φ`; … -/
private theorem regular_embed [Fintype G] (e : G ≃ V n) (Δ : Representation G Y) (Φ : Y → ℂ) (g : G) :
    ((regular e).beside Y).act g *ᵥ embed e Δ *ᵥ Φ =
      (√2 : ℂ)⁻¹ ^ n • ∑ a : G, tensorOfTwo (ket (e a)) (Δ.act (a * g) *ᵥ Φ) := by
  simp only [embed_mulVec, mulVec_smul, mulVec_sum, Representation.beside, kronecker_mulVec_tensorOfTwo, one_mulVec,
    regular_mulVec]
  rw [← Equiv.sum_comp (Equiv.mulRight g)]
  simp

/-- … hence `c_(Φ^ϱ)(g)` is the mean over `a` of `⟨Δ(a) Φ, Δ(a g) Φ⟩`, … -/
private theorem coeff_embed [Fintype G] (e : G ≃ V n) (Δ : Representation G Y) (Φ : Y → ℂ) (g : G) :
    ((regular e).beside Y).coeff (embed e Δ *ᵥ Φ) g =
      (Fintype.card G : ℂ)⁻¹ * ∑ a : G, braket (Δ.act a *ᵥ Φ) (Δ.act (a * g) *ᵥ Φ) := by
  classical
  rw [Representation.coeff, regular_embed, embed_mulVec, braket_smul_left, braket_smul_right, ← mul_assoc,
    Fintype.card_congr e]
  simp [braket_sum_left, braket_sum_right, braket_tensorOfTwo, braket_ket, ← mul_pow, ← inv_pow,
    Crypto.inv_sqrt_two_mul_self]

/-- … which is `c_Φ(g)`. The result of the embedding hides the same subgroup. -/
theorem hides_embed (e : G ≃ V n) {Δ : Representation G Y} {K : Subgroup G} {Φ : Y → ℂ} (h : Hides Δ K Φ) :
    Hides ((regular e).beside Y) K (embed e Δ *ᵥ Φ) := by
  have := Fintype.ofEquiv _ e.symm
  have term a g : braket (Δ.act a *ᵥ Φ) (Δ.act (a * g) *ᵥ Φ) = Δ.coeff Φ g := by
    rw [Δ.act_mul, ← mulVec_mulVec, braket_unitary (Δ.unitary a), Representation.coeff]
  have mean g : ((regular e).beside Y).coeff (embed e Δ *ᵥ Φ) g = Δ.coeff Φ g := by
    simp [coeff_embed, term]
  exact ⟨fun g hg => (mean g).trans (h.one g hg), fun g hg => (mean g).trans (h.zero g hg)⟩

namespace Action.Is

open Staged

variable {Γ Z : Type} [Fintype Z] [DecidableEq Z] {T : Action Γ Y} {e : G → Γ} {Δ : Representation G Y}

theorem regular (e : G ≃ V n) : (Strings.of e).regular.Is e (regular e) := fun g => by
  simp [Strings.regular, Strings.of, Stab.regular]

theorem beside (h : T.Is e Δ) : (T.beside Z).Is e (Δ.beside Z) := fun g => by
  ext
  simp [Action.beside, h g, Representation.beside, Ket.ctl, one_apply]

theorem after (h : T.Is e Δ) : (T.after Z).Is e (Δ.after Z) := fun g => by
  simp [Action.after, h g, Representation.after, Representation.ctl]

theorem mat_embedding {e : G ≃ V n} {T : Action (V n) Y} (h : T.Is e Δ) : (embedding T).mat = embed e Δ := by
  have acts a : (T a).mat = Δ.act (e.symm a) := by simpa using h (e.symm a)
  simp only [embedding, ↓mat_seq_released, ↓mat_seq_clean, mat_seq, mat_map, mat_onFst_const, mat_step, mat_onSnd,
    acts, embed]

end Action.Is

/-- PAPER. In Definition 32.10: `ϱ(g) |a⟩ = |a g⁻¹⟩`, a representation on `n` qubits. -/
theorem regular_ket (e : G ≃ V n) : (∃ ϱ, (Strings.of e).regular.Is e ϱ) ∧
    ∀ g a, ((Strings.of e).regular (e g)).mat *ᵥ ket (e a) = ket (e (a * g⁻¹)) :=
  ⟨⟨_, .regular e⟩, fun g a => Action.Is.regular e g ▸ regular_mulVec e g a⟩

variable {Δ : Representation G Y} {K : Subgroup G} {Φ : Y → ℂ}

/-- PAPER. Lemma 32.11, for the circuit `embedding`. -/
theorem embeds [Fintype G] (e : G ≃ V n) {T : Action (V n) Y} (acts : T.Is e Δ) (h : Hides Δ K Φ) :
    (embedding T).mat *ᵥ Φ = (√2 : ℂ)⁻¹ ^ n • ∑ a : G, tensorOfTwo (ket (e a)) (Δ.act a *ᵥ Φ) ∧
      HidesUnder (fun g => ((Strings.of e).regular.beside Y (e g)).mat) K ((embedding T).mat *ᵥ Φ) := by
  rw [acts.mat_embedding]
  exact ⟨embed_mulVec .., _, funext fun g => ((Action.Is.regular e).beside g).symm, hides_embed e h⟩

open Classical in
/-- PAPER. After Lemma 32.11: the result is a purification of the subgroup state of `K`. If the second register is
traced out, the group register is in the uniform mixture of the coset states of `K`. -/
theorem embed_reduced (e : G ≃ V n) {T : Action (V n) Y} (acts : T.Is e Δ) (h : Hides Δ K Φ) (a b : G) :
    braket (fun y => ((embedding T).mat *ᵥ Φ) (e a, y)) (fun y => ((embedding T).mat *ᵥ Φ) (e b, y)) =
      (2 ^ n : ℂ)⁻¹ * if a⁻¹ * b ∈ K then 1 else 0 := by
  have row (c : G) : (fun y => (embed e Δ *ᵥ Φ) (e c, y)) = (√2 : ℂ)⁻¹ ^ n • Δ.act c *ᵥ Φ := by
    ext y; simp [embed_mulVec_apply]
  rw [acts.mat_embedding, row, row, braket_smul_left, braket_smul_right, h.braket_act, ← mul_assoc]
  simp [← mul_pow, ← inv_pow, Crypto.inv_sqrt_two_mul_self]

/-! ## Lifting -/

/-- PAPER. Lemma 32.12. -/
theorem IsLayer.exists_liftSpace {A A' K : Subgroup G} {φ : V μ → G} (h : IsLayer A A' φ) (hK : A' ≤ K) {g : G}
    (hg : g ∈ K ⊔ A) : ∃ 𝒵 : Submodule (ZMod 2) (V (μ + 1)), μ + 1 ≤ Module.finrank (ZMod 2) 𝒵 + μ ∧
      (∃ v ∈ 𝒵, v 0 ≠ 0) ∧ (∀ v v', (liftMap φ g v)⁻¹ * liftMap φ g v' ∈ K ↔ v + v' ∈ 𝒵) ∧
      ∀ v, v ∈ 𝒵 ↔ liftMap φ g v ∈ K := by
  have := h.normal
  obtain ⟨a, ha, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 (sup_comm K A ▸ hg)
  obtain ⟨z₀, hz₀⟩ := h.onto a ha
  have coset v : (φ (Fin.tail v + v 0 • z₀))⁻¹ * liftMap φ (a * k) v ∈ K := by
    obtain e | e := ZMod.two_cases (v 0)
    · simp [liftMap, e]
    · simpa [liftMap, e, ZMod.val_one, mul_assoc] using mul_mem (mul_mem (hK (h.hom (Fin.tail v) z₀)) (hK hz₀)) hk
  let 𝒦 := h.preimage K
  let f : V (μ + 1) →ₗ[ZMod 2] V μ := LinearMap.funLeft _ _ Fin.succ + (LinearMap.proj 0).smulRight z₀
  have hf v : f v = Fin.tail v + v 0 • z₀ := rfl
  have mem v : v ∈ 𝒦.comap f ↔ φ (f v) ∈ K := h.mem_preimage hK
  have same_codim : Module.finrank (ZMod 2) (V (μ + 1) ⧸ 𝒦.comap f) = Module.finrank (ZMod 2) (V μ ⧸ 𝒦) := by
    have onto : Function.Surjective f := fun z => ⟨Fin.cons 0 z, by simp [hf]⟩
    have := ((𝒦.mkQ ∘ₗ f).quotKerEquivOfSurjective (𝒦.mkQ_surjective.comp onto)).finrank_eq
    rwa [LinearMap.ker_comp, Submodule.ker_mkQ] at this
  refine ⟨𝒦.comap f, ?_, ⟨Fin.cons 1 z₀, (mem _).2 ?_, by simp⟩, fun v v' => ?_, fun v => ?_⟩
  · have := (𝒦.comap f).finrank_quotient_add_finrank
    have := 𝒦.finrank_quotient_le
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at *
    omega
  · simpa [hf, ZModModule.add_self] using hK h.covers.zero_mem
  · rw [mem, map_add, ← h.inv_mul_mem_iff hK, ← K.mul_mem_cancel_left (coset v),
      ← K.mul_mem_cancel_right (inv_mem (coset v'))]
    simp [mul_assoc, hf]
  · simpa [mem, hf] using (K.mul_mem_cancel_right (y := φ (f v)) (coset v)).symm

end QL.Stab
