/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Five.Strings
import QL.P01.Adjoint.Chains.Chain
public import QL.P01.Pair.Poly
import QL.Poly.Tactic.Enc.Derive

/-! # The circuits of Theorem 36.3 and Construction 36.4 as tasks; the classical part of Construction 36.4 -/

public section

namespace QL.Pair

open scoped Pointwise

namespace GenQuery

variable {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (q : GenQuery r ι)

theorem group_eq : q.group = OrthQ q.S q.L (endStr q.Ω) (q.term 0) := rfl

/-- `𝖲` -/
abbrev sz : ℕ := Adjoint.sz r q.D q.μ q.Rsq

namespace Valid

variable {q} (h : q.Valid)
include h

theorem between : ∀ a ∈ q.chain, (2 : ℤ) • q.ring ≤ a ∧ a ≤ q.ring := by
  intro a ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have le : j ≤ q.μ.length := by have := h.length; omega
  rw [List.getElem_eq_getD ⊥]
  exact ⟨h.chain.two_smul_le le, h.chain.term_le le⟩

theorem fg_chain : ∀ a ∈ q.chain, a.FG := fun a ha => h.pair.fg_rr.of_le (h.between a ha).2

theorem dimTwo_eq : dimTwo q.ring (q.term 0) = q.D₂ := by rw [dimTwo, h.index, Nat.log_pow one_lt_two]

theorem D₂_le : q.D₂ ≤ q.D :=
  h.dimTwo_eq.ge.trans ((dimTwo_le_finrank h.pair.fg_rr h.chain.isNil.two_le h.chain.le).trans_eq h.rank)

theorem length_le : q.μ.length ≤ 2 * r + 2 :=
  (Nat.pow_le_pow_iff_right one_lt_two).1 <| h.params.len_le.trans <| by
    grw [pow_add, mul_comm 2, pow_mul, mul_comm 4, r.lt_two_pow_self.le]
    rfl

end Valid

variable [Enumeration ι] [Enc ι]

/-- The input of the circuit, with the Hermite forms of the lattices. -/
@[expose] noncomputable def input : BinaryTree := enc (q.S, q.L, q.N, q.Ω, q.chain, q.v, q.v', q.b, q.b')

attribute [fields] encGenQuery

/-- The hypotheses on `β`, as far as the choice of registers depends on them. -/
structure Bits (β : ℕ) : Prop where
  r_le : r ≤ β
  R₁sq : leafCount q.R₁sq ≤ β
  Rsq : leafCount q.Rsq ≤ β
  data : leafCount (q.S, q.b, q.b', q.Ω, q.v, q.v') ≤ β

omit [Fintype ι] [DecidableEq ι] in
theorem data_le_input : leafCount (q.S, q.b, q.b', q.Ω, q.v, q.v') ≤ q.input.size := by
  simp only [input, leafCount, enc_mk, BinaryTree.size_cons]
  omega

omit [Fintype ι] [DecidableEq ι] in
theorem lattices_le_input :
    leafCount q.L ≤ q.input.size ∧ leafCount q.N ≤ q.input.size ∧ leafCount q.chain ≤ q.input.size := by
  simp only [input, leafCount, enc_mk, BinaryTree.size_cons]
  omega

end GenQuery

@[instance_reducible] noncomputable instance instSigEncGenSig : InterfaceCode genSig :=
  ⟨fun q => enc q.query, fun _ => inferInstance⟩

@[instance_reducible] noncomputable instance instSigEncSplit2Sig : InterfaceCode split2Sig :=
  ⟨fun q => enc (q.1.query, UnaryNumber.mk q.2), fun _ => inferInstance⟩

/-- A valid query is computed from its parts; its numbers and its chain are short, however they are computed. -/
theorem GenQuery.poly_of_valid {Γ : Ctx} {r : Γ.ι → ℕ} {ι : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] {q : ∀ i, GenQuery (r i) (ι i)}
    (h : ∀ i, (q i).Valid) (hr : PolyU Γ r) (hD : PolyU Γ fun i => (q i).D) (hD₂ : PolyU Γ fun i => (q i).D₂)
    (hμ : Poly Γ fun i => (q i).μ) (hR₁ : Poly Γ fun i => (q i).R₁sq) (hR : Poly Γ fun i => (q i).Rsq)
    (hS : Poly Γ fun i => (q i).S) (hL : Poly Γ fun i => (q i).L) (hN : Poly Γ fun i => (q i).N)
    (hΩ : Poly Γ fun i => (q i).Ω) (chain : Poly Γ fun i => (q i).chain) (hv : Poly Γ fun i => (q i).v)
    (hv' : Poly Γ fun i => (q i).v') (hb : Poly Γ fun i => (q i).b) (hb' : Poly Γ fun i => (q i).b')
    (small : Small Γ (fun i => Submodule ℤ (Matrix (ι i) (ι i) ℚ)) fun i X =>
      (2 : ℤ) • (q i).ring ≤ X ∧ X ≤ (q i).ring) : Poly Γ q := by
  have D_le i : (q i).D ≤ leafCount (q i).S := (h i).rank.ge.trans ((h i).pair.finrank_rr.2.trans
    (by simpa [sq, Enumeration.card_eq] using card_mul_card_le (q i).S))
  have hD : PolyU Γ fun i => (q i).D := hD.resize_small (.un hS.leafCount) D_le
  have len : PBd Γ fun i => 2 * r i + 2 := by poly
  refine poly_of hr hD (hD₂.resize_small (.un hS.leafCount) fun i => (h i).D₂_le.trans (D_le i))
    (hμ.resize_small ((Small.nat_le hD.toPoly).list len) fun i =>
      ⟨(h i).length_le, fun x hx => ((h i).params.mem x hx).2⟩) hR₁ hR hS hL hN hΩ (chain.resize_small
    (small.list (len.add (.const 1))) fun i => ⟨?_, (h i).between⟩) hv hv' hb hb'
  exact (h i).length.trans_le (Nat.succ_le_succ (h i).length_le)

instance instInjT : ∀ I : Ix, Enc.Injective I.T
  | .fin n => inferInstanceAs (Enc.Injective (Fin n))
  | .sum I J => have := instInjT I; have := instInjT J; inferInstanceAs (Enc.Injective (I.T ⊕ J.T))
  | .prod I J => have := instInjT I; have := instInjT J; inferInstanceAs (Enc.Injective (I.T × J.T))

/-- The circuit of Theorem 36.3. -/
@[expose] def genTask : Task genSig where
  Valid q := q.query.Valid
  Ok q l := AllIn l q.query.group
  Good q l := Generates l q.query.group
  eps _ := 1 / 4

/-- The circuit of Construction 36.4, where `𝒢` is the circuit of Theorem 37.14. -/
@[expose] def split2Task : Task split2Sig where
  Valid q := q.1.query.ValidTwo q.2
  Ok q := SplitOk q.1.query.S q.1.query.L q.1.query.N (endStr q.1.query.Ω)
  Good q := SplitAll q.1.query.S q.1.query.L q.1.query.N (endStr q.1.query.Ω)
  eps _ := 1 / 4

theorem GenQuery.Returns.mem_laws {I : Ix} {r : ℕ} {q : GenQuery r I.T} {K} (h : q.Returns K) :
    K ∈ genTask.laws (q.call I) := fun _ =>
  ⟨h.sound, (K.pr_compl {l | Generates l q.group}).trans_le (by
    have := h.complete
    change _ ≤ ((1 / 4 : ℚ) : ℝ)
    push_cast
    linarith)⟩

/-! ## Construction 36.4 -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The list of the projections `p`. -/
@[expose] def splitProj (l : List (Matrix ι ι ℚ)) : List (Matrix ι ι ℚ) := (halves l).foldl splitBy []

/-- The output of the decomposition circuit, from that of the given circuit. -/
@[expose] noncomputable def splitOut [Enumeration ι] [Enc ι] (L : Submodule ℤ (ι → ℚ)) (l : List (Matrix ι ι ℚ)) :
    List (Submodule ℤ (ι → ℚ)) := sortedImages L (splitProj l)

/-- The distribution of the output of the decomposition circuit, for the distribution `𝒢` of the output of the given
circuit. -/
@[expose] noncomputable def splitting [Enumeration ι] [Enc ι] (L : Submodule ℤ (ι → ℚ))
    (𝒢 : PMF (List (Matrix ι ι ℚ))) :
    PMF (List (Submodule ℤ (ι → ℚ))) :=
  𝒢.map (splitOut L)

end QL.Pair
