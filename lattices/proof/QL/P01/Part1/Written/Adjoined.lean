/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Circuits.Boxed
public import QL.Quantum.Listing.Written.Gates

/-! # The set of gates with one further gate `V`, whose inverse is not to be used -/

public section

namespace QL

open Crypto Matrix

/-- The foreign gates but for the one whose inverse has the code `bad`. -/
@[expose, reducible] def Extra.without (ex : Extra) (bad : BinaryTree) : Extra :=
  ⟨ex.env, fun f => ex.allows f ∧ ∀ b, f.code b ≠ bad⟩

/-- That gate is a socket. -/
@[expose, reducible] def Sockets.without (ex : Extra) (bad : BinaryTree) : @Sockets (ex.without bad) :=
  @Sockets.mk (ex.without bad) ⟨fun f b => ex.allows f ∧ f.code b ≠ bad⟩ fun h => ⟨h.1, h.2 _⟩

namespace GateSet

variable {𝒢 : GateSet} {l : ℕ} (V : unitaryGroup (BitVec l) ℂ)

theorem in_without (bad : BinaryTree) :
    @Extra.In (𝒢.extra.without bad) (@Sockets.allowed _ (.without 𝒢.extra bad)) 𝒢 :=
  @Extra.In.mk (_) (_) 𝒢 fun h => @Extra.In.gate 𝒢.extra 𝒢.extra.allowed 𝒢 _ _ _ h.1

theorem circuitOp_old {n : ℕ} (C : List (Placed n 𝒢.Gate)) : circuitOperator (C.map (old V)) = circuitOperator C := by
  induction C with
  | nil => rfl
  | cons p C ih => exact congrArg (· * p.operator) ih

/-- A gate of `𝒢` in the larger set. -/
private def up (g : 𝒢.Gate) : (𝒢.adjoin V).Gate := ⟨g.1 + 2, Nat.add_lt_add_right g.2 2⟩

/-- The words of `W` in the larger set. -/
private noncomputable def Wording.adjoin (W : 𝒢.Wording) : (𝒢.adjoin V).Wording where
  word g := (W.word g).map (old V)
  short g := (List.length_map _).trans_le (W.short g)
  exact g := (circuitOp_old V _).trans (W.exact g)
  target g := List.forall_mem_map.2 (W.target g)
  phase := up V W.phase
  phase_arity := W.phase_arity
  phase_mat := W.phase_mat
  had := up V W.had
  had_arity := W.had_arity
  had_mat := W.had_mat
  inv
    | ⟨0, _⟩ => 𝒢.boxInv V
    | ⟨1, _⟩ => 𝒢.box V
    | ⟨g + 2, h⟩ => up V (W.inv ⟨g, Nat.lt_of_add_lt_add_right h⟩)
  inverts
    | ⟨0, _⟩ => ⟨rfl, fun _ _ => rfl⟩
    | ⟨1, _⟩ => ⟨rfl, fun _ _ => (star_star _).symm⟩
    | ⟨_ + 2, _⟩ => W.inverts _
  single := (List.length_map _).trans W.single

variable (𝒢) in
/-- `table` is the table of words in which the inverse of `V` stands only as the inverse of `V`. -/
@[expose] def Boxed (table : BinaryTree) : Prop := ∃ W : (𝒢.adjoin V).Wording, W.table = table ∧
  (∀ γ, W.inv γ = 𝒢.boxInv V → γ = 𝒢.box V) ∧ ∀ g, ∀ p ∈ W.word g, p.gate ≠ 𝒢.boxInv V

/-- The table for the larger set: the numbers of the gates grow by two. -/
@[expose] def shifted (t : List (List (ℕ × List ℕ)) × ℕ × ℕ × ℕ × List ℕ) : BinaryTree :=
  enc (t.1.map (·.map fun p => (p.1 + 2, p.2)), t.2.1 + 2, t.2.2.1 + 2, t.2.2.2.1 + 2, 1 :: 0 :: t.2.2.2.2.map (· + 2))

theorem Worded.boxed {t} (h : 𝒢.Worded (enc t)) : 𝒢.Boxed V (shifted t) := by
  obtain ⟨W, known⟩ := h
  obtain rfl : W.numbers = t := Enc.Injective.inj (W.table_eq.symm.trans known)
  refine ⟨W.adjoin V, (Wording.table_eq _).trans (congrArg enc (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl
    (Prod.ext rfl ?_))))), ?_, fun g p hp => ?_⟩
  · simp only [Wording.numbers, Wording.adjoin, List.map_map, Function.comp_def]
    rfl
  · exact (List.ofFn_succ.trans (congrArg _ List.ofFn_succ)).trans
      (congrArg (1 :: 0 :: ·) (List.map_ofFn (f := fun g => (W.inv g).1) (g := (· + 2))).symm)
  · rintro ⟨_ | _ | _, _⟩ same
    exacts [rfl, (nomatch same), nomatch same]
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hp
    nofun

/-- One table serves all `V`. -/
theorem Worded.exists_boxed {table : BinaryTree} (h : 𝒢.Worded table) :
    ∃ table', ∀ l (V : unitaryGroup (BitVec l) ℂ), 𝒢.Boxed V table' :=
  have ⟨W, _⟩ := h
  ⟨_, fun _ V => Worded.boxed V ⟨W, W.table_eq⟩⟩

variable {V} {table : BinaryTree} (h : 𝒢.Boxed V table)
include h

theorem Boxed.worded : (𝒢.adjoin V).Worded table := h.imp fun _ => And.left

/-- No word with this table has the inverse of `V`. -/
theorem Boxed.ne_boxInv {W : (𝒢.adjoin V).Wording} (known : W.table = table) {g p} (hp : p ∈ W.word g) :
    p.gate ≠ 𝒢.boxInv V := by
  obtain ⟨W', known', -, avoids⟩ := h
  have same := ((Wording.table_eq_iff _).1 (known.trans known'.symm)).1 g
  obtain ⟨p', hp', e⟩ := List.mem_map.1 (same ▸ List.mem_map_of_mem (f := enc) hp)
  exact (Enc.Injective.inj (BinaryTree.cons.inj e).1 : p'.gate = p.gate) ▸ avoids g p' hp'

/-- All gates but the inverse of `V` may be applied in long circuits. -/
theorem Boxed.nativeOn_open : let _ := (𝒢.adjoin V).extra.without (enc (𝒢.boxInv V))
    let _ : Sockets := .without ..
    Gates.Native (G := (𝒢.adjoin V).Gate) (al := Sockets.allowed) (· ≠ 𝒢.boxInv V) := by
  intro _ _
  obtain ⟨W, known, -⟩ := h
  exact Wording.native known fun γ ne => ⟨⟨_, _, rfl, W.inverts γ⟩, fun e => ne (Enc.Injective.inj e)⟩

/-- The gates of `𝒢` may be applied in short circuits. -/
theorem Boxed.nativeOn_old : let _ := (𝒢.adjoin V).extra.without (enc (𝒢.boxInv V))
    Gates.Native (G := (𝒢.adjoin V).Gate) fun γ => γ ≠ 𝒢.box V ∧ γ ≠ 𝒢.boxInv V := by
  intro _
  obtain ⟨W, known, inverse, -⟩ := h
  exact Wording.native known fun γ ne => ⟨⟨_, _, rfl, W.inverts γ⟩, Bool.forall_bool.2
    ⟨fun e => ne.2 (Enc.Injective.inj e), fun e => ne.1 (inverse γ (Enc.Injective.inj e))⟩⟩

end GateSet

namespace Sieve

open F2 Staged Gamma IntLat

variable {𝒢 : GateSet} {l n : ℕ} {V : unitaryGroup (BitVec l) ℂ}

/-- `Prep` does not use the inverse of `V`, and the action uses gates of `𝒢` only. -/
structure Circuits.Open (D : Circuits n (𝒢.adjoin V).Gate) : Prop where
  prep : ∀ p ∈ D.prepGates, p.gate ≠ 𝒢.boxInv V
  act : ∀ p ∈ D.actGates, p.gate ≠ 𝒢.box V ∧ p.gate ≠ 𝒢.boxInv V

theorem Circuits.open_boxed (D : Circuits n 𝒢.Gate) (V) : (D.boxed V).Open :=
  ⟨List.forall_mem_singleton.2 nofun, List.forall_mem_map.2 fun _ _ => ⟨nofun, nofun⟩⟩

variable (𝒢 V) (P : Prog Empty Empty) (C : ℕ)

/-- The circuits without the inverse of `V`. -/
@[expose] def forwards : Set (Common.QuantumCircuit (𝒢.adjoin V).Gate) := {U | ∀ p ∈ U.gates, p.gate ≠ 𝒢.boxInv V}

variable {𝒢 V} in
/-- The inverse of `V` stands in no word and is no socket. -/
theorem forward_subset {table : BinaryTree} (words : 𝒢.Boxed V table) :
    @GateSet.forward ((𝒢.adjoin V).extra.without (enc (𝒢.boxInv V))) (.without ..) (𝒢.adjoin V) table ⊆
      forwards 𝒢 V := fun _ among p hp => (among p hp).elim
  (fun ⟨_, known, _, _, mem, same⟩ => same ▸ words.ne_boxInv known mem) fun ⟨_, _, ok, code⟩ same =>
    ok.2 (code.symm.trans (congrArg enc same))

/-- The circuit `U_i` of Corollary 4.6 is written without the inverse of `V`. -/
@[expose] def SourceOpenAt : Prop :=
  ∀ r k Q (D : Circuits (r * r * k) (𝒢.adjoin V).Gate), D.Open → LiftPar r k Q D → ∀ i, i ≤ k →
    ∀ X : Set (LiftData r k D), X.InjOn (·.input) → Nonempty X →
      let n := k - i
      let cells := Tree.cells r (Fin D.m → Bool) n
      ∃ U ∈ forwards 𝒢 V,
        ∃ b, U.IsUniform P ((UnaryNumber.mk r, UnaryNumber.mk Q, UnaryNumber.mk k, D), UnaryNumber.mk i) ((Q + 2) ^ C) ∧
        (U.size : ℝ) ≤ (n + 1) ^ 2 * (r * r + 1 : ℕ) ^ n * (Q + 2) ^ C ∧ (∀ a, ∀ s ∈ cells a, s.length ≤ b) ∧
        U.AppliesOn bitsOf (fun x : X => x.1.circuit n) (fun _ _ => Common.inCells b [])
          fun _ a => Common.inCells b (cells a)

/-- The circuit of Theorem 4.11 is written without the inverse of `V`. -/
@[expose] def LiftOpenAt [Elimination] : Prop :=
  ∀ r k Q (D : Circuits (r * r * k) (𝒢.adjoin V).Gate), D.Open → LiftPar r k Q D →
    ∀ X : Set (LiftData r k D), X.InjOn (·.input) → Nonempty X →
      ∃ 𝒞 ∈ forwards 𝒢 V, 𝒞.IsUniform P (UnaryNumber.mk r, UnaryNumber.mk Q, UnaryNumber.mk k, D) ((Q + 2) ^ C) ∧
        (𝒞.size : ℝ) ≤ copies r (k + 1) * (Q + 2) ^ C ∧
        𝒞.CarriesOut bitsOf fun x : X => x.1.trial.map fun L l => (L l).mat

end Sieve

end QL
