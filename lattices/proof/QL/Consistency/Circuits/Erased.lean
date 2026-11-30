/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Socket
public import QLStatement.Base.Tie.Given.Several
import QL.P01.Written.Chained
import Batteries.Data.BitVec.Lemmas
import QL.Quantum.Built.Applied
public import QLStatement.P01.Text.One.Regev

/-! # A written circuit, or a template, has erased what it has computed on the way

One Toffoli gate leaves `a ∧ b` on a spare qubit: it does not carry out «compute `a ∧ b`, hold it, uncompute it». Two
Toffoli gates do. -/

public section

namespace QL.Consistency

open Crypto Matrix Common Staged Chain

/-- CONSISTENCY of `remaining`. In the basis states of which the final states consist, a qubit holds one of the bits
that may remain, always the same one, or it always holds the same. -/
theorem erased {G X : Type} [Gates G] [Gates.Matrices G] {C : Common.QuantumCircuit G} {Y : X → Type} [∀ x, Enc (Y x)]
    {input : X → List Bool} {R : ∀ x, Trial (Y x)} {output : ∀ x, Y x → List Bool} (h : C.CarriesOut input R output)
    (q : ℕ) :
    (∃ p, ∀ x z, circuitOperator C.gates z (C.join (input x) [] 0) ≠ 0 →
      ∃ t, (R x).amp t ≠ 0 ∧ z.getLsbD q = remaining input R output ⟨x, t⟩ p) ∨
    ∀ x x' z z', circuitOperator C.gates z (C.join (input x) [] 0) ≠ 0 →
      circuitOperator C.gates z' (C.join (input x') [] 0) ≠ 0 → z.getLsbD q = z'.getLsbD q := by
  obtain ⟨-, -, final, compiles, -, only⟩ := h
  have placed x z (occurs : circuitOperator C.gates z (C.join (input x) [] 0) ≠ 0) :
      ∃ t, (R x).amp t ≠ 0 ∧ z ∈ final ⟨x, t⟩ :=
    exists_place_of_ne_zero (fun _ => (mulVecLin _).isLinear) compiles.unmeasured (x := x) (a := ()) rfl
      ((congrFun ((foldl_op_mulVec ..).trans (mulVec_single_one ..)) z).trans_ne occurs)
  refine (only q).imp (.imp fun p held x z occurs => ?_) fun same x x' z z' occurs occurs' => ?_
  · exact (placed x z occurs).imp fun t ⟨ne, mem⟩ => ⟨ne, held ⟨x, t⟩ z mem⟩
  · obtain ⟨t, -, first⟩ := placed x z occurs
    obtain ⟨t', -, second⟩ := placed x' z' occurs'
    exact same _ _ trivial z first z' second

/-- The value `a ∧ b` is computed, held, and uncomputed. -/
@[expose] noncomputable def conjunction (x : Bool × Bool) : Trial Unit := .knowing (x.1 && x.2) fun _ => .pure ()

/-- The value is not among the bits that may remain. -/
private theorem not_remaining {output p}
    (bit : ∀ x, (x.1 && x.2) = remaining (fun x => [x.1, x.2]) conjunction (fun _ => output) ⟨x, ()⟩ p) :
    False := by
  obtain ⟨_ | ⟨_ | _, path⟩, i⟩ := p
  · exact nomatch bit (true, true)
  · have first := bit (true, false)
    have second := bit (false, true)
    have both := bit (true, true)
    rcases i with _ | _ | i <;> simp [remaining, Trial.both] at first second both
  · exact nomatch (bit (true, true)).trans (bit (false, false)).symm

/-- A circuit that leaves `a ∧ b` on some qubit does not carry out this text. -/
theorem not_carriesOut_of_left {G : Type} [Gates G] [Gates.Matrices G] {C : Common.QuantumCircuit G} {q : ℕ}
    (left : ∀ a b, ∃ z, circuitOperator C.gates z (C.join [a, b] [] 0) ≠ 0 ∧ z.getLsbD q = (a && b)) :
    ¬C.CarriesOut (fun x => [x.1, x.2]) conjunction fun _ _ => [] := fun h => by
  choose z occurs value using left
  obtain ⟨p, held⟩ | same := erased h q
  · exact not_remaining fun x => have ⟨_, _, e⟩ := held x _ (occurs _ _); (value ..).symm.trans e
  · exact nomatch (value true true).symm.trans
      ((same (true, true) (false, false) _ _ (occurs _ _) (occurs _ _)).trans (value false false))

/-- CONSISTENCY of `Template.Yields`. Nor does a template that leaves `a ∧ b` on one of its qubits. -/
theorem not_yields_of_left {G G' : Type} [Gates G] [Gates.Matrices G] [Gates G'] [Gates.Matrices G'] {a o t r q : ℕ}
    {𝒰 : Several a o G} {which : Fin r → ℕ} {l : List (Template.Step t r G')}
    (left : ∀ x : Bool × Bool, ∃ z : BitVec t × (Fin r → BitVec 𝒰.w),
      l.foldl (fun (ψ : _ → ℂ) s => s.matrix (𝒰.circuit (s.register.elim 0 which)) *ᵥ ψ)
        (Pi.single (Common.word t [x.1, x.2], 0) 1) z ≠ 0 ∧ z.1.getLsbD q = (x.1 && x.2)) :
    ¬Template.Yields 𝒰 (Template.hardwareOf G' t 𝒰 which) l (fun x => ![x.1, x.2]) conjunction bitsOf := by
  rintro ⟨final, compiles, -, only⟩
  choose z occurs value using left
  have placed x : z x ∈ final ⟨x, ()⟩ :=
    (exists_place_of_ne_zero (fun _ => (mulVecLin _).isLinear) compiles (a := ()) rfl (occurs x)).choose_spec.2
  obtain ⟨p, held⟩ | same := only q
  · exact not_remaining fun x => (value x).symm.trans (held ⟨x, ()⟩ _ (placed x))
  · exact nomatch (value (true, true)).symm.trans
      ((same _ _ trivial _ (placed _) _ (placed _)).trans (value (false, false)))

variable {Λ ι κ : Type} {bit : Λ → ι → Bool} {gone : Λ → κ → Bool} {lay : Bool × Bool → Λ} {x : Bool × Bool}

/-- The same text as a circuit with the input `a`, `b`. -/
noncomputable abbrev conjunctionOn (x : Bool × Bool) : InputTrial Unit := ⟨_, fun x => [x.1, x.2], conjunction, x, True⟩

/-- CONSISTENCY of `InputTrial.Erased`. A run may not measure and reset `a ∧ b` in the place of uncomputing it. -/
theorem not_erased_of_reset {k} (reset : ∀ x, gone (lay x) k = (x.1 && x.2)) :
    ¬(conjunctionOn x).Erased bit gone fun t => some (lay t.1) := fun erased => by
  obtain ⟨p, held⟩ | same := erased.2 k
  · have value x := (reset x).symm.trans (held ⟨x, ()⟩ _ rfl)
    exact Bool.noConfusion ((value (true, true)).trans (value (false, false)).symm)
  · simpa [reset] using same ⟨(true, true), ()⟩ ⟨(false, false), ()⟩ trivial _ rfl _ rfl

/-- Nor may it leave `a ∧ b` on a qubit. -/
theorem not_erased_of_left {q} (left : ∀ x, bit (lay x) q = (x.1 && x.2)) :
    ¬(conjunctionOn x).Erased bit gone fun t => some (lay t.1) := fun erased => by
  obtain ⟨⟨path, i⟩, held⟩ | same := erased.1 trivial q
  · have value a b := (left (a, b)).symm.trans (held ⟨(a, b), ()⟩ _ rfl)
    have first := value true false
    have second := value false true
    have both := value true true
    obtain _ | ⟨_ | _, path⟩ := path
    · exact nomatch both
    · rcases i with _ | _ | i <;> simp [Trial.both] at first second both
    · exact nomatch both
  · simpa [left] using same ⟨(true, true), ()⟩ ⟨(false, false), ()⟩ trivial _ rfl _ rfl

/-- CONSISTENCY of `PurifiesOn`. Where one unitary form serves all inputs `y`, the conjunction of `y` with the bit `a`
of the register is not among the bits that a stage `only` admits. -/
theorem not_leaves_selected : ¬(unitaries Bool Bool).leaves (fun y => only (fun a _ => y && a) ⊤)
    (fun (s : Σ _ : Bool, Bool) p => p = ([], 0) && s.2) (Sigma.Lex ⊥ fun _ => ⊤) fun s => some (s.1, s.2) := by
  rintro ⟨g, r, stage, admitted, -⟩
  have bits y : g y = fun a _ => y && a := by injection congrFun stage y with _ same; exact same.symm
  obtain ⟨p, held⟩ | same := admitted ([], 0)
  · simpa [bits] using (held ⟨false, true⟩ _ rfl).trans (held ⟨true, true⟩ _ rfl).symm
  · simpa [bits] using same ⟨true, true⟩ ⟨true, false⟩ (.right _ _ trivial) _ rfl _ rfl

/-- CONSISTENCY of `Regev.Size.staying`. Where the qubits of `𝒞°` are back in the state `z`, a bit that may stay is a
bit of `y` or of the code of the registers, or it is constant. -/
theorem only_staying [Means] {s : Regev.Size} {W : Type} (left : W → List Bool × ℕ → Bool) (z : W) :
    Only (Regev.Size.staying left) (fun r : s.Regs => Trial.both (enc r.2.val).bitAt (enc r).bitAt) ⊤
      fun r => some (r, z)
  | (false :: path, i) => .inl ⟨(false :: path, i), by rintro _ _ ⟨⟩; rfl⟩
  | (true :: false :: path, i) => .inl ⟨(true :: path, i), by rintro _ _ ⟨⟩; rfl⟩
  | ([], _) | ([true], _) | (true :: true :: _, _) => .inr (by rintro _ _ - _ ⟨⟩ _ ⟨⟩; rfl)

/-- The Toffoli gate with the two input qubits as controls, `n` times. -/
abbrev toffolis (n : ℕ) : Common.QuantumCircuit := ⟨2, 0, 1, .replicate n (.inl ⟨.ccx, id, fun _ _ => id⟩)⟩

/-- The input and one further bit. -/
private def word (x : Bool × Bool) (c : Bool) : BitVec 3 := .ofFnLE ![x.1, x.2, c]

private theorem word_injective (c : Bool × Bool → Bool) : Function.Injective fun x => word x (c x) := fun _ _ same =>
  Prod.ext (by simpa [word] using congrArg (·[0]) same) (by simpa [word] using congrArg (·[1]) same)

private theorem join_eq (n x) : (toffolis n).join [x.1, x.2] [] 0 = word x false := by
  change (toffolis 0).join [x.1, x.2] [] 0 = _
  revert x
  decide

private theorem toffoli_single (x c) :
    circuitOperator [(⟨.ccx, id, fun _ _ => id⟩ : Placed 3)] *ᵥ Pi.single (word x c) 1 =
    Pi.single (word x (c ^^ (x.1 && x.2))) 1 := by
  have flip : ∀ x c u, let v := pick id (word x c)
      pick id u = (if v[0] ∧ v[1] then v ^^^ 4#3 else v) ↔ u = word x (c ^^ (x.1 && x.2)) := by decide
  ext u
  simp only [circuitOperator, one_mul, mulVec_single_one, col_apply, Placed.operator, onQubits, Gates.Matrices.mat,
    Gate.mat, classicalU, of_apply, Pi.single_apply, ← flip]
  exact ite_eq_left fun i off => (off i rfl).elim

/-- One gate leaves the value behind. -/
theorem not_carriesOut_once : ¬(toffolis 1).CarriesOut (fun x => [x.1, x.2]) conjunction fun _ _ => [] := by
  refine not_carriesOut_of_left (q := 2) fun a b => ⟨word (a, b) (a && b), ?_, by revert a b; decide⟩
  have run := congrFun (toffoli_single (a, b) false) (word (a, b) (a && b))
  rw [mulVec_single_one] at run
  rw [join_eq 1 (a, b)]
  exact run.trans_ne (by simp)

/-- The second gate erases it. -/
theorem carriesOut_twice : (toffolis 2).CarriesOut (fun x => [x.1, x.2]) conjunction fun _ _ => [] := by
  let value (x : Bool × Bool) (u : Unit) : Σ _ : Bool, Unit := ⟨x.1 && x.2, u⟩
  have apart := word_injective fun x => x.1 && x.2
  have compute := Tracks.map (f := value) (a := fun _ => ()) apart fun x => (toffoli_single x false).trans (by simp)
  have hold := Tracks.holds (G := Crypto.Gate) (v := fun _ y => enc y.1) (a := (value · ()))
    (w := fun x => word x (x.1 && x.2)) (p := 2) (m := 1) (by decide)
  have erase := Tracks.unmap (f := value) (a := fun _ => ()) (word_injective fun _ => false)
    (fun _ => Function.injective_of_subsingleton _) fun x => (toffoli_single x (x.1 && x.2)).trans (by simp)
  have spared : (Placed.hardware 3 Crypto.Gate).guards [] (fun y : Σ _ : Bool × Bool, Σ _ : Bool, Unit => enc y.2.1)
      (sole (value · ()) fun x => word x (x.1 && x.2)) := by
    rintro _ ⟨⟩
    refine ⟨2, 1, 1, none, one_pos, fun _ _ => nofun, fun ⟨x, _⟩ _ e => ?_⟩
    obtain ⟨_, placed, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨same, rfl⟩ := Option.ite_some_none_eq_some.1 placed
    obtain rfl : _ = value x () := same
    exact (by decide : ∀ x : Bool × Bool, ∀ i < (enc (x.1 && x.2)).prefixCode.length,
      (decide (i < 1) && (word x (x.1 && x.2)).getLsbD (2 + 1 * i)) = (enc (x.1 && x.2)).prefixCode.getD i false) x
  have block : Tracks [] (fun _ => heldBy fun _ : Bool => Staged.map (id : Unit → Unit)) (value · ()) (value · ())
      _ _ := Compiles.guarded (Tracks.ctl (l := []) (D := fun _ _ => .map id) (.map apart)) spared spared
  have run := compute.seq (hold.seq (block.seq (hold.seq erase)))
  have start : sole (fun _ => ()) (word · false) = fun t : Σ _, Unit => some (word t.1 false) :=
    funext fun _ => ite_eq_left rfl
  rw [Tracks, start] at run
  have quiet x : (conjunction x).circuit.Quiet := ⟨trivial, trivial, fun _ => trivial, trivial, trivial⟩
  refine ⟨⟨fun g mem q ⟨j, changed, hit⟩ => ?_, by simp⟩, fun _ => le_rfl, fun t => some (word t.1 false),
    by simpa only [join_eq] using! run.measuring quiet, ?_, fun i => ?_⟩
  · cases List.eq_of_mem_replicate mem
    exact hit ▸ not_lt.1 (of_decide_eq_false changed)
  · rintro x t _ ⟨⟩
    exact ⟨[], 0, List.prefix_rfl, le_rfl, (join_eq ..).symm⟩
  · refine .inl ⟨([false], i), ?_⟩
    rintro ⟨x, _⟩ _ ⟨⟩
    rcases i with _ | _ | _ | i <;> simp [word, remaining, Trial.both]

end QL.Consistency
