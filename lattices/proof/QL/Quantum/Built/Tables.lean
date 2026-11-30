/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.GateSets.Extend
public import QL.Quantum.Texts.Gates.Kit
public import QL.Quantum.Texts.Calls.Typed
import QL.Quantum.Built.Universal.Unitary

/-! # Every function is computed by a circuit

The circuit looks the value up in a table. It shows that hypotheses on given circuits can be met. -/

public section

namespace QL

open Common

/-- Every function on strings of a fixed length is computed by a unitary circuit over `G`. -/
class Gates.Tabular (G : Type) [Gates G] [Gates.Matrices G] : Prop where
  exists_law {a o : ℕ} (f : (Fin a → Bool) → Fin o → Bool) : ∃ w steps, let C : QuantumCircuit G := ⟨a, o, w, steps⟩
    C.WellFormed ∧ C.Unitary ∧ ∀ x, C.law x = .pure (f x)

variable {G G' : Type} [Gates G] [Gates.Matrices G]

private theorem tabular_of_hosts [Gates.Lawful G] [Spelling G] (E : HEnv) [Spelling.Sound G E] [HMode] [Phase]
    [HSlot.Listed] [Hosts G] (allow : HMode.allow) : Gates.Tabular G := ⟨fun {a o} f => by
  let C : QuantumCircuit G := ⟨0, 0, 0, []⟩
  have hC : C.WellFormed := ⟨nofun, .nil⟩
  obtain ⟨T, -, -, units⟩ :=
    HFast.exists_bits (Γ := .given fun _ : Unit => ()) (a' := fun _ => a) (o' := fun _ => o)
    (.of Poly.given.un_leafCount .sz) (.const (UnaryNumber.mk a)) (t := fun x => .pure (f x.2.1))
    ((HFast.pure ((Poly.const f).app .var)).mono (.const 1) (fun _ => Nat.zero_le _) fun _ => le_rfl)
      (.const (UnaryNumber.mk o))
    allow
  obtain ⟨wf, law⟩ := units ()
  exact ⟨_, ((T ()).circuit C).steps, HUnit.WF.circuit (C := C) wf hC, HUnit.unitary_circuit, fun x =>
    (PMF.map_id _).symm.trans ((HUnit.law_circuit (C := C) (E := E) wf hC x).trans ((law _ x).unique (.pure _)))⟩⟩

instance : Gates.Tabular Crypto.Gate := tabular_of_hosts .trivial trivial

instance Gates.Kitted.tabular [Gates.Lawful G] [Enc G] [Gates.Kitted G] : Gates.Tabular G := by
  obtain ⟨_, _⟩ := Gates.Kitted.exists_letters (G := G)
  let _ := HMode.all.gates G
  let _ := Phase.none
  exact tabular_of_hosts (Letters.env G) trivial

theorem Gates.Inclusion.tabular [Gates G'] [Gates.Matrices G'] [Gates.Tabular G] (ι : Gates.Inclusion G G') :
    Gates.Tabular G' := ⟨fun {a o} f =>
  have ⟨w, steps, wf, unitary, law⟩ := Gates.Tabular.exists_law (G := G) f
  ⟨w, (QuantumCircuit.over ι ⟨a, o, w, steps⟩).steps, (QuantumCircuit.wf_over ..).2 wf,
    List.forall_mem_map.2 fun s hs => (Sum.isLeft_map ..).trans (unitary s hs),
    fun x => (congrFun (QuantumCircuit.law_over ι ⟨a, o, w, steps⟩) x).trans (law x)⟩⟩

instance : Gates.Tabular GateSet.machine.Gate := GateSet.toMachine.tabular

namespace Common.QuantumCircuit

variable (G) [Gates.Tabular G] {I O : Type} [Enc I] [Enc.Injective I]

/-- An object that fits into the input register is read back from it. -/
theorem exists_read (I : Type) [Enc I] [Enc.Injective I] (a : ℕ) : ∃ read : (Fin a → Bool) → Option I,
    ∀ x, (bitsOf x).length ≤ a → read (padTo a (bitsOf x)) = some x := by
  have parse (x : {x : I // (bitsOf x).length ≤ a}) : BinaryTree.parse (.ofFn (padTo a (bitsOf x.1))) = enc x.1 := by
    rw [ofFn_padTo x.2, bitsOf_eq, BinaryTree.parse_prefixCode_append]
  have inj : Function.Injective fun x : {x : I // (bitsOf x).length ≤ a} => padTo a (bitsOf x.1) := fun x y e =>
    Subtype.ext (Enc.Injective.inj (by rw [← parse x, ← parse y, show padTo a _ = padTo a _ from e]))
  exact ⟨fun b => (Function.partialInv _ b).map Subtype.val,
    fun x hx => congrArg _ (Function.partialInv_left inj ⟨x, hx⟩)⟩

/-- Every function on the objects of bounded size is computed by a circuit. -/
theorem exists_orc_upTo [Enc O] [Enc.Injective O] (a : ℕ) (f : I → Option O) :
    ∃ C : QuantumCircuit G, C.WellFormed ∧ C.Unitary ∧
    ∀ x, (bitsOf x).length ≤ a → (C.solver : RandomFunction I fun _ => O) x = .pure (f x) := by
  obtain ⟨read, reads⟩ := exists_read I a
  obtain ⟨o, fit⟩ := Finite.exists_le fun b => 2 * (((read b).bind f).map leafCount).getD 0
  obtain ⟨w, steps, wf, unitary, law⟩ := Gates.Tabular.exists_law (G := G) fun b => writeOut o ((read b).bind f)
  refine ⟨_, wf, unitary, fun x hx => (ite_eq_left hx).trans ?_⟩
  have short := fit (padTo a (bitsOf x))
  rw [law, PMF.pure_map]
  change PMF.pure (reading (.ofFn (writeOut o ((read (padTo a (bitsOf x))).bind f)))) = _
  rw [reads x hx, Option.bind_some] at short ⊢
  rw [reading_writeOut fun z hz => by simpa [Option.mem_def.1 hz] using short]

/-- A table of solutions solves a problem on the instances of bounded size. -/
theorem exists_wins_upTo [Enc O] [Enc.Injective O] {A : Search I fun _ => O} (h : A.Total) (a : ℕ) :
    ∃ C : QuantumCircuit G,
    C.WellFormed ∧ C.Unitary ∧ ∀ x, A.IsInstance x → (bitsOf x).length ≤ a →
      A.wins x ((C.solver : RandomFunction I fun _ => O) x) = 1 := by
  classical
  obtain ⟨C, wf, unitary, law⟩ :=
    exists_orc_upTo G a fun x => if hx : A.IsInstance x then some (h x hx).choose else none
  exact ⟨C, wf, unitary, fun x hx fits => by simp [law x fits, Search.wins, PMF.prob, hx, (h x hx).choose_spec]⟩

/-- Every test on the objects of bounded size is carried out by a circuit. -/
theorem exists_test_upTo (a : ℕ) (f : I → Bool) :
    ∃ C : QuantumCircuit G, C.WellFormed ∧ ∀ x, (bitsOf x).length ≤ a → C.decider x = .pure (some (f x)) := by
  obtain ⟨read, reads⟩ := exists_read I a
  obtain ⟨w, steps, wf, -, law⟩ := Gates.Tabular.exists_law (G := G) (o := 1) fun b _ => (read b).any f
  refine ⟨_, wf, fun x hx => (ite_eq_left hx).trans ?_⟩
  rw [law, PMF.pure_map]
  exact congrArg (fun y => PMF.pure (some (y.any f))) (reads x hx)

variable [Finite I]

/-- Every function on a finite set of queries is computed by a circuit. -/
theorem exists_orc [Enc O] [Enc.Injective O] (f : I → O) :
    ∃ C : QuantumCircuit G,
      C.WellFormed ∧ (C.solver : RandomFunction I fun _ => O) = fun x => .pure (some (f x)) :=
  have ⟨a, fit⟩ := Finite.exists_le fun x : I => (bitsOf x).length
  have ⟨C, wf, _, law⟩ := exists_orc_upTo G a fun x => some (f x)
  ⟨C, wf, funext fun x => law x (fit x)⟩

/-- The same for tests. -/
theorem exists_test (f : I → Bool) :
    ∃ C : QuantumCircuit G, C.WellFormed ∧ C.decider = fun x => .pure (some (f x)) :=
  have ⟨a, fit⟩ := Finite.exists_le fun x : I => (bitsOf x).length
  have ⟨C, wf, law⟩ := exists_test_upTo G a f
  ⟨C, wf, funext fun x => law x (fit x)⟩

end Common.QuantumCircuit

end QL
