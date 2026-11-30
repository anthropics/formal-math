/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Party.Wires
public import QL.Circuit.Typed.Time
import QL.Run.Party.Texts.Unfold
import QL.Circuit.Compile.Basic
public import QL.Close.Party.Next
import QL.Data.Basic.Prefix

/-! # Circuits that carry out texts

The compiler is given a program that returns the records of a text together with the output; the wires of the records
are then removed from the list of the outputs. The records stay where they are when circuits are put together. -/

public section

namespace QL

open Circuit Cryptography

namespace BoolCircuit

variable {ι ι' : Type} {C : BoolCircuit} {ok : ι → Prop} {x y : ι → BitSequence} {r : ι → List BinaryTree}

namespace Records

/-- The first `L` outputs become inner wires. -/
theorem right {L : ℕ} (h : ∀ i, ok i → bitsOf (r i) <+: (C.eval (x i)).take L) : (C.right L).Records ok x r :=
  ⟨C.outputs.take L, fun i hi => (h i hi).trans (List.map_take .. ▸ List.prefix_rfl)⟩

theorem comp {ok' : ι' → Prop} (h : C.Records ok x r) (φ : ι' → ι) (hφ : ∀ j, ok' j → ok (φ j)) :
    C.Records ok' (fun j => x (φ j)) fun j => r (φ j) := h.imp fun _ h j hj => h _ (hφ j hj)

theorem congr {ok' : ι → Prop} {r' : ι → List BinaryTree} (h : C.Records ok x r)
    (e : ∀ i, ok' i → ok i ∧ x i = y i ∧ r i = r' i) : C.Records ok' y r' :=
  h.imp fun _ h i hi => have ⟨a, b, c⟩ := e i hi; b ▸ c ▸ h i a

end Records

/-- CONSISTENCY. Inputs on which the texts record different values are different. -/
theorem Records.eq_of_input_eq (h : C.Records ok x r) {i j} (hi : ok i) (hj : ok j) (e : x i = x j) :
    enc (r i) = enc (r j) :=
  have ⟨_, h⟩ := h; BinaryTree.eq_of_prefixCode_prefix (h i hi) (e ▸ h j hj)

end BoolCircuit

/-! ## The compiler -/

variable {Γ : Ctx} {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]

/-- One run of the text gives the records, and the value from which the output is computed. -/
theorem EffI.poly_shown {t : ∀ i, Text silent (α i)} {ex} {out : ∀ i, α i → β i} (h : EffT Γ ex (fun _ => ⊤) t)
    (certain : ∀ i, (t i).Certain) (hout : Poly (Γ.ext α fun i a => a = (t i).value) fun p => out p.1 p.2.1) :
    Poly Γ fun i => (((t i).upTo []).1, out i (t i).value) :=
  have run := h.poly_records certain
  run.fst.mk (hout.feed .refl run.snd fun _ => rfl)

/-- An efficient algorithm without calls unfolds. -/
theorem Brisk.unfolds_silent [∀ i, Nonempty (α i)] {t : ∀ i, Alg silent (α i)} (h : Brisk Γ (fun _ => ⊤) t) (i) :
    (t i).Unfolds ⊤ ((t i).unfold ⊤) := Alg.unfolds_unfold nofun (h.events_ne_top i)

/-- One run of the algorithm gives the records, and the value `y i` from which the output is computed. -/
theorem Brisk.poly_shown [∀ i, Nonempty (α i)] {t : ∀ i, Alg silent (α i)} {y : ∀ i, α i} {out : ∀ i, α i → β i}
    (h : Brisk Γ (fun _ => ⊤) t) (sure : ∀ i, (t i).Sure ⊤ (· = y i))
    (hout : Poly (Γ.ext α fun i a => a = y i) fun p => out p.1 p.2.1) :
    Poly Γ fun i => ((((t i).unfold ⊤).upTo []).1, out i (y i)) := by
  obtain rfl : y = fun i => ((t i).unfold ⊤).value :=
    funext fun i => (Alg.always_unfold (h.events_ne_top i) (sure i)).value.symm
  exact (h.unfold (ex := exact) fun _ => nofun).poly_shown (fun i => (h.unfolds_silent i).certain) hout

/-- The records of the unrolled algorithms are on wires. -/
theorem BoolCircuit.Records.runsAlg {ι α : Type} [Nonempty α] {C : BoolCircuit} {ok : ι → Prop} {x : ι → BitSequence}
    {t : ι → Alg silent α} (h : C.Records ok x fun i => (((t i).unfold ⊤).upTo []).1)
    (unfolds : ∀ i, ok i → (t i).Unfolds ⊤ ((t i).unfold ⊤)) : C.RunsAlg ok x t :=
  ⟨_, unfolds, fun i hi => (unfolds i hi).certain, h⟩

variable {P : ∀ i, α i → Prop} {n m L : Γ.ι → ℕ} {s f : ∀ i, α i → BitSequence} {r : ∀ i, α i → List BinaryTree}

/-- The word of the records, then the output. -/
private def shown (L : ℕ) (r : List BinaryTree) (y : BitSequence) : BitSequence := (bitsOf r).takeD L false ++ y

private theorem poly_shown (hL : PolyU Γ L) (h : Poly (Γ.ext α P) fun p => (r p.1 p.2.1, f p.1 p.2.1)) :
    Poly (Γ.ext α P) fun p => shown (L p.1) (r p.1 p.2.1) (f p.1 p.2.1) :=
  (Poly.list_takeD hL.weaken h.fst.val_prefixCode (.const _)).list_append h.snd

private theorem exists_room (hn : PBd Γ n) (hs : ∀ i a, enc a = enc (s i a))
    (h : Poly (Γ.ext α P) fun p => (r p.1 p.2.1, f p.1 p.2.1)) (len : ∀ i a, P i a → (s i a).length = n i) :
    Γ.Bdd fun i L => ∀ a, P i a → (bitsOf (r i a)).length ≤ L := by
  obtain ⟨B, hB, le⟩ := h.fst.leafCount.of_ext (.of_le (((PBd.const 2).mul hn).add (.const 1)) fun i a ha => by
    rw [QL.leafCount, hs, ← len i a ha]
    exact leafCount_bits_le _)
  refine ⟨_, (PBd.const 2).mul hB, fun i a ha => ?_⟩
  have : leafCount (r i a) ≤ B i := le i a ha
  have := length_bitsOf (r i a)
  omega

omit [∀ i, Enc (α i)] in
private theorem hide {i} {C : BoolCircuit} (has : C.Has (n i) (L i + m i))
    (room : ∀ a, P i a → (bitsOf (r i a)).length ≤ L i)
    (eval : ∀ a, P i a → C.eval (s i a) = shown (L i) (r i a) (f i a)) :
    (C.right (L i)).Has (n i) (m i) ∧ (∀ a, P i a → (C.right (L i)).eval (s i a) = f i a) ∧
      (C.right (L i)).Records (P i) (s i) (r i) := by
  refine ⟨⟨⟨has.wellFormed.gates, fun w hw => has.wellFormed.outs w (List.mem_of_mem_drop hw)⟩, has.inputs,
    by simp [BoolCircuit.right, has.outs]⟩, fun a ha => ?_, .right fun a ha => ?_⟩
  · rw [BoolCircuit.eval_right, eval a ha, shown, List.drop_left' (List.takeD_length ..)]
  · rw [eval a ha, shown, List.take_left' (List.takeD_length ..), List.takeD_of_length_le (room a ha)]
    exact List.prefix_append ..

/-- THE COMPILER, with records: one program computes the records `r i a` and the output `f i a` from `a`, which is
written as the string `s i a`. -/
theorem Poly.exists_recording (inp : Poly Γ Γ.inp) (sz : Γ.Unary) (hn : PolyU Γ n) (hm : PolyU Γ m)
    (hs : ∀ i a, enc a = enc (s i a)) (h : Poly (Γ.ext α P) fun p => (r p.1 p.2.1, f p.1 p.2.1))
    (len : ∀ i a, P i a → (s i a).length = n i ∧ (f i a).length = m i) :
    ∃ C : Γ.ι → BoolCircuit, Poly Γ C ∧ ∀ i, (C i).Has (n i) (m i) ∧ (C i).IsNand ∧
      (∀ a, P i a → (C i).eval (s i a) = f i a) ∧ (C i).Records (P i) (s i) (r i) := by
  obtain ⟨B, hB, room⟩ := exists_room hn.bd hs h fun i a ha => (len i a ha).1
  obtain ⟨L, hL, le⟩ := sz _ hB
  obtain ⟨C, hC, spec⟩ := Poly.exists_circuit_on (f := fun i a => shown (L i) (r i a) (f i a)) inp sz hn
    (hL.un_add hm) hs (poly_shown hL h) fun i a ha => ⟨(len i a ha).1, by simp [shown, (len i a ha).2]⟩
  refine ⟨fun i => (C i).right (L i), BoolCircuit.right.poly hC hL.toPoly, fun i => ?_⟩
  obtain ⟨has, eval, records⟩ := hide (spec i).1 (fun a ha => (room i a ha).trans (le i)) (spec i).2.2
  exact ⟨has, (spec i).2.1, eval, records⟩

end QL
