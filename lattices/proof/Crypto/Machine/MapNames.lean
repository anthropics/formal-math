/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import Crypto.Machine.Runs
import Crypto.Words.Memory
public import Crypto.Machine.Certificates

/-! # Renaming the oracles of a program renames the calls of its computation -/

namespace Crypto

open ITree Crypto.Comp

variable {Ω Ξ Ω' Ξ' : Type} (f : Ω → Ω') (g : Ξ → Ξ')

mutual
/-- A name is renamed; a hosted text keeps its names, its bindings are renamed. -/
@[expose] public def Callee.mapNames : Callee Ω Ξ → Callee Ω' Ξ'
  | .name o => .name (f o)
  | .text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) wid emb A h hq fr =>
      .text wid emb A (fun o => (h o).mapNames f) (fun o => (hq o).mapNames g) fr
/-- The code is renamed, and the name along `n`. -/
@[expose] public def Binding.mapNames {N N' : Type} (n : N → N') : Binding Ω Ξ N → Binding Ω' Ξ' N'
  | .code P => .code P.mapNames
  | .same o => .same (n o)
/-- The names that it calls are renamed. -/
@[expose] public def Instr.mapNames : Instr Ω Ξ → Instr Ω' Ξ'
  | .atom a => .atom a
  | .aje a b t => .aje a b t
  | .call c a => .call c.mapNames a
  | .qgate u rs => .qgate u rs
  | .measure d a => .measure d a
  | .qcall x a => .qcall (g x) a
  | .jmp t => .jmp t
  | .jz c t => .jz c t
/-- The program that calls `f o` for `o` and `g x` for `x`. -/
@[expose] public protected def Prog.mapNames : Prog Ω Ξ → Prog Ω' Ξ'
  | .nil => .nil
  | .cons i P => .cons i.mapNames P.mapNames
end

namespace Prog

mutual
public theorem length_mapNames : (P : Prog Ω Ξ) → (P.mapNames f g).length = P.length
  | .nil => rfl
  | .cons (.call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) _ _ _ h hq _) _) P => by
    simp only [Prog.mapNames, Instr.mapNames, Callee.mapNames, length, length_mapNames P,
      fun o => bindingLength_mapNames f (h o), fun o => bindingLength_mapNames g (hq o)]
  | .cons (.call (.name _) _) P | .cons (.atom _) P | .cons (.aje ..) P | .cons (.qgate ..) P | .cons (.measure ..) P
  | .cons (.qcall ..) P | .cons (.jmp _) P | .cons (.jz ..) P => by
    simp only [Prog.mapNames, Instr.mapNames, Callee.mapNames, length, length_mapNames P]
theorem bindingLength_mapNames {N N' : Type} (n : N → N') :
    (b : Binding Ω Ξ N) → bindingLength (b.mapNames f g n) = bindingLength b
  | .code P => by simp only [Binding.mapNames, bindingLength_code, length_mapNames P]
  | .same _ => by simp only [Binding.mapNames, bindingLength_same]
end

mutual
public theorem classical_mapNames : (P : Prog Ω Ξ) → ((P.mapNames f g).Classical ↔ P.Classical)
  | .nil => .rfl
  | .cons (.call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) _ _ _ h _ _) _) P => by
    simp only [Prog.mapNames, Instr.mapNames, Callee.mapNames, classical_text, classical_mapNames P,
      fun o => bindingClassical_mapNames f (h o)]
  | .cons (.qgate ..) _ | .cons (.measure ..) _ | .cons (.qcall ..) _ => .rfl
  | .cons (.atom _) P | .cons (.aje ..) P | .cons (.call (.name _) _) P | .cons (.jmp _) P | .cons (.jz ..) P =>
    classical_mapNames P
theorem bindingClassical_mapNames {N N' : Type} (n : N → N') :
    (b : Binding Ω Ξ N) → ((b.mapNames f g n).Classical ↔ b.Classical)
  | .code P => by simp only [Binding.mapNames, classical_code, classical_mapNames P]
  | .same _ => iff_of_true classical_same classical_same
end

mutual
public protected theorem mapNames_id {Ω Ξ : Type} : (P : Prog Ω Ξ) → P.mapNames id id = P
  | .nil => rfl
  | .cons (.call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) _ _ _ h hq _) _) P => by
    simp only [Prog.mapNames, Instr.mapNames, Callee.mapNames, Prog.mapNames_id P, fun o => bindingMapNames_id (h o),
      fun o => bindingMapNames_id (hq o)]
  | .cons (.call (.name _) _) P | .cons (.atom _) P | .cons (.aje ..) P | .cons (.qgate ..) P | .cons (.measure ..) P
  | .cons (.qcall ..) P | .cons (.jmp _) P | .cons (.jz ..) P => congrArg (cons _) (Prog.mapNames_id P)
theorem bindingMapNames_id {Ω Ξ N : Type} : (b : Binding Ω Ξ N) → b.mapNames id id id = b
  | .code P => congrArg Binding.code (Prog.mapNames_id P)
  | .same _ => rfl
end

public theorem at?_mapNames : (P : Prog Ω Ξ) → (j : ℕ) → (P.mapNames f g).at? j = (P.at? j).map (Instr.mapNames f g)
  | .nil, _ | .cons .., 0 => rfl
  | .cons _ P, j + 1 => at?_mapNames P j

/-! ## The run of the renamed program keeps step with that of the program -/

section Lockstep

variable {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'} (φ : Θ.Hom Θ')

mutual
/-- The text is renamed, and the new names import what the old ones did, the oracles being renamed by `φ`. -/
public inductive Act.Renamed (φ : Θ.Hom Θ') : Act Ω Ξ → Act Ω' Ξ' → Prop where
  | mk {N M N' M' : Type} {f : N → N'} {g : M → M'} {P : Prog N M} {pc win w store names qnames names' qnames'} :
      (∀ o, Import.Renamed φ φ.call (names o) (names' (f o))) →
      (∀ o, Import.Renamed φ φ.qcall (qnames o) (qnames' (g o))) →
      Act.Renamed φ ⟨P, pc, win, w, store, names, qnames⟩ ⟨P.mapNames f g, pc, win, w, store, names', qnames'⟩
/-- The oracle is renamed by `s`, or the code is renamed. -/
public inductive Import.Renamed (φ : Θ.Hom Θ') : {N N' : Type} → (N → N') → Import Ω Ξ N → Import Ω' Ξ' N' → Prop where
  | oracle {N N' : Type} {s : N → N'} {o : N} : Import.Renamed φ s (.oracle o) (.oracle (s o))
  | code {N N' : Type} {s : N → N'} {h h'} {buf m n : ℕ} : Act.Renamed φ h h' →
      Import.Renamed φ s (.code h buf m n) (.code h' buf m n)
end

section
variable {φ} {N M N' M' : Type} {f : N → N'} {g : M → M'} {P : Prog N M}

/-- A binding of a renamed activation imports what the old one did. -/
theorem Import.Renamed.link {pc win w store names qnames names' qnames'}
    (first : ∀ o, Import.Renamed φ φ.call (names o) (names' (f o)))
    (second : ∀ o, Import.Renamed φ φ.qcall (qnames o) (qnames' (g o)))
    {L L' L₀ L₁ : Type} {s : L → L'} {s₀ : L₀ → L₁} {mine mine'}
    (own : ∀ o, Import.Renamed φ s₀ (mine o) (mine' (s o))) (b : Binding N M L) (buf m n) :
    Import.Renamed φ s₀ (Act.link ⟨P, pc, win, w, store, names, qnames⟩ mine buf m n b)
      (Act.link ⟨P.mapNames f g, pc, win, w, store, names', qnames'⟩ mine' buf m n (b.mapNames f g s)) := by
  cases b
  exacts [.code (.mk first second), own _]

/-- A guest keeps its text; what its names import is renamed. -/
theorem Act.Renamed.guest {win k n ns qs ns' qs'} (a : ∀ o, Import.Renamed φ φ.call (ns o) (ns' o))
    (b : ∀ o, Import.Renamed φ φ.qcall (qs o) (qs' o)) :
    Act.Renamed φ ⟨P, 0, win, k, n, ns, qs⟩ ⟨P, 0, win, k, n, ns', qs'⟩ := by
  simpa only [Prog.mapNames_id] using Act.Renamed.mk (f := id) (g := id) (P := P) a b

end

/-- The same call by a renamed caller. -/
public inductive StackFrame.Renamed : StackFrame Ω Ξ → StackFrame Ω' Ξ' → Prop where
  | mk {a a' dst bits s k m} : a.Renamed φ a' → Renamed ⟨a, dst, bits, s, k, m⟩ ⟨a', dst, bits, s, k, m⟩

/-- Renamed activations, the same stores. -/
public inductive Control.Renamed : Control Ω Ξ Unit → Control Ω' Ξ' Unit → Prop where
  | mk {a a' stack stack' stores} : a.Renamed φ a' → List.Forall₂ (StackFrame.Renamed φ) stack stack' →
      Renamed ⟨a, stack, stores, ()⟩ ⟨a', stack', stores, ()⟩

namespace Control.Renamed

public theorem root (P : Prog Ω Ξ) (pc w : ℕ) (C : Store) :
    (root P pc id w C).Renamed φ (root (P.mapNames φ.call φ.qcall) pc id w C) :=
  .mk (.mk (fun _ => .oracle) fun _ => .oracle) .nil

variable {φ} {c : Control Ω Ξ Unit} {c' : Control Ω' Ξ' Unit} (r : c.Renamed φ c')
include r

public theorem C_eq : c'.C = c.C := by obtain ⟨⟨⟩⟩ := r; rfl

theorem held_eq : c'.qubits = c.qubits ∧ c'.fp = c.fp := by
  obtain @⟨_, _, stack, stack', _, -, below⟩ := r
  suffices (stack'.map (·.qubits)).sum = (stack.map (·.qubits)).sum ∧
      (stack'.map fun p => p.qubits + p.record).sum = (stack.map fun p => p.qubits + p.record).sum from
    ⟨this.1, congrArg _ this.2⟩
  induction below with
  | nil => exact ⟨rfl, rfl⟩
  | cons first _ ih => cases first; simp only [List.map_cons, List.sum_cons, ih, and_self]

public theorem fp_eq : c'.fp = c.fp := r.held_eq.2

public theorem final : c'.Final ↔ c.Final := by
  obtain ⟨⟨⟩, below⟩ := r
  exact and_congr (by cases below <;> simp) (by simp [← at?_eq_none_iff, at?_mapNames])

/-- The transitions have the same effects up to `φ` and take the same steps. -/
public theorem next (base : ℕ) :
    Rel (fun x x' => x.1.Renamed φ x'.1 ∧ x.2 = x'.2) (mapNames φ (c.next Θ base)) (c'.next Θ' base) := by
  have branch {R p} [Decidable p] {s t : Transition Θ} {s' t' : Transition Θ'} (yes : Rel R (mapNames φ s) s')
      (no : Rel R (mapNames φ t) t') : Rel R (mapNames φ (if p then s else t)) (if p then s' else t') := by
    split <;> assumption
  unfold Control.next
  rw [r.held_eq.1]
  generalize base + c.qubits = top
  obtain ⟨@⟨_, _, _, _, f, g, P, pc, win, w, store, names, qnames, names', qnames', first, second⟩, below⟩ := r
  have act (pc) : Act.Renamed φ ⟨P, pc, win, w, store, names, qnames⟩ ⟨_, pc, win, w, store, names', qnames'⟩ :=
    .mk first second
  simp only [at?_mapNames]
  rcases P.at? pc with _ | _ | _ | ⟨o | _, _⟩ | _ | _ | ⟨o, _⟩ | _ | _ <;>
    simp only [Option.map, Instr.mapNames, Callee.mapNames, nextInstr]
  case none =>
    cases below with
    | nil => exact .done ⟨.mk (act _) .nil, rfl⟩
    | cons caller rest =>
      obtain ⟨⟨first', second'⟩⟩ := caller
      simp only [nextRet, mapNames_map, mapNames_free]
      exact rel_map_left.2 (rel_map_right.2 (.refl (fun _ => ⟨.mk (.mk first' second') rest, rfl⟩) _))
  case atom | aje | jmp | jz => exact .done ⟨.mk (act _) below, rfl⟩
  case qgate | measure => exact branch (.ask fun _ => .done ⟨.mk (act _) below, rfl⟩) (.done ⟨.mk (act _) below, rfl⟩)
  case name =>
    have entry := first o
    generalize names o = e, names' (f o) = e' at entry
    cases entry with
    | oracle =>
      simp only [nextCall, mapNames, cast_readBits, Store.answered, toWords_cast, QSig.callSteps, φ.inW_eq, φ.outW_eq,
        Control.C]
      exact .ask fun _ => .done ⟨.mk (act _) below, rfl⟩
    | code server => cases server; exact .done ⟨.mk (.mk ‹_› ‹_›) (.cons (.mk (act _)) below), rfl⟩
  case qcall =>
    have entry := second o
    generalize qnames o = e, qnames' (g o) = e' at entry
    cases entry with
    | oracle =>
      simp only [nextQCall, ← φ.block_eq, QSig.callSteps, ← φ.a_eq, ← φ.b_eq]
      refine branch ?_ ?_ <;> exact .ask fun _ => .done ⟨.mk (act _) below, rfl⟩
    | code server =>
      cases server
      refine .done ⟨?_, rfl⟩
      split_ifs with fits fits' fits'
      exacts [.mk (.mk ‹_› ‹_›) (.cons (.mk (act _)) below), (fits' fits).elim, (fits fits').elim, .mk (act _) below]
  case text h hq =>
    rw [mapNames_map, mapNames_alloc]
    exact rel_map_left.2 (rel_map_right.2 (.refl (fun _ => ⟨.mk (.guest (fun o => .link first second first (h o) ..)
      fun o => .link first second second (hq o) ..) (.cons (.mk (act _)) below), rfl⟩) _))

public theorem tree (base fuel : ℕ) : c'.tree Θ' base fuel = mapNames φ (c.tree Θ base fuel) := by
  induction fuel generalizing c c' with
  | zero => simp only [Control.tree, r.final, r.C_eq, r.fp_eq]; split <;> rfl
  | succ fuel ih =>
    simp only [Control.tree, r.final, r.C_eq, r.fp_eq]
    split
    · rfl
    · rw [mapNames_bind]
      exact (rel_eq.1 ((r.next base).bind fun x x' h => rel_eq.2 (by rw [mapNames_map, ih h.1, h.2]))).symm

end Control.Renamed

public theorem tree_mapNames (P : Prog Ω Ξ) (w pc : ℕ) (C : Store) (fuel : ℕ) :
    (P.mapNames φ.call φ.qcall).tree Θ' w pc C fuel = mapNames φ (P.tree Θ w pc C fuel) :=
  (Control.Renamed.root φ P pc w C).tree w fuel

end Lockstep

/-- A run among more names. -/
public theorem Runs.mapNames {α : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'} (φ : Θ.Hom Θ') {P : Prog Ω Ξ} {w pc C}
    {t : Comp Θ α} {R} (h : P.Runs Θ w pc C t R) :
    (P.mapNames φ.call φ.qcall).Runs Θ' w pc C (mapNames φ t) R :=
  have ⟨total, f, h⟩ := runs_iff.1 h
  runs_iff.2 ⟨(all_mapNames.2 total).total, f, tree_mapNames φ .. ▸ h.mapNames φ⟩

/-! ## Certificates among more names -/

variable {ar : Arity Ω Ξ} {ar' : Arity Ω' Ξ'} (φ : ar.qsig.Hom ar'.qsig) {P : Prog Ω Ξ} {ps : List ℕ} {w T : ℕ}
  {Inp : List Word → Prop}

section Price
variable (price : ∀ o, ar'.prices (o.map φ.call φ.qcall) = ar.prices o)
include price

public theorem timed_mapNames (l : List Word) (m : ℕ) :
    (P.mapNames φ.call φ.qcall).timed ar' ps w T l m = mapNames φ (P.timed ar ps w T l m) := by
  rw [timed, cutAt, tree_mapNames φ, weigh_mapNames price, timed, cutAt, mapNames_bind, length_mapNames]
  exact congrArg _ (funext fun _ => by split <;> rfl)

public theorem within_mapNames [DecidableEq Ω] [DecidableEq Ξ] [DecidableEq Ω'] [DecidableEq Ξ'] :
    (P.mapNames φ.call φ.qcall).Within ar' ps w T Inp ↔ P.Within ar ps w T Inp := by
  simp only [within_iff_total, timed_mapNames φ price, Total, all_mapNames]

end Price

public theorem spaceWithin_mapNames [DecidableEq Ω] [DecidableEq Ξ] [DecidableEq Ω'] [DecidableEq Ξ']
    (h : P.SpaceWithin ar ps w T Inp) : (P.mapNames φ.call φ.qcall).SpaceWithin ar' ps w T Inp :=
  spaceWithin_iff.2 fun l hl fuel _ _ p =>
    have ⟨_, p, _⟩ := path_of_mapNames (tree_mapNames φ P .. ▸ p)
    (length_mapNames φ.call φ.qcall P).symm ▸ spaceWithin_iff.1 h l hl fuel _ _ p

end Prog

end Crypto
