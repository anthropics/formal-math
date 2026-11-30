/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Runs.Partial
import Crypto.Machine.Paths
public import QL.Prob.Pmf.Monad

/-! # A text that stands inside another one

`Placed Q P φ ψ`: the instruction number `j` of `Q` stands at the position `φ j` of `P`, the targets of its jumps being
moved by `φ`. The run of `P` from `φ j` is the run of `Q` from `j`, until `Q` halts. -/

public section

open scoped ENNReal

namespace Crypto

open ITree Crypto.Comp

variable {Ω Ξ : Type}

/-- The targets of jumps are moved by `φ`. -/
@[expose] def Instr.retarget (φ : ℕ → ℕ) : Instr Ω Ξ → Instr Ω Ξ
  | .aje a b t => .aje a b (φ t)
  | .jmp t => .jmp (φ t)
  | .jz c t => .jz c (φ t)
  | i => i

namespace Prog

/-- `Q` stands in `P`; a call that is made at `j` returns to `ψ j + 1`. -/
structure Placed (Q P : Prog Ω Ξ) (φ ψ : ℕ → ℕ) : Prop where
  instr : ∀ j i, Q.at? j = some i → P.at? (φ j) = some (i.retarget φ) ∧ ψ j = φ j
  next : ∀ j, φ (j + 1) = ψ j + 1

theorem Placed.refl (Q : Prog Ω Ξ) : Placed Q Q id id :=
  ⟨fun _ i h => ⟨h.trans (by cases i <;> rfl), rfl⟩, fun _ => rfl⟩

variable (P : Prog Ω Ξ) (w : ℕ) (φ ψ : ℕ → ℕ)

/-- The last caller, which is the main activation, gets the text `P` and the first `w` qubits. -/
private def StackFrame.relocate (p : StackFrame Ω Ξ) : List (StackFrame Ω Ξ) → List (StackFrame Ω Ξ)
  | [] => [{ p with caller := .root P (ψ p.caller.pc) id w }]
  | q :: st => p :: q.relocate st

private def Control.relocate : Control Ω Ξ Unit → Control Ω Ξ Unit
  | ⟨a, [], S, _⟩ => ⟨.root P (φ a.pc) id w, [], S, ()⟩
  | ⟨a, p :: st, S, _⟩ => ⟨a, p.relocate P w ψ st, S, ()⟩

private theorem StackFrame.map_relocate {f : StackFrame Ω Ξ → ℕ} (hf : ∀ p a, f { p with caller := a } = f p) :
    (p : StackFrame Ω Ξ) → (st : List (StackFrame Ω Ξ)) → (p.relocate P w ψ st).map f = (p :: st).map f
  | _, [] => congrArg ([·]) (hf ..)
  | _, q :: st => congrArg (_ :: ·) (q.map_relocate hf st)

/-- A guest does not hold the text or the position of its host. -/
private theorem Act.guest_root {Ω' Ξ' : Type} (Q : Prog Ω Ξ) (i j : ℕ) (ar : Arity Ω' Ξ') (A h hq buf top k n) :
    (Act.root P i id w).guest ar A h hq buf top k n = (Act.root Q j id w).guest ar A h hq buf top k n := by
  have link {N N₀ : Type} (mine : N → Import Ω Ξ N₀) (m n b) :
      (Act.root P i id w).link mine buf m n b = (Act.root Q j id w).link mine buf m n b := by cases b <;> rfl
  simp only [guest, link]

namespace Control

variable (c : Control Ω Ξ Unit) {Θ : QSig Ω Ξ} (base : ℕ)

private theorem measures_relocate : (c.relocate P w φ ψ).qubits = c.qubits ∧ (c.relocate P w φ ψ).fp = c.fp := by
  obtain ⟨a, _ | ⟨p, st⟩, S, _⟩ := c
  · exact ⟨rfl, rfl⟩
  · exact ⟨congrArg List.sum (p.map_relocate P w ψ (fun _ _ => rfl) st),
      congrArg (_ + ·.sum) (p.map_relocate P w ψ (fun _ _ => rfl) st)⟩

section
variable (S : List Store) {P w φ ψ} {Q : Prog Ω Ξ} (h : Placed Q P φ ψ)
include h

/-- The main program runs. -/
private theorem next_relocate_main {pc i} (hi : Q.at? pc = some i) :
    (relocate P w φ ψ ⟨.root Q pc id w, [], S, ()⟩).next Θ base =
      (next Θ base ⟨.root Q pc id w, [], S, ()⟩).map fun r => (r.1.relocate P w φ ψ, r.2) := by
  obtain ⟨moved, same⟩ := h.instr pc i hi
  have succ : φ pc + 1 = φ (pc + 1) := same ▸ (h.next pc).symm
  simp only [next, relocate, moved, hi]
  rcases i with _ | _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _
  case call.text =>
    simp only [Instr.retarget, nextInstr, ITree.map_map, Act.guest_root P w Q _ pc]
    exact same ▸ rfl
  all_goals simp only [Instr.retarget, nextInstr, nextCall, nextQCall, succ]
  case aje | jz => exact congrArg (fun j => done (advance _ _ j, 1)) (apply_ite φ ..).symm
  case qgate | measure | qcall => rw [apply_ite (ITree.map _)]; rfl
  all_goals rfl

/-- A call is pending. -/
private theorem next_relocate_called (a : Act Ω Ξ) (p : StackFrame Ω Ξ) (st)
    (main : p.relocate Q w id st = p :: st) : (relocate P w φ ψ ⟨a, p :: st, S, ()⟩).next Θ base =
      (next Θ base ⟨a, p :: st, S, ()⟩).map fun r => (r.1.relocate P w φ ψ, r.2) := by
  unfold next
  rw [(measures_relocate P w φ ψ _).1]
  simp only [relocate]
  rcases a.prog.at? a.pc with _ | _ | _ | ⟨o | _, _⟩ | _ | _ | ⟨o, _⟩ | _ | _
  case none =>
    obtain ⟨⟨_, j, _, _, _, _, _⟩, _, _, _, _, _⟩ := p
    cases st
    · cases main
      simp only [nextRet, StackFrame.relocate, ITree.map_map, pop, advance, List.tail, h.next j]
      rfl
    · simp only [nextRet, StackFrame.relocate, ITree.map_map]
      rfl
  case name => simp only [nextInstr]; cases a.names o <;> rfl
  case qcall =>
    simp only [nextInstr]
    cases a.qnames o <;> simp only [nextQCall, map_done, apply_ite (ITree.map _)]
    · rfl
    · congr 2
      exact (apply_ite (relocate P w φ ψ) _ (push ⟨a, p :: st, S, ()⟩ ..) (advance ⟨a, p :: st, S, ()⟩ ..)).symm
  case text | qgate | measure => simp only [nextInstr, ITree.map_map, apply_ite (ITree.map _)]; rfl
  all_goals rfl

variable {c} in
/-- A transition of a run whose main text is `Q`. -/
private theorem next_relocate (main : c.relocate Q w id id = c) (going : ¬c.Final) :
    (c.relocate P w φ ψ).next Θ base = (c.next Θ base).map fun r => (r.1.relocate P w φ ψ, r.2) := by
  obtain ⟨⟨_, pc, _, _, _, _, _⟩, _ | _, S, _⟩ := c
  · cases main
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (mt at?_eq_none_iff.1 fun le => going ⟨rfl, le⟩)
    exact next_relocate_main base S h hi
  · exact next_relocate_called base S h _ _ _ (by injection main)

end

variable {c w} in
/-- The state is one of the main text, or a call is pending before and after the change. -/
private theorem cases_main {Q : Prog Ω Ξ} (main : c.relocate Q w id id = c) :
    (∃ j S, c = ⟨.root Q j id w, [], S, ()⟩) ∨
      ¬c.Final ∧ ¬(c.relocate P w φ ψ).Final ∧ (c.relocate P w φ ψ).C = c.C := by
  obtain ⟨a, _ | ⟨p, st⟩, S, _⟩ := c
  · exact .inl ⟨_, _, main.symm⟩
  · exact .inr ⟨nofun, by cases st <;> nofun, rfl⟩

variable {c w} in
/-- The main text stays. -/
private theorem main_next {Q : Prog Ω Ξ} (main : c.relocate Q w id id = c) (going : ¬c.Final) {es r}
    (path : (c.next Θ base).Path es r) : r.1.relocate Q w id id = r.1 := by
  have same := next_relocate base (Θ := Θ) (.refl Q) main going
  rw [main] at same
  rcases c.next_shape (Θ := Θ) (base := base) with ⟨r', e⟩ | ⟨o, q, r', -, e⟩ <;> rw [e] at same path
  · cases path
    exact (congrArg Prod.fst (done.inj same)).symm
  · obtain ⟨a, _, -, rest⟩ := path_ask.1 path
    cases rest
    have each := congrFun (eq_of_heq (ask.inj same).2.2) a
    exact (congrArg Prod.fst (done.inj each)).symm

end Control

variable {P w φ ψ} in
/-- If both texts end at the same places, the runs are the same. -/
theorem Placed.tree {Θ : QSig Ω Ξ} {Q : Prog Ω Ξ} (h : Placed Q P φ ψ) (ends : ∀ j, P.size ≤ φ j ↔ Q.size ≤ j)
    (pc C fuel) : P.tree Θ w (φ pc) C fuel = Q.tree Θ w pc C fuel := by
  have same (c : Control Ω Ξ Unit) (main : c.relocate Q w id id = c) :
      (c.relocate P w φ ψ).tree Θ w fuel = c.tree Θ w fuel := by
    induction fuel generalizing c with
    | zero | succ fuel ih =>
      have final : ((c.relocate P w φ ψ).Final ↔ c.Final) ∧ (c.relocate P w φ ψ).C = c.C := by
        obtain ⟨j, S, rfl⟩ | ⟨going, going', same⟩ := Control.cases_main P φ ψ main
        exacts [⟨and_congr_right' (ends j), rfl⟩, ⟨iff_of_false going' going, same⟩]
      simp only [Control.tree, final, Control.measures_relocate]
      try
        split
        · rfl
        rw [Control.next_relocate w h main ‹_›, bind_map]
        exact bind_congr_path fun _ r path => by rw [ih r.1 (Control.main_next w main ‹_› path)]
  exact same (.root Q pc id w C) rfl

variable {P w φ ψ} in
/-- The run of `Q` inside `P`, and then the run of `P` from where `Q` has ended. -/
theorem Placed.runs {Θ : QSig Ω Ξ} {Q : Prog Ω Ξ} (h : Placed Q P φ ψ) (inside : ∀ j < Q.size, φ j < P.size)
    {α β : Type} {t : Comp Θ α} {k : α → Comp Θ β} {S R pc C} (first : Q.Runs Θ w pc C t S)
    (rest : ∀ j ≥ Q.size, ∀ a D κ, S a D κ → P.Runs Θ w (φ j) D (k a) (after κ R)) :
    P.Runs Θ w (φ pc) C (t.bind k) R := by
  have resumed {f es l} {c : Control Ω Ξ Unit} (path : (c.tree Θ w f).Path es l) :
      c.relocate Q w id id = c → c.Balanced → ∃ j ≥ Q.size, ∀ f' es' l', (P.tree Θ w (φ j) l.1 f').Path es' l' →
        ∃ κ ≤ l.2 + l'.2, ((c.relocate P w φ ψ).tree Θ w (f + f')).Path (es ++ es') (l'.1, κ) := by
    refine Control.path_tree_induction (motive := fun f c es l => c.relocate Q w id id = c → c.Balanced →
      ∃ j ≥ Q.size, ∀ f' es' l', (P.tree Θ w (φ j) l.1 f').Path es' l' →
        ∃ κ ≤ l.2 + l'.2, ((c.relocate P w φ ψ).tree Θ w (f + f')).Path (es ++ es') (l'.1, κ))
      (fun f c ended main balanced => ?_) (fun f c _ r _ l going step _ ih main balanced => ?_) path
    · obtain ⟨j, S, rfl⟩ | ⟨going, -⟩ := Control.cases_main P φ ψ main
      · obtain ⟨E, rfl⟩ := List.length_eq_one_iff.1 balanced
        exact ⟨j, ended.2, fun _ _ l' p => ⟨l'.2, ⟨by simp, by simp⟩, Control.path_tree_of_le p (.inl le_add_self)⟩⟩
      · exact (going ended).elim
    obtain ⟨j, late, later⟩ := ih (Control.main_next w main going step) (balanced.next.path step)
    refine ⟨j, late, fun f' es' l' p => ?_⟩
    obtain ⟨κ, le, p'⟩ := later f' es' l' p
    have live : ¬(c.relocate P w φ ψ).Final := by
      obtain ⟨j, S, rfl⟩ | ⟨-, going, -⟩ := Control.cases_main P φ ψ main
      exacts [fun final => (inside j (not_le.1 fun le => going ⟨rfl, le⟩)).not_ge final.2, going]
    refine ⟨⟨r.2, c.fp⟩ + κ, add_assoc _ l.2 _ ▸ Cost.add_le_add le_rfl le, ?_⟩
    rw [Nat.add_right_comm, Control.tree_succ live, Control.next_relocate w h main going, bind_map, List.append_assoc,
      (Control.measures_relocate ..).2]
    exact path_bind.2 ⟨_, r, _, step, path_map.2 ⟨_, p', rfl⟩, rfl⟩
  refine ⟨fun _ => all_bind.2 (first.all.mono fun _ a ⟨D, κ, r⟩ => (rest _ le_rfl a D κ r).total), fun _ b p => ?_⟩
  obtain ⟨_, a, _, p₁, p₂, rfl⟩ := path_bind.1 p
  obtain ⟨f, l, q, κ, le, r⟩ := first.path p₁
  obtain ⟨j, late, later⟩ := resumed q rfl rfl
  obtain ⟨f', l', q', κ', le', r'⟩ := (rest j late a _ κ r).path p₂
  obtain ⟨κ'', le'', whole⟩ := later f' _ l' q'
  exact ⟨_, _, whole, κ + κ', le''.trans (Cost.add_le_add le le'), r'⟩

end Prog

end Crypto

namespace QL.Tape

open Crypto Crypto.Comp ITree
open Prog (Store Control)

variable {Ω Ξ ω : Type} {Θ : QSig Ω Ξ} {V : FnT (effSig Θ) ω} {τ B : ℝ≥0∞} {μ : ω} {post post' : Store → ω → ℝ≥0∞}
  {M : ℕ∞} {n w pc : ℕ} {P Q : Prog Ω Ξ} {D : Store} {φ ψ : ℕ → ℕ}

/-- The run of `Q` inside `P`; what follows its end is worth `post'`. -/
theorem Upto.placed {_ : Watch} (hV : V.Good ⊤) (placed : Prog.Placed Q P φ ψ) (inside : ∀ j < Q.size, φ j < P.size)
    (rest : ∀ j ≥ Q.size, ∀ E μ, Upto V τ post M w n (.root P (φ j) id w E) μ (post' E μ))
    (h : Upto V τ post' M w n (.root Q pc id w D) μ B) : Upto V τ post M w n (.root P (φ pc) id w D) μ B := by
  refine fun m hm => ((runValue_le_of_map (I := fun c => c.relocate Q w id id = c ∧ c.Balanced) (x := 0)
    (f := (·.relocate P w φ ψ)) hV (fun c _ sp => (Prog.Control.measures_relocate P w φ ψ c).2 ▸ sp)
    (fun c ⟨main, _⟩ going => ?_)
    (fun c ⟨main, balanced⟩ hc _ μ => ?_) (fun c ⟨main, balanced⟩ hc => ⟨?_, ?_⟩) hm (c := .root Q pc id w D)
      ⟨rfl, rfl⟩).trans_eq (zero_add _)).trans (h m hm)
  · obtain ⟨a, _ | _, S, _⟩ := c
    swap
    · exact ⟨id, id⟩
    obtain ⟨j, rfl⟩ : ∃ j, a = .root Q j id w := ⟨_, (congrArg Control.a main).symm⟩
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (mt Prog.at?_eq_none_iff.1 fun le => going ⟨rfl, le⟩)
    refine ⟨id, fun ok A le u hu => ok A le u ?_⟩
    have moved := (placed.instr _ i hi).1.symm.trans hu
    cases i <;> cases moved
    exact hi
  · obtain ⟨j, S, rfl⟩ | ⟨going, -⟩ := Prog.Control.cases_main P φ ψ main
    · obtain ⟨E, rfl⟩ := List.length_eq_one_iff.1 balanced
      exact (rest j hc.2 E μ).mono le_rfl le_add_self
    · exact (going hc).elim
  · obtain ⟨j, S, rfl⟩ | ⟨-, going, -⟩ := Prog.Control.cases_main P φ ψ main
    exacts [fun final => (inside j (not_le.1 fun le => hc ⟨rfl, le⟩)).not_ge final.2, going]
  · rw [Prog.Control.next_relocate w placed main hc]
    exact ⟨balanced.next.of_path fun _ _ path => ⟨Prog.Control.main_next w main hc path, balanced.next.path path⟩,
      fun _ h => all_map.2 h, fun _ => val_map ..⟩

end QL.Tape
