/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Flat.Machine
import Crypto.Machine.Text

/-! # The finite control of a program

A *site* is an activation without its numbers, and a list of places in sites is a call stack without its numbers. The
text determines the instruction at such a stack (`instr`) and the stack that follows (`next`). Calls nest no deeper than
the text is long, so only finitely many stacks occur (`finite_nested`): these are the places of the flat program
(`flatten`). -/

namespace Crypto.Complexity.Flat

open Prog

/-- A program with the number of its store and the code that answers its names. If it is such code itself, the
registers `port` of link `link` hold the bits of query and answer. -/
public structure Site : Type 1 where
  {Ω Ξ : Type}
  prog : Prog Ω Ξ
  store : ℕ
  imports : Ω ⊕ Ξ → Site
  link : ℕ := 0
  port : ℕ × ℕ := 0

/-- A position in a site, whose activation has a store of its own or uses that of a host. -/
public structure Place : Type 1 where
  site : Site
  pc : ℕ
  owns : Bool

/-- The number of live stores under a call stack. -/
public abbrev live (k : List Place) : ℕ := k.countP (·.owns)

/-- What a binding means to guest `ν` of `σ` (as `Act.link`). -/
@[expose] public def Site.bind (σ : Site) {N : Type} (mine : N → σ.Ω ⊕ σ.Ξ) (ν : ℕ) (port : ℕ × ℕ) :
    Binding σ.Ω σ.Ξ N → Site
  | .code P => { σ with prog := P, link := ν, port }
  | .same o => σ.imports (mine o)

section
variable (σ : Site) (ν d : ℕ)

/-- The site that an instruction calls, if it calls one, and whether it is a guest; a guest gets the number `ν`. -/
@[expose] public def Site.callee : Instr σ.Ω σ.Ξ → (taken : Bool) → Option (Site × Bool)
  | .call (.name o) _, _ => some (σ.imports (.inl o), false)
  | .qcall o _, true => some (σ.imports (.inr o), false)
  | .call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) wid emb A h hq _) _, _ =>
    some ({ prog := A, store := ν
            imports := Sum.elim (fun o => σ.bind .inl ν (wid o) (h o)) fun o => σ.bind .inr ν (wid (emb o)) (hq o) },
      true)
  | _, _ => none

/-- An instruction of `σ` at depth `d` as one of the flat machine. -/
@[expose] public def Site.flat : Instr σ.Ω σ.Ξ → Instruction
  | .atom a => .atom σ.store a
  | .aje a b _ => .aje σ.store a b
  | .jmp _ => .jmp
  | .jz c _ => .jz σ.store c
  | .qgate g rs => .qgate σ.store g rs
  | .measure a r => .measure σ.store a r
  | .call (.name o) r => let h := σ.imports (.inl o); .call σ.store h.store h.link d h.port.1 h.port.2 r
  | .qcall o r => let h := σ.imports (.inr o); .qcall σ.store h.link d h.port.1 h.port.2 r
  | .call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) _ _ _ _ _ fr) r => .enter σ.store ν d fr r

end

/-- The position after the instruction at `pc`. -/
@[expose] public def target {Ω Ξ : Type} (pc : ℕ) : Instr Ω Ξ → (taken : Bool) → ℕ
  | .jmp t, _ | .aje _ _ t, true | .jz _ t, true => t
  | _, _ => pc + 1

/-- The instruction at a call stack: that of the running program, or its return; none if the main program has halted. -/
@[expose] public def instr : List Place → Option Instruction
  | [] => none
  | p :: below =>
    match p.site.prog.at? p.pc, below with
    | some i, _ => some (p.site.flat (live (p :: below)) below.length i)
    | none, [] => none
    | none, q :: rest => some (.ret p.site.store q.site.store rest.length)

/-- The call stack after that instruction. -/
@[expose] public def next : List Place → (taken : Bool) → List Place
  | [], _ => []
  | p :: below, b =>
    match p.site.prog.at? p.pc, below with
    | some i, _ =>
      match p.site.callee (live (p :: below)) i b with
      | some (σ, owns) => ⟨σ, 0, owns⟩ :: p :: below
      | none => { p with pc := target p.pc i b } :: below
    | none, [] => [p]
    | none, q :: rest => { q with pc := q.pc + 1 } :: rest

/-! ## The call stacks that occur -/

/-- The positions to which a program can come. -/
@[expose] public def positions {Ω Ξ : Type} (P : Prog Ω Ξ) : Set ℕ :=
  {t | t = 0 ∨ ∃ j i b, P.at? j = some i ∧ t = target j i b}

theorem finite_positions {Ω Ξ : Type} (P : Prog Ω Ξ) : (positions P).Finite := by
  refine (((Set.finite_lt_nat P.size).prod (Set.toFinite (Set.univ : Set Bool))).image
    fun x => (P.at? x.1).elim 0 (target x.1 · x.2)).insert 0 |>.subset ?_
  rintro _ (rfl | ⟨j, i, b, hi, rfl⟩)
  exacts [.inl rfl, .inr ⟨(j, b), ⟨at?_some_lt hi, trivial⟩, by simp [hi]⟩]

variable (P : Prog Empty Empty) in
/-- Each place is in the site that the place below it calls; the lowest is in the main program `P`. -/
public inductive Nested : List Place → Prop where
  | main {t : ℕ} (ht : t ∈ positions P) : Nested [⟨{ prog := P, store := 0, imports := nofun }, t, true⟩]
  | call {q : Place} {rest i b σ owns t} (below : Nested (q :: rest)) (hi : q.site.prog.at? q.pc = some i)
      (callee : q.site.callee (live (q :: rest)) i b = some (σ, owns)) (ht : t ∈ positions σ.prog) :
      Nested (⟨σ, t, owns⟩ :: q :: rest)

variable {P : Prog Empty Empty} {k below : List Place} {p q : Place} {σ : Site} {ν d d' : ℕ}

theorem Nested.goto (h : Nested P (p :: below)) {t : ℕ} (ht : t ∈ positions p.site.prog) :
    Nested P ({ p with pc := t } :: below) := by
  cases h
  exacts [.main ht, .call ‹_› ‹_› ‹_› ht]

/-- The next call stack is nested as well. -/
public theorem Nested.next (h : Nested P k) (b : Bool) : Nested P (next k b) := by
  obtain _ | ⟨p, below⟩ := k
  · exact h
  simp only [Flat.next]
  split
  · split
    exacts [.call h ‹_› ‹_› (.inl rfl), h.goto (.inr ⟨_, _, b, ‹_›, rfl⟩)]
  · exact h
  · cases h with | @call _ _ i b _ _ _ below hi callee =>
    refine below.goto (.inr ⟨_, i, b, hi, ?_⟩)
    rcases i with _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ | _ <;> cases b <;> cases callee <;> rfl

/-- Code that answers a name lies in an older store than its link, which is not newer than the site; calls from the
site nest less than `d` deep. -/
public inductive Site.Sound : Site → (d : ℕ) → Prop where
  | mk {σ : Site} {d M : ℕ} (older : ∀ o, (σ.imports o).store < (σ.imports o).link ∧ (σ.imports o).link ≤ σ.store)
      (imports : ∀ o, Sound (σ.imports o) M) (deep : σ.prog.length + M ≤ d) : Sound σ d

theorem Site.Sound.mono (h : σ.Sound d) (le : d ≤ d') : σ.Sound d' := by
  cases h with | mk older imports deep => exact .mk older imports (deep.trans le)

section
variable {M : ℕ} (older : ∀ o, (σ.imports o).store < (σ.imports o).link ∧ (σ.imports o).link ≤ σ.store)
  (imports : ∀ o, (σ.imports o).Sound M) (lt : σ.store < ν)
include older imports lt

/-- What a binding means to guest `ν` lies in an older store than its link, and is sound. -/
theorem Site.sound_bind {N mine port B} (β : Binding σ.Ω σ.Ξ N) (le : bindingLength β ≤ B) :
    ((σ.bind mine ν port β).store < (σ.bind mine ν port β).link ∧ (σ.bind mine ν port β).link ≤ ν) ∧
      (σ.bind mine ν port β).Sound (B + M) := by
  cases β
  · exact ⟨⟨lt, le_rfl⟩, .mk older imports (Nat.add_le_add_right (bindingLength_code _ ▸ le) _)⟩
  · exact ⟨⟨(older _).1, (older _).2.trans lt.le⟩, (imports _).mono (Nat.le_add_left ..)⟩

/-- So a guest is sound, its bindings being no longer than all of them together. -/
theorem Site.sound_guest {Ω Ξ : Type} [Fintype Ω] [Fintype Ξ] (A : Prog Ω Ξ) (h : Ω → Binding σ.Ω σ.Ξ σ.Ω)
    (hq : Ξ → Binding σ.Ω σ.Ξ σ.Ξ) (wid : Ω → ℕ × ℕ) (wid' : Ξ → ℕ × ℕ) : Site.Sound
      { prog := A, store := ν
        imports := Sum.elim (fun o => σ.bind .inl ν (wid o) (h o)) fun o => σ.bind .inr ν (wid' o) (hq o) }
      (A.length + (∑ o, bindingLength (h o) + ∑ o, bindingLength (hq o) + M)) :=
  have one {N N'} [Fintype N] (f : N → Binding σ.Ω σ.Ξ N') (o) : bindingLength (f o) ≤ ∑ o, bindingLength (f o) :=
    Finset.single_le_sum (f := fun o => bindingLength (f o)) (by simp) (Finset.mem_univ o)
  have bind := @sound_bind _ _ _ older imports lt
  .mk (Sum.rec (fun o => (bind (h o) le_rfl).1) fun o => (bind (hq o) le_rfl).1)
    (Sum.rec (fun o => (bind (h o) (le_add_right (one h o))).2) fun o => (bind (hq o) (le_add_left (one hq o))).2)
    le_rfl

end

/-- What a site calls is sound, less deep, and in another store: an older one, or the new one `ν`. -/
theorem Site.Sound.callee (h : σ.Sound d) (lt : σ.store < ν) {j i b σ' owns} (hi : σ.prog.at? j = some i)
    (e : σ.callee ν i b = some (σ', owns)) :
    (∃ d' < d, σ'.Sound d') ∧ σ'.store ≠ σ.store ∧ σ'.store < ν + owns.toNat := by
  have len := length_at? hi
  cases h with | @mk _ _ M older imports deep =>
  have code o : (σ.imports o).store < σ.store := (older o).1.trans_le (older o).2
  rcases i with _ | _ | ⟨o | ⟨_, _, A, h, hq, _⟩⟩ | _ | _ | o | _ | _ <;> cases b <;> cases e <;>
    simp only [length] at len
  case qcall.true.refl | call.name.false.refl | call.name.true.refl =>
    exact ⟨⟨M, by omega, imports _⟩, (code _).ne, (code _).trans lt⟩
  all_goals exact ⟨⟨_, by omega, sound_guest older imports lt A h hq _ _⟩, lt.ne', Nat.lt_succ_self _⟩

/-- The running site is sound and has a live store; the stack is no deeper than the text is long. -/
public theorem Nested.sound (h : Nested P (p :: below)) :
    p.site.store < live (p :: below) ∧ ∃ d, p.site.Sound d ∧ d + below.length ≤ P.length := by
  generalize e : p :: below = k at h
  induction h generalizing p below with
  | main => cases e; exact ⟨Nat.one_pos, _, .mk (M := 0) nofun nofun le_rfl, le_rfl⟩
  | call _ hi callee _ ih =>
    cases e
    obtain ⟨lt, d, sound, deep⟩ := ih rfl
    obtain ⟨⟨d', less, sound'⟩, -, lt'⟩ := sound.callee lt hi callee
    exact ⟨by simpa [List.countP_cons, Bool.toNat] using lt', d', sound', by simp; omega⟩

/-- What lies below a place is nested, and the two upper places have different stores. -/
public theorem Nested.tail (h : Nested P (p :: q :: below)) : Nested P (q :: below) ∧ p.site.store ≠ q.site.store := by
  cases h with | call below hi callee =>
  exact ⟨below, have ⟨lt, _, sound, _⟩ := below.sound; (sound.callee lt hi callee).2.1⟩

/-- The instruction at a nested call stack moves words between two stores. -/
public theorem Nested.apart (h : Nested P k) {ι} (hι : instr k = some ι) : ι.Apart := by
  obtain _ | ⟨p, below⟩ := k
  · cases hι
  have ⟨lt, _, sound, _⟩ := h.sound
  rcases hi : p.site.prog.at? p.pc with _ | i <;> simp only [instr, hi] at hι
  · cases below <;> cases hι
    exact h.tail.2
  · cases hι
    rcases i with _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ | _ <;> try trivial
    exacts [(sound.callee (b := true) lt hi rfl).2.1, lt.ne]

variable (P) in
/-- Finitely many call stacks occur. -/
public theorem finite_nested : {k | Nested P k}.Finite := by
  have depth n : {k | Nested P k ∧ k.length = n + 1}.Finite := by
    induction n with
    | zero =>
      refine ((finite_positions P).image fun t => [⟨{ prog := P, store := 0, imports := nofun }, t, true⟩]).subset ?_
      rintro _ ⟨⟨ht⟩ | _, len⟩
      exacts [⟨_, ht, rfl⟩, nomatch len]
    | succ n ih =>
      refine (ih.biUnion fun k _ => Set.finite_iUnion fun b : Bool =>
        ((next k b).head?.toFinset.finite_toSet.biUnion fun p _ =>
          (finite_positions p.site.prog).image fun t => { p with pc := t } :: k)).subset ?_
      rintro _ ⟨_ | @⟨q, rest, i, b, σ, owns, t, below, hi, callee, ht⟩, len⟩
      · cases len
      · exact Set.mem_biUnion (show _ ∧ _ from ⟨below, Nat.succ_injective len⟩) (Set.mem_iUnion.2
          ⟨b, Set.mem_biUnion (x := ⟨σ, 0, owns⟩) (by simp [next, hi, callee]) ⟨t, ht, rfl⟩⟩)
  refine ((Set.finite_le_nat P.length).biUnion fun n _ => depth n).subset fun k h => ?_
  obtain _ | ⟨p, below⟩ := k
  · cases h
  · have ⟨_, _, _, deep⟩ := Nested.sound h
    exact Set.mem_biUnion (x := below.length) (le_of_add_le_right deep) ⟨h, rfl⟩

/-! ## The flat program -/

variable (P) in
/-- The call stacks that occur, numbered. -/
public noncomputable def numbering : Fin (finite_nested P).toFinset.card ≃ {k // Nested P k} :=
  (finite_nested P).toFinset.equivFin.symm.trans (Equiv.subtypeEquivRight (by simp))

variable (P) in
/-- The flat program for `P`. -/
@[expose] public noncomputable def flatten : Program where
  first := (numbering P).symm ⟨_, .main (.inl rfl)⟩
  instr x := instr (numbering P x)
  next x b := (numbering P).symm ⟨_, (numbering P x).2.next b⟩
  apart := (numbering P _).2.apart

end Crypto.Complexity.Flat
