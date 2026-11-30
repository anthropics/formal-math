/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import Crypto.Machine.Paths
public import Crypto.Machine.Tree

/-! # Rules for `Prog.Runs`

The rules of consequence and one rule per instruction, in continuation form (the call of a text is in
`Crypto.Machine.Host`). They hold for runs that halt and for runs that need not (`tot`). Last, the tree of a run that
halts, on enough fuel. -/

namespace Crypto.Prog

open ITree Crypto.Comp Filter

variable {Ω Ξ α β : Type} {Θ : QSig Ω Ξ} {P : Prog Ω Ξ} {w pc : ℕ} {C : Store} {t : Comp Θ α}
  {R R' : α → Store → Cost → Prop} {tot : Prop}

/-- The postcondition that is left after `δ`, steps or a cost, has been spent. -/
public abbrev after {κ : Type} [Add κ] (δ : κ) (R : α → Store → κ → Prop) : α → Store → κ → Prop :=
  fun a C κ => R a C (δ + κ)

namespace Control.Runs
variable {base : ℕ} {c : Control Ω Ξ Unit} {Q Q' : Store × Cost → α → Prop}

/-- The relation may use what is known of the paths on both sides. -/
public theorem of_path (h : c.Runs Θ base t Q tot)
    (hQ : ∀ f es l a, (tree Θ base f c).Path es l → t.Path es a → Q l a → Q' l a) : c.Runs Θ base t Q' tot :=
  ⟨h.1, fun _ _ p => have ⟨f, l, q, r⟩ := h.2 _ _ p; ⟨f, l, q, hQ f _ l _ q p r⟩⟩

public theorem mono (h : c.Runs Θ base t Q tot) (hQ : ∀ l a, Q l a → Q' l a) : c.Runs Θ base t Q' tot :=
  h.of_path fun _ _ l a _ _ => hQ l a

public theorem final {a : α} (hc : c.Final) (h : Q (c.C, ⟨0, c.fp⟩) a) : c.Runs Θ base (.done a) Q tot :=
  ⟨fun _ => .done trivial, fun _ _ p => by cases p; exact ⟨0, _, tree_final hc 0 ▸ .done _, h⟩⟩

public theorem abort {q k} : c.Partly Θ base (.ask .abort q k) Q := ⟨nofun, fun _ _ p => (not_path_abort p).elim⟩

/-- One transition, then the run from where it leads. -/
public theorem step {s : Comp Θ β} {k : β → Comp Θ α} (hc : ¬c.Final)
    (h : Rel (fun r b => r.1.Runs Θ base (k b) (fun l => Q (l.1, ⟨r.2, c.fp⟩ + l.2)) tot) (next Θ base c) s) :
    c.Runs Θ base (s.bind k) Q tot := by
  refine ⟨fun e => all_bind.2 ((h.flip.all (total_next c)).mono fun _ _ ⟨_, h, _⟩ => h.1 e), fun _ _ p => ?_⟩
  obtain ⟨_, b, _, p₁, p₂, rfl⟩ := path_bind.1 p
  obtain ⟨r, q₁, hr⟩ := h.flip.path p₁
  obtain ⟨f, l, q₂, hQ⟩ := hr.2 _ _ p₂
  exact ⟨f + 1, _, tree_succ hc f ▸ path_bind.2 ⟨_, r, _, q₁, path_map.2 ⟨l, q₂, rfl⟩, rfl⟩, hQ⟩

/-- A transition without effect. -/
public theorem silent {c' : Control Ω Ξ Unit} {n : ℕ} (hc : ¬c.Final) (hn : next Θ base c = .done (c', n))
    (h : c'.Runs Θ base t (fun l => Q (l.1, ⟨n, c.fp⟩ + l.2)) tot) : c.Runs Θ base t Q tot :=
  step (s := .done ()) (k := fun _ => t) hc (hn ▸ .done h)

/-- On every large fuel the run has the shape of `t`. -/
public theorem eventually (h : c.Runs Θ base t Q) : ∀ᶠ f in atTop, Rel Q (tree Θ base f c) t := by
  refine (All.eventually ((h.1 trivial).of_path fun _ _ p => ?_)).mono fun _ => .of_all
  obtain ⟨f, l, q, r⟩ := h.2 _ _ p
  exact eventually_atTop.2 ⟨f, fun _ hf => ⟨l, path_tree_of_le q (.inl hf), r⟩⟩

public theorem iff : c.Runs Θ base t Q ↔ t.Total ∧ ∃ f, Rel Q (tree Θ base f c) t :=
  ⟨fun h => ⟨h.1 trivial, h.eventually.exists⟩, fun ⟨h, f, r⟩ => ⟨fun _ => h, fun _ _ p => ⟨f, r.flip.path p⟩⟩⟩

end Control.Runs

/-! ## Runs that halt -/

public theorem runs_iff : P.Runs Θ w pc C t R ↔
    t.Total ∧ ∃ f, Rel (fun l a => ∃ κ, l.2 ≤ κ ∧ R a l.1 κ) (P.tree Θ w pc C f) t :=
  Control.Runs.iff

public theorem runs_iff_partly : P.Runs Θ w pc C t R ↔ t.Total ∧ P.Partly Θ w pc C t R :=
  ⟨fun h => ⟨h.1 trivial, nofun, h.2⟩, fun h => ⟨fun _ => h.1, h.2.2⟩⟩

/-- A program runs as its own computation, as far as that returns. -/
public theorem partly_tree (f : ℕ) : P.Partly Θ w pc C (P.tree Θ w pc C f) fun l C' κ => l = (C', κ) :=
  ⟨nofun, fun _ l p => ⟨f, l, p, l.2, le_rfl, rfl⟩⟩

/-- A run that halts on every path runs as its own computation. -/
public theorem runs_tree {f : ℕ} (h : (P.tree Θ w pc C f).Total) :
    P.Runs Θ w pc C (P.tree Θ w pc C f) fun l C' κ => l = (C', κ) :=
  runs_iff_partly.2 ⟨h, partly_tree f⟩

public theorem Partly.abort {q k} : P.Partly Θ w pc C (.ask .abort q k) R := Control.Runs.abort

namespace Runs

public theorem total (h : P.Runs Θ w pc C t R) : t.Total := h.1 trivial

public theorem partly (h : P.Runs Θ w pc C t R tot) : P.Partly Θ w pc C t R := ⟨nofun, h.2⟩

/-- A path of `t` is a path of the run on some fuel. -/
public theorem path (h : P.Runs Θ w pc C t R tot) {es a} (p : t.Path es a) :
    ∃ f l, (P.tree Θ w pc C f).Path es l ∧ ∃ κ, l.2 ≤ κ ∧ R a l.1 κ :=
  h.2 _ _ p

/-- Each result of `t` is reached with some final store and cost. -/
public theorem all (h : P.Runs Θ w pc C t R) : t.All fun _ a => ∃ C' κ, R a C' κ :=
  h.total.of_path fun _ _ p => have ⟨_, l, _, κ, _, r⟩ := h.path p; ⟨l.1, κ, r⟩

/-! ## Consequence -/

/-- The relation may use what is known of the paths of `t`, and may raise the bound on the cost. -/
public theorem of_path (h : P.Runs Θ w pc C t R tot)
    (hR : ∀ es a C' κ, t.Path es a → R a C' κ → ∃ κ', κ ≤ κ' ∧ R' a C' κ') : P.Runs Θ w pc C t R' tot :=
  Control.Runs.of_path h fun _ _ _ _ _ p ⟨_, hκ, r⟩ => (hR _ _ _ _ p r).imp fun _ h => ⟨hκ.trans h.1, h.2⟩

public theorem mono (h : P.Runs Θ w pc C t R tot) (hR : ∀ a C' κ, R a C' κ → R' a C' κ) : P.Runs Θ w pc C t R' tot :=
  h.of_path fun _ _ _ κ _ hr => ⟨κ, le_rfl, hR _ _ _ hr⟩

/-- What is spent may be counted without being taken. -/
public theorem of_after {δ : Cost} (h : P.Runs Θ w pc C t (after δ R) tot) : P.Runs Θ w pc C t R tot :=
  h.of_path fun _ _ _ κ _ h => ⟨δ + κ, ⟨by simp, by simp⟩, h⟩

public theorem after_after {δ δ' : Cost} (h : P.Runs Θ w pc C t (after (δ + δ') R) tot) :
    P.Runs Θ w pc C t (after δ' (after δ R)) tot :=
  h.mono fun _ _ _ h => by simpa only [after, add_assoc] using h

public theorem of_bind_done (h : P.Runs Θ w pc C (t.bind .done) R tot) : P.Runs Θ w pc C t R tot :=
  t.bind_done ▸ h

/-- A program runs as any computation of the same shape. -/
public theorem rel {S : α → β → Prop} {s : Comp Θ β} (h : P.Runs Θ w pc C t R tot) (hs : Rel S t s) :
    P.Runs Θ w pc C s (fun b C' κ => ∃ a, S a b ∧ R a C' κ) tot :=
  ⟨fun e => hs.flip.total (h.1 e), fun _ _ p =>
    have ⟨a, q, related⟩ := hs.flip.path p
    have ⟨f, l, q', κ, hκ, r⟩ := h.path q
    ⟨f, l, q', κ, hκ, a, related, r⟩⟩

public theorem map {f : α → β} {R : β → Store → Cost → Prop} (h : P.Runs Θ w pc C t (fun a => R (f a)) tot) :
    P.Runs Θ w pc C (t.map f) R tot :=
  ⟨fun e => all_map.2 (h.1 e), fun _ _ p => have ⟨_, p, e⟩ := path_map.1 p; e ▸ h.path p⟩

/-- If the runs of `P'` are those of `P` seen through `φ`, then `P'` runs as `φ t`. -/
public theorem along {Ω' Ξ' : Type} {Θ' : QSig Ω' Ξ'} {P' : Prog Ω' Ξ'} {w' pc' : ℕ} {D : Store}
    {φ : ∀ {β : Type}, Comp Θ β → Comp Θ' β} {S : Store × Cost → Store × Cost → Prop} {α : Type} {t : Comp Θ α}
    {R : α → Store → Cost → Prop} (h : P.Runs Θ w pc C t R) (total : (φ t).Total)
    (rel : ∀ {β γ : Type} {r : β → γ → Prop} {u v}, Rel r u v → Rel r (φ u) (φ v))
    (trees : ∀ f, Rel S (P'.tree Θ' w' pc' D f) (φ (P.tree Θ w pc C f))) :
    P'.Runs Θ' w' pc' D (φ t) fun a E κ' => ∃ l κ, S (E, κ') l ∧ l.2 ≤ κ ∧ R a l.1 κ :=
  have ⟨_, f, run⟩ := runs_iff.1 h
  runs_iff.2 ⟨total, f, ((trees f).trans (rel run)).mono fun x _ ⟨l, related, κ, le, r⟩ =>
    ⟨x.2, le_rfl, l, κ, related, le, r⟩⟩

/-! ## Instructions -/

/-- One instruction: its transition, related to the first part of the computation. -/
theorem instr {i : Instr Ω Ξ} {s : Comp Θ β} {k : β → Comp Θ α} (hi : P.at? pc = some i)
    (h : Rel (fun r b => ∃ pc' C' n, r.1 = .root P pc' id w C' ∧ r.2 ≤ n ∧
      P.Runs Θ w pc' C' (k b) (after ⟨n, C.fp⟩ R) tot) (nextInstr Θ (.root P pc id w C) w i) s) :
    P.Runs Θ w pc C (s.bind k) R tot := by
  refine Control.Runs.step (by simp [hi]) ?_
  simp only [Control.next, hi]
  refine h.mono fun r b ⟨_, _, n, e, le, h⟩ => e ▸ Control.Runs.mono h fun _ _ ⟨κ, hκ, hr⟩ => ?_
  exact ⟨⟨n, C.fp⟩ + κ, Cost.add_le_add (show (⟨r.2, C.fp⟩ : Cost) ≤ ⟨n, C.fp⟩ from ⟨le, le_rfl⟩) hκ, hr⟩

public theorem done {a : α} (hi : P.at? pc = none) (h : R a C ⟨0, C.fp⟩) : P.Runs Θ w pc C (.done a) R tot :=
  Control.Runs.final (Control.final_root.2 hi) ⟨_, le_rfl, h⟩

public theorem atom_le {u : Atom} {n : ℕ} (hi : P.at? pc = some (.atom u)) (hn : u.cost C ≤ n)
    (h : P.Runs Θ w (pc + 1) (u.act C) t (after ⟨n, C.fp⟩ R) tot) : P.Runs Θ w pc C t R tot :=
  instr (s := .done ()) (k := fun _ => t) hi (.done ⟨_, _, _, rfl, hn, h⟩)

public theorem atom {u : Atom} (hi : P.at? pc = some (.atom u))
    (h : P.Runs Θ w (pc + 1) (u.act C) t (after ⟨u.cost C, C.fp⟩ R) tot) : P.Runs Θ w pc C t R tot :=
  atom_le hi le_rfl h

public theorem jmp {l : ℕ} (hi : P.at? pc = some (.jmp l)) (h : P.Runs Θ w l C t (after ⟨1, C.fp⟩ R) tot) :
    P.Runs Θ w pc C t R tot :=
  instr (s := .done ()) (k := fun _ => t) hi (.done ⟨_, _, _, rfl, by omega, h⟩)

public theorem jz {d l : ℕ} (hi : P.at? pc = some (.jz d l))
    (h : P.Runs Θ w (if C.regs d = 0 then l else pc + 1) C t (after ⟨1, C.fp⟩ R) tot) : P.Runs Θ w pc C t R tot :=
  instr (s := .done ()) (k := fun _ => t) hi (.done ⟨_, _, _, rfl, by omega, h⟩)

public theorem aje {r r' l : ℕ} (hi : P.at? pc = some (.aje r r' l))
    (h : P.Runs Θ w (if C.aregs r = C.aregs r' then l else pc + 1) C t (after ⟨1, C.fp⟩ R) tot) :
    P.Runs Θ w pc C t R tot :=
  instr (s := .done ()) (k := fun _ => t) hi (.done ⟨_, _, _, rfl, by omega, h⟩)

/-- A jump past the end halts. -/
public theorem halt {a : α} {l : ℕ} (hi : P.at? pc = some (.jmp l)) (hl : P.at? l = none) (h : R a C ⟨1, C.fp⟩) :
    P.Runs Θ w pc C (.done a) R tot :=
  jmp hi <| done hl <| by convert h using 1; ext <;> simp

public theorem call {o : Ω} {r : ℕ} {k : BitVec (Θ.outW o) → Comp Θ α} (hi : P.at? pc = some (.call (.name o) r))
    (h : ∀ x, P.Runs Θ w (pc + 1) (C.answered (C.aregs r) (Θ.inW o) x) (k x)
      (after ⟨Θ.callSteps (.inl o), C.fp⟩ R) tot) :
    P.Runs Θ w pc C (.ask (.call o) (readBits C.mem (C.aregs r) _) k) R tot :=
  instr (s := perform (.call o) _) hi (.ask fun x => .done ⟨_, _, _, rfl, by omega, h x⟩)

public theorem qcall {o : Ξ} {r : ℕ} (hi : P.at? pc = some (.qcall o r)) (hb : 0 < Θ.block o)
    (hw : C.aregs r + Θ.block o ≤ w) (h : P.Runs Θ w (pc + 1) C t (after ⟨Θ.callSteps (.inr o), C.fp⟩ R) tot) :
    P.Runs Θ w pc C (.ask (.qcall o) (fun j => C.aregs r + j) fun _ => t) R tot :=
  instr (s := perform (.qcall o) _) hi <| by
    simp only [nextInstr, nextQCall, Control.root_C, hb, hw, and_self, ite_true]
    exact .ask fun _ => .done ⟨_, _, _, rfl, by omega, h⟩

public theorem gate {g : Gate} {rs : Fin g.numQubits → ℕ} (hi : P.at? pc = some (.qgate g rs))
    (lt : ∀ j, C.aregs (rs j) < w) (inj : Function.Injective fun j => C.aregs (rs j))
    (h : P.Runs Θ w (pc + 1) C t (after ⟨1, C.fp⟩ R) tot) :
    P.Runs Θ w pc C (.ask (.gate g) (fun j => C.aregs (rs j)) fun _ => t) R tot :=
  instr (s := perform (.gate g) _) hi <| by
    simp only [nextInstr, Control.root_C, lt, inj, implies_true, and_self, ite_true]
    exact .ask fun _ => .done ⟨_, _, _, rfl, by omega, h⟩

public theorem measure {d r : ℕ} {k : Bool → Comp Θ α} (hi : P.at? pc = some (.measure d r)) (lt : C.aregs r < w)
    (h : ∀ m, P.Runs Θ w (pc + 1) (C.setBit d m) (k m) (after ⟨1, C.fp⟩ R) tot) :
    P.Runs Θ w pc C (.ask .measure (C.aregs r) k) R tot :=
  instr (s := perform .measure _) hi <| by
    simp only [nextInstr, Control.root_C, lt, ite_true]
    exact .ask fun m => .done ⟨_, _, _, rfl, by omega, h m⟩

/-! ## The run on enough fuel -/

variable {T N : ℕ}

/-- A program that runs as `t` within `T` steps has, on fuel `T`, the shape of `t`. -/
public theorem rel_tree (h : P.Runs Θ w pc C t R) (hT : ∀ es a C' κ, t.Path es a → R a C' κ → κ.steps ≤ T) :
    Rel (fun l a => ∃ κ, l.2 ≤ κ ∧ R a l.1 κ) (P.tree Θ w pc C T) t := by
  obtain ⟨ht, f, hf⟩ := runs_iff.1 h
  rwa [tree_eq_of_steps_le (f := f) ((hf.total ht).of_path fun es l p =>
    (hf.path p).elim fun a ⟨p', κ, hκ, hr⟩ => hκ.1.trans (hT es a _ κ p' hr))]

/-- The same for a bound on the length and the steps. -/
public theorem rel_of_le {Q : α → Store → Prop}
    (h : P.Runs Θ w pc C t fun a D κ => Q a D ∧ P.length + κ.steps ≤ N) (hT : N ≤ T) :
    Rel (fun x a => Q a x.1 ∧ P.length + x.2.steps ≤ N) (P.tree Θ w pc C T) t :=
  (h.rel_tree fun _ _ _ _ _ ⟨_, steps⟩ => by omega).mono fun _ _ ⟨_, ⟨fewer, _⟩, result, steps⟩ => ⟨result, by omega⟩

/-- If the result is read off the last store, the run on enough fuel is `t`. -/
public theorem map_tree_eq {f : Store → α}
    (h : P.Runs Θ w pc C t fun a D κ => a = f D ∧ P.length + κ.steps ≤ N) (hT : N ≤ T) :
    (P.tree Θ w pc C T).map (f ·.1) = t :=
  rel_eq.1 (rel_map_left.2 ((h.rel_of_le hT).mono fun _ _ h => h.1.symm))

/-- A halted path at any fuel is a path of the computation the program runs as. -/
public theorem path_tree {f : ℕ} (h : P.Runs Θ w pc C t R) {es : Trace Θ} {l : Store × Cost}
    (p : (P.tree Θ w pc C f).Path es l) : ∃ a, t.Path es a ∧ ∃ κ, l.2 ≤ κ ∧ R a l.1 κ := by
  obtain ⟨f', hf, hf'⟩ := ((Control.Runs.eventually h).and (Filter.eventually_ge_atTop f)).exists
  exact hf.path (path_tree_mono p hf')

end Runs

end Crypto.Prog
