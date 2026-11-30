/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import Crypto.Words.Memory
import Crypto.Machine.Paths
import Crypto.Machine.State
import QL.Host.Rounds.Again
public import QL.Machine.Compose.Forward
public import QL.Host.Stacks.Rules
public import QL.Machine.Compose.Rename
public import QL.Machine.Compose.Sited
import QL.Machine.Text.Code
import QL.Machine.Compose.Deferred
public import QL.Machine.Runs.Clocked

/-! # How the host answers calls: a guest, coins, an oracle -/

public section

open scoped ENNReal

namespace QL.Tape

open Crypto Crypto.Comp Crypto.Asm Asm.Code
open Prog (Store wt wt_le_wt frameWords)

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {Z : Zone} {q : List Word} {n T S : ℕ}

theorem Returns.classical {A : Prog Ω Ξ} {t} (h : Returns A Θ q n t T S) : t.Classical :=
  h.runs.classical h.plain

theorem Returns.length {A : Prog Ω Ξ} {t} (h : Returns A Θ q n t T S) {es ws} (p : t.Path es ws) :
    ws.length = n := by
  obtain ⟨_, _, rfl, -⟩ := h.runs.all.path p
  exact length_readWords ..

/-! ## Guests -/

/-- A guest reads the words that lie at the address zero, is told their number, and returns as many as the counter
says. -/
abbrev onArea : Asm.Frame := ⟨.reg 6, .reg 7, .lit 0, .reg 6⟩

/-- The program `A`, which has no names, is run on the query. -/
@[expose] def closedC (A : Prog Empty Empty) : Code Ω Ξ := callClosed A onArea (.reg 11)

/-- The register `0` points behind the place of the result, the register `10` holds the width of a word. -/
@[expose] def readyC : Code Ω Ξ :=
  (point 0 6 ;; point 10 7 ;; whileNot (.eq (.reg 10) (.reg 11)) (inc 0 1 ;; dec 10 1)) ;; atom (.aset 10 (.lit 64))

section
variable {plain : Prop} {names : Ω → Prop}

theorem avoids_closedC {A : Prog Empty Empty} (h : plain → A.Classical) :
    (closedC A : Code Ω Ξ).Avoids plain names := by
  simpa [closedC]

theorem avoids_readyC : (readyC : Code Ω Ξ).Avoids plain names := avoids_of_hostFree rfl

end

theorem tame_closedC {A} : Tame 20 (closedC A : Code Ω Ξ) :=
  ⟨by simp [closedC, Code.pool, AOp.pool], by simp [closedC, Code.dests]⟩

theorem tame_readyC : Tame 20 (readyC : Code Ω Ξ) := .of_check rfl

/-! ## The names of a guest -/

section
variable {Ω' κ : Type}

variable (Ω Ω' κ) in
/-- The registers with the widths of the names of a guest; a name is handed on or answered on an occasion in `κ`. -/
structure Wiring : Type where
  wid : Ω' → ℕ × ℕ
  names : Ω' → Ω ⊕ κ

namespace Wiring

variable (x : Wiring Ω Ω' κ)

/-- The codes `c` answer. -/
@[expose] def site (c : κ → Code Ω Ξ) : Site Ω Ξ Ω' Empty where
  wid o := (.reg (x.wid o).1, .reg (x.wid o).2)
  emb := nofun
  h o := (x.names o).elim .same fun a => .code (c a)
  hq o := .qsame o.elim
  frame := onArea

/-- The names as the registers of `C` show them. -/
abbrev sig (C : Store) : QSig Ω' Empty := guestSig (fun o => (.reg (x.wid o).1, .reg (x.wid o).2)) nofun C

variable {x} {c : κ → Code Ω Ξ} {o : Ω'}

theorem of_code {c'} (h : (x.site c).h o = .code c') : ∃ a, x.names o = .inr a ∧ c' = c a := by
  cases e : x.names o <;> simp_all [site]

theorem of_same {o₀} (h : (x.site c).h o = .same o₀) : x.names o = .inl o₀ := by
  cases e : x.names o <;> simp_all [site]

theorem tame_site [Fintype Ω'] [DecidableEq Ω'] {r A ℓ n lv} (h : ∀ a, Tame r (c a)) :
    Tame r ({ x.site c with frame := ⟨.reg ℓ, .reg n, .lit 0, .reg lv⟩ : Site .. }.run A (.reg 11)) := by
  constructor
  · simp only [site, Code.pool, Pool.union_subset, Pool.fold_subset]
    refine ⟨⟨by simp [AOp.pool], fun o _ => ?_⟩, nofun⟩
    cases x.names o <;> simp [Code.pool, AOp.pool, (h _).pool]
  · simp only [site, Code.dests, Finset.union_subset_iff, Finset.biUnion_subset]
    exact ⟨fun o _ => by cases x.names o <;> simp [Code.dests, (h _).targets], nofun⟩

variable {ω ω' : Type} {Θ' : QSig Ω' Empty}

variable (x) in
/-- What is handed on is worth what `E` says, and the state `s` stays tied to that of `E`. -/
@[expose] def HandsOn (V : FnT (effSig Θ) ω) (τ τ' : ℝ≥0∞) (E : FnT (callSig Θ') ω') (φ : ω' → ℝ≥0∞) {σ : Type}
    (S : ω' → σ → ω → Prop) : Prop :=
  ∀ o o₀, x.names o = .inl o₀ → ∀ ν s μ (F : Store) i (Y : Store → ω' → ℝ≥0∞), S ν s μ →
    τ * Θ.callSteps (.inl o₀) + V ⟨.call o₀, readBits F.mem i _⟩
      (fun y => tiedBy S φ (Y (F.answered i (Θ.inW o₀) y)) s) μ ≤
    φ ν + (τ' * Θ'.callSteps (.inl o) + E ⟨o, readBits F.mem i _⟩ (fun y => Y (F.answered i (Θ'.inW o) y)) ν)

/-- What `S'` ties to `s'` is tied by `S` to an `s` that stands for `s'`. -/
theorem HandsOn.of_represents {V : FnT (effSig Θ) ω} {τ τ'} {E : FnT (callSig Θ') ω'} {φ} {σ σ' : Type}
    {S : ω' → σ → ω → Prop} {S' : ω' → σ' → ω → Prop} (h : x.HandsOn V τ τ' E φ S) (hV : V.Good ⊤)
    (stands : ∀ ν s' μ, S' ν s' μ → ∃ s, S ν s μ ∧ ∀ ν μ, S ν s μ → S' ν s' μ) : x.HandsOn V τ τ' E φ S' := by
  intro o o₀ named ν s' μ F i Y tied
  obtain ⟨s, tied, back⟩ := stands ν s' μ tied
  exact le_trans (add_le_add_right (hV.mono_apply _ (fun _ _ μ => iInf_mono fun ν => iInf_mono' fun tied =>
    ⟨back ν μ tied, le_rfl⟩) μ) _) (h o o₀ named ν s μ F i Y tied)

end Wiring

/-- The names that the host would answer are handed on. -/
abbrev Wiring.handed (x : Wiring Ω Ω' Ω) : Wiring Ω Ω' Empty := { x with names o := .inl ((x.names o).elim id id) }

variable [Fintype Ω'] [DecidableEq Ω'] {x : Wiring Ω Ω' Ω} {A : Prog Ω' Empty}

variable (x A) in
/-- The program `A` is run on the query. A name is handed on, or its calls are repeated behind the place of the
result. -/
@[expose] def nativeC : Code Ω Ξ := readyC ;; (x.site (call · (.reg 0))).run A (.reg 11)

theorem avoids_nativeC {plain names} (hA : plain → A.Classical) (kept : ∀ o o₀, x.names o = .inl o₀ → ¬names o₀) :
    (nativeC x A : Code Ω Ξ).Avoids plain names := by
  refine ⟨avoids_readyC, (⟨rfl, hA ·⟩), fun o => ?_, nofun⟩
  cases e : x.names o <;> simp [Wiring.site, e]
  exact kept _ _ e

theorem length_nativeC : (nativeC x A : Code Ω Ξ).length = A.length + (Fintype.card Ω' + 8) := by
  have bound o : ((x.site (Ξ := Ξ) (call · (.reg 0))).h o).length = 1 := by
    cases e : x.names o <;> simp [Wiring.site, e, Code.length]
  simp only [nativeC, Code.length, bound]
  simp [Wiring.site, Code.length, readyC, inc, dec]
  omega

theorem sited_nativeC : Sited (x.site (Ξ := Ξ) (call · (.reg 0))) (nativeC x) := .seq .const (.run _)

theorem tame_nativeC : Tame 20 (nativeC x A : Code Ω Ξ) :=
  tame_readyC.seq (Wiring.tame_site fun _ => .of_check rfl)

end

section
variable [Fintype Ω] [DecidableEq Ω] {wid : Ω → ℕ × ℕ} {A : Prog Ω Empty}

variable (wid A) in
/-- All calls of `A` are repeated. -/
abbrev relayC : Code Ω Empty := nativeC { wid, names := .inr } A

theorem avoids_relayC {plain names} (h : plain → A.Classical) : (relayC wid A).Avoids plain names :=
  avoids_nativeC h nofun

end

/-- `A` may toss coins. -/
abbrev lendC : Prog (Adjoin Empty) Empty → Code (Adjoin Empty) Empty := relayC fun _ => (11, 10)

/-! ## A guest that halts -/

private theorem Returns.guest {A : Prog Ω Ξ} {t B} {C : Store} (ret : Returns A Θ q n t T S)
    (mem : Lies C.mem B q) :
    A.Runs Θ 0 0 (C.guest B q.length q.length) t fun a D κ =>
      a = readWords D.mem (D.aregs 0) n ∧ κ.steps ≤ T ∧ κ.space ≤ S := by
  rw [Store.guest, mem]; exact ret.runs

theorem answers_closedC {A} {t : Comp noOracle (List Word)} (ret : Returns A _ q n t T S)
    (space : S + 20 * wt Z.far ≤ Z.hosted) :
    Z.Answers (closedC A) q n (nameless Θ t) (20 * (T + q.length + n + 1)) := by
  intro C ⟨h₆, h₇, zero, mem, lo, hi, far⟩ bnd
  have address := And.intro (Prog.awt_le_self (q.length + n)) (Prog.awt_mono (hi.le.trans far))
  rw [← fresh_zero (nameless Θ t)]
  have entry : onArea.Reads (.reg 11) C 0 q.length n 0 q.length := ⟨zero, h₆, h₇, rfl, h₆⟩
  refine (runs_closed_le (M := Z.foot) (T := q.length + n) entry (ret.guest mem) (by omega)
    (fun i _ => ⟨by omega, by omega⟩) fun _ _ _ ⟨_, _, _⟩ => Nat.cast_le.2 (by rw [Prog.wt_eq] at space; omega)).mono ?_
  rintro ws _ _ ⟨G, κ, ⟨rfl, steps, -⟩, rfl, cost⟩
  rw [Nat.zero_add]
  exact ⟨bnd, ⟨by simp, readWords_writeAt .., rfl, fun _ _ => rfl, fun a ha => writeAt_outside _ _ _ (.inl ha)⟩,
    by omega⟩

private theorem run_advance {C : Store} (cnt : C.aregs 10 = n) (zero : C.aregs 11 = 0) (hi : C.aregs 0 + n ≤ Z.far) :
    Z.Exec Θ (whileNot (.eq (.reg 10) (.reg 11)) (inc 0 1 ;; dec 10 1)) C (4 * n + 1) fun D => D.mem = C.mem ∧
      D.regs = C.regs ∧ D.aregs 0 = C.aregs 0 + n ∧ ∀ a, a ≠ 0 ∧ a ≠ 10 → D.aregs a = C.aregs a := by
  induction n generalizing C with
  | zero => exact .exit (cnt.trans zero.symm) ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | succ n ih =>
    refine .again (k₁ := 2) (by simp [cnt, zero])
      (.seq (.inc (by omega) (.dec ((ih (by simp [cnt]) (by simpa using zero) (by simp; omega)).mono ?_))))
    exact fun _ D ⟨mem, regs, far, keep⟩ => ⟨mem, regs, by simp [far]; omega, fun a ha => by simp [keep a ha, ha]⟩

/-- The registers for a guest whose calls are passed on are set in `D`; all else is as in `C`. -/
structure Readied (C : Store) (m : ℕ) (D : Store) : Prop where
  mem : D.mem = C.mem
  regs : D.regs = C.regs
  behind : D.aregs 0 = m
  width : D.aregs 10 = 64
  aregs : ∀ a, a ≠ 0 ∧ a ≠ 10 → D.aregs a = C.aregs a

theorem Readied.asked {C D m} (h : Readied C m D) (asked : Z.Asked C q n) : Z.Asked D q n :=
  { asked with
    written := (h.aregs 6 (by omega)).trans asked.written, cnt := (h.aregs 7 (by omega)).trans asked.cnt
    zero := (h.aregs 11 (by omega)).trans asked.zero, query := h.mem ▸ asked.query }

theorem Readied.wrote {C D E m a ws} (h : Readied C m D) (wrote : Wrote D a n ws E) : Wrote C a n ws E :=
  ⟨wrote.length, wrote.lies, wrote.regs.trans h.regs, fun r hr => (wrote.aregs r hr).trans (h.aregs r (by omega)),
    fun v hv => (wrote.below v hv).trans (congrFun h.mem v)⟩

theorem run_readyC {C} (h : Z.Asked C q n) (wide : 64 ≤ Z.far) :
    Z.Exec Θ readyC C (q.length + 5 * n + 4) (Readied C (q.length + n)) := by
  obtain ⟨h₆, h₇, zero, -, -, hi, far⟩ := h
  refine .seq (k₁ := q.length + 5 * n + 3) (.seq (.point h₆.le (.seq (.point (n := n) (by simp [h₇])
    ((run_advance (n := n) (by simp [h₇]) (by simpa using zero) (by simp [h₆]; omega)).mono ?_)))))
  intro _ D ⟨mem, regs, behind, keep⟩
  exact .le (.aset wide ⟨mem, regs, by simpa [h₆] using behind, rfl, fun a ha => by simp [keep a ha, ha]⟩)

/-- A guest whose calls are passed on; there are at most two names. -/
theorem answers_relayC [Fintype Ω] [DecidableEq Ω] {Θ : QSig Ω Empty} {wid : Ω → ℕ × ℕ} {A t}
    (ret : Returns A Θ q n t T S) (few : Fintype.card Ω ≤ 2) (one : ∀ o, wid o = (11, 10) ∨ wid o = (10, 11))
    (sig : ∀ C : Store, C.aregs 10 = 64 → C.aregs 11 = 0 →
      guestSig (fun o => (.reg (wid o).1, .reg (wid o).2)) nofun C = Θ) (wide : 64 ≤ Z.far)
    (space : S + 20 * wt Z.far ≤ Z.hosted) :
    Z.Answers (relayC wid A) q n t (20 * (T + q.length + n + 1)) := by
  refine fun C asked => .seq (k₁ := q.length + 5 * n + 4) ((run_readyC asked wide).mono fun _ D ready bnd => ?_)
  obtain ⟨h₆, h₇, zero, mem, lo, hi, far⟩ := ready.asked asked
  have same := sig D ready.width zero
  have widths (o) : Θ.inW o = 0 ∧ Θ.outW o = 64 ∨ Θ.inW o = 64 ∧ Θ.outW o = 0 := by
    rw [← same]
    exact (one o).imp (fun e => by simp [e, zero, ready.width]) fun e => by simp [e, zero, ready.width]
  have names : frameWords Θ.inW Θ.outW 0 q.length n ≤ wt 0 + wt q.length + wt n + 4 := by
    refine Nat.add_le_add_left ((Finset.sum_le_card_nsmul _ _ 2 fun o _ => ?_).trans (by simp; omega)) _
    obtain ⟨e, e'⟩ | ⟨e, e'⟩ := widths o <;> rw [e, e'] <;> decide
  have word (o) : InPlace Θ 0 o ∧ words (Θ.inW o) + words (Θ.outW o) ≤ 1 := by
    obtain ⟨e, e'⟩ | ⟨e, e'⟩ := widths o <;> simp [InPlace, e, e', words, wordBits]
  have entry : onArea.Enters _ nofun (.reg 11) D Θ 0 q.length n 0 q.length := ⟨⟨zero, h₆, h₇, rfl, h₆⟩, same⟩
  have site : Wiring.site ⟨wid, .inr⟩ (call · (.reg 0)) =
      forwardSite (fun o => (.reg (wid o).1, .reg (wid o).2)) 0 onArea fun _ => false :=
    congrArg (Site.mk _ _ _ · _) (funext nofun)
  rw [site]
  refine .congr ((runs_forwardSite (y := 0) (M := Z.foot) entry (by simpa using ready.behind)
    (fun o _ => word o) (fun _ => le_rfl) (ret.guest mem) (fun i _ => ⟨by omega, by omega⟩) fun _ _ κ ⟨_, _, _⟩ =>
      Nat.cast_le.2 ?space).mono ?_) (fresh_zero t)
  case space =>
    have frame := And.intro (wt_le_wt 0 Z.far) (And.intro (wt_le_wt q.length Z.far) (wt_le_wt n Z.far))
    have pos := Prog.wt_eq Z.far
    rw [Prog.hostCost_space, Cost.zero_space]
    omega
  rintro ws _ m ⟨G, κ, E, ⟨rfl, steps, -⟩, kept, rfl, time⟩
  have frame := And.intro (Prog.wt_le_succ 0) (And.intro (Prog.wt_le_succ q.length) (Prog.wt_le_succ n))
  rw [Prog.hostCost_steps, Cost.zero_steps] at time
  rw [Nat.zero_add] at *
  exact ⟨fun a => (kept.aregs a id).trans_le (bnd a), ready.wrote ⟨by simp, readWords_writeAt ..,
    funext fun d => kept.regs d id, fun a _ => kept.aregs a id, fun a ha =>
      (writeAt_outside _ _ _ (.inl ha)).trans (kept.mem a (by simp; omega))⟩, by omega⟩

/-! ## A guest that need not halt -/

/-- The invariant bounds the addresses, is kept by code with registers below `r` that keeps to the zone, and leaves room
for `N` steps of it. -/
structure Invariant.Admits (I : Invariant) (r : ℕ) (Z : Zone) (N : ℕ) : Prop where
  bound : ∀ D, I.Holds D → ∀ a, D.aregs a ≤ Z.far
  kept : ∀ D E, I.Holds D → Near (regsBelow r) (Set.Ico Z.lo Z.hi) D ⊤ E → Z.Bnd (decode E) → I.pool.Loaded E →
    I.Holds E
  room : ∀ D, I.Holds D →
    (D.fp + spaceBound (regsBelow r) (Z.far + 2 ^ 64 * N) (.Ico Z.lo Z.hi) + Z.hosted : ℕ) ≤ I.space

/-- A part of the zone, and fewer steps. -/
theorem Invariant.Admits.inside {I : Invariant} {r N N' lo hi} (h : I.Admits r Z N) (low : Z.lo ≤ lo) (high : hi ≤ Z.hi)
    (few : N' ≤ N) : I.Admits r { Z with lo, hi } N' := by
  refine ⟨h.bound, fun D E hD near => h.kept D E hD { near with mem v out := near.mem v fun hv => out ?_ },
    fun D hD => le_trans (Nat.cast_le.2 ?_) (h.room D hD)⟩
  · exact Set.Ico_subset_Ico low high hv
  · have : wt (Z.far + 2 ^ 64 * N') ≤ wt (Z.far + 2 ^ 64 * N) := Prog.wt_mono (by gcongr)
    have := Nat.mul_le_mul_left (regsBelow r).toRight.card this
    simp only [spaceBound, Nat.card_Ico]
    omega

section
variable {ω α : Type} {V : FnT (effSig Θ) ω} {τ : ℝ≥0∞} {post : Store → ω → ℝ≥0∞} {μ : ω} {I : Invariant} {r N k : ℕ}

/-- A part that halts. -/
theorem Zone.Run.value {c : Code Ω Ξ} {C t} {Y : α → ω → ℝ≥0∞}
    (h : Z.Run c C t k fun a E => ∀ μ, post E μ ≤ Y a μ) (hV : V.Good ⊤) (admits : I.Admits r Z N) (tame : Tame r c)
    (few : k ≤ N) : c.Value I V τ 0 C post μ (τ * k + val V t Y μ) := by
  refine .of_goes_text hV fun hp D hC hD => .of_runs hV
    (((hC ▸ h) fun _ => admits.bound D hD _).text hp (I.loaded D hD) rfl |>.mono ?_)
  rintro a E κ ⟨n, ⟨bnd, worth, steps⟩, time, loaded, near, space⟩ -
  refine ⟨(space Z.far (.Ico Z.lo Z.hi) (admits.bound D hD) (Finset.coe_Ico ..).ge).trans
    (le_trans ?_ (admits.room D hD)), 0, by omega, fun μ => (iInf_le _ (admits.kept D E hD
      { near with regs d out := near.regs d (mt (@tame.targets _) out)
                  aregs a out := near.aregs a (mt (@tame.targets _) out) } bnd loaded)).trans
    ((worth μ).trans le_add_self)⟩
  have : spaceBound c.dests (Z.far + 2 ^ 64 * n) (.Ico Z.lo Z.hi) ≤
      spaceBound (regsBelow r) (Z.far + 2 ^ 64 * N) (.Ico Z.lo Z.hi) := by
    unfold spaceBound
    gcongr
    exacts [tame.targets, tame.targets, Prog.wt_mono (by gcongr; omega)]
  exact (Nat.cast_add ..).ge.trans (Nat.cast_le.2 (Nat.add_le_add_right (Nat.add_le_add_left this _) _))

theorem Zone.Exec.value {c : Code Ω Ξ} {C} {y : ω → ℝ≥0∞} (h : Z.Exec Θ c C k fun E => ∀ μ, post E μ ≤ y μ)
    (hV : V.Good ⊤) (admits : I.Admits r Z N) (tame : Tame r c) (few : k ≤ N) :
    c.Value I V τ 0 C post μ (τ * k + y μ) := Zone.Run.value (Y := fun _ => y) h hV admits tame few

/-- A part that halts, and then any code. -/
theorem Zone.Exec.value_seq {c c' : Code Ω Ξ} {C} {y : ω → ℝ≥0∞}
    (h : Z.Exec Θ c C k fun E => ∀ μ, c'.Value I V τ 0 E post μ (y μ)) (hV : V.Good ⊤) (admits : I.Admits r Z N)
    (tame : Tame r c) (few : k ≤ N) : (c ;; c').Value I V τ 0 C post μ (τ * k + y μ) :=
  .seq_least (Exec.value (h.mono (fun _ _ rest μ => Value.least_le (rest μ)) le_rfl) hV admits tame few)

/-- One of two codes, as the test says. -/
theorem _root_.Crypto.Asm.Code.Value.either {c : Bool → Code Ω Ξ} {t : Test} {b C B} (hV : V.Good ⊤)
    (test : t.Holds C ↔ b = false) (h : (c b).Value I V τ 0 C post μ B) :
    (ite t (c false) (c true)).Value I V τ 0 C post μ (τ * (t.size + 1) + B) := by
  cases b
  · exact (h.ite_pos hV (test.2 rfl)).le (by gcongr; exact le_self_add)
  · exact (Value.ite_neg hV (by simp [test]) (by simpa using h.later hV 1)).le (by rw [mul_add, mul_one, add_assoc])

end

/-- The code `c` answers the query `q`, and this is worth `o Y` if the answer is worth `Y`; nothing is claimed of an
answer that does not have `n` words. The code itself makes at most `k` steps; guests that need not halt take the space
`e`. -/
@[expose] def Zone.Gives {ω : Type} (Z : Zone) (c : Code Ω Ξ) (q : List Word) (n : ℕ) (V : FnT (effSig Θ) ω)
    (τ : ℝ≥0∞) (o : (List Word → ω → ℝ≥0∞) → ω → ℝ≥0∞) (k : ℕ) (e : ℕ∞) : Prop :=
  ∀ C post (I : Invariant) r Y μ, Z.Asked C q n → 20 ≤ r → I.Admits r Z k →
    (∀ D, I.Holds D → (D.fp + Z.hosted : ℕ) + e ≤ I.space) → (∀ ws, ws.length ≠ n → Y ws = ⊤) →
    (∀ ws E μ, Wrote C q.length n ws E → (∀ v, Z.hi ≤ v → E.mem v = C.mem v) → post E μ ≤ Y ws μ) →
    c.Value I V τ 0 C post μ (o Y μ)

theorem Zone.Gives.mono {ω : Type} {c : Code Ω Ξ} {V : FnT (effSig Θ) ω} {τ o o' k k' e e'}
    (h : Z.Gives c q n V τ o k e) (le : ∀ Y μ, o Y μ ≤ o' Y μ) (hk : k ≤ k') (he : e ≤ e') :
        Z.Gives c q n V τ o' k' e' :=
  fun C post I r Y μ asked many admits room bad good => (h C post I r Y μ asked many (admits.inside le_rfl le_rfl hk)
    (fun D hD => (add_le_add_right he _).trans (room D hD)) bad good).le (le ..)

/-- The code `c` answers the query `q` as `t` does, for the price of `k` steps. -/
@[expose] def Zone.Finishes (Z : Zone) (c : Code Ω Ξ) (q : List Word) (n : ℕ) (t : Comp Θ (List Word)) (k : ℕ) :
    Prop := ∀ (ω : Type) (V : FnT (effSig Θ) ω) (τ : ℝ≥0∞), V.Good ⊤ →
  Z.Gives c q n V τ (fun Y μ => τ * k + val V t Y μ) k 0

theorem Zone.Answers.le {c : Code Ω Ξ} {t : Comp Θ (List Word)} {k k'} (h : Z.Answers c q n t k) (hk : k ≤ k') :
    Z.Answers c q n t k' := fun C asked => (h C asked).le

theorem Zone.Finishes.le {c : Code Ω Ξ} {t : Comp Θ (List Word)} {k k'} (h : Z.Finishes c q n t k) (hk : k ≤ k') :
    Z.Finishes c q n t k' := fun ω V τ hV => (h ω V τ hV).mono (fun _ _ => by gcongr) hk le_rfl

theorem Zone.Answers.finishes {c : Code Ω Ξ} {t : Comp Θ (List Word)} {k} (h : Z.Answers c q n t k)
    (tame : Tame 20 c) : Z.Finishes c q n t k := fun _ _ _ hV C _ _ _ _ _ asked many admits _ _ good =>
  (((h C asked).inside (Z := Z) le_rfl le_rfl).mono fun ws E r μ => good ws E μ r.1
    fun v hv => r.2 v (.inr hv)).value hV admits
    (tame.mono many) le_rfl

/-! ## The native call -/

section
variable {Ω' ω ω' : Type} {Θ' : QSig Ω' Empty} {V : FnT (effSig Θ) ω} {E : FnT (callSig Θ') ω'} {τ : ℝ≥0∞}

/-- The value of the run of `A` on the words `q`, told their number, in the space `S`, if its calls are worth `E` and
the first `n` words of its result are worth `Y`; `T` ties the state of `E` to the one outside. -/
@[expose] noncomputable def ran (E : FnT (callSig Θ') ω') (τ : ℝ≥0∞) (S : ℕ∞) (T : ω' → ω → Prop) (A : Prog Ω' Empty)
    (q : List Word) (n : ℕ) (Y : List Word → ω → ℝ≥0∞) (μ : ω) : ℝ≥0∞ :=
  ⨅ (ν) (_ : T ν μ) (B) (_ : Goes (byCalls E) τ (fun D ν => ⨆ (μ) (_ : T ν μ), Y (readWords D.mem (D.aregs 0) n) μ) S 0
    A (Store.start [q.length] q).forget ν B), B

theorem Goes.ran_le {S} {T : ω' → ω → Prop} {A q n Y ν μ B} (tied : T ν μ)
    (h : Goes (byCalls E) τ (fun D ν => ⨆ (μ) (_ : T ν μ), Y (readWords D.mem (D.aregs 0) n) μ) S 0 A
      (Store.start [q.length] q).forget ν B) : ran E τ S T A q n Y μ ≤ B := iInf₂_le_of_le ν tied (iInf₂_le B h)

theorem ran_le (hE : E.Good ⊤) {S} {T : ω' → ω → Prop} {A q n Y Y' c}
    (le : ∀ ws μ, Y ws μ ≤ c + Y' ws μ) (μ) : ran E τ S T A q n Y μ ≤ c + ran E τ S T A q n Y' μ := by
  simp only [ran, ENNReal.add_iInf]
  exact iInf₂_mono fun ν _ => le_iInf₂ fun B run => iInf₂_le _ (run.of_le (good_byCalls hE) (fun _ _ =>
    iSup₂_le fun μ tied => (le ..).trans (add_le_add_right (by exact le_iSup₂_of_le μ tied le_rfl) c)) le_rfl)

/-- The native call of `A`, which need not halt. A step costs `τ'` in place of `τ`; calls that are repeated have a word
one way and nothing the other way, and take two steps more. -/
theorem gives_nativeC [Fintype Ω'] [DecidableEq Ω'] {x : Wiring Ω Ω' Ω} {A : Prog Ω' Empty} {S T τ₀ τ'}
    (hV : V.Good ⊤) (hE : E.Good ⊤) (space : 20 * wt Z.far ≤ Z.hosted)
    (handed : x.handed.HandsOn V τ τ₀ E 0 fun ν (_ : Unit) μ => T ν μ) (le : τ ≤ τ₀ ∧ τ₀ ≤ τ')
    (repeated : ∀ o o₀, x.names o = .inr o₀ → τ₀ + τ * 2 ≤ τ' ∧ (Θ'.outW o = 0 ∨ Θ'.inW o = 0) ∧
      words (Θ.inW o₀) + words (Θ.outW o₀) ≤ 1 ∧ words (Θ'.inW o) ≤ 1)
    (widths : ∀ D : Store, D.aregs 10 = 64 → D.aregs 11 = 0 → x.sig D = Θ')
    (few : frameWords Θ'.inW Θ'.outW 0 0 0 ≤ 13) (wide : 64 ≤ Z.far) : Z.Gives (nativeC x A) q n V τ
      (fun Y μ => τ * (25 * (q.length + n + 1) : ℕ) + ran E τ' S T A q n Y μ) (25 * (q.length + n + 1)) S := by
  intro C post I r Y μ asked many admits spare _ good
  have frame : frameWords Θ'.inW Θ'.outW 0 q.length n ≤ wt q.length + wt n + 11 := by
    simp only [frameWords, Prog.wt_eq_one (show 0 < _ by decide)] at few ⊢
    omega
  let y := τ * Prog.entryCost Θ'.inW Θ'.outW 0 q.length n 0 q.length + τ
  refine .le (Zone.Exec.value_seq (y := fun μ => y + ran E τ' S T A q n Y μ) ((run_readyC asked wide).mono
    (fun _ C' ready μ => ?_) le_rfl) hV admits (tame_readyC.mono many) (by omega)) ?_
  · obtain ⟨h₆, h₇, zero, query, lo, hi, far⟩ := ready.asked asked
    let tie ν (D : Store) μ := (D.regs = C'.regs ∧ D.aregs = C'.aregs ∧ ∀ v ≠ q.length + n, D.mem v = C'.mem v) ∧ T ν μ
    replace handed := handed.of_represents (S' := tie) hV fun _ _ _ tied => ⟨(), tied.2, fun _ _ => .intro tied.1⟩
    have written D a (ws : List Word) (inside : a + ws.length ≤ q.length + n + 1) (holds : I.Holds D) :
        I.Holds (D.write a ws) := admits.kept D _ holds ((Near.refl fun _ => le_top).write fun i hi =>
      ⟨by omega, by omega⟩) (fun _ => admits.bound D holds _) (I.loaded D holds).write
    simp only [ran, ENNReal.add_iInf]
    refine .of_iInf₂ fun ν tied => .of_iInf₂ fun B guest => .of_holds fun D₀ _ held => .le (Value.host
      (Z' := ⟨I.pool, ⨆ D : {D // I.Holds D}, D.1.fp, I.Holds, I.loaded, fun D h => le_iSup_of_le ⟨D, h⟩ le_rfl⟩)
      (space := S) (X := fun D ν => ⨆ (μ) (_ : T ν μ), Y (readWords D.mem (D.aregs 0) n) μ) hV
      ⟨⟨zero, h₆, h₇, rfl, h₆⟩, widths _ ready.width zero⟩ rfl ?_ (fun _ => id)
      (fun o _ own D u => written D _ _ ?_) (fun D ws len => written D _ ws (by omega))
      (le.1.trans le.2) ⟨⟨rfl, rfl, fun _ _ => rfl⟩, tied⟩ (fun o _ own u ν D μ Y tied => ?_)
      (fun o o₀ own ν D μ F i Y tied => (handed o o₀ (by simp only [Wiring.of_same own]; rfl) ν D μ F i Y tied).trans
        (by gcongr; exact le.2))
      (Goes.of_le (good_byCalls hE) (x := τ)
        ((congrArg (fun l => (Store.start [q.length] l).forget) query).symm ▸ guest :) (fun _ _ => le_rfl) le_rfl)
      ?_) (by simp only [y, Pi.zero_apply, zero_add, add_assoc, le_refl])
    · have : Nonempty {D // I.Holds D} := ⟨⟨D₀, held⟩⟩
      have query := Prog.wt_le_wt q.length Z.far
      have answer := Prog.wt_le_wt n Z.far
      have one := Prog.one_le_wt Z.far
      rw [ENat.add_iSup, ENat.iSup_add]
      refine iSup_le fun D => le_trans ?_ (spare D D.2)
      rw [add_assoc, add_comm, ← Nat.cast_add]
      exact add_le_add_left (Nat.cast_le.2 (by omega)) _
    · obtain ⟨o₀, named, -⟩ := Wiring.of_code own
      have := (repeated o o₀ named).2.2.2
      rw [length_toWords]
      omega
    · obtain ⟨o₀, named, rfl⟩ := Wiring.of_code own
      obtain ⟨dear, place, short, brief⟩ := repeated o o₀ named
      let F := D.write (0 + q.length + n) (toWords u)
      have zero : F.aregs 0 = 0 + q.length + n := (congrFun tied.1.2.1 0).trans (ready.behind.trans (by simp))
      refine ⟨_, .call_of_keeps hV zero fun E a _ => written E _ _ (by rw [length_toWords]; omega), ?_⟩
      have paid := handed o o₀ (by simp only [named]; rfl) ν D μ F (0 + q.length + n)
        (fun E => Y (E.result _)) tied
      have back (y) : (F.answered (0 + q.length + n) (Θ'.inW o) y).result (Θ'.outW o) = y :=
        Store.result_answered (place.imp_right fun none => zero.trans (congrArg (_ + words ·) none).symm) y
      simp only [back] at paid
      rw [show readBits F.mem (0 + q.length + n) (Θ'.inW o) = u from readBits_writeAt ..] at paid
      have stays (a : BitVec (Θ.outW o₀)) ν μ (h : tie ν D μ) : tie ν (F.answered (0 + q.length + n) (Θ.inW o₀) a) μ :=
        ⟨⟨h.1.1, h.1.2.1, fun v hv => (writeAt_outside _ _ _ (by rw [length_toWords]; omega)).trans
          ((writeAt_outside _ _ _ (by rw [length_toWords]; omega)).trans (h.1.2.2 v hv))⟩, h.2⟩
      have one : τ ≤ τ * Θ'.callSteps (.inl o) := le_mul_of_one_le_right' (Nat.one_le_cast.2 (Nat.le_add_left ..))
      refine (add_le_add_right (add_le_add_right (hV.le_apply ⟨.call o₀, _⟩ _ _ τ (fun a _ μ => add_le_add_right
        (iInf_mono fun ν => iInf_mono' fun h => ⟨stays a ν μ h, le_rfl⟩) τ) μ) _) _).trans ?_
      rw [add_left_comm _ τ]
      refine (add_le_add_right (add_le_add one paid) _).trans ?_
      grw [← dear]
      exact le_of_eq (by simp only [Pi.zero_apply]; ring)
    · rintro _ D μ G ⟨⟨regs, aregs, kept⟩, tied⟩
      rw [Nat.zero_add]
      exact le_add_left <| le_iSup₂_of_le μ tied (good _ _ μ (ready.wrote ⟨length_readWords .., lies_writeAt .., regs,
        fun a _ => congrFun aregs a, fun v hv => (writeAt_outside _ _ _ (.inl hv)).trans (kept v (by omega))⟩)
        fun v hv => (writeAt_outside _ _ _ (.inr (by simp; omega))).trans
          ((kept v (by omega)).trans (congrFun ready.mem v)))
  · have := Prog.wt_le_succ q.length
    have := Prog.wt_le_succ n
    rw [← add_assoc, ← add_assoc, ← mul_add, ← mul_add_one, ← Nat.cast_add, ← Nat.cast_add_one]
    exact add_le_add_left (mul_le_mul_right (Nat.cast_le.2 (by rw [Prog.entryCost]; omega)) τ) _

end

/-- The first `n` words of the result of `A` on `q` if it halts within `T` steps and `S` words, else `n + 1` words. -/
@[expose] noncomputable def tried (A : Prog Ω Empty) (Θ : QSig Ω Empty) (q : List Word) (n T S : ℕ) :
    Comp Θ (List Word) :=
  (bounded Θ S T T (.root A 0 id 0 (Store.start [q.length] q).forget)).map fun o =>
    o.elim (.replicate (n + 1) 0) fun G => readWords G.mem (G.aregs 0) n

/-- The given program is tried on the query, in the space that is left. -/
private theorem finishes_lendC {A} (hA : A.Classical) (wide : 64 ≤ Z.far)
    (space : S + Z.hi + 20 * wt Z.far ≤ Z.hosted) :
    Z.Finishes (lendC A) q n (tried A Arity.empty.withCoin.qsig q n T (S + q.length))
      (30 * (T + q.length + n + 1)) := by
  intro ω V τ hV C post I r Y μ asked many admits spare bad good
  have hi := asked.hi
  refine .le (gives_nativeC (Z := { Z with hosted := Z.hosted - (S + q.length) }) (S := (S + q.length : ℕ)) (T := Eq)
    (τ' := τ * 3) (E := callsOf V) hV (.of_apply fun q => hV.le_apply ⟨.call q.1, q.2⟩) (by dsimp only; omega) ?_
    ⟨le_rfl, le_mul_of_one_le_right' (by norm_num)⟩
    (by rintro (_ | ⟨⟨⟩⟩) _ ⟨⟩; exact ⟨le_of_eq (by ring), .inr rfl, le_rfl, zero_le⟩) (fun D ten zero => ?_)
        (by decide) wide C post
    I r Y μ { asked with } many ⟨admits.bound, admits.kept, fun D hD => le_trans (Nat.cast_le.2 ?_)
      ((admits.inside (N' := 25 * (q.length + n + 1)) le_rfl le_rfl (by omega)).room D hD)⟩
          (fun D hD => le_trans ?_ (spare D hD)) bad good) ?_
  · rintro _ _ ⟨⟩ _ _ _ F i Y rfl
    exact le_add_left (add_le_add_right (hV.mono_apply ⟨.call _, _⟩
      (fun _ _ μ => by exact iInf₂_le_of_le μ rfl (zero_add _).le) _) _)
  · refine Callee.textArity_qsig ?_ ?_ <;> rintro (_ | ⟨⟨⟩⟩)
    exacts [zero, ten]
  · exact Nat.add_le_add_left (Nat.sub_le ..) _
  · exact_mod_cast (by dsimp only; omega)
  · refine (add_le_add_right (Goes.ran_le (ν := μ) rfl fun _ _ _ _ =>
      runValue_le_bounded (f := T) (T := T) hV hA.root) _).trans ?_
    beta_reduce
    rw [tried, val_map, ← add_assoc, mul_assoc, ← mul_add]
    refine add_le_add (mul_le_mul_right (by norm_cast; omega) τ) (val_mono hV (fun _ o _ μ => ?_) μ)
    cases o
    exacts [(congrFun (bad _ (by simp)) μ).ge, by simp]

/-! ## Coins and an oracle -/

/-- As many coins as the counter says. -/
@[expose] def coinsC : Code (Adjoin Ω) Empty :=
  point 9 6 ;; point 10 7 ;; whileNot (.eq (.reg 10) (.reg 11)) (call none (.reg 9) ;; inc 9 1 ;; dec 10 1)

theorem tame_coinsC : Tame 20 (coinsC : Code (Adjoin Ω) Empty) := .of_check rfl

private theorem run_coins (ar : Arity Ω Empty) {C : Store} (cnt : C.aregs 10 = n) (zero : C.aregs 11 = 0)
    (lo : Z.lo ≤ C.aregs 9) (hi : C.aregs 9 + n ≤ Z.hi) (far : Z.hi ≤ Z.far) :
    Z.Run (whileNot (.eq (.reg 10) (.reg 11)) (call none (.reg 9) ;; inc 9 1 ;; dec 10 1)) C (coinWords ar n)
      (6 * n + 1) (Wrote C (C.aregs 9) n) := by
  induction n generalizing C with
  | zero => exact .exit (cnt.trans zero.symm) ⟨rfl, .nil, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ n ih =>
    refine .congr (.round (k₁ := 4) (f := fun a : Word => (coinWords ar n).map (a :: ·)) (by simp [cnt, zero])
      (.last (k₁ := 2) (.call lo (by simp [words, wordBits]; omega) (by simp [words, wordBits]) fun r => ?_)))
      (congrArg₂ (ITree.ask _) (Subsingleton.elim ..) rfl)
    rw [show C.answered (C.aregs 9) _ r = C.write (C.aregs 9) [r] by simp [Store.answered, toWords_single]]
    refine .seq (.inc (by simp; omega)
      (.dec (.map ((ih (by simp [cnt]) (by simpa using zero) (by simp; omega) (by simp; omega)).mono ?_))))
    intro ws D ⟨len, lies, regs, keep, below⟩
    exact ⟨by simp [len], lies_cons.2 ⟨by simpa using below (C.aregs 9) (by simp), by simpa using lies⟩, regs,
      fun a ha => by simp [keep a ha, ha], fun a ha => by simp [below a (by simp; omega), ha.ne]⟩

theorem answers_coinsC (ar : Arity Ω Empty) : Z.Answers coinsC q n (coinWords ar n) (20 * (q.length + n + 1)) := by
  intro C ⟨h₆, h₇, zero, _, lo, hi, far⟩
  refine .seq (.point h₆.le (.seq (.point (n := n) (by simp [h₇])
    ((run_coins (n := n) ar (by simp [h₇]) (by simpa using zero) (by omega) (by simp [h₆]; omega) far).mono ?_))))
  intro ws D ⟨len, lies, regs, keep, below⟩
  exact ⟨len, by simpa [h₆] using lies, regs, fun a ha => by simp [keep a ha, ha], by simpa [h₆] using below⟩

theorem answers_call {o : Ω} {x : BitVec (Θ.inW o)} :
    Z.Answers (call o (.reg 11)) (toWords x) (words (Θ.outW o)) ((perform (.call o) x).map toWords)
      (20 * ((toWords x).length + words (Θ.outW o) + 1)) := by
  intro C ⟨_, _, zero, mem, lo, hi, _⟩
  have query : readBits C.mem (C.aregs 11) (Θ.inW o) = x := by
    rw [zero, readBits, ← length_toWords x, mem, wordsBits_toWords]
  rw [length_toWords] at *
  refine query ▸ .map (.call (by omega) (by omega) (by omega) fun r => ?_)
  rw [zero, Store.answered, Nat.zero_add]
  exact ⟨length_toWords r, readWords_writeAt .., rfl, fun _ _ => rfl, fun a ha => writeAt_outside _ _ _ (.inl ha)⟩

/-! ## Codes that answer calls to the outside -/

/-- The code that answers calls to the outside: of kind `false`, of kind `true`. -/
abbrev Ext (Ω : Type) (Ξ : Type := Empty) : Type 1 := Bool → Code Ω Ξ

/-- The code `xc` answers as `X` says, in the space `S`, a copy of the query aside; it need not halt. -/
structure Lends (xc : Ext Ω Ξ) (X : Outside Θ) (S : ℕ) : Prop where
  tame : ∀ b, Tame 20 (xc b)
  finishes : ∀ (Z : Zone) b q n, X.ok b q n → 64 ≤ Z.far → S + Z.hi + 20 * wt Z.far ≤ Z.hosted →
    Z.Finishes (xc b) (pack q) n (X.run b q n) (30 * (X.time b q n + (pack q).length + n + 1))

/-- Kind `true`: the program `A`. -/
@[expose] def extDet (A : Prog Empty Empty) : Ext Empty := fun b => bif b then closedC A else skip

/-- Kind `false`: coins; kind `true`: the program `A`, which need not halt. -/
@[expose] def extLend (A : Prog (Adjoin Empty) Empty) : Ext (Adjoin Empty) := fun b => bif b then lendC A else coinsC

/-- The coin among the names of a program with an oracle. -/
@[expose] def coinName (W : ℕ) : Arity.empty.withCoin.qsig.Hom (Machine.askSig W) where
  call _ := none
  qcall := id
  inW_eq | none => rfl
  outW_eq | none => rfl
  a_eq := nofun
  b_eq := nofun

/-- Kind `false`: coins if the query is empty, else the program `A`; kind `true`: the oracle. -/
@[expose] def extOracle (A : Prog (Adjoin Empty) Empty) : Ext Machine.Names := fun b =>
  bif b then call (some none) (.reg 11)
  else (ite (.eq (.reg 6) (.reg 11)) (extLend A false) (extLend A true)).mapNames (fun _ => none) id

theorem classical_extDet {A} (h : A.Classical) : ∀ b, (extDet A b).Classical
  | false => trivial
  | true => avoids_closedC fun _ => h

theorem classical_extLend {A} (h : A.Classical) : ∀ b, (extLend A b).Classical
  | false => avoids_of_hostFree rfl
  | true => avoids_relayC fun _ => h

theorem classical_extOracle {A} (h : A.Classical) : ∀ b, (extOracle A b).Classical
  | false => .mapNames _ _ (c := ite _ (extLend A false) (extLend A true)) ⟨classical_extLend h _,
    classical_extLend h _⟩
  | true => id

theorem length_extDet (A) : (extDet A false).length + (extDet A true).length ≤ 500 + A.length := by
  simp [extDet, closedC, Code.length]

theorem length_extLend (A) : (extLend A false).length + (extLend A true).length ≤ 500 + A.length := by
  simp [extLend, length_nativeC, coinsC, inc, dec, Code.length]
  omega

theorem length_extLend_tame (A : Prog (Adjoin Empty) Empty) :
    (extLend A.tame false).length + (extLend A.tame true).length ≤ 500 + A.length :=
  (length_extLend ..).trans (Nat.add_le_add_left A.length_tame_le _)

theorem length_extDet_tame (A : Prog Empty Empty) :
    (extDet A.tame false).length + (extDet A.tame true).length ≤ 500 + A.length :=
  (length_extDet _).trans (Nat.add_le_add_left A.length_tame_le _)

theorem length_extOracle (A) : (extOracle A false).length + (extOracle A true).length ≤ 500 + (10 + A.length) := by
  have := length_extLend A
  simp only [extOracle, cond, length_mapNames, Code.length, Test.size]; omega

/-- A guest needs room for a copy of its input. -/
private theorem Zone.Answers.of_copy {c : Code Ω Ξ} {t : Comp Θ (List Word)} {k}
    (h : S + q.length + 20 * wt Z.far ≤ Z.hosted → Z.Answers c q n t k)
    (space : S + Z.hi + 20 * wt Z.far ≤ Z.hosted) : Z.Answers c q n t k :=
  fun C asked => h (by have := asked.hi; omega) C asked

theorem lends_det {A : Prog Empty Empty} {X : Outside noOracle} (h : ∀ b q n, X.ok b q n → b = true ∧
    Returns A _ (pack q) n (X.run b q n) (X.time b q n) (S + (pack q).length)) :
    Lends (extDet A) X S := by
  refine ⟨fun | false => .skip | true => tame_closedC, fun Z b q n ok _ space => ?_⟩
  obtain ⟨rfl, ret⟩ := h b q n ok
  exact nameless_self (X.run true q n) ▸
    ((Zone.Answers.of_copy (answers_closedC ret) space).le (by omega)).finishes tame_closedC

/-- The code `host A` runs the program `A` on the query and passes its calls on. -/
structure RunsGuest (Θ : QSig Ω Empty) (host : Prog Ω Empty → Code Ω Empty) : Prop where
  tame : ∀ A, Tame 20 (host A)
  classical : ∀ A, A.Classical → (host A).Classical
  length : ∀ A, (host A).length ≤ 20 + A.length
  answers : ∀ {A} {Z : Zone} {q n t T S}, Returns A Θ q n t T S → 64 ≤ Z.far →
    S + 20 * wt Z.far ≤ Z.hosted → Z.Answers (host A) q n t (20 * (T + q.length + n + 1))

theorem runsGuest_closedC : RunsGuest noOracle closedC :=
  ⟨fun _ => tame_closedC, fun _ h => avoids_closedC fun _ => h, fun _ => by simp [closedC, Code.length],
    fun {_ _ _ _ t _ _} ret _ space => nameless_self t ▸ answers_closedC ret space⟩

theorem runsGuest_relayC [Fintype Ω] [DecidableEq Ω] {Θ : QSig Ω Empty} {wid : Ω → ℕ × ℕ}
    (few : Fintype.card Ω ≤ 2) (one : ∀ o, wid o = (11, 10) ∨ wid o = (10, 11))
    (sig : ∀ C : Store, C.aregs 10 = 64 → C.aregs 11 = 0 →
      guestSig (fun o => (.reg (wid o).1, .reg (wid o).2)) nofun C = Θ) : RunsGuest Θ (relayC wid) :=
  ⟨fun _ => tame_nativeC, fun _ h => avoids_relayC fun _ => h, fun _ => by simp [length_nativeC]; omega,
    fun ret => answers_relayC ret few one sig⟩

theorem RunsGuest.lends {Θ : QSig Ω Empty} {host} (hosting : RunsGuest Θ host) {A : Bool → Prog Ω Empty} {X : Outside Θ}
    (h : ∀ b q n, X.ok b q n → Returns (A b) Θ (pack q) n (X.run b q n) (X.time b q n) (S + (pack q).length)) :
    Lends (fun b => host (A b)) X S :=
  ⟨fun _ => hosting.tame _, fun _ b q n ok wide space =>
    ((Zone.Answers.of_copy (hosting.answers (h b q n ok) wide) space).le (by omega)).finishes (hosting.tame _)⟩

theorem lends_coin {A : Prog (Adjoin Empty) Empty} {X : Outside Arity.empty.withCoin.qsig} (hA : A.Classical)
    (coin : ∀ q n, X.ok false q n → X.run false q n = coinWords Arity.empty n) (h : ∀ q n, X.ok true q n →
      X.run true q n = tried A _ (pack q) n (X.time true q n) (S + (pack q).length)) : Lends (extLend A) X S :=
  ⟨fun | false => tame_coinsC | true => tame_nativeC, fun
    | _, false, q, n, ok => fun _ _ => coin q n ok ▸ ((answers_coinsC _).le (by omega)).finishes tame_coinsC
    | _, true, q, n, ok => fun wide space => h q n ok ▸ finishes_lendC hA wide space⟩

theorem Tame.mapNames {Ω' : Type} {c : Code Ω Empty} {r : ℕ} (h : Tame r c) (f : Ω → Ω') :
    Tame r (c.mapNames f id) :=
  ⟨(pool_mapNames ..).symm ▸ h.pool, (dests_mapNames ..).symm ▸ h.targets⟩

/-- The names are changed. -/
theorem Zone.Gives.mapNames {Ω' ω : Type} {Θ : QSig Ω Empty} {Θ' : QSig Ω' Empty} (φ : Θ.Hom Θ') {Z : Zone}
    {V : FnT (effSig Θ') ω} {c q n τ o k e} (hV : V.Good ⊤) (h : Z.Gives c q n (pulled φ V) τ o k e) :
    Z.Gives (c.mapNames φ.call id) q n V τ o k e := by
  intro C post I r Y μ asked many admits spare bad good
  refine .of_goes_text hV fun hp D shown hD => ?_
  rw [show (c.mapNames φ.call id).emit 0 .nil = _ from text_mapNames φ.call c,
    show id = φ.qcall from funext nofun]
  exact ((h C post I r Y μ asked many admits spare bad good).goes_text
    (pool_mapNames .. ▸ hp) shown hD fun _ _ hE => iInf_le _ hE).mapNames hV

theorem Zone.Finishes.mapNames {Ω' : Type} {Θ : QSig Ω Empty} {Θ' : QSig Ω' Empty} (φ : Θ.Hom Θ') {Z : Zone} {c q n t k}
    (h : Z.Finishes c q n t k) : Z.Finishes (c.mapNames φ.call id) q n (mapNames φ t) k := fun ω V τ hV => by
  simpa only [val_pulled] using Gives.mapNames φ hV (h ω _ τ (good_pulled φ hV))

/-- The empty query is answered by `xc false`, any other by `xc true`. -/
theorem Zone.Finishes.byQuery {xc : Ext Ω Ξ} {q : List Bool} {t : Comp Θ (List Word)} {k}
    (h : Z.Finishes (xc (q ≠ [])) (pack q) n t k) :
    Z.Finishes (ite (.eq (.reg 6) (.reg 11)) (xc false) (xc true)) (pack q) n t (k + 2) := by
  intro ω V τ hV C post I r Y μ asked many admits spare bad good
  refine .le (.either hV ?_
    (h ω V τ hV C post I r Y μ asked many (admits.inside le_rfl le_rfl le_self_add) spare bad good))
    (le_of_eq (by push_cast [Test.size]; ring))
  simp [asked.written, asked.zero, length_pack, ← List.length_eq_zero_iff]; omega

/-- Calls of kind `false` are answered as `Y` says, the empty query by coins; calls of kind `true` by the oracle. -/
theorem lends_oracle {L : ℕ} {A} {Y : Outside Arity.empty.withCoin.qsig} {X : Outside (Machine.askSig (64 * L))}
    (hY : Lends (extLend A) Y S) (low : ∀ q n, X.ok false q n → Y.ok (q ≠ []) q n ∧
      X.run false q n = mapNames (coinName _) (Y.run (q ≠ []) q n) ∧ X.time false q n = Y.time (q ≠ []) q n + 1)
    (h : ∀ q n, X.ok true q n → q.length = 64 * L ∧ n = L ∧
      X.run true q n = (perform (.call (some none)) (Common.word (64 * L) q)).map toWords) :
    Lends (extOracle A) X S := by
  refine ⟨fun | false => ((hY.tame false).ite (hY.tame true)).mapNames _ | true => .of_check rfl, fun
    | Z, false, q, n, ok => fun wide space => ?_
    | Z, true, q, n, ok => fun _ _ => ?_⟩
  · obtain ⟨ok, run, time⟩ := low q n ok
    exact run ▸ ((hY.finishes Z _ q n ok wide space).byQuery.le (by omega)).mapNames (coinName _)
  obtain ⟨len, rfl, run⟩ := h q n ok
  have ans := answers_call (Z := Z) (Θ := Machine.askSig (64 * n)) (o := some none) (x := Common.word (64 * n) q)
  rw [show words ((Machine.askSig (64 * n)).outW (some none)) = n from words_mul n] at ans
  rw [run, ← word_eq_pack, len]
  exact (ans.le (by omega)).finishes (.of_check rfl)

end QL.Tape
