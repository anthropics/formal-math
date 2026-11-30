/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Hosting.Registers
public import CryptoConsistency.Languages.Arities
public import CryptoConsistency.Strings.Outputs
public import Crypto.Asm.Metered
import Crypto.Asm.HostText
import Crypto.Asm.Lift

/-! # The host: a prologue, the call of a guest, an epilogue

The guest of `host` need not halt, and `tracks_host` bounds steps or space according to the meter `μ`. The prologue
loads the registers (`Lengths.load`), possibly after an algorithm has changed input and level (`Hosting/Feed`). -/

namespace Crypto.Complexity.Hosting

open ITree Crypto.Comp Asm Asm.Code Lang
open Prog hiding Runs
open scoped PolyBd

variable {Ω Ξ Ω' Ξ' σ : Type} {Θ : QSig Ω Ξ} {μ : Meter}

/-! ## Calls -/

/-- The widths of a name. -/
@[expose] public def ports (coin : Ω → Bool) (o : Ω) : AOp × AOp :=
  if coin o then (.lit 0, .lit 64) else (.reg Reg.width, .lit 1)

/-- A bound on either meter for a call: `k` names, addresses and lengths up to `N`, the guest within `Bg`, each answer
within `Bh`. A number up to `N + 64` (a coin has 64 bits) takes at most `N + 65` words. -/
@[expose] public def callBound (k N Bg Bh : ℕ) : ℕ := (2 * k + 10) * (N + 65) + Bg + (Bg + 1) * Bh

/-- The call of a program whose widths are those of `ar`. -/
public theorem metered_call [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] {ar : Arity Ω' Ξ'} {coin A h hq}
    {fr : Frame} {b C} {v ℓ lv m N Bg Bh : ℕ} (shape : Shaped ar coin (C.aregs Reg.width))
    (entry : fr.Reads b C v ℓ (words m) 0 lv) (le : v ≤ N ∧ ℓ ≤ N ∧ words m ≤ N + 1 ∧ lv ≤ N ∧ C.aregs Reg.width ≤ N)
    {g : Comp ar.qsig (BitVec m)} (guest : A.Delivers μ ar.qsig lv (readWords C.mem v ℓ) g Bg)
    {H : Handler ar.qsig Θ σ} {I s₀} (start : I s₀ C) (answers : Answering μ H I (v + ℓ + words m) Bh h hq) :
    Metered μ Θ H.own (.host (ports coin) ar.emb A h hq fr b) C (simulate H 0 g s₀)
      (fun x E => x.1 = readBits E.mem (v + ℓ) m ∧ ∃ D ws, I x.2 D ∧ E = D.write (v + ℓ) ws)
      (callBound (Fintype.card Ω') N Bg Bh) := by
  refine .host ⟨entry, Callee.textArity_qsig (fun o => ?_) fun o => ?_⟩ guest rfl start answers ?_
  · rw [(shape o).1, ports]; split <;> rfl
  · rw [(shape o).2, ports]; split <;> rfl
  have small {a} (h : a ≤ N + 64) : wt a ≤ N + 65 := (wt_le_succ a).trans (Nat.succ_le_succ h)
  have names : ∑ o, (wt (ar.inLen o) + wt (ar.outLen o)) ≤ Fintype.card Ω' * (2 * (N + 65)) :=
    Finset.sum_le_card_nsmul _ _ _ fun o _ => by
      rw [(shape o).1, (shape o).2, two_mul]
      split <;> exact Nat.add_le_add (small (by omega)) (small (by simp [wordBits]))
  have := small (a := v) (by omega); have := small (a := ℓ) (by omega)
  have := small (a := words m) (by omega); have := small (a := lv) (by omega)
  have : (2 * Fintype.card Ω' + 10) * (N + 65) = Fintype.card Ω' * (2 * (N + 65)) + 10 * (N + 65) := by ring
  cases μ <;> simp only [Meter.read, hostCost, entryCost, frameWords, callBound, Nat.add_one_mul Bg] at * <;> omega

/-! ## Epilogues -/

variable {X : Lengths} {n : ℕ}

/-- As the third part of a host, `last` puts out `f` of the guest's result, in few steps. -/
@[expose] public def Concludes (last : Code Empty Empty) {m : ℕ} (f : BitVec m → BitVec m) : Prop :=
  ∀ D : Store, D.aregs Reg.bits = m → last.Runs noOracle 0 ⊤ 0 D (.done ()) fun _ E j =>
    Puts (f (readBits D.mem (D.aregs Reg.result) m)) E ∧ j ≤ D.aregs Reg.result + 5

/-- Point at the result. -/
public abbrev point : Code Empty Empty := atom (.acopy 0 (.reg Reg.result))

/-- Pointing puts out the result as it is. -/
public theorem concludes_point {m : ℕ} : Concludes point (m := m) id :=
  fun _ bits => .atom trivial ⟨⟨rfl, bits⟩, (awt_le_self _ |> Nat.add_le_add_left <| 1).trans (by simp; omega)⟩

/-! ## The host -/

variable (X) in
/-- On `l` at level `n`, within `P` steps and cells, `c` loads the registers for the level `n'`, whose numbers are at
most `P`, and leaves a memory with `Φ`. -/
@[expose] public def Prepares (c : Code Empty Empty) (P n : ℕ) (l : List Word) (n' : ℕ) (Φ : (ℕ → Word) → Prop) :
    Prop :=
  X.size n' ≤ P ∧ c.Runs noOracle 0 (inMemory (Set.Iio P) 0) 0 (.start [n] l) (.done ()) fun _ D j =>
    (X.Loaded n' D ∧ Φ D.mem) ∧ j ≤ P

/-- Loading the registers is a prologue; the memory still holds the input of the host. -/
public theorem prepares_load (X : Lengths) (n : ℕ) (l : List Word) :
    Prepares X X.load (X.loadCost n) n l n (· = memOf l) :=
  ⟨X.size_le n, X.runs_load (C := .start [n] l) rfl (le_inMemory nofun le_rfl)⟩

/-- On the words of a string, the guest reads just these words. -/
public theorem delivers_input {G : Prog Ω Ξ} {x : List Bool} {b B : ℕ} {g : Comp Θ (BitVec b)}
    (h : G.Delivers μ Θ x.length (inputWords x) g B) :
    G.Delivers μ Θ x.length (readWords (memOf (inputWords x)) 0 (words x.length)) g B :=
  (readWords_input x).symm ▸ h

variable [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] (c last : Code Empty Empty) (coin : Ω' → Bool)
  (emb : Ξ' → Ω') (h : Ω' → Code Ω Ξ (.binding false)) (hq : Ξ' → Code Ω Ξ (.binding true)) (G : Prog Ω' Ξ')

/-- The place of the guest. -/
public abbrev site : Site Ω Ξ Ω' Ξ' :=
  ⟨ports coin, emb, h, hq, ⟨.reg Reg.result, .reg Reg.resultWords, .lit 0, .reg Reg.level⟩⟩

/-- Run `c`, call `G` under the bindings `h`, `hq`, and go on with `last`. -/
@[expose] public def host : Code Ω Ξ := c.lift ;; (site coin emb h hq).run G (.lit 0) ;; last.lift

/-- A host is a host program of the trusted definitions with its guest plugged in. -/
public theorem exists_hostProgram :
    ∃ H : HostProgram Ω' Ξ' Ω Ξ, ∀ G, H.plug G = (host c last coin emb h hq G).assemble :=
  ⟨hostText (site coin emb h hq) (c.lift ;; call (.inr 0) (.lit 0) ;; last.lift),
    fun G => (plug_hostText ..).trans (by simp [host, HostProgram.plug])⟩

variable {c last coin emb h hq G}

/-- A host is classical if its parts are; a classical guest asks no coherent query. -/
public theorem classical_host (hc : c.Classical) (hG : G.Classical) (hh : ∀ o, (h o).Classical) (hl : last.Classical) :
    (host c last coin emb h hq G).assemble.Classical :=
  Code.Classical.assemble ⟨hc.mapNames .., Code.Classical.host rfl hG hh, hl.mapNames ..⟩

/-- A bound on either meter for the host `d`: `k` names of the guest, level `n`, and `P` as for the prologue. -/
@[expose] public def hostBound (d : Code Ω Ξ) (k n P Bg Bh : ℕ) : ℕ :=
  3 * d.reading n P + 3 * callBound k P Bg Bh + 2 * (P + 5)

omit [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] in
/-- The bound is polynomial. -/
public theorem polyBd_hostBound (d : Code Ω Ξ) (k : ℕ) {n P Bg Bh : ℕ → ℕ} (hn : PolyBd n) (hP : PolyBd P)
    (hg : PolyBd Bg) (hh : PolyBd Bh) : PolyBd fun i => hostBound d k (n i) (P i) (Bg i) (Bh i) := by
  have := d.polyBd_reading hn hP
  simp only [hostBound, callBound]; poly_bd

variable {ar : Arity Ω' Ξ'} {P n' b Bg Bh : ℕ} {l : List Word} {Φ : (ℕ → Word) → Prop} {f : BitVec b → BitVec b}
  {g : Comp ar.qsig (BitVec b)} (first : Prepares X c P n l n' Φ) (shape : Shaped ar coin (X.width.eval n'))
  (bits : X.bits.eval n' = b) (concludes : Concludes last f)
  (guest : ∀ M, Φ M → G.Delivers μ ar.qsig (X.level.eval n') (readWords M 0 (X.input.eval n')) g Bg)
include first shape bits concludes guest

/-- The host puts out `f` of what the guest returns under `H`. An invariant of the answers keeps the registers of the
epilogue. -/
public theorem tracks_host {H : Handler ar.qsig Θ σ} (own : H.own = 0) {s₀ : σ}
    (still : μ = .space → (∀ o, (h o).dests = ∅) ∧ ∀ o, (hq o).dests = ∅)
    (answers : ∀ D, Φ D.mem → X.Loaded n' D →
      ∃ I, I s₀ D ∧ (∀ s F, I s F → X.Ending n' F) ∧ Answering μ H I (X.query n') Bh h hq) :
    let d := host c last coin ar.emb h hq G
    d.assemble.Tracks μ Θ 0 0 (.start [n] l) ((simulate H 0 g s₀).map fun x => f x.1) Puts
      (hostBound d (Fintype.card Ω') n P Bg Bh) := by
  intro d
  have size := first.1
  simp only [Lengths.size, Lengths.answer, Lengths.query] at size
  have pools := Pool.union_subset.1 (Pool.union_subset.1 d.pool.subset_refl).2
  have here := drop_code (c := c.lift) (d.drop_assembleWith d.pool .nil)
  subst bits
  let B := callBound (Fintype.card Ω') P Bg Bh
  refine (first.2.lift.tracks_first (k := fun _ => _)
    (Bk := d.reading n P + 2 * B + (d.reading n P + B + 2 * (P + 5))) ?_).mono_bound
    (show d.reading n P + _ ≤ _ by rw [hostBound]; omega)
  rintro _ D ⟨r, ready⟩ loaded small
  obtain ⟨I, start, ending, answers⟩ := answers _ ready r
  rw [← bind_done_comp]
  refine (own ▸ metered_call (N := P) (v := 0) (fr := (site coin ar.emb h hq).frame) (b := .lit 0) (r.width ▸ shape)
    ⟨rfl, r.result, r.resultWords, rfl, r.level⟩
    (by rw [r.width]; omega) (guest _ ready) start
    (by rwa [Nat.zero_add])).tracks (fun e => by ext; simp [dests, still e]) here loaded pools.1 small ?_
  rintro ⟨y, s⟩ E ⟨read, F, ws, kept, written⟩ loaded small
  have result : (decode E).aregs Reg.result = X.input.eval n' := written ▸ (ending s F kept).result
  refine (Code.Runs.to_result ((concludes (decode E) (written ▸ (ending s F kept).bits)).lift.mono ?_)).tracks_last
    (B := P + 5) (Q := Puts) (drop_code here) loaded pools.2 small
  exact fun _ _ _ ⟨puts, steps⟩ => ⟨by rwa [read, Nat.zero_add, ← result], by omega⟩

/-- A host that hands on all its names puts out `f` of what the guest returns. -/
public theorem tracks_relay :
    let d := host c last coin ar.emb .same .qsame G
    d.assemble.Tracks μ ar.qsig 0 0 (.start [n] l) (g.map f) Puts (hostBound d (Fintype.card Ω') n P Bg 0) := by
  have := tracks_host first shape bits concludes guest (H := fwd _) (s₀ := ()) rfl
    (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩) fun D _ r =>
      ⟨fun _ F => F = D, rfl, fun _ _ e => e ▸ r.toEnding, answering_fwd (B := 0)⟩
  rwa [simulate_fwd, ITree.map_map] at this

end Crypto.Complexity.Hosting
