/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.Lower
public import Crypto.Asm.Runs
public import Crypto.Comp.Outside
public import Crypto.Machine.Forget

/-! # Guests: without names, with priced answers, with calls that are forwarded -/

namespace Crypto.Asm

/-- A guest has no record of its input; the code sees its start store too. -/
public theorem decode_forget_start {ps : List ℕ} (h : ps.length ≤ 4) (l : List Word) :
    decode (Prog.Store.start ps l).forget = (Prog.Store.start ps l).forget :=
  congrArg Prog.Store.forget (decode_start h l)

namespace Code

open Crypto.Comp ITree
open Prog (Store hostCost wt awt)

variable {Ω Ξ α : Type} {Θ : QSig Ω Ξ} {fr : Frame} {b : AOp} {C : Store} {p : Prices Ω Ξ} {M : WriteSet}
  {v ℓ n k lv w : ℕ}

/-- Run a program that has no names. -/
public abbrev callClosed (A : Prog Empty Empty) (fr : Frame) (b : AOp) : Code Ω Ξ :=
  host nofun nofun A nofun nofun fr b

section
variable {A : Prog Empty Empty} {t : Comp noOracle α} {R : α → Store → Cost → Prop}
  (entry : fr.Reads b C v ℓ n k lv) (guest : A.Runs _ k 0 (C.guest v ℓ lv) t R)
include entry guest

public theorem runs_closed (result : M.Covers (v + ℓ) n := by exact fun _ _ => trivial)
    (space : ∀ a G κ, R a G κ → (κ.space + k + (wt v + wt ℓ + wt n) + 2 : ℕ) ≤ M.hosted := by
      exact fun _ _ _ _ => le_top) :
    (callClosed A fr b).Runs Θ p M w C (fresh k w (nameless Θ t)) fun a D m => ∃ G κ, R a G κ ∧
      D = C.write (v + ℓ) (readWords G.mem (G.aregs 0) n) ∧
        m = κ.steps + ℓ + n + (wt v + wt ℓ + wt n) + k + wt lv + 2 := by
  let H := (fwd Θ w).comap (noNames Θ)
  have sim : simulate H k t () = _ := (simulate_mapNames ..).symm.trans (simulate_fwd_above ..)
  have meaning : fresh k w (nameless Θ t) = (withQubits k (simulate H k t ())).map Prod.fst := by
    rw [sim]; simp [nameless, fresh, withQubits]
  refine meaning ▸ .map (.host (S := fun _ E j => E = C ∧ j = 0) (N := ⟨∅, 0⟩)
    ⟨⟨entry, ?names⟩, rfl, result, guest.partly, ⟨rfl, rfl⟩, ⟨bot_le, zero_le⟩, ?space, ?back⟩ ?total nofun nofun)
  case names => simp only [guestSig, Arity.qsig]; congr <;> exact funext nofun
  case total => exact fun _ => sim ▸ all_map.2 (all_rename.2 (all_mapNames.2 guest.total))
  case space => simpa [Prog.hostCost_space, Prog.frameWords] using space
  case back =>
    rintro a G κ _ D _ _ - h ⟨rfl, rfl⟩
    exact ⟨G, κ, h, rfl, by simp [Prog.hostCost_steps, Prog.frameWords]⟩

/-- The same, the addresses being at most `T`. -/
public theorem runs_closed_le {T : ℕ} (hT : v + ℓ + n ≤ T)
    (result : M.Covers (v + ℓ) n := by exact fun _ _ => trivial)
    (space : ∀ a G κ, R a G κ → (κ.space + k + 3 * awt T + 5 : ℕ) ≤ M.hosted := by exact fun _ _ _ _ => le_top) :
    (callClosed A fr b).Runs Θ p M w C (fresh k w (nameless Θ t)) fun a D m => ∃ G κ, R a G κ ∧
      D = C.write (v + ℓ) (readWords G.mem (G.aregs 0) n) ∧ m ≤ κ.steps + lv + ℓ + n + k + 3 * awt T + 6 := by
  have address {x} (hx : x ≤ T := by omega) : wt x ≤ 1 + awt T := (Prog.wt_mono hx).trans_eq (Prog.wt_eq T)
  have frame : wt v ≤ 1 + awt T ∧ wt ℓ ≤ 1 + awt T ∧ wt n ≤ 1 + awt T := ⟨address, address, address⟩
  have param := Prog.wt_le_succ lv
  exact (runs_closed entry guest result fun a G κ h => le_trans (Nat.cast_le.2 (by omega)) (space a G κ h)).mono
    fun _ _ _ ⟨G, κ, h, e, steps⟩ => ⟨G, κ, h, e, by omega⟩

end

section Priced
variable {Ω' Ξ' σ : Type} {Θ' : QSig Ω' Ξ'} {H : Handler Θ' Θ σ} {N : WriteSet} {s : σ} {m : ℕ}
  {post idle : σ → Store → ℕ → Prop} {post' idle' : σ × ℕ → Store → ℕ → Prop} (c : Prices Ω' Ξ')

/-- The handler adds up the prices `c`. -/
public theorem Serves.tally {buf o q b} (hp : ∀ s' E j, post s' E j → post' (s', m + c (.inl o)) E j) :
    Serves Θ p N H buf o q s C post b → Serves Θ p N (H.tally c) buf o q (s, m) C post' b
  | .code query run => .code query (.map (run.mono fun _ _ _ h => ⟨h.1, hp _ _ _ h.2⟩))
  | .same handed next => .same (handed.tally c) (hp _ _ _ next)
  | .never unanswered => .never (by rw [Handler.tally_call, unanswered, map_ask, ask_abort])

@[inherit_doc Serves.tally]
public theorem QServes.tally {o b} (hp : ∀ s' E j, post s' E j → post' (s', m + c (.inr o)) E j)
    (hi : ∀ s' E j, idle s' E j → idle' (s', m) E j) :
    QServes Θ p N H o s C post idle b → QServes Θ p N (H.tally c) o (s, m) C post' idle' b
  | .qcode run silent idled =>
    .qcode (.map (run.mono fun _ _ _ => hp _ _ _)) (congrArg (ITree.map _) silent) (hi _ _ _ idled)
  | .qsame handed next idled => .qsame (handed.tally c) (hp _ _ _ next) (hi _ _ _ idled)

variable {c} [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ']

/-- The guest adds up the prices `c` of its calls. An answer keeps `I` and takes at most its price and the growth of
`φ`, which may be negative. -/
public theorem Runs.hostPriced {wid} {emb : Ξ' → Ω'} {A h hq} {t : Comp Θ' α} {R : α × ℕ → Store → Cost → Prop}
    {I : σ → Store → Prop} {φ : σ → ℤ} {s₀} {Q : α × σ → Store → ℕ → Prop}
    (entry : fr.Enters wid emb b C Θ' v ℓ n k lv) (own : H.own = w) (result : M.Covers (v + ℓ) n)
    (guest : A.Partly Θ' k 0 (C.guest v ℓ lv) (weigh (Eff.count c) 0 t) R) (start : I s₀ C) (le : N ≤ M)
    (space : ∀ a G κ, R a G κ → (hostCost Θ' v ℓ n k lv κ 0).space + N.hosted ≤ M.hosted)
    (total : (simulate H k t s₀).Total)
    (call : ∀ o q s D, I s D →
      Serves Θ p N H (v + ℓ + n) o q s D (fun s' E m => I s' E ∧ m + φ s ≤ c (.inl o) + φ s') (h o))
    (qcall : ∀ o s D, I s D → QServes Θ p N H o s D (fun s' E m => I s' E ∧ m + φ s ≤ c (.inr o) + φ s')
      (fun s' E m => I s' E ∧ m + φ s ≤ φ s') (hq o))
    (post : ∀ a x G κ s D (m : ℕ) es, (simulate H k t s₀).Path es (a, s) → R (a, x) G κ → I s D →
      m + φ s₀ ≤ (hostCost Θ' v ℓ n k lv κ 0).steps + x + φ s →
      Q (a, s) (D.write (v + ℓ) (readWords G.mem (G.aregs 0) n)) m) :
    Runs Θ p M w (.host wid emb A h hq fr b) C (withQubits k (simulate H k t s₀)) Q := by
  have counted := rel_tally c H k t s₀ 0
  refine rel (host (H := H.tally c) (S := fun s D j => I s.1 D ∧ j + φ s₀ ≤ s.2 + φ s.1) (s₀ := (s₀, 0))
    (Q := fun x => Q (x.1.1, x.2.1)) ⟨entry, own, result, guest, ⟨start, by simp⟩, le, space, ?post⟩
    (fun _ => counted.total total)
    (fun o q s D j ⟨kept, before⟩ => (call o q s.1 D kept).tally c fun _ _ _ h => ⟨h.1, by push_cast; omega⟩)
    fun o s D j ⟨kept, before⟩ => (qcall o s.1 D kept).tally c (fun _ _ _ h => ⟨h.1, by push_cast; omega⟩)
      fun _ _ _ h => ⟨h.1, by push_cast; omega⟩)
    (counted.withQubits k) fun _ _ _ m e hQ => ⟨m, le_rfl, e.1 ▸ hQ⟩
  rintro ⟨a, x⟩ G κ ⟨s, y⟩ D j _ path r ⟨kept, steps⟩
  obtain ⟨_, path', rfl, rfl : x = y⟩ := counted.path path
  exact post a x G κ s D _ _ path' r kept (by dsimp only at steps; omega)

end Priced

/-- The names are forwarded or handed on, within `c` and keeping `I`. The guest returns, with its result, what its calls
cost the host. -/
public theorem runs_forwarded [Fintype Ω] [Fintype Ξ] [DecidableEq Ω] [DecidableEq Ξ] {A : Prog Ω Ξ} {t : Comp Θ α}
    {wid : Ω → AOp × AOp} {emb : Ξ → Ω} {R : α × ℕ → Store → Cost → Prop} {h hq} {c : Prices Ω Ξ} {N : WriteSet}
    {I : Store → Prop} {Q : α → Store → ℕ → Prop} (entry : fr.Enters wid emb b C Θ v ℓ n k lv) (start : I C)
    (call : ∀ o x D, I D → Serves Θ p N (fwd Θ w) (v + ℓ + n) o x () D (fun _ E j => I E ∧ j ≤ c (.inl o)) (h o))
    (qcall : ∀ o D, I D →
      QServes Θ p N (fwd Θ w) o () D (fun _ E j => I E ∧ j ≤ c (.inr o)) (fun _ E j => I E ∧ j = 0) (hq o))
    (guest : A.Runs Θ k 0 (C.guest v ℓ lv) (weigh (Eff.count c) 0 t) R) (result : M.Covers (v + ℓ) n) (le : N ≤ M)
    (space : ∀ a G κ, R a G κ → (hostCost Θ v ℓ n k lv κ 0).space + N.hosted ≤ M.hosted)
    (back : ∀ a x G κ E m, R (a, x) G κ → I E → m ≤ (hostCost Θ v ℓ n k lv κ 0).steps + x →
      Q a (E.write (v + ℓ) (readWords G.mem (G.aregs 0) n)) m) :
    (host wid emb A h hq fr b).Runs Θ p M w C (fresh k w t) Q := by
  have meaning : fresh k w t = (withQubits k (simulate (fwd Θ w) k t ())).map Prod.fst := by
    simp [simulate_fwd_above, fresh, withQubits]
  exact meaning ▸ .map (.hostPriced (I := fun _ => I) (φ := 0) entry rfl result guest.partly start le space
    (simulate_fwd_above .. ▸ all_map.2 (all_rename.2 (all_weigh (Φ := fun _ => True).1 guest.total)))
    (fun o x _ D kept => by simpa using call o x D kept) (fun o _ D kept => by simpa using qcall o D kept)
    fun a x G κ _ D m _ _ r kept steps => back a x G κ D m r kept (by simp at steps; omega))

end Code

end Crypto.Asm
