/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Compose.Call
public import Crypto.Asm.Guest
import Crypto.Machine.Computes
import Crypto.Machine.Paths
import Crypto.Words.Memory

/-! # A host that repeats the calls of its guest

A name is not handed on if the host must be silenced, or if a bound on addresses relies on the widths that stand in the
registers of the host. Then code asks the query where the guest has put it. -/

public section

open scoped ENNReal

namespace QL.Tape

open Crypto Crypto.Asm Asm.Code Crypto.Comp ITree
open Prog (Store hostCost)

variable {Ω α : Type} {Θ : QSig Ω Empty} {D : Store} {q a w : ℕ}

/-! ## One call -/

variable (Θ q) in
/-- After a call of `o` at the address in register `q` the answer is the result: it is empty, or it takes the place of
an empty query, to which register 0 points. -/
abbrev InPlace (o : Ω) : Prop := Θ.outW o = 0 ∨ q = 0 ∧ Θ.inW o = 0

section
variable {o : Ω} (fits : InPlace Θ q o) (place : D.aregs q = a) (x : BitVec (Θ.inW o))
include fits place

private theorem InPlace.answered (y : BitVec (Θ.outW o)) {E : Store}
    (e : E = (D.write a (toWords x)).answered a (Θ.inW o) y) :
    y = E.result _ ∧ E = D.write a (toWords x ++ toWords y) := by
  refine ⟨e ▸ (Store.result_answered (fits.imp_right ?_) y).symm,
    by rw [e, Store.answered, ← length_toWords x, Store.write, writeAt_append]⟩
  rintro ⟨rfl, none⟩
  exact place.trans (congrArg (a + words ·) none).symm

/-- The query that was written at `a` is asked; the answer follows it. -/
theorem InPlace.runs {p M} (room : M.Covers a (words (Θ.inW o) + words (Θ.outW o))) :
    (call o (.reg q)).Runs Θ p M w (D.write a (toWords x)) (perform (.call o) x) fun y E k =>
      y = E.result _ ∧ E = D.write a (toWords x ++ toWords y) ∧ k = Θ.callSteps (.inl o) + p (.inl o) :=
  .call_with place (readBits_writeAt ..) (fun _ hi => Nat.add_assoc .. ▸ room _ (Nat.add_lt_add_left hi _)) fun y =>
    and_assoc.1 ⟨fits.answered place x y rfl, rfl⟩

end

/-! ## The guest -/

/-- The calls of the guest are repeated at the address in register `q`, but for the names that are `handed` on. -/
@[expose] def forwardSite (wid : Ω → AOp × AOp) (q : ℕ) (fr : Frame) (handed : Ω → Bool) : Site Ω Empty Ω Empty where
  wid := wid
  emb := nofun
  h o := bif handed o then .same o else .code (call o (.reg q))
  hq := nofun
  frame := fr

variable [Fintype Ω] [DecidableEq Ω] {wid : Ω → AOp × AOp} {fr : Frame} {handed : Ω → Bool} {A : Prog Ω Empty} {b : AOp}
  {v ℓ n lv : ℕ}

theorem avoids_forwardSite {quantum names} (guest : quantum → fr.qubits = .lit 0 ∧ A.Classical)
    (kept : ∀ o, handed o → ¬names o) : ((forwardSite wid q fr handed).run A b).Avoids quantum names :=
  ⟨guest, fun o => by cases e : handed o <;> simp [forwardSite, e, kept o], nofun⟩

/-- The calls that are repeated pass through one cell. If a call has the price `y` at most, a step of the guest costs
the host `y + 2` steps more. -/
theorem runs_forwardSite {p y} {M : WriteSet} {C : Store} {t : Comp Θ α} {R : α → Store → Cost → Prop}
    (entry : fr.Enters wid nofun b C Θ v ℓ n 0 lv) (cell : C.aregs q = v + ℓ + n)
    (word : ∀ o, ¬handed o → InPlace Θ q o ∧ words (Θ.inW o) + words (Θ.outW o) ≤ 1) (price : ∀ o, p o ≤ y)
    (guest : A.Runs Θ 0 0 (C.guest v ℓ lv) t R) (room : M.Covers (v + ℓ) (n + 1))
    (space : ∀ a G κ, R a G κ → (hostCost Θ v ℓ n 0 lv κ 0).space ≤ M.hosted) :
    ((forwardSite wid q fr handed).run A b).Runs Θ p M w C (fresh 0 w t) fun a D m => ∃ G κ E, R a G κ ∧
      Agree (cells ∅ ∅ {v + ℓ + n}) C E ∧ D = E.write (v + ℓ) (readWords G.mem (G.aregs 0) n) ∧
        m ≤ (hostCost Θ v ℓ n 0 lv κ 0).steps + (y + 2) * κ.steps := by
  let N : WriteSet := ⟨cells ∅ ∅ {v + ℓ + n}, 0⟩
  have le : N ≤ M := ⟨by rintro ⟨_ | _ | _, _⟩ ⟨⟩; exact room n n.lt_succ_self, zero_le⟩
  have covers {k} (short : k ≤ 1) : N.Covers (v + ℓ + n) k := fun i hi => (show i = 0 by omega) ▸ rfl
  have pays (o) : Θ.callSteps (.inl o) + p (.inl o) + 1 ≤ (y + 2) * Θ.callSteps (.inl o) := by
    have step : 1 ≤ Θ.callSteps (.inl o) := Nat.le_add_left ..
    nlinarith [price (.inl o)]
  refine runs_forwarded (c := ((y + 2) * Θ.callSteps ·)) (N := N) (I := Agree N.cells C) entry (.refl ..)
    (fun o x E same => ?_) nofun
    (guest.weigh_le fun _ => le_rfl) (fun i hi => room i (hi.trans n.lt_succ_self)) le
    (fun _ _ _ h => (add_zero _).trans_le (space _ _ _ h.1))
    fun _ _ G κ E _ ⟨out, calls⟩ same steps => ⟨G, κ, E, out, same, rfl, steps.trans (Nat.add_le_add_left calls _)⟩
  simp only [forwardSite]
  cases e : handed o
  · obtain ⟨fits, short⟩ := word o (by simp [e])
    refine .code (covers (le_of_add_le_left short))
      (.map ((fits.runs ((same.aregs q id).trans cell) x (covers short)).partly.mono ?_))
    rintro _ _ _ ⟨answer, rfl, rfl⟩
    exact ⟨answer, same.trans (.write (covers (by simpa using short))), pays o⟩
  · exact .same ⟨rfl, rfl, rfl⟩ ⟨same, le_trans (by omega) (pays o)⟩

end QL.Tape
