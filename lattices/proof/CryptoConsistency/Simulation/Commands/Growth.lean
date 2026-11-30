/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Commands.Runs
import Mathlib.Tactic.Linarith

/-! # How states grow along a run

A `Size` bounds states and rises by at most one with each action. `Grows` is a run with an account of its growth: a
line adds its length, a loop adds what its own rule shows, whatever the number of turns. Any run grows by at most the
number of its steps (`Exec.grows`). -/

namespace Crypto.Complexity.Commands

variable {A σ S : Type}

/-- A size of states: `Le z s` bounds it, and an action raises it by at most one. -/
public structure Size (M : Layer A σ S) : Type where
  Le : ℕ → S → Prop
  mono : ∀ {z z' s}, Le z s → z ≤ z' → Le z' s
  step : ∀ a z s, Le z s → Le (z + 1) (M.step a s)

/-- The command leads from `a` to `b` in `m` turns; the size grows by at most `k` and its length. -/
@[expose] public def Grows {M : Layer A σ S} (Z : Size M) (k : ℕ) (c : Cmd A σ) (a b : S) (m : ℕ) : Prop :=
  ∀ z, Z.Le z a → Exec M (Z.Le (z + k + c.len)) c a b m ∧ Z.Le (z + k + c.len) b

variable {M : Layer A σ S} {Z : Size M} {k k' m n : ℕ} {c d : Cmd A σ} {a b e : S} {t : σ → Bool}

namespace Grows

/-- The same in more room. -/
public theorem within (h : Grows Z k c a b m) {z z' : ℕ} (hz : Z.Le z a) (le : z + k + c.len ≤ z') :
    Exec M (Z.Le z') c a b m ∧ Z.Le z' b :=
  ⟨(h z hz).1.weaken (fun _ h => Z.mono h le) 0, Z.mono (h z hz).2 le⟩

/-- Growth and turns add up. -/
public theorem seq (h : Grows Z k c a b m) (h' : Grows Z k' d b e n) : Grows Z (k + k') (c ;; d) a e (m + n) :=
  fun z hz =>
    have rest := h'.within (h z hz).2 (z' := z + (k + k') + (c ;; d).len) (by rw [Cmd.len]; omega)
    ⟨(h.within hz (by rw [Cmd.len]; omega)).1.seq rest.1, rest.2⟩

/-- More turns and more growth may be allowed. -/
public theorem mono (h : Grows Z k c a b m) (le : m ≤ n) (hk : k ≤ k' := by rfl) : Grows Z k' c a b n :=
  fun _ hz => (h.within hz (by omega)).imp_left (·.mono le)

/-- The growth, the count and the last state, restated. -/
public theorem as (h : Grows Z k c a b m) (hk : k ≤ k') (le : m ≤ n) (last : b = e) : Grows Z k' c a e n :=
  last ▸ h.mono le hk

/-- The first arm. -/
public theorem yes (ht : t (M.ctl a) = true) (h : Grows Z k c a b m) : Grows Z k (.ite t c d) a b m :=
  fun _ hz => (h.within hz (by rw [Cmd.len]; omega)).imp_left (.yes ht)

/-- The second arm. -/
public theorem no (ht : t (M.ctl a) = false) (h : Grows Z k d a b m) : Grows Z k (.ite t c d) a b m :=
  fun _ hz => (h.within hz (by rw [Cmd.len]; omega)).imp_left (.no ht)

/-- The arm for the value of the key. -/
public theorem cases {X : Type} [DecidableEq X] {key : σ → X} {code : X → Cmd A σ} {l : List X}
    (mem : key (M.ctl a) ∈ l) (h : Grows Z k (code (key (M.ctl a))) a b m) : Grows Z k (.cases key code l) a b m := by
  induction l with
  | nil => cases mem
  | cons x l ih =>
    by_cases e : key (M.ctl a) = x
    exacts [.yes (decide_eq_true e) (e ▸ h), .no (decide_eq_false e) (ih ((List.mem_cons.1 mem).resolve_left e))]

/-- One turn, then the rest of the loop. -/
theorem again (ht : t (M.ctl a) = true) (h : Grows Z k c a b m) (h' : Grows Z k' (.loop t c) b e n) :
    Grows Z (k + c.len + k') (.loop t c) a e (m + n + 1) := fun z hz =>
  have rest := h'.within (h z hz).2 (z' := z + (k + c.len + k') + (Cmd.loop t c).len) (by omega)
  ⟨.again ht (h.within hz (by omega)).1 rest.1, rest.2⟩

end Grows

variable (Z) in
/-- The size grows by at most the number of steps. -/
public theorem Exec.grows {P : S → Prop} (h : Exec M P c a b m) : Grows Z (c.len * m) c a b m := by
  induction h with
  | skip => exact fun _ hz => ⟨.skip, Z.mono hz (by omega)⟩
  | act => exact fun _ hz => ⟨.act (Z.mono hz (by omega)), Z.mono (Z.step _ _ _ hz) (by simp [Cmd.len])⟩
  | seq _ _ ih ih' => exact (ih.seq ih').mono le_rfl (by rw [Cmd.len]; nlinarith)
  | yes ht _ ih => exact .yes ht (ih.mono le_rfl (by rw [Cmd.len]; nlinarith))
  | no ht _ ih => exact .no ht (ih.mono le_rfl (by rw [Cmd.len]; nlinarith))
  | done ht => exact fun _ hz => ⟨.done ht, Z.mono hz (by omega)⟩
  | again ht _ _ ih ih' => exact (ih.again ht ih').mono le_rfl (by rw [Cmd.len]; nlinarith)

namespace Grows

/-- A line adds its length only. -/
public theorem loopFree (h : c.loopFree = true) : Grows Z 0 c a (c.eval M a) 0 := (Exec.loopFree h a).grows Z

/-- A line, then on. -/
public theorem line (hc : c.loopFree = true) (h : Grows Z k d (c.eval M a) b m) : Grows Z k (c ;; d) a b m := by
  simpa using (loopFree hc).seq h

/-- A line at the end. -/
public theorem andLine (h : Grows Z k c a b m) (hd : d.loopFree = true) : Grows Z k (c ;; d) a (d.eval M b) m :=
  h.seq (loopFree hd)

end Grows

end Crypto.Complexity.Commands
