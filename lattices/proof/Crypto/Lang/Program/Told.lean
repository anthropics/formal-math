/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Sound.Variables
import Crypto.Words.WriteAt

/-! # Numbers that a program is told

They stand in address registers when the program starts, and are read there as sizes: nothing is computed from them. -/

namespace Crypto.Lang

open Prog (Store)

variable {R W : Ctx} {Q : List Shape} {s : List ℕ} {i : ℕ} {C D : Store}

/-- The sizes `s`, then the variables `R`. -/
@[expose, reducible, simp] public def toldCtx : List ℕ → Ctx → Ctx
  | [], R => R
  | a :: s, R => .nat a :: toldCtx s R

/-- The values of these variables. -/
@[expose, reducible, simp] public def toldVal : (s : List ℕ) → R.Val → (toldCtx s R).Val
  | [], r => r
  | _ :: s, r => ((), toldVal s r)

/-- The environment with `k` more sizes, in the address registers from `i` on. -/
public abbrev Env.told (E : Env) (i k : ℕ) : Env := { E with R := (List.range' i k).map .areg ++ E.R }

/-- The numbers `s` stand in the address registers from `i` on. -/
@[expose] public def Stand (C : Store) (i : ℕ) (s : List ℕ) : Prop := ∀ j (h : j < s.length), C.aregs (i + j) = s[j]

public theorem stand_cons {a : ℕ} : Stand C i (a :: s) ↔ C.aregs i = a ∧ Stand C (i + 1) s :=
  ⟨fun h => ⟨h 0 (Nat.succ_pos _), fun j hj => Nat.add_right_comm i j 1 ▸ h (j + 1) (Nat.succ_lt_succ hj)⟩,
    fun h => fun | 0, _ => h.1 | j + 1, hj => Nat.add_right_comm i 1 j ▸ h.2 j (Nat.lt_of_succ_lt_succ hj)⟩

public theorem stand_start (ps : List ℕ) (l : List Word) : Stand (.start ps l) 1 ps := fun j hj => by
  simp [Store.start, writeAt_apply, hj]

public theorem Stand.of_eq (h : Stand C i s) (same : ∀ j < s.length, D.aregs (i + j) = C.aregs (i + j)) : Stand D i s :=
  fun j hj => (same j hj).trans (h j hj)

public theorem Env.Models.told {E : Env} {A : Bounds} {n wd : ℕ} {r : R.Val} {w : W.Val}
    (h : E.Models C n A wd Q r w) (stand : Stand C i s) (kept : ∀ j < s.length, (.addr, i + j) ∉ E.writes C n W) :
    (E.told i s.length).Models C n A wd Q (toldVal s r) w := by
  induction s generalizing i with
  | nil => exact h
  | cons a s ih =>
    obtain ⟨here, rest⟩ := stand_cons.1 stand
    refine (ih rest fun j hj => Nat.add_right_comm i j 1 ▸ kept (j + 1) (Nat.succ_lt_succ hj)).consR (l := .areg i)
      (k := .nat a) ⟨⟨nofun, nofun⟩, nofun⟩ (fun j hj => ?_) (Set.disjoint_left.2 ?_) nofun
    · obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
      exact here
    · rintro _ ⟨j, hj, ⟨⟩⟩
      obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
      exact kept 0 (Nat.succ_pos _)

end Crypto.Lang
