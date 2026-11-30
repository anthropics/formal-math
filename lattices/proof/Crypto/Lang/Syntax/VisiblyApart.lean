/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Syntax.Window
import Crypto.Util.ByRecursor

/-! # A static test that wires are apart -/

namespace Crypto.Lang

variable {R W : Ctx} {Q : List Shape} {s t : Shape} {n : ℕ} {r : R.Val} {w : W.Val}

by_recursor
/-- The value, if it is a sum of products of literals. -/
@[expose] public def Ix.lit? : Ix R W → Option ℕ
  | lit n => n
  | add x y => x.lit?.bind fun a => y.lit?.map (a + ·)
  | mul x y => x.lit?.bind fun | 0 => some 0 | a + 1 => y.lit?.map ((a + 1) * ·)
  | small x => x.lit?
  | idx _ | nat _ | word _ | sub .. | div .. | mod .. | diff .. | len .. => none

theorem Ix.eval_of_lit? {e : Ix R W} (h : e.lit? = some n) : e.eval r w = n := by
  induction e generalizing n <;> simp only [lit?, Option.bind_eq_some_iff, Option.map_eq_some_iff, reduceCtorEq] at h
  case lit => exact Option.some.inj h
  case small ih => exact ih h
  case add ih ih' => obtain ⟨_, h, _, h', rfl⟩ := h; rw [eval, ih h, ih' h']
  case mul ih ih' =>
    obtain ⟨_ | _, h, h'⟩ := h <;> rw [eval, ih h]
    · cases h'; exact Nat.zero_mul _
    · obtain ⟨_, e, rfl⟩ := Option.map_eq_some_iff.1 h'; rw [ih' e]

by_recursor
/-- The offset of the part, if it is a literal. -/
@[expose] public def Step.offset? : {s t : Shape} → Step R W s t → Option ℕ
  | _, _, fst | _, _, iso _ | _, _, sized _ => some 0
  | _, _, snd z => z.e.lit?
  | _, _, elem i z | _, _, slice _ i z => (i.e.mul z.z.e).lit?

by_recursor
/-- The offset of the part, if it is a literal. -/
@[expose] public def Path.offset? {k₀ : Kind} : {k : Kind} → Path R W k₀ k → Option ℕ
  | _, nil => some 0
  | _, snoc p st => p.offset?.bind fun a => st.offset?.map (a + ·)
termination_by structural _ p => p

theorem Path.offset_eq {k₀ k : Kind} {p : Path R W k₀ k} {o : ℕ} (h : p.offset? = some o) : p.offset r w = o := by
  induction p generalizing o with
  | nil => cases h; rfl
  | snoc p st ih =>
    simp only [offset?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, h, _, h', rfl⟩ := h
    rw [offset, ih h]; congr 1
    cases st
    case snd z => exact (z.ok r w).2.symm.trans (Ix.eval_of_lit? h')
    case elem z | slice z => exact (congrArg _ (z.z.ok r w).2.symm).trans (Ix.eval_of_lit? h')
    all_goals cases h'; rfl

/-- A static test that two places have no wire in common. -/
@[expose] public def Wires.apart? (p : Wires R W Q s) (p' : Wires R W Q t) : Bool :=
  p.v.ix != p'.v.ix ||
    match p.path.offset?, p'.path.offset? with
    | some a, some b => a + s.size ≤ b || b + t.size ≤ a
    | _, _ => false

public theorem Wires.apart_of_apart? {p : Wires R W Q s} {p' : Wires R W Q t} (h : p.apart? p') :
    (p.span r w).Apart (p'.span r w) := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact .inl (by simpa using h)
  · split at h
    · exact .inr (by simpa [Path.offset_eq ‹p.path.offset? = _›, Path.offset_eq ‹p'.path.offset? = _›] using h)
    · cases h

end Crypto.Lang
